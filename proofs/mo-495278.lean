import OMAStatements.S_mo_495278
-- Earlier partial proof by: claude-opus-5-6, gemini-4-neon-xhigh
section

open OMA.S_mo_495278
open Set Manifold Bundle
open scoped Bundle ContDiff ENNReal Manifold
open Set Manifold
open Set Manifold Bundle Topology
open Set OMA.S_mo_495278
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology
theorem OMA.no_two_normals (D : Plane →L[ℝ] Space) (hD : Function.Injective D)
    (a b : Space) (hab : LinearIndependent ℝ ![a, b])
    (ha : ∀ v, inner ℝ a (D v) = 0) (hb : ∀ v, inner ℝ b (D v) = 0) : False := by
  have h1 : Module.finrank ℝ (LinearMap.range D.toLinearMap) = 2 := by
    rw [LinearMap.finrank_range_of_inj hD]; simp
  have h2 := (LinearMap.range D.toLinearMap).finrank_add_finrank_orthogonal
  have h3 : Module.finrank ℝ (Submodule.span ℝ (range ![a, b])) = 2 := by
    rw [finrank_span_eq_card hab]; simp
  have h4 : Submodule.span ℝ (range ![a, b]) ≤ (LinearMap.range D.toLinearMap)ᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal']
    rintro _ ⟨v, rfl⟩
    fin_cases i
    · exact ha v
    · exact hb v
  have h5 := Submodule.finrank_mono h4
  have h6 : Module.finrank ℝ Space = 3 := by simp
  omega
theorem OMA.exists_tangent (S : Set Space) (hS : IsCOneSurface S) (p : Space) (hp : p ∈ S) :
    ∃ (U : Set Plane) (q : Plane) (f : Plane → Space) (D : Plane →L[ℝ] Space),
      IsOpen U ∧ q ∈ U ∧ f q = p ∧ (∀ u ∈ U, f u ∈ S) ∧ HasFDerivAt f D q ∧
        Function.Injective D := by
  obtain ⟨h, hS⟩ := hS
  let _ := h
  obtain ⟨hM, hE⟩ := hS
  have hI := hE.isImmersion.isImmersionAt (⟨p, hp⟩ : S)
  have hqU : hI.domChart ⟨p, hp⟩ ∈ hI.domChart.target :=
    hI.domChart.map_source hI.mem_domChart_source
  have hinv : hI.domChart.symm (hI.domChart ⟨p, hp⟩) = ⟨p, hp⟩ :=
    hI.domChart.left_inv hI.mem_domChart_source
  have hUo : IsOpen hI.domChart.target := hI.domChart.open_target
  have hf : DifferentiableAt ℝ (fun u => (hI.domChart.symm u : Space))
      (hI.domChart ⟨p, hp⟩) := by
    have h1 : ContMDiffOn 𝓘(ℝ, Plane) 𝓘(ℝ, Space) 1
        (fun u => (hI.domChart.symm u : Space)) hI.domChart.target :=
      hE.contMDiff.comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas hI.domChart_mem_maximalAtlas)
    exact (h1.contDiffOn.differentiableOn one_ne_zero).differentiableAt (hUo.mem_nhds hqU)
  have hg : DifferentiableAt ℝ hI.codChart p := by
    have h1 := contMDiffOn_of_mem_maximalAtlas hI.codChart_mem_maximalAtlas
    exact (h1.contDiffOn.differentiableOn one_ne_zero).differentiableAt
      (hI.codChart.open_source.mem_nhds hI.mem_codChart_source)
  refine ⟨hI.domChart.target, hI.domChart ⟨p, hp⟩, fun u => (hI.domChart.symm u : Space),
    fderiv ℝ (fun u => (hI.domChart.symm u : Space)) (hI.domChart ⟨p, hp⟩),
    hUo, hqU, congrArg Subtype.val hinv, fun u _ => (hI.domChart.symm u).2, hf.hasFDerivAt, ?_⟩
  have hg' : HasFDerivAt hI.codChart (fderiv ℝ hI.codChart p)
      (hI.domChart.symm (hI.domChart ⟨p, hp⟩) : Space) := by
    rw [hinv]; exact hg.hasFDerivAt
  have hc := hg'.comp (hI.domChart ⟨p, hp⟩) hf.hasFDerivAt
  have hw : ∀ u ∈ hI.domChart.target,
      hI.codChart (hI.domChart.symm u : Space) = hI.equiv (u, 0) := by
    intro u hu
    have hu' : u ∈ (hI.domChart.extend 𝓘(ℝ, Plane)).target := by simpa using hu
    simpa using hI.writtenInCharts hu'
  have he : HasFDerivAt (fun u : Plane => hI.equiv (u, 0))
      (hI.equiv.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ Plane hI.complement))
      (hI.domChart ⟨p, hp⟩) :=
    (hI.equiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ Plane hI.complement)).hasFDerivAt
  have hu := hc.unique (he.congr_of_eventuallyEq
    (Filter.eventually_of_mem (hUo.mem_nhds hqU) hw))
  intro v w hvw
  have h1 := DFunLike.congr_fun hu v
  have h2 := DFunLike.congr_fun hu w
  simp only [ContinuousLinearMap.comp_apply] at h1 h2
  rw [hvw, h2] at h1
  have h3 := hI.equiv.injective h1
  exact (congrArg Prod.fst h3).symm
theorem OMA.crease_not_COne (K : Set Space) (p : Space) (hp : p ∈ frontier K) (hK : IsClosed K)
    (a b : Space) (hab : LinearIndependent ℝ ![a, b])
    (ha : ∀ x ∈ K, inner ℝ a x ≤ inner ℝ a p) (hb : ∀ x ∈ K, inner ℝ b x ≤ inner ℝ b p) :
    ¬ IsCOneSurface (frontier K) := by
  intro hS
  obtain ⟨U, q, f, D, hU, hq, hfq, hfU, hD, hinj⟩ := OMA.exists_tangent _ hS p hp
  have key : ∀ c : Space, (∀ x ∈ K, inner ℝ c x ≤ inner ℝ c p) → ∀ v, inner ℝ c (D v) = 0 := by
    intro c hc v
    have hm : IsLocalMax (fun u => inner ℝ c (f u)) q := by
      filter_upwards [hU.mem_nhds hq] with u hu
      rw [hfq]
      exact hc _ (hK.frontier_subset (hfU u hu))
    have hd : HasFDerivAt (fun u => inner ℝ c (f u)) ((innerSL ℝ c).comp D) q :=
      (innerSL ℝ c).hasFDerivAt.comp q hD
    have h0 := hm.hasFDerivAt_eq_zero hd
    simpa using DFunLike.congr_fun h0 v
  exact OMA.no_two_normals D hinj a b hab (key a ha) (key b hb)
theorem OMA.intrinsicCBBZero_of_isometry {M N : Type*} [MetricSpace M] [MetricSpace N]
    {S : Set M} {T : Set N} (e : S ≃ T)
    (he : ∀ x y, surfaceEDist T (e x) (e y) = surfaceEDist S x y)
    (hT : IntrinsicCBBZero T) : IntrinsicCBBZero S := by
  have hd : ∀ x y, surfaceDist T (e x) (e y) = surfaceDist S x y :=
    fun x y => congrArg ENNReal.toReal (he x y)
  obtain ⟨h1, h2, h3⟩ := hT
  refine ⟨fun x y => he x y ▸ h1 (e x) (e y), fun x y => ?_, fun p x y γ hγ t => ?_⟩
  · obtain ⟨γ, h0, h1, hγ⟩ := h2 (e x) (e y)
    refine ⟨fun t => e.symm (γ t), by simp [h0], by simp [h1], fun s t => ?_⟩
    rw [← hd, ← hd x y, e.apply_symm_apply, e.apply_symm_apply]
    exact hγ s t
  · have h := h3 (e p) (e x) (e y) (fun t => e (γ t))
      ⟨congrArg e hγ.1, congrArg e hγ.2.1, fun s t => by rw [hd, hd]; exact hγ.2.2 s t⟩ t
    simpa only [comparisonSq, hd] using h
theorem OMA.IsSegment.eq_lineMap {x y : Space} {γ : unitInterval → Space}
    (h : IsSegment dist x y γ) (t : unitInterval) : γ t = AffineMap.lineMap x y (t : ℝ) := by
  obtain ⟨h0, h1, hd⟩ := h
  have ht0 := t.2.1
  have ht1 := t.2.2
  apply eq_lineMap_of_dist_eq_mul_of_dist_eq_mul
  · have := hd 0 t
    rw [h0] at this
    rw [this]
    simp [abs_of_nonneg ht0]
  · have := hd t 1
    rw [h1] at this
    rw [this, abs_sub_comm]
    simp [abs_of_nonneg (sub_nonneg.2 ht1)]
structure OMA.IsSlice (S : Set Space) (Φ : OpenPartialHomeomorph Space (Plane × ℝ)) : Prop where
  smooth : ContDiffOn ℝ 1 Φ Φ.source
  smooth_symm : ContDiffOn ℝ 1 Φ.symm Φ.target
  flat : ∀ x ∈ Φ.source, x ∈ S ↔ (Φ x).2 = 0
theorem OMA.IsSlice.exists_chart {S : Set Space} {Φ : OpenPartialHomeomorph Space (Plane × ℝ)}
    (h : OMA.IsSlice S Φ) (p : S) : ∃ e : OpenPartialHomeomorph S Plane,
      e.source = Subtype.val ⁻¹' Φ.source ∧ e.target = {u | (u, (0 : ℝ)) ∈ Φ.target} ∧
      (∀ x, e x = (Φ x).1) ∧ ∀ u ∈ e.target, (e.symm u : Space) = Φ.symm (u, 0) := by
  have key : ∀ u : Plane, ∃ y : S, (u, (0 : ℝ)) ∈ Φ.target → (y : Space) = Φ.symm (u, 0) := by
    intro u
    by_cases hu : (u, (0 : ℝ)) ∈ Φ.target
    · refine ⟨⟨Φ.symm (u, 0), ?_⟩, fun _ => rfl⟩
      rw [h.flat _ (Φ.map_target hu), Φ.right_inv hu]
    · exact ⟨p, fun h => absurd h hu⟩
  choose g hg using key
  have hval : ∀ x : S, (x : Space) ∈ Φ.source → ((Φ x).1, (0 : ℝ)) = Φ x := fun x hx =>
    Prod.ext rfl ((h.flat x hx).1 x.2).symm
  refine ⟨{ toFun := fun x => (Φ x).1
            invFun := g
            source := Subtype.val ⁻¹' Φ.source
            target := {u | (u, (0 : ℝ)) ∈ Φ.target}
            map_source' := ?_
            map_target' := ?_
            left_inv' := ?_
            right_inv' := ?_
            open_source := Φ.open_source.preimage continuous_subtype_val
            open_target := Φ.open_target.preimage (continuous_id.prodMk continuous_const)
            continuousOn_toFun := ?_
            continuousOn_invFun := ?_ }, rfl, rfl, fun _ => rfl, fun u hu => hg u hu⟩
  · intro x hx
    change ((Φ x).1, (0 : ℝ)) ∈ Φ.target
    rw [hval x hx]
    exact Φ.map_source hx
  · intro u hu
    change (g u : Space) ∈ Φ.source
    rw [hg u hu]
    exact Φ.map_target hu
  · intro x hx
    have hx' : ((Φ x).1, (0 : ℝ)) ∈ Φ.target := by
      rw [hval x hx]
      exact Φ.map_source hx
    apply Subtype.ext
    rw [hg _ hx', hval x hx, Φ.left_inv hx]
  · intro u hu
    rw [hg u hu, Φ.right_inv hu]
  · exact continuous_fst.comp_continuousOn
      (Φ.continuousOn.comp continuous_subtype_val.continuousOn fun x hx => hx)
  · rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.congr (f := fun u : Plane => Φ.symm (u, 0)) ?_ fun u hu => hg u hu
    exact Φ.continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn fun u hu => hu
theorem OMA.isCOneSurface_of_slice (S : Set Space)
    (h : ∀ p ∈ S, ∃ Φ, OMA.IsSlice S Φ ∧ p ∈ Φ.source) : IsCOneSurface S := by
  have h' : ∀ p : S, ∃ Φ, OMA.IsSlice S Φ ∧ (p : Space) ∈ Φ.source := fun p => h p p.2
  choose Φ hΦ hp using h'
  choose e hes het he hsymm using fun p : S => (hΦ p).exists_chart p
  let c : ChartedSpace Plane S :=
    { atlas := range e
      chartAt := e
      mem_chart_source := fun p => by
        rw [hes]
        exact hp p
      chart_mem_atlas := fun p => mem_range_self p }
  have hman : IsManifold (𝓘(ℝ, Plane)) 1 S := by
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
      Function.comp_id, preimage_id, range_id, inter_univ]
    have hsub : ∀ u ∈ (e p).symm.source ∩ (e p).symm ⁻¹' (e q).source,
        (u, (0 : ℝ)) ∈ (Φ p).target ∧ (Φ p).symm (u, 0) ∈ (Φ q).source := by
      rintro u ⟨hu, hu'⟩
      have hu : u ∈ (e p).target := hu
      refine ⟨by rwa [het] at hu, ?_⟩
      rw [← hsymm p u hu]
      rwa [hes] at hu'
    have hf : ContDiffOn ℝ 1 (fun u : Plane => (Φ q ((Φ p).symm (u, 0))).1)
        ((e p).symm.source ∩ (e p).symm ⁻¹' (e q).source) := by
      refine contDiff_fst.comp_contDiffOn ?_
      refine (hΦ q).smooth.comp ?_ fun u hu => (hsub u hu).2
      exact (hΦ p).smooth_symm.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun u hu => (hsub u hu).1
    refine hf.congr fun u hu => ?_
    change e q ((e p).symm u) = _
    rw [he, hsymm p u hu.1]
  refine ⟨c, hman, ?_, Topology.IsEmbedding.subtypeVal⟩
  have hfr : Module.finrank ℝ (Plane × ℝ) = Module.finrank ℝ Space := by simp
  let L : (Plane × ℝ) ≃L[ℝ] Space := ContinuousLinearEquiv.ofFinrankEq hfr
  refine Manifold.IsImmersionOfComplement.isImmersion (F := ℝ) fun p => ?_
  let Ψ : OpenPartialHomeomorph Space Space := (Φ p).transHomeomorph L.toHomeomorph
  have hΨ : Ψ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Space)) 1 Space := by
    apply StructureGroupoid.mem_maximalAtlas_of_mem_groupoid
    refine mem_groupoid_of_pregroupoid.2 ⟨?_, ?_⟩
    · simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Function.id_comp, Function.comp_id, preimage_id, range_id, inter_univ]
      exact L.contDiff.comp_contDiffOn (hΦ p).smooth
    · simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Function.id_comp, Function.comp_id, preimage_id, range_id, inter_univ]
      exact (hΦ p).smooth_symm.comp L.symm.contDiff.contDiffOn fun u hu => hu
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
    continuous_subtype_val.continuousAt L (e p) Ψ ?_ (hp p) ?_ hΨ ?_
  · rw [hes]
    exact hp p
  · exact IsManifold.subset_maximalAtlas (mem_range_self p)
  · intro u hu
    have hu : u ∈ (e p).target := by simpa using hu
    change L (Φ p ((e p).symm u)) = L (u, 0)
    rw [hsymm p u hu, (Φ p).right_inv]
    rwa [het] at hu
theorem OMA.exists_slice {S U : Set Space} {F : Space → ℝ} {p : Space} (hU : IsOpen U)
    (hp : p ∈ U) (hF : ContDiffOn ℝ 1 F U) (hreg : fderiv ℝ F p ≠ 0)
    (hS : ∀ x ∈ U, x ∈ S ↔ F x = 0) : ∃ Φ, OMA.IsSlice S Φ ∧ p ∈ Φ.source := by
  set l : Space →L[ℝ] ℝ := fderiv ℝ F p with hl
  have hsurj : l.range = ⊤ := by
    rw [LinearMap.range_eq_top]
    apply LinearMap.surjective
    exact fun h => hreg (ContinuousLinearMap.coe_injective h)
  have hker : Module.finrank ℝ l.ker = Module.finrank ℝ Plane := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (l : Space →ₗ[ℝ] ℝ)
    have h2 : Module.finrank ℝ (LinearMap.range (l : Space →ₗ[ℝ] ℝ)) = 1 := by
      rw [hsurj]
      simp
    rw [h2] at h1
    simp at h1 ⊢
    omega
  let k : l.ker ≃L[ℝ] Plane := ContinuousLinearEquiv.ofFinrankEq hker
  obtain ⟨P, hP⟩ := l.ker_closedComplemented_of_finiteDimensional_range
  let A : Space →L[ℝ] Plane := (k : l.ker →L[ℝ] Plane).comp P
  have hinj : Function.Injective (A.prod l) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx1 : k (P x) = 0 := congrArg Prod.fst hx
    have hx2 : l x = 0 := congrArg Prod.snd hx
    have hx3 : P x = 0 := by simpa using hx1
    have hx4 := hP ⟨x, hx2⟩
    rw [hx3] at hx4
    exact (congrArg Subtype.val hx4).symm
  let L : Space ≃L[ℝ] (Plane × ℝ) := (LinearEquiv.ofInjectiveOfFinrankEq
    (A.prod l : Space →ₗ[ℝ] (Plane × ℝ)) hinj (by simp)).toContinuousLinearEquiv
  have hL : (L : Space →L[ℝ] (Plane × ℝ)) = A.prod l := by
    ext x <;> rfl
  let G : Space → Plane × ℝ := fun x => (A x, F x)
  have hG : ContDiffOn ℝ 1 G U := A.contDiff.contDiffOn.prodMk hF
  have hGat : ∀ x ∈ U, ContDiffAt ℝ 1 G x := fun x hx => hG.contDiffAt (hU.mem_nhds hx)
  have hGp : HasFDerivAt G (L : Space →L[ℝ] (Plane × ℝ)) p := by
    rw [hL]
    exact A.hasFDerivAt.prodMk
      ((hF.contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
  let V : Set Space := U ∩ fderiv ℝ G ⁻¹'
    range ((↑) : (Space ≃L[ℝ] (Plane × ℝ)) → Space →L[ℝ] (Plane × ℝ))
  have hV : IsOpen V := (hG.continuousOn_fderiv_of_isOpen hU le_rfl).isOpen_inter_preimage hU
    ContinuousLinearEquiv.isOpen
  let Φ₀ := (hGat p hp).toOpenPartialHomeomorph G hGp one_ne_zero
  have hΦ₀ : ∀ x, Φ₀ x = G x := fun x => rfl
  let Φ := Φ₀.restrOpen V hV
  have hsrc : Φ.source = Φ₀.source ∩ V := rfl
  have hΦ : ∀ x, Φ x = G x := fun x => rfl
  refine ⟨Φ, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact hG.mono fun x hx => hx.2.1
  · intro y hy
    have hy' := Φ.map_target hy
    obtain ⟨M, hM⟩ := hy'.2.2
    have hc := hGat _ hy'.2.1
    refine (Φ.contDiffAt_symm hy (f₀' := M) ?_ hc).contDiffWithinAt
    rw [hM]
    exact (hc.differentiableAt one_ne_zero).hasFDerivAt
  · intro x hx
    exact hS x hx.2.1
  · refine ⟨(hGat p hp).mem_toOpenPartialHomeomorph_source hGp one_ne_zero, hp, L, ?_⟩
    exact hGp.fderiv.symm
theorem OMA.isCOneSurface_of_local_level (S : Set Space)
    (h : ∀ p ∈ S, ∃ U : Set Space, ∃ F : Space → ℝ, IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ 1 F U ∧
      fderiv ℝ F p ≠ 0 ∧ ∀ x ∈ U, (x ∈ S ↔ F x = 0)) : IsCOneSurface S :=
  OMA.isCOneSurface_of_slice S fun p hp => by
    obtain ⟨U, F, hU, hpU, hF, hreg, hS⟩ := h p hp
    exact OMA.exists_slice hU hpU hF hreg hS
theorem OMA.isCOneSurface_of_level (F : Space → ℝ) (hF : ContDiff ℝ 1 F) (S : Set Space)
    (hS : S = {x | F x = 0}) (hreg : ∀ x ∈ S, fderiv ℝ F x ≠ 0) : IsCOneSurface S :=
  OMA.isCOneSurface_of_local_level S fun p hp =>
    ⟨univ, F, isOpen_univ, mem_univ p, hF.contDiffOn, hreg p hp, fun x _ => by rw [hS]; rfl⟩
theorem OMA.eVariationOn_le_of_dist_le {E : Type*} [PseudoMetricSpace E] (f : unitInterval → E)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ s t, dist (f s) (f t) ≤ C * |(s : ℝ) - t|) :
    eVariationOn f univ ≤ ENNReal.ofReal C := by
  have h1 : LipschitzWith C.toNNReal f := LipschitzWith.of_dist_le_mul fun s t => by
    rw [Real.coe_toNNReal C hC]; exact h s t
  have h2 : eVariationOn (id : unitInterval → unitInterval) univ ≤ 1 := by
    have := (MonotoneOn.eVariationOn_eq (f := (Subtype.val : unitInterval → ℝ)) (s := univ)
      (fun a _ b _ h => h) (mem_univ 0) (mem_univ 1)).le
    have e : (univ ∩ Icc 0 1 : Set unitInterval) = univ := by
      ext t; exact iff_of_true ⟨mem_univ _, t.2.1, t.2.2⟩ (mem_univ _)
    rw [e] at this
    exact LE.le.trans this (by simp)
  calc eVariationOn (f ∘ id) univ ≤ C.toNNReal * eVariationOn (id : unitInterval → unitInterval) univ :=
        h1.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ _ _)
    _ ≤ C.toNNReal * 1 := by gcongr
    _ = ENNReal.ofReal C := by rw [mul_one]; rfl
theorem OMA.surfaceEDist_comm {M : Type*} [MetricSpace M] (S : Set M) (x y : S) :
    surfaceEDist S x y = surfaceEDist S y x := by
  have key : ∀ x y : S, surfaceEDist S x y ≤ surfaceEDist S y x := fun x y =>
    le_iInf fun γ => (iInf_le _ γ.symm).trans
      (eVariationOn.comp_le_of_antitoneOn (fun t : unitInterval => (γ t : M)) unitInterval.symm
        (fun a _ b _ hab => sub_le_sub_left (show (a : ℝ) ≤ b from hab) 1) (mapsTo_univ _ _))
  exact le_antisymm (key x y) (key y x)
theorem OMA.surfaceEDist_triangle {M : Type*} [MetricSpace M] (S : Set M) (x y z : S) :
    surfaceEDist S x z ≤ surfaceEDist S x y + surfaceEDist S y z := by
  unfold surfaceEDist
  rw [ENNReal.iInf_add]
  refine le_iInf fun γ₁ => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun γ₂ => (iInf_le _ (γ₁.trans γ₂)).trans ?_
  let h : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hu := eVariationOn.union (fun t : unitInterval => ((γ₁.trans γ₂) t : M))
    (isGreatest_Iic (a := h)) (isLeast_Ici (a := h))
  rw [Iic_union_Ici] at hu
  rw [hu]
  refine add_le_add ?_ ?_
  · rw [eVariationOn.congr (g := (fun t : unitInterval => (γ₁ t : M)) ∘
      (fun t : unitInterval => projIcc (0 : ℝ) 1 zero_le_one (2 * t)))]
    · exact eVariationOn.comp_le_of_monotoneOn _ _
        (fun a _ b _ hab => monotone_projIcc _ (by have : (a : ℝ) ≤ b := hab; linarith))
        (mapsTo_univ _ _)
    · intro t ht
      have ht' : (t : ℝ) ≤ 1 / 2 := ht
      simp only [Function.comp]
      rw [Path.trans_apply, dif_pos ht', projIcc_of_mem]
  · rw [eVariationOn.congr (g := (fun t : unitInterval => (γ₂ t : M)) ∘
      (fun t : unitInterval => projIcc (0 : ℝ) 1 zero_le_one (2 * t - 1)))]
    · exact eVariationOn.comp_le_of_monotoneOn _ _
        (fun a _ b _ hab => monotone_projIcc _ (by have : (a : ℝ) ≤ b := hab; linarith))
        (mapsTo_univ _ _)
    · intro t ht
      have ht' : 1 / 2 ≤ (t : ℝ) := ht
      simp only [Function.comp]
      rcases ht'.eq_or_lt with h2 | h2
      · have e1 : (γ₁.trans γ₂) t = y := by
          rw [Path.trans_apply, dif_pos h2.symm.le]
          convert γ₁.target using 2
          exact Subtype.ext (by simp [← h2])
        rw [e1, ← h2, projIcc_of_le_left _ (by norm_num)]
        exact congrArg Subtype.val γ₂.source.symm
      · rw [Path.trans_apply, dif_neg (not_le.2 h2), projIcc_of_mem]
theorem OMA.surfaceEDist_le_of_lipschitz {M : Type*} [MetricSpace M] {S : Set M}
    {c : unitInterval → S} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s t, dist (c s) (c t) ≤ C * |(s : ℝ) - t|) (s t : unitInterval) :
    surfaceEDist S (c s) (c t) ≤ ENNReal.ofReal (C * |(s : ℝ) - t|) := by
  let σ : unitInterval → unitInterval := fun u => ⟨(1 - u) * s + u * t,
    convex_Icc (0 : ℝ) 1 s.2 t.2 (sub_nonneg.2 u.2.2) u.2.1 (sub_add_cancel _ _)⟩
  have hC' : 0 ≤ C * |(s : ℝ) - t| := mul_nonneg hC (abs_nonneg _)
  have hd : ∀ u v, dist (c (σ u)) (c (σ v)) ≤ C * |(s : ℝ) - t| * |(u : ℝ) - v| := fun u v => by
    refine (h _ _).trans_eq ?_
    have : ((σ u : unitInterval) : ℝ) - σ v = -((s - t) * (u - v)) := by
      change (1 - (u : ℝ)) * s + u * t - ((1 - v) * s + v * t) = _
      ring
    rw [this, abs_neg, abs_mul, mul_assoc]
  have hl : LipschitzWith (C * |(s : ℝ) - t|).toNNReal (fun u => c (σ u)) :=
    LipschitzWith.of_dist_le_mul fun u v => by
      rw [Real.coe_toNNReal _ hC']; exact hd u v
  let γ : Path (c s) (c t) :=
    { toFun := fun u => c (σ u)
      continuous_toFun := hl.continuous
      source' := congrArg c (Subtype.ext (by simp [σ]))
      target' := congrArg c (Subtype.ext (by simp [σ])) }
  exact (iInf_le _ γ).trans (OMA.eVariationOn_le_of_dist_le _ hC' hd)
theorem OMA.exists_lipschitz_reparam {M : Type*} [MetricSpace M] {S : Set M} {x y : S}
    (γ : Path x y) (h : eVariationOn (fun t : unitInterval => (γ t : M)) univ ≠ ⊤) :
    ∃ c : unitInterval → S, c 0 = x ∧ c 1 = y ∧ ∀ s t, dist (c s) (c t) ≤
      (eVariationOn (fun t : unitInterval => (γ t : M)) univ).toReal * |(s : ℝ) - t| := by
  set f := fun t : unitInterval => (γ t : M) with hf
  have hb : BoundedVariationOn f univ := h
  have hl := hb.locallyBoundedVariationOn
  have hcf : Continuous f := continuous_subtype_val.comp γ.continuous
  set φ := variationOnFromTo f univ 0 with hφd
  have hφ : Continuous φ := continuous_iff_continuousAt.2 fun b =>
    continuousAt_iff_continuous_left'_right'.2 ⟨by
      have := variationOnFromTo.tendsto_left (mem_univ 0) (mem_univ b) hl
        (hcf.continuousAt.mono_left nhdsWithin_le_nhds)
      simpa [ContinuousWithinAt] using this, by
      have := variationOnFromTo.tendsto_right (mem_univ 0) (mem_univ b) hl
        (hcf.continuousAt.mono_left nhdsWithin_le_nhds)
      simpa [ContinuousWithinAt] using this⟩
  have hle : ∀ s t, s ≤ t → dist (f s) (f t) ≤ |φ s - φ t| := fun s t hst => by
    have h1 := variationOnFromTo.add hl (mem_univ 0) (mem_univ s) (mem_univ t)
    have h2 : φ s - φ t = - variationOnFromTo f univ s t := by rw [hφd, ← h1]; ring
    rw [h2, abs_neg, variationOnFromTo.eq_of_le f univ hst]
    refine le_trans ?_ (le_abs_self _)
    exact (hl s t (mem_univ _) (mem_univ _)).dist_le ⟨mem_univ _, le_rfl, hst⟩ ⟨mem_univ _, hst, le_rfl⟩
  have hdist : ∀ s t, dist (f s) (f t) ≤ |φ s - φ t| := fun s t => by
    rcases le_total s t with hst | hst
    · exact hle s t hst
    · rw [dist_comm, abs_sub_comm]; exact hle t s hst
  have h0 : φ 0 = 0 := variationOnFromTo.self f univ 0
  have h1 : φ 1 = (eVariationOn f univ).toReal := by
    rw [hφd, variationOnFromTo.eq_of_le f univ zero_le_one]
    congr 2
    ext t; exact iff_of_true ⟨mem_univ _, t.2.1, t.2.2⟩ (mem_univ _)
  have key : ∀ s : unitInterval, ∃ t, φ t = (eVariationOn f univ).toReal * s := fun s =>
    intermediate_value_univ 0 1 hφ
      ⟨by rw [h0]; exact mul_nonneg ENNReal.toReal_nonneg s.2.1,
       by rw [h1]; exact mul_le_of_le_one_right ENNReal.toReal_nonneg s.2.2⟩
  choose τ hτ using key
  refine ⟨fun s => γ (τ s), ?_, ?_, fun s t => ?_⟩
  · have := hdist (τ 0) 0
    rw [hτ, h0] at this
    have := dist_le_zero.1 (by simpa using this)
    exact Subtype.ext (this.trans (congrArg Subtype.val γ.source))
  · have := hdist (τ 1) 1
    rw [hτ, h1] at this
    have := dist_le_zero.1 (by simpa using this)
    exact Subtype.ext (this.trans (congrArg Subtype.val γ.target))
  · refine (hdist (τ s) (τ t)).trans_eq ?_
    rw [hτ, hτ, ← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
theorem OMA.exists_isSegment {M : Type*} [MetricSpace M] {S : Set M} (hS : IsCompact S)
    (hfin : ∀ x y : S, surfaceEDist S x y ≠ ⊤) (x y : S) :
    ∃ γ : unitInterval → S, IsSegment (surfaceDist S) x y γ := by
  set L := surfaceDist S x y with hL
  have hL0 : 0 ≤ L := ENNReal.toReal_nonneg
  have step : ∀ n : ℕ, ∃ c : unitInterval → S, c 0 = x ∧ c 1 = y ∧
      ∀ s t, dist (c s) (c t) ≤ (L + 1 / ((n : ℝ) + 1)) * |(s : ℝ) - t| := fun n => by
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hlt : surfaceEDist S x y < surfaceEDist S x y + ENNReal.ofReal (1 / ((n : ℝ) + 1)) :=
      ENNReal.lt_add_right (hfin x y) (ENNReal.ofReal_pos.2 hn).ne'
    obtain ⟨γ, hγ⟩ := iInf_lt_iff.1 hlt
    obtain ⟨c, h0, h1, hc⟩ := OMA.exists_lipschitz_reparam γ hγ.ne_top
    refine ⟨c, h0, h1, fun s t => (hc s t).trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))⟩
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin x y, ENNReal.ofReal_ne_top⟩) hγ.le
    rwa [ENNReal.toReal_add (hfin x y) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hn.le] at this
  choose c h0 h1 hc using step
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  have hlim : ∀ s, ∃ p, Filter.Tendsto (fun n => c n s) (Filter.hyperfilter ℕ) (nhds p) := fun s => by
    obtain ⟨p, _, hp⟩ := isCompact_univ.ultrafilter_le_nhds
      ((Filter.hyperfilter ℕ).map (fun n => c n s)) (by simp)
    exact ⟨p, hp⟩
  choose g hg using hlim
  have g0 : g 0 = x := tendsto_nhds_unique (hg 0) (by simp only [h0]; exact tendsto_const_nhds)
  have g1 : g 1 = y := tendsto_nhds_unique (hg 1) (by simp only [h1]; exact tendsto_const_nhds)
  have hgL : ∀ s t, dist (g s) (g t) ≤ L * |(s : ℝ) - t| := fun s t => by
    have l1 : Filter.Tendsto (fun n : ℕ => (L + 1 / ((n : ℝ) + 1)) * |(s : ℝ) - t|)
        (Filter.hyperfilter ℕ) (nhds ((L + 0) * |(s : ℝ) - t|)) :=
      ((tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).mul_const _).mono_left
        Nat.hyperfilter_le_atTop
    rw [add_zero] at l1
    exact le_of_tendsto_of_tendsto' ((hg s).dist (hg t)) l1 fun n => hc n s t
  have up : ∀ s t, surfaceDist S (g s) (g t) ≤ L * |(s : ℝ) - t| := fun s t =>
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hL0 (abs_nonneg _))
      (OMA.surfaceEDist_le_of_lipschitz hL0 hgL s t)
  have tri : ∀ a b d : S, surfaceDist S a d ≤ surfaceDist S a b + surfaceDist S b d := fun a b d => by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin a b, hfin b d⟩)
      (OMA.surfaceEDist_triangle S a b d)
    rwa [ENNReal.toReal_add (hfin a b) (hfin b d)] at this
  have lo : ∀ s t : unitInterval, s ≤ t → |(s : ℝ) - t| * L ≤ surfaceDist S (g s) (g t) := fun s t hst => by
    have hst' : (s : ℝ) ≤ t := hst
    have a1 := tri x (g s) y
    have a2 := tri (g s) (g t) y
    have a3 := up 0 s
    have a4 := up t 1
    rw [g0] at a3
    rw [g1] at a4
    simp only [Icc.coe_zero, Icc.coe_one] at a3 a4
    rw [abs_sub_comm, sub_zero, abs_of_nonneg s.2.1] at a3
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 t.2.2)] at a4
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst')]
    rw [← hL] at a1
    linarith
  refine ⟨g, g0, g1, fun s t => le_antisymm ((up s t).trans_eq (mul_comm _ _)) ?_⟩
  rcases le_total s t with hst | hst
  · exact lo s t hst
  · have := lo t s hst
    rw [abs_sub_comm] at this
    unfold surfaceDist at this ⊢
    rwa [OMA.surfaceEDist_comm S (g s) (g t)]
theorem OMA.exists_interior_off_line {K : Set Space} (hi : (interior K).Nonempty) (x y : Space) :
    ∃ c ∈ interior K, c ∉ affineSpan ℝ ({x, y} : Set Space) := by
  by_contra! H
  have h1 := isOpen_interior.affineSpan_eq_top hi
  have h2 : affineSpan ℝ ({x, y} : Set Space) = ⊤ := top_unique (h1 ▸ affineSpan_le.2 H)
  have h3 := (collinear_pair ℝ x y).finrank_le_one
  rw [← direction_affineSpan, h2, AffineSubspace.direction_top, finrank_top] at h3
  simp at h3
theorem OMA.surfaceEDist_ne_top {K : Set Space} (hK : IsCompact K) (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (x y : ↥(frontier K)) : surfaceEDist (frontier K) x y ≠ ⊤ := by
  obtain ⟨c, hcK, hcl⟩ := OMA.exists_interior_off_line hi (x : Space) y
  set K₀ : Set Space := (fun z => c + z) ⁻¹' K with hK₀
  have hconv : Convex ℝ K₀ := hc.translate_preimage_right c
  have hn : K₀ ∈ nhds (0 : Space) :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
      (by simpa using mem_interior_iff_mem_nhds.1 hcK)
  have hfr : ∀ z, c + z ∈ frontier K ↔ gauge K₀ z = 1 := fun z => by
    rw [gauge_eq_one_iff_mem_frontier hconv hn]
    exact iff_of_eq (congrArg (z ∈ ·) ((Homeomorph.addLeft c).preimage_frontier K))
  have hbd : Bornology.IsVonNBounded ℝ K₀ := (NormedSpace.isVonNBounded_iff ℝ).2
    ((Homeomorph.addLeft c).isCompact_preimage.2 hK).isBounded
  obtain ⟨Λ, hΛ⟩ := hconv.lipschitz_gauge hn
  let p : unitInterval → Space := fun t => AffineMap.lineMap (x : Space) (y : Space) (t : ℝ) - c
  have hp : Continuous p := by
    have : Continuous fun r : ℝ => AffineMap.lineMap (x : Space) (y : Space) r :=
      AffineMap.lineMap_continuous
    exact (this.comp continuous_subtype_val).sub continuous_const
  have hpos : ∀ t, 0 < gauge K₀ (p t) := fun t =>
    (gauge_pos (absorbent_nhds_zero hn) hbd).2 fun h => hcl (by
      rw [← sub_eq_zero.1 h]; exact AffineMap.lineMap_mem_affineSpan_pair _ _ _)
  obtain ⟨t₀, _, ht₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (hΛ.continuous.comp hp).continuousOn
  obtain ⟨t₁, _, ht₁⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hp.norm.continuousOn
  set m := gauge K₀ (p t₀) with hm
  set B := ‖p t₁‖ with hB
  have hm0 : 0 < m := hpos t₀
  have hmin : ∀ t, m ≤ gauge K₀ (p t) := fun t => ht₀ (mem_univ t)
  have hmax : ∀ t, ‖p t‖ ≤ B := fun t => ht₁ (mem_univ t)
  have hB0 : 0 ≤ B := norm_nonneg _
  have hpl : ∀ s t, ‖p s - p t‖ = |(s : ℝ) - t| * dist (x : Space) y := fun s t => by
    simp only [p]
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, dist_lineMap_lineMap, Real.dist_eq]
  let q : unitInterval → ↥(frontier K) := fun t => ⟨c + (gauge K₀ (p t))⁻¹ • p t, (hfr _).2 (by
    rw [gauge_smul_of_nonneg (inv_nonneg.2 (hpos t).le), smul_eq_mul, inv_mul_cancel₀ (hpos t).ne'])⟩
  have hq : ∀ s t, dist (q s) (q t) ≤
      ((m⁻¹ + Λ * (m⁻¹ * m⁻¹) * B) * dist (x : Space) y) * |(s : ℝ) - t| := fun s t => by
    have e1 : dist (q s) (q t) = ‖(gauge K₀ (p s))⁻¹ • (p s - p t) +
        ((gauge K₀ (p s))⁻¹ - (gauge K₀ (p t))⁻¹) • p t‖ := by
      rw [Subtype.dist_eq, dist_eq_norm]
      congr 1
      simp only [q]
      module
    have hs := hpos s
    have ht := hpos t
    have i1 : (gauge K₀ (p s))⁻¹ ≤ m⁻¹ := inv_anti₀ hm0 (hmin s)
    have i2 : (gauge K₀ (p t))⁻¹ ≤ m⁻¹ := inv_anti₀ hm0 (hmin t)
    have i3 : |gauge K₀ (p t) - gauge K₀ (p s)| ≤ Λ * ‖p s - p t‖ := by
      have := hΛ.dist_le_mul (p t) (p s)
      rwa [Real.dist_eq, dist_comm, dist_eq_norm] at this
    have e2 : |(gauge K₀ (p s))⁻¹ - (gauge K₀ (p t))⁻¹| =
        |gauge K₀ (p t) - gauge K₀ (p s)| * ((gauge K₀ (p s))⁻¹ * (gauge K₀ (p t))⁻¹) := by
      rw [inv_sub_inv hs.ne' ht.ne', abs_div, abs_of_pos (mul_pos hs ht), div_eq_mul_inv, mul_inv]
    have e3 : ((m⁻¹ + Λ * (m⁻¹ * m⁻¹) * B) * dist (x : Space) y) * |(s : ℝ) - t| =
        m⁻¹ * ‖p s - p t‖ + (Λ * ‖p s - p t‖) * (m⁻¹ * m⁻¹) * B := by rw [hpl]; ring
    rw [e1, e3]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs)]
      gcongr
    · rw [norm_smul, Real.norm_eq_abs, e2]
      have := hmax t
      gcongr
  have hC : 0 ≤ (m⁻¹ + Λ * (m⁻¹ * m⁻¹) * B) * dist (x : Space) y := by positivity
  have q0 : q 0 = x := Subtype.ext (by
    have : gauge K₀ ((x : Space) - c) = 1 := (hfr _).1 (by simp)
    simp [q, p, this])
  have q1 : q 1 = y := Subtype.ext (by
    have : gauge K₀ ((y : Space) - c) = 1 := (hfr _).1 (by simp)
    simp [q, p, this])
  have := OMA.surfaceEDist_le_of_lipschitz hC hq 0 1
  rw [q0, q1] at this
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top this
theorem OMA.exists_proj (K : Set Space) (hK : IsClosed K) (hc : Convex ℝ K) (hne : K.Nonempty) :
    ∃ f : Space → Space, LipschitzWith 1 f ∧ (∀ x, f x ∈ K) ∧ (∀ x ∈ K, f x = x) ∧
      ∀ x, x ∉ interior K → f x ∈ frontier K := by
  have h1 : ∀ x : Space, ∃ v ∈ K, ∀ w ∈ K, ⟪x - v, w - v⟫ ≤ 0 := by
    intro x
    obtain ⟨v, hv, h⟩ := exists_norm_eq_iInf_of_complete_convex hne hK.isComplete hc x
    exact ⟨v, hv, (norm_eq_iInf_iff_real_inner_le_zero hc hv).1 h⟩
  choose f hf h using h1
  have hfix : ∀ x ∈ K, f x = x := by
    intro x hx
    have := h x x hx
    rw [real_inner_self_eq_norm_sq] at this
    have h0 : ‖x - f x‖ = 0 := by nlinarith [norm_nonneg (x - f x)]
    exact (sub_eq_zero.1 (norm_eq_zero.1 h0)).symm
  refine ⟨f, ?_, hf, hfix, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have a := h x (f y) (hf y)
    have b := h y (f x) (hf x)
    have c : ‖f x - f y‖ ^ 2 ≤ ⟪x - y, f x - f y⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right] at a b ⊢
      linarith
    have d := real_inner_le_norm (x - y) (f x - f y)
    rw [dist_eq_norm, dist_eq_norm]
    simp only [NNReal.coe_one, one_mul]
    by_contra hlt
    push Not at hlt
    nlinarith [norm_nonneg (x - y), norm_nonneg (f x - f y)]
  · intro x hx
    rw [frontier, hK.closure_eq]
    refine ⟨hf x, fun hi => ?_⟩
    by_cases hxK : x ∈ K
    · rw [hfix x hxK] at hi
      exact hx hi
    · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_interior _ hi
      have hne' : 0 < ‖x - f x‖ := by
        rw [norm_pos_iff, sub_ne_zero]
        intro he
        exact hxK (he ▸ hf x)
      have hm := h x (f x + (ε / 2 / ‖x - f x‖) • (x - f x)) (interior_subset (hb (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by positivity), div_mul_cancel₀ _ hne'.ne']
        linarith)))
      rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq] at hm
      have : 0 < ε / 2 / ‖x - f x‖ * ‖x - f x‖ ^ 2 := by positivity
      linarith
theorem OMA.surfaceEDist_le_of_outer (K : Set Space) {f : Space → Space} (hf : LipschitzWith 1 f)
    (hfr : ∀ x, x ∉ interior K → f x ∈ frontier K) {x y : Space} (c : Path x y)
    (hc : ∀ t, c t ∉ interior K) (hx : x ∉ interior K) (hy : y ∉ interior K) :
    surfaceEDist (frontier K) ⟨f x, hfr x hx⟩ ⟨f y, hfr y hy⟩ ≤ eVariationOn c univ := by
  let g : Path (⟨f x, hfr x hx⟩ : frontier K) ⟨f y, hfr y hy⟩ :=
    { toFun := fun t => ⟨f (c t), hfr _ (hc t)⟩
      continuous_toFun := (hf.continuous.comp c.continuous).subtype_mk _
      source' := by simp
      target' := by simp }
  refine (iInf_le _ g).trans ?_
  have := (hf.lipschitzOnWith (s := univ)).comp_eVariationOn_le (g := c) (s := univ)
    (mapsTo_univ _ _)
  rw [ENNReal.coe_one, one_mul] at this
  exact this
theorem OMA.surfaceEDist_triangle_aux {M : Type*} [MetricSpace M] (S : Set M) (x y z : S) :
    surfaceEDist S x z ≤ surfaceEDist S x y + surfaceEDist S y z := by
  unfold surfaceEDist
  simp_rw [ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf fun γ => le_iInf fun γ' => (iInf_le _ (γ.trans γ')).trans ?_
  let h : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hu : (univ : Set unitInterval) = Iic h ∪ Ici h := Iic_union_Ici.symm
  rw [hu, eVariationOn.union _ (x := h) isGreatest_Iic isLeast_Ici]
  refine add_le_add ?_ ?_
  · rw [← hu]
    refine le_trans (le_of_eq (eVariationOn.congr (g := (fun t => (γ t : M)) ∘
      fun t : unitInterval => projIcc (0 : ℝ) 1 zero_le_one (2 * t)) ?_))
      (eVariationOn.comp_le_of_monotoneOn _ _ ?_ (mapsTo_univ _ _))
    · intro t ht
      have ht' : (t : ℝ) ≤ 1 / 2 := ht
      change ((if (t : ℝ) ≤ 1 / 2 then γ.extend (2 * t) else γ'.extend (2 * t - 1) : S) : M) = _
      rw [if_pos ht']
      rfl
    · intro a _ b _ hab
      exact monotone_projIcc _ (by have : (a : ℝ) ≤ b := hab; linarith)
  · rw [← hu]
    refine le_trans (le_of_eq (eVariationOn.congr (g := (fun t => (γ' t : M)) ∘
      fun t : unitInterval => projIcc (0 : ℝ) 1 zero_le_one (2 * t - 1)) ?_))
      (eVariationOn.comp_le_of_monotoneOn _ _ ?_ (mapsTo_univ _ _))
    · intro t ht
      have ht' : 1 / 2 ≤ (t : ℝ) := ht
      change ((if (t : ℝ) ≤ 1 / 2 then γ.extend (2 * t) else γ'.extend (2 * t - 1) : S) : M) =
        ((γ'.extend (2 * t - 1) : S) : M)
      split_ifs with h2
      · have : (t : ℝ) = 1 / 2 := le_antisymm h2 ht'
        rw [this]
        norm_num
      · rfl
    · intro a _ b _ hab
      exact monotone_projIcc _ (by have : (a : ℝ) ≤ b := hab; linarith)
theorem OMA.surfaceEDist_comm_aux {M : Type*} [MetricSpace M] (S : Set M) (x y : S) :
    surfaceEDist S x y = surfaceEDist S y x := by
  have key : ∀ x y : S, surfaceEDist S x y ≤ surfaceEDist S y x := by
    intro x y
    refine le_iInf fun γ => (iInf_le _ γ.symm).trans ?_
    exact eVariationOn.comp_le_of_antitoneOn (fun t => (γ t : M)) unitInterval.symm
      (fun a _ b _ hab => unitInterval.symm_le_symm.2 hab) (mapsTo_univ _ _)
  exact le_antisymm (key x y) (key y x)
def OMA.FourPoint {X : Type*} (d : X → X → ℝ) : Prop :=
  ∀ z x y p : X, ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
    a * b * d x y ^ 2 + a * c * d x p ^ 2 + b * c * d y p ^ 2 ≤
      (a + b + c) * (a * d z x ^ 2 + b * d z y ^ 2 + c * d z p ^ 2)
theorem OMA.fourPoint_of_hinge {X : Type*} (d : X → X → ℝ) (hd : ∀ x y, 0 ≤ d x y) (z x y p : X)
    (h : ∃ u v w : Plane, ‖u‖ = d z x ∧ ‖v‖ = d z y ∧ ‖w‖ = d z p ∧
      d x y ≤ ‖u - v‖ ∧ d x p ≤ ‖u - w‖ ∧ d y p ≤ ‖v - w‖)
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * b * d x y ^ 2 + a * c * d x p ^ 2 + b * c * d y p ^ 2 ≤
      (a + b + c) * (a * d z x ^ 2 + b * d z y ^ 2 + c * d z p ^ 2) := by
  obtain ⟨u, v, w, hu, hv, hw, h1, h2, h3⟩ := h
  rw [← hu, ← hv, ← hw]
  have e1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hd x y) h1 2) (mul_nonneg ha hb)
  have e2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hd x p) h2 2) (mul_nonneg ha hc)
  have e3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hd y p) h3 2) (mul_nonneg hb hc)
  have e4 : 0 ≤ ‖a • u + b • v + c • w‖ ^ 2 := by positivity
  rw [norm_sub_sq_real] at e1 e2 e3
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left] at e4
  simp only [inner_smul_left, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    RCLike.conj_to_real] at e4
  linarith
theorem OMA.comparison_of_fourPoint {X : Type*} (d : X → X → ℝ) (hs : ∀ x y, d x y = d y x)
    (h : OMA.FourPoint d) (p x y : X) (γ : unitInterval → X) (hγ : IsSegment d x y γ)
    (t : unitInterval) : comparisonSq d p x y t ≤ d p (γ t) ^ 2 := by
  obtain ⟨h0, h1, hg⟩ := hγ
  have ht0 := t.2.1
  have ht1 := t.2.2
  have e0 : d (γ t) x ^ 2 = (t : ℝ) ^ 2 * d x y ^ 2 := by
    have := hg t 0
    rw [h0] at this
    rw [this, mul_pow, sq_abs]
    simp
  have e1 : d (γ t) y ^ 2 = (1 - (t : ℝ)) ^ 2 * d x y ^ 2 := by
    have := hg t 1
    rw [h1] at this
    rw [this, mul_pow, sq_abs]
    simp only [Set.Icc.coe_one]
    ring
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hD : 0 < d p (γ t) ^ 2 + 1 := by positivity
  set ε := δ / (d p (γ t) ^ 2 + 1) with hε
  have hε0 : 0 < ε := by positivity
  have hεD : ε * (d p (γ t) ^ 2 + 1) = δ := div_mul_cancel₀ _ hD.ne'
  have key := h (γ t) x y p (1 - t) t ε (by linarith) ht0 hε0.le
  rw [e0, e1, hs (γ t) p, hs x p, hs y p] at key
  unfold comparisonSq
  have key2 : ε * ((1 - (t : ℝ)) * d p x ^ 2 + t * d p y ^ 2 - t * (1 - (t : ℝ)) * d x y ^ 2) ≤
      ε * (d p (γ t) ^ 2 + ε * d p (γ t) ^ 2) := by
    nlinarith
  have := le_of_mul_le_mul_left key2 hε0
  linarith
theorem OMA.surfaceEDist_proj_le {K P : Set Space} (hKP : K ⊆ P) {f : Space → Space}
    (hf : LipschitzWith 1 f) (hfr : ∀ x, x ∉ interior K → f x ∈ frontier K) (x y : frontier P) :
    surfaceEDist (frontier K) ⟨f x, hfr x fun h => x.2.2 (interior_mono hKP h)⟩
      ⟨f y, hfr y fun h => y.2.2 (interior_mono hKP h)⟩ ≤ surfaceEDist (frontier P) x y :=
  le_iInf fun γ => OMA.surfaceEDist_le_of_outer K hf hfr (γ.map continuous_subtype_val)
    (fun t h => (γ t).2.2 (interior_mono hKP h)) (fun h => x.2.2 (interior_mono hKP h))
    (fun h => y.2.2 (interior_mono hKP h))
theorem OMA.smul_notMem_interior {K P : Set Space} {c : ℝ} (hc : c ≠ 0) (hP : P ⊆ c • K)
    {x : Space} (hx : x ∉ interior K) : c • x ∉ interior P := by
  intro h
  have := interior_mono hP h
  rw [interior_smul₀ hc, Set.smul_mem_smul_set_iff₀ hc] at this
  exact hx this
theorem OMA.surfaceEDist_smul_proj_le {K P : Set Space} {c : ℝ} (hc : 0 < c) (hP : P ⊆ c • K)
    {f : Space → Space} (hf : LipschitzWith 1 f) (hfr : ∀ x, x ∉ interior P → f x ∈ frontier P)
    (x y : frontier K) :
    surfaceEDist (frontier P) ⟨f (c • (x : Space)), hfr _ (OMA.smul_notMem_interior hc.ne' hP x.2.2)⟩
      ⟨f (c • (y : Space)), hfr _ (OMA.smul_notMem_interior hc.ne' hP y.2.2)⟩ ≤
        ENNReal.ofReal c * surfaceEDist (frontier K) x y := by
  unfold surfaceEDist
  rw [ENNReal.mul_iInf_of_ne (by simpa using hc) ENNReal.ofReal_ne_top]
  refine le_iInf fun γ => ?_
  refine (OMA.surfaceEDist_le_of_outer P hf hfr
    ((γ.map continuous_subtype_val).map (continuous_const_smul c))
    (fun t => OMA.smul_notMem_interior hc.ne' hP (γ t).2.2) (OMA.smul_notMem_interior hc.ne' hP x.2.2)
    (OMA.smul_notMem_interior hc.ne' hP y.2.2)).trans ?_
  have := ((lipschitzWith_smul c : LipschitzWith ‖c‖₊ (fun v : Space => c • v)).lipschitzOnWith
    (s := univ)).comp_eVariationOn_le (g := fun t => (γ t : Space)) (s := univ) (mapsTo_univ _ _)
  refine this.trans (le_of_eq ?_)
  congr 1
  rw [← enorm_eq_nnnorm, Real.enorm_eq_ofReal hc.le]
theorem OMA.concaveOn_of_barrier {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (h : ∀ t ∈ Ioo a b, ∃ m : ℝ, ∀ᶠ s in 𝓝 t, f s ≤ f t + m * (s - t)) :
    ConcaveOn ℝ (Icc a b) f := by
  have key : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → ∀ z ∈ Icc x y,
      f x + (f y - f x) / (y - x) * (z - x) ≤ f z := by
    intro x hx y hy hxy z hz
    set k := (f y - f x) / (y - x) with hk
    have hky : k * (y - x) = f y - f x := div_mul_cancel₀ _ (sub_pos.2 hxy).ne'
    by_contra hlt
    push Not at hlt
    let g : ℝ → ℝ := fun s => f s - (f x + k * (s - x))
    have hg : ContinuousOn g (Icc x y) :=
      (hf.mono (Icc_subset_Icc hx.1 hy.2)).sub
        (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    obtain ⟨n, hn, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x, left_mem_Icc.2 hxy.le⟩ hg
    have hn0 : g n < 0 := lt_of_le_of_lt (hmin hz) (by simp only [g]; linarith)
    let T : Set ℝ := Icc x y ∩ g ⁻¹' Iic (g n)
    have hT : IsCompact T := isCompact_Icc.of_isClosed_subset
      (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
    have hm : sInf T ∈ T := hT.sInf_mem ⟨n, hn, le_refl (g n)⟩
    set m := sInf T with hmdef
    have hgm : g m = g n := le_antisymm hm.2 (hmin hm.1)
    have hxm : x < m := by
      refine lt_of_le_of_ne hm.1.1 fun he => ?_
      have : g m = 0 := by rw [← he]; simp [g]
      linarith
    have hmy : m < y := by
      refine lt_of_le_of_ne hm.1.2 fun he => ?_
      have : g m = 0 := by rw [he]; simp only [g]; linarith
      linarith
    obtain ⟨q, hq⟩ := h m ⟨lt_of_le_of_lt hx.1 hxm, lt_of_lt_of_le hmy hy.2⟩
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      (hq.and (Ioo_mem_nhds hxm hmy))
    have h1 := hball (y := m - ε / 2) (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    have h2 := hball (y := m + ε / 2) (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    have g1 : g n ≤ g (m - ε / 2) := hmin (Ioo_subset_Icc_self h1.2)
    have g2 : g n ≤ g (m + ε / 2) := hmin (Ioo_subset_Icc_self h2.2)
    have h1' := h1.1
    have h2' := h2.1
    have hT1 : m - ε / 2 ∈ T := by
      refine ⟨Ioo_subset_Icc_self h1.2, ?_⟩
      simp only [mem_preimage, mem_Iic, ← hgm]
      rw [← hgm] at g2
      simp only [g] at g2 ⊢
      nlinarith
    have := csInf_le hT.bddBelow hT1
    linarith
  refine ⟨convex_Icc a b, fun x hx y hy α β hα hβ hαβ => ?_⟩
  simp only [smul_eq_mul]
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · have hz : α * x + β * y - x = β * (y - x) := by
      rw [show α = 1 - β by linarith]; ring
    have := key x hx y hy hxy (α * x + β * y) ⟨by nlinarith, by nlinarith⟩
    rw [hz, show (f y - f x) / (y - x) * (β * (y - x)) = β * ((f y - f x) / (y - x) * (y - x)) by
      ring, div_mul_cancel₀ _ (sub_pos.2 hxy).ne'] at this
    rw [show α = 1 - β by linarith] at this ⊢
    linarith
  · subst hxy
    rw [← add_mul, ← add_mul, hαβ, one_mul, one_mul]
  · have hz : α * x + β * y - y = α * (x - y) := by
      rw [show β = 1 - α by linarith]; ring
    have := key y hy x hx hxy (α * x + β * y) ⟨by nlinarith, by nlinarith⟩
    rw [hz, show (f x - f y) / (x - y) * (α * (x - y)) = α * ((f x - f y) / (x - y) * (x - y)) by
      ring, div_mul_cancel₀ _ (sub_pos.2 hxy).ne'] at this
    rw [show β = 1 - α by linarith] at this ⊢
    linarith
theorem OMA.eVariationOn_lineMap_le (a b : Space) :
    eVariationOn (fun t : unitInterval => AffineMap.lineMap a b (t : ℝ)) univ ≤ edist a b := by
  have h1 := ((lipschitzWith_lineMap (𝕜 := ℝ) a b).lipschitzOnWith
    (s := univ)).comp_eVariationOn_le (g := fun t : unitInterval => (t : ℝ)) (s := univ)
    (mapsTo_univ _ _)
  have h2 := MonotoneOn.eVariationOn_eq (f := fun t : unitInterval => (t : ℝ)) (s := univ)
    (fun a _ b _ hab => hab) (mem_univ 0) (mem_univ 1)
  rw [univ_inter, show Icc (0 : unitInterval) 1 = univ from Icc_bot_top] at h2
  simp only [Set.Icc.coe_zero, Set.Icc.coe_one, sub_zero, ENNReal.ofReal_one] at h2
  refine h1.trans ((mul_le_mul_right h2.le _).trans ?_)
  rw [mul_one, edist_nndist]
theorem OMA.surfaceEDist_le_segment (K : Set Space) {f : Space → Space} (hf : LipschitzWith 1 f)
    (hfr : ∀ x, x ∉ interior K → f x ∈ frontier K) {x y : Space}
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap x y t ∉ interior K)
    (hx : x ∉ interior K) (hy : y ∉ interior K) :
    surfaceEDist (frontier K) ⟨f x, hfr x hx⟩ ⟨f y, hfr y hy⟩ ≤ edist x y := by
  let c : Path x y :=
    { toFun := fun t => AffineMap.lineMap x y (t : ℝ)
      continuous_toFun := AffineMap.lineMap_continuous.comp continuous_subtype_val
      source' := by simp
      target' := by simp }
  exact (OMA.surfaceEDist_le_of_outer K hf hfr c (fun t => hc t t.2) hx hy).trans
    (OMA.eVariationOn_lineMap_le x y)
theorem OMA.smul_notMem_interior_of_one_le {K : Set Space} (hc : Convex ℝ K)
    (h0 : (0 : Space) ∈ interior K) {x : Space} (hx : x ∉ interior K) {s : ℝ} (hs : 1 ≤ s) :
    s • x ∉ interior K := by
  intro h
  have h1 := hc.interior.smul_mem_of_zero_mem h0 h (t := s⁻¹)
    ⟨by positivity, inv_le_one_of_one_le₀ hs⟩
  rw [inv_smul_smul₀ (by positivity)] at h1
  exact hx h1
theorem OMA.exists_local_bound (K : Set Space) (hK : IsCompact K) (hc : Convex ℝ K)
    (h0 : (0 : Space) ∈ interior K) :
    ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 0 < r ∧ ∀ x y : frontier K, dist (x : Space) y ≤ r →
      surfaceEDist (frontier K) x y ≤ ENNReal.ofReal (C * dist (x : Space) y) := by
  obtain ⟨f, hf, -, hfix, hfr⟩ := OMA.exists_proj K hK.isClosed hc ⟨0, interior_subset h0⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ h0
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  have hR0 : 0 ≤ R := by simpa using hR 0 (interior_subset h0)
  refine ⟨8 * R / ρ + 2, by positivity, ρ / 4, by positivity, fun x y hxy => ?_⟩
  have hxK : (x : Space) ∈ K := hK.isClosed.frontier_subset x.2
  have hyK : (y : Space) ∈ K := hK.isClosed.frontier_subset y.2
  rcases eq_or_ne x y with rfl | hne
  · refine (iInf_le _ (Path.refl x)).trans ?_
    rw [eVariationOn.constant_on]
    · exact zero_le
    · rintro _ ⟨s, -, rfl⟩ _ ⟨t, -, rfl⟩
      rfl
  set e := dist (x : Space) y with he
  have he0 : 0 < e := dist_pos.2 fun h => hne (Subtype.ext h)
  set s := 1 + 4 * e / ρ with hs
  have hse : s - 1 = 4 * e / ρ := by rw [hs]; ring
  have hs1 : 1 < s := by have : 0 < 4 * e / ρ := by positivity
                         linarith
  have hs2 : s ≤ 2 := by
    have : 4 * e / ρ ≤ 1 := by rw [div_le_one hρ]; linarith
    linarith
  have hsx := OMA.smul_notMem_interior_of_one_le hc h0 x.2.2 hs1.le
  have hsy := OMA.smul_notMem_interior_of_one_le hc h0 y.2.2 hs1.le
  have hmid : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap (s • (x : Space)) (s • (y : Space)) t ∉
      interior K := by
    intro t ht hin
    have hz : (t * s / (s - 1)) • ((x : Space) - y) ∈ interior K := by
      apply hball
      rw [mem_ball_zero_iff, norm_smul, ← dist_eq_norm, ← he, hse, Real.norm_eq_abs,
        abs_of_nonneg (by have := ht.1; positivity)]
      have : t * s / (4 * e / ρ) * e = t * s / 4 * ρ := by field_simp
      rw [this]
      have : t * s ≤ 2 := by nlinarith [ht.1, ht.2]
      nlinarith
    have hcomb := hc.interior hin hz (a := s⁻¹) (b := 1 - s⁻¹) (by positivity)
      (sub_nonneg.2 (inv_le_one_of_one_le₀ hs1.le)) (by ring)
    refine x.2.2 ?_
    convert hcomb using 1
    rw [AffineMap.lineMap_apply_module, smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
      smul_smul, smul_sub]
    have hs0 : s ≠ 0 := by positivity
    have hs3 : s - 1 ≠ 0 := by linarith
    have e1 : s⁻¹ * (1 - t) * s = 1 - t := by field_simp
    have e2 : s⁻¹ * t * s = t := by field_simp
    have e3 : (1 - s⁻¹) * (t * s / (s - 1)) = t := by field_simp
    rw [e1, e2, e3]
    module
  have hray : ∀ u : frontier K, ∀ t ∈ Icc (0 : ℝ) 1,
      AffineMap.lineMap (u : Space) (s • (u : Space)) t ∉ interior K := by
    intro u t ht
    have : AffineMap.lineMap (u : Space) (s • (u : Space)) t = (1 + t * (s - 1)) • (u : Space) := by
      rw [AffineMap.lineMap_apply_module]; module
    rw [this]
    exact OMA.smul_notMem_interior_of_one_le hc h0 u.2.2 (by nlinarith [ht.1])
  have hlen : ∀ u : frontier K, edist (u : Space) (s • (u : Space)) ≤
      ENNReal.ofReal (4 * e / ρ * R) := by
    intro u
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [dist_comm, dist_eq_norm, show s • (u : Space) - u = (s - 1) • (u : Space) by module,
      norm_smul, hse, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (hR _ (hK.isClosed.frontier_subset u.2)) (by positivity)
  have hx' : (⟨f x, hfr x x.2.2⟩ : frontier K) = x := Subtype.ext (hfix x hxK)
  have hy' : (⟨f y, hfr y y.2.2⟩ : frontier K) = y := Subtype.ext (hfix y hyK)
  have s1 := (OMA.surfaceEDist_le_segment K hf hfr (hray x) x.2.2 hsx).trans (hlen x)
  have s2 := OMA.surfaceEDist_le_segment K hf hfr hmid hsx hsy
  have s3 := (OMA.surfaceEDist_le_segment K hf hfr (hray y) y.2.2 hsy).trans (hlen y)
  rw [hx'] at s1
  rw [hy', OMA.surfaceEDist_comm_aux] at s3
  have s2' : edist (s • (x : Space)) (s • (y : Space)) ≤ ENNReal.ofReal (2 * e) := by
    rw [edist_dist, dist_smul₀, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hs2 he0.le)
  refine (OMA.surfaceEDist_triangle_aux _ _ _ _).trans
    ((add_le_add s1 ((OMA.surfaceEDist_triangle_aux _ _ _ _).trans
      (add_le_add (s2.trans s2') s3))).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  ring
theorem OMA.exists_approx_dist (K : Set Space) (hK : IsCompact K) (hc : Convex ℝ K)
    (h0 : (0 : Space) ∈ interior K) (hfin : ∀ x y : frontier K, surfaceEDist (frontier K) x y ≠ ⊤)
    (Q : Set Space → Prop)
    (hQ : ∀ c : ℝ, 1 < c → ∃ P, IsClosed P ∧ Convex ℝ P ∧ K ⊆ P ∧ P ⊆ c • K ∧ Q P)
    (s : Finset (frontier K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P, Q P ∧ ∃ φ : frontier K → frontier P, ∀ u ∈ s, ∀ v ∈ s,
      |surfaceDist (frontier P) (φ u) (φ v) - surfaceDist (frontier K) u v| ≤ ε := by
  obtain ⟨g, hg, -, hgfix, hgfr⟩ := OMA.exists_proj K hK.isClosed hc ⟨0, interior_subset h0⟩
  obtain ⟨C, hC, r, hr, hloc⟩ := OMA.exists_local_bound K hK hc h0
  have hA : ∀ᶠ c : ℝ in 𝓝[>] 1, ∀ u ∈ s, (c - 1) * ‖(u : Space)‖ < min r (ε / 2 / C) := by
    rw [Filter.eventually_all_finset]
    intro u _
    refine nhdsWithin_le_nhds (Filter.Tendsto.eventually_lt_const (v := 0) (by positivity) ?_)
    exact ((continuous_id.sub continuous_const).mul continuous_const : Continuous fun c : ℝ => (c - 1) * ‖(u : Space)‖).tendsto' 1 0 (by simp)
  have hB : ∀ᶠ c : ℝ in 𝓝[>] 1, ∀ u ∈ s, ∀ v ∈ s,
      c * surfaceDist (frontier K) u v < surfaceDist (frontier K) u v + ε := by
    rw [Filter.eventually_all_finset]
    intro u _
    rw [Filter.eventually_all_finset]
    intro v _
    refine nhdsWithin_le_nhds (Filter.Tendsto.eventually_lt_const
      (v := surfaceDist (frontier K) u v) (by linarith) ?_)
    exact (continuous_id.mul continuous_const : Continuous fun c : ℝ => c * surfaceDist (frontier K) u v).tendsto' 1 _
      (by simp)
  obtain ⟨c, ⟨hcA, hcB⟩, hc1⟩ := ((hA.and hB).and self_mem_nhdsWithin).exists
  have hc1 : 1 < c := hc1
  have hc0 : 0 < c := by linarith
  obtain ⟨P, hPcl, hPc, hKP, hPK, hQP⟩ := hQ c hc1
  obtain ⟨f, hf, -, hffix, hffr⟩ := OMA.exists_proj P hPcl hPc ⟨0, hKP (interior_subset h0)⟩
  let φ : frontier K → frontier P := fun u =>
    ⟨f (c • (u : Space)), hffr _ (OMA.smul_notMem_interior hc0.ne' hPK u.2.2)⟩
  let ψ : frontier P → frontier K := fun w =>
    ⟨g w, hgfr _ fun h => w.2.2 (interior_mono hKP h)⟩
  have hup : ∀ u v, surfaceEDist (frontier P) (φ u) (φ v) ≤
      ENNReal.ofReal c * surfaceEDist (frontier K) u v :=
    OMA.surfaceEDist_smul_proj_le hc0 hPK hf hffr
  have hlow : ∀ u v, surfaceEDist (frontier K) (ψ (φ u)) (ψ (φ v)) ≤
      surfaceEDist (frontier P) (φ u) (φ v) := fun u v =>
    OMA.surfaceEDist_proj_le hKP hg hgfr (φ u) (φ v)
  have hPfin : ∀ u v, surfaceEDist (frontier P) (φ u) (φ v) ≠ ⊤ := fun u v =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin u v)) (hup u v)
  have hnear : ∀ u ∈ s, surfaceEDist (frontier K) u (ψ (φ u)) ≤ ENNReal.ofReal (ε / 2) := by
    intro u hu
    have huK : (u : Space) ∈ K := hK.isClosed.frontier_subset u.2
    have hd : dist (u : Space) (ψ (φ u)) ≤ (c - 1) * ‖(u : Space)‖ := by
      have e1 : (u : Space) = g (f u) := by rw [hffix _ (hKP huK), hgfix _ huK]
      calc dist (u : Space) (ψ (φ u)) = dist (g (f u)) (g (f (c • (u : Space)))) := by
            rw [← e1]
        _ ≤ dist (f u) (f (c • (u : Space))) := by simpa using hg.dist_le_mul _ _
        _ ≤ dist (u : Space) (c • (u : Space)) := by simpa using hf.dist_le_mul _ _
        _ = (c - 1) * ‖(u : Space)‖ := by
            rw [dist_comm, dist_eq_norm, show c • (u : Space) - u = (c - 1) • (u : Space) by module,
              norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have h1 := hcA u hu
    refine (hloc _ _ (hd.trans (h1.le.trans (min_le_left _ _)))).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h2 := hd.trans (h1.le.trans (min_le_right _ _))
    rw [le_div_iff₀ hC] at h2
    linarith
  refine ⟨P, hQP, φ, fun u hu v hv => ?_⟩
  have r1 : surfaceDist (frontier P) (φ u) (φ v) ≤ c * surfaceDist (frontier K) u v := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin u v)) (hup u v)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0.le] at this
  have r2 : surfaceDist (frontier K) u v ≤
      ε / 2 + (surfaceDist (frontier P) (φ u) (φ v) + ε / 2) := by
    have h1 : surfaceEDist (frontier K) u v ≤ ENNReal.ofReal (ε / 2) +
        (surfaceEDist (frontier P) (φ u) (φ v) + ENNReal.ofReal (ε / 2)) :=
      (OMA.surfaceEDist_triangle_aux _ _ (ψ (φ u)) _).trans (add_le_add (hnear u hu)
        ((OMA.surfaceEDist_triangle_aux _ _ (ψ (φ v)) _).trans (add_le_add (hlow u v)
          (by rw [OMA.surfaceEDist_comm_aux]; exact hnear v hv))))
    have hne1 := ENNReal.add_ne_top.2 ⟨hPfin u v, ENNReal.ofReal_ne_top (r := ε / 2)⟩
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hne1⟩) h1
    rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top hne1,
      ENNReal.toReal_add (hPfin u v) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)] at h2
  have r3 := hcB u hu v hv
  rw [abs_le]
  constructor <;> linarith
theorem OMA.fourPoint_of_approx (K : Set Space) (hK : IsCompact K) (hc : Convex ℝ K)
    (h0 : (0 : Space) ∈ interior K) (hfin : ∀ x y : frontier K, surfaceEDist (frontier K) x y ≠ ⊤)
    (hP : ∀ c : ℝ, 1 < c → ∃ P, IsClosed P ∧ Convex ℝ P ∧ K ⊆ P ∧ P ⊆ c • K ∧
      OMA.FourPoint (surfaceDist (frontier P))) :
    OMA.FourPoint (surfaceDist (frontier K)) := by
  classical
  intro z x y p a b c ha hb hc'
  have happ := fun n : ℕ => OMA.exists_approx_dist K hK hc h0 hfin
    (fun P => OMA.FourPoint (surfaceDist (frontier P))) hP {z, x, y, p}
    (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  choose P hP4 φ hφ using happ
  have hlim : ∀ u ∈ ({z, x, y, p} : Finset (frontier K)), ∀ v ∈ ({z, x, y, p} : Finset (frontier K)),
      Filter.Tendsto (fun n => surfaceDist (frontier (P n)) (φ n u) (φ n v)) Filter.atTop
        (𝓝 (surfaceDist (frontier K) u v)) := by
    intro u hu v hv
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => hφ n u hu v hv)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have t1 := hlim x (by simp) y (by simp)
  have t2 := hlim x (by simp) p (by simp)
  have t3 := hlim y (by simp) p (by simp)
  have t4 := hlim z (by simp) x (by simp)
  have t5 := hlim z (by simp) y (by simp)
  have t6 := hlim z (by simp) p (by simp)
  exact le_of_tendsto_of_tendsto'
    ((((t1.pow 2).const_mul (a * b)).add ((t2.pow 2).const_mul (a * c))).add
      ((t3.pow 2).const_mul (b * c)))
    ((((t4.pow 2).const_mul a).add ((t5.pow 2).const_mul b)).add
      ((t6.pow 2).const_mul c) |>.const_mul (a + b + c))
    fun n => hP4 n (φ n z) (φ n x) (φ n y) (φ n p) a b c ha hb hc'
def OMA.IsPolytope (P : Set Space) : Prop :=
  IsCompact P ∧ (0 : Space) ∈ interior P ∧
    ∃ s : Finset ((StrongDual ℝ Space) × ℝ), P = {x | ∀ q ∈ s, q.1 x ≤ q.2}
theorem OMA.IsPolytope.convex {P : Set Space} (h : OMA.IsPolytope P) : Convex ℝ P := by
  obtain ⟨-, -, s, rfl⟩ := h
  rw [show {x : Space | ∀ q ∈ s, q.1 x ≤ q.2} = ⋂ q ∈ s, {x | q.1 x ≤ q.2} by ext; simp]
  exact convex_iInter₂ fun q _ => convex_halfSpace_le q.1.isLinear q.2
theorem OMA.exists_polytope (K : Set Space) (hK : IsCompact K) (hc : Convex ℝ K)
    (h0 : (0 : Space) ∈ interior K) (c : ℝ) (hc1 : 1 < c) :
    ∃ P, OMA.IsPolytope P ∧ K ⊆ P ∧ P ⊆ c • K := by
  classical
  have hc0 : 0 < c := by linarith
  have hKc : K ⊆ interior (c • K) := by
    intro x hx
    rw [interior_smul₀ hc0.ne', Set.mem_smul_set_iff_inv_smul_mem₀ hc0.ne']
    have := hc.combo_interior_self_mem_interior h0 hx (a := 1 - c⁻¹) (b := c⁻¹)
      (sub_pos.2 (inv_lt_one_of_one_lt₀ hc1)) (by positivity) (by ring)
    simpa using this
  have hcK : IsCompact (c • K) := hK.smul c
  have hsep : ∀ y ∈ frontier (c • K), ∃ q : (StrongDual ℝ Space) × ℝ,
      (∀ a ∈ K, q.1 a < q.2) ∧ q.2 < q.1 y := by
    intro y hy
    obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_closed_point hc hK.isClosed
      (fun h => hy.2 (hKc h))
    exact ⟨(f, u), h1, h2⟩
  choose! q hq1 hq2 using hsep
  obtain ⟨t, htf, ht⟩ := (hcK.of_isClosed_subset isClosed_frontier
    hcK.isClosed.frontier_subset).elim_nhds_subcover (fun y => {x | (q y).2 < (q y).1 x})
    (fun y hy => (isOpen_lt continuous_const (q y).1.continuous).mem_nhds (hq2 y hy))
  set P : Set Space := {x | ∀ r ∈ t.image q, r.1 x ≤ r.2} with hP
  have hKP : K ⊆ P := by
    intro x hx r hr
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hr
    exact (hq1 y (htf y hy) x hx).le
  have hPcl : IsClosed P := by
    rw [hP, show {x : Space | ∀ r ∈ t.image q, r.1 x ≤ r.2} = ⋂ r ∈ t.image q, {x | r.1 x ≤ r.2} by
      ext; simp]
    exact isClosed_biInter fun r _ => isClosed_le r.1.continuous continuous_const
  have h0P : ∀ r ∈ t.image q, 0 ≤ r.2 := fun r hr => by
    simpa using hKP (interior_subset h0) r hr
  have hPc : P ⊆ c • K := by
    intro w hw
    by_contra hwK
    have hconv : Convex ℝ (c • K) := hc.smul c
    have hn : c • K ∈ 𝓝 (0 : Space) := mem_interior_iff_mem_nhds.1 (hKc (interior_subset h0))
    have hg : 1 < gauge (c • K) w := by
      by_contra hle
      push Not at hle
      rw [gauge_le_one_iff_mem_closure hconv hn, hcK.isClosed.closure_eq] at hle
      exact hwK hle
    have hg0 : 0 < gauge (c • K) w := by linarith
    have hfr : (gauge (c • K) w)⁻¹ • w ∈ frontier (c • K) := by
      rw [← gauge_eq_one_iff_mem_frontier hconv hn, gauge_smul_of_nonneg (by positivity),
        smul_eq_mul, inv_mul_cancel₀ hg0.ne']
    obtain ⟨y, hy, hlt⟩ := mem_iUnion₂.1 (ht hfr)
    have h1 := hw (q y) (Finset.mem_image_of_mem q hy)
    have h2 := h0P (q y) (Finset.mem_image_of_mem q hy)
    have hlt : (q y).2 < (q y).1 ((gauge (c • K) w)⁻¹ • w) := hlt
    rw [map_smul, smul_eq_mul] at hlt
    have h3 : (gauge (c • K) w)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hg.le
    have h4 : 0 < (gauge (c • K) w)⁻¹ := by positivity
    nlinarith
  exact ⟨P, ⟨hcK.of_isClosed_subset hPcl hPc, interior_mono hKP h0, t.image q, rfl⟩, hKP, hPc⟩
theorem OMA.continuous_surfaceDist (K : Set Space) (hK : IsCompact K) (hc : Convex ℝ K)
    (h0 : (0 : Space) ∈ interior K) (hfin : ∀ x y : frontier K, surfaceEDist (frontier K) x y ≠ ⊤)
    (x : frontier K) : Continuous fun z => surfaceDist (frontier K) z x := by
  obtain ⟨C, hC, r, hr, hloc⟩ := OMA.exists_local_bound K hK hc h0
  have key : ∀ u v : frontier K, dist (u : Space) v ≤ r → surfaceDist (frontier K) u x ≤
      surfaceDist (frontier K) v x + C * dist (u : Space) v := by
    intro u v huv
    have h1 := (OMA.surfaceEDist_triangle_aux _ u v x).trans (add_le_add (hloc u v huv) le_rfl)
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hfin v x⟩) h1
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (hfin v x),
      ENNReal.toReal_ofReal (by positivity)] at h2
    unfold surfaceDist
    linarith
  rw [Metric.continuous_iff]
  intro v ε hε
  refine ⟨min r (ε / C), by positivity, fun u hu => ?_⟩
  have hu1 : dist (u : Space) v < r := lt_of_lt_of_le hu (min_le_left _ _)
  have hu2 : dist (u : Space) v < ε / C := lt_of_lt_of_le hu (min_le_right _ _)
  rw [lt_div_iff₀ hC] at hu2
  have k1 := key u v hu1.le
  have k2 := key v u (by rw [dist_comm]; exact hu1.le)
  rw [dist_comm (v : Space)] at k2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith
theorem OMA.fourPoint_of_dense_hinge (K : Set Space) (hK : IsCompact K) (hc : Convex ℝ K)
    (h0 : (0 : Space) ∈ interior K) (hfin : ∀ x y : frontier K, surfaceEDist (frontier K) x y ≠ ⊤)
    (h : ∀ x y p : frontier K, Dense {z : frontier K | ∃ u v w : Plane,
      ‖u‖ = surfaceDist (frontier K) z x ∧ ‖v‖ = surfaceDist (frontier K) z y ∧
      ‖w‖ = surfaceDist (frontier K) z p ∧ surfaceDist (frontier K) x y ≤ ‖u - v‖ ∧
      surfaceDist (frontier K) x p ≤ ‖u - w‖ ∧ surfaceDist (frontier K) y p ≤ ‖v - w‖}) :
    OMA.FourPoint (surfaceDist (frontier K)) := by
  intro z x y p a b c ha hb hc'
  have hcont := OMA.continuous_surfaceDist K hK hc h0 hfin
  have hclosed : IsClosed {z : frontier K |
      a * b * surfaceDist (frontier K) x y ^ 2 + a * c * surfaceDist (frontier K) x p ^ 2 +
        b * c * surfaceDist (frontier K) y p ^ 2 ≤
      (a + b + c) * (a * surfaceDist (frontier K) z x ^ 2 + b * surfaceDist (frontier K) z y ^ 2 +
        c * surfaceDist (frontier K) z p ^ 2)} :=
    isClosed_le continuous_const (continuous_const.mul ((((hcont x).pow 2).const_mul a).add
      (((hcont y).pow 2).const_mul b) |>.add (((hcont p).pow 2).const_mul c)))
  exact hclosed.closure_subset_iff.2 (fun z hz => OMA.fourPoint_of_hinge _
    (fun _ _ => ENNReal.toReal_nonneg) z x y p hz a b c ha hb hc') (h x y p z)
theorem OMA.comparison_of_polytopes
    (hpoly : ∀ P, OMA.IsPolytope P → OMA.FourPoint (surfaceDist (frontier P)))
    (K : Set Space) (hK : IsCompact K) (hc : Convex ℝ K) (h0 : (0 : Space) ∈ interior K)
    (hfin : ∀ x y : frontier K, surfaceEDist (frontier K) x y ≠ ⊤)
    (p x y : frontier K) (γ : unitInterval → frontier K)
    (hγ : IsSegment (surfaceDist (frontier K)) x y γ) (t : unitInterval) :
    comparisonSq (surfaceDist (frontier K)) p x y t ≤ surfaceDist (frontier K) p (γ t) ^ 2 := by
  refine OMA.comparison_of_fourPoint _ (fun x y => congrArg ENNReal.toReal
    (OMA.surfaceEDist_comm_aux _ x y)) (OMA.fourPoint_of_approx K hK hc h0 hfin fun c hc1 => ?_)
    p x y γ hγ t
  obtain ⟨P, hP, hKP, hPK⟩ := OMA.exists_polytope K hK hc h0 c hc1
  exact ⟨P, hP.1.isClosed, hP.convex, hKP, hPK, hpoly P hP⟩
theorem OMA.surfaceEDist_map_le {S T : Set Space} {f : Space → Space} (hf : LipschitzWith 1 f)
    (hST : MapsTo f S T) (x y : S) :
    surfaceEDist T ⟨f x, hST x.2⟩ ⟨f y, hST y.2⟩ ≤ surfaceEDist S x y := by
  refine le_iInf fun γ => ?_
  let g : Path (⟨f x, hST x.2⟩ : T) ⟨f y, hST y.2⟩ :=
    { toFun := fun t => ⟨f (γ t), hST (γ t).2⟩
      continuous_toFun := (hf.continuous.comp (continuous_subtype_val.comp γ.continuous)).subtype_mk _
      source' := by simp
      target' := by simp }
  refine (iInf_le _ g).trans ?_
  have := (hf.lipschitzOnWith (s := univ)).comp_eVariationOn_le (g := fun t => (γ t : Space))
    (s := univ) (mapsTo_univ _ _)
  rw [ENNReal.coe_one, one_mul] at this
  exact this
theorem OMA.third_clause_of_polytopes
    (hpoly : ∀ P, OMA.IsPolytope P → OMA.FourPoint (surfaceDist (frontier P)))
    (K : Set Space) (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hfin : ∀ x y : frontier K, surfaceEDist (frontier K) x y ≠ ⊤)
    (p x y : frontier K) (γ : unitInterval → frontier K)
    (hγ : IsSegment (surfaceDist (frontier K)) x y γ) (t : unitInterval) :
    comparisonSq (surfaceDist (frontier K)) p x y t ≤ surfaceDist (frontier K) p (γ t) ^ 2 := by
  obtain ⟨o, ho⟩ := hi
  set h : Space ≃ᵢ Space := IsometryEquiv.addLeft (-o) with hh
  set K₀ : Set Space := h.symm ⁻¹' K with hK₀
  have hfr : frontier K₀ = h.symm ⁻¹' frontier K := (h.symm.toHomeomorph.preimage_frontier K).symm
  have m1 : MapsTo h (frontier K) (frontier K₀) := fun z hz => by
    rw [hfr, mem_preimage, h.symm_apply_apply]; exact hz
  have m2 : MapsTo h.symm (frontier K₀) (frontier K) := fun z hz => by
    rw [hfr] at hz; exact hz
  let e : frontier K → frontier K₀ := fun z => ⟨h z, m1 z.2⟩
  have he : ∀ u v, surfaceEDist (frontier K₀) (e u) (e v) = surfaceEDist (frontier K) u v := by
    intro u v
    refine le_antisymm (OMA.surfaceEDist_map_le h.isometry.lipschitz m1 u v) ?_
    have := OMA.surfaceEDist_map_le h.symm.isometry.lipschitz m2 (e u) (e v)
    have hu : ∀ w : frontier K, (⟨h.symm (e w), m2 (e w).2⟩ : frontier K) = w := fun w =>
      Subtype.ext (h.symm_apply_apply _)
    rwa [hu, hu] at this
  have hd : ∀ u v, surfaceDist (frontier K₀) (e u) (e v) = surfaceDist (frontier K) u v :=
    fun u v => congrArg ENNReal.toReal (he u v)
  have hsurj : ∀ w : frontier K₀, ∃ u, e u = w := fun w =>
    ⟨⟨h.symm w, m2 w.2⟩, Subtype.ext (h.apply_symm_apply _)⟩
  have hsymm : ∀ z, h.symm z = o + z := fun z => by
    rw [IsometryEquiv.symm_apply_eq, hh, IsometryEquiv.addLeft_apply, neg_add_cancel_left]
  have hK₀c : Convex ℝ K₀ := by
    have : K₀ = (fun z => o + z) ⁻¹' K := by ext z; simp only [hK₀, mem_preimage, hsymm]
    rw [this]
    exact hc.translate_preimage_right o
  have h0 : (0 : Space) ∈ interior K₀ := by
    have : interior K₀ = h.symm ⁻¹' interior K := (h.symm.toHomeomorph.preimage_interior K).symm
    rw [this, mem_preimage, hsymm, add_zero]
    exact ho
  have := OMA.comparison_of_polytopes hpoly K₀ (h.symm.toHomeomorph.isCompact_preimage.2 hK) hK₀c h0
    (fun u v => by
      obtain ⟨u, rfl⟩ := hsurj u
      obtain ⟨v, rfl⟩ := hsurj v
      rw [he]; exact hfin u v) (e p) (e x) (e y) (fun s => e (γ s))
    ⟨congrArg e hγ.1, congrArg e hγ.2.1, fun s t => by rw [hd, hd]; exact hγ.2.2 s t⟩ t
  simpa only [comparisonSq, hd] using this
theorem OMA.hinge_of_barriers {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ m : ℝ, ∀ᶠ s in 𝓝 t, f s ≤ f t + m * (s - t))
    {m : ℝ} (h0 : ∀ᶠ s in 𝓝[>] (0 : ℝ), f s ≤ f 0 + m * s) : f 1 ≤ f 0 + m := by
  have hc := OMA.concaveOn_of_barrier hf h
  obtain ⟨s, hs, hs0, hs1⟩ := (h0.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have := hc.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    (sub_nonneg.2 hs1.le) hs0.le (sub_add_cancel 1 s)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at this
  nlinarith
def OMA.StripAt {X : Type*} (d : X → X → ℝ) (z : X) : Prop :=
  ∃ v : X → Plane, (∀ x, ‖v x‖ = d z x) ∧ ∀ x y, ∃ σ : unitInterval → X, IsSegment d z x σ ∧
    ∃ F : ℝ → ℝ, ContinuousOn F (Icc 0 1) ∧
      (∀ t : unitInterval, F t = d y (σ t) ^ 2 - d z x ^ 2 * (t : ℝ) ^ 2) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, ∃ m : ℝ, ∀ᶠ s in 𝓝 t, F s ≤ F t + m * (s - t)) ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), F s ≤ F 0 + (-2 * ⟪v x, v y⟫) * s
theorem OMA.dist_le_of_stripAt {X : Type*} (d : X → X → ℝ) (hs : ∀ x y, d x y = d y x) (z : X)
    {v : X → Plane} (hv : ∀ x, ‖v x‖ = d z x)
    (h : ∀ x y, ∃ σ : unitInterval → X, IsSegment d z x σ ∧
      ∃ F : ℝ → ℝ, ContinuousOn F (Icc 0 1) ∧
        (∀ t : unitInterval, F t = d y (σ t) ^ 2 - d z x ^ 2 * (t : ℝ) ^ 2) ∧
        (∀ t ∈ Ioo (0 : ℝ) 1, ∃ m : ℝ, ∀ᶠ s in 𝓝 t, F s ≤ F t + m * (s - t)) ∧
        ∀ᶠ s in 𝓝[>] (0 : ℝ), F s ≤ F 0 + (-2 * ⟪v x, v y⟫) * s) (x y : X) :
    d x y ≤ ‖v x - v y‖ := by
  obtain ⟨σ, hσ, F, hF, hFd, hb, h0⟩ := h x y
  have h1 := OMA.hinge_of_barriers hF hb h0
  have e0 := hFd 0
  have e1 := hFd 1
  rw [hσ.1] at e0
  rw [hσ.2.1] at e1
  simp only [Set.Icc.coe_zero, Set.Icc.coe_one] at e0 e1
  rw [e0, e1, hs y x, hs y z, ← hv x, ← hv y] at h1
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sub_sq_real]
  linarith
theorem OMA.eq_lineMap_of_segment_subset {S : Set Space} (x y : S)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap (x : Space) (y : Space) t ∈ S)
    (hfin : ∀ x y : S, surfaceEDist S x y ≠ ⊤) :
    surfaceDist S x y = dist (x : Space) y ∧ ∀ γ : unitInterval → S,
      IsSegment (surfaceDist S) x y γ → ∀ t : unitInterval,
        (γ t : Space) = AffineMap.lineMap (x : Space) (y : Space) (t : ℝ) := by
  have hge : ∀ u v : S, dist (u : Space) v ≤ surfaceDist S u v := by
    intro u v
    have : edist (u : Space) v ≤ surfaceEDist S u v := le_iInf fun γ => by
      have := eVariationOn.edist_le (fun t : unitInterval => (γ t : Space)) (mem_univ 0) (mem_univ 1)
      simpa using this
    rw [dist_edist]
    exact ENNReal.toReal_mono (hfin u v) this
  have hle : surfaceDist S x y ≤ dist (x : Space) y := by
    let c : Path x y :=
      { toFun := fun t => ⟨AffineMap.lineMap (x : Space) (y : Space) (t : ℝ), hS t t.2⟩
        continuous_toFun := (AffineMap.lineMap_continuous.comp continuous_subtype_val).subtype_mk _
        source' := by simp
        target' := by simp }
    rw [dist_edist]
    exact ENNReal.toReal_mono (edist_ne_top _ _)
      ((iInf_le _ c).trans (OMA.eVariationOn_lineMap_le (x : Space) y))
  have hL := le_antisymm hle (hge x y)
  refine ⟨hL, fun γ hγ t => ?_⟩
  have h0 := hγ.2.2 0 t
  have h1 := hγ.2.2 t 1
  rw [hγ.1, hL] at h0
  rw [hγ.2.1, hL] at h1
  simp only [Set.Icc.coe_zero, zero_sub, abs_neg, abs_of_nonneg t.2.1] at h0
  rw [abs_sub_comm, Set.Icc.coe_one, abs_of_nonneg (sub_nonneg.2 t.2.2)] at h1
  have g0 := (hge x (γ t)).trans h0.le
  have g1 := (hge (γ t) y).trans h1.le
  have tri := dist_triangle (x : Space) (γ t) y
  exact eq_lineMap_of_dist_eq_mul_of_dist_eq_mul (by linarith) (by linarith)
theorem OMA.strip_length (n : ℕ) (q e ν : ℕ → Space) (ρ : ℕ → ℝ) (A B : ℝ)
    (he : ∀ i < n, ‖e i‖ = 1) (hν : ∀ i < n, ‖ν i‖ = 1) (ho : ∀ i < n, ⟪e i, ν i⟫ = 0)
    (hq : ∀ i < n, q (i + 1) - q i =
      ((ρ (i + 1) - ρ i) * A) • e i + ((ρ (i + 1) - ρ i) * B) • ν i)
    (hρ : ∀ i < n, ρ i ≤ ρ (i + 1)) :
    ∑ i ∈ Finset.range n, ‖q (i + 1) - q i‖ = (ρ n - ρ 0) * √(A ^ 2 + B ^ 2) := by
  rw [← Finset.sum_range_sub, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  have h0 := sub_nonneg.2 (hρ i hi)
  rw [← Real.sqrt_sq (norm_nonneg (q (i + 1) - q i)), hq i hi, norm_add_sq_real, norm_smul,
    norm_smul, inner_smul_left, inner_smul_right, he i hi, hν i hi, ho i hi]
  simp only [mul_one, mul_zero, add_zero, Real.norm_eq_abs, sq_abs]
  rw [show ((ρ (i + 1) - ρ i) * A) ^ 2 + ((ρ (i + 1) - ρ i) * B) ^ 2 =
    (ρ (i + 1) - ρ i) ^ 2 * (A ^ 2 + B ^ 2) by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h0]
theorem OMA.strip_crossings (n : ℕ) (S α β : ℕ → ℝ) (hn : 0 < n) (hS0 : S 0 = 0)
    (hS : ∀ i < n, S i < S (i + 1) ∨ 0 < i ∧ i + 1 = n ∧ S i = S n)
    (hβ : ∀ i, 0 < i → i < n → β i ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 0, (∀ i, i + 1 = n → S i = S n → 0 ≤ β i * (β i * w.1 - α i * w.2)) →
      ∃ c ρ : ℕ → ℝ, ρ 0 = 0 ∧ ρ n = 1 ∧ (∀ i < n, ρ i ≤ ρ (i + 1)) ∧
      ∀ i, 0 < i → i < n → |c i| < δ ∧ S i + c i * α i = ρ i * (S n + w.1) ∧
        c i * β i = ρ i * w.2 := by
  have hpos : ∀ i, i ≤ n → 0 < i → 0 < S i := by
    intro i hi h0
    induction i with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rcases hS 0 hn with h | h
        · rwa [hS0] at h
        · omega
      · rcases hS k (by omega) with h | ⟨-, h, h'⟩
        · exact (ih (by omega) hk).trans h
        · rw [h, ← h']
          exact ih (by omega) hk
  have hSn := hpos n le_rfl hn
  let D : ℕ → ℝ × ℝ → ℝ := fun i w => β i * (S n + w.1) - α i * w.2
  let c : ℝ × ℝ → ℕ → ℝ := fun w i => S i * w.2 / D i w
  let ρ : ℝ × ℝ → ℕ → ℝ := fun w i => if i = 0 then 0 else if i = n then 1 else S i * β i / D i w
  have hD : ∀ i, Filter.Tendsto (D i) (𝓝 0) (𝓝 (β i * S n)) := fun i =>
    ((continuous_const.mul (continuous_const.add continuous_fst)).sub
      (continuous_const.mul continuous_snd) : Continuous (D i)).tendsto' 0 _ (by simp)
  have hD0 : ∀ i, 0 < i → i < n → β i * S n ≠ 0 := fun i h1 h2 => mul_ne_zero (hβ i h1 h2) hSn.ne'
  have hc : ∀ i, 0 < i → i < n → Filter.Tendsto (fun w => c w i) (𝓝 0) (𝓝 0) := by
    intro i h1 h2
    have := (((continuous_const.mul continuous_snd : Continuous fun w : ℝ × ℝ => S i * w.2).tendsto' 0 0 (by simp)).div
      (hD i) (hD0 i h1 h2))
    rw [zero_div] at this
    exact this
  have hρ : ∀ i, i ≤ n → Filter.Tendsto (fun w => ρ w i) (𝓝 0) (𝓝 (S i / S n)) := by
    intro i hi
    by_cases h0 : i = 0
    · simp only [ρ, h0, if_true, hS0, zero_div]
      exact tendsto_const_nhds
    by_cases h1 : i = n
    · simp only [ρ, h1, hn.ne', if_true, if_false, div_self hSn.ne']
      exact tendsto_const_nhds
    · simp only [ρ, h0, h1, if_false]
      have h2 := hD0 i (by omega) (by omega)
      have h3 := hβ i (by omega) (by omega)
      have := (tendsto_const_nhds (x := S i * β i)).div (hD i) h2
      rwa [mul_comm (β i), mul_div_mul_right _ _ h3] at this
  have e1 : ∀ᶠ w : ℝ × ℝ in 𝓝 0, ∀ i ∈ Finset.range n,
      S i < S (i + 1) → ρ w i < ρ w (i + 1) := by
    rw [Filter.eventually_all_finset]
    intro i hi
    have hi := Finset.mem_range.1 hi
    by_cases hlt : S i < S (i + 1)
    · exact ((hρ i hi.le).eventually_lt (hρ (i + 1) hi) (div_lt_div_of_pos_right hlt hSn)).mono
        fun _ h _ => h
    · exact Filter.Eventually.of_forall fun _ h => absurd h hlt
  have e2 : ∀ᶠ w : ℝ × ℝ in 𝓝 0, ∀ i ∈ Finset.Ioo 0 n, |c w i| < δ ∧ 0 < β i * D i w := by
    rw [Filter.eventually_all_finset]
    intro i hi
    have hi := Finset.mem_Ioo.1 hi
    have := (hc i hi.1 hi.2).abs
    rw [abs_zero] at this
    exact (this.eventually_lt_const hδ).and (((hD i).const_mul (β i)).eventually_const_lt (by
      have := mul_pos (mul_self_pos.2 (hβ i hi.1 hi.2)) hSn
      linarith))
  filter_upwards [e1, e2] with w h1 h2 hside
  refine ⟨c w, ρ w, by simp [ρ], by simp [ρ, hn.ne'], fun i hi => ?_, fun i hi0 hin => ?_⟩
  · rcases hS i hi with h | ⟨hi0, hin, hSi⟩
    · exact (h1 i (Finset.mem_range.2 hi) h).le
    · have h4 := (h2 i (Finset.mem_Ioo.2 ⟨hi0, hi⟩)).2
      have h5 := hside i hin hSi
      have h6 := hβ i hi0 hi
      simp only [ρ, hi0.ne', hi.ne, hin, hn.ne', if_true, if_false]
      rw [← mul_div_mul_left _ _ h6, div_le_one h4, hSi]
      simp only [D]
      nlinarith
  obtain ⟨h3, h4'⟩ := h2 i (Finset.mem_Ioo.2 ⟨hi0, hin⟩)
  have h4 : D i w ≠ 0 := fun h => by simp [h] at h4'
  refine ⟨h3, ?_, ?_⟩
  · simp only [c, ρ, hi0.ne', hin.ne, if_false]
    field_simp
    simp only [D]
    ring
  · simp only [c, ρ, hi0.ne', hin.ne, if_false]
    field_simp
theorem OMA.strip (m : ℕ) (u e ν d : ℕ → Space) (S α β : ℕ → ℝ) (hS0 : S 0 = 0)
    (hS : ∀ i < m + 1, S i < S (i + 1) ∨ 0 < i ∧ i + 1 = m + 1 ∧ S i = S (m + 1))
    (he : ∀ i < m + 1, ‖e i‖ = 1) (hν : ∀ i < m + 1, ‖ν i‖ = 1) (ho : ∀ i < m + 1, ⟪e i, ν i⟫ = 0)
    (hu : ∀ i < m + 1, u (i + 1) = u i + (S (i + 1) - S i) • e i)
    (hβ : ∀ i, 0 < i → i < m + 1 → β i ≠ 0)
    (hd1 : ∀ i, 0 < i → i < m + 1 → d i = α i • e i + β i • ν i)
    (hd2 : ∀ i < m, d (i + 1) = α (i + 1) • e i + β (i + 1) • ν i) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 0,
      (∀ i, i + 1 = m + 1 → S i = S (m + 1) → 0 ≤ β i * (β i * w.1 - α i * w.2)) →
      ∃ q : ℕ → Space, q 0 = u 0 ∧
      q (m + 1) = u (m + 1) + w.1 • e m + w.2 • ν m ∧
      (∀ i, 0 < i → i < m + 1 → ∃ c : ℝ, |c| < δ ∧ q i = u i + c • d i) ∧
      ∑ i ∈ Finset.range (m + 1), ‖q (i + 1) - q i‖ = √((S (m + 1) + w.1) ^ 2 + w.2 ^ 2) := by
  filter_upwards [OMA.strip_crossings (m + 1) S α β m.succ_pos hS0 hS hβ hδ] with w hw hside
  obtain ⟨c, ρ, hρ0, hρ1, hρ, hc⟩ := hw hside
  let q : ℕ → Space := fun i => if i = 0 then u 0 else if i = m + 1 then
    u (m + 1) + w.1 • e m + w.2 • ν m else u i + c i • d i
  have q1 : ∀ i < m + 1, q i = u i + (ρ i * (S (m + 1) + w.1) - S i) • e i +
      (ρ i * w.2) • ν i := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · simp [q, hρ0, hS0]
    · obtain ⟨-, h1, h2⟩ := hc i h0 hi
      simp only [q, h0.ne', hi.ne, if_false]
      rw [hd1 i h0 hi, ← h1, ← h2]
      module
  have q2 : ∀ i < m + 1, q (i + 1) = u (i + 1) +
      (ρ (i + 1) * (S (m + 1) + w.1) - S (i + 1)) • e i + (ρ (i + 1) * w.2) • ν i := by
    intro i hi
    by_cases h : i = m
    · subst h
      simp only [q, Nat.succ_ne_zero, if_true, if_false, hρ1]
      module
    · obtain ⟨-, h1, h2⟩ := hc (i + 1) i.succ_pos (by omega)
      have h3 : i + 1 ≠ m + 1 := by omega
      simp only [q, Nat.succ_ne_zero, h3, if_false]
      rw [hd2 i (by omega), ← h1, ← h2]
      module
  refine ⟨q, by simp [q], by simp [q], fun i h0 hi => ⟨c i, (hc i h0 hi).1, by
    simp [q, h0.ne', hi.ne]⟩, ?_⟩
  rw [OMA.strip_length (m + 1) q e ν ρ (S (m + 1) + w.1) w.2 he hν ho (fun i hi => ?_) hρ, hρ0, hρ1,
    sub_zero, one_mul]
  rw [q1 i hi, q2 i hi, hu i hi]
  module
theorem OMA.surfaceDist_eq_of_face {S F : Set Space} (hF : Convex ℝ F) (hFS : F ⊆ S)
    (hfin : ∀ x y : S, surfaceEDist S x y ≠ ⊤) (x y : S) (hx : (x : Space) ∈ F)
    (hy : (y : Space) ∈ F) : surfaceDist S x y = dist (x : Space) y :=
  (OMA.eq_lineMap_of_segment_subset x y
    (fun _ ht => hFS (hF.lineMap_mem hx hy ht)) hfin).1
theorem OMA.surfaceDist_triangle_aux {S : Set Space} (hfin : ∀ x y : S, surfaceEDist S x y ≠ ⊤)
    (x y z : S) : surfaceDist S x z ≤ surfaceDist S x y + surfaceDist S y z := by
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin x y, hfin y z⟩)
    (OMA.surfaceEDist_triangle_aux S x y z)
  rwa [ENNReal.toReal_add (hfin x y) (hfin y z)] at this
theorem OMA.surfaceDist_le_sum {S : Set Space} (hfin : ∀ x y : S, surfaceEDist S x y ≠ ⊤)
    (q : ℕ → S) (F : ℕ → Set Space) (hF : ∀ i, Convex ℝ (F i)) (hFS : ∀ i, F i ⊆ S) (n : ℕ)
    (h1 : ∀ i < n, (q i : Space) ∈ F i) (h2 : ∀ i < n, (q (i + 1) : Space) ∈ F i) (hn : 0 < n) :
    surfaceDist S (q 0) (q n) ≤ ∑ i ∈ Finset.range n, ‖(q (i + 1) : Space) - q i‖ := by
  have key : ∀ i < n, surfaceDist S (q i) (q (i + 1)) = ‖(q (i + 1) : Space) - q i‖ := by
    intro i hi
    rw [OMA.surfaceDist_eq_of_face (hF i) (hFS i) hfin _ _ (h1 i hi) (h2 i hi), dist_comm,
      dist_eq_norm]
  induction n, hn using Nat.le_induction with
  | base => rw [Finset.sum_range_one, ← key 0 (by omega)]
  | succ k hk ih =>
    rw [Finset.sum_range_succ, ← key k (by omega)]
    exact (OMA.surfaceDist_triangle_aux hfin _ (q k) _).trans (add_le_add
      (ih (fun i hi => h1 i (by omega)) (fun i hi => h2 i (by omega))
        (fun i hi => key i (by omega))) le_rfl)
theorem OMA.hasDerivAt_norm_add_smul {a d : Space} (ha : a ≠ 0) :
    HasDerivAt (fun c : ℝ => ‖a + c • d‖) (⟪a, d⟫ / ‖a‖) 0 := by
  have h0 : (0 : ℝ) < ‖a‖ := norm_pos_iff.2 ha
  have h1 : HasDerivAt (fun c : ℝ => ‖a‖ ^ 2 + 2 * ⟪a, d⟫ * c + ‖d‖ ^ 2 * c ^ 2)
      (2 * ⟪a, d⟫) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_mul (2 * ⟪a, d⟫)).const_add (‖a‖ ^ 2)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (‖d‖ ^ 2))
    simp only [id_eq, mul_one, Nat.cast_ofNat, Nat.add_one_sub_one,
      pow_one, mul_zero, add_zero] at this
    exact this
  have h2 := h1.sqrt (by simpa using ha)
  have e : (fun c : ℝ => ‖a + c • d‖) =
      fun c : ℝ => √(‖a‖ ^ 2 + 2 * ⟪a, d⟫ * c + ‖d‖ ^ 2 * c ^ 2) := by
    funext c
    rw [← Real.sqrt_sq (norm_nonneg (a + c • d)), norm_add_sq_real, inner_smul_right, norm_smul,
      mul_pow, Real.norm_eq_abs, sq_abs]
    congr 1
    ring
  rw [e]
  convert h2 using 1
  simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Real.sqrt_sq h0.le]
  field_simp
theorem OMA.fold_law {p q u d : Space} (hp : u - p ≠ 0) (hq : q - u ≠ 0)
    (hmin : ∀ᶠ c : ℝ in 𝓝 0, dist p u + dist u q ≤ dist p (u + c • d) + dist (u + c • d) q) :
    ⟪‖u - p‖⁻¹ • (u - p), d⟫ = ⟪‖q - u‖⁻¹ • (q - u), d⟫ := by
  have h1 := OMA.hasDerivAt_norm_add_smul (d := d) hp
  have h2 := OMA.hasDerivAt_norm_add_smul (a := u - q) (d := d) (by
    intro h; exact hq (by rw [← neg_sub, h, neg_zero]))
  have h3 := h1.add h2
  have hloc : IsLocalMin ((fun c : ℝ => ‖u - p + c • d‖) + fun c : ℝ => ‖u - q + c • d‖) 0 := by
    refine hmin.mono fun c hc => ?_
    simp only [Pi.add_apply, zero_smul, add_zero]
    rw [dist_comm p u, dist_comm p, dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm] at hc
    rwa [show u - p + c • d = u + c • d - p by abel, show u - q + c • d = u + c • d - q by abel]
  have h4 := hloc.hasDerivAt_eq_zero h3
  rw [real_inner_smul_left, real_inner_smul_left, ← neg_sub u q, norm_neg, inner_neg_left]
  rw [div_eq_inv_mul, div_eq_inv_mul] at h4
  linarith
theorem OMA.fold_law_of_minimizing {S F G : Set Space} (hF : Convex ℝ F) (hFS : F ⊆ S)
    (hG : Convex ℝ G) (hGS : G ⊆ S) (hfin : ∀ x y : S, surfaceEDist S x y ≠ ⊤) (p u q : S)
    (hpF : (p : Space) ∈ F) (huF : (u : Space) ∈ F) (huG : (u : Space) ∈ G) (hqG : (q : Space) ∈ G)
    (hadd : surfaceDist S p q = surfaceDist S p u + surfaceDist S u q) (d : Space)
    (hd : ∀ᶠ c : ℝ in 𝓝 0, (u : Space) + c • d ∈ F ∩ G) (hp : (u : Space) - p ≠ 0)
    (hq : (q : Space) - u ≠ 0) :
    ⟪‖(u : Space) - p‖⁻¹ • ((u : Space) - p), d⟫ = ⟪‖(q : Space) - u‖⁻¹ • ((q : Space) - u), d⟫ := by
  refine OMA.fold_law hp hq (hd.mono fun c hc => ?_)
  have h := OMA.surfaceDist_triangle_aux hfin p ⟨_, hFS hc.1⟩ q
  rw [hadd, OMA.surfaceDist_eq_of_face hF hFS hfin p u hpF huF,
    OMA.surfaceDist_eq_of_face hG hGS hfin u q huG hqG,
    OMA.surfaceDist_eq_of_face hF hFS hfin p ⟨_, hFS hc.1⟩ hpF hc.1,
    OMA.surfaceDist_eq_of_face hG hGS hfin ⟨_, hFS hc.1⟩ q hc.2 hqG] at h
  exact h
theorem OMA.next_frame {e ν e' d : Space} {α β : ℝ} (he : ‖e‖ = 1) (hν : ‖ν‖ = 1)
    (ho : ⟪e, ν⟫ = 0) (hd : d = α • e + β • ν) (hβ : β ≠ 0) (he' : ‖e'‖ = 1)
    (hfold : ⟪e, d⟫ = ⟪e', d⟫) :
    ∃ ν' : Space, ‖ν'‖ = 1 ∧ ⟪e', ν'⟫ = 0 ∧ d = α • e' + β • ν' := by
  have h1 : ⟪e, d⟫ = α := by
    rw [hd, inner_add_right, inner_smul_right, inner_smul_right, ho, real_inner_self_eq_norm_sq, he]
    ring
  have h2 : ‖d‖ ^ 2 = α ^ 2 + β ^ 2 := by
    rw [hd, norm_add_sq_real, inner_smul_left, inner_smul_right, ho, norm_smul, norm_smul, he, hν,
      mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  have h3 : ⟪e', d⟫ = α := hfold ▸ h1
  refine ⟨β⁻¹ • (d - α • e'), ?_, ?_, ?_⟩
  · have h4 : ‖d - α • e'‖ ^ 2 = β ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, real_inner_comm, h3, h2, norm_smul, he', mul_one,
        Real.norm_eq_abs, sq_abs]
      ring
    have h5 : ‖d - α • e'‖ = |β| := by
      rw [← Real.sqrt_sq (norm_nonneg (d - α • e')), h4, Real.sqrt_sq_eq_abs]
    rw [norm_smul, h5, norm_inv, Real.norm_eq_abs, inv_mul_cancel₀ (abs_ne_zero.2 hβ)]
  · rw [inner_smul_right, inner_sub_right, inner_smul_right, h3, real_inner_self_eq_norm_sq, he']
    ring
  · rw [smul_inv_smul₀ hβ]
    abel
theorem OMA.shortcut_trig {a b τ : ℝ} (ha : 0 < Real.cos a) (hb : 0 < Real.cos b)
    (hτ : 0 < Real.cos τ) (h1 : 0 ≤ Real.sin (τ - a)) (h2 : 0 ≤ Real.sin (τ - b)) :
    Real.sin (a + b) / (Real.cos a * Real.cos b) <
      Real.cos (τ - a) / Real.cos a + Real.cos (τ - b) / Real.cos b := by
  rw [Real.sin_sub] at h1 h2
  rw [Real.sin_add, Real.cos_sub, Real.cos_sub, div_add_div _ _ ha.ne' hb.ne']
  refine div_lt_div_of_pos_right ?_ (mul_pos ha hb)
  have h3 := Real.sin_sq_add_cos_sq τ
  have h4 : Real.sin τ < 1 := by nlinarith [Real.sin_le_one τ]
  have h5 : Real.cos τ * (Real.sin a * Real.cos b + Real.cos a * Real.sin b) ≤
      2 * Real.sin τ * (Real.cos a * Real.cos b) := by nlinarith
  have hab := mul_pos ha hb
  have h6 : (1 - Real.sin τ) * (Real.cos τ * (Real.sin a * Real.cos b + Real.cos a * Real.sin b)) ≤
      (1 - Real.sin τ) * (2 * Real.sin τ * (Real.cos a * Real.cos b)) :=
    mul_le_mul_of_nonneg_left h5 (by linarith)
  have h7 : Real.cos τ * ((1 - Real.sin τ) * (Real.sin a * Real.cos b + Real.cos a * Real.sin b)) <
      Real.cos τ * (2 * Real.cos τ * (Real.cos a * Real.cos b)) := by
    have : (1 - Real.sin τ) * (Real.cos a * Real.cos b) > 0 := mul_pos (by linarith) hab
    have h8 : Real.cos τ * (2 * Real.cos τ * (Real.cos a * Real.cos b)) =
        2 * (1 + Real.sin τ) * ((1 - Real.sin τ) * (Real.cos a * Real.cos b)) := by
      linear_combination 2 * (Real.cos a * Real.cos b) * h3
    rw [h8]
    nlinarith
  have h9 := lt_of_mul_lt_mul_left h7 hτ.le
  linarith
theorem OMA.vertex_shortcut {ξ f g η : Space} (h1 : ‖ξ‖ = 1) (hf : ‖f‖ = 1) (hg : ‖g‖ = 1)
    (h2 : ‖η‖ = 1) (hang : InnerProductGeometry.angle ξ f + InnerProductGeometry.angle f g +
      InnerProductGeometry.angle g η < Real.pi) :
    ∃ c : ℝ, 0 < c ∧ ∃ c' : ℝ, 0 < c' ∧ ‖ξ - c • f‖ + ‖c • f - c' • g‖ + ‖c' • g - η‖ < 2 := by
  have cosang : ∀ {u v : Space}, ‖u‖ = 1 → ‖v‖ = 1 →
      Real.cos (InnerProductGeometry.angle u v) = ⟪u, v⟫ := by
    intro u v hu hv
    rw [InnerProductGeometry.cos_angle, hu, hv]
    simp
  have c1 := cosang h1 hf
  have c2 := cosang hf hg
  have c3 := cosang hg h2
  have n1 := InnerProductGeometry.angle_nonneg ξ f
  have n2 := InnerProductGeometry.angle_nonneg f g
  have n3 := InnerProductGeometry.angle_nonneg g η
  set A1 := InnerProductGeometry.angle ξ f
  set A2 := InnerProductGeometry.angle f g
  set A3 := InnerProductGeometry.angle g η
  set τ := (A1 + A2 + A3) / 2 with hτ
  set a := τ - A1 with ha
  set b := τ - A3 with hb
  have hπ := Real.pi_pos
  have ca : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have cb : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have cτ : 0 < Real.cos τ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have e1 : τ - a = A1 := by rw [ha]; ring
  have e3 : τ - b = A3 := by rw [hb]; ring
  have e2 : a + b = A2 := by rw [ha, hb, hτ]; ring
  have key := OMA.shortcut_trig ca cb cτ
    (by rw [e1]; exact Real.sin_nonneg_of_nonneg_of_le_pi n1 (by linarith))
    (by rw [e3]; exact Real.sin_nonneg_of_nonneg_of_le_pi n3 (by linarith))
  rw [e1, e3, c1, c3] at key
  have hN : ‖(Real.cos a)⁻¹ • f - (Real.cos b)⁻¹ • g‖ =
      Real.sin (a + b) / (Real.cos a * Real.cos b) := by
    have hs : 0 ≤ Real.sin (a + b) := by
      rw [e2]; exact Real.sin_nonneg_of_nonneg_of_le_pi n2 (by linarith)
    rw [← Real.sqrt_sq (norm_nonneg ((Real.cos a)⁻¹ • f - (Real.cos b)⁻¹ • g)),
      ← Real.sqrt_sq (div_nonneg hs (mul_pos ca cb).le)]
    congr 1
    rw [norm_sub_sq_real, inner_smul_left, inner_smul_right, ← c2, ← e2, norm_smul, norm_smul, hf, hg,
      Real.cos_add, Real.sin_add, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
    have t1 := Real.sin_sq_add_cos_sq a
    have t2 := Real.sin_sq_add_cos_sq b
    simp only [RCLike.conj_to_real]
    field_simp
    linear_combination (-Real.cos b ^ 2) * t1 - Real.cos a ^ 2 * t2
  have hξ : ξ ≠ 0 := by intro h; simp [h] at h1
  have hη : η ≠ 0 := by intro h; simp [h] at h2
  have d1 := OMA.hasDerivAt_norm_add_smul (d := -((Real.cos a)⁻¹ • f)) hξ
  have d3 := OMA.hasDerivAt_norm_add_smul (d := -((Real.cos b)⁻¹ • g)) hη
  have d2 := (hasDerivAt_id (0 : ℝ)).mul_const ‖(Real.cos a)⁻¹ • f - (Real.cos b)⁻¹ • g‖
  have d := (d1.add d2).add d3
  rw [hN, h1, h2, inner_neg_right, inner_neg_right, inner_smul_right, inner_smul_right,
    real_inner_comm g η] at d
  have hneg : -((Real.cos a)⁻¹ * ⟪ξ, f⟫) / 1 + 1 * (Real.sin (a + b) / (Real.cos a * Real.cos b)) +
      -((Real.cos b)⁻¹ * ⟪g, η⟫) / 1 < 0 := by
    rw [div_eq_inv_mul _ (Real.cos a), div_eq_inv_mul _ (Real.cos b)] at key
    linarith
  have hev := ((hasDerivAt_iff_tendsto_slope.1 d).mono_left
    (nhdsWithin_mono 0 (fun x hx => ne_of_gt hx : Ioi (0 : ℝ) ⊆ {0}ᶜ))).eventually_lt_const hneg
  obtain ⟨h, hs, h0⟩ := (hev.and self_mem_nhdsWithin).exists
  have h0 : 0 < h := h0
  rw [slope_def_field, sub_zero, div_lt_iff₀ h0, zero_mul, sub_neg] at hs
  simp only [Pi.add_apply, id_eq, zero_smul, add_zero, zero_mul, h1, h2] at hs
  refine ⟨h * (Real.cos a)⁻¹, by positivity, h * (Real.cos b)⁻¹, by positivity, ?_⟩
  have g1 : ξ - (h * (Real.cos a)⁻¹) • f = ξ + h • -((Real.cos a)⁻¹ • f) := by module
  have g2 : (h * (Real.cos a)⁻¹) • f - (h * (Real.cos b)⁻¹) • g =
      h • ((Real.cos a)⁻¹ • f - (Real.cos b)⁻¹ • g) := by module
  have g3 : (h * (Real.cos b)⁻¹) • g - η = -(η + h • -((Real.cos b)⁻¹ • g)) := by module
  rw [g1, g2, g3, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos h0, hN]
  linarith
theorem OMA.trihedral_lt {x y z : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hli : LinearIndependent ℝ ![x, y, z]) :
    InnerProductGeometry.angle x y + InnerProductGeometry.angle y z +
      InnerProductGeometry.angle x z < 2 * Real.pi := by
  have cosang : ∀ {u v : Space}, ‖u‖ = 1 → ‖v‖ = 1 →
      Real.cos (InnerProductGeometry.angle u v) = ⟪u, v⟫ := by
    intro u v hu hv
    rw [InnerProductGeometry.cos_angle, hu, hv]
    simp
  have tri := InnerProductGeometry.angle_le_angle_add_angle x (-z) y
  rw [InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle_neg_left,
    InnerProductGeometry.angle_comm z y] at tri
  have c1 := cosang hx hy
  have c2 := cosang hy hz
  have c3 := cosang hx hz
  set A := InnerProductGeometry.angle x y
  set B := InnerProductGeometry.angle y z
  set C := InnerProductGeometry.angle x z
  refine lt_of_le_of_ne (by linarith) fun heq => ?_
  have h1 : Real.cos A = Real.cos (B + C) := by
    rw [show A = 2 * Real.pi - (B + C) by linarith, Real.cos_two_pi_sub]
  rw [Real.cos_add] at h1
  have s2 := Real.sin_sq_add_cos_sq B
  have s3 := Real.sin_sq_add_cos_sq C
  have rel := Fintype.linearIndependent_iff.1 hli
  have nz : ∀ p q r : ℝ, ‖p • x + q • y + r • z‖ ^ 2 =
      p ^ 2 + q ^ 2 + r ^ 2 + 2 * p * q * Real.cos A + 2 * q * r * Real.cos B +
        2 * p * r * Real.cos C := by
    intro p q r
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_left]
    simp only [inner_smul_left, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      RCLike.conj_to_real, hx, hy, hz, c1, c2, c3]
    ring
  have zero : ∀ p q r : ℝ, p ^ 2 + q ^ 2 + r ^ 2 + 2 * p * q * Real.cos A +
      2 * q * r * Real.cos B + 2 * p * r * Real.cos C = 0 → p = 0 ∧ q = 0 := by
    intro p q r h
    rw [← nz] at h
    have h' : p • x + q • y + r • z = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
    have := rel ![p, q, r] (by simpa [Fin.sum_univ_three] using h')
    exact ⟨by simpa using this 0, by simpa using this 1⟩
  have k1 := (zero (Real.sin B) (Real.sin C)
    (-(Real.sin B * Real.cos C + Real.sin C * Real.cos B)) (by
      rw [h1]
      linear_combination (-(Real.sin C) ^ 2) * s2 - (Real.sin B) ^ 2 * s3)).1
  have k2 := (zero 0 1 (-Real.cos B) (by
    rw [k1] at s2
    linear_combination -s2)).2
  exact one_ne_zero k2
theorem OMA.angle_split {f g : Space} {a b : ℝ} (hf : f ≠ 0) (hg : g ≠ 0) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a • f + b • g ≠ 0) :
    InnerProductGeometry.angle f (a • f + b • g) + InnerProductGeometry.angle (a • f + b • g) g =
      InnerProductGeometry.angle f g := by
  rcases ha.eq_or_lt with rfl | ha
  · rcases hb.eq_or_lt with rfl | hb
    · simp at h
    · rw [zero_smul, zero_add, InnerProductGeometry.angle_smul_right_of_pos _ _ hb,
        InnerProductGeometry.angle_smul_left_of_pos _ _ hb, InnerProductGeometry.angle_self hg,
        add_zero]
  · rcases hb.eq_or_lt with rfl | hb
    · rw [zero_smul, add_zero, InnerProductGeometry.angle_smul_right_of_pos _ _ ha,
        InnerProductGeometry.angle_smul_left_of_pos _ _ ha, InnerProductGeometry.angle_self hf,
        zero_add]
    · have := InnerProductGeometry.angle_eq_angle_add_add_angle_add (a • f)
        (smul_ne_zero hb.ne' hg)
      rw [InnerProductGeometry.angle_smul_left_of_pos _ _ ha,
        InnerProductGeometry.angle_smul_right_of_pos _ _ hb,
        InnerProductGeometry.angle_smul_left_of_pos _ _ ha,
        InnerProductGeometry.angle_smul_left_of_pos _ _ hb] at this
      rw [this, InnerProductGeometry.angle_comm g]
theorem OMA.simple_vertex_shortcut {f₁ f₂ f₃ ξ η : Space} (h1 : ‖f₁‖ = 1) (h2 : ‖f₂‖ = 1)
    (h3 : ‖f₃‖ = 1) (hli : LinearIndependent ℝ ![f₁, f₂, f₃]) (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1)
    {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (eξ : ξ = a • f₁ + b • f₂) (eη : η = c • f₂ + d • f₃) :
    ∃ r : ℝ, 0 < r ∧ ∃ s : ℝ, 0 < s ∧
      (‖ξ - r • f₂‖ + ‖r • f₂ - s • f₂‖ + ‖s • f₂ - η‖ < 2 ∨
        ‖ξ - r • f₁‖ + ‖r • f₁ - s • f₃‖ + ‖s • f₃ - η‖ < 2) := by
  have n0 : ∀ {u : Space}, ‖u‖ = 1 → u ≠ 0 := by
    intro u hu h
    simp [h] at hu
  have t := OMA.trihedral_lt h1 h2 h3 hli
  have s1 := OMA.angle_split (n0 h1) (n0 h2) ha hb (eξ ▸ n0 hξ)
  have s2 := OMA.angle_split (n0 h2) (n0 h3) hc hd (eη ▸ n0 hη)
  rw [← eξ] at s1
  rw [← eη] at s2
  by_cases h : InnerProductGeometry.angle ξ f₂ + InnerProductGeometry.angle f₂ η < Real.pi
  · obtain ⟨r, hr, s, hs, hlt⟩ := OMA.vertex_shortcut hξ h2 h2 hη
      (by rw [InnerProductGeometry.angle_self (n0 h2)]; linarith)
    exact ⟨r, hr, s, hs, Or.inl hlt⟩
  · push Not at h
    obtain ⟨r, hr, s, hs, hlt⟩ := OMA.vertex_shortcut hξ h1 h3 hη
      (by rw [InnerProductGeometry.angle_comm ξ, InnerProductGeometry.angle_comm f₃]; linarith)
    exact ⟨r, hr, s, hs, Or.inr hlt⟩
theorem OMA.dense_generic_offsets {ι : Type*} [Finite ι] (n : ι → StrongDual ℝ Space) :
    Dense {b : ι → ℝ | ∀ x : Space, LinearIndepOn ℝ n {i | n i x = b i}} := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ I : Set ι, ∃ U : Set (ι → ℝ), IsOpen U ∧ Dense U ∧
      ∀ b ∈ U, ∀ x : Space, (∀ i ∈ I, n i x = b i) → LinearIndepOn ℝ n I := by
    intro I
    by_cases hI : LinearIndepOn ℝ n I
    · exact ⟨univ, isOpen_univ, dense_univ, fun _ _ _ _ => hI⟩
    obtain ⟨s, g, hs, j, hj, hgj⟩ := not_linearIndependent_iff.1 hI
    have hcont : Continuous fun b : ι → ℝ => ∑ i ∈ s, g i * b i :=
      continuous_finsetSum s fun i _ => continuous_const.mul (continuous_apply (i : ι))
    refine ⟨{b | ∑ i ∈ s, g i * b i ≠ 0}, isOpen_ne_fun hcont continuous_const, ?_, ?_⟩
    · intro b
      by_cases hb : ∑ i ∈ s, g i * b i = 0
      · have ht : Filter.Tendsto (fun t : ℝ => b + t • (Pi.single (j : ι) (1 : ℝ) : ι → ℝ)) (𝓝[≠] 0)
            (𝓝 b) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds ?_
          exact (continuous_const.add (continuous_id.smul continuous_const) : Continuous fun t : ℝ =>
            b + t • (Pi.single (j : ι) (1 : ℝ) : ι → ℝ)).tendsto' 0 b (by simp)
        refine mem_closure_of_tendsto ht (eventually_mem_nhdsWithin.mono fun t ht => ?_)
        have ht : t ≠ 0 := ht
        have : ∑ i ∈ s, g i * (b + t • (Pi.single (j : ι) (1 : ℝ) : ι → ℝ)) i = t * g j := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, hb,
            zero_add]
          rw [Finset.sum_eq_single_of_mem j hj]
          · simp [mul_comm]
          · intro i _ hij
            rw [Pi.single_eq_of_ne (fun h => hij (Subtype.ext h))]
            simp
        change ∑ i ∈ s, g i * (b + t • (Pi.single (j : ι) (1 : ℝ) : ι → ℝ)) i ≠ 0
        rw [this]
        exact mul_ne_zero ht hgj
      · exact subset_closure hb
    · intro b hb x hx
      refine absurd ?_ hb
      have := congrArg (fun f : StrongDual ℝ Space => f x) hs
      simp only [sum_apply, smul_apply, smul_eq_mul,
        zero_apply] at this
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => by rw [hx i i.2]
  choose U hUo hUd hU using key
  exact (dense_iInter_of_isOpen hUo hUd).mono fun b hb x =>
    hU _ b (mem_iInter.1 hb _) x fun i hi => hi
def OMA.IsSimplePolytope (P : Set Space) : Prop :=
  IsCompact P ∧ (0 : Space) ∈ interior P ∧ ∃ s : Finset ((StrongDual ℝ Space) × ℝ),
    (∀ q ∈ s, 0 < q.2) ∧ P = {x | ∀ q ∈ s, q.1 x ≤ q.2} ∧
      ∀ x : Space, LinearIndepOn ℝ Prod.fst {q : (StrongDual ℝ Space) × ℝ | q ∈ s ∧ q.1 x = q.2}
theorem OMA.IsSimplePolytope.isPolytope {P : Set Space} (h : OMA.IsSimplePolytope P) :
    OMA.IsPolytope P := ⟨h.1, h.2.1, h.2.2.imp fun _ hs => hs.2.1⟩
theorem OMA.exists_simple_polytope (K : Set Space) (hK : IsCompact K) (hc : Convex ℝ K)
    (h0 : (0 : Space) ∈ interior K) (c : ℝ) (hc1 : 1 < c) :
    ∃ P, OMA.IsSimplePolytope P ∧ K ⊆ P ∧ P ⊆ c • K := by
  classical
  obtain ⟨c₁, h1, h1c⟩ := exists_between hc1
  have hc₁ : 0 < c₁ := by linarith
  have hc0 : 0 < c := by linarith
  obtain ⟨P, ⟨hPc, hP0, s, hs⟩, hKP, hPK⟩ := OMA.exists_polytope K hK hc h0 c₁ h1
  have hnn : ∀ q ∈ s, 0 ≤ q.2 := fun q hq => by
    have : (0 : Space) ∈ P := interior_subset hP0
    rw [hs] at this
    simpa using this q hq
  set l : ℝ := c / c₁ with hl
  have hl1 : 1 < l := (one_lt_div hc₁).2 h1c
  let t := s.filter fun q => 0 < q.2
  have ht : ∀ q ∈ s, q ∉ t → q.1 = 0 := by
    intro q hq hqt
    have hq2 : q.2 = 0 := le_antisymm (not_lt.1 fun h => hqt (Finset.mem_filter.2 ⟨hq, h⟩)) (hnn q hq)
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_interior _ hP0
    have hsmall : ∀ v : Space, q.1 v ≤ 0 := by
      intro v
      have hv : 0 < ε / 2 / (‖v‖ + 1) := by positivity
      have hm : (ε / 2 / (‖v‖ + 1)) • v ∈ P := interior_subset (hb (by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hv, div_mul_eq_mul_div,
          div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg v]))
      rw [hs] at hm
      have := hm q hq
      rw [map_smul, smul_eq_mul, hq2] at this
      by_contra hlt
      push Not at hlt
      have := mul_pos hv hlt
      linarith
    ext v
    have a := hsmall v
    have b := hsmall (-v)
    rw [map_neg] at b
    simp only [zero_apply]
    linarith
  have hopen : IsOpen {b : t → ℝ | ∀ i : t, i.1.2 < b i ∧ b i < l * i.1.2} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => (isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (continuous_apply i) continuous_const)
  obtain ⟨b, hb, hgen⟩ := (OMA.dense_generic_offsets fun i : t => i.1.1).inter_open_nonempty _ hopen
    ⟨fun i => (1 + l) / 2 * i.1.2, fun i => by
      have := (Finset.mem_filter.1 i.2).2
      constructor <;> nlinarith⟩
  let φ : t → (StrongDual ℝ Space) × ℝ := fun i => (i.1.1, b i)
  set P' : Set Space := {x | ∀ q ∈ Finset.univ.image φ, q.1 x ≤ q.2} with hP'
  have hPP : P ⊆ P' := by
    intro x hx q hq
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
    rw [hs] at hx
    exact (hx i.1 (Finset.mem_filter.1 i.2).1).trans (hb i).1.le
  have hl0 : 0 < l := by linarith
  have hPl : P' ⊆ l • P := by
    intro x hx
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hl0.ne', hs]
    intro q hq
    by_cases hqt : q ∈ t
    · have h2 := hx (φ ⟨q, hqt⟩) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have h3 := (hb ⟨q, hqt⟩).2
      rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ hl0]
      exact h2.trans h3.le
    · rw [ht q hq hqt]
      exact hnn q hq
  have hP'cl : IsClosed P' := by
    rw [hP', show {x : Space | ∀ q ∈ Finset.univ.image φ, q.1 x ≤ q.2} =
      ⋂ q ∈ Finset.univ.image φ, {x | q.1 x ≤ q.2} by ext; simp]
    exact isClosed_biInter fun q _ => isClosed_le q.1.continuous continuous_const
  refine ⟨P', ⟨(hPc.smul l).of_isClosed_subset hP'cl hPl, interior_mono hPP hP0,
    Finset.univ.image φ, ?_, rfl, fun x => ?_⟩, hKP.trans hPP, hPl.trans ?_⟩
  · intro q hq
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
    exact (Finset.mem_filter.1 i.2).2.trans (hb i).1
  · refine (LinearIndepOn.image_of_comp φ Prod.fst (hgen x)).mono ?_
    rintro q ⟨hq, hqx⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨i, hqx, rfl⟩
  · refine (Set.smul_set_mono hPK).trans ?_
    rw [smul_smul, hl, div_mul_cancel₀ _ hc₁.ne']
theorem OMA.third_clause_of_simple_strips
    (hfin : ∀ K : Set Space, IsCompact K → Convex ℝ K → (interior K).Nonempty →
      ∀ x y : frontier K, surfaceEDist (frontier K) x y ≠ ⊤)
    (hstrip : ∀ P, OMA.IsSimplePolytope P →
      Dense {z : frontier P | OMA.StripAt (surfaceDist (frontier P)) z})
    (K : Set Space) (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (p x y : frontier K) (γ : unitInterval → frontier K)
    (hγ : IsSegment (surfaceDist (frontier K)) x y γ) (t : unitInterval) :
    comparisonSq (surfaceDist (frontier K)) p x y t ≤ surfaceDist (frontier K) p (γ t) ^ 2 := by
  have hsimple : ∀ P, OMA.IsSimplePolytope P → OMA.FourPoint (surfaceDist (frontier P)) := by
    intro P hP
    refine OMA.fourPoint_of_dense_hinge P hP.1 hP.isPolytope.convex hP.2.1
      (hfin P hP.1 hP.isPolytope.convex ⟨0, hP.2.1⟩) fun x y p => (hstrip P hP).mono ?_
    rintro z ⟨v, hv, h⟩
    have key := OMA.dist_le_of_stripAt _ (fun x y => congrArg ENNReal.toReal
      (OMA.surfaceEDist_comm_aux _ x y)) z hv h
    exact ⟨v x, v y, v p, hv x, hv y, hv p, key x y, key x p, key y p⟩
  refine OMA.third_clause_of_polytopes (fun P hP => ?_) K hK hc hi (hfin K hK hc hi) p x y γ hγ t
  refine OMA.fourPoint_of_approx P hP.1 hP.convex hP.2.1 (hfin P hP.1 hP.convex ⟨0, hP.2.1⟩)
    fun c hc1 => ?_
  obtain ⟨P', hP', h1, h2⟩ := OMA.exists_simple_polytope P hP.1 hP.convex hP.2.1 c hc1
  exact ⟨P', hP'.1.isClosed, hP'.isPolytope.convex, h1, h2, hsimple P' hP'⟩
theorem OMA.barrier_of_hinge {D : ℝ → ℝ} {k L t : ℝ}
    (hD : ∀ᶠ s in 𝓝 t, D s ^ 2 ≤ D t ^ 2 + k * (s - t) + L ^ 2 * (s - t) ^ 2) :
    ∃ m : ℝ, ∀ᶠ s in 𝓝 t, D s ^ 2 - L ^ 2 * s ^ 2 ≤ D t ^ 2 - L ^ 2 * t ^ 2 + m * (s - t) :=
  ⟨k - 2 * L ^ 2 * t, hD.mono fun s hs => by linarith⟩
open Classical in
noncomputable def OMA.active (s : Finset ((StrongDual ℝ Space) × ℝ)) (x : Space) :
    Finset ((StrongDual ℝ Space) × ℝ) := s.filter fun q => q.1 x = q.2
theorem OMA.mem_active {s : Finset ((StrongDual ℝ Space) × ℝ)} {x : Space}
    {q : (StrongDual ℝ Space) × ℝ} : q ∈ OMA.active s x ↔ q ∈ s ∧ q.1 x = q.2 := by
  classical
  simp [OMA.active]
theorem OMA.isOpen_strict (s : Finset ((StrongDual ℝ Space) × ℝ)) :
    IsOpen {x : Space | ∀ q ∈ s, q.1 x < q.2} := by
  rw [show {x : Space | ∀ q ∈ s, q.1 x < q.2} = ⋂ q ∈ s, {x | q.1 x < q.2} by ext; simp]
  exact isOpen_biInter_finset fun q _ => isOpen_lt q.1.continuous continuous_const
theorem OMA.isClosed_polytope (s : Finset ((StrongDual ℝ Space) × ℝ)) :
    IsClosed {x : Space | ∀ q ∈ s, q.1 x ≤ q.2} := by
  rw [show {x : Space | ∀ q ∈ s, q.1 x ≤ q.2} = ⋂ q ∈ s, {x | q.1 x ≤ q.2} by ext; simp]
  exact isClosed_biInter fun q _ => isClosed_le q.1.continuous continuous_const
theorem OMA.interior_polytope (s : Finset ((StrongDual ℝ Space) × ℝ)) (hpos : ∀ q ∈ s, 0 < q.2) :
    interior {x : Space | ∀ q ∈ s, q.1 x ≤ q.2} = {x | ∀ q ∈ s, q.1 x < q.2} := by
  refine Subset.antisymm ?_ (interior_maximal (fun x hx q hq => (hx q hq).le) (OMA.isOpen_strict s))
  intro x hx q hq
  refine lt_of_le_of_ne (interior_subset hx q hq) fun he => ?_
  have ht : Filter.Tendsto (fun t : ℝ => (1 + t) • x) (𝓝[>] 0) (𝓝 x) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      (((continuous_const.add continuous_id).smul continuous_const : Continuous fun t : ℝ => (1 + t) • x).tendsto' 0 x (by simp))
  obtain ⟨t, h1, h2⟩ := ((ht.eventually (isOpen_interior.mem_nhds hx)).and
    self_mem_nhdsWithin).exists
  have h1 := interior_subset h1 q hq
  have h2 : 0 < t := h2
  rw [map_smul, smul_eq_mul, he] at h1
  nlinarith [mul_pos h2 (hpos q hq)]
theorem OMA.frontier_polytope (s : Finset ((StrongDual ℝ Space) × ℝ)) (hpos : ∀ q ∈ s, 0 < q.2) :
    frontier {x : Space | ∀ q ∈ s, q.1 x ≤ q.2} =
      {x | (∀ q ∈ s, q.1 x ≤ q.2) ∧ ∃ q ∈ s, q.1 x = q.2} := by
  rw [(OMA.isClosed_polytope s).frontier_eq, OMA.interior_polytope s hpos]
  ext x
  simp only [mem_sdiff, mem_ofPred_eq, not_forall, not_lt]
  exact and_congr_right fun h => ⟨fun ⟨q, hq, h'⟩ => ⟨q, hq, le_antisymm (h q hq) h'⟩,
    fun ⟨q, hq, h'⟩ => ⟨q, hq, h'.ge⟩⟩
theorem OMA.finrank_strongDual : Module.finrank ℝ (StrongDual ℝ Space) = 3 := by
  rw [← (LinearMap.toContinuousLinearMap : (Space →ₗ[ℝ] ℝ) ≃ₗ[ℝ] Space →L[ℝ] ℝ).finrank_eq]
  exact Subspace.dual_finrank_eq.trans finrank_euclideanSpace_fin
theorem OMA.active_linearIndependent {s : Finset ((StrongDual ℝ Space) × ℝ)}
    (hind : ∀ x : Space,
      LinearIndepOn ℝ Prod.fst {q : (StrongDual ℝ Space) × ℝ | q ∈ s ∧ q.1 x = q.2}) (x : Space) :
    LinearIndependent ℝ fun q : OMA.active s x => q.1.1 := by
  have h := (hind x).mono (t := (OMA.active s x : Set _)) fun q hq => OMA.mem_active.1 hq
  exact h
theorem OMA.exists_ball_strict (s : Finset ((StrongDual ℝ Space) × ℝ)) {x : Space}
    (hx : ∀ q ∈ s, q.1 x ≤ q.2) :
    ∃ ε > 0, ∀ y ∈ Metric.ball x ε, ∀ q ∈ s, q ∉ OMA.active s x → q.1 y < q.2 := by
  classical
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1
    (OMA.isOpen_strict (s.filter fun q => q ∉ OMA.active s x)) x (fun q hq => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
      exact lt_of_le_of_ne (hx q h1) fun h => h2 (OMA.mem_active.2 ⟨h1, h⟩))
  exact ⟨ε, hε, fun y hy q hq hqa => hb hy q (Finset.mem_filter.2 ⟨hq, hqa⟩)⟩
theorem OMA.exists_prescribed {ι : Type*} [Fintype ι] {f : ι → StrongDual ℝ Space}
    (hf : LinearIndependent ℝ f) (c : ι → ℝ) : ∃ v : Space, ∀ i, f i v = c i := by
  classical
  let T : Space →ₗ[ℝ] (ι → ℝ) := LinearMap.pi fun i => (f i).toLinearMap
  have hT : LinearMap.range T = ⊤ := by
    by_contra hne
    obtain ⟨g, hg, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    refine hg ?_
    have hsum : ∀ w : ι → ℝ, g w = ∑ i, w i * g (Pi.single i 1) := by
      intro w
      conv_lhs => rw [pi_eq_sum_univ' w]
      simp [map_sum, Pi.single]
    have h0 := Fintype.linearIndependent_iff.1 hf (fun i => g (Pi.single i 1)) (by
      ext v
      have h1 : g (T v) = 0 := hle ⟨v, rfl⟩
      rw [hsum] at h1
      simp only [sum_apply, smul_apply, smul_eq_mul, zero_apply]
      rw [← h1]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _)
    ext i
    simpa using h0 i
  obtain ⟨v, hv⟩ := LinearMap.range_eq_top.1 hT c
  exact ⟨v, fun i => congrFun hv i⟩
theorem OMA.dense_facePoints (s : Finset ((StrongDual ℝ Space) × ℝ)) (hpos : ∀ q ∈ s, 0 < q.2)
    (hind : ∀ x : Space,
      LinearIndepOn ℝ Prod.fst {q : (StrongDual ℝ Space) × ℝ | q ∈ s ∧ q.1 x = q.2}) :
    Dense {z : frontier {x : Space | ∀ q ∈ s, q.1 x ≤ q.2} | ∃! q, q ∈ s ∧ q.1 z = q.2} := by
  classical
  rw [Metric.dense_iff]
  rintro ⟨x, hx⟩ r hr
  have hx' := hx
  rw [OMA.frontier_polytope s hpos] at hx'
  obtain ⟨hxP, q₀, hq₀, hxq⟩ := hx'
  obtain ⟨ε, hε, h⟩ := OMA.exists_ball_strict s hxP
  obtain ⟨v, hv⟩ := OMA.exists_prescribed (OMA.active_linearIndependent hind x)
    fun q => if q.1 = q₀ then 0 else -1
  have ht : Filter.Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_const.add (continuous_id.smul continuous_const) : Continuous fun t : ℝ => x + t • v).tendsto' 0 x (by simp))
  obtain ⟨t, h1, h2⟩ := ((ht.eventually (Metric.ball_mem_nhds x (lt_min hε hr))).and
    self_mem_nhdsWithin).exists
  have h2 : 0 < t := h2
  have hε' := Metric.ball_subset_ball (min_le_left ε r) h1
  have hr' := Metric.ball_subset_ball (min_le_right ε r) h1
  have e0 : q₀.1 (x + t • v) = q₀.2 := by
    have := hv ⟨q₀, OMA.mem_active.2 ⟨hq₀, hxq⟩⟩
    simp only [if_true] at this
    rw [map_add, map_smul, this, smul_zero, add_zero, hxq]
  have e1 : ∀ q ∈ s, q ≠ q₀ → q.1 (x + t • v) < q.2 := by
    intro q hq hne
    by_cases hqa : q ∈ OMA.active s x
    · have := hv ⟨q, hqa⟩
      simp only [if_neg hne] at this
      rw [map_add, map_smul, this, (OMA.mem_active.1 hqa).2, smul_eq_mul]
      linarith
    · exact h _ hε' q hq hqa
  have hmem : x + t • v ∈ frontier {x : Space | ∀ q ∈ s, q.1 x ≤ q.2} := by
    rw [OMA.frontier_polytope s hpos]
    refine ⟨fun q hq => ?_, q₀, hq₀, e0⟩
    by_cases hne : q = q₀
    · rw [hne, e0]
    · exact (e1 q hq hne).le
  exact ⟨⟨x + t • v, hmem⟩, hr', q₀, ⟨hq₀, e0⟩, fun q hq =>
    by_contra fun hne => (e1 q hq.1 hne).ne hq.2⟩
theorem OMA.dist_le_surfaceDist {S : Set Space} (hfin : ∀ x y : S, surfaceEDist S x y ≠ ⊤)
    (u v : S) : dist (u : Space) v ≤ surfaceDist S u v := by
  have : edist (u : Space) v ≤ surfaceEDist S u v := le_iInf fun γ => by
    have := eVariationOn.edist_le (fun t : unitInterval => (γ t : Space)) (mem_univ 0) (mem_univ 1)
    simpa using this
  rw [dist_edist]
  exact ENNReal.toReal_mono (hfin u v) this
theorem OMA.continuous_segment {S : Set Space} (hfin : ∀ x y : S, surfaceEDist S x y ≠ ⊤)
    {x y : S} {σ : unitInterval → S} (hσ : IsSegment (surfaceDist S) x y σ) :
    Continuous fun r => (σ r : Space) := by
  refine (LipschitzWith.of_dist_le' (K := surfaceDist S x y) fun r r' => ?_).continuous
  refine (OMA.dist_le_surfaceDist hfin _ _).trans ?_
  rw [hσ.2.2, mul_comm, Subtype.dist_eq, Real.dist_eq]
theorem OMA.isSegment_sub {X : Type*} {d : X → X → ℝ} {x y : X} {γ : unitInterval → X}
    (h : IsSegment d x y γ) {a b : unitInterval} (hab : a ≤ b) :
    ∃ τ : unitInterval → X, IsSegment d (γ a) (γ b) τ ∧
      ∀ u w : unitInterval, (w : ℝ) = a + u * (b - a) → τ u = γ w := by
  have hab' : (a : ℝ) ≤ b := hab
  have hm : ∀ u : unitInterval, (a : ℝ) + u * (b - a) ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨by nlinarith [a.2.1, u.2.1], by nlinarith [b.2.2, u.2.2]⟩
  refine ⟨fun u => γ ⟨a + u * (b - a), hm u⟩, ⟨?_, ?_, fun u v => ?_⟩, fun u w hw => ?_⟩
  · exact congrArg γ (Subtype.ext (by simp))
  · exact congrArg γ (Subtype.ext (by simp))
  · rw [h.2.2, h.2.2, abs_sub_comm (a : ℝ), abs_of_nonneg (sub_nonneg.2 hab'), ← mul_assoc]
    congr 1
    change |(a : ℝ) + u * (b - a) - (a + v * (b - a))| = |(u : ℝ) - v| * (b - a)
    rw [show (a : ℝ) + u * (b - a) - (a + v * (b - a)) = (u - v) * (b - a) by ring, abs_mul,
      abs_of_nonneg (sub_nonneg.2 hab')]
  · exact congrArg γ (Subtype.ext hw.symm)
theorem OMA.segment_on_face {S F : Set Space} (hF : Convex ℝ F) (hFS : F ⊆ S)
    (hfin : ∀ x y : S, surfaceEDist S x y ≠ ⊤) {x y : S} {σ : unitInterval → S}
    (hσ : IsSegment (surfaceDist S) x y σ) {a b : unitInterval} (hab : a < b)
    (ha : (σ a : Space) ∈ F) (hb : (σ b : Space) ∈ F) (r : unitInterval) (hr : r ∈ Icc a b) :
    (σ r : Space) ∈ F ∧ (σ r : Space) =
      AffineMap.lineMap (σ a : Space) (σ b : Space) (((r : ℝ) - a) / (b - a)) := by
  have hab' : (0 : ℝ) < b - a := sub_pos.2 hab
  have h1 : (a : ℝ) ≤ r := hr.1
  have h2 : (r : ℝ) ≤ b := hr.2
  have hu : ((r : ℝ) - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hab'.le, (div_le_one hab').2 (by linarith)⟩
  obtain ⟨τ, hτ, hτr⟩ := OMA.isSegment_sub hσ hab.le
  have key := (OMA.eq_lineMap_of_segment_subset (σ a) (σ b)
    (fun t ht => hFS (hF.lineMap_mem ha hb ht)) hfin).2 τ hτ ⟨_, hu⟩
  rw [hτr ⟨_, hu⟩ r (by simp only; field_simp; ring)] at key
  exact ⟨key ▸ hF.lineMap_mem ha hb hu, key⟩
theorem OMA.exists_chain {ι : Type*} [Inhabited ι] (s : Finset ι) (T : ι → Set unitInterval)
    (hc : ∀ q ∈ s, IsClosed (T q)) (ho : ∀ q ∈ s, (T q).OrdConnected) (x : unitInterval)
    (hcov : ∀ y, x < y → ∃ q ∈ s, y ∈ T q) :
    ∃ (n : ℕ) (t : ℕ → unitInterval) (q : ℕ → ι), t 0 = x ∧ t n = 1 ∧
      ∀ i < n, t i < t (i + 1) ∧ q i ∈ s ∧ Icc (t i) (t (i + 1)) ⊆ T (q i) ∧
        ∀ r, t (i + 1) < r → r ∉ T (q i) := by
  classical
  induction s using Finset.strongInduction generalizing x with
  | H s ih =>
    rcases eq_or_lt_of_le (unitInterval.le_one' : x ≤ 1) with rfl | hx
    · exact ⟨0, fun _ => 1, fun _ => default, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    have : (𝓝[>] x).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, hx⟩
    obtain ⟨q, hq, hf⟩ : ∃ q ∈ s, ∃ᶠ y in 𝓝[>] x, y ∈ T q := by
      by_contra hno
      push Not at hno
      obtain ⟨y, hy, hxy⟩ := (((Filter.eventually_all_finset s).2 fun q hq =>
        hno q hq).and self_mem_nhdsWithin).exists
      obtain ⟨q, hq, hyq⟩ := hcov y hxy
      exact hy q hq hyq
    have hxq : x ∈ T q := (hc q hq).closure_eq ▸
      mem_closure_iff_frequently.2 (hf.filter_mono nhdsWithin_le_nhds)
    obtain ⟨b, hb, hmax⟩ := (hc q hq).isCompact.exists_isGreatest ⟨x, hxq⟩
    obtain ⟨y, hyq, hxy⟩ := (hf.and_eventually self_mem_nhdsWithin).exists
    have hxb : x < b := lt_of_lt_of_le hxy (hmax hyq)
    obtain ⟨n, t, p, h0, h1, ht⟩ := ih (s.erase q) (Finset.erase_ssubset hq)
      (fun p hp => hc p (Finset.mem_of_mem_erase hp))
      (fun p hp => ho p (Finset.mem_of_mem_erase hp)) b fun z hz => by
        obtain ⟨p, hp, hzp⟩ := hcov z (hxb.trans hz)
        refine ⟨p, Finset.mem_erase.2 ⟨?_, hp⟩, hzp⟩
        rintro rfl
        exact absurd (hmax hzp) (not_le.2 hz)
    refine ⟨n + 1, fun i => Nat.casesOn i x t, fun i => Nat.casesOn i q p, rfl, h1,
      fun i hi => ?_⟩
    cases i with
    | zero =>
      change x < t 0 ∧ q ∈ s ∧ Icc x (t 0) ⊆ T q ∧ ∀ r, t 0 < r → r ∉ T q
      rw [h0]
      exact ⟨hxb, hq, (ho q hq).out hxq hb, fun r hr hrq => absurd (hmax hrq) (not_le.2 hr)⟩
    | succ i =>
      obtain ⟨h, hps, hs⟩ := ht i (Nat.lt_of_succ_lt_succ hi)
      exact ⟨h, Finset.mem_of_mem_erase hps, hs⟩
theorem OMA.face_subset_frontier {P : Set Space} {s : Finset (StrongDual ℝ Space × ℝ)}
    (hP : P = {x | ∀ q ∈ s, q.1 x ≤ q.2}) {q : StrongDual ℝ Space × ℝ} (hq : q ∈ s)
    (h0 : q.1 ≠ 0) : {x | x ∈ P ∧ q.1 x = q.2} ⊆ frontier P := by
  rintro z ⟨hz, hzq⟩
  refine ⟨subset_closure hz, fun hi => h0 ?_⟩
  have hm : IsLocalMax q.1 z := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hi] with w hw
    rw [hP] at hw
    exact (hw q hq).trans hzq.ge
  exact hm.hasFDerivAt_eq_zero q.1.hasFDerivAt
theorem OMA.exists_face {P : Set Space} {s : Finset (StrongDual ℝ Space × ℝ)}
    (hP : P = {x | ∀ q ∈ s, q.1 x ≤ q.2}) {z : Space} (hz : z ∈ frontier P) :
    z ∈ P ∧ ∃ q ∈ s, q.1 ≠ 0 ∧ q.1 z = q.2 := by
  have hcl : IsClosed P := by
    rw [hP]
    simp only [ofPred_forall]
    exact isClosed_biInter fun q _ => isClosed_le q.1.continuous continuous_const
  have hzP : z ∈ P := hcl.frontier_subset hz
  refine ⟨hzP, ?_⟩
  by_contra hno
  push Not at hno
  refine hz.2 (mem_interior_iff_mem_nhds.2 ?_)
  have hzs : ∀ q ∈ s, q.1 z ≤ q.2 := by rw [hP] at hzP; exact hzP
  have : ∀ᶠ w in 𝓝 z, ∀ q ∈ s, q.1 w ≤ q.2 := (Filter.eventually_all_finset s).2 fun q hq => by
    by_cases h0 : q.1 = 0
    · refine Filter.Eventually.of_forall fun w => ?_
      have := hzs q hq
      rw [h0] at this ⊢
      exact this
    · exact ((q.1.continuous.tendsto z).eventually_lt_const
        (lt_of_le_of_ne (hzs q hq) (hno q hq h0))).mono fun _ h => h.le
  rw [hP]
  exact this
theorem OMA.segment_broken_line {P : Set Space} {s : Finset (StrongDual ℝ Space × ℝ)}
    (hP : P = {x | ∀ q ∈ s, q.1 x ≤ q.2})
    (hfin : ∀ x y : frontier P, surfaceEDist (frontier P) x y ≠ ⊤) {x y : frontier P}
    {σ : unitInterval → frontier P} (hσ : IsSegment (surfaceDist (frontier P)) x y σ) :
    ∃ (n : ℕ) (t : ℕ → unitInterval) (q : ℕ → StrongDual ℝ Space × ℝ), t 0 = 0 ∧ t n = 1 ∧
      ∀ i < n, t i < t (i + 1) ∧ q i ∈ s ∧ (q i).1 ≠ 0 ∧
        (∀ r ∈ Icc (t i) (t (i + 1)), (q i).1 (σ r) = (q i).2 ∧
          (σ r : Space) = AffineMap.lineMap (σ (t i) : Space) (σ (t (i + 1)) : Space)
            (((r : ℝ) - t i) / (t (i + 1) - t i))) ∧
        ∀ r, t (i + 1) < r → (q i).1 (σ r) < (q i).2 := by
  classical
  have hcP : Convex ℝ P := by
    rw [hP]
    simp only [ofPred_forall]
    exact convex_iInter₂ fun q _ => convex_halfSpace_le q.1.toLinearMap.isLinear q.2
  have hF : ∀ q : StrongDual ℝ Space × ℝ, Convex ℝ {x | x ∈ P ∧ q.1 x = q.2} := fun q =>
    hcP.inter (convex_hyperplane q.1.toLinearMap.isLinear q.2)
  have hσP : ∀ r, (σ r : Space) ∈ P := fun r => (OMA.exists_face hP (σ r).2).1
  have hface : ∀ q ∈ s.filter (fun q => q.1 ≠ 0), ∀ a b : unitInterval, a < b →
      q.1 (σ a) = q.2 → q.1 (σ b) = q.2 → ∀ r ∈ Icc a b, q.1 (σ r) = q.2 ∧ (σ r : Space) =
        AffineMap.lineMap (σ a : Space) (σ b : Space) (((r : ℝ) - a) / (b - a)) := by
    intro q hq a b hab ha hb r hr
    have hq := Finset.mem_filter.1 hq
    have := OMA.segment_on_face (hF q) (OMA.face_subset_frontier hP hq.1 hq.2) hfin hσ hab
      ⟨hσP a, ha⟩ ⟨hσP b, hb⟩ r hr
    exact ⟨this.1.2, this.2⟩
  obtain ⟨n, t, q, h0, h1, ht⟩ := OMA.exists_chain (s.filter fun q => q.1 ≠ 0)
    (fun q => {r | q.1 (σ r) = q.2})
    (fun q _ => isClosed_eq (q.1.continuous.comp (OMA.continuous_segment hfin hσ))
      continuous_const)
    (fun q hq => ⟨fun a ha b hb r hr => by
      rcases eq_or_lt_of_le (hr.1.trans hr.2) with rfl | hab
      · rwa [mem_ofPred_eq, le_antisymm hr.2 hr.1]
      · exact (hface q hq a b hab ha hb r hr).1⟩) 0
    (fun r _ => by
      obtain ⟨-, q, hq, hq0, hqr⟩ := OMA.exists_face hP (σ r).2
      exact ⟨q, Finset.mem_filter.2 ⟨hq, hq0⟩, hqr⟩)
  refine ⟨n, t, q, h0, h1, fun i hi => ?_⟩
  obtain ⟨hlt, hq, hs, hr⟩ := ht i hi
  have hqs := (Finset.mem_filter.1 hq).1
  have hle : ∀ r, (q i).1 (σ r) ≤ (q i).2 := fun r =>
    (hP.subset (hσP r) :) _ hqs
  exact ⟨hlt, hqs, (Finset.mem_filter.1 hq).2,
    hface _ hq _ _ hlt (hs (left_mem_Icc.2 hlt.le)) (hs (right_mem_Icc.2 hlt.le)),
    fun r h => lt_of_le_of_ne (hle r) (hr r h)⟩
theorem OMA.finrank_strongDual_12 : Module.finrank ℝ (StrongDual ℝ Space) = 3 := by
  have h := (LinearMap.toContinuousLinearMap : (Space →ₗ[ℝ] ℝ) ≃ₗ[ℝ] Space →L[ℝ] ℝ).finrank_eq
  rw [Module.finrank_linearMap] at h
  simpa using h.symm
theorem OMA.exists_dual_frame {l : Fin 3 → StrongDual ℝ Space} (h : LinearIndependent ℝ l) :
    (∀ v : Space, (∀ i, l i v = 0) → v = 0) ∧
      ∀ i, ∃ f : Space, ‖f‖ = 1 ∧ (∀ j, j ≠ i → l j f = 0) ∧ l i f < 0 := by
  have hfin : Module.Finite ℝ (StrongDual ℝ Space) :=
    Module.finite_of_finrank_pos (by rw [OMA.finrank_strongDual_12]; norm_num)
  have htop := h.span_eq_top_of_card_eq_finrank (by rw [OMA.finrank_strongDual_12]; simp)
  have hinj : ∀ v : Space, (∀ i, l i v = 0) → v = 0 := by
    intro v hv
    have hall : ∀ φ ∈ Submodule.span ℝ (range l), φ v = 0 := by
      intro φ hφ
      induction hφ using Submodule.span_induction with
      | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hv i
      | zero => rfl
      | add a b _ _ ha hb => simp [ha, hb]
      | smul c a _ ha => simp [ha]
    have h0 := hall (innerSL ℝ v) (by rw [htop]; trivial)
    rw [innerSL_apply_apply] at h0
    exact inner_self_eq_zero.1 h0
  refine ⟨hinj, fun i => ?_⟩
  let L : Space →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.pi fun i => (l i).toLinearMap
  have hL : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    exact fun v hv => hinj v fun j => congrFun hv j
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hL
  obtain ⟨g, hg⟩ := hs (Pi.single i (-1))
  have hgj : ∀ j, l j g = (Pi.single i (-1) : Fin 3 → ℝ) j := fun j => congrFun hg j
  have hg0 : g ≠ 0 := by
    rintro rfl
    have := hgj i
    simp at this
  have hn : 0 < ‖g‖ := norm_pos_iff.2 hg0
  refine ⟨‖g‖⁻¹ • g, ?_, fun j hj => ?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  · rw [map_smul, hgj, Pi.single_eq_of_ne hj, smul_zero]
  · rw [map_smul, hgj, Pi.single_eq_same, smul_eq_mul]
    have := inv_pos.2 hn
    linarith
theorem OMA.eventually_mem_polytope {s : Finset ((StrongDual ℝ Space) × ℝ)} {w v : Space}
    (hw : ∀ q ∈ s, q.1 w ≤ q.2) (hv : ∀ q ∈ s, q.1 w = q.2 → q.1 v ≤ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ s, q.1 (w + ε • v) ≤ q.2 := by
  rw [Filter.eventually_all_finset]
  intro q hq
  rcases (hw q hq).eq_or_lt with h | h
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε : 0 < ε := hε
    rw [map_add, map_smul, smul_eq_mul, h]
    have := mul_nonneg hε.le (neg_nonneg.2 (hv q hq h))
    linarith
  · have ht : Filter.Tendsto (fun ε : ℝ => q.1 (w + ε • v)) (𝓝[>] 0) (𝓝 (q.1 w)) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        ((q.1.continuous.comp (continuous_const.add (continuous_id.smul continuous_const)) : Continuous fun ε : ℝ => q.1 (w + ε • v)).tendsto' 0 _ (by simp))
    exact (ht.eventually_lt_const h).mono fun _ h => h.le
theorem OMA.convex_face (s : Finset ((StrongDual ℝ Space) × ℝ)) (a : (StrongDual ℝ Space) × ℝ) :
    Convex ℝ {x : Space | (∀ q ∈ s, q.1 x ≤ q.2) ∧ a.1 x = a.2} := by
  intro z hz z' hz' α β hα hβ hαβ
  have hc : ∀ c : ℝ, α * c + β * c = c := fun c => by rw [← add_mul, hαβ, one_mul]
  refine ⟨fun q hq => ?_, ?_⟩
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left (hz.1 q hq) hα
    have h2 := mul_le_mul_of_nonneg_left (hz'.1 q hq) hβ
    linarith [hc q.2]
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hz.2, hz'.2, hc]
theorem OMA.face_subset_frontier_12 {s : Finset ((StrongDual ℝ Space) × ℝ)}
    {a : (StrongDual ℝ Space) × ℝ} (ha : a ∈ s) (h0 : 0 < a.2) :
    {x : Space | (∀ q ∈ s, q.1 x ≤ q.2) ∧ a.1 x = a.2} ⊆
      frontier {x : Space | ∀ q ∈ s, q.1 x ≤ q.2} := by
  rintro x ⟨hx, hax⟩
  refine ⟨subset_closure hx, fun hi => ?_⟩
  have ht : Filter.Tendsto (fun ε : ℝ => x + ε • x) (𝓝[>] 0) (𝓝 x) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_const.add (continuous_id.smul continuous_const) : Continuous fun ε : ℝ => x + ε • x).tendsto' 0 _ (by simp))
  obtain ⟨ε, h1, h2⟩ :=
    ((ht.eventually (isOpen_interior.mem_nhds hi)).and self_mem_nhdsWithin).exists
  have h2 : 0 < ε := h2
  have h3 := interior_subset h1 a ha
  rw [map_add, map_smul, smul_eq_mul, hax] at h3
  have := mul_pos h2 h0
  linarith
theorem OMA.mem_of_mem_frontier {s : Finset ((StrongDual ℝ Space) × ℝ)} {x : Space}
    (hx : x ∈ frontier {x : Space | ∀ q ∈ s, q.1 x ≤ q.2}) : ∀ q ∈ s, q.1 x ≤ q.2 := by
  have hcl : IsClosed {x : Space | ∀ q ∈ s, q.1 x ≤ q.2} := by
    simp only [ofPred_forall]
    exact isClosed_biInter fun q _ => isClosed_le q.1.continuous continuous_const
  exact hcl.frontier_subset hx
theorem OMA.exists_active {s : Finset ((StrongDual ℝ Space) × ℝ)} {x : Space}
    (hx : x ∈ frontier {x : Space | ∀ q ∈ s, q.1 x ≤ q.2}) : ∃ q ∈ s, q.1 x = q.2 := by
  by_contra! h
  refine hx.2 (mem_interior_iff_mem_nhds.2 ?_)
  change ∀ᶠ z in 𝓝 x, ∀ q ∈ s, q.1 z ≤ q.2
  rw [Filter.eventually_all_finset]
  intro q hq
  exact ((q.1.continuous.tendsto x).eventually_lt_const
    (lt_of_le_of_ne (OMA.mem_of_mem_frontier hx q hq) (h q hq))).mono fun _ h => h.le
theorem OMA.exists_common_face {s : Finset ((StrongDual ℝ Space) × ℝ)} {x y : Space}
    (hx : ∀ q ∈ s, q.1 x ≤ q.2) (hy : ∀ q ∈ s, q.1 y ≤ q.2)
    (hm : AffineMap.lineMap x y (1 / 2 : ℝ) ∈ frontier {x : Space | ∀ q ∈ s, q.1 x ≤ q.2}) :
    ∃ q ∈ s, q.1 x = q.2 ∧ q.1 y = q.2 := by
  obtain ⟨q, hq, h⟩ := OMA.exists_active hm
  rw [AffineMap.lineMap_apply_module, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  have h1 := hx q hq
  have h2 := hy q hq
  exact ⟨q, hq, by linarith, by linarith⟩
theorem OMA.vertex_cut {s : Finset ((StrongDual ℝ Space) × ℝ)} (hs0 : ∀ q ∈ s, 0 < q.2)
    (hfin : ∀ x y : frontier {x : Space | ∀ q ∈ s, q.1 x ≤ q.2}, surfaceEDist _ x y ≠ ⊤)
    (x y : frontier {x : Space | ∀ q ∈ s, q.1 x ≤ q.2}) {w u v : Space}
    {q b q' : (StrongDual ℝ Space) × ℝ} (hq : q ∈ s) (hb : b ∈ s) (hq' : q' ∈ s)
    (hw : ∀ a ∈ s, a.1 w ≤ a.2) (hqw : q.1 w = q.2) (hbw : b.1 w = b.2) (hqw' : q'.1 w = q'.2)
    (hxw : (x : Space) - w ≠ 0) (hyw : (y : Space) - w ≠ 0)
    (hqx : q.1 x = q.2) (hqy : q'.1 y = q'.2)
    (hu : ∀ a ∈ s, a.1 w = a.2 → a.1 u ≤ 0) (hv : ∀ a ∈ s, a.1 w = a.2 → a.1 v ≤ 0)
    (hqu : q.1 u = 0) (hbu : b.1 u = 0) (hbv : b.1 v = 0) (hqv : q'.1 v = 0)
    (hlt : ‖‖(x : Space) - w‖⁻¹ • ((x : Space) - w) - u‖ + ‖u - v‖ +
      ‖v - ‖(y : Space) - w‖⁻¹ • ((y : Space) - w)‖ < 2) :
    surfaceDist _ x y < dist (x : Space) w + dist w (y : Space) := by
  have hn1 := norm_pos_iff.2 hxw
  have hn2 := norm_pos_iff.2 hyw
  have hxP := OMA.mem_of_mem_frontier x.2
  have hyP := OMA.mem_of_mem_frontier y.2
  have e1 : (x : Space) - w = ‖(x : Space) - w‖ • (‖(x : Space) - w‖⁻¹ • ((x : Space) - w)) := by
    rw [smul_inv_smul₀ hn1.ne']
  have e2 : (y : Space) - w = ‖(y : Space) - w‖ • (‖(y : Space) - w‖⁻¹ • ((y : Space) - w)) := by
    rw [smul_inv_smul₀ hn2.ne']
  have o1 : ‖‖(x : Space) - w‖⁻¹ • ((x : Space) - w)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn1.ne']
  have o2 : ‖‖(y : Space) - w‖⁻¹ • ((y : Space) - w)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn2.ne']
  have c1 : ∀ a ∈ s, a.1 w = a.2 → a.1 (‖(x : Space) - w‖⁻¹ • ((x : Space) - w)) ≤ 0 := by
    intro a ha haw
    rw [map_smul, map_sub, haw, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hn1).le (sub_nonpos.2 (hxP a ha))
  have c2 : ∀ a ∈ s, a.1 w = a.2 → a.1 (‖(y : Space) - w‖⁻¹ • ((y : Space) - w)) ≤ 0 := by
    intro a ha haw
    rw [map_smul, map_sub, haw, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hn2).le (sub_nonpos.2 (hyP a ha))
  have z1 : q.1 (‖(x : Space) - w‖⁻¹ • ((x : Space) - w)) = 0 := by
    rw [map_smul, map_sub, hqx, hqw, sub_self, smul_zero]
  have z2 : q'.1 (‖(y : Space) - w‖⁻¹ • ((y : Space) - w)) = 0 := by
    rw [map_smul, map_sub, hqy, hqw', sub_self, smul_zero]
  set ξ := ‖(x : Space) - w‖⁻¹ • ((x : Space) - w) with hξ
  set η := ‖(y : Space) - w‖⁻¹ • ((y : Space) - w) with hη
  obtain ⟨ε, ⟨⟨⟨⟨⟨m1, m2⟩, m3⟩, m4⟩, l1⟩, l2⟩, hε⟩ :=
    (((((((OMA.eventually_mem_polytope hw c1).and (OMA.eventually_mem_polytope hw hu)).and
      (OMA.eventually_mem_polytope hw hv)).and (OMA.eventually_mem_polytope hw c2)).and
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hn1))).and
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hn2))).and self_mem_nhdsWithin).exists
  have hε : 0 < ε := hε
  have l1 : ε < ‖(x : Space) - w‖ := l1
  have l2 : ε < ‖(y : Space) - w‖ := l2
  have act : ∀ {a : (StrongDual ℝ Space) × ℝ} {z : Space}, a.1 w = a.2 → a.1 z = 0 →
      a.1 (w + ε • z) = a.2 := by
    intro a z h1 h2
    rw [map_add, map_smul, h1, h2, smul_zero, add_zero]
  have Fq := OMA.face_subset_frontier_12 hq (hs0 q hq)
  have Fb := OMA.face_subset_frontier_12 hb (hs0 b hb)
  have Fq' := OMA.face_subset_frontier_12 hq' (hs0 q' hq')
  let X : frontier {x : Space | ∀ q ∈ s, q.1 x ≤ q.2} := ⟨w + ε • ξ, Fq ⟨m1, act hqw z1⟩⟩
  let U : frontier {x : Space | ∀ q ∈ s, q.1 x ≤ q.2} := ⟨w + ε • u, Fq ⟨m2, act hqw hqu⟩⟩
  let V : frontier {x : Space | ∀ q ∈ s, q.1 x ≤ q.2} := ⟨w + ε • v, Fb ⟨m3, act hbw hbv⟩⟩
  let Y : frontier {x : Space | ∀ q ∈ s, q.1 x ≤ q.2} := ⟨w + ε • η, Fq' ⟨m4, act hqw' z2⟩⟩
  have d1 := OMA.surfaceDist_eq_of_face (OMA.convex_face s q) Fq hfin x X ⟨hxP, hqx⟩
    ⟨m1, act hqw z1⟩
  have d2 := OMA.surfaceDist_eq_of_face (OMA.convex_face s q) Fq hfin X U ⟨m1, act hqw z1⟩
    ⟨m2, act hqw hqu⟩
  have d3 := OMA.surfaceDist_eq_of_face (OMA.convex_face s b) Fb hfin U V ⟨m2, act hbw hbu⟩
    ⟨m3, act hbw hbv⟩
  have d4 := OMA.surfaceDist_eq_of_face (OMA.convex_face s q') Fq' hfin V Y ⟨m3, act hqw' hqv⟩
    ⟨m4, act hqw' z2⟩
  have d5 := OMA.surfaceDist_eq_of_face (OMA.convex_face s q') Fq' hfin Y y ⟨m4, act hqw' z2⟩
    ⟨hyP, hqy⟩
  have scale : ∀ z z' : Space, dist (w + ε • z) (w + ε • z') = ε * ‖z - z'‖ := by
    intro z z'
    rw [dist_add_left, dist_smul₀, Real.norm_eq_abs, abs_of_pos hε, dist_eq_norm]
  have r1 : dist (x : Space) (w + ε • ξ) = ‖(x : Space) - w‖ - ε := by
    rw [dist_eq_norm, show (x : Space) - (w + ε • ξ) = ((x : Space) - w) - ε • ξ by abel]
    nth_rewrite 1 [e1]
    rw [← sub_smul, norm_smul, o1, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have r5 : dist (w + ε • η) (y : Space) = ‖(y : Space) - w‖ - ε := by
    rw [dist_comm, dist_eq_norm, show (y : Space) - (w + ε • η) = ((y : Space) - w) - ε • η by abel]
    nth_rewrite 1 [e2]
    rw [← sub_smul, norm_smul, o2, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have t1 := OMA.surfaceDist_triangle_aux hfin x X y
  have t2 := OMA.surfaceDist_triangle_aux hfin X U y
  have t3 := OMA.surfaceDist_triangle_aux hfin U V y
  have t4 := OMA.surfaceDist_triangle_aux hfin V Y y
  rw [d1, show dist (x : Space) (X : Space) = _ from r1] at t1
  rw [d2, show dist (X : Space) (U : Space) = _ from scale _ _] at t2
  rw [d3, show dist (U : Space) (V : Space) = _ from scale _ _] at t3
  rw [d4, d5, show dist (V : Space) (Y : Space) = _ from scale _ _,
    show dist (Y : Space) (y : Space) = _ from r5] at t4
  have hm := mul_lt_mul_of_pos_left hlt hε
  rw [mul_add, mul_add] at hm
  rw [dist_eq_norm (x : Space) w, dist_comm w, dist_eq_norm (y : Space) w]
  linarith
theorem OMA.independent_of_three {A : Set ((StrongDual ℝ Space) × ℝ)}
    (h : LinearIndepOn ℝ Prod.fst A) {a b c : (StrongDual ℝ Space) × ℝ} (ha : a ∈ A) (hb : b ∈ A)
    (hc : c ∈ A) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    LinearIndependent ℝ ![a.1, b.1, c.1] := by
  have hi : Function.Injective (![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩] : Fin 3 → A) := by
    intro i j hij
    have h1 := hab.symm
    have h2 := hac.symm
    have h3 := hbc.symm
    fin_cases i <;> fin_cases j <;> simp_all
  have h1 := LinearIndependent.comp h _ hi
  convert h1 using 1
  ext i : 1
  fin_cases i <;> rfl
theorem OMA.surfaceDist_lt_of_vertex {P : Set Space} {s : Finset ((StrongDual ℝ Space) × ℝ)}
    (hs0 : ∀ q ∈ s, 0 < q.2) (hP : P = {x | ∀ q ∈ s, q.1 x ≤ q.2})
    (hli : ∀ x : Space,
      LinearIndepOn ℝ Prod.fst {q : (StrongDual ℝ Space) × ℝ | q ∈ s ∧ q.1 x = q.2})
    (hfin : ∀ x y : frontier P, surfaceEDist (frontier P) x y ≠ ⊤) (w x y : frontier P)
    (hw : 3 ≤ {q : (StrongDual ℝ Space) × ℝ | q ∈ s ∧ q.1 w = q.2}.ncard)
    (hxw : x ≠ w) (hyw : y ≠ w)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap (x : Space) (w : Space) t ∈ frontier P)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap (w : Space) (y : Space) t ∈ frontier P) :
    surfaceDist (frontier P) x y < dist (x : Space) w + dist (w : Space) y := by
  subst hP
  have hxP := OMA.mem_of_mem_frontier x.2
  have hyP := OMA.mem_of_mem_frontier y.2
  have hwP := OMA.mem_of_mem_frontier w.2
  have nx : (x : Space) - w ≠ 0 := sub_ne_zero.2 fun h => hxw (Subtype.ext h)
  have ny : (y : Space) - w ≠ 0 := sub_ne_zero.2 fun h => hyw (Subtype.ext h)
  obtain ⟨q, hq, hqx, hqw⟩ := OMA.exists_common_face hxP hwP (hx _ (by norm_num))
  obtain ⟨q', hq', hqw', hqy⟩ := OMA.exists_common_face hwP hyP (hy _ (by norm_num))
  have hA := hli w
  have hAf : {q : (StrongDual ℝ Space) × ℝ | q ∈ s ∧ q.1 w = q.2}.Finite :=
    s.finite_toSet.subset fun q h => h.1
  by_cases hqq : q = q'
  · subst hqq
    rw [OMA.surfaceDist_eq_of_face (OMA.convex_face s q) (OMA.face_subset_frontier_12 hq (hs0 q hq))
      hfin x y ⟨hxP, hqx⟩ ⟨hyP, hqy⟩]
    refine lt_of_le_of_ne (dist_triangle _ _ _) fun h => ?_
    obtain ⟨t, ht, e⟩ := dist_add_dist_eq_iff.1 h.symm
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h1 => hyw (Subtype.ext (by
      rw [← e, h1, AffineMap.lineMap_apply_one]))
    have zero : ∀ a ∈ {q : (StrongDual ℝ Space) × ℝ | q ∈ s ∧ q.1 w = q.2},
        a.1 ((x : Space) - w) = 0 := by
      rintro a ⟨ha, haw⟩
      have h1 : (1 - t) * a.1 x + t * a.1 y = a.2 := by
        rw [← haw, ← e, AffineMap.lineMap_apply_module, map_add, map_smul, map_smul, smul_eq_mul,
          smul_eq_mul]
      have h2 := mul_le_mul_of_nonneg_left (hyP a ha) ht.1
      have h3 : (1 - t) * a.2 ≤ (1 - t) * a.1 x := by linarith
      have h4 := le_of_mul_le_mul_left h3 (by linarith)
      rw [map_sub, haw]
      linarith [hxP a ha]
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := (Set.two_lt_ncard_iff hAf).1 hw
    refine nx ((OMA.exists_dual_frame
      (OMA.independent_of_three hA ha hb hc hab hac hbc)).1 _ fun i => ?_)
    fin_cases i
    · exact zero a ha
    · exact zero b hb
    · exact zero c hc
  · obtain ⟨p, hp, hpn⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
      (s := {q, q'}) (t := {q : (StrongDual ℝ Space) × ℝ | q ∈ s ∧ q.1 w = q.2})
      (by rw [Set.ncard_pair hqq]; omega) (Set.toFinite _)
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hpn
    have hpq : q ≠ p := fun h => hpn.1 h.symm
    have hpq' : q' ≠ p := fun h => hpn.2 h.symm
    have hcard : {q : (StrongDual ℝ Space) × ℝ | q ∈ s ∧ q.1 w = q.2}.ncard ≤ 3 := by
      have hfd : Module.Finite ℝ (StrongDual ℝ Space) :=
        Module.finite_of_finrank_pos (by rw [OMA.finrank_strongDual_12]; norm_num)
      have := hAf.fintype
      have h1 := LinearIndependent.fintype_card_le_finrank hA
      rwa [OMA.finrank_strongDual_12, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h1
    have hall : ({q, q', p} : Set ((StrongDual ℝ Space) × ℝ)) =
        {q : (StrongDual ℝ Space) × ℝ | q ∈ s ∧ q.1 w = q.2} := by
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ hAf
      · rintro a (rfl | rfl | rfl)
        exacts [⟨hq, hqw⟩, ⟨hq', hqw'⟩, hp]
      · rw [Set.ncard_eq_three.2 ⟨q, q', p, hqq, hpq, hpq', rfl⟩]
        exact hcard
    have cone : ∀ z : Space, q.1 z ≤ 0 → q'.1 z ≤ 0 → p.1 z ≤ 0 →
        ∀ a ∈ s, a.1 w = a.2 → a.1 z ≤ 0 := by
      intro z h1 h2 h3 a ha haw
      have : a ∈ ({q, q', p} : Set ((StrongDual ℝ Space) × ℝ)) := by rw [hall]; exact ⟨ha, haw⟩
      rcases this with rfl | rfl | rfl
      exacts [h1, h2, h3]
    obtain ⟨inj, frame⟩ := OMA.exists_dual_frame
      (OMA.independent_of_three hA ⟨hq, hqw⟩ ⟨hq', hqw'⟩ hp hqq hpq hpq')
    obtain ⟨f₃, n3, z3, l3⟩ := frame 0
    obtain ⟨f₁, n1, z1, l1⟩ := frame 1
    obtain ⟨f₂, n2, z2, l2⟩ := frame 2
    have q3 : q.1 f₃ < 0 := l3
    have q3' : q'.1 f₃ = 0 := z3 1 (by decide)
    have p3 : p.1 f₃ = 0 := z3 2 (by decide)
    have q1 : q.1 f₁ = 0 := z1 0 (by decide)
    have q1' : q'.1 f₁ < 0 := l1
    have p1 : p.1 f₁ = 0 := z1 2 (by decide)
    have q2 : q.1 f₂ = 0 := z2 0 (by decide)
    have q2' : q'.1 f₂ = 0 := z2 1 (by decide)
    have p2 : p.1 f₂ < 0 := l2
    have hf : LinearIndependent ℝ ![f₁, f₂, f₃] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg : g 0 • f₁ + g 1 • f₂ + g 2 • f₃ = 0 := by simpa [Fin.sum_univ_three] using hg
      have k1 := congrArg q.1 hg
      have k2 := congrArg q'.1 hg
      have k3 := congrArg p.1 hg
      simp only [map_add, map_smul, smul_eq_mul, map_zero, q1, q2, q2', q3', p1, p3, mul_zero,
        add_zero, zero_add, mul_eq_zero, q3.ne, q1'.ne, p2.ne, or_false] at k1 k2 k3
      intro i
      fin_cases i
      exacts [k2, k3, k1]
    have i1 := inv_pos.2 (norm_pos_iff.2 nx)
    have i2 := inv_pos.2 (norm_pos_iff.2 ny)
    have o1 : ‖‖(x : Space) - w‖⁻¹ • ((x : Space) - w)‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.2 nx).ne']
    have o2 : ‖‖(y : Space) - w‖⁻¹ • ((y : Space) - w)‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.2 ny).ne']
    have c1 : ∀ a ∈ s, a.1 w = a.2 → a.1 (‖(x : Space) - w‖⁻¹ • ((x : Space) - w)) ≤ 0 := by
      intro a ha haw
      rw [map_smul, map_sub, haw, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos i1.le (sub_nonpos.2 (hxP a ha))
    have c2 : ∀ a ∈ s, a.1 w = a.2 → a.1 (‖(y : Space) - w‖⁻¹ • ((y : Space) - w)) ≤ 0 := by
      intro a ha haw
      rw [map_smul, map_sub, haw, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos i2.le (sub_nonpos.2 (hyP a ha))
    have w1 : q.1 (‖(x : Space) - w‖⁻¹ • ((x : Space) - w)) = 0 := by
      rw [map_smul, map_sub, hqx, hqw, sub_self, smul_zero]
    have w2 : q'.1 (‖(y : Space) - w‖⁻¹ • ((y : Space) - w)) = 0 := by
      rw [map_smul, map_sub, hqy, hqw', sub_self, smul_zero]
    have key := OMA.simple_vertex_shortcut n1 n2 n3 hf o1 o2
      (div_nonneg_of_nonpos (c1 q' hq' hqw') q1'.le) (div_nonneg_of_nonpos (c1 p hp.1 hp.2) p2.le)
      (div_nonneg_of_nonpos (c2 p hp.1 hp.2) p2.le) (div_nonneg_of_nonpos (c2 q hq hqw) q3.le)
      (sub_eq_zero.1 (inj _ fun i => by
        fin_cases i
        · change q.1 _ = 0
          rw [map_sub, map_add, map_smul _ _ f₁, map_smul _ _ f₂, w1, q1, q2]
          simp
        · change q'.1 _ = 0
          rw [map_sub, map_add, map_smul _ _ f₁, map_smul _ _ f₂, q2', smul_eq_mul,
            div_mul_cancel₀ _ q1'.ne]
          simp
        · change p.1 _ = 0
          rw [map_sub, map_add, map_smul _ _ f₁, map_smul _ _ f₂, p1, smul_eq_mul, smul_eq_mul,
            div_mul_cancel₀ _ p2.ne]
          simp))
      (sub_eq_zero.1 (inj _ fun i => by
        fin_cases i
        · change q.1 _ = 0
          rw [map_sub, map_add, map_smul _ _ f₂, map_smul _ _ f₃, q2, smul_eq_mul, smul_eq_mul,
            div_mul_cancel₀ _ q3.ne]
          simp
        · change q'.1 _ = 0
          rw [map_sub, map_add, map_smul _ _ f₂, map_smul _ _ f₃, w2, q2', q3']
          simp
        · change p.1 _ = 0
          rw [map_sub, map_add, map_smul _ _ f₂, map_smul _ _ f₃, p3, smul_eq_mul, smul_eq_mul,
            div_mul_cancel₀ _ p2.ne]
          simp))
    have zs : ∀ (a : StrongDual ℝ Space) (r : ℝ) (f : Space), a f = 0 → a (r • f) = 0 := by
      intro a r f h
      rw [map_smul, h, smul_zero]
    have ns : ∀ (a : StrongDual ℝ Space) (r : ℝ) (f : Space), 0 < r → a f ≤ 0 → a (r • f) ≤ 0 := by
      intro a r f hr h
      rw [map_smul, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hr.le h
    obtain ⟨r, hr, r', hr', h | h⟩ := key
    · exact OMA.vertex_cut hs0 hfin x y hq hq hq' hwP hqw hqw hqw' nx ny hqx hqy
        (cone _ (ns _ _ _ hr q2.le) (ns _ _ _ hr q2'.le) (ns _ _ _ hr p2.le))
        (cone _ (ns _ _ _ hr' q2.le) (ns _ _ _ hr' q2'.le) (ns _ _ _ hr' p2.le))
        (zs _ _ _ q2) (zs _ _ _ q2) (zs _ _ _ q2) (zs _ _ _ q2') h
    · exact OMA.vertex_cut hs0 hfin x y hq hp.1 hq' hwP hqw hp.2 hqw' nx ny hqx hqy
        (cone _ (ns _ _ _ hr q1.le) (ns _ _ _ hr q1'.le) (ns _ _ _ hr p1.le))
        (cone _ (ns _ _ _ hr' q3.le) (ns _ _ _ hr' q3'.le) (ns _ _ _ hr' p3.le))
        (zs _ _ _ q1) (zs _ _ _ p1) (zs _ _ _ p3) (zs _ _ _ q3') h
theorem OMA.segment_not_vertex {P : Set Space} {s : Finset ((StrongDual ℝ Space) × ℝ)}
    (hs0 : ∀ q ∈ s, 0 < q.2) (hP : P = {x | ∀ q ∈ s, q.1 x ≤ q.2})
    (hli : ∀ x : Space,
      LinearIndepOn ℝ Prod.fst {q : (StrongDual ℝ Space) × ℝ | q ∈ s ∧ q.1 x = q.2})
    (hfin : ∀ x y : frontier P, surfaceEDist (frontier P) x y ≠ ⊤) {x y : frontier P}
    (hxy : x ≠ y) {σ : unitInterval → frontier P} (hσ : IsSegment (surfaceDist (frontier P)) x y σ)
    {t₀ t t₁ : unitInterval} (h0 : t₀ < t) (h1 : t < t₁)
    (hl : ∀ r ∈ Icc (0 : ℝ) 1, AffineMap.lineMap (σ t₀ : Space) (σ t : Space) r ∈ frontier P)
    (hr : ∀ r ∈ Icc (0 : ℝ) 1, AffineMap.lineMap (σ t : Space) (σ t₁ : Space) r ∈ frontier P) :
    {q : (StrongDual ℝ Space) × ℝ | q ∈ s ∧ q.1 (σ t) = q.2}.ncard < 3 := by
  by_contra! hw
  have h0' : (t₀ : ℝ) < t := h0
  have h1' : (t : ℝ) < t₁ := h1
  have hD : 0 < surfaceDist (frontier P) x y := by
    have h2 : edist (x : Space) y ≤ surfaceEDist (frontier P) x y := le_iInf fun γ => by
      have := eVariationOn.edist_le (fun t : unitInterval => (γ t : Space)) (mem_univ 0) (mem_univ 1)
      simpa using this
    have h3 := ENNReal.toReal_mono (hfin x y) h2
    rw [← dist_edist] at h3
    exact (dist_pos.2 fun h => hxy (Subtype.ext h)).trans_le h3
  have d0 := hσ.2.2 t₀ t
  have d1 := hσ.2.2 t t₁
  have d2 := hσ.2.2 t₀ t₁
  rw [abs_sub_comm, abs_of_pos (by linarith)] at d0 d1 d2
  have e0 := (OMA.eq_lineMap_of_segment_subset _ _ hl hfin).1
  have e1 := (OMA.eq_lineMap_of_segment_subset _ _ hr hfin).1
  have p0 : 0 < dist (σ t₀ : Space) (σ t) := by
    rw [← e0, d0]
    exact mul_pos (by linarith) hD
  have p1 : 0 < dist (σ t : Space) (σ t₁) := by
    rw [← e1, d1]
    exact mul_pos (by linarith) hD
  have key := OMA.surfaceDist_lt_of_vertex hs0 hP hli hfin (σ t) (σ t₀) (σ t₁) hw
    (fun h => by rw [h, dist_self] at p0; exact p0.false)
    (fun h => by rw [h, dist_self] at p1; exact p1.false) hl hr
  rw [← e0, ← e1, d0, d1, d2] at key
  linarith
theorem OMA.segment_not_vertex_of_faces {P F G : Set Space}
    {s : Finset ((StrongDual ℝ Space) × ℝ)}
    (hs0 : ∀ q ∈ s, 0 < q.2) (hP : P = {x | ∀ q ∈ s, q.1 x ≤ q.2})
    (hli : ∀ x : Space,
      LinearIndepOn ℝ Prod.fst {q : (StrongDual ℝ Space) × ℝ | q ∈ s ∧ q.1 x = q.2})
    (hfin : ∀ x y : frontier P, surfaceEDist (frontier P) x y ≠ ⊤) {x y : frontier P}
    (hxy : x ≠ y) {σ : unitInterval → frontier P} (hσ : IsSegment (surfaceDist (frontier P)) x y σ)
    {t₀ t t₁ : unitInterval} (h0 : t₀ < t) (h1 : t < t₁) (hF : Convex ℝ F) (hFP : F ⊆ frontier P)
    (hG : Convex ℝ G) (hGP : G ⊆ frontier P) (hF0 : (σ t₀ : Space) ∈ F) (hF1 : (σ t : Space) ∈ F)
    (hG0 : (σ t : Space) ∈ G) (hG1 : (σ t₁ : Space) ∈ G) :
    {q : (StrongDual ℝ Space) × ℝ | q ∈ s ∧ q.1 (σ t) = q.2}.ncard < 3 :=
  OMA.segment_not_vertex hs0 hP hli hfin hxy hσ h0 h1 (fun _ hr => hFP (hF.lineMap_mem hF0 hF1 hr))
    (fun _ hr => hGP (hG.lineMap_mem hG0 hG1 hr))
theorem OMA.IsSimplePolytope.segment_not_vertex {P : Set Space} (h : OMA.IsSimplePolytope P) :
    ∃ s : Finset ((StrongDual ℝ Space) × ℝ), P = {x | ∀ q ∈ s, q.1 x ≤ q.2} ∧
      ∀ (x y : frontier P) (_ : x ≠ y) (σ : unitInterval → frontier P)
        (_ : IsSegment (surfaceDist (frontier P)) x y σ) (t₀ t t₁ : unitInterval) (_ : t₀ < t) (_ : t < t₁)
        (F G : Set Space) (_ : Convex ℝ F) (_ : F ⊆ frontier P) (_ : Convex ℝ G) (_ : G ⊆ frontier P)
        (_ : (σ t₀ : Space) ∈ F) (_ : (σ t : Space) ∈ F) (_ : (σ t : Space) ∈ G) (_ : (σ t₁ : Space) ∈ G),
        {q : (StrongDual ℝ Space) × ℝ | q ∈ s ∧ q.1 (σ t) = q.2}.ncard < 3 := by
  obtain ⟨hPc, hP0, s, hs0, hP, hli⟩ := id h
  refine ⟨s, hP, fun x y hxy σ hσ t₀ t t₁ h0 h1 F G hF hFP hG hGP a b c d => ?_⟩
  exact OMA.segment_not_vertex_of_faces hs0 hP hli
    (OMA.surfaceEDist_ne_top hPc h.isPolytope.convex ⟨0, hP0⟩) hxy hσ h0 h1 hF hFP hG hGP a b c d
theorem OMA.intrinsicCBBZero_frontier_of_strips
    (hstrip : ∀ P, OMA.IsSimplePolytope P →
      Dense {z : frontier P | OMA.StripAt (surfaceDist (frontier P)) z})
    {K : Set Space} (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty) :
    IntrinsicCBBZero (frontier K) :=
  ⟨OMA.surfaceEDist_ne_top hK hc hi,
    OMA.exists_isSegment (hK.of_isClosed_subset isClosed_frontier hK.isClosed.frontier_subset)
      (OMA.surfaceEDist_ne_top hK hc hi),
    OMA.third_clause_of_simple_strips (fun _ hK hc hi => OMA.surfaceEDist_ne_top hK hc hi) hstrip
      K hK hc hi⟩
theorem OMA.disproof_of_strips_and_pair.{u}
    (hstrip : ∀ P, OMA.IsSimplePolytope P →
      Dense {z : frontier P | OMA.StripAt (surfaceDist (frontier P)) z})
    (hpair : ∃ (M : Type u) (_ : MetricSpace M) (_ : ChartedSpace Space M)
      (_ : IsManifold (𝓘(ℝ, Space)) ∞ M)
      (_ : RiemannianBundle (fun p : M => TangentSpace (𝓘(ℝ, Space)) p))
      (_ : IsContMDiffRiemannianBundle (𝓘(ℝ, Space)) ∞ Space
        (fun p : M => TangentSpace (𝓘(ℝ, Space)) p))
      (_ : IsRiemannianManifold (𝓘(ℝ, Space)) M) (K : Set M) (K' : Set Space) (p a b : Space)
      (e : ↥(frontier K) ≃ ↥(frontier K')),
      LocallyCATZero M ∧ IsCompact K ∧ (interior K).Nonempty ∧ GeodesicallyConvex dist K ∧
        IsCOneSurface (frontier K) ∧ IsCompact K' ∧ (interior K').Nonempty ∧ Convex ℝ K' ∧
        p ∈ frontier K' ∧ LinearIndependent ℝ ![a, b] ∧
        (∀ x ∈ K', inner ℝ a x ≤ inner ℝ a p) ∧ (∀ x ∈ K', inner ℝ b x ≤ inner ℝ b p) ∧
        ∀ x y, surfaceEDist (frontier K') (e x) (e y) = surfaceEDist (frontier K) x y) :
    ¬ (type_of% @OMA.S_mo_495278.main.{u}) := by
  intro h
  obtain ⟨M, i1, i2, i3, i4, i5, i6, K, K', p, a, b, e, hM, hK, hKi, hKc, hK1, hK', hKi', hKc', hp, hab,
    ha, hb, he⟩ := hpair
  exact OMA.crease_not_COne K' p hp hK'.isClosed a b hab ha hb
    (h M hM K hK hKi hKc hK1
      (OMA.intrinsicCBBZero_of_isometry e he
        (OMA.intrinsicCBBZero_frontier_of_strips hstrip hK' hKc' hKi'))
      K' hK' hKi' hKc' e he)
theorem OMA.segment_ne {S : Set Space} (hfin : ∀ x y : S, surfaceEDist S x y ≠ ⊤) {x y : S}
    (hxy : x ≠ y) {σ : unitInterval → S} (hσ : IsSegment (surfaceDist S) x y σ)
    {a b : unitInterval} (hab : a < b) : (σ b : Space) - σ a ≠ 0 := by
  intro h
  have h1 : σ b = σ a := Subtype.ext (sub_eq_zero.1 h)
  have h2 := hσ.2.2 a b
  have h3 := hσ.2.2 a a
  have hD : 0 < surfaceDist S x y :=
    (dist_pos.2 fun h => hxy (Subtype.ext h)).trans_le (OMA.dist_le_surfaceDist hfin x y)
  have h4 : (a : ℝ) < b := hab
  rw [h1, h3, sub_self, abs_zero, zero_mul] at h2
  exact (mul_pos (abs_pos.2 (sub_ne_zero.2 h4.ne)) hD).ne h2
theorem OMA.breakpoint_active {P : Set Space} {s : Finset ((StrongDual ℝ Space) × ℝ)}
    (hs0 : ∀ q ∈ s, 0 < q.2) (hP : P = {x | ∀ q ∈ s, q.1 x ≤ q.2})
    (hli : ∀ x : Space,
      LinearIndepOn ℝ Prod.fst {q : (StrongDual ℝ Space) × ℝ | q ∈ s ∧ q.1 x = q.2})
    (hfin : ∀ x y : frontier P, surfaceEDist (frontier P) x y ≠ ⊤) {x y : frontier P}
    (hxy : x ≠ y) {σ : unitInterval → frontier P} (hσ : IsSegment (surfaceDist (frontier P)) x y σ)
    {t₀ t t₁ : unitInterval} (h0 : t₀ < t) (h1 : t < t₁) {q₀ q₁ : (StrongDual ℝ Space) × ℝ}
    (hq₀ : q₀ ∈ s) (hq₁ : q₁ ∈ s) (hne : q₀ ≠ q₁) (h00 : q₀.1 (σ t₀) = q₀.2)
    (h01 : q₀.1 (σ t) = q₀.2) (h10 : q₁.1 (σ t) = q₁.2) (h11 : q₁.1 (σ t₁) = q₁.2) :
    ∀ q ∈ s, q.1 (σ t) = q.2 ↔ q = q₀ ∨ q = q₁ := by
  classical
  have hcP : Convex ℝ P := by
    rw [hP]
    simp only [ofPred_forall]
    exact convex_iInter₂ fun q _ => convex_halfSpace_le q.1.toLinearMap.isLinear q.2
  have hF : ∀ q : StrongDual ℝ Space × ℝ, Convex ℝ {x | x ∈ P ∧ q.1 x = q.2} := fun q =>
    hcP.inter (convex_hyperplane q.1.toLinearMap.isLinear q.2)
  have hσP : ∀ r, (σ r : Space) ∈ P := fun r => (OMA.exists_face hP (σ r).2).1
  have hz : ∀ q ∈ s, ∀ z, q.1 z = q.2 → q.1 ≠ 0 := fun q hq z hz h => by
    have := hs0 q hq
    rw [← hz, h] at this
    exact lt_irrefl _ this
  have hc := OMA.segment_not_vertex_of_faces hs0 hP hli hfin hxy hσ h0 h1 (hF q₀)
    (OMA.face_subset_frontier hP hq₀ (hz q₀ hq₀ _ h01)) (hF q₁)
    (OMA.face_subset_frontier hP hq₁ (hz q₁ hq₁ _ h10)) ⟨hσP _, h00⟩ ⟨hσP _, h01⟩ ⟨hσP _, h10⟩
    ⟨hσP _, h11⟩
  refine fun q hq => ⟨fun hqt => ?_, ?_⟩
  · by_contra! hn
    have h3 : (({q, q₀, q₁} : Finset ((StrongDual ℝ Space) × ℝ)) :
      Set ((StrongDual ℝ Space) × ℝ)).ncard = 3 := by
      rw [Set.ncard_coe_finset, Finset.card_eq_three]
      exact ⟨q, q₀, q₁, hn.1, hn.2, hne, rfl⟩
    have h4 := Set.ncard_le_ncard (s := (({q, q₀, q₁} : Finset ((StrongDual ℝ Space) × ℝ)) :
      Set ((StrongDual ℝ Space) × ℝ)))
      (t := {q : (StrongDual ℝ Space) × ℝ | q ∈ s ∧ q.1 (σ t) = q.2})
      (fun r hr => by
        simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
          mem_singleton_iff] at hr
        rcases hr with rfl | rfl | rfl
        exacts [⟨hq, hqt⟩, ⟨hq₀, h01⟩, ⟨hq₁, h10⟩])
      (s.finite_toSet.subset fun r hr => hr.1)
    omega
  · rintro (rfl | rfl)
    exacts [h01, h10]
theorem OMA.eventually_edge {P : Set Space} {s : Finset ((StrongDual ℝ Space) × ℝ)}
    (hP : P = {x | ∀ q ∈ s, q.1 x ≤ q.2}) {q₀ q₁ : (StrongDual ℝ Space) × ℝ} {u : Space}
    (hu : u ∈ P) (h0 : q₀.1 u = q₀.2) (h1 : q₁.1 u = q₁.2)
    (hact : ∀ q ∈ s, q.1 u = q.2 ↔ q = q₀ ∨ q = q₁) {d : Space} (hd0 : q₀.1 d = 0)
    (hd1 : q₁.1 d = 0) :
    ∀ᶠ c : ℝ in 𝓝 0, u + c • d ∈ {x | x ∈ P ∧ q₀.1 x = q₀.2} ∩ {x | x ∈ P ∧ q₁.1 x = q₁.2} := by
  have key : ∀ q ∈ s, ∀ᶠ c : ℝ in 𝓝 0, q.1 (u + c • d) ≤ q.2 := by
    intro q hq
    by_cases h : q.1 u = q.2
    · have hqd : q.1 d = 0 := by
        rcases (hact q hq).1 h with rfl | rfl
        exacts [hd0, hd1]
      exact Filter.Eventually.of_forall fun c => by rw [map_add, map_smul, hqd, smul_zero, add_zero, h]
    · have hlt : q.1 u < q.2 := lt_of_le_of_ne (by rw [hP] at hu; exact hu q hq) h
      have hcont : Continuous fun c : ℝ => q.1 (u + c • d) :=
        q.1.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
      have := hcont.continuousAt.eventually_lt (continuousAt_const (x := (0 : ℝ)) (y := q.2))
        (by simpa using hlt)
      exact this.mono fun _ h => h.le
  filter_upwards [(Filter.eventually_all_finset s).2 key] with c hc
  have hcP : u + c • d ∈ P := by rw [hP]; exact hc
  exact ⟨⟨hcP, by rw [map_add, map_smul, hd0, smul_zero, add_zero, h0]⟩,
    ⟨hcP, by rw [map_add, map_smul, hd1, smul_zero, add_zero, h1]⟩⟩
theorem OMA.breakpoint_fold {P : Set Space} {s : Finset ((StrongDual ℝ Space) × ℝ)}
    (hs0 : ∀ q ∈ s, 0 < q.2) (hP : P = {x | ∀ q ∈ s, q.1 x ≤ q.2})
    (hli : ∀ x : Space,
      LinearIndepOn ℝ Prod.fst {q : (StrongDual ℝ Space) × ℝ | q ∈ s ∧ q.1 x = q.2})
    (hfin : ∀ x y : frontier P, surfaceEDist (frontier P) x y ≠ ⊤) {x y : frontier P}
    (hxy : x ≠ y) {σ : unitInterval → frontier P} (hσ : IsSegment (surfaceDist (frontier P)) x y σ)
    {t₀ t t₁ : unitInterval} (h0 : t₀ < t) (h1 : t < t₁) {q₀ q₁ : (StrongDual ℝ Space) × ℝ}
    (hq₀ : q₀ ∈ s) (hq₁ : q₁ ∈ s) (hne : q₀ ≠ q₁) (h00 : q₀.1 (σ t₀) = q₀.2)
    (h01 : q₀.1 (σ t) = q₀.2) (h10 : q₁.1 (σ t) = q₁.2) (h11 : q₁.1 (σ t₁) = q₁.2) {d : Space}
    (hd0 : q₀.1 d = 0) (hd1 : q₁.1 d = 0) :
    ⟪‖(σ t : Space) - σ t₀‖⁻¹ • ((σ t : Space) - σ t₀), d⟫ =
      ⟪‖(σ t₁ : Space) - σ t‖⁻¹ • ((σ t₁ : Space) - σ t), d⟫ := by
  have hcP : Convex ℝ P := by
    rw [hP]
    simp only [ofPred_forall]
    exact convex_iInter₂ fun q _ => convex_halfSpace_le q.1.toLinearMap.isLinear q.2
  have hF : ∀ q : StrongDual ℝ Space × ℝ, Convex ℝ {x | x ∈ P ∧ q.1 x = q.2} := fun q =>
    hcP.inter (convex_hyperplane q.1.toLinearMap.isLinear q.2)
  have hσP : ∀ r, (σ r : Space) ∈ P := fun r => (OMA.exists_face hP (σ r).2).1
  have hz : ∀ q ∈ s, ∀ z, q.1 z = q.2 → q.1 ≠ 0 := fun q hq z hz h => by
    have := hs0 q hq
    rw [← hz, h] at this
    exact lt_irrefl _ this
  have h0' : (t₀ : ℝ) < t := h0
  have h1' : (t : ℝ) < t₁ := h1
  refine OMA.fold_law_of_minimizing (hF q₀)
    (OMA.face_subset_frontier hP hq₀ (hz q₀ hq₀ _ h01)) (hF q₁)
    (OMA.face_subset_frontier hP hq₁ (hz q₁ hq₁ _ h10)) hfin (σ t₀) (σ t) (σ t₁) ⟨hσP _, h00⟩
    ⟨hσP _, h01⟩ ⟨hσP _, h10⟩ ⟨hσP _, h11⟩ ?_ d
    (OMA.eventually_edge hP (hσP t) h01 h10 (OMA.breakpoint_active hs0 hP hli hfin hxy hσ h0 h1 hq₀
      hq₁ hne h00 h01 h10 h11) hd0 hd1)
    (OMA.segment_ne hfin hxy hσ h0) (OMA.segment_ne hfin hxy hσ h1)
  rw [hσ.2.2, hσ.2.2, hσ.2.2, abs_sub_comm, abs_of_pos (by linarith), abs_sub_comm,
    abs_of_pos (by linarith), abs_sub_comm, abs_of_pos (by linarith)]
  ring
theorem OMA.exists_edge_direction (f g : StrongDual ℝ Space) :
    ∃ d : Space, ‖d‖ = 1 ∧ f d = 0 ∧ g d = 0 := by
  have h : LinearMap.ker (f.toLinearMap.prod g.toLinearMap) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨d, hd, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hd' : f d = 0 ∧ g d = 0 := by simpa using hd
  exact ⟨‖d‖⁻¹ • d, norm_smul_inv_norm h0, by rw [map_smul, hd'.1, smul_zero],
    by rw [map_smul, hd'.2, smul_zero]⟩
theorem OMA.leaving_neg {f : StrongDual ℝ Space} {c : ℝ} {u v : Space} (hu : f u = c)
    (hv : f v < c) : f (‖v - u‖⁻¹ • (v - u)) < 0 := by
  have h : v - u ≠ 0 := fun h => by
    rw [sub_eq_zero.1 h, hu] at hv
    exact lt_irrefl _ hv
  rw [map_smul, map_sub, hu, smul_eq_mul]
  exact mul_neg_of_pos_of_neg (inv_pos.2 (norm_pos_iff.2 h)) (sub_neg.2 hv)
theorem OMA.next_frame_of_leaving {e ν e' d : Space} {α β : ℝ} {f : StrongDual ℝ Space}
    (he : ‖e‖ = 1) (hν : ‖ν‖ = 1) (ho : ⟪e, ν⟫ = 0) (hd : d = α • e + β • ν) (he' : ‖e'‖ = 1)
    (hd1 : ‖d‖ = 1) (hfold : ⟪e, d⟫ = ⟪e', d⟫) (hf : f d = 0) (hfe : f e' ≠ 0) :
    β ≠ 0 ∧ ∃ ν' : Space, ‖ν'‖ = 1 ∧ ⟪e', ν'⟫ = 0 ∧ d = α • e' + β • ν' := by
  have hβ : β ≠ 0 := by
    intro h0
    rw [h0, zero_smul, add_zero] at hd
    have h1 : ⟪e', d⟫ = α := by
      rw [← hfold, hd, inner_smul_right, real_inner_self_eq_norm_sq, he]
      ring
    have h2 : α ^ 2 = 1 := by
      have h := hd1
      rw [hd, norm_smul, he, mul_one, Real.norm_eq_abs] at h
      rw [← sq_abs, h, one_pow]
    have h3 : ‖e' - α • d‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, inner_smul_right, h1, norm_smul, he', hd1, mul_one, Real.norm_eq_abs,
        sq_abs]
      linear_combination -h2
    have h4 : e' = α • d := sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h3))
    exact hfe (by rw [h4, map_smul, hf, smul_zero])
  exact ⟨hβ, OMA.next_frame he hν ho hd hβ he' hfold⟩
theorem OMA.surfaceDist_self_g4 {S : Set Space} (x : S) : surfaceDist S x x = 0 := by
  have h : surfaceEDist S x x = 0 := le_antisymm
    ((iInf_le _ (Path.refl x)).trans (by simp [eVariationOn])) bot_le
  simp [surfaceDist, h]
theorem OMA.surfaceDist_nonneg_g4 {S : Set Space} (x y : S) : 0 ≤ surfaceDist S x y :=
  ENNReal.toReal_nonneg
theorem OMA.surfaceDist_comm_g4 {S : Set Space} (x y : S) :
    surfaceDist S x y = surfaceDist S y x :=
  congrArg ENNReal.toReal (OMA.surfaceEDist_comm_aux S x y)
theorem OMA.surfaceDist_pos_g4 {S : Set Space}
    (hfin : ∀ x y : S, surfaceEDist S x y ≠ ⊤) {x y : S} (hxy : x ≠ y) :
    0 < surfaceDist S x y :=
  (dist_pos.2 fun h => hxy (Subtype.ext h)).trans_le (OMA.dist_le_surfaceDist hfin x y)
theorem OMA.convex_polytope_g4 {P : Set Space} {s : Finset ((StrongDual ℝ Space) × ℝ)}
    (hP : P = {x | ∀ q ∈ s, q.1 x ≤ q.2}) : Convex ℝ P := by
  rw [hP]
  simp only [ofPred_forall]
  exact convex_iInter₂ fun q _ => convex_halfSpace_le q.1.toLinearMap.isLinear q.2
theorem OMA.convex_face_g4 {P : Set Space} (hcP : Convex ℝ P) (q : (StrongDual ℝ Space) × ℝ) :
    Convex ℝ {x | x ∈ P ∧ q.1 x = q.2} :=
  hcP.inter (convex_hyperplane q.1.toLinearMap.isLinear q.2)
theorem OMA.ker_eq_smul_add_smul {f : StrongDual ℝ Space} (hf : f ≠ 0)
    {b₁ b₂ : Space} (hb₁ : ‖b₁‖ = 1) (hb₂ : ‖b₂‖ = 1) (ho : ⟪b₁, b₂⟫ = 0)
    (hf₁ : f b₁ = 0) (hf₂ : f b₂ = 0) {v : Space} (hv : f v = 0) :
    v = ⟪v, b₁⟫ • b₁ + ⟪v, b₂⟫ • b₂ := by
  set w := v - (⟪v, b₁⟫ • b₁ + ⟪v, b₂⟫ • b₂) with hw_def
  have ho' : ⟪b₂, b₁⟫ = 0 := by rw [real_inner_comm]; exact ho
  have hw1 : ⟪w, b₁⟫ = 0 := by
    rw [hw_def, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, ho', hb₁]
    ring
  have hw2 : ⟪w, b₂⟫ = 0 := by
    rw [hw_def, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, ho, hb₂]
    ring
  have hw1' : ⟪b₁, w⟫ = 0 := by rw [real_inner_comm]; exact hw1
  have hw2' : ⟪b₂, w⟫ = 0 := by rw [real_inner_comm]; exact hw2
  have hfw : f w = 0 := by
    rw [hw_def, map_sub, map_add, map_smul, map_smul, hv, hf₁, hf₂]
    simp
  suffices hw0 : w = 0 by exact sub_eq_zero.1 hw0
  by_contra hne
  have hli : LinearIndependent ℝ ![b₁, b₂, w] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_three] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at hc
    have h0 : c 0 = 0 := by
      have := congrArg (fun x => ⟪x, b₁⟫) hc
      simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hb₁,
        ho', hw1, inner_zero_left] at this
      linarith
    have h1 : c 1 = 0 := by
      have := congrArg (fun x => ⟪x, b₂⟫) hc
      simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hb₂,
        ho, hw2, inner_zero_left] at this
      linarith
    have h2 : c 2 = 0 := by
      have := congrArg (fun x => ⟪x, w⟫) hc
      simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        hw1', hw2', inner_zero_left] at this
      have h2' : c 2 * ‖w‖ ^ 2 = 0 := by linarith
      exact (mul_eq_zero.1 h2').resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.2 hne))
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hsp := hli.span_eq_top_of_card_eq_finrank' (by simp)
  apply hf
  ext x
  have hx : x ∈ Submodule.span ℝ (range ![b₁, b₂, w]) := hsp ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    fin_cases i
    · simpa using hf₁
    · simpa using hf₂
    · simpa using hfw
  | zero => simp
  | add y z _ _ hy hz => simp [hy, hz]
  | smul a y _ hy => simp [hy]
theorem OMA.inner_ker_eq_add {f : StrongDual ℝ Space} (hf : f ≠ 0)
    {b₁ b₂ : Space} (hb₁ : ‖b₁‖ = 1) (hb₂ : ‖b₂‖ = 1) (ho : ⟪b₁, b₂⟫ = 0)
    (hf₁ : f b₁ = 0) (hf₂ : f b₂ = 0) {u w : Space} (hu : f u = 0) (hw : f w = 0) :
    ⟪u, w⟫ = ⟪u, b₁⟫ * ⟪w, b₁⟫ + ⟪u, b₂⟫ * ⟪w, b₂⟫ := by
  have ho' : ⟪b₂, b₁⟫ = 0 := by rw [real_inner_comm]; exact ho
  conv_lhs =>
    rw [OMA.ker_eq_smul_add_smul hf hb₁ hb₂ ho hf₁ hf₂ hu,
      OMA.ker_eq_smul_add_smul hf hb₁ hb₂ ho hf₁ hf₂ hw]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hb₁, hb₂, ho, ho']
  ring
theorem OMA.norm_sq_ker_eq_add {f : StrongDual ℝ Space} (hf : f ≠ 0)
    {b₁ b₂ : Space} (hb₁ : ‖b₁‖ = 1) (hb₂ : ‖b₂‖ = 1) (ho : ⟪b₁, b₂⟫ = 0)
    (hf₁ : f b₁ = 0) (hf₂ : f b₂ = 0) {u : Space} (hu : f u = 0) :
    ‖u‖ ^ 2 = ⟪u, b₁⟫ ^ 2 + ⟪u, b₂⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, OMA.inner_ker_eq_add hf hb₁ hb₂ ho hf₁ hf₂ hu hu]
  ring
theorem OMA.plane_inner_eq {f : StrongDual ℝ Space} (hf : f ≠ 0)
    {b₁ b₂ : Space} (hb₁ : ‖b₁‖ = 1) (hb₂ : ‖b₂‖ = 1) (ho : ⟪b₁, b₂⟫ = 0)
    (hf₁ : f b₁ = 0) (hf₂ : f b₂ = 0) {u w : Space} (hu : f u = 0) (hw : f w = 0) :
    ⟪(!₂[⟪u, b₁⟫, ⟪u, b₂⟫] : Plane), (!₂[⟪w, b₁⟫, ⟪w, b₂⟫] : Plane)⟫ = ⟪u, w⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [OMA.inner_ker_eq_add hf hb₁ hb₂ ho hf₁ hf₂ hu hw]
  ring
theorem OMA.exists_inward_unit_normal {f g : StrongDual ℝ Space} {d v : Space}
    (hd_norm : ‖d‖ = 1) (hd_f : f d = 0) (hd_g : g d = 0)
    (hv_f : f v = 0) (hv_g : g v < 0) :
    ∃ n : Space, ‖n‖ = 1 ∧ f n = 0 ∧ ⟪n, d⟫ = 0 ∧ g n < 0 := by
  let w : Space := v - ⟪v, d⟫ • d
  have hwf : f w = 0 := by simp [w, hv_f, hd_f]
  have hwg : g w < 0 := by
    simp only [w, map_sub, map_smul, hd_g, smul_zero, sub_zero]
    exact hv_g
  have hw_ne : w ≠ 0 := fun h => by rw [h, map_zero] at hwg; exact lt_irrefl _ hwg
  refine ⟨‖w‖⁻¹ • w, norm_smul_inv_norm hw_ne, by simp [hwf], ?_, ?_⟩
  · simp only [w, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, hd_norm]
    ring
  · rw [map_smul, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.2 (norm_pos_iff.2 hw_ne)) hwg
theorem OMA.plane_norm_eq {f : StrongDual ℝ Space} (hf : f ≠ 0)
    {b₁ b₂ : Space} (hb₁ : ‖b₁‖ = 1) (hb₂ : ‖b₂‖ = 1) (ho : ⟪b₁, b₂⟫ = 0)
    (hf₁ : f b₁ = 0) (hf₂ : f b₂ = 0) {u : Space} (hu : f u = 0) :
    ‖(!₂[⟪u, b₁⟫, ⟪u, b₂⟫] : Plane)‖ = ‖u‖ := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg u),
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    OMA.plane_inner_eq hf hb₁ hb₂ ho hf₁ hf₂ hu hu]
theorem OMA.isSegment_symm {S : Set Space} {x y : S}
    {σ : unitInterval → S} (hσ : IsSegment (surfaceDist S) x y σ) :
    IsSegment (surfaceDist S) y x (fun r => σ (unitInterval.symm r)) := by
  refine ⟨by simp [hσ.2.1], by simp [hσ.1], fun s t => ?_⟩
  rw [hσ.2.2, OMA.surfaceDist_comm_g4 x y]
  congr 1
  simp only [unitInterval.coe_symm_eq]
  rw [show (1 - (s : ℝ)) - (1 - (t : ℝ)) = -((s : ℝ) - t) by ring, abs_neg]
theorem OMA.continuous_dist_segment {S : Set Space}
    (hfin : ∀ x y : S, surfaceEDist S x y ≠ ⊤) {x y z : S} {σ : unitInterval → S}
    (hσ : IsSegment (surfaceDist S) z x σ) :
    Continuous fun r : ℝ => surfaceDist S y (σ (projIcc 0 1 zero_le_one r)) := by
  have h1 : Continuous fun r : unitInterval => surfaceDist S y (σ r) := by
    refine (LipschitzWith.of_dist_le' (K := surfaceDist S z x) fun r r' => ?_).continuous
    rw [Real.dist_eq, abs_le]
    have htri1 := OMA.surfaceDist_triangle_aux hfin y (σ r') (σ r)
    have htri2 := OMA.surfaceDist_triangle_aux hfin y (σ r) (σ r')
    rw [hσ.2.2, abs_sub_comm] at htri1
    rw [hσ.2.2] at htri2
    rw [Subtype.dist_eq, Real.dist_eq, mul_comm]
    constructor <;> linarith
  exact h1.comp continuous_projIcc
theorem OMA.piece_eq_add_smul {u_a u_b e : Space} {a b r t₀ L : ℝ}
    (hab : a < b) (he : u_b = u_a + ((b - a) * L) • e) :
    AffineMap.lineMap u_a u_b ((r - a) / (b - a)) =
      AffineMap.lineMap u_a u_b ((t₀ - a) / (b - a)) + ((r - t₀) * L) • e := by
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  simp only [AffineMap.lineMap_apply_module]
  have hsub : u_b - u_a = ((b - a) * L) • e := (eq_sub_of_add_eq' he.symm).symm
  have h1 : (1 - (r - a) / (b - a)) • u_a + ((r - a) / (b - a)) • u_b =
      u_a + ((r - a) * L) • e := by
    rw [show (1 - (r - a) / (b - a)) • u_a + ((r - a) / (b - a)) • u_b =
      u_a + ((r - a) / (b - a)) • (u_b - u_a) by module, hsub, smul_smul]
    congr 2
    field_simp
  have h2 : (1 - (t₀ - a) / (b - a)) • u_a + ((t₀ - a) / (b - a)) • u_b =
      u_a + ((t₀ - a) * L) • e := by
    rw [show (1 - (t₀ - a) / (b - a)) • u_a + ((t₀ - a) / (b - a)) • u_b =
      u_a + ((t₀ - a) / (b - a)) • (u_b - u_a) by module, hsub, smul_smul]
    congr 2
    field_simp
  rw [h1, h2]
  module
theorem OMA.exists_piece_of_mem_Ioo {n : ℕ} {t : ℕ → unitInterval}
    (ht0 : t 0 = 0) (ht1 : t n = 1)
    {t₀ : unitInterval} (h0 : 0 < t₀) (h1 : t₀ < 1) :
    (∃ j < n, t j < t₀ ∧ t₀ < t (j + 1)) ∨ (∃ j, j + 1 < n ∧ t₀ = t (j + 1)) := by
  suffices ∀ k ≤ n, t₀ < t k →
      (∃ j < k, t j < t₀ ∧ t₀ < t (j + 1)) ∨ (∃ j, j + 1 < k ∧ t₀ = t (j + 1)) from
    this n le_rfl (ht1.symm ▸ h1)
  intro k hk htk
  induction k with
  | zero =>
    rw [ht0] at htk
    exact (h0.trans htk).false.elim
  | succ k ih =>
    rcases lt_trichotomy t₀ (t k) with hlt' | heq | hgt
    · rcases ih (by omega) hlt' with ⟨j, hj, h⟩ | ⟨j, hj, h⟩
      · exact Or.inl ⟨j, by omega, h⟩
      · exact Or.inr ⟨j, by omega, h⟩
    · cases k with
      | zero =>
        rw [ht0] at heq
        exact (heq ▸ h0).false.elim
      | succ j =>
        exact Or.inr ⟨j, by omega, heq⟩
    · exact Or.inl ⟨k, by omega, hgt, htk⟩
structure OMA.Unfolding (s : Finset ((StrongDual ℝ Space) × ℝ)) (P : Set Space)
    (a b : frontier P) (τ : unitInterval → frontier P) where
  m : ℕ
  t : ℕ → unitInterval
  q : ℕ → StrongDual ℝ Space × ℝ
  u : ℕ → Space
  e : ℕ → Space
  ν : ℕ → Space
  d : ℕ → Space
  S : ℕ → ℝ
  α : ℕ → ℝ
  β : ℕ → ℝ
  ht0 : t 0 = 0
  ht1 : t (m + 1) = 1
  hlt : ∀ i < m + 1, t i < t (i + 1)
  hqs : ∀ i < m + 1, q i ∈ s
  hq0 : ∀ i < m + 1, (q i).1 ≠ 0
  hu_eq : ∀ i ≤ m + 1, u i = (τ (t i) : Space)
  hpiece : ∀ i < m + 1, ∀ r ∈ Icc (t i) (t (i + 1)),
    (q i).1 (τ r) = (q i).2 ∧
    (τ r : Space) = AffineMap.lineMap (u i) (u (i + 1))
      (((r : ℝ) - t i) / (t (i + 1) - t i))
  hleave : ∀ i < m + 1, ∀ r, t (i + 1) < r → (q i).1 (τ r) < (q i).2
  hS0 : S 0 = 0
  hSn : S (m + 1) = surfaceDist (frontier P) a b
  hSlt : ∀ i < m + 1, S i < S (i + 1)
  hS_eq : ∀ i ≤ m + 1, S i = (t i : ℝ) * surfaceDist (frontier P) a b
  he : ∀ i < m + 1, ‖e i‖ = 1
  hν : ∀ i < m + 1, ‖ν i‖ = 1
  ho : ∀ i < m + 1, ⟪e i, ν i⟫ = 0
  heq : ∀ i < m + 1, (q i).1 (e i) = 0
  hνq : ∀ i < m + 1, (q i).1 (ν i) = 0
  hu : ∀ i < m + 1, u (i + 1) = u i + (S (i + 1) - S i) • e i
  hqne : ∀ i, 0 < i → i < m + 1 → q (i - 1) ≠ q i
  hact : ∀ i, 0 < i → i < m + 1 → ∀ q' ∈ s, q'.1 (u i) = q'.2 ↔ q' = q (i - 1) ∨ q' = q i
  hβ : ∀ i, 0 < i → i < m + 1 → β i ≠ 0
  hdnorm : ∀ i, 0 < i → i < m + 1 → ‖d i‖ = 1
  hdq1 : ∀ i, 0 < i → i < m + 1 → (q (i - 1)).1 (d i) = 0
  hdq2 : ∀ i, 0 < i → i < m + 1 → (q i).1 (d i) = 0
  hd1 : ∀ i, 0 < i → i < m + 1 → d i = α i • e i + β i • ν i
  hd2 : ∀ i < m, d (i + 1) = α (i + 1) • e i + β (i + 1) • ν i
theorem OMA.unfold_segment {P : Set Space}
    {s : Finset ((StrongDual ℝ Space) × ℝ)} (hs0 : ∀ q ∈ s, 0 < q.2)
    (hP : P = {x | ∀ q ∈ s, q.1 x ≤ q.2})
    (hli : ∀ x : Space,
      LinearIndepOn ℝ Prod.fst {q : (StrongDual ℝ Space) × ℝ | q ∈ s ∧ q.1 x = q.2})
    (hfin : ∀ x y : frontier P, surfaceEDist (frontier P) x y ≠ ⊤)
    {a b : frontier P} (hab : a ≠ b) {τ : unitInterval → frontier P}
    (hτ : IsSegment (surfaceDist (frontier P)) a b τ) :
    Nonempty (OMA.Unfolding s P a b τ) := by
  classical
  have hcP := OMA.convex_polytope_g4 hP
  have hD : 0 < surfaceDist (frontier P) a b := OMA.surfaceDist_pos_g4 hfin hab
  obtain ⟨n, t, q, ht0, ht1, hB⟩ := OMA.segment_broken_line hP hfin hτ
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0, ht0] at ht1
    exact zero_ne_one ht1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let u : ℕ → Space := fun i => (τ (t i) : Space)
  let S : ℕ → ℝ := fun i => (t i : ℝ) * surfaceDist (frontier P) a b
  have hune : ∀ i < m + 1, u (i + 1) - u i ≠ 0 := fun i hi =>
    OMA.segment_ne hfin hab hτ (hB i hi).1
  let e : ℕ → Space := fun i => ‖u (i + 1) - u i‖⁻¹ • (u (i + 1) - u i)
  have he_norm : ∀ i < m + 1, ‖e i‖ = 1 := fun i hi => norm_smul_inv_norm (hune i hi)
  have hτP : ∀ r, (τ r : Space) ∈ P := fun r => (OMA.exists_face hP (τ r).2).1
  have hS_norm : ∀ i < m + 1, ‖u (i + 1) - u i‖ = S (i + 1) - S i := by
    intro i hi
    obtain ⟨hlt, hqs, hq0, hp, -⟩ := hB i hi
    have h0 := (hp (t i) ⟨le_rfl, hlt.le⟩).1
    have h1 := (hp (t (i + 1)) ⟨hlt.le, le_rfl⟩).1
    have hd := OMA.surfaceDist_eq_of_face (OMA.convex_face_g4 hcP (q i))
      (OMA.face_subset_frontier hP hqs hq0) hfin (τ (t i)) (τ (t (i + 1)))
      ⟨hτP _, h0⟩ ⟨hτP _, h1⟩
    have hseg := hτ.2.2 (t i) (t (i + 1))
    have hlt' : (t i : ℝ) < t (i + 1) := hlt
    rw [abs_sub_comm, abs_of_pos (sub_pos.2 hlt')] at hseg
    rw [← dist_eq_norm, dist_comm, ← hd, hseg]
    simp only [S]
    ring
  have hu_step : ∀ i < m + 1, u (i + 1) = u i + (S (i + 1) - S i) • e i := by
    intro i hi
    rw [← hS_norm i hi]
    simp only [e, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hune i hi)), one_smul]
    abel
  have hSlt : ∀ i < m + 1, S i < S (i + 1) := by
    intro i hi
    have hlt' : (t i : ℝ) < t (i + 1) := (hB i hi).1
    exact mul_lt_mul_of_pos_right hlt' hD
  have heq : ∀ i < m + 1, (q i).1 (e i) = 0 := by
    intro i hi
    obtain ⟨hlt, -, -, hp, -⟩ := hB i hi
    have h0 := (hp (t i) ⟨le_rfl, hlt.le⟩).1
    have h1 := (hp (t (i + 1)) ⟨hlt.le, le_rfl⟩).1
    simp only [e, u, map_smul, map_sub, h0, h1, sub_self, smul_zero]
  have hqne : ∀ i, 0 < i → i < m + 1 → q (i - 1) ≠ q i := by
    intro i hi0 him hq
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0.ne'
    have hlt1 := (hB (j + 1) him).1
    have h11 := ((hB (j + 1) him).2.2.2.1 (t (j + 2)) ⟨hlt1.le, le_rfl⟩).1
    have hlt_l := (hB j (by omega)).2.2.2.2 (t (j + 2)) hlt1
    rw [show j + 1 - 1 = j by omega] at hq
    rw [← hq] at h11
    exact hlt_l.ne h11
  have hact : ∀ i, 0 < i → i < m + 1 → ∀ q' ∈ s, q'.1 (u i) = q'.2 ↔ q' = q (i - 1) ∨ q' = q i := by
    intro i hi0 him
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0.ne'
    have hne := hqne (j + 1) hi0 him
    rw [show j + 1 - 1 = j by omega] at hne ⊢
    obtain ⟨a0, b0, -, c0, -⟩ := hB j (by omega)
    obtain ⟨a1, b1, -, c1, -⟩ := hB (j + 1) him
    exact OMA.breakpoint_active hs0 hP hli hfin hab hτ a0 a1 b0 b1 hne
      (c0 _ ⟨le_rfl, a0.le⟩).1 (c0 _ ⟨a0.le, le_rfl⟩).1
      (c1 _ ⟨le_rfl, a1.le⟩).1 (c1 _ ⟨a1.le, le_rfl⟩).1
  have hd_ex : ∀ i, 0 < i → i < m + 1 →
      ∃ d : Space, ‖d‖ = 1 ∧ (q (i - 1)).1 d = 0 ∧ (q i).1 d = 0 ∧
        ⟪e (i - 1), d⟫ = ⟪e i, d⟫ := by
    intro i hi0 him
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0.ne'
    have hne := hqne (j + 1) hi0 him
    rw [show j + 1 - 1 = j by omega] at hne ⊢
    obtain ⟨a0, b0, -, c0, -⟩ := hB j (by omega)
    obtain ⟨a1, b1, -, c1, -⟩ := hB (j + 1) him
    obtain ⟨d, hd, hd0, hd1⟩ := OMA.exists_edge_direction (q j).1 (q (j + 1)).1
    exact ⟨d, hd, hd0, hd1, OMA.breakpoint_fold hs0 hP hli hfin hab hτ a0 a1 b0 b1 hne
      (c0 _ ⟨le_rfl, a0.le⟩).1 (c0 _ ⟨a0.le, le_rfl⟩).1
      (c1 _ ⟨le_rfl, a1.le⟩).1 (c1 _ ⟨a1.le, le_rfl⟩).1 hd0 hd1⟩
  let d : ℕ → Space := fun i =>
    if h : 0 < i ∧ i < m + 1 then Classical.choose (hd_ex i h.1 h.2) else 0
  have hd_spec : ∀ i, 0 < i → i < m + 1 →
      ‖d i‖ = 1 ∧ (q (i - 1)).1 (d i) = 0 ∧ (q i).1 (d i) = 0 ∧ ⟪e (i - 1), d i⟫ = ⟪e i, d i⟫ := by
    intro i hi0 him
    simp only [d, hi0, him, and_self, dite_true]
    exact Classical.choose_spec (hd_ex i hi0 him)
  have hν_ex : ∀ k ≤ m + 1, ∃ ν : ℕ → Space,
      (∀ i < k, ‖ν i‖ = 1 ∧ ⟪e i, ν i⟫ = 0 ∧ (q i).1 (ν i) = 0) ∧
      (∀ i, 0 < i → i < k → ⟪d i, ν (i - 1)⟫ ≠ 0 ∧
        d i = ⟪d i, e (i - 1)⟫ • e i + ⟪d i, ν (i - 1)⟫ • ν i) := by
    intro k hk
    induction k with
    | zero => exact ⟨fun _ => 0, fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ k ih =>
      cases k with
      | zero =>
        obtain ⟨ν₀, hν₀, hq₀, ho₀⟩ := OMA.exists_edge_direction (q 0).1 (innerSL ℝ (e 0))
        rw [innerSL_apply_apply] at ho₀
        refine ⟨fun _ => ν₀, fun i hi => ?_, fun i hi0 hi1 => by omega⟩
        have hi0 : i = 0 := by omega
        subst hi0
        exact ⟨hν₀, ho₀, hq₀⟩
      | succ j =>
        obtain ⟨ν, hν1, hν2⟩ := ih (by omega)
        obtain ⟨hνj, hoj, hqj⟩ := hν1 j (by omega)
        obtain ⟨hdn, hdq1, hdq2, hfold⟩ := hd_spec (j + 1) (by omega) (by omega)
        rw [show j + 1 - 1 = j by omega] at hdq1 hfold
        have hd_exp : d (j + 1) = ⟪d (j + 1), e j⟫ • e j + ⟪d (j + 1), ν j⟫ • ν j :=
          OMA.ker_eq_smul_add_smul (hB j (by omega)).2.2.1 (he_norm j (by omega)) hνj hoj
            (heq j (by omega)) hqj hdq1
        have hleave_neg : (q j).1 (e (j + 1)) < 0 := by
          obtain ⟨a0, -, -, c0, hlv⟩ := hB j (by omega)
          have a1 := (hB (j + 1) (by omega)).1
          exact OMA.leaving_neg (c0 _ ⟨a0.le, le_rfl⟩).1 (hlv _ a1)
        obtain ⟨hβ, ν', hν', ho', hd'⟩ := OMA.next_frame_of_leaving (he_norm j (by omega)) hνj hoj
          hd_exp (he_norm (j + 1) (by omega)) hdn hfold hdq1 hleave_neg.ne
        have hqν' : (q (j + 1)).1 ν' = 0 := by
          have := congrArg (q (j + 1)).1 hd'
          rw [hdq2, map_add, (q (j + 1)).1.map_smul _ (e (j + 1)),
            (q (j + 1)).1.map_smul _ ν', heq (j + 1) (by omega),
            smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at this
          exact (mul_eq_zero.1 this.symm).resolve_left hβ
        refine ⟨fun i => if i = j + 1 then ν' else ν i, fun i hi => ?_, fun i hi0 hi1 => ?_⟩
        · by_cases hij : i = j + 1
          · subst hij; simpa using ⟨hν', ho', hqν'⟩
          · simp only [hij, if_false]; exact hν1 i (by omega)
        · by_cases hij : i = j + 1
          · subst hij
            have hne' : j ≠ j + 1 := by omega
            simp only [Nat.add_sub_cancel, if_true, hne', if_false]
            exact ⟨hβ, hd'⟩
          · have hne1 : i - 1 ≠ j + 1 := by omega
            simp only [hij, hne1, if_false]
            exact hν2 i hi0 (by omega)
  obtain ⟨ν, hν1, hν2⟩ := hν_ex (m + 1) le_rfl
  let α : ℕ → ℝ := fun i => ⟪d i, e (i - 1)⟫
  let β : ℕ → ℝ := fun i => ⟪d i, ν (i - 1)⟫
  refine ⟨⟨m, t, q, u, e, ν, d, S, α, β, ht0, ht1,
    fun i hi => (hB i hi).1, fun i hi => (hB i hi).2.1, fun i hi => (hB i hi).2.2.1,
    fun _ _ => rfl, fun i hi => (hB i hi).2.2.2.1, fun i hi => (hB i hi).2.2.2.2,
    by simp [S, ht0], by simp [S, ht1], hSlt, fun _ _ => rfl,
    he_norm, fun i hi => (hν1 i hi).1, fun i hi => (hν1 i hi).2.1,
    heq, fun i hi => (hν1 i hi).2.2, hu_step, hqne, hact,
    fun i hi0 him => (hν2 i hi0 him).1,
    fun i hi0 him => (hd_spec i hi0 him).1,
    fun i hi0 him => (hd_spec i hi0 him).2.1,
    fun i hi0 him => (hd_spec i hi0 him).2.2.1,
    fun i hi0 him => (hν2 i hi0 him).2,
    fun i hi => ?_⟩⟩
  have h1 := (hd_spec (i + 1) (by omega) (by omega)).2.1
  rw [show i + 1 - 1 = i by omega] at h1
  simpa [α, β] using OMA.ker_eq_smul_add_smul (hB i (by omega)).2.2.1 (he_norm i (by omega))
    (hν1 i (by omega)).1 (hν1 i (by omega)).2.1 (heq i (by omega)) (hν1 i (by omega)).2.2 h1
theorem OMA.unfolding_piece_pos {s : Finset ((StrongDual ℝ Space) × ℝ)} {P : Set Space}
    {a b : frontier P} {τ : unitInterval → frontier P} (U : OMA.Unfolding s P a b τ)
    {j : ℕ} (hj : j < U.m + 1) {r t₀ : unitInterval}
    (hr : r ∈ Icc (U.t j) (U.t (j + 1))) (ht₀ : t₀ ∈ Icc (U.t j) (U.t (j + 1))) :
    (τ r : Space) = (τ t₀ : Space) + (((r : ℝ) - t₀) * surfaceDist (frontier P) a b) • U.e j := by
  have h1 := (U.hpiece j hj r hr).2
  have h2 := (U.hpiece j hj t₀ ht₀).2
  have hSdiff : U.S (j + 1) - U.S j = ((U.t (j + 1) : ℝ) - U.t j) * surfaceDist (frontier P) a b := by
    rw [U.hS_eq (j + 1) hj, U.hS_eq j hj.le]
    ring
  have hstep := U.hu j hj
  rw [hSdiff] at hstep
  rw [h1, h2]
  exact OMA.piece_eq_add_smul (U.hlt j hj) hstep
theorem OMA.strip_same_face {P : Set Space}
    {s : Finset ((StrongDual ℝ Space) × ℝ)} (hP : P = {x | ∀ q ∈ s, q.1 x ≤ q.2})
    (hfin : ∀ x y : frontier P, surfaceEDist (frontier P) x y ≠ ⊤)
    {a b : frontier P} {τ : unitInterval → frontier P}
    (hτ : IsSegment (surfaceDist (frontier P)) a b τ) (U : OMA.Unfolding s P a b τ) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 0, ∀ p : frontier P,
      (p : Space) = (b : Space) + w.1 • U.e U.m + w.2 • U.ν U.m →
      (U.q U.m).1 p = (U.q U.m).2 →
      surfaceDist (frontier P) a p ^ 2 ≤
        surfaceDist (frontier P) a b ^ 2 + 2 * surfaceDist (frontier P) a b * w.1 +
          (w.1 ^ 2 + w.2 ^ 2) := by
  have hcP := OMA.convex_polytope_g4 hP
  have hτP : ∀ r, (τ r : Space) ∈ P := fun r => (OMA.exists_face hP (τ r).2).1
  have hedges : ∀ᶠ c : ℝ in 𝓝 0, ∀ i ∈ Finset.Ioo 0 (U.m + 1),
      U.u i + c • U.d i ∈ {x | x ∈ P ∧ (U.q (i - 1)).1 x = (U.q (i - 1)).2} ∩
        {x | x ∈ P ∧ (U.q i).1 x = (U.q i).2} := by
    rw [Filter.eventually_all_finset]
    intro i hi
    have hi' := Finset.mem_Ioo.1 hi
    have hui : U.u i = (τ (U.t i) : Space) := U.hu_eq i hi'.2.le
    have h0 : (U.q (i - 1)).1 (U.u i) = (U.q (i - 1)).2 := by
      have hm1 : i - 1 < U.m + 1 := by omega
      have heq : i - 1 + 1 = i := by omega
      rw [hui]
      have := (U.hpiece (i - 1) hm1 (U.t i) ⟨by rw [← heq]; exact (U.hlt (i - 1) hm1).le,
        by rw [heq]⟩).1
      exact this
    have h1 : (U.q i).1 (U.u i) = (U.q i).2 := by
      rw [hui]
      exact (U.hpiece i hi'.2 (U.t i) ⟨le_rfl, (U.hlt i hi'.2).le⟩).1
    exact OMA.eventually_edge hP (hui ▸ hτP (U.t i)) h0 h1 (U.hact i hi'.1 hi'.2)
      (U.hdq1 i hi'.1 hi'.2) (U.hdq2 i hi'.1 hi'.2)
  obtain ⟨δ, hδ, hδ_edge⟩ := Metric.eventually_nhds_iff.1 hedges
  have hstrip := OMA.strip U.m U.u U.e U.ν U.d U.S U.α U.β U.hS0
    (fun i hi => Or.inl (U.hSlt i hi)) U.he U.hν U.ho U.hu U.hβ U.hd1 U.hd2 hδ
  filter_upwards [hstrip] with w hw p hp hpq
  obtain ⟨q_c, hq0, hqm, hqi, hsum⟩ := hw (fun i hi hSi =>
    ((U.hSlt i (by omega)).ne (by rw [← hi] at hSi; exact hSi)).elim)
  have hu0 : U.u 0 = (a : Space) := by rw [U.hu_eq 0 (Nat.zero_le _), U.ht0, hτ.1]
  have hum : U.u (U.m + 1) = (b : Space) := by rw [U.hu_eq _ le_rfl, U.ht1, hτ.2.1]
  have hmem_mid : ∀ i, 0 < i → i < U.m + 1 →
      q_c i ∈ {x | x ∈ P ∧ (U.q (i - 1)).1 x = (U.q (i - 1)).2} ∩
        {x | x ∈ P ∧ (U.q i).1 x = (U.q i).2} := by
    intro i hi0 him
    obtain ⟨c, hc, hci⟩ := hqi i hi0 him
    rw [hci]
    exact hδ_edge (by simpa [Real.dist_eq] using hc) i (Finset.mem_Ioo.2 ⟨hi0, him⟩)
  let F : ℕ → Set Space := fun i =>
    if i < U.m + 1 then {x | x ∈ P ∧ (U.q i).1 x = (U.q i).2}
    else {x | x ∈ P ∧ (U.q U.m).1 x = (U.q U.m).2}
  have hFconv : ∀ i, Convex ℝ (F i) := fun i => by
    dsimp only [F]; split_ifs <;> exact OMA.convex_face_g4 hcP _
  have hFS : ∀ i, F i ⊆ frontier P := fun i => by
    dsimp only [F]; split_ifs with hi
    · exact OMA.face_subset_frontier hP (U.hqs i hi) (U.hq0 i hi)
    · exact OMA.face_subset_frontier hP (U.hqs U.m (Nat.lt_succ_self _)) (U.hq0 U.m (Nat.lt_succ_self _))
  let q_s : ℕ → frontier P := fun i =>
    if h0 : i = 0 then a
    else if hm : i = U.m + 1 then p
    else if hi : i < U.m + 1 then
      ⟨q_c i, hFS i (by simp only [F, hi, if_true]; exact (hmem_mid i (by omega) hi).2)⟩
    else a
  have hqs_val : ∀ i ≤ U.m + 1, (q_s i : Space) = q_c i := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0; simp only [q_s, dite_true, hq0, hu0]
    · by_cases hm : i = U.m + 1
      · subst hm; simp only [q_s, h0, dite_false, dite_true, hqm, hum, hp]
      · have hlt : i < U.m + 1 := by omega
        simp only [q_s, h0, hm, hlt, dite_false, dite_true]
  have hq_0 : q_s 0 = a := by simp only [q_s, dite_true]
  have hq_m : q_s (U.m + 1) = p := by simp only [q_s, Nat.succ_ne_zero, dite_false, dite_true]
  have hsum_eq : ∑ i ∈ Finset.range (U.m + 1), ‖(q_s (i + 1) : Space) - q_s i‖ =
      ∑ i ∈ Finset.range (U.m + 1), ‖q_c (i + 1) - q_c i‖ :=
    Finset.sum_congr rfl fun i hi => by
      have hi' := Finset.mem_range.1 hi
      rw [hqs_val i (by omega), hqs_val (i + 1) (by omega)]
  have hdist_le : surfaceDist (frontier P) a p ≤ √((surfaceDist (frontier P) a b + w.1) ^ 2 + w.2 ^ 2) := by
    have hle := OMA.surfaceDist_le_sum hfin q_s F hFconv hFS (U.m + 1) (fun i hi => ?_) (fun i hi => ?_)
      (Nat.succ_pos _)
    · rwa [hq_0, hq_m, hsum_eq, hsum, U.hSn] at hle
    · simp only [F, hi, if_true]
      rw [hqs_val i hi.le]
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [hq0, hu0]
        refine ⟨(OMA.exists_face hP a.2).1, ?_⟩
        have := (U.hpiece 0 (Nat.succ_pos _) (U.t 0) ⟨le_rfl, (U.hlt 0 (Nat.succ_pos _)).le⟩).1
        rwa [U.ht0, hτ.1] at this
      · exact (hmem_mid i hi0 hi).2
    · simp only [F, hi, if_true]
      rw [hqs_val (i + 1) hi]
      by_cases him : i + 1 = U.m + 1
      · have hi_eq : i = U.m := by omega
        subst hi_eq
        rw [hqm, hum, ← hp]
        exact ⟨(OMA.exists_face hP p.2).1, hpq⟩
      · have h := (hmem_mid (i + 1) (Nat.succ_pos _) (by omega)).1
        simpa using h
  have hnn : 0 ≤ surfaceDist (frontier P) a p := OMA.surfaceDist_nonneg_g4 a p
  have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg ((surfaceDist (frontier P) a b + w.1) ^ 2 + w.2 ^ 2)]) hdist_le
  rw [Real.sq_sqrt (by positivity)] at hsq
  linarith
theorem OMA.strip_cross_face {P : Set Space}
    {s : Finset ((StrongDual ℝ Space) × ℝ)} (hP : P = {x | ∀ q ∈ s, q.1 x ≤ q.2})
    (hfin : ∀ x y : frontier P, surfaceEDist (frontier P) x y ≠ ⊤)
    {a b : frontier P} {τ : unitInterval → frontier P}
    (hτ : IsSegment (surfaceDist (frontier P)) a b τ) (U : OMA.Unfolding s P a b τ)
    {q₂ : (StrongDual ℝ Space) × ℝ} (hq₂s : q₂ ∈ s) (hq₂0 : q₂.1 ≠ 0)
    (hact : ∀ q' ∈ s, q'.1 (b : Space) = q'.2 ↔ q' = U.q U.m ∨ q' = q₂)
    (hq₂_pos : 0 < q₂.1 (U.e U.m))
    {d_edge n₁ n₂ : Space}
    (hd_norm : ‖d_edge‖ = 1) (hd_q1 : (U.q U.m).1 d_edge = 0) (hd_q2 : q₂.1 d_edge = 0)
    (hn1_norm : ‖n₁‖ = 1) (hn1_q1 : (U.q U.m).1 n₁ = 0) (hn1_o : ⟪n₁, d_edge⟫ = 0)
    (hn1_neg : q₂.1 n₁ < 0)
    (hn2_norm : ‖n₂‖ = 1) (hn2_q2 : q₂.1 n₂ = 0) (hn2_o : ⟪n₂, d_edge⟫ = 0)
    (hn2_neg : (U.q U.m).1 n₂ < 0) :
    let e' : Space := ⟪U.e U.m, d_edge⟫ • d_edge - ⟪U.e U.m, n₁⟫ • n₂
    let ν' : Space := ⟪U.ν U.m, d_edge⟫ • d_edge - ⟪U.ν U.m, n₁⟫ • n₂
    ∀ᶠ w : ℝ × ℝ in 𝓝 0, ∀ p : frontier P,
      (p : Space) = (b : Space) + w.1 • e' + w.2 • ν' →
      q₂.1 p = q₂.2 →
      surfaceDist (frontier P) a p ^ 2 ≤
        surfaceDist (frontier P) a b ^ 2 + 2 * surfaceDist (frontier P) a b * w.1 +
          (w.1 ^ 2 + w.2 ^ 2) := by
  intro e' ν'
  have hcP := OMA.convex_polytope_g4 hP
  have hτP : ∀ r, (τ r : Space) ∈ P := fun r => (OMA.exists_face hP (τ r).2).1
  have hm_lt : U.m < U.m + 1 := Nat.lt_succ_self _
  have hq1_0 : (U.q U.m).1 ≠ 0 := U.hq0 U.m hm_lt
  have hd_o1 : ⟪d_edge, n₁⟫ = 0 := by rwa [real_inner_comm]
  have hd_o2 : ⟪d_edge, n₂⟫ = 0 := by rwa [real_inner_comm]
  have hU_inner : ∀ v w : Space, (U.q U.m).1 v = 0 → (U.q U.m).1 w = 0 →
      ⟪⟪v, d_edge⟫ • d_edge - ⟪v, n₁⟫ • n₂, ⟪w, d_edge⟫ • d_edge - ⟪w, n₁⟫ • n₂⟫ = ⟪v, w⟫ := by
    intro v w hv hw
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hd_norm, hn2_norm, hd_o2, hn2_o]
    rw [OMA.inner_ker_eq_add hq1_0 hd_norm hn1_norm hd_o1 hd_q1 hn1_q1 hv hw]
    ring
  have he'_norm : ‖e'‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg e'), ← real_inner_self_eq_norm_sq,
      hU_inner _ _ (U.heq U.m hm_lt) (U.heq U.m hm_lt), real_inner_self_eq_norm_sq,
      U.he U.m hm_lt, one_pow, Real.sqrt_one]
  have hν'_norm : ‖ν'‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg ν'), ← real_inner_self_eq_norm_sq,
      hU_inner _ _ (U.hνq U.m hm_lt) (U.hνq U.m hm_lt), real_inner_self_eq_norm_sq,
      U.hν U.m hm_lt, one_pow, Real.sqrt_one]
  have ho' : ⟪e', ν'⟫ = 0 := by
    rw [hU_inner _ _ (U.heq U.m hm_lt) (U.hνq U.m hm_lt), U.ho U.m hm_lt]
  have he'_q2 : q₂.1 e' = 0 := by simp [e', hd_q2, hn2_q2]
  have hν'_q2 : q₂.1 ν' = 0 := by simp [ν', hd_q2, hn2_q2]
  set α_last : ℝ := ⟪d_edge, U.e U.m⟫
  set β_last : ℝ := ⟪d_edge, U.ν U.m⟫
  have hd_last_m : d_edge = α_last • U.e U.m + β_last • U.ν U.m :=
    OMA.ker_eq_smul_add_smul hq1_0 (U.he U.m hm_lt) (U.hν U.m hm_lt) (U.ho U.m hm_lt)
      (U.heq U.m hm_lt) (U.hνq U.m hm_lt) hd_q1
  have hαβ_sq : α_last ^ 2 + β_last ^ 2 = 1 := by
    have := OMA.norm_sq_ker_eq_add hq1_0 (U.he U.m hm_lt) (U.hν U.m hm_lt) (U.ho U.m hm_lt)
      (U.heq U.m hm_lt) (U.hνq U.m hm_lt) hd_q1
    rw [hd_norm, one_pow] at this
    exact this.symm
  have hβ_ne : β_last ≠ 0 := by
    intro h0
    rw [h0, zero_smul, add_zero] at hd_last_m
    have hα2 : α_last ^ 2 = 1 := by rw [h0] at hαβ_sq; linarith only [hαβ_sq]
    have hα_ne : α_last ≠ 0 := by intro h; rw [h] at hα2; norm_num at hα2
    have := congrArg q₂.1 hd_last_m
    rw [hd_q2, map_smul, smul_eq_mul] at this
    exact hq₂_pos.ne' ((mul_eq_zero.1 this.symm).resolve_left hα_ne)
  have hd_last_p : d_edge = α_last • e' + β_last • ν' := by
    have hlin : α_last • e' + β_last • ν' =
        ⟪α_last • U.e U.m + β_last • U.ν U.m, d_edge⟫ • d_edge -
          ⟪α_last • U.e U.m + β_last • U.ν U.m, n₁⟫ • n₂ := by
      simp only [e', ν', inner_add_left, real_inner_smul_left]
      module
    rw [hlin, ← hd_last_m, real_inner_self_eq_norm_sq, hd_norm, hd_o1]
    simp
  have hem_n1_neg : ⟪U.e U.m, n₁⟫ < 0 := by
    have hexp := OMA.ker_eq_smul_add_smul hq1_0 hd_norm hn1_norm hd_o1 hd_q1 hn1_q1 (U.heq U.m hm_lt)
    have hq := congrArg q₂.1 hexp
    rw [map_add, map_smul, map_smul, hd_q2, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hq
    nlinarith only [hq, hq₂_pos, hn1_neg]
  have hside_vec : β_last • (β_last • e' - α_last • ν') = (-⟪U.e U.m, n₁⟫) • n₂ := by
    set zA : Space := β_last • U.e U.m - α_last • U.ν U.m
    have hzA_q1 : (U.q U.m).1 zA = 0 := by
      simp [zA, U.heq U.m hm_lt, U.hνq U.m hm_lt]
    have hzA_d : ⟪zA, d_edge⟫ = 0 := by
      simp only [zA, inner_sub_left, real_inner_smul_left]
      rw [real_inner_comm d_edge (U.e U.m), real_inner_comm d_edge (U.ν U.m)]
      change β_last * α_last - α_last * β_last = 0
      ring
    have hem_id : U.e U.m = α_last • d_edge + β_last • zA := by
      rw [hd_last_m]
      simp only [zA]
      rw [show α_last • (α_last • U.e U.m + β_last • U.ν U.m) +
        β_last • (β_last • U.e U.m - α_last • U.ν U.m) =
        (α_last ^ 2 + β_last ^ 2) • U.e U.m by module, hαβ_sq, one_smul]
    have hprod : ⟪U.e U.m, n₁⟫ = β_last * ⟪zA, n₁⟫ := by
      conv_lhs => rw [hem_id]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hd_o1, mul_zero, zero_add]
    have hlin : β_last • e' - α_last • ν' = ⟪zA, d_edge⟫ • d_edge - ⟪zA, n₁⟫ • n₂ := by
      simp only [e', ν', zA, inner_sub_left, real_inner_smul_left]
      module
    rw [hlin, hzA_d, zero_smul, zero_sub, smul_neg, smul_smul, ← hprod, neg_smul]
  let u' : ℕ → Space := fun i => if i ≤ U.m + 1 then U.u i else U.u (U.m + 1)
  let S' : ℕ → ℝ := fun i => if i ≤ U.m + 1 then U.S i else U.S (U.m + 1)
  let e_s : ℕ → Space := fun i => if i < U.m + 1 then U.e i else e'
  let ν_s : ℕ → Space := fun i => if i < U.m + 1 then U.ν i else ν'
  let d_s : ℕ → Space := fun i => if i < U.m + 1 then U.d i else d_edge
  let α_s : ℕ → ℝ := fun i => if i < U.m + 1 then U.α i else α_last
  let β_s : ℕ → ℝ := fun i => if i < U.m + 1 then U.β i else β_last
  have hu0 : U.u 0 = (a : Space) := by rw [U.hu_eq 0 (Nat.zero_le _), U.ht0, hτ.1]
  have hum : U.u (U.m + 1) = (b : Space) := by rw [U.hu_eq _ le_rfl, U.ht1, hτ.2.1]
  have hq1_b : (U.q U.m).1 (b : Space) = (U.q U.m).2 := (hact (U.q U.m) (U.hqs U.m hm_lt)).2 (Or.inl rfl)
  have hq2_b : q₂.1 (b : Space) = q₂.2 := (hact q₂ hq₂s).2 (Or.inr rfl)
  have hedges : ∀ᶠ c : ℝ in 𝓝 0, ∀ i ∈ Finset.Ioo 0 (U.m + 2),
      u' i + c • d_s i ∈
        (if i < U.m + 1 then {x | x ∈ P ∧ (U.q (i - 1)).1 x = (U.q (i - 1)).2} ∩
          {x | x ∈ P ∧ (U.q i).1 x = (U.q i).2}
        else {x | x ∈ P ∧ (U.q U.m).1 x = (U.q U.m).2} ∩ {x | x ∈ P ∧ q₂.1 x = q₂.2}) := by
    rw [Filter.eventually_all_finset]
    intro i hi
    have hi' := Finset.mem_Ioo.1 hi
    by_cases hilt : i < U.m + 1
    · simp only [u', d_s, hilt, hilt.le, if_true]
      have hui : U.u i = (τ (U.t i) : Space) := U.hu_eq i hilt.le
      have h0 : (U.q (i - 1)).1 (U.u i) = (U.q (i - 1)).2 := by
        have hm1 : i - 1 < U.m + 1 := by omega
        have heq : i - 1 + 1 = i := by omega
        rw [hui]
        exact (U.hpiece (i - 1) hm1 (U.t i) ⟨by rw [← heq]; exact (U.hlt (i - 1) hm1).le,
          by rw [heq]⟩).1
      have h1 : (U.q i).1 (U.u i) = (U.q i).2 := by
        rw [hui]
        exact (U.hpiece i hilt (U.t i) ⟨le_rfl, (U.hlt i hilt).le⟩).1
      exact OMA.eventually_edge hP (hui ▸ hτP (U.t i)) h0 h1 (U.hact i hi'.1 hilt)
        (U.hdq1 i hi'.1 hilt) (U.hdq2 i hi'.1 hilt)
    · have hieq : i = U.m + 1 := by omega
      subst hieq
      simp only [u', d_s, le_refl, lt_self_iff_false, if_true, if_false, hum]
      exact OMA.eventually_edge hP (OMA.exists_face hP b.2).1 hq1_b hq2_b hact hd_q1 hd_q2
  obtain ⟨δ, hδ, hδ_edge⟩ := Metric.eventually_nhds_iff.1 hedges
  have hstrip := OMA.strip (U.m + 1) u' e_s ν_s d_s S' α_s β_s
    (by simp [S', U.hS0])
    (fun i hi => by
      by_cases hilt : i < U.m + 1
      · left; simp only [S', hilt.le, show i + 1 ≤ U.m + 1 by omega, if_true]; exact U.hSlt i hilt
      · right
        have hieq : i = U.m + 1 := by omega
        subst hieq
        refine ⟨Nat.succ_pos _, rfl, ?_⟩
        simp [S'])
    (fun i hi => by
      dsimp only [e_s]; split_ifs with hilt
      · exact U.he i hilt
      · exact he'_norm)
    (fun i hi => by
      dsimp only [ν_s]; split_ifs with hilt
      · exact U.hν i hilt
      · exact hν'_norm)
    (fun i hi => by
      dsimp only [e_s, ν_s]; split_ifs with hilt
      · exact U.ho i hilt
      · exact ho')
    (fun i hi => by
      by_cases hilt : i < U.m + 1
      · simp only [u', S', e_s, hilt, hilt.le, show i + 1 ≤ U.m + 1 by omega, if_true]
        exact U.hu i hilt
      · have hieq : i = U.m + 1 := by omega
        subst hieq
        simp [u', S'])
    (fun i hi0 hi => by
      dsimp only [β_s]; split_ifs with hilt
      · exact U.hβ i hi0 hilt
      · exact hβ_ne)
    (fun i hi0 hi => by
      dsimp only [d_s, α_s, β_s, e_s, ν_s]; split_ifs with hilt
      · exact U.hd1 i hi0 hilt
      · exact hd_last_p)
    (fun i hi => by
      by_cases hilt : i < U.m
      · simp only [d_s, α_s, β_s, e_s, ν_s, show i + 1 < U.m + 1 by omega,
          show i < U.m + 1 by omega, if_true]
        exact U.hd2 i hilt
      · have hieq : i = U.m := by omega
        subst hieq
        simp only [d_s, α_s, β_s, e_s, ν_s, lt_self_iff_false, Nat.lt_succ_self, if_true, if_false]
        exact hd_last_m)
    hδ
  filter_upwards [hstrip] with w hw p hp hpq
  have hside : ∀ i, i + 1 = U.m + 1 + 1 → S' i = S' (U.m + 1 + 1) →
      0 ≤ β_s i * (β_s i * w.1 - α_s i * w.2) := by
    intro i hieq _
    have hi : i = U.m + 1 := by omega
    subst hi
    simp only [α_s, β_s, lt_self_iff_false, if_false]
    have hpb : (p : Space) - b = w.1 • e' + w.2 • ν' := by
      rw [hp]; abel
    have ho'_sym : ⟪ν', e'⟫ = 0 := by rw [real_inner_comm]; exact ho'
    have hw1 : w.1 = ⟪(p : Space) - b, e'⟫ := by
      rw [hpb, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, he'_norm, ho'_sym]
      ring
    have hw2 : w.2 = ⟪(p : Space) - b, ν'⟫ := by
      rw [hpb, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hν'_norm, ho']
      ring
    have hpb_q2 : q₂.1 ((p : Space) - b) = 0 := by rw [map_sub, hpq, hq2_b, sub_self]
    have hpb_q1 : (U.q U.m).1 ((p : Space) - b) ≤ 0 := by
      have hpP : (p : Space) ∈ P := (OMA.exists_face hP p.2).1
      have hle : (U.q U.m).1 (p : Space) ≤ (U.q U.m).2 := (hP.subset hpP :) (U.q U.m) (U.hqs U.m hm_lt)
      rw [map_sub, hq1_b]
      exact sub_nonpos.2 hle
    have hpb_n2 : 0 ≤ ⟪(p : Space) - b, n₂⟫ := by
      have hexp := OMA.ker_eq_smul_add_smul hq₂0 hd_norm hn2_norm hd_o2 hd_q2 hn2_q2 hpb_q2
      have hq := congrArg (U.q U.m).1 hexp
      rw [map_add, (U.q U.m).1.map_smul _ d_edge, (U.q U.m).1.map_smul _ n₂,
        hd_q1, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hq
      nlinarith only [hq, hpb_q1, hn2_neg]
    have hcalc : β_last * (β_last * w.1 - α_last * w.2) =
        (-⟪U.e U.m, n₁⟫) * ⟪(p : Space) - b, n₂⟫ := by
      rw [hw1, hw2]
      calc β_last * (β_last * ⟪(p : Space) - b, e'⟫ - α_last * ⟪(p : Space) - b, ν'⟫)
          = ⟪(p : Space) - b, β_last • (β_last • e' - α_last • ν')⟫ := by
            simp only [real_inner_smul_right, inner_sub_right]
        _ = ⟪(p : Space) - b, (-⟪U.e U.m, n₁⟫) • n₂⟫ := by rw [hside_vec]
        _ = (-⟪U.e U.m, n₁⟫) * ⟪(p : Space) - b, n₂⟫ := by rw [real_inner_smul_right]
    rw [hcalc]
    exact mul_nonneg (by linarith only [hem_n1_neg]) hpb_n2
  obtain ⟨q_c, hq0, hqm, hqi, hsum⟩ := hw hside
  simp only [u', e_s, ν_s, S', Nat.zero_le, Nat.not_succ_le_self, lt_self_iff_false,
    if_true, if_false, hum] at hq0 hqm hsum
  have hmem_mid : ∀ i, 0 < i → i < U.m + 2 →
      q_c i ∈
        (if i < U.m + 1 then {x | x ∈ P ∧ (U.q (i - 1)).1 x = (U.q (i - 1)).2} ∩
          {x | x ∈ P ∧ (U.q i).1 x = (U.q i).2}
        else {x | x ∈ P ∧ (U.q U.m).1 x = (U.q U.m).2} ∩ {x | x ∈ P ∧ q₂.1 x = q₂.2}) := by
    intro i hi0 him
    obtain ⟨c, hc, hci⟩ := hqi i hi0 him
    rw [hci]
    exact hδ_edge (by simpa [Real.dist_eq] using hc) i (Finset.mem_Ioo.2 ⟨hi0, him⟩)
  let F : ℕ → Set Space := fun i =>
    if i < U.m + 1 then {x | x ∈ P ∧ (U.q i).1 x = (U.q i).2}
    else {x | x ∈ P ∧ q₂.1 x = q₂.2}
  have hFconv : ∀ i, Convex ℝ (F i) := fun i => by
    dsimp only [F]; split_ifs <;> exact OMA.convex_face_g4 hcP _
  have hFS : ∀ i, F i ⊆ frontier P := fun i => by
    dsimp only [F]; split_ifs with hi
    · exact OMA.face_subset_frontier hP (U.hqs i hi) (U.hq0 i hi)
    · exact OMA.face_subset_frontier hP hq₂s hq₂0
  let q_s : ℕ → frontier P := fun i =>
    if h0 : i = 0 then a
    else if hm : i = U.m + 2 then p
    else if hi : i < U.m + 2 then
      ⟨q_c i, hFS i (by
        have hm' := hmem_mid i (by omega) hi
        dsimp only [F]
        split_ifs at hm' ⊢
        · exact hm'.2
        · exact hm'.2)⟩
    else a
  have hqs_val : ∀ i ≤ U.m + 2, (q_s i : Space) = q_c i := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0; simp only [q_s, dite_true, hq0, hu0]
    · by_cases hm : i = U.m + 2
      · subst hm; simp only [q_s, h0, dite_false, dite_true, hqm, hp]
      · have hlt : i < U.m + 2 := by omega
        simp only [q_s, h0, hm, hlt, dite_false, dite_true]
  have hq_0 : q_s 0 = a := by simp only [q_s, dite_true]
  have hq_m : q_s (U.m + 2) = p := by simp only [q_s, Nat.succ_ne_zero, dite_false, dite_true]
  have hsum_eq : ∑ i ∈ Finset.range (U.m + 2), ‖(q_s (i + 1) : Space) - q_s i‖ =
      ∑ i ∈ Finset.range (U.m + 2), ‖q_c (i + 1) - q_c i‖ :=
    Finset.sum_congr rfl fun i hi => by
      have hi' := Finset.mem_range.1 hi
      rw [hqs_val i (by omega), hqs_val (i + 1) (by omega)]
  have hdist_le : surfaceDist (frontier P) a p ≤ √((surfaceDist (frontier P) a b + w.1) ^ 2 + w.2 ^ 2) := by
    have hle := OMA.surfaceDist_le_sum hfin q_s F hFconv hFS (U.m + 2) (fun i hi => ?_) (fun i hi => ?_)
      (Nat.succ_pos _)
    · rwa [hq_0, hq_m, hsum_eq, hsum, U.hSn] at hle
    · rw [hqs_val i hi.le]
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simp only [F, Nat.succ_pos, if_true, hq0, hu0]
        refine ⟨(OMA.exists_face hP a.2).1, ?_⟩
        have := (U.hpiece 0 (Nat.succ_pos _) (U.t 0) ⟨le_rfl, (U.hlt 0 (Nat.succ_pos _)).le⟩).1
        rwa [U.ht0, hτ.1] at this
      · have hm' := hmem_mid i hi0 hi
        dsimp only [F]
        split_ifs at hm' ⊢
        · exact hm'.2
        · exact hm'.2
    · rw [hqs_val (i + 1) hi]
      by_cases hi1 : i + 1 = U.m + 2
      · have hieq : i = U.m + 1 := by omega
        subst hieq
        simp only [F, lt_self_iff_false, if_false, hqm, ← hp]
        exact ⟨(OMA.exists_face hP p.2).1, hpq⟩
      · have hm' := hmem_mid (i + 1) (Nat.succ_pos _) (by omega)
        by_cases hilt : i < U.m
        · have hilt1 : i + 1 < U.m + 1 := by omega
          simp only [hilt1, if_true] at hm'
          simp only [F, show i < U.m + 1 by omega, if_true]
          simpa using hm'.1
        · have hieq : i = U.m := by omega
          subst hieq
          simp only [lt_self_iff_false, if_false] at hm'
          simp only [F, Nat.lt_succ_self, if_true]
          exact hm'.1
  have hnn : 0 ≤ surfaceDist (frontier P) a p := OMA.surfaceDist_nonneg_g4 a p
  have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg ((surfaceDist (frontier P) a b + w.1) ^ 2 + w.2 ^ 2)]) hdist_le
  rw [Real.sq_sqrt (by positivity)] at hsq
  linarith
theorem OMA.hinge_at_edge {P : Set Space}
    {s : Finset ((StrongDual ℝ Space) × ℝ)} (hP : P = {x | ∀ q ∈ s, q.1 x ≤ q.2})
    (hfin : ∀ x y : frontier P, surfaceEDist (frontier P) x y ≠ ⊤)
    {a b : frontier P} {τ : unitInterval → frontier P}
    (hτ : IsSegment (surfaceDist (frontier P)) a b τ) (U : OMA.Unfolding s P a b τ)
    {q₂ : (StrongDual ℝ Space) × ℝ} (hq₂s : q₂ ∈ s) (hq₂0 : q₂.1 ≠ 0) (hne : U.q U.m ≠ q₂)
    (hact : ∀ q' ∈ s, q'.1 (b : Space) = q'.2 ↔ q' = U.q U.m ∨ q' = q₂)
    {e₁ e₂ d_edge : Space} {L : ℝ}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hd_norm : ‖d_edge‖ = 1)
    (he₁_q1 : (U.q U.m).1 e₁ = 0) (he₁_q2 : 0 < q₂.1 e₁)
    (he₂_q2 : q₂.1 e₂ = 0) (he₂_q1 : (U.q U.m).1 e₂ < 0)
    (hd_q1 : (U.q U.m).1 d_edge = 0) (hd_q2 : q₂.1 d_edge = 0)
    (hfold : ⟪e₁, d_edge⟫ = ⟪e₂, d_edge⟫)
    {γ : ℝ → frontier P}
    (hγ_le : ∀ᶠ h in 𝓝[≤] (0 : ℝ), (U.q U.m).1 (γ h) = (U.q U.m).2 ∧
      (γ h : Space) = (b : Space) + (h * L) • e₁)
    (hγ_ge : ∀ᶠ h in 𝓝[≥] (0 : ℝ), q₂.1 (γ h) = q₂.2 ∧
      (γ h : Space) = (b : Space) + (h * L) • e₂) :
    ∃ k : ℝ, ∀ᶠ h in 𝓝 (0 : ℝ),
      surfaceDist (frontier P) a (γ h) ^ 2 ≤
        surfaceDist (frontier P) a b ^ 2 + k * h + L ^ 2 * h ^ 2 := by
  have hcP := OMA.convex_polytope_g4 hP
  have hm_lt : U.m < U.m + 1 := Nat.lt_succ_self _
  have hq1_0 : (U.q U.m).1 ≠ 0 := U.hq0 U.m hm_lt
  have hq1_s : U.q U.m ∈ s := U.hqs U.m hm_lt
  have hq1_b : (U.q U.m).1 (b : Space) = (U.q U.m).2 := (hact _ hq1_s).2 (Or.inl rfl)
  have hq2_b : q₂.1 (b : Space) = q₂.2 := (hact _ hq₂s).2 (Or.inr rfl)
  obtain ⟨n₁, hn1_norm, hn1_q1, hn1_o, hn1_neg⟩ :=
    OMA.exists_inward_unit_normal (f := (U.q U.m).1) (g := q₂.1) (v := -e₁)
      hd_norm hd_q1 hd_q2 (by rw [map_neg, he₁_q1, neg_zero]) (by rw [map_neg]; linarith)
  obtain ⟨n₂, hn2_norm, hn2_q2, hn2_o, hn2_neg⟩ :=
    OMA.exists_inward_unit_normal (f := q₂.1) (g := (U.q U.m).1) (v := e₂)
      hd_norm hd_q2 hd_q1 he₂_q2 he₂_q1
  have hd_o1 : ⟪d_edge, n₁⟫ = 0 := by rwa [real_inner_comm]
  have hd_o2 : ⟪d_edge, n₂⟫ = 0 := by rwa [real_inner_comm]
  have hum : U.u (U.m + 1) = (b : Space) := by rw [U.hu_eq _ le_rfl, U.ht1, hτ.2.1]
  have hq2_em_nn : 0 ≤ q₂.1 (U.e U.m) := by
    have hstep := U.hu U.m hm_lt
    have hq := congrArg q₂.1 hstep
    rw [hum, hq2_b, map_add, map_smul, smul_eq_mul] at hq
    have humP : U.u U.m ∈ P := by
      rw [U.hu_eq U.m (Nat.le_succ _)]
      exact (OMA.exists_face hP (τ (U.t U.m)).2).1
    have hle := (hP.subset humP :) q₂ hq₂s
    have hpos : 0 < U.S (U.m + 1) - U.S U.m := sub_pos.2 (U.hSlt U.m hm_lt)
    nlinarith only [hq, hle, hpos]
  rcases eq_or_lt_of_le hq2_em_nn with hq2_em_0 | hq2_em_pos
  · 
    have hq2_um : q₂.1 (U.u U.m) = q₂.2 := by
      have hstep := U.hu U.m hm_lt
      have hq := congrArg q₂.1 hstep
      rw [hum, hq2_b, map_add, map_smul, ← hq2_em_0, smul_zero, add_zero] at hq
      exact hq.symm
    have hm0 : U.m = 0 := by
      by_contra hne0
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne0
      have hact_m := U.hact U.m (by omega) hm_lt q₂ hq₂s
      rcases hact_m.1 hq2_um with rfl | h_eq
      · have hlv := U.hleave (U.m - 1) (by omega) 1
          (by rw [show U.m - 1 + 1 = U.m by omega, ← U.ht1]; exact U.hlt U.m hm_lt)
        rw [hτ.2.1] at hlv
        exact hlv.ne hq2_b
      · exact hne h_eq.symm
    have ha_q1 : (U.q U.m).1 (a : Space) = (U.q U.m).2 := by
      have := (U.hpiece 0 (Nat.succ_pos _) (U.t 0) ⟨le_rfl, (U.hlt 0 (Nat.succ_pos _)).le⟩).1
      rwa [U.ht0, hτ.1, ← hm0] at this
    have ha_q2 : q₂.1 (a : Space) = q₂.2 := by
      rw [hm0, U.hu_eq 0 (Nat.zero_le _), U.ht0, hτ.1] at hq2_um
      exact hq2_um
    have hba : (b : Space) - a = surfaceDist (frontier P) a b • U.e U.m := by
      have hstep := U.hu U.m hm_lt
      rw [hum, U.hSn] at hstep
      rw [hm0] at hstep ⊢
      rw [U.hu_eq 0 (Nat.zero_le _), U.ht0, hτ.1, U.hS0, sub_zero] at hstep
      rw [hstep]
      abel
    have hem_par : U.e U.m = ⟪U.e U.m, d_edge⟫ • d_edge := by
      have hexp := OMA.ker_eq_smul_add_smul hq1_0 hd_norm hn1_norm hd_o1 hd_q1 hn1_q1
        (U.heq U.m hm_lt)
      have hq := congrArg q₂.1 hexp
      rw [← hq2_em_0, map_add, q₂.1.map_smul _ d_edge, q₂.1.map_smul _ n₁,
        hd_q2, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hq
      have h0 : ⟪U.e U.m, n₁⟫ = 0 := (mul_eq_zero.1 hq.symm).resolve_right hn1_neg.ne
      rw [h0, zero_smul, add_zero] at hexp
      exact hexp
    have hinner_eq : ⟪U.e U.m, e₁⟫ = ⟪U.e U.m, e₂⟫ := by
      rw [hem_par, real_inner_smul_left, real_inner_smul_left, real_inner_comm e₁ d_edge,
        real_inner_comm e₂ d_edge, hfold]
    refine ⟨2 * surfaceDist (frontier P) a b * L * ⟪U.e U.m, e₁⟫, ?_⟩
    rw [show 𝓝 (0 : ℝ) = 𝓝[≤] (0 : ℝ) ⊔ 𝓝[≥] (0 : ℝ) by
      rw [← nhdsWithin_union, Iic_union_Ici, nhdsWithin_univ]]
    rw [Filter.eventually_sup]
    constructor
    · filter_upwards [hγ_le] with h ⟨hγq, hγe⟩
      have hd_eq := OMA.surfaceDist_eq_of_face (OMA.convex_face_g4 hcP (U.q U.m))
        (OMA.face_subset_frontier hP hq1_s hq1_0) hfin a (γ h)
        ⟨(OMA.exists_face hP a.2).1, ha_q1⟩ ⟨(OMA.exists_face hP (γ h).2).1, hγq⟩
      rw [hd_eq, dist_comm, dist_eq_norm, hγe,
        show (b : Space) + (h * L) • e₁ - a = ((b : Space) - a) + (h * L) • e₁ by abel,
        hba, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        U.he U.m hm_lt, he₁, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
      exact le_of_eq (by ring)
    · filter_upwards [hγ_ge] with h ⟨hγq, hγe⟩
      have hd_eq := OMA.surfaceDist_eq_of_face (OMA.convex_face_g4 hcP q₂)
        (OMA.face_subset_frontier hP hq₂s hq₂0) hfin a (γ h)
        ⟨(OMA.exists_face hP a.2).1, ha_q2⟩ ⟨(OMA.exists_face hP (γ h).2).1, hγq⟩
      rw [hd_eq, dist_comm, dist_eq_norm, hγe,
        show (b : Space) + (h * L) • e₂ - a = ((b : Space) - a) + (h * L) • e₂ by abel,
        hba, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        U.he U.m hm_lt, he₂, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs,
        ← hinner_eq]
      exact le_of_eq (by ring)
  · 
    let e' : Space := ⟪U.e U.m, d_edge⟫ • d_edge - ⟪U.e U.m, n₁⟫ • n₂
    let ν' : Space := ⟪U.ν U.m, d_edge⟫ • d_edge - ⟪U.ν U.m, n₁⟫ • n₂
    have hU_e1 : ⟪e₁, d_edge⟫ • d_edge - ⟪e₁, n₁⟫ • n₂ = e₂ := by
      have he1_exp := OMA.ker_eq_smul_add_smul hq1_0 hd_norm hn1_norm hd_o1 hd_q1 hn1_q1 he₁_q1
      have he2_exp := OMA.ker_eq_smul_add_smul hq₂0 hd_norm hn2_norm hd_o2 hd_q2 hn2_q2 he₂_q2
      have h1_neg : ⟪e₁, n₁⟫ < 0 := by
        have hq := congrArg q₂.1 he1_exp
        rw [map_add, q₂.1.map_smul _ d_edge, q₂.1.map_smul _ n₁,
          hd_q2, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hq
        nlinarith only [hq, he₁_q2, hn1_neg]
      have h2_pos : 0 < ⟪e₂, n₂⟫ := by
        have hq := congrArg (U.q U.m).1 he2_exp
        rw [map_add, (U.q U.m).1.map_smul _ d_edge, (U.q U.m).1.map_smul _ n₂,
          hd_q1, smul_eq_mul, smul_eq_mul, mul_zero, zero_add] at hq
        nlinarith only [hq, he₂_q1, hn2_neg]
      have hsq1 := OMA.norm_sq_ker_eq_add hq1_0 hd_norm hn1_norm hd_o1 hd_q1 hn1_q1 he₁_q1
      have hsq2 := OMA.norm_sq_ker_eq_add hq₂0 hd_norm hn2_norm hd_o2 hd_q2 hn2_q2 he₂_q2
      rw [he₁, one_pow] at hsq1
      rw [he₂, one_pow, ← hfold] at hsq2
      have hneg_eq : -⟪e₁, n₁⟫ = ⟪e₂, n₂⟫ := by nlinarith only [hsq1, hsq2, h1_neg, h2_pos]
      conv_rhs => rw [he2_exp]
      rw [← hfold, ← hneg_eq, neg_smul, sub_eq_add_neg]
    have hinner_eq : ⟪e₂, e'⟫ = ⟪e₁, U.e U.m⟫ := by
      rw [← hU_e1]
      simp only [e', inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hd_norm, hn2_norm, hd_o2, hn2_o]
      rw [OMA.inner_ker_eq_add hq1_0 hd_norm hn1_norm hd_o1 hd_q1 hn1_q1 he₁_q1 (U.heq U.m hm_lt)]
      ring
    have hU_inner : ∀ v w : Space, (U.q U.m).1 v = 0 → (U.q U.m).1 w = 0 →
        ⟪⟪v, d_edge⟫ • d_edge - ⟪v, n₁⟫ • n₂, ⟪w, d_edge⟫ • d_edge - ⟪w, n₁⟫ • n₂⟫ = ⟪v, w⟫ := by
      intro v w hv hw
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hd_norm, hn2_norm, hd_o2, hn2_o]
      rw [OMA.inner_ker_eq_add hq1_0 hd_norm hn1_norm hd_o1 hd_q1 hn1_q1 hv hw]
      ring
    have he'_norm : ‖e'‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg e'), ← real_inner_self_eq_norm_sq,
        hU_inner _ _ (U.heq U.m hm_lt) (U.heq U.m hm_lt), real_inner_self_eq_norm_sq,
        U.he U.m hm_lt, one_pow, Real.sqrt_one]
    have hν'_norm : ‖ν'‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg ν'), ← real_inner_self_eq_norm_sq,
        hU_inner _ _ (U.hνq U.m hm_lt) (U.hνq U.m hm_lt), real_inner_self_eq_norm_sq,
        U.hν U.m hm_lt, one_pow, Real.sqrt_one]
    have ho' : ⟪e', ν'⟫ = 0 := by
      rw [hU_inner _ _ (U.heq U.m hm_lt) (U.hνq U.m hm_lt), U.ho U.m hm_lt]
    have he'_q2 : q₂.1 e' = 0 := by simp [e', hd_q2, hn2_q2]
    have hν'_q2 : q₂.1 ν' = 0 := by simp [ν', hd_q2, hn2_q2]
    refine ⟨2 * surfaceDist (frontier P) a b * L * ⟪e₁, U.e U.m⟫, ?_⟩
    rw [show 𝓝 (0 : ℝ) = 𝓝[≤] (0 : ℝ) ⊔ 𝓝[≥] (0 : ℝ) by
      rw [← nhdsWithin_union, Iic_union_Ici, nhdsWithin_univ]]
    rw [Filter.eventually_sup]
    constructor
    · have hw_same := OMA.strip_same_face hP hfin hτ U
      have htend : Filter.Tendsto (fun h : ℝ => (h * L * ⟪e₁, U.e U.m⟫, h * L * ⟪e₁, U.ν U.m⟫))
          (𝓝[≤] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds
          ((((continuous_id.mul continuous_const).mul continuous_const).prodMk
            ((continuous_id.mul continuous_const).mul continuous_const) :
            Continuous fun h : ℝ => (h * L * ⟪e₁, U.e U.m⟫, h * L * ⟪e₁, U.ν U.m⟫)).tendsto' 0 0 (by simp))
      filter_upwards [htend.eventually hw_same, hγ_le] with h hst ⟨hγq, hγe⟩
      have he1_exp := OMA.ker_eq_smul_add_smul hq1_0 (U.he U.m hm_lt) (U.hν U.m hm_lt)
        (U.ho U.m hm_lt) (U.heq U.m hm_lt) (U.hνq U.m hm_lt) he₁_q1
      have hsq1 := OMA.norm_sq_ker_eq_add hq1_0 (U.he U.m hm_lt) (U.hν U.m hm_lt)
        (U.ho U.m hm_lt) (U.heq U.m hm_lt) (U.hνq U.m hm_lt) he₁_q1
      rw [he₁, one_pow] at hsq1
      have hp_eq : (γ h : Space) = (b : Space) + (h * L * ⟪e₁, U.e U.m⟫) • U.e U.m +
          (h * L * ⟪e₁, U.ν U.m⟫) • U.ν U.m := by
        rw [hγe]
        conv_lhs => rw [he1_exp]
        module
      have hbd := hst (γ h) hp_eq hγq
      have hquad : (h * L * ⟪e₁, U.e U.m⟫) ^ 2 + (h * L * ⟪e₁, U.ν U.m⟫) ^ 2 = L ^ 2 * h ^ 2 := by
        calc (h * L * ⟪e₁, U.e U.m⟫) ^ 2 + (h * L * ⟪e₁, U.ν U.m⟫) ^ 2
            = (L ^ 2 * h ^ 2) * (⟪e₁, U.e U.m⟫ ^ 2 + ⟪e₁, U.ν U.m⟫ ^ 2) := by ring
          _ = L ^ 2 * h ^ 2 := by rw [← hsq1, mul_one]
      rw [hquad] at hbd
      linarith only [hbd]
    · have hw_cross := OMA.strip_cross_face hP hfin hτ U hq₂s hq₂0 hact hq2_em_pos
        hd_norm hd_q1 hd_q2 hn1_norm hn1_q1 hn1_o hn1_neg hn2_norm hn2_q2 hn2_o hn2_neg
      have htend : Filter.Tendsto (fun h : ℝ => (h * L * ⟪e₂, e'⟫, h * L * ⟪e₂, ν'⟫))
          (𝓝[≥] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds
          ((((continuous_id.mul continuous_const).mul continuous_const).prodMk
            ((continuous_id.mul continuous_const).mul continuous_const) :
            Continuous fun h : ℝ => (h * L * ⟪e₂, e'⟫, h * L * ⟪e₂, ν'⟫)).tendsto' 0 0 (by simp))
      filter_upwards [htend.eventually hw_cross, hγ_ge] with h hst ⟨hγq, hγe⟩
      have he2_exp := OMA.ker_eq_smul_add_smul hq₂0 he'_norm hν'_norm ho' he'_q2 hν'_q2 he₂_q2
      have hsq2 := OMA.norm_sq_ker_eq_add hq₂0 he'_norm hν'_norm ho' he'_q2 hν'_q2 he₂_q2
      rw [he₂, one_pow] at hsq2
      have hp_eq : (γ h : Space) = (b : Space) + (h * L * ⟪e₂, e'⟫) • e' +
          (h * L * ⟪e₂, ν'⟫) • ν' := by
        rw [hγe]
        conv_lhs => rw [he2_exp]
        module
      have hbd := hst (γ h) hp_eq hγq
      have hquad : (h * L * ⟪e₂, e'⟫) ^ 2 + (h * L * ⟪e₂, ν'⟫) ^ 2 = L ^ 2 * h ^ 2 := by
        calc (h * L * ⟪e₂, e'⟫) ^ 2 + (h * L * ⟪e₂, ν'⟫) ^ 2
            = (L ^ 2 * h ^ 2) * (⟪e₂, e'⟫ ^ 2 + ⟪e₂, ν'⟫ ^ 2) := by ring
          _ = L ^ 2 * h ^ 2 := by rw [← hsq2, mul_one]
      rw [hquad, hinner_eq] at hbd
      linarith only [hbd]
theorem OMA.no_second_face_of_faceStart {P : Set Space}
    {s : Finset ((StrongDual ℝ Space) × ℝ)} {z x : frontier P}
    {σ : unitInterval → frontier P} (hσ : IsSegment (surfaceDist (frontier P)) z x σ)
    {q_z : (StrongDual ℝ Space) × ℝ} (hqz_u : ∀ q ∈ s, q.1 (z : Space) = q.2 → q = q_z)
    (U : OMA.Unfolding s P z x σ) :
    U.q 0 = q_z ∧
      ∀ j < U.m + 1, ∀ q' ∈ s, q' ≠ U.q j →
        ¬ (q'.1 (U.u j) = q'.2 ∧ q'.1 (U.u (j + 1)) = q'.2) := by
  have hq0_eq : U.q 0 = q_z := by
    apply hqz_u (U.q 0) (U.hqs 0 (Nat.succ_pos _))
    have := (U.hpiece 0 (Nat.succ_pos _) (U.t 0) ⟨le_rfl, (U.hlt 0 (Nat.succ_pos _)).le⟩).1
    rwa [U.ht0, hσ.1] at this
  refine ⟨hq0_eq, fun j hj q' hq' hne ⟨h0, h1⟩ => ?_⟩
  cases j with
  | zero =>
    rw [U.hu_eq 0 (Nat.zero_le _), U.ht0, hσ.1] at h0
    exact hne (hq0_eq.symm ▸ hqz_u q' hq' h0)
  | succ k =>
    rcases (U.hact (k + 1) (Nat.succ_pos _) hj q' hq').1 h0 with rfl | h_eq
    · have hlv := U.hleave k (by omega) (U.t (k + 2)) (U.hlt (k + 1) hj)
      rw [show k + 1 - 1 = k by omega] at h1
      rw [U.hu_eq (k + 2) (by omega)] at h1
      exact hlv.ne h1
    · exact hne h_eq
theorem OMA.stripAt_interior_face {P : Set Space}
    {s : Finset ((StrongDual ℝ Space) × ℝ)}
    (hP : P = {x | ∀ q ∈ s, q.1 x ≤ q.2})
    (hfin : ∀ x y : frontier P, surfaceEDist (frontier P) x y ≠ ⊤)
    {z x y : frontier P} {σx : unitInterval → frontier P}
    {q_z : (StrongDual ℝ Space) × ℝ}
    (hσx : IsSegment (surfaceDist (frontier P)) z x σx)
    (hqz_u : ∀ q ∈ s, q.1 (z : Space) = q.2 → q = q_z)
    (U_x : OMA.Unfolding s P z x σx)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {τ : unitInterval → frontier P}
    (hτ : IsSegment (surfaceDist (frontier P)) y (σx ⟨t, Ioo_subset_Icc_self ht⟩) τ)
    (Uτ : OMA.Unfolding s P y (σx ⟨t, Ioo_subset_Icc_self ht⟩) τ)
    {j : ℕ} (hj : j < U_x.m + 1)
    (htj1 : U_x.t j < (⟨t, Ioo_subset_Icc_self ht⟩ : unitInterval))
    (htj2 : (⟨t, Ioo_subset_Icc_self ht⟩ : unitInterval) < U_x.t (j + 1)) :
    ∃ m : ℝ, ∀ᶠ r in 𝓝 t,
      surfaceDist (frontier P) y (σx (projIcc 0 1 zero_le_one r)) ^ 2 -
        surfaceDist (frontier P) z x ^ 2 * r ^ 2 ≤
      surfaceDist (frontier P) y (σx (projIcc 0 1 zero_le_one t)) ^ 2 -
        surfaceDist (frontier P) z x ^ 2 * t ^ 2 + m * (r - t) := by
  let t₀ : unitInterval := ⟨t, Ioo_subset_Icc_self ht⟩
  let p₀ : frontier P := σx t₀
  let D : ℝ → ℝ := fun r => surfaceDist (frontier P) y (σx (projIcc 0 1 zero_le_one r))
  let L : ℝ := surfaceDist (frontier P) z x
  obtain ⟨-, hno2⟩ := OMA.no_second_face_of_faceStart hσx hqz_u U_x
  have hp0_uniq : ∀ q' ∈ s, q'.1 (p₀ : Space) = q'.2 → q' = U_x.q j := by
    intro q' hq' hq'p
    by_contra hne
    have hpiece := (U_x.hpiece j hj t₀ ⟨htj1.le, htj2.le⟩).2
    have hlt' : (U_x.t j : ℝ) < U_x.t (j + 1) := U_x.hlt j hj
    have htj1' : (U_x.t j : ℝ) < t₀ := htj1
    have htj2' : (t₀ : ℝ) < U_x.t (j + 1) := htj2
    set lam : ℝ := ((t₀ : ℝ) - U_x.t j) / (U_x.t (j + 1) - U_x.t j)
    have hlam0 : 0 < lam := div_pos (sub_pos.2 htj1') (sub_pos.2 hlt')
    have hlam1 : lam < 1 := (div_lt_one (sub_pos.2 hlt')).2 (sub_lt_sub_right htj2' _)
    have hq_comb : q'.1 (p₀ : Space) =
        (1 - lam) * q'.1 (U_x.u j) + lam * q'.1 (U_x.u (j + 1)) := by
      change q'.1 (σx t₀ : Space) = _
      rw [hpiece, AffineMap.lineMap_apply_module, map_add, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul]
    have hu1 : q'.1 (U_x.u j) ≤ q'.2 := by
      have hm : U_x.u j ∈ P := U_x.hu_eq j hj.le ▸ (OMA.exists_face hP (σx (U_x.t j)).2).1
      exact (hP.subset hm :) q' hq'
    have hu2 : q'.1 (U_x.u (j + 1)) ≤ q'.2 := by
      have hm : U_x.u (j + 1) ∈ P := U_x.hu_eq (j + 1) hj ▸ (OMA.exists_face hP (σx (U_x.t (j + 1))).2).1
      exact (hP.subset hm :) q' hq'
    have heq1 : q'.1 (U_x.u j) = q'.2 := by nlinarith only [hq_comb, hq'p, hu1, hu2, hlam0, hlam1]
    have heq2 : q'.1 (U_x.u (j + 1)) = q'.2 := by nlinarith only [hq_comb, hq'p, hu1, hu2, hlam0, hlam1]
    exact hno2 j hj q' hq' hne ⟨heq1, heq2⟩
  have hqτ_eq : Uτ.q Uτ.m = U_x.q j := by
    apply hp0_uniq (Uτ.q Uτ.m) (Uτ.hqs Uτ.m (Nat.lt_succ_self _))
    have := (Uτ.hpiece Uτ.m (Nat.lt_succ_self _) 1
      ⟨by rw [← Uτ.ht1]; exact (Uτ.hlt Uτ.m (Nat.lt_succ_self _)).le,
        by rw [Uτ.ht1]⟩).1
    rwa [hτ.2.1] at this
  have hmτ_lt : Uτ.m < Uτ.m + 1 := Nat.lt_succ_self _
  have hq_ne : (Uτ.q Uτ.m).1 ≠ 0 := Uτ.hq0 Uτ.m hmτ_lt
  have heσ_q : (Uτ.q Uτ.m).1 (U_x.e j) = 0 := hqτ_eq ▸ U_x.heq j hj
  have hsame := OMA.strip_same_face hP hfin hτ Uτ
  have htend : Filter.Tendsto
      (fun r : ℝ => ((r - t) * L * ⟪U_x.e j, Uτ.e Uτ.m⟫, (r - t) * L * ⟪U_x.e j, Uτ.ν Uτ.m⟫))
      (𝓝 t) (𝓝 0) :=
    ((((continuous_id.sub continuous_const).mul continuous_const).mul continuous_const).prodMk
      (((continuous_id.sub continuous_const).mul continuous_const).mul continuous_const) :
      Continuous fun r : ℝ =>
      ((r - t) * L * ⟪U_x.e j, Uτ.e Uτ.m⟫, (r - t) * L * ⟪U_x.e j, Uτ.ν Uτ.m⟫)).tendsto' t 0
      (by simp)
  have hopen : Ioo (U_x.t j : ℝ) (U_x.t (j + 1) : ℝ) ∈ 𝓝 t :=
    isOpen_Ioo.mem_nhds ⟨htj1, htj2⟩
  refine OMA.barrier_of_hinge (D := D) (k := 2 * surfaceDist (frontier P) y p₀ * L * ⟪U_x.e j, Uτ.e Uτ.m⟫)
    (L := L) (t := t) ?_
  filter_upwards [htend.eventually hsame, hopen] with r hst hr
  have hrI : r ∈ Icc (0 : ℝ) 1 :=
    ⟨(U_x.t j).2.1.trans hr.1.le, hr.2.le.trans (U_x.t (j + 1)).2.2⟩
  let r₀ : unitInterval := ⟨r, hrI⟩
  have hr_piece : r₀ ∈ Icc (U_x.t j) (U_x.t (j + 1)) := ⟨hr.1.le, hr.2.le⟩
  have ht_piece : t₀ ∈ Icc (U_x.t j) (U_x.t (j + 1)) := ⟨htj1.le, htj2.le⟩
  have hσr_q : (Uτ.q Uτ.m).1 (σx r₀ : Space) = (Uτ.q Uτ.m).2 :=
    hqτ_eq ▸ (U_x.hpiece j hj r₀ hr_piece).1
  have hσr_pos : (σx r₀ : Space) = (p₀ : Space) + ((r - t) * L) • U_x.e j :=
    OMA.unfolding_piece_pos U_x hj hr_piece ht_piece
  have heσ_exp := OMA.ker_eq_smul_add_smul hq_ne (Uτ.he Uτ.m hmτ_lt) (Uτ.hν Uτ.m hmτ_lt)
    (Uτ.ho Uτ.m hmτ_lt) (Uτ.heq Uτ.m hmτ_lt) (Uτ.hνq Uτ.m hmτ_lt) heσ_q
  have hsq := OMA.norm_sq_ker_eq_add hq_ne (Uτ.he Uτ.m hmτ_lt) (Uτ.hν Uτ.m hmτ_lt)
    (Uτ.ho Uτ.m hmτ_lt) (Uτ.heq Uτ.m hmτ_lt) (Uτ.hνq Uτ.m hmτ_lt) heσ_q
  rw [U_x.he j hj, one_pow] at hsq
  have hp_eq : (σx r₀ : Space) = (p₀ : Space) +
      ((r - t) * L * ⟪U_x.e j, Uτ.e Uτ.m⟫) • Uτ.e Uτ.m +
      ((r - t) * L * ⟪U_x.e j, Uτ.ν Uτ.m⟫) • Uτ.ν Uτ.m := by
    rw [hσr_pos]
    conv_lhs => rw [heσ_exp]
    module
  have hbd := hst (σx r₀) hp_eq hσr_q
  have hDr : D r = surfaceDist (frontier P) y (σx r₀) := by
    simp [D, r₀, Set.projIcc_of_mem zero_le_one hrI]
  have hDt : D t = surfaceDist (frontier P) y p₀ := by
    simp [D, p₀, t₀, Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)]
  have hquad : ((r - t) * L * ⟪U_x.e j, Uτ.e Uτ.m⟫) ^ 2 +
      ((r - t) * L * ⟪U_x.e j, Uτ.ν Uτ.m⟫) ^ 2 = L ^ 2 * (r - t) ^ 2 := by
    calc ((r - t) * L * ⟪U_x.e j, Uτ.e Uτ.m⟫) ^ 2 +
          ((r - t) * L * ⟪U_x.e j, Uτ.ν Uτ.m⟫) ^ 2
        = (L ^ 2 * (r - t) ^ 2) * (⟪U_x.e j, Uτ.e Uτ.m⟫ ^ 2 + ⟪U_x.e j, Uτ.ν Uτ.m⟫ ^ 2) := by ring
      _ = L ^ 2 * (r - t) ^ 2 := by rw [← hsq, mul_one]
  rw [hDr, hDt]
  rw [hquad] at hbd
  linarith only [hbd]
theorem OMA.stripAt_interior_edge {P : Set Space}
    {s : Finset ((StrongDual ℝ Space) × ℝ)}
    (hP : P = {x | ∀ q ∈ s, q.1 x ≤ q.2})
    (hfin : ∀ x y : frontier P, surfaceEDist (frontier P) x y ≠ ⊤)
    {z x y : frontier P} {σx : unitInterval → frontier P}
    {q_z : (StrongDual ℝ Space) × ℝ}
    (hσx : IsSegment (surfaceDist (frontier P)) z x σx)
    (hqz_u : ∀ q ∈ s, q.1 (z : Space) = q.2 → q = q_z)
    (U_x : OMA.Unfolding s P z x σx)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    {τ : unitInterval → frontier P}
    (hτ : IsSegment (surfaceDist (frontier P)) y (σx ⟨t, Ioo_subset_Icc_self ht⟩) τ)
    (Uτ : OMA.Unfolding s P y (σx ⟨t, Ioo_subset_Icc_self ht⟩) τ)
    {j : ℕ} (hj : j + 1 < U_x.m + 1)
    (hteq : (⟨t, Ioo_subset_Icc_self ht⟩ : unitInterval) = U_x.t (j + 1)) :
    ∃ m : ℝ, ∀ᶠ r in 𝓝 t,
      surfaceDist (frontier P) y (σx (projIcc 0 1 zero_le_one r)) ^ 2 -
        surfaceDist (frontier P) z x ^ 2 * r ^ 2 ≤
      surfaceDist (frontier P) y (σx (projIcc 0 1 zero_le_one t)) ^ 2 -
        surfaceDist (frontier P) z x ^ 2 * t ^ 2 + m * (r - t) := by
  let t₀ : unitInterval := ⟨t, Ioo_subset_Icc_self ht⟩
  let p₀ : frontier P := σx t₀
  let D : ℝ → ℝ := fun r => surfaceDist (frontier P) y (σx (projIcc 0 1 zero_le_one r))
  let L : ℝ := surfaceDist (frontier P) z x
  obtain ⟨-, hno2⟩ := OMA.no_second_face_of_faceStart hσx hqz_u U_x
  set qA := U_x.q j
  set qB := U_x.q (j + 1)
  have hj_lt : j < U_x.m + 1 := by omega
  have hj1_lt : j + 1 < U_x.m + 1 := hj
  have hqAB_ne : qA ≠ qB := by
    simpa [qA, qB] using U_x.hqne (j + 1) (Nat.succ_pos _) hj1_lt
  have hp0_eq_u : (p₀ : Space) = U_x.u (j + 1) := by
    rw [U_x.hu_eq (j + 1) hj1_lt.le, ← hteq]
  have hact_p0 : ∀ q' ∈ s, q'.1 (p₀ : Space) = q'.2 ↔ q' = qA ∨ q' = qB := by
    rw [hp0_eq_u]
    simpa [qA, qB] using U_x.hact (j + 1) (Nat.succ_pos _) hj1_lt
  have hqB_eA : 0 < qB.1 (U_x.e j) := by
    have hqB_u1 : qB.1 (U_x.u (j + 1)) = qB.2 :=
      (hact_p0 qB (U_x.hqs (j + 1) hj1_lt)).2 (Or.inr rfl) |> fun h => hp0_eq_u ▸ h
    have hqB_u0_le : qB.1 (U_x.u j) ≤ qB.2 := by
      have hm : U_x.u j ∈ P := U_x.hu_eq j hj_lt.le ▸ (OMA.exists_face hP (σx (U_x.t j)).2).1
      exact (hP.subset hm :) qB (U_x.hqs (j + 1) hj1_lt)
    have hqB_u0_lt : qB.1 (U_x.u j) < qB.2 :=
      lt_of_le_of_ne hqB_u0_le fun heq =>
        hno2 j hj_lt qB (U_x.hqs (j + 1) hj1_lt) hqAB_ne.symm ⟨heq, hqB_u1⟩
    have hstep := congrArg qB.1 (U_x.hu j hj_lt)
    rw [hqB_u1, map_add, map_smul, smul_eq_mul] at hstep
    have hpos : 0 < U_x.S (j + 1) - U_x.S j := sub_pos.2 (U_x.hSlt j hj_lt)
    nlinarith only [hstep, hqB_u0_lt, hpos]
  have hqA_eB : qA.1 (U_x.e (j + 1)) < 0 := by
    have h0 : qA.1 (σx (U_x.t (j + 1)) : Space) = qA.2 :=
      (U_x.hpiece j hj_lt (U_x.t (j + 1)) ⟨(U_x.hlt j hj_lt).le, le_rfl⟩).1
    have h1 : qA.1 (σx (U_x.t (j + 2)) : Space) < qA.2 :=
      U_x.hleave j hj_lt (U_x.t (j + 2)) (U_x.hlt (j + 1) hj1_lt)
    have hstep := congrArg qA.1 (U_x.hu (j + 1) hj1_lt)
    rw [U_x.hu_eq (j + 1) hj1_lt.le, U_x.hu_eq (j + 2) hj1_lt, map_add, map_smul,
      h0, smul_eq_mul] at hstep
    have hpos : 0 < U_x.S (j + 2) - U_x.S (j + 1) := sub_pos.2 (U_x.hSlt (j + 1) hj1_lt)
    nlinarith only [hstep, h1, hpos]
  set d_e := U_x.d (j + 1)
  have hd_e_norm : ‖d_e‖ = 1 := U_x.hdnorm (j + 1) (Nat.succ_pos _) hj1_lt
  have hd_e_qA : qA.1 d_e = 0 := by
    simpa [qA, d_e] using U_x.hdq1 (j + 1) (Nat.succ_pos _) hj1_lt
  have hd_e_qB : qB.1 d_e = 0 := by
    simpa [qB, d_e] using U_x.hdq2 (j + 1) (Nat.succ_pos _) hj1_lt
  have hfold_x : ⟪U_x.e j, d_e⟫ = ⟪U_x.e (j + 1), d_e⟫ := by
    have hd1 : d_e = U_x.α (j + 1) • U_x.e (j + 1) + U_x.β (j + 1) • U_x.ν (j + 1) :=
      U_x.hd1 (j + 1) (Nat.succ_pos _) hj1_lt
    have hd2 : d_e = U_x.α (j + 1) • U_x.e j + U_x.β (j + 1) • U_x.ν j :=
      U_x.hd2 j (by omega)
    have h1 : ⟪U_x.e j, d_e⟫ = U_x.α (j + 1) := by
      rw [hd2, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, U_x.he j hj_lt, U_x.ho j hj_lt]
      ring
    have h2 : ⟪U_x.e (j + 1), d_e⟫ = U_x.α (j + 1) := by
      rw [hd1, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, U_x.he (j + 1) hj1_lt, U_x.ho (j + 1) hj1_lt]
      ring
    exact h1.trans h2.symm
  have hleft : ∀ᶠ h in 𝓝[≤] (0 : ℝ), qA.1 (σx (projIcc 0 1 zero_le_one (t + h))) = qA.2 ∧
      (σx (projIcc 0 1 zero_le_one (t + h)) : Space) = (p₀ : Space) + (h * L) • U_x.e j := by
    have hnb : Ioc ((U_x.t j : ℝ) - t) 0 ∈ 𝓝[≤] (0 : ℝ) := by
      have hlt' : (U_x.t j : ℝ) < t := by
        have := U_x.hlt j hj_lt
        rw [← hteq] at this
        exact this
      exact mem_nhdsWithin.2 ⟨Ioo ((U_x.t j : ℝ) - t) 1, isOpen_Ioo,
        ⟨sub_neg.2 hlt', zero_lt_one⟩, fun h ⟨h1, h2⟩ => ⟨h1.1, h2⟩⟩
    filter_upwards [hnb] with h hh
    have hrI : t + h ∈ Icc (0 : ℝ) 1 :=
      ⟨(U_x.t j).2.1.trans (by linarith [hh.1]), (by linarith [hh.2, ht.2])⟩
    let r₀ : unitInterval := ⟨t + h, hrI⟩
    have hr_p : r₀ ∈ Icc (U_x.t j) (U_x.t (j + 1)) :=
      ⟨by change (U_x.t j : ℝ) ≤ t + h; linarith [hh.1],
        by rw [← hteq]; change t + h ≤ t; linarith [hh.2]⟩
    have ht_p : t₀ ∈ Icc (U_x.t j) (U_x.t (j + 1)) :=
      ⟨(U_x.hlt j hj_lt).le.trans_eq hteq.symm, hteq.le⟩
    rw [Set.projIcc_of_mem zero_le_one hrI]
    refine ⟨(U_x.hpiece j hj_lt r₀ hr_p).1, ?_⟩
    simpa [r₀, t₀, p₀, L] using OMA.unfolding_piece_pos U_x hj_lt hr_p ht_p
  have hright : ∀ᶠ h in 𝓝[≥] (0 : ℝ), qB.1 (σx (projIcc 0 1 zero_le_one (t + h))) = qB.2 ∧
      (σx (projIcc 0 1 zero_le_one (t + h)) : Space) = (p₀ : Space) + (h * L) • U_x.e (j + 1) := by
    have hnb : Ico 0 ((U_x.t (j + 2) : ℝ) - t) ∈ 𝓝[≥] (0 : ℝ) := by
      have hlt' : t < (U_x.t (j + 2) : ℝ) := by
        have := U_x.hlt (j + 1) hj1_lt
        rw [← hteq] at this
        exact this
      exact mem_nhdsWithin.2 ⟨Ioo (-1) ((U_x.t (j + 2) : ℝ) - t), isOpen_Ioo,
        ⟨by norm_num, sub_pos.2 hlt'⟩, fun h ⟨h1, h2⟩ => ⟨h2, h1.2⟩⟩
    filter_upwards [hnb] with h hh
    have hrI : t + h ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hh.1, ht.1], (by linarith [hh.2] : t + h ≤ U_x.t (j + 2)).trans (U_x.t (j + 2)).2.2⟩
    let r₀ : unitInterval := ⟨t + h, hrI⟩
    have hr_p : r₀ ∈ Icc (U_x.t (j + 1)) (U_x.t (j + 2)) :=
      ⟨by rw [← hteq]; change t ≤ t + h; linarith [hh.1],
        by change t + h ≤ U_x.t (j + 2); linarith [hh.2]⟩
    have ht_p : t₀ ∈ Icc (U_x.t (j + 1)) (U_x.t (j + 2)) :=
      ⟨hteq.ge, hteq.le.trans (U_x.hlt (j + 1) hj1_lt).le⟩
    rw [Set.projIcc_of_mem zero_le_one hrI]
    refine ⟨(U_x.hpiece (j + 1) hj1_lt r₀ hr_p).1, ?_⟩
    simpa [r₀, t₀, p₀, L] using OMA.unfolding_piece_pos U_x hj1_lt hr_p ht_p
  have hqτ_p0 : (Uτ.q Uτ.m).1 (p₀ : Space) = (Uτ.q Uτ.m).2 := by
    have := (Uτ.hpiece Uτ.m (Nat.lt_succ_self _) 1
      ⟨by rw [← Uτ.ht1]; exact (Uτ.hlt Uτ.m (Nat.lt_succ_self _)).le,
        by rw [Uτ.ht1]⟩).1
    rwa [hτ.2.1] at this
  have hDt : D t = surfaceDist (frontier P) y p₀ := by
    simp [D, p₀, t₀, Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)]
  rcases (hact_p0 (Uτ.q Uτ.m) (Uτ.hqs Uτ.m (Nat.lt_succ_self _))).1 hqτ_p0 with hq_eq | hq_eq
  · obtain ⟨k, hk⟩ := OMA.hinge_at_edge hP hfin hτ Uτ (U_x.hqs (j + 1) hj1_lt)
      (U_x.hq0 (j + 1) hj1_lt) (hq_eq.symm ▸ hqAB_ne)
      (fun q' hq' => by rw [hq_eq]; exact hact_p0 q' hq')
      (U_x.he j hj_lt) (U_x.he (j + 1) hj1_lt) hd_e_norm
      (hq_eq.symm ▸ U_x.heq j hj_lt) hqB_eA (U_x.heq (j + 1) hj1_lt)
      (hq_eq.symm ▸ hqA_eB) (hq_eq.symm ▸ hd_e_qA) hd_e_qB hfold_x
      (hq_eq.symm ▸ hleft) hright
    refine OMA.barrier_of_hinge (D := D) (k := k) (L := L) (t := t) ?_
    have hsub : Filter.Tendsto (fun r : ℝ => r - t) (𝓝 t) (𝓝 0) :=
      (continuous_id.sub continuous_const).tendsto' t 0 (sub_self t)
    filter_upwards [hsub.eventually hk] with r hr
    rw [hDt]
    simpa [D, add_sub_cancel] using hr
  · have hleft' : ∀ᶠ h in 𝓝[≤] (0 : ℝ),
        (Uτ.q Uτ.m).1 (σx (projIcc 0 1 zero_le_one (t - h))) = (Uτ.q Uτ.m).2 ∧
        (σx (projIcc 0 1 zero_le_one (t - h)) : Space) =
          (p₀ : Space) + (h * L) • (-U_x.e (j + 1)) := by
      have hneg : Filter.Tendsto (fun h : ℝ => -h) (𝓝[≤] 0) (𝓝[≥] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with h (hh : h ≤ 0)
        change 0 ≤ -h
        linarith
      filter_upwards [hneg.eventually hright] with h ⟨h1, h2⟩
      rw [hq_eq]
      refine ⟨by simpa [sub_eq_add_neg] using h1, ?_⟩
      simpa [sub_eq_add_neg, neg_mul, smul_neg, neg_smul] using h2
    have hright' : ∀ᶠ h in 𝓝[≥] (0 : ℝ),
        qA.1 (σx (projIcc 0 1 zero_le_one (t - h))) = qA.2 ∧
        (σx (projIcc 0 1 zero_le_one (t - h)) : Space) =
          (p₀ : Space) + (h * L) • (-U_x.e j) := by
      have hneg : Filter.Tendsto (fun h : ℝ => -h) (𝓝[≥] 0) (𝓝[≤] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with h (hh : 0 ≤ h)
        change -h ≤ 0
        linarith
      filter_upwards [hneg.eventually hleft] with h ⟨h1, h2⟩
      refine ⟨by simpa [sub_eq_add_neg] using h1, ?_⟩
      simpa [sub_eq_add_neg, neg_mul, smul_neg, neg_smul] using h2
    obtain ⟨k, hk⟩ := OMA.hinge_at_edge hP hfin hτ Uτ (U_x.hqs j hj_lt)
      (U_x.hq0 j hj_lt) (hq_eq.symm ▸ hqAB_ne.symm)
      (fun q' hq' => by rw [hq_eq]; simpa [or_comm] using hact_p0 q' hq')
      (by rw [norm_neg]; exact U_x.he (j + 1) hj1_lt)
      (by rw [norm_neg]; exact U_x.he j hj_lt) hd_e_norm
      (by rw [hq_eq, map_neg, U_x.heq (j + 1) hj1_lt, neg_zero])
      (by rw [map_neg]; linarith)
      (by rw [map_neg, U_x.heq j hj_lt, neg_zero])
      (by rw [hq_eq, map_neg]; linarith)
      (hq_eq.symm ▸ hd_e_qB) hd_e_qA
      (by rw [inner_neg_left, inner_neg_left, hfold_x])
      hleft' hright'
    refine OMA.barrier_of_hinge (D := D) (k := -k) (L := L) (t := t) ?_
    have hsub : Filter.Tendsto (fun r : ℝ => t - r) (𝓝 t) (𝓝 0) :=
      (continuous_const.sub continuous_id).tendsto' t 0 (sub_self t)
    filter_upwards [hsub.eventually hk] with r hr
    rw [hDt]
    have hr' : surfaceDist (frontier P) y (σx (projIcc 0 1 zero_le_one r)) ^ 2 ≤
        surfaceDist (frontier P) y p₀ ^ 2 + k * (t - r) + L ^ 2 * (t - r) ^ 2 := by
      simpa [sub_sub_cancel] using hr
    change D r ^ 2 ≤ _
    dsimp only [D]
    rw [show (t - r) ^ 2 = (r - t) ^ 2 by ring] at hr'
    linarith only [hr']
theorem OMA.stripAt_zero_main {P : Set Space}
    {s : Finset ((StrongDual ℝ Space) × ℝ)} (hs0 : ∀ q ∈ s, 0 < q.2)
    (hP : P = {x | ∀ q ∈ s, q.1 x ≤ q.2})
    (hli : ∀ x : Space,
      LinearIndepOn ℝ Prod.fst {q : (StrongDual ℝ Space) × ℝ | q ∈ s ∧ q.1 x = q.2})
    (hfin : ∀ x y : frontier P, surfaceEDist (frontier P) x y ≠ ⊤)
    {z x y : frontier P} (hx : x ≠ z) (hy : y ≠ z)
    {q_z : (StrongDual ℝ Space) × ℝ}
    (hqz_u : ∀ q ∈ s, q.1 (z : Space) = q.2 → q = q_z) (hqz_ne : q_z.1 ≠ 0)
    {b₀ b₁ : Space} (hb0_norm : ‖b₀‖ = 1) (hb1_norm : ‖b₁‖ = 1) (hb01 : ⟪b₀, b₁⟫ = 0)
    (hb0_q : q_z.1 b₀ = 0) (hb1_q : q_z.1 b₁ = 0)
    {σx σy : unitInterval → frontier P}
    (hσx : IsSegment (surfaceDist (frontier P)) z x σx)
    (hσy : IsSegment (surfaceDist (frontier P)) z y σy)
    (U_x : OMA.Unfolding s P z x σx) (U_y : OMA.Unfolding s P z y σy) :
    let proj : Space → Plane := fun u => !₂[⟪u, b₀⟫, ⟪u, b₁⟫]
    let vx : Plane := surfaceDist (frontier P) z x • proj (U_x.e 0)
    let vy : Plane := surfaceDist (frontier P) z y • proj (U_y.e 0)
    let D : ℝ → ℝ := fun r => surfaceDist (frontier P) y (σx (projIcc 0 1 zero_le_one r))
    let L : ℝ := surfaceDist (frontier P) z x
    let F : ℝ → ℝ := fun r => D r ^ 2 - L ^ 2 * r ^ 2
    ∀ᶠ r in 𝓝[>] (0 : ℝ), F r ≤ F 0 + (-2 * ⟪vx, vy⟫) * r := by
  intro proj vx vy D L F
  have hLpos : 0 < L := OMA.surfaceDist_pos_g4 hfin (Ne.symm hx)
  have hLypos : 0 < surfaceDist (frontier P) z y := OMA.surfaceDist_pos_g4 hfin (Ne.symm hy)
  have hqx0 : U_x.q 0 = q_z := (OMA.no_second_face_of_faceStart hσx hqz_u U_x).1
  have hqy0 : U_y.q 0 = q_z := (OMA.no_second_face_of_faceStart hσy hqz_u U_y).1
  let τ : unitInterval → frontier P := fun r => σy (unitInterval.symm r)
  have hτ : IsSegment (surfaceDist (frontier P)) y z τ := OMA.isSegment_symm hσy
  obtain ⟨Uτ⟩ := OMA.unfold_segment hs0 hP hli hfin hy hτ
  have hmτ_lt : Uτ.m < Uτ.m + 1 := Nat.lt_succ_self _
  have hqτ_z : Uτ.q Uτ.m = q_z := by
    apply hqz_u (Uτ.q Uτ.m) (Uτ.hqs Uτ.m hmτ_lt)
    have := (Uτ.hpiece Uτ.m hmτ_lt 1
      ⟨by rw [← Uτ.ht1]; exact (Uτ.hlt Uτ.m hmτ_lt).le, by rw [Uτ.ht1]⟩).1
    rwa [hτ.2.1] at this
  have he_end : Uτ.e Uτ.m = -(U_y.e 0) := by
    have htτ_lt : (Uτ.t Uτ.m : ℝ) < 1 := by
      have := Uτ.hlt Uτ.m hmτ_lt; rwa [Uτ.ht1] at this
    have hty_pos : (0 : ℝ) < U_y.t 1 := by
      have := U_y.hlt 0 (Nat.succ_pos _); rwa [U_y.ht0] at this
    set s_mid : ℝ := max (Uτ.t Uτ.m : ℝ) (1 - (U_y.t 1 : ℝ))
    have hs_lt1 : s_mid < 1 := max_lt htτ_lt (by linarith)
    set r_mid : ℝ := (s_mid + 1) / 2
    have hr_gt_s : s_mid < r_mid := by dsimp only [r_mid]; linarith
    have hr_lt1 : r_mid < 1 := by dsimp only [r_mid]; linarith
    have hr_ge_tτ : (Uτ.t Uτ.m : ℝ) ≤ r_mid := (le_max_left _ _).trans hr_gt_s.le
    have hr_ge_ty : 1 - (U_y.t 1 : ℝ) ≤ r_mid := (le_max_right _ _).trans hr_gt_s.le
    have hrI : r_mid ∈ Icc (0 : ℝ) 1 := ⟨(Uτ.t Uτ.m).2.1.trans hr_ge_tτ, hr_lt1.le⟩
    let r₀ : unitInterval := ⟨r_mid, hrI⟩
    have hr_p1 : r₀ ∈ Icc (Uτ.t Uτ.m) (Uτ.t (Uτ.m + 1)) :=
      ⟨hr_ge_tτ, by rw [Uτ.ht1]; exact hr_lt1.le⟩
    have hr_p2 : unitInterval.symm r₀ ∈ Icc (U_y.t 0) (U_y.t 1) :=
      ⟨by rw [U_y.ht0]; exact (unitInterval.symm r₀).2.1,
        by change 1 - r_mid ≤ U_y.t 1; linarith⟩
    have hpos1 : (τ r₀ : Space) = (z : Space) + ((r_mid - 1) * surfaceDist (frontier P) y z) • Uτ.e Uτ.m := by
      have h := OMA.unfolding_piece_pos Uτ hmτ_lt hr_p1 (t₀ := 1)
        ⟨by rw [← Uτ.ht1]; exact (Uτ.hlt Uτ.m hmτ_lt).le, by rw [Uτ.ht1]⟩
      rwa [hτ.2.1] at h
    have hpos2 : (τ r₀ : Space) = (z : Space) + ((1 - r_mid) * surfaceDist (frontier P) z y) • U_y.e 0 := by
      change (σy (unitInterval.symm r₀) : Space) = _
      have h := OMA.unfolding_piece_pos U_y (Nat.succ_pos _) hr_p2 (t₀ := 0)
        ⟨by rw [U_y.ht0], by rw [← U_y.ht0]; exact (U_y.hlt 0 (Nat.succ_pos _)).le⟩
      rw [hσy.1] at h
      simpa [unitInterval.coe_symm_eq, r₀] using h
    have hcomb := hpos1.symm.trans hpos2
    have hsmul : ((1 - r_mid) * surfaceDist (frontier P) z y) • Uτ.e Uτ.m =
        ((1 - r_mid) * surfaceDist (frontier P) z y) • (-U_y.e 0) := by
      have h1 := add_left_cancel hcomb
      rw [OMA.surfaceDist_comm_g4 y z] at h1
      rw [show (r_mid - 1) * surfaceDist (frontier P) z y =
        -((1 - r_mid) * surfaceDist (frontier P) z y) by ring, neg_smul] at h1
      rw [smul_neg]
      exact neg_eq_iff_eq_neg.1 h1
    exact smul_right_injective Space (mul_pos (sub_pos.2 hr_lt1) hLypos).ne' hsmul
  have hsame := OMA.strip_same_face hP hfin hτ Uτ
  have htend : Filter.Tendsto
      (fun r : ℝ => (r * L * ⟪U_x.e 0, Uτ.e Uτ.m⟫, r * L * ⟪U_x.e 0, Uτ.ν Uτ.m⟫))
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      ((((continuous_id.mul continuous_const).mul continuous_const).prodMk
        ((continuous_id.mul continuous_const).mul continuous_const) :
        Continuous fun r : ℝ =>
        (r * L * ⟪U_x.e 0, Uτ.e Uτ.m⟫, r * L * ⟪U_x.e 0, Uτ.ν Uτ.m⟫)).tendsto' 0 0 (by simp))
  have htx_pos : (0 : ℝ) < U_x.t 1 := by
    have := U_x.hlt 0 (Nat.succ_pos _); rwa [U_x.ht0] at this
  have hnb : Ioo (0 : ℝ) (U_x.t 1 : ℝ) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT htx_pos
  have hex0_q : q_z.1 (U_x.e 0) = 0 := hqx0 ▸ U_x.heq 0 (Nat.succ_pos _)
  have hey0_q : q_z.1 (U_y.e 0) = 0 := hqy0 ▸ U_y.heq 0 (Nat.succ_pos _)
  have hinner_v : ⟪vx, vy⟫ = L * surfaceDist (frontier P) y z * ⟪U_x.e 0, U_y.e 0⟫ := by
    simp only [vx, vy, proj, real_inner_smul_left, real_inner_smul_right,
      OMA.surfaceDist_comm_g4 z y, L]
    change _ * (_ * ⟪(!₂[⟪U_x.e 0, b₀⟫, ⟪U_x.e 0, b₁⟫] : Plane),
      (!₂[⟪U_y.e 0, b₀⟫, ⟪U_y.e 0, b₁⟫] : Plane)⟫) = _
    rw [OMA.plane_inner_eq hqz_ne hb0_norm hb1_norm hb01 hb0_q hb1_q hex0_q hey0_q]
    ring
  filter_upwards [htend.eventually hsame, hnb] with r hst hr
  have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le.trans (U_x.t 1).2.2⟩
  let r₀ : unitInterval := ⟨r, hrI⟩
  have hr_p : r₀ ∈ Icc (U_x.t 0) (U_x.t 1) :=
    ⟨by rw [U_x.ht0]; exact hr.1.le, hr.2.le⟩
  have hσr_q : (Uτ.q Uτ.m).1 (σx r₀ : Space) = (Uτ.q Uτ.m).2 := by
    rw [hqτ_z, ← hqx0]
    exact (U_x.hpiece 0 (Nat.succ_pos _) r₀ hr_p).1
  have hσr_pos : (σx r₀ : Space) = (z : Space) + (r * L) • U_x.e 0 := by
    have h := OMA.unfolding_piece_pos U_x (Nat.succ_pos _) hr_p (t₀ := 0)
      ⟨by rw [U_x.ht0], by rw [← U_x.ht0]; exact (U_x.hlt 0 (Nat.succ_pos _)).le⟩
    rw [hσx.1] at h
    simpa [r₀, L] using h
  have hex0_exp := OMA.ker_eq_smul_add_smul (hqτ_z.symm ▸ hqz_ne)
    (Uτ.he Uτ.m hmτ_lt) (Uτ.hν Uτ.m hmτ_lt) (Uτ.ho Uτ.m hmτ_lt)
    (Uτ.heq Uτ.m hmτ_lt) (Uτ.hνq Uτ.m hmτ_lt) (hqτ_z.symm ▸ hex0_q)
  have hsq := OMA.norm_sq_ker_eq_add (hqτ_z.symm ▸ hqz_ne)
    (Uτ.he Uτ.m hmτ_lt) (Uτ.hν Uτ.m hmτ_lt) (Uτ.ho Uτ.m hmτ_lt)
    (Uτ.heq Uτ.m hmτ_lt) (Uτ.hνq Uτ.m hmτ_lt) (hqτ_z.symm ▸ hex0_q)
  rw [U_x.he 0 (Nat.succ_pos _), one_pow] at hsq
  have hp_eq : (σx r₀ : Space) = (z : Space) +
      (r * L * ⟪U_x.e 0, Uτ.e Uτ.m⟫) • Uτ.e Uτ.m +
      (r * L * ⟪U_x.e 0, Uτ.ν Uτ.m⟫) • Uτ.ν Uτ.m := by
    rw [hσr_pos]
    conv_lhs => rw [hex0_exp]
    module
  have hbd := hst (σx r₀) hp_eq hσr_q
  have hDr : D r = surfaceDist (frontier P) y (σx r₀) := by
    simp [D, r₀, Set.projIcc_of_mem zero_le_one hrI]
  have hD0 : D 0 = surfaceDist (frontier P) y z := by
    simp only [D, Set.projIcc_left]
    change surfaceDist (frontier P) y (σx 0) = _
    rw [hσx.1]
  have hquad : (r * L * ⟪U_x.e 0, Uτ.e Uτ.m⟫) ^ 2 +
      (r * L * ⟪U_x.e 0, Uτ.ν Uτ.m⟫) ^ 2 = L ^ 2 * r ^ 2 := by
    calc (r * L * ⟪U_x.e 0, Uτ.e Uτ.m⟫) ^ 2 + (r * L * ⟪U_x.e 0, Uτ.ν Uτ.m⟫) ^ 2
        = (L ^ 2 * r ^ 2) * (⟪U_x.e 0, Uτ.e Uτ.m⟫ ^ 2 + ⟪U_x.e 0, Uτ.ν Uτ.m⟫ ^ 2) := by ring
      _ = L ^ 2 * r ^ 2 := by rw [← hsq, mul_one]
  rw [hquad, he_end, inner_neg_right] at hbd
  simp only [F, hDr, hD0, hinner_v]
  linarith only [hbd]
theorem OMA.stripAt_of_facePoint {P : Set Space}
    (hPc : IsCompact P) (hP0 : (0 : Space) ∈ interior P)
    {s : Finset ((StrongDual ℝ Space) × ℝ)} (hs0 : ∀ q ∈ s, 0 < q.2)
    (hP : P = {x | ∀ q ∈ s, q.1 x ≤ q.2})
    (hli : ∀ x : Space,
      LinearIndepOn ℝ Prod.fst {q : (StrongDual ℝ Space) × ℝ | q ∈ s ∧ q.1 x = q.2})
    {z : frontier P} (hz : ∃! q, q ∈ s ∧ q.1 (z : Space) = q.2) :
    OMA.StripAt (surfaceDist (frontier P)) z := by
  classical
  have hcP := OMA.convex_polytope_g4 hP
  have hfin : ∀ x y : frontier P, surfaceEDist (frontier P) x y ≠ ⊤ :=
    OMA.surfaceEDist_ne_top hPc hcP ⟨0, hP0⟩
  have hfr_comp : IsCompact (frontier P) :=
    hPc.of_isClosed_subset isClosed_frontier hPc.isClosed.frontier_subset
  obtain ⟨q_z, ⟨hqz_s, hqz_eq⟩, hqz_uniq⟩ := hz
  have hqz_u : ∀ q ∈ s, q.1 (z : Space) = q.2 → q = q_z := fun q h1 h2 => hqz_uniq q ⟨h1, h2⟩
  have hqz_ne : q_z.1 ≠ 0 := fun h0 => by
    have := hs0 q_z hqz_s
    rw [← hqz_eq, h0] at this
    exact lt_irrefl _ this
  obtain ⟨b₀, hb0_norm, hb0_q, -⟩ := OMA.exists_edge_direction q_z.1 q_z.1
  obtain ⟨b₁, hb1_norm, hb1_q, hb01⟩ := OMA.exists_edge_direction q_z.1 (innerSL ℝ b₀)
  rw [innerSL_apply_apply] at hb01
  let proj : Space → Plane := fun u => !₂[⟪u, b₀⟫, ⟪u, b₁⟫]
  have hseg_ex : ∀ x : frontier P, ∃ σ : unitInterval → frontier P,
      IsSegment (surfaceDist (frontier P)) z x σ := fun x =>
    OMA.exists_isSegment hfr_comp hfin z x
  let σ : frontier P → unitInterval → frontier P := fun x => Classical.choose (hseg_ex x)
  have hσ : ∀ x, IsSegment (surfaceDist (frontier P)) z x (σ x) := fun x =>
    Classical.choose_spec (hseg_ex x)
  let Ux : ∀ x : frontier P, x ≠ z → OMA.Unfolding s P z x (σ x) := fun x hx =>
    Classical.choice (OMA.unfold_segment hs0 hP hli hfin hx.symm (hσ x))
  let v : frontier P → Plane := fun x =>
    if hx : x = z then 0 else surfaceDist (frontier P) z x • proj ((Ux x hx).e 0)
  have hv_norm : ∀ x, ‖v x‖ = surfaceDist (frontier P) z x := by
    intro x
    by_cases hx : x = z
    · subst hx; simp [v, OMA.surfaceDist_self_g4]
    · simp only [v, hx, dite_false]
      have hq0 := (OMA.no_second_face_of_faceStart (hσ x) hqz_u (Ux x hx)).1
      have he0_q : q_z.1 ((Ux x hx).e 0) = 0 := hq0 ▸ (Ux x hx).heq 0 (Nat.succ_pos _)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (OMA.surfaceDist_nonneg_g4 z x),
        OMA.plane_norm_eq hqz_ne hb0_norm hb1_norm hb01 hb0_q hb1_q he0_q,
        (Ux x hx).he 0 (Nat.succ_pos _), mul_one]
  refine ⟨v, hv_norm, fun x y => ?_⟩
  let D : ℝ → ℝ := fun r => surfaceDist (frontier P) y (σ x (projIcc 0 1 zero_le_one r))
  let L : ℝ := surfaceDist (frontier P) z x
  let F : ℝ → ℝ := fun r => D r ^ 2 - L ^ 2 * r ^ 2
  have hFcont : ContinuousOn F (Icc 0 1) := by
    have hDc : Continuous D := OMA.continuous_dist_segment hfin (hσ x)
    exact ((hDc.pow 2).sub (continuous_const.mul (continuous_id.pow 2))).continuousOn
  have hFval : ∀ t : unitInterval, F t = surfaceDist (frontier P) y (σ x t) ^ 2 - L ^ 2 * (t : ℝ) ^ 2 := by
    intro t
    simp only [F, D, Set.projIcc_val]
  refine ⟨σ x, hσ x, F, hFcont, hFval, ?_, ?_⟩
  · intro t ht
    by_cases hx : x = z
    · have hL0 : L = 0 := by simp [L, hx, OMA.surfaceDist_self_g4]
      have hσz : ∀ r, σ x r = z := by
        intro r
        have h1 := (hσ x).2.2 0 r
        rw [(hσ x).1] at h1
        have hL' : surfaceDist (frontier P) z x = 0 := by rw [hx, OMA.surfaceDist_self_g4]
        rw [hL', mul_zero] at h1
        have h2 := OMA.dist_le_surfaceDist hfin z (σ x r)
        rw [h1] at h2
        exact Subtype.ext (dist_le_zero.1 h2).symm
      refine ⟨0, Filter.Eventually.of_forall fun r => ?_⟩
      simp [F, D, hL0, hσz]
    · by_cases hy : y = z
      · refine ⟨0, ?_⟩
        filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
        have hrI : r ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hr
        have htI : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
        have hDr : D r = r * L := by
          simp only [D, hy, Set.projIcc_of_mem zero_le_one hrI]
          have h1 := (hσ x).2.2 0 ⟨r, hrI⟩
          rw [(hσ x).1] at h1
          rw [h1]
          simp only [Set.Icc.coe_zero, zero_sub, abs_neg, abs_of_nonneg hrI.1, L]
        have hDt : D t = t * L := by
          simp only [D, hy, Set.projIcc_of_mem zero_le_one htI]
          have h1 := (hσ x).2.2 0 ⟨t, htI⟩
          rw [(hσ x).1] at h1
          rw [h1]
          simp only [Set.Icc.coe_zero, zero_sub, abs_neg, abs_of_nonneg htI.1, L]
        simp only [F, hDr, hDt]
        ring_nf
        exact le_rfl
      · let t₀ : unitInterval := ⟨t, Ioo_subset_Icc_self ht⟩
        let p₀ : frontier P := σ x t₀
        by_cases hyp : y = p₀
        · refine OMA.barrier_of_hinge (D := D) (k := 0) (L := L) (t := t) ?_
          filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
          have hrI : r ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hr
          have hDt : D t = 0 := by
            simp only [D, hyp, p₀, t₀, Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht),
              OMA.surfaceDist_self_g4]
          have hDr : D r = |t - r| * L := by
            simp only [D, hyp, p₀, Set.projIcc_of_mem zero_le_one hrI]
            exact (hσ x).2.2 t₀ ⟨r, hrI⟩
          rw [hDr, hDt, mul_pow, sq_abs]
          exact le_of_eq (by ring)
        · obtain ⟨τ, hτ⟩ := OMA.exists_isSegment hfr_comp hfin y p₀
          obtain ⟨Uτ⟩ := OMA.unfold_segment hs0 hP hli hfin hyp hτ
          let U_x := Ux x hx
          have ht0_pos : (0 : unitInterval) < t₀ := ht.1
          have ht0_lt1 : t₀ < 1 := ht.2
          rcases OMA.exists_piece_of_mem_Ioo U_x.ht0 U_x.ht1 ht0_pos ht0_lt1 with
            ⟨j, hj, htj1, htj2⟩ | ⟨j, hj, hteq⟩
          · exact OMA.stripAt_interior_face hP hfin (hσ x) hqz_u U_x ht hτ Uτ hj htj1 htj2
          · exact OMA.stripAt_interior_edge hP hfin (hσ x) hqz_u U_x ht hτ Uτ hj hteq
  · by_cases hx : x = z
    · have hL0 : L = 0 := by simp [L, hx, OMA.surfaceDist_self_g4]
      have hvx : v x = 0 := by simp [v, hx]
      have hσz : ∀ r, σ x r = z := by
        intro r
        have h1 := (hσ x).2.2 0 r
        rw [(hσ x).1] at h1
        have hL' : surfaceDist (frontier P) z x = 0 := by rw [hx, OMA.surfaceDist_self_g4]
        rw [hL', mul_zero] at h1
        have h2 := OMA.dist_le_surfaceDist hfin z (σ x r)
        rw [h1] at h2
        exact Subtype.ext (dist_le_zero.1 h2).symm
      refine Filter.Eventually.of_forall fun r => ?_
      simp [F, D, hL0, hvx, hσz]
    · by_cases hy : y = z
      · have hvy : v y = 0 := by simp [v, hy]
        have hnb : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
        filter_upwards [hnb] with r hr
        have hrI : r ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hr
        have hDr : D r = r * L := by
          simp only [D, hy, Set.projIcc_of_mem zero_le_one hrI]
          have h1 := (hσ x).2.2 0 ⟨r, hrI⟩
          rw [(hσ x).1] at h1
          rw [h1]
          simp only [Set.Icc.coe_zero, zero_sub, abs_neg, abs_of_nonneg hrI.1, L]
        have hD0 : D 0 = 0 := by
          simp only [D, hy, Set.projIcc_left]
          change surfaceDist (frontier P) z (σ x 0) = 0
          rw [(hσ x).1, OMA.surfaceDist_self_g4]
        simp only [F, hDr, hD0, hvy, inner_zero_right]
        ring_nf
        exact le_rfl
      · simpa only [v, hx, hy, dite_false] using
          OMA.stripAt_zero_main hs0 hP hli hfin hx hy hqz_u hqz_ne
            hb0_norm hb1_norm hb01 hb0_q hb1_q (hσ x) (hσ y) (Ux x hx) (Ux y hy)
theorem OMA.dense_stripAt_simple :
    ∀ P, OMA.IsSimplePolytope P →
      Dense {z : frontier P | OMA.StripAt (surfaceDist (frontier P)) z} := by
  intro P ⟨hPc, hP0, s, hs0, hP, hli⟩
  subst hP
  exact (OMA.dense_facePoints s hs0 hli).mono fun z hz =>
    OMA.stripAt_of_facePoint hPc hP0 hs0 rfl hli hz
theorem OMA.intrinsicCBBZero_frontier
    {K : Set Space} (hK : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty) :
    IntrinsicCBBZero (frontier K) :=
  OMA.intrinsicCBBZero_frontier_of_strips OMA.dense_stripAt_simple hK hc hi
theorem OMA.disproof_of_pair.{u}
    (hpair : ∃ (M : Type u) (_ : MetricSpace M) (_ : ChartedSpace Space M)
      (_ : IsManifold (𝓘(ℝ, Space)) ∞ M)
      (_ : RiemannianBundle (fun p : M => TangentSpace (𝓘(ℝ, Space)) p))
      (_ : IsContMDiffRiemannianBundle (𝓘(ℝ, Space)) ∞ Space
        (fun p : M => TangentSpace (𝓘(ℝ, Space)) p))
      (_ : IsRiemannianManifold (𝓘(ℝ, Space)) M) (K : Set M) (K' : Set Space) (p a b : Space)
      (e : ↥(frontier K) ≃ ↥(frontier K')),
      LocallyCATZero M ∧ IsCompact K ∧ (interior K).Nonempty ∧ GeodesicallyConvex dist K ∧
        IsCOneSurface (frontier K) ∧ IsCompact K' ∧ (interior K').Nonempty ∧ Convex ℝ K' ∧
        p ∈ frontier K' ∧ LinearIndependent ℝ ![a, b] ∧
        (∀ x ∈ K', inner ℝ a x ≤ inner ℝ a p) ∧ (∀ x ∈ K', inner ℝ b x ≤ inner ℝ b p) ∧
        ∀ x y, surfaceEDist (frontier K') (e x) (e y) = surfaceEDist (frontier K) x y) :
    ¬ (type_of% @OMA.S_mo_495278.main.{u}) :=
  OMA.disproof_of_strips_and_pair.{u} OMA.dense_stripAt_simple hpair
end

noncomputable section
open Set Manifold Bundle Filter MeasureTheory
open scoped ContDiff ENNReal Manifold Topology RealInnerProductSpace
namespace OMA
open OMA.S_mo_495278
class IsSmoothMetric (g : Space → Space →L[ℝ] Space →L[ℝ] ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  symm : ∀ x u v, g x u v = g x v u
  pos : ∀ x u, u ≠ 0 → 0 < g x u u
namespace RiemCalc
variable {g : Space → Space →L[ℝ] Space →L[ℝ] ℝ}
def eVec (i : Fin 3) : Space := EuclideanSpace.single i 1
lemma eq_sum_smul_eVec (u : Space) : u = ∑ i : Fin 3, u i • eVec i := by
  ext j
  simp [eVec, Pi.single_apply]
lemma eVec_apply (i j : Fin 3) : eVec i j = if j = i then 1 else 0 := by
  simp [eVec]
lemma proj_eVec (i j : Fin 3) : (EuclideanSpace.proj i : Space →L[ℝ] ℝ) (eVec j) =
    if i = j then 1 else 0 := by
  simp [eVec]
lemma g_eq_sum (x u v : Space) :
    g x u v = ∑ i : Fin 3, ∑ j : Fin 3, (u i * v j) * g x (eVec i) (eVec j) := by
  conv_lhs => rw [eq_sum_smul_eVec u, eq_sum_smul_eVec v]
  simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
lemma g_nonneg [hg : IsSmoothMetric g] (x u : Space) : 0 ≤ g x u u := by
  by_cases hu : u = 0
  · simp [hu]
  · exact (hg.pos x u hu).le
lemma cauchy_schwarz_g [hg : IsSmoothMetric g] (x u v : Space) :
    (g x u v) ^ 2 ≤ g x u u * g x v v := by
  by_cases hv : v = 0
  · simp [hv]
  · have hpos : 0 < g x v v := hg.pos x v hv
    let t : ℝ := -g x u v / g x v v
    have hnn : 0 ≤ g x (u + t • v) (u + t • v) := g_nonneg x (u + t • v)
    have hexp : g x (u + t • v) (u + t • v) =
        g x u u + 2 * t * g x u v + t ^ 2 * g x v v := by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hg.symm x v u]
      ring
    rw [hexp] at hnn
    have hval : g x u u + 2 * t * g x u v + t ^ 2 * g x v v =
        (g x u u * g x v v - (g x u v) ^ 2) / g x v v := by
      dsimp only [t]
      field_simp [hpos.ne']
      ring
    rw [hval, div_nonneg_iff] at hnn
    rcases hnn with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith
lemma abs_g_le_sqrt_mul_sqrt [hg : IsSmoothMetric g] (x u v : Space) :
    |g x u v| ≤ √(g x u u) * √(g x v v) := by
  rw [← Real.sqrt_mul (g_nonneg x u), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (cauchy_schwarz_g x u v)
lemma g_le_sqrt_mul_sqrt [hg : IsSmoothMetric g] (x u v : Space) :
    g x u v ≤ √(g x u u) * √(g x v v) :=
  (le_abs_self _).trans (abs_g_le_sqrt_mul_sqrt x u v)
lemma exists_pos_lower_bound [hg : IsSmoothMetric g] (x : Space) :
    ∃ m > 0, ∀ u : Space, m * ‖u‖ ^ 2 ≤ g x u u := by
  have hS : IsCompact (Metric.sphere (0 : Space) 1) := isCompact_sphere 0 1
  have hSne : (Metric.sphere (0 : Space) 1).Nonempty := by
    refine ⟨EuclideanSpace.single 0 1, ?_⟩
    simp
  have hcont : ContinuousOn (fun u : Space => g x u u) (Metric.sphere (0 : Space) 1) := by
    have h1 : Continuous (fun u : Space => g x u) := (g x).continuous
    have h2 : Continuous (fun p : (Space →L[ℝ] ℝ) × Space => p.1 p.2) :=
      isBoundedBilinearMap_apply.continuous
    exact (h2.comp (h1.prodMk continuous_id)).continuousOn
  obtain ⟨u₀, hu₀S, hu₀min⟩ := hS.exists_isMinOn hSne hcont
  have hu₀ne : u₀ ≠ 0 := by
    intro h
    rw [h] at hu₀S
    simp at hu₀S
  refine ⟨g x u₀ u₀, hg.pos x u₀ hu₀ne, fun u => ?_⟩
  by_cases hu : u = 0
  · simp [hu]
  · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let w : Space := (‖u‖⁻¹) • u
    have hwS : w ∈ Metric.sphere (0 : Space) 1 := by
      simp [w, norm_smul, inv_mul_cancel₀ hpos.ne']
    have hle : g x u₀ u₀ ≤ g x w w := hu₀min hwS
    have hgw : g x w w = (‖u‖ ^ 2)⁻¹ * g x u u := by
      simp only [w, map_smul, smul_apply, smul_eq_mul]
      ring
    rw [hgw] at hle
    have hsq : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hpos
    calc
      g x u₀ u₀ * ‖u‖ ^ 2 ≤ ((‖u‖ ^ 2)⁻¹ * g x u u) * ‖u‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hle hsq.le
      _ = g x u u := by field_simp [hsq.ne']
def gInv (g : Space → Space →L[ℝ] Space →L[ℝ] ℝ) (x : Space) :
    (Space →L[ℝ] ℝ) →L[ℝ] Space :=
  ContinuousLinearMap.inverse (g x)
lemma g_injective [hg : IsSmoothMetric g] (x : Space) : Function.Injective (g x) := by
  intro u v huv
  by_contra hne
  have hsub : u - v ≠ 0 := sub_ne_zero.mpr hne
  have hpos := hg.pos x (u - v) hsub
  have h0 : g x (u - v) (u - v) = 0 := by
    rw [map_sub (g x), sub_apply, huv, sub_self]
  linarith
lemma g_isInvertible [hg : IsSmoothMetric g] (x : Space) : (g x).IsInvertible := by
  have hinj : Function.Injective (g x).toLinearMap := g_injective (g := g) x
  have hfin : Module.finrank ℝ Space = Module.finrank ℝ (Space →L[ℝ] ℝ) := by
    have h1 : Module.finrank ℝ (Space →L[ℝ] ℝ) = Module.finrank ℝ (Module.Dual ℝ Space) :=
      LinearEquiv.finrank_eq (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Space) (F' := ℝ)).symm
    rw [h1, Subspace.dual_finrank_eq]
  have hbij : Function.Bijective (g x).toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj |>
      fun hsurj => ⟨hinj, hsurj⟩
  let eLin : Space ≃ₗ[ℝ] (Space →L[ℝ] ℝ) := LinearEquiv.ofBijective (g x).toLinearMap hbij
  let e : Space ≃L[ℝ] (Space →L[ℝ] ℝ) := eLin.toContinuousLinearEquiv
  have he : (e : Space →L[ℝ] (Space →L[ℝ] ℝ)) = g x := by ext u v; rfl
  exact ⟨e, he⟩
lemma g_gInv [IsSmoothMetric g] (x : Space) (α : Space →L[ℝ] ℝ) :
    g x (gInv g x α) = α := by
  obtain ⟨e, he⟩ := g_isInvertible (g := g) x
  have h1 : gInv g x = e.symm.toContinuousLinearMap := by
    simp [gInv, ← he, ContinuousLinearMap.inverse_equiv]
  rw [h1, ← he]
  exact e.apply_symm_apply α
lemma gInv_g [IsSmoothMetric g] (x : Space) (u : Space) :
    gInv g x (g x u) = u := by
  obtain ⟨e, he⟩ := g_isInvertible (g := g) x
  have h1 : gInv g x = e.symm.toContinuousLinearMap := by
    simp [gInv, ← he, ContinuousLinearMap.inverse_equiv]
  rw [h1, ← he]
  exact e.symm_apply_apply u
lemma contDiff_gInv [hg : IsSmoothMetric g] : ContDiff ℝ ∞ (gInv g) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact ((g_isInvertible (g := g) x).contDiffAt_map_inverse).comp x hg.smooth.contDiffAt
def gComp (g : Space → Space →L[ℝ] Space →L[ℝ] ℝ) (i j : Fin 3) (x : Space) : ℝ :=
  g x (eVec i) (eVec j)
lemma contDiff_gComp [hg : IsSmoothMetric g] (i j : Fin 3) : ContDiff ℝ ∞ (gComp g i j) := by
  have h1 : ContDiff ℝ ∞ (fun x => g x (eVec i)) :=
    hg.smooth.clm_apply contDiff_const
  exact h1.clm_apply contDiff_const
lemma gComp_symm [hg : IsSmoothMetric g] (i j : Fin 3) (x : Space) :
    gComp g i j x = gComp g j i x :=
  hg.symm x (eVec i) (eVec j)
def dgComp (g : Space → Space →L[ℝ] Space →L[ℝ] ℝ) (k i j : Fin 3) (x : Space) : ℝ :=
  fderiv ℝ (gComp g i j) x (eVec k)
lemma contDiff_dgComp [IsSmoothMetric g] (k i j : Fin 3) : ContDiff ℝ ∞ (dgComp g k i j) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ (gComp g i j)) := (contDiff_gComp (g := g) i j).fderiv_right (by simp)
  exact h1.clm_apply contDiff_const
lemma dgComp_symm [IsSmoothMetric g] (k i j : Fin 3) (x : Space) :
    dgComp g k i j x = dgComp g k j i x := by
  have hfn : gComp g i j = gComp g j i := funext (gComp_symm i j)
  simp [dgComp, hfn]
def koszulDual (g : Space → Space →L[ℝ] Space →L[ℝ] ℝ) (i j : Fin 3) (x : Space) :
    Space →L[ℝ] ℝ :=
  ∑ k : Fin 3,
    ((1 / 2 : ℝ) * (dgComp g i j k x + dgComp g j i k x - dgComp g k i j x)) •
      (EuclideanSpace.proj k : Space →L[ℝ] ℝ)
lemma koszulDual_eVec (i j k : Fin 3) (x : Space) :
    koszulDual g i j x (eVec k) =
      (1 / 2 : ℝ) * (dgComp g i j k x + dgComp g j i k x - dgComp g k i j x) := by
  simp [koszulDual, eVec_apply]
lemma contDiff_koszulDual [IsSmoothMetric g] (i j : Fin 3) :
    ContDiff ℝ ∞ (koszulDual g i j) := by
  unfold koszulDual
  refine ContDiff.sum fun k _ => ?_
  have hscalar : ContDiff ℝ ∞
      (fun x => (1 / 2 : ℝ) * (dgComp g i j k x + dgComp g j i k x - dgComp g k i j x)) :=
    contDiff_const.mul (((contDiff_dgComp i j k).add (contDiff_dgComp j i k)).sub (contDiff_dgComp k i j))
  exact hscalar.smul contDiff_const
def gammaBasis (g : Space → Space →L[ℝ] Space →L[ℝ] ℝ) (i j : Fin 3) (x : Space) : Space :=
  gInv g x (koszulDual g i j x)
lemma contDiff_gammaBasis [IsSmoothMetric g] (i j : Fin 3) :
    ContDiff ℝ ∞ (gammaBasis g i j) :=
  (contDiff_gInv (g := g)).clm_apply (contDiff_koszulDual i j)
lemma g_gammaBasis_eVec [IsSmoothMetric g] (x : Space) (i j k : Fin 3) :
    g x (gammaBasis g i j x) (eVec k) =
      (1 / 2 : ℝ) * (dgComp g i j k x + dgComp g j i k x - dgComp g k i j x) := by
  unfold gammaBasis
  rw [g_gInv, koszulDual_eVec]
lemma gammaBasis_symm [IsSmoothMetric g] (i j : Fin 3) (x : Space) :
    gammaBasis g i j x = gammaBasis g j i x := by
  apply g_injective (g := g) x
  ext w
  rw [eq_sum_smul_eVec w]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [g_gammaBasis_eVec, g_gammaBasis_eVec, dgComp_symm k j i]
  ring
lemma metric_compat_basis [hg : IsSmoothMetric g] (x : Space) (k i j : Fin 3) :
    g x (gammaBasis g k i x) (eVec j) + g x (eVec i) (gammaBasis g k j x) = dgComp g k i j x := by
  rw [hg.symm x (eVec i) (gammaBasis g k j x), g_gammaBasis_eVec, g_gammaBasis_eVec,
    dgComp_symm k j i, dgComp_symm j k i, dgComp_symm i k j]
  ring
def christoffel (g : Space → Space →L[ℝ] Space →L[ℝ] ℝ) (x u v : Space) : Space :=
  ∑ i : Fin 3, ∑ j : Fin 3, (u i * v j) • gammaBasis g i j x
lemma christoffel_symm [IsSmoothMetric g] (x u v : Space) :
    christoffel g x u v = christoffel g x v u := by
  unfold christoffel
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, gammaBasis_symm]
lemma christoffel_zero_left (x v : Space) : christoffel g x 0 v = 0 := by
  simp [christoffel]
lemma christoffel_zero_right (x u : Space) : christoffel g x u 0 = 0 := by
  simp [christoffel]
lemma christoffel_add_left (x u₁ u₂ v : Space) :
    christoffel g x (u₁ + u₂) v = christoffel g x u₁ v + christoffel g x u₂ v := by
  simp only [christoffel, PiLp.add_apply, add_mul, add_smul, Finset.sum_add_distrib]
lemma christoffel_add_right (x u v₁ v₂ : Space) :
    christoffel g x u (v₁ + v₂) = christoffel g x u v₁ + christoffel g x u v₂ := by
  simp only [christoffel, PiLp.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
lemma christoffel_smul_left (x : Space) (c : ℝ) (u v : Space) :
    christoffel g x (c • u) v = c • christoffel g x u v := by
  simp only [christoffel, PiLp.smul_apply, smul_eq_mul, mul_assoc, ← smul_smul, Finset.smul_sum]
lemma christoffel_smul_right (x : Space) (c : ℝ) (u v : Space) :
    christoffel g x u (c • v) = c • christoffel g x u v := by
  simp only [christoffel, PiLp.smul_apply, smul_eq_mul, mul_left_comm, ← smul_smul, Finset.smul_sum]
lemma contDiff_christoffel_uncurry [IsSmoothMetric g] :
    ContDiff ℝ ∞ (fun p : Space × Space × Space => christoffel g p.1 p.2.1 p.2.2) := by
  unfold christoffel
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  have hu : ContDiff ℝ ∞ (fun p : Space × Space × Space => p.2.1 i) :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp (contDiff_fst.comp contDiff_snd)
  have hv : ContDiff ℝ ∞ (fun p : Space × Space × Space => p.2.2 j) :=
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff.comp (contDiff_snd.comp contDiff_snd)
  have hG : ContDiff ℝ ∞ (fun p : Space × Space × Space => gammaBasis g i j p.1) :=
    (contDiff_gammaBasis i j).comp contDiff_fst
  exact (hu.mul hv).smul hG
lemma metric_compat_sum [IsSmoothMetric g] (x u v w : Space) :
    g x (christoffel g x u v) w + g x v (christoffel g x u w) =
      ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, (u k * v i * w j) * dgComp g k i j x := by
  have h1 : g x (christoffel g x u v) w =
      ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
        (u k * v i * w j) * g x (gammaBasis g k i x) (eVec j) := by
    conv_lhs => rw [christoffel, eq_sum_smul_eVec w]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have h2 : g x v (christoffel g x u w) =
      ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
        (u k * v i * w j) * g x (eVec i) (gammaBasis g k j x) := by
    conv_lhs => rw [christoffel, eq_sum_smul_eVec v]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_add, metric_compat_basis]
def covDeriv (g : Space → Space →L[ℝ] Space →L[ℝ] ℝ) (γ V : ℝ → Space) (t : ℝ) : Space :=
  deriv V t + christoffel g (γ t) (deriv γ t) (V t)
lemma hasDerivAt_g_along [IsSmoothMetric g] {γ V W : ℝ → Space} {γ' V' W' : Space} {t : ℝ}
    (hγ : HasDerivAt γ γ' t) (hV : HasDerivAt V V' t) (hW : HasDerivAt W W' t) :
    HasDerivAt (fun s => g (γ s) (V s) (W s))
      (g (γ t) (V' + christoffel g (γ t) γ' (V t)) (W t) +
       g (γ t) (V t) (W' + christoffel g (γ t) γ' (W t))) t := by
  have hfun : (fun s => g (γ s) (V s) (W s)) =
      fun s => ∑ i : Fin 3, ∑ j : Fin 3, (V s i * W s j) * gComp g i j (γ s) := by
    funext s; exact g_eq_sum (γ s) (V s) (W s)
  rw [hfun]
  have hVi : ∀ i : Fin 3, HasDerivAt (fun s => V s i) (V' i) t := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hV
  have hWj : ∀ j : Fin 3, HasDerivAt (fun s => W s j) (W' j) t := fun j =>
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hW
  have hgij : ∀ i j : Fin 3, HasDerivAt (fun s => gComp g i j (γ s))
      (∑ k : Fin 3, γ' k * dgComp g k i j (γ t)) t := by
    intro i j
    have hd : HasDerivAt (fun s => gComp g i j (γ s))
        (fderiv ℝ (gComp g i j) (γ t) γ') t :=
      ((contDiff_gComp (g := g) i j).differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t hγ
    have heq : fderiv ℝ (gComp g i j) (γ t) γ' = ∑ k : Fin 3, γ' k * dgComp g k i j (γ t) := by
      conv_lhs => rw [eq_sum_smul_eVec γ']
      simp [map_sum, map_smul, dgComp]
    exact heq ▸ hd
  have hsum : HasDerivAt
      (fun s => ∑ i : Fin 3, ∑ j : Fin 3, (V s i * W s j) * gComp g i j (γ s))
      (∑ i : Fin 3, ∑ j : Fin 3,
        ((V' i * W t j + V t i * W' j) * gComp g i j (γ t) +
          (V t i * W t j) * (∑ k : Fin 3, γ' k * dgComp g k i j (γ t)))) t := by
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    exact ((hVi i).mul (hWj j)).mul (hgij i j)
  have hval : g (γ t) (V' + christoffel g (γ t) γ' (V t)) (W t) +
      g (γ t) (V t) (W' + christoffel g (γ t) γ' (W t)) =
      ∑ i : Fin 3, ∑ j : Fin 3,
        ((V' i * W t j + V t i * W' j) * gComp g i j (γ t) +
          (V t i * W t j) * (∑ k : Fin 3, γ' k * dgComp g k i j (γ t))) := by
    simp only [map_add, add_apply]
    have hmc := metric_compat_sum (g := g) (γ t) γ' (V t) (W t)
    have hv1 := g_eq_sum (g := g) (γ t) V' (W t)
    have hw1 := g_eq_sum (g := g) (γ t) (V t) W'
    have hre : (g (γ t) V' (W t) + g (γ t) (christoffel g (γ t) γ' (V t)) (W t)) +
        (g (γ t) (V t) W' + g (γ t) (V t) (christoffel g (γ t) γ' (W t))) =
        g (γ t) V' (W t) + g (γ t) (V t) W' +
          (g (γ t) (christoffel g (γ t) γ' (V t)) (W t) +
            g (γ t) (V t) (christoffel g (γ t) γ' (W t))) := by ring
    rw [hre, hv1, hw1, hmc]
    simp only [gComp, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    have hswap : (∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, γ' k * V t i * W t j * dgComp g k i j (γ t)) =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, V t i * W t j * (γ' k * dgComp g k i j (γ t)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hswap]
  exact hval.symm ▸ hsum
def dChristoffel (g : Space → Space →L[ℝ] Space →L[ℝ] ℝ) (x u v w : Space) : Space :=
  ∑ i : Fin 3, ∑ j : Fin 3, (v i * w j) • fderiv ℝ (gammaBasis g i j) x u
def riemCurv (g : Space → Space →L[ℝ] Space →L[ℝ] ℝ) (x u v w : Space) : Space :=
  dChristoffel g x u v w - dChristoffel g x v u w +
    christoffel g x u (christoffel g x v w) - christoffel g x v (christoffel g x u w)
lemma hasDerivAt_christoffel_along [IsSmoothMetric g] {γ U V : ℝ → Space} {γ' U' V' : Space}
    {t : ℝ} (hγ : HasDerivAt γ γ' t) (hU : HasDerivAt U U' t) (hV : HasDerivAt V V' t) :
    HasDerivAt (fun s => christoffel g (γ s) (U s) (V s))
      (dChristoffel g (γ t) γ' (U t) (V t) +
        christoffel g (γ t) U' (V t) + christoffel g (γ t) (U t) V') t := by
  unfold christoffel
  have hUi : ∀ i : Fin 3, HasDerivAt (fun s => U s i) (U' i) t := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hU
  have hVj : ∀ j : Fin 3, HasDerivAt (fun s => V s j) (V' j) t := fun j =>
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hV
  have hGij : ∀ i j : Fin 3, HasDerivAt (fun s => gammaBasis g i j (γ s))
      (fderiv ℝ (gammaBasis g i j) (γ t) γ') t := fun i j =>
    ((contDiff_gammaBasis (g := g) i j).differentiable (by simp) (γ t)).hasFDerivAt.comp_hasDerivAt t hγ
  have hsum : HasDerivAt
      (fun s => ∑ i : Fin 3, ∑ j : Fin 3, (U s i * V s j) • gammaBasis g i j (γ s))
      (∑ i : Fin 3, ∑ j : Fin 3,
        ((U t i * V t j) • fderiv ℝ (gammaBasis g i j) (γ t) γ' +
          (U' i * V t j + U t i * V' j) • gammaBasis g i j (γ t))) t := by
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    exact ((hUi i).mul (hVj j)).smul (hGij i j)
  have hval : dChristoffel g (γ t) γ' (U t) (V t) +
      (∑ i : Fin 3, ∑ j : Fin 3, (U' i * V t j) • gammaBasis g i j (γ t)) +
      (∑ i : Fin 3, ∑ j : Fin 3, (U t i * V' j) • gammaBasis g i j (γ t)) =
      ∑ i : Fin 3, ∑ j : Fin 3,
        ((U t i * V t j) • fderiv ℝ (gammaBasis g i j) (γ t) γ' +
          (U' i * V t j + U t i * V' j) • gammaBasis g i j (γ t)) := by
    simp only [dChristoffel, add_smul, Finset.sum_add_distrib]
    abel
  exact hval.symm ▸ hsum
lemma deriv_snd_deriv_fst_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {s t : ℝ} (hf : ContDiffAt ℝ 2 f (s, t)) :
    deriv (fun t' => deriv (fun s' => f (s', t')) s) t =
      deriv (fun s' => deriv (fun t' => f (s', t')) t) s := by
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  have hfst : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t),
      deriv (fun s' => f (s', p.2)) p.1 = fderiv ℝ f p (1, 0) := by
    filter_upwards [hf.eventually (by simp)] with p hp
    have hcomp : HasDerivAt (fun s' => f (s', p.2)) (fderiv ℝ f p (1, 0)) p.1 := by
      have hi : HasDerivAt (fun s' : ℝ => (s', p.2)) (1, 0) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      exact (hp.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.1 hi
    exact hcomp.deriv
  have hsnd : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t),
      deriv (fun t' => f (p.1, t')) p.2 = fderiv ℝ f p (0, 1) := by
    filter_upwards [hf.eventually (by simp)] with p hp
    have hcomp : HasDerivAt (fun t' => f (p.1, t')) (fderiv ℝ f p (0, 1)) p.2 := by
      have hi : HasDerivAt (fun t' : ℝ => (p.1, t')) (0, 1) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      exact (hp.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.2 hi
    exact hcomp.deriv
  have h1 : deriv (fun t' => deriv (fun s' => f (s', t')) s) t =
      fderiv ℝ (fderiv ℝ f) (s, t) (0, 1) (1, 0) := by
    have hev : (fun t' => deriv (fun s' => f (s', t')) s) =ᶠ[𝓝 t]
        (fun t' => fderiv ℝ f (s, t') (1, 0)) := by
      have hcont : ContinuousAt (fun t' : ℝ => (s, t')) t := continuousAt_const.prodMk continuousAt_id
      exact hcont.eventually hfst
    rw [hev.deriv_eq]
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) (s, t) :=
      (hf.fderiv_right (by norm_cast)).differentiableAt one_ne_zero
    have hcomp : HasDerivAt (fun t' => fderiv ℝ f (s, t') (1, 0))
        (fderiv ℝ (fderiv ℝ f) (s, t) (0, 1) (1, 0)) t := by
      have hi : HasDerivAt (fun t' : ℝ => (s, t')) (0, 1) t :=
        (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
      have hcomp1 := hfd.hasFDerivAt.comp_hasDerivAt t hi
      exact (ContinuousLinearMap.apply ℝ E (1, 0)).hasFDerivAt.comp_hasDerivAt t hcomp1
    exact hcomp.deriv
  have h2 : deriv (fun s' => deriv (fun t' => f (s', t')) t) s =
      fderiv ℝ (fderiv ℝ f) (s, t) (1, 0) (0, 1) := by
    have hev : (fun s' => deriv (fun t' => f (s', t')) t) =ᶠ[𝓝 s]
        (fun s' => fderiv ℝ f (s', t) (0, 1)) := by
      have hcont : ContinuousAt (fun s' : ℝ => (s', t)) s := continuousAt_id.prodMk continuousAt_const
      exact hcont.eventually hsnd
    rw [hev.deriv_eq]
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) (s, t) :=
      (hf.fderiv_right (by norm_cast)).differentiableAt one_ne_zero
    have hcomp : HasDerivAt (fun s' => fderiv ℝ f (s', t) (0, 1))
        (fderiv ℝ (fderiv ℝ f) (s, t) (1, 0) (0, 1)) s := by
      have hi : HasDerivAt (fun s' : ℝ => (s', t)) (1, 0) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
      have hcomp1 := hfd.hasFDerivAt.comp_hasDerivAt s hi
      exact (ContinuousLinearMap.apply ℝ E (0, 1)).hasFDerivAt.comp_hasDerivAt s hcomp1
    exact hcomp.deriv
  rw [h1, h2]
  exact hsymm.eq (0, 1) (1, 0)
lemma covDeriv_symm_variation [IsSmoothMetric g] {α : ℝ × ℝ → Space} {s t : ℝ}
    (hα : ContDiffAt ℝ 2 α (s, t)) :
    covDeriv g (fun s' => α (s', t)) (fun s' => deriv (fun t' => α (s', t')) t) s =
      covDeriv g (fun t' => α (s, t')) (fun t' => deriv (fun s' => α (s', t')) s) t := by
  unfold covDeriv
  rw [deriv_snd_deriv_fst_eq hα, christoffel_symm]
lemma contDiffAt_partial_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {s t : ℝ} {n : ℕ} (hf : ContDiffAt ℝ (n + 1 : ℕ) f (s, t)) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ => deriv (fun s' => f (s', p.2)) p.1) (s, t) := by
  have hev : (fun p : ℝ × ℝ => deriv (fun s' => f (s', p.2)) p.1) =ᶠ[𝓝 (s, t)]
      ((ContinuousLinearMap.apply ℝ E (1, 0)) ∘ fderiv ℝ f) := by
    filter_upwards [hf.eventually (by simp)] with p hp
    have hi : HasDerivAt (fun s' : ℝ => (s', p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have h1 : (n + 1 : ℕ∞ω) ≠ 0 := by norm_cast
    exact ((hp.differentiableAt h1).hasFDerivAt.comp_hasDerivAt p.1 hi).deriv
  have hcomp : ContDiffAt ℝ n ((ContinuousLinearMap.apply ℝ E (1, 0)) ∘ fderiv ℝ f) (s, t) :=
    (ContinuousLinearMap.apply ℝ E (1, 0)).contDiff.contDiffAt.comp (s, t)
      (hf.fderiv_right (by norm_cast))
  exact hcomp.congr_of_eventuallyEq hev
lemma contDiffAt_partial_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {s t : ℝ} {n : ℕ} (hf : ContDiffAt ℝ (n + 1 : ℕ) f (s, t)) :
    ContDiffAt ℝ n (fun p : ℝ × ℝ => deriv (fun t' => f (p.1, t')) p.2) (s, t) := by
  have hev : (fun p : ℝ × ℝ => deriv (fun t' => f (p.1, t')) p.2) =ᶠ[𝓝 (s, t)]
      ((ContinuousLinearMap.apply ℝ E (0, 1)) ∘ fderiv ℝ f) := by
    filter_upwards [hf.eventually (by simp)] with p hp
    have hi : HasDerivAt (fun t' : ℝ => (p.1, t')) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have h1 : (n + 1 : ℕ∞ω) ≠ 0 := by norm_cast
    exact ((hp.differentiableAt h1).hasFDerivAt.comp_hasDerivAt p.2 hi).deriv
  have hcomp : ContDiffAt ℝ n ((ContinuousLinearMap.apply ℝ E (0, 1)) ∘ fderiv ℝ f) (s, t) :=
    (ContinuousLinearMap.apply ℝ E (0, 1)).contDiff.contDiffAt.comp (s, t)
      (hf.fderiv_right (by norm_cast))
  exact hcomp.congr_of_eventuallyEq hev
lemma covDeriv_commutator [IsSmoothMetric g] {α V : ℝ × ℝ → Space} {s t : ℝ}
    (hα : ContDiffAt ℝ 2 α (s, t)) (hV : ContDiffAt ℝ 2 V (s, t)) :
    let T : ℝ × ℝ → Space := fun p => deriv (fun s' => α (s', p.2)) p.1
    let J : ℝ × ℝ → Space := fun p => deriv (fun t' => α (p.1, t')) p.2
    let DsV : ℝ × ℝ → Space := fun p =>
      deriv (fun s' => V (s', p.2)) p.1 + christoffel g (α p) (T p) (V p)
    let DtV : ℝ × ℝ → Space := fun p =>
      deriv (fun t' => V (p.1, t')) p.2 + christoffel g (α p) (J p) (V p)
    covDeriv g (fun t' => α (s, t')) (fun t' => DsV (s, t')) t -
      covDeriv g (fun s' => α (s', t)) (fun s' => DtV (s', t)) s =
    riemCurv g (α (s, t)) (J (s, t)) (T (s, t)) (V (s, t)) := by
  intro T J DsV DtV
  have hasDeriv_snd : ∀ {f : ℝ × ℝ → Space}, DifferentiableAt ℝ f (s, t) →
      HasDerivAt (fun t' => f (s, t')) (deriv (fun t' => f (s, t')) t) t := by
    intro f hf
    have hi : HasDerivAt (fun t' : ℝ => (s, t')) (0, 1) t :=
      (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
    have hd : HasDerivAt (fun t' => f (s, t')) (fderiv ℝ f (s, t) (0, 1)) t :=
      hf.hasFDerivAt.comp_hasDerivAt t hi
    rw [hd.deriv]
    exact hd
  have hasDeriv_fst : ∀ {f : ℝ × ℝ → Space}, DifferentiableAt ℝ f (s, t) →
      HasDerivAt (fun s' => f (s', t)) (deriv (fun s' => f (s', t)) s) s := by
    intro f hf
    have hi : HasDerivAt (fun s' : ℝ => (s', t)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
    have hd : HasDerivAt (fun s' => f (s', t)) (fderiv ℝ f (s, t) (1, 0)) s :=
      hf.hasFDerivAt.comp_hasDerivAt s hi
    rw [hd.deriv]
    exact hd
  have hα_t : HasDerivAt (fun t' => α (s, t')) (J (s, t)) t :=
    hasDeriv_snd (hα.differentiableAt (by simp))
  have hα_s : HasDerivAt (fun s' => α (s', t)) (T (s, t)) s :=
    hasDeriv_fst (hα.differentiableAt (by simp))
  have hV_t : HasDerivAt (fun t' => V (s, t')) (deriv (fun t' => V (s, t')) t) t :=
    hasDeriv_snd (hV.differentiableAt (by simp))
  have hV_s : HasDerivAt (fun s' => V (s', t)) (deriv (fun s' => V (s', t)) s) s :=
    hasDeriv_fst (hV.differentiableAt (by simp))
  have hT_cd : ContDiffAt ℝ 1 T (s, t) := contDiffAt_partial_fst (n := 1) hα
  have hJ_cd : ContDiffAt ℝ 1 J (s, t) := contDiffAt_partial_snd (n := 1) hα
  have hVs_cd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => deriv (fun s' => V (s', p.2)) p.1) (s, t) :=
    contDiffAt_partial_fst (n := 1) hV
  have hVt_cd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => deriv (fun t' => V (p.1, t')) p.2) (s, t) :=
    contDiffAt_partial_snd (n := 1) hV
  have hT_t : HasDerivAt (fun t' => T (s, t')) (deriv (fun t' => T (s, t')) t) t :=
    hasDeriv_snd (hT_cd.differentiableAt one_ne_zero)
  have hJ_s : HasDerivAt (fun s' => J (s', t)) (deriv (fun s' => J (s', t)) s) s :=
    hasDeriv_fst (hJ_cd.differentiableAt one_ne_zero)
  have hVs_t : HasDerivAt (fun t' => deriv (fun s' => V (s', t')) s)
      (deriv (fun t' => deriv (fun s' => V (s', t')) s) t) t :=
    hasDeriv_snd (hVs_cd.differentiableAt one_ne_zero)
  have hVt_s : HasDerivAt (fun s' => deriv (fun t' => V (s', t')) t)
      (deriv (fun s' => deriv (fun t' => V (s', t')) t) s) s :=
    hasDeriv_fst (hVt_cd.differentiableAt one_ne_zero)
  have hDsV_t : HasDerivAt (fun t' => DsV (s, t'))
      (deriv (fun t' => deriv (fun s' => V (s', t')) s) t +
        (dChristoffel g (α (s, t)) (J (s, t)) (T (s, t)) (V (s, t)) +
          christoffel g (α (s, t)) (deriv (fun t' => T (s, t')) t) (V (s, t)) +
          christoffel g (α (s, t)) (T (s, t)) (deriv (fun t' => V (s, t')) t))) t :=
    hVs_t.add (hasDerivAt_christoffel_along hα_t hT_t hV_t)
  have hDtV_s : HasDerivAt (fun s' => DtV (s', t))
      (deriv (fun s' => deriv (fun t' => V (s', t')) t) s +
        (dChristoffel g (α (s, t)) (T (s, t)) (J (s, t)) (V (s, t)) +
          christoffel g (α (s, t)) (deriv (fun s' => J (s', t)) s) (V (s, t)) +
          christoffel g (α (s, t)) (J (s, t)) (deriv (fun s' => V (s', t)) s))) s :=
    hVt_s.add (hasDerivAt_christoffel_along hα_s hJ_s hV_s)
  unfold covDeriv
  rw [hDsV_t.deriv, hDtV_s.deriv]
  change (deriv (fun t' => deriv (fun s' => V (s', t')) s) t +
      (dChristoffel g (α (s, t)) (J (s, t)) (T (s, t)) (V (s, t)) +
        christoffel g (α (s, t)) (deriv (fun t' => T (s, t')) t) (V (s, t)) +
        christoffel g (α (s, t)) (T (s, t)) (deriv (fun t' => V (s, t')) t)) +
      christoffel g (α (s, t)) (J (s, t)) (DsV (s, t))) -
    (deriv (fun s' => deriv (fun t' => V (s', t')) t) s +
      (dChristoffel g (α (s, t)) (T (s, t)) (J (s, t)) (V (s, t)) +
        christoffel g (α (s, t)) (deriv (fun s' => J (s', t)) s) (V (s, t)) +
        christoffel g (α (s, t)) (J (s, t)) (deriv (fun s' => V (s', t)) s)) +
      christoffel g (α (s, t)) (T (s, t)) (DtV (s, t))) =
    riemCurv g (α (s, t)) (J (s, t)) (T (s, t)) (V (s, t))
  have hsymV := deriv_snd_deriv_fst_eq hV
  have hsymα : deriv (fun t' => T (s, t')) t = deriv (fun s' => J (s', t)) s :=
    deriv_snd_deriv_fst_eq hα
  simp only [DsV, DtV, christoffel_add_right, riemCurv]
  rw [hsymV, hsymα]
  abel
lemma jacobi_eq [IsSmoothMetric g] {α : ℝ × ℝ → Space} {s t : ℝ}
    (hα : ContDiffAt ℝ 3 α (s, t))
    (hgeo : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t),
      covDeriv g (fun s' => α (s', p.2)) (fun s' => deriv (fun s'' => α (s'', p.2)) s') p.1 = 0) :
    let T : ℝ × ℝ → Space := fun p => deriv (fun s' => α (s', p.2)) p.1
    let J : ℝ × ℝ → Space := fun p => deriv (fun t' => α (p.1, t')) p.2
    let DsJ : ℝ × ℝ → Space := fun p =>
      covDeriv g (fun s' => α (s', p.2)) (fun s' => J (s', p.2)) p.1
    covDeriv g (fun s' => α (s', t)) (fun s' => DsJ (s', t)) s =
      -riemCurv g (α (s, t)) (J (s, t)) (T (s, t)) (T (s, t)) := by
  intro T J DsJ
  have hT_cd : ContDiffAt ℝ 2 T (s, t) := contDiffAt_partial_fst (n := 2) hα
  have hcomm := covDeriv_commutator (g := g) (hα.of_le (by norm_cast)) hT_cd
  have hDsT_zero : (fun t' =>
      deriv (fun s' => T (s', t')) s + christoffel g (α (s, t')) (T (s, t')) (T (s, t'))) =ᶠ[𝓝 t]
      fun _ => (0 : Space) := by
    have hcont : ContinuousAt (fun t' : ℝ => (s, t')) t := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hcont.eventually hgeo] with t' ht'
    exact ht'
  have hterm1 : covDeriv g (fun t' => α (s, t')) (fun t' =>
      deriv (fun s' => T (s', t')) s + christoffel g (α (s, t')) (T (s, t')) (T (s, t'))) t = 0 := by
    unfold covDeriv
    rw [hDsT_zero.deriv_eq, deriv_const, hDsT_zero.self_of_nhds, christoffel_zero_right, add_zero]
  have hDsJ_eq_DtT : (fun s' => DsJ (s', t)) =ᶠ[𝓝 s]
      (fun s' => deriv (fun t' => T (s', t')) t +
        christoffel g (α (s', t)) (J (s', t)) (T (s', t))) := by
    have hcont : ContinuousAt (fun s' : ℝ => (s', t)) s := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.eventually (hα.eventually (by simp))] with s' hs'
    exact covDeriv_symm_variation (g := g) (hs'.of_le (by norm_cast))
  have hterm2 : covDeriv g (fun s' => α (s', t)) (fun s' => DsJ (s', t)) s =
      covDeriv g (fun s' => α (s', t)) (fun s' =>
        deriv (fun t' => T (s', t')) t +
          christoffel g (α (s', t)) (J (s', t)) (T (s', t))) s := by
    unfold covDeriv
    rw [hDsJ_eq_DtT.deriv_eq, hDsJ_eq_DtT.self_of_nhds]
  rw [hterm2]
  have hsub : 0 - covDeriv g (fun s' => α (s', t)) (fun s' =>
      deriv (fun t' => T (s', t')) t +
        christoffel g (α (s', t)) (J (s', t)) (T (s', t))) s =
      riemCurv g (α (s, t)) (J (s, t)) (T (s, t)) (T (s, t)) := by
    rw [← hterm1]
    exact hcomm
  rw [zero_sub] at hsub
  exact neg_eq_iff_eq_neg.mp hsub
section GeodesicFlow
def compC {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hf : Continuous f) (γ : C(unitInterval, E)) : C(unitInterval, F) :=
  ⟨fun t => f (γ t), hf.comp γ.continuous⟩
@[simp] lemma compC_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hf : Continuous f) (γ : C(unitInterval, E)) (t : unitInterval) :
    compC f hf γ t = f (γ t) := rfl
set_option synthInstance.maxHeartbeats 80000 in
def mulCAt {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : C(unitInterval, E →L[ℝ] F)) :
    C(unitInterval, E) →L[ℝ] C(unitInterval, F) :=
  LinearMap.mkContinuous
    ({ toFun := fun h => ⟨fun t => A t (h t),
         isBoundedBilinearMap_apply.continuous.comp (A.continuous.prodMk h.continuous)⟩
       map_add' := fun h₁ h₂ => by apply ContinuousMap.ext; intro t; simp
       map_smul' := fun c h => by apply ContinuousMap.ext; intro t; simp } :
      C(unitInterval, E) →ₗ[ℝ] C(unitInterval, F))
    ‖A‖ (fun h => by
      refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg h))).mpr fun t => ?_
      exact (ContinuousLinearMap.le_opNorm (A t) (h t)).trans
        (mul_le_mul (A.norm_coe_le_norm t) (h.norm_coe_le_norm t) (norm_nonneg (h t)) (norm_nonneg A)))
set_option synthInstance.maxHeartbeats 80000 in
lemma norm_mulCAt_le {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : C(unitInterval, E →L[ℝ] F)) :
    ‖mulCAt A‖ ≤ ‖A‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _
set_option synthInstance.maxHeartbeats 80000 in
def mulC {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    C(unitInterval, E →L[ℝ] F) →L[ℝ] C(unitInterval, E) →L[ℝ] C(unitInterval, F) :=
  let L : C(unitInterval, E →L[ℝ] F) →ₗ[ℝ] (C(unitInterval, E) →L[ℝ] C(unitInterval, F)) :=
    { toFun := mulCAt (E := E) (F := F)
      map_add' := fun A₁ A₂ => by
         apply ContinuousLinearMap.ext; intro h; apply ContinuousMap.ext; intro t; rfl
      map_smul' := fun c A => by
         apply ContinuousLinearMap.ext; intro h; apply ContinuousMap.ext; intro t; rfl }
  LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (σ := RingHom.id ℝ) (E := C(unitInterval, E →L[ℝ] F))
    (F := C(unitInterval, E) →L[ℝ] C(unitInterval, F)) L 1
    (fun A => (norm_mulCAt_le (E := E) (F := F) A).trans_eq (one_mul _).symm)
set_option synthInstance.maxHeartbeats 80000 in
@[simp] lemma mulC_apply {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : C(unitInterval, E →L[ℝ] F)) (h : C(unitInterval, E)) (t : unitInterval) :
    mulC A h t = A t (h t) := rfl
lemma fst_intervalIntegral {a b : ℝ} {f : ℝ → Space × Space}
    (hf : IntervalIntegrable f volume a b) :
    (∫ s in a..b, f s).1 = ∫ s in a..b, (f s).1 :=
  ((ContinuousLinearMap.fst ℝ Space Space).intervalIntegral_comp_comm hf).symm
lemma snd_intervalIntegral {a b : ℝ} {f : ℝ → Space × Space}
    (hf : IntervalIntegrable f volume a b) :
    (∫ s in a..b, f s).2 = ∫ s in a..b, (f s).2 :=
  ((ContinuousLinearMap.snd ℝ Space Space).intervalIntegral_comp_comm hf).symm
lemma contDiffAt_deriv {n : ℕ} {f : ℝ → Space} {t : ℝ}
    (hf : ContDiffAt ℝ (n + 1 : ℕ) f t) : ContDiffAt ℝ n (deriv f) t := by
  have hev : deriv f =ᶠ[𝓝 t] ((ContinuousLinearMap.apply ℝ Space 1) ∘ fderiv ℝ f) := by
    filter_upwards [hf.eventually (by simp)] with s hs
    have h1 : (n + 1 : ℕ∞ω) ≠ 0 := by norm_cast
    exact (hs.differentiableAt h1).hasFDerivAt.hasDerivAt.deriv
  have hcomp : ContDiffAt ℝ n ((ContinuousLinearMap.apply ℝ Space 1) ∘ fderiv ℝ f) t :=
    (ContinuousLinearMap.apply ℝ Space 1).contDiff.contDiffAt.comp t
      (hf.fderiv_right (by norm_cast))
  exact hcomp.congr_of_eventuallyEq hev
def constC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E →L[ℝ] C(unitInterval, E) :=
  LinearMap.mkContinuous
    { toFun := fun x => ContinuousMap.const unitInterval x
      map_add' := fun _ _ => by ext t; rfl
      map_smul' := fun _ _ => by ext t; rfl }
    1 (fun x => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg x)).mpr fun _ => le_rfl)
@[simp] lemma constC_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (t : unitInterval) : constC x t = x := rfl
def evalC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (t : unitInterval) :
    C(unitInterval, E) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun γ => γ t
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun γ => by rw [one_mul]; exact γ.norm_coe_le_norm t)
@[simp] lemma evalC_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : unitInterval) (γ : C(unitInterval, E)) : evalC t γ = γ t := rfl
def extIcc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : C(unitInterval, E)) (s : ℝ) : E :=
  γ (Set.projIcc 0 1 zero_le_one s)
lemma continuous_extIcc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : C(unitInterval, E)) : Continuous (extIcc γ) :=
  γ.continuous.comp continuous_projIcc
lemma hasDerivAt_integral_extIcc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (γ : C(unitInterval, E)) (t : ℝ) :
    HasDerivAt (fun u : ℝ => ∫ s in (0 : ℝ)..u, extIcc γ s) (extIcc γ t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_extIcc γ).intervalIntegrable 0 t)
    ((continuous_extIcc γ).stronglyMeasurableAtFilter volume (𝓝 t))
    (continuous_extIcc γ).continuousAt
def intC {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    C(unitInterval, E) →L[ℝ] C(unitInterval, E) :=
  LinearMap.mkContinuous
    { toFun := fun γ =>
        ⟨fun t => ∫ s in (0 : ℝ)..(t : ℝ), extIcc γ s,
          (continuous_iff_continuousAt.mpr fun u =>
            (hasDerivAt_integral_extIcc γ u).continuousAt).comp continuous_subtype_val⟩
      map_add' := fun γ₁ γ₂ => by
        ext t
        exact intervalIntegral.integral_add
          ((continuous_extIcc γ₁).intervalIntegrable 0 t)
          ((continuous_extIcc γ₂).intervalIntegrable 0 t)
      map_smul' := fun c γ => by
        ext t
        exact intervalIntegral.integral_smul c _ }
    1 (fun γ => by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg γ)).mpr fun t => ?_
      have h1 : ‖∫ s in (0 : ℝ)..(t : ℝ), extIcc γ s‖ ≤ ‖γ‖ * |(t : ℝ) - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s _ =>
          γ.norm_coe_le_norm (Set.projIcc 0 1 zero_le_one s)
      have ht : |(t : ℝ) - 0| ≤ 1 := by
        rw [sub_zero, abs_of_nonneg t.2.1]
        exact t.2.2
      exact h1.trans (by nlinarith [norm_nonneg γ]))
@[simp] lemma intC_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (γ : C(unitInterval, E)) (t : unitInterval) :
    intC γ t = ∫ s in (0 : ℝ)..(t : ℝ), extIcc γ s := rfl
lemma continuous_compC {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : Continuous f) :
    Continuous (compC f hf) := by
  rw [Metric.continuous_iff]
  intro γ₀ ε hε
  let K : Set E := Metric.closedBall (0 : E) (‖γ₀‖ + 1)
  have hKc : IsCompact K := isCompact_closedBall 0 (‖γ₀‖ + 1)
  have huc : UniformContinuousOn f K := hKc.uniformContinuousOn_of_continuous hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδpos, hδ⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨min δ 1, lt_min hδpos zero_lt_one, fun γ hγ => ?_⟩
  have hdist_le : dist (compC f hf γ) (compC f hf γ₀) ≤ ε / 2 := by
    rw [ContinuousMap.dist_le (half_pos hε).le]
    intro t
    have hγ₀t : γ₀ t ∈ K := by
      simp only [K, Metric.mem_closedBall, dist_zero_right]
      linarith [γ₀.norm_coe_le_norm t]
    have hdt : dist (γ t) (γ₀ t) < min δ 1 := by
      have h1 : dist (γ t) (γ₀ t) ≤ dist γ γ₀ := by
        rw [dist_eq_norm, dist_eq_norm]
        exact (γ - γ₀).norm_coe_le_norm t
      exact h1.trans_lt hγ
    have hγt : γ t ∈ K := by
      simp only [K, Metric.mem_closedBall, dist_zero_right]
      have htri : ‖γ t‖ ≤ ‖γ₀ t‖ + dist (γ t) (γ₀ t) := by
        rw [dist_eq_norm]
        calc ‖γ t‖ = ‖γ₀ t + (γ t - γ₀ t)‖ := by abel_nf
          _ ≤ ‖γ₀ t‖ + ‖γ t - γ₀ t‖ := norm_add_le _ _
      linarith [γ₀.norm_coe_le_norm t, lt_of_lt_of_le hdt (min_le_right δ 1)]
    exact (hδ (γ t) hγt (γ₀ t) hγ₀t (lt_of_lt_of_le hdt (min_le_left δ 1))).le
  linarith
set_option synthInstance.maxHeartbeats 80000 in
lemma hasFDerivAt_compC {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ 1 f)
    (γ₀ : C(unitInterval, E)) :
    HasFDerivAt (compC f hf.continuous)
      (mulC (compC (fderiv ℝ f) (hf.continuous_fderiv one_ne_zero) γ₀)) γ₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let K : Set E := Metric.closedBall (0 : E) (‖γ₀‖ + 1)
  have hKc : IsCompact K := isCompact_closedBall 0 (‖γ₀‖ + 1)
  have hKconv : Convex ℝ K := convex_closedBall 0 (‖γ₀‖ + 1)
  have huc : UniformContinuousOn (fderiv ℝ f) K :=
    hKc.uniformContinuousOn_of_continuous (hf.continuous_fderiv one_ne_zero).continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδpos, hδ⟩ := huc ε hε
  rw [Metric.eventually_nhds_iff]
  refine ⟨min δ 1, lt_min hδpos zero_lt_one, fun h hh => ?_⟩
  rw [dist_zero_right] at hh
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg h))).mpr fun t => ?_
  have hγ₀K : γ₀ t ∈ K := by
    simp only [K, Metric.mem_closedBall, dist_zero_right]
    linarith [γ₀.norm_coe_le_norm t]
  have hγ₁K : γ₀ t + h t ∈ K := by
    simp only [K, Metric.mem_closedBall, dist_zero_right]
    have hle : ‖h t‖ < 1 := (h.norm_coe_le_norm t).trans_lt (lt_of_lt_of_le hh (min_le_right δ 1))
    linarith [norm_add_le (γ₀ t) (h t), γ₀.norm_coe_le_norm t]
  let S : Set E := segment ℝ (γ₀ t) (γ₀ t + h t)
  have hSconv : Convex ℝ S := convex_segment (γ₀ t) (γ₀ t + h t)
  have hSK : S ⊆ K := hKconv.segment_subset hγ₀K hγ₁K
  have hbound : ∀ u ∈ S, ‖fderiv ℝ f u - fderiv ℝ f (γ₀ t)‖ ≤ ε := by
    intro u hu
    rcases hu with ⟨a, b, ha, hb, hab, rfl⟩
    have hdu : dist (a • γ₀ t + b • (γ₀ t + h t)) (γ₀ t) < δ := by
      have heq : a • γ₀ t + b • (γ₀ t + h t) - γ₀ t = b • h t := by
        calc a • γ₀ t + b • (γ₀ t + h t) - γ₀ t
            = (a + b - 1) • γ₀ t + b • h t := by module
          _ = b • h t := by rw [hab, sub_self, zero_smul, zero_add]
      rw [dist_eq_norm, heq, norm_smul, Real.norm_of_nonneg hb]
      have hb1 : b ≤ 1 := by linarith
      have hht : ‖h t‖ < δ := (h.norm_coe_le_norm t).trans_lt (lt_of_lt_of_le hh (min_le_left δ 1))
      calc b * ‖h t‖ ≤ 1 * ‖h t‖ := mul_le_mul_of_nonneg_right hb1 (norm_nonneg _)
        _ < δ := by linarith
    have huK : a • γ₀ t + b • (γ₀ t + h t) ∈ K := hSK ⟨a, b, ha, hb, hab, rfl⟩
    rw [← dist_eq_norm]
    exact (hδ _ huK _ hγ₀K hdu).le
  have hmvt := hSconv.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := f) (f' := fderiv ℝ f) (φ := fderiv ℝ f (γ₀ t)) (C := ε)
    (fun u _ => (hf.differentiable one_ne_zero u).hasFDerivAt.hasFDerivWithinAt)
    hbound (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  have hsub : γ₀ t + h t - γ₀ t = h t := add_sub_cancel_left (γ₀ t) (h t)
  rw [hsub] at hmvt
  simpa [ContinuousMap.sub_apply, compC_apply, mulC_apply] using
    hmvt.trans (mul_le_mul_of_nonneg_left (h.norm_coe_le_norm t) hε.le)
set_option synthInstance.maxHeartbeats 80000 in
lemma contDiff_compC_nat :
    ∀ (n : ℕ) {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ (n : ℕ∞ω) f),
      ContDiff ℝ (n : ℕ∞ω) (compC f hf.continuous)
  | 0, _, _, _, _, _, _, _, f, hf => by
      change ContDiff ℝ (0 : ℕ∞ω) (compC f hf.continuous)
      rw [contDiff_zero]
      exact continuous_compC hf.continuous
  | n + 1, E, F, _, _, _, _, _, f, hf => by
      have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_cast; omega)
      have hfd_eq : fderiv ℝ (compC f hf.continuous) =
          fun γ => mulC (compC (fderiv ℝ f) (hf1.continuous_fderiv one_ne_zero) γ) := by
        funext γ
        exact (hasFDerivAt_compC hf1 γ).fderiv
      have hdiff : Differentiable ℝ (compC f hf.continuous) :=
        fun γ => (hasFDerivAt_compC hf1 γ).differentiableAt
      have hfd_cd : ContDiff ℝ (n : ℕ∞ω) (fderiv ℝ f) :=
        hf.fderiv_right (by norm_cast)
      have hih : ContDiff ℝ (n : ℕ∞ω) (compC (fderiv ℝ f) hfd_cd.continuous) :=
        contDiff_compC_nat n hfd_cd
      have hgoal : ContDiff ℝ ((n : ℕ∞ω) + 1) (compC f hf.continuous) := by
        rw [contDiff_succ_iff_fderiv]
        refine ⟨hdiff, ?_, ?_⟩
        · simp
        · rw [hfd_eq]
          have hmul_cd : ContDiff ℝ (n : ℕ∞ω) (mulC (E := E) (F := F)) :=
            ContinuousLinearMap.contDiff _
          exact hmul_cd.comp hih
      exact hgoal
lemma contDiff_compC_infty {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (compC f hf.continuous) :=
  contDiff_infty.mpr fun n => contDiff_compC_nat n (hf.of_le (WithTop.coe_le_coe.mpr le_top))
def geoRHS (g : Space → Space →L[ℝ] Space →L[ℝ] ℝ) (z : Space × Space) : Space × Space :=
  (z.2, -christoffel g z.1 z.2 z.2)
lemma contDiff_geoRHS [IsSmoothMetric g] : ContDiff ℝ ∞ (geoRHS g) := by
  unfold geoRHS
  have h2 : ContDiff ℝ ∞ (fun z : Space × Space => christoffel g z.1 z.2 z.2) := by
    unfold christoffel
    refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
    have hzi : ContDiff ℝ ∞ (fun z : Space × Space => z.2 i) :=
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp contDiff_snd
    have hzj : ContDiff ℝ ∞ (fun z : Space × Space => z.2 j) :=
      (EuclideanSpace.proj j : Space →L[ℝ] ℝ).contDiff.comp contDiff_snd
    have hG : ContDiff ℝ ∞ (fun z : Space × Space => gammaBasis g i j z.1) :=
      (contDiff_gammaBasis i j).comp contDiff_fst
    exact (hzi.mul hzj).smul hG
  exact contDiff_snd.prodMk h2.neg
lemma geoRHS_zero (p : Space) : geoRHS g (p, 0) = (0, 0) := by
  simp [geoRHS, christoffel_zero_left]
def geoLin0 : (Space × Space) →L[ℝ] (Space × Space) :=
  (ContinuousLinearMap.inl ℝ Space Space).comp (ContinuousLinearMap.snd ℝ Space Space)
@[simp] lemma geoLin0_apply (z : Space × Space) : geoLin0 z = (z.2, 0) := rfl
lemma hasFDerivAt_geoRHS_zero [IsSmoothMetric g] (p : Space) :
    HasFDerivAt (geoRHS g) geoLin0 (p, (0 : Space)) := by
  have h1 : HasFDerivAt (fun z : Space × Space => z.2)
      (ContinuousLinearMap.snd ℝ Space Space) (p, (0 : Space)) := hasFDerivAt_snd
  have h2 : HasFDerivAt (fun z : Space × Space => -christoffel g z.1 z.2 z.2)
      (0 : (Space × Space) →L[ℝ] Space) (p, (0 : Space)) := by
    suffices h : HasFDerivAt (fun z : Space × Space => christoffel g z.1 z.2 z.2)
        (0 : (Space × Space) →L[ℝ] Space) (p, (0 : Space)) by
      exact (neg_zero (G := (Space × Space) →L[ℝ] Space)) ▸ h.fun_neg
    unfold christoffel
    have hsum : HasFDerivAt
        (fun z : Space × Space =>
          ∑ i : Fin 3, ∑ j : Fin 3, (z.2 i * z.2 j) • gammaBasis g i j z.1)
        (∑ i : Fin 3, ∑ j : Fin 3, (0 : (Space × Space) →L[ℝ] Space)) (p, (0 : Space)) := by
      refine HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => ?_
      have hzi : HasFDerivAt (fun z : Space × Space => z.2 i)
          ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ Space Space))
          (p, (0 : Space)) :=
        (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp (p, (0 : Space))
          (hasFDerivAt_snd (p := (p, (0 : Space))))
      have hzj : HasFDerivAt (fun z : Space × Space => z.2 j)
          ((EuclideanSpace.proj j : Space →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ Space Space))
          (p, (0 : Space)) :=
        (EuclideanSpace.proj j : Space →L[ℝ] ℝ).hasFDerivAt.comp (p, (0 : Space))
          (hasFDerivAt_snd (p := (p, (0 : Space))))
      have hmul : HasFDerivAt (fun z : Space × Space => z.2 i * z.2 j)
          (0 : (Space × Space) →L[ℝ] ℝ) (p, (0 : Space)) := by
        have h := hzi.mul hzj
        have hzero : ((p, (0 : Space)).2 i) • ((EuclideanSpace.proj j : Space →L[ℝ] ℝ).comp
              (ContinuousLinearMap.snd ℝ Space Space)) +
            ((p, (0 : Space)).2 j) • ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp
              (ContinuousLinearMap.snd ℝ Space Space)) = (0 : (Space × Space) →L[ℝ] ℝ) := by
          simp
        exact hzero ▸ h
      have hG : HasFDerivAt (fun z : Space × Space => gammaBasis g i j z.1)
          ((fderiv ℝ (gammaBasis g i j) p).comp (ContinuousLinearMap.fst ℝ Space Space))
          (p, (0 : Space)) := by
        show HasFDerivAt (gammaBasis g i j ∘ Prod.fst) _ (p, (0 : Space))
        exact HasFDerivAt.comp (p, (0 : Space))
          ((contDiff_gammaBasis (g := g) i j).differentiable (by simp) p).hasFDerivAt
          (hasFDerivAt_fst (𝕜 := ℝ) (p := (p, (0 : Space))))
      have hsm := hmul.smul hG
      have hzero2 : ((p, (0 : Space)).2 i * (p, (0 : Space)).2 j) •
            ((fderiv ℝ (gammaBasis g i j) p).comp (ContinuousLinearMap.fst ℝ Space Space)) +
          (0 : (Space × Space) →L[ℝ] ℝ).smulRight (gammaBasis g i j (p, (0 : Space)).1) =
          (0 : (Space × Space) →L[ℝ] Space) := by
        apply ContinuousLinearMap.ext
        intro z
        simp
      exact hzero2 ▸ hsm
    simpa using hsum
  have hp := h1.prodMk h2
  have heq : (ContinuousLinearMap.snd ℝ Space Space).prod (0 : (Space × Space) →L[ℝ] Space) =
      geoLin0 := by
    apply ContinuousLinearMap.ext
    intro z
    rfl
  exact heq ▸ hp
set_option synthInstance.maxHeartbeats 80000 in
def geoK0 : C(unitInterval, Space × Space) →L[ℝ] C(unitInterval, Space × Space) :=
  intC.comp (mulC (constC geoLin0))
set_option synthInstance.maxHeartbeats 80000 in
lemma geoK0_comp_geoK0 : geoK0.comp geoK0 = 0 := by
  have h1 : ∀ η : C(unitInterval, Space × Space),
      (fun s : ℝ => extIcc (mulC (constC geoLin0) (intC (mulC (constC geoLin0) η))) s) =
      fun _ => (0 : Space × Space) := by
    intro η
    funext s
    have hint : IntervalIntegrable (extIcc (mulC (constC geoLin0) η)) volume 0
        (Set.projIcc 0 1 zero_le_one s : ℝ) :=
      (continuous_extIcc (mulC (constC geoLin0) η)).intervalIntegrable 0 _
    have hsnd := snd_intervalIntegral hint
    have h2 : (fun u : ℝ => (extIcc (mulC (constC geoLin0) η) u).2) = fun _ => (0 : Space) := by
      funext u; simp [extIcc, mulC_apply, constC_apply, geoLin0_apply]
    rw [h2, intervalIntegral.integral_zero] at hsnd
    rw [extIcc, mulC_apply, constC_apply, geoLin0_apply, intC_apply]
    exact Prod.ext hsnd rfl
  ext η t
  · simp only [ContinuousLinearMap.comp_apply, zero_apply, geoK0, intC_apply,
      ContinuousMap.zero_apply]
    rw [h1 η, intervalIntegral.integral_zero]
  · simp only [ContinuousLinearMap.comp_apply, zero_apply, geoK0, intC_apply,
      ContinuousMap.zero_apply]
    rw [h1 η, intervalIntegral.integral_zero]
def geoDPsiEquiv :
    ((Space × Space) × C(unitInterval, Space × Space)) ≃L[ℝ]
      ((Space × Space) × C(unitInterval, Space × Space)) :=
  { toFun := fun q => (q.1, q.2 - constC q.1 - geoK0 q.2)
    invFun := fun q => (q.1, (q.2 + constC q.1) + geoK0 (q.2 + constC q.1))
    map_add' := fun a b => by
      ext1
      · rfl
      · simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
    map_smul' := fun c a => by
      ext1
      · rfl
      · simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, map_smul, smul_sub]
    left_inv := fun ⟨z, γ⟩ => by
      ext1
      · rfl
      · have hK2 : geoK0 (geoK0 γ) = 0 := congrArg (fun L => L γ) geoK0_comp_geoK0
        have h1 : γ - constC z - geoK0 γ + constC z = γ - geoK0 γ := by abel
        change (γ - constC z - geoK0 γ + constC z) + geoK0 (γ - constC z - geoK0 γ + constC z) = γ
        rw [h1, map_sub, hK2, sub_zero]
        abel
    right_inv := fun ⟨z, w⟩ => by
      ext1
      · rfl
      · have hK2 : geoK0 (geoK0 (w + constC z)) = 0 :=
          congrArg (fun L => L (w + constC z)) geoK0_comp_geoK0
        have h1 : geoK0 ((w + constC z) + geoK0 (w + constC z)) = geoK0 (w + constC z) := by
          rw [map_add, hK2, add_zero]
        change (w + constC z + geoK0 (w + constC z)) - constC z -
            geoK0 ((w + constC z) + geoK0 (w + constC z)) = w
        rw [h1]
        abel
    continuous_toFun := by
      have h1 : Continuous (fun q : (Space × Space) × C(unitInterval, Space × Space) => q.1) :=
        continuous_fst
      have h2 : Continuous (fun q : (Space × Space) × C(unitInterval, Space × Space) =>
          q.2 - constC q.1 - geoK0 q.2) :=
        (continuous_snd.sub (constC.continuous.comp continuous_fst)).sub
          (geoK0.continuous.comp continuous_snd)
      exact h1.prodMk h2
    continuous_invFun := by
      have h1 : Continuous (fun q : (Space × Space) × C(unitInterval, Space × Space) => q.1) :=
        continuous_fst
      have hs : Continuous (fun q : (Space × Space) × C(unitInterval, Space × Space) =>
          q.2 + constC q.1) :=
        continuous_snd.add (constC.continuous.comp continuous_fst)
      exact h1.prodMk (hs.add (geoK0.continuous.comp hs)) }
def geoPsi (g : Space → Space →L[ℝ] Space →L[ℝ] ℝ) [IsSmoothMetric g]
    (q : (Space × Space) × C(unitInterval, Space × Space)) :
    (Space × Space) × C(unitInterval, Space × Space) :=
  (q.1, q.2 - constC q.1 - intC (compC (geoRHS g) (contDiff_geoRHS (g := g)).continuous q.2))
lemma contDiff_geoPsi [IsSmoothMetric g] : ContDiff ℝ ∞ (geoPsi g) := by
  unfold geoPsi
  have hc1 : ContDiff ℝ ∞ (compC (geoRHS g) (contDiff_geoRHS (g := g)).continuous) :=
    contDiff_compC_infty (contDiff_geoRHS (g := g))
  have hc2 : ContDiff ℝ ∞
      (fun q : (Space × Space) × C(unitInterval, Space × Space) =>
        compC (geoRHS g) (contDiff_geoRHS (g := g)).continuous q.2) :=
    hc1.comp contDiff_snd
  have hcomp : ContDiff ℝ ∞
      (fun q : (Space × Space) × C(unitInterval, Space × Space) =>
        intC (compC (geoRHS g) (contDiff_geoRHS (g := g)).continuous q.2)) :=
    (intC (E := Space × Space)).contDiff.comp hc2
  have hconst : ContDiff ℝ ∞
      (fun q : (Space × Space) × C(unitInterval, Space × Space) => constC q.1) :=
    (constC (E := Space × Space)).contDiff.comp contDiff_fst
  have hlin : ContDiff ℝ ∞
      (fun q : (Space × Space) × C(unitInterval, Space × Space) => q.2 - constC q.1) :=
    contDiff_snd.sub hconst
  exact contDiff_fst.prodMk (hlin.sub hcomp)
lemma geoPsi_base [IsSmoothMetric g] (p₀ : Space) :
    geoPsi g ((p₀, 0), constC (p₀, 0)) = ((p₀, 0), 0) := by
  ext1
  · rfl
  · ext t
    · simp only [geoPsi, sub_self, zero_sub, ContinuousMap.neg_apply, intC_apply,
        ContinuousMap.zero_apply]
      have h0 : (fun s : ℝ => extIcc (compC (geoRHS g) (contDiff_geoRHS (g := g)).continuous
          (constC (p₀, 0))) s) = fun _ => (0 : Space × Space) := by
        funext s
        simp [extIcc, compC_apply, constC_apply, geoRHS_zero]
      rw [h0, intervalIntegral.integral_zero, neg_zero]
    · simp only [geoPsi, sub_self, zero_sub, ContinuousMap.neg_apply, intC_apply,
        ContinuousMap.zero_apply]
      have h0 : (fun s : ℝ => extIcc (compC (geoRHS g) (contDiff_geoRHS (g := g)).continuous
          (constC (p₀, 0))) s) = fun _ => (0 : Space × Space) := by
        funext s
        simp [extIcc, compC_apply, constC_apply, geoRHS_zero]
      rw [h0, intervalIntegral.integral_zero, neg_zero]
set_option synthInstance.maxHeartbeats 80000 in
lemma hasFDerivAt_geoPsi_base [IsSmoothMetric g] (p₀ : Space) :
    HasFDerivAt (geoPsi g) (geoDPsiEquiv : _ →L[ℝ] _)
      ((p₀, (0 : Space)), constC (p₀, (0 : Space))) := by
  let a₀ : (Space × Space) × C(unitInterval, Space × Space) :=
    ((p₀, (0 : Space)), constC (p₀, (0 : Space)))
  have h1 : HasFDerivAt
      (fun q : (Space × Space) × C(unitInterval, Space × Space) => q.1)
      (ContinuousLinearMap.fst ℝ (Space × Space) (C(unitInterval, Space × Space)))
      a₀ := hasFDerivAt_fst
  have hcomp : HasFDerivAt
      (compC (geoRHS g) (contDiff_geoRHS (g := g)).continuous)
      (mulC (constC geoLin0)) (constC (p₀, (0 : Space))) := by
    have hc := hasFDerivAt_compC ((contDiff_geoRHS (g := g)).of_le (by simp))
      (constC (p₀, (0 : Space)))
    have heq : compC (fderiv ℝ (geoRHS g))
        (((contDiff_geoRHS (g := g)).of_le (by simp)).continuous_fderiv one_ne_zero)
        (constC (p₀, (0 : Space))) = constC geoLin0 := by
      apply ContinuousMap.ext
      intro t
      simp only [compC_apply, constC_apply]
      exact (hasFDerivAt_geoRHS_zero (g := g) p₀).fderiv
    rw [heq] at hc
    exact hc
  have h3a : HasFDerivAt
      (fun q : (Space × Space) × C(unitInterval, Space × Space) =>
        compC (geoRHS g) (contDiff_geoRHS (g := g)).continuous q.2)
      ((mulC (constC geoLin0)).comp
        (ContinuousLinearMap.snd ℝ (Space × Space) (C(unitInterval, Space × Space))))
      a₀ := by
    show HasFDerivAt (compC (geoRHS g) (contDiff_geoRHS (g := g)).continuous ∘ Prod.snd) _ a₀
    exact HasFDerivAt.comp a₀ hcomp (hasFDerivAt_snd (𝕜 := ℝ) (p := a₀))
  have h3 : HasFDerivAt
      (fun q : (Space × Space) × C(unitInterval, Space × Space) =>
        intC (compC (geoRHS g) (contDiff_geoRHS (g := g)).continuous q.2))
      (geoK0.comp (ContinuousLinearMap.snd ℝ (Space × Space) (C(unitInterval, Space × Space))))
      a₀ :=
    (intC (E := Space × Space)).hasFDerivAt.comp a₀ h3a
  have h2 : HasFDerivAt
      (fun q : (Space × Space) × C(unitInterval, Space × Space) =>
        q.2 - constC q.1 - intC (compC (geoRHS g) (contDiff_geoRHS (g := g)).continuous q.2))
      ((ContinuousLinearMap.snd ℝ (Space × Space) _ -
        (constC (E := Space × Space)).comp (ContinuousLinearMap.fst ℝ (Space × Space) _)) -
        geoK0.comp (ContinuousLinearMap.snd ℝ (Space × Space) _))
      a₀ :=
    ((hasFDerivAt_snd (p := a₀)).sub
      ((constC (E := Space × Space)).hasFDerivAt.comp a₀ (hasFDerivAt_fst (p := a₀)))).sub h3
  have hp := h1.prodMk h2
  have heq : (ContinuousLinearMap.fst ℝ (Space × Space) (C(unitInterval, Space × Space))).prod
      ((ContinuousLinearMap.snd ℝ (Space × Space) _ -
        (constC (E := Space × Space)).comp (ContinuousLinearMap.fst ℝ (Space × Space) _)) -
        geoK0.comp (ContinuousLinearMap.snd ℝ (Space × Space) _)) =
      (geoDPsiEquiv : _ →L[ℝ] _) := by
    apply ContinuousLinearMap.ext
    rintro ⟨z, γ⟩
    rfl
  exact heq ▸ hp
def geoFlowHomeo (g : Space → Space →L[ℝ] Space →L[ℝ] ℝ) [IsSmoothMetric g] (p₀ : Space) :
    OpenPartialHomeomorph
      ((Space × Space) × C(unitInterval, Space × Space))
      ((Space × Space) × C(unitInterval, Space × Space)) :=
  (contDiff_geoPsi (g := g)).contDiffAt.toOpenPartialHomeomorph (geoPsi g)
    (hasFDerivAt_geoPsi_base p₀) (by simp)
def geoFlow (g : Space → Space →L[ℝ] Space →L[ℝ] ℝ) [IsSmoothMetric g] (p₀ : Space)
    (z : Space × Space) : C(unitInterval, Space × Space) :=
  ((geoFlowHomeo g p₀).symm (z, 0)).2
def geoExp (g : Space → Space →L[ℝ] Space →L[ℝ] ℝ) [IsSmoothMetric g] (p₀ : Space)
    (p v : Space) : Space :=
  (geoFlow g p₀ (p, v) 1).1
lemma contDiffAt_geoFlow [IsSmoothMetric g] (p₀ : Space) :
    ContDiffAt ℝ ∞ (geoFlow g p₀) (p₀, (0 : Space)) := by
  have hsymm : ContDiffAt ℝ ∞ (geoFlowHomeo g p₀).symm ((p₀, (0 : Space)), 0) := by
    have hinv := (contDiff_geoPsi (g := g)).contDiffAt.to_localInverse
      (hasFDerivAt_geoPsi_base p₀) (by simp)
    rw [geoPsi_base p₀] at hinv
    exact hinv
  have hzero : ContDiffAt ℝ ∞
      (fun z : Space × Space => (z, (0 : C(unitInterval, Space × Space)))) (p₀, (0 : Space)) :=
    contDiffAt_id.prodMk contDiffAt_const
  exact contDiffAt_snd.comp (p₀, (0 : Space)) (hsymm.comp (p₀, (0 : Space)) hzero)
lemma contDiffAt_geoExp [IsSmoothMetric g] (p₀ : Space) :
    ContDiffAt ℝ ∞ (fun z : Space × Space => geoExp g p₀ z.1 z.2) (p₀, (0 : Space)) := by
  have h1 : ContDiffAt ℝ ∞
      ((evalC (E := Space × Space) (1 : unitInterval)) ∘ (geoFlow g p₀)) (p₀, (0 : Space)) :=
    (evalC (E := Space × Space) (1 : unitInterval)).contDiff.contDiffAt.comp
      (p₀, (0 : Space)) (contDiffAt_geoFlow (g := g) p₀)
  exact contDiffAt_fst.comp (p₀, (0 : Space)) h1
lemma geoFlow_base [IsSmoothMetric g] (p₀ : Space) :
    geoFlow g p₀ (p₀, (0 : Space)) = constC (p₀, (0 : Space)) := by
  have hmem : ((p₀, (0 : Space)), constC (p₀, (0 : Space))) ∈ (geoFlowHomeo g p₀).source :=
    ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _
  have hli := (geoFlowHomeo g p₀).left_inv hmem
  have hcoe : (geoFlowHomeo g p₀) ((p₀, (0 : Space)), constC (p₀, (0 : Space))) =
      ((p₀, (0 : Space)), 0) :=
    geoPsi_base p₀
  rw [hcoe] at hli
  exact congrArg Prod.snd hli
lemma exists_geoExp_nhds [IsSmoothMetric g] (p₀ : Space) :
    ∃ r > 0,
      ContDiffOn ℝ 4 (fun z : Space × Space => geoExp g p₀ z.1 z.2)
        (Metric.ball p₀ r ×ˢ Metric.ball (0 : Space) r) ∧
      (∀ p ∈ Metric.ball p₀ r, geoExp g p₀ p 0 = p) ∧
      (∀ p ∈ Metric.ball p₀ r, ∀ v ∈ Metric.ball (0 : Space) r, ∀ s ∈ Icc (0 : ℝ) 1,
        geoExp g p₀ p (s • v) = (geoFlow g p₀ (p, v) (Set.projIcc 0 1 zero_le_one s)).1) ∧
      (∀ p ∈ Metric.ball p₀ r, ∀ v ∈ Metric.ball (0 : Space) (r / 2),
        deriv (fun s : ℝ => geoExp g p₀ p (s • v)) 0 = v ∧
        ∀ s ∈ Ioo (-1 : ℝ) 2,
          covDeriv g (fun s' : ℝ => geoExp g p₀ p (s' • v))
            (fun s' : ℝ => deriv (fun s'' : ℝ => geoExp g p₀ p (s'' • v)) s') s = 0) := by
  let e := geoFlowHomeo g p₀
  let a₀ : (Space × Space) × C(unitInterval, Space × Space) :=
    ((p₀, (0 : Space)), constC (p₀, (0 : Space)))
  have ha₀_src : a₀ ∈ e.source := ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _
  have ha₀_tgt : ((p₀, (0 : Space)), (0 : C(unitInterval, Space × Space))) ∈ e.target := by
    have h1 := ContDiffAt.image_mem_toOpenPartialHomeomorph_target
      ((contDiff_geoPsi (g := g)).contDiffAt) (hasFDerivAt_geoPsi_base p₀) (by simp)
    rw [geoPsi_base (g := g) p₀] at h1
    exact h1
  obtain ⟨η, hηpos, hηball⟩ := Metric.isOpen_iff.mp e.open_source a₀ ha₀_src
  obtain ⟨δt, hδtpos, hδtball⟩ := Metric.isOpen_iff.mp e.open_target
    ((p₀, (0 : Space)), (0 : C(unitInterval, Space × Space))) ha₀_tgt
  have hcd4 : ContDiffAt ℝ 4 (fun z : Space × Space => geoExp g p₀ z.1 z.2) (p₀, (0 : Space)) :=
    (contDiffAt_geoExp p₀).of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨u₄, hu₄mem, hu₄⟩ := (hcd4.eventually (by simp)).exists_mem
  obtain ⟨δ₄, hδ₄pos, hδ₄ball⟩ := Metric.mem_nhds_iff.mp hu₄mem
  have hcont_flow : ContinuousAt (geoFlow g p₀) (p₀, (0 : Space)) :=
    (contDiffAt_geoFlow p₀).continuousAt
  obtain ⟨δf, hδfpos, hδf⟩ := Metric.continuousAt_iff.mp hcont_flow η hηpos
  let r : ℝ := min (min η δt) (min δ₄ δf)
  have hrpos : 0 < r := lt_min (lt_min hηpos hδtpos) (lt_min hδ₄pos hδfpos)
  have hmem_tgt : ∀ p ∈ Metric.ball p₀ r, ∀ v ∈ Metric.ball (0 : Space) r,
      ((p, v), (0 : C(unitInterval, Space × Space))) ∈ e.target := by
    intro p hp v hv
    apply hδtball
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Prod.dist_eq]
    have h1 : dist p p₀ < δt :=
      (Metric.mem_ball.mp hp).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have h2 : dist v 0 < δt :=
      (Metric.mem_ball.mp hv).trans_le ((min_le_left _ _).trans (min_le_right _ _))
    exact max_lt h1 h2
  have hflow_sol : ∀ p ∈ Metric.ball p₀ r, ∀ v ∈ Metric.ball (0 : Space) r,
      ((p, v), geoFlow g p₀ (p, v)) ∈ e.source ∧
      geoPsi g ((p, v), geoFlow g p₀ (p, v)) = ((p, v), 0) := by
    intro p hp v hv
    have ht := hmem_tgt p hp v hv
    have hsrc : e.symm ((p, v), 0) ∈ e.source := e.map_target ht
    have hri : geoPsi g (e.symm ((p, v), 0)) = ((p, v), 0) := e.right_inv ht
    have hfst : (e.symm ((p, v), 0)).1 = (p, v) := congrArg Prod.fst hri
    have heq : e.symm ((p, v), 0) = ((p, v), geoFlow g p₀ (p, v)) := by
      ext1
      · exact hfst
      · rfl
    exact ⟨heq ▸ hsrc, heq ▸ hri⟩
  have hflow_int : ∀ p ∈ Metric.ball p₀ r, ∀ v ∈ Metric.ball (0 : Space) r,
      ∀ t : unitInterval,
        geoFlow g p₀ (p, v) t =
          (p, v) + ∫ s in (0 : ℝ)..(t : ℝ),
            geoRHS g (extIcc (geoFlow g p₀ (p, v)) s) := by
    intro p hp v hv t
    have hsol := (hflow_sol p hp v hv).2
    have hsnd := congrArg (fun q => q.2 t) hsol
    simp only [geoPsi, ContinuousMap.sub_apply, constC_apply, intC_apply,
      ContinuousMap.zero_apply] at hsnd
    have hext : (fun s => extIcc (compC (geoRHS g) (contDiff_geoRHS (g := g)).continuous
        (geoFlow g p₀ (p, v))) s) = fun s => geoRHS g (extIcc (geoFlow g p₀ (p, v)) s) := rfl
    rw [hext] at hsnd
    exact eq_of_sub_eq_zero (by simpa [sub_sub] using hsnd)
  have hhom : ∀ p ∈ Metric.ball p₀ r, ∀ v ∈ Metric.ball (0 : Space) r, ∀ s ∈ Icc (0 : ℝ) 1,
      geoExp g p₀ p (s • v) = (geoFlow g p₀ (p, v) (Set.projIcc 0 1 zero_le_one s)).1 := by
    intro p hp v hv s hs
    have hsv : s • v ∈ Metric.ball (0 : Space) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs.1]
      have hv' : ‖v‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hv
      calc s * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
        _ < r := by linarith
    let γ := geoFlow g p₀ (p, v)
    have hγs_cont : Continuous (fun t : unitInterval =>
        ((γ (Set.projIcc 0 1 zero_le_one (s * (t : ℝ)))).1,
         s • (γ (Set.projIcc 0 1 zero_le_one (s * (t : ℝ)))).2)) := by
      have harg : Continuous (fun t : unitInterval =>
          γ (Set.projIcc 0 1 zero_le_one (s * (t : ℝ)))) :=
        γ.continuous.comp (continuous_projIcc.comp (continuous_const.mul continuous_subtype_val))
      exact (continuous_fst.comp harg).prodMk ((continuous_snd.comp harg).const_smul s)
    let γs : C(unitInterval, Space × Space) := ⟨_, hγs_cont⟩
    have hγs_src : ((p, s • v), γs) ∈ e.source := by
      apply hηball
      rw [Metric.mem_ball, Prod.dist_eq]
      refine max_lt ?_ ?_
      · rw [Prod.dist_eq]
        exact max_lt
          ((Metric.mem_ball.mp hp).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
          ((Metric.mem_ball.mp hsv).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      · have hγ_dist : dist γ (constC (p₀, (0 : Space))) < η := by
          have hdz : dist (p, v) (p₀, (0 : Space)) < δf := by
            rw [Prod.dist_eq]
            exact max_lt
              ((Metric.mem_ball.mp hp).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
              ((Metric.mem_ball.mp hv).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
          simpa [γ, geoFlow_base p₀] using hδf hdz
        have hle : dist γs (constC (p₀, (0 : Space))) ≤ dist γ (constC (p₀, (0 : Space))) := by
          rw [ContinuousMap.dist_le dist_nonneg]
          intro t
          let u := Set.projIcc 0 1 zero_le_one (s * (t : ℝ))
          have hu : dist (γ u) (p₀, (0 : Space)) ≤ dist γ (constC (p₀, (0 : Space))) := by
            rw [dist_eq_norm, dist_eq_norm]
            exact (γ - constC (p₀, (0 : Space))).norm_coe_le_norm u
          rw [constC_apply, Prod.dist_eq]
          refine max_le ?_ ?_
          · exact (le_max_left _ _).trans hu
          · have h2 : dist (s • (γ u).2) 0 ≤ dist (γ u).2 0 := by
              rw [dist_zero_right, dist_zero_right, norm_smul, Real.norm_of_nonneg hs.1]
              calc s * ‖(γ u).2‖ ≤ 1 * ‖(γ u).2‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
                _ = ‖(γ u).2‖ := one_mul _
            exact h2.trans ((le_max_right _ _).trans hu)
        exact hle.trans_lt hγ_dist
    have hγs_sol : geoPsi g ((p, s • v), γs) = ((p, s • v), 0) := by
      ext1
      · rfl
      · ext t
        · simp only [geoPsi, ContinuousMap.sub_apply, constC_apply, intC_apply,
            ContinuousMap.zero_apply]
          have hst_mem : s * (t : ℝ) ∈ Icc (0 : ℝ) 1 :=
            ⟨mul_nonneg hs.1 t.2.1, mul_le_one₀ hs.2 t.2.1 t.2.2⟩
          let u : unitInterval := Set.projIcc 0 1 zero_le_one (s * (t : ℝ))
          have hu_val : (u : ℝ) = s * (t : ℝ) := by
            simp [u, Set.projIcc_of_mem zero_le_one hst_mem]
          have hγu := hflow_int p hp v hv u
          have hint_s := (continuous_extIcc (compC (geoRHS g) (contDiff_geoRHS (g := g)).continuous γs)).intervalIntegrable (μ := volume) 0 (t : ℝ)
          have hint_u := ((contDiff_geoRHS (g := g)).continuous.comp (continuous_extIcc γ)).intervalIntegrable (μ := volume) 0 (u : ℝ)
          have hfst_int : ∫ τ in (0 : ℝ)..(t : ℝ),
              (extIcc (compC (geoRHS g) (contDiff_geoRHS (g := g)).continuous γs) τ).1 =
              (γ u).1 - p := by
            have hcongr : ∀ τ ∈ Set.uIcc (0 : ℝ) (t : ℝ),
                (extIcc (compC (geoRHS g) (contDiff_geoRHS (g := g)).continuous γs) τ).1 =
                s • (extIcc γ (s * τ)).2 := by
              intro τ hτ
              rw [Set.uIcc_of_le t.2.1] at hτ
              have hτ_unit : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, hτ.2.trans t.2.2⟩
              have hτ1 : Set.projIcc 0 1 zero_le_one τ = ⟨τ, hτ_unit⟩ :=
                Set.projIcc_of_mem zero_le_one hτ_unit
              simp [extIcc, compC_apply, geoRHS, γs, hτ1]
            rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_smul,
              intervalIntegral.smul_integral_comp_mul_left (fun y => (extIcc γ y).2),
              mul_zero, ← hu_val]
            have h1 := congrArg Prod.fst hγu
            rw [Prod.fst_add] at h1
            change (γ u).1 = p + (∫ x in (0 : ℝ)..(u : ℝ), (geoRHS g ∘ extIcc γ) x).1 at h1
            rw [fst_intervalIntegral hint_u] at h1
            have h1' : (γ u).1 = p + ∫ x in (0 : ℝ)..(u : ℝ), (extIcc γ x).2 := by
              simpa [geoRHS] using h1
            exact eq_sub_of_add_eq' h1'.symm
          have hgoal : (γs t).1 - p - (∫ τ in (0 : ℝ)..(t : ℝ),
              extIcc (compC (geoRHS g) (contDiff_geoRHS (g := g)).continuous γs) τ).1 = 0 := by
            rw [fst_intervalIntegral hint_s, hfst_int]
            change (γ u).1 - p - ((γ u).1 - p) = 0
            abel
          simpa using congrArg (fun x : Space => x _) hgoal
        · simp only [geoPsi, ContinuousMap.sub_apply, constC_apply, intC_apply,
            ContinuousMap.zero_apply]
          have hst_mem : s * (t : ℝ) ∈ Icc (0 : ℝ) 1 :=
            ⟨mul_nonneg hs.1 t.2.1, mul_le_one₀ hs.2 t.2.1 t.2.2⟩
          let u : unitInterval := Set.projIcc 0 1 zero_le_one (s * (t : ℝ))
          have hu_val : (u : ℝ) = s * (t : ℝ) := by
            simp [u, Set.projIcc_of_mem zero_le_one hst_mem]
          have hγu := hflow_int p hp v hv u
          have hint_s := (continuous_extIcc (compC (geoRHS g) (contDiff_geoRHS (g := g)).continuous γs)).intervalIntegrable (μ := volume) 0 (t : ℝ)
          have hint_u := ((contDiff_geoRHS (g := g)).continuous.comp (continuous_extIcc γ)).intervalIntegrable (μ := volume) 0 (u : ℝ)
          have hsnd_int : ∫ τ in (0 : ℝ)..(t : ℝ),
              (extIcc (compC (geoRHS g) (contDiff_geoRHS (g := g)).continuous γs) τ).2 =
              s • (γ u).2 - s • v := by
            have hcongr : ∀ τ ∈ Set.uIcc (0 : ℝ) (t : ℝ),
                (extIcc (compC (geoRHS g) (contDiff_geoRHS (g := g)).continuous γs) τ).2 =
                s • (s • (-christoffel g (extIcc γ (s * τ)).1 (extIcc γ (s * τ)).2
                  (extIcc γ (s * τ)).2)) := by
              intro τ hτ
              rw [Set.uIcc_of_le t.2.1] at hτ
              have hτ_unit : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, hτ.2.trans t.2.2⟩
              have hτ1 : Set.projIcc 0 1 zero_le_one τ = ⟨τ, hτ_unit⟩ :=
                Set.projIcc_of_mem zero_le_one hτ_unit
              simp [extIcc, compC_apply, geoRHS, γs, hτ1, christoffel_smul_left,
                christoffel_smul_right, smul_neg]
            rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_smul,
              intervalIntegral.integral_smul,
              intervalIntegral.smul_integral_comp_mul_left
                (fun y => -christoffel g (extIcc γ y).1 (extIcc γ y).2 (extIcc γ y).2),
              mul_zero, ← hu_val]
            have h2 := congrArg Prod.snd hγu
            rw [Prod.snd_add] at h2
            change (γ u).2 = v + (∫ x in (0 : ℝ)..(u : ℝ), (geoRHS g ∘ extIcc γ) x).2 at h2
            rw [snd_intervalIntegral hint_u] at h2
            have h2' : (γ u).2 = v + ∫ x in (0 : ℝ)..(u : ℝ),
                -christoffel g (extIcc γ x).1 (extIcc γ x).2 (extIcc γ x).2 := by
              simpa [geoRHS] using h2
            rw [← smul_sub]
            congr 1
            exact eq_sub_of_add_eq' h2'.symm
          have hgoal : (γs t).2 - s • v - (∫ τ in (0 : ℝ)..(t : ℝ),
              extIcc (compC (geoRHS g) (contDiff_geoRHS (g := g)).continuous γs) τ).2 = 0 := by
            rw [snd_intervalIntegral hint_s, hsnd_int]
            change s • (γ u).2 - s • v - (s • (γ u).2 - s • v) = 0
            abel
          simpa using congrArg (fun x : Space => x _) hgoal
    have hsol_sv := hflow_sol p hp (s • v) hsv
    have hinj := e.injOn hγs_src hsol_sv.1 (hγs_sol.trans hsol_sv.2.symm)
    have hγ_eq : γs = geoFlow g p₀ (p, s • v) := congrArg Prod.snd hinj
    have hev1 := congrArg (fun f : C(unitInterval, Space × Space) => (f 1).1) hγ_eq
    simpa [geoExp, γs, γ] using hev1.symm
  refine ⟨r, hrpos, ?_, ?_, hhom, ?_⟩
  · intro z hz
    have hz4 : z ∈ Metric.ball (p₀, (0 : Space)) δ₄ := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt
        ((Metric.mem_ball.mp hz.1).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
        ((Metric.mem_ball.mp hz.2).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    exact (hu₄ z (hδ₄ball hz4)).contDiffWithinAt
  · intro p hp
    have h0 := hhom p hp 0 (Metric.mem_ball_self hrpos) 0 ⟨le_rfl, zero_le_one⟩
    have h0' := hflow_int p hp 0 (Metric.mem_ball_self hrpos) 0
    have hproj : Set.projIcc 0 1 zero_le_one (0 : ℝ) = (0 : unitInterval) := by
      ext; simp
    rw [zero_smul, hproj] at h0
    rw [h0]
    have hfst := congrArg Prod.fst h0'
    simpa using hfst
  · intro p hp v hv
    have hv_norm : ‖v‖ < r / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hv
    have h2v : (2 : ℝ) • v ∈ Metric.ball (0 : Space) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
      linarith
    have hnv : -v ∈ Metric.ball (0 : Space) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_neg]
      linarith
    let c : ℝ → Space := fun s => geoExp g p₀ p (s • v)
    have hc_cd : ∀ s ∈ Ioo (-1 : ℝ) 2, ContDiffAt ℝ 4 c s := by
      intro s hs
      have hsv : s • v ∈ Metric.ball (0 : Space) r := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
        have habs : |s| < 2 := abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩
        calc |s| * ‖v‖ ≤ 2 * ‖v‖ := mul_le_mul_of_nonneg_right habs.le (norm_nonneg _)
          _ < r := by linarith
      have hpair_mem : (p, s • v) ∈ Metric.ball (p₀, (0 : Space)) δ₄ := by
        rw [Metric.mem_ball, Prod.dist_eq]
        exact max_lt
          ((Metric.mem_ball.mp hp).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
          ((Metric.mem_ball.mp hsv).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      have harg : ContDiffAt ℝ 4 (fun s' : ℝ => (p, s' • v)) s :=
        (contDiffAt_const (c := p)).prodMk (contDiffAt_id.smul (contDiffAt_const (c := v)))
      have hcomp : ContDiffAt ℝ 4 ((fun z : Space × Space => geoExp g p₀ z.1 z.2) ∘
          fun s' : ℝ => (p, s' • v)) s :=
        (hu₄ (p, s • v) (hδ₄ball hpair_mem)).comp s harg
      exact hcomp
    let γpos := geoFlow g p₀ (p, (2 : ℝ) • v)
    have hpos_eq : ∀ s ∈ Ioo (0 : ℝ) 2, c s = (extIcc γpos (s / 2)).1 := by
      intro s hs
      have hs2 : s / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hsmul : s • v = (s / 2) • ((2 : ℝ) • v) := by
        rw [smul_smul]; congr 1; ring
      simpa [c, extIcc, γpos, hsmul] using hhom p hp ((2 : ℝ) • v) h2v (s / 2) hs2
    have hpos_d1 : ∀ s ∈ Ioo (0 : ℝ) 2,
        HasDerivAt c ((1 / 2 : ℝ) • (extIcc γpos (s / 2)).2) s := by
      intro s hs
      have hev : c =ᶠ[𝓝 s] fun s' => p + ∫ u in (0 : ℝ)..(s' / 2), (extIcc γpos u).2 := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with s' hs'
        rw [hpos_eq s' hs']
        have hs'2 : s' / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
        let u : unitInterval := Set.projIcc 0 1 zero_le_one (s' / 2)
        have hu_val : (u : ℝ) = s' / 2 := by simp [u, Set.projIcc_of_mem zero_le_one hs'2]
        have hint_u := ((contDiff_geoRHS (g := g)).continuous.comp (continuous_extIcc γpos)).intervalIntegrable (μ := volume) 0 (u : ℝ)
        have h1 := congrArg Prod.fst (hflow_int p hp ((2 : ℝ) • v) h2v u)
        rw [Prod.fst_add] at h1
        change (γpos u).1 = p + (∫ τ in (0 : ℝ)..(u : ℝ), (geoRHS g ∘ extIcc γpos) τ).1 at h1
        rw [fst_intervalIntegral hint_u, hu_val] at h1
        simpa [extIcc, γpos, u, geoRHS] using h1
      have hdiv : HasDerivAt (fun s' : ℝ => s' / 2) (1 / 2) s := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const (2 : ℝ)⁻¹
      have hcont2 : Continuous (fun u : ℝ => (extIcc γpos u).2) :=
        continuous_snd.comp (continuous_extIcc γpos)
      have hint : HasDerivAt (fun u : ℝ => ∫ τ in (0 : ℝ)..u, (extIcc γpos τ).2)
          (extIcc γpos (s / 2)).2 (s / 2) :=
        intervalIntegral.integral_hasDerivAt_right
          (hcont2.intervalIntegrable 0 (s / 2))
          (hcont2.stronglyMeasurableAtFilter volume (𝓝 (s / 2)))
          hcont2.continuousAt
      have hcomp := (hint.scomp s hdiv).const_add p
      exact hcomp.congr_of_eventuallyEq hev
    have hpos_ode : ∀ s ∈ Ioo (0 : ℝ) 2, covDeriv g c (deriv c) s = 0 := by
      intro s hs
      have hev_d : deriv c =ᶠ[𝓝 s] fun s' => (1 / 2 : ℝ) • (extIcc γpos (s' / 2)).2 := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with s' hs'
        exact (hpos_d1 s' hs').deriv
      have hev_d2 : deriv c =ᶠ[𝓝 s] fun s' =>
          v + (1 / 2 : ℝ) • ∫ u in (0 : ℝ)..(s' / 2),
            -christoffel g (extIcc γpos u).1 (extIcc γpos u).2 (extIcc γpos u).2 := by
        filter_upwards [hev_d, Ioo_mem_nhds hs.1 hs.2] with s' hds' hs'
        rw [hds']
        have hs'2 : s' / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
        let u : unitInterval := Set.projIcc 0 1 zero_le_one (s' / 2)
        have hu_val : (u : ℝ) = s' / 2 := by simp [u, Set.projIcc_of_mem zero_le_one hs'2]
        have hint_u := ((contDiff_geoRHS (g := g)).continuous.comp (continuous_extIcc γpos)).intervalIntegrable (μ := volume) 0 (u : ℝ)
        have h2 := congrArg Prod.snd (hflow_int p hp ((2 : ℝ) • v) h2v u)
        rw [Prod.snd_add] at h2
        change (γpos u).2 = (2 : ℝ) • v + (∫ τ in (0 : ℝ)..(u : ℝ), (geoRHS g ∘ extIcc γpos) τ).2 at h2
        rw [snd_intervalIntegral hint_u, hu_val] at h2
        have h2' : (extIcc γpos (s' / 2)).2 =
            (2 : ℝ) • v + ∫ τ in (0 : ℝ)..(s' / 2),
              -christoffel g (extIcc γpos τ).1 (extIcc γpos τ).2 (extIcc γpos τ).2 := by
          simpa [extIcc, γpos, u, geoRHS] using h2
        rw [h2', smul_add, smul_smul]
        norm_num
      have hdiv : HasDerivAt (fun s' : ℝ => s' / 2) (1 / 2) s := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const (2 : ℝ)⁻¹
      have hcont_rhs : Continuous (fun u : ℝ =>
          -christoffel g (extIcc γpos u).1 (extIcc γpos u).2 (extIcc γpos u).2) :=
        ((contDiff_christoffel_uncurry (g := g)).continuous.comp
          ((continuous_fst.comp (continuous_extIcc γpos)).prodMk
            ((continuous_snd.comp (continuous_extIcc γpos)).prodMk
              (continuous_snd.comp (continuous_extIcc γpos))))).neg
      have hint : HasDerivAt
          (fun u : ℝ => ∫ τ in (0 : ℝ)..u,
            -christoffel g (extIcc γpos τ).1 (extIcc γpos τ).2 (extIcc γpos τ).2)
          (-christoffel g (extIcc γpos (s / 2)).1 (extIcc γpos (s / 2)).2 (extIcc γpos (s / 2)).2)
          (s / 2) :=
        intervalIntegral.integral_hasDerivAt_right
          (hcont_rhs.intervalIntegrable 0 (s / 2))
          (hcont_rhs.stronglyMeasurableAtFilter volume (𝓝 (s / 2)))
          hcont_rhs.continuousAt
      have hd2 := ((hint.scomp s hdiv).const_smul (1 / 2 : ℝ)).const_add v
      have hd2' := hd2.congr_of_eventuallyEq hev_d2
      unfold covDeriv
      rw [hd2'.deriv, (hpos_d1 s hs).deriv, hpos_eq s hs]
      rw [christoffel_smul_left, christoffel_smul_right, smul_neg, smul_neg]
      abel
    let γneg := geoFlow g p₀ (p, -v)
    have hneg_eq : ∀ s ∈ Ioo (-1 : ℝ) 0, c s = (extIcc γneg (-s)).1 := by
      intro s hs
      have hns : -s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hsmul : (-s) • (-v) = s • v := by rw [smul_neg, neg_smul, neg_neg]
      have h1 := hhom p hp (-v) hnv (-s) hns
      rw [hsmul] at h1
      exact h1
    have hneg_d1 : ∀ s ∈ Ioo (-1 : ℝ) 0, HasDerivAt c (-(extIcc γneg (-s)).2) s := by
      intro s hs
      have hev : c =ᶠ[𝓝 s] fun s' => p + ∫ u in (0 : ℝ)..(-s'), (extIcc γneg u).2 := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with s' hs'
        rw [hneg_eq s' hs']
        have hns' : -s' ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
        let u : unitInterval := Set.projIcc 0 1 zero_le_one (-s')
        have hu_val : (u : ℝ) = -s' := by simp [u, Set.projIcc_of_mem zero_le_one hns']
        have hint_u := ((contDiff_geoRHS (g := g)).continuous.comp (continuous_extIcc γneg)).intervalIntegrable (μ := volume) 0 (u : ℝ)
        have h1 := congrArg Prod.fst (hflow_int p hp (-v) hnv u)
        rw [Prod.fst_add] at h1
        change (γneg u).1 = p + (∫ τ in (0 : ℝ)..(u : ℝ), (geoRHS g ∘ extIcc γneg) τ).1 at h1
        rw [fst_intervalIntegral hint_u, hu_val] at h1
        simpa [extIcc, γneg, u, geoRHS] using h1
      have hneg : HasDerivAt (fun s' : ℝ => -s') (-1) s := (hasDerivAt_id s).neg
      have hcont2 : Continuous (fun u : ℝ => (extIcc γneg u).2) :=
        continuous_snd.comp (continuous_extIcc γneg)
      have hint : HasDerivAt (fun u : ℝ => ∫ τ in (0 : ℝ)..u, (extIcc γneg τ).2)
          (extIcc γneg (-s)).2 (-s) :=
        intervalIntegral.integral_hasDerivAt_right
          (hcont2.intervalIntegrable 0 (-s))
          (hcont2.stronglyMeasurableAtFilter volume (𝓝 (-s)))
          hcont2.continuousAt
      have hcomp := (hint.scomp s hneg).const_add p
      have hcomp' := hcomp.congr_of_eventuallyEq hev
      have hval : (-1 : ℝ) • (extIcc γneg (-s)).2 = -(extIcc γneg (-s)).2 := by simp
      exact hval ▸ hcomp'
    have hneg_ode : ∀ s ∈ Ioo (-1 : ℝ) 0, covDeriv g c (deriv c) s = 0 := by
      intro s hs
      have hev_d : deriv c =ᶠ[𝓝 s] fun s' => -(extIcc γneg (-s')).2 := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with s' hs'
        exact (hneg_d1 s' hs').deriv
      have hev_d2 : deriv c =ᶠ[𝓝 s] fun s' =>
          v - ∫ u in (0 : ℝ)..(-s'),
            -christoffel g (extIcc γneg u).1 (extIcc γneg u).2 (extIcc γneg u).2 := by
        filter_upwards [hev_d, Ioo_mem_nhds hs.1 hs.2] with s' hds' hs'
        rw [hds']
        have hns' : -s' ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
        let u : unitInterval := Set.projIcc 0 1 zero_le_one (-s')
        have hu_val : (u : ℝ) = -s' := by simp [u, Set.projIcc_of_mem zero_le_one hns']
        have hint_u := ((contDiff_geoRHS (g := g)).continuous.comp (continuous_extIcc γneg)).intervalIntegrable (μ := volume) 0 (u : ℝ)
        have h2 := congrArg Prod.snd (hflow_int p hp (-v) hnv u)
        rw [Prod.snd_add] at h2
        change (γneg u).2 = -v + (∫ τ in (0 : ℝ)..(u : ℝ), (geoRHS g ∘ extIcc γneg) τ).2 at h2
        rw [snd_intervalIntegral hint_u, hu_val] at h2
        have h2' : (extIcc γneg (-s')).2 =
            -v + ∫ τ in (0 : ℝ)..(-s'),
              -christoffel g (extIcc γneg τ).1 (extIcc γneg τ).2 (extIcc γneg τ).2 := by
          simpa [extIcc, γneg, u, geoRHS] using h2
        rw [h2', neg_add, neg_neg, sub_eq_add_neg]
      have hneg : HasDerivAt (fun s' : ℝ => -s') (-1) s := (hasDerivAt_id s).neg
      have hcont_rhs : Continuous (fun u : ℝ =>
          -christoffel g (extIcc γneg u).1 (extIcc γneg u).2 (extIcc γneg u).2) :=
        ((contDiff_christoffel_uncurry (g := g)).continuous.comp
          ((continuous_fst.comp (continuous_extIcc γneg)).prodMk
            ((continuous_snd.comp (continuous_extIcc γneg)).prodMk
              (continuous_snd.comp (continuous_extIcc γneg))))).neg
      have hint : HasDerivAt
          (fun u : ℝ => ∫ τ in (0 : ℝ)..u,
            -christoffel g (extIcc γneg τ).1 (extIcc γneg τ).2 (extIcc γneg τ).2)
          (-christoffel g (extIcc γneg (-s)).1 (extIcc γneg (-s)).2 (extIcc γneg (-s)).2)
          (-s) :=
        intervalIntegral.integral_hasDerivAt_right
          (hcont_rhs.intervalIntegrable 0 (-s))
          (hcont_rhs.stronglyMeasurableAtFilter volume (𝓝 (-s)))
          hcont_rhs.continuousAt
      have hd2 := (hasDerivAt_const s v).sub (hint.scomp s hneg)
      have hd2' := hd2.congr_of_eventuallyEq hev_d2
      unfold covDeriv
      rw [hd2'.deriv, (hneg_d1 s hs).deriv, hneg_eq s hs]
      have hsign : christoffel g (extIcc γneg (-s)).1 (-(extIcc γneg (-s)).2)
          (-(extIcc γneg (-s)).2) =
          christoffel g (extIcc γneg (-s)).1 (extIcc γneg (-s)).2 (extIcc γneg (-s)).2 := by
        have h1 : -(extIcc γneg (-s)).2 = (-1 : ℝ) • (extIcc γneg (-s)).2 := by simp
        rw [h1, christoffel_smul_left, christoffel_smul_right, smul_smul]
        norm_num
      rw [hsign]
      simp only [zero_sub, neg_smul, one_smul, neg_neg]
      abel
    have hcd0 : ContDiffAt ℝ 4 c 0 := hc_cd 0 ⟨by norm_num, by norm_num⟩
    have hcd_d1 : ContDiffAt ℝ 3 (deriv c) 0 := contDiffAt_deriv (n := 3) hcd0
    have hcd_d2 : ContDiffAt ℝ 2 (deriv (deriv c)) 0 := contDiffAt_deriv (n := 2) hcd_d1
    have hd0 : deriv c 0 = v := by
      have h1 : Tendsto (deriv c) (𝓝[>] (0 : ℝ)) (𝓝 (deriv c 0)) :=
        hcd_d1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun s : ℝ => (1 / 2 : ℝ) • (extIcc γpos (s / 2)).2)
          (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 2 : ℝ) • (extIcc γpos (0 / 2)).2)) :=
        ((continuous_snd.comp ((continuous_extIcc γpos).comp
          (continuous_id.div_const 2))).const_smul (1 / 2 : ℝ)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      have h3 : (1 / 2 : ℝ) • (extIcc γpos (0 / 2)).2 = v := by
        have hz := congrArg Prod.snd (hflow_int p hp ((2 : ℝ) • v) h2v 0)
        have h0coe : ((0 : unitInterval) : ℝ) = 0 := rfl
        rw [Prod.snd_add, h0coe, intervalIntegral.integral_same, Prod.snd_zero, add_zero] at hz
        have hproj0 : Set.projIcc 0 1 zero_le_one ((0 : ℝ) / 2) = (0 : unitInterval) := by
          ext; simp
        change (1 / 2 : ℝ) • (γpos (Set.projIcc 0 1 zero_le_one ((0 : ℝ) / 2))).2 = v
        rw [hproj0]
        change (1 / 2 : ℝ) • (geoFlow g p₀ (p, (2 : ℝ) • v) 0).2 = v
        rw [hz, smul_smul]
        norm_num
      have hev : deriv c =ᶠ[𝓝[>] (0 : ℝ)] fun s => (1 / 2 : ℝ) • (extIcc γpos (s / 2)).2 := by
        have hmem : Ioo (0 : ℝ) 2 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
        filter_upwards [hmem] with s hs using (hpos_d1 s hs).deriv
      rw [h3] at h2
      exact tendsto_nhds_unique h1 (h2.congr' hev.symm)
    refine ⟨hd0, fun s hs => ?_⟩
    rcases lt_trichotomy s 0 with hlt | rfl | hgt
    · exact hneg_ode s ⟨hs.1, hlt⟩
    · have hcont_ode : ContinuousAt (fun s' => covDeriv g c (deriv c) s') 0 := by
        have hcd_g : ContinuousAt (fun s' => christoffel g (c s') (deriv c s') (deriv c s')) 0 := by
          have htriple : ContinuousAt (fun s' => (c s', (deriv c s', deriv c s'))) 0 :=
            hcd0.continuousAt.prodMk (hcd_d1.continuousAt.prodMk hcd_d1.continuousAt)
          exact ContinuousAt.comp
            (f := fun s' => (c s', (deriv c s', deriv c s')))
            (g := fun q : Space × Space × Space => christoffel g q.1 q.2.1 q.2.2)
            (contDiff_christoffel_uncurry (g := g)).continuous.continuousAt htriple
        exact hcd_d2.continuousAt.add hcd_g
      have h1 : Tendsto (fun s' => covDeriv g c (deriv c) s') (𝓝[>] (0 : ℝ))
          (𝓝 (covDeriv g c (deriv c) 0)) :=
        hcont_ode.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun s' => covDeriv g c (deriv c) s') (𝓝[>] (0 : ℝ)) (𝓝 (0 : Space)) := by
        have hev : (fun s' => covDeriv g c (deriv c) s') =ᶠ[𝓝[>] (0 : ℝ)] fun _ => (0 : Space) := by
          filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 2)] with s' hs'
          exact hpos_ode s' hs'
        exact (tendsto_const_nhds (x := (0 : Space))).congr' hev.symm
      exact tendsto_nhds_unique h1 h2
    · exact hpos_ode s ⟨hgt, hs.2⟩
def geoPairLin : (Space × Space) ≃L[ℝ] (Space × Space) where
  toFun z := (z.1, z.1 + z.2)
  invFun z := (z.1, z.2 - z.1)
  map_add' a b := by
    ext1
    · rfl
    · simp only [Prod.fst_add, Prod.snd_add]; abel
  map_smul' c a := by ext <;> simp [smul_add]
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  continuous_toFun := continuous_fst.prodMk (continuous_fst.add continuous_snd)
  continuous_invFun := continuous_fst.prodMk (continuous_snd.sub continuous_fst)
lemma hasFDerivAt_geoPair_zero [IsSmoothMetric g] (p₀ : Space) :
    HasFDerivAt (fun z : Space × Space => (z.1, geoExp g p₀ z.1 z.2))
      (geoPairLin : (Space × Space) →L[ℝ] (Space × Space)) (p₀, (0 : Space)) := by
  obtain ⟨r, hrpos, _, h0, _, hode⟩ := exists_geoExp_nhds (g := g) p₀
  have hdiff : DifferentiableAt ℝ (fun z : Space × Space => geoExp g p₀ z.1 z.2) (p₀, (0 : Space)) :=
    (contDiffAt_geoExp p₀).differentiableAt (by simp)
  have hL : fderiv ℝ (fun z : Space × Space => geoExp g p₀ z.1 z.2) (p₀, (0 : Space)) =
      ContinuousLinearMap.fst ℝ Space Space + ContinuousLinearMap.snd ℝ Space Space := by
    apply ContinuousLinearMap.ext
    rintro ⟨dp, dv⟩
    have hsplit : (dp, dv) = (dp, 0) + (0, dv) := by ext <;> simp
    rw [hsplit, map_add, map_add]
    have hfst : fderiv ℝ (fun z : Space × Space => geoExp g p₀ z.1 z.2) (p₀, (0 : Space)) (dp, 0) =
        dp := by
      have hev : (fun p : Space => geoExp g p₀ p 0) =ᶠ[𝓝 p₀] id := by
        filter_upwards [Metric.ball_mem_nhds p₀ hrpos] with p hp using h0 p hp
      have hcomp : HasFDerivAt (fun p : Space => geoExp g p₀ p 0)
          ((fderiv ℝ (fun z : Space × Space => geoExp g p₀ z.1 z.2) (p₀, (0 : Space))).comp
            (ContinuousLinearMap.inl ℝ Space Space)) p₀ := by
        have h1 : HasFDerivAt (fun p : Space => (p, (0 : Space)))
            (ContinuousLinearMap.inl ℝ Space Space) p₀ := by
          have hp0 := (hasFDerivAt_id (𝕜 := ℝ) p₀).prodMk (hasFDerivAt_const (0 : Space) p₀)
          have heq0 : (ContinuousLinearMap.id ℝ Space).prod (0 : Space →L[ℝ] Space) =
              ContinuousLinearMap.inl ℝ Space Space := by
            apply ContinuousLinearMap.ext; intro x; rfl
          exact heq0 ▸ hp0
        exact HasFDerivAt.comp p₀ (f := fun p : Space => (p, (0 : Space)))
          (g := fun z : Space × Space => geoExp g p₀ z.1 z.2) hdiff.hasFDerivAt h1
      have hid : HasFDerivAt (fun p : Space => geoExp g p₀ p 0)
          (ContinuousLinearMap.id ℝ Space) p₀ :=
        (hasFDerivAt_id p₀).congr_of_eventuallyEq hev
      exact congrArg (fun L => L dp) (hcomp.unique hid)
    have hsnd : fderiv ℝ (fun z : Space × Space => geoExp g p₀ z.1 z.2) (p₀, (0 : Space)) (0, dv) =
        dv := by
      by_cases hdv : dv = 0
      · rw [hdv]
        exact map_zero _
      · let c : ℝ := (r / 4) / ‖dv‖
        have hcpos : 0 < c := div_pos (by linarith) (norm_pos_iff.mpr hdv)
        have hcv : c • dv ∈ Metric.ball (0 : Space) (r / 2) := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hcpos.le]
          have : c * ‖dv‖ = r / 4 := div_mul_cancel₀ (r / 4) (norm_pos_iff.mpr hdv).ne'
          linarith
        have hderiv := (hode p₀ (Metric.mem_ball_self hrpos) (c • dv) hcv).1
        have hcomp : HasDerivAt (fun s : ℝ => geoExp g p₀ p₀ (s • (c • dv)))
            (fderiv ℝ (fun z : Space × Space => geoExp g p₀ z.1 z.2) (p₀, (0 : Space)) (0, c • dv)) 0 := by
          have hi : HasDerivAt (fun s : ℝ => (p₀, s • (c • dv))) (0, c • dv) 0 :=
            (hasDerivAt_const 0 p₀).prodMk (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const (c • dv))
          show HasDerivAt ((fun z : Space × Space => geoExp g p₀ z.1 z.2) ∘
              fun s : ℝ => (p₀, s • (c • dv))) _ 0
          exact HasFDerivAt.comp_hasDerivAt 0 (by simpa using hdiff.hasFDerivAt) hi
        have heq : fderiv ℝ (fun z : Space × Space => geoExp g p₀ z.1 z.2) (p₀, (0 : Space)) (0, c • dv) =
            c • dv := by
          rw [← hcomp.deriv, hderiv]
        have hsm : (0, c • dv) = c • ((0 : Space), dv) := by ext <;> simp
        rw [hsm, map_smul] at heq
        exact smul_right_injective Space hcpos.ne' heq
    rw [hfst, hsnd]
    simp
  have hp := (hasFDerivAt_fst (p := (p₀, (0 : Space)))).prodMk (hL ▸ hdiff.hasFDerivAt)
  have heq : (ContinuousLinearMap.fst ℝ Space Space).prod
      (ContinuousLinearMap.fst ℝ Space Space + ContinuousLinearMap.snd ℝ Space Space) =
      (geoPairLin : (Space × Space) →L[ℝ] (Space × Space)) := by
    apply ContinuousLinearMap.ext
    rintro ⟨dp, dv⟩
    rfl
  exact heq ▸ hp
def geoPairHomeo (g : Space → Space →L[ℝ] Space →L[ℝ] ℝ) [IsSmoothMetric g] (p₀ : Space) :
    OpenPartialHomeomorph (Space × Space) (Space × Space) :=
  (contDiffAt_fst.prodMk (contDiffAt_geoExp p₀)).toOpenPartialHomeomorph
    (fun z => (z.1, geoExp g p₀ z.1 z.2))
    (hasFDerivAt_geoPair_zero p₀) (by simp)
def geoLog (g : Space → Space →L[ℝ] Space →L[ℝ] ℝ) [IsSmoothMetric g] (p₀ : Space)
    (p q : Space) : Space :=
  ((geoPairHomeo g p₀).symm (p, q)).2
lemma contDiffAt_geoLog [IsSmoothMetric g] (p₀ : Space) :
    ContDiffAt ℝ ∞ (fun z : Space × Space => geoLog g p₀ z.1 z.2) (p₀, p₀) := by
  have h0 : geoExp g p₀ p₀ 0 = p₀ := by
    obtain ⟨r, hr, _, h0, _, _⟩ := exists_geoExp_nhds (g := g) p₀
    exact h0 p₀ (Metric.mem_ball_self hr)
  have hinv := (contDiffAt_fst.prodMk (contDiffAt_geoExp (g := g) p₀)).to_localInverse
    (hasFDerivAt_geoPair_zero (g := g) p₀) (by simp)
  rw [show (p₀, geoExp g p₀ p₀ 0) = (p₀, p₀) from by rw [h0]] at hinv
  exact contDiffAt_snd.comp (p₀, p₀) hinv
lemma geodesic_const_speed [IsSmoothMetric g] {c : ℝ → Space} {a b : ℝ}
    (hc : ∀ s ∈ Ioo a b, ContDiffAt ℝ 2 c s)
    (hgeo : ∀ s ∈ Ioo a b, covDeriv g c (deriv c) s = 0)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Ioo a b) (hs₂ : s₂ ∈ Ioo a b) :
    g (c s₁) (deriv c s₁) (deriv c s₁) = g (c s₂) (deriv c s₂) (deriv c s₂) := by
  have hd : ∀ s ∈ Set.uIcc s₁ s₂,
      HasDerivAt (fun u => g (c u) (deriv c u) (deriv c u)) 0 s := by
    intro s hs
    have hs_ioo : s ∈ Ioo a b := by
      rw [Set.uIcc_eq_union] at hs
      rcases hs with h | h
      · exact ⟨lt_of_lt_of_le hs₁.1 h.1, lt_of_le_of_lt h.2 hs₂.2⟩
      · exact ⟨lt_of_lt_of_le hs₂.1 h.1, lt_of_le_of_lt h.2 hs₁.2⟩
    have hc1 : HasDerivAt c (deriv c s) s :=
      ((hc s hs_ioo).differentiableAt (by simp)).hasDerivAt
    have hc2 : HasDerivAt (deriv c) (deriv (deriv c) s) s :=
      ((contDiffAt_deriv (n := 1) (hc s hs_ioo)).differentiableAt one_ne_zero).hasDerivAt
    have hdg := hasDerivAt_g_along (g := g) hc1 hc2 hc2
    have hz : g (c s) (covDeriv g c (deriv c) s) (deriv c s) +
        g (c s) (deriv c s) (covDeriv g c (deriv c) s) = 0 := by
      rw [hgeo s hs_ioo, map_zero, zero_apply, map_zero, add_zero]
    exact hz ▸ hdg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (intervalIntegrable_const (c := (0 : ℝ)))
  rw [intervalIntegral.integral_zero] at hftc
  linarith
lemma gauss_lemma_of_geoExp [hg : IsSmoothMetric g] {p₀ p v w : Space} {r : ℝ}
    (hcd : ContDiffOn ℝ 4 (fun z : Space × Space => geoExp g p₀ z.1 z.2)
      (Metric.ball p₀ r ×ˢ Metric.ball (0 : Space) r))
    (h0 : ∀ p' ∈ Metric.ball p₀ r, geoExp g p₀ p' 0 = p')
    (hode : ∀ p' ∈ Metric.ball p₀ r, ∀ v' ∈ Metric.ball (0 : Space) (r / 2),
      deriv (fun s : ℝ => geoExp g p₀ p' (s • v')) 0 = v' ∧
      ∀ s ∈ Ioo (-1 : ℝ) 2,
        covDeriv g (fun s' : ℝ => geoExp g p₀ p' (s' • v'))
          (fun s' : ℝ => deriv (fun s'' : ℝ => geoExp g p₀ p' (s'' • v')) s') s = 0)
    (hp : p ∈ Metric.ball p₀ r) (hv : v ∈ Metric.ball (0 : Space) (r / 2)) :
    g (geoExp g p₀ p v)
      (fderiv ℝ (geoExp g p₀ p) v v)
      (fderiv ℝ (geoExp g p₀ p) v w) = g p v w := by
  have hhv : ‖v‖ < r / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hv
  have hrpos : 0 < r := by linarith [norm_nonneg v]
  let δ : ℝ := (r / 2 - ‖v‖) / (‖w‖ + 1)
  have hδpos : 0 < δ := div_pos (by linarith) (by linarith [norm_nonneg w])
  have hvtw : ∀ t ∈ Ioo (-δ) δ, v + t • w ∈ Metric.ball (0 : Space) (r / 2) := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right]
    have habs : |t| < δ := abs_lt.mpr ht
    have h1 : |t| * ‖w‖ < r / 2 - ‖v‖ := by
      have hw1 : 0 < ‖w‖ + 1 := by linarith [norm_nonneg w]
      calc |t| * ‖w‖ ≤ |t| * (‖w‖ + 1) := by nlinarith [abs_nonneg t]
        _ < δ * (‖w‖ + 1) := mul_lt_mul_of_pos_right habs hw1
        _ = r / 2 - ‖v‖ := div_mul_cancel₀ _ hw1.ne'
    calc ‖v + t • w‖ ≤ ‖v‖ + ‖t • w‖ := norm_add_le _ _
      _ = ‖v‖ + |t| * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ < r / 2 := by linarith
  let α : ℝ × ℝ → Space := fun q => geoExp g p₀ p (q.1 • (v + q.2 • w))
  have hα_cd : ∀ s ∈ Ioo (-1 : ℝ) 2, ∀ t ∈ Ioo (-δ) δ, ContDiffAt ℝ 4 α (s, t) := by
    intro s hs t ht
    have hvt := hvtw t ht
    have hvt_norm : ‖v + t • w‖ < r / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hvt
    have hsv : s • (v + t • w) ∈ Metric.ball (0 : Space) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
      have habs : |s| < 2 := abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩
      calc |s| * ‖v + t • w‖ ≤ 2 * ‖v + t • w‖ := mul_le_mul_of_nonneg_right habs.le (norm_nonneg _)
        _ < r := by linarith
    have hopen : IsOpen (Metric.ball p₀ r ×ˢ Metric.ball (0 : Space) r) :=
      Metric.isOpen_ball.prod Metric.isOpen_ball
    have hcdAt : ContDiffAt ℝ 4 (fun z : Space × Space => geoExp g p₀ z.1 z.2)
        (p, s • (v + t • w)) :=
      hcd.contDiffAt (hopen.mem_nhds ⟨hp, hsv⟩)
    have harg : ContDiffAt ℝ 4 (fun q : ℝ × ℝ => (p, q.1 • (v + q.2 • w))) (s, t) :=
      contDiffAt_const.prodMk
        (contDiffAt_fst.smul (contDiffAt_const.add (contDiffAt_snd.smul contDiffAt_const)))
    show ContDiffAt ℝ 4 ((fun z : Space × Space => geoExp g p₀ z.1 z.2) ∘
      fun q : ℝ × ℝ => (p, q.1 • (v + q.2 • w))) (s, t)
    exact hcdAt.comp (s, t) harg
  let T : ℝ × ℝ → Space := fun q => deriv (fun s' => α (s', q.2)) q.1
  let J : ℝ × ℝ → Space := fun q => deriv (fun t' => α (q.1, t')) q.2
  have hspeed : ∀ s ∈ Ioo (-1 : ℝ) 2, ∀ t ∈ Ioo (-δ) δ,
      g (α (s, t)) (T (s, t)) (T (s, t)) = g p (v + t • w) (v + t • w) := by
    intro s hs t ht
    have hvt := hvtw t ht
    have hcs := geodesic_const_speed (g := g) (a := -1) (b := 2) (s₁ := s) (s₂ := 0)
      (c := fun s' => α (s', t))
      (fun s' hs' => by
        show ContDiffAt ℝ 2 (α ∘ fun u : ℝ => (u, t)) s'
        exact ((hα_cd s' hs' t ht).of_le (by norm_cast)).comp s'
          (contDiffAt_id.prodMk contDiffAt_const))
      (fun s' hs' => (hode p hp (v + t • w) hvt).2 s' hs')
      hs ⟨by norm_num, by norm_num⟩
    have h0eq : α (0, t) = p := by
      change geoExp g p₀ p ((0 : ℝ) • (v + t • w)) = p
      rw [zero_smul, h0 p hp]
    have hT0 : T (0, t) = v + t • w := (hode p hp (v + t • w) hvt).1
    change g (α (s, t)) (T (s, t)) (T (s, t)) = g (α (0, t)) (T (0, t)) (T (0, t)) at hcs
    rw [hcs, h0eq, hT0]
  have hderiv_inner : ∀ s ∈ Ioo (-1 : ℝ) 2,
      g (α (s, 0)) (covDeriv g (fun s' => α (s', 0)) (fun s' => J (s', 0)) s) (T (s, 0)) =
        g p v w := by
    intro s hs
    have hα_s0 : ContDiffAt ℝ 4 α (s, 0) := hα_cd s hs 0 ⟨by linarith, hδpos⟩
    have hT_cd : ContDiffAt ℝ 3 T (s, 0) := contDiffAt_partial_fst (n := 3) hα_s0
    have hα_t : HasDerivAt (fun t' => α (s, t')) (J (s, 0)) 0 := by
      have hi : HasDerivAt (fun t' : ℝ => (s, t')) (0, 1) 0 :=
        (hasDerivAt_const 0 s).prodMk (hasDerivAt_id 0)
      have hd := (hα_s0.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hi
      have hdeq : J (s, 0) = fderiv ℝ α (s, 0) (0, 1) := hd.deriv
      rw [hdeq]; exact hd
    have hT_t : HasDerivAt (fun t' => T (s, t')) (deriv (fun t' => T (s, t')) 0) 0 := by
      have hi : HasDerivAt (fun t' : ℝ => (s, t')) (0, 1) 0 :=
        (hasDerivAt_const 0 s).prodMk (hasDerivAt_id 0)
      have hd := (hT_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hi
      have hdeq : deriv (fun t' => T (s, t')) 0 = fderiv ℝ T (s, 0) (0, 1) := hd.deriv
      rw [hdeq]; exact hd
    have hdg := hasDerivAt_g_along (g := g) hα_t hT_t hT_t
    have hev : (fun t' => g (α (s, t')) (T (s, t')) (T (s, t'))) =ᶠ[𝓝 (0 : ℝ)]
        fun t' => g p (v + t' • w) (v + t' • w) := by
      filter_upwards [Ioo_mem_nhds (by linarith : -δ < 0) hδpos] with t' ht'
      exact hspeed s hs t' ht'
    have hrhs : HasDerivAt (fun t' : ℝ => g p (v + t' • w) (v + t' • w)) (2 * g p v w) 0 := by
      have hpoly : (fun t' : ℝ => g p (v + t' • w) (v + t' • w)) =
          fun t' => g p v v + (2 * g p v w) * t' + (g p w w) * t' ^ 2 := by
        funext t'
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hg.symm p w v]
        ring
      rw [hpoly]
      have hd1 : HasDerivAt (fun t' : ℝ => g p v v + (2 * g p v w) * t') (2 * g p v w) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * g p v w)).const_add (g p v v)
      have hd2 : HasDerivAt (fun t' : ℝ => (g p w w) * t' ^ 2) 0 0 := by
        have h := ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (g p w w))
        simpa using h
      have hd3 := hd1.fun_add hd2
      rw [add_zero] at hd3
      exact hd3
    have huniq := (hdg.congr_of_eventuallyEq hev.symm).unique hrhs
    have hsym : covDeriv g (fun t' => α (s, t')) (fun t' => T (s, t')) 0 =
        covDeriv g (fun s' => α (s', 0)) (fun s' => J (s', 0)) s :=
      (covDeriv_symm_variation (g := g) (hα_s0.of_le (by norm_cast))).symm
    change g (α (s, 0)) (covDeriv g (fun t' => α (s, t')) (fun t' => T (s, t')) 0) (T (s, 0)) +
      g (α (s, 0)) (T (s, 0)) (covDeriv g (fun t' => α (s, t')) (fun t' => T (s, t')) 0) =
      2 * g p v w at huniq
    rw [hsym, hg.symm (α (s, 0)) (T (s, 0))] at huniq
    linarith
  have hpsi_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s' => g (α (s', 0)) (T (s', 0)) (J (s', 0))) (g p v w) s := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hs_ioo : s ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hα_s0 : ContDiffAt ℝ 4 α (s, 0) := hα_cd s hs_ioo 0 ⟨by linarith, hδpos⟩
    have hT_cd : ContDiffAt ℝ 3 T (s, 0) := contDiffAt_partial_fst (n := 3) hα_s0
    have hJ_cd : ContDiffAt ℝ 3 J (s, 0) := contDiffAt_partial_snd (n := 3) hα_s0
    have hα_s : HasDerivAt (fun s' => α (s', 0)) (T (s, 0)) s := by
      have hi : HasDerivAt (fun s' : ℝ => (s', (0 : ℝ))) (1, 0) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))
      have hd := (hα_s0.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hi
      have hdeq : T (s, 0) = fderiv ℝ α (s, 0) (1, 0) := hd.deriv
      rw [hdeq]; exact hd
    have hT_s : HasDerivAt (fun s' => T (s', 0)) (deriv (fun s' => T (s', 0)) s) s := by
      have hi : HasDerivAt (fun s' : ℝ => (s', (0 : ℝ))) (1, 0) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))
      have hd := (hT_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hi
      have hdeq : deriv (fun s' => T (s', 0)) s = fderiv ℝ T (s, 0) (1, 0) := hd.deriv
      rw [hdeq]; exact hd
    have hJ_s : HasDerivAt (fun s' => J (s', 0)) (deriv (fun s' => J (s', 0)) s) s := by
      have hi : HasDerivAt (fun s' : ℝ => (s', (0 : ℝ))) (1, 0) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))
      have hd := (hJ_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hi
      have hdeq : deriv (fun s' => J (s', 0)) s = fderiv ℝ J (s, 0) (1, 0) := hd.deriv
      rw [hdeq]; exact hd
    have hdg := hasDerivAt_g_along (g := g) hα_s hT_s hJ_s
    have hDsT : covDeriv g (fun s' => α (s', 0)) (fun s' => T (s', 0)) s = 0 := by
      simpa [α, T] using (hode p hp v hv).2 s hs_ioo
    have hval : g (α (s, 0)) (covDeriv g (fun s' => α (s', 0)) (fun s' => T (s', 0)) s) (J (s, 0)) +
        g (α (s, 0)) (T (s, 0)) (covDeriv g (fun s' => α (s', 0)) (fun s' => J (s', 0)) s) =
        g p v w := by
      rw [hDsT, map_zero, zero_apply, zero_add, hg.symm]
      exact hderiv_inner s hs_ioo
    exact hval ▸ hdg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hpsi_deriv
    (intervalIntegrable_const (c := g p v w))
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hftc
  have hJ0 : J (0, 0) = 0 := by
    have hev : (fun t' : ℝ => α (0, t')) =ᶠ[𝓝 (0 : ℝ)] fun _ => p := by
      filter_upwards [Ioo_mem_nhds (by linarith : -δ < 0) hδpos] with t' _
      change geoExp g p₀ p ((0 : ℝ) • (v + t' • w)) = p
      rw [zero_smul, h0 p hp]
    change deriv (fun t' => α (0, t')) 0 = 0
    rw [hev.deriv_eq, deriv_const]
  have hpsi0 : g (α (0, 0)) (T (0, 0)) (J (0, 0)) = 0 := by rw [hJ0, map_zero]
  have hα1 : α (1, 0) = geoExp g p₀ p v := by simp [α]
  have hexp_diff : DifferentiableAt ℝ (geoExp g p₀ p) v := by
    have hv_r : v ∈ Metric.ball (0 : Space) r := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hopen : IsOpen (Metric.ball p₀ r ×ˢ Metric.ball (0 : Space) r) :=
      Metric.isOpen_ball.prod Metric.isOpen_ball
    have hcdAt : ContDiffAt ℝ 4 (fun z : Space × Space => geoExp g p₀ z.1 z.2) (p, v) :=
      hcd.contDiffAt (hopen.mem_nhds ⟨hp, hv_r⟩)
    exact (hcdAt.differentiableAt (by simp)).comp v
      ((differentiableAt_const p).prodMk differentiableAt_id)
  have hT1 : T (1, 0) = fderiv ℝ (geoExp g p₀ p) v v := by
    have hi : HasDerivAt (fun s' : ℝ => s' • (v + (0 : ℝ) • w)) v (1 : ℝ) := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const (v + (0 : ℝ) • w)
    have h1 : (1 : ℝ) • (v + (0 : ℝ) • w) = v := by simp
    have hd : HasDerivAt (geoExp g p₀ p ∘ fun s' : ℝ => s' • (v + (0 : ℝ) • w))
        (fderiv ℝ (geoExp g p₀ p) v v) (1 : ℝ) :=
      HasFDerivAt.comp_hasDerivAt (1 : ℝ) (by rw [h1]; exact hexp_diff.hasFDerivAt) hi
    exact hd.deriv
  have hJ1 : J (1, 0) = fderiv ℝ (geoExp g p₀ p) v w := by
    have hi : HasDerivAt (fun t' : ℝ => (1 : ℝ) • (v + t' • w)) w (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
    have h1 : (1 : ℝ) • (v + (0 : ℝ) • w) = v := by simp
    have hd : HasDerivAt (geoExp g p₀ p ∘ fun t' : ℝ => (1 : ℝ) • (v + t' • w))
        (fderiv ℝ (geoExp g p₀ p) v w) (0 : ℝ) :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by rw [h1]; exact hexp_diff.hasFDerivAt) hi
    exact hd.deriv
  rw [hpsi0, sub_zero, hα1, hT1, hJ1] at hftc
  exact hftc.symm
lemma sq_integral_le_integral_sq {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1)) :
    (∫ s in (0 : ℝ)..1, u s) ^ 2 ≤ ∫ s in (0 : ℝ)..1, (u s) ^ 2 := by
  let m : ℝ := ∫ s in (0 : ℝ)..1, u s
  have hint1 : IntervalIntegrable u volume 0 1 := hu.intervalIntegrable_of_Icc zero_le_one
  have hint2 : IntervalIntegrable (fun s => (u s) ^ 2) volume 0 1 :=
    (hu.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..1, (u s - m) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ => sq_nonneg _
  have hexp : (fun s => (u s - m) ^ 2) = fun s => (u s) ^ 2 - (2 * m) * u s + m ^ 2 := by
    funext s; ring
  rw [hexp, intervalIntegral.integral_add (hint2.sub (hint1.const_mul (2 * m)))
      intervalIntegrable_const,
    intervalIntegral.integral_sub hint2 (hint1.const_mul (2 * m)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hnn
  have hm : ∫ s in (0 : ℝ)..1, u s = m := rfl
  rw [hm] at hnn
  simp only [sub_zero, smul_eq_mul, one_mul] at hnn
  linarith
lemma continuousAt_christoffel_along [IsSmoothMetric g] {x u v : ℝ → Space} {s : ℝ}
    (hx : ContinuousAt x s) (hu : ContinuousAt u s) (hv : ContinuousAt v s) :
    ContinuousAt (fun s' => christoffel g (x s') (u s') (v s')) s := by
  have hterm : ∀ i j : Fin 3,
      ContinuousAt (fun s' => (u s' i * v s' j) • gammaBasis g i j (x s')) s := by
    intro i j
    have h1 : ContinuousAt (fun s' => u s' i) s :=
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.continuousAt.comp hu
    have h2 : ContinuousAt (fun s' => v s' j) s :=
      (EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.continuousAt.comp hv
    have hG : ContinuousAt (fun s' => gammaBasis g i j (x s')) s :=
      (contDiff_gammaBasis (g := g) i j).continuous.continuousAt.comp hx
    exact (h1.mul h2).smul hG
  unfold christoffel
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => hterm i j
lemma continuousAt_dChristoffel_along [IsSmoothMetric g] {x u v w : ℝ → Space} {s : ℝ}
    (hx : ContinuousAt x s) (hu : ContinuousAt u s)
    (hv : ContinuousAt v s) (hw : ContinuousAt w s) :
    ContinuousAt (fun s' => dChristoffel g (x s') (u s') (v s') (w s')) s := by
  have hterm : ∀ i j : Fin 3,
      ContinuousAt (fun s' => (v s' i * w s' j) • fderiv ℝ (gammaBasis g i j) (x s') (u s')) s := by
    intro i j
    have h1 : ContinuousAt (fun s' => v s' i) s :=
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.continuousAt.comp hv
    have h2 : ContinuousAt (fun s' => w s' j) s :=
      (EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.continuousAt.comp hw
    have hfd : ContinuousAt (fun s' => fderiv ℝ (gammaBasis g i j) (x s')) s :=
      ((contDiff_gammaBasis (g := g) i j).continuous_fderiv (by simp)).continuousAt.comp hx
    exact (h1.mul h2).smul (isBoundedBilinearMap_apply.continuous.continuousAt.comp (hfd.prodMk hu))
  unfold dChristoffel
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => hterm i j
lemma continuousAt_riemCurv_along [IsSmoothMetric g] {x u v w : ℝ → Space} {s : ℝ}
    (hx : ContinuousAt x s) (hu : ContinuousAt u s)
    (hv : ContinuousAt v s) (hw : ContinuousAt w s) :
    ContinuousAt (fun s' => riemCurv g (x s') (u s') (v s') (w s')) s := by
  unfold riemCurv
  have h1 := continuousAt_dChristoffel_along (g := g) hx hu hv hw
  have h2 := continuousAt_dChristoffel_along (g := g) hx hv hu hw
  have h3 := continuousAt_christoffel_along (g := g) hx hu
    (continuousAt_christoffel_along (g := g) hx hv hw)
  have h4 := continuousAt_christoffel_along (g := g) hx hv
    (continuousAt_christoffel_along (g := g) hx hu hw)
  exact ((h1.sub h2).add h3).sub h4
set_option maxHeartbeats 400000 in
lemma index_form_lower_bound [hg : IsSmoothMetric g]
    (hsec : ∀ x u v : Space, g x (riemCurv g x u v v) u ≤ 0)
    {α : ℝ × ℝ → Space} {t₀ : ℝ}
    (hα : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 4 α (s, t₀))
    (hgeo : ∀ s ∈ Icc (0 : ℝ) 1, ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t₀),
      covDeriv g (fun s' => α (s', p.2)) (fun s' => deriv (fun s'' => α (s'', p.2)) s') p.1 = 0)
    (hJ0 : deriv (fun t' => α (0, t')) t₀ = 0) :
    let J : ℝ × ℝ → Space := fun p => deriv (fun t' => α (p.1, t')) p.2
    let DsJ : ℝ × ℝ → Space := fun p =>
      covDeriv g (fun s' => α (s', p.2)) (fun s' => J (s', p.2)) p.1
    g (α (1, t₀)) (J (1, t₀)) (J (1, t₀)) ≤ g (α (1, t₀)) (DsJ (1, t₀)) (J (1, t₀)) := by
  intro J DsJ
  have hT_cd : ∀ s ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 3 (fun p : ℝ × ℝ => deriv (fun s' => α (s', p.2)) p.1) (s, t₀) :=
    fun s hs => contDiffAt_partial_fst (n := 3) (hα s hs)
  have hJ_cd : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 3 J (s, t₀) :=
    fun s hs => contDiffAt_partial_snd (n := 3) (hα s hs)
  have hDsJ_cd : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 DsJ (s, t₀) := by
    intro s hs
    have hd1 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => deriv (fun s' => J (s', p.2)) p.1) (s, t₀) :=
      contDiffAt_partial_fst (n := 2) (hJ_cd s hs)
    have htriple : ContDiffAt ℝ 2 (fun p : ℝ × ℝ =>
        (α p, (deriv (fun s' => α (s', p.2)) p.1, J p))) (s, t₀) :=
      ((hα s hs).of_le (by norm_cast)).prodMk
        (((hT_cd s hs).of_le (by norm_cast)).prodMk ((hJ_cd s hs).of_le (by norm_cast)))
    have hgam : ContDiffAt ℝ 2
        ((fun q : Space × Space × Space => christoffel g q.1 q.2.1 q.2.2) ∘
          fun p : ℝ × ℝ => (α p, (deriv (fun s' => α (s', p.2)) p.1, J p))) (s, t₀) :=
      ((contDiff_christoffel_uncurry (g := g)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)).comp
        (s, t₀) htriple
    exact hd1.add hgam
  have hcont_DsJ_sq : ContinuousOn
      (fun s => g (α (s, t₀)) (DsJ (s, t₀)) (DsJ (s, t₀))) (Icc 0 1) := by
    intro s hs
    have ha : ContinuousAt (fun s' => α (s', t₀)) s :=
      ContinuousAt.comp (f := fun s' : ℝ => (s', t₀)) (g := α)
        (hα s hs).continuousAt (continuousAt_id.prodMk continuousAt_const)
    have hd : ContinuousAt (fun s' => DsJ (s', t₀)) s :=
      ContinuousAt.comp (f := fun s' : ℝ => (s', t₀)) (g := DsJ)
        (hDsJ_cd s hs).continuousAt (continuousAt_id.prodMk continuousAt_const)
    have hg1 : ContinuousAt (fun s' => g (α (s', t₀))) s :=
      hg.smooth.continuous.continuousAt.comp ha
    have hg2 : ContinuousAt (fun s' => g (α (s', t₀)) (DsJ (s', t₀))) s :=
      isBoundedBilinearMap_apply.continuous.continuousAt.comp (hg1.prodMk hd)
    exact (isBoundedBilinearMap_apply.continuous.continuousAt.comp (hg2.prodMk hd)).continuousWithinAt
  have hstepA : ∫ s in (0 : ℝ)..1, g (α (s, t₀)) (DsJ (s, t₀)) (DsJ (s, t₀)) ≤
      g (α (1, t₀)) (DsJ (1, t₀)) (J (1, t₀)) := by
    let h' : ℝ → ℝ := fun s =>
      g (α (s, t₀)) (DsJ (s, t₀)) (DsJ (s, t₀)) -
        g (α (s, t₀)) (riemCurv g (α (s, t₀)) (J (s, t₀))
          (deriv (fun s' => α (s', t₀)) s) (deriv (fun s' => α (s', t₀)) s)) (J (s, t₀))
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s' => g (α (s', t₀)) (DsJ (s', t₀)) (J (s', t₀))) (h' s) s := by
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hα_s : HasDerivAt (fun s' => α (s', t₀)) (deriv (fun s' => α (s', t₀)) s) s := by
        have hi : HasDerivAt (fun s' : ℝ => (s', t₀)) (1, 0) s :=
          (hasDerivAt_id s).prodMk (hasDerivAt_const s t₀)
        have hd := ((hα s hs).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hi
        have hdeq : deriv (fun s' => α (s', t₀)) s = fderiv ℝ α (s, t₀) (1, 0) := hd.deriv
        rw [hdeq]; exact hd
      have hDsJ_s : HasDerivAt (fun s' => DsJ (s', t₀)) (deriv (fun s' => DsJ (s', t₀)) s) s := by
        have hi : HasDerivAt (fun s' : ℝ => (s', t₀)) (1, 0) s :=
          (hasDerivAt_id s).prodMk (hasDerivAt_const s t₀)
        have hd := ((hDsJ_cd s hs).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hi
        have hdeq : deriv (fun s' => DsJ (s', t₀)) s = fderiv ℝ DsJ (s, t₀) (1, 0) := hd.deriv
        rw [hdeq]; exact hd
      have hJ_s : HasDerivAt (fun s' => J (s', t₀)) (deriv (fun s' => J (s', t₀)) s) s := by
        have hi : HasDerivAt (fun s' : ℝ => (s', t₀)) (1, 0) s :=
          (hasDerivAt_id s).prodMk (hasDerivAt_const s t₀)
        have hd := ((hJ_cd s hs).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hi
        have hdeq : deriv (fun s' => J (s', t₀)) s = fderiv ℝ J (s, t₀) (1, 0) := hd.deriv
        rw [hdeq]; exact hd
      have hdg := hasDerivAt_g_along (g := g) hα_s hDsJ_s hJ_s
      have hjac := jacobi_eq (g := g) ((hα s hs).of_le (by norm_cast)) (hgeo s hs)
      have hval : g (α (s, t₀)) (covDeriv g (fun s' => α (s', t₀)) (fun s' => DsJ (s', t₀)) s) (J (s, t₀)) +
          g (α (s, t₀)) (DsJ (s, t₀)) (covDeriv g (fun s' => α (s', t₀)) (fun s' => J (s', t₀)) s) =
          h' s := by
        rw [hjac]
        change g (α (s, t₀)) (-riemCurv g (α (s, t₀)) (J (s, t₀))
            (deriv (fun s' => α (s', t₀)) s) (deriv (fun s' => α (s', t₀)) s)) (J (s, t₀)) +
          g (α (s, t₀)) (DsJ (s, t₀)) (DsJ (s, t₀)) = h' s
        simp only [h', map_neg, neg_apply]
        ring
      exact hval ▸ hdg
    have hcont_h' : ContinuousOn h' (Icc 0 1) := by
      intro s hs
      have hα_s : ContinuousAt (fun s' => α (s', t₀)) s :=
        ContinuousAt.comp (f := fun s' : ℝ => (s', t₀)) (g := α)
          (hα s hs).continuousAt (continuousAt_id.prodMk continuousAt_const)
      have hT_s : ContinuousAt (fun s' => deriv (fun s'' => α (s'', t₀)) s') s :=
        ContinuousAt.comp (f := fun s' : ℝ => (s', t₀))
          (g := fun p : ℝ × ℝ => deriv (fun s'' => α (s'', p.2)) p.1)
          (hT_cd s hs).continuousAt (continuousAt_id.prodMk continuousAt_const)
      have hJ_s : ContinuousAt (fun s' => J (s', t₀)) s :=
        ContinuousAt.comp (f := fun s' : ℝ => (s', t₀)) (g := J)
          (hJ_cd s hs).continuousAt (continuousAt_id.prodMk continuousAt_const)
      have hR_cont : ContinuousAt (fun s' =>
          riemCurv g (α (s', t₀)) (J (s', t₀))
            (deriv (fun s'' => α (s'', t₀)) s') (deriv (fun s'' => α (s'', t₀)) s')) s :=
        continuousAt_riemCurv_along (g := g) hα_s hJ_s hT_s hT_s
      have hg1 : ContinuousAt (fun s' => g (α (s', t₀))) s :=
        hg.smooth.continuous.continuousAt.comp hα_s
      have hterm2 : ContinuousAt (fun s' =>
          g (α (s', t₀)) (riemCurv g (α (s', t₀)) (J (s', t₀))
            (deriv (fun s'' => α (s'', t₀)) s') (deriv (fun s'' => α (s'', t₀)) s'))
            (J (s', t₀))) s :=
        isBoundedBilinearMap_apply.continuous.continuousAt.comp
          ((isBoundedBilinearMap_apply.continuous.continuousAt.comp (hg1.prodMk hR_cont)).prodMk hJ_s)
      exact (hcont_DsJ_sq s hs).sub hterm2.continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_h'.intervalIntegrable_of_Icc zero_le_one)
    have h0val : g (α (0, t₀)) (DsJ (0, t₀)) (J (0, t₀)) = 0 := by
      have : J (0, t₀) = 0 := hJ0
      rw [this, map_zero]
    rw [h0val, sub_zero] at hftc
    rw [← hftc]
    exact intervalIntegral.integral_mono_on zero_le_one
      (hcont_DsJ_sq.intervalIntegrable_of_Icc zero_le_one)
      (hcont_h'.intervalIntegrable_of_Icc zero_le_one)
      fun s _ => by
        have hle := hsec (α (s, t₀)) (J (s, t₀)) (deriv (fun s' => α (s', t₀)) s)
        linarith
  have hstepB : g (α (1, t₀)) (J (1, t₀)) (J (1, t₀)) ≤
      ∫ s in (0 : ℝ)..1, g (α (s, t₀)) (DsJ (s, t₀)) (DsJ (s, t₀)) := by
    have hcont_sqrt : ContinuousOn
        (fun s => √(g (α (s, t₀)) (DsJ (s, t₀)) (DsJ (s, t₀)))) (Icc 0 1) :=
      Real.continuous_sqrt.comp_continuousOn hcont_DsJ_sq
    have hsqrt_le : √(g (α (1, t₀)) (J (1, t₀)) (J (1, t₀))) ≤
        ∫ s in (0 : ℝ)..1, √(g (α (s, t₀)) (DsJ (s, t₀)) (DsJ (s, t₀))) := by
      apply le_of_forall_pos_le_add
      intro ε hε
      let φ : ℝ → ℝ := fun s => √(g (α (s, t₀)) (J (s, t₀)) (J (s, t₀)) + ε ^ 2)
      let φ' : ℝ → ℝ := fun s =>
        g (α (s, t₀)) (DsJ (s, t₀)) (J (s, t₀)) / φ s
      have hφ_pos : ∀ s, 0 < φ s := fun s =>
        Real.sqrt_pos.mpr (by nlinarith [g_nonneg (g := g) (α (s, t₀)) (J (s, t₀))])
      have hφ_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (φ' s) s := by
        intro s hs
        rw [Set.uIcc_of_le zero_le_one] at hs
        have hα_s : HasDerivAt (fun s' => α (s', t₀)) (deriv (fun s' => α (s', t₀)) s) s := by
          have hi : HasDerivAt (fun s' : ℝ => (s', t₀)) (1, 0) s :=
            (hasDerivAt_id s).prodMk (hasDerivAt_const s t₀)
          have hd := ((hα s hs).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hi
          have hdeq : deriv (fun s' => α (s', t₀)) s = fderiv ℝ α (s, t₀) (1, 0) := hd.deriv
          rw [hdeq]; exact hd
        have hJ_s : HasDerivAt (fun s' => J (s', t₀)) (deriv (fun s' => J (s', t₀)) s) s := by
          have hi : HasDerivAt (fun s' : ℝ => (s', t₀)) (1, 0) s :=
            (hasDerivAt_id s).prodMk (hasDerivAt_const s t₀)
          have hd := ((hJ_cd s hs).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hi
          have hdeq : deriv (fun s' => J (s', t₀)) s = fderiv ℝ J (s, t₀) (1, 0) := hd.deriv
          rw [hdeq]; exact hd
        have hdg := (hasDerivAt_g_along (g := g) hα_s hJ_s hJ_s).add_const (ε ^ 2)
        have hpos_in : g (α (s, t₀)) (J (s, t₀)) (J (s, t₀)) + ε ^ 2 ≠ 0 := by
          nlinarith [g_nonneg (g := g) (α (s, t₀)) (J (s, t₀))]
        have hcomp := (Real.hasDerivAt_sqrt hpos_in).comp s hdg
        have hcomp' : HasDerivAt φ
            (1 / (2 * φ s) *
              (g (α (s, t₀)) (DsJ (s, t₀)) (J (s, t₀)) +
                g (α (s, t₀)) (J (s, t₀)) (DsJ (s, t₀)))) s := hcomp
        have hval : 1 / (2 * φ s) *
            (g (α (s, t₀)) (DsJ (s, t₀)) (J (s, t₀)) +
              g (α (s, t₀)) (J (s, t₀)) (DsJ (s, t₀))) = φ' s := by
          rw [hg.symm (α (s, t₀)) (J (s, t₀)) (DsJ (s, t₀))]
          have hp := (hφ_pos s).ne'
          dsimp only [φ']
          field_simp [hp]
          ring
        exact hval ▸ hcomp'
      have hcont_φ' : ContinuousOn φ' (Icc 0 1) := by
        intro s hs
        have ha : ContinuousAt (fun s' => α (s', t₀)) s :=
          ContinuousAt.comp (f := fun s' : ℝ => (s', t₀)) (g := α)
            (hα s hs).continuousAt (continuousAt_id.prodMk continuousAt_const)
        have hd : ContinuousAt (fun s' => DsJ (s', t₀)) s :=
          ContinuousAt.comp (f := fun s' : ℝ => (s', t₀)) (g := DsJ)
            (hDsJ_cd s hs).continuousAt (continuousAt_id.prodMk continuousAt_const)
        have hj : ContinuousAt (fun s' => J (s', t₀)) s :=
          ContinuousAt.comp (f := fun s' : ℝ => (s', t₀)) (g := J)
            (hJ_cd s hs).continuousAt (continuousAt_id.prodMk continuousAt_const)
        have hg1 : ContinuousAt (fun s' => g (α (s', t₀))) s :=
          hg.smooth.continuous.continuousAt.comp ha
        have hnum : ContinuousAt (fun s' => g (α (s', t₀)) (DsJ (s', t₀)) (J (s', t₀))) s :=
          isBoundedBilinearMap_apply.continuous.continuousAt.comp
            ((isBoundedBilinearMap_apply.continuous.continuousAt.comp (hg1.prodMk hd)).prodMk hj)
        have hjj : ContinuousAt (fun s' => g (α (s', t₀)) (J (s', t₀)) (J (s', t₀))) s :=
          isBoundedBilinearMap_apply.continuous.continuousAt.comp
            ((isBoundedBilinearMap_apply.continuous.continuousAt.comp (hg1.prodMk hj)).prodMk hj)
        have hden : ContinuousAt φ s :=
          Real.continuous_sqrt.continuousAt.comp (hjj.add continuousAt_const)
        exact (hnum.div hden (hφ_pos s).ne').continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv
        (hcont_φ'.intervalIntegrable_of_Icc zero_le_one)
      have hmono := intervalIntegral.integral_mono_on (μ := volume) (zero_le_one (α := ℝ))
        (hcont_φ'.intervalIntegrable_of_Icc zero_le_one)
        (hcont_sqrt.intervalIntegrable_of_Icc zero_le_one)
        fun s _ => by
          dsimp only [φ']
          rw [div_le_iff₀ (hφ_pos s)]
          have hcs := g_le_sqrt_mul_sqrt (g := g) (α (s, t₀)) (DsJ (s, t₀)) (J (s, t₀))
          have hle_φ : √(g (α (s, t₀)) (J (s, t₀)) (J (s, t₀))) ≤ φ s :=
            Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
          exact hcs.trans (mul_le_mul_of_nonneg_left hle_φ (Real.sqrt_nonneg _))
      have hφ0 : φ 0 = ε := by
        dsimp only [φ]
        have : J (0, t₀) = 0 := hJ0
        rw [this, map_zero, zero_add, Real.sqrt_sq hε.le]
      have hφ1_ge : √(g (α (1, t₀)) (J (1, t₀)) (J (1, t₀))) ≤ φ 1 :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
      linarith
    have hsq1 : g (α (1, t₀)) (J (1, t₀)) (J (1, t₀)) ≤
        (∫ s in (0 : ℝ)..1, √(g (α (s, t₀)) (DsJ (s, t₀)) (DsJ (s, t₀)))) ^ 2 := by
      have hnn := g_nonneg (g := g) (α (1, t₀)) (J (1, t₀))
      calc g (α (1, t₀)) (J (1, t₀)) (J (1, t₀))
          = (√(g (α (1, t₀)) (J (1, t₀)) (J (1, t₀)))) ^ 2 := (Real.sq_sqrt hnn).symm
        _ ≤ (∫ s in (0 : ℝ)..1, √(g (α (s, t₀)) (DsJ (s, t₀)) (DsJ (s, t₀)))) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    have hcs := sq_integral_le_integral_sq hcont_sqrt
    have hsq_eq : (∫ s in (0 : ℝ)..1, (√(g (α (s, t₀)) (DsJ (s, t₀)) (DsJ (s, t₀)))) ^ 2) =
        ∫ s in (0 : ℝ)..1, g (α (s, t₀)) (DsJ (s, t₀)) (DsJ (s, t₀)) := by
      apply intervalIntegral.integral_congr
      intro s _
      exact Real.sq_sqrt (g_nonneg (g := g) (α (s, t₀)) (DsJ (s, t₀)))
    exact hsq1.trans (hsq_eq ▸ hcs)
  exact hstepB.trans hstepA
end GeodesicFlow
end RiemCalc
structure RiemSpace (g : Space → Space →L[ℝ] Space →L[ℝ] ℝ) where
  val : Space
namespace RiemSpace
open scoped Bundle
variable {g : Space → Space →L[ℝ] Space →L[ℝ] ℝ}
lemma val_injective : Function.Injective (RiemSpace.val (g := g)) := by
  intro a b h
  cases a; cases b; congr
@[simp] lemma val_mk (x : Space) : (RiemSpace.mk (g := g) x).val = x := rfl
@[simp] lemma mk_val (p : RiemSpace g) : RiemSpace.mk p.val = p := rfl
@[simp] lemma val_comp_mk : (RiemSpace.val (g := g)) ∘ RiemSpace.mk = id := rfl
@[simp] lemma val_comp_mk_comp {α : Type*} (f : α → Space) :
    (RiemSpace.val (g := g)) ∘ (RiemSpace.mk (g := g) ∘ f) = f := rfl
def equiv : RiemSpace g ≃ Space where
  toFun := RiemSpace.val
  invFun := RiemSpace.mk
  left_inv _ := rfl
  right_inv _ := rfl
instance instTopologicalSpace : TopologicalSpace (RiemSpace g) :=
  TopologicalSpace.induced RiemSpace.val inferInstance
def homeomorph : RiemSpace g ≃ₜ Space where
  toEquiv := RiemSpace.equiv
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id
instance instT3Space : T3Space (RiemSpace g) :=
  RiemSpace.homeomorph.symm.t3Space
instance instChartedSpace : ChartedSpace Space (RiemSpace g) :=
  (RiemSpace.homeomorph (g := g)).toOpenPartialHomeomorph.singletonChartedSpace rfl
instance instIsManifold {n : ℕ∞ω} : IsManifold (𝓘(ℝ, Space)) n (RiemSpace g) :=
  (RiemSpace.homeomorph (g := g)).toOpenPartialHomeomorph.isManifold_singleton rfl
lemma chartAt_eq (p : RiemSpace g) :
    chartAt Space p = (RiemSpace.homeomorph (g := g)).toOpenPartialHomeomorph :=
  rfl
lemma extChartAt_apply (p q : RiemSpace g) :
    extChartAt (𝓘(ℝ, Space)) p q = q.val :=
  rfl
lemma extChartAt_coe (p : RiemSpace g) :
    (extChartAt (𝓘(ℝ, Space)) p : RiemSpace g → Space) = RiemSpace.val :=
  rfl
def tangentEquiv (p : RiemSpace g) : TangentSpace (𝓘(ℝ, Space)) p ≃L[ℝ] Space :=
  (trivializationAt Space (TangentSpace (𝓘(ℝ, Space))) p).continuousLinearEquivAt ℝ p
    (FiberBundle.mem_baseSet_trivializationAt' p)
lemma trivializationAt_eq (p q : RiemSpace g) :
    trivializationAt Space (TangentSpace (𝓘(ℝ, Space))) p =
      trivializationAt Space (TangentSpace (𝓘(ℝ, Space))) q :=
  rfl
def fiberInner (p : RiemSpace g) :
    TangentSpace (𝓘(ℝ, Space)) p →L[ℝ] TangentSpace (𝓘(ℝ, Space)) p →L[ℝ] ℝ :=
  ((tangentEquiv p).symm.arrowCongr
    ((tangentEquiv p).symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))) (g p.val)
lemma fiberInner_apply (p : RiemSpace g) (u v : TangentSpace (𝓘(ℝ, Space)) p) :
    fiberInner p u v = g p.val (tangentEquiv p u) (tangentEquiv p v) :=
  rfl
def contMDiffRiemMetric [hg : IsSmoothMetric g] :
    Bundle.ContMDiffRiemannianMetric (𝓘(ℝ, Space)) ∞ Space
      (fun p : RiemSpace g => TangentSpace (𝓘(ℝ, Space)) p) where
  inner := fiberInner
  symm p u v := hg.symm p.val (tangentEquiv p u) (tangentEquiv p v)
  pos p u hu := by
    apply hg.pos p.val (tangentEquiv p u)
    intro h0
    exact hu ((tangentEquiv p).map_eq_zero_iff.mp h0)
  isVonNBounded p := by
    obtain ⟨m, hm, hlb⟩ := RiemCalc.exists_pos_lower_bound (g := g) p.val
    let e := tangentEquiv p
    have hsub : {v : TangentSpace (𝓘(ℝ, Space)) p | fiberInner p v v < 1} ⊆
        e ⁻¹' Metric.ball (0 : Space) (1 / √m) := by
      intro v hv
      simp only [Set.mem_ofPred_eq, fiberInner_apply] at hv
      simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right]
      have h1 : m * ‖e v‖ ^ 2 < 1 := (hlb (e v)).trans_lt hv
      have h2 : ‖e v‖ ^ 2 < (1 / √m) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt hm.le, lt_div_iff₀ hm]
        linarith
      have h3 : |‖e v‖| < |1 / √m| := sq_lt_sq.mp h2
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos (by positivity)] at h3
    have hbdd : Bornology.IsVonNBounded ℝ (Metric.ball (0 : Space) (1 / √m)) :=
      NormedSpace.isVonNBounded_ball ℝ Space (1 / √m)
    have hpre : Bornology.IsVonNBounded ℝ (e ⁻¹' Metric.ball (0 : Space) (1 / √m)) := by
      have : e ⁻¹' Metric.ball (0 : Space) (1 / √m) = e.symm '' Metric.ball (0 : Space) (1 / √m) := by
        ext v
        simp only [Set.mem_preimage, Set.mem_image]
        exact ⟨fun hv => ⟨e v, hv, e.symm_apply_apply v⟩,
          fun ⟨x, hx, hxv⟩ => by rw [← hxv, e.apply_symm_apply]; exact hx⟩
      rw [this]
      exact hbdd.image e.symm.toContinuousLinearMap
    exact hpre.subset hsub
  contMDiff := by
    intro p₀
    rw [contMDiffAt_section]
    have heq : (fun y : RiemSpace g =>
        (trivializationAt (Space →L[ℝ] Space →L[ℝ] ℝ)
          (fun x : RiemSpace g =>
            TangentSpace (𝓘(ℝ, Space)) x →L[ℝ] TangentSpace (𝓘(ℝ, Space)) x →L[ℝ] ℝ) p₀
          ⟨y, fiberInner y⟩).2) = fun y : RiemSpace g => g y.val := by
      funext y
      ext u v
      have hy : y ∈ (trivializationAt Space (TangentSpace (𝓘(ℝ, Space))) p₀).baseSet := by
        rw [trivializationAt_eq p₀ y]
        exact FiberBundle.mem_baseSet_trivializationAt' y
      simp only [hom_trivializationAt_apply]
      rw [inCoordinates_apply_eq₂ hy hy (Set.mem_univ _)]
      have hlr : (trivializationAt Space (TangentSpace (𝓘(ℝ, Space))) p₀).linearMapAt ℝ y
          ((trivializationAt Space (TangentSpace (𝓘(ℝ, Space))) p₀).symm y u) = u := by
        simp [Trivialization.linearMapAt_apply]
      have hlr2 : (trivializationAt Space (TangentSpace (𝓘(ℝ, Space))) p₀).linearMapAt ℝ y
          ((trivializationAt Space (TangentSpace (𝓘(ℝ, Space))) p₀).symm y v) = v := by
        simp [Trivialization.linearMapAt_apply]
      have htr : (trivializationAt ℝ (Bundle.Trivial (RiemSpace g) ℝ) p₀).linearMapAt ℝ y =
          LinearMap.id := by
        simp [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization]
      change (trivializationAt ℝ (Bundle.Trivial (RiemSpace g) ℝ) p₀).linearMapAt ℝ y
          (fiberInner y ((trivializationAt Space (TangentSpace (𝓘(ℝ, Space))) p₀).symm y u)
            ((trivializationAt Space (TangentSpace (𝓘(ℝ, Space))) p₀).symm y v)) =
        g y.val u v
      rw [htr, LinearMap.id_apply, fiberInner_apply]
      have ht : ∀ w, tangentEquiv y w =
          (trivializationAt Space (TangentSpace (𝓘(ℝ, Space))) p₀).linearMapAt ℝ y w := by
        intro w
        simp [tangentEquiv, trivializationAt_eq y p₀]
      rw [ht, ht, hlr, hlr2]
    rw [heq]
    have hval : ContMDiffAt (𝓘(ℝ, Space)) (𝓘(ℝ, Space)) ∞ RiemSpace.val p₀ := by
      rw [contMDiffAt_iff]
      refine ⟨RiemSpace.homeomorph.continuous.continuousAt, ?_⟩
      simpa [chartAt_eq, chartAt_self_eq, RiemSpace.homeomorph, RiemSpace.equiv] using
        contDiffWithinAt_id
    exact (hg.smooth.contMDiff.contMDiffAt).comp p₀ hval
instance instRiemannianBundle [IsSmoothMetric g] :
    RiemannianBundle (fun p : RiemSpace g => TangentSpace (𝓘(ℝ, Space)) p) :=
  ⟨(contMDiffRiemMetric (g := g)).toRiemannianMetric⟩
instance instIsContMDiffRiemannianBundle [IsSmoothMetric g] :
    IsContMDiffRiemannianBundle (𝓘(ℝ, Space)) ∞ Space
      (fun p : RiemSpace g => TangentSpace (𝓘(ℝ, Space)) p) :=
  inferInstance
instance instIsContinuousRiemannianBundle [IsSmoothMetric g] :
    IsContinuousRiemannianBundle Space
      (fun p : RiemSpace g => TangentSpace (𝓘(ℝ, Space)) p) :=
  ⟨(contMDiffRiemMetric (g := g)).inner,
    (contMDiffRiemMetric (g := g)).contMDiff.continuous, fun _ _ _ => rfl⟩
abbrev riemEMetricSpace [IsSmoothMetric g] : EMetricSpace (RiemSpace g) :=
  EMetricSpace.ofRiemannianMetric (𝓘(ℝ, Space)) (RiemSpace g)
lemma inner_tangent_eq [IsSmoothMetric g] (p : RiemSpace g)
    (u v : TangentSpace (𝓘(ℝ, Space)) p) :
    inner ℝ u v = g p.val (tangentEquiv p u) (tangentEquiv p v) :=
  rfl
lemma norm_tangent_eq [IsSmoothMetric g] (p : RiemSpace g)
    (u : TangentSpace (𝓘(ℝ, Space)) p) :
    ‖u‖ = √(g p.val (tangentEquiv p u) (tangentEquiv p u)) := by
  rw [norm_eq_sqrt_real_inner, inner_tangent_eq]
lemma tangentEquiv_mfderivWithin_mk [IsSmoothMetric g] {γ : ℝ → Space} {s : Set ℝ} {t : ℝ}
    (hγ : DifferentiableWithinAt ℝ γ s t) (hs : UniqueDiffWithinAt ℝ s t) :
    tangentEquiv (RiemSpace.mk (g := g) (γ t))
      (mfderivWithin (𝓘(ℝ, ℝ)) (𝓘(ℝ, Space)) (RiemSpace.mk ∘ γ) s t 1) =
    derivWithin γ s t := by
  let p : RiemSpace g := RiemSpace.mk (γ t)
  have h1 : MDifferentiableWithinAt (𝓘(ℝ, ℝ)) (𝓘(ℝ, Space)) (RiemSpace.mk (g := g) ∘ γ) s t := by
    rw [mdifferentiableWithinAt_iff]
    refine ⟨RiemSpace.homeomorph.symm.continuous.continuousAt.comp_continuousWithinAt
      hγ.continuousWithinAt, ?_⟩
    simpa [chartAt_eq, chartAt_self_eq, RiemSpace.homeomorph, RiemSpace.equiv] using hγ
  have hmem : p ∈ (chartAt Space p).source := mem_chart_source _ _
  have h2 : MDifferentiableAt (𝓘(ℝ, Space)) (𝓘(ℝ, Space)) (extChartAt (𝓘(ℝ, Space)) p) p :=
    mdifferentiableAt_extChartAt hmem
  have hcomp := mfderiv_comp_mfderivWithin (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Space)) (I'' := 𝓘(ℝ, Space))
    t h2 h1 (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hs)
  have htriv := TangentBundle.continuousLinearMapAt_trivializationAt
    (I := 𝓘(ℝ, Space)) (x₀ := p) (x := p) hmem
  have h1eq : tangentEquiv p (mfderivWithin (𝓘(ℝ, ℝ)) (𝓘(ℝ, Space)) (RiemSpace.mk ∘ γ) s t 1) =
      (Trivialization.continuousLinearMapAt ℝ
        (trivializationAt Space (TangentSpace (𝓘(ℝ, Space))) p) p)
        (mfderivWithin (𝓘(ℝ, ℝ)) (𝓘(ℝ, Space)) (RiemSpace.mk ∘ γ) s t 1) := by
    simp [tangentEquiv, Trivialization.continuousLinearMapAt_apply]
  have hv := congrArg (fun L => L (mfderivWithin (𝓘(ℝ, ℝ)) (𝓘(ℝ, Space))
    (RiemSpace.mk ∘ γ) s t 1)) htriv
  have hc1 := congrArg (fun L => L 1) hcomp
  have hfun : (extChartAt (𝓘(ℝ, Space)) p ∘ (RiemSpace.mk (g := g) ∘ γ)) = γ := rfl
  have hmf : (mfderivWithin (𝓘(ℝ, ℝ)) (𝓘(ℝ, Space)) γ s t) 1 = (fderivWithin ℝ γ s t) 1 :=
    congrFun (congrArg DFunLike.coe (mfderivWithin_eq_fderivWithin (f := γ) (s := s) (x := t))) 1
  have hstep3 : (mfderivWithin (𝓘(ℝ, ℝ)) (𝓘(ℝ, Space)) γ s t) 1 = derivWithin γ s t := by
    rw [hmf]
    exact fderivWithin_derivWithin
  have hmid : (mfderiv (𝓘(ℝ, Space)) (𝓘(ℝ, Space)) (extChartAt (𝓘(ℝ, Space)) p) p)
      (mfderivWithin (𝓘(ℝ, ℝ)) (𝓘(ℝ, Space)) (RiemSpace.mk ∘ γ) s t 1) = derivWithin γ s t := by
    have hc2 : (mfderiv (𝓘(ℝ, Space)) (𝓘(ℝ, Space)) (extChartAt (𝓘(ℝ, Space)) p) p)
        (mfderivWithin (𝓘(ℝ, ℝ)) (𝓘(ℝ, Space)) (RiemSpace.mk ∘ γ) s t 1) =
        (mfderivWithin (𝓘(ℝ, ℝ)) (𝓘(ℝ, Space))
          (extChartAt (𝓘(ℝ, Space)) p ∘ (RiemSpace.mk ∘ γ)) s t) 1 := hc1.symm
    rw [hc2, hfun]
    exact hstep3
  exact (h1eq.trans hv).trans hmid
lemma pathELength_mk_eq [IsSmoothMetric g] {γ : ℝ → Space} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContDiffOn ℝ 1 γ (Icc a b)) :
    pathELength (𝓘(ℝ, Space)) (RiemSpace.mk (g := g) ∘ γ) a b =
      ENNReal.ofReal (∫ t in a..b, √(g (γ t) (derivWithin γ (Icc a b) t) (derivWithin γ (Icc a b) t))) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  rw [pathELength_eq_lintegral_mfderivWithin_Icc]
  have hf : ∀ t ∈ Icc a b,
      ‖mfderivWithin (𝓘(ℝ, ℝ)) (𝓘(ℝ, Space)) (RiemSpace.mk (g := g) ∘ γ) (Icc a b) t 1‖ₑ =
      ENNReal.ofReal √(g (γ t) (derivWithin γ (Icc a b) t) (derivWithin γ (Icc a b) t)) := by
    intro t ht
    rw [enorm_eq_nnnorm, ← ENNReal.ofReal_coe_nnreal, coe_nnnorm, norm_tangent_eq]
    dsimp only [Function.comp_apply]
    rw [tangentEquiv_mfderivWithin_mk ((hγ.differentiableOn one_ne_zero) t ht)
      (uniqueDiffOn_Icc hlt t ht)]
  rw [setLIntegral_congr_fun measurableSet_Icc hf]
  have hcont_d : ContinuousOn (derivWithin γ (Icc a b)) (Icc a b) := by
    have h1 := hγ.continuousOn_fderivWithin (uniqueDiffOn_Icc hlt) le_rfl
    have h2 : derivWithin γ (Icc a b) = fun t => fderivWithin ℝ γ (Icc a b) t 1 := by
      funext t; exact (fderivWithin_derivWithin).symm
    rw [h2]
    exact (ContinuousLinearMap.apply ℝ Space 1).continuous.comp_continuousOn h1
  have hcont_g : ContinuousOn
      (fun t => √(g (γ t) (derivWithin γ (Icc a b) t) (derivWithin γ (Icc a b) t))) (Icc a b) := by
    have hg1 : ContinuousOn (fun t => g (γ t)) (Icc a b) :=
      IsSmoothMetric.smooth.continuous.comp_continuousOn hγ.continuousOn
    have hg2 : ContinuousOn (fun t => g (γ t) (derivWithin γ (Icc a b) t)) (Icc a b) :=
      isBoundedBilinearMap_apply.continuous.comp_continuousOn (hg1.prodMk hcont_d)
    have hg3 : ContinuousOn
        (fun t => g (γ t) (derivWithin γ (Icc a b) t) (derivWithin γ (Icc a b) t)) (Icc a b) :=
      isBoundedBilinearMap_apply.continuous.comp_continuousOn (hg2.prodMk hcont_d)
    exact Real.continuous_sqrt.comp_continuousOn hg3
  rw [intervalIntegral.integral_of_le hab]
  rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal]
  · rw [MeasureTheory.restrict_Ioc_eq_restrict_Icc]
  · exact hcont_g.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · exact Filter.Eventually.of_forall (fun _ => Real.sqrt_nonneg _)
lemma riemannianEDist_ne_top [IsSmoothMetric g] (x y : RiemSpace g) :
    riemannianEDist (𝓘(ℝ, Space)) x y ≠ ⊤ := by
  let γ : ℝ → Space := ContinuousAffineMap.lineMap (R := ℝ) x.val y.val
  have hγ : ContDiffOn ℝ 1 γ (Icc 0 1) :=
    (ContinuousAffineMap.contDiff _).contDiffOn
  have hγM : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Space)) 1 (RiemSpace.mk (g := g) ∘ γ) (Icc 0 1) := by
    rw [contMDiffOn_iff]
    refine ⟨RiemSpace.homeomorph.symm.continuous.comp_continuousOn hγ.continuousOn, ?_⟩
    intro x' y'
    simpa [chartAt_eq, chartAt_self_eq, RiemSpace.homeomorph, RiemSpace.equiv] using hγ
  have hle : riemannianEDist (𝓘(ℝ, Space)) x y ≤
      pathELength (𝓘(ℝ, Space)) (RiemSpace.mk (g := g) ∘ γ) 0 1 := by
    apply riemannianEDist_le_pathELength hγM
    · cases x; simp [γ, ContinuousAffineMap.coe_lineMap_eq]
    · cases y; simp [γ, ContinuousAffineMap.coe_lineMap_eq]
    · exact zero_le_one
  rw [pathELength_mk_eq zero_le_one hγ] at hle
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
instance instMetricSpace [IsSmoothMetric g] : MetricSpace (RiemSpace g) :=
  @EMetricSpace.toMetricSpace (RiemSpace g) (riemEMetricSpace (g := g))
    (riemannianEDist_ne_top (g := g))
instance instIsRiemannianManifold [IsSmoothMetric g] :
    IsRiemannianManifold (𝓘(ℝ, Space)) (RiemSpace g) :=
  ⟨fun _ _ => rfl⟩
lemma contMDiffOn_mk_iff {γ : ℝ → Space} {s : Set ℝ} {n : ℕ∞ω} :
    ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Space)) n (RiemSpace.mk (g := g) ∘ γ) s ↔ ContDiffOn ℝ n γ s := by
  constructor
  · intro h
    have hval : ContMDiff (𝓘(ℝ, Space)) (𝓘(ℝ, Space)) n (RiemSpace.val (g := g)) := by
      intro p
      rw [contMDiffAt_iff]
      refine ⟨RiemSpace.homeomorph.continuous.continuousAt, ?_⟩
      simpa [chartAt_eq, chartAt_self_eq, RiemSpace.homeomorph, RiemSpace.equiv] using
        contDiffWithinAt_id
    have hcomp := hval.comp_contMDiffOn h
    rwa [val_comp_mk_comp, contMDiffOn_iff_contDiffOn] at hcomp
  · intro h
    rw [contMDiffOn_iff]
    refine ⟨RiemSpace.homeomorph.symm.continuous.comp_continuousOn h.continuousOn, ?_⟩
    intro x' y'
    simpa [chartAt_eq, chartAt_self_eq, RiemSpace.homeomorph, RiemSpace.equiv] using h
lemma contMDiff_mk_iff {γ : ℝ → Space} {n : ℕ∞ω} :
    ContMDiff (𝓘(ℝ, ℝ)) (𝓘(ℝ, Space)) n (RiemSpace.mk (g := g) ∘ γ) ↔ ContDiff ℝ n γ := by
  rw [← contMDiffOn_univ, contMDiffOn_mk_iff, contDiffOn_univ]
lemma dist_mk_le_integral [IsSmoothMetric g] {γ : ℝ → Space} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContDiffOn ℝ 1 γ (Icc a b)) :
    dist (RiemSpace.mk (g := g) (γ a)) (RiemSpace.mk (γ b)) ≤
      ∫ t in a..b, √(g (γ t) (derivWithin γ (Icc a b) t) (derivWithin γ (Icc a b) t)) := by
  have hle : edist (RiemSpace.mk (g := g) (γ a)) (RiemSpace.mk (γ b)) ≤
      pathELength (𝓘(ℝ, Space)) (RiemSpace.mk (g := g) ∘ γ) a b :=
    riemannianEDist_le_pathELength (contMDiffOn_mk_iff.mpr hγ) rfl rfl hab
  rw [pathELength_mk_eq hab hγ, edist_dist] at hle
  have hnn : 0 ≤ ∫ t in a..b,
      √(g (γ t) (derivWithin γ (Icc a b) t) (derivWithin γ (Icc a b) t)) :=
    intervalIntegral.integral_nonneg hab (fun _ _ => Real.sqrt_nonneg _)
  exact (ENNReal.ofReal_le_ofReal_iff hnn).mp hle
lemma dist_mk_le_integral_deriv [IsSmoothMetric g] {γ : ℝ → Space} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContDiff ℝ 1 γ) :
    dist (RiemSpace.mk (g := g) (γ a)) (RiemSpace.mk (γ b)) ≤
      ∫ t in a..b, √(g (γ t) (deriv γ t) (deriv γ t)) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have h := dist_mk_le_integral (g := g) hab hγ.contDiffOn
  refine h.trans_eq ?_
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hab] at ht
  dsimp only
  rw [(hγ.differentiable one_ne_zero t).derivWithin (uniqueDiffOn_Icc hlt t ht)]
lemma exists_path_integral_lt_of_dist_lt [IsSmoothMetric g] {x y : Space} {r : ℝ}
    (hr : dist (RiemSpace.mk (g := g) x) (RiemSpace.mk y) < r) :
    ∃ γ : ℝ → Space, γ 0 = x ∧ γ 1 = y ∧ ContDiff ℝ 1 γ ∧
      (∫ t in (0 : ℝ)..1, √(g (γ t) (deriv γ t) (deriv γ t))) < r := by
  have hrpos : 0 < r := lt_of_le_of_lt dist_nonneg hr
  have hed : riemannianEDist (𝓘(ℝ, Space)) (RiemSpace.mk (g := g) x) (RiemSpace.mk y) <
      ENNReal.ofReal r := by
    change edist (RiemSpace.mk (g := g) x) (RiemSpace.mk y) < ENNReal.ofReal r
    rw [edist_dist]
    exact ENNReal.ofReal_lt_ofReal_iff hrpos |>.mpr hr
  obtain ⟨γM, h0, h1, hγM, hlen, -, -⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hed zero_lt_one
  let γ : ℝ → Space := RiemSpace.val ∘ γM
  have hγMeq : γM = RiemSpace.mk (g := g) ∘ γ := by funext t; simp [γ]
  have hγ : ContDiff ℝ 1 γ := contMDiff_mk_iff.mp (hγMeq ▸ hγM)
  refine ⟨γ, congrArg RiemSpace.val h0, congrArg RiemSpace.val h1, hγ, ?_⟩
  rw [hγMeq, pathELength_mk_eq zero_le_one hγ.contDiffOn] at hlen
  have hcongr : (∫ t in (0 : ℝ)..1, √(g (γ t) (derivWithin γ (Icc 0 1) t) (derivWithin γ (Icc 0 1) t))) =
      ∫ t in (0 : ℝ)..1, √(g (γ t) (deriv γ t) (deriv γ t)) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    dsimp only
    rw [(hγ.differentiable one_ne_zero t).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
  rw [hcongr] at hlen
  exact (ENNReal.ofReal_lt_ofReal_iff hrpos).mp hlen
def homeomorphULift.{u} : ULift.{u} (RiemSpace g) ≃ₜ Space :=
  Homeomorph.ulift.trans RiemSpace.homeomorph
lemma transOpenPartialHomeomorph_symm_trans {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (e : X ≃ₜ Y) (c₁ c₂ : OpenPartialHomeomorph Y Z) :
    (e.transOpenPartialHomeomorph c₁).symm.trans (e.transOpenPartialHomeomorph c₂) =
      c₁.symm.trans c₂ := by
  rw [Homeomorph.transOpenPartialHomeomorph_eq_trans, Homeomorph.transOpenPartialHomeomorph_eq_trans]
  ext x
  · simp [Homeomorph.toOpenPartialHomeomorph]
  · simp [Homeomorph.toOpenPartialHomeomorph]
  · simp [Homeomorph.toOpenPartialHomeomorph]
abbrev chartedSpaceOfHomeomorph {H X Y : Type*} [TopologicalSpace H] [TopologicalSpace X]
    [TopologicalSpace Y] [ChartedSpace H Y] (e : X ≃ₜ Y) : ChartedSpace H X where
  atlas := (fun c => e.transOpenPartialHomeomorph c) '' atlas H Y
  chartAt x := e.transOpenPartialHomeomorph (chartAt H (e x))
  mem_chart_source x := by
    simp [Homeomorph.transOpenPartialHomeomorph, mem_chart_source]
  chart_mem_atlas x := ⟨chartAt H (e x), chart_mem_atlas H (e x), rfl⟩
lemma isManifold_chartedSpaceOfHomeomorph {E H X Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
    [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I n Y]
    (e : X ≃ₜ Y) :
    @IsManifold ℝ _ E _ _ H _ I n X _ (chartedSpaceOfHomeomorph e) := by
  let _ : ChartedSpace H X := chartedSpaceOfHomeomorph e
  refine @IsManifold.mk' _ _ _ _ _ _ _ _ _ _ _ (id _) ⟨?_⟩
  rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
  rw [transOpenPartialHomeomorph_symm_trans]
  exact HasGroupoid.compatible (G := contDiffGroupoid n I) hc₁ hc₂
lemma mem_maximalAtlas_chartedSpaceOfHomeomorph {E H X Y : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
    [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I n Y]
    (e : X ≃ₜ Y) {c : OpenPartialHomeomorph Y H} (hc : c ∈ (contDiffGroupoid n I).maximalAtlas Y) :
    letI : ChartedSpace H X := chartedSpaceOfHomeomorph e
    e.transOpenPartialHomeomorph c ∈ (contDiffGroupoid n I).maximalAtlas X := by
  let _ : ChartedSpace H X := chartedSpaceOfHomeomorph e
  intro c' hc'
  rcases hc' with ⟨c₀, hc₀, rfl⟩
  constructor
  · rw [transOpenPartialHomeomorph_symm_trans]
    exact (hc c₀ hc₀).1
  · rw [transOpenPartialHomeomorph_symm_trans]
    exact (hc c₀ hc₀).2
theorem ulift_transfer.{u} [hg : IsSmoothMetric g]
    (hCAT : LocallyCATZero (RiemSpace g))
    {K : Set (RiemSpace g)} (hKc : IsCompact K) (hKi : (interior K).Nonempty)
    (hKconv : GeodesicallyConvex dist K) (hKC1 : IsCOneSurface (frontier K)) :
    ∃ (M : Type u) (_ : MetricSpace M) (_ : ChartedSpace Space M)
      (_ : IsManifold (𝓘(ℝ, Space)) ∞ M)
      (_ : RiemannianBundle (fun p : M => TangentSpace (𝓘(ℝ, Space)) p))
      (_ : IsContMDiffRiemannianBundle (𝓘(ℝ, Space)) ∞ Space
        (fun p : M => TangentSpace (𝓘(ℝ, Space)) p))
      (_ : IsRiemannianManifold (𝓘(ℝ, Space)) M)
      (Ku : Set M) (eu : ↥(frontier Ku) ≃ ↥(frontier K)),
      LocallyCATZero M ∧ IsCompact Ku ∧ (interior Ku).Nonempty ∧ GeodesicallyConvex dist Ku ∧
        IsCOneSurface (frontier Ku) ∧
        ∀ x y, surfaceEDist (frontier Ku) x y = surfaceEDist (frontier K) (eu x) (eu y) := by
  let MU : Type u := ULift.{u} (RiemSpace g)
  let iMetric : MetricSpace MU := inferInstance
  let iChart : ChartedSpace Space MU :=
    (homeomorphULift (g := g)).toOpenPartialHomeomorph.singletonChartedSpace rfl
  let iManif : IsManifold (𝓘(ℝ, Space)) ∞ MU :=
    (homeomorphULift (g := g)).toOpenPartialHomeomorph.isManifold_singleton rfl
  let iManif1 : IsManifold (𝓘(ℝ, Space)) 1 MU :=
    (homeomorphULift (g := g)).toOpenPartialHomeomorph.isManifold_singleton rfl
  let tEquivU : ∀ p : MU, TangentSpace (𝓘(ℝ, Space)) p ≃L[ℝ] Space := fun p =>
    (trivializationAt Space (TangentSpace (𝓘(ℝ, Space))) p).continuousLinearEquivAt ℝ p
      (FiberBundle.mem_baseSet_trivializationAt' p)
  have htrivU_eq : ∀ p q : MU,
      trivializationAt Space (TangentSpace (𝓘(ℝ, Space))) p =
        trivializationAt Space (TangentSpace (𝓘(ℝ, Space))) q := fun _ _ => rfl
  let fInnerU : ∀ p : MU,
      TangentSpace (𝓘(ℝ, Space)) p →L[ℝ] TangentSpace (𝓘(ℝ, Space)) p →L[ℝ] ℝ := fun p =>
    ((tEquivU p).symm.arrowCongr
      ((tEquivU p).symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))) (g p.down.val)
  let cMetricU : Bundle.ContMDiffRiemannianMetric (𝓘(ℝ, Space)) ∞ Space
      (fun p : MU => TangentSpace (𝓘(ℝ, Space)) p) :=
    { inner := fInnerU
      symm := fun p u v => hg.symm p.down.val (tEquivU p u) (tEquivU p v)
      pos := fun p u hu => hg.pos p.down.val (tEquivU p u) (fun h0 =>
        hu ((tEquivU p).map_eq_zero_iff.mp h0))
      isVonNBounded := fun p => by
        obtain ⟨m, hm, hlb⟩ := RiemCalc.exists_pos_lower_bound (g := g) p.down.val
        let e := tEquivU p
        have hsub : {v : TangentSpace (𝓘(ℝ, Space)) p | fInnerU p v v < 1} ⊆
            e ⁻¹' Metric.ball (0 : Space) (1 / √m) := by
          intro v hv
          simp only [Set.mem_ofPred_eq] at hv
          simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right]
          have h1 : m * ‖e v‖ ^ 2 < 1 := (hlb (e v)).trans_lt hv
          have h2 : ‖e v‖ ^ 2 < (1 / √m) ^ 2 := by
            rw [div_pow, one_pow, Real.sq_sqrt hm.le, lt_div_iff₀ hm]
            linarith
          have h3 : |‖e v‖| < |1 / √m| := sq_lt_sq.mp h2
          rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos (by positivity)] at h3
        have hpre : Bornology.IsVonNBounded ℝ (e ⁻¹' Metric.ball (0 : Space) (1 / √m)) := by
          have : e ⁻¹' Metric.ball (0 : Space) (1 / √m) =
              e.symm '' Metric.ball (0 : Space) (1 / √m) := by
            ext v
            simp only [Set.mem_preimage, Set.mem_image]
            exact ⟨fun hv => ⟨e v, hv, e.symm_apply_apply v⟩,
              fun ⟨x, hx, hxv⟩ => by rw [← hxv, e.apply_symm_apply]; exact hx⟩
          rw [this]
          exact (NormedSpace.isVonNBounded_ball ℝ Space (1 / √m)).image e.symm.toContinuousLinearMap
        exact hpre.subset hsub
      contMDiff := by
        intro p₀
        rw [contMDiffAt_section]
        have heq : (fun y : MU =>
            (trivializationAt (Space →L[ℝ] Space →L[ℝ] ℝ)
              (fun x : MU =>
                TangentSpace (𝓘(ℝ, Space)) x →L[ℝ] TangentSpace (𝓘(ℝ, Space)) x →L[ℝ] ℝ) p₀
              ⟨y, fInnerU y⟩).2) = fun y : MU => g y.down.val := by
          funext y
          ext u v
          have hy : y ∈ (trivializationAt Space (TangentSpace (𝓘(ℝ, Space))) p₀).baseSet := by
            rw [htrivU_eq p₀ y]
            exact FiberBundle.mem_baseSet_trivializationAt' y
          simp only [hom_trivializationAt_apply]
          rw [inCoordinates_apply_eq₂ hy hy (Set.mem_univ _)]
          have hlr : (trivializationAt Space (TangentSpace (𝓘(ℝ, Space))) p₀).linearMapAt ℝ y
              ((trivializationAt Space (TangentSpace (𝓘(ℝ, Space))) p₀).symm y u) = u := by
            simp [Trivialization.linearMapAt_apply]
          have hlr2 : (trivializationAt Space (TangentSpace (𝓘(ℝ, Space))) p₀).linearMapAt ℝ y
              ((trivializationAt Space (TangentSpace (𝓘(ℝ, Space))) p₀).symm y v) = v := by
            simp [Trivialization.linearMapAt_apply]
          have htr : (trivializationAt ℝ (Bundle.Trivial MU ℝ) p₀).linearMapAt ℝ y =
              LinearMap.id := by
            simp [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization]
          change (trivializationAt ℝ (Bundle.Trivial MU ℝ) p₀).linearMapAt ℝ y
              (fInnerU y ((trivializationAt Space (TangentSpace (𝓘(ℝ, Space))) p₀).symm y u)
                ((trivializationAt Space (TangentSpace (𝓘(ℝ, Space))) p₀).symm y v)) =
            g y.down.val u v
          rw [htr, LinearMap.id_apply]
          change g y.down.val
              (tEquivU y ((trivializationAt Space (TangentSpace (𝓘(ℝ, Space))) p₀).symm y u))
              (tEquivU y ((trivializationAt Space (TangentSpace (𝓘(ℝ, Space))) p₀).symm y v)) =
            g y.down.val u v
          have ht : ∀ w, tEquivU y w =
              (trivializationAt Space (TangentSpace (𝓘(ℝ, Space))) p₀).linearMapAt ℝ y w := by
            intro w
            simp [tEquivU, htrivU_eq y p₀]
          rw [ht, ht, hlr, hlr2]
        rw [heq]
        have hval : ContMDiffAt (𝓘(ℝ, Space)) (𝓘(ℝ, Space)) ∞ (fun y : MU => y.down.val) p₀ := by
          rw [contMDiffAt_iff]
          refine ⟨(homeomorphULift (g := g)).continuous.continuousAt, ?_⟩
          have hfun : ((fun y : MU => y.down.val) ∘ (Homeomorph.ulift.symm ∘ RiemSpace.mk)) = id :=
            rfl
          simpa [iChart, chartAt_self_eq, homeomorphULift, RiemSpace.homeomorph,
            RiemSpace.equiv, hfun] using contDiffWithinAt_id
        exact (hg.smooth.contMDiff.contMDiffAt).comp p₀ hval }
  let iRiemB : RiemannianBundle (fun p : MU => TangentSpace (𝓘(ℝ, Space)) p) :=
    ⟨cMetricU.toRiemannianMetric⟩
  let iContMDiffB : IsContMDiffRiemannianBundle (𝓘(ℝ, Space)) ∞ Space
      (fun p : MU => TangentSpace (𝓘(ℝ, Space)) p) :=
    ⟨cMetricU.inner, cMetricU.contMDiff, fun _ _ _ => rfl⟩
  have hpathU : ∀ (γ : ℝ → Space) (a b : ℝ), a ≤ b → ContDiffOn ℝ 1 γ (Icc a b) →
      pathELength (𝓘(ℝ, Space)) (fun t => ULift.up (RiemSpace.mk (g := g) (γ t))) a b =
        pathELength (𝓘(ℝ, Space)) (RiemSpace.mk (g := g) ∘ γ) a b := by
    intro γ a b hab hγ
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    rw [pathELength_mk_eq hab hγ, pathELength_eq_lintegral_mfderivWithin_Icc]
    have hteq : ∀ t ∈ Icc a b,
        tEquivU (ULift.up (RiemSpace.mk (g := g) (γ t)))
          (mfderivWithin (𝓘(ℝ, ℝ)) (𝓘(ℝ, Space))
            (fun s => ULift.up (RiemSpace.mk (g := g) (γ s))) (Icc a b) t 1) =
        derivWithin γ (Icc a b) t := by
      intro t ht
      let p : MU := ULift.up (RiemSpace.mk (g := g) (γ t))
      have hγt : DifferentiableWithinAt ℝ γ (Icc a b) t := (hγ.differentiableOn one_ne_zero) t ht
      have h1 : MDifferentiableWithinAt (𝓘(ℝ, ℝ)) (𝓘(ℝ, Space))
          (fun s => ULift.up (RiemSpace.mk (g := g) (γ s))) (Icc a b) t := by
        rw [mdifferentiableWithinAt_iff]
        refine ⟨(homeomorphULift (g := g)).symm.continuous.continuousAt.comp_continuousWithinAt
          hγt.continuousWithinAt, ?_⟩
        change DifferentiableWithinAt ℝ γ (id ⁻¹' Icc a b ∩ range id) t
        simpa using hγt
      have hmem : p ∈ (chartAt Space p).source := mem_chart_source _ _
      have h2 : MDifferentiableAt (𝓘(ℝ, Space)) (𝓘(ℝ, Space)) (extChartAt (𝓘(ℝ, Space)) p) p :=
        mdifferentiableAt_extChartAt hmem
      have hcomp := mfderiv_comp_mfderivWithin (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, Space))
        (I'' := 𝓘(ℝ, Space)) t h2 h1
        (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (uniqueDiffOn_Icc hlt t ht))
      have htriv := TangentBundle.continuousLinearMapAt_trivializationAt
        (I := 𝓘(ℝ, Space)) (x₀ := p) (x := p) hmem
      have hs1 : tEquivU p (mfderivWithin (𝓘(ℝ, ℝ)) (𝓘(ℝ, Space))
            (fun s => ULift.up (RiemSpace.mk (g := g) (γ s))) (Icc a b) t 1) =
          (Trivialization.continuousLinearMapAt ℝ
            (trivializationAt Space (TangentSpace (𝓘(ℝ, Space))) p) p)
            (mfderivWithin (𝓘(ℝ, ℝ)) (𝓘(ℝ, Space))
              (fun s => ULift.up (RiemSpace.mk (g := g) (γ s))) (Icc a b) t 1) := by
        simp [tEquivU, Trivialization.continuousLinearMapAt_apply]
      have hv := congrArg (fun L => L (mfderivWithin (𝓘(ℝ, ℝ)) (𝓘(ℝ, Space))
        (fun s => ULift.up (RiemSpace.mk (g := g) (γ s))) (Icc a b) t 1)) htriv
      have hc1 := congrArg (fun L => L 1) hcomp
      have hfun : (extChartAt (𝓘(ℝ, Space)) p ∘
          (fun s => ULift.up (RiemSpace.mk (g := g) (γ s)))) = γ := rfl
      have hmf : (mfderivWithin (𝓘(ℝ, ℝ)) (𝓘(ℝ, Space)) γ (Icc a b) t) 1 =
          (fderivWithin ℝ γ (Icc a b) t) 1 :=
        congrFun (congrArg DFunLike.coe
          (mfderivWithin_eq_fderivWithin (f := γ) (s := Icc a b) (x := t))) 1
      have hs3 : (mfderivWithin (𝓘(ℝ, ℝ)) (𝓘(ℝ, Space)) γ (Icc a b) t) 1 =
          derivWithin γ (Icc a b) t := by
        rw [hmf]
        exact fderivWithin_derivWithin
      have hmid : (mfderiv (𝓘(ℝ, Space)) (𝓘(ℝ, Space)) (extChartAt (𝓘(ℝ, Space)) p) p)
          (mfderivWithin (𝓘(ℝ, ℝ)) (𝓘(ℝ, Space))
            (fun s => ULift.up (RiemSpace.mk (g := g) (γ s))) (Icc a b) t 1) =
          derivWithin γ (Icc a b) t := by
        have hc2 : (mfderiv (𝓘(ℝ, Space)) (𝓘(ℝ, Space)) (extChartAt (𝓘(ℝ, Space)) p) p)
            (mfderivWithin (𝓘(ℝ, ℝ)) (𝓘(ℝ, Space))
              (fun s => ULift.up (RiemSpace.mk (g := g) (γ s))) (Icc a b) t 1) =
            (mfderivWithin (𝓘(ℝ, ℝ)) (𝓘(ℝ, Space))
              (extChartAt (𝓘(ℝ, Space)) p ∘ (fun s => ULift.up (RiemSpace.mk (g := g) (γ s))))
              (Icc a b) t) 1 := hc1.symm
        rw [hc2, hfun]
        exact hs3
      exact (hs1.trans hv).trans hmid
    have hf : ∀ t ∈ Icc a b,
        ‖mfderivWithin (𝓘(ℝ, ℝ)) (𝓘(ℝ, Space))
          (fun s => ULift.up (RiemSpace.mk (g := g) (γ s))) (Icc a b) t 1‖ₑ =
        ENNReal.ofReal √(g (γ t) (derivWithin γ (Icc a b) t) (derivWithin γ (Icc a b) t)) := by
      intro t ht
      rw [enorm_eq_nnnorm, ← ENNReal.ofReal_coe_nnreal, coe_nnnorm, norm_eq_sqrt_real_inner]
      change ENNReal.ofReal √(g (γ t)
          (tEquivU (ULift.up (RiemSpace.mk (g := g) (γ t)))
            (mfderivWithin (𝓘(ℝ, ℝ)) (𝓘(ℝ, Space))
              (fun s => ULift.up (RiemSpace.mk (g := g) (γ s))) (Icc a b) t 1))
          (tEquivU (ULift.up (RiemSpace.mk (g := g) (γ t)))
            (mfderivWithin (𝓘(ℝ, ℝ)) (𝓘(ℝ, Space))
              (fun s => ULift.up (RiemSpace.mk (g := g) (γ s))) (Icc a b) t 1))) = _
      rw [hteq t ht]
    rw [setLIntegral_congr_fun measurableSet_Icc hf]
    have hcont_d : ContinuousOn (derivWithin γ (Icc a b)) (Icc a b) := by
      have h1 := hγ.continuousOn_fderivWithin (uniqueDiffOn_Icc hlt) le_rfl
      have h2 : derivWithin γ (Icc a b) = fun t => fderivWithin ℝ γ (Icc a b) t 1 := by
        funext t; exact (fderivWithin_derivWithin).symm
      rw [h2]
      exact (ContinuousLinearMap.apply ℝ Space 1).continuous.comp_continuousOn h1
    have hcont_g : ContinuousOn
        (fun t => √(g (γ t) (derivWithin γ (Icc a b) t) (derivWithin γ (Icc a b) t))) (Icc a b) := by
      have hg1 : ContinuousOn (fun t => g (γ t)) (Icc a b) :=
        IsSmoothMetric.smooth.continuous.comp_continuousOn hγ.continuousOn
      have hg2 : ContinuousOn (fun t => g (γ t) (derivWithin γ (Icc a b) t)) (Icc a b) :=
        isBoundedBilinearMap_apply.continuous.comp_continuousOn (hg1.prodMk hcont_d)
      have hg3 : ContinuousOn
          (fun t => g (γ t) (derivWithin γ (Icc a b) t) (derivWithin γ (Icc a b) t)) (Icc a b) :=
        isBoundedBilinearMap_apply.continuous.comp_continuousOn (hg2.prodMk hcont_d)
      exact Real.continuous_sqrt.comp_continuousOn hg3
    rw [intervalIntegral.integral_of_le hab]
    rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal]
    · rw [MeasureTheory.restrict_Ioc_eq_restrict_Icc]
    · exact hcont_g.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · exact Filter.Eventually.of_forall (fun _ => Real.sqrt_nonneg _)
  have hcmdU : ∀ (γ : ℝ → Space) (s : Set ℝ),
      ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Space)) 1 (fun t => ULift.up (RiemSpace.mk (g := g) (γ t))) s ↔
        ContDiffOn ℝ 1 γ s := by
    intro γ s
    constructor
    · intro h
      have hval : ContMDiff (𝓘(ℝ, Space)) (𝓘(ℝ, Space)) 1 (fun y : MU => y.down.val) := by
        intro p
        rw [contMDiffAt_iff]
        refine ⟨(homeomorphULift (g := g)).continuous.continuousAt, ?_⟩
        have hfun : ((fun y : MU => y.down.val) ∘ (Homeomorph.ulift.symm ∘ RiemSpace.mk)) = id :=
          rfl
        simpa [iChart, chartAt_self_eq, homeomorphULift, RiemSpace.homeomorph,
          RiemSpace.equiv, hfun] using contDiffWithinAt_id
      have hcomp := hval.comp_contMDiffOn h
      exact contMDiffOn_iff_contDiffOn.mp hcomp
    · intro h
      rw [contMDiffOn_iff]
      refine ⟨(homeomorphULift (g := g)).symm.continuous.comp_continuousOn h.continuousOn, ?_⟩
      intro x' y'
      have hs : ((extChartAt (𝓘(ℝ, ℝ)) x').target ∩
          (extChartAt (𝓘(ℝ, ℝ)) x').symm ⁻¹'
            (s ∩ (fun t => ULift.up (RiemSpace.mk (g := g) (γ t))) ⁻¹'
              (extChartAt (𝓘(ℝ, Space)) y').source)) = s := by
        simp [iChart, homeomorphULift, chartAt_self_eq]
      rw [hs]
      exact h
  let iIsRiemM : IsRiemannianManifold (𝓘(ℝ, Space)) MU := by
    refine ⟨fun x y => le_antisymm ?_ ?_⟩
    · apply le_of_forall_gt
      intro r hr
      rcases exists_lt_of_riemannianEDist_lt hr with ⟨γU, h0, h1, hγU, hlen⟩
      let γ : ℝ → Space := fun t => (γU t).down.val
      have hγUeq : γU = fun t => ULift.up (RiemSpace.mk (g := g) (γ t)) := by
        funext t
        rcases h : γU t with ⟨⟨v⟩⟩
        simp [γ, h]
      have hγ : ContDiffOn ℝ 1 γ (Icc 0 1) := (hcmdU γ (Icc 0 1)).mp (hγUeq ▸ hγU)
      have hle : edist x y ≤ pathELength (𝓘(ℝ, Space)) (RiemSpace.mk (g := g) ∘ γ) 0 1 := by
        change riemannianEDist (𝓘(ℝ, Space)) x.down y.down ≤ _
        exact riemannianEDist_le_pathELength (contMDiffOn_mk_iff.mpr hγ)
          (by simp [γ, h0]) (by simp [γ, h1]) zero_le_one
      rw [← hpathU γ 0 1 zero_le_one hγ, ← hγUeq] at hle
      exact hle.trans_lt hlen
    · apply le_of_forall_gt
      intro r hr
      have hr' : riemannianEDist (𝓘(ℝ, Space)) x.down y.down < r := hr
      rcases exists_lt_of_riemannianEDist_lt hr' with ⟨γM, h0, h1, hγM, hlen⟩
      let γ : ℝ → Space := RiemSpace.val ∘ γM
      have hγMeq : γM = RiemSpace.mk (g := g) ∘ γ := by funext t; simp [γ]
      have hγ : ContDiffOn ℝ 1 γ (Icc 0 1) := contMDiffOn_mk_iff.mp (hγMeq ▸ hγM)
      have hle : riemannianEDist (𝓘(ℝ, Space)) x y ≤
          pathELength (𝓘(ℝ, Space)) (fun t => ULift.up (RiemSpace.mk (g := g) (γ t))) 0 1 :=
        riemannianEDist_le_pathELength ((hcmdU γ (Icc 0 1)).mpr hγ)
          (by cases x with | up a => cases a; simp [γ, h0])
          (by cases y with | up a => cases a; simp [γ, h1]) zero_le_one
      rw [hpathU γ 0 1 zero_le_one hγ, ← hγMeq] at hle
      exact hle.trans_lt hlen
  let Ku : Set MU := ULift.down ⁻¹' K
  have hfr : frontier Ku = ULift.down ⁻¹' frontier K :=
    (Homeomorph.ulift.preimage_frontier K).symm
  let eFr : ↥(frontier Ku) ≃ₜ ↥(frontier K) :=
    { toFun := fun x => ⟨x.1.down, (Set.ext_iff.mp hfr x.1).mp x.2⟩
      invFun := fun x => ⟨ULift.up x.1, by rw [hfr]; exact x.2⟩
      left_inv := fun ⟨⟨_⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl
      continuous_toFun :=
        (continuous_uliftDown.comp continuous_subtype_val).subtype_mk
          (fun x => (Set.ext_iff.mp hfr x.1).mp x.2)
      continuous_invFun :=
        (continuous_uliftUp.comp continuous_subtype_val).subtype_mk
          (fun x => by rw [hfr]; exact x.2) }
  refine ⟨MU, iMetric, iChart, iManif, iRiemB, iContMDiffB, iIsRiemM, Ku, eFr.toEquiv,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro o
    obtain ⟨r, hr, hconv, hcat⟩ := hCAT o.down
    refine ⟨r, hr, ?_, ?_⟩
    · intro x hx y hy
      obtain ⟨γ, hseg, hmem⟩ := hconv x.down hx y.down hy
      exact ⟨fun t => ULift.up (γ t),
        ⟨by cases x; exact congrArg ULift.up hseg.1,
         by cases y; exact congrArg ULift.up hseg.2.1,
         fun s t => hseg.2.2 s t⟩,
        fun t => hmem t⟩
    · intro p hp x hx y hy γ hseg hmem t
      have hseg' : IsSegment dist x.down y.down (fun u => (γ u).down) :=
        ⟨congrArg ULift.down hseg.1, congrArg ULift.down hseg.2.1, fun s u => hseg.2.2 s u⟩
      exact hcat p.down hp x.down hx y.down hy (fun u => (γ u).down) hseg'
        (fun u => hmem u) t
  · exact Homeomorph.ulift.isCompact_preimage.mpr hKc
  · obtain ⟨x, hx⟩ := hKi
    have hint : interior Ku = ULift.down ⁻¹' interior K :=
      (Homeomorph.ulift.preimage_interior K).symm
    exact ⟨ULift.up x, by rw [hint]; exact hx⟩
  · intro x hx y hy
    obtain ⟨γ, hseg, hmem⟩ := hKconv x.down hx y.down hy
    exact ⟨fun t => ULift.up (γ t),
      ⟨by cases x; exact congrArg ULift.up hseg.1,
       by cases y; exact congrArg ULift.up hseg.2.1,
       fun s t => hseg.2.2 s t⟩,
      fun t => hmem t⟩
  · obtain ⟨hCh, hM1, hEmb⟩ := hKC1
    let _ := hCh
    let _ : IsManifold (𝓘(ℝ, Plane)) 1 ↥(frontier K) := hM1
    let hChU : ChartedSpace Plane ↥(frontier Ku) := chartedSpaceOfHomeomorph eFr
    refine ⟨hChU, ?_⟩
    refine ⟨isManifold_chartedSpaceOfHomeomorph eFr, ?_, Topology.IsEmbedding.subtypeVal⟩
    obtain ⟨F, _, _, hImm⟩ := hEmb.isImmersion
    refine ⟨F, inferInstance, inferInstance, fun x => ?_⟩
    obtain ⟨φ, ψ, hxφ, hyψ, hφ, hψ, hmap, ⟨equiv, hEqOn⟩⟩ := hImm (eFr x)
    have hφU : eFr.transOpenPartialHomeomorph φ ∈
        (contDiffGroupoid 1 (𝓘(ℝ, Plane))).maximalAtlas ↥(frontier Ku) :=
      mem_maximalAtlas_chartedSpaceOfHomeomorph eFr hφ
    have hψU : Homeomorph.ulift.transOpenPartialHomeomorph ψ ∈
        (contDiffGroupoid 1 (𝓘(ℝ, Space))).maximalAtlas MU := by
      intro c' hc'
      have hc'eq : c' = (homeomorphULift (g := g)).toOpenPartialHomeomorph := hc'
      have h2 : (homeomorphULift (g := g)).toOpenPartialHomeomorph =
          Homeomorph.ulift.transOpenPartialHomeomorph
            (RiemSpace.homeomorph (g := g)).toOpenPartialHomeomorph := by
        ext z <;> simp [homeomorphULift, Homeomorph.transOpenPartialHomeomorph,
          Homeomorph.toOpenPartialHomeomorph]
      rw [hc'eq, h2]
      have hbase : (RiemSpace.homeomorph (g := g)).toOpenPartialHomeomorph ∈
          atlas Space (RiemSpace g) := rfl
      constructor
      · rw [transOpenPartialHomeomorph_symm_trans]
        exact (hψ _ hbase).1
      · rw [transOpenPartialHomeomorph_symm_trans]
        exact (hψ _ hbase).2
    refine ⟨eFr.transOpenPartialHomeomorph φ, Homeomorph.ulift.transOpenPartialHomeomorph ψ,
      ?_, ?_, hφU, hψU, ?_, ⟨equiv, ?_⟩⟩
    · simpa [Homeomorph.transOpenPartialHomeomorph] using hxφ
    · change (x : MU).down ∈ ψ.source
      exact hyψ
    · intro z hz
      simp only [Homeomorph.transOpenPartialHomeomorph, Set.mem_preimage] at hz ⊢
      exact hmap hz
    · intro u hu
      have hu' : u ∈ (φ.extend (𝓘(ℝ, Plane))).target := by
        simpa [Homeomorph.transOpenPartialHomeomorph, OpenPartialHomeomorph.extend_target] using hu
      have hstep := hEqOn hu'
      change ψ ((φ.symm u : ↥(frontier K)) : RiemSpace g) = equiv (u, 0)
      simpa [OpenPartialHomeomorph.extend] using hstep
  · intro x y
    unfold surfaceEDist
    apply le_antisymm
    · rw [le_iInf_iff]
      intro γ
      let γU : Path x y :=
        { toFun := fun t => eFr.symm (γ t)
          continuous_toFun := eFr.symm.continuous.comp γ.continuous
          source' := by simp [γ.source]
          target' := by simp [γ.target] }
      refine (iInf_le _ γU).trans_eq ?_
      have heq : (fun t : unitInterval => (γU t : MU)) =
          (fun t : unitInterval => ULift.up (γ t : RiemSpace g)) := by
        funext t; rfl
      rw [heq]
      simp only [eVariationOn]
      rfl
    · rw [le_iInf_iff]
      intro γU
      let γ : Path (eFr x) (eFr y) :=
        { toFun := fun t => eFr (γU t)
          continuous_toFun := eFr.continuous.comp γU.continuous
          source' := by simp [γU.source]
          target' := by simp [γU.target] }
      refine (iInf_le _ γ).trans_eq ?_
      simp only [eVariationOn]
      rfl
end RiemSpace
end OMA
namespace OMA
open OMA.S_mo_495278 RiemCalc Metric
section NormalBall
variable {g : Space → Space →L[ℝ] Space →L[ℝ] ℝ} [hg : IsSmoothMetric g] {p₀ : Space} {r δ : ℝ}
abbrev dM (g : Space → Space →L[ℝ] Space →L[ℝ] ℝ) [IsSmoothMetric g] (p q : Space) : ℝ :=
  dist (RiemSpace.mk (g := g) p) (RiemSpace.mk q)
structure NB (g : Space → Space →L[ℝ] Space →L[ℝ] ℝ) [IsSmoothMetric g] (p₀ : Space)
    (r δ : ℝ) : Prop where
  cd : ContDiffOn ℝ 4 (fun z : Space × Space => geoExp g p₀ z.1 z.2)
    (ball p₀ r ×ˢ ball 0 r)
  h0 : ∀ p ∈ ball p₀ r, geoExp g p₀ p 0 = p
  ode : ∀ p ∈ ball p₀ r, ∀ v ∈ ball 0 (r / 2),
    deriv (fun s : ℝ => geoExp g p₀ p (s • v)) 0 = v ∧
    ∀ s ∈ Ioo (-1 : ℝ) 2,
      covDeriv g (fun s' : ℝ => geoExp g p₀ p (s' • v))
        (fun s' : ℝ => deriv (fun s'' : ℝ => geoExp g p₀ p (s'' • v)) s') s = 0
  sub : ball p₀ δ ⊆ ball p₀ r
  lcd : ∀ p ∈ ball p₀ δ, ∀ q ∈ ball p₀ δ,
    ContDiffAt ℝ 4 (fun z : Space × Space => geoLog g p₀ z.1 z.2) (p, q)
  lsm : ∀ p ∈ ball p₀ δ, ∀ q ∈ ball p₀ δ,
    geoLog g p₀ p q ∈ ball 0 (r / 2)
  inv : ∀ p ∈ ball p₀ δ, ∀ q ∈ ball p₀ δ, geoExp g p₀ p (geoLog g p₀ p q) = q
  l0 : ∀ p ∈ ball p₀ δ, geoLog g p₀ p p = 0
lemma exists_NB (p₀ : Space) : ∃ r δ, 0 < δ ∧ NB g p₀ r δ := by
  obtain ⟨r, hr, cd, h0, -, ode⟩ := exists_geoExp_nhds (g := g) p₀
  let H := geoPairHomeo g p₀
  have hc : ∀ z, H z = (z.1, geoExp g p₀ z.1 z.2) := fun _ => rfl
  have hs : (p₀, (0 : Space)) ∈ H.source := ContDiffAt.mem_toOpenPartialHomeomorph_source _ _ _
  have h00 : H (p₀, 0) = (p₀, p₀) := by rw [hc, h0 p₀ (mem_ball_self hr)]
  have ht : (p₀, p₀) ∈ H.target := h00 ▸ H.map_source hs
  have hl : ∀ p ∈ ball p₀ r, (p, (0 : Space)) ∈ H.source → geoLog g p₀ p p = 0 := by
    intro p hp hps
    have h1 := H.left_inv hps
    rw [hc, h0 p hp] at h1
    exact congrArg Prod.snd h1
  have e1 : ∀ᶠ z in 𝓝 (p₀, p₀), ContDiffAt ℝ 4 (fun z : Space × Space => geoLog g p₀ z.1 z.2) z :=
    ((contDiffAt_geoLog (g := g) p₀).of_le (WithTop.coe_le_coe.mpr (le_top (a := (4 : ℕ∞))))).eventually (by decide)
  have e2 : ∀ᶠ z : Space × Space in 𝓝 (p₀, p₀),
      geoLog g p₀ z.1 z.2 ∈ ball 0 (r / 2) := by
    refine (contDiffAt_geoLog (g := g) p₀).continuousAt.eventually_mem (isOpen_ball.mem_nhds ?_)
    rw [hl p₀ (mem_ball_self hr) hs]
    exact mem_ball_self (half_pos hr)
  have e3 : ∀ᶠ z : Space × Space in 𝓝 (p₀, p₀), z ∈ H.target := H.open_target.mem_nhds ht
  have e4 : ∀ᶠ p in 𝓝 p₀, (p, (0 : Space)) ∈ H.source :=
    (continuousAt_id.prodMk continuousAt_const).eventually_mem (H.open_source.mem_nhds hs)
  obtain ⟨a, ha, hA⟩ := eventually_nhds_iff_ball.mp (e1.and (e2.and e3))
  obtain ⟨b, hb, hB⟩ := eventually_nhds_iff_ball.mp e4
  have hm : ∀ p ∈ ball p₀ (min r (min a b)), ∀ q ∈ ball p₀ (min r (min a b)),
      (p, q) ∈ ball (p₀, p₀) a := by
    intro p hp q hq
    rw [← ball_prod_same]
    have := (min_le_right r _).trans (min_le_left a b)
    exact ⟨ball_subset_ball this hp, ball_subset_ball this hq⟩
  refine ⟨r, min r (min a b), lt_min hr (lt_min ha hb), cd, h0, ode,
    ball_subset_ball (min_le_left _ _), fun p hp q hq => (hA _ (hm p hp q hq)).1,
    fun p hp q hq => (hA _ (hm p hp q hq)).2.1, fun p hp q hq => ?_, fun p hp => ?_⟩
  · have h1 := H.right_inv (hA _ (hm p hp q hq)).2.2
    rw [hc] at h1
    have h2 : (H.symm (p, q)).1 = p := congrArg Prod.fst h1
    have h3 := congrArg Prod.snd h1
    rw [h2] at h3
    exact h3
  · exact hl p (ball_subset_ball (min_le_left _ _) hp)
      (hB p (ball_subset_ball ((min_le_right r _).trans (min_le_right a b)) hp))
def radT (g : Space → Space →L[ℝ] Space →L[ℝ] ℝ) [IsSmoothMetric g] (p₀ p q : Space) : Space :=
  fderiv ℝ (geoExp g p₀ p) (geoLog g p₀ p q) (geoLog g p₀ p q)
def radQ (g : Space → Space →L[ℝ] Space →L[ℝ] ℝ) [IsSmoothMetric g] (p₀ p q : Space) : ℝ :=
  g p (geoLog g p₀ p q) (geoLog g p₀ p q)
namespace NB
variable (h : NB g p₀ r δ)
include h
lemma expcd {p v : Space} (hp : p ∈ ball p₀ r)
    (hv : v ∈ ball 0 r) :
    ContDiffAt ℝ 4 (fun z : Space × Space => geoExp g p₀ z.1 z.2) (p, v) :=
  h.cd.contDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hp, hv⟩)
lemma expcd' {p v : Space} (hp : p ∈ ball p₀ r)
    (hv : v ∈ ball 0 r) : ContDiffAt ℝ 4 (geoExp g p₀ p) v :=
  (h.expcd hp hv).comp v (contDiffAt_const.prodMk contDiffAt_id)
lemma logcd {p q : Space} (hp : p ∈ ball p₀ δ)
    (hq : q ∈ ball p₀ δ) : ContDiffAt ℝ 4 (geoLog g p₀ p) q :=
  (h.lcd p hp q hq).comp q (contDiffAt_const.prodMk contDiffAt_id)
lemma half {v : Space} (hv : v ∈ ball 0 (r / 2)) :
    v ∈ ball 0 r := by
  rw [mem_ball_zero_iff] at *
  linarith [norm_nonneg v]
lemma gauss {p q : Space} (hp : p ∈ ball p₀ δ)
    (hq : q ∈ ball p₀ δ) (w : Space) :
    g p (geoLog g p₀ p q) (fderiv ℝ (geoLog g p₀ p) q w) = g q (radT g p₀ p q) w := by
  have hv := h.lsm p hp q hq
  have hG := gauss_lemma_of_geoExp h.cd h.h0 h.ode (h.sub hp) hv
    (w := fderiv ℝ (geoLog g p₀ p) q w)
  have hid : HasFDerivAt (fun x => geoExp g p₀ p (geoLog g p₀ p x))
      ((fderiv ℝ (geoExp g p₀ p) (geoLog g p₀ p q)).comp (fderiv ℝ (geoLog g p₀ p) q)) q :=
    ((h.expcd' (h.sub hp) (h.half hv)).differentiableAt (by simp)).hasFDerivAt.comp q
      ((h.logcd hp hq).differentiableAt (by simp)).hasFDerivAt
  have hid' := hid.unique ((hasFDerivAt_id q).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds hq) fun x hx => h.inv p hp x hx))
  rw [h.inv p hp q hq] at hG
  rw [← hG]
  exact congrArg (g q _) (congrArg (fun A : Space →L[ℝ] Space => A w) hid')
lemma gauss_self {p q : Space} (hp : p ∈ ball p₀ δ)
    (hq : q ∈ ball p₀ δ) : g q (radT g p₀ p q) (radT g p₀ p q) = radQ g p₀ p q := by
  have hG := gauss_lemma_of_geoExp h.cd h.h0 h.ode (h.sub hp) (h.lsm p hp q hq)
    (w := geoLog g p₀ p q)
  rw [h.inv p hp q hq] at hG
  exact hG
lemma hasDerivAt_radQ {p : Space} (hp : p ∈ ball p₀ δ)
    {γ : ℝ → Space} {γ' : Space} {t : ℝ} (hγ : HasDerivAt γ γ' t) (ht : γ t ∈ ball p₀ δ) :
    HasDerivAt (fun s => radQ g p₀ p (γ s)) (2 * g (γ t) (radT g p₀ p (γ t)) γ') t := by
  have hL := ((h.logcd hp ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hγ
  have h1 := ((g p).hasFDerivAt.comp_hasDerivAt t hL).clm_apply hL
  refine h1.congr_deriv ?_
  rw [← h.gauss hp ht γ', two_mul]
  exact congrArg₂ (· + ·) (hg.symm _ _ _) rfl
omit hg h in
lemma continuous_speed [IsSmoothMetric g] {γ : ℝ → Space} (hγ : ContDiff ℝ 1 γ) :
    Continuous fun t => √(g (γ t) (deriv γ t) (deriv γ t)) := by
  have hd : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  exact ((((IsSmoothMetric.smooth (g := g)).continuous.comp hγ.continuous).clm_apply hd).clm_apply
    hd).sqrt
lemma sqrt_le_integral {p : Space} (hp : p ∈ ball p₀ δ) {γ : ℝ → Space}
    (hγ : ContDiff ℝ 1 γ) (h0 : γ 0 = p) (hin : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball p₀ δ) :
    √(radQ g p₀ p (γ 1)) ≤ ∫ t in (0 : ℝ)..1, √(g (γ t) (deriv γ t) (deriv γ t)) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hc := continuous_speed (g := g) hγ
  have hQ : ∀ q, 0 ≤ radQ g p₀ p q := fun q => g_nonneg (g := g) _ _
  have hpos : ∀ t, 0 < radQ g p₀ p (γ t) + ε ^ 2 := fun t => by nlinarith [hQ (γ t)]
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => (∫ s in (0 : ℝ)..t,
      √(g (γ s) (deriv γ s) (deriv γ s))) - √(radQ g p₀ p (γ t) + ε ^ 2))
      (√(g (γ t) (deriv γ t) (deriv γ t)) - 2 * g (γ t) (radT g p₀ p (γ t)) (deriv γ t) /
        (2 * √(radQ g p₀ p (γ t) + ε ^ 2))) t := fun t ht =>
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).sub
      (((h.hasDerivAt_radQ hp ((hγ.differentiable (by simp)) t).hasDerivAt (hin t ht)).add_const
        (ε ^ 2)).sqrt (hpos t).ne')
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      have ht := interior_subset ht
      rw [(hd t ht).deriv, sub_nonneg, mul_div_mul_left _ _ two_ne_zero,
        div_le_iff₀ (Real.sqrt_pos.mpr (hpos t)), mul_comm]
      refine (g_le_sqrt_mul_sqrt (g := g) _ _ _).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
      rw [h.gauss_self hp (hin t ht)]
      nlinarith)
  have h1 := hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have h2 : radQ g p₀ p (γ 0) = 0 := by rw [h0, radQ, h.l0 p hp, map_zero]
  have h3 : √(radQ g p₀ p (γ 1)) ≤ √(radQ g p₀ p (γ 1) + ε ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  simp only [intervalIntegral.integral_same, h2, zero_add, Real.sqrt_sq hε.le] at h1
  linarith
lemma ray_mem {v : Space} (hv : v ∈ ball 0 (r / 2)) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 2) : t • v ∈ ball 0 r := by
  rw [mem_ball_zero_iff] at *
  rw [norm_smul, Real.norm_eq_abs]
  have : |t| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩
  nlinarith [norm_nonneg v]
lemma ray_cd {p v : Space} (hp : p ∈ ball p₀ r)
    (hv : v ∈ ball 0 (r / 2)) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 2) :
    ContDiffAt ℝ 4 (fun t : ℝ => geoExp g p₀ p (t • v)) t :=
  ContDiffAt.comp (g := geoExp g p₀ p) (f := fun t : ℝ => t • v) t (h.expcd' hp (h.ray_mem hv ht))
    (contDiffAt_id.smul contDiffAt_const)
lemma ray_speed {p v : Space} (hp : p ∈ ball p₀ r)
    (hv : v ∈ ball 0 (r / 2)) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 2) :
    g (geoExp g p₀ p (t • v)) (deriv (fun t : ℝ => geoExp g p₀ p (t • v)) t)
      (deriv (fun t : ℝ => geoExp g p₀ p (t • v)) t) = g p v v := by
  have := geodesic_const_speed (g := g) (fun s hs => (h.ray_cd hp hv hs).of_le (by norm_num))
    (h.ode p hp v hv).2 ht (⟨by norm_num, by norm_num⟩ : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2)
  rw [(h.ode p hp v hv).1] at this
  simpa only [zero_smul, h.h0 p hp] using this
lemma ray_dist {p v : Space} (hp : p ∈ ball p₀ r)
    (hv : v ∈ ball 0 (r / 2)) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    dM g (geoExp g p₀ p (s • v)) (geoExp g p₀ p (t • v)) ≤
      (t - s) * √(g p v v) := by
  rcases hst.eq_or_lt with rfl | hlt
  · simp
  have hI : ∀ u ∈ Icc s t, u ∈ Ioo (-1 : ℝ) 2 := fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  refine (RiemSpace.dist_mk_le_integral (g := g) (γ := fun t : ℝ => geoExp g p₀ p (t • v)) hst
    fun u hu => ((h.ray_cd hp hv (hI u hu)).of_le (by norm_num)).contDiffWithinAt).trans_eq ?_
  rw [intervalIntegral.integral_congr (g := fun _ => √(g p v v)), intervalIntegral.integral_const,
    smul_eq_mul]
  intro u hu
  rw [uIcc_of_le hst] at hu
  dsimp only
  rw [((h.ray_cd hp hv (hI u hu)).differentiableAt (by simp)).derivWithin
    (uniqueDiffOn_Icc hlt u hu), h.ray_speed hp hv (hI u hu)]
lemma hess (hsec : ∀ x u v : Space, g x (riemCurv g x u v v) u ≤ 0) {p : Space}
    (hp : p ∈ ball p₀ δ) {c : ℝ → Space} {t₀ : ℝ} (hc : ContDiffAt ℝ 4 c t₀)
    (hct : c t₀ ∈ ball p₀ δ) (hgeo : covDeriv g c (deriv c) t₀ = 0) :
    ∃ d, HasDerivAt (fun t => 2 * g (c t) (radT g p₀ p (c t)) (deriv c t)) d t₀ ∧
      2 * g (c t₀) (deriv c t₀) (deriv c t₀) ≤ d := by
  let V : ℝ → Space := fun t => geoLog g p₀ p (c t)
  have hV : ContDiffAt ℝ 4 V t₀ := (h.logcd hp hct).comp t₀ hc
  let α : ℝ × ℝ → Space := fun z => geoExp g p₀ p (z.1 • V z.2)
  have hp' := h.sub hp
  have hev : ∀ᶠ t in 𝓝 t₀, c t ∈ ball p₀ δ :=
    hc.continuousAt.eventually_mem (isOpen_ball.mem_nhds hct)
  have hIc : ∀ s ∈ Icc (0 : ℝ) 1, s ∈ Ioo (-1 : ℝ) 2 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hα : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 4 α (s, t₀) := fun s hs =>
    ContDiffAt.comp (g := geoExp g p₀ p) (f := fun z : ℝ × ℝ => z.1 • V z.2) (s, t₀)
      (h.expcd' hp' (h.ray_mem (h.lsm p hp _ hct) (hIc s hs))) (contDiffAt_fst.smul
        (ContDiffAt.comp (g := V) (f := Prod.snd) (s, t₀) hV contDiffAt_snd))
  have hgeo' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ᶠ z : ℝ × ℝ in 𝓝 (s, t₀),
      covDeriv g (fun s' => α (s', z.2)) (fun s' => deriv (fun s'' => α (s'', z.2)) s') z.1 = 0 := by
    intro s hs
    filter_upwards [continuousAt_fst.eventually_mem (isOpen_Ioo.mem_nhds (hIc s hs)),
      (continuousAt_snd (p := (s, t₀))).eventually hev] with z hz1 hz2
    exact (h.ode p hp' (V z.2) (h.lsm p hp _ hz2)).2 z.1 hz1
  have hJ0 : deriv (fun t' => α (0, t')) t₀ = 0 := by
    simp only [α, zero_smul, deriv_const]
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have I := index_form_lower_bound hsec hα hgeo' hJ0
  have hα1 : (fun t' => α (1, t')) =ᶠ[𝓝 t₀] c := by
    filter_upwards [hev] with t ht
    simp only [α, one_smul]
    exact h.inv p hp _ ht
  have hT : (fun t' => deriv (fun s' => α (s', t')) 1) =ᶠ[𝓝 t₀] fun t => radT g p₀ p (c t) := by
    filter_upwards [hev] with t ht
    have hv := h.half (h.lsm p hp _ ht)
    have hd : HasDerivAt (fun s : ℝ => s • V t) (V t) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const (V t)
    have hE : HasFDerivAt (geoExp g p₀ p) (fderiv ℝ (geoExp g p₀ p) (V t)) ((1 : ℝ) • V t) := by
      rw [one_smul]; exact ((h.expcd' hp' hv).differentiableAt (by simp)).hasFDerivAt
    exact (hE.comp_hasDerivAt (1 : ℝ) hd).deriv
  have hX : DifferentiableAt ℝ (fun t => radT g p₀ p (c t)) t₀ := by
    have h3 := contDiffAt_partial_fst (n := 3) (hα 1 h1)
    have h4 : ContDiffAt ℝ 3 (fun t' => deriv (fun s' => α (s', t')) 1) t₀ :=
      h3.comp t₀ (contDiffAt_const.prodMk contDiffAt_id)
    exact (h4.differentiableAt (by simp)).congr_of_eventuallyEq hT.symm
  have hcov : covDeriv g (fun s' => α (s', t₀)) (fun s' => deriv (fun t' => α (s', t')) t₀) 1 =
      covDeriv g c (fun t => radT g p₀ p (c t)) t₀ := by
    rw [covDeriv_symm_variation (g := g) ((hα 1 h1).of_le (by norm_num))]
    unfold covDeriv
    have e1 : α (1, t₀) = c t₀ := hα1.eq_of_nhds
    have e2 : deriv (fun s' => α (s', t₀)) 1 = radT g p₀ p (c t₀) := hT.eq_of_nhds
    rw [hT.deriv_eq, hα1.deriv_eq]
    dsimp only
    rw [e1, e2]
  have hc1 : HasDerivAt c (deriv c t₀) t₀ := (hc.differentiableAt (by simp)).hasDerivAt
  have hc2 : HasDerivAt (deriv c) (deriv (deriv c) t₀) t₀ :=
    ((contDiffAt_deriv (n := 3) hc).differentiableAt (by simp)).hasDerivAt
  refine ⟨_, (hasDerivAt_g_along (g := g) hc1 hX.hasDerivAt hc2).const_mul 2, ?_⟩
  dsimp only at I
  rw [hcov, hα1.deriv_eq, show α (1, t₀) = c t₀ from hα1.eq_of_nhds] at I
  have hz : g (c t₀) (radT g p₀ p (c t₀))
      (deriv (deriv c) t₀ + christoffel g (c t₀) (deriv c t₀) (deriv c t₀)) = 0 := by
    rw [show deriv (deriv c) t₀ + christoffel g (c t₀) (deriv c t₀) (deriv c t₀) = 0 from hgeo,
      map_zero]
  rw [hz, add_zero]
  exact mul_le_mul_of_nonneg_left I zero_le_two
lemma compare (hsec : ∀ x u v : Space, g x (riemCurv g x u v v) u ≤ 0)
    {p x y : Space} (hp : p ∈ ball p₀ δ) (hx : x ∈ ball p₀ δ)
    (hy : y ∈ ball p₀ δ)
    (hin : ∀ t ∈ Icc (0 : ℝ) 1, geoExp g p₀ x (t • geoLog g p₀ x y) ∈ ball p₀ δ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    radQ g p₀ p (geoExp g p₀ x (t • geoLog g p₀ x y)) ≤
      (1 - t) * radQ g p₀ p x + t * radQ g p₀ p y - t * (1 - t) * radQ g p₀ x y := by
  have hv := h.lsm x hx y hy
  have hx' := h.sub hx
  let c : ℝ → Space := fun t => geoExp g p₀ x (t • geoLog g p₀ x y)
  have hIc : ∀ s ∈ Icc (0 : ℝ) 1, s ∈ Ioo (-1 : ℝ) 2 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hcd : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 4 c s := fun s hs => h.ray_cd hx' hv (hIc s hs)
  have hH : ∀ s : ℝ, ∃ d, s ∈ Icc (0 : ℝ) 1 →
      HasDerivAt (fun t => 2 * g (c t) (radT g p₀ p (c t)) (deriv c t)) d s ∧
      2 * radQ g p₀ x y ≤ d := by
    intro s
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · obtain ⟨d, h1, h2⟩ := h.hess hsec hp (hcd s hs) (hin s hs)
        ((h.ode x hx' _ hv).2 s (hIc s hs))
      rw [show g (c s) (deriv c s) (deriv c s) = radQ g p₀ x y from
        h.ray_speed hx' hv (hIc s hs)] at h2
      exact ⟨d, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => (hs h').elim⟩
  choose d hd using hH
  have hf : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => radQ g p₀ p (c t) - t ^ 2 * radQ g p₀ x y)
      (2 * g (c s) (radT g p₀ p (c s)) (deriv c s) - 2 * s * radQ g p₀ x y) s := fun s hs => by
    refine (h.hasDerivAt_radQ hp ((hcd s hs).differentiableAt (by simp)).hasDerivAt
      (hin s hs)).sub ?_
    simpa using ((hasDerivAt_id s).pow 2).mul_const (radQ g p₀ x y)
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t => radQ g p₀ p (c t) - t ^ 2 * radQ g p₀ x y) := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
      (f'' := fun s => d s - 2 * radQ g p₀ x y)
      (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hf s (interior_subset hs)).hasDerivWithinAt) (fun s hs => ?_)
      (fun s hs => sub_nonneg.mpr (hd s (interior_subset hs)).2)
    refine ((hd s (interior_subset hs)).1.sub ?_).hasDerivWithinAt
    simpa using ((hasDerivAt_id s).const_mul 2).mul_const (radQ g p₀ x y)
  have hk := hconv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hc0 : c 0 = x := by simp only [c, zero_smul, h.h0 x hx']
  have hc1 : c 1 = y := by simp only [c, one_smul, h.inv x hx y hy]
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, hc0, hc1] at hk
  change radQ g p₀ p (c t) ≤ _
  nlinarith
end NB
lemma exists_dist (p₀ : Space) : ∃ r δ ρ, 0 < ρ ∧ NB g p₀ r δ ∧
    ∀ p, dM g p p₀ < ρ → p ∈ ball p₀ δ ∧
    ∀ q, dM g q p₀ < ρ →
      dM g p q = √(radQ g p₀ p q) := by
  obtain ⟨r, δ, hδ, h⟩ := exists_NB (g := g) p₀
  obtain ⟨ρ, hρ, hb⟩ := eventually_nhds_iff_ball.mp
    ((RiemSpace.homeomorph (g := g)).continuous.continuousAt.eventually_mem
      (x := RiemSpace.mk p₀) (isOpen_ball.mem_nhds (mem_ball_self hδ)))
  have hb' : ∀ q, dM g q p₀ < ρ → q ∈ ball p₀ δ :=
    fun q hq => hb (RiemSpace.mk q) hq
  refine ⟨r, δ, ρ / 4, by positivity, h, fun p hp => ⟨hb' p (by linarith), fun q hq => ?_⟩⟩
  have hpB := hb' p (by linarith)
  have hqB := hb' q (by linarith)
  refine le_antisymm ?_ (le_of_forall_pos_le_add fun ε hε => ?_)
  · have := h.ray_dist (h.sub hpB) (h.lsm p hpB q hqB) le_rfl zero_le_one le_rfl
    simpa only [zero_smul, one_smul, h.h0 p (h.sub hpB), h.inv p hpB q hqB, sub_zero, one_mul, radQ]
      using this
  · obtain ⟨γ, h0, h1, hγ, hl⟩ := RiemSpace.exists_path_integral_lt_of_dist_lt (g := g)
      (lt_add_of_pos_right (dM g p q)
        (lt_min hε (by positivity : 0 < ρ / 4)))
    have hc := NB.continuous_speed (g := g) hγ
    have hm1 := min_le_left ε (ρ / 4)
    have hm2 := min_le_right ε (ρ / 4)
    have := h.sqrt_le_integral hpB hγ h0 fun t ht => hb' _ (by
      have a1 := RiemSpace.dist_mk_le_integral_deriv (g := g) ht.1 hγ
      have a2 := intervalIntegral.integral_mono_interval (μ := volume) le_rfl ht.1 ht.2
        (Filter.Eventually.of_forall fun s => Real.sqrt_nonneg _) (hc.intervalIntegrable 0 1)
      have a3 := dist_triangle_left (RiemSpace.mk (g := g) (γ t)) (RiemSpace.mk p₀) (RiemSpace.mk p)
      have a4 := dist_triangle_right (RiemSpace.mk (g := g) p) (RiemSpace.mk q) (RiemSpace.mk p₀)
      rw [h0] at a1
      linarith)
    rw [h1] at this
    linarith
lemma normal_segments (p₀ : Space)
    (hsec : ∀ x u v : Space, g x (riemCurv g x u v v) u ≤ 0) :
    ∃ ρ > (0:ℝ), ∀ x y, dM g x p₀ < ρ / 3 →
      dM g y p₀ < ρ / 3 → ∃ c : ℝ → Space,
      c 0 = x ∧ c 1 = y ∧ (∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → dM g (c s) (c t) = (t - s) * dM g x y) ∧
      (x ≠ y → ContDiffAt ℝ 2 c (1/2) ∧ deriv c (1/2) ≠ 0 ∧
        HasDerivAt (deriv c) (-christoffel g (c (1/2)) (deriv c (1/2)) (deriv c (1/2))) (1/2)) ∧
      ∀ p, dM g p p₀ < ρ → ∀ t ∈ Icc (0 : ℝ) 1,
        dM g p (c t) ^ 2 ≤
          (1 - t) * dM g p x ^ 2 +
          t * dM g p y ^ 2 -
          t * (1 - t) * dM g x y ^ 2 := by
  obtain ⟨r, δ, ρ, hρ, h, hd⟩ := exists_dist (g := g) p₀
  have hQ : ∀ p q, dM g p p₀ < ρ →
      dM g q p₀ < ρ →
      radQ g p₀ p q = dM g p q ^ 2 := fun p q hp hq => by
    rw [(hd p hp).2 q hq, radQ, Real.sq_sqrt (g_nonneg (g := g) _ _)]
  refine ⟨ρ, hρ, ?_⟩
  intro x y hx hy
  have hx' : dM g x p₀ < ρ := by linarith
  have hy' : dM g y p₀ < ρ := by linarith
  have hxB := (hd x hx').1
  have hyB := (hd y hy').1
  have h0 : geoExp g p₀ x ((0 : ℝ) • geoLog g p₀ x y) = x := by
    rw [zero_smul, h.h0 x (h.sub hxB)]
  have h1 : geoExp g p₀ x ((1 : ℝ) • geoLog g p₀ x y) = y := by
    rw [one_smul, h.inv x hxB y hyB]
  have hle := fun s t => h.ray_dist (s := s) (t := t) (h.sub hxB) (h.lsm x hxB y hyB)
  rw [show √(g x (geoLog g p₀ x y) (geoLog g p₀ x y)) =
    dM g x y from ((hd x hx').2 y hy').symm] at hle
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, dM g (geoExp g p₀ x (t • geoLog g p₀ x y)) p₀ < ρ := by
    intro t ht
    have a1 := hle 0 t le_rfl ht.1 ht.2
    rw [h0, sub_zero] at a1
    have a2 := dist_triangle_left (RiemSpace.mk (g := g)
      (geoExp g p₀ x (t • geoLog g p₀ x y))) (RiemSpace.mk p₀) (RiemSpace.mk x)
    have a3 := dist_triangle_right (RiemSpace.mk (g := g) x) (RiemSpace.mk y) (RiemSpace.mk p₀)
    nlinarith [ht.1, ht.2, dist_nonneg (x := RiemSpace.mk (g := g) x) (y := RiemSpace.mk y)]
  refine ⟨fun t => geoExp g p₀ x (t • geoLog g p₀ x y), h0, h1, fun s t hs hst ht => ?_, ?_,
    fun p hp t ht => ?_⟩
  · refine le_antisymm (hle s t hs hst ht) ?_
    have a1 := hle 0 s le_rfl hs (hst.trans ht)
    have a2 := hle t 1 (hs.trans hst) ht le_rfl
    rw [h0] at a1
    rw [h1] at a2
    have a3 := dist_triangle4 (RiemSpace.mk (g := g) x) (RiemSpace.mk
      (geoExp g p₀ x (s • geoLog g p₀ x y))) (RiemSpace.mk
      (geoExp g p₀ x (t • geoLog g p₀ x y))) (RiemSpace.mk y)
    dsimp only
    linarith
  · intro hne
    have ht : (1/2:ℝ) ∈ Ioo (-1:ℝ) 2 := by constructor <;> norm_num
    have hc := h.ray_cd (h.sub hxB) (h.lsm x hxB y hyB) ht
    have hv : geoLog g p₀ x y ≠ 0 := by
      intro hv
      rw [hv,smul_zero,h.h0 x (h.sub hxB)] at h1
      exact hne h1
    refine ⟨hc.of_le (by norm_num),?_,?_⟩
    · intro hz
      have he := h.ray_speed (h.sub hxB) (h.lsm x hxB y hyB) ht
      rw [hz,map_zero] at he
      exact (hg.pos x _ hv).ne he
    · have h2 := (h.ode x (h.sub hxB) _ (h.lsm x hxB y hyB)).2 _ ht
      have he := eq_neg_of_add_eq_zero_left h2
      exact he ▸ ((contDiffAt_deriv (n := 3) hc).differentiableAt (by simp)).hasDerivAt
  · have := h.compare hsec (hd p hp).1 hxB hyB (fun t ht => (hd _ (hin t ht)).1) ht
    rwa [hQ p _ hp (hin t ht), hQ p x hp hx', hQ p y hp hy', hQ x y hx' hy'] at this
theorem locallyCATZero_of_nonpos_sec
    (hsec : ∀ x u v : Space, g x (riemCurv g x u v v) u ≤ 0) : LocallyCATZero (RiemSpace g) := by
  rintro ⟨p₀⟩
  obtain ⟨ρ,hρ,key⟩ := normal_segments p₀ hsec
  refine ⟨ρ / 3, by positivity, ?_, ?_⟩
  · rintro ⟨x⟩ hx ⟨y⟩ hy
    obtain ⟨c, h0, h1, hs, -, hC⟩ := key x y hx hy
    refine ⟨fun t => RiemSpace.mk (c t), ⟨congrArg RiemSpace.mk h0, congrArg RiemSpace.mk h1,
      fun s t => ?_⟩, fun t => ?_⟩
    · rcases le_total (s : ℝ) t with hst | hst
      · exact (hs s t s.2.1 hst t.2.2).trans
          (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)])
      · exact (dist_comm _ _).trans ((hs t s t.2.1 hst s.2.2).trans
          (by rw [abs_of_nonneg (sub_nonneg.mpr hst)]))
    · have a := hC p₀ ((dist_self _).trans_lt hρ) t t.2
      rw [mem_ball, dist_comm] at hx hy ⊢
      have hx2 := pow_lt_pow_left₀ hx dist_nonneg two_ne_zero
      have hy2 := pow_lt_pow_left₀ hy dist_nonneg two_ne_zero
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) (a.trans_lt ?_)
      have b1 := mul_nonneg (mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2))
        (sq_nonneg (dM g x y))
      have b2 := mul_nonneg t.2.1 (sub_nonneg.mpr hy2.le)
      have b3 := mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr hx2.le)
      rcases t.2.1.eq_or_lt with ht | ht
      · rw [← ht]; linarith
      · nlinarith [mul_pos ht (sub_pos.mpr hy2)]
  · rintro ⟨p⟩ hp ⟨x⟩ hx ⟨y⟩ hy γ ⟨g0, g1, hγ⟩ hin t
    obtain ⟨c, h0, h1, hs, -, hC⟩ := key x y hx hy
    have hγt : γ t = RiemSpace.mk (c t) := by
      have a := hC (γ t).val ((hin t).trans (by linarith)) t t.2
      have b0 := hγ t 0
      have b1 := hγ t 1
      rw [g0, Icc.coe_zero, sub_zero, abs_of_nonneg t.2.1] at b0
      rw [g1, Icc.coe_one, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr t.2.2)] at b1
      change dist (γ t) _ ^ 2 ≤ _ * dist (γ t) _ ^ 2 + _ * dist (γ t) _ ^ 2 - _ at a
      rw [b0, b1] at a
      refine dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm ?_ (sq_nonneg _)))
      refine a.trans_eq ?_
      ring
    rw [hγt]
    exact hC p (lt_trans hp (by linarith)) t t.2
end NormalBall
end OMA
namespace OMA
namespace RiemCalc
open OMA.S_mo_495278
section Conf
variable {g : Space → Space →L[ℝ] Space →L[ℝ] ℝ} {φ : Space → ℝ}
def confMetric (g : Space → Space →L[ℝ] Space →L[ℝ] ℝ) (φ : Space → ℝ) :
    Space → Space →L[ℝ] Space →L[ℝ] ℝ := fun x => Real.exp (2 * φ x) • g x
lemma confMetric_apply (x u v : Space) :
    confMetric g φ x u v = Real.exp (2 * φ x) * g x u v := rfl
lemma isSmooth_conf [hg : IsSmoothMetric g] (hφ : ContDiff ℝ ∞ φ) :
    IsSmoothMetric (confMetric g φ) where
  smooth := contDiff_clm_apply_iff.2 fun _ => contDiff_clm_apply_iff.2 fun _ =>
    (contDiff_const.mul hφ).exp.mul ((hg.smooth.clm_apply contDiff_const).clm_apply contDiff_const)
  symm x u v := by rw [confMetric_apply, confMetric_apply, hg.symm]
  pos x u hu := mul_pos (Real.exp_pos _) (hg.pos x u hu)
lemma exists_curve (x u : Space) : ∃ γ : ℝ → Space, γ 0 = x ∧ HasDerivAt γ u 0 :=
  ⟨fun s => x + s • u, by simp, by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x⟩
lemma christoffel_unique [hg : IsSmoothMetric g] (x : Space) (B : Space → Space → Space)
    (hs : ∀ u v, B u v = B v u)
    (hc : ∀ u v w, g x (christoffel g x u v) w + g x v (christoffel g x u w) =
      g x (B u v) w + g x v (B u w)) (u v : Space) : christoffel g x u v = B u v := by
  refine g_injective (g := g) x (ContinuousLinearMap.ext fun w => ?_)
  have h1 := hc u v w
  have h2 := hc v w u
  have h3 := hc w u v
  rw [hg.symm x v, hg.symm x v] at h1
  rw [hg.symm x w, hg.symm x w, christoffel_symm x v u, hs v u] at h2
  rw [hg.symm x u, hg.symm x u, christoffel_symm x w u, hs w u, christoffel_symm x w v, hs w v] at h3
  linarith
lemma christoffel_conf [hg : IsSmoothMetric g] (hφ : ContDiff ℝ ∞ φ) (x u v : Space) :
    christoffel (confMetric g φ) x u v = christoffel g x u v + fderiv ℝ φ x u • v +
      fderiv ℝ φ x v • u - g x u v • gInv g x (fderiv ℝ φ x) := by
  have := isSmooth_conf (g := g) hφ
  refine christoffel_unique x (fun u v => christoffel g x u v + fderiv ℝ φ x u • v +
      fderiv ℝ φ x v • u - g x u v • gInv g x (fderiv ℝ φ x)) (fun u v => ?_) (fun u v w => ?_) u v
  · rw [christoffel_symm x u v, hg.symm x u v]
    abel
  · obtain ⟨γ, h0, hγ⟩ := exists_curve x u
    have h1 := hasDerivAt_g_along (g := confMetric g φ) hγ (hasDerivAt_const 0 v)
      (hasDerivAt_const 0 w)
    have h2 := hasDerivAt_g_along (g := g) hγ (hasDerivAt_const 0 v) (hasDerivAt_const 0 w)
    have h3 := (((hφ.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hγ).const_mul
      2).exp.mul h2
    have h4 := h1.unique h3
    have hN : ∀ w, g x w (gInv g x (fderiv ℝ φ x)) = fderiv ℝ φ x w := fun w => by
      rw [hg.symm, g_gInv]
    simp only [h0, zero_add, Function.comp_apply] at h4
    rw [h4]
    simp only [confMetric_apply, map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply,
      smul_eq_mul, g_gInv, hN, hg.symm x v u]
    ring
lemma christoffel_sub_right (x u v w : Space) :
    christoffel g x u (v - w) = christoffel g x u v - christoffel g x u w := by
  rw [sub_eq_add_neg, christoffel_add_right, ← neg_one_smul ℝ w, christoffel_smul_right,
    neg_one_smul, sub_eq_add_neg]
lemma hasDerivAt_christoffel [IsSmoothMetric g] {x u : Space} {γ : ℝ → Space} (h0 : γ 0 = x)
    (hγ : HasDerivAt γ u 0) (v w : Space) :
    HasDerivAt (fun s => christoffel g (γ s) v w) (dChristoffel g x u v w) 0 := by
  simpa [h0, christoffel_zero_left, christoffel_zero_right] using
    hasDerivAt_christoffel_along (g := g) hγ (hasDerivAt_const 0 v) (hasDerivAt_const 0 w)
lemma dChristoffel_conf [hg : IsSmoothMetric g] (hφ : ContDiff ℝ ∞ φ) (x u v w z : Space) :
    g x (dChristoffel (confMetric g φ) x u v w) z = g x (dChristoffel g x u v w) z +
      fderiv ℝ (fderiv ℝ φ) x u v * g x w z + fderiv ℝ (fderiv ℝ φ) x u w * g x v z -
      (g x (christoffel g x u v) w + g x v (christoffel g x u w)) * fderiv ℝ φ x z -
      g x v w * (fderiv ℝ (fderiv ℝ φ) x u z -
        g x (christoffel g x u (gInv g x (fderiv ℝ φ x))) z -
        fderiv ℝ φ x (christoffel g x u z)) := by
  have := isSmooth_conf (g := g) hφ
  obtain ⟨γ, h0, hγ⟩ := exists_curve x u
  have hd : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  have hD : ∀ y, HasDerivAt (fun s => fderiv ℝ φ (γ s) y) (fderiv ℝ (fderiv ℝ φ) x u y) 0 := by
    intro y
    have h := (hd.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hγ
    rw [h0] at h
    simpa using h.clm_apply (hasDerivAt_const 0 y)
  have hN := ((contDiff_gInv (g := g).clm_apply hd).differentiable (by simp)
    (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hγ
  have hG := hasDerivAt_g_along (g := g) hγ (hasDerivAt_const 0 v) (hasDerivAt_const 0 w)
  have hz := hasDerivAt_g_along (g := g) hγ hN (hasDerivAt_const 0 z)
  simp only [Function.comp_apply, g_gInv] at hz
  have h1 := hz.unique (hD z)
  have h2 := hasDerivAt_christoffel (g := confMetric g φ) h0 hγ v w
  simp only [christoffel_conf hφ] at h2
  have h3 := h2.unique ((((hasDerivAt_christoffel (g := g) h0 hγ v w).add
    ((hD v).smul_const w)).add ((hD w).smul_const v)).sub (hG.smul hN))
  simp only [h0, zero_add, map_add, add_apply] at h1 h3
  rw [h3]
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul, g_gInv]
  linear_combination (- g x v w) * h1
lemma snd_symm (hφ : ContDiff ℝ ∞ φ) (x u v : Space) :
    fderiv ℝ (fderiv ℝ φ) x v u = fderiv ℝ (fderiv ℝ φ) x u v :=
  (hφ.contDiffAt.isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 le_top)) v u
theorem curv_conf [hg : IsSmoothMetric g] (hφ : ContDiff ℝ ∞ φ) (x u v : Space) :
    g x (riemCurv (confMetric g φ) x u v v) u = g x (riemCurv g x u v v) u -
      ((fderiv ℝ (fderiv ℝ φ) x u u - fderiv ℝ φ x (christoffel g x u u)) * g x v v +
       (fderiv ℝ (fderiv ℝ φ) x v v - fderiv ℝ φ x (christoffel g x v v)) * g x u u -
       2 * (fderiv ℝ (fderiv ℝ φ) x u v - fderiv ℝ φ x (christoffel g x u v)) * g x u v) +
      (fderiv ℝ φ x u ^ 2 * g x v v + fderiv ℝ φ x v ^ 2 * g x u u -
       2 * fderiv ℝ φ x u * fderiv ℝ φ x v * g x u v) -
      fderiv ℝ φ x (gInv g x (fderiv ℝ φ x)) * (g x u u * g x v v - g x u v ^ 2) := by
  have hN : ∀ w, g x w (gInv g x (fderiv ℝ φ x)) = fderiv ℝ φ x w := fun w => by
    rw [hg.symm, g_gInv]
  have hs : fderiv ℝ (fderiv ℝ φ) x v u = fderiv ℝ (fderiv ℝ φ) x u v :=
    snd_symm hφ x u v
  simp only [riemCurv, map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul,
    dChristoffel_conf hφ, christoffel_conf hφ, christoffel_add_right, christoffel_sub_right,
    christoffel_smul_right, g_gInv, hN, hs, hg.symm x v u, christoffel_symm x v u,
    hg.symm x v (christoffel g x u v), hg.symm x u (christoffel g x v v)]
  ring
lemma conf_algebra {A B C a b n p q r K κ : ℝ} (hC : 0 < C) (hP : 0 ≤ A * C - B ^ 2)
    (h1 : κ * C * (A * C - B ^ 2) ≤ C ^ 2 * p - 2 * B * C * q + B ^ 2 * r) (hr : κ * C ≤ r)
    (h2 : (C * (C * a - B * b)) ^ 2 ≤ (C ^ 2 * n - C * b ^ 2) * (C * (A * C - B ^ 2)))
    (hK : K ≤ 2 * κ * (A * C - B ^ 2)) :
    K - (p * C + r * A - 2 * q * B) + (a ^ 2 * C + b ^ 2 * A - 2 * a * b * B) -
      n * (A * C - B ^ 2) ≤ 0 := by
  have e1 : 2 * κ * (A * C - B ^ 2) ≤ p * C + r * A - 2 * q * B := by
    refine le_of_mul_le_mul_left ?_ hC
    linear_combination h1 + mul_le_mul_of_nonneg_right hr hP
  have e2 : a ^ 2 * C + b ^ 2 * A - 2 * a * b * B ≤ n * (A * C - B ^ 2) := by
    refine le_of_mul_le_mul_left ?_ (pow_pos hC 3)
    linear_combination h2
  linarith
lemma fderiv_fderiv_apply (hφ : ContDiff ℝ ∞ φ) (x u v : Space) :
    fderiv ℝ (fun y => fderiv ℝ φ y v) x u = fderiv ℝ (fderiv ℝ φ) x u v := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  rw [((hd.differentiable (by simp) x).hasFDerivAt.clm_apply (hasFDerivAt_const v x)).fderiv]
  simp
theorem conf_sec_nonpos [hg : IsSmoothMetric g] (hφ : ContDiff ℝ ∞ φ) {κ : ℝ} {x : Space}
    (hH : ∀ v, κ * g x v v ≤ fderiv ℝ (fun y => fderiv ℝ φ y v) x v -
      fderiv ℝ φ x (christoffel g x v v))
    (hK : ∀ u v, g x (riemCurv g x u v v) u ≤ 2 * κ * (g x u u * g x v v - g x u v ^ 2))
    (u v : Space) : confMetric g φ x (riemCurv (confMetric g φ) x u v v) u ≤ 0 := by
  rw [confMetric_apply, curv_conf hφ]
  refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simpa [christoffel_zero_right] using hK u 0
  have hs : fderiv ℝ (fderiv ℝ φ) x v u = fderiv ℝ (fderiv ℝ φ) x u v :=
    snd_symm hφ x u v
  have hN : ∀ w, g x w (gInv g x (fderiv ℝ φ x)) = fderiv ℝ φ x w := fun w => by
    rw [hg.symm, g_gInv]
  simp only [fderiv_fderiv_apply hφ] at hH
  have h1 := hH (g x v v • u - g x u v • v)
  have h2 := cauchy_schwarz_g (g := g) x (g x v v • gInv g x (fderiv ℝ φ x) - fderiv ℝ φ x v • v)
    (g x v v • u - g x u v • v)
  simp only [sub_eq_add_neg, ← neg_smul, christoffel_add_left, christoffel_smul_left,
    christoffel_add_right, christoffel_smul_right, map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, g_gInv, hN, hs, hg.symm x v u, christoffel_symm x v u] at h1 h2
  refine conf_algebra (hg.pos x v hv) (by linarith [cauchy_schwarz_g (g := g) x u v]) ?_ (hH v) ?_
    (hK u v)
  · linear_combination h1
  · linear_combination h2
theorem conf_sec_nonpos_all [IsSmoothMetric g] (hφ : ContDiff ℝ ∞ φ)
    (h : ∀ x, ∃ κ : ℝ, (∀ v, κ * g x v v ≤ fderiv ℝ (fun y => fderiv ℝ φ y v) x v -
      fderiv ℝ φ x (christoffel g x v v)) ∧
      ∀ u v, g x (riemCurv g x u v v) u ≤ 2 * κ * (g x u u * g x v v - g x u v ^ 2))
    (x u v : Space) : confMetric g φ x (riemCurv (confMetric g φ) x u v v) u ≤ 0 :=
  have ⟨_, h1, h2⟩ := h x
  conf_sec_nonpos hφ h1 h2 u v
lemma fderiv_radial {w : ℝ → ℝ} (hw : Differentiable ℝ w) (x v : Space) :
    fderiv ℝ (fun y : Space => w (‖y‖ ^ 2)) x v = 2 * deriv w (‖x‖ ^ 2) * ⟪x, v⟫ := by
  obtain ⟨γ, h0, hγ⟩ := exists_curve x v
  have hd : DifferentiableAt ℝ (fun y : Space => w (‖y‖ ^ 2)) (γ 0) :=
    (hw _).comp _ (contDiff_norm_sq ℝ (n := 1) |>.differentiable (by simp) _)
  have h := (hd.hasFDerivAt.comp_hasDerivAt 0 hγ).unique
    ((hw (‖γ 0‖ ^ 2)).hasDerivAt.comp 0 hγ.norm_sq)
  rw [h0] at h
  rw [h]
  ring
lemma fderiv_fderiv_radial {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (x v : Space) :
    fderiv ℝ (fun y => fderiv ℝ (fun z : Space => w (‖z‖ ^ 2)) y v) x v =
      4 * deriv (deriv w) (‖x‖ ^ 2) * ⟪x, v⟫ ^ 2 + 2 * deriv w (‖x‖ ^ 2) * ⟪v, v⟫ := by
  have hw' : Differentiable ℝ (deriv w) := (contDiff_infty_iff_deriv.1 hw).2.differentiable (by simp)
  simp only [fderiv_radial (hw.differentiable (by simp))]
  obtain ⟨γ, h0, hγ⟩ := exists_curve x v
  have hd : DifferentiableAt ℝ (fun y : Space => 2 * deriv w (‖y‖ ^ 2) * ⟪y, v⟫) (γ 0) :=
    (((hw' _).comp _ (contDiff_norm_sq ℝ (n := 1) |>.differentiable (by simp) _)).const_mul 2).mul
      (differentiableAt_id.inner ℝ (differentiableAt_const v))
  have k := (hw' (‖γ 0‖ ^ 2)).hasDerivAt.comp 0 hγ.norm_sq
  have h := (hd.hasFDerivAt.comp_hasDerivAt 0 hγ).unique ((k.const_mul 2).mul
      (hγ.inner ℝ (hasDerivAt_const 0 v)))
  simp only [h0, Function.comp_apply, inner_zero_right, zero_add] at h
  rw [h]
  ring
lemma inner_christoffel_radial [hg : IsSmoothMetric g] {m : ℝ → ℝ} (hm : Differentiable ℝ m)
    (hr : ∀ y w : Space, g y y w = m (‖y‖ ^ 2) * ⟪y, w⟫) (x v : Space) :
    m (‖x‖ ^ 2) * ⟪x, christoffel g x v v⟫ = 2 * deriv m (‖x‖ ^ 2) * ⟪x, v⟫ ^ 2 +
      m (‖x‖ ^ 2) * ⟪v, v⟫ - g x v v - fderiv ℝ (fun y => g y v v) x x / 2 := by
  obtain ⟨γ, h0, hγ⟩ := exists_curve x v
  obtain ⟨δ, k0, hδ⟩ := exists_curve x x
  have h1 := hasDerivAt_g_along (g := g) hγ hγ (hasDerivAt_const 0 v)
  simp only [hr] at h1
  have h2 := h1.unique (((hm (‖γ 0‖ ^ 2)).hasDerivAt.comp 0 hγ.norm_sq).mul
    (hγ.inner ℝ (hasDerivAt_const 0 v)))
  have hd : DifferentiableAt ℝ (fun y => g y v v) (δ 0) :=
    ((hg.smooth.clm_apply contDiff_const).clm_apply contDiff_const).differentiable (by simp) _
  have h3 := (hd.hasFDerivAt.comp_hasDerivAt 0 hδ).unique
    (hasDerivAt_g_along (g := g) hδ (hasDerivAt_const 0 v) (hasDerivAt_const 0 v))
  simp only [h0, k0, zero_add, map_add, add_apply, Function.comp_apply, inner_zero_right,
    hg.symm x v (christoffel g x x v), christoffel_symm x v x] at h2 h3
  linear_combination h2 + h3 / 2
theorem hess_radial [IsSmoothMetric g] {w m : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hm : Differentiable ℝ m) (hr : ∀ y z : Space, g y y z = m (‖y‖ ^ 2) * ⟪y, z⟫) (x v : Space) :
    m (‖x‖ ^ 2) * (fderiv ℝ (fun y => fderiv ℝ (fun z : Space => w (‖z‖ ^ 2)) y v) x v -
      fderiv ℝ (fun z : Space => w (‖z‖ ^ 2)) x (christoffel g x v v)) =
    4 * (m (‖x‖ ^ 2) * deriv (deriv w) (‖x‖ ^ 2) - deriv w (‖x‖ ^ 2) * deriv m (‖x‖ ^ 2)) *
      ⟪x, v⟫ ^ 2 + deriv w (‖x‖ ^ 2) * (2 * g x v v + fderiv ℝ (fun y => g y v v) x x) := by
  rw [fderiv_fderiv_radial hw, fderiv_radial (hw.differentiable (by simp))]
  linear_combination (- 2 * deriv w (‖x‖ ^ 2)) * inner_christoffel_radial hm hr x v
end Conf
end RiemCalc
end OMA
namespace OMA
namespace RiemCalc
open OMA.S_mo_495278
lemma smooth_prim {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a c : ℝ) :
    ContDiff ℝ ∞ (fun q => c + ∫ x in a..q, f x) ∧
      ∀ q, HasDerivAt (fun q => c + ∫ x in a..q, f x) (f q) q := by
  have h : ∀ q, HasDerivAt (fun q => c + ∫ x in a..q, f x) (f q) q := fun q =>
    ((hf.continuous.integral_hasStrictDerivAt a q).hasDerivAt).const_add c
  refine ⟨contDiff_infty_iff_deriv.2 ⟨fun q => (h q).differentiableAt, ?_⟩, h⟩
  rwa [funext fun q => (h q).deriv]
theorem exists_profile {l : ℝ} (hl : 14 ≤ l) : ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧
    (∀ q, l / 4 ≤ deriv w q) ∧ (∀ q, 0 ≤ deriv (deriv w) q) ∧
    ∀ t, |t| ≤ 1 / (2 * l) → w (Real.exp (2 * t)) = -Real.log (1 - l * t) - t := by
  have l0 : 0 < l := by linarith
  let f : ℝ → ℝ := fun q => -Real.log (1 - l * (Real.log q / 2)) - Real.log q / 2
  let D : ℝ → ℝ := fun q => (l / (1 - l * (Real.log q / 2)) - 1) / (2 * q)
  let D2 : ℝ → ℝ := fun q => ((l / (1 - l * (Real.log q / 2)) - 1) ^ 2 + 1) / (4 * q ^ 2)
  let q1 := Real.exp (-(3 / (2 * l)))
  let p1 := Real.exp (-(1 / l))
  let p2 := Real.exp (1 / l)
  let q2 := Real.exp (3 / (2 * l))
  have e0 : 1 / l < 3 / (2 * l) := by
    rw [div_lt_div_iff₀ l0 (by linarith)]; linarith
  have e1 : 0 < 1 / l := by positivity
  have h1 : q1 < p1 := Real.exp_lt_exp.2 (by linarith)
  have h2 : p2 < q2 := Real.exp_lt_exp.2 e0
  have h3 : p1 ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h4 : 1 ≤ p2 := Real.one_le_exp e1.le
  have q0 : 0 < q1 := Real.exp_pos _
  have hU : ∀ q, 0 < q → q ≤ q2 → 0 < 1 - l * (Real.log q / 2) := fun q hq h => by
    have := (Real.log_le_iff_le_exp hq).2 h
    have h5 := mul_le_mul_of_nonneg_left this l0.le
    have : l * (3 / (2 * l)) = 3 / 2 := by field_simp
    linarith
  have hf : ∀ q, 0 < q → q ≤ q2 → HasDerivAt f (D q) q := fun q hq h => by
    have h5 := hU q hq h
    have h6 := (Real.hasDerivAt_log hq.ne').div_const 2
    refine HasDerivAt.congr_deriv (show HasDerivAt f _ q from
      (((h6.const_mul l).const_sub 1).log h5.ne').neg.sub h6) ?_
    simp only [D]
    generalize 1 - l * (Real.log q / 2) = z at h5
    field_simp
  have hD : ∀ q, 0 < q → q ≤ q2 → HasDerivAt D (D2 q) q := fun q hq h => by
    have h5 := hU q hq h
    have h6 := (Real.hasDerivAt_log hq.ne').div_const 2
    refine HasDerivAt.congr_deriv (show HasDerivAt D _ q from
      (((hasDerivAt_const q l).div ((h6.const_mul l).const_sub 1) h5.ne').sub_const 1).div
      ((hasDerivAt_id q).const_mul 2) (by simpa using hq.ne')) ?_
    simp only [D2, Pi.div_apply]
    generalize 1 - l * (Real.log q / 2) = z at h5
    field_simp
    ring
  let th : ℝ → ℝ := fun q => Real.smoothTransition ((q - q1) / (p1 - q1)) *
    Real.smoothTransition ((q2 - q) / (q2 - p2))
  have t0 : ∀ q, 0 ≤ th q := fun q =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have t1 : ∀ q, th q ≤ 1 := fun q => mul_le_one₀ (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
  have t2 : ∀ q ≤ q1, th q = 0 := fun q hq => by
    simp only [th]
    rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have t3 : ∀ q, q2 ≤ q → th q = 0 := fun q hq => by
    simp only [th]
    rw [Real.smoothTransition.zero_of_nonpos (x := (q2 - q) / (q2 - p2)), mul_zero]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have t4 : ∀ q, p1 ≤ q → q ≤ p2 → th q = 1 := fun q hq hq' => by
    simp only [th]
    rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul]
    · exact (one_le_div (by linarith)).2 (by linarith)
    · exact (one_le_div (by linarith)).2 (by linarith)
  have tc : ContDiff ℝ ∞ th :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  let h : ℝ → ℝ := fun q => th q * D2 q
  have hh : ContDiff ℝ ∞ h := by
    rw [contDiff_iff_contDiffAt]
    intro q
    rcases le_or_gt q (q1 / 2) with hq | hq
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds (show q < q1 by linarith)] with y hy
      simp only [h, t2 y (le_of_lt hy), zero_mul]
    have hq' : 0 < q := by linarith
    rcases lt_or_ge q2 q with hq2 | hq2
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hq2] with y hy
      simp only [h, t3 y (le_of_lt hy), zero_mul]
    have h5 := hU q hq' hq2
    have h6 : ContDiffAt ℝ ∞ (fun q => 1 - l * (Real.log q / 2)) q :=
      contDiffAt_const.sub (contDiffAt_const.mul ((Real.contDiffAt_log.2 hq'.ne').div_const 2))
    exact tc.contDiffAt.mul ((((((contDiffAt_const.div h6 h5.ne').sub contDiffAt_const).pow 2).add
      contDiffAt_const)).div (contDiffAt_const.mul (contDiffAt_id.pow 2)) (by simpa using hq'.ne'))
  have h0 : ∀ q, 0 ≤ h q := fun q => mul_nonneg (t0 q) (by simp only [D2]; positivity)
  obtain ⟨Hc, Hd⟩ := smooth_prim hh 1 (D 1)
  set H : ℝ → ℝ := fun q => D 1 + ∫ x in (1 : ℝ)..q, h x with hH
  obtain ⟨Wc, Wd⟩ := smooth_prim Hc 1 0
  have dW : deriv (fun q => 0 + ∫ x in (1 : ℝ)..q, H x) = H := funext fun q => (Wd q).deriv
  have Hm : Monotone H := monotone_of_deriv_nonneg (fun q => (Hd q).differentiableAt)
    fun q => by rw [(Hd q).deriv]; exact h0 q
  have sub : ∀ q, p1 ≤ q → q ≤ p2 → ∀ y ∈ uIcc 1 q, p1 ≤ y ∧ y ≤ p2 := fun q a b y hy => by
    rw [mem_uIcc] at hy
    rcases hy with hy | hy <;> constructor <;> linarith [hy.1, hy.2]
  have HD : ∀ q, p1 ≤ q → q ≤ p2 → H q = D q := fun q a b => by
    have k := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 1) (b := q) (f := D) (f' := h)
      (fun y hy => by
        have := sub q a b y hy
        have k := hD y (by linarith) (by linarith)
        simpa only [h, t4 y this.1 this.2, one_mul] using k) (hh.continuous.intervalIntegrable _ _)
    simp only [hH, k]; ring
  have H1 : l / 4 ≤ H q1 := by
    have k : AntitoneOn (fun q => H q - D q) (Icc q1 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun q hq => ?_) (fun q hq => ?_)
        fun q hq => ?_
      · exact ((Hd q).sub (hD q (by linarith [hq.1]) (by linarith [hq.2]))).continuousAt.continuousWithinAt
      all_goals
        rw [interior_Icc] at hq
        have k := (Hd q).sub (hD q (by linarith [hq.1]) (by linarith [hq.2]))
      · exact k.differentiableAt.differentiableWithinAt
      · refine (k.deriv).trans_le ?_
        have : 0 ≤ D2 q := by simp only [D2]; positivity
        have := mul_le_mul_of_nonneg_right (t1 q) this
        simp only [h]; linarith
    have k1 := k (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (by linarith)
    have k2 : H 1 = D 1 := HD 1 h3 h4
    have k3 : l / 4 ≤ D q1 := by
      have : l * (Real.log q1 / 2) = -(3 / 4) := by
        simp only [q1, Real.log_exp]; field_simp; norm_num
      simp only [D, this]
      rw [le_div_iff₀ (by linarith)]
      have k4 : l / (1 - -(3 / 4)) = l * (4 / 7) := by norm_num; ring
      have : l / 4 * (2 * q1) ≤ l / 4 * 2 := by gcongr; linarith
      linarith
    simp only [k2] at k1
    linarith
  refine ⟨fun q => 0 + ∫ x in (1 : ℝ)..q, H x, Wc, fun q => ?_, fun q => ?_, fun t ht => ?_⟩
  · rw [dW]
    rcases le_total q1 q with hq | hq
    · exact H1.trans (Hm hq)
    · refine H1.trans_eq ?_
      have k : ∫ x in q..q1, h x = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
        intro y hy
        rw [uIcc_of_le hq] at hy
        simp only [h, t2 y hy.2, zero_mul]
      have k2 := intervalIntegral.integral_add_adjacent_intervals
        (hh.continuous.intervalIntegrable (μ := volume) 1 q) (hh.continuous.intervalIntegrable q q1)
      simp only [hH]; linarith
  · rw [dW, (Hd q).deriv]; exact h0 q
  · have ht := abs_le.1 ht
    have e2 : 1 / l = 2 * (1 / (2 * l)) := by field_simp
    have a : p1 ≤ Real.exp (2 * t) := Real.exp_le_exp.2 (by linarith)
    have b : Real.exp (2 * t) ≤ p2 := Real.exp_le_exp.2 (by linarith)
    have k := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 1) (b := Real.exp (2 * t))
      (f := f) (f' := H) (fun y hy => by
        have := sub _ a b y hy
        rw [HD y this.1 this.2]
        exact hf y (by linarith) (by linarith)) (Hc.continuous.intervalIntegrable _ _)
    simp only [k, f, Real.log_exp]
    simp
lemma skew_last {g : Space → Space →L[ℝ] Space →L[ℝ] ℝ} [hg : IsSmoothMetric g] (x u v w : Space) :
    g x (riemCurv g x u v w) w = 0 := by
  have hf : ContDiff ℝ ∞ (fun y => g y w w) :=
    (hg.smooth.clm_apply contDiff_const).clm_apply contDiff_const
  have h1 : ∀ y a, fderiv ℝ (fun y => g y w w) y a = 2 * g y (christoffel g y a w) w := by
    intro y a
    obtain ⟨γ, h0, hγ⟩ := exists_curve y a
    have k := ((hf.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hγ).unique
      (hasDerivAt_g_along (g := g) hγ (hasDerivAt_const 0 w) (hasDerivAt_const 0 w))
    simp only [h0, zero_add, hg.symm y w] at k
    rw [k]; ring
  have h2 : ∀ a b, fderiv ℝ (fderiv ℝ (fun y => g y w w)) x a b =
      2 * (g x (dChristoffel g x a b w) w + g x (christoffel g x a (christoffel g x b w)) w +
        g x (christoffel g x b w) (christoffel g x a w)) := by
    intro a b
    obtain ⟨γ, h0, hγ⟩ := exists_curve x a
    have hd : ContDiff ℝ ∞ (fderiv ℝ (fun y => g y w w)) := hf.fderiv_right (by simp)
    have k := ((hd.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 hγ).clm_apply
      (hasDerivAt_const 0 b)
    have hc := hasDerivAt_christoffel (g := g) h0 hγ b w
    have k2 := (hasDerivAt_g_along (g := g) hγ hc (hasDerivAt_const 0 w)).const_mul 2
    simp only [Function.comp_apply, h1] at k
    have k3 := k.unique k2
    simp only [h0, christoffel_zero_left, map_zero, zero_apply, mul_zero, add_zero, zero_add, map_add, add_apply] at k3
    exact k3
  have h3 := snd_symm hf x u v
  rw [h2, h2, hg.symm x (christoffel g x u w)] at h3
  simp only [riemCurv, map_add, map_sub, add_apply, sub_apply]
  linarith
lemma riemCurv_comb {g : Space → Space →L[ℝ] Space →L[ℝ] ℝ} [IsSmoothMetric g] (x u v w : Space)
    (a b : ℝ) : riemCurv g x (a • u + b • v) v w = a • riemCurv g x u v w := by
  have h1 : ∀ z y, dChristoffel g x (a • u + b • v) z y =
      a • dChristoffel g x u z y + b • dChristoffel g x v z y := fun z y => by
    simp only [dChristoffel, map_add, map_smul, smul_add, Finset.sum_add_distrib, Finset.smul_sum,
      smul_comm a, smul_comm b]
  have h2 : ∀ z y, dChristoffel g x z (a • u + b • v) y =
      a • dChristoffel g x z u y + b • dChristoffel g x z v y := fun z y => by
    simp only [dChristoffel, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul, add_smul,
      Finset.sum_add_distrib, Finset.smul_sum, mul_assoc, ← smul_smul]
  simp only [riemCurv, h1, h2, christoffel_add_left, christoffel_smul_left, christoffel_add_right,
    christoffel_smul_right]
  module
lemma gram_bound {g : Space → Space →L[ℝ] Space →L[ℝ] ℝ} [hg : IsSmoothMetric g] {x : Space}
    {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (h1 : ∀ v, c * ‖v‖ ^ 2 ≤ g x v v)
    (h2 : ∀ u v, g x (riemCurv g x u v v) u ≤ B * (‖u‖ ^ 2 * ‖v‖ ^ 2)) (u v : Space) :
    g x (riemCurv g x u v v) u ≤ B / c ^ 2 * (g x u u * g x v v - g x u v ^ 2) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simpa using h2 u 0
  have hp := hg.pos x v hv
  have h3 := h2 (g x v v • u + (-g x u v) • v) v
  have h4 := h1 (g x v v • u + (-g x u v) • v)
  have h5 := h1 v
  have h6 : (c * ‖g x v v • u + (-g x u v) • v‖ ^ 2) * (c * ‖v‖ ^ 2) ≤
      g x (g x v v • u + (-g x u v) • v) (g x v v • u + (-g x u v) • v) * g x v v :=
    mul_le_mul h4 h5 (by positivity) (g_nonneg x _)
  have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ B / c ^ 2 by positivity)
  have h8 : ∀ a b : ℝ, B / c ^ 2 * (c * a * (c * b)) = B * (a * b) := fun a b => by
    field_simp
  rw [h8] at h7
  have h9 := h3.trans h7
  rw [riemCurv_comb] at h9
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, skew_last, hg.symm x v u] at h9
  refine le_of_mul_le_mul_left ?_ (pow_pos hp 2)
  linear_combination h9
lemma fderiv_scale {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : Space → G}
    (hf : Differentiable ℝ f) {t c : ℝ} (ht : 0 < t) {x : Space}
    (h : ∀ᶠ y in 𝓝 x, f (t • y) = c • f y) (u : Space) :
    fderiv ℝ f (t • x) u = (t⁻¹ * c) • fderiv ℝ f x u := by
  have h1 : HasFDerivAt (fun y => f (t • y)) _ x :=
    (hf (t • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul t)
  have h2 := (h1.congr_of_eventuallyEq (h.mono fun _ h => h.symm)).unique
    ((hf x).hasFDerivAt.const_smul c)
  have h3 := congrArg (fun L => L u) h2
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul] at h3
  rw [mul_smul, ← h3, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
lemma riemCurv_scale {g : Space → Space →L[ℝ] Space →L[ℝ] ℝ} [hg : IsSmoothMetric g] {t : ℝ}
    (ht : 0 < t) {x : Space} (h : ∀ᶠ y in 𝓝 x, g (t • y) = g y) (u v w : Space) :
    riemCurv g (t • x) u v w = (t⁻¹ ^ 2) • riemCurv g x u v w := by
  have h1 : ∀ i j k, ∀ᶠ y in 𝓝 x, dgComp g i j k (t • y) = t⁻¹ * dgComp g i j k y := fun i j k => by
    filter_upwards [h.eventually_nhds] with y hy
    have := fderiv_scale ((contDiff_gComp (g := g) j k).differentiable (by simp)) (c := 1) ht
      (hy.mono fun z hz => by simp only [gComp, hz, one_smul]) (eVec i)
    simpa only [dgComp, mul_one, smul_eq_mul] using this
  have h2 : ∀ i j, ∀ᶠ y in 𝓝 x, gammaBasis g i j (t • y) = t⁻¹ • gammaBasis g i j y := fun i j => by
    filter_upwards [h, eventually_all.2 fun k => h1 i j k, eventually_all.2 fun k => h1 j i k,
      eventually_all.2 fun k => h1 k i j] with y a b c d
    simp only [gammaBasis, gInv, koszulDual, a, b, c, d, ← map_smul, Finset.smul_sum, smul_smul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    ring
  have h3 : ∀ i j a, fderiv ℝ (gammaBasis g i j) (t • x) a =
      (t⁻¹ ^ 2) • fderiv ℝ (gammaBasis g i j) x a := fun i j a => by
    rw [fderiv_scale ((contDiff_gammaBasis (g := g) i j).differentiable (by simp)) ht (h2 i j), sq]
  have h4 : ∀ a b c, dChristoffel g (t • x) a b c = (t⁻¹ ^ 2) • dChristoffel g x a b c :=
    fun a b c => by simp only [dChristoffel, h3, Finset.smul_sum, smul_comm (t⁻¹ ^ 2)]
  have h5 : ∀ a b, christoffel g (t • x) a b = t⁻¹ • christoffel g x a b := fun a b => by
    simp only [christoffel, (h2 _ _).self_of_nhds, Finset.smul_sum, smul_comm t⁻¹]
  simp only [riemCurv, h4, h5, christoffel_smul_right, smul_smul, smul_add, smul_sub, sq]
lemma cont_curv {F : ℝ → Space → Space →L[ℝ] Space →L[ℝ] ℝ}
    (hF : ContDiff ℝ ∞ (fun p : ℝ × Space => F p.1 p.2)) (hm : ∀ s, IsSmoothMetric (F s)) :
    Continuous (fun p : (ℝ × Space) × (Space × Space) =>
      F p.1.1 p.1.2 (riemCurv (F p.1.1) p.1.2 p.2.1 p.2.2 p.2.2) p.2.1) := by
  have c1 : ∀ j k, ContDiff ℝ ∞ (fun p : ℝ × Space => gComp (F p.1) j k p.2) := fun j k =>
    (hF.clm_apply contDiff_const).clm_apply contDiff_const
  have c2 : ∀ i j k, ContDiff ℝ ∞ (fun p : ℝ × Space => dgComp (F p.1) i j k p.2) := fun i j k =>
    (ContDiff.fderiv (f := fun p : ℝ × Space => gComp (F p.1) j k) (m := ∞)
      ((c1 j k).comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd (by simp)).clm_apply
        contDiff_const
  have c3 : ContDiff ℝ ∞ (fun p : ℝ × Space => gInv (F p.1) p.2) := contDiff_iff_contDiffAt.2
    fun p => ((g_isInvertible (g := F p.1) p.2).contDiffAt_map_inverse).comp p hF.contDiffAt
  have c4 : ∀ i j, ContDiff ℝ ∞ (fun p : ℝ × Space => gammaBasis (F p.1) i j p.2) := fun i j =>
    c3.clm_apply (ContDiff.sum fun k _ => (contDiff_const.mul (((c2 i j k).add (c2 j i k)).sub
      (c2 k i j))).smul contDiff_const)
  have c5 : ∀ i j, Continuous (fun p : ℝ × Space => fderiv ℝ (gammaBasis (F p.1) i j) p.2) :=
    fun i j => (ContDiff.fderiv (n := 0) (f := fun p : ℝ × Space => gammaBasis (F p.1) i j) (m := ∞)
      ((c4 i j).comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd (by simp)).continuous
  have ap : ∀ i, Continuous (fun v : Space => v i) := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous
  have c6 : ∀ {A B : (ℝ × Space) × (Space × Space) → Space}, Continuous A → Continuous B →
      Continuous (fun p => christoffel (F p.1.1) p.1.2 (A p) (B p)) := fun hA hB =>
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (((ap i).comp hA).mul ((ap j).comp hB)).smul ((c4 i j).continuous.comp continuous_fst)
  have c7 : ∀ {A B C : (ℝ × Space) × (Space × Space) → Space}, Continuous A → Continuous B →
      Continuous C → Continuous (fun p => dChristoffel (F p.1.1) p.1.2 (A p) (B p) (C p)) :=
    fun hA hB hC => continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (((ap i).comp hB).mul ((ap j).comp hC)).smul (((c5 i j).comp continuous_fst).clm_apply hA)
  have hu : Continuous (fun p : (ℝ × Space) × (Space × Space) => p.2.1) := continuous_snd.fst
  have hv : Continuous (fun p : (ℝ × Space) × (Space × Space) => p.2.2) := continuous_snd.snd
  exact ((hF.continuous.comp continuous_fst).clm_apply ((((c7 hu hv hv).sub (c7 hv hu hv)).add
    (c6 hu (c6 hv hv))).sub (c6 hv (c6 hu hv)))).clm_apply hu
def sqForm (x : Space) : Space →L[ℝ] Space →L[ℝ] ℝ := (innerSL ℝ x).smulRight (innerSL ℝ x)
def coneForm (T : Space → Space →L[ℝ] Space →L[ℝ] ℝ) (x : Space) : Space →L[ℝ] Space →L[ℝ] ℝ :=
  (‖x‖ ^ 2)⁻¹ • sqForm x + T x
def euc : Space →L[ℝ] Space →L[ℝ] ℝ := innerSL ℝ
def coreForm (M : ℝ) (x : Space) : Space →L[ℝ] Space →L[ℝ] ℝ :=
  (1 + M * ‖x‖ ^ 2)⁻¹ • (euc + M • sqForm x)
def cut (q : ℝ) : ℝ := Real.smoothTransition ((q - 1 / 16) / (3 / 16))
def baseG (M : ℝ) (T : Space → Space →L[ℝ] Space →L[ℝ] ℝ) (x : Space) :
    Space →L[ℝ] Space →L[ℝ] ℝ :=
  (1 - cut (‖x‖ ^ 2)) • coreForm M x + cut (‖x‖ ^ 2) • coneForm T x
lemma coneForm_apply (T : Space → Space →L[ℝ] Space →L[ℝ] ℝ) (x u v : Space) :
    coneForm T x u v = (‖x‖ ^ 2)⁻¹ * (⟪x, u⟫ * ⟪x, v⟫) + T x u v := rfl
lemma coreForm_apply (M : ℝ) (x u v : Space) :
    coreForm M x u v = (1 + M * ‖x‖ ^ 2)⁻¹ * (⟪u, v⟫ + M * (⟪x, u⟫ * ⟪x, v⟫)) := rfl
lemma baseG_apply (M : ℝ) (T : Space → Space →L[ℝ] Space →L[ℝ] ℝ) (x u v : Space) :
    baseG M T x u v = (1 - cut (‖x‖ ^ 2)) * coreForm M x u v + cut (‖x‖ ^ 2) * coneForm T x u v := rfl
lemma cut_smooth : ContDiff ℝ ∞ cut :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
lemma cut_zero {q : ℝ} (h : q ≤ 1 / 16) : cut q = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
lemma cut_one {q : ℝ} (h : 1 / 4 ≤ q) : cut q = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
lemma cut_nonneg (q : ℝ) : 0 ≤ cut q := Real.smoothTransition.nonneg _
lemma cut_le (q : ℝ) : cut q ≤ 1 := Real.smoothTransition.le_one _
lemma cut_mono : Monotone cut := fun a b h => Real.smoothTransition.monotone (by linarith)
lemma baseG_smooth {M : ℝ} (hM : 0 ≤ M) {F : ℝ → Space → Space →L[ℝ] Space →L[ℝ] ℝ}
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × Space => F p.1 p.2) {p | p.2 ≠ 0}) :
    ContDiff ℝ ∞ (fun p : ℝ × Space => baseG M (F p.1) p.2) := by
  refine contDiff_clm_apply_iff.2 fun u => contDiff_clm_apply_iff.2 fun v => ?_
  have hx : ContDiff ℝ ∞ (fun p : ℝ × Space => p.2) := contDiff_snd
  have hn : ContDiff ℝ ∞ (fun p : ℝ × Space => ‖p.2‖ ^ 2) := hx.norm_sq ℝ
  have hi : ∀ w, ContDiff ℝ ∞ (fun p : ℝ × Space => ⟪p.2, w⟫) := fun w => hx.inner ℝ contDiff_const
  have hc : ContDiff ℝ ∞ (fun p : ℝ × Space => cut (‖p.2‖ ^ 2)) := cut_smooth.comp hn
  simp only [baseG_apply]
  refine ((contDiff_const.sub hc).mul ?_).add ?_
  · simp only [coreForm_apply]
    exact ((contDiff_const.add (contDiff_const.mul hn)).inv fun p => by positivity).mul
      (contDiff_const.add (contDiff_const.mul ((hi u).mul (hi v))))
  · rw [contDiff_iff_contDiffAt]
    intro p
    rcases eq_or_ne p.2 0 with h | h
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have : ∀ᶠ q : ℝ × Space in 𝓝 p, ‖q.2‖ ^ 2 < 1 / 16 :=
        hn.continuous.continuousAt.eventually_lt continuousAt_const (by simp [h])
      filter_upwards [this] with q hq
      rw [cut_zero hq.le, zero_mul]
    · have k := hF.contDiffAt ((isOpen_ne.preimage continuous_snd).mem_nhds h)
      simp only [coneForm_apply]
      exact hc.contDiffAt.mul (((hn.contDiffAt.inv (by simpa using h)).mul
        ((hi u).mul (hi v)).contDiffAt).add
        ((k.clm_apply contDiffAt_const).clm_apply contDiffAt_const))
section one
variable {M : ℝ} {T : Space → Space →L[ℝ] Space →L[ℝ] ℝ}
lemma coneForm_scale (hh : ∀ x (t : ℝ), 0 < t → T (t • x) = T x) {t : ℝ} (ht : 0 < t) (x : Space) :
    coneForm T (t • x) = coneForm T x := by
  ext u v
  simp only [coneForm_apply, hh x t ht, norm_smul, inner_smul_left, Real.norm_of_nonneg ht.le,
    conj_trivial, mul_pow, mul_inv]
  field_simp
lemma coreForm_pos (hM : 0 ≤ M) (x v : Space) (hv : v ≠ 0) : 0 < coreForm M x v v := by
  rw [coreForm_apply, real_inner_self_eq_norm_sq]
  have := norm_pos_iff.2 hv
  have := mul_nonneg hM (mul_self_nonneg ⟪x, v⟫)
  positivity
lemma baseG_radial (hM : 0 ≤ M) (h0 : ∀ x v, T x x v = 0) (x v : Space) :
    baseG M T x x v = ⟪x, v⟫ := by
  have h1 : coreForm M x x v = ⟪x, v⟫ := by
    have : 0 < 1 + M * ‖x‖ ^ 2 := by positivity
    rw [coreForm_apply, real_inner_self_eq_norm_sq]
    field_simp
  have h2 : coneForm T x x v = ⟪x, v⟫ := by
    rw [coneForm_apply, h0, real_inner_self_eq_norm_sq]
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have := norm_pos_iff.2 hx
      field_simp
      ring
  rw [baseG_apply, h1, h2]; ring
lemma baseG_deriv (hM : 0 ≤ M) (hh : ∀ x (t : ℝ), 0 < t → T (t • x) = T x)
    (hd : Differentiable ℝ (baseG M T)) (x v : Space) :
    fderiv ℝ (fun y => baseG M T y v v) x x =
      (1 - cut (‖x‖ ^ 2)) * (2 * M * (⟪x, v⟫ ^ 2 - ‖x‖ ^ 2 * ⟪v, v⟫) / (1 + M * ‖x‖ ^ 2) ^ 2) +
      2 * ‖x‖ ^ 2 * deriv cut (‖x‖ ^ 2) * (coneForm T x v v - coreForm M x v v) := by
  obtain ⟨γ, h0, hγ⟩ : ∃ γ : ℝ → Space, γ = (fun s => (1 + s) • x) ∧ HasDerivAt γ x 0 :=
    ⟨_, rfl, by simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const x⟩
  have g0 : γ 0 = x := by simp [h0]
  have hd' : DifferentiableAt ℝ (fun y => baseG M T y v v) (γ 0) :=
    ((hd _).clm_apply (differentiableAt_const v)).clm_apply (differentiableAt_const v)
  have h1 := hd'.hasFDerivAt.comp_hasDerivAt 0 hγ
  have hn := hγ.norm_sq
  have hc := (cut_smooth.differentiable (by simp) (‖γ 0‖ ^ 2)).hasDerivAt.comp 0 hn
  have hi := hγ.inner ℝ (hasDerivAt_const 0 v)
  have hS := ((hn.const_mul M).const_add 1).inv (by rw [g0]; positivity)
  have hS := hS.mul (((hi.mul hi).const_mul M).const_add ⟪v, v⟫)
  have h2 := ((hc.const_sub 1).mul hS).add (hc.mul (hasDerivAt_const 0 (coneForm T x v v)))
  have h3 := h2.congr_of_eventuallyEq (f₁ := (fun y => baseG M T y v v) ∘ γ) (by
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with s hs
    have hs : 0 < 1 + s := by linarith [mem_Ioi.1 hs]
    have : coneForm T (γ s) = coneForm T x := by rw [h0]; exact coneForm_scale hh hs x
    simp only [Function.comp_apply, baseG_apply, this]
    rfl)
  have h4 := h1.unique h3
  simp only [g0, Function.comp_apply, Pi.mul_apply, Pi.inv_apply, inner_zero_right, zero_add, real_inner_self_eq_norm_sq] at h4
  rw [h4, coreForm_apply, real_inner_self_eq_norm_sq]
  have : 0 < 1 + M * ‖x‖ ^ 2 := by positivity
  generalize deriv cut (‖x‖ ^ 2) = a
  field_simp
  ring
lemma baseG_hess (hM : 0 ≤ M) (h0 : ∀ x v, T x x v = 0) (hh : ∀ x (t : ℝ), 0 < t → T (t • x) = T x)
    [IsSmoothMetric (baseG M T)] (hCS : ∀ x v, 1 / 16 ≤ ‖x‖ ^ 2 → coreForm M x v v ≤ coneForm T x v v)
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) {k : ℝ} (hk : 0 ≤ k) (h1 : ∀ q, k ≤ deriv w q)
    (h2 : ∀ q, 0 ≤ deriv (deriv w) q) (x v : Space) :
    2 * k / (1 + M / 4) * baseG M T x v v ≤
      fderiv ℝ (fun y => fderiv ℝ (fun z : Space => w (‖z‖ ^ 2)) y v) x v -
      fderiv ℝ (fun z : Space => w (‖z‖ ^ 2)) x (christoffel (baseG M T) x v v) := by
  have e := hess_radial (g := baseG M T) (m := fun _ => 1) hw (differentiable_const _)
    (fun y z => by rw [baseG_radial hM h0, one_mul]) x v
  rw [baseG_deriv hM hh ((IsSmoothMetric.smooth (g := baseG M T)).differentiable (by simp))] at e
  simp only [one_mul, deriv_const, mul_zero, sub_zero] at e
  rw [e]
  have p0 : 0 ≤ ‖x‖ ^ 2 := by positivity
  have hg := g_nonneg (g := baseG M T) x v
  have a0 := cut_nonneg (‖x‖ ^ 2)
  have a1 := cut_le (‖x‖ ^ 2)
  have hS : 0 ≤ coreForm M x v v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (coreForm_pos hM x v hv).le
  have key : 2 / (1 + M / 4) * baseG M T x v v ≤ 2 * baseG M T x v v +
      ((1 - cut (‖x‖ ^ 2)) * (2 * M * (⟪x, v⟫ ^ 2 - ‖x‖ ^ 2 * ⟪v, v⟫) / (1 + M * ‖x‖ ^ 2) ^ 2) +
      2 * ‖x‖ ^ 2 * deriv cut (‖x‖ ^ 2) * (coneForm T x v v - coreForm M x v v)) := by
    have t1 : 0 ≤ 2 * ‖x‖ ^ 2 * deriv cut (‖x‖ ^ 2) * (coneForm T x v v - coreForm M x v v) := by
      rcases le_total (‖x‖ ^ 2) (1 / 16) with h | h
      · have : IsLocalMin cut (‖x‖ ^ 2) := Eventually.of_forall fun q => by
          rw [cut_zero h]; exact cut_nonneg q
        rw [this.deriv_eq_zero]; simp
      · have := cut_mono.deriv_nonneg (x := ‖x‖ ^ 2)
        have := sub_nonneg.2 (hCS x v h)
        positivity
    have t2 : 2 / (1 + M / 4) ≤ 2 := div_le_self (by norm_num) (by linarith)
    have t3 : cut (‖x‖ ^ 2) * (2 / (1 + M / 4) * coneForm T x v v) ≤
        cut (‖x‖ ^ 2) * (2 * coneForm T x v v) := by
      rcases le_total (‖x‖ ^ 2) (1 / 16) with h | h
      · rw [cut_zero h]; simp
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right t2 (hS.trans (hCS x v h))) a0
    have t4 : (1 - cut (‖x‖ ^ 2)) * (2 / (1 + M / 4) * coreForm M x v v) ≤ (1 - cut (‖x‖ ^ 2)) *
        (2 * coreForm M x v v +
          2 * M * (⟪x, v⟫ ^ 2 - ‖x‖ ^ 2 * ⟪v, v⟫) / (1 + M * ‖x‖ ^ 2) ^ 2) := by
      rcases le_total (1 / 4) (‖x‖ ^ 2) with h | h
      · rw [cut_one h]; simp
      · refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        have s1 : 2 / (1 + M / 4) ≤ 2 / (1 + M * ‖x‖ ^ 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
        refine (mul_le_mul_of_nonneg_right s1 hS).trans ?_
        rw [coreForm_apply, ← sub_nonneg]
        have s2 : 0 < 1 + M * ‖x‖ ^ 2 := by positivity
        have s3 : (2 * ((1 + M * ‖x‖ ^ 2)⁻¹ * (⟪v, v⟫ + M * (⟪x, v⟫ * ⟪x, v⟫))) +
          2 * M * (⟪x, v⟫ ^ 2 - ‖x‖ ^ 2 * ⟪v, v⟫) / (1 + M * ‖x‖ ^ 2) ^ 2) -
          2 / (1 + M * ‖x‖ ^ 2) * ((1 + M * ‖x‖ ^ 2)⁻¹ * (⟪v, v⟫ + M * (⟪x, v⟫ * ⟪x, v⟫))) =
          2 * M * ⟪x, v⟫ ^ 2 / (1 + M * ‖x‖ ^ 2) := by
          field_simp
          ring
        rw [s3]
        positivity
    rw [baseG_apply]
    linarith
  have k1 := mul_le_mul_of_nonneg_left key (hk.trans (h1 (‖x‖ ^ 2)))
  have k2 : k * (2 / (1 + M / 4) * baseG M T x v v) ≤
      deriv w (‖x‖ ^ 2) * (2 / (1 + M / 4) * baseG M T x v v) :=
    mul_le_mul_of_nonneg_right (h1 _) (by positivity)
  have k3 : 0 ≤ 4 * deriv (deriv w) (‖x‖ ^ 2) * ⟪x, v⟫ ^ 2 := by
    have := h2 (‖x‖ ^ 2)
    positivity
  have k4 : 2 * k / (1 + M / 4) * baseG M T x v v = k * (2 / (1 + M / 4) * baseG M T x v v) := by ring
  linarith
end one
lemma unif_pos {K : Set (ℝ × Space)} (hK : IsCompact K) {F : ℝ × Space → Space →L[ℝ] Space →L[ℝ] ℝ}
    (hF : ContinuousOn F K) (hp : ∀ p ∈ K, ∀ v, v ≠ 0 → 0 < F p v v) :
    ∃ c > 0, ∀ p ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ F p v v := by
  have hc : IsCompact (K ×ˢ Metric.sphere (0 : Space) 1) := hK.prod (isCompact_sphere 0 1)
  have hG : ContinuousOn (fun q : (ℝ × Space) × Space => F q.1 q.2 q.2)
      (K ×ˢ Metric.sphere (0 : Space) 1) :=
    ((hF.comp continuousOn_fst fun q hq => hq.1).clm_apply continuousOn_snd).clm_apply
      continuousOn_snd
  have h1 : ∃ c > 0, ∀ q ∈ K ×ˢ Metric.sphere (0 : Space) 1, c ≤ F q.1 q.2 q.2 := by
    rcases (K ×ˢ Metric.sphere (0 : Space) 1).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨q, hq, hm⟩ := hc.exists_isMinOn h hG
      refine ⟨_, hp q.1 hq.1 q.2 fun h0 => ?_, fun q' hq' => hm hq'⟩
      have := hq.2
      simp [h0] at this
  obtain ⟨c, c0, hc⟩ := h1
  refine ⟨c, c0, fun p hpK v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hn := norm_pos_iff.2 hv
  have h2 := hc (p, ‖v‖⁻¹ • v) ⟨hpK, by simp [norm_smul, hn.ne']⟩
  simp only [map_smul, smul_apply, smul_eq_mul] at h2
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖v‖)
  refine h3.trans_eq ?_
  field_simp
lemma unif_curv {F : ℝ → Space → Space →L[ℝ] Space →L[ℝ] ℝ}
    (hF : ContDiff ℝ ∞ (fun p : ℝ × Space => F p.1 p.2)) (hm : ∀ s, IsSmoothMetric (F s))
    (hr : ∀ s x (t : ℝ), 1 ≤ t → 1 / 2 < ‖x‖ → F s (t • x) = F s x) :
    ∃ c > 0, ∃ B ≥ 0, ∀ s ∈ Icc (-2 : ℝ) 2, ∀ x, (∀ v, c * ‖v‖ ^ 2 ≤ F s x v v) ∧
      ∀ u v, F s x (riemCurv (F s) x u v v) u ≤ B * (F s x u u * F s x v v - F s x u v ^ 2) := by
  have hK : IsCompact (Icc (-2 : ℝ) 2 ×ˢ Metric.closedBall (0 : Space) 1) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨c, c0, hc⟩ := unif_pos hK hF.continuous.continuousOn fun p _ v hv => (hm p.1).pos p.2 v hv
  obtain ⟨B, hB⟩ := (hK.prod ((isCompact_closedBall (0 : Space) 1).prod
    (isCompact_closedBall (0 : Space) 1))).exists_bound_of_continuousOn (cont_curv hF hm).continuousOn
  have h1 : ∀ s ∈ Icc (-2 : ℝ) 2, ∀ x, ‖x‖ ≤ 1 → ∀ u v,
      F s x (riemCurv (F s) x u v v) u ≤ |B| * (‖u‖ ^ 2 * ‖v‖ ^ 2) := by
    intro s hs x hx u v
    have := hm s
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    rcases eq_or_ne v 0 with rfl | hv
    · have : riemCurv (F s) x u 0 0 = 0 := by
        simp [riemCurv, dChristoffel, christoffel_zero_right]
      simp [this]
    have hu := norm_pos_iff.2 hu
    have hv := norm_pos_iff.2 hv
    have h2 := hB ((s, x), (‖u‖⁻¹ • u, ‖v‖⁻¹ • v)) ⟨⟨hs, by simpa using hx⟩,
      by simp [norm_smul, hu.ne'], by simp [norm_smul, hv.ne']⟩
    have h3 := ((le_abs_self _).trans h2).trans (le_abs_self B)
    have h4 : ∀ a b : ℝ, riemCurv (F s) x (a • u) (b • v) (b • v) =
        (a * b ^ 2) • riemCurv (F s) x u v v := fun a b => by
      simp only [riemCurv, dChristoffel, christoffel_smul_left, christoffel_smul_right, map_smul,
        PiLp.smul_apply, smul_eq_mul, smul_add, smul_sub, Finset.smul_sum, smul_smul]
      congr 1
      · congr 1
        · congr 1 <;> refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_ <;>
            congr 1 <;> ring
        · congr 1; ring
      · congr 1; ring
    simp only [h4, map_smul, smul_apply, smul_eq_mul] at h3
    have h5 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 by positivity)
    refine Eq.trans_le ?_ h5
    field_simp
  refine ⟨c, c0, |B| / c ^ 2, by positivity, fun s hs x => ?_⟩
  have := hm s
  rcases le_total ‖x‖ 1 with hx | hx
  · have h3 := hc (s, x) ⟨hs, by simpa using hx⟩
    exact ⟨h3, gram_bound c0 (abs_nonneg _) h3 (h1 s hs x hx)⟩
  · have hx0 : 0 < ‖x‖ := by linarith
    have hy : ‖‖x‖⁻¹ • x‖ = 1 := by simp [norm_smul, hx0.ne']
    have hxy : x = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hx0.ne', one_smul]
    generalize ‖x‖⁻¹ • x = y at hy hxy
    generalize ‖x‖ = t at hx hx0 hxy
    subst hxy
    have e1 := hr s y t hx (by rw [hy]; norm_num)
    have e2 : ∀ᶠ z in 𝓝 y, F s (t • z) = F s z := by
      filter_upwards [continuous_norm.continuousAt.eventually_const_lt
        (show 1 / 2 < ‖y‖ by rw [hy]; norm_num)] with z hz using hr s z t hx hz
    have h3 := hc (s, y) ⟨hs, by simp [hy]⟩
    refine ⟨fun v => by rw [e1]; exact h3 v, fun u v => ?_⟩
    have h4 := gram_bound c0 (abs_nonneg B) h3 (h1 s hs y hy.le) u v
    have h5 := cauchy_schwarz_g (g := F s) y u v
    rw [e1, riemCurv_scale hx0 e2]
    simp only [map_smul, smul_apply, smul_eq_mul]
    have h6 : t⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hx)
    have h7 : 0 ≤ |B| / c ^ 2 * (F s y u u * F s y v v - F s y u v ^ 2) :=
      mul_nonneg (by positivity) (by linarith)
    calc _ ≤ t⁻¹ ^ 2 * (|B| / c ^ 2 * (F s y u u * F s y v v - F s y u v ^ 2)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ ≤ _ := mul_le_of_le_one_left h7 h6
section one
variable {M c : ℝ} {T : Space → Space →L[ℝ] Space →L[ℝ] ℝ}
lemma baseG_far (T : Space → Space →L[ℝ] Space →L[ℝ] ℝ) {x : Space} (hx : 1 / 2 ≤ ‖x‖) :
    baseG M T x = coneForm T x := by
  have : (1 / 2 : ℝ) ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hx 2
  ext u v
  rw [baseG_apply, cut_one (by linarith)]; ring
lemma baseG_metric (hM : 0 ≤ M) (hG : ContDiff ℝ ∞ (baseG M T))
    (hs : ∀ x u v, x ≠ 0 → T x u v = T x v u) (cp : ∀ x v, x ≠ 0 → v ≠ 0 → 0 < coneForm T x v v) :
    IsSmoothMetric (baseG M T) := by
  refine ⟨hG, fun x u v => ?_, fun x v hv => ?_⟩
  · rw [baseG_apply, baseG_apply, coreForm_apply, coreForm_apply, coneForm_apply, coneForm_apply,
      real_inner_comm u v, mul_comm ⟪x, u⟫]
    rcases eq_or_ne x 0 with rfl | hx
    · simp [cut_zero]
    · rw [hs x u v hx]
  · rw [baseG_apply]
    have h1 := coreForm_pos hM x v hv
    have h2 := cut_le (‖x‖ ^ 2)
    rcases (cut_nonneg (‖x‖ ^ 2)).eq_or_lt with h | h
    · rw [← h]; simpa using h1
    · have hx : x ≠ 0 := by rintro rfl; rw [cut_zero (by simp)] at h; exact lt_irrefl _ h
      have h3 := cp x v hx hv
      have : 0 ≤ (1 - cut (‖x‖ ^ 2)) * coreForm M x v v := mul_nonneg (by linarith) h1.le
      positivity
lemma core_le (c0 : 0 < c) (hM : M = 16 / c) (f0 : ∀ x v, T x x v = 0)
    (fh : ∀ x (t : ℝ), 0 < t → T (t • x) = T x) (f1 : ∀ x w, x ≠ 0 → T x w x = 0)
    (hc : ∀ y z, ‖y‖ = 1 → c * ‖z‖ ^ 2 ≤ coneForm T y z z) (x v : Space) (hx : 1 / 16 ≤ ‖x‖ ^ 2) :
    coreForm M x v v ≤ coneForm T x v v := by
  have M0 : 0 ≤ M := by rw [hM]; positivity
  have p0 : 0 < ‖x‖ ^ 2 := by linarith
  have hx1 : x ≠ 0 := by rintro rfl; simp at p0
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx1
  have hxx : ⟪x, x⟫ = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
  obtain ⟨z, hz⟩ : ∃ z, z = v - (⟪x, v⟫ / ‖x‖ ^ 2) • x := ⟨_, rfl⟩
  have z1 : ⟪x, z⟫ = 0 := by
    rw [hz, inner_sub_right, inner_smul_right, hxx]; field_simp; ring
  have z2 : T x z z = T x v v := by
    simp only [hz, map_sub, map_smul, sub_apply, smul_apply, f0, f1 x _ hx1, smul_zero, sub_zero]
  have z3 : ‖z‖ ^ 2 = ⟪v, v⟫ - ⟪x, v⟫ ^ 2 / ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [hz, inner_sub_right, inner_smul_right, inner_sub_left, inner_smul_left, hxx,
      conj_trivial, real_inner_comm x v]
    field_simp; ring
  have h1 := hc (‖x‖⁻¹ • x) z (by simp [norm_smul, hx0.ne'])
  rw [coneForm_scale fh (inv_pos.2 hx0) x, coneForm_apply, z1, z2, z3] at h1
  have h2 : (1 + M * ‖x‖ ^ 2)⁻¹ ≤ c := by
    rw [inv_le_comm₀ (by positivity) c0]
    have := mul_le_mul_of_nonneg_left hx M0
    have : M * (1 / 16) = c⁻¹ := by rw [hM]; field_simp
    linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (z3 ▸ sq_nonneg ‖z‖)
  have h4 : coreForm M x v v = (‖x‖ ^ 2)⁻¹ * (⟪x, v⟫ * ⟪x, v⟫) +
      (1 + M * ‖x‖ ^ 2)⁻¹ * (⟪v, v⟫ - ⟪x, v⟫ ^ 2 / ‖x‖ ^ 2) := by
    have : 0 < 1 + M * ‖x‖ ^ 2 := by positivity
    rw [coreForm_apply]; field_simp; ring
  rw [h4, coneForm_apply]
  linarith
structure Built (μ k l : ℝ) (U : Space → Space →L[ℝ] Space →L[ℝ] ℝ)
    (w : ℝ → ℝ) (G : Space → Space →L[ℝ] Space →L[ℝ] ℝ) : Prop where
  metric : IsSmoothMetric G
  base : IsSmoothMetric (baseG μ U)
  reg : ContDiff ℝ ∞ w
  slope : ∀ q, l / 4 ≤ deriv w q
  profile : ∀ t, |t| ≤ 1 / (2*l) → w (Real.exp (2*t)) = -Real.log (1-l*t) - t
  sec : ∀ x u v, G x (riemCurv G x u v v) u ≤ 0
  lower : ∃ c > 0, ∀ x v, c * ‖v‖ ^ 2 ≤ G x v v
  low : ∀ x v, k * ‖v‖ ^ 2 ≤ baseG μ U x v v
  conf : G = confMetric (baseG μ U) (fun y => w (‖y‖^2))
  hess : ∀ x v, 2 * (l/4) / (1+μ/4) * baseG μ U x v v ≤
    fderiv ℝ (fderiv ℝ (fun y : Space => w (‖y‖^2))) x v v -
    fderiv ℝ (fun y : Space => w (‖y‖^2)) x (christoffel (baseG μ U) x v v)
lemma ambient_one {k B l : ℝ} (M0 : 0 ≤ M) [IsSmoothMetric (baseG M T)] (f0 : ∀ x v, T x x v = 0)
    (fh : ∀ x (t : ℝ), 0 < t → T (t • x) = T x)
    (hCS : ∀ x v, 1 / 16 ≤ ‖x‖ ^ 2 → coreForm M x v v ≤ coneForm T x v v) (k0 : 0 < k)
    (hB1 : ∀ x v, k * ‖v‖ ^ 2 ≤ baseG M T x v v)
    (hB2 : ∀ x u v, baseG M T x (riemCurv (baseG M T) x u v v) u ≤
      B * (baseG M T x u u * baseG M T x v v - baseG M T x u v ^ 2))
    (l14 : 14 ≤ l) (hl : B * (1 + M / 4) ≤ l) :
    ∃ w G, Built M k l T w G := by
  have l0 : 0 < l := by linarith
  obtain ⟨w, hw, w1, w2, w3⟩ := exists_profile l14
  have hwd := hw.differentiable (by simp)
  have hφ : ContDiff ℝ ∞ (fun x : Space => w (‖x‖ ^ 2)) := hw.comp (contDiff_norm_sq ℝ)
  refine ⟨w, confMetric (baseG M T) fun x => w (‖x‖ ^ 2),
    isSmooth_conf hφ, inferInstance, hw, w1, w3, ?_, ?_, hB1, rfl, ?_⟩
  · refine conf_sec_nonpos_all hφ fun x => ⟨2 * (l / 4) / (1 + M / 4),
      baseG_hess M0 f0 fh hCS hw (by positivity) w1 w2 x, fun u v => ?_⟩
    refine (hB2 x u v).trans (mul_le_mul_of_nonneg_right ?_
      (by linarith [cauchy_schwarz_g (g := baseG M T) x u v]))
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    linarith
  · refine ⟨Real.exp (2 * w 0) * k, by positivity, fun x v => ?_⟩
    have wm : Monotone w := monotone_of_deriv_nonneg hwd fun q => by linarith [w1 q]
    have := wm (sq_nonneg ‖x‖)
    rw [confMetric_apply, mul_assoc]
    exact mul_le_mul (Real.exp_le_exp.2 (by linarith)) (hB1 x v) (by positivity)
      (Real.exp_pos _).le
  · intro x v
    rw [← fderiv_fderiv_apply hφ]
    exact baseG_hess M0 f0 fh hCS hw (by positivity) w1 w2 x v
end one
lemma unif_gamma {F : ℝ → Space → Space →L[ℝ] Space →L[ℝ] ℝ}
    (hF : ContDiff ℝ ∞ (fun p : ℝ × Space => F p.1 p.2)) (hm : ∀ s, IsSmoothMetric (F s)) :
    ∃ D > (0:ℝ), ∀ s ∈ Icc (-2 : ℝ) 2, ∀ x v : Space, ‖x‖ ≤ 2 →
      ‖christoffel (F s) x v v‖ ≤ D * ‖v‖^2 := by
  have c1 : ∀ j k, ContDiff ℝ ∞ (fun p : ℝ × Space => gComp (F p.1) j k p.2) := fun j k =>
    (hF.clm_apply contDiff_const).clm_apply contDiff_const
  have c2 : ∀ i j k, ContDiff ℝ ∞ (fun p : ℝ × Space => dgComp (F p.1) i j k p.2) := fun i j k =>
    (ContDiff.fderiv (f := fun p : ℝ × Space => gComp (F p.1) j k) (m := ∞)
      ((c1 j k).comp (contDiff_fst.fst.prodMk contDiff_snd)) contDiff_snd (by simp)).clm_apply
        contDiff_const
  have c3 : ContDiff ℝ ∞ (fun p : ℝ × Space => gInv (F p.1) p.2) := contDiff_iff_contDiffAt.2
    fun p => ((g_isInvertible (g := F p.1) p.2).contDiffAt_map_inverse).comp p hF.contDiffAt
  have c4 : ∀ i j, ContDiff ℝ ∞ (fun p : ℝ × Space => gammaBasis (F p.1) i j p.2) := fun i j =>
    c3.clm_apply (ContDiff.sum fun k _ => (contDiff_const.mul (((c2 i j k).add (c2 j i k)).sub
      (c2 k i j))).smul contDiff_const)
  have ap : ∀ i, Continuous (fun v : Space => v i) := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous
  have h : Continuous (fun p : (ℝ × Space) × Space => christoffel (F p.1.1) p.1.2 p.2 p.2) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (((ap i).comp continuous_snd).mul ((ap j).comp continuous_snd)).smul ((c4 i j).continuous.comp continuous_fst)
  obtain ⟨B,hB⟩ := (((isCompact_Icc (a := (-2:ℝ)) (b := 2)).prod
    (isCompact_closedBall (0:Space) 2)).prod (isCompact_sphere (0:Space) 1)).exists_bound_of_continuousOn h.continuousOn
  refine ⟨|B|+1, by positivity, fun s hs x v hx => ?_⟩
  have := hm s
  rcases eq_or_ne v 0 with rfl | hv
  · simp [christoffel_zero_right]
  have hn := norm_pos_iff.2 hv
  have h2 := (hB ((s,x), ‖v‖⁻¹ • v) ⟨⟨hs,by simpa using hx⟩,by simp [norm_smul, hn.ne']⟩).trans
    (show B ≤ |B|+1 by linarith [le_abs_self B])
  simp only [christoffel_smul_left, christoffel_smul_right, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_norm] at h2
  refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖v‖))
  field_simp
lemma ambient_family {F : ℝ → Space → Space →L[ℝ] Space →L[ℝ] ℝ}
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × Space => F p.1 p.2) {p | p.2 ≠ 0})
    (hs : ∀ s x u v, x ≠ 0 → F s x u v = F s x v u) (f0 : ∀ s x v, F s x x v = 0)
    (fh : ∀ s x (t : ℝ), 0 < t → F s (t • x) = F s x)
    (cp : ∀ s x v, x ≠ 0 → v ≠ 0 → 0 < coneForm (F s) x v v) :
    ∃ M ≥ (0:ℝ), ∃ k > (0:ℝ), ∃ D > (0:ℝ), ∃ l0 : ℝ, 14 ≤ l0 ∧ ∀ l ≥ l0, ∀ s ∈ Icc (-2 : ℝ) 2,
      ∃ w G, Built M k l (F s) w G ∧
        ∀ x v : Space, ‖x‖ ≤ 2 → ‖christoffel (baseG M (F s)) x v v‖ ≤ D * ‖v‖^2 := by
  obtain ⟨c, c0, hc⟩ := unif_pos (F := fun p => coneForm (F p.1) p.2)
    ((isCompact_Icc (a := (-2 : ℝ)) (b := 2)).prod (isCompact_sphere (0 : Space) 1))
    ((baseG_smooth le_rfl hF).continuous.continuousOn.congr fun p hp =>
      (baseG_far (F p.1) (by rw [mem_sphere_zero_iff_norm.1 hp.2]; norm_num)).symm)
    fun p hp v hv => cp _ _ v (fun h => by have := hp.2; simp [h] at this) hv
  obtain ⟨M, hM⟩ : ∃ M, M = 16 / c := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; positivity
  have hCS : ∀ s ∈ Icc (-2 : ℝ) 2, ∀ x v, 1 / 16 ≤ ‖x‖ ^ 2 →
      coreForm M x v v ≤ coneForm (F s) x v v := fun s hs' =>
    core_le c0 hM (f0 s) (fh s) (fun x w hx => (hs s x w x hx).trans (f0 s x w))
      fun y z hy => hc (s, y) ⟨hs', by simp [hy]⟩ z
  have hG := baseG_smooth M0 hF
  have hG' : ∀ s, ContDiff ℝ ∞ (baseG M (F s)) := fun s =>
    ContDiff.comp (g := fun p : ℝ × Space => baseG M (F p.1) p.2) (f := fun x => (s, x)) hG
      (contDiff_const.prodMk contDiff_id)
  have hm : ∀ s, IsSmoothMetric (baseG M (F s)) := fun s =>
    baseG_metric M0 (hG' s) (fun x u v hx => hs s x u v hx)
      (cp s)
  have far : ∀ s x, 1 / 2 ≤ ‖x‖ → baseG M (F s) x = coneForm (F s) x := fun s x hx => baseG_far _ hx
  obtain ⟨k, k0, B, B0, hB⟩ := unif_curv hG hm fun s x t ht hx => by
    rw [far s x hx.le, far s _ (by
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      exact hx.le.trans (le_mul_of_one_le_left (norm_nonneg x) ht)),
      coneForm_scale (fh s) (by linarith)]
  obtain ⟨D,D0,hD⟩ := unif_gamma hG hm
  refine ⟨M, M0, k, k0, D, D0, 14 + B * (1 + M / 4), ?_, fun l hl s hs2 => ?_⟩
  · have : 0 ≤ B * (1 + M / 4) := by positivity
    linarith
  have i2 : 0 ≤ B * (1 + M / 4) := by positivity
  have := hm s
  obtain ⟨w,G,h⟩ := ambient_one M0 (f0 s) (fh s) (hCS s hs2) k0 (fun x => (hB s hs2 x).1)
    (fun x => (hB s hs2 x).2) (by linarith) (by linarith)
  exact ⟨w,G,h,hD s hs2⟩
theorem exists_ambient {a : ℝ} (ha : 0 < a) {T : ℝ → Space → Space →L[ℝ] Space →L[ℝ] ℝ}
    (hT : ContDiffOn ℝ ∞ (fun p : ℝ × Space => T p.1 p.2) {p | |p.1| < a ∧ p.2 ≠ 0})
    (hs : ∀ e x u v, |e| < a → x ≠ 0 → T e x u v = T e x v u)
    (h0 : ∀ e x v, |e| < a → x ≠ 0 → T e x x v = 0)
    (hh : ∀ e x (t : ℝ), |e| < a → x ≠ 0 → 0 < t → T e (t • x) = T e x)
    (hp : ∀ e x v, |e| < a → x ≠ 0 → (∀ c : ℝ, v ≠ c • x) → 0 < T e x v v) :
    ∃ M ≥ (0:ℝ), ∃ k > (0:ℝ), ∃ D > (0:ℝ), ∃ l0 > (0:ℝ), ∀ l ≥ l0,
      ∃ w G, Built M k l (T (1/l^2)) w G ∧
        ∀ x v : Space, ‖x‖ ≤ 2 → ‖christoffel (baseG M (T (1/l^2))) x v v‖ ≤ D * ‖v‖^2 := by
  let F : ℝ → Space → Space →L[ℝ] Space →L[ℝ] ℝ := fun s => T (a / 2 * Real.sin s)
  have ab : ∀ s, |a / 2 * Real.sin s| < a := fun s => by
    rw [abs_mul, abs_of_pos (by linarith : 0 < a / 2)]
    have := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one s) (by linarith : 0 ≤ a / 2)
    linarith
  have f0 : ∀ s x v, F s x x v = 0 := fun s x v => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact h0 _ x v (ab s) hx
  have fh : ∀ s x (t : ℝ), 0 < t → F s (t • x) = F s x := fun s x t ht => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact hh _ x t (ab s) hx ht
  have hF : ContDiffOn ℝ ∞ (fun p : ℝ × Space => F p.1 p.2) {p | p.2 ≠ 0} :=
    hT.comp (g := fun p : ℝ × Space => T p.1 p.2)
      (f := fun p : ℝ × Space => (a / 2 * Real.sin p.1, p.2))
      ((contDiff_const.mul (Real.contDiff_sin.comp contDiff_fst)).prodMk contDiff_snd).contDiffOn
      fun p hp => ⟨ab p.1, hp⟩
  have cp : ∀ s x v, x ≠ 0 → v ≠ 0 → 0 < coneForm (F s) x v v := fun s x v hx hv => by
    have hx' := norm_pos_iff.2 hx
    rw [coneForm_apply]
    by_cases h : ∃ c : ℝ, v = c • x
    · obtain ⟨c, rfl⟩ := h
      have hc : c ≠ 0 := by rintro rfl; simp at hv
      have : ⟪x, c • x⟫ = c * ‖x‖ ^ 2 := by rw [inner_smul_right, real_inner_self_eq_norm_sq]
      rw [this, map_smul, map_smul, smul_apply, f0, smul_zero, smul_zero, add_zero]
      have : 0 < c * c := mul_self_pos.2 hc
      refine (show 0 < c * c * ‖x‖ ^ 2 by positivity).trans_eq ?_
      field_simp
    · have := hp _ x v (ab s) hx fun c hc => h ⟨c, hc⟩
      have := mul_self_nonneg ⟪x, v⟫
      positivity
  obtain ⟨M, M0, k, k0, D, D0, m, m14, hfam⟩ := ambient_family hF (fun s x u v hx => hs _ x u v (ab s) hx) f0 fh cp
  refine ⟨M, M0, k, k0, D, D0, m + 2 / a, by positivity, fun l hl => ?_⟩
  have i1 : 0 < 2 / a := by positivity
  have l14 : 14 ≤ l := by linarith
  have l0 : 0 < l := by linarith
  obtain ⟨s, hs2, hsl⟩ : ∃ s ∈ Icc (-2 : ℝ) 2, a / 2 * Real.sin s = 1 / l ^ 2 := by
    have j1 : 2 / a ≤ l ^ 2 := by nlinarith
    have j2 : 2 / a / l ^ 2 ≤ 1 := (div_le_one (by positivity)).2 j1
    have j3 : 0 ≤ 2 / a / l ^ 2 := by positivity
    refine ⟨Real.arcsin (2 / a / l ^ 2), ?_, ?_⟩
    · have := Real.arcsin_mem_Icc (2 / a / l ^ 2)
      constructor <;> linarith [this.1, this.2, Real.pi_lt_d2]
    · rw [Real.sin_arcsin (by linarith) j2]; field_simp
  rw [← hsl]
  exact hfam l (by linarith) s hs2
end RiemCalc
end OMA
section

namespace OMA
namespace RiemCalc
open OMA.S_mo_495278
lemma partD_crit {p q r t H d : ℝ} (h : p * r = d) :
    q * r ^ 2 - p ^ 2 * r ^ 2 + p ^ 2 * t - H + 2 * (p * r) * d =
      q * r ^ 2 + p ^ 2 * t - H + d ^ 2 := by
  subst h; ring
lemma partD_nonneg {p q r t H C d : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t) (hH : H ≤ C * t)
    (hC : C < p ^ 2) : 0 ≤ q * r ^ 2 + p ^ 2 * t - H + d ^ 2 := by
  nlinarith [mul_nonneg hq (sq_nonneg r), mul_nonneg (sub_nonneg.2 hC.le) ht, sq_nonneg d]
lemma partD_pos {p q r t H C L d : ℝ} (hL : 0 < L) (hp : L ≤ p) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (hH : H ≤ C * t) (hC : C < p ^ 2) (hd : p * r = d) (hn : ¬ (r = 0 ∧ t = 0)) :
    0 < q * r ^ 2 + p ^ 2 * t - H + d ^ 2 := by
  have h1 := mul_nonneg hq (sq_nonneg r)
  have h2 := mul_nonneg (sub_nonneg.2 hC.le) ht
  by_cases hr : r = 0
  · have h3 := mul_pos (sub_pos.2 hC) (lt_of_le_of_ne ht fun h => hn ⟨hr, h.symm⟩)
    nlinarith [sq_nonneg d]
  · have h3 : 0 < d ^ 2 := by
      rw [← hd]
      have := mul_ne_zero (hL.trans_le hp).ne' hr
      positivity
    nlinarith
lemma hess_conf_vv {g : Space → Space →L[ℝ] Space →L[ℝ] ℝ} {ψ : Space → ℝ} [IsSmoothMetric g]
    (hψ : ContDiff ℝ ∞ ψ) (D : Space →L[ℝ] ℝ) (x v : Space) :
    D (christoffel (confMetric g ψ) x v v) = D (christoffel g x v v) +
      2 * fderiv ℝ ψ x v * D v - g x v v * D (gInv g x (fderiv ℝ ψ x)) := by
  rw [christoffel_conf hψ]
  simp only [map_add, map_sub, map_smul, smul_eq_mul]
  ring
lemma hasDerivAt_geod {G : Space → Space →L[ℝ] Space →L[ℝ] ℝ} {f : Space → ℝ} {c v : ℝ → Space}
    {t : ℝ} (hf : ContDiffAt ℝ 2 f (c t)) (hc : HasDerivAt c (v t) t)
    (hv : HasDerivAt v (-christoffel G (c t) (v t) (v t)) t) :
    HasDerivAt (fun s => fderiv ℝ f (c s) (v s)) (fderiv ℝ (fderiv ℝ f) (c t) (v t) (v t) -
      fderiv ℝ f (c t) (christoffel G (c t) (v t) (v t))) t := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) (c t) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h2 := (h1.hasFDerivAt.comp_hasDerivAt t hc).clm_apply hv
  rwa [map_neg, ← sub_eq_add_neg] at h2
lemma partD_point {g : Space → Space →L[ℝ] Space →L[ℝ] ℝ} {ψ : Space → ℝ} [IsSmoothMetric g]
    (hψ : ContDiff ℝ ∞ ψ) {D : Space →L[ℝ] ℝ} {x v : Space} {A B p q r t C L : ℝ}
    (hA : A - fderiv ℝ ψ x (christoffel g x v v) = q * r ^ 2)
    (hB : B - D (christoffel g x v v) ≤ C * t) (hr : fderiv ℝ ψ x v = p * r)
    (hn : fderiv ℝ ψ x (gInv g x (fderiv ℝ ψ x)) = p ^ 2) (ho : D (gInv g x (fderiv ℝ ψ x)) = 0)
    (hg : g x v v = r ^ 2 + t) (hL : 0 < L) (hp : L ≤ p) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (hC : C < p ^ 2) (hd : fderiv ℝ ψ x v = D v) (h0 : ¬ (r = 0 ∧ t = 0)) :
    0 < A - B - (fderiv ℝ ψ x - D) (christoffel (confMetric g ψ) x v v) := by
  have h := partD_pos hL hp hq ht hB hC (hr.symm.trans hd) h0
  rw [sub_apply, hess_conf_vv hψ, hess_conf_vv hψ, hn, ho, hg, ← hd, hr]
  rw [← hd, hr] at h
  nlinarith
lemma conf_conf_neg (G : Space → Space →L[ℝ] Space →L[ℝ] ℝ) (ψ : Space → ℝ) :
    confMetric (confMetric G fun x => -ψ x) ψ = G := by
  funext x
  simp only [confMetric, smul_smul, ← Real.exp_add]
  rw [show 2 * ψ x + 2 * -ψ x = 0 by ring, Real.exp_zero, one_smul]
lemma gInv_radial {g : Space → Space →L[ℝ] Space →L[ℝ] ℝ} [IsSmoothMetric g] {x : Space}
    {S : Space →L[ℝ] Space →L[ℝ] ℝ} {α : Space →L[ℝ] ℝ} {p : ℝ} (hx : x ≠ 0)
    (hg : ∀ u v, g x u v = 1 / ‖x‖ ^ 2 * (⟪x, u⟫ * ⟪x, v⟫ / ‖x‖ ^ 2 + S u v))
    (hS : ∀ v, S x v = 0) (hα : ∀ v, α v = p * (⟪x, v⟫ / ‖x‖ ^ 2)) :
    gInv g x α = p • x := by
  refine g_injective (g := g) x (ContinuousLinearMap.ext fun w => ?_)
  have := norm_ne_zero_iff.2 hx
  rw [g_gInv, map_smul, smul_apply, hg, hS, hα, real_inner_self_eq_norm_sq, smul_eq_mul]
  field_simp
  try ring
lemma hess_radial_zero {g : Space → Space →L[ℝ] Space →L[ℝ] ℝ} [hg : IsSmoothMetric g]
    {τ : Space → ℝ} {x v : Space} (hτ : ContDiffAt ℝ 2 τ x)
    (h1 : ∀ᶠ y in 𝓝 x, ∀ w, g y y w = fderiv ℝ τ y w)
    (h2 : HasDerivAt (fun s : ℝ => g (x + s • x) v v) (-2 * g x v v) 0) :
    fderiv ℝ (fderiv ℝ τ) x v v = fderiv ℝ τ x (christoffel g x v v) := by
  have l : ∀ u : Space, HasDerivAt (fun s : ℝ => x + s • u) u 0 := fun u => by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  have a1 := (hasDerivAt_g_along (g := g) (l x) (hasDerivAt_const 0 v)
    (hasDerivAt_const 0 v)).unique h2
  have a2 := hasDerivAt_g_along (g := g) (l v) (l v) (hasDerivAt_const 0 v)
  have e : (fun s : ℝ => g (x + s • v) (x + s • v) v) =ᶠ[𝓝 0]
      fun s => fderiv ℝ τ (x + s • v) v := by
    have := (l v).continuousAt.tendsto
    simp only [zero_smul, add_zero] at this
    exact (this.eventually h1).mono fun s hs => hs v
  have d : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) x) (x + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact ((hτ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have b : HasDerivAt (fun s : ℝ => fderiv ℝ τ (x + s • v) v) (fderiv ℝ (fderiv ℝ τ) x v v) 0 := by
    have b1 := d.comp_hasDerivAt (0 : ℝ) (l v)
    exact ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt (0 : ℝ) b1)
  have a3 := (a2.congr_of_eventuallyEq e.symm).unique b
  have a4 := h1.self_of_nhds (christoffel g x v v)
  simp only [zero_smul, add_zero, zero_add, map_add, add_apply] at a1 a3
  rw [hg.symm x v (christoffel g x x v)] at a1
  rw [christoffel_symm x v x] at a3
  linarith
end RiemCalc
end OMA
end
end
section

open OMA.S_mo_495278
open Set MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace OMA.CB
def bump0 : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
def b : ℝ → ℝ := bump0.normed volume
theorem b_contDiff : ContDiff ℝ ∞ b := bump0.contDiff_normed
theorem b_continuous : Continuous b := bump0.continuous_normed
theorem b_nonneg (t : ℝ) : 0 ≤ b t := bump0.nonneg_normed t
theorem b_even (t : ℝ) : b (-t) = b t := bump0.normed_neg t
theorem b_support : Function.support b = Metric.ball (0 : ℝ) 1 := by
  simpa [b, bump0] using (bump0.support_normed_eq (μ := volume))
theorem b_pos_of_abs_lt_one {t : ℝ} (ht : |t| < 1) : 0 < b t := by
  have hmem : t ∈ Function.support b := by
    rw [b_support, Metric.mem_ball, Real.dist_eq, sub_zero]
    exact ht
  exact lt_of_le_of_ne (b_nonneg t) (Ne.symm (Function.mem_support.1 hmem))
theorem b_eq_zero_of_one_le_abs {t : ℝ} (ht : 1 ≤ |t|) : b t = 0 := by
  have hnot : t ∉ Function.support b := by
    rw [b_support, Metric.mem_ball, Real.dist_eq, sub_zero, not_lt]
    exact ht
  exact Function.notMem_support.1 hnot
theorem b_integral : ∫ t, b t = 1 := bump0.integral_normed
theorem b_setIntegral_Icc : ∫ t in Icc (-1 : ℝ) 1, b t = 1 := by
  calc ∫ t in Icc (-1 : ℝ) 1, b t = ∫ t, b t :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
          apply b_eq_zero_of_one_le_abs
          simp only [mem_Icc, not_and_or, not_le] at ht
          rcases ht with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
    _ = 1 := b_integral
theorem b_intervalIntegral : ∫ t in (-1 : ℝ)..1, b t = 1 := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc, b_setIntegral_Icc]
theorem b_integral_zero_one : ∫ t in (0 : ℝ)..1, b t = 1 / 2 := by
  have hsplit : (∫ t in (-1 : ℝ)..0, b t) + ∫ t in (0 : ℝ)..1, b t = 1 := by
    rw [intervalIntegral.integral_add_adjacent_intervals
      (b_continuous.intervalIntegrable _ _) (b_continuous.intervalIntegrable _ _)]
    exact b_intervalIntegral
  have heq : ∫ t in (-1 : ℝ)..0, b t = ∫ t in (0 : ℝ)..1, b t := by
    have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) (f := b)
    simp only [b_even, neg_zero] at h1
    exact h1.symm
  linarith
theorem b_integral_zero_of_one_le {s : ℝ} (hs : 1 ≤ s) : ∫ t in (0 : ℝ)..s, b t = 1 / 2 := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (a := (0 : ℝ)) (b := 1) (c := s)
    (b_continuous.intervalIntegrable _ _) (b_continuous.intervalIntegrable _ _)
  rw [← hsplit, b_integral_zero_one]
  have hzero : ∫ t in (1 : ℝ)..s, b t = ∫ _ in (1 : ℝ)..s, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hs] at ht
    exact b_eq_zero_of_one_le_abs (by rw [abs_of_nonneg (by linarith [ht.1])]; exact ht.1)
  rw [hzero]
  simp
def Φ' (s : ℝ) : ℝ := 2 * ∫ t in (0 : ℝ)..s, b t
def Φ₀ : ℝ := 1 - ∫ t in (0 : ℝ)..1, Φ' t
def Φ (s : ℝ) : ℝ := Φ₀ + ∫ t in (0 : ℝ)..s, Φ' t
theorem hasDerivAt_Φ' (s : ℝ) : HasDerivAt Φ' (2 * b s) s := by
  have h := intervalIntegral.integral_hasDerivAt_right
    (b_continuous.intervalIntegrable 0 s)
    b_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    b_continuous.continuousAt
  exact h.const_mul 2
theorem deriv_Φ' (s : ℝ) : deriv Φ' s = 2 * b s := (hasDerivAt_Φ' s).deriv
theorem Φ'_contDiff : ContDiff ℝ ∞ Φ' := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun s => (hasDerivAt_Φ' s).differentiableAt, ?_⟩
  have h : deriv Φ' = fun s => 2 * b s := funext deriv_Φ'
  rw [h]
  exact contDiff_const.mul b_contDiff
theorem Φ'_continuous : Continuous Φ' := Φ'_contDiff.continuous
theorem Φ'_zero : Φ' 0 = 0 := by simp [Φ']
theorem Φ'_odd (s : ℝ) : Φ' (-s) = -Φ' s := by
  unfold Φ'
  rw [intervalIntegral.integral_symm (-s) 0]
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := s) (f := b)
  simp only [b_even, neg_zero] at h
  rw [← h]
  ring
theorem Φ'_eq_one_of_one_le {s : ℝ} (hs : 1 ≤ s) : Φ' s = 1 := by
  unfold Φ'
  rw [b_integral_zero_of_one_le hs]
  norm_num
theorem Φ'_eq_neg_one_of_le_neg_one {s : ℝ} (hs : s ≤ -1) : Φ' s = -1 := by
  have h1 : 1 ≤ -s := by linarith
  have h2 := Φ'_odd (-s)
  rw [neg_neg, Φ'_eq_one_of_one_le h1] at h2
  exact h2
theorem Φ'_monotone : Monotone Φ' :=
  monotone_of_deriv_nonneg (fun s => (hasDerivAt_Φ' s).differentiableAt)
    (fun s => by rw [deriv_Φ']; exact mul_nonneg (by norm_num) (b_nonneg s))
theorem Φ'_strictMonoOn : StrictMonoOn Φ' (Icc (-1 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (-1) 1) Φ'_continuous.continuousOn fun x hx => ?_
  rw [interior_Icc] at hx
  rw [deriv_Φ']
  have habs : |x| < 1 := abs_lt.2 hx
  exact mul_pos (by norm_num) (b_pos_of_abs_lt_one habs)
theorem abs_Φ'_le_one (s : ℝ) : |Φ' s| ≤ 1 := by
  rw [abs_le]
  constructor
  · by_cases h : s ≤ -1
    · rw [Φ'_eq_neg_one_of_le_neg_one h]
    · push Not at h
      have h1 := Φ'_monotone (le_of_lt h)
      rwa [Φ'_eq_neg_one_of_le_neg_one le_rfl] at h1
  · by_cases h : 1 ≤ s
    · rw [Φ'_eq_one_of_one_le h]
    · push Not at h
      have h1 := Φ'_monotone (le_of_lt h)
      rwa [Φ'_eq_one_of_one_le le_rfl] at h1
theorem Φ'_pos_of_pos {s : ℝ} (hs : 0 < s) : 0 < Φ' s := by
  by_cases h1 : s ≤ 1
  · rw [← Φ'_zero]
    exact Φ'_strictMonoOn ⟨by norm_num, by norm_num⟩ ⟨by linarith, h1⟩ hs
  · push Not at h1
    rw [Φ'_eq_one_of_one_le (le_of_lt h1)]
    norm_num
theorem hasDerivAt_Φ (s : ℝ) : HasDerivAt Φ (Φ' s) s := by
  have h := intervalIntegral.integral_hasDerivAt_right
    (Φ'_continuous.intervalIntegrable 0 s)
    Φ'_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    Φ'_continuous.continuousAt
  exact h.const_add Φ₀
theorem deriv_Φ (s : ℝ) : deriv Φ s = Φ' s := (hasDerivAt_Φ s).deriv
theorem deriv_Φ_eq_integral (s : ℝ) : deriv Φ s = 2 * ∫ t in (0 : ℝ)..s, b t :=
  deriv_Φ s
theorem abs_deriv_Φ_le_one (s : ℝ) : |deriv Φ s| ≤ 1 := by
  rw [deriv_Φ]
  exact abs_Φ'_le_one s
theorem deriv_deriv_Φ (s : ℝ) : deriv (deriv Φ) s = 2 * b s := by
  have h : deriv Φ = Φ' := funext deriv_Φ
  rw [h, deriv_Φ']
theorem deriv_deriv_Φ_nonneg (s : ℝ) : 0 ≤ deriv (deriv Φ) s := by
  rw [deriv_deriv_Φ]
  exact mul_nonneg (by norm_num) (b_nonneg s)
theorem Φ_contDiff : ContDiff ℝ ∞ Φ := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun s => (hasDerivAt_Φ s).differentiableAt, ?_⟩
  have h : deriv Φ = Φ' := funext deriv_Φ
  rw [h]
  exact Φ'_contDiff
theorem Φ_continuous : Continuous Φ := Φ_contDiff.continuous
theorem Φ_even (s : ℝ) : Φ (-s) = Φ s := by
  unfold Φ
  congr 1
  rw [intervalIntegral.integral_symm (-s) 0]
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := s) (f := Φ')
  simp only [Φ'_odd, intervalIntegral.integral_neg, neg_zero] at h
  linarith
theorem Φ_eq_self_of_one_le {s : ℝ} (hs : 1 ≤ s) : Φ s = s := by
  unfold Φ Φ₀
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (a := (0 : ℝ)) (b := 1) (c := s)
    (Φ'_continuous.intervalIntegrable _ _) (Φ'_continuous.intervalIntegrable _ _)
  rw [← hsplit]
  have hone : ∫ t in (1 : ℝ)..s, Φ' t = ∫ _ in (1 : ℝ)..s, (1 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hs] at ht
    exact Φ'_eq_one_of_one_le ht.1
  rw [hone]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  ring
theorem Φ_eq_abs_of_one_le_abs {s : ℝ} (hs : 1 ≤ |s|) : Φ s = |s| := by
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h] at hs ⊢
    exact Φ_eq_self_of_one_le hs
  · rw [abs_of_nonpos h] at hs ⊢
    rw [← Φ_even]
    exact Φ_eq_self_of_one_le hs
theorem Φ_convexOn : ConvexOn ℝ univ Φ :=
  convexOn_univ_of_deriv2_nonneg
    (fun s => (hasDerivAt_Φ s).differentiableAt)
    (by
      have h : deriv Φ = Φ' := funext deriv_Φ
      rw [h]
      exact fun s => (hasDerivAt_Φ' s).differentiableAt)
    deriv_deriv_Φ_nonneg
theorem abs_le_Φ (s : ℝ) : |s| ≤ Φ s := by
  suffices hnonneg : ∀ x : ℝ, 0 ≤ x → x ≤ Φ x by
    rcases le_total 0 s with h | h
    · rw [abs_of_nonneg h]; exact hnonneg s h
    · rw [abs_of_nonpos h, ← Φ_even]; exact hnonneg (-s) (by linarith)
  intro x hx
  by_cases h1 : 1 ≤ x
  · rw [Φ_eq_self_of_one_le h1]
  · push Not at h1
    have hd : ∀ t, HasDerivAt (fun r => Φ r - r) (Φ' t - 1) t :=
      fun t => (hasDerivAt_Φ t).sub (hasDerivAt_id t)
    have hanti : Antitone (fun r => Φ r - r) :=
      antitone_of_deriv_nonpos (fun t => (hd t).differentiableAt) fun t => by
        rw [(hd t).deriv]
        linarith [(abs_le.1 (abs_Φ'_le_one t)).2]
    have hle := hanti (le_of_lt h1)
    have hval : Φ 1 - 1 = 0 := by rw [Φ_eq_self_of_one_le le_rfl]; ring
    linarith
theorem hasDerivAt_Φ_sub_mul_deriv (s : ℝ) :
    HasDerivAt (fun t => Φ t - t * Φ' t) (-(2 * s * b s)) s := by
  have h1 := hasDerivAt_Φ s
  have h2 := (hasDerivAt_id s).fun_mul (hasDerivAt_Φ' s)
  have h3 : HasDerivAt (fun t => Φ t - t * Φ' t) (Φ' s - (1 * Φ' s + s * (2 * b s))) s :=
    h1.fun_sub h2
  convert h3 using 1
  ring
theorem Φ_sub_mul_deriv_even (s : ℝ) :
    Φ (-s) - (-s) * deriv Φ (-s) = Φ s - s * deriv Φ s := by
  simp only [deriv_Φ, Φ_even, Φ'_odd]
  ring
theorem Φ_sub_mul_deriv_eq_zero_of_one_le_abs {s : ℝ} (hs : 1 ≤ |s|) :
    Φ s - s * deriv Φ s = 0 := by
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h] at hs
    rw [deriv_Φ, Φ_eq_self_of_one_le hs, Φ'_eq_one_of_one_le hs]
    ring
  · rw [abs_of_nonpos h] at hs
    rw [← Φ_sub_mul_deriv_even, deriv_Φ, Φ_eq_self_of_one_le hs, Φ'_eq_one_of_one_le hs]
    ring
theorem Φ_sub_mul_deriv_nonneg (s : ℝ) : 0 ≤ Φ s - s * deriv Φ s := by
  suffices hnonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ Φ x - x * Φ' x by
    rcases le_total 0 s with h | h
    · rw [deriv_Φ]; exact hnonneg s h
    · rw [← Φ_sub_mul_deriv_even, deriv_Φ]; exact hnonneg (-s) (by linarith)
  intro x hx
  by_cases h1 : 1 ≤ x
  · have := Φ_sub_mul_deriv_eq_zero_of_one_le_abs (s := x) (by rwa [abs_of_nonneg hx])
    rw [deriv_Φ] at this
    linarith
  · push Not at h1
    have hanti : AntitoneOn (fun t => Φ t - t * Φ' t) (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun t _ => (hasDerivAt_Φ_sub_mul_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => (hasDerivAt_Φ_sub_mul_deriv t).differentiableAt.differentiableWithinAt)
        fun t ht => ?_
      rw [interior_Ici] at ht
      rw [(hasDerivAt_Φ_sub_mul_deriv t).deriv]
      have hpos : 0 ≤ 2 * t * b t := mul_nonneg (mul_nonneg (by norm_num) (le_of_lt ht)) (b_nonneg t)
      linarith
    have hle := hanti hx (by norm_num : (0 : ℝ) ≤ 1) (le_of_lt h1)
    have h1eq : Φ 1 - 1 * Φ' 1 = 0 := by
      rw [Φ_eq_self_of_one_le le_rfl, Φ'_eq_one_of_one_le le_rfl]; ring
    linarith
theorem Φ_sub_mul_deriv_pos_of_abs_lt_one {s : ℝ} (hs : |s| < 1) :
    0 < Φ s - s * deriv Φ s := by
  suffices hpos : ∀ x : ℝ, 0 ≤ x → x < 1 → 0 < Φ x - x * Φ' x by
    rcases le_total 0 s with h | h
    · rw [deriv_Φ]; exact hpos s h (by rwa [abs_of_nonneg h] at hs)
    · rw [← Φ_sub_mul_deriv_even, deriv_Φ]; exact hpos (-s) (by linarith) (by rwa [abs_of_nonpos h] at hs)
  intro x hx hx1
  have hanti : StrictAntiOn (fun t => Φ t - t * Φ' t) (Icc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 1)
      (fun t _ => (hasDerivAt_Φ_sub_mul_deriv t).continuousAt.continuousWithinAt)
      fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hasDerivAt_Φ_sub_mul_deriv t).deriv]
    have habs : |t| < 1 := by rw [abs_of_pos ht.1]; exact ht.2
    have hpos' : 0 < 2 * t * b t := mul_pos (mul_pos (by norm_num) ht.1) (b_pos_of_abs_lt_one habs)
    linarith
  have hlt := hanti ⟨hx, le_of_lt hx1⟩ ⟨by norm_num, le_rfl⟩ hx1
  have h1eq : Φ 1 - 1 * Φ' 1 = 0 := by
    rw [Φ_eq_self_of_one_le le_rfl, Φ'_eq_one_of_one_le le_rfl]; ring
  linarith
theorem Φ_zero_pos : 0 < Φ 0 := by
  have h := Φ_sub_mul_deriv_pos_of_abs_lt_one (s := 0) (by norm_num)
  simpa using h
theorem Φ_zero_lt_one : Φ 0 < 1 := by
  have hmono : StrictMonoOn Φ (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) Φ_continuous.continuousOn fun t ht => ?_
    rw [interior_Icc] at ht
    rw [deriv_Φ]
    exact Φ'_pos_of_pos ht.1
  have hlt := hmono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (0 : ℝ) < 1)
  rwa [Φ_eq_self_of_one_le le_rfl] at hlt
theorem Φ_le_abs_add_Φ_zero (s : ℝ) : Φ s ≤ |s| + Φ 0 := by
  suffices hnonneg : ∀ x : ℝ, 0 ≤ x → Φ x ≤ x + Φ 0 by
    rcases le_total 0 s with h | h
    · rw [abs_of_nonneg h]; exact hnonneg s h
    · rw [abs_of_nonpos h, ← Φ_even]; exact hnonneg (-s) (by linarith)
  intro x hx
  have hd : ∀ t, HasDerivAt (fun r => Φ r - r) (Φ' t - 1) t :=
    fun t => (hasDerivAt_Φ t).sub (hasDerivAt_id t)
  have hanti : Antitone (fun r => Φ r - r) :=
    antitone_of_deriv_nonpos (fun t => (hd t).differentiableAt) fun t => by
      rw [(hd t).deriv]
      linarith [(abs_le.1 (abs_Φ'_le_one t)).2]
  have hle := hanti hx
  linarith
theorem Φ_eq_integral_max (s : ℝ) : Φ s = ∫ t in (-1 : ℝ)..1, max |s| |t| * b t := by
  have hcont : Continuous (fun t : ℝ => max |s| |t| * b t) :=
    (continuous_const.max continuous_abs).mul b_continuous
  have heven : ∀ t : ℝ, max |s| |-t| * b (-t) = max |s| |t| * b t := by
    intro t; rw [abs_neg, b_even]
  have hsymm : ∫ t in (-1 : ℝ)..1, max |s| |t| * b t =
      2 * ∫ t in (0 : ℝ)..1, max |s| t * b t := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (a := (-1 : ℝ)) (b := 0) (c := 1)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
    rw [← hsplit]
    have hneg : ∫ t in (-1 : ℝ)..0, max |s| |t| * b t =
        ∫ t in (0 : ℝ)..1, max |s| |t| * b t := by
      have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
        (f := fun t => max |s| |t| * b t)
      simp only [heven, neg_zero] at h1
      exact h1.symm
    have hpos : ∫ t in (0 : ℝ)..1, max |s| |t| * b t =
        ∫ t in (0 : ℝ)..1, max |s| t * b t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      dsimp only
      rw [abs_of_nonneg ht.1]
    rw [hneg, hpos]
    ring
  rw [hsymm]
  have hΦabs : Φ s = Φ |s| := by
    rcases le_total 0 s with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Φ_even]
  rw [hΦabs]
  set r := |s| with hr_def
  have hr0 : 0 ≤ r := abs_nonneg s
  by_cases hr1 : 1 ≤ r
  · rw [Φ_eq_self_of_one_le hr1]
    have hcongr : ∫ t in (0 : ℝ)..1, max r t * b t = ∫ t in (0 : ℝ)..1, r * b t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      dsimp only
      rw [max_eq_left (ht.2.trans hr1)]
    rw [hcongr, intervalIntegral.integral_const_mul, b_integral_zero_one]
    ring
  · push Not at hr1
    have hcont2 : Continuous (fun t : ℝ => max r t * b t) :=
      (continuous_const.max continuous_id).mul b_continuous
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (a := (0 : ℝ)) (b := r) (c := 1)
      (hcont2.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)
    rw [← hsplit]
    have hleft : ∫ t in (0 : ℝ)..r, max r t * b t = r * (∫ t in (0 : ℝ)..r, b t) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hr0] at ht
      dsimp only
      rw [max_eq_left ht.2]
    have hright : 2 * ∫ t in r..1, max r t * b t = Φ r - r * Φ' r := by
      have hcongr : ∫ t in r..1, max r t * b t = ∫ t in r..1, t * b t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (le_of_lt hr1)] at ht
        dsimp only
        rw [max_eq_right ht.1]
      rw [hcongr, ← intervalIntegral.integral_const_mul]
      have hderiv : ∀ t ∈ uIcc r 1,
          HasDerivAt (fun x => x * Φ' x - Φ x) (2 * (t * b t)) t := by
        intro t _
        have h : HasDerivAt (fun x => -(Φ x - x * Φ' x)) (-(-(2 * t * b t))) t :=
          (hasDerivAt_Φ_sub_mul_deriv t).fun_neg
        have heq : (fun x => x * Φ' x - Φ x) = (fun x => -(Φ x - x * Φ' x)) := by
          ext x; ring
        rw [heq]
        convert h using 1
        ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (((continuous_id.mul b_continuous).const_mul 2).intervalIntegrable _ _)
      rw [hftc, Φ_eq_self_of_one_le le_rfl, Φ'_eq_one_of_one_le le_rfl]
      ring
    have hleft2 : 2 * ∫ t in (0 : ℝ)..r, max r t * b t = r * Φ' r := by
      rw [hleft]; unfold Φ'; ring
    linarith
def c : ℝ := 1 / 2
def u (x y : ℝ) : ℝ := if x = 0 then c * |y| else c * x ^ 4 * Φ (y / x ^ 4)
theorem u_eq_integral (x y : ℝ) :
    u x y = c * ∫ t in (-1 : ℝ)..1, max |y| (x ^ 4 * |t|) * b t := by
  by_cases hx : x = 0
  · subst hx
    simp only [u, ↓reduceIte, zero_pow (by norm_num : 4 ≠ 0), zero_mul]
    have hcongr : ∫ t in (-1 : ℝ)..1, max |y| 0 * b t = ∫ t in (-1 : ℝ)..1, |y| * b t := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [max_eq_left (abs_nonneg y)]
    rw [hcongr, intervalIntegral.integral_const_mul, b_intervalIntegral, mul_one]
  · simp only [u, hx, ↓reduceIte]
    have hx4 : 0 < x ^ 4 := by
      have : 0 < x ^ 2 := sq_pos_of_ne_zero hx
      have : x ^ 4 = (x ^ 2) ^ 2 := by ring
      rw [this]
      exact sq_pos_of_pos ‹0 < x ^ 2›
    rw [Φ_eq_integral_max (y / x ^ 4), mul_assoc, ← intervalIntegral.integral_const_mul]
    congr 1
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    have hmax : x ^ 4 * max |y / x ^ 4| |t| = max |y| (x ^ 4 * |t|) := by
      rw [mul_max_of_nonneg _ _ (le_of_lt hx4), abs_div, abs_of_pos hx4,
        mul_div_cancel₀ _ (ne_of_gt hx4)]
    rw [← mul_assoc, hmax]
theorem u_convexOn : ConvexOn ℝ univ (fun p : ℝ × ℝ => u p.1 p.2) := by
  refine ⟨convex_univ, fun p _ q _ α β hα hβ hαβ => ?_⟩
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  rw [u_eq_integral, u_eq_integral, u_eq_integral]
  have hcont : ∀ (a d : ℝ), Continuous (fun t : ℝ => max |d| (a ^ 4 * |t|) * b t) := fun a d =>
    (continuous_const.max (continuous_const.mul continuous_abs)).mul b_continuous
  have hcomb : α * (c * ∫ t in (-1 : ℝ)..1, max |p.2| (p.1 ^ 4 * |t|) * b t) +
      β * (c * ∫ t in (-1 : ℝ)..1, max |q.2| (q.1 ^ 4 * |t|) * b t) =
      c * ∫ t in (-1 : ℝ)..1,
        (α * max |p.2| (p.1 ^ 4 * |t|) + β * max |q.2| (q.1 ^ 4 * |t|)) * b t := by
    have h1 : ∀ t : ℝ,
        (α * max |p.2| (p.1 ^ 4 * |t|) + β * max |q.2| (q.1 ^ 4 * |t|)) * b t =
        α * (max |p.2| (p.1 ^ 4 * |t|) * b t) + β * (max |q.2| (q.1 ^ 4 * |t|) * b t) :=
      fun t => by ring
    simp_rw [h1]
    rw [intervalIntegral.integral_add
      ((hcont p.1 p.2).const_mul α |>.intervalIntegrable _ _)
      ((hcont q.1 q.2).const_mul β |>.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  rw [hcomb]
  apply mul_le_mul_of_nonneg_left _ (by unfold c; norm_num)
  have hcontRhs : Continuous (fun t : ℝ =>
      (α * max |p.2| (p.1 ^ 4 * |t|) + β * max |q.2| (q.1 ^ 4 * |t|)) * b t) :=
    (((continuous_const.mul (continuous_const.max (continuous_const.mul continuous_abs))).add
      (continuous_const.mul (continuous_const.max (continuous_const.mul continuous_abs)))).mul
      b_continuous)
  apply intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
    ((hcont _ _).intervalIntegrable _ _)
    (hcontRhs.intervalIntegrable _ _)
  intro t _
  apply mul_le_mul_of_nonneg_right _ (b_nonneg t)
  have habs : |α * p.2 + β * q.2| ≤ α * |p.2| + β * |q.2| := by
    calc |α * p.2 + β * q.2| ≤ |α * p.2| + |β * q.2| := abs_add_le _ _
      _ = α * |p.2| + β * |q.2| := by rw [abs_mul, abs_mul, abs_of_nonneg hα, abs_of_nonneg hβ]
  have hpow : (α * p.1 + β * q.1) ^ 4 ≤ α * p.1 ^ 4 + β * q.1 ^ 4 := by
    have hsq : (α * p.1 + β * q.1) ^ 2 ≤ α * p.1 ^ 2 + β * q.1 ^ 2 := by
      have : β = 1 - α := by linarith
      subst this
      nlinarith [mul_nonneg (mul_nonneg hα hβ) (sq_nonneg (p.1 - q.1))]
    have hsq2 : (α * p.1 ^ 2 + β * q.1 ^ 2) ^ 2 ≤ α * p.1 ^ 4 + β * q.1 ^ 4 := by
      have : β = 1 - α := by linarith
      subst this
      nlinarith [mul_nonneg (mul_nonneg hα hβ) (sq_nonneg (p.1 ^ 2 - q.1 ^ 2))]
    calc (α * p.1 + β * q.1) ^ 4 = ((α * p.1 + β * q.1) ^ 2) ^ 2 := by ring
      _ ≤ (α * p.1 ^ 2 + β * q.1 ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hsq 2
      _ ≤ α * p.1 ^ 4 + β * q.1 ^ 4 := hsq2
  apply max_le
  · exact habs.trans (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hα)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hβ))
  · calc (α * p.1 + β * q.1) ^ 4 * |t|
        ≤ (α * p.1 ^ 4 + β * q.1 ^ 4) * |t| := mul_le_mul_of_nonneg_right hpow (abs_nonneg t)
      _ = α * (p.1 ^ 4 * |t|) + β * (q.1 ^ 4 * |t|) := by ring
      _ ≤ α * max |p.2| (p.1 ^ 4 * |t|) + β * max |q.2| (q.1 ^ 4 * |t|) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hα)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hβ)
theorem u_neg_left (x y : ℝ) : u (-x) y = u x y := by
  unfold u
  by_cases hx : x = 0
  · simp [hx]
  · have hnx : -x ≠ 0 := neg_ne_zero.2 hx
    simp only [hx, hnx, ↓reduceIte]
    have hpow : (-x) ^ 4 = x ^ 4 := by ring
    rw [hpow]
theorem u_neg_right (x y : ℝ) : u x (-y) = u x y := by
  unfold u
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, ↓reduceIte, neg_div, Φ_even]
theorem u_zero_zero : u 0 0 = 0 := by simp [u]
theorem c_abs_le_u (x y : ℝ) : c * |y| ≤ u x y := by
  unfold u
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, ↓reduceIte]
    have hx4 : 0 < x ^ 4 := by
      have : 0 < x ^ 2 := sq_pos_of_ne_zero hx
      have : x ^ 4 = (x ^ 2) ^ 2 := by ring
      rw [this]; exact sq_pos_of_pos ‹0 < x ^ 2›
    have h1 := abs_le_Φ (y / x ^ 4)
    rw [abs_div, abs_of_pos hx4] at h1
    have h2 : |y| ≤ x ^ 4 * Φ (y / x ^ 4) := by
      have := mul_le_mul_of_nonneg_left h1 (le_of_lt hx4)
      rwa [mul_div_cancel₀ _ (ne_of_gt hx4)] at this
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (by unfold c; norm_num)
theorem u_nonneg (x y : ℝ) : 0 ≤ u x y :=
  le_trans (mul_nonneg (by unfold c; norm_num) (abs_nonneg y)) (c_abs_le_u x y)
theorem u_eq_c_abs_of_le {x y : ℝ} (h : x ^ 4 ≤ |y|) : u x y = c * |y| := by
  unfold u
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, ↓reduceIte]
    have hx4 : 0 < x ^ 4 := by
      have : 0 < x ^ 2 := sq_pos_of_ne_zero hx
      have : x ^ 4 = (x ^ 2) ^ 2 := by ring
      rw [this]; exact sq_pos_of_pos ‹0 < x ^ 2›
    have h1 : 1 ≤ |y / x ^ 4| := by
      rw [abs_div, abs_of_pos hx4, one_le_div hx4]
      exact h
    rw [Φ_eq_abs_of_one_le_abs h1, abs_div, abs_of_pos hx4, mul_assoc,
      mul_div_cancel₀ _ (ne_of_gt hx4)]
theorem u_le (x y : ℝ) : u x y ≤ c * (|y| + x ^ 4) := by
  rw [u_eq_integral]
  apply mul_le_mul_of_nonneg_left _ (by unfold c; norm_num)
  have hconst : |y| + x ^ 4 = ∫ t in (-1 : ℝ)..1, (|y| + x ^ 4) * b t := by
    rw [intervalIntegral.integral_const_mul, b_intervalIntegral, mul_one]
  rw [hconst]
  have hcont1 : Continuous (fun t : ℝ => max |y| (x ^ 4 * |t|) * b t) :=
    (continuous_const.max (continuous_const.mul continuous_abs)).mul b_continuous
  apply intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
    (hcont1.intervalIntegrable _ _)
    ((b_continuous.const_mul _).intervalIntegrable _ _)
  intro t ht
  apply mul_le_mul_of_nonneg_right _ (b_nonneg t)
  have ht1 : |t| ≤ 1 := abs_le.2 ht
  have hx4 : 0 ≤ x ^ 4 := by
    have : x ^ 4 = (x ^ 2) ^ 2 := by ring
    rw [this]; exact sq_nonneg _
  apply max_le
  · linarith
  · have : x ^ 4 * |t| ≤ x ^ 4 * 1 := mul_le_mul_of_nonneg_left ht1 hx4
    linarith [abs_nonneg y]
theorem u_contDiffAt_of_ne_zero {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => u q.1 q.2) p := by
  by_cases hx : p.1 ≠ 0
  · have hopen : IsOpen {q : ℝ × ℝ | q.1 ≠ 0} := isOpen_ne.preimage continuous_fst
    have heq : (fun q : ℝ × ℝ => u q.1 q.2) =ᶠ[𝓝 p]
        (fun q : ℝ × ℝ => c * q.1 ^ 4 * Φ (q.2 / q.1 ^ 4)) := by
      filter_upwards [hopen.mem_nhds hx] with q hq
      simp only [u, hq, ↓reduceIte]
    refine ContDiffAt.congr_of_eventuallyEq ?_ heq
    have hx4 : p.1 ^ 4 ≠ 0 := pow_ne_zero 4 hx
    have hpow : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => q.1 ^ 4) p :=
      (contDiff_fst.pow 4).contDiffAt
    have hdiv : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => q.2 / q.1 ^ 4) p :=
      contDiff_snd.contDiffAt.div hpow hx4
    exact (contDiffAt_const.mul hpow).mul (Φ_contDiff.contDiffAt.comp p hdiv)
  · push Not at hx
    have hy : p.2 ≠ 0 := by
      intro hy0
      exact hp (Prod.ext hx hy0)
    rcases lt_or_gt_of_ne hy with hylt | hygt
    · have hopen : IsOpen {q : ℝ × ℝ | q.1 ^ 4 < -q.2} :=
        isOpen_lt (continuous_fst.pow 4) continuous_snd.neg
      have hmem : p ∈ {q : ℝ × ℝ | q.1 ^ 4 < -q.2} := by
        simp only [mem_ofPred_eq, hx, zero_pow (by norm_num : 4 ≠ 0)]
        linarith
      have heq : (fun q : ℝ × ℝ => u q.1 q.2) =ᶠ[𝓝 p] (fun q : ℝ × ℝ => c * (-q.2)) := by
        filter_upwards [hopen.mem_nhds hmem] with q hq
        have hq4 : 0 ≤ q.1 ^ 4 := by
          have : q.1 ^ 4 = (q.1 ^ 2) ^ 2 := by ring
          rw [this]; exact sq_nonneg _
        have hq2 : q.2 < 0 := by linarith [hq]
        have hle : q.1 ^ 4 ≤ |q.2| := by rw [abs_of_neg hq2]; exact le_of_lt hq
        rw [u_eq_c_abs_of_le hle, abs_of_neg hq2]
      exact (contDiffAt_const.mul contDiff_snd.neg.contDiffAt).congr_of_eventuallyEq heq
    · have hopen : IsOpen {q : ℝ × ℝ | q.1 ^ 4 < q.2} :=
        isOpen_lt (continuous_fst.pow 4) continuous_snd
      have hmem : p ∈ {q : ℝ × ℝ | q.1 ^ 4 < q.2} := by
        simp only [mem_ofPred_eq, hx, zero_pow (by norm_num : 4 ≠ 0)]
        exact hygt
      have heq : (fun q : ℝ × ℝ => u q.1 q.2) =ᶠ[𝓝 p] (fun q : ℝ × ℝ => c * q.2) := by
        filter_upwards [hopen.mem_nhds hmem] with q hq
        have hq4 : 0 ≤ q.1 ^ 4 := by
          have : q.1 ^ 4 = (q.1 ^ 2) ^ 2 := by ring
          rw [this]; exact sq_nonneg _
        have hq2 : 0 < q.2 := lt_of_le_of_lt hq4 hq
        have hle : q.1 ^ 4 ≤ |q.2| := by rw [abs_of_pos hq2]; exact le_of_lt hq
        rw [u_eq_c_abs_of_le hle, abs_of_pos hq2]
      exact (contDiffAt_const.mul contDiff_snd.contDiffAt).congr_of_eventuallyEq heq
theorem u_contDiffOn : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2) ({(0, 0)}ᶜ) :=
  fun _ hp => (u_contDiffAt_of_ne_zero hp).contDiffWithinAt
theorem u_continuous : Continuous (fun p : ℝ × ℝ => u p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p = (0, 0)
  · subst hp
    rw [ContinuousAt, u_zero_zero]
    have hupper : Tendsto (fun q : ℝ × ℝ => c * (|q.2| + q.1 ^ 4)) (𝓝 (0, 0)) (𝓝 0) := by
      have hc : Continuous (fun q : ℝ × ℝ => c * (|q.2| + q.1 ^ 4)) := continuous_const.mul (continuous_snd.abs.add (continuous_fst.pow 4))
      simpa using hc.tendsto (0, 0)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun q => u_nonneg q.1 q.2) (fun q => u_le q.1 q.2)
  · exact (u_contDiffAt_of_ne_zero hp).continuousAt
def u_x (x y : ℝ) : ℝ := deriv (fun t => u t y) x
def u_y (x y : ℝ) : ℝ := deriv (fun t => u x t) y
def u_xx (x y : ℝ) : ℝ := deriv (fun t => u_x t y) x
def u_xy (x y : ℝ) : ℝ := deriv (fun t => u_y t y) x
def u_yx (x y : ℝ) : ℝ := deriv (fun t => u_x x t) y
def u_yy (x y : ℝ) : ℝ := deriv (fun t => u_y x t) y
def hessDetU (x y : ℝ) : ℝ := u_xx x y * u_yy x y - (u_xy x y) ^ 2
theorem hasDerivAt_div_pow_four {x y : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => y / t ^ 4) (-(y * (4 * x ^ 3)) / (x ^ 4) ^ 2) x := by
  have hx4 : x ^ 4 ≠ 0 := pow_ne_zero 4 hx
  have hpow : HasDerivAt (fun t : ℝ => t ^ 4) (4 * x ^ 3) x := by
    simpa using hasDerivAt_pow 4 x
  have h1 : HasDerivAt (fun t : ℝ => y / t ^ 4) ((0 * x ^ 4 - y * (4 * x ^ 3)) / (x ^ 4) ^ 2) x :=
    (hasDerivAt_const x y).fun_div hpow hx4
  convert h1 using 1
  ring
theorem hasDerivAt_u_left {x y : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t => u t y)
      (4 * c * x ^ 3 * (Φ (y / x ^ 4) - (y / x ^ 4) * Φ' (y / x ^ 4))) x := by
  have heq : (fun t => u t y) =ᶠ[𝓝 x] (fun t => c * t ^ 4 * Φ (y / t ^ 4)) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with t ht
    simp only [u, ht, ↓reduceIte]
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hpow : HasDerivAt (fun t : ℝ => t ^ 4) (4 * x ^ 3) x := by
    simpa using hasDerivAt_pow 4 x
  have hdiv : HasDerivAt (fun t : ℝ => y / t ^ 4) (-(y * (4 * x ^ 3)) / (x ^ 4) ^ 2) x :=
    hasDerivAt_div_pow_four hx
  have hΦ := (hasDerivAt_Φ (y / x ^ 4)).comp x hdiv
  change HasDerivAt (fun t : ℝ => Φ (y / t ^ 4)) _ x at hΦ
  have hmul : HasDerivAt (fun t : ℝ => c * t ^ 4 * Φ (y / t ^ 4))
      (c * (4 * x ^ 3) * Φ (y / x ^ 4) +
        c * x ^ 4 * (Φ' (y / x ^ 4) * (-(y * (4 * x ^ 3)) / (x ^ 4) ^ 2))) x :=
    (hpow.const_mul c).fun_mul hΦ
  have hd : c * (4 * x ^ 3) * Φ (y / x ^ 4) +
      c * x ^ 4 * (Φ' (y / x ^ 4) * (-(y * (4 * x ^ 3)) / (x ^ 4) ^ 2)) =
      4 * c * x ^ 3 * (Φ (y / x ^ 4) - (y / x ^ 4) * Φ' (y / x ^ 4)) := by
    field_simp [hx]
    ring
  rwa [hd] at hmul
theorem hasDerivAt_u_right {x y : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t => u x t) (c * Φ' (y / x ^ 4)) y := by
  have hfun : (fun t => u x t) = (fun t => c * x ^ 4 * Φ (t / x ^ 4)) := by
    ext t; simp only [u, hx, ↓reduceIte]
  rw [hfun]
  have hdiv : HasDerivAt (fun t : ℝ => t / x ^ 4) (1 / x ^ 4) y :=
    (hasDerivAt_id y).div_const (x ^ 4)
  have hΦ := ((hasDerivAt_Φ (y / x ^ 4)).comp y hdiv).const_mul (c * x ^ 4)
  change HasDerivAt (fun t : ℝ => c * x ^ 4 * Φ (t / x ^ 4)) _ y at hΦ
  convert hΦ using 1
  field_simp [hx]
theorem u_x_eq {x y : ℝ} (hx : x ≠ 0) :
    u_x x y = 4 * c * x ^ 3 * (Φ (y / x ^ 4) - (y / x ^ 4) * Φ' (y / x ^ 4)) :=
  (hasDerivAt_u_left hx).deriv
theorem u_y_eq {x y : ℝ} (hx : x ≠ 0) :
    u_y x y = c * Φ' (y / x ^ 4) :=
  (hasDerivAt_u_right hx).deriv
theorem u_xx_eq {x y : ℝ} (hx : x ≠ 0) :
    u_xx x y =
      12 * c * x ^ 2 * (Φ (y / x ^ 4) - (y / x ^ 4) * Φ' (y / x ^ 4)) +
        16 * c * x ^ 2 * (y / x ^ 4) ^ 2 * (2 * b (y / x ^ 4)) := by
  unfold u_xx
  have heq : (fun t => u_x t y) =ᶠ[𝓝 x]
      (fun t => 4 * c * t ^ 3 * (Φ (y / t ^ 4) - (y / t ^ 4) * Φ' (y / t ^ 4))) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with t ht
    exact u_x_eq ht
  have hpow3 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
    simpa using hasDerivAt_pow 3 x
  have hdiv := hasDerivAt_div_pow_four (y := y) hx
  have hψ := (hasDerivAt_Φ_sub_mul_deriv (y / x ^ 4)).comp x hdiv
  change HasDerivAt (fun t : ℝ => Φ (y / t ^ 4) - (y / t ^ 4) * Φ' (y / t ^ 4)) _ x at hψ
  have hmul : HasDerivAt
      (fun t : ℝ => 4 * c * t ^ 3 * (Φ (y / t ^ 4) - (y / t ^ 4) * Φ' (y / t ^ 4))) _ x :=
    (hpow3.const_mul (4 * c)).fun_mul hψ
  have hd : HasDerivAt (fun t => u_x t y) _ x := hmul.congr_of_eventuallyEq heq
  rw [hd.deriv]
  field_simp [hx]
  ring
theorem u_xy_eq {x y : ℝ} (hx : x ≠ 0) :
    u_xy x y = -(4 * c * (y / x ^ 4) / x * (2 * b (y / x ^ 4))) := by
  unfold u_xy
  have heq : (fun t => u_y t y) =ᶠ[𝓝 x] (fun t => c * Φ' (y / t ^ 4)) := by
    filter_upwards [isOpen_ne.mem_nhds hx] with t ht
    exact u_y_eq ht
  have hdiv := hasDerivAt_div_pow_four (y := y) hx
  have hΦ' := ((hasDerivAt_Φ' (y / x ^ 4)).comp x hdiv).const_mul c
  change HasDerivAt (fun t : ℝ => c * Φ' (y / t ^ 4)) _ x at hΦ'
  have hd := hΦ'.congr_of_eventuallyEq heq
  rw [hd.deriv]
  field_simp [hx]
theorem u_yx_eq {x y : ℝ} (hx : x ≠ 0) :
    u_yx x y = -(4 * c * (y / x ^ 4) / x * (2 * b (y / x ^ 4))) := by
  unfold u_yx
  have hfun : (fun t => u_x x t) =
      (fun t => 4 * c * x ^ 3 * (Φ (t / x ^ 4) - (t / x ^ 4) * Φ' (t / x ^ 4))) := by
    ext t; exact u_x_eq hx
  rw [hfun]
  have hdiv : HasDerivAt (fun t : ℝ => t / x ^ 4) (1 / x ^ 4) y :=
    (hasDerivAt_id y).div_const (x ^ 4)
  have hψ := ((hasDerivAt_Φ_sub_mul_deriv (y / x ^ 4)).comp y hdiv).const_mul (4 * c * x ^ 3)
  change HasDerivAt (fun t : ℝ => 4 * c * x ^ 3 * (Φ (t / x ^ 4) - (t / x ^ 4) * Φ' (t / x ^ 4))) _ y at hψ
  rw [hψ.deriv]
  field_simp [hx]
theorem u_yy_eq {x y : ℝ} (hx : x ≠ 0) :
    u_yy x y = c / x ^ 4 * (2 * b (y / x ^ 4)) := by
  unfold u_yy
  have hfun : (fun t => u_y x t) = (fun t => c * Φ' (t / x ^ 4)) := by
    ext t; exact u_y_eq hx
  rw [hfun]
  have hdiv : HasDerivAt (fun t : ℝ => t / x ^ 4) (1 / x ^ 4) y :=
    (hasDerivAt_id y).div_const (x ^ 4)
  have hΦ' := ((hasDerivAt_Φ' (y / x ^ 4)).comp y hdiv).const_mul c
  change HasDerivAt (fun t : ℝ => c * Φ' (t / x ^ 4)) _ y at hΦ'
  rw [hΦ'.deriv]
  field_simp [hx]
theorem hessDetU_eq {x y : ℝ} (hx : x ≠ 0) :
    hessDetU x y =
      12 * c ^ 2 / x ^ 2 * (Φ (y / x ^ 4) - (y / x ^ 4) * Φ' (y / x ^ 4)) *
        (2 * b (y / x ^ 4)) := by
  unfold hessDetU
  rw [u_xx_eq hx, u_yy_eq hx, u_xy_eq hx]
  field_simp [hx]
  ring
theorem u_x_eq_zero_of_lt {x y : ℝ} (h : x ^ 4 < |y|) : u_x x y = 0 := by
  unfold u_x
  have hopen : IsOpen {t : ℝ | t ^ 4 < |y|} := isOpen_lt (continuous_pow 4) continuous_const
  have heq : (fun t => u t y) =ᶠ[𝓝 x] (fun _ => c * |y|) := by
    filter_upwards [hopen.mem_nhds h] with t ht
    exact u_eq_c_abs_of_le (le_of_lt ht)
  exact ((hasDerivAt_const x (c * |y|)).congr_of_eventuallyEq heq).deriv
theorem u_y_eq_of_lt_pos {x y : ℝ} (h : x ^ 4 < y) : u_y x y = c := by
  unfold u_y
  have hopen : IsOpen {t : ℝ | x ^ 4 < t} := isOpen_lt continuous_const continuous_id
  have hx4 : 0 ≤ x ^ 4 := by
    have : x ^ 4 = (x ^ 2) ^ 2 := by ring
    rw [this]; exact sq_nonneg _
  have heq : (fun t => u x t) =ᶠ[𝓝 y] (fun t => c * t) := by
    filter_upwards [hopen.mem_nhds h] with t ht
    have ht0 : 0 < t := lt_of_le_of_lt hx4 ht
    rw [u_eq_c_abs_of_le (by rw [abs_of_pos ht0]; exact le_of_lt ht), abs_of_pos ht0]
  have hd := ((hasDerivAt_id y).const_mul c).congr_of_eventuallyEq heq
  simpa using hd.deriv
theorem u_y_eq_of_lt_neg {x y : ℝ} (h : x ^ 4 < -y) : u_y x y = -c := by
  unfold u_y
  have hopen : IsOpen {t : ℝ | x ^ 4 < -t} := isOpen_lt continuous_const continuous_neg
  have hx4 : 0 ≤ x ^ 4 := by
    have : x ^ 4 = (x ^ 2) ^ 2 := by ring
    rw [this]; exact sq_nonneg _
  have heq : (fun t => u x t) =ᶠ[𝓝 y] (fun t => -(c * t)) := by
    filter_upwards [hopen.mem_nhds h] with t ht
    have ht0 : t < 0 := by linarith
    rw [u_eq_c_abs_of_le (by rw [abs_of_neg ht0]; exact le_of_lt ht), abs_of_neg ht0]
    ring
  have hd := ((hasDerivAt_id y).const_mul c).neg.congr_of_eventuallyEq heq
  simpa using hd.deriv
theorem hessDetU_zero_of_ne_zero {y : ℝ} (hy : y ≠ 0) : hessDetU 0 y = 0 := by
  have hyabs : (0 : ℝ) ^ 4 < |y| := by
    rw [zero_pow (by norm_num : 4 ≠ 0)]
    exact abs_pos.2 hy
  have hxx : u_xx 0 y = 0 := by
    unfold u_xx
    have hopen : IsOpen {t : ℝ | t ^ 4 < |y|} := isOpen_lt (continuous_pow 4) continuous_const
    have heq : (fun t => u_x t y) =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℝ)) := by
      filter_upwards [hopen.mem_nhds hyabs] with t ht
      exact u_x_eq_zero_of_lt ht
    exact ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq heq).deriv
  have hxy : u_xy 0 y = 0 := by
    unfold u_xy
    rcases lt_or_gt_of_ne hy with hylt | hygt
    · have hopen : IsOpen {t : ℝ | t ^ 4 < -y} := isOpen_lt (continuous_pow 4) continuous_const
      have hmem : (0 : ℝ) ^ 4 < -y := by rw [zero_pow (by norm_num : 4 ≠ 0)]; linarith
      have heq : (fun t => u_y t y) =ᶠ[𝓝 (0 : ℝ)] (fun _ => -c) := by
        filter_upwards [hopen.mem_nhds hmem] with t ht
        exact u_y_eq_of_lt_neg ht
      exact ((hasDerivAt_const (0 : ℝ) (-c)).congr_of_eventuallyEq heq).deriv
    · have hopen : IsOpen {t : ℝ | t ^ 4 < y} := isOpen_lt (continuous_pow 4) continuous_const
      have hmem : (0 : ℝ) ^ 4 < y := by rw [zero_pow (by norm_num : 4 ≠ 0)]; exact hygt
      have heq : (fun t => u_y t y) =ᶠ[𝓝 (0 : ℝ)] (fun _ => c) := by
        filter_upwards [hopen.mem_nhds hmem] with t ht
        exact u_y_eq_of_lt_pos ht
      exact ((hasDerivAt_const (0 : ℝ) c).congr_of_eventuallyEq heq).deriv
  unfold hessDetU
  rw [hxx, hxy]
  ring
theorem hessDetU_nonneg {x y : ℝ} (hxy : (x, y) ≠ (0, 0)) : 0 ≤ hessDetU x y := by
  by_cases hx : x = 0
  · subst hx
    have hy : y ≠ 0 := fun hy0 => hxy (Prod.ext rfl hy0)
    rw [hessDetU_zero_of_ne_zero hy]
  · rw [hessDetU_eq hx]
    have hψ : 0 ≤ Φ (y / x ^ 4) - (y / x ^ 4) * Φ' (y / x ^ 4) := by
      simpa [deriv_Φ] using Φ_sub_mul_deriv_nonneg (y / x ^ 4)
    have hb : 0 ≤ 2 * b (y / x ^ 4) := mul_nonneg (by norm_num) (b_nonneg _)
    have h1 : 0 ≤ 12 * c ^ 2 / x ^ 2 := div_nonneg (by unfold c; norm_num) (sq_nonneg x)
    exact mul_nonneg (mul_nonneg h1 hψ) hb
def m (a₁ a₂ : ℝ) : ℝ := (a₁ + a₂) / 2 + (1 / 8 : ℝ) * Φ (4 * (a₁ - a₂))
theorem m_contDiff : ContDiff ℝ ∞ (fun p : ℝ × ℝ => m p.1 p.2) := by
  unfold m
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.1 + p.2) / 2) :=
    (contDiff_fst.add contDiff_snd).div_const 2
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => 4 * (p.1 - p.2)) :=
    contDiff_const.mul (contDiff_fst.sub contDiff_snd)
  exact h1.add (contDiff_const.mul (Φ_contDiff.comp h2))
theorem m_continuous : Continuous (fun p : ℝ × ℝ => m p.1 p.2) := m_contDiff.continuous
theorem m_comm (a₁ a₂ : ℝ) : m a₁ a₂ = m a₂ a₁ := by
  unfold m
  have h1 : 4 * (a₂ - a₁) = -(4 * (a₁ - a₂)) := by ring
  rw [add_comm a₁ a₂, h1, Φ_even]
theorem m_eq_max_of_le_abs {a₁ a₂ : ℝ} (h : 1 / 4 ≤ |a₁ - a₂|) : m a₁ a₂ = max a₁ a₂ := by
  unfold m
  have h1 : 1 ≤ |4 * (a₁ - a₂)| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  rw [Φ_eq_abs_of_one_le_abs h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  rcases le_total a₁ a₂ with hle | hle
  · rw [max_eq_right hle, abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left hle, abs_of_nonneg (by linarith)]; ring
theorem max_le_m (a₁ a₂ : ℝ) : max a₁ a₂ ≤ m a₁ a₂ := by
  unfold m
  have h1 := abs_le_Φ (4 * (a₁ - a₂))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
  rcases le_total a₁ a₂ with hle | hle
  · rw [max_eq_right hle]
    rw [abs_of_nonpos (by linarith)] at h1
    linarith
  · rw [max_eq_left hle]
    rw [abs_of_nonneg (by linarith)] at h1
    linarith
theorem m_le_max_add (a₁ a₂ : ℝ) : m a₁ a₂ ≤ max a₁ a₂ + 1 / 8 := by
  unfold m
  have h1 := Φ_le_abs_add_Φ_zero (4 * (a₁ - a₂))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
  have h0 : Φ 0 < 1 := Φ_zero_lt_one
  rcases le_total a₁ a₂ with hle | hle
  · rw [max_eq_right hle]
    rw [abs_of_nonpos (by linarith)] at h1
    linarith
  · rw [max_eq_left hle]
    rw [abs_of_nonneg (by linarith)] at h1
    linarith
theorem hasDerivAt_m_left (a₁ a₂ : ℝ) :
    HasDerivAt (fun t => m t a₂) ((1 + Φ' (4 * (a₁ - a₂))) / 2) a₁ := by
  have h1 : HasDerivAt (fun t : ℝ => (t + a₂) / 2) (1 / 2) a₁ := by
    simpa using ((hasDerivAt_id a₁).add_const a₂).div_const 2
  have h2 : HasDerivAt (fun t : ℝ => 4 * (t - a₂)) 4 a₁ := by
    simpa using ((hasDerivAt_id a₁).sub_const a₂).const_mul 4
  have h3 : HasDerivAt (fun t : ℝ => (1 / 8 : ℝ) * Φ (4 * (t - a₂)))
      ((1 / 8 : ℝ) * (Φ' (4 * (a₁ - a₂)) * 4)) a₁ :=
    (HasDerivAt.comp a₁ (hasDerivAt_Φ (4 * (a₁ - a₂))) h2).const_mul (1 / 8 : ℝ)
  have h4 : HasDerivAt (fun t => m t a₂) (1 / 2 + (1 / 8 : ℝ) * (Φ' (4 * (a₁ - a₂)) * 4)) a₁ :=
    h1.fun_add h3
  convert h4 using 1
  ring
theorem hasDerivAt_m_right (a₁ a₂ : ℝ) :
    HasDerivAt (fun t => m a₁ t) ((1 - Φ' (4 * (a₁ - a₂))) / 2) a₂ := by
  have h1 : HasDerivAt (fun t : ℝ => (a₁ + t) / 2) (1 / 2) a₂ := by
    simpa using ((hasDerivAt_id a₂).const_add a₁).div_const 2
  have h2 : HasDerivAt (fun t : ℝ => 4 * (a₁ - t)) (-4) a₂ := by
    simpa using ((hasDerivAt_const a₂ a₁).sub (hasDerivAt_id a₂)).const_mul 4
  have h3 : HasDerivAt (fun t : ℝ => (1 / 8 : ℝ) * Φ (4 * (a₁ - t)))
      ((1 / 8 : ℝ) * (Φ' (4 * (a₁ - a₂)) * (-4))) a₂ :=
    (HasDerivAt.comp a₂ (hasDerivAt_Φ (4 * (a₁ - a₂))) h2).const_mul (1 / 8 : ℝ)
  have h4 : HasDerivAt (fun t => m a₁ t) (1 / 2 + (1 / 8 : ℝ) * (Φ' (4 * (a₁ - a₂)) * (-4))) a₂ :=
    h1.fun_add h3
  convert h4 using 1
  ring
theorem deriv_m_left (a₁ a₂ : ℝ) :
    deriv (fun t => m t a₂) a₁ = (1 + Φ' (4 * (a₁ - a₂))) / 2 :=
  (hasDerivAt_m_left a₁ a₂).deriv
theorem deriv_m_right (a₁ a₂ : ℝ) :
    deriv (fun t => m a₁ t) a₂ = (1 - Φ' (4 * (a₁ - a₂))) / 2 :=
  (hasDerivAt_m_right a₁ a₂).deriv
theorem deriv_m_left_mem_Icc (a₁ a₂ : ℝ) :
    deriv (fun t => m t a₂) a₁ ∈ Icc (0 : ℝ) 1 := by
  rw [deriv_m_left]
  have h := abs_le.1 (abs_Φ'_le_one (4 * (a₁ - a₂)))
  constructor <;> linarith
theorem deriv_m_right_mem_Icc (a₁ a₂ : ℝ) :
    deriv (fun t => m a₁ t) a₂ ∈ Icc (0 : ℝ) 1 := by
  rw [deriv_m_right]
  have h := abs_le.1 (abs_Φ'_le_one (4 * (a₁ - a₂)))
  constructor <;> linarith
theorem deriv_m_add (a₁ a₂ : ℝ) :
    deriv (fun t => m t a₂) a₁ + deriv (fun t => m a₁ t) a₂ = 1 := by
  rw [deriv_m_left, deriv_m_right]
  ring
theorem m_mono_left (a₂ : ℝ) : Monotone (fun a₁ => m a₁ a₂) :=
  monotone_of_deriv_nonneg (fun a₁ => (hasDerivAt_m_left a₁ a₂).differentiableAt)
    (fun a₁ => (deriv_m_left_mem_Icc a₁ a₂).1)
theorem m_mono_right (a₁ : ℝ) : Monotone (fun a₂ => m a₁ a₂) :=
  monotone_of_deriv_nonneg (fun a₂ => (hasDerivAt_m_right a₁ a₂).differentiableAt)
    (fun a₂ => (deriv_m_right_mem_Icc a₁ a₂).1)
theorem m_mono {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) : m a₁ b₁ ≤ m a₂ b₂ :=
  (m_mono_left b₁ ha).trans (m_mono_right a₂ hb)
theorem m_convexOn : ConvexOn ℝ univ (fun p : ℝ × ℝ => m p.1 p.2) := by
  refine ⟨convex_univ, fun p _ q _ α β hα hβ hαβ => ?_⟩
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, m]
  have hΦ := Φ_convexOn.2 (mem_univ (4 * (p.1 - p.2))) (mem_univ (4 * (q.1 - q.2))) hα hβ hαβ
  simp only [smul_eq_mul] at hΦ
  have harg : 4 * (α * p.1 + β * q.1 - (α * p.2 + β * q.2)) =
      α * (4 * (p.1 - p.2)) + β * (4 * (q.1 - q.2)) := by ring
  rw [harg]
  linarith
def F_body (p : Space) : ℝ := m (u (p 0) (p 1) - p 2) (‖p‖ ^ 2 - 1)
def K' : Set Space := {p : Space | F_body p ≤ 0}
def interiorPt : Space := !₂[0, 0, 1 / 2]
def suppA : Space := !₂[0, c, -1]
def suppB : Space := !₂[0, -c, -1]
theorem F_body_continuous : Continuous F_body := by
  unfold F_body
  have hu : Continuous (fun p : Space => u (p 0) (p 1)) :=
    u_continuous.comp ((EuclideanSpace.proj (0 : Fin 3)).continuous.prodMk
      (EuclideanSpace.proj (1 : Fin 3)).continuous)
  have h1 : Continuous (fun p : Space => u (p 0) (p 1) - p 2) :=
    hu.sub (EuclideanSpace.proj (2 : Fin 3)).continuous
  have h2 : Continuous (fun p : Space => ‖p‖ ^ 2 - 1) :=
    (continuous_norm.pow 2).sub continuous_const
  exact m_continuous.comp (h1.prodMk h2)
theorem F_body_convexOn : ConvexOn ℝ univ F_body := by
  refine ⟨convex_univ, fun p _ q _ α β hα hβ hαβ => ?_⟩
  unfold F_body
  have h1 : u ((α • p + β • q) 0) ((α • p + β • q) 1) - (α • p + β • q) 2 ≤
      α * (u (p 0) (p 1) - p 2) + β * (u (q 0) (q 1) - q 2) := by
    have hu := u_convexOn.2 (mem_univ (p 0, p 1)) (mem_univ (q 0, q 1)) hα hβ hαβ
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hu
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  have h2 : ‖α • p + β • q‖ ^ 2 - 1 ≤ α * (‖p‖ ^ 2 - 1) + β * (‖q‖ ^ 2 - 1) := by
    have hnorm : ‖α • p + β • q‖ ≤ α * ‖p‖ + β * ‖q‖ := by
      calc ‖α • p + β • q‖ ≤ ‖α • p‖ + ‖β • q‖ := norm_add_le _ _
        _ = α * ‖p‖ + β * ‖q‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
    have hsq : (α * ‖p‖ + β * ‖q‖) ^ 2 ≤ α * ‖p‖ ^ 2 + β * ‖q‖ ^ 2 := by
      have : β = 1 - α := by linarith
      subst this
      nlinarith [mul_nonneg (mul_nonneg hα hβ) (sq_nonneg (‖p‖ - ‖q‖))]
    have hpow : ‖α • p + β • q‖ ^ 2 ≤ α * ‖p‖ ^ 2 + β * ‖q‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hsq
    linarith
  have hm1 := m_mono h1 h2
  have hm2 := m_convexOn.2 (mem_univ (u (p 0) (p 1) - p 2, ‖p‖ ^ 2 - 1))
    (mem_univ (u (q 0) (q 1) - q 2, ‖q‖ ^ 2 - 1)) hα hβ hαβ
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hm2
  exact hm1.trans hm2
theorem K'_isClosed : IsClosed K' :=
  isClosed_le F_body_continuous continuous_const
theorem K'_subset_closedBall : K' ⊆ Metric.closedBall (0 : Space) 1 := by
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right]
  have hmax : max (u (p 0) (p 1) - p 2) (‖p‖ ^ 2 - 1) ≤ 0 :=
    (max_le_m _ _).trans hp
  have hsq : ‖p‖ ^ 2 ≤ 1 := by linarith [le_max_right (u (p 0) (p 1) - p 2) (‖p‖ ^ 2 - 1)]
  nlinarith [norm_nonneg p]
theorem K'_isCompact : IsCompact K' :=
  (isCompact_closedBall (0 : Space) 1).of_isClosed_subset K'_isClosed K'_subset_closedBall
theorem K'_convex : Convex ℝ K' := by
  intro p hp q hq α β hα hβ hαβ
  have h := F_body_convexOn.2 (mem_univ p) (mem_univ q) hα hβ hαβ
  simp only [smul_eq_mul] at h
  change F_body (α • p + β • q) ≤ 0
  have hp' : F_body p ≤ 0 := hp
  have hq' : F_body q ≤ 0 := hq
  nlinarith
theorem F_body_interiorPt : F_body interiorPt = -(1 / 2 : ℝ) := by
  unfold F_body interiorPt
  have hnorm : ‖(!₂[0, 0, 1 / 2] : Space)‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]
    norm_num
  have h0 : (!₂[0, 0, 1 / 2] : Space) 0 = 0 := by simp
  have h1 : (!₂[0, 0, 1 / 2] : Space) 1 = 0 := by simp
  have h2 : (!₂[0, 0, 1 / 2] : Space) 2 = 1 / 2 := by simp
  rw [h0, h1, h2, hnorm, u_zero_zero]
  rw [m_eq_max_of_le_abs (by norm_num)]
  norm_num
theorem interiorPt_mem_interior_K' : interiorPt ∈ interior K' := by
  rw [mem_interior]
  refine ⟨{p : Space | F_body p < 0}, fun p hp => show F_body p ≤ 0 from le_of_lt hp,
    isOpen_lt F_body_continuous continuous_const, ?_⟩
  simp [F_body_interiorPt]
theorem K'_interior_nonempty : (interior K').Nonempty :=
  ⟨interiorPt, interiorPt_mem_interior_K'⟩
theorem interior_K'_eq : interior K' = {p : Space | F_body p < 0} := by
  ext p
  constructor
  · intro hp
    change F_body p < 0
    have hpK : p ∈ K' := interior_subset hp
    have hle : F_body p ≤ 0 := hpK
    by_contra hnot
    push Not at hnot
    have heq : F_body p = 0 := le_antisymm hle hnot
    have hc : Tendsto (fun t : ℝ => p + t • (p - interiorPt)) (𝓝 0) (𝓝 p) := by
      have hcont : Continuous (fun t : ℝ => p + t • (p - interiorPt)) := continuous_const.add (continuous_id.smul continuous_const)
      simpa using hcont.tendsto 0
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
      (hc.eventually (mem_interior_iff_mem_nhds.1 hp))
    set t : ℝ := δ / 2 with ht_def
    have ht : 0 < t := by positivity
    have hq : p + t • (p - interiorPt) ∈ K' := by
      apply hball
      rw [Real.dist_eq, sub_zero, abs_of_pos ht]
      linarith [ht_def]
    have hqle : F_body (p + t • (p - interiorPt)) ≤ 0 := hq
    have hp_comb : p = (t / (1 + t)) • interiorPt + (1 / (1 + t)) • (p + t • (p - interiorPt)) := by
      have h1t : (1 : ℝ) + t ≠ 0 := by linarith
      rw [smul_add, smul_smul, smul_sub, ← add_assoc]
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [h1t]
      ring
    have hconv := F_body_convexOn.2 (mem_univ interiorPt)
      (mem_univ (p + t • (p - interiorPt)))
      (show (0 : ℝ) ≤ t / (1 + t) by positivity)
      (show (0 : ℝ) ≤ 1 / (1 + t) by positivity)
      (by field_simp [show (1 : ℝ) + t ≠ 0 by linarith]; ring)
    rw [← hp_comb, heq, F_body_interiorPt] at hconv
    simp only [smul_eq_mul] at hconv
    have hterm1 : (t / (1 + t)) * -(1 / 2 : ℝ) < 0 :=
      mul_neg_of_pos_of_neg (div_pos ht (by linarith)) (by norm_num)
    have hterm2 : (1 / (1 + t)) * F_body (p + t • (p - interiorPt)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by norm_num) (by linarith)) hqle
    linarith
  · intro hp
    rw [mem_interior]
    exact ⟨{q : Space | F_body q < 0}, fun q hq => show F_body q ≤ 0 from le_of_lt hq,
      isOpen_lt F_body_continuous continuous_const, hp⟩
theorem frontier_K'_eq : frontier K' = {p : Space | F_body p = 0} := by
  rw [K'_isClosed.frontier_eq, interior_K'_eq]
  ext p
  simp only [Set.mem_sdiff, K', mem_ofPred_eq, not_lt]
  exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun h => ⟨le_of_eq h, ge_of_eq h⟩⟩
theorem F_body_eq_on_ball {p : Space} (hp : p ∈ Metric.ball (0 : Space) (1 / 4)) :
    F_body p = u (p 0) (p 1) - p 2 := by
  rw [Metric.mem_ball, dist_zero_right] at hp
  have hp2 : |p 2| ≤ ‖p‖ := PiLp.norm_apply_le p 2
  have hnorm2 : ‖p‖ ^ 2 < 1 / 16 := by nlinarith [norm_nonneg p]
  have ha : -(1 / 4 : ℝ) < u (p 0) (p 1) - p 2 := by
    have := (abs_le.1 hp2).2
    linarith [u_nonneg (p 0) (p 1)]
  have hb : ‖p‖ ^ 2 - 1 < -(15 / 16 : ℝ) := by linarith
  have hdiff : 1 / 4 ≤ (u (p 0) (p 1) - p 2) - (‖p‖ ^ 2 - 1) := by linarith
  have habs : 1 / 4 ≤ |(u (p 0) (p 1) - p 2) - (‖p‖ ^ 2 - 1)| :=
    hdiff.trans (le_abs_self _)
  unfold F_body
  rw [m_eq_max_of_le_abs habs, max_eq_left (by linarith)]
theorem F_body_zero : F_body 0 = 0 := by
  rw [F_body_eq_on_ball (Metric.mem_ball_self (by norm_num))]
  simp [u_zero_zero]
theorem zero_mem_frontier_K' : (0 : Space) ∈ frontier K' := by
  rw [frontier_K'_eq]
  exact F_body_zero
theorem frontier_K'_inter_ball :
    frontier K' ∩ Metric.ball (0 : Space) (1 / 4) =
      {p ∈ Metric.ball (0 : Space) (1 / 4) | p 2 = u (p 0) (p 1)} := by
  ext p
  simp only [mem_inter_iff, frontier_K'_eq, mem_ofPred_eq]
  constructor
  · rintro ⟨hf, hb⟩
    rw [F_body_eq_on_ball hb] at hf
    exact ⟨hb, by linarith⟩
  · rintro ⟨hb, heq⟩
    refine ⟨?_, hb⟩
    rw [F_body_eq_on_ball hb]
    linarith
theorem supp_linearIndependent : LinearIndependent ℝ ![suppA, suppB] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 := congrArg (fun v : Space => v 1) hst
  have h2 := congrArg (fun v : Space => v 2) hst
  simp [suppA, suppB, c] at h1 h2
  constructor <;> linarith
theorem suppA_le {x : Space} (hx : x ∈ K') : inner ℝ suppA x ≤ 0 := by
  have hmax : max (u (x 0) (x 1) - x 2) (‖x‖ ^ 2 - 1) ≤ 0 := (max_le_m _ _).trans hx
  have hu : c * |x 1| ≤ x 2 := (c_abs_le_u (x 0) (x 1)).trans (by linarith [le_max_left (u (x 0) (x 1) - x 2) (‖x‖ ^ 2 - 1)])
  have h1 : x 1 ≤ |x 1| := le_abs_self (x 1)
  simp only [PiLp.inner_apply, Fin.sum_univ_three, suppA, RCLike.inner_apply, conj_trivial]
  simp [c]
  unfold c at hu
  linarith
theorem suppB_le {x : Space} (hx : x ∈ K') : inner ℝ suppB x ≤ 0 := by
  have hmax : max (u (x 0) (x 1) - x 2) (‖x‖ ^ 2 - 1) ≤ 0 := (max_le_m _ _).trans hx
  have hu : c * |x 1| ≤ x 2 := (c_abs_le_u (x 0) (x 1)).trans (by linarith [le_max_left (u (x 0) (x 1) - x 2) (‖x‖ ^ 2 - 1)])
  have h1 : -(x 1) ≤ |x 1| := neg_le_abs (x 1)
  simp only [PiLp.inner_apply, Fin.sum_univ_three, suppB, RCLike.inner_apply, conj_trivial]
  simp [c]
  unfold c at hu
  linarith
def U_smooth : Set Space :=
  {p : Space | (p 0, p 1) ≠ (0, 0) ∨ 1 / 4 < (‖p‖ ^ 2 - 1) - (u (p 0) (p 1) - p 2)}
theorem U_smooth_isOpen : IsOpen U_smooth := by
  have h1 : IsOpen {p : Space | (p 0, p 1) ≠ (0, 0)} :=
    isOpen_ne.preimage ((EuclideanSpace.proj (0 : Fin 3)).continuous.prodMk
      (EuclideanSpace.proj (1 : Fin 3)).continuous)
  have hu : Continuous (fun p : Space => u (p 0) (p 1)) :=
    u_continuous.comp ((EuclideanSpace.proj (0 : Fin 3)).continuous.prodMk
      (EuclideanSpace.proj (1 : Fin 3)).continuous)
  have h2 : IsOpen {p : Space | 1 / 4 < (‖p‖ ^ 2 - 1) - (u (p 0) (p 1) - p 2)} :=
    isOpen_lt continuous_const (((continuous_norm.pow 2).sub continuous_const).sub
      (hu.sub (EuclideanSpace.proj (2 : Fin 3)).continuous))
  exact h1.union h2
theorem frontier_K'_diff_zero_subset_U_smooth : frontier K' \ {0} ⊆ U_smooth := by
  rintro p ⟨hp, hp0⟩
  rw [frontier_K'_eq, mem_ofPred_eq] at hp
  by_cases hxy : (p 0, p 1) ≠ (0, 0)
  · exact Or.inl hxy
  · push Not at hxy
    right
    have hp0_eq : p 0 = 0 := congrArg Prod.fst hxy
    have hp1_eq : p 1 = 0 := congrArg Prod.snd hxy
    have hp2_ne : p 2 ≠ 0 := by
      intro h2
      apply hp0
      ext i
      fin_cases i
      · exact hp0_eq
      · exact hp1_eq
      · exact h2
    have hnorm : ‖p‖ ^ 2 = (p 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three, hp0_eq, hp1_eq]
    have hu0 : u (p 0) (p 1) = 0 := by rw [hp0_eq, hp1_eq, u_zero_zero]
    set z := p 2
    have hF : m (-z) (z ^ 2 - 1) = 0 := by
      have := hp
      unfold F_body at this
      rwa [hu0, zero_sub, hnorm] at this
    have hmax_le : max (-z) (z ^ 2 - 1) ≤ 0 := by
      linarith [max_le_m (-z) (z ^ 2 - 1)]
    have hz_nonneg : 0 ≤ z := by linarith [le_max_left (-z) (z ^ 2 - 1)]
    have hz_pos : 0 < z := lt_of_le_of_ne hz_nonneg (Ne.symm hp2_ne)
    have hle_max : -(1 / 8 : ℝ) ≤ max (-z) (z ^ 2 - 1) := by
      linarith [m_le_max_add (-z) (z ^ 2 - 1)]
    rw [hu0, zero_sub, hnorm]
    rcases le_max_iff.1 hle_max with hcase1 | hcase2
    · exfalso
      have hz_le : z ≤ 1 / 8 := by linarith
      have hdiff : 1 / 4 ≤ (-z) - (z ^ 2 - 1) := by nlinarith
      have hm := m_eq_max_of_le_abs (hdiff.trans (le_abs_self _))
      rw [max_eq_left (by linarith)] at hm
      linarith
    · have hz_gt : 1 / 2 < z := by nlinarith
      nlinarith
theorem F_body_contDiffOn_U_smooth : ContDiffOn ℝ ∞ F_body U_smooth := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  rcases hp with hxy | hdom
  · have hp0 : ContDiffAt ℝ ∞ (fun q : Space => q 0) p :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : Space →L[ℝ] ℝ).contDiff (n := ∞)).contDiffAt
    have hp1 : ContDiffAt ℝ ∞ (fun q : Space => q 1) p :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) : Space →L[ℝ] ℝ).contDiff (n := ∞)).contDiffAt
    have hp2 : ContDiffAt ℝ ∞ (fun q : Space => q 2) p :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) : Space →L[ℝ] ℝ).contDiff (n := ∞)).contDiffAt
    have hproj : ContDiffAt ℝ ∞ (fun q : Space => (q 0, q 1)) p := hp0.prodMk hp1
    have hu := (u_contDiffAt_of_ne_zero hxy).comp p hproj
    change ContDiffAt ℝ ∞ (fun q : Space => u (q 0) (q 1)) p at hu
    have h1 : ContDiffAt ℝ ∞ (fun q : Space => u (q 0) (q 1) - q 2) p := hu.sub hp2
    have h2 : ContDiffAt ℝ ∞ (fun q : Space => ‖q‖ ^ 2 - 1) p :=
      (contDiff_norm_sq ℝ).contDiffAt.sub contDiffAt_const
    have hF := m_contDiff.contDiffAt.comp p (h1.prodMk h2)
    exact hF
  · have hu : Continuous (fun q : Space => u (q 0) (q 1)) :=
      u_continuous.comp ((EuclideanSpace.proj (0 : Fin 3)).continuous.prodMk
        (EuclideanSpace.proj (1 : Fin 3)).continuous)
    have hopen : IsOpen {q : Space | 1 / 4 < (‖q‖ ^ 2 - 1) - (u (q 0) (q 1) - q 2)} :=
      isOpen_lt continuous_const (((continuous_norm.pow 2).sub continuous_const).sub
        (hu.sub (EuclideanSpace.proj (2 : Fin 3)).continuous))
    have heq : F_body =ᶠ[𝓝 p] (fun q : Space => ‖q‖ ^ 2 - 1) := by
      filter_upwards [hopen.mem_nhds hdom] with q hq
      unfold F_body
      have habs : 1 / 4 ≤ |(u (q 0) (q 1) - q 2) - (‖q‖ ^ 2 - 1)| := by
        rw [abs_sub_comm]
        exact (le_of_lt hq).trans (le_abs_self _)
      rw [m_eq_max_of_le_abs habs, max_eq_right (by linarith)]
    exact ((contDiff_norm_sq ℝ).contDiffAt.sub contDiffAt_const).congr_of_eventuallyEq heq
theorem F_body_contDiffAt_frontier {p : Space} (hp : p ∈ frontier K') (hp0 : p ≠ 0) :
    ContDiffAt ℝ ∞ F_body p :=
  F_body_contDiffOn_U_smooth.contDiffAt
    (U_smooth_isOpen.mem_nhds (frontier_K'_diff_zero_subset_U_smooth ⟨hp, hp0⟩))
theorem F_body_contDiffOn_frontier_diff_zero : ContDiffOn ℝ ∞ F_body (frontier K' \ {0}) :=
  F_body_contDiffOn_U_smooth.mono frontier_K'_diff_zero_subset_U_smooth
theorem F_body_fderiv_ne_zero {p : Space} (hp : p ∈ frontier K') (hp0 : p ≠ 0) :
    fderiv ℝ F_body p ≠ 0 := by
  have hdiff : DifferentiableAt ℝ F_body p :=
    (F_body_contDiffAt_frontier hp hp0).differentiableAt (by simp)
  have hFp : F_body p = 0 := by rwa [frontier_K'_eq] at hp
  set v : Space := interiorPt - p
  have hline : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).smul_const v
    simpa using h.const_add p
  have hcomp : HasDerivAt (fun t : ℝ => F_body (p + t • v)) ((fderiv ℝ F_body p) v) 0 := by
    have h0 : p + (0 : ℝ) • v = p := by simp
    have hF : HasFDerivAt F_body (fderiv ℝ F_body p) (p + (0 : ℝ) • v) := by
      rw [h0]; exact hdiff.hasFDerivAt
    exact hF.comp_hasDerivAt 0 hline
  have htend : Tendsto (fun t : ℝ => t⁻¹ • (F_body (p + t • v) - F_body p))
      (𝓝[>] (0 : ℝ)) (𝓝 ((fderiv ℝ F_body p) v)) := by
    simpa [zero_add, zero_smul, add_zero] using hcomp.tendsto_slope_zero_right
  have hle : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      t⁻¹ • (F_body (p + t • v) - F_body p) ≤ -(1 / 2 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    have hcomb : p + t • v = (1 - t) • p + t • interiorPt := by
      simp only [v, smul_sub, sub_smul, one_smul]
      abel
    have hconv := F_body_convexOn.2 (mem_univ p) (mem_univ interiorPt)
      (show (0 : ℝ) ≤ 1 - t by linarith [ht.2])
      (show (0 : ℝ) ≤ t by linarith [ht.1])
      (by ring)
    rw [← hcomb, hFp, F_body_interiorPt] at hconv
    simp only [smul_eq_mul, mul_zero, zero_add] at hconv
    rw [hFp, sub_zero, smul_eq_mul]
    have hinv : 0 < t⁻¹ := inv_pos.2 ht.1
    calc t⁻¹ * F_body (p + t • v) ≤ t⁻¹ * (t * -(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hconv (le_of_lt hinv)
      _ = -(1 / 2 : ℝ) := by field_simp [ne_of_gt ht.1]
  have hderiv_le : (fderiv ℝ F_body p) v ≤ -(1 / 2 : ℝ) :=
    le_of_tendsto htend hle
  intro hzero
  rw [hzero] at hderiv_le
  simp at hderiv_le
  linarith
end OMA.CB
end
end
section

noncomputable section
open Set Filter Topology ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace OMA.RadialConvex
open OMA.S_mo_495278
theorem existsUnique_radial_root {F : Space → ℝ} {o : Space} {R : ℝ}
    (hconv : ConvexOn ℝ univ F) (hcont : Continuous F)
    (ho : F o < 0) (hR : 0 < R) (hbdd : ∀ x : Space, R < ‖x - o‖ → 0 < F x)
    {θ : Space} (hθ : ‖θ‖ = 1) :
    ∃! t : ℝ, 0 < t ∧ F (o + t • θ) = 0 := by
  let g : ℝ → ℝ := fun t => F (o + t • θ)
  have hg_cont : Continuous g := hcont.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hg_conv : ConvexOn ℝ univ g := by
    refine ⟨convex_univ, fun a _ b _ c d hc hd hcd => ?_⟩
    have hpt : o + (c • a + d • b) • θ = c • (o + a • θ) + d • (o + b • θ) := by
      simp only [smul_eq_mul, add_smul, smul_add, mul_smul]
      have h1 : o = (c + d) • o := by rw [hcd, one_smul]
      conv_lhs => rw [h1, add_smul]
      abel
    change F (o + (c • a + d • b) • θ) ≤ c • F (o + a • θ) + d • F (o + b • θ)
    rw [hpt]
    exact hconv.2 (mem_univ _) (mem_univ _) hc hd hcd
  have hg0 : g 0 < 0 := by simpa [g] using ho
  have hgR1 : 0 < g (R + 1) := by
    apply hbdd
    rw [add_sub_cancel_left, norm_smul, hθ, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hex : ∃ t ∈ Icc (0 : ℝ) (R + 1), g t = 0 :=
    intermediate_value_Icc (by linarith : (0 : ℝ) ≤ R + 1) hg_cont.continuousOn ⟨hg0.le, hgR1.le⟩
  obtain ⟨t0, ht0_mem, ht0_eq⟩ := hex
  have ht0_pos : 0 < t0 := by
    rcases eq_or_lt_of_le ht0_mem.1 with h0 | hpos
    · rw [← h0] at ht0_eq; linarith
    · exact hpos
  refine ⟨t0, ⟨ht0_pos, ht0_eq⟩, fun t ⟨ht_pos, ht_eq⟩ => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · 
    have ha : 0 < 1 - t / t0 := sub_pos.2 ((div_lt_one ht0_pos).2 hlt)
    have hb : 0 < t / t0 := div_pos ht_pos ht0_pos
    have hcomb : (1 - t / t0) • (0 : ℝ) + (t / t0) • t0 = t := by
      simp only [smul_eq_mul, mul_zero, zero_add]; exact div_mul_cancel₀ t ht0_pos.ne'
    have hle := hg_conv.2 (mem_univ 0) (mem_univ t0) ha.le hb.le (sub_add_cancel 1 (t / t0))
    rw [hcomb] at hle
    dsimp only [g] at hle ht0_eq
    rw [ht_eq, ht0_eq] at hle
    simp only [smul_eq_mul, mul_zero, add_zero] at hle
    have hneg : (1 - t / t0) * g 0 < 0 := mul_neg_of_pos_of_neg ha hg0
    dsimp only [g] at hneg
    linarith
  · 
    have ha : 0 < 1 - t0 / t := sub_pos.2 ((div_lt_one ht_pos).2 hgt)
    have hb : 0 < t0 / t := div_pos ht0_pos ht_pos
    have hcomb : (1 - t0 / t) • (0 : ℝ) + (t0 / t) • t = t0 := by
      simp only [smul_eq_mul, mul_zero, zero_add]; exact div_mul_cancel₀ t0 ht_pos.ne'
    have hle := hg_conv.2 (mem_univ 0) (mem_univ t) ha.le hb.le (sub_add_cancel 1 (t0 / t))
    rw [hcomb] at hle
    dsimp only [g] at hle ht0_eq
    rw [ht_eq, ht0_eq] at hle
    simp only [smul_eq_mul, mul_zero, add_zero] at hle
    have hneg : (1 - t0 / t) * g 0 < 0 := mul_neg_of_pos_of_neg ha hg0
    dsimp only [g] at hneg
    linarith
def radialDist (F : Space → ℝ) (o : Space) (x : Space) : ℝ :=
  if x = 0 then 0
  else Classical.epsilon fun t : ℝ => 0 < t ∧ F (o + t • (‖x‖⁻¹ • x)) = 0
theorem radialDist_spec {F : Space → ℝ} {o : Space} {R : ℝ}
    (hconv : ConvexOn ℝ univ F) (hcont : Continuous F)
    (ho : F o < 0) (hR : 0 < R) (hbdd : ∀ x : Space, R < ‖x - o‖ → 0 < F x)
    {x : Space} (hx : x ≠ 0) :
    0 < radialDist F o x ∧ F (o + radialDist F o x • (‖x‖⁻¹ • x)) = 0 := by
  have hθ : ‖‖x‖⁻¹ • x‖ = 1 := norm_smul_inv_norm hx
  have hex := (existsUnique_radial_root hconv hcont ho hR hbdd hθ).exists
  simp only [radialDist, hx, ↓reduceIte]
  exact Classical.epsilon_spec hex
theorem radialDist_eq_of_root {F : Space → ℝ} {o : Space} {R : ℝ}
    (hconv : ConvexOn ℝ univ F) (hcont : Continuous F)
    (ho : F o < 0) (hR : 0 < R) (hbdd : ∀ x : Space, R < ‖x - o‖ → 0 < F x)
    {x : Space} (hx : x ≠ 0) {t : ℝ} (ht_pos : 0 < t)
    (ht_eq : F (o + t • (‖x‖⁻¹ • x)) = 0) :
    radialDist F o x = t := by
  have hθ : ‖‖x‖⁻¹ • x‖ = 1 := norm_smul_inv_norm hx
  have huniq := existsUnique_radial_root hconv hcont ho hR hbdd hθ
  have hspec := radialDist_spec hconv hcont ho hR hbdd hx
  exact huniq.unique hspec ⟨ht_pos, ht_eq⟩
theorem radialDist_le {F : Space → ℝ} {o : Space} {R : ℝ}
    (hconv : ConvexOn ℝ univ F) (hcont : Continuous F)
    (ho : F o < 0) (hR : 0 < R) (hbdd : ∀ x : Space, R < ‖x - o‖ → 0 < F x)
    {x : Space} (hx : x ≠ 0) :
    radialDist F o x ≤ R := by
  have ⟨hpos, heq⟩ := radialDist_spec hconv hcont ho hR hbdd hx
  by_contra hgt
  have hlt : R < radialDist F o x := not_le.1 hgt
  have hnorm : R < ‖(o + radialDist F o x • (‖x‖⁻¹ • x)) - o‖ := by
    have hθ : ‖‖x‖⁻¹ • x‖ = 1 := norm_smul_inv_norm hx
    rw [add_sub_cancel_left, norm_smul, hθ, mul_one, Real.norm_eq_abs, abs_of_pos hpos]
    exact hlt
  linarith [hbdd _ hnorm]
theorem continuousAt_radialDist {F : Space → ℝ} {o : Space} {R : ℝ}
    (hconv : ConvexOn ℝ univ F) (hcont : Continuous F)
    (ho : F o < 0) (hR : 0 < R) (hbdd : ∀ x : Space, R < ‖x - o‖ → 0 < F x)
    {x : Space} (hx : x ≠ 0) :
    ContinuousAt (radialDist F o) x := by
  have ⟨ht0_pos, ht0_eq⟩ := radialDist_spec hconv hcont ho hR hbdd hx
  set t0 := radialDist F o x
  set θ0 := ‖x‖⁻¹ • x
  have hneg_lt : ∀ t, 0 ≤ t → t < t0 → F (o + t • θ0) < 0 := by
    intro t ht0 hlt
    have ha : 0 < 1 - t / t0 := sub_pos.2 ((div_lt_one ht0_pos).2 hlt)
    have hb : 0 ≤ t / t0 := div_nonneg ht0 ht0_pos.le
    have hpt : o + t • θ0 = (1 - t / t0) • o + (t / t0) • (o + t0 • θ0) := by
      rw [smul_add, smul_smul (t / t0) t0 θ0, div_mul_cancel₀ t ht0_pos.ne', ← add_assoc, ← add_smul,
        sub_add_cancel, one_smul]
    have hle := hconv.2 (mem_univ o) (mem_univ (o + t0 • θ0)) ha.le hb (sub_add_cancel 1 (t / t0))
    rw [← hpt, ht0_eq, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hle
    exact lt_of_le_of_lt hle (mul_neg_of_pos_of_neg ha ho)
  have hpos_gt : ∀ t, t0 < t → 0 < F (o + t • θ0) := by
    intro t hgt
    have ht_pos : 0 < t := ht0_pos.trans hgt
    have ha : 0 < 1 - t0 / t := sub_pos.2 ((div_lt_one ht_pos).2 hgt)
    have hb : 0 < t0 / t := div_pos ht0_pos ht_pos
    have hpt : o + t0 • θ0 = (1 - t0 / t) • o + (t0 / t) • (o + t • θ0) := by
      rw [smul_add, smul_smul (t0 / t) t θ0, div_mul_cancel₀ t0 ht_pos.ne', ← add_assoc, ← add_smul,
        sub_add_cancel, one_smul]
    have hle := hconv.2 (mem_univ o) (mem_univ (o + t • θ0)) ha.le hb.le (sub_add_cancel 1 (t0 / t))
    rw [← hpt, ht0_eq, smul_eq_mul, smul_eq_mul] at hle
    have hneg : (1 - t0 / t) * F o < 0 := mul_neg_of_pos_of_neg ha ho
    nlinarith
  rw [Metric.continuousAt_iff]
  intro ε hε
  let ε' := min (ε / 2) (t0 / 2)
  have hε'_pos : 0 < ε' := lt_min (half_pos hε) (half_pos ht0_pos)
  have hlo : F (o + (t0 - ε') • θ0) < 0 :=
    hneg_lt (t0 - ε') (by linarith [min_le_right (ε / 2) (t0 / 2)]) (by linarith)
  have hhi : 0 < F (o + (t0 + ε') • θ0) := hpos_gt (t0 + ε') (by linarith)
  have hunit : ContinuousAt (fun y : Space => ‖y‖⁻¹ • y) x :=
    (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.2 hx)).smul continuousAt_id
  have hcont_lo : ContinuousAt (fun y : Space => F (o + (t0 - ε') • (‖y‖⁻¹ • y))) x :=
    hcont.continuousAt.comp (continuousAt_const.add (hunit.const_smul (t0 - ε')))
  have hcont_hi : ContinuousAt (fun y : Space => F (o + (t0 + ε') • (‖y‖⁻¹ • y))) x :=
    hcont.continuousAt.comp (continuousAt_const.add (hunit.const_smul (t0 + ε')))
  have hev_ne : ∀ᶠ y in 𝓝 x, y ≠ 0 := isOpen_compl_singleton.mem_nhds hx
  have hev_lo : ∀ᶠ y in 𝓝 x, F (o + (t0 - ε') • (‖y‖⁻¹ • y)) < 0 :=
    hcont_lo.eventually (Iio_mem_nhds hlo)
  have hev_hi : ∀ᶠ y in 𝓝 x, 0 < F (o + (t0 + ε') • (‖y‖⁻¹ • y)) :=
    hcont_hi.eventually (Ioi_mem_nhds hhi)
  have hev := hev_ne.and (hev_lo.and hev_hi)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.1 hev
  refine ⟨δ, hδ_pos, fun y hy => ?_⟩
  obtain ⟨hy0, hylo, hyhi⟩ := hball hy
  set ty := radialDist F o y
  have ⟨hty_pos, hty_eq⟩ := radialDist_spec hconv hcont ho hR hbdd hy0
  have hge : t0 - ε' < ty := by
    by_contra hle
    have h1 : ty ≤ t0 - ε' := not_lt.1 hle
    rcases eq_or_lt_of_le h1 with heq' | hlt'
    · rw [← heq', hty_eq] at hylo; exact lt_irrefl 0 hylo
    · have htm_pos : 0 < t0 - ε' := by linarith [min_le_right (ε / 2) (t0 / 2)]
      have ha : 0 < 1 - ty / (t0 - ε') := sub_pos.2 ((div_lt_one htm_pos).2 hlt')
      have hb : 0 < ty / (t0 - ε') := div_pos hty_pos htm_pos
      have hpt : o + ty • (‖y‖⁻¹ • y) =
          (1 - ty / (t0 - ε')) • o + (ty / (t0 - ε')) • (o + (t0 - ε') • (‖y‖⁻¹ • y)) := by
        rw [smul_add, smul_smul (ty / (t0 - ε')) (t0 - ε') (‖y‖⁻¹ • y),
          div_mul_cancel₀ ty htm_pos.ne', ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
      have hle' := hconv.2 (mem_univ o) (mem_univ (o + (t0 - ε') • (‖y‖⁻¹ • y)))
        ha.le hb.le (sub_add_cancel 1 _)
      rw [← hpt, hty_eq, smul_eq_mul, smul_eq_mul] at hle'
      nlinarith [mul_neg_of_pos_of_neg ha ho, mul_neg_of_pos_of_neg hb hylo]
  have hle : ty < t0 + ε' := by
    by_contra hge'
    have h1 : t0 + ε' ≤ ty := not_lt.1 hge'
    rcases eq_or_lt_of_le h1 with heq' | hlt'
    · rw [heq', hty_eq] at hyhi; exact lt_irrefl 0 hyhi
    · have ha : 0 < 1 - (t0 + ε') / ty := sub_pos.2 ((div_lt_one hty_pos).2 hlt')
      have hb : 0 < (t0 + ε') / ty := div_pos (by linarith) hty_pos
      have hpt : o + (t0 + ε') • (‖y‖⁻¹ • y) =
          (1 - (t0 + ε') / ty) • o + ((t0 + ε') / ty) • (o + ty • (‖y‖⁻¹ • y)) := by
        rw [smul_add, smul_smul ((t0 + ε') / ty) ty (‖y‖⁻¹ • y),
          div_mul_cancel₀ (t0 + ε') hty_pos.ne', ← add_assoc, ← add_smul, sub_add_cancel, one_smul]
      have hle' := hconv.2 (mem_univ o) (mem_univ (o + ty • (‖y‖⁻¹ • y)))
        ha.le hb.le (sub_add_cancel 1 _)
      rw [← hpt, hty_eq, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hle'
      linarith [mul_neg_of_pos_of_neg ha ho]
  rw [Real.dist_eq, abs_lt]
  have hε'_le : ε' ≤ ε / 2 := min_le_left _ _
  constructor <;> linarith
theorem contDiffAt_radialDist {F : Space → ℝ} {o : Space} {R : ℝ}
    (hconv : ConvexOn ℝ univ F) (hcont : Continuous F)
    (ho : F o < 0) (hR : 0 < R) (hbdd : ∀ x : Space, R < ‖x - o‖ → 0 < F x)
    {x : Space} (hx : x ≠ 0)
    (hF_smooth : ContDiffAt ℝ ∞ F (o + radialDist F o x • (‖x‖⁻¹ • x))) :
    ContDiffAt ℝ ∞ (radialDist F o) x := by
  set t0 := radialDist F o x
  set θ0 := ‖x‖⁻¹ • x
  set p0 := o + t0 • θ0
  have ⟨ht0_pos, ht0_eq⟩ := radialDist_spec hconv hcont ho hR hbdd hx
  let φ : Space × ℝ → Space := fun z => o + z.2 • (‖z.1‖⁻¹ • z.1)
  let Ψ : Space × ℝ → Space × ℝ := fun z => (z.1, F (φ z))
  have hφ_cd : ContDiffAt ℝ ∞ φ (x, t0) := by
    have hnorm : ContDiffAt ℝ ∞ (fun z : Space × ℝ => ‖z.1‖) (x, t0) :=
      (contDiffAt_norm ℝ hx).comp (x, t0) contDiffAt_fst
    have hunit : ContDiffAt ℝ ∞ (fun z : Space × ℝ => ‖z.1‖⁻¹ • z.1) (x, t0) :=
      (hnorm.inv (norm_ne_zero_iff.2 hx)).smul contDiffAt_fst
    exact contDiffAt_const.add (contDiffAt_snd.smul hunit)
  have hΨ_cd : ContDiffAt ℝ ∞ Ψ (x, t0) :=
    contDiffAt_fst.prodMk (hF_smooth.comp (x, t0) hφ_cd)
  have hF_diff : DifferentiableAt ℝ F p0 := hF_smooth.differentiableAt (by decide)
  have hφ_diff : DifferentiableAt ℝ φ (x, t0) := hφ_cd.differentiableAt (by decide)
  let DF := fderiv ℝ F p0
  let c : ℝ := DF θ0
  have hc_pos : 0 < c := by
    let g : ℝ → ℝ := fun t => F (o + t • θ0)
    have hg_deriv : HasDerivAt g c t0 := by
      have hline : HasDerivAt (fun t : ℝ => o + t • θ0) θ0 t0 := by
        simpa using (hasDerivAt_id t0).smul_const θ0 |>.const_add o
      exact hF_diff.hasFDerivAt.comp_hasDerivAt t0 hline
    have hslope : ∀ s ∈ Ioo (0 : ℝ) t0, (-F o) / t0 ≤ (g t0 - g (t0 - s)) / s := by
      intro s hs
      have h1 : o + (t0 - s) • θ0 = (s / t0) • o + (1 - s / t0) • p0 := by
        have h1' : (s / t0) • o + (1 - s / t0) • p0 = o + (t0 - s) • θ0 := by
          simp only [p0, smul_add, smul_smul (1 - s / t0) t0 θ0, ← add_assoc, ← add_smul,
            add_sub_cancel, one_smul]
          congr 1
          have ht0_ne : t0 ≠ 0 := ht0_pos.ne'
          have : (1 - s / t0) * t0 = t0 - s := by field_simp
          rw [this]
        exact h1'.symm
      have ha : 0 ≤ s / t0 := div_nonneg hs.1.le ht0_pos.le
      have hb : 0 ≤ 1 - s / t0 := sub_nonneg.2 ((div_le_one ht0_pos).2 hs.2.le)
      have hle := hconv.2 (mem_univ o) (mem_univ p0) ha hb (add_sub_cancel _ _)
      rw [← h1] at hle
      change g (t0 - s) ≤ (s / t0) * F o + (1 - s / t0) * g t0 at hle
      have hgt0 : g t0 = 0 := ht0_eq
      rw [hgt0, mul_zero, add_zero] at hle
      rw [hgt0, zero_sub, div_le_div_iff₀ ht0_pos hs.1]
      have ht0_ne : t0 ≠ 0 := ht0_pos.ne'
      have hmul : g (t0 - s) * t0 ≤ s * F o := by
        have h := mul_le_mul_of_nonneg_right hle ht0_pos.le
        have : s / t0 * F o * t0 = s * F o := by field_simp
        linarith
      linarith
    have htend : Tendsto (fun s : ℝ => (g t0 - g (t0 - s)) / s) (𝓝[>] 0) (𝓝 c) := by
      have h1 := hasDerivAt_iff_tendsto_slope.1 hg_deriv
      have h2 : Tendsto (fun s : ℝ => t0 - s) (𝓝[>] (0 : ℝ)) (𝓝[≠] t0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · exact ((continuous_const.sub continuous_id).tendsto' 0 t0 (by simp [t0])).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs
          intro heq
          simp only [mem_singleton_iff] at heq
          have : s = 0 := by linarith
          exact (ne_of_gt hs) this
      have h3 := h1.comp h2
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [Function.comp_def, slope_def_field, sub_sub_cancel_left]
      have hs0 : s ≠ 0 := ne_of_gt hs
      field_simp
      ring
    have hge : (-F o) / t0 ≤ c :=
      ge_of_tendsto htend (eventually_of_mem (Ioo_mem_nhdsGT ht0_pos) hslope)
    have hpos : 0 < (-F o) / t0 := div_pos (neg_pos.2 ho) ht0_pos
    linarith
  let L : Space →L[ℝ] ℝ := (fderiv ℝ (fun y : Space => F (φ (y, t0))) x)
  have hΨ_fderiv : HasFDerivAt Ψ
      (ContinuousLinearMap.fst ℝ Space ℝ |>.prod
        (L.comp (ContinuousLinearMap.fst ℝ Space ℝ) + c • ContinuousLinearMap.snd ℝ Space ℝ))
      (x, t0) := by
    have h1 : HasFDerivAt (fun z : Space × ℝ => z.1) (ContinuousLinearMap.fst ℝ Space ℝ) (x, t0) :=
      hasFDerivAt_fst
    have h2 : HasFDerivAt (fun z : Space × ℝ => F (φ z))
        (L.comp (ContinuousLinearMap.fst ℝ Space ℝ) + c • ContinuousLinearMap.snd ℝ Space ℝ) (x, t0) := by
      have hcomp := (hF_diff.hasFDerivAt.comp (x, t0) hφ_diff.hasFDerivAt)
      have hEq : DF.comp (fderiv ℝ φ (x, t0)) =
          L.comp (ContinuousLinearMap.fst ℝ Space ℝ) + c • ContinuousLinearMap.snd ℝ Space ℝ := by
        refine ContinuousLinearMap.ext fun v => ?_
        have hv : v = (v.1, 0) + (0, v.2) := by ext <;> simp
        conv_lhs => rw [hv]
        rw [map_add]
        have hpart1 : (DF.comp (fderiv ℝ φ (x, t0))) (v.1, 0) = L v.1 := by
          have hslice : HasFDerivAt (fun y : Space => F (φ (y, t0)))
              ((DF.comp (fderiv ℝ φ (x, t0))).comp (ContinuousLinearMap.inl ℝ Space ℝ)) x := by
            have hinl : HasFDerivAt (fun y : Space => (y, t0)) (ContinuousLinearMap.inl ℝ Space ℝ) x :=
              (hasFDerivAt_id x).prodMk (hasFDerivAt_const t0 x)
            exact hcomp.comp x hinl
          have heqL : L = (DF.comp (fderiv ℝ φ (x, t0))).comp (ContinuousLinearMap.inl ℝ Space ℝ) :=
            hslice.fderiv
          rw [heqL]
          rfl
        have hpart2 : (DF.comp (fderiv ℝ φ (x, t0))) (0, v.2) = c * v.2 := by
          have hslice : HasFDerivAt (fun t : ℝ => F (φ (x, t)))
              ((DF.comp (fderiv ℝ φ (x, t0))).comp (ContinuousLinearMap.inr ℝ Space ℝ)) t0 := by
            have hinr : HasFDerivAt (fun t : ℝ => (x, t)) (ContinuousLinearMap.inr ℝ Space ℝ) t0 :=
              (hasFDerivAt_const x t0).prodMk (hasFDerivAt_id t0)
            exact hcomp.comp t0 hinr
          have hline : HasDerivAt (fun t : ℝ => o + t • θ0) θ0 t0 := by
            simpa using (hasDerivAt_id t0).smul_const θ0 |>.const_add o
          have hderiv : HasDerivAt (fun t : ℝ => F (φ (x, t))) c t0 :=
            hF_diff.hasFDerivAt.comp_hasDerivAt t0 hline
          have heq1 : (DF.comp (fderiv ℝ φ (x, t0))) (0, 1) = c :=
            hslice.hasDerivAt.unique hderiv
          have hv2 : ((0 : Space), v.2) = v.2 • ((0 : Space), (1 : ℝ)) := by ext <;> simp
          rw [hv2, map_smul, smul_eq_mul, heq1, mul_comm]
        simp only [hpart1, hpart2, add_apply, comp_apply, coe_fst', coe_snd', smul_apply,
          smul_eq_mul]
      rw [← hEq]
      exact hcomp
    exact h1.prodMk h2
  let A : (Space × ℝ) ≃L[ℝ] (Space × ℝ) :=
    { toFun := fun v => (v.1, L v.1 + c * v.2)
      invFun := fun w => (w.1, c⁻¹ * (w.2 - L w.1))
      map_add' := fun u v => by ext <;> simp [mul_add]; ring
      map_smul' := fun r v => by ext <;> simp [mul_add]; ring
      left_inv := fun v => by ext <;> simp [hc_pos.ne']
      right_inv := fun w => by ext <;> simp [mul_inv_cancel_left₀ hc_pos.ne']
      continuous_toFun := continuous_fst.prodMk ((L.continuous.comp continuous_fst).add (continuous_const.mul continuous_snd))
      continuous_invFun := continuous_fst.prodMk (continuous_const.mul (continuous_snd.sub (L.continuous.comp continuous_fst))) }
  have hA_eq : (A : (Space × ℝ) →L[ℝ] (Space × ℝ)) =
      (ContinuousLinearMap.fst ℝ Space ℝ).prod
        (L.comp (ContinuousLinearMap.fst ℝ Space ℝ) + c • ContinuousLinearMap.snd ℝ Space ℝ) := by
    refine ContinuousLinearMap.ext fun v => ?_
    ext <;> simp [A]
  have hΨ_A : HasFDerivAt Ψ (A : (Space × ℝ) →L[ℝ] (Space × ℝ)) (x, t0) := hA_eq ▸ hΨ_fderiv
  have hΨ_strict : HasStrictFDerivAt Ψ (A : (Space × ℝ) →L[ℝ] (Space × ℝ)) (x, t0) :=
    hΨ_cd.hasStrictFDerivAt' hΨ_A (by simp)
  let gInv := hΨ_strict.localInverse Ψ A (x, t0)
  have hgInv_cd : ContDiffAt ℝ ∞ gInv (Ψ (x, t0)) :=
    hΨ_cd.to_localInverse hΨ_A (by simp)
  have hΨ0 : Ψ (x, t0) = (x, 0) := by
    ext
    · rfl
    · exact ht0_eq
  rw [hΨ0] at hgInv_cd
  have hright := hΨ_strict.eventually_right_inverse
  rw [hΨ0] at hright
  have hgInv_at : gInv (x, 0) = (x, t0) := by
    rw [← hΨ0]
    exact hΨ_strict.localInverse_apply_image
  have hslice_cd : ContDiffAt ℝ ∞ (fun y : Space => (gInv (y, (0 : ℝ))).2) x :=
    contDiffAt_snd.comp x (hgInv_cd.comp x (contDiffAt_id.prodMk contDiffAt_const))
  refine hslice_cd.congr_of_eventuallyEq ?_
  have hpre : ∀ᶠ y in 𝓝 x, Ψ (gInv (y, (0 : ℝ))) = (y, 0) :=
    (continuousAt_id.prodMk continuousAt_const).eventually hright
  have hpos_ev : ∀ᶠ y in 𝓝 x, 0 < (gInv (y, (0 : ℝ))).2 := by
    have h2 : ContinuousAt (fun y : Space => (gInv (y, (0 : ℝ))).2) x := hslice_cd.continuousAt
    exact h2.eventually (Ioi_mem_nhds (show 0 < (gInv (x, (0 : ℝ))).2 by rw [hgInv_at]; exact ht0_pos))
  have hne_ev : ∀ᶠ y in 𝓝 x, y ≠ 0 := isOpen_compl_singleton.mem_nhds hx
  filter_upwards [hpre, hpos_ev, hne_ev] with y hy_inv hy_pos hy_ne
  have hy1 : (gInv (y, (0 : ℝ))).1 = y := congrArg Prod.fst hy_inv
  have hy2 : F (φ (gInv (y, (0 : ℝ)))) = 0 := congrArg Prod.snd hy_inv
  have hy_eq : F (o + (gInv (y, (0 : ℝ))).2 • (‖y‖⁻¹ • y)) = 0 := by
    simpa [φ, hy1] using hy2
  exact radialDist_eq_of_root hconv hcont ho hR hbdd hy_ne hy_pos hy_eq
end OMA.RadialConvex
end
end
noncomputable section
open OMA.S_mo_495278 Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace NNReal
namespace OMA.Example
open CB RadialConvex
abbrev P := ℝ × ℝ
abbrev Form := Space →L[ℝ] Space →L[ℝ] ℝ
def U (w : P) := u w.1 w.2
lemma uc : Continuous U := u_continuous
lemma uz : U 0 = 0 := u_zero_zero
lemma us {w : P} (hw : w ≠ 0) : ContDiffAt ℝ ∞ U w := u_contDiffAt_of_ne_zero hw
def β (w : P) : ℝ := (max (1 - 2 * U w) (1/2))⁻¹
def B (w : P) : P := β w • w
lemma βc : Continuous β := by
  refine ((continuous_const.sub (continuous_const.mul uc)).max continuous_const).inv₀ ?_
  exact fun w => ne_of_gt ((by norm_num : (0:ℝ) < 1/2).trans_le (le_max_right ..))
lemma βz : β 0 = 1 := by norm_num [β, uz]
lemma βeq {w : P} (hw : U w < 1/4) : β w = (1 - 2 * U w)⁻¹ :=
  by rw [β, max_eq_left (by linarith)]
lemma Bc : Continuous B := βc.smul continuous_id
lemma Bz : B 0 = 0 := smul_zero _
lemma Bnear : ∀ ε > (0:ℝ), ∃ r > (0:ℝ), ∀ p : P, p ≠ 0 → ‖p‖ < r →
    ContDiffAt ℝ ∞ B p ∧ ‖fderiv ℝ B p - .id ℝ P‖ ≤ ε := by
  intro ε hε
  let g : ℝ → ℝ := fun t => (1 - 2 * t)⁻¹
  have hg : ContDiffAt ℝ 1 g (U 0) :=
    (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).inv (by simp [uz])
  obtain ⟨K, s, hs, hK⟩ := hg.exists_lipschitzOnWith
  obtain ⟨L, t, ht, hL⟩ := u_convexOn.locallyLipschitz (0 : P)
  have hu : ∀ᶠ w in 𝓝 (0 : P), U w < 1/4 :=
    uc.continuousAt.eventually (gt_mem_nhds (by norm_num [uz]))
  have hS : {w | U w < 1/4 ∧ U w ∈ s ∧ w ∈ t} ∈ 𝓝 (0 : P) :=
    hu.and ((uc.continuousAt.eventually hs).and ht)
  have hβ : LipschitzOnWith (K * L) β {w | U w < 1/4 ∧ U w ∈ s ∧ w ∈ t} := by
    intro v hv w hw
    rw [βeq hv.1, βeq hw.1, ENNReal.coe_mul, mul_assoc]
    exact (hK hv.2.1 hw.2.1).trans (mul_le_mul_of_nonneg_left (hL hv.2.2 hw.2.2) zero_le)
  have he : ∀ᶠ w in 𝓝 (0:P), |β w - 1| + ↑(K * L) * ‖w‖ < ε :=
    ((βc.sub continuous_const).abs.add (continuous_const.mul continuous_id.norm)).continuousAt.eventually
      (gt_mem_nhds (by simpa [βz] using hε))
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp (he.and (eventually_eventually_nhds.2 hS))
  refine ⟨r, hr, fun p hp hpr => ?_⟩
  obtain ⟨h1, h2⟩ := h p (mem_ball_zero_iff.2 hpr)
  have h3 := (mem_of_mem_nhds h2).1
  have hcd : ContDiffAt ℝ ∞ β p := by
    refine ((contDiffAt_const.sub (contDiffAt_const.mul (us hp))).inv
      (show (1:ℝ) - 2 * U p ≠ 0 by linarith)).congr_of_eventuallyEq ?_
    filter_upwards [h2] with w hw using βeq hw.1
  refine ⟨hcd.smul contDiffAt_id, ContinuousLinearMap.opNorm_le_bound _ hε.le fun v => ?_⟩
  have heq := (((hcd.differentiableAt (by simp)).hasFDerivAt).smul (hasFDerivAt_id (𝕜 := ℝ) p)).fderiv
  change ‖fderiv ℝ (β • id) p v - v‖ ≤ _
  rw [heq]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, id_eq]
  have hd := (fderiv ℝ β p).le_opNorm v
  have hk := norm_fderiv_le_of_lipschitzOn ℝ h2 hβ
  rw [show β p • v + fderiv ℝ β p v • p - v = (β p - 1) • v + fderiv ℝ β p v • p by module]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ |β p - 1| * ‖v‖ + ((K * L : ℝ≥0) * ‖v‖) * ‖p‖ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (hd.trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))) (norm_nonneg _))
    _ = (|β p - 1| + ↑(K * L) * ‖p‖) * ‖v‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1.le (norm_nonneg _)
def xy (x : Space) : P := (x 0, x 1)
def down (w : P) : Space := !₂[w.1,w.2,-1/2]
def gr (w : P) : Space := !₂[w.1,w.2,U w]
def Z (x : Space) : P := (-2 * x 2)⁻¹ • xy x
lemma down_ne (w : P) : down w ≠ 0 := by
  intro h
  have := congrArg (fun x : Space => x 2) h
  change (-1 / 2 : ℝ) = 0 at this
  norm_num at this
lemma down_lt (w : P) : down w 2 < 0 := by change (-1 / 2 : ℝ) < 0; norm_num
lemma zd (w : P) : Z (down w) = w := by change (-2 * (-1 / 2 : ℝ))⁻¹ • w = w; norm_num
lemma xygr (w : P) : xy (gr w) = w := by simp [gr, xy]
lemma grz : gr 0 = 0 := by ext i; fin_cases i <;> simp [gr, uz]
lemma grinj : Function.Injective gr := Function.LeftInverse.injective xygr
lemma Zsmul {x : Space} {t : ℝ} (ht : 0 < t) : Z (t • x) = Z x := by
  have hxy : xy (t • x) = t • xy x := by ext <;> simp [xy]
  rw [Z, hxy, PiLp.smul_apply, smul_eq_mul, show -2 * (t * x 2) = (-2 * x 2) * t by ring,
    mul_inv, smul_smul, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one, Z]
lemma downZ {x : Space} (h : x 2 < 0) : (-2 * x 2) • down (Z x) = x := by
  have hh := h.ne
  have hn : -2 * x 2 ≠ 0 := by linarith
  ext i
  fin_cases i <;> simp [Z, xy, down] <;> field_simp <;> ring
lemma downB {w : P} (hw : U w < 1/4) : (1 - 2 * U w) • down (B w) = gr w - interiorPt := by
  have hn : 1 - 2 * U w ≠ 0 := by linarith
  ext i
  fin_cases i <;> simp [B, βeq hw, gr, down, interiorPt] <;> field_simp <;> ring
lemma grc : Continuous gr := by
  apply (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (f := fun w : P => (gr w).ofLp)
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd
  · exact uc
lemma grs {w : P} (hw : w ≠ 0) : ContDiffAt ℝ ∞ gr w := by
  refine (contDiffAt_piLp 2).2 fun i => ?_
  fin_cases i
  · exact contDiffAt_fst
  · exact contDiffAt_snd
  · exact us hw
lemma coord (i : Fin 3) : ContDiff ℝ ∞ (fun x : Space => x i) := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff
lemma zs {x : Space} (hx : x 2 < 0) : ContDiffAt ℝ ∞ Z x :=
  ((contDiffAt_const.mul (coord 2).contDiffAt).inv (by change (-2:ℝ) * x 2 ≠ 0; linarith)).smul
    ((coord 0).contDiffAt.prodMk (coord 1).contDiffAt)
lemma o_neg : F_body interiorPt < 0 := by rw [F_body_interiorPt]; norm_num
lemma far : ∀ x : Space, 1 + ‖interiorPt‖ < ‖x - interiorPt‖ → 0 < F_body x := by
  intro x hx
  by_contra! h
  have hy := mem_closedBall_zero_iff.1 (K'_subset_closedBall (show x ∈ K' from h))
  linarith [norm_sub_le x interiorPt]
def rad (x : Space) := radialDist F_body interiorPt x
def R (x : Space) := interiorPt + rad x • (‖x‖⁻¹ • x)
lemma radpos {x : Space} (hx : x ≠ 0) : 0 < rad x :=
  (radialDist_spec F_body_convexOn F_body_continuous o_neg (by positivity) far hx).1
lemma Rmem {x : Space} (hx : x ≠ 0) : R x ∈ frontier K' := by
  rw [frontier_K'_eq]
  exact (radialDist_spec F_body_convexOn F_body_continuous o_neg (by positivity) far hx).2
lemma Rray {x : Space} (hx : x ≠ 0) : ∃ t : ℝ, 0 < t ∧ R x - interiorPt = t • x := by
  have := radpos hx
  have := norm_pos_iff.mpr hx
  exact ⟨rad x * ‖x‖⁻¹, by positivity, by rw [R, add_sub_cancel_left, smul_smul]⟩
lemma Req {x y : Space} (hx : x ≠ 0) (hy : y ∈ frontier K') {t : ℝ} (ht : 0 < t)
    (h : y - interiorPt = t • x) : R x = y := by
  have h1 : interiorPt + (t * ‖x‖) • (‖x‖⁻¹ • x) = y := by
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), mul_one, ← h]
    abel
  have h2 : rad x = t * ‖x‖ := by
    refine radialDist_eq_of_root F_body_convexOn F_body_continuous o_neg (by positivity) far hx
      (mul_pos ht (norm_pos_iff.2 hx)) ?_
    rwa [h1, ← show y ∈ frontier K' ↔ F_body y = 0 by rw [frontier_K'_eq]; rfl]
  rw [R, h2, h1]
lemma Rsmul {x : Space} (hx : x ≠ 0) {t : ℝ} (ht : 0 < t) : R (t • x) = R x := by
  obtain ⟨s, hs, he⟩ := Rray hx
  exact Req (smul_ne_zero ht.ne' hx) (Rmem hx) (div_pos hs ht)
    (by rw [smul_smul, div_mul_cancel₀ _ ht.ne', he])
lemma Rs {x : Space} (hx : x ≠ 0) (hr : R x ≠ 0) : ContDiffAt ℝ ∞ R x := by
  have hd : ContDiffAt ℝ ∞ rad x := contDiffAt_radialDist F_body_convexOn F_body_continuous o_neg
    (by positivity) far hx (F_body_contDiffAt_frontier (Rmem hx) hr)
  exact contDiffAt_const.add (hd.smul (((contDiffAt_id.norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).smul contDiffAt_id))
lemma graphRadius : ∃ r > (0:ℝ), ∀ w : P, ‖w‖ ≤ r → gr w ∈ frontier K' ∧ U w < 1/4 ∧ ‖B w‖ ≤ 3/2 * ‖w‖ := by
  have h1 : ∀ᶠ w in 𝓝 (0 : P), gr w ∈ ball (0 : Space) (1/4) :=
    grc.continuousAt.eventually (by rw [grz]; exact ball_mem_nhds _ (by norm_num))
  have h2 : ∀ᶠ w in 𝓝 (0 : P), U w < 1/4 := uc.continuousAt.eventually (gt_mem_nhds (by norm_num [uz]))
  have h3 : ∀ᶠ w in 𝓝 (0 : P), ‖β w‖ < 3/2 :=
    βc.norm.continuousAt.eventually (gt_mem_nhds (by norm_num [βz]))
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.mp (h1.and (h2.and h3))
  refine ⟨r/2, by positivity, fun w hw => ?_⟩
  obtain ⟨hw1, hw2, hw3⟩ := h w (mem_ball_zero_iff.2 (by linarith : ‖w‖ < r))
  refine ⟨?_, hw2, by rw [B, norm_smul]; exact mul_le_mul_of_nonneg_right hw3.le (norm_nonneg _)⟩
  have h4 : gr w ∈ frontier K' ∩ ball (0 : Space) (1/4) := by
    rw [frontier_K'_inter_ball]
    exact ⟨hw1, by simp [gr, U]⟩
  exact h4.1
end OMA.Example
end

noncomputable section
open Set Real Filter Topology MeasureTheory
open scoped ContDiff
namespace OMA.TwoScale
abbrev E3 := (ℝ × ℝ) × ℝ
def TS (N : ℕ) (f : E3 → ℝ) : Prop :=
  (∃ a : E3 → ℝ, ContDiff ℝ ∞ a ∧ ∀ w : E3, |w.1.2| < 2 * w.1.1 ^ 4 →
    f w = w.1.1 ^ N * a ((w.1.1, w.1.2 / w.1.1 ^ 4), w.2)) ∧
  ∀ σ : ℝ, σ * σ = 1 → ∃ p : E3 → ℝ, ContDiff ℝ ∞ p ∧ ∀ w : E3, w.1.1 ^ 4 < σ * w.1.2 → f w = p w
variable {N M : ℕ} {f g : E3 → ℝ}
lemma cx : ContDiff ℝ ∞ (fun w : E3 => w.1.1) := contDiff_fst.fst
lemma cy : ContDiff ℝ ∞ (fun w : E3 => w.1.2) := contDiff_fst.snd
lemma TS.add (hf : TS N f) (hg : TS N g) : TS N (fun w => f w + g w) := by
  obtain ⟨⟨a, ha, h1⟩, h2⟩ := hf
  obtain ⟨⟨b, hb, h3⟩, h4⟩ := hg
  refine ⟨⟨_, ha.add hb, fun w hw => by simp only [h1 w hw, h3 w hw, mul_add]⟩, fun σ hσ => ?_⟩
  obtain ⟨p, hp, h5⟩ := h2 σ hσ
  obtain ⟨q, hq, h6⟩ := h4 σ hσ
  exact ⟨_, hp.add hq, fun w hw => by simp only [h5 w hw, h6 w hw]⟩
lemma TS.mul (hf : TS N f) (hg : TS M g) : TS (N + M) (fun w => f w * g w) := by
  obtain ⟨⟨a, ha, h1⟩, h2⟩ := hf
  obtain ⟨⟨b, hb, h3⟩, h4⟩ := hg
  refine ⟨⟨_, ha.mul hb, fun w hw => by simp only [h1 w hw, h3 w hw]; ring⟩, fun σ hσ => ?_⟩
  obtain ⟨p, hp, h5⟩ := h2 σ hσ
  obtain ⟨q, hq, h6⟩ := h4 σ hσ
  exact ⟨_, hp.mul hq, fun w hw => by simp only [h5 w hw, h6 w hw]⟩
lemma TS.mono (hf : TS N f) (h : M ≤ N) : TS M f := by
  obtain ⟨⟨a, ha, h1⟩, h2⟩ := hf
  refine ⟨⟨_, (cx.pow (N - M)).mul ha, fun w hw => ?_⟩, h2⟩
  rw [h1 w hw, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' h]
lemma TS.smooth (hf : ContDiff ℝ ∞ f) : TS 0 f :=
  ⟨⟨fun w => f ((w.1.1, w.1.1 ^ 4 * w.1.2), w.2),
    hf.comp ((cx.prodMk ((cx.pow 4).mul cy)).prodMk contDiff_snd), fun w hw => by
      have : w.1.1 ^ 4 ≠ 0 := by intro h; rw [h] at hw; linarith [abs_nonneg w.1.2]
      simp [mul_div_cancel₀, this]⟩, fun _ _ => ⟨f, hf, fun _ _ => rfl⟩⟩
lemma TS.const (c : ℝ) : TS 0 (fun _ => c) := .smooth contDiff_const
lemma TS.smul (c : ℝ) (hf : TS N f) : TS N (fun w => c * f w) := by
  simpa using (TS.const c).mul hf
lemma TS.neg (hf : TS N f) : TS N (fun w => -f w) := by simpa using hf.smul (-1)
lemma TS.sub (hf : TS N f) (hg : TS N g) : TS N (fun w => f w - g w) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg
lemma TS.comp0 {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hf : TS N f) : TS 0 (fun w => φ (f w)) := by
  obtain ⟨⟨a, ha, h1⟩, h2⟩ := hf
  refine ⟨⟨_, hφ.comp ((cx.pow N).mul ha), fun w hw => by simp [h1 w hw]⟩, fun σ hσ => ?_⟩
  obtain ⟨p, hp, h5⟩ := h2 σ hσ
  exact ⟨_, hφ.comp hp, fun w hw => by simp [h5 w hw]⟩
lemma cdi {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H] (n : ℕ) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {G : H × ℝ → E},
    ContDiff ℝ ∞ G → ContDiff ℝ n (fun w => ∫ t in (0 : ℝ)..1, G (w, t)) := by
  induction n with
  | zero =>
    intro E _ _ _ G hG
    exact contDiff_zero.2 (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun w t => G (w, t)) (by exact hG.continuous) 0 1)
  | succ n ih =>
    intro E _ _ _ G hG
    have hD : ContDiff ℝ ∞ (fun q : H × ℝ => (fderiv ℝ G q).comp (ContinuousLinearMap.inl ℝ H ℝ)) :=
      (hG.fderiv_right (m := ∞) le_rfl).clm_comp contDiff_const
    refine (contDiff_succ_iff_hasFDerivAt (n := n)).2 ⟨_, ih hD, fun w => ?_⟩
    obtain ⟨C, hC⟩ := ((isCompact_closedBall w 1).prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Metric.closedBall w 1 ×ˢ Icc (0 : ℝ) 1) hD.continuous.continuousOn
    have hc : ∀ v, Continuous fun t : ℝ => G (v, t) := fun v => hG.continuous.comp (by continuity)
    refine (intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => C)
      (F := fun v t => G (v, t)) (F' := fun v t => (fderiv ℝ G (v, t)).comp (ContinuousLinearMap.inl ℝ H ℝ))
      (Metric.ball_mem_nhds w one_pos) (.of_forall fun v => (hc v).aestronglyMeasurable)
      ((hc w).intervalIntegrable _ _)
      (hD.continuous.comp (by continuity : Continuous fun t : ℝ => (w, t))).aestronglyMeasurable
      (.of_forall fun t ht v hv => hC (v, t) ⟨Metric.ball_subset_closedBall hv, ?_⟩)
      intervalIntegrable_const (.of_forall fun t _ v _ => ?_))
    · rw [uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩
    · exact (hG.differentiable (by simp) (v, t)).hasFDerivAt.comp v (hasFDerivAt_prodMk_left v t)
lemma cdi' {G : E3 × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun w => ∫ t in (0 : ℝ)..1, G (w, t)) := contDiff_infty.2 fun n => cdi n hG
def I (f : E3 → ℝ) (w : E3) : ℝ := ∫ t in (0 : ℝ)..w.1.2, f ((w.1.1, t), w.2)
lemma cI (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (I f) := by
  have h : I f = fun w => w.1.2 * ∫ t in (0 : ℝ)..1, f ((w.1.1, w.1.2 * t), w.2) := by
    ext w
    simpa [I] using (intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
      (f := fun t => f ((w.1.1, t), w.2)) w.1.2).symm
  rw [h]
  exact cy.mul (cdi' (G := fun q => f ((q.1.1.1, q.1.1.2 * q.2), q.1.2)) (hf.comp
    ((((cx.comp contDiff_fst).prodMk ((cy.comp contDiff_fst).mul contDiff_snd))).prodMk
      (contDiff_snd.comp contDiff_fst))))
lemma hadamard {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ ∀ z, φ z = φ 0 + z * ψ z := by
  have hd : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.1 hφ).2
  refine ⟨fun z => ∫ t in (0 : ℝ)..1, deriv φ (z * t),
    contDiff_infty.2 fun n => cdi n (G := fun q : ℝ × ℝ => deriv φ (q.1 * q.2))
      (hd.comp (contDiff_fst.mul contDiff_snd)), fun z => ?_⟩
  rw [intervalIntegral.mul_integral_comp_mul_left, mul_zero, mul_one,
    intervalIntegral.integral_deriv_eq_sub (fun t _ => hφ.differentiable (by simp) t)
      (hd.continuous.intervalIntegrable _ _)]
  ring
lemma TS.comp {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (h0 : φ 0 = 0) (hf : TS N f) :
    TS N (fun w => φ (f w)) := by
  obtain ⟨ψ, hψ, h⟩ := hadamard hφ
  have : (fun w => φ (f w)) = fun w => f w * ψ (f w) := by ext w; rw [h, h0, zero_add]
  rw [this]; exact hf.mul (hf.comp0 hψ)
lemma pos_of {w : E3} (hw : |w.1.2| < 2 * w.1.1 ^ 4) : 0 < w.1.1 ^ 4 := by
  linarith [abs_nonneg w.1.2]
lemma inner_I {a : E3 → ℝ} (h1 : ∀ w : E3, |w.1.2| < 2 * w.1.1 ^ 4 →
    f w = w.1.1 ^ N * a ((w.1.1, w.1.2 / w.1.1 ^ 4), w.2)) (w : E3) (hw : |w.1.2| < 2 * w.1.1 ^ 4) :
    I f w = w.1.1 ^ (N + 4) * I a ((w.1.1, w.1.2 / w.1.1 ^ 4), w.2) := by
  have h := pos_of hw
  have h2 : I f w = ∫ t in (0 : ℝ)..w.1.2, w.1.1 ^ N * a ((w.1.1, t / w.1.1 ^ 4), w.2) := by
    refine intervalIntegral.integral_congr fun t ht => h1 ((w.1.1, t), w.2) ?_
    have := abs_sub_left_of_mem_uIcc ht
    simp only [sub_zero] at this
    exact this.trans_lt hw
  rw [h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun t => a ((w.1.1, t), w.2)) h.ne']
  simp [I, pow_add, mul_assoc]
lemma TS.I (hf : TS N f) : TS (N + 4) (I f) := by
  obtain ⟨⟨a, ha, h1⟩, h2⟩ := hf
  refine ⟨⟨_, cI ha, inner_I h1⟩, fun σ hσ => ?_⟩
  obtain ⟨p, hp, h5⟩ := h2 σ hσ
  have hs : |σ| = 1 := by nlinarith [abs_mul_abs_self σ, abs_nonneg σ]
  let c : E3 → E3 := fun w => ((w.1.1, σ * (3 / 2 * w.1.1 ^ 4)), w.2)
  have hc : ContDiff ℝ ∞ c := (cx.prodMk (contDiff_const.mul
    (contDiff_const.mul (cx.pow 4)))).prodMk contDiff_snd
  have hd : ContDiff ℝ ∞ (fun w : E3 => (((w.1.1, σ * (3 / 2)), w.2) : E3)) :=
    (cx.prodMk contDiff_const).prodMk contDiff_snd
  refine ⟨fun w => w.1.1 ^ (N + 4) * TwoScale.I a ((w.1.1, σ * (3 / 2)), w.2) +
    (TwoScale.I p w - TwoScale.I p (c w)),
    ((cx.pow _).mul ((cI ha).comp hd)).add ((cI hp).sub ((cI hp).comp hc)), fun w hw => ?_⟩
  have key : ∀ t ∈ uIcc (σ * (3 / 2 * w.1.1 ^ 4)) w.1.2, w.1.1 ≠ 0 ∨ t ≠ 0 → w.1.1 ^ 4 < σ * t := by
    intro t ht h0
    have h3 : 0 ≤ w.1.1 ^ 4 := by positivity
    have h4 : 0 < w.1.1 ^ 4 ∨ t ≠ 0 := h0.imp_left fun h => by positivity
    rcases mul_self_eq_one_iff.1 hσ with rfl | rfl <;> rcases mem_uIcc.1 ht with h | h <;>
      rcases h4 with h4 | h4 <;> first | linarith | (rcases lt_or_gt_of_ne h4 with h4 | h4 <;> linarith)
  have hp1 : ∀ u v : ℝ, IntervalIntegrable (fun t => p ((w.1.1, t), w.2)) volume u v := fun u v =>
    (hp.continuous.comp (by continuity : Continuous fun t : ℝ => (((w.1.1, t), w.2) : E3))).intervalIntegrable _ _
  have hae : ∀ᵐ t : ℝ, t ∈ uIoc (σ * (3 / 2 * w.1.1 ^ 4)) w.1.2 →
      f ((w.1.1, t), w.2) = p ((w.1.1, t), w.2) := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t h0 ht
    exact h5 ((w.1.1, t), w.2) (key t (uIoc_subset_uIcc ht) (.inr h0))
  have e1 : ∫ t in (σ * (3 / 2 * w.1.1 ^ 4))..w.1.2, f ((w.1.1, t), w.2) =
      TwoScale.I p w - TwoScale.I p (c w) := by
    rw [intervalIntegral.integral_congr_ae hae]
    exact (intervalIntegral.integral_interval_sub_left (hp1 _ _) (hp1 _ _)).symm
  have hi2 : IntervalIntegrable (fun t => f ((w.1.1, t), w.2)) volume (σ * (3 / 2 * w.1.1 ^ 4)) w.1.2 :=
    (hp1 _ _).congr_ae (((ae_restrict_iff' measurableSet_uIoc).2 hae).mono fun _ h => h.symm)
  simp only
  rw [← e1]
  by_cases hx : w.1.1 = 0
  · simp [TwoScale.I, hx]
  have hx4 : 0 < w.1.1 ^ 4 := by positivity
  have hcw : |(c w).1.2| < 2 * (c w).1.1 ^ 4 := by
    simp only [c, abs_mul, hs, abs_of_pos hx4]; norm_num; linarith
  have e2 := inner_I h1 (c w) hcw
  have e3 : σ * (3 / 2 * w.1.1 ^ 4) / w.1.1 ^ 4 = σ * (3 / 2) := by field_simp
  simp only [c, e3] at e2
  rw [← e2]
  refine (intervalIntegral.integral_add_adjacent_intervals ?_ hi2).symm
  refine IntervalIntegrable.congr (f := fun t => w.1.1 ^ N * a ((w.1.1, t / w.1.1 ^ 4), w.2)) ?_
    ((ha.continuous.comp (by continuity : Continuous fun t : ℝ =>
      (((w.1.1, t / w.1.1 ^ 4), w.2) : E3))).const_mul _ |>.intervalIntegrable _ _)
  intro t ht
  have := abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc ht)
  simp only [sub_zero] at this
  exact (h1 ((w.1.1, t), w.2) (this.trans_lt hcw)).symm
lemma fd (hf : ContDiff ℝ ∞ f) (v : E3) : ContDiff ℝ ∞ (fun w => fderiv ℝ f w v) :=
  (hf.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
lemma TS.fderiv {j : ℕ} (v : E3) (V : E3 → E3) (hV : ContDiff ℝ ∞ V)
    (h : ∀ x s e, x ≠ 0 → V ((x, s), e) =
      x ^ (j + 1) • ((v.1.1, v.1.2 / x ^ 4 - 4 * s * v.1.1 / x), v.2))
    (hf : TS (N + (j + 1)) f) : TS N (fun w => fderiv ℝ f w v) := by
  obtain ⟨⟨a, ha, h1⟩, h2⟩ := hf
  constructor
  · refine ⟨fun q => _root_.fderiv ℝ a q (V q) + (N + j + 1) * q.1.1 ^ j * v.1.1 * a q,
      ((ha.fderiv_right (m := ∞) le_rfl).clm_apply hV).add
        (((contDiff_const.mul (cx.pow j)).mul contDiff_const).mul ha), fun w hw => ?_⟩
    have hx : w.1.1 ≠ 0 := by intro h; have := pos_of hw; simp [h] at this
    have he : f =ᶠ[𝓝 w] fun w => w.1.1 ^ (N + (j + 1)) * a ((w.1.1, w.1.2 * (w.1.1 ^ 4)⁻¹), w.2) := by
      filter_upwards [(isOpen_lt (cy.continuous.abs) (continuous_const.mul
        (cx.continuous.pow 4))).mem_nhds hw] with z hz using h1 z hz
    simp only [he.fderiv_eq]
    have dx := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt (x := w)
    have dy := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt (x := w)
    have dq := (dx.prodMk (dy.mul (((hasDerivAt_pow 4 w.1.1).inv (pow_ne_zero 4 hx)).comp_hasFDerivAt w
      dx))).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := w))
    have da := (ha.differentiable (by simp) ((w.1.1, w.1.2 * (w.1.1 ^ 4)⁻¹), w.2)).hasFDerivAt.comp w dq
    refine (congrArg (· v) ((dx.pow (N + (j + 1))).mul da).fderiv).trans ?_
    simp only [h _ _ _ hx, map_smul, ← div_eq_mul_inv]
    have hu : ∀ u u' : E3, u = u' → _root_.fderiv ℝ a ((w.1.1, w.1.2 / w.1.1 ^ 4), w.2) u =
      _root_.fderiv ℝ a ((w.1.1, w.1.2 / w.1.1 ^ 4), w.2) u' := fun _ _ h => h ▸ rfl
    simp only [_root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, ContinuousLinearMap.prod_apply]
    rw [hu _ ((v.1.1, v.1.2 / w.1.1 ^ 4 - 4 * (w.1.2 / w.1.1 ^ 4) * v.1.1 / w.1.1), v.2)]
    · simp; ring_nf
    · simp; field_simp; ring
  · intro σ hσ
    obtain ⟨p, hp, h5⟩ := h2 σ hσ
    refine ⟨_, fd hp v, fun w hw => ?_⟩
    have he : f =ᶠ[𝓝 w] p := by
      filter_upwards [(isOpen_lt (cx.continuous.pow 4) (continuous_const.mul
        cy.continuous)).mem_nhds hw] with z hz using h5 z hz
    simp only [he.fderiv_eq]
def dX (f : E3 → ℝ) (w : E3) : ℝ := fderiv ℝ f w ((1, 0), 0)
def dY (f : E3 → ℝ) (w : E3) : ℝ := fderiv ℝ f w ((0, 1), 0)
lemma TS.dX (hf : TS (N + 1) f) : TS N (dX f) :=
  hf.fderiv (j := 0) _ (fun q => ((q.1.1, -4 * q.1.2), 0)) ((cx.prodMk (contDiff_const.mul cy)).prodMk
    contDiff_const) fun x s e hx => by simp; field_simp
lemma TS.dY (hf : TS (N + 4) f) : TS N (dY f) :=
  hf.fderiv (j := 3) _ (fun _ => ((0, 1), 0)) contDiff_const fun x s e hx => by simp; field_simp
lemma TS.dv (hf : TS (N + 4) f) (v : E3) : TS N (fun w => _root_.fderiv ℝ f w v) :=
  hf.fderiv (j := 3) v (fun q => ((q.1.1 ^ 4 * v.1.1, v.1.2 - 4 * q.1.2 * q.1.1 ^ 3 * v.1.1), q.1.1 ^ 4 * v.2))
    ((((cx.pow 4).mul contDiff_const).prodMk (contDiff_const.sub (((contDiff_const.mul cy).mul
      (cx.pow 3)).mul contDiff_const))).prodMk ((cx.pow 4).mul contDiff_const))
    fun x s e hx => by simp; field_simp
lemma TS.flat (k : ℕ) : ∀ {N : ℕ} {f : E3 → ℝ}, TS N f → 4 * k < N → ∀ {σ : ℝ}, σ * σ = 1 →
    ∀ {p : E3 → ℝ}, ContDiff ℝ ∞ p → (∀ w : E3, w.1.1 ^ 4 < σ * w.1.2 → f w = p w) →
    ∀ e, iteratedFDeriv ℝ k p ((0, 0), e) = 0 := by
  induction k with
  | zero =>
    intro N f hf hN σ hσ p hp h5 e
    obtain ⟨⟨a, ha, h1⟩, -⟩ := hf
    have hs : |σ| = 1 := by nlinarith [abs_mul_abs_self σ, abs_nonneg σ]
    have h : (fun x : ℝ => p ((x, σ * (3 / 2 * x ^ 4)), e)) = fun x => x ^ N * a ((x, σ * (3 / 2)), e) := by
      refine Continuous.ext_on (dense_compl_singleton (0 : ℝ)) (hp.continuous.comp (by continuity))
        ((continuous_id.pow N).mul (ha.continuous.comp (by continuity))) fun x hx => ?_
      have hx0 : x ≠ 0 := hx
      have hx4 : 0 < x ^ 4 := by positivity
      have e3 : σ * (3 / 2 * x ^ 4) / x ^ 4 = σ * (3 / 2) := by field_simp
      have e4 := h1 ((x, σ * (3 / 2 * x ^ 4)), e) (by
        simp only [abs_mul, hs, abs_of_pos hx4]; norm_num; linarith)
      simp only [e3] at e4
      simp only [← e4]
      exact (h5 _ (by simp only; nlinarith)).symm
    ext v
    have h0 := congrFun h 0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_pow (show N ≠ 0 by omega), zero_mul] at h0
    simp [h0]
  | succ k ih =>
    intro N f hf hN σ hσ p hp h5 e
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 4 := ⟨N - 4, by omega⟩
    ext v
    rw [iteratedFDeriv_succ_apply_right, ← iteratedFDeriv_clm_apply_const_apply (n := ∞)
      (hp.fderiv_right le_rfl) (by exact_mod_cast le_top),
      ih (hf.dv (v (Fin.last k))) (by omega) hσ (fd hp _) (fun w hw => ?_) e]
    · rfl
    · have he : f =ᶠ[𝓝 w] p := by
        filter_upwards [(isOpen_lt (cx.continuous.pow 4) (continuous_const.mul
          cy.continuous)).mem_nhds hw] with z hz using h5 z hz
      simp only [he.fderiv_eq]
lemma TS.congr (hf : TS N f) (h : ∀ w : E3, w.1 ≠ 0 → g w = f w) : TS N g := by
  obtain ⟨⟨a, ha, h1⟩, h2⟩ := hf
  refine ⟨⟨a, ha, fun w hw => (h w fun h0 => ?_).trans (h1 w hw)⟩, fun σ hσ => ?_⟩
  · have := pos_of hw; simp [h0] at this
  · obtain ⟨p, hp, h5⟩ := h2 σ hσ
    refine ⟨p, hp, fun w hw => (h w fun h0 => ?_).trans (h5 w hw)⟩
    simp [h0] at hw
lemma pow_flat (k : ℕ) : ∀ {n : ℕ} {a : E3 → ℝ}, k < n → ContDiff ℝ ∞ a → ∀ w : E3, w.1.1 = 0 →
    iteratedFDeriv ℝ k (fun w => w.1.1 ^ n * a w) w = 0 := by
  induction k with
  | zero =>
    intro n a hn _ w hw
    ext v; simp [hw, show n ≠ 0 by omega]
  | succ k ih =>
    intro n a hn ha w hw
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    ext v
    have hs := (cx.pow (n + 1)).mul ha
    have he : (fun z => fderiv ℝ (fun w : E3 => w.1.1 ^ (n + 1) * a w) z (v (Fin.last k))) = fun z =>
        z.1.1 ^ n * ((n + 1) * (v (Fin.last k)).1.1 * a z + z.1.1 * fderiv ℝ a z (v (Fin.last k))) := by
      ext z
      have dx := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt (x := z)
      refine (congrArg (· (v (Fin.last k))) ((dx.pow (n + 1)).mul
        (ha.differentiable (by simp) z).hasFDerivAt).fderiv).trans ?_
      simp; ring
    rw [iteratedFDeriv_succ_apply_right, ← iteratedFDeriv_clm_apply_const_apply (n := ∞)
      (hs.fderiv_right le_rfl) (by exact_mod_cast le_top), he, ih (by omega)
      ((contDiff_const.mul ha).add (cx.mul (fd ha _))) w hw]
    rfl
lemma taylor_bd (P : E3 →L[ℝ] E3) (hP : ∀ w, P (P w) = P w) (hP' : ∀ w, ‖w - P w‖ ≤ ‖w‖)
    (hf : ContDiff ℝ ∞ f) {K : ℕ} (h0 : ∀ k < K, ∀ w, iteratedFDeriv ℝ k f (w - P w) = 0) (R : ℝ) (i : ℕ) :
    i ≤ K → ∃ C, 0 ≤ C ∧ ∀ w, ‖w‖ ≤ R → ‖iteratedFDeriv ℝ (K - i) f w‖ ≤ C * ‖P w‖ ^ i := by
  induction i with
  | zero =>
    intro _
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3) R).exists_bound_of_continuousOn
      (hf.continuous_iteratedFDeriv (m := K) (by exact_mod_cast le_top)).continuousOn
    exact ⟨max C 0, le_max_right _ _, fun w hw => by
      simpa using (hC w (by simpa using hw)).trans (le_max_left C 0)⟩
  | succ i ih =>
    intro hi
    obtain ⟨C, hC, h⟩ := ih (by omega)
    refine ⟨C, hC, fun w hw => ?_⟩
    have hj : K - i = (K - (i + 1)) + 1 := by omega
    have := (((convex_closedBall (0 : E3) R).inter ((convex_closedBall (0 : E3) ‖P w‖).linear_preimage
      P.toLinearMap))).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := iteratedFDeriv ℝ (K - (i + 1)) f) (C := C * ‖P w‖ ^ i) (x := w - P w) (y := w)
      (fun z _ => (hf.differentiable_iteratedFDeriv (m := (K - (i + 1) : ℕ))
        (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top _))) z)
      (fun z hz => by
        rw [norm_fderiv_iteratedFDeriv, ← hj]
        refine (h z (by simpa using hz.1)).trans ?_
        have : ‖P z‖ ≤ ‖P w‖ := by simpa using hz.2
        gcongr)
      ⟨by simpa using (hP' w).trans hw, by simp [hP]⟩ ⟨by simpa using hw, by simp⟩
    rw [h0 _ (by omega), sub_zero, sub_sub_cancel] at this
    rwa [pow_succ, ← mul_assoc]
lemma term_bd (P : E3 →L[ℝ] E3) (hP : ∀ w, P (P w) = P w) (hP' : ∀ w, ‖w - P w‖ ≤ ‖w‖)
    (hf : ContDiff ℝ ∞ f) {K : ℕ} (h0 : ∀ k < K, ∀ w, iteratedFDeriv ℝ k f (w - P w) = 0)
    (hg : ContDiff ℝ ∞ g) (hb : ∀ i, ∃ B, ∀ w, ‖iteratedFDeriv ℝ i g w‖ ≤ B)
    (hs : ∀ w, 1 < ‖P w‖ → g w = 0) (R : ℝ) {m : ℕ} (hm : m < K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ μ : ℝ in atTop, ∀ w, ‖w‖ ≤ R → ‖iteratedFDeriv ℝ m (fun w => g (μ • w) * f w) w‖ ≤ ε := by
  choose B hB using hb
  have hc := fun i => taylor_bd P hP hP' hf h0 R (K - (m - i)) (by omega)
  choose C hC0 hC using hc
  let S := ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * B i * C i
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (S / ε)] with μ h1 h2 w hw
  have hμ : 0 < μ := by linarith
  have hgμ : ContDiff ℝ ∞ (fun w : E3 => g (μ • w)) := hg.comp (contDiff_id.const_smul μ)
  by_cases hw1 : 1 < ‖P (μ • w)‖
  · have : (fun w => g (μ • w) * f w) =ᶠ[𝓝 w] fun _ => 0 := by
      have ho : IsOpen {z : E3 | 1 < ‖P (μ • z)‖} :=
        isOpen_lt continuous_const (P.continuous.comp (continuous_const_smul μ)).norm
      filter_upwards [ho.mem_nhds hw1] with z hz
      rw [hs _ hz, zero_mul]
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ this m).eq_of_nhds]
    simp [hε.le]
  · have h3 : ‖P w‖ ≤ μ⁻¹ := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg hμ.le, not_lt] at hw1
      rwa [← one_div, le_div_iff₀' hμ]
    refine (norm_iteratedFDeriv_mul_le (n := m) hgμ hf w (by exact_mod_cast le_top)).trans ?_
    have h4 : ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun w => g (μ • w)) w‖ *
        ‖iteratedFDeriv ℝ (m - i) f w‖ ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * B i * C i * μ⁻¹ := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi : i ≤ m := by simpa [Nat.lt_succ_iff] using hi
      have h5 := hC i w hw
      rw [show K - (K - (m - i)) = m - i by omega] at h5
      rw [iteratedFDeriv_comp_const_smul μ (hg.of_le (by exact_mod_cast le_top)), norm_smul, norm_pow,
        Real.norm_of_nonneg hμ.le]
      have h6 : ‖P w‖ ^ (K - (m - i)) ≤ μ⁻¹ ^ (i + 1) := (pow_le_pow_left₀ (norm_nonneg _) h3 _).trans
        (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ h1) (by omega))
      have hB0 : 0 ≤ B i := (norm_nonneg _).trans (hB i 0)
      calc _ ≤ (m.choose i : ℝ) * (μ ^ i * B i) * (C i * μ⁻¹ ^ (i + 1)) := by
            gcongr
            · exact hB i _
            · exact h5.trans (mul_le_mul_of_nonneg_left h6 (hC0 i))
        _ = _ := by rw [pow_succ, inv_pow]; field_simp
    refine h4.trans ?_
    rw [← Finset.sum_mul, ← div_eq_mul_inv, div_le_iff₀ hμ]
    rwa [div_le_iff₀' hε] at h2
lemma sum_smooth {u : ℕ → E3 → ℝ} (hu : ∀ n, ContDiff ℝ ∞ (u n))
    (hb : ∀ m, ∀ᶠ n : ℕ in atTop, ∀ w, ‖w‖ ≤ n → ‖iteratedFDeriv ℝ m (u n) w‖ ≤ (1 / 2) ^ n) :
    ContDiff ℝ ∞ (fun w => ∑' n, u n w) := by
  refine contDiff_iff_contDiffAt.2 fun w0 => ?_
  let ζ : ContDiffBump w0 := ⟨1, 2, one_pos, one_lt_two⟩
  have hz : ContDiff ℝ ∞ ζ := ζ.contDiff
  have hB : ∀ i, ∃ B, ∀ w, ‖iteratedFDeriv ℝ i ζ w‖ ≤ B := fun i =>
    (hz.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (ζ.hasCompactSupport.iteratedFDeriv i)
  choose B hB using hB
  have key : ContDiff ℝ ∞ (fun w => ∑' n, ζ w * u n w) := by
    refine contDiff_tsum_of_eventually (N := ⊤) (v := fun m n => (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * B i) *
      (1 / 2) ^ n) (fun n => hz.mul (hu n)) (fun _ _ => (summable_geometric_of_lt_one (by norm_num)
        (by norm_num)).mul_left _) fun m _ => ?_
    rw [Nat.cofinite_eq_atTop]
    have h1 : ∀ᶠ n : ℕ in atTop, ∀ i ∈ Finset.range (m + 1), ∀ w, ‖w‖ ≤ n →
        ‖iteratedFDeriv ℝ (m - i) (u n) w‖ ≤ (1 / 2) ^ n :=
      (Filter.eventually_all_finset _).2 fun i _ => hb (m - i)
    filter_upwards [h1, eventually_ge_atTop ⌈‖w0‖ + 3⌉₊] with n hn hn2 w
    by_cases hw : dist w w0 < 3
    · have hwn : ‖w‖ ≤ n := by
        have := Nat.ceil_le.1 hn2
        have := norm_le_norm_add_norm_sub' w w0
        rw [dist_eq_norm] at hw
        linarith
      refine (norm_iteratedFDeriv_mul_le (n := m) hz (hu n) w (by exact_mod_cast le_top)).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      have hB0 : 0 ≤ B i := (norm_nonneg _).trans (hB i 0)
      gcongr
      · exact hB i w
      · exact hn i hi w hwn
    · have : (fun w => ζ w * u n w) =ᶠ[𝓝 w] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds
          (show 2 < dist w w0 by linarith)] with z hz
        rw [ζ.zero_of_le_dist (x := z) (le_of_lt hz), zero_mul]
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ this m).eq_of_nhds]
      have hB0 : ∀ i, 0 ≤ B i := fun i => (norm_nonneg _).trans (hB i 0)
      simp only [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
      exact mul_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hB0 i)) (by positivity)
  refine key.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds w0 one_pos] with w hw
  simp [ζ.one_of_mem_closedBall (Metric.ball_subset_closedBall hw)]
def χ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
lemma χ0 {t : ℝ} (h : 1 ≤ |t|) : χ t = 0 := χ.zero_of_le_dist (by simpa [χ] using h)
lemma χ1 {t : ℝ} (h : |t| ≤ 1 / 2) : χ t = 1 := χ.one_of_mem_closedBall (by simpa [χ] using h)
lemma cχ : ContDiff ℝ ∞ χ := χ.contDiff
def κ (μ : ℝ) (w : E3) : ℝ := χ (μ * w.1.1) * χ (μ * w.1.2)
lemma κ_inner {μ : ℝ} (hμ : 2 ≤ μ) {w : E3} (hw : |w.1.2| < 2 * w.1.1 ^ 4) : κ μ w = χ (μ * w.1.1) := by
  rcases le_or_gt 1 |μ * w.1.1| with h | h
  · simp [κ, χ0 h]
  · have h1 : (μ * w.1.1) ^ 4 ≤ 1 := by
      rw [← abs_of_nonneg (by positivity : 0 ≤ (μ * w.1.1) ^ 4), abs_pow]
      exact pow_le_one₀ (abs_nonneg _) h.le
    have h2 : 8 ≤ μ ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hμ 3]
    have h3 : 8 * (μ * w.1.1 ^ 4) ≤ 1 := by
      refine le_trans ?_ h1
      rw [show (μ * w.1.1) ^ 4 = μ ^ 3 * (μ * w.1.1 ^ 4) by ring]
      gcongr
    rw [κ, χ1 (t := μ * w.1.2), mul_one]
    rw [abs_mul, abs_of_nonneg (by linarith)]
    nlinarith
lemma cκ (μ : ℝ) : ContDiff ℝ ∞ (κ μ) :=
  (cχ.comp (contDiff_const.mul cx)).mul (cχ.comp (contDiff_const.mul cy))
lemma TS.cut (hf : TS M f) {μ : ℝ} (hμ : 2 ≤ μ) (N : ℕ) : TS N (fun w => (κ μ w - 1) * f w) := by
  obtain ⟨⟨a, ha, h1⟩, h2⟩ := hf
  have hq : ContDiff ℝ ∞ (fun x : ℝ => (χ (μ * x) - 1) / x ^ N) := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x = 0
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have ho : IsOpen {z : ℝ | |μ * z| < 1 / 2} :=
        isOpen_lt (continuous_const.mul continuous_id).abs continuous_const
      filter_upwards [ho.mem_nhds (by simp [hx])] with z hz
      rw [χ1 (le_of_lt hz), sub_self, zero_div]
    · exact ((cχ.comp (contDiff_const.mul contDiff_id)).sub contDiff_const).contDiffAt.div
        (contDiff_id.pow N).contDiffAt (pow_ne_zero N hx)
  refine ⟨⟨fun w => (χ (μ * w.1.1) - 1) / w.1.1 ^ N * (w.1.1 ^ M * a w),
    (hq.comp cx).mul ((cx.pow M).mul ha), fun w hw => ?_⟩, fun σ hσ => ?_⟩
  · have hx : w.1.1 ≠ 0 := by intro h; have := pos_of hw; simp [h] at this
    simp only [κ_inner hμ hw, h1 w hw]
    field_simp
  · obtain ⟨p, hp, h5⟩ := h2 σ hσ
    exact ⟨_, ((cκ μ).sub (contDiff_const (c := 1))).mul hp, fun w hw => by simp only [h5 w hw]⟩
lemma TS.zero : TS N (fun _ => 0) :=
  ⟨⟨fun _ => 0, contDiff_const, fun _ _ => by simp⟩, fun _ _ => ⟨_, contDiff_const, fun _ _ => rfl⟩⟩
lemma TS.sum {f : ℕ → E3 → ℝ} (s : Finset ℕ) (h : ∀ n ∈ s, TS N (f n)) : TS N (fun w => ∑ n ∈ s, f n w) := by
  induction s using Finset.induction_on with
  | empty => simpa using TS.zero
  | insert n s hn ih =>
    simp only [Finset.sum_insert hn]
    exact (h n (by simp)).add (ih fun k hk => h k (by simp [hk]))
lemma bdd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E3 →L[ℝ] F) {θ : F → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ) (i : ℕ) :
    ∃ B, ∀ w, ‖iteratedFDeriv ℝ i (fun w => θ (L w)) w‖ ≤ B := by
  obtain ⟨B, hB⟩ := (hθ.continuous_iteratedFDeriv (m := i)
    (by exact_mod_cast le_top)).bounded_above_of_compact_support (hc.iteratedFDeriv i)
  refine ⟨B * ∏ _j : Fin i, ‖L‖, fun w => ?_⟩
  have := L.iteratedFDeriv_comp_right hθ w (i := i) (by exact_mod_cast le_top)
  rw [show (fun w => θ (L w)) = θ ∘ L from rfl, this]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  gcongr
  exact hB _
def L1 : E3 →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
lemma e1 {a : E3 → ℝ} (ha : ContDiff ℝ ∞ a) (R : ℝ) {m n : ℕ} (hm : m < n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ μ : ℝ in atTop, ∀ w : E3, ‖w‖ ≤ R → ‖iteratedFDeriv ℝ m
      (fun w => χ (μ * w.1.1) * (w.1.1 ^ n * a w)) w‖ ≤ ε := by
  have h1 : ∀ w, ‖w - ((L1.prod 0).prod 0 : E3 →L[ℝ] E3) w‖ ≤ ‖w‖ := fun w => by
    refine max_le_max (max_le_max ?_ ?_) ?_ <;> simp [L1]
  have h2 := bdd L1 cχ χ.hasCompactSupport
  have h3 : ∀ w, 1 < ‖((L1.prod 0).prod 0 : E3 →L[ℝ] E3) w‖ → χ (L1 w) = 0 := fun w hw =>
    χ0 (le_of_lt (by simpa [Prod.norm_def] using hw))
  have h4 := term_bd (g := fun w => χ (L1 w)) ((L1.prod 0).prod 0) (fun w => by simp [L1]) h1
    ((cx.pow n).mul ha) (fun k hk w => pow_flat k hk ha _ (by simp [L1])) (cχ.comp L1.contDiff) h2 h3 R hm hε
  simp only [map_smul, smul_eq_mul] at h4
  exact h4
lemma e2 {n : ℕ} (hf : TS n f) {σ : ℝ} (hσ : σ * σ = 1) {p : E3 → ℝ} (hp : ContDiff ℝ ∞ p)
    (h5 : ∀ w : E3, w.1.1 ^ 4 < σ * w.1.2 → f w = p w) (R : ℝ) {m : ℕ} (hm : 4 * m < n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ μ : ℝ in atTop, ∀ w : E3, ‖w‖ ≤ R → ‖iteratedFDeriv ℝ m (fun w => κ μ w * p w) w‖ ≤ ε := by
  have cθ : ContDiff ℝ ∞ (fun z : ℝ × ℝ => χ z.1 * χ z.2) := (cχ.comp contDiff_fst).mul (cχ.comp contDiff_snd)
  have sθ : ∀ z : ℝ × ℝ, 1 < ‖z‖ → χ z.1 * χ z.2 = 0 := fun z hz => by
    rcases lt_max_iff.1 hz with h | h
    · rw [χ0 h.le, zero_mul]
    · rw [χ0 h.le, mul_zero]
  have hθ : HasCompactSupport (fun z : ℝ × ℝ => χ z.1 * χ z.2) :=
    HasCompactSupport.intro (isCompact_closedBall 0 1) fun z hz => sθ z (by simpa using hz)
  have h2 := bdd (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) cθ hθ
  have h1 : ∀ w, ‖w - ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).prod 0 : E3 →L[ℝ] E3) w‖ ≤ ‖w‖ := fun w => by
    refine max_le_max ?_ ?_ <;> simp
  have h3 : ∀ w, 1 < ‖((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).prod 0 : E3 →L[ℝ] E3) w‖ →
      χ w.1.1 * χ w.1.2 = 0 := fun w hw => sθ w.1 (by simpa using hw)
  have h0 : ∀ k < (n + 3) / 4, ∀ w, iteratedFDeriv ℝ k p
      (w - ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).prod 0 : E3 →L[ℝ] E3) w) = 0 := fun k hk w => by
    rw [show w - ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).prod 0 : E3 →L[ℝ] E3) w = ((0, 0), w.2) by
      ext <;> simp]
    exact hf.flat k (by omega) hσ hp h5 w.2
  have h4 := term_bd (g := fun w : E3 => χ w.1.1 * χ w.1.2) _ (fun w => by simp) h1 hp h0
    (cθ.comp contDiff_fst) h2 h3 R (m := m) (by omega) hε
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h4
  exact h4
def Good (n : ℕ) (a : E3 → ℝ) (p : ∀ σ : ℝ, σ * σ = 1 → E3 → ℝ) (μ : ℝ) : Prop :=
  (∀ N ∈ Finset.range (n + 1), ∀ m ∈ Finset.range (n - N), ∀ w : E3, ‖w‖ ≤ n →
    ‖iteratedFDeriv ℝ m (fun w => χ (μ * w.1.1) * (w.1.1 ^ (n - N) * a w)) w‖ ≤ (1 / 2) ^ n) ∧
  ∀ m ∈ Finset.range ((n + 3) / 4), ∀ σ hσ, ∀ w : E3, ‖w‖ ≤ n →
    ‖iteratedFDeriv ℝ m (fun w => κ μ w * p σ hσ w) w‖ ≤ (1 / 2) ^ n
lemma exists_good {n : ℕ} (hf : TS n f) {a : E3 → ℝ} (ha : ContDiff ℝ ∞ a)
    {p : ∀ σ : ℝ, σ * σ = 1 → E3 → ℝ} (hp : ∀ σ hσ, ContDiff ℝ ∞ (p σ hσ))
    (h5 : ∀ σ hσ, ∀ w : E3, w.1.1 ^ 4 < σ * w.1.2 → f w = p σ hσ w) :
    ∃ μ : ℝ, (n : ℝ) + 2 ≤ μ ∧ Good n a p μ := by
  have hε : (0 : ℝ) < (1 / 2) ^ n := by positivity
  have h1 : ∀ᶠ μ : ℝ in atTop, ∀ N ∈ Finset.range (n + 1), ∀ m ∈ Finset.range (n - N), ∀ w : E3, ‖w‖ ≤ n →
      ‖iteratedFDeriv ℝ m (fun w => χ (μ * w.1.1) * (w.1.1 ^ (n - N) * a w)) w‖ ≤ (1 / 2) ^ n :=
    (Filter.eventually_all_finset _).2 fun N _ => (Filter.eventually_all_finset _).2 fun m hm =>
      e1 ha n (Finset.mem_range.1 hm) hε
  have h2 : ∀ᶠ μ : ℝ in atTop, ∀ m ∈ Finset.range ((n + 3) / 4), ∀ σ hσ, ∀ w : E3, ‖w‖ ≤ n →
      ‖iteratedFDeriv ℝ m (fun w => κ μ w * p σ hσ w) w‖ ≤ (1 / 2) ^ n := by
    refine (Filter.eventually_all_finset _).2 fun m hm => ?_
    have hm : 4 * m < n := by have := Finset.mem_range.1 hm; omega
    have h1 : (1 : ℝ) * 1 = 1 := by norm_num
    have h2 : (-1 : ℝ) * -1 = 1 := by norm_num
    filter_upwards [e2 hf h1 (hp 1 h1) (h5 1 h1) n hm hε, e2 hf h2 (hp _ h2) (h5 _ h2) n hm hε] with μ h h' σ hσ
    rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
    exacts [h, h']
  exact ((eventually_ge_atTop _).and (h1.and h2)).exists
lemma tail {f : ℕ → E3 → ℝ} {a : ℕ → E3 → ℝ} (ha : ∀ n, ContDiff ℝ ∞ (a n))
    (h1 : ∀ n (w : E3), |w.1.2| < 2 * w.1.1 ^ 4 → f n w = w.1.1 ^ n * a n ((w.1.1, w.1.2 / w.1.1 ^ 4), w.2))
    {p : ℕ → ∀ σ : ℝ, σ * σ = 1 → E3 → ℝ} (hp : ∀ n σ hσ, ContDiff ℝ ∞ (p n σ hσ))
    (h5 : ∀ n σ hσ, ∀ w : E3, w.1.1 ^ 4 < σ * w.1.2 → f n w = p n σ hσ w) {μ : ℕ → ℝ} (hμ2 : ∀ n, 2 ≤ μ n)
    (hG : ∀ n, Good n (a n) (p n) (μ n)) (N : ℕ) :
    TS N (fun w => ∑' n, κ (μ (n + N)) w * f (n + N) w) := by
  have hpow : ∀ n N : ℕ, ((1 : ℝ) / 2) ^ (n + N) ≤ (1 / 2) ^ n := fun n N =>
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  refine ⟨⟨fun w => ∑' n, χ (μ (n + N) * w.1.1) * (w.1.1 ^ n * a (n + N) w), sum_smooth (fun n =>
    (cχ.comp (contDiff_const.mul cx)).mul ((cx.pow n).mul (ha _))) fun m => ?_, fun w hw => ?_⟩,
    fun σ hσ => ⟨fun w => ∑' n, κ (μ (n + N)) w * p (n + N) σ hσ w, sum_smooth (fun n =>
      (cκ _).mul (hp _ _ _)) fun m => ?_, fun w hw => ?_⟩⟩
  · filter_upwards [eventually_gt_atTop m] with n hn w hw
    have := (hG (n + N)).1 N (by simp) m (by simpa using hn) w (hw.trans (by simp))
    rw [Nat.add_sub_cancel] at this
    exact this.trans (hpow n N)
  · rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [κ_inner (hμ2 _) hw, h1 _ w hw]; ring
  · filter_upwards [eventually_gt_atTop (4 * m)] with n hn w hw
    exact ((hG (n + N)).2 m (by simp; omega) σ hσ w (hw.trans (by simp))).trans (hpow n N)
  · exact tsum_congr fun n => by rw [h5 _ σ hσ w hw]
theorem borel {f : ℕ → E3 → ℝ} (hf : ∀ n, TS n (f n)) :
    ∃ F : E3 → ℝ, ∀ N, TS N (fun w => F w - ∑ n ∈ Finset.range N, f n w) := by
  have h1 := fun n => (hf n).1
  have h2 := fun n => (hf n).2
  choose a ha h1 using h1
  choose p hp h5 using h2
  choose μ hμ hG using fun n => exists_good (hf n) (ha n) (hp n) (h5 n)
  have hμ2 : ∀ n, 2 ≤ μ n := fun n => by have := hμ n; have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
  refine ⟨fun w => ∑' n, κ (μ n) w * f n w, fun N => ?_⟩
  refine ((tail ha h1 hp h5 hμ2 hG N).add (TS.sum (Finset.range N) fun n _ => (hf n).cut (hμ2 n) N)).congr fun w hw => ?_
  have hbig : ∀ c : ℝ, c ≠ 0 → ∀ᶠ n : ℕ in atTop, χ (μ n * c) = 0 := fun c hc => by
    filter_upwards [eventually_ge_atTop ⌈1 / |c|⌉₊] with n hn
    refine χ0 ?_
    have hc' := abs_pos.2 hc
    have h3 := (div_le_iff₀ hc').1 (Nat.ceil_le.1 hn)
    rw [abs_mul, abs_of_nonneg (by linarith [hμ2 n])]
    nlinarith [hμ n]
  have hs : Summable (fun n => κ (μ n) w * f n w) := by
    have : ∀ᶠ n : ℕ in atTop, κ (μ n) w * f n w = 0 := by
      by_cases hx : w.1.1 = 0
      · filter_upwards [hbig w.1.2 fun h => hw (Prod.ext hx h)] with n hn
        simp [κ, hn]
      · filter_upwards [hbig _ hx] with n hn
        simp [κ, hn]
    obtain ⟨n0, h0⟩ := eventually_atTop.1 this
    exact summable_of_ne_finset_zero (s := Finset.range n0) fun n hn => h0 n (by simpa using hn)
  simp only
  rw [← hs.sum_add_tsum_nat_add N]
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
  ring
lemma sg {w : E3} (hw : w.1 ≠ 0) (hy : ¬ |w.1.2| < 2 * w.1.1 ^ 4) :
    ∃ σ : ℝ, σ * σ = 1 ∧ w.1.1 ^ 4 < σ * w.1.2 := by
  have h3 : w.1.1 ^ 4 < |w.1.2| := by
    rcases (by positivity : 0 ≤ w.1.1 ^ 4).eq_or_lt with h | h
    · rw [← h]; exact abs_pos.2 fun h' => hw (Prod.ext (by simpa using h.symm) h')
    · linarith
  rcases abs_choice w.1.2 with h | h
  · exact ⟨1, by norm_num, by rwa [one_mul, ← h]⟩
  · exact ⟨-1, by norm_num, by rwa [neg_one_mul, ← h]⟩
lemma TS.cd (hf : TS N f) {w : E3} (hw : w.1 ≠ 0) : ContDiffAt ℝ ∞ f w := by
  obtain ⟨⟨a, ha, h1⟩, h2⟩ := hf
  by_cases hy : |w.1.2| < 2 * w.1.1 ^ 4
  · have hq : ContDiffAt ℝ ∞ (fun w : E3 => w.1.1 ^ N * a ((w.1.1, w.1.2 / w.1.1 ^ 4), w.2)) w :=
      (cx.pow N).contDiffAt.mul (ha.contDiffAt.comp w ((cx.contDiffAt.prodMk
        (cy.contDiffAt.div (cx.pow 4).contDiffAt (pos_of hy).ne')).prodMk contDiffAt_snd))
    refine hq.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (cy.continuous.abs) (continuous_const.mul
      (cx.continuous.pow 4))).mem_nhds hy] with z hz using h1 z hz
  · obtain ⟨σ, hσ, h4⟩ := sg hw hy
    obtain ⟨p, hp, h5⟩ := h2 σ hσ
    refine hp.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (cx.continuous.pow 4) (continuous_const.mul
      cy.continuous)).mem_nhds h4] with z hz using h5 z hz
lemma TS.diff (hf : TS N f) {w : E3} (hw : w.1 ≠ 0) : DifferentiableAt ℝ f w :=
  (hf.cd hw).differentiableAt (by simp)
lemma dX_add (hf : TS N f) (hg : TS M g) {w : E3} (hw : w.1 ≠ 0) :
    dX (fun w => f w + g w) w = dX f w + dX g w := by
  rw [dX, fderiv_fun_add (hf.diff hw) (hg.diff hw)]; rfl
lemma dY_add (hf : TS N f) (hg : TS M g) {w : E3} (hw : w.1 ≠ 0) :
    dY (fun w => f w + g w) w = dY f w + dY g w := by
  rw [dY, fderiv_fun_add (hf.diff hw) (hg.diff hw)]; rfl
lemma exp2 (hf : TS N f) : TS N (fun w => exp (2 * f w) - 1) ∧
    TS (N + N) (fun w => exp (2 * f w) - 1 - 2 * f w) := by
  have h2 : ContDiff ℝ ∞ (fun z : ℝ => exp (2 * z) - 1) :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).sub contDiff_const
  obtain ⟨ψ, hψ, h⟩ := hadamard h2
  have h0 : ψ 0 = 2 := by
    have d1 := ((hasDerivAt_id (0 : ℝ)).mul (hψ.differentiable (by simp) 0).hasDerivAt)
    have d2 := (((hasDerivAt_id (0 : ℝ)).const_mul 2).exp.sub_const 1)
    have : (fun z : ℝ => exp (2 * id z) - 1) = id * ψ := by ext z; simpa using h z
    rw [this] at d2
    simpa using d1.unique d2
  refine ⟨hf.comp h2 (by simp), ?_⟩
  have h3 := hf.mul (hf.comp (φ := fun z => ψ z - 2) (hψ.sub contDiff_const) (by simp [h0]))
  refine h3.congr fun w _ => ?_
  have := h (f w)
  simp only [mul_zero, exp_zero, sub_self, zero_add] at this
  rw [this]; ring
def R1 (u η X G : E3 → ℝ) (w : E3) : ℝ :=
  1 + dY u w ^ 2 - w.2 * dY G w ^ 2 - exp (2 * G w) * (dY X w ^ 2 + dY η w ^ 2)
def R2 (u η X G : E3 → ℝ) (w : E3) : ℝ :=
  dX u w * dY u w - w.2 * (dX G w * dY G w) - exp (2 * G w) * ((1 + dX X w) * dY X w + dX η w * dY η w)
def R3 (u η X G : E3 → ℝ) (w : E3) : ℝ :=
  1 + dX u w ^ 2 - w.2 * dX G w ^ 2 - exp (2 * G w) * ((1 + dX X w) ^ 2 + dX η w ^ 2)
lemma TS.m (hf : TS N f) (hg : TS M g) {K : ℕ} (h : K ≤ N + M) : TS K (fun w => f w * g w) := (hf.mul hg).mono h
theorem change {u η X G η' X' G' h : E3 → ℝ} (n : ℕ) (hh : TS 1 (fun w => dY η w - h w)) (hη : TS 4 η) (hX : TS 7 X)
    (hG : TS 6 G) (hη' : TS (n + 5) η') (hX' : TS (n + 7) X') (hG' : TS (n + 6) G') :
    TS (n + 2) (fun w => R1 u (fun w => η w + η' w) (fun w => X w + X' w) (fun w => G w + G' w) w -
      (R1 u η X G w - 2 * h w * dY η' w)) ∧
    TS (n + 4) (fun w => R2 u (fun w => η w + η' w) (fun w => X w + X' w) (fun w => G w + G' w) w -
      (R2 u η X G w - dY X' w)) ∧
    TS (n + 7) (fun w => R3 u (fun w => η w + η' w) (fun w => X w + X' w) (fun w => G w + G' w) w -
      (R3 u η X G w - 2 * G' w - 2 * dX X' w)) := by
  have he : TS 0 (fun w : E3 => w.2) := .smooth contDiff_snd
  have a : TS 3 (dY X) := hX.dY
  have a' : TS (n + 3) (dY X') := hX'.dY
  have b : TS 0 (dY η) := hη.dY
  have b' : TS (n + 1) (dY η') := hη'.dY
  have c : TS 6 (dX X) := hX.dX
  have c' : TS (n + 6) (dX X') := hX'.dX
  have d : TS 3 (dX η) := hη.dX
  have d' : TS (n + 4) (dX η') := hη'.dX
  have g : TS 2 (dY G) := hG.dY
  have g' : TS (n + 2) (dY G') := hG'.dY
  have k : TS 5 (dX G) := hG.dX
  have k' : TS (n + 5) (dX G') := hG'.dX
  have x : TS 0 (fun w => exp (2 * G w)) :=
    hG.comp0 (φ := fun z => exp (2 * z)) (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have x1 := (exp2 hG).1
  have z := (exp2 hG').1
  have z2 := (exp2 hG').2
  have o : TS 0 (fun _ => 1) := .const 1
  have A := a.add (a'.mono (by omega : 3 ≤ n + 3))
  have B := b.add (b'.mono (by omega : 0 ≤ n + 1))
  have C := c.add (c'.mono (by omega : 6 ≤ n + 6))
  have D := d.add (d'.mono (by omega : 3 ≤ n + 4))
  have hE : ∀ w, exp (2 * (G w + G' w)) = exp (2 * G w) * (1 + (exp (2 * G' w) - 1)) := fun w => by
    rw [mul_add, exp_add]; ring
  refine ⟨?_, ?_, ?_⟩
  · refine (((((he.m ((g.smul 2).add (g'.mono (by omega : 2 ≤ n + 2))) le_rfl).m g' (by omega : n + 2 ≤ _)).add
      ((x.m z (by omega : n + 2 ≤ _)).m ((A.m A (by omega : 0 ≤ _)).add (B.m B le_rfl)) (by omega : n + 2 ≤ _))).add
      (x.m (((((a.smul 2).m a' (by omega : n + 2 ≤ _))).add (a'.m a' (by omega : n + 2 ≤ _))).add
        (b'.m b' (by omega : n + 2 ≤ _))) (by omega : n + 2 ≤ _))).add
      (((x1.m b (by omega : 1 ≤ _)).add hh).m (b'.smul 2) (by omega : n + 2 ≤ _))).neg.congr fun w hw => ?_
    simp only [R1, dY_add hη hη' hw, dY_add hX hX' hw, dY_add hG hG' hw, hE]
    ring
  · refine ((((he.m (((k.m g' (by omega : n + 4 ≤ _)).add (k'.m g (by omega : n + 4 ≤ _))).add
      (k'.m g' (by omega : n + 4 ≤ _))) (by omega : n + 4 ≤ _)).add
      ((x.m z (by omega : n + 4 ≤ _)).m (((o.add (C.mono (Nat.zero_le _))).m A (by omega : 0 ≤ _)).add
        (D.m B (by omega : 0 ≤ _))) (by omega : n + 4 ≤ _))).add
      ((x1.add (x.m c (by omega : 6 ≤ _))).m a' (by omega : n + 4 ≤ _))).add
      (x.m ((((c'.m A (by omega : n + 4 ≤ _)).add (d.m b' (by omega : n + 4 ≤ _))).add
        (d'.m b (by omega : n + 4 ≤ _))).add (d'.m b' (by omega : n + 4 ≤ _)))
        (by omega : n + 4 ≤ _))).neg.congr fun w hw => ?_
    simp only [R2, dY_add hη hη' hw, dY_add hX hX' hw, dY_add hG hG' hw, dX_add hη hη' hw,
      dX_add hX hX' hw, dX_add hG hG' hw, hE]
    ring
  · have oC := o.add (C.mono (Nat.zero_le _))
    have Q := (oC.m oC le_rfl).add (D.m D (by omega : 0 ≤ _))
    have Q1 := ((C.smul 2).add (C.m C (by omega : 6 ≤ _))).add (D.m D le_rfl)
    refine (((((he.m ((k.smul 2).add (k'.mono (by omega : 5 ≤ n + 5))) le_rfl).m k' (by omega : n + 7 ≤ _)).add
      ((x.m z2 (by omega : n + 7 ≤ _)).m Q (by omega : n + 7 ≤ _))).add
      ((hG'.smul 2).m ((x1.m Q (by omega : 6 ≤ _)).add Q1) (by omega : n + 7 ≤ _))).add
      (((c'.smul 2).m ((x1.m (o.add (c.mono (Nat.zero_le _))) (by omega : 6 ≤ _)).add c) (by omega : n + 7 ≤ _)).add
      (x.m (((c'.m c' (by omega : n + 7 ≤ _)).add ((d.smul 2).m d' (by omega : n + 7 ≤ _))).add
        (d'.m d' (by omega : n + 7 ≤ _))) (by omega : n + 7 ≤ _)))).neg.congr fun w hw => ?_
    simp only [R3, dX_add hη hη' hw, dX_add hX hX' hw, dX_add hG hG' hw, hE]
    ring
lemma dY_I (hf : TS N f) {w : E3} (hw : w.1 ≠ 0) : dY (I f) w = f w := by
  obtain ⟨⟨x, y⟩, e⟩ := w
  have hc : ∀ t, (x, t) ≠ (0 : ℝ × ℝ) → ContinuousAt (fun t => f ((x, t), e)) t := fun t ht =>
    ContinuousAt.comp (f := fun t : ℝ => (((x, t), e) : E3)) (hf.diff (w := ((x, t), e)) ht).continuousAt
      (by continuity : Continuous fun t : ℝ => (((x, t), e) : E3)).continuousAt
  have hi : IntervalIntegrable (fun t => f ((x, t), e)) volume 0 y := by
    by_cases hx : x = 0
    · subst hx
      have hy : y ≠ 0 := fun h => hw (by simp [h])
      obtain ⟨σ, hσ, h4⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ |y| = σ * y := by
        rcases abs_choice y with h | h
        · exact ⟨1, by norm_num, by rw [h, one_mul]⟩
        · exact ⟨-1, by norm_num, by rw [h, neg_one_mul]⟩
      obtain ⟨p, hp, h5⟩ := hf.2 σ hσ
      refine ((hp.continuous.comp (by continuity : Continuous fun t : ℝ =>
        (((0, t), e) : E3))).intervalIntegrable 0 y).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).2 ?_)
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with t h0 ht
      refine (h5 ((0, t), e) ?_).symm
      have h0 : t ≠ 0 := h0
      have hy' := abs_pos.2 hy
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      rcases mul_self_eq_one_iff.1 hσ with rfl | rfl <;> rcases mem_uIcc.1 (uIoc_subset_uIcc ht) with h | h <;>
        rcases lt_or_gt_of_ne h0 with h6 | h6 <;> linarith
    · exact (continuous_iff_continuousAt.2 fun t => hc t (by simp [hx])).intervalIntegrable _ _
  have ho : IsOpen {t : ℝ | (x, t) ≠ (0 : ℝ × ℝ)} :=
    isOpen_ne_fun (by continuity) continuous_const
  have h1 := intervalIntegral.integral_hasDerivAt_right hi
    (ContinuousOn.stronglyMeasurableAtFilter ho (fun t ht => (hc t ht).continuousWithinAt) y hw) (hc y hw)
  have h2 := (hf.I.diff (w := ((x, y), e)) hw).hasFDerivAt.comp_hasDerivAt y
    (((hasDerivAt_const y x).prodMk (hasDerivAt_id y)).prodMk (hasDerivAt_const y e))
  exact h2.unique h1
structure Appr (u h : E3 → ℝ) (n : ℕ) (t : (E3 → ℝ) × (E3 → ℝ) × (E3 → ℝ)) : Prop where
  η : TS 4 t.1
  X : TS 7 t.2.1
  G : TS 6 t.2.2
  h : TS 1 (fun w => dY t.1 w - h w)
  r1 : TS (n + 1) (R1 u t.1 t.2.1 t.2.2)
  r2 : TS (n + 3) (R2 u t.1 t.2.1 t.2.2)
  r3 : TS (n + 6) (R3 u t.1 t.2.1 t.2.2)
lemma Appr.step {u h q : E3 → ℝ} (hq : TS 0 q) (hqh : ∀ w, h w * q w = 1) {n : ℕ}
    {t : (E3 → ℝ) × (E3 → ℝ) × (E3 → ℝ)} (H : Appr u h n t) :
    ∃ d : (E3 → ℝ) × (E3 → ℝ) × (E3 → ℝ), TS (n + 5) d.1 ∧ TS (n + 7) d.2.1 ∧ TS (n + 6) d.2.2 ∧
      Appr u h (n + 1) (fun w => t.1 w + d.1 w, fun w => t.2.1 w + d.2.1 w, fun w => t.2.2 w + d.2.2 w) := by
  have a := (hq.m H.r1 (by omega : n + 1 ≤ _)).smul (1 / 2)
  obtain ⟨η', a1, e1⟩ : ∃ η', TS (n + 5) η' ∧ ∀ w, w.1 ≠ 0 → dY η' w = 1 / 2 * (q w * R1 u t.1 t.2.1 t.2.2 w) :=
    ⟨_, a.I, fun w hw => dY_I a hw⟩
  obtain ⟨X', b1, e2⟩ : ∃ X', TS (n + 7) X' ∧ ∀ w, w.1 ≠ 0 → dY X' w = R2 u t.1 t.2.1 t.2.2 w :=
    ⟨_, H.r2.I, fun w hw => dY_I H.r2 hw⟩
  obtain ⟨G', c1, e3⟩ : ∃ G', TS (n + 6) G' ∧ ∀ w, G' w = 1 / 2 * R3 u t.1 t.2.1 t.2.2 w - dX X' w :=
    ⟨_, (H.r3.smul (1 / 2)).sub (b1.dX (N := n + 6)), fun _ => rfl⟩
  obtain ⟨c1', c2, c3⟩ := change (u := u) n H.h H.η H.X H.G a1 b1 c1
  refine ⟨(η', X', G'), a1, b1, c1, H.η.add (a1.mono (by omega)), H.X.add (b1.mono (by omega)),
    H.G.add (c1.mono (by omega)), ?_, c1'.congr fun w hw => ?_, c2.congr fun w hw => ?_,
    c3.congr fun w hw => ?_⟩
  · refine (H.h.add ((a1.dY (N := n + 1)).mono (by omega : 1 ≤ n + 1))).congr fun w hw => ?_
    simp only [dY_add H.η a1 hw]; ring
  · simp only [e1 w hw]; linear_combination -R1 u t.1 t.2.1 t.2.2 w * hqh w
  · simp only [e2 w hw]; ring
  · simp only [e3 w]; ring
lemma TS.ib (hf : TS N f) (R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ w : E3, ‖w‖ ≤ R → |w.1.2| < 2 * w.1.1 ^ 4 →
    |f w| ≤ C * |w.1.1| ^ N := by
  obtain ⟨⟨a, ha, h1⟩, -⟩ := hf
  obtain ⟨C0, hC0⟩ := (isCompact_closedBall (0 : E3) (max R 2)).exists_bound_of_continuousOn
    ha.continuous.continuousOn
  refine ⟨max C0 0, le_max_right _ _, fun w hw hy => ?_⟩
  have hx := pos_of hy
  have h2 : ‖((w.1.1, w.1.2 / w.1.1 ^ 4), w.2)‖ ≤ max R 2 := by
    refine max_le (max_le ?_ ?_) ?_
    · exact ((norm_fst_le w.1).trans (norm_fst_le w)).trans (hw.trans (le_max_left _ _))
    · refine le_trans ?_ (le_max_right _ _)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hx, div_le_iff₀ hx]; exact hy.le
    · exact (norm_snd_le w).trans (hw.trans (le_max_left _ _))
  have h3 := (hC0 _ (mem_closedBall_zero_iff.2 h2)).trans (le_max_left C0 0)
  rw [h1 w hy, abs_mul, abs_pow, mul_comm]
  gcongr
  exact h3
lemma TS.bd (hf : TS N f) {K : ℕ} (hK : K ≤ N) (hK' : ∀ k < K, 4 * k < N) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ w : E3, ‖w‖ ≤ R → w.1 ≠ 0 → |f w| ≤ C * ‖w.1‖ ^ K := by
  obtain ⟨C0, h0, hC0⟩ := (hf.mono hK).ib R
  have hp : ∀ σ : ℝ, σ * σ = 1 → ∃ C, 0 ≤ C ∧ ∀ w : E3, ‖w‖ ≤ R → w.1.1 ^ 4 < σ * w.1.2 → |f w| ≤ C * ‖w.1‖ ^ K := by
    intro σ hσ
    obtain ⟨p, hp, h5⟩ := hf.2 σ hσ
    obtain ⟨C, hC, h⟩ := taylor_bd ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).prod 0) (fun w => by simp)
      (fun w => by refine max_le_max ?_ ?_ <;> simp) hp (K := K) (fun k hk w => by
        rw [show w - ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).prod 0 : E3 →L[ℝ] E3) w = ((0, 0), w.2) by
          ext <;> simp]
        exact hf.flat k (hK' k hk) hσ hp h5 w.2) R K le_rfl
    refine ⟨C, hC, fun w hw hy => ?_⟩
    have := h w hw
    rw [Nat.sub_self] at this
    rw [h5 w hy]
    simpa using this
  obtain ⟨C1, h1, hC1⟩ := hp 1 (by norm_num)
  obtain ⟨C2, h2, hC2⟩ := hp (-1) (by norm_num)
  refine ⟨C0 + C1 + C2, by positivity, fun w hw hz => ?_⟩
  have hn := pow_nonneg (norm_nonneg w.1) K
  by_cases hy : |w.1.2| < 2 * w.1.1 ^ 4
  · have := hC0 w hw hy
    have h3 : |w.1.1| ^ K ≤ ‖w.1‖ ^ K := pow_le_pow_left₀ (abs_nonneg _) (norm_fst_le w.1) K
    nlinarith [mul_le_mul_of_nonneg_left h3 h0, mul_nonneg h1 hn, mul_nonneg h2 hn]
  · obtain ⟨σ, hσ, h4⟩ := sg hz hy
    rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
    · nlinarith [hC1 w hw h4, mul_nonneg h0 hn, mul_nonneg h2 hn]
    · nlinarith [hC2 w hw h4, mul_nonneg h0 hn, mul_nonneg h1 hn]
lemma TS.bound (hf : TS 8 f) (h0 : ∀ e, f ((0, 0), e) = 0) (R : ℝ) :
    ∃ C, ∀ w, ‖w‖ ≤ R → ‖f w‖ ≤ C * ‖w.1‖ ^ 2 := by
  obtain ⟨C, -, h⟩ := hf.bd (K := 2) (by norm_num) (by intro k hk; omega) R
  refine ⟨C, fun w hw => ?_⟩
  by_cases hz : w.1 = 0
  · rw [show w = ((0, 0), w.2) from Prod.ext hz rfl, h0]; simp
  · exact h w hw hz
lemma crease {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (ho : ∀ s, 1 ≤ |s| → Φ s = |s|) (c : ℝ) : TS 4 (fun w =>
    if w.1.1 = 0 then c * |w.1.2| else c * w.1.1 ^ 4 * Φ (w.1.2 / w.1.1 ^ 4)) := by
  refine ⟨⟨fun w => c * Φ w.1.2, contDiff_const.mul (hΦ.comp cy), fun w hw => ?_⟩, fun σ hσ =>
    ⟨fun w => c * (σ * w.1.2), contDiff_const.mul (contDiff_const.mul cy), fun w hw => ?_⟩⟩
  · have hx : w.1.1 ≠ 0 := by intro h; have := pos_of hw; simp [h] at this
    simp only [hx, if_false]; ring
  · have h0 : 0 ≤ w.1.1 ^ 4 := by positivity
    have hs : |σ| = 1 := by nlinarith [abs_mul_abs_self σ, abs_nonneg σ]
    have h1 : |w.1.2| = σ * w.1.2 := by rw [← abs_of_pos (h0.trans_lt hw), abs_mul, hs, one_mul]
    by_cases hx : w.1.1 = 0
    · simp only [hx, if_true, h1]
    · have hx4 : 0 < w.1.1 ^ 4 := by positivity
      have h2 : |w.1.2 / w.1.1 ^ 4| = σ * w.1.2 / w.1.1 ^ 4 := by rw [abs_div, abs_of_pos hx4, h1]
      simp only [hx, if_false]
      rw [ho _ (by rw [h2, le_div_iff₀ hx4]; linarith), h2]; field_simp
lemma TS.ob (hf : TS N f) (v : E3) (R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ w : E3, ‖w‖ ≤ R → w.1 ≠ 0 →
    ¬ |w.1.2| < 2 * w.1.1 ^ 4 → |_root_.fderiv ℝ f w v| ≤ C := by
  have hp : ∀ σ : ℝ, σ * σ = 1 → ∃ C, ∀ w : E3, ‖w‖ ≤ R → w.1.1 ^ 4 < σ * w.1.2 → |_root_.fderiv ℝ f w v| ≤ C := by
    intro σ hσ
    obtain ⟨p, hp, h5⟩ := hf.2 σ hσ
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3) R).exists_bound_of_continuousOn (fd hp v).continuous.continuousOn
    refine ⟨C, fun w hw hy => ?_⟩
    have he : f =ᶠ[𝓝 w] p := by
      filter_upwards [(isOpen_lt (cx.continuous.pow 4) (continuous_const.mul
        cy.continuous)).mem_nhds hy] with z hz using h5 z hz
    rw [he.fderiv_eq]
    exact hC w (by simpa using hw)
  obtain ⟨C1, hC1⟩ := hp 1 (by norm_num)
  obtain ⟨C2, hC2⟩ := hp (-1) (by norm_num)
  refine ⟨max 0 (max C1 C2), le_max_left _ _, fun w hw hz hy => ?_⟩
  obtain ⟨σ, hσ, h4⟩ := sg hz hy
  rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
  · exact (hC1 w hw h4).trans (by simp)
  · exact (hC2 w hw h4).trans (by simp)
def Sm (f : E3 → ℝ) : Prop := ∀ w : E3, w.1 ≠ 0 → ContDiffAt ℝ ∞ f w
lemma TS.sm (hf : TS N f) : Sm f := fun _ hw => hf.cd hw
lemma Sm.d (hf : Sm f) (v : E3) : Sm (fun w => fderiv ℝ f w v) := fun w hw =>
  ((hf w hw).fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const
lemma Sm.mul (hf : Sm f) (hg : Sm g) : Sm (fun w => f w * g w) := fun w hw => (hf w hw).mul (hg w hw)
lemma Sm.df (hf : Sm f) {w : E3} (hw : w.1 ≠ 0) : DifferentiableAt ℝ f w := (hf w hw).differentiableAt (by simp)
lemma d_mul (hf : Sm f) (hg : Sm g) (v : E3) {w : E3} (hw : w.1 ≠ 0) :
    fderiv ℝ (fun w => f w * g w) w v = f w * fderiv ℝ g w v + g w * fderiv ℝ f w v := by
  rw [fderiv_fun_mul (hf.df hw) (hg.df hw)]; simp
lemma d_sub (hf : Sm f) (hg : Sm g) (v : E3) {w : E3} (hw : w.1 ≠ 0) :
    fderiv ℝ (fun w => f w - g w) w v = fderiv ℝ f w v - fderiv ℝ g w v := by
  rw [fderiv_fun_sub (hf.df hw) (hg.df hw)]; simp
lemma d_congr (h : ∀ w : E3, w.1 ≠ 0 → f w = g w) (v : E3) {w : E3} (hw : w.1 ≠ 0) :
    fderiv ℝ f w v = fderiv ℝ g w v := by
  have : f =ᶠ[𝓝 w] g := by
    filter_upwards [(isOpen_ne_fun continuous_fst continuous_const).mem_nhds hw] with z hz using h z hz
  rw [this.fderiv_eq]
lemma d_swap (hf : Sm f) (v v' : E3) {w : E3} (hw : w.1 ≠ 0) :
    fderiv ℝ (fun z => fderiv ℝ f z v) w v' = fderiv ℝ (fun z => fderiv ℝ f z v') w v := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) w :=
    ((hf w hw).fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)
  have h2 : ∀ v, fderiv ℝ (fun z => fderiv ℝ f z v) w = (fderiv ℝ (fderiv ℝ f) w).flip v := fun v => by
    rw [fderiv_clm_apply h1 (differentiableAt_const v)]; exact ContinuousLinearMap.ext fun z => by simp
  rw [h2, h2]
  exact (((hf w hw).of_le (m := ((2 : ℕ) : WithTop ℕ∞)) ((fun n : ℕ => by exact_mod_cast le_top : ∀ n : ℕ, (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)) 2)).isSymmSndFDerivAt (by simp)) v' v
theorem solve_from {u : E3 → ℝ} (hu : TS 4 u) {m : ℕ} {t : (E3 → ℝ) × (E3 → ℝ) × (E3 → ℝ)}
    (base : Appr u (fun w => √(1 + dY u w ^ 2)) m t) : ∃ η X G : E3 → ℝ, TS 4 η ∧ TS 7 X ∧ TS 6 G ∧
    TS 1 (fun w => dY η w - √(1 + dY u w ^ 2)) ∧
    (∀ N, TS N (R1 u η X G) ∧ TS N (R2 u η X G) ∧ TS N (R3 u η X G)) ∧
    TS (m + 5) (fun w => η w - t.1 w) ∧ TS (m + 7) (fun w => X w - t.2.1 w) ∧ TS (m + 6) (fun w => G w - t.2.2 w) := by
  have hs : ContDiff ℝ ∞ (fun z : ℝ => √(1 + z ^ 2)) :=
    (contDiff_const.add (contDiff_id.pow 2)).sqrt fun z => by simp only [id]; positivity
  have h1 : TS 0 (dY u) := hu.dY
  have hh : TS 0 (fun w => √(1 + dY u w ^ 2)) := h1.comp0 (φ := fun z => √(1 + z ^ 2)) hs
  have hq : TS 0 (fun w => (√(1 + dY u w ^ 2))⁻¹) :=
    h1.comp0 (φ := fun z => (√(1 + z ^ 2))⁻¹) (hs.inv fun z => by positivity)
  set h : E3 → ℝ := fun w => √(1 + dY u w ^ 2)
  choose! D d1 d2 d3 d4 using fun n t => Appr.step (u := u) (h := h) hq
    (fun w => mul_inv_cancel₀ (by positivity)) (n := n) (t := t)
  let T : ℕ → (E3 → ℝ) × (E3 → ℝ) × (E3 → ℝ) := fun n => Nat.rec t
    (fun n t => (fun w => t.1 w + (D (m + n) t).1 w, fun w => t.2.1 w + (D (m + n) t).2.1 w,
      fun w => t.2.2 w + (D (m + n) t).2.2 w)) n
  have hT : ∀ n, Appr u h (m + n) (T n) := fun n => by
    induction n with
    | zero => exact base
    | succ n ih => exact d4 _ _ ih
  have s : ∀ n w, (T n).1 w = t.1 w + ∑ k ∈ Finset.range n, (D (m + k) (T k)).1 w ∧
      (T n).2.1 w = t.2.1 w + ∑ k ∈ Finset.range n, (D (m + k) (T k)).2.1 w ∧
      (T n).2.2 w = t.2.2 w + ∑ k ∈ Finset.range n, (D (m + k) (T k)).2.2 w := fun n w => by
    induction n with
    | zero => simp [T]
    | succ n ih =>
      simp only [Finset.sum_range_succ, ← add_assoc, ← ih.1, ← ih.2.1, ← ih.2.2]
      exact ⟨rfl, rfl, rfl⟩
  obtain ⟨A, hA⟩ := borel fun n => (d1 _ _ (hT n)).mono (by omega : n ≤ m + n + 5)
  obtain ⟨B, hB⟩ := borel fun n => (d2 _ _ (hT n)).mono (by omega : n ≤ m + n + 7)
  obtain ⟨C, hC⟩ := borel fun n => (d3 _ _ (hT n)).mono (by omega : n ≤ m + n + 6)
  have a0 : TS (m + 5) A := ((hA (m + 5)).add (TS.sum (Finset.range (m + 5)) fun k _ =>
    (d1 _ _ (hT k)).mono (by omega : m + 5 ≤ m + k + 5))).congr fun w _ => by simp
  have b0 : TS (m + 7) B := ((hB (m + 7)).add (TS.sum (Finset.range (m + 7)) fun k _ =>
    (d2 _ _ (hT k)).mono (by omega : m + 7 ≤ m + k + 7))).congr fun w _ => by simp
  have c0 : TS (m + 6) C := ((hC (m + 6)).add (TS.sum (Finset.range (m + 6)) fun k _ =>
    (d3 _ _ (hT k)).mono (by omega : m + 6 ≤ m + k + 6))).congr fun w _ => by simp
  refine ⟨fun w => t.1 w + A w, fun w => t.2.1 w + B w, fun w => t.2.2 w + C w,
    base.η.add (a0.mono (by omega)), base.X.add (b0.mono (by omega)), base.G.add (c0.mono (by omega)), ?_,
    fun N => ?_, by simpa using a0, by simpa using b0, by simpa using c0⟩
  · refine (base.h.add ((a0.dY (N := m + 1)).mono (by omega : 1 ≤ m + 1))).congr fun w hw => ?_
    simp only [dY_add base.η a0 hw]; ring
  · have e1 : (fun w => t.1 w + A w) = fun w => (T (N + 7)).1 w +
        (A w - ∑ k ∈ Finset.range (N + 7), (D (m + k) (T k)).1 w) := by ext w; rw [(s (N + 7) w).1]; ring
    have e2 : (fun w => t.2.1 w + B w) = fun w => (T (N + 7)).2.1 w +
        (B w - ∑ k ∈ Finset.range (N + 7), (D (m + k) (T k)).2.1 w) := by ext w; rw [(s (N + 7) w).2.1]; ring
    have e3 : (fun w => t.2.2 w + C w) = fun w => (T (N + 7)).2.2 w +
        (C w - ∑ k ∈ Finset.range (N + 7), (D (m + k) (T k)).2.2 w) := by ext w; rw [(s (N + 7) w).2.2]; ring
    have H := hT (N + 7)
    have a := (hA (N + 7)).mono (by omega : N + 5 ≤ N + 7)
    have b := hB (N + 7)
    have c := (hC (N + 7)).mono (by omega : N + 6 ≤ N + 7)
    obtain ⟨c1, c2, c3⟩ := change N H.h H.η H.X H.G a b c
    rw [e1, e2, e3]
    refine ⟨((c1.mono (by omega : N ≤ _)).add ((H.r1.mono (by omega : N ≤ _)).sub
      (((hh.smul 2).m (a.dY (N := N + 1)) (by omega : N ≤ _))))).congr fun w _ => ?_,
      ((c2.mono (by omega : N ≤ _)).add ((H.r2.mono (by omega : N ≤ _)).sub
      ((b.dY (N := N + 3)).mono (by omega : N ≤ _)))).congr fun w _ => ?_,
      ((c3.mono (by omega : N ≤ _)).add (((H.r3.mono (by omega : N ≤ _)).sub
      ((c.smul 2).mono (by omega : N ≤ _))).sub
      (((b.dX (N := N + 6)).smul 2).mono (by omega : N ≤ _)))).congr fun w _ => ?_⟩ <;> ring
def h0 (u : E3 → ℝ) (w : E3) : ℝ := √(1 + dY u w ^ 2)
def X0 (u : E3 → ℝ) : E3 → ℝ := I fun w => dX u w * dY u w - dX (I (h0 u)) w * h0 u w
def G0 (u : E3 → ℝ) (w : E3) : ℝ := 1 / 2 * (dX u w * dX u w - dX (I (h0 u)) w * dX (I (h0 u)) w) - dX (X0 u) w
lemma ts_h0 {u : E3 → ℝ} (hu : TS 4 u) : TS 0 (h0 u) :=
  (hu.dY (N := 0)).comp0 (φ := fun z => √(1 + z ^ 2)) ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun z => by
    simp only [id]; positivity)
lemma ts_X0' {u : E3 → ℝ} (hu : TS 4 u) : TS 3 (fun w => dX u w * dY u w - dX (I (h0 u)) w * h0 u w) :=
  ((hu.dX (N := 3)).m (hu.dY (N := 0)) le_rfl).sub (((ts_h0 hu).I.dX (N := 3)).m (ts_h0 hu) le_rfl)
lemma ts_X0 {u : E3 → ℝ} (hu : TS 4 u) : TS 7 (X0 u) := (ts_X0' hu).I
lemma ts_G0 {u : E3 → ℝ} (hu : TS 4 u) : TS 6 (G0 u) :=
  ((((hu.dX (N := 3)).m (hu.dX (N := 3)) le_rfl).sub (((ts_h0 hu).I.dX (N := 3)).m
    ((ts_h0 hu).I.dX (N := 3)) le_rfl)).smul _).sub (ts_X0 hu).dX
lemma base3 {u : E3 → ℝ} (hu : TS 4 u) : Appr u (fun w => √(1 + dY u w ^ 2)) 3 (I (h0 u), X0 u, G0 u) := by
  have hh := ts_h0 hu
  have hη : TS 4 (I (h0 u)) := hh.I
  have hX := ts_X0 hu
  have hG := ts_G0 hu
  have a : TS 3 (dY (X0 u)) := hX.dY
  have c : TS 6 (dX (X0 u)) := hX.dX
  have d : TS 3 (dX (I (h0 u))) := hη.dX
  have g : TS 2 (dY (G0 u)) := hG.dY
  have k : TS 5 (dX (G0 u)) := hG.dX
  have he : TS 0 (fun w : E3 => w.2) := .smooth contDiff_snd
  have x : TS 0 (fun w => exp (2 * G0 u w)) :=
    hG.comp0 (φ := fun z => exp (2 * z)) (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  obtain ⟨x1, x2⟩ := exp2 hG
  have hsq : ∀ w, h0 u w ^ 2 = 1 + dY u w ^ 2 := fun w => Real.sq_sqrt (by positivity)
  refine ⟨hη, hX, hG, TS.zero.congr fun w hw => ?_, ?_, ?_, ?_⟩
  · simp only [dY_I hh hw]; simp [h0]
  · refine (((he.m (g.m g (by omega : 4 ≤ _)) (by omega : 4 ≤ _)).add
      (x.m (a.m a (by omega : 4 ≤ _)) (by omega : 4 ≤ _))).add
      (x1.m (hh.m hh le_rfl) (by omega : 4 ≤ _))).neg.congr fun w hw => ?_
    simp only [R1, dY_I hh hw]; linear_combination -(hsq w)
  · refine (((he.m (k.m g (by omega : 6 ≤ _)) (by omega : 6 ≤ _)).add
      (x1.m (a.add (d.m hh le_rfl)) (by omega : 6 ≤ _))).add
      (x.m (c.m a (by omega : 6 ≤ _)) (by omega : 6 ≤ _))).neg.congr fun w hw => ?_
    simp only [R2, dY_I hh hw]
    have : dY (X0 u) w = _ := dY_I (ts_X0' hu) hw
    linear_combination -this
  · refine ((((x2.mono (by omega : 9 ≤ _)).add (c.m c (by omega : 9 ≤ _))).add
      (he.m (k.m k (by omega : 9 ≤ _)) (by omega : 9 ≤ _))).add (x1.m (((c.smul 2).mono (by omega : 3 ≤ 6)).add
      ((c.m c (by omega : 3 ≤ _)).add (d.m d (by omega : 3 ≤ _)))) (by omega : 9 ≤ _))).neg.congr fun w _ => ?_
    have : G0 u w = 1 / 2 * (dX u w * dX u w - dX (I (h0 u)) w * dX (I (h0 u)) w) - dX (X0 u) w := rfl
    simp only [R3]
    linear_combination -2 * this
theorem solve' {u : E3 → ℝ} (hu : TS 4 u) : ∃ η X G : E3 → ℝ, TS 4 η ∧ TS 7 X ∧ TS 6 G ∧
    TS 1 (fun w => dY η w - √(1 + dY u w ^ 2)) ∧
    (∀ N, TS N (R1 u η X G) ∧ TS N (R2 u η X G) ∧ TS N (R3 u η X G)) ∧
    TS 8 (fun w => η w - I (h0 u) w) ∧ TS 10 (fun w => X w - X0 u w) ∧ TS 9 (fun w => G w - G0 u w) :=
  solve_from hu (base3 hu)
lemma d_smul (c : ℝ) (hf : Sm f) (v : E3) {w : E3} (hw : w.1 ≠ 0) :
    fderiv ℝ (fun w => c * f w) w v = c * fderiv ℝ f w v := by
  rw [fderiv_const_mul (hf.df hw)]; simp
lemma h0_sq (u : E3 → ℝ) (z : E3) : h0 u z * h0 u z = 1 + dY u z * dY u z := by
  rw [← pow_two, ← pow_two]; exact Real.sq_sqrt (by positivity)
lemma h0_d {u : E3 → ℝ} (hu : TS 4 u) (v : E3) {z : E3} (hz : z.1 ≠ 0) :
    h0 u z * fderiv ℝ (h0 u) z v = dY u z * fderiv ℝ (dY u) z v := by
  have sH : Sm (h0 u) := (ts_h0 hu).sm
  have s2 : Sm (dY u) := hu.sm.d _
  have e1 := d_congr (f := fun z => h0 u z * h0 u z - dY u z * dY u z) (g := fun _ => 1)
    (fun z _ => by rw [h0_sq]; ring) v hz
  rw [d_sub (sH.mul sH) (s2.mul s2) v hz, d_mul sH sH v hz, d_mul s2 s2 v hz] at e1
  simp at e1
  linarith
theorem key {u : E3 → ℝ} (hu : TS 4 u) {w : E3} (hw : w.1 ≠ 0) :
    h0 u w * dY (dY (G0 u)) w - dY (G0 u) w * dY (h0 u) w =
      -(dX (dX u) w * dY (dY u) w - dX (dY u) w ^ 2) / h0 u w := by
  have hh := ts_h0 hu
  have sH : Sm (h0 u) := hh.sm
  have sE : Sm (I (h0 u)) := hh.I.sm
  have sX : Sm (X0 u) := (ts_X0 hu).sm
  have s1 : Sm (dX u) := hu.sm.d _
  have s2 : Sm (dY u) := hu.sm.d _
  have sE1 : Sm (dX (I (h0 u))) := sE.d _
  have a : ∀ z : E3, z.1 ≠ 0 → dY (dX (I (h0 u))) z = dX (h0 u) z := fun z hz =>
    (d_swap sE ((1, 0), 0) ((0, 1), 0) hz).trans (d_congr (fun z hz => dY_I hh hz) _ hz)
  have b : ∀ z : E3, z.1 ≠ 0 → dY (dX u) z = dX (dY u) z := fun z hz => d_swap hu.sm ((1, 0), 0) ((0, 1), 0) hz
  have c : ∀ z : E3, z.1 ≠ 0 → dY (G0 u) z = dX (dX (I (h0 u))) z * h0 u z - dX (dX u) z * dY u z := fun z hz => by
    have e1 : dY (G0 u) z = _ := d_sub (f := fun w => 1 / 2 * (dX u w * dX u w - dX (I (h0 u)) w * dX (I (h0 u)) w))
      (fun z hz => contDiffAt_const.mul (((s1.mul s1) z hz).sub ((sE1.mul sE1) z hz))) (sX.d ((1, 0), 0)) ((0, 1), 0) hz
    have e2 := d_smul (1 / 2) (f := fun w => dX u w * dX u w - dX (I (h0 u)) w * dX (I (h0 u)) w)
      (fun z hz => ((s1.mul s1) z hz).sub ((sE1.mul sE1) z hz)) ((0, 1), 0) hz
    have e3 := d_sub (s1.mul s1) (sE1.mul sE1) ((0, 1), 0) hz
    have e4 := d_mul s1 s1 ((0, 1), 0) hz
    have e5 := d_mul sE1 sE1 ((0, 1), 0) hz
    have e6 := (d_swap sX ((1, 0), 0) ((0, 1), 0) hz).trans (d_congr (fun z hz => dY_I (ts_X0' hu) hz) _ hz)
    have e7 := d_sub (s1.mul s2) (sE1.mul sH) ((1, 0), 0) hz
    have e8 := d_mul s1 s2 ((1, 0), 0) hz
    have e9 := d_mul sE1 sH ((1, 0), 0) hz
    have a := a z hz
    have b := b z hz
    simp only [dX, dY] at *
    rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, a, b]; ring
  have d : dY (dY (G0 u)) w = dX (dX (I (h0 u))) w * dY (h0 u) w + h0 u w * dX (dX (h0 u)) w -
      (dX (dX u) w * dY (dY u) w + dY u w * dX (dX (dY u)) w) := by
    have e1 := d_congr c ((0, 1), 0) hw
    have e2 := d_sub ((sE1.d ((1, 0), 0)).mul sH) ((s1.d ((1, 0), 0)).mul s2) ((0, 1), 0) hw
    have e3 := d_mul (sE1.d ((1, 0), 0)) sH ((0, 1), 0) hw
    have e4 := d_mul (s1.d ((1, 0), 0)) s2 ((0, 1), 0) hw
    have e5 := (d_swap sE1 ((1, 0), 0) ((0, 1), 0) hw).trans (d_congr a _ hw)
    have e6 := (d_swap s1 ((1, 0), 0) ((0, 1), 0) hw).trans (d_congr b _ hw)
    simp only [dX, dY] at *
    rw [e1, e2, e3, e4, e5, e6]
  have ex : h0 u w * dX (h0 u) w = dY u w * dX (dY u) w := h0_d hu _ hw
  have ey : h0 u w * dY (h0 u) w = dY u w * dY (dY u) w := h0_d hu _ hw
  have exx : h0 u w * dX (dX (h0 u)) w + dX (h0 u) w * dX (h0 u) w =
      dY u w * dX (dX (dY u)) w + dX (dY u) w * dX (dY u) w := by
    have := d_congr (fun z hz => h0_d hu ((1, 0), 0) hz) ((1, 0), 0) hw
    rwa [d_mul sH (sH.d _) _ hw, d_mul s2 (s2.d _) _ hw] at this
  have hp : h0 u w ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [eq_div_iff hp, d, c w hw]
  linear_combination h0 u w ^ 2 * exx - (h0 u w * dX (h0 u) w + dY u w * dX (dY u) w) * ex +
    dX (dX u) w * dY u w * ey + (dX (dY u) w ^ 2 - dX (dX u) w * dY (dY u) w) * h0_sq u w
lemma TS.y4 (hf : TS N f) : TS N (fun w => w.1.1 ^ 4 * TwoScale.dY f w) := by
  have h4 : TS 4 (fun w => w.1.1 ^ 4) :=
    ⟨⟨fun _ => 1, contDiff_const, fun w _ => by simp⟩, fun _ _ => ⟨_, cx.pow 4, fun _ _ => rfl⟩⟩
  refine ((h4.m hf (by omega : N + 4 ≤ _)).dY).congr fun w hw => ?_
  have h := d_mul h4.sm hf.sm ((0, 1), 0) hw
  have dx := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt (x := w)
  have h2 : _root_.fderiv ℝ (fun w : E3 => w.1.1 ^ 4) w ((0, 1), 0) = 0 :=
    (congrArg (· (((0, 1), 0) : E3)) (dx.pow 4).fderiv).trans (by simp)
  rw [h2, mul_zero, add_zero] at h
  exact h.symm
def Jc (η X : E3 → ℝ) (w : E3) : ℝ := (1 + dX X w) * dY η w - dY X w * dX η w
def Pc (η G : E3 → ℝ) (w : E3) : ℝ := dY η w * dX G w - dX η w * dY G w
def Sc (X G : E3 → ℝ) (w : E3) : ℝ := (1 + dX X w) * dY G w - dY X w * dX G w
variable {u η X G : E3 → ℝ}
lemma ts_J (hη : TS 4 η) (hX : TS 7 X) : TS 0 (Jc η X) :=
  (((TS.const 1).add ((hX.dX (N := 6)).mono (Nat.zero_le _))).m (hη.dY (N := 0)) le_rfl).sub
    ((hX.dY (N := 3)).m (hη.dX (N := 3)) (Nat.zero_le _))
lemma ts_P (hη : TS 4 η) (hG : TS 6 G) : TS 5 (Pc η G) :=
  ((hη.dY (N := 0)).m (hG.dX (N := 5)) (by norm_num)).sub ((hη.dX (N := 3)).m (hG.dY (N := 2)) le_rfl)
lemma ts_S (hX : TS 7 X) (hG : TS 6 G) : TS 2 (Sc X G) :=
  (((TS.const 1).add ((hX.dX (N := 6)).mono (Nat.zero_le _))).m (hG.dY (N := 2)) (by norm_num)).sub
    ((hX.dY (N := 3)).m (hG.dX (N := 5)) (by norm_num))
lemma ts_J' (hu : TS 4 u) (hη : TS 4 η) (hX : TS 7 X) (h1 : TS 8 (fun w => η w - I (h0 u) w)) :
    TS 4 (fun w => Jc η X w - h0 u w) := by
  refine (((h1.dY (N := 4)).add ((hX.dX (N := 6)).m (hη.dY (N := 0)) (by norm_num))).sub
    ((hX.dY (N := 3)).m (hη.dX (N := 3)) (by norm_num))).congr fun w hw => ?_
  have e1 : dY (fun w => η w - I (h0 u) w) w = dY η w - dY (I (h0 u)) w := d_sub hη.sm (ts_h0 hu).I.sm _ hw
  rw [e1, dY_I (ts_h0 hu) hw, Jc]; ring
lemma yy (hu : TS 4 u) (hη : TS 4 η) (hX : TS 7 X) (hG : TS 6 G) (h1 : TS 8 (fun w => η w - I (h0 u) w))
    (h2 : TS 9 (fun w => G w - G0 u w)) : TS 4 (fun w => w.1.1 ^ 4 * (Jc η X w * dY (dY G) w -
      Pc η G w * dY (dY X) w - Sc X G w * dY (dY η) w +
      (dX (dX u) w * dY (dY u) w - dX (dY u) w ^ 2) / h0 u w)) := by
  have hh := ts_h0 hu
  have g0 := (ts_G0 hu).dY (N := 2)
  have e1 : ∀ w : E3, w.1 ≠ 0 → dY (fun w => η w - I (h0 u) w) w = dY η w - h0 u w := fun w hw => by
    have := d_sub hη.sm hh.I.sm ((0, 1), 0) hw
    rw [← dY_I hh hw]; exact this
  have e2 : ∀ w : E3, w.1 ≠ 0 → dY (fun w => G w - G0 u w) w = dY G w - dY (G0 u) w := fun w hw =>
    d_sub hG.sm (ts_G0 hu).sm _ hw
  have a1 : TS 4 (fun w => dY η w - h0 u w) := (h1.dY (N := 4)).congr fun w hw => (e1 w hw).symm
  have a2 : TS 5 (fun w => dY G w - dY (G0 u) w) := (h2.dY (N := 5)).congr fun w hw => (e2 w hw).symm
  have a3 : TS 5 (fun w => Sc X G w - dY (G0 u) w) := ((a2.add ((hX.dX (N := 6)).m (hG.dY (N := 2))
    (by norm_num))).sub ((hX.dY (N := 3)).m (hG.dX (N := 5)) (by norm_num))).congr fun w _ => by rw [Sc]; ring
  refine (((((ts_J' hu hη hX h1).m (hG.dY (N := 2)).y4 (by norm_num : 4 ≤ _)).add
    (hh.m a2.y4 (by norm_num : 4 ≤ _))).sub ((ts_P hη hG).m (hX.dY (N := 3)).y4 (by norm_num : 4 ≤ _))).sub
    ((a3.m (hη.dY (N := 0)).y4 (by norm_num : 4 ≤ _)).add (g0.m a1.y4 (by norm_num : 4 ≤ _)))).congr fun w hw => ?_
  have b1 : dY (fun w => dY G w - dY (G0 u) w) w = dY (dY G) w - dY (dY (G0 u)) w :=
    d_sub (hG.sm.d _) ((ts_G0 hu).sm.d _) _ hw
  have b2 : dY (fun w => dY η w - h0 u w) w = dY (dY η) w - dY (h0 u) w := d_sub (hη.sm.d _) hh.sm _ hw
  have k := key hu hw
  rw [neg_div] at k
  simp only [b1, b2]
  linear_combination w.1.1 ^ 4 * k
lemma xx (hη : TS 4 η) (hX : TS 7 X) (hG : TS 6 G) : TS 0 (fun w => Jc η X w * dX (dX G) w -
    Pc η G w * dX (dX X) w - Sc X G w * dX (dX η) w) :=
  (((ts_J hη hX).m ((hG.dX (N := 5)).dX (N := 4)) (Nat.zero_le _)).sub ((ts_P hη hG).m
    ((hX.dX (N := 6)).dX (N := 5)) (Nat.zero_le _))).sub ((ts_S hX hG).m ((hη.dX (N := 3)).dX (N := 2)) (Nat.zero_le _))
lemma xy (hη : TS 4 η) (hX : TS 7 X) (hG : TS 6 G) : TS 0 (fun w => Jc η X w * dX (dY G) w -
    Pc η G w * dX (dY X) w - Sc X G w * dX (dY η) w) := by
  have hS := ts_S hX hG
  have hy := hη.dY (N := 0)
  refine ((((ts_J hη hX).m ((hG.dY (N := 2)).dX (N := 1)) (Nat.zero_le _)).sub ((ts_P hη hG).m
    ((hX.dY (N := 3)).dX (N := 2)) (Nat.zero_le _))).sub ((((hS.m hy le_rfl).dX (N := 1)).sub
    (hy.m (hS.dX (N := 1)) (by norm_num : 1 ≤ _))).mono (Nat.zero_le _))).congr fun w hw => ?_
  have h : dX (fun w => Sc X G w * dY η w) w = _ := d_mul hS.sm hy.sm _ hw
  rw [h]; simp only [dX]; ring
lemma TS.small (hf : TS 1 f) (e0 : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r0 > 0, ∀ w : E3, w.1 ≠ 0 → ‖w.1‖ ≤ r0 → |w.2| ≤ e0 → |f w| ≤ ε := by
  obtain ⟨c, hc, h⟩ := hf.bd (K := 1) le_rfl (by intro k hk; omega) (max 1 e0)
  refine ⟨min 1 (ε / (c + 1)), by positivity, fun w hw hr he => ?_⟩
  refine (h w (max_le_max (hr.trans (min_le_left _ _)) he) hw).trans ?_
  have a := hr.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at a
  nlinarith [norm_nonneg w.1]
lemma quad {J A B D c1 c2 K : ℝ} (hJ : 1 / 2 ≤ J) (h1 : |J * A| ≤ c1) (h2 : |J * B| ≤ c2) (h3 : J * D ≤ K)
    (hK : 0 ≤ K) (a b : ℝ) : A * a ^ 2 + 2 * B * (a * b) + D * b ^ 2 ≤ 2 * (c1 + c2 + K) * (a ^ 2 + b ^ 2) := by
  have hc1 := (abs_nonneg _).trans h1
  have hc2 := (abs_nonneg _).trans h2
  have h0 : 0 < J := by linarith
  have k : ∀ {t c : ℝ}, J * t ≤ c → 0 ≤ c → t ≤ 2 * c := fun {t c} h hc => by
    by_contra hlt
    have := mul_lt_mul_of_pos_left (not_le.1 hlt) h0
    nlinarith
  have k1 := k (abs_le.1 h1).2 hc1
  have k3 := k h3 hK
  rw [abs_mul, abs_of_pos h0] at h2
  have k2 := k h2 hc2
  have h4 : B * (2 * (a * b)) ≤ 2 * c2 * (a ^ 2 + b ^ 2) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul k2 ?_ (abs_nonneg _) (by positivity)
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a + b), sq_nonneg (a - b)]
  nlinarith [mul_le_mul_of_nonneg_right k1 (sq_nonneg a), mul_le_mul_of_nonneg_right k3 (sq_nonneg b),
    mul_nonneg hc1 (sq_nonneg b), mul_nonneg hK (sq_nonneg a)]
lemma yb (hu : TS 4 u) (hη : TS 4 η) (hX : TS 7 X) (hG : TS 6 G)
    (h1 : TS 8 (fun w => η w - I (h0 u) w)) (h2 : TS 9 (fun w => G w - G0 u w))
    (hd : ∀ w : E3, |w.1.2| < 2 * w.1.1 ^ 4 → dX (dY u) w ^ 2 ≤ dX (dX u) w * dY (dY u) w) (R : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ w : E3, ‖w‖ ≤ R → w.1 ≠ 0 →
      Jc η X w * dY (dY G) w - Pc η G w * dY (dY X) w - Sc X G w * dY (dY η) w ≤ K := by
  obtain ⟨c3, hc3, k3⟩ := (yy hu hη hX hG h1 h2).ib R
  obtain ⟨m1, hm1, l1⟩ := (ts_J hη hX).bd (K := 0) le_rfl (by simp) R
  obtain ⟨m2, hm2, l2⟩ := (ts_P hη hG).bd (K := 0) (Nat.zero_le _) (by simp) R
  obtain ⟨m3, hm3, l3⟩ := (ts_S hX hG).bd (K := 0) (Nat.zero_le _) (by simp) R
  obtain ⟨n1, hn1, o1⟩ := (hG.dY (N := 2)).ob ((0, 1), 0) R
  obtain ⟨n2, hn2, o2⟩ := (hX.dY (N := 3)).ob ((0, 1), 0) R
  obtain ⟨n3, hn3, o3⟩ := (hη.dY (N := 0)).ob ((0, 1), 0) R
  refine ⟨c3 + (m1 * n1 + m2 * n2 + m3 * n3), by positivity, fun w hR hw => ?_⟩
  by_cases hy : |w.1.2| < 2 * w.1.1 ^ 4
  · have h4 := pos_of hy
    have := (abs_le.1 (k3 w hR hy)).2
    rw [pow_abs, abs_of_pos h4, mul_comm c3] at this
    have := le_of_mul_le_mul_left this h4
    have h5 : 0 ≤ (dX (dX u) w * dY (dY u) w - dX (dY u) w ^ 2) / h0 u w :=
      div_nonneg (sub_nonneg.2 (hd w hy)) (Real.sqrt_nonneg _)
    have : 0 ≤ m1 * n1 + m2 * n2 + m3 * n3 := by positivity
    linarith
  · have l1 := l1 w hR hw
    have l2 := l2 w hR hw
    have l3 := l3 w hR hw
    simp only [pow_zero, mul_one] at l1 l2 l3
    have q1 : |Jc η X w * dY (dY G) w| ≤ m1 * n1 := by
      rw [abs_mul]; exact mul_le_mul l1 (o1 w hR hw hy) (abs_nonneg _) hm1
    have q2 : |Pc η G w * dY (dY X) w| ≤ m2 * n2 := by
      rw [abs_mul]; exact mul_le_mul l2 (o2 w hR hw hy) (abs_nonneg _) hm2
    have q3 : |Sc X G w * dY (dY η) w| ≤ m3 * n3 := by
      rw [abs_mul]; exact mul_le_mul l3 (o3 w hR hw hy) (abs_nonneg _) hm3
    linarith [(abs_le.1 q1).2, (abs_le.1 q2).1, (abs_le.1 q3).1]
theorem hess_upper (hu : TS 4 u) (hη : TS 4 η) (hX : TS 7 X) (hG : TS 6 G)
    (h1 : TS 8 (fun w => η w - I (h0 u) w)) (h2 : TS 9 (fun w => G w - G0 u w))
    (hd : ∀ w : E3, |w.1.2| < 2 * w.1.1 ^ 4 → dX (dY u) w ^ 2 ≤ dX (dX u) w * dY (dY u) w) (e0 : ℝ) :
    ∃ r0 > 0, ∃ C, ∀ w : E3, w.1 ≠ 0 → ‖w.1‖ ≤ r0 → |w.2| ≤ e0 → 1 / 2 ≤ Jc η X w ∧
      ∀ p q, p * (1 + dX X w) + q * dX η w = dX G w → p * dY X w + q * dY η w = dY G w → ∀ a b : ℝ,
        (dX (dX G) w - p * dX (dX X) w - q * dX (dX η) w) * a ^ 2 +
        2 * (dX (dY G) w - p * dX (dY X) w - q * dX (dY η) w) * (a * b) +
        (dY (dY G) w - p * dY (dY X) w - q * dY (dY η) w) * b ^ 2 ≤ C * (a ^ 2 + b ^ 2) := by
  obtain ⟨r, hr, h3⟩ := ((ts_J' hu hη hX h1).mono (by norm_num : 1 ≤ 4)).small e0 one_half_pos
  obtain ⟨c1, -, k1⟩ := (xx hη hX hG).bd (K := 0) le_rfl (by simp) (max 1 e0)
  obtain ⟨c2, -, k2⟩ := (xy hη hX hG).bd (K := 0) le_rfl (by simp) (max 1 e0)
  obtain ⟨K, hK, k3⟩ := yb hu hη hX hG h1 h2 hd (max 1 e0)
  refine ⟨min 1 r, by positivity, 2 * (c1 + c2 + K), fun w hw hz he => ?_⟩
  have hR : ‖w‖ ≤ max 1 e0 := max_le_max (hz.trans (min_le_left _ _)) he
  have hJ : 1 / 2 ≤ Jc η X w := by
    have a1 := (abs_le.1 (h3 w hw (hz.trans (min_le_right _ _)) he)).1
    have a2 : 1 ≤ h0 u w := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (dY u w)])
    linarith
  refine ⟨hJ, fun p q e1 e2 a b => ?_⟩
  have hp : Pc η G w = p * Jc η X w := by rw [Jc, Pc, ← e1, ← e2]; ring
  have hq : Sc X G w = q * Jc η X w := by rw [Jc, Sc, ← e1, ← e2]; ring
  have k1 := k1 w hR hw
  have k2 := k2 w hR hw
  have k3 := k3 w hR hw
  simp only [pow_zero, mul_one, hp, hq] at k1 k2 k3
  refine quad hJ ?_ ?_ ?_ hK a b
  · convert k1 using 2; ring
  · convert k2 using 2; ring
  · convert k3 using 1; ring
lemma Sm.y (hf : Sm f) {x : ℝ} (hx : x ≠ 0) (e t : ℝ) :
    HasDerivAt (fun t => f ((x, t), e)) (dY f ((x, t), e)) t :=
  (hf.df (w := ((x, t), e)) fun h => hx (congrArg Prod.fst h)).hasFDerivAt.comp_hasDerivAt t
    (((hasDerivAt_const t x).prodMk (hasDerivAt_id t)).prodMk (hasDerivAt_const t e))
lemma G0y (hu : TS 4 u) (ho : ∀ w : E3, ∀ σ : ℝ, σ * σ = 1 → w.1.1 ^ 4 < σ * w.1.2 → dY (dY u) w = 0 ∧ dX (dY u) w = 0)
    (R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ w : E3, ‖w‖ ≤ R → w.1.1 ≠ 0 → |dY (G0 u) w| ≤ C * |w.1.1| ^ 2 := by
  have sG := (ts_G0 hu).sm
  obtain ⟨C, hC, k⟩ := ((ts_G0 hu).dY (N := 2)).ib (2 * R)
  refine ⟨C, hC, fun w hw hx => ?_⟩
  obtain ⟨⟨x, y⟩, e⟩ := w
  have hR := (norm_nonneg _).trans hw
  have hx1 : |x| ≤ R := ((norm_fst_le (x, y)).trans (norm_fst_le ((x, y), e))).trans hw
  have hy1 : |y| ≤ R := ((norm_snd_le (x, y)).trans (norm_fst_le ((x, y), e))).trans hw
  have he1 : |e| ≤ R := (norm_snd_le ((x, y), e)).trans hw
  by_cases hy : |y| < 2 * x ^ 4
  · exact k _ (by linarith) hy
  obtain ⟨σ, hσ, h4⟩ := sg (w := ((x, y), e)) (fun h => hx (congrArg Prod.fst h)) hy
  simp only at h4 hx ⊢
  have hx4 : 0 < x ^ 4 := by positivity
  have hs : |σ| = 1 := by nlinarith [abs_mul_abs_self σ, abs_nonneg σ]
  have key0 : ∀ t ∈ uIcc (σ * (3 / 2 * x ^ 4)) y, dY (dY (G0 u)) ((x, t), e) = 0 := by
    intro t ht
    have h5 : x ^ 4 < σ * t := by
      rcases mul_self_eq_one_iff.1 hσ with rfl | rfl <;> rcases mem_uIcc.1 ht with h | h <;> linarith
    have hz : (((x, t), e) : E3).1 ≠ 0 := fun h => hx (congrArg Prod.fst h)
    obtain ⟨o1, o2⟩ := ho ((x, t), e) σ hσ h5
    have hp : h0 u ((x, t), e) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    have e1 : h0 u ((x, t), e) * dY (h0 u) ((x, t), e) = dY u ((x, t), e) * dY (dY u) ((x, t), e) := h0_d hu _ hz
    have e2 := key hu hz
    rw [o1, mul_zero] at e1
    rw [(mul_eq_zero.1 e1).resolve_left hp, o1, o2] at e2
    simpa [hp] using e2
  have h6 := (convex_uIcc (σ * (3 / 2 * x ^ 4)) y).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
    (f := fun t => dY (G0 u) ((x, t), e)) (fun t _ => ((sG.d ((0, 1), 0)).y hx e t).hasDerivWithinAt)
    (fun t ht => ((congrArg norm (key0 t ht)).trans norm_zero).le) left_mem_uIcc right_mem_uIcc
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h6
  have h6 : dY (G0 u) ((x, y), e) = dY (G0 u) ((x, σ * (3 / 2 * x ^ 4)), e) := h6
  rw [h6]
  have h7 : |σ * (3 / 2 * x ^ 4)| = 3 / 2 * x ^ 4 := by rw [abs_mul, hs, one_mul, abs_of_pos (by positivity)]
  have h8 : σ * y ≤ |y| := by rw [← one_mul |y|, ← hs, ← abs_mul]; exact le_abs_self _
  refine k ((x, σ * (3 / 2 * x ^ 4)), e) (max_le (max_le ?_ ?_) ?_) ?_
  · rw [Real.norm_eq_abs]; linarith
  · rw [Real.norm_eq_abs, h7]; linarith
  · rw [Real.norm_eq_abs]; linarith
  · simp only [h7]; linarith
theorem G_cube (hu : TS 4 u) (h2 : TS 9 (fun w => G w - G0 u w))
    (ho : ∀ w : E3, ∀ σ : ℝ, σ * σ = 1 → w.1.1 ^ 4 < σ * w.1.2 → dY (dY u) w = 0 ∧ dX (dY u) w = 0) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ w : E3, ‖w‖ ≤ R → w.1 ≠ 0 → |G w| ≤ C * ‖w.1‖ ^ 3 := by
  have sG := (ts_G0 hu).sm
  obtain ⟨C1, h1, k1⟩ := G0y hu ho R
  obtain ⟨C2, hc2, k2⟩ := (ts_G0 hu).ib R
  obtain ⟨C3, hc3, k3⟩ := h2.bd (K := 3) (by norm_num) (by intro k hk; omega) R
  have a : ∀ x y e : ℝ, ‖(((x, y), e) : E3)‖ ≤ R → x ≠ 0 →
      |G0 u ((x, y), e)| ≤ C2 * |x| ^ 6 + C1 * |x| ^ 2 * |y| := fun x y e hw hx => by
    have hx1 : |x| ≤ R := ((norm_fst_le (x, y)).trans (norm_fst_le ((x, y), e))).trans hw
    have hy1 : |y| ≤ R := ((norm_snd_le (x, y)).trans (norm_fst_le ((x, y), e))).trans hw
    have he1 : |e| ≤ R := (norm_snd_le ((x, y), e)).trans hw
    have h6 := (convex_uIcc 0 y).norm_image_sub_le_of_norm_hasDerivWithin_le (C := C1 * |x| ^ 2)
      (f := fun t => G0 u ((x, t), e)) (fun t _ => (sG.y hx e t).hasDerivWithinAt)
      (fun t ht => k1 ((x, t), e) (max_le (max_le hx1 (by
        have := abs_sub_left_of_mem_uIcc ht
        simp only [sub_zero] at this
        exact this.trans hy1)) he1) hx) left_mem_uIcc right_mem_uIcc
    have h7 := k2 ((x, 0), e) (max_le (max_le hx1 (by simpa using (abs_nonneg _).trans hx1)) he1)
      (by simp only [abs_zero]; positivity)
    simp only [Real.norm_eq_abs, sub_zero] at h6 h7
    have := abs_sub_abs_le_abs_sub (G0 u ((x, y), e)) (G0 u ((x, 0), e))
    linarith
  refine ⟨C2 * |R| ^ 3 + C1 + C3, by positivity, fun w hw hz => ?_⟩
  have h9 := k3 w hw hz
  obtain ⟨⟨x, y⟩, e⟩ := w
  have hx1 : |x| ≤ ‖(x, y)‖ := norm_fst_le (x, y)
  have hy1 : |y| ≤ ‖(x, y)‖ := norm_snd_le (x, y)
  have hr : ‖(x, y)‖ ≤ |R| := ((norm_fst_le ((x, y), e)).trans hw).trans (le_abs_self _)
  simp only at h9 ⊢
  have b : |G0 u ((x, y), e)| ≤ C2 * |x| ^ 6 + C1 * |x| ^ 2 * |y| := by
    by_cases hx : x = 0
    · subst hx
      have hy : y ≠ 0 := fun h => hz (by simp [h])
      have c1 : ContinuousAt (fun x : ℝ => |G0 u ((x, y), e)|) 0 := (ContinuousAt.comp (f := fun x : ℝ => (((x, y), e) : E3))
        (sG.df (w := ((0, y), e)) hz).continuousAt (by continuity : Continuous fun x : ℝ => (((x, y), e) : E3)).continuousAt).abs
      have c2 : ContinuousAt (fun x : ℝ => C2 * |x| ^ 6 + C1 * |x| ^ 2 * |y|) 0 :=
        (by continuity : Continuous fun x : ℝ => C2 * |x| ^ 6 + C1 * |x| ^ 2 * |y|).continuousAt
      refine le_of_tendsto_of_tendsto (b := 𝓝[≠] 0) (c1.tendsto.mono_left nhdsWithin_le_nhds)
        (c2.tendsto.mono_left nhdsWithin_le_nhds) ?_
      have : ∀ᶠ x : ℝ in 𝓝[≠] 0, |x| < |y| := nhdsWithin_le_nhds
        ((isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa using hy))
      filter_upwards [this, self_mem_nhdsWithin] with x h1 h2
      refine a x y e (le_trans ?_ hw) h2
      exact max_le_max (max_le (h1.le.trans (norm_snd_le ((0 : ℝ), y))) (norm_snd_le ((0 : ℝ), y))) le_rfl
    · exact a x y e hw hx
  set r := ‖(x, y)‖
  have h0 : 0 ≤ r := norm_nonneg _
  have b1 : |x| ^ 6 ≤ |R| ^ 3 * r ^ 3 := by
    rw [show 6 = 3 + 3 by norm_num, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hx1.trans hr) 3) (pow_le_pow_left₀ (abs_nonneg _) hx1 3)
      (by positivity) (by positivity)
  have b2 : |x| ^ 2 * |y| ≤ r ^ 3 := by rw [show 3 = 2 + 1 by norm_num, pow_succ r]; gcongr
  have b3 := abs_sub_abs_le_abs_sub (G ((x, y), e)) (G0 u ((x, y), e))
  nlinarith [mul_le_mul_of_nonneg_left b1 hc2, mul_le_mul_of_nonneg_left b2 h1]
lemma crease_hyp {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (ho : ∀ s, 1 ≤ |s| → Φ s = |s|) {c : ℝ}
    (hc1 : ∀ s, 0 ≤ deriv (deriv Φ) s) (hc2 : ∀ s, 0 ≤ Φ s - s * deriv Φ s)
    (hu : u = fun w => if w.1.1 = 0 then c * |w.1.2| else c * w.1.1 ^ 4 * Φ (w.1.2 / w.1.1 ^ 4)) :
    (∀ w : E3, |w.1.2| < 2 * w.1.1 ^ 4 → dX (dY u) w ^ 2 ≤ dX (dX u) w * dY (dY u) w) ∧
    ∀ w : E3, ∀ σ : ℝ, σ * σ = 1 → w.1.1 ^ 4 < σ * w.1.2 → dY (dY u) w = 0 ∧ dX (dY u) w = 0 := by
  have hd : ContDiff ℝ ∞ (deriv Φ) := (contDiff_infty_iff_deriv.1 hΦ).2
  have hdd : ContDiff ℝ ∞ (deriv (deriv Φ)) := (contDiff_infty_iff_deriv.1 hd).2
  have dx : ∀ w : E3, HasFDerivAt (fun w : E3 => w.1.1) L1 w := fun w => L1.hasFDerivAt
  let L2 : E3 →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  have dy : ∀ w : E3, HasFDerivAt (fun w : E3 => w.1.2) L2 w := fun w => L2.hasFDerivAt
  constructor
  · intro w hw
    have ho : IsOpen {w : E3 | w.1.1 ≠ 0} := isOpen_ne_fun cx.continuous continuous_const
    have hx : w.1.1 ≠ 0 := by intro h; have := pos_of hw; simp [h] at this
    have di : ∀ x : ℝ, x ≠ 0 → HasDerivAt (fun x : ℝ => (x ^ 4)⁻¹) (-(4 * x ^ 3) / (x ^ 4) ^ 2) x := fun x hx => by
      simpa using (hasDerivAt_pow 4 x).fun_inv (pow_ne_zero 4 hx)
    have ds : ∀ w : E3, w.1.1 ≠ 0 → HasFDerivAt (fun w : E3 => w.1.2 * (w.1.1 ^ 4)⁻¹)
        (w.1.2 • ((-(4 * w.1.1 ^ 3) / (w.1.1 ^ 4) ^ 2) • L1) + (w.1.1 ^ 4)⁻¹ • L2) w := fun w hx => by
      have q := (di _ hx).comp_hasFDerivAt w (dx w)
      exact (dy w).mul q
    have g0 := fun (w : E3) (hx : w.1.1 ≠ 0) => ((((dx w).pow 4).const_mul c).mul
      ((hΦ.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt w (ds w hx))).congr_of_eventuallyEq (f₁ := u) (by
        filter_upwards [ho.mem_nhds hx] with z hz
        rw [hu]; simp [if_neg hz, div_eq_mul_inv])
    have g1 : ∀ w : E3, w.1.1 ≠ 0 → dY u w = c * deriv Φ (w.1.2 * (w.1.1 ^ 4)⁻¹) := fun w hx => by
      refine (congrArg (· (((0, 1), 0) : E3)) (g0 w hx).fderiv).trans ?_
      simp [L1, L2]; field_simp
    have g2 : ∀ w : E3, w.1.1 ≠ 0 → dX u w = 4 * c * w.1.1 ^ 3 * (Φ (w.1.2 * (w.1.1 ^ 4)⁻¹) -
        w.1.2 * (w.1.1 ^ 4)⁻¹ * deriv Φ (w.1.2 * (w.1.1 ^ 4)⁻¹)) := fun w hx => by
      refine (congrArg (· (((1, 0), 0) : E3)) (g0 w hx).fderiv).trans ?_
      simp [L1, L2]; field_simp; ring
    have e1 := ((hd.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt w (ds w hx)).const_mul c
    have he1 : dY u =ᶠ[𝓝 w] fun w => c * deriv Φ (w.1.2 * (w.1.1 ^ 4)⁻¹) := by
      filter_upwards [ho.mem_nhds hx] with z hz using g1 z hz
    have he2 : dX u =ᶠ[𝓝 w] fun w => 4 * c * w.1.1 ^ 3 * (Φ (w.1.2 * (w.1.1 ^ 4)⁻¹) -
        w.1.2 * (w.1.1 ^ 4)⁻¹ * deriv Φ (w.1.2 * (w.1.1 ^ 4)⁻¹)) := by
      filter_upwards [ho.mem_nhds hx] with z hz using g2 z hz
    have e2 := (((dx w).pow 3).const_mul (4 * c)).mul (((hΦ.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt w
      (ds w hx)).sub ((ds w hx).mul ((hd.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt w (ds w hx))))
    set s := w.1.2 * (w.1.1 ^ 4)⁻¹ with hs
    have f1 : dY (dY u) w = c * deriv (deriv Φ) s / w.1.1 ^ 4 := by
      rw [dY, he1.fderiv_eq]
      refine (congrArg (· (((0, 1), 0) : E3)) e1.fderiv).trans ?_
      simp [L1, L2]; field_simp
    have f2 : dX (dY u) w = -4 * c * s * deriv (deriv Φ) s / w.1.1 := by
      rw [dX, he1.fderiv_eq]
      refine (congrArg (· (((1, 0), 0) : E3)) e1.fderiv).trans ?_
      simp [L1, L2]; rw [hs]; field_simp
    have f3 : dX (dX u) w = 4 * c * w.1.1 ^ 2 * (3 * (Φ s - s * deriv Φ s) + 4 * s ^ 2 * deriv (deriv Φ) s) := by
      rw [dX, he2.fderiv_eq]
      refine (congrArg (· (((1, 0), 0) : E3)) e2.fderiv).trans ?_
      simp [L1, L2]; rw [hs]; field_simp; ring
    rw [f1, f2, f3, ← sub_nonneg]
    have : 4 * c * w.1.1 ^ 2 * (3 * (Φ s - s * deriv Φ s) + 4 * s ^ 2 * deriv (deriv Φ) s) *
        (c * deriv (deriv Φ) s / w.1.1 ^ 4) - (-4 * c * s * deriv (deriv Φ) s / w.1.1) ^ 2 =
        12 * c ^ 2 * (Φ s - s * deriv Φ s) * deriv (deriv Φ) s / w.1.1 ^ 2 := by field_simp; ring
    rw [this]
    have := hc1 s
    have := hc2 s
    positivity
  · intro w σ hσ hw
    have hp : ∀ z : E3, z.1.1 ^ 4 < σ * z.1.2 → u z = c * σ * z.1.2 := by
      intro z hz
      have h0 : 0 ≤ z.1.1 ^ 4 := by positivity
      have hs : |σ| = 1 := by nlinarith [abs_mul_abs_self σ, abs_nonneg σ]
      have h1 : |z.1.2| = σ * z.1.2 := by rw [← abs_of_pos (h0.trans_lt hz), abs_mul, hs, one_mul]
      by_cases hx : z.1.1 = 0
      · simp only [hu, hx, if_true, h1]; ring
      · have hx4 : 0 < z.1.1 ^ 4 := by positivity
        have h2 : |z.1.2 / z.1.1 ^ 4| = σ * z.1.2 / z.1.1 ^ 4 := by rw [abs_div, abs_of_pos hx4, h1]
        simp only [hu, hx, if_false]
        rw [ho _ (by rw [h2, le_div_iff₀ hx4]; linarith), h2]; field_simp
    have op : IsOpen {z : E3 | z.1.1 ^ 4 < σ * z.1.2} :=
      isOpen_lt (cx.continuous.pow 4) (continuous_const.mul cy.continuous)
    have h1 : dY u =ᶠ[𝓝 w] fun _ => c * σ := by
      filter_upwards [op.mem_nhds hw] with z hz
      have : u =ᶠ[𝓝 z] fun z => c * σ * z.1.2 := by filter_upwards [op.mem_nhds hz] with y hy using hp y hy
      rw [dY, this.fderiv_eq, ((dy z).const_mul (c * σ)).fderiv]; simp [L2]
    exact ⟨by rw [dY, h1.fderiv_eq]; simp, by rw [dX, h1.fderiv_eq]; simp⟩
lemma dd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ × ℝ → F} {z : ℝ × ℝ}
    (h : ContDiffAt ℝ ∞ g z) (v : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ g) z v v = fderiv ℝ (fun z => fderiv ℝ g z v) z v := by
  rw [fderiv_clm_apply ((h.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)) (differentiableAt_const v)]
  simp
lemma Sm.sl (hf : Sm f) {z : ℝ × ℝ} (hz : z ≠ 0) (e : ℝ) : ContDiffAt ℝ ∞ (fun z => f (z, e)) z :=
  (hf (z, e) hz).comp z (contDiffAt_id.prodMk contDiffAt_const)
lemma sl1 (hf : Sm f) {z : ℝ × ℝ} (hz : z ≠ 0) (e : ℝ) (v : ℝ × ℝ) :
    fderiv ℝ (fun z => f (z, e)) z v = v.1 * dX f (z, e) + v.2 * dY f (z, e) := by
  have h := (HasFDerivAt.comp (g := f) (f := fun y : ℝ × ℝ => (y, e)) z (hf.df (w := (z, e)) hz).hasFDerivAt
    (hasFDerivAt_prodMk_left z e)).fderiv
  refine (congrArg (· v) h).trans ?_
  have : ((v, 0) : E3) = v.1 • ((1, 0), 0) + v.2 • ((0, 1), 0) := by ext <;> simp
  change fderiv ℝ f (z, e) (v, 0) = _
  rw [this, map_add, map_smul, map_smul]; rfl
lemma nz {z : ℝ × ℝ} (hz : z ≠ 0) : ∀ᶠ y in 𝓝 z, y ≠ 0 := isOpen_ne.mem_nhds hz
lemma sl2 (hf : Sm f) {z : ℝ × ℝ} (hz : z ≠ 0) (e : ℝ) (v : ℝ × ℝ) :
    fderiv ℝ (fun z => fderiv ℝ (fun z => f (z, e)) z v) z v = dX (dX f) (z, e) * v.1 ^ 2 +
      2 * dX (dY f) (z, e) * (v.1 * v.2) + dY (dY f) (z, e) * v.2 ^ 2 := by
  have he : (fun z => fderiv ℝ (fun z => f (z, e)) z v) =ᶠ[𝓝 z]
      fun z => v.1 * dX f (z, e) + v.2 * dY f (z, e) := (nz hz).mono fun y hy => sl1 hf hy e v
  have a : DifferentiableAt ℝ (fun z => dX f (z, e)) z := ((hf.d ((1, 0), 0)).sl hz e).differentiableAt (by simp)
  have b : DifferentiableAt ℝ (fun z => dY f (z, e)) z := ((hf.d ((0, 1), 0)).sl hz e).differentiableAt (by simp)
  have s : dY (dX f) (z, e) = dX (dY f) (z, e) := d_swap hf _ _ hz
  have a1 : fderiv ℝ (fun z => dX f (z, e)) z v = v.1 * dX (dX f) (z, e) + v.2 * dY (dX f) (z, e) :=
    sl1 (hf.d ((1, 0), 0)) hz e v
  have b1 : fderiv ℝ (fun z => dY f (z, e)) z v = v.1 * dX (dY f) (z, e) + v.2 * dY (dY f) (z, e) :=
    sl1 (hf.d ((0, 1), 0)) hz e v
  rw [he.fderiv_eq]
  refine (congrArg (· v) (fderiv_fun_add (a.const_mul v.1) (b.const_mul v.2))).trans ?_
  rw [fderiv_const_mul a, fderiv_const_mul b]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, a1, b1, s]
  ring
theorem hess_chart (hu : TS 4 u) (hη : TS 4 η) (hX : TS 7 X) (hG : TS 6 G)
    (h1 : TS 8 (fun w => η w - I (h0 u) w)) (h2 : TS 9 (fun w => G w - G0 u w))
    (hd : ∀ w : E3, |w.1.2| < 2 * w.1.1 ^ 4 → dX (dY u) w ^ 2 ≤ dX (dX u) w * dY (dY u) w) (k e0 : ℝ) :
    ∃ r0 > 0, ∃ C, 0 ≤ C ∧ ∀ (z : ℝ × ℝ) (e : ℝ), z ≠ 0 → ‖z‖ ≤ r0 → |e| ≤ e0 → ∀ L : ℝ × ℝ →L[ℝ] ℝ,
      L.comp (fderiv ℝ (fun z => (z.1 + X (z, e), k * η (z, e))) z) = fderiv ℝ (fun z => G (z, e)) z → ∀ v,
      fderiv ℝ (fderiv ℝ (fun z => G (z, e))) z v v -
        L (fderiv ℝ (fderiv ℝ (fun z => (z.1 + X (z, e), k * η (z, e)))) z v v) ≤ C * ‖v‖ ^ 2 := by
  obtain ⟨r0, hr, C, hC⟩ := hess_upper hu hη hX hG h1 h2 hd e0
  refine ⟨r0, hr, 2 * |C|, by positivity, fun z e hz hzr he L hL v => ?_⟩
  have hE : ∀ y : ℝ × ℝ, y ≠ 0 → ∀ v, fderiv ℝ (fun z => (z.1 + X (z, e), k * η (z, e))) y v =
      (v.1 + fderiv ℝ (fun z => X (z, e)) y v, k * fderiv ℝ (fun z => η (z, e)) y v) := fun y hy v => by
    have a := (hX.sm.sl hy e).differentiableAt (by simp)
    have b := (hη.sm.sl hy e).differentiableAt (by simp)
    refine (congrArg (· v) ((hasFDerivAt_fst.add a.hasFDerivAt).prodMk (b.hasFDerivAt.const_mul k)).fderiv).trans ?_
    simp
  have sE : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => (z.1 + X (z, e), k * η (z, e))) z :=
    (contDiffAt_fst.add (hX.sm.sl hz e)).prodMk (contDiffAt_const.mul (hη.sm.sl hz e))
  have cl : ∀ {f : E3 → ℝ}, Sm f → DifferentiableAt ℝ (fun y => fderiv ℝ (fun z => f (z, e)) y v) z := fun hf =>
    (((hf.sl hz e).fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hE2 : fderiv ℝ (fun y => fderiv ℝ (fun z => (z.1 + X (z, e), k * η (z, e))) y v) z v =
      (fderiv ℝ (fun y => fderiv ℝ (fun z => X (z, e)) y v) z v,
        k * fderiv ℝ (fun y => fderiv ℝ (fun z => η (z, e)) y v) z v) := by
    have he : (fun y => fderiv ℝ (fun z => (z.1 + X (z, e), k * η (z, e))) y v) =ᶠ[𝓝 z]
        fun y => (v.1 + fderiv ℝ (fun z => X (z, e)) y v, k * fderiv ℝ (fun z => η (z, e)) y v) :=
      (nz hz).mono fun y hy => hE y hy v
    rw [he.fderiv_eq]
    refine (congrArg (· v) (((cl hX.sm).hasFDerivAt.const_add v.1).prodMk
      ((cl hη.sm).hasFDerivAt.const_mul k)).fderiv).trans ?_
    simp
  have hL' : ∀ a b : ℝ, L (a, b) = L (1, 0) * a + L (0, 1) * b := fun a b => by
    have : ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) := by ext <;> simp
    rw [this, map_add, map_smul, map_smul]; simp [mul_comm]
  have e1 := congrArg (· ((1, 0) : ℝ × ℝ)) hL
  have e2 := congrArg (· ((0, 1) : ℝ × ℝ)) hL
  simp only [ContinuousLinearMap.comp_apply, hE z hz, sl1 hX.sm hz, sl1 hη.sm hz, sl1 hG.sm hz] at e1 e2
  rw [hL'] at e1 e2
  have := (hC (z, e) hz hzr he).2 (L (1, 0)) (L (0, 1) * k) (by linear_combination e1) (by linear_combination e2) v.1 v.2
  rw [dd (hG.sm.sl hz e), dd sE, hE2, hL', sl2 hG.sm hz, sl2 hX.sm hz, sl2 hη.sm hz]
  have h3 : v.1 ^ 2 ≤ ‖v‖ ^ 2 := by rw [← sq_abs]; gcongr; exact norm_fst_le v
  have h4 : v.2 ^ 2 ≤ ‖v‖ ^ 2 := by rw [← sq_abs]; gcongr; exact norm_snd_le v
  have h5 : C * (v.1 ^ 2 + v.2 ^ 2) ≤ |C| * (v.1 ^ 2 + v.2 ^ 2) := by gcongr; exact le_abs_self C
  have h6 : |C| * (v.1 ^ 2 + v.2 ^ 2) ≤ |C| * (‖v‖ ^ 2 + ‖v‖ ^ 2) := by gcongr
  linarith
theorem crease_solve {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (ho : ∀ s, 1 ≤ |s| → Φ s = |s|) {c : ℝ}
    (hc1 : ∀ s, 0 ≤ deriv (deriv Φ) s) (hc2 : ∀ s, 0 ≤ Φ s - s * deriv Φ s)
    (hu : u = fun w => if w.1.1 = 0 then c * |w.1.2| else c * w.1.1 ^ 4 * Φ (w.1.2 / w.1.1 ^ 4)) :
    ∃ η X G : E3 → ℝ, TS 4 η ∧ TS 7 X ∧ TS 6 G ∧ TS 1 (fun w => dY η w - √(1 + dY u w ^ 2)) ∧
    (∀ N, TS N (R1 u η X G) ∧ TS N (R2 u η X G) ∧ TS N (R3 u η X G)) ∧
    TS 8 (fun w => η w - I (h0 u) w) ∧ TS 9 (fun w => G w - G0 u w) ∧
    (∀ R, ∃ C, 0 ≤ C ∧ ∀ w : E3, ‖w‖ ≤ R → w.1 ≠ 0 → |G w| ≤ C * ‖w.1‖ ^ 3) ∧
    ∀ k e0 : ℝ, ∃ r0 > 0, ∃ C, 0 ≤ C ∧ ∀ (z : ℝ × ℝ) (e : ℝ), z ≠ 0 → ‖z‖ ≤ r0 → |e| ≤ e0 → ∀ L : ℝ × ℝ →L[ℝ] ℝ,
      L.comp (fderiv ℝ (fun z => (z.1 + X (z, e), k * η (z, e))) z) = fderiv ℝ (fun z => G (z, e)) z → ∀ v,
      fderiv ℝ (fderiv ℝ (fun z => G (z, e))) z v v -
        L (fderiv ℝ (fderiv ℝ (fun z => (z.1 + X (z, e), k * η (z, e)))) z v v) ≤ C * ‖v‖ ^ 2 := by
  have h4 : TS 4 u := hu ▸ crease hΦ ho c
  obtain ⟨a, b⟩ := crease_hyp hΦ ho hc1 hc2 hu
  obtain ⟨η, X, G, h1, h2, h3, h5, h6, h7, -, h8⟩ := solve' h4
  exact ⟨η, X, G, h1, h2, h3, h5, h6, h7, h8, G_cube h4 h8 b, hess_chart h4 h1 h2 h3 h7 h8 a⟩
open Metric
open scoped NNReal
def z0 (f : E3 → ℝ) (w : E3) : ℝ := if w.1 = 0 then 0 else f w
lemma z0_ne {w : E3} (hw : w.1 ≠ 0) : z0 f w = f w := if_neg hw
lemma z0_0 {w : E3} (hw : w.1 = 0) : z0 f w = 0 := if_pos hw
lemma z0_d {w : E3} (hw : w.1 ≠ 0) : fderiv ℝ (z0 f) w = fderiv ℝ f w := by
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [(isOpen_compl_singleton.preimage continuous_fst).mem_nhds hw] with z hz using z0_ne hz
lemma TS.z0 (hf : TS N f) : TS N (z0 f) := hf.congr fun _ hw => z0_ne hw
theorem solve0 {u : E3 → ℝ} (hu : TS 4 u) : ∃ η X G : E3 → ℝ, TS 4 η ∧ TS 7 X ∧ TS 6 G ∧
    TS 1 (fun w => dY η w - √(1 + dY u w ^ 2)) ∧
    (∀ N, TS N (z0 (R1 u η X G)) ∧ TS N (z0 (R2 u η X G)) ∧ TS N (z0 (R3 u η X G))) ∧
    TS 8 (fun w => η w - I (h0 u) w) ∧ TS 9 (fun w => G w - G0 u w) ∧
    ∀ w : E3, w.1 = 0 → η w = 0 ∧ X w = 0 ∧ G w = 0 := by
  obtain ⟨η, X, G, h1, h2, h3, h4, h5, h6, -, h7⟩ := solve' hu
  refine ⟨z0 η, z0 X, z0 G, h1.z0, h2.z0, h3.z0, h4.congr fun w hw => ?_, fun N => ⟨(h5 N).1.congr fun w hw => ?_,
    (h5 N).2.1.congr fun w hw => ?_, (h5 N).2.2.congr fun w hw => ?_⟩,
    h6.congr (fun w hw => by rw [z0_ne hw]), h7.congr (fun w hw => by rw [z0_ne hw]), fun w hw => ⟨z0_0 hw, z0_0 hw, z0_0 hw⟩⟩
  · simp only [dY, z0_d hw]
  · simp only [z0_ne hw, R1, dY, z0_d hw]
  · simp only [z0_ne hw, R2, dY, dX, z0_d hw]
  · simp only [z0_ne hw, R3, dX, z0_d hw]
lemma TS.sml (hf : TS 1 f) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    ∃ r > 0, ∀ w : E3, w.1 ≠ 0 → ‖w.1‖ < r → |w.2| ≤ R → |f w| < ε := by
  obtain ⟨r, hr, h⟩ := hf.small R (half_pos hε)
  exact ⟨r, hr, fun w h1 h2 h3 => (h w h1 h2.le h3).trans_lt (half_lt_self hε)⟩
lemma TS.cont (hf : TS 1 f) (h0 : ∀ w : E3, w.1 = 0 → f w = 0) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun w => ?_
  by_cases hw : w.1 = 0
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨r, hr, h⟩ := hf.sml hε (|w.2| + 1)
    filter_upwards [ball_mem_nhds w (lt_min hr one_pos)] with z hz
    rw [h0 w hw, Real.dist_eq, sub_zero]
    by_cases hz0 : z.1 = 0
    · rw [h0 z hz0, abs_zero]; exact hε
    rw [mem_ball, Prod.dist_eq, max_lt_iff, lt_min_iff, lt_min_iff, hw, dist_zero_right] at hz
    refine h z hz0 hz.1.1 ?_
    have := hz.2.2
    rw [Real.dist_eq] at this
    linarith [abs_sub_abs_le_abs_sub z.2 w.2]
  · exact (hf.diff hw).continuousAt
theorem flat_comp {U : Set E3} (hU : IsOpen U) {Φ : E3 → E3} {L : E3 → E3 → E3}
    (hL : ∀ v, TS 0 (fun w => (L w v).1.1) ∧ TS 0 (fun w => (L w v).1.2) ∧ TS 0 (fun w => (L w v).2))
    (h1 : ∀ z ∈ U, ‖(Φ z).1‖ ≤ 2 * ‖z.1‖ ∧ (Φ z).2 = z.2)
    (h2 : ∀ z ∈ U, z.1 ≠ 0 → (Φ z).1 ≠ 0 ∧ ∃ A : E3 →L[ℝ] E3, HasFDerivAt Φ A z ∧ ∀ v, A v = L (Φ z) v)
    {q : E3 → ℝ} (hq : ∀ N, TS N q) (hq0 : ∀ e, q ((0, 0), e) = 0) :
    ContDiffOn ℝ ∞ (fun z => q (Φ z)) U ∧ ∀ k, ∀ z ∈ U, z.1 = 0 → iteratedFDeriv ℝ k (fun z => q (Φ z)) z = 0 := by
  have h0 : ∀ z ∈ U, z.1 = 0 → Φ z = ((0, 0), z.2) := fun z hz h => by
    have := (h1 z hz).1
    rw [h, norm_zero, mul_zero] at this
    exact Prod.ext (norm_le_zero_iff.1 this) (h1 z hz).2
  have key : ∀ {q : E3 → ℝ}, (∀ N, TS N q) → (∀ e, q ((0, 0), e) = 0) → ∀ z ∈ U, z.1 = 0 →
      HasFDerivAt (fun z => q (Φ z)) (0 : E3 →L[ℝ] ℝ) z := by
    intro q hq hq0 z hz hz0
    obtain ⟨C, hC⟩ := (hq 8).bound hq0 (2 * (‖z‖ + 1))
    rw [hasFDerivAt_iff_isLittleO]
    simp only [h0 z hz hz0, hq0, sub_zero, _root_.zero_apply]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun w : E3 => ‖w - z‖ ^ 2) ?_
      (Asymptotics.isLittleO_pow_sub_sub _ (by norm_num))
    refine Asymptotics.IsBigO.of_bound (|C| * 4) ?_
    filter_upwards [Metric.ball_mem_nhds _ one_pos, hU.mem_nhds hz] with w hw hwU
    obtain ⟨a1, a2⟩ := h1 w hwU
    have b1 : ‖w‖ ≤ ‖z‖ + 1 := by
      have := norm_le_norm_add_norm_sub' w z
      rw [mem_ball_iff_norm] at hw; linarith
    have b2 : ‖w.1‖ ≤ ‖w - z‖ := by
      have h := norm_fst_le (w - z)
      rwa [Prod.fst_sub, hz0, sub_zero] at h
    have b3 : ‖Φ w‖ ≤ 2 * (‖z‖ + 1) := by
      refine max_le (a1.trans ?_) ?_
      · linarith [norm_fst_le w]
      · rw [a2]; linarith [norm_snd_le w, norm_nonneg z]
    rw [norm_pow, norm_norm]
    refine (hC _ b3).trans ?_
    have b4 : ‖(Φ w).1‖ ^ 2 ≤ (2 * ‖w - z‖) ^ 2 := by gcongr; linarith
    nlinarith [le_abs_self C, abs_nonneg C, sq_nonneg ‖(Φ w).1‖]
  have hd : ∀ {q : E3 → ℝ}, (∀ N, TS N q) → (∀ e, q ((0, 0), e) = 0) → ∀ z ∈ U,
      DifferentiableAt ℝ (fun z => q (Φ z)) z ∧ ∀ v, fderiv ℝ (fun z => q (Φ z)) z v =
        (fun w : E3 => if w.1 = 0 then 0 else fderiv ℝ q w (L w v)) (Φ z) := by
    intro q hq hq0 z hz
    by_cases hz0 : z.1 = 0
    · refine ⟨(key hq hq0 z hz hz0).differentiableAt, fun v => ?_⟩
      rw [(key hq hq0 z hz hz0).fderiv, h0 z hz hz0]
      exact (if_pos rfl).symm
    · obtain ⟨h3, A, hA, hv⟩ := h2 z hz hz0
      have := ((hq 0).diff h3).hasFDerivAt.comp z hA
      refine ⟨this.differentiableAt, fun v => ?_⟩
      refine (congrArg (· v) this.fderiv).trans ?_
      simp only [ContinuousLinearMap.comp_apply, hv, if_neg h3]
  have hT : ∀ {q : E3 → ℝ}, (∀ N, TS N q) → ∀ v N, TS N (fun w : E3 => if w.1 = 0 then 0 else fderiv ℝ q w (L w v)) := by
    intro q hq v N
    obtain ⟨l1, l2, l3⟩ := hL v
    have d := fun e : E3 => (hq (N + 4)).dv e
    refine ((((d ((1, 0), 0)).m l1 (by omega : N ≤ _)).add ((d ((0, 1), 0)).m l2 (by omega : N ≤ _))).add
      ((d ((0, 0), 1)).m l3 (by omega : N ≤ _))).congr fun w hw => ?_
    simp only [if_neg hw]
    have : L w v = (L w v).1.1 • (((1, 0), 0) : E3) + (L w v).1.2 • (((0, 1), 0) : E3) + (L w v).2 • (((0, 0), 1) : E3) := by
      ext <;> simp
    rw [this]
    simp only [map_add, map_smul, smul_eq_mul]
    simp; ring
  have hC : ∀ {q : E3 → ℝ}, (∀ N, TS N q) → (∀ e, q ((0, 0), e) = 0) → ContDiffOn ℝ ∞ (fun z => q (Φ z)) U := by
    intro q hq hq0
    refine contDiffOn_infty.2 fun n => ?_
    induction n generalizing q with
    | zero => exact contDiffOn_zero.2 fun z hz => (hd hq hq0 z hz).1.continuousAt.continuousWithinAt
    | succ n ih =>
      refine (contDiffOn_succ_iff_fderiv_of_isOpen hU).2 ⟨fun z hz => (hd hq hq0 z hz).1.differentiableWithinAt,
        fun h => absurd h (WithTop.natCast_ne_top n), contDiffOn_clm_apply.2 fun v => ?_⟩
      exact (ih (hT hq v) fun e => if_pos rfl).congr fun z hz => (hd hq hq0 z hz).2 v
  refine ⟨hC hq hq0, fun k => ?_⟩
  induction k generalizing q with
  | zero => intro z hz hz0; ext v; simp [h0 z hz hz0, hq0]
  | succ k ih =>
    intro z hz hz0
    ext v
    have hs : ContDiffAt ℝ ∞ (fderiv ℝ fun z => q (Φ z)) z :=
      ((hC hq hq0).contDiffAt (hU.mem_nhds hz)).fderiv_right le_rfl
    have e1 := (ContinuousLinearMap.apply ℝ ℝ (v (Fin.last k))).iteratedFDeriv_comp_left hs (i := k) (by exact_mod_cast le_top)
    have e2 : (ContinuousLinearMap.apply ℝ ℝ (v (Fin.last k)) ∘ fderiv ℝ fun z => q (Φ z)) =ᶠ[𝓝 z] fun z =>
        (fun w : E3 => if w.1 = 0 then 0 else fderiv ℝ q w (L w (v (Fin.last k)))) (Φ z) := by
      filter_upwards [hU.mem_nhds hz] with y hy using (hd hq hq0 y hy).2 _
    rw [(e2.iteratedFDeriv ℝ k).eq_of_nhds, ih (hT hq _) (fun e => if_pos rfl) z hz hz0] at e1
    rw [iteratedFDeriv_succ_apply_right]
    exact (congrArg (· (Fin.init v)) e1).symm
lemma lip {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → V} {r : ℝ} (hc : ContinuousOn f (closedBall 0 r))
    (hd : ∀ p ∈ closedBall (0 : V) r, p ≠ 0 → ∃ A : V →L[ℝ] V, HasFDerivAt f A p ∧ ‖A - .id ℝ V‖ ≤ 1 / 2)
    {p q : V} (hp : p ∈ closedBall 0 r) (hq : q ∈ closedBall 0 r) : ‖(f p - p) - (f q - q)‖ ≤ 1 / 2 * ‖p - q‖ := by
  have hB := convex_closedBall (0 : V) r
  have h1 : ∀ p ∈ closedBall (0 : V) r, ∀ q ∈ closedBall (0 : V) r, (0 : V) ∉ segment ℝ q p →
      ‖(f p - p) - (f q - q)‖ ≤ 1 / 2 * ‖p - q‖ := by
    intro p hp q hq h0
    choose! A hA hA' using hd
    have hs := hB.segment_subset hq hp
    have hne : ∀ z ∈ segment ℝ q p, z ≠ 0 := fun z hz h => h0 (h ▸ hz)
    exact (convex_segment q p).norm_image_sub_le_of_norm_hasFDerivWithin_le (f := fun z => f z - z)
      (fun z hz => ((hA z (hs hz) (hne z hz)).sub (hasFDerivAt_id z)).hasFDerivWithinAt)
      (fun z hz => hA' z (hs hz) (hne z hz)) (left_mem_segment ℝ q p) (right_mem_segment ℝ q p)
  have h2 : ∀ p ∈ closedBall (0 : V) r, ‖(f p - p) - f 0‖ ≤ 1 / 2 * ‖p‖ := by
    intro p hp
    by_cases hp0 : p = 0
    · simp [hp0]
    have hm : ∀ t ∈ Icc (0 : ℝ) 1, t • p ∈ closedBall (0 : V) r := fun t ht => by
      rw [mem_closedBall_zero_iff] at hp ⊢
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      nlinarith [ht.2, norm_nonneg p, ht.1]
    have hg : ContinuousOn (fun t : ℝ => ‖(f p - p) - (f (t • p) - t • p)‖ - 1 / 2 * ‖p - t • p‖) (Icc 0 1) := by
      have hh : Continuous fun t : ℝ => t • p := continuous_id.smul continuous_const
      exact ((continuousOn_const.sub ((hc.comp hh.continuousOn hm).sub hh.continuousOn)).norm).sub
        ((continuous_const.mul (continuous_const.sub hh).norm).continuousOn)
    have h3 := ((hg 0 (by simp)).mono Ioc_subset_Icc_self).mem_closure (t := Iic 0) (by
      rw [closure_Ioc one_ne_zero.symm]; simp) fun t ht => ?_
    rw [closure_Iic] at h3
    · simpa using h3
    · refine sub_nonpos.2 (h1 p hp _ (hm t ⟨ht.1.le, ht.2⟩) ?_)
      rintro ⟨a, b, ha, hb, hab, h⟩
      rw [smul_smul, ← add_smul] at h
      rcases smul_eq_zero.1 h with h | h
      · rcases ha.eq_or_lt with ha | ha
        · rw [← ha] at h hab; linarith
        · nlinarith [mul_pos ha ht.1]
      · exact hp0 h
  by_cases h0 : (0 : V) ∈ segment ℝ q p
  · have h3 := dist_add_dist_of_mem_segment h0
    rw [dist_zero_right, dist_zero_left, dist_eq_norm, norm_sub_rev] at h3
    calc _ = ‖((f p - p) - f 0) - ((f q - q) - f 0)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := by rw [← h3]; linarith [h2 p hp, h2 q hq]
  · exact h1 p hp q hq h0
lemma bilip {V : Type} [NormedAddCommGroup V] {a b p q : V} (h : ‖(a - p) - (b - q)‖ ≤ 1 / 2 * ‖p - q‖) :
    1 / 2 * ‖p - q‖ ≤ ‖a - b‖ ∧ ‖a - b‖ ≤ 3 / 2 * ‖p - q‖ := by
  have h1 := norm_sub_le (a - b) ((a - p) - (b - q))
  have h2 := norm_add_le (p - q) ((a - p) - (b - q))
  rw [show a - b - (a - p - (b - q)) = p - q by abel] at h1
  rw [show p - q + (a - p - (b - q)) = a - b by abel] at h2
  constructor <;> linarith
theorem inv {E : E3 → ℝ × ℝ} {r e0 : ℝ} (hr : 0 < r) (hc : Continuous E) (h0 : ∀ w : E3, w.1 = 0 → E w = 0)
    (hd : ∀ w : E3, w.1 ≠ 0 → ‖w.1‖ ≤ r → |w.2| ≤ e0 → ∃ A : E3 →L[ℝ] ℝ × ℝ, HasFDerivAt E A w ∧
      ‖A.comp (.inl ℝ (ℝ × ℝ) ℝ) - .id ℝ (ℝ × ℝ)‖ ≤ 1 / 2) :
    (∀ e, |e| ≤ e0 → ∀ p ∈ closedBall (0 : ℝ × ℝ) r, ∀ q ∈ closedBall (0 : ℝ × ℝ) r,
      1 / 2 * ‖p - q‖ ≤ ‖E (p, e) - E (q, e)‖ ∧ ‖E (p, e) - E (q, e)‖ ≤ 3 / 2 * ‖p - q‖) ∧
    ∃ Φ : E3 → E3, (∀ z : E3, ‖z.1‖ ≤ r / 2 → |z.2| ≤ e0 → ‖(Φ z).1‖ ≤ 2 * ‖z.1‖ ∧ (Φ z).2 = z.2 ∧ E (Φ z) = z.1) ∧
      (∀ w : E3, ‖w.1‖ ≤ r / 3 → |w.2| ≤ e0 → Φ (E w, w.2) = w) ∧
      ∀ z : E3, ‖z.1‖ < r / 2 → |z.2| < e0 → ContinuousAt Φ z := by
  have hl : ∀ e, |e| ≤ e0 → ∀ p ∈ closedBall (0 : ℝ × ℝ) r, ∀ q ∈ closedBall (0 : ℝ × ℝ) r,
      ‖(E (p, e) - p) - (E (q, e) - q)‖ ≤ 1 / 2 * ‖p - q‖ := by
    intro e he p hp q hq
    refine lip (f := fun p => E (p, e)) (hc.comp (continuous_id.prodMk continuous_const)).continuousOn (fun p hp h => ?_) hp hq
    obtain ⟨A, hA, hA'⟩ := hd (p, e) h (mem_closedBall_zero_iff.1 hp) he
    exact ⟨_, hA.comp p (hasFDerivAt_prodMk_left p e), hA'⟩
  have hb := fun e he p hp q hq => bilip (hl e he p hp q hq)
  have hs : ∀ z : E3, ‖z.1‖ ≤ r / 2 → |z.2| ≤ e0 → ∃ p ∈ closedBall (0 : ℝ × ℝ) r, E (p, z.2) = z.1 := by
    intro z hz he
    have hap : ApproximatesLinearOn (fun p => E (p, z.2)) ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) (closedBall 0 r) (1 / 2 : ℝ≥0) := by
      intro p hp q hq
      refine le_trans (le_of_eq ?_) ((hl z.2 he p hp q hq).trans (le_of_eq (by simp)))
      congr 1; simp; abel
    have h1 := hap.surjOn_closedBall_of_nonlinearRightInverse (ContinuousLinearEquiv.toNonlinearRightInverse _) hr.le subset_rfl
    have h2 : (z.1 : ℝ × ℝ) ∈ closedBall (E (0, z.2)) ((((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)).toNonlinearRightInverse.nnnorm : ℝ)⁻¹ - ((1 / 2 : ℝ≥0) : ℝ)) * r) := by
      rw [h0 _ rfl, mem_closedBall_zero_iff]
      refine hz.trans (le_of_eq ?_)
      have : ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)).toNonlinearRightInverse.nnnorm : ℝ) = 1 := ContinuousLinearMap.norm_id
      rw [this]; push_cast; ring
    exact h1 h2
  choose! P hP hP' using hs
  have hP2 : ∀ z : E3, ‖z.1‖ ≤ r / 2 → |z.2| ≤ e0 → ‖P z‖ ≤ 2 * ‖z.1‖ := by
    intro z hz he
    have := (hb z.2 he _ (hP z hz he) 0 (mem_closedBall_self hr.le)).1
    rw [hP' z hz he, h0 _ rfl, sub_zero, sub_zero] at this
    linarith
  refine ⟨hb, fun z => (P z, z.2), fun z hz he => ⟨hP2 z hz he, rfl, hP' z hz he⟩, fun w hw he => ?_, fun z hz he => ?_⟩
  · have hw' : w.1 ∈ closedBall (0 : ℝ × ℝ) r := mem_closedBall_zero_iff.2 (by linarith)
    have h1 := (hb w.2 he _ hw' 0 (mem_closedBall_self hr.le)).2
    rw [h0 (0, w.2) rfl, sub_zero, sub_zero] at h1
    have h2 : ‖E w‖ ≤ r / 2 := by linarith
    have h3 := (hb w.2 he _ (hP (E w, w.2) h2 he) _ hw').1
    rw [hP' (E w, w.2) h2 he, sub_self, norm_zero] at h3
    exact Prod.ext (sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))) rfl
  · refine ContinuousAt.prodMk ?_ continuousAt_snd
    have hm : ∀ᶠ y : E3 in 𝓝 z, ‖y.1‖ < r / 2 ∧ |y.2| < e0 :=
      ((isOpen_lt continuous_fst.norm continuous_const).inter (isOpen_lt continuous_snd.abs continuous_const)).mem_nhds ⟨hz, he⟩
    have ht : Tendsto (fun y : E3 => 2 * ‖E (P z, y.2) - y.1‖) (𝓝 z) (𝓝 0) := by
      have : Continuous fun y : E3 => 2 * ‖E (P z, y.2) - y.1‖ :=
        continuous_const.mul ((hc.comp (continuous_const.prodMk continuous_snd)).sub continuous_fst).norm
      refine (this.tendsto z).trans (le_of_eq ?_)
      rw [hP' z hz.le he.le, sub_self, norm_zero, mul_zero]
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht)
    filter_upwards [hm] with y hy
    have := (hb y.2 hy.2.le _ (hP z hz.le he.le) _ (hP y hy.1.le hy.2.le)).1
    rw [hP' y hy.1.le hy.2.le] at this
    rw [norm_sub_rev]
    linarith
lemma inv_fn : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ ∀ t, 1 / 4 ≤ t → φ t = t⁻¹ := by
  have h : ∀ t : ℝ, t ^ 2 + χ (4 * t) ≠ 0 := fun t => by
    by_cases ht : t = 0
    · subst ht; rw [mul_zero, χ1 (by norm_num)]; norm_num
    · have := χ.nonneg (x := 4 * t)
      positivity
  refine ⟨fun t => t * (t ^ 2 + χ (4 * t))⁻¹, contDiff_id.mul (((contDiff_id.pow 2).add
    (cχ.comp (contDiff_const.mul contDiff_id))).inv h), fun t ht => ?_⟩
  have h0 : t ≠ 0 := by intro h; rw [h] at ht; norm_num at ht
  simp only [χ0 (show 1 ≤ |4 * t| by rw [abs_of_nonneg (by linarith)]; linarith), add_zero]
  field_simp
theorem chart {X T : E3 → ℝ} (hX : TS 4 X) (hT : TS 4 T) (h0 : ∀ w : E3, w.1 = 0 → X w = 0 ∧ T w = 0) {r e0 : ℝ} (hr : 0 < r)
    (hs : ∀ w : E3, w.1 ≠ 0 → ‖w.1‖ ≤ r → |w.2| ≤ e0 →
      |dX X w| ≤ 1 / 8 ∧ |dY X w| ≤ 1 / 8 ∧ |dX T w| ≤ 1 / 8 ∧ |dY T w - 1| ≤ 1 / 4) :
    (∀ e, |e| ≤ e0 → ∀ p ∈ closedBall (0 : ℝ × ℝ) r, ∀ q ∈ closedBall (0 : ℝ × ℝ) r,
      1 / 2 * ‖p - q‖ ≤ ‖(p.1 + X (p, e), T (p, e)) - (q.1 + X (q, e), T (q, e))‖ ∧
      ‖(p.1 + X (p, e), T (p, e)) - (q.1 + X (q, e), T (q, e))‖ ≤ 3 / 2 * ‖p - q‖) ∧
    ∃ Φ : E3 → E3, (∀ z : E3, ‖z.1‖ ≤ r / 2 → |z.2| ≤ e0 →
        ‖(Φ z).1‖ ≤ 2 * ‖z.1‖ ∧ (Φ z).2 = z.2 ∧ ((Φ z).1.1 + X (Φ z), T (Φ z)) = z.1) ∧
      (∀ w : E3, ‖w.1‖ ≤ r / 3 → |w.2| ≤ e0 → Φ ((w.1.1 + X w, T w), w.2) = w) ∧
      (∀ z : E3, ‖z.1‖ < r / 2 → |z.2| < e0 → ContinuousAt Φ z) ∧
      ∀ q : E3 → ℝ, (∀ N, TS N q) → (∀ e, q ((0, 0), e) = 0) →
        ContDiffOn ℝ ∞ (fun z => q (Φ z)) {z | ‖z.1‖ < r / 2 ∧ |z.2| < e0} ∧
        ∀ k, ∀ z ∈ {z : E3 | ‖z.1‖ < r / 2 ∧ |z.2| < e0}, z.1 = 0 → iteratedFDeriv ℝ k (fun z => q (Φ z)) z = 0 := by
  have e3 : ∀ (f : E3 → ℝ) (w v : E3), fderiv ℝ f w v = v.1.1 * dX f w + v.1.2 * dY f w + v.2 * fderiv ℝ f w ((0, 0), 1) := by
    intro f w v
    have : v = v.1.1 • (((1, 0), 0) : E3) + v.1.2 • (((0, 1), 0) : E3) + v.2 • (((0, 0), 1) : E3) := by
      ext <;> simp
    conv_lhs => rw [this]
    simp only [map_add, map_smul, smul_eq_mul]; rfl
  have hE : ∀ w : E3, w.1 ≠ 0 → HasFDerivAt (fun w : E3 => (w.1.1 + X w, T w))
      ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)) + fderiv ℝ X w).prod (fderiv ℝ T w)) w :=
    fun w hw => (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt.add
      (hX.diff hw).hasFDerivAt).prodMk (hT.diff hw).hasFDerivAt
  have hc : Continuous (fun w : E3 => (w.1.1 + X w, T w)) :=
    (cx.continuous.add ((hX.mono (by norm_num)).cont fun w hw => (h0 w hw).1)).prodMk
      ((hT.mono (by norm_num)).cont fun w hw => (h0 w hw).2)
  obtain ⟨hb, Φ, h1, h2, h3⟩ := inv hr hc (fun w hw => by simp [h0 w hw, hw]) (e0 := e0) (fun w hw hwr he => by
    refine ⟨_, hE w hw, ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_⟩
    obtain ⟨a1, a2, a3, a4⟩ := hs w hw hwr he
    have v1 := norm_fst_le v
    have v2 := norm_snd_le v
    have hm : ∀ {a b s t R : ℝ}, |a| ≤ s → |b| ≤ t → |v.1| ≤ R → |v.2| ≤ R → |v.1 * a + v.2 * b| ≤ (s + t) * R := by
      intro a b s t R ha hb h1 h2
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have := mul_le_mul h1 ha (abs_nonneg _) ((abs_nonneg _).trans h1)
      have := mul_le_mul h2 hb (abs_nonneg _) ((abs_nonneg _).trans h2)
      linarith
    have hv := norm_nonneg v
    refine max_le ?_ ?_
    · refine le_trans (le_of_eq ?_) ((hm a1 a2 v1 v2).trans (by linarith))
      change |v.1 + fderiv ℝ X w (v, 0) - v.1| = _
      rw [e3 X]; congr 1; simp only; ring
    · refine le_trans (le_of_eq ?_) ((hm a3 a4 v1 v2).trans (by linarith))
      change |fderiv ℝ T w (v, 0) - v.2| = _
      rw [e3 T]; congr 1; simp only; ring)
  refine ⟨hb, Φ, h1, h2, h3, fun q hq hq0 => ?_⟩
  obtain ⟨φ, hφ, hφ'⟩ := inv_fn
  have mm : ∀ {f g : E3 → ℝ}, TS 0 f → TS 0 g → TS 0 (fun w => f w * g w) := fun h h' => h.m h' (Nat.zero_le _)
  have tp : TS 0 (fun w => 1 + dX X w) := (TS.const 1).add ((hX.dX (N := 3)).mono (by norm_num))
  have tq : TS 0 (dY X) := hX.dY (N := 0)
  have tr : TS 0 (dX T) := (hT.dX (N := 3)).mono (by norm_num)
  have ts : TS 0 (dY T) := hT.dY (N := 0)
  have tm : TS 0 (fun w => fderiv ℝ X w ((0, 0), 1)) := hX.dv (N := 0) _
  have tn : TS 0 (fun w => fderiv ℝ T w ((0, 0), 1)) := hT.dv (N := 0) _
  have ti := ((mm tp ts).sub (mm tq tr)).comp0 hφ
  have hU : IsOpen {z : E3 | ‖z.1‖ < r / 2 ∧ |z.2| < e0} :=
    (isOpen_lt continuous_fst.norm continuous_const).inter (isOpen_lt continuous_snd.abs continuous_const)
  refine flat_comp hU (L := fun w v => ((φ ((1 + dX X w) * dY T w - dY X w * dX T w) *
      (dY T w * (v.1.1 - v.2 * fderiv ℝ X w ((0, 0), 1)) - dY X w * (v.1.2 - v.2 * fderiv ℝ T w ((0, 0), 1))),
      φ ((1 + dX X w) * dY T w - dY X w * dX T w) *
      ((1 + dX X w) * (v.1.2 - v.2 * fderiv ℝ T w ((0, 0), 1)) - dX T w * (v.1.1 - v.2 * fderiv ℝ X w ((0, 0), 1)))), v.2))
    (fun v => ⟨?_, ?_, .const _⟩) (fun z hz => ⟨(h1 z hz.1.le hz.2.le).1, (h1 z hz.1.le hz.2.le).2.1⟩) (fun z hz hz0 => ?_) hq hq0
  · exact mm ti ((mm ts ((TS.const _).sub (tm.smul _))).sub (mm tq ((TS.const _).sub (tn.smul _))))
  · exact mm ti ((mm tp ((TS.const _).sub (tn.smul _))).sub (mm tr ((TS.const _).sub (tm.smul _))))
  · obtain ⟨a1, a2, a3⟩ := h1 z hz.1.le hz.2.le
    have hne : (Φ z).1 ≠ 0 := fun h => hz0 (by rw [← a3]; simp [h0 _ h, h])
    refine ⟨hne, ?_⟩
    obtain ⟨b1, b2, b3, b4⟩ := hs (Φ z) hne (by linarith [hz.1]) (by rw [a2]; exact hz.2.le)
    rw [abs_le] at b1 b2 b3 b4
    have hd : 1 / 4 ≤ (1 + dX X (Φ z)) * dY T (Φ z) - dY X (Φ z) * dX T (Φ z) := by
      nlinarith [mul_nonneg (sub_nonneg.2 b1.1) (sub_nonneg.2 b4.1), mul_nonneg (sub_nonneg.2 b2.1) (sub_nonneg.2 b3.2),
        mul_nonneg (sub_nonneg.2 b2.2) (sub_nonneg.2 b3.1)]
    have hi := hφ' _ hd
    have hF := (hE (Φ z) hne).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := Φ z))
    set D : E3 →L[ℝ] E3 := (((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)) +
      fderiv ℝ X (Φ z)).prod (fderiv ℝ T (Φ z))).prod (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)) with hD
    have hDv : ∀ v : E3, D v = ((v.1.1 + (v.1.1 * dX X (Φ z) + v.1.2 * dY X (Φ z) + v.2 * fderiv ℝ X (Φ z) ((0, 0), 1)),
        v.1.1 * dX T (Φ z) + v.1.2 * dY T (Φ z) + v.2 * fderiv ℝ T (Φ z) ((0, 0), 1)), v.2) := by
      intro v; rw [← e3 X, ← e3 T]; rfl
    have hinj : Function.Injective D.toLinearMap := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      change D v = 0 at hv
      rw [hDv] at hv
      have c3 : v.2 = 0 := congrArg Prod.snd hv
      have c1 := congrArg (fun p : E3 => p.1.1) hv
      have c2 := congrArg (fun p : E3 => p.1.2) hv
      simp only [c3, zero_mul, add_zero, Prod.fst_zero, Prod.snd_zero] at c1 c2
      have hd0 : (1 + dX X (Φ z)) * dY T (Φ z) - dY X (Φ z) * dX T (Φ z) ≠ 0 := by linarith
      refine Prod.ext (Prod.ext ?_ ?_) c3
      · exact (mul_eq_zero.1 (show ((1 + dX X (Φ z)) * dY T (Φ z) - dY X (Φ z) * dX T (Φ z)) * v.1.1 = 0 by
          linear_combination dY T (Φ z) * c1 - dY X (Φ z) * c2)).resolve_left hd0
      · exact (mul_eq_zero.1 (show ((1 + dX X (Φ z)) * dY T (Φ z) - dY X (Φ z) * dX T (Φ z)) * v.1.2 = 0 by
          linear_combination (1 + dX X (Φ z)) * c2 - dX T (Φ z) * c1)).resolve_left hd0
    let A := (LinearEquiv.ofInjectiveEndo D.toLinearMap hinj).toContinuousLinearEquiv
    have hA : (A : E3 →L[ℝ] E3) = D := by rfl
    refine ⟨A.symm, HasFDerivAt.of_local_left_inverse (h3 z hz.1 hz.2) (hA ▸ hF) ?_, fun v => ?_⟩
    · filter_upwards [hU.mem_nhds hz] with y hy
      obtain ⟨-, c2, c3⟩ := h1 y hy.1.le hy.2.le
      exact Prod.ext c3 c2
    · refine A.symm_apply_eq.2 ?_
      change v = D _
      rw [hDv]
      have hd0 : (1 + dX X (Φ z)) * dY T (Φ z) - dY X (Φ z) * dX T (Φ z) ≠ 0 := by linarith
      simp only [hi]
      refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp only <;> field_simp <;> ring
theorem metric {u η X G : E3 → ℝ} (hη : TS 4 η) (hX : TS 7 X) (hG : TS 6 G)
    (hs : TS 1 (fun w => dY η w - √(1 + dY u w ^ 2)))
    (hR : ∀ N, TS N (z0 (R1 u η X G)) ∧ TS N (z0 (R2 u η X G)) ∧ TS N (z0 (R3 u η X G)))
    (h0 : ∀ w : E3, w.1 = 0 → η w = 0 ∧ X w = 0 ∧ G w = 0)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1 / 2) (hc' : ∀ w : E3, w.1 ≠ 0 → |dY u w| ≤ c) : ∃ r > 0,
    (∀ w : E3, w.1 ≠ 0 → ‖w.1‖ ≤ r → |w.2| ≤ 1 → |dX X w| ≤ 1 / 8 ∧ |dY X w| ≤ 1 / 8 ∧
      |dX η w / √(1 + c ^ 2)| ≤ 1 / 8 ∧ |dY η w / √(1 + c ^ 2) - 1| ≤ 1 / 4) ∧
    (∀ e, |e| ≤ 1 → ∀ p ∈ closedBall (0 : ℝ × ℝ) r, ∀ q ∈ closedBall (0 : ℝ × ℝ) r,
      1 / 2 * ‖p - q‖ ≤ ‖(p.1 + X (p, e), η (p, e) / √(1 + c ^ 2)) - (q.1 + X (q, e), η (q, e) / √(1 + c ^ 2))‖ ∧
      ‖(p.1 + X (p, e), η (p, e) / √(1 + c ^ 2)) - (q.1 + X (q, e), η (q, e) / √(1 + c ^ 2))‖ ≤ 3 / 2 * ‖p - q‖) ∧
    ∃ Φ : E3 → E3, (∀ z : E3, ‖z.1‖ ≤ r / 2 → |z.2| ≤ 1 →
        ‖(Φ z).1‖ ≤ 2 * ‖z.1‖ ∧ (Φ z).2 = z.2 ∧ ((Φ z).1.1 + X (Φ z), η (Φ z) / √(1 + c ^ 2)) = z.1) ∧
      (∀ w : E3, ‖w.1‖ ≤ r / 3 → |w.2| ≤ 1 → Φ ((w.1.1 + X w, η w / √(1 + c ^ 2)), w.2) = w) ∧
      (∀ z : E3, ‖z.1‖ < r / 2 → |z.2| < 1 → ContinuousAt Φ z) ∧
    ∃ h11 h12 h22 : E3 → ℝ, (∀ h ∈ ({h11, h12, h22} : Set (E3 → ℝ)), ContDiffOn ℝ ∞ h {z | ‖z.1‖ < r / 2 ∧ |z.2| < 1}) ∧
      (∀ e, |e| < 1 → h11 ((0, 0), e) = 1 ∧ h12 ((0, 0), e) = 0 ∧ h22 ((0, 0), e) = 1 + c ^ 2) ∧
      (∀ z : E3, ‖z.1‖ < r / 2 → |z.2| < 1 → 0 < h11 z ∧ 0 < h11 z * h22 z - h12 z ^ 2) ∧
      ∀ w : E3, w.1 ≠ 0 → ‖w.1‖ ≤ r / 3 → |w.2| < 1 → ∀ v : ℝ × ℝ, ∀ a b : ℝ,
        a = fderiv ℝ (fun w : E3 => w.1.1 + X w) w (v, 0) → b = fderiv ℝ (fun w => η w / √(1 + c ^ 2)) w (v, 0) →
        exp (2 * G w) * (h11 ((w.1.1 + X w, η w / √(1 + c ^ 2)), w.2) * a ^ 2 +
          2 * h12 ((w.1.1 + X w, η w / √(1 + c ^ 2)), w.2) * a * b + h22 ((w.1.1 + X w, η w / √(1 + c ^ 2)), w.2) * b ^ 2) +
          w.2 * fderiv ℝ G w (v, 0) ^ 2 = v.1 ^ 2 + v.2 ^ 2 + fderiv ℝ u w (v, 0) ^ 2 := by
  set k := √(1 + c ^ 2) with hkd
  have hk2 : k ^ 2 = 1 + c ^ 2 := Real.sq_sqrt (by positivity)
  have hk1 : 1 ≤ k := Real.one_le_sqrt.2 (by nlinarith)
  have hk3 : k ≤ 9 / 8 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
  have hk0 : k ≠ 0 := by linarith
  have hT : TS 4 (fun w => η w / k) := (hη.smul k⁻¹).congr fun w _ => by ring
  have hTd : ∀ w : E3, w.1 ≠ 0 → ∀ v, fderiv ℝ (fun w => η w / k) w v = fderiv ℝ η w v / k := fun w hw v => by
    have h := ((hη.diff hw).hasFDerivAt.const_mul k⁻¹).fderiv
    rw [show (fun w => η w / k) = fun w => k⁻¹ * η w by ext w; ring, h]
    simp only [_root_.smul_apply, smul_eq_mul]; ring
  obtain ⟨φ, hφ, hφ'⟩ := inv_fn
  have mm : ∀ {f g : E3 → ℝ}, TS 0 f → TS 0 g → TS 0 (fun w => f w * g w) := fun h h' => h.m h' (Nat.zero_le _)
  have tp : TS 0 (fun w => 1 + dX X w) := (TS.const 1).add ((hX.dX (N := 6)).mono (by norm_num))
  have tq : TS 0 (dY X) := (hX.dY (N := 3)).mono (by norm_num)
  have tr : TS 0 (dX fun w => η w / k) := (hT.dX (N := 3)).mono (by norm_num)
  have ts : TS 0 (dY fun w => η w / k) := hT.dY (N := 0)
  have ti := ((mm tp ts).sub (mm tq tr)).comp0 hφ
  have tA := mm ts ti
  have tB := mm tq.neg ti
  have tC := mm tr.neg ti
  have tD := mm tp ti
  have tE : TS 0 (fun w => exp (-(2 * G w))) := hG.comp0 (φ := fun z => exp (-(2 * z)))
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg)
  have hQ : ∀ {α β γ}, TS 0 α → TS 0 β → TS 0 γ → ∃ K : E3 → ℝ, (∀ N, TS N K) ∧ (∀ e, K ((0, 0), e) = 0) ∧ ∀ w : E3, w.1 ≠ 0 →
      K w = exp (-(2 * G w)) * (R3 u η X G w * α w + R2 u η X G w * β w + R1 u η X G w * γ w) := fun {α β γ} ha hb hg =>
    ⟨z0 fun w => exp (-(2 * G w)) * (z0 (R3 u η X G) w * α w + z0 (R2 u η X G) w * β w + z0 (R1 u η X G) w * γ w), fun N =>
      (tE.m ((((hR N).2.2.m ha le_rfl).add ((hR N).2.1.m hb le_rfl)).add ((hR N).1.m hg le_rfl)) (by omega : N ≤ _)).z0,
      fun e => z0_0 rfl, fun w hw => by simp only [z0_ne hw]⟩
  obtain ⟨K1, q1, z1, k1⟩ := hQ (mm tA tA) ((mm tA tC).smul 2) (mm tC tC)
  obtain ⟨K2, q2, z2, k2⟩ := hQ (mm tA tB) ((mm tA tD).add (mm tB tC)) (mm tC tD)
  obtain ⟨K3, q3, z3, k3⟩ := hQ (mm tB tB) ((mm tB tD).smul 2) (mm tD tD)
  obtain ⟨r1, p1, s1⟩ := ((hX.dX (N := 6)).mono (by norm_num : 1 ≤ 6)).sml (by norm_num : (0 : ℝ) < 1 / 16) 1
  obtain ⟨r2, p2, s2⟩ := ((hX.dY (N := 3)).mono (by norm_num : 1 ≤ 3)).sml (by norm_num : (0 : ℝ) < 1 / 16) 1
  obtain ⟨r3, p3, s3⟩ := ((hη.dX (N := 3)).mono (by norm_num : 1 ≤ 3)).sml (by norm_num : (0 : ℝ) < 1 / 16) 1
  obtain ⟨r4, p4, s4⟩ := hs.sml (by norm_num : (0 : ℝ) < 1 / 16) 1
  obtain ⟨r5, p5, s5⟩ := (q1 1).sml (by norm_num : (0 : ℝ) < 1 / 4) 1
  obtain ⟨r6, p6, s6⟩ := (q2 1).sml (by norm_num : (0 : ℝ) < 1 / 4) 1
  obtain ⟨r7, p7, s7⟩ := (q3 1).sml (by norm_num : (0 : ℝ) < 1 / 4) 1
  obtain ⟨r, hr, hrr⟩ : ∃ r > 0, r < r1 ∧ r < r2 ∧ r < r3 ∧ r < r4 ∧ r < r5 ∧ r < r6 ∧ r < r7 := by
    have hm : 0 < min (min (min r1 r2) (min r3 r4)) (min (min r5 r6) r7) := by positivity
    obtain ⟨r, hr, h⟩ := exists_between hm
    simp only [lt_min_iff] at h
    exact ⟨r, hr, h.1.1.1, h.1.1.2, h.1.2.1, h.1.2.2, h.2.1.1, h.2.1.2, h.2.2⟩
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := hrr
  have hsm : ∀ w : E3, w.1 ≠ 0 → ‖w.1‖ ≤ r → |w.2| ≤ 1 → |dX X w| ≤ 1 / 8 ∧ |dY X w| ≤ 1 / 8 ∧
      |dX η w / k| ≤ 1 / 8 ∧ |dY η w / k - 1| ≤ 1 / 4 := by
    intro w hw hwr he
    have a1 := s1 w hw (hwr.trans_lt l1) he
    have a2 := s2 w hw (hwr.trans_lt l2) he
    have a3 := s3 w hw (hwr.trans_lt l3) he
    have a4 := s4 w hw (hwr.trans_lt l4) he
    have b1 : 1 ≤ √(1 + dY u w ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (dY u w)])
    have b2 : √(1 + dY u w ^ 2) ≤ k := Real.sqrt_le_sqrt (by
      have := pow_le_pow_left₀ (abs_nonneg _) (hc' w hw) 2
      rw [sq_abs] at this; linarith)
    have hkp : 0 < k := by linarith
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hkp, div_le_iff₀ hkp]; linarith
    · rw [abs_lt] at a4
      rw [abs_le]
      constructor
      · have : 3 / 4 ≤ dY η w / k := by rw [le_div_iff₀ hkp]; linarith
        linarith
      · have : dY η w / k ≤ 5 / 4 := by rw [div_le_iff₀ hkp]; linarith
        linarith
  obtain ⟨hb, Φ, h1, h2, h3, h4⟩ := chart (hX.mono (by norm_num)) hT (fun w hw => ⟨(h0 w hw).2.1, by simp only [(h0 w hw).1, zero_div]⟩)
    hr (e0 := 1) (fun w hw hwr he => by
      have := hsm w hw hwr he
      refine ⟨this.1, this.2.1, ?_, ?_⟩
      · rw [show dX (fun w => η w / k) w = dX η w / k from hTd w hw _]; exact this.2.2.1
      · rw [show dY (fun w => η w / k) w = dY η w / k from hTd w hw _]; exact this.2.2.2)
  have hF : ∀ e : ℝ, |e| ≤ 1 → Φ ((0, 0), e) = ((0, 0), e) := fun e he => by
    obtain ⟨g1, g2, -⟩ := h1 ((0, 0), e) (by simpa using by linarith) he
    refine Prod.ext (norm_le_zero_iff.1 (g1.trans (by simp))) g2
  refine ⟨r, hr, hsm, hb, Φ, h1, h2, h3,
    fun z => 1 + K1 (Φ z), fun z => K2 (Φ z), fun z => 1 + c ^ 2 + K3 (Φ z), ?_, fun e he => ?_, fun z hz he => ?_,
    fun w hw hwr he v a b ha hb' => ?_⟩
  · rintro h (rfl | rfl | rfl)
    · exact contDiffOn_const.add (h4 _ q1 z1).1
    · exact (h4 _ q2 z2).1
    · exact contDiffOn_const.add (h4 _ q3 z3).1
  · simp only [hF e he.le, z1, z2, z3, add_zero, and_self]
  · obtain ⟨g1, g2, -⟩ := h1 z hz.le he.le
    have hsq : ∀ {f : E3 → ℝ} {r'}, r < r' → (∀ e, f ((0, 0), e) = 0) →
        (∀ w : E3, w.1 ≠ 0 → ‖w.1‖ < r' → |w.2| ≤ 1 → |f w| < 1 / 4) → |f (Φ z)| < 1 / 4 := fun hl hf hs => by
      by_cases hz0 : (Φ z).1 = 0
      · rw [show Φ z = ((0, 0), (Φ z).2) from Prod.ext hz0 rfl, hf]; norm_num
      · exact hs _ hz0 (by linarith) (by rw [g2]; exact he.le)
    have m1 := abs_lt.1 (hsq l5 z1 s5)
    have m2 := abs_lt.1 (hsq l6 z2 s6)
    have m3 := abs_lt.1 (hsq l7 z3 s7)
    refine ⟨by linarith, ?_⟩
    nlinarith [mul_pos (sub_pos.2 m1.1) (sub_pos.2 m3.1), mul_pos (sub_pos.2 m2.1) (sub_pos.2 m2.2), sq_nonneg c,
      mul_nonneg (sub_pos.2 m1.1).le (sq_nonneg c)]
  · simp only [h2 w hwr he.le]
    have e2 : ∀ f : E3 → ℝ, fderiv ℝ f w (v, 0) = v.1 * dX f w + v.2 * dY f w := fun f => by
      have : ((v, 0) : E3) = v.1 • (((1, 0), 0) : E3) + v.2 • (((0, 1), 0) : E3) := by ext <;> simp
      rw [this, map_add, map_smul, map_smul]; rfl
    have hXd : fderiv ℝ (fun w : E3 => w.1.1 + X w) w (v, 0) = v.1 + fderiv ℝ X w (v, 0) :=
      congrArg (· ((v, 0) : E3)) (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt.add
        (hX.diff hw).hasFDerivAt).fderiv
    rw [hXd, e2] at ha
    rw [e2] at hb'
    obtain ⟨b1, b2, b3, b4⟩ := hsm w hw (by linarith) he.le
    have f1 : dX η w = k * dX (fun w => η w / k) w := by
      rw [show dX (fun w => η w / k) w = dX η w / k from hTd w hw _]; field_simp
    have f2 : dY η w = k * dY (fun w => η w / k) w := by
      rw [show dY (fun w => η w / k) w = dY η w / k from hTd w hw _]; field_simp
    rw [f1, mul_div_cancel_left₀ _ hk0] at b3
    rw [f2, mul_div_cancel_left₀ _ hk0] at b4
    rw [abs_le] at b1 b2 b3 b4
    simp only [k1 w hw, k2 w hw, k3 w hw, R1, R2, R3, f1, f2, e2 G, e2 u]
    generalize dX (fun w => η w / k) w = r' at *
    generalize dY (fun w => η w / k) w = s' at *
    generalize dX X w = p' at *
    generalize dY X w = q' at *
    have hd : 1 / 4 ≤ (1 + p') * s' - q' * r' := by
      nlinarith [mul_nonneg (sub_nonneg.2 b1.1) (sub_nonneg.2 b4.1), mul_nonneg (sub_nonneg.2 b2.1) (sub_nonneg.2 b3.2),
        mul_nonneg (sub_nonneg.2 b2.2) (sub_nonneg.2 b3.1)]
    have hi : φ ((1 + p') * s' - q' * r') * ((1 + p') * s' - q' * r') = 1 := by
      rw [hφ' _ hd]; exact inv_mul_cancel₀ (by linarith)
    generalize φ ((1 + p') * s' - q' * r') = i at *
    have v1 : s' * i * a + -q' * i * b = v.1 := by rw [ha, hb']; linear_combination v.1 * hi
    have v2 : -r' * i * a + (1 + p') * i * b = v.2 := by rw [ha, hb']; linear_combination v.2 * hi
    have hε : exp (2 * G w) * exp (-(2 * G w)) = 1 := by rw [← Real.exp_add, add_neg_cancel, exp_zero]
    generalize exp (2 * G w) = E at *
    generalize exp (-(2 * G w)) = ε at *
    generalize s' * i = A at *
    generalize -q' * i = B at *
    generalize -r' * i = C at *
    generalize (1 + p') * i = D at *
    have key : ∀ x1 x2 x3 : ℝ, E * ((1 + ε * (x3 * (A * A) + x2 * (2 * (A * C)) + x1 * (C * C))) * a ^ 2 +
        2 * (ε * (x3 * (A * B) + x2 * (A * D + B * C) + x1 * (C * D))) * a * b +
        (1 + c ^ 2 + ε * (x3 * (B * B) + x2 * (2 * (B * D)) + x1 * (D * D))) * b ^ 2) =
        E * (a ^ 2 + k ^ 2 * b ^ 2) + (x3 * v.1 ^ 2 + 2 * x2 * v.1 * v.2 + x1 * v.2 ^ 2) := by
      intro x1 x2 x3
      rw [← v1, ← v2, hk2]
      linear_combination (x3 * (A * a + B * b) ^ 2 + 2 * x2 * (A * a + B * b) * (C * a + D * b) + x1 * (C * a + D * b) ^ 2) * hε
    rw [key, ha, hb']
    ring
lemma inv_smooth {E : E3 → ℝ × ℝ} {Φ : E3 → E3} {z : E3} (hΦ : ContinuousAt Φ z) (hE : ContDiffAt ℝ ∞ E (Φ z))
    (hA : ‖(fderiv ℝ E (Φ z)).comp (.inl ℝ (ℝ × ℝ) ℝ) - .id ℝ (ℝ × ℝ)‖ ≤ 1 / 2) (hr : ∀ᶠ y in 𝓝 z, (E (Φ y), (Φ y).2) = y) :
    ContDiffAt ℝ ∞ Φ z ∧ (∀ v : E3, fderiv ℝ Φ z (fderiv ℝ E (Φ z) v, v.2) = v) ∧
      ∀ p : E3, (fderiv ℝ E (Φ z) (fderiv ℝ Φ z p), (fderiv ℝ Φ z p).2) = p := by
  set D : E3 →L[ℝ] E3 := (fderiv ℝ E (Φ z)).prod (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)
  have hinj : Function.Injective D.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    change D v = 0 at hv
    have c2 : v.2 = 0 := congrArg Prod.snd hv
    have c1 : fderiv ℝ E (Φ z) v = 0 := congrArg Prod.fst hv
    have h := ((fderiv ℝ E (Φ z)).comp (.inl ℝ (ℝ × ℝ) ℝ) - .id ℝ (ℝ × ℝ)).le_opNorm v.1
    have h' : ((fderiv ℝ E (Φ z)).comp (.inl ℝ (ℝ × ℝ) ℝ) - .id ℝ (ℝ × ℝ)) v.1 = -v.1 := by
      change fderiv ℝ E (Φ z) (v.1, 0) - v.1 = _
      rw [show (v.1, (0 : ℝ)) = v from Prod.ext rfl c2.symm, c1, zero_sub]
    rw [h', norm_neg] at h
    have := mul_le_mul_of_nonneg_right hA (norm_nonneg v.1)
    exact Prod.ext (norm_le_zero_iff.1 (by linarith)) c2
  let A := (LinearEquiv.ofInjectiveEndo D.toLinearMap hinj).toContinuousLinearEquiv
  have hs : ContDiffAt ℝ ∞ (fun w : E3 => (E w, w.2)) (Φ z) := hE.prodMk contDiffAt_snd
  have hf : HasFDerivAt (fun w : E3 => (E w, w.2)) (A : E3 →L[ℝ] E3) (Φ z) :=
    (hE.differentiableAt (by simp)).hasFDerivAt.prodMk hasFDerivAt_snd
  refine ⟨?_, ?_⟩
  · have h1 := hs.to_localInverse hf (by simp)
    simp only [hr.self_of_nhds] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hΦ.eventually (hs.hasStrictFDerivAt' hf (by simp)).eventually_left_inverse, hr] with y h2 h3
    simp only [h3] at h2
    exact h2.symm
  · rw [(HasFDerivAt.of_local_left_inverse hΦ hf hr).fderiv]
    exact ⟨fun v => A.symm_apply_eq.2 rfl, fun p => A.apply_symm_apply p⟩
def pf (Φ : E3 → E3) (F u : E3 → ℝ) (p : ℝ × ℝ) (z : E3) : ℝ :=
  exp (-(2 * F (Φ z))) * ((fderiv ℝ Φ z (p, 0)).1.1 ^ 2 + (fderiv ℝ Φ z (p, 0)).1.2 ^ 2 +
    fderiv ℝ u (Φ z) (fderiv ℝ Φ z (p, 0)) ^ 2 - z.2 * fderiv ℝ F (Φ z) (fderiv ℝ Φ z (p, 0)) ^ 2)
lemma pf_smooth {Φ : E3 → E3} {F u : E3 → ℝ} {z : E3} (hΦ : ContDiffAt ℝ ∞ Φ z) (hF : ContDiffAt ℝ ∞ F (Φ z))
    (hu : ContDiffAt ℝ ∞ u (Φ z)) (p : ℝ × ℝ) : ContDiffAt ℝ ∞ (pf Φ F u p) z := by
  have hV : ContDiffAt ℝ ∞ (fun z => fderiv ℝ Φ z (p, 0)) z := (hΦ.fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const
  have hd : ∀ {f : E3 → ℝ}, ContDiffAt ℝ ∞ f (Φ z) → ContDiffAt ℝ ∞ (fun z => fderiv ℝ f (Φ z) (fderiv ℝ Φ z (p, 0))) z :=
    fun hf => ((hf.fderiv_right (m := ∞) le_rfl).comp z hΦ).clm_apply hV
  exact ((contDiffAt_const.mul (hF.comp z hΦ)).neg.exp).mul ((((hV.fst.fst.pow 2).add (hV.fst.snd.pow 2)).add
    ((hd hu).pow 2)).sub (contDiffAt_snd.mul ((hd hF).pow 2)))
lemma pf_quad (Φ : E3 → E3) (F u : E3 → ℝ) (z : E3) (a b : ℝ) : pf Φ F u (a, b) z = pf Φ F u (1, 0) z * a ^ 2 +
    2 * ((pf Φ F u (1, 1) z - pf Φ F u (1, 0) z - pf Φ F u (0, 1) z) / 2) * a * b + pf Φ F u (0, 1) z * b ^ 2 := by
  have h : ∀ a b : ℝ, fderiv ℝ Φ z ((a, b), 0) = a • fderiv ℝ Φ z ((1, 0), 0) + b • fderiv ℝ Φ z ((0, 1), 0) := fun a b => by
    rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext <;> simp
  simp only [pf, h a b, h 1 1, map_add, map_smul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring
theorem push {E : E3 → ℝ × ℝ} {F u : E3 → ℝ} {r e0 c1 : ℝ} (hr : 0 < r) (hc : Continuous E) (h0 : ∀ w : E3, w.1 = 0 → E w = 0)
    (hd : ∀ w : E3, w.1 ≠ 0 → ‖w.1‖ ≤ r → |w.2| ≤ e0 → ContDiffAt ℝ ∞ E w ∧ ContDiffAt ℝ ∞ F w ∧ ContDiffAt ℝ ∞ u w ∧
      ‖(fderiv ℝ E w).comp (.inl ℝ (ℝ × ℝ) ℝ) - .id ℝ (ℝ × ℝ)‖ ≤ 1 / 2 ∧
      ∀ v : ℝ × ℝ, v ≠ 0 → w.2 * fderiv ℝ F w (v, 0) ^ 2 < v.1 ^ 2 + v.2 ^ 2)
    {k11 k12 k22 : E3 → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hk : ∀ k ∈ ({k11, k12, k22} : Set (E3 → ℝ)), ContDiffOn ℝ ∞ k {z | ‖z.1‖ < ρ ∧ |z.2| < e0})
    (hk0 : ∀ e, |e| < e0 → k11 ((0, 0), e) = 1 ∧ k12 ((0, 0), e) = 0 ∧ k22 ((0, 0), e) = c1) (hc1 : 0 < c1)
    (hki : ∀ w : E3, w.1 ≠ 0 → ‖w.1‖ < ρ → |w.2| < e0 → ∀ v : ℝ × ℝ, ∀ a b : ℝ, (a, b) = fderiv ℝ E w (v, 0) →
      exp (2 * F w) * (k11 (E w, w.2) * a ^ 2 + 2 * k12 (E w, w.2) * a * b + k22 (E w, w.2) * b ^ 2) +
        w.2 * fderiv ℝ F w (v, 0) ^ 2 = v.1 ^ 2 + v.2 ^ 2 + fderiv ℝ u w (v, 0) ^ 2) :
    ∃ h11 h12 h22 : E3 → ℝ, (∀ h ∈ ({h11, h12, h22} : Set (E3 → ℝ)), ContDiffOn ℝ ∞ h {z | ‖z.1‖ < r / 2 ∧ |z.2| < e0}) ∧
      (∀ e, |e| < e0 → h11 ((0, 0), e) = 1 ∧ h12 ((0, 0), e) = 0 ∧ h22 ((0, 0), e) = c1) ∧
      (∀ z : E3, ‖z.1‖ < r / 2 → |z.2| < e0 → ∀ a b : ℝ, (a, b) ≠ 0 → 0 < h11 z * a ^ 2 + 2 * h12 z * a * b + h22 z * b ^ 2) ∧
      ∀ w : E3, w.1 ≠ 0 → ‖w.1‖ < r / 3 → |w.2| < e0 → ∀ v : ℝ × ℝ, ∀ a b : ℝ, (a, b) = fderiv ℝ E w (v, 0) →
        exp (2 * F w) * (h11 (E w, w.2) * a ^ 2 + 2 * h12 (E w, w.2) * a * b + h22 (E w, w.2) * b ^ 2) +
          w.2 * fderiv ℝ F w (v, 0) ^ 2 = v.1 ^ 2 + v.2 ^ 2 + fderiv ℝ u w (v, 0) ^ 2 := by
  obtain ⟨hb, Φ, h1, h2, h3⟩ := inv hr hc h0 (e0 := e0) fun w hw hwr he =>
    ⟨_, ((hd w hw hwr he).1.differentiableAt (by simp)).hasFDerivAt, (hd w hw hwr he).2.2.2.1⟩
  have hU : IsOpen {z : E3 | ‖z.1‖ < r / 2 ∧ |z.2| < e0} :=
    (isOpen_lt continuous_fst.norm continuous_const).inter (isOpen_lt continuous_snd.abs continuous_const)
  have hne : ∀ z : E3, ‖z.1‖ < r / 2 → |z.2| < e0 → z.1 ≠ 0 → (Φ z).1 ≠ 0 ∧ ‖(Φ z).1‖ ≤ r ∧ |(Φ z).2| ≤ e0 := fun z hz he hz0 => by
    obtain ⟨a1, a2, a3⟩ := h1 z hz.le he.le
    exact ⟨fun h => hz0 (by rw [← a3, h0 _ h]), by linarith, by rw [a2]; exact he.le⟩
  have hS : ∀ z : E3, ‖z.1‖ < r / 2 → |z.2| < e0 → z.1 ≠ 0 →
      ContDiffAt ℝ ∞ Φ z ∧ (∀ v : E3, fderiv ℝ Φ z (fderiv ℝ E (Φ z) v, v.2) = v) ∧
      ∀ p : E3, (fderiv ℝ E (Φ z) (fderiv ℝ Φ z p), (fderiv ℝ Φ z p).2) = p := fun z hz he hz0 => by
    obtain ⟨b1, b2, b3⟩ := hne z hz he hz0
    refine inv_smooth (h3 z hz he) (hd _ b1 b2 b3).1 (hd _ b1 b2 b3).2.2.2.1 ?_
    filter_upwards [hU.mem_nhds ⟨hz, he⟩] with y hy
    obtain ⟨-, a2, a3⟩ := h1 y hy.1.le hy.2.le
    exact Prod.ext a3 a2
  have hexp : ∀ x : ℝ, exp (2 * x) * exp (-(2 * x)) = 1 := fun x => by rw [← Real.exp_add, add_neg_cancel, exp_zero]
  have hI : ∀ z : E3, ‖z.1‖ < r / 2 → |z.2| < e0 → z.1 ≠ 0 → ∀ v p : ℝ × ℝ, p = fderiv ℝ E (Φ z) (v, 0) →
      exp (2 * F (Φ z)) * pf Φ F u p z + z.2 * fderiv ℝ F (Φ z) (v, 0) ^ 2 =
        v.1 ^ 2 + v.2 ^ 2 + fderiv ℝ u (Φ z) (v, 0) ^ 2 := by
    intro z hz he hz0 v p hp
    have : fderiv ℝ Φ z (p, 0) = (v, 0) := by rw [hp]; exact (hS z hz he hz0).2.1 (v, 0)
    simp only [pf, this]
    linear_combination (v.1 ^ 2 + v.2 ^ 2 + fderiv ℝ u (Φ z) (v, 0) ^ 2 - z.2 * fderiv ℝ F (Φ z) (v, 0) ^ 2) * hexp (F (Φ z))
  have hV : ∀ z : E3, ‖z.1‖ < r / 2 → |z.2| < e0 → z.1 ≠ 0 → ∀ p : ℝ × ℝ, ∃ v : ℝ × ℝ, p = fderiv ℝ E (Φ z) (v, 0) := by
    intro z hz he hz0 p
    have := (hS z hz he hz0).2.2 (p, 0)
    have e2 : (fderiv ℝ Φ z (p, 0)).2 = 0 := congrArg Prod.snd this
    exact ⟨(fderiv ℝ Φ z (p, 0)).1, by rw [show ((fderiv ℝ Φ z (p, 0)).1, (0 : ℝ)) = fderiv ℝ Φ z (p, 0) from Prod.ext rfl e2.symm]; exact (congrArg Prod.fst this).symm⟩
  have hK : ∀ z : E3, ‖z.1‖ < min (r / 2) (ρ / 2) → |z.2| < e0 → z.1 ≠ 0 → ∀ a b : ℝ,
      k11 z * a ^ 2 + 2 * k12 z * a * b + k22 z * b ^ 2 = pf Φ F u (a, b) z := by
    intro z hz he hz0 a b
    rw [lt_min_iff] at hz
    obtain ⟨v, hv⟩ := hV z hz.1 he hz0 (a, b)
    obtain ⟨a1, a2, a3⟩ := h1 z hz.1.le he.le
    have g1 := hI z hz.1 he hz0 v _ hv
    have g2 := hki (Φ z) (hne z hz.1 he hz0).1 (by linarith) (by rw [a2]; exact he) v a b hv
    rw [a3, a2] at g2
    exact mul_left_cancel₀ (exp_pos (2 * F (Φ z))).ne' (by linarith)
  have hform : ∀ z : E3, z.1 ≠ 0 → ∀ a b : ℝ, (if z.1 = 0 then 1 else pf Φ F u (1, 0) z) * a ^ 2 +
      2 * (if z.1 = 0 then 0 else (pf Φ F u (1, 1) z - pf Φ F u (1, 0) z - pf Φ F u (0, 1) z) / 2) * a * b +
      (if z.1 = 0 then c1 else pf Φ F u (0, 1) z) * b ^ 2 = pf Φ F u (a, b) z := fun z hz0 a b => by
    rw [if_neg hz0, if_neg hz0, if_neg hz0, ← pf_quad]
  have hsm : ∀ {k f : E3 → ℝ} {t : ℝ}, ContDiffOn ℝ ∞ k {z | ‖z.1‖ < ρ ∧ |z.2| < e0} → (∀ e, |e| < e0 → k ((0, 0), e) = t) →
      (∀ z : E3, ‖z.1‖ < min (r / 2) (ρ / 2) → |z.2| < e0 → z.1 ≠ 0 → k z = f z) →
      (∀ z : E3, ‖z.1‖ < r / 2 → |z.2| < e0 → z.1 ≠ 0 → ContDiffAt ℝ ∞ f z) →
      ContDiffOn ℝ ∞ (fun z => if z.1 = 0 then t else f z) {z | ‖z.1‖ < r / 2 ∧ |z.2| < e0} := by
    intro k f t hk hk0 hkf hf z hz
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hz0 : z.1 = 0
    · have hρ' : ‖z.1‖ < ρ := by rw [hz0, norm_zero]; exact hρ
      refine (hk.contDiffAt (((isOpen_lt continuous_fst.norm continuous_const).inter
        (isOpen_lt continuous_snd.abs continuous_const)).mem_nhds ⟨hρ', hz.2⟩)).congr_of_eventuallyEq ?_
      filter_upwards [((isOpen_lt continuous_fst.norm continuous_const).inter
        (isOpen_lt continuous_snd.abs continuous_const)).mem_nhds (show z ∈ {z : E3 | ‖z.1‖ < min (r / 2) (ρ / 2)} ∩ {z | |z.2| < e0} from
          ⟨by rw [mem_ofPred_eq, hz0, norm_zero]; positivity, hz.2⟩)] with y hy
      by_cases hy0 : y.1 = 0
      · rw [if_pos hy0, show y = ((0, 0), y.2) from Prod.ext hy0 rfl, hk0 _ hy.2]
      · rw [if_neg hy0, hkf y hy.1 hy.2 hy0]
    · refine (hf z hz.1 hz.2 hz0).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_compl_singleton.preimage continuous_fst).mem_nhds hz0] with y hy using if_neg hy
  have hpf : ∀ p (z : E3), ‖z.1‖ < r / 2 → |z.2| < e0 → z.1 ≠ 0 → ContDiffAt ℝ ∞ (pf Φ F u p) z := fun p z hz he hz0 => by
    obtain ⟨b1, b2, b3⟩ := hne z hz he hz0
    exact pf_smooth (hS z hz he hz0).1 (hd _ b1 b2 b3).2.1 (hd _ b1 b2 b3).2.2.1 p
  refine ⟨fun z => if z.1 = 0 then 1 else pf Φ F u (1, 0) z,
    fun z => if z.1 = 0 then 0 else (pf Φ F u (1, 1) z - pf Φ F u (1, 0) z - pf Φ F u (0, 1) z) / 2,
    fun z => if z.1 = 0 then c1 else pf Φ F u (0, 1) z, ?_, fun e he => ⟨if_pos rfl, if_pos rfl, if_pos rfl⟩, fun z hz he a b hab => ?_, fun w hw hwr he v a b hab => ?_⟩
  · rintro h (rfl | rfl | rfl)
    · exact hsm (hk _ (by simp)) (fun e he => (hk0 e he).1) (fun z hz he hz0 => by simpa using hK z hz he hz0 1 0) (hpf _)
    · refine hsm (hk k12 (by simp)) (fun e he => (hk0 e he).2.1) (fun z hz he hz0 => ?_)
        fun z hz he hz0 => (((hpf _ z hz he hz0).sub (hpf _ z hz he hz0)).sub (hpf _ z hz he hz0)).div_const 2
      have g1 := hK z hz he hz0 1 0
      have g2 := hK z hz he hz0 0 1
      have g3 := hK z hz he hz0 1 1
      linarith
    · exact hsm (hk k22 (by simp)) (fun e he => (hk0 e he).2.2) (fun z hz he hz0 => by simpa using hK z hz he hz0 0 1) (hpf _)
  · by_cases hz0 : z.1 = 0
    · simp only [hz0, if_true]
      by_cases ha : a = 0
      · have hb0 : b ≠ 0 := fun h => hab (by rw [ha, h]; rfl)
        have : 0 < b ^ 2 := by positivity
        nlinarith [mul_pos hc1 this]
      · have : 0 < a ^ 2 := by positivity
        nlinarith [mul_nonneg hc1.le (sq_nonneg b)]
    · rw [hform z hz0]
      obtain ⟨v, hv⟩ := hV z hz he hz0 (a, b)
      have hv0 : v ≠ 0 := fun h => hab (by rw [hv, h]; exact map_zero _)
      obtain ⟨b1, b2, b3⟩ := hne z hz he hz0
      have g1 := hI z hz he hz0 v _ hv
      have g2 := (hd _ b1 b2 b3).2.2.2.2 v hv0
      rw [(h1 z hz.le he.le).2.1] at g2
      refine pos_of_mul_pos_right (a := exp (2 * F (Φ z))) ?_ (exp_pos _).le
      nlinarith [sq_nonneg (fderiv ℝ u (Φ z) (v, 0))]
  · have hr3 : ‖w.1‖ ≤ r := by linarith
    have g0 := (hb w.2 he.le w.1 (mem_closedBall_zero_iff.2 hr3) 0 (mem_closedBall_self hr.le)).2
    rw [h0 (0, w.2) rfl, sub_zero, sub_zero] at g0
    have g1 : ‖(E w, w.2).1‖ < r / 2 := by change ‖E w‖ < _; linarith [show ‖E w‖ ≤ 3 / 2 * ‖w.1‖ from g0]
    have g2 := h2 w hwr.le he.le
    have g3 : (E w, w.2).1 ≠ 0 := fun h => hw (by
      have := (h1 (E w, w.2) g1.le he.le).1
      rw [g2, h, norm_zero, mul_zero] at this
      exact norm_le_zero_iff.1 this)
    rw [hform _ g3]
    have := hI (E w, w.2) g1 he g3 v (a, b) (by rw [g2]; exact hab)
    rwa [g2] at this
lemma ray {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {g : V → W} {r K : ℝ}
    (hc : ContinuousOn g (closedBall 0 r)) (hd : ∀ p ∈ closedBall (0 : V) r, p ≠ 0 → ∃ A : V →L[ℝ] W, HasFDerivAt g A p ∧ ‖A‖ ≤ K)
    {p : V} (hp : p ∈ closedBall 0 r) : ‖g p - g 0‖ ≤ K * ‖p‖ := by
  by_cases hp0 : p = 0
  · simp [hp0]
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, t • p ∈ closedBall (0 : V) r := fun t ht => by
    rw [mem_closedBall_zero_iff] at hp ⊢
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    nlinarith [ht.2, norm_nonneg p, ht.1]
  have hh : Continuous fun t : ℝ => t • p := continuous_id.smul continuous_const
  have hg : ContinuousOn (fun t : ℝ => ‖g p - g (t • p)‖ - K * ‖p - t • p‖) (Icc 0 1) :=
    ((continuousOn_const.sub (hc.comp hh.continuousOn hm)).norm).sub
      ((continuous_const.mul (continuous_const.sub hh).norm).continuousOn)
  have h3 := ((hg 0 (by simp)).mono Ioc_subset_Icc_self).mem_closure (t := Iic 0) (by
    rw [closure_Ioc one_ne_zero.symm]; simp) fun t ht => ?_
  · rw [closure_Iic] at h3
    simpa using h3
  · change _ - _ ≤ (0 : ℝ)
    rw [sub_nonpos]
    choose! A hA hA' using hd
    have hs := (convex_closedBall (0 : V) r).segment_subset (hm t ⟨ht.1.le, ht.2⟩) hp
    have hne : ∀ z ∈ segment ℝ (t • p) p, z ≠ 0 := by
      rintro z ⟨a, b, ha, hb, hab, h⟩ rfl
      rw [smul_smul, ← add_smul] at h
      rcases smul_eq_zero.1 h with h | h
      · rcases ha.eq_or_lt with ha | ha
        · rw [← ha] at h hab; linarith
        · nlinarith [mul_pos ha ht.1]
      · exact hp0 h
    exact (convex_segment (t • p) p).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hA z (hs hz) (hne z hz)).hasFDerivWithinAt)
      (fun z hz => hA' z (hs hz) (hne z hz)) (left_mem_segment ℝ _ p) (right_mem_segment ℝ _ p)
lemma cutoff {θ r0 : ℝ} (hθ : 0 < θ) (hr0 : 0 < r0) : ∃ ρ > 0, ∃ κ : ℝ × ℝ → ℝ, (∀ p, 0 ≤ κ p ∧ κ p ≤ 1) ∧
    (∀ p, p ≠ 0 → ‖p‖ < ρ → κ p = 1) ∧ (∀ p, r0 ≤ ‖p‖ → κ p = 0) ∧
    ∀ p, p ≠ 0 → ContDiffAt ℝ ∞ κ p ∧ ‖fderiv ℝ κ p‖ * ‖p‖ ≤ θ := by
  have cS : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨C, hC⟩ : ∃ C, ∀ t, |deriv Real.smoothTransition t| ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (cS.continuous_deriv (by simp)).continuousOn
    refine ⟨max C 0, fun t => ?_⟩
    by_cases h : t ∈ Icc (0 : ℝ) 1
    · exact (hC t h).trans (le_max_left _ _)
    · have : deriv Real.smoothTransition t = 0 := by
        rw [mem_Icc, not_and_or, not_le, not_le] at h
        rcases h with h | h
        · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)), deriv_const]
          filter_upwards [Iio_mem_nhds h] with y hy using Real.smoothTransition.zero_of_nonpos hy.le
        · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)), deriv_const]
          filter_upwards [Ioi_mem_nhds h] with y hy using Real.smoothTransition.one_of_one_le hy.le
      rw [this, abs_zero]; exact le_max_right _ _
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, 4 * C * δ ≤ θ := ⟨θ / (4 * C + 1), by positivity, by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith⟩
  have hn : ∀ p : ℝ × ℝ, ‖p‖ ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ 2 * ‖p‖ ^ 2 := fun p => by
    have a1 := pow_le_pow_left₀ (abs_nonneg _) (norm_fst_le p) 2
    have a2 := pow_le_pow_left₀ (abs_nonneg _) (norm_snd_le p) 2
    rw [Real.norm_eq_abs, sq_abs] at a1 a2
    refine ⟨?_, by linarith⟩
    rcases max_choice ‖p.1‖ ‖p.2‖ with h | h <;> rw [Prod.norm_def, h, Real.norm_eq_abs, sq_abs] <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  refine ⟨√(exp (log (r0 ^ 2) - 1 / δ) / 2), by positivity,
    fun p => Real.smoothTransition (δ * (log (r0 ^ 2) - log (p.1 ^ 2 + p.2 ^ 2))),
    fun p => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, fun p hp0 hp => ?_, fun p hp => ?_, fun p hp0 => ?_⟩
  · have h0 : 0 < p.1 ^ 2 + p.2 ^ 2 := lt_of_lt_of_le (by have := norm_pos_iff.2 hp0; positivity) (hn p).1
    refine Real.smoothTransition.one_of_one_le ?_
    have h1 := (Real.lt_sqrt (norm_nonneg p)).1 hp
    have h2 := (Real.log_lt_iff_lt_exp h0).2 (show p.1 ^ 2 + p.2 ^ 2 < exp (log (r0 ^ 2) - 1 / δ) by linarith [(hn p).2])
    have h3 : δ * (1 / δ) = 1 := by field_simp
    nlinarith
  · refine Real.smoothTransition.zero_of_nonpos ?_
    have h1 : r0 ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := le_trans (by gcongr) (hn p).1
    have := Real.log_le_log (by positivity) h1
    nlinarith
  · have hpp := norm_pos_iff.2 hp0
    have h0 : 0 < p.1 ^ 2 + p.2 ^ 2 := lt_of_lt_of_le (by positivity) (hn p).1
    refine ⟨cS.contDiffAt.comp p (contDiffAt_const.mul (contDiffAt_const.sub
      (((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)).log h0.ne'))), ?_⟩
    have d1 : HasFDerivAt (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2)
        ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 * p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      refine (((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2).add ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).pow 2)).congr_fderiv ?_
      ext <;> simp
    have d2 := ((((Real.hasDerivAt_log h0.ne').const_sub (log (r0 ^ 2))).const_mul δ))
    have d3 := (cS.differentiable (by simp) (δ * (log (r0 ^ 2) - log (p.1 ^ 2 + p.2 ^ 2)))).hasDerivAt.comp (p.1 ^ 2 + p.2 ^ 2) d2
    have hf := (d3.comp_hasFDerivAt p d1).fderiv
    rw [← le_div_iff₀ hpp]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    refine le_trans (le_of_eq (congrArg (fun A : (ℝ × ℝ) →L[ℝ] ℝ => ‖A v‖) hf)) ?_
    have e1 : |2 * p.1 * v.1 + 2 * p.2 * v.2| ≤ 4 * ‖p‖ * ‖v‖ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two]
      have := mul_le_mul (norm_fst_le p) (norm_fst_le v) (norm_nonneg _) (norm_nonneg _)
      have := mul_le_mul (norm_snd_le p) (norm_snd_le v) (norm_nonneg _) (norm_nonneg _)
      simp only [Real.norm_eq_abs] at *
      linarith
    have e2 : |(2 * p.1 * v.1 + 2 * p.2 * v.2) / (p.1 ^ 2 + p.2 ^ 2)| ≤ 4 * ‖v‖ / ‖p‖ := by
      rw [abs_div, abs_of_pos h0, div_le_div_iff₀ h0 hpp]
      calc _ ≤ 4 * ‖p‖ * ‖v‖ * ‖p‖ := by gcongr
        _ = 4 * ‖v‖ * ‖p‖ ^ 2 := by ring
        _ ≤ _ := by gcongr; exact (hn p).1
    have e3 : ∀ m : ℝ, m * (δ * -(p.1 ^ 2 + p.2 ^ 2)⁻¹) * (2 * p.1 * v.1 + 2 * p.2 * v.2) =
        -(m * (δ * ((2 * p.1 * v.1 + 2 * p.2 * v.2) / (p.1 ^ 2 + p.2 ^ 2)))) := fun m => by ring
    calc _ = |deriv Real.smoothTransition (δ * (log (r0 ^ 2) - log (p.1 ^ 2 + p.2 ^ 2)))| * (δ * |(2 * p.1 * v.1 + 2 * p.2 * v.2) / (p.1 ^ 2 + p.2 ^ 2)|) := by
          simp only [_root_.smul_apply, _root_.add_apply, smul_eq_mul, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
          rw [e3, norm_neg, norm_mul, norm_mul, Real.norm_of_nonneg hδ.le]; rfl
      _ ≤ C * (δ * (4 * ‖v‖ / ‖p‖)) := by gcongr; exact hC _
      _ = 4 * C * δ / ‖p‖ * ‖v‖ := by ring
      _ ≤ _ := by gcongr
lemma cut_cont {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {κ : ℝ × ℝ → ℝ} (h1 : ∀ p, 0 ≤ κ p ∧ κ p ≤ 1)
    (h2 : ∀ p, p ≠ 0 → ContinuousAt κ p) {Q : E3 → V} (hQ : Continuous Q) (h0 : ∀ w : E3, w.1 = 0 → Q w = 0) :
    Continuous fun w : E3 => κ w.1 • Q w := by
  refine continuous_iff_continuousAt.2 fun w => ?_
  by_cases hw : w.1 = 0
  · have h3 := (hQ.tendsto w).norm
    rw [h0 w hw, norm_zero] at h3
    change Tendsto _ _ (𝓝 (κ w.1 • Q w))
    rw [h0 w hw, smul_zero]
    refine squeeze_zero_norm (fun z => ?_) h3
    rw [norm_smul, Real.norm_of_nonneg (h1 _).1]
    nlinarith [norm_nonneg (Q z), (h1 z.1).2]
  · exact ((h2 _ hw).comp continuousAt_fst).smul hQ.continuousAt
lemma cut_d {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {κ : ℝ × ℝ → ℝ} {Q : E3 → V} {w : E3} {K θ : ℝ}
    (h1 : 0 ≤ κ w.1 ∧ κ w.1 ≤ 1) (hκ : DifferentiableAt ℝ κ w.1) (hκ' : ‖fderiv ℝ κ w.1‖ * ‖w.1‖ ≤ θ) (hK : 0 ≤ K)
    (hQ : DifferentiableAt ℝ Q w) (hQd : ∀ v : ℝ × ℝ, ‖fderiv ℝ Q w (v, 0)‖ ≤ K * ‖v‖) (hQ0 : ‖Q w‖ ≤ K * ‖w.1‖) (v : ℝ × ℝ) :
    ‖fderiv ℝ (fun w : E3 => κ w.1 • Q w) w (v, 0)‖ ≤ (K + θ * K) * ‖v‖ := by
  have hd := (hκ.hasFDerivAt.comp w (hasFDerivAt_fst (𝕜 := ℝ) (p := w))).smul hQ.hasFDerivAt
  refine le_trans (le_of_eq (congrArg (fun A : E3 →L[ℝ] V => ‖A (v, 0)‖) hd.fderiv)) ?_
  change ‖κ w.1 • fderiv ℝ Q w (v, 0) + fderiv ℝ κ w.1 v • Q w‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg h1.1]
  have a1 := mul_le_mul h1.2 (hQd v) (norm_nonneg _) zero_le_one
  have a2 := mul_le_mul ((fderiv ℝ κ w.1).le_opNorm v) hQ0 (norm_nonneg _) (by positivity)
  have a3 := mul_le_mul_of_nonneg_right hκ' (mul_nonneg hK (norm_nonneg v))
  linarith
lemma grow {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : E3 → V} {K r : ℝ} (hQ : Continuous Q)
    (h0 : ∀ w : E3, w.1 = 0 → Q w = 0) (hK : 0 ≤ K) (hd : ∀ w : E3, w.1 ≠ 0 → ‖w.1‖ ≤ r → |w.2| ≤ 1 →
      DifferentiableAt ℝ Q w ∧ ∀ v : ℝ × ℝ, ‖fderiv ℝ Q w (v, 0)‖ ≤ K * ‖v‖) {w : E3} (hw : ‖w.1‖ ≤ r) (he : |w.2| ≤ 1) :
    ‖Q w‖ ≤ K * ‖w.1‖ := by
  have := ray (g := fun p => Q (p, w.2)) (K := K) (hQ.comp (continuous_id.prodMk continuous_const)).continuousOn (fun p hp hp0 => by
    obtain ⟨a1, a2⟩ := hd (p, w.2) hp0 (mem_closedBall_zero_iff.1 hp) he
    exact ⟨_, a1.hasFDerivAt.comp p (hasFDerivAt_prodMk_left p w.2), ContinuousLinearMap.opNorm_le_bound _ hK a2⟩)
    (mem_closedBall_zero_iff.2 hw)
  simpa only [h0 (0, w.2) rfl, sub_zero] using this
lemma fd2 (f : E3 → ℝ) (w : E3) (v : ℝ × ℝ) : fderiv ℝ f w (v, 0) = v.1 * dX f w + v.2 * dY f w := by
  have : ((v, 0) : E3) = v.1 • (((1, 0), 0) : E3) + v.2 • (((0, 1), 0) : E3) := by ext <;> simp
  rw [this, map_add, map_smul, map_smul]; rfl
lemma fd2_le {f : E3 → ℝ} {w : E3} {s t : ℝ} (h1 : |dX f w| ≤ s) (h2 : |dY f w| ≤ t) (v : ℝ × ℝ) : |fderiv ℝ f w (v, 0)| ≤ (s + t) * ‖v‖ := by
  rw [fd2]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have := mul_le_mul (norm_fst_le v) h1 (abs_nonneg _) (norm_nonneg _)
  have := mul_le_mul (norm_snd_le v) h2 (abs_nonneg _) (norm_nonneg _)
  simp only [Real.norm_eq_abs] at *
  linarith
lemma near_id {A : (ℝ × ℝ) →L[ℝ] ℝ × ℝ} {ε : ℝ} (h : ‖A - .id ℝ (ℝ × ℝ)‖ ≤ ε) (v : ℝ × ℝ) : ‖A v - v‖ ≤ ε * ‖v‖ := by
  have h1 := (A - .id ℝ (ℝ × ℝ)).le_opNorm v
  have h2 : (A - .id ℝ (ℝ × ℝ)) v = A v - v := rfl
  rw [h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right h (norm_nonneg v))
lemma fst_d {B : ℝ × ℝ → ℝ × ℝ} {w : E3} (h : DifferentiableAt ℝ B w.1) :
    HasFDerivAt (fun w : E3 => B w.1) ((fderiv ℝ B w.1).comp (.fst ℝ (ℝ × ℝ) ℝ)) w :=
  HasFDerivAt.comp w h.hasFDerivAt hasFDerivAt_fst
theorem glue {u η X G : E3 → ℝ} (hu : TS 4 u) (hη : TS 4 η) (hX : TS 7 X) (hG : TS 6 G)
    (hs : TS 1 (fun w => dY η w - √(1 + dY u w ^ 2)))
    (hR : ∀ N, TS N (z0 (R1 u η X G)) ∧ TS N (z0 (R2 u η X G)) ∧ TS N (z0 (R3 u η X G)))
    (h0 : ∀ w : E3, w.1 = 0 → η w = 0 ∧ X w = 0 ∧ G w = 0)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1 / 2) (hc' : ∀ w : E3, w.1 ≠ 0 → |dY u w| ≤ c)
    {B : ℝ × ℝ → ℝ × ℝ} (hBc : Continuous B) (hB0 : B 0 = 0)
    (hB : ∀ ε > 0, ∃ r > 0, ∀ p, p ≠ 0 → ‖p‖ < r → ContDiffAt ℝ ∞ B p ∧ ‖fderiv ℝ B p - .id ℝ (ℝ × ℝ)‖ ≤ ε)
    {r1 : ℝ} (hr1 : 0 < r1) :
    ∃ r > 0, r < r1 ∧ ∃ E : E3 → ℝ × ℝ, ∃ F : E3 → ℝ, Continuous E ∧ Continuous F ∧ (∀ w : E3, w.1 = 0 → E w = 0 ∧ F w = 0) ∧
      (∀ w : E3, ‖w.1‖ ≤ r → |w.2| ≤ 1 → |F w| ≤ r / 8) ∧
      (∀ w : E3, r / 4 ≤ ‖w.1‖ → E w = B w.1 ∧ F w = 0) ∧
      (∃ ρ > 0, ∀ w : E3, ‖w.1‖ < ρ → E w = (w.1.1 + X w, η w / √(1 + c ^ 2)) ∧ F w = G w) ∧
      (∀ w : E3, w.1 ≠ 0 → ‖w.1‖ ≤ r → |w.2| ≤ 1 → ContDiffAt ℝ ∞ E w ∧ ContDiffAt ℝ ∞ F w ∧ ContDiffAt ℝ ∞ u w ∧
        ‖(fderiv ℝ E w).comp (.inl ℝ (ℝ × ℝ) ℝ) - .id ℝ (ℝ × ℝ)‖ ≤ 1 / 2 ∧
        ∀ v : ℝ × ℝ, v ≠ 0 → w.2 * fderiv ℝ F w (v, 0) ^ 2 < v.1 ^ 2 + v.2 ^ 2) ∧
      ∃ h11 h12 h22 : E3 → ℝ, (∀ h ∈ ({h11, h12, h22} : Set (E3 → ℝ)), ContDiffOn ℝ ∞ h {z | ‖z.1‖ < r / 2 ∧ |z.2| < 1}) ∧
        (∀ e, |e| < 1 → h11 ((0, 0), e) = 1 ∧ h12 ((0, 0), e) = 0 ∧ h22 ((0, 0), e) = 1 + c ^ 2) ∧
        (∀ z : E3, ‖z.1‖ < r / 2 → |z.2| < 1 → ∀ a b : ℝ, (a, b) ≠ 0 → 0 < h11 z * a ^ 2 + 2 * h12 z * a * b + h22 z * b ^ 2) ∧
        ∀ w : E3, w.1 ≠ 0 → ‖w.1‖ < r / 3 → |w.2| < 1 → ∀ v : ℝ × ℝ, ∀ a b : ℝ, (a, b) = fderiv ℝ E w (v, 0) →
          exp (2 * F w) * (h11 (E w, w.2) * a ^ 2 + 2 * h12 (E w, w.2) * a * b + h22 (E w, w.2) * b ^ 2) +
            w.2 * fderiv ℝ F w (v, 0) ^ 2 = v.1 ^ 2 + v.2 ^ 2 + fderiv ℝ u w (v, 0) ^ 2 := by
  obtain ⟨rm, hrm, hsm, -, -, -, -, -, k11, k12, k22, hk, hk0, -, hki⟩ := metric hη hX hG hs hR h0 hc0 hc hc'
  set k := √(1 + c ^ 2)
  obtain ⟨rB, hrB, hB⟩ := hB (1 / 32) (by norm_num)
  obtain ⟨r2, p2, s2⟩ := ((hG.dX (N := 5)).mono (by norm_num : 1 ≤ 5)).sml (by norm_num : (0 : ℝ) < 1 / 16) 1
  obtain ⟨r3, p3, s3⟩ := ((hG.dY (N := 2)).mono (by norm_num : 1 ≤ 2)).sml (by norm_num : (0 : ℝ) < 1 / 16) 1
  obtain ⟨r, hr, hrr⟩ : ∃ r > 0, r < rm ∧ r < rB ∧ r < r2 ∧ r < r3 ∧ r < r1 := by
    have hm : 0 < min (min (min rm rB) (min r2 r3)) r1 := by positivity
    obtain ⟨r, hr, h⟩ := exists_between hm
    simp only [lt_min_iff] at h
    exact ⟨r, hr, h.1.1.1, h.1.1.2, h.1.2.1, h.1.2.2, h.2⟩
  obtain ⟨lm, lB, l2, l3, l1⟩ := hrr
  obtain ⟨ρ, hρ, κ, κ1, κ2, κ3, κ4⟩ := cutoff (by norm_num : (0 : ℝ) < 1 / 16) (show 0 < r / 4 by linarith)
  obtain ⟨E1, hE1⟩ : ∃ E1 : E3 → ℝ × ℝ, E1 = fun w => (w.1.1 + X w, η w / k) := ⟨_, rfl⟩
  have hE1c : Continuous E1 := by
    rw [hE1]
    exact (cx.continuous.add ((hX.mono (by norm_num)).cont fun w hw => (h0 w hw).2.1)).prodMk
      (((hη.mono (by norm_num)).cont fun w hw => (h0 w hw).1).div_const k)
  have hGc : Continuous G := (hG.mono (by norm_num)).cont fun w hw => (h0 w hw).2.2
  have hE0 : ∀ w : E3, w.1 = 0 → E1 w = 0 := fun w hw => by
    simp only [hE1, h0 w hw, hw, zero_div, add_zero, Prod.fst_zero]; rfl
  have hE1s : ∀ w : E3, w.1 ≠ 0 → ContDiffAt ℝ ∞ E1 w := fun w hw => by
    rw [hE1]
    exact (cx.contDiffAt.add (hX.cd hw)).prodMk ((hη.cd hw).div_const k)
  have hE1d : ∀ w : E3, w.1 ≠ 0 → ∀ v : ℝ × ℝ, fderiv ℝ E1 w (v, 0) = (fderiv ℝ (fun w : E3 => w.1.1 + X w) w (v, 0),
      fderiv ℝ (fun w => η w / k) w (v, 0)) := fun w hw v => by
    rw [hE1]
    exact congrArg (· ((v, 0) : E3)) (((cx.contDiffAt.add (hX.cd hw)).differentiableAt (by simp)).hasFDerivAt.prodMk
      (((hη.cd hw).div_const k).differentiableAt (by simp)).hasFDerivAt).fderiv
  have hP0 : ∀ w : E3, w.1 = 0 → E1 w - B w.1 = 0 := fun w hw => by rw [hE0 w hw, hw, hB0, sub_zero]
  have hPc : Continuous fun w : E3 => E1 w - B w.1 := hE1c.sub (hBc.comp continuous_fst)
  have hBd : ∀ w : E3, w.1 ≠ 0 → ‖w.1‖ ≤ r → HasFDerivAt (fun w : E3 => B w.1) ((fderiv ℝ B w.1).comp (.fst ℝ (ℝ × ℝ) ℝ)) w ∧
      ∀ v, ‖fderiv ℝ B w.1 v - v‖ ≤ 1 / 32 * ‖v‖ := fun w hw hwr => by
    obtain ⟨b1, b2⟩ := hB w.1 hw (by linarith)
    exact ⟨fst_d (b1.differentiableAt (by simp)), near_id b2⟩
  have hPd : ∀ w : E3, w.1 ≠ 0 → ‖w.1‖ ≤ r → |w.2| ≤ 1 → DifferentiableAt ℝ (fun w : E3 => E1 w - B w.1) w ∧
      ∀ v : ℝ × ℝ, ‖fderiv ℝ (fun w : E3 => E1 w - B w.1) w (v, 0)‖ ≤ 13 / 32 * ‖v‖ := by
    intro w hw hwr he
    obtain ⟨b1, b2⟩ := hBd w hw hwr
    have hd := ((hE1s w hw).differentiableAt (by simp)).hasFDerivAt.sub b1
    refine ⟨hd.differentiableAt, fun v => ?_⟩
    refine le_trans (le_of_eq (congrArg (fun A : E3 →L[ℝ] ℝ × ℝ => ‖A (v, 0)‖) hd.fderiv)) ?_
    change ‖fderiv ℝ E1 w (v, 0) - fderiv ℝ B w.1 v‖ ≤ _
    obtain ⟨c1, c2, c3, c4⟩ := hsm w hw (by linarith) he
    have g1 : ‖fderiv ℝ E1 w (v, 0) - v‖ ≤ 3 / 8 * ‖v‖ := by
      have hv := norm_nonneg v
      rw [hE1d w hw]
      refine max_le ?_ ?_
      · have e1 : fderiv ℝ (fun w : E3 => w.1.1 + X w) w (v, 0) = v.1 + fderiv ℝ X w (v, 0) :=
          congrArg (· ((v, 0) : E3)) (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt.add
            (hX.diff hw).hasFDerivAt).fderiv
        change |fderiv ℝ (fun w : E3 => w.1.1 + X w) w (v, 0) - v.1| ≤ _
        rw [e1, add_sub_cancel_left]
        exact (fd2_le c1 c2 v).trans (by linarith)
      · have h := ((hη.diff hw).hasFDerivAt.const_mul k⁻¹).fderiv
        change |fderiv ℝ (fun w : E3 => η w / k) w (v, 0) - v.2| ≤ _
        rw [show (fun w => η w / k) = fun w => k⁻¹ * η w by ext w; ring, h]
        simp only [_root_.smul_apply, smul_eq_mul, fd2]
        rw [show k⁻¹ * (v.1 * dX η w + v.2 * dY η w) - v.2 = v.1 * (dX η w / k) + v.2 * (dY η w / k - 1) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have := mul_le_mul (norm_fst_le v) c3 (abs_nonneg _) hv
        have := mul_le_mul (norm_snd_le v) c4 (abs_nonneg _) hv
        simp only [Real.norm_eq_abs] at *
        linarith
    have g2 := norm_sub_le (fderiv ℝ E1 w (v, 0) - v) (fderiv ℝ B w.1 v - v)
    rw [sub_sub_sub_cancel_right] at g2
    linarith [b2 v]
  have hGd : ∀ w : E3, w.1 ≠ 0 → ‖w.1‖ ≤ r → |w.2| ≤ 1 → DifferentiableAt ℝ G w ∧ ∀ v : ℝ × ℝ, ‖fderiv ℝ G w (v, 0)‖ ≤ 1 / 8 * ‖v‖ :=
    fun w hw hwr he => ⟨hG.diff hw, fun v => (fd2_le (s2 w hw (by linarith) he).le (s3 w hw (by linarith) he).le v).trans (by linarith)⟩
  have hκc : ∀ p, p ≠ 0 → ContinuousAt κ p := fun p hp => (κ4 p hp).1.continuousAt
  obtain ⟨E, hE⟩ : ∃ E : E3 → ℝ × ℝ, E = fun w => B w.1 + κ w.1 • (E1 w - B w.1) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : E3 → ℝ, F = fun w => κ w.1 • G w := ⟨_, rfl⟩
  have hEc : Continuous E := by rw [hE]; exact (hBc.comp continuous_fst).add (cut_cont κ1 hκc hPc hP0)
  have hFc : Continuous F := by rw [hF]; exact cut_cont κ1 hκc hGc fun w hw => (h0 w hw).2.2
  have hEF0 : ∀ w : E3, w.1 = 0 → E w = 0 ∧ F w = 0 := fun w hw => by
    simp only [hE, hF, hE0 w hw, (h0 w hw).2.2, hw, hB0, sub_zero, smul_zero, add_zero, and_self]
  have hnear : ∀ w : E3, ‖w.1‖ < ρ → E w = E1 w ∧ F w = G w := fun w hw => by
    by_cases hw0 : w.1 = 0
    · rw [(hEF0 w hw0).1, (hEF0 w hw0).2, hE0 w hw0, (h0 w hw0).2.2]; exact ⟨rfl, rfl⟩
    · simp only [hE, hF, κ2 _ hw0 hw, one_smul, add_sub_cancel, and_self]
  have hd : ∀ w : E3, w.1 ≠ 0 → ‖w.1‖ ≤ r → |w.2| ≤ 1 → ContDiffAt ℝ ∞ E w ∧ ContDiffAt ℝ ∞ F w ∧ ContDiffAt ℝ ∞ u w ∧
      ‖(fderiv ℝ E w).comp (.inl ℝ (ℝ × ℝ) ℝ) - .id ℝ (ℝ × ℝ)‖ ≤ 1 / 2 ∧
      ∀ v : ℝ × ℝ, v ≠ 0 → w.2 * fderiv ℝ F w (v, 0) ^ 2 < v.1 ^ 2 + v.2 ^ 2 := by
    intro w hw hwr he
    obtain ⟨m1, m2⟩ := κ4 _ hw
    have cκ' : ContDiffAt ℝ ∞ (fun w : E3 => κ w.1) w := m1.comp w contDiffAt_fst
    have cB : ContDiffAt ℝ ∞ (fun w : E3 => B w.1) w := (hB w.1 hw (by linarith)).1.comp w contDiffAt_fst
    have cP := cκ'.smul ((hE1s w hw).sub cB)
    refine ⟨by rw [hE]; exact cB.add cP, by rw [hF]; exact cκ'.smul (hG.cd hw), hu.cd hw, ?_, fun v hv => ?_⟩
    · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
      have g1 := cut_d (κ1 w.1) (m1.differentiableAt (by simp)) m2 (by norm_num) (hPd w hw hwr he).1 (hPd w hw hwr he).2
        (grow hPc hP0 (by norm_num) hPd hwr he) v
      obtain ⟨b1, b2⟩ := hBd w hw hwr
      have e1 := (b1.add (cP.differentiableAt (by simp)).hasFDerivAt).fderiv
      change ‖fderiv ℝ E w (v, 0) - v‖ ≤ _
      have e2 : fderiv ℝ E w (v, 0) = fderiv ℝ B w.1 v + fderiv ℝ (fun w : E3 => κ w.1 • (E1 w - B w.1)) w (v, 0) := by
        rw [hE]; exact congrArg (· ((v, 0) : E3)) e1
      rw [e2, add_sub_right_comm]
      refine (norm_add_le _ _).trans ?_
      linarith [b2 v, norm_nonneg v]
    · have g1 := cut_d (κ1 w.1) (m1.differentiableAt (by simp)) m2 (by norm_num) (hGd w hw hwr he).1 (hGd w hw hwr he).2
        (grow hGc (fun w hw => (h0 w hw).2.2) (by norm_num) hGd hwr he) v
      rw [← hF] at g1
      have hv0 := norm_pos_iff.2 hv
      have g2 : |fderiv ℝ F w (v, 0)| ≤ 1 / 2 * ‖v‖ := le_trans g1 (by nlinarith)
      have g3 := pow_le_pow_left₀ (abs_nonneg _) g2 2
      rw [sq_abs] at g3
      have g4 : ‖v‖ ^ 2 ≤ v.1 ^ 2 + v.2 ^ 2 := by
        rcases max_choice ‖v.1‖ ‖v.2‖ with h | h <;> rw [Prod.norm_def, h, Real.norm_eq_abs, sq_abs] <;> nlinarith [sq_nonneg v.1, sq_nonneg v.2]
      have g5 := (abs_le.1 he).2
      nlinarith [mul_le_mul_of_nonneg_right g5 (sq_nonneg (fderiv ℝ F w (v, 0))), pow_pos hv0 2]
  have hρ' : 0 < min ρ (rm / 3) := by positivity
  refine ⟨r, hr, l1, E, F, hEc, hFc, hEF0, ?_, fun w hw => ?_, ⟨ρ, hρ, fun w hw => ?_⟩, hd,
    push hr hEc (fun w hw => (hEF0 w hw).1) hd hρ' (fun h hh => (hk h hh).mono fun z hz => ⟨?_, hz.2⟩) hk0 (by positivity)
      fun w hw hwr he v a b hab => ?_⟩
  · intro w hw he
    have b := grow hGc (fun w hw => (h0 w hw).2.2) (by norm_num) hGd hw he
    rw [Real.norm_eq_abs] at b
    simp only [hF, smul_eq_mul, abs_mul, abs_of_nonneg (κ1 w.1).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (κ1 _).2).trans (by linarith)
  · simp only [hE, hF, κ3 _ hw, zero_smul, add_zero, and_self]
  · rw [(hnear w hw).1, (hnear w hw).2, hE1]; exact ⟨rfl, rfl⟩
  · have := (lt_min_iff.1 hz.1).2
    change ‖z.1‖ < rm / 2
    linarith
  · obtain ⟨w1, w2⟩ := lt_min_iff.1 hwr
    have hev : ∀ᶠ z : E3 in 𝓝 w, ‖z.1‖ < ρ := (isOpen_lt continuous_fst.norm continuous_const).mem_nhds w1
    have e1 : E =ᶠ[𝓝 w] E1 := by filter_upwards [hev] with z hz using (hnear z hz).1
    have e2 : F =ᶠ[𝓝 w] G := by filter_upwards [hev] with z hz using (hnear z hz).2
    rw [e1.fderiv_eq, hE1d w hw] at hab
    rw [e2.fderiv_eq, e1.eq_of_nhds, e2.eq_of_nhds]
    have := hki w hw w2.le he v a b (congrArg Prod.fst hab) (congrArg Prod.snd hab)
    rw [hE1]
    exact this
end OMA.TwoScale
namespace OMA.TwoScale
lemma dY_u_le {u : E3 → ℝ} {Φ : ℝ → ℝ} {c : ℝ} (hΦ : ContDiff ℝ ∞ Φ) (h1 : ∀ s, |deriv Φ s| ≤ 1) (hc : 0 ≤ c)
    (hu : ∀ w : E3, u w = if w.1.1 = 0 then c * |w.1.2| else c * w.1.1 ^ 4 * Φ (w.1.2 / w.1.1 ^ 4)) (w : E3) :
    |dY u w| ≤ c := by
  by_cases hd : DifferentiableAt ℝ u w
  swap
  · simpa [dY, fderiv_zero_of_not_differentiableAt hd] using hc
  obtain ⟨⟨x, y⟩, e⟩ := w
  have hl : HasDerivAt (fun t : ℝ => (((x, t), e) : E3)) ((0, 1), 0) y :=
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y)).prodMk (hasDerivAt_const y e)
  have h : HasDerivAt (fun t : ℝ => u ((x, t), e)) (dY u ((x, y), e)) y :=
    HasFDerivAt.comp_hasDerivAt y hd.hasFDerivAt hl
  by_cases hx : x = 0
  · refine h.le_of_lip' hc (Eventually.of_forall fun t => ?_)
    simp only [hu, hx, if_true, ← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub t y) hc
  · have h2 := (((hΦ.differentiable (by simp)) (y / x ^ 4)).hasDerivAt.comp y
      ((hasDerivAt_id y).div_const (x ^ 4))).const_mul (c * x ^ 4)
    have h3 : (fun t : ℝ => u ((x, t), e)) = fun t => c * x ^ 4 * (Φ ∘ fun t => id t / x ^ 4) t := by
      funext t; simp [hu, hx]
    rw [h3] at h
    have h4 : dY u ((x, y), e) = c * deriv Φ (y / x ^ 4) := by
      rw [h.unique h2]; field_simp
    rw [h4, abs_mul, abs_of_nonneg hc]
    exact mul_le_of_le_one_right hc (h1 _)
lemma cont_u {u : E3 → ℝ} {Φ : ℝ → ℝ} {c : ℝ} (hΦ : ContDiff ℝ ∞ Φ) (h1 : ∀ s, 1 ≤ |s| → Φ s = |s|)
    (hu : ∀ w : E3, u w = if w.1.1 = 0 then c * |w.1.2| else c * w.1.1 ^ 4 * Φ (w.1.2 / w.1.1 ^ 4)) :
    Continuous u := by
  have hψ : Continuous fun s => Φ s - |s| := hΦ.continuous.sub continuous_abs
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hψ.continuousOn
  have hK' : ∀ s, ‖Φ s - |s|‖ ≤ max K 0 := fun s => by
    by_cases hs : |s| ≤ 1
    · exact (hK s (abs_le.1 hs)).trans (le_max_left _ _)
    · simp [h1 s (not_le.1 hs).le]
  have e : u = fun w => c * (|w.1.2| + w.1.1 ^ 4 * (Φ (w.1.2 / w.1.1 ^ 4) - |w.1.2 / w.1.1 ^ 4|)) := by
    funext w
    rw [hu]
    split_ifs with h
    · simp [h]
    · have : 0 < w.1.1 ^ 4 := by positivity
      rw [abs_div, abs_of_pos this]; field_simp; ring
  rw [e]
  refine continuous_const.mul ((cy.continuous.abs).add (continuous_iff_continuousAt.2 fun w => ?_))
  by_cases h : w.1.1 = 0
  · have h0 : Tendsto (fun w : E3 => w.1.1 ^ 4 * max K 0) (𝓝 w) (𝓝 0) := by
      have : Continuous fun w : E3 => w.1.1 ^ 4 * max K 0 := (cx.continuous.pow 4).mul continuous_const
      simpa [h] using this.tendsto w
    have : Tendsto (fun w : E3 => w.1.1 ^ 4 * (Φ (w.1.2 / w.1.1 ^ 4) - |w.1.2 / w.1.1 ^ 4|)) (𝓝 w) (𝓝 0) :=
      squeeze_zero_norm (fun z => by
        rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ z.1.1 ^ 4)]
        exact mul_le_mul_of_nonneg_left (hK' _) (by positivity)) h0
    simpa [ContinuousAt, h] using this
  · have hx := (cx.continuous.pow 4).continuousAt (x := w)
    exact hx.mul (hψ.continuousAt.comp (cy.continuous.continuousAt.div hx (pow_ne_zero 4 h)))
lemma cont_B {v : ℝ × ℝ → ℝ} (hv : Continuous v) (h0 : v 0 = 0) {β : ℝ × ℝ → ℝ}
    (hβ : ∀ p, β p = 1 / (√(p.1 ^ 2 + p.2 ^ 2 + (v p - 1 / 2) ^ 2) + 1 / 2 - v p)) :
    Continuous β ∧ β 0 = 1 ∧ Continuous (fun p : ℝ × ℝ => (p.1 * β p, p.2 * β p)) := by
  have hD : ∀ p : ℝ × ℝ, 0 < √(p.1 ^ 2 + p.2 ^ 2 + (v p - 1 / 2) ^ 2) + 1 / 2 - v p := fun p => by
    by_cases hp : p = 0
    · have := Real.sqrt_nonneg (p.1 ^ 2 + p.2 ^ 2 + (v p - 1 / 2) ^ 2)
      rw [hp, h0] at this ⊢; linarith
    · have h2 : 0 < p.1 ^ 2 + p.2 ^ 2 := by
        by_contra h
        exact hp (Prod.ext (by simp; nlinarith [sq_nonneg p.1, sq_nonneg p.2]) (by simp; nlinarith [sq_nonneg p.1, sq_nonneg p.2]))
      have := (le_abs_self _).trans_lt (Real.lt_sqrt_of_sq_lt (x := |v p - 1 / 2|)
        (y := p.1 ^ 2 + p.2 ^ 2 + (v p - 1 / 2) ^ 2) (by rw [sq_abs]; linarith))
      linarith
  have hc : Continuous β := by
    rw [funext hβ]
    exact continuous_const.div (((((continuous_fst.pow 2).add (continuous_snd.pow 2)).add
      ((hv.sub continuous_const).pow 2)).sqrt.add continuous_const).sub hv) fun p => (hD p).ne'
  refine ⟨hc, ?_, (continuous_fst.mul hc).prodMk (continuous_snd.mul hc)⟩
  rw [hβ, h0]
  have : √((0 : ℝ × ℝ).1 ^ 2 + (0 : ℝ × ℝ).2 ^ 2 + (0 - 1 / 2) ^ 2) = 1 / 2 := by
    rw [show (0 : ℝ × ℝ).1 ^ 2 + (0 : ℝ × ℝ).2 ^ 2 + (0 - 1 / 2 : ℝ) ^ 2 = (1 / 2) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [this]; norm_num
lemma cont_Bu {u : E3 → ℝ} {Φ : ℝ → ℝ} {c : ℝ} (hΦ : ContDiff ℝ ∞ Φ) (h1 : ∀ s, 1 ≤ |s| → Φ s = |s|)
    (hu : ∀ w : E3, u w = if w.1.1 = 0 then c * |w.1.2| else c * w.1.1 ^ 4 * Φ (w.1.2 / w.1.1 ^ 4))
    {β : ℝ × ℝ → ℝ} (hβ : ∀ p, β p = 1 / (√(p.1 ^ 2 + p.2 ^ 2 + (u (p, 0) - 1 / 2) ^ 2) + 1 / 2 - u (p, 0)))
    {B : ℝ × ℝ → ℝ × ℝ} (hB : ∀ p, B p = (p.1 * β p, p.2 * β p)) :
    Continuous β ∧ β 0 = 1 ∧ Continuous B ∧ B 0 = 0 := by
  obtain ⟨a, b, d⟩ := cont_B (v := fun p => u (p, 0))
    ((cont_u hΦ h1 hu).comp (continuous_id.prodMk continuous_const)) (by simp [hu]) hβ
  exact ⟨a, b, by rwa [funext hB], by simp [hB]⟩
end OMA.TwoScale
end
noncomputable section
open OMA.S_mo_495278 Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace OMA.Example
open CB TwoScale
def U3 (w : E3) := U w.1
def sndD {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : V → W) (x v : V) := fderiv ℝ (fderiv ℝ f) x v v
def spec_quad (E : E3 → P) (F : E3 → ℝ) : Prop :=
    ∃ C > (0:ℝ), ∃ δ > (0:ℝ), ∀ p : P, ∀ e : ℝ, p ≠ 0 → ‖p‖ < δ → |e| ≤ 1 →
    |F (p,e)| ≤ C * ‖p‖^2 ∧ (∀ v : P, |fderiv ℝ F (p,e) (v,0)| ≤ C * ‖p‖ * ‖v‖) ∧
    ∀ A : P →L[ℝ] ℝ, A.comp (fderiv ℝ (fun y => E (y,e)) p) = fderiv ℝ (fun y => F (y,e)) p →
    ∀ v, sndD (fun y => F (y,e)) p v - A (sndD (fun y => E (y,e)) p v) ≤ C * ‖v‖^2
def spec_hi (r : ℝ) (E : E3 → P) (F : E3 → ℝ) (H : E3 → ℝ) (I : E3 → ℝ) (L : E3 → ℝ) : Prop :=
    ∀ w : E3, w.1 ≠ 0 → ‖w.1‖ < r/3 → |w.2| < 1 → ∀ v : P, ∀ a b : ℝ, (a,b) = fderiv ℝ E w (v,0) →
    Real.exp (2 * F w) * (H (E w,w.2) * a^2 + 2 * I (E w,w.2) * a * b + L (E w,w.2) * b^2) +
    w.2 * fderiv ℝ F w (v,0)^2 = v.1^2 + v.2^2 + fderiv ℝ U3 w (v,0)^2
def spec_hp (r : ℝ) (H : E3 → ℝ) (I : E3 → ℝ) (L : E3 → ℝ) : Prop :=
    ∀ z : E3, ‖z.1‖ < r/2 → |z.2| < 1 → ∀ a b : ℝ, (a,b) ≠ 0 → 0 < H z * a^2 + 2 * I z * a * b + L z * b^2
def spec_hs (r : ℝ) (H : E3 → ℝ) (I : E3 → ℝ) (L : E3 → ℝ) : Prop :=
    ∀ h ∈ ({H,I,L} : Set (E3 → ℝ)), ContDiffOn ℝ ∞ h {z | ‖z.1‖ < r/2 ∧ |z.2| < 1}
def spec_right (r : ℝ) (E : E3 → P) (J : E3 → E3) : Prop :=
    ∀ z : E3, ‖z.1‖ ≤ r/2 → |z.2| ≤ 1 → ‖(J z).1‖ ≤ 2 * ‖z.1‖ ∧ (J z).2 = z.2 ∧ E (J z) = z.1
def spec_linear (r : ℝ) (E : E3 → P) : Prop :=
    ∀ e, |e| ≤ 1 → ∀ p ∈ closedBall (0 : P) r, ∀ q ∈ closedBall (0 : P) r,
    1/2 * ‖p - q‖ ≤ ‖E (p,e) - E (q,e)‖ ∧ ‖E (p,e) - E (q,e)‖ ≤ 3/2 * ‖p - q‖
def spec_smooth (r : ℝ) (E : E3 → P) (F : E3 → ℝ) : Prop :=
    ∀ w : E3, w.1 ≠ 0 → ‖w.1‖ ≤ r → |w.2| ≤ 1 → ContDiffAt ℝ ∞ E w ∧ ContDiffAt ℝ ∞ F w ∧ ContDiffAt ℝ ∞ U3 w ∧
    ‖(fderiv ℝ E w).comp (.inl ℝ P ℝ) - .id ℝ P‖ ≤ 1/2 ∧
    ∀ v : P, v ≠ 0 → w.2 * fderiv ℝ F w (v,0) ^ 2 < v.1 ^ 2 + v.2 ^ 2
def spec_graph (r : ℝ) : Prop :=
    ∀ w : P, ‖w‖ ≤ r → gr w ∈ frontier K' ∧ U w < 1/4 ∧ ‖B w‖ ≤ 3/2 * ‖w‖
structure Chart where
  r : ℝ
  hr : 0 < r
  hr1 : r < 1
  graph : spec_graph r
  E : E3 → P
  F : E3 → ℝ
  J : E3 → E3
  H : E3 → ℝ
  I : E3 → ℝ
  L : E3 → ℝ
  ec : Continuous E
  fc : Continuous F
  zero : ∀ w : E3, w.1 = 0 → E w = 0 ∧ F w = 0
  tiny : ∀ w : E3, ‖w.1‖ ≤ r → |w.2| ≤ 1 → |F w| ≤ r/8
  far : ∀ w : E3, r/4 ≤ ‖w.1‖ → E w = B w.1 ∧ F w = 0
  smooth : spec_smooth r E F
  linear : spec_linear r E
  right : spec_right r E J
  left : ∀ w : E3, ‖w.1‖ ≤ r/3 → |w.2| ≤ 1 → J (E w,w.2) = w
  jc : ∀ z : E3, ‖z.1‖ < r/2 → |z.2| < 1 → ContinuousAt J z
  hs : spec_hs r H I L
  hp : spec_hp r H I L
  hi : spec_hi r E F H I L
  quad : spec_quad E F
lemma Chart.make : Nonempty Chart := by
  have hu : TS 4 U3 := crease Φ_contDiff (fun _ => Φ_eq_abs_of_one_le_abs) c
  obtain ⟨η, X, G, hη, hX, hG, hs, hR, ha, hb, h0⟩ := solve0 hu
  have hy : ∀ w : E3, w.1 ≠ 0 → |dY U3 w| ≤ c := fun w _ =>
    dY_u_le Φ_contDiff abs_deriv_Φ_le_one (show 0 ≤ c by norm_num [c]) (fun _ => rfl) w
  obtain ⟨r1, hr1, hg⟩ := graphRadius
  obtain ⟨r, hr, hrr, E, F, hec, hfc, hz, ht, hf, ⟨ρ, hρ, hn⟩, hd, H, I, L, hsm, -, hp, hi⟩ :=
    glue hu hη hX hG hs hR h0 (by norm_num [c]) (by norm_num [c]) hy Bc Bz Bnear (lt_min hr1 one_pos)
  obtain ⟨hl, J, hj, hj', hjc⟩ := TwoScale.inv hr hec (fun w hw => (hz w hw).1)
    (fun w hw hwr he => ⟨_, ((hd w hw hwr he).1.differentiableAt (by simp)).hasFDerivAt,
      (hd w hw hwr he).2.2.2.1⟩)
  refine ⟨r, hr, (lt_min_iff.mp hrr).2, fun w hw => hg w (hw.trans (lt_min_iff.mp hrr).1.le),
    E,F,J,H,I,L,hec,hfc,hz,ht,hf,hd,hl,hj,hj',hjc,hsm,hp,hi,?_⟩
  have hc := crease_hyp (u := U3) Φ_contDiff (fun _ => Φ_eq_abs_of_one_le_abs)
    (c := c) deriv_deriv_Φ_nonneg Φ_sub_mul_deriv_nonneg rfl
  let k := (Real.sqrt (1 + c^2))⁻¹
  obtain ⟨s, hsp, D, hD, hess⟩ := hess_chart hu hη hX hG ha hb hc.1 k 1
  obtain ⟨C, hC, hC'⟩ := hG.bd (K := 2) (by decide) (by intro j hj; omega) 1
  obtain ⟨C1, hC1, hC1'⟩ := (hG.dX (N := 5)).bd (K := 1) (by decide) (by intro j hj; omega) 1
  obtain ⟨C2, hC2, hC2'⟩ := (hG.dY (N := 2)).bd (K := 1) (by decide) (by intro j hj; omega) 1
  refine ⟨C+C1+C2+D+1, by positivity, min (min s ρ) 1, by positivity, fun p e hx hrp he => ?_⟩
  obtain ⟨⟨hps,hpρ⟩,hp1⟩ := (lt_min_iff.trans (and_congr_left' lt_min_iff)).mp hrp
  have hpe : ‖((p,e) : E3)‖ ≤ 1 := max_le hp1.le he
  have hn1 : ∀ᶠ w in 𝓝 ((p,e) : E3), ‖w.1‖ < ρ :=
    continuous_fst.norm.continuousAt.eventually (gt_mem_nhds hpρ)
  have eqG : F =ᶠ[𝓝 ((p,e) : E3)] G := hn1.mono fun w hw => (hn w hw).2
  have eqF : (fun y => F (y,e)) =ᶠ[𝓝 p] (fun y => G (y,e)) :=
    eqG.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt
  have eqE : (fun y => E (y,e)) =ᶠ[𝓝 p] (fun y : P => (y.1 + X (y,e), k * η (y,e))) := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hpρ)] with y hy
    rw [(hn (y,e) hy).1]
    simp [k, div_eq_inv_mul]
  refine ⟨?_, fun v => ?_, fun A hA v => ?_⟩
  · rw [eqG.eq_of_nhds]
    exact (hC' _ hpe hx).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  · rw [eqG.fderiv_eq]
    have h := fd2_le (hC1' _ hpe hx) (hC2' _ hpe hx) v
    simp only [pow_one] at h
    rw [← add_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (norm_nonneg _)) (norm_nonneg _))
  · rw [eqE.fderiv_eq, eqF.fderiv_eq] at hA
    rw [sndD, sndD, eqF.fderiv.fderiv_eq, eqE.fderiv.fderiv_eq]
    exact (hess p e hx hps.le he A hA v).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
end OMA.Example
end
noncomputable section
open OMA.S_mo_495278 Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace OMA.Example
open CB TwoScale
section Bounds
variable {V W A : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup A] [NormedSpace ℝ A]
lemma snd_comp {f : W → A} {g : V → W} {x : V} (hf : ContDiffAt ℝ 2 f (g x))
    (hg : ContDiffAt ℝ 2 g x) (v : V) :
    sndD (f ∘ g) x v = fderiv ℝ f (g x) (sndD g x v) + sndD f (g x) (fderiv ℝ g x v) := by
  have he : fderiv ℝ (f ∘ g) =ᶠ[𝓝 x] fun y => (fderiv ℝ f (g y)).comp (fderiv ℝ g y) := by
    filter_upwards [hg.eventually (by norm_num), hg.continuousAt.eventually (hf.eventually (by norm_num))]
      with y hy hfy using fderiv_comp y (hfy.differentiableAt (by norm_num)) (hy.differentiableAt (by norm_num))
  have hd := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp x
    (hg.differentiableAt (by norm_num)).hasFDerivAt
  have h := hd.clm_comp ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  unfold sndD
  rw [he.fderiv_eq]
  exact congrArg (fun L : V →L[ℝ] V →L[ℝ] A => L v v) h.fderiv
lemma snd_le (f : V → W) (x v : V) :
    ‖sndD f x v‖ ≤ ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖v‖^2 := by
  rw [pow_two, ← mul_assoc]
  exact ((fderiv ℝ (fderiv ℝ f) x v).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ f) x).le_opNorm v) (norm_nonneg _))
def Test (f : V → ℝ) (x : V) (C : ℝ) : Prop :=
  ∃ b : V → ℝ, ContDiffAt ℝ 2 b x ∧ b x = f x ∧ (∀ᶠ y in 𝓝 x, f y ≤ b y) ∧
    ‖fderiv ℝ b x‖ ≤ C ∧ ∀ v, sndD b x v ≤ C * ‖v‖^2
lemma Test.mono {f : V → ℝ} {x : V} {C D : ℝ} (hf : Test f x C) (h : C ≤ D) : Test f x D := by
  obtain ⟨b,hs,he,hb,h1,h2⟩ := hf
  exact ⟨b, hs, he, hb, h1.trans h, fun v => (h2 v).trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))⟩
lemma Test.congr {f g : V → ℝ} {x : V} {C : ℝ} (hf : Test f x C)
    (he : f =ᶠ[𝓝 x] g) : Test g x C := by
  obtain ⟨b,hs,he1,hb,h1,h2⟩ := hf
  exact ⟨b,hs,he1.trans he.eq_of_nhds, (he.and hb).mono fun y h => h.1 ▸ h.2, h1, h2⟩
lemma Test.of_cd {f : V → ℝ} {x : V} {C : ℝ} (hf : ContDiffAt ℝ 2 f x)
    (h1 : ‖fderiv ℝ f x‖ ≤ C) (h2 : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C) : Test f x C := by
  refine ⟨f,hf,rfl,Eventually.of_forall fun _ => le_rfl,h1, fun v => ?_⟩
  exact (le_abs_self _).trans ((snd_le f x v).trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)))
lemma Test.comp {f : W → ℝ} {g : V → W} {x : V} {C D : ℝ} (hf : Test f (g x) C)
    (hg : ContDiffAt ℝ 2 g x) (h1 : ‖fderiv ℝ g x‖ ≤ D) (h2 : ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ D) :
    Test (f ∘ g) x (C*D + C*D^2) := by
  obtain ⟨b,hs,he,hb,hb1,hb2⟩ := hf
  have hc := (norm_nonneg _).trans hb1
  have hd := (norm_nonneg _).trans h1
  refine ⟨b ∘ g, hs.comp x hg, he, hg.continuousAt.eventually hb, ?_, fun v => ?_⟩
  · rw [fderiv_comp x (hs.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num))]
    exact (ContinuousLinearMap.opNorm_comp_le ..).trans ((mul_le_mul hb1 h1 (norm_nonneg _) hc).trans
      (le_add_of_nonneg_right (by positivity)))
  rw [snd_comp hs hg, add_mul, mul_assoc, mul_assoc, ← mul_pow]
  refine add_le_add ?_ ((hb2 _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (((fderiv ℝ g x).le_opNorm v).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))) _) hc))
  exact (le_abs_self _).trans (((fderiv ℝ b (g x)).le_opNorm _).trans (mul_le_mul hb1
    ((snd_le g x v).trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))) (norm_nonneg _) hc))
lemma cd_bounds {f : V → W} {x : V} (h : ContDiffAt ℝ 2 f x) :
    ∃ D > (0:ℝ), ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y ∧ ‖fderiv ℝ f y‖ ≤ D ∧ ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ D := by
  let D := ‖fderiv ℝ f x‖ + ‖fderiv ℝ (fderiv ℝ f) x‖ + 1
  have h1 : ‖fderiv ℝ f x‖ < D := by unfold D; linarith [norm_nonneg (fderiv ℝ (fderiv ℝ f) x)]
  have h2 : ‖fderiv ℝ (fderiv ℝ f) x‖ < D := by unfold D; linarith [norm_nonneg (fderiv ℝ f x)]
  refine ⟨D, (norm_nonneg _).trans_lt h1, ?_⟩
  filter_upwards [h.eventually (by norm_num), (h.continuousAt_fderiv (by norm_num)).norm.eventually
    (gt_mem_nhds h1), ((h.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv one_ne_zero).norm.eventually
    (gt_mem_nhds h2)] with y hy hy1 hy2 using ⟨hy, le_of_lt hy1, le_of_lt hy2⟩
end Bounds
end OMA.Example
end
noncomputable section
open OMA.S_mo_495278 Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace OMA.Example
open CB TwoScale
namespace Chart
variable (a : Chart)
def j (e : ℝ) (z : P) := (a.J (z,e)).1
def q (e : ℝ) (z : P) := a.F (a.J (z,e))
def ej (e : ℝ) (p : P) := a.E (p,e)
def fj (e : ℝ) (p : P) := a.F (p,e)
def window (z : E3) := ‖z.1‖ < a.r/2 ∧ |z.2| < 1
lemma windowOpen : IsOpen {z : E3 | a.window z} :=
  (isOpen_lt continuous_fst.norm continuous_const).inter (isOpen_lt continuous_snd.abs continuous_const)
lemma e0 (e : ℝ) : a.ej e 0 = 0 := (a.zero (0,e) rfl).1
lemma el {p : P} {e : ℝ} (hp : ‖p‖ ≤ a.r) (he : |e| < 1) : ‖a.ej e p‖ ≤ 3/2 * ‖p‖ := by
  have h := (a.linear e he.le p (mem_closedBall_zero_iff.2 hp) 0 (mem_closedBall_self a.hr.le)).2
  rwa [(a.zero (0,e) rfl).1, sub_zero, sub_zero] at h
lemma j0 {e : ℝ} (he : |e| < 1) : a.J (0,e) = (0,e) := by
  have h := a.left (0,e) (by simp; linarith [a.hr]) he.le
  rwa [(a.zero _ rfl).1] at h
lemma q0 {e : ℝ} (he : |e| < 1) : a.q e 0 = 0 := by rw [q, a.j0 he, (a.zero _ rfl).2]
lemma jinfo {z : P} {e : ℝ} (hz : ‖z‖ < a.r/2) (he : |e| < 1) :
    ‖a.j e z‖ ≤ 2 * ‖z‖ ∧ ‖a.j e z‖ < a.r ∧ a.J (z,e) = (a.j e z,e) ∧ a.ej e (a.j e z) = z := by
  obtain ⟨h1,h2,h3⟩ := a.right (z,e) hz.le he.le
  have hj : a.J (z,e) = (a.j e z,e) := Prod.ext rfl h2
  exact ⟨h1, h1.trans_lt (by dsimp; linarith), hj, by rw [ej, ← hj]; exact h3⟩
lemma jnz {z : P} {e : ℝ} (hz : ‖z‖ < a.r/2) (he : |e| < 1) (hne : z ≠ 0) : a.j e z ≠ 0 := by
  intro h
  have h1 := (a.jinfo hz he).2.2.2
  rw [h,a.e0] at h1
  exact hne h1.symm
lemma invdata {z : E3} (hz : a.window z) (hne : z.1 ≠ 0) :
    ContDiffAt ℝ ∞ a.J z ∧ (∀ v : E3, fderiv ℝ a.J z (fderiv ℝ a.E (a.J z) v, v.2) = v) ∧
    ∀ p : E3, (fderiv ℝ a.E (a.J z) (fderiv ℝ a.J z p), (fderiv ℝ a.J z p).2) = p := by
  have h1 := a.smooth (a.J z) (a.jnz hz.1 hz.2 hne) (a.jinfo hz.1 hz.2).2.1.le
    (by rw [(a.right z hz.1.le hz.2.le).2.1]; exact hz.2.le)
  refine inv_smooth (a.jc z hz.1 hz.2) h1.1 h1.2.2.2.1 ?_
  filter_upwards [a.windowOpen.mem_nhds hz] with y hy
  have h := a.right y hy.1.le hy.2.le
  exact Prod.ext h.2.2 h.2.1
lemma deriv_info {z : P} {e : ℝ} (hz : ‖z‖ < a.r/2) (he : |e| < 1) (hne : z ≠ 0) :
    ContDiffAt ℝ ∞ (a.q e) z ∧ ContDiffAt ℝ ∞ (a.j e) z ∧ ContDiffAt ℝ ∞ (a.ej e) (a.j e z) ∧
    ∀ v, fderiv ℝ a.J (z,e) (v,0) = (fderiv ℝ (a.j e) z v,0) ∧
      fderiv ℝ a.E (a.J (z,e)) (fderiv ℝ (a.j e) z v,0) = v ∧
      fderiv ℝ (a.ej e) (a.j e z) (fderiv ℝ (a.j e) z v) = v ∧
      fderiv ℝ (a.q e) z v = fderiv ℝ a.F (a.J (z,e)) (fderiv ℝ (a.j e) z v,0) ∧
      ‖fderiv ℝ (a.j e) z v‖ ≤ 2 * ‖v‖ := by
  obtain ⟨sj, -, ij⟩ := a.invdata (z := (z,e)) ⟨hz,he⟩ hne
  obtain ⟨-,hjr,hje,hjz⟩ := a.jinfo hz he
  have h := a.smooth (a.J (z,e)) (a.jnz hz he hne) hjr.le (by rw [hje]; exact he.le)
  have se : ContDiffAt ℝ ∞ a.E (a.j e z,e) := hje ▸ h.1
  have sj' : ContDiffAt ℝ ∞ (fun y => a.J (y,e)) z := sj.comp z (contDiffAt_id.prodMk contDiffAt_const)
  refine ⟨h.2.1.comp z sj', sj'.fst, se.comp (a.j e z) (f := fun y => (y,e)) (contDiffAt_id.prodMk contDiffAt_const), fun v => ?_⟩
  have dj := ((sj.differentiableAt (by simp)).hasFDerivAt.comp z (f := fun y => (y,e)) (hasFDerivAt_prodMk_left (𝕜 := ℝ) z e))
  have dv : fderiv ℝ a.J (z,e) (v,0) = (fderiv ℝ (a.j e) z v,0) := by
    have hb := congrArg Prod.snd (ij (v,0))
    refine Prod.ext ?_ hb
    exact (congrArg (fun D : P →L[ℝ] P => D v) dj.fst.fderiv).symm
  have ev := congrArg Prod.fst (ij (v,0))
  change fderiv ℝ a.E (a.J (z,e)) (fderiv ℝ a.J (z,e) (v,0)) = v at ev
  rw [dv] at ev
  refine ⟨dv,ev,?_,?_,?_⟩
  · rw [hje] at ev
    exact (congrArg (fun D : P →L[ℝ] P => D (fderiv ℝ (a.j e) z v))
      ((se.differentiableAt (by simp)).hasFDerivAt.comp (a.j e z) (f := fun y => (y,e)) (hasFDerivAt_prodMk_left (𝕜 := ℝ) (a.j e z) e)).fderiv).trans ev
  · rw [← dv]
    exact congrArg (fun D : P →L[ℝ] ℝ => D v)
      (((h.2.1.differentiableAt (by simp)).hasFDerivAt).comp z dj).fderiv
  · let w := fderiv ℝ (a.j e) z v
    have b := ((fderiv ℝ a.E (a.J (z,e))).comp (.inl ℝ P ℝ) - .id ℝ P).le_opNorm w
    have b' := b.trans (mul_le_mul_of_nonneg_right h.2.2.2.1 (norm_nonneg _))
    change ‖fderiv ℝ a.E (a.J (z,e)) (fderiv ℝ (a.j e) z v,0) - w‖ ≤ 1/2 * ‖w‖ at b'
    rw [ev] at b'
    change ‖w‖ ≤ _
    linarith [norm_sub_norm_le w v, norm_sub_rev v w]
lemma jet {z : P} {e : ℝ} (hz : ‖z‖ < a.r/2) (he : |e| < 1) (hne : z ≠ 0)
    (hjr : ‖a.j e z‖ < a.r/3) (v : P) :
    let w := a.j e z
    let u := fderiv ℝ (a.j e) z v
    (fderiv ℝ (a.q e) z).comp (fderiv ℝ (a.ej e) w) = fderiv ℝ (a.fj e) w ∧
    sndD (a.q e) z v = sndD (a.fj e) w u - fderiv ℝ (a.q e) z (sndD (a.ej e) w u) := by
  intro w u
  obtain ⟨sq, -, se, hd⟩ := a.deriv_info hz he hne
  have h1 : a.ej e w = z := (a.jinfo hz he).2.2.2
  have hf : a.q e ∘ a.ej e =ᶠ[𝓝 w] a.fj e := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hjr)] with y hy
    exact congrArg a.F (a.left (y,e) (le_of_lt hy) he.le)
  have hs : ContDiffAt ℝ 2 (a.q e) (a.ej e w) := by rw [h1]; exact sq.of_le (WithTop.coe_le_coe.mpr le_top)
  have hs' : ContDiffAt ℝ 2 (a.ej e) w := se.of_le (WithTop.coe_le_coe.mpr le_top)
  have hc := fderiv_comp w (hs.differentiableAt (by norm_num)) (hs'.differentiableAt (by norm_num))
  rw [hf.fderiv_eq,h1] at hc
  refine ⟨hc.symm,?_⟩
  have h := snd_comp hs hs' u
  have hd' : fderiv ℝ (a.ej e) w u = v := (hd v).2.2.1
  unfold sndD at h ⊢
  rw [hf.fderiv.fderiv_eq,hd',h1] at h
  rw [h,add_sub_cancel_left]
end Chart
end OMA.Example
end
noncomputable section
open OMA.S_mo_495278 Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace OMA.Example
open CB TwoScale
namespace Chart
variable (a : Chart)
lemma effective :
    ∃ C > (0:ℝ), ∃ s > (0:ℝ), s ≤ a.r/2 ∧ s ≤ 1 ∧ ∀ e : ℝ, |e| < 1 → ∀ z : P, ‖z‖ < s → z ≠ 0 →
      |a.q e z| ≤ C * ‖z‖^2 ∧ ‖fderiv ℝ (a.q e) z‖ ≤ C * ‖z‖ ∧
      ∀ v, sndD (a.q e) z v ≤ C * ‖v‖^2 := by
  obtain ⟨C,hC,δ,hδ,H⟩ := a.quad
  have hr := a.hr
  let s := min (min (a.r/6) (δ/2)) 1
  have hs : 0 < s := by unfold s; positivity
  have hs1 : s ≤ a.r/6 := (min_le_left ..).trans (min_le_left ..)
  have hs2 : s ≤ δ/2 := (min_le_left ..).trans (min_le_right ..)
  refine ⟨4*C, by positivity, s, hs, by linarith, min_le_right .., fun e he z hz hn => ?_⟩
  have hzr : ‖z‖ < a.r/2 := by linarith
  obtain ⟨h1,-,h2,-⟩ := a.jinfo hzr he
  have hn' := a.jnz hzr he hn
  obtain ⟨hb,hd,hH⟩ := H (a.j e z) e hn' (by linarith) he.le
  refine ⟨?_, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_, fun v => ?_⟩
  · rw [q, h2]
    exact hb.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) hC.le).trans_eq (by ring))
  · obtain ⟨-, -, -, hv, hv'⟩ := (a.deriv_info hzr he hn).2.2.2 v
    rw [Real.norm_eq_abs,hv,h2]
    refine (hd _).trans ?_
    exact (mul_le_mul (mul_le_mul_of_nonneg_left h1 hC.le) hv' (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · obtain ⟨hc,hd2⟩ := a.jet hzr he hn (by linarith) v
    rw [hd2]
    refine (hH _ hc _).trans ?_
    have hv := (a.deriv_info hzr he hn).2.2.2 v |>.2.2.2.2
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) hC.le).trans_eq (by ring)
lemma qone {e : ℝ} (he : |e| < 1) {z : P} (hz : ‖z‖ < a.r/2) : ContDiffAt ℝ 1 (a.q e) z := by
  by_cases hn : z = 0
  swap
  · exact (a.deriv_info hz he hn).1.of_le (WithTop.coe_le_coe.mpr le_top)
  subst z
  obtain ⟨C,hC,s,hs,hsr,-,h⟩ := a.effective
  have hd0 : HasFDerivAt (a.q e) (0 : P →L[ℝ] ℝ) 0 := by
    rw [hasFDerivAt_iff_isLittleO]
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun y : P => ‖y - 0‖^2) ?_
      (Asymptotics.isLittleO_pow_sub_sub _ (by norm_num))
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [ball_mem_nhds _ hs] with y hy
    simp only [a.q0 he, sub_zero, ContinuousLinearMap.zero_apply, Real.norm_eq_abs, abs_pow, abs_norm]
    by_cases h0 : y = 0
    · simp [h0, a.q0 he]
    exact (h e he y (mem_ball_zero_iff.1 hy) h0).1
  refine contDiffAt_one_iff.2 ⟨fderiv ℝ (a.q e), ball 0 s, ball_mem_nhds _ hs,
    fun y hy => ContinuousAt.continuousWithinAt ?_, fun y hy => ?_⟩
  · by_cases h0 : y = 0
    swap
    · exact (a.deriv_info ((mem_ball_zero_iff.1 hy).trans_le hsr) he h0).1.continuousAt_fderiv (by simp)
    subst y
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [ball_mem_nhds (0:P) (lt_min hs (div_pos hε hC))] with y hy
    obtain ⟨hys,hye⟩ := lt_min_iff.mp (mem_ball_zero_iff.1 hy)
    by_cases h0 : y = 0
    · simpa [h0]
    rw [hd0.fderiv, dist_zero_right]
    exact (h e he y hys h0).2.1.trans_lt ((mul_comm ..).trans_lt ((lt_div_iff₀ hC).1 hye))
  · by_cases h0 : y = 0
    · rw [h0,hd0.fderiv]; exact hd0
    exact ((a.deriv_info ((mem_ball_zero_iff.1 hy).trans_le hsr) he h0).1.differentiableAt (by simp)).hasFDerivAt
lemma qtest : ∃ C > (0:ℝ), ∃ s > (0:ℝ), ∀ e : ℝ, |e| < 1 → ∀ z : P, ‖z‖ < s → Test (a.q e) z C := by
  obtain ⟨C,hC,s,hs,hsr,hs1,h⟩ := a.effective
  let b : P → ℝ := fun y => C * (y.1^2 + y.2^2)
  have hb : ContDiff ℝ 2 b := contDiff_const.mul ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))
  let D := ‖fderiv ℝ b 0‖ + ‖fderiv ℝ (fderiv ℝ b) 0‖
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨C+D, by positivity, s, hs, fun e he z hz => ?_⟩
  by_cases hn : z = 0
  · subst z
    have t : Test b 0 D := Test.of_cd hb.contDiffAt (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (fderiv ℝ b) 0)))
      (le_add_of_nonneg_left (norm_nonneg (fderiv ℝ b 0)))
    obtain ⟨b',h1,h2,h3,h4,h5⟩ := t.mono (le_add_of_nonneg_left hC.le)
    refine ⟨b',h1,by simp [h2,b,a.q0 he],?_,h4,h5⟩
    filter_upwards [h3,ball_mem_nhds _ hs] with y hy hys
    refine le_trans ?_ hy
    by_cases h0 : y = 0
    · simp [h0,b,a.q0 he]
    refine (le_abs_self _).trans ((h e he y (mem_ball_zero_iff.1 hys) h0).1.trans
      (mul_le_mul_of_nonneg_left ?_ hC.le))
    rw [Prod.norm_def]
    rcases max_choice ‖y.1‖ ‖y.2‖ with h | h <;> rw [h, Real.norm_eq_abs, sq_abs] <;>
      nlinarith [sq_nonneg y.1, sq_nonneg y.2]
  · have h0 := (h e he z hz hn).2
    refine Test.mono (C := C) ⟨a.q e, (a.deriv_info (hz.trans_le hsr) he hn).1.of_le (WithTop.coe_le_coe.mpr le_top), rfl,
      Eventually.of_forall fun y => le_rfl, h0.1.trans ?_, h0.2⟩ (le_add_of_nonneg_right hd)
    exact mul_le_of_le_one_right hC.le (hz.le.trans hs1)
end Chart
end OMA.Example
end
noncomputable section
open OMA.S_mo_495278 Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace OMA.Example
open CB TwoScale
lemma xyc : Continuous xy := (coord 0).continuous.prodMk (coord 1).continuous
lemma xyz {x : Space} (h : xy x = 0) (h2 : x 2 = 0) : x = 0 := by
  ext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h
  · exact h2
lemma unit_unique {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s • x = t • y) : x = y := by
  have h1 := congrArg (‖·‖) h
  rw [norm_smul, norm_smul, hx, hy, mul_one, mul_one, Real.norm_of_nonneg hs.le, Real.norm_of_nonneg ht.le] at h1
  rw [h1] at h
  exact smul_right_injective Space ht.ne' h
lemma req_unit {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (he : R x = R y) : x = y := by
  obtain ⟨s,hs,hs'⟩ := Rray (x := x) (by intro h; simp [h] at hx)
  obtain ⟨t,ht,ht'⟩ := Rray (x := y) (by intro h; simp [h] at hy)
  exact unit_unique hx hy hs ht (by rw [← hs', ← ht', he])
lemma unit_Z {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h1 : x 2 < 0) (h2 : y 2 < 0)
    (he : Z x = Z y) : x = y := by
  apply unit_unique hx hy (inv_pos.2 (show 0 < -2 * x 2 by linarith))
    (inv_pos.2 (show 0 < -2 * y 2 by linarith))
  have h : ∀ z : Space, z 2 < 0 → (-2 * z 2)⁻¹ • z = down (Z z) := by
    intro z hz
    exact (congrArg (fun q : Space => (-2 * z 2)⁻¹ • q) (downZ hz).symm).trans
      (inv_smul_smul₀ (by linarith) _)
  rw [h _ h1, h _ h2, he]
namespace Chart
variable (a : Chart)
def core (x : Space) := x 2 < 0 ∧ ‖Z x‖ < 2 * a.r / 5
def wide (x : Space) := 3 * a.r / 8 * (-2 * x 2) < ‖xy x‖
lemma core_nhds {x : Space} (hc : a.core x) : ∀ᶠ y in 𝓝 x, a.core y :=
  ((coord 2).continuous.continuousAt.eventually (gt_mem_nhds hc.1)).and
    ((zs hc.1).continuousAt.norm.eventually (gt_mem_nhds hc.2))
lemma wide_nhds {x : Space} (hw : a.wide x) : ∀ᶠ y in 𝓝 x, a.wide y :=
  (isOpen_lt (continuous_const.mul (continuous_const.mul (coord 2).continuous)) xyc.norm).mem_nhds hw
lemma split {x : Space} (hx : x ≠ 0) : a.core x ∨ a.wide x := by
  refine or_iff_not_imp_right.2 fun hw => ?_
  have hr := a.hr
  have h : ‖xy x‖ ≤ 3*a.r/8 * (-2 * x 2) := le_of_not_gt hw
  have h2 : x 2 < 0 := by
    by_contra! h2
    have h3 := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 3*a.r/8) (show -2*x 2 ≤ 0 by linarith)
    have hz : xy x = 0 := norm_le_zero_iff.1 (h.trans h3)
    exact hx (xyz hz (by nlinarith [norm_nonneg (xy x)]))
  refine ⟨h2, ?_⟩
  have hp : 0 < -2 * x 2 := by linarith
  rw [Z,norm_smul,Real.norm_of_nonneg (inv_nonneg.2 hp.le), inv_mul_lt_iff₀ hp]
  nlinarith
lemma wideZ {x : Space} (h : x 2 < 0) (hw : a.wide x) : 3*a.r/8 < ‖Z x‖ := by
  have hp : 0 < -2 * x 2 := by linarith
  rw [Z,norm_smul,Real.norm_of_nonneg (inv_nonneg.2 hp.le),lt_inv_mul_iff₀ hp, mul_comm]
  exact hw
lemma core_sm {x : Space} (hc : a.core x) : ‖Z x‖ < a.r/2 := by linarith [hc.2,a.hr]
lemma coreScale {t : ℝ} (ht : 0 < t) (x : Space) : a.core (t • x) ↔ a.core x := by
  have h : t * x 2 < 0 ↔ x 2 < 0 := by constructor <;> intro hv <;> by_contra! hh <;> nlinarith
  simp only [core, Zsmul ht, PiLp.smul_apply, smul_eq_mul, h]
lemma Rcoord {x : Space} (hx : x ≠ 0) {w : P} (hw : U w < 1/4) (h : R x = gr w) :
    x 2 < 0 ∧ Z x = B w := by
  obtain ⟨s, hs, h1⟩ := Rray hx
  rw [h, ← downB hw] at h1
  have ht : 0 < 1 - 2 * U w := by linarith
  have hv := congrArg (fun z : Space => z 2) h1
  change (1 - 2 * U w) * (-1 / 2) = s * x 2 at hv
  refine ⟨(by by_contra! h; nlinarith), ?_⟩
  rw [← Zsmul hs, ← h1, Zsmul ht, zd]
lemma wide_ne {x : Space} (hw : a.wide x) : x ≠ 0 := by
  intro h; simp [wide, h, xy] at hw
lemma wide_R {x : Space} (hw : a.wide x) : R x ≠ 0 := by
  intro h
  obtain ⟨h1,h2⟩ := Rcoord (a.wide_ne hw) (w := 0) (by norm_num [uz]) (h.trans grz.symm)
  have := a.wideZ h1 hw
  rw [h2,Bz,norm_zero] at this
  linarith [a.hr]
open Classical in
def Y (e : ℝ) (x : Space) := if a.core x then gr (a.j e (Z x)) else R x
open Classical in
def f (e : ℝ) (x : Space) := if a.core x then a.q e (Z x) else 0
lemma inner_eq (e : ℝ) {x : Space} (hc : a.core x) :
    a.Y e x = gr (a.j e (Z x)) ∧ a.f e x = a.q e (Z x) := by simp [Y,f,hc]
lemma outer_eq {e : ℝ} (he : |e| < 1) {x : Space} (hw : a.wide x) :
    a.Y e x = R x ∧ a.f e x = 0 := by
  by_cases hc : a.core x
  swap
  · simp [Y,f,hc]
  rw [(a.inner_eq e hc).1,(a.inner_eq e hc).2]
  let w := a.j e (Z x)
  obtain ⟨-,hwr,hj,hz⟩ := a.jinfo (a.core_sm hc) he
  have hwr' : ‖w‖ ≤ a.r := hwr.le
  have hw1 : a.r/4 ≤ ‖w‖ := by
    have h := a.el hwr' he
    rw [show a.ej e w = Z x from hz] at h
    linarith [a.wideZ hc.1 hw]
  obtain ⟨h1,h2⟩ := a.far (w,e) hw1
  have hB : Z x = B w := hz.symm.trans h1
  obtain ⟨hg,hu,-⟩ := a.graph w hwr'
  refine ⟨(Req (a.wide_ne hw) hg (div_pos (show 0 < 1 - 2*U w by linarith)
    (show 0 < -2 * x 2 by linarith [hc.1])) ?_).symm, by rw [q,hj]; exact h2⟩
  rw [← downB hu, ← hB]
  have h3 := congrArg (fun y : Space => ((1 - 2 * U w) / (-2 * x 2)) • y) (downZ hc.1)
  dsimp only at h3
  rwa [smul_smul, div_mul_cancel₀ _ (by linarith [hc.1])] at h3
lemma Ymem {e : ℝ} (he : |e| < 1) {x : Space} (hx : x ≠ 0) : a.Y e x ∈ frontier K' := by
  rcases a.split hx with hc|hw
  · rw [(a.inner_eq e hc).1]
    exact (a.graph _ (a.jinfo (a.core_sm hc) he).2.1.le).1
  · rw [(a.outer_eq he hw).1]; exact Rmem hx
lemma fsmall {e : ℝ} (he : |e| < 1) (x : Space) : |a.f e x| < 1/8 := by
  by_cases hc : a.core x
  swap
  · norm_num [f,hc]
  rw [(a.inner_eq e hc).2,q]
  obtain ⟨-,h1,h2,-⟩ := a.jinfo (a.core_sm hc) he
  exact (a.tiny _ h1.le (by rw [h2]; exact he.le)).trans_lt (by linarith [a.hr1])
lemma Yscale {t : ℝ} (ht : 0 < t) (e : ℝ) {x : Space} (hx : x ≠ 0) : a.Y e (t • x) = a.Y e x := by
  by_cases h : a.core x
  · simp [Y,h,(a.coreScale ht x).mpr h,Zsmul ht]
  · simp [Y,h,mt (a.coreScale ht x).mp h,Rsmul hx ht]
lemma fscale {t : ℝ} (ht : 0 < t) (e : ℝ) (x : Space) : a.f e (t • x) = a.f e x := by
  by_cases h : a.core x
  · simp [f,h,(a.coreScale ht x).mpr h,Zsmul ht]
  · simp [f,h,mt (a.coreScale ht x).mp h]
end Chart
end OMA.Example
end
noncomputable section
open OMA.S_mo_495278 Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace OMA.Example
open CB TwoScale
namespace Chart
variable (a : Chart)
lemma juniq {e : ℝ} (he : |e| < 1) {w z : P} (hw : ‖w‖ ≤ a.r) (hz : ‖z‖ < a.r/2)
    (h : a.ej e w = z) : a.j e z = w := by
  obtain ⟨-,hr,-,h1⟩ := a.jinfo hz he
  have h2 := (a.linear e he.le (a.j e z) (mem_closedBall_zero_iff.2 hr.le) w (mem_closedBall_zero_iff.2 hw)).1
  change 1/2 * ‖a.j e z - w‖ ≤ ‖a.ej e (a.j e z) - a.ej e w‖ at h2
  rw [h1,h,sub_self,norm_zero] at h2
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
lemma radial_core {x : Space} (hc : a.core x) :
    ∃ w : P, ‖w‖ ≤ a.r ∧ B w = Z x ∧ R x = gr w := by
  let z := Z x
  have hz : ‖z‖ < a.r/2 := a.core_sm hc
  let g : ℝ → ℝ := fun t => t + 2 * U (t • z)
  have hg : Continuous g := continuous_id.add (continuous_const.mul (uc.comp (continuous_id.smul continuous_const)))
  have hg0 : g 0 ≤ 1 := by simp [g, uz]
  have hg1 : 1 ≤ g 1 := by
    simp only [g, one_smul]
    linarith [show 0 ≤ U z from u_nonneg _ _]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hg.continuousOn (show (1:ℝ) ∈ Icc (g 0) (g 1) from ⟨hg0,hg1⟩)
  let w := t • z
  have hw : ‖w‖ ≤ a.r := by
    rw [show w = t • z from rfl, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (by linarith [a.hr])
  obtain ⟨hm, hu, -⟩ := a.graph w hw
  have he' : t + 2 * U w = 1 := he
  have ht' : 0 < t := by linarith
  have hb : B w = z := by
    rw [B, βeq hu, show 1 - 2 * U w = t by linarith]
    exact inv_smul_smul₀ ht'.ne' _
  refine ⟨w,hw,hb, Req (by intro h; have := hc.1; simp [h] at this) hm
    (div_pos (show 0 < 1 - 2*U w by linarith) (show 0 < -2 * x 2 by linarith [hc.1])) ?_⟩
  rw [← downB hu,hb]
  have h3 := congrArg (fun y : Space => ((1 - 2 * U w) / (-2 * x 2)) • y) (downZ hc.1)
  dsimp only at h3
  rwa [smul_smul, div_mul_cancel₀ _ (by linarith [hc.1])] at h3
def patch (y : Space) := ∃ w : P, ‖w‖ < a.r/4 ∧ y = gr w
lemma Ypatch {e : ℝ} (he : |e| < 1) {x : Space} (hx : x ≠ 0) {w : P}
    (hw : ‖w‖ < a.r/4) (h : a.Y e x = gr w) : a.core x ∧ Z x = a.ej e w := by
  rcases a.split hx with hc|hh
  · have h1 := grinj ((a.inner_eq e hc).1.symm.trans h)
    rw [← h1]
    exact ⟨hc,(a.jinfo (a.core_sm hc) he).2.2.2.symm⟩
  obtain ⟨-,hu,hb⟩ := a.graph w (by linarith [a.hr])
  obtain ⟨h2,h3⟩ := Rcoord hx hu ((a.outer_eq he hh).1.symm.trans h)
  have := a.wideZ h2 hh
  rw [h3] at this
  exfalso
  linarith
lemma Youtside {e : ℝ} (he : |e| < 1) {x : Space} (hx : x ≠ 0)
    (h : ¬ a.patch (a.Y e x)) : a.Y e x = R x := by
  rcases a.split hx with hc|hh
  swap
  · exact (a.outer_eq he hh).1
  obtain ⟨w,hw,hb,hr⟩ := a.radial_core hc
  let v := a.j e (Z x)
  have hv : a.r/4 ≤ ‖v‖ := le_of_not_gt fun hl => h ⟨v,hl,(a.inner_eq e hc).1⟩
  obtain ⟨-,hv',-,hj⟩ := a.jinfo (a.core_sm hc) he
  have hu := (a.graph v hv'.le).2.1
  have hB : B v = Z x := (a.far (v,e) hv).1.symm.trans hj
  have h1 := Req (down_ne (Z x)) (a.graph v hv'.le).1 (show 0 < 1 - 2*U v by linarith)
    (by rw [← downB hu,hB])
  have hu' := (a.graph w hw).2.1
  have h2 := Req (down_ne (Z x)) (a.graph w hw).1 (show 0 < 1 - 2*U w by linarith)
    (by rw [← downB hu',hb])
  exact (a.inner_eq e hc).1.trans (h1.symm.trans (h2.trans hr.symm))
lemma Yinj {e : ℝ} (he : |e| < 1) {x y : Space} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (h : a.Y e x = a.Y e y) : x = y := by
  have hx0 : x ≠ 0 := by intro hz; simp [hz] at hx
  have hy0 : y ≠ 0 := by intro hz; simp [hz] at hy
  by_cases hp : a.patch (a.Y e x)
  · obtain ⟨w,hw,hg⟩ := hp
    obtain ⟨h1,h2⟩ := a.Ypatch he hx0 hw hg
    obtain ⟨h3,h4⟩ := a.Ypatch he hy0 hw (h.symm.trans hg)
    exact unit_Z hx hy h1.1 h3.1 (h2.trans h4.symm)
  · exact req_unit hx hy ((a.Youtside he hx0 hp).symm.trans (h.trans (a.Youtside he hy0 (h ▸ hp))))
lemma Yonto {e : ℝ} (he : |e| < 1) {y : Space} (hy : y ∈ frontier K') :
    ∃ x : Space, x ≠ 0 ∧ a.Y e x = y := by
  have hr := a.hr
  by_cases hp : a.patch y
  · obtain ⟨w,hw,rfl⟩ := hp
    refine ⟨down (a.ej e w),down_ne _,?_⟩
    have h1 := a.el (p := w) (by linarith) he
    have hc : a.core (down (a.ej e w)) := ⟨down_lt _, by rw [zd]; linarith⟩
    rw [(a.inner_eq e hc).1,zd,a.juniq he (by linarith) (by linarith) rfl]
  let x := y - interiorPt
  have hx : x ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h,frontier_K'_eq] at hy
    exact o_neg.ne hy
  have h : R x = y := Req hx hy one_pos (one_smul ℝ x).symm
  refine ⟨x,hx,?_⟩
  rcases a.split hx with hc | hh
  swap
  · exact (a.outer_eq he hh).1.trans h
  obtain ⟨w,hw,hb,hg⟩ := a.radial_core hc
  have hw' : a.r/4 ≤ ‖w‖ := le_of_not_gt fun hl => hp ⟨w,hl,h.symm.trans hg⟩
  have hj := a.juniq he hw (a.core_sm hc) ((a.far (w,e) hw').1.trans hb)
  rw [(a.inner_eq e hc).1,hj,← hg,h]
lemma Yzero {e : ℝ} (he : |e| < 1) {x : Space} (hx : x ≠ 0) :
    a.Y e x = 0 ↔ a.core x ∧ Z x = 0 := by
  constructor
  · intro h
    have ht := a.Ypatch he hx (w := 0) (by simp; linarith [a.hr]) (h.trans grz.symm)
    exact ⟨ht.1,ht.2.trans (a.e0 e)⟩
  · rintro ⟨hc,hz⟩
    rw [(a.inner_eq e hc).1,hz,j,a.j0 he]
    exact grz
end Chart
end OMA.Example
end
noncomputable section
open OMA.S_mo_495278 Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace OMA.Example
open CB TwoScale
abbrev Par := ℝ × Space
def ok (p : Par) := |p.1| < 1 ∧ p.2 ≠ 0
lemma ok_open : IsOpen {p : Par | ok p} :=
  (isOpen_lt continuous_fst.abs continuous_const).inter (isOpen_ne.preimage continuous_snd)
lemma pslice {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → Space → V}
    {p : Par} (hs : ContDiffAt ℝ ∞ (fun p : Par => f p.1 p.2) p) :
    ContDiffAt ℝ ∞ (f p.1) p.2 :=
  hs.comp p.2 (f := fun x => (p.1,x)) (contDiffAt_const.prodMk contDiffAt_id)
lemma pderiv {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → Space → V}
    {p : Par} (hs : ContDiffAt ℝ ∞ (fun p : Par => f p.1 p.2) p) :
    ContDiffAt ℝ ∞ (fun p : Par => fderiv ℝ (f p.1) p.2) p :=
  ContDiffAt.fderiv (f := fun q : Par => f q.1)
    (hs.comp (p,p.2) (f := fun q : Par × Space => (q.1.1,q.2)) (contDiffAt_fst.fst.prodMk contDiffAt_snd))
    contDiffAt_snd (by simp)
lemma Test.add {f g : Space → ℝ} {x : Space} {C D : ℝ} (hf : Test f x C) (hg : Test g x D) :
    Test (fun y => f y + g y) x (C+D) := by
  obtain ⟨b,hb,e1,h1,d1,u1⟩ := hf
  obtain ⟨c,hc,e2,h2,d2,u2⟩ := hg
  refine ⟨fun y => b y + c y,hb.add hc,congrArg₂ (· + ·) e1 e2,
    (h1.and h2).mono fun _ h => add_le_add h.1 h.2,?_,fun v => ?_⟩
  · rw [fderiv_fun_add (hb.differentiableAt (by norm_num)) (hc.differentiableAt (by norm_num))]
    exact (norm_add_le ..).trans (add_le_add d1 d2)
  have he : fderiv ℝ (fun y => b y + c y) =ᶠ[𝓝 x] fun y => fderiv ℝ b y + fderiv ℝ c y := by
    filter_upwards [hb.eventually (by norm_num), hc.eventually (by norm_num)] with y hy hz using
      fderiv_fun_add (hy.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num))
  rw [sndD,he.fderiv_eq, fderiv_fun_add
    ((hb.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((hc.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero),add_mul]
  exact add_le_add (u1 v) (u2 v)
lemma familyTest {f : ℝ → Space → ℝ} {p : Par} (hs : ContDiffAt ℝ ∞ (fun p : Par => f p.1 p.2) p) :
    ∃ C > (0:ℝ), ∀ᶠ q : Par in 𝓝 p, Test (f q.1) q.2 C := by
  have h1 := pderiv (f := f) hs
  have h2 := pderiv (f := fun e => fderiv ℝ (f e)) h1
  let C := ‖fderiv ℝ (f p.1) p.2‖ + ‖fderiv ℝ (fderiv ℝ (f p.1)) p.2‖ + 1
  have hc1 : ‖fderiv ℝ (f p.1) p.2‖ < C := by unfold C; linarith [norm_nonneg (fderiv ℝ (fderiv ℝ (f p.1)) p.2)]
  have hc2 : ‖fderiv ℝ (fderiv ℝ (f p.1)) p.2‖ < C := by unfold C; linarith [norm_nonneg (fderiv ℝ (f p.1) p.2)]
  have ht : ContDiffAt ℝ 2 (fun p : Par => f p.1 p.2) p := hs.of_le (WithTop.coe_le_coe.mpr le_top)
  refine ⟨C, (norm_nonneg _).trans_lt hc1, ?_⟩
  filter_upwards [ht.eventually (by norm_num),h1.continuousAt.norm.eventually (gt_mem_nhds hc1),
    h2.continuousAt.norm.eventually (gt_mem_nhds hc2)] with q hq hq1 hq2
  exact Test.of_cd (hq.comp q.2 (f := fun x => (q.1,x)) (contDiffAt_const.prodMk contDiffAt_id))
    (le_of_lt hq1) (le_of_lt hq2)
namespace Chart
variable (a : Chart)
lemma reg {p : Par} (ho : ok p) (hy : a.Y p.1 p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : Par => a.Y q.1 q.2) p ∧ ContDiffAt ℝ ∞ (fun q : Par => a.f q.1 q.2) p := by
  rcases a.split ho.2 with hc|hw
  · have hn : Z p.2 ≠ 0 := fun h => hy ((a.Yzero ho.1 ho.2).2 ⟨hc,h⟩)
    have hj := (a.invdata (z := (Z p.2,p.1)) ⟨a.core_sm hc,ho.1⟩ hn).1
    have hJ : ContDiffAt ℝ ∞ (fun q : Par => a.J (Z q.2,q.1)) p :=
      hj.comp p (f := fun q : Par => (Z q.2,q.1)) (((zs hc.1).comp _ contDiffAt_snd).prodMk contDiffAt_fst)
    have hn' := a.jnz (a.core_sm hc) ho.1 hn
    have h1 := a.jinfo (a.core_sm hc) ho.1
    have hf := (a.smooth _ hn' h1.2.1.le (by rw [h1.2.2.1]; exact ho.1.le)).2.1
    have hq : ∀ᶠ q : Par in 𝓝 p, a.core q.2 := continuous_snd.continuousAt.eventually (a.core_nhds hc)
    refine ⟨((grs hn').comp p hJ.fst).congr_of_eventuallyEq ?_,
      (hf.comp p hJ).congr_of_eventuallyEq ?_⟩
    · exact hq.mono fun q h => (a.inner_eq q.1 h).1
    · exact hq.mono fun q h => (a.inner_eq q.1 h).2
  · have hq : ∀ᶠ q : Par in 𝓝 p, |q.1| < 1 ∧ a.wide q.2 :=
      (continuous_fst.abs.continuousAt.eventually (gt_mem_nhds ho.1)).and
        (continuous_snd.continuousAt.eventually (a.wide_nhds hw))
    refine ⟨((Rs ho.2 (a.wide_R hw)).comp p contDiffAt_snd).congr_of_eventuallyEq ?_,
      (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_⟩
    · exact hq.mono fun q h => (a.outer_eq h.1 h.2).1
    · exact hq.mono fun q h => (a.outer_eq h.1 h.2).2
lemma Ycont {e : ℝ} (he : |e| < 1) {x : Space} (hx : x ≠ 0) : ContinuousAt (a.Y e) x := by
  rcases a.split hx with hc|hw
  · have hj : ContinuousAt (fun y => a.J (Z y,e)) x :=
      (a.jc (Z x,e) (a.core_sm hc) he).comp (f := fun y => (Z y,e)) ((zs hc.1).continuousAt.prodMk_nhds continuousAt_const)
    refine (grc.continuousAt.comp hj.fst).congr ?_
    exact (a.core_nhds hc).mono fun y hy => (a.inner_eq e hy).1.symm
  · exact (Rs hx (a.wide_R hw)).continuousAt.congr ((a.wide_nhds hw).mono fun _ h => (a.outer_eq he h).1.symm)
lemma fone {e : ℝ} (he : |e| < 1) {x : Space} (hx : x ≠ 0) : ContDiffAt ℝ 1 (a.f e) x := by
  rcases a.split hx with hc|hw
  · exact ((a.qone he (a.core_sm hc)).comp x ((zs hc.1).of_le (WithTop.coe_le_coe.mpr le_top))).congr_of_eventuallyEq
      ((a.core_nhds hc).mono fun y hy => (a.inner_eq e hy).2)
  · exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      ((a.wide_nhds hw).mono fun _ h => (a.outer_eq he h).2)
lemma local_test {p : Par} (ho : ok p) :
    ∃ C > (0:ℝ), ∀ᶠ q : Par in 𝓝 p, Test (a.f q.1) q.2 C := by
  by_cases hy : a.Y p.1 p.2 ≠ 0
  · exact familyTest (f := a.f) (a.reg ho hy).2
  obtain ⟨hc,hz⟩ := (a.Yzero ho.1 ho.2).1 (not_ne_iff.1 hy)
  obtain ⟨C,hC,s,hs,hT⟩ := a.qtest
  obtain ⟨D,hD,hb⟩ := cd_bounds (x := p.2) (f := Z) ((zs hc.1).of_le (WithTop.coe_le_coe.mpr le_top))
  have hS : ∀ᶠ y in 𝓝 p.2, ‖Z y‖ < s := (zs hc.1).continuousAt.norm.eventually (gt_mem_nhds (by simpa [hz] using hs))
  refine ⟨C*D+C*D^2,by positivity,?_⟩
  filter_upwards [(continuous_snd.continuousAt (x := p)).eventually ((a.core_nhds hc).and (hb.and hS)), ok_open.mem_nhds ho] with q hq hq'
  obtain ⟨hq1,⟨hq2,hq3,hq4⟩,hq5⟩ := hq
  exact ((hT q.1 hq'.1 _ hq5).comp hq2 hq3 hq4).congr
    ((a.core_nhds hq1).mono fun y hy => (a.inner_eq q.1 hy).2.symm)
end Chart
end OMA.Example
end
noncomputable section
open OMA.S_mo_495278 Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace OMA.Example
open CB TwoScale
lemma scale_nz {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : Space → X} {g : X → Space}
    {h : Space → ℝ} {x v : Space}
    (h1 : DifferentiableAt ℝ f x) (h2 : DifferentiableAt ℝ g (f x)) (h3 : DifferentiableAt ℝ h x)
    (h4 : h x ≠ 0) (he : ∀ᶠ y in 𝓝 x, g (f y) = h y • y)
    (hv : ∀ t : ℝ, v ≠ t • x) : fderiv ℝ f x v ≠ 0 := by
  intro h0
  have h5 := h2.hasFDerivAt.comp x h1.hasFDerivAt
  have h6 := (h3.hasFDerivAt.smul (hasFDerivAt_id x)).congr_of_eventuallyEq (f₁ := g ∘ f) he
  have h7 := congrArg (fun l : Space →L[ℝ] Space => l v) (h5.unique h6)
  simp only [ContinuousLinearMap.comp_apply,h0,map_zero,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,id_eq] at h7
  apply hv ((h x)⁻¹ * (- fderiv ℝ h x v))
  rw [mul_smul,neg_smul,← eq_neg_of_add_eq_zero_left h7.symm,inv_smul_smul₀ h4]
lemma Znz {x v : Space} (hx : x 2 < 0) (hv : ∀ t : ℝ, v ≠ t • x) : fderiv ℝ Z x v ≠ 0 := by
  have dd : ContDiff ℝ ∞ down := by
    refine (contDiff_piLp 2).2 fun i => ?_
    fin_cases i
    · exact contDiff_fst
    · exact contDiff_snd
    · exact contDiff_const
  have hn : -2 * x 2 ≠ 0 := by linarith
  refine scale_nz (h := fun y => (-2 * y 2)⁻¹) ((zs hx).differentiableAt (by simp))
    (dd.differentiable (by simp) _) (((coord 2).differentiable (by simp) x).const_mul (-2) |>.inv hn)
    (inv_ne_zero hn) ?_ hv
  filter_upwards [(coord 2).continuous.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  exact (congrArg (fun z : Space => (-2 * y 2)⁻¹ • z) (downZ hy).symm).trans
    (inv_smul_smul₀ (show -2 * y 2 ≠ 0 by change y 2 < 0 at hy; linarith) _ ) |>.symm
lemma Rnz {x v : Space} (hx : x ≠ 0) (hr : R x ≠ 0) (hv : ∀ t : ℝ, v ≠ t • x) :
    fderiv ℝ R x v ≠ 0 := by
  have hd : ContDiffAt ℝ ∞ rad x := RadialConvex.contDiffAt_radialDist F_body_convexOn F_body_continuous
    o_neg (by positivity) far hx (F_body_contDiffAt_frontier (Rmem hx) hr)
  have ht := hd.mul ((contDiffAt_id.norm ℝ hx).inv (norm_ne_zero_iff.2 hx))
  refine scale_nz (g := fun y => y - interiorPt) (h := fun y => rad y * ‖y‖⁻¹)
    ((Rs hx hr).differentiableAt (by simp)) (differentiableAt_id.sub_const _)
    (ht.differentiableAt (by simp)) (mul_ne_zero (radpos hx).ne' (inv_ne_zero (norm_ne_zero_iff.2 hx))) ?_ hv
  exact Eventually.of_forall fun y => by rw [R,add_sub_cancel_left,smul_smul]
lemma grD {w : P} (hw : w ≠ 0) (v : P) (e : ℝ) :
    ‖fderiv ℝ gr w v‖^2 = v.1^2 + v.2^2 + fderiv ℝ U3 (w,e) (v,0)^2 := by
  have hu3 : ContDiffAt ℝ ∞ U3 (w,e) := (us hw).comp (w,e) contDiffAt_fst
  have ha := ((grs hw).differentiableAt (by simp)).hasFDerivAt
  have h0 : (fderiv ℝ gr w v) 0 = v.1 :=
    congrArg (fun l : P →L[ℝ] ℝ => l v)
      (((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.comp w ha).unique hasFDerivAt_fst)
  have h1 : (fderiv ℝ gr w v) 1 = v.2 :=
    congrArg (fun l : P →L[ℝ] ℝ => l v)
      (((EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.comp w ha).unique hasFDerivAt_snd)
  have h2 : (fderiv ℝ gr w v) 2 = fderiv ℝ U3 (w,e) (v,0) :=
    congrArg (fun l : P →L[ℝ] ℝ => l v)
      (((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.comp w ha).unique
        ((hu3.differentiableAt (by simp)).hasFDerivAt.comp w (f := fun y => (y,e)) (hasFDerivAt_prodMk_left (𝕜 := ℝ) w e)))
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,h0,h1,h2]
  simp [Real.norm_eq_abs]
namespace Chart
variable (a : Chart)
lemma core_jet {x : Space} {e : ℝ} (he : |e| < 1) (hc : a.core x) (hn : Z x ≠ 0) (v : Space) :
    let z := Z x
    let w := a.j e z
    let b := fderiv ℝ Z x v
    let u := fderiv ℝ (a.j e) z b
    ‖fderiv ℝ (a.Y e) x v‖^2 = u.1^2 + u.2^2 + fderiv ℝ U3 (w,e) (u,0)^2 ∧
    fderiv ℝ (a.f e) x v = fderiv ℝ a.F (w,e) (u,0) ∧
    fderiv ℝ a.E (w,e) (u,0) = b := by
  intro z w b u
  have hz := a.core_sm hc
  obtain ⟨hf,hj,-,hd⟩ := a.deriv_info hz he hn
  have ht := (a.jinfo hz he).2.2.1
  have hn' := a.jnz hz he hn
  have h1 : a.Y e =ᶠ[𝓝 x] gr ∘ a.j e ∘ Z := (a.core_nhds hc).mono fun y h => (a.inner_eq e h).1
  have h2 : a.f e =ᶠ[𝓝 x] a.q e ∘ Z := (a.core_nhds hc).mono fun y h => (a.inner_eq e h).2
  have dz := (zs hc.1).differentiableAt (by simp)
  have dj := (hj.differentiableAt (by simp)).comp x dz
  have dg : DifferentiableAt ℝ gr ((a.j e ∘ Z) x) := (grs hn').differentiableAt (by simp)
  obtain ⟨-,hb,-,hu,-⟩ := hd b
  rw [ht] at hb hu
  refine ⟨?_,?_,hb⟩
  · rw [h1.fderiv_eq, fderiv_comp x dg dj, fderiv_comp x (hj.differentiableAt (by simp)) dz]
    exact grD hn' u e
  · rw [h2.fderiv_eq, fderiv_comp x (hf.differentiableAt (by simp)) dz]
    exact hu
lemma strict {x : Space} {e : ℝ} (he : |e| < 1) (hx : x ≠ 0) (hn : a.Y e x ≠ 0) {v : Space}
    (hv : ∀ t : ℝ, v ≠ t • x) : e * fderiv ℝ (a.f e) x v ^ 2 < ‖fderiv ℝ (a.Y e) x v‖^2 := by
  rcases a.split hx with hc|hw
  · have hz := a.core_sm hc
    have hnz : Z x ≠ 0 := fun h => hn ((a.Yzero he hx).2 ⟨hc,h⟩)
    obtain ⟨h1,h2,h3⟩ := a.core_jet he hc hnz v
    let u := fderiv ℝ (a.j e) (Z x) (fderiv ℝ Z x v)
    have hu : u ≠ 0 := by
      intro h
      change fderiv ℝ a.E _ (u,0) = _ at h3
      rw [h, show ((0,0) : E3) = 0 by rfl,map_zero] at h3
      exact Znz hc.1 hv h3.symm
    have h := a.smooth (a.j e (Z x),e) (a.jnz hz he hnz) (a.jinfo hz he).2.1.le he.le
    rw [h1,h2]
    exact (h.2.2.2.2 u hu).trans_le (le_add_of_nonneg_right (sq_nonneg _))
  · have h1 : a.Y e =ᶠ[𝓝 x] R := (a.wide_nhds hw).mono fun _ h => (a.outer_eq he h).1
    have h2 : a.f e =ᶠ[𝓝 x] fun _ => 0 := (a.wide_nhds hw).mono fun _ h => (a.outer_eq he h).2
    rw [h1.fderiv_eq,h2.fderiv_eq,fderiv_const_apply,zero_apply,zero_pow (by norm_num : 2 ≠ 0),mul_zero]
    exact pow_pos (norm_pos_iff.2 (Rnz hx (a.wide_R hw) hv)) _
end Chart
end OMA.Example
end
noncomputable section
open OMA.S_mo_495278 Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace OMA.Example
open CB TwoScale
section Hom
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma hom_self {f : Space → V} {x : Space} (hd : DifferentiableAt ℝ f x)
    (h : ∀ t : ℝ, 0 < t → f (t • x) = f x) : fderiv ℝ f x x = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => t • x) x 1 := by simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h2 : HasFDerivAt f (fderiv ℝ f x) ((1:ℝ) • x) := by simpa using hd.hasFDerivAt
  have h3 : HasDerivAt (fun t : ℝ => f (t • x)) 0 1 :=
    (hasDerivAt_const (1:ℝ) (f x)).congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds zero_lt_one) h)
  exact (h2.comp_hasDerivAt 1 h1).unique h3
lemma hom_diff {f : Space → V} {x : Space} {t : ℝ} (ht : 0 < t)
    (hd : DifferentiableAt ℝ f (t • x)) (he : ∀ᶠ y in 𝓝 x, f (t • y) = f y) (v : Space) :
    t • fderiv ℝ f (t • x) v = fderiv ℝ f x v := by
  have h1 : HasFDerivAt f _ x :=
    (hd.hasFDerivAt.comp x (f := fun y => t • y) ((hasFDerivAt_id x).const_smul t)).congr_of_eventuallyEq
      (he.mono fun y h => h.symm)
  rw [h1.fderiv,ContinuousLinearMap.comp_apply,smul_apply,ContinuousLinearMap.id_apply,map_smul]
end Hom
namespace Chart
variable (a : Chart)
def D1 (x : Space) : Space →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ Z x)
def D2 (x : Space) : Space →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ Z x)
def tip (e : ℝ) (x : Space) : Form :=
  ‖x‖^2 • (a.H (Z x,e) • (D1 x).smulRight (D1 x) +
    a.I (Z x,e) • ((D1 x).smulRight (D2 x) + (D2 x).smulRight (D1 x)) +
    a.L (Z x,e) • (D2 x).smulRight (D2 x))
def dot : Form := innerSL ℝ
lemma dot_apply (u v : Space) : dot u v = ⟪u,v⟫ := rfl
def raw (e : ℝ) (x : Space) : Form :=
  (‖x‖^2 * Real.exp (-(2 * a.f e x))) •
    (dot.bilinearComp (fderiv ℝ (a.Y e) x) (fderiv ℝ (a.Y e) x) -
      e • (fderiv ℝ (a.f e) x).smulRight (fderiv ℝ (a.f e) x))
open Classical in
def T (e : ℝ) (x : Space) : Form := if a.Y e x = 0 then a.tip e x else a.raw e x
lemma tip_eq (e : ℝ) (x v : Space) :
    a.tip e x v v = ‖x‖^2 * (a.H (Z x,e) * (fderiv ℝ Z x v).1^2 +
      2*a.I (Z x,e)*(fderiv ℝ Z x v).1*(fderiv ℝ Z x v).2 + a.L (Z x,e)*(fderiv ℝ Z x v).2^2) := by
  simp only [tip,smul_apply,add_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul,
    show D1 x v = (fderiv ℝ Z x v).1 from rfl, show D2 x v = (fderiv ℝ Z x v).2 from rfl]
  ring
lemma raw_eq (e : ℝ) (x v : Space) : a.raw e x v v = ‖x‖^2 * Real.exp (-(2 * a.f e x)) *
    (‖fderiv ℝ (a.Y e) x v‖^2 - e * fderiv ℝ (a.f e) x v ^ 2) := by
  simp only [raw,smul_apply,sub_apply,ContinuousLinearMap.bilinearComp_apply,ContinuousLinearMap.smulRight_apply,
    smul_eq_mul, dot_apply,real_inner_self_eq_norm_sq,pow_two]
lemma T_symm (e : ℝ) (x u v : Space) : a.T e x u v = a.T e x v u := by
  unfold T; split
  · simp only [tip,smul_apply,add_apply,ContinuousLinearMap.smulRight_apply,smul_eq_mul]; ring
  · simp only [raw,smul_apply,sub_apply,ContinuousLinearMap.bilinearComp_apply,ContinuousLinearMap.smulRight_apply,
      smul_eq_mul,dot_apply]
    rw [real_inner_comm]; ring
lemma T_diag {x : Space} {e : ℝ} (h : a.Y e x ≠ 0) (v : Space) :
    a.T e x v v = ‖x‖^2 * Real.exp (-(2 * a.f e x)) *
    (‖fderiv ℝ (a.Y e) x v‖^2 - e * fderiv ℝ (a.f e) x v ^ 2) := by rw [T,if_neg h,raw_eq]
lemma T_tip {x : Space} {e : ℝ} (he : |e| < 1) (hc : a.core x) (hz : ‖Z x‖ < a.r/6) (v : Space) :
    a.T e x v v = a.tip e x v v := by
  by_cases h : a.Y e x = 0
  · rw [T,if_pos h]
  have hx : x ≠ 0 := by intro hx; have := hc.1; simp [hx] at this
  have hn : Z x ≠ 0 := fun hh => h ((a.Yzero he hx).2 ⟨hc,hh⟩)
  let z := Z x
  let w := a.j e z
  let b := fderiv ℝ Z x v
  let u := fderiv ℝ (a.j e) z b
  have hzr := a.core_sm hc
  obtain ⟨h1,h2,h3⟩ := a.core_jet he hc hn v
  obtain ⟨hj,-,hj',hE⟩ := a.jinfo hzr he
  have hw : ‖w‖ < a.r/3 := hj.trans_lt (by linarith)
  have hi := a.hi (w,e) (a.jnz hzr he hn) hw he u b.1 b.2 h3.symm
  have hf : a.f e x = a.F (w,e) := by rw [(a.inner_eq e hc).2,q,hj']
  change a.E (w,e) = Z x at hE
  change Real.exp (2 * a.F (w,e)) * (a.H (a.E (w,e),e) * b.1^2 + 2*a.I (a.E (w,e),e)*b.1*b.2 +
    a.L (a.E (w,e),e)*b.2^2) + e * fderiv ℝ a.F (w,e) (u,0)^2 =
      u.1^2 + u.2^2 + fderiv ℝ U3 (w,e) (u,0)^2 at hi
  rw [hE] at hi
  rw [a.T_diag h,tip_eq,h1,h2,hf]
  change ‖x‖^2 * Real.exp (-(2 * a.F (w,e))) *
    (u.1^2 + u.2^2 + fderiv ℝ U3 (w,e) (u,0)^2 - e * fderiv ℝ a.F (w,e) (u,0)^2) = _
  rw [← hi, add_sub_cancel_right, mul_assoc, ← mul_assoc (Real.exp _), ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
lemma T_smooth : ContDiffOn ℝ ∞ (fun p : Par => a.T p.1 p.2) {p | ok p} := by
  have diag : ∀ v : Space, ContDiffOn ℝ ∞ (fun p : Par => a.T p.1 p.2 v v) {p | ok p} := by
    intro v p ho
    refine ContDiffAt.contDiffWithinAt ?_
    have hn : ContDiffAt ℝ ∞ (fun q : Par => ‖q.2‖^2) p := contDiffAt_snd.norm_sq ℝ
    by_cases hy : a.Y p.1 p.2 = 0
    · obtain ⟨hc,hz⟩ := (a.Yzero ho.1 ho.2).1 hy
      have hs : ContDiffAt ℝ ∞ (fun q : Par => (Z q.2, q.1)) p :=
        ((zs hc.1).comp p contDiffAt_snd).prodMk contDiffAt_fst
      have hd : ContDiffAt ℝ ∞ (fun q : Par => fderiv ℝ Z q.2 v) p :=
        (((zs hc.1).fderiv_right (m := ∞) le_rfl).comp p contDiffAt_snd).clm_apply contDiffAt_const
      have hk : ∀ f ∈ ({a.H,a.I,a.L} : Set (E3 → ℝ)), ContDiffAt ℝ ∞ (fun q : Par => f (Z q.2,q.1)) p :=
        fun f h => ((a.hs f h).contDiffAt (a.windowOpen.mem_nhds
          (show a.window (Z p.2,p.1) from ⟨a.core_sm hc,ho.1⟩))).comp p hs
      have ht := hn.mul ((((hk a.H (by simp)).mul (hd.fst.pow 2)).add
        (((contDiffAt_const (c := (2:ℝ))).mul (hk a.I (by simp))).mul hd.fst |>.mul hd.snd)).add
        ((hk a.L (by simp)).mul (hd.snd.pow 2)))
      refine ht.congr_of_eventuallyEq ?_
      have hv : ∀ᶠ y in 𝓝 p.2, ‖Z y‖ < a.r/6 :=
        (zs hc.1).continuousAt.norm.eventually (gt_mem_nhds (by simp [hz]; linarith [a.hr]))
      filter_upwards [ok_open.mem_nhds ho, (continuous_snd.continuousAt (x := p)).eventually ((a.core_nhds hc).and hv)]
        with q hq hq' using (a.T_tip hq.1 hq'.1 hq'.2 v).trans (a.tip_eq _ _ _)
    · obtain ⟨hY,hf⟩ := a.reg ho hy
      have hd := ((pderiv (f := a.Y) hY).clm_apply (contDiffAt_const (c := v))).norm_sq ℝ
      have h1 := (pderiv (f := a.f) hf).clm_apply (contDiffAt_const (c := v))
      have h2 := (hn.mul ((contDiffAt_const (c := (2:ℝ)) |>.mul hf).neg.exp)).mul
        (hd.sub (contDiffAt_fst.mul (h1.pow 2)))
      exact h2.congr_of_eventuallyEq ((hY.continuousAt.eventually (isOpen_ne.mem_nhds hy)).mono
        fun q h => a.T_diag h v)
  refine contDiffOn_clm_apply.2 fun u => contDiffOn_clm_apply.2 fun v => ?_
  refine ((((diag (u+v)).sub (diag u)).sub (diag v)).div_const 2).congr fun q _ => ?_
  simp only [map_add,add_apply,a.T_symm q.1 q.2 v u]; ring
end Chart
end OMA.Example
end
noncomputable section
open OMA.S_mo_495278 Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace OMA.Example
open CB TwoScale
namespace Chart
variable (a : Chart)
set_option synthInstance.maxHeartbeats 80000 in
lemma T_zero {x : Space} {e : ℝ} (he : |e| < 1) (hx : x ≠ 0) (v : Space) : a.T e x x v = 0 := by
  have ho : ok (e,x) := ⟨he,hx⟩
  by_cases hy : a.Y e x = 0
  · have h1 := ((a.Yzero he hx).1 hy).1.1
    have h2 := hom_self ((zs h1).differentiableAt (by simp)) (fun _ h => Zsmul h)
    rw [T,if_pos hy]
    simp only [tip,smul_apply,add_apply,ContinuousLinearMap.smulRight_apply,
      show D1 x x = 0 by simp [D1,h2], show D2 x x = 0 by simp [D2,h2], smul_eq_mul, zero_mul, mul_zero,add_zero]
  obtain ⟨hY,hf⟩ := a.reg ho hy
  have h1 := hom_self ((pslice (f := a.Y) hY).differentiableAt (by simp)) (fun t h => a.Yscale h e hx)
  have h2 := hom_self ((pslice (f := a.f) hf).differentiableAt (by simp)) (fun t h => a.fscale h e x)
  rw [T,if_neg hy]
  simp only [raw,smul_apply,sub_apply,ContinuousLinearMap.bilinearComp_apply,ContinuousLinearMap.smulRight_apply,
    h1,h2,dot_apply,inner_zero_left,smul_eq_mul,zero_mul,mul_zero,sub_zero]
lemma T_pos {x v : Space} {e : ℝ} (he : |e| < 1) (hx : x ≠ 0) (hv : ∀ t : ℝ, v ≠ t • x) :
    0 < a.T e x v v := by
  have hx1 := norm_pos_iff.2 hx
  by_cases hy : a.Y e x = 0
  · have hc := ((a.Yzero he hx).1 hy).1
    rw [T,if_pos hy,tip_eq]
    exact mul_pos (by positivity) (a.hp (Z x,e) (a.core_sm hc) he _ _ (Znz hc.1 hv))
  rw [a.T_diag hy]
  exact mul_pos (by positivity) (sub_pos.2 (a.strict he hx hy hv))
lemma T_scale_diag {x : Space} {e t : ℝ} (he : |e| < 1) (hx : x ≠ 0) (ht : 0 < t)
    (v : Space) : a.T e (t • x) v v = a.T e x v v := by
  have h1 := a.Yscale ht e hx
  have h2 := a.fscale ht e x
  by_cases hy : a.Y e x = 0
  · have hc := ((a.Yzero he hx).1 hy).1
    have hc' := (a.coreScale ht x).2 hc
    have h : t • fderiv ℝ Z (t • x) v = fderiv ℝ Z x v := hom_diff ht
      ((zs hc'.1).differentiableAt (by simp)) (Eventually.of_forall fun y => Zsmul ht) v
    rw [T,if_pos (h1.trans hy), T, if_pos hy,tip_eq,tip_eq,Zsmul ht,norm_smul,Real.norm_of_nonneg ht.le,← h]
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring
  have ho : ok (e,t • x) := ⟨he,smul_ne_zero ht.ne' hx⟩
  have hn : a.Y e (t • x) ≠ 0 := fun h => hy (h1.symm.trans h)
  obtain ⟨hY,hf⟩ := a.reg ho hn
  have hy1 := hom_diff (f := a.Y e) (x := x) ht ((pslice (f := a.Y) hY).differentiableAt (by simp))
    (Eventually.mono (isOpen_ne.mem_nhds hx) fun _ h => a.Yscale ht e h) v
  have hf1 := hom_diff (f := a.f e) (x := x) ht ((pslice (f := a.f) hf).differentiableAt (by simp))
    (Eventually.of_forall fun y => a.fscale ht e y) v
  rw [a.T_diag hn, a.T_diag hy,h2,← hy1,← hf1,norm_smul,norm_smul,Real.norm_of_nonneg ht.le,smul_eq_mul]
  ring
lemma T_scale {x : Space} {e t : ℝ} (he : |e| < 1) (hx : x ≠ 0) (ht : 0 < t) :
    a.T e (t • x) = a.T e x := by
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  have h := a.T_scale_diag he hx ht (u+v)
  simp only [map_add, add_apply,a.T_symm e _ v u,a.T_scale_diag he hx ht] at h
  linarith
lemma norm_identity {x : Space} {e : ℝ} (hx : x ≠ 0) (hy : a.Y e x ≠ 0) (v : Space) :
    ‖fderiv ℝ (a.Y e) x v‖^2 = Real.exp (2*a.f e x) / ‖x‖^2 * a.T e x v v +
      e * (fderiv ℝ (a.f e) x v)^2 := by
  have hn := norm_ne_zero_iff.2 hx
  rw [a.T_diag hy,Real.exp_neg]
  field_simp
  ring
end Chart
end OMA.Example
end
section

noncomputable section
open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace OMA.GeodConvex
open OMA.S_mo_495278
theorem nonpos_on_Icc_of_no_pos_local_max {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Icc 0 1)) (h0 : h 0 ≤ 0) (h1 : h 1 ≤ 0)
    (hdiff : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < h t → DifferentiableAt ℝ h t)
    (hmin : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < h t → HasDerivAt h 0 t →
      ∀ᶠ s in 𝓝[≠] t, h t < h s) :
    ∀ t ∈ Icc (0 : ℝ) 1, h t ≤ 0 := by
  obtain ⟨tmax, htmax_mem, htmax_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hcont
  intro t ht
  refine (htmax_max ht).trans ?_
  by_contra hpos
  have hgt : 0 < h tmax := not_le.1 hpos
  have hne0 : tmax ≠ 0 := fun h => by rw [h] at hgt; linarith
  have hne1 : tmax ≠ 1 := fun h => by rw [h] at hgt; linarith
  have htmax_Ioo : tmax ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne htmax_mem.1 hne0.symm, lt_of_le_of_ne htmax_mem.2 hne1⟩
  have hd : DifferentiableAt ℝ h tmax := hdiff tmax htmax_Ioo hgt
  have hlocmax : IsLocalMax h tmax :=
    htmax_max.isLocalMax (Icc_mem_nhds htmax_Ioo.1 htmax_Ioo.2)
  have hzero : HasDerivAt h 0 tmax := by
    have := hlocmax.deriv_eq_zero
    rw [← this]
    exact hd.hasDerivAt
  have hstrict := hmin tmax htmax_Ioo hgt hzero
  have hmemIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[≠] tmax :=
    nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds htmax_Ioo)
  have hnebot : (𝓝[≠] tmax).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by simp)
  obtain ⟨s, hs_gt, hs_Ioo⟩ := (hstrict.and hmemIoo).exists
  have hs_le : h s ≤ h tmax := htmax_max ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩
  linarith
theorem strict_local_min_of_second_deriv_pos' {h : ℝ → ℝ} {t d2 : ℝ}
    (hdiff_nhds : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ h s)
    (h1 : HasDerivAt h 0 t) (h2 : HasDerivAt (deriv h) d2 t) (hd2 : 0 < d2) :
    ∀ᶠ s in 𝓝[≠] t, h t < h s := by
  have hd0 : deriv h t = 0 := h1.deriv
  have hslope := (hasDerivAt_iff_tendsto_slope.1 h2).eventually (Ioi_mem_nhds hd2)
  rw [eventually_nhdsWithin_iff] at hslope
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.1 (hdiff_nhds.and hslope)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds t hδ_pos] with s hs hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · 
    have hcont : ContinuousOn h (Icc s t) := fun u hu => by
      have hu_ball : u ∈ Metric.ball t δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hs' : |s - t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hs
        rw [abs_lt] at hs'
        constructor <;> linarith [hu.1, hu.2]
      exact (hball hu_ball).1.continuousAt.continuousWithinAt
    have hdiffOn : DifferentiableOn ℝ h (Ioo s t) := fun u hu => by
      have hu_ball : u ∈ Metric.ball t δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hs' : |s - t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hs
        rw [abs_lt] at hs'
        constructor <;> linarith [hu.1, hu.2]
      exact (hball hu_ball).1.differentiableWithinAt
    obtain ⟨c, hc, hderiv_eq⟩ := exists_deriv_eq_slope h hlt hcont hdiffOn
    have hc_ball : c ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hs' : |s - t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hs
      rw [abs_lt] at hs'
      constructor <;> linarith [hc.1, hc.2]
    have hc_slope := (hball hc_ball).2 hc.2.ne
    simp only [slope_def_field, hd0, sub_zero] at hc_slope
    have hdc_neg : deriv h c < 0 := by
      have := mul_neg_of_pos_of_neg hc_slope (sub_neg.2 hc.2)
      rwa [div_mul_cancel₀ _ (sub_ne_zero.2 hc.2.ne)] at this
    have hfrac_neg : (h t - h s) / (t - s) < 0 := hderiv_eq ▸ hdc_neg
    have hnum_neg := mul_neg_of_neg_of_pos hfrac_neg (sub_pos.2 hlt)
    rw [div_mul_cancel₀ _ (sub_pos.2 hlt).ne'] at hnum_neg
    linarith
  · 
    have hcont : ContinuousOn h (Icc t s) := fun u hu => by
      have hu_ball : u ∈ Metric.ball t δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hs' : |s - t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hs
        rw [abs_lt] at hs'
        constructor <;> linarith [hu.1, hu.2]
      exact (hball hu_ball).1.continuousAt.continuousWithinAt
    have hdiffOn : DifferentiableOn ℝ h (Ioo t s) := fun u hu => by
      have hu_ball : u ∈ Metric.ball t δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hs' : |s - t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hs
        rw [abs_lt] at hs'
        constructor <;> linarith [hu.1, hu.2]
      exact (hball hu_ball).1.differentiableWithinAt
    obtain ⟨c, hc, hderiv_eq⟩ := exists_deriv_eq_slope h hgt hcont hdiffOn
    have hc_ball : c ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hs' : |s - t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hs
      rw [abs_lt] at hs'
      constructor <;> linarith [hc.1, hc.2]
    have hc_slope := (hball hc_ball).2 hc.1.ne'
    simp only [slope_def_field, hd0, sub_zero] at hc_slope
    have hdc_pos : 0 < deriv h c := by
      have := mul_pos hc_slope (sub_pos.2 hc.1)
      rwa [div_mul_cancel₀ _ (sub_ne_zero.2 hc.1.ne')] at this
    have hfrac_pos : 0 < (h s - h t) / (s - t) := hderiv_eq ▸ hdc_pos
    have hnum_pos := mul_pos hfrac_pos (sub_pos.2 hgt)
    rw [div_mul_cancel₀ _ (sub_pos.2 hgt).ne'] at hnum_pos
    linarith
theorem strict_local_min_of_sub_o_sq {ρ f : ℝ → ℝ} {t d2 : ℝ}
    (hρ_diff : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ ρ s)
    (hρ1 : HasDerivAt ρ 0 t) (hρ2 : HasDerivAt (deriv ρ) d2 t) (hd2 : 0 < d2)
    (hf_o : ∀ᶠ s in 𝓝 t, |f s - f t| ≤ (d2 / 4) * (s - t) ^ 2) :
    ∀ᶠ s in 𝓝[≠] t, ρ t - f t < ρ s - f s := by
  let q : ℝ → ℝ := fun s => ρ s - (d2 / 4) * (s - t) ^ 2
  have hq_diff : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ q s := by
    filter_upwards [hρ_diff] with s hs
    exact hs.sub (by fun_prop)
  have hsq_deriv : ∀ s : ℝ, HasDerivAt (fun x : ℝ => (d2 / 4) * (x - t) ^ 2) ((d2 / 2) * (s - t)) s := by
    intro s
    have h1 : HasDerivAt (fun x : ℝ => x - t) 1 s := (hasDerivAt_id s).sub_const t
    have h2 : HasDerivAt (fun x : ℝ => (x - t) * (x - t)) (1 * (s - t) + (s - t) * 1) s :=
      h1.mul h1
    have h3 : HasDerivAt (fun x : ℝ => (d2 / 4) * ((x - t) * (x - t)))
        ((d2 / 4) * (1 * (s - t) + (s - t) * 1)) s := h2.const_mul (d2 / 4)
    have hfn : (fun x : ℝ => (d2 / 4) * ((x - t) * (x - t))) = fun x : ℝ => (d2 / 4) * (x - t) ^ 2 := by
      ext x; ring
    have hv : (d2 / 4) * (1 * (s - t) + (s - t) * 1) = (d2 / 2) * (s - t) := by ring
    rw [hfn, hv] at h3
    exact h3
  have hq1 : HasDerivAt q 0 t := by
    have h := hρ1.fun_sub (hsq_deriv t)
    simpa [q] using h
  have hq_deriv_eq : deriv q =ᶠ[𝓝 t] fun s => deriv ρ s - (d2 / 2) * (s - t) := by
    filter_upwards [hρ_diff] with s hs
    exact (hs.hasDerivAt.fun_sub (hsq_deriv s)).deriv
  have hq2 : HasDerivAt (deriv q) (d2 / 2) t := by
    have hlin : HasDerivAt (fun s => (d2 / 2) * (s - t)) (d2 / 2) t := by
      have h := ((hasDerivAt_id t).sub_const t).const_mul (d2 / 2)
      simpa using h
    have hsub := hρ2.sub hlin
    have hval : d2 - d2 / 2 = d2 / 2 := by ring
    rw [hval] at hsub
    exact hsub.congr_of_eventuallyEq hq_deriv_eq
  have hqmin := strict_local_min_of_second_deriv_pos' hq_diff hq1 hq2 (half_pos hd2)
  filter_upwards [hqmin, nhdsWithin_le_nhds hf_o] with s hqs hfs
  have hqt : q t = ρ t := by simp [q]
  rw [hqt] at hqs
  have hfs_le : f s - f t ≤ (d2 / 4) * (s - t) ^ 2 := (abs_le.1 hfs).2
  dsimp only [q] at hqs
  linarith
theorem abs_sub_le_integral_of_deriv_le {φ v : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hφ : ∀ t ∈ Icc a b, HasDerivAt φ (v t) t)
    (hv_cont : ContinuousOn v (Icc a b))
    {s : ℝ → ℝ} (hs_cont : ContinuousOn s (Icc a b))
    (hle : ∀ t ∈ Icc a b, |v t| ≤ s t) :
    |φ b - φ a| ≤ ∫ t in a..b, s t := by
  have hftc : ∫ t in a..b, v t = φ b - φ a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => by
      rw [uIcc_of_le hab] at ht; exact hφ t ht)
      (hv_cont.intervalIntegrable_of_Icc hab)
  rw [← hftc]
  calc
    |∫ t in a..b, v t| ≤ ∫ t in a..b, |v t| :=
      intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ t in a..b, s t :=
      intervalIntegral.integral_mono_on hab
        (hv_cont.abs.intervalIntegrable_of_Icc hab)
        (hs_cont.intervalIntegrable_of_Icc hab) hle
end OMA.GeodConvex
end
end
section

noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal unitInterval
namespace OMA.SurfaceIso
open OMA.S_mo_495278
theorem eVariationOn_comp_Icc_le_of_local_lipschitz
    {M N : Type*} [MetricSpace M] [MetricSpace N]
    {f : M → N} {C : ℝ≥0} {γ : unitInterval → M} (hγ : Continuous γ)
    {a b : unitInterval}
    (hloc : ∀ t ∈ Icc a b, ∃ U ∈ 𝓝 (γ t), LipschitzOnWith C f U) :
    eVariationOn (f ∘ γ) (Icc a b) ≤ (C : ℝ≥0∞) * eVariationOn γ (Icc a b) := by
  rcases le_or_gt b a with hba | hab
  · rcases eq_or_lt_of_le hba with rfl | hlt
    · simp [eVariationOn.subsingleton]
    · simp [Icc_eq_empty_of_lt hlt]
  have hcov : ∀ t ∈ Icc a b, ∃ r > (0 : ℝ),
      LipschitzOnWith C f (γ '' Metric.ball t r) := by
    intro t ht
    obtain ⟨U, hU, hLip⟩ := hloc t ht
    have hpre : γ ⁻¹' U ∈ 𝓝 t := hγ.continuousAt.preimage_mem_nhds hU
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hpre
    exact ⟨r, hr, hLip.mono (image_subset_iff.2 hball)⟩
  choose r hr_pos hr_lip using fun t : Icc a b => hcov t.1 t.2
  have hcomp : IsCompact (Icc a b) := isCompact_Icc
  have hopen : ∀ t : Icc a b, IsOpen (Metric.ball t.1 (r t)) := fun _ => Metric.isOpen_ball
  have hcover : Icc a b ⊆ ⋃ t : Icc a b, Metric.ball t.1 (r t) := fun x hx =>
    mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos ⟨x, hx⟩)⟩
  obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric hcomp hopen hcover
  obtain ⟨n, hn⟩ := exists_nat_gt (((b : ℝ) - (a : ℝ)) / δ)
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    have hpos : 0 < ((b : ℝ) - (a : ℝ)) / δ := div_pos (sub_pos.2 hab) hδ_pos
    linarith
  let pt : ℕ → unitInterval := fun k =>
    if hk : k ≤ n then
      ⟨(a : ℝ) + ((k : ℝ) / (n : ℝ)) * ((b : ℝ) - (a : ℝ)), by
        have h0 : 0 ≤ (k : ℝ) / (n : ℝ) := by positivity
        have h1 : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.2 hn_pos)).2 (Nat.cast_le.2 hk)
        have hba : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.2 hab.le
        constructor
        · linarith [a.2.1, mul_nonneg h0 hba]
        · nlinarith [b.2.2]⟩
    else b
  have hI0 : pt 0 = a := by
    ext
    simp [pt]
  have hIn : pt n = b := by
    ext
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn_pos.ne'
    simp [pt, div_self hn0]
  have hImono : Monotone pt := by
    intro i j hij
    change (pt i : ℝ) ≤ (pt j : ℝ)
    by_cases hj : j ≤ n
    · have hi : i ≤ n := hij.trans hj
      simp only [pt, hi, hj, ↓reduceDIte]
      have hba : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.2 hab.le
      gcongr
    · by_cases hi : i ≤ n
      · simp only [pt, hi, hj, ↓reduceDIte]
        have h1 : (i : ℝ) / (n : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.2 hn_pos)).2 (Nat.cast_le.2 hi)
        have hba : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.2 hab.le
        nlinarith
      · simp [pt, hi, hj]
  have hpiece : ∀ k < n,
      eVariationOn (f ∘ γ) (Icc (pt k) (pt (k + 1))) ≤
        (C : ℝ≥0∞) * eVariationOn γ (Icc (pt k) (pt (k + 1))) := by
    intro k hk
    have hIk_mem : pt k ∈ Icc a b := ⟨hI0 ▸ hImono (Nat.zero_le k), hIn ▸ hImono hk.le⟩
    obtain ⟨t0, ht0⟩ := hleb (pt k) hIk_mem
    have hsub : Icc (pt k) (pt (k + 1)) ⊆ Metric.ball (pt k) δ := by
      intro x hx
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have hx1 : (pt k : ℝ) ≤ (x : ℝ) := hx.1
      have hx2 : (x : ℝ) ≤ (pt (k + 1) : ℝ) := hx.2
      rw [abs_of_nonneg (sub_nonneg.2 hx1)]
      have hdiff : (pt (k + 1) : ℝ) - (pt k : ℝ) = ((b : ℝ) - (a : ℝ)) / (n : ℝ) := by
        have hk1 : k + 1 ≤ n := hk
        have hk0 : k ≤ n := hk.le
        simp only [pt, hk0, hk1, ↓reduceDIte]
        push_cast
        ring
      have hlt : ((b : ℝ) - (a : ℝ)) / (n : ℝ) < δ := by
        rw [div_lt_iff₀ (Nat.cast_pos.2 hn_pos)]
        rw [div_lt_iff₀ hδ_pos] at hn
        linarith
      linarith
    have hlip : LipschitzOnWith C f (γ '' Icc (pt k) (pt (k + 1))) :=
      (hr_lip t0).mono (image_mono (hsub.trans ht0))
    exact hlip.comp_eVariationOn_le (mapsTo_image γ _)
  calc
    eVariationOn (f ∘ γ) (Icc a b)
      = eVariationOn (f ∘ γ) (Icc (pt 0) (pt n)) := by rw [hI0, hIn]
    _ = ∑ k ∈ Finset.range n, eVariationOn (f ∘ γ) (Icc (pt k) (pt (k + 1))) :=
        (eVariationOn.sum' (f ∘ γ) hImono).symm
    _ ≤ ∑ k ∈ Finset.range n, (C : ℝ≥0∞) * eVariationOn γ (Icc (pt k) (pt (k + 1))) :=
        Finset.sum_le_sum fun k hk => hpiece k (Finset.mem_range.1 hk)
    _ = (C : ℝ≥0∞) * ∑ k ∈ Finset.range n, eVariationOn γ (Icc (pt k) (pt (k + 1))) := by
        rw [Finset.mul_sum]
    _ = (C : ℝ≥0∞) * eVariationOn γ (Icc (pt 0) (pt n)) := by
        rw [eVariationOn.sum' γ hImono]
    _ = (C : ℝ≥0∞) * eVariationOn γ (Icc a b) := by rw [hI0, hIn]
theorem eVariationOn_comp_Icc_le_of_local_lipschitz_Ico
    {M N : Type*} [MetricSpace M] [MetricSpace N]
    {f : M → N} {C : ℝ≥0} {γ : unitInterval → M} (hγ : Continuous γ)
    (hfγ : Continuous (f ∘ γ)) {a b : unitInterval}
    (hloc : ∀ t ∈ Ico a b, ∃ U ∈ 𝓝 (γ t), LipschitzOnWith C f U) :
    eVariationOn (f ∘ γ) (Icc a b) ≤ (C : ℝ≥0∞) * eVariationOn γ (Icc a b) := by
  rw [← eVariationOn.eVariationOn_Ico_eq_Icc_of_continuousWithinAt hfγ.continuousWithinAt]
  rw [eVariationOn.eq_biSup_inter_Icc]
  refine iSup₂_le fun ⟨x, y⟩ ⟨hx, hy, _⟩ => ?_
  calc
    eVariationOn (f ∘ γ) (Ico a b ∩ Icc x y)
      ≤ eVariationOn (f ∘ γ) (Icc x y) := eVariationOn.mono _ inter_subset_right
    _ ≤ (C : ℝ≥0∞) * eVariationOn γ (Icc x y) := by
        refine eVariationOn_comp_Icc_le_of_local_lipschitz hγ fun t ht => ?_
        exact hloc t ⟨hx.1.trans ht.1, ht.2.trans_lt hy.2⟩
    _ ≤ (C : ℝ≥0∞) * eVariationOn γ (Icc a b) := by
        gcongr
        exact eVariationOn.mono _ fun t ht => ⟨hx.1.trans ht.1, ht.2.trans hy.2.le⟩
theorem eVariationOn_comp_Icc_le_of_local_lipschitz_Ioc
    {M N : Type*} [MetricSpace M] [MetricSpace N]
    {f : M → N} {C : ℝ≥0} {γ : unitInterval → M} (hγ : Continuous γ)
    (hfγ : Continuous (f ∘ γ)) {a b : unitInterval}
    (hloc : ∀ t ∈ Ioc a b, ∃ U ∈ 𝓝 (γ t), LipschitzOnWith C f U) :
    eVariationOn (f ∘ γ) (Icc a b) ≤ (C : ℝ≥0∞) * eVariationOn γ (Icc a b) := by
  rw [← eVariationOn.eVariationOn_Ioc_eq_Icc_of_continuousWithinAt hfγ.continuousWithinAt]
  rw [eVariationOn.eq_biSup_inter_Icc]
  refine iSup₂_le fun ⟨x, y⟩ ⟨hx, hy, _⟩ => ?_
  calc
    eVariationOn (f ∘ γ) (Ioc a b ∩ Icc x y)
      ≤ eVariationOn (f ∘ γ) (Icc x y) := eVariationOn.mono _ inter_subset_right
    _ ≤ (C : ℝ≥0∞) * eVariationOn γ (Icc x y) := by
        refine eVariationOn_comp_Icc_le_of_local_lipschitz hγ fun t ht => ?_
        exact hloc t ⟨hx.1.trans_le ht.1, ht.2.trans hy.2⟩
    _ ≤ (C : ℝ≥0∞) * eVariationOn γ (Icc a b) := by
        gcongr
        exact eVariationOn.mono _ fun t ht => ⟨hx.1.le.trans ht.1, ht.2.trans hy.2⟩
theorem surfaceEDist_le_of_local_isometry_off_point
    {M N : Type*} [MetricSpace M] [MetricSpace N]
    {S : Set M} {T : Set N} (e : S → T) (he : Continuous e) (p : S)
    (hloc : ∀ q : S, q ≠ p → ∀ C : ℝ≥0, 1 < C →
      ∃ U ∈ 𝓝 q, LipschitzOnWith C (fun z : S => (e z : N)) U)
    (x y : S) :
    surfaceEDist T (e x) (e y) ≤ surfaceEDist S x y := by
  refine le_iInf fun γ => ?_
  suffices hC : ∀ C : ℝ≥0, 1 < C →
      surfaceEDist T (e x) (e y) ≤ (C : ℝ≥0∞) * eVariationOn (fun t => (γ t : M)) univ by
    by_cases htop : eVariationOn (fun t => (γ t : M)) univ = ⊤
    · rw [htop]; exact le_top
    · have hle : ∀ ε : ℝ≥0, 0 < ε →
          surfaceEDist T (e x) (e y) ≤
            (1 + (ε : ℝ≥0∞)) * eVariationOn (fun t => (γ t : M)) univ := by
        intro ε hε
        have h1 : (1 : ℝ≥0) < 1 + ε := lt_add_of_pos_right 1 hε
        simpa [ENNReal.coe_add] using hC (1 + ε) h1
      refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
      set V := eVariationOn (fun t => (γ t : M)) univ
      by_cases hV0 : V = 0
      · have h2 := hle 1 one_pos
        rw [hV0, mul_zero] at h2
        exact h2.trans (by simp)
      · have hVpos : 0 < V := pos_iff_ne_zero.2 hV0
        obtain ⟨ε, hεpos, hεle⟩ : ∃ ε : ℝ≥0, 0 < ε ∧ (ε : ℝ≥0∞) * V ≤ δ := by
          refine ⟨(δ / V.toNNReal) / 2, ?_, ?_⟩
          · have hVnn : (0 : ℝ≥0) < V.toNNReal := ENNReal.toNNReal_pos hV0 htop
            exact half_pos (div_pos hδ hVnn)
          · have hVeq : V = (V.toNNReal : ℝ≥0∞) := (ENNReal.coe_toNNReal htop).symm
            rw [hVeq, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
            have hVnn : (0 : ℝ≥0) < V.toNNReal := ENNReal.toNNReal_pos hV0 htop
            calc
              δ / V.toNNReal / 2 * V.toNNReal
                ≤ δ / V.toNNReal * V.toNNReal :=
                  mul_le_mul_of_nonneg_right (half_le_self (zero_le : (0 : ℝ≥0) ≤ _)) zero_le
              _ = δ := div_mul_cancel₀ δ hVnn.ne'
        calc
          surfaceEDist T (e x) (e y)
            ≤ (1 + (ε : ℝ≥0∞)) * V := hle ε hεpos
          _ = V + (ε : ℝ≥0∞) * V := by rw [add_mul, one_mul]
          _ ≤ V + δ := add_le_add le_rfl hεle
  intro C hC
  let Z : Set unitInterval := {t : unitInterval | γ t = p}
  have hZclosed : IsClosed Z := isClosed_eq γ.continuous continuous_const
  have huniv : (univ : Set unitInterval) = Icc 0 1 := by
    ext t
    exact ⟨fun _ => ⟨unitInterval.nonneg', unitInterval.le_one'⟩, fun _ => mem_univ t⟩
  have hcomp_eq : ∀ s : Set unitInterval,
      eVariationOn (fun t => (γ t : M)) s = eVariationOn (fun t => γ t) s := fun s => by
    rfl
  by_cases hZ : Z.Nonempty
  · 
    let a : unitInterval := sInf Z
    let b : unitInterval := sSup Z
    have ha_mem : a ∈ Z := hZclosed.csInf_mem hZ (OrderBot.bddBelow Z)
    have hb_mem : b ∈ Z := hZclosed.csSup_mem hZ (OrderTop.bddAbove Z)
    have hab : a ≤ b := (csInf_le (OrderBot.bddBelow Z) ha_mem).trans (le_csSup (OrderTop.bddAbove Z) ha_mem)
    have hlt_a : ∀ t, t < a → γ t ≠ p := fun t ht htp =>
      not_lt_of_ge (csInf_le (OrderBot.bddBelow Z) htp) ht
    have hgt_b : ∀ t, b < t → γ t ≠ p := fun t ht htp =>
      not_lt_of_ge (le_csSup (OrderTop.bddAbove Z) htp) ht
    let γ' : unitInterval → S := fun t =>
      if t ≤ a then γ t else if b ≤ t then γ t else p
    have hγ'_cont : Continuous γ' := by
      have h1 : Continuous fun t : unitInterval => if t ≤ a then γ t else p := by
        refine Continuous.if_le γ.continuous continuous_const continuous_id continuous_const ?_
        intro t ht; rw [ht]; exact ha_mem
      have h2 : Continuous fun t : unitInterval =>
          if b ≤ t then γ t else (if t ≤ a then γ t else p) := by
        refine Continuous.if_le γ.continuous h1 continuous_const continuous_id ?_
        intro t ht
        have htb : t = b := ht.symm
        subst htb
        by_cases hba : b ≤ a
        · rw [if_pos hba]
        · rw [if_neg hba]; exact hb_mem
      refine h2.congr fun t => ?_
      by_cases hta : t ≤ a
      · have htb : b ≤ t → t = b := fun h => le_antisymm (hta.trans hab) h
        by_cases hbt : b ≤ t
        · simp only [γ', hta, hbt, ↓reduceIte]
        · simp only [γ', hta, hbt, ↓reduceIte]
      · by_cases hbt : b ≤ t
        · simp only [γ', hta, hbt, ↓reduceIte]
        · simp only [γ', hta, hbt, ↓reduceIte]
    have hγ'0 : γ' 0 = x := by
      simp only [γ', unitInterval.nonneg', ↓reduceIte, γ.source]
    have hγ'1 : γ' 1 = y := by
      by_cases h1a : (1 : unitInterval) ≤ a
      · simp only [γ', h1a, ↓reduceIte, γ.target]
      · simp only [γ', h1a, unitInterval.le_one', ↓reduceIte, γ.target]
    let path' : Path (e x) (e y) :=
      { toFun := fun t => e (γ' t)
        continuous_toFun := he.comp hγ'_cont
        source' := by simp [hγ'0]
        target' := by simp [hγ'1] }
    have hstep1 : surfaceEDist T (e x) (e y) ≤ eVariationOn (fun t => (e (γ' t) : N)) (Icc 0 1) := by
      rw [← huniv]
      exact iInf_le _ path'
    have hadd1 : eVariationOn (fun t => (e (γ' t) : N)) (Icc 0 1) =
        eVariationOn (fun t => (e (γ' t) : N)) (Icc 0 a) +
        eVariationOn (fun t => (e (γ' t) : N)) (Icc a b) +
        eVariationOn (fun t => (e (γ' t) : N)) (Icc b 1) := by
      have h1 := eVariationOn.Icc_add_Icc (fun t => (e (γ' t) : N))
        (unitInterval.nonneg' : (0 : unitInterval) ≤ a) hab (mem_univ a)
      have h2 := eVariationOn.Icc_add_Icc (fun t => (e (γ' t) : N))
        (unitInterval.nonneg' : (0 : unitInterval) ≤ b) (unitInterval.le_one' : b ≤ 1) (mem_univ b)
      simp only [univ_inter] at h1 h2
      rw [← h2, ← h1]
    have hEq_left : EqOn γ' γ (Icc 0 a) := fun t ht => by simp [γ', ht.2]
    have hEq_right : EqOn γ' γ (Icc b 1) := fun t ht => by
      by_cases hta : t ≤ a
      · simp [γ', hta]
      · simp [γ', hta, ht.1]
    have hConst_mid : ((fun t => (e (γ' t) : N)) '' Icc a b).Subsingleton := by
      rintro _ ⟨t1, ht1, rfl⟩ _ ⟨t2, ht2, rfl⟩
      have hval : ∀ t ∈ Icc a b, γ' t = p := fun t ht => by
        by_cases hta : t ≤ a
        · have : t = a := le_antisymm hta ht.1
          subst this; simpa [γ'] using (show γ a = p from ha_mem)
        · by_cases hbt : b ≤ t
          · have : t = b := le_antisymm ht.2 hbt
            subst this; simpa [γ', hta] using (show γ b = p from hb_mem)
          · simp [γ', hta, hbt]
      dsimp only
      rw [hval t1 ht1, hval t2 ht2]
    have hmid : eVariationOn (fun t => (e (γ' t) : N)) (Icc a b) = 0 :=
      eVariationOn.constant_on hConst_mid
    have hleft : eVariationOn (fun t => (e (γ' t) : N)) (Icc 0 a) ≤
        (C : ℝ≥0∞) * eVariationOn (fun t => γ t) (Icc 0 a) := by
      have hcongr : eVariationOn (fun t => (e (γ' t) : N)) (Icc 0 a) =
          eVariationOn ((fun z : S => (e z : N)) ∘ γ) (Icc 0 a) :=
        eVariationOn.congr fun t ht => by simp [hEq_left ht]
      rw [hcongr]
      exact eVariationOn_comp_Icc_le_of_local_lipschitz_Ico
        (f := fun z : S => (e z : N)) (γ := γ) γ.continuous
        (continuous_subtype_val.comp (he.comp γ.continuous)) fun t ht =>
          hloc (γ t) (hlt_a t ht.2) C hC
    have hright : eVariationOn (fun t => (e (γ' t) : N)) (Icc b 1) ≤
        (C : ℝ≥0∞) * eVariationOn (fun t => γ t) (Icc b 1) := by
      have hcongr : eVariationOn (fun t => (e (γ' t) : N)) (Icc b 1) =
          eVariationOn ((fun z : S => (e z : N)) ∘ γ) (Icc b 1) :=
        eVariationOn.congr fun t ht => by simp [hEq_right ht]
      rw [hcongr]
      exact eVariationOn_comp_Icc_le_of_local_lipschitz_Ioc
        (f := fun z : S => (e z : N)) (γ := γ) γ.continuous
        (continuous_subtype_val.comp (he.comp γ.continuous)) fun t ht =>
          hloc (γ t) (hgt_b t ht.1) C hC
    have hsplit_orig :
        eVariationOn (fun t => γ t) (Icc 0 a) + eVariationOn (fun t => γ t) (Icc b 1) ≤
          eVariationOn (fun t => γ t) (Icc 0 1) := by
      have h1 := eVariationOn.Icc_add_Icc (fun t => γ t)
        (unitInterval.nonneg' : (0 : unitInterval) ≤ a) hab (mem_univ a)
      have h2 := eVariationOn.Icc_add_Icc (fun t => γ t)
        (unitInterval.nonneg' : (0 : unitInterval) ≤ b) (unitInterval.le_one' : b ≤ 1) (mem_univ b)
      simp only [univ_inter] at h1 h2
      rw [← h2, ← h1]
      exact add_le_add_left le_self_add _
    calc
      surfaceEDist T (e x) (e y)
        ≤ eVariationOn (fun t => (e (γ' t) : N)) (Icc 0 1) := hstep1
      _ = eVariationOn (fun t => (e (γ' t) : N)) (Icc 0 a) + 0 +
            eVariationOn (fun t => (e (γ' t) : N)) (Icc b 1) := by rw [hadd1, hmid]
      _ = eVariationOn (fun t => (e (γ' t) : N)) (Icc 0 a) +
            eVariationOn (fun t => (e (γ' t) : N)) (Icc b 1) := by rw [add_zero]
      _ ≤ (C : ℝ≥0∞) * eVariationOn (fun t => γ t) (Icc 0 a) +
            (C : ℝ≥0∞) * eVariationOn (fun t => γ t) (Icc b 1) := add_le_add hleft hright
      _ = (C : ℝ≥0∞) * (eVariationOn (fun t => γ t) (Icc 0 a) +
            eVariationOn (fun t => γ t) (Icc b 1)) := by rw [mul_add]
      _ ≤ (C : ℝ≥0∞) * eVariationOn (fun t => γ t) (Icc 0 1) := by gcongr
      _ = (C : ℝ≥0∞) * eVariationOn (fun t => (γ t : M)) univ := by rw [← huniv, hcomp_eq]
  · 
    let path' : Path (e x) (e y) :=
      { toFun := fun t => e (γ t)
        continuous_toFun := he.comp γ.continuous
        source' := by simp
        target' := by simp }
    have hstep1 : surfaceEDist T (e x) (e y) ≤ eVariationOn (fun t => (e (γ t) : N)) (Icc 0 1) := by
      rw [← huniv]; exact iInf_le _ path'
    have hne : ∀ t : unitInterval, γ t ≠ p := fun t htp => hZ ⟨t, htp⟩
    calc
      surfaceEDist T (e x) (e y)
        ≤ eVariationOn (fun t => (e (γ t) : N)) (Icc 0 1) := hstep1
      _ ≤ (C : ℝ≥0∞) * eVariationOn (fun t => γ t) (Icc 0 1) :=
          eVariationOn_comp_Icc_le_of_local_lipschitz γ.continuous fun t _ =>
            hloc (γ t) (hne t) C hC
      _ = (C : ℝ≥0∞) * eVariationOn (fun t => (γ t : M)) univ := by rw [← huniv, hcomp_eq]
theorem surfaceEDist_eq_of_local_isometry_off_point
    {M N : Type*} [MetricSpace M] [MetricSpace N]
    {S : Set M} {T : Set N} (e : S ≃ₜ T) (p : S)
    (hloc1 : ∀ q : S, q ≠ p → ∀ C : ℝ≥0, 1 < C →
      ∃ U ∈ 𝓝 q, LipschitzOnWith C (fun z : S => (e z : N)) U)
    (hloc2 : ∀ q : T, q ≠ e p → ∀ C : ℝ≥0, 1 < C →
      ∃ U ∈ 𝓝 q, LipschitzOnWith C (fun z : T => (e.symm z : M)) U)
    (x y : S) :
    surfaceEDist T (e x) (e y) = surfaceEDist S x y := by
  refine le_antisymm
    (surfaceEDist_le_of_local_isometry_off_point e e.continuous p hloc1 x y) ?_
  have h := surfaceEDist_le_of_local_isometry_off_point e.symm e.symm.continuous (e p) hloc2 (e x) (e y)
  simpa using h
end OMA.SurfaceIso
end
end
noncomputable section
open OMA.S_mo_495278 Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace OMA.Example
open RiemCalc
def Chart.bend (a : Chart) (e : ℝ) (x : Space) := a.f e x + -Real.log ‖x‖
lemma Chart.tests (a : Chart) : ∃ C > (0:ℝ), ∀ e : ℝ, |e| ≤ 1/2 →
    ∀ x : Space, 1/2 ≤ ‖x‖ → ‖x‖ ≤ 2 → Test (a.bend e) x C := by
  let S := closedBall (0:ℝ) (1/2) ×ˢ (closedBall (0:Space) 2 \ ball 0 (1/2))
  have hs : IsCompact S := (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).diff isOpen_ball)
  let P : Set Par → Prop := fun s => ∃ C > (0:ℝ), ∀ p ∈ s, Test (a.bend p.1) p.2 C
  have h : P S := by
    refine hs.induction_on (p := P) ⟨1,one_pos,by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨c,hc,ht⟩
      exact ⟨c,hc,fun p hp => ht p (hst hp)⟩
    · rintro s t ⟨c,hc,hs⟩ ⟨d,hd,ht⟩
      exact ⟨max c d,hc.trans_le (le_max_left ..),fun p hp => hp.elim
        (fun h => (hs p h).mono (le_max_left ..)) (fun h => (ht p h).mono (le_max_right ..))⟩
    · intro p hp
      have he : |p.1| ≤ 1/2 := by simpa using hp.1
      have hx : p.2 ≠ 0 := by intro h; have := hp.2.2; simp [h] at this
      obtain ⟨C,hC,hc⟩ := a.local_test (p:=p) ⟨by linarith,hx⟩
      obtain ⟨D,hD,hd⟩ := familyTest (p:=p) (f:=fun _ x => -Real.log ‖x‖)
        (((contDiffAt_snd.norm ℝ hx).log (norm_ne_zero_iff.2 hx)).neg)
      exact ⟨_,mem_nhdsWithin_of_mem_nhds (hc.and hd), C+D,add_pos hC hD,fun q hq => hq.1.add hq.2⟩
  obtain ⟨c,hc,ht⟩ := h
  exact ⟨c,hc,fun e he x hx hx' => ht (e,x) ⟨by simpa using he,by simpa using hx',by simpa using hx⟩⟩
structure World where
  a : Chart
  M : ℝ
  k : ℝ
  D : ℝ
  C : ℝ
  l : ℝ
  w : ℝ → ℝ
  G : Space → Form
  hM : 0 ≤ M
  hk : 0 < k
  hD : 0 < D
  hC : 0 < C
  hl : 14 ≤ l
  big : C+C*D < (2*(l/4)/(1+M/4)-C ^ 2/k)*k
  built : Built M k l (a.T (1/l^2)) w G
  gam : ∀ x v : Space, ‖x‖ ≤ 2 → ‖christoffel (baseG M (a.T (1/l^2))) x v v‖ ≤ D * ‖v‖^2
  test : ∀ x : Space, 1/2 ≤ ‖x‖ → ‖x‖ ≤ 2 → Test (a.bend (1/l^2)) x C
lemma e_small {l : ℝ} (hl : 14 ≤ l) : |1/l^2| ≤ 1/2 := by
  rw [abs_of_nonneg (by positivity),div_le_iff₀ (pow_pos (by linarith) _)]
  nlinarith
lemma World.make : Nonempty World := by
  obtain ⟨a⟩ := Chart.make
  obtain ⟨C,hC,h⟩ := a.tests
  obtain ⟨M,hM,k,hk,D,hD,u,hu,hg⟩ := exists_ambient (a:=1) zero_lt_one (T:=a.T) a.T_smooth
    (fun e x v w _ _ => a.T_symm e x v w) (fun _ _ v he hx => a.T_zero he hx v)
    (fun _ _ _ he hx ht => a.T_scale he hx ht) (fun _ _ _ he hx hv => a.T_pos he hx hv)
  let l := u+14+2*(1+M/4)*((C+C*D+C ^ 2+1)/k)
  have h1 : u+14 ≤ l := le_add_of_nonneg_right (by positivity)
  have hl : 14 ≤ l := by linarith only [h1,hu]
  obtain ⟨w,G,hm,hg'⟩ := hg l (by linarith only [h1])
  refine ⟨a,M,k,D,C,l,w,G,hM,hk,hD,hC,hl,?_,hm,hg',h _ (e_small hl)⟩
  have h2 : (C+C*D+C ^ 2+1)/k ≤ 2*(l/4)/(1+M/4) := by
    rw [le_div_iff₀ (by positivity)]
    unfold l
    linarith only [hu]
  have h3 := mul_le_mul_of_nonneg_right h2 hk.le
  rw [div_mul_cancel₀ _ hk.ne'] at h3
  rw [sub_mul,div_mul_cancel₀ _ hk.ne']
  linarith only [h3]
namespace World
variable (W : World)
abbrev e := 1 / W.l^2
abbrev g := baseG W.M (W.a.T W.e)
def ψ (x : Space) := W.w (‖x‖^2)
abbrev b := W.a.bend W.e
abbrev f := W.a.f W.e
abbrev Y := W.a.Y W.e
lemma he : |W.e| < 1 := (e_small W.hl).trans_lt (by norm_num)
lemma lpos : 0 < W.l := by linarith [W.hl]
lemma psi_smooth : ContDiff ℝ ∞ W.ψ := W.built.reg.comp (contDiff_norm_sq ℝ)
lemma cf : W.G = confMetric W.g W.ψ := W.built.conf
lemma wmono : Monotone W.w := monotone_of_deriv_nonneg (W.built.reg.differentiable (by simp))
  fun q => le_trans (by linarith [W.hl]) (W.built.slope q)
end World
end OMA.Example
end
noncomputable section
open OMA.S_mo_495278 Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace OMA.Example
open RiemCalc
namespace World
variable (W : World)
lemma grad_est (x : Space) (A : Space →L[ℝ] ℝ) (hA : ‖A‖ ≤ W.C) :
    -(W.C ^ 2/W.k) ≤ (fderiv ℝ W.ψ x - A) (gInv W.g x (fderiv ℝ W.ψ x)) := by
  letI : IsSmoothMetric W.g := W.built.base
  let y := gInv W.g x (fderiv ℝ W.ψ x)
  have h1 : W.k * ‖y‖^2 ≤ fderiv ℝ W.ψ x y := by
    have h : W.g x y = fderiv ℝ W.ψ x := g_gInv _ _
    exact (W.built.low x y).trans_eq (congrArg (fun L : Space →L[ℝ] ℝ => L y) h)
  have h2 : A y ≤ W.C * ‖y‖ := (le_abs_self _).trans ((A.le_opNorm y).trans
    (mul_le_mul_of_nonneg_right hA (norm_nonneg _)))
  have h3 : W.C * ‖y‖ - W.k * ‖y‖ ^ 2 ≤ W.C ^ 2/W.k := by
    rw [le_div_iff₀ W.hk]
    nlinarith only [sq_nonneg (W.k * ‖y‖ - W.C), sq_nonneg (W.k * ‖y‖),sq_nonneg W.C]
  change _ ≤ fderiv ℝ W.ψ x y - A y
  linarith only [h1,h2,h3]
lemma hess_pos {x v : Space} (hv : v ≠ 0) {A : Space →L[ℝ] ℝ} {B : ℝ}
    (hA : ‖A‖ ≤ W.C) (hB : B - A (christoffel W.g x v v) ≤ (W.C + W.C * W.D)*‖v‖^2)
    (hcrit : fderiv ℝ W.ψ x v - A v = 0) :
    0 < (sndD W.ψ x v - fderiv ℝ W.ψ x (christoffel W.G x v v)) -
        (B - A (christoffel W.G x v v)) := by
  letI : IsSmoothMetric W.g := W.built.base
  let P := fderiv ℝ W.ψ x
  let κ := 2*(W.l/4)/(1+W.M/4)
  have h1 : κ * W.g x v v ≤ sndD W.ψ x v - P (christoffel W.g x v v) := W.built.hess x v
  have h2 : -(W.C ^ 2/W.k) ≤ P (gInv W.g x P) - A (gInv W.g x P) := W.grad_est x A hA
  have h3 : W.C+W.C*W.D < (κ - W.C ^ 2/W.k)*W.k := W.big
  have hC := W.hC
  have hD := W.hD
  have hk := W.hk
  have h4 := pos_of_mul_pos_left ((show 0 < W.C+W.C*W.D by positivity).trans h3) hk.le
  have h5 := (mul_lt_mul_of_pos_right h3 (pow_pos (norm_pos_iff.2 hv) 2)).trans_le
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (W.built.low x v) h4.le :
      (κ - W.C ^ 2/W.k)*W.k*‖v‖^2 ≤ (κ - W.C ^ 2/W.k)*W.g x v v)
  have h6 := mul_le_mul_of_nonneg_left h2 (g_nonneg (g:=W.g) x v)
  rw [W.cf,hess_conf_vv W.psi_smooth,hess_conf_vv W.psi_smooth]
  change 0 < (sndD W.ψ x v - (P (christoffel W.g x v v) + 2 * P v * P v -
      W.g x v v * P (gInv W.g x P))) -
    (B - (A (christoffel W.g x v v) + 2 * P v * A v - W.g x v v * A (gInv W.g x P)))
  have h7 : P v = A v := sub_eq_zero.mp hcrit
  rw [h7]
  linarith only [h1,hB,h5,h6]
def Moving (c : ℝ → Space) (t : ℝ) : Prop :=
  ContDiffAt ℝ 2 c t ∧ deriv c t ≠ 0 ∧
    HasDerivAt (deriv c) (-christoffel W.G (c t) (deriv c t) (deriv c t)) t
lemma no_max {c : ℝ → Space} {t : ℝ} (h : W.Moving c t) {b : Space → ℝ}
    (hb : ContDiffAt ℝ 2 b (c t)) (hA : ‖fderiv ℝ b (c t)‖ ≤ W.C)
    (hB : ∀ v, sndD b (c t) v - fderiv ℝ b (c t) (christoffel W.g (c t) v v) ≤
      (W.C+W.C*W.D)*‖v‖^2) (hm : IsLocalMax (fun s => W.ψ (c s) - b (c s)) t) : False := by
  let f := fun s => W.ψ (c s) - b (c s)
  have hψ : ContDiff ℝ 2 W.ψ := W.psi_smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have hc := (h.1.differentiableAt (by norm_num)).hasDerivAt
  have h1 : ∀ᶠ s in 𝓝 t, HasDerivAt f
      (fderiv ℝ W.ψ (c s) (deriv c s) - fderiv ℝ b (c s) (deriv c s)) s := by
    filter_upwards [h.1.eventually (by norm_num), hc.continuousAt.eventually (hb.eventually (by norm_num))]
      with s hs hs'
    have d := (hs.differentiableAt (by norm_num)).hasDerivAt
    exact (((hψ.differentiable (by norm_num)) _).hasFDerivAt.comp_hasDerivAt s d).sub
      ((hs'.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s d)
  have he := h1.self_of_nhds.deriv.symm.trans hm.deriv_eq_zero
  have h2 := (hasDerivAt_geod hψ.contDiffAt hc h.2.2).sub (hasDerivAt_geod hb hc h.2.2)
  have h3 := h2.congr_of_eventuallyEq (f₁ := deriv f) (h1.mono fun _ hs => hs.deriv)
  have h4 := GeodConvex.strict_local_min_of_second_deriv_pos' (h1.mono fun _ hs => hs.differentiableAt)
    (he ▸ h1.self_of_nhds) h3 (W.hess_pos h.2.1 hA (hB _) he)
  have h5 : ∀ᶠ s in 𝓝[≠] t, f s ≤ f t := (show ∀ᶠ s in 𝓝 t, f s ≤ f t from hm).filter_mono nhdsWithin_le_nhds
  obtain ⟨s,hlt,hle⟩ := (h4.and h5).exists
  exact hlt.not_ge hle
lemma no_radius_max {c : ℝ → Space} {t : ℝ} (h : W.Moving c t)
    (hm : IsLocalMax (fun s => ‖c s‖) t) : False := by
  apply W.no_max h (b:=fun _ => 0) contDiffAt_const
  · simpa using W.hC.le
  · intro v
    have h₁ := W.hC
    have h₂ := W.hD
    simp [sndD]
    all_goals try positivity
  · filter_upwards [show ∀ᶠ s in 𝓝 t, ‖c s‖ ≤ ‖c t‖ from hm] with s hs
    change W.ψ (c s) - 0 ≤ W.ψ (c t) - 0
    exact sub_le_sub_right (W.wmono (pow_le_pow_left₀ (norm_nonneg _) hs 2)) _
lemma no_bend_max {c : ℝ → Space} {t : ℝ} (h : W.Moving c t)
    (h0 : 1/2 ≤ ‖c t‖) (h1 : ‖c t‖ ≤ 2)
    (hm : IsLocalMax (fun s => W.ψ (c s) - W.b (c s)) t) : False := by
  obtain ⟨b,hb,he,hg,hA,hB⟩ := W.test _ h0 h1
  apply W.no_max h hb hA
  · intro v
    have h2 : -fderiv ℝ b (c t) (christoffel W.g (c t) v v) ≤ W.C*(W.D*‖v‖^2) :=
      (neg_le_abs _).trans (((fderiv ℝ b (c t)).le_opNorm _).trans
        (mul_le_mul hA (W.gam _ _ h1) (norm_nonneg _) W.hC.le))
    rw [sub_eq_add_neg,add_mul,mul_assoc]
    exact add_le_add (hB v) h2
  · have h2 : ∀ᶠ s in 𝓝 t, W.b (c s) ≤ b (c s) := h.1.continuousAt.eventually hg
    change b (c t) = W.b (c t) at he
    change ∀ᶠ s in 𝓝 t, W.ψ (c s) - b (c s) ≤ W.ψ (c t) - b (c t)
    rw [he]
    exact (h2.and hm).mono fun s hs => (sub_le_sub_left hs.1 _).trans hs.2
end World
end OMA.Example
end
noncomputable section
open OMA.S_mo_495278 Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace OMA.Example
open RiemCalc
namespace World
variable (W : World)
def logRad (x : Space) := (1-Real.exp (-W.f x))/W.l
def rad (x : Space) := Real.exp (W.logRad x)
def K := {x : Space | ‖x‖ ≤ W.rad x}
lemma exp_bd {a : ℝ} (ha : |a| < 1/8) : 1/2 < Real.exp a ∧ Real.exp a < 3/2 := by
  obtain ⟨hl,hu⟩ := abs_lt.mp ha
  refine ⟨by linarith [Real.add_one_le_exp a],?_⟩
  have h := Real.add_one_le_exp (-a)
  rw [Real.exp_neg] at h
  have hp := Real.exp_pos a
  have h1 : 2/3 < 1 / Real.exp a := by rw [one_div]; linarith
  linarith [(lt_div_iff₀ hp).mp h1]
lemma logRad_small (x : Space) : |W.logRad x| < 1/(2*W.l) := by
  have h := W.lpos
  have hf : |-W.f x| < 1/8 := by rw [abs_neg]; exact W.a.fsmall W.he x
  obtain ⟨h1,h2⟩ := exp_bd hf
  rw [logRad,abs_div,abs_of_pos h,show 1/(2*W.l) = 1/2/W.l by rw [div_div],div_lt_div_iff_of_pos_right h]
  rw [abs_lt]
  constructor <;> linarith
lemma rad_bd (x : Space) : 1/2 < W.rad x ∧ W.rad x < 2 := by
  have h : |W.logRad x| < 1/8 :=
    (W.logRad_small x).trans ((div_lt_div_iff₀ (by linarith [W.hl]) (by norm_num : (0:ℝ) < 8)).2
      (by linarith [W.hl]))
  exact ⟨(exp_bd h).1,(exp_bd h).2.trans (by norm_num)⟩
lemma rad_pos (x : Space) : 0 < W.rad x := Real.exp_pos _
lemma rad_scale {t : ℝ} (ht : 0 < t) (x : Space) : W.rad (t • x) = W.rad x := by
  unfold rad logRad f
  rw [W.a.fscale ht]
lemma logRad_cd {x : Space} (hx : x ≠ 0) : ContDiffAt ℝ 1 W.logRad x :=
  (contDiffAt_const.sub (W.a.fone W.he hx).neg.exp).div_const _
lemma rad_cd {x : Space} (hx : x ≠ 0) : ContDiffAt ℝ 1 W.rad x := (W.logRad_cd hx).exp
lemma prof (x : Space) : W.w (W.rad x ^ 2) = W.f x - W.logRad x := by
  rw [rad,← Real.exp_nat_mul, Nat.cast_ofNat, W.built.profile _ (W.logRad_small x).le]
  have h1 : 1 - W.l * W.logRad x = Real.exp (-W.f x) := by
    rw [logRad,mul_div_cancel₀ _ W.lpos.ne',sub_sub_cancel]
  rw [h1,Real.log_exp,neg_neg]
lemma mem_iff {x : Space} (hx : x ≠ 0) : x ∈ W.K ↔ W.ψ x ≤ W.b x := by
  have h := norm_pos_iff.2 hx
  have hr := W.rad_pos x
  have h1 := W.prof x
  have h2 : Real.log (W.rad x) = W.logRad x := Real.log_exp _
  change ‖x‖ ≤ W.rad x ↔ W.w (‖x‖^2) ≤ W.f x + -Real.log ‖x‖
  constructor
  · intro h3
    linarith only [h1,h2,W.wmono (pow_le_pow_left₀ h.le h3 2),Real.log_le_log h h3]
  · intro h3
    by_contra! h4
    linarith only [h1,h2,h3,W.wmono (pow_le_pow_left₀ hr.le h4.le 2),Real.log_lt_log hr h4]
lemma small_mem {x : Space} (hx : ‖x‖ ≤ 1/2) : x ∈ W.K := hx.trans (W.rad_bd x).1.le
lemma closed : IsClosed W.K := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hx0 : x ≠ 0 := by rintro rfl; exact hx (W.small_mem (by simp))
  exact ((W.rad_cd hx0).continuousAt.eventually_lt continuousAt_id.norm (lt_of_not_ge hx)).mono
    fun _ h => not_le_of_gt h
lemma compact : IsCompact W.K :=
  (isCompact_closedBall (0:Space) 2).of_isClosed_subset W.closed
    fun x hx => mem_closedBall_zero_iff.2 (le_trans hx (W.rad_bd x).2.le)
lemma inter : (interior W.K).Nonempty :=
  ⟨0,mem_interior_iff_mem_nhds.mpr (mem_of_superset (ball_mem_nhds _ (by norm_num : (0:ℝ)<1/2))
    fun _ hx => W.small_mem (mem_ball_zero_iff.1 hx).le)⟩
lemma fr {x : Space} : x ∈ frontier W.K ↔ ‖x‖ = W.rad x := by
  rw [frontier, W.closed.closure_eq]
  constructor
  · rintro ⟨h1,h2⟩
    refine le_antisymm h1 (le_of_not_gt fun h => h2 ?_)
    rw [mem_interior_iff_mem_nhds]
    rcases eq_or_ne x 0 with rfl | hx
    · exact mem_of_superset (ball_mem_nhds _ (by norm_num : (0:ℝ) < 1/2)) fun _ hy =>
        W.small_mem (mem_ball_zero_iff.1 hy).le
    exact (continuousAt_id.norm.eventually_lt (W.rad_cd hx).continuousAt h).mono fun _ h => h.le
  · intro h
    refine ⟨h.le,fun hi => ?_⟩
    have hc : Tendsto (fun t : ℝ => t • x) (𝓝 1) (𝓝 x) := by
      have hd : ContinuousAt (fun t : ℝ => t • x) 1 := continuousAt_id.smul continuousAt_const
      have ht : Tendsto (fun t : ℝ => t • x) (𝓝 1) (𝓝 ((1:ℝ) • x)) := hd
      rwa [one_smul] at ht
    have he : ∀ᶠ t in 𝓝[>] (1:ℝ), t • x ∈ W.K :=
      (hc.mono_left nhdsWithin_le_nhds).eventually (mem_interior_iff_mem_nhds.1 hi)
    obtain ⟨t,ht,ht1⟩ := (he.and self_mem_nhdsWithin).exists
    have ht0 : 0 < t := lt_trans zero_lt_one ht1
    change 1 < t at ht1
    change ‖t • x‖ ≤ W.rad (t • x) at ht
    rw [W.rad_scale ht0, norm_smul,Real.norm_of_nonneg ht0.le,h] at ht
    exact (lt_mul_of_one_lt_left (W.rad_pos x) ht1).not_ge ht
lemma fr_ne {x : Space} (hx : x ∈ frontier W.K) : x ≠ 0 :=
  norm_pos_iff.mp ((W.fr.mp hx).symm ▸ W.rad_pos x)
end World
end OMA.Example
end
noncomputable section
open OMA.S_mo_495278 Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace OMA.Example
open RiemCalc
namespace World
variable (W : World)
def level (x : Space) := ‖x‖^2 - W.rad x ^ 2
lemma level_cd {x : Space} (hx : x ≠ 0) : ContDiffAt ℝ 1 W.level x :=
  (contDiff_norm_sq ℝ).contDiffAt.sub ((W.rad_cd hx).pow 2)
lemma level_zero {x : Space} : x ∈ frontier W.K ↔ W.level x = 0 := by
  rw [W.fr,level,sub_eq_zero]
  exact ⟨fun h => by rw [h],fun h => by nlinarith only [norm_nonneg x,W.rad_pos x,h]⟩
lemma level_d {x : Space} (hx : x ≠ 0) (v : Space) :
    fderiv ℝ W.level x v = 2 * ⟪x,v⟫ -
      2 * W.rad x ^ 2 * (Real.exp (-W.f x) * fderiv ℝ W.f x v / W.l) := by
  let c := fun t : ℝ => x+t • v
  have h0 : c 0 = x := by simp [c]
  have hc : HasDerivAt c v 0 := by simpa [c] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have hf : HasFDerivAt W.f (fderiv ℝ W.f x) (c 0) := by
    rw [h0]; exact ((W.a.fone W.he hx).differentiableAt one_ne_zero).hasFDerivAt
  have hl : HasFDerivAt W.level (fderiv ℝ W.level x) (c 0) := by
    rw [h0]; exact ((W.level_cd hx).differentiableAt one_ne_zero).hasFDerivAt
  have hd := ((((hf.comp_hasDerivAt 0 hc).neg.exp.const_sub 1).div_const W.l).exp.pow 2)
  have h := (hl.comp_hasDerivAt 0 hc).unique (hc.norm_sq.sub hd)
  simp only [Pi.neg_apply, Function.comp_apply,h0, Nat.cast_ofNat] at h
  rw [h]
  unfold rad logRad
  ring
lemma level_reg {x : Space} (hx : x ≠ 0) : fderiv ℝ W.level x ≠ 0 := by
  intro h
  have hd : fderiv ℝ W.f x x = 0 := hom_self ((W.a.fone W.he hx).differentiableAt one_ne_zero)
    fun t ht => W.a.fscale ht _ _
  have hk := W.level_d hx x
  rw [h,hd,real_inner_self_eq_norm_sq] at hk
  simp [hx] at hk
lemma surface : IsCOneSurface (frontier W.K) := by
  refine OMA.isCOneSurface_of_local_level _ fun x hx => ⟨{x | x ≠ 0},W.level,isOpen_ne,
    W.fr_ne hx,fun y hy => (W.level_cd hy).contDiffWithinAt,W.level_reg (W.fr_ne hx),fun _ _ => W.level_zero⟩
lemma tangent_id {x v : Space} (hx : x ∈ frontier W.K) (hy : W.Y x ≠ 0)
    (hv : fderiv ℝ W.level x v = 0) :
    ‖fderiv ℝ W.Y x v‖ ^ 2 = W.G x v v := by
  have hx0 := W.fr_ne hx
  have hx' := norm_pos_iff.2 hx0
  have hx2 := W.fr.mp hx
  have hl := W.lpos
  have hg : ⟪x,v⟫ = ‖x‖ ^ 2 * (Real.exp (-W.f x) * fderiv ℝ W.f x v / W.l) := by
    rw [W.level_d hx0,← hx2] at hv
    linarith only [hv]
  have hw : Real.exp (2 * W.ψ x) = Real.exp (2 * W.f x) / ‖x‖^2 := by
    rw [ψ,hx2,W.prof,mul_sub,Real.exp_sub,rad,← Real.exp_nat_mul,Nat.cast_ofNat]
  have h1 : 1/2 ≤ ‖x‖ := by rw [hx2]; exact (W.rad_bd x).1.le
  have h2 : Real.exp (2 * W.f x) = Real.exp (W.f x)^2 := by rw [← Real.exp_nat_mul,Nat.cast_ofNat]
  have ht : W.g x = coneForm (W.a.T W.e) x := baseG_far _ h1
  rw [W.a.norm_identity hx0 hy,W.cf,confMetric_apply,hw,ht,coneForm_apply,hg,h2,Real.exp_neg]
  unfold f e
  field_simp
  ring
end World
end OMA.Example
end
noncomputable section
open OMA.S_mo_495278 Set Metric Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace OMA.Example
open RiemCalc
variable {g : Space → Space →L[ℝ] Space →L[ℝ] ℝ} [hg : IsSmoothMetric g]
lemma dist_lower {k : ℝ} (hk : 0 < k) (h : ∀ x v, k * ‖v‖ ^ 2 ≤ g x v v) (x y : Space) :
    √k * dist x y ≤ dM g x y := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨c,h0,h1,hd,hl⟩ := RiemSpace.exists_path_integral_lt_of_dist_lt (g:=g)
    (lt_add_of_pos_right (dM g x y) hε)
  have hc := hd.continuous_deriv le_rfl
  have hf : (∫ t in (0:ℝ)..1, deriv c t) = y - x := by
    rw [intervalIntegral.integral_deriv_eq_sub (fun t _ => hd.differentiable one_ne_zero t)
      (hc.intervalIntegrable _ _),h1,h0]
  have h2 : dist x y ≤ ∫ t in (0:ℝ)..1, ‖deriv c t‖ := by
    rw [dist_comm,dist_eq_norm,← hf]
    exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
  refine (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)).trans (le_trans ?_ hl.le)
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((continuous_const.mul hc.norm).intervalIntegrable _ _)
    ((NB.continuous_speed (g:=g) hd).intervalIntegrable _ _) fun t _ => ?_
  simpa only [Real.sqrt_mul hk.le,Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt (h (c t) (deriv c t))
lemma compact_ball {k : ℝ} (hk : 0 < k) (h : ∀ x v, k * ‖v‖ ^ 2 ≤ g x v v)
    (x : RiemSpace g) (r : ℝ) : IsCompact (closedBall x r) := by
  refine ((RiemSpace.homeomorph (g:=g)).isCompact_preimage.2
    (isCompact_closedBall x.val (r/√k))).of_isClosed_subset isClosed_closedBall ?_
  intro y hy
  apply mem_closedBall.2
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hk),mul_comm]
  exact (dist_lower hk h y.val x.val).trans hy
lemma approx_seg {x y : Space} {r : ℝ} (hr : dM g x y < r) :
    ∃ c : unitInterval → RiemSpace g, c 0 = RiemSpace.mk x ∧ c 1 = RiemSpace.mk y ∧
      ∀ s t : unitInterval, dist (c s) (c t) ≤ r * |(s:ℝ) - t| := by
  obtain ⟨c,h0,h1,hd,hl⟩ := RiemSpace.exists_path_integral_lt_of_dist_lt (g:=g) hr
  let σ := fun t => √(g (c t) (deriv c t) (deriv c t))
  let F := fun x : ℝ => ∫ t in (0:ℝ)..x, σ t
  have hσ : Continuous σ := NB.continuous_speed hd
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun t =>
    (intervalIntegral.integral_hasDerivAt_right (hσ.intervalIntegrable 0 t)
      hσ.stronglyMeasurable.stronglyMeasurableAtFilter hσ.continuousAt).continuousAt
  have hF0 : F 0 = 0 := by simp [F]
  have hF1 : 0 ≤ F 1 := intervalIntegral.integral_nonneg zero_le_one (fun _ _ => Real.sqrt_nonneg _)
  have hinc : ∀ s t : ℝ, s ≤ t → dM g (c s) (c t) ≤ F t - F s := by
    intro s t hst
    have h2 : F s + (∫ u in s..t, σ u) = F t :=
      intervalIntegral.integral_add_adjacent_intervals (hσ.intervalIntegrable _ _) (hσ.intervalIntegrable _ _)
    rw [← h2,add_sub_cancel_left]
    exact RiemSpace.dist_mk_le_integral_deriv hst hd
  have hdist : ∀ s t : ℝ, dM g (c s) (c t) ≤ |F s - F t| := by
    intro s t
    rcases le_total s t with hst | hst
    · rw [abs_sub_comm]; exact (hinc _ _ hst).trans (le_abs_self _)
    · rw [dM,dist_comm]; exact (hinc _ _ hst).trans (le_abs_self _)
  have pick : ∀ s : unitInterval, ∃ t, F t = F 1 * s := by
    intro s
    have hp : F 1 * s ∈ Icc (F 0) (F 1) := by
      rw [hF0]
      exact ⟨mul_nonneg hF1 s.2.1, mul_le_of_le_one_right hF1 s.2.2⟩
    obtain ⟨t,-,ht⟩ := intermediate_value_Icc zero_le_one hF.continuousOn hp
    exact ⟨t,ht⟩
  choose u hu using pick
  refine ⟨fun s => RiemSpace.mk (c (u s)),dist_eq_zero.mp ?_,dist_eq_zero.mp ?_,fun s t => ?_⟩
  · rw [← h0]
    exact le_antisymm ((hdist _ 0).trans (by simp [hu,hF0])) dist_nonneg
  · rw [← h1]
    exact le_antisymm ((hdist _ 1).trans (by simp [hu])) dist_nonneg
  · refine (hdist (u s) (u t)).trans ?_
    rw [hu,hu,← mul_sub,abs_mul,abs_of_nonneg hF1]
    exact mul_le_mul_of_nonneg_right hl.le (abs_nonneg _)
lemma global_segment (h : ∃ k > 0, ∀ x v, k * ‖v‖ ^ 2 ≤ g x v v)
    (x y : RiemSpace g) : ∃ c : unitInterval → RiemSpace g, IsSegment dist x y c := by
  obtain ⟨k,hk,hm⟩ := h
  let L := dist x y
  have hL : 0 ≤ L := dist_nonneg
  have step : ∀ n : ℕ, ∃ c : unitInterval → RiemSpace g, c 0 = x ∧ c 1 = y ∧
      ∀ s t, dist (c s) (c t) ≤ (L + 1 / ((n : ℝ) + 1)) * |(s : ℝ) - t| :=
    fun n => approx_seg (g:=g) (x:=x.val) (y:=y.val) (lt_add_of_pos_right L (by positivity))
  choose c h0 h1 hc using step
  have hlim : ∀ s, ∃ p, Tendsto (fun n => c n s) (hyperfilter ℕ) (𝓝 p) := fun s => by
    have hA : ∀ n : ℕ, c n s ∈ closedBall x (L+1) := by
      intro n
      have H := hc n s 0
      rw [h0,Icc.coe_zero,sub_zero,abs_of_nonneg s.2.1] at H
      exact H.trans ((mul_le_of_le_one_right (by positivity) s.2.2).trans
        (add_le_add_right ((div_le_one (by positivity)).mpr (by simp)) _))
    obtain ⟨p,-,hp⟩ := (compact_ball hk hm x (L+1)).ultrafilter_le_nhds
      ((hyperfilter ℕ).map (fun n => c n s)) (le_principal_iff.mpr (show ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), c n s ∈ closedBall x (L + 1) from Eventually.of_forall hA))
    exact ⟨p,hp⟩
  choose q hq using hlim
  have q0 : q 0 = x := tendsto_nhds_unique (hq 0) (by simp only [h0]; exact tendsto_const_nhds)
  have q1 : q 1 = y := tendsto_nhds_unique (hq 1) (by simp only [h1]; exact tendsto_const_nhds)
  have up : ∀ s t, dist (q s) (q t) ≤ L * |(s : ℝ) - t| := fun s t => by
    have l1 : Tendsto (fun n : ℕ => (L + 1 / ((n : ℝ) + 1)) * |(s : ℝ) - t|)
        (hyperfilter ℕ) (𝓝 ((L + 0) * |(s : ℝ) - t|)) :=
      ((tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).mul_const _).mono_left
        Nat.hyperfilter_le_atTop
    rw [add_zero] at l1
    exact le_of_tendsto_of_tendsto' ((hq s).dist (hq t)) l1 fun n => hc n s t
  have lo : ∀ s t : unitInterval, s ≤ t → |(s : ℝ) - t| * L ≤ dist (q s) (q t) := fun s t hst => by
    have hst' : (s : ℝ) ≤ t := hst
    have a1 : L ≤ dist x (q s) + dist (q s) (q t) + dist (q t) y := dist_triangle4 x (q s) (q t) y
    have a3 := up 0 s
    have a4 := up t 1
    rw [q0,Icc.coe_zero,abs_sub_comm,sub_zero,abs_of_nonneg s.2.1] at a3
    rw [q1,Icc.coe_one,abs_sub_comm,abs_of_nonneg (sub_nonneg.2 t.2.2)] at a4
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.2 hst')]
    linarith only [a1,a3,a4]
  refine ⟨q,q0,q1,fun s t => le_antisymm ((up s t).trans_eq (mul_comm _ _)) ?_⟩
  rcases le_total s t with hst | hst
  · exact lo s t hst
  · rw [dist_comm (q s),abs_sub_comm]
    exact lo t s hst
end OMA.Example
end
noncomputable section
open OMA.S_mo_495278 Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace OMA.Example
open RiemCalc
namespace World
variable (W : World) [hG : IsSmoothMetric W.G]
lemma local_max_ray {q : ℝ → Space} {L : ℝ} (hL : 0 < L)
    (hq : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, dM W.G (q s) (q t) = |s-t| * L)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) {F : Space → ℝ} (hm : IsLocalMax (fun s => F (q s)) t) :
    ∃ c, W.Moving c (1/2) ∧ c (1/2) = q t ∧ IsLocalMax (fun s => F (c s)) (1/2) := by
  obtain ⟨ρ,hρ,key⟩ := normal_segments (q t) W.built.sec
  have ht' : t ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self ht
  have he : ∀ᶠ s in 𝓝 t, s ∈ Icc (0:ℝ) 1 ∧ dM W.G (q s) (q t) < ρ/3 ∧ F (q s) ≤ F (q t) := by
    have he1 : ContinuousAt (fun s => |s-t| * L) t := (continuousAt_id.sub continuousAt_const).abs.mul continuousAt_const
    have he2 : ∀ᶠ s in 𝓝 t, |s-t| * L < ρ/3 := he1.eventually_lt continuousAt_const (by simp; positivity)
    filter_upwards [Icc_mem_nhds ht.1 ht.2,he2,show ∀ᶠ s in 𝓝 t, F (q s) ≤ F (q t) from hm]
      with s hs h1 h2 using ⟨hs,(hq s hs t ht').trans_lt h1,h2⟩
  obtain ⟨r,hr,hr'⟩ := eventually_nhds_iff_ball.mp he
  let a := t-r/2
  let b := t+r/2
  have hab : a < b := by unfold a b; linarith only [hr]
  have hi : ∀ s ∈ Icc a b, s ∈ Icc (0:ℝ) 1 ∧ dM W.G (q s) (q t) < ρ/3 ∧ F (q s) ≤ F (q t) := by
    intro s hs
    apply hr'
    rw [mem_ball,Real.dist_eq,abs_lt]
    unfold a b at hs
    constructor <;> linarith only [hs.1,hs.2,hr]
  obtain ⟨ha,ha',-⟩ := hi a (left_mem_Icc.mpr hab.le)
  obtain ⟨hb,hb',-⟩ := hi b (right_mem_Icc.mpr hab.le)
  obtain ⟨c,-,-,-,hmove,hcomp⟩ := key _ _ ha' hb'
  have hD : dM W.G (q a) (q b) = (b-a)*L := by
    rw [hq _ ha _ hb,abs_sub_comm,abs_of_pos (sub_pos.2 hab)]
  have hne : q a ≠ q b := by
    intro he
    have hh : 0 < dM W.G (q a) (q b) := hD.symm ▸ mul_pos (sub_pos.2 hab) hL
    rw [he,dM,dist_self] at hh
    exact lt_irrefl _ hh
  have hmax : ∀ u ∈ Icc (0:ℝ) 1, c u = q (a + u*(b-a)) ∧ F (c u) ≤ F (q t) := by
    intro u hu
    let s := a + u*(b-a)
    have hs : s ∈ Icc a b := by
      unfold s
      constructor
      · exact le_add_of_nonneg_right (mul_nonneg hu.1 (sub_nonneg.2 hab.le))
      · linarith only [mul_le_of_le_one_left (sub_nonneg.2 hab.le) hu.2]
    obtain ⟨hs',hp,hf⟩ := hi s hs
    have hh := hcomp (q s) (hp.trans (by linarith only [hρ])) u hu
    rw [hq _ hs' _ ha, hq _ hs' _ hb,hD,abs_of_nonneg (sub_nonneg.2 hs.1),abs_sub_comm s b,
      abs_of_nonneg (sub_nonneg.2 hs.2)] at hh
    have hzero : dM W.G (q s) (c u) ^ 2 ≤ 0 := hh.trans_eq (by unfold s; ring)
    have hq' : q s = c u := congrArg RiemSpace.val (dist_eq_zero.mp
      ((pow_eq_zero_iff two_ne_zero).mp (le_antisymm hzero (sq_nonneg _))))
    exact ⟨hq'.symm, hq' ▸ hf⟩
  have hcen := (hmax (1/2) (by constructor <;> norm_num)).1
  rw [show a + 1/2*(b-a) = t by unfold a b; ring] at hcen
  refine ⟨c,hmove hne,hcen,?_⟩
  change ∀ᶠ s in 𝓝 (1/2:ℝ), F (c s) ≤ F (c (1/2))
  rw [hcen]
  filter_upwards [Icc_mem_nhds (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/2 < 1)]
    with u hu using (hmax u hu).2
end World
end OMA.Example
end
noncomputable section
open OMA.S_mo_495278 Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace OMA.Example
open RiemCalc
namespace World
variable (W : World)
def body : Set (RiemSpace W.G) := (RiemSpace.homeomorph (g:=W.G)) ⁻¹' W.K
lemma body_compact : IsCompact W.body := RiemSpace.homeomorph.isCompact_preimage.2 W.compact
lemma body_inter : (interior W.body).Nonempty := by
  obtain ⟨x,hx⟩ := W.inter
  refine ⟨RiemSpace.mk x,?_⟩
  rw [body,← Homeomorph.preimage_interior]
  exact hx
lemma body_front {x : RiemSpace W.G} : x ∈ frontier W.body ↔ x.val ∈ frontier W.K := by
  rw [body,← Homeomorph.preimage_frontier]
  rfl
variable [hG : IsSmoothMetric W.G]
lemma stay {q : ℝ → Space} {L : ℝ} (hL : 0 < L) (hc : Continuous q)
    (hq : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, dM W.G (q s) (q t) = |s-t| * L)
    (h0 : q 0 ∈ W.K) (h1 : q 1 ∈ W.K) : ∀ t ∈ Icc (0:ℝ) 1, q t ∈ W.K := by
  have h2 : ∀ t ∈ Icc (0:ℝ) 1, ‖q t‖ ≤ 2 := by
    obtain ⟨s,hs,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hc.norm.continuousOn
    intro t ht
    refine le_trans (hm ht) ?_
    change ‖q s‖ ≤ 2
    by_contra! he
    have hs0 : s ≠ 0 := by
      rintro rfl
      exact he.not_ge (le_trans h0 (W.rad_bd _).2.le)
    have hs1 : s ≠ 1 := by
      rintro rfl
      exact he.not_ge (le_trans h1 (W.rad_bd _).2.le)
    have hi : s ∈ Ioo (0:ℝ) 1 := ⟨hs.1.lt_of_ne hs0.symm,hs.2.lt_of_ne hs1⟩
    obtain ⟨c,hc',-,hm'⟩ := W.local_max_ray hL hq hi (F:=fun x => ‖x‖)
      (hm.isLocalMax (Icc_mem_nhds hi.1 hi.2))
    exact W.no_radius_max hc' hm'
  let S := Icc (0:ℝ) 1 ∩ {s | 1/2 ≤ ‖q s‖}
  let F := fun x => W.ψ x - W.b x
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_le continuous_const hc.norm)
  have hne : ∀ t ∈ S, q t ≠ 0 := fun t ht => norm_pos_iff.1 ((by norm_num : (0:ℝ) < 1/2).trans_le ht.2)
  have hcf : ContinuousOn (fun s => F (q s)) S := by
    intro s hs
    have hx := hne s hs
    have hb : ContinuousAt W.b (q s) :=
      (W.a.fone W.he hx).continuousAt.add (continuousAt_id.norm.log (norm_ne_zero_iff.2 hx)).neg
    exact ((W.psi_smooth.continuous.continuousAt.sub hb).comp hc.continuousAt).continuousWithinAt
  intro t ht
  by_contra hn
  have ht1 : t ∈ S := ⟨ht,(not_le.mp (mt (W.small_mem (x:=q t)) hn)).le⟩
  obtain ⟨s,hs,hm⟩ := hS.exists_isMaxOn ⟨t,ht1⟩ hcf
  have hp : 0 < F (q s) := (sub_pos.2 (not_le.mp (mt (W.mem_iff (hne t ht1)).mpr hn))).trans_le (hm ht1)
  have hsK : q s ∉ W.K := fun h => hp.not_ge (sub_nonpos.2 ((W.mem_iff (hne s hs)).mp h))
  have hs0 : 0 < s := hs.1.1.lt_of_ne (by rintro rfl; exact hsK h0)
  have hs1 : s < 1 := hs.1.2.lt_of_ne (by rintro rfl; exact hsK h1)
  have hsr : 1/2 < ‖q s‖ := lt_of_not_ge (mt (W.small_mem (x:=q s)) hsK)
  have hns : S ∈ 𝓝 s := inter_mem (Icc_mem_nhds hs0 hs1)
    (hc.norm.continuousAt.eventually (le_mem_nhds hsr))
  obtain ⟨c,hc',he,hm'⟩ := W.local_max_ray hL hq ⟨hs0,hs1⟩ (F:=F) (hm.isLocalMax hns)
  exact W.no_bend_max hc' (by rw [he];exact hsr.le) (by rw [he];exact h2 _ hs.1) hm'
lemma convex : GeodesicallyConvex dist W.body := by
  intro x hx y hy
  obtain ⟨c,hc⟩ := global_segment W.built.lower x y
  refine ⟨c,hc,?_⟩
  by_cases h : x = y
  · intro t
    have he : c t = x := dist_eq_zero.mp (by
      have h0 := hc.2.2 t 0
      rw [hc.1,← h,dist_self,mul_zero] at h0
      exact h0)
    exact he ▸ hx
  have hcc : Continuous c := by
    refine LipschitzWith.continuous (K:=(dist x y).toNNReal) (LipschitzWith.of_dist_le_mul fun s t => ?_)
    rw [hc.2.2,Real.coe_toNNReal _ dist_nonneg,mul_comm]
    exact le_rfl
  let q := fun t => (c (projIcc (0:ℝ) 1 zero_le_one t)).val
  have hq : Continuous q := (RiemSpace.homeomorph (g:=W.G)).continuous.comp (hcc.comp continuous_projIcc)
  have h0 : q 0 = x.val := by
    have he : projIcc (0:ℝ) 1 zero_le_one 0 = 0 := by ext; simp
    simp only [q,he,hc.1]
  have h1 : q 1 = y.val := by
    have he : projIcc (0:ℝ) 1 zero_le_one 1 = 1 := by ext; simp
    simp only [q,he,hc.2.1]
  have hd : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, dM W.G (q s) (q t) = |s-t| * dist x y := by
    intro s hs t ht
    simp only [q,projIcc_of_mem zero_le_one hs,projIcc_of_mem zero_le_one ht]
    exact hc.2.2 _ _
  intro t
  have ht := W.stay (dist_pos.mpr h) hq hd (by rw [h0];exact hx) (by rw [h1];exact hy) t t.2
  simp only [q,projIcc_of_mem zero_le_one t.2] at ht
  exact ht
end World
end OMA.Example
end
noncomputable section
open OMA.S_mo_495278 Set Metric Filter Topology Manifold Bundle
open scoped ContDiff RealInnerProductSpace Manifold Bundle
namespace OMA.Example
open RiemSpace
namespace World
variable (W : World)
def frHomeo : ↥(frontier W.body) ≃ₜ ↥(frontier W.K) where
  toFun x := ⟨x.1.val,W.body_front.mp x.2⟩
  invFun y := ⟨RiemSpace.mk y.1,W.body_front.mpr y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (RiemSpace.homeomorph.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (RiemSpace.homeomorph.symm.continuous.comp continuous_subtype_val).subtype_mk _
lemma body_surface : IsCOneSurface (frontier W.body) := by
  obtain ⟨hCh,hM1,hEmb⟩ := W.surface
  let _ := hCh
  let _ : IsManifold (𝓘(ℝ, Plane)) 1 ↥(frontier W.K) := hM1
  let e := W.frHomeo
  let H := (RiemSpace.homeomorph (g:=W.G))
  let hChU : ChartedSpace Plane ↥(frontier W.body) := chartedSpaceOfHomeomorph e
  refine ⟨hChU, ?_⟩
  refine ⟨isManifold_chartedSpaceOfHomeomorph e, ?_, Topology.IsEmbedding.subtypeVal⟩
  obtain ⟨F, _, _, hImm⟩ := hEmb.isImmersion
  refine ⟨F, inferInstance, inferInstance, fun x => ?_⟩
  obtain ⟨φ, ψ, hxφ, hyψ, hφ, hψ, hmap, ⟨equiv, hEqOn⟩⟩ := hImm (e x)
  have hφU : e.transOpenPartialHomeomorph φ ∈
      (contDiffGroupoid 1 (𝓘(ℝ, Plane))).maximalAtlas ↥(frontier W.body) :=
    mem_maximalAtlas_chartedSpaceOfHomeomorph e hφ
  have hψU : H.transOpenPartialHomeomorph ψ ∈
      (contDiffGroupoid 1 (𝓘(ℝ, Space))).maximalAtlas (RiemSpace W.G) := by
    intro c hc
    have hceq : c = H.toOpenPartialHomeomorph := hc
    have h2 : H.toOpenPartialHomeomorph = H.transOpenPartialHomeomorph (chartAt Space (0:Space)) := by
      rw [show chartAt Space (0:Space) = OpenPartialHomeomorph.refl Space from rfl]
      ext z <;> first | rfl | simp [Homeomorph.transOpenPartialHomeomorph, Homeomorph.toOpenPartialHomeomorph]
    rw [hceq,h2]
    constructor
    · rw [transOpenPartialHomeomorph_symm_trans]
      exact (hψ _ (chart_mem_atlas Space (0:Space))).1
    · rw [transOpenPartialHomeomorph_symm_trans]
      exact (hψ _ (chart_mem_atlas Space (0:Space))).2
  refine ⟨e.transOpenPartialHomeomorph φ, H.transOpenPartialHomeomorph ψ,
    ?_, ?_, hφU, hψU, ?_, ⟨equiv, ?_⟩⟩
  · simpa [Homeomorph.transOpenPartialHomeomorph] using hxφ
  · exact hyψ
  · intro z hz
    simp only [Homeomorph.transOpenPartialHomeomorph, Set.mem_preimage] at hz ⊢
    exact hmap hz
  · intro u hu
    have hu' : u ∈ (φ.extend (𝓘(ℝ, Plane))).target := by
      simpa [Homeomorph.transOpenPartialHomeomorph, OpenPartialHomeomorph.extend_target] using hu
    have hstep := hEqOn hu'
    change ψ ((φ.symm u : ↥(frontier W.K)) : Space) = equiv (u, 0)
    simpa [OpenPartialHomeomorph.extend] using hstep
end World
end OMA.Example
end
noncomputable section
open OMA.S_mo_495278 Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace OMA.Example
open RiemCalc
section Sec
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {α : Type} {l : Filter α} {x v : α → Space} {p u : Space}
    {g : Space → Space →L[ℝ] Space →L[ℝ] ℝ} [hg : IsSmoothMetric g]
lemma secant_aux {f : Space × Space → V} {L : Space × Space →L[ℝ] V}
    (hd : HasStrictFDerivAt f L (p,0))
    (hx : Tendsto x l (𝓝 p)) (hv : Tendsto v l (𝓝 0))
    (hu : Tendsto (fun i => ‖v i‖⁻¹ • v i) l (𝓝 u)) :
    Tendsto (fun i => ‖v i‖⁻¹ • (f (x i,v i) - f (x i,0))) l (𝓝 (L (0,u))) := by
  have hpair : Tendsto (fun i => ((x i,v i),(x i,(0:Space)))) l (𝓝 ((p,0),(p,0))) :=
    (hx.prodMk_nhds hv).prodMk_nhds (hx.prodMk_nhds tendsto_const_nhds)
  have h1 := (hd.isLittleO.comp_tendsto hpair).norm_right.tendsto_inv_smul_nhds_zero
  have h2 := L.continuous.continuousAt.tendsto.comp (tendsto_const_nhds (x:=(0:Space)) |>.prodMk_nhds hu)
  have h3 := h1.add h2
  simp only [Function.comp_apply, Prod.mk_sub_mk,sub_self,sub_zero,Prod.norm_def,norm_zero,
    max_eq_right (norm_nonneg _),zero_add,smul_sub] at h3
  refine h3.congr' (Eventually.of_forall fun i => ?_)
  have he : (0,‖v i‖⁻¹ • v i) = ‖v i‖⁻¹ • ((0:Space),v i) := by simp
  rw [he,map_smul,sub_add_cancel,← smul_sub]
lemma secant {f : Space → V} (hf : ContDiffAt ℝ 1 f p)
    (hp : geoExp g p p 0 = p)
    (hx : Tendsto x l (𝓝 p)) (hv : Tendsto v l (𝓝 0))
    (hu : Tendsto (fun i => ‖v i‖⁻¹ • v i) l (𝓝 u)) :
    Tendsto (fun i => ‖v i‖⁻¹ • (f (geoExp g p (x i) (v i)) - f (geoExp g p (x i) 0))) l
      (𝓝 (fderiv ℝ f p u)) := by
  let X := fun z : Space × Space => geoExp g p z.1 z.2
  have hX : ContDiffAt ℝ 1 X (p,0) := (contDiffAt_geoExp (g:=g) p).of_le (WithTop.coe_le_coe.mpr le_top)
  have hd : HasFDerivAt X ((ContinuousLinearMap.snd ℝ Space Space).comp geoPairLin.toContinuousLinearMap) (p,0) :=
    (hasFDerivAt_geoPair_zero (g:=g) p).snd
  have hs := hX.hasStrictFDerivAt' hd one_ne_zero
  have hff : HasStrictFDerivAt f (fderiv ℝ f p) (X (p,0)) := by
    change HasStrictFDerivAt f _ (geoExp g p p 0)
    rw [hp]
    exact hf.hasStrictFDerivAt one_ne_zero
  have h := secant_aux (hff.comp _ hs) hx hv hu
  have he : (ContinuousLinearMap.snd ℝ Space Space) (geoPairLin (0,u)) = u := zero_add _
  simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,he,Function.comp_apply,X] using h
end Sec
section Limits
variable {α : Type} {p : Space} {x y : α → Space}
    {g : Space → Space →L[ℝ] Space →L[ℝ] ℝ} [hg : IsSmoothMetric g]
lemma length_limit {l : Filter α} {v : α → Space} {u : Space}
    (hx : Tendsto x l (𝓝 p)) (hu : Tendsto (fun i => ‖v i‖⁻¹ • v i) l (𝓝 u))
    (he : ∀ᶠ i in l, dM g (x i) (y i) = √(g (x i) (v i) (v i))) :
    Tendsto (fun i => ‖v i‖⁻¹ * dM g (x i) (y i)) l (𝓝 (√(g p u u))) := by
  have hc : Continuous (fun z : Space × Space => g z.1 z.2 z.2) :=
    ((hg.smooth.continuous.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  have h := hc.continuousAt.tendsto.comp (hx.prodMk_nhds hu)
  refine h.sqrt.congr' ?_
  filter_upwards [he] with i hi
  simp only [Function.comp_apply,hi,map_smul,smul_apply,smul_eq_mul]
  rw [← mul_assoc,← sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
lemma normalized_limit (g : Space → Space →L[ℝ] Space →L[ℝ] ℝ) [IsSmoothMetric g] {l : Ultrafilter α}
    (hx : Tendsto x l (𝓝 p)) (hy : Tendsto y l (𝓝 p))
    (hne : ∀ᶠ i in l, x i ≠ y i) :
    ∃ u : Space, u ≠ 0 ∧ ∃ a : α → ℝ, (∀ᶠ i in l, 0 < a i) ∧
      Tendsto (fun i => a i * dM g (x i) (y i)) l (𝓝 (√(g p u u))) ∧
      ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : Space → V),
        ContDiffAt ℝ 1 f p → Tendsto (fun i => a i • (f (y i) - f (x i))) l (𝓝 (fderiv ℝ f p u)) := by
  obtain ⟨r,δ,ρ,hρ,h,hd⟩ := exists_dist (g:=g) p
  have hn : ∀ᶠ z in 𝓝 p, dM g z p < ρ := by
    have h1 : Continuous (fun z => dM g z p) :=
      (RiemSpace.homeomorph (g:=g)).symm.continuous.dist continuous_const
    exact h1.continuousAt.eventually (gt_mem_nhds ((dist_self _).trans_lt hρ))
  have hp := (hd _ hn.self_of_nhds).1
  let v := fun i => geoLog g p (x i) (y i)
  have hv : Tendsto v l (𝓝 0) := by
    rw [← h.l0 p hp]
    exact (h.lcd p hp p hp).continuousAt.tendsto.comp (hx.prodMk_nhds hy)
  have he : ∀ᶠ i in l, dM g (x i) (y i) = √(g (x i) (v i) (v i)) ∧
      geoExp g p (x i) (v i) = y i ∧ geoExp g p (x i) 0 = x i ∧ v i ≠ 0 := by
    filter_upwards [hx.eventually hn,hy.eventually hn,hne] with i hi hj hne'
    have h1 : geoExp g p (x i) (v i) = y i := h.inv _ (hd _ hi).1 _ (hd _ hj).1
    have h0 := h.h0 _ (h.sub (hd _ hi).1)
    exact ⟨(hd _ hi).2 _ hj,h1,h0,fun hz => hne' (h0.symm.trans ((congrArg _ hz.symm).trans h1))⟩
  let U := fun i => ‖v i‖⁻¹ • v i
  have hs : ∀ᶠ i in l, U i ∈ sphere (0:Space) 1 := by
    filter_upwards [he] with i hi
    simp [U,norm_smul,hi.2.2.2]
  obtain ⟨u,hu,hU⟩ := (isCompact_sphere (0:Space) 1).ultrafilter_le_nhds (l.map U)
    (le_principal_iff.mpr hs)
  have hU' : Tendsto U l (𝓝 u) := hU
  have h0 := h.h0 _ (h.sub hp)
  refine ⟨u,by rintro rfl;simp at hu,fun i => ‖v i‖⁻¹,
    he.mono fun i hi => inv_pos.mpr (norm_pos_iff.mpr hi.2.2.2),
    length_limit hx hU' (he.mono fun _ hi => hi.1),?_⟩
  intro V _ _ f hf
  refine (secant hf h0 hx hv hU').congr' ?_
  filter_upwards [he] with i hi
  rw [hi.2.1,hi.2.2.1]
end Limits
end OMA.Example
end
noncomputable section
open OMA.S_mo_495278 Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace OMA.Example
open RiemCalc
namespace World
variable (W : World) [hG : IsSmoothMetric W.G]
def closeAt (C : ℝ) (x y : Space) : Prop :=
  dist (W.Y x) (W.Y y) ≤ C * dM W.G x y ∧ dM W.G x y ≤ C * dist (W.Y x) (W.Y y)
lemma distortion_along {α : Type} {l : Ultrafilter α} {x y : α → Space} {p : Space}
    (hp : p ∈ frontier W.K) (hp' : W.Y p ≠ 0)
    (hx : Tendsto x l (𝓝 p)) (hy : Tendsto y l (𝓝 p)) (hne : ∀ᶠ i in l, x i ≠ y i)
    (hfr : ∀ᶠ i in l, x i ∈ frontier W.K ∧ y i ∈ frontier W.K)
    {C : ℝ} (hC : 1 < C) : ∀ᶠ i in l, W.closeAt C (x i) (y i) := by
  have hp0 := W.fr_ne hp
  obtain ⟨u,hu,a,ha,hd,hlim⟩ := normalized_limit W.G hx hy hne
  have h1 : fderiv ℝ W.level p u = 0 := by
    refine tendsto_nhds_unique (hlim W.level (W.level_cd hp0)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hfr] with i hi
    simp [W.level_zero.mp hi.1,W.level_zero.mp hi.2]
  have hY : ContDiffAt ℝ 1 W.Y p :=
    (pslice (f:=W.a.Y) (W.a.reg (p:=(W.e,p)) ⟨W.he,hp0⟩ hp').1).of_le (WithTop.coe_le_coe.mpr le_top)
  have hlen := W.tangent_id hp hp' h1
  have h2 : ‖fderiv ℝ W.Y p u‖ = √(W.G p u u) := by
    rw [← hlen,Real.sqrt_sq (norm_nonneg _)]
  have h3 : Tendsto (fun i => a i * dist (W.Y (x i)) (W.Y (y i))) l (𝓝 (√(W.G p u u))) := by
    rw [← h2]
    refine (hlim W.Y hY).norm.congr' ?_
    filter_upwards [ha] with i hi
    rw [norm_smul,Real.norm_of_nonneg hi.le,dist_comm,dist_eq_norm]
  have hs : √(W.G p u u) < C * √(W.G p u u) := lt_mul_of_one_lt_left (Real.sqrt_pos.mpr (hG.pos p u hu)) hC
  filter_upwards [ha,h3.eventually_lt (hd.const_mul C) hs,hd.eventually_lt (h3.const_mul C) hs]
    with i hi h4 h5
  unfold closeAt
  rw [mul_left_comm C] at h4 h5
  exact ⟨(le_of_mul_le_mul_left h4.le hi),(le_of_mul_le_mul_left h5.le hi)⟩
lemma distortion {p : Space} (hp : p ∈ frontier W.K) (hp' : W.Y p ≠ 0)
    {C : ℝ} (hC : 1 < C) :
    ∃ U ∈ 𝓝 p, ∀ x ∈ U, ∀ y ∈ U, x ∈ frontier W.K → y ∈ frontier W.K → W.closeAt C x y := by
  let P := fun z : Space × Space => z.1 ∈ frontier W.K → z.2 ∈ frontier W.K → W.closeAt C z.1 z.2
  have h : ∀ᶠ z in 𝓝 (p,p), P z := by
    by_contra he
    let L := 𝓝 (p,p) ⊓ 𝓟 {z | ¬ P z}
    have hL : NeBot L := frequently_iff_neBot.mp (not_eventually.mp he)
    let l := Ultrafilter.of L
    have hlo : (l : Filter (Space × Space)) ≤ 𝓝 (p,p) := (Ultrafilter.of_le L).trans inf_le_left
    have hx : Tendsto (fun z : Space × Space => z.1) (l : Filter (Space × Space)) (𝓝 p) := continuousAt_fst.tendsto.mono_left hlo
    have hy : Tendsto (fun z : Space × Space => z.2) (l : Filter (Space × Space)) (𝓝 p) := continuousAt_snd.tendsto.mono_left hlo
    have he' : ∀ᶠ z : Space × Space in l, ¬ P z := le_principal_iff.mp ((Ultrafilter.of_le L).trans inf_le_right)
    have hn : ∀ᶠ z : Space × Space in l, z.1 ≠ z.2 := by
      filter_upwards [he'] with z hz h
      exact hz fun _ _ => by simp [closeAt,h,dM]
    have hfr : ∀ᶠ z : Space × Space in l, z.1 ∈ frontier W.K ∧ z.2 ∈ frontier W.K := by
      filter_upwards [he'] with z hz
      unfold P at hz
      push Not at hz
      exact ⟨hz.1,hz.2.1⟩
    obtain ⟨z,hbad,hfr',hclose⟩ := (he'.and (hfr.and (W.distortion_along (l:=l) hp hp' hx hy hn hfr hC))).exists
    exact hbad fun _ _ => hclose
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp h
  exact ⟨U ∩ V,inter_mem hU hV,fun x hx y hy => hUV (a:=(x,y)) ⟨hx.1,hy.2⟩⟩
end World
end OMA.Example
end
noncomputable section
open OMA.S_mo_495278 Set Metric Filter Topology
open scoped ContDiff RealInnerProductSpace NNReal
namespace OMA.Example
open RiemCalc CB
namespace World
variable (W : World)
lemma bijY : BijOn W.Y (frontier W.K) (frontier K') := by
  refine ⟨fun _ hx => W.a.Ymem W.he (W.fr_ne hx),?_,?_⟩
  · intro x hx y hy h
    have hx0 := W.fr_ne hx
    have hy0 := W.fr_ne hy
    have hx' := inv_pos.mpr (norm_pos_iff.mpr hx0)
    have hy' := inv_pos.mpr (norm_pos_iff.mpr hy0)
    have he : ‖x‖⁻¹ • x = ‖y‖⁻¹ • y := W.a.Yinj W.he (by simp [norm_smul,hx0])
      (by simp [norm_smul,hy0]) (by rw [W.a.Yscale hx' _ hx0,W.a.Yscale hy' _ hy0]; exact h)
    have hn : ‖x‖ = ‖y‖ := by
      have h1 := congrArg W.rad he
      rw [W.rad_scale hx',W.rad_scale hy'] at h1
      exact (W.fr.mp hx).trans (h1.trans (W.fr.mp hy).symm)
    rw [hn] at he
    exact (smul_right_injective _ hy'.ne') he
  · intro y hy
    obtain ⟨x,hx,he⟩ := W.a.Yonto W.he hy
    have hp := W.rad_pos x
    have ht : 0 < W.rad x / ‖x‖ := div_pos hp (norm_pos_iff.2 hx)
    refine ⟨(W.rad x / ‖x‖) • x, W.fr.mpr ?_,(W.a.Yscale ht W.e hx).trans he⟩
    rw [W.rad_scale ht,norm_smul,Real.norm_of_nonneg ht.le,div_mul_cancel₀ _ (norm_ne_zero_iff.2 hx)]
def realize : ↥(frontier W.body) ≃ₜ ↥(frontier K') := by
  let f : ↥(frontier W.K) → ↥(frontier K') := fun x => ⟨W.Y x,W.bijY.1 x.2⟩
  have h : Function.Bijective f := by
    refine ⟨fun x y h => Subtype.ext (W.bijY.2.1 x.2 y.2 (congrArg Subtype.val h)),fun y => ?_⟩
    obtain ⟨x,hx,he⟩ := W.bijY.2.2 y.2
    exact ⟨⟨x,hx⟩, Subtype.ext he⟩
  have hc : Continuous f := by
    refine Continuous.subtype_mk (f:=fun x : ↥(frontier W.K) => W.Y x) ?_ _
    exact continuous_iff_continuousAt.mpr fun x =>
      (W.a.Ycont W.he (W.fr_ne x.2)).comp continuousAt_subtype_val
  letI : CompactSpace ↥(frontier W.K) := isCompact_iff_compactSpace.mp
    (W.compact.of_isClosed_subset isClosed_frontier W.closed.frontier_subset)
  exact W.frHomeo.trans (Continuous.homeoOfEquivCompactToT2 (f:=Equiv.ofBijective f h) hc)
lemma realize_apply (x : ↥(frontier W.body)) : (W.realize x).val = W.Y x.val.val := rfl
variable [hG : IsSmoothMetric W.G]
lemma lip_pair (q : ↥(frontier W.body)) (hq : (W.realize q).val ≠ 0) {C : ℝ≥0} (hC : 1 < C) :
    ∃ U ∈ 𝓝 q, ∀ x ∈ U, ∀ y ∈ U, dist (W.realize x).val (W.realize y).val ≤ C * dist x.val y.val ∧
      dist x.val y.val ≤ C * dist (W.realize x).val (W.realize y).val := by
  obtain ⟨U,hU,he⟩ := W.distortion (W.body_front.mp q.2) hq (C:=(C:ℝ)) (by exact_mod_cast hC)
  have hc : Continuous (fun x : ↥(frontier W.body) => x.val.val) :=
    (RiemSpace.homeomorph (g:=W.G)).continuous.comp continuous_subtype_val
  exact ⟨_,hc.continuousAt.preimage_mem_nhds hU,fun x hx y hy =>
    he _ hx _ hy (W.body_front.mp x.2) (W.body_front.mp y.2)⟩
lemma isometry (x y : ↥(frontier W.body)) :
    surfaceEDist (frontier K') (W.realize x) (W.realize y) = surfaceEDist (frontier W.body) x y := by
  let z : ↥(frontier K') := ⟨0,zero_mem_frontier_K'⟩
  let p := W.realize.symm z
  have hp : W.realize p = z := W.realize.apply_symm_apply z
  refine SurfaceIso.surfaceEDist_eq_of_local_isometry_off_point W.realize p ?_ ?_ x y
  · intro q hq C hC
    obtain ⟨U,hU,h⟩ := W.lip_pair q (fun hz => hq (W.realize.injective
      ((show W.realize q = z from Subtype.ext hz).trans hp.symm))) hC
    exact ⟨U,hU,LipschitzOnWith.of_dist_le_mul fun a ha b hb => (h a ha b hb).1⟩
  · intro q hq C hC
    have hne : (W.realize (W.realize.symm q)).val ≠ 0 := by
      rw [W.realize.apply_symm_apply]
      exact fun hz => hq ((show q = z from Subtype.ext hz).trans hp.symm)
    obtain ⟨U,hU,h⟩ := W.lip_pair _ hne hC
    refine ⟨_,W.realize.symm.continuous.continuousAt.preimage_mem_nhds hU,LipschitzOnWith.of_dist_le_mul ?_⟩
    intro a ha b hb
    have h1 := (h (W.realize.symm a) ha (W.realize.symm b) hb).2
    rw [W.realize.apply_symm_apply,W.realize.apply_symm_apply] at h1
    exact h1
end World
end OMA.Example
end
open OMA.S_mo_495278 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495278.main) := by
  obtain ⟨W⟩ := OMA.Example.World.make
  letI : OMA.IsSmoothMetric W.G := W.built.metric
  have hcat : LocallyCATZero (OMA.RiemSpace W.G) := OMA.locallyCATZero_of_nonpos_sec W.built.sec
  apply OMA.disproof_of_pair
  obtain ⟨M,m,c,i,rb,cd,ri,K,e,hcat',hc,hi,hco,hs,he⟩ :=
    OMA.RiemSpace.ulift_transfer hcat W.body_compact W.body_inter W.convex W.body_surface
  refine ⟨M,m,c,i,rb,cd,ri,K,OMA.CB.K',0,OMA.CB.suppA,OMA.CB.suppB,e.trans W.realize.toEquiv,
    hcat',hc,hi,hco,hs,OMA.CB.K'_isCompact,OMA.CB.K'_interior_nonempty,OMA.CB.K'_convex,
    OMA.CB.zero_mem_frontier_K',OMA.CB.supp_linearIndependent,?_,?_,?_⟩
  · intro x hx
    simpa only [inner_zero_right] using OMA.CB.suppA_le hx
  · intro x hx
    simpa only [inner_zero_right] using OMA.CB.suppB_le hx
  · intro x y
    exact (W.isometry (e x) (e y)).trans (he x y).symm
