import OMAReductions.R_mo_78026_R3_H1_R1
/- Apache-2.0. Adapted from mo-78026.R1 (laurilehtinen), mo-78026.R2, openai/math and sphere-eversion.
See mo-78026.R3 for the full attribution and shallow-tree reorganization. -/

noncomputable section
namespace OAI
section
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology
universe u
namespace SR
namespace zfg
variable {P E:Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
public def zkO (F:P × ℝ→ E) (z:P × ℝ):P→L[ℝ] E:=
  (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ P ℝ)
omit [FiniteDimensional ℝ P] [CompleteSpace E] in
lemma zy6 {F:P × ℝ→ E} (hF:ContDiff ℝ ∞ F):
    ContDiff ℝ ∞ (zkO F):=
  (hF.fderiv_right (m:= ∞) (by simp)).clm_comp contDiff_const
omit [FiniteDimensional ℝ P] [CompleteSpace E] in
lemma zM1 {F:P × ℝ→ E} (hF:ContDiff ℝ ∞ F) (p:P) (t:ℝ):
    HasFDerivAt (fun q=>F (q,t)) (zkO F (p,t)) p:=by
  have hi:HasFDerivAt (fun q:P=>(q,t)) (ContinuousLinearMap.inl ℝ P ℝ) p:=by
    simpa only [ContinuousLinearMap.inl_apply,Prod.mk_add_mk,add_zero,zero_add] using
      ((ContinuousLinearMap.inl ℝ P ℝ).hasFDerivAt (x:=p)).add_const (0,t)
  exact (hF.differentiable (by simp) (p,t)).hasFDerivAt.comp p hi
omit [CompleteSpace E] in
lemma zzQ {F:P × ℝ→ E} (hF:ContDiff ℝ ∞ F)
    (a b:ℝ) (p₀:P):
    HasFDerivAt (fun p=> ∫ t in a..b,F (p,t))
      (∫ t in a..b,zkO F (p₀,t)) p₀:=by
  have hDs:=zy6 hF
  have hK:IsCompact (closedBall p₀ 1 ×ˢ uIcc a b):=
    (isCompact_closedBall p₀ 1).prod isCompact_uIcc
  obtain ⟨C,hC⟩:=hK.exists_bound_of_continuousOn hDs.continuous.continuousOn
  have hcF (p:P):Continuous (fun t=>F (p,t)):=
    hF.continuous.comp (continuous_const.prodMk continuous_id)
  have hcD (p:P):Continuous (fun t=>zkO F (p,t)):=
    hDs.continuous.comp (continuous_const.prodMk continuous_id)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (s:=ball p₀ 1) (bound:=fun _=>C) (ball_mem_nhds p₀ zero_lt_one)
  · exact Eventually.of_forall (fun p=>(hcF p).aestronglyMeasurable)
  · exact (hcF p₀).intervalIntegrable a b
  · exact (hcD p₀).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    intro p hp
    exact hC (p,t) ⟨ball_subset_closedBall hp,uIoc_subset_uIcc ht⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall (fun t p _=>zM1 hF p t)
lemma Zq7 (a b:ℝ) (n:ℕ):
    ∀ (E:Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (F:P × ℝ→ E),ContDiff ℝ ∞ F→
      ContDiff ℝ n (fun p=> ∫ t in a..b,F (p,t)):=by
  induction n with
  | zero=>
    intro E _ _ _ F hF
    apply contDiff_zero.mpr
    exact (show Differentiable ℝ (fun p=> ∫ t in a..b,F (p,t)) from
      fun p=>(zzQ hF a b p).differentiableAt).continuous
  | succ n ih=>
    intro E _ _ _ F hF
    apply contDiff_succ_iff_hasFDerivAt.mpr
    exact ⟨fun p=> ∫ t in a..b,zkO F (p,t),
      ih (P→L[ℝ] E) (zkO F) (zy6 hF),
      fun p=>zzQ hF a b p⟩
lemma zoL {F:P × ℝ→ E} (hF:ContDiff ℝ ∞ F) (a b:ℝ):
    ContDiff ℝ ∞ (fun p=> ∫ t in a..b,F (p,t)):=by
  apply contDiff_infty.mpr
  intro n
  exact Zq7 a b n E F hF
end zfg
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace zcR
lemma zOL {E H:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {f:E→ H} {p:E}
    (hf:ContDiffAt ℝ ∞ f p) (v w:E):
    fderiv ℝ (fun q=>fderiv ℝ f q w) p v=fderiv ℝ (fderiv ℝ f) p v w:=by
  rw [fderiv_clm_apply ((hf.fderiv_right (m:= ∞) (by simp)).differentiableAt (by simp))
    (differentiableAt_const w)]
  simp
lemma zGD {E H Z:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f:E→ H} {g:H→ Z} {U:Set H} (hf:ContDiff ℝ ∞ f)
    (hU:IsOpen U) (hg:ContDiffOn ℝ ∞ g U) {p:E} (hp:f p∈ U) (v w:E):
    fderiv ℝ (fderiv ℝ (g ∘ f)) p v w=
      fderiv ℝ (fderiv ℝ g) (f p) (fderiv ℝ f p v) (fderiv ℝ f p w) +
      fderiv ℝ g (f p) (fderiv ℝ (fderiv ℝ f) p v w):=by
  have hgp:=hg.contDiffAt (hU.mem_nhds hp)
  have hDg:=hgp.fderiv_right (m:= ∞) (by simp)
  have hD1:=(hDg.differentiableAt (by simp)).hasFDerivAt.comp p
    (hf.differentiable (by simp) p).hasFDerivAt
  have hD2:=(((hf.fderiv_right (m:= ∞) (by simp)).clm_apply
    (show ContDiff ℝ ∞ (fun _:E=>w) from contDiff_const)).differentiable (by simp) p).hasFDerivAt
  have hd:=hD1.clm_apply hD2
  have he:(fun q=>fderiv ℝ g (f q) (fderiv ℝ f q w))=ᶠ[𝓝 p]
      (fun q=>fderiv ℝ (g ∘ f) q w):=by
    filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hp)] with q hq
    rw [fderiv_comp q ((hg.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp))
      (hf.differentiable (by simp) q)]
    rfl
  have hev:=congrArg (fun L:E→L[ℝ] Z=>L v) (he.fderiv_eq.symm.trans hd.fderiv)
  rw [zOL (hgp.comp p hf.contDiffAt)] at hev
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    Function.comp_apply] at hev
  rw [zOL hf.contDiffAt] at hev
  simpa only [add_comm] using hev
end zcR
end SR
end
section
open Set Filter MeasureTheory Matrix
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma zD8 (v:ℝ→ (Fin 3→ ℝ))
    (hv:ContDiff ℝ ∞ v):
    ∃ a:Fin 3→ ℝ,∀ t r:ℝ,r • v t≠ a:=by
  let E:=EuclideanSpace.equiv (Fin 3) ℝ
  let f:Base→ PT 3:=fun x=>E.symm (x 0 • v (x 1))
  have hf:ContDiff ℝ ∞ f:=
    E.symm.contDiff.comp ((contDiff_apply ℝ ℝ 0).smul (hv.comp (contDiff_apply ℝ ℝ 1)))
  have hn:volume (range f)=0:=zD3 f hf
  have hae: ∀ᵐ x ∂volume,x ∉ range f:=by
    simp only [ae_iff,not_not]
    exact hn
  obtain ⟨a,_,ha⟩:=(Measure.dense_of_ae hae).inter_open_nonempty
    univ isOpen_univ Set.univ_nonempty
  refine ⟨E a,?_⟩
  intro t r heq
  apply ha
  refine ⟨![r,t],?_⟩
  change E.symm (r • v t)=a
  rw [heq,E.symm_apply_apply]
lemma zVl {v a:Fin 3→ ℝ}
    (hv:v≠ 0) (ha: ∀ r:ℝ,r • v≠ a):LinearIndependent ℝ ![v,a]:=
  (LinearIndependent.pair_iff' hv).mpr ha
lemma zDM {v a:Fin 3→ ℝ}
    (hv:v≠ 0) (ha: ∀ r:ℝ,r • v≠ a):v ⨯₃ a≠ 0:=
  crossProduct_ne_zero_iff_linearIndependent.mpr (zVl hv ha)
end FS
end SR
end
section
open Set Matrix
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
public def zfW (v a:Fin 3→ ℝ):(Base × ℝ)→L[ℝ] (Fin 3→ ℝ):=
  (ContinuousLinearMap.snd ℝ Base ℝ).smulRight v +
    ((ContinuousLinearMap.proj (0:Fin 2)).comp (ContinuousLinearMap.fst ℝ Base ℝ)).smulRight a +
    ((ContinuousLinearMap.proj (1:Fin 2)).comp (ContinuousLinearMap.fst ℝ Base ℝ)).smulRight (v ⨯₃ a)
lemma zDK (v a:Fin 3→ ℝ) (z:Base × ℝ):
    zfW v a z=z.2 • v+z.1 0 • a+z.1 1 • (v ⨯₃ a):=rfl
lemma zKg {v a:Fin 3→ ℝ}
    (hv:v≠ 0) (ha: ∀ r:ℝ,r • v≠ a):
    Function.Bijective (zfW v a):=by
  have hli:=zVl hv ha
  have hw:=zDM hv ha
  have hwv:(v ⨯₃ a) ⬝ᵥ v=0:=by rw [dotProduct_comm]; exact dot_self_cross v a
  have hwa:(v ⨯₃ a) ⬝ᵥ a=0:=by rw [dotProduct_comm]; exact dot_cross_self v a
  have hww:(v ⨯₃ a) ⬝ᵥ (v ⨯₃ a)≠ 0:=(dotProduct_self_eq_zero).not.mpr hw
  have hz: ∀ z:Base × ℝ,zfW v a z=0→ z=0:=by
    intro z h
    have hd:=congrArg (fun w=>(v ⨯₃ a) ⬝ᵥ w) h
    rw [zDK] at hd
    simp only [dotProduct_add,dotProduct_smul,hwv,hwa,smul_eq_mul,mul_zero,zero_add,dotProduct_zero] at hd
    have hz1:z.1 1=0:=(mul_eq_zero.mp hd).resolve_right hww
    have hsum:z.2 • v+z.1 0 • a=0:=by
      simpa only [zDK,hz1,zero_smul,add_zero] using h
    obtain ⟨hz2,hz0⟩:=(LinearIndependent.pair_iff.mp hli) z.2 (z.1 0) hsum
    apply Prod.ext
    · ext i
      fin_cases i
      · exact hz0
      · exact hz1
    · exact hz2
  have hi:Function.Injective (zfW v a):=by
    intro z w h
    apply sub_eq_zero.mp
    apply hz
    rw [map_sub,h,sub_self]
  refine ⟨hi,?_⟩
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=(zfW v a).toLinearMap) _).mp hi
  simp [Base]
end FS
end SR
end
section
open Set
namespace SR
namespace FS
variable {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
lemma Zo7 {f:X→ Y} (hf:Continuous f)
    {K:Set X} (hK:IsCompact K) (hi:K.InjOn f)
    (hloc: ∀ x∈ K,∃ U:Set X,IsOpen U∧x∈ U∧U.InjOn f):
    ∃ V:Set X,IsOpen V∧K ⊆ V∧V.InjOn f:=by
  classical
  let S:={U:Set X // IsOpen U∧U.InjOn f}
  let A:Set (X × X):={z | f z.1≠ f z.2} ∪ ⋃ U:S,(U:Set X) ×ˢ (U:Set X)
  have hA:IsOpen A:=(isOpen_ne_fun (hf.comp continuous_fst)
    (hf.comp continuous_snd)).union (isOpen_iUnion fun U=>U.property.1.prod U.property.1)
  have hKA:K ×ˢ K ⊆ A:=by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    by_cases hxy:f x=f y
    · have heq:=hi hx hy hxy
      change x=y at heq
      subst y
      obtain ⟨U,hU,hxU,hUi⟩:=hloc x hx
      exact Or.inr (mem_iUnion.mpr ⟨⟨U,hU,hUi⟩,hxU,hxU⟩)
    · exact Or.inl hxy
  obtain ⟨U,V,hU,hV,hKU,hKV,hUV⟩:=generalized_tube_lemma hK hK hA hKA
  refine ⟨U ∩ V,hU.inter hV,subset_inter hKU hKV,?_⟩
  intro x hx y hy hxy
  rcases hUV (show (x,y)∈ U ×ˢ V from ⟨hx.1,hy.2⟩) with hn | hn
  · exact False.elim (hn hxy)
  · obtain ⟨W,hxW,hyW⟩:=mem_iUnion.mp hn
    exact W.property.2 hxW hyW hxy
end FS
end SR
end
section
open Set
namespace SR
namespace FS
variable {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [Nonempty X]
lemma Zo6 (R:OpenPartialHomeomorph X Y→ Prop) {f:X→ Y} (hf:Continuous f)
    {K:Set X} (hK:IsCompact K) (hi:K.InjOn f)
    (hloc: ∀ x∈ K,∃ e:OpenPartialHomeomorph X Y,
      x∈ e.source∧EqOn e f e.source∧R e):
    ∃ e:OpenPartialHomeomorph X Y,K ⊆ e.source∧(e:X→ Y)=f∧
      ∀ x∈ e.source,∃ d:OpenPartialHomeomorph X Y,x∈ d.source∧EqOn d f d.source∧R d:=by
  classical
  let S:={e:OpenPartialHomeomorph X Y // EqOn e f e.source∧R e}
  let U:Set X:= ⋃ e:S,e.val.source
  have hU:IsOpen U:=isOpen_iUnion fun e=>e.val.open_source
  have hKU:K ⊆ U:=by
    intro x hx
    obtain ⟨e,hxe,he,hR⟩:=hloc x hx
    exact mem_iUnion.mpr ⟨⟨e,he,hR⟩,hxe⟩
  obtain ⟨V,hV,hKV,hVI⟩:=Zo7 hf hK hi (by
    intro x hx
    obtain ⟨e,hxe,he,hR⟩:=hloc x hx
    refine ⟨e.source,e.open_source,hxe,?_⟩
    intro y hy z hz hyz
    exact e.injOn hy hz ((he hy).trans (hyz.trans (he hz).symm)))
  let W:=V ∩ U
  have hW:IsOpen W:=hV.inter hU
  have hKW:K ⊆ W:=subset_inter hKV hKU
  have hWI:W.InjOn f:=hVI.mono inter_subset_left
  have hopen: ∀ A:Set X,IsOpen A→ A ⊆ W→ IsOpen (f '' A):=by
    intro A hA hAW
    have heq:f '' A= ⋃ e:S,e.val '' (A ∩ e.val.source):=by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨e,hxe⟩:=mem_iUnion.mp (hAW hx).2
        exact mem_iUnion.mpr ⟨e,x,⟨hx,hxe⟩,e.property.1 hxe⟩
      · intro hy
        obtain ⟨e,x,⟨hx,hxe⟩,hxy⟩:=mem_iUnion.mp hy
        exact ⟨x,hx,(e.property.1 hxe).symm.trans hxy⟩
    rw [heq]
    exact isOpen_iUnion fun e=>e.val.isOpen_image_of_subset_source
      (hA.inter e.val.open_source) inter_subset_right
  let p:=hWI.toPartialEquiv f W
  have hpOpen:IsOpenMap (p.source.domRestrict p):=by
    change IsOpenMap (W.domRestrict f)
    intro A hA
    have himage:=hopen (Subtype.val '' A) (hW.isOpenMap_subtype_val A hA)
      (by rintro x ⟨y,hy,rfl⟩; exact y.property)
    change IsOpen ((fun x:W=>f x) '' A)
    simpa only [Set.image_image] using himage
  let e:=OpenPartialHomeomorph.ofContinuousOpenRestrict p hf.continuousOn hpOpen hW
  refine ⟨e,hKW,rfl,?_⟩
  intro x hx
  obtain ⟨d,hxd⟩:=mem_iUnion.mp hx.2
  exact ⟨d.val,hxd,d.property⟩
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M]
lemma Zsa (e d:OpenPartialHomeomorph M Base)
    {y:Base} (hy:y∈ e.target) (hx:e.symm y∈ d.source)
    (heq:EqOn d e d.source):
    y∈ d.target∧e.symm=ᶠ[𝓝 y] d.symm:=by
  have hvalue:d (e.symm y)=y:=(heq hx).trans (e.right_inv hy)
  have hyd:y∈ d.target:=hvalue ▸ d.map_source hx
  refine ⟨hyd,?_⟩
  filter_upwards [e.open_target.mem_nhds hy,
    e.symm.continuousAt hy |>.eventually (d.open_source.mem_nhds hx)] with z hz hzd
  calc
    e.symm z=d.symm (d (e.symm z)):=(d.left_inv hzd).symm
    _=d.symm (e (e.symm z)):=congrArg d.symm (heq hzd)
    _=d.symm z:=congrArg d.symm (e.right_inv hz)
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma Zeu {F:Base→ Base} (hF:ContDiff ℝ ∞ F)
    (p:Base) (hreg:Function.Bijective (fderiv ℝ F p)):
    ∃ e:OpenPartialHomeomorph Base Base,p∈ e.source∧
      (e:Base→ Base)=F∧ContDiffOn ℝ ∞ e.symm e.target:=by
  let R:Base ≃L[ℝ] Base:=ContinuousLinearEquiv.ofBijective (fderiv ℝ F p)
    (LinearMap.ker_eq_bot.mpr hreg.1) (LinearMap.range_eq_top.mpr hreg.2)
  have hd:HasFDerivAt F R.toContinuousLinearMap p:=(hF.differentiable (by simp) p).hasFDerivAt
  let e₀:=hF.contDiffAt.toOpenPartialHomeomorph F hd (by simp)
  let W:Set Base:={x | IsUnit (fderiv ℝ F x)}
  have hW:IsOpen W:=Units.isOpen.preimage (hF.continuous_fderiv (by simp))
  let e:=e₀.restrOpen W hW
  have he:(e:Base→ Base)=F:=rfl
  refine ⟨e,⟨hF.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp),
    ContinuousLinearMap.isUnit_iff_bijective.mpr hreg⟩,he,?_⟩
  intro y hy
  obtain ⟨u,hu⟩:=(e.map_target hy).2
  let D:=ContinuousLinearEquiv.ofUnit u
  have hdy:HasFDerivAt e D.toContinuousLinearMap (e.symm y):=by
    rw [he]
    have hfd:=(hF.differentiable (by simp) (e.symm y)).hasFDerivAt
    rw [← hu] at hfd; exact hfd
  exact (e.contDiffAt_symm hy hdy (by rw [he]; exact hF.contDiffAt)).contDiffWithinAt
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma ZTJ {f:M→ Base}
    (hf:ContMDiff pM 𝓘(ℝ,Base) ∞ f) (p:M)
    (hp:Function.Bijective (mfderiv pM 𝓘(ℝ,Base) f p)):
    ∃ d:OpenPartialHomeomorph M Base,p∈ d.source∧EqOn d f d.source∧
      ContMDiffOn pM 𝓘(ℝ,Base) ∞ d d.source∧
      ContMDiffOn 𝓘(ℝ,Base) pM ∞ d.symm d.target:=by
  let c:=chart p
  let a:=c p
  have hpc:p∈ c.source:=by simpa only [c,chart_source] using mem_chart_source Plane p
  have ha:a∈ c.target:=c.map_source hpc
  have hlocal:ContDiffOn ℝ ∞ (f ∘ c.symm) c.target:=
    (hf.comp_contMDiffOn (zd1 p)).contDiffOn
  obtain ⟨V,hV,haV,hVc,φ,hφ,hφEq⟩:=zax.zfT
    (isCompact_singleton (x:=a)) c.open_target (singleton_subset_iff.mpr ha) hlocal
  have haV':a∈ V:=haV (mem_singleton _)
  have heφ:φ=ᶠ[𝓝 a] f ∘ c.symm:=hφEq.eventuallyEq_of_mem (hV.mem_nhds haV')
  have hcp:c.symm a=p:=c.left_inv hpc
  have hcD:c.symm.MDifferentiable 𝓘(ℝ,Base) pM:=
    ⟨(zd1 p).mdifferentiableOn (by simp),(chart_smooth p).mdifferentiableOn (by simp)⟩
  have hφbij:Function.Bijective (fderiv ℝ φ a):=by
    rw [heφ.fderiv_eq,← mfderiv_eq_fderiv,mfderiv_comp a
      (hf.mdifferentiable (by simp) _) (hcD.mdifferentiableAt ha)]
    exact (hcp.symm ▸ hp).comp (hcD.mfderiv_bijective ha)
  obtain ⟨e,hae,he,hei⟩:=Zeu hφ a hφbij
  let d₀:=c.trans e
  let O:=c.source ∩ c ⁻¹' V
  have hO:IsOpen O:=c.isOpen_inter_preimage hV
  let d:=d₀.restrOpen O hO
  have hps:p∈ d.source:=⟨⟨hpc,hae⟩,hpc,haV'⟩
  have hds₀:ContMDiffOn pM 𝓘(ℝ,Base) ∞ d₀ d₀.source:=
    (he ▸ hφ.contMDiff).comp_contMDiffOn ((chart_smooth p).mono inter_subset_left)
  have hdi₀:ContMDiffOn 𝓘(ℝ,Base) pM ∞ d₀.symm d₀.target:=
    (zd1 p).comp (hei.contMDiffOn.mono inter_subset_left) (fun _ hx=>hx.2)
  refine ⟨d,hps,?_,hds₀.mono (fun _ hx=>hx.1),hdi₀.mono (fun _ hx=>hx.1)⟩
  intro x hx
  change e (c x)=f x
  rw [he,hφEq hx.2.2]
  change f (c.symm (c x))=f x
  rw [c.left_inv hx.1.1]
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [Nonempty M]
lemma ZTG {f:M→ Base}
    (hf:ContMDiff pM 𝓘(ℝ,Base) ∞ f) {K:Set M}
    (hK:IsCompact K) (hi:K.InjOn f)
    (hreg: ∀ x∈ K,Function.Bijective (mfderiv pM 𝓘(ℝ,Base) f x)):
    ∃ e:OpenPartialHomeomorph M Base,K ⊆ e.source∧(e:M→ Base)=f∧
      ContMDiffOn 𝓘(ℝ,Base) pM ∞ e.symm e.target:=by
  obtain ⟨e,hKe,he,hcover⟩:=Zo6
    (fun d:OpenPartialHomeomorph M Base=>ContMDiffOn 𝓘(ℝ,Base) pM ∞ d.symm d.target)
    hf.continuous hK hi (by
      intro x hx
      obtain ⟨d,hd,heq,_,hdi⟩:=ZTJ hf x (hreg x hx)
      exact ⟨d,hd,heq,hdi⟩)
  refine ⟨e,hKe,he,?_⟩
  intro y hy
  obtain ⟨d,hd,heq,hdi⟩:=hcover (e.symm y) (e.map_target hy)
  have hde:EqOn d e d.source:=by intro x hx; rw [he]; exact heq hx
  obtain ⟨hyd,hgerm⟩:=Zsa e d hy hd hde
  exact ((hdi.contMDiffAt (d.open_target.mem_nhds hyd)).congr_of_eventuallyEq hgerm).contMDiffWithinAt
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H:Type*} [TopologicalSpace H] {I:ModelWithCorners ℝ E H}
  {N:Type*} [TopologicalSpace N] [ChartedSpace H N] [T2Space N]
namespace zbF
lemma ZDB (P:zbF I N) {t:ℝ}
    (ht:t∈ Icc P.start P.finish) {U:Set ℝ} (hU:IsOpen U) (htU:t∈ U)
    {O:Set N} (hO:IsOpen O) (htO:P.curve t∈ O):
    ∃ V:Set N,IsOpen V∧P.curve t∈ V∧V ⊆ O∧
      ∀ s∈ Icc P.start P.finish,P.curve s∈ V→ s∈ U:=by
  let A:=Icc P.start P.finish \ U
  have hA:IsCompact A:=isCompact_Icc.diff hU
  have hAD:A ⊆ P.domain:=fun _ hx=>P.interval_subset hx.1
  have hK:IsCompact (P.curve '' A):=hA.image_of_continuousOn (P.smooth.continuousOn.mono hAD)
  have htK:P.curve t ∉ P.curve '' A:=by
    rintro ⟨s,hs,he⟩
    have hst:=P.injective hs.1 ht he
    exact hs.2 (hst ▸ htU)
  refine ⟨O \ (P.curve '' A),hO.sdiff hK.isClosed,⟨htO,htK⟩,sdiff_subset,?_⟩
  intro s hs hsV
  by_contra hn
  exact hsV.2 ⟨s,⟨hs,hn⟩,rfl⟩
end zbF
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [SigmaCompactSpace M]
lemma ZRz (P:zbF pM M):
    ∃ F:M→ ℝ,ContMDiff pM 𝓘(ℝ) ∞ F∧
      ∀ t∈ Icc P.start P.finish,F (P.curve t)=t:=by
  let K:=P.curve '' Icc P.start P.finish
  have hK:IsCompact K:=isCompact_Icc.image_of_continuousOn
    (P.smooth.continuousOn.mono P.interval_subset)
  let C:M→ Set ℝ:=fun x=>{v | ∀ t∈ Icc P.start P.finish,P.curve t=x→ v=t}
  have hC: ∀ x,Convex ℝ (C x):=by
    intro x a ha b hb α β hα hβ hsum t ht he
    rw [ha t ht he,hb t ht he]
    simp only [smul_eq_mul,← add_mul,hsum,one_mul]
  have hloc: ∀ x:M,∃ V∈ 𝓝 x,∃ g:M→ ℝ,
      ContMDiffOn pM 𝓘(ℝ) ∞ g V∧ ∀ y∈ V,g y∈ C y:=by
    intro x
    by_cases hx:x∈ K
    · obtain ⟨t,ht,rfl⟩:=hx
      obtain ⟨c,U,hU,htU,_,hcs,_,hcoords⟩:=zG4
        P.domain_open P.smooth (P.interval_subset ht) (P.regular t (P.interval_subset ht))
      obtain ⟨V,hV,htV,hVc,hVU⟩:=P.ZDB ht hU htU c.open_source (hcoords t htU).1
      refine ⟨V,hV.mem_nhds htV,fun y=>c y 1,?_,?_⟩
      · exact (contDiff_apply ℝ ℝ (1:Fin 2)).contMDiff.comp_contMDiffOn (hcs.mono hVc)
      · intro y hy u hu he
        have huV:P.curve u∈ V:=he ▸ hy
        have hh:=(hcoords u (hVU u hu huV)).2
        change c y 1=u
        rw [← he,hh]
        simp
    · refine ⟨Kᶜ,hK.isClosed.isOpen_compl.mem_nhds hx,fun _=>0,contMDiffOn_const,?_⟩
      intro y hy t ht he
      exact False.elim (hy ⟨t,ht,he⟩)
  obtain ⟨F,hF⟩:=exists_contMDiffMap_forall_mem_convex_of_local pM hC hloc
  exact ⟨F,F.contMDiff,fun t ht=>hF (P.curve t) t ht rfl⟩
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma ZpT {K U:Set M} (hK:IsCompact K)
    (hU:IsOpen U) (hKU:K ⊆ U) {f:M→ E}
    (hf:ContMDiffOn pM 𝓘(ℝ,E) ∞ f U):
    ∃ (g:M→ E) (V:Set M),ContMDiff pM 𝓘(ℝ,E) ∞ g∧
      IsOpen V∧K ⊆ V∧V ⊆ U∧EqOn g f V:=by
  classical
  let:LocallyCompactSpace M:=ChartedSpace.locallyCompactSpace Plane M
  obtain ⟨V,hV,hKV,hVU⟩:=hK.exists_isOpen_closure_subset (hU.mem_nhdsSet.mpr hKU)
  let C:M→ Set E:=fun x=>if x∈ closure V then {f x} else univ
  have hC: ∀ x,Convex ℝ (C x):=by
    intro x
    dsimp only [C]
    split_ifs
    · exact convex_singleton _
    · exact convex_univ
  have hloc: ∀ x:M,∃ W∈ 𝓝 x,∃ q:M→ E,
      ContMDiffOn pM 𝓘(ℝ,E) ∞ q W∧ ∀ y∈ W,q y∈ C y:=by
    intro x
    by_cases hx:x∈ closure V
    · refine ⟨U,hU.mem_nhds (hVU hx),f,hf,?_⟩
      intro y hy
      dsimp only [C]
      split_ifs <;> simp
    · refine ⟨(closure V)ᶜ,isClosed_closure.isOpen_compl.mem_nhds hx,fun _=>0,contMDiffOn_const,?_⟩
      intro y hy
      have hy':y ∉ closure V:=hy
      simp [C,hy']
  obtain ⟨g,hg⟩:=exists_contMDiffMap_forall_mem_convex_of_local pM hC hloc
  refine ⟨g,V,g.contMDiff,hV,hKV,subset_closure.trans hVU,?_⟩
  intro x hx
  have h:=hg x
  simpa [C,subset_closure hx] using h
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
local instance:NormedAddCommGroup Base:=inferInstance
local instance:NormedSpace ℝ Base:=inferInstance
local instance:NormedAddCommGroup (Base × ℝ):=inferInstance
local instance:NormedSpace ℝ (Base × ℝ):=inferInstance
lemma ZSH (x:Base):
    Function.Injective (fderiv ℝ zcW x)↔x≠ 0:=by
  rw [(zno x).fderiv]
  constructor
  · intro h hx
    have he:zf3 x (![0,1]:Base)=zf3 x 0:=by
      subst x
      apply Prod.ext
      · ext i
        fin_cases i <;> simp [zf3]
      · rfl
    have hh:=congrFun (h he) 1
    norm_num at hh
  · intro hx u v he
    have h0:u 0=v 0:=congrArg Prod.snd he
    have h1:x 1 * u 0 + x 0 * u 1=x 1 * v 0 + x 0 * v 1:=congrFun (congrArg Prod.fst he) 0
    have h2:(2*x 1)*u 1=(2*x 1)*v 1:=congrFun (congrArg Prod.fst he) 1
    have huv:u 1=v 1:=by
      by_cases hx0:x 0=0
      · have hx1:x 1≠ 0:=by
          intro hz
          apply hx
          ext i
          fin_cases i
          · exact hx0
          · exact hz
        exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hx1) h2
      · rw [h0] at h1
        exact mul_left_cancel₀ hx0 (add_left_cancel h1)
    ext i
    fin_cases i
    · exact h0
    · exact huv
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
public def zx4 (φ:Base→ ℝ) (x:Base):Base:= ![x 0,φ x]
lemma ZhO {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ):
    ContDiff ℝ ∞ (zx4 φ):=by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · simpa [zx4] using contDiff_apply ℝ ℝ (0:Fin 2)
  · simpa [zx4] using hφ
lemma ZU0 {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (p:Base) (hvertical:fderiv ℝ φ p (zaJ 1)=1):
    Function.Bijective (fderiv ℝ (zx4 φ) p):=by
  let D:Base→L[ℝ] Base:=ContinuousLinearMap.pi ![ContinuousLinearMap.proj (0:Fin 2),fderiv ℝ φ p]
  have hD:HasFDerivAt (zx4 φ) D p:=by
    apply hasFDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact hasFDerivAt_apply (𝕜:=ℝ) 0 p
    · exact (hφ.differentiable (by simp) p).hasFDerivAt
  rw [hD.fderiv]
  have hi:Function.Injective D:=by
    apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm
    · intro v hv
      have hv0:v 0=0:=congrFun hv 0
      have hvφ:fderiv ℝ φ p v=0:=congrFun hv 1
      have he:v=(v 1) • zaJ 1:=by
        ext i
        fin_cases i <;> simp [zdN,hv0]
      have hv1:v 1=0:=by
        rw [he,map_smul,hvertical] at hvφ
        simpa only [smul_eq_mul,mul_one] using hvφ
      show v=0
      ext i
      fin_cases i
      · exact hv0
      · exact hv1
    · exact bot_le
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=D.toLinearMap) rfl).mp hi⟩
lemma ZVs {φ:Base→ ℝ} (hφ:ContDiff ℝ ∞ φ)
    (p:Base) (hvertical:fderiv ℝ φ p (zaJ 1)=1):
    ∃ e:OpenPartialHomeomorph Base Base,p∈ e.source∧
      (e:Base→ Base)=zx4 φ∧ContDiffOn ℝ ∞ e.symm e.target:=
  Zeu (ZhO hφ) p (ZU0 hφ p hvertical)
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma ZRA (P:zbF pM M)
    {F:M→ ℝ} (hF:ContMDiff pM 𝓘(ℝ) ∞ F)
    (hFP: ∀ t∈ Icc P.start P.finish,F (P.curve t)=t)
    {t:ℝ} (ht:t∈ Icc P.start P.finish):
    deriv (F ∘ P.curve) t=1∧
      mfderiv pM 𝓘(ℝ) F (P.curve t)
        (mfderiv 𝓘(ℝ) pM P.curve t 1)=1∧
      Function.Surjective (mfderiv pM 𝓘(ℝ) F (P.curve t)):=by
  have hPt:=P.smooth.contMDiffAt (P.domain_open.mem_nhds (P.interval_subset ht))
  have hcomp:DifferentiableAt ℝ (F ∘ P.curve) t:=
    ((hF.contMDiffAt.comp t hPt).contDiffAt).differentiableAt (by simp)
  have hwithin:HasDerivWithinAt (F ∘ P.curve) 1 (Icc P.start P.finish) t:=
    (hasDerivWithinAt_id t (Icc P.start P.finish)).congr_of_mem hFP ht
  have hderiv:deriv (F ∘ P.curve) t=1:=
    ((uniqueDiffOn_Icc P.start_lt_finish) t ht).eq_deriv (Icc P.start P.finish)
      hcomp.hasDerivAt.hasDerivWithinAt hwithin
  have heval:mfderiv pM 𝓘(ℝ) F (P.curve t)
      (mfderiv 𝓘(ℝ) pM P.curve t 1)=1:=by
    rw [← ContinuousLinearMap.comp_apply,← mfderiv_comp t
      (hF.mdifferentiable (by simp) (P.curve t)) (hPt.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv]
    change fderiv ℝ (F ∘ P.curve) t 1=1
    rw [fderiv_apply_one_eq_deriv,hderiv]
  refine ⟨hderiv,heval,?_⟩
  intro y
  change ℝ at y
  refine ⟨y • mfderiv 𝓘(ℝ) pM P.curve t 1,?_⟩
  rw [map_smul,heval]
  change y * (1:ℝ)=y
  exact mul_one y
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma Zhc (P:zbF pM M)
    {F:M→ ℝ} (hF:ContMDiff pM 𝓘(ℝ) ∞ F)
    (hFP: ∀ s∈ Icc P.start P.finish,F (P.curve s)=s)
    {t:ℝ} (ht:t∈ Icc P.start P.finish):
    ∃ (d:OpenPartialHomeomorph M Base) (J:Set ℝ),
      IsOpen J∧t∈ J∧
      ContMDiffOn pM 𝓘(ℝ,Base) ∞ d d.source∧
      ContMDiffOn 𝓘(ℝ,Base) pM ∞ d.symm d.target∧
      (∀ x∈ d.source,d x 1=F x)∧
      ∀ s∈ J,P.curve s∈ d.source∧d (P.curve s)= ![0,F (P.curve s)]:=by
  obtain ⟨c,U,hU,htU,_,hcs,hci,hcoords⟩:=zG4
    P.domain_open P.smooth (P.interval_subset ht) (P.regular t (P.interval_subset ht))
  have hct:c (P.curve t)=zaJ t:=(hcoords t htU).2.trans (zdN t).symm
  have htc:zaJ t∈ c.target:=hct ▸ c.map_source (hcoords t htU).1
  have hφlocal:ContDiffOn ℝ ∞ (F ∘ c.symm) c.target:=
    (hF.comp_contMDiffOn hci).contDiffOn
  obtain ⟨V,hV,htV,hVc,φ,hφ,hφEq⟩:=zax.zfT
    (isCompact_singleton (x:=zaJ t)) c.open_target
    (singleton_subset_iff.mpr htc) hφlocal
  have htV':zaJ t∈ V:=htV (mem_singleton _)
  have hφaxis:φ ∘ zaJ=ᶠ[𝓝 t] F ∘ P.curve:=by
    filter_upwards [hU.mem_nhds htU,zaJ.continuous.continuousAt.eventually (hV.mem_nhds htV')] with s hsU hsV
    change φ (zaJ s)=F (P.curve s)
    rw [hφEq hsV]
    change F (c.symm (zaJ s))=F (P.curve s)
    rw [zdN,← (hcoords s hsU).2,c.left_inv (hcoords s hsU).1]
  have hdaxis:=(hφ.differentiable (by simp) (zaJ t)).hasFDerivAt.comp_hasDerivAt t
    zaJ.hasFDerivAt.hasDerivAt
  have hvertical:fderiv ℝ φ (zaJ t) (zaJ 1)=1:=by
    rw [← hdaxis.deriv,hφaxis.deriv_eq]
    exact (ZRA P hF hFP ht).1
  obtain ⟨e,hte,he,hei⟩:=ZVs hφ (zaJ t) hvertical
  have hes:ContDiff ℝ ∞ e:=he ▸ ZhO hφ
  let d₀:=c.trans e
  let O:=c.source ∩ c ⁻¹' V
  have hO:IsOpen O:=c.isOpen_inter_preimage hV
  let d:=d₀.restrOpen O hO
  have hds:ContMDiffOn pM 𝓘(ℝ,Base) ∞ d d.source:=
    (hes.contMDiff.comp_contMDiffOn (hcs.mono inter_subset_left)).mono (fun _ hx=>hx.1)
  have hdi₀:ContMDiffOn 𝓘(ℝ,Base) pM ∞ d₀.symm d₀.target:=by
    apply hci.comp (hei.contMDiffOn.mono inter_subset_left)
    intro x hx
    exact hx.2
  have hdi:ContMDiffOn 𝓘(ℝ,Base) pM ∞ d.symm d.target:=
    hdi₀.mono (fun _ hx=>hx.1)
  have htd:P.curve t∈ d.source:=by
    refine ⟨⟨(hcoords t htU).1,?_⟩,(hcoords t htU).1,?_⟩
    · change c (P.curve t)∈ e.source
      rwa [hct]
    · change c (P.curve t)∈ V
      rwa [hct]
  have hsecond: ∀ x∈ d.source,d x 1=F x:=by
    intro x hx
    change e (c x) 1=F x
    rw [he]
    change φ (c x)=F x
    rw [hφEq hx.2.2]
    change F (c.symm (c x))=F x
    rw [c.left_inv hx.1.1]
  let J:=U ∩ (P.domain ∩ P.curve ⁻¹' d.source)
  have hJ:IsOpen J:=hU.inter
    (P.smooth.continuousOn.isOpen_inter_preimage P.domain_open d.open_source)
  refine ⟨d,J,hJ,⟨htU,P.interval_subset ht,htd⟩,hds,hdi,hsecond,?_⟩
  intro s hs
  refine ⟨hs.2.2,?_⟩
  ext i
  fin_cases i
  · change e (c (P.curve s)) 0=0
    rw [he]
    change c (P.curve s) 0=0
    rw [(hcoords s hs.1).2]
    rfl
  · simpa using hsecond (P.curve s) hs.2.2
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
public structure zeV (F:M→ ℝ) where
  coord:OpenPartialHomeomorph M Base
  smooth:ContMDiffOn pM 𝓘(ℝ,Base) ∞ coord coord.source
  inverse_smooth:ContMDiffOn 𝓘(ℝ,Base) pM ∞ coord.symm coord.target
  time: ∀ x∈ coord.source,coord x 1=F x
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [SigmaCompactSpace M] [Nonempty M]
lemma ZpX {K U:Set M} (hK:IsCompact K)
    (hU:IsOpen U) (hKU:K ⊆ U) {f:M→ Base} {F:M→ ℝ}
    (hf:ContMDiffOn pM 𝓘(ℝ,Base) ∞ f U)
    (htime: ∀ x∈ U,f x 1=F x) (hi:K.InjOn f)
    (hreg: ∀ x∈ K,Function.Bijective (mfderiv pM 𝓘(ℝ,Base) f x)):
    ∃ c:zeV F,K ⊆ c.coord.source∧EqOn c.coord f c.coord.source:=by
  obtain ⟨g,V,hg,hV,hKV,hVU,heq⟩:=ZpT hK hU hKU hf
  have hgi:K.InjOn g:=by
    intro x hx y hy hxy
    apply hi hx hy
    simpa only [← heq (hKV hx),← heq (hKV hy)] using hxy
  have hgr: ∀ x∈ K,Function.Bijective (mfderiv pM 𝓘(ℝ,Base) g x):=by
    intro x hx
    rw [(heq.eventuallyEq_of_mem (hV.mem_nhds (hKV hx))).mfderiv_eq]
    exact hreg x hx
  obtain ⟨d,hKd,hd,hdi⟩:=ZTG hg hK hgi hgr
  let e:=d.restrOpen V hV
  have hes:ContMDiffOn pM 𝓘(ℝ,Base) ∞ e e.source:=by
    change ContMDiffOn pM 𝓘(ℝ,Base) ∞ d (d.source ∩ V)
    rw [hd]
    exact hg.contMDiffOn
  refine ⟨⟨e,hes,hdi.mono (fun _ hx=>hx.1),?_⟩,?_,?_⟩
  · intro x hx
    change d x 1=F x
    rw [hd,heq hx.2]
    exact htime x (hVU hx.2)
  · intro x hx
    exact ⟨hKd hx,hKV hx⟩
  · intro x hx
    change d x=f x
    rw [hd]
    exact heq hx.2
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma ZhQ (c d:OpenPartialHomeomorph M Base)
    (hcs:ContMDiffOn pM 𝓘(ℝ,Base) ∞ c c.source)
    (hci:ContMDiffOn 𝓘(ℝ,Base) pM ∞ c.symm c.target)
    (hds:ContMDiffOn pM 𝓘(ℝ,Base) ∞ d d.source)
    (hdi:ContMDiffOn 𝓘(ℝ,Base) pM ∞ d.symm d.target)
    {F:M→ ℝ} (hcF: ∀ x∈ c.source,c x 1=F x)
    (hdF: ∀ x∈ d.source,d x 1=F x)
    {x:M} (hxc:x∈ c.source) (hxd:x∈ d.source):
    let L:=fderiv ℝ (d ∘ c.symm) (c x)
    Function.Bijective L∧(∀ v:Base,L v 1=v 1)∧L ![1,0] 0≠ 0:=by
  let L:=fderiv ℝ (d ∘ c.symm) (c x)
  have hct:=c.map_source hxc
  have hcx:=c.left_inv hxc
  have hc':=hci.contMDiffAt (c.open_target.mem_nhds hct)
  have hd':ContMDiffAt pM 𝓘(ℝ,Base) ∞ d (c.symm (c x)):=
    hcx.symm ▸ hds.contMDiffAt (d.open_source.mem_nhds hxd)
  have hcomp:ContDiffAt ℝ ∞ (d ∘ c.symm) (c x):=(hd'.comp (c x) hc').contDiffAt
  have hcDiff:c.symm.MDifferentiable 𝓘(ℝ,Base) pM:=
    ⟨hci.mdifferentiableOn (by simp),hcs.mdifferentiableOn (by simp)⟩
  have hdDiff:d.MDifferentiable pM 𝓘(ℝ,Base):=
    ⟨hds.mdifferentiableOn (by simp),hdi.mdifferentiableOn (by simp)⟩
  have hL:Function.Bijective L:=by
    dsimp [L]
    rw [← mfderiv_eq_fderiv,mfderiv_comp (c x) (hd'.mdifferentiableAt (by simp))
      (hc'.mdifferentiableAt (by simp))]
    exact (hdDiff.mfderiv_bijective (hcx.symm ▸ hxd)).comp (hcDiff.mfderiv_bijective hct)
  have hnear: ∀ᶠ y in 𝓝 (c x),y∈ c.target∧c.symm y∈ d.source:=by
    filter_upwards [c.open_target.mem_nhds hct,
      c.symm.continuousAt hct |>.eventually (d.open_source.mem_nhds (hcx.symm ▸ hxd))] with y hy hz
    exact ⟨hy,hz⟩
  have he:(fun y:Base=>d (c.symm y) 1)=ᶠ[𝓝 (c x)] fun y=>y 1:=by
    filter_upwards [hnear] with y hy
    rw [hdF _ hy.2,← hcF _ (c.map_target hy.1),c.right_inv hy.1]
  have hproj:=(ContinuousLinearMap.proj (1:Fin 2):Base→L[ℝ] ℝ).hasFDerivAt.comp
    (c x) (hcomp.differentiableAt (by simp)).hasFDerivAt
  have hsecond: ∀ v:Base,L v 1=v 1:=by
    intro v
    have heq:=congrArg (fun A:Base→L[ℝ] ℝ=>A v) (hproj.fderiv.symm.trans he.fderiv_eq)
    rw [(hasFDerivAt_apply (𝕜:=ℝ) (1:Fin 2) (c x)).fderiv] at heq
    exact heq
  refine ⟨hL,hsecond,?_⟩
  intro hz
  have hz':L (![1,0]:Base)=0:=by
    ext i
    fin_cases i
    · exact hz
    · simpa using hsecond ![1,0]
  have hv:=hL.1 (hz'.trans (map_zero L).symm)
  have hv0:=congrFun hv 0
  norm_num at hv0
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
public def zq8:Base ≃L[ℝ] Base:=
  LinearEquiv.toContinuousLinearEquiv {
    toFun:=fun x=> ![-x 0,x 1]
    invFun:=fun x=> ![-x 0,x 1]
    left_inv:=by intro x; ext i; fin_cases i <;> simp
    right_inv:=by intro x; ext i; fin_cases i <;> simp
    map_add':=by intro x y; ext i; fin_cases i <;> simp [add_comm]
    map_smul':=by intro a x; ext i; fin_cases i <;> simp
  }
lemma ZVe (x:Base):zq8 x= ![-x 0,x 1]:=rfl
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] {F:M→ ℝ}
namespace zeV
public def reflect (c:zeV F):zeV F where
  coord:=c.coord.transHomeomorph zq8.toHomeomorph
  smooth:=zq8.contDiff.contMDiff.comp_contMDiffOn c.smooth
  inverse_smooth:=c.inverse_smooth.comp zq8.symm.contDiff.contMDiff.contMDiffOn
    (fun _ hx=>hx)
  time:=by
    intro x hx
    change (zq8 (c.coord x)) 1=F x
    exact c.time x hx
omit [IsManifold pM ∞ M] in
lemma ZOe (c:zeV F) {x:M} {t:ℝ}
    (hx:c.coord x= ![0,t]):c.reflect.coord x= ![0,t]:=by
  change zq8 (c.coord x)= ![0,t]
  rw [hx,ZVe]
  simp
omit [IsManifold pM ∞ M] in
lemma ZOf (c d:zeV F) (x:M)
    (h:DifferentiableAt ℝ (d.coord ∘ c.coord.symm) (c.coord x)):
    fderiv ℝ (d.reflect.coord ∘ c.coord.symm) (c.coord x)=
      zq8.toContinuousLinearMap.comp
        (fderiv ℝ (d.coord ∘ c.coord.symm) (c.coord x)):=by
  change fderiv ℝ (zq8 ∘ (d.coord ∘ c.coord.symm)) (c.coord x)=_
  exact (zq8.hasFDerivAt.comp (c.coord x) h.hasFDerivAt).fderiv
end zeV
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M] {F:M→ ℝ}
namespace zeV
lemma ZKW (c d:zeV F) (x:M)
    (hxc:x∈ c.coord.source) (hxd:x∈ d.coord.source):
    ∃ e:zeV F,e.coord.source=d.coord.source∧
      (∀ y t,d.coord y= ![0,t]→ e.coord y= ![0,t])∧
      0 < fderiv ℝ (e.coord ∘ c.coord.symm) (c.coord x) ![1,0] 0:=by
  have hn:=(ZhQ c.coord d.coord c.smooth c.inverse_smooth
    d.smooth d.inverse_smooth c.time d.time hxc hxd).2.2
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · have hci:=c.inverse_smooth.contMDiffAt
      (c.coord.open_target.mem_nhds (c.coord.map_source hxc))
    have hds:ContMDiffAt pM 𝓘(ℝ,Base) ∞ d.coord (c.coord.symm (c.coord x)):=
      (c.coord.left_inv hxc).symm ▸ d.smooth.contMDiffAt (d.coord.open_source.mem_nhds hxd)
    have hd:DifferentiableAt ℝ (d.coord ∘ c.coord.symm) (c.coord x):=
      (hds.comp (c.coord x) hci).contDiffAt.differentiableAt (by simp)
    refine ⟨d.reflect,rfl,fun y t h=>d.ZOe h,?_⟩
    rw [ZOf c d x hd]
    change 0 < -(fderiv ℝ (d.coord ∘ c.coord.symm) (c.coord x) ![1,0] 0)
    exact neg_pos.mpr hneg
  · exact ⟨d,rfl,fun _ _ h=>h,hpos⟩
end zeV
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M] {F:M→ ℝ}
namespace zeV
lemma ZKS (c d:zeV F) (x:M)
    (hxc:x∈ c.coord.source) (hxd:x∈ d.coord.source)
    (hpos:0 < fderiv ℝ (d.coord ∘ c.coord.symm) (c.coord x) ![1,0] 0):
    ∃ U:Set M,IsOpen U∧x∈ U∧U ⊆ c.coord.source ∩ d.coord.source∧
      ∀ y∈ U,0 < fderiv ℝ (d.coord ∘ c.coord.symm) (c.coord y) ![1,0] 0:=by
  have hc:=c.inverse_smooth.contMDiffAt
    (c.coord.open_target.mem_nhds (c.coord.map_source hxc))
  have hd:ContMDiffAt pM 𝓘(ℝ,Base) ∞ d.coord (c.coord.symm (c.coord x)):=
    (c.coord.left_inv hxc).symm ▸ d.smooth.contMDiffAt (d.coord.open_source.mem_nhds hxd)
  have hD:=(hd.comp (c.coord x) hc).contDiffAt.continuousAt_fderiv (by simp)
  have hv:ContinuousAt (fun z:Base=>fderiv ℝ (d.coord ∘ c.coord.symm) z (![1,0]:Base) 0)
      (c.coord x):=(continuous_apply (0:Fin 2)).continuousAt.comp
        (hD.clm_apply continuousAt_const)
  have hvalue: ∀ᶠ y in 𝓝 x,0 < fderiv ℝ (d.coord ∘ c.coord.symm) (c.coord y) ![1,0] 0:=
    (hv.comp (c.coord.continuousAt hxc)).eventually (isOpen_Ioi.mem_nhds hpos)
  have hall: ∀ᶠ y in 𝓝 x,y∈ c.coord.source∧y∈ d.coord.source∧
      0 < fderiv ℝ (d.coord ∘ c.coord.symm) (c.coord y) ![1,0] 0:=by
    filter_upwards [c.coord.open_source.mem_nhds hxc,d.coord.open_source.mem_nhds hxd,hvalue] with y hyc hyd hy
    exact ⟨hyc,hyd,hy⟩
  obtain ⟨U,hU,hUopen,hxU⟩:=eventually_nhds_iff.mp hall
  exact ⟨U,hUopen,hxU,fun y hy=>⟨(hU y hy).1,(hU y hy).2.1⟩,
    fun y hy=>(hU y hy).2.2⟩
end zeV
end FS
end SR
end
section
open Set
namespace SR
namespace FS
open JP (Base)
lemma ZU2 (L:Base→L[ℝ] Base)
    (hsecond: ∀ v,L v 1=v 1) (hfirst:L ![1,0] 0≠ 0):Function.Bijective L:=by
  have hi:Function.Injective L:=by
    apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm
    · intro v hv
      have hv1:v 1=0:=(hsecond v).symm.trans (congrFun hv 1)
      have he:v=(v 0) • (![1,0]:Base):=by
        ext i
        fin_cases i <;> simp [hv1]
      have hv0:v 0=0:=by
        have hh:=congrFun hv 0
        rw [he,map_smul] at hh
        change v 0 * L ![1,0] 0=0 at hh
        exact (mul_eq_zero.mp hh).resolve_right hfirst
      show v=0
      ext i
      fin_cases i
      · exact hv0
      · exact hv1
    · exact bot_le
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=L.toLinearMap) rfl).mp hi⟩
lemma ZKV (L:Base→L[ℝ] Base)
    (hsecond: ∀ v,L v 1=v 1) (hfirst:0 < L ![1,0] 0)
    {θ:ℝ} (hθ:θ∈ Icc (0:ℝ) 1):
    Function.Bijective ((1-θ) • ContinuousLinearMap.id ℝ Base + θ • L):=by
  let D:=(1-θ) • ContinuousLinearMap.id ℝ Base + θ • L
  apply ZU2 D
  · intro v
    change (1-θ)*v 1+θ*(L v 1)=v 1
    rw [hsecond]
    ring
  · have ha:0 < 1-θ+θ*(L ![1,0] 0):=by
      by_cases hzero:θ=0
      · rw [hzero]; norm_num
      · have hpos:0 < θ:=lt_of_le_of_ne hθ.1 (Ne.symm hzero)
        have hprod:=mul_pos hpos hfirst
        linarith [hθ.2]
    have he:D ![1,0] 0=1-θ+θ*(L ![1,0] 0):=by
      change (1-θ)*1+θ*(L ![1,0] 0)=_
      ring
    rw [he]
    exact ne_of_gt ha
end FS
end SR
end
section
open Set
namespace SR
namespace FS
open JP (Base)
public def zHq (g:Base→ Base) (χ:Base→ ℝ) (x:Base):Base:=
  (1-χ x) • x + χ x • g x
lemma ZUY {g:Base→ Base} {χ:Base→ ℝ} {p:Base}
    (hg:DifferentiableAt ℝ g p) (hχ:DifferentiableAt ℝ χ p) (hpoint:g p=p):
    fderiv ℝ (zHq g χ) p=
      (1-χ p) • ContinuousLinearMap.id ℝ Base + χ p • fderiv ℝ g p:=by
  have hD:=(((hasFDerivAt_const (1:ℝ) p).sub hχ.hasFDerivAt).smul (hasFDerivAt_id p)).add
    (hχ.hasFDerivAt.smul hg.hasFDerivAt)
  change HasFDerivAt (zHq g χ) _ p at hD
  rw [hD.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  ext i
  simp [hpoint,smul_eq_mul]
  ring
lemma ZUZ {g:Base→ Base} {χ:Base→ ℝ} {p:Base}
    (hg:DifferentiableAt ℝ g p) (hχ:DifferentiableAt ℝ χ p) (hpoint:g p=p)
    (hsecond: ∀ v,fderiv ℝ g p v 1=v 1)
    (hfirst:0 < fderiv ℝ g p ![1,0] 0) (hweight:χ p∈ Icc (0:ℝ) 1):
    Function.Bijective (fderiv ℝ (zHq g χ) p):=by
  rw [ZUY hg hχ hpoint]
  exact ZKV _ hsecond hfirst hweight
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M] {F:M→ ℝ}
public def ziU (c d:zeV F) (χ:ℝ→ ℝ) (x:M):Base:=
  (1-χ (F x)) • c.coord x + χ (F x) • d.coord x
lemma Zha (c d:zeV F) {χ:ℝ→ ℝ}
    (hχ:ContDiff ℝ ∞ χ) (hF:ContMDiff pM 𝓘(ℝ) ∞ F):
    ContMDiffOn pM 𝓘(ℝ,Base) ∞ (ziU c d χ)
      (c.coord.source ∩ d.coord.source):=by
  have hw:=hχ.contMDiff.comp hF
  exact ((contMDiff_const.sub hw).contMDiffOn.smul (c.smooth.mono inter_subset_left)).add
    (hw.contMDiffOn.smul (d.smooth.mono inter_subset_right))
lemma ZTA (c d:zeV F) {χ:ℝ→ ℝ}
    (hχ:ContDiff ℝ ∞ χ) (hF:ContMDiff pM 𝓘(ℝ) ∞ F)
    (x:M) (hxc:x∈ c.coord.source) (hxd:x∈ d.coord.source)
    (hagree:d.coord x=c.coord x)
    (hpos:0 < fderiv ℝ (d.coord ∘ c.coord.symm) (c.coord x) ![1,0] 0)
    (hw:χ (F x)∈ Icc (0:ℝ) 1):
    Function.Bijective (mfderiv pM 𝓘(ℝ,Base) (ziU c d χ) x):=by
  let H:=ziU c d χ
  let g:Base→ Base:=d.coord ∘ c.coord.symm
  let η:Base→ ℝ:=fun z=>χ (z 1)
  have hci:=c.inverse_smooth.contMDiffAt (c.coord.open_target.mem_nhds (c.coord.map_source hxc))
  have hds:ContMDiffAt pM 𝓘(ℝ,Base) ∞ d.coord (c.coord.symm (c.coord x)):=
    (c.coord.left_inv hxc).symm ▸ d.smooth.contMDiffAt (d.coord.open_source.mem_nhds hxd)
  have hgd:DifferentiableAt ℝ g (c.coord x):=(hds.comp (c.coord x) hci).contDiffAt.differentiableAt (by simp)
  have hη:ContDiff ℝ ∞ η:=hχ.comp (contDiff_apply ℝ ℝ (1:Fin 2))
  have hpoint:g (c.coord x)=c.coord x:=by dsimp [g]; rw [c.coord.left_inv hxc,hagree]
  have hηweight:η (c.coord x)∈ Icc (0:ℝ) 1:=by
    change χ (c.coord x 1)∈ _
    rwa [c.time x hxc]
  have hB:=ZUZ hgd (hη.differentiable (by simp) _)
    hpoint (ZhQ c.coord d.coord c.smooth c.inverse_smooth
      d.smooth d.inverse_smooth c.time d.time hxc hxd).2.1 hpos hηweight
  have heq:H ∘ c.coord.symm=ᶠ[𝓝 (c.coord x)] zHq g η:=by
    filter_upwards [c.coord.open_target.mem_nhds (c.coord.map_source hxc)] with z hz
    change (1-χ (F (c.coord.symm z))) • c.coord (c.coord.symm z) +
      χ (F (c.coord.symm z)) • d.coord (c.coord.symm z)=_
    rw [← c.time _ (c.coord.map_target hz),c.coord.right_inv hz]
    rfl
  have hHcx:Function.Bijective (fderiv ℝ (H ∘ c.coord.symm) (c.coord x)):=by
    rw [heq.fderiv_eq]
    exact hB
  have hH:ContMDiffAt pM 𝓘(ℝ,Base) ∞ H x:=
    (Zha c d hχ hF).contMDiffAt
      ((c.coord.open_source.inter d.coord.open_source).mem_nhds ⟨hxc,hxd⟩)
  have hHc:ContMDiffAt 𝓘(ℝ,Base) 𝓘(ℝ,Base) ∞ (H ∘ c.coord.symm) (c.coord x):=
    ((c.coord.left_inv hxc).symm ▸ hH).comp (c.coord x) hci
  have hrestore:H=ᶠ[𝓝 x] (H ∘ c.coord.symm) ∘ c.coord:=by
    filter_upwards [c.coord.open_source.mem_nhds hxc] with y hy
    change H y=H (c.coord.symm (c.coord y))
    rw [c.coord.left_inv hy]
  have hcD:c.coord.MDifferentiable pM 𝓘(ℝ,Base):=
    ⟨c.smooth.mdifferentiableOn (by simp),c.inverse_smooth.mdifferentiableOn (by simp)⟩
  change Function.Bijective (mfderiv pM 𝓘(ℝ,Base) H x)
  rw [hrestore.mfderiv_eq,mfderiv_comp x (hHc.mdifferentiableAt (by simp))
    (hcD.mdifferentiableAt hxc),mfderiv_eq_fderiv]
  exact hHcx.comp (hcD.mfderiv_bijective hxc)
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M] {F:M→ ℝ}
lemma zPq (c d:zeV F) {χ:ℝ→ ℝ} {x:M}
    (hx:χ (F x)=0):ziU c d χ x=c.coord x:=by
  simp [ziU,hx]
lemma zPp (c d:zeV F) {χ:ℝ→ ℝ} {x:M}
    (hx:χ (F x)=1):ziU c d χ x=d.coord x:=by
  simp [ziU,hx]
lemma ZTz (c d:zeV F) {χ:ℝ→ ℝ} {x:M} {t:ℝ}
    (hc:c.coord x= ![0,t]) (hd:d.coord x= ![0,t]):
    ziU c d χ x= ![0,t]:=by
  simp only [ziU,hc,hd]
  rw [← add_smul]
  simp
lemma ZTB (c d:zeV F) {χ:ℝ→ ℝ} {x:M}
    (hc:x∈ c.coord.source) (hd:x∈ d.coord.source):
    ziU c d χ x 1=F x:=by
  change (1-χ (F x)) * c.coord x 1 + χ (F x) * d.coord x 1=F x
  rw [c.time x hc,d.time x hd]
  ring
public def zmq (l r:ℝ) (t:ℝ):ℝ:=Real.smoothTransition ((t-l)/(r-l))
lemma ZhP (l r:ℝ):ContDiff ℝ ∞ (zmq l r):=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
lemma ZU1 (l r t:ℝ):zmq l r t∈ Icc (0:ℝ) 1:=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
lemma zPY {l r t:ℝ} (hlr:l < r) (ht:t≤ l):
    zmq l r t=0:=by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr hlr).le
lemma zPX {l r t:ℝ} (hlr:l < r) (ht:r≤ t):
    zmq l r t=1:=by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (sub_pos.mpr hlr)).mpr
  linarith
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M] {F:M→ ℝ}
lemma Zg8 (c d:zeV F)
    (hF:Continuous F) {l r:ℝ} (hlr:l < r) {x:M} (hx:F x < l):
    ziU c d (zmq l r)=ᶠ[𝓝 x] c.coord:=by
  filter_upwards [hF.continuousAt.eventually (isOpen_Iio.mem_nhds hx)] with y hy
  exact zPq c d (zPY hlr hy.le)
lemma Zg9 (c d:zeV F)
    (hF:Continuous F) {l r:ℝ} (hlr:l < r) {x:M} (hx:r < F x):
    ziU c d (zmq l r)=ᶠ[𝓝 x] d.coord:=by
  filter_upwards [hF.continuousAt.eventually (isOpen_Ioi.mem_nhds hx)] with y hy
  exact zPp c d (zPX hlr hy.le)
lemma zeV.regular (c:zeV F) {x:M}
    (hx:x∈ c.coord.source):
    Function.Bijective (mfderiv pM 𝓘(ℝ,Base) c.coord x):=by
  have hD:c.coord.MDifferentiable pM 𝓘(ℝ,Base):=
    ⟨c.smooth.mdifferentiableOn (by simp),c.inverse_smooth.mdifferentiableOn (by simp)⟩
  exact hD.mfderiv_bijective hx
lemma ZSO {a b c:ℝ} (hab:a < b) (hbc:b < c)
    {V:Set ℝ} (hV:V∈ 𝓝 b):
    ∃ l r,a < l∧l < b∧b < r∧r < c∧Icc l r ⊆ V:=by
  obtain ⟨s,t,hbst,hst⟩:=mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem hV (Ioo_mem_nhds hab hbc))
  have hs:a < b:=hab
  have hsa:a < t:=(hst ⟨hbst.1,hbst.2⟩).2.1.trans hbst.2
  let l:=(max a s + b)/2
  let r:=(b + min c t)/2
  have hmax:max a s < b:=max_lt hab hbst.1
  have hmin:b < min c t:=lt_min hbc hbst.2
  refine ⟨l,r,?_,?_,?_,?_,?_⟩
  · dsimp [l]; have:=le_max_left a s; linarith
  · dsimp [l]; linarith
  · dsimp [r]; linarith
  · dsimp [r]; have:=min_le_left c t; linarith
  · intro x hx
    apply (hst ?_).1
    constructor
    · have:=le_max_right a s; dsimp [l] at hx; linarith [hx.1]
    · have:=min_le_right c t; dsimp [r] at hx; linarith [hx.2]
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M] {F:M→ ℝ}
public def zHp (c d:zeV F) (l r:ℝ):Set M:=
  (c.coord.source ∩ F ⁻¹' Iio l) ∪ (c.coord.source ∩ d.coord.source) ∪
    (d.coord.source ∩ F ⁻¹' Ioi r)
lemma ZUV (c d:zeV F) (l r:ℝ)
    (hF:Continuous F):IsOpen (zHp c d l r):=
  ((c.coord.open_source.inter (isOpen_Iio.preimage hF)).union
    (c.coord.open_source.inter d.coord.open_source)).union
      (d.coord.open_source.inter (isOpen_Ioi.preimage hF))
lemma ZUW (c d:zeV F) {l r:ℝ} (hlr:l < r)
    (hF:ContMDiff pM 𝓘(ℝ) ∞ F):
    ContMDiffOn pM 𝓘(ℝ,Base) ∞ (ziU c d (zmq l r))
      (zHp c d l r):=by
  intro x hx
  rcases hx with (⟨hc,ht⟩ | ⟨hc,hd⟩) | ⟨hd,ht⟩
  · exact ((c.smooth.contMDiffAt (c.coord.open_source.mem_nhds hc)).congr_of_eventuallyEq
      (Zg8 c d hF.continuous hlr ht)).contMDiffWithinAt
  · exact ((Zha c d (ZhP l r) hF).contMDiffAt
      ((c.coord.open_source.inter d.coord.open_source).mem_nhds ⟨hc,hd⟩)).contMDiffWithinAt
  · exact ((d.smooth.contMDiffAt (d.coord.open_source.mem_nhds hd)).congr_of_eventuallyEq
      (Zg9 c d hF.continuous hlr ht)).contMDiffWithinAt
lemma ZUX (c d:zeV F) {l r:ℝ} (hlr:l < r)
    {x:M} (hx:x∈ zHp c d l r):
    ziU c d (zmq l r) x 1=F x:=by
  rcases hx with (⟨hc,ht⟩ | ⟨hc,hd⟩) | ⟨hd,ht⟩
  · rw [zPq c d (zPY hlr ht.le)]
    exact c.time x hc
  · exact ZTB c d hc hd
  · rw [zPp c d (zPX hlr ht.le)]
    exact d.time x hd
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [SigmaCompactSpace M] [Nonempty M]
lemma ZCJ {F:M→ ℝ} (hF:ContMDiff pM 𝓘(ℝ) ∞ F)
    {γ:ℝ→ M} {a b e:ℝ} (hab:a < b) (hbe:b < e)
    (hγ: ∀ t∈ Icc a e,ContinuousAt γ t)
    {W:Set ℝ} (hW:W∈ 𝓝 b) (hIW:Icc a e ⊆ W)
    (c d:zeV F)
    (hc: ∀ t∈ Icc a b,∀ᶠ s in 𝓝[W] t,
      γ s∈ c.coord.source∧c.coord (γ s)= ![0,s])
    (hd: ∀ t∈ Icc b e,∀ᶠ s in 𝓝[W] t,
      γ s∈ d.coord.source∧d.coord (γ s)= ![0,s]):
    ∃ k:zeV F,∀ t∈ Icc a e,∀ᶠ s in 𝓝[W] t,
      γ s∈ k.coord.source∧k.coord (γ s)= ![0,s]:=by
  have hcb: ∀ᶠ s in 𝓝 b,γ s∈ c.coord.source∧c.coord (γ s)= ![0,s]:=by
    simpa only [nhdsWithin_eq_nhds.mpr hW] using hc b ⟨hab.le,le_rfl⟩
  have hdb: ∀ᶠ s in 𝓝 b,γ s∈ d.coord.source∧d.coord (γ s)= ![0,s]:=by
    simpa only [nhdsWithin_eq_nhds.mpr hW] using hd b ⟨le_rfl,hbe.le⟩
  obtain ⟨d',hsource,haxis,hpos⟩:=c.ZKW d (γ b)
    (Filter.Eventually.self_of_nhds hcb).1 (Filter.Eventually.self_of_nhds hdb).1
  have hd': ∀ t∈ Icc b e,∀ᶠ s in 𝓝[W] t,
      γ s∈ d'.coord.source∧d'.coord (γ s)= ![0,s]:=by
    intro t ht
    filter_upwards [hd t ht] with s hs
    exact ⟨hsource.symm ▸ hs.1,haxis _ _ hs.2⟩
  have hdb': ∀ᶠ s in 𝓝 b,γ s∈ d'.coord.source∧d'.coord (γ s)= ![0,s]:=by
    simpa only [nhdsWithin_eq_nhds.mpr hW] using hd' b ⟨le_rfl,hbe.le⟩
  obtain ⟨V,hV,hbV,hVsub,hVpos⟩:=c.ZKS d' (γ b)
    (Filter.Eventually.self_of_nhds hcb).1 (Filter.Eventually.self_of_nhds hdb').1 hpos
  have hcommon: ∀ᶠ s in 𝓝 b,γ s∈ V∧
      (γ s∈ c.coord.source∧c.coord (γ s)= ![0,s])∧
      (γ s∈ d'.coord.source∧d'.coord (γ s)= ![0,s]):=by
    filter_upwards [(hγ b ⟨hab.le,hbe.le⟩).eventually (hV.mem_nhds hbV),hcb,hdb'] with s hs hcs hds
    exact ⟨hs,hcs,hds⟩
  obtain ⟨O,hOsub,hO,hbO⟩:=eventually_nhds_iff.mp hcommon
  obtain ⟨l,r,hal,hlb,hbr,hre,hlrsub⟩:=
    ZSO hab hbe (hO.mem_nhds hbO)
  have hlr:l < r:=hlb.trans hbr
  let H:=ziU c d' (zmq l r)
  let U:=zHp c d' l r
  have hU:IsOpen U:=ZUV c d' l r hF.continuous
  have hHgerm: ∀ t∈ Icc a e,∀ᶠ s in 𝓝[W] t,
      γ s∈ U∧H (γ s)= ![0,s]:=by
    intro t ht
    by_cases htl:t < l
    · have hct:=hc t ⟨ht.1,htl.le.trans hlb.le⟩
      filter_upwards [hct,nhdsWithin_le_nhds (isOpen_Iio.mem_nhds htl)] with s hs hsl
      refine ⟨Or.inl (Or.inl ⟨hs.1,?_⟩),?_⟩
      · change F (γ s) < l
        rw [← c.time _ hs.1,hs.2]
        exact hsl
      · change ziU c d' (zmq l r) (γ s)=_
        rw [zPq c d' (zPY hlr ?_)]
        · exact hs.2
        · rw [← c.time _ hs.1,hs.2]; exact hsl.le
    · by_cases hrt:r < t
      · have hdt:=hd' t ⟨hbr.le.trans hrt.le,ht.2⟩
        filter_upwards [hdt,nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hrt)] with s hs hrs
        refine ⟨Or.inr ⟨hs.1,?_⟩,?_⟩
        · change r < F (γ s)
          rw [← d'.time _ hs.1,hs.2]; exact hrs
        · change ziU c d' (zmq l r) (γ s)=_
          rw [zPp c d' (zPX hlr ?_)]
          · exact hs.2
          · rw [← d'.time _ hs.1,hs.2]; exact hrs.le
      · have htO:=hlrsub ⟨le_of_not_gt htl,le_of_not_gt hrt⟩
        filter_upwards [nhdsWithin_le_nhds (hO.mem_nhds htO)] with s hs
        have hsc:=hOsub s hs
        exact ⟨Or.inl (Or.inr ⟨hsc.2.1.1,hsc.2.2.1⟩),
          ZTz c d' hsc.2.1.2 hsc.2.2.2⟩
  let K:=γ '' Icc a e
  have hK:IsCompact K:=isCompact_Icc.image_of_continuousOn
    (fun t ht=>(hγ t ht).continuousWithinAt)
  have hKU:K ⊆ U:=by
    rintro x ⟨t,ht,rfl⟩
    exact (mem_of_mem_nhdsWithin (hIW ht) (hHgerm t ht)).1
  have hHi:K.InjOn H:=by
    rintro x ⟨t,ht,rfl⟩ y ⟨s,hs,rfl⟩ heq
    have hta:=(mem_of_mem_nhdsWithin (hIW ht) (hHgerm t ht)).2
    have hsa:=(mem_of_mem_nhdsWithin (hIW hs) (hHgerm s hs)).2
    have hts:t=s:=by
      have hh:=congrFun (hta.symm.trans (heq.trans hsa)) (1:Fin 2)
      exact hh
    rw [hts]
  have hHr: ∀ x∈ K,Function.Bijective (mfderiv pM 𝓘(ℝ,Base) H x):=by
    rintro x ⟨t,ht,rfl⟩
    by_cases htl:t < l
    · have hct:=mem_of_mem_nhdsWithin (hIW ht) (hc t ⟨ht.1,htl.le.trans hlb.le⟩)
      have hFt:F (γ t)=t:=by rw [← c.time _ hct.1,hct.2]; rfl
      have heq:=Zg8 c d' hF.continuous hlr (hFt ▸ htl)
      change Function.Bijective (mfderiv pM 𝓘(ℝ,Base)
        (ziU c d' (zmq l r)) (γ t))
      rw [heq.mfderiv_eq]
      exact c.regular hct.1
    · by_cases hrt:r < t
      · have hdt:=mem_of_mem_nhdsWithin (hIW ht) (hd' t ⟨hbr.le.trans hrt.le,ht.2⟩)
        have hFt:F (γ t)=t:=by rw [← d'.time _ hdt.1,hdt.2]; rfl
        have heq:=Zg9 c d' hF.continuous hlr (hFt ▸ hrt)
        change Function.Bijective (mfderiv pM 𝓘(ℝ,Base)
          (ziU c d' (zmq l r)) (γ t))
        rw [heq.mfderiv_eq]
        exact d'.regular hdt.1
      · have htcommon:=hOsub t (hlrsub ⟨le_of_not_gt htl,le_of_not_gt hrt⟩)
        exact ZTA c d' (ZhP l r) hF (γ t)
          htcommon.2.1.1 htcommon.2.2.1 (htcommon.2.2.2.trans htcommon.2.1.2.symm)
          (hVpos _ htcommon.1) (ZU1 l r _)
  obtain ⟨k,hKk,hkf⟩:=ZpX hK hU hKU
    (ZUW c d' hlr hF) (fun x hx=>ZUX c d' hlr hx) hHi hHr
  refine ⟨k,?_⟩
  intro t ht
  have htk:γ t∈ k.coord.source:=hKk ⟨t,ht,rfl⟩
  filter_upwards [((hγ t ht).eventually (k.coord.open_source.mem_nhds htk)).filter_mono nhdsWithin_le_nhds,hHgerm t ht] with s hs hsg
  exact ⟨hs,(hkf hs).trans hsg.2⟩
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
lemma ZkF (P:zbF pM M)
    {F:M→ ℝ} (hF:ContMDiff pM 𝓘(ℝ) ∞ F)
    (hFP: ∀ s∈ Icc P.start P.finish,F (P.curve s)=s):
    ∃ (τ:ℕ→ ℝ) (N:ℕ),τ 0=P.start∧Monotone τ∧
      (∀ n,τ n∈ Icc P.start P.finish)∧(∀ n≥ N,τ n=P.finish)∧
      ∀ n,∃ c:zeV F,
        ∀ s∈ Icc (τ n) (τ (n+1)),∀ᶠ u in 𝓝[Icc P.start P.finish] s,
          P.curve u∈ c.coord.source∧c.coord (P.curve u)= ![0,u]:=by
  classical
  choose d J hJ htJ hds hdi hdF haxis using
    fun t:Icc P.start P.finish=>Zhc P hF hFP t.property
  let C:Icc P.start P.finish→ Set (Icc P.start P.finish):=
    fun t=>(fun s:Icc P.start P.finish=>(s:ℝ)) ⁻¹' J t
  have hC: ∀ t,IsOpen (C t):=fun t=>(hJ t).preimage continuous_subtype_val
  have hcover:univ ⊆ ⋃ t,C t:=by
    intro t _
    exact mem_iUnion.mpr ⟨t,htJ t⟩
  obtain ⟨τ,hzero,hmono,⟨N,hend⟩,hsub⟩:=
    exists_monotone_Icc_subset_open_cover_Icc P.start_lt_finish.le hC hcover
  refine ⟨fun n=>(τ n:ℝ),N,hzero,fun _ _ h=>hmono h,fun n=>(τ n).property,hend,?_⟩
  intro n
  obtain ⟨t,ht⟩:=hsub n
  refine ⟨⟨d t,hds t,hdi t,hdF t⟩,?_⟩
  intro s hs
  have hsP:s∈ Icc P.start P.finish:=
    ⟨(τ n).property.1.trans hs.1,hs.2.trans (τ (n+1)).property.2⟩
  have hsJ:s∈ J t:=ht (show (⟨s,hsP⟩:Icc P.start P.finish)∈ Icc (τ n) (τ (n+1)) from hs)
  filter_upwards [nhdsWithin_le_nhds ((hJ t).mem_nhds hsJ),
    self_mem_nhdsWithin] with u huJ huW
  exact ⟨(haxis t u huJ).1,(haxis t u huJ).2.trans (by rw [hFP u huW])⟩
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [SigmaCompactSpace M] [Nonempty M]
lemma Zom (P:zbF pM M)
    {F:M→ ℝ} (hF:ContMDiff pM 𝓘(ℝ) ∞ F)
    (hFP: ∀ t∈ Icc P.start P.finish,F (P.curve t)=t):
    ∃ c:zeV F,∀ t∈ Icc P.start P.finish,
      ∀ᶠ s in 𝓝[Icc P.start P.finish] t,
        P.curve s∈ c.coord.source∧c.coord (P.curve s)= ![0,s]:=by
  obtain ⟨τ,N,hzero,hmono,hbounds,hend,hcharts⟩:=ZkF P hF hFP
  have hγ: ∀ t∈ Icc P.start P.finish,ContinuousAt P.curve t:=by
    intro t ht
    exact (P.smooth.contMDiffAt (P.domain_open.mem_nhds (P.interval_subset ht))).continuousAt
  have hstep: ∀ n:ℕ,∃ c:zeV F,
      ∀ t∈ Icc P.start (τ n),∀ᶠ s in 𝓝[Icc P.start P.finish] t,
        P.curve s∈ c.coord.source∧c.coord (P.curve s)= ![0,s]:=by
    intro n
    induction n with
    | zero=>
      obtain ⟨c,hc⟩:=hcharts 0
      refine ⟨c,?_⟩
      intro t ht
      have ht0:t=P.start:=le_antisymm (ht.2.trans_eq hzero) ht.1
      apply hc t
      constructor
      · rw [ht0,hzero]
      · rw [ht0]
        exact (hbounds 1).1
    | succ n ih=>
      obtain ⟨c,hc⟩:=ih
      obtain ⟨d,hd⟩:=hcharts n
      by_cases hn:τ n=P.start
      · refine ⟨d,?_⟩
        intro t ht
        exact hd t ⟨hn.symm ▸ ht.1,ht.2⟩
      · by_cases heq:τ (n+1)=τ n
        · refine ⟨c,?_⟩
          intro t ht
          exact hc t ⟨ht.1,heq ▸ ht.2⟩
        · have hsn:P.start < τ n:=lt_of_le_of_ne (hbounds n).1 (Ne.symm hn)
          have hns:τ n < τ (n+1):=lt_of_le_of_ne (hmono (Nat.le_succ n)) (Ne.symm heq)
          apply ZCJ hF hsn hns
            (fun t ht=>hγ t ⟨ht.1,ht.2.trans (hbounds (n+1)).2⟩)
            (Icc_mem_nhds hsn (hns.trans_le (hbounds (n+1)).2))
            (fun t ht=>⟨ht.1,ht.2.trans (hbounds (n+1)).2⟩) c d hc hd
  obtain ⟨c,hc⟩:=hstep N
  refine ⟨c,?_⟩
  intro t ht
  apply hc t
  rwa [hend N le_rfl]
end FS
end SR
end
section
open Set Filter Metric
open scoped Topology
namespace SR
namespace FS
open JP (Base)
lemma ZG3 {a b:ℝ} (hab:a≤ b) {U:Set ℝ}
    (hU:IsOpen U) (hI:Icc a b ⊆ U):
    ∃ δ:ℝ,0 < δ∧Icc (a-δ) (b+δ) ⊆ U:=by
  obtain ⟨δ,hδ,hsub⟩:=isCompact_Icc.exists_cthickening_subset_open hU hI
  refine ⟨δ,hδ,?_⟩
  intro x hx
  apply hsub
  by_cases hxa:x < a
  · apply mem_cthickening_of_dist_le x a δ (Icc a b) ⟨le_rfl,hab⟩
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hxa.le)]
    linarith [hx.1]
  · by_cases hbx:b < x
    · apply mem_cthickening_of_dist_le x b δ (Icc a b) ⟨hab,le_rfl⟩
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hbx.le)]
      linarith [hx.2]
    · exact mem_cthickening_of_dist_le x x δ (Icc a b)
        ⟨le_of_not_gt hxa,le_of_not_gt hbx⟩ (by simpa using hδ.le)
lemma zrz {a b:ℝ} (hab:a≤ b) {U:Set Base}
    (hU:IsOpen U) (haxis: ∀ t∈ Icc a b,(![0,t]:Base)∈ U):
    ∃ δ:ℝ,0 < δ∧ ∀ x∈ Icc (-δ) δ,∀ t∈ Icc (a-δ) (b+δ),
      (![x,t]:Base)∈ U:=by
  let T:ℝ × ℝ→ Base:=fun z=> ![z.1,z.2]
  have hT:Continuous T:=by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  have hTU:({0}:Set ℝ) ×ˢ Icc a b ⊆ T ⁻¹' U:=by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    obtain rfl:x=0:=hx
    exact haxis t ht
  obtain ⟨V,W,hV,hW,h0V,hIW,hVW⟩:=
    generalized_tube_lemma isCompact_singleton isCompact_Icc (hU.preimage hT) hTU
  obtain ⟨r,hr,hrV⟩:=Metric.isOpen_iff.mp hV 0 (h0V (by simp))
  obtain ⟨η,hη,hηW⟩:=ZG3 hab hW hIW
  let δ:=min (r/2) η
  have hδ:0 < δ:=lt_min (half_pos hr) hη
  refine ⟨δ,hδ,?_⟩
  intro x hx t ht
  change (x,t)∈ T ⁻¹' U
  apply hVW
  constructor
  · apply hrV
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    have hδr:δ < r:=(min_le_left _ _).trans_lt (half_lt_self hr)
    constructor <;> linarith [hx.1,hx.2]
  · apply hηW
    have hδη:δ≤ η:=min_le_right _ _
    constructor <;> linarith [ht.1,ht.2]
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [SigmaCompactSpace M]
lemma ZSg (P:zbF pM M):
    ∃ (c:OpenPartialHomeomorph M Base) (δ:ℝ),0 < δ∧
      ContMDiffOn pM 𝓘(ℝ,Base) ∞ c c.source∧
      ContMDiffOn 𝓘(ℝ,Base) pM ∞ c.symm c.target∧
      (∀ t∈ Icc P.start P.finish,P.curve t∈ c.source∧c (P.curve t)= ![0,t])∧
      (∀ x∈ Icc (-δ) δ,∀ t∈ Icc (P.start-δ) (P.finish+δ),(![x,t]:Base)∈ c.target):=by
  let:Nonempty M:=⟨P.curve P.start⟩
  obtain ⟨F,hF,hFP⟩:=ZRz P
  obtain ⟨c,hc⟩:=Zom P hF hFP
  have haxis: ∀ t∈ Icc P.start P.finish,
      P.curve t∈ c.coord.source∧c.coord (P.curve t)= ![0,t]:=by
    intro t ht
    change t∈ {s:ℝ | P.curve s∈ c.coord.source∧c.coord (P.curve s)= ![0,s]}
    exact mem_of_mem_nhdsWithin ht (hc t ht)
  obtain ⟨δ,hδ,hrect⟩:=zrz P.start_lt_finish.le c.coord.open_target (by
    intro t ht
    rw [← (haxis t ht).2]
    exact c.coord.map_source (haxis t ht).1)
  exact ⟨c.coord,δ,hδ,c.smooth,c.inverse_smooth,haxis,hrect⟩
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma ZSh (P:zbF pM M)
    {f:M→ V} (hf:ContMDiff pM 𝓘(ℝ,V) ∞ f):
    ∃ (c:OpenPartialHomeomorph M Base) (δ:ℝ) (φ:Base→ V) (U:Set Base),
      0 < δ∧ContMDiffOn pM 𝓘(ℝ,Base) ∞ c c.source∧
      ContMDiffOn 𝓘(ℝ,Base) pM ∞ c.symm c.target∧
      ContDiff ℝ ∞ φ∧IsOpen U∧U ⊆ c.target∧EqOn φ (f ∘ c.symm) U∧
      (∀ t∈ Icc P.start P.finish,P.curve t∈ c.source∧c (P.curve t)= ![0,t])∧
      (∀ x∈ Icc (-δ) δ,∀ t∈ Icc (P.start-δ) (P.finish+δ),(![x,t]:Base)∈ U):=by
  obtain ⟨c,δ,hδ,hcs,hci,haxis,hrect⟩:=ZSg P
  let T:ℝ × ℝ→ Base:=fun z=> ![z.1,z.2]
  have hT:Continuous T:=by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  let K:=T '' (Icc (-δ) δ ×ˢ Icc (P.start-δ) (P.finish+δ))
  have hK:IsCompact K:=(isCompact_Icc.prod isCompact_Icc).image hT
  have hKt:K ⊆ c.target:=by
    rintro x ⟨⟨s,t⟩,⟨hs,ht⟩,rfl⟩
    exact hrect s hs t ht
  have hlocal:ContDiffOn ℝ ∞ (f ∘ c.symm) c.target:=
    (hf.comp_contMDiffOn hci).contDiffOn
  obtain ⟨U,hU,hKU,hUt,φ,hφ,hEq⟩:=
    zax.zfT hK c.open_target hKt hlocal
  refine ⟨c,δ,φ,U,hδ,hcs,hci,hφ,hU,hUt,hEq,haxis,?_⟩
  intro x hx t ht
  exact hKU ⟨(x,t),⟨hx,ht⟩,rfl⟩
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma zUA (P:zbF pM M)
    (c:OpenPartialHomeomorph M Base) {f:M→ V}
    (hf:ContMDiff pM 𝓘(ℝ,V) ∞ f) {φ:Base→ V}
    (hφ:ContDiff ℝ ∞ φ) {U:Set Base} (hEq:EqOn φ (f ∘ c.symm) U)
    (haxis: ∀ t∈ Icc P.start P.finish,
      P.curve t∈ c.source∧c (P.curve t)= ![0,t])
    (hUaxis: ∀ t∈ Icc P.start P.finish,(![0,t]:Base)∈ U)
    {t:ℝ} (ht:t∈ Icc P.start P.finish):
    fderiv ℝ φ (![0,t]:Base) (![0,1]:Base)=deriv (f ∘ P.curve) t:=by
  have heq:EqOn (φ ∘ zaJ) (f ∘ P.curve) (Icc P.start P.finish):=by
    intro s hs
    rw [Function.comp_apply,zdN,hEq (hUaxis s hs)]
    change f (c.symm (![0,s]:Base))=f (P.curve s)
    rw [← (haxis s hs).2,c.left_inv (haxis s hs).1]
  have hD:=((hφ.differentiable (by simp) (zaJ t)).hasFDerivAt).comp_hasDerivAt t
    zaJ.hasFDerivAt.hasDerivAt
  have hD':=hD.hasDerivWithinAt.congr_of_mem (fun s hs=>(heq hs).symm) ht
  have hfD:=((hf.contMDiffAt.comp t
    (P.smooth.contMDiffAt (P.domain_open.mem_nhds (P.interval_subset ht)))).contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hd:=((uniqueDiffOn_Icc P.start_lt_finish) t ht).eq_deriv (Icc P.start P.finish)
    hfD.hasDerivWithinAt hD'
  simpa only [zdN] using hd.symm
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  {f:M→ PT 3} {p:M}
lemma zU1 (c:zc2 f p)
    {γ:ℝ→ M} {a:ℝ} (e:ℝ→ ℝ) (he:ContDiff ℝ ∞ e) (he0:e a=0)
    (hγ:γ=ᶠ[𝓝 a] c.zd9 ∘ e):deriv (f ∘ γ) a=0:=by
  have heD:=(he.differentiable (by simp) a).hasDerivAt
  have haD:=zaJ.hasFDerivAt.comp_hasDerivAt a heD
  have hstd:=(zno (zaJ (e a))).comp_hasDerivAt a haD
  have hz:zf3 (zaJ (e a))
      (zaJ (deriv e a))=0:=by
    rw [he0,map_zero]
    apply Prod.ext
    · ext i
      fin_cases i <;> simp [zf3,zdN]
    · simp [zf3,zdN]
  rw [hz] at hstd
  have htar:=(c.target_smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt a hstd
  have h0:(0:Base)∈ c.source.target:=by
    rw [← c.source_center]
    exact c.source.map_source c.source_mem
  have hnear: ∀ᶠ t in 𝓝 a,zaJ (e t)∈ c.source.target:=by
    apply (c.source.open_target.preimage (zaJ.continuous.comp he.continuous)).mem_nhds
    change zaJ (e a)∈ c.source.target
    rw [he0,map_zero]
    exact h0
  have hEq:f ∘ γ=ᶠ[𝓝 a] c.target ∘ (zcW ∘ (zaJ ∘ e)):=by
    filter_upwards [hγ,hnear] with t ht htS
    have hm:=c.model_eq (c.source.symm (zaJ (e t))) (c.source.map_target htS)
    rw [c.source.right_inv htS] at hm
    simpa only [Function.comp_apply,ht,zc2.zd9] using hm
  rw [hEq.deriv_eq]
  exact htar.deriv.trans (map_zero _)
lemma zkm.zV6 [T2Space M]
    {q:M} (A:zkm f p q):
    deriv (f ∘ A.arc.curve) A.arc.start=0∧
      deriv (f ∘ A.arc.curve) A.arc.finish=0:=
  ⟨zU1 A.left A.leftParameter A.left_smooth A.left_zero A.left_germ,
    zU1 A.right A.rightParameter A.right_smooth A.right_zero A.right_germ⟩
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  {f:M→ PT 3} {p:M}
lemma zc2.derivative_ne_zero (c:zc2 f p)
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f):
    mfderiv pM 𝓘(ℝ,PT 3) f p≠ 0:=by
  intro hzero
  have h0:(0:Base)∈ c.source.target:=by
    rw [← c.source_center]
    exact c.source.map_source c.source_mem
  have hinv:c.source.symm 0=p:=by
    rw [← c.source_center,c.source.left_inv c.source_mem]
  have hstd0:zcW (0:Base)=0:=by
    apply Prod.ext
    · ext i; fin_cases i <;> simp [zcW]
    · simp [zcW]
  have heq:f ∘ c.source.symm=ᶠ[𝓝 (0:Base)] c.target ∘ zcW:=by
    filter_upwards [c.source.open_target.mem_nhds h0] with x hx
    have h:=c.model_eq (c.source.symm x) (c.source.map_target hx)
    rwa [c.source.right_inv hx] at h
  have hcomp0:fderiv ℝ (f ∘ c.source.symm) 0=0:=by
    rw [← mfderiv_eq_fderiv,mfderiv_comp 0 (hf.mdifferentiable (by simp) _)
      ((c.source_inverse_smooth.contMDiffAt (c.source.open_target.mem_nhds h0)).mdifferentiableAt (by simp)),
      ]
    have hz:mfderiv pM 𝓘(ℝ,PT 3) f (c.source.symm 0)=0:=
      hinv.symm ▸ hzero
    rw [hz]
    exact ContinuousLinearMap.zero_comp _
  have htD:c.target.MDifferentiable 𝓘(ℝ,Base × ℝ) 𝓘(ℝ,PT 3):=
    ⟨c.target_smooth.contMDiff.contMDiffOn.mdifferentiableOn (by simp),
      c.target_inverse_smooth.contMDiffOn.mdifferentiableOn (by simp)⟩
  have htI:Function.Injective (fderiv ℝ c.target 0):=by
    rw [← mfderiv_eq_fderiv]
    exact htD.mfderiv_injective c.target_mem
  have hv:=congrArg (fun L:Base→L[ℝ] PT 3=>L (![1,0]:Base))
    (heq.fderiv_eq.symm.trans hcomp0)
  rw [fderiv_comp 0 (c.target_smooth.differentiable (by simp) _)
    (zno 0).differentiableAt,
    (zno 0).fderiv,hstd0] at hv
  have hval:zf3 0 (![1,0]:Base)=(0,1):=by
    apply Prod.ext
    · ext i; fin_cases i <;> simp [zf3]
    · simp [zf3]
  change fderiv ℝ c.target 0 (zf3 0 (![1,0]:Base))=0 at hv
  rw [hval] at hv
  have hh:=htI (hv.trans (map_zero _).symm)
  have hs:=congrArg Prod.snd hh
  norm_num at hs
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma zYn (L:Base→L[ℝ] V)
    (hL:L≠ 0) (hv:L (![0,1]:Base)=0):L (![1,0]:Base)≠ 0:=by
  intro hh
  apply hL
  ext x
  have hx:x=(x 0) • (![1,0]:Base) + (x 1) • (![0,1]:Base):=by
    ext i
    fin_cases i <;> simp
  rw [hx,map_add,map_smul,map_smul,hh,hv]
  simp
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
lemma zUH (c:OpenPartialHomeomorph M Base)
    (hcs:ContMDiffOn pM 𝓘(ℝ,Base) ∞ c c.source)
    (hci:ContMDiffOn 𝓘(ℝ,Base) pM ∞ c.symm c.target)
    {f:M→ V} (hf:ContMDiff pM 𝓘(ℝ,V) ∞ f)
    {φ:Base→ V} {U:Set Base} (hU:IsOpen U) (hUt:U ⊆ c.target)
    (hEq:EqOn φ (f ∘ c.symm) U) {x:Base} (hx:x∈ U)
    (hn:mfderiv pM 𝓘(ℝ,V) f (c.symm x)≠ 0):fderiv ℝ φ x≠ 0:=by
  intro hz
  apply hn
  have hcD:c.symm.MDifferentiable 𝓘(ℝ,Base) pM:=
    ⟨hci.mdifferentiableOn (by simp),hcs.mdifferentiableOn (by simp)⟩
  have hsur:=(hcD.mfderiv_bijective (hUt hx)).2
  rw [(hEq.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq,← mfderiv_eq_fderiv,
    mfderiv_comp x (hf.mdifferentiable (by simp) _) (hcD.mdifferentiableAt (hUt hx))] at hz
  ext v
  obtain ⟨w,rfl⟩:=hsur v
  exact congrArg (fun L=>L w) hz
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {f:M→ PT 3} {p q:M}
lemma Zwb
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    (A:zkm f p q):Nonempty (zfQ A):=by
  obtain ⟨c,δ,φ,U,hδ,hcs,hci,hφ,hU,hUt,hEq,haxis,hrect⟩:=ZSh A.arc hf
  have hUaxis: ∀ t∈ Icc A.arc.start A.arc.finish,(![0,t]:Base)∈ U:=by
    intro t ht
    apply hrect 0 ⟨by linarith,by linarith⟩ t
    constructor <;> linarith [ht.1,ht.2]
  have hrecover: ∀ t∈ Icc A.arc.start A.arc.finish,c.symm (![0,t]:Base)=A.arc.curve t:=by
    intro t ht
    rw [← (haxis t ht).2,c.left_inv (haxis t ht).1]
  have hleft:fderiv ℝ φ (![0,A.arc.start]:Base) (![0,1]:Base)=0:=
    (zUA A.arc c hf hφ hEq haxis hUaxis
      (left_mem_Icc.mpr A.arc.start_lt_finish.le)).trans A.zV6.1
  have hright:fderiv ℝ φ (![0,A.arc.finish]:Base) (![0,1]:Base)=0:=
    (zUA A.arc c hf hφ hEq haxis hUaxis
      (right_mem_Icc.mpr A.arc.start_lt_finish.le)).trans A.zV6.2
  have hregular: ∀ t∈ Ioo A.arc.start A.arc.finish,
      Function.Injective (fderiv ℝ φ (![0,t]:Base)):=by
    intro t ht
    apply (ztM c hcs hci hf hU hUt hEq (hUaxis t ⟨ht.1.le,ht.2.le⟩)).mpr
    rw [hrecover t ⟨ht.1.le,ht.2.le⟩]
    exact A.regular t ht
  refine ⟨⟨c,δ,hδ,hcs,hci,φ,hφ,U,hU,hUt,hEq,haxis,hrect,?_,hregular,hleft,hright⟩⟩
  intro t ht
  by_cases hl:t=A.arc.start
  · subst t
    apply zYn _ ?_ hleft
    apply zUH c hcs hci hf hU hUt hEq (hUaxis _ ht)
    rw [hrecover _ ht,A.source]
    exact A.left.derivative_ne_zero hf
  · by_cases hr:t=A.arc.finish
    · subst t
      apply zYn _ ?_ hright
      apply zUH c hcs hci hf hU hUt hEq (hUaxis _ ht)
      rw [hrecover _ ht,A.target]
      exact A.right.derivative_ne_zero hf
    · have hreg:=hregular t ⟨lt_of_le_of_ne ht.1 (Ne.symm hl),lt_of_le_of_ne ht.2 hr⟩
      intro hz
      have hh:=hreg (hz.trans (map_zero _).symm)
      have h0:=congrFun hh 0
      norm_num at h0
end FS
end SR
end
section
open Set Filter Matrix Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {f:M→ PT 3} {p q:M} {A:zkm f p q}
public def zfQ.zns (S:zfQ A) (t:ℝ):Fin 3→ ℝ:=
  EuclideanSpace.equiv (Fin 3) ℝ (fderiv ℝ S.model (zaJ t) (![1,0]:Base))
omit [IsManifold pM ∞ M] [T2Space M] [SigmaCompactSpace M] in
lemma zfQ.zx8 (S:zfQ A):
    ContDiff ℝ ∞ S.zns:=by
  have hD:=S.model_smooth.fderiv_right (m:= ∞) (by simp)
  exact (EuclideanSpace.equiv (Fin 3) ℝ).contDiff.comp
    ((hD.comp zaJ.contDiff).clm_apply contDiff_const)
omit [IsManifold pM ∞ M] [T2Space M] [SigmaCompactSpace M] in
lemma zfQ.zHu (S:zfQ A)
    {t:ℝ} (ht:t∈ Icc A.arc.start A.arc.finish):S.zns t≠ 0:=by
  intro hz
  apply S.transverse t ht
  apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
  simpa only [zfQ.zns,map_zero,zdN] using hz
end FS
end SR
end
section
open Set Filter Matrix
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma zrQ {v a:Fin 3→ ℝ}
    (hv:v≠ 0) (ha: ∀ r:ℝ,r • v≠ a):(zfW v a).IsInvertible:=by
  have hb:=zKg hv ha
  exact ⟨ContinuousLinearEquiv.ofBijective (zfW v a)
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2),rfl⟩
lemma zVd {v a:Fin 3→ ℝ}
    (hv:v≠ 0) (ha: ∀ r:ℝ,r • v≠ a):
    (zfW v a).inverse v=((0:Base),1):=by
  apply ((zrQ hv ha).inverse_apply_eq).mpr
  simp [zDK]
lemma ZGh (L:Base→L[ℝ] (Base × ℝ))
    (hL:L (![1,0]:Base)=((0:Base),1)):
    Function.Injective L↔(L (![0,1]:Base)).1≠ 0:=by
  have hsplit: ∀ x:Base,L x=(x 0) • L (![1,0]:Base) + (x 1) • L (![0,1]:Base):=by
    intro x
    have hx:x=(x 0) • (![1,0]:Base) + (x 1) • (![0,1]:Base):=by
      ext i; fin_cases i <;> simp
    conv_lhs=>rw [hx]
    rw [map_add,map_smul,map_smul]
  constructor
  · intro h hz
    have hEq:L (![0,1]:Base)=L (((L (![0,1]:Base)).2) • (![1,0]:Base)):=by
      rw [map_smul,hL]
      apply Prod.ext
      · simpa using hz
      · simp
    have h0:=congrFun (h hEq) 1
    norm_num at h0
  · intro hn x y hxy
    have hd:L (x-y)=0:=by rw [map_sub,hxy,sub_self]
    rw [hsplit,hL] at hd
    have hfst:=congrArg Prod.fst hd
    have h1:(x-y) 1=0:=by
      have hm:(x-y) 1 • (L (![0,1]:Base)).1=0:=by simpa using hfst
      exact (smul_eq_zero.mp hm).resolve_right hn
    have hsnd:=congrArg Prod.snd hd
    have h0:(x-y) 0=0:=by simpa [h1] using hsnd
    apply sub_eq_zero.mp
    ext i
    fin_cases i
    · exact h0
    · exact h1
end FS
end SR
end
section
open Set Filter Matrix
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
public def ziI (φ:Base→ PT 3) (x:Base):Base→L[ℝ] (Fin 3→ ℝ):=
  (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap.comp (fderiv ℝ φ x)
public def zdE (φ:Base→ PT 3) (x:Base):Fin 3→ ℝ:=
  ziI φ x (![1,0]:Base)
public def zdZ (φ:Base→ PT 3) (a:Fin 3→ ℝ) (x:Base):Base:=
  ((zfW (zdE φ x) a).inverse
    (ziI φ x (![0,1]:Base))).1
lemma zwc {φ:Base→ PT 3} (hφ:ContDiff ℝ ∞ φ):
    ContDiff ℝ ∞ (ziI φ):=
  contDiff_const.clm_comp (hφ.fderiv_right (m:= ∞) (by simp))
lemma zBT {φ:Base→ PT 3} (hφ:ContDiff ℝ ∞ φ):
    ContDiff ℝ ∞ (zdE φ):=
  (zwc hφ).clm_apply contDiff_const
lemma zMC {φ:Base→ PT 3} (hφ:ContDiff ℝ ∞ φ)
    {a:Fin 3→ ℝ} {U:Set Base}
    (hu: ∀ x∈ U,zdE φ x≠ 0)
    (ha: ∀ x∈ U,∀ r:ℝ,r • zdE φ x≠ a):
    ContDiffOn ℝ ∞ (zdZ φ a) U:=by
  have hu':=zBT hφ
  have hcross:ContDiff ℝ ∞ (fun x=>zdE φ x ⨯₃ a):=by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> dsimp [cross_apply] <;> fun_prop
  have hframe:ContDiff ℝ ∞ (fun x=>zfW (zdE φ x) a):=
    ((contDiff_const.smulRight hu').add contDiff_const).add (contDiff_const.smulRight hcross)
  intro x hx
  have hI:=(zrQ (hu x hx) (ha x hx)).contDiffAt_map_inverse.comp x hframe.contDiffAt
  exact (hI.clm_apply ((zwc hφ).clm_apply contDiff_const).contDiffAt).fst.contDiffWithinAt
lemma zE6 (φ:Base→ PT 3) (a:Fin 3→ ℝ) (x:Base)
    (hu:zdE φ x≠ 0)
    (ha: ∀ r:ℝ,r • zdE φ x≠ a):
    Function.Injective (fderiv ℝ φ x)↔zdZ φ a x≠ 0:=by
  let L:=(zfW (zdE φ x) a).inverse.comp (ziI φ x)
  have hframe:=zrQ hu ha
  have hI:Function.Injective (zfW (zdE φ x) a).inverse:=by
    intro v w hvw
    have hh:=congrArg (zfW (zdE φ x) a) hvw
    simpa only [hframe.self_apply_inverse] using hh
  have hL:L (![1,0]:Base)=((0:Base),1):=zVd hu ha
  have hequiv:Function.Injective (fderiv ℝ φ x)↔Function.Injective L:=by
    constructor
    · intro h v w hEq
      apply h
      apply (EuclideanSpace.equiv (Fin 3) ℝ).injective
      apply hI
      exact hEq
    · intro h v w hEq
      apply h
      change (zfW (zdE φ x) a).inverse
        (EuclideanSpace.equiv (Fin 3) ℝ (fderiv ℝ φ x v))=_
      rw [hEq]
      rfl
  exact hequiv.trans (ZGh L hL)
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
public def zkA (s:ℝ) (x:Base):Base→L[ℝ] (Base × ℝ):=
  (ContinuousLinearMap.proj 0).smulRight ((![s*x 1,0],1):Base × ℝ) +
    (ContinuousLinearMap.proj 1).smulRight ((![x 0,2*x 1],0):Base × ℝ)
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
public def zhm (w:Base):Base→L[ℝ] Base:=
  (ContinuousLinearMap.proj 0).smulRight w+
    (ContinuousLinearMap.proj 1).smulRight ![-w 1,w 0]
lemma zFF (w v:Base):
    zhm w v= ![w 0*v 0-w 1*v 1,w 1*v 0+w 0*v 1]:=by
  ext i
  fin_cases i <;> simp [zhm] <;> ring
lemma zFG:ContDiff ℝ ∞ zhm:=by
  have hJ:ContDiff ℝ ∞ (fun w:Base=>(![-w 1,w 0]:Base)):=by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact (contDiff_apply ℝ ℝ 1).neg
    · exact contDiff_apply ℝ ℝ 0
  exact (contDiff_const.smulRight contDiff_id).add (contDiff_const.smulRight hJ)
lemma ZJu {w:Base} (hw:w≠ 0):
    Function.Injective (zhm w):=by
  have hs:(w 0)^2+(w 1)^2≠ 0:=by
    intro hz
    have h0:w 0=0:=by nlinarith [sq_nonneg (w 0),sq_nonneg (w 1)]
    have h1:w 1=0:=by nlinarith [sq_nonneg (w 0),sq_nonneg (w 1)]
    apply hw
    ext i
    fin_cases i
    · exact h0
    · exact h1
  intro u v he
  have h0:w 0*u 0-w 1*u 1=w 0*v 0-w 1*v 1:=by
    simpa only [zFF,Matrix.cons_val_zero] using congrFun he 0
  have h1:w 1*u 0+w 0*u 1=w 1*v 0+w 0*v 1:=by
    simpa only [zFF,Matrix.cons_val_one,Matrix.cons_val_zero] using congrFun he 1
  have hd0:((w 0)^2+(w 1)^2)*(u 0-v 0)=0:=by
    linear_combination w 0*h0+w 1*h1
  have hd1:((w 0)^2+(w 1)^2)*(u 1-v 1)=0:=by
    linear_combination w 0*h1-w 1*h0
  ext i
  fin_cases i
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hd0).resolve_left hs)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hd1).resolve_left hs)
lemma ZJt {w:Base} (hw:w≠ 0):
    Function.Bijective (zhm w):=by
  have hi:=ZJu hw
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=(zhm w).toLinearMap) rfl).mp hi⟩
lemma ZJs (w:Base) (r:ℝ):
    zhm w ![r,0]=r • w:=by
  ext i
  fin_cases i <;> simp [zFF,mul_comm]
lemma zsI {w:Base} (hw:w≠ 0):
    (zhm w).IsInvertible:=by
  have hb:=ZJt hw
  exact ⟨ContinuousLinearEquiv.ofBijective (zhm w)
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2),rfl⟩
lemma ZJv {w:Base} (hw:w≠ 0) (r:ℝ):
    (zhm w).inverse (r • w)= ![r,0]:=by
  apply ((zsI hw).inverse_apply_eq).mpr
  exact (ZJs w r).symm
end FS
end SR
end
section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace SR
namespace FS
variable {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
public def zva (f:ℝ→ V) (p t:ℝ):V:=
  ∫ s in (0:ℝ)..1,deriv f (p+s*(t-p))
lemma Zf6 {f:ℝ→ V} (hf:ContDiff ℝ ∞ f) (p:ℝ):
    ContDiff ℝ ∞ (zva f p):=by
  have hD:ContDiff ℝ ∞ (deriv f):=hf.deriv'
  have hF:ContDiff ℝ ∞ (fun z:ℝ × ℝ=>deriv f (p+z.2*(z.1-p))):=
    hD.comp (contDiff_const.add (contDiff_snd.mul (contDiff_fst.sub contDiff_const)))
  exact zfg.zoL hF 0 1
lemma Zf4 {f:ℝ→ V} (hf:ContDiff ℝ ∞ f) (p t:ℝ):
    (t-p) • zva f p t=f t-f p:=by
  have hD:Continuous (deriv f):=(hf.deriv' (n:= ∞)).continuous
  have hcont:Continuous (fun s:ℝ=>(t-p) • deriv f (p+s*(t-p))):=by fun_prop
  have hd (s:ℝ):HasDerivAt (fun s:ℝ=>f (p+s*(t-p)))
      ((t-p) • deriv f (p+s*(t-p))) s:=by
    simpa [Function.comp_def] using ((hf.differentiable (by simp) _).hasDerivAt).scomp s
      (((hasDerivAt_id s).mul_const (t-p)).const_add p)
  have hi:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>hd s)
    (hcont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_smul] at hi
  simpa only [zva,zero_mul,add_zero,one_mul,add_sub_cancel] using hi
lemma Zf5 (f:ℝ→ V) (p:ℝ):
    zva f p p=deriv f p:=by
  simp [zva]
lemma ZVx {f:ℝ→ V} (hf:ContDiff ℝ ∞ f)
    {p q:ℝ} (hpq:p≠ q) (hp:f p=0) (hq:f q=0):
    ∃ d:ℝ→ V,ContDiff ℝ ∞ d∧
      (∀ t,f t=((t-p)*(t-q)) • d t)∧
      deriv f p=(p-q) • d p∧deriv f q=(q-p) • d q:=by
  let h:=zva f p
  have hh:ContDiff ℝ ∞ h:=Zf6 hf p
  have he (t:ℝ):f t=(t-p) • h t:=by
    simpa only [hp,sub_zero] using (Zf4 hf p t).symm
  have hhq:h q=0:=by
    have hz:=he q
    rw [hq] at hz
    exact (smul_eq_zero.mp hz.symm).resolve_left (sub_ne_zero.mpr hpq.symm)
  let d:=zva h q
  have hd:ContDiff ℝ ∞ d:=Zf6 hh q
  have hed (t:ℝ):h t=(t-q) • d t:=by
    simpa only [hhq,sub_zero] using (Zf4 hh q t).symm
  have hef (t:ℝ):f t=((t-p)*(t-q)) • d t:=by
    rw [he t,hed t,smul_smul]
  have hep:deriv f p=(p-q) • d p:=by
    rw [←hed p]
    exact (Zf5 f p).symm
  have heq:deriv f q=(q-p) • d q:=by
    have hder:=(((hasDerivAt_id q).sub_const p).smul
      (hh.differentiable (by simp) q).hasDerivAt)
    have hefun:f=fun t=>(t-p) • h t:=funext he
    change HasDerivAt (fun t=>(t-p) • h t)
      ((q-p) • deriv h q+1 • h q) q at hder
    rw [←hefun] at hder
    rw [hder.deriv,hhq,smul_zero,add_zero]
    exact congrArg ((q-p) • ·) (Zf5 h q).symm
  exact ⟨d,hd,hef,hep,heq⟩
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
variable {V:Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
lemma ZFE {f:ℝ→ V} (hf:ContDiff ℝ ∞ f)
    {p q:ℝ} (hpq:p≠ q) (hp:f p=0) (hq:f q=0)
    (hdp:deriv f p≠ 0) (hdq:deriv f q≠ 0)
    {K:Set ℝ} (hz: ∀ t∈ K,f t=0→ t=p ∨ t=q):
    ∃ d:ℝ→ V,ContDiff ℝ ∞ d∧(∀ t,f t=((t-p)*(t-q)) • d t)∧
      (∀ t∈ K,d t≠ 0)∧
      deriv f p=(p-q) • d p∧deriv f q=(q-p) • d q:=by
  obtain ⟨d,hd,he,hep,heq⟩:=ZVx hf hpq hp hq
  refine ⟨d,hd,he,?_,hep,heq⟩
  intro t ht hdt
  have hft:f t=0:=by rw [he t,hdt,smul_zero]
  rcases hz t ht hft with rfl | rfl
  · exact hdp (by rw [hep,hdt,smul_zero])
  · exact hdq (by rw [heq,hdt,smul_zero])
end FS
end SR
end
section
open Set Filter Matrix Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
public def zm1 (φ:Base→ PT 3) (a:Fin 3→ ℝ):Set Base:=
  {x | zdE φ x ⨯₃ a≠ 0}
lemma zMD {φ:Base→ PT 3} (hφ:ContDiff ℝ ∞ φ)
    (a:Fin 3→ ℝ):IsOpen (zm1 φ a):=by
  have hu:Continuous (zdE φ):=(zBT hφ).continuous
  have hcross:Continuous (fun x=>zdE φ x ⨯₃ a):=by
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp [cross_apply] <;> fun_prop
  exact isOpen_ne.preimage hcross
lemma zkL {φ:Base→ PT 3} {a:Fin 3→ ℝ}
    {x:Base} (hx:x∈ zm1 φ a):zdE φ x≠ 0:=by
  intro hz
  apply hx
  rw [hz]
  simp
lemma zlp {φ:Base→ PT 3} {a:Fin 3→ ℝ}
    {x:Base} (hx:x∈ zm1 φ a):
    ∀ r:ℝ,r • zdE φ x≠ a:=by
  exact (LinearIndependent.pair_iff' (zkL hx)).mp
    (crossProduct_ne_zero_iff_linearIndependent.mp hx)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {f:M→ PT 3} {p q:M} {A:zkm f p q}
omit [IsManifold pM ∞ M] [T2Space M] [SigmaCompactSpace M] in
lemma zfQ.zPZ (S:zfQ A) (t:ℝ):
    zdE S.model (![0,t]:Base)=S.zns t:=by
  simp only [zdE,ziI,
    zfQ.zns,zdN,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]
end FS
end SR
end
section
open Set Filter Matrix
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
public def zwp (K:Base→L[ℝ] (Fin 3→ ℝ)) (u:Fin 3→ ℝ):
    (Base × ℝ)→L[ℝ] (Fin 3→ ℝ):=
  K.comp (ContinuousLinearMap.fst ℝ Base ℝ) + (ContinuousLinearMap.snd ℝ Base ℝ).smulRight u
lemma zKs (K:Base→L[ℝ] (Fin 3→ ℝ)) (u:Fin 3→ ℝ) (z:Base × ℝ):
    zwp K u z=K z.1 + z.2 • u:=rfl
lemma ZGk {u a:Fin 3→ ℝ} (hu:u≠ 0)
    (ha: ∀ r:ℝ,r • u≠ a) (K:Base→L[ℝ] (Fin 3→ ℝ))
    (hK:Function.Bijective (zwp K u)):
    Function.Bijective ((ContinuousLinearMap.fst ℝ Base ℝ).comp
      ((zfW u a).inverse.comp K)):=by
  let F:=zfW u a
  let J:=F.inverse
  let P:=(ContinuousLinearMap.fst ℝ Base ℝ).comp (J.comp K)
  have hI:F.IsInvertible:=zrQ hu ha
  have hJu:J u=((0:Base),1):=zVd hu ha
  have hJinj:Function.Injective J:=by
    intro v w he
    have hh:=congrArg F he
    change F (F.inverse v)=F (F.inverse w) at hh
    simpa only [hI.self_apply_inverse] using hh
  have hnormal: ∀ z:Base × ℝ,(J (zwp K u z)).1=P z.1:=by
    intro z
    rw [zKs,map_add,map_smul,hJu]
    simp [P]
  change Function.Bijective P
  constructor
  · intro v w he
    have hz:P (v-w)=0:=by rw [map_sub,he,sub_self]
    let z:Base × ℝ:=(v-w,-(J (K (v-w))).2)
    have hzero:zwp K u z=0:=by
      apply hJinj
      rw [map_zero,zKs,map_add,map_smul,hJu]
      apply Prod.ext
      · simpa [P,z] using hz
      · simp [z]
    have hzz:=hK.1 (hzero.trans (map_zero _).symm)
    have hdiff:v-w=0:=congrArg Prod.fst hzz
    exact sub_eq_zero.mp hdiff
  · intro v
    obtain ⟨z,hz⟩:=hK.2 (F (v,0))
    refine ⟨z.1,?_⟩
    rw [← hnormal,hz,hI.inverse_apply_self]
end FS
end SR
end
section
open Set Filter Matrix
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma ZF0 {φ:Base→ PT 3}
    (hφ:ContDiff ℝ ∞ φ) (a:Fin 3→ ℝ) (p:Base)
    (hu:zdE φ p≠ 0)
    (ha: ∀ r:ℝ,r • zdE φ p≠ a)
    (hz:fderiv ℝ φ p (![0,1]:Base)=0):
    fderiv ℝ (zdZ φ a) p=(ContinuousLinearMap.fst ℝ Base ℝ).comp
      ((zfW (zdE φ p) a).inverse.comp
        (fderiv ℝ (fun x=>ziI φ x (![0,1]:Base)) p)):=by
  let J:=fun x=>(zfW (zdE φ x) a).inverse
  let W:=fun x=>ziI φ x (![0,1]:Base)
  have hU:=zBT hφ
  have hcross:ContDiff ℝ ∞ (fun x=>zdE φ x ⨯₃ a):=by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> dsimp [cross_apply] <;> fun_prop
  have hframe:ContDiff ℝ ∞ (fun x=>zfW (zdE φ x) a):=
    ((contDiff_const.smulRight hU).add contDiff_const).add (contDiff_const.smulRight hcross)
  have hJ:ContDiffAt ℝ ∞ J p:=by
    change ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse ∘
      (fun x=>zfW (zdE φ x) a)) p
    exact (zrQ hu ha).contDiffAt_map_inverse.comp p hframe.contDiffAt
  have hW:ContDiff ℝ ∞ W:=(zwc hφ).clm_apply contDiff_const
  have hWp:W p=0:=by simp [W,ziI,hz]
  have hd:=(hJ.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hW.differentiable (by simp) p).hasFDerivAt
  have he:=hd.fst.fderiv
  have hfun:(fun x=>(J x (W x)).1)=zdZ φ a:=rfl
  rw [hfun] at he
  apply ContinuousLinearMap.ext
  intro v
  have hev:=congrArg (fun L=>L v) he
  simpa [J,W,hWp,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply] using hev
lemma ZF1 {φ:Base→ PT 3}
    (hφ:ContDiff ℝ ∞ φ) (a:Fin 3→ ℝ) (p:Base)
    (hu:zdE φ p≠ 0)
    (ha: ∀ r:ℝ,r • zdE φ p≠ a)
    (hz:fderiv ℝ φ p (![0,1]:Base)=0)
    (hK:Function.Bijective (zwp
      (fderiv ℝ (fun x=>ziI φ x (![0,1]:Base)) p)
      (zdE φ p))):
    Function.Bijective (fderiv ℝ (zdZ φ a) p):=by
  rw [ZF0 hφ a p hu ha hz]
  exact ZGk hu ha _ hK
end FS
end SR
end
section
open Set Filter Matrix
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma ZTj {φ:Base→ PT 3}
    (hφ:ContDiff ℝ ∞ φ) (p:Base):
    (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap.comp
      (fderiv ℝ (zbn φ true) (p,0))=
    zwp (fderiv ℝ (fun x=>ziI φ x (![0,1]:Base)) p)
      (zdE φ p):=by
  let E:=(EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap
  let W:=fun x=>ziI φ x (![0,1]:Base)
  let U:=zdE φ
  have hW:ContDiff ℝ ∞ W:=(zwc hφ).clm_apply contDiff_const
  have hU:ContDiff ℝ ∞ U:=zBT hφ
  have hWD:=(hW.differentiable (by simp) p).hasFDerivAt.comp (p,(0:ℝ)) (hasFDerivAt_fst (𝕜:=ℝ) (p:=(p,(0:ℝ))))
  have hUD:=(hU.differentiable (by simp) p).hasFDerivAt.comp (p,(0:ℝ)) (hasFDerivAt_fst (𝕜:=ℝ) (p:=(p,(0:ℝ))))
  have hd:=hWD.add ((hasFDerivAt_snd (𝕜:=ℝ) (p:=(p,(0:ℝ)))).smul hUD)
  have hEq:E ∘ zbn φ true=
      fun z:Base × ℝ=>W z.1 + z.2 • U z.1:=by
    funext z
    have hray:zbb true z.2=(z.2) • (![1,0]:Base) + (![0,1]:Base):=by
      ext i
      fin_cases i <;> simp [zbb]
    simp only [Function.comp_apply,zbn,hray,map_add,map_smul]
    dsimp [W,U,zdE,ziI,E]
    abel
  have hleft:=E.hasFDerivAt.comp (p,(0:ℝ)) ((zPj hφ true).differentiable (by simp) _).hasFDerivAt
  change HasFDerivAt (fun z:Base × ℝ=>W z.1 + z.2 • U z.1) _ (p,0) at hd
  have hfd:=hleft.fderiv
  rw [hEq,hd.fderiv] at hfd
  rw [← hfd]
  apply ContinuousLinearMap.ext
  intro z
  simp [zKs,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,W,U]
lemma zE7 {φ:Base→ PT 3}
    (hφ:ContDiff ℝ ∞ φ) (a:Fin 3→ ℝ) (p:Base)
    (hu:zdE φ p≠ 0)
    (ha: ∀ r:ℝ,r • zdE φ p≠ a)
    (hz:fderiv ℝ φ p (![0,1]:Base)=0)
    (hreg:Function.Bijective (fderiv ℝ (zbn φ true) (p,0))):
    Function.Bijective (fderiv ℝ (zdZ φ a) p):=by
  apply ZF1 hφ a p hu ha hz
  rw [← ZTj hφ p]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).bijective.comp hreg
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma ZSF (v:Base):
    zf3 0 v=((0:Base),v 0):=by
  apply Prod.ext
  · ext i
    fin_cases i <;> simp [zf3]
  · simp [zf3]
lemma ZSI (p v w:Base):
    fderiv ℝ (fderiv ℝ zcW) p v w=
      (![v 1*w 0+v 0*w 1,2*v 1*w 1],(0:ℝ)):=by
  have he:(fun x=>fderiv ℝ zcW x w)=
      fun x:Base=>(x 1*w 0+x 0*w 1) • ((![1,0],0):Base × ℝ) +
        (2*x 1*w 1) • ((![0,1],0):Base × ℝ) + ((0,w 0):Base × ℝ):=by
    funext x
    rw [(zno x).fderiv]
    apply Prod.ext
    · ext i
      fin_cases i <;> simp [zf3]
    · simp [zf3]
  have h0:=hasFDerivAt_apply (𝕜:=ℝ) (0:Fin 2) p
  have h1:=hasFDerivAt_apply (𝕜:=ℝ) (1:Fin 2) p
  have hd:=((((h1.mul_const (w 0)).add (h0.mul_const (w 1))).smul_const
    ((![1,0],0):Base × ℝ)).add
      (((h1.const_mul 2).mul_const (w 1)).smul_const ((![0,1],0):Base × ℝ))).add_const
        ((0,w 0):Base × ℝ)
  change HasFDerivAt (fun x:Base=>(x 1*w 0+x 0*w 1) • ((![1,0],0):Base × ℝ) +
    (2*x 1*w 1) • ((![0,1],0):Base × ℝ) + ((0,w 0):Base × ℝ)) _ p at hd
  rw [← zcR.zOL zve.contDiffAt v w,he,hd.fderiv]
  apply Prod.ext
  · ext i
    fin_cases i <;> simp <;> ring
  · simp
lemma ZCQ {E H Z:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f:E→ H} {g:H→ Z} (hf:ContDiff ℝ ∞ f) {U:Set H}
    (hU:IsOpen U) (hg:ContDiffOn ℝ ∞ g U) {p:E} (hp:f p∈ U)
    (v w:E) (hw:fderiv ℝ f p w=0):
    fderiv ℝ (fderiv ℝ (g ∘ f)) p v w=
      fderiv ℝ g (f p) (fderiv ℝ (fderiv ℝ f) p v w):=by
  rw [zcR.zGD hf hU hg hp v w,hw,map_zero,zero_add]
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
public def znB (f:Base→ V) (p:Base):(Base × ℝ)→L[ℝ] V:=
  (fderiv ℝ f p).comp ((ContinuousLinearMap.snd ℝ Base ℝ).smulRight (![1,0]:Base)) +
    ((fderiv ℝ (fderiv ℝ f) p).comp (ContinuousLinearMap.fst ℝ Base ℝ)).flip (![0,1]:Base)
lemma zIf (f:Base→ V) (p:Base) (z:Base × ℝ):
    znB f p z=z.2 • fderiv ℝ f p (![1,0]:Base) +
      fderiv ℝ (fderiv ℝ f) p z.1 (![0,1]:Base):=by
  change fderiv ℝ f p (z.2 • (![1,0]:Base)) +
    fderiv ℝ (fderiv ℝ f) p z.1 (![0,1]:Base)=_
  rw [map_smul]
lemma Zlx {f:Base→ PT 3}
    (hf:ContDiff ℝ ∞ f) (p:Base):
    fderiv ℝ (zbn f true) (p,0)=znB f p:=by
  rw [(zqX hf true (p,0)).fderiv]
  apply ContinuousLinearMap.ext
  intro z
  simp [zs1,znB,zbb,zdp]
lemma Zlw {f:Base→ V} {W:Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {g:V→ W} (hf:ContDiff ℝ ∞ f) (hg:ContDiff ℝ ∞ g)
    (p:Base) (hz:fderiv ℝ f p (![0,1]:Base)=0):
    znB (g ∘ f) p=(fderiv ℝ g (f p)).comp (znB f p):=by
  apply ContinuousLinearMap.ext
  intro z
  rw [zIf,ContinuousLinearMap.comp_apply,zIf,
    ZCQ hf isOpen_univ hg.contDiffOn (mem_univ _) _ _ hz,
    fderiv_comp p (hg.differentiable (by simp) _) (hf.differentiable (by simp) p)]
  simp
lemma ZlG (L:Base→L[ℝ] Base)
    (hL:Function.Bijective L) (hz:L (![0,1]:Base) 0=0):
    L (![0,1]:Base) 1≠ 0∧L (![1,0]:Base) 0≠ 0:=by
  have hcol: ∀ x:Base,L x=(x 0) • L (![1,0]:Base) + (x 1) • L (![0,1]:Base):=by
    intro x
    have he:x=(x 0) • (![1,0]:Base) + (x 1) • (![0,1]:Base):=by
      ext i; fin_cases i <;> simp
    conv_lhs=>rw [he]
    rw [map_add,map_smul,map_smul]
  constructor
  · intro hn
    have he:L (![0,1]:Base)=L 0:=by
      rw [map_zero]
      ext i
      fin_cases i
      · exact hz
      · exact hn
    have hh:=congrFun (hL.1 he) 1
    norm_num at hh
  · intro hn
    obtain ⟨x,hx⟩:=hL.2 (![1,0]:Base)
    have h0:=congrFun hx 0
    rw [hcol] at h0
    simp [hn,hz] at h0
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma Zta {g:Base→ Base} (hg:ContDiff ℝ ∞ g)
    (p:Base) (hp:g p=0) (hD:Function.Bijective (fderiv ℝ g p))
    (hy:fderiv ℝ g p (![0,1]:Base) 0=0):
    Function.Bijective (znB (zcW ∘ g) p):=by
  have hc:=ZlG (fderiv ℝ g p) hD hy
  have hfirst: ∀ v:Base,fderiv ℝ (zcW ∘ g) p v=
      zf3 0 (fderiv ℝ g p v):=by
    intro v
    rw [fderiv_comp p (zve.differentiable (by simp) _)
      (hg.differentiable (by simp) p),hp,(zno 0).fderiv]
    rfl
  have hsecond: ∀ v w:Base,
      fderiv ℝ (fderiv ℝ (zcW ∘ g)) p v w=
        (![fderiv ℝ g p v 1 * fderiv ℝ g p w 0 + fderiv ℝ g p v 0 * fderiv ℝ g p w 1,
          2 * fderiv ℝ g p v 1 * fderiv ℝ g p w 1],(0:ℝ)) +
          zf3 0 (fderiv ℝ (fderiv ℝ g) p v w):=by
    intro v w
    rw [zcR.zGD hg isOpen_univ zve.contDiffOn
      (mem_univ _) v w,hp,ZSI,(zno 0).fderiv]
  have hker: ∀ z:Base × ℝ,znB (zcW ∘ g) p z=0→ z=0:=by
    intro z hz
    rw [zIf,hfirst,hsecond] at hz
    simp only [ZSF] at hz
    have hz0:=congrFun (congrArg Prod.fst hz) 0
    have hz1:=congrFun (congrArg Prod.fst hz) 1
    have hz2:=congrArg Prod.snd hz
    have hb0:fderiv ℝ g p z.1 0=0:=by
      have hh:fderiv ℝ g p z.1 0 * fderiv ℝ g p (![0,1]:Base) 1=0:=by
        simpa [hy] using hz0
      exact (mul_eq_zero.mp hh).resolve_right hc.1
    have hb1:fderiv ℝ g p z.1 1=0:=by
      have hh:2 * fderiv ℝ g p z.1 1 * fderiv ℝ g p (![0,1]:Base) 1=0:=by
        simpa using hz1
      have hmul:=(mul_eq_zero.mp hh).resolve_right hc.1
      exact (mul_eq_zero.mp hmul).resolve_left (by norm_num)
    have hzfirst:z.1=0:=by
      apply hD.1
      rw [map_zero]
      ext i
      fin_cases i
      · exact hb0
      · exact hb1
    have hzlast:z.2=0:=by
      have hh:z.2 * fderiv ℝ g p (![1,0]:Base) 0=0:=by
        simpa [hzfirst] using hz2
      exact (mul_eq_zero.mp hh).resolve_right hc.2
    exact Prod.ext hzfirst hzlast
  have hi:Function.Injective (znB (zcW ∘ g) p):=by
    intro z w he
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub,he,sub_self]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma Zlv {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g:Base→ V} {p:Base} (h:f=ᶠ[𝓝 p] g):
    znB f p=znB g p:=by
  simp only [znB,h.fderiv_eq,h.fderiv.fderiv_eq]
lemma ZGj {φ:Base→ PT 3}
    (hφ:ContDiff ℝ ∞ φ) {g:Base→ Base} (hg:ContDiff ℝ ∞ g)
    {H:Base × ℝ→ PT 3} (hH:ContDiff ℝ ∞ H) (p:Base)
    (hp:g p=0) (hgD:Function.Bijective (fderiv ℝ g p))
    (hHD:Function.Bijective (fderiv ℝ H 0))
    (hEq:φ=ᶠ[𝓝 p] H ∘ (zcW ∘ g))
    (hv:fderiv ℝ φ p (![0,1]:Base)=0):
    Function.Bijective (fderiv ℝ (zbn φ true) (p,0)):=by
  let G:=zcW ∘ g
  have hG:ContDiff ℝ ∞ G:=zve.comp hg
  have hstd0:zcW (0:Base)=0:=by
    apply Prod.ext
    · ext i; fin_cases i <;> simp [zcW]
    · simp [zcW]
  have hGp:G p=0:=by change zcW (g p)=0; rw [hp,hstd0]
  have hfirst:fderiv ℝ φ p (![0,1]:Base)=fderiv ℝ H 0
      (zf3 0 (fderiv ℝ g p (![0,1]:Base))):=by
    rw [hEq.fderiv_eq,fderiv_comp p (hH.differentiable (by simp) _) (hG.differentiable (by simp) p)]
    change fderiv ℝ H (G p) (fderiv ℝ (zcW ∘ g) p (![0,1]:Base))=_
    rw [hGp,fderiv_comp p (zve.differentiable (by simp) _) (hg.differentiable (by simp) p),
      hp,(zno 0).fderiv]
    rfl
  have hy:fderiv ℝ g p (![0,1]:Base) 0=0:=by
    have hh:=hHD.1 (hfirst.symm.trans (hv.trans (map_zero _).symm))
    simpa [zf3] using congrArg Prod.snd hh
  have hGv:fderiv ℝ G p (![0,1]:Base)=0:=by
    change fderiv ℝ (zcW ∘ g) p (![0,1]:Base)=0
    rw [fderiv_comp p (zve.differentiable (by simp) _) (hg.differentiable (by simp) p),
      hp,(zno 0).fderiv]
    apply Prod.ext
    · ext i; fin_cases i <;> simp [zf3]
    · simpa [zf3] using hy
  rw [Zlx hφ,Zlv hEq,
    Zlw hG hH p hGv,hGp]
  exact hHD.comp (Zta hg p hp hgD hy)
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {f:M→ PT 3} {p:M}
lemma Zs8 (C:zc2 f p)
    (c:OpenPartialHomeomorph M Base)
    (hcs:ContMDiffOn pM 𝓘(ℝ,Base) ∞ c c.source)
    (hci:ContMDiffOn 𝓘(ℝ,Base) pM ∞ c.symm c.target)
    (hp:p∈ c.source) {φ:Base→ PT 3}
    (hφ:φ=ᶠ[𝓝 (c p)] f ∘ c.symm):
    ∃ g:Base→ Base,ContDiff ℝ ∞ g∧g (c p)=0∧
      Function.Bijective (fderiv ℝ g (c p))∧
      φ=ᶠ[𝓝 (c p)] C.target ∘ (zcW ∘ g):=by
  let V:=c.target ∩ c.symm ⁻¹' C.source.source
  have hV:IsOpen V:=c.symm.isOpen_inter_preimage C.source.open_source
  have hpV:c p∈ V:=by
    refine ⟨c.map_source hp,?_⟩
    change c.symm (c p)∈ C.source.source
    rw [c.left_inv hp]
    exact C.source_mem
  have hlocal:ContDiffOn ℝ ∞ (C.source ∘ c.symm) V:=
    (C.source_smooth.comp (hci.mono inter_subset_left) (fun _ hx=>hx.2)).contDiffOn
  obtain ⟨U,hU,h0U,hUV,g,hg,hEq⟩:=zax.zfT
    (isCompact_singleton (x:=c p)) hV (singleton_subset_iff.mpr hpV) hlocal
  have hpU:c p∈ U:=h0U (mem_singleton _)
  have hEqg:=hEq.eventuallyEq_of_mem (hU.mem_nhds hpU)
  have hg0:g (c p)=0:=by
    rw [hEqg.eq_of_nhds]
    change C.source (c.symm (c p))=0
    rw [c.left_inv hp,C.source_center]
  have hDc:c.symm.MDifferentiable 𝓘(ℝ,Base) pM:=
    ⟨hci.mdifferentiableOn (by simp),hcs.mdifferentiableOn (by simp)⟩
  have hDC:C.source.MDifferentiable pM 𝓘(ℝ,Base):=
    ⟨C.source_smooth.mdifferentiableOn (by simp),C.source_inverse_smooth.mdifferentiableOn (by simp)⟩
  have hgD:Function.Bijective (fderiv ℝ g (c p)):=by
    rw [hEqg.fderiv_eq,← mfderiv_eq_fderiv,mfderiv_comp (c p)
      (hDC.mdifferentiableAt hpV.2) (hDc.mdifferentiableAt hpV.1)]
    exact (hDC.mfderiv_bijective hpV.2).comp (hDc.mfderiv_bijective hpV.1)
  refine ⟨g,hg,hg0,hgD,?_⟩
  filter_upwards [hφ,hEqg,hV.mem_nhds hpV] with x hφx hgx hx
  change φ x=C.target (zcW (g x))
  calc
    φ x=f (c.symm x):=hφx
    _=C.target (zcW (C.source (c.symm x))):=C.model_eq _ hx.2
    _=C.target (zcW (g x)):=by rw [hgx]; rfl
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
variable {f:M→ PT 3} {p:M}
lemma zU3 (C:zc2 f p)
    (c:OpenPartialHomeomorph M Base)
    (hcs:ContMDiffOn pM 𝓘(ℝ,Base) ∞ c c.source)
    (hci:ContMDiffOn 𝓘(ℝ,Base) pM ∞ c.symm c.target)
    (hp:p∈ c.source) {φ:Base→ PT 3}
    (hφ:ContDiff ℝ ∞ φ) (hEq:φ=ᶠ[𝓝 (c p)] f ∘ c.symm)
    (hv:fderiv ℝ φ (c p) (![0,1]:Base)=0):
    Function.Bijective (fderiv ℝ (zbn φ true) (c p,0)):=by
  obtain ⟨g,hg,hgp,hgD,hgEq⟩:=Zs8 C c hcs hci hp hEq
  have htD:C.target.MDifferentiable 𝓘(ℝ,Base × ℝ) 𝓘(ℝ,PT 3):=
    ⟨C.target_smooth.contMDiff.contMDiffOn.mdifferentiableOn (by simp),
      C.target_inverse_smooth.contMDiffOn.mdifferentiableOn (by simp)⟩
  have htbij:Function.Bijective (fderiv ℝ C.target 0):=by
    rw [← mfderiv_eq_fderiv]
    exact htD.mfderiv_bijective C.target_mem
  exact ZGj hφ hg C.target_smooth (c p) hgp hgD htbij hgEq hv
variable {q:M} {A:zkm f p q}
lemma zfQ.zDY (S:zfQ A):
    Function.Bijective (fderiv ℝ (zbn S.model true) (![0,A.arc.start],0))∧
      Function.Bijective (fderiv ℝ (zbn S.model true) (![0,A.arc.finish],0)):=by
  have hpsource:p∈ S.chart.source:=
    (congrArg (fun y=>y∈ S.chart.source) A.source).mp
      (S.axis _ (left_mem_Icc.mpr A.arc.start_lt_finish.le)).1
  have hqsource:q∈ S.chart.source:=
    (congrArg (fun y=>y∈ S.chart.source) A.target).mp
      (S.axis _ (right_mem_Icc.mpr A.arc.start_lt_finish.le)).1
  have hpchart:S.chart p= ![0,A.arc.start]:=
    (congrArg S.chart A.source).symm.trans
      (S.axis _ (left_mem_Icc.mpr A.arc.start_lt_finish.le)).2
  have hqchart:S.chart q= ![0,A.arc.finish]:=
    (congrArg S.chart A.target).symm.trans
      (S.axis _ (right_mem_Icc.mpr A.arc.start_lt_finish.le)).2
  have haxis: ∀ t∈ Icc A.arc.start A.arc.finish,(![0,t]:Base)∈ S.domain:=by
    intro t ht
    apply S.rectangle 0 ⟨by linarith [S.width_pos],by linarith [S.width_pos]⟩ t
    constructor <;> linarith [S.width_pos,ht.1,ht.2]
  have hpdom:S.chart p∈ S.domain:=by rw [hpchart]; exact haxis _ (left_mem_Icc.mpr A.arc.start_lt_finish.le)
  have hqdom:S.chart q∈ S.domain:=by rw [hqchart]; exact haxis _ (right_mem_Icc.mpr A.arc.start_lt_finish.le)
  have hpV:fderiv ℝ S.model (S.chart p) (![0,1]:Base)=0:=by rw [hpchart]; exact S.left_vertical
  have hqV:fderiv ℝ S.model (S.chart q) (![0,1]:Base)=0:=by rw [hqchart]; exact S.right_vertical
  constructor
  · simpa only [hpchart] using zU3 A.left S.chart
      S.chart_smooth S.inverse_smooth hpsource S.model_smooth
        (S.model_eq.eventuallyEq_of_mem (S.domain_open.mem_nhds hpdom)) hpV
  · simpa only [hqchart] using zU3 A.right S.chart
      S.chart_smooth S.inverse_smooth hqsource S.model_smooth
        (S.model_eq.eventuallyEq_of_mem (S.domain_open.mem_nhds hqdom)) hqV
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  {f:M→ PT 3} {p:M}
lemma zc2.zGp (c:zc2 f p)
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f)
    {x:M} (hx:x∈ c.source.source):
    Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f x)↔x≠ p:=by
  have hEq:EqOn (c.target ∘ zcW) (f ∘ c.source.symm) c.source.target:=by
    intro y hy
    have hm:=c.model_eq (c.source.symm y) (c.source.map_target hy)
    rw [c.source.right_inv hy] at hm
    exact hm.symm
  have hbridge:=ztM c.source c.source_smooth
    c.source_inverse_smooth hf c.source.open_target (subset_refl _) hEq (c.source.map_source hx)
  rw [c.source.left_inv hx] at hbridge
  rw [← hbridge]
  have htD:c.target.MDifferentiable 𝓘(ℝ,Base × ℝ) 𝓘(ℝ,PT 3):=
    ⟨c.target_smooth.contMDiff.contMDiffOn.mdifferentiableOn (by simp),
      c.target_inverse_smooth.contMDiffOn.mdifferentiableOn (by simp)⟩
  have htI:Function.Injective (fderiv ℝ c.target (zcW (c.source x))):=by
    rw [← mfderiv_eq_fderiv]
    exact htD.mfderiv_injective (c.model_mem x hx)
  rw [fderiv_comp (c.source x) (c.target_smooth.differentiable (by simp) _)
    (zno _).differentiableAt]
  have hcomp:Function.Injective ((fderiv ℝ c.target (zcW (c.source x))).comp
      (fderiv ℝ zcW (c.source x)))↔
      Function.Injective (fderiv ℝ zcW (c.source x)):=by
    constructor
    · intro h u v huv
      exact h (congrArg (fderiv ℝ c.target (zcW (c.source x))) huv)
    · intro h
      exact htI.comp h
  rw [hcomp,ZSH]
  constructor
  · intro hn he
    apply hn
    rw [he,c.source_center]
  · intro hn hz
    apply hn
    exact c.source.injOn hx c.source_mem (hz.trans c.source_center.symm)
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
variable {f:M→ PT 3} {p q:M} {A:zkm f p q}
lemma zfQ.zOi (S:zfQ A)
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f):
    ∃ U:Set Base,IsOpen U∧U ⊆ S.domain∧
      (∀ t∈ Icc A.arc.start A.arc.finish,(![0,t]:Base)∈ U)∧
      ∀ x∈ U,Function.Injective (fderiv ℝ S.model x)↔
        x≠ ![0,A.arc.start]∧x≠ ![0,A.arc.finish]:=by
  let R:={y | Function.Injective (mfderiv pM 𝓘(ℝ,PT 3) f y)}
  let O:=A.left.source.source ∪ A.right.source.source ∪ R
  have hO:IsOpen O:=(A.left.source.open_source.union A.right.source.open_source).union
    (Zhh hf)
  let U:=S.domain ∩ (S.chart.target ∩ S.chart.symm ⁻¹' O)
  have hU:IsOpen U:=S.domain_open.inter (S.chart.symm.isOpen_inter_preimage hO)
  have haxisU: ∀ t∈ Icc A.arc.start A.arc.finish,(![0,t]:Base)∈ U:=by
    intro t ht
    have hs:=S.axis t ht
    have hx:(![0,t]:Base)∈ S.domain:=by
      apply S.rectangle 0 ⟨by linarith [S.width_pos],by linarith [S.width_pos]⟩ t
      constructor <;> linarith [S.width_pos,ht.1,ht.2]
    refine ⟨hx,S.domain_target hx,?_⟩
    change S.chart.symm (![0,t]:Base)∈ O
    rw [← hs.2,S.chart.left_inv hs.1]
    by_cases hts:t=A.arc.start
    · rw [hts,A.source]
      exact Or.inl (Or.inl A.left.source_mem)
    · by_cases htf:t=A.arc.finish
      · rw [htf,A.target]
        exact Or.inl (Or.inr A.right.source_mem)
      · exact Or.inr (A.regular t ⟨lt_of_le_of_ne ht.1 (Ne.symm hts),lt_of_le_of_ne ht.2 htf⟩)
  have hpsource:p∈ S.chart.source:=
    (congrArg (fun y=>y∈ S.chart.source) A.source).mp
      (S.axis _ (left_mem_Icc.mpr A.arc.start_lt_finish.le)).1
  have hqsource:q∈ S.chart.source:=
    (congrArg (fun y=>y∈ S.chart.source) A.target).mp
      (S.axis _ (right_mem_Icc.mpr A.arc.start_lt_finish.le)).1
  have hpchart:S.chart p= ![0,A.arc.start]:=
    (congrArg S.chart A.source).symm.trans
      (S.axis _ (left_mem_Icc.mpr A.arc.start_lt_finish.le)).2
  have hqchart:S.chart q= ![0,A.arc.finish]:=
    (congrArg S.chart A.target).symm.trans
      (S.axis _ (right_mem_Icc.mpr A.arc.start_lt_finish.le)).2
  have hprecover:S.chart.symm (![0,A.arc.start]:Base)=p:=
    (congrArg S.chart.symm hpchart).symm.trans (S.chart.left_inv hpsource)
  have hqrecover:S.chart.symm (![0,A.arc.finish]:Base)=q:=
    (congrArg S.chart.symm hqchart).symm.trans (S.chart.left_inv hqsource)
  refine ⟨U,hU,inter_subset_left,haxisU,?_⟩
  intro x hx
  have hbridge:=ztM S.chart S.chart_smooth S.inverse_smooth hf
    S.domain_open S.domain_target S.model_eq hx.1
  rw [hbridge]
  constructor
  · intro h
    constructor
    · intro he
      rw [he,hprecover] at h
      exact ((A.left.zGp hf A.left.source_mem).mp h) rfl
    · intro he
      rw [he,hqrecover] at h
      exact ((A.right.zGp hf A.right.source_mem).mp h) rfl
  · rintro ⟨hxp,hxq⟩
    have hyp:S.chart.symm x≠ p:=by
      intro h
      apply hxp
      calc
        x=S.chart (S.chart.symm x):=(S.chart.right_inv hx.2.1).symm
        _=S.chart p:=congrArg S.chart h
        _= ![0,A.arc.start]:=hpchart
    have hyq:S.chart.symm x≠ q:=by
      intro h
      apply hxq
      calc
        x=S.chart (S.chart.symm x):=(S.chart.right_inv hx.2.1).symm
        _=S.chart q:=congrArg S.chart h
        _= ![0,A.arc.finish]:=hqchart
    rcases hx.2.2 with (hleft | hright) | hreg
    · exact (A.left.zGp hf hleft).mpr hyp
    · exact (A.right.zGp hf hright).mpr hyq
    · exact hreg
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma ZVw {N:Base→ Base} {U:Set Base} (hU:IsOpen U)
    (hN:ContDiffOn ℝ ∞ N U) {p q:ℝ} (hpq:p < q)
    (haxis: ∀ t∈ Icc p q,zaJ t∈ U)
    (hz: ∀ x∈ U,N x=0↔x=zaJ p ∨ x=zaJ q)
    (hDp:Function.Bijective (fderiv ℝ N (zaJ p)))
    (hDq:Function.Bijective (fderiv ℝ N (zaJ q))):
    ∃ (d:ℝ→ Base) (W:Set ℝ),ContDiff ℝ ∞ d∧IsOpen W∧Icc p q ⊆ W∧
      (∀ t∈ Icc p q,d t≠ 0)∧
      ∀ t∈ W,N (zaJ t)=((t-p)*(t-q)) • d t:=by
  let V:=zaJ ⁻¹' U
  have hV:IsOpen V:=hU.preimage zaJ.continuous
  have hfV:ContDiffOn ℝ ∞ (N ∘ zaJ) V:=
    hN.comp zaJ.contDiff.contDiffOn (fun _ hx=>hx)
  obtain ⟨W,hW,hKW,_hWV,g,hg,hge⟩:=zax.zfT
    (isCompact_Icc:IsCompact (Icc p q)) hV haxis hfV
  have hgevent (t:ℝ) (ht:t∈ Icc p q):g=ᶠ[𝓝 t] N ∘ zaJ:=
    hge.eventuallyEq_of_mem (hW.mem_nhds (hKW ht))
  have hder (t:ℝ) (ht:t∈ Icc p q):
      deriv g t=fderiv ℝ N (zaJ t) (![0,1]:Base):=by
    rw [(hgevent t ht).deriv_eq]
    have hd:=((hN.contDiffAt (hU.mem_nhds (haxis t ht))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t zaJ.hasFDerivAt.hasDerivAt
    simpa only [zdN] using hd.deriv
  have hp:g p=0:=by
    rw [(hgevent p (left_mem_Icc.mpr hpq.le)).self_of_nhds]
    exact (hz _ (haxis p (left_mem_Icc.mpr hpq.le))).mpr (Or.inl rfl)
  have hq:g q=0:=by
    rw [(hgevent q (right_mem_Icc.mpr hpq.le)).self_of_nhds]
    exact (hz _ (haxis q (right_mem_Icc.mpr hpq.le))).mpr (Or.inr rfl)
  have hdp:deriv g p≠ 0:=by
    rw [hder p (left_mem_Icc.mpr hpq.le)]
    intro he
    have h:=hDp.1 (he.trans (map_zero _).symm)
    have h1:=congrFun h 1
    norm_num at h1
  have hdq:deriv g q≠ 0:=by
    rw [hder q (right_mem_Icc.mpr hpq.le)]
    intro he
    have h:=hDq.1 (he.trans (map_zero _).symm)
    have h1:=congrFun h 1
    norm_num at h1
  have hzero: ∀ t∈ Icc p q,g t=0→ t=p ∨ t=q:=by
    intro t ht he
    rw [(hgevent t ht).self_of_nhds] at he
    rcases (hz _ (haxis t ht)).mp he with h | h
    · exact Or.inl (congrFun h 1)
    · exact Or.inr (congrFun h 1)
  obtain ⟨d,hd,he,hn,_hdp,_hdq⟩:=ZFE hg hpq.ne hp hq hdp hdq hzero
  refine ⟨d,W,hd,hW,hKW,hn,?_⟩
  intro t ht
  exact (hge ht).symm.trans (he t)
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
public def zfb (d:ℝ→ Base) (N:Base→ Base) (x:Base):Base:=
  (zhm (d (x 1))).inverse (N x)
lemma ZlA {d:ℝ→ Base} (hd:ContDiff ℝ ∞ d)
    {N:Base→ Base} {x:Base} (hN:ContDiffAt ℝ ∞ N x) (hx:d (x 1)≠ 0):
    ContDiffAt ℝ ∞ (zfb d N) x:=by
  have hF:ContDiff ℝ ∞ (fun y:Base=>zhm (d (y 1))):=
    zFG.comp (hd.comp (contDiff_apply ℝ ℝ 1))
  exact ((zsI hx).contDiffAt_map_inverse.comp x hF.contDiffAt).clm_apply hN
lemma Zlz {d:ℝ→ Base} (hd:ContDiff ℝ ∞ d)
    {N:Base→ Base} {x:Base} (hN:ContDiffAt ℝ ∞ N x)
    (hx:d (x 1)≠ 0) (hz:N x=0):
    fderiv ℝ (zfb d N) x=
      ((zhm (d (x 1))).inverse).comp (fderiv ℝ N x):=by
  have hF:ContDiff ℝ ∞ (fun y:Base=>zhm (d (y 1))):=
    zFG.comp (hd.comp (contDiff_apply ℝ ℝ 1))
  have hJ:=(zsI hx).contDiffAt_map_inverse.comp x hF.contDiffAt
  have hD:=(hJ.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hN.differentiableAt (by simp)).hasFDerivAt
  apply ContinuousLinearMap.ext
  intro v
  have he:=congrArg (fun L=>L v) hD.fderiv
  change (fderiv ℝ (fun y:Base=>(zhm (d (y 1))).inverse (N y)) x) v=_
  simpa [Function.comp_def,hz] using he
lemma Zly {d:ℝ→ Base} {N:Base→ Base} {p q t:ℝ}
    (hd:d t≠ 0) (he:N (zaJ t)=((t-p)*(t-q)) • d t):
    zfb d N (zaJ t)= ![(t-p)*(t-q),0]:=by
  change (zhm (d t)).inverse (N (zaJ t))=_
  rw [he,ZJv hd]
lemma ZBz (L:Base→L[ℝ] Base)
    (hL:Function.Surjective L) (haxis:(L (![0,1]:Base)) 1=0):
    (L (![1,0]:Base)) 1≠ 0:=by
  intro hz
  obtain ⟨v,hv⟩:=hL (![0,1]:Base)
  have hsplit:v=v 0 • (![1,0]:Base)+v 1 • (![0,1]:Base):=by
    ext i
    fin_cases i <;> simp
  have he:=congrFun hv 1
  rw [hsplit,map_add,map_smul,map_smul] at he
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hz,haxis,mul_zero,add_zero,
    Matrix.cons_val_one,Matrix.cons_val_zero] at he
  norm_num at he
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma zRz {d:ℝ→ Base} (hd:ContDiff ℝ ∞ d)
    {N:Base→ Base} {x:Base} (hN:ContDiffAt ℝ ∞ N x)
    (hx:d (x 1)≠ 0) (hz:N x=0) (hD:Function.Bijective (fderiv ℝ N x)):
    Function.Bijective (fderiv ℝ (zfb d N) x):=by
  rw [Zlz hd hN hx hz]
  exact (zsI hx).inverse.bijective.comp hD
lemma zw7 {G:Base→ Base} {p q t:ℝ}
    (hG:ContDiffAt ℝ ∞ G (zaJ t)) {W:Set ℝ} (hW:IsOpen W) (ht:t∈ W)
    (haxis: ∀ s∈ W,G (zaJ s)= ![(s-p)*(s-q),0]):
    fderiv ℝ G (zaJ t) (![0,1]:Base)= ![(t-p)+(t-q),0]:=by
  have he:G ∘ zaJ=ᶠ[𝓝 t] fun s=>(![(s-p)*(s-q),0]:Base):=by
    filter_upwards [hW.mem_nhds ht] with s hs
    exact haxis s hs
  have hd:=(hG.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    zaJ.hasFDerivAt.hasDerivAt
  have hp:HasDerivAt (fun s:ℝ=>(![(s-p)*(s-q),0]:Base))
      (![(t-p)+(t-q),0]:Base) t:=by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact (((hasDerivAt_id t).sub_const p).mul ((hasDerivAt_id t).sub_const q)).congr_deriv (by simp [add_comm])
    · exact hasDerivAt_const t 0
  have hj:=he.deriv_eq.trans hp.deriv
  exact (by simpa only [zdN] using hd.deriv.symm.trans hj)
lemma zFe {G:Base→ Base} {p q t:ℝ}
    (hG:ContDiffAt ℝ ∞ G (zaJ t)) {W:Set ℝ} (hW:IsOpen W) (ht:t∈ W)
    (haxis: ∀ s∈ W,G (zaJ s)= ![(s-p)*(s-q),0])
    (hD:Function.Bijective (fderiv ℝ G (zaJ t))):
    (fderiv ℝ G (zaJ t) (![1,0]:Base)) 1≠ 0:=by
  apply ZBz _ hD.2
  rw [zw7 hG hW ht haxis]
  rfl
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma ZGN {N:Base→ Base} {U:Set Base} (hU:IsOpen U)
    (hN:ContDiffOn ℝ ∞ N U) {p q:ℝ} (hpq:p < q)
    (haxis: ∀ t∈ Icc p q,zaJ t∈ U)
    (hz: ∀ x∈ U,N x=0↔x=zaJ p ∨ x=zaJ q)
    (hDp:Function.Bijective (fderiv ℝ N (zaJ p)))
    (hDq:Function.Bijective (fderiv ℝ N (zaJ q))):
    ∃ (d:ℝ→ Base) (O:Set Base) (W:Set ℝ),ContDiff ℝ ∞ d∧
      IsOpen O∧O ⊆ U∧IsOpen W∧Icc p q ⊆ W∧(∀ t∈ W,zaJ t∈ O)∧
      ContDiffOn ℝ ∞ (zfb d N) O∧
      (∀ t∈ W,zfb d N (zaJ t)= ![(t-p)*(t-q),0])∧
      (∀ x∈ O,zfb d N x=0↔x=zaJ p ∨ x=zaJ q)∧
      Function.Bijective (fderiv ℝ (zfb d N) (zaJ p))∧
      Function.Bijective (fderiv ℝ (zfb d N) (zaJ q))∧
      (fderiv ℝ (zfb d N) (zaJ p) (![1,0]:Base)) 1≠ 0∧
      (fderiv ℝ (zfb d N) (zaJ q) (![1,0]:Base)) 1≠ 0∧
      (∀ x∈ O,d (x 1)≠ 0):=by
  obtain ⟨d,V,hd,hV,hKV,hn,he⟩:=ZVw hU hN hpq haxis hz hDp hDq
  let O:=U ∩ {x:Base | d (x 1)≠ 0}
  have hO:IsOpen O:=hU.inter
    (isOpen_ne.preimage (hd.continuous.comp (continuous_apply 1)))
  let W:=V ∩ zaJ ⁻¹' O
  have hW:IsOpen W:=hV.inter (hO.preimage zaJ.continuous)
  have hKW:Icc p q ⊆ W:=by
    intro t ht
    refine ⟨hKV ht,haxis t ht,?_⟩
    simpa only [mem_ofPred_eq,zdN,Matrix.cons_val_one,Matrix.cons_val_zero] using hn t ht
  have hGO:ContDiffOn ℝ ∞ (zfb d N) O:=by
    intro x hx
    exact (ZlA hd (hN.contDiffAt (hU.mem_nhds hx.1)) hx.2).contDiffWithinAt
  have hGa: ∀ t∈ W,zfb d N (zaJ t)= ![(t-p)*(t-q),0]:=by
    intro t ht
    apply Zly
    · simpa only [mem_ofPred_eq,zdN,Matrix.cons_val_one,Matrix.cons_val_zero] using ht.2.2
    · exact he t ht.1
  have hpW:=hKW (left_mem_Icc.mpr hpq.le)
  have hqW:=hKW (right_mem_Icc.mpr hpq.le)
  have hGp:=hGO.contDiffAt (hO.mem_nhds hpW.2)
  have hGq:=hGO.contDiffAt (hO.mem_nhds hqW.2)
  have hDpG:Function.Bijective (fderiv ℝ (zfb d N) (zaJ p)):=
    zRz hd
      (hN.contDiffAt (hU.mem_nhds hpW.2.1)) hpW.2.2
      ((hz _ hpW.2.1).mpr (Or.inl rfl)) hDp
  have hDqG:Function.Bijective (fderiv ℝ (zfb d N) (zaJ q)):=
    zRz hd
      (hN.contDiffAt (hU.mem_nhds hqW.2.1)) hqW.2.2
      ((hz _ hqW.2.1).mpr (Or.inr rfl)) hDq
  refine ⟨d,O,W,hd,hO,inter_subset_left,hW,hKW,fun _ ht=>ht.2,hGO,hGa,?_,hDpG,hDqG,
    zFe hGp hW hpW hGa hDpG,
    zFe hGq hW hqW hGa hDqG,fun _ hx=>hx.2⟩
  intro x hx
  change (zhm (d (x 1))).inverse (N x)=0↔_
  rw [←(map_zero (zhm (d (x 1))).inverse)]
  exact (zsI hx.2).inverse.injective.eq_iff.trans (hz x hx.1)
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
public def zqs (p q:ℝ) (x:Base):Base:=
  ![(x 1-p)*(x 1-q),0]
public def zE9 (G:Base→ Base) (t:ℝ):Base:=
  fderiv ℝ G (zaJ t) (![1,0]:Base)
public def zqt (G:Base→ Base) (p q:ℝ) (x:Base):Base:=
  zqs p q x+x 0 • zE9 G (x 1)
lemma Za1 (p q:ℝ):
    ContDiff ℝ ∞ (zqs p q):=by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [zqs] <;> fun_prop
lemma ZaX {G:Base→ Base} (hG:ContDiff ℝ ∞ G):
    ContDiff ℝ ∞ (zE9 G):=
  ((hG.fderiv_right (m:= ∞) (by simp)).comp zaJ.contDiff).clm_apply contDiff_const
lemma zFc {G:Base→ Base} (hG:ContDiff ℝ ∞ G) (p q:ℝ):
    ContDiff ℝ ∞ (zqt G p q):=
  (Za1 p q).add ((contDiff_apply ℝ ℝ 0).smul
    ((ZaX hG).comp (contDiff_apply ℝ ℝ 1)))
lemma Za3 (G:Base→ Base) (p q t:ℝ):
    zqt G p q (zaJ t)= ![(t-p)*(t-q),0]:=by
  simp [zqt,zqs,zdN]
lemma Za0 (p q:ℝ) (x:Base):
    HasFDerivAt (zqs p q)
      ((ContinuousLinearMap.proj 1:Base→L[ℝ] ℝ).smulRight (![(x 1-p)+(x 1-q),0]:Base)) x:=by
  have h:=(((hasFDerivAt_apply (𝕜:=ℝ) (1:Fin 2) x).sub_const p).mul
    ((hasFDerivAt_apply (𝕜:=ℝ) (1:Fin 2) x).sub_const q)).smul_const
      (![1,0]:Base)
  have heq:zqs p q=
      fun y:Base=>((fun x:Base=>x 1 - p) * fun x:Base=>x 1 - q) y • (![1,0]:Base):=by
    funext y; ext i; fin_cases i <;> simp [zqs]
  rw [heq]
  refine h.congr_fderiv ?_
  ext v i; fin_cases i <;> simp; ring
lemma Za4 {G:Base→ Base} (hG:ContDiff ℝ ∞ G)
    (p q t:ℝ):
    fderiv ℝ (zqt G p q) (zaJ t)=
      (ContinuousLinearMap.proj 1).smulRight (![(t-p)+(t-q),0]:Base)+
      (ContinuousLinearMap.proj 0).smulRight (zE9 G t):=by
  have hA:=Za0 p q (zaJ t)
  have ha:=((ZaX hG).differentiable (by simp) t).hasFDerivAt.comp
    (zaJ t) (hasFDerivAt_apply (𝕜:=ℝ) (1:Fin 2) (zaJ t))
  have hh:=hA.add ((hasFDerivAt_apply (𝕜:=ℝ) (0:Fin 2) (zaJ t)).smul ha)
  have he:=hh.fderiv
  change fderiv ℝ (zqt G p q) (zaJ t)=_ at he
  simpa [zdN] using he
end FS
end SR
end
section
open Set Filter Metric
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma zSO {E F:Type*} [TopologicalSpace E]
    [PseudoMetricSpace F] {K:Set ℝ} (hK:IsCompact K)
    {f:ℝ × E→ F} (hf:Continuous f) (p:E) (v:F)
    (hfix: ∀ t∈ K,f (t,p)=v) {ε:ℝ} (hε:0 < ε):
    ∃ U:Set E,IsOpen U∧p∈ U∧ ∀ t∈ K,∀ x∈ U,dist (f (t,x)) v < ε:=by
  let O:Set (ℝ × E):=f ⁻¹' ball v ε
  have hO:IsOpen O:=isOpen_ball.preimage hf
  have hsub:K ×ˢ {p} ⊆ O:=by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    have he:x=p:=hx
    subst x
    change f (t,p)∈ ball v ε
    simpa [hfix t ht] using hε
  obtain ⟨V,U,hV,hU,hKV,hpU,hVU⟩:=generalized_tube_lemma hK isCompact_singleton hO hsub
  refine ⟨U,hU,hpU (by simp),?_⟩
  intro t ht x hx
  exact hVU ⟨hKV ht,hx⟩
end FS
end SR
end
section
open Set Filter Metric
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma ZFx (L:Base ≃L[ℝ] Base)
    {g:Base→ Base} {S:Set Base} (hg: ∀ x∈ S,DifferentiableAt ℝ g x)
    (hS:Convex ℝ S) {c:ℝ}
    (hsmall:‖L.symm.toContinuousLinearMap‖*c < 1)
    (hbound: ∀ x∈ S,‖fderiv ℝ g x-L.toContinuousLinearMap‖ ≤ c):
    S.InjOn g:=by
  intro x hx y hy heq
  have hd: ∀ z∈ S,DifferentiableAt ℝ (fun z=>g z-L z) z:=
    fun z hz=>(hg z hz).sub L.differentiableAt
  have hb: ∀ z∈ S,‖fderiv ℝ (fun z=>g z-L z) z‖ ≤ c:=by
    intro z hz
    rw [fderiv_fun_sub (hg z hz) L.differentiableAt,L.fderiv]
    exact hbound z hz
  have herr:=hS.norm_image_sub_le_of_norm_fderiv_le hd hb hx hy
  have hL:‖L (y-x)‖ ≤ c*‖y-x‖ :=by
    have he:(g y-L y)-(g x-L x)= -L (y-x):=by
      rw [←heq,map_sub]
      abel
    rw [he,norm_neg] at herr
    exact herr
  have hback:‖y-x‖ ≤ ‖L.symm.toContinuousLinearMap‖*‖L (y-x)‖ :=by
    simpa only [ContinuousLinearEquiv.coe_coe,L.symm_apply_apply] using
      L.symm.toContinuousLinearMap.le_opNorm (L (y-x))
  have hn:‖y-x‖ =0:=by
    have hh:=hback.trans (mul_le_mul_of_nonneg_left hL (norm_nonneg _))
    nlinarith [norm_nonneg (y-x)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hn)).symm
end FS
end SR
end
section
open Set Filter Metric
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma Zps {K:Set ℝ} (hK:IsCompact K)
    (F:ℝ→ Base→ Base) (hF: ∀ t∈ K,ContDiff ℝ ∞ (F t))
    (hD:Continuous (fun z:ℝ × Base=>fderiv ℝ (F z.1) z.2)) (p:Base)
    (hI: ∀ t∈ K,Function.Bijective (fderiv ℝ (F t) p)):
    ∃ r:ℝ,0 < r∧ ∀ t∈ K,(ball p r).InjOn (F t):=by
  have hJ:ContinuousOn (fun t=>(fderiv ℝ (F t) p).inverse) K:=by
    intro t ht
    let L:=ContinuousLinearEquiv.ofBijective (fderiv ℝ (F t) p)
      (LinearMap.ker_eq_bot.mpr (hI t ht).1) (LinearMap.range_eq_top.mpr (hI t ht).2)
    have hi:(fderiv ℝ (F t) p).IsInvertible:=⟨L,rfl⟩
    have hinv:ContDiffAt ℝ 0 ContinuousLinearMap.inverse (fderiv ℝ (F t) p):=
      hi.contDiffAt_map_inverse
    have hP:Continuous (fun s:ℝ=>fderiv ℝ (F s) p):=
      hD.comp (continuous_id.prodMk continuous_const)
    have hJt:ContinuousAt (fun s:ℝ=>(fderiv ℝ (F s) p).inverse) t:=
      ContinuousAt.comp (g:=ContinuousLinearMap.inverse)
        (f:=fun s:ℝ=>fderiv ℝ (F s) p) hinv.continuousAt hP.continuousAt
    exact hJt.continuousWithinAt
  obtain ⟨C,hC⟩:=hK.exists_bound_of_continuousOn hJ
  let c:ℝ:=(2*(|C|+1))⁻¹
  have hc:0 < c:=by dsimp [c]; positivity
  have hdiff:Continuous (fun z:ℝ × Base=>
      fderiv ℝ (F z.1) z.2-fderiv ℝ (F z.1) p):=
    hD.sub (hD.comp (continuous_fst.prodMk continuous_const))
  obtain ⟨U,hU,hpU,hnear⟩:=zSO hK hdiff p
    (0:Base→L[ℝ] Base) (fun _ _=>sub_self _) hc
  obtain ⟨r,hr,hrU⟩:=Metric.isOpen_iff.mp hU p hpU
  refine ⟨r,hr,?_⟩
  intro t ht
  let L:=ContinuousLinearEquiv.ofBijective (fderiv ℝ (F t) p)
    (LinearMap.ker_eq_bot.mpr (hI t ht).1) (LinearMap.range_eq_top.mpr (hI t ht).2)
  have hLI:(fderiv ℝ (F t) p).inverse=L.symm.toContinuousLinearMap:=by
    change (L.toContinuousLinearMap).inverse=_
    exact ContinuousLinearMap.inverse_equiv L
  have hLn:‖L.symm.toContinuousLinearMap‖ ≤ |C| :=by
    rw [←hLI]
    exact (hC t ht).trans (le_abs_self C)
  apply ZFx L
    (fun x _=>(hF t ht).differentiable (by simp) x) (convex_ball p r) (c:=c)
  · calc
      _≤ |C| * c:=mul_le_mul_of_nonneg_right hLn hc.le
      _ < 1:=by
        dsimp [c]
        rw [←div_eq_mul_inv]
        apply (div_lt_iff₀ (by positivity)).mpr
        linarith [abs_nonneg C]
  · intro x hx
    have hh:‖fderiv ℝ (F t) x-fderiv ℝ (F t) p‖ < c:=by
      simpa only [dist_zero_right] using hnear t ht x (hrU hx)
    exact hh.le
end FS
end SR
end
section
open Set Filter Metric
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma Zpe {K:Set ℝ} (hK:IsCompact K)
    {F:ℝ→ Base→ Base} (hF:Continuous (fun z:ℝ × Base=>F z.1 z.2)):
    IsOpen {x | ∀ t∈ K,F t x≠ 0}:=by
  let O:={z:ℝ × Base | F z.1 z.2≠ 0}
  have hO:IsOpen O:=isOpen_ne.preimage hF
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hsub:K ×ˢ {x} ⊆ O:=by
    rintro ⟨t,y⟩ ⟨ht,hy⟩
    have he:y=x:=hy
    subst y
    exact hx t ht
  obtain ⟨V,U,_hV,hU,hKV,hxU,hVU⟩:=generalized_tube_lemma hK isCompact_singleton hO hsub
  apply Filter.mem_of_superset (hU.mem_nhds (hxU (by simp)))
  intro y hy t ht
  exact hVU (show (t,y)∈ V ×ˢ U from ⟨hKV ht,hy⟩)
lemma zS3 {K:Set ℝ} (hK:IsCompact K)
    (F:ℝ→ Base→ Base) (hF: ∀ t∈ K,ContDiff ℝ ∞ (F t))
    (hD:Continuous (fun z:ℝ × Base=>fderiv ℝ (F z.1) z.2)) (p:Base)
    (hI: ∀ t∈ K,Function.Bijective (fderiv ℝ (F t) p))
    (hz: ∀ t∈ K,F t p=0):
    ∃ r:ℝ,0 < r∧ ∀ t∈ K,∀ x∈ ball p r,F t x=0↔x=p:=by
  obtain ⟨r,hr,hri⟩:=Zps hK F hF hD p hI
  refine ⟨r,hr,?_⟩
  intro t ht x hx
  constructor
  · intro he
    exact hri t ht hx (mem_ball_self hr) (he.trans (hz t ht).symm)
  · rintro rfl
    exact hz t ht
lemma zTl {K:Set ℝ} (hK:IsCompact K)
    (F:ℝ→ Base→ Base) (hF: ∀ t∈ K,ContDiff ℝ ∞ (F t))
    (hFc:Continuous (fun z:ℝ × Base=>F z.1 z.2))
    (hD:Continuous (fun z:ℝ × Base=>fderiv ℝ (F z.1) z.2))
    {p q:ℝ} (hpq:p < q)
    (haxis: ∀ t∈ K,∀ s∈ Icc p q,F t (zaJ s)= ![(s-p)*(s-q),0])
    (hIp: ∀ t∈ K,Function.Bijective (fderiv ℝ (F t) (zaJ p)))
    (hIq: ∀ t∈ K,Function.Bijective (fderiv ℝ (F t) (zaJ q))):
    ∃ (r:ℝ) (O:Set Base),0 < r∧IsOpen O∧
      (∀ x∈ Icc (-r) r,∀ s∈ Icc (p-r) (q+r),(![x,s]:Base)∈ O)∧
      ∀ t∈ K,∀ x∈ O,F t x=0↔x=zaJ p ∨ x=zaJ q:=by
  have hzp: ∀ t∈ K,F t (zaJ p)=0:=by
    intro t ht
    rw [haxis t ht p (left_mem_Icc.mpr hpq.le)]
    ext i
    fin_cases i <;> simp
  have hzq: ∀ t∈ K,F t (zaJ q)=0:=by
    intro t ht
    rw [haxis t ht q (right_mem_Icc.mpr hpq.le)]
    ext i
    fin_cases i <;> simp
  obtain ⟨rp,hrp,hp⟩:=zS3 hK F hF hD _ hIp hzp
  obtain ⟨rq,hrq,hq⟩:=zS3 hK F hF hD _ hIq hzq
  let U:Set Base:={x | ∀ t∈ K,F t x≠ 0}
  let O:=(ball (zaJ p) rp ∪ ball (zaJ q) rq) ∪ U
  have hO:IsOpen O:=(isOpen_ball.union isOpen_ball).union (Zpe hK hFc)
  have hAO: ∀ s∈ Icc p q,zaJ s∈ O:=by
    intro s hs
    by_cases hsp:s=p
    · subst s
      exact Or.inl (Or.inl (mem_ball_self hrp))
    by_cases hsq:s=q
    · subst s
      exact Or.inl (Or.inr (mem_ball_self hrq))
    apply Or.inr
    intro t ht he
    have he0:=congrFun he 0
    rw [haxis t ht s hs] at he0
    have hmul:(s-p)*(s-q)=0:=he0
    rcases mul_eq_zero.mp hmul with hh | hh
    · exact hsp (sub_eq_zero.mp hh)
    · exact hsq (sub_eq_zero.mp hh)
  obtain ⟨r,hr,hrect⟩:=zrz hpq.le hO
    (by simpa only [zdN] using hAO)
  refine ⟨r,O,hr,hO,hrect,?_⟩
  intro t ht x hx
  constructor
  · intro hz
    rcases hx with (hxp | hxq) | hxU
    · exact Or.inl ((hp t ht x hxp).mp hz)
    · exact Or.inr ((hq t ht x hxq).mp hz)
    · exact False.elim (hxU t ht hz)
  · rintro (rfl | rfl)
    · exact hzp t ht
    · exact hzq t ht
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma ZcH (L:Base→L[ℝ] Base):
    L=(ContinuousLinearMap.proj 0).smulRight (L (![1,0]:Base))+
      (ContinuousLinearMap.proj 1).smulRight (L (![0,1]:Base)):=by
  ext v:1
  have hv:v=v 0 • (![1,0]:Base)+v 1 • (![0,1]:Base):=by
    ext i
    fin_cases i <;> simp
  conv_lhs=>rw [hv]
  rw [map_add,map_smul,map_smul]
  rfl
lemma ZGs {G:Base→ Base} (hG:ContDiff ℝ ∞ G)
    {p q t:ℝ} {W:Set ℝ} (hW:IsOpen W) (ht:t∈ W)
    (haxis: ∀ s∈ W,G (zaJ s)= ![(s-p)*(s-q),0]):
    fderiv ℝ (zqt G p q) (zaJ t)=fderiv ℝ G (zaJ t):=by
  rw [Za4 hG]
  rw [←zw7 hG.contDiffAt hW ht haxis]
  change (ContinuousLinearMap.proj 1:Base→L[ℝ] ℝ).smulRight (fderiv ℝ G (zaJ t) (![0,1]:Base))+
    (ContinuousLinearMap.proj 0:Base→L[ℝ] ℝ).smulRight (fderiv ℝ G (zaJ t) (![1,0]:Base))=_
  rw [add_comm]
  exact (ZcH _).symm
public def zmU (G:Base→ Base) (p q s:ℝ) (x:Base):Base:=
  (1-s) • G x+s • zqt G p q x
lemma zZC {G:Base→ Base} (hG:ContDiff ℝ ∞ G) (p q:ℝ):
    ContDiff ℝ ∞ (fun z:ℝ × Base=>zmU G p q z.1 z.2):=
  ((contDiff_const.sub contDiff_fst).smul (hG.comp contDiff_snd)).add
    (contDiff_fst.smul ((zFc hG p q).comp contDiff_snd))
lemma zZA {G:Base→ Base} (hG:ContDiff ℝ ∞ G) (p q s:ℝ) (x:Base):
    fderiv ℝ (zmU G p q s) x=
      (1-s) • fderiv ℝ G x+s • fderiv ℝ (zqt G p q) x:=by
  exact (((hG.differentiable (by simp) x).hasFDerivAt.const_smul (1-s)).add
    (((zFc hG p q).differentiable (by simp) x).hasFDerivAt.const_smul s)).fderiv
lemma ZDf {G:Base→ Base} {p q t:ℝ}
    (he:G (zaJ t)= ![(t-p)*(t-q),0]) (s:ℝ):
    zmU G p q s (zaJ t)= ![(t-p)*(t-q),0]:=by
  rw [zmU,he,Za3,←add_smul]
  simp
lemma zZB {G:Base→ Base} (hG:ContDiff ℝ ∞ G)
    {p q t:ℝ} {W:Set ℝ} (hW:IsOpen W) (ht:t∈ W)
    (haxis: ∀ s∈ W,G (zaJ s)= ![(s-p)*(s-q),0]) (s:ℝ):
    fderiv ℝ (zmU G p q s) (zaJ t)=fderiv ℝ G (zaJ t):=by
  rw [zZA hG,ZGs hG hW ht haxis,
    ←add_smul]
  simp
lemma ZDg {G:Base→ Base} (hG:ContDiff ℝ ∞ G)
    {p q:ℝ} (hpq:p < q) {W:Set ℝ} (hW:IsOpen W) (hKW:Icc p q ⊆ W)
    (haxis: ∀ t∈ W,G (zaJ t)= ![(t-p)*(t-q),0])
    (hIp:Function.Bijective (fderiv ℝ G (zaJ p)))
    (hIq:Function.Bijective (fderiv ℝ G (zaJ q))):
    ∃ (r:ℝ) (O:Set Base),0 < r∧IsOpen O∧
      (∀ x∈ Icc (-r) r,∀ t∈ Icc (p-r) (q+r),(![x,t]:Base)∈ O)∧
      ∀ s∈ Icc (0:ℝ) 1,∀ x∈ O,zmU G p q s x=0↔
        x=zaJ p ∨ x=zaJ q:=by
  have hsmooth:=zZC hG p q
  have hFs: ∀ s∈ Icc (0:ℝ) 1,ContDiff ℝ ∞ (zmU G p q s):=by
    intro s _
    exact hsmooth.comp (contDiff_const.prodMk contDiff_id)
  have hD:Continuous (fun z:ℝ × Base=>fderiv ℝ (zmU G p q z.1) z.2):=by
    simp_rw [zZA hG]
    exact ((continuous_const.sub continuous_fst).smul
      ((hG.continuous_fderiv (by simp)).comp continuous_snd)).add
      (continuous_fst.smul (((zFc hG p q).continuous_fderiv (by simp)).comp continuous_snd))
  apply zTl isCompact_Icc _ hFs hsmooth.continuous hD hpq
  · intro s _ t ht
    exact ZDf (haxis t (hKW ht)) s
  · intro s _
    rw [zZB hG hW (hKW (left_mem_Icc.mpr hpq.le)) haxis]
    exact hIp
  · intro s _
    rw [zZB hG hW (hKW (right_mem_Icc.mpr hpq.le)) haxis]
    exact hIq
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
public def zpw (a b c:ℝ):Base→L[ℝ] Base:=
  (ContinuousLinearMap.proj 0).smulRight (![a,b]:Base)+
    (ContinuousLinearMap.proj 1).smulRight (![c,0]:Base)
lemma ZVr {a b c:ℝ} (hb:b≠ 0) (hc:c≠ 0):
    Function.Bijective (zpw a b c):=by
  have hi:Function.Injective (zpw a b c):=by
    intro u v he
    have h1:u 0=v 0:=by
      have hh:=congrFun he 1
      simp [zpw] at hh
      exact hh.resolve_right hb
    have h0:=congrFun he 0
    simp only [zpw,add_apply,ContinuousLinearMap.smulRight_apply,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,ContinuousLinearMap.proj_apply,
      Matrix.cons_val_zero] at h0
    rw [h1] at h0
    have h2:u 1=v 1:=mul_right_cancel₀ hc (add_left_cancel h0)
    ext i
    fin_cases i
    · exact h1
    · exact h2
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=(zpw a b c).toLinearMap) rfl).mp hi⟩
lemma ZJH (L:Base→L[ℝ] Base) {c:ℝ}
    (hc:c≠ 0) (he:L (![0,1]:Base)= ![c,0])
    (hb:(L (![1,0]:Base)) 1≠ 0):Function.Bijective L:=by
  have hL:L=zpw (L ![1,0] 0) (L ![1,0] 1) c:=by
    rw [ZcH L,he]
    ext v i
    fin_cases i <;> simp [zpw]
  rw [hL]
  exact ZVr hb hc
lemma Zrp {a b s:ℝ} (hab:0 < a*b) (hs:s∈ Icc (0:ℝ) 1):
    (1-s)*a+s*b≠ 0:=by
  rcases mul_pos_iff.mp hab with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · have hpos:0 < (1-s)*a+s*b:=by
      rcases lt_or_eq_of_le hs.2 with hlt | rfl
      · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) ha) (mul_nonneg hs.1 hb.le)
      · simpa using hb
    exact hpos.ne'
  · have hneg:(1-s)*a+s*b < 0:=by
      rcases lt_or_eq_of_le hs.2 with hlt | rfl
      · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg (by linarith) ha)
          (mul_nonpos_of_nonneg_of_nonpos hs.1 hb.le)
      · simpa using hb
    exact hneg.ne
lemma zUd (L J:Base→L[ℝ] Base) {c s:ℝ}
    (hc:c≠ 0) (hL:L (![0,1]:Base)= ![c,0])
    (hJ:J (![0,1]:Base)= ![c,0])
    (hprod:0 < (L (![1,0]:Base) 1)*(J (![1,0]:Base) 1))
    (hs:s∈ Icc (0:ℝ) 1):Function.Bijective ((1-s) • L+s • J):=by
  apply ZJH _ hc
  · simp only [add_apply,smul_apply,hL,hJ]
    rw [←add_smul]
    simp
  · change (1-s)*(L (![1,0]:Base) 1)+s*(J (![1,0]:Base) 1)≠ 0
    exact Zrp hprod hs
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
public def zhl (r:ℝ):ℝ:=if 0 < r then 1 else -1
public def zju (p q a b t:ℝ):ℝ:=
  ((q-t)/(q-p))*zhl a+((t-p)/(q-p))*zhl b
lemma ZaG {r:ℝ} (hr:r≠ 0):0 < r*zhl r:=by
  by_cases hp:0 < r
  · simp [zhl,hp]
  · have hn:r < 0:=lt_of_le_of_ne (le_of_not_gt hp) hr
    simp [zhl,hp,hn]
lemma ZuW {p q a b:ℝ} (hpq:p≠ q):
    zju p q a b p=zhl a:=by
  simp [zju,sub_ne_zero.mpr hpq.symm]
lemma ZuZ {p q a b:ℝ} (hpq:p≠ q):
    zju p q a b q=zhl b:=by
  simp [zju,sub_ne_zero.mpr hpq.symm]
lemma zV5 (p q a b:ℝ):
    ContDiff ℝ ∞ (zju p q a b):=by
  unfold zju
  fun_prop
lemma ZuX {p q a b:ℝ} (hpq:p≠ q) (ha:a≠ 0):
    0 < a*zju p q a b p:=by
  rw [ZuW hpq]
  exact ZaG ha
lemma Zu0 {p q a b:ℝ} (hpq:p≠ q) (hb:b≠ 0):
    0 < b*zju p q a b q:=by
  rw [ZuZ hpq]
  exact ZaG hb
lemma Zu1 {p q a b:ℝ} (hpq:p≠ q)
    (hsame:zhl a=zhl b) (t:ℝ):
    zju p q a b t=zhl a:=by
  unfold zju
  rw [←hsame]
  field_simp [sub_ne_zero.mpr hpq.symm]
  ring
lemma ZuY {p q a b:ℝ} (hpq:p≠ q)
    (hopp:zhl b= -zhl a) (t:ℝ):
    zju p q a b t=((p+q-2*t)/(q-p))*zhl a:=by
  unfold zju
  rw [hopp]
  field_simp [sub_ne_zero.mpr hpq.symm]
  ring
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
public def zmG (b:ℝ→ ℝ) (p q:ℝ) (x:Base):Base:=
  zqs p q x+(x 0*b (x 1)) • (![0,1]:Base)
lemma Zuw {b:ℝ→ ℝ} (hb:ContDiff ℝ ∞ b) (p q:ℝ):
    ContDiff ℝ ∞ (zmG b p q):=by
  unfold zmG
  exact (Za1 p q).add
    (((contDiff_apply ℝ ℝ 0).mul (hb.comp (contDiff_apply ℝ ℝ 1))).smul contDiff_const)
lemma zDR (b:ℝ→ ℝ) (p q:ℝ) (x:Base):
    zmG b p q x= ![(x 1-p)*(x 1-q),x 0*b (x 1)]:=by
  ext i
  fin_cases i <;> simp [zmG,zqs]
lemma Zuu (b:ℝ→ ℝ) (p q t:ℝ):
    zmG b p q (zaJ t)= ![(t-p)*(t-q),0]:=by
  simp [zDR,zdN]
lemma Zuv {b:ℝ→ ℝ} (hb:ContDiff ℝ ∞ b) (p q t:ℝ):
    fderiv ℝ (zmG b p q) (zaJ t)=
      zpw 0 (b t) ((t-p)+(t-q)):=by
  have hb':=(hb.differentiable (by simp) t).hasFDerivAt.comp
    (zaJ t) (hasFDerivAt_apply (𝕜:=ℝ) (1:Fin 2) (zaJ t))
  have hh:=(Za0 p q (zaJ t)).add
    (((hasFDerivAt_apply (𝕜:=ℝ) (0:Fin 2) (zaJ t)).mul hb').smul_const
      (![0,1]:Base))
  change HasFDerivAt (zmG b p q) _ _ at hh
  rw [hh.fderiv]
  ext v i
  fin_cases i <;> simp [zpw,zdN]
  ring
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
public def zod (F G:Base→ Base) (s:ℝ) (x:Base):Base:=
  (1-s) • F x+s • G x
lemma ZcB {F G:Base→ Base}
    (hF:ContDiff ℝ ∞ F) (hG:ContDiff ℝ ∞ G):
    ContDiff ℝ ∞ (fun z:ℝ × Base=>zod F G z.1 z.2):=
  ((contDiff_const.sub contDiff_fst).smul (hF.comp contDiff_snd)).add
    (contDiff_fst.smul (hG.comp contDiff_snd))
lemma zNr {F G:Base→ Base}
    (hF:ContDiff ℝ ∞ F) (hG:ContDiff ℝ ∞ G) (s:ℝ) (x:Base):
    fderiv ℝ (zod F G s) x=
      (1-s) • fderiv ℝ F x+s • fderiv ℝ G x:=
  (((hF.differentiable (by simp) x).hasFDerivAt.const_smul (1-s)).add
    ((hG.differentiable (by simp) x).hasFDerivAt.const_smul s)).fderiv
lemma ZJz {F G:Base→ Base} {p q t:ℝ}
    (hF:F (zaJ t)= ![(t-p)*(t-q),0])
    (hG:G (zaJ t)= ![(t-p)*(t-q),0]) (s:ℝ):
    zod F G s (zaJ t)= ![(t-p)*(t-q),0]:=by
  rw [zod,hF,hG,←add_smul]
  simp
lemma ZJA {F G:Base→ Base}
    (hF:ContDiff ℝ ∞ F) (hG:ContDiff ℝ ∞ G)
    {p q:ℝ} (hpq:p < q) {W:Set ℝ} (hW:IsOpen W) (hKW:Icc p q ⊆ W)
    (hFa: ∀ t∈ W,F (zaJ t)= ![(t-p)*(t-q),0])
    (hGa: ∀ t∈ W,G (zaJ t)= ![(t-p)*(t-q),0])
    (hsp:0 < (fderiv ℝ F (zaJ p) ![1,0] 1)*
      (fderiv ℝ G (zaJ p) ![1,0] 1))
    (hsq:0 < (fderiv ℝ F (zaJ q) ![1,0] 1)*
      (fderiv ℝ G (zaJ q) ![1,0] 1)):
    ∃ (r:ℝ) (O:Set Base),0 < r∧IsOpen O∧
      (∀ x∈ Icc (-r) r,∀ t∈ Icc (p-r) (q+r),(![x,t]:Base)∈ O)∧
      ∀ s∈ Icc (0:ℝ) 1,∀ x∈ O,zod F G s x=0↔
        x=zaJ p ∨ x=zaJ q:=by
  have hsm:=ZcB hF hG
  have hFs: ∀ s∈ Icc (0:ℝ) 1,ContDiff ℝ ∞ (zod F G s):=by
    intro s _
    exact hsm.comp (contDiff_const.prodMk contDiff_id)
  have hD:Continuous (fun z:ℝ × Base=>fderiv ℝ (zod F G z.1) z.2):=by
    simp_rw [zNr hF hG]
    exact ((continuous_const.sub continuous_fst).smul
      ((hF.continuous_fderiv (by simp)).comp continuous_snd)).add
      (continuous_fst.smul ((hG.continuous_fderiv (by simp)).comp continuous_snd))
  apply zTl isCompact_Icc _ hFs hsm.continuous hD hpq
  · intro s _ t ht
    exact ZJz (hFa t (hKW ht)) (hGa t (hKW ht)) s
  · intro s hs
    rw [zNr hF hG]
    apply zUd _ _ (c:=(p-p)+(p-q)) (by linarith)
      (zw7 hF.contDiffAt hW (hKW (left_mem_Icc.mpr hpq.le)) hFa)
      (zw7 hG.contDiffAt hW (hKW (left_mem_Icc.mpr hpq.le)) hGa) hsp hs
  · intro s hs
    rw [zNr hF hG]
    apply zUd _ _ (c:=(q-p)+(q-q)) (by linarith)
      (zw7 hF.contDiffAt hW (hKW (right_mem_Icc.mpr hpq.le)) hFa)
      (zw7 hG.contDiffAt hW (hKW (right_mem_Icc.mpr hpq.le)) hGa) hsq hs
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
public abbrev zcI:=Fin 3→ ℝ
public def ziu (a b c:ℝ):zcI:=
  ![a^2+b^2-c^2,2*b*c,-2*a*c]
public def ziv (a b c:ℝ):zcI:=
  ![2*b*c,a^2-b^2+c^2,2*a*b]
public def zqD (a b c:ℝ):Base→L[ℝ] zcI:=
  (ContinuousLinearMap.proj 0).smulRight (ziu a b c) +
    (ContinuousLinearMap.proj 1).smulRight (ziv a b c)
lemma ZJR (a b c:ℝ) (v:Base):
    zqD a b c v=
      v 0 • ziu a b c + v 1 • ziv a b c:=by
  rfl
lemma ZPD (a b c:ℝ):
    (ziu a b c 0)^2+(ziu a b c 1)^2+
      (ziu a b c 2)^2=(a^2+b^2+c^2)^2:=by
  dsimp [ziu]
  ring
lemma ZPE (a b c:ℝ):
    (ziv a b c 0)^2+(ziv a b c 1)^2+
      (ziv a b c 2)^2=(a^2+b^2+c^2)^2:=by
  dsimp [ziv]
  ring
lemma Ze0 (a b c:ℝ):
    ziu a b c 0 * ziv a b c 0+
      ziu a b c 1 * ziv a b c 1+
      ziu a b c 2 * ziv a b c 2=0:=by
  dsimp [ziu,ziv]
  ring
lemma ZcO {a b c:ℝ} (hq:0 < a^2+b^2+c^2):
    Function.Injective (zqD a b c):=by
  intro u v huv
  have he (i:Fin 3):
      (u 0-v 0)*ziu a b c i+(u 1-v 1)*ziv a b c i=0:=by
    have hi:=congrFun huv i
    simp only [ZJR,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hi
    linear_combination hi
  have hd0:(u 0-v 0)*(a^2+b^2+c^2)^2=0:=by
    rw [←ZPD a b c]
    linear_combination (ziu a b c 0)*he 0+
      (ziu a b c 1)*he 1+(ziu a b c 2)*he 2-
      (u 1-v 1)*Ze0 a b c
  have hd1:(u 1-v 1)*(a^2+b^2+c^2)^2=0:=by
    rw [←ZPE a b c]
    linear_combination (ziv a b c 0)*he 0+
      (ziv a b c 1)*he 1+(ziv a b c 2)*he 2-
      (u 0-v 0)*Ze0 a b c
  have hn:(a^2+b^2+c^2)^2≠ 0:=(sq_pos_of_pos hq).ne'
  have h0:=sub_eq_zero.mp ((mul_eq_zero.mp hd0).resolve_right hn)
  have h1:=sub_eq_zero.mp ((mul_eq_zero.mp hd1).resolve_right hn)
  ext i
  fin_cases i
  · exact h0
  · exact h1
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
public def zhG (r y z:ℝ):Base→L[ℝ] zcI:=
  (ContinuousLinearMap.proj 0).smulRight (![r,0,0]:zcI)+
    (ContinuousLinearMap.proj 1).smulRight (![0,y,z]:zcI)
public def zsU (a b c e:ℝ):Base→L[ℝ] zcI:=
  zqD a b c-
    (ContinuousLinearMap.proj 1).smulRight (![0,e,0]:zcI)
lemma zCE {r y z:ℝ} (hr:r≠ 0) (hn:y≠ 0 ∨ z≠ 0):
    Function.Injective (zhG r y z):=by
  intro u v he
  have h0:u 0=v 0:=by
    have hh:=congrFun he 0
    simp [zhG] at hh
    exact hh.resolve_right hr
  have h1:u 1=v 1:=by
    rcases hn with hn | hn
    · have hh:=congrFun he 1
      simp [zhG] at hh
      exact hh.resolve_right hn
    · have hh:=congrFun he 2
      simp [zhG] at hh
      exact hh.resolve_right hn
  ext i
  fin_cases i
  · exact h0
  · exact h1
lemma ZfD (a b e:ℝ):
    zsU a b 0 e=zhG (a^2+b^2) (a^2-b^2-e) (2*a*b):=by
  ext v i
  fin_cases i <;> simp [zsU,zhG,zqD,
    ziu,ziv]
  all_goals ring
lemma ZQR {a b e:ℝ} (hr:1 < a^2+b^2)
    (he:e∈ Icc (0:ℝ) 1):Function.Injective (zsU a b 0 e):=by
  rw [ZfD]
  apply zCE (by linarith)
  by_contra hn
  push Not at hn
  have hab:a*b=0:=by nlinarith [hn.2]
  rcases mul_eq_zero.mp hab with ha | hb
  · rw [ha] at hr hn
    simp only [zero_mul,mul_zero] at hr hn
    nlinarith [he.1,sq_nonneg b]
  · rw [hb] at hr hn
    simp only [mul_zero] at hr hn
    linarith [he.2]
lemma ZQQ {a b c e:ℝ} (hq:0 < a^2+b^2+c^2)
    (hcase:e=0 ∨ c=0∧1 < a^2+b^2∧e∈ Icc (0:ℝ) 1):
    Function.Injective (zsU a b c e):=by
  rcases hcase with rfl | ⟨rfl,hr,he⟩
  · have hz:(ContinuousLinearMap.proj 1:Base→L[ℝ] ℝ).smulRight
        (![0,(0:ℝ),0]:zcI)=0:=by
      ext v i
      fin_cases i <;> simp
    rw [zsU,hz,sub_zero]
    exact ZcO hq
  · exact ZQR hr he
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
public def zBw (r:ℝ):Base→L[ℝ] Base:=
  (ContinuousLinearMap.proj 0).smulRight (![r,0]:Base)+
    (ContinuousLinearMap.proj 1).smulRight (![0,1]:Base)
lemma zOH (r:ℝ) (v:Base):
    zBw r v= ![r*v 0,v 1]:=by
  ext i
  fin_cases i <;> simp [zBw,mul_comm]
lemma ZP7 {r:ℝ} (hr:r≠ 0):
    Function.Injective (zBw r):=by
  intro u v he
  rw [zOH,zOH] at he
  have h0:u 0=v 0:=mul_left_cancel₀ hr (congrFun he 0)
  have h1:u 1=v 1:=congrFun he 1
  ext i
  fin_cases i
  · exact h0
  · exact h1
lemma ZP8:ContDiff ℝ ∞ zBw:=by
  have hV:ContDiff ℝ ∞ (fun r:ℝ=>(![r,0]:Base)):=by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_id
    · exact contDiff_const
  exact (contDiff_const.smulRight hV).add contDiff_const
public def zzD (L:Base→L[ℝ] zcI):ℝ:=
  Real.sqrt ((L (![1,0]:Base) 0)^2+(L (![1,0]:Base) 1)^2+(L (![1,0]:Base) 2)^2)
public def zw6 (L:Base→L[ℝ] zcI):Base→L[ℝ] zcI:=
  L.comp (zBw (zzD L)⁻¹)
lemma zEh {L:Base→L[ℝ] zcI} (hL:Function.Injective L):
    0 < zzD L:=by
  apply Real.sqrt_pos.mpr
  by_contra hn
  have hs:(L (![1,0]:Base) 0)^2+(L (![1,0]:Base) 1)^2+(L (![1,0]:Base) 2)^2≤ 0:=
    le_of_not_gt hn
  have h0:L (![1,0]:Base) 0=0:=by nlinarith [sq_nonneg (L ![1,0] 0),sq_nonneg (L ![1,0] 1),sq_nonneg (L ![1,0] 2)]
  have h1:L (![1,0]:Base) 1=0:=by nlinarith [sq_nonneg (L ![1,0] 0),sq_nonneg (L ![1,0] 1),sq_nonneg (L ![1,0] 2)]
  have h2:L (![1,0]:Base) 2=0:=by nlinarith [sq_nonneg (L ![1,0] 0),sq_nonneg (L ![1,0] 1),sq_nonneg (L ![1,0] 2)]
  have hz:L (![1,0]:Base)=L 0:=by
    rw [map_zero]
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have he:=congrFun (hL hz) 0
  norm_num at he
lemma ZGn {L:Base→L[ℝ] zcI} (hL:Function.Injective L):
    Function.Injective (zw6 L):=
  hL.comp (ZP7 (inv_ne_zero (zEh hL).ne'))
lemma ZyL {A:Base→ Base→L[ℝ] zcI} (hA:ContDiff ℝ ∞ A)
    (hI: ∀ x,Function.Injective (A x)):ContDiff ℝ ∞ (fun x=>zzD (A x)):=by
  have hv:=hA.clm_apply (contDiff_const (c:=(![1,0]:Base)))
  have h0:ContDiff ℝ ∞ (fun x=>(A x) (![1,0]:Base) 0):=(contDiff_apply ℝ ℝ 0).comp hv
  have h1:ContDiff ℝ ∞ (fun x=>(A x) (![1,0]:Base) 1):=(contDiff_apply ℝ ℝ 1).comp hv
  have h2:ContDiff ℝ ∞ (fun x=>(A x) (![1,0]:Base) 2):=(contDiff_apply ℝ ℝ 2).comp hv
  apply ((h0.pow 2).add (h1.pow 2) |>.add (h2.pow 2)).sqrt
  intro x
  exact (Real.sqrt_pos.mp (zEh (hI x))).ne'
lemma ZGo {A:Base→ Base→L[ℝ] zcI} (hA:ContDiff ℝ ∞ A)
    (hI: ∀ x,Function.Injective (A x)):ContDiff ℝ ∞ (fun x=>zw6 (A x)):=
  hA.clm_comp (ZP8.comp
    ((ZyL hA hI).inv (fun x=>(zEh (hI x)).ne')))
lemma zXk (r y z:ℝ) (hr:0≤ r):
    zzD (zhG r y z)=r:=by
  simp [zzD,zhG,Real.sqrt_sq hr]
lemma ZGm (r y z:ℝ) (hr:0 < r):
    zw6 (zhG r y z)=zhG 1 y z:=by
  rw [zw6,zXk r y z hr.le]
  ext v i
  fin_cases i <;> simp [ContinuousLinearMap.comp_apply,zOH,zhG,
    hr.ne',mul_comm,mul_left_comm]
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
public def zwt (χ:Base→ ℝ) (x:Base):Base→L[ℝ] zcI:=
  zqD (x 0) (x 1) (χ x)
lemma zWJ {χ:Base→ ℝ} (hχ:ContDiff ℝ ∞ χ):
    ContDiff ℝ ∞ (zwt χ):=by
  have hu:ContDiff ℝ ∞ (fun x:Base=>ziu (x 0) (x 1) (χ x)):=by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> dsimp [ziu] <;> fun_prop
  have hv:ContDiff ℝ ∞ (fun x:Base=>ziv (x 0) (x 1) (χ x)):=by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> dsimp [ziv] <;> fun_prop
  exact (contDiff_const.smulRight hu).add (contDiff_const.smulRight hv)
end FS
end SR
end
section
open Set Filter Metric
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
public def zBz (x:Base):Base→L[ℝ] zcI:=
  zsU (x 0) (x 1) 0 1
public def zWL (χ ψ:Base→ ℝ) (x:Base):Base→L[ℝ] zcI:=
  zwt χ x-
    (ContinuousLinearMap.proj 1).smulRight (![0,1-ψ x,0]:zcI)
lemma Zxx {χ ψ:Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hψ:ContDiff ℝ ∞ ψ):ContDiff ℝ ∞ (zWL χ ψ):=by
  have hV:ContDiff ℝ ∞ (fun x=>(![0,1-ψ x,0]:zcI)):=by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_const
    · exact contDiff_const.sub hψ
    · exact contDiff_const
  exact (zWJ hχ).sub (contDiff_const.smulRight hV)
lemma ZaN {x:Base} {r:ℝ} (hr:1 < r)
    (hx:x ∉ closedBall (0:Base) r):
    1 < (x 0)^2+(x 1)^2:=by
  by_contra hh
  have hs:(x 0)^2+(x 1)^2≤ 1:=le_of_not_gt hh
  have hn:‖x‖ ≤ 1:=by
    apply (pi_norm_le_iff_of_nonneg (by norm_num:(0:ℝ)≤1)).mpr
    intro i
    rw [Real.norm_eq_abs,abs_le]
    fin_cases i
    · change -1≤ x 0∧x 0≤ 1
      constructor <;> nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]
    · change -1≤ x 1∧x 1≤ 1
      constructor <;> nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]
  apply hx
  simpa only [mem_closedBall,dist_zero_right] using hn.trans hr.le
lemma zTc {R:ℝ} (hR:1 < R):
    ∃ (A:Base→ Base→L[ℝ] zcI) (K:Set Base),
      ContDiff ℝ ∞ A∧(∀ x,Function.Injective (A x))∧IsCompact K∧
      K ⊆ ball (0:Base) R∧ ∀ x ∉ K,A=ᶠ[𝓝 x] zBz:=by
  let r:ℝ:=(1+R)/2
  have hr:1 < r:=by dsimp [r]; linarith
  have hrR:r < R:=by dsimp [r]; linarith
  obtain ⟨χ,hχ,hχc,_hχr,hχs,hχone⟩:=zax.zky
    (isCompact_singleton (x:=(0:Base))) isOpen_ball
    (singleton_subset_iff.mpr (mem_ball_self (by linarith:(0:ℝ)<r)))
  obtain ⟨ψ,hψ,hψc,hψr,hψs,hψone⟩:=zax.zky
    (isCompact_closedBall (0:Base) r) isOpen_ball
    (closedBall_subset_ball hrR)
  let A:=zWL χ ψ
  let K:=tsupport χ ∪ tsupport ψ
  refine ⟨A,K,Zxx hχ hψ,?_,hχc.union hψc,?_,?_⟩
  · intro x
    change Function.Injective (zsU (x 0) (x 1) (χ x) (1-ψ x))
    apply ZQQ
    · by_cases hx:x=0
      · subst x
        rw [hχone 0 (mem_singleton 0)]
        norm_num
      · have hn:0 < (x 0)^2+(x 1)^2:=by
          by_contra hh
          have h0:x 0=0:=by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]
          have h1:x 1=0:=by nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]
          apply hx
          ext i
          fin_cases i
          · exact h0
          · exact h1
        exact add_pos_of_pos_of_nonneg hn (sq_nonneg _)
    · by_cases he:1-ψ x=0
      · exact Or.inl he
      · have hx:x ∉ closedBall (0:Base) r:=by
          intro hx
          exact he (by rw [hψone x hx]; ring)
        have hc:χ x=0:=image_eq_zero_of_notMem_tsupport
          (fun hh=>hx (ball_subset_closedBall (hχs hh)))
        exact Or.inr ⟨hc,ZaN hr hx,by
          constructor <;> linarith [(hψr x).1,(hψr x).2]⟩
  · intro x hx
    rcases hx with hx | hx
    · exact (ball_subset_ball hrR.le) (hχs hx)
    · exact hψs hx
  · intro x hx
    have hxc:x ∉ tsupport χ:=fun h=>hx (Or.inl h)
    have hxp:x ∉ tsupport ψ:=fun h=>hx (Or.inr h)
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hxc,
      notMem_tsupport_iff_eventuallyEq.mp hxp] with y hyc hyp
    change χ y=0 at hyc
    change ψ y=0 at hyp
    change zsU (y 0) (y 1) (χ y) (1-ψ y)=zBz y
    simp only [hyc,hyp,sub_zero,zBz]
end FS
end SR
end
section
open Set Filter Metric
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
public def zp5 (x:Base):Base→L[ℝ] zcI:=
  zhG 1 ((x 0)^2-(x 1)^2-1) (2*x 0*x 1)
lemma zSN {R:ℝ} (hR:1 < R):
    ∃ (B:Base→ Base→L[ℝ] zcI) (K:Set Base),
      ContDiff ℝ ∞ B∧(∀ x,Function.Injective (B x))∧IsCompact K∧
      K ⊆ ball (0:Base) R∧ ∀ x ∉ K,B=ᶠ[𝓝 x] zp5:=by
  obtain ⟨A,K,hA,hAI,hK,hKB,hAe⟩:=zTc hR
  refine ⟨fun x=>zw6 (A x),K,ZGo hA hAI,
    fun x=>ZGn (hAI x),hK,hKB,?_⟩
  intro x hx
  filter_upwards [hAe x hx] with y hy
  have he:zBz y=
      zhG ((y 0)^2+(y 1)^2) ((y 0)^2-(y 1)^2-1) (2*y 0*y 1):=
    ZfD _ _ _
  have hr:0 < (y 0)^2+(y 1)^2:=by
    have hp:=zEh (hAI y)
    rwa [hy,he,zXk _ _ _ (by positivity)] at hp
  change zw6 (A y)=_
  rw [hy,he,ZGm _ _ _ hr]
  rfl
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
public def zlj (N:Base→ Base) (x:Base):Base→L[ℝ] zcI:=
  zhG 1 (N x 0) (N x 1)
lemma zVy {N:Base→ Base} (hN:ContDiff ℝ ∞ N):
    ContDiff ℝ ∞ (zlj N):=by
  have h:ContDiff ℝ ∞ (fun x=>(![0,N x 0,N x 1]:zcI)):=by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_const
    · exact (contDiff_apply ℝ ℝ 0).comp hN
    · exact (contDiff_apply ℝ ℝ 1).comp hN
  exact contDiff_const.add (contDiff_const.smulRight h)
lemma Zua {N:Base→ Base} {x:Base} (hN:N x≠ 0):
    Function.Injective (zlj N x):=by
  apply zCE (by norm_num)
  by_contra hn
  push Not at hn
  apply hN
  ext i
  fin_cases i
  · exact hn.1
  · exact hn.2
public def zms (N:Base→ Base) (U:Set Base):Prop:=
  ∃ (A:Base→ Base→L[ℝ] zcI) (K:Set Base),
    ContDiff ℝ ∞ A∧IsCompact K∧K ⊆ U∧
    (∀ x∈ U,Function.Injective (A x))∧
    ∀ x ∉ K,A x=zlj N x
lemma zOj
    {H:ℝ→ Base→ Base} (hH:ContDiff ℝ ∞ (fun z:ℝ × Base=>H z.1 z.2))
    {U Z:Set Base} (hU:IsOpen U) (hZ:IsCompact Z) (hZU:Z ⊆ U)
    (hz: ∀ s∈ Icc (0:ℝ) 1,∀ x∈ U,x ∉ Z→ H s x≠ 0)
    (hfill:zms (H 1) U):
    zms (H 0) U:=by
  obtain ⟨B,K,hB,hK,hKU,hBI,hBe⟩:=hfill
  obtain ⟨χ,hχ,hχc,hχr,hχs,hχone⟩:=
    zax.zky (hK.union hZ) hU (union_subset hKU hZU)
  let Q:=fun s x=>zlj (H s) x
  let A:=fun x=>B x+Q (χ x) x-Q 1 x
  have hQc:ContDiff ℝ ∞ (fun x=>Q (χ x) x):=
    zVy (hH.comp (hχ.prodMk contDiff_id))
  have hQ1:ContDiff ℝ ∞ (Q 1):=
    zVy (hH.comp (contDiff_const.prodMk contDiff_id))
  refine ⟨A,K ∪ tsupport χ,(hB.add hQc).sub hQ1,hK.union hχc,
    union_subset hKU hχs,?_,?_⟩
  · intro x hx
    by_cases he:χ x=1
    · have hAB:A x=B x:=by simp [A,he]
      rw [hAB]
      exact hBI x hx
    · have hxK:x ∉ K:=fun hk=>he (hχone x (Or.inl hk))
      have hxZ:x ∉ Z:=fun hz'=>he (hχone x (Or.inr hz'))
      have hAQ:A x=Q (χ x) x:=by
        dsimp only [A]
        rw [hBe x hxK]
        dsimp [Q]
        abel
      rw [hAQ]
      exact Zua (hz (χ x) (hχr x) x hx hxZ)
  · intro x hx
    have hxK:x ∉ K:=fun h=>hx (Or.inl h)
    have hxχ:x ∉ tsupport χ:=fun h=>hx (Or.inr h)
    have hχ0:χ x=0:=image_eq_zero_of_notMem_tsupport hxχ
    dsimp only [A]
    rw [hχ0,hBe x hxK]
    dsimp [Q]
    abel
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma ZpH {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D A:Base→ E} (hD:ContDiff ℝ ∞ D) {V K:Set Base}
    (hV:IsOpen V) (hA:ContDiffOn ℝ ∞ A V) (hK:IsCompact K) (hKV:K ⊆ V)
    (he: ∀ x∈ V,x ∉ K→ A x=D x):
    ∃ B:Base→ E,ContDiff ℝ ∞ B∧tsupport (B-D) ⊆ K∧
      EqOn B A V∧ ∀ x ∉ K,B x=D x:=by
  obtain ⟨χ,hχ,_hc,_hr,hχV,hχone⟩:=zax.zky hK hV hKV
  let B:=fun x=>D x+χ x • (A x-D x)
  have hB:ContDiff ℝ ∞ B:=hD.add
    (zax.ZgR hV hχ (hA.sub hD.contDiffOn) hχV)
  have hext: ∀ x ∉ K,B x=D x:=by
    intro x hx
    by_cases hxV:x∈ V
    · simp [B,he x hxV hx]
    · have hz:χ x=0:=image_eq_zero_of_notMem_tsupport (fun ht=>hxV (hχV ht))
      simp [B,hz]
  refine ⟨B,hB,?_,?_,hext⟩
  · apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hxK
    exact hx (by simp only [Pi.sub_apply,hext x hxK,sub_self])
  · intro x hx
    by_cases hxK:x∈ K
    · simp only [B,hχone x hxK,one_smul,add_sub_cancel]
    · rw [hext x hxK,he x hx hxK]
end FS
end SR
end
section
open Set Filter Matrix
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
public def zsk (c:ℝ):Base→L[ℝ] Base:=
  ContinuousLinearMap.id ℝ Base+(ContinuousLinearMap.proj 1).smulRight (![c,0]:Base)
lemma ZDW (c:ℝ):Function.Injective (zsk c):=by
  intro u v he
  have h1:u 1=v 1:=by simpa [zsk] using congrFun he 1
  have h0:u 0+u 1*c=v 0+v 1*c:=congrFun he 0
  rw [h1] at h0
  ext i
  fin_cases i
  · exact add_right_cancel h0
  · exact h1
lemma ZDX:ContDiff ℝ ∞ zsk:=by
  have h:ContDiff ℝ ∞ (fun c:ℝ=>(![c,0]:Base)):=by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> dsimp <;> fun_prop
  exact contDiff_const.add (contDiff_const.smulRight h)
lemma Zub (N:Base→ Base) (x:Base) (c:ℝ) (v:Base):
    zlj N x (zsk c v)= ![v 0+v 1*c,v 1*N x 0,v 1*N x 1]:=by
  ext i
  fin_cases i <;> simp [zlj,zhG,zsk,Matrix.vecHead,Matrix.vecTail]
public def zst (d:Base):zcI→L[ℝ] (Base × ℝ):=
  (ContinuousLinearMap.proj 0).smulRight ((0:Base),1)+
    (ContinuousLinearMap.proj 1).smulRight (zhm d (![1,0]:Base),0)+
    (ContinuousLinearMap.proj 2).smulRight (zhm d (![0,1]:Base),0)
lemma zME (d:Base) (v:zcI):
    zst d v=(zhm d ![v 1,v 2],v 0):=by
  apply Prod.ext
  · ext i
    fin_cases i <;> simp [zst,zFF] <;> ring
  · simp [zst]
lemma ZF7 {d:Base} (hd:d≠ 0):Function.Injective (zst d):=by
  intro u v he
  rw [zME,zME] at he
  have h12:=(zsI hd).injective (congrArg Prod.fst he)
  ext i
  fin_cases i
  · exact congrArg Prod.snd he
  · exact congrFun h12 0
  · exact congrFun h12 1
lemma ZF8:ContDiff ℝ ∞ zst:=by
  exact (contDiff_const.add (contDiff_const.smulRight
    ((zFG.clm_apply contDiff_const).prodMk contDiff_const))).add
    (contDiff_const.smulRight
      ((zFG.clm_apply contDiff_const).prodMk contDiff_const))
lemma Zzm (L:Base→L[ℝ] zcI):
    L=(ContinuousLinearMap.proj 0).smulRight (L (![1,0]:Base))+
      (ContinuousLinearMap.proj 1).smulRight (L (![0,1]:Base)):=by
  ext v:1
  have hv:v=v 0 • (![1,0]:Base)+v 1 • (![0,1]:Base):=by
    ext i
    fin_cases i <;> simp
  conv_lhs=>rw [hv]
  rw [map_add,map_smul,map_smul]
  rfl
public def zum (φ:Base→ PT 3) (a:zcI) (x:Base):ℝ:=
  ((zfW (zdE φ x) a).inverse
    (ziI φ x (![0,1]:Base))).2
public def zHt (φ:Base→ PT 3) (a:zcI)
    (d:ℝ→ Base) (B:Base→ Base→L[ℝ] zcI) (x:Base):
    Base→L[ℝ] zcI:=
  (zfW (zdE φ x) a).comp
    ((zst (d (x 1))).comp ((B x).comp (zsk (zum φ a x))))
lemma ZVc {φ:Base→ PT 3} {a:zcI}
    {d:ℝ→ Base} {B:Base→ Base→L[ℝ] zcI} {x:Base}
    (hu:zdE φ x≠ 0) (ha: ∀ r:ℝ,r • zdE φ x≠ a)
    (hd:d (x 1)≠ 0) (hB:Function.Injective (B x)):
    Function.Injective (zHt φ a d B x):=
  (zKg hu ha).1.comp ((ZF7 hd).comp
    (hB.comp (ZDW _)))
lemma ZVb (φ:Base→ PT 3) (a:zcI)
    (d:ℝ→ Base) (x:Base) (hu:zdE φ x≠ 0)
    (ha: ∀ r:ℝ,r • zdE φ x≠ a) (hd:d (x 1)≠ 0):
    zHt φ a d (zlj (zfb d (zdZ φ a))) x=
      ziI φ x:=by
  let T:=zfW (zdE φ x) a
  have hT:=zrQ hu ha
  have hP:=zsI hd
  have hL:=Zzm (ziI φ x)
  rw [hL]
  ext v:1
  change T (zst (d (x 1))
    (zlj (zfb d (zdZ φ a)) x (zsk (zum φ a x) v)))=_
  rw [Zub,zME]
  have he:zhm (d (x 1)) (zfb d (zdZ φ a) x)=zdZ φ a x:=
    hP.self_apply_inverse _
  have hz:(![v 1 * zfb d (zdZ φ a) x 0,
      v 1 * zfb d (zdZ φ a) x 1]:Base)=
      v 1 • zfb d (zdZ φ a) x:=by ext i; fin_cases i <;> rfl
  change T (zhm (d (x 1))
    ![v 1 * zfb d (zdZ φ a) x 0,
      v 1 * zfb d (zdZ φ a) x 1],
    v 0+v 1*zum φ a x)=_
  rw [hz,map_smul,he]
  have hepair:(v 1 • zdZ φ a x,v 0+v 1*zum φ a x)=
      v 0 • ((0:Base),1)+v 1 • T.inverse (ziI φ x ![0,1]):=by
    apply Prod.ext
    · simp [zdZ,T]
    · simp [zum,T]
  rw [hepair,map_add,map_smul,map_smul,hT.self_apply_inverse]
  have hvel:T ((0:Base),1)=ziI φ x ![1,0]:=by
    simp [T,zDK,zdE]
  rw [hvel]
  rfl
end FS
end SR
end
section
open Set Filter Matrix
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma ZVd {φ:Base→ PT 3}
    (hφ:ContDiff ℝ ∞ φ) (a:zcI) {d:ℝ→ Base} (hd:ContDiff ℝ ∞ d)
    {B:Base→ Base→L[ℝ] zcI} (hB:ContDiff ℝ ∞ B)
    {V:Set Base} (hV:V ⊆ zm1 φ a):
    ContDiffOn ℝ ∞ (zHt φ a d B) V:=by
  have hu:=zBT hφ
  have hcross:ContDiff ℝ ∞ (fun x=>zdE φ x ⨯₃ a):=by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> dsimp [cross_apply] <;> fun_prop
  have hframe:ContDiff ℝ ∞ (fun x=>zfW (zdE φ x) a):=
    ((contDiff_const.smulRight hu).add contDiff_const).add (contDiff_const.smulRight hcross)
  have hc:ContDiffOn ℝ ∞ (zum φ a) V:=by
    intro x hx
    have hi:=(zrQ (zkL (hV hx))
      (zlp (hV hx))).contDiffAt_map_inverse.comp x hframe.contDiffAt
    exact (hi.clm_apply ((zwc hφ).clm_apply contDiff_const).contDiffAt).snd.contDiffWithinAt
  exact hframe.contDiffOn.clm_comp
    (((ZF8.comp (hd.comp (contDiff_apply ℝ ℝ 1))).contDiffOn).clm_comp
      (hB.contDiffOn.clm_comp (ZDX.comp_contDiffOn hc)))
lemma ZjR {φ:Base→ PT 3} (hφ:ContDiff ℝ ∞ φ)
    (a:zcI) {d:ℝ→ Base} (hd:ContDiff ℝ ∞ d)
    {V:Set Base} (hV:IsOpen V) (hVF:V ⊆ zm1 φ a)
    (hdn: ∀ x∈ V,d (x 1)≠ 0) {G:Base→ Base}
    (hG:EqOn G (zfb d (zdZ φ a)) V)
    (hfill:zms G V):
    ∃ (A:Base→ Base→L[ℝ] PT 3) (K:Set Base),
      ContDiff ℝ ∞ A∧IsCompact K∧K ⊆ V∧
      tsupport (A-fderiv ℝ φ) ⊆ K∧(∀ x∈ V,Function.Injective (A x)):=by
  obtain ⟨B,K,hB,hK,hKV,hBI,hBe⟩:=hfill
  let C:=zHt φ a d B
  have hC:ContDiffOn ℝ ∞ C V:=ZVd hφ a hd hB hVF
  have hCI: ∀ x∈ V,Function.Injective (C x):=by
    intro x hx
    exact ZVc (zkL (hVF hx))
      (zlp (hVF hx)) (hdn x hx) (hBI x hx)
  have hCe: ∀ x∈ V,x ∉ K→ C x=ziI φ x:=by
    intro x hx hxK
    have hb:B x=zlj (zfb d (zdZ φ a)) x:=by
      rw [hBe x hxK]
      unfold zlj
      rw [hG hx]
    change (zfW (zdE φ x) a).comp
      ((zst (d (x 1))).comp ((B x).comp (zsk (zum φ a x))))=_
    rw [hb]
    exact ZVb φ a d x (zkL (hVF hx))
      (zlp (hVF hx)) (hdn x hx)
  obtain ⟨D,hD,hDs,hDC,hDe⟩:=ZpH (zwc hφ)
    hV hC hK hKV hCe
  let E:=(EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
  let A:=fun x=>E.comp (D x)
  have hA:ContDiff ℝ ∞ A:=contDiff_const.clm_comp hD
  have hAe: ∀ x ∉ K,A x=fderiv ℝ φ x:=by
    intro x hx
    dsimp [A,E]
    rw [hDe x hx]
    ext v
    simp [ziI]
  refine ⟨A,K,hA,hK,hKV,?_,?_⟩
  · apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hxK
    exact hx (by simp only [Pi.sub_apply,hAe x hxK,sub_self])
  · intro x hx
    apply (EuclideanSpace.equiv (Fin 3) ℝ).symm.injective.comp
    rw [hDC hx]
    exact hCI x hx
end FS
end SR
end
section
open Set Filter Matrix Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
variable {f:M→ PT 3} {p q:M} {A:zkm f p q}
lemma zfQ.ZFB (S:zfQ A)
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f):
    ∃ (a:Fin 3→ ℝ) (δ:ℝ) (U:Set Base),0 < δ∧IsOpen U∧U ⊆ S.domain∧
      (∀ x∈ Icc (-δ) δ,∀ t∈ Icc (A.arc.start-δ) (A.arc.finish+δ),(![x,t]:Base)∈ U)∧
      ContDiffOn ℝ ∞ (zdZ S.model a) U∧
      (∀ x∈ U,zdZ S.model a x=0↔
        x= ![0,A.arc.start] ∨ x= ![0,A.arc.finish])∧
      Function.Bijective (fderiv ℝ (zdZ S.model a) (![0,A.arc.start]:Base))∧
      Function.Bijective (fderiv ℝ (zdZ S.model a) (![0,A.arc.finish]:Base))∧
      U ⊆ zm1 S.model a:=by
  classical
  obtain ⟨a,ha⟩:=zD8 S.zns S.zx8
  obtain ⟨V,hV,hVD,hVaxis,hVI⟩:=S.zOi hf
  let U:=V ∩ zm1 S.model a
  have hU:IsOpen U:=hV.inter (zMD S.model_smooth a)
  have hframe: ∀ t∈ Icc A.arc.start A.arc.finish,(![0,t]:Base)∈ zm1 S.model a:=by
    intro t ht
    change zdE S.model (![0,t]:Base) ⨯₃ a≠ 0
    rw [S.zPZ]
    exact zDM (S.zHu ht) (ha t)
  have hUaxis: ∀ t∈ Icc A.arc.start A.arc.finish,(![0,t]:Base)∈ U:=
    fun t ht=>⟨hVaxis t ht,hframe t ht⟩
  obtain ⟨δ,hδ,hrect⟩:=zrz A.arc.start_lt_finish.le hU hUaxis
  have hl:=hframe A.arc.start (left_mem_Icc.mpr A.arc.start_lt_finish.le)
  have hr:=hframe A.arc.finish (right_mem_Icc.mpr A.arc.start_lt_finish.le)
  refine ⟨a,δ,U,hδ,hU,inter_subset_left.trans hVD,hrect,?_,?_,?_,?_,inter_subset_right⟩
  · exact zMC S.model_smooth (fun _ hx=>zkL hx.2)
      (fun _ hx=>zlp hx.2)
  · intro x hx
    have hh:zdZ S.model a x≠ 0↔
        x≠ ![0,A.arc.start]∧x≠ ![0,A.arc.finish]:=
      (zE6 S.model a x (zkL hx.2)
        (zlp hx.2)).symm.trans (hVI x hx.1)
    simpa only [not_not,not_and_or] using not_congr hh
  · exact zE7 S.model_smooth a _
      (zkL hl) (zlp hl) S.left_vertical
      S.zDY.1
  · exact zE7 S.model_smooth a _
      (zkL hr) (zlp hr) S.right_vertical
      S.zDY.2
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
variable {f:M→ PT 3} {p q:M} {A:zkm f p q}
lemma zfQ.ZGD (S:zfQ A)
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f):
    ∃ (a:Fin 3→ ℝ) (d:ℝ→ Base) (r:ℝ) (O:Set Base),
      ContDiff ℝ ∞ d∧0 < r∧IsOpen O∧O ⊆ S.domain∧
      (∀ x∈ Icc (-r) r,∀ t∈ Icc (A.arc.start-r) (A.arc.finish+r),(![x,t]:Base)∈ O)∧
      ContDiffOn ℝ ∞ (zfb d (zdZ S.model a)) O∧
      (∀ t,zaJ t∈ O→
        zfb d (zdZ S.model a) (zaJ t)=
          ![(t-A.arc.start)*(t-A.arc.finish),0])∧
      (∀ x∈ O,zfb d (zdZ S.model a) x=0↔
        x=zaJ A.arc.start ∨ x=zaJ A.arc.finish)∧
      Function.Bijective (fderiv ℝ (zfb d (zdZ S.model a))
        (zaJ A.arc.start))∧
      Function.Bijective (fderiv ℝ (zfb d (zdZ S.model a))
        (zaJ A.arc.finish))∧
      (fderiv ℝ (zfb d (zdZ S.model a))
        (zaJ A.arc.start) (![1,0]:Base)) 1≠ 0∧
      (fderiv ℝ (zfb d (zdZ S.model a))
        (zaJ A.arc.finish) (![1,0]:Base)) 1≠ 0∧
      (∀ x∈ O,d (x 1)≠ 0)∧O ⊆ zm1 S.model a:=by
  obtain ⟨a,δ,U,hδ,hU,hUD,hrect,hN,hz,hDp,hDq,hUF⟩:=S.ZFB hf
  have haxis: ∀ t∈ Icc A.arc.start A.arc.finish,zaJ t∈ U:=by
    intro t ht
    rw [zdN]
    apply hrect 0 (by constructor <;> linarith) t
    constructor <;> linarith [ht.1,ht.2]
  obtain ⟨d,V,W,hd,hV,hVU,hW,hKW,hWa,hGV,hGa,hGz,hDpG,hDqG,hvp,hvq,hdn⟩:=
    ZGN hU hN A.arc.start_lt_finish haxis
      (by simpa only [zdN] using hz)
      (by simpa only [zdN] using hDp)
      (by simpa only [zdN] using hDq)
  let O:=V ∩ {x:Base | x 1∈ W}
  have hO:IsOpen O:=hV.inter (hW.preimage (continuous_apply 1))
  have hKO: ∀ t∈ Icc A.arc.start A.arc.finish,zaJ t∈ O:=by
    intro t ht
    refine ⟨hWa t (hKW ht),?_⟩
    simpa only [mem_ofPred_eq,zdN,Matrix.cons_val_one,Matrix.cons_val_zero] using hKW ht
  obtain ⟨r,hr,hrrect⟩:=zrz A.arc.start_lt_finish.le hO
    (by simpa only [zdN] using hKO)
  refine ⟨a,d,r,O,hd,hr,hO,inter_subset_left.trans (hVU.trans hUD),hrrect,
    hGV.mono inter_subset_left,?_,fun x hx=>hGz x hx.1,hDpG,hDqG,hvp,hvq,fun x hx=>hdn x hx.1,
    inter_subset_left.trans (hVU.trans hUF)⟩
  intro t ht
  apply hGa t
  simpa only [mem_ofPred_eq,zdN,Matrix.cons_val_one,Matrix.cons_val_zero] using ht.2
end FS
end SR
end
section
open Set Filter Metric
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
public def zFg (x:Base):Base→L[ℝ] zcI:=
  zhG 1 ((x 0)^2-1) (x 1)
public def zWK (χ:ℝ→ ℝ) (x:Base):Base→L[ℝ] zcI:=
  zhG 1 ((x 0)^2-1+2*χ (x 0)*χ (x 1)) (x 1)
lemma Zxw {χ:ℝ→ ℝ} (hχ:ContDiff ℝ ∞ χ):
    ContDiff ℝ ∞ (zWK χ):=by
  have hy:ContDiff ℝ ∞ (fun x:Base=>
      (![0,(x 0)^2-1+2*χ (x 0)*χ (x 1),x 1]:zcI)):=by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_const
    · exact (((contDiff_apply ℝ ℝ 0).pow 2).sub contDiff_const).add
        ((contDiff_const.mul (hχ.comp (contDiff_apply ℝ ℝ 0))).mul
          (hχ.comp (contDiff_apply ℝ ℝ 1)))
    · exact contDiff_apply ℝ ℝ 1
  exact contDiff_const.add (contDiff_const.smulRight hy)
lemma Zpg {R:ℝ} (hR:1 < R):
    ∃ (B:Base→ Base→L[ℝ] zcI) (K:Set Base),
      ContDiff ℝ ∞ B∧(∀ x,Function.Injective (B x))∧IsCompact K∧
      K ⊆ ball (0:Base) R∧ ∀ x ∉ K,B=ᶠ[𝓝 x] zFg:=by
  let u:ℝ:=(1+R)/2
  let v:ℝ:=(u+R)/2
  have hu:1 < u:=by dsimp [u]; linarith
  have huv:u < v:=by dsimp [u,v]; linarith
  have hvR:v < R:=by dsimp [u,v]; linarith
  have hv:0 < v:=by linarith
  obtain ⟨χ,hχ,_hχc,hχrange,hχsupp,hχone⟩:=zax.zky
    (isCompact_closedBall (0:ℝ) u) isOpen_ball (closedBall_subset_ball huv)
  have hχ0:χ 0=1:=hχone 0 (mem_closedBall_self (by linarith))
  let B:=zWK χ
  let K:=closedBall (0:Base) v
  have hz: ∀ x ∉ K,χ (x 0)*χ (x 1)=0:=by
    intro x hx
    by_contra hh
    obtain ⟨h0,h1⟩:=mul_ne_zero_iff.mp hh
    have hb0:=hχsupp (subset_tsupport χ h0)
    have hb1:=hχsupp (subset_tsupport χ h1)
    have hn:‖x‖ ≤ v:=by
      apply (pi_norm_le_iff_of_nonneg hv.le).mpr
      intro i
      fin_cases i
      · change ‖x 0‖ ≤ v
        have hb:‖x 0‖ < v:=by simpa only [mem_ball,dist_zero_right] using hb0
        exact hb.le
      · change ‖x 1‖ ≤ v
        have hb:‖x 1‖ < v:=by simpa only [mem_ball,dist_zero_right] using hb1
        exact hb.le
    exact hx (by simpa only [K,mem_closedBall,dist_zero_right] using hn)
  refine ⟨B,K,Zxw hχ,?_,isCompact_closedBall _ _,
    closedBall_subset_ball hvR,?_⟩
  · intro x
    apply zCE (by norm_num)
    by_cases hx1:x 1=0
    · left
      rw [hx1,hχ0,mul_one]
      have hp:0 < (x 0)^2-1+2*χ (x 0):=by
        by_cases hxu:x 0∈ closedBall (0:ℝ) u
        · rw [hχone _ hxu]
          nlinarith [sq_nonneg (x 0)]
        · have ha:u < |x 0| :=by
            simpa only [mem_closedBall,dist_zero_right,Real.norm_eq_abs,not_le] using hxu
          have hs:=(one_lt_sq_iff_one_lt_abs (x 0)).mpr (hu.trans ha)
          nlinarith [(hχrange (x 0)).1]
      exact hp.ne'
    · exact Or.inr hx1
  · intro x hx
    filter_upwards [(isClosed_closedBall.isOpen_compl).mem_nhds hx] with y hy
    have he:=hz y hy
    change zhG 1 ((y 0)^2-1+2*χ (y 0)*χ (y 1)) (y 1)=_
    have hzero:2*χ (y 0)*χ (y 1)=0:=by rw [mul_assoc,he,mul_zero]
    simp only [hzero,add_zero,zFg]
end FS
end SR
end
section
open Set Filter Metric
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
public def zl6 (c h k:ℝ) (x:Base):Base:= ![(x 1-c)/h,k*x 0]
public def zMY (c h k:ℝ) (y:Base):Base:= ![y 1/k,c+h*y 0]
lemma Zbs (c h k:ℝ):ContDiff ℝ ∞ (zl6 c h k):=by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [zl6] <;> fun_prop
lemma ZHD (c h k:ℝ):ContDiff ℝ ∞ (zMY c h k):=by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [zMY] <;> fun_prop
public def zAA (c h k:ℝ) (hh:h≠ 0) (hk:k≠ 0):Base ≃ₜ Base where
  toFun:=zl6 c h k
  invFun:=zMY c h k
  left_inv:=by
    intro x
    ext i
    fin_cases i
    · change (k*x 0)/k=x 0
      field_simp
    · change c+h*((x 1-c)/h)=x 1
      field_simp
      ring
  right_inv:=by
    intro x
    ext i
    fin_cases i
    · change (c+h*x 0-c)/h=x 0
      field_simp
      ring
    · change k*(x 1/k)=x 1
      field_simp
  continuous_toFun:=(Zbs c h k).continuous
  continuous_invFun:=(ZHD c h k).continuous
public def zqr (a b:ℝ):zcI→L[ℝ] zcI:=
  (ContinuousLinearMap.proj 0).smulRight (![1,0,0]:zcI)+
  (ContinuousLinearMap.proj 1).smulRight (![0,a,0]:zcI)+
  (ContinuousLinearMap.proj 2).smulRight (![0,0,b]:zcI)
lemma ZaT (a b:ℝ) (v:zcI):
    zqr a b v= ![v 0,a*v 1,b*v 2]:=by
  ext i
  fin_cases i <;> simp [zqr,mul_comm]
lemma ZF9 {a b:ℝ} (ha:a≠ 0) (hb:b≠ 0):
    Function.Injective (zqr a b):=by
  intro u v he
  rw [ZaT,ZaT] at he
  ext i
  fin_cases i
  · exact congrFun he 0
  · exact mul_left_cancel₀ ha (congrFun he 1)
  · exact mul_left_cancel₀ hb (congrFun he 2)
lemma ZaU (a b r y z:ℝ):
    (zqr a b).comp (zhG r y z)=zhG r (a*y) (b*z):=by
  ext v i
  fin_cases i <;> simp [zqr,zhG] <;> ring
lemma Zdv {Q:Base→ Base→L[ℝ] zcI}
    {B:Base→ Base→L[ℝ] zcI} (hB:ContDiff ℝ ∞ B)
    (hBI: ∀ x,Function.Injective (B x)) {K:Set Base} (hK:IsCompact K)
    (hBe: ∀ x ∉ K,B=ᶠ[𝓝 x] Q)
    (c h k a b:ℝ) (hh:h≠ 0) (hk:k≠ 0) (ha:a≠ 0) (hb:b≠ 0):
    ∃ A:Base→ Base→L[ℝ] zcI,
      ContDiff ℝ ∞ A∧(∀ x,Function.Injective (A x))∧
      IsCompact ((zAA c h k hh hk) ⁻¹' K)∧
      ∀ x ∉ (zAA c h k hh hk) ⁻¹' K,
        A x=(zqr a b).comp (Q (zl6 c h k x)):=by
  let e:=zAA c h k hh hk
  let A:=fun x=>(zqr a b).comp (B (e x))
  refine ⟨A,contDiff_const.clm_comp (hB.comp (Zbs c h k)),?_,?_,?_⟩
  · intro x
    exact (ZF9 ha hb).comp (hBI (e x))
  · exact e.isCompact_preimage.mpr hK
  · intro x hx
    have he:B (e x)=Q (e x):=(hBe (e x) hx).eq_of_nhds
    dsimp [A]
    rw [he]
    rfl
end FS
end SR
end
section
open Set Filter Metric
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma ZhM {c h:ℝ} (hh:0 < h) {U:Set Base} (hU:IsOpen U)
    (haxis: ∀ t∈ Icc (c-h) (c+h),zaJ t∈ U):
    ∃ R k:ℝ,1 < R∧0 < k∧
      (zl6 c h k) ⁻¹' ball (0:Base) R ⊆ U:=by
  obtain ⟨r,hr,hrect⟩:=zrz (show c-h≤ c+h by linarith) hU
    (by simpa only [zdN] using haxis)
  let R:=1+r/(2*h)
  let k:=2*R/r
  have hR:1 < R:=by
    have hp:0 < r/(2*h):=div_pos hr (mul_pos (by norm_num) hh)
    dsimp [R]
    linarith
  have hk:0 < k:=by dsimp [k]; positivity
  have hRh:R*h=h+r/2:=by dsimp [R]; field_simp
  have hkhalf:k*(r/2)=R:=by dsimp [k]; field_simp
  refine ⟨R,k,hR,hk,?_⟩
  intro x hx
  have hn:‖zl6 c h k x‖ < R:=by simpa only [mem_preimage,mem_ball,dist_zero_right] using hx
  have hu: |(x 1-c)/h| < R:=by
    exact (norm_le_pi_norm (zl6 c h k x) 0).trans_lt hn
  have hv: |k*x 0| < R:=by
    exact (norm_le_pi_norm (zl6 c h k x) 1).trans_lt hn
  have hxt: -r≤ x 0∧x 0≤ r:=by
    rw [abs_lt] at hv
    constructor <;> nlinarith
  have htt:c-h-r≤ x 1∧x 1≤ c+h+r:=by
    rw [abs_lt] at hu
    have hl: -R*h < x 1-c:=(lt_div_iff₀ hh).mp hu.1
    have hu':x 1-c < R*h:=(div_lt_iff₀ hh).mp hu.2
    constructor <;> linarith
  have he:(![x 0,x 1]:Base)=x:=by ext i; fin_cases i <;> rfl
  rw [←he]
  exact hrect (x 0) hxt (x 1) htt
end FS
end SR
end
section
open Set Filter Metric
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
public def zvL (c h s:ℝ) (x:Base):Base:=
  ![(x 1-c)^2-h^2,s*x 0]
public def zyH (c h k s:ℝ) (x:Base):Base:=
  ![(x 1-c)^2-h^2-(h*k*x 0)^2,s*((x 1-c)/h)*x 0]
public def zrm (c h k s v:ℝ) (x:Base):Base:=
  ![(x 1-c)^2-h^2-v*(h*k*x 0)^2,s*((x 1-c)/h)*x 0]
lemma Zmn (c h k s:ℝ):
    ContDiff ℝ ∞ (fun z:ℝ × Base=>zrm c h k s z.1 z.2):=by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> dsimp [zrm] <;> fun_prop
lemma Zmo {c h k s v:ℝ} (hh:0 < h) (hs:s≠ 0)
    (hv:0≤ v) (x:Base):
    zrm c h k s v x=0↔
      x=zaJ (c-h) ∨ x=zaJ (c+h):=by
  constructor
  · intro he
    have h0:(x 1-c)^2-h^2-v*(h*k*x 0)^2=0:=congrFun he 0
    have h1:s*((x 1-c)/h)*x 0=0:=congrFun he 1
    have hx0:x 0=0:=by
      by_contra hn
      have hc:x 1=c:=by
        have hc':=(mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hn)).resolve_left hs
        exact sub_eq_zero.mp ((div_eq_zero_iff).mp hc' |>.resolve_right hh.ne')
      rw [hc] at h0
      have:=mul_nonneg hv (sq_nonneg (h*k*x 0))
      nlinarith [sq_pos_of_pos hh]
    rw [hx0] at h0
    have hf:(x 1-(c-h))*(x 1-(c+h))=0:=by nlinarith [h0]
    rcases mul_eq_zero.mp hf with hl | hr
    · left
      ext i
      fin_cases i <;> simp [zdN,hx0,sub_eq_zero.mp hl]
    · right
      ext i
      fin_cases i <;> simp [zdN,hx0,sub_eq_zero.mp hr]
  · rintro (rfl | rfl) <;> ext i <;> fin_cases i <;>
      simp [zrm,zdN]
lemma Zms (c h k s:ℝ) (hh:h≠ 0) (hk:k≠ 0) (x:Base):
    (zqr (h^2) (s/k)).comp (zFg (zl6 c h k x))=
      zlj (zvL c h s) x:=by
  rw [zFg,ZaU]
  congr 1 <;> dsimp [zl6,zlj,zvL]
  · field_simp
  · field_simp
lemma Zmq (c h k s:ℝ) (hh:h≠ 0) (hk:k≠ 0) (x:Base):
    (zqr (h^2) (s/(2*k))).comp (zp5 (zl6 c h k x))=
      zlj (zyH c h k s) x:=by
  rw [zp5,ZaU]
  congr 1 <;> dsimp [zl6,zlj,zyH]
  · field_simp
    ring
  · field_simp
lemma Zmr {c h s:ℝ} (hh:0 < h) (hs:s≠ 0)
    {U:Set Base} (hU:IsOpen U)
    (haxis: ∀ t∈ Icc (c-h) (c+h),zaJ t∈ U):
    zms (zvL c h s) U:=by
  obtain ⟨R,k,hR,hk,hbox⟩:=ZhM hh hU haxis
  obtain ⟨B,K,hB,hBI,hK,hKR,hBe⟩:=Zpg hR
  obtain ⟨A,hA,hAI,hK',hAe⟩:=Zdv hB hBI hK hBe c h k (h^2) (s/k)
    hh.ne' hk.ne' (pow_ne_zero _ hh.ne') (div_ne_zero hs hk.ne')
  refine ⟨A,(zAA c h k hh.ne' hk.ne') ⁻¹' K,hA,hK',?_,fun x _=>hAI x,?_⟩
  · intro x hx
    exact hbox (hKR hx)
  · intro x hx
    rw [hAe x hx]
    exact Zms c h k s hh.ne' hk.ne' x
lemma Zmp {c h k s R:ℝ} (hh:0 < h) (hk:0 < k)
    (hs:s≠ 0) (hR:1 < R) {U:Set Base}
    (hbox:(zl6 c h k) ⁻¹' ball (0:Base) R ⊆ U):
    zms (zyH c h k s) U:=by
  obtain ⟨B,K,hB,hBI,hK,hKR,hBe⟩:=zSN hR
  obtain ⟨A,hA,hAI,hK',hAe⟩:=Zdv hB hBI hK hBe c h k (h^2) (s/(2*k))
    hh.ne' hk.ne' (pow_ne_zero _ hh.ne') (div_ne_zero hs (mul_ne_zero (by norm_num) hk.ne'))
  refine ⟨A,(zAA c h k hh.ne' hk.ne') ⁻¹' K,hA,hK',?_,fun x _=>hAI x,?_⟩
  · intro x hx
    exact hbox (hKR hx)
  · intro x hx
    rw [hAe x hx]
    exact Zmq c h k s hh.ne' hk.ne' x
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma zMw (a:ℝ):zhl a≠ 0:=by
  unfold zhl
  split <;> norm_num
lemma ZFC (a b:ℝ):
    zhl a=zhl b ∨ zhl b= -zhl a:=by
  unfold zhl
  split <;> split <;> norm_num
lemma ZQ7 {p q a b:ℝ} (hpq:p < q)
    {U:Set Base} (hU:IsOpen U)
    (haxis: ∀ t∈ Icc p q,zaJ t∈ U):
    zms (zmG (zju p q a b) p q) U:=by
  let c:=(p+q)/2
  let h:=(q-p)/2
  have hh:0 < h:=by dsimp [h]; linarith
  have hleft:c-h=p:=by dsimp [c,h]; ring
  have hright:c+h=q:=by dsimp [c,h]; ring
  have hax: ∀ t∈ Icc (c-h) (c+h),zaJ t∈ U:=by
    simpa only [hleft,hright] using haxis
  rcases ZFC a b with hsame | hopp
  · have hmodel:zmG (zju p q a b) p q=
        zvL c h (zhl a):=by
      funext x
      rw [zDR,Zu1 hpq.ne hsame]
      ext i
      fin_cases i
      · dsimp [zvL,c,h]
        ring
      · dsimp [zvL]
        ring
    rw [hmodel]
    exact Zmr hh (zMw a) hU hax
  · obtain ⟨R,k,hR,hk,hbox⟩:=ZhM hh hU hax
    let H:=zrm c h k (-zhl a)
    have h1:H 1=zyH c h k (-zhl a):=by
      funext x
      ext i
      fin_cases i <;> simp [H,zrm,zyH]
    have h0:H 0=zmG (zju p q a b) p q:=by
      funext x
      rw [zDR,ZuY hpq.ne hopp]
      ext i
      fin_cases i
      · dsimp [H,zrm,c,h]
        ring
      · dsimp [H,zrm,c,h]
        field_simp
        ring
    have hfill:zms (H 1) U:=by
      rw [h1]
      exact Zmp hh hk (neg_ne_zero.mpr (zMw a)) hR hbox
    have hz: ∀ s∈ Icc (0:ℝ) 1,∀ x∈ U,
        x ∉ ({zaJ p,zaJ q}:Set Base)→ H s x≠ 0:=by
      intro s hs x _ hx he
      have hr:=(Zmo hh
        (neg_ne_zero.mpr (zMw a)) hs.1 x).mp he
      rw [hleft,hright] at hr
      exact hx (by simpa only [mem_insert_iff,mem_singleton_iff] using hr)
    have hzU:({zaJ p,zaJ q}:Set Base) ⊆ U:=by
      intro x hx
      rcases hx with (rfl | rfl)
      · exact haxis p (left_mem_Icc.mpr hpq.le)
      · exact haxis q (right_mem_Icc.mpr hpq.le)
    have hres:=zOj (Zmn c h k (-zhl a))
      hU (isCompact_singleton.insert _) hzU hz hfill
    change zms (H 0) U at hres
    rwa [h0] at hres
end FS
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
lemma ZGI {G:Base→ Base} (hG:ContDiff ℝ ∞ G)
    {p q:ℝ} (hpq:p < q) {W:Set ℝ} (hW:IsOpen W) (hKW:Icc p q ⊆ W)
    (haxis: ∀ t∈ W,G (zaJ t)= ![(t-p)*(t-q),0])
    (hIp:Function.Bijective (fderiv ℝ G (zaJ p)))
    (hIq:Function.Bijective (fderiv ℝ G (zaJ q)))
    {U:Set Base} (hU:IsOpen U) (hAU: ∀ t∈ Icc p q,zaJ t∈ U):
    ∃ V:Set Base,IsOpen V∧V ⊆ U∧
      (∀ t∈ Icc p q,zaJ t∈ V)∧zms G V:=by
  let a:=fderiv ℝ G (zaJ p) (![1,0]:Base) 1
  let b:=fderiv ℝ G (zaJ q) (![1,0]:Base) 1
  let F:=zqt G p q
  let D:=zmG (zju p q a b) p q
  have hF:ContDiff ℝ ∞ F:=zFc hG p q
  have hD:ContDiff ℝ ∞ D:=Zuw (zV5 p q a b) p q
  have ha:a≠ 0:=zFe hG.contDiffAt hW
    (hKW (left_mem_Icc.mpr hpq.le)) haxis hIp
  have hb:b≠ 0:=zFe hG.contDiffAt hW
    (hKW (right_mem_Icc.mpr hpq.le)) haxis hIq
  have hprod: ∀ t,0 < (fderiv ℝ G (zaJ t) (![1,0]:Base) 1)*
      zju p q a b t→
      0 < (fderiv ℝ F (zaJ t) (![1,0]:Base) 1)*
        (fderiv ℝ D (zaJ t) (![1,0]:Base) 1):=by
    intro t ht
    dsimp [F,D]
    rw [Za4 hG,Zuv
      (zV5 p q a b)]
    simpa [zE9,zpw] using ht
  obtain ⟨r₁,O₁,hr₁,hO₁,hrect₁,hz₁⟩:=ZDg hG hpq hW hKW haxis hIp hIq
  obtain ⟨r₂,O₂,hr₂,hO₂,hrect₂,hz₂⟩:=ZJA hF hD hpq
    isOpen_univ (subset_univ _) (fun t _=>Za3 G p q t)
    (fun t _=>Zuu _ p q t)
    (hprod p (ZuX hpq.ne ha))
    (hprod q (Zu0 hpq.ne hb))
  let V:=U ∩ O₁ ∩ O₂
  have hV:IsOpen V:=(hU.inter hO₁).inter hO₂
  have hAV: ∀ t∈ Icc p q,zaJ t∈ V:=by
    intro t ht
    refine ⟨⟨hAU t ht,?_⟩,?_⟩ <;> rw [zdN]
    · exact hrect₁ 0 ⟨by linarith,by linarith⟩ t ⟨by linarith [ht.1],by linarith [ht.2]⟩
    · exact hrect₂ 0 ⟨by linarith,by linarith⟩ t ⟨by linarith [ht.1],by linarith [ht.2]⟩
  let Z:Set Base:={zaJ p,zaJ q}
  have hZ:IsCompact Z:=isCompact_singleton.insert _
  have hZV:Z ⊆ V:=by
    rintro x (rfl | rfl)
    · exact hAV p (left_mem_Icc.mpr hpq.le)
    · exact hAV q (right_mem_Icc.mpr hpq.le)
  have hDF:zms D V:=ZQ7 hpq hV hAV
  have hP1:zod F D 1=D:=by
    funext x
    simp [zod]
  have hP0:zod F D 0=F:=by
    funext x
    simp [zod]
  have hL1:zmU G p q 1=F:=by
    funext x
    simp [zmU,F]
  have hL0:zmU G p q 0=G:=by
    funext x
    simp [zmU]
  have hFfill:zms F V:=by
    have h:=zOj (ZcB hF hD) hV hZ hZV
      (fun s hs x hx hnot he=>hnot (by
        have hz:=(hz₂ s hs x hx.2).mp he
        simpa only [Z,mem_insert_iff,mem_singleton_iff] using hz))
      (by rw [hP1]; exact hDF)
    rwa [hP0] at h
  have hGfill:zms G V:=by
    have h:=zOj (zZC hG p q) hV hZ hZV
      (fun s hs x hx hnot he=>hnot (by
        have hz:=(hz₁ s hs x hx.1.2).mp he
        simpa only [Z,mem_insert_iff,mem_singleton_iff] using hz))
      (by rw [hL1]; exact hFfill)
    rwa [hL0] at h
  exact ⟨V,hV,fun _ hx=>hx.1.1,hAV,hGfill⟩
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
variable {f:M→ PT 3} {p q:M} {A:zkm f p q}
lemma zfQ.Zzk (S:zfQ A)
    (hf:ContMDiff pM 𝓘(ℝ,PT 3) ∞ f):
    ∃ (V:Set Base) (B:Base→ Base→L[ℝ] PT 3) (K:Set Base),
      IsOpen V∧V ⊆ S.domain∧
      (∀ t∈ Icc A.arc.start A.arc.finish,zaJ t∈ V)∧
      ContDiff ℝ ∞ B∧IsCompact K∧K ⊆ V∧tsupport (B-fderiv ℝ S.model) ⊆ K∧
      (∀ x∈ V,Function.Injective (B x))∧
      ∀ x∈ V,Function.Injective (fderiv ℝ S.model x)↔
        x≠ zaJ A.arc.start∧x≠ zaJ A.arc.finish:=by
  obtain ⟨a,d,r,O,hd,hr,hO,hOD,hrect,hN,haxis,hzeros,hIp,hIq,_hvp,_hvq,hdn,hOF⟩:=
    S.ZGD hf
  let N:=zfb d (zdZ S.model a)
  have hAO: ∀ t∈ Icc A.arc.start A.arc.finish,zaJ t∈ O:=by
    intro t ht
    rw [zdN]
    exact hrect 0 ⟨by linarith,by linarith⟩ t ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hK:IsCompact (zaJ '' Icc A.arc.start A.arc.finish):=
    isCompact_Icc.image zaJ.continuous
  obtain ⟨W,hW,hKW,hWO,G,hG,hGW⟩:=zax.zfT hK hO
    (by rintro x ⟨t,ht,rfl⟩; exact hAO t ht) hN
  have hAW: ∀ t∈ Icc A.arc.start A.arc.finish,zaJ t∈ W:=
    fun t ht=>hKW ⟨t,ht,rfl⟩
  have hDG: ∀ x∈ W,fderiv ℝ G x=fderiv ℝ N x:=
    fun x hx=>(hGW.eventuallyEq_of_mem (hW.mem_nhds hx)).fderiv_eq
  have hIpG:Function.Bijective (fderiv ℝ G (zaJ A.arc.start)):=by
    rw [hDG _ (hAW _ (left_mem_Icc.mpr A.arc.start_lt_finish.le))]
    exact hIp
  have hIqG:Function.Bijective (fderiv ℝ G (zaJ A.arc.finish)):=by
    rw [hDG _ (hAW _ (right_mem_Icc.mpr A.arc.start_lt_finish.le))]
    exact hIq
  obtain ⟨V,hV,hVW,hAV,hfill⟩:=ZGI hG A.arc.start_lt_finish
    (hW.preimage zaJ.continuous) hAW
    (fun t ht=>(hGW ht).trans (haxis t (hWO ht))) hIpG hIqG hW hAW
  have hVO:V ⊆ O:=hVW.trans hWO
  obtain ⟨B,K,hB,hK,hKV,hBs,hBI⟩:=ZjR S.model_smooth a hd hV
    (hVO.trans hOF) (fun x hx=>hdn x (hVO hx)) (hGW.mono hVW) hfill
  refine ⟨V,B,K,hV,hVO.trans hOD,hAV,hB,hK,hKV,hBs,hBI,?_⟩
  intro x hx
  have hF:=hOF (hVO hx)
  have hbase:=zE6 S.model a x (zkL hF)
    (zlp hF)
  have he:N x=0↔zdZ S.model a x=0:=by
    change (zhm (d (x 1))).inverse (zdZ S.model a x)=0↔_
    constructor
    · intro he
      exact (zsI (hdn x (hVO hx))).inverse.injective
        (he.trans (map_zero _).symm)
    · intro he
      rw [he,map_zero]
  exact hbase.trans ((not_congr he).symm.trans ((not_congr (hzeros x (hVO hx))).trans not_or))
end FS
end SR
end
end OAI

section
namespace OAI.SR.FS
open Set Filter Manifold
open scoped ContDiff Topology
open JP (Base)
lemma prove_R3Prop_Strip : R3Prop_Strip := by
  intro M _ _ _ _ _ f p q hf A
  exact Zwb hf A
end OAI.SR.FS
end

section
namespace OAI.SR.FS
open Set Filter Manifold
open scoped ContDiff Topology
open JP (Base)
lemma prove_R3Prop_FormalPair : R3Prop_FormalPair := by
  intro M _ _ _ f p q A S hf
  exact zfQ.Zzk S hf
end OAI.SR.FS
end

end

theorem OMA.solution : OMA.R_mo_78026_R3_H1_R1.H3 :=
  ⟨OAI.SR.FS.prove_R3Prop_Strip,
   OAI.SR.FS.prove_R3Prop_FormalPair⟩
