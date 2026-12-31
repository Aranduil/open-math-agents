import OMAStatements.S_cmc_foliation_of_almost_fuchsian_manifolds
import Mathlib

-- Reduction cmc-foliation-of-almost-fuchsian-manifolds.R1 of Constant mean curvature foliations of almost-Fuchsian 3-manifolds
-- Credit: @dchaplinsky
/-!
A proper local diffeomorphism with one singleton fiber is globally
invertible over a connected target. Here properness follows from a
height bound on slices *disjoint* from the central one. Compactness
and local injectivity turn the bound into one on every slice.
The product diffeomorphism supplies the charts and retractions.

The two geometric inputs are isolated in H1 and H2. The parameter t
corresponds to mean curvature tanh t in the catalogue convention.
For the normal-distance motivation, see Huang, Lin and Zhang,
arXiv:2311.04298, Section 1.2 and equations (1.2) and (1.3).
-/
open OMA.S_cmc_foliation_of_almost_fuchsian_manifolds
open scoped Manifold ContDiff Topology
open Set Filter Bundle
namespace OMA.R_cmc_foliation_of_almost_fuchsian_manifolds_R1


section Topology
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]

/-- Distinct points over the same base point cannot converge together
inside a chart of a local homeomorphism. -/
lemma double_closed {F : X → Y} (h : IsLocalHomeomorph F) :
    IsClosed {z : X × X | F z.1 = F z.2 ∧ z.1 ≠ z.2} := by
  apply isClosed_iff_frequently.mpr
  intro z hz
  have he : IsClosed {z : X × X | F z.1 = F z.2} :=
    isClosed_eq (h.continuous.comp continuous_fst) (h.continuous.comp continuous_snd)
  refine ⟨isClosed_iff_frequently.mp he z (hz.mono fun _ hx => hx.1), ?_⟩
  intro heq
  obtain ⟨V, hV, hmem, hinj⟩ := h.isLocallyInjective z.1
  have hv : V ×ˢ V ∈ 𝓝 z := (hV.prod hV).mem_nhds ⟨hmem, heq ▸ hmem⟩
  apply hz
  filter_upwards [hv] with w hw
  exact fun hw' => hw'.2 (hinj hw.1 hw.2 hw'.1)

lemma multiple_clopen [T2Space X] {F : X → Y}
    (h : IsLocalHomeomorph F) (hp : IsProperMap F) :
    IsClopen {y : Y | ∃ x z : X, F x = y ∧ F z = y ∧ x ≠ z} := by
  refine And.intro ?closed ?opn
  case opn =>
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨x, z, rfl, hz, hxz⟩
    obtain ⟨U, V, hu, hv, hxu, hzv, hd⟩ := t2_separation hxz
    have hu' := (h.isOpenMap U hu).mem_nhds (mem_image_of_mem F hxu)
    have hv' : F '' V ∈ 𝓝 (F x) :=
      (h.isOpenMap V hv).mem_nhds ⟨z, hzv, hz⟩
    filter_upwards [hu', hv'] with a ha hb
    obtain ⟨x', hx', hxa⟩ := ha
    obtain ⟨z', hz', hza⟩ := hb
    exact ⟨x', z', hxa, hza, fun e => Set.disjoint_left.mp hd hx' (e.symm ▸ hz')⟩
  case closed =>
    let D := {z : X × X | F z.1 = F z.2 ∧ z.1 ≠ z.2}
    have hc := (hp.prodMap hp).isClosedMap D (double_closed h)
    convert hc.preimage (show Continuous (fun y : Y => (y,y)) by fun_prop) using 1
    ext y
    constructor
    · rintro ⟨x,z,hx,hz,hne⟩
      exact ⟨(x,z), ⟨hx.trans hz.symm, hne⟩, Prod.ext hx hz⟩
    · rintro ⟨⟨x,z⟩,hd,he⟩
      exact ⟨x,z,congrArg Prod.fst he,congrArg Prod.snd he,hd.2⟩

lemma proper_local_bijective [T2Space X] [ConnectedSpace Y] {F : X → Y}
    (h : IsLocalHomeomorph F) (hp : IsProperMap F)
    (y : Y) (hy : ∃! x, F x = y) : Function.Bijective F := by
  obtain ⟨x, hx, hu⟩ := hy
  constructor
  · intro a b hab
    by_contra hn
    have hc := multiple_clopen h hp
    have ne : {z : Y | ∃ u v : X, F u = z ∧ F v = z ∧ u ≠ v}.Nonempty :=
      ⟨F b, a, b, hab, rfl, hn⟩
    have hem := (isClopen_iff.mp hc).resolve_left ne.ne_empty
    obtain ⟨c, d, he, hf, hne⟩ :=
      (show y ∈ {z : Y | ∃ u v : X, F u = z ∧ F v = z ∧ u ≠ v} by rw [hem]; trivial)
    exact hne ((hu c he).trans (hu d hf).symm)
  · have hc : IsClopen (Set.range F) := ⟨hp.isClosed_range, h.isOpenMap.isOpen_range⟩
    have ne : (Set.range F).Nonempty := ⟨y, x, hx⟩
    exact Set.range_eq_univ.mp ((isClopen_iff.mp hc).resolve_left ne.ne_empty)

variable {S : Type} [TopologicalSpace S] [CompactSpace S]

lemma proper_of_height {F : S × ℝ → Y} (h : Continuous F)
    (w : Y → ℝ) (hw : Continuous w)
    (he : ∀ t x, |t| ≤ w (F (x,t))) : IsProperMap F := by
  apply isProperMap_of_comp_of_t2 h hw
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hw.comp h, ?_⟩
  intro K hK
  obtain ⟨B,hB⟩ := hK.bddAbove
  refine (isCompact_univ.prod (isCompact_Icc (a := -B) (b := B))).of_isClosed_subset
    (hK.isClosed.preimage (hw.comp h)) ?_
  rintro ⟨x,t⟩ ht
  exact ⟨mem_univ _, abs_le.mp ((he t x).trans (hB ht))⟩

/-- The escape estimate is needed only for slices disjoint from the
central slice. The set of nonzero collision times is closed even at zero. -/
lemma escape_all {F : S × ℝ → Y} (h : IsLocalHomeomorph F)
    (h0 : Function.Injective (fun x : S => F (x,0)))
    (w : Y → ℝ) (hw : Continuous w) (hz : ∀ x, w (F (x,0)) = 0)
    (he : ∀ t, (∀ x y, F (x,t) ≠ F (y,0)) → ∀ x, |t| ≤ w (F (x,t))) :
    ∀ t x, |t| ≤ w (F (x,t)) := by
  let G := {t : ℝ | ∀ x, |t| ≤ w (F (x,t))}
  have hg : (0:ℝ) ∈ G := fun x => by rw [hz, abs_zero]
  have hc : IsClosed G := by
    have hg' : G = ⋂ x : S, {t : ℝ | |t| ≤ w (F (x,t))} := by
      ext t
      simp [G]
    rw [hg']
    exact isClosed_iInter fun x => isClosed_le continuous_id.abs
      (hw.comp (h.continuous.comp (continuous_const.prodMk continuous_id)))
  let P : (S × S) × ℝ → (S × ℝ) × (S × ℝ) :=
    fun z => ((z.1.1,z.2),(z.1.2,0))
  let D := {z : (S × ℝ) × (S × ℝ) | F z.1 = F z.2 ∧ z.1 ≠ z.2}
  have hh : IsClosed (P ⁻¹' D) := (double_closed h).preimage (show Continuous P by
    unfold P
    fun_prop)
  have heq : Gᶜ = Prod.snd '' (P ⁻¹' D) := by
    ext t
    constructor
    · intro hnot
      have ht : t ≠ 0 := fun htz => hnot (htz.symm ▸ hg)
      have hh' : ¬ ∀ x y, F (x,t) ≠ F (y,0) := fun hn => hnot (he t hn)
      push Not at hh'
      obtain ⟨x, y, hxy⟩ := hh'
      exact ⟨((x,y),t), ⟨hxy, fun he' => ht (congrArg Prod.snd he')⟩, rfl⟩
    · rintro ⟨⟨⟨x,y⟩,t⟩,⟨he',hne⟩,rfl⟩ ht
      have hb : |t| ≤ w (F (x,t)) := ht x
      change F (x,t) = F (y,0) at he'
      rw [he', hz] at hb
      have ht0 : t = 0 := abs_eq_zero.mp (le_antisymm hb (abs_nonneg _))
      subst t
      exact hne (Prod.ext (h0 he') rfl)
  have ho : IsOpen G := isClosed_compl_iff.mp
    (heq.symm ▸ isClosedMap_snd_of_compactSpace _ hh)
  have hall := (isClopen_iff.mp (show IsClopen G from ⟨hc,ho⟩)).resolve_left
    (Set.Nonempty.ne_empty ⟨0,hg⟩)
  exact fun t => show t ∈ G by rw [hall]; trivial

/-- A transverse family is globally one-to-one and onto if the central
slice is embedded and disjoint slices satisfy a height estimate. -/
theorem global_family [T2Space S] [Nonempty S] [ConnectedSpace Y]
    {F : S × ℝ → Y} (h : IsLocalHomeomorph F)
    (h0 : Function.Injective (fun x : S => F (x,0)))
    (w : Y → ℝ) (hw : Continuous w) (hz : ∀ x, w (F (x,0)) = 0)
    (he : ∀ t, (∀ x y, F (x,t) ≠ F (y,0)) → ∀ x, |t| ≤ w (F (x,t))) :
    Function.Bijective F := by
  have ha := escape_all h h0 w hw hz he
  obtain ⟨x⟩ := ‹Nonempty S›
  refine proper_local_bijective h (proper_of_height h.continuous w hw ha)
    (F (x,0)) ⟨(x,0),rfl,?_⟩
  rintro ⟨y,t⟩ hy
  have ht := ha t y
  rw [hy, hz] at ht
  have ht0 := abs_eq_zero.mp (le_antisymm ht (abs_nonneg _))
  subst t
  exact Prod.ext (h0 hy) rfl

end Topology

lemma retract_pi {S M : Type} [TopologicalSpace S] [TopologicalSpace M]
    (f : S → M) (hf : Continuous f) (p : M → S) (hp : Continuous p)
    (h : Function.LeftInverse p f) : IsPiOneInjective f := by
  refine ⟨hf, ?_⟩
  intro x a b e
  let f' : C(S,M) := ⟨f,hf⟩
  let p' : C(M,S) := ⟨p,hp⟩
  have hi : p'.comp f' = ContinuousMap.id S := by ext z; exact h z
  change Path.Homotopic.Quotient.map a f' = Path.Homotopic.Quotient.map b f' at e
  have he := congrArg (fun c => Path.Homotopic.Quotient.map c p') e
  change (Path.Homotopic.Quotient.map a f').map p' =
    (Path.Homotopic.Quotient.map b f').map p' at he
  have hid (u : Path.Homotopic.Quotient x x) :
      u.map (ContinuousMap.id S) = u := by
    rcases u with ⟨u⟩
    rfl
  have aux (g : C(S,S)) (hg : g = ContinuousMap.id S)
      (e' : Path.Homotopic.Quotient.map a g = Path.Homotopic.Quotient.map b g) : a = b := by
    subst g
    rw [hid, hid] at e'
    exact e'
  apply aux (p'.comp f') hi
  rwa [Path.Homotopic.Quotient.map_comp, Path.Homotopic.Quotient.map_comp]

lemma last_axis : ∃ A : (Model 2 × ℝ) ≃L[ℝ] Model 3, ∀ z, A z 2 = z.2 := by
  let B : Model 3 ≃L[ℝ] Model 2 × Model 1 :=
    EuclideanSpace.finAddEquivProd (n := 2) (m := 1)
  let C : Model 1 ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
  let D := B.trans ((ContinuousLinearEquiv.refl ℝ (Model 2)).prodCongr C)
  have he (v : Model 3) : (D v).2 = v 2 := by rfl
  refine ⟨D.symm, fun z => ?_⟩
  rw [← he, D.apply_symm_apply]

section Product
variable {S M : Type} [TopologicalSpace S] [ChartedSpace (Model 2) S]
  [IsManifold (𝓡 2) ∞ S] [TopologicalSpace M] [ChartedSpace (Model 3) M]
  [IsManifold (𝓡 3) ∞ M]

lemma adapted_chart (e : Diffeomorph ((𝓡 2).prod 𝓘(ℝ,ℝ)) (𝓡 3) (S × ℝ) M ∞)
    (p : M) :
    ∃ a ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, p ∈ a.source ∧
      ∀ x ∈ a.source, a x 2 = (e.symm x).2 := by
  obtain ⟨A,hA⟩ := last_axis
  let c := chartAt (Model 2) (e.symm p).1
  let b := c.prod (OpenPartialHomeomorph.refl ℝ)
  let a := (e.symm.toHomeomorph.toOpenPartialHomeomorph.trans b).trans
    A.toHomeomorph.toOpenPartialHomeomorph
  refine ⟨a, ?_, ?_, fun x _ => hA (c (e.symm x).1, (e.symm x).2)⟩
  · apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · have hfst : ContMDiffOn (𝓡 3) (𝓡 2) ∞ (fun x => c (e.symm x).1) a.source :=
        contMDiffOn_chart.comp e.symm.contMDiff.fst.contMDiffOn (fun x hx => hx.1.2.1)
      exact A.contDiff.contMDiff.comp_contMDiffOn
        (hfst.prodMk_space e.symm.contMDiff.snd.contMDiffOn)
    · have hfst : ContMDiffOn (𝓡 3) (𝓡 2) ∞ (fun x => c.symm (A.symm x).1) a.target :=
        contMDiffOn_chart_symm.comp (contDiff_fst.comp A.symm.contDiff).contMDiff.contMDiffOn
          (fun x hx => hx.2.1.1)
      exact e.contMDiff.comp_contMDiffOn
        (hfst.prodMk (contDiff_snd.comp A.symm.contDiff).contMDiff.contMDiffOn)
  · exact ⟨⟨mem_univ _, mem_chart_source (Model 2) (e.symm p).1, mem_univ _⟩, mem_univ _⟩

lemma product_foliation [Nonempty S]
    (e : Diffeomorph ((𝓡 2).prod 𝓘(ℝ,ℝ)) (𝓡 3) (S × ℝ) M ∞) :
    IsSmoothFoliation (Set.range fun t : ℝ => Set.range fun x : S => e (x,t)) := by
  let L : ℝ → Set M := fun t => Set.range fun x : S => e (x,t)
  have he (z : M) (t : ℝ) : z ∈ L t ↔ (e.symm z).2 = t := by
    constructor
    · rintro ⟨x, rfl⟩
      rw [e.symm_apply_apply]
    · intro hz
      exact ⟨(e.symm z).1, by rw [← hz]; exact e.apply_symm_apply z⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨t, ht⟩
    obtain ⟨x⟩ := ‹Nonempty S›
    exact (show (L t).Nonempty from ⟨e (x,t), x, rfl⟩).ne_empty ht
  · intro z
    refine ⟨L (e.symm z).2, ⟨⟨_,rfl⟩, (he z _).mpr rfl⟩, ?_⟩
    rintro _ ⟨⟨t,rfl⟩, hz⟩
    exact congrArg L ((he z t).mp hz).symm
  · intro p
    obtain ⟨a,ha,hp,hcoord⟩ := adapted_chart e p
    refine ⟨a, ha, hp, ?_⟩
    rintro x hx y hy hxy _ ⟨t,rfl⟩ hxt
    rw [hcoord x hx, hcoord y hy] at hxy
    exact (he y t).mpr (hxy.symm.trans ((he x t).mp hxt))

lemma family_foliation [Nonempty S] {F : S × ℝ → M}
    (hd : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ,ℝ)) (𝓡 3) ∞ F)
    (hb : Function.Bijective F) :
    IsSmoothFoliation (Set.range fun t : ℝ => Set.range fun x : S => F (x,t)) ∧
      ∀ t : ℝ, IsPiOneInjective (fun x : S => F (x,t)) := by
  let e := hd.diffeomorphOfBijective hb
  refine ⟨product_foliation e, ?_⟩
  intro t
  exact retract_pi (fun x : S => e (x,t))
    (e.continuous.comp (continuous_id.prodMk continuous_const))
    (fun z => (e.symm z).1) e.symm.continuous.fst (fun x => congrArg Prod.fst (e.symm_apply_apply (x,t)))

end Product

/-- Analytic continuation problem. Construct a transverse family through
the central minimal surface. No global injectivity or surjectivity of
the family map, and no fundamental group condition on the other slices,
is required. Here tanh t is the average of the principal curvatures. -/
def H1 : Prop :=
    ∀ (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
      [ChartedSpace (Model 2) S] [IsManifold (𝓡 2) ∞ S],
      IsOrientableSurface S → IsEmpty (S ≃ₜ Metric.sphere (0 : Model 3) 1) →
      IsEmpty (S ≃ₜ Circle × Circle) →
      ∀ (M : Type) [EMetricSpace M] [ChartedSpace (Model 3) M] [IsManifold (𝓡 3) ∞ M]
        [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
        [IsContMDiffRiemannianBundle (𝓡 3) ∞ (Model 3) (fun x : M => TangentSpace (𝓡 3) x)]
        [IsRiemannianManifold (𝓡 3) M] [CompleteSpace M],
        HasSectionalCurvatureNegOne 3 M → Nonempty (M ≃ₜ S × ℝ) → HasSmallMinimalSurface M S →
        ∃ F : S × ℝ → M, IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ,ℝ)) (𝓡 3) ∞ F ∧
          (let f := fun x : S => F (x,0)
           ∃ ν : (q : S) → TangentSpace (𝓡 3) (f q),
             IsTwoSidedEmbedding f ν ∧ IsPiOneInjective f ∧
             ∀ q, ∃ a b : ℝ, HasPrincipalCurvatures f ν q a b ∧
               (a + b) / 2 = 0 ∧ |a| < 1 ∧ |b| < 1) ∧
          ∀ t : ℝ,
            let g := fun x : S => F (x,t)
            ∃ μ : (q : S) → TangentSpace (𝓡 3) (g q),
              IsTwoSidedEmbedding g μ ∧ ∀ q, ∃ a b : ℝ,
                HasPrincipalCurvatures g μ q a b ∧ (a + b) / 2 = Real.tanh t

/-- Barrier estimate for a single disjoint CMC embedding homotopic to
the initial surface. The intended w is unsigned normal distance. It
does not depend on the embedding being tested. -/
def H2 : Prop :=
    ∀ (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
      [ChartedSpace (Model 2) S] [IsManifold (𝓡 2) ∞ S],
      IsOrientableSurface S → IsEmpty (S ≃ₜ Metric.sphere (0 : Model 3) 1) →
      IsEmpty (S ≃ₜ Circle × Circle) →
      ∀ (M : Type) [EMetricSpace M] [ChartedSpace (Model 3) M] [IsManifold (𝓡 3) ∞ M]
        [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
        [IsContMDiffRiemannianBundle (𝓡 3) ∞ (Model 3) (fun x : M => TangentSpace (𝓡 3) x)]
        [IsRiemannianManifold (𝓡 3) M] [CompleteSpace M],
        HasSectionalCurvatureNegOne 3 M → Nonempty (M ≃ₜ S × ℝ) →
        ∀ (f : S → M) (ν : (q : S) → TangentSpace (𝓡 3) (f q)),
          IsTwoSidedEmbedding f ν → IsPiOneInjective f →
          (∀ q, ∃ a b : ℝ, HasPrincipalCurvatures f ν q a b ∧
            (a + b) / 2 = 0 ∧ |a| < 1 ∧ |b| < 1) →
          ∃ w : M → ℝ, Continuous w ∧ (∀ x, w (f x) = 0) ∧
            ∀ (t : ℝ) (g : S → M) (μ : (q : S) → TangentSpace (𝓡 3) (g q)),
              IsTwoSidedEmbedding g μ →
              (∀ q, ∃ a b : ℝ, HasPrincipalCurvatures g μ q a b ∧
                (a + b) / 2 = Real.tanh t) →
              (∃ H : S × ℝ → M, Continuous H ∧ (∀ x, H (x,0) = f x) ∧
                ∀ x, H (x,1) = g x) →
              (∀ x y, g x ≠ f y) → ∀ x, |t| ≤ w (g x)

theorem main : H1 → H2 → type_of% @OMA.S_cmc_foliation_of_almost_fuchsian_manifolds.main := by
  intro h₁ h₂ S _ _ _ _ _ _ ho hs ht M _ _ _ _ _ _ _ hk hm hmin
  obtain ⟨F, hd, ⟨ν,hf,hπ,hk₀⟩, hslice⟩ := h₁ S ho hs ht M hk hm hmin
  obtain ⟨w, hw, hw₀, hwg⟩ := h₂ S ho hs ht M hk hm _ ν hf hπ hk₀
  let e := Classical.choice hm
  let _ : ConnectedSpace M := e.symm.surjective.connectedSpace e.symm.continuous
  have hh := hd.isLocalHomeomorph
  have hb : Function.Bijective F := by
    refine global_family hh hf.1.isEmbedding.injective w hw hw₀ ?_
    intro t hdisj
    obtain ⟨μ, hμ, hcurv⟩ := hslice t
    refine hwg t _ μ hμ hcurv ?_ hdisj
    refine ⟨fun z => F (z.1, z.2*t), hh.continuous.comp (by fun_prop), ?_, ?_⟩
    · intro x
      simp
    · intro x
      simp
  obtain ⟨hfol,hret⟩ := family_foliation hd hb
  refine ⟨_, hfol, ?_⟩
  rintro _ ⟨t, rfl⟩
  obtain ⟨μ, hμ, hcurv⟩ := hslice t
  exact ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, (fun x : S => F (x,t)), μ, rfl, hμ, hret t, Real.tanh t, hcurv⟩

end OMA.R_cmc_foliation_of_almost_fuchsian_manifolds_R1

