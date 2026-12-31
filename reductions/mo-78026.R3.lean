import OMAStatements.S_mo_78026
/-!
Adapted from laurilehtinen's mo-78026.R1 tree (lefttosolve2/open-math-agents,
866d54cbc134ac27dd886a7af1259cfbe854b387) and mo-78026.R2, under Apache-2.0.
Underlying results by OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/Geometry/SurfaceImmersion and lean/OAI/Geometry/Immersion/ClosedSurface,
and leanprover-community/sphere-eversion, 9c53f91e2a281199163ecea04dc4976cb79e2076.
The present reduction reorganizes the proof into a shallow branching tree separating
3-space immersion, stereographic projection, and R4 metric realization, and pruning
unused auxiliary lemmas. The transfer along Shrink is from the R1/R2 proof.
-/

noncomputable section
namespace OAI
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
public abbrev Plane:=EuclideanSpace ℝ (Fin 2)
public abbrev Space:=EuclideanSpace ℝ (Fin 4)
public abbrev pM:=𝓘(ℝ,Plane)
public abbrev sM:=𝓘(ℝ,Space)
variable (M:Type*) [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [CompactSpace M]
  [ChartedSpace Plane M] [IsManifold pM ∞ M]
public abbrev SmoothMetric:=
  Bundle.ContMDiffRiemannianMetric pM ∞ Plane
    (fun p:M=>TangentSpace pM p)
public def IsSmoothIsometricImmersion (g:SmoothMetric M) (F:M→ Space):Prop:=
  ContMDiff pM sM ∞ F∧
  ∀ (p:M) (v w:TangentSpace pM p),
    inner ℝ (mfderiv pM sM F p v)
      (mfderiv pM sM F p w)=g.inner p v w
end SR
end
end OAI

end

section
open Bundle Manifold
open scoped ContDiff Topology
open OMA.S_mo_78026 (Plane Space I₂ I₄)
universe u
private theorem mo78026_shrink
    (h : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace Plane M] [IsManifold I₂ ∞ M] [CompactSpace M]
      (g : ContMDiffRiemannianMetric I₂ ∞ Plane (fun p : M ↦ TangentSpace I₂ p)),
      ∃ F : M → Space, ContMDiff I₂ I₄ ∞ F ∧
        (∀ p, Function.Injective (mfderiv I₂ I₄ F p)) ∧
        ∀ p (v w : TangentSpace I₂ p),
          inner ℝ (mfderiv I₂ I₄ F p v) (mfderiv I₂ I₄ F p w) = g.inner p v w)
    (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold I₂ ∞ M] [CompactSpace M]
    (g : ContMDiffRiemannianMetric I₂ ∞ Plane (fun p : M ↦ TangentSpace I₂ p)) :
    ∃ F : M → Space, ContMDiff I₂ I₄ ∞ F ∧
      (∀ p, Function.Injective (mfderiv I₂ I₄ F p)) ∧
      ∀ p (v w : TangentSpace I₂ p),
        inner ℝ (mfderiv I₂ I₄ F p v) (mfderiv I₂ I₄ F p w) = g.inner p v w := by
  have : Small.{0} M := by
    obtain ⟨B, hBcount, _, hBbasis⟩ := TopologicalSpace.exists_countable_basis M
    have hinj : Function.Injective (fun p : M => {U : B | p ∈ U.val}) := by
      intro p q hpq
      by_contra hne
      obtain ⟨V, W, hVopen, _, hpV, hqW, hdisj⟩ := t2_separation hne
      obtain ⟨U, hUB, hpU, hUV⟩ := hBbasis.isOpen_iff.mp hVopen p hpV
      have hmem : (⟨U, hUB⟩ : B) ∈ {U : B | p ∈ U.val} := hpU
      dsimp only at hpq; rw [hpq] at hmem
      exact Set.disjoint_left.mp hdisj (hUV hmem) hqW
    have : Countable B := hBcount.to_subtype
    exact small_of_injective hinj
  let e : M ≃ Shrink.{0} M := equivShrink M
  letI tS : TopologicalSpace (Shrink.{0} M) := TopologicalSpace.induced e.symm inferInstance
  let he : M ≃ₜ Shrink.{0} M :=
    { e with
      continuous_toFun := continuous_induced_rng.mpr (by
        convert (continuous_id : Continuous (id : M → M)) using 1
        funext x; exact e.symm_apply_apply x)
      continuous_invFun := continuous_induced_dom }
  have : T2Space (Shrink.{0} M) := he.symm.isEmbedding.t2Space
  have : SecondCountableTopology (Shrink.{0} M) := he.symm.isEmbedding.secondCountableTopology
  have : CompactSpace (Shrink.{0} M) := he.compactSpace
  letI cS : ChartedSpace Plane (Shrink.{0} M) :=
    { atlas := (fun φ : OpenPartialHomeomorph M Plane => he.symm.toOpenPartialHomeomorph.trans φ) '' atlas Plane M
      chartAt := fun x => he.symm.toOpenPartialHomeomorph.trans (chartAt Plane (e.symm x))
      mem_chart_source := fun x => ⟨trivial, mem_chart_source Plane (e.symm x)⟩
      chart_mem_atlas := fun x => ⟨chartAt Plane (e.symm x), chart_mem_atlas Plane (e.symm x), rfl⟩ }
  have hcm : ∀ {φ ψ : OpenPartialHomeomorph M Plane},
      (he.symm.toOpenPartialHomeomorph.trans φ).symm.trans (he.symm.toOpenPartialHomeomorph.trans ψ) =
        φ.symm.trans ψ := by
    intro φ ψ
    ext y
    · simp [
        Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.toOpenPartialHomeomorph_symm_apply]
    · simp [OpenPartialHomeomorph.trans_toPartialEquiv, PartialEquiv.trans_symm_eq_symm_trans_symm,
        PartialEquiv.symm_symm, Homeomorph.toOpenPartialHomeomorph_apply,
        Homeomorph.toOpenPartialHomeomorph_symm_apply]
    · simp [OpenPartialHomeomorph.trans_toPartialEquiv, PartialEquiv.trans_symm_eq_symm_trans_symm,
        PartialEquiv.symm_symm, Homeomorph.toOpenPartialHomeomorph_apply,
        Homeomorph.toOpenPartialHomeomorph_symm_apply]
  have : HasGroupoid (Shrink.{0} M) (contDiffGroupoid ∞ I₂) := by
    refine ⟨?_⟩
    rintro _ _ ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩
    rw [hcm]
    exact StructureGroupoid.compatible (contDiffGroupoid ∞ I₂) hφ hψ
  have : IsManifold I₂ ∞ (Shrink.{0} M) := ⟨⟩
  have hhe_smooth : ContMDiff I₂ I₂ ∞ (he : M → Shrink.{0} M) := by
    intro p
    rw [contMDiffAt_iff]
    refine ⟨he.continuous.continuousAt, ?_⟩
    rw [show Set.range (I₂ : Plane → Plane) = Set.univ from Set.range_id, contDiffWithinAt_univ]
    refine (contDiffAt_id (x := extChartAt I₂ p p)).congr_of_eventuallyEq ?_
    have ht : (chartAt Plane p).target ∈ 𝓝 ((chartAt Plane p) p) :=
      (chartAt Plane p).open_target.mem_nhds (mem_chart_target Plane p)
    filter_upwards [ht] with y hy
    change (chartAt Plane (e.symm (e p))) (e.symm (e ((chartAt Plane p).symm y))) = y
    simp [(chartAt Plane p).right_inv hy]
  have hhe_symm_smooth : ContMDiff I₂ I₂ ∞ (he.symm : Shrink.{0} M → M) := by
    intro x
    rw [contMDiffAt_iff]
    refine ⟨he.symm.continuous.continuousAt, ?_⟩
    rw [show Set.range (I₂ : Plane → Plane) = Set.univ from Set.range_id, contDiffWithinAt_univ]
    refine (contDiffAt_id (x := extChartAt I₂ x x)).congr_of_eventuallyEq ?_
    have ht : (chartAt Plane (e.symm x)).target ∈ 𝓝 ((chartAt Plane (e.symm x)) (e.symm x)) :=
      (chartAt Plane (e.symm x)).open_target.mem_nhds (mem_chart_target Plane (e.symm x))
    filter_upwards [ht] with y hy
    change (chartAt Plane (e.symm x)) (e.symm (he ((chartAt Plane (e.symm x)).symm y))) = y
    simp [he, (chartAt Plane (e.symm x)).right_inv hy]
  have htcc : ∀ (a b y : Shrink.{0} M),
      tangentCoordChange I₂ a b y = tangentCoordChange I₂ (e.symm a) (e.symm b) (e.symm y) := by
    intro a b y
    have hch : ∀ z : Shrink.{0} M, (chartAt Plane z : Shrink.{0} M → Plane) = (chartAt Plane (e.symm z)) ∘ e.symm := fun _ => rfl
    have hchs : ∀ z : Shrink.{0} M, ((chartAt Plane z).symm : Plane → Shrink.{0} M) = e ∘ (chartAt Plane (e.symm z)).symm := fun _ => rfl
    simp only [tangentCoordChange, tangentBundleCore_coordChange, achart, extChartAt,
      I₂, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, Set.range_id, id_eq, Function.comp_def, hch, hchs]
    congr 1; funext z
    exact congrArg (chartAt Plane (e.symm b)) (e.symm_apply_apply _)
  let g' : ContMDiffRiemannianMetric I₂ ∞ Plane (fun x : Shrink.{0} M ↦ TangentSpace I₂ x) :=
    { inner := fun x => g.inner (e.symm x)
      symm := fun x v w => g.symm (e.symm x) v w
      pos := fun x v hv => g.pos (e.symm x) v hv
      isVonNBounded := fun x => g.isVonNBounded (e.symm x)
      contMDiff := by
        intro x
        refine (contMDiffAt_section (IB := I₂) (n := ∞) (F := Plane →L[ℝ] Plane →L[ℝ] ℝ)
          (E := fun y : Shrink.{0} M => TangentSpace I₂ y →L[ℝ] TangentSpace I₂ y →L[ℝ] ℝ) x).mpr ?_
        have hgp := (contMDiffAt_section (IB := I₂) (n := ∞) (F := Plane →L[ℝ] Plane →L[ℝ] ℝ)
          (E := fun q : M => TangentSpace I₂ q →L[ℝ] TangentSpace I₂ q →L[ℝ] ℝ) (e.symm x)).mp
          (g.contMDiff (e.symm x))
        refine (hgp.comp x (hhe_symm_smooth x)).congr_of_eventuallyEq ?_
        have hmem : (trivializationAt (Plane →L[ℝ] Plane →L[ℝ] ℝ)
            (fun y : Shrink.{0} M => TangentSpace I₂ y →L[ℝ] TangentSpace I₂ y →L[ℝ] ℝ) x).baseSet ∈ 𝓝 x :=
          (trivializationAt _ _ x).open_baseSet.mem_nhds (mem_baseSet_trivializationAt _ _ x)
        filter_upwards [hmem] with y hy
        ext v w
        simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
          ContinuousLinearMap.comp_apply, Function.comp_apply]
        have hys : y ∈ (chartAt Plane x).source := by
          have : y ∈ (trivializationAt Plane (TangentSpace I₂) x).baseSet := hy.1
          simpa only [TangentBundle.trivializationAt_baseSet] using this
        have hys' : e.symm y ∈ (chartAt Plane (e.symm x)).source := hys.2
        have hsym : ∀ u : Plane,
            (trivializationAt Plane (TangentSpace I₂) x).symmL ℝ y u =
            (trivializationAt Plane (TangentSpace I₂) (e.symm x)).symmL ℝ (e.symm y) u := by
          intro u
          rw [TangentBundle.symmL_trivializationAt_eq_core hys,
              TangentBundle.symmL_trivializationAt_eq_core hys']
          exact congrFun (congrArg DFunLike.coe (htcc x y y)) u
        have hclm : ∀ L : TangentSpace I₂ y →L[ℝ] ℝ,
            (trivializationAt (Plane →L[ℝ] ℝ) (fun z : Shrink.{0} M => TangentSpace I₂ z →L[ℝ] ℝ) x).continuousLinearMapAt ℝ y L =
            (trivializationAt (Plane →L[ℝ] ℝ) (fun q : M => TangentSpace I₂ q →L[ℝ] ℝ) (e.symm x)).continuousLinearMapAt ℝ (e.symm y) L := by
          intro L
          ext u
          have h1 : y ∈ (trivializationAt (Plane →L[ℝ] ℝ) (fun z : Shrink.{0} M => TangentSpace I₂ z →L[ℝ] ℝ) x).baseSet := hy.2
          have h2 : e.symm y ∈ (trivializationAt (Plane →L[ℝ] ℝ) (fun q : M => TangentSpace I₂ q →L[ℝ] ℝ) (e.symm x)).baseSet := ⟨hys', trivial⟩
          rw [Trivialization.continuousLinearMapAt_apply, Trivialization.continuousLinearMapAt_apply,
              Trivialization.coe_linearMapAt_of_mem _ h1, Trivialization.coe_linearMapAt_of_mem _ h2]
          simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
            ContinuousLinearMap.comp_apply, hsym]
          rfl
        rw [hclm]
        change ((trivializationAt (Plane →L[ℝ] ℝ) (fun q : M => TangentSpace I₂ q →L[ℝ] ℝ) (e.symm x)).continuousLinearMapAt ℝ (e.symm y)
          (g.inner (e.symm y) ((trivializationAt Plane (TangentSpace I₂) x).symmL ℝ y v))) w =
          ((trivializationAt (Plane →L[ℝ] ℝ) (fun q : M => TangentSpace I₂ q →L[ℝ] ℝ) (e.symm x)).continuousLinearMapAt ℝ (e.symm y)
          (g.inner (e.symm y) ((trivializationAt Plane (TangentSpace I₂) (e.symm x)).symmL ℝ (e.symm y) v))) w
        rw [hsym] }
  obtain ⟨F', hF's, hF'i, hF'iso⟩ := h (Shrink.{0} M) g'
  have hmf : ∀ p : M, mfderiv I₂ I₄ (F' ∘ he) p = mfderiv I₂ I₄ F' (he p) := by
    intro p
    rw [mfderiv_comp p (hF's.mdifferentiable (by simp) (he p)) (hhe_smooth.mdifferentiable (by simp) p)]
    have hid : mfderiv I₂ I₂ he p = ContinuousLinearMap.id ℝ Plane := by
      have heq : writtenInExtChartAt I₂ I₂ p he =ᶠ[𝓝 (extChartAt I₂ p p)] id := by
        have ht : (chartAt Plane p).target ∈ 𝓝 ((chartAt Plane p) p) :=
          (chartAt Plane p).open_target.mem_nhds (mem_chart_target Plane p)
        filter_upwards [ht] with y hy
        change (chartAt Plane (e.symm (e p))) (e.symm (e ((chartAt Plane p).symm y))) = y
        simp [(chartAt Plane p).right_inv hy]
      have hmd : MDifferentiableAt I₂ I₂ (he : M → Shrink.{0} M) p :=
        hhe_smooth.mdifferentiable (by simp) p
      have hfd : fderivWithin ℝ (writtenInExtChartAt I₂ I₂ p (he : M → Shrink.{0} M))
          (Set.range (I₂ : Plane → Plane)) (extChartAt I₂ p p) = ContinuousLinearMap.id ℝ Plane := by
        rw [show Set.range (I₂ : Plane → Plane) = Set.univ from Set.range_id, fderivWithin_univ]
        exact ((hasFDerivAt_id _).congr_of_eventuallyEq heq).fderiv
      exact (show HasMFDerivAt I₂ I₂ (he : M → Shrink.{0} M) p (ContinuousLinearMap.id ℝ Plane) from ⟨hmd.continuousAt, by rw [show Set.range (I₂ : Plane → Plane) = Set.univ from Set.range_id]; exact hasFDerivWithinAt_univ.mpr ((hasFDerivAt_id _).congr_of_eventuallyEq heq)⟩).mfderiv
    rw [hid]
    ext v; rfl
  refine ⟨F' ∘ he, hF's.comp hhe_smooth, fun p => by rw [hmf]; exact hF'i (he p),
    fun p v w => by rw [hmf]; exact (hF'iso (he p) v w).trans (congrArg (fun q => g.inner q v w) (e.symm_apply_apply p))⟩

end

section
open Bundle Manifold
open scoped ContDiff
open OMA.S_mo_78026 (Plane Space I₂ I₄)
namespace OMA.R_mo_78026_R3

def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold I₂ ∞ M] [CompactSpace M],
    ∃ f : M → EuclideanSpace ℝ (Fin 3), ContMDiff I₂ 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f ∧
      ∀ x, Function.Injective (mfderiv I₂ 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f x)

def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold I₂ ∞ M] [CompactSpace M],
    (∃ f : M → EuclideanSpace ℝ (Fin 3), ContMDiff I₂ 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f ∧
      ∀ x, Function.Injective (mfderiv I₂ 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f x)) →
    ∃ I : M → Space, ContMDiff I₂ I₄ ∞ I ∧ (∀ x, ‖I x‖ = 1) ∧
      ∀ x, Function.Injective (mfderiv I₂ I₄ I x)

def H3 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace Plane M] [IsManifold I₂ ∞ M] [CompactSpace M]
    (g : ContMDiffRiemannianMetric I₂ ∞ Plane (fun p : M ↦ TangentSpace I₂ p)),
    (∃ I : M → Space, ContMDiff I₂ I₄ ∞ I ∧ (∀ x, ‖I x‖ = 1) ∧
      ∀ x, Function.Injective (mfderiv I₂ I₄ I x)) →
    ∃ F : M → Space, ContMDiff I₂ I₄ ∞ F ∧
      ∀ p (v w : TangentSpace I₂ p),
        inner ℝ (mfderiv I₂ I₄ F p v) (mfderiv I₂ I₄ F p w) = g.inner p v w

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_78026.main := by
  intro h3d hsph hiso M _ _ _ _ _ _ _ g
  apply mo78026_shrink _ M g
  intro N _ _ _ _ _ _ h
  obtain ⟨F, hF, hi⟩ := hiso N h (hsph N (h3d N))
  refine ⟨F, hF, ?_, hi⟩
  intro p v w hv
  apply sub_eq_zero.mp
  by_contra hn
  have hpos := h.pos p (v - w) hn
  rw [← hi p, map_sub, hv, sub_self] at hpos
  exact (lt_irrefl (0 : ℝ)) (by simpa using hpos)

end OMA.R_mo_78026_R3
end
