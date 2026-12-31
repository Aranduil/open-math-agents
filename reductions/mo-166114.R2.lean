import OMAStatements.S_mo_166114
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

-- Credit: @grosslynne397-ai
-- Source: https://mathoverflow.net/questions/166114
-- Hausdorff continuity, local connectedness and existence lemmas adapted
-- from @romechenko, reductions/mo-166114.R1.lean (#257549), Apache-2.0.
-- The finite-net observation also appears in @Deldor14's root notes.
namespace OMA.R_mo_166114_R2
open OMA.S_mo_166114 TopologicalSpace Topology Set Metric
open scoped Topology

private theorem diam_le_add_hausdorff {X : Type*} [MetricSpace X]
    (K L : NonemptyCompacts X) :
    diam (K : Set X) ≤ diam (L : Set X) + 2 * dist K L := by
  have hfin : hausdorffEDist (K : Set X) (L : Set X) ≠ ⊤ :=
    edist_ne_top K L
  have close (x : X) (hx : x ∈ (K : Set X)) : ∃ y ∈ (L : Set X), dist x y ≤ dist K L := by
    obtain ⟨y, hy, hd⟩ := L.isCompact.exists_infDist_eq_dist L.nonempty x
    refine ⟨y, hy, ?_⟩
    rw [← hd, NonemptyCompacts.dist_eq]
    exact infDist_le_hausdorffDist_of_mem hx hfin
  apply diam_le_of_forall_dist_le (by positivity)
  intro x hx y hy
  obtain ⟨a, ha, hxa⟩ := close x hx
  obtain ⟨b, hb, hyb⟩ := close y hy
  have hab := dist_le_diam_of_mem L.isCompact.isBounded ha hb
  have ht := dist_triangle x a y
  have hs := dist_triangle a b y
  rw [dist_comm b y] at hs
  linarith

theorem continuous_diameter {X : Type*} [MetricSpace X] :
    Continuous (fun K : NonemptyCompacts X => diam (K : Set X)) := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun K L => ?_).continuous
  rw [Real.dist_eq, abs_le]
  have h₁ := diam_le_add_hausdorff K L
  have h₂ := diam_le_add_hausdorff L K
  rw [dist_comm L K] at h₂
  norm_num
  constructor <;> linarith

theorem continuous_sphericalDiam : Continuous (fun J : {J : NonemptyCompacts E // (J : Set E) ⊆ sphere (0 : E) 1} => diam (J.1 : Set E)) :=
  continuous_diameter.comp continuous_subtype_val

private theorem compactInSphere : CompactSpace ({J : NonemptyCompacts E // (J : Set E) ⊆ (sphere (0 : E) 1)}) := by
  apply isCompact_iff_compactSpace.mp
  exact NonemptyCompacts.isCompact_subsets_of_isCompact (isCompact_sphere _ _)

private theorem nonempty_sphere_compacts_homeo :
    Nonempty (NonemptyCompacts (sphere (0 : E) 1) ≃ₜ ({J : NonemptyCompacts E // (J : Set E) ⊆ (sphere (0 : E) 1)})) := by
  let toSphereCompacts (K : NonemptyCompacts (sphere (0 : E) 1)) : ({J : NonemptyCompacts E // (J : Set E) ⊆ (sphere (0 : E) 1)}) :=
    ⟨NonemptyCompacts.map Subtype.val continuous_subtype_val K, by
      change Subtype.val '' (K : Set (sphere (0 : E) 1)) ⊆ (sphere (0 : E) 1)
      rintro _ ⟨x, _, rfl⟩
      exact x.property⟩
  have hsurj : Function.Surjective toSphereCompacts := by
    intro K
    have hr : (K.1 : Set E) ⊆ range (Subtype.val : (sphere (0 : E) 1) → E) :=
      fun x hx => ⟨⟨x, K.2 hx⟩, rfl⟩
    obtain ⟨A, hA⟩ := (show K.1 ∈ range (NonemptyCompacts.map
        (Subtype.val : (sphere (0 : E) 1) → E) continuous_subtype_val) from
      by rwa [NonemptyCompacts.range_map IsInducing.subtypeVal])
    exact ⟨A, Subtype.ext hA⟩
  have hemb : IsEmbedding toSphereCompacts := by
    let g : ({J : NonemptyCompacts E // (J : Set E) ⊆ (sphere (0 : E) 1)}) → NonemptyCompacts E := Subtype.val
    have hg : IsEmbedding g := IsEmbedding.subtypeVal
    exact hg.of_comp_iff.mp IsEmbedding.subtypeVal.nonemptyCompacts_map
  exact ⟨hemb.toHomeomorphOfSurjective hsurj⟩

private theorem locallyConnectedInSphere : LocallyConnectedSpace ({J : NonemptyCompacts E // (J : Set E) ⊆ (sphere (0 : E) 1)}) := by
  let _ : LocallyConnectedSpace (sphere (0 : E) 1) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) (sphere (0 : E) 1)
  obtain ⟨e⟩ := nonempty_sphere_compacts_homeo
  exact e.symm.locallyConnectedSpace

private theorem hyperspace_equiv : Nonempty
    (Hyperspace ≃ₜ {L : ({J : NonemptyCompacts E // (J : Set E) ⊆ (sphere (0 : E) 1)}) // (fun J : {J : NonemptyCompacts E // (J : Set E) ⊆ sphere (0 : E) 1} => diam (J.1 : Set E)) L < Real.sqrt (8 / 3)}) := by
  refine ⟨⟨⟨(fun K => ⟨⟨K.1, K.2.1⟩, K.2.2⟩), (fun K => ⟨K.1.1, K.1.2, K.2⟩), fun _ => rfl, fun _ => rfl⟩, ?_, ?_⟩⟩
  · exact (continuous_subtype_val.subtype_mk _).subtype_mk _
  · exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private theorem locallyConnectedHyperspace : LocallyConnectedSpace Hyperspace := by
  let _ := locallyConnectedInSphere
  have hs : IsOpen {L : ({J : NonemptyCompacts E // (J : Set E) ⊆ (sphere (0 : E) 1)}) | (fun J : {J : NonemptyCompacts E // (J : Set E) ⊆ sphere (0 : E) 1} => diam (J.1 : Set E)) L < Real.sqrt (8/3)} :=
    isOpen_lt continuous_sphericalDiam continuous_const
  let _ : LocallyConnectedSpace {L : ({J : NonemptyCompacts E // (J : Set E) ⊆ (sphere (0 : E) 1)}) // (fun J : {J : NonemptyCompacts E // (J : Set E) ⊆ sphere (0 : E) 1} => diam (J.1 : Set E)) L < Real.sqrt (8/3)} :=
    hs.locallyConnectedSpace
  exact (Classical.choice hyperspace_equiv).locallyConnectedSpace

set_option maxHeartbeats 1200000 in
/-- A connected component attains its least diameter, even though the cutoff is strict. -/
theorem exists_component_minimum (K : Hyperspace) :
    ∃ L ∈ connectedComponent K, IsMinOn diameter (connectedComponent K) L := by
  let _ := compactInSphere
  let aboveCut (K : Hyperspace) : ({J : NonemptyCompacts E // (J : Set E) ⊆ (sphere (0 : E) 1)}) := ⟨K.1, K.2.1⟩
  have aboveCut_inducing : IsInducing aboveCut := by
    let g : ({J : NonemptyCompacts E // (J : Set E) ⊆ (sphere (0 : E) 1)}) → NonemptyCompacts E := Subtype.val
    have hg : IsInducing g := IsInducing.subtypeVal
    exact hg.of_comp_iff.mp IsInducing.subtypeVal
  let C := connectedComponent K
  let S := closure (aboveCut '' C)
  have hK : aboveCut K ∈ S := subset_closure ⟨K, mem_connectedComponent, rfl⟩
  obtain ⟨L, hL, hmin⟩ := isClosed_closure.isCompact.exists_isMinOn
    (show S.Nonempty from ⟨_, hK⟩) continuous_sphericalDiam.continuousOn
  have hLK : (fun J : {J : NonemptyCompacts E // (J : Set E) ⊆ sphere (0 : E) 1} => diam (J.1 : Set E)) L ≤ (fun J : {J : NonemptyCompacts E // (J : Set E) ⊆ sphere (0 : E) 1} => diam (J.1 : Set E)) (aboveCut K) := hmin hK
  have hKcut : (fun J : {J : NonemptyCompacts E // (J : Set E) ⊆ sphere (0 : E) 1} => diam (J.1 : Set E)) (aboveCut K) < Real.sqrt (8/3) := K.2.2
  have hLt : (fun J : {J : NonemptyCompacts E // (J : Set E) ⊆ sphere (0 : E) 1} => diam (J.1 : Set E)) L < Real.sqrt (8/3) := hLK.trans_lt hKcut
  let L' : Hyperspace := ⟨L.1, L.2, hLt⟩
  have hL' : L' ∈ C := by
    have hclosed : IsClosed C := isClosed_connectedComponent
    have heq := aboveCut_inducing.closure_eq_preimage_closure_image C
    rw [hclosed.closure_eq] at heq
    rw [heq]
    exact hL
  refine ⟨L', hL', fun M hM => ?_⟩
  have hMS : aboveCut M ∈ S := subset_closure ⟨M, hM, rfl⟩
  have hc : (fun J : {J : NonemptyCompacts E // (J : Set E) ⊆ sphere (0 : E) 1} => diam (J.1 : Set E)) L ≤ (fun J : {J : NonemptyCompacts E // (J : Set E) ⊆ sphere (0 : E) 1} => diam (J.1 : Set E)) (aboveCut M) := hmin hMS
  exact hc

theorem local_minimum_exists (K : Hyperspace) :
    ∃ L ∈ connectedComponent K, IsLocalMin diameter L := by
  let _ := locallyConnectedHyperspace
  obtain ⟨L, hL, hmin⟩ := exists_component_minimum K
  exact ⟨L, hL, hmin.isLocalMin (isOpen_connectedComponent.mem_nhds hL)⟩

-- A finite configuration can be tested against perturbations of its
-- own labelled vertices. New points never have to be inserted in a test.
theorem finite_test (K : Hyperspace) (fin : (K.1 : Set E).Finite) :
    IsLocalMin diameter K ↔
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : ↥(K.1 : Set E) → E,
      (∀ x, y x ∈ sphere (0 : E) 1 ∧ dist x.val (y x) ≤ δ) →
        diameter K ≤ diam (range y) := by
  classical
  constructor
  · intro h
    obtain ⟨ε,hε,good⟩ := Metric.mem_nhds_iff.mp h
    refine ⟨ε/2,half_pos hε,?_⟩
    intro y hy
    by_cases ht : diam (range y) < Real.sqrt (8/3)
    · have : Finite ↥(K.1 : Set E) := fin
      have : Nonempty ↥(K.1 : Set E) := K.1.nonempty.to_subtype
      let M : NonemptyCompacts E :=
        ⟨⟨range y,(finite_range y).isCompact⟩,range_nonempty y⟩
      let L : Hyperspace := ⟨M, by rintro _ ⟨x,rfl⟩; exact (hy x).1,ht⟩
      have close : dist K L ≤ ε/2 := by
        change dist K.1 M ≤ _
        rw [NonemptyCompacts.dist_eq]
        apply hausdorffDist_le_of_mem_dist (half_pos hε).le
        · intro x hx
          exact ⟨y ⟨x,hx⟩,mem_range_self _,(hy ⟨x,hx⟩).2⟩
        · rintro _ ⟨x,rfl⟩
          exact ⟨x.val,x.property,by rw [dist_comm]; exact (hy x).2⟩
      exact good (show L ∈ ball K ε from mem_ball.mpr
        (by rw [dist_comm]; exact close.trans_lt (half_lt_self hε)))
    · exact K.2.2.le.trans (le_of_not_gt ht)
  · rintro ⟨δ,hδ,good⟩
    apply Metric.mem_nhds_iff.mpr
    refine ⟨δ,hδ,?_⟩
    intro L hL
    have close : dist K.1 L.1 < δ := by
      change dist K L < δ
      rw [dist_comm]; exact mem_ball.mp hL
    have chooseNear (x : ↥(K.1 : Set E)) :
        ∃ y ∈ (L.1 : Set E), dist x.val y ≤ δ := by
      obtain ⟨y,hy,eq⟩ := L.1.isCompact.exists_infDist_eq_dist L.1.nonempty x.val
      refine ⟨y,hy,?_⟩
      rw [← eq]
      apply le_trans _ close.le
      rw [NonemptyCompacts.dist_eq]
      exact infDist_le_hausdorffDist_of_mem x.property (edist_ne_top K.1 L.1)
    choose y hy hc using chooseNear
    exact (good y (fun x => ⟨L.2.1 (hy x),hc x⟩)).trans
      (diam_mono (range_subset_iff.mpr hy) L.1.isCompact.isBounded)

/-- Around each minimum there is a finite core such that every finite
subset of the minimum containing this core is a minimum in the same component. -/
theorem finite_core (K : Hyperspace) (hK : IsLocalMin diameter K) :
    ∃ F : Set E, F.Finite ∧ F ⊆ (K.1 : Set E) ∧
      ∀ S : Set E, S.Finite → F ⊆ S → S ⊆ (K.1 : Set E) →
        ∃ L ∈ connectedComponent K, (L.1 : Set E) = S ∧
          IsLocalMin diameter L ∧ diameter L = diameter K := by
  let _ := locallyConnectedHyperspace
  have event : ∀ᶠ L in 𝓝 K, diameter K ≤ diameter L ∧ L ∈ connectedComponent K :=
    Filter.Eventually.and hK (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
  obtain ⟨ε,hε,good⟩ := Metric.mem_nhds_iff.mp event
  obtain ⟨F,sub,fin,cover⟩ := K.1.isCompact.finite_cover_balls (half_pos hε)
  have near (x : E) (hx : x ∈ (K.1 : Set E)) : ∃ y ∈ F, dist x y < ε/2 :=
    by
      obtain ⟨y,hy,he⟩ := mem_iUnion₂.mp (cover hx)
      exact ⟨y,hy,mem_ball.mp he⟩
  refine ⟨F,fin,sub,?_⟩
  intro S hS hF hsub
  obtain ⟨x,hx⟩ := K.1.nonempty
  obtain ⟨y,hy,_⟩ := near x hx
  let L : Hyperspace := ⟨⟨⟨S,hS.isCompact⟩,y,hF hy⟩,hsub.trans K.2.1,
    (diam_mono hsub K.1.isCompact.isBounded).trans_lt K.2.2⟩
  have hd : dist K L ≤ ε/2 := by
    change dist K.1 L.1 ≤ _
    rw [NonemptyCompacts.dist_eq]
    apply hausdorffDist_le_of_mem_dist (half_pos hε).le
    · intro z hz
      obtain ⟨w,hw,hw'⟩ := near z hz
      exact ⟨w,hF hw,hw'.le⟩
    · intro z hz
      exact ⟨z,hsub hz,by rw [dist_self]; exact (half_pos hε).le⟩
  have inside : L ∈ ball K ε := mem_ball.mpr (by
    rw [dist_comm]; exact hd.trans_lt (half_lt_self hε))
  have hi : diameter K ≤ diameter L ∧ L ∈ connectedComponent K := good inside
  have le : diameter L ≤ diameter K := diam_mono hsub K.1.isCompact.isBounded
  refine ⟨L,hi.2,rfl,?_,le_antisymm le hi.1⟩
  exact Filter.mem_of_superset (isOpen_ball.mem_nhds inside)
    (fun J hJ => le.trans (good hJ).1)

theorem finite_minimum (K : Hyperspace) :
    ∃ L ∈ connectedComponent K, (L.1 : Set E).Finite ∧ IsLocalMin diameter L := by
  obtain ⟨J,hj,mj⟩ := local_minimum_exists K
  obtain ⟨F,hf,sub,liftF⟩ := finite_core J mj
  obtain ⟨L,hl,eq,ml,_⟩ := liftF F hf (Subset.rfl) sub
  exact ⟨L,by rw [connectedComponent_eq hj]; exact hl,eq.symm ▸ hf,ml⟩

def H1 : Prop :=
  ∀ K : Hyperspace, ∃ L ∈ connectedComponent K,
    (L.1 : Set E).Finite ∧ IsLocalMin diameter L

def H2 : Prop :=
  ∀ K L : Hyperspace, (K.1 : Set E).Finite → (L.1 : Set E).Finite →
    L ∈ connectedComponent K →
    (∀ J ∈ ({K,L} : Set Hyperspace), ∃ δ : ℝ, 0 < δ ∧ ∀ y : ↥(J.1 : Set E) → E,
      (∀ x, y x ∈ sphere (0 : E) 1 ∧ dist x.val (y x) ≤ δ) →
        diameter J ≤ diam (range y)) →
    Congruent K L

theorem main : H1 → H2 → type_of% @OMA.S_mo_166114.main := by
  intro existsF rigidity K
  obtain ⟨L,hL,fL,mL⟩ := existsF K
  refine ⟨L,hL,mL,?_⟩
  intro M hM mM
  have compare (J : Hyperspace) (hJ : J ∈ connectedComponent M)
      (fJ : (J.1 : Set E).Finite) (mJ : IsLocalMin diameter J) :
      Congruent L J := by
    apply rigidity L J fL fJ
    · rw [← connectedComponent_eq hL,connectedComponent_eq hM]
      exact hJ
    · intro X hX
      rcases hX with rfl | rfl
      · exact (finite_test _ fL).mp mL
      · exact (finite_test _ fJ).mp mJ
  have finiteM : (M.1 : Set E).Finite := by
    obtain ⟨F,hf,sub,liftF⟩ := finite_core M mM
    have fixed (S : Set E) (hs : S.Finite) (lo : F ⊆ S) (hi : S ⊆ (M.1 : Set E)) :
        S.ncard = (L.1 : Set E).ncard := by
      obtain ⟨J,hj,eq,mj,_⟩ := liftF S hs lo hi
      obtain ⟨g,hg⟩ := compare J hj (by rw [eq]; exact hs) mj
      rw [← eq,← hg,ncard_image_of_injective _ g.injective]
    suffices (M.1 : Set E) ⊆ F from hf.subset this
    intro x hx
    by_contra no
    have e := fixed F hf Subset.rfl sub
    have e' := fixed (insert x F) (hf.insert x) (subset_insert _ _) (insert_subset hx sub)
    have strict : F ⊂ insert x F :=
      ⟨subset_insert _ _,fun h => no (h (mem_insert _ _))⟩
    exact (ncard_lt_ncard strict (hf.insert x)).ne (e.trans e'.symm)
  exact compare M mem_connectedComponent finiteM mM

theorem criterion_iff : (type_of% @OMA.S_mo_166114.main) ↔ H2 := by
  refine ⟨?_,main finite_minimum⟩
  intro all K L fK fL hL test
  obtain ⟨J,_,_,uniq⟩ := all K
  obtain ⟨a,ha⟩ := uniq K mem_connectedComponent
    ((finite_test K fK).mpr (test K (by simp)))
  obtain ⟨b,hb⟩ := uniq L hL ((finite_test L fL).mpr (test L (by simp)))
  refine ⟨a.symm.trans b,?_⟩
  rw [← ha,← hb,Set.image_image]
  simp

end OMA.R_mo_166114_R2
