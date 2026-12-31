import OMAReductions.R_mo_361723_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

section StdSimplexHelpers

open scoped BigOperators

namespace stdSimplex

@[simp] private theorem weights_nonneg {ι : Type*} [Fintype ι] (x : stdSimplex ℝ ι) (i : ι) :
    0 ≤ x.val i := x.2.1 i

@[simp] private theorem total_of_fintype {ι : Type*} [Fintype ι] (x : stdSimplex ℝ ι) :
    ∑ i, x.val i = 1 := x.2.2

private noncomputable abbrev single {R X : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    [Fintype X] [DecidableEq X] (x : X) : stdSimplex R X := vertex (S := R) x

@[simp] private theorem weights_single {X : Type*} [Fintype X] [DecidableEq X] (x : X) :
    (single (R := ℝ) x).val = Pi.single x 1 := rfl

private theorem map_single {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (x : X) (f : X → Y) : map f (single (R := ℝ) x) = single (R := ℝ) (f x) := map_vertex f x

@[simp] private theorem weights_barycenter_apply {M : Type*} [Fintype M] [Nonempty M] (i : M) :
    (barycenter : stdSimplex ℝ M).val i = (Fintype.card M : ℝ)⁻¹ := rfl

end stdSimplex

end StdSimplexHelpers

namespace OMA.P_mo_361723_R1_H4_R1_H2_R1_H1

noncomputable section

section
open Topology CategoryTheory AlgebraicTopology

/-- Ordinary singular homology with integer coefficients. -/
def integralSingularHomology (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (singularHomologyFunctor (ModuleCat ℤ) n).obj (ModuleCat.of ℤ ℤ)

theorem integralSingularHomology_homotopy {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : TopCat.Homotopy f g) (n : ℕ) :
    (integralSingularHomology n).map f = (integralSingularHomology n).map g :=
  H.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℤ ℤ) n

/-- A constant map induces zero in every positive homological degree. -/
theorem integralSingularHomology_const {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (y : Y) {n : ℕ} (hn : n ≠ 0) :
    (integralSingularHomology n).map (TopCat.ofHom (ContinuousMap.const X y)) = 0 := by
  let f : TopCat.of X ⟶ TopCat.of PUnit := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  let g : TopCat.of PUnit ⟶ TopCat.of Y := TopCat.ofHom (ContinuousMap.const PUnit y)
  have he : TopCat.ofHom (ContinuousMap.const X y) = f ≫ g := rfl
  rw [he, Functor.map_comp]
  have hz := isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat ℤ) n (ModuleCat.of ℤ ℤ) (TopCat.of PUnit) hn
  have hf : (integralSingularHomology n).map f = 0 := hz.eq_of_tgt _ _
  rw [hf, Limits.zero_comp]


end

section
open CategoryTheory Limits AlgebraicTopology

/-- The same integral singular chains underlying `integralSingularHomology`. -/
def integralSingularChains : TopCat.{0} ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (singularChainComplexFunctor (ModuleCat ℤ)).obj (ModuleCat.of ℤ ℤ)


/-- Inclusion of an arbitrary subspace with its inherited topology. -/
def subspaceInclusion {X : Type} [TopologicalSpace X] (U : Set X) :
    TopCat.of U ⟶ TopCat.of X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

instance {X : Type} [TopologicalSpace X] (U : Set X) : Mono (subspaceInclusion U) :=
  (TopCat.mono_iff_injective _).mpr Subtype.val_injective

end


section
open CategoryTheory Limits ContinuousMap

/-- An actual homotopy equivalence induces an integral homology isomorphism. -/
def integralHomologyHomotopyIso {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (n : ℕ) :
    (integralSingularHomology n).obj (TopCat.of X) ≅
      (integralSingularHomology n).obj (TopCat.of Y) where
  hom := (integralSingularHomology n).map (TopCat.ofHom e.toFun)
  inv := (integralSingularHomology n).map (TopCat.ofHom e.invFun)
  hom_inv_id := by
    rw [← Functor.map_comp]
    obtain ⟨H⟩ := e.left_inv
    exact (integralSingularHomology_homotopy H n).trans (CategoryTheory.Functor.map_id _ _)
  inv_hom_id := by
    rw [← Functor.map_comp]
    obtain ⟨H⟩ := e.right_inv
    exact (integralSingularHomology_homotopy H n).trans (CategoryTheory.Functor.map_id _ _)

theorem integralSingularHomology_isZero_contractible (X : Type)
    [TopologicalSpace X] [ContractibleSpace X] (n : ℕ) (hn : n ≠ 0) :
    IsZero ((integralSingularHomology n).obj (TopCat.of X)) := by
  obtain ⟨x, ⟨H⟩⟩ := id_nullhomotopic X
  rw [IsZero.iff_id_eq_zero]
  have h := integralSingularHomology_homotopy
    (f := TopCat.ofHom (ContinuousMap.id X))
    (g := TopCat.ofHom (ContinuousMap.const X x)) H n
  change (integralSingularHomology n).map (𝟙 (TopCat.of X)) = _ at h
  rw [CategoryTheory.Functor.map_id, integralSingularHomology_const x hn] at h
  exact h


end

section
open CategoryTheory Limits AlgebraicTopology Simplicial

section

/-- Integral simplicial chains, using the same free-chain construction as
the preserved integral singular chain complex. -/
def integralSimplicialChains : SSet.{0} ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (SSet.chainComplexFunctor (ModuleCat ℤ)).obj (ModuleCat.of ℤ ℤ)

instance integralSimplicialChains_preservesColimitsOfShape
    (J : Type) [SmallCategory J] : PreservesColimitsOfShape J integralSimplicialChains := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro n
  change PreservesColimitsOfShape J
    ((evaluation _ (Type 0)).obj (Opposite.op ⦋n⦌) ⋙
      sigmaConst.obj (ModuleCat.of ℤ ℤ))
  infer_instance

instance integralSimplicialChains_preservesMonomorphisms :
    integralSimplicialChains.PreservesMonomorphisms where
  preserves f _ := by
    unfold integralSimplicialChains
    dsimp [SSet.chainComplexFunctor]
    apply +allowSynthFailures Functor.map_mono
    apply +allowSynthFailures Functor.map_mono
    change ((Functor.whiskeringRight SimplexCategoryᵒᵖ (Type 0) (ModuleCat ℤ)).obj
      (sigmaConst.obj (ModuleCat.of ℤ ℤ))).PreservesMonomorphisms
    infer_instance

variable {X : SSet.{0}} (U V : X.Subcomplex)

/-- Chains in a union of subcomplexes form the actual pushout over their
intersection. No topological excision assertion is used. -/
theorem subcomplexChains_isPushout :
    IsPushout
      (integralSimplicialChains.map (SSet.Subcomplex.homOfLE (inf_le_left : U ⊓ V ≤ U)))
      (integralSimplicialChains.map (SSet.Subcomplex.homOfLE (inf_le_right : U ⊓ V ≤ V)))
      (integralSimplicialChains.map (SSet.Subcomplex.homOfLE (le_sup_left : U ≤ U ⊔ V)))
      (integralSimplicialChains.map (SSet.Subcomplex.homOfLE (le_sup_right : V ≤ U ⊔ V))) := by
  apply integralSimplicialChains.map_isPushout
  exact SSet.Subcomplex.BicartSq.isPushout { sup_eq := rfl, inf_eq := rfl }

def subcomplexChainSequence : ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ) :=
  (subcomplexChains_isPushout U V).shortComplex

theorem subcomplexChainSequence_shortExact : (subcomplexChainSequence U V).ShortExact := by
  have hm : Mono (subcomplexChainSequence U V).f := by
    have hm₁ : Mono (integralSimplicialChains.map
        (SSet.Subcomplex.homOfLE (inf_le_left : U ⊓ V ≤ U))) :=
      integralSimplicialChains.map_mono _
    exact @biprod.mono_lift_of_mono_left _ _ _ _ _ _ _ _ _ hm₁
  have he : Epi (subcomplexChainSequence U V).g :=
    (subcomplexChains_isPushout U V).epi_shortComplex_g
  exact { exact := (subcomplexChains_isPushout U V).exact_shortComplex }

/-- The chain-level relative excision map for a union of simplicial
subcomplexes. The map is an isomorphism before taking homology. -/
def subcomplexRelativeChainIso :
    cokernel (integralSimplicialChains.map
      (SSet.Subcomplex.homOfLE (inf_le_left : U ⊓ V ≤ U))) ≅
    cokernel (integralSimplicialChains.map
      (SSet.Subcomplex.homOfLE (le_sup_right : V ≤ U ⊔ V))) := by
  let sq := subcomplexChains_isPushout U V
  haveI := isIso_cokernel_map_of_isPushout sq
  exact asIso (cokernel.map _ _ _ _ sq.w)

end

variable {X : Type} [TopologicalSpace X]

def singularSimplexMap (n : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj (TopCat.of X)).obj n) :
    C(SimplexCategory.toTop.obj n.unop, X) :=
  (show SimplexCategory.toTop.obj n.unop ⟶ TopCat.of X from σ.down).hom

/-- Singular simplices whose entire image lies in the specified subspace. -/
def singularSubset (U : Set X) : (TopCat.toSSet.obj (TopCat.of X)).Subcomplex :=
  SSet.Subcomplex.range (TopCat.toSSet.map (subspaceInclusion U))

theorem mem_singularSubset_iff (U : Set X) (n : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj (TopCat.of X)).obj n) :
    σ ∈ (singularSubset U).obj n ↔ ∀ p, singularSimplexMap n σ p ∈ U := by
  constructor
  · rintro ⟨τ, rfl⟩ p
    exact (singularSimplexMap n τ p).property
  · intro h
    refine ⟨ULift.up (TopCat.ofHom ⟨fun p => ⟨singularSimplexMap n σ p, h p⟩,
      (singularSimplexMap n σ).continuous.subtype_mk _⟩), ?_⟩
    rfl

theorem singularSubset_mono {U V : Set X} (h : U ⊆ V) :
    singularSubset U ≤ singularSubset V := by
  intro n σ hσ
  rw [mem_singularSubset_iff] at hσ ⊢
  exact fun p => h (hσ p)

theorem singularSubset_inter (U V : Set X) :
    singularSubset (U ∩ V) = singularSubset U ⊓ singularSubset V := by
  ext n σ
  rw [mem_singularSubset_iff]
  change (∀ p, singularSimplexMap n σ p ∈ U ∩ V) ↔
    σ ∈ (singularSubset U).obj n ∧ σ ∈ (singularSubset V).obj n
  simp only [Set.mem_inter_iff, mem_singularSubset_iff]
  exact forall_and

theorem singularSubset_univ : singularSubset (Set.univ : Set X) = ⊤ := by
  ext n σ
  simp [mem_singularSubset_iff]

/-- Identification with singular simplices of the actual subspace,
including its inherited topology, rather than a replacement chain theory. -/
def singularSubsetIso (U : Set X) :
    TopCat.toSSet.obj (TopCat.of U) ≅ (singularSubset U).toSSet := by
  have : Mono (TopCat.toSSet.map (subspaceInclusion U)) :=
    TopCat.toSSet.map_mono _
  let e := asIso (SSet.Subcomplex.toRange (TopCat.toSSet.map (subspaceInclusion U)))
  exact e

@[simp] theorem singularSubsetIso_hom_ι (U : Set X) :
    (singularSubsetIso U).hom ≫ (singularSubset U).ι =
      TopCat.toSSet.map (subspaceInclusion U) := rfl

@[simp] theorem singularSubsetIso_hom_ι_assoc : type_of% (reassoc_of% @singularSubsetIso_hom_ι) :=
  @(reassoc_of% @singularSubsetIso_hom_ι)

def singularSubsetChainsIso (U : Set X) :
    integralSingularChains.obj (TopCat.of U) ≅
      integralSimplicialChains.obj (singularSubset U).toSSet :=
  integralSimplicialChains.mapIso (singularSubsetIso U)

/-- The complex of simplices small for the two-set family. Its simplices
lie wholly in one member, which need not hold for an arbitrary singular simplex. -/
def smallSingularSet (U V : Set X) : SSet.{0} :=
  (singularSubset U ⊔ singularSubset V).toSSet

def smallSingularChains (U V : Set X) : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  integralSimplicialChains.obj (smallSingularSet U V)

def smallSingularChainInclusion (U V : Set X) :
    smallSingularChains U V ⟶ integralSingularChains.obj (TopCat.of X) :=
  integralSimplicialChains.map (singularSubset U ⊔ singularSubset V).ι

instance (U V : Set X) : Mono (smallSingularChainInclusion U V) := by
  exact integralSimplicialChains.map_mono (singularSubset U ⊔ singularSubset V).ι

theorem mem_smallSingularSet_iff (U V : Set X) (n : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj (TopCat.of X)).obj n) :
    σ ∈ (singularSubset U ⊔ singularSubset V).obj n ↔
      (∀ p, singularSimplexMap n σ p ∈ U) ∨
      (∀ p, singularSimplexMap n σ p ∈ V) := by
  change (σ ∈ (singularSubset U).obj n ∨ σ ∈ (singularSubset V).obj n) ↔ _
  simp only [mem_singularSubset_iff]

/-- Proven gluing sequence for actual small singular chains. A quasi-isomorphism
from small to full chains is a separate subdivision theorem. -/
def smallSingularChainSequence (U V : Set X) :=
  subcomplexChainSequence (singularSubset U) (singularSubset V)

theorem smallSingularChainSequence_shortExact (U V : Set X) :
    (smallSingularChainSequence U V).ShortExact :=
  subcomplexChainSequence_shortExact _ _

end

open CategoryTheory Topology Filter
section
variable {P X : Type} [PseudoMetricSpace P] [CompactSpace P] [TopologicalSpace X]

/-- A sufficiently small subset of the domain of one singular simplex is
carried into one member of a two-set open cover. -/
theorem continuousMap_cover_mesh (σ : C(P, X)) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    ∃ δ > 0, ∀ s : Set P, (∀ a ∈ s, ∀ b ∈ s, dist a b < δ) →
      (∀ a ∈ s, σ a ∈ U) ∨ (∀ a ∈ s, σ a ∈ V) := by
  let c : Bool → Set P := fun b => if b then σ ⁻¹' U else σ ⁻¹' V
  have hc : ∀ b, IsOpen (c b) := by
    intro b
    cases b
    · exact hV.preimage σ.continuous
    · exact hU.preimage σ.continuous
  have hcover : (Set.univ : Set P) ⊆ ⋃ b, c b := by
    intro p _
    have hp : σ p ∈ U ∪ V := by rw [hUV]; trivial
    rcases hp with hp | hp
    · exact Set.mem_iUnion.mpr ⟨true, hp⟩
    · exact Set.mem_iUnion.mpr ⟨false, hp⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hc hcover
  refine ⟨δ, hδ, fun s hs => ?_⟩
  by_cases he : s.Nonempty
  · obtain ⟨a, ha⟩ := he
    obtain ⟨b, hb⟩ := hball a (Set.mem_univ _)
    have hin : ∀ p ∈ s, p ∈ c b := fun p hp => hb (hs p hp a ha)
    cases b
    · exact Or.inr hin
    · exact Or.inl hin
  · exact Or.inl (fun a ha => (he ⟨a, ha⟩).elim)

/-- A single positive mesh works simultaneously for a finite collection
of continuous simplices, as required for a finite singular chain. -/
theorem finite_continuousMaps_cover_mesh {ι : Type} (F : Finset ι) (σ : ι → C(P, X))
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    ∃ δ > 0, ∀ i ∈ F, ∀ s : Set P, (∀ a ∈ s, ∀ b ∈ s, dist a b < δ) →
      (∀ a ∈ s, σ i a ∈ U) ∨ (∀ a ∈ s, σ i a ∈ V) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert i F hi ih =>
    obtain ⟨δ, hδ, hsmall⟩ := continuousMap_cover_mesh (σ i) U V hU hV hUV
    obtain ⟨ε, hε, hF⟩ := ih
    refine ⟨min δ ε, lt_min hδ hε, fun j hj s hs => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hsmall s (fun a ha b hb => (hs a ha b hb).trans_le (min_le_left _ _))
    · exact hF j hj s (fun a ha b hb => (hs a ha b hb).trans_le (min_le_right _ _))

/-- Geometric decay of mesh supplies one subdivision depth for an entire
finite chain. This proves the compactness/limit step; construction of a
subdivision chain operator with this bound remains separate. -/
theorem finite_continuousMaps_eventually_small {ι : Type} (F : Finset ι)
    (σ : ι → C(P, X)) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) (L c : ℝ) (hc₀ : 0 ≤ c) (hc₁ : c < 1) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ i ∈ F, ∀ s : Set P,
      (∀ a ∈ s, ∀ b ∈ s, dist a b ≤ L * c ^ k) →
      (∀ a ∈ s, σ i a ∈ U) ∨ (∀ a ∈ s, σ i a ∈ V) := by
  obtain ⟨δ, hδ, hmesh⟩ := finite_continuousMaps_cover_mesh F σ U V hU hV hUV
  have hlim : Tendsto (fun k : ℕ => L * c ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc₀ hc₁).const_mul L
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hδ))
  exact ⟨N, fun k hk i hi s hs => hmesh i hi s
    (fun a ha b hb => (hs a ha b hb).trans_lt (hN k hk))⟩

open Simplicial
variable {X : Type} [TopologicalSpace X]

/-- The finite mesh estimate applies to the actual standard-simplex
coordinates of the library's singular simplices. -/
theorem singularSimplices_cover_mesh (n : ℕ)
    (F : Finset ((TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op ⦋n⦌)))
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    ∃ δ > 0, ∀ σ ∈ F, ∀ s : Set (stdSimplex ℝ (Fin (n+1))),
      (∀ a ∈ s, ∀ b ∈ s, dist a b < δ) →
      (∀ a ∈ s, TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌) σ a ∈ U) ∨
      (∀ a ∈ s, TopCat.toSSetObjEquiv (TopCat.of X) (Opposite.op ⦋n⦌) σ a ∈ V) :=
  finite_continuousMaps_cover_mesh F (TopCat.toSSetObjEquiv _ _) U V hU hV hUV

end




section
open CategoryTheory Limits AlgebraicTopology

section
variable {X : Type} [TopologicalSpace X]

/-- Inclusion between subspaces of the same ambient space. -/
def subspaceInclusionOfLE {U V : Set X} (h : U ⊆ V) :
    TopCat.of U ⟶ TopCat.of V :=
  TopCat.ofHom ⟨fun x => ⟨x.val, h x.property⟩,
    continuous_subtype_val.subtype_mk _⟩

instance {U V : Set X} (h : U ⊆ V) : Mono (subspaceInclusionOfLE h) := by
  apply (TopCat.mono_iff_injective _).mpr
  intro a b he
  exact Subtype.ext (congrArg (fun z : V => z.val) he)

@[simp] theorem subspaceInclusionOfLE_comp {U V : Set X} (h : U ⊆ V) :
    subspaceInclusionOfLE h ≫ subspaceInclusion V = subspaceInclusion U := rfl

@[simp] theorem subspaceInclusionOfLE_comp_assoc : type_of% (reassoc_of% @subspaceInclusionOfLE_comp) :=
  @(reassoc_of% @subspaceInclusionOfLE_comp)

theorem singularSubsetIso_naturality {U V : Set X} (h : U ⊆ V) :
    (singularSubsetIso U).hom ≫ SSet.Subcomplex.homOfLE (singularSubset_mono h) =
      TopCat.toSSet.map (subspaceInclusionOfLE h) ≫ (singularSubsetIso V).hom := by
  apply (cancel_mono (singularSubset V).ι).mp
  simp [← Functor.map_comp, Category.assoc]

def singularIntersectionIso (U V : Set X) :
    TopCat.toSSet.obj (TopCat.of ↥(U ∩ V)) ≅ (singularSubset U ⊓ singularSubset V).toSSet :=
  singularSubsetIso (U ∩ V) ≪≫ SSet.Subcomplex.eqToIso (singularSubset_inter U V)

theorem singularIntersectionIso_left (U V : Set X) :
    (singularIntersectionIso U V).hom ≫ SSet.Subcomplex.homOfLE inf_le_left =
      TopCat.toSSet.map (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U)) ≫
        (singularSubsetIso U).hom := by
  apply (cancel_mono (singularSubset U).ι).mp
  simp [singularIntersectionIso, Category.assoc, ← Functor.map_comp]

theorem singularIntersectionIso_right (U V : Set X) :
    (singularIntersectionIso U V).hom ≫ SSet.Subcomplex.homOfLE inf_le_right =
      TopCat.toSSet.map (subspaceInclusionOfLE (Set.inter_subset_right : U ∩ V ⊆ V)) ≫
        (singularSubsetIso V).hom := by
  apply (cancel_mono (singularSubset V).ι).mp
  simp [singularIntersectionIso, Category.assoc, ← Functor.map_comp]

def singularIntoSmallLeft (U V : Set X) :
    TopCat.toSSet.obj (TopCat.of U) ⟶ smallSingularSet U V :=
  (singularSubsetIso U).hom ≫ SSet.Subcomplex.homOfLE le_sup_left

def singularIntoSmallRight (U V : Set X) :
    TopCat.toSSet.obj (TopCat.of V) ⟶ smallSingularSet U V :=
  (singularSubsetIso V).hom ≫ SSet.Subcomplex.homOfLE le_sup_right

theorem smallSingularSet_isPushout (U V : Set X) :
    IsPushout
      (TopCat.toSSet.map (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U)))
      (TopCat.toSSet.map (subspaceInclusionOfLE (Set.inter_subset_right : U ∩ V ⊆ V)))
      (singularIntoSmallLeft U V) (singularIntoSmallRight U V) := by
  have h := SSet.Subcomplex.BicartSq.isPushout
    (X := TopCat.toSSet.obj (TopCat.of X))
    (A₁ := singularSubset U ⊓ singularSubset V)
    (A₂ := singularSubset U) (A₃ := singularSubset V)
    (A₄ := singularSubset U ⊔ singularSubset V) { sup_eq := rfl, inf_eq := rfl }
  exact h.of_iso' (singularIntersectionIso U V) (singularSubsetIso U)
    (singularSubsetIso V) (Iso.refl _) (singularIntersectionIso_left U V)
    (singularIntersectionIso_right U V) (Category.comp_id (singularIntoSmallLeft U V)).symm
    (Category.comp_id (singularIntoSmallRight U V)).symm

def singularChainsIntoSmallLeft (U V : Set X) :
    integralSingularChains.obj (TopCat.of U) ⟶ smallSingularChains U V :=
  integralSimplicialChains.map (singularIntoSmallLeft U V)

def singularChainsIntoSmallRight (U V : Set X) :
    integralSingularChains.obj (TopCat.of V) ⟶ smallSingularChains U V :=
  integralSimplicialChains.map (singularIntoSmallRight U V)

@[simp] theorem singularChainsIntoSmallLeft_inclusion (U V : Set X) :
    singularChainsIntoSmallLeft U V ≫ smallSingularChainInclusion U V =
      integralSingularChains.map (subspaceInclusion U) := by
  change integralSimplicialChains.map _ ≫ integralSimplicialChains.map _ = _
  erw [← Functor.map_comp]
  simp [singularIntoSmallLeft]
  rfl

@[simp] theorem singularChainsIntoSmallLeft_inclusion_assoc : type_of% (reassoc_of% @singularChainsIntoSmallLeft_inclusion) :=
  @(reassoc_of% @singularChainsIntoSmallLeft_inclusion)

@[simp] theorem singularChainsIntoSmallRight_inclusion (U V : Set X) :
    singularChainsIntoSmallRight U V ≫ smallSingularChainInclusion U V =
      integralSingularChains.map (subspaceInclusion V) := by
  change integralSimplicialChains.map _ ≫ integralSimplicialChains.map _ = _
  erw [← Functor.map_comp]
  simp [singularIntoSmallRight]
  rfl

@[simp] theorem singularChainsIntoSmallRight_inclusion_assoc : type_of% (reassoc_of% @singularChainsIntoSmallRight_inclusion) :=
  @(reassoc_of% @singularChainsIntoSmallRight_inclusion)

theorem smallSingularChains_isPushout (U V : Set X) :
    IsPushout
      (integralSingularChains.map (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U)))
      (integralSingularChains.map (subspaceInclusionOfLE (Set.inter_subset_right : U ∩ V ⊆ V)))
      (singularChainsIntoSmallLeft U V) (singularChainsIntoSmallRight U V) :=
  integralSimplicialChains.map_isPushout (smallSingularSet_isPushout U V)

/-- Mayer–Vietoris chain sequence for genuine subspaces, with the complex
of small chains at the right. No open-cover comparison is assumed. -/
def smallMayerVietorisSequence (U V : Set X) :=
  (smallSingularChains_isPushout U V).shortComplex

theorem smallMayerVietorisSequence_shortExact (U V : Set X) :
    (smallMayerVietorisSequence U V).ShortExact := by
  have hm₁ : Mono (integralSingularChains.map
      (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U))) := by
    unfold integralSingularChains
    infer_instance
  have hm : Mono (smallMayerVietorisSequence U V).f := by
    exact @biprod.mono_lift_of_mono_left _ _ _ _ _ _ _ _ _ hm₁
  have he : Epi (smallMayerVietorisSequence U V).g :=
    (smallSingularChains_isPushout U V).epi_shortComplex_g
  exact { exact := (smallSingularChains_isPushout U V).exact_shortComplex }

def smallMayerVietorisBoundary (U V : Set X) (n : ℕ) :
    (smallSingularChains U V).homology (n+1) ⟶
      (integralSingularHomology n).obj (TopCat.of ↥(U ∩ V)) :=
  (smallMayerVietorisSequence_shortExact U V).δ (n+1) n rfl

theorem smallMayerVietoris_exact (U V : Set X) (n : ℕ) :
    (ShortComplex.mk _ _
      ((smallMayerVietorisSequence_shortExact U V).comp_δ (n+1) n rfl)).Exact :=
  (smallMayerVietorisSequence_shortExact U V).homology_exact₃ (n+1) n rfl

end


end

section
open CategoryTheory Limits HomologicalComplex
variable {X : Type} [TopologicalSpace X] (U V : Set X)

/-- Exactness at the intersection term of the actual small-chain sequence. -/
theorem smallMayerVietoris_exact_at_intersection (n : ℕ) :
    (ShortComplex.mk _ _
      ((smallMayerVietorisSequence_shortExact U V).δ_comp (n+1) n rfl)).Exact :=
  (smallMayerVietorisSequence_shortExact U V).homology_exact₁ (n+1) n rfl

/-- Exactness at the homology of the sum of the two subspace complexes. -/
theorem smallMayerVietoris_exact_at_sum (n : ℕ) :
    ((smallMayerVietorisSequence U V).map
      (homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n)).Exact :=
  (smallMayerVietorisSequence_shortExact U V).homology_exact₂ n

theorem homology_biprod_isZero (C D : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (hC : IsZero (C.homology n)) (hD : IsZero (D.homology n)) :
    IsZero ((C ⊞ D).homology n) := by
  let F := homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n
  have hfst : F.map (biprod.fst : C ⊞ D ⟶ C) = 0 := hC.eq_of_tgt _ _
  have hsnd : F.map (biprod.snd : C ⊞ D ⟶ D) = 0 := hD.eq_of_tgt _ _
  rw [IsZero.iff_id_eq_zero]
  change 𝟙 (F.obj (C ⊞ D)) = 0
  rw [← F.map_id, ← biprod.total, F.map_add, F.map_comp, F.map_comp,
    hfst, hsnd, zero_comp, zero_comp, add_zero]

theorem smallMayerVietoris_sum_isZero [ContractibleSpace U] [ContractibleSpace V]
    (n : ℕ) (hn : n ≠ 0) :
    IsZero ((smallMayerVietorisSequence U V).X₂.homology n) :=
  homology_biprod_isZero _ _ n
    (integralSingularHomology_isZero_contractible U n hn)
    (integralSingularHomology_isZero_contractible V n hn)

/-- For two contractible subspaces, the actual small-chain connecting map
is an isomorphism in degrees at least two. Full singular homology still
requires the small-to-full comparison theorem. -/
def smallMayerVietorisBoundaryIso [ContractibleSpace U] [ContractibleSpace V]
    (n : ℕ) (hn : n ≠ 0) :
    (smallSingularChains U V).homology (n+1) ≅
      (integralSingularHomology n).obj (TopCat.of ↥(U ∩ V)) :=
  (smallMayerVietorisSequence_shortExact U V).δIso (n+1) n rfl
    (smallMayerVietoris_sum_isZero U V (n+1) (Nat.succ_ne_zero n))
    (smallMayerVietoris_sum_isZero U V n hn)

theorem smallMayerVietorisBoundaryIso_hom [ContractibleSpace U] [ContractibleSpace V]
    (n : ℕ) (hn : n ≠ 0) :
    (smallMayerVietorisBoundaryIso U V n hn).hom = smallMayerVietorisBoundary U V n := rfl

end


section
open CategoryTheory Limits AlgebraicTopology Simplicial

section

/-- Ordered tuples, with deletion and repetition of vertices. -/
def tupleSSet (E : Type) : SSet.{0} where
  obj n := Fin (n.unop.len + 1) → E
  map f := ↾fun v => v ∘ f.unop.toOrderHom

abbrev tupleChains (E : Type) := (tupleSSet E).chainComplex (ModuleCat.of ℤ ℤ)
abbrev tupleGen {E : Type} {n : ℕ} (v : Fin (n+1) → E) :
    ModuleCat.of ℤ ℤ ⟶ (tupleChains E).X n := (tupleSSet E).ιChainComplex v

/-- Maps from tuple chains are determined by their values on tuple generators. -/
theorem tupleChains_hom_ext {E : Type} {n : ℕ} {T : ModuleCat.{0} ℤ}
    {f g : (tupleChains E).X n ⟶ T}
    (h : ∀ v : Fin (n+1) → E, tupleGen v ≫ f = tupleGen v ≫ g) : f = g :=
  SSet.chainComplex_hom_ext h

theorem tupleGen_d {E : Type} {n : ℕ} (v : Fin (n+2) → E) :
    tupleGen v ≫ (tupleChains E).d (n+1) n =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • tupleGen (v ∘ i.succAbove) := by
  exact SSet.ιChainComplex_d (tupleSSet E) (ModuleCat.of ℤ ℤ) v

theorem tupleGen_d_assoc : type_of% (reassoc_of% @tupleGen_d) :=
  @(reassoc_of% @tupleGen_d)

/-- Prepending a fixed vertex, extended linearly on actual free chains. -/
def tupleCone {E : Type} (p : E) (n : ℕ) :
    (tupleChains E).X n ⟶ (tupleChains E).X (n+1) :=
  Sigma.desc (fun v => tupleGen (Fin.cons p v))

@[simp] theorem tupleGen_cone {E : Type} (p : E) {n : ℕ} (v : Fin (n+1) → E) :
    tupleGen v ≫ tupleCone p n = tupleGen (Fin.cons p v) := by
  exact Sigma.ι_desc _ _

@[simp] theorem tupleGen_cone_assoc : type_of% (reassoc_of% @tupleGen_cone) :=
  @(reassoc_of% @tupleGen_cone)

/-- Augmentation of zero-chains. -/
def tupleAugmentation (E : Type) : (tupleChains E).X 0 ⟶ ModuleCat.of ℤ ℤ :=
  Sigma.desc (fun _ => 𝟙 _)

@[simp] theorem tupleGen_augmentation {E : Type} (v : Fin 1 → E) :
    tupleGen v ≫ tupleAugmentation E = 𝟙 _ := by
  exact Sigma.ι_desc _ _

@[simp] theorem tupleGen_augmentation_assoc : type_of% (reassoc_of% @tupleGen_augmentation) :=
  @(reassoc_of% @tupleGen_augmentation)

@[simp] theorem tuple_d_augmentation (E : Type) :
    (tupleChains E).d 1 0 ≫ tupleAugmentation E = 0 := by
  apply tupleChains_hom_ext
  intro v
  rw [← Category.assoc, tupleGen_d]
  simp [Fin.sum_univ_two]

@[simp] theorem tuple_d_augmentation_assoc : type_of% (reassoc_of% @tuple_d_augmentation) :=
  @(reassoc_of% @tuple_d_augmentation)

theorem tupleCone_d_zero {E : Type} (p : E) :
    tupleCone p 0 ≫ (tupleChains E).d 1 0 =
      𝟙 _ - tupleAugmentation E ≫ tupleGen (fun _ : Fin 1 => p) := by
  apply tupleChains_hom_ext
  intro v
  rw [← Category.assoc, tupleGen_cone, tupleGen_d]
  have hzero : Fin.cons p v ∘ (0 : Fin 2).succAbove = v := by ext i; simp
  have hone : Fin.cons p v ∘ (1 : Fin 2).succAbove = (fun _ : Fin 1 => p) := by
    ext i
    fin_cases i
    rfl
  change (∑ i : Fin 2, (-1 : ℤ)^i.val • tupleGen (Fin.cons p v ∘ i.succAbove)) = tupleGen v ≫ _
  simp only [Fin.sum_univ_two, hzero, hone, Fin.val_zero, pow_zero, one_smul,
    Fin.val_one, pow_one, neg_smul, Category.comp_id,
    tupleGen_augmentation_assoc, sub_eq_add_neg, Preadditive.comp_add, Preadditive.comp_neg]

theorem tupleCone_d_zero_assoc : type_of% (reassoc_of% @tupleCone_d_zero) :=
  @(reassoc_of% @tupleCone_d_zero)

/-- The cone boundary identity in positive degree. -/
theorem tupleCone_d {E : Type} (p : E) (n : ℕ) :
    tupleCone p (n+1) ≫ (tupleChains E).d (n+2) (n+1) =
      𝟙 _ - (tupleChains E).d (n+1) n ≫ tupleCone p n := by
  apply tupleChains_hom_ext
  intro v
  rw [← Category.assoc, tupleGen_cone, tupleGen_d]
  rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, tupleGen_d]
  rw [Fin.sum_univ_succ]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, tupleGen_cone,
    Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ]
  have hzero : Fin.cons p v ∘ (0 : Fin (n+3)).succAbove = v := by
    ext i
    simp
  have hsucc (i : Fin (n+2)) :
      Fin.cons p v ∘ i.succ.succAbove = Fin.cons p (v ∘ i.succAbove) := by
    ext j
    cases j using Fin.cases <;> simp [Function.comp_def]
  simp only [hzero, hsucc, mul_neg_one, neg_smul, Finset.sum_neg_distrib,
    sub_eq_add_neg]

theorem tupleCone_d_assoc : type_of% (reassoc_of% @tupleCone_d) :=
  @(reassoc_of% @tupleCone_d)

variable {E : Type}

/-- A center is chosen for each positive-dimensional tuple. The chain
identity does not require a metric; barycenters will supply mesh control. -/
def tupleSubdivisionMap (b : ∀ n : ℕ, (Fin (n+2) → E) → E) :
    ∀ n, (tupleChains E).X n ⟶ (tupleChains E).X n := fun n => match n with
  | 0 => 𝟙 _
  | n+1 => Sigma.desc (fun v => tupleGen v ≫ (tupleChains E).d (n+1) n ≫
      tupleSubdivisionMap b n ≫ tupleCone (b n v) n)

@[simp]
theorem tupleSubdivisionMap_zero (b : ∀ n : ℕ, (Fin (n+2) → E) → E) :
    tupleSubdivisionMap b 0 = 𝟙 _ := rfl

@[simp] theorem tupleGen_subdivision_succ (b : ∀ n : ℕ, (Fin (n+2) → E) → E)
    {n : ℕ} (v : Fin (n+2) → E) :
    tupleGen v ≫ tupleSubdivisionMap b (n+1) =
      tupleGen v ≫ (tupleChains E).d (n+1) n ≫
      tupleSubdivisionMap b n ≫ tupleCone (b n v) n := by
  exact Sigma.ι_desc _ _

@[simp] theorem tupleGen_subdivision_succ_assoc : type_of% (reassoc_of% @tupleGen_subdivision_succ) :=
  @(reassoc_of% @tupleGen_subdivision_succ)

/-- Subdivision commutes with the actual alternating boundary. -/
theorem tupleSubdivisionMap_d (b : ∀ n : ℕ, (Fin (n+2) → E) → E) (n : ℕ) :
    tupleSubdivisionMap b (n+1) ≫ (tupleChains E).d (n+1) n =
      (tupleChains E).d (n+1) n ≫ tupleSubdivisionMap b n := by
  induction n with
  | zero =>
    apply tupleChains_hom_ext
    intro v
    rw [← Category.assoc, tupleGen_subdivision_succ]
    simp only [tupleSubdivisionMap_zero, Category.id_comp, Category.comp_id, Category.assoc]
    rw [tupleCone_d_zero]
    simp [Preadditive.comp_sub, ← Category.assoc]
  | succ n ih =>
    apply tupleChains_hom_ext
    intro v
    rw [← Category.assoc, tupleGen_subdivision_succ]
    simp only [Category.assoc, tupleCone_d, Preadditive.comp_sub, Category.comp_id]
    rw [← Category.assoc (tupleSubdivisionMap b (n+1)), ih]
    simp [← Category.assoc]

theorem tupleSubdivisionMap_d_assoc : type_of% (reassoc_of% @tupleSubdivisionMap_d) :=
  @(reassoc_of% @tupleSubdivisionMap_d)

/-- A constructed chain endomorphism, for any supplied centers. -/
def tupleSubdivision (b : ∀ n : ℕ, (Fin (n+2) → E) → E) :
    tupleChains E ⟶ tupleChains E :=
  ChainComplex.ofHom (tupleSubdivisionMap b) (tupleSubdivisionMap_d b)

/-- The prism is filled by a cone after subtracting its prescribed boundary.
This recursion constructs the homotopy; it is not a homotopy premise. -/
def tupleSubdivisionPrism (b : ∀ n : ℕ, (Fin (n+2) → E) → E) :
    ∀ n, (tupleChains E).X n ⟶ (tupleChains E).X (n+1) := fun n => match n with
  | 0 => 0
  | n+1 => Sigma.desc (fun v =>
      (tupleGen v - tupleGen v ≫ tupleSubdivisionMap b (n+1) -
        tupleGen v ≫ (tupleChains E).d (n+1) n ≫ tupleSubdivisionPrism b n) ≫
      tupleCone (b n v) (n+1))

@[simp]
theorem tupleSubdivisionPrism_zero (b : ∀ n : ℕ, (Fin (n+2) → E) → E) :
    tupleSubdivisionPrism b 0 = 0 := rfl

@[simp] theorem tupleGen_prism_succ (b : ∀ n : ℕ, (Fin (n+2) → E) → E)
    {n : ℕ} (v : Fin (n+2) → E) :
    tupleGen v ≫ tupleSubdivisionPrism b (n+1) =
      (tupleGen v - tupleGen v ≫ tupleSubdivisionMap b (n+1) -
        tupleGen v ≫ (tupleChains E).d (n+1) n ≫ tupleSubdivisionPrism b n) ≫
      tupleCone (b n v) (n+1) := by
  exact Sigma.ι_desc _ _

@[simp] theorem tupleGen_prism_succ_assoc : type_of% (reassoc_of% @tupleGen_prism_succ) :=
  @(reassoc_of% @tupleGen_prism_succ)

/-- A cone fills every positive-dimensional cycle in tuple chains. -/
theorem tupleCone_cycle (p : E) (n : ℕ) {A : ModuleCat.{0} ℤ}
    (z : A ⟶ (tupleChains E).X (n+1))
    (hz : z ≫ (tupleChains E).d (n+1) n = 0) :
    z ≫ tupleCone p (n+1) ≫ (tupleChains E).d (n+2) (n+1) = z := by
  rw [tupleCone_d, Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hz]
  simp only [zero_comp, sub_zero]

/-- The full positive-degree chain-homotopy equation. -/
theorem tupleSubdivisionPrism_equation (b : ∀ n : ℕ, (Fin (n+2) → E) → E) (n : ℕ) :
    tupleSubdivisionPrism b (n+1) ≫ (tupleChains E).d (n+2) (n+1) =
      𝟙 _ - tupleSubdivisionMap b (n+1) -
      (tupleChains E).d (n+1) n ≫ tupleSubdivisionPrism b n := by
  induction n with
  | zero =>
    have hcycle : (𝟙 _ - tupleSubdivisionMap b 1 -
        (tupleChains E).d 1 0 ≫ tupleSubdivisionPrism b 0) ≫
        (tupleChains E).d 1 0 = 0 := by
      rw [tupleSubdivisionPrism_zero, comp_zero, sub_zero, Preadditive.sub_comp,
        Category.id_comp, tupleSubdivisionMap_d, tupleSubdivisionMap_zero, Category.comp_id]
      exact sub_self _
    apply tupleChains_hom_ext
    intro v
    rw [← Category.assoc, tupleGen_prism_succ, Category.assoc]
    change (tupleGen v - tupleGen v ≫ tupleSubdivisionMap b 1 -
      tupleGen v ≫ (tupleChains E).d 1 0 ≫ tupleSubdivisionPrism b 0) ≫ _ = _
    rw [show tupleGen v - tupleGen v ≫ tupleSubdivisionMap b 1 -
        tupleGen v ≫ (tupleChains E).d 1 0 ≫ tupleSubdivisionPrism b 0 =
        tupleGen v ≫ (𝟙 _ - tupleSubdivisionMap b 1 -
          (tupleChains E).d 1 0 ≫ tupleSubdivisionPrism b 0) by
      simp only [Preadditive.comp_sub, Category.comp_id]]
    exact tupleCone_cycle _ 0 _ (by rw [Category.assoc, hcycle, comp_zero])
  | succ n ih =>
    have hcycle :
        (𝟙 _ - tupleSubdivisionMap b (n+2) -
          (tupleChains E).d (n+2) (n+1) ≫ tupleSubdivisionPrism b (n+1)) ≫
          (tupleChains E).d (n+2) (n+1) = 0 := by
      simp only [Preadditive.sub_comp, Category.id_comp, Category.assoc,
        tupleSubdivisionMap_d, ih, Preadditive.comp_sub, Category.comp_id,
        HomologicalComplex.d_comp_d_assoc, zero_comp]
      abel
    apply tupleChains_hom_ext
    intro v
    rw [← Category.assoc, tupleGen_prism_succ, Category.assoc]
    rw [show tupleGen v - tupleGen v ≫ tupleSubdivisionMap b (n+2) -
        tupleGen v ≫ (tupleChains E).d (n+2) (n+1) ≫ tupleSubdivisionPrism b (n+1) =
        tupleGen v ≫ (𝟙 _ - tupleSubdivisionMap b (n+2) -
          (tupleChains E).d (n+2) (n+1) ≫ tupleSubdivisionPrism b (n+1)) by
      simp only [Preadditive.comp_sub, Category.comp_id]]
    exact tupleCone_cycle _ (n+1) _ (by rw [Category.assoc, hcycle, comp_zero])

def chainHomotopyOfComponents {P Q : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (f g : P ⟶ Q) (h : ∀ n, P.X n ⟶ Q.X (n+1))
    (hzero : f.f 0 = h 0 ≫ Q.d 1 0 + g.f 0)
    (hsucc : ∀ n, f.f (n+1) = P.d (n+1) n ≫ h n +
      h (n+1) ≫ Q.d (n+2) (n+1) + g.f (n+1)) : Homotopy f g where
  hom i j := if e : i+1 = j then h i ≫ eqToHom (congrArg Q.X e) else 0
  zero i j h' := by simp_all [ComplexShape.down_Rel]
  comm i := by
    cases i with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex]
      simpa only [dite_true, eqToHom_refl, Category.comp_id, zero_add] using hzero
    | succ n =>
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex]
      simpa only [dite_true, eqToHom_refl, Category.comp_id] using hsucc n

/-- Subdivision is chain homotopic to the identity. -/
def tupleSubdivisionHomotopy (b : ∀ n : ℕ, (Fin (n+2) → E) → E) :
    Homotopy (𝟙 (tupleChains E)) (tupleSubdivision b) :=
  chainHomotopyOfComponents _ _ (tupleSubdivisionPrism b)
    (by simp [tupleSubdivision]) (fun n => by
      change 𝟙 _ = _ + _ + tupleSubdivisionMap b (n+1)
      rw [tupleSubdivisionPrism_equation]
      abel)

end

variable {E F : Type}

/-- Applying a function to each vertex defines a simplicial map. -/
def tupleSSetMap (f : E → F) : tupleSSet E ⟶ tupleSSet F where
  app _ := ↾fun v => f ∘ v

abbrev tupleChainMap (f : E → F) : tupleChains E ⟶ tupleChains F :=
  SSet.chainComplexMap (tupleSSetMap f) (ModuleCat.of ℤ ℤ)

@[simp] theorem tupleGen_map (f : E → F) {n : ℕ} (v : Fin (n+1) → E) :
    tupleGen v ≫ (tupleChainMap f).f n = tupleGen (f ∘ v) := by
  exact SSet.ι_chainComplexMap_f (X := tupleSSet E) (Y := tupleSSet F)
    (f := tupleSSetMap f) (R := ModuleCat.of ℤ ℤ) (x := v)

@[simp] theorem tupleGen_map_assoc : type_of% (reassoc_of% @tupleGen_map) :=
  @(reassoc_of% @tupleGen_map)

theorem tupleCone_map (f : E → F) (p : E) (n : ℕ) :
    tupleCone p n ≫ (tupleChainMap f).f (n+1) =
      (tupleChainMap f).f n ≫ tupleCone (f p) n := by
  apply tupleChains_hom_ext
  intro v
  simp only [← Category.assoc, tupleGen_cone, tupleGen_map, Fin.comp_cons]

theorem tupleCone_map_assoc : type_of% (reassoc_of% @tupleCone_map) :=
  @(reassoc_of% @tupleCone_map)

/-- Naturality of subdivision for center-preserving vertex maps. -/
theorem tupleSubdivisionMap_naturality
    (b : ∀ n : ℕ, (Fin (n+2) → E) → E)
    (c : ∀ n : ℕ, (Fin (n+2) → F) → F)
    (f : E → F) (hb : ∀ n v, f (b n v) = c n (f ∘ v)) (n : ℕ) :
    tupleSubdivisionMap b n ≫ (tupleChainMap f).f n =
      (tupleChainMap f).f n ≫ tupleSubdivisionMap c n := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply tupleChains_hom_ext
    intro v
    rw [← Category.assoc, tupleGen_subdivision_succ]
    simp only [Category.assoc, tupleCone_map, hb]
    rw [← Category.assoc (tupleSubdivisionMap b n), ih]
    simp only [Category.assoc, ← (tupleChainMap f).comm_assoc (n+1) n]
    simp only [tupleGen_map_assoc, tupleGen_subdivision_succ]

theorem tupleSubdivisionMap_naturality_assoc : type_of% (reassoc_of% @tupleSubdivisionMap_naturality) :=
  @(reassoc_of% @tupleSubdivisionMap_naturality)

/-- The explicit subdivision homotopy has the same naturality. -/
theorem tupleSubdivisionPrism_naturality
    (b : ∀ n : ℕ, (Fin (n+2) → E) → E)
    (c : ∀ n : ℕ, (Fin (n+2) → F) → F)
    (f : E → F) (hb : ∀ n v, f (b n v) = c n (f ∘ v)) (n : ℕ) :
    tupleSubdivisionPrism b n ≫ (tupleChainMap f).f (n+1) =
      (tupleChainMap f).f n ≫ tupleSubdivisionPrism c n := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply tupleChains_hom_ext
    intro v
    rw [← Category.assoc, tupleGen_prism_succ, Category.assoc, tupleCone_map, hb]
    rw [← Category.assoc]
    simp only [Preadditive.sub_comp, Category.assoc,
      tupleSubdivisionMap_naturality b c f hb, ih]
    simp only [← (tupleChainMap f).comm_assoc (n+1) n]
    simp only [tupleGen_map_assoc, tupleGen_subdivision_succ, tupleGen_subdivision_succ_assoc, Category.assoc, tupleGen_prism_succ,
      Preadditive.sub_comp, Category.assoc]

theorem tupleSubdivisionPrism_naturality_assoc : type_of% (reassoc_of% @tupleSubdivisionPrism_naturality) :=
  @(reassoc_of% @tupleSubdivisionPrism_naturality)

end

open CategoryTheory Limits AlgebraicTopology Simplicial
section
variable {E F : Type}

/-- Integral chains spanned by tuples satisfying a specified support condition. -/
def tupleChainSpan {n : ℕ} (P : (Fin (n+1) → E) → Prop) :
    Submodule ℤ ((tupleChains E).X n) :=
  Submodule.span ℤ {c | ∃ v, P v ∧ c = tupleGen v (1 : ℤ)}

theorem tupleGen_mem_span {n : ℕ} {P : (Fin (n+1) → E) → Prop}
    (v : Fin (n+1) → E) (hv : P v) : tupleGen v (1 : ℤ) ∈ tupleChainSpan P :=
  Submodule.subset_span ⟨v, hv, rfl⟩

/-- To control a linear operator on supported chains, it suffices to control
each supported generator. -/
theorem tupleChainSpan_map {n m : ℕ} {P : (Fin (n+1) → E) → Prop}
    {Q : (Fin (m+1) → F) → Prop}
    (L : (tupleChains E).X n ⟶ (tupleChains F).X m)
    (hL : ∀ v, P v → L (tupleGen v (1 : ℤ)) ∈ tupleChainSpan Q)
    {c : (tupleChains E).X n} (hc : c ∈ tupleChainSpan P) : L c ∈ tupleChainSpan Q := by
  have h : tupleChainSpan P ≤ (tupleChainSpan Q).comap L.hom := by
    apply Submodule.span_le.mpr
    rintro c ⟨v, hv, rfl⟩
    exact hL v hv
  exact h hc

theorem tupleChainSpan_mono {n : ℕ} {P Q : (Fin (n+1) → E) → Prop}
    (h : ∀ v, P v → Q v) : tupleChainSpan P ≤ tupleChainSpan Q := by
  apply Submodule.span_le.mpr
  rintro c ⟨v, hv, rfl⟩
  exact tupleGen_mem_span v (h v hv)

/-- Coning preserves the support condition exactly when prepending its
vertex preserves the generator condition. -/
theorem tupleCone_mem_span {n : ℕ} (p : E)
    {P : (Fin (n+1) → E) → Prop} {Q : (Fin (n+2) → E) → Prop}
    (h : ∀ v, P v → Q (Fin.cons p v))
    {c : (tupleChains E).X n} (hc : c ∈ tupleChainSpan P) :
    tupleCone p n c ∈ tupleChainSpan Q := by
  apply tupleChainSpan_map (tupleCone p n) (fun v hv => ?_) hc
  change (tupleGen v ≫ tupleCone p n) (1 : ℤ) ∈ _
  rw [tupleGen_cone]
  exact tupleGen_mem_span _ (h v hv)

/-- The recursive subdivision formula evaluated as an actual chain. -/
theorem tupleSubdivision_gen_value (b : ∀ n : ℕ, (Fin (n+2) → E) → E)
    {n : ℕ} (v : Fin (n+2) → E) :
    tupleSubdivisionMap b (n+1) (tupleGen v (1 : ℤ)) =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val •
        tupleCone (b n v) n (tupleSubdivisionMap b n (tupleGen (v ∘ i.succAbove) (1 : ℤ))) := by
  change (tupleGen v ≫ tupleSubdivisionMap b (n+1)) (1 : ℤ) = _
  rw [tupleGen_subdivision_succ, ← Category.assoc, ← Category.assoc, tupleGen_d]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp]
  change ((∑ i : Fin (n+2), (-1 : ℤ)^i.val •
    (tupleGen (v ∘ i.succAbove) ≫ tupleSubdivisionMap b n ≫ tupleCone (b n v) n)).hom) (1 : ℤ) = _
  simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply,
    ModuleCat.hom_comp]

  apply Finset.sum_congr rfl
  intro i hi
  rfl

end




section
open CategoryTheory Limits AlgebraicTopology Simplicial

/-- Affine interpolation of vertices in an actual standard simplex. -/
def simplexCombination {ι κ : Type} [Fintype ι] [Fintype κ]
    (v : ι → stdSimplex ℝ κ) (t : stdSimplex ℝ ι) : stdSimplex ℝ κ :=
  ⟨∑ i, t.val i • (v i).val,
    (convex_stdSimplex ℝ κ).sum_mem (fun i _ => t.2.1 i)
      t.2.2 (fun i _ => (v i).property)⟩

@[simp]
theorem simplexCombination_coe {ι κ : Type} [Fintype ι] [Fintype κ]
    (v : ι → stdSimplex ℝ κ) (t : stdSimplex ℝ ι) :
    (simplexCombination v t).val = ∑ index, t.val index • (v index).val := rfl

/-- Interpolation is continuous in the barycentric coordinates. -/
def simplexCombinationMap {ι κ : Type} [Fintype ι] [Fintype κ]
    (v : ι → stdSimplex ℝ κ) : C(stdSimplex ℝ ι, stdSimplex ℝ κ) :=
  ⟨simplexCombination v, by
    apply (Topology.IsEmbedding.subtypeVal.isInducing.continuous_iff).mpr
    change Continuous (fun point => (simplexCombination v point).val)
    simp only [simplexCombination_coe]
    apply continuous_finsetSum
    intro index _
    exact ((continuous_apply index).comp continuous_subtype_val).smul continuous_const⟩

@[simp]
theorem simplexCombination_vertex {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (v : ι → stdSimplex ℝ κ) (i : ι) :
    simplexCombination v (stdSimplex.single i) = v i := by
  apply Subtype.ext
  simp only [simplexCombination_coe, Pi.single_apply, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

@[simp]
theorem simplexCombination_vertices {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : stdSimplex ℝ ι) : simplexCombination stdSimplex.single t = t := by
  apply Subtype.ext
  funext j
  simp only [simplexCombination_coe, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [Ne.symm hi]
  · simp

/-- Interpolation intertwines vertex reindexing with the genuine
standard-simplex map, including all cofaces. -/
theorem simplexCombination_reindex {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (v : κ → stdSimplex ℝ μ) (f : ι → κ) (t : stdSimplex ℝ ι) :
    simplexCombination (v ∘ f) t = simplexCombination v (stdSimplex.map f t) := by
  classical
  apply Subtype.ext
  rw [simplexCombination_coe, simplexCombination_coe]
  change (∑ i, t.val i • (v (f i)).val) =
    ∑ j, (FunOnFinite.linearMap ℝ ℝ f t.val) j • (v j).val
  simp only [FunOnFinite.linearMap_apply_apply]
  simp_rw [Finset.sum_smul]
  trans ∑ j, ∑ i ∈ Finset.univ.filter (fun i' => f i' = j), t.val i • (v (f i)).val
  · exact (Finset.sum_fiberwise Finset.univ f _).symm
  · apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]

/-- Affine maps of the target simplex commute with interpolation. -/
theorem simplexCombination_map {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (v : ι → stdSimplex ℝ κ) (f : κ → μ) (t : stdSimplex ℝ ι) :
    stdSimplex.map f (simplexCombination v t) =
      simplexCombination (stdSimplex.map f ∘ v) t := by
  apply Subtype.ext
  change FunOnFinite.linearMap ℝ ℝ f (simplexCombination v t).val =
    (simplexCombination (stdSimplex.map f ∘ v) t).val
  rw [simplexCombination_coe, simplexCombination_coe, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact map_smul (FunOnFinite.linearMap ℝ ℝ f) _ _

/-- Barycenter of a tuple in the ambient standard simplex. -/
def simplexTupleCenter {κ : Type} [Fintype κ] (n : ℕ)
    (v : Fin (n+2) → stdSimplex ℝ κ) : stdSimplex ℝ κ :=
  simplexCombination v stdSimplex.barycenter

@[simp]
theorem simplexTupleCenter_map {κ μ : Type} [Fintype κ] [Fintype μ]
    (f : κ → μ) (n : ℕ) (v : Fin (n+2) → stdSimplex ℝ κ) :
    stdSimplex.map f (simplexTupleCenter n v) =
      simplexTupleCenter n (stdSimplex.map f ∘ v) :=
  simplexCombination_map v f _

/-- A convex combination stays within any common distance bound from a point. -/
theorem simplexCombination_dist_le {ι κ : Type} [Fintype ι] [Fintype κ]
    (v : ι → stdSimplex ℝ κ) (t : stdSimplex ℝ ι) (p : stdSimplex ℝ κ)
    (D : ℝ) (hv : ∀ i, dist (v i) p ≤ D) :
    dist (simplexCombination v t) p ≤ D := by
  have he : (simplexCombination v t).val - p.val =
      ∑ i, t.val i • ((v i).val - p.val) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, t.2.2, one_smul,
      simplexCombination_coe]
  change ‖(simplexCombination v t).val - p.val‖ ≤ D
  rw [he]
  calc
    ‖∑ i, t.val i • ((v i).val - p.val)‖ ≤
      ∑ i, ‖t.val i • ((v i).val - p.val)‖ := norm_sum_le _ _
    _ = ∑ i, t.val i * dist (v i) p := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (t.2.1 i)]
      rfl
    _ ≤ ∑ i, t.val i * D :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hv i) (t.2.1 i))
    _ = D := by rw [← Finset.sum_mul, t.2.2, one_mul]

/-- Affine interpolation cannot increase a bound on pairwise vertex distances. -/
theorem simplexCombination_pair_dist_le {ι κ : Type} [Fintype ι] [Fintype κ]
    (v : ι → stdSimplex ℝ κ) (s t : stdSimplex ℝ ι)
    (D : ℝ) (hv : ∀ i j, dist (v i) (v j) ≤ D) :
    dist (simplexCombination v s) (simplexCombination v t) ≤ D := by
  apply simplexCombination_dist_le
  intro i
  rw [dist_comm]
  exact simplexCombination_dist_le v t (v i) D (fun j => hv j i)

/-- Averaging N vertices has distance at most (N-1)/N times the original
mesh from every vertex. This includes repeated vertices. -/
theorem simplexTupleCenter_vertex_dist_le {κ : Type} [Fintype κ]
    (n : ℕ) (v : Fin (n+2) → stdSimplex ℝ κ) (D : ℝ)
    (hv : ∀ i j, dist (v i) (v j) ≤ D) (j : Fin (n+2)) :
    dist (simplexTupleCenter n v) (v j) ≤ ((n+1 : ℝ) / (n+2)) * D := by
  have hn : (0 : ℝ) < n+2 := by positivity
  have he : (simplexTupleCenter n v).val - (v j).val =
      (n+2 : ℝ)⁻¹ • ∑ i, ((v i).val - (v j).val) := by
    simp only [simplexTupleCenter, simplexCombination_coe, stdSimplex.weights_barycenter_apply, Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat]
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, smul_sub,
      Finset.sum_const, Finset.card_univ]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    simp [ne_of_gt hn]
  change ‖(simplexTupleCenter n v).val - (v j).val‖ ≤ _
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le)]
  have hsum : ‖∑ i, ((v i).val - (v j).val)‖ ≤ (n+1 : ℝ) * D := by
    calc
      ‖∑ i, ((v i).val - (v j).val)‖ ≤
        ∑ i, ‖(v i).val - (v j).val‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin (n+2), if i = j then 0 else D := by
        apply Finset.sum_le_sum
        intro i hi
        by_cases h : i = j
        · subst i; simp
        · have distance_bound : ‖(v i).val - (v j).val‖ ≤ D := hv i j
          simpa [h] using distance_bound
      _ = (n+1 : ℝ) * D := by
        have hh (i : Fin (n+2)) : (if i = j then 0 else D) = D - (if i = j then D else 0) := by
          split_ifs <;> simp
        simp_rw [hh]
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
        ring
  calc
    (n+2 : ℝ)⁻¹ * ‖∑ i, ((v i).val - (v j).val)‖ ≤ (n+2 : ℝ)⁻¹ * ((n+1) * D) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn.le)
    _ = _ := by ring

/-- Every point of the old affine simplex is close to its barycenter with
the strict dimension-dependent contraction factor. -/
theorem simplexTupleCenter_combination_dist_le {κ : Type} [Fintype κ]
    (n : ℕ) (v : Fin (n+2) → stdSimplex ℝ κ) (t : stdSimplex ℝ (Fin (n+2)))
    (D : ℝ) (hv : ∀ i j, dist (v i) (v j) ≤ D) :
    dist (simplexTupleCenter n v) (simplexCombination v t) ≤ ((n+1 : ℝ) / (n+2)) * D := by
  rw [dist_comm]
  exact simplexCombination_dist_le v t _ _ (fun i => by
    rw [dist_comm]
    exact simplexTupleCenter_vertex_dist_le n v D hv i)

abbrev standardSimplexSpace (k : ℕ) : TopCat.{0} :=
  TopCat.of (stdSimplex ℝ (Fin (k+1)))

/-- A continuous simplex as an element of the library singular set. -/
def singularSimplexOfMap {X : TopCat.{0}} {n : ℕ}
    (f : C(stdSimplex ℝ (Fin (n+1)), X)) : (TopCat.toSSet.obj X) _⦋n⦌ :=
  (TopCat.toSSetObjEquiv X _).symm f

abbrev singularGen {X : TopCat.{0}} {n : ℕ} (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    ModuleCat.of ℤ ℤ ⟶ (integralSingularChains.obj X).X n :=
  (TopCat.toSSet.obj X).ιChainComplex σ

/-- Maps from singular chains are determined by their values on singular simplices. -/
theorem singularChains_hom_ext {X : TopCat.{0}} {n : ℕ} {T : ModuleCat.{0} ℤ}
    {f g : (integralSingularChains.obj X).X n ⟶ T}
    (h : ∀ σ : (TopCat.toSSet.obj X) _⦋n⦌, singularGen σ ≫ f = singularGen σ ≫ g) :
    f = g := SSet.chainComplex_hom_ext h

/-- Interpolation into actual singular simplices, in every degree. -/
def simplexAffineSSet (k : ℕ) :
    tupleSSet (stdSimplex ℝ (Fin (k+1))) ⟶ TopCat.toSSet.obj (standardSimplexSpace k) where
  app n := ↾fun v => singularSimplexOfMap (simplexCombinationMap v)
  naturality {a b} f := by
    apply ConcreteCategory.hom_ext
    intro v
    apply (TopCat.toSSetObjEquiv _ b).injective
    apply ContinuousMap.ext
    intro t
    change simplexCombination (v ∘ f.unop.toOrderHom) t =
      simplexCombination v (stdSimplex.map f.unop.toOrderHom t)
    exact simplexCombination_reindex v f.unop.toOrderHom t

abbrev simplexAffineChains (k : ℕ) :
    tupleChains (stdSimplex ℝ (Fin (k+1))) ⟶
      integralSingularChains.obj (standardSimplexSpace k) :=
  SSet.chainComplexMap (simplexAffineSSet k) (ModuleCat.of ℤ ℤ)

@[simp] theorem tupleGen_affine {k n : ℕ} (v : Fin (n+1) → stdSimplex ℝ (Fin (k+1))) :
    tupleGen v ≫ (simplexAffineChains k).f n =
      singularGen (singularSimplexOfMap (simplexCombinationMap v)) :=
  SSet.ι_chainComplexMap_f (X := tupleSSet _) (Y := TopCat.toSSet.obj _)
    (f := simplexAffineSSet k) (R := ModuleCat.of ℤ ℤ) (x := v)

@[simp] theorem tupleGen_affine_assoc : type_of% (reassoc_of% @tupleGen_affine) :=
  @(reassoc_of% @tupleGen_affine)

def standardSimplexMap {k l : ℕ} (f : Fin (k+1) → Fin (l+1)) :
    standardSimplexSpace k ⟶ standardSimplexSpace l :=
  TopCat.ofHom ⟨stdSimplex.map f, stdSimplex.continuous_map (S := ℝ) f⟩

/-- Interpolation is natural in affine maps of ambient simplex coordinates. -/
theorem simplexAffineSSet_naturality {k l : ℕ} (f : Fin (k+1) → Fin (l+1)) :
    tupleSSetMap (stdSimplex.map f) ≫ simplexAffineSSet l =
      simplexAffineSSet k ≫ TopCat.toSSet.map (standardSimplexMap f) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro v
  apply (TopCat.toSSetObjEquiv _ n).injective
  apply ContinuousMap.ext
  intro t
  change simplexCombination (stdSimplex.map f ∘ v) t =
    stdSimplex.map f (simplexCombination v t)
  exact (simplexCombination_map v f t).symm

theorem simplexAffineChains_naturality {k l : ℕ} (f : Fin (k+1) → Fin (l+1)) :
    tupleChainMap (stdSimplex.map f) ≫ simplexAffineChains l =
      simplexAffineChains k ≫ integralSingularChains.map (standardSimplexMap f) := by
  change integralSimplicialChains.map _ ≫ integralSimplicialChains.map _ =
    integralSimplicialChains.map _ ≫ integralSimplicialChains.map _
  rw [← Functor.map_comp, ← Functor.map_comp, simplexAffineSSet_naturality]

theorem simplexAffineChains_naturality_assoc : type_of% (reassoc_of% @simplexAffineChains_naturality) :=
  @(reassoc_of% @simplexAffineChains_naturality)

/-- The identity simplex is the interpolation of its actual vertices. -/
@[simp] theorem tupleGen_vertices_affine (n : ℕ) :
    tupleGen (stdSimplex.single (R := ℝ) (X := Fin (n+1))) ≫ (simplexAffineChains n).f n =
      singularGen (singularSimplexOfMap (ContinuousMap.id _)) := by
  rw [tupleGen_affine]
  congr 2
  apply ContinuousMap.ext
  intro t
  exact simplexCombination_vertices t

@[simp] theorem tupleGen_vertices_affine_assoc : type_of% (reassoc_of% @tupleGen_vertices_affine) :=
  @(reassoc_of% @tupleGen_vertices_affine)

end

open CategoryTheory Limits AlgebraicTopology Simplicial
section

/-- Barycentric subdivision followed by actual affine singular interpolation. -/
def simplexSubdivisionChains (k : ℕ) :
    tupleChains (stdSimplex ℝ (Fin (k+1))) ⟶
      integralSingularChains.obj (standardSimplexSpace k) :=
  tupleSubdivision simplexTupleCenter ≫ simplexAffineChains k

/-- The corresponding interpolated chain homotopy components. -/
def simplexSubdivisionPrism (k n : ℕ) :
    (tupleChains (stdSimplex ℝ (Fin (k+1)))).X n ⟶
      (integralSingularChains.obj (standardSimplexSpace k)).X (n+1) :=
  tupleSubdivisionPrism simplexTupleCenter n ≫ (simplexAffineChains k).f (n+1)

theorem simplexSubdivisionChains_naturality {k l : ℕ} (f : Fin (k+1) → Fin (l+1)) :
    tupleChainMap (stdSimplex.map f) ≫ simplexSubdivisionChains l =
      simplexSubdivisionChains k ≫ integralSingularChains.map (standardSimplexMap f) := by
  apply HomologicalComplex.Hom.ext
  funext n
  change (tupleChainMap (stdSimplex.map f)).f n ≫
      tupleSubdivisionMap simplexTupleCenter n ≫ (simplexAffineChains l).f n =
    (tupleSubdivisionMap simplexTupleCenter n ≫ (simplexAffineChains k).f n) ≫ _
  rw [← Category.assoc, ← tupleSubdivisionMap_naturality _ _ _ (simplexTupleCenter_map f)]
  rw [Category.assoc]
  have h := congrArg (fun g => g.f n) (simplexAffineChains_naturality f)
  change _ ≫ _ = _ ≫ _ at h
  rw [h, Category.assoc]

theorem simplexSubdivisionChains_naturality_assoc : type_of% (reassoc_of% @simplexSubdivisionChains_naturality) :=
  @(reassoc_of% @simplexSubdivisionChains_naturality)

theorem simplexSubdivisionPrism_naturality {k l : ℕ} (f : Fin (k+1) → Fin (l+1)) (n : ℕ) :
    (tupleChainMap (stdSimplex.map f)).f n ≫ simplexSubdivisionPrism l n =
      simplexSubdivisionPrism k n ≫ (integralSingularChains.map (standardSimplexMap f)).f (n+1) := by
  unfold simplexSubdivisionPrism
  rw [← Category.assoc, ← tupleSubdivisionPrism_naturality _ _ _ (simplexTupleCenter_map f)]
  rw [Category.assoc]
  have h := congrArg (fun g => g.f (n+1)) (simplexAffineChains_naturality f)
  change _ ≫ _ = _ ≫ _ at h
  rw [h, Category.assoc]

theorem simplexSubdivisionPrism_naturality_assoc : type_of% (reassoc_of% @simplexSubdivisionPrism_naturality) :=
  @(reassoc_of% @simplexSubdivisionPrism_naturality)

/-- The subdivided universal identity simplex, as a chain in that same simplex. -/
def universalSubdivision (n : ℕ) : ModuleCat.of ℤ ℤ ⟶
    (integralSingularChains.obj (standardSimplexSpace n)).X n :=
  tupleGen stdSimplex.single ≫ (simplexSubdivisionChains n).f n

def universalSubdivisionPrism (n : ℕ) : ModuleCat.of ℤ ℤ ⟶
    (integralSingularChains.obj (standardSimplexSpace n)).X (n+1) :=
  tupleGen stdSimplex.single ≫ simplexSubdivisionPrism n n

theorem universalSubdivision_boundary (n : ℕ) :
    universalSubdivision (n+1) ≫ (integralSingularChains.obj (standardSimplexSpace (n+1))).d (n+1) n =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val •
        (universalSubdivision n ≫ (integralSingularChains.map (standardSimplexMap i.succAbove)).f n) := by
  unfold universalSubdivision
  rw [Category.assoc, (simplexSubdivisionChains (n+1)).comm, ← Category.assoc, tupleGen_d]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, Category.assoc]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  have h := congrArg (fun g => g.f n) (simplexSubdivisionChains_naturality i.succAbove)
  change _ ≫ _ = _ ≫ _ at h
  rw [← h, ← Category.assoc, tupleGen_map]
  have hv : (stdSimplex.single (R := ℝ)) ∘ i.succAbove =
      stdSimplex.map i.succAbove ∘ stdSimplex.single := by
    funext j
    exact (stdSimplex.map_single j i.succAbove).symm
  rw [hv]

theorem universalSubdivision_boundary_assoc : type_of% (reassoc_of% @universalSubdivision_boundary) :=
  @(reassoc_of% @universalSubdivision_boundary)

@[simp]
theorem universalSubdivision_zero :
    universalSubdivision 0 = singularGen (singularSimplexOfMap (ContinuousMap.id _)) := by
  change tupleGen stdSimplex.single ≫ tupleSubdivisionMap simplexTupleCenter 0 ≫ _ = _
  rw [tupleSubdivisionMap_zero, Category.id_comp, tupleGen_vertices_affine]

@[simp]
theorem universalSubdivisionPrism_zero : universalSubdivisionPrism 0 = 0 := by
  unfold universalSubdivisionPrism simplexSubdivisionPrism
  rw [tupleSubdivisionPrism_zero, zero_comp, comp_zero]

/-- The boundary of the universal prism includes the lower-dimensional prisms
on every oriented face. -/
theorem universalSubdivisionPrism_boundary (n : ℕ) :
    universalSubdivisionPrism (n+1) ≫
      (integralSingularChains.obj (standardSimplexSpace (n+1))).d (n+2) (n+1) =
      singularGen (singularSimplexOfMap (ContinuousMap.id _)) - universalSubdivision (n+1) -
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val •
        (universalSubdivisionPrism n ≫
          (integralSingularChains.map (standardSimplexMap i.succAbove)).f (n+1)) := by
  unfold universalSubdivisionPrism simplexSubdivisionPrism
  simp only [Category.assoc]
  rw [(simplexAffineChains (n+1)).comm, ← Category.assoc (tupleSubdivisionPrism _ _),
    tupleSubdivisionPrism_equation]
  simp only [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.assoc,
    tupleGen_vertices_affine]
  change _ - universalSubdivision (n+1) - _ = _
  congr 1
  rw [← Category.assoc, tupleGen_d]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  change tupleGen _ ≫ simplexSubdivisionPrism (n+1) n =
    tupleGen _ ≫ simplexSubdivisionPrism n n ≫ _
  rw [← simplexSubdivisionPrism_naturality, ← Category.assoc, tupleGen_map]
  have hv : (stdSimplex.single (R := ℝ)) ∘ i.succAbove =
      stdSimplex.map i.succAbove ∘ stdSimplex.single := by
    funext j
    exact (stdSimplex.map_single j i.succAbove).symm
  rw [hv]

end




section
open CategoryTheory Limits AlgebraicTopology Simplicial

section
variable {κ : Type} [Fintype κ]

/-- The ambient convex hull of a tuple's vertices. -/
def simplexTupleHull {n : ℕ} (v : Fin (n+1) → stdSimplex ℝ κ) : Set (κ → ℝ) :=
  convexHull ℝ (Set.range (fun index => (v index).val))

theorem simplexTupleHull_vertex {n : ℕ} (v : Fin (n+1) → stdSimplex ℝ κ) (i : Fin (n+1)) :
    (v i).val ∈ simplexTupleHull v := subset_convexHull ℝ _ (Set.mem_range_self i)

theorem simplexTupleHull_face {n : ℕ} (v : Fin (n+2) → stdSimplex ℝ κ) (i : Fin (n+2)) :
    simplexTupleHull (v ∘ i.succAbove) ⊆ simplexTupleHull v := by
  apply convexHull_mono
  rintro _ ⟨j, rfl⟩
  exact ⟨i.succAbove j, rfl⟩

theorem simplexTupleCenter_mem_hull {n : ℕ} (v : Fin (n+2) → stdSimplex ℝ κ) :
    (simplexTupleCenter n v).val ∈ simplexTupleHull v := by
  simp only [simplexTupleCenter, simplexCombination_coe]
  apply (convex_convexHull ℝ _).sum_mem
  · intro index _
    exact ((stdSimplex.barycenter : stdSimplex ℝ (Fin (n+2))).2.1 index)
  · exact ((stdSimplex.barycenter : stdSimplex ℝ (Fin (n+2))).2.2)
  · intro index _
    exact simplexTupleHull_vertex v index

/-- The barycenter contraction estimate holds on the entire old convex hull. -/
theorem simplexTupleCenter_hull_dist_le {n : ℕ} (v : Fin (n+2) → stdSimplex ℝ κ)
    (D : ℝ) (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (x : stdSimplex ℝ κ) (hx : x.val ∈ simplexTupleHull v) :
    dist (simplexTupleCenter n v) x ≤ ((n+1 : ℝ)/(n+2))*D := by
  have hs : simplexTupleHull v ⊆
      Metric.closedBall (simplexTupleCenter n v).val (((n+1 : ℝ)/(n+2))*D) := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨i, rfl⟩
    rw [Metric.mem_closedBall, dist_comm]
    exact simplexTupleCenter_vertex_dist_le n v D hv i
  exact (dist_comm _ _).le.trans (hs hx)

/-- Support condition recording both the original hull and the new mesh. -/
def tupleHullMesh {n m : ℕ} (v : Fin (n+1) → stdSimplex ℝ κ) (D : ℝ)
    (w : Fin (m+1) → stdSimplex ℝ κ) : Prop :=
  (∀ i, (w i).val ∈ simplexTupleHull v) ∧ ∀ i j, dist (w i) (w j) ≤ D

/-- Every simplex in one barycentric subdivision has mesh at most n/(n+1)
times the old vertex mesh. Support is expressed in the actual free chain group. -/
theorem tupleSubdivision_mesh (n : ℕ) (v : Fin (n+1) → stdSimplex ℝ κ)
    (D : ℝ) (hD : 0 ≤ D) (hv : ∀ i j, dist (v i) (v j) ≤ D) :
    tupleSubdivisionMap simplexTupleCenter n (tupleGen v (1 : ℤ)) ∈
      tupleChainSpan (tupleHullMesh v (((n : ℝ)/(n+1))*D)) := by
  induction n with
  | zero =>
    rw [tupleSubdivisionMap_zero]
    apply tupleGen_mem_span
    constructor
    · exact simplexTupleHull_vertex v
    · intro i j
      have he : i = j := Fin.ext (by omega)
      simp [he]
  | succ n ih =>
    simp only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
    rw [tupleSubdivision_gen_value]
    apply Submodule.sum_mem
    intro i hi
    refine (tupleChainSpan (tupleHullMesh v (((n+1 : ℝ)/(n+2))*D))).toAddSubgroup.zsmul_mem ?_ ((-1 : ℤ)^i.val)
    apply tupleCone_mem_span (simplexTupleCenter n v) (P := tupleHullMesh (v ∘ i.succAbove) (((n : ℝ)/(n+1))*D))
      (fun w hw => ?_) (ih (v ∘ i.succAbove) (fun a b => hv _ _))
    constructor
    · intro j
      cases j using Fin.cases with
      | zero => exact simplexTupleCenter_mem_hull v
      | succ j => exact simplexTupleHull_face v i (hw.1 j)
    · have hfactor : ((n : ℝ)/(n+1))*D ≤ ((n+1 : ℝ)/(n+2))*D := by
        apply mul_le_mul_of_nonneg_right _ hD
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        nlinarith
      intro a b
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => simp only [dist_self]; positivity
        | succ b =>
          exact simplexTupleCenter_hull_dist_le v D hv (w b) (simplexTupleHull_face v i (hw.1 b))
      | succ a =>
        cases b using Fin.cases with
        | zero =>
          rw [dist_comm]
          exact simplexTupleCenter_hull_dist_le v D hv (w a) (simplexTupleHull_face v i (hw.1 a))
        | succ b => exact (hw.2 a b).trans hfactor

end

section

/-- The actual map represented by a singular simplex, with unlifted domain. -/
def singularSimplexTopMap {X : TopCat.{0}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) : standardSimplexSpace n ⟶ X :=
  TopCat.ofHom (TopCat.toSSetObjEquiv X _ σ)

@[simp] theorem singularGen_map {X Y : TopCat.{0}} (f : X ⟶ Y) {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    singularGen σ ≫ (integralSingularChains.map f).f n =
      singularGen ((TopCat.toSSet.map f).app _ σ) :=
  SSet.ι_chainComplexMap_f (X := TopCat.toSSet.obj X) (Y := TopCat.toSSet.obj Y)
    (f := TopCat.toSSet.map f) (R := ModuleCat.of ℤ ℤ) (x := σ)

@[simp] theorem singularGen_map_assoc : type_of% (reassoc_of% @singularGen_map) :=
  @(reassoc_of% @singularGen_map)

theorem singularGen_boundary {X : TopCat.{0}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n+1⦌) :
    singularGen σ ≫ (integralSingularChains.obj X).d (n+1) n =
      ∑ i : Fin (n+2), (-1 : ℤ)^i.val • singularGen ((TopCat.toSSet.obj X).δ i σ) :=
  SSet.ιChainComplex_d (X := TopCat.toSSet.obj X) (R := ModuleCat.of ℤ ℤ) (x := σ)

theorem singularGen_boundary_assoc : type_of% (reassoc_of% @singularGen_boundary) :=
  @(reassoc_of% @singularGen_boundary)

@[simp]
theorem singularSimplexTopMap_face {X : TopCat.{0}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n+1⦌) (i : Fin (n+2)) :
    singularSimplexTopMap ((TopCat.toSSet.obj X).δ i σ) =
      standardSimplexMap i.succAbove ≫ singularSimplexTopMap σ := rfl

@[simp]
theorem singularSimplexTopMap_map {X Y : TopCat.{0}} (f : X ⟶ Y) {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    singularSimplexTopMap ((TopCat.toSSet.map f).app _ σ) = singularSimplexTopMap σ ≫ f := rfl

@[simp] theorem singularGen_identity_map {X : TopCat.{0}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    singularGen (singularSimplexOfMap (ContinuousMap.id _)) ≫
      (integralSingularChains.map (singularSimplexTopMap σ)).f n = singularGen σ := by
  rw [singularGen_map]
  congr 1

@[simp] theorem singularGen_identity_map_assoc : type_of% (reassoc_of% @singularGen_identity_map) :=
  @(reassoc_of% @singularGen_identity_map)

/-- Barycentric subdivision on the existing integral singular chains. -/
def singularSubdivisionMap (X : TopCat.{0}) (n : ℕ) :
    (integralSingularChains.obj X).X n ⟶ (integralSingularChains.obj X).X n :=
  Sigma.desc (fun σ => universalSubdivision n ≫
    (integralSingularChains.map (singularSimplexTopMap σ)).f n)

@[simp] theorem singularGen_subdivision {X : TopCat.{0}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    singularGen σ ≫ singularSubdivisionMap X n = universalSubdivision n ≫
      (integralSingularChains.map (singularSimplexTopMap σ)).f n := by
  exact Sigma.ι_desc _ _

@[simp] theorem singularGen_subdivision_assoc : type_of% (reassoc_of% @singularGen_subdivision) :=
  @(reassoc_of% @singularGen_subdivision)

theorem singularSubdivisionMap_d (X : TopCat.{0}) (n : ℕ) :
    singularSubdivisionMap X (n+1) ≫ (integralSingularChains.obj X).d (n+1) n =
      (integralSingularChains.obj X).d (n+1) n ≫ singularSubdivisionMap X n := by
  apply singularChains_hom_ext
  intro σ
  rw [← Category.assoc, singularGen_subdivision, Category.assoc,
    (integralSingularChains.map (singularSimplexTopMap σ)).comm,
    ← Category.assoc, universalSubdivision_boundary]
  rw [← Category.assoc, singularGen_boundary]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, singularGen_subdivision,
    singularSimplexTopMap_face, Functor.map_comp, HomologicalComplex.comp_f, Category.assoc]

theorem singularSubdivisionMap_d_assoc : type_of% (reassoc_of% @singularSubdivisionMap_d) :=
  @(reassoc_of% @singularSubdivisionMap_d)

/-- Constructed chain endomorphism, with no subdivision or excision hypothesis. -/
def singularSubdivision (X : TopCat.{0}) :
    integralSingularChains.obj X ⟶ integralSingularChains.obj X :=
  ChainComplex.ofHom (singularSubdivisionMap X) (singularSubdivisionMap_d X)

theorem singularSubdivision_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) :
    integralSingularChains.map f ≫ singularSubdivision Y =
      singularSubdivision X ≫ integralSingularChains.map f := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply singularChains_hom_ext
  intro σ
  change singularGen σ ≫ (integralSingularChains.map f).f n ≫ singularSubdivisionMap Y n =
    singularGen σ ≫ singularSubdivisionMap X n ≫ (integralSingularChains.map f).f n
  simp only [singularGen_map_assoc, singularGen_subdivision, singularGen_subdivision_assoc,
    singularSimplexTopMap_map, Functor.map_comp, HomologicalComplex.comp_f]

theorem singularSubdivision_naturality_assoc : type_of% (reassoc_of% @singularSubdivision_naturality) :=
  @(reassoc_of% @singularSubdivision_naturality)

/-- The universal prism transported along each actual singular simplex. -/
def singularSubdivisionPrism (X : TopCat.{0}) (n : ℕ) :
    (integralSingularChains.obj X).X n ⟶ (integralSingularChains.obj X).X (n+1) :=
  Sigma.desc (fun σ => universalSubdivisionPrism n ≫
    (integralSingularChains.map (singularSimplexTopMap σ)).f (n+1))

@[simp] theorem singularGen_prism {X : TopCat.{0}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    singularGen σ ≫ singularSubdivisionPrism X n = universalSubdivisionPrism n ≫
      (integralSingularChains.map (singularSimplexTopMap σ)).f (n+1) := by
  exact Sigma.ι_desc _ _

@[simp] theorem singularGen_prism_assoc : type_of% (reassoc_of% @singularGen_prism) :=
  @(reassoc_of% @singularGen_prism)

@[simp]
theorem singularSubdivisionPrism_zero (X : TopCat.{0}) : singularSubdivisionPrism X 0 = 0 := by
  apply singularChains_hom_ext
  intro σ
  rw [singularGen_prism, universalSubdivisionPrism_zero]
  simp only [zero_comp, comp_zero]

@[simp]
theorem singularSubdivisionMap_zero (X : TopCat.{0}) : singularSubdivisionMap X 0 = 𝟙 _ := by
  apply singularChains_hom_ext
  intro σ
  rw [singularGen_subdivision, universalSubdivision_zero, singularGen_identity_map]
  exact (Category.comp_id _).symm

/-- The chain homotopy equation on actual singular chains in all positive degrees. -/
theorem singularSubdivisionPrism_equation (X : TopCat.{0}) (n : ℕ) :
    singularSubdivisionPrism X (n+1) ≫ (integralSingularChains.obj X).d (n+2) (n+1) =
      𝟙 _ - singularSubdivisionMap X (n+1) -
      (integralSingularChains.obj X).d (n+1) n ≫ singularSubdivisionPrism X n := by
  apply singularChains_hom_ext
  intro σ
  rw [← Category.assoc, singularGen_prism, Category.assoc,
    (integralSingularChains.map (singularSimplexTopMap σ)).comm,
    ← Category.assoc, universalSubdivisionPrism_boundary]
  simp only [Preadditive.sub_comp, Preadditive.comp_sub,
    singularGen_identity_map, singularGen_subdivision]
  congr 1
  rw [← Category.assoc, singularGen_boundary]
  simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, singularGen_prism,
    singularSimplexTopMap_face, Functor.map_comp, HomologicalComplex.comp_f, Category.assoc]

/-- An explicit homotopy between the identity and barycentric subdivision. -/
def singularSubdivisionHomotopy (X : TopCat.{0}) :
    Homotopy (𝟙 (integralSingularChains.obj X)) (singularSubdivision X) :=
  chainHomotopyOfComponents _ _ (singularSubdivisionPrism X)
    (by simp [singularSubdivision]) (fun n => by
      change 𝟙 _ = _ + _ + singularSubdivisionMap X (n+1)
      rw [singularSubdivisionPrism_equation]
      abel)

theorem singularSubdivisionPrism_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :
    (integralSingularChains.map f).f n ≫ singularSubdivisionPrism Y n =
      singularSubdivisionPrism X n ≫ (integralSingularChains.map f).f (n+1) := by
  apply singularChains_hom_ext
  intro σ
  simp only [singularGen_map_assoc, singularGen_prism, singularGen_prism_assoc,
    singularSimplexTopMap_map, Functor.map_comp, HomologicalComplex.comp_f]

theorem singularSubdivisionPrism_naturality_assoc : type_of% (reassoc_of% @singularSubdivisionPrism_naturality) :=
  @(reassoc_of% @singularSubdivisionPrism_naturality)

/-- Subdivision acts as the identity on actual integral singular homology. -/
theorem singularSubdivision_homologyMap (X : TopCat.{0}) (n : ℕ) :
    HomologicalComplex.homologyMap (singularSubdivision X) n = 𝟙 _ := by
  rw [← (singularSubdivisionHomotopy X).homologyMap_eq, HomologicalComplex.homologyMap_id]

variable {X : Type} [TopologicalSpace X] (U V : Set X)

/-- Every singular simplex inside the image of a small simplex remains small.
The statement uses the entire simplex image, so it also controls the prism. -/
theorem smallSimplex_carrier {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    SSet.Subcomplex.range (TopCat.toSSet.map (singularSimplexTopMap σ.val)) ≤
      singularSubset U ⊔ singularSubset V := by
  intro m τ hτ
  obtain ⟨η, rfl⟩ := hτ
  have hσ := (mem_smallSingularSet_iff U V _ σ.val).mp σ.property
  rw [mem_smallSingularSet_iff]
  rcases hσ with hσ | hσ
  · left
    intro p
    exact hσ (ULift.up (singularSimplexMap m η p))
  · right
    intro p
    exact hσ (ULift.up (singularSimplexMap m η p))

def smallSimplexCarrier {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    TopCat.toSSet.obj (standardSimplexSpace n) ⟶ smallSingularSet U V :=
  SSet.Subcomplex.lift (TopCat.toSSet.map (singularSimplexTopMap σ.val))
    (smallSimplex_carrier U V σ)

def smallSimplexChains {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    integralSingularChains.obj (standardSimplexSpace n) ⟶ smallSingularChains U V :=
  integralSimplicialChains.map (smallSimplexCarrier U V σ)

@[simp] theorem smallSimplexChains_inclusion {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    smallSimplexChains U V σ ≫ smallSingularChainInclusion U V =
      integralSingularChains.map (singularSimplexTopMap σ.val) := by
  erw [smallSimplexChains, smallSingularChainInclusion, ← Functor.map_comp]
  rfl

@[simp] theorem smallSimplexChains_inclusion_assoc : type_of% (reassoc_of% @smallSimplexChains_inclusion) :=
  @(reassoc_of% @smallSimplexChains_inclusion)

abbrev smallSingularGen {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    ModuleCat.of ℤ ℤ ⟶ (smallSingularChains U V).X n :=
  (smallSingularSet U V).ιChainComplex σ

/-- Maps from small chains are determined by their values on small singular simplices. -/
theorem smallSingularChains_hom_ext {n : ℕ} {T : ModuleCat.{0} ℤ}
    {f g : (smallSingularChains U V).X n ⟶ T}
    (h : ∀ σ : (smallSingularSet U V) _⦋n⦌,
      smallSingularGen U V σ ≫ f = smallSingularGen U V σ ≫ g) : f = g :=
  SSet.chainComplex_hom_ext h

@[simp] theorem smallSingularGen_inclusion {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    smallSingularGen U V σ ≫ (smallSingularChainInclusion U V).f n = singularGen σ.val :=
  SSet.ι_chainComplexMap_f (X := smallSingularSet U V) (Y := TopCat.toSSet.obj _)
    (f := (singularSubset U ⊔ singularSubset V).ι) (R := ModuleCat.of ℤ ℤ) (x := σ)

@[simp] theorem smallSingularGen_inclusion_assoc : type_of% (reassoc_of% @smallSingularGen_inclusion) :=
  @(reassoc_of% @smallSingularGen_inclusion)

/-- Subdivision restricted to the actual small chain groups. -/
def smallSubdivisionMap (n : ℕ) : (smallSingularChains U V).X n ⟶ (smallSingularChains U V).X n :=
  Sigma.desc (fun σ => universalSubdivision n ≫ (smallSimplexChains U V σ).f n)

/-- The prism restricted to the same small chain groups. -/
def smallSubdivisionPrism (n : ℕ) :
    (smallSingularChains U V).X n ⟶ (smallSingularChains U V).X (n+1) :=
  Sigma.desc (fun σ => universalSubdivisionPrism n ≫ (smallSimplexChains U V σ).f (n+1))

@[simp] theorem smallGen_subdivision {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    smallSingularGen U V σ ≫ smallSubdivisionMap U V n =
      universalSubdivision n ≫ (smallSimplexChains U V σ).f n := by
  exact Sigma.ι_desc _ _

@[simp] theorem smallGen_subdivision_assoc : type_of% (reassoc_of% @smallGen_subdivision) :=
  @(reassoc_of% @smallGen_subdivision)

@[simp] theorem smallGen_prism {n : ℕ} (σ : (smallSingularSet U V) _⦋n⦌) :
    smallSingularGen U V σ ≫ smallSubdivisionPrism U V n =
      universalSubdivisionPrism n ≫ (smallSimplexChains U V σ).f (n+1) := by
  exact Sigma.ι_desc _ _

@[simp] theorem smallGen_prism_assoc : type_of% (reassoc_of% @smallGen_prism) :=
  @(reassoc_of% @smallGen_prism)

theorem smallSubdivisionMap_inclusion (n : ℕ) :
    smallSubdivisionMap U V n ≫ (smallSingularChainInclusion U V).f n =
      (smallSingularChainInclusion U V).f n ≫ singularSubdivisionMap (TopCat.of X) n := by
  apply smallSingularChains_hom_ext
  intro σ
  rw [← Category.assoc, smallGen_subdivision, Category.assoc]
  have h := congrArg (fun f => f.f n) (smallSimplexChains_inclusion U V σ)
  change _ ≫ _ = _ at h
  rw [h, smallSingularGen_inclusion_assoc, singularGen_subdivision]

theorem smallSubdivisionMap_inclusion_assoc : type_of% (reassoc_of% @smallSubdivisionMap_inclusion) :=
  @(reassoc_of% @smallSubdivisionMap_inclusion)

theorem smallSubdivisionPrism_inclusion (n : ℕ) :
    smallSubdivisionPrism U V n ≫ (smallSingularChainInclusion U V).f (n+1) =
      (smallSingularChainInclusion U V).f n ≫ singularSubdivisionPrism (TopCat.of X) n := by
  apply smallSingularChains_hom_ext
  intro σ
  rw [← Category.assoc, smallGen_prism, Category.assoc]
  have h := congrArg (fun f => f.f (n+1)) (smallSimplexChains_inclusion U V σ)
  change _ ≫ _ = _ at h
  rw [h, smallSingularGen_inclusion_assoc, singularGen_prism]

theorem smallSubdivisionPrism_inclusion_assoc : type_of% (reassoc_of% @smallSubdivisionPrism_inclusion) :=
  @(reassoc_of% @smallSubdivisionPrism_inclusion)

/-- The restriction remains a chain map, proved by injectivity of inclusion. -/
theorem smallSubdivisionMap_d (n : ℕ) :
    smallSubdivisionMap U V (n+1) ≫ (smallSingularChains U V).d (n+1) n =
      (smallSingularChains U V).d (n+1) n ≫ smallSubdivisionMap U V n := by
  apply (cancel_mono ((smallSingularChainInclusion U V).f n)).mp
  simp only [Category.assoc, ← (smallSingularChainInclusion U V).comm_assoc,
    ← (smallSingularChainInclusion U V).comm, smallSubdivisionMap_inclusion,
    smallSubdivisionMap_inclusion_assoc, singularSubdivisionMap_d]

def smallSubdivision : smallSingularChains U V ⟶ smallSingularChains U V :=
  ChainComplex.ofHom (smallSubdivisionMap U V) (smallSubdivisionMap_d U V)

end

section

/-- Composition of affine interpolations is affine interpolation of the images. -/
theorem simplexCombination_assoc {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    (w : κ → stdSimplex ℝ μ) (v : ι → stdSimplex ℝ κ) (t : stdSimplex ℝ ι) :
    simplexCombination w (simplexCombination v t) =
      simplexCombination (simplexCombination w ∘ v) t := by
  apply Subtype.ext
  funext j
  simp only [simplexCombination_coe, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Function.comp_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))

@[simp]
theorem simplexTupleCenter_combination {ι κ : Type} [Fintype ι] [Fintype κ]
    (w : ι → stdSimplex ℝ κ) (n : ℕ) (v : Fin (n+2) → stdSimplex ℝ ι) :
    simplexCombination w (simplexTupleCenter n v) =
      simplexTupleCenter n (simplexCombination w ∘ v) :=
  simplexCombination_assoc w v _

/-- Naturality of interpolation for all affine simplex maps, not only cofaces. -/
theorem simplexAffineChains_combination {k l : ℕ}
    (v : Fin (k+1) → stdSimplex ℝ (Fin (l+1))) :
    tupleChainMap (simplexCombination v) ≫ simplexAffineChains l =
      simplexAffineChains k ≫ integralSingularChains.map (TopCat.ofHom (simplexCombinationMap v)) := by
  have hs : tupleSSetMap (simplexCombination v) ≫ simplexAffineSSet l =
      simplexAffineSSet k ≫ TopCat.toSSet.map (TopCat.ofHom (simplexCombinationMap v)) := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro w
    apply (TopCat.toSSetObjEquiv _ n).injective
    apply ContinuousMap.ext
    intro t
    change simplexCombination (simplexCombination v ∘ w) t = simplexCombination v (simplexCombination w t)
    exact (simplexCombination_assoc v w t).symm
  change integralSimplicialChains.map _ ≫ integralSimplicialChains.map _ =
    integralSimplicialChains.map _ ≫ integralSimplicialChains.map _
  rw [← Functor.map_comp, ← Functor.map_comp, hs]

/-- Interpolation intertwines tuple subdivision with singular subdivision.
This is needed for iterating the geometric mesh estimate. -/
theorem simplexAffineChains_subdivision (k : ℕ) :
    simplexAffineChains k ≫ singularSubdivision (standardSimplexSpace k) =
      tupleSubdivision simplexTupleCenter ≫ simplexAffineChains k := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply tupleChains_hom_ext
  intro v
  change tupleGen v ≫ (simplexAffineChains k).f n ≫ singularSubdivisionMap _ n =
    tupleGen v ≫ tupleSubdivisionMap simplexTupleCenter n ≫ (simplexAffineChains k).f n
  rw [tupleGen_affine_assoc, singularGen_subdivision]
  change universalSubdivision n ≫
    (integralSingularChains.map (TopCat.ofHom (simplexCombinationMap v))).f n = _
  unfold universalSubdivision simplexSubdivisionChains
  change (tupleGen stdSimplex.single ≫ tupleSubdivisionMap simplexTupleCenter n ≫
    (simplexAffineChains n).f n) ≫ _ = _
  have ha := congrArg (fun f => f.f n) (simplexAffineChains_combination v)
  change _ ≫ _ = _ ≫ _ at ha
  simp only [Category.assoc]
  rw [← ha, ← Category.assoc (tupleSubdivisionMap simplexTupleCenter n),
    tupleSubdivisionMap_naturality _ _ _ (simplexTupleCenter_combination v)]
  simp only [Category.assoc, tupleGen_map_assoc]
  have hv : simplexCombination v ∘ stdSimplex.single = v := by
    funext i
    exact simplexCombination_vertex v i
  rw [hv]

variable {X : Type} [TopologicalSpace X] (U V : Set X)

@[simp]
theorem smallSubdivisionMap_zero : smallSubdivisionMap U V 0 = 𝟙 _ := by
  apply (cancel_mono ((smallSingularChainInclusion U V).f 0)).mp
  rw [smallSubdivisionMap_inclusion, singularSubdivisionMap_zero]
  simp only [Category.comp_id, Category.id_comp]

@[simp]
theorem smallSubdivisionPrism_zero : smallSubdivisionPrism U V 0 = 0 := by
  apply (cancel_mono ((smallSingularChainInclusion U V).f 1)).mp
  rw [smallSubdivisionPrism_inclusion, singularSubdivisionPrism_zero]
  simp only [zero_comp, comp_zero]

/-- The homotopy equation also holds before inclusion into full chains. -/
theorem smallSubdivisionPrism_equation (n : ℕ) :
    smallSubdivisionPrism U V (n+1) ≫ (smallSingularChains U V).d (n+2) (n+1) =
      𝟙 _ - smallSubdivisionMap U V (n+1) -
      (smallSingularChains U V).d (n+1) n ≫ smallSubdivisionPrism U V n := by
  apply (cancel_mono ((smallSingularChainInclusion U V).f (n+1))).mp
  simp only [Preadditive.sub_comp, Category.id_comp, Category.assoc,
    ← (smallSingularChainInclusion U V).comm,
    smallSubdivisionPrism_inclusion_assoc, smallSubdivisionMap_inclusion,
    smallSubdivisionPrism_inclusion, singularSubdivisionPrism_equation,
    Preadditive.comp_sub, Category.comp_id]
  rw [(smallSingularChainInclusion U V).comm_assoc]

def smallSubdivisionHomotopy : Homotopy (𝟙 (smallSingularChains U V)) (smallSubdivision U V) :=
  chainHomotopyOfComponents _ _ (smallSubdivisionPrism U V)
    (by simp [smallSubdivision]) (fun n => by
      change 𝟙 _ = _ + _ + smallSubdivisionMap U V (n+1)
      rw [smallSubdivisionPrism_equation]
      abel)

/-- Small-chain subdivision induces the identity on homology, without any
cover hypothesis. Comparison to full homology still needs eventual smallness. -/
theorem smallSubdivision_homologyMap (n : ℕ) :
    HomologicalComplex.homologyMap (smallSubdivision U V) n = 𝟙 _ := by
  rw [← (smallSubdivisionHomotopy U V).homologyMap_eq, HomologicalComplex.homologyMap_id]

theorem smallSubdivision_inclusion :
    smallSubdivision U V ≫ smallSingularChainInclusion U V =
      smallSingularChainInclusion U V ≫ singularSubdivision (TopCat.of X) := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact smallSubdivisionMap_inclusion U V n

theorem smallSubdivision_inclusion_assoc : type_of% (reassoc_of% @smallSubdivision_inclusion) :=
  @(reassoc_of% @smallSubdivision_inclusion)

end

variable {κ : Type} [Fintype κ]

def tupleMeshSpan (n : ℕ) (D : ℝ) :
    Submodule ℤ ((tupleChains (stdSimplex ℝ κ)).X n) :=
  tupleChainSpan (fun v => ∀ i j, dist (v i) (v j) ≤ D)

/-- Subdivision contracts the mesh of an arbitrary supported affine chain. -/
theorem tupleSubdivision_mem_mesh {n : ℕ} (D : ℝ) (hD : 0 ≤ D)
    {c : (tupleChains (stdSimplex ℝ κ)).X n} (hc : c ∈ tupleMeshSpan n D) :
    tupleSubdivisionMap simplexTupleCenter n c ∈ tupleMeshSpan n (((n : ℝ)/(n+1))*D) := by
  refine tupleChainSpan_map (tupleSubdivisionMap simplexTupleCenter n) (fun v hv => ?_) hc
  exact tupleChainSpan_mono (fun w hw => hw.2) (tupleSubdivision_mesh n v D hD hv)

/-- Actual geometric decay for every iterated barycentric subdivision,
including repeated or degenerate vertices and the degree-zero case. -/
theorem tupleSubdivision_iterate_mesh {n : ℕ} (D : ℝ) (hD : 0 ≤ D)
    {c : (tupleChains (stdSimplex ℝ κ)).X n} (hc : c ∈ tupleMeshSpan n D) (k : ℕ) :
    (tupleSubdivisionMap simplexTupleCenter n)^[k] c ∈
      tupleMeshSpan n (D * ((n : ℝ)/(n+1))^k) := by
  induction k with
  | zero => simpa only [Function.iterate_zero_apply, pow_zero, mul_one] using hc
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h := tupleSubdivision_mem_mesh (D * ((n : ℝ)/(n+1))^k) (by positivity) ih
    convert h using 1
    ring_nf

/-- The universal vertex tuple starts with mesh at most one in the actual
sup metric of the library's standard simplex. -/
theorem simplexVertices_mem_mesh (n : ℕ) :
    tupleGen (stdSimplex.single (R := ℝ) (X := Fin (n+1))) (1 : ℤ) ∈
      tupleMeshSpan n 1 := by
  apply tupleGen_mem_span
  intro i j
  change dist ((stdSimplex.single (R := ℝ) i).val)
    ((stdSimplex.single (R := ℝ) j).val) ≤ 1
  apply (dist_pi_le_iff (by norm_num)).mpr
  intro index
  simp only [Pi.single_apply]
  split_ifs <;> norm_num

/-- Geometric mesh estimate for the universal subdivided simplex. -/
theorem universalTupleSubdivision_mesh (n k : ℕ) :
    (tupleSubdivisionMap simplexTupleCenter n)^[k]
      (tupleGen (stdSimplex.single (R := ℝ) (X := Fin (n+1))) (1 : ℤ)) ∈
      tupleMeshSpan n (((n : ℝ)/(n+1))^k) := by
  simpa only [one_mul] using tupleSubdivision_iterate_mesh 1 (by norm_num) (simplexVertices_mem_mesh n) k

/-- The mesh factor is strictly less than one in every fixed degree. -/
theorem simplexMeshFactor_lt_one (n : ℕ) : (n : ℝ)/(n+1) < 1 := by
  apply (div_lt_one (by positivity)).mpr
  linarith

end

open CategoryTheory Limits AlgebraicTopology Simplicial
section

/-- Iteration on an actual singular simplex agrees with the constructed
iterated affine subdivision inside its domain. -/
theorem singularSubdivision_iterate_gen {X : TopCat.{0}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) (k : ℕ) :
    (singularSubdivisionMap X n)^[k] (singularGen σ (1 : ℤ)) =
      (integralSingularChains.map (singularSimplexTopMap σ)).f n
        ((simplexAffineChains n).f n
          ((tupleSubdivisionMap simplexTupleCenter n)^[k]
            (tupleGen (stdSimplex.single (R := ℝ) (X := Fin (n+1))) (1 : ℤ)))) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero_apply]
    have h := tupleGen_vertices_affine n
    have h' := singularGen_identity_map σ
    exact (ConcreteCategory.congr_hom (by
      rw [← Category.assoc, h]
      exact h' : tupleGen stdSimplex.single ≫ (simplexAffineChains n).f n ≫
        (integralSingularChains.map (singularSimplexTopMap σ)).f n = singularGen σ) (1 : ℤ)).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    have h := congrArg (fun f => f.f n) (simplexAffineChains_subdivision n)
    have h' := congrArg (fun f => f.f n) (singularSubdivision_naturality (singularSimplexTopMap σ))
    change (simplexAffineChains n).f n ≫ singularSubdivisionMap _ n =
      tupleSubdivisionMap simplexTupleCenter n ≫ (simplexAffineChains n).f n at h
    change (integralSingularChains.map (singularSimplexTopMap σ)).f n ≫ singularSubdivisionMap X n =
      singularSubdivisionMap _ n ≫ (integralSingularChains.map (singularSimplexTopMap σ)).f n at h'
    rw [← ModuleCat.comp_apply, h', ModuleCat.comp_apply,
      ← ModuleCat.comp_apply ((simplexAffineChains n).f n), h, ModuleCat.comp_apply]

/-- A singular generator that is small belongs to the actual image of the
small-chain inclusion. -/
theorem small_singularGen_mem_range {X : Type} [TopologicalSpace X] (U V : Set X)
    {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
    (hσ : σ ∈ (singularSubset U ⊔ singularSubset V).obj (Opposite.op ⦋n⦌)) :
    singularGen σ (1 : ℤ) ∈ LinearMap.range ((smallSingularChainInclusion U V).f n).hom := by
  refine ⟨smallSingularGen U V ⟨σ, hσ⟩ (1 : ℤ), ?_⟩
  exact ConcreteCategory.congr_hom (smallSingularGen_inclusion U V ⟨σ, hσ⟩) (1 : ℤ)

end




section
open CategoryTheory Limits AlgebraicTopology Simplicial

section
variable {X : Type} [TopologicalSpace X] (U V : Set X)

/-- Every actual singular simplex becomes a chain of small simplices after
sufficiently many applications of the constructed subdivision operator. -/
theorem singularGen_eventually_small (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    ∃ N : ℕ, ∀ k ≥ N, (singularSubdivisionMap (TopCat.of X) n)^[k]
      (singularGen σ (1 : ℤ)) ∈ LinearMap.range ((smallSingularChainInclusion U V).f n).hom := by
  let c : ℝ := (n : ℝ)/(n+1)
  obtain ⟨N, hN⟩ := finite_continuousMaps_eventually_small ({()} : Finset Unit)
    (fun _ : Unit => TopCat.toSSetObjEquiv (TopCat.of X) _ σ)
    U V hU hV hUV 1 c (by positivity) (simplexMeshFactor_lt_one n)
  refine ⟨N, fun k hk => ?_⟩
  rw [singularSubdivision_iterate_gen]
  let L := (simplexAffineChains n).f n ≫ (integralSingularChains.map (singularSimplexTopMap σ)).f n
  have hspan : tupleMeshSpan n (c^k) ≤
      (LinearMap.range ((smallSingularChainInclusion U V).f n).hom).comap L.hom := by
    apply Submodule.span_le.mpr
    rintro a ⟨v, hv, rfl⟩
    change L.hom (tupleGen v (1 : ℤ)) ∈ LinearMap.range ((smallSingularChainInclusion U V).f n).hom
    dsimp only [L]
    change (tupleGen v ≫ (simplexAffineChains n).f n ≫
      (integralSingularChains.map (singularSimplexTopMap σ)).f n) (1 : ℤ) ∈ LinearMap.range ((smallSingularChainInclusion U V).f n).hom
    rw [tupleGen_affine_assoc, singularGen_map]
    apply small_singularGen_mem_range
    rw [mem_smallSingularSet_iff]
    have hmesh : ∀ a ∈ Set.range (simplexCombination v), ∀ b ∈ Set.range (simplexCombination v),
        dist a b ≤ 1 * c^k := by
      rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
      simpa only [one_mul] using simplexCombination_pair_dist_le v s t (c^k) hv
    have h := hN k hk () (Finset.mem_singleton_self ()) _ hmesh
    rcases h with h | h
    · left
      intro p
      exact h _ ⟨p.down, rfl⟩
    · right
      intro p
      exact h _ ⟨p.down, rfl⟩
  exact hspan (universalTupleSubdivision_mesh n k)

end

/-- Every singular chain is generated by finitely many integral simplex generators.
This uses the actual coproduct universal property, with no support premise. -/
theorem singularChain_submodule_eq_top {X : TopCat.{0}} (n : ℕ)
    (S : Submodule ℤ ((integralSingularChains.obj X).X n))
    (hS : ∀ σ : (TopCat.toSSet.obj X) _⦋n⦌, singularGen σ (1 : ℤ) ∈ S) : S = ⊤ := by
  let : Module ℤ (((integralSingularChains.obj X).X n) ⧸ S) := Submodule.Quotient.module S
  let q : (integralSingularChains.obj X).X n ⟶ ModuleCat.of ℤ (((integralSingularChains.obj X).X n) ⧸ S) := ModuleCat.ofHom S.mkQ
  have hq : q = 0 := by
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    change S.mkQ (singularGen σ (1 : ℤ)) = 0
    exact (Submodule.Quotient.mk_eq_zero S).mpr (hS σ)
  apply top_unique
  intro a ha
  apply (Submodule.Quotient.mk_eq_zero S).mp
  exact ConcreteCategory.congr_hom hq a

variable {X : Type} [TopologicalSpace X] (U V : Set X)

/-- Chains whose iterated subdivisions eventually lie in the actual image
of the small-chain inclusion. -/
def eventuallySmallChains (n : ℕ) : Submodule ℤ ((integralSingularChains.obj (TopCat.of X)).X n) where
  carrier := {a | ∃ N : ℕ, ∀ k ≥ N, (singularSubdivisionMap (TopCat.of X) n)^[k] a ∈
    LinearMap.range ((smallSingularChainInclusion U V).f n).hom}
  zero_mem' := by
    refine ⟨0, fun k hk => ?_⟩
    rw [← Module.End.pow_apply ((singularSubdivisionMap (TopCat.of X) n).hom)]
    rw [map_zero]
    exact Submodule.zero_mem _
  add_mem' := by
    rintro a b ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨max N M, fun k hk => ?_⟩
    rw [← Module.End.pow_apply ((singularSubdivisionMap (TopCat.of X) n).hom)]
    rw [map_add]
    simp only [Module.End.pow_apply]
    exact Submodule.add_mem _ (hN k ((le_max_left N M).trans hk)) (hM k ((le_max_right N M).trans hk))
  smul_mem' := by
    rintro r a ⟨N, hN⟩
    refine ⟨N, fun k hk => ?_⟩
    rw [← Module.End.pow_apply ((singularSubdivisionMap (TopCat.of X) n).hom)]
    rw [((singularSubdivisionMap (TopCat.of X) n).hom ^ k).map_smul]
    simp only [Module.End.pow_apply]
    exact Submodule.smul_mem _ r (hN k hk)

/-- The actual open-cover smallness theorem for every finite singular chain. -/
theorem singularChain_eventually_small (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) (n : ℕ)
    (a : (integralSingularChains.obj (TopCat.of X)).X n) :
    ∃ N : ℕ, ∀ k ≥ N, (singularSubdivisionMap (TopCat.of X) n)^[k] a ∈
      LinearMap.range ((smallSingularChainInclusion U V).f n).hom := by
  have h : eventuallySmallChains U V n = ⊤ :=
    singularChain_submodule_eq_top n _ (fun σ => singularGen_eventually_small U V hU hV hUV σ)
  change a ∈ eventuallySmallChains U V n
  rw [h]
  trivial

end

section
open CategoryTheory Limits HomologicalComplex

theorem chainNext_nat (n : ℕ) : (ComplexShape.down ℕ).next n = n-1 := by
  cases n <;> simp only [ChainComplex.next_nat_zero, ChainComplex.next_nat_succ, Nat.zero_sub, Nat.add_sub_cancel]

/-- An actual cycle represented by its underlying chain. -/
def chainCycle (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (a : K.X n) (ha : K.d n (n-1) a = 0) : K.cycles n :=
  (K.sc n).moduleCatCyclesIso.inv ⟨a, by
    change K.d n ((ComplexShape.down ℕ).next n) a = 0
    rwa [chainNext_nat]⟩

@[simp]
theorem chainCycle_i (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (a : K.X n) (ha : K.d n (n-1) a = 0) :
    K.iCycles n (chainCycle K n a ha) = a := by
  exact (K.sc n).moduleCatCyclesIso_inv_iCycles_apply ⟨a, by
    change K.d n ((ComplexShape.down ℕ).next n) a = 0
    rwa [chainNext_nat]⟩

theorem chain_cycle_boundary_zero (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (z : K.cycles n) : K.d n (n-1) (K.iCycles n z) = 0 :=
  ConcreteCategory.congr_hom (K.iCycles_d n (n-1)) z

/-- A homology class is zero exactly when its representative cycle is a boundary. -/
theorem chain_homologyπ_eq_zero_iff (K : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ)
    (z : K.cycles n) : K.homologyπ n z = 0 ↔
      ∃ b : K.X (n+1), K.d (n+1) n b = K.iCycles n z := by
  have hi := (ModuleCat.mono_iff_injective (K.homologyι n)).mp inferInstance
  rw [← hi.eq_iff, map_zero]
  change ((K.homologyπ n ≫ K.homologyι n) z = 0) ↔ _
  rw [K.homology_π_ι]
  have h := (K.sc n).moduleCat_pOpcycles_eq_zero_iff (K.iCycles n z)
  change (K.pOpcycles n (K.iCycles n z) = 0) ↔
    ∃ b : K.X ((ComplexShape.down ℕ).prev n), K.d _ n b = K.iCycles n z at h
  rw [ChainComplex.prev ℕ n] at h
  exact h

@[simp]
theorem chain_cyclesMap_i {P Q : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : P ⟶ Q)
    (n : ℕ) (z : P.cycles n) :
    Q.iCycles n (cyclesMap f n z) = f.f n (P.iCycles n z) :=
  ConcreteCategory.congr_hom (cyclesMap_i f n) z

@[simp]
theorem chain_homologyMap_π {P Q : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : P ⟶ Q)
    (n : ℕ) (z : P.cycles n) :
    homologyMap f n (P.homologyπ n z) = Q.homologyπ n (cyclesMap f n z) :=
  ConcreteCategory.congr_hom (homologyπ_naturality f n) z

/-- Iterates of an actual chain endomorphism. -/
def chainIterate {K : ChainComplex (ModuleCat.{0} ℤ) ℕ} (s : K ⟶ K) (k : ℕ) : K ⟶ K :=
  match k with
  | 0 => 𝟙 _
  | k + 1 => chainIterate s k ≫ s

@[simp]
theorem chainIterate_f_apply {K : ChainComplex (ModuleCat.{0} ℤ) ℕ} (s : K ⟶ K)
    (k n : ℕ) (a : K.X n) : (chainIterate s k).f n a = (s.f n)^[k] a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change s.f n ((chainIterate s k).f n a) = _
    rw [ih, Function.iterate_succ_apply']

theorem chainIterate_homologyMap {K : ChainComplex (ModuleCat.{0} ℤ) ℕ} (s : K ⟶ K)
    (hs : ∀ n, homologyMap s n = 𝟙 _) (k n : ℕ) :
    homologyMap (chainIterate s k) n = 𝟙 _ := by
  induction k with
  | zero => exact homologyMap_id K n
  | succ k ih => rw [chainIterate, homologyMap_comp, ih, hs, Category.id_comp]

theorem chainIterate_commute {P Q : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (f : P ⟶ Q) (s : P ⟶ P) (t : Q ⟶ Q) (h : s ≫ f = f ≫ t) (k : ℕ) :
    chainIterate s k ≫ f = f ≫ chainIterate t k := by
  induction k with
  | zero => simp only [chainIterate, Category.id_comp, Category.comp_id]
  | succ k ih => rw [chainIterate, chainIterate, Category.assoc, h, ← Category.assoc, ih, Category.assoc]

end

open CategoryTheory Limits HomologicalComplex
section

/-- A monomorphic chain comparison is a quasi-isomorphism if compatible
endomorphisms induce the identity on homology and eventually carry every
chain into its image. All premises are discharged by subdivision below. -/
theorem quasiIso_of_eventual_image
    {P Q : ChainComplex (ModuleCat.{0} ℤ) ℕ} (f : P ⟶ Q) [Mono f]
    (s : P ⟶ P) (t : Q ⟶ Q) (hcomm : s ≫ f = f ≫ t)
    (hs : ∀ n, homologyMap s n = 𝟙 _) (ht : ∀ n, homologyMap t n = 𝟙 _)
    (hevent : ∀ n (a : Q.X n), ∃ k, (chainIterate t k).f n a ∈ LinearMap.range (f.f n).hom) :
    QuasiIso f := by
  constructor
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (P.homologyπ n)).mp inferInstance y
    rw [chain_homologyMap_π] at hy
    obtain ⟨b, hb⟩ := (chain_homologyπ_eq_zero_iff Q n (cyclesMap f n z)).mp hy
    rw [chain_cyclesMap_i] at hb
    obtain ⟨k, w, hw⟩ := hevent (n+1) b
    have ha : P.d (n+1) n w = (chainIterate s k).f n (P.iCycles n z) := by
      apply (ModuleCat.mono_iff_injective (f.f n)).mp inferInstance
      have hc := ConcreteCategory.congr_hom (congrArg (fun g => g.f n)
        (chainIterate_commute f s t hcomm k)) (P.iCycles n z)
      change f.f n ((chainIterate s k).f n (P.iCycles n z)) =
        (chainIterate t k).f n (f.f n (P.iCycles n z)) at hc
      rw [hc, ← hb]
      rw [← ModuleCat.comp_apply, ← f.comm, ModuleCat.comp_apply, hw,
        ← ModuleCat.comp_apply, (chainIterate t k).comm, ModuleCat.comp_apply]
    have hz : P.homologyπ n (cyclesMap (chainIterate s k) n z) = 0 :=
      (chain_homologyπ_eq_zero_iff P n _).mpr ⟨w, by simpa using ha⟩
    rw [← chain_homologyMap_π, chainIterate_homologyMap s hs] at hz
    exact hz
  · intro y
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (Q.homologyπ n)).mp inferInstance y
    obtain ⟨k, a, ha⟩ := hevent n (Q.iCycles n z)
    have hda : P.d n (n-1) a = 0 := by
      apply (ModuleCat.mono_iff_injective (f.f (n-1))).mp inferInstance
      rw [map_zero, ← ModuleCat.comp_apply, ← f.comm, ModuleCat.comp_apply, ha]
      rw [← chain_cyclesMap_i]
      exact chain_cycle_boundary_zero Q n _
    let w := chainCycle P n a hda
    have hw : cyclesMap f n w = cyclesMap (chainIterate t k) n z := by
      apply (ModuleCat.mono_iff_injective (Q.iCycles n)).mp inferInstance
      rw [chain_cyclesMap_i, chain_cyclesMap_i, chainCycle_i, ha]
    refine ⟨P.homologyπ n w, ?_⟩
    rw [chain_homologyMap_π, hw, ← chain_homologyMap_π, chainIterate_homologyMap t ht]
    rfl

/-- The two-set open-cover theorem for the actual integral singular chain
complex: the inclusion of small chains is a quasi-isomorphism. -/
theorem smallSingularChainInclusion_quasiIso {X : Type} [TopologicalSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    QuasiIso (smallSingularChainInclusion U V) := by
  apply quasiIso_of_eventual_image (smallSingularChainInclusion U V)
    (smallSubdivision U V) (singularSubdivision (TopCat.of X))
    (smallSubdivision_inclusion U V) (smallSubdivision_homologyMap U V)
    (singularSubdivision_homologyMap (TopCat.of X))
  intro n a
  obtain ⟨N, hN⟩ := singularChain_eventually_small U V hU hV hUV n a
  refine ⟨N, ?_⟩
  rw [chainIterate_f_apply]
  exact hN N le_rfl

end



open CategoryTheory Set in
private def openCoverSmallHomologyIso {X : Type} [TopologicalSpace X] (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (n : ℕ) :
    (smallSingularChains U V).homology n ≅ (integralSingularHomology n).obj (TopCat.of X) := by
  letI : IsIso (HomologicalComplex.homologyMap (smallSingularChainInclusion U V) n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mp
      ((smallSingularChainInclusion_quasiIso U V hU hV hUV).quasiIsoAt n)
  let e := asIso (HomologicalComplex.homologyMap (smallSingularChainInclusion U V) n)
  exact e

open CategoryTheory Limits Set in
private def openCoverMayerVietorisBoundaryIso {X : Type} [TopologicalSpace X] (U V : Set X)
    [ContractibleSpace U] [ContractibleSpace V]
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (n : ℕ) (hn : n ≠ 0) :
    (integralSingularHomology (n + 1)).obj (TopCat.of X) ≅
      (integralSingularHomology n).obj (TopCat.of ↥(U ∩ V)) := by
  have : QuasiIso (smallSingularChainInclusion U V) :=
    smallSingularChainInclusion_quasiIso U V hU hV hUV
  exact (asIso (HomologicalComplex.homologyMap (smallSingularChainInclusion U V) (n + 1))).symm ≪≫
    smallMayerVietorisBoundaryIso U V n hn





section SimplexBoundaryReflection

open CategoryTheory Limits HomologicalComplex AlgebraicTopology ContinuousMap

section MayerVietorisNaturality

variable {X : Type} [TopologicalSpace X]

private def restrictSubspaceMap {U : Set X} (f : C(X, X)) (hfU : ∀ x ∈ U, f x ∈ U) :
    C(↥U, ↥U) :=
  ⟨fun x => ⟨f x.1, hfU x.1 x.2⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

private lemma openCoverMayerVietoris_naturality (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (f : C(X, X)) (hfU : ∀ x ∈ U, f x ∈ U) (hfV : ∀ x ∈ V, f x ∈ V) (n : ℕ) :
    let fUV : C(↥(U ∩ V), ↥(U ∩ V)) :=
      restrictSubspaceMap f (fun x hx => ⟨hfU x hx.1, hfV x hx.2⟩)
    let dMV : (integralSingularHomology (n + 1)).obj (TopCat.of X) ⟶
        (integralSingularHomology n).obj (TopCat.of ↥(U ∩ V)) :=
      (openCoverSmallHomologyIso U V hU hV hUV (n + 1)).inv ≫ smallMayerVietorisBoundary U V n
    (integralSingularHomology (n + 1)).map (TopCat.ofHom f) ≫ dMV =
      dMV ≫ (integralSingularHomology n).map (TopCat.ofHom fUV) := by
  intro fUV dMV
  let fU : C(↥U, ↥U) := restrictSubspaceMap f hfU
  let fV : C(↥V, ↥V) := restrictSubspaceMap f hfV
  let smallMapSSet : (singularSubset U ⊔ singularSubset V).toSSet ⟶
      (singularSubset U ⊔ singularSubset V).toSSet :=
    SSet.Subcomplex.lift
      ((singularSubset U ⊔ singularSubset V).ι ≫ TopCat.toSSet.map (TopCat.ofHom f)) (by
        intro k σ hσ
        rcases hσ with ⟨τ, rfl⟩
        have hτ : τ.1 ∈ (singularSubset U ⊔ singularSubset V).obj k := τ.2
        rw [mem_smallSingularSet_iff] at hτ ⊢
        rcases hτ with hτU | hτV
        · left; intro p; exact hfU _ (hτU p)
        · right; intro p; exact hfV _ (hτV p))
  let smallMapChains : smallSingularChains U V ⟶ smallSingularChains U V :=
    integralSimplicialChains.map smallMapSSet
  have hsmall_incl : smallMapChains ≫ smallSingularChainInclusion U V =
      smallSingularChainInclusion U V ≫ integralSingularChains.map (TopCat.ofHom f) := by
    change integralSimplicialChains.map smallMapSSet ≫
        integralSimplicialChains.map (singularSubset U ⊔ singularSubset V).ι =
      integralSimplicialChains.map (singularSubset U ⊔ singularSubset V).ι ≫
        integralSimplicialChains.map (TopCat.toSSet.map (TopCat.ofHom f))
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have hcomm_U_incl : TopCat.ofHom fU ≫ subspaceInclusion U =
      subspaceInclusion U ≫ TopCat.ofHom f := rfl
  have hcomm_V_incl : TopCat.ofHom fV ≫ subspaceInclusion V =
      subspaceInclusion V ≫ TopCat.ofHom f := rfl
  have hcomm_UV_U : TopCat.ofHom fUV ≫ subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U) =
      subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U) ≫ TopCat.ofHom fU := rfl
  have hcomm_UV_V : TopCat.ofHom fUV ≫ subspaceInclusionOfLE (Set.inter_subset_right : U ∩ V ⊆ V) =
      subspaceInclusionOfLE (Set.inter_subset_right : U ∩ V ⊆ V) ≫ TopCat.ofHom fV := rfl
  let φ : smallMayerVietorisSequence U V ⟶ smallMayerVietorisSequence U V :=
    { τ₁ := integralSingularChains.map (TopCat.ofHom fUV)
      τ₂ := biprod.map (integralSingularChains.map (TopCat.ofHom fU))
        (integralSingularChains.map (TopCat.ofHom fV))
      τ₃ := smallMapChains
      comm₁₂ := by
        change integralSingularChains.map (TopCat.ofHom fUV) ≫
            biprod.lift (integralSingularChains.map (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U)))
              (-integralSingularChains.map (subspaceInclusionOfLE (Set.inter_subset_right : U ∩ V ⊆ V))) =
          biprod.lift (integralSingularChains.map (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U)))
              (-integralSingularChains.map (subspaceInclusionOfLE (Set.inter_subset_right : U ∩ V ⊆ V))) ≫
            biprod.map (integralSingularChains.map (TopCat.ofHom fU))
              (integralSingularChains.map (TopCat.ofHom fV))
        apply biprod.hom_ext
        · rw [Category.assoc, biprod.lift_fst, Category.assoc, biprod.map_fst,
            biprod.lift_fst_assoc, ← Functor.map_comp, ← Functor.map_comp, hcomm_UV_U]
        · rw [Category.assoc, biprod.lift_snd, Category.assoc, biprod.map_snd,
            biprod.lift_snd_assoc, Preadditive.comp_neg, Preadditive.neg_comp,
            ← Functor.map_comp, ← Functor.map_comp, hcomm_UV_V]
      comm₂₃ := by
        change biprod.map (integralSingularChains.map (TopCat.ofHom fU))
              (integralSingularChains.map (TopCat.ofHom fV)) ≫
            biprod.desc (singularChainsIntoSmallLeft U V) (singularChainsIntoSmallRight U V) =
          biprod.desc (singularChainsIntoSmallLeft U V) (singularChainsIntoSmallRight U V) ≫
            smallMapChains
        apply biprod.hom_ext'
        · apply (cancel_mono (smallSingularChainInclusion U V)).mp
          calc (biprod.inl ≫ biprod.map (integralSingularChains.map (TopCat.ofHom fU))
                  (integralSingularChains.map (TopCat.ofHom fV)) ≫
                  biprod.desc (singularChainsIntoSmallLeft U V) (singularChainsIntoSmallRight U V)) ≫
                  smallSingularChainInclusion U V
              = integralSingularChains.map (TopCat.ofHom fU) ≫
                  (singularChainsIntoSmallLeft U V ≫ smallSingularChainInclusion U V) := by
                rw [biprod.inl_map_assoc, biprod.inl_desc, Category.assoc]
            _ = integralSingularChains.map (TopCat.ofHom fU ≫ subspaceInclusion U) := by
                rw [singularChainsIntoSmallLeft_inclusion, ← Functor.map_comp]
            _ = integralSingularChains.map (subspaceInclusion U ≫ TopCat.ofHom f) := by
                rw [hcomm_U_incl]
            _ = (singularChainsIntoSmallLeft U V ≫ smallSingularChainInclusion U V) ≫
                  integralSingularChains.map (TopCat.ofHom f) := by
                rw [Functor.map_comp, singularChainsIntoSmallLeft_inclusion]
            _ = (biprod.inl ≫ biprod.desc (singularChainsIntoSmallLeft U V)
                  (singularChainsIntoSmallRight U V) ≫ smallMapChains) ≫
                  smallSingularChainInclusion U V := by
                rw [biprod.inl_desc_assoc, Category.assoc, Category.assoc, hsmall_incl]
        · apply (cancel_mono (smallSingularChainInclusion U V)).mp
          calc (biprod.inr ≫ biprod.map (integralSingularChains.map (TopCat.ofHom fU))
                  (integralSingularChains.map (TopCat.ofHom fV)) ≫
                  biprod.desc (singularChainsIntoSmallLeft U V) (singularChainsIntoSmallRight U V)) ≫
                  smallSingularChainInclusion U V
              = integralSingularChains.map (TopCat.ofHom fV) ≫
                  (singularChainsIntoSmallRight U V ≫ smallSingularChainInclusion U V) := by
                rw [biprod.inr_map_assoc, biprod.inr_desc, Category.assoc]
            _ = integralSingularChains.map (TopCat.ofHom fV ≫ subspaceInclusion V) := by
                rw [singularChainsIntoSmallRight_inclusion, ← Functor.map_comp]
            _ = integralSingularChains.map (subspaceInclusion V ≫ TopCat.ofHom f) := by
                rw [hcomm_V_incl]
            _ = (singularChainsIntoSmallRight U V ≫ smallSingularChainInclusion U V) ≫
                  integralSingularChains.map (TopCat.ofHom f) := by
                rw [Functor.map_comp, singularChainsIntoSmallRight_inclusion]
            _ = (biprod.inr ≫ biprod.desc (singularChainsIntoSmallLeft U V)
                  (singularChainsIntoSmallRight U V) ≫ smallMapChains) ≫
                  smallSingularChainInclusion U V := by
                rw [biprod.inr_desc_assoc, Category.assoc, Category.assoc, hsmall_incl] }
  have hδnat : smallMayerVietorisBoundary U V n ≫ (integralSingularHomology n).map (TopCat.ofHom fUV) =
      HomologicalComplex.homologyMap smallMapChains (n + 1) ≫ smallMayerVietorisBoundary U V n := by
    exact HomologicalComplex.HomologySequence.δ_naturality φ
      (smallMayerVietorisSequence_shortExact U V)
      (smallMayerVietorisSequence_shortExact U V) (n + 1) n rfl
  have hiso_nat : HomologicalComplex.homologyMap smallMapChains (n + 1) ≫
        (openCoverSmallHomologyIso U V hU hV hUV (n + 1)).hom =
      (openCoverSmallHomologyIso U V hU hV hUV (n + 1)).hom ≫
        (integralSingularHomology (n + 1)).map (TopCat.ofHom f) := by
    change HomologicalComplex.homologyMap smallMapChains (n + 1) ≫
        HomologicalComplex.homologyMap (smallSingularChainInclusion U V) (n + 1) =
      HomologicalComplex.homologyMap (smallSingularChainInclusion U V) (n + 1) ≫
        HomologicalComplex.homologyMap (integralSingularChains.map (TopCat.ofHom f)) (n + 1)
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, hsmall_incl]
  have hiso_inv_nat : (integralSingularHomology (n + 1)).map (TopCat.ofHom f) ≫
        (openCoverSmallHomologyIso U V hU hV hUV (n + 1)).inv =
      (openCoverSmallHomologyIso U V hU hV hUV (n + 1)).inv ≫
        HomologicalComplex.homologyMap smallMapChains (n + 1) := by
    rw [Iso.comp_inv_eq, Category.assoc, hiso_nat, Iso.inv_hom_id_assoc]
  dsimp only [dMV]
  rw [← Category.assoc, hiso_inv_nat, Category.assoc, ← hδnat, Category.assoc]

private lemma openCoverMayerVietoris_mono (U V : Set X)
    [ContractibleSpace U] [ContractibleSpace V]
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ) :
    Mono ((openCoverSmallHomologyIso U V hU hV hUV (n + 1)).inv ≫
      smallMayerVietorisBoundary U V n) := by
  have : Mono (smallMayerVietorisBoundary U V n) :=
    (smallMayerVietorisSequence_shortExact U V).mono_δ (n + 1) n rfl
      (smallMayerVietoris_sum_isZero U V (n + 1) (Nat.succ_ne_zero n))
  exact mono_comp _ _

private lemma openCoverMayerVietoris_comp_inl_zero (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ) :
    ((openCoverSmallHomologyIso U V hU hV hUV (n + 1)).inv ≫
      smallMayerVietorisBoundary U V n) ≫
      (integralSingularHomology n).map (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U)) = 0 := by
  let fSeq : integralSingularChains.obj (TopCat.of ↥(U ∩ V)) ⟶
      (smallMayerVietorisSequence U V).X₂ := (smallMayerVietorisSequence U V).f
  let fst : (smallMayerVietorisSequence U V).X₂ ⟶ integralSingularChains.obj (TopCat.of ↥U) :=
    biprod.fst
  let dSmall : (smallSingularChains U V).homology (n + 1) ⟶
      (integralSingularChains.obj (TopCat.of ↥(U ∩ V))).homology n :=
    smallMayerVietorisBoundary U V n
  have hδf : dSmall ≫ HomologicalComplex.homologyMap fSeq n = 0 :=
    (smallMayerVietorisSequence_shortExact U V).δ_comp (n + 1) n rfl
  have hcomp : fSeq ≫ fst =
      integralSingularChains.map (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U)) :=
    biprod.lift_fst _ _
  have hfst : HomologicalComplex.homologyMap fSeq n ≫ HomologicalComplex.homologyMap fst n =
      HomologicalComplex.homologyMap
        (integralSingularChains.map (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U))) n := by
    rw [← HomologicalComplex.homologyMap_comp, hcomp]
  change ((openCoverSmallHomologyIso U V hU hV hUV (n + 1)).inv ≫ dSmall) ≫
      HomologicalComplex.homologyMap
        (integralSingularChains.map (subspaceInclusionOfLE (Set.inter_subset_left : U ∩ V ⊆ U))) n = 0
  rw [← hfst, Category.assoc, ← Category.assoc dSmall, hδf, Limits.zero_comp, Limits.comp_zero]

end MayerVietorisNaturality

section BaseCaseBool

private lemma alternatingConstHomologyZero_naturality {A B : ModuleCat.{0} ℤ} (g : A ⟶ B) :
    (ChainComplex.alternatingConstHomologyZero A).hom ≫ g =
      HomologicalComplex.homologyMap (ChainComplex.alternatingConst.map g) 0 ≫
        (ChainComplex.alternatingConstHomologyZero B).hom := by
  have hf : ∀ X : ModuleCat.{0} ℤ,
      ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 0).obj
        (ChainComplex.alternatingConst.obj X)).f = 0 := fun X => by
    dsimp [HomologicalComplex.shortComplexFunctor, HomologicalComplex.shortComplexFunctor',
      HomologicalComplex.sc, HomologicalComplex.sc',
      ChainComplex.alternatingConst, HomologicalComplex.alternatingConst]
    split_ifs with h1 h2
    · exfalso
      have hodd : Odd ((ComplexShape.down ℕ).prev 0 + 0) := ComplexShape.down_nat_odd_add h1
      rw [add_zero] at hodd
      exact Nat.not_odd_iff_even.mpr h2 hodd
    · rfl
    · rfl
  have hg : ∀ X : ModuleCat.{0} ℤ,
      ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 0).obj
        (ChainComplex.alternatingConst.obj X)).g = 0 := fun X => by
    dsimp [HomologicalComplex.shortComplexFunctor, HomologicalComplex.shortComplexFunctor',
      HomologicalComplex.sc, HomologicalComplex.sc',
      ChainComplex.alternatingConst, HomologicalComplex.alternatingConst]
    rfl
  let hmd : ShortComplex.LeftHomologyMapData
      ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 0).map
        (ChainComplex.alternatingConst.map g))
      (ChainComplex.alternatingConstHomologyDataZero A 0 rfl).left
      (ChainComplex.alternatingConstHomologyDataZero B 0 rfl).left :=
    ShortComplex.LeftHomologyMapData.ofZeros _ (hf A) (hg A) (hf B) (hg B)
  exact hmd.homologyMap_comm.symm

private lemma toSSetIsoConst_naturality {X Y : TopCat.{0}}
    [TotallyDisconnectedSpace X] [TotallyDisconnectedSpace Y] (f : X ⟶ Y) :
    (TopCat.toSSetIsoConst X).inv ≫ TopCat.toSSet.map f =
      (Functor.const _).map (TypeCat.ofHom f) ≫ (TopCat.toSSetIsoConst Y).inv := by
  ext n x
  rfl

private lemma singularHomologyZero_totallyDisconnected_naturality
    {X Y : TopCat.{0}} [TotallyDisconnectedSpace X] [TotallyDisconnectedSpace Y] (f : X ⟶ Y) :
    (integralSingularHomology 0).map f ≫
      (singularHomologyFunctorZeroOfTotallyDisconnectedSpace (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) Y).hom =
      (singularHomologyFunctorZeroOfTotallyDisconnectedSpace (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) X).hom ≫
        Sigma.desc (fun x : X => Sigma.ι (fun _ : Y => ModuleCat.of ℤ ℤ) (f x)) := by
  have hsigma : (Limits.sigmaConst.obj (ModuleCat.of ℤ ℤ)).map (TypeCat.ofHom f) =
      Sigma.desc (fun x : X => Sigma.ι (fun _ : Y => ModuleCat.of ℤ ℤ) (f x)) := by
    apply Sigma.hom_ext
    intro x
    simp
  rw [← hsigma]
  have hsset : TopCat.toSSet.map f ≫ (TopCat.toSSetIsoConst Y).hom =
      (TopCat.toSSetIsoConst X).hom ≫ (Functor.const _).map (TypeCat.ofHom f) := by
    rw [← Iso.inv_comp_eq, ← Category.assoc, toSSetIsoConst_naturality, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  let eCX : integralSingularChains.obj X ≅
      ChainComplex.alternatingConst.obj (∐ fun _ : X => ModuleCat.of ℤ ℤ) :=
    singularChainComplexFunctorIsoOfTotallyDisconnectedSpace (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) X
  let eCY : integralSingularChains.obj Y ≅
      ChainComplex.alternatingConst.obj (∐ fun _ : Y => ModuleCat.of ℤ ℤ) :=
    singularChainComplexFunctorIsoOfTotallyDisconnectedSpace (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) Y
  have heCXf : ∀ n : ℕ, eCX.hom.f n =
      (Limits.sigmaConst.obj (ModuleCat.of ℤ ℤ)).map
        ((TopCat.toSSetIsoConst X).hom.app (.op (SimplexCategory.mk n))) := by
    intro n
    change ((Limits.sigmaConst.obj (ModuleCat.of ℤ ℤ)).map
        ((TopCat.toSSetIsoConst X).hom.app (.op (SimplexCategory.mk n))) ≫ 𝟙 _) ≫ 𝟙 _ = _
    simp
  have heCYf : ∀ n : ℕ, eCY.hom.f n =
      (Limits.sigmaConst.obj (ModuleCat.of ℤ ℤ)).map
        ((TopCat.toSSetIsoConst Y).hom.app (.op (SimplexCategory.mk n))) := by
    intro n
    change ((Limits.sigmaConst.obj (ModuleCat.of ℤ ℤ)).map
        ((TopCat.toSSetIsoConst Y).hom.app (.op (SimplexCategory.mk n))) ≫ 𝟙 _) ≫ 𝟙 _ = _
    simp
  have hchain : integralSingularChains.map f ≫ eCY.hom =
      eCX.hom ≫ ChainComplex.alternatingConst.map ((Limits.sigmaConst.obj (ModuleCat.of ℤ ℤ)).map (TypeCat.ofHom f)) := by
    refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
    have hcomp_app : (TopCat.toSSet.map f).app (.op (SimplexCategory.mk n)) ≫
        (TopCat.toSSetIsoConst Y).hom.app (.op (SimplexCategory.mk n)) =
        (TopCat.toSSetIsoConst X).hom.app (.op (SimplexCategory.mk n)) ≫ TypeCat.ofHom f :=
      congrArg (fun α => α.app (.op (SimplexCategory.mk n))) hsset
    have hmap := congrArg (Limits.sigmaConst.obj (ModuleCat.of ℤ ℤ)).map hcomp_app
    rw [Functor.map_comp, Functor.map_comp] at hmap
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, heCXf n, heCYf n]
    exact hmap
  have hhom : HomologicalComplex.homologyMap (integralSingularChains.map f) 0 ≫
        HomologicalComplex.homologyMap eCY.hom 0 =
      HomologicalComplex.homologyMap eCX.hom 0 ≫
        HomologicalComplex.homologyMap
          (ChainComplex.alternatingConst.map ((Limits.sigmaConst.obj (ModuleCat.of ℤ ℤ)).map (TypeCat.ofHom f))) 0 := by
    simpa only [HomologicalComplex.homologyMap_comp] using
      congrArg (fun g => HomologicalComplex.homologyMap g 0) hchain
  change HomologicalComplex.homologyMap (integralSingularChains.map f) 0 ≫
      (HomologicalComplex.homologyMap eCY.hom 0 ≫
        (ChainComplex.alternatingConstHomologyZero (∐ fun _ : Y => ModuleCat.of ℤ ℤ)).hom) =
    (HomologicalComplex.homologyMap eCX.hom 0 ≫
      (ChainComplex.alternatingConstHomologyZero (∐ fun _ : X => ModuleCat.of ℤ ℤ)).hom) ≫
      (Limits.sigmaConst.obj (ModuleCat.of ℤ ℤ)).map (TypeCat.ofHom f)
  rw [← Category.assoc, hhom, Category.assoc, ← alternatingConstHomologyZero_naturality,
    ← Category.assoc]
  rfl

private lemma bool_swap_on_aug_kernel {A : ModuleCat.{0} ℤ}
    (φ : A ⟶ (integralSingularHomology 0).obj (TopCat.of Bool))
    (haug : φ ≫ (integralSingularHomology 0).map
      (TopCat.ofHom (ContinuousMap.const Bool PUnit.unit)) = 0) :
    φ ≫ (integralSingularHomology 0).map
      (TopCat.ofHom ⟨Bool.not, continuous_of_discreteTopology⟩) = (-1 : ℤ) • φ := by
  let eB : (integralSingularHomology 0).obj (TopCat.of Bool) ≅
      ∐ fun _ : TopCat.of Bool => ModuleCat.of ℤ ℤ :=
    singularHomologyFunctorZeroOfTotallyDisconnectedSpace (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.of Bool)
  let eP : (integralSingularHomology 0).obj (TopCat.of PUnit) ≅
      ∐ fun _ : TopCat.of PUnit => ModuleCat.of ℤ ℤ :=
    singularHomologyFunctorZeroOfTotallyDisconnectedSpace (ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) (TopCat.of PUnit)
  let sw : TopCat.of Bool ⟶ TopCat.of Bool :=
    TopCat.ofHom ⟨Bool.not, continuous_of_discreteTopology⟩
  let c : TopCat.of Bool ⟶ TopCat.of PUnit :=
    TopCat.ofHom (ContinuousMap.const Bool PUnit.unit)
  have hsw : (integralSingularHomology 0).map sw ≫ eB.hom =
      eB.hom ≫ Sigma.desc (fun x : TopCat.of Bool => Sigma.ι (fun _ : TopCat.of Bool => ModuleCat.of ℤ ℤ) (sw x)) :=
    singularHomologyZero_totallyDisconnected_naturality sw
  have hc : (integralSingularHomology 0).map c ≫ eP.hom =
      eB.hom ≫ Sigma.desc (fun x : TopCat.of Bool => Sigma.ι (fun _ : TopCat.of PUnit => ModuleCat.of ℤ ℤ) (c x)) :=
    singularHomologyZero_totallyDisconnected_naturality c
  let p0 : (∐ fun _ : TopCat.of Bool => ModuleCat.of ℤ ℤ) ⟶ ModuleCat.of ℤ ℤ :=
    Sigma.desc (fun b : TopCat.of Bool => if b then (0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ) else 𝟙 (ModuleCat.of ℤ ℤ))
  let p1 : (∐ fun _ : TopCat.of Bool => ModuleCat.of ℤ ℤ) ⟶ ModuleCat.of ℤ ℤ :=
    Sigma.desc (fun b : TopCat.of Bool => if b then 𝟙 (ModuleCat.of ℤ ℤ) else (0 : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ))
  let i0 : ModuleCat.of ℤ ℤ ⟶ (∐ fun _ : TopCat.of Bool => ModuleCat.of ℤ ℤ) :=
    Sigma.ι (fun _ : TopCat.of Bool => ModuleCat.of ℤ ℤ) false
  let i1 : ModuleCat.of ℤ ℤ ⟶ (∐ fun _ : TopCat.of Bool => ModuleCat.of ℤ ℤ) :=
    Sigma.ι (fun _ : TopCat.of Bool => ModuleCat.of ℤ ℤ) true
  have hid : p0 ≫ i0 + p1 ≫ i1 = 𝟙 (∐ fun _ : TopCat.of Bool => ModuleCat.of ℤ ℤ) := by
    apply Sigma.hom_ext
    intro b
    cases b <;> simp [p0, p1, i0, i1, Preadditive.comp_add]
  have hsum : p0 + p1 =
      Sigma.desc (fun x : TopCat.of Bool => Sigma.ι (fun _ : TopCat.of PUnit => ModuleCat.of ℤ ℤ) (c x)) ≫
        Sigma.desc (fun _ : TopCat.of PUnit => 𝟙 (ModuleCat.of ℤ ℤ)) := by
    apply Sigma.hom_ext
    intro b
    cases b <;> simp [p0, p1, Preadditive.comp_add]
  have hsw0 : Sigma.desc (fun x : TopCat.of Bool => Sigma.ι (fun _ : TopCat.of Bool => ModuleCat.of ℤ ℤ) (sw x)) ≫ p0 = p1 := by
    apply Sigma.hom_ext
    intro b
    cases b <;> simp [p0, p1, sw]
  have hsw1 : Sigma.desc (fun x : TopCat.of Bool => Sigma.ι (fun _ : TopCat.of Bool => ModuleCat.of ℤ ℤ) (sw x)) ≫ p1 = p0 := by
    apply Sigma.hom_ext
    intro b
    cases b <;> simp [p0, p1, sw]
  have hφsum : (φ ≫ eB.hom) ≫ (p0 + p1) = 0 := by
    calc (φ ≫ eB.hom) ≫ (p0 + p1)
        = (φ ≫ (eB.hom ≫ Sigma.desc (fun x : TopCat.of Bool =>
            Sigma.ι (fun _ : TopCat.of PUnit => ModuleCat.of ℤ ℤ) (c x)))) ≫
            Sigma.desc (fun _ : TopCat.of PUnit => 𝟙 (ModuleCat.of ℤ ℤ)) := by
          rw [hsum]; simp only [Category.assoc]
      _ = ((φ ≫ (integralSingularHomology 0).map c) ≫ eP.hom) ≫
            Sigma.desc (fun _ : TopCat.of PUnit => 𝟙 (ModuleCat.of ℤ ℤ)) := by
          rw [← hc]; simp only [Category.assoc]
      _ = 0 := by rw [haug, Limits.zero_comp, Limits.zero_comp]
  have hφ1 : (φ ≫ eB.hom) ≫ p1 = -((φ ≫ eB.hom) ≫ p0) := by
    rw [Preadditive.comp_add] at hφsum
    exact eq_neg_of_add_eq_zero_right hφsum
  have hφ0 : (φ ≫ eB.hom) ≫ p0 = -((φ ≫ eB.hom) ≫ p1) := by
    rw [hφ1, neg_neg]
  apply (cancel_mono eB.hom).mp
  change (φ ≫ (integralSingularHomology 0).map sw) ≫ eB.hom = ((-1 : ℤ) • φ) ≫ eB.hom
  rw [Category.assoc, hsw, Preadditive.zsmul_comp]
  let swDesc : (∐ fun _ : TopCat.of Bool => ModuleCat.of ℤ ℤ) ⟶
      (∐ fun _ : TopCat.of Bool => ModuleCat.of ℤ ℤ) :=
    Sigma.desc (fun x : TopCat.of Bool => Sigma.ι (fun _ : TopCat.of Bool => ModuleCat.of ℤ ℤ) (sw x))
  change φ ≫ eB.hom ≫ swDesc = (-1 : ℤ) • (φ ≫ eB.hom)
  have hlhs : (φ ≫ eB.hom ≫ swDesc) ≫ (p0 ≫ i0 + p1 ≫ i1) =
      ((φ ≫ eB.hom) ≫ p1) ≫ i0 + ((φ ≫ eB.hom) ≫ p0) ≫ i1 := by
    rw [Preadditive.comp_add]
    congr 1
    · calc (φ ≫ eB.hom ≫ swDesc) ≫ (p0 ≫ i0)
          = ((φ ≫ eB.hom) ≫ (swDesc ≫ p0)) ≫ i0 := by simp only [Category.assoc]
        _ = ((φ ≫ eB.hom) ≫ p1) ≫ i0 := by rw [hsw0]
    · calc (φ ≫ eB.hom ≫ swDesc) ≫ (p1 ≫ i1)
          = ((φ ≫ eB.hom) ≫ (swDesc ≫ p1)) ≫ i1 := by simp only [Category.assoc]
        _ = ((φ ≫ eB.hom) ≫ p0) ≫ i1 := by rw [hsw1]
  have hrhs : ((-1 : ℤ) • (φ ≫ eB.hom)) ≫ (p0 ≫ i0 + p1 ≫ i1) =
      ((φ ≫ eB.hom) ≫ p1) ≫ i0 + ((φ ≫ eB.hom) ≫ p0) ≫ i1 := by
    rw [Preadditive.comp_add]
    congr 1
    · calc ((-1 : ℤ) • (φ ≫ eB.hom)) ≫ (p0 ≫ i0)
          = (-((φ ≫ eB.hom) ≫ p0)) ≫ i0 := by
            rw [neg_one_zsmul, ← Category.assoc, Preadditive.neg_comp]
        _ = ((φ ≫ eB.hom) ≫ p1) ≫ i0 := by rw [← hφ1]
    · calc ((-1 : ℤ) • (φ ≫ eB.hom)) ≫ (p1 ≫ i1)
          = (-((φ ≫ eB.hom) ≫ p1)) ≫ i1 := by
            rw [neg_one_zsmul, ← Category.assoc, Preadditive.neg_comp]
        _ = ((φ ≫ eB.hom) ≫ p0) ≫ i1 := by rw [← hφ0]
  calc φ ≫ eB.hom ≫ swDesc
      = (φ ≫ eB.hom ≫ swDesc) ≫ 𝟙 _ := (Category.comp_id _).symm
    _ = (φ ≫ eB.hom ≫ swDesc) ≫ (p0 ≫ i0 + p1 ≫ i1) := by rw [← hid]
    _ = ((-1 : ℤ) • (φ ≫ eB.hom)) ≫ (p0 ≫ i0 + p1 ≫ i1) := by rw [hlhs, hrhs]
    _ = ((-1 : ℤ) • (φ ≫ eB.hom)) ≫ 𝟙 _ := by rw [hid]
    _ = (-1 : ℤ) • (φ ≫ eB.hom) := Category.comp_id _

end BaseCaseBool

section SimplexBoundaryGeometry

private def simpBdry (k : ℕ) : Set (Fin (k + 2) → ℝ) :=
  {x | x ∈ stdSimplex ℝ (Fin (k + 2)) ∧ ∃ i, x i = 0}

private def swap01Equiv (k : ℕ) : Fin (k + 2) ≃ Fin (k + 2) :=
  Equiv.swap (0 : Fin (k + 2)) (1 : Fin (k + 2))

private lemma swap01Equiv_last (n : ℕ) :
    swap01Equiv (n + 1) (Fin.last (n + 2)) = Fin.last (n + 2) := by
  dsimp only [swap01Equiv]
  apply Equiv.swap_apply_of_ne_of_ne
  · intro h
    have := congrArg Fin.val h
    simp [Fin.last] at this
  · intro h
    have := congrArg Fin.val h
    simp [Fin.last] at this

private lemma swap01Equiv_castSucc (n : ℕ) (i : Fin (n + 2)) :
    swap01Equiv (n + 1) i.castSucc = (swap01Equiv n i).castSucc := by
  dsimp only [swap01Equiv]
  by_cases h0 : i = 0
  · subst h0
    have h0' : (0 : Fin (n + 2)).castSucc = (0 : Fin (n + 3)) := rfl
    have h1' : (1 : Fin (n + 2)).castSucc = (1 : Fin (n + 3)) := by
      apply Fin.ext; simp
    rw [h0', Equiv.swap_apply_left, Equiv.swap_apply_left, h1']
  · by_cases h1 : i = 1
    · subst h1
      have h0' : (0 : Fin (n + 2)).castSucc = (0 : Fin (n + 3)) := rfl
      have h1' : (1 : Fin (n + 2)).castSucc = (1 : Fin (n + 3)) := by
        apply Fin.ext; simp
      rw [h1', Equiv.swap_apply_right, Equiv.swap_apply_right, h0']
    · have h0' : i.castSucc ≠ (0 : Fin (n + 3)) := by
        intro h; apply h0; apply Fin.ext
        have := congrArg Fin.val h; simpa using this
      have h1' : i.castSucc ≠ (1 : Fin (n + 3)) := by
        intro h; apply h1; apply Fin.ext
        have := congrArg Fin.val h; simpa using this
      rw [Equiv.swap_apply_of_ne_of_ne h0' h1', Equiv.swap_apply_of_ne_of_ne h0 h1]

private def swap01Map (k : ℕ) : C(↥(simpBdry k), ↥(simpBdry k)) where
  toFun x := ⟨fun i => x.1 (swap01Equiv k i), by
    refine ⟨⟨fun i => x.2.1.1 (swap01Equiv k i), ?_⟩, ?_⟩
    · rw [Equiv.sum_comp (swap01Equiv k) x.1]
      exact x.2.1.2
    · obtain ⟨i, hi⟩ := x.2.2
      exact ⟨(swap01Equiv k).symm i, by simp [hi]⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact (continuous_apply (swap01Equiv k i)).comp continuous_subtype_val

private def bdryOpenU (n : ℕ) : Set ↥(simpBdry (n + 1)) :=
  {x | 0 < x.1 (Fin.last (n + 2))}

private def bdryOpenV (n : ℕ) : Set ↥(simpBdry (n + 1)) :=
  {x | x.1 (Fin.last (n + 2)) < 1}

private lemma isOpen_bdryOpenU (n : ℕ) : IsOpen (bdryOpenU n) :=
  isOpen_lt continuous_const ((continuous_apply (Fin.last (n + 2))).comp continuous_subtype_val)

private lemma isOpen_bdryOpenV (n : ℕ) : IsOpen (bdryOpenV n) :=
  isOpen_lt ((continuous_apply (Fin.last (n + 2))).comp continuous_subtype_val) continuous_const

private lemma bdryOpenU_union_V (n : ℕ) : bdryOpenU n ∪ bdryOpenV n = Set.univ := by
  ext x
  simp only [Set.mem_union, bdryOpenU, bdryOpenV, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  by_cases h : 0 < x.1 (Fin.last (n + 2))
  · exact Or.inl h
  · exact Or.inr (by linarith)

private lemma swap01Map_mem_U (n : ℕ) (x : ↥(simpBdry (n + 1))) (hx : x ∈ bdryOpenU n) :
    swap01Map (n + 1) x ∈ bdryOpenU n := by
  simp only [bdryOpenU, Set.mem_ofPred_eq, swap01Map, ContinuousMap.coe_mk]
  rw [swap01Equiv_last]
  exact hx

private lemma swap01Map_mem_V (n : ℕ) (x : ↥(simpBdry (n + 1))) (hx : x ∈ bdryOpenV n) :
    swap01Map (n + 1) x ∈ bdryOpenV n := by
  simp only [bdryOpenV, Set.mem_ofPred_eq, swap01Map, ContinuousMap.coe_mk]
  rw [swap01Equiv_last]
  exact hx

private lemma contractible_bdryOpenU (n : ℕ) : ContractibleSpace ↥(bdryOpenU n) := by
  let lastIdx : Fin (n + 3) := Fin.last (n + 2)
  let apexFun : Fin (n + 3) → ℝ := Pi.single lastIdx 1
  have hapex_mem : apexFun ∈ simpBdry (n + 1) := by
    refine ⟨⟨fun i => ?_, ?_⟩, 0, ?_⟩
    · by_cases hi : i = lastIdx
      · subst hi; simp [apexFun]
      · simp [apexFun, Pi.single_eq_of_ne hi]
    · simp [apexFun]
    · have hne : (0 : Fin (n + 3)) ≠ lastIdx := by
        intro h; have := congrArg Fin.val h; simp [lastIdx, Fin.last] at this
      simp [apexFun, Pi.single_eq_of_ne hne]
  let apex : ↥(bdryOpenU n) := ⟨⟨apexFun, hapex_mem⟩, by
    change 0 < apexFun lastIdx
    simp [apexFun]⟩
  let hraw : unitInterval × ↥(bdryOpenU n) → Fin (n + 3) → ℝ :=
    fun p i => (1 - (p.1 : ℝ)) * p.2.1.1 i + (p.1 : ℝ) * apexFun i
  have hmem : ∀ p : unitInterval × ↥(bdryOpenU n),
      hraw p ∈ simpBdry (n + 1) ∧ 0 < hraw p lastIdx := by
    intro p
    have ht0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
    have ht1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
    have hpos : 0 < p.2.1.1 lastIdx := p.2.2
    refine ⟨⟨⟨fun i => add_nonneg
      (mul_nonneg (by linarith) (p.2.1.2.1.1 i))
      (mul_nonneg ht0 (hapex_mem.1.1 i)), ?_⟩, ?_⟩, ?_⟩
    · simp only [hraw, Finset.sum_add_distrib, ← Finset.mul_sum, p.2.1.2.1.2, hapex_mem.1.2]
      ring
    · obtain ⟨i, hi⟩ := p.2.1.2.2
      have hne : i ≠ lastIdx := fun h => by subst h; linarith
      refine ⟨i, ?_⟩
      simp [hraw, hi, apexFun, Pi.single_eq_of_ne hne]
    · dsimp only [hraw, apexFun]
      simp only [Pi.single_eq_same, mul_one]
      by_cases ht : (p.1 : ℝ) = 1
      · rw [ht]; linarith
      · have hlt : (p.1 : ℝ) < 1 := lt_of_le_of_ne ht1 ht
        have h1 : 0 < (1 - (p.1 : ℝ)) * p.2.1.1 lastIdx := mul_pos (by linarith) hpos
        linarith
  have hcont : Continuous hraw := by
    refine continuous_pi fun i => ?_
    have hc_t : Continuous (fun p : unitInterval × ↥(bdryOpenU n) => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hc_x : Continuous (fun p : unitInterval × ↥(bdryOpenU n) => p.2.1.1 i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    exact ((continuous_const.sub hc_t).mul hc_x).add (hc_t.mul continuous_const)
  let H : ContinuousMap.Homotopy (ContinuousMap.id ↥(bdryOpenU n))
      (ContinuousMap.const ↥(bdryOpenU n) apex) :=
    { toFun := fun p => ⟨⟨hraw p, (hmem p).1⟩, (hmem p).2⟩
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk hcont _) _
      map_zero_left := fun x => by
        apply Subtype.ext; apply Subtype.ext; ext i; simp [hraw]
      map_one_left := fun x => by
        apply Subtype.ext; apply Subtype.ext; ext i; simp [hraw, apex] }
  exact (contractible_iff_id_nullhomotopic ↥(bdryOpenU n)).mpr ⟨apex, ⟨H⟩⟩

private lemma contractible_bdryOpenV (n : ℕ) : ContractibleSpace ↥(bdryOpenV n) := by
  let lastIdx : Fin (n + 3) := Fin.last (n + 2)
  have h0ne : (0 : Fin (n + 3)) ≠ lastIdx := by
    intro h; have := congrArg Fin.val h; simp [lastIdx, Fin.last] at this
  let v0Fun : Fin (n + 3) → ℝ := Pi.single (0 : Fin (n + 3)) 1
  have hv0_mem : v0Fun ∈ simpBdry (n + 1) := by
    refine ⟨⟨fun i => ?_, ?_⟩, lastIdx, ?_⟩
    · by_cases hi : i = 0
      · subst hi; simp [v0Fun]
      · simp [v0Fun, Pi.single_eq_of_ne hi]
    · simp [v0Fun]
    · simp [v0Fun, Pi.single_eq_of_ne h0ne.symm]
  let v0 : ↥(bdryOpenV n) := ⟨⟨v0Fun, hv0_mem⟩, by
    change v0Fun lastIdx < 1
    simp [v0Fun, Pi.single_eq_of_ne h0ne.symm]⟩
  let projRaw : ↥(bdryOpenV n) → Fin (n + 3) → ℝ :=
    fun x i => if i = lastIdx then 0 else x.1.1 i / (1 - x.1.1 lastIdx)
  have hproj_mem : ∀ x : ↥(bdryOpenV n),
      projRaw x ∈ simpBdry (n + 1) ∧ projRaw x lastIdx = 0 := by
    intro x
    have hlt : x.1.1 lastIdx < 1 := x.2
    have hdenom : 0 < 1 - x.1.1 lastIdx := by linarith
    refine ⟨⟨⟨fun i => ?_, ?_⟩, lastIdx, by simp [projRaw]⟩, by simp [projRaw]⟩
    · dsimp only [projRaw]
      split_ifs
      · exact le_refl 0
      · exact div_nonneg (x.1.2.1.1 i) hdenom.le
    · rw [Fin.sum_univ_castSucc]
      have hcast : ∀ i : Fin (n + 2), i.castSucc ≠ lastIdx := fun i => Fin.castSucc_ne_last i
      dsimp only [projRaw]
      have hsum : ∑ i : Fin (n + 2), (if i.castSucc = lastIdx then (0 : ℝ) else
          x.1.1 i.castSucc / (1 - x.1.1 lastIdx)) =
          (∑ i : Fin (n + 2), x.1.1 i.castSucc) / (1 - x.1.1 lastIdx) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [hcast i]
      rw [hsum]
      have htot := x.1.2.1.2
      rw [Fin.sum_univ_castSucc] at htot
      have hnum : ∑ i : Fin (n + 2), x.1.1 i.castSucc = 1 - x.1.1 lastIdx := by linarith
      rw [hnum, div_self (ne_of_gt hdenom)]
      simp [lastIdx]
  have hproj_cont : Continuous projRaw := by
    refine continuous_pi fun i => ?_
    dsimp only [projRaw]
    by_cases hi : i = lastIdx
    · simp only [hi, ↓reduceIte]; exact continuous_const
    · simp only [hi, ↓reduceIte]
      have hc_i : Continuous (fun x : ↥(bdryOpenV n) => x.1.1 i) :=
        (continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)
      have hc_l : Continuous (fun x : ↥(bdryOpenV n) => x.1.1 lastIdx) :=
        (continuous_apply lastIdx).comp (continuous_subtype_val.comp continuous_subtype_val)
      exact hc_i.div (continuous_const.sub hc_l) (fun x => by
        have hx : x.1.1 lastIdx < 1 := x.2
        exact ne_of_gt (by linarith))
  have hproj_memV : ∀ x : ↥(bdryOpenV n),
      (⟨projRaw x, (hproj_mem x).1⟩ : ↥(simpBdry (n + 1))) ∈ bdryOpenV n := fun x => by
    change projRaw x lastIdx < 1
    rw [(hproj_mem x).2]
    norm_num
  let proj : C(↥(bdryOpenV n), ↥(bdryOpenV n)) :=
    ⟨fun x => ⟨⟨projRaw x, (hproj_mem x).1⟩, hproj_memV x⟩,
      Continuous.subtype_mk (Continuous.subtype_mk hproj_cont (fun x => (hproj_mem x).1)) hproj_memV⟩
  let h1raw : unitInterval × ↥(bdryOpenV n) → Fin (n + 3) → ℝ :=
    fun p i => (1 - (p.1 : ℝ)) * p.2.1.1 i + (p.1 : ℝ) * projRaw p.2 i
  have h1mem : ∀ p : unitInterval × ↥(bdryOpenV n),
      h1raw p ∈ simpBdry (n + 1) ∧ h1raw p lastIdx < 1 := by
    intro p
    have ht0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
    have ht1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
    have hlt : p.2.1.1 lastIdx < 1 := p.2.2
    have hnn : 0 ≤ p.2.1.1 lastIdx := p.2.1.2.1.1 lastIdx
    refine ⟨⟨⟨fun i => add_nonneg
      (mul_nonneg (by linarith) (p.2.1.2.1.1 i))
      (mul_nonneg ht0 ((hproj_mem p.2).1.1.1 i)), ?_⟩, ?_⟩, ?_⟩
    · simp only [h1raw, Finset.sum_add_distrib, ← Finset.mul_sum, p.2.1.2.1.2, (hproj_mem p.2).1.1.2]
      ring
    · by_cases hl0 : p.2.1.1 lastIdx = 0
      · refine ⟨lastIdx, ?_⟩
        simp [h1raw, hl0, (hproj_mem p.2).2]
      · obtain ⟨i, hi⟩ := p.2.1.2.2
        have hne : i ≠ lastIdx := fun h => hl0 (h ▸ hi)
        refine ⟨i, ?_⟩
        simp [h1raw, hi, projRaw, hne]
    · dsimp only [h1raw]
      rw [(hproj_mem p.2).2, mul_zero, add_zero]
      have hmul : (1 - (p.1 : ℝ)) * p.2.1.1 lastIdx ≤ p.2.1.1 lastIdx :=
        mul_le_of_le_one_left hnn (by linarith)
      linarith
  have h1cont : Continuous h1raw := by
    refine continuous_pi fun i => ?_
    have hc_t : Continuous (fun p : unitInterval × ↥(bdryOpenV n) => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hc_x : Continuous (fun p : unitInterval × ↥(bdryOpenV n) => p.2.1.1 i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    have hc_p : Continuous (fun p : unitInterval × ↥(bdryOpenV n) => projRaw p.2 i) :=
      (continuous_apply i).comp (hproj_cont.comp continuous_snd)
    exact ((continuous_const.sub hc_t).mul hc_x).add (hc_t.mul hc_p)
  let H₁ : ContinuousMap.Homotopy (ContinuousMap.id ↥(bdryOpenV n)) proj :=
    { toFun := fun p => ⟨⟨h1raw p, (h1mem p).1⟩, (h1mem p).2⟩
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk h1cont _) _
      map_zero_left := fun x => by
        apply Subtype.ext; apply Subtype.ext; ext i; simp [h1raw]
      map_one_left := fun x => by
        apply Subtype.ext; apply Subtype.ext; ext i; simp [h1raw, proj] }
  let h2raw : unitInterval × ↥(bdryOpenV n) → Fin (n + 3) → ℝ :=
    fun p i => (1 - (p.1 : ℝ)) * projRaw p.2 i + (p.1 : ℝ) * v0Fun i
  have h2mem : ∀ p : unitInterval × ↥(bdryOpenV n),
      h2raw p ∈ simpBdry (n + 1) ∧ h2raw p lastIdx < 1 := by
    intro p
    have ht0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
    have ht1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
    have hlast : h2raw p lastIdx = 0 := by
      simp [h2raw, (hproj_mem p.2).2, v0Fun, Pi.single_eq_of_ne h0ne.symm]
    refine ⟨⟨⟨fun i => add_nonneg
      (mul_nonneg (by linarith) ((hproj_mem p.2).1.1.1 i))
      (mul_nonneg ht0 (hv0_mem.1.1 i)), ?_⟩, lastIdx, hlast⟩, by rw [hlast]; norm_num⟩
    simp only [h2raw, Finset.sum_add_distrib, ← Finset.mul_sum, (hproj_mem p.2).1.1.2, hv0_mem.1.2]
    ring
  have h2cont : Continuous h2raw := by
    refine continuous_pi fun i => ?_
    have hc_t : Continuous (fun p : unitInterval × ↥(bdryOpenV n) => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hc_p : Continuous (fun p : unitInterval × ↥(bdryOpenV n) => projRaw p.2 i) :=
      (continuous_apply i).comp (hproj_cont.comp continuous_snd)
    exact ((continuous_const.sub hc_t).mul hc_p).add (hc_t.mul continuous_const)
  let H₂ : ContinuousMap.Homotopy proj (ContinuousMap.const ↥(bdryOpenV n) v0) :=
    { toFun := fun p => ⟨⟨h2raw p, (h2mem p).1⟩, (h2mem p).2⟩
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk h2cont _) _
      map_zero_left := fun x => by
        apply Subtype.ext; apply Subtype.ext; ext i; simp [h2raw, proj]
      map_one_left := fun x => by
        apply Subtype.ext; apply Subtype.ext; ext i; simp [h2raw, v0] }
  exact (contractible_iff_id_nullhomotopic ↥(bdryOpenV n)).mpr ⟨v0, ⟨H₁.trans H₂⟩⟩

private def bdryInterProj (n : ℕ) :
    C(↥(bdryOpenU n ∩ bdryOpenV n), ↥(simpBdry n)) where
  toFun x := ⟨fun i => x.1.1 i.castSucc / (1 - x.1.1 (Fin.last (n + 2))), by
    have hlt : x.1.1 (Fin.last (n + 2)) < 1 := x.2.2
    have hpos : 0 < x.1.1 (Fin.last (n + 2)) := x.2.1
    have hdenom : 0 < 1 - x.1.1 (Fin.last (n + 2)) := by linarith
    refine ⟨⟨fun i => div_nonneg (x.1.2.1.1 i.castSucc) hdenom.le, ?_⟩, ?_⟩
    · rw [← Finset.sum_div]
      have htot := x.1.2.1.2
      rw [Fin.sum_univ_castSucc] at htot
      have hnum : ∑ i : Fin (n + 2), x.1.1 i.castSucc = 1 - x.1.1 (Fin.last (n + 2)) := by linarith
      rw [hnum, div_self (ne_of_gt hdenom)]
    · obtain ⟨j, hj⟩ := x.1.2.2
      refine Fin.lastCases ?_ (fun i hi => ⟨i, by simp [hi]⟩) j hj
      intro hlast
      linarith⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have hc_i : Continuous (fun x : ↥(bdryOpenU n ∩ bdryOpenV n) => x.1.1 i.castSucc) :=
      (continuous_apply i.castSucc).comp (continuous_subtype_val.comp continuous_subtype_val)
    have hc_l : Continuous (fun x : ↥(bdryOpenU n ∩ bdryOpenV n) => x.1.1 (Fin.last (n + 2))) :=
      (continuous_apply (Fin.last (n + 2))).comp (continuous_subtype_val.comp continuous_subtype_val)
    exact hc_i.div (continuous_const.sub hc_l) (fun x => by
      have hx : x.1.1 (Fin.last (n + 2)) < 1 := x.2.2
      exact ne_of_gt (by linarith))

private def bdryInterIncl (n : ℕ) :
    C(↥(simpBdry n), ↥(bdryOpenU n ∩ bdryOpenV n)) where
  toFun y := ⟨⟨Fin.snoc (α := fun _ => ℝ) (fun i => y.1 i / 2) (1 / 2 : ℝ), by
    refine ⟨⟨fun j => ?_, ?_⟩, ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simp
      · simp only [Fin.snoc_castSucc]
        exact div_nonneg (y.2.1.1 i) (by norm_num)
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, ← Finset.sum_div, y.2.1.2]
      norm_num
    · obtain ⟨i, hi⟩ := y.2.2
      exact ⟨i.castSucc, by simp [Fin.snoc_castSucc, hi]⟩⟩,
    ⟨by change 0 < Fin.snoc (α := fun _ => ℝ) (fun i => y.1 i / 2) (1 / 2 : ℝ) (Fin.last (n + 2))
        simp only [Fin.snoc_last]; norm_num,
     by change Fin.snoc (α := fun _ => ℝ) (fun i => y.1 i / 2) (1 / 2 : ℝ) (Fin.last (n + 2)) < 1
        simp only [Fin.snoc_last]; norm_num⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun j => ?_) _) _
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Fin.snoc_last]; exact continuous_const
    · simp only [Fin.snoc_castSucc]
      exact ((continuous_apply i).comp continuous_subtype_val).div_const 2

private def bdryInterHomotopyEquiv (n : ℕ) :
    ↥(bdryOpenU n ∩ bdryOpenV n) ≃ₕ ↥(simpBdry n) where
  toFun := bdryInterProj n
  invFun := bdryInterIncl n
  left_inv := by
    let hraw : unitInterval × ↥(bdryOpenU n ∩ bdryOpenV n) → Fin (n + 3) → ℝ :=
      fun p j => (1 - (p.1 : ℝ)) * (bdryInterIncl n (bdryInterProj n p.2)).1.1 j +
        (p.1 : ℝ) * p.2.1.1 j
    have hmem : ∀ p : unitInterval × ↥(bdryOpenU n ∩ bdryOpenV n),
        hraw p ∈ simpBdry (n + 1) ∧ 0 < hraw p (Fin.last (n + 2)) ∧
          hraw p (Fin.last (n + 2)) < 1 := by
      intro p
      have ht0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
      have ht1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
      have hpos : 0 < p.2.1.1 (Fin.last (n + 2)) := p.2.2.1
      have hlt : p.2.1.1 (Fin.last (n + 2)) < 1 := p.2.2.2
      have hqp_last : (bdryInterIncl n (bdryInterProj n p.2)).1.1 (Fin.last (n + 2)) = 1 / 2 := by
        simp [bdryInterIncl]
      refine ⟨⟨⟨fun j => add_nonneg
        (mul_nonneg (by linarith) ((bdryInterIncl n (bdryInterProj n p.2)).1.2.1.1 j))
        (mul_nonneg ht0 (p.2.1.2.1.1 j)), ?_⟩, ?_⟩, ?_, ?_⟩
      · simp only [hraw, Finset.sum_add_distrib, ← Finset.mul_sum,
          (bdryInterIncl n (bdryInterProj n p.2)).1.2.1.2, p.2.1.2.1.2]
        ring
      · obtain ⟨j, hj⟩ := p.2.1.2.2
        refine Fin.lastCases (fun hlast => absurd hlast (ne_of_gt hpos)) (fun i hi => ⟨i.castSucc, ?_⟩) j hj
        simp [hraw, bdryInterIncl, bdryInterProj, Fin.snoc_castSucc, hi]
      · dsimp only [hraw]; rw [hqp_last]
        nlinarith
      · dsimp only [hraw]; rw [hqp_last]
        nlinarith
    have hcont : Continuous hraw := by
      refine continuous_pi fun j => ?_
      have hc_t : Continuous (fun p : unitInterval × ↥(bdryOpenU n ∩ bdryOpenV n) => (p.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have hc_qp : Continuous (fun p : unitInterval × ↥(bdryOpenU n ∩ bdryOpenV n) =>
          (bdryInterIncl n (bdryInterProj n p.2)).1.1 j) :=
        (continuous_apply j).comp (continuous_subtype_val.comp (continuous_subtype_val.comp
          (((bdryInterIncl n).comp (bdryInterProj n)).continuous.comp continuous_snd)))
      have hc_x : Continuous (fun p : unitInterval × ↥(bdryOpenU n ∩ bdryOpenV n) => p.2.1.1 j) :=
        (continuous_apply j).comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
      exact ((continuous_const.sub hc_t).mul hc_qp).add (hc_t.mul hc_x)
    refine ⟨{
      toFun := fun p => ⟨⟨hraw p, (hmem p).1⟩, ⟨(hmem p).2.1, (hmem p).2.2⟩⟩
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk hcont _) _
      map_zero_left := fun x => by
        apply Subtype.ext; apply Subtype.ext; ext j; simp [hraw]
      map_one_left := fun x => by
        apply Subtype.ext; apply Subtype.ext; ext j; simp [hraw] }⟩
  right_inv := by
    have heq : (bdryInterProj n).comp (bdryInterIncl n) = ContinuousMap.id ↥(simpBdry n) := by
      ext y i
      simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply, bdryInterProj, bdryInterIncl,
        ContinuousMap.coe_mk, Fin.snoc_castSucc, Fin.snoc_last]
      ring
    rw [heq]

private lemma bdryInterProj_swap01 (n : ℕ) :
    let fUV : C(↥(bdryOpenU n ∩ bdryOpenV n), ↥(bdryOpenU n ∩ bdryOpenV n)) :=
      restrictSubspaceMap (swap01Map (n + 1))
        (fun x hx => ⟨swap01Map_mem_U n x hx.1, swap01Map_mem_V n x hx.2⟩)
    TopCat.ofHom fUV ≫ TopCat.ofHom (bdryInterProj n) =
      TopCat.ofHom (bdryInterProj n) ≫ TopCat.ofHom (swap01Map n) := by
  intro fUV
  have hcm : (bdryInterProj n).comp fUV = (swap01Map n).comp (bdryInterProj n) := by
    ext x i
    simp only [ContinuousMap.comp_apply, bdryInterProj, fUV, restrictSubspaceMap, swap01Map,
      ContinuousMap.coe_mk]
    rw [swap01Equiv_castSucc, swap01Equiv_last]
  exact congrArg TopCat.ofHom hcm

private def simpBdryZeroHomeomorphBool : ↥(simpBdry 0) ≃ₜ Bool := by
  let toFun : ↥(simpBdry 0) → Bool := fun x => decide (x.1 1 = 1)
  let invFun : Bool → ↥(simpBdry 0) := fun b =>
    ⟨fun i => if (i = 1) = b then 1 else 0, by
      cases b
      · refine ⟨⟨fun i => by fin_cases i <;> norm_num, ?_⟩, 1, by simp⟩
        rw [Fin.sum_univ_two]; norm_num
      · refine ⟨⟨fun i => by fin_cases i <;> norm_num, ?_⟩, 0, by simp⟩
        rw [Fin.sum_univ_two]; norm_num⟩
  have hcoord : ∀ x : ↥(simpBdry 0),
      (x.1 0 = 1 ∧ x.1 1 = 0) ∨ (x.1 0 = 0 ∧ x.1 1 = 1) := by
    intro x
    have hsum : x.1 0 + x.1 1 = 1 := by
      have := x.2.1.2; rw [Fin.sum_univ_two] at this; exact this
    obtain ⟨i, hi⟩ := x.2.2
    fin_cases i
    · simp only [Fin.zero_eta] at hi
      right; exact ⟨hi, by linarith⟩
    · simp only [Fin.mk_one] at hi
      left; exact ⟨by linarith, hi⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    apply Subtype.ext; ext i
    rcases hcoord x with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · fin_cases i <;> simp [invFun, toFun, h0, h1]
    · fin_cases i <;> simp [invFun, toFun, h0, h1]
  have hright : Function.RightInverse invFun toFun := by
    intro b
    cases b <;> simp [invFun, toFun]
  have htoCont : Continuous toFun := by
    rw [continuous_discrete_rng]
    intro b
    cases b
    · have hpre : toFun ⁻¹' {false} = {x | x.1 1 < (1 / 2 : ℝ)} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, toFun,
          decide_eq_false_iff_not]
        rcases hcoord x with ⟨_, h1⟩ | ⟨_, h1⟩
        · rw [h1]; norm_num
        · rw [h1]; norm_num
      rw [hpre]
      exact isOpen_lt ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val) continuous_const
    · have hpre : toFun ⁻¹' {true} = {x | (1 / 2 : ℝ) < x.1 1} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, toFun,
          decide_eq_true_eq]
        rcases hcoord x with ⟨_, h1⟩ | ⟨_, h1⟩
        · rw [h1]; norm_num
        · rw [h1]; norm_num
      rw [hpre]
      exact isOpen_lt continuous_const ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val)
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      continuous_toFun := htoCont
      continuous_invFun := continuous_of_discreteTopology }

private lemma simpBdryZeroHomeomorphBool_apply (x : ↥(simpBdry 0)) :
    simpBdryZeroHomeomorphBool x = decide (x.1 1 = 1) := rfl

private def simpBdryZeroToBool : C(↥(simpBdry 0), Bool) :=
  ⟨simpBdryZeroHomeomorphBool, simpBdryZeroHomeomorphBool.continuous⟩

private lemma swap01Map_apply (k : ℕ) (x : ↥(simpBdry k)) (i : Fin (k + 2)) :
    (swap01Map k x).1 i = x.1 (swap01Equiv k i) := rfl

private lemma simpBdryZeroHomeomorphBool_swap :
    TopCat.ofHom (swap01Map 0) ≫ TopCat.ofHom simpBdryZeroToBool =
      TopCat.ofHom simpBdryZeroToBool ≫
        TopCat.ofHom ⟨Bool.not, continuous_of_discreteTopology⟩ := by
  have hcm : simpBdryZeroToBool.comp (swap01Map 0) =
      (⟨Bool.not, continuous_of_discreteTopology⟩ : C(Bool, Bool)).comp simpBdryZeroToBool := by
    ext x
    have hsum : x.1 0 + x.1 1 = 1 := by
      have := x.2.1.2; rw [Fin.sum_univ_two] at this; exact this
    obtain ⟨i, hi⟩ := x.2.2
    have hswap1 : swap01Equiv 0 1 = 0 := Equiv.swap_apply_right _ _
    have hval : (swap01Map 0 x).1 1 = x.1 0 := by
      rw [swap01Map_apply, hswap1]
    simp only [ContinuousMap.comp_apply, simpBdryZeroToBool, ContinuousMap.coe_mk,
      simpBdryZeroHomeomorphBool_apply, hval]
    fin_cases i
    · simp only [Fin.zero_eta] at hi
      have h1 : x.1 1 = 1 := by linarith
      simp [hi, h1]
    · simp only [Fin.mk_one] at hi
      have h0 : x.1 0 = 1 := by linarith
      have h1 : x.1 1 ≠ 1 := by linarith
      simp [h0, h1]
  exact congrArg TopCat.ofHom hcm

private lemma swap01Map_homology_neg_id :
    ∀ n : ℕ, (integralSingularHomology (n + 1)).map (TopCat.ofHom (swap01Map (n + 1))) =
      (-1 : ℤ) • 𝟙 ((integralSingularHomology (n + 1)).obj (TopCat.of ↥(simpBdry (n + 1)))) := by
  intro n
  induction n with
  | zero =>
    have : ContractibleSpace ↥(bdryOpenU 0) := contractible_bdryOpenU 0
    have : ContractibleSpace ↥(bdryOpenV 0) := contractible_bdryOpenV 0
    let hU := isOpen_bdryOpenU 0
    let hV := isOpen_bdryOpenV 0
    let hUV := bdryOpenU_union_V 0
    let dMV0 := (openCoverSmallHomologyIso (bdryOpenU 0) (bdryOpenV 0) hU hV hUV 1).inv ≫
      smallMayerVietorisBoundary (bdryOpenU 0) (bdryOpenV 0) 0
    let eInter := integralHomologyHomotopyIso (bdryInterHomotopyEquiv 0) 0
    let eBool : (integralSingularHomology 0).obj (TopCat.of ↥(simpBdry 0)) ≅
        (integralSingularHomology 0).obj (TopCat.of Bool) :=
      (integralSingularHomology 0).mapIso
        (TopCat.isoOfHomeo simpBdryZeroHomeomorphBool)
    let Φ := dMV0 ≫ eInter.hom ≫ eBool.hom
    have : Mono dMV0 := openCoverMayerVietoris_mono (bdryOpenU 0) (bdryOpenV 0) hU hV hUV 0
    have : Mono Φ := mono_comp _ _
    let fUV : C(↥(bdryOpenU 0 ∩ bdryOpenV 0), ↥(bdryOpenU 0 ∩ bdryOpenV 0)) :=
      restrictSubspaceMap (swap01Map 1)
        (fun x hx => ⟨swap01Map_mem_U 0 x hx.1, swap01Map_mem_V 0 x hx.2⟩)
    have hnat1 : (integralSingularHomology 1).map (TopCat.ofHom (swap01Map 1)) ≫ dMV0 =
        dMV0 ≫ (integralSingularHomology 0).map (TopCat.ofHom fUV) :=
      openCoverMayerVietoris_naturality (bdryOpenU 0) (bdryOpenV 0) hU hV hUV
        (swap01Map 1) (swap01Map_mem_U 0) (swap01Map_mem_V 0) 0
    have hnat2 : (integralSingularHomology 0).map (TopCat.ofHom fUV) ≫ eInter.hom =
        eInter.hom ≫ (integralSingularHomology 0).map (TopCat.ofHom (swap01Map 0)) := by
      dsimp only [eInter, integralHomologyHomotopyIso, bdryInterHomotopyEquiv]
      rw [← Functor.map_comp, ← Functor.map_comp, bdryInterProj_swap01 0]
    have hnat3 : (integralSingularHomology 0).map (TopCat.ofHom (swap01Map 0)) ≫ eBool.hom =
        eBool.hom ≫ (integralSingularHomology 0).map
          (TopCat.ofHom ⟨Bool.not, continuous_of_discreteTopology⟩) := by
      have heBool : eBool.hom = (integralSingularHomology 0).map (TopCat.ofHom simpBdryZeroToBool) := rfl
      rw [heBool, ← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (integralSingularHomology 0).map simpBdryZeroHomeomorphBool_swap
    have hΦnat : (integralSingularHomology 1).map (TopCat.ofHom (swap01Map 1)) ≫ Φ =
        Φ ≫ (integralSingularHomology 0).map
          (TopCat.ofHom ⟨Bool.not, continuous_of_discreteTopology⟩) := by
      calc (integralSingularHomology 1).map (TopCat.ofHom (swap01Map 1)) ≫ Φ
          = ((integralSingularHomology 1).map (TopCat.ofHom (swap01Map 1)) ≫ dMV0) ≫
              eInter.hom ≫ eBool.hom := by simp only [Φ, Category.assoc]
        _ = dMV0 ≫ ((integralSingularHomology 0).map (TopCat.ofHom fUV) ≫ eInter.hom) ≫
              eBool.hom := by rw [hnat1]; simp only [Category.assoc]
        _ = dMV0 ≫ eInter.hom ≫
              ((integralSingularHomology 0).map (TopCat.ofHom (swap01Map 0)) ≫ eBool.hom) := by
            rw [hnat2]; simp only [Category.assoc]
        _ = Φ ≫ (integralSingularHomology 0).map
              (TopCat.ofHom ⟨Bool.not, continuous_of_discreteTopology⟩) := by
            rw [hnat3]; simp only [Φ, Category.assoc]
    have haug : Φ ≫ (integralSingularHomology 0).map
        (TopCat.ofHom (ContinuousMap.const Bool PUnit.unit)) = 0 := by
      have hconst : TopCat.ofHom (bdryInterProj 0) ≫
          TopCat.ofHom simpBdryZeroToBool ≫
          TopCat.ofHom (ContinuousMap.const Bool PUnit.unit) =
          subspaceInclusionOfLE (Set.inter_subset_left : bdryOpenU 0 ∩ bdryOpenV 0 ⊆ bdryOpenU 0) ≫
            TopCat.ofHom (ContinuousMap.const ↥(bdryOpenU 0) PUnit.unit) := rfl
      have h0 := openCoverMayerVietoris_comp_inl_zero (bdryOpenU 0) (bdryOpenV 0) hU hV hUV 0
      dsimp only [Φ, eInter, integralHomologyHomotopyIso, bdryInterHomotopyEquiv, eBool]
      simp only [Functor.mapIso_hom, Category.assoc]
      change dMV0 ≫ (integralSingularHomology 0).map (TopCat.ofHom (bdryInterProj 0)) ≫
        (integralSingularHomology 0).map (TopCat.ofHom simpBdryZeroToBool) ≫
        (integralSingularHomology 0).map (TopCat.ofHom (ContinuousMap.const Bool PUnit.unit)) = 0
      rw [← Functor.map_comp, ← Functor.map_comp, hconst, Functor.map_comp, ← Category.assoc,
        h0, Limits.zero_comp]
    have hbool := bool_swap_on_aug_kernel Φ haug
    apply (cancel_mono Φ).mp
    rw [hΦnat, hbool, Preadditive.zsmul_comp, Category.id_comp]
  | succ m ih =>
    have : ContractibleSpace ↥(bdryOpenU (m + 1)) := contractible_bdryOpenU (m + 1)
    have : ContractibleSpace ↥(bdryOpenV (m + 1)) := contractible_bdryOpenV (m + 1)
    let hU := isOpen_bdryOpenU (m + 1)
    let hV := isOpen_bdryOpenV (m + 1)
    let hUV := bdryOpenU_union_V (m + 1)
    let dMV := (openCoverSmallHomologyIso (bdryOpenU (m + 1)) (bdryOpenV (m + 1)) hU hV hUV (m + 2)).inv ≫
      smallMayerVietorisBoundary (bdryOpenU (m + 1)) (bdryOpenV (m + 1)) (m + 1)
    let eInter := integralHomologyHomotopyIso (bdryInterHomotopyEquiv (m + 1)) (m + 1)
    let Φ := dMV ≫ eInter.hom
    have : Mono dMV := openCoverMayerVietoris_mono (bdryOpenU (m + 1)) (bdryOpenV (m + 1)) hU hV hUV (m + 1)
    have : Mono Φ := mono_comp _ _
    let fUV : C(↥(bdryOpenU (m + 1) ∩ bdryOpenV (m + 1)), ↥(bdryOpenU (m + 1) ∩ bdryOpenV (m + 1))) :=
      restrictSubspaceMap (swap01Map (m + 2))
        (fun x hx => ⟨swap01Map_mem_U (m + 1) x hx.1, swap01Map_mem_V (m + 1) x hx.2⟩)
    have hnat1 : (integralSingularHomology (m + 2)).map (TopCat.ofHom (swap01Map (m + 2))) ≫ dMV =
        dMV ≫ (integralSingularHomology (m + 1)).map (TopCat.ofHom fUV) :=
      openCoverMayerVietoris_naturality (bdryOpenU (m + 1)) (bdryOpenV (m + 1)) hU hV hUV
        (swap01Map (m + 2)) (swap01Map_mem_U (m + 1)) (swap01Map_mem_V (m + 1)) (m + 1)
    have hnat2 : (integralSingularHomology (m + 1)).map (TopCat.ofHom fUV) ≫ eInter.hom =
        eInter.hom ≫ (integralSingularHomology (m + 1)).map (TopCat.ofHom (swap01Map (m + 1))) := by
      dsimp only [eInter, integralHomologyHomotopyIso, bdryInterHomotopyEquiv]
      rw [← Functor.map_comp, ← Functor.map_comp, bdryInterProj_swap01 (m + 1)]
    apply (cancel_mono Φ).mp
    dsimp only [Φ]
    rw [← Category.assoc, hnat1, Category.assoc, hnat2, ih, Preadditive.comp_zsmul, Category.comp_id,
      Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.id_comp]

private theorem reflection_acts_neg_one : OMA.R_mo_361723_R1_H4_R1_H2_R1.H1 := by
  intro n hn O B τ Hn rB hrB
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  let eO : Fin (m + 3) ≃ Option (Fin (m + 2)) :=
    { toFun := Fin.cases none some
      invFun := Option.elim' 0 Fin.succ
      left_inv := fun j => Fin.cases rfl (fun _ => rfl) j
      right_inv := fun a => by cases a <;> rfl }
  have h1succ : (1 : Fin (m + 3)) = (0 : Fin (m + 2)).succ := by apply Fin.ext; simp
  have heO0 : eO (0 : Fin (m + 3)) = none := rfl
  have heO1 : eO (1 : Fin (m + 3)) = some 0 := by rw [h1succ]; rfl
  have heO_swap : ∀ j : Fin (m + 3), eO (swap01Equiv (m + 1) j) = τ (eO j) := by
    intro j
    dsimp only [swap01Equiv, τ]
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [Equiv.swap_apply_left, heO0, heO1, Equiv.swap_apply_left]
    · by_cases hi : i = 0
      · subst hi
        rw [← h1succ, Equiv.swap_apply_right, heO0, heO1, Equiv.swap_apply_right]
      · have hne0 : i.succ ≠ (0 : Fin (m + 3)) := Fin.succ_ne_zero i
        have hne1 : i.succ ≠ (1 : Fin (m + 3)) := by
          intro h; apply hi; apply Fin.ext
          have := congrArg Fin.val h; simp at this; omega
        have hne_none : (some i : Option (Fin (m + 2))) ≠ none := Option.some_ne_none i
        have hne_s0 : (some i : Option (Fin (m + 2))) ≠ some 0 := fun h => hi (Option.some.inj h)
        rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
        simp [eO, Equiv.swap_apply_of_ne_of_ne hne_none hne_s0]
  have htoMem : ∀ x : ↥B, (fun j : Fin (m + 3) => x.1 (eO j)) ∈ simpBdry (m + 1) := fun x => by
    refine ⟨⟨fun j => x.2.1.1 (eO j), ?_⟩, ?_⟩
    · rw [Equiv.sum_comp eO x.1]; exact x.2.1.2
    · obtain ⟨a, ha⟩ := x.2.2; exact ⟨eO.symm a, by simp [ha]⟩
  have htoCont : Continuous (fun x : ↥B => fun j : Fin (m + 3) => x.1 (eO j)) :=
    continuous_pi fun j => (continuous_apply (eO j)).comp continuous_subtype_val
  let toBdry : C(↥B, ↥(simpBdry (m + 1))) :=
    ⟨fun x => ⟨fun j => x.1 (eO j), htoMem x⟩, Continuous.subtype_mk htoCont htoMem⟩
  have hfromMem : ∀ y : ↥(simpBdry (m + 1)), (fun a : O => y.1 (eO.symm a)) ∈ B := fun y => by
    refine ⟨⟨fun a => y.2.1.1 (eO.symm a), ?_⟩, ?_⟩
    · rw [Equiv.sum_comp eO.symm y.1]; exact y.2.1.2
    · obtain ⟨j, hj⟩ := y.2.2; exact ⟨eO j, by simp [hj]⟩
  have hfromCont : Continuous (fun y : ↥(simpBdry (m + 1)) => fun a : O => y.1 (eO.symm a)) :=
    continuous_pi fun a => (continuous_apply (eO.symm a)).comp continuous_subtype_val
  let fromBdry : C(↥(simpBdry (m + 1)), ↥B) :=
    ⟨fun y => ⟨fun a => y.1 (eO.symm a), hfromMem y⟩, Continuous.subtype_mk hfromCont hfromMem⟩
  have hcomp_id : TopCat.ofHom toBdry ≫ TopCat.ofHom fromBdry = 𝟙 (TopCat.of ↥B) := by
    have hcm : fromBdry.comp toBdry = ContinuousMap.id ↥B := by
      ext x a
      simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply, fromBdry, toBdry,
        ContinuousMap.coe_mk, Equiv.apply_symm_apply]
    exact congrArg TopCat.ofHom hcm
  have hconj : TopCat.ofHom rB =
      TopCat.ofHom toBdry ≫ TopCat.ofHom (swap01Map (m + 1)) ≫ TopCat.ofHom fromBdry := by
    have hcm : rB = fromBdry.comp ((swap01Map (m + 1)).comp toBdry) := by
      ext x a
      simp only [ContinuousMap.comp_apply, fromBdry, swap01Map, toBdry, ContinuousMap.coe_mk]
      rw [hrB x a, heO_swap, Equiv.apply_symm_apply]
    exact congrArg TopCat.ofHom hcm
  have hswap := swap01Map_homology_neg_id m
  change (integralSingularHomology (m + 1)).map (TopCat.ofHom rB) =
    (-1 : ℤ) • 𝟙 ((integralSingularHomology (m + 1)).obj (TopCat.of ↥B))
  rw [hconj, Functor.map_comp, Functor.map_comp, hswap, Preadditive.zsmul_comp, Category.id_comp,
    Preadditive.comp_zsmul, ← Functor.map_comp, hcomp_id, CategoryTheory.Functor.map_id]

end SimplexBoundaryGeometry

end SimplexBoundaryReflection

end

end OMA.P_mo_361723_R1_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_361723_R1_H4_R1_H2_R1.H1 :=
  OMA.P_mo_361723_R1_H4_R1_H2_R1_H1.reflection_acts_neg_one
