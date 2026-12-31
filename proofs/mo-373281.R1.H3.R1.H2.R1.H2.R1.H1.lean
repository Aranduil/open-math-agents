import OMAReductions.R_mo_373281_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H1


/-!
Integral sphere homology, using the PoincareLib construction of the singular subdivision, excision and sphere recurrence.
Adapted from the PoincareLib contributors, LehengChen/PoincareConjecture at
60de1a94ca7038d04ed123b490a3229f8aa5fa75, via frenzymath/Poincare-Conjecture at
432c38f2aa5a30efb13871292d17b4a3309a496a and its byte-identical PoincareLib
delivery in frenzymath/PoincareConjecture at 62db01af9388dc1d9b56b66d6674f4c09b2318a2.
Licensed under Apache-2.0. Copyright (c) 2026 The PoincareLib contributors.
The original module names are preserved in section headings. This adaptation makes
category composition explicit, combines the modules, transports the module-valued
homology to abelian groups and applies the sphere recurrence in all positive degrees.
-/

noncomputable section FzIntegralRelativeChains

/-!
# Actual integral relative singular chains

Relative chains are the cokernel of the actual subspace-chain inclusion.
The coefficient object and all topological spaces retain the same universe.
Homotopies of pairs descend the natural singular prism through these cokernels.
-/


open CategoryTheory Limits MonoidalCategory
open scoped Simplicial BigOperators unitInterval

universe u

namespace Poincare.Topology

abbrev integralCoefficient : ModuleCat.{u} Int :=
  ModuleCat.of Int (ULift.{u} Int)

abbrev integralChainsFunctor :
    TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} Int) Nat :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} Int)).obj
    integralCoefficient

abbrev ic (X : Type u) [TopologicalSpace X] :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  integralChainsFunctor.obj (TopCat.of X)

abbrev integralHomology (X : Type u) [TopologicalSpace X] (n : Nat) :
    ModuleCat.{u} Int :=
  (ic X).homology n

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def integralSubspaceChains (A : Set X) : ic A ⟶ ic X :=
  integralChainsFunctor.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)

theorem integralSubspaceChains_mono (A : Set X) : Mono (integralSubspaceChains A) := by
  let i : TopCat.of A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let : Mono i := (TopCat.mono_iff_injective i).mpr Subtype.val_injective
  change Mono (integralChainsFunctor.map i)
  infer_instance

abbrev integralRelativeChains (A : Set X) : ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (integralSubspaceChains A)

abbrev integralRelativeHomology (A : Set X) (n : Nat) : ModuleCat.{u} Int :=
  (integralRelativeChains A).homology n

abbrev integralRelativeProjection (A : Set X) :
    ic X ⟶ integralRelativeChains A :=
  cokernel.π (integralSubspaceChains A)

abbrev integralToRelativeHomology (A : Set X) (n : Nat) :
    integralHomology X n ⟶ integralRelativeHomology A n :=
  HomologicalComplex.homologyMap (integralRelativeProjection A) n

def integralRelativeMap (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) : integralRelativeChains A ⟶ integralRelativeChains B :=
  cokernel.map (integralSubspaceChains A) (integralSubspaceChains B)
    (integralChainsFunctor.map (TopCat.ofHom
      ⟨fun a : A => ⟨f a, hf a.property⟩,
        (f.continuous.comp continuous_subtype_val).subtype_mk _⟩))
    (integralChainsFunctor.map (TopCat.ofHom f)) (by
      simp only [integralSubspaceChains, ← Functor.map_comp]
      rfl)

theorem integralRelativeMap_projection (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : Set.MapsTo f A B) :
    (CategoryStruct.comp (integralRelativeProjection A ) ( integralRelativeMap f hf)) =
      (CategoryStruct.comp (integralChainsFunctor.map (TopCat.ofHom f) ) ( integralRelativeProjection B)) :=
  cokernel.π_desc _ _ _

abbrev integralPairSequence (A : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{u} Int) Nat) :=
  ShortComplex.cokernelSequence (integralSubspaceChains A)

theorem integralPairSequence_shortExact (A : Set X) :
    (integralPairSequence A).ShortExact where
  exact := ShortComplex.cokernelSequence_exact (integralSubspaceChains A)
  mono_f := integralSubspaceChains_mono A

theorem integral_contractible_homology_isZero
    (X : Type u) [TopologicalSpace X] [ContractibleSpace X]
    (n : Nat) (hn : n ≠ 0) : IsZero (integralHomology X n) := by
  obtain ⟨x, ⟨H⟩⟩ := id_nullhomotopic X
  let a : TopCat.of X ⟶ TopCat.of (ULift.{u} Unit) :=
    TopCat.ofHom (ContinuousMap.const X (ULift.up ()))
  let b : TopCat.of (ULift.{u} Unit) ⟶ TopCat.of X :=
    TopCat.ofHom (ContinuousMap.const (ULift.{u} Unit) x)
  have hz : IsZero (integralHomology (ULift.{u} Unit) n) :=
    AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{u} Int) n integralCoefficient (TopCat.of (ULift.{u} Unit)) hn
  have H' : TopCat.Homotopy (𝟙 (TopCat.of X)) ((CategoryStruct.comp (a ) ( b))) := H
  have heq := H'.congr_homologyMap_singularChainComplexFunctor integralCoefficient n
  rw [IsZero.iff_id_eq_zero]
  have hmap : HomologicalComplex.homologyMap (integralChainsFunctor.map ((CategoryStruct.comp (a ) ( b)))) n = 0 := by
    rw [Functor.map_comp, HomologicalComplex.homologyMap_comp]
    rw [hz.eq_of_tgt (HomologicalComplex.homologyMap (integralChainsFunctor.map a) n) 0,
      zero_comp]
  have hid : HomologicalComplex.homologyMap
      (integralChainsFunctor.map (𝟙 (TopCat.of X))) n = 0 := heq.trans hmap
  rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] at hid
  exact hid

end Poincare.Topology

end FzIntegralRelativeChains

noncomputable section FzIntegralChainCoordinates

/-!
# Coordinates of actual integral singular chains

The coproduct coordinates are indexed by continuous maps from the standard
simplex. Subspace chains correspond to the coordinates whose entire simplex
image lies in the subspace. The resulting splitting is degreewise.
-/


open CategoryTheory Limits
open scoped Simplicial BigOperators

universe u

namespace Poincare.Topology

abbrev isp (n : Nat) := stdSimplex Real (Fin (n + 1))

def integralSimplexFace (n : Nat) (i : Fin (n + 2)) :
    C(isp n, isp (n + 1)) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def isg {n : Nat} (s : C(isp n, X)) :
    integralCoefficient.{u} ⟶ (ic X).X n :=
  (TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
    (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s)

def integralChainCoordinates (X : Type u) [TopologicalSpace X] (n : Nat) :
    (ic X).X n ≃ₗ[Int]
      (C(isp n, X) →₀ ULift.{u} Int) :=
  let S := TopCat.toSSet.obj (TopCat.of X)
  let e := (S.isColimitChainComplexXCofan integralCoefficient n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
  e.toLinearEquiv.trans
    (Finsupp.domLCongr ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)))

theorem integralChainCoordinates_generator {n : Nat}
    (s : C(isp n, X)) (a : ULift.{u} Int) :
    integralChainCoordinates X n (isg s a) = Finsupp.single s a := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let e := (S.isColimitChainComplexXCofan integralCoefficient n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
  have hι := IsColimit.comp_coconePointUniqueUpToIso_hom
    (S.isColimitChainComplexXCofan integralCoefficient n)
    (ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (S.obj (Opposite.op ⦋n⦌)))
    (Discrete.mk (E.symm s))
  have he : e.hom (isg s a) = Finsupp.single (E.symm s) a :=
    congrArg (fun f => f a) hι
  change Finsupp.domLCongr (R := Int) (M := ULift.{u} Int) E
    (e.hom (isg s a)) = Finsupp.single s a
  rw [he, Finsupp.domLCongr_single, E.apply_symm_apply]

theorem integralSingularGenerator_boundary {n : Nat}
    (s : C(isp (n + 1), X)) :
    (CategoryStruct.comp (isg s ) ( (ic X).d (n + 1) n)) =
      ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
        isg (s.comp (integralSimplexFace n i)) := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let E := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)
  let E' := (TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n + 1⦌)
  change (CategoryStruct.comp (S.ιChainComplex (E'.symm s) ) ( (S.chainComplex integralCoefficient).d (n + 1) n)) =
    ∑ i : Fin (n + 2), ((-1 : Int) ^ i.val) •
      S.ιChainComplex (E.symm (s.comp (integralSimplexFace n i)))
  rw [SSet.ιChainComplex_d]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun x : S.obj (Opposite.op ⦋n⦌) =>
    ((-1 : Int) ^ i.val) • S.ιChainComplex (R := integralCoefficient) x)
  apply E.injective
  ext z
  change (TopCat.of X).toSSetObjEquiv _ (S.δ i (E'.symm s)) z =
    (E (E.symm (s.comp (integralSimplexFace n i)))) z
  rw [TopCat.toSSetObjEquiv_δ_apply, E'.apply_symm_apply, E.apply_symm_apply]
  rfl

theorem integralSingularGenerator_map {n : Nat}
    (s : C(isp n, X)) (f : C(X, Y)) :
    (CategoryStruct.comp (isg s ) (
      (integralChainsFunctor.map (TopCat.ofHom f)).f n)) =
        isg (f.comp s) := by
  change (CategoryStruct.comp ((TopCat.toSSet.obj (TopCat.of X)).ιChainComplex
      (((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm s) ) (
      (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) integralCoefficient).f n)) =
    (TopCat.toSSet.obj (TopCat.of Y)).ιChainComplex
      (((TopCat.of Y).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm (f.comp s))
  rw [SSet.ι_chainComplexMap_f]
  rfl

theorem integral_subspace_range_iff (A : Set X) (n : Nat)
    (c : (ic X).X n) :
    c ∈ LinearMap.range ((integralSubspaceChains A).f n).hom ↔
      ∀ s ∈ (integralChainCoordinates X n c).support, Set.range s ⊆ A := by
  classical
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : C(isp n, A) → C(isp n, X) := fun s => v.comp s
  let i := (integralSubspaceChains A).f n
  let EA := integralChainCoordinates A n
  let EX := integralChainCoordinates X n
  have hf : Function.Injective f := by
    intro s t h
    ext z
    exact congrArg (fun k : C(isp n, X) => k z) h
  have hgen (s : C(isp n, A)) :
      (CategoryStruct.comp (isg s ) ( i)) = isg (f s) :=
    integralSingularGenerator_map s v
  have hcoord : EX.toLinearMap.comp (i.hom.comp EA.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} Int) Int f := by
    apply Finsupp.lhom_ext
    intro s a
    change EX (i (EA.symm (Finsupp.single s a))) =
      Finsupp.mapDomain f (Finsupp.single s a)
    have hs : EA.symm (Finsupp.single s a) = isg s a := by
      apply EA.injective
      rw [EA.apply_symm_apply]
      exact (integralChainCoordinates_generator s a).symm
    have hg : i (isg s a) = isg (f s) a :=
      congrArg (fun k => k a) (hgen s)
    rw [hs, hg, integralChainCoordinates_generator, Finsupp.mapDomain_single]
  have happ (a : (ic A).X n) :
      EX (i a) = Finsupp.mapDomain f (EA a) := by
    have h := LinearMap.congr_fun hcoord (EA a)
    change EX (i (EA.symm (EA a))) = Finsupp.mapDomain f (EA a) at h
    simpa only [EA.symm_apply_apply] using h
  have hfrange (s : C(isp n, X)) :
      s ∈ Set.range f ↔ Set.range s ⊆ A := by
    constructor
    · rintro ⟨t, rfl⟩ y ⟨z, rfl⟩
      exact (t z).property
    · intro hs
      refine ⟨⟨fun z => ⟨s z, hs ⟨z, rfl⟩⟩, s.continuous.subtype_mk _⟩, ?_⟩
      ext z
      rfl
  have hrange : c ∈ LinearMap.range i.hom ↔ EX c ∈ Set.range (Finsupp.mapDomain f) := by
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨EA a, (happ a).symm⟩
    · rintro ⟨a, ha⟩
      refine ⟨EA.symm a, EX.injective ?_⟩
      rw [happ, EA.apply_symm_apply, ha]
  change c ∈ LinearMap.range i.hom ↔ ∀ s ∈ (EX c).support, Set.range s ⊆ A
  rw [hrange, Finsupp.mem_range_mapDomain_iff f hf]
  constructor
  · intro h s hs
    apply (hfrange s).mp
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hs) (h s hn)
  · intro h s hs
    by_contra hn
    exact hs ((hfrange s).mpr (h s (Finsupp.mem_support_iff.mpr hn)))

theorem integral_chain_finite_representation (n : Nat)
    (c : (ic X).X n) :
    c = ∑ s ∈ (integralChainCoordinates X n c).support,
      isg s (integralChainCoordinates X n c s) := by
  apply (integralChainCoordinates X n).injective
  simp only [map_sum]
  calc
    integralChainCoordinates X n c =
        ∑ s ∈ (integralChainCoordinates X n c).support,
          Finsupp.single s (integralChainCoordinates X n c s) :=
      (Finsupp.sum_single (integralChainCoordinates X n c)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      exact (integralChainCoordinates_generator s _).symm

end Poincare.Topology

end FzIntegralChainCoordinates

noncomputable section FzIntegralHomologyZero

/-!
# The augmentation of integral homology in degree zero

Point classes generate degree-zero singular homology. The augmentation sends
each point class to one and is natural for every continuous map.
-/


open CategoryTheory Limits
open scoped Simplicial

universe u

namespace Poincare.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def integralHomologyZeroAugmentation (X : Type u) [TopologicalSpace X] :
    integralHomology X 0 ⟶ integralCoefficient :=
  (TopCat.of X).singularHomology₀ε integralCoefficient

def integralPointClass (x : X) : integralCoefficient ⟶ integralHomology X 0 :=
  (CategoryStruct.comp ((ic X).liftCycles
    (isg (ContinuousMap.const (isp 0) x))
    0 (by simp) (by simp) ) ( (ic X).homologyπ 0))

theorem integralPointClass_augmentation (x : X) :
    (CategoryStruct.comp (integralPointClass x ) ( integralHomologyZeroAugmentation X)) = 𝟙 _ := by
  exact (TopCat.toSSet.obj (TopCat.of X)).liftCycles_ιChainComplex_homologyπ_homology₀ε
    integralCoefficient _

theorem integralHomologyZero_hom_ext {M : ModuleCat.{u} Int}
    (f g : integralHomology X 0 ⟶ M)
    (h : ∀ x : X, (CategoryStruct.comp (integralPointClass x ) ( f)) = (CategoryStruct.comp (integralPointClass x ) ( g))) : f = g := by
  let K := ic X
  let e := K.iCyclesIso 0 0 (by simp) (by simp)
  apply (cancel_epi (K.homologyπ 0)).mp
  apply (cancel_epi e.inv).mp
  apply SSet.chainComplex_hom_ext
  intro z
  obtain ⟨s, rfl⟩ := ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋0⦌)).symm.surjective z
  have hs : s = ContinuousMap.const (isp 0) (s default) := by
    ext t
    exact congrArg s (Subsingleton.elim t default)
  have hl : (CategoryStruct.comp (isg s ) ( e.inv)) =
      K.liftCycles (isg s) 0 (by simp) (by simp) := by
    apply (cancel_mono (K.iCycles 0)).mp
    rw [Category.assoc, HomologicalComplex.iCyclesIso_inv_hom_id,
      Category.comp_id, HomologicalComplex.liftCycles_i]
  change (CategoryStruct.comp (isg s ) ( (CategoryStruct.comp (e.inv ) ( (CategoryStruct.comp (K.homologyπ 0 ) ( f)))))) =
    (CategoryStruct.comp (isg s ) ( (CategoryStruct.comp (e.inv ) ( (CategoryStruct.comp (K.homologyπ 0 ) ( g))))))
  rw [← Category.assoc (isg s), hl,
    ← Category.assoc (isg s), hl, hs]
  exact h (s default)

theorem integralPointClass_map (f : C(X, Y)) (x : X) :
    (CategoryStruct.comp (integralPointClass x ) ( HomologicalComplex.homologyMap
        (integralChainsFunctor.map (TopCat.ofHom f)) 0)) = integralPointClass (f x) := by
  let F := integralChainsFunctor.map (TopCat.ofHom f)
  let sx := isg (ContinuousMap.const (isp 0) x)
  let sy := isg (ContinuousMap.const (isp 0) (f x))
  have hs : (CategoryStruct.comp (sx ) ( F.f 0)) = sy := by
    exact integralSingularGenerator_map (ContinuousMap.const (isp 0) x) f
  have hl : (ic Y).liftCycles ((CategoryStruct.comp (sx ) ( F.f 0))) 0 (by simp)
      (by rw [Category.assoc, F.comm, ← Category.assoc]; simp) =
        (ic Y).liftCycles sy 0 (by simp) (by simp) := by
    apply (cancel_mono ((ic Y).iCycles 0)).mp
    rw [HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i, hs]
  change (CategoryStruct.comp (((CategoryStruct.comp ((ic X).liftCycles sx 0 (by simp) (by simp) ) (
      (ic X).homologyπ 0))) ) ( HomologicalComplex.homologyMap F 0)) =
    (CategoryStruct.comp ((ic Y).liftCycles sy 0 (by simp) (by simp) ) (
      (ic Y).homologyπ 0))
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality,
    ← Category.assoc, HomologicalComplex.liftCycles_comp_cyclesMap, hl]

theorem integralHomologyZeroAugmentation_natural (f : C(X, Y)) :
    (CategoryStruct.comp (HomologicalComplex.homologyMap (integralChainsFunctor.map (TopCat.ofHom f)) 0 ) (
      integralHomologyZeroAugmentation Y)) = integralHomologyZeroAugmentation X := by
  apply integralHomologyZero_hom_ext
  intro x
  rw [← Category.assoc, integralPointClass_map,
    integralPointClass_augmentation, integralPointClass_augmentation]

theorem integralHomologyZeroAugmentation_isIso (X : Type u) [TopologicalSpace X]
    [PathConnectedSpace X] : IsIso (integralHomologyZeroAugmentation X) := by
  change IsIso ((TopCat.of X).singularHomology₀ε integralCoefficient)
  infer_instance

/-- For a path-connected target the kernel on `H_0` is the augmentation kernel. -/
def integralHomologyZeroMapKernelIso (f : C(X, Y)) [PathConnectedSpace Y] :
    kernel (HomologicalComplex.homologyMap (integralChainsFunctor.map (TopCat.ofHom f)) 0) ≅
      kernel (integralHomologyZeroAugmentation X) := by
  let := integralHomologyZeroAugmentation_isIso Y
  exact (kernelCompMono _ (integralHomologyZeroAugmentation Y)).symm ≪≫
    kernelIsoOfEq (integralHomologyZeroAugmentation_natural f)

end Poincare.Topology

end FzIntegralHomologyZero

noncomputable section FzIntegralZeroSphere

/-!
# The integral reduced homology of the zero-sphere

The two point classes give two free integral coordinates. Augmentation is
their sum, whose kernel is the integral module generated by their difference.
-/


open CategoryTheory Limits

universe u

namespace Poincare.Topology

private def integralPairSum :
    ModuleCat.of Int (Bool → ULift.{u} Int) ⟶ integralCoefficient :=
  ModuleCat.ofHom
    ((LinearMap.proj false : (Bool → ULift.{u} Int) →ₗ[Int] ULift.{u} Int) +
      LinearMap.proj true)

private def integralPairSumKernelIso : kernel integralPairSum.{u} ≅ integralCoefficient := by
  let e : LinearMap.ker integralPairSum.{u}.hom ≃ₗ[Int] ULift.{u} Int :=
    { toFun := fun z => z.val false
      invFun := fun a => ⟨fun b => if b then -a else a, by
        change a + -a = 0
        exact add_neg_cancel a⟩
      left_inv := by
        intro z
        apply Subtype.ext
        funext b
        cases b
        · rfl
        · have hz : z.val false + z.val true = 0 := z.property
          have ht : z.val true = -z.val false := by
            simpa using congrArg (fun a => a - z.val false) hz
          exact ht.symm
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ModuleCat.kernelIsoKer integralPairSum ≪≫ e.toModuleIso

/-- A space with exactly two path components has augmentation kernel `Z`. -/
def integralTwoComponentsAugmentationKernelIso
    (X : Type u) [TopologicalSpace X] (e : ZerothHomotopy X ≃ Bool) :
    kernel (integralHomologyZeroAugmentation X) ≅ integralCoefficient := by
  classical
  let Q : ZerothHomotopy X → ModuleCat.{u} Int := fun _ => integralCoefficient
  let eS : (∐ Q) ≅ ModuleCat.of Int (ZerothHomotopy X →₀ ULift.{u} Int) :=
    colimit.isoColimitCocone
      ⟨_, ModuleCat.finsuppCoconeIsColimit Int (ULift.{u} Int) (ZerothHomotopy X)⟩
  let eF : ModuleCat.of Int (ZerothHomotopy X →₀ ULift.{u} Int) ≅
      ModuleCat.of Int (Bool → ULift.{u} Int) :=
    ((Finsupp.domLCongr (R := Int) (M := ULift.{u} Int) e).trans
      (Finsupp.linearEquivFunOnFinite Int (ULift.{u} Int) Bool)).toModuleIso
  let eH := (TopCat.of X).singularHomology₀Iso integralCoefficient
  let E := eH ≪≫ eS ≪≫ eF
  have hsum : (CategoryStruct.comp (eS.hom ) ( (CategoryStruct.comp (eF.hom ) ( integralPairSum)))) = Limits.Sigma.desc (fun _ => 𝟙 integralCoefficient) := by
    apply Sigma.hom_ext
    intro i
    have hi : (CategoryStruct.comp (Sigma.ι Q i ) ( eS.hom)) =
        ModuleCat.ofHom (Finsupp.lsingle i (R := Int) (M := ULift.{u} Int)) :=
      colimit.isoColimitCocone_ι_hom _ _
    rw [← Category.assoc, hi, Sigma.ι_desc]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change ((Finsupp.linearEquivFunOnFinite Int (ULift.{u} Int) Bool)
        ((Finsupp.domLCongr (R := Int) (M := ULift.{u} Int) e) (Finsupp.single i a))) false +
      ((Finsupp.linearEquivFunOnFinite Int (ULift.{u} Int) Bool)
        ((Finsupp.domLCongr (R := Int) (M := ULift.{u} Int) e) (Finsupp.single i a))) true = a
    rw [Finsupp.domLCongr_single, Finsupp.linearEquivFunOnFinite_single]
    cases e i <;> simp
  have hE : (CategoryStruct.comp (integralHomologyZeroAugmentation X ) ( (Iso.refl integralCoefficient).hom)) =
      (CategoryStruct.comp (E.hom ) ( integralPairSum)) := by
    rw [Iso.refl_hom, Category.comp_id]
    change integralHomologyZeroAugmentation X = (CategoryStruct.comp (((CategoryStruct.comp (eH.hom ) ( (CategoryStruct.comp (eS.hom ) ( eF.hom))))) ) ( integralPairSum))
    rw [Category.assoc, Category.assoc, hsum]
    exact ((TopCat.of X).singularHomology₀Iso_sigma_desc_id integralCoefficient).symm
  exact kernel.mapIso _ _ E (Iso.refl _) hE ≪≫ integralPairSumKernelIso

private def integralZerothHomotopyEquivOfTotallyDisconnected
    (X : Type u) [TopologicalSpace X] [TotallyDisconnectedSpace X] :
    ZerothHomotopy X ≃ X where
  toFun := ZerothHomotopy.lift id (by
    intro x y p
    have h := TotallyDisconnectedSpace.eq_of_continuous p p.continuous 0 1
    simpa using h)
  invFun := ZerothHomotopy.mk
  left_inv := by
    intro q
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective q
    rfl
  right_inv := fun _ => rfl

private def integralRealUnitSphereEquivBool : Metric.sphere (0 : Real) 1 ≃ Bool where
  toFun x := if x.val = 1 then true else false
  invFun b := ⟨if b then 1 else -1, by cases b <;> simp⟩
  left_inv x := by
    have hxnorm : |x.val| = 1 := by
      have hx : dist x.val (0 : Real) = 1 := x.property
      rw [Real.dist_eq, sub_zero] at hx
      exact hx
    have hx : x.val = 1 ∨ x.val = -1 := abs_eq_abs.mp (by simpa using hxnorm)
    apply Subtype.ext
    rcases hx with hx | hx <;> norm_num [hx]
  right_inv b := by cases b <;> norm_num

private def integralZeroSphereEquivBool :
    Metric.sphere (0 : EuclideanSpace Real (Fin 1)) 1 ≃ Bool := by
  let e := (OrthonormalBasis.singleton (Fin 1) Real).repr.symm
  let eS : Metric.sphere (0 : EuclideanSpace Real (Fin 1)) 1 ≃ Metric.sphere (0 : Real) 1 :=
    e.toEquiv.subtypeEquiv (fun x => by
      simp only [Metric.mem_sphere, dist_zero_right]
      change (‖x‖ = 1) ↔ ‖e x‖ = 1
      rw [e.norm_map]
      rfl)
  exact eS.trans integralRealUnitSphereEquivBool

/-- The zero-sphere supplies the explicit integral base of sphere homology. -/
def integralZeroSphereAugmentationKernelIso :
    kernel (integralHomologyZeroAugmentation
      (Metric.sphere (0 : EuclideanSpace Real (Fin 1)) 1)) ≅ integralCoefficient := by
  let S := Metric.sphere (0 : EuclideanSpace Real (Fin 1)) 1
  let : Finite S := Finite.of_equiv Bool integralZeroSphereEquivBool.symm
  exact integralTwoComponentsAugmentationKernelIso S
    ((integralZerothHomotopyEquivOfTotallyDisconnected S).trans integralZeroSphereEquivBool)

end Poincare.Topology

end FzIntegralZeroSphere

noncomputable section FzIntegralSmallChains

/-!
# Small integral singular chains

Small chains are the integer span of singular simplices whose entire image
lies in one member of the supplied family. The differential and inclusion
are restrictions of the actual singular-chain maps.
-/


open CategoryTheory
open scoped BigOperators

universe u v

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X] {I : Type v}

def IntegralSmallSimplex (U : I → Set X) {n : Nat}
    (s : C(isp n, X)) : Prop :=
  ∃ i, Set.range s ⊆ U i

def integralSmallChains (U : I → Set X) (n : Nat) :
    Submodule Int ((ic X).X n) :=
  Submodule.span Int (Set.range (fun s : {s : C(isp n, X) //
    IntegralSmallSimplex U s} => isg s.val (ULift.up 1)))

def integralSmallChainComplex (U : I → Set X) :
    ChainComplex (ModuleCat.{u} Int) Nat := by
  have hpres (i j : Nat) (c : integralSmallChains U i) :
      (ic X).d i j c.val ∈ integralSmallChains U j := by
    by_cases hij : (ComplexShape.down Nat).Rel i j
    · change j + 1 = i at hij
      subst i
      have hle : integralSmallChains U (j + 1) ≤
          (integralSmallChains U j).comap ((ic X).d (j + 1) j).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (ic X).d (j + 1) j
          (isg s.val (ULift.up 1)) ∈ integralSmallChains U j
        let ev : (integralCoefficient.{u} ⟶ (ic X).X j) →+
            (ic X).X j :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have he := congrArg ev (integralSingularGenerator_boundary s.val)
        rw [map_sum] at he
        change (ic X).d (j + 1) j
          (isg s.val (ULift.up 1)) = _ at he
        rw [he]
        apply Submodule.sum_mem
        intro k _
        rw [map_zsmul]
        apply (integralSmallChains U j).toAddSubgroup.zsmul_mem
        change isg (s.val.comp (integralSimplexFace j k))
          (ULift.up 1) ∈ integralSmallChains U j
        apply Submodule.subset_span
        refine ⟨⟨s.val.comp (integralSimplexFace j k), ?_⟩, rfl⟩
        rcases s.property with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        rintro _ ⟨z, rfl⟩
        exact ha ⟨integralSimplexFace j k z, rfl⟩
      exact hle c.property
    · rw [(ic X).shape i j hij]
      exact (integralSmallChains U j).zero_mem
  let C : Nat → ModuleCat.{u} Int := fun n =>
    letI : Module Int (integralSmallChains U n) := (integralSmallChains U n).module
    ModuleCat.of Int (integralSmallChains U n)
  let d (i j : Nat) : C i ⟶ C j := by
    letI : Module Int (integralSmallChains U i) := (integralSmallChains U i).module
    letI : Module Int (integralSmallChains U j) := (integralSmallChains U j).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (integralSmallChains U j)
      (((ic X).d i j).hom.domRestrict (integralSmallChains U i)) (hpres i j))
  refine { X := C, d := d, shape := ?_, d_comp_d' := ?_ }
  · intro i j hij
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (ic X).d i j c.val = 0
    rw [(ic X).shape i j hij]
    rfl
  · intro i j k _ _
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext
    change (ic X).d j k ((ic X).d i j c.val) = 0
    exact congrArg (fun f : (ic X).X i ⟶ (ic X).X k =>
      f c.val) ((ic X).d_comp_d i j k)

def integralSmallChainInclusion (U : I → Set X) :
    integralSmallChainComplex U ⟶ ic X where
  f n := by
    letI : Module Int (integralSmallChains U n) := (integralSmallChains U n).module
    exact ModuleCat.ofHom (integralSmallChains U n).subtype
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    rfl

theorem integralSmallChainInclusion_mono (U : I → Set X) :
    Mono (integralSmallChainInclusion U) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b h
  exact Subtype.ext h

end Poincare.Topology

end FzIntegralSmallChains

noncomputable section FzIntegralChainSupport

/-!
# Support of integral singular chains

These identities express the sum and intersection used in singular excision
in the actual free modules on continuous singular simplices.
-/


open CategoryTheory
open scoped BigOperators

universe u v

namespace Poincare.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {I : Type v}

theorem integralChainCoordinates_map (f : C(X, Y)) (n : Nat)
    (c : (ic X).X n) :
    integralChainCoordinates Y n ((integralChainsFunctor.map (TopCat.ofHom f)).f n c) =
      Finsupp.mapDomain (fun s => f.comp s) (integralChainCoordinates X n c) := by
  let EX := integralChainCoordinates X n
  let EY := integralChainCoordinates Y n
  let q := (integralChainsFunctor.map (TopCat.ofHom f)).f n
  have he : EY.toLinearMap.comp (q.hom.comp EX.symm.toLinearMap) =
      Finsupp.lmapDomain (ULift.{u} Int) Int (fun s => f.comp s) := by
    apply Finsupp.lhom_ext
    intro s a
    have hs : EX.symm (Finsupp.single s a) = isg s a := by
      apply EX.injective
      rw [EX.apply_symm_apply]
      exact (integralChainCoordinates_generator s a).symm
    change EY (q (EX.symm (Finsupp.single s a))) =
      Finsupp.mapDomain (fun s => f.comp s) (Finsupp.single s a)
    rw [hs]
    have hq : q (isg s a) = isg (f.comp s) a :=
      congrArg (fun k => k a) (integralSingularGenerator_map s f)
    rw [hq, integralChainCoordinates_generator, Finsupp.mapDomain_single]
  have hec := LinearMap.congr_fun he (EX c)
  change EY (q (EX.symm (EX c))) = Finsupp.mapDomain (fun s => f.comp s) (EX c) at hec
  simpa only [EX.symm_apply_apply] using hec

theorem integralSingularGenerator_mem_small (U : I → Set X) {n : Nat}
    (s : C(isp n, X)) (hs : IntegralSmallSimplex U s)
    (a : ULift.{u} Int) : isg s a ∈ integralSmallChains U n := by
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  rw [ha, map_zsmul]
  apply (integralSmallChains U n).toAddSubgroup.zsmul_mem
  exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩

theorem integralSmallChains_of_support (U : I → Set X) (n : Nat)
    (c : (ic X).X n)
    (hc : ∀ s ∈ (integralChainCoordinates X n c).support, IntegralSmallSimplex U s) :
    c ∈ integralSmallChains U n := by
  rw [integral_chain_finite_representation n c]
  apply Submodule.sum_mem
  intro s hs
  exact integralSingularGenerator_mem_small U s (hc s hs) _

theorem integralSmallChains_eq_top_of_univ (U : I → Set X) (i : I)
    (hi : U i = Set.univ) (n : Nat) : integralSmallChains U n = ⊤ := by
  apply top_unique
  intro c _
  apply integralSmallChains_of_support U n c
  intro s _
  exact ⟨i, by rw [hi]; exact Set.subset_univ _⟩

theorem integralSmallChainInclusion_isIso_of_univ (U : I → Set X) (i : I)
    (hi : U i = Set.univ) : IsIso (integralSmallChainInclusion U) := by
  have hdeg (n : Nat) : IsIso ((integralSmallChainInclusion U).f n) := by
    let : Mono ((integralSmallChainInclusion U).f n) :=
      (ModuleCat.mono_iff_injective _).mpr (fun _ _ h => Subtype.ext h)
    let : Epi ((integralSmallChainInclusion U).f n) :=
      (ModuleCat.epi_iff_surjective _).mpr (by
        intro c
        refine ⟨⟨c, ?_⟩, rfl⟩
        rw [integralSmallChains_eq_top_of_univ U i hi n]
        exact Submodule.mem_top)
    exact isIso_of_mono_of_epi _
  let := hdeg
  exact HomologicalComplex.Hom.isIso_of_components _

theorem integralSubspaceChains_range_le_small (U : I → Set X) (A : Set X)
    (i : I) (hi : A ⊆ U i) (n : Nat) :
    LinearMap.range ((integralSubspaceChains A).f n).hom ≤ integralSmallChains U n := by
  rintro _ ⟨c, rfl⟩
  apply integralSmallChains_of_support
  intro s hs
  let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hcoord := integralChainCoordinates_map v n c
  change integralChainCoordinates X n ((integralSubspaceChains A).f n c) = _ at hcoord
  rw [hcoord] at hs
  obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
  refine ⟨i, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact hi (t z).property

theorem integralSingularGenerator_mem_subspace (A : Set X) {n : Nat}
    (s : C(isp n, X)) (hs : Set.range s ⊆ A) (a : ULift.{u} Int) :
    isg s a ∈ LinearMap.range ((integralSubspaceChains A).f n).hom := by
  classical
  apply (integral_subspace_range_iff A n _).mpr
  rw [integralChainCoordinates_generator]
  intro t ht
  have hts : t = s := by
    by_contra hne
    exact (Finsupp.mem_support_iff.mp ht) (Finsupp.single_eq_of_ne hne)
  exact hts ▸ hs

theorem integralSubspaceChains_range_preimage (A B : Set X) (n : Nat)
    (c : (ic B).X n) :
    (integralSubspaceChains B).f n c ∈ LinearMap.range ((integralSubspaceChains A).f n).hom ↔
      c ∈ LinearMap.range
        ((integralSubspaceChains ((Subtype.val : B → X) ⁻¹' A)).f n).hom := by
  let v : C(B, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(isp n, B) → C(isp n, X) := fun s => v.comp s
  have hg : Function.Injective g := by
    intro s t h
    ext z
    exact congrArg (fun q : C(isp n, X) => q z) h
  rw [integral_subspace_range_iff, integral_subspace_range_iff]
  have hcoord := integralChainCoordinates_map v n c
  change integralChainCoordinates X n ((integralSubspaceChains B).f n c) =
    Finsupp.mapDomain g (integralChainCoordinates B n c) at hcoord
  rw [hcoord]
  constructor
  · intro h s hs x hx
    have hmem : g s ∈ (Finsupp.mapDomain g (integralChainCoordinates B n c)).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg]
      exact Finsupp.mem_support_iff.mp hs
    obtain ⟨z, rfl⟩ := hx
    exact h (g s) hmem ⟨z, rfl⟩
  · intro h s hs x hx
    obtain ⟨t, rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (Finsupp.mem_support_iff.mp hs)
    have ht : t ∈ (integralChainCoordinates B n c).support := by
      rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hg] at hs
      exact Finsupp.mem_support_iff.mpr hs
    obtain ⟨z, rfl⟩ := hx
    exact h t ht ⟨z, rfl⟩

theorem integralSmallChains_two_eq_sup (A B : Set X) (n : Nat) :
    integralSmallChains (fun b : Bool => if b then A else B) n =
      LinearMap.range ((integralSubspaceChains A).f n).hom ⊔
        LinearMap.range ((integralSubspaceChains B).f n).hom := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    obtain ⟨b, hb⟩ := s.property
    cases b with
    | false =>
        exact Submodule.mem_sup_right (integralSingularGenerator_mem_subspace B s.val hb _)
    | true =>
        exact Submodule.mem_sup_left (integralSingularGenerator_mem_subspace A s.val hb _)
  · apply sup_le
    · exact integralSubspaceChains_range_le_small _ A true (fun _ h => h) n
    · exact integralSubspaceChains_range_le_small _ B false (fun _ h => h) n

end Poincare.Topology

end FzIntegralChainSupport

noncomputable section FzIntegralOrderedChains

/-!
# Integral chains on ordered vertex tuples

The index counts vertices. The empty tuple supplies the auxiliary
augmentation used by the cone formula and the finite subdivision recursion.
-/


open scoped BigOperators

universe u v w

namespace Poincare.Topology

abbrev integralOrderedChains (V : Type u) (k : Nat) :=
  (Fin k → V) →₀ Int

def iob (V : Type u) (k : Nat) :
    integralOrderedChains V (k + 1) →ₗ[Int] integralOrderedChains V k :=
  ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
    Finsupp.lmapDomain Int Int (fun v : Fin (k + 1) → V => v ∘ i.succAbove)

def integralOrderedCone {V : Type u} (k : Nat) (b : V) :
    integralOrderedChains V k →ₗ[Int] integralOrderedChains V (k + 1) :=
  Finsupp.lmapDomain Int Int
    (fun v : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) b v)

def integralOrderedMap {V : Type u} {W : Type v} (k : Nat) (f : V → W) :
    integralOrderedChains V k →ₗ[Int] integralOrderedChains W k :=
  Finsupp.lmapDomain Int Int (fun v : Fin k → V => f ∘ v)

theorem integralOrderedBoundary_single {V : Type u} (k : Nat)
    (v : Fin (k + 1) → V) (a : Int) :
    iob V k (Finsupp.single v a) =
      ∑ i : Fin (k + 1), ((-1 : Int) ^ i.val) •
        Finsupp.single (v ∘ i.succAbove) a := by
  simp [iob, Finsupp.lmapDomain_apply]

theorem integralOrderedCone_single {V : Type u} (k : Nat) (b : V)
    (v : Fin k → V) (a : Int) :
    integralOrderedCone k b (Finsupp.single v a) =
      Finsupp.single (Fin.cons (α := fun _ : Fin (k + 1) => V) b v) a := by
  simp [integralOrderedCone, Finsupp.lmapDomain_apply]

theorem integralOrderedMap_single {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (v : Fin k → V) (a : Int) :
    integralOrderedMap k f (Finsupp.single v a) = Finsupp.single (f ∘ v) a := by
  simp [integralOrderedMap, Finsupp.lmapDomain_apply]

theorem integralOrderedBoundary_cone_zero {V : Type u} (b : V)
    (c : integralOrderedChains V 0) :
    iob V 0 (integralOrderedCone 0 b c) = c := by
  have h : (iob V 0).comp (integralOrderedCone 0 b) =
      LinearMap.id := by
    apply Finsupp.lhom_ext
    intro v a
    change iob V 0 (integralOrderedCone 0 b (Finsupp.single v a)) =
      Finsupp.single v a
    rw [integralOrderedCone_single, integralOrderedBoundary_single, Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul]
    exact congrArg (fun t : Fin 0 → V => Finsupp.single t a) (Subsingleton.elim _ _)
  exact LinearMap.congr_fun h c

theorem integralOrderedBoundary_cone_succ {V : Type u} (k : Nat) (b : V)
    (c : integralOrderedChains V (k + 1)) :
    iob V (k + 1) (integralOrderedCone (k + 1) b c) =
      c - integralOrderedCone k b (iob V k c) := by
  have h : (iob V (k + 1)).comp (integralOrderedCone (k + 1) b) =
      LinearMap.id - (integralOrderedCone k b).comp (iob V k) := by
    apply Finsupp.lhom_ext
    intro v a
    change iob V (k + 1)
        (integralOrderedCone (k + 1) b (Finsupp.single v a)) =
      Finsupp.single v a - integralOrderedCone k b
        (iob V k (Finsupp.single v a))
    have hzero :
        Fin.cons (α := fun _ : Fin (k + 2) => V) b v ∘
          (0 : Fin (k + 2)).succAbove = v := by
      funext i
      rfl
    have hremove (i : Fin (k + 1)) : i.removeNth v = v ∘ i.succAbove := by
      funext j
      rfl
    rw [integralOrderedCone_single, integralOrderedBoundary_single,
      integralOrderedBoundary_single, map_sum, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, hzero, Fin.val_succ, pow_succ,
      mul_neg, mul_one, neg_smul, map_smul, integralOrderedCone_single,
      Fin.cons_comp_succ_succAbove, hremove, ← Finset.sum_neg_distrib,
      sub_eq_add_neg]
  exact LinearMap.congr_fun h c

theorem integralOrderedBoundary_boundary {V : Type u} (k : Nat)
    (c : integralOrderedChains V (k + 2)) :
    iob V k (iob V (k + 1) c) = 0 := by
  induction k with
  | zero =>
      have h : (iob V 0).comp (iob V 1) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change iob V 0
          (iob V 1 (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            integralOrderedCone 1 (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [integralOrderedCone_single, Fin.cons_self_tail]
        rw [hv, integralOrderedBoundary_cone_succ, map_sub,
          integralOrderedBoundary_cone_zero, sub_self]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (iob V (k + 1)).comp
          (iob V (k + 2)) = 0 := by
        apply Finsupp.lhom_ext
        intro v a
        change iob V (k + 1)
          (iob V (k + 2) (Finsupp.single v a)) = 0
        have hv : Finsupp.single v a =
            integralOrderedCone (k + 2) (v 0) (Finsupp.single (Fin.tail v) a) := by
          rw [integralOrderedCone_single, Fin.cons_self_tail]
        rw [hv, integralOrderedBoundary_cone_succ, map_sub,
          integralOrderedBoundary_cone_succ, ih, map_zero, sub_zero, sub_self]
      exact LinearMap.congr_fun h c

theorem integralOrderedMap_boundary {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (c : integralOrderedChains V (k + 1)) :
    integralOrderedMap k f (iob V k c) =
      iob W k (integralOrderedMap (k + 1) f c) := by
  have h : (integralOrderedMap k f).comp (iob V k) =
      (iob W k).comp (integralOrderedMap (k + 1) f) := by
    apply Finsupp.lhom_ext
    intro v a
    change integralOrderedMap k f (iob V k (Finsupp.single v a)) =
      iob W k (integralOrderedMap (k + 1) f (Finsupp.single v a))
    rw [integralOrderedBoundary_single, map_sum, integralOrderedMap_single,
      integralOrderedBoundary_single]
    simp only [map_smul, integralOrderedMap_single, Function.comp_assoc]
  exact LinearMap.congr_fun h c

theorem integralOrderedMap_cone {V : Type u} {W : Type v} (k : Nat)
    (f : V → W) (b : V) (c : integralOrderedChains V k) :
    integralOrderedMap (k + 1) f (integralOrderedCone k b c) =
      integralOrderedCone k (f b) (integralOrderedMap k f c) := by
  have h : (integralOrderedMap (k + 1) f).comp (integralOrderedCone k b) =
      (integralOrderedCone k (f b)).comp (integralOrderedMap k f) := by
    apply Finsupp.lhom_ext
    intro v a
    change integralOrderedMap (k + 1) f (integralOrderedCone k b (Finsupp.single v a)) =
      integralOrderedCone k (f b) (integralOrderedMap k f (Finsupp.single v a))
    rw [integralOrderedCone_single, integralOrderedMap_single,
      integralOrderedMap_single, integralOrderedCone_single]
    apply congrArg (fun t : Fin (k + 1) → W => Finsupp.single t a)
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact LinearMap.congr_fun h c

end Poincare.Topology

end FzIntegralOrderedChains

noncomputable section FzIntegralOrderedSubdivision

/-!
# Subdivision and prism on ordered integral chains

Both maps use the augmented vertex-count grading. Their recursions require
only a center of each nonempty tuple; geometric properties of the center
are explicit hypotheses of the naturality and support statements.
-/


open scoped BigOperators

universe u v

namespace Poincare.Topology

def ios {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    integralOrderedChains V k →ₗ[Int] integralOrderedChains V k :=
  Nat.rec (motive := fun k => integralOrderedChains V k →ₗ[Int] integralOrderedChains V k)
    LinearMap.id
    (fun k S => Finsupp.lsum Int (fun v : Fin (k + 1) → V =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight
        (integralOrderedCone k (b k v)
          (S (iob V k (Finsupp.single v 1)))))) k

def integralOrderedPrism {V : Type u}
    (b : ∀ n : Nat, (Fin (n + 1) → V) → V) (k : Nat) :
    integralOrderedChains V k →ₗ[Int] integralOrderedChains V (k + 1) :=
  Nat.rec (motive := fun k =>
      integralOrderedChains V k →ₗ[Int] integralOrderedChains V (k + 1))
    0
    (fun k T => Finsupp.lsum Int (fun v : Fin (k + 1) → V =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight
        (integralOrderedCone (k + 1) (b k v)
          (Finsupp.single v 1 -
            ios b (k + 1) (Finsupp.single v 1) -
            T (iob V k (Finsupp.single v 1)))))) k

variable {V : Type u}
variable (b : ∀ n : Nat, (Fin (n + 1) → V) → V)

theorem integralOrderedSubdivision_zero :
    ios b 0 = LinearMap.id := rfl

theorem integralOrderedSubdivision_single_succ (k : Nat)
    (v : Fin (k + 1) → V) :
    ios b (k + 1) (Finsupp.single v 1) =
      integralOrderedCone k (b k v)
        (ios b k
          (iob V k (Finsupp.single v 1))) := by
  simp [ios, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem integralOrderedPrism_zero : integralOrderedPrism b 0 = 0 := rfl

theorem integralOrderedPrism_single_succ (k : Nat)
    (v : Fin (k + 1) → V) :
    integralOrderedPrism b (k + 1) (Finsupp.single v 1) =
      integralOrderedCone (k + 1) (b k v)
        (Finsupp.single v 1 -
          ios b (k + 1) (Finsupp.single v 1) -
          integralOrderedPrism b k
            (iob V k (Finsupp.single v 1))) := by
  simp [integralOrderedPrism, Finsupp.lsum_single, LinearMap.smulRight_apply]

theorem integralOrderedSubdivision_one
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    ios b 1 = LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change ios b 1 (Finsupp.single v 1) = Finsupp.single v 1
  rw [integralOrderedSubdivision_single_succ, integralOrderedSubdivision_zero]
  change integralOrderedCone 0 (b 0 v)
    (iob V 0 (Finsupp.single v 1)) = Finsupp.single v 1
  rw [integralOrderedBoundary_single, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, integralOrderedCone_single, hb]
  apply congrArg (fun t : Fin 1 → V => Finsupp.single t (1 : Int))
  funext i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  rfl

theorem integralOrderedPrism_one
    (hb : ∀ v : Fin 1 → V, b 0 v = v 0) :
    integralOrderedPrism b 1 = 0 := by
  apply Finsupp.lhom_ext'
  intro v
  apply LinearMap.ext_ring
  change integralOrderedPrism b 1 (Finsupp.single v 1) = 0
  rw [integralOrderedPrism_single_succ, integralOrderedSubdivision_one b hb,
    integralOrderedPrism_zero]
  simp

theorem integralOrderedSubdivision_boundary (k : Nat)
    (c : integralOrderedChains V (k + 1)) :
    iob V k (ios b (k + 1) c) =
      ios b k (iob V k c) := by
  induction k with
  | zero =>
      have h : (iob V 0).comp (ios b 1) =
          (ios b 0).comp (iob V 0) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change iob V 0
          (ios b 1 (Finsupp.single v 1)) =
            ios b 0
              (iob V 0 (Finsupp.single v 1))
        rw [integralOrderedSubdivision_single_succ, integralOrderedBoundary_cone_zero]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (iob V (k + 1)).comp
          (ios b (k + 2)) =
          (ios b (k + 1)).comp
            (iob V (k + 1)) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change iob V (k + 1)
          (ios b (k + 2) (Finsupp.single v 1)) =
            ios b (k + 1)
              (iob V (k + 1) (Finsupp.single v 1))
        rw [integralOrderedSubdivision_single_succ, integralOrderedBoundary_cone_succ,
          ih, integralOrderedBoundary_boundary, map_zero, map_zero, sub_zero]
      exact LinearMap.congr_fun h c

theorem integralOrderedPrism_boundary (k : Nat)
    (c : integralOrderedChains V (k + 1)) :
    iob V (k + 1) (integralOrderedPrism b (k + 1) c) +
      integralOrderedPrism b k (iob V k c) =
        c - ios b (k + 1) c := by
  induction k with
  | zero =>
      have h : (iob V 1).comp (integralOrderedPrism b 1) +
          (integralOrderedPrism b 0).comp (iob V 0) =
          LinearMap.id - ios b 1 := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change iob V 1
            (integralOrderedPrism b 1 (Finsupp.single v 1)) +
          integralOrderedPrism b 0 (iob V 0 (Finsupp.single v 1)) =
            Finsupp.single v 1 - ios b 1 (Finsupp.single v 1)
        rw [integralOrderedPrism_single_succ, integralOrderedPrism_zero]
        simp only [LinearMap.zero_apply, sub_zero, add_zero]
        have hz : iob V 0
            (Finsupp.single v 1 - ios b 1 (Finsupp.single v 1)) =
            0 := by
          rw [map_sub, integralOrderedSubdivision_boundary, integralOrderedSubdivision_zero]
          exact sub_self _
        rw [integralOrderedBoundary_cone_succ, hz, map_zero, sub_zero]
      exact LinearMap.congr_fun h c
  | succ k ih =>
      have h : (iob V (k + 2)).comp
          (integralOrderedPrism b (k + 2)) +
          (integralOrderedPrism b (k + 1)).comp (iob V (k + 1)) =
          LinearMap.id - ios b (k + 2) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change iob V (k + 2)
            (integralOrderedPrism b (k + 2) (Finsupp.single v 1)) +
          integralOrderedPrism b (k + 1)
            (iob V (k + 1) (Finsupp.single v 1)) =
          Finsupp.single v 1 - ios b (k + 2) (Finsupp.single v 1)
        have ht := ih (iob V (k + 1) (Finsupp.single v 1))
        rw [integralOrderedBoundary_boundary, map_zero, add_zero] at ht
        have hz : iob V (k + 1)
            (Finsupp.single v 1 - ios b (k + 2) (Finsupp.single v 1) -
              integralOrderedPrism b (k + 1)
                (iob V (k + 1) (Finsupp.single v 1))) = 0 := by
          rw [map_sub, map_sub, integralOrderedSubdivision_boundary, ht, sub_self]
        rw [integralOrderedPrism_single_succ, integralOrderedBoundary_cone_succ,
          hz, map_zero, sub_zero, sub_add_cancel]
      exact LinearMap.congr_fun h c

theorem integralOrderedSubdivision_map {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : integralOrderedChains V k) :
    integralOrderedMap k f (ios b k c) =
      ios bW k (integralOrderedMap k f c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have h : (integralOrderedMap (k + 1) f).comp (ios b (k + 1)) =
          (ios bW (k + 1)).comp (integralOrderedMap (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change integralOrderedMap (k + 1) f
            (ios b (k + 1) (Finsupp.single v 1)) =
          ios bW (k + 1)
            (integralOrderedMap (k + 1) f (Finsupp.single v 1))
        rw [integralOrderedSubdivision_single_succ, integralOrderedMap_cone, ih,
          integralOrderedMap_boundary, integralOrderedMap_single,
          integralOrderedSubdivision_single_succ, hb]
      exact LinearMap.congr_fun h c

theorem integralOrderedPrism_map {W : Type v}
    (bW : ∀ n : Nat, (Fin (n + 1) → W) → W) (f : V → W)
    (hb : ∀ (n : Nat) (v : Fin (n + 1) → V), f (b n v) = bW n (f ∘ v))
    (k : Nat) (c : integralOrderedChains V k) :
    integralOrderedMap (k + 1) f (integralOrderedPrism b k c) =
      integralOrderedPrism bW k (integralOrderedMap k f c) := by
  induction k with
  | zero => simp only [integralOrderedPrism_zero, LinearMap.zero_apply, map_zero]
  | succ k ih =>
      have h : (integralOrderedMap (k + 2) f).comp (integralOrderedPrism b (k + 1)) =
          (integralOrderedPrism bW (k + 1)).comp (integralOrderedMap (k + 1) f) := by
        apply Finsupp.lhom_ext'
        intro v
        apply LinearMap.ext_ring
        change integralOrderedMap (k + 2) f
            (integralOrderedPrism b (k + 1) (Finsupp.single v 1)) =
          integralOrderedPrism bW (k + 1)
            (integralOrderedMap (k + 1) f (Finsupp.single v 1))
        rw [integralOrderedPrism_single_succ, integralOrderedMap_cone,
          (integralOrderedMap (k + 1) f).map_sub,
          (integralOrderedMap (k + 1) f).map_sub,
          integralOrderedMap_single, integralOrderedSubdivision_map b bW f hb,
          ih, integralOrderedMap_boundary, integralOrderedMap_single,
          integralOrderedPrism_single_succ, hb]
      exact LinearMap.congr_fun h c

theorem integralOrderedSubdivision_support (A : Set V)
    (hA : ∀ (n : Nat) (v : Fin (n + 1) → V), Set.range v ⊆ A → b n v ∈ A)
    (k : Nat) (c : integralOrderedChains V k)
    (hc : ∀ v ∈ c.support, Set.range v ⊆ A) :
    ∀ v ∈ (ios b k c).support, Set.range v ⊆ A := by
  classical
  induction k with
  | zero => exact hc
  | succ k ih =>
      have hfaces (v : Fin (k + 1) → V) (hv : Set.range v ⊆ A) :
          ∀ w ∈ (iob V k (Finsupp.single v 1)).support,
            Set.range w ⊆ A := by
        intro w hw
        rw [integralOrderedBoundary_single] at hw
        obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw)
        have heq : w = v ∘ i.succAbove :=
          ((Finsupp.mem_support_single _ _ _).mp (Finsupp.support_smul hwi)).1
        subst w
        rintro _ ⟨j, rfl⟩
        exact hv ⟨i.succAbove j, rfl⟩
      intro w hw
      change w ∈ (c.sum (fun v a => a • integralOrderedCone k (b k v)
        (ios b k
          (iob V k (Finsupp.single v 1))))).support at hw
      obtain ⟨v, hvc, hw⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwcone := Finsupp.support_smul hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin k → V => Fin.cons (α := fun _ : Fin (k + 1) => V) (b k v) t)
        (ios b k
          (iob V k (Finsupp.single v 1)))).support at hwcone
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hwcone)
      have htA : Set.range t ⊆ A :=
        ih _ (hfaces v (hc v hvc)) t ht
      rintro _ ⟨j, rfl⟩
      refine Fin.cases ?_ (fun i => ?_) j
      · exact hA k v (hc v hvc)
      · exact htA ⟨i, rfl⟩

end Poincare.Topology

end FzIntegralOrderedSubdivision

noncomputable section FzIntegralSimplexSubdivisionGeometry

/-!
# Geometry of integral simplex subdivision

The mean and affine maps use the ambient real coordinates of the actual
standard simplex. The mesh estimates concern every supported ordered tuple,
including repeated vertices and zero-dimensional simplices.
-/


open scoped BigOperators

namespace Poincare.Topology

def integralSimplexVertices (n : Nat) : Fin (n + 1) → isp n :=
  fun i => stdSimplex.vertex (S := Real) i

def isb (d n : Nat)
    (v : Fin (n + 1) → isp d) : isp d := by
  refine ⟨((n + 1 : Real)⁻¹) • ∑ i, (v i).val, ?_⟩
  rw [Finset.smul_sum]
  apply (convex_stdSimplex Real (Fin (d + 1))).sum_mem
  · intro i _
    positivity
  · have hn : (n + 1 : Real) ≠ 0 := by positivity
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    exact mul_inv_cancel₀ hn
  · intro i _
    exact (v i).property

def integralSimplexAffine {d n : Nat}
    (v : Fin (n + 1) → isp d) :
    C(isp n, isp d) where
  toFun x := ⟨∑ i, x.val i • (v i).val,
    (convex_stdSimplex Real (Fin (d + 1))).sum_mem
      (fun i _ => x.property.1 i) x.property.2 (fun i _ => (v i).property)⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_finsetSum Finset.univ (fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)) _

theorem integralSimplexBarycenter_val (d n : Nat)
    (v : Fin (n + 1) → isp d) :
    (isb d n v).val =
      ((n + 1 : Real)⁻¹) • ∑ i, (v i).val := rfl

theorem integralSimplexBarycenter_one (d : Nat) (v : Fin 1 → isp d) :
    isb d 0 v = v 0 := by
  apply Subtype.ext
  simp [integralSimplexBarycenter_val]

theorem integralSimplexAffine_apply {d n : Nat}
    (v : Fin (n + 1) → isp d) (x : isp n) :
    (integralSimplexAffine v x).val = ∑ i, x.val i • (v i).val := rfl

theorem integralSimplexAffine_vertex {d n : Nat}
    (v : Fin (n + 1) → isp d) (i : Fin (n + 1)) :
    integralSimplexAffine v (integralSimplexVertices n i) = v i := by
  apply Subtype.ext
  funext j
  simp [integralSimplexAffine, integralSimplexVertices, stdSimplex.vertex,
    Pi.single_apply]

theorem integralSimplexAffine_vertices (n : Nat) :
    integralSimplexAffine (integralSimplexVertices n) = ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  funext j
  simp [integralSimplexAffine, integralSimplexVertices, stdSimplex.vertex,
    Pi.single_apply]

theorem integralSimplexAffine_comp {d n k : Nat}
    (v : Fin (n + 1) → isp d)
    (w : Fin (k + 1) → isp n) :
    (integralSimplexAffine v).comp (integralSimplexAffine w) =
      integralSimplexAffine (fun i => integralSimplexAffine v (w i)) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, integralSimplexAffine_apply]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem integralSimplexAffine_barycenter {d n k : Nat}
    (v : Fin (n + 1) → isp d)
    (w : Fin (k + 1) → isp n) :
    integralSimplexAffine v (isb n k w) =
      isb d k (fun i => integralSimplexAffine v (w i)) := by
  apply Subtype.ext
  simp only [integralSimplexAffine_apply, integralSimplexBarycenter_val]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem integralSimplexAffine_face {d n : Nat}
    (v : Fin (n + 2) → isp d) (i : Fin (n + 2)) :
    (integralSimplexAffine v).comp (integralSimplexFace n i) =
      integralSimplexAffine (v ∘ i.succAbove) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  simp only [ContinuousMap.comp_apply, integralSimplexAffine_apply]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ k : Fin (n + 2),
      FunOnFinite.linearMap Real Real i.succAbove x.val k * (v k).val j) =
    ∑ k : Fin (n + 1), x.val k * (v (i.succAbove k)).val j
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_mul,
    Finset.sum_filter, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp

theorem integralSimplexBarycenter_dist_le {d n : Nat}
    (v : Fin (n + 1) → isp d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (z : isp d)
    (hz : z.val ∈ convexHull Real (Set.range (fun i => (v i).val))) :
    dist (isb d n v) z ≤ (n : Real) / (n + 1) * D := by
  have _ := hD
  have hn : (n + 1 : Real) ≠ 0 := by positivity
  have hmean (j : Fin (n + 1)) :
      (isb d n v).val - (v j).val =
        (n + 1 : Real)⁻¹ • ∑ i, ((v i).val - (v j).val) := by
    rw [integralSimplexBarycenter_val]
    funext l
    simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_sub, Pi.mul_apply,
      Pi.add_apply, Pi.natCast_apply, Pi.one_apply, ← mul_assoc,
      inv_mul_cancel₀ hn, one_mul]
  have hvertex (j : Fin (n + 1)) :
      dist (isb d n v).val (v j).val ≤
        (n : Real) / (n + 1) * D := by
    have hsum : ‖∑ i : Fin (n + 1), ((v i).val - (v j).val)‖ ≤ (n : Real) * D := by
      rw [Fin.sum_univ_succAbove (fun i => (v i).val - (v j).val) j]
      simp only [sub_self, zero_add]
      calc
        ‖∑ i : Fin n, ((v (j.succAbove i)).val - (v j).val)‖ ≤
            ∑ i : Fin n, ‖(v (j.succAbove i)).val - (v j).val‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin n, D := Finset.sum_le_sum (fun i _ => by
          simpa only [Subtype.dist_eq, dist_eq_norm] using hv (j.succAbove i) j)
        _ = (n : Real) * D := by simp
    rw [dist_eq_norm, hmean, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      (n + 1 : Real)⁻¹ * ‖∑ i : Fin (n + 1), ((v i).val - (v j).val)‖ ≤
          (n + 1 : Real)⁻¹ * ((n : Real) * D) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (n : Real) / (n + 1) * D := by rw [div_eq_mul_inv]; ring
  have hball : convexHull Real (Set.range (fun i => (v i).val)) ⊆
      Metric.closedBall (isb d n v).val
        ((n : Real) / (n + 1) * D) := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j, rfl⟩
    simpa only [Metric.mem_closedBall, dist_comm] using hvertex j
  change dist (isb d n v).val z.val ≤ _
  rw [dist_comm]
  exact hball hz

theorem integralSimplexAffine_dist_le {d n : Nat}
    (v : Fin (n + 1) → isp d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (x y : isp n) : dist (integralSimplexAffine v x)
      (integralSimplexAffine v y) ≤ D := by
  have _ := hD
  have hmem (z : isp n) :
      (integralSimplexAffine v z).val ∈
        convexHull Real (Set.range (fun i => (v i).val)) := by
    rw [integralSimplexAffine_apply]
    apply (convex_convexHull Real _).sum_mem
    · intro i _
      exact z.property.1 i
    · exact z.property.2
    · intro i _
      exact subset_convexHull Real _ ⟨i, rfl⟩
  obtain ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, h⟩ :=
    convexHull_exists_dist_ge2 (hmem x) (hmem y)
  exact h.trans (hv i j)

theorem integralSimplexSubdivision_mesh {d n : Nat}
    (v : Fin (n + 1) → isp d) (D : Real) (hD : 0 ≤ D)
    (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → isp d)
    (hw : w ∈ (ios (isb d)
      (n + 1) (Finsupp.single v 1)).support) :
    ∀ i j, dist (w i) (w j) ≤ (n : Real) / (n + 1) * D := by
  classical
  induction n generalizing D with
  | zero =>
      intro i j
      have hi : i = 0 := Fin.eq_zero i
      have hj : j = 0 := Fin.eq_zero j
      subst i
      subst j
      simp
  | succ n ih =>
      rw [integralOrderedSubdivision_single_succ] at hw
      change w ∈ (Finsupp.mapDomain
        (fun t : Fin (n + 1) → isp d =>
          Fin.cons (α := fun _ : Fin (n + 2) => isp d)
            (isb d (n + 1) v) t)
        (ios (isb d) (n + 1)
          (iob (isp d) (n + 1)
            (Finsupp.single v 1)))).support at hw
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
      rw [integralOrderedBoundary_single, map_sum] at ht
      simp only [map_smul] at ht
      obtain ⟨a, _, hta⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum ht)
      have hta' := Finsupp.support_smul hta
      have hface (i j : Fin (n + 1)) :
          dist ((v ∘ a.succAbove) i) ((v ∘ a.succAbove) j) ≤ D :=
        hv (a.succAbove i) (a.succAbove j)
      have htail := ih (v ∘ a.succAbove) D hD hface t hta'
      let A : Set (isp d) :=
        {p | p.val ∈ convexHull Real (Set.range (fun i => (v i).val))}
      have hA (m : Nat) (u : Fin (m + 1) → isp d)
          (hu : Set.range u ⊆ A) : isb d m u ∈ A := by
        change (isb d m u).val ∈
          convexHull Real (Set.range (fun i => (v i).val))
        rw [integralSimplexBarycenter_val, Finset.smul_sum]
        apply (convex_convexHull Real _).sum_mem
        · intro i _
          positivity
        · have hm : (m + 1 : Real) ≠ 0 := by positivity
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          exact mul_inv_cancel₀ hm
        · intro i _
          exact hu ⟨i, rfl⟩
      have hunit : ∀ u ∈ (Finsupp.single (v ∘ a.succAbove) (1 : Int)).support,
          Set.range u ⊆ A := by
        intro u hu
        have he : u = v ∘ a.succAbove := ((Finsupp.mem_support_single _ _ _).mp hu).1
        subst u
        rintro _ ⟨j, rfl⟩
        exact subset_convexHull Real _ ⟨a.succAbove j, rfl⟩
      have htA : Set.range t ⊆ A :=
        integralOrderedSubdivision_support (isb d)
          A hA (n + 1) _ hunit t hta'
      have hcenter (j : Fin (n + 1)) :
          dist (isb d (n + 1) v) (t j) ≤
            ((n + 1 : Nat) : Real) / (((n + 1 : Nat) : Real) + 1) * D :=
        integralSimplexBarycenter_dist_le v D hD hv (t j) (htA ⟨j, rfl⟩)
      have hfactor : (n : Real) / (n + 1) ≤
          ((n + 1 : Nat) : Real) / (((n + 1 : Nat) : Real) + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        nlinarith
      have hR : 0 ≤ ((n + 1 : Nat) : Real) /
          (((n + 1 : Nat) : Real) + 1) * D := by positivity
      intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases ?_ (fun j => ?_) j
        · simpa only [dist_self] using hR
        · exact hcenter j
      · refine Fin.cases ?_ (fun j => ?_) j
        · simpa only [Fin.cons_succ, Fin.cons_zero, dist_comm] using hcenter i
        · exact (htail i j).trans (mul_le_mul_of_nonneg_right hfactor hD)

theorem integralSimplexSubdivision_iterate_mesh {d n : Nat}
    (r : Nat) (v : Fin (n + 1) → isp d)
    (D : Real) (hD : 0 ≤ D) (hv : ∀ i j, dist (v i) (v j) ≤ D)
    (w : Fin (n + 1) → isp d)
    (hw : w ∈ (((ios (isb d)
      (n + 1)) ^ r) (Finsupp.single v 1)).support) :
    ∀ i j, dist (w i) (w j) ≤ ((n : Real) / (n + 1)) ^ r * D := by
  classical
  induction r generalizing w with
  | zero =>
      simp only [pow_zero, Module.End.one_apply, Finsupp.mem_support_single] at hw
      obtain ⟨rfl, _⟩ := hw
      simpa only [pow_zero, one_mul] using hv
  | succ r ih =>
      rw [pow_succ', Module.End.mul_apply] at hw
      let c := ((ios (isb d)
        (n + 1)) ^ r) (Finsupp.single v 1)
      change w ∈ (c.sum (fun u a => a • integralOrderedCone n
        (isb d n u)
        (ios (isb d) n
          (iob (isp d) n
            (Finsupp.single u 1))))).support at hw
      obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp (Finsupp.support_sum hw)
      have hwu' : w ∈ (ios (isb d)
          (n + 1) (Finsupp.single u 1)).support := by
        rw [integralOrderedSubdivision_single_succ]
        exact Finsupp.support_smul hwu
      have huD := ih u hu
      have hbound := integralSimplexSubdivision_mesh u
        (((n : Real) / (n + 1)) ^ r * D) (by positivity) huD w hwu'
      simpa only [pow_succ', mul_assoc] using hbound

end Poincare.Topology

end FzIntegralSimplexSubdivisionGeometry

noncomputable section FzIntegralTupleRealization

/-!
# Realization of ordered tuples in actual integral singular chains

Each tuple realizes as its affine singular simplex. Integer linear
extension preserves boundaries, affine changes of model and small support.
-/


open CategoryTheory
open scoped BigOperators

universe u v

namespace Poincare.Topology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {I : Type v}

def integralTupleRealization (d n : Nat) (s : C(isp d, X)) :
    integralOrderedChains (isp d) (n + 1) →ₗ[Int]
      (ic X).X n :=
  letI : MulAction Int ((ic X).X n) :=
    ((ic X).X n).isModule.toDistribMulAction.toMulAction
  Finsupp.lsum (N := (ic X).X n) Int
    (fun v : Fin (n + 1) → isp d =>
      (LinearMap.id : Int →ₗ[Int] Int).smulRight (M := (ic X).X n)
        (isg (s.comp (integralSimplexAffine v)) (ULift.up 1)))

theorem integralTupleRealization_single (d n : Nat)
    (s : C(isp d, X))
    (v : Fin (n + 1) → isp d) (a : Int) :
    integralTupleRealization d n s (Finsupp.single v a) =
      a • isg (s.comp (integralSimplexAffine v)) (ULift.up 1) := by
  simp only [integralTupleRealization, Finsupp.lsum_single,
    LinearMap.smulRight_apply, LinearMap.id_apply]
  exact int_smul_eq_zsmul ((ic X).X n).isModule a _

theorem integralTupleRealization_boundary (d n : Nat)
    (s : C(isp d, X))
    (c : integralOrderedChains (isp d) (n + 2)) :
    (ic X).d (n + 1) n (integralTupleRealization d (n + 1) s c) =
      integralTupleRealization d n s
        (iob (isp d) (n + 1) c) := by
  have h : ((ic X).d (n + 1) n).hom.comp
        (integralTupleRealization d (n + 1) s) =
      (integralTupleRealization d n s).comp
        (iob (isp d) (n + 1)) := by
    apply Finsupp.lhom_ext'
    intro v
    apply LinearMap.ext_ring
    change (ic X).d (n + 1) n
        (integralTupleRealization d (n + 1) s (Finsupp.single v 1)) =
      integralTupleRealization d n s
        (iob (isp d) (n + 1) (Finsupp.single v 1))
    rw [integralTupleRealization_single, one_smul,
      integralOrderedBoundary_single, map_sum]
    simp only [map_zsmul, integralTupleRealization_single, one_smul]
    let ev : (integralCoefficient.{u} ⟶ (ic X).X n) →+
        (ic X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hg := congrArg ev
      (integralSingularGenerator_boundary (s.comp (integralSimplexAffine v)))
    rw [map_sum] at hg
    change (ic X).d (n + 1) n
      (isg (s.comp (integralSimplexAffine v)) (ULift.up 1)) = _ at hg
    rw [hg]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul]
    apply congrArg (fun x : (ic X).X n => ((-1 : Int) ^ i.val) • x)
    change isg
        (s.comp ((integralSimplexAffine v).comp (integralSimplexFace n i)))
          (ULift.up 1) =
      isg (s.comp (integralSimplexAffine (v ∘ i.succAbove)))
        (ULift.up 1)
    rw [integralSimplexAffine_face]
  exact LinearMap.congr_fun h c

theorem integralTupleRealization_affine {d e : Nat} (n : Nat)
    (v : Fin (d + 1) → isp e) (s : C(isp e, X))
    (c : integralOrderedChains (isp d) (n + 1)) :
    integralTupleRealization d n (s.comp (integralSimplexAffine v)) c =
      integralTupleRealization e n s
        (integralOrderedMap (n + 1) (integralSimplexAffine v) c) := by
  have h : integralTupleRealization d n (s.comp (integralSimplexAffine v)) =
      (integralTupleRealization e n s).comp
        (integralOrderedMap (n + 1) (integralSimplexAffine v)) := by
    apply Finsupp.lhom_ext
    intro w a
    change integralTupleRealization d n (s.comp (integralSimplexAffine v))
        (Finsupp.single w a) =
      integralTupleRealization e n s
        (integralOrderedMap (n + 1) (integralSimplexAffine v) (Finsupp.single w a))
    rw [integralOrderedMap_single, integralTupleRealization_single,
      integralTupleRealization_single]
    apply congrArg (fun x : (ic X).X n => a • x)
    change isg
        (s.comp ((integralSimplexAffine v).comp (integralSimplexAffine w)))
          (ULift.up 1) =
      isg
        (s.comp (integralSimplexAffine ((integralSimplexAffine v) ∘ w))) (ULift.up 1)
    rw [integralSimplexAffine_comp]
    rfl
  exact LinearMap.congr_fun h c

theorem integralTupleRealization_small (U : I → Set X) (d n : Nat)
    (s : C(isp d, X)) (hs : IntegralSmallSimplex U s)
    (c : integralOrderedChains (isp d) (n + 1)) :
    integralTupleRealization d n s c ∈ integralSmallChains U n := by
  classical
  have hgen (v : Fin (n + 1) → isp d) (a : Int) :
      integralTupleRealization d n s (Finsupp.single v a) ∈
        integralSmallChains U n := by
    rw [integralTupleRealization_single]
    apply (integralSmallChains U n).toAddSubgroup.zsmul_mem
    apply Submodule.subset_span
    refine ⟨⟨s.comp (integralSimplexAffine v), ?_⟩, rfl⟩
    rcases hs with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨integralSimplexAffine v z, rfl⟩
  rw [← Finsupp.sum_single c]
  change integralTupleRealization d n s
    (∑ v ∈ c.support, Finsupp.single v (c v)) ∈ integralSmallChains U n
  rw [map_sum]
  apply Submodule.sum_mem
  intro v _
  exact hgen v (c v)

end Poincare.Topology

end FzIntegralTupleRealization

noncomputable section FzIntegralSubdivision

/-!
# Barycentric subdivision of actual integral singular chains

The signed ordered operators are realized on each singular simplex.
Their prism, support bounds and geometric mesh control the actual iterates.
-/


open CategoryTheory
open scoped BigOperators Simplicial

universe u v

namespace Poincare.Topology

def integralBarycentricSubdivision (X : Type u) [TopologicalSpace X] :
    ic X ⟶ ic X := by
  classical
  let R (n : Nat) (s : C(isp n, X)) :=
    integralTupleRealization n n s
      (ios (isb n) (n + 1)
        (Finsupp.single (integralSimplexVertices n) 1))
  let F (n : Nat) : (ic X).X n ⟶ (ic X).X n :=
    letI : MulAction Int ((ic X).X n) :=
      ((ic X).X n).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (ic X).X n) Int
        (fun s : C(isp n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (ic X).X n) (R n s))).comp
        (integralChainCoordinates X n).toLinearMap)
  have hF (n : Nat) (s : C(isp n, X)) (a : ULift.{u} Int) :
      F n (isg s a) = a.down • R n s := by
    let : MulAction Int ((ic X).X n) :=
      ((ic X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (ic X).X n) Int
      (fun t : C(isp n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (ic X).X n) (R n t)))
      (integralChainCoordinates X n (isg s a)) = _
    rw [integralChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact int_smul_eq_zsmul ((ic X).X n).isModule a.down _
  have hface (n : Nat) (s : C(isp (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (integralSimplexFace n i)) =
        integralTupleRealization (n + 1) n s
          (ios (isb (n + 1)) (n + 1)
            (Finsupp.single (integralSimplexVertices (n + 1) ∘ i.succAbove) 1)) := by
    let w := integralSimplexVertices (n + 1) ∘ i.succAbove
    have hw : integralSimplexAffine w = integralSimplexFace n i := by
      simpa only [w, integralSimplexAffine_vertices, ContinuousMap.id_comp] using
        (integralSimplexAffine_face (integralSimplexVertices (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → isp n) :
        integralSimplexAffine w (isb n k v) =
          isb (n + 1) k (integralSimplexAffine w ∘ v) :=
      integralSimplexAffine_barycenter w v
    have hvertex : integralSimplexAffine w ∘ integralSimplexVertices n = w := by
      funext j
      exact integralSimplexAffine_vertex w j
    dsimp only [R]
    rw [← hw, integralTupleRealization_affine,
      integralOrderedSubdivision_map (isb n)
        (isb (n + 1)) (integralSimplexAffine w) hb,
      integralOrderedMap_single, hvertex]
  have hunit (n : Nat) (s : C(isp (n + 1), X)) :
      (ic X).d (n + 1) n
          (F (n + 1) (isg s (ULift.up 1))) =
        F n ((ic X).d (n + 1) n
          (isg s (ULift.up 1))) := by
    let ev : (integralCoefficient.{u} ⟶ (ic X).X n) →+
        (ic X).X n :=
      { toFun := fun f => f (ULift.up 1)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hd := congrArg ev (integralSingularGenerator_boundary s)
    rw [map_sum] at hd
    change (ic X).d (n + 1) n
      (isg s (ULift.up 1)) = _ at hd
    rw [hF, one_smul, hd, map_sum]
    dsimp only [R]
    rw [integralTupleRealization_boundary, integralOrderedSubdivision_boundary,
      integralOrderedBoundary_single, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_zsmul]
    have hFi : F n (ev (isg (s.comp (integralSimplexFace n i)))) =
        R n (s.comp (integralSimplexFace n i)) := by
      change F n (isg (s.comp (integralSimplexFace n i)) (ULift.up 1)) = _
      exact (hF n _ (ULift.up 1)).trans (one_zsmul _)
    exact congrArg (fun c : (ic X).X n => ((-1 : Int) ^ i.val) • c)
      ((hface n s i).symm.trans hFi.symm)
  refine { f := F, comm' := ?_ }
  intro i j hij
  change j + 1 = i at hij
  subst i
  apply SSet.chainComplex_hom_ext
  intro x
  obtain ⟨s, rfl⟩ :=
    ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋j + 1⦌)).symm.surjective x
  change (CategoryStruct.comp (isg s ) ( ((CategoryStruct.comp (F (j + 1) ) ( (ic X).d (j + 1) j))))) =
    (CategoryStruct.comp (isg s ) ( ((CategoryStruct.comp ((ic X).d (j + 1) j ) ( F j)))))
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  change (ic X).d (j + 1) j (F (j + 1) (isg s a)) =
    F j ((ic X).d (j + 1) j (isg s a))
  rw [ha]
  simp only [map_zsmul]
  exact congrArg (fun c : (ic X).X j => a.down • c) (hunit j s)

def integralSubdivisionPrism (X : Type u) [TopologicalSpace X] :
    Homotopy (𝟙 (ic X)) (integralBarycentricSubdivision X) := by
  classical
  let R (n : Nat) (s : C(isp n, X)) :=
    integralTupleRealization n (n + 1) s
      (integralOrderedPrism (isb n) (n + 1)
        (Finsupp.single (integralSimplexVertices n) 1))
  let T (n : Nat) : (ic X).X n ⟶ (ic X).X (n + 1) :=
    letI : MulAction Int ((ic X).X (n + 1)) :=
      ((ic X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    ModuleCat.ofHom
      ((Finsupp.lsum (N := (ic X).X (n + 1)) Int
        (fun s : C(isp n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (ic X).X (n + 1)) (R n s))).comp
        (integralChainCoordinates X n).toLinearMap)
  let P (i j : Nat) : (ic X).X i ⟶ (ic X).X j :=
    if h : i + 1 = j then (CategoryStruct.comp (T i ) ( eqToHom (congrArg (fun k => (ic X).X k) h)))
    else 0
  have hT (n : Nat) (s : C(isp n, X)) (a : ULift.{u} Int) :
      T n (isg s a) = a.down • R n s := by
    let : MulAction Int ((ic X).X (n + 1)) :=
      ((ic X).X (n + 1)).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (ic X).X (n + 1)) Int
      (fun t : C(isp n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (ic X).X (n + 1)) (R n t)))
      (integralChainCoordinates X n (isg s a)) = _
    rw [integralChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact int_smul_eq_zsmul ((ic X).X (n + 1)).isModule a.down _
  have hS (n : Nat) (s : C(isp n, X)) :
      (integralBarycentricSubdivision X).f n (isg s (ULift.up 1)) =
        integralTupleRealization n n s
          (ios (isb n) (n + 1)
            (Finsupp.single (integralSimplexVertices n) 1)) := by
    let Q (t : C(isp n, X)) :=
      integralTupleRealization n n t
        (ios (isb n) (n + 1)
          (Finsupp.single (integralSimplexVertices n) 1))
    let : MulAction Int ((ic X).X n) :=
      ((ic X).X n).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (ic X).X n) Int
      (fun t : C(isp n, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (ic X).X n) (Q t)))
      (integralChainCoordinates X n (isg s (ULift.up 1))) = Q s
    rw [integralChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact (int_smul_eq_zsmul ((ic X).X n).isModule 1 _).trans (one_zsmul _)
  have hface (n : Nat) (s : C(isp (n + 1), X)) (i : Fin (n + 2)) :
      R n (s.comp (integralSimplexFace n i)) =
        integralTupleRealization (n + 1) (n + 1) s
          (integralOrderedPrism (isb (n + 1)) (n + 1)
            (Finsupp.single (integralSimplexVertices (n + 1) ∘ i.succAbove) 1)) := by
    let w := integralSimplexVertices (n + 1) ∘ i.succAbove
    have hw : integralSimplexAffine w = integralSimplexFace n i := by
      simpa only [w, integralSimplexAffine_vertices, ContinuousMap.id_comp] using
        (integralSimplexAffine_face (integralSimplexVertices (n + 1)) i).symm
    have hb (k : Nat) (v : Fin (k + 1) → isp n) :
        integralSimplexAffine w (isb n k v) =
          isb (n + 1) k (integralSimplexAffine w ∘ v) :=
      integralSimplexAffine_barycenter w v
    have hvertex : integralSimplexAffine w ∘ integralSimplexVertices n = w := by
      funext j
      exact integralSimplexAffine_vertex w j
    dsimp only [R]
    rw [← hw, integralTupleRealization_affine,
      integralOrderedPrism_map (isb n)
        (isb (n + 1)) (integralSimplexAffine w) hb,
      integralOrderedMap_single, hvertex]
  have hunit (n : Nat) (s : C(isp n, X)) :
      isg s (ULift.up 1) =
        (dNext n P + prevD n P + (integralBarycentricSubdivision X).f n)
          (isg s (ULift.up 1)) := by
    cases n with
    | zero =>
        have hzero : T 0 (isg s (ULift.up 1)) = 0 := by
          rw [hT]
          dsimp only [R]
          rw [integralOrderedPrism_one _ (integralSimplexBarycenter_one 0),
            LinearMap.zero_apply, map_zero]
          exact one_zsmul _
        rw [dNext_eq_zero P 0 (by simp),
          prevD_eq P (show (ComplexShape.down Nat).Rel 1 0 from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change isg s (ULift.up 1) =
          0 + (ic X).d 1 0 (T 0 (isg s (ULift.up 1))) +
            (integralBarycentricSubdivision X).f 0 (isg s (ULift.up 1))
        rw [hzero, map_zero, zero_add, zero_add, hS]
        rw [integralOrderedSubdivision_one _ (integralSimplexBarycenter_one 0)]
        simp only [LinearMap.id_apply, integralTupleRealization_single,
          one_smul, integralSimplexAffine_vertices, ContinuousMap.comp_id]
    | succ n =>
        let ev : (integralCoefficient.{u} ⟶ (ic X).X n) →+
            (ic X).X n :=
          { toFun := fun f => f (ULift.up 1)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        have hd := congrArg ev (integralSingularGenerator_boundary s)
        rw [map_sum] at hd
        change (ic X).d (n + 1) n
          (isg s (ULift.up 1)) = _ at hd
        have htd : T n ((ic X).d (n + 1) n
            (isg s (ULift.up 1))) =
          integralTupleRealization (n + 1) (n + 1) s
            (integralOrderedPrism (isb (n + 1)) (n + 1)
              (iob (isp (n + 1)) (n + 1)
                (Finsupp.single (integralSimplexVertices (n + 1)) 1))) := by
          rw [hd, map_sum, integralOrderedBoundary_single, map_sum, map_sum]
          apply Finset.sum_congr rfl
          intro i _
          simp only [map_zsmul]
          have hTi : T n (ev (isg (s.comp (integralSimplexFace n i)))) =
              R n (s.comp (integralSimplexFace n i)) := by
            change T n
              (isg (s.comp (integralSimplexFace n i)) (ULift.up 1)) = _
            exact (hT n _ (ULift.up 1)).trans (one_zsmul _)
          exact congrArg (fun c : (ic X).X (n + 1) =>
            ((-1 : Int) ^ i.val) • c) (hTi.trans (hface n s i))
        have hpr := congrArg (integralTupleRealization (n + 1) (n + 1) s)
          (integralOrderedPrism_boundary (isb (n + 1))
            (n + 1) (Finsupp.single (integralSimplexVertices (n + 1)) 1))
        rw [map_add, map_sub, integralTupleRealization_single, one_smul,
          integralSimplexAffine_vertices, ContinuousMap.comp_id] at hpr
        rw [dNext_eq P (show (ComplexShape.down Nat).Rel (n + 1) n from rfl),
          prevD_eq P (show (ComplexShape.down Nat).Rel (n + 2) (n + 1) from rfl)]
        simp only [P, dif_pos rfl, eqToHom_refl, Category.comp_id]
        change isg s (ULift.up 1) =
          T n ((ic X).d (n + 1) n (isg s (ULift.up 1))) +
            (ic X).d (n + 2) (n + 1)
              (T (n + 1) (isg s (ULift.up 1))) +
            (integralBarycentricSubdivision X).f (n + 1)
              (isg s (ULift.up 1))
        rw [htd, hT, one_smul, hS]
        dsimp only [R]
        rw [integralTupleRealization_boundary]
        calc
          _ = _ := sub_eq_iff_eq_add.mp hpr.symm
          _ = _ := by abel
  refine { hom := P, zero := ?_, comm := ?_ }
  · intro i j hij
    exact dif_neg hij
  · intro n
    apply SSet.chainComplex_hom_ext
    intro x
    obtain ⟨s, rfl⟩ :=
      ((TopCat.of X).toSSetObjEquiv (Opposite.op ⦋n⦌)).symm.surjective x
    change (CategoryStruct.comp (isg s ) ( 𝟙 ((ic X).X n))) =
      (CategoryStruct.comp (isg s ) (
        (dNext n P + prevD n P + (integralBarycentricSubdivision X).f n)))
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
      apply ULift.ext
      simp
    change isg s a =
      (dNext n P + prevD n P + (integralBarycentricSubdivision X).f n)
        (isg s a)
    rw [ha]
    simp only [map_zsmul]
    exact congrArg (fun c : (ic X).X n => a.down • c) (hunit n s)

def integralSubdivisionIterate (X : Type u) [TopologicalSpace X] (k : Nat) :
    ic X ⟶ ic X :=
  let S : CategoryTheory.End (ic X) :=
    CategoryTheory.End.of (integralBarycentricSubdivision X)
  CategoryTheory.End.asHom (S ^ k)

def integralIteratedSubdivisionPrism (X : Type u) [TopologicalSpace X]
    (k : Nat) : Homotopy (𝟙 (ic X)) (integralSubdivisionIterate X k) := by
  classical
  let S : CategoryTheory.End (ic X) :=
    CategoryTheory.End.of (integralBarycentricSubdivision X)
  let T := integralSubdivisionPrism X
  let P (k i j : Nat) :=
    ∑ r ∈ Finset.range k, (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f i ) ( T.hom i j))
  have hstep (r i : Nat) :
      (CategoryTheory.End.asHom (S ^ r)).f i =
        dNext i (fun a b => (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f a ) ( T.hom a b))) +
        prevD i (fun a b => (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f a ) ( T.hom a b))) +
        (CategoryTheory.End.asHom (S ^ (r + 1))).f i := by
    have h := (T.compLeft (CategoryTheory.End.asHom (S ^ r))).comm i
    dsimp only [Homotopy.compLeft] at h
    simpa only [Category.comp_id, pow_succ',
      CategoryTheory.End.mul_def, S, CategoryTheory.End.of, CategoryTheory.End.asHom] using h
  have hc (r i : Nat) : 𝟙 ((ic X).X i) =
      dNext i (P r) + prevD i (P r) + (CategoryTheory.End.asHom (S ^ r)).f i := by
    induction r with
    | zero =>
        have hP : P 0 = 0 := by
          funext a b
          exact Finset.sum_range_zero _
        rw [hP, map_zero, map_zero, zero_add, zero_add]
        rfl
    | succ r ih =>
        have hP : P (r + 1) = P r +
            (fun a b => (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f a ) ( T.hom a b))) := by
          funext a b
          exact Finset.sum_range_succ _ r
        rw [hP, map_add, map_add]
        calc
          _ = _ := ih
          _ = _ := by rw [hstep r i]; abel
  refine { hom := P k, zero := ?_, comm := hc k }
  intro i j hij
  dsimp only [P]
  apply Finset.sum_eq_zero
  intro r _
  rw [T.zero i j hij, CategoryTheory.Limits.comp_zero]

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {I : Type v}

theorem integralSubdivision_small (U : I → Set X) (n : Nat)
    (c : (ic X).X n) (hc : c ∈ integralSmallChains U n) :
    (integralBarycentricSubdivision X).f n c ∈ integralSmallChains U n := by
  have hle : integralSmallChains U n ≤
      (integralSmallChains U n).comap ((integralBarycentricSubdivision X).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    change (integralBarycentricSubdivision X).f n
      (isg s.val (ULift.up 1)) ∈ integralSmallChains U n
    have hS : (integralBarycentricSubdivision X).f n
        (isg s.val (ULift.up 1)) =
      integralTupleRealization n n s.val
        (ios (isb n) (n + 1)
          (Finsupp.single (integralSimplexVertices n) 1)) := by
      let Q (t : C(isp n, X)) :=
        integralTupleRealization n n t
          (ios (isb n) (n + 1)
            (Finsupp.single (integralSimplexVertices n) 1))
      let : MulAction Int ((ic X).X n) :=
        ((ic X).X n).isModule.toDistribMulAction.toMulAction
      change (Finsupp.lsum (N := (ic X).X n) Int
        (fun t : C(isp n, X) =>
          (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
            (M := (ic X).X n) (Q t)))
        (integralChainCoordinates X n (isg s.val (ULift.up 1))) = Q s.val
      rw [integralChainCoordinates_generator, Finsupp.lsum_single,
        LinearMap.smulRight_apply]
      exact (int_smul_eq_zsmul ((ic X).X n).isModule 1 _).trans (one_zsmul _)
    rw [hS]
    exact integralTupleRealization_small U n n s.val s.property _
  exact hle hc

theorem integralIteratedSubdivisionPrism_small (U : I → Set X) (k i j : Nat)
    (c : (ic X).X i) (hc : c ∈ integralSmallChains U i) :
    (integralIteratedSubdivisionPrism X k).hom i j c ∈ integralSmallChains U j := by
  let S : CategoryTheory.End (ic X) :=
    CategoryTheory.End.of (integralBarycentricSubdivision X)
  have hpow (r n : Nat) (c : (ic X).X n)
      (hc : c ∈ integralSmallChains U n) :
      (CategoryTheory.End.asHom (S ^ r)).f n c ∈ integralSmallChains U n := by
    induction r with
    | zero => simpa using hc
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact integralSubdivision_small U n _ ih
  have hT (a b : Nat) (c : (ic X).X a)
      (hc : c ∈ integralSmallChains U a) :
      (integralSubdivisionPrism X).hom a b c ∈ integralSmallChains U b := by
    by_cases hab : a + 1 = b
    · subst b
      have hle : integralSmallChains U a ≤ (integralSmallChains U (a + 1)).comap
          ((integralSubdivisionPrism X).hom a (a + 1)).hom := by
        apply Submodule.span_le.mpr
        rintro _ ⟨s, rfl⟩
        change (integralSubdivisionPrism X).hom a (a + 1)
          (isg s.val (ULift.up 1)) ∈ integralSmallChains U (a + 1)
        have hgen : (integralSubdivisionPrism X).hom a (a + 1)
            (isg s.val (ULift.up 1)) =
          integralTupleRealization a (a + 1) s.val
            (integralOrderedPrism (isb a) (a + 1)
              (Finsupp.single (integralSimplexVertices a) 1)) := by
          let Q (t : C(isp a, X)) :=
            integralTupleRealization a (a + 1) t
              (integralOrderedPrism (isb a) (a + 1)
                (Finsupp.single (integralSimplexVertices a) 1))
          let : MulAction Int ((ic X).X (a + 1)) :=
            ((ic X).X (a + 1)).isModule.toDistribMulAction.toMulAction
          simp only [integralSubdivisionPrism, dif_pos rfl, eqToHom_refl]
          change (Finsupp.lsum (N := (ic X).X (a + 1)) Int
            (fun t : C(isp a, X) =>
              (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
                (M := (ic X).X (a + 1)) (Q t)))
            (integralChainCoordinates X a (isg s.val (ULift.up 1))) = Q s.val
          rw [integralChainCoordinates_generator, Finsupp.lsum_single,
            LinearMap.smulRight_apply]
          exact (int_smul_eq_zsmul ((ic X).X (a + 1)).isModule 1 _).trans (one_zsmul _)
        rw [hgen]
        exact integralTupleRealization_small U a (a + 1) s.val s.property _
      exact hle hc
    · rw [(integralSubdivisionPrism X).zero a b hab]
      exact (integralSmallChains U b).zero_mem
  change ((∑ r ∈ Finset.range k,
    (CategoryStruct.comp ((CategoryTheory.End.asHom (S ^ r)).f i ) ( (integralSubdivisionPrism X).hom i j))).hom) c ∈ _
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro r _
  exact hT i j _ (hpow r i c hc)

theorem integral_subdivision_eventually_small (U : I → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : (⋃ i, U i) = Set.univ)
    (n : Nat) (c : (ic X).X n) :
    ∃ k : Nat, (integralSubdivisionIterate X k).f n c ∈ integralSmallChains U n := by
  let S : CategoryTheory.End (ic X) :=
    CategoryTheory.End.of (integralBarycentricSubdivision X)
  have hS (m : Nat) (s : C(isp m, X)) :
      (integralBarycentricSubdivision X).f m (isg s (ULift.up 1)) =
        integralTupleRealization m m s
          (ios (isb m) (m + 1)
            (Finsupp.single (integralSimplexVertices m) 1)) := by
    let Q (t : C(isp m, X)) :=
      integralTupleRealization m m t
        (ios (isb m) (m + 1)
          (Finsupp.single (integralSimplexVertices m) 1))
    let : MulAction Int ((ic X).X m) :=
      ((ic X).X m).isModule.toDistribMulAction.toMulAction
    change (Finsupp.lsum (N := (ic X).X m) Int
      (fun t : C(isp m, X) =>
        (ULift.moduleEquiv : ULift.{u} Int ≃ₗ[Int] Int).toLinearMap.smulRight
          (M := (ic X).X m) (Q t)))
      (integralChainCoordinates X m (isg s (ULift.up 1))) = Q s
    rw [integralChainCoordinates_generator, Finsupp.lsum_single,
      LinearMap.smulRight_apply]
    exact (int_smul_eq_zsmul ((ic X).X m).isModule 1 _).trans (one_zsmul _)
  -- This identifies the actual chain-map iterate with the geometric ordered iterate.
  have hreal (d m : Nat) (s : C(isp d, X))
      (b : integralOrderedChains (isp d) (m + 1)) :
      (integralBarycentricSubdivision X).f m (integralTupleRealization d m s b) =
        integralTupleRealization d m s
          (ios (isb d) (m + 1) b) := by
    have he : ((integralBarycentricSubdivision X).f m).hom.comp
          (integralTupleRealization d m s) =
        (integralTupleRealization d m s).comp
          (ios (isb d) (m + 1)) := by
      apply Finsupp.lhom_ext'
      intro w
      apply LinearMap.ext_ring
      change (integralBarycentricSubdivision X).f m
          (integralTupleRealization d m s (Finsupp.single w 1)) =
        integralTupleRealization d m s
          (ios (isb d) (m + 1)
            (Finsupp.single w 1))
      have hb (k : Nat) (v : Fin (k + 1) → isp m) :
          integralSimplexAffine w (isb m k v) =
            isb d k (integralSimplexAffine w ∘ v) :=
        integralSimplexAffine_barycenter w v
      have hvertex : integralSimplexAffine w ∘ integralSimplexVertices m = w := by
        funext i
        exact integralSimplexAffine_vertex w i
      rw [integralTupleRealization_single, one_smul, hS,
        integralTupleRealization_affine,
        integralOrderedSubdivision_map (isb m)
          (isb d) (integralSimplexAffine w) hb,
        integralOrderedMap_single, hvertex]
    exact LinearMap.congr_fun he b
  have hiter (r d m : Nat) (s : C(isp d, X))
      (b : integralOrderedChains (isp d) (m + 1)) :
      (CategoryTheory.End.asHom (S ^ r)).f m (integralTupleRealization d m s b) =
        integralTupleRealization d m s
          ((ios (isb d) (m + 1) ^ r) b) := by
    induction r with
    | zero => rfl
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        change (integralBarycentricSubdivision X).f m
            ((CategoryTheory.End.asHom (S ^ r)).f m (integralTupleRealization d m s b)) = _
        rw [ih, hreal, pow_succ', Module.End.mul_apply]
  have hpow (r m : Nat) (b : (ic X).X m)
      (hb : b ∈ integralSmallChains U m) :
      (CategoryTheory.End.asHom (S ^ r)).f m b ∈ integralSmallChains U m := by
    induction r with
    | zero => simpa using hb
    | succ r ih =>
        rw [pow_succ', CategoryTheory.End.mul_def]
        exact integralSubdivision_small U m _ ih
  have hgen (s : C(isp n, X)) :
      ∃ r : Nat, (CategoryTheory.End.asHom (S ^ r)).f n
        (isg s (ULift.up 1)) ∈ integralSmallChains U n := by
    cases n with
    | zero =>
        have hx : s (integralSimplexVertices 0 0) ∈ ⋃ i, U i := by
          rw [hcover]
          exact Set.mem_univ _
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        have hs : IntegralSmallSimplex U s := by
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          simpa only [Subsingleton.elim z (integralSimplexVertices 0 0)] using hi
        refine ⟨0, ?_⟩
        change isg s (ULift.up 1) ∈ integralSmallChains U 0
        exact Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩
    | succ m =>
        let V : I → Set (isp (m + 1)) := fun i => s ⁻¹' U i
        have hV : ∀ i, IsOpen (V i) := fun i => (hU i).preimage s.continuous
        have hVc : Set.univ ⊆ ⋃ i, V i := by
          intro z _
          have hz : s z ∈ ⋃ i, U i := by rw [hcover]; exact Set.mem_univ _
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
          exact Set.mem_iUnion.mpr ⟨i, hi⟩
        obtain ⟨δ, hδ, hball⟩ :=
          lebesgue_number_lemma_of_metric (s := Set.univ) isCompact_univ hV hVc
        let q : Real := ((m + 1 : Nat) : Real) / (((m + 1 : Nat) : Real) + 1)
        have hq0 : 0 ≤ q := by dsimp only [q]; positivity
        have hq1 : q < 1 := by
          dsimp only [q]
          rw [div_lt_one (by positivity)]
          exact lt_add_one _
        have hlim : ∀ᶠ r in Filter.atTop, q ^ r < δ :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).eventually (gt_mem_nhds hδ)
        obtain ⟨r, hr⟩ := hlim.exists
        let b := (ios (isb (m + 1))
          (m + 2) ^ r) (Finsupp.single (integralSimplexVertices (m + 1)) 1)
        have hvertices (i j : Fin (m + 2)) :
            dist (integralSimplexVertices (m + 1) i)
              (integralSimplexVertices (m + 1) j) ≤ 1 := by
          exact (Metric.dist_le_diam_of_mem
            (isCompact_stdSimplex Real (Fin (m + 2))).isBounded
            (integralSimplexVertices (m + 1) i).property
            (integralSimplexVertices (m + 1) j).property).trans diam_stdSimplex_le
        have hsmall (w : Fin (m + 2) → isp (m + 1)) (hw : w ∈ b.support) :
            IntegralSmallSimplex U (s.comp (integralSimplexAffine w)) := by
          have hmesh : ∀ i j, dist (w i) (w j) ≤ q ^ r := by
            simpa only [q, mul_one] using
              integralSimplexSubdivision_iterate_mesh r (integralSimplexVertices (m + 1))
                1 zero_le_one hvertices w hw
          obtain ⟨i, hi⟩ := hball (w 0) (Set.mem_univ _)
          refine ⟨i, ?_⟩
          rintro _ ⟨z, rfl⟩
          apply hi
          change dist (integralSimplexAffine w z) (w 0) < δ
          have hd := integralSimplexAffine_dist_le w (q ^ r) (pow_nonneg hq0 r)
            hmesh z (integralSimplexVertices (m + 1) 0)
          rw [integralSimplexAffine_vertex] at hd
          exact hd.trans_lt hr
        have hbase : integralTupleRealization (m + 1) (m + 1) s
            (Finsupp.single (integralSimplexVertices (m + 1)) 1) =
              isg s (ULift.up 1) := by
          rw [integralTupleRealization_single, one_smul,
            integralSimplexAffine_vertices, ContinuousMap.comp_id]
        refine ⟨r, ?_⟩
        rw [← hbase, hiter]
        change integralTupleRealization (m + 1) (m + 1) s b ∈ integralSmallChains U (m + 1)
        rw [← Finsupp.sum_single b]
        change integralTupleRealization (m + 1) (m + 1) s
          (∑ w ∈ b.support, Finsupp.single w (b w)) ∈ integralSmallChains U (m + 1)
        rw [map_sum]
        apply Submodule.sum_mem
        intro w hw
        rw [integralTupleRealization_single]
        apply (integralSmallChains U (m + 1)).toAddSubgroup.zsmul_mem
        exact Submodule.subset_span ⟨⟨_, hsmall w hw⟩, rfl⟩
  choose count hcount using hgen
  let k := (integralChainCoordinates X n c).support.sup count
  refine ⟨k, ?_⟩
  change (CategoryTheory.End.asHom (S ^ k)).f n c ∈ integralSmallChains U n
  rw [integral_chain_finite_representation n c, map_sum]
  apply Submodule.sum_mem
  intro s hs
  let a := integralChainCoordinates X n c s
  have ha : a = a.down • (ULift.up 1 : ULift.{u} Int) := by
    apply ULift.ext
    simp
  change (CategoryTheory.End.asHom (S ^ k)).f n (isg s a) ∈ _
  rw [ha]
  simp only [map_zsmul]
  apply (integralSmallChains U n).toAddSubgroup.zsmul_mem
  have hle : count s ≤ k := Finset.le_sup hs
  have hk : k = (k - count s) + count s := (Nat.sub_add_cancel hle).symm
  rw [hk, pow_add, CategoryTheory.End.mul_def]
  exact hpow (k - count s) n _ (hcount s)

end Poincare.Topology

end FzIntegralSubdivision

noncomputable section FzIntegralSmallHomology

/-!
# Small chains compute integral singular homology

The proof works with elements of the actual cycle and homology modules.
Subdivision provides small representatives, and the subdivision prism turns
an ambient bounding chain into a small bounding chain. This includes degree zero.
-/


open CategoryTheory Limits

universe u v

namespace Poincare.Topology

theorem integralHomologyπ_eq_zero_iff
    (K : ChainComplex (ModuleCat.{u} Int) Nat) (n : Nat) (z : K.cycles n) :
    K.homologyπ n z = 0 ↔
      ∃ b : K.X (n + 1), K.d (n + 1) n b = K.iCycles n z := by
  let T := ShortComplex.mk (K.toCycles (n + 1) n) (K.homologyπ n)
    (K.toCycles_comp_homologyπ (n + 1) n)
  have hT : T.Exact := T.exact_of_g_is_cokernel
    (K.homologyIsCokernel (n + 1) n (by simp))
  constructor
  · intro hz
    obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff T).mp hT z hz
    refine ⟨b, ?_⟩
    have he := congrArg (K.iCycles n) hb
    simpa only [T, ← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i] using he
  · rintro ⟨b, hb⟩
    have hb' : K.toCycles (n + 1) n b = z := by
      apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
      simpa only [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i] using hb
    rw [← hb']
    exact congrArg (fun q => q b) (K.toCycles_comp_homologyπ (n + 1) n)

private theorem integralSmall_boundary
    {X : Type u} [TopologicalSpace X] {I : Type v}
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (n : Nat)
    (c : (ic X).X n)
    (hc : (ic X).d n (n - 1) c = 0)
    (hsmall : c ∈ integralSmallChains U n)
    (b : (ic X).X (n + 1))
    (hb : (ic X).d (n + 1) n b = c) :
    ∃ b' : (ic X).X (n + 1),
      b' ∈ integralSmallChains U (n + 1) ∧
      (ic X).d (n + 1) n b' = c := by
  obtain ⟨k, hk⟩ := integral_subdivision_eventually_small U hU hcover (n + 1) b
  let K := ic X
  let S := integralSubdivisionIterate X k
  let H := integralIteratedSubdivisionPrism X k
  refine ⟨S.f (n + 1) b + H.hom n (n + 1) c,
    (integralSmallChains U (n + 1)).add_mem hk
      (integralIteratedSubdivisionPrism_small U k n (n + 1) c hsmall), ?_⟩
  have hbS : K.d (n + 1) n (S.f (n + 1) b) = S.f n c := by
    have he := congrArg (fun q => q b) (S.comm (n + 1) n)
    change K.d (n + 1) n (S.f (n + 1) b) = S.f n (K.d (n + 1) n b) at he
    rw [hb] at he
    exact he
  rw [map_add, hbS]
  have he := congrArg (fun q => q c) (H.comm n)
  rw [HomologicalComplex.id_f] at he
  cases n with
  | zero =>
      rw [dNext_eq_zero H.hom 0 (by simp),
        prevD_eq H.hom (show (ComplexShape.down Nat).Rel 1 0 from rfl)] at he
      change c = 0 + K.d 1 0 (H.hom 0 1 c) + S.f 0 c at he
      rw [zero_add] at he
      exact (add_comm _ _).trans he.symm
  | succ m =>
      rw [dNext_eq H.hom (show (ComplexShape.down Nat).Rel (m + 1) m from rfl),
        prevD_eq H.hom (show (ComplexShape.down Nat).Rel (m + 2) (m + 1) from rfl)] at he
      change c = H.hom m (m + 1) (K.d (m + 1) m c) +
        K.d (m + 2) (m + 1) (H.hom (m + 1) (m + 2) c) + S.f (m + 1) c at he
      have hc' : K.d (m + 1) m c = 0 := by simpa using hc
      rw [hc', map_zero, zero_add] at he
      exact (add_comm _ _).trans he.symm

variable {X : Type u} [TopologicalSpace X] {I : Type v}

/-- The inclusion of small integral chains induces an isomorphism in every degree. -/
theorem integralSmallChainInclusion_homology_isIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (integralSmallChainInclusion U) n) := by
  let K := ic X
  let L := integralSmallChainComplex U
  let f := integralSmallChainInclusion U
  have hi (z : L.cycles n) :
      K.iCycles n (HomologicalComplex.cyclesMap f n z) =
        f.f n (L.iCycles n z) := by
    exact congrArg (fun q => q z) (HomologicalComplex.cyclesMap_i f n)
  have hπ (z : L.cycles n) :
      K.homologyπ n (HomologicalComplex.cyclesMap f n z) =
        HomologicalComplex.homologyMap f n (L.homologyπ n z) := by
    exact (congrArg (fun q => q z)
      (HomologicalComplex.homologyπ_naturality (φ := f) (i := n))).symm
  have hinj : Function.Injective (HomologicalComplex.homologyMap f n) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (L.homologyπ n)).mp inferInstance y
    have hz0 : K.homologyπ n (HomologicalComplex.cyclesMap f n z) = 0 := by
      rw [hπ, hz, hy]
    obtain ⟨b, hb⟩ := (integralHomologyπ_eq_zero_iff K n _).mp hz0
    rw [hi] at hb
    let c := L.iCycles n z
    have hc : K.d n (n - 1) (f.f n c) = 0 := by
      have he := congrArg (fun q => q c) (f.comm n (n - 1))
      change K.d n (n - 1) (f.f n c) = f.f (n - 1) (L.d n (n - 1) c) at he
      have hcz : L.d n (n - 1) c = 0 :=
        congrArg (fun q => q z) (L.iCycles_d n (n - 1))
      rw [hcz, map_zero] at he
      exact he
    obtain ⟨b', hb'small, hb'⟩ := integralSmall_boundary U hU hcover n
      (f.f n c) hc c.property b hb
    have hzsmall : L.homologyπ n z = 0 := by
      apply (integralHomologyπ_eq_zero_iff L n z).mpr
      refine ⟨⟨b', hb'small⟩, ?_⟩
      apply Subtype.ext
      exact hb'
    exact hz.symm.trans hzsmall
  have hsurj : Function.Surjective (HomologicalComplex.homologyMap f n) := by
    intro y
    obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance y
    obtain ⟨k, hk⟩ := integral_subdivision_eventually_small U hU hcover n (K.iCycles n z)
    let S := integralSubdivisionIterate X k
    let z' := HomologicalComplex.cyclesMap S n z
    have hi' : K.iCycles n z' = S.f n (K.iCycles n z) :=
      congrArg (fun q => q z) (HomologicalComplex.cyclesMap_i S n)
    let c : L.X n := ⟨K.iCycles n z', by rw [hi']; exact hk⟩
    have hc : (L.sc n).g c = 0 := by
      apply Subtype.ext
      exact congrArg (fun q => q z') (K.iCycles_d n ((ComplexShape.down Nat).next n))
    let w : L.cycles n := (L.sc n).cyclesMk c hc
    have hw : L.iCycles n w = c := (L.sc n).i_cyclesMk c hc
    have hwmap : HomologicalComplex.cyclesMap f n w = z' := by
      apply (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
      rw [hi, hw]
      rfl
    refine ⟨L.homologyπ n w, ?_⟩
    rw [← hπ, hwmap]
    have hS : HomologicalComplex.homologyMap S n = 𝟙 _ := by
      simpa only [HomologicalComplex.homologyMap_id] using
        (integralIteratedSubdivisionPrism X k).homologyMap_eq n |>.symm
    have he := congrArg (fun q => q z)
      (HomologicalComplex.homologyπ_naturality (φ := S) (i := n))
    rw [hS] at he
    exact he.symm.trans hz
  let : Mono (HomologicalComplex.homologyMap f n) :=
    (ModuleCat.mono_iff_injective _).mpr hinj
  let : Epi (HomologicalComplex.homologyMap f n) :=
    (ModuleCat.epi_iff_surjective _).mpr hsurj
  exact isIso_of_mono_of_epi _

/-- Small chains and all singular chains have the same integral homology. -/
theorem integralSmallChainInclusion_quasiIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) :
    QuasiIso (integralSmallChainInclusion U) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact integralSmallChainInclusion_homology_isIso U hU hcover n

end Poincare.Topology

end FzIntegralSmallHomology

noncomputable section FzIntegralSmallRelativeChains

/-!
# Small relative integral chains

The small chains of a pair are the cokernel of the restricted-cover subspace
inclusion. The canonical map to relative singular chains is a quasi-isomorphism.
-/


open CategoryTheory Limits

universe u v

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X] {I : Type v}

private theorem integralSubspaceChains_small (U : I → Set X) (A : Set X)
    (n : Nat) (c : (ic A).X n)
    (hc : c ∈ integralSmallChains (fun i => (Subtype.val : A → X) ⁻¹' U i) n) :
    (integralSubspaceChains A).f n c ∈ integralSmallChains U n := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hle : integralSmallChains V n ≤
      (integralSmallChains U n).comap ((integralSubspaceChains A).f n).hom := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    let v : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
    have he := congrArg (fun q => q (ULift.up 1)) (integralSingularGenerator_map s.val v)
    change (integralSubspaceChains A).f n (isg s.val (ULift.up 1)) =
      isg (v.comp s.val) (ULift.up 1) at he
    change (integralSubspaceChains A).f n (isg s.val (ULift.up 1))
      ∈ integralSmallChains U n
    rw [he]
    apply Submodule.subset_span
    refine ⟨⟨v.comp s.val, ?_⟩, rfl⟩
    obtain ⟨i, hi⟩ := s.property
    refine ⟨i, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact hi ⟨z, rfl⟩
  exact hle hc

/-- The subspace-chain inclusion restricted to small chains. -/
def integralSmallSubspaceChains (U : I → Set X) (A : Set X) :
    integralSmallChainComplex (fun i => (Subtype.val : A → X) ⁻¹' U i) ⟶
      integralSmallChainComplex U where
  f n := by
    let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
    letI : Module Int (integralSmallChains V n) := (integralSmallChains V n).module
    letI : Module Int (integralSmallChains U n) := (integralSmallChains U n).module
    exact ModuleCat.ofHom (LinearMap.codRestrict (integralSmallChains U n)
      (((integralSubspaceChains A).f n).hom.domRestrict (integralSmallChains V n))
      (fun c => integralSubspaceChains_small U A n c.val c.property))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact congrArg (fun q => q c.val) ((integralSubspaceChains A).comm i j)

theorem integralSmallSubspaceChains_inclusion (U : I → Set X) (A : Set X) :
    (CategoryStruct.comp (integralSmallSubspaceChains U A ) ( integralSmallChainInclusion U)) =
      (CategoryStruct.comp (integralSmallChainInclusion (fun i => (Subtype.val : A → X) ⁻¹' U i) ) (
        integralSubspaceChains A)) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  rfl

theorem integralSmallSubspaceChains_mono (U : I → Set X) (A : Set X) :
    Mono (integralSmallSubspaceChains U A) := by
  let : Mono (integralSubspaceChains A) := integralSubspaceChains_mono A
  apply HomologicalComplex.mono_of_mono_f
  intro n
  apply (ModuleCat.mono_iff_injective _).mpr
  intro a b h
  apply Subtype.ext
  apply (ModuleCat.mono_iff_injective ((integralSubspaceChains A).f n)).mp inferInstance
  exact congrArg Subtype.val h

/-- The actual cokernel complex of small chains of the subspace. -/
abbrev integralSmallRelativeChains (U : I → Set X) (A : Set X) :
    ChainComplex (ModuleCat.{u} Int) Nat :=
  cokernel (integralSmallSubspaceChains U A)

abbrev integralSmallRelativeProjection (U : I → Set X) (A : Set X) :
    integralSmallChainComplex U ⟶ integralSmallRelativeChains U A :=
  cokernel.π (integralSmallSubspaceChains U A)

/-- The canonical relative comparison induced by the two small-chain inclusions. -/
def integralSmallRelativeComparison (U : I → Set X) (A : Set X) :
    integralSmallRelativeChains U A ⟶ integralRelativeChains A :=
  cokernel.map (integralSmallSubspaceChains U A) (integralSubspaceChains A)
    (integralSmallChainInclusion (fun i => (Subtype.val : A → X) ⁻¹' U i))
    (integralSmallChainInclusion U) (integralSmallSubspaceChains_inclusion U A)

theorem integralSmallRelativeComparison_projection (U : I → Set X) (A : Set X) :
    (CategoryStruct.comp (integralSmallRelativeProjection U A ) ( integralSmallRelativeComparison U A)) =
      (CategoryStruct.comp (integralSmallChainInclusion U ) ( integralRelativeProjection A)) :=
  cokernel.π_desc _ _ _

/-- Small relative chains compute relative integral homology for every open cover. -/
theorem integralSmallRelativeComparison_quasiIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X) :
    QuasiIso (integralSmallRelativeComparison U A) := by
  let V : I → Set A := fun i => (Subtype.val : A → X) ⁻¹' U i
  have hV : ∀ i, IsOpen (V i) := fun i => (hU i).preimage continuous_subtype_val
  have hcoverV : (⋃ i, V i) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro a
    have ha : a.val ∈ ⋃ i, U i := by rw [hcover]; exact Set.mem_univ _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  let S := ShortComplex.cokernelSequence (integralSmallSubspaceChains U A)
  have hS : S.ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact _
      mono_f := integralSmallSubspaceChains_mono U A }
  let φ : S ⟶ integralPairSequence A :=
    { τ₁ := integralSmallChainInclusion V
      τ₂ := integralSmallChainInclusion U
      τ₃ := integralSmallRelativeComparison U A
      comm₁₂ := integralSmallSubspaceChains_inclusion U A
      comm₂₃ := (integralSmallRelativeComparison_projection U A).symm }
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ hS
    (integralPairSequence_shortExact A)
    (integralSmallChainInclusion_quasiIso V hV hcoverV)
    (integralSmallChainInclusion_quasiIso U hU hcover)

theorem integralSmallRelativeComparison_homology_isIso
    (U : I → Set X) (hU : ∀ i, IsOpen (U i))
    (hcover : (⋃ i, U i) = Set.univ) (A : Set X) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap (integralSmallRelativeComparison U A) n) := by
  let := integralSmallRelativeComparison_quasiIso U hU hcover A
  infer_instance

end Poincare.Topology

end FzIntegralSmallRelativeChains

noncomputable section FzIntegralExcision

/-!
# Integral singular excision for an open cover

The map of pairs `(B, A intersect B) -> (X, A)` induces an isomorphism when
the two open subspaces cover `X`. The proof identifies its small-chain factor
as a degreewise cokernel isomorphism using singular-simplex support.
-/


open CategoryTheory Limits

universe u

namespace Poincare.Topology

private theorem integralCokernelMap_isIso
    {K₁ K₂ L₁ L₂ : ChainComplex (ModuleCat.{u} Int) Nat}
    (f : K₁ ⟶ K₂) (g : L₁ ⟶ L₂) (p : K₁ ⟶ L₁) (q : K₂ ⟶ L₂)
    (w : (CategoryStruct.comp (f ) ( q)) = (CategoryStruct.comp (p ) ( g)))
    (hspan : ∀ (n : Nat) (d : L₂.X n),
      ∃ (b : K₂.X n) (c : L₁.X n), q.f n b + g.f n c = d)
    (hinter : ∀ (n : Nat) (b : K₂.X n),
      q.f n b ∈ LinearMap.range (g.f n).hom → b ∈ LinearMap.range (f.f n).hom) :
    IsIso (cokernel.map f g p q w) := by
  let r := cokernel.map f g p q w
  let πf := cokernel.π f
  let πg := cokernel.π g
  have hπ (n : Nat) : (CategoryStruct.comp (πf.f n ) ( r.f n)) = (CategoryStruct.comp (q.f n ) ( πg.f n)) :=
    congrArg (fun k => k.f n) (cokernel.π_desc f ((CategoryStruct.comp (q ) ( cokernel.π g))) _)
  have hker {C D : ChainComplex (ModuleCat.{u} Int) Nat} (k : C ⟶ D)
      (n : Nat) (d : D.X n) :
      (cokernel.π k).f n d = 0 ↔ d ∈ LinearMap.range (k.f n).hom := by
    constructor
    · intro hd
      exact (ShortComplex.moduleCat_exact_iff _).mp
        ((ShortComplex.cokernelSequence_exact k).map
          (HomologicalComplex.eval (ModuleCat.{u} Int) (ComplexShape.down Nat) n)) d hd
    · rintro ⟨c, rfl⟩
      exact congrArg (fun h => h.f n c) (cokernel.condition k)
  have hdeg (n : Nat) : IsIso (r.f n) := by
    have hinj : Function.Injective (r.f n) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro y hy
      obtain ⟨b, hb⟩ := (ModuleCat.epi_iff_surjective (πf.f n)).mp inferInstance y
      have hqb : πg.f n (q.f n b) = 0 := by
        have he := congrArg (fun k => k b) (hπ n)
        change r.f n (πf.f n b) = πg.f n (q.f n b) at he
        exact he.symm.trans (by rw [hb]; exact hy)
      exact hb.symm.trans ((hker f n b).mpr (hinter n b ((hker g n _).mp hqb)))
    have hsurj : Function.Surjective (r.f n) := by
      intro y
      obtain ⟨d, hd⟩ := (ModuleCat.epi_iff_surjective (πg.f n)).mp inferInstance y
      obtain ⟨b, c, hbc⟩ := hspan n d
      refine ⟨πf.f n b, ?_⟩
      calc
        r.f n (πf.f n b) = πg.f n (q.f n b) :=
          congrArg (fun k => k b) (hπ n)
        _ = πg.f n (q.f n b + g.f n c) := by
          rw [map_add, (hker g n _).mpr ⟨c, rfl⟩, add_zero]
        _ = y := by rw [hbc, hd]
    let : Mono (r.f n) := (ModuleCat.mono_iff_injective _).mpr hinj
    let : Epi (r.f n) := (ModuleCat.epi_iff_surjective _).mpr hsurj
    exact isIso_of_mono_of_epi _
  let := hdeg
  exact HomologicalComplex.Hom.isIso_of_components _

variable {X : Type u} [TopologicalSpace X]

/-- The canonical excision map for a two-member open cover is an integral
homology isomorphism, including degree zero. -/
theorem integral_open_cover_excision
    (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (hcover : A ∪ B = Set.univ) (n : Nat) :
    IsIso (HomologicalComplex.homologyMap
      (integralRelativeMap (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
        (A := (Subtype.val : B → X) ⁻¹' A) (B := A) (fun _ hb => hb)) n) := by
  let U : Bool → Set X := fun b => if b then A else B
  let UA : Bool → Set A := fun b => (Subtype.val : A → X) ⁻¹' U b
  let UB : Bool → Set B := fun b => (Subtype.val : B → X) ⁻¹' U b
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  have hUA : UA true = Set.univ := by
    ext a
    exact ⟨fun _ => Set.mem_univ _, fun _ => a.property⟩
  have hUB : UB false = Set.univ := by
    ext b
    exact ⟨fun _ => Set.mem_univ _, fun _ => b.property⟩
  let jA := integralSmallChainInclusion UA
  let jB := integralSmallChainInclusion UB
  let j := integralSmallChainInclusion U
  let : IsIso jA := integralSmallChainInclusion_isIso_of_univ UA true hUA
  let : IsIso jB := integralSmallChainInclusion_isIso_of_univ UB false hUB
  let f := integralSubspaceChains AB
  let g := integralSmallSubspaceChains U A
  let q := (CategoryStruct.comp (inv jB ) ( integralSmallSubspaceChains U B))
  let a : C(AB, A) := ⟨fun x => ⟨x.val.val, x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let t := integralChainsFunctor.map (TopCat.ofHom a)
  let p := (CategoryStruct.comp (t ) ( inv jA))
  have hg : (CategoryStruct.comp (g ) ( j)) = (CategoryStruct.comp (jA ) ( integralSubspaceChains A)) :=
    integralSmallSubspaceChains_inclusion U A
  have hq : (CategoryStruct.comp (q ) ( j)) = integralSubspaceChains B := by
    dsimp only [q]
    rw [Category.assoc, integralSmallSubspaceChains_inclusion U B,
      ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  have ht : (CategoryStruct.comp (f ) ( integralSubspaceChains B)) = (CategoryStruct.comp (t ) ( integralSubspaceChains A)) := by
    change (CategoryStruct.comp (integralChainsFunctor.map _ ) ( integralChainsFunctor.map _)) =
      (CategoryStruct.comp (integralChainsFunctor.map _ ) ( integralChainsFunctor.map _))
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have w : (CategoryStruct.comp (f ) ( q)) = (CategoryStruct.comp (p ) ( g)) := by
    let : Mono j := integralSmallChainInclusion_mono U
    apply (cancel_mono j).mp
    rw [Category.assoc, hq, Category.assoc, hg]
    dsimp only [p]
    rw [Category.assoc, ← Category.assoc (inv jA), IsIso.inv_hom_id,
      Category.id_comp, ht]
  let r := cokernel.map f g p q w
  have hqval (m : Nat) (b : (ic B).X m) :
      j.f m (q.f m b) = (integralSubspaceChains B).f m b :=
    congrArg (fun k => k.f m b) hq
  have hgval (m : Nat) (a' : (integralSmallChainComplex UA).X m) :
      j.f m (g.f m a') = (integralSubspaceChains A).f m (jA.f m a') :=
    congrArg (fun k => k.f m a') hg
  have hspan (m : Nat) (d : (integralSmallChainComplex U).X m) :
      ∃ (b : (ic B).X m) (c : (integralSmallChainComplex UA).X m),
        q.f m b + g.f m c = d := by
    have hd : d.val ∈ LinearMap.range ((integralSubspaceChains A).f m).hom ⊔
        LinearMap.range ((integralSubspaceChains B).f m).hom := by
      rw [← integralSmallChains_two_eq_sup A B m]
      exact d.property
    obtain ⟨x, ⟨a', rfl⟩, y, ⟨b, rfl⟩, hab⟩ := Submodule.mem_sup.mp hd
    refine ⟨b, (inv jA).f m a', ?_⟩
    apply Subtype.ext
    change j.f m (q.f m b) + j.f m (g.f m ((inv jA).f m a')) = d.val
    rw [hqval, hgval]
    have hja : jA.f m ((inv jA).f m a') = a' :=
      congrArg (fun k => k.f m a') (IsIso.inv_hom_id jA)
    rw [hja]
    exact (add_comm _ _).trans hab
  have hinter (m : Nat) (b : (ic B).X m)
      (hb : q.f m b ∈ LinearMap.range (g.f m).hom) :
      b ∈ LinearMap.range (f.f m).hom := by
    apply (integralSubspaceChains_range_preimage A B m b).mp
    obtain ⟨a', ha'⟩ := hb
    refine ⟨jA.f m a', ?_⟩
    have he := congrArg (j.f m) ha'
    rw [hgval, hqval] at he
    exact he
  let : IsIso r := integralCokernelMap_isIso f g p q w hspan hinter
  have hU : ∀ b, IsOpen (U b) := by
    intro b
    cases b
    · exact hB
    · exact hA
  have hcoverU : (⋃ b, U b) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    have hx : x ∈ A ∪ B := by rw [hcover]; exact Set.mem_univ _
    rcases hx with hx | hx
    · exact Set.mem_iUnion.mpr ⟨true, hx⟩
    · exact Set.mem_iUnion.mpr ⟨false, hx⟩
  let c := integralSmallRelativeComparison U A
  have hr : (CategoryStruct.comp (integralRelativeProjection AB ) ( r)) = (CategoryStruct.comp (q ) ( integralSmallRelativeProjection U A)) :=
    cokernel.π_desc _ _ _
  have hfactor : (CategoryStruct.comp (r ) ( c)) = integralRelativeMap
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      (A := AB) (B := A) (fun _ hb => hb) := by
    apply (cancel_epi (integralRelativeProjection AB)).mp
    rw [← Category.assoc, hr, Category.assoc,
      integralSmallRelativeComparison_projection, ← Category.assoc, hq]
    exact (integralRelativeMap_projection
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
      (A := AB) (B := A) (fun _ hb => hb)).symm
  let : IsIso (HomologicalComplex.homologyMap c n) :=
    integralSmallRelativeComparison_homology_isIso U hU hcoverU A n
  rw [← hfactor, HomologicalComplex.homologyMap_comp]
  infer_instance

end Poincare.Topology

end FzIntegralExcision

noncomputable section FzIntegralCoverHomology

/-!
# Integral homology of a cover by two contractible subspaces

Excision and the homology sequence give the positive-degree suspension
isomorphism. In degree one the result is the actual kernel of the inclusion
on degree-zero homology, so disconnected overlaps remain visible.
-/


open CategoryTheory Limits

universe u

namespace Poincare.Topology

variable {X : Type u} [TopologicalSpace X]

theorem integralSubspaceChains_homology_mono_of_contractible
    (A : Set X) [ContractibleSpace A] (n : Nat) :
    Mono (HomologicalComplex.homologyMap (integralSubspaceChains A) n) := by
  obtain ⟨a, ⟨H⟩⟩ := id_nullhomotopic A
  let i : TopCat.of A ⟶ TopCat.of X :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let q : TopCat.of X ⟶ TopCat.of A := TopCat.ofHom (ContinuousMap.const X a)
  let HT : TopCat.Homotopy (𝟙 (TopCat.of A)) ((CategoryStruct.comp (i ) ( q))) := H
  have he := HT.congr_homologyMap_singularChainComplexFunctor integralCoefficient n
  change HomologicalComplex.homologyMap (integralChainsFunctor.map (𝟙 _)) n =
    HomologicalComplex.homologyMap (integralChainsFunctor.map ((CategoryStruct.comp (i ) ( q)))) n at he
  rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id,
    CategoryTheory.Functor.map_comp, HomologicalComplex.homologyMap_comp] at he
  exact mono_of_mono_fac he.symm

/-- Collapsing a contractible subspace preserves all positive integral homology. -/
theorem integralToRelativeHomology_isIso_of_contractible
    (A : Set X) [ContractibleSpace A] (n : Nat) :
    IsIso (integralToRelativeHomology A (n + 1)) := by
  let S := integralPairSequence_shortExact A
  have hA := integral_contractible_homology_isZero A (n + 1) (by omega)
  let : Mono (integralToRelativeHomology A (n + 1)) :=
    (S.homology_exact₂ (n + 1)).mono_g (hA.eq_of_src _ _)
  let : Mono (HomologicalComplex.homologyMap (integralSubspaceChains A) n) :=
    integralSubspaceChains_homology_mono_of_contractible A n
  have hδ : S.δ (n + 1) n rfl = 0 := by
    apply (cancel_mono (HomologicalComplex.homologyMap (integralSubspaceChains A) n)).mp
    exact (S.δ_comp (n + 1) n rfl).trans zero_comp.symm
  let : Epi (integralToRelativeHomology A (n + 1)) :=
    (S.homology_exact₃ (n + 1) n rfl).epi_f hδ
  exact isIso_of_mono_of_epi _

/-- The degree shift associated to an open cover by two contractible subspaces. -/
def integralContractibleCoverHomologyIso
    (A B : Set X) [ContractibleSpace A] [ContractibleSpace B]
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ) (n : Nat) :
    integralHomology X (n + 2) ≅
      integralHomology ((Subtype.val : B → X) ⁻¹' A) (n + 1) := by
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  let e := integralRelativeMap (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
    (A := AB) (B := A) (fun _ hb => hb)
  let : IsIso (integralToRelativeHomology A (n + 2)) :=
    integralToRelativeHomology_isIso_of_contractible A (n + 1)
  let : IsIso (HomologicalComplex.homologyMap e (n + 2)) :=
    integral_open_cover_excision A B hA hB hcover (n + 2)
  exact asIso (integralToRelativeHomology A (n + 2)) ≪≫
    (asIso (HomologicalComplex.homologyMap e (n + 2))).symm ≪≫
    (integralPairSequence_shortExact AB).δIso (n + 2) (n + 1) rfl
      (integral_contractible_homology_isZero B (n + 2) (by omega))
      (integral_contractible_homology_isZero B (n + 1) (by omega))

/-- The degree-one group of a contractible cover is the kernel of the
overlap inclusion on degree-zero integral homology. -/
def integralContractibleCoverHomologyOneIso
    (A B : Set X) [ContractibleSpace A] [ContractibleSpace B]
    (hA : IsOpen A) (hB : IsOpen B) (hcover : A ∪ B = Set.univ) :
    integralHomology X 1 ≅ kernel (HomologicalComplex.homologyMap
      (integralSubspaceChains ((Subtype.val : B → X) ⁻¹' A)) 0) := by
  let AB : Set B := (Subtype.val : B → X) ⁻¹' A
  let e := integralRelativeMap (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X))
    (A := AB) (B := A) (fun _ hb => hb)
  let : IsIso (integralToRelativeHomology A 1) :=
    integralToRelativeHomology_isIso_of_contractible A 0
  let : IsIso (HomologicalComplex.homologyMap e 1) :=
    integral_open_cover_excision A B hA hB hcover 1
  let S := integralPairSequence_shortExact AB
  let : Mono (S.δ 1 0 rfl) :=
    S.mono_δ 1 0 rfl (integral_contractible_homology_isZero B 1 (by omega))
  exact asIso (integralToRelativeHomology A 1) ≪≫
    (asIso (HomologicalComplex.homologyMap e 1)).symm ≪≫
    (S.homology_exact₁ 1 0 rfl).fIsKernel.conePointUniqueUpToIso (limit.isLimit _)

end Poincare.Topology

end FzIntegralCoverHomology

noncomputable section FzIntegralHomologyEquiv

/-!
# Integral homology of homotopy equivalent spaces

The isomorphism consists of the actual maps on homology induced by the
two continuous maps of the equivalence.
-/


open CategoryTheory
open scoped ContinuousMap

universe u

namespace Poincare.Topology

def integralHomologyIsoOfHomotopyEquiv
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₕ Y) (n : Nat) : integralHomology X n ≅ integralHomology Y n where
  hom := HomologicalComplex.homologyMap
    (integralChainsFunctor.map (TopCat.ofHom h.toFun)) n
  inv := HomologicalComplex.homologyMap
    (integralChainsFunctor.map (TopCat.ofHom h.invFun)) n
  hom_inv_id := by
    rw [← HomologicalComplex.homologyMap_comp, ← CategoryTheory.Functor.map_comp]
    let H : TopCat.Homotopy ((CategoryStruct.comp (TopCat.ofHom h.toFun ) ( TopCat.ofHom h.invFun)))
        (𝟙 (TopCat.of X)) := Classical.choice h.left_inv
    simpa only [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] using
      H.congr_homologyMap_singularChainComplexFunctor integralCoefficient n
  inv_hom_id := by
    rw [← HomologicalComplex.homologyMap_comp, ← CategoryTheory.Functor.map_comp]
    let H : TopCat.Homotopy ((CategoryStruct.comp (TopCat.ofHom h.invFun ) ( TopCat.ofHom h.toFun)))
        (𝟙 (TopCat.of Y)) := Classical.choice h.right_inv
    simpa only [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] using
      H.congr_homologyMap_singularChainComplexFunctor integralCoefficient n

end Poincare.Topology

end FzIntegralHomologyEquiv

noncomputable section FzSphereOpenCover

/-!
# Contractible open covers of spheres

The two complements of antipodal points are Euclidean charts. Their
intersection retracts radially onto the sphere of one lower dimension.
-/


open Set Metric
open scoped Topology ContinuousMap unitInterval

universe u

namespace Poincare.Topology

/-- Radial normalization gives an equivalence with punctured space. -/
def puncturedSpaceSphereHomotopyEquiv
    (E : Type u) [NormedAddCommGroup E] [NormedSpace Real E] :
    {x : E | x ≠ 0} ≃ₕ sphere (0 : E) 1 := by
  let P := {x : E | x ≠ 0}
  have hn (x : P) : ‖x.val‖ ≠ 0 := norm_ne_zero_iff.mpr x.property
  have hq (x : P) : ‖x.val‖⁻¹ • x.val ∈ sphere (0 : E) 1 := by
    simp [norm_smul, hn x]
  let q : C(P, sphere (0 : E) 1) :=
    ⟨fun x => ⟨‖x.val‖⁻¹ • x.val, hq x⟩,
      ((continuous_subtype_val.norm.inv₀ hn).smul continuous_subtype_val).subtype_mk hq⟩
  let j : C(sphere (0 : E) 1, P) :=
    ⟨fun x => ⟨x.val, ne_zero_of_mem_sphere one_ne_zero x⟩,
      continuous_subtype_val.subtype_mk _⟩
  let c (z : unitInterval × P) : Real :=
    (1 - (z.1 : Real)) * ‖z.2.val‖⁻¹ + (z.1 : Real)
  have hcpos (z : unitInterval × P) : 0 < c z := by
    have hnorm : 0 < ‖z.2.val‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr z.2.property)
    by_cases ht : (z.1 : Real) = 1
    · simp [c, ht]
    · have hdiff : 0 < 1 - (z.1 : Real) :=
        sub_pos.mpr (lt_of_le_of_ne z.1.property.2 ht)
      exact add_pos_of_pos_of_nonneg (mul_pos hdiff hnorm) z.1.property.1
  have hc : Continuous c :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
      ((continuous_subtype_val.comp continuous_snd).norm.inv₀ (fun z => hn z.2))).add
      (continuous_subtype_val.comp continuous_fst)
  let H : ContinuousMap.Homotopy (j.comp q) (ContinuousMap.id P) :=
    { toFun := fun z => ⟨c z • z.2.val, smul_ne_zero (hcpos z).ne' z.2.property⟩
      continuous_toFun := (hc.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
      map_zero_left x := by
        apply Subtype.ext
        change c (0, x) • x.val = ‖x.val‖⁻¹ • x.val
        simp [c]
      map_one_left x := by
        apply Subtype.ext
        change c (1, x) • x.val = x.val
        simp [c] }
  refine ⟨q, j, ⟨H⟩, ?_⟩
  have hqj : q.comp j = ContinuousMap.id (sphere (0 : E) 1) := by
    ext x
    change ‖x.val‖⁻¹ • x.val = x.val
    simp [mem_sphere_zero_iff_norm.mp x.property]
  rw [hqj]

/-- A punctured sphere chart sends the antipodal point to zero. -/
theorem exists_sphere_puncture_homeomorph
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace Real E]
    [FiniteDimensional Real E] (n : Nat) [Fact (Module.finrank Real E = n + 1)]
    (v : sphere (0 : E) 1) :
    ∃ h : ({v}ᶜ : Set (sphere (0 : E) 1)) ≃ₜ EuclideanSpace Real (Fin n),
      h ⟨-v, by simpa using (ne_neg_of_mem_unit_sphere Real v).symm⟩ = 0 := by
  let e := stereographic' n v
  let h : ({v}ᶜ : Set (sphere (0 : E) 1)) ≃ₜ EuclideanSpace Real (Fin n) :=
    (Homeomorph.setCongr (stereographic'_source v).symm).trans
      (e.toHomeomorphSourceTarget.trans
        ((Homeomorph.setCongr (stereographic'_target v)).trans (Homeomorph.Set.univ _)))
  refine ⟨h, ?_⟩
  change stereographic' n v (-v) = 0
  simp [stereographic']

/-- The two punctured charts cover a sphere and intersect in a smaller sphere up to homotopy. -/
theorem exists_sphere_contractible_open_cover (n : Nat) :
    ∃ A B : Set (sphere (0 : EuclideanSpace Real (Fin (n + 2))) 1),
      IsOpen A ∧ IsOpen B ∧ A ∪ B = Set.univ ∧
      ContractibleSpace A ∧ ContractibleSpace B ∧
      Nonempty (↥(A ∩ B) ≃ₕ sphere (0 : EuclideanSpace Real (Fin (n + 1))) 1) := by
  let E := EuclideanSpace Real (Fin (n + 2))
  let S := sphere (0 : E) 1
  let : Fact (Module.finrank Real E = (n + 1) + 1) := ⟨by simp [E]⟩
  have hSne : S.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨v, hv⟩ := hSne
  let p : S := ⟨v, hv⟩
  have hne : p ≠ -p := ne_neg_of_mem_unit_sphere Real p
  let A : Set S := {p}ᶜ
  let B : Set S := {-p}ᶜ
  obtain ⟨hA, hz⟩ := exists_sphere_puncture_homeomorph (n + 1) p
  obtain ⟨hB, _⟩ := exists_sphere_puncture_homeomorph (n + 1) (-p)
  have hcover : A ∪ B = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    by_cases hx : x = p
    · right
      simpa only [B, Set.mem_compl_iff, Set.mem_singleton_iff, hx] using hne
    · exact Or.inl hx
  let H : ↥(A ∩ B) ≃ₜ {x : A | x.val ≠ -p} :=
    { toFun := fun x => ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      invFun := fun x => ⟨x.val.val, x.val.property, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hzero (x : A) : x.val ≠ -p ↔ hA x ≠ 0 := by
    rw [← hz, hA.injective.ne_iff]
    constructor
    · intro hx h
      exact hx (congrArg Subtype.val h)
    · intro hx h
      exact hx (Subtype.ext h)
  let G := hA.subtype (p := fun x : A => x.val ≠ -p)
    (q := fun x : EuclideanSpace Real (Fin (n + 1)) => x ≠ 0) hzero
  refine ⟨A, B, isOpen_compl_singleton, isOpen_compl_singleton, hcover,
    hA.contractibleSpace, hB.contractibleSpace, ?_⟩
  exact ⟨((H.trans G).toHomotopyEquiv).trans
    (puncturedSpaceSphereHomotopyEquiv (EuclideanSpace Real (Fin (n + 1))))⟩

end Poincare.Topology

end FzSphereOpenCover

noncomputable section FzIntegralSphereHomology

/-!
# Integral sphere homology by contractible open covers

The cover and intersection equivalence are constructed from stereographic
charts, and the homology isomorphism comes from canonical excision.
-/


open CategoryTheory Metric
open scoped ContinuousMap Topology

universe u

namespace Poincare.Topology

def intersectionPreimageHomeomorph
    {X : Type u} [TopologicalSpace X] (A B : Set X) :
    ↥(A ∩ B) ≃ₜ ((Subtype.val : B → X) ⁻¹' A) where
  toFun x := ⟨⟨x.val, x.property.2⟩, x.property.1⟩
  invFun x := ⟨x.val.val, x.property, x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The actual top-degree recurrence for spheres of dimension at least two. -/
def integralSphereHomologySuccIso (n : Nat) :
    integralHomology (sphere (0 : EuclideanSpace Real (Fin (n + 3))) 1) (n + 2) ≅
      integralHomology (sphere (0 : EuclideanSpace Real (Fin (n + 2))) 1) (n + 1) := by
  apply Classical.choice
  obtain ⟨A, B, hA, hB, hcover, hAc, hBc, ⟨hAB⟩⟩ :=
    exists_sphere_contractible_open_cover (n + 1)
  let : ContractibleSpace A := hAc
  let : ContractibleSpace B := hBc
  exact ⟨integralContractibleCoverHomologyIso A B hA hB hcover n ≪≫
    integralHomologyIsoOfHomotopyEquiv
      (((intersectionPreimageHomeomorph A B).symm.toHomotopyEquiv).trans hAB) (n + 1)⟩

end Poincare.Topology

end FzIntegralSphereHomology


noncomputable section

namespace ScratchTopo

open Set Metric Topology
open scoped ContinuousMap unitInterval

abbrev Sphere (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
abbrev Disk (n : ℕ) := Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
abbrev OpenBall (n : ℕ) := Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
abbrev PuncturedBall (n : ℕ) := {x : OpenBall n // x.1 ≠ 0}

lemma sphere_pathConnected (k : ℕ) : PathConnectedSpace (Sphere (k + 1)) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (k + 2))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (show 1 < k + 2 by omega)
  exact isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hrank 0 zero_le_one)

lemma openBall_contractible (n : ℕ) : ContractibleSpace (OpenBall n) :=
  (convex_ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1).contractibleSpace
    ⟨0, Metric.mem_ball_self zero_lt_one⟩

lemma unitInterval_contractible : ContractibleSpace I :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.mpr zero_le_one⟩

lemma puncturedBall_pathConnected (k : ℕ) : PathConnectedSpace (PuncturedBall (k + 1)) := by
  have : PathConnectedSpace (Sphere (k + 1)) := sphere_pathConnected k
  have hne : Nonempty (PuncturedBall (k + 1)) := by
    obtain ⟨u⟩ := (inferInstance : Nonempty (Sphere (k + 1)))
    have hu : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    refine ⟨⟨⟨(1 / 2 : ℝ) • u.1, ?_⟩, ?_⟩⟩
    · rw [mem_ball_zero_iff, norm_smul, hu, mul_one, Real.norm_of_nonneg (by positivity)]
      norm_num
    · exact smul_ne_zero (by norm_num) (norm_ne_zero_iff.mp (by rw [hu]; norm_num))
  refine ⟨hne, fun a b => ?_⟩
  have ha_pos : 0 < ‖a.1.1‖ := norm_pos_iff.mpr a.2
  have hb_pos : 0 < ‖b.1.1‖ := norm_pos_iff.mpr b.2
  have ha_lt : ‖a.1.1‖ < 1 := mem_ball_zero_iff.mp a.1.2
  have hb_lt : ‖b.1.1‖ < 1 := mem_ball_zero_iff.mp b.1.2
  let ua : Sphere (k + 1) := ⟨‖a.1.1‖⁻¹ • a.1.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ ha_pos.ne']⟩
  let ub : Sphere (k + 1) := ⟨‖b.1.1‖⁻¹ • b.1.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hb_pos.ne']⟩
  obtain ⟨p⟩ := PathConnectedSpace.joined ua ub
  let r : I → ℝ := fun t => (1 - (t : ℝ)) * ‖a.1.1‖ + (t : ℝ) * ‖b.1.1‖
  have hr_pos : ∀ t : I, 0 < r t := fun t => by
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    by_cases h0 : (t : ℝ) = 0
    · simp [r, h0, ha_pos]
    · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm h0)
      exact add_pos_of_nonneg_of_pos (mul_nonneg ht1 ha_pos.le) (mul_pos htpos hb_pos)
  have hr_lt : ∀ t : I, r t < 1 := fun t => by
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    have h1 : (1 - (t : ℝ)) * ‖a.1.1‖ + (t : ℝ) * ‖b.1.1‖ <
        (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 := by
      by_cases h0 : (t : ℝ) = 0
      · simp [h0, ha_lt]
      · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm h0)
        exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ha_lt.le ht1)
          (mul_lt_mul_of_pos_left hb_lt htpos)
    linarith
  have hr_cont : Continuous r := by
    unfold r
    fun_prop
  have hmem : ∀ t : I, r t • (p t).1 ∈ OpenBall (k + 1) := fun t => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hr_pos t).le,
      mem_sphere_zero_iff_norm.mp (p t).2, mul_one]
    exact hr_lt t
  have hne_pt : ∀ t : I, r t • (p t).1 ≠ 0 := fun t =>
    smul_ne_zero (hr_pos t).ne' (ne_zero_of_mem_sphere one_ne_zero (p t))
  refine ⟨{
    toFun := fun t => ⟨⟨r t • (p t).1, hmem t⟩, hne_pt t⟩
    continuous_toFun := ((hr_cont.smul (continuous_subtype_val.comp p.continuous)).subtype_mk _).subtype_mk _
    source' := by
      apply Subtype.ext; apply Subtype.ext
      change r 0 • (p 0).1 = a.1.1
      rw [p.source]
      simp [r, ua, smul_smul, mul_inv_cancel₀ ha_pos.ne']
    target' := by
      apply Subtype.ext; apply Subtype.ext
      change r 1 • (p 1).1 = b.1.1
      rw [p.target]
      simp [r, ub, smul_smul, mul_inv_cancel₀ hb_pos.ne'] }⟩

def puncturedBallHomotopyEquivSphere (n : ℕ) : PuncturedBall n ≃ₕ Sphere n := by
  have hq_mem (x : PuncturedBall n) : ‖x.1.1‖⁻¹ • x.1.1 ∈ Sphere n := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.2)]
  let q : C(PuncturedBall n, Sphere n) :=
    ⟨fun x => ⟨‖x.1.1‖⁻¹ • x.1.1, hq_mem x⟩,
      (((continuous_subtype_val.comp continuous_subtype_val).norm.inv₀
        (fun x => norm_ne_zero_iff.mpr x.2)).smul
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk hq_mem⟩
  have hj_mem (u : Sphere n) : (1 / 2 : ℝ) • u.1 ∈ OpenBall n := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
      mem_sphere_zero_iff_norm.mp u.2, mul_one]
    norm_num
  have hj_ne (u : Sphere n) : (1 / 2 : ℝ) • u.1 ≠ 0 :=
    smul_ne_zero (by norm_num) (ne_zero_of_mem_sphere one_ne_zero u)
  let j : C(Sphere n, PuncturedBall n) :=
    ⟨fun u => ⟨⟨(1 / 2 : ℝ) • u.1, hj_mem u⟩, hj_ne u⟩, by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ hj_mem) hj_ne
      exact (continuous_const : Continuous fun _ : Sphere n => (1 / 2 : ℝ)).smul continuous_subtype_val⟩
  let c (z : I × PuncturedBall n) : ℝ :=
    (1 - (z.1 : ℝ)) * (2 * ‖z.2.1.1‖)⁻¹ + (z.1 : ℝ)
  have hc_pos (z : I × PuncturedBall n) : 0 < c z := by
    have hnorm : 0 < (2 * ‖z.2.1.1‖)⁻¹ :=
      inv_pos.mpr (mul_pos (by norm_num) (norm_pos_iff.mpr z.2.2))
    by_cases ht : (z.1 : ℝ) = 1
    · simp [c, ht]
    · have hdiff : 0 < 1 - (z.1 : ℝ) := sub_pos.mpr (lt_of_le_of_ne z.1.2.2 ht)
      exact add_pos_of_pos_of_nonneg (mul_pos hdiff hnorm) z.1.2.1
  have hc_lt (z : I × PuncturedBall n) : c z * ‖z.2.1.1‖ < 1 := by
    have hne0 : ‖z.2.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr z.2.2
    have hlt1 : ‖z.2.1.1‖ < 1 := mem_ball_zero_iff.mp z.2.1.2
    have heq : c z * ‖z.2.1.1‖ = (1 - (z.1 : ℝ)) * (1 / 2) + (z.1 : ℝ) * ‖z.2.1.1‖ := by
      simp only [c, add_mul, mul_assoc]
      have h1 : (2 * ‖z.2.1.1‖)⁻¹ * ‖z.2.1.1‖ = 1 / 2 := by field_simp
      rw [h1]
    rw [heq]
    have ht0 : 0 ≤ (z.1 : ℝ) := z.1.2.1
    have ht1 : 0 ≤ 1 - (z.1 : ℝ) := sub_nonneg.mpr z.1.2.2
    by_cases h0 : (z.1 : ℝ) = 0
    · simp [h0]; norm_num
    · have htpos : 0 < (z.1 : ℝ) := lt_of_le_of_ne ht0 (Ne.symm h0)
      nlinarith
  have hc_cont : Continuous c := by
    refine Continuous.add ?_ (continuous_subtype_val.comp continuous_fst)
    refine Continuous.mul (continuous_const.sub (continuous_subtype_val.comp continuous_fst)) ?_
    refine Continuous.inv₀ (continuous_const.mul ((continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_snd)).norm)) ?_
    intro z
    exact mul_ne_zero (by norm_num) (norm_ne_zero_iff.mpr z.2.2)
  have hH_mem (z : I × PuncturedBall n) : c z • z.2.1.1 ∈ OpenBall n := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (hc_pos z).le]
    exact hc_lt z
  have hH_ne (z : I × PuncturedBall n) : c z • z.2.1.1 ≠ 0 :=
    smul_ne_zero (hc_pos z).ne' z.2.2
  let H : ContinuousMap.Homotopy (j.comp q) (ContinuousMap.id (PuncturedBall n)) :=
    { toFun := fun z => ⟨⟨c z • z.2.1.1, hH_mem z⟩, hH_ne z⟩
      continuous_toFun :=
        ((hc_cont.smul (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk
          hH_mem).subtype_mk hH_ne
      map_zero_left := fun x => by
        apply Subtype.ext; apply Subtype.ext
        change ((1 - (0 : ℝ)) * (2 * ‖x.1.1‖)⁻¹ + (0 : ℝ)) • x.1.1 = (1 / 2 : ℝ) • (‖x.1.1‖⁻¹ • x.1.1)
        simp only [sub_zero, one_mul, add_zero, smul_smul]
        congr 1
        ring_nf
      map_one_left := fun x => by
        apply Subtype.ext; apply Subtype.ext
        change ((1 - (1 : ℝ)) * (2 * ‖x.1.1‖)⁻¹ + (1 : ℝ)) • x.1.1 = x.1.1
        simp }
  refine ⟨q, j, ⟨H⟩, ?_⟩
  have hqj : q.comp j = ContinuousMap.id (Sphere n) := by
    refine ContinuousMap.ext fun u => Subtype.ext ?_
    change (‖(1 / 2 : ℝ) • u.1‖⁻¹ • ((1 / 2 : ℝ) • u.1)) = u.1
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mem_sphere_zero_iff_norm.mp u.2,
      mul_one, smul_smul]
    norm_num
  rw [hqj]

-- ============================================================
-- One-step cell attachment
-- ============================================================

abbrev AttachIdx (X : Type) [TopologicalSpace X] :=
  Σ n : {n : ℕ // 3 ≤ n}, C(Sphere n.1, X)

abbrev AttachRaw (X : Type) [TopologicalSpace X] :=
  X ⊕ (Σ i : AttachIdx X, Disk i.1.1)

structure AttachCells (X : Type) [TopologicalSpace X] where
  val : X ⊕ (Σ i : AttachIdx X, OpenBall i.1.1)

def attachProj (X : Type) [TopologicalSpace X] : AttachRaw X → AttachCells X
  | Sum.inl x => ⟨Sum.inl x⟩
  | Sum.inr ⟨i, v⟩ =>
    if h : ‖v.1‖ < 1 then
      ⟨Sum.inr ⟨i, ⟨v.1, mem_ball_zero_iff.mpr h⟩⟩⟩
    else
      ⟨Sum.inl (i.2 ⟨v.1, mem_sphere_zero_iff_norm.mpr
        (le_antisymm (mem_closedBall_zero_iff.mp v.2) (not_lt.mp h))⟩)⟩

instance instTopologicalSpaceAttachCells (X : Type) [TopologicalSpace X] :
    TopologicalSpace (AttachCells X) :=
  TopologicalSpace.coinduced (attachProj X) inferInstance

lemma attachProj_surjective (X : Type) [TopologicalSpace X] :
    Function.Surjective (attachProj X) := by
  rintro ⟨x | ⟨i, v⟩⟩
  · exact ⟨Sum.inl x, rfl⟩
  · have hlt : ‖v.1‖ < 1 := mem_ball_zero_iff.mp v.2
    refine ⟨Sum.inr ⟨i, ⟨v.1, mem_closedBall_zero_iff.mpr hlt.le⟩⟩, ?_⟩
    simp [attachProj, hlt]

lemma isQuotientMap_attachProj (X : Type) [TopologicalSpace X] :
    IsQuotientMap (attachProj X) :=
  (isQuotientMap_iff _).mpr ⟨⟨rfl⟩, attachProj_surjective X⟩

lemma isOpen_attachCells_iff {X : Type} [TopologicalSpace X] (s : Set (AttachCells X)) :
    IsOpen s ↔
      IsOpen ((fun x : X => (⟨Sum.inl x⟩ : AttachCells X)) ⁻¹' s) ∧
      ∀ i : AttachIdx X,
        IsOpen ((fun v : Disk i.1.1 => attachProj X (Sum.inr ⟨i, v⟩)) ⁻¹' s) := by
  rw [← (isQuotientMap_attachProj X).isOpen_preimage, isOpen_sum_iff, isOpen_sigma_iff]
  rfl

lemma isClosed_attachCells_iff {X : Type} [TopologicalSpace X] (s : Set (AttachCells X)) :
    IsClosed s ↔
      IsClosed ((fun x : X => (⟨Sum.inl x⟩ : AttachCells X)) ⁻¹' s) ∧
      ∀ i : AttachIdx X,
        IsClosed ((fun v : Disk i.1.1 => attachProj X (Sum.inr ⟨i, v⟩)) ⁻¹' s) := by
  rw [← isOpen_compl_iff, isOpen_attachCells_iff]
  simp only [Set.preimage_compl, isOpen_compl_iff]

def attachIncl {X : Type} [TopologicalSpace X] : X → AttachCells X :=
  fun x => ⟨Sum.inl x⟩

lemma attachIncl_injective {X : Type} [TopologicalSpace X] :
    Function.Injective (attachIncl (X := X)) := by
  intro x y h
  exact Sum.inl_injective (congrArg AttachCells.val h)

lemma continuous_attachIncl {X : Type} [TopologicalSpace X] :
    Continuous (attachIncl (X := X)) :=
  (isQuotientMap_attachProj X).continuous.comp continuous_inl

def attachInclC (X : Type) [TopologicalSpace X] : C(X, AttachCells X) :=
  ⟨attachIncl, continuous_attachIncl⟩

lemma isClosed_sphere_preimage {X : Type} [TopologicalSpace X]
    (i : AttachIdx X) {F : Set X} (hF : IsClosed F) :
    IsClosed {v : Disk i.1.1 | ∃ (h : ¬ ‖v.1‖ < 1),
      i.2 ⟨v.1, mem_sphere_zero_iff_norm.mpr
        (le_antisymm (mem_closedBall_zero_iff.mp v.2) (not_lt.mp h))⟩ ∈ F} := by
  let emb : Sphere i.1.1 → Disk i.1.1 := fun u =>
    ⟨u.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp u.2).le⟩
  have hemb_closed : IsClosedMap emb := by
    intro K hK
    have hK_compact : IsCompact K := hK.isCompact
    exact (hK_compact.image (continuous_subtype_val.subtype_mk _)).isClosed
  have hpre_closed : IsClosed (i.2 ⁻¹' F) := hF.preimage i.2.continuous
  have hset : {v : Disk i.1.1 | ∃ (h : ¬ ‖v.1‖ < 1),
      i.2 ⟨v.1, mem_sphere_zero_iff_norm.mpr
        (le_antisymm (mem_closedBall_zero_iff.mp v.2) (not_lt.mp h))⟩ ∈ F} =
      emb '' (i.2 ⁻¹' F) := by
    ext v
    constructor
    · rintro ⟨h, hv⟩
      refine ⟨⟨v.1, mem_sphere_zero_iff_norm.mpr
        (le_antisymm (mem_closedBall_zero_iff.mp v.2) (not_lt.mp h))⟩, hv, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      have h1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      refine ⟨by linarith, ?_⟩
      simpa [emb] using hu
  rw [hset]
  exact hemb_closed _ hpre_closed

lemma isClosedMap_attachIncl {X : Type} [TopologicalSpace X] :
    IsClosedMap (attachIncl (X := X)) := by
  intro F hF
  rw [isClosed_attachCells_iff]
  refine ⟨?_, fun i => ?_⟩
  · have : (fun x : X => (⟨Sum.inl x⟩ : AttachCells X)) ⁻¹' (attachIncl '' F) = F := by
      ext x; simp [attachIncl]
    rw [this]; exact hF
  · have hpre : (fun v : Disk i.1.1 => attachProj X (Sum.inr ⟨i, v⟩)) ⁻¹' (attachIncl '' F) =
        {v : Disk i.1.1 | ∃ (h : ¬ ‖v.1‖ < 1),
          i.2 ⟨v.1, mem_sphere_zero_iff_norm.mpr
            (le_antisymm (mem_closedBall_zero_iff.mp v.2) (not_lt.mp h))⟩ ∈ F} := by
      ext v
      simp only [Set.mem_preimage, Set.mem_image, attachIncl, attachProj, Set.mem_ofPred_eq]
      by_cases h : ‖v.1‖ < 1
      · simp [h]
      · simp [h]
    rw [hpre]
    exact isClosed_sphere_preimage i hF

lemma isClosedEmbedding_attachIncl {X : Type} [TopologicalSpace X] :
    IsClosedEmbedding (attachIncl (X := X)) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap continuous_attachIncl
    attachIncl_injective isClosedMap_attachIncl

-- Open cover {U, V} of AttachCells X
def attachU (X : Type) [TopologicalSpace X] : Set (AttachCells X) :=
  {p | ∀ i : AttachIdx X, p ≠ ⟨Sum.inr ⟨i, ⟨0, Metric.mem_ball_self zero_lt_one⟩⟩⟩}

def attachV (X : Type) [TopologicalSpace X] : Set (AttachCells X) :=
  {p | ∃ i v, p = ⟨Sum.inr ⟨i, v⟩⟩}

lemma isOpen_attachU (X : Type) [TopologicalSpace X] : IsOpen (attachU X) := by
  rw [← isClosed_compl_iff, isClosed_attachCells_iff]
  refine ⟨?_, fun i => ?_⟩
  · have : (fun x : X => (⟨Sum.inl x⟩ : AttachCells X)) ⁻¹' (attachU X)ᶜ = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_compl_iff, attachU, Set.mem_ofPred_eq, not_forall,
        not_ne_iff, Set.mem_empty_iff_false, iff_false, not_exists]
      intro i h; cases h
    rw [this]; exact isClosed_empty
  · have : (fun v : Disk i.1.1 => attachProj X (Sum.inr ⟨i, v⟩)) ⁻¹' (attachU X)ᶜ =
        {⟨0, Metric.mem_closedBall_self zero_le_one⟩} := by
      ext v
      simp only [Set.mem_preimage, Set.mem_compl_iff, attachU, Set.mem_ofPred_eq, not_forall,
        not_ne_iff, Set.mem_singleton_iff]
      by_cases h : ‖v.1‖ < 1
      · simp only [attachProj, h, ↓reduceDIte, AttachCells.mk.injEq, Sum.inr.injEq,
          Sigma.mk.inj_iff, exists_eq_left', heq_eq_eq, Subtype.ext_iff]
      · simp only [attachProj, h, ↓reduceDIte, AttachCells.mk.injEq, reduceCtorEq, exists_false,
          false_iff]
        intro hv
        have : ‖v.1‖ = 0 := by rw [congrArg Subtype.val hv]; simp
        linarith
    rw [this]; exact isClosed_singleton

lemma isOpen_attachV (X : Type) [TopologicalSpace X] : IsOpen (attachV X) := by
  rw [isOpen_attachCells_iff]
  refine ⟨?_, fun i => ?_⟩
  · have : (fun x : X => (⟨Sum.inl x⟩ : AttachCells X)) ⁻¹' attachV X = ∅ := by
      ext x
      simp only [Set.mem_preimage, attachV, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_exists]
      intro i v h; cases h
    rw [this]; exact isOpen_empty
  · have : (fun v : Disk i.1.1 => attachProj X (Sum.inr ⟨i, v⟩)) ⁻¹' attachV X =
        {v : Disk i.1.1 | ‖v.1‖ < 1} := by
      ext v
      simp only [Set.mem_preimage, attachV, Set.mem_ofPred_eq]
      by_cases h : ‖v.1‖ < 1
      · simp [attachProj, h]
      · simp [attachProj, h]
    rw [this]
    exact isOpen_lt continuous_subtype_val.norm continuous_const

lemma attachU_union_attachV (X : Type) [TopologicalSpace X] :
    attachU X ∪ attachV X = Set.univ := by
  ext ⟨x | ⟨i, v⟩⟩
  · exact ⟨fun _ => trivial, fun _ => Or.inl (fun _ h => by cases h)⟩
  · exact ⟨fun _ => trivial, fun _ => Or.inr ⟨i, v, rfl⟩⟩

-- Homeomorphisms for V and U ∩ V
def attachVHomeomorph (X : Type) [TopologicalSpace X] :
    attachV X ≃ₜ (Σ i : AttachIdx X, OpenBall i.1.1) where
  toFun p :=
    match p with
    | ⟨⟨Sum.inr c⟩, _⟩ => c
    | ⟨⟨Sum.inl _⟩, hp⟩ => False.elim (by rcases hp with ⟨i, v, h⟩; cases h)
  invFun c := ⟨⟨Sum.inr c⟩, ⟨c.1, c.2, rfl⟩⟩
  left_inv p := by
    rcases p with ⟨⟨x | c⟩, hp⟩
    · exfalso; rcases hp with ⟨i, v, h⟩; cases h
    · rfl
  right_inv _ := rfl
  continuous_toFun := by
    rw [continuous_def]
    intro s hs
    rw [isOpen_sigma_iff] at hs
    let W : Set (AttachCells X) := {p | ∃ i v, p = ⟨Sum.inr ⟨i, v⟩⟩ ∧ (⟨i, v⟩ : Σ i : AttachIdx X, OpenBall i.1.1) ∈ s}
    have hW_open : IsOpen W := by
      rw [isOpen_attachCells_iff]
      refine ⟨?_, fun i => ?_⟩
      · have : (fun x : X => (⟨Sum.inl x⟩ : AttachCells X)) ⁻¹' W = ∅ := by
          ext x
          simp only [Set.mem_preimage, W, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_exists]
          intro i v h; cases h.1
        rw [this]; exact isOpen_empty
      · let si : Set (OpenBall i.1.1) :=
            (@Sigma.mk (AttachIdx X) (fun k => (OpenBall k.1.1 : Type)) i) ⁻¹' s
        have hopen_ball : IsOpen (Subtype.val '' si : Set (EuclideanSpace ℝ (Fin (i.1.1 + 1)))) :=
          Metric.isOpen_ball.isOpenMap_subtype_val si (hs i)
        have hpre : (fun v : Disk i.1.1 => attachProj X (Sum.inr ⟨i, v⟩)) ⁻¹' W =
            Subtype.val ⁻¹' (Subtype.val '' si) := by
          ext v
          simp only [Set.mem_preimage, W, Set.mem_ofPred_eq, Set.mem_image, si]
          by_cases h : ‖v.1‖ < 1
          · simp only [attachProj, h, ↓reduceDIte, AttachCells.mk.injEq, Sum.inr.injEq,
              Sigma.mk.inj_iff]
            constructor
            · rintro ⟨i', v', ⟨rfl, hv'⟩, hmem⟩
              have hv'' : v' = ⟨v.1, mem_ball_zero_iff.mpr h⟩ := (heq_iff_eq.mp hv').symm
              subst hv''
              exact ⟨⟨v.1, mem_ball_zero_iff.mpr h⟩, hmem, rfl⟩
            · rintro ⟨w, hw, hweq⟩
              refine ⟨i, w, ⟨rfl, heq_of_eq (Subtype.ext hweq.symm)⟩, hw⟩
          · simp only [attachProj, h, ↓reduceDIte, AttachCells.mk.injEq, reduceCtorEq, false_and,
              exists_false, false_iff, not_exists, not_and]
            intro w _ hweq
            have hlt : ‖w.1‖ < 1 := mem_ball_zero_iff.mp w.2
            exact h (hweq ▸ hlt)
        rw [hpre]
        exact hopen_ball.preimage continuous_subtype_val
    have hpre_eq : (fun p : attachV X =>
      match p with
      | ⟨⟨Sum.inr c⟩, _⟩ => c
      | ⟨⟨Sum.inl _⟩, hp⟩ => False.elim (by rcases hp with ⟨i, v, h⟩; cases h)) ⁻¹' s =
        Subtype.val ⁻¹' W := by
      ext ⟨⟨x | ⟨i, v⟩⟩, hp⟩
      · exfalso; rcases hp with ⟨i, v, h⟩; cases h
      · change (⟨i, v⟩ : Σ i : AttachIdx X, OpenBall i.1.1) ∈ s ↔
          ∃ i' v', (⟨Sum.inr ⟨i, v⟩⟩ : AttachCells X) = ⟨Sum.inr ⟨i', v'⟩⟩ ∧
            (⟨i', v'⟩ : Σ i : AttachIdx X, OpenBall i.1.1) ∈ s
        constructor
        · intro h; exact ⟨i, v, rfl, h⟩
        · rintro ⟨i', v', h, hmem⟩
          have heq : (⟨i, v⟩ : Σ i : AttachIdx X, OpenBall i.1.1) = ⟨i', v'⟩ :=
            Sum.inr_injective (congrArg AttachCells.val h)
          rwa [heq]
    rw [hpre_eq]
    exact hW_open.preimage continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    rw [continuous_sigma_iff]
    intro i
    let inclDisk : OpenBall i.1.1 → Disk i.1.1 := fun v =>
      ⟨v.1, Metric.ball_subset_closedBall v.2⟩
    have hfun : (fun v : OpenBall i.1.1 => (⟨Sum.inr ⟨i, v⟩⟩ : AttachCells X)) =
        fun v => attachProj X (Sum.inr ⟨i, inclDisk v⟩) := by
      funext v
      have hlt : ‖v.1‖ < 1 := mem_ball_zero_iff.mp v.2
      simp [attachProj, inclDisk, hlt]
    rw [hfun]
    exact (isQuotientMap_attachProj X).continuous.comp
      (continuous_inr.comp (continuous_sigmaMk.comp (continuous_subtype_val.subtype_mk _)))

def attachUVHomeomorph (X : Type) [TopologicalSpace X] :
    ((Subtype.val : attachV X → AttachCells X) ⁻¹' attachU X) ≃ₜ
      (Σ i : AttachIdx X, PuncturedBall i.1.1) := by
  let hV := attachVHomeomorph X
  have hiff : ∀ p : attachV X,
      p.1 ∈ attachU X ↔ (hV p).2.1 ≠ 0 := by
    rintro ⟨⟨x | ⟨i, v⟩⟩, hp⟩
    · exfalso; rcases hp with ⟨i, v, h⟩; cases h
    · change (∀ i', (⟨Sum.inr ⟨i, v⟩⟩ : AttachCells X) ≠
        ⟨Sum.inr ⟨i', ⟨0, Metric.mem_ball_self zero_lt_one⟩⟩⟩) ↔ v.1 ≠ 0
      constructor
      · intro h hv
        apply h i
        apply congrArg AttachCells.mk
        apply congrArg Sum.inr
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext hv))
      · intro hv i' h
        have h1 := Sum.inr_injective (congrArg AttachCells.val h)
        rcases Sigma.mk.inj_iff.mp h1 with ⟨rfl, hveq⟩
        exact hv (congrArg Subtype.val (heq_iff_eq.mp hveq))
  let e1 : ((Subtype.val : attachV X → AttachCells X) ⁻¹' attachU X) ≃ₜ
      {c : Σ i : AttachIdx X, OpenBall i.1.1 // c.2.1 ≠ 0} :=
    hV.subtype hiff
  let e2 : {c : Σ i : AttachIdx X, OpenBall i.1.1 // c.2.1 ≠ 0} ≃ₜ
      (Σ i : AttachIdx X, PuncturedBall i.1.1) :=
    { toFun := fun c => ⟨c.1.1, ⟨c.1.2, c.2⟩⟩
      invFun := fun c => ⟨⟨c.1, c.2.1⟩, c.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by
        rw [continuous_def]
        intro s hs
        rw [isOpen_sigma_iff] at hs
        have hopen : ∀ i : AttachIdx X, ∃ U : Set (OpenBall i.1.1), IsOpen U ∧
            (Subtype.val : PuncturedBall i.1.1 → OpenBall i.1.1) ⁻¹' U =
              (@Sigma.mk (AttachIdx X) (fun k => PuncturedBall k.1.1) i) ⁻¹' s :=
          fun i => isOpen_induced_iff.mp (hs i)
        choose U hU_open hU_eq using hopen
        let W : Set (Σ i : AttachIdx X, OpenBall i.1.1) := {c | c.2 ∈ U c.1}
        have hW_open : IsOpen W := by
          rw [isOpen_sigma_iff]
          intro i; exact hU_open i
        have hpre : (fun c : {c : Σ i : AttachIdx X, OpenBall i.1.1 // c.2.1 ≠ 0} =>
            (⟨c.1.1, ⟨c.1.2, c.2⟩⟩ : Σ i : AttachIdx X, PuncturedBall i.1.1)) ⁻¹' s =
            Subtype.val ⁻¹' W := by
          ext ⟨⟨i, v⟩, hv⟩
          have := Set.ext_iff.mp (hU_eq i) ⟨v, hv⟩
          simpa [W] using this.symm
        rw [hpre]
        exact hW_open.preimage continuous_subtype_val
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        rw [continuous_sigma_iff]
        intro i
        exact continuous_sigmaMk.comp continuous_subtype_val }
  exact e1.trans e2

-- Homeomorphism of preimage of attachU in AttachRaw
abbrev PuncturedDisk (n : ℕ) := {v : Disk n // v.1 ≠ 0}

lemma attachRawU_ne_zero {X : Type} [TopologicalSpace X] {i : AttachIdx X} {v : Disk i.1.1}
    (hr : Sum.inr ⟨i, v⟩ ∈ attachProj X ⁻¹' attachU X) : v.1 ≠ 0 := by
  intro h0
  have hlt : ‖v.1‖ < 1 := by simp [h0]
  apply hr i
  simp only [attachProj, hlt, ↓reduceDIte, AttachCells.mk.injEq, Sum.inr.injEq,
    Sigma.mk.inj_iff, true_and]
  exact heq_of_eq (Subtype.ext h0)

def attachRawUHomeomorph (X : Type) [TopologicalSpace X] :
    (attachProj X ⁻¹' attachU X) ≃ₜ (X ⊕ (Σ i : AttachIdx X, PuncturedDisk i.1.1)) where
  toFun r :=
    match r with
    | ⟨Sum.inl x, _⟩ => Sum.inl x
    | ⟨Sum.inr ⟨i, v⟩, hr⟩ => Sum.inr ⟨i, ⟨v, attachRawU_ne_zero hr⟩⟩
  invFun s :=
    match s with
    | Sum.inl x => ⟨Sum.inl x, fun i h => by cases h⟩
    | Sum.inr ⟨i, v⟩ => ⟨Sum.inr ⟨i, v.1⟩, fun i' h => by
        by_cases hlt : ‖v.1.1‖ < 1
        · simp only [attachProj, hlt, ↓reduceDIte, AttachCells.mk.injEq, Sum.inr.injEq,
            Sigma.mk.inj_iff] at h
          rcases h with ⟨rfl, hveq⟩
          exact v.2 (congrArg Subtype.val (heq_iff_eq.mp hveq))
        · simp only [attachProj, hlt, ↓reduceDIte, AttachCells.mk.injEq, reduceCtorEq] at h⟩
  left_inv r := by
    rcases r with ⟨x | ⟨i, v⟩, hr⟩ <;> rfl
  right_inv s := by
    rcases s with x | ⟨i, v⟩ <;> rfl
  continuous_toFun := by
    rw [continuous_def]
    intro s hs
    rw [isOpen_sum_iff, isOpen_sigma_iff] at hs
    have hopen : ∀ i : AttachIdx X, ∃ U : Set (Disk i.1.1), IsOpen U ∧
        (Subtype.val : PuncturedDisk i.1.1 → Disk i.1.1) ⁻¹' U =
          (@Sigma.mk (AttachIdx X) (fun k => PuncturedDisk k.1.1) i) ⁻¹' (Sum.inr ⁻¹' s) :=
      fun i => isOpen_induced_iff.mp (hs.2 i)
    choose U hU_open hU_eq using hopen
    let W : Set (AttachRaw X) := Sum.inl '' (Sum.inl ⁻¹' s) ∪ Sum.inr '' {c | c.2 ∈ U c.1}
    have hW_open : IsOpen W := by
      rw [isOpen_sum_iff]
      refine ⟨?_, ?_⟩
      · have : Sum.inl ⁻¹' W = Sum.inl ⁻¹' s := by ext x; simp [W]
        rw [this]; exact hs.1
      · have : Sum.inr ⁻¹' W = {c : Σ i : AttachIdx X, Disk i.1.1 | c.2 ∈ U c.1} := by
          ext c; simp [W]
        rw [this, isOpen_sigma_iff]
        intro i; exact hU_open i
    have hpre : (fun r : attachProj X ⁻¹' attachU X =>
      match r with
      | ⟨Sum.inl x, _⟩ => Sum.inl x
      | ⟨Sum.inr ⟨i, v⟩, hr⟩ => Sum.inr ⟨i, ⟨v, attachRawU_ne_zero hr⟩⟩) ⁻¹' s =
        Subtype.val ⁻¹' W := by
      ext ⟨x | ⟨i, v⟩, hr⟩
      · change Sum.inl x ∈ s ↔ Sum.inl x ∈ W
        simp only [W, Set.mem_union, Set.mem_image, Set.mem_preimage, Sum.inl.injEq,
          exists_eq_right, reduceCtorEq, and_false, exists_false, or_false]
      · change Sum.inr ⟨i, ⟨v, attachRawU_ne_zero hr⟩⟩ ∈ s ↔ Sum.inr ⟨i, v⟩ ∈ W
        have hmem := Set.ext_iff.mp (hU_eq i) ⟨v, attachRawU_ne_zero hr⟩
        simp only [Set.mem_preimage] at hmem
        simp only [W, Set.mem_union, Set.mem_image, reduceCtorEq, and_false, exists_false,
          false_or, Sum.inr.injEq, exists_eq_right, Set.mem_ofPred_eq]
        exact hmem.symm
    rw [hpre]
    exact hW_open.preimage continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_sum_dom.mpr ⟨continuous_inl, ?_⟩
    rw [continuous_sigma_iff]
    intro i
    exact continuous_inr.comp (continuous_sigmaMk.comp continuous_subtype_val)

-- Helper: continuity on I × (A ⊕ Σ i, B i)
lemma continuous_prod_sum_sigma {A Z : Type*} [TopologicalSpace A] [TopologicalSpace Z]
    {ι : Type*} {B : ι → Type*} [∀ i, TopologicalSpace (B i)]
    (f : I × (A ⊕ (Σ i : ι, B i)) → Z)
    (hA : Continuous (fun p : I × A => f (p.1, Sum.inl p.2)))
    (hB : ∀ i : ι, Continuous (fun p : I × B i => f (p.1, Sum.inr ⟨i, p.2⟩))) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, a | ⟨i, b⟩⟩
  · have hemb : IsOpenEmbedding
        (Prod.map (id : I → I) (Sum.inl : A → A ⊕ (Σ i : ι, B i))) :=
      IsOpenEmbedding.id.prodMap IsOpenEmbedding.inl
    exact (hemb.continuousAt_iff (x := (t, a))).mp hA.continuousAt
  · have hemb : IsOpenEmbedding
        (Prod.map (id : I → I)
          ((Sum.inr : (Σ j : ι, B j) → A ⊕ (Σ j : ι, B j)) ∘
            (Sigma.mk i : B i → Σ j : ι, B j))) :=
      IsOpenEmbedding.id.prodMap (IsOpenEmbedding.inr.comp IsOpenEmbedding.sigmaMk)
    exact (hemb.continuousAt_iff (x := (t, b))).mp (hB i).continuousAt

-- Radial strong deformation retraction of attachU X onto X
def attachInclU (X : Type) [TopologicalSpace X] : C(X, attachU X) :=
  ⟨fun x => ⟨⟨Sum.inl x⟩, fun i h => by cases h⟩,
    continuous_attachIncl.subtype_mk _⟩

lemma attachU_ball_ne_zero {X : Type} [TopologicalSpace X] {i : AttachIdx X} {v : OpenBall i.1.1}
    (hp : (⟨Sum.inr ⟨i, v⟩⟩ : AttachCells X) ∈ attachU X) : v.1 ≠ 0 := by
  intro h0
  apply hp i
  apply congrArg AttachCells.mk
  apply congrArg Sum.inr
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext h0))

def attachRetractFun (X : Type) [TopologicalSpace X] : attachU X → X
  | ⟨⟨Sum.inl x⟩, _⟩ => x
  | ⟨⟨Sum.inr ⟨i, v⟩⟩, hp⟩ =>
    have hv : v.1 ≠ 0 := attachU_ball_ne_zero hp
    i.2 ⟨‖v.1‖⁻¹ • v.1, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩

lemma continuous_attachRetractFun (X : Type) [TopologicalSpace X] :
    Continuous (attachRetractFun X) := by
  have hq := (isQuotientMap_attachProj X).restrictPreimage_isOpen (isOpen_attachU X)
  rw [hq.continuous_iff]
  let e := attachRawUHomeomorph X
  suffices Continuous ((attachRetractFun X ∘ (attachU X).restrictPreimage (attachProj X)) ∘ e.symm) by
    have hfun : (attachRetractFun X ∘ (attachU X).restrictPreimage (attachProj X)) =
        ((attachRetractFun X ∘ (attachU X).restrictPreimage (attachProj X)) ∘ e.symm) ∘ e := by
      funext r; simp
    rw [hfun]
    exact this.comp e.continuous
  refine continuous_sum_dom.mpr ⟨continuous_id, ?_⟩
  rw [continuous_sigma_iff]
  intro i
  have hfun : (fun v : PuncturedDisk i.1.1 =>
      (((attachRetractFun X ∘ (attachU X).restrictPreimage (attachProj X)) ∘ e.symm) ∘ Sum.inr) ⟨i, v⟩) =
      fun v => i.2 ⟨‖v.1.1‖⁻¹ • v.1.1, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr v.2)]⟩ := by
    funext v
    change attachRetractFun X ⟨attachProj X (Sum.inr ⟨i, v.1⟩), _⟩ = _
    by_cases hlt : ‖v.1.1‖ < 1
    · simp [attachProj, hlt, attachRetractFun]
    · have h1 : ‖v.1.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp v.1.2) (not_lt.mp hlt)
      simp only [attachProj, hlt, ↓reduceDIte, attachRetractFun]
      congr 1
      apply Subtype.ext
      simp [h1]
  rw [hfun]
  exact i.2.continuous.comp
    ((((continuous_subtype_val.comp continuous_subtype_val).norm.inv₀
      (fun v => norm_ne_zero_iff.mpr v.2)).smul
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)

def attachRetract (X : Type) [TopologicalSpace X] : C(attachU X, X) :=
  ⟨attachRetractFun X, continuous_attachRetractFun X⟩

lemma attachRetract_comp_inclU (X : Type) [TopologicalSpace X] :
    (attachRetract X).comp (attachInclU X) = ContinuousMap.id X := by
  ext x; rfl

def attachDeformVec {n : ℕ} (t : I) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  ((1 - (t : ℝ)) + (t : ℝ) * ‖v‖⁻¹) • v

lemma attachDeformVec_norm {n : ℕ} (t : I) {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ≠ 0) :
    ‖attachDeformVec t v‖ = (1 - (t : ℝ)) * ‖v‖ + (t : ℝ) := by
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hc : 0 ≤ (1 - (t : ℝ)) + (t : ℝ) * ‖v‖⁻¹ :=
    add_nonneg (sub_nonneg.mpr t.2.2) (mul_nonneg t.2.1 (inv_nonneg.mpr hpos.le))
  rw [attachDeformVec, norm_smul, Real.norm_of_nonneg hc, add_mul, mul_assoc,
    inv_mul_cancel₀ hpos.ne', mul_one]

lemma attachDeformVec_mem_disk {n : ℕ} (t : I) {v : Disk n} (hv : v.1 ≠ 0) :
    attachDeformVec t v.1 ∈ Disk n := by
  rw [mem_closedBall_zero_iff, attachDeformVec_norm t hv]
  have hle : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
  have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  nlinarith

lemma attachDeformVec_ne_zero {n : ℕ} (t : I) {v : Disk n} (hv : v.1 ≠ 0) :
    attachDeformVec t v.1 ≠ 0 := by
  rw [← norm_pos_iff, attachDeformVec_norm t hv]
  have hpos : 0 < ‖v.1‖ := norm_pos_iff.mpr hv
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  by_cases h0 : (t : ℝ) = 0
  · simp [h0, hpos]
  · linarith [mul_nonneg ht1 hpos.le, lt_of_le_of_ne ht0 (Ne.symm h0)]

def attachDeformFun (X : Type) [TopologicalSpace X] : I × attachU X → attachU X
  | (_, ⟨⟨Sum.inl x⟩, hp⟩) => ⟨⟨Sum.inl x⟩, hp⟩
  | (t, ⟨⟨Sum.inr ⟨i, v⟩⟩, hp⟩) =>
    have hv : v.1 ≠ 0 := attachU_ball_ne_zero hp
    have hmem : attachDeformVec t v.1 ∈ Disk i.1.1 :=
      attachDeformVec_mem_disk t (v := ⟨v.1, Metric.ball_subset_closedBall v.2⟩) hv
    ⟨attachProj X (Sum.inr ⟨i, ⟨attachDeformVec t v.1, hmem⟩⟩), fun i' h => by
      have hne := attachDeformVec_ne_zero t (v := ⟨v.1, Metric.ball_subset_closedBall v.2⟩) hv
      by_cases hlt : ‖attachDeformVec t v.1‖ < 1
      · simp only [attachProj, hlt, ↓reduceDIte, AttachCells.mk.injEq, Sum.inr.injEq,
          Sigma.mk.inj_iff] at h
        rcases h with ⟨rfl, hveq⟩
        exact hne (congrArg Subtype.val (heq_iff_eq.mp hveq))
      · simp only [attachProj, hlt, ↓reduceDIte, AttachCells.mk.injEq, reduceCtorEq] at h⟩

def attachDeformRaw (X : Type) [TopologicalSpace X] :
    I × (X ⊕ (Σ i : AttachIdx X, PuncturedDisk i.1.1)) → AttachCells X
  | (_, Sum.inl x) => attachIncl x
  | (t, Sum.inr ⟨i, v⟩) =>
    attachProj X (Sum.inr ⟨i, ⟨attachDeformVec t v.1.1, attachDeformVec_mem_disk t v.2⟩⟩)

lemma continuous_attachDeformRaw (X : Type) [TopologicalSpace X] :
    Continuous (attachDeformRaw X) := by
  refine continuous_prod_sum_sigma (attachDeformRaw X) ?_ ?_
  · exact continuous_attachIncl.comp continuous_snd
  · intro i
    refine (isQuotientMap_attachProj X).continuous.comp (continuous_inr.comp (continuous_sigmaMk.comp ?_))
    refine Continuous.subtype_mk ?_ _
    unfold attachDeformVec
    have hv1 : Continuous (fun p : I × PuncturedDisk i.1.1 => p.2.1) :=
      continuous_subtype_val.comp continuous_snd
    have hv : Continuous (fun p : I × PuncturedDisk i.1.1 => p.2.1.1) :=
      continuous_subtype_val.comp hv1
    have ht : Continuous (fun p : I × PuncturedDisk i.1.1 => (p.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    exact (((continuous_const : Continuous (fun _ : I × PuncturedDisk i.1.1 => (1 : ℝ))).sub ht).add
      (ht.mul (hv.norm.inv₀ (fun p => norm_ne_zero_iff.mpr p.2.2)))).smul hv

lemma attachDeformFun_val_inr {X : Type} [TopologicalSpace X] (t : I) (i : AttachIdx X)
    (v : OpenBall i.1.1) (hp : (⟨Sum.inr ⟨i, v⟩⟩ : AttachCells X) ∈ attachU X) :
    (attachDeformFun X (t, ⟨⟨Sum.inr ⟨i, v⟩⟩, hp⟩)).1 =
      attachProj X (Sum.inr ⟨i, ⟨attachDeformVec t v.1,
        attachDeformVec_mem_disk t (v := ⟨v.1, Metric.ball_subset_closedBall v.2⟩)
          (attachU_ball_ne_zero hp)⟩⟩) := rfl

lemma continuous_attachDeformFun (X : Type) [TopologicalSpace X] :
    Continuous (attachDeformFun X) := by
  have hq := (isQuotientMap_attachProj X).restrictPreimage_isOpen (isOpen_attachU X)
  apply hq.continuous_lift_prod_right
  apply continuous_induced_rng.mpr
  have hcomp : (fun p : I × (attachProj X ⁻¹' attachU X) =>
      (attachDeformFun X (p.1, (attachU X).restrictPreimage (attachProj X) p.2)).1) =
      fun p => attachDeformRaw X (p.1, attachRawUHomeomorph X p.2) := by
    funext ⟨t, r⟩
    rcases r with ⟨x | ⟨i, v⟩, hr⟩
    · rfl
    · change (attachDeformFun X (t, ⟨attachProj X (Sum.inr ⟨i, v⟩), hr⟩)).1 =
        attachProj X (Sum.inr ⟨i, ⟨attachDeformVec t v.1, attachDeformVec_mem_disk t (attachRawU_ne_zero hr)⟩⟩)
      by_cases hlt : ‖v.1‖ < 1
      · have hproj : attachProj X (Sum.inr ⟨i, v⟩) =
            ⟨Sum.inr ⟨i, ⟨v.1, mem_ball_zero_iff.mpr hlt⟩⟩⟩ := by simp [attachProj, hlt]
        have hp : (⟨Sum.inr ⟨i, ⟨v.1, mem_ball_zero_iff.mpr hlt⟩⟩⟩ : AttachCells X) ∈ attachU X :=
          hproj ▸ hr
        have hsub : (⟨attachProj X (Sum.inr ⟨i, v⟩), hr⟩ : attachU X) =
            ⟨⟨Sum.inr ⟨i, ⟨v.1, mem_ball_zero_iff.mpr hlt⟩⟩⟩, hp⟩ := Subtype.ext hproj
        have hval := congrArg (fun u : attachU X => (attachDeformFun X (t, u)).1) hsub
        exact hval.trans rfl
      · have h1 : ‖v.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp v.2) (not_lt.mp hlt)
        have hvec : attachDeformVec t v.1 = v.1 := by simp [attachDeformVec, h1]
        have hproj : attachProj X (Sum.inr ⟨i, v⟩) =
            ⟨Sum.inl (i.2 ⟨v.1, mem_sphere_zero_iff_norm.mpr h1⟩)⟩ := by simp [attachProj, hlt]
        have hp : (⟨Sum.inl (i.2 ⟨v.1, mem_sphere_zero_iff_norm.mpr h1⟩)⟩ : AttachCells X) ∈ attachU X :=
          hproj ▸ hr
        have hsub : (⟨attachProj X (Sum.inr ⟨i, v⟩), hr⟩ : attachU X) =
            ⟨⟨Sum.inl (i.2 ⟨v.1, mem_sphere_zero_iff_norm.mpr h1⟩)⟩, hp⟩ := Subtype.ext hproj
        have hval := congrArg (fun u : attachU X => (attachDeformFun X (t, u)).1) hsub
        have hproj2 : attachProj X (Sum.inr ⟨i, ⟨attachDeformVec t v.1,
            attachDeformVec_mem_disk t (attachRawU_ne_zero hr)⟩⟩) =
            ⟨Sum.inl (i.2 ⟨v.1, mem_sphere_zero_iff_norm.mpr h1⟩)⟩ := by
          have hnorm : ¬ ‖attachDeformVec t v.1‖ < 1 := by rw [hvec]; exact hlt
          simp only [attachProj, hnorm, ↓reduceDIte]
          exact congrArg (fun z => (⟨Sum.inl z⟩ : AttachCells X)) (congrArg i.2 (Subtype.ext hvec))
        exact hval.trans hproj2.symm
  exact ((continuous_attachDeformRaw X).comp
    (continuous_fst.prodMk ((attachRawUHomeomorph X).continuous.comp continuous_snd))).congr
    (fun p => (congrFun hcomp p).symm)

def attachDeform (X : Type) [TopologicalSpace X] :
    ContinuousMap.Homotopy (ContinuousMap.id (attachU X)) ((attachInclU X).comp (attachRetract X)) where
  toFun := attachDeformFun X
  continuous_toFun := continuous_attachDeformFun X
  map_zero_left p := by
    rcases p with ⟨⟨x | ⟨i, v⟩⟩, hp⟩
    · rfl
    · apply Subtype.ext
      change attachProj X (Sum.inr ⟨i, ⟨attachDeformVec 0 v.1, _⟩⟩) = ⟨Sum.inr ⟨i, v⟩⟩
      have hvec : attachDeformVec 0 v.1 = v.1 := by simp [attachDeformVec]
      have hlt : ‖v.1‖ < 1 := mem_ball_zero_iff.mp v.2
      simp [attachProj, hvec, hlt]
  map_one_left p := by
    rcases p with ⟨⟨x | ⟨i, v⟩⟩, hp⟩
    · rfl
    · apply Subtype.ext
      change attachProj X (Sum.inr ⟨i, ⟨attachDeformVec 1 v.1, _⟩⟩) =
        ⟨Sum.inl (attachRetractFun X ⟨⟨Sum.inr ⟨i, v⟩⟩, hp⟩)⟩
      have hv : v.1 ≠ 0 := attachU_ball_ne_zero hp
      have hvec : attachDeformVec 1 v.1 = ‖v.1‖⁻¹ • v.1 := by simp [attachDeformVec]
      have hnorm : ‖attachDeformVec 1 v.1‖ = 1 := by
        rw [attachDeformVec_norm 1 hv]; simp
      have hnlt : ¬ ‖attachDeformVec 1 v.1‖ < 1 := by linarith
      simp only [attachProj, hnlt, ↓reduceDIte, attachRetractFun]
      exact congrArg (fun x => (⟨Sum.inl x⟩ : AttachCells X)) (congrArg i.2 (Subtype.ext hvec))

def attachUHomotopyEquiv (X : Type) [TopologicalSpace X] : X ≃ₕ attachU X where
  toFun := attachInclU X
  invFun := attachRetract X
  left_inv := ⟨ContinuousMap.Homotopy.refl _⟩
  right_inv := ⟨(attachDeform X).symm⟩

-- Sphere null-homotopy in AttachCells X
lemma attachCells_sphere_nullhomotopic {X : Type} [TopologicalSpace X]
    {n : ℕ} (hn : 3 ≤ n) (g : C(Sphere n, X)) :
    ∃ k : AttachCells X, ((attachInclC X).comp g).Homotopic (.const _ k) := by
  let idx : AttachIdx X := ⟨⟨n, hn⟩, g⟩
  let center : AttachCells X := ⟨Sum.inr ⟨idx, ⟨0, Metric.mem_ball_self zero_lt_one⟩⟩⟩
  refine ⟨center, ⟨{
    toFun := fun p => attachProj X (Sum.inr ⟨idx, ⟨(1 - (p.1 : ℝ)) • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr p.1.2.2), mem_sphere_zero_iff_norm.mp p.2.2, mul_one]
      linarith [p.1.2.1]⟩⟩)
    continuous_toFun := by
      refine (isQuotientMap_attachProj X).continuous.comp
        (continuous_inr.comp (continuous_sigmaMk.comp ?_))
      refine Continuous.subtype_mk ?_ _
      exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp continuous_snd)
    map_zero_left := fun u => by
      have hnlt : ¬ ‖((1 - ((0 : I) : ℝ)) • u.1)‖ < 1 := by
        simp [mem_sphere_zero_iff_norm.mp u.2]
      simp only [attachProj, hnlt, ↓reduceDIte, ContinuousMap.comp_apply, attachInclC,
        ContinuousMap.coe_mk, attachIncl]
      exact congrArg (fun x => (⟨Sum.inl x⟩ : AttachCells X)) (congrArg g (Subtype.ext (by simp)))
    map_one_left := fun u => by
      have h0 : (1 - ((1 : I) : ℝ)) • u.1 = 0 := by simp
      have hlt : ‖(1 - ((1 : I) : ℝ)) • u.1‖ < 1 := by simp
      simp only [attachProj, hlt, ↓reduceDIte, ContinuousMap.const_apply, center,
        AttachCells.mk.injEq, Sum.inr.injEq, Sigma.mk.inj_iff, true_and]
      exact heq_of_eq (Subtype.ext h0) }⟩⟩

-- ============================================================
-- SimplyConnectedSpace preservation under AttachCells
-- ============================================================

lemma pathConnectedSpace_attachCells (X : Type) [TopologicalSpace X] [PathConnectedSpace X] :
    PathConnectedSpace (AttachCells X) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have hjoin : ∀ p : AttachCells X, Joined (attachIncl x₀) p := by
    rintro ⟨x | ⟨i, v⟩⟩
    · obtain ⟨γ⟩ := PathConnectedSpace.joined x₀ x
      exact ⟨γ.map continuous_attachIncl⟩
    · have : PathConnectedSpace (Sphere i.1.1) := by
        have h3 : 3 ≤ i.1.1 := i.1.2
        obtain ⟨k, hk⟩ : ∃ k, i.1.1 = k + 1 := ⟨i.1.1 - 1, by omega⟩
        rw [hk]; exact sphere_pathConnected k
      obtain ⟨u⟩ := (inferInstance : Nonempty (Sphere i.1.1))
      obtain ⟨γ₁⟩ := PathConnectedSpace.joined x₀ (i.2 u)
      let γ₁' : Path (attachIncl x₀) (attachIncl (i.2 u)) := γ₁.map continuous_attachIncl
      let seg : Path (attachIncl (i.2 u)) ⟨Sum.inr ⟨i, v⟩⟩ :=
        { toFun := fun t => attachProj X (Sum.inr ⟨i, ⟨(1 - (t : ℝ)) • u.1 + (t : ℝ) • v.1, by
            have hu : u.1 ∈ Disk i.1.1 :=
              mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp u.2).le
            have hv : v.1 ∈ Disk i.1.1 := Metric.ball_subset_closedBall v.2
            exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin (i.1.1 + 1))) 1) hu hv
              (sub_nonneg.mpr t.2.2) t.2.1 (by ring)⟩⟩)
          continuous_toFun := by
            refine (isQuotientMap_attachProj X).continuous.comp
              (continuous_inr.comp (continuous_sigmaMk.comp ?_))
            refine Continuous.subtype_mk ?_ _
            exact ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
              (continuous_subtype_val.smul continuous_const)
          source' := by
            have h1 : (1 - ((0 : I) : ℝ)) • u.1 + ((0 : I) : ℝ) • v.1 = u.1 := by simp
            have hnlt : ¬ ‖(1 - ((0 : I) : ℝ)) • u.1 + ((0 : I) : ℝ) • v.1‖ < 1 := by
              rw [h1, mem_sphere_zero_iff_norm.mp u.2]; linarith
            simp only [attachProj, hnlt, ↓reduceDIte, attachIncl]
            exact congrArg (fun x => (⟨Sum.inl x⟩ : AttachCells X)) (congrArg i.2 (Subtype.ext h1))
          target' := by
            have h1 : (1 - ((1 : I) : ℝ)) • u.1 + ((1 : I) : ℝ) • v.1 = v.1 := by simp
            have hlt : ‖(1 - ((1 : I) : ℝ)) • u.1 + ((1 : I) : ℝ) • v.1‖ < 1 := by
              rw [h1]; exact mem_ball_zero_iff.mp v.2
            simp only [attachProj, hlt, ↓reduceDIte, AttachCells.mk.injEq, Sum.inr.injEq,
              Sigma.mk.inj_iff, true_and]
            exact heq_of_eq (Subtype.ext h1) }
      exact ⟨γ₁'.trans seg⟩
  exact ⟨⟨attachIncl x₀⟩, fun p q => (hjoin p).symm.trans (hjoin q)⟩

def pathSeg {Y : Type} [TopologicalSpace Y] {x y : Y} (γ : Path x y) (a b : I) (_hab : a ≤ b) :
    Path (γ a) (γ b) where
  toFun s := γ ⟨(1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (b : ℝ), by
    constructor
    · nlinarith [s.2.1, s.2.2, a.2.1, b.2.1]
    · nlinarith [s.2.1, s.2.2, a.2.2, b.2.2]⟩
  continuous_toFun := γ.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
  source' := by congr; simp
  target' := by congr; simp

lemma pathSeg_trans_homotopic {Y : Type} [TopologicalSpace Y] {x y : Y} (γ : Path x y)
    {a b c : I} (hab : a ≤ b) (hbc : b ≤ c) :
    Path.Homotopic ((pathSeg γ a b hab).trans (pathSeg γ b c hbc))
      (pathSeg γ a c (hab.trans hbc)) := by
  have hmem_ab : ∀ s : I, (1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (b : ℝ) ∈ I := fun s =>
    ⟨by nlinarith [s.2.1, s.2.2, a.2.1, b.2.1], by nlinarith [s.2.1, s.2.2, a.2.2, b.2.2]⟩
  have hmem_bc : ∀ s : I, (1 - (s : ℝ)) * (b : ℝ) + (s : ℝ) * (c : ℝ) ∈ I := fun s =>
    ⟨by nlinarith [s.2.1, s.2.2, b.2.1, c.2.1], by nlinarith [s.2.1, s.2.2, b.2.2, c.2.2]⟩
  have hmem_ac : ∀ s : I, (1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (c : ℝ) ∈ I := fun s =>
    ⟨by nlinarith [s.2.1, s.2.2, a.2.1, c.2.1], by nlinarith [s.2.1, s.2.2, a.2.2, c.2.2]⟩
  let hq₁ : Path a b := {
    toFun := fun s => ⟨(1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (b : ℝ), hmem_ab s⟩
    continuous_toFun := Continuous.subtype_mk (by fun_prop) hmem_ab
    source' := by apply Subtype.ext; simp
    target' := by apply Subtype.ext; simp }
  let hq₂ : Path b c := {
    toFun := fun s => ⟨(1 - (s : ℝ)) * (b : ℝ) + (s : ℝ) * (c : ℝ), hmem_bc s⟩
    continuous_toFun := Continuous.subtype_mk (by fun_prop) hmem_bc
    source' := by apply Subtype.ext; simp
    target' := by apply Subtype.ext; simp }
  let q₁ : Path a c := hq₁.trans hq₂
  let q₂ : Path a c := {
    toFun := fun s => ⟨(1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (c : ℝ), hmem_ac s⟩
    continuous_toFun := Continuous.subtype_mk (by fun_prop) hmem_ac
    source' := by apply Subtype.ext; simp
    target' := by apply Subtype.ext; simp }
  have : ContractibleSpace I := unitInterval_contractible
  have hI : Path.Homotopic q₁ q₂ := SimplyConnectedSpace.paths_homotopic q₁ q₂
  have hmap := hI.map γ.toContinuousMap
  have h1 : q₁.map γ.continuous = (pathSeg γ a b hab).trans (pathSeg γ b c hbc) := by
    ext s
    simp only [Path.map_coe, Function.comp_apply, Path.trans_apply, q₁, hq₁, hq₂, pathSeg,
      Path.coe_mk_mk]
    split_ifs <;> rfl
  have h2 : q₂.map γ.continuous = pathSeg γ a c (hab.trans hbc) := by
    ext s; rfl
  rwa [h1, h2] at hmap

lemma pathSeg_zero_one {Y : Type} [TopologicalSpace Y] {x y : Y} (γ : Path x y) :
    Path.Homotopic (pathSeg γ 0 1 zero_le_one) (γ.cast γ.source γ.target) := by
  have heq : pathSeg γ 0 1 zero_le_one = γ.cast γ.source γ.target := by
    ext s
    simp only [pathSeg, Path.coe_mk_mk, Path.cast_coe]
    congr; simp
  rw [heq]

lemma pathHomotopic_cast {Y : Type} [TopologicalSpace Y] {x y x' y' : Y}
    {p q : Path x y} (h : p.Homotopic q) (hx : x' = x) (hy : y' = y) :
    (p.cast hx hy).Homotopic (q.cast hx hy) := by
  subst hx; subst hy; exact h

lemma simplyConnectedSpace_attachCells (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X] :
    SimplyConnectedSpace (AttachCells X) := by
  have : PathConnectedSpace (AttachCells X) := pathConnectedSpace_attachCells X
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨inferInstance, fun p γ => ?_⟩
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨α⟩ := PathConnectedSpace.joined (attachIncl x₀) p
  suffices h0 : ∀ η : Path (attachIncl x₀) (attachIncl x₀), Path.Homotopic η (Path.refl (attachIncl x₀)) by
    have hconj := h0 ((α.trans γ).trans α.symm)
    rw [← Path.Homotopic.Quotient.eq] at hconj ⊢
    let qα : Path.Homotopic.Quotient (attachIncl x₀) p := Path.Homotopic.Quotient.mk α
    let qγ : Path.Homotopic.Quotient p p := Path.Homotopic.Quotient.mk γ
    have hconj' : (qα.trans qγ).trans qα.symm = Path.Homotopic.Quotient.refl (attachIncl x₀) := hconj
    have hmul := congrArg (fun q => qα.symm.trans (q.trans qα)) hconj'
    rw [Path.Homotopic.Quotient.trans_assoc (qα.trans qγ) qα.symm qα,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl,
      ← Path.Homotopic.Quotient.trans_assoc qα.symm qα qγ,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
      Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.symm_trans] at hmul
    exact hmul
  intro η
  let cov : Bool → Set I := fun b => if b then η ⁻¹' attachU X else η ⁻¹' attachV X
  have hcov_open : ∀ b, IsOpen (cov b) := fun b => by
    cases b
    · exact (isOpen_attachV X).preimage η.continuous
    · exact (isOpen_attachU X).preimage η.continuous
  have hcov_univ : Set.univ ⊆ ⋃ b, cov b := by
    intro s _
    have hs : η s ∈ attachU X ∪ attachV X := by rw [attachU_union_attachV]; trivial
    rcases hs with hU | hV
    · exact Set.mem_iUnion.mpr ⟨true, hU⟩
    · exact Set.mem_iUnion.mpr ⟨false, hV⟩
  obtain ⟨t, ht0, htmono, ⟨m, htm⟩, htsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hcov_open hcov_univ
  have h0U : η (t 0) ∈ attachU X := by
    rw [ht0, η.source]; intro i h; cases h
  have hmU : η (t m) ∈ attachU X := by
    rw [htm m le_rfl, η.target]; intro i h; cases h
  have hstep : ∀ k ≤ m, η (t k) ∈ attachU X →
      ∃ q : Path (η (t 0)) (η (t k)), (∀ s, q s ∈ attachU X) ∧
        Path.Homotopic (pathSeg η (t 0) (t k) (htmono (Nat.zero_le k))) q := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hkm hkU
      by_cases hk0 : k = 0
      · subst hk0
        refine ⟨Path.refl (η (t 0)), fun _ => h0U, ?_⟩
        have : pathSeg η (t 0) (t 0) le_rfl = Path.refl (η (t 0)) := by
          ext s; simp only [pathSeg, Path.coe_mk_mk, Path.refl_apply]; congr; ring
        rw [this]
      · classical
        let S : Finset ℕ := (Finset.range k).filter (fun j => η (t j) ∈ attachU X)
        have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.pos_of_ne_zero hk0), h0U⟩⟩
        let j := S.max' hSne
        have hjS : j ∈ S := Finset.max'_mem S hSne
        have hjk : j < k := Finset.mem_range.mp (Finset.mem_filter.mp hjS).1
        have hjU : η (t j) ∈ attachU X := (Finset.mem_filter.mp hjS).2
        have hjmax : ∀ r, j < r → r < k → η (t r) ∉ attachU X := by
          intro r hjr hrk hrU
          have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrk, hrU⟩
          exact not_le.mpr hjr (Finset.le_max' S r hrS)
        obtain ⟨q_prev, hq_prevU, hq_prevH⟩ := ih j hjk (le_trans hjk.le hkm) hjU
        have hseg_U : ∃ seg' : Path (η (t j)) (η (t k)), (∀ s, seg' s ∈ attachU X) ∧
            Path.Homotopic (pathSeg η (t j) (t k) (htmono hjk.le)) seg' := by
          by_cases hcase : k = j + 1 ∧ Icc (t j) (t k) ⊆ η ⁻¹' attachU X
          · refine ⟨pathSeg η (t j) (t k) (htmono hjk.le), fun s => ?_, Path.Homotopic.refl _⟩
            apply hcase.2
            change (⟨(1 - (s : ℝ)) * (t j : ℝ) + (s : ℝ) * (t k : ℝ), _⟩ : I) ∈ Icc (t j) (t k)
            constructor
            · change (t j : ℝ) ≤ (1 - (s : ℝ)) * (t j : ℝ) + (s : ℝ) * (t k : ℝ)
              have hle : (t j : ℝ) ≤ (t k : ℝ) := htmono hjk.le
              nlinarith [s.2.1, s.2.2]
            · change (1 - (s : ℝ)) * (t j : ℝ) + (s : ℝ) * (t k : ℝ) ≤ (t k : ℝ)
              have hle : (t j : ℝ) ≤ (t k : ℝ) := htmono hjk.le
              nlinarith [s.2.1, s.2.2]
          · have hV_all : Icc (t j) (t k) ⊆ η ⁻¹' attachV X := by
              intro s hs
              have hex_r : ∃ r, j ≤ r ∧ r < k ∧ s ∈ Icc (t r) (t (r + 1)) := by
                have hA : ∃ r, j < r ∧ r ≤ k ∧ s ≤ t r := ⟨k, hjk, le_rfl, hs.2⟩
                let r1 := Nat.find hA
                have hr1 : j < r1 ∧ r1 ≤ k ∧ s ≤ t r1 := Nat.find_spec hA
                refine ⟨r1 - 1, by omega, by omega, ?_, ?_⟩
                · by_cases hprev : r1 - 1 = j
                  · rw [hprev]; exact hs.1
                  · have hnot := Nat.find_min hA (show r1 - 1 < r1 by omega)
                    push Not at hnot
                    exact le_of_lt (hnot (by omega) (by omega))
                · rw [Nat.sub_add_cancel (by omega)]; exact hr1.2.2
              obtain ⟨r, hjr, hrk, hsr⟩ := hex_r
              obtain ⟨b, hb⟩ := htsub r
              cases b
              · exact hb hsr
              · exfalso
                by_cases hrj : r = j
                · rw [hrj] at hb
                  by_cases hk1 : k = j + 1
                  · rw [← hk1] at hb; exact hcase ⟨hk1, hb⟩
                  · exact hjmax (j + 1) (by omega) (by omega) (hb ⟨htmono (Nat.le_succ j), le_rfl⟩)
                · exact hjmax r (by omega) hrk (hb ⟨le_rfl, htmono (Nat.le_succ r)⟩)
            let gSeg := pathSeg η (t j) (t k) (htmono hjk.le)
            have hgSegV : ∀ s : I, gSeg s ∈ attachV X := fun s => by
              apply hV_all
              constructor
              · change (t j : ℝ) ≤ (1 - (s : ℝ)) * (t j : ℝ) + (s : ℝ) * (t k : ℝ)
                have hle : (t j : ℝ) ≤ (t k : ℝ) := htmono hjk.le
                nlinarith [s.2.1, s.2.2]
              · change (1 - (s : ℝ)) * (t j : ℝ) + (s : ℝ) * (t k : ℝ) ≤ (t k : ℝ)
                have hle : (t j : ℝ) ≤ (t k : ℝ) := htmono hjk.le
                nlinarith [s.2.1, s.2.2]
            let gV : C(I, Σ i : AttachIdx X, OpenBall i.1.1) :=
              (⟨attachVHomeomorph X, (attachVHomeomorph X).continuous⟩ :
                C(attachV X, Σ i : AttachIdx X, OpenBall i.1.1)).comp
                ⟨fun s => ⟨gSeg s, hgSegV s⟩, gSeg.continuous.subtype_mk hgSegV⟩
            let i₀ : AttachIdx X := (gV 0).1
            have hi₀ : ∀ s : I, (gV s).1 = i₀ := by
              have hclopen : IsClopen {s : I | (gV s).1 = i₀} := by
                have h1 : IsClopen {c : Σ i : AttachIdx X, OpenBall i.1.1 | c.1 = i₀} := by
                  constructor
                  · rw [← isOpen_compl_iff, isOpen_sigma_iff]
                    intro i
                    by_cases hi : i = i₀
                    · subst hi; simp
                    · simp [hi]
                  · rw [isOpen_sigma_iff]
                    intro i
                    by_cases hi : i = i₀
                    · subst hi; simp
                    · simp [hi]
                exact h1.preimage gV.continuous
              have hne : ({s : I | (gV s).1 = i₀}).Nonempty := ⟨0, rfl⟩
              have huniv := (isClopen_iff.mp hclopen).resolve_left hne.ne_empty
              intro s; exact (Set.ext_iff.mp huniv s).mpr (Set.mem_univ s)
            let gBall : I → OpenBall i₀.1.1 := fun s =>
              cast (congrArg (fun idx : AttachIdx X => (OpenBall idx.1.1 : Type)) (hi₀ s)) (gV s).2
            have hgV_eq : ∀ s : I, gV s = ⟨i₀, gBall s⟩ := fun s =>
              Sigma.ext (hi₀ s) (cast_heq (congrArg (fun idx : AttachIdx X => (OpenBall idx.1.1 : Type))
                (hi₀ s)) (gV s).2).symm
            have hgBall_eq : ∀ s : I, gSeg s = ⟨Sum.inr ⟨i₀, gBall s⟩⟩ := fun s => by
              have h1 : (attachVHomeomorph X).symm (gV s) = ⟨gSeg s, hgSegV s⟩ :=
                (attachVHomeomorph X).symm_apply_apply ⟨gSeg s, hgSegV s⟩
              rw [hgV_eq s] at h1
              exact (congrArg Subtype.val h1).symm
            have hgBall_cont : Continuous gBall := by
              have hcomp : (@Sigma.mk (AttachIdx X) (fun k => (OpenBall k.1.1 : Type)) i₀) ∘ gBall = gV :=
                funext fun s => (hgV_eq s).symm
              have hemb : IsEmbedding
                  (@Sigma.mk (AttachIdx X) (fun k => (OpenBall k.1.1 : Type)) i₀) :=
                (@IsOpenEmbedding.sigmaMk (AttachIdx X) (fun k => (OpenBall k.1.1 : Type)) _ i₀).isEmbedding
              rw [hemb.continuous_iff, hcomp]
              exact gV.continuous
            have h0_ne : (gBall 0).1 ≠ 0 := fun h0 => by
              have hpt : η (t j) = ⟨Sum.inr ⟨i₀, ⟨0, Metric.mem_ball_self zero_lt_one⟩⟩⟩ := by
                have := hgBall_eq 0
                rw [gSeg.source] at this
                rw [this]
                apply congrArg AttachCells.mk
                apply congrArg Sum.inr
                exact Sigma.ext rfl (heq_of_eq (Subtype.ext h0))
              exact hjU i₀ hpt
            have h1_ne : (gBall 1).1 ≠ 0 := fun h1 => by
              have hpt : η (t k) = ⟨Sum.inr ⟨i₀, ⟨0, Metric.mem_ball_self zero_lt_one⟩⟩⟩ := by
                have := hgBall_eq 1
                rw [gSeg.target] at this
                rw [this]
                apply congrArg AttachCells.mk
                apply congrArg Sum.inr
                exact Sigma.ext rfl (heq_of_eq (Subtype.ext h1))
              exact hkU i₀ hpt
            have : PathConnectedSpace (PuncturedBall i₀.1.1) := by
              have h3 : 3 ≤ i₀.1.1 := i₀.1.2
              obtain ⟨d, hd⟩ : ∃ d, i₀.1.1 = d + 1 := ⟨i₀.1.1 - 1, by omega⟩
              rw [hd]; exact puncturedBall_pathConnected d
            obtain ⟨pPunc⟩ := PathConnectedSpace.joined
              (⟨gBall 0, h0_ne⟩ : PuncturedBall i₀.1.1) ⟨gBall 1, h1_ne⟩
            let embBall : C(OpenBall i₀.1.1, AttachCells X) :=
              ⟨fun v => ⟨Sum.inr ⟨i₀, v⟩⟩,
                continuous_subtype_val.comp ((attachVHomeomorph X).symm.continuous.comp continuous_sigmaMk)⟩
            let pBall₁ : Path (gBall 0) (gBall 1) :=
              ⟨⟨gBall, hgBall_cont⟩, rfl, rfl⟩
            let pBall₂ : Path (gBall 0) (gBall 1) := pPunc.map continuous_subtype_val
            have : SimplyConnectedSpace (OpenBall i₀.1.1) :=
              have := openBall_contractible i₀.1.1
              inferInstance
            have hBallH : Path.Homotopic pBall₁ pBall₂ :=
              SimplyConnectedSpace.paths_homotopic pBall₁ pBall₂
            have hCellsH := hBallH.map embBall
            have hs0 : η (t j) = embBall (gBall 0) := by
              rw [← gSeg.source]; exact hgBall_eq 0
            have hs1 : η (t k) = embBall (gBall 1) := by
              rw [← gSeg.target]; exact hgBall_eq 1
            refine ⟨(pBall₂.map embBall.continuous).cast hs0 hs1, fun s => ?_, ?_⟩
            · intro i' h
              have h1 := Sum.inr_injective (congrArg AttachCells.val h)
              rcases Sigma.mk.inj_iff.mp h1 with ⟨rfl, hveq⟩
              exact (pPunc s).2 (congrArg Subtype.val (heq_iff_eq.mp hveq))
            · have heq₁ : gSeg = (pBall₁.map embBall.continuous).cast hs0 hs1 := by
                ext s; exact hgBall_eq s
              rw [show pathSeg η (t j) (t k) (htmono hjk.le) = gSeg from rfl, heq₁]
              exact pathHomotopic_cast hCellsH hs0 hs1
        obtain ⟨seg', hseg'U, hseg'H⟩ := hseg_U
        refine ⟨q_prev.trans seg', fun s => ?_, ?_⟩
        · simp only [Path.trans_apply]
          split_ifs
          · exact hq_prevU _
          · exact hseg'U _
        · have htr := pathSeg_trans_homotopic η (htmono (Nat.zero_le j)) (htmono hjk.le)
          exact htr.symm.trans (hq_prevH.hcomp hseg'H)
  obtain ⟨q, hqU, hqH⟩ := hstep m le_rfl hmU
  have h0eq : attachIncl x₀ = η (t 0) := by rw [ht0, η.source]
  have hmeq : attachIncl x₀ = η (t m) := by rw [htm m le_rfl, η.target]
  have hη_q : Path.Homotopic η (q.cast h0eq hmeq) := by
    have h1 : (pathSeg η (t 0) (t m) (htmono (Nat.zero_le m))).cast h0eq hmeq = η := by
      ext s
      simp only [pathSeg, Path.cast_coe, Path.coe_mk_mk]
      congr; simp [ht0, htm m le_rfl]
    have h2 := pathHomotopic_cast hqH h0eq hmeq
    rwa [h1] at h2
  let qU : Path (attachInclU X x₀) (attachInclU X x₀) :=
    { toFun := fun s => ⟨(q.cast h0eq hmeq) s, hqU s⟩
      continuous_toFun := (q.cast h0eq hmeq).continuous.subtype_mk hqU
      source' := Subtype.ext (q.cast h0eq hmeq).source
      target' := Subtype.ext (q.cast h0eq hmeq).target }
  let H_U : Path.Homotopy qU ((qU.map (attachRetract X).continuous).map (attachInclU X).continuous) :=
    { toFun := fun p => attachDeform X (p.1, qU p.2)
      continuous_toFun := (attachDeform X).continuous.comp
        (continuous_fst.prodMk (qU.continuous.comp continuous_snd))
      map_zero_left := fun s => (attachDeform X).map_zero_left (qU s)
      map_one_left := fun s => (attachDeform X).map_one_left (qU s)
      prop' := fun t s hs => by
        rcases hs with rfl | rfl
        · change attachDeform X (t, qU 0) = qU 0
          rw [qU.source]; rfl
        · change attachDeform X (t, qU 1) = qU 1
          rw [qU.target]; rfl }
  have hX_null : Path.Homotopic (qU.map (attachRetract X).continuous) (Path.refl x₀) :=
    SimplyConnectedSpace.paths_homotopic _ _
  have hU_null : Path.Homotopic qU (Path.refl (attachInclU X x₀)) :=
    Path.Homotopic.trans ⟨H_U⟩ (hX_null.map (attachInclU X))
  have hq_null : Path.Homotopic (q.cast h0eq hmeq) (Path.refl (attachIncl x₀)) := by
    have hmap := hU_null.map ⟨Subtype.val, continuous_subtype_val⟩
    have h1 : qU.map continuous_subtype_val = q.cast h0eq hmeq := rfl
    have h2 : (Path.refl (attachInclU X x₀)).map continuous_subtype_val = Path.refl (attachIncl x₀) := rfl
    rwa [h1, h2] at hmap
  exact hη_q.trans hq_null

-- ============================================================
-- Sequential Colimit K = colim_{j : ℕ} Stage M j
-- ============================================================

def StageSpace (M : Type) [TopologicalSpace M] : ℕ → Σ T : Type, TopologicalSpace T
  | 0 => ⟨M, inferInstance⟩
  | j + 1 =>
    let prev := StageSpace M j
    letI := prev.2
    ⟨AttachCells prev.1, instTopologicalSpaceAttachCells prev.1⟩

abbrev Stage (M : Type) [TopologicalSpace M] (j : ℕ) : Type := (StageSpace M j).1

instance instTopologicalSpaceStage (M : Type) [TopologicalSpace M] (j : ℕ) :
    TopologicalSpace (Stage M j) := (StageSpace M j).2

def stageStep (M : Type) [TopologicalSpace M] (j : ℕ) : Stage M j → Stage M (j + 1) :=
  attachIncl

lemma isClosedEmbedding_stageStep (M : Type) [TopologicalSpace M] (j : ℕ) :
    IsClosedEmbedding (stageStep M j) :=
  isClosedEmbedding_attachIncl

def stageStepC (M : Type) [TopologicalSpace M] (j : ℕ) : C(Stage M j, Stage M (j + 1)) :=
  attachInclC (Stage M j)

def stageShift (M : Type) [TopologicalSpace M] (j : ℕ) : (d : ℕ) → Stage M j → Stage M (j + d)
  | 0, x => x
  | d + 1, x => stageStep M (j + d) (stageShift M j d x)

lemma isClosedEmbedding_stageShift (M : Type) [TopologicalSpace M] (j d : ℕ) :
    IsClosedEmbedding (stageShift M j d) := by
  induction d with
  | zero => exact IsClosedEmbedding.id
  | succ d ih => exact (isClosedEmbedding_stageStep M (j + d)).comp ih

def stageTransition (M : Type) [TopologicalSpace M] {j m : ℕ} (h : j ≤ m) :
    Stage M j → Stage M m :=
  fun x => cast (congrArg (Stage M) (Nat.add_sub_of_le h)) (stageShift M j (m - j) x)

lemma stageTransition_add (M : Type) [TopologicalSpace M] (j d : ℕ) (x : Stage M j) :
    stageTransition M (Nat.le_add_right j d) x = stageShift M j d x := by
  have hgen : ∀ (d' : ℕ) (hd : j + d' = j + d),
      cast (congrArg (Stage M) hd) (stageShift M j d' x) = stageShift M j d x := by
    intro d' hd
    have : d' = d := Nat.add_left_cancel hd
    subst this
    rfl
  exact hgen (j + d - j) (Nat.add_sub_of_le (Nat.le_add_right j d))

lemma isClosedEmbedding_stageTransition (M : Type) [TopologicalSpace M] {j m : ℕ} (h : j ≤ m) :
    IsClosedEmbedding (stageTransition M h) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have heq : stageTransition M (Nat.le_add_right j d) = stageShift M j d :=
    funext (stageTransition_add M j d)
  rw [heq]
  exact isClosedEmbedding_stageShift M j d

abbrev NewCells (M : Type) [TopologicalSpace M] (k : ℕ) : Type :=
  Σ i : AttachIdx (Stage M k), OpenBall i.1.1

structure SeqColim (M : Type) [TopologicalSpace M] where
  val : M ⊕ (Σ k : ℕ, NewCells M k)

def stageToColim (M : Type) [TopologicalSpace M] : (j : ℕ) → Stage M j → SeqColim M
  | 0, x => ⟨Sum.inl x⟩
  | j + 1, ⟨Sum.inl y⟩ => stageToColim M j y
  | j + 1, ⟨Sum.inr c⟩ => ⟨Sum.inr ⟨j, c⟩⟩

lemma stageToColim_step (M : Type) [TopologicalSpace M] (j : ℕ) (x : Stage M j) :
    stageToColim M (j + 1) (stageStep M j x) = stageToColim M j x := rfl

lemma stageToColim_shift (M : Type) [TopologicalSpace M] (j d : ℕ) (x : Stage M j) :
    stageToColim M (j + d) (stageShift M j d x) = stageToColim M j x := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih

lemma stageToColim_transition (M : Type) [TopologicalSpace M] {j m : ℕ} (h : j ≤ m) (x : Stage M j) :
    stageToColim M m (stageTransition M h x) = stageToColim M j x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [stageTransition_add M j d x]
  exact stageToColim_shift M j d x

lemma stageToColim_lt (M : Type) [TopologicalSpace M] (j : ℕ) (x : Stage M j) :
    ∀ k c, stageToColim M j x = ⟨Sum.inr ⟨k, c⟩⟩ → k < j := by
  induction j with
  | zero =>
    intro k c h; cases h
  | succ j ih =>
    rcases x with ⟨y | c'⟩
    · intro k c h
      exact Nat.lt_succ_of_lt (ih y k c h)
    · intro k c h
      have hk : j = k := by
        have := congrArg SeqColim.val h
        simp only [stageToColim, Sum.inr.injEq, Sigma.mk.inj_iff] at this
        exact this.1
      omega

lemma stageToColim_injective (M : Type) [TopologicalSpace M] (j : ℕ) :
    Function.Injective (stageToColim M j) := by
  induction j with
  | zero =>
    intro x y h
    exact Sum.inl_injective (congrArg SeqColim.val h)
  | succ j ih =>
    rintro ⟨x | c₁⟩ ⟨y | c₂⟩ h
    · exact congrArg (fun z => (⟨Sum.inl z⟩ : Stage M (j + 1))) (ih h)
    · exfalso
      have := stageToColim_lt M j x j c₂ h
      omega
    · exfalso
      have := stageToColim_lt M j y j c₁ h.symm
      omega
    · have hc : c₁ = c₂ := by
        have := congrArg SeqColim.val h
        simp only [stageToColim, Sum.inr.injEq, Sigma.mk.inj_iff, true_and, heq_eq_eq] at this
        exact this
      rw [hc]

def colimProj (M : Type) [TopologicalSpace M] : (Σ j : ℕ, Stage M j) → SeqColim M :=
  fun p => stageToColim M p.1 p.2

instance instTopologicalSpaceSeqColim (M : Type) [TopologicalSpace M] :
    TopologicalSpace (SeqColim M) :=
  TopologicalSpace.coinduced (colimProj M) inferInstance

lemma colimProj_surjective (M : Type) [TopologicalSpace M] :
    Function.Surjective (colimProj M) := by
  rintro ⟨x | ⟨k, c⟩⟩
  · exact ⟨⟨0, x⟩, rfl⟩
  · exact ⟨⟨k + 1, ⟨Sum.inr c⟩⟩, rfl⟩

lemma isQuotientMap_colimProj (M : Type) [TopologicalSpace M] :
    IsQuotientMap (colimProj M) :=
  (isQuotientMap_iff _).mpr ⟨⟨rfl⟩, colimProj_surjective M⟩

lemma isOpen_seqColim_iff {M : Type} [TopologicalSpace M] (s : Set (SeqColim M)) :
    IsOpen s ↔ ∀ j : ℕ, IsOpen (stageToColim M j ⁻¹' s) := by
  rw [← (isQuotientMap_colimProj M).isOpen_preimage, isOpen_sigma_iff]
  rfl

lemma isClosed_seqColim_iff {M : Type} [TopologicalSpace M] (s : Set (SeqColim M)) :
    IsClosed s ↔ ∀ j : ℕ, IsClosed (stageToColim M j ⁻¹' s) := by
  rw [← isOpen_compl_iff, isOpen_seqColim_iff]
  simp only [Set.preimage_compl, isOpen_compl_iff]

lemma continuous_stageToColim (M : Type) [TopologicalSpace M] (j : ℕ) :
    Continuous (stageToColim M j) :=
  (isQuotientMap_colimProj M).continuous.comp continuous_sigmaMk

def stageToColimC (M : Type) [TopologicalSpace M] (j : ℕ) : C(Stage M j, SeqColim M) :=
  ⟨stageToColim M j, continuous_stageToColim M j⟩

lemma isClosedMap_stageToColim (M : Type) [TopologicalSpace M] (j : ℕ) :
    IsClosedMap (stageToColim M j) := by
  intro F hF
  rw [isClosed_seqColim_iff]
  intro m
  by_cases hmj : m ≤ j
  · have hpre : stageToColim M m ⁻¹' (stageToColim M j '' F) = stageTransition M hmj ⁻¹' F := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨y, hy, heq⟩
        rw [← stageToColim_transition M hmj x] at heq
        have := stageToColim_injective M j heq
        rwa [← this]
      · intro hx
        exact ⟨stageTransition M hmj x, hx, stageToColim_transition M hmj x⟩
    rw [hpre]
    exact hF.preimage (isClosedEmbedding_stageTransition M hmj).continuous
  · have hjm : j ≤ m := by omega
    have hpre : stageToColim M m ⁻¹' (stageToColim M j '' F) = stageTransition M hjm '' F := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨y, hy, heq⟩
        rw [← stageToColim_transition M hjm y] at heq
        have := stageToColim_injective M m heq
        exact ⟨y, hy, this⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, (stageToColim_transition M hjm y).symm⟩
    rw [hpre]
    exact (isClosedEmbedding_stageTransition M hjm).isClosedMap F hF

lemma isClosedEmbedding_stageToColim (M : Type) [TopologicalSpace M] (j : ℕ) :
    IsClosedEmbedding (stageToColim M j) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap (continuous_stageToColim M j)
    (stageToColim_injective M j) (isClosedMap_stageToColim M j)

lemma seqColim_compact_subset_range {M : Type} [TopologicalSpace M]
    {C : Set (SeqColim M)} (hC : IsCompact C) :
    ∃ N : ℕ, C ⊆ Set.range (stageToColim M N) := by
  let Kset : Set ℕ := {k : ℕ | ∃ c : NewCells M k, (⟨Sum.inr ⟨k, c⟩⟩ : SeqColim M) ∈ C}
  by_cases hfin : Kset.Finite
  · obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ k ∈ Kset, k < N := by
      rcases hfin.bddAbove with ⟨B, hB⟩
      exact ⟨B + 1, fun k hk => Nat.lt_succ_of_le (hB hk)⟩
    refine ⟨N, fun p hp => ?_⟩
    rcases p with ⟨x | ⟨k, c⟩⟩
    · refine ⟨stageTransition M (Nat.zero_le N) x, ?_⟩
      exact stageToColim_transition M (Nat.zero_le N) x
    · have hk : k < N := hN k ⟨c, hp⟩
      refine ⟨stageTransition M (show k + 1 ≤ N by omega) ⟨Sum.inr c⟩, ?_⟩
      exact stageToColim_transition M (show k + 1 ≤ N by omega) ⟨Sum.inr c⟩
  · exfalso
    have hchoice : ∀ k : Kset, ∃ c : NewCells M k.1, (⟨Sum.inr ⟨k.1, c⟩⟩ : SeqColim M) ∈ C :=
      fun k => k.2
    choose c hc using hchoice
    let pts : Kset → SeqColim M := fun k => ⟨Sum.inr ⟨k.1, c k⟩⟩
    have hpts_inj : Function.Injective pts := by
      intro k₁ k₂ h
      have := congrArg SeqColim.val h
      simp only [pts, Sum.inr.injEq, Sigma.mk.inj_iff] at this
      exact Subtype.ext this.1
    let S : Set (SeqColim M) := Set.range pts
    have hSC : S ⊆ C := by
      rintro _ ⟨k, rfl⟩; exact hc k
    have hsub_closed : ∀ S' ⊆ S, IsClosed S' := by
      intro S' hS'
      rw [isClosed_seqColim_iff]
      intro j
      induction j with
      | zero =>
        have hempty : stageToColim M 0 ⁻¹' S' = ∅ := by
          ext x
          simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
          intro hx
          rcases hS' hx with ⟨k, hk⟩
          cases hk
        rw [hempty]; exact isClosed_empty
      | succ j ih =>
        change IsClosed (stageToColim M (j + 1) ⁻¹' S' : Set (AttachCells (Stage M j)))
        rw [isClosed_attachCells_iff]
        refine ⟨ih, fun i => ?_⟩
        let F_prev : Set (Stage M j) := stageToColim M j ⁻¹' S'
        have hF_prev : IsClosed F_prev := ih
        let A_sph : Set (Disk i.1.1) := {v : Disk i.1.1 | ∃ (h : ¬ ‖v.1‖ < 1),
          i.2 ⟨v.1, mem_sphere_zero_iff_norm.mpr
            (le_antisymm (mem_closedBall_zero_iff.mp v.2) (not_lt.mp h))⟩ ∈ F_prev}
        have hA_sph : IsClosed A_sph := isClosed_sphere_preimage i hF_prev
        let A_int : Set (Disk i.1.1) := {v : Disk i.1.1 | ‖v.1‖ < 1 ∧
          stageToColim M (j + 1) (attachProj (Stage M j) (Sum.inr ⟨i, v⟩)) ∈ S'}
        have hA_int_sub : A_int.Subsingleton := by
          intro v₁ hv₁ v₂ hv₂
          have hp₁ : (⟨Sum.inr ⟨j, ⟨i, ⟨v₁.1, mem_ball_zero_iff.mpr hv₁.1⟩⟩⟩⟩ :
              SeqColim M) ∈ S' := by
            simpa [attachProj, hv₁.1, stageToColim] using hv₁.2
          have hp₂ : (⟨Sum.inr ⟨j, ⟨i, ⟨v₂.1, mem_ball_zero_iff.mpr hv₂.1⟩⟩⟩⟩ :
              SeqColim M) ∈ S' := by
            simpa [attachProj, hv₂.1, stageToColim] using hv₂.2
          rcases hS' hp₁ with ⟨k₁, hk₁⟩
          rcases hS' hp₂ with ⟨k₂, hk₂⟩
          have hk₁_eq : k₁.1 = j := by
            have := congrArg SeqColim.val hk₁
            simp only [pts, Sum.inr.injEq, Sigma.mk.inj_iff] at this
            exact this.1
          have hk₂_eq : k₂.1 = j := by
            have := congrArg SeqColim.val hk₂
            simp only [pts, Sum.inr.injEq, Sigma.mk.inj_iff] at this
            exact this.1
          have hk_eq : k₁ = k₂ := Subtype.ext (hk₁_eq.trans hk₂_eq.symm)
          rw [hk_eq] at hk₁
          have hval := hk₁.symm.trans hk₂
          have hval' := congrArg SeqColim.val hval
          simp only [Sum.inr.injEq, Sigma.mk.inj_iff, true_and, heq_eq_eq] at hval'
          exact Subtype.ext (congrArg (fun w : OpenBall i.1.1 => w.1) hval')
        have hA_int : IsClosed A_int := hA_int_sub.isClosed
        have hpre_eq : (fun v : Disk i.1.1 =>
            attachProj (Stage M j) (Sum.inr ⟨i, v⟩)) ⁻¹' (stageToColim M (j + 1) ⁻¹' S') =
            A_sph ∪ A_int := by
          ext v
          simp only [Set.mem_preimage, Set.mem_union, A_sph, A_int, Set.mem_ofPred_eq]
          by_cases h : ‖v.1‖ < 1
          · simp only [h, ↓reduceDIte, attachProj, not_true_eq_false, IsEmpty.exists_iff,
              false_or, true_and]; rfl
          · simp only [h, ↓reduceDIte, attachProj, not_false_eq_true, false_and, or_false]
            exact ⟨fun hx => ⟨trivial, hx⟩, fun ⟨_, hx⟩ => hx⟩
        rw [hpre_eq]
        exact hA_sph.union hA_int
    have hS_compact : IsCompact S := hC.of_isClosed_subset (hsub_closed S Subset.rfl) hSC
    have hS_open_cover : S ⊆ ⋃ x : S, (S \ {x.1})ᶜ := by
      intro x hx
      exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, by simp⟩
    have hS_open : ∀ x : S, IsOpen ((S \ {x.1})ᶜ) := fun x =>
      (hsub_closed (S \ {x.1}) Set.sdiff_subset).isOpen_compl
    obtain ⟨t, ht⟩ := hS_compact.elim_finite_subcover _ hS_open hS_open_cover
    have hS_fin : S.Finite := by
      refine (t.finite_toSet.image Subtype.val).subset ?_
      intro x hx
      have hx' := ht hx
      simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff,
        not_and, not_not] at hx'
      obtain ⟨y, hy_t, hxy⟩ := hx'
      exact ⟨y, hy_t, (hxy hx).symm⟩
    have hK_fin : Kset.Finite := by
      have : Finite S := hS_fin.to_subtype
      have hinj : Function.Injective (fun k : Kset => (⟨pts k, ⟨k, rfl⟩⟩ : S)) :=
        fun k₁ k₂ h => hpts_inj (congrArg Subtype.val h)
      have : Finite Kset := Finite.of_injective _ hinj
      exact Set.toFinite Kset
    exact hfin hK_fin

lemma seqColim_compact_lift {M Y : Type} [TopologicalSpace M] [TopologicalSpace Y]
    [CompactSpace Y] (g : C(Y, SeqColim M)) :
    ∃ (j : ℕ) (g₀ : C(Y, Stage M j)), g = (stageToColimC M j).comp g₀ := by
  obtain ⟨j, hj⟩ := seqColim_compact_subset_range (isCompact_univ.image g.continuous)
  have hmem : ∀ y : Y, ∃ x : Stage M j, stageToColim M j x = g y := fun y =>
    hj ⟨y, Set.mem_univ y, rfl⟩
  choose g₀ hg₀ using hmem
  have hg₀_cont : Continuous g₀ := by
    rw [(isClosedEmbedding_stageToColim M j).isInducing.continuous_iff]
    have heq : stageToColim M j ∘ g₀ = g := funext hg₀
    rw [heq]; exact g.continuous
  refine ⟨j, ⟨g₀, hg₀_cont⟩, ?_⟩
  ext y; exact (hg₀ y).symm

lemma simplyConnectedSpace_stage (M : Type) [TopologicalSpace M] [SimplyConnectedSpace M] :
    ∀ j : ℕ, SimplyConnectedSpace (Stage M j)
  | 0 => show SimplyConnectedSpace M from inferInstance
  | j + 1 =>
    letI := simplyConnectedSpace_stage M j
    simplyConnectedSpace_attachCells (Stage M j)

lemma simplyConnectedSpace_seqColim (M : Type) [TopologicalSpace M] [SimplyConnectedSpace M] :
    SimplyConnectedSpace (SeqColim M) := by
  have hpc : PathConnectedSpace (SeqColim M) := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
    refine ⟨⟨stageToColim M 0 x₀⟩, fun p q => ?_⟩
    obtain ⟨⟨j₁, a₁⟩, rfl⟩ := colimProj_surjective M p
    obtain ⟨⟨j₂, a₂⟩, rfl⟩ := colimProj_surjective M q
    let N := max j₁ j₂
    have : SimplyConnectedSpace (Stage M N) := simplyConnectedSpace_stage M N
    obtain ⟨γ⟩ := PathConnectedSpace.joined
      (stageTransition M (le_max_left j₁ j₂) a₁)
      (stageTransition M (le_max_right j₁ j₂) a₂)
    refine ⟨(γ.map (continuous_stageToColim M N)).cast
      (stageToColim_transition M (le_max_left j₁ j₂) a₁).symm
      (stageToColim_transition M (le_max_right j₁ j₂) a₂).symm⟩
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨hpc, fun x γ => ?_⟩
  obtain ⟨j, g₀, hg₀⟩ := seqColim_compact_lift γ.toContinuousMap
  have h01 : g₀ 0 = g₀ 1 := by
    apply stageToColim_injective M j
    have h0 := congrArg (fun f : C(I, SeqColim M) => f 0) hg₀
    have h1 := congrArg (fun f : C(I, SeqColim M) => f 1) hg₀
    change γ 0 = stageToColim M j (g₀ 0) at h0
    change γ 1 = stageToColim M j (g₀ 1) at h1
    rw [← h0, ← h1, γ.source, γ.target]
  let γ₀ : Path (g₀ 0) (g₀ 0) := ⟨g₀, rfl, h01.symm⟩
  have : SimplyConnectedSpace (Stage M j) := simplyConnectedSpace_stage M j
  have hnull := SimplyConnectedSpace.paths_homotopic γ₀ (Path.refl (g₀ 0))
  have hmap := hnull.map (stageToColimC M j)
  have hx : stageToColim M j (g₀ 0) = x := by
    have h0 := congrArg (fun f : C(I, SeqColim M) => f 0) hg₀
    change γ 0 = stageToColim M j (g₀ 0) at h0
    rw [← h0, γ.source]
  have hγeq : (γ₀.map (continuous_stageToColim M j)).cast hx.symm hx.symm = γ := by
    ext s
    exact (congrArg (fun f : C(I, SeqColim M) => f s) hg₀).symm
  have hrefleq : ((Path.refl (g₀ 0)).map (continuous_stageToColim M j)).cast hx.symm hx.symm = Path.refl x := by
    ext s; exact hx
  rw [← hγeq, ← hrefleq]
  exact pathHomotopic_cast hmap hx.symm hx.symm

lemma seqColim_sphere_nullhomotopic (M : Type) [TopologicalSpace M]
    (n : ℕ) (hn : 3 ≤ n) (g : C(Sphere n, SeqColim M)) :
    ∃ k : SeqColim M, g.Homotopic (.const _ k) := by
  obtain ⟨j, g₀, rfl⟩ := seqColim_compact_lift g
  obtain ⟨k₀, ⟨H⟩⟩ := attachCells_sphere_nullhomotopic hn g₀
  refine ⟨stageToColim M (j + 1) k₀, ⟨{
    toFun := fun p => stageToColim M (j + 1) (H p)
    continuous_toFun := (continuous_stageToColim M (j + 1)).comp H.continuous
    map_zero_left := fun u => by
      have h0 := H.map_zero_left u
      change H (0, u) = stageStep M j (g₀ u) at h0
      rw [h0]; rfl
    map_one_left := fun u => by
      have h1 := H.map_one_left u
      change H (1, u) = k₀ at h1
      rw [h1]; rfl }⟩⟩

end ScratchTopo

-- Homology bridge addendum (to be appended after Poincare.Topology and ScratchTopo)

namespace PostnikovBridge

open CategoryTheory Limits AlgebraicTopology Metric Topology Set
open scoped ContinuousMap Simplicial BigOperators
open Poincare.Topology ScratchTopo

-- 1. Sphere homology vanishing: H_1(S^m) = 0 for m >= 2, H_2(S^n) = 0 for n >= 3

lemma integralHomology_sphere_one_isZero (k : ℕ) :
    IsZero (integralHomology (Sphere (k + 2)) 1) := by
  obtain ⟨A, B, hA, hB, hcover, hAc, hBc, ⟨hAB⟩⟩ :=
    exists_sphere_contractible_open_cover (k + 1)
  let : ContractibleSpace A := hAc
  let : ContractibleSpace B := hBc
  let AB : Set B := (Subtype.val : B → Sphere (k + 2)) ⁻¹' A
  let eCover := integralContractibleCoverHomologyOneIso A B hA hB hcover
  let eInter : AB ≃ₕ Sphere (k + 1) :=
    ((intersectionPreimageHomeomorph A B).symm.toHomotopyEquiv).trans hAB
  let eH0 := integralHomologyIsoOfHomotopyEquiv eInter 0
  let iAB : C(AB, B) := ⟨Subtype.val, continuous_subtype_val⟩
  let eKernelB := integralHomologyZeroMapKernelIso iAB
  let eKernelS :
      kernel (integralHomologyZeroAugmentation AB) ≅
        kernel (integralHomologyZeroAugmentation (Sphere (k + 1))) := by
    apply kernel.mapIso (integralHomologyZeroAugmentation AB)
      (integralHomologyZeroAugmentation (Sphere (k + 1))) eH0 (Iso.refl _)
    change (CategoryStruct.comp (integralHomologyZeroAugmentation AB) (𝟙 _)) = _
    rw [Category.comp_id]
    exact (integralHomologyZeroAugmentation_natural eInter.toFun).symm
  have : PathConnectedSpace (Sphere (k + 1)) := sphere_pathConnected k
  have : IsIso (integralHomologyZeroAugmentation (Sphere (k + 1))) :=
    integralHomologyZeroAugmentation_isIso (Sphere (k + 1))
  have hz : IsZero (kernel (integralHomologyZeroAugmentation (Sphere (k + 1)))) := by
    rw [IsZero.iff_id_eq_zero]
    apply (cancel_mono (kernel.ι _)).mp
    apply (cancel_mono (integralHomologyZeroAugmentation (Sphere (k + 1)))).mp
    simp [kernel.condition]
  exact hz.of_iso (eCover ≪≫ eKernelB ≪≫ eKernelS)

lemma integralHomology_sphere_two_isZero (k : ℕ) :
    IsZero (integralHomology (Sphere (k + 3)) 2) := by
  obtain ⟨A, B, hA, hB, hcover, hAc, hBc, ⟨hAB⟩⟩ :=
    exists_sphere_contractible_open_cover (k + 2)
  let : ContractibleSpace A := hAc
  let : ContractibleSpace B := hBc
  let e := integralContractibleCoverHomologyIso A B hA hB hcover 0 ≪≫
    integralHomologyIsoOfHomotopyEquiv
      (((intersectionPreimageHomeomorph A B).symm.toHomotopyEquiv).trans hAB) 1
  exact (integralHomology_sphere_one_isZero k).of_iso e

-- 2. Disjoint union homology vanishing: H_{m+1}(Sigma i, Y i) = 0 if H_{m+1}(Y i) = 0 for all i

def ispBase (q : ℕ) : isp q :=
  ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩

lemma isp_connectedSpace (q : ℕ) : ConnectedSpace (isp q) :=
  isConnected_iff_connectedSpace.mp
    ⟨⟨(ispBase q).1, (ispBase q).2⟩, (convex_stdSimplex ℝ (Fin (q + 1))).isPreconnected⟩

def simplexComp {ι : Type} {Y : ι → Type} [∀ i, TopologicalSpace (Y i)]
    {q : ℕ} (s : C(isp q, Σ i : ι, Y i)) : ι :=
  (s (ispBase q)).1

lemma simplexComp_eq {ι : Type} {Y : ι → Type} [∀ i, TopologicalSpace (Y i)]
    {q : ℕ} (s : C(isp q, Σ i : ι, Y i)) (t : isp q) :
    (s t).1 = simplexComp s := by
  have : ConnectedSpace (isp q) := isp_connectedSpace q
  let i₀ := simplexComp s
  have hclopen : IsClopen (Set.ofPred fun x : isp q => (s x).1 = i₀) := by
    have h1 : IsClopen (Set.ofPred fun c : Σ i : ι, Y i => c.1 = i₀) := by
      constructor
      · rw [← isOpen_compl_iff, isOpen_sigma_iff]
        intro i
        by_cases hi : i = i₀
        · subst hi
          have heq : (@Sigma.mk ι Y i₀ ⁻¹' (Set.ofPred fun c : Σ k : ι, Y k => c.1 = i₀)ᶜ) = ∅ := by
            ext y; simp
          rw [heq]; exact isOpen_empty
        · have heq : (@Sigma.mk ι Y i ⁻¹' (Set.ofPred fun c : Σ k : ι, Y k => c.1 = i₀)ᶜ) = Set.univ := by
            ext y; simp [hi]
          rw [heq]; exact isOpen_univ
      · rw [isOpen_sigma_iff]
        intro i
        by_cases hi : i = i₀
        · subst hi
          have heq : (@Sigma.mk ι Y i₀ ⁻¹' Set.ofPred fun c : Σ k : ι, Y k => c.1 = i₀) = Set.univ := by
            ext y; simp
          rw [heq]; exact isOpen_univ
        · have heq : (@Sigma.mk ι Y i ⁻¹' Set.ofPred fun c : Σ k : ι, Y k => c.1 = i₀) = ∅ := by
            ext y; simp [hi]
          rw [heq]; exact isOpen_empty
    exact h1.preimage s.continuous
  have hne : (Set.ofPred fun x : isp q => (s x).1 = i₀).Nonempty := ⟨ispBase q, rfl⟩
  have huniv := (isClopen_iff.mp hclopen).resolve_left hne.ne_empty
  exact (Set.ext_iff.mp huniv t).mpr (Set.mem_univ t)

def liftSimplex {ι : Type} {Y : ι → Type} [∀ i, TopologicalSpace (Y i)]
    {q : ℕ} (s : C(isp q, Σ i : ι, Y i)) : C(isp q, Y (simplexComp s)) where
  toFun t := cast (congrArg Y (simplexComp_eq s t)) (s t).2
  continuous_toFun := by
    have hcomp : (@Sigma.mk ι Y (simplexComp s)) ∘
        (fun t : isp q => cast (congrArg Y (simplexComp_eq s t)) (s t).2) = s := by
      funext t
      exact Sigma.ext (simplexComp_eq s t).symm
        (cast_heq (congrArg Y (simplexComp_eq s t)) (s t).2)
    have hemb : IsEmbedding (@Sigma.mk ι Y (simplexComp s)) :=
      (@IsOpenEmbedding.sigmaMk ι Y _ (simplexComp s)).isEmbedding
    rw [hemb.continuous_iff, hcomp]
    exact s.continuous

lemma sigmaMk_comp_liftSimplex {ι : Type} {Y : ι → Type} [∀ i, TopologicalSpace (Y i)]
    {q : ℕ} (s : C(isp q, Σ i : ι, Y i)) :
    (⟨@Sigma.mk ι Y (simplexComp s), continuous_sigmaMk⟩ : C(Y (simplexComp s), Σ i : ι, Y i)).comp
      (liftSimplex s) = s := by
  apply ContinuousMap.ext
  intro t
  change (⟨simplexComp s, cast (congrArg Y (simplexComp_eq s t)) (s t).2⟩ : Σ i : ι, Y i) = s t
  exact Sigma.ext (simplexComp_eq s t).symm
    (cast_heq (congrArg Y (simplexComp_eq s t)) (s t).2)

open scoped Classical in
def sigmaProjChain {ι : Type} {Y : ι → Type} [∀ i, TopologicalSpace (Y i)]
    (i : ι) (q : ℕ) : (ic (Σ k : ι, Y k)).X q →ₗ[ℤ] (ic (Y i)).X q :=
  let f : (C(isp q, Σ k : ι, Y k) →₀ ULift.{0} ℤ) →+ (ic (Y i)).X q :=
    Finsupp.liftAddHom (fun s : C(isp q, Σ k : ι, Y k) =>
      if h : simplexComp s = i then
        (isg (h ▸ liftSimplex s)).hom.toAddMonoidHom
      else 0)
  { toFun := fun x => f (integralChainCoordinates (Σ k : ι, Y k) q x)
    map_add' := fun x y => by simp only [map_add]
    map_smul' := fun r x => by
      dsimp only [RingHom.id_apply]
      rw [(integralChainCoordinates (Σ k : ι, Y k) q).map_smul]
      generalize integralChainCoordinates (Σ k : ι, Y k) q x = m
      let h0 := (inferInstance : Module ℤ ((ic (Y i)).X q)).zero_smul (f m)
      let h1 := (inferInstance : Module ℤ ((ic (Y i)).X q)).one_smul (f m)
      induction r using Int.induction_on with
      | zero => simp only [zero_smul, map_zero, h0]
      | succ n ih => simp only [add_smul, one_smul, map_add, ih, h1]
      | pred n ih => simp only [sub_smul, one_smul, map_sub, ih, h1] }

open scoped Classical in
lemma sigmaProjChain_generator {ι : Type} {Y : ι → Type} [∀ i, TopologicalSpace (Y i)]
    (i : ι) {q : ℕ} (s : C(isp q, Σ k : ι, Y k)) (a : ULift.{0} ℤ) :
    sigmaProjChain i q (isg s a) =
      if h : simplexComp s = i then isg (h ▸ liftSimplex s) a else 0 := by
  unfold sigmaProjChain
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [integralChainCoordinates_generator, Finsupp.liftAddHom_apply_single]
  split_ifs with h
  · rfl
  · rfl

lemma sigmaProjChain_d {ι : Type} {Y : ι → Type} [∀ i, TopologicalSpace (Y i)]
    (i : ι) (m : ℕ) (x : (ic (Σ k : ι, Y k)).X (m + 1)) :
    sigmaProjChain i m ((ic (Σ k : ι, Y k)).d (m + 1) m x) =
      (ic (Y i)).d (m + 1) m (sigmaProjChain i (m + 1) x) := by
  classical
  rw [integral_chain_finite_representation (m + 1) x]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  let a := integralChainCoordinates (Σ k : ι, Y k) (m + 1) x s
  let evW : (integralCoefficient.{0} ⟶ (ic (Σ k : ι, Y k)).X m) →+ (ic (Σ k : ι, Y k)).X m :=
    { toFun := fun f => f a, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hbd : (ic (Σ k : ι, Y k)).d (m + 1) m (isg s a) =
      ∑ j : Fin (m + 2), ((-1 : ℤ) ^ j.val) • isg (s.comp (integralSimplexFace m j)) a := by
    have h1 := congrArg evW (integralSingularGenerator_boundary s)
    rw [map_sum] at h1
    exact h1.trans (Finset.sum_congr rfl fun j _ => rfl)
  rw [hbd, map_sum, sigmaProjChain_generator]
  split_ifs with hs
  · subst hs
    let evY : (integralCoefficient.{0} ⟶ (ic (Y (simplexComp s))).X m) →+ (ic (Y (simplexComp s))).X m :=
      { toFun := fun f => f a, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hbd' : (ic (Y (simplexComp s))).d (m + 1) m (isg (liftSimplex s) a) =
        ∑ j : Fin (m + 2), ((-1 : ℤ) ^ j.val) • isg ((liftSimplex s).comp (integralSimplexFace m j)) a := by
      have h1 := congrArg evY (integralSingularGenerator_boundary (liftSimplex s))
      rw [map_sum] at h1
      exact h1.trans (Finset.sum_congr rfl fun j _ => rfl)
    rw [hbd']
    apply Finset.sum_congr rfl
    intro j _
    rw [map_zsmul, sigmaProjChain_generator]
    have hface : simplexComp (s.comp (integralSimplexFace m j)) = simplexComp s :=
      simplexComp_eq s (integralSimplexFace m j (ispBase m))
    rw [dif_pos hface]
    congr 2
    have hgen : ∀ (i' : ι) (hi' : i' = simplexComp s) (f : C(isp m, Y i')),
        (∀ t, (⟨i', f t⟩ : Σ k : ι, Y k) = s (integralSimplexFace m j t)) →
        hi' ▸ f = (liftSimplex s).comp (integralSimplexFace m j) := by
      intro i' hi' f hf
      subst hi'
      ext t
      have h1 := hf t
      have h2 : (⟨simplexComp s, ((liftSimplex s).comp (integralSimplexFace m j)) t⟩ :
          Σ k : ι, Y k) = s (integralSimplexFace m j t) :=
        congrArg (fun g : C(isp (m + 1), Σ k : ι, Y k) => g (integralSimplexFace m j t))
          (sigmaMk_comp_liftSimplex s)
      exact heq_iff_eq.mp (Sigma.mk.inj_iff.mp (h1.trans h2.symm)).2
    have hlifteq : hface ▸ liftSimplex (s.comp (integralSimplexFace m j)) =
        (liftSimplex s).comp (integralSimplexFace m j) :=
      hgen _ hface (liftSimplex (s.comp (integralSimplexFace m j))) (fun t =>
        congrArg (fun g : C(isp m, Σ k : ι, Y k) => g t)
          (sigmaMk_comp_liftSimplex (s.comp (integralSimplexFace m j))))
    rw [hlifteq]
  · rw [map_zero]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_zsmul, sigmaProjChain_generator]
    have hface : simplexComp (s.comp (integralSimplexFace m j)) = simplexComp s :=
      simplexComp_eq s (integralSimplexFace m j (ispBase m))
    have hne : simplexComp (s.comp (integralSimplexFace m j)) ≠ i := by rw [hface]; exact hs
    rw [dif_neg hne, zsmul_zero]

lemma integralHomology_sigma_isZero {ι : Type} {Y : ι → Type} [∀ i, TopologicalSpace (Y i)]
    (m : ℕ) (hY : ∀ i : ι, IsZero (integralHomology (Y i) (m + 1))) :
    IsZero (integralHomology (Σ i : ι, Y i) (m + 1)) := by
  classical
  let W := Σ i : ι, Y i
  let K := ic W
  rw [IsZero.iff_id_eq_zero]
  ext y
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ (m + 1))).mp inferInstance y
  change K.homologyπ (m + 1) z = 0
  rw [integralHomologyπ_eq_zero_iff]
  let c : K.X (m + 1) := K.iCycles (m + 1) z
  have hcd : K.d (m + 1) m c = 0 := congrArg (fun q => q z) (K.iCycles_d (m + 1) m)
  let S : Finset ι := (integralChainCoordinates W (m + 1) c).support.image simplexComp
  let inclC (i : ι) : ic (Y i) ⟶ K :=
    integralChainsFunctor.map (TopCat.ofHom ⟨@Sigma.mk ι Y i, continuous_sigmaMk⟩)
  have hbi : ∀ i : ι, ∃ b : (ic (Y i)).X (m + 2),
      (ic (Y i)).d (m + 2) (m + 1) b = sigmaProjChain i (m + 1) c := by
    intro i
    let ci := sigmaProjChain i (m + 1) c
    have hcid : ((ic (Y i)).sc (m + 1)).g ci = 0 := by
      change (ic (Y i)).d (m + 1) ((ComplexShape.down ℕ).next (m + 1)) ci = 0
      have hnext : (ComplexShape.down ℕ).next (m + 1) = m :=
        (ComplexShape.down ℕ).next_eq' rfl
      rw [hnext]
      rw [← sigmaProjChain_d i m c, hcd, map_zero]
    let zi : (ic (Y i)).cycles (m + 1) := ((ic (Y i)).sc (m + 1)).cyclesMk ci hcid
    have hzi : (ic (Y i)).iCycles (m + 1) zi = ci := ((ic (Y i)).sc (m + 1)).i_cyclesMk ci hcid
    have hzero : (ic (Y i)).homologyπ (m + 1) zi = 0 := by
      have := (hY i).eq_of_tgt (𝟙 _) 0
      exact congrArg (fun f => f ((ic (Y i)).homologyπ (m + 1) zi)) this
    obtain ⟨b, hb⟩ := (integralHomologyπ_eq_zero_iff (ic (Y i)) (m + 1) zi).mp hzero
    exact ⟨b, hb.trans hzi⟩
  choose b hb using hbi
  refine ⟨∑ i ∈ S, (inclC i).f (m + 2) (b i), ?_⟩
  rw [map_sum]
  have hterm : ∀ i ∈ S, K.d (m + 2) (m + 1) ((inclC i).f (m + 2) (b i)) =
      (inclC i).f (m + 1) (sigmaProjChain i (m + 1) c) := by
    intro i _
    have hcomm : K.d (m + 2) (m + 1) ((inclC i).f (m + 2) (b i)) =
        (inclC i).f (m + 1) ((ic (Y i)).d (m + 2) (m + 1) (b i)) :=
      congrArg (fun q => q (b i)) ((inclC i).comm (m + 2) (m + 1))
    rw [hcomm, hb i]
  rw [Finset.sum_congr rfl hterm]
  change _ = c
  conv_rhs => rw [integral_chain_finite_representation (m + 1) c]
  have hproj_expand : ∀ i ∈ S, (inclC i).f (m + 1) (sigmaProjChain i (m + 1) c) =
      ∑ s ∈ (integralChainCoordinates W (m + 1) c).support,
        if simplexComp s = i then isg s (integralChainCoordinates W (m + 1) c s) else 0 := by
    intro i _
    conv_lhs => rw [integral_chain_finite_representation (m + 1) c]
    simp only [map_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [sigmaProjChain_generator]
    split_ifs with hsi
    · subst hsi
      have hm := congrArg (fun q => q (integralChainCoordinates W (m + 1) c s))
        (integralSingularGenerator_map (liftSimplex s) ⟨@Sigma.mk ι Y (simplexComp s), continuous_sigmaMk⟩)
      change (inclC (simplexComp s)).f (m + 1) (isg (liftSimplex s) _) = _ at hm
      rw [hm, sigmaMk_comp_liftSimplex]
    · rw [map_zero]
  rw [Finset.sum_congr rfl hproj_expand, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.sum_ite_eq S (simplexComp s)]
  rw [if_pos (Finset.mem_image_of_mem simplexComp hs)]

-- 3. One-step cell attachment H_2 isomorphism

lemma isZero_of_exact_isZero {A B C : ModuleCat.{0} ℤ} {f : A ⟶ B} {g : B ⟶ C}
    {w : f ≫ g = 0} (hEx : (ShortComplex.mk f g w).Exact) (hA : IsZero A) (hC : IsZero C) :
    IsZero B := by
  have hf : f = 0 := hA.eq_of_src f 0
  have hmono : Mono g := hEx.mono_g hf
  have hg : g = 0 := hC.eq_of_tgt g 0
  rw [IsZero.iff_id_eq_zero]
  apply (cancel_mono g).mp
  simp [hg]

lemma attachIncl_H2_isIso (X : Type) [TopologicalSpace X] :
    IsIso (HomologicalComplex.homologyMap
      (integralChainsFunctor.map (TopCat.ofHom (attachInclC X))) 2) := by
  let U := attachU X
  let V := attachV X
  let UV : Set V := (Subtype.val : V → AttachCells X) ⁻¹' U
  -- H_1(V) = H_2(V) = H_3(V) = 0
  have hV_zero : ∀ m : ℕ, IsZero (integralHomology V (m + 1)) := by
    intro m
    have hsum : IsZero (integralHomology (Σ i : AttachIdx X, OpenBall i.1.1) (m + 1)) := by
      refine integralHomology_sigma_isZero m (fun i => ?_)
      have : ContractibleSpace (OpenBall i.1.1) := openBall_contractible i.1.1
      exact integral_contractible_homology_isZero (OpenBall i.1.1) (m + 1) (by omega)
    exact hsum.of_iso (integralHomologyIsoOfHomotopyEquiv (attachVHomeomorph X).toHomotopyEquiv (m + 1))
  -- H_1(UV) = H_2(UV) = 0
  have hUV1 : IsZero (integralHomology UV 1) := by
    have hsum : IsZero (integralHomology (Σ i : AttachIdx X, PuncturedBall i.1.1) 1) := by
      refine integralHomology_sigma_isZero 0 (fun i => ?_)
      have h3 : 3 ≤ i.1.1 := i.1.2
      obtain ⟨k, hk⟩ : ∃ k, i.1.1 = k + 2 := ⟨i.1.1 - 2, by omega⟩
      have he : PuncturedBall i.1.1 ≃ₕ Sphere (k + 2) :=
        hk ▸ puncturedBallHomotopyEquivSphere i.1.1
      exact (integralHomology_sphere_one_isZero k).of_iso (integralHomologyIsoOfHomotopyEquiv he 1)
    exact hsum.of_iso (integralHomologyIsoOfHomotopyEquiv (attachUVHomeomorph X).toHomotopyEquiv 1)
  have hUV2 : IsZero (integralHomology UV 2) := by
    have hsum : IsZero (integralHomology (Σ i : AttachIdx X, PuncturedBall i.1.1) 2) := by
      refine integralHomology_sigma_isZero 1 (fun i => ?_)
      have h3 : 3 ≤ i.1.1 := i.1.2
      obtain ⟨k, hk⟩ : ∃ k, i.1.1 = k + 3 := ⟨i.1.1 - 3, by omega⟩
      have he : PuncturedBall i.1.1 ≃ₕ Sphere (k + 3) :=
        hk ▸ puncturedBallHomotopyEquivSphere i.1.1
      exact (integralHomology_sphere_two_isZero k).of_iso (integralHomologyIsoOfHomotopyEquiv he 2)
    exact hsum.of_iso (integralHomologyIsoOfHomotopyEquiv (attachUVHomeomorph X).toHomotopyEquiv 2)
  -- Pair LES for (V, UV): H_3(V, UV) = 0 and H_2(V, UV) = 0
  let SV := integralPairSequence_shortExact UV
  have hrelV3 : IsZero (integralRelativeHomology UV 3) :=
    isZero_of_exact_isZero (SV.homology_exact₃ 3 2 rfl) (hV_zero 2) hUV2
  have hrelV2 : IsZero (integralRelativeHomology UV 2) :=
    isZero_of_exact_isZero (SV.homology_exact₃ 2 1 rfl) (hV_zero 1) hUV1
  -- Excision: H_3(AttachCells X, U) = 0 and H_2(AttachCells X, U) = 0
  let eExc := integralRelativeMap (⟨Subtype.val, continuous_subtype_val⟩ : C(V, AttachCells X))
    (A := UV) (B := U) (fun _ hb => hb)
  have hExc3 : IsIso (HomologicalComplex.homologyMap eExc 3) :=
    integral_open_cover_excision U V (isOpen_attachU X) (isOpen_attachV X) (attachU_union_attachV X) 3
  have hExc2 : IsIso (HomologicalComplex.homologyMap eExc 2) :=
    integral_open_cover_excision U V (isOpen_attachU X) (isOpen_attachV X) (attachU_union_attachV X) 2
  have hrelU3 : IsZero (integralRelativeHomology U 3) :=
    hrelV3.of_iso (asIso (HomologicalComplex.homologyMap eExc 3)).symm
  have hrelU2 : IsZero (integralRelativeHomology U 2) :=
    hrelV2.of_iso (asIso (HomologicalComplex.homologyMap eExc 2)).symm
  -- Pair LES for (AttachCells X, U): H_2(U) -> H_2(AttachCells X) is Iso
  let SU := integralPairSequence_shortExact U
  have hmonoU : Mono (HomologicalComplex.homologyMap (integralSubspaceChains U) 2) :=
    (SU.homology_exact₁ 3 2 rfl).mono_g (hrelU3.eq_of_src _ _)
  have hepiU : Epi (HomologicalComplex.homologyMap (integralSubspaceChains U) 2) :=
    (SU.homology_exact₂ 2).epi_f (hrelU2.eq_of_tgt _ _)
  have hIsoU : IsIso (HomologicalComplex.homologyMap (integralSubspaceChains U) 2) :=
    isIso_of_mono_of_epi _
  -- Factor attachInclC X = Subtype.val ∘ attachInclU X
  have hIsoInclU : IsIso (HomologicalComplex.homologyMap
      (integralChainsFunctor.map (TopCat.ofHom (attachInclU X))) 2) :=
    show IsIso (integralHomologyIsoOfHomotopyEquiv (attachUHomotopyEquiv X) 2).hom from inferInstance
  have hcomp : TopCat.ofHom (attachInclC X) =
      CategoryStruct.comp (TopCat.ofHom (attachInclU X))
        (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(U, AttachCells X))) := rfl
  rw [hcomp, CategoryTheory.Functor.map_comp, HomologicalComplex.homologyMap_comp]
  have : IsIso (HomologicalComplex.homologyMap
      (integralChainsFunctor.map (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(U, AttachCells X)))) 2) :=
    hIsoU
  exact IsIso.comp_isIso

-- 4. Sequential colimit H_2 isomorphism

def stageTransitionC (M : Type) [TopologicalSpace M] {j m : ℕ} (h : j ≤ m) :
    C(Stage M j, Stage M m) :=
  ⟨stageTransition M h, (isClosedEmbedding_stageTransition M h).continuous⟩

lemma stageTransition_zero_succ (M : Type) [TopologicalSpace M] (j : ℕ) (x : Stage M 0) :
    stageTransition M (Nat.zero_le (j + 1)) x =
      stageStep M j (stageTransition M (Nat.zero_le j) x) := by
  apply stageToColim_injective M (j + 1)
  rw [stageToColim_step, stageToColim_transition, stageToColim_transition]

lemma stageTransition_H2_isIso (M : Type) [TopologicalSpace M] (j : ℕ) :
    IsIso (HomologicalComplex.homologyMap
      (integralChainsFunctor.map (TopCat.ofHom (stageTransitionC M (Nat.zero_le j)))) 2) := by
  induction j with
  | zero =>
    have heq : TopCat.ofHom (stageTransitionC M (Nat.zero_le 0)) = 𝟙 (TopCat.of (Stage M 0)) := by
      ext x; exact stageTransition_add M 0 0 x
    rw [heq, CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id]
    infer_instance
  | succ j ih =>
    have hcomp : TopCat.ofHom (stageTransitionC M (Nat.zero_le (j + 1))) =
        CategoryStruct.comp (TopCat.ofHom (stageTransitionC M (Nat.zero_le j)))
          (TopCat.ofHom (stageStepC M j)) := by
      ext x
      exact stageTransition_zero_succ M j x
    rw [hcomp, CategoryTheory.Functor.map_comp, HomologicalComplex.homologyMap_comp]
    have : IsIso (HomologicalComplex.homologyMap
        (integralChainsFunctor.map (TopCat.ofHom (stageStepC M j))) 2) :=
      attachIncl_H2_isIso (Stage M j)
    exact IsIso.comp_isIso

lemma seqColim_chain_lift (M : Type) [TopologicalSpace M] (q : ℕ)
    (c : (ic (SeqColim M)).X q) :
    ∃ (J : ℕ) (cJ : (ic (Stage M J)).X q),
      (integralChainsFunctor.map (TopCat.ofHom (stageToColimC M J))).f q cJ = c := by
  classical
  let supp := (integralChainCoordinates (SeqColim M) q c).support
  have hlift : ∀ s : C(isp q, SeqColim M),
      ∃ (j : ℕ) (s₀ : C(isp q, Stage M j)), s = (stageToColimC M j).comp s₀ :=
    fun s => seqColim_compact_lift s
  choose js s₀ hs₀ using hlift
  let J := supp.sup js
  let liftJ (s : C(isp q, SeqColim M)) (hs : s ∈ supp) : C(isp q, Stage M J) :=
    (stageTransitionC M (Finset.le_sup (f := js) hs)).comp (s₀ s)
  have hliftJ : ∀ (s : C(isp q, SeqColim M)) (hs : s ∈ supp),
      (stageToColimC M J).comp (liftJ s hs) = s := by
    intro s hs
    ext t
    change stageToColim M J (stageTransition M (Finset.le_sup (f := js) hs) (s₀ s t)) = s t
    rw [stageToColim_transition]
    exact (congrArg (fun f : C(isp q, SeqColim M) => f t) (hs₀ s)).symm
  refine ⟨J, ∑ s ∈ supp.attach, isg (liftJ s.1 s.2) (integralChainCoordinates (SeqColim M) q c s.1), ?_⟩
  rw [map_sum]
  conv_rhs => rw [integral_chain_finite_representation q c]
  rw [← Finset.sum_attach supp (fun s => isg s (integralChainCoordinates (SeqColim M) q c s))]
  apply Finset.sum_congr rfl
  intro s _
  have hm := congrArg (fun f => f (integralChainCoordinates (SeqColim M) q c s.1))
    (integralSingularGenerator_map (liftJ s.1 s.2) (stageToColimC M J))
  change (integralChainsFunctor.map (TopCat.ofHom (stageToColimC M J))).f q
      (isg (liftJ s.1 s.2) _) = isg ((stageToColimC M J).comp (liftJ s.1 s.2)) _ at hm
  rw [hm, hliftJ s.1 s.2]

lemma stageToColim_chain_injective (M : Type) [TopologicalSpace M] (J q : ℕ) :
    Function.Injective ((integralChainsFunctor.map (TopCat.ofHom (stageToColimC M J))).f q) := by
  have : Mono (TopCat.ofHom (stageToColimC M J)) :=
    (TopCat.mono_iff_injective _).mpr (stageToColim_injective M J)
  have : Mono (integralChainsFunctor.map (TopCat.ofHom (stageToColimC M J))) := inferInstance
  exact (ModuleCat.mono_iff_injective _).mp inferInstance

lemma stageToColim0_H2_isIso (M : Type) [TopologicalSpace M] :
    IsIso (HomologicalComplex.homologyMap
      (integralChainsFunctor.map (TopCat.ofHom (stageToColimC M 0))) 2) := by
  let K := ic (SeqColim M)
  let L := ic (Stage M 0)
  let f := integralChainsFunctor.map (TopCat.ofHom (stageToColimC M 0))
  have hfactor : ∀ J : ℕ,
      f = CategoryStruct.comp
        (integralChainsFunctor.map (TopCat.ofHom (stageTransitionC M (Nat.zero_le J))))
        (integralChainsFunctor.map (TopCat.ofHom (stageToColimC M J))) := by
    intro J
    have htop : TopCat.ofHom (stageToColimC M 0) =
        CategoryStruct.comp (TopCat.ofHom (stageTransitionC M (Nat.zero_le J)))
          (TopCat.ofHom (stageToColimC M J)) := by
      ext x
      exact (stageToColim_transition M (Nat.zero_le J) x).symm
    change integralChainsFunctor.map (TopCat.ofHom (stageToColimC M 0)) = _
    rw [htop, CategoryTheory.Functor.map_comp]
  have hinj : Function.Injective (HomologicalComplex.homologyMap f 2) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (L.homologyπ 2)).mp inferInstance y
    have hz0 : K.homologyπ 2 (HomologicalComplex.cyclesMap f 2 z) = 0 := by
      have hnat : HomologicalComplex.homologyMap f 2 (L.homologyπ 2 z) =
          K.homologyπ 2 (HomologicalComplex.cyclesMap f 2 z) :=
        congrArg (fun q => q z) (HomologicalComplex.homologyπ_naturality (φ := f) (i := 2))
      exact hnat.symm.trans hy
    obtain ⟨b, hb⟩ := (integralHomologyπ_eq_zero_iff K 2 _).mp hz0
    obtain ⟨J, bJ, hbJ⟩ := seqColim_chain_lift M 3 b
    let tJ := integralChainsFunctor.map (TopCat.ofHom (stageTransitionC M (Nat.zero_le J)))
    let ιJ := integralChainsFunctor.map (TopCat.ofHom (stageToColimC M J))
    have hcomp_eq : f = CategoryStruct.comp tJ ιJ := hfactor J
    have hbJ_d : (ic (Stage M J)).d 3 2 bJ = (ic (Stage M J)).iCycles 2 (HomologicalComplex.cyclesMap tJ 2 z) := by
      apply stageToColim_chain_injective M J 2
      have hcomm : K.d 3 2 (ιJ.f 3 bJ) = ιJ.f 2 ((ic (Stage M J)).d 3 2 bJ) :=
        congrArg (fun q => q bJ) (ιJ.comm 3 2)
      rw [← hcomm, hbJ, hb]
      have hi1 : K.iCycles 2 (HomologicalComplex.cyclesMap f 2 z) = f.f 2 (L.iCycles 2 z) :=
        congrArg (fun q => q z) (HomologicalComplex.cyclesMap_i f 2)
      have hi2 : (ic (Stage M J)).iCycles 2 (HomologicalComplex.cyclesMap tJ 2 z) = tJ.f 2 (L.iCycles 2 z) :=
        congrArg (fun q => q z) (HomologicalComplex.cyclesMap_i tJ 2)
      rw [hi1, hi2, hcomp_eq]
      rfl
    have hzJ0 : (ic (Stage M J)).homologyπ 2 (HomologicalComplex.cyclesMap tJ 2 z) = 0 :=
      (integralHomologyπ_eq_zero_iff (ic (Stage M J)) 2 _).mpr ⟨bJ, hbJ_d⟩
    have hnatJ : HomologicalComplex.homologyMap tJ 2 (L.homologyπ 2 z) =
        (ic (Stage M J)).homologyπ 2 (HomologicalComplex.cyclesMap tJ 2 z) :=
      congrArg (fun q => q z) (HomologicalComplex.homologyπ_naturality (φ := tJ) (i := 2))
    have htJ0 : HomologicalComplex.homologyMap tJ 2 (L.homologyπ 2 z) = 0 := hnatJ.trans hzJ0
    have : IsIso (HomologicalComplex.homologyMap tJ 2) := stageTransition_H2_isIso M J
    have htJ_inj : Function.Injective (HomologicalComplex.homologyMap tJ 2) :=
      (ModuleCat.mono_iff_injective _).mp inferInstance
    exact htJ_inj (htJ0.trans (map_zero _).symm)
  have hsurj : Function.Surjective (HomologicalComplex.homologyMap f 2) := by
    intro y
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ 2)).mp inferInstance y
    obtain ⟨J, cJ, hcJ⟩ := seqColim_chain_lift M 2 (K.iCycles 2 z)
    let tJ := integralChainsFunctor.map (TopCat.ofHom (stageTransitionC M (Nat.zero_le J)))
    let ιJ := integralChainsFunctor.map (TopCat.ofHom (stageToColimC M J))
    have hcomp_eq : f = CategoryStruct.comp tJ ιJ := hfactor J
    have hcJd : ((ic (Stage M J)).sc 2).g cJ = 0 := by
      change (ic (Stage M J)).d 2 ((ComplexShape.down ℕ).next 2) cJ = 0
      have hnext : (ComplexShape.down ℕ).next 2 = 1 := (ComplexShape.down ℕ).next_eq' rfl
      rw [hnext]
      apply stageToColim_chain_injective M J 1
      have hcomm : K.d 2 1 (ιJ.f 2 cJ) = ιJ.f 1 ((ic (Stage M J)).d 2 1 cJ) :=
        congrArg (fun q => q cJ) (ιJ.comm 2 1)
      rw [← hcomm, hcJ, map_zero]
      exact congrArg (fun q => q z) (K.iCycles_d 2 1)
    let zJ : (ic (Stage M J)).cycles 2 := ((ic (Stage M J)).sc 2).cyclesMk cJ hcJd
    have hzJ : (ic (Stage M J)).iCycles 2 zJ = cJ := ((ic (Stage M J)).sc 2).i_cyclesMk cJ hcJd
    have hzmap : HomologicalComplex.cyclesMap ιJ 2 zJ = z := by
      apply (ModuleCat.mono_iff_injective (K.iCycles 2)).mp inferInstance
      have hi : K.iCycles 2 (HomologicalComplex.cyclesMap ιJ 2 zJ) =
          ιJ.f 2 ((ic (Stage M J)).iCycles 2 zJ) :=
        congrArg (fun q => q zJ) (HomologicalComplex.cyclesMap_i ιJ 2)
      rw [hi, hzJ, hcJ]
    have : IsIso (HomologicalComplex.homologyMap tJ 2) := stageTransition_H2_isIso M J
    obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective (HomologicalComplex.homologyMap tJ 2)).mp
      inferInstance ((ic (Stage M J)).homologyπ 2 zJ)
    refine ⟨x, ?_⟩
    rw [hcomp_eq, HomologicalComplex.homologyMap_comp]
    change HomologicalComplex.homologyMap ιJ 2 (HomologicalComplex.homologyMap tJ 2 x) = _
    rw [hx]
    have hnat : HomologicalComplex.homologyMap ιJ 2 ((ic (Stage M J)).homologyπ 2 zJ) =
        K.homologyπ 2 (HomologicalComplex.cyclesMap ιJ 2 zJ) :=
      congrArg (fun q => q zJ) (HomologicalComplex.homologyπ_naturality (φ := ιJ) (i := 2))
    rw [hnat, hzmap]
  have : Mono (HomologicalComplex.homologyMap f 2) := (ModuleCat.mono_iff_injective _).mpr hinj
  have : Epi (HomologicalComplex.homologyMap f 2) := (ModuleCat.epi_iff_surjective _).mpr hsurj
  exact isIso_of_mono_of_epi _

-- 5. Bridge from ULift.{0} ℤ to ℤ in ModuleCat.{0} ℤ

def uliftIntIso : integralCoefficient.{0} ≅ ModuleCat.of ℤ ℤ where
  hom := ModuleCat.ofHom { toFun := ULift.down, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  inv := ModuleCat.ofHom { toFun := ULift.up, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

lemma stageToColim0_F2_isIso (M : Type) [TopologicalSpace M] :
    IsIso (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
      (TopCat.ofHom (stageToColimC M 0))) := by
  let F := singularHomologyFunctor (ModuleCat.{0} ℤ) 2
  let α : F.obj integralCoefficient.{0} ≅ F.obj (ModuleCat.of ℤ ℤ) := F.mapIso uliftIntIso
  let g : TopCat.of M ⟶ TopCat.of (SeqColim M) := TopCat.ofHom (stageToColimC M 0)
  have h1 : IsIso ((F.obj integralCoefficient.{0}).map g) := stageToColim0_H2_isIso M
  have hnat : CategoryStruct.comp ((F.obj integralCoefficient.{0}).map g) (α.hom.app (TopCat.of (SeqColim M))) =
      CategoryStruct.comp (α.hom.app (TopCat.of M)) ((F.obj (ModuleCat.of ℤ ℤ)).map g) :=
    α.hom.naturality g
  have h2 : (F.obj (ModuleCat.of ℤ ℤ)).map g =
      CategoryStruct.comp (α.inv.app (TopCat.of M))
        (CategoryStruct.comp ((F.obj integralCoefficient.{0}).map g) (α.hom.app (TopCat.of (SeqColim M)))) := by
    rw [hnat, ← Category.assoc]
    have hinv : CategoryStruct.comp (α.inv.app (TopCat.of M)) (α.hom.app (TopCat.of M)) = 𝟙 _ :=
      congrArg (fun t => t.app (TopCat.of M)) α.inv_hom_id
    rw [hinv, Category.id_comp]
  change IsIso ((F.obj (ModuleCat.of ℤ ℤ)).map g)
  rw [h2]
  have : IsIso (α.inv.app (TopCat.of M)) := inferInstance
  have : IsIso (α.hom.app (TopCat.of (SeqColim M))) := inferInstance
  exact IsIso.comp_isIso

end PostnikovBridge

end

end OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_373281_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro M _ _ _ _ _ _ _
  refine ⟨OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H1.ScratchTopo.SeqColim M,
    inferInstance,
    OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H1.ScratchTopo.simplyConnectedSpace_seqColim M,
    OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H1.ScratchTopo.stageToColimC M 0,
    fun n hn g => OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H1.ScratchTopo.seqColim_sphere_nullhomotopic M n hn g,
    OMA.P_mo_373281_R1_H3_R1_H2_R1_H2_R1_H1.PostnikovBridge.stageToColim0_F2_isIso M⟩
