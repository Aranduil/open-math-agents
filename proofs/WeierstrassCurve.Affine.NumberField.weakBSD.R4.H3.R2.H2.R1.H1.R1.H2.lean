import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R2_H2_R1_H1_R1
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.RepresentationTheory.Homological.ContCohomology.LowDegree

/-
Restriction-corestriction annihilation on the Tate-Shafarevich group `Ш(E/K) → Ш(E/L)`
for any elliptic curve `E` over a number field `K` and any finite extension of number
fields `L / K` (`2 < Module.finrank ℚ K`), proving
`WeierstrassCurve.Affine.NumberField.weakBSD.R4.H3.R2.H2.R1.H1.R1.H2`.

1. Explicit degree-1 continuous group cohomology `H¹(G, A)` via `LeftHomologyData` on
   homogeneous cochains (`complexH1Mk`), inner-conjugation invariance (`map_conj_eq_id`),
   and vanishing transport along conjugation-commuting restriction squares.
2. Compatibility of `E.galoisRepresentation` under base change `K → L`, continuous
   completion embeddings at all infinite (`InfinitePlace.comap`) and finite
   (`HeightOneSpectrum`, via `valuationSubringAtPrime_eq_valuationSubring`) places,
   yielding `resShaHom : E.tateShafarevich →+ (E⁄L).tateShafarevich`.
3. Open finite-index subgroup `H = range (map (algebraMap K L)) ≤ G_K` (via Krull
   topology and compactness of `G_K`) and explicit coset-averaging coboundary on
   `G_K ⧸ H` showing `a • x = 0` for all `x ∈ (resShaHom E K L).ker` with
   `a = Fintype.card (G_K ⧸ H) > 0`.

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.ShaResCorSub2

open CategoryTheory TopRep ContRepresentation ContinuousCohomology
open scoped Classical BigOperators

/- ============================================================================
Section 1: Explicit 1-Cocycle / 1-Coboundary Description of H¹ and Conjugation
============================================================================ -/

section AbstractComplexH1

universe u v

variable {k : Type u} [Ring k] [TopologicalSpace k]

private noncomputable def complexD01Lift (C : CochainComplex (TopModuleCat.{v} k) ℕ) :
    C.X 0 ⟶ TopModuleCat.ker (C.d 1 2) :=
  TopModuleCat.ofHom <|
    (C.d 0 1).hom.codRestrict (C.d 1 2).hom.ker fun α => by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        ← ConcreteCategory.comp_apply (C.d 0 1) (C.d 1 2),
        HomologicalComplex.d_comp_d, TopModuleCat.hom_zero_apply]

private noncomputable def complexH1LeftData (C : CochainComplex (TopModuleCat.{v} k) ℕ) :
    (C.sc' 0 1 2).LeftHomologyData where
  K := TopModuleCat.ker (C.d 1 2)
  H := TopModuleCat.coker (complexD01Lift C)
  i := TopModuleCat.kerι (C.d 1 2)
  π := TopModuleCat.cokerπ (complexD01Lift C)
  wi := TopModuleCat.kerι_comp _
  hi := TopModuleCat.isLimitKer _
  wπ := TopModuleCat.comp_cokerπ _
  hπ := TopModuleCat.isColimitCoker _

private noncomputable def complexH1Iso (C : CochainComplex (TopModuleCat.{v} k) ℕ) :
    C.homology 1 ≅ (complexH1LeftData C).H :=
  (C.homologyIsoSc' 0 1 2 (by simp) (by simp)).trans
    ((C.sc' 0 1 2).leftHomologyIso.symm.trans (complexH1LeftData C).leftHomologyIso)

private noncomputable def complexH1Mk (C : CochainComplex (TopModuleCat.{v} k) ℕ) :
    (C.d 1 2).hom.ker →+ C.homology 1 :=
  (CategoryStruct.comp (complexH1LeftData C).π (complexH1Iso C).inv).hom.toAddMonoidHom

private noncomputable def complexCocycleMap {C₁ C₂ : CochainComplex (TopModuleCat.{v} k) ℕ}
    (F : C₁ ⟶ C₂) (σ : (C₁.d 1 2).hom.ker) : (C₂.d 1 2).hom.ker :=
  ⟨(F.f 1).hom σ.1, by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
      ← ConcreteCategory.comp_apply (F.f 1) (C₂.d 1 2),
      F.comm 1 2, ConcreteCategory.comp_apply]
    have hσ : (C₁.d 1 2).hom σ.1 = 0 := σ.2
    change (F.f 2).hom ((C₁.d 1 2).hom σ.1) = 0
    rw [hσ, map_zero]⟩

private lemma complexH1Mk_surjective (C : CochainComplex (TopModuleCat.{v} k) ℕ) :
    Function.Surjective (complexH1Mk C) := by
  intro x
  obtain ⟨σ, hσ⟩ := TopModuleCat.cokerπ_surjective (complexD01Lift C) ((complexH1Iso C).hom x)
  refine ⟨σ, ?_⟩
  change (complexH1Iso C).inv.hom ((TopModuleCat.cokerπ (complexD01Lift C)).hom σ) = x
  rw [hσ]
  exact congrArg (fun f : C.homology 1 ⟶ C.homology 1 => f.hom x) (complexH1Iso C).hom_inv_id

private lemma complexH1Mk_eq_zero_iff (C : CochainComplex (TopModuleCat.{v} k) ℕ)
    (σ : (C.d 1 2).hom.ker) :
    complexH1Mk C σ = 0 ↔ ∃ α : C.X 0, (C.d 0 1).hom α = σ.1 := by
  have hinj : Function.Injective (complexH1Iso C).inv.hom := by
    intro x y hxy
    have h1 := congrArg (complexH1Iso C).hom.hom hxy
    have h2 : CategoryStruct.comp (complexH1Iso C).inv (complexH1Iso C).hom = 𝟙 _ :=
      (complexH1Iso C).inv_hom_id
    simpa [← ConcreteCategory.comp_apply, h2] using h1
  change (complexH1Iso C).inv.hom ((complexH1LeftData C).π.hom σ) = 0 ↔ _
  rw [show (0 : C.homology 1) = (complexH1Iso C).inv.hom 0 from (map_zero _).symm, hinj.eq_iff]
  change (TopModuleCat.cokerπ (complexD01Lift C)).hom σ = 0 ↔ _
  have hmk : (TopModuleCat.cokerπ (complexD01Lift C)).hom σ = 0 ↔
      σ ∈ (complexD01Lift C).hom.toLinearMap.range :=
    Submodule.Quotient.mk_eq_zero _
  rw [hmk, LinearMap.mem_range]
  constructor
  · rintro ⟨α, hα⟩
    exact ⟨α, congrArg Subtype.val hα⟩
  · rintro ⟨α, hα⟩
    exact ⟨α, Subtype.ext hα⟩

private lemma complexH1Mk_map {C₁ C₂ : CochainComplex (TopModuleCat.{v} k) ℕ}
    (F : C₁ ⟶ C₂) (σ : (C₁.d 1 2).hom.ker) :
    (HomologicalComplex.homologyMap F 1).hom (complexH1Mk C₁ σ) =
      complexH1Mk C₂ (complexCocycleMap F σ) := by
  let S₁ := C₁.sc' 0 1 2
  let S₂ := C₂.sc' 0 1 2
  let ψ : S₁ ⟶ S₂ := (HomologicalComplex.shortComplexFunctor' _ _ 0 1 2).map F
  let γ := ShortComplex.leftHomologyMapData ψ (complexH1LeftData C₁) (complexH1LeftData C₂)
  have hcomm_hom :
      CategoryStruct.comp (HomologicalComplex.homologyMap F 1) (complexH1Iso C₂).hom =
        CategoryStruct.comp (complexH1Iso C₁).hom γ.φH := by
    have h1 :
        CategoryStruct.comp (HomologicalComplex.homologyMap F 1)
          (C₂.homologyIsoSc' 0 1 2 (by simp) (by simp)).hom =
        CategoryStruct.comp (C₁.homologyIsoSc' 0 1 2 (by simp) (by simp)).hom
          (ShortComplex.homologyMap ψ) := by
      rw [← cancel_epi (C₁.homologyπ 1)]
      rw [← Category.assoc, HomologicalComplex.homologyπ_naturality, Category.assoc,
        HomologicalComplex.π_homologyIsoSc'_hom, ← Category.assoc,
        HomologicalComplex.π_homologyIsoSc'_hom_assoc]
      have hc : CategoryStruct.comp (HomologicalComplex.cyclesMap F 1)
          (C₂.cyclesIsoSc' 0 1 2 (by simp) (by simp)).hom =
          CategoryStruct.comp (C₁.cyclesIsoSc' 0 1 2 (by simp) (by simp)).hom
            (ShortComplex.cyclesMap ψ) := by
        rw [← cancel_mono S₂.iCycles, Category.assoc, Category.assoc, ShortComplex.cyclesMap_i]
        have hi₁ : CategoryStruct.comp (C₁.cyclesIsoSc' 0 1 2 (by simp) (by simp)).hom
            S₁.iCycles = C₁.iCycles 1 :=
          HomologicalComplex.cyclesIsoSc'_hom_iCycles C₁ 0 1 2 (by simp) (by simp)
        have hi₂ : CategoryStruct.comp (C₂.cyclesIsoSc' 0 1 2 (by simp) (by simp)).hom
            S₂.iCycles = C₂.iCycles 1 :=
          HomologicalComplex.cyclesIsoSc'_hom_iCycles C₂ 0 1 2 (by simp) (by simp)
        rw [hi₂, ← Category.assoc, hi₁]
        exact HomologicalComplex.cyclesMap_i F 1
      rw [← Category.assoc, hc, Category.assoc, ← ShortComplex.homologyπ_naturality, Category.assoc]
    have h2 : CategoryStruct.comp (ShortComplex.homologyMap ψ) S₂.leftHomologyIso.inv =
        CategoryStruct.comp S₁.leftHomologyIso.inv (ShortComplex.leftHomologyMap ψ) :=
      (ShortComplex.leftHomologyIso_inv_naturality ψ).symm
    have hiso1 : (complexH1Iso C₁).hom =
        CategoryStruct.comp (C₁.homologyIsoSc' 0 1 2 (by simp) (by simp)).hom
          (CategoryStruct.comp S₁.leftHomologyIso.inv (complexH1LeftData C₁).leftHomologyIso.hom) := by
      simp [complexH1Iso, S₁]
    have hiso2 : (complexH1Iso C₂).hom =
        CategoryStruct.comp (C₂.homologyIsoSc' 0 1 2 (by simp) (by simp)).hom
          (CategoryStruct.comp S₂.leftHomologyIso.inv (complexH1LeftData C₂).leftHomologyIso.hom) := by
      simp [complexH1Iso, S₂]
    rw [hiso1, hiso2]
    calc
      CategoryStruct.comp (HomologicalComplex.homologyMap F 1)
          (CategoryStruct.comp (C₂.homologyIsoSc' 0 1 2 (by simp) (by simp)).hom
            (CategoryStruct.comp S₂.leftHomologyIso.inv (complexH1LeftData C₂).leftHomologyIso.hom))
          = CategoryStruct.comp
              (CategoryStruct.comp (HomologicalComplex.homologyMap F 1)
                (C₂.homologyIsoSc' 0 1 2 (by simp) (by simp)).hom)
              (CategoryStruct.comp S₂.leftHomologyIso.inv (complexH1LeftData C₂).leftHomologyIso.hom) := by
              simp [Category.assoc]
      _ = CategoryStruct.comp (C₁.homologyIsoSc' 0 1 2 (by simp) (by simp)).hom
            (CategoryStruct.comp
              (CategoryStruct.comp (ShortComplex.homologyMap ψ) S₂.leftHomologyIso.inv)
              (complexH1LeftData C₂).leftHomologyIso.hom) := by
              rw [h1, Category.assoc, Category.assoc]
      _ = CategoryStruct.comp (C₁.homologyIsoSc' 0 1 2 (by simp) (by simp)).hom
            (CategoryStruct.comp S₁.leftHomologyIso.inv
              (CategoryStruct.comp (ShortComplex.leftHomologyMap ψ)
                (complexH1LeftData C₂).leftHomologyIso.hom)) := by
              rw [h2, Category.assoc]
      _ = CategoryStruct.comp
            (CategoryStruct.comp (C₁.homologyIsoSc' 0 1 2 (by simp) (by simp)).hom
              (CategoryStruct.comp S₁.leftHomologyIso.inv
                (complexH1LeftData C₁).leftHomologyIso.hom)) γ.φH := by
              rw [γ.leftHomologyMap_comm]
              simp [Category.assoc]
  have hπ_comm :
      CategoryStruct.comp (complexH1LeftData C₁).π
        (CategoryStruct.comp (complexH1Iso C₁).inv (HomologicalComplex.homologyMap F 1)) =
        CategoryStruct.comp γ.φK
          (CategoryStruct.comp (complexH1LeftData C₂).π (complexH1Iso C₂).inv) := by
    have hinv : CategoryStruct.comp (complexH1Iso C₁).inv (HomologicalComplex.homologyMap F 1) =
        CategoryStruct.comp γ.φH (complexH1Iso C₂).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← hcomm_hom, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    rw [hinv, ← Category.assoc, γ.commπ, Category.assoc]
  have hval := congrArg (fun m : (complexH1LeftData C₁).K ⟶ C₂.homology 1 => m.hom σ) hπ_comm
  have hφK_val : ((γ.φK).hom σ).1 = (F.f 1).hom σ.1 :=
    congrArg (fun m : (complexH1LeftData C₁).K ⟶ S₂.X₂ => m.hom σ) γ.commi
  have hφK_eq : (γ.φK).hom σ = complexCocycleMap F σ := Subtype.ext hφK_val
  change (HomologicalComplex.homologyMap F 1).hom
      ((complexH1Iso C₁).inv.hom ((complexH1LeftData C₁).π.hom σ)) =
    (complexH1Iso C₂).inv.hom ((complexH1LeftData C₂).π.hom (complexCocycleMap F σ))
  rw [← hφK_eq]
  exact hval

end AbstractComplexH1

section ContCohomologyH1

universe u v

variable {k : Type u} [Ring k] [TopologicalSpace k]
variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private noncomputable def h1Mk (A : TopRep k G) :
    ((homogeneousCochains A).d 1 2).hom.ker →+ continuousCohomology 1 A :=
  complexH1Mk (homogeneousCochains A)

private lemma h1Mk_surjective (A : TopRep k G) : Function.Surjective (h1Mk A) :=
  complexH1Mk_surjective (homogeneousCochains A)

private lemma h1Mk_eq_zero_iff (A : TopRep k G)
    (σ : ((homogeneousCochains A).d 1 2).hom.ker) :
    h1Mk A σ = 0 ↔
      ∃ α : (homogeneousCochains A).X 0, ((homogeneousCochains A).d 0 1).hom α = σ.1 :=
  complexH1Mk_eq_zero_iff (homogeneousCochains A) σ

private lemma map_h1Mk {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {A : TopRep k G} {B : TopRep k H} (φ : H →ₜ* G) (f : res φ A ⟶ B)
    (σ : ((homogeneousCochains A).d 1 2).hom.ker) :
    (ContinuousCohomology.map φ f 1).hom (h1Mk A σ) =
      h1Mk B (complexCocycleMap (cochainsMap φ f) σ) :=
  complexH1Mk_map (cochainsMap φ f) σ

private def cochain0Mk (A : TopRep k G) (f : C(G, A))
    (hf : f ∈ (resolutionX A 1).ρ.invariants) : (homogeneousCochains A).X 0 :=
  (⟨f, hf⟩ : (resolutionX A 1).ρ.invariants)

private lemma cochain0_invariant (A : TopRep k G)
    (α : (homogeneousCochains A).X 0) (g x : G) :
    A.ρ g (α.1 (g⁻¹ * x)) = α.1 x := by
  have h := DFunLike.ext_iff.1 (α.2 g) x
  simpa [ContRepresentation.coind₁_apply_apply] using h

private lemma cochain0_apply (A : TopRep k G)
    (α : (homogeneousCochains A).X 0) (g : G) :
    α.1 g = A.ρ g (α.1 1) := by
  simpa using (cochain0_invariant A α g g).symm

private lemma cochain1_invariant (A : TopRep k G)
    (σ : (homogeneousCochains A).X 1) (g x y : G) :
    A.ρ g (σ.1 (g⁻¹ * x) (g⁻¹ * y)) = σ.1 x y := by
  have h := DFunLike.ext_iff.1 (DFunLike.ext_iff.1 (σ.2 g) x) y
  simpa [ContRepresentation.coind₁_apply_apply] using h

private lemma d01_apply (A : TopRep k G)
    (α : (homogeneousCochains A).X 0) (g₁ g₂ : G) :
    (((homogeneousCochains A).d 0 1).hom α).1 g₁ g₂ = α.1 g₂ - α.1 g₁ := by
  rw [homogeneousCochains.d_apply]
  simp [TopRep.d_succ, TopRep.d_zero, TopRep.hom_sub, ContIntertwiningMap.sub_apply]

private lemma d12_apply (A : TopRep k G)
    (σ : (homogeneousCochains A).X 1) (g₀ g₁ g₂ : G) :
    (((homogeneousCochains A).d 1 2).hom σ).1 g₀ g₁ g₂ =
      σ.1 g₁ g₂ - (σ.1 g₀ g₂ - σ.1 g₀ g₁) := by
  rw [homogeneousCochains.d_apply]
  simp [TopRep.d_succ, TopRep.d_zero, TopRep.hom_sub, ContIntertwiningMap.sub_apply]

private lemma cocycle1_add (A : TopRep k G)
    (σ : ((homogeneousCochains A).d 1 2).hom.ker) (g₀ g₁ g₂ : G) :
    σ.1.1 g₀ g₁ + σ.1.1 g₁ g₂ = σ.1.1 g₀ g₂ := by
  have h0 : (((homogeneousCochains A).d 1 2).hom σ.1).1 g₀ g₁ g₂ = 0 := by
    have hσ : ((homogeneousCochains A).d 1 2).hom σ.1 = 0 := σ.2
    rw [hσ]; rfl
  rw [d12_apply] at h0
  have h1 : σ.1.1 g₁ g₂ = σ.1.1 g₀ g₂ - σ.1.1 g₀ g₁ := sub_eq_zero.mp h0
  rw [h1, add_sub_cancel]

private def conjHom (γ : G) : G →ₜ* G where
  toFun g := γ * g * γ⁻¹
  map_one' := by simp
  map_mul' a b := by group
  continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const

private def actHom (A : TopRep k G) (γ : G) : res (conjHom γ) A ⟶ A :=
  TopRep.ofHom
    { toContinuousLinearMap := A.ρ γ⁻¹
      isIntertwining' := fun g => by
        ext x
        change (A.ρ γ⁻¹ * A.ρ (γ * g * γ⁻¹)) x = (A.ρ g * A.ρ γ⁻¹) x
        rw [← map_mul, ← map_mul]
        congr 2
        group }

private lemma map_conj_eq_id (A : TopRep k G)
    (hcont : ∀ x : A, Continuous (fun g : G => A.ρ g x)) (γ : G) :
    (ContinuousCohomology.map (conjHom γ) (actHom A γ) 1).hom =
      ContinuousLinearMap.id k (continuousCohomology 1 A) := by
  ext x
  obtain ⟨σ, rfl⟩ := h1Mk_surjective A x
  rw [map_h1Mk, ContinuousLinearMap.id_apply]
  rw [← sub_eq_zero, ← map_sub, h1Mk_eq_zero_iff]
  let v₀ : A := σ.1.1 1 γ⁻¹
  let α₀ : C(G, A) := ⟨fun g => A.ρ g v₀, hcont v₀⟩
  have hα₀ : α₀ ∈ (resolutionX A 1).ρ.invariants := by
    rw [ContRepresentation.mem_invariants]
    intro g
    ext y
    change (A.ρ g * A.ρ (g⁻¹ * y)) v₀ = A.ρ y v₀
    rw [← map_mul]
    simp
  refine ⟨cochain0Mk A α₀ hα₀, ?_⟩
  refine Subtype.ext (ContinuousMap.ext fun g₁ => ContinuousMap.ext fun g₂ => ?_)
  rw [d01_apply]
  change A.ρ g₂ (σ.1.1 1 γ⁻¹) - A.ρ g₁ (σ.1.1 1 γ⁻¹) =
    A.ρ γ⁻¹ (σ.1.1 (γ * g₁ * γ⁻¹) (γ * g₂ * γ⁻¹)) - σ.1.1 g₁ g₂
  have hinv_γ : A.ρ γ⁻¹ (σ.1.1 (γ * g₁ * γ⁻¹) (γ * g₂ * γ⁻¹)) =
      σ.1.1 (g₁ * γ⁻¹) (g₂ * γ⁻¹) := by
    have h := cochain1_invariant A σ.1 γ⁻¹ (g₁ * γ⁻¹) (g₂ * γ⁻¹)
    simpa [mul_assoc] using h
  have hinv₁ : A.ρ g₁ (σ.1.1 1 γ⁻¹) = σ.1.1 g₁ (g₁ * γ⁻¹) := by
    have h := cochain1_invariant A σ.1 g₁ g₁ (g₁ * γ⁻¹)
    simpa [mul_assoc] using h
  have hinv₂ : A.ρ g₂ (σ.1.1 1 γ⁻¹) = σ.1.1 g₂ (g₂ * γ⁻¹) := by
    have h := cochain1_invariant A σ.1 g₂ g₂ (g₂ * γ⁻¹)
    simpa [mul_assoc] using h
  rw [hinv_γ, hinv₁, hinv₂]
  have hc1 := cocycle1_add A σ g₁ (g₁ * γ⁻¹) (g₂ * γ⁻¹)
  have hc2 := cocycle1_add A σ g₁ g₂ (g₂ * γ⁻¹)
  have heq : σ.1.1 g₁ (g₁ * γ⁻¹) + σ.1.1 (g₁ * γ⁻¹) (g₂ * γ⁻¹) =
      σ.1.1 g₁ g₂ + σ.1.1 g₂ (g₂ * γ⁻¹) := hc1.trans hc2.symm
  rw [sub_eq_sub_iff_add_eq_add]
  simpa [add_comm] using heq.symm

private lemma map_eq_of_hom_eq {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {A : TopRep k G} {B : TopRep k H}
    {φ₁ φ₂ : H →ₜ* G} (hφ : φ₁ = φ₂) {f₁ : res φ₁ A ⟶ B} {f₂ : res φ₂ A ⟶ B}
    (hf : ∀ x : A, f₁.hom x = f₂.hom x) :
    ContinuousCohomology.map φ₁ f₁ 1 = ContinuousCohomology.map φ₂ f₂ 1 := by
  subst hφ
  congr 1
  ext x
  exact hf x

private lemma vanish_of_conj_square
    {G₁ G₂ G₃ G₄ : Type v}
    [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    [Group G₃] [TopologicalSpace G₃] [IsTopologicalGroup G₃]
    [Group G₄] [TopologicalSpace G₄] [IsTopologicalGroup G₄]
    {A : TopRep k G₁} {B : TopRep k G₂}
    (hcont : ∀ P : A, Continuous (fun g : G₁ => A.ρ g P))
    (φ_K : G₂ →ₜ* G₁) (pt : res φ_K A ⟶ B)
    (φ_w : G₄ →ₜ* G₂) (φ_v : G₃ →ₜ* G₁) (φ_ψ : G₄ →ₜ* G₃)
    (γ : G₁) (hφ_eq : φ_K.comp φ_w = ((conjHom γ).comp φ_v).comp φ_ψ)
    {x : continuousCohomology 1 A}
    (hx_v : (ContinuousCohomology.map φ_v (𝟙 _) 1).hom x = 0) :
    (ContinuousCohomology.map φ_w (𝟙 _) 1).hom
      ((ContinuousCohomology.map φ_K pt 1).hom x) = 0 := by
  let gRep : res φ_ψ (res φ_v A) ⟶ res φ_w B :=
    TopRep.ofHom
      { toContinuousLinearMap := pt.hom.toContinuousLinearMap.comp (A.ρ γ)
        isIntertwining' := fun σ => by
          ext P
          change pt.hom (A.ρ γ (A.ρ (φ_v (φ_ψ σ)) P)) =
            B.ρ (φ_w σ) (pt.hom (A.ρ γ P))
          rw [← TopRep.hom_comm_apply pt (φ_w σ)]
          congr 1
          change (A.ρ γ * A.ρ (φ_v (φ_ψ σ))) P = (A.ρ (φ_K (φ_w σ)) * A.ρ γ) P
          rw [← map_mul, ← map_mul]
          have hconj : φ_K (φ_w σ) = γ * φ_v (φ_ψ σ) * γ⁻¹ :=
            congrArg (fun m => m σ) hφ_eq
          rw [hconj]
          congr 2
          group }
  have hmaps :
      CategoryStruct.comp (ContinuousCohomology.map φ_K pt 1)
        (ContinuousCohomology.map φ_w (𝟙 _) 1) =
      CategoryStruct.comp (ContinuousCohomology.map (conjHom γ) (actHom A γ) 1)
        (CategoryStruct.comp (ContinuousCohomology.map φ_v (𝟙 _) 1)
          (ContinuousCohomology.map φ_ψ gRep 1)) := by
    rw [← ContinuousCohomology.map_comp, ← Category.assoc, ← ContinuousCohomology.map_comp,
      ← ContinuousCohomology.map_comp]
    refine map_eq_of_hom_eq hφ_eq fun P => ?_
    change pt.hom P = pt.hom ((A.ρ γ * A.ρ γ⁻¹) P)
    rw [← map_mul]
    simp
  have happ := congrArg (fun m : continuousCohomology 1 A ⟶ _ => m.hom x) hmaps
  change (CategoryStruct.comp (ContinuousCohomology.map φ_K pt 1)
    (ContinuousCohomology.map φ_w (𝟙 _) 1)).hom x = 0
  rw [happ]
  change (ContinuousCohomology.map φ_ψ gRep 1).hom
    ((ContinuousCohomology.map φ_v (𝟙 _) 1).hom
      ((ContinuousCohomology.map (conjHom γ) (actHom A γ) 1).hom x)) = 0
  rw [map_conj_eq_id A hcont γ, ContinuousLinearMap.id_apply, hx_v, map_zero]

end ContCohomologyH1

/- ============================================================================
Section 2: Galois Representations, Place Embeddings (K → L), and Sha Restriction
============================================================================ -/

section GaloisAndPlaces

open NumberField IsDedekindDomain

private lemma isGalois_algClosure (K : Type*) [Field K] [CharZero K] :
    IsGalois K (AlgebraicClosure K) := by
  have : Algebra.IsAlgebraic K (AlgebraicClosure K) := AlgebraicClosure.isAlgebraic K
  have hnorm : Normal K (AlgebraicClosure K) :=
    { toIsAlgebraic := this
      splits' := fun _ => IsAlgClosed.splits _ }
  exact { to_isSeparable := inferInstance, to_normal := hnorm }

private lemma continuous_galoisAction {K : Type*} [Field K] [CharZero K]
    (W : WeierstrassCurve.Affine K) (P : W.galoisRepresentation) :
    Continuous (fun g : Field.absoluteGaloisGroup K => W.galoisRepresentation.ρ g P) := by
  refine IsLocallyConstant.continuous ?_
  change IsLocallyConstant (fun g : Field.absoluteGaloisGroup K =>
    WeierstrassCurve.Affine.Point.map (W' := W) g.toAlgHom P)
  cases P with
  | zero =>
    have hconst : (fun g : Field.absoluteGaloisGroup K =>
        WeierstrassCurve.Affine.Point.map (W' := W) g.toAlgHom
          (0 : (W.baseChange (AlgebraicClosure K)).Point)) =
        fun _ => (0 : (W.baseChange (AlgebraicClosure K)).Point) := by
      ext g; exact WeierstrassCurve.Affine.Point.map_zero _
    change IsLocallyConstant (fun g : Field.absoluteGaloisGroup K =>
      WeierstrassCurve.Affine.Point.map (W' := W) g.toAlgHom
        (0 : (W.baseChange (AlgebraicClosure K)).Point))
    rw [hconst]
    exact IsLocallyConstant.const _
  | some x y hxy =>
    have : IsGalois K (AlgebraicClosure K) := isGalois_algClosure K
    let L : IntermediateField K (AlgebraicClosure K) :=
      IntermediateField.adjoin K ({x, y} : Set _)
    have hfin : FiniteDimensional K L := by
      have : Algebra.IsAlgebraic K (AlgebraicClosure K) := AlgebraicClosure.isAlgebraic K
      exact IntermediateField.finiteDimensional_adjoin fun z _ =>
        Algebra.IsIntegral.isIntegral z
    let S : Set (Field.absoluteGaloisGroup K) := (L.fixingSubgroup : Set Gal(AlgebraicClosure K/K))
    have hopen : IsOpen S := (InfiniteGalois.isOpen_iff_finite L).mpr hfin
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g₀
    have hmem : g₀ ∈ (fun g => g₀ * g) '' S := ⟨1, L.fixingSubgroup.one_mem, mul_one g₀⟩
    have hopen' : IsOpen ((fun g => g₀ * g) '' S) := (Homeomorph.mulLeft g₀).isOpenMap _ hopen
    filter_upwards [hopen'.mem_nhds hmem] with g hg
    rcases hg with ⟨h, hh, rfl⟩
    have hx : h.toAlgHom x = x := hh ⟨x, IntermediateField.subset_adjoin K _ (by simp)⟩
    have hy : h.toAlgHom y = y := hh ⟨y, IntermediateField.subset_adjoin K _ (by simp)⟩
    simp [WeierstrassCurve.Affine.Point.map_some, hx, hy]

private noncomputable def mapLift {K L : Type*} [Field K] [Field L] (f : K →+* L) :
    AlgebraicClosure K →+* AlgebraicClosure L :=
  let _ : Algebra K L := f.toAlgebra
  (IsAlgClosed.lift (R := K) (S := AlgebraicClosure K) (M := AlgebraicClosure L)).toRingHom

private lemma mapLift_algebraMap {K L : Type*} [Field K] [Field L] (f : K →+* L) (k : K) :
    mapLift f (algebraMap K (AlgebraicClosure K) k) =
      algebraMap L (AlgebraicClosure L) (f k) := by
  let _ : Algebra K L := f.toAlgebra
  exact (IsAlgClosed.lift (R := K) (S := AlgebraicClosure K) (M := AlgebraicClosure L)).commutes k

private lemma map_commutes {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (σ : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K) :
    mapLift f ((Field.absoluteGaloisGroup.map f σ).toAlgHom x) = σ.toAlgHom (mapLift f x) := by
  let _ : Algebra K L := f.toAlgebra
  let g : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := g.toAlgebra
  exact (σ.restrictScalarsHom K).restrictNormal_commutes (AlgebraicClosure K) x

private lemma exists_aut_comp_eq {K M : Type*} [Field K] [Field M]
    [Algebra K M] (e₁ e₂ : AlgebraicClosure K →ₐ[K] AlgebraicClosure M) :
    ∃ γ : Field.absoluteGaloisGroup K, ∀ x, e₂ x = e₁ (γ.toAlgHom x) := by
  have hrange : ∀ (e e' : AlgebraicClosure K →ₐ[K] AlgebraicClosure M) (y : AlgebraicClosure K),
      e' y ∈ Set.range e := by
    intro e e' y
    have hy : IsIntegral K y := Algebra.IsIntegral.isIntegral y
    let p := minpoly K y
    have hp0 : p ≠ 0 := minpoly.ne_zero hy
    have hsp : (p.map (algebraMap K (AlgebraicClosure K))).Splits := IsAlgClosed.splits _
    have hroots := hsp.roots_map_of_injective (i := e.toRingHom) e.injective
    have hcomp : e.toRingHom.comp (algebraMap K (AlgebraicClosure K)) =
        algebraMap K (AlgebraicClosure M) := e.comp_algebraMap
    rw [Polynomial.map_map, hcomp] at hroots
    have hroot : Polynomial.IsRoot (p.map (algebraMap K (AlgebraicClosure M))) (e' y) := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def,
        Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    have hmem : e' y ∈ (p.map (algebraMap K (AlgebraicClosure M))).roots :=
      (Polynomial.mem_roots (Polynomial.map_ne_zero hp0)).mpr hroot
    rw [hroots, Multiset.mem_map] at hmem
    rcases hmem with ⟨r, _, hr⟩
    exact ⟨r, hr⟩
  choose γfun hγfun using fun y => hrange e₁ e₂ y
  have he₁_inj : Function.Injective e₁ := e₁.injective
  have he₂_inj : Function.Injective e₂ := e₂.injective
  have hγ_inj : Function.Injective γfun := fun a b hab =>
    he₂_inj (by rw [← hγfun a, ← hγfun b, hab])
  have hγ_surj : Function.Surjective γfun := by
    intro x
    obtain ⟨y, hy⟩ := hrange e₂ e₁ x
    exact ⟨y, he₁_inj (by rw [hγfun y, hy])⟩
  let γ : Field.absoluteGaloisGroup K :=
    AlgEquiv.ofBijective
      { toFun := γfun
        map_one' := he₁_inj (by rw [hγfun, map_one, map_one])
        map_mul' := fun a b => he₁_inj (by rw [hγfun, map_mul, map_mul, hγfun, hγfun])
        map_zero' := he₁_inj (by rw [hγfun, map_zero, map_zero])
        map_add' := fun a b => he₁_inj (by rw [hγfun, map_add, map_add, hγfun, hγfun])
        commutes' := fun r => he₁_inj (by rw [hγfun, e₂.commutes, e₁.commutes]) }
      ⟨hγ_inj, hγ_surj⟩
  exact ⟨γ, fun x => (hγfun x).symm⟩

private lemma galois_map_comp_conj {K L M : Type*} [Field K] [Field L] [Field M]
    (f : K →+* L) (h : L →+* M) :
    ∃ γ : Field.absoluteGaloisGroup K,
      (Field.absoluteGaloisGroup.map f).comp (Field.absoluteGaloisGroup.map h) =
        (conjHom γ).comp (Field.absoluteGaloisGroup.map (h.comp f)) := by
  let _ : Algebra K M := (h.comp f).toAlgebra
  let e₁ : AlgebraicClosure K →ₐ[K] AlgebraicClosure M :=
    { toRingHom := (mapLift h).comp (mapLift f)
      commutes' := fun k => by
        change mapLift h (mapLift f (algebraMap K (AlgebraicClosure K) k)) =
          algebraMap M (AlgebraicClosure M) (h (f k))
        rw [mapLift_algebraMap, mapLift_algebraMap] }
  let e₂ : AlgebraicClosure K →ₐ[K] AlgebraicClosure M :=
    { toRingHom := mapLift (h.comp f)
      commutes' := fun k => by
        change mapLift (h.comp f) (algebraMap K (AlgebraicClosure K) k) =
          algebraMap M (AlgebraicClosure M) (h (f k))
        exact mapLift_algebraMap (h.comp f) k }
  obtain ⟨γ, hγ⟩ := exists_aut_comp_eq e₁ e₂
  refine ⟨γ, ?_⟩
  ext σ
  apply AlgEquiv.ext
  intro x
  have h1 : ∀ y, e₁ (γ.toAlgHom ((Field.absoluteGaloisGroup.map (h.comp f) σ).toAlgHom y)) =
      e₁ ((Field.absoluteGaloisGroup.map f (Field.absoluteGaloisGroup.map h σ)).toAlgHom
        (γ.toAlgHom y)) := by
    intro y
    rw [← hγ]
    change mapLift (h.comp f) ((Field.absoluteGaloisGroup.map (h.comp f) σ).toAlgHom y) =
      mapLift h (mapLift f ((Field.absoluteGaloisGroup.map f
        (Field.absoluteGaloisGroup.map h σ)).toAlgHom (γ.toAlgHom y)))
    rw [map_commutes, map_commutes, map_commutes]
    exact congrArg σ.toAlgHom (hγ y)
  have h2 := e₁.injective (h1 (γ⁻¹.toAlgHom x))
  have hγinv : γ.toAlgHom (γ⁻¹.toAlgHom x) = x := AlgEquiv.apply_symm_apply γ x
  change (Field.absoluteGaloisGroup.map f (Field.absoluteGaloisGroup.map h σ)).toAlgHom x =
    (γ * Field.absoluteGaloisGroup.map (h.comp f) σ * γ⁻¹).toAlgHom x
  simp only [Field.absoluteGaloisGroup.mul_toAlgHom, AlgHom.comp_apply]
  rw [hγinv] at h2
  exact h2.symm

private lemma finiteDimensional_of_numberFields (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] : FiniteDimensional K L := by
  have hst : IsScalarTower ℚ K L :=
    IsScalarTower.of_algebraMap_eq fun q =>
      congrArg (fun f : ℚ →+* L => f q)
        (Subsingleton.elim (algebraMap ℚ L) ((algebraMap K L).comp (algebraMap ℚ K)))
  exact Module.Finite.of_restrictScalars_finite ℚ K L

private noncomputable def algClosureEquiv (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] :
    AlgebraicClosure K ≃ₐ[K] AlgebraicClosure L := by
  have _ : FiniteDimensional K L := finiteDimensional_of_numberFields K L
  let e : AlgebraicClosure K →ₐ[K] AlgebraicClosure L :=
    { toRingHom := mapLift (algebraMap K L)
      commutes' := fun k => by
        rw [IsScalarTower.algebraMap_apply K L (AlgebraicClosure L)]
        exact mapLift_algebraMap (algebraMap K L) k }
  have hsurj : Function.Surjective e := by
    intro y
    have _ : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
    have _ : Algebra.IsAlgebraic L (AlgebraicClosure L) := AlgebraicClosure.isAlgebraic L
    have _ : Algebra.IsAlgebraic K (AlgebraicClosure L) :=
      Algebra.IsAlgebraic.trans K L (AlgebraicClosure L)
    have hy : IsIntegral K y := Algebra.IsIntegral.isIntegral y
    let p := minpoly K y
    have hp0 : p ≠ 0 := minpoly.ne_zero hy
    have hsp : (p.map (algebraMap K (AlgebraicClosure K))).Splits := IsAlgClosed.splits _
    have hroots := hsp.roots_map_of_injective (i := e.toRingHom) e.injective
    have hcomp : e.toRingHom.comp (algebraMap K (AlgebraicClosure K)) =
        algebraMap K (AlgebraicClosure L) := e.comp_algebraMap
    rw [Polynomial.map_map, hcomp] at hroots
    have hroot : Polynomial.IsRoot (p.map (algebraMap K (AlgebraicClosure L))) y := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact minpoly.aeval K y
    have hmem : y ∈ (p.map (algebraMap K (AlgebraicClosure L))).roots :=
      (Polynomial.mem_roots (Polynomial.map_ne_zero hp0)).mpr hroot
    rw [hroots, Multiset.mem_map] at hmem
    rcases hmem with ⟨r, _, hr⟩
    exact ⟨r, hr⟩
  exact AlgEquiv.ofBijective e ⟨e.injective, hsurj⟩

private lemma algClosureEquiv_commutes (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]
    (σ : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K) :
    algClosureEquiv K L ((Field.absoluteGaloisGroup.map (algebraMap K L) σ).toAlgHom x) =
      σ.toAlgHom (algClosureEquiv K L x) :=
  map_commutes (algebraMap K L) σ x

private noncomputable def pointCast {F : Type*} [Field F]
    {W₁ W₂ : WeierstrassCurve.Affine F} (h : W₁ = W₂) :
    W₁.Point ≃+ W₂.Point := by
  subst h; exact AddEquiv.refl _

private lemma pointCast_zero {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F}
    (h : W₁ = W₂) : pointCast h 0 = 0 := by subst h; rfl

private lemma pointCast_some {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F}
    (h : W₁ = W₂) (x y : F) (hxy : W₁.Nonsingular x y) :
    pointCast h (.some x y hxy) = .some x y (h ▸ hxy) := by subst h; rfl

private lemma baseChange_eq_baseChange {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (E : WeierstrassCurve.Affine K) :
    E.baseChange (AlgebraicClosure L) =
      (E.baseChange L).toAffine.baseChange (AlgebraicClosure L) := by
  ext <;> simp [WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
    WeierstrassCurve.map, IsScalarTower.algebraMap_apply K L (AlgebraicClosure L)]

private noncomputable def galoisRepIso {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (E : WeierstrassCurve.Affine K) :
    res (Field.absoluteGaloisGroup.map (algebraMap K L)) E.galoisRepresentation ≅
      (E.baseChange L).toAffine.galoisRepresentation := by
  let e : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure L := algClosureEquiv K L
  have hW : E.baseChange (AlgebraicClosure L) =
      (E.baseChange L).toAffine.baseChange (AlgebraicClosure L) :=
    baseChange_eq_baseChange E
  let toAddEquiv : (E.baseChange (AlgebraicClosure K)).Point ≃+
      ((E.baseChange L).toAffine.baseChange (AlgebraicClosure L)).Point :=
    { toFun := fun P => pointCast hW (WeierstrassCurve.Affine.Point.map (W' := E) e.toAlgHom P)
      invFun := fun Q =>
        WeierstrassCurve.Affine.Point.map (W' := E) e.symm.toAlgHom ((pointCast hW).symm Q)
      left_inv := fun P => by
        dsimp only
        rw [AddEquiv.symm_apply_apply, WeierstrassCurve.Affine.Point.map_map]
        have h2 : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id K (AlgebraicClosure K) := by
          ext x; simp
        rw [h2, WeierstrassCurve.Affine.Point.map_id']
      right_inv := fun Q => by
        dsimp only
        rw [WeierstrassCurve.Affine.Point.map_map]
        have h2 : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id K (AlgebraicClosure L) := by
          ext x; simp
        rw [h2, WeierstrassCurve.Affine.Point.map_id', AddEquiv.apply_symm_apply]
      map_add' := fun P Q => by simp }
  have hintertwine : ∀ (σ : Field.absoluteGaloisGroup L) (P : E.galoisRepresentation.V),
      toAddEquiv (E.galoisRepresentation.ρ
        (Field.absoluteGaloisGroup.map (algebraMap K L) σ) P) =
      (E.baseChange L).toAffine.galoisRepresentation.ρ σ (toAddEquiv P) := by
    intro σ P
    cases P with
    | zero =>
      change pointCast hW (WeierstrassCurve.Affine.Point.map (W' := E) e.toAlgHom
        (WeierstrassCurve.Affine.Point.map (W' := E)
          (Field.absoluteGaloisGroup.map (algebraMap K L) σ).toAlgHom 0)) =
        WeierstrassCurve.Affine.Point.map (W' := (E.baseChange L).toAffine) σ.toAlgHom
          (pointCast hW (WeierstrassCurve.Affine.Point.map (W' := E) e.toAlgHom 0))
      simp [pointCast_zero, WeierstrassCurve.Affine.Point.map_zero]
    | some x y hxy =>
      change pointCast hW (.some (e ((Field.absoluteGaloisGroup.map (algebraMap K L) σ).toAlgHom x))
          (e ((Field.absoluteGaloisGroup.map (algebraMap K L) σ).toAlgHom y)) _) =
        .some (σ.toAlgHom (e x)) (σ.toAlgHom (e y)) _
      refine (pointCast_some hW _ _ _).trans ?_
      congr 1
      · exact algClosureEquiv_commutes K L σ x
      · exact algClosureEquiv_commutes K L σ y
  let _ : TopologicalSpace (E.baseChange (AlgebraicClosure K)).Point := ⊥
  let _ : DiscreteTopology (E.baseChange (AlgebraicClosure K)).Point := ⟨rfl⟩
  let _ : TopologicalSpace ((E.baseChange L).toAffine.baseChange (AlgebraicClosure L)).Point := ⊥
  let _ : DiscreteTopology ((E.baseChange L).toAffine.baseChange (AlgebraicClosure L)).Point := ⟨rfl⟩
  let homCLM : (E.baseChange (AlgebraicClosure K)).Point →L[ℤ]
      ((E.baseChange L).toAffine.baseChange (AlgebraicClosure L)).Point :=
    { toLinearMap := toAddEquiv.toAddMonoidHom.toIntLinearMap
      cont := continuous_of_discreteTopology }
  let invCLM : ((E.baseChange L).toAffine.baseChange (AlgebraicClosure L)).Point →L[ℤ]
      (E.baseChange (AlgebraicClosure K)).Point :=
    { toLinearMap := toAddEquiv.symm.toAddMonoidHom.toIntLinearMap
      cont := continuous_of_discreteTopology }
  refine
    { hom := TopRep.ofHom
        { toContinuousLinearMap := homCLM
          isIntertwining' := fun σ => by ext P; exact hintertwine σ P }
      inv := TopRep.ofHom
        { toContinuousLinearMap := invCLM
          isIntertwining' := fun σ => by
            ext Q
            apply toAddEquiv.injective
            let Q' : (E.baseChange L).toAffine.galoisRepresentation := Q
            have h1 : toAddEquiv (toAddEquiv.symm
                ((E.baseChange L).toAffine.galoisRepresentation.ρ σ Q')) =
                (E.baseChange L).toAffine.galoisRepresentation.ρ σ Q' :=
              toAddEquiv.apply_symm_apply _
            have h2 := hintertwine σ (toAddEquiv.symm Q')
            have h3 : toAddEquiv (toAddEquiv.symm Q') = Q' := toAddEquiv.apply_symm_apply Q'
            rw [h3] at h2
            exact h1.trans h2.symm }
      hom_inv_id := by ext P; exact toAddEquiv.symm_apply_apply P
      inv_hom_id := by ext Q; exact toAddEquiv.apply_symm_apply Q }

private lemma exists_infPlace_hom (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (w : InfinitePlace L) :
    ∃ (v : InfinitePlace K) (ψ : v.Completion →+* w.Completion),
      ψ.comp (algebraMap K v.Completion) = (algebraMap L w.Completion).comp (algebraMap K L) := by
  let v : InfinitePlace K := w.comap (algebraMap K L)
  let f : WithAbs v.1 →+* WithAbs w.1 :=
    (WithAbs.equiv w.1).symm.toRingHom.comp ((algebraMap K L).comp (WithAbs.equiv v.1).toRingHom)
  have hf_iso : Isometry f :=
    AddMonoidHomClass.isometry_of_norm f fun x => by
      change w.1 (algebraMap K L (WithAbs.equiv v.1 x)) = v.1 (WithAbs.equiv v.1 x)
      exact (w.comap_apply (algebraMap K L) _).symm
  let ψ : v.Completion →+* w.Completion :=
    (NumberField.InfinitePlace.Completion.equiv w).symm.toRingHom.comp
      ((UniformSpace.Completion.mapRingHom f hf_iso.continuous).comp
        (NumberField.InfinitePlace.Completion.equiv v).toRingHom)
  refine ⟨v, ψ, ?_⟩
  apply RingHom.ext
  intro x
  change (NumberField.InfinitePlace.Completion.equiv w).symm
    (UniformSpace.Completion.mapRingHom f hf_iso.continuous
      ((WithAbs.equiv v.1).symm x : v.1.Completion)) =
    algebraMap L w.Completion (algebraMap K L x)
  rw [UniformSpace.Completion.mapRingHom_coe hf_iso.continuous]
  rfl

private lemma exists_finPlace_hom (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (w : HeightOneSpectrum (𝓞 L)) :
    ∃ (v : HeightOneSpectrum (𝓞 K)) (ψ : v.adicCompletion K →+* w.adicCompletion L),
      ψ.comp (algebraMap K (v.adicCompletion K)) =
        (algebraMap L (w.adicCompletion L)).comp (algebraMap K L) := by
  let iOK : 𝓞 K →+* 𝓞 L :=
    { toFun := fun x => ⟨algebraMap K L x.1, x.2.map (algebraMap K L).toIntAlgHom⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ _ _) }
  have hiOK_cast : ∀ a : 𝓞 K, algebraMap (𝓞 L) L (iOK a) = algebraMap K L (algebraMap (𝓞 K) K a) :=
    fun _ => rfl
  let I : Ideal (𝓞 K) := w.asIdeal.comap iOK
  have hprime : I.IsPrime := w.isPrime.comap iOK
  let m : ℕ := Ideal.absNorm w.asIdeal
  have hm1 : 1 < m := NumberField.HeightOneSpectrum.one_lt_absNorm w
  have hm_ne : m ≠ 0 := by omega
  have hm_mem_w : (m : 𝓞 L) ∈ w.asIdeal := Ideal.absNorm_mem w.asIdeal
  have hm_mem_I : (m : 𝓞 K) ∈ I := by
    show iOK (m : 𝓞 K) ∈ w.asIdeal
    simpa using hm_mem_w
  have hne_bot : I ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at hm_mem_I
    exact (Nat.cast_ne_zero.mpr hm_ne) hm_mem_I
  let v : HeightOneSpectrum (𝓞 K) := ⟨I, hprime, hne_bot⟩
  let f : WithVal (v.valuation K) →+* WithVal (w.valuation L) :=
    (WithVal.equiv (w.valuation L)).symm.toRingHom.comp
      ((algebraMap K L).comp (WithVal.equiv (v.valuation K)).toRingHom)
  have hval_le_one : ∀ y : K, v.valuation K y ≤ 1 → w.valuation L (algebraMap K L y) ≤ 1 := by
    intro y hy
    have hy_mem : y ∈ HeightOneSpectrum.valuationSubringAtPrime K v := by
      rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring (K := K) v]
      exact hy
    rcases hy_mem with ⟨a, b, hb, hab⟩
    have hb_not_v : b ∉ v.asIdeal := hb
    have hb_not_w : iOK b ∉ w.asIdeal := fun h => hb_not_v h
    have hb_val : w.valuation L (algebraMap (𝓞 L) L (iOK b)) = 1 := by
      rw [w.valuation_of_algebraMap]
      exact w.intValuation_eq_one_iff.mpr hb_not_w
    have ha_val : w.valuation L (algebraMap (𝓞 L) L (iOK a)) ≤ 1 := w.valuation_le_one (K := L) (iOK a)
    have hmul : w.valuation L (algebraMap K L y) =
        w.valuation L (algebraMap (𝓞 L) L (iOK a)) *
          (w.valuation L (algebraMap (𝓞 L) L (iOK b)))⁻¹ := by
      rw [hab, map_mul, map_inv₀, map_mul, map_inv₀, hiOK_cast a, hiOK_cast b]
    rw [hmul, hb_val, inv_one, mul_one]
    exact ha_val
  have hm_val_w : w.valuation L (algebraMap K L (m : K)) < 1 := by
    have hcast : algebraMap (𝓞 L) L (m : 𝓞 L) = algebraMap K L (m : K) := by simp
    rw [← hcast, w.valuation_of_algebraMap]
    exact (w.intValuation_lt_one_iff_mem _).mpr hm_mem_w
  have hm_val_v_ne : v.valuation K (m : K) ≠ 0 := by
    rw [ne_eq, Valuation.zero_iff]
    exact Nat.cast_ne_zero.mpr hm_ne
  let negOne : WithZero (Multiplicative ℤ) := WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))
  have hm_val_w_le : w.valuation L (algebraMap K L (m : K)) ≤ negOne := by
    cases hcase : w.valuation L (algebraMap K L (m : K)) with
    | zero => exact zero_le
    | coe a =>
      rw [hcase] at hm_val_w
      have ha : Multiplicative.toAdd a < 0 := WithZero.coe_lt_coe.mp hm_val_w
      have hle : Multiplicative.toAdd a ≤ (-1 : ℤ) := by omega
      exact WithZero.coe_le_coe.mpr hle
  have hcont : Continuous f := by
    apply continuous_of_continuousAt_zero f.toAddMonoidHom
    rw [ContinuousAt, map_zero]
    rw [(Valued.hasBasis_nhds_zero (WithVal (v.valuation K)) (WithZero (Multiplicative ℤ))).tendsto_iff
      (Valued.hasBasis_nhds_zero (WithVal (w.valuation L)) (WithZero (Multiplicative ℤ)))]
    intro γ _
    let γ₀ : WithZero (Multiplicative ℤ) := MonoidWithZeroHom.ValueGroup₀.embedding γ.1
    have hγ₀_ne : γ₀ ≠ 0 := by simp [γ₀, γ.ne_zero]
    let n : ℕ := (-Multiplicative.toAdd (WithZero.unzero hγ₀_ne)).toNat + 1
    let xm : WithVal (v.valuation K) := (WithVal.equiv (v.valuation K)).symm (m : K)
    have hxm_ne : (Valued.v (R := WithVal (v.valuation K))).restrict xm ≠ 0 := by
      intro h0
      have h1 := congrArg MonoidWithZeroHom.ValueGroup₀.embedding h0
      rw [Valuation.embedding_restrict, map_zero] at h1
      exact hm_val_v_ne h1
    let δ : (MonoidWithZeroHom.ValueGroup₀ (.ofClass (Valued.v (R := WithVal (v.valuation K)))))ˣ :=
      (Units.mk0 ((Valued.v (R := WithVal (v.valuation K))).restrict xm) hxm_ne) ^ n
    refine ⟨δ, trivial, fun x hx => ?_⟩
    simp only [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding] at hx ⊢
    let y : K := WithVal.equiv (v.valuation K) x
    have hy_lt : v.valuation K y < (v.valuation K (m : K)) ^ n := by
      have hδ_emb : MonoidWithZeroHom.ValueGroup₀.embedding δ.1 = (v.valuation K (m : K)) ^ n := by
        simp only [δ, Units.val_pow_eq_pow_val, Units.val_mk0, map_pow, Valuation.embedding_restrict]
        rfl
      rw [hδ_emb] at hx
      exact hx
    have hdiv_le : v.valuation K (y / (m : K) ^ n) ≤ 1 := by
      rw [map_div₀, map_pow]
      have hpos : 0 < (v.valuation K (m : K)) ^ n := by
        rw [zero_lt_iff]
        exact pow_ne_zero n hm_val_v_ne
      rw [div_le_one₀ hpos]
      exact le_of_lt hy_lt
    have hw_div : w.valuation L (algebraMap K L (y / (m : K) ^ n)) ≤ 1 :=
      hval_le_one _ hdiv_le
    have hw_y : w.valuation L (algebraMap K L y) ≤ negOne ^ n := by
      have hy_eq : y = (y / (m : K) ^ n) * (m : K) ^ n := by
        field_simp [Nat.cast_ne_zero.mpr hm_ne]
      calc
        w.valuation L (algebraMap K L y)
            = w.valuation L (algebraMap K L ((y / (m : K) ^ n) * (m : K) ^ n)) := by
              rw [← hy_eq]
        _ = w.valuation L (algebraMap K L (y / (m : K) ^ n)) *
              (w.valuation L (algebraMap K L (m : K))) ^ n := by
              rw [map_mul, map_pow, map_mul, map_pow]
        _ ≤ 1 * negOne ^ n := mul_le_mul' hw_div (pow_le_pow_left' hm_val_w_le n)
        _ = negOne ^ n := one_mul _
    have hlt_γ : negOne ^ n < γ₀ := by
      have hγ_eq : γ₀ = WithZero.coe (WithZero.unzero hγ₀_ne) := (WithZero.coe_unzero hγ₀_ne).symm
      rw [hγ_eq]
      change (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))) ^ n <
        WithZero.coe (WithZero.unzero hγ₀_ne)
      rw [← WithZero.coe_pow, WithZero.coe_lt_coe]
      change Multiplicative.toAdd (Multiplicative.ofAdd (-1 : ℤ) ^ n) <
        Multiplicative.toAdd (WithZero.unzero hγ₀_ne)
      rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]
      have hn_cast : (n : ℤ) = ((-Multiplicative.toAdd (WithZero.unzero hγ₀_ne)).toNat : ℤ) + 1 := by
        simp [n]
      omega
    exact lt_of_le_of_lt hw_y hlt_γ
  let ψ : v.adicCompletion K →+* w.adicCompletion L :=
    (HeightOneSpectrum.adicCompletion.equiv L w).symm.toRingHom.comp
      ((UniformSpace.Completion.mapRingHom f hcont).comp
        (HeightOneSpectrum.adicCompletion.equiv K v).toRingHom)
  refine ⟨v, ψ, ?_⟩
  apply RingHom.ext
  intro x
  change (HeightOneSpectrum.adicCompletion.equiv L w).symm
    (UniformSpace.Completion.mapRingHom f hcont
      ((WithVal.equiv (v.valuation K)).symm x : UniformSpace.Completion (WithVal (v.valuation K)))) =
    algebraMap L (w.adicCompletion L) (algebraMap K L x)
  rw [UniformSpace.Completion.mapRingHom_coe hcont]
  rfl

private noncomputable def resH1 {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (E : WeierstrassCurve.Affine K) :
    continuousCohomology 1 E.galoisRepresentation →+
      continuousCohomology 1 (E.baseChange L).toAffine.galoisRepresentation :=
  (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K L))
    (galoisRepIso E).hom 1).hom.toAddMonoidHom

private lemma resH1_maps_tateShafarevich {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (E : WeierstrassCurve.Affine K)
    {x : continuousCohomology 1 E.galoisRepresentation}
    (hx : x ∈ E.tateShafarevich) :
    resH1 E x ∈ (E.baseChange L).toAffine.tateShafarevich := by
  have hvanish_of_hom :
      ∀ {L_v L_w : Type} [Field L_v] [Field L_w] [Algebra K L_v] [Algebra L L_w]
        (ψ : L_v →+* L_w),
        ψ.comp (algebraMap K L_v) = (algebraMap L L_w).comp (algebraMap K L) →
        (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K L_v)) (𝟙 _) 1).hom x = 0 →
        (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap L L_w)) (𝟙 _) 1).hom
          (resH1 E x) = 0 := by
    intro L_v L_w _ _ _ _ ψ hcomm hx_v
    let φ_L := Field.absoluteGaloisGroup.map (algebraMap K L)
    let φ_w := Field.absoluteGaloisGroup.map (algebraMap L L_w)
    let φ_v := Field.absoluteGaloisGroup.map (algebraMap K L_v)
    let φ_ψ := Field.absoluteGaloisGroup.map ψ
    obtain ⟨γ₁, hγ₁⟩ := galois_map_comp_conj (algebraMap K L) (algebraMap L L_w)
    obtain ⟨γ₂, hγ₂⟩ := galois_map_comp_conj (algebraMap K L_v) ψ
    let γ : Field.absoluteGaloisGroup K := γ₁ * γ₂⁻¹
    have hφ_eq : φ_L.comp φ_w = ((conjHom γ).comp φ_v).comp φ_ψ := by
      ext σ
      have h1 : φ_L (φ_w σ) =
          γ₁ * Field.absoluteGaloisGroup.map ((algebraMap L L_w).comp (algebraMap K L)) σ * γ₁⁻¹ :=
        congrArg (fun m => m σ) hγ₁
      have h2 : φ_v (φ_ψ σ) =
          γ₂ * Field.absoluteGaloisGroup.map (ψ.comp (algebraMap K L_v)) σ * γ₂⁻¹ :=
        congrArg (fun m => m σ) hγ₂
      have h3 : Field.absoluteGaloisGroup.map ((algebraMap L L_w).comp (algebraMap K L)) σ =
          Field.absoluteGaloisGroup.map (ψ.comp (algebraMap K L_v)) σ := by
        rw [hcomm]
      change φ_L (φ_w σ) = γ₁ * γ₂⁻¹ * φ_v (φ_ψ σ) * (γ₁ * γ₂⁻¹)⁻¹
      rw [h1, h3, h2]
      group
    exact vanish_of_conj_square (continuous_galoisAction E) φ_L (galoisRepIso E).hom
      φ_w φ_v φ_ψ γ hφ_eq hx_v
  rw [WeierstrassCurve.Affine.tateShafarevich, AddSubgroup.mem_inf] at hx ⊢
  rw [ContinuousCohomology.mem_tateShafarevich, ContinuousCohomology.mem_tateShafarevich] at hx ⊢
  constructor
  · intro w
    obtain ⟨v, ψ, hcomm⟩ := exists_infPlace_hom K L w
    exact hvanish_of_hom ψ hcomm (hx.1 v)
  · intro w
    obtain ⟨v, ψ, hcomm⟩ := exists_finPlace_hom K L w
    exact hvanish_of_hom ψ hcomm (hx.2 v)

private noncomputable def resShaHom {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (E : WeierstrassCurve.Affine K) :
    E.tateShafarevich →+ (E.baseChange L).toAffine.tateShafarevich where
  toFun x := ⟨resH1 E x.1, resH1_maps_tateShafarevich E x.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

end GaloisAndPlaces

/- ============================================================================
Section 3: Open Finite-Index Subgroup and Coset-Averaging Annihilation on H¹
============================================================================ -/

section RestrictionCorestriction

open NumberField

private lemma finite_quotient_of_map_range (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] :
    let φ_L := Field.absoluteGaloisGroup.map (algebraMap K L)
    let H : Subgroup (Field.absoluteGaloisGroup K) := φ_L.toMonoidHom.range
    Finite (Field.absoluteGaloisGroup K ⧸ H) := by
  have _ : FiniteDimensional K L := finiteDimensional_of_numberFields K L
  let φ_L := Field.absoluteGaloisGroup.map (algebraMap K L)
  let H : Subgroup (Field.absoluteGaloisGroup K) := φ_L.toMonoidHom.range
  let e : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure L := algClosureEquiv K L
  let ι : L →ₐ[K] AlgebraicClosure K :=
    e.symm.toAlgHom.comp (IsScalarTower.toAlgHom K L (AlgebraicClosure L))
  let res : Field.absoluteGaloisGroup K → (L →ₐ[K] AlgebraicClosure K) :=
    fun g => g.toAlgHom.comp ι
  have hmem_iff : ∀ g : Field.absoluteGaloisGroup K, g ∈ H ↔ res g = ι := by
    intro g
    constructor
    · rintro ⟨σ, rfl⟩
      ext l
      apply e.injective
      change e ((φ_L σ).toAlgHom (e.symm (algebraMap L (AlgebraicClosure L) l))) =
        e (e.symm (algebraMap L (AlgebraicClosure L) l))
      rw [algClosureEquiv_commutes K L, e.apply_symm_apply]
      exact σ.commutes l
    · intro hg
      let σ : Field.absoluteGaloisGroup L :=
        { toRingEquiv := (e.symm.trans (g.trans e)).toRingEquiv
          commutes' := fun l => by
            change e (g.toAlgHom (e.symm (algebraMap L (AlgebraicClosure L) l))) =
              algebraMap L (AlgebraicClosure L) l
            have hl : g.toAlgHom (ι l) = ι l := DFunLike.ext_iff.mp hg l
            change g.toAlgHom (e.symm (algebraMap L (AlgebraicClosure L) l)) =
              e.symm (algebraMap L (AlgebraicClosure L) l) at hl
            rw [hl, e.apply_symm_apply] }
      refine ⟨σ, ?_⟩
      apply AlgEquiv.ext
      intro x
      apply e.injective
      change e ((φ_L σ).toAlgHom x) = e (g.toAlgHom x)
      rw [algClosureEquiv_commutes K L]
      change e (g.toAlgHom (e.symm (e x))) = e (g.toAlgHom x)
      rw [e.symm_apply_apply]
  let liftRes : (Field.absoluteGaloisGroup K ⧸ H) → (L →ₐ[K] AlgebraicClosure K) :=
    Quotient.lift res fun g₁ g₂ hrel => by
      have hmem : g₁⁻¹ * g₂ ∈ H := (QuotientGroup.leftRel_apply).mp hrel
      have heq := (hmem_iff (g₁⁻¹ * g₂)).mp hmem
      ext l
      have hl : (g₁⁻¹ * g₂).toAlgHom (ι l) = ι l := DFunLike.ext_iff.mp heq l
      have hcomp := congrArg g₁.toAlgHom hl
      change (g₁ * (g₁⁻¹ * g₂)).toAlgHom (ι l) = g₁.toAlgHom (ι l) at hcomp
      rw [mul_inv_cancel_left] at hcomp
      exact hcomp.symm
  have hlift_inj : Function.Injective liftRes := by
    intro q₁ q₂ hq
    induction q₁ using QuotientGroup.induction_on with
    | H g₁ =>
      induction q₂ using QuotientGroup.induction_on with
      | H g₂ =>
        change res g₁ = res g₂ at hq
        rw [QuotientGroup.eq]
        rw [hmem_iff]
        ext l
        have hl : g₁.toAlgHom (ι l) = g₂.toAlgHom (ι l) := DFunLike.ext_iff.mp hq l
        change g₁.symm.toAlgHom (g₂.toAlgHom (ι l)) = ι l
        rw [← hl]
        exact AlgEquiv.symm_apply_apply g₁ (ι l)
  exact Finite.of_injective liftRes hlift_inj

private theorem sha_res_annihilated (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (E : WeierstrassCurve.Affine K) :
    ∃ (f : E.tateShafarevich →+ (E.baseChange L).toAffine.tateShafarevich) (a : ℕ),
      0 < a ∧ ∀ x, f x = 0 → a • x = 0 := by
  let A := E.galoisRepresentation
  let A_L := (E.baseChange L).toAffine.galoisRepresentation
  let φ_L := Field.absoluteGaloisGroup.map (algebraMap K L)
  let pt := galoisRepIso E (L := L)
  let H : Subgroup (Field.absoluteGaloisGroup K) := φ_L.toMonoidHom.range
  have hH_fin : Finite (Field.absoluteGaloisGroup K ⧸ H) :=
    finite_quotient_of_map_range K L
  let _ : Fintype (Field.absoluteGaloisGroup K ⧸ H) := Fintype.ofFinite _
  let a : ℕ := Fintype.card (Field.absoluteGaloisGroup K ⧸ H)
  have ha_pos : 0 < a := Fintype.card_pos_iff.mpr ⟨QuotientGroup.mk 1⟩
  refine ⟨resShaHom E, a, ha_pos, fun x hx => ?_⟩
  apply Subtype.ext
  have hxH1 : resH1 E x.1 = 0 := congrArg Subtype.val hx
  obtain ⟨σ, hσ_eq⟩ := h1Mk_surjective A x.1
  change a • x.1 = 0
  rw [← hσ_eq] at hxH1 ⊢
  have hx0 : (ContinuousCohomology.map φ_L pt.hom 1).hom (h1Mk A σ) = 0 := hxH1
  rw [map_h1Mk, h1Mk_eq_zero_iff] at hx0
  obtain ⟨β, hβ⟩ := hx0
  let P : A := pt.inv.hom (β.1 1)
  let α₀ : C(Field.absoluteGaloisGroup K, A) := ⟨fun g => A.ρ g P, continuous_galoisAction E P⟩
  have hα₀ : α₀ ∈ (resolutionX A 1).ρ.invariants := by
    rw [ContRepresentation.mem_invariants]
    intro g; ext y
    change (A.ρ g * A.ρ (g⁻¹ * y)) P = A.ρ y P
    rw [← map_mul]; simp
  let α : (homogeneousCochains A).X 0 := cochain0Mk A α₀ hα₀
  let dα : ((homogeneousCochains A).d 1 2).hom.ker :=
    ⟨((homogeneousCochains A).d 0 1).hom α, by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        ← ConcreteCategory.comp_apply ((homogeneousCochains A).d 0 1)
          ((homogeneousCochains A).d 1 2),
        HomologicalComplex.d_comp_d, TopModuleCat.hom_zero_apply]⟩
  have hdα_zero : h1Mk A dα = 0 := (h1Mk_eq_zero_iff A dα).mpr ⟨α, rfl⟩
  let σ' : ((homogeneousCochains A).d 1 2).hom.ker := σ - dα
  have hσ'_class : h1Mk A σ' = h1Mk A σ := by simp [σ', map_sub, hdα_zero]
  have hσ'_H : ∀ u ∈ H, ∀ v ∈ H, σ'.1.1 u v = 0 := by
    rintro u ⟨h₁, rfl⟩ v ⟨h₂, rfl⟩
    have hβ_app := DFunLike.ext_iff.1 (DFunLike.ext_iff.1 (congrArg Subtype.val hβ) h₁) h₂
    rw [d01_apply] at hβ_app
    change β.1 h₂ - β.1 h₁ = pt.hom.hom (σ.1.1 (φ_L h₁) (φ_L h₂)) at hβ_app
    rw [cochain0_apply A_L β h₂, cochain0_apply A_L β h₁] at hβ_app
    have hpt_inj : Function.Injective pt.hom.hom := by
      intro y₁ y₂ hy
      have := congrArg pt.inv.hom hy
      have hcomp : CategoryStruct.comp pt.hom pt.inv = 𝟙 _ := pt.hom_inv_id
      simpa [← TopRep.comp_apply, hcomp] using this
    apply hpt_inj
    rw [map_zero]
    have hdα_app : dα.1.1 (φ_L h₁) (φ_L h₂) = A.ρ (φ_L h₂) P - A.ρ (φ_L h₁) P :=
      d01_apply A α (φ_L h₁) (φ_L h₂)
    change pt.hom.hom (σ.1.1 (φ_L h₁) (φ_L h₂) - dα.1.1 (φ_L h₁) (φ_L h₂)) = 0
    rw [hdα_app, map_sub, map_sub, ← hβ_app]
    have hP : pt.hom.hom P = β.1 1 := by
      have hcomp : CategoryStruct.comp pt.inv pt.hom = 𝟙 _ := pt.inv_hom_id
      exact congrArg (fun f : A_L ⟶ A_L => f.hom (β.1 1)) hcomp
    have hc1 := TopRep.hom_comm_apply pt.hom h₁ P
    have hc2 := TopRep.hom_comm_apply pt.hom h₂ P
    change pt.hom.hom (A.ρ (φ_L h₁) P) = A_L.ρ h₁ (pt.hom.hom P) at hc1
    change pt.hom.hom (A.ρ (φ_L h₂) P) = A_L.ρ h₂ (pt.hom.hom P) at hc2
    rw [hc1, hc2, hP, sub_self]
  have hσ'_right_H : ∀ (g : Field.absoluteGaloisGroup K) (h : Field.absoluteGaloisGroup K),
      h ∈ H → σ'.1.1 1 (g * h) = σ'.1.1 1 g := by
    intro g h hh
    have hc := cocycle1_add A σ' 1 g (g * h)
    have hinv : σ'.1.1 g (g * h) = A.ρ g (σ'.1.1 1 h) := by
      have := cochain1_invariant A σ'.1 g g (g * h)
      simpa [mul_assoc] using this.symm
    rw [hinv, hσ'_H 1 H.one_mem h hh, map_zero, add_zero] at hc
    exact hc.symm
  let F : Field.absoluteGaloisGroup K ⧸ H → A :=
    Quotient.lift (fun g : Field.absoluteGaloisGroup K => σ'.1.1 1 g) fun g₁ g₂ hrel => by
      have hmem : g₁⁻¹ * g₂ ∈ H := (QuotientGroup.leftRel_apply).mp hrel
      have hmul : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
      rw [hmul, hσ'_right_H g₁ (g₁⁻¹ * g₂) hmem]
  let Q : A := ∑ q : Field.absoluteGaloisGroup K ⧸ H, F q
  have hQ_action : ∀ g : Field.absoluteGaloisGroup K, A.ρ g Q = Q - a • σ'.1.1 1 g := by
    intro g
    simp only [Q, map_sum]
    have hterm : ∀ q : Field.absoluteGaloisGroup K ⧸ H,
        A.ρ g (F q) = F (g • q) - σ'.1.1 1 g := by
      intro q
      induction q using QuotientGroup.induction_on with
      | H y =>
        change A.ρ g (σ'.1.1 1 y) = σ'.1.1 1 (g * y) - σ'.1.1 1 g
        have hinv : A.ρ g (σ'.1.1 1 y) = σ'.1.1 g (g * y) := by
          have := cochain1_invariant A σ'.1 g g (g * y)
          simpa [mul_assoc] using this
        rw [hinv]
        have hc := cocycle1_add A σ' 1 g (g * y)
        exact eq_sub_of_add_eq' hc
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
    have hperm : (∑ q : Field.absoluteGaloisGroup K ⧸ H, F (g • q)) =
        ∑ q : Field.absoluteGaloisGroup K ⧸ H, F q :=
      Equiv.sum_comp (MulAction.toPerm g) F
    rw [hperm]
  rw [← hσ'_class, ← map_nsmul, h1Mk_eq_zero_iff]
  let β₀ : C(Field.absoluteGaloisGroup K, A) :=
    ⟨fun g => A.ρ g (-Q), continuous_galoisAction E (-Q)⟩
  have hβ₀ : β₀ ∈ (resolutionX A 1).ρ.invariants := by
    rw [ContRepresentation.mem_invariants]
    intro g; ext y
    change (A.ρ g * A.ρ (g⁻¹ * y)) (-Q) = A.ρ y (-Q)
    rw [← map_mul]; simp
  refine ⟨cochain0Mk A β₀ hβ₀, ?_⟩
  refine Subtype.ext (ContinuousMap.ext fun g₁ => ContinuousMap.ext fun g₂ => ?_)
  rw [d01_apply]
  change A.ρ g₂ (-Q) - A.ρ g₁ (-Q) = a • σ'.1.1 g₁ g₂
  have hc := cocycle1_add A σ' 1 g₁ g₂
  have hsub : σ'.1.1 g₁ g₂ = σ'.1.1 1 g₂ - σ'.1.1 1 g₁ := eq_sub_of_add_eq' hc
  rw [hsub, smul_sub, map_neg, map_neg, hQ_action g₂, hQ_action g₁]
  abel

end RestrictionCorestriction

end OMA.ShaResCorSub2

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R2_H2_R1_H1_R1.H2 := by
  intro K L _ _ _ _ _ E _ _
  exact OMA.ShaResCorSub2.sha_res_annihilated K L E
