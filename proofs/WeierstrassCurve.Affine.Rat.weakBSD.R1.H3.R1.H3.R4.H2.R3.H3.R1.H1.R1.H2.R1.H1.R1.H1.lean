import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RepresentationTheory.Homological.ContCohomology.LowDegree

/-
Restriction homomorphism `r : Ш(E/ℚ) →+ Ш(E/K)` for a quadratic number field `K / ℚ`
with 2-torsion kernel: 0 < E.Δ (WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4.H2.R3.H3.R1.H1.R1.H2.R1.H1.R1.H1).

Constructs `r` via continuous Galois cohomology functoriality, inner conjugation
invariance, and infinite/finite place completion embeddings, and proves `ker r` is
2-torsion via explicit quadratic inflation-restriction cocycles.

Author: Xavier Butler (with AI research assistance).
-/

namespace ShaTwoTorsionKerSub2

open CategoryTheory TopRep ContRepresentation ContinuousCohomology
open scoped Classical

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

/-- Explicit left homology data for the degree-1 short complex of an abstract cochain complex
in `TopModuleCat k`. Keeping the complex abstract prevents `whnf` from unfolding `TopRep`
resolutions when checking `LeftHomologyData`. -/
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

private def cochain1Mk (A : TopRep k G) (f : C(G, C(G, A)))
    (hf : f ∈ (resolutionX A 2).ρ.invariants) : (homogeneousCochains A).X 1 :=
  (⟨f, hf⟩ : (resolutionX A 2).ρ.invariants)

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

/-- Continuous conjugation homomorphism `g ↦ γ * g * γ⁻¹`. -/
private def conjHom (γ : G) : G →ₜ* G where
  toFun g := γ * g * γ⁻¹
  map_one' := by simp
  map_mul' a b := by group
  continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const

/-- Intertwining action `x ↦ A.ρ γ⁻¹ x` from `res (conjHom γ) A` to `A`. -/
private def actHom (A : TopRep k G) (γ : G) : res (conjHom γ) A ⟶ A :=
  TopRep.ofHom
    { toContinuousLinearMap := A.ρ γ⁻¹
      isIntertwining' := fun g => by
        ext x
        change (A.ρ γ⁻¹ * A.ρ (γ * g * γ⁻¹)) x = (A.ρ g * A.ρ γ⁻¹) x
        rw [← map_mul, ← map_mul]
        congr 2
        group }

/-- Inner conjugation induces the identity on `H¹(G, A)` whenever orbit maps `g ↦ g • x`
are continuous. -/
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

/-- Abstract vanishing transport along a square of continuous group homomorphisms that commutes
up to inner conjugation. -/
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
Section 2: Galois Representations, Place Embeddings, and Sha Restriction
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

/-- Every orbit map `g ↦ g • P` of `W.galoisRepresentation` is continuous (locally constant). -/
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

/-- Underlying algebraic-closure embedding chosen by `Field.absoluteGaloisGroup.map f`. -/
private noncomputable def mapLift {K L : Type*} [Field K] [Field L] (f : K →+* L) :
    AlgebraicClosure K →+* AlgebraicClosure L :=
  letI : Algebra K L := f.toAlgebra
  (IsAlgClosed.lift (R := K) (S := AlgebraicClosure K) (M := AlgebraicClosure L)).toRingHom

private lemma mapLift_algebraMap {K L : Type*} [Field K] [Field L] (f : K →+* L) (k : K) :
    mapLift f (algebraMap K (AlgebraicClosure K) k) =
      algebraMap L (AlgebraicClosure L) (f k) := by
  let : Algebra K L := f.toAlgebra
  exact (IsAlgClosed.lift (R := K) (S := AlgebraicClosure K) (M := AlgebraicClosure L)).commutes k

private lemma map_commutes {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (σ : Field.absoluteGaloisGroup L) (x : AlgebraicClosure K) :
    mapLift f ((Field.absoluteGaloisGroup.map f σ).toAlgHom x) = σ.toAlgHom (mapLift f x) := by
  let : Algebra K L := f.toAlgebra
  let g : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure L) := g.toAlgebra
  exact (σ.restrictScalarsHom K).restrictNormal_commutes (AlgebraicClosure K) x

/-- Any `K`-linear embedding `AlgebraicClosure K →ₐ[K] AlgebraicClosure M` has the same range as
any other such embedding, so they differ by precomposition with an automorphism in `G_K`. -/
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

/-- Functoriality of `Field.absoluteGaloisGroup.map` up to inner conjugation. -/
private lemma galois_map_comp_conj {K L M : Type*} [Field K] [Field L] [Field M]
    (f : K →+* L) (h : L →+* M) :
    ∃ γ : Field.absoluteGaloisGroup K,
      (Field.absoluteGaloisGroup.map f).comp (Field.absoluteGaloisGroup.map h) =
        (conjHom γ).comp (Field.absoluteGaloisGroup.map (h.comp f)) := by
  let : Algebra K M := (h.comp f).toAlgebra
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

/-- For a number field `K`, `mapLift (algebraMap ℚ K)` is an isomorphism
`AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure K`. -/
private noncomputable def algClosureEquiv (K : Type) [Field K] [NumberField K] :
    AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure K := by
  let e : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K :=
    { toRingHom := mapLift (algebraMap ℚ K)
      commutes' := fun q => by
        have hsub : (mapLift (algebraMap ℚ K)).comp (algebraMap ℚ (AlgebraicClosure ℚ)) =
            algebraMap ℚ (AlgebraicClosure K) := Subsingleton.elim _ _
        exact congrArg (fun f : ℚ →+* AlgebraicClosure K => f q) hsub }
  have hsurj : Function.Surjective e := by
    intro y
    have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
    have : Algebra.IsAlgebraic K (AlgebraicClosure K) := AlgebraicClosure.isAlgebraic K
    have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
      Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
    have hy : IsIntegral ℚ y := Algebra.IsIntegral.isIntegral y
    let p := minpoly ℚ y
    have hp0 : p ≠ 0 := minpoly.ne_zero hy
    have hsp : (p.map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits := IsAlgClosed.splits _
    have hroots := hsp.roots_map_of_injective (i := e.toRingHom) e.injective
    have hcomp : e.toRingHom.comp (algebraMap ℚ (AlgebraicClosure ℚ)) =
        algebraMap ℚ (AlgebraicClosure K) := e.comp_algebraMap
    rw [Polynomial.map_map, hcomp] at hroots
    have hroot : Polynomial.IsRoot (p.map (algebraMap ℚ (AlgebraicClosure K))) y := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact minpoly.aeval ℚ y
    have hmem : y ∈ (p.map (algebraMap ℚ (AlgebraicClosure K))).roots :=
      (Polynomial.mem_roots (Polynomial.map_ne_zero hp0)).mpr hroot
    rw [hroots, Multiset.mem_map] at hmem
    rcases hmem with ⟨r, _, hr⟩
    exact ⟨r, hr⟩
  exact AlgEquiv.ofBijective e ⟨e.injective, hsurj⟩

private lemma algClosureEquiv_commutes (K : Type) [Field K] [NumberField K]
    (σ : Field.absoluteGaloisGroup K) (x : AlgebraicClosure ℚ) :
    algClosureEquiv K ((Field.absoluteGaloisGroup.map (algebraMap ℚ K) σ).toAlgHom x) =
      σ.toAlgHom (algClosureEquiv K x) :=
  map_commutes (algebraMap ℚ K) σ x

/-- Cast equivalence of nonsingular points along an equality of affine Weierstrass curves. -/
private noncomputable def pointCast {F : Type*} [Field F]
    {W₁ W₂ : WeierstrassCurve.Affine F} (h : W₁ = W₂) :
    W₁.Point ≃+ W₂.Point := by
  subst h; exact AddEquiv.refl _

private lemma pointCast_zero {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F}
    (h : W₁ = W₂) : pointCast h 0 = 0 := by subst h; rfl

private lemma pointCast_some {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F}
    (h : W₁ = W₂) (x y : F) (hxy : W₁.Nonsingular x y) :
    pointCast h (.some x y hxy) = .some x y (h ▸ hxy) := by subst h; rfl

private lemma baseChange_eq_baseChange (E : WeierstrassCurve.Affine ℚ)
    (K : Type) [Field K] [NumberField K] :
    E.baseChange (AlgebraicClosure K) =
      (E.baseChange K).toAffine.baseChange (AlgebraicClosure K) := by
  ext <;> simp [WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange,
    WeierstrassCurve.map, IsScalarTower.algebraMap_apply ℚ K (AlgebraicClosure K)]

/-- `G_K`-equivariant isomorphism between `res φ_K E.galoisRepresentation` and
`(E.baseChange K).toAffine.galoisRepresentation`. -/
private noncomputable def galoisRepIso (E : WeierstrassCurve.Affine ℚ)
    (K : Type) [Field K] [NumberField K] :
    res (Field.absoluteGaloisGroup.map (algebraMap ℚ K)) E.galoisRepresentation ≅
      (E.baseChange K).toAffine.galoisRepresentation := by
  let e := algClosureEquiv K
  let hW := baseChange_eq_baseChange E K
  let toAddEquiv : (E.baseChange (AlgebraicClosure ℚ)).Point ≃+
      ((E.baseChange K).toAffine.baseChange (AlgebraicClosure K)).Point :=
    { toFun := fun P => pointCast hW (WeierstrassCurve.Affine.Point.map (W' := E) e.toAlgHom P)
      invFun := fun Q =>
        WeierstrassCurve.Affine.Point.map (W' := E) e.symm.toAlgHom ((pointCast hW).symm Q)
      left_inv := fun P => by
        dsimp only
        rw [AddEquiv.symm_apply_apply, WeierstrassCurve.Affine.Point.map_map]
        have h2 : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id ℚ (AlgebraicClosure ℚ) := by
          ext x; simp
        rw [h2, WeierstrassCurve.Affine.Point.map_id']
      right_inv := fun Q => by
        dsimp only
        rw [WeierstrassCurve.Affine.Point.map_map]
        have h2 : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id ℚ (AlgebraicClosure K) := by
          ext x; simp
        rw [h2, WeierstrassCurve.Affine.Point.map_id', AddEquiv.apply_symm_apply]
      map_add' := fun P Q => by simp }
  have hintertwine : ∀ (σ : Field.absoluteGaloisGroup K) (P : E.galoisRepresentation.V),
      toAddEquiv (E.galoisRepresentation.ρ
        (Field.absoluteGaloisGroup.map (algebraMap ℚ K) σ) P) =
      (E.baseChange K).toAffine.galoisRepresentation.ρ σ (toAddEquiv P) := by
    intro σ P
    cases P with
    | zero =>
      change pointCast hW (WeierstrassCurve.Affine.Point.map (W' := E) e.toAlgHom
        (WeierstrassCurve.Affine.Point.map (W' := E)
          (Field.absoluteGaloisGroup.map (algebraMap ℚ K) σ).toAlgHom 0)) =
        WeierstrassCurve.Affine.Point.map (W' := (E.baseChange K).toAffine) σ.toAlgHom
          (pointCast hW (WeierstrassCurve.Affine.Point.map (W' := E) e.toAlgHom 0))
      simp [pointCast_zero, WeierstrassCurve.Affine.Point.map_zero]
    | some x y hxy =>
      change pointCast hW (.some (e ((Field.absoluteGaloisGroup.map (algebraMap ℚ K) σ).toAlgHom x))
          (e ((Field.absoluteGaloisGroup.map (algebraMap ℚ K) σ).toAlgHom y)) _) =
        .some (σ.toAlgHom (e x)) (σ.toAlgHom (e y)) _
      refine (pointCast_some hW _ _ _).trans ?_
      congr 1
      · exact algClosureEquiv_commutes K σ x
      · exact algClosureEquiv_commutes K σ y
  letI : TopologicalSpace (E.baseChange (AlgebraicClosure ℚ)).Point := ⊥
  letI : DiscreteTopology (E.baseChange (AlgebraicClosure ℚ)).Point := ⟨rfl⟩
  letI : TopologicalSpace ((E.baseChange K).toAffine.baseChange (AlgebraicClosure K)).Point := ⊥
  letI : DiscreteTopology ((E.baseChange K).toAffine.baseChange (AlgebraicClosure K)).Point := ⟨rfl⟩
  let homCLM : (E.baseChange (AlgebraicClosure ℚ)).Point →L[ℤ]
      ((E.baseChange K).toAffine.baseChange (AlgebraicClosure K)).Point :=
    { toLinearMap := toAddEquiv.toAddMonoidHom.toIntLinearMap
      cont := continuous_of_discreteTopology }
  let invCLM : ((E.baseChange K).toAffine.baseChange (AlgebraicClosure K)).Point →L[ℤ]
      (E.baseChange (AlgebraicClosure ℚ)).Point :=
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
            let Q' : (E.baseChange K).toAffine.galoisRepresentation := Q
            have h1 : toAddEquiv (toAddEquiv.symm
                ((E.baseChange K).toAffine.galoisRepresentation.ρ σ Q')) =
                (E.baseChange K).toAffine.galoisRepresentation.ρ σ Q' :=
              toAddEquiv.apply_symm_apply _
            have h2 := hintertwine σ (toAddEquiv.symm Q')
            have h3 : toAddEquiv (toAddEquiv.symm Q') = Q' := toAddEquiv.apply_symm_apply Q'
            rw [h3] at h2
            exact h1.trans h2.symm }
      hom_inv_id := by ext P; exact toAddEquiv.symm_apply_apply P
      inv_hom_id := by ext Q; exact toAddEquiv.apply_symm_apply Q }

/-- Every infinite place `w` of `K` receives a ring hom from an infinite place completion of `ℚ`. -/
private lemma exists_infPlace_hom (K : Type) [Field K] [NumberField K]
    (w : InfinitePlace K) :
    ∃ (v : InfinitePlace ℚ), Nonempty (v.Completion →+* w.Completion) := by
  let v : InfinitePlace ℚ := NumberField.InfinitePlace.mk (Rat.castHom ℂ)
  have hv : v.IsReal := by
    rw [NumberField.InfinitePlace.isReal_iff]
    ext q
    simp
  refine ⟨v, ?_⟩
  by_cases hw : w.IsReal
  · exact ⟨(NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hw).symm.toRingHom.comp
      (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv).toRingHom⟩
  · have hwc : w.IsComplex := NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hw
    exact ⟨(NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hwc).symm.toRingHom.comp
      (Complex.ofRealHom.comp
        (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv).toRingHom)⟩

/-- Every finite place `w` of `K` receives a ring hom from the lying-under finite place
completion of `ℚ`. -/
private lemma exists_finPlace_hom (K : Type) [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) :
    ∃ (v : HeightOneSpectrum (𝓞 ℚ)), Nonempty (v.adicCompletion ℚ →+* w.adicCompletion K) := by
  let iOK : 𝓞 ℚ →+* 𝓞 K := algebraMap (𝓞 ℚ) (𝓞 K)
  let I : Ideal (𝓞 ℚ) := w.asIdeal.comap iOK
  have hprime : I.IsPrime := w.isPrime.comap iOK
  let m : ℕ := Ideal.absNorm w.asIdeal
  have hm1 : 1 < m := NumberField.HeightOneSpectrum.one_lt_absNorm w
  have hm_ne : m ≠ 0 := by omega
  have hm_mem_w : (m : 𝓞 K) ∈ w.asIdeal := Ideal.absNorm_mem w.asIdeal
  have hm_mem_I : (m : 𝓞 ℚ) ∈ I := by
    show iOK (m : 𝓞 ℚ) ∈ w.asIdeal
    simpa using hm_mem_w
  have hne_bot : I ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at hm_mem_I
    exact (Nat.cast_ne_zero.mpr hm_ne) hm_mem_I
  let v : HeightOneSpectrum (𝓞 ℚ) := ⟨I, hprime, hne_bot⟩
  refine ⟨v, ?_⟩
  let f : WithVal (v.valuation ℚ) →+* WithVal (w.valuation K) :=
    (WithVal.equiv (w.valuation K)).symm.toRingHom.comp
      ((algebraMap ℚ K).comp (WithVal.equiv (v.valuation ℚ)).toRingHom)
  have hval_le_one : ∀ y : ℚ, v.valuation ℚ y ≤ 1 → w.valuation K (algebraMap ℚ K y) ≤ 1 := by
    intro y hy
    have hcop_nat : IsCoprime (y.num.natAbs : ℤ) (y.den : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr y.reduced
    have hcop : IsCoprime y.num (y.den : ℤ) := by
      rcases Int.natAbs_eq y.num with h | h
      · simpa [← h] using hcop_nat
      · have h' : y.num = -(y.num.natAbs : ℤ) := by omega
        rw [h']; exact hcop_nat.neg_left
    have hden_not_v : ((y.den : ℤ) : 𝓞 ℚ) ∉ v.asIdeal := by
      intro hden_mem
      have hnum_not : ((y.num : ℤ) : 𝓞 ℚ) ∉ v.asIdeal := by
        intro hnum_mem
        rcases hcop with ⟨a, b, hab⟩
        have h1 : (1 : 𝓞 ℚ) ∈ v.asIdeal := by
          have := v.asIdeal.add_mem (v.asIdeal.mul_mem_left (a : 𝓞 ℚ) hnum_mem)
            (v.asIdeal.mul_mem_left (b : 𝓞 ℚ) hden_mem)
          have hcast : (a : 𝓞 ℚ) * ((y.num : ℤ) : 𝓞 ℚ) + (b : 𝓞 ℚ) * ((y.den : ℤ) : 𝓞 ℚ) = 1 := by
            exact_mod_cast hab
          rwa [hcast] at this
        exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
      have hnum_val : v.valuation ℚ (y.num : ℚ) = 1 := by
        have hcast : algebraMap (𝓞 ℚ) ℚ ((y.num : ℤ) : 𝓞 ℚ) = (y.num : ℚ) := by simp
        rw [← hcast, v.valuation_of_algebraMap]
        exact v.intValuation_eq_one_iff.mpr hnum_not
      have hden_val : v.valuation ℚ (y.den : ℚ) < 1 := by
        have hcast : algebraMap (𝓞 ℚ) ℚ ((y.den : ℤ) : 𝓞 ℚ) = (y.den : ℚ) := by simp
        rw [← hcast, v.valuation_of_algebraMap]
        exact (v.intValuation_lt_one_iff_mem _).mpr hden_mem
      have hden_pos : 0 < v.valuation ℚ (y.den : ℚ) := by
        rw [zero_lt_iff, ne_eq, Valuation.zero_iff]
        exact Nat.cast_ne_zero.mpr y.den_nz
      have hy_eq : y = (y.num : ℚ) / (y.den : ℚ) := (Rat.num_div_den y).symm
      rw [hy_eq, map_div₀, hnum_val, one_div] at hy
      have hle : 1 ≤ v.valuation ℚ (y.den : ℚ) := by
        have := mul_le_mul_of_nonneg_right hy (le_of_lt hden_pos)
        rwa [inv_mul_cancel₀ (ne_of_gt hden_pos), one_mul] at this
      exact not_lt_of_ge hle hden_val
    have hden_not_w : ((y.den : ℤ) : 𝓞 K) ∉ w.asIdeal := by
      intro hmem
      apply hden_not_v
      show iOK ((y.den : ℤ) : 𝓞 ℚ) ∈ w.asIdeal
      simpa using hmem
    have hden_w : w.valuation K (algebraMap ℚ K (y.den : ℚ)) = 1 := by
      have hcast : algebraMap (𝓞 K) K ((y.den : ℤ) : 𝓞 K) = algebraMap ℚ K (y.den : ℚ) := by
        simp
      rw [← hcast, w.valuation_of_algebraMap]
      exact w.intValuation_eq_one_iff.mpr hden_not_w
    have hnum_w : w.valuation K (algebraMap ℚ K (y.num : ℚ)) ≤ 1 := by
      have hcast : algebraMap (𝓞 K) K ((y.num : ℤ) : 𝓞 K) = algebraMap ℚ K (y.num : ℚ) := by
        simp
      rw [← hcast]
      exact w.valuation_le_one (K := K) ((y.num : ℤ) : 𝓞 K)
    have hy_eq : y = (y.num : ℚ) / (y.den : ℚ) := (Rat.num_div_den y).symm
    rw [hy_eq, map_div₀, map_div₀, hden_w, div_one]
    exact hnum_w
  have hm_val_w : w.valuation K (algebraMap ℚ K (m : ℚ)) < 1 := by
    have hcast : algebraMap (𝓞 K) K (m : 𝓞 K) = algebraMap ℚ K (m : ℚ) := by simp
    rw [← hcast, w.valuation_of_algebraMap]
    exact (w.intValuation_lt_one_iff_mem _).mpr hm_mem_w
  have hm_val_v_ne : v.valuation ℚ (m : ℚ) ≠ 0 := by
    rw [ne_eq, Valuation.zero_iff]
    exact Nat.cast_ne_zero.mpr hm_ne
  let negOne : WithZero (Multiplicative ℤ) := WithZero.coe (Multiplicative.ofAdd (-1 : ℤ))
  have hm_val_w_le : w.valuation K (algebraMap ℚ K (m : ℚ)) ≤ negOne := by
    cases hcase : w.valuation K (algebraMap ℚ K (m : ℚ)) with
    | zero => exact zero_le
    | coe a =>
      rw [hcase] at hm_val_w
      have ha : Multiplicative.toAdd a < 0 := by
        have h1 : a < 1 := WithZero.coe_lt_coe.mp hm_val_w
        exact h1
      have hle : Multiplicative.toAdd a ≤ (-1 : ℤ) := by omega
      exact WithZero.coe_le_coe.mpr hle
  have hcont : Continuous f := by
    apply continuous_of_continuousAt_zero f.toAddMonoidHom
    rw [ContinuousAt, map_zero]
    rw [(Valued.hasBasis_nhds_zero (WithVal (v.valuation ℚ)) (WithZero (Multiplicative ℤ))).tendsto_iff
      (Valued.hasBasis_nhds_zero (WithVal (w.valuation K)) (WithZero (Multiplicative ℤ)))]
    intro γ _
    let γ₀ : WithZero (Multiplicative ℤ) := MonoidWithZeroHom.ValueGroup₀.embedding γ.1
    have hγ₀_ne : γ₀ ≠ 0 := by simp [γ₀, γ.ne_zero]
    let n : ℕ := (-Multiplicative.toAdd (WithZero.unzero hγ₀_ne)).toNat + 1
    let xm : WithVal (v.valuation ℚ) := (WithVal.equiv (v.valuation ℚ)).symm (m : ℚ)
    have hxm_ne : (Valued.v (R := WithVal (v.valuation ℚ))).restrict xm ≠ 0 := by
      intro h0
      have h1 := congrArg MonoidWithZeroHom.ValueGroup₀.embedding h0
      rw [Valuation.embedding_restrict, map_zero] at h1
      exact hm_val_v_ne h1
    let δ : (MonoidWithZeroHom.ValueGroup₀ (.ofClass (Valued.v (R := WithVal (v.valuation ℚ)))))ˣ :=
      (Units.mk0 ((Valued.v (R := WithVal (v.valuation ℚ))).restrict xm) hxm_ne) ^ n
    refine ⟨δ, trivial, fun x hx => ?_⟩
    simp only [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding] at hx ⊢
    let y : ℚ := WithVal.equiv (v.valuation ℚ) x
    have hy_lt : v.valuation ℚ y < (v.valuation ℚ (m : ℚ)) ^ n := by
      have hδ_emb : MonoidWithZeroHom.ValueGroup₀.embedding δ.1 = (v.valuation ℚ (m : ℚ)) ^ n := by
        simp only [δ, Units.val_pow_eq_pow_val, Units.val_mk0, map_pow, Valuation.embedding_restrict]
        rfl
      rw [hδ_emb] at hx
      exact hx
    have hdiv_le : v.valuation ℚ (y / (m : ℚ) ^ n) ≤ 1 := by
      rw [map_div₀, map_pow]
      have hpos : 0 < (v.valuation ℚ (m : ℚ)) ^ n := by
        rw [zero_lt_iff]
        exact pow_ne_zero n hm_val_v_ne
      rw [div_le_one₀ hpos]
      exact le_of_lt hy_lt
    have hw_div : w.valuation K (algebraMap ℚ K (y / (m : ℚ) ^ n)) ≤ 1 :=
      hval_le_one _ hdiv_le
    have hw_y : w.valuation K (algebraMap ℚ K y) ≤ negOne ^ n := by
      have hy_eq : y = (y / (m : ℚ) ^ n) * (m : ℚ) ^ n := by
        field_simp [Nat.cast_ne_zero.mpr hm_ne]
      calc
        w.valuation K (algebraMap ℚ K y)
            = w.valuation K (algebraMap ℚ K ((y / (m : ℚ) ^ n) * (m : ℚ) ^ n)) := by
              rw [← hy_eq]
        _ = w.valuation K (algebraMap ℚ K (y / (m : ℚ) ^ n)) *
              (w.valuation K (algebraMap ℚ K (m : ℚ))) ^ n := by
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
  exact ⟨(HeightOneSpectrum.adicCompletion.equiv K w).symm.toRingHom.comp
    ((UniformSpace.Completion.mapRingHom f hcont).comp
      (HeightOneSpectrum.adicCompletion.equiv ℚ v).toRingHom)⟩

/-- Restriction homomorphism on `H¹` induced by `ℚ → K`. -/
private noncomputable def resH1 (E : WeierstrassCurve.Affine ℚ)
    (K : Type) [Field K] [NumberField K] :
    continuousCohomology 1 E.galoisRepresentation →+
      continuousCohomology 1 (E.baseChange K).toAffine.galoisRepresentation :=
  (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap ℚ K))
    (galoisRepIso E K).hom 1).hom.toAddMonoidHom

private lemma resH1_maps_tateShafarevich (E : WeierstrassCurve.Affine ℚ)
    (K : Type) [Field K] [NumberField K]
    {x : continuousCohomology 1 E.galoisRepresentation}
    (hx : x ∈ E.tateShafarevich) :
    resH1 E K x ∈ (E.baseChange K).toAffine.tateShafarevich := by
  have hvanish_of_hom :
      ∀ {L_v L_w : Type} [Field L_v] [Field L_w] [Algebra ℚ L_v] [Algebra K L_w]
        (ψ : L_v →+* L_w),
        (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap ℚ L_v)) (𝟙 _) 1).hom x = 0 →
        (ContinuousCohomology.map (Field.absoluteGaloisGroup.map (algebraMap K L_w)) (𝟙 _) 1).hom
          (resH1 E K x) = 0 := by
    intro L_v L_w _ _ _ _ ψ hx_v
    let φ_K := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
    let φ_w := Field.absoluteGaloisGroup.map (algebraMap K L_w)
    let φ_v := Field.absoluteGaloisGroup.map (algebraMap ℚ L_v)
    let φ_ψ := Field.absoluteGaloisGroup.map ψ
    have hring : (algebraMap K L_w).comp (algebraMap ℚ K) = ψ.comp (algebraMap ℚ L_v) :=
      Subsingleton.elim _ _
    obtain ⟨γ₁, hγ₁⟩ := galois_map_comp_conj (algebraMap ℚ K) (algebraMap K L_w)
    obtain ⟨γ₂, hγ₂⟩ := galois_map_comp_conj (algebraMap ℚ L_v) ψ
    let γ : Field.absoluteGaloisGroup ℚ := γ₁ * γ₂⁻¹
    have hφ_eq : φ_K.comp φ_w = ((conjHom γ).comp φ_v).comp φ_ψ := by
      ext σ
      have h1 : φ_K (φ_w σ) =
          γ₁ * Field.absoluteGaloisGroup.map ((algebraMap K L_w).comp (algebraMap ℚ K)) σ * γ₁⁻¹ :=
        congrArg (fun m => m σ) hγ₁
      have h2 : φ_v (φ_ψ σ) =
          γ₂ * Field.absoluteGaloisGroup.map (ψ.comp (algebraMap ℚ L_v)) σ * γ₂⁻¹ :=
        congrArg (fun m => m σ) hγ₂
      have h3 : Field.absoluteGaloisGroup.map ((algebraMap K L_w).comp (algebraMap ℚ K)) σ =
          Field.absoluteGaloisGroup.map (ψ.comp (algebraMap ℚ L_v)) σ := by
        rw [hring]
      change φ_K (φ_w σ) = γ₁ * γ₂⁻¹ * φ_v (φ_ψ σ) * (γ₁ * γ₂⁻¹)⁻¹
      rw [h1, h3, h2]
      group
    exact vanish_of_conj_square (continuous_galoisAction E) φ_K (galoisRepIso E K).hom
      φ_w φ_v φ_ψ γ hφ_eq hx_v
  rw [WeierstrassCurve.Affine.tateShafarevich, AddSubgroup.mem_inf] at hx ⊢
  rw [ContinuousCohomology.mem_tateShafarevich, ContinuousCohomology.mem_tateShafarevich] at hx ⊢
  constructor
  · intro w
    obtain ⟨v, ⟨ψ⟩⟩ := exists_infPlace_hom K w
    exact hvanish_of_hom ψ (hx.1 v)
  · intro w
    obtain ⟨v, ⟨ψ⟩⟩ := exists_finPlace_hom K w
    exact hvanish_of_hom ψ (hx.2 v)

private noncomputable def resShaHom (E : WeierstrassCurve.Affine ℚ)
    (K : Type) [Field K] [NumberField K] :
    E.tateShafarevich →+ (E.baseChange K).toAffine.tateShafarevich where
  toFun x := ⟨resH1 E K x.1, resH1_maps_tateShafarevich E K x.2⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

end GaloisAndPlaces

/- ============================================================================
Section 3: Quadratic Inflation-Restriction and Finiteness from Mordell-Weil
============================================================================ -/

section QuadraticDescent

open NumberField

/-- Every quadratic extension of `ℚ` is Galois. -/
private lemma isGalois_of_finrank_two (K : Type) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) : IsGalois ℚ K := by
  have hnorm : Normal ℚ K :=
    { toIsAlgebraic := Algebra.IsAlgebraic.of_finite ℚ K
      splits' := fun x => by
        have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
        let p := minpoly ℚ x
        have hdeg_le : p.natDegree ≤ 2 := by
          have hd1 : p.natDegree = Module.finrank ℚ (IntermediateField.adjoin ℚ ({x} : Set K)) := by
            rw [← IntermediateField.adjoin.finrank hx]
          have hd2 : Module.finrank ℚ (IntermediateField.adjoin ℚ ({x} : Set K)) ≤
              Module.finrank ℚ K :=
            Submodule.finrank_le (IntermediateField.adjoin ℚ ({x} : Set K)).toSubmodule
          omega
        have hroot : (p.map (algebraMap ℚ K)).IsRoot x := by
          rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
          exact minpoly.aeval ℚ x
        have hdvd : (Polynomial.X - Polynomial.C x) ∣ p.map (algebraMap ℚ K) :=
          Polynomial.dvd_iff_isRoot.mpr hroot
        rcases hdvd with ⟨q, hq⟩
        have hq_deg : q.natDegree ≤ 1 := by
          have hq0 : q ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hq
            exact (Polynomial.map_ne_zero (minpoly.ne_zero hx)) hq
          have hdeg_prod := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero x) hq0
          rw [← hq, Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ K).injective,
            Polynomial.natDegree_X_sub_C] at hdeg_prod
          omega
        rw [hq]
        exact (Polynomial.Splits.X_sub_C x).mul (Polynomial.Splits.of_natDegree_le_one hq_deg) }
  exact { to_isSeparable := inferInstance, to_normal := hnorm }

/-- Structure of the index-2 open normal subgroup `H = range (map (algebraMap ℚ K)) ⊆ G_ℚ`. -/
private lemma exists_quadratic_coset_rep (K : Type) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) :
    let φ_K := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
    let H : Subgroup (Field.absoluteGaloisGroup ℚ) := φ_K.toMonoidHom.range
    IsOpen (H : Set (Field.absoluteGaloisGroup ℚ)) ∧ H.Normal ∧
      ∃ τ : Field.absoluteGaloisGroup ℚ, τ ∉ H ∧ τ * τ ∈ H ∧
        ∀ g : Field.absoluteGaloisGroup ℚ, g ∈ H ∨ ∃ h ∈ H, g = τ * h := by
  have : IsGalois ℚ K := isGalois_of_finrank_two K hdeg
  have : IsGalois ℚ (AlgebraicClosure ℚ) := isGalois_algClosure ℚ
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) := by
    have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
    have : Algebra.IsAlgebraic K (AlgebraicClosure K) := AlgebraicClosure.isAlgebraic K
    exact Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  have : Normal ℚ (AlgebraicClosure K) :=
    { toIsAlgebraic := inferInstance
      splits' := fun _ => IsAlgClosed.splits _ }
  let φ_K := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
  let H : Subgroup (Field.absoluteGaloisGroup ℚ) := φ_K.toMonoidHom.range
  let e := algClosureEquiv K
  let K_sub : IntermediateField ℚ (AlgebraicClosure ℚ) :=
    (e.symm.toAlgHom.comp (IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K))).fieldRange
  have hK_fin : FiniteDimensional ℚ K_sub := by
    let eK : K ≃ₐ[ℚ] K_sub :=
      AlgEquiv.ofInjectiveField (e.symm.toAlgHom.comp (IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)))
    exact eK.toLinearEquiv.finiteDimensional
  have hH_eq_fix : H = K_sub.fixingSubgroup := by
    ext g
    constructor
    · rintro ⟨σ, rfl⟩
      rintro ⟨y, k, rfl⟩
      apply e.injective
      change e ((φ_K σ).toAlgHom (e.symm (algebraMap K (AlgebraicClosure K) k))) =
        e (e.symm (algebraMap K (AlgebraicClosure K) k))
      rw [algClosureEquiv_commutes, e.apply_symm_apply]
      exact σ.commutes k
    · intro hg
      let σ : Field.absoluteGaloisGroup K :=
        { toRingEquiv := (e.symm.trans (g.trans e)).toRingEquiv
          commutes' := fun k => by
            change e (g.toAlgHom (e.symm (algebraMap K (AlgebraicClosure K) k))) =
              algebraMap K (AlgebraicClosure K) k
            have hk := hg ⟨e.symm (algebraMap K (AlgebraicClosure K) k), k, rfl⟩
            change g.toAlgHom (e.symm (algebraMap K (AlgebraicClosure K) k)) =
              e.symm (algebraMap K (AlgebraicClosure K) k) at hk
            rw [hk, e.apply_symm_apply] }
      refine ⟨σ, ?_⟩
      apply AlgEquiv.ext
      intro x
      apply e.injective
      change e ((φ_K σ).toAlgHom x) = e (g.toAlgHom x)
      rw [algClosureEquiv_commutes]
      change e (g.toAlgHom (e.symm (e x))) = e (g.toAlgHom x)
      rw [e.symm_apply_apply]
  have hopen : IsOpen (H : Set (Field.absoluteGaloisGroup ℚ)) := by
    rw [hH_eq_fix]
    change IsOpen (K_sub.fixingSubgroup : Set Gal(AlgebraicClosure ℚ/ℚ))
    exact (InfiniteGalois.isOpen_iff_finite K_sub).mpr hK_fin
  let eGal : Field.absoluteGaloisGroup ℚ ≃* (AlgebraicClosure K ≃ₐ[ℚ] AlgebraicClosure K) :=
    { toFun := fun g => e.symm.trans (g.trans e)
      invFun := fun σ => e.trans (σ.trans e.symm)
      left_inv := fun g => by
        apply AlgEquiv.ext; intro x
        change e.symm (e (g.toAlgHom (e.symm (e x)))) = g.toAlgHom x
        simp
      right_inv := fun σ => by
        apply AlgEquiv.ext; intro x
        change e (e.symm (σ (e (e.symm x)))) = σ x
        simp
      map_mul' := fun g₁ g₂ => by
        apply AlgEquiv.ext; intro x
        change e ((g₁ * g₂).toAlgHom (e.symm x)) = e (g₁.toAlgHom (e.symm (e (g₂.toAlgHom (e.symm x)))))
        simp [Field.absoluteGaloisGroup.mul_toAlgHom] }
  let resGal : Field.absoluteGaloisGroup ℚ →* (K ≃ₐ[ℚ] K) :=
    (AlgEquiv.restrictNormalHom K).comp eGal.toMonoidHom
  have hker : resGal.ker = H := by
    rw [hH_eq_fix]
    ext g
    simp only [MonoidHom.mem_ker, resGal, MonoidHom.comp_apply, AlgEquiv.ext_iff]
    constructor
    · intro hg
      rintro ⟨y, k, rfl⟩
      apply e.injective
      have h1 : algebraMap K (AlgebraicClosure K) ((eGal g).restrictNormal K k) =
          algebraMap K (AlgebraicClosure K) k :=
        congrArg (algebraMap K (AlgebraicClosure K)) (hg k)
      have h2 := (eGal g).restrictNormal_commutes K k
      rw [h1] at h2
      change e (g.toAlgHom (e.symm (algebraMap K (AlgebraicClosure K) k))) =
        e (e.symm (algebraMap K (AlgebraicClosure K) k))
      rw [e.apply_symm_apply]
      exact h2.symm
    · intro hg k
      apply (algebraMap K (AlgebraicClosure K)).injective
      change algebraMap K (AlgebraicClosure K) ((eGal g).restrictNormal K k) =
        algebraMap K (AlgebraicClosure K) k
      have h2 := (eGal g).restrictNormal_commutes K k
      rw [h2]
      have hk := hg ⟨e.symm (algebraMap K (AlgebraicClosure K) k), k, rfl⟩
      change e (g.toAlgHom (e.symm (algebraMap K (AlgebraicClosure K) k))) =
        algebraMap K (AlgebraicClosure K) k
      have hk' : g.toAlgHom (e.symm (algebraMap K (AlgebraicClosure K) k)) =
          e.symm (algebraMap K (AlgebraicClosure K) k) := hk
      rw [hk', e.apply_symm_apply]
  have hnorm : H.Normal := by rw [← hker]; exact resGal.normal_ker
  have hsurj : Function.Surjective resGal :=
    (AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure K)).comp eGal.surjective
  have hcard : Fintype.card (K ≃ₐ[ℚ] K) = 2 := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ K, hdeg]
  have hne : ∃ τ_K : K ≃ₐ[ℚ] K, τ_K ≠ 1 := by
    by_contra hall
    push Not at hall
    have hle : Fintype.card (K ≃ₐ[ℚ] K) ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun a b => by rw [hall a, hall b]
    omega
  obtain ⟨τ_K, hτ_K_ne⟩ := hne
  have hτ_K_all : ∀ σ : K ≃ₐ[ℚ] K, σ = 1 ∨ σ = τ_K := by
    intro σ
    by_contra h
    push Not at h
    have h3 : 3 ≤ Fintype.card (K ≃ₐ[ℚ] K) := by
      have : ({1, τ_K, σ} : Finset (K ≃ₐ[ℚ] K)).card ≤ Fintype.card (K ≃ₐ[ℚ] K) :=
        Finset.card_le_univ _
      have hc : ({1, τ_K, σ} : Finset (K ≃ₐ[ℚ] K)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simpa using h.2.symm
        · simp [hτ_K_ne.symm, h.1.symm]
      omega
    omega
  have hτ_K_sq : τ_K * τ_K = 1 := by
    rcases hτ_K_all (τ_K * τ_K) with h1 | h2
    · exact h1
    · exfalso; exact hτ_K_ne (mul_left_cancel (h2.trans (mul_one τ_K).symm))
  obtain ⟨τ, hτ⟩ := hsurj τ_K
  refine ⟨hopen, hnorm, τ, ?_, ?_, ?_⟩
  · change τ ∉ H; rw [← hker, MonoidHom.mem_ker, hτ]; exact hτ_K_ne
  · change τ * τ ∈ H; rw [← hker, MonoidHom.mem_ker, map_mul, hτ, hτ_K_sq]
  · intro g
    rcases hτ_K_all (resGal g) with h1 | h2
    · left; change g ∈ H; rw [← hker, MonoidHom.mem_ker]; exact h1
    · right
      refine ⟨τ⁻¹ * g, ?_, by group⟩
      change τ⁻¹ * g ∈ H
      rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, hτ, h2, inv_mul_cancel]

/-- Quadratic inflation-restriction kernel is 2-torsion. -/
private lemma ker_resH1_two_torsion (E : WeierstrassCurve.Affine ℚ)
    (K : Type) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) :
    ∀ x : continuousCohomology 1 E.galoisRepresentation,
      resH1 E K x = 0 → (2 : ℕ) • x = 0 := by
  let A := E.galoisRepresentation
  let A_K := (E.baseChange K).toAffine.galoisRepresentation
  let φ_K := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
  let pt := galoisRepIso E K
  let H : Subgroup (Field.absoluteGaloisGroup ℚ) := φ_K.toMonoidHom.range
  obtain ⟨hH_open, hH_norm, τ, hτ_not, hτ_sq, hcoset⟩ := exists_quadratic_coset_rep K hdeg
  have hH_open' : IsOpen (H : Set (Field.absoluteGaloisGroup ℚ)) := hH_open
  have hH_closed : IsClosed (H : Set (Field.absoluteGaloisGroup ℚ)) := by
    have hcompl : (H : Set (Field.absoluteGaloisGroup ℚ))ᶜ =
        (fun g => τ * g) '' (H : Set (Field.absoluteGaloisGroup ℚ)) := by
      ext g
      simp only [Set.mem_compl_iff, SetLike.mem_coe, Set.mem_image]
      constructor
      · intro hg
        rcases hcoset g with h1 | ⟨h, hh, rfl⟩
        · exact (hg h1).elim
        · exact ⟨h, hh, rfl⟩
      · rintro ⟨h, hh, rfl⟩ hmem
        have : τ ∈ H := by
          have := H.mul_mem hmem (H.inv_mem hh)
          simpa [mul_assoc] using this
        exact hτ_not this
    rw [← isOpen_compl_iff, hcompl]
    exact (Homeomorph.mulLeft τ).isOpenMap _ hH_open'
  let B : AddSubgroup A :=
    { carrier := { Q : A | (∀ h ∈ H, A.ρ h Q = Q) ∧ A.ρ τ Q = -Q }
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        exact ⟨fun h hh => by rw [map_add, ha.1 h hh, hb.1 h hh],
          by rw [map_add, ha.2, hb.2, neg_add]⟩
      neg_mem' := fun {a} ha => by
        exact ⟨fun h hh => by rw [map_neg, ha.1 h hh],
          by rw [map_neg, ha.2]⟩ }
  let fFun (Q : A) : Field.absoluteGaloisGroup ℚ → A := fun g => if g ∈ H then 0 else Q
  have hfFun_cont : ∀ Q : A, Continuous (fFun Q) := by
    intro Q
    refine continuous_iff_isClosed.mpr fun s _ => ?_
    by_cases h0 : (0 : A) ∈ s <;> by_cases hQ : Q ∈ s
    · convert isClosed_univ; ext g; simp only [Set.mem_preimage, Set.mem_univ, iff_true, fFun]
      split_ifs <;> assumption
    · convert hH_closed; ext g; simp only [Set.mem_preimage, SetLike.mem_coe, fFun]
      split_ifs with hg <;> simp [hg, h0, hQ]
    · convert hH_open'.isClosed_compl; ext g; simp only [Set.mem_preimage, Set.mem_compl_iff,
        SetLike.mem_coe, fFun]
      split_ifs with hg <;> simp [hg, h0, hQ]
    · convert isClosed_empty; ext g; simp only [Set.mem_preimage, Set.mem_empty_iff_false,
        iff_false, fFun]
      split_ifs <;> assumption
  let cMap (Q : A) : C(Field.absoluteGaloisGroup ℚ, C(Field.absoluteGaloisGroup ℚ, A)) :=
    let c0 : C(Field.absoluteGaloisGroup ℚ, A) := ⟨fun g₂ => fFun Q g₂, hfFun_cont Q⟩
    let c1 : C(Field.absoluteGaloisGroup ℚ, A) :=
      ⟨fun g₂ => fFun Q g₂ - Q, (hfFun_cont Q).sub continuous_const⟩
    ⟨fun g₁ => if g₁ ∈ H then c0 else c1, by
      refine continuous_iff_isClosed.mpr fun s _ => ?_
      by_cases h0 : c0 ∈ s <;> by_cases h1 : c1 ∈ s
      · convert isClosed_univ; ext g; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
        split_ifs <;> assumption
      · convert hH_closed; ext g; simp only [Set.mem_preimage, SetLike.mem_coe]
        split_ifs with hg <;> simp [hg, h0, h1]
      · convert hH_open'.isClosed_compl; ext g; simp only [Set.mem_preimage, Set.mem_compl_iff,
          SetLike.mem_coe]
        split_ifs with hg <;> simp [hg, h0, h1]
      · convert isClosed_empty; ext g; simp only [Set.mem_preimage, Set.mem_empty_iff_false,
          iff_false]
        split_ifs <;> assumption⟩
  have hcMap_apply : ∀ (Q : A) (g₁ g₂ : Field.absoluteGaloisGroup ℚ),
      cMap Q g₁ g₂ = fFun Q g₂ - fFun Q g₁ := by
    intro Q g₁ g₂
    by_cases hg₁ : g₁ ∈ H <;> simp [cMap, fFun, hg₁]
  have hcMap_inv : ∀ Q : B, cMap Q.1 ∈ (resolutionX A 2).ρ.invariants := by
    intro Q
    rw [ContRepresentation.mem_invariants]
    intro g
    ext g₁ g₂
    change A.ρ g (cMap Q.1 (g⁻¹ * g₁) (g⁻¹ * g₂)) = cMap Q.1 g₁ g₂
    rw [hcMap_apply, hcMap_apply, map_sub]
    rcases hcoset g with hgH | ⟨h, hh, rfl⟩
    · have hmem : ∀ x, g⁻¹ * x ∈ H ↔ x ∈ H := fun x =>
        ⟨fun hx => by simpa [mul_assoc] using H.mul_mem hgH hx,
         fun hx => H.mul_mem (H.inv_mem hgH) hx⟩
      have hact : ∀ x, A.ρ g (fFun Q.1 (g⁻¹ * x)) = fFun Q.1 x := by
        intro x
        by_cases hx : x ∈ H
        · simp [fFun, hx, (hmem x).mpr hx]
        · simp [fFun, hx, (hmem x).not.mpr hx, Q.2.1 g hgH]
      rw [hact g₂, hact g₁]
    · have hmem : ∀ x, (τ * h)⁻¹ * x ∈ H ↔ x ∉ H := by
        intro x
        constructor
        · intro h1 hx
          have h2 : τ⁻¹ ∈ H := by
            have := H.mul_mem (H.mul_mem hh h1) (H.inv_mem hx)
            simpa [mul_assoc] using this
          have h3 : τ ∈ H := by simpa using H.inv_mem h2
          exact hτ_not h3
        · intro hx
          rcases hcoset x with hxH | ⟨h', hh', rfl⟩
          · exact (hx hxH).elim
          · have : (τ * h)⁻¹ * (τ * h') = h⁻¹ * h' := by group
            rw [this]
            exact H.mul_mem (H.inv_mem hh) hh'
      have hact : ∀ x, A.ρ (τ * h) (fFun Q.1 ((τ * h)⁻¹ * x)) = fFun Q.1 x - Q.1 := by
        intro x
        by_cases hx : x ∈ H
        · have hx' : (τ * h)⁻¹ * x ∉ H := (hmem x).not.mpr (not_not.mpr hx)
          change A.ρ (τ * h) (if (τ * h)⁻¹ * x ∈ H then 0 else Q.1) =
            (if x ∈ H then 0 else Q.1) - Q.1
          rw [if_neg hx', if_pos hx, zero_sub, map_mul]
          change A.ρ τ (A.ρ h Q.1) = -Q.1
          rw [Q.2.1 h hh, Q.2.2]
        · have hx' : (τ * h)⁻¹ * x ∈ H := (hmem x).mpr hx
          change A.ρ (τ * h) (if (τ * h)⁻¹ * x ∈ H then 0 else Q.1) =
            (if x ∈ H then 0 else Q.1) - Q.1
          rw [if_pos hx', if_neg hx, map_zero, sub_self]
      rw [hact g₂, hact g₁, sub_sub_sub_cancel_right]
  let cCocycle (Q : B) : ((homogeneousCochains A).d 1 2).hom.ker :=
    ⟨cochain1Mk A (cMap Q.1) (hcMap_inv Q), by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      refine Subtype.ext (ContinuousMap.ext fun g₀ => ContinuousMap.ext fun g₁ =>
        ContinuousMap.ext fun g₂ => ?_)
      rw [d12_apply]
      change cMap Q.1 g₁ g₂ - (cMap Q.1 g₀ g₂ - cMap Q.1 g₀ g₁) = 0
      rw [hcMap_apply, hcMap_apply, hcMap_apply]
      abel⟩
  let Ψ : B →+ continuousCohomology 1 A :=
    { toFun := fun Q => h1Mk A (cCocycle Q)
      map_zero' := by
        have h0 : cCocycle 0 = 0 := by
          refine Subtype.ext (Subtype.ext (ContinuousMap.ext fun g₁ => ContinuousMap.ext fun g₂ => ?_))
          change cMap 0 g₁ g₂ = 0; rw [hcMap_apply]; simp [fFun]
        rw [h0, map_zero]
      map_add' := fun Q₁ Q₂ => by
        rw [← map_add]
        congr 1
        refine Subtype.ext (Subtype.ext (ContinuousMap.ext fun g₁ => ContinuousMap.ext fun g₂ => ?_))
        change cMap (Q₁.1 + Q₂.1) g₁ g₂ = cMap Q₁.1 g₁ g₂ + cMap Q₂.1 g₁ g₂
        rw [hcMap_apply, hcMap_apply, hcMap_apply]
        by_cases hg₁ : g₁ ∈ H <;> by_cases hg₂ : g₂ ∈ H <;>
          simp only [fFun, hg₁, hg₂, ↓reduceIte, zero_sub, sub_zero, sub_self, add_zero,
            neg_add] }
  have hker_sub_range : ∀ x : (resH1 E K).ker, x.1 ∈ Set.range Ψ := by
    intro ⟨x, hx⟩
    obtain ⟨σ, rfl⟩ := h1Mk_surjective A x
    have hx0 : (ContinuousCohomology.map φ_K pt.hom 1).hom (h1Mk A σ) = 0 := hx
    rw [map_h1Mk, h1Mk_eq_zero_iff] at hx0
    obtain ⟨β, hβ⟩ := hx0
    let P : A := pt.inv.hom (β.1 1)
    let α₀ : C(Field.absoluteGaloisGroup ℚ, A) := ⟨fun g => A.ρ g P, continuous_galoisAction E P⟩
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
      change β.1 h₂ - β.1 h₁ = pt.hom.hom (σ.1.1 (φ_K h₁) (φ_K h₂)) at hβ_app
      rw [cochain0_apply A_K β h₂, cochain0_apply A_K β h₁] at hβ_app
      have hpt_inj : Function.Injective pt.hom.hom := by
        intro a b hab
        have := congrArg pt.inv.hom hab
        have hcomp : CategoryStruct.comp pt.hom pt.inv = 𝟙 _ := pt.hom_inv_id
        simpa [← TopRep.comp_apply, hcomp] using this
      apply hpt_inj
      rw [map_zero]
      have hdα_app : dα.1.1 (φ_K h₁) (φ_K h₂) = A.ρ (φ_K h₂) P - A.ρ (φ_K h₁) P :=
        d01_apply A α (φ_K h₁) (φ_K h₂)
      change pt.hom.hom (σ.1.1 (φ_K h₁) (φ_K h₂) - dα.1.1 (φ_K h₁) (φ_K h₂)) = 0
      rw [hdα_app, map_sub, map_sub, ← hβ_app]
      have hP : pt.hom.hom P = β.1 1 := by
        have hcomp : CategoryStruct.comp pt.inv pt.hom = 𝟙 _ := pt.inv_hom_id
        have h := congrArg (fun f : A_K ⟶ A_K => f.hom (β.1 1)) hcomp
        exact h
      have hc1 := TopRep.hom_comm_apply pt.hom h₁ P
      have hc2 := TopRep.hom_comm_apply pt.hom h₂ P
      change pt.hom.hom (A.ρ (φ_K h₁) P) = A_K.ρ h₁ (pt.hom.hom P) at hc1
      change pt.hom.hom (A.ρ (φ_K h₂) P) = A_K.ρ h₂ (pt.hom.hom P) at hc2
      rw [hc1, hc2, hP, sub_self]
    let Q : A := σ'.1.1 1 τ
    have hQ_H : ∀ h ∈ H, A.ρ h Q = Q := by
      intro h hh
      have hinv : A.ρ h (σ'.1.1 1 τ) = σ'.1.1 h (h * τ) := by
        have := cochain1_invariant A σ'.1 h h (h * τ)
        simpa [mul_assoc] using this
      rw [hinv]
      have hconj : τ⁻¹ * h * τ ∈ H := hH_norm.conj_mem' h hh τ
      let h' := τ⁻¹ * h * τ
      have hht : h * τ = τ * h' := by simp [h', mul_assoc]
      rw [hht]
      have hc1 := cocycle1_add A σ' h 1 (τ * h')
      have hc2 := cocycle1_add A σ' 1 τ (τ * h')
      have hzero1 : σ'.1.1 h 1 = 0 := hσ'_H h hh 1 H.one_mem
      have hzero2 : σ'.1.1 τ (τ * h') = 0 := by
        have := cochain1_invariant A σ'.1 τ τ (τ * h')
        rw [← (by simpa [mul_assoc] using this : A.ρ τ (σ'.1.1 1 h') = σ'.1.1 τ (τ * h'))]
        rw [hσ'_H 1 H.one_mem h' hconj, map_zero]
      rw [← hc1, hzero1, zero_add, ← hc2, hzero2, add_zero]
    have hQ_τ : A.ρ τ Q = -Q := by
      have hinv : A.ρ τ (σ'.1.1 1 τ) = σ'.1.1 τ (τ * τ) := by
        have := cochain1_invariant A σ'.1 τ τ (τ * τ)
        simpa [mul_assoc] using this
      rw [hinv]
      have hc := cocycle1_add A σ' 1 τ (τ * τ)
      rw [hσ'_H 1 H.one_mem (τ * τ) hτ_sq] at hc
      exact eq_neg_of_add_eq_zero_right hc
    refine ⟨⟨Q, hQ_H, hQ_τ⟩, ?_⟩
    dsimp only
    rw [← hσ'_class]
    change h1Mk A (cCocycle ⟨Q, hQ_H, hQ_τ⟩) = h1Mk A σ'
    congr 1
    refine Subtype.ext (Subtype.ext (ContinuousMap.ext fun g₁ => ContinuousMap.ext fun g₂ => ?_))
    change cMap Q g₁ g₂ = σ'.1.1 g₁ g₂
    rw [hcMap_apply]
    have h1g : ∀ g, σ'.1.1 1 g = fFun Q g := by
      intro g
      rcases hcoset g with hg | ⟨h, hh, rfl⟩
      · have hg' : g ∈ H := hg
        simp [fFun, hg', hσ'_H 1 H.one_mem g hg']
      · have hnot : τ * h ∉ H := by
          intro hmem
          have : τ ∈ H := by simpa [mul_assoc] using H.mul_mem hmem (H.inv_mem hh)
          exact hτ_not this
        simp only [fFun, hnot, ↓reduceIte]
        have hc := cocycle1_add A σ' 1 τ (τ * h)
        have hzero : σ'.1.1 τ (τ * h) = 0 := by
          have := cochain1_invariant A σ'.1 τ τ (τ * h)
          rw [← (by simpa [mul_assoc] using this : A.ρ τ (σ'.1.1 1 h) = σ'.1.1 τ (τ * h))]
          rw [hσ'_H 1 H.one_mem h hh, map_zero]
        rw [← hc, hzero, add_zero]
    have hc := cocycle1_add A σ' 1 g₁ g₂
    rw [h1g g₁, h1g g₂] at hc
    exact (eq_sub_of_add_eq' hc).symm
  have hΨ_two : ∀ R : B, Ψ (R + R) = 0 := by
    intro R
    change h1Mk A (cCocycle (R + R)) = 0
    rw [h1Mk_eq_zero_iff]
    let α₀ : C(Field.absoluteGaloisGroup ℚ, A) :=
      ⟨fun g => A.ρ g (-R.1), continuous_galoisAction E (-R.1)⟩
    have hα₀ : α₀ ∈ (resolutionX A 1).ρ.invariants := by
      rw [ContRepresentation.mem_invariants]
      intro g; ext y
      change (A.ρ g * A.ρ (g⁻¹ * y)) (-R.1) = A.ρ y (-R.1)
      rw [← map_mul]; simp
    refine ⟨cochain0Mk A α₀ hα₀, ?_⟩
    refine Subtype.ext (ContinuousMap.ext fun g₁ => ContinuousMap.ext fun g₂ => ?_)
    rw [d01_apply]
    change A.ρ g₂ (-R.1) - A.ρ g₁ (-R.1) = cMap (R.1 + R.1) g₁ g₂
    rw [hcMap_apply]
    have hact : ∀ g, A.ρ g (-R.1) = fFun (R.1 + R.1) g - R.1 := by
      intro g
      change A.ρ g (-R.1) = (if g ∈ H then 0 else R.1 + R.1) - R.1
      rcases hcoset g with hg | ⟨h, hh, rfl⟩
      · have hg' : g ∈ H := hg
        rw [if_pos hg', zero_sub, map_neg, R.2.1 g hg']
      · have hh' : h ∈ H := hh
        have hnot : τ * h ∉ H := by
          intro hmem
          have hτ_in : τ ∈ H := by simpa [mul_assoc] using H.mul_mem hmem (H.inv_mem hh')
          exact hτ_not hτ_in
        rw [if_neg hnot, map_mul]
        change A.ρ τ (A.ρ h (-R.1)) = (R.1 + R.1) - R.1
        rw [map_neg, R.2.1 h hh', map_neg, R.2.2, neg_neg, add_sub_cancel_right]
    rw [hact g₂, hact g₁, sub_sub_sub_cancel_right]
  intro x hx
  obtain ⟨Q, hQ⟩ := hker_sub_range ⟨x, hx⟩
  dsimp only at hQ
  rw [two_nsmul, ← hQ, ← map_add, hΨ_two Q]

/-- **2-Torsion Kernel of Quadratic Base-Change Restriction on `Ш(E/ℚ)`**. -/
private theorem exists_resSha_two_torsion_ker
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (K : Type) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 2) :
    ∃ r : E.tateShafarevich →+ (E.baseChange K).toAffine.tateShafarevich,
      ∀ x, r x = 0 → (2 : ℕ) • x = 0 := by
  refine ⟨resShaHom E K, fun x hx => ?_⟩
  apply Subtype.ext
  have h1 : resH1 E K x.1 = 0 := congrArg Subtype.val hx
  exact ker_resH1_two_torsion E K hdeg x.1 h1

end QuadraticDescent

end ShaTwoTorsionKerSub2

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro E _ K _ _ _ hdeg
  exact ShaTwoTorsionKerSub2.exists_resSha_two_torsion_ker E K hdeg
