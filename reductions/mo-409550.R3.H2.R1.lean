import OMAReductions.R_mo_409550_R3
import Mathlib

/-!
Adapted under Apache License 2.0 from OpenAI, "The irrationality exponent of pi is 2" (2026),
https://github.com/openai/math (path lean/OAI/NumberTheory/PiExponent, Apache-2.0),
and MathOverflow answer 515940 (https://mathoverflow.net/a/515940).
-/

namespace OAI
theorem transcendental_ne_zero {R A : Type*} [CommRing R] [Nontrivial R] [Ring A] [Algebra R A]
    {x : A} (hx : Transcendental R x) : x ≠ 0 :=
  fun h => hx (h ▸ isAlgebraic_zero)
end OAI

section -- OAI.NumberTheory.PiExponent.Approximation.CoherentTwistPresentation
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace PiExponent.CoherentTwist
universe u
variable {R : CommRingCat.{u}} (M : (Spec R).Modules) [M.IsQuasicoherent]
public abbrev affineSections (U : (Spec R).Opens) :=
  (modulesSpecToSheaf.obj M).obj.obj (op U)
public abbrev principalRestriction (r : R) :=
  ((modulesSpecToSheaf.obj M).obj.map (PrimeSpectrum.basicOpen r).leTop.op).hom
theorem principalRestriction_localizes (r : R) :
    IsLocalizedModule.Away r (principalRestriction M r) :=
  ((isIso_fromTildeΓ_iff_isLocalizing M).mp inferInstance) r
theorem principal_section_extends (r : R)
    (x : affineSections M (PrimeSpectrum.basicOpen r)) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ y : affineSections M ⊤,
      principalRestriction M r y = r ^ n • x := by
  let := principalRestriction_localizes M r
  obtain ⟨N, y, hy⟩ := (inferInstance : IsLocalizedModule.Away r
    (principalRestriction M r)).surj _ _ x
  refine ⟨N, fun n hn => ⟨r ^ (n - N) • y, ?_⟩⟩
  rw [map_smul, ← hy, ← mul_smul, ← pow_add, Nat.sub_add_cancel hn]
theorem principal_section_zero (r : R) (x : affineSections M ⊤)
    (hx : principalRestriction M r x = 0) :
    ∃ N : ℕ, ∀ n ≥ N, r ^ n • x = 0 := by
  let := principalRestriction_localizes M r
  obtain ⟨⟨_, N, rfl⟩, hN⟩ :=
    (IsLocalizedModule.eq_zero_iff (.powers r) (principalRestriction M r)).mp hx
  change r ^ N • x = 0 at hN
  refine ⟨N, fun n hn => ?_⟩
  rw [← Nat.sub_add_cancel hn, pow_add, mul_smul, hN, smul_zero]
theorem finite_principal_sections_extend {ι : Type*} [Fintype ι] (r : R)
    (x : ι → affineSections M (PrimeSpectrum.basicOpen r)) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ y : ι → affineSections M ⊤,
      ∀ i, principalRestriction M r (y i) = r ^ n • x i := by
  classical
  choose N hN using fun i => principal_section_extends M r (x i)
  refine ⟨Finset.univ.sup N, fun n hn => ?_⟩
  have hn' (i : ι) : N i ≤ n :=
    (Finset.le_sup (f := N) (Finset.mem_univ i)).trans hn
  choose y hy using fun i => hN i n (hn' i)
  exact ⟨y, hy⟩
theorem finite_principal_sections_zero {ι : Type*} [Fintype ι] (r : R)
    (x : ι → affineSections M ⊤)
    (hx : ∀ i, principalRestriction M r (x i) = 0) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ i, r ^ n • x i = 0 := by
  classical
  choose N hN using fun i => principal_section_zero M r (x i) (hx i)
  refine ⟨Finset.univ.sup N, fun n hn i => ?_⟩
  exact hN i n ((Finset.le_sup (f := N) (Finset.mem_univ i)).trans hn)
open TopologicalSpace
variable {X : Scheme.{u}} {P Q : X.Modules}
lemma app_zero_of_restrict (φ : P ⟶ Q) (U W : X.Opens) (hW : W ≤ U)
    (h : (Scheme.Modules.restrictFunctor U.ι).map φ = 0) : φ.app W = 0 := by
  have hz := congrArg (fun q : P.restrict U.ι ⟶ Q.restrict U.ι =>
    q.app (U.ι ⁻¹ᵁ W)) h
  have he : U.ι ''ᵁ U.ι ⁻¹ᵁ W = W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr hW]
  change φ.app (U.ι ''ᵁ U.ι ⁻¹ᵁ W) = 0 at hz
  suffices hh : ∀ A : X.Opens, A = W → φ.app A = 0 → φ.app W = 0 from hh _ he hz
  intro A hA hφ
  subst A
  exact hφ
lemma eq_zero_of_local (φ : P ⟶ Q)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      (Scheme.Modules.restrictFunctor U.ι).map φ = 0) : φ = 0 := by
  ext W m
  change φ.app W m = 0
  let F : (X : TopCat).Sheaf AddCommGrpCat := (SheafOfModules.toSheaf X.ringCatSheaf).obj Q
  apply TopCat.Presheaf.section_ext F W (φ.app W m) 0
  intro x hx
  obtain ⟨U,hxU,hU⟩ := h x
  let V : X.Opens := W ⊓ U
  have hv : φ.app V = 0 := app_zero_of_restrict φ U V inf_le_right hU
  change Q.presheaf.germ W x hx (φ.app W m) = Q.presheaf.germ W x hx 0
  rw [← TopCat.Presheaf.germ_res_apply Q.presheaf (homOfLE (show V ≤ W from inf_le_left))
    x (show x ∈ V from ⟨hx,hxU⟩)]
  have hn := CategoryTheory.congr_fun (φ.mapPresheaf.naturality
    (homOfLE (show V ≤ W from inf_le_left)).op) m
  change φ.app V (P.presheaf.map (homOfLE inf_le_left).op m) =
    Q.presheaf.map (homOfLE inf_le_left).op (φ.app W m) at hn
  rw [← hn,hv]
  simp
lemma epi_of_local (φ : P ⟶ Q)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Epi ((Scheme.Modules.restrictFunctor U.ι).map φ)) : Epi φ := by
  apply (Preadditive.epi_iff_cancel_zero _).mpr
  intro T g hg
  apply eq_zero_of_local
  intro x
  obtain ⟨U,hx,hU⟩ := h x
  let := hU
  refine ⟨U,hx,?_⟩
  apply (cancel_epi ((Scheme.Modules.restrictFunctor U.ι).map φ)).mp
  rw [← Functor.map_comp,hg,Functor.map_zero,comp_zero]
lemma mono_of_local (φ : P ⟶ Q)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      Mono ((Scheme.Modules.restrictFunctor U.ι).map φ)) : Mono φ := by
  apply (Preadditive.mono_iff_cancel_zero _).mpr
  intro T g hg
  apply eq_zero_of_local
  intro x
  obtain ⟨U, hx, hU⟩ := h x
  let := hU
  refine ⟨U, hx, ?_⟩
  apply (cancel_mono ((Scheme.Modules.restrictFunctor U.ι).map φ)).mp
  rw [← Functor.map_comp, hg, Functor.map_zero, zero_comp]
lemma exact_of_local (S : ShortComplex X.Modules)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      (S.map (Scheme.Modules.restrictFunctor U.ι)).Exact) : S.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology]
  apply (IsZero.iff_id_eq_zero _).mpr
  apply eq_zero_of_local
  intro x
  obtain ⟨U, hx, hU⟩ := h x
  have hz : IsZero ((Scheme.Modules.restrictFunctor U.ι).obj S.homology) :=
    ((ShortComplex.exact_iff_isZero_homology _).mp hU).of_iso
      (S.mapHomologyIso (Scheme.Modules.restrictFunctor U.ι)).symm
  refine ⟨U, hx, ?_⟩
  rw [CategoryTheory.Functor.map_id]
  exact hz.eq_of_src _ _
end PiExponent.CoherentTwist
namespace PiExponentSeshadri.Geometry
open MonoidalCategory
variable {X : Scheme}
private lemma tensorRestrict_natural {C D : Type*} [Category C] [Category D]
    [mC : MonoidalCategory C] [mD : MonoidalCategory D] (R F : C ⥤ D) [F.OplaxMonoidal]
    (e : R ≅ F) {M N P Q : C} (f : M ⟶ N) (g : P ⟶ Q) :
    R.map (f ⊗ₘ g) ≫ (e.hom.app (N ⊗ Q) ≫
      Functor.OplaxMonoidal.δ F N Q ≫ (e.inv.app N ⊗ₘ e.inv.app Q)) =
    (e.hom.app (M ⊗ P) ≫ Functor.OplaxMonoidal.δ F M P ≫
      (e.inv.app M ⊗ₘ e.inv.app P)) ≫ (R.map f ⊗ₘ R.map g) := by
  rw [← Category.assoc, e.hom.naturality, Category.assoc,
    ← Category.assoc (F.map (f ⊗ₘ g)), ← Functor.OplaxMonoidal.δ_natural,
    Category.assoc, tensorHom_comp_tensorHom, e.inv.naturality,
    e.inv.naturality, ← tensorHom_comp_tensorHom]
  simp only [Category.assoc]
private lemma modulePresheafTensorRestrict_natural_aux (U : X.Opens)
    {M N P Q : PresheafOfModules X.ringCatSheaf.obj}
    (f : M ⟶ N) (g : P ⟶ Q) :
    type_of% (tensorRestrict_natural
    (C := PresheafOfModules (X.presheaf ⋙ forget₂ CommRingCat RingCat))
    (D := PresheafOfModules
      ((U.ι.opensFunctor.op ⋙ X.presheaf) ⋙ forget₂ CommRingCat RingCat))
    (mC := PresheafOfModules.monoidalCategory (R := X.presheaf))
    (mD := PresheafOfModules.monoidalCategory
      (R := U.ι.opensFunctor.op ⋙ X.presheaf))
    (modulePresheafRestrict U.ι)
    (PresheafOfModules.pushforward₀OfCommRingCat U.ι.opensFunctor X.presheaf)
    (modulePresheafRestrictOpensIso U) f g) :=
  tensorRestrict_natural
    (C := PresheafOfModules (X.presheaf ⋙ forget₂ CommRingCat RingCat))
    (D := PresheafOfModules
      ((U.ι.opensFunctor.op ⋙ X.presheaf) ⋙ forget₂ CommRingCat RingCat))
    (mC := PresheafOfModules.monoidalCategory (R := X.presheaf))
    (mD := PresheafOfModules.monoidalCategory
      (R := U.ι.opensFunctor.op ⋙ X.presheaf))
    (modulePresheafRestrict U.ι)
    (PresheafOfModules.pushforward₀OfCommRingCat U.ι.opensFunctor X.presheaf)
    (modulePresheafRestrictOpensIso U) f g
lemma modulePresheafTensorRestrict_natural (U : X.Opens)
    {M N P Q : PresheafOfModules X.ringCatSheaf.obj}
    (f : M ⟶ N) (g : P ⟶ Q) :
    (modulePresheafRestrict U.ι).map
        (OAI.pmcrTensorHom (R := X.presheaf) f g) ≫
      (modulePresheafTensorRestrict U N Q).hom =
    (modulePresheafTensorRestrict U M P).hom ≫
      OAI.pmcrTensorHom (R := U.toScheme.presheaf)
        ((modulePresheafRestrict U.ι).map f) ((modulePresheafRestrict U.ι).map g) := by
  dsimp only [modulePresheafTensorRestrict, Iso.trans_hom, Iso.symm_hom,
    Functor.Monoidal.μIso_inv, tensorIso_hom]
  exact modulePresheafTensorRestrict_natural_aux U f g
lemma moduleTensorRestrict_natural (U : X.Opens) {M N P Q : X.Modules}
    (f : M ⟶ N) (g : P ⟶ Q) :
    (Scheme.Modules.restrictFunctor U.ι).map (moduleTensorMap f g) ≫
      (moduleTensorRestrict U N Q).hom =
    (moduleTensorRestrict U M P).hom ≫
      moduleTensorMap ((Scheme.Modules.restrictFunctor U.ι).map f)
        ((Scheme.Modules.restrictFunctor U.ι).map g) := by
  let K : PresheafOfModules X.ringCatSheaf.obj ⥤ X.Modules :=
    PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  let R : X.Modules ⥤ U.toScheme.Modules := Scheme.Modules.restrictFunctor U.ι
  let Rpre : PresheafOfModules X.ringCatSheaf.obj ⥤
      PresheafOfModules U.toScheme.ringCatSheaf.obj := modulePresheafRestrict U.ι
  let S : PresheafOfModules U.toScheme.ringCatSheaf.obj ⥤ U.toScheme.Modules :=
    PresheafOfModules.sheafification (𝟙 U.toScheme.ringCatSheaf.obj)
  let e : K ⋙ R ≅ Rpre ⋙ S := moduleSheafificationRestrict U.ι
  let h := OAI.pmcrTensorHom (R := X.presheaf) f.val g.val
  let k := OAI.pmcrTensorHom (R := U.toScheme.presheaf)
    (Rpre.map f.val) (Rpre.map g.val)
  let a := (modulePresheafTensorRestrict U M.val P.val).hom
  let b := (modulePresheafTensorRestrict U N.val Q.val).hom
  change R.map (K.map h) ≫ (e.hom.app _ ≫ S.map b) =
    (e.hom.app _ ≫ S.map a) ≫ S.map k
  have ht : Rpre.map h ≫ b = a ≫ k := modulePresheafTensorRestrict_natural U f.val g.val
  calc
    _ = (R.map (K.map h) ≫ e.hom.app _) ≫ S.map b :=
      (Category.assoc _ _ _).symm
    _ = (e.hom.app _ ≫ S.map (Rpre.map h)) ≫ S.map b :=
      congrArg (· ≫ S.map b) (e.hom.naturality h)
    _ = e.hom.app _ ≫ (S.map (Rpre.map h) ≫ S.map b) := Category.assoc _ _ _
    _ = e.hom.app _ ≫ S.map (Rpre.map h ≫ b) :=
      congrArg (e.hom.app _ ≫ ·) (S.map_comp _ _).symm
    _ = e.hom.app _ ≫ S.map (a ≫ k) :=
      congrArg (fun t => e.hom.app _ ≫ S.map t) ht
    _ = e.hom.app _ ≫ (S.map a ≫ S.map k) :=
      congrArg (e.hom.app _ ≫ ·) (S.map_comp _ _)
    _ = _ := (Category.assoc _ _ _).symm
public def moduleTensorRightFunctor (L : X.Modules) : X.Modules ⥤ X.Modules where
  obj M := moduleTensor X M L
  map f := moduleTensorMap f (𝟙 L)
  map_id M := moduleTensorMap_id M L
  map_comp f g := by simpa using moduleTensorMap_comp f g (𝟙 L) (𝟙 L)
@[simp] theorem moduleTensorIso_hom {M N P Q : X.Modules}
    (e : M ≅ N) (f : P ≅ Q) :
    (moduleTensorIso e f).hom = moduleTensorMap e.hom f.hom := rfl
theorem moduleTensorRightUnit_natural {M N : X.Modules} (f : M ⟶ N) :
    moduleTensorMap f (𝟙 (structureSheaf X)) ≫ (moduleTensorRightUnit N).hom =
      (moduleTensorRightUnit M).hom ≫ f := by
  let : MonoidalCategory (PresheafOfModules X.ringCatSheaf.obj) :=
    PresheafOfModules.monoidalCategory (R := X.presheaf)
  let S : PresheafOfModules X.ringCatSheaf.obj ⥤ X.Modules :=
    PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  let adj := PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf)
    (𝟙 X.ringCatSheaf.obj)
  change S.map (f.val ⊗ₘ 𝟙 _) ≫ (S.map (ρ_ N.val).hom ≫ adj.counit.app N) =
    (S.map (ρ_ M.val).hom ≫ adj.counit.app M) ≫ f
  have hu : (f.val ⊗ₘ 𝟙 _) ≫ (ρ_ N.val).hom = (ρ_ M.val).hom ≫ f.val := by
    simpa only [tensorHom_id] using rightUnitor_naturality f.val
  have hS : S.map (f.val ⊗ₘ 𝟙 _) ≫ S.map (ρ_ N.val).hom =
      S.map (ρ_ M.val).hom ≫ S.map f.val :=
    (S.map_comp _ _).symm.trans ((congrArg S.map hu).trans (S.map_comp _ _))
  calc
    _ = (S.map (f.val ⊗ₘ 𝟙 _) ≫ S.map (ρ_ N.val).hom) ≫ adj.counit.app N :=
      (Category.assoc _ _ _).symm
    _ = (S.map (ρ_ M.val).hom ≫ S.map f.val) ≫ adj.counit.app N :=
      congrArg (· ≫ adj.counit.app N) hS
    _ = S.map (ρ_ M.val).hom ≫ (S.map f.val ≫ adj.counit.app N) :=
      Category.assoc _ _ _
    _ = S.map (ρ_ M.val).hom ≫ (adj.counit.app M ≫ f) :=
      congrArg (S.map (ρ_ M.val).hom ≫ ·) (adj.counit.naturality f)
    _ = _ := (Category.assoc _ _ _).symm
public def moduleTensorFrame (M : X.Modules) {L : X.Modules}
    (e : L ≅ structureSheaf X) : moduleTensor X M L ≅ M :=
  moduleTensorIso (Iso.refl M) e ≪≫ moduleTensorRightUnit M
theorem moduleTensorFrame_natural {M N L : X.Modules}
    (f : M ⟶ N) (e : L ≅ structureSheaf X) :
    moduleTensorMap f (𝟙 L) ≫ (moduleTensorFrame N e).hom =
      (moduleTensorFrame M e).hom ≫ f := by
  simp only [moduleTensorFrame, Iso.trans_hom, moduleTensorIso_hom, Iso.refl_hom]
  calc
    _ = moduleTensorMap f e.hom ≫ (moduleTensorRightUnit N).hom := by
      rw [← Category.assoc, ← moduleTensorMap_comp]
      simp only [Category.comp_id, Category.id_comp]
    _ = moduleTensorMap (𝟙 M) e.hom ≫
        moduleTensorMap f (𝟙 (structureSheaf X)) ≫ (moduleTensorRightUnit N).hom := by
      rw [← Category.assoc, ← moduleTensorMap_comp]
      simp only [Category.comp_id, Category.id_comp]
    _ = _ := by rw [moduleTensorRightUnit_natural, Category.assoc]
public def moduleTensorRestrictFrame (U : X.Opens) (L : X.Modules)
    (e : L.restrict U.ι ≅ structureSheaf U.toScheme) :
    moduleTensorRightFunctor L ⋙ Scheme.Modules.restrictFunctor U.ι ≅
      Scheme.Modules.restrictFunctor U.ι :=
  NatIso.ofComponents
    (fun M => moduleTensorRestrict U M L ≪≫ moduleTensorFrame (M.restrict U.ι) e)
    (by
      intro M N f
      change (Scheme.Modules.restrictFunctor U.ι).map (moduleTensorMap f (𝟙 L)) ≫
          ((moduleTensorRestrict U N L).hom ≫ (moduleTensorFrame (N.restrict U.ι) e).hom) =
        ((moduleTensorRestrict U M L).hom ≫ (moduleTensorFrame (M.restrict U.ι) e).hom) ≫
          (Scheme.Modules.restrictFunctor U.ι).map f
      rw [← Category.assoc, moduleTensorRestrict_natural, Category.assoc,
        CategoryTheory.Functor.map_id, moduleTensorFrame_natural, Category.assoc])
theorem moduleTensorMap_epi {M N : X.Modules} (f : M ⟶ N) [Epi f]
    (L : LineBundle X) : Epi (moduleTensorMap f (𝟙 L.sheaf)) := by
  apply PiExponent.CoherentTwist.epi_of_local
  intro x
  obtain ⟨U, hx, ⟨e⟩⟩ := L.locallyRankOne x
  refine ⟨U, hx, ?_⟩
  let F : X.Modules ⥤ U.toScheme.Modules := Scheme.Modules.restrictFunctor U.ι
  let E : moduleTensorRightFunctor L.sheaf ⋙ F ≅ F := moduleTensorRestrictFrame U L.sheaf e
  have h : F.map (moduleTensorMap f (𝟙 L.sheaf)) =
      (E.app M).hom ≫ F.map f ≫ (E.app N).inv := by
    exact ((E.app N).eq_comp_inv.mpr (E.hom.naturality f)).trans
      (Category.assoc _ _ _)
  rw [h]
  let : Epi (F.map f) := inferInstanceAs
    (Epi ((Scheme.Modules.restrictFunctor U.ι).map f))
  let : IsIso (E.app M).hom := (E.app M).isIso_hom
  let : IsIso (E.app N).inv := (E.app N).isIso_inv
  exact (inferInstance : Epi (C := U.toScheme.Modules)
    ((E.app M).hom ≫ F.map f ≫ (E.app N).inv))
theorem moduleTensorMap_mono {M N : X.Modules} (f : M ⟶ N) [Mono f]
    (L : LineBundle X) : Mono (moduleTensorMap f (𝟙 L.sheaf)) := by
  apply PiExponent.CoherentTwist.mono_of_local
  intro x
  obtain ⟨U, hx, ⟨e⟩⟩ := L.locallyRankOne x
  refine ⟨U, hx, ?_⟩
  let F : X.Modules ⥤ U.toScheme.Modules := Scheme.Modules.restrictFunctor U.ι
  let E : moduleTensorRightFunctor L.sheaf ⋙ F ≅ F := moduleTensorRestrictFrame U L.sheaf e
  have h : F.map (moduleTensorMap f (𝟙 L.sheaf)) =
      (E.app M).hom ≫ F.map f ≫ (E.app N).inv := by
    exact ((E.app N).eq_comp_inv.mpr (E.hom.naturality f)).trans
      (Category.assoc _ _ _)
  rw [h]
  let : Mono (F.map f) := inferInstanceAs
    (Mono ((Scheme.Modules.restrictFunctor U.ι).map f))
  let : IsIso (E.app M).hom := (E.app M).isIso_hom
  let : IsIso (E.app N).inv := (E.app N).isIso_inv
  exact (inferInstance : Mono (C := U.toScheme.Modules)
    ((E.app M).hom ≫ F.map f ≫ (E.app N).inv))
public instance moduleTensorRightFunctor_preservesZero (L : LineBundle X) :
    (moduleTensorRightFunctor L.sheaf).PreservesZeroMorphisms where
  map_zero M N := by
    apply PiExponent.CoherentTwist.eq_zero_of_local
    intro x
    obtain ⟨U, hx, ⟨e⟩⟩ := L.locallyRankOne x
    refine ⟨U, hx, ?_⟩
    let E := moduleTensorRestrictFrame U L.sheaf e
    apply (cancel_mono (E.app N).hom).mp
    rw [zero_comp]
    change ((moduleTensorRightFunctor L.sheaf ⋙ Scheme.Modules.restrictFunctor U.ι).map
      (0 : M ⟶ N)) ≫ E.hom.app N = 0
    rw [E.hom.naturality, CategoryTheory.Functor.map_zero, comp_zero]
theorem moduleTensorRightFunctor_exact (L : LineBundle X)
    (S : ShortComplex X.Modules) (hS : S.Exact) :
    (S.map (moduleTensorRightFunctor L.sheaf)).Exact := by
  apply PiExponent.CoherentTwist.exact_of_local
  intro x
  obtain ⟨U, hx, ⟨e⟩⟩ := L.locallyRankOne x
  refine ⟨U, hx, ?_⟩
  exact ShortComplex.exact_of_iso
    (S.mapNatIso (moduleTensorRestrictFrame U L.sheaf e)).symm
    (hS.map (Scheme.Modules.restrictFunctor U.ι))
theorem moduleTensorRightFunctor_shortExact (L : LineBundle X)
    (S : ShortComplex X.Modules) (hS : S.ShortExact) :
    (S.map (moduleTensorRightFunctor L.sheaf)).ShortExact where
  exact := moduleTensorRightFunctor_exact L S hS.exact
  mono_f := by
    have := hS.mono_f
    exact moduleTensorMap_mono S.f L
  epi_g := by
    have := hS.epi_g
    exact moduleTensorMap_epi S.g L
public instance moduleTensorRightFunctor_additive (L : LineBundle X) :
    (moduleTensorRightFunctor L.sheaf).Additive where
  map_add {M N} {f g} := by
    apply sub_eq_zero.mp
    apply PiExponent.CoherentTwist.eq_zero_of_local
    intro x
    obtain ⟨U, hx, ⟨e⟩⟩ := L.locallyRankOne x
    refine ⟨U, hx, ?_⟩
    let F := Scheme.Modules.restrictFunctor U.ι
    let T := moduleTensorRightFunctor L.sheaf
    let E := moduleTensorRestrictFrame U L.sheaf e
    have h (a : M ⟶ N) : F.map (T.map a) =
        (E.app M).hom ≫ F.map a ≫ (E.app N).inv := by
      apply (cancel_mono (E.app N).hom).mp
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact E.hom.naturality a
    change F.map (T.map (f + g) - (T.map f + T.map g)) = 0
    rw [F.map_sub, F.map_add, h (f+g), h f, h g, F.map_add,
      Preadditive.add_comp, Preadditive.comp_add, sub_self]
public def moduleTwistFunctor (L : LineBundle X) : ℕ → X.Modules ⥤ X.Modules
  | 0 => 𝟭 _
  | n + 1 => moduleTwistFunctor L n ⋙ moduleTensorRightFunctor L.sheaf
public instance moduleTwistFunctor_additive (L : LineBundle X) (n : ℕ) :
    (moduleTwistFunctor L n).Additive := by
  induction n with
  | zero => change (𝟭 X.Modules).Additive; infer_instance
  | succ n ih =>
    change (moduleTwistFunctor L n ⋙ moduleTensorRightFunctor L.sheaf).Additive
    infer_instance
theorem moduleTwistFunctor_add (L : LineBundle X) (m n : ℕ) :
    moduleTwistFunctor L (m+n) = moduleTwistFunctor L m ⋙ moduleTwistFunctor L n := by
  induction n with
  | zero =>
    change moduleTwistFunctor L m = moduleTwistFunctor L m ⋙ 𝟭 _
    rfl
  | succ n ih =>
    change moduleTwistFunctor L (m+n) ⋙ moduleTensorRightFunctor L.sheaf =
      moduleTwistFunctor L m ⋙ (moduleTwistFunctor L n ⋙ moduleTensorRightFunctor L.sheaf)
    rw [ih]
    rfl
theorem moduleTwistFunctor_shortExact (L : LineBundle X) (n : ℕ)
    (S : ShortComplex X.Modules) (hS : S.ShortExact) :
    (S.map (moduleTwistFunctor L n)).ShortExact := by
  induction n with
  | zero => exact hS
  | succ n ih =>
    change ((S.map (moduleTwistFunctor L n)).map
      (moduleTensorRightFunctor L.sheaf)).ShortExact
    exact moduleTensorRightFunctor_shortExact L (S.map (moduleTwistFunctor L n)) ih
public def moduleTensorComm (M N : X.Modules) : moduleTensor X M N ≅ moduleTensor X N M := by
  let : MonoidalCategory (PresheafOfModules X.ringCatSheaf.obj) :=
    PresheafOfModules.monoidalCategory (R := X.presheaf)
  let : SymmetricCategory (PresheafOfModules X.ringCatSheaf.obj) :=
    PresheafOfModules.symmetricCategory (R := X.presheaf)
  exact (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso (β_ M.val N.val)
public def moduleTwistUnitIso (L : LineBundle X) : ∀ n : ℕ,
    (moduleTwistFunctor L n).obj (structureSheaf X) ≅ modulePow X L.sheaf n
  | 0 => Iso.refl _
  | n+1 => moduleTensorIso (moduleTwistUnitIso L n) (Iso.refl L.sheaf) ≪≫
      moduleTensorComm (modulePow X L.sheaf n) L.sheaf
end PiExponentSeshadri.Geometry
end
end OAI
end

section -- OAI.NumberTheory.PiExponent.Approximation.LinePowerLaws
namespace OAI
noncomputable section
universe u v
namespace PiExponent.NumericalAmpleness
open CategoryTheory AlgebraicGeometry
lemma isIso_of_locally_isIso {X : Scheme} {M N : X.Modules} (f : M ⟶ N)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ IsIso ((Scheme.Modules.restrictFunctor U.ι).map f)) :
    IsIso f := by
  have : Mono f := PiExponent.CoherentTwist.mono_of_local f (fun x => by
    obtain ⟨U,hx,hi⟩ := h x
    have := hi
    exact ⟨U,hx,inferInstance⟩)
  have : Epi f := PiExponent.CoherentTwist.epi_of_local f (fun x => by
    obtain ⟨U,hx,hi⟩ := h x
    have := hi
    exact ⟨U,hx,inferInstance⟩)
  exact isIso_of_mono_of_epi f
end PiExponent.NumericalAmpleness
namespace PiExponentSeshadri.TensorLocalization
open CategoryTheory MonoidalCategory
universe v' u'
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] (F : C ⥤ D)
lemma map_tensor_right_unit {P Q L : C} (f : P ⟶ Q) (e : L ≅ 𝟙_ C)
    [IsIso (F.map f)] : IsIso (F.map (f ⊗ₘ 𝟙 L)) := by
  let ε (A : C) : A ⊗ L ≅ A := tensorIso (Iso.refl A) e ≪≫ ρ_ A
  have h : (f ⊗ₘ 𝟙 L) ≫ (ε Q).hom = (ε P).hom ≫ f := by
    simp only [ε, Iso.trans_hom, tensorIso_hom, Iso.refl_hom]
    rw [← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
    have ht : f ⊗ₘ e.hom = (𝟙 P ⊗ₘ e.hom) ≫ (f ⊗ₘ 𝟙 (𝟙_ C)) := by
      rw [tensorHom_comp_tensorHom]
      simp only [Category.id_comp, Category.comp_id]
    rw [ht, Category.assoc, tensorHom_id, rightUnitor_naturality, Category.assoc]
  have hh : IsIso (F.map ((f ⊗ₘ 𝟙 L) ≫ (ε Q).hom)) := by
    rw [h, F.map_comp]
    infer_instance
  rw [F.map_comp] at hh
  exact (isIso_comp_right_iff _ _).mp hh
end PiExponentSeshadri.TensorLocalization
namespace PiExponentSeshadri.Geometry
section
open CategoryTheory AlgebraicGeometry TopologicalSpace MonoidalCategory
open scoped AlgebraicGeometry
variable {X : Scheme}
lemma sheafification_tensor_right_isIso
    {P Q : PresheafOfModules X.ringCatSheaf.obj} (f : P ⟶ Q) (L : LineBundle X)
    [IsIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map f)] :
    IsIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
      (OAI.pmcrTensorHom (R := X.presheaf) f (𝟙 L.sheaf.val))) := by
  let F : PresheafOfModules X.ringCatSheaf.obj ⥤ X.Modules :=
    PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  apply PiExponent.NumericalAmpleness.isIso_of_locally_isIso
  intro x
  obtain ⟨U, hx, ⟨e⟩⟩ := L.locallyRankOne x
  refine ⟨U, hx, ?_⟩
  let R : PresheafOfModules X.ringCatSheaf.obj ⥤
      PresheafOfModules U.toScheme.ringCatSheaf.obj := modulePresheafRestrict U.ι
  let S : PresheafOfModules U.toScheme.ringCatSheaf.obj ⥤ U.toScheme.Modules :=
    PresheafOfModules.sheafification (𝟙 U.toScheme.ringCatSheaf.obj)
  let : MonoidalCategory (PresheafOfModules U.toScheme.ringCatSheaf.obj) :=
    PresheafOfModules.monoidalCategory (R := U.toScheme.presheaf)
  have hf : IsIso (S.map (R.map f)) := by
    apply (NatIso.isIso_map_iff (moduleSheafificationRestrict U.ι) f).mp
    change IsIso ((Scheme.Modules.restrictFunctor U.ι).map (F.map f))
    let : IsIso (F.map f) := inferInstanceAs
      (IsIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map f))
    exact (Scheme.Modules.restrictFunctor U.ι).map_isIso (F.map f)
  let ep : R.obj L.sheaf.val ≅ 𝟙_ (PresheafOfModules U.toScheme.ringCatSheaf.obj) :=
    (SheafOfModules.forget _).mapIso e
  have ht : IsIso (S.map ((R.map f) ⊗ₘ 𝟙 (R.obj L.sheaf.val))) :=
    TensorLocalization.map_tensor_right_unit S (R.map f) ep
  apply (NatIso.isIso_map_iff (moduleSheafificationRestrict U.ι) _).mpr
  let g := OAI.pmcrTensorHom (R := X.presheaf) f (𝟙 L.sheaf.val)
  change IsIso (S.map (R.map g))
  have heq := modulePresheafTensorRestrict_natural U f (𝟙 L.sheaf.val)
  let : IsIso (S.map (modulePresheafTensorRestrict U P L.sheaf.val).hom) :=
    (S.mapIso (modulePresheafTensorRestrict U P L.sheaf.val)).isIso_hom
  let : IsIso (S.map (modulePresheafTensorRestrict U Q L.sheaf.val).hom) :=
    (S.mapIso (modulePresheafTensorRestrict U Q L.sheaf.val)).isIso_hom
  have hcomp : IsIso (S.map (R.map g ≫
      (modulePresheafTensorRestrict U Q L.sheaf.val).hom)) := by
    erw [heq, S.map_comp]
    have ht' : IsIso (S.map
        (OAI.pmcrTensorHom (R := U.toScheme.presheaf)
          (R.map f) (R.map (𝟙 L.sheaf.val)))) := by
      rw [R.map_id]
      exact ht
    exact (inferInstance : IsIso (C := U.toScheme.Modules)
      (S.map (modulePresheafTensorRestrict U P L.sheaf.val).hom ≫ S.map
        (OAI.pmcrTensorHom (R := U.toScheme.presheaf)
          (R.map f) (R.map (𝟙 L.sheaf.val)))))
  erw [S.map_comp] at hcomp
  exact (isIso_comp_right_iff (C := U.toScheme.Modules) _ _).mp hcomp
end
open CategoryTheory AlgebraicGeometry TopologicalSpace MonoidalCategory BraidedCategory
open scoped AlgebraicGeometry
variable {X : Scheme}
lemma sheafification_tensor_left_isIso
    {P Q : PresheafOfModules X.ringCatSheaf.obj} (f : P ⟶ Q) (L : LineBundle X)
    [IsIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map f)] :
    IsIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
      (OAI.pmcrTensorHom (R := X.presheaf) (𝟙 L.sheaf.val) f)) := by
  let : MonoidalCategory (PresheafOfModules X.ringCatSheaf.obj) :=
    PresheafOfModules.monoidalCategory (R := X.presheaf)
  let : SymmetricCategory (PresheafOfModules X.ringCatSheaf.obj) :=
    PresheafOfModules.symmetricCategory (R := X.presheaf)
  let F : PresheafOfModules X.ringCatSheaf.obj ⥤ X.Modules :=
    PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  have : IsIso (F.map (f ⊗ₘ 𝟙 L.sheaf.val)) := sheafification_tensor_right_isIso f L
  let : IsIso (F.map (β_ L.sheaf.val P).hom) :=
    (F.mapIso (β_ L.sheaf.val P)).isIso_hom
  have h : IsIso (F.map ((𝟙 L.sheaf.val ⊗ₘ f) ≫ (β_ L.sheaf.val Q).hom)) := by
    rw [braiding_naturality, F.map_comp]
    exact (inferInstance : IsIso (C := X.Modules)
      (F.map (β_ L.sheaf.val P).hom ≫ F.map (f ⊗ₘ 𝟙 L.sheaf.val)))
  rw [F.map_comp] at h
  exact (isIso_comp_right_iff _ _).mp h
public def sheafificationTensorRight (P : PresheafOfModules X.ringCatSheaf.obj)
    (L : LineBundle X) :
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
      (OAI.pmcrTensorObj (R := X.presheaf) P L.sheaf.val) ≅
    moduleTensor X ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj P)
      L.sheaf := by
  let F := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  let η := (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app P
  have : IsIso (F.map η) :=
    isIso_of_comp_hom_eq_id _
      ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).left_triangle_components P)
  let ht : IsIso (F.map (OAI.pmcrTensorHom
      (R := X.presheaf) η (𝟙 L.sheaf.val))) := sheafification_tensor_right_isIso η L
  exact @asIso _ _ _ _ (F.map (OAI.pmcrTensorHom (R := X.presheaf)
    η (𝟙 L.sheaf.val))) ht
public def sheafificationTensorLeft (P : PresheafOfModules X.ringCatSheaf.obj)
    (L : LineBundle X) :
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
      (OAI.pmcrTensorObj (R := X.presheaf) L.sheaf.val P) ≅
    moduleTensor X L.sheaf
      ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj P) := by
  let F := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  let η := (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app P
  have : IsIso (F.map η) :=
    isIso_of_comp_hom_eq_id _
      ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).left_triangle_components P)
  let ht : IsIso (F.map (OAI.pmcrTensorHom
      (R := X.presheaf) (𝟙 L.sheaf.val) η)) := sheafification_tensor_left_isIso η L
  exact @asIso _ _ _ _ (F.map (OAI.pmcrTensorHom (R := X.presheaf)
    (𝟙 L.sheaf.val) η)) ht
public def lineTensorAssoc (L M N : LineBundle X) :
    moduleTensor X (moduleTensor X L.sheaf M.sheaf) N.sheaf ≅
      moduleTensor X L.sheaf (moduleTensor X M.sheaf N.sheaf) := by
  let : MonoidalCategory (PresheafOfModules X.ringCatSheaf.obj) :=
    PresheafOfModules.monoidalCategory (R := X.presheaf)
  exact (sheafificationTensorRight (L.sheaf.val ⊗ M.sheaf.val) N).symm ≪≫
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso
      (α_ L.sheaf.val M.sheaf.val N.sheaf.val) ≪≫
    sheafificationTensorLeft (M.sheaf.val ⊗ N.sheaf.val) L
public def linePowerAdd (L : LineBundle X) : ∀ m n : ℕ,
    modulePow X L.sheaf (m + n) ≅
      moduleTensor X (modulePow X L.sheaf m) (modulePow X L.sheaf n)
  | 0, n => by
      simpa only [Nat.zero_add, modulePow, structureSheaf] using (moduleTensorUnit (modulePow X L.sheaf n)).symm
  | m + 1, n => by
      rw [Nat.succ_add]
      exact moduleTensorIso (Iso.refl _) (linePowerAdd L m n) ≪≫
        (lineTensorAssoc L (L.pow m) (L.pow n)).symm
public def linePowerMul (L : LineBundle X) (m : ℕ) : ∀ n : ℕ,
    modulePow X (modulePow X L.sheaf m) n ≅ modulePow X L.sheaf (m * n)
  | 0 => Iso.refl _
  | n + 1 => by
      rw [Nat.mul_succ, Nat.add_comm (m * n) m]
      exact moduleTensorIso (Iso.refl _) (linePowerMul L m n) ≪≫
        (linePowerAdd L m (m * n)).symm
end PiExponentSeshadri.Geometry
end
end OAI
end

section -- OAI.NumberTheory.PiExponent.Approximation.LinePullback
namespace OAI
namespace PiExponentSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
variable {X Y : Scheme.{0}}
public instance opensMap_final (f : Y ⟶ X) : (Opens.map f.base).Final := by
  let : PreservesLimit (Functor.empty.{0} X.Opens) (Opens.map f.base) := by
    apply preservesLimit_of_preserves_limit_cone (isTerminalTop (α := X.Opens))
    exact (isLimitMapConeEmptyConeEquiv (Opens.map f.base) (⊤ : X.Opens)).symm isTerminalTop
  infer_instance
public def pullbackRestrictIso (f : Y ⟶ X) (L : X.Modules) (U : X.Opens) :
    ((Scheme.Modules.pullback f).obj L).restrict (f ⁻¹ᵁ U).ι ≅
      (Scheme.Modules.pullback (f ∣_ U)).obj (L.restrict U.ι) :=
  (Scheme.Modules.restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).app _ ≪≫
  (Scheme.Modules.pullbackComp (f ⁻¹ᵁ U).ι f).app L ≪≫
  (Scheme.Modules.pullbackCongr (morphismRestrict_ι f U).symm).app L ≪≫
  ((Scheme.Modules.pullbackComp (f ∣_ U) U.ι).app L).symm ≪≫
  (Scheme.Modules.pullback (f ∣_ U)).mapIso
    ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app L).symm
public def LineBundle.pullback (L : LineBundle X) (f : Y ⟶ X) : LineBundle Y where
  sheaf := (Scheme.Modules.pullback f).obj L.sheaf
  locallyRankOne y := by
    obtain ⟨U,hy,⟨e⟩⟩ := L.locallyRankOne (f y)
    refine ⟨f ⁻¹ᵁ U,hy,⟨pullbackRestrictIso f L.sheaf U ≪≫
      (Scheme.Modules.pullback (f ∣_ U)).mapIso e ≪≫ ?_⟩⟩
    letI : (Opens.map (f ∣_ U).base).Final := opensMap_final (f ∣_ U)
    letI : (SheafOfModules.pushforward (f ∣_ U).toRingCatSheafHom).IsRightAdjoint :=
      inferInstanceAs (Scheme.Modules.pushforward (f ∣_ U)).IsRightAdjoint
    let hu : IsIso (SheafOfModules.pullbackObjUnitToUnit (f ∣_ U).toRingCatSheafHom) :=
      SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal (f ∣_ U).toRingCatSheafHom
    let a : (SheafOfModules.pullback (f ∣_ U).toRingCatSheafHom).obj
        (SheafOfModules.unit U.toScheme.ringCatSheaf) ≅
        SheafOfModules.unit (f ⁻¹ᵁ U).toScheme.ringCatSheaf :=
      @asIso _ _ _ _ (SheafOfModules.pullbackObjUnitToUnit (f ∣_ U).toRingCatSheafHom) hu
    exact { hom := a.hom, inv := a.inv, hom_inv_id := a.hom_inv_id, inv_hom_id := a.inv_hom_id }
end
end PiExponentSeshadri.Geometry
end OAI
end

section -- OAI.NumberTheory.PiExponent.Approximation.TensorPure
namespace OAI
noncomputable section
namespace PiExponentSeshadri.TensorPure
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open PiExponentSeshadri.Geometry
open MonoidalCategory
variable {X Y : Scheme.{0}}
private local instance sectionModule {X : Scheme.{0}}
    (P : PresheafOfModules X.ringCatSheaf.obj) (U : X.Opens) :
    Module Γ(X, U) (P.obj (op U)) := (P.obj (op U)).isModule
public abbrev presheaf (M N : X.Modules) :=
  OAI.pmcrTensorObj (R := X.presheaf) M.val N.val
public abbrev adj (X : Scheme.{0}) :=
  PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)
public def pure (M N : X.Modules) (U : X.Opens) (m : M.val.obj (op U)) (n : N.val.obj (op U)) :
    (moduleTensor X M N).val.obj (op U) :=
  (((adj X).unit.app (presheaf M N)).app (op U)).hom (m ⊗ₜ[Γ(X,U)] n)
@[simp] lemma pure_add_left (M N : X.Modules) (U : X.Opens) (m m' : M.val.obj (op U)) (n : N.val.obj (op U)) :
    pure M N U (m+m') n = pure M N U m n + pure M N U m' n := by
  unfold pure
  rw [TensorProduct.add_tmul]
  exact map_add _ _ _
@[simp] lemma pure_add_right (M N : X.Modules) (U : X.Opens) (m : M.val.obj (op U)) (n n' : N.val.obj (op U)) :
    pure M N U m (n+n') = pure M N U m n + pure M N U m n' := by
  unfold pure
  rw [TensorProduct.tmul_add]
  exact map_add _ _ _
@[simp] lemma pure_smul_left (M N : X.Modules) (U : X.Opens) (a : Γ(X,U)) (m : M.val.obj (op U)) (n : N.val.obj (op U)) :
    pure M N U (a • m) n = a • pure M N U m n := by
  unfold pure
  rw [← TensorProduct.smul_tmul']
  exact map_smul _ _ _
@[simp] lemma pure_smul_right (M N : X.Modules) (U : X.Opens) (a : Γ(X,U)) (m : M.val.obj (op U)) (n : N.val.obj (op U)) :
    pure M N U m (a • n) = a • pure M N U m n := by
  simp only [pure]
  rw [TensorProduct.tmul_smul]
  exact map_smul _ _ _
lemma pure_restrict (M N : X.Modules) {U V : X.Opens} (i : V ⟶ U)
    (m : M.val.obj (op U)) (n : N.val.obj (op U)) :
    (moduleTensor X M N).val.map i.op (pure M N U m n) =
      pure M N V (M.val.map i.op m) (N.val.map i.op n) := by
  exact (PresheafOfModules.naturality_apply ((adj X).unit.app (presheaf M N)) i.op
    (m ⊗ₜ[Γ(X,U)] n)).symm
lemma map_pure {M N P Q : X.Modules} (f : M ⟶ P) (g : N ⟶ Q)
    (U : X.Opens) (m : M.val.obj (op U)) (n : N.val.obj (op U)) :
    (moduleTensorMap f g).app U (pure M N U m n) =
      pure P Q U (f.app U m) (g.app U n) := by
  have h := (adj X).unit.naturality
    (OAI.pmcrTensorHom (R := X.presheaf) f.val g.val)
  exact (congrArg (fun q => q.app (op U) (m ⊗ₜ[Γ(X,U)] n)) h).symm
lemma hom_ext {M N P : X.Modules} {f g : moduleTensor X M N ⟶ P}
    (h : ∀ U m n, f.app U (pure M N U m n) = g.app U (pure M N U m n)) : f = g := by
  apply ((adj X).homEquiv (presheaf M N) P).injective
  ext U : 1
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m n
  exact h U.unop m n
lemma sheafify_restrict_unit (f : X ⟶ Y) [IsOpenImmersion f]
    (P : PresheafOfModules Y.ringCatSheaf.obj) :
    (modulePresheafRestrict f).map ((adj Y).unit.app P) ≫
      ((moduleSheafificationRestrict f).hom.app P).val =
    (adj X).unit.app ((modulePresheafRestrict f).obj P) := by
  let a := adj Y
  let b := Scheme.Modules.restrictAdjunction f
  let c := modulePresheafRestrictAdjunction f
  let d := adj X
  apply (c.homEquiv _ _).injective
  erw [Adjunction.homEquiv_unit,Functor.map_comp]
  have hn := c.unit_naturality (a.unit.app P)
  rw [← Category.assoc,hn]
  have he := Adjunction.unit_leftAdjointUniq_hom_app (a.comp b) (c.comp d) P
  have ha := a.comp_unit_app b P
  have hd := c.comp_unit_app d P
  let G : Y.Modules ⥤ PresheafOfModules Y.ringCatSheaf.obj :=
    SheafOfModules.forget Y.ringCatSheaf ⋙
      PresheafOfModules.restrictScalars (𝟙 Y.ringCatSheaf.obj)
  let I : X.Modules ⥤ Y.Modules := Scheme.Modules.pushforward f
  have hh := congrArg (fun h => h ≫ (I ⋙ G).map
    (((a.comp b).leftAdjointUniq (c.comp d)).hom.app P)) ha
  exact hh.symm.trans (he.trans hd)
lemma presheaf_restrict_pure (U : X.Opens) (M N : X.Modules)
    (V : U.toScheme.Opens)
    (m : M.val.obj (op (U.ι ''ᵁ V))) (n : N.val.obj (op (U.ι ''ᵁ V))) :
    ((modulePresheafTensorRestrict U M.val N.val).hom.app (op V)).hom
      (m ⊗ₜ[Γ(X,U.ι ''ᵁ V)] n) = (show ((modulePresheafRestrict U.ι).obj M.val).obj (op V) from m) ⊗ₜ[Γ(U.toScheme,V)]
      (show ((modulePresheafRestrict U.ι).obj N.val).obj (op V) from n) := by
  rfl
lemma restrict_pure (U : X.Opens) (M N : X.Modules) (V : U.toScheme.Opens)
    (m : M.val.obj (op (U.ι ''ᵁ V))) (n : N.val.obj (op (U.ι ''ᵁ V))) :
    (moduleTensorRestrict U M N).hom.app V
      (pure M N (U.ι ''ᵁ V) m n) =
      pure (M.restrict U.ι) (N.restrict U.ι) V m n := by
  have h := sheafify_restrict_unit U.ι (presheaf M N)
  have h' := congrArg (fun q => q.app (op V) (m ⊗ₜ[Γ(X,U.ι ''ᵁ V)] n)) h
  have hn := (adj U.toScheme).unit.naturality
    (modulePresheafTensorRestrict U M.val N.val).hom
  have hn' := congrArg (fun q => q.app (op V) (m ⊗ₜ[Γ(X,U.ι ''ᵁ V)] n)) hn
  change (((PresheafOfModules.sheafification (𝟙 U.toScheme.ringCatSheaf.obj)).map
    (modulePresheafTensorRestrict U M.val N.val).hom).val.app (op V))
    (((moduleSheafificationRestrict U.ι).hom.app (presheaf M N)).val.app (op V)
      (pure M N (U.ι ''ᵁ V) m n)) = _
  simp only [PresheafOfModules.comp_app] at h' hn'
  change (((moduleSheafificationRestrict U.ι).hom.app (presheaf M N)).val.app (op V))
    (pure M N (U.ι ''ᵁ V) m n) = _ at h'
  rw [h']
  refine hn'.symm.trans ?_
  change (((adj U.toScheme).unit.app (presheaf (M.restrict U.ι) (N.restrict U.ι))).app (op V))
    (((modulePresheafTensorRestrict U M.val N.val).hom.app (op V))
      (m ⊗ₜ[Γ(X,U.ι ''ᵁ V)] n)) = _
  exact congrArg (fun t => (((adj U.toScheme).unit.app
    (presheaf (M.restrict U.ι) (N.restrict U.ι))).app (op V)) t)
      (presheaf_restrict_pure U M N V m n)
lemma restrict_pure_inv (U : X.Opens) (M N : X.Modules) (V : U.toScheme.Opens)
    (m : M.val.obj (op (U.ι ''ᵁ V))) (n : N.val.obj (op (U.ι ''ᵁ V))) :
    (moduleTensorRestrict U M N).inv.app V (pure (M.restrict U.ι) (N.restrict U.ι) V m n) =
      pure M N (U.ι ''ᵁ V) m n := by
  have h := congrArg (fun t => (moduleTensorRestrict U M N).inv.app V t)
    (restrict_pure U M N V m n).symm
  refine h.trans ?_
  exact congrArg (fun q => q.app V (pure M N (U.ι ''ᵁ V) m n))
    (moduleTensorRestrict U M N).hom_inv_id
lemma restrict_hom_ext (U : X.Opens) {M N : X.Modules} {P : U.toScheme.Modules}
    {f g : (moduleTensor X M N).restrict U.ι ⟶ P}
    (h : ∀ (V : U.toScheme.Opens) (m : M.val.obj (op (U.ι ''ᵁ V)))
      (n : N.val.obj (op (U.ι ''ᵁ V))), f.app V (pure M N (U.ι ''ᵁ V) m n) =
      g.app V (pure M N (U.ι ''ᵁ V) m n)) : f = g := by
  apply (cancel_epi (moduleTensorRestrict U M N).inv).mp
  apply hom_ext (M := M.restrict U.ι) (N := N.restrict U.ι)
  intro V m n
  change f.app V ((moduleTensorRestrict U M N).inv.app V (pure _ _ V m n)) =
    g.app V ((moduleTensorRestrict U M N).inv.app V (pure _ _ V m n))
  exact (congrArg (fun x => f.app V x) (restrict_pure_inv U M N V m n)).trans
    ((h V m n).trans (congrArg (fun x => g.app V x) (restrict_pure_inv U M N V m n)).symm)
lemma restrict_map (U : X.Opens) {M N P Q : X.Modules}
    (a : M ⟶ P) (b : N ⟶ Q) :
    (Scheme.Modules.restrictFunctor U.ι).map (moduleTensorMap a b) ≫
      (moduleTensorRestrict U P Q).hom =
    (moduleTensorRestrict U M N).hom ≫
      moduleTensorMap ((Scheme.Modules.restrictFunctor U.ι).map a)
        ((Scheme.Modules.restrictFunctor U.ι).map b) := by
  apply restrict_hom_ext U
  intro V m n
  change (moduleTensorRestrict U P Q).hom.app V
    ((moduleTensorMap a b).app (U.ι ''ᵁ V) (pure M N (U.ι ''ᵁ V) m n)) =
    (moduleTensorMap _ _).app V ((moduleTensorRestrict U M N).hom.app V
      (pure M N (U.ι ''ᵁ V) m n))
  exact (congrArg (fun x => (moduleTensorRestrict U P Q).hom.app V x)
    (map_pure a b (U.ι ''ᵁ V) m n)).trans
    ((restrict_pure U P Q V (a.app (U.ι ''ᵁ V) m) (b.app (U.ι ''ᵁ V) n)).trans
      ((map_pure ((Scheme.Modules.restrictFunctor U.ι).map a)
        ((Scheme.Modules.restrictFunctor U.ι).map b) V m n).symm.trans
        (congrArg (fun x => (moduleTensorMap ((Scheme.Modules.restrictFunctor U.ι).map a)
          ((Scheme.Modules.restrictFunctor U.ι).map b)).app V x)
          (restrict_pure U M N V m n)).symm))
lemma unit_pure (M : X.Modules) (U : X.Opens) (a : Γ(X,U)) (m : M.val.obj (op U)) :
    (moduleTensorUnit M).hom.app U (pure (structureSheaf X) M U a m) = a • m := by
  let : MonoidalCategory (PresheafOfModules X.ringCatSheaf.obj) :=
    PresheafOfModules.monoidalCategory (R := X.presheaf)
  have h := ((adj X).homEquiv _ _).apply_symm_apply (λ_ M.val).hom
  change (adj X).homEquiv _ M (moduleTensorUnit M).hom = (λ_ M.val).hom at h
  exact congrArg (fun q => q.app (op U) (a ⊗ₜ[Γ(X,U)] m)) h
lemma right_unit_pure (M : X.Modules) (U : X.Opens) (m : M.val.obj (op U)) (a : Γ(X,U)) :
    (moduleTensorRightUnit M).hom.app U (pure M (structureSheaf X) U m a) = a • m := by
  let : MonoidalCategory (PresheafOfModules X.ringCatSheaf.obj) :=
    PresheafOfModules.monoidalCategory (R := X.presheaf)
  have h := ((adj X).homEquiv _ _).apply_symm_apply (ρ_ M.val).hom
  change (adj X).homEquiv _ M (moduleTensorRightUnit M).hom = (ρ_ M.val).hom at h
  exact congrArg (fun q => q.app (op U) (m ⊗ₜ[Γ(X,U)] a)) h
end PiExponentSeshadri.TensorPure
end
end OAI
end

section -- OAI.NumberTheory.PiExponent.Cohomology.CurveEuler
namespace OAI
noncomputable section
namespace PiExponentSeshadri.Geometry
section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
variable (X : Scheme)
public def restrictScalar (U : X.Opens) : Γ(X, ⊤) →+* Γ(X, U) :=
  (X.presheaf.map (homOfLE le_top).op).hom
lemma restrictScalar_naturality {U V : X.Opens} (i : U ⟶ V) (r : Γ(X, ⊤)) :
    X.presheaf.map i.op (restrictScalar X V r) = restrictScalar X U r := by
  change (X.presheaf.map (homOfLE le_top).op ≫ X.presheaf.map i.op) r = _
  rw [← X.presheaf.map_comp]
  rfl
public def sheafHomSMul {M N : X.Modules} (r : Γ(X, ⊤)) (f : M ⟶ N) : M ⟶ N where
  val := {
    app U := by
      letI : Module Γ(X, U.unop) (M.val.obj U) := (M.val.obj U).isModule
      letI : Module Γ(X, U.unop) (N.val.obj U) := (N.val.obj U).isModule
      let g : M.val.obj U →ₗ[Γ(X, U.unop)] N.val.obj U := (f.val.app U).hom
      exact ModuleCat.ofHom ((restrictScalar X U.unop r) • g)
    naturality {U V} g := by
      let : Module (X.presheaf.obj V) (N.presheaf.obj V) := (N.val.obj V).isModule
      ext m
      change restrictScalar X V.unop r • f.app V.unop (M.presheaf.map g m) =
        N.presheaf.map g (restrictScalar X U.unop r • f.app U.unop m)
      have hn := CategoryTheory.congr_fun (f.mapPresheaf.naturality g) m
      change f.app V.unop (M.presheaf.map g m) =
        N.presheaf.map g (f.app U.unop m) at hn
      rw [hn]
      calc
        _ = X.presheaf.map g (restrictScalar X U.unop r) •
            N.presheaf.map g (f.app U.unop m) := by
              exact congrArg (fun a : X.presheaf.obj V =>
                a • N.presheaf.map g (f.app U.unop m))
                (restrictScalar_naturality X g.unop r).symm
        _ = _ := (N.map_smul g.unop (restrictScalar X U.unop r) (f.app U.unop m)).symm }
public instance sheafHomModule (M N : X.Modules) : Module Γ(X, ⊤) (M ⟶ N) where
  smul := sheafHomSMul X
  one_smul f := by
    ext U m
    change restrictScalar X U 1 • f.app U m = f.app U m
    simp
  mul_smul r s f := by
    ext U m
    change restrictScalar X U (r * s) • f.app U m =
      restrictScalar X U r • (restrictScalar X U s • f.app U m)
    simp [mul_smul]
  smul_zero r := by
    ext U m
    change restrictScalar X U r • (0 : Γ(N, U)) = 0
    exact smul_zero _
  smul_add r f g := by
    ext U m
    change restrictScalar X U r • (f.app U m + g.app U m) =
      restrictScalar X U r • f.app U m + restrictScalar X U r • g.app U m
    exact smul_add _ _ _
  zero_smul f := by
    ext U m
    change restrictScalar X U 0 • f.app U m = 0
    simp
  add_smul r s f := by
    ext U m
    change restrictScalar X U (r + s) • f.app U m =
      restrictScalar X U r • f.app U m + restrictScalar X U s • f.app U m
    simp [add_smul]
public instance sheafLinear : Linear Γ(X, ⊤) X.Modules where
  smul_comp M N P r f g := by
    ext U m
    change g.app U (restrictScalar X U r • f.app U m) =
      restrictScalar X U r • g.app U (f.app U m)
    exact g.app_smul _ _
  comp_smul M N P f r g := by
    ext U m
    rfl
end
section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
variable {X : Scheme.{0}}
public instance schemeHasExt : HasExt.{1} X.Modules := HasExt.standard X.Modules
public def baseScalars (f : X ⟶ Spec (CommRingCat.of ℂ)) : ℂ →+* Γ(X, ⊤) :=
  f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
public abbrev complexSectionModule (f : X ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) :
    Module ℂ (GlobalSections X M) :=
  Module.compHom _ (baseScalars f)
public abbrev cohomology (M : X.Modules) (n : ℕ) : Type 1 :=
  Abelian.Ext.{1} (C := X.Modules) (structureSheaf X) M n
public def cohomologyDimension (f : X ⟶ Spec (CommRingCat.of ℂ))
    (M : X.Modules) (n : ℕ) : ℕ :=
  letI : Module ℂ (cohomology M n) :=
    Module.compHom (cohomology M n) (baseScalars f)
  Module.finrank ℂ (cohomology M n)
public def eulerCharacteristic (f : X ⟶ Spec (CommRingCat.of ℂ)) (d : ℕ)
    (M : X.Modules) : ℤ :=
  ∑ n ∈ Finset.range (d + 1), (-1 : ℤ) ^ n * (cohomologyDimension f M n : ℤ)
end
open AlgebraicGeometry CategoryTheory TopologicalSpace Abelian Opposite
variable {X : Scheme}
public def globalHomLinearEquiv (M : X.Modules) :
    GlobalSections X M ≃ₗ[Γ(X,⊤)] Γ(M,⊤) where
  toEquiv := FlasqueCohomology.globalHomEquiv X.ringCatSheaf M
  map_add' := by intro f g; rfl
  map_smul' := by
    intro r f
    change restrictScalar X ⊤ r • f.app ⊤ (1 : Γ(X,⊤)) = r • f.app ⊤ (1 : Γ(X,⊤))
    congr 1
    change (X.presheaf.map (𝟙 (op ⊤))) r = r
    rw [X.presheaf.map_id]
    rfl
public def cohomologyZeroSections (f : X ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) :
    let _ : Module ℂ (cohomology M 0) := Module.compHom _ (baseScalars f)
    let _ : Module ℂ Γ(M,⊤) := Module.compHom _ (baseScalars f)
    cohomology M 0 ≃ₗ[ℂ] Γ(M,⊤) := by
  dsimp only
  letI : Module ℂ (cohomology M 0) := Module.compHom _ (baseScalars f)
  letI : Module ℂ Γ(M,⊤) := Module.compHom _ (baseScalars f)
  let e := (Ext.linearEquiv₀ (R := Γ(X,⊤)) (X := structureSheaf X) (Y := M)).trans
    (globalHomLinearEquiv M)
  exact { e.toAddEquiv with map_smul' := fun r x => e.map_smul (baseScalars f r) x }
lemma cohomologyDimension_zero (f : X ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) :
    cohomologyDimension f M 0 =
      let _ : Module ℂ Γ(M,⊤) := Module.compHom _ (baseScalars f)
      Module.finrank ℂ Γ(M,⊤) := by
  let : Module ℂ (cohomology M 0) := Module.compHom _ (baseScalars f)
  let : Module ℂ Γ(M,⊤) := Module.compHom _ (baseScalars f)
  exact (cohomologyZeroSections f M).finrank_eq
theorem affine_eulerCharacteristic (f : X ⟶ Spec (CommRingCat.of ℂ))
    [IsAffine X] [IsNoetherian X] (M : X.Modules) [M.IsQuasicoherent] (d : ℕ) :
    eulerCharacteristic f d M =
      let _ : Module ℂ Γ(M,⊤) := Module.compHom _ (baseScalars f)
      (Module.finrank ℂ Γ(M,⊤) : ℤ) := by
  unfold eulerCharacteristic
  rw [Finset.sum_eq_single 0]
  · simp only [pow_zero, one_mul, cohomologyDimension_zero]
  · intro n hn hn0
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    have : Subsingleton (cohomology M (m+1)) :=
      ⟨fun x y => (AffineSchemeCohomology.affine_ext_zero X M m x).trans
        (AffineSchemeCohomology.affine_ext_zero X M m y).symm⟩
    simp [cohomologyDimension, Module.finrank_zero_of_subsingleton]
  · simp
end PiExponentSeshadri.Geometry
end
end OAI
end

section -- OAI.NumberTheory.PiExponent.Cohomology.CechLinear
namespace OAI
namespace PiExponent.GeometrySupport.CechLinear
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.ModuleFlasque PiExponentSeshadri.Geometry
open scoped BigOperators AlgebraicGeometry
universe v
variable {X : Scheme.{0}} {J : Type} (U : J → X.Opens)
  {K : Type v} [Field K]
private abbrev schemeFreeOpen (V : X.Opens) : X.Modules := freeOpen X.ringCatSheaf V
private local instance freeOpenHomAddCommGroup (V : X.Opens) (M : X.Modules) :
    AddCommGroup (freeOpen X.ringCatSheaf V ⟶ M) :=
  inferInstanceAs (AddCommGroup (schemeFreeOpen V ⟶ M))
private local instance higherCochainAddCommGroup (M : X.Modules) (q : ℕ) :
    AddCommGroup (CechHigher.Cochain X.ringCatSheaf U M q) :=
  inferInstanceAs (AddCommGroup (∀ t : Fin (q + 1) → J,
    schemeFreeOpen (CechHigher.intersection U t) ⟶ M))
private local instance freeOpenHomModule (V : X.Opens) (M : X.Modules) :
    Module Γ(X, ⊤) (freeOpen X.ringCatSheaf V ⟶ M) :=
  sheafHomModule X (schemeFreeOpen V) M
public def Cochain (_ : K →+* Γ(X, ⊤)) (M : X.Modules) (q : ℕ) : Type :=
  CechHigher.Cochain X.ringCatSheaf U M q
public instance cochainAddCommGroup (ρ : K →+* Γ(X, ⊤)) (M : X.Modules) (q : ℕ) :
    AddCommGroup (Cochain U ρ M q) :=
  inferInstanceAs (AddCommGroup (CechHigher.Cochain X.ringCatSheaf U M q))
public instance cochainGlobalModule (ρ : K →+* Γ(X, ⊤)) (M : X.Modules) (q : ℕ) :
    Module Γ(X, ⊤) (Cochain U ρ M q) :=
  letI (t : Fin (q + 1) → J) :
      Module Γ(X, ⊤) (freeOpen X.ringCatSheaf (CechHigher.intersection U t) ⟶ M) :=
    sheafHomModule X _ M
  inferInstanceAs (Module Γ(X, ⊤) (CechHigher.Cochain X.ringCatSheaf U M q))
public instance cochainModule (ρ : K →+* Γ(X, ⊤)) (M : X.Modules) (q : ℕ) :
    Module K (Cochain U ρ M q) :=
  Module.compHom _ ρ
variable (ρ : K →+* Γ(X, ⊤)) (M : X.Modules)
public def differentialLinear (q : ℕ) : Cochain U ρ M q →ₗ[K] Cochain U ρ M (q + 1) where
  toFun := CechHigher.differential X.ringCatSheaf U M
  map_add' c e := by
    let D : Cochain U ρ M q → Cochain U ρ M (q + 1) :=
      CechHigher.differential X.ringCatSheaf U M
    have hsub (c e : Cochain U ρ M q) : D (c - e) = D c - D e :=
      CechHigher.differential_sub X.ringCatSheaf U M c e
    have hzero : D 0 = 0 := CechHigher.differential_zero X.ringCatSheaf U M
    have hn : D (-e) = -D e := by
      simpa only [zero_sub, hzero] using hsub 0 e
    change D (c + e) = D c + D e
    simpa only [sub_neg_eq_add, hn] using hsub c (-e)
  map_smul' r c := by
    let (A B : SheafOfModules.{0} X.ringCatSheaf) : Module Γ(X, ⊤) (A ⟶ B) := sheafHomModule X A B
    let : Linear Γ(X, ⊤) (SheafOfModules.{0} X.ringCatSheaf) := sheafLinear X
    funext t
    change (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
      CechOne.restrictHom X.ringCatSheaf (CechHigher.faceLE U t k)
        (ρ r • c (t ∘ k.succAbove))) =
      ρ r • (∑ k : Fin (q + 2), (-1 : ℤ) ^ k.val •
        CechOne.restrictHom X.ringCatSheaf (CechHigher.faceLE U t k)
          (c (t ∘ k.succAbove)))
    simp only [CechOne.restrictHom, Finset.smul_sum, smul_comm (ρ r)]
    apply Finset.sum_congr rfl
    intro k _
    exact congrArg (fun f : schemeFreeOpen (CechHigher.intersection U t) ⟶ M =>
      (-1 : ℤ) ^ k.val • f)
      (Linear.comp_smul (C := X.Modules) _ _ _
        (freeOpenMap X.ringCatSheaf (homOfLE (CechHigher.faceLE U t k))) (ρ r)
        (c (t ∘ k.succAbove)))
@[simp] theorem differentialLinear_apply (q : ℕ) (c : Cochain U ρ M q) :
    differentialLinear U ρ M q c = CechHigher.differential X.ringCatSheaf U M c := rfl
public def cycles (q : ℕ) : Submodule K (Cochain U ρ M q) :=
  (differentialLinear U ρ M q).ker
@[simp] theorem mem_cycles (q : ℕ) (c : Cochain U ρ M q) :
    c ∈ cycles U ρ M q ↔ CechHigher.differential X.ringCatSheaf U M c = 0 := Iff.rfl
public def boundaryToCycles (q : ℕ) : Cochain U ρ M q →ₗ[K] cycles U ρ M (q + 1) :=
  (differentialLinear U ρ M q).codRestrict (cycles U ρ M (q + 1))
    (fun c => CechHigher.differential_squared X.ringCatSheaf U M c)
@[simp] theorem boundaryToCycles_val (q : ℕ) (c : Cochain U ρ M q) :
    (boundaryToCycles U ρ M q c).val =
      CechHigher.differential X.ringCatSheaf U M c := rfl
variable {M} {N P : X.Modules}
public def mapLinear (g : M ⟶ N) (q : ℕ) : Cochain U ρ M q →ₗ[K] Cochain U ρ N q where
  toFun := CechHigher.map X.ringCatSheaf U M g
  map_add' c e := by
    funext t
    change (c t + e t) ≫ g = c t ≫ g + e t ≫ g
    exact Preadditive.add_comp (C := SheafOfModules.{0} X.ringCatSheaf) _ _ _ (c t) (e t) g
  map_smul' r c := by
    let (A B : SheafOfModules.{0} X.ringCatSheaf) : Module Γ(X, ⊤) (A ⟶ B) := sheafHomModule X A B
    let : Linear Γ(X, ⊤) (SheafOfModules.{0} X.ringCatSheaf) := sheafLinear X
    funext t
    exact Linear.smul_comp (C := SheafOfModules.{0} X.ringCatSheaf) _ _ _ (ρ r) (c t) g
@[simp] theorem mapLinear_apply (g : M ⟶ N) (q : ℕ) (c : Cochain U ρ M q) :
    mapLinear U ρ g q c = CechHigher.map X.ringCatSheaf U M g c := rfl
@[simp] theorem mapLinear_comp (g : M ⟶ N) (h : N ⟶ P) (q : ℕ) :
    mapLinear U ρ (g ≫ h) q = (mapLinear U ρ h q).comp (mapLinear U ρ g q) := by
  apply LinearMap.ext
  intro c
  funext t
  exact (Category.assoc (c t) g h).symm
@[simp] theorem mapLinear_zero (q : ℕ) :
    mapLinear U ρ (0 : M ⟶ N) q = 0 := by
  apply LinearMap.ext
  intro c
  funext t
  exact comp_zero (C := SheafOfModules.{0} X.ringCatSheaf)
theorem mapLinear_differential (g : M ⟶ N) (q : ℕ) (c : Cochain U ρ M q) :
    mapLinear U ρ g (q + 1) (differentialLinear U ρ M q c) =
      differentialLinear U ρ N q (mapLinear U ρ g q c) :=
  CechHigher.map_differential X.ringCatSheaf U M g c
public def mapCycles (g : M ⟶ N) (q : ℕ) : cycles U ρ M q →ₗ[K] cycles U ρ N q :=
  ((mapLinear U ρ g q).comp (cycles U ρ M q).subtype).codRestrict
    (cycles U ρ N q) (fun c => by
      change CechHigher.differential X.ringCatSheaf U N
        (CechHigher.map X.ringCatSheaf U M g c.val) = 0
      have hc : CechHigher.differential X.ringCatSheaf U M c.val = 0 := c.property
      exact (CechHigher.map_differential X.ringCatSheaf U M g c.val).symm.trans
        ((congrArg (fun c : Cochain U ρ M (q + 1) => CechHigher.map X.ringCatSheaf U M g c) hc).trans
          (CechHigher.map_zero X.ringCatSheaf U M g)))
@[simp] theorem mapCycles_val (g : M ⟶ N) (q : ℕ) (c : cycles U ρ M q) :
    (mapCycles U ρ g q c).val = mapLinear U ρ g q c.val := rfl
theorem mapCycles_boundary (g : M ⟶ N) (q : ℕ) (c : Cochain U ρ M q) :
    mapCycles U ρ g (q + 1) (boundaryToCycles U ρ M q c) =
      boundaryToCycles U ρ N q (mapLinear U ρ g q c) := by
  apply Subtype.ext
  exact mapLinear_differential U ρ g q c
variable (M)
theorem boundaryToCycles_surjective [hM : Injective M] (q : ℕ) :
    Function.Surjective (boundaryToCycles U ρ M q) := by
  intro c
  obtain ⟨b, hb⟩ := @FreeCechSections.injective_hasPrimitives _ J U X.ringCatSheaf M hM q
    c.val c.property
  exact ⟨b, Subtype.ext hb⟩
public def primitive [Injective M] (q : ℕ) :
    cycles U ρ M (q + 1) →ₗ[K] Cochain U ρ M q :=
  Classical.choose ((boundaryToCycles U ρ M q).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (boundaryToCycles_surjective U ρ M q)))
@[simp] theorem boundaryToCycles_primitive [Injective M] (q : ℕ)
    (c : cycles U ρ M (q + 1)) :
    boundaryToCycles U ρ M q (primitive U ρ M q c) = c := by
  exact LinearMap.congr_fun (Classical.choose_spec
    ((boundaryToCycles U ρ M q).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (boundaryToCycles_surjective U ρ M q)))) c
@[simp] theorem primitive_spec [Injective M] (q : ℕ)
    (c : cycles U ρ M (q + 1)) :
    CechHigher.differential X.ringCatSheaf U M (primitive U ρ M q c) = c.val :=
  congrArg Subtype.val (boundaryToCycles_primitive U ρ M q c)
end
end PiExponent.GeometrySupport.CechLinear
end OAI
end

section -- OAI.NumberTheory.PiExponent.Cohomology.CechZero
namespace OAI
noncomputable section
namespace PiExponent.GeometrySupport.CechZero
section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.ModuleFlasque PiExponentSeshadri.Geometry
open scoped AlgebraicGeometry
open CechOne CechHigher
universe u
variable {X : TopCat.{u}}
  (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
  {J : Type u} (U : J → Opens X) (M : SheafOfModules.{u} R)
theorem sectionZero_restrict (c : CechHigher.Cochain R U M 0) (t : Fin 1 → J) :
    restrictHom R (iInf_le (fun j => U (t j)) 0) (sectionZero R U M c (t 0)) = c t := by
  simp only [sectionZero]
  erw [restrictHom_restrictHom]
  have ht : (fun _ : Fin 1 => t 0) = t := by
    funext k
    exact congrArg t (Subsingleton.elim 0 k)
  exact (restrict_cochain_congr R U M c ht
    ((iInf_le (fun j => U (t j)) 0).trans (le_iInf fun _ => le_rfl)) (le_refl _)).trans
    (restrictHom_refl R M (c t))
theorem sectionZero_injective : Function.Injective (sectionZero R U M) := by
  intro c d h
  funext t
  rw [← sectionZero_restrict R U M c t, ← sectionZero_restrict R U M d t, h]
theorem augmentation_injective (V : Opens X) (hUV : ∀ i, U i ≤ V)
    (hcover : V ≤ ⨆ i, U i) :
    Function.Injective (augmentation R U M V hUV) := by
  intro f g h
  apply hom_ext R U V hUV hcover M f g
  intro i
  have hi := congrArg (fun c => sectionZero R U M c i) h
  simpa only [sectionZero_augmentation] using hi
theorem augmentation_exists (V : Opens X) (hUV : ∀ i, U i ≤ V)
    (hcover : V ≤ ⨆ i, U i) (c : CechHigher.Cochain R U M 0)
    (hc : differential R U M c = 0) :
    ∃ f : freeOpen R V ⟶ M, augmentation R U M V hUV f = c := by
  obtain ⟨f, hf⟩ := glue_zero_cocycle R U M V hUV hcover c hc
  refine ⟨f, sectionZero_injective R U M ?_⟩
  funext i
  rw [sectionZero_augmentation]
  exact hf i
theorem augmentation_comp (V : Opens X) (hUV : ∀ i, U i ≤ V)
    {N : SheafOfModules.{u} R} (f : freeOpen R V ⟶ M) (g : M ⟶ N) :
    augmentation R U N V hUV (f ≫ g) =
      CechHigher.map R U M g (augmentation R U M V hUV f) := by
  funext t
  exact restrictHom_comp R _ f g
end
open CategoryTheory AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.ModuleFlasque PiExponentSeshadri.Geometry
open scoped AlgebraicGeometry
variable {X : Scheme.{0}} {J : Type} (U : J → X.Opens)
  {K : Type*} [Field K] (ρ : K →+* Γ(X,⊤)) (M : X.Modules)
private abbrev schemeFreeOpen (V : X.Opens) : X.Modules := freeOpen X.ringCatSheaf V
public def augmentationLinear (V : X.Opens) (hUV : ∀ i, U i ≤ V) :
    letI : Module Γ(X,⊤) (schemeFreeOpen V ⟶ M) := sheafHomModule X _ M
    letI := Module.compHom (schemeFreeOpen V ⟶ M) ρ
    (schemeFreeOpen V ⟶ M) →ₗ[K] CechLinear.cycles U ρ M 0 := by
  letI : Module Γ(X,⊤) (schemeFreeOpen V ⟶ M) := sheafHomModule X _ M
  letI := Module.compHom (schemeFreeOpen V ⟶ M) ρ
  refine {
    toFun := fun f => ⟨CechHigher.augmentation X.ringCatSheaf U M V hUV f,
      CechHigher.augmentation_closed X.ringCatSheaf U M V hUV f⟩
    map_add' := ?_
    map_smul' := ?_ }
  · intro f g
    apply Subtype.ext
    funext t
    exact CechOne.restrictHom_add X.ringCatSheaf _ f g
  · intro r f
    apply Subtype.ext
    funext t
    exact Linear.comp_smul (C := X.Modules) _ _ _
      (freeOpenMap X.ringCatSheaf
        (homOfLE ((iInf_le (fun j => U (t j)) 0).trans (hUV (t 0))))) (ρ r) f
@[simp] theorem augmentationLinear_val (V : X.Opens) (hUV : ∀ i, U i ≤ V)
    (f : schemeFreeOpen V ⟶ M) :
    (augmentationLinear U ρ M V hUV f).val =
      CechHigher.augmentation X.ringCatSheaf U M V hUV f := rfl
public def sectionsEquiv (V : X.Opens) (hUV : ∀ i, U i ≤ V)
    (hcover : V ≤ ⨆ i, U i) :
    letI : Module Γ(X,⊤) (schemeFreeOpen V ⟶ M) := sheafHomModule X _ M
    letI := Module.compHom (schemeFreeOpen V ⟶ M) ρ
    (schemeFreeOpen V ⟶ M) ≃ₗ[K] CechLinear.cycles U ρ M 0 := by
  letI : Module Γ(X,⊤) (schemeFreeOpen V ⟶ M) := sheafHomModule X _ M
  letI := Module.compHom (schemeFreeOpen V ⟶ M) ρ
  apply LinearEquiv.ofBijective (augmentationLinear U ρ M V hUV)
  constructor
  · intro f g h
    exact augmentation_injective X.ringCatSheaf U M V hUV hcover (congrArg Subtype.val h)
  · intro c
    obtain ⟨f, hf⟩ := augmentation_exists X.ringCatSheaf U M V hUV hcover c.val c.property
    exact ⟨f, Subtype.ext hf⟩
@[simp] theorem sectionsEquiv_val (V : X.Opens) (hUV : ∀ i, U i ≤ V)
    (hcover : V ≤ ⨆ i, U i) (f : schemeFreeOpen V ⟶ M) :
    (sectionsEquiv U ρ M V hUV hcover f).val =
      CechHigher.augmentation X.ringCatSheaf U M V hUV f := rfl
theorem sectionsEquiv_symm_restrict (V : X.Opens) (hUV : ∀ i, U i ≤ V)
    (hcover : V ≤ ⨆ i, U i) (c : CechLinear.cycles U ρ M 0) (i : J) :
    CechOne.restrictHom X.ringCatSheaf (hUV i)
        ((sectionsEquiv U ρ M V hUV hcover).symm c) =
      CechHigher.sectionZero X.ringCatSheaf U M c.val i := by
  have h := congrArg
    (fun d : CechLinear.cycles U ρ M 0 => CechHigher.sectionZero X.ringCatSheaf U M d.val i)
    ((sectionsEquiv U ρ M V hUV hcover).apply_symm_apply c)
  simp only [sectionsEquiv_val] at h
  exact (CechHigher.sectionZero_augmentation X.ringCatSheaf U M V hUV
    ((sectionsEquiv U ρ M V hUV hcover).symm c) i).symm.trans h
theorem sectionsEquiv_comp (V : X.Opens) (hUV : ∀ i, U i ≤ V)
    (hcover : V ≤ ⨆ i, U i) {N : X.Modules}
    (f : schemeFreeOpen V ⟶ M) (g : M ⟶ N) :
    sectionsEquiv U ρ N V hUV hcover (f ≫ g) =
      CechLinear.mapCycles U ρ g 0 (sectionsEquiv U ρ M V hUV hcover f) := by
  apply Subtype.ext
  exact augmentation_comp X.ringCatSheaf U M V hUV f g
theorem sectionsEquiv_symm_mapCycles (V : X.Opens) (hUV : ∀ i, U i ≤ V)
    (hcover : V ≤ ⨆ i, U i) {N : X.Modules} (g : M ⟶ N)
    (c : CechLinear.cycles U ρ M 0) :
    (sectionsEquiv U ρ N V hUV hcover).symm (CechLinear.mapCycles U ρ g 0 c) =
      (sectionsEquiv U ρ M V hUV hcover).symm c ≫ g := by
  apply (sectionsEquiv U ρ N V hUV hcover).injective
  rw [LinearEquiv.apply_symm_apply, sectionsEquiv_comp, LinearEquiv.apply_symm_apply]
end PiExponent.GeometrySupport.CechZero
end
end OAI
end

section -- OAI.NumberTheory.PiExponent.Cohomology.CechExtFinite
namespace OAI
namespace PiExponent.GeometrySupport.CechExtFinite
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Abelian
open PiExponentSeshadri.Geometry PiExponentSeshadri.ModuleFlasque
variable {X : Scheme.{0}} {J : Type} (U : J → X.Opens)
variable {K : Type*} [Field K] (ρ : K →+* Γ(X,⊤))
private abbrev schemeFreeOpen (V : X.Opens) : X.Modules := freeOpen X.ringCatSheaf V
private local instance instHasExtScheme.{u_ext} (Y : AlgebraicGeometry.Scheme.{u_ext}) : CategoryTheory.HasExt.{u_ext + 1} Y.Modules := PiExponentSeshadri.FiniteCoverCohomology.hasExtScheme' Y
public def ActualExt (_ρ : K →+* Γ(X,⊤)) (A M : X.Modules) (q : ℕ) : Type 1 := Ext.{1} A M q
public instance (A M : X.Modules) (q : ℕ) : AddCommGroup (ActualExt ρ A M q) :=
  inferInstanceAs (AddCommGroup (Ext.{1} A M q))
public instance globalModule (A M : X.Modules) (q : ℕ) :
    Module Γ(X,⊤) (ActualExt ρ A M q) :=
  inferInstanceAs (Module Γ(X,⊤) (Ext.{1} A M q))
public instance scalarModule (A M : X.Modules) (q : ℕ) : Module K (ActualExt ρ A M q) :=
  Module.compHom _ ρ
public def connecting (A : X.Modules) (S : ShortComplex X.Modules) (hS : S.ShortExact) (q : ℕ) :
    ActualExt ρ A S.X₃ q →ₗ[K] ActualExt ρ A S.X₁ (q+1) where
  toFun x := Ext.comp x hS.extClass rfl
  map_add' x y := Ext.add_comp x y hS.extClass rfl
  map_smul' a x := by
    change Ext.comp ((ρ a) • (show Ext.{1} A S.X₃ q from x)) hS.extClass rfl =
      (ρ a) • Ext.comp x hS.extClass rfl
    exact Ext.smul_comp (C := X.Modules) (R := Γ(X, ⊤)) x hS.extClass rfl (ρ a)
lemma connecting_surjective (A : X.Modules) (S : ShortComplex X.Modules)
    (hS : S.ShortExact) [Injective S.X₂] (q : ℕ) :
    Function.Surjective (connecting ρ A S hS q) := by
  intro x
  exact Ext.covariant_sequence_exact₁ A hS x (Ext.eq_zero_of_injective _) rfl
public def LocallyAcyclic (M : X.Modules) : Prop :=
  ∀ (q : ℕ) (t : Fin (q+1) → J) (k : ℕ)
    (x : Ext.{1} (schemeFreeOpen (CechHigher.intersection U t)) M (k+1)), x = 0
lemma locallyAcyclic_quotient (S : ShortComplex X.Modules) (hS : S.ShortExact)
    [Injective S.X₂] (hlocal : LocallyAcyclic U S.X₁) : LocallyAcyclic U S.X₃ := by
  intro q t k y
  obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₃
    (schemeFreeOpen (CechHigher.intersection U t)) hS y
    (n₁ := k+2) rfl (hlocal q t (k+1) _)
  rw [Ext.eq_zero_of_injective z, Ext.zero_comp] at hz
  exact hz.symm
open CechLinear
public def descent (S : ShortComplex X.Modules) [Injective S.X₂] (q : ℕ) :
    cycles U ρ S.X₁ (q+1) →ₗ[K] cycles U ρ S.X₃ q :=
  ((mapLinear U ρ S.g q).comp
    ((primitive U ρ S.X₂ q).comp (mapCycles U ρ S.f (q+1)))).codRestrict
      (cycles U ρ S.X₃ q) (fun a => by
        change differentialLinear U ρ S.X₃ q
          (mapLinear U ρ S.g q (primitive U ρ S.X₂ q (mapCycles U ρ S.f (q + 1) a))) = 0
        refine (mapLinear_differential U ρ S.g q _).symm.trans ?_
        refine (congrArg (mapLinear U ρ S.g (q + 1))
          (primitive_spec U ρ S.X₂ q (mapCycles U ρ S.f (q + 1) a))).trans ?_
        change mapLinear U ρ S.g (q + 1) (mapLinear U ρ S.f (q + 1) a.val) = 0
        rw [← LinearMap.comp_apply, ← mapLinear_comp, S.zero, mapLinear_zero]
        rfl)
lemma descent_lift (S : ShortComplex X.Modules) [Injective S.X₂] (q : ℕ)
    (a : cycles U ρ S.X₁ (q+1)) (b : Cochain U ρ S.X₂ q)
    (c : cycles U ρ S.X₃ q)
    (hdb : differentialLinear U ρ S.X₂ q b = mapLinear U ρ S.f (q+1) a.val)
    (hbg : mapLinear U ρ S.g q b = c.val) :
    ∃ z : cycles U ρ S.X₂ q, descent U ρ S q a - c = mapCycles U ρ S.g q z := by
  let β := primitive U ρ S.X₂ q (mapCycles U ρ S.f (q+1) a)
  have hβ : differentialLinear U ρ S.X₂ q β = mapLinear U ρ S.f (q+1) a.val :=
    primitive_spec U ρ S.X₂ q (mapCycles U ρ S.f (q+1) a)
  let z : cycles U ρ S.X₂ q := ⟨β-b, by
    change differentialLinear U ρ S.X₂ q (β-b) = 0
    rw [map_sub, hβ, hdb, sub_self]⟩
  refine ⟨z, ?_⟩
  apply Subtype.ext
  change mapLinear U ρ S.g q β - c.val = mapLinear U ρ S.g q (β-b)
  rw [map_sub, hbg]
public def comparisonStep (A : X.Modules) (S : ShortComplex X.Modules)
    (hS : S.ShortExact) [Injective S.X₂] (q : ℕ)
    (F : cycles U ρ S.X₃ q →ₗ[K] ActualExt ρ A S.X₃ q) :
    cycles U ρ S.X₁ (q+1) →ₗ[K] ActualExt ρ A S.X₁ (q+1) :=
  (connecting ρ A S hS q).comp (F.comp (descent U ρ S q))
lemma comparisonStep_surjective (V : X.Opens) (S : ShortComplex X.Modules)
    (hS : S.ShortExact) [Injective S.X₂] (q : ℕ)
    (hlocal : LocallyAcyclic U S.X₁)
    (F : cycles U ρ S.X₃ q →ₗ[K] ActualExt ρ (schemeFreeOpen V) S.X₃ q)
    (hF : Function.Surjective F)
    (hmiddle : ∀ z : cycles U ρ S.X₂ q,
      connecting ρ (schemeFreeOpen V) S hS q (F (mapCycles U ρ S.g q z)) = 0) :
    Function.Surjective (comparisonStep U ρ (schemeFreeOpen V) S hS q F) := by
  intro x
  obtain ⟨y, hy⟩ := connecting_surjective ρ (schemeFreeOpen V) S hS q x
  obtain ⟨c, hc⟩ := hF y
  obtain ⟨b,a,hb,ha,had⟩ := CechHigher.connecting_cocycle X.ringCatSheaf U S hS
    (fun t z => hlocal q t 0 z) c.val c.property
  let a' : cycles U ρ S.X₁ (q+1) := ⟨a,had⟩
  obtain ⟨z,hz⟩ := descent_lift U ρ S q a' b c ha.symm hb
  let H := (connecting ρ (schemeFreeOpen V) S hS q).comp F
  have he : H (descent U ρ S q a') = H c := by
    apply sub_eq_zero.mp
    rw [← H.map_sub, hz]
    exact hmiddle z
  refine ⟨a', ?_⟩
  change H (descent U ρ S q a') = x
  rw [he]
  change connecting ρ (schemeFreeOpen V) S hS q (F c) = x
  rw [hc,hy]
lemma comparisonStep_boundary (A : X.Modules) (S : ShortComplex X.Modules)
    (hS : S.ShortExact) [Injective S.X₂] (q : ℕ)
    (F : cycles U ρ S.X₃ q →ₗ[K] ActualExt ρ A S.X₃ q)
    (hmiddle : ∀ z : cycles U ρ S.X₂ q,
      connecting ρ A S hS q (F (mapCycles U ρ S.g q z)) = 0)
    (b : Cochain U ρ S.X₁ q) :
    comparisonStep U ρ A S hS q F (boundaryToCycles U ρ S.X₁ q b) = 0 := by
  have hdb : differentialLinear U ρ S.X₂ q (mapLinear U ρ S.f q b) =
      mapLinear U ρ S.f (q+1) (boundaryToCycles U ρ S.X₁ q b).val :=
    (mapLinear_differential U ρ S.f q b).symm
  have hbg : mapLinear U ρ S.g q (mapLinear U ρ S.f q b) =
      (0 : cycles U ρ S.X₃ q).val := by
    rw [← LinearMap.comp_apply, ← mapLinear_comp, S.zero, mapLinear_zero]
    rfl
  obtain ⟨z,hz⟩ := descent_lift U ρ S q (boundaryToCycles U ρ S.X₁ q b)
    (mapLinear U ρ S.f q b) 0 hdb hbg
  rw [sub_zero] at hz
  change connecting ρ A S hS q (F (descent U ρ S q (boundaryToCycles U ρ S.X₁ q b))) = 0
  rw [hz]
  exact hmiddle z
public def mkZeroLinear (A M : X.Modules) :
    letI : Module Γ(X,⊤) (A ⟶ M) := sheafHomModule X A M
    letI := Module.compHom (A ⟶ M) ρ
    (A ⟶ M) →ₗ[K] ActualExt ρ A M 0 := by
  letI : Module Γ(X,⊤) (A ⟶ M) := sheafHomModule X A M
  letI := Module.compHom (A ⟶ M) ρ
  refine {
    toFun := Ext.mk₀
    map_add' := Ext.mk₀_add
    map_smul' := ?_ }
  intro r f
  change Ext.mk₀ ((ρ r) • f) = (ρ r) • (show Ext.{1} A M 0 from Ext.mk₀ f)
  exact Ext.mk₀_smul (C := X.Modules) (R := Γ(X,⊤)) (X := A) (Y := M) (ρ r) f
@[simp] theorem mkZeroLinear_apply (A M : X.Modules) (f : A ⟶ M) :
    mkZeroLinear ρ A M f = Ext.mk₀ f := rfl
public def zeroComparison (M : X.Modules) (V : X.Opens) (hUV : ∀ i, U i ≤ V)
    (hcover : V ≤ ⨆ i, U i) :
    cycles U ρ M 0 →ₗ[K] ActualExt ρ (schemeFreeOpen V) M 0 := by
  letI : Module Γ(X,⊤) (schemeFreeOpen V ⟶ M) := sheafHomModule X _ M
  letI := Module.compHom (schemeFreeOpen V ⟶ M) ρ
  exact (mkZeroLinear ρ (schemeFreeOpen V) M).comp
    (CechZero.sectionsEquiv U ρ M V hUV hcover).symm.toLinearMap
lemma zeroComparison_surjective (M : X.Modules) (V : X.Opens)
    (hUV : ∀ i, U i ≤ V) (hcover : V ≤ ⨆ i, U i) :
    Function.Surjective (zeroComparison U ρ M V hUV hcover) := by
  intro x
  obtain ⟨f,hf⟩ := (Ext.mk₀_bijective (schemeFreeOpen V) M).surjective x
  refine ⟨CechZero.sectionsEquiv U ρ M V hUV hcover f, ?_⟩
  change Ext.mk₀ ((CechZero.sectionsEquiv U ρ M V hUV hcover).symm
    (CechZero.sectionsEquiv U ρ M V hUV hcover f)) = x
  rw [LinearEquiv.symm_apply_apply,hf]
lemma zeroComparison_middle (V : X.Opens) (hUV : ∀ i, U i ≤ V)
    (hcover : V ≤ ⨆ i, U i) (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (z : cycles U ρ S.X₂ 0) :
    connecting ρ (schemeFreeOpen V) S hS 0
      (zeroComparison U ρ S.X₃ V hUV hcover (mapCycles U ρ S.g 0 z)) = 0 := by
  change Ext.comp (Ext.mk₀ ((CechZero.sectionsEquiv U ρ S.X₃ V hUV hcover).symm
    (mapCycles U ρ S.g 0 z))) hS.extClass rfl = 0
  rw [CechZero.sectionsEquiv_symm_mapCycles, ← Ext.mk₀_comp_mk₀,
    Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]
theorem exists_comparison (V : X.Opens) (hUV : ∀ i, U i ≤ V)
    (hcover : V ≤ ⨆ i, U i) (n : ℕ) (M : X.Modules)
    (hlocal : LocallyAcyclic U M) :
    ∃ F : cycles U ρ M (n+1) →ₗ[K] ActualExt ρ (schemeFreeOpen V) M (n+1),
      Function.Surjective F ∧ ∀ b : Cochain U ρ M n, F (boundaryToCycles U ρ M n b) = 0 := by
  let : EnoughInjectives X.Modules := PiExponentSeshadri.ModuleGrothendieck.enoughInjectives X.ringCatSheaf
  induction n generalizing M with
  | zero =>
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι M))
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
    let F := zeroComparison U ρ S.X₃ V hUV hcover
    have hmid := zeroComparison_middle U ρ V hUV hcover S hS
    exact ⟨comparisonStep U ρ (schemeFreeOpen V) S hS 0 F,
      comparisonStep_surjective U ρ V S hS 0 hlocal F
        (zeroComparison_surjective U ρ S.X₃ V hUV hcover) hmid,
      comparisonStep_boundary U ρ (schemeFreeOpen V) S hS 0 F hmid⟩
  | succ n ih =>
    let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι M))
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
    obtain ⟨F,hF,hFb⟩ := ih S.X₃ (locallyAcyclic_quotient U S hS hlocal)
    have hmid (z : cycles U ρ S.X₂ (n+1)) :
        connecting ρ (schemeFreeOpen V) S hS (n+1)
          (F (mapCycles U ρ S.g (n+1) z)) = 0 := by
      obtain ⟨b,rfl⟩ := boundaryToCycles_surjective U ρ S.X₂ n z
      rw [mapCycles_boundary,hFb,map_zero]
    exact ⟨comparisonStep U ρ (schemeFreeOpen V) S hS (n+1) F,
      comparisonStep_surjective U ρ V S hS (n+1) hlocal F hF hmid,
      comparisonStep_boundary U ρ (schemeFreeOpen V) S hS (n+1) F hmid⟩
public def sourceIso {A B : X.Modules} (e : A ≅ B) (M : X.Modules) (q : ℕ) :
    ActualExt ρ A M q ≃ₗ[K] ActualExt ρ B M q where
  toFun x := (Ext.mk₀ e.inv).comp x (zero_add q)
  invFun x := (Ext.mk₀ e.hom).comp x (zero_add q)
  left_inv x := by
    change (Ext.mk₀ e.hom).comp ((Ext.mk₀ e.inv).comp (show Ext.{1} A M q from x) (zero_add q)) (zero_add q) = x
    rw [Ext.mk₀_comp_mk₀_assoc, e.hom_inv_id, Ext.mk₀_id_comp]
  right_inv x := by
    change (Ext.mk₀ e.inv).comp ((Ext.mk₀ e.hom).comp (show Ext.{1} B M q from x) (zero_add q)) (zero_add q) = x
    rw [Ext.mk₀_comp_mk₀_assoc, e.inv_hom_id, Ext.mk₀_id_comp]
  map_add' x y := Ext.comp_add _ x y _
  map_smul' a x := by
    change (Ext.mk₀ e.inv).comp ((ρ a) • (show Ext.{1} A M q from x)) _ =
      (ρ a) • (Ext.mk₀ e.inv).comp x _
    exact Ext.comp_smul (C := X.Modules) (R := Γ(X, ⊤)) (Ext.mk₀ e.inv) x (zero_add q) (ρ a)
theorem affine_exists_comparison [IsNoetherian X] (hcover : ⊤ ≤ ⨆ i, U i)
    (M : X.Modules) [M.IsQuasicoherent]
    (haffine : ∀ (q : ℕ) (t : Fin (q+1) → J), IsAffineOpen (CechHigher.intersection U t))
    (n : ℕ) :
    ∃ F : cycles U ρ M (n+1) →ₗ[K] ActualExt ρ (structureSheaf X) M (n+1),
      Function.Surjective F ∧ ∀ b : Cochain U ρ M n, F (boundaryToCycles U ρ M n b) = 0 := by
  obtain ⟨F,hF,hFb⟩ := exists_comparison U ρ ⊤ (fun _ => le_top) hcover n M
    (fun q t k y => PiExponentSeshadri.FiniteCoverCohomology.affine_open_ext_zero
      (CechHigher.intersection U t) (haffine q t) M k y)
  let e := sourceIso (X := X) ρ (A := schemeFreeOpen ⊤) (B := structureSheaf X)
    (PiExponentSeshadri.FreeOpenUnit.freeTopIso X.ringCatSheaf) M (n+1)
  refine ⟨e.toLinearMap.comp F, e.surjective.comp hF, ?_⟩
  intro b
  change e (F (boundaryToCycles U ρ M n b)) = 0
  rw [hFb,map_zero]
end
end PiExponent.GeometrySupport.CechExtFinite
end OAI
end

section -- OAI.NumberTheory.PiExponent.Cohomology.CohomologyIso
namespace OAI
namespace PiExponentSeshadri.Geometry
noncomputable section
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry
variable {X : Scheme.{0}}
public def cohomologyIso (f : X ⟶ Spec (CommRingCat.of ℂ))
    {M N : X.Modules} (e : M ≅ N) (n : ℕ) :
    let _ := Module.compHom (cohomology M n) (baseScalars f)
    let _ := Module.compHom (cohomology N n) (baseScalars f)
    cohomology M n ≃ₗ[ℂ] cohomology N n := by
  dsimp only
  letI := Module.compHom (cohomology M n) (baseScalars f)
  letI := Module.compHom (cohomology N n) (baseScalars f)
  let g := (Ext.mk₀ e.hom).postcompOfLinear Γ(X,⊤) (structureSheaf X) (add_zero n)
  let h := (Ext.mk₀ e.inv).postcompOfLinear Γ(X,⊤) (structureSheaf X) (add_zero n)
  refine
    { toFun := g
      invFun := h
      map_add' := g.map_add
      map_smul' := fun r x => g.map_smul (baseScalars f r) x
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    change (x.comp (Ext.mk₀ e.hom) (add_zero n)).comp (Ext.mk₀ e.inv) (add_zero n) = x
    rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
      e.hom_inv_id, Ext.comp_mk₀_id]
  · intro x
    change (x.comp (Ext.mk₀ e.inv) (add_zero n)).comp (Ext.mk₀ e.hom) (add_zero n) = x
    rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
      e.inv_hom_id, Ext.comp_mk₀_id]
lemma eulerCharacteristic_iso (f : X ⟶ Spec (CommRingCat.of ℂ))
    {M N : X.Modules} (e : M ≅ N) (d : ℕ) :
    eulerCharacteristic f d M = eulerCharacteristic f d N := by
  apply Finset.sum_congr rfl
  intro n _
  congr 2
  let := Module.compHom (cohomology M n) (baseScalars f)
  let := Module.compHom (cohomology N n) (baseScalars f)
  exact (cohomologyIso f e n).finrank_eq
end
end PiExponentSeshadri.Geometry
end OAI
end

section -- OAI.NumberTheory.PiExponent.Cohomology.EulerExact
namespace OAI
noncomputable section
namespace PiExponentSeshadri
namespace Cohomology
open CategoryTheory CategoryTheory.Abelian
public def alternatingTrunc (a : ℕ → ℤ) (d : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (d+1), (-1 : ℤ)^i * a i
lemma alternatingTrunc_succ (a : ℕ → ℤ) (d : ℕ) :
    alternatingTrunc a (d+1) = alternatingTrunc a d + (-1 : ℤ)^(d+1) * a (d+1) := by
  exact Finset.sum_range_succ _ _
lemma alternating_rank_identity (a b c f g h : ℕ → ℤ)
    (hB : ∀ n, b n = f n + g n) (hC : ∀ n, c n = g n + h n)
    (hA0 : a 0 = f 0) (hA : ∀ n, a (n+1) = h n + f (n+1)) (d : ℕ) :
    alternatingTrunc b d - alternatingTrunc a d - alternatingTrunc c d =
      (-1 : ℤ)^(d+1) * h d := by
  induction d with
  | zero => simp [alternatingTrunc, hB, hC, hA0]
  | succ d ih =>
    simp only [alternatingTrunc_succ]
    calc
      _ = (alternatingTrunc b d - alternatingTrunc a d - alternatingTrunc c d) +
          (-1 : ℤ)^(d+1) * (b (d+1) - a (d+1) - c (d+1)) := by ring
      _ = _ := by rw [ih, hB, hC, hA, pow_succ _ (d+1)]; ring
lemma finrank_middle_of_exact {K U V W : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V]
    (f : U →ₗ[K] V) (g : V →ₗ[K] W) (hfg : Function.Exact f g) :
    Module.finrank K V = Module.finrank K f.range + Module.finrank K g.range := by
  have hh := LinearMap.finrank_range_add_finrank_ker g
  rw [hfg.linearMap_ker_eq] at hh
  omega
universe w v u t
variable {K : Type t} [Field K] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear K C] [HasExt.{w} C]
public def extEuler (E M : C) (d : ℕ) : ℤ :=
  alternatingTrunc (fun n => Module.finrank K (Ext E M n)) d
variable (E : C) {S : ShortComplex C} (hS : S.ShortExact)
public def cohomologyMap₁ (n : ℕ) : Ext E S.X₁ n →ₗ[K] Ext E S.X₂ n :=
  (Ext.mk₀ S.f).postcompOfLinear K E (add_zero n)
public def cohomologyMap₂ (n : ℕ) : Ext E S.X₂ n →ₗ[K] Ext E S.X₃ n :=
  (Ext.mk₀ S.g).postcompOfLinear K E (add_zero n)
public def cohomologyBoundary (n : ℕ) : Ext E S.X₃ n →ₗ[K] Ext E S.X₁ (n+1) :=
  hS.extClass.postcompOfLinear K E rfl
include hS in
lemma cohomology_exact₂ (n : ℕ) :
    Function.Exact (cohomologyMap₁ (K := K) E (S := S) n)
      (cohomologyMap₂ (K := K) E (S := S) n) := by
  intro x
  constructor
  · exact Ext.covariant_sequence_exact₂ E hS x
  · rintro ⟨y, rfl⟩
    change (y.comp (Ext.mk₀ S.f) (add_zero n)).comp (Ext.mk₀ S.g) (add_zero n) = 0
    simp [Ext.mk₀_comp_mk₀]
lemma cohomology_exact₃ (n : ℕ) :
    Function.Exact (cohomologyMap₂ (K := K) E (S := S) n)
      (cohomologyBoundary (K := K) E hS n) := by
  intro x
  constructor
  · exact Ext.covariant_sequence_exact₃ E hS x rfl
  · rintro ⟨y, rfl⟩
    change (y.comp (Ext.mk₀ S.g) (add_zero n)).comp hS.extClass rfl = 0
    rw [Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Ext.comp_zero]
lemma cohomology_exact₁ (n : ℕ) :
    Function.Exact (cohomologyBoundary (K := K) E hS n)
      (cohomologyMap₁ (K := K) E (S := S) (n+1)) := by
  intro x
  constructor
  · exact fun hx => Ext.covariant_sequence_exact₁ E hS x hx rfl
  · rintro ⟨y, rfl⟩
    change (y.comp hS.extClass rfl).comp (Ext.mk₀ S.f) (add_zero (n+1)) = 0
    rw [Ext.comp_assoc_of_third_deg_zero, hS.extClass_comp, Ext.comp_zero]
theorem extEuler_add_of_boundary_zero (d : ℕ)
    (hfinite₁ : ∀ n ≤ d, FiniteDimensional K (Ext E S.X₁ n))
    (hfinite₂ : ∀ n ≤ d, FiniteDimensional K (Ext E S.X₂ n))
    (hfinite₃ : ∀ n ≤ d, FiniteDimensional K (Ext E S.X₃ n))
    (hvan : cohomologyBoundary (K := K) E hS d = 0) :
    extEuler (K := K) E S.X₂ d =
      extEuler (K := K) E S.X₁ d + extEuler (K := K) E S.X₃ d := by
  classical
  let a (n : ℕ) : ℤ := Module.finrank K (Ext E S.X₁ n)
  let b (n : ℕ) : ℤ := Module.finrank K (Ext E S.X₂ n)
  let c (n : ℕ) : ℤ := Module.finrank K (Ext E S.X₃ n)
  let f (n : ℕ) : ℤ := Module.finrank K (cohomologyMap₁ (K := K) E (S := S) n).range
  let g (n : ℕ) : ℤ := Module.finrank K (cohomologyMap₂ (K := K) E (S := S) n).range
  let h (n : ℕ) : ℤ := Module.finrank K (cohomologyBoundary (K := K) E hS n).range
  have hB (n : ℕ) (hn : n ≤ d) : b n = f n + g n := by
    let := hfinite₂ n hn
    dsimp only [b, f, g]
    exact_mod_cast finrank_middle_of_exact _ _ (cohomology_exact₂ (K := K) E hS n)
  have hC (n : ℕ) (hn : n ≤ d) : c n = g n + h n := by
    let := hfinite₃ n hn
    dsimp only [c, g, h]
    exact_mod_cast finrank_middle_of_exact _ _ (cohomology_exact₃ (K := K) E hS n)
  have hA0 : a 0 = f 0 := by
    have : Mono S.f := hS.mono_f
    dsimp only [a, f]
    exact_mod_cast (LinearMap.finrank_range_of_inj
      (f := cohomologyMap₁ (K := K) E (S := S) 0)
      (Ext.postcomp_mk₀_injective_of_mono E S.f)).symm
  have hA (n : ℕ) (hn : n+1 ≤ d) : a (n+1) = h n + f (n+1) := by
    let := hfinite₁ (n+1) hn
    dsimp only [a, h, f]
    exact_mod_cast finrank_middle_of_exact _ _ (cohomology_exact₁ (K := K) E hS n)
  have hind (n : ℕ) (hn : n ≤ d) :
      alternatingTrunc b n - alternatingTrunc a n - alternatingTrunc c n =
        (-1 : ℤ)^(n+1) * h n := by
    induction n with
    | zero => simp [alternatingTrunc, hB 0 hn, hC 0 hn, hA0]
    | succ n ih =>
      have hi := ih (by omega)
      simp only [alternatingTrunc_succ]
      calc
        _ = (alternatingTrunc b n - alternatingTrunc a n - alternatingTrunc c n) +
          (-1 : ℤ)^(n+1) * (b (n+1) - a (n+1) - c (n+1)) := by ring
        _ = _ := by rw [hi, hB (n+1) hn, hC (n+1) hn, hA n hn, pow_succ _ (n+1)]; ring
  have hd : h d = 0 := by
    dsimp only [h]
    rw [hvan, LinearMap.range_zero]
    rw [finrank_bot]
    rfl
  have hh := hind d le_rfl
  rw [hd, mul_zero] at hh
  change alternatingTrunc b d = alternatingTrunc a d + alternatingTrunc c d
  omega
include hS in
theorem extEuler_add (d : ℕ)
    (hfinite₁ : ∀ n ≤ d, FiniteDimensional K (Ext E S.X₁ n))
    (hfinite₂ : ∀ n ≤ d, FiniteDimensional K (Ext E S.X₂ n))
    (hfinite₃ : ∀ n ≤ d, FiniteDimensional K (Ext E S.X₃ n))
    [Subsingleton (Ext E S.X₁ (d+1))] :
    extEuler (K := K) E S.X₂ d =
      extEuler (K := K) E S.X₁ d + extEuler (K := K) E S.X₃ d :=
  extEuler_add_of_boundary_zero E hS d hfinite₁ hfinite₂ hfinite₃ (Subsingleton.elim _ _)
end Cohomology
namespace Geometry
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry
open scoped AlgebraicGeometry
variable {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ))
public def sheafComplexLinear : Linear ℂ X.Modules where
  homModule M N := Module.compHom _ (baseScalars f)
  smul_comp M N P r g h := by
    change ((baseScalars f r) • g) ≫ h = (baseScalars f r) • (g ≫ h)
    exact Linear.smul_comp _ _ _ _ _ _
  comp_smul M N P g r h := by
    change g ≫ ((baseScalars f r) • h) = (baseScalars f r) • (g ≫ h)
    exact Linear.comp_smul _ _ _ _ _ _
public def complexExtModule (M : X.Modules) (n : ℕ) : Module ℂ (cohomology M n) :=
  letI := sheafComplexLinear f
  inferInstance
lemma complexExtModule_eq (M : X.Modules) (n : ℕ) :
    complexExtModule f M n = Module.compHom (cohomology M n) (baseScalars f) := by
  apply Module.ext'
  intro r x
  let := sheafComplexLinear f
  change r • x = (baseScalars f r) • x
  rw [Ext.smul_eq_comp_mk₀ (R := ℂ), Ext.smul_eq_comp_mk₀ (R := Γ(X, ⊤))]
  rfl
lemma eulerCharacteristic_eq_extEuler (M : X.Modules) (d : ℕ) :
    eulerCharacteristic f d M =
      letI := sheafComplexLinear f
      Cohomology.extEuler (K := ℂ) (structureSheaf X) M d := by
  unfold eulerCharacteristic Cohomology.extEuler Cohomology.alternatingTrunc
  apply Finset.sum_congr rfl
  intro n hn
  have hh := complexExtModule_eq f M n
  unfold cohomologyDimension
  rw [← hh]; rfl
theorem eulerCharacteristic_add {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (d : ℕ)
    (hfinite₁ : ∀ n ≤ d, letI := Module.compHom (cohomology S.X₁ n) (baseScalars f)
      FiniteDimensional ℂ (cohomology S.X₁ n))
    (hfinite₂ : ∀ n ≤ d, letI := Module.compHom (cohomology S.X₂ n) (baseScalars f)
      FiniteDimensional ℂ (cohomology S.X₂ n))
    (hfinite₃ : ∀ n ≤ d, letI := Module.compHom (cohomology S.X₃ n) (baseScalars f)
      FiniteDimensional ℂ (cohomology S.X₃ n))
    [Subsingleton (cohomology S.X₁ (d+1))] :
    eulerCharacteristic f d S.X₂ =
      eulerCharacteristic f d S.X₁ + eulerCharacteristic f d S.X₃ := by
  let := sheafComplexLinear f
  rw [eulerCharacteristic_eq_extEuler, eulerCharacteristic_eq_extEuler,
    eulerCharacteristic_eq_extEuler]
  apply Cohomology.extEuler_add (K := ℂ) (structureSheaf X) hS d
  · intro n hn
    have hh := complexExtModule_eq f S.X₁ n
    change @FiniteDimensional ℂ (cohomology S.X₁ n) _ _ (complexExtModule f S.X₁ n)
    rw [hh]
    exact hfinite₁ n hn
  · intro n hn
    have hh := complexExtModule_eq f S.X₂ n
    change @FiniteDimensional ℂ (cohomology S.X₂ n) _ _ (complexExtModule f S.X₂ n)
    rw [hh]
    exact hfinite₂ n hn
  · intro n hn
    have hh := complexExtModule_eq f S.X₃ n
    change @FiniteDimensional ℂ (cohomology S.X₃ n) _ _ (complexExtModule f S.X₃ n)
    rw [hh]
    exact hfinite₃ n hn
end Geometry
end PiExponentSeshadri
end
end OAI
end

section -- OAI.NumberTheory.PiExponent.Cohomology.NakaiCohomology
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}}
public def cohomologyMap (p : X ⟶ Spec (CommRingCat.of ℂ)) {M N : X.Modules}
    (f : M ⟶ N) (n : ℕ) :
    let _ := Module.compHom (cohomology M n) (baseScalars p)
    let _ := Module.compHom (cohomology N n) (baseScalars p)
    cohomology M n →ₗ[ℂ] cohomology N n := by
  dsimp only
  letI := Module.compHom (cohomology M n) (baseScalars p)
  letI := Module.compHom (cohomology N n) (baseScalars p)
  let g := (Ext.mk₀ f).postcompOfLinear Γ(X,⊤) (structureSheaf X) (add_zero n)
  exact { g.toAddHom with map_smul' := fun r x => g.map_smul (baseScalars p r) x }
theorem globalSections_surjective_of_h1_stationary
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (hfinite₁ : let _ := Module.compHom (cohomology S.X₁ 1) (baseScalars p)
      FiniteDimensional ℂ (cohomology S.X₁ 1))
    (hfinite₂ : let _ := Module.compHom (cohomology S.X₂ 1) (baseScalars p)
      FiniteDimensional ℂ (cohomology S.X₂ 1))
    (hrank : cohomologyDimension p S.X₁ 1 = cohomologyDimension p S.X₂ 1)
    (hzero : ∀ z : cohomology S.X₃ 1, z = 0) :
    Function.Surjective (fun s : GlobalSections X S.X₂ => s ≫ S.g) := by
  let := Module.compHom (cohomology S.X₁ 1) (baseScalars p)
  let := Module.compHom (cohomology S.X₂ 1) (baseScalars p)
  have : FiniteDimensional ℂ (cohomology S.X₁ 1) := hfinite₁
  have : FiniteDimensional ℂ (cohomology S.X₂ 1) := hfinite₂
  let f := cohomologyMap p S.f 1
  have hsurj : Function.Surjective f := by
    intro b
    obtain ⟨a,ha⟩ := Ext.covariant_sequence_exact₂ (structureSheaf X) hS b (hzero _)
    exact ⟨a,ha⟩
  have hinj : Function.Injective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mpr hsurj
  intro s
  have hboundary : (Ext.mk₀ s).comp hS.extClass rfl = 0 := by
    apply hinj
    change ((Ext.mk₀ s).comp hS.extClass rfl).comp (Ext.mk₀ S.f) (add_zero 1) = f 0
    rw [map_zero]
    rw [Ext.comp_assoc_of_third_deg_zero, hS.extClass_comp, Ext.comp_zero]
  obtain ⟨a,ha⟩ := Ext.covariant_sequence_exact₃ (structureSheaf X) hS (Ext.mk₀ s) rfl hboundary
  refine ⟨Ext.homEquiv₀ a, ?_⟩
  apply (Ext.mk₀_bijective (structureSheaf X) S.X₃).injective
  rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply]
  exact ha
theorem eventually_constant_of_antitone_nat (a : ℕ → ℕ) (ha : Antitone a) :
    ∃ N, ∀ n, N ≤ n → a n = a N := by
  classical
  have he : ∃ k : ℕ, ∃ n, a n = k := ⟨a 0,0,rfl⟩
  obtain ⟨N,hN⟩ := Nat.find_spec he
  refine ⟨N,fun n hn => le_antisymm (ha hn) ?_⟩
  rw [hN]
  exact Nat.find_min' he ⟨n,rfl⟩
theorem eventual_globalSections_surjective
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (F Q : ℕ → X.Modules)
    (f : ∀ n, F n ⟶ F (n+1)) (g : ∀ n, F (n+1) ⟶ Q n)
    (hcomp : ∀ n, f n ≫ g n = 0)
    (hshort : ∀ n, (ShortComplex.mk (f n) (g n) (hcomp n)).ShortExact)
    (hfinite : ∀ n, let _ := Module.compHom (cohomology (F n) 1) (baseScalars p)
      FiniteDimensional ℂ (cohomology (F n) 1))
    (hzero : ∃ N, ∀ n, N ≤ n → ∀ z : cohomology (Q n) 1, z = 0) :
    ∃ N, ∀ n, N ≤ n →
      Function.Surjective (fun s : GlobalSections X (F (n+1)) => s ≫ g n) := by
  obtain ⟨N₀,hN₀⟩ := hzero
  have hdim (n : ℕ) (hn : N₀ ≤ n) :
      cohomologyDimension p (F (n+1)) 1 ≤ cohomologyDimension p (F n) 1 := by
    let := Module.compHom (cohomology (F n) 1) (baseScalars p)
    let := Module.compHom (cohomology (F (n+1)) 1) (baseScalars p)
    have : FiniteDimensional ℂ (cohomology (F n) 1) := hfinite n
    have hsurj : Function.Surjective (cohomologyMap p (f n) 1) := by
      intro b
      exact Ext.covariant_sequence_exact₂ (structureSheaf X) (hshort n) b (hN₀ n hn _)
    exact LinearMap.finrank_le_finrank_of_surjective hsurj
  let a : ℕ → ℕ := fun n => cohomologyDimension p (F (N₀+n)) 1
  have ha : Antitone a := antitone_nat_of_succ_le (fun n => by
    simpa only [a, Nat.add_assoc] using hdim (N₀+n) (Nat.le_add_right _ _))
  obtain ⟨N,hN⟩ := eventually_constant_of_antitone_nat a ha
  refine ⟨N₀+N,fun n hn => ?_⟩
  have hn₀ : N₀ ≤ n := by omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn₀
  have hk : N ≤ k := by omega
  have he : cohomologyDimension p (F (N₀+k)) 1 =
      cohomologyDimension p (F (N₀+k+1)) 1 := by
    exact (hN k hk).trans (by simpa only [a, Nat.add_assoc] using (hN (k+1) (by omega)).symm)
  exact globalSections_surjective_of_h1_stationary p
    (ShortComplex.mk (f (N₀+k)) (g (N₀+k)) (hcomp (N₀+k)))
    (hshort (N₀+k)) (hfinite _) (hfinite _) he (hN₀ _ (by omega))
theorem cohomologyMap_bijective_of_quotient_vanishing
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (n : ℕ) (hprev : ∀ z : cohomology S.X₃ n, z = 0)
    (hnext : ∀ z : cohomology S.X₃ (n+1), z = 0) :
    Function.Bijective (cohomologyMap p S.f (n+1)) := by
  let := Module.compHom (cohomology S.X₁ (n+1)) (baseScalars p)
  let := Module.compHom (cohomology S.X₂ (n+1)) (baseScalars p)
  constructor
  · apply (injective_iff_map_eq_zero (cohomologyMap p S.f (n+1))).mpr
    intro a ha
    obtain ⟨b,hb⟩ := Ext.covariant_sequence_exact₁ (structureSheaf X) hS a ha rfl
    rw [hprev b, Ext.zero_comp] at hb
    exact hb.symm
  · intro b
    exact Ext.covariant_sequence_exact₂ (structureSheaf X) hS b (hnext _)
theorem cohomologyDimension_eq_of_quotient_vanishing
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (n : ℕ) (hprev : ∀ z : cohomology S.X₃ n, z = 0)
    (hnext : ∀ z : cohomology S.X₃ (n+1), z = 0) :
    cohomologyDimension p S.X₁ (n+1) = cohomologyDimension p S.X₂ (n+1) := by
  let := Module.compHom (cohomology S.X₁ (n+1)) (baseScalars p)
  let := Module.compHom (cohomology S.X₂ (n+1)) (baseScalars p)
  exact (LinearEquiv.ofBijective (cohomologyMap p S.f (n+1))
    (cohomologyMap_bijective_of_quotient_vanishing p S hS n hprev hnext)).finrank_eq
theorem eventual_cohomologyDimension_constant_of_two_sequences
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (F B Q R : ℕ → X.Modules)
    (f : ∀ n, F n ⟶ B n) (g : ∀ n, B n ⟶ Q n)
    (f' : ∀ n, F (n+1) ⟶ B n) (g' : ∀ n, B n ⟶ R n)
    (hcomp : ∀ n, f n ≫ g n = 0) (hcomp' : ∀ n, f' n ≫ g' n = 0)
    (hshort : ∀ n, (ShortComplex.mk (f n) (g n) (hcomp n)).ShortExact)
    (hshort' : ∀ n, (ShortComplex.mk (f' n) (g' n) (hcomp' n)).ShortExact)
    (q : ℕ)
    (hzero : ∃ N, ∀ n, N ≤ n →
      (∀ z : cohomology (Q n) q, z = 0) ∧
      (∀ z : cohomology (Q n) (q+1), z = 0) ∧
      (∀ z : cohomology (R n) q, z = 0) ∧
      (∀ z : cohomology (R n) (q+1), z = 0)) :
    ∃ N, ∀ n, N ≤ n → cohomologyDimension p (F n) (q+1) =
      cohomologyDimension p (F N) (q+1) := by
  obtain ⟨N,hN⟩ := hzero
  have hstep (n : ℕ) (hn : N ≤ n) :
      cohomologyDimension p (F n) (q+1) = cohomologyDimension p (F (n+1)) (q+1) := by
    obtain ⟨hQ₀,hQ₁,hR₀,hR₁⟩ := hN n hn
    exact (cohomologyDimension_eq_of_quotient_vanishing p _ (hshort n) q hQ₀ hQ₁).trans
      (cohomologyDimension_eq_of_quotient_vanishing p _ (hshort' n) q hR₀ hR₁).symm
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => simp
  | succ k ih =>
    exact (hstep (N+k) (by omega)).symm.trans (ih (by omega))
end
end PiExponent.NumericalAmpleness
end OAI
end

section -- OAI.NumberTheory.PiExponent.Cohomology.NakaiEulerGrowth
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry Filter
open PiExponentSeshadri.Geometry
open scoped BigOperators
variable {X : Scheme.{0}}
theorem exists_nonzero_globalSection_of_cohomologyDimension_pos
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules)
    (hpos : 0 < cohomologyDimension p M 0) :
    ∃ s : GlobalSections X M, s ≠ 0 := by
  let := Module.compHom (cohomology M 0) (baseScalars p)
  have : Nontrivial (cohomology M 0) := Module.nontrivial_of_finrank_pos hpos
  obtain ⟨z,hz⟩ := exists_ne (0 : cohomology M 0)
  refine ⟨Ext.homEquiv₀ z, ?_⟩
  intro hs
  apply hz
  have hzero := congrArg (fun s : GlobalSections X M => Ext.mk₀ s) hs
  simpa only [Ext.mk₀_homEquiv₀_apply, Ext.mk₀_zero] using hzero
theorem eulerCharacteristic_eq_zero_sub_one_add_tail
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) (d : ℕ) (hd : 1 ≤ d) :
    eulerCharacteristic p d M =
      (cohomologyDimension p M 0 : ℤ) - (cohomologyDimension p M 1 : ℤ) +
        ∑ i ∈ Finset.range (d - 1),
          (-1 : ℤ) ^ (i + 2) * (cohomologyDimension p M (i + 2) : ℤ) := by
  unfold eulerCharacteristic
  rw [show d + 1 = 2 + (d - 1) by omega, Finset.sum_range_add]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    pow_zero, one_mul, zero_add, pow_one, neg_one_mul]
  simp only [Nat.add_comm 2, sub_eq_add_neg]
theorem eventually_nonzero_globalSection_of_euler_growth
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (F : ℕ → X.Modules)
    (d : ℕ) (hd : 1 ≤ d)
    (hgrowth : Tendsto (fun n => eulerCharacteristic p d (F n)) atTop atTop)
    (hconstant : ∀ i, 2 ≤ i → i ≤ d →
      ∃ c : ℕ, ∀ᶠ n in atTop, cohomologyDimension p (F n) i = c) :
    ∀ᶠ n in atTop, ∃ s : GlobalSections X (F n), s ≠ 0 := by
  classical
  have hh (i : Fin (d - 1)) :
      ∃ c : ℕ, ∀ᶠ n in atTop, cohomologyDimension p (F n) (i.val + 2) = c := by
    apply hconstant (i.val + 2) (by omega) (by have := i.isLt; omega)
  choose c hc using hh
  let C : ℤ := ∑ i : Fin (d - 1), (-1 : ℤ) ^ (i.val + 2) * (c i : ℤ)
  have hall : ∀ᶠ n in atTop,
      ∀ i : Fin (d - 1), cohomologyDimension p (F n) (i.val + 2) = c i :=
    Filter.eventually_all.mpr hc
  have hlarge : ∀ᶠ n in atTop, C < eulerCharacteristic p d (F n) :=
    hgrowth.eventually (eventually_gt_atTop C)
  filter_upwards [hall, hlarge] with n hn hχ
  apply exists_nonzero_globalSection_of_cohomologyDimension_pos p (F n)
  have htail : (∑ i ∈ Finset.range (d - 1),
      (-1 : ℤ) ^ (i + 2) * (cohomologyDimension p (F n) (i + 2) : ℤ)) = C := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    rw [hn i]
  rw [eulerCharacteristic_eq_zero_sub_one_add_tail p (F n) d hd, htail] at hχ
  have hnonneg : (0 : ℤ) ≤ (cohomologyDimension p (F n) 1 : ℤ) := Int.natCast_nonneg _
  omega
theorem eventually_nonzero_globalSection_of_eventually_stationary
    (p : X ⟶ Spec (CommRingCat.of ℂ)) (F : ℕ → X.Modules)
    (d : ℕ) (hd : 1 ≤ d)
    (hgrowth : Tendsto (fun n => eulerCharacteristic p d (F n)) atTop atTop)
    (hstationary : ∀ i, 2 ≤ i → i ≤ d →
      ∃ N, ∀ n, N ≤ n → cohomologyDimension p (F n) i =
        cohomologyDimension p (F N) i) :
    ∀ᶠ n in atTop, ∃ s : GlobalSections X (F n), s ≠ 0 := by
  apply eventually_nonzero_globalSection_of_euler_growth p F d hd hgrowth
  intro i hi hid
  obtain ⟨N,hN⟩ := hstationary i hi hid
  refine ⟨cohomologyDimension p (F N) i, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  exact hN n hn
end
end PiExponent.NumericalAmpleness
end OAI
end

section -- OAI.NumberTheory.PiExponent.Geometry.LineBundleGluing
namespace OAI
noncomputable section
namespace PiExponentSeshadri.LineBundleGluing
section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry
variable {X : Scheme} {ι : Type} (U : ι → X.Opens)
public structure Cocycle where
  transition (i j : ι) (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j) : Γ(X,W)ˣ
  restriction (i j : ι) {V W : X.Opens} (h : V ≤ W) (hi : W ≤ U i) (hj : W ≤ U j) :
    X.presheaf.map (homOfLE h).op (transition i j W hi hj : Γ(X,W)) =
      (transition i j V (h.trans hi) (h.trans hj) : Γ(X,V))
  identity (i : ι) (W : X.Opens) (hi : W ≤ U i) :
    transition i i W hi hi = 1
  cocycle (i j k : ι) (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j) (hk : W ≤ U k) :
    transition i j W hi hj * transition j k W hj hk = transition i k W hi hk
public def LocalIndex (V : X.Opens) := Σ i : ι, {W : X.Opens // W ≤ V ∧ W ≤ U i}
public abbrev Family (V : X.Opens) := ∀ p : LocalIndex U V, Γ(X,p.2.val)
public def localModule (V : X.Opens) (p : LocalIndex U V) :
    Module Γ(X,V) Γ(X,p.2.val) :=
  Module.compHom _ (X.presheaf.map (homOfLE p.2.property.1).op).hom
public instance familyModule (V : X.Opens) : Module Γ(X,V) (Family U V) := by
  letI (p : LocalIndex U V) : Module Γ(X,V) Γ(X,p.2.val) := localModule U V p
  exact Pi.module _ _ _
variable {U} (c : Cocycle U)
public def sections (V : X.Opens) : Submodule Γ(X,V) (Family U V) where
  carrier := {s | (∀ (i : ι) (W W' : X.Opens) (hW : W ≤ V) (hi : W ≤ U i)
    (h : W' ≤ W), X.presheaf.map (homOfLE h).op (s ⟨i,W,hW,hi⟩) =
      s ⟨i,W',h.trans hW,h.trans hi⟩) ∧
    (∀ (i j : ι) (W : X.Opens) (hW : W ≤ V) (hi : W ≤ U i) (hj : W ≤ U j),
      s ⟨i,W,hW,hi⟩ = (c.transition i j W hi hj : Γ(X,W)) * s ⟨j,W,hW,hj⟩)}
  zero_mem' := by
    constructor
    · intro i W W' hW hi h
      change X.presheaf.map (homOfLE h).op (0 : Γ(X, W)) = 0
      exact map_zero _
    · intro i j W hW hi hj
      change (0 : Γ(X, W)) = (c.transition i j W hi hj : Γ(X, W)) * 0
      simp only [mul_zero]
  add_mem' := by
    intro a b ha hb
    constructor
    · intro i W W' hW hi h
      change X.presheaf.map (homOfLE h).op (a ⟨i,W,hW,hi⟩ + b ⟨i,W,hW,hi⟩) = _
      rw [map_add, ha.1 i W W' hW hi h, hb.1 i W W' hW hi h]
      rfl
    · intro i j W hW hi hj
      change a ⟨i,W,hW,hi⟩ + b ⟨i,W,hW,hi⟩ = _
      rw [ha.2 i j W hW hi hj, hb.2 i j W hW hi hj, ← mul_add]
      rfl
  smul_mem' := by
    intro a s hs
    constructor
    · intro i W W' hW hi h
      change X.presheaf.map (homOfLE h).op
        (X.presheaf.map (homOfLE hW).op a * s ⟨i,W,hW,hi⟩) =
        X.presheaf.map (homOfLE (h.trans hW)).op a * s ⟨i,W',h.trans hW,h.trans hi⟩
      rw [map_mul, hs.1 i W W' hW hi h]
      congr 1
      change (X.presheaf.map _ ≫ X.presheaf.map _) a = _
      rw [← Functor.map_comp]
      rfl
    · intro i j W hW hi hj
      change X.presheaf.map (homOfLE hW).op a * s ⟨i,W,hW,hi⟩ =
        (c.transition i j W hi hj : Γ(X,W)) *
          (X.presheaf.map (homOfLE hW).op a * s ⟨j,W,hW,hj⟩)
      rw [hs.2 i j W hW hi hj]
      ring
public def restrict {V W : X.Opens} (h : V ≤ W) : sections c W →+ sections c V where
  toFun s := ⟨fun p => s.val ⟨p.1,p.2.val,p.2.property.1.trans h,p.2.property.2⟩,
    ⟨fun i A B hA hi hBA => s.property.1 i A B (hA.trans h) hi hBA,
     fun i j A hA hi hj => s.property.2 i j A (hA.trans h) hi hj⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl
lemma restrict_smul {V W : X.Opens} (h : V ≤ W) (a : Γ(X,W)) (s : sections c W) :
    restrict c h (a • s) = X.presheaf.map (homOfLE h).op a • restrict c h s := by
  apply Subtype.ext
  funext p
  change X.presheaf.map (homOfLE (p.2.property.1.trans h)).op a * _ =
    X.presheaf.map (homOfLE p.2.property.1).op
      (X.presheaf.map (homOfLE h).op a) * _
  congr 1
  change _ = (X.presheaf.map _ ≫ X.presheaf.map _) a
  rw [← Functor.map_comp]
  rfl
public def presheaf : PresheafOfModules X.ringCatSheaf.obj where
  obj V := ModuleCat.of Γ(X, V.unop) (sections c V.unop)
  map {V W} f := ModuleCat.ofHom
    (Y := (ModuleCat.restrictScalars (X.presheaf.map f).hom).obj
      (ModuleCat.of Γ(X, W.unop) (sections c W.unop)))
    { toFun := restrict c (leOfHom f.unop)
      map_add' := fun a b => (restrict c (leOfHom f.unop)).map_add a b
      map_smul' := fun a s => restrict_smul c _ a s }
  map_id V := by ext; rfl
  map_comp f g := by ext; rfl
public def fromChart {V : X.Opens} (i : ι) (hi : V ≤ U i) (a : Γ(X,V)) : sections c V :=
  ⟨fun p => (c.transition p.1 i p.2.val p.2.property.2 (p.2.property.1.trans hi) :
      Γ(X,p.2.val)) * X.presheaf.map (homOfLE p.2.property.1).op a,
    by
      constructor
      · intro j W W' hW hj h
        change X.presheaf.map (homOfLE h).op
          ((c.transition j i W hj (hW.trans hi) : Γ(X,W)) *
            X.presheaf.map (homOfLE hW).op a) = _
        rw [map_mul, c.restriction]
        congr 1
        change (X.presheaf.map _ ≫ X.presheaf.map _) a = _
        rw [← Functor.map_comp]
        rfl
      · intro j k W hW hj hk
        change (c.transition j i W hj (hW.trans hi) : Γ(X,W)) *
            X.presheaf.map (homOfLE hW).op a =
          (c.transition j k W hj hk : Γ(X,W)) *
            ((c.transition k i W hk (hW.trans hi) : Γ(X,W)) *
              X.presheaf.map (homOfLE hW).op a)
        rw [← mul_assoc, ← Units.val_mul, c.cocycle]⟩
public def chartEquiv {V : X.Opens} (i : ι) (hi : V ≤ U i) :
    sections c V ≃ₗ[Γ(X,V)] Γ(X,V) where
  toFun s := s.val ⟨i,V,le_rfl,hi⟩
  invFun := fromChart c i hi
  left_inv s := by
    apply Subtype.ext
    funext p
    change (c.transition p.1 i p.2.val p.2.property.2 (p.2.property.1.trans hi) :
      Γ(X,p.2.val)) * X.presheaf.map (homOfLE p.2.property.1).op
        (s.val ⟨i,V,le_rfl,hi⟩) = s.val p
    rw [s.property.1 i V p.2.val le_rfl hi p.2.property.1]
    exact (s.property.2 p.1 i p.2.val p.2.property.1 p.2.property.2
      (p.2.property.1.trans hi)).symm
  right_inv a := by
    change (c.transition i i V hi hi : Γ(X,V)) *
      X.presheaf.map (homOfLE (show V ≤ V from le_rfl)).op a = a
    rw [c.identity]
    simp
  map_add' _ _ := rfl
  map_smul' a s := by
    change X.presheaf.map (homOfLE (show V ≤ V from le_rfl)).op a * _ = a * _
    simp
lemma chartEquiv_restrict {V W : X.Opens} (h : V ≤ W) (i : ι) (hi : W ≤ U i)
    (s : sections c W) :
    chartEquiv c i (h.trans hi) (restrict c h s) =
      X.presheaf.map (homOfLE h).op (chartEquiv c i hi s) :=
  (s.property.1 i W V le_rfl hi h).symm
lemma chartEquiv_change {V : X.Opens} (i j : ι) (hi : V ≤ U i) (hj : V ≤ U j)
    (s : sections c V) :
    chartEquiv c i hi s = (c.transition i j V hi hj : Γ(X,V)) * chartEquiv c j hj s :=
  s.property.2 i j V le_rfl hi hj
public def openPresheafFrame (i : ι) (W : X.Opens) (hW : W ≤ U i) :
    (modulePresheafRestrict W.ι).obj (presheaf c) ≅
      (SheafOfModules.unit W.toScheme.ringCatSheaf).val :=
  (modulePresheafRestrictOpensIso W).app _ ≪≫
    PresheafOfModules.isoMk
      (fun V => (chartEquiv c i ((W.ι_image_le V.unop).trans hW)).toModuleIso)
      (fun {V V'} f => by
        ext s
        exact chartEquiv_restrict c
          (Scheme.Hom.image_mono W.ι (leOfHom f.unop)) i
          ((W.ι_image_le V.unop).trans hW) s)
public def chartPresheafFrame (i : ι) :
    (modulePresheafRestrict (U i).ι).obj (presheaf c) ≅
      (SheafOfModules.unit (U i).toScheme.ringCatSheaf).val :=
  openPresheafFrame c i (U i) le_rfl
public def sheaf : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (presheaf c)
public def openFrame (i : ι) (W : X.Opens) (hW : W ≤ U i) :
    (sheaf c).restrict W.ι ≅ SheafOfModules.unit W.toScheme.ringCatSheaf :=
  (moduleSheafificationRestrict W.ι).app (presheaf c) ≪≫
    (PresheafOfModules.sheafification (𝟙 W.toScheme.ringCatSheaf.obj)).mapIso
      (openPresheafFrame c i W hW) ≪≫
    (asIso (PresheafOfModules.sheafificationAdjunction (R := W.toScheme.ringCatSheaf)
      (𝟙 W.toScheme.ringCatSheaf.obj)).counit).app
      (SheafOfModules.unit W.toScheme.ringCatSheaf)
public def lineBundle (hcover : ⊤ ≤ ⨆ i, U i) : LineBundle X where
  sheaf := sheaf c
  locallyRankOne x := by
    have hx : x ∈ ⨆ i, U i := hcover (show x ∈ (⊤ : X.Opens) from trivial)
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    exact ⟨U i,hi,⟨openFrame c i (U i) le_rfl⟩⟩
end
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
variable {X : Scheme}
public def restrictUnit {V W : X.Opens} (h : V ≤ W) : Γ(X,W)ˣ →* Γ(X,V)ˣ :=
  Units.map (X.presheaf.map (homOfLE h).op).hom.toMonoidHom
@[simp] lemma restrictUnit_val {V W : X.Opens} (h : V ≤ W) (a : Γ(X,W)ˣ) :
    (restrictUnit h a : Γ(X,V)) = X.presheaf.map (homOfLE h).op (a : Γ(X,W)) := rfl
@[simp] lemma restrictUnit_trans {V W Z : X.Opens}
    (h : V ≤ W) (k : W ≤ Z) (a : Γ(X,Z)ˣ) :
    restrictUnit h (restrictUnit k a) = restrictUnit (h.trans k) a := by
  apply Units.ext
  change (X.presheaf.map (homOfLE k).op ≫ X.presheaf.map (homOfLE h).op) _ = _
  rw [← Functor.map_comp]
  rfl
@[simp] lemma restrictUnit_refl (V : X.Opens) (a : Γ(X,V)ˣ) :
    restrictUnit (le_refl V) a = a := by
  apply Units.ext
  simp [restrictUnit]
variable {ι : Type} (U : ι → X.Opens)
public structure PairCocycle where
  pair (i j : ι) : Γ(X,U i ⊓ U j)ˣ
  identity (i : ι) :
    restrictUnit (show U i ≤ U i ⊓ U i from le_inf le_rfl le_rfl) (pair i i) = 1
  cocycle (i j k : ι) :
    restrictUnit (show (U i ⊓ U j) ⊓ U k ≤ U i ⊓ U j from inf_le_left) (pair i j) *
      restrictUnit (show (U i ⊓ U j) ⊓ U k ≤ U j ⊓ U k from
        le_inf (inf_le_left.trans inf_le_right) inf_le_right) (pair j k) =
      restrictUnit (show (U i ⊓ U j) ⊓ U k ≤ U i ⊓ U k from
        le_inf (inf_le_left.trans inf_le_left) inf_le_right) (pair i k)
variable {U}
public def PairCocycle.toCocycle (g : PairCocycle U) : Cocycle U where
  transition i j W hi hj := restrictUnit (le_inf hi hj) (g.pair i j)
  restriction i j {V W} h hi hj := by
    exact congrArg Units.val (restrictUnit_trans h (le_inf hi hj) (g.pair i j))
  identity i W hi := by
    have h := congrArg (restrictUnit hi) (g.identity i)
    simpa only [map_one, restrictUnit_trans] using h
  cocycle i j k W hi hj hk := by
    have h := congrArg (restrictUnit (le_inf (le_inf hi hj) hk)) (g.cocycle i j k)
    simpa only [map_mul, restrictUnit_trans] using h
@[simp] lemma PairCocycle.toCocycle_transition (g : PairCocycle U)
    (i j : ι) (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j) :
    g.toCocycle.transition i j W hi hj = restrictUnit (le_inf hi hj) (g.pair i j) := rfl
public def PairCocycle.lineBundle (g : PairCocycle U) (hcover : ⊤ ≤ ⨆ i, U i) :
    PiExponentSeshadri.Geometry.LineBundle X :=
  LineBundleGluing.lineBundle g.toCocycle hcover
end PiExponentSeshadri.LineBundleGluing
end
end OAI
end

section -- OAI.NumberTheory.PiExponent.Geometry.ProjectiveCharts
namespace OAI
noncomputable section
namespace PiExponentSeshadri.Projective
section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open MvPolynomial HomogeneousLocalization
open scoped Classical
lemma homogeneous_eval₂_scale {R S σ : Type*} [CommRing R] [CommRing S]
    {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n)
    (f : R →+* S) (u : σ → S) (a : S) :
    eval₂ f (fun j => a * u j) p = a ^ n * eval₂ f u p := by
  classical
  rw [p.as_sum]
  simp only [eval₂_sum, eval₂_monomial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [mul_pow, Finsupp.prod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hp.degree_eq_sum_deg_support hd]
  ring
variable {R σ : Type*} [CommRing R] (i : σ)
private local instance {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
public abbrev PolyGrade (R σ : Type*) [CommRing R] := MvPolynomial.homogeneousSubmodule σ R
lemma poly_X_mem : X (R := R) i ∈ PolyGrade R σ 1 := isHomogeneous_X R i
public abbrev PolyChart := HomogeneousLocalization.Away (PolyGrade R σ) (X i)
public abbrev ChartVariables := {j : σ // j ≠ i}
public def chartConstants : R →+* PolyChart (R := R) i :=
  (HomogeneousLocalization.fromZeroRingHom _ _).comp
    { toFun := fun r => ⟨C r, isHomogeneous_C _ _⟩
      map_one' := Subtype.ext C_1
      map_mul' := fun _ _ => Subtype.ext C_mul
      map_zero' := Subtype.ext C_0
      map_add' := fun _ _ => Subtype.ext C_add }
public def chartCoordinate (j : σ) : PolyChart (R := R) i :=
  Away.mk _ (poly_X_mem (R := R) i) 1 (X j) (by simpa using poly_X_mem (R := R) j)
public def dehomogenize : MvPolynomial σ R →+* MvPolynomial (ChartVariables i) R :=
  eval₂Hom C (fun j => if h : j = i then 1 else X ⟨j, h⟩)
@[simp] lemma dehomogenize_X_self : dehomogenize (R := R) i (X i) = 1 := by
  classical
  simp [dehomogenize]
public def chartToPoly : PolyChart (R := R) i →+* MvPolynomial (ChartVariables i) R :=
  (Localization.awayLift (dehomogenize i) (X i) (by simp)).comp (algebraMap _ _)
public def polyToChart : MvPolynomial (ChartVariables i) R →+* PolyChart (R := R) i :=
  eval₂Hom (chartConstants i) (fun j => chartCoordinate i j.val)
@[simp] lemma chartToPoly_mk (n : ℕ) (p : MvPolynomial σ R)
    (hp : p ∈ PolyGrade R σ (n • 1)) :
    chartToPoly i (Away.mk _ (poly_X_mem (R := R) i) n p hp) = dehomogenize i p := by
  have h := Localization.awayLift_mk (dehomogenize (R := R) i) (X i) p 1
    (by simp) n
  simpa only [chartToPoly, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    Away.val_mk, one_pow, mul_one] using h
@[simp] lemma chartToPoly_constants (r : R) :
    chartToPoly i (chartConstants i r) = C r := by
  exact (chartToPoly_mk i 0 (C r) (by simp)).trans
    (by simp [dehomogenize])
@[simp] lemma chartToPoly_coordinate (j : σ) :
    chartToPoly (R := R) i (chartCoordinate i j) =
      if h : j = i then 1 else X ⟨j, h⟩ := by
  rw [chartCoordinate, chartToPoly_mk]
  simp [dehomogenize]
lemma chartToPoly_comp_polyToChart :
    (chartToPoly (R := R) i).comp (polyToChart i) = RingHom.id _ := by
  classical
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [polyToChart]
  · intro j
    simp [polyToChart, j.property]
lemma chart_val_mk (n : ℕ) (p : MvPolynomial σ R)
    (hp : p ∈ PolyGrade R σ (n • 1)) :
    (Away.mk _ (poly_X_mem (R := R) i) n p hp).val =
      algebraMap (MvPolynomial σ R) (Localization.Away (X (R := R) i)) p *
        (IsLocalization.Away.invSelf (X (R := R) i)) ^ n := by
  rw [Away.val_mk, Localization.mk_eq_mk', IsLocalization.mk'_eq_mul_mk'_one]
  congr 1
  rw [IsLocalization.Away.invSelf, ← IsLocalization.mk'_pow]
  simp only [one_pow]
  rfl
lemma chart_val_constants (r : R) :
    (chartConstants i r).val =
      algebraMap (MvPolynomial σ R) (Localization.Away (X (R := R) i)) (C r) := by
  exact (chart_val_mk i 0 (C r) (by simp)).trans
    (by simp only [pow_zero, mul_one])
lemma chart_val_coordinate (j : σ) :
    (chartCoordinate (R := R) i j).val =
      algebraMap (MvPolynomial σ R) (Localization.Away (X (R := R) i)) (X j) *
        IsLocalization.Away.invSelf (X (R := R) i) := by
  rw [chartCoordinate, chart_val_mk, pow_one]
lemma chart_dehomogenize_val :
    (algebraMap (PolyChart (R := R) i) (Localization.Away (X i))).comp
      ((polyToChart i).comp (dehomogenize i)) =
    eval₂Hom ((algebraMap (MvPolynomial σ R) (Localization.Away (X (R := R) i))).comp C)
      (fun j => IsLocalization.Away.invSelf (X (R := R) i) *
        algebraMap (MvPolynomial σ R) (Localization.Away (X (R := R) i)) (X j)) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [dehomogenize, polyToChart, chart_val_constants]
  · intro j
    by_cases h : j = i
    · subst j
      simp only [RingHom.comp_apply, dehomogenize_X_self, map_one, eval₂Hom_X']
      symm
      rw [mul_comm]
      exact IsLocalization.Away.mul_invSelf (X i)
    · simp [dehomogenize, polyToChart, h, chart_val_coordinate, mul_comm]
lemma polyToChart_comp_chartToPoly :
    (polyToChart (R := R) i).comp (chartToPoly i) = RingHom.id _ := by
  apply RingHom.ext
  intro x
  obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective _ (poly_X_mem (R := R) i) x
  apply HomogeneousLocalization.val_injective _
  simp only [RingHom.comp_apply, RingHom.id_apply, chartToPoly_mk, chart_val_mk]
  have he := RingHom.congr_fun (chart_dehomogenize_val (R := R) i) p
  change (polyToChart i (dehomogenize i p)).val = _ at he
  rw [he]
  change eval₂ _ _ p = _
  rw [homogeneous_eval₂_scale (by simpa using hp)]
  have hid : eval₂Hom ((algebraMap (MvPolynomial σ R) (Localization.Away (X (R := R) i))).comp C)
      (fun j => algebraMap (MvPolynomial σ R) (Localization.Away (X (R := R) i)) (X j)) =
      algebraMap (MvPolynomial σ R) (Localization.Away (X (R := R) i)) := by
    apply MvPolynomial.ringHom_ext <;> intro r <;> simp
  change _ * (eval₂Hom _ _ p) = _
  rw [hid]
  exact mul_comm _ _
public def polynomialChartEquiv : PolyChart (R := R) i ≃+* MvPolynomial (ChartVariables i) R :=
  { chartToPoly i with
    invFun := polyToChart i
    left_inv := fun p => RingHom.congr_fun (polyToChart_comp_chartToPoly i) p
    right_inv := fun p => RingHom.congr_fun (chartToPoly_comp_polyToChart i) p }
public def projectiveChartIso :
    (Proj.basicOpen (PolyGrade R σ) (X i)).toScheme ≅
      Spec (CommRingCat.of (MvPolynomial (ChartVariables i) R)) :=
  Proj.basicOpenIsoSpec _ (X i) (poly_X_mem (R := R) i) (by decide) ≪≫
    Scheme.Spec.mapIso ((polynomialChartEquiv i).toCommRingCatIso.symm.op)
end
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open MvPolynomial
open scoped Classical
private local instance {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {R σ : Type*} [CommRing R] (i : σ)
public def chartSectionRingEquiv :
    Γ(Proj (PolyGrade R σ), Proj.basicOpen (PolyGrade R σ) (X i)) ≃+*
      MvPolynomial (ChartVariables i) R :=
  ((Proj.basicOpen (PolyGrade R σ) (X i)).topIso.symm ≪≫
    Scheme.Γ.mapIso (projectiveChartIso (R := R) i).symm.op ≪≫
    Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ChartVariables i) R))).commRingCatIsoToRingEquiv
lemma standardChart_isAffineOpen :
    IsAffineOpen (Proj.basicOpen (PolyGrade R σ) (X i)) :=
  Proj.isAffineOpen_basicOpen _ _ (poly_X_mem i) (by decide)
lemma standardChart_cover :
    (⨆ i : σ, Proj.basicOpen (PolyGrade R σ) (X i)) = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro n hn p hp
  change p ∈ idealOfVars σ R
  rw [← pow_one (idealOfVars σ R), mem_pow_idealOfVars_iff]
  intro d hd
  change 1 ≤ d.sum fun _ v => v
  rw [Finsupp.sum, ← hp.degree_eq_sum_deg_support hd]
  exact hn
end PiExponentSeshadri.Projective
end
end OAI
end

section -- OAI.NumberTheory.PiExponent.Geometry.PolynomialProjectiveStructure
namespace OAI
noncomputable section
namespace PiExponent
open MvPolynomial AlgebraicGeometry CategoryTheory
universe u
variable (R σ : Type u) [CommRing R]
private local instance {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
public def polynomialGradeZeroEquiv : R ≃+* homogeneousSubmodule σ R 0 :=
  RingEquiv.ofBijective (algebraMap R (homogeneousSubmodule σ R 0)) (by
    constructor
    · intro a b h
      apply MvPolynomial.C_injective
      exact congrArg (fun x : homogeneousSubmodule σ R 0 => (x : MvPolynomial σ R)) h
    · intro p
      refine ⟨p.1.coeff 0, ?_⟩
      apply Subtype.ext
      exact (MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
        ((MvPolynomial.totalDegree_zero_iff_isHomogeneous σ).mpr p.2)).symm)
public def polynomialProjectiveProjection : Proj (homogeneousSubmodule σ R) ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero (homogeneousSubmodule σ R) ≫
    Spec.map (CommRingCat.ofHom (polynomialGradeZeroEquiv R σ).toRingHom)
public instance : IsScalarTower R (homogeneousSubmodule σ R 0) (MvPolynomial σ R) :=
  IsScalarTower.of_algebraMap_eq (R := R) (S := homogeneousSubmodule σ R 0)
    (A := MvPolynomial σ R) (fun _ => rfl)
public instance [Finite σ] : Algebra.FiniteType (homogeneousSubmodule σ R 0) (MvPolynomial σ R) :=
  Algebra.FiniteType.of_restrictScalars_finiteType R
    (homogeneousSubmodule σ R 0) (MvPolynomial σ R)
public instance polynomialProjectiveProjection_proper [Finite σ] :
    IsProper (polynomialProjectiveProjection R σ) := by
  have : IsProper (Proj.toSpecZero (homogeneousSubmodule σ R)) := inferInstance
  have : IsIso (Spec.map (CommRingCat.ofHom (polynomialGradeZeroEquiv R σ).toRingHom)) := by
    change IsIso (Spec.map (polynomialGradeZeroEquiv R σ).toCommRingCatIso.hom)
    infer_instance
  exact MorphismProperty.comp_mem (@IsProper) _ _ inferInstance inferInstance
end PiExponent
end
end OAI
end

section -- OAI.NumberTheory.PiExponent.Geometry.ProjectiveChartOverlaps
namespace OAI
namespace PiExponentSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MvPolynomial
open scoped Classical
private local instance {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
lemma openImmersionSectionIso_restrict {Y Z : Scheme} (f : Y ⟶ Z)
    [IsOpenImmersion f] {U V : Z.Opens} (h : U ≤ V) :
    Z.presheaf.map (homOfLE (inf_le_inf_left f.opensRange h)).op ≫
      (IsOpenImmersion.ΓIso f U).inv =
    (IsOpenImmersion.ΓIso f V).inv ≫
      Y.presheaf.map (homOfLE (show f ⁻¹ᵁ U ≤ f ⁻¹ᵁ V from fun _ hx => h hx)).op := by
  simp only [IsOpenImmersion.ΓIso_inv, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
variable {R σ : Type*} [CommRing R] (i j : σ)
lemma coordinate_chart_preimage :
    Proj.awayι (PolyGrade R σ) (X i) (poly_X_mem i) (by decide) ⁻¹ᵁ
      Proj.basicOpen (PolyGrade R σ) (X j) =
      PrimeSpectrum.basicOpen (chartCoordinate (R := R) i j) := by
  rw [Proj.awayι_preimage_basicOpen _ _ (by decide) (poly_X_mem j) (by decide)]
  congr 1
  apply HomogeneousLocalization.val_injective _
  simp [HomogeneousLocalization.Away.isLocalizationElem, chartCoordinate,
    HomogeneousLocalization.Away.val_mk]
public def chartPairSectionRingEquiv :
    Γ(Proj (PolyGrade R σ),
      Proj.basicOpen (PolyGrade R σ) (X i) ⊓ Proj.basicOpen (PolyGrade R σ) (X j)) ≃+*
      Localization.Away (chartCoordinate (R := R) i j) := by
  let f := Proj.awayι (PolyGrade R σ) (X i) (poly_X_mem i) (by decide)
  have e := IsOpenImmersion.ΓIso f (Proj.basicOpen (PolyGrade R σ) (X j))
  dsimp only [f] at e
  rw [Proj.opensRange_awayι, coordinate_chart_preimage] at e
  letI : Algebra (PolyChart (R := R) i)
      Γ(Spec (CommRingCat.of (PolyChart (R := R) i)),
        PrimeSpectrum.basicOpen (chartCoordinate (R := R) i j)) :=
    AlgebraicGeometry.StructureSheaf.openAlgebra _ _
  letI : IsLocalization.Away (chartCoordinate (R := R) i j)
      Γ(Spec (CommRingCat.of (PolyChart (R := R) i)),
        PrimeSpectrum.basicOpen (chartCoordinate (R := R) i j)) :=
    AlgebraicGeometry.StructureSheaf.IsLocalization.to_basicOpen _ _
  exact e.symm.commRingCatIsoToRingEquiv.trans
    (IsLocalization.algEquiv (Submonoid.powers (chartCoordinate (R := R) i j))
      Γ(Spec (CommRingCat.of (PolyChart (R := R) i)),
        PrimeSpectrum.basicOpen (chartCoordinate (R := R) i j))
      (Localization.Away (chartCoordinate (R := R) i j))).toRingEquiv
lemma coordinate_finset_preimage (s : Finset σ) :
    Proj.awayι (PolyGrade R σ) (X i) (poly_X_mem i) (by decide) ⁻¹ᵁ
      (s.inf fun j => Proj.basicOpen (PolyGrade R σ) (X j)) =
      PrimeSpectrum.basicOpen (∏ j ∈ s, chartCoordinate (R := R) i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; rfl
  | @insert j s hjs ih =>
    simp only [Finset.inf_insert, Finset.prod_insert hjs, Scheme.Hom.preimage_inf, ih,
      coordinate_chart_preimage, PrimeSpectrum.basicOpen_mul]
    rfl
public def chartFiniteSectionRingEquiv (s : Finset σ) :
    Γ(Proj (PolyGrade R σ),
      Proj.basicOpen (PolyGrade R σ) (X i) ⊓
        s.inf (fun j => Proj.basicOpen (PolyGrade R σ) (X j))) ≃+*
      Localization.Away (∏ j ∈ s, chartCoordinate (R := R) i j) := by
  let f := Proj.awayι (PolyGrade R σ) (X i) (poly_X_mem i) (by decide)
  have e := IsOpenImmersion.ΓIso f (s.inf fun j => Proj.basicOpen (PolyGrade R σ) (X j))
  dsimp only [f] at e
  rw [Proj.opensRange_awayι, coordinate_finset_preimage] at e
  let z := ∏ j ∈ s, chartCoordinate (R := R) i j
  letI : Algebra (PolyChart (R := R) i)
      Γ(Spec (CommRingCat.of (PolyChart (R := R) i)), PrimeSpectrum.basicOpen z) :=
    AlgebraicGeometry.StructureSheaf.openAlgebra _ _
  letI : IsLocalization.Away z
      Γ(Spec (CommRingCat.of (PolyChart (R := R) i)), PrimeSpectrum.basicOpen z) :=
    AlgebraicGeometry.StructureSheaf.IsLocalization.to_basicOpen _ _
  exact e.symm.commRingCatIsoToRingEquiv.trans
    (IsLocalization.algEquiv (Submonoid.powers z)
      Γ(Spec (CommRingCat.of (PolyChart (R := R) i)), PrimeSpectrum.basicOpen z)
      (Localization.Away z)).toRingEquiv
public def chartFinitePolynomialRingEquiv (s : Finset σ) :
    Γ(Proj (PolyGrade R σ),
      Proj.basicOpen (PolyGrade R σ) (X i) ⊓
        s.inf (fun j => Proj.basicOpen (PolyGrade R σ) (X j))) ≃+*
      Localization.Away (∏ j ∈ s, chartToPoly (R := R) i (chartCoordinate i j)) :=
  (chartFiniteSectionRingEquiv i s).trans
    (IsLocalization.ringEquivOfRingEquiv
      (M := Submonoid.powers (∏ j ∈ s, chartCoordinate (R := R) i j))
      (T := Submonoid.powers (∏ j ∈ s, chartToPoly (R := R) i (chartCoordinate i j)))
      (Localization.Away (∏ j ∈ s, chartCoordinate (R := R) i j))
      (Localization.Away (∏ j ∈ s, chartToPoly (R := R) i (chartCoordinate i j)))
      (polynomialChartEquiv i) (by
      rw [Submonoid.map_powers]
      congr 1
      exact map_prod (polynomialChartEquiv i) _ _))
public def chartVariableOverlapRingEquiv (s : Finset (ChartVariables i)) :
    Γ(Proj (PolyGrade R σ),
      Proj.basicOpen (PolyGrade R σ) (X i) ⊓
        s.inf (fun j => Proj.basicOpen (PolyGrade R σ) (X j.val))) ≃+*
      Localization.Away (∏ j ∈ s, (X j : MvPolynomial (ChartVariables i) R)) := by
  classical
  have hprod : (∏ j ∈ s.image Subtype.val,
      chartToPoly (R := R) i (chartCoordinate i j)) =
      ∏ j ∈ s, (X j : MvPolynomial (ChartVariables i) R) := by
    rw [Finset.prod_image]
    · apply Finset.prod_congr rfl
      intro j hj
      simp [chartToPoly_coordinate, j.property]
    · intro a ha b hb hab
      exact Subtype.ext hab
  have e := chartFinitePolynomialRingEquiv (R := R) i (s.image Subtype.val)
  rw [hprod, Finset.inf_image] at e
  exact e
end
end PiExponentSeshadri.Projective
end OAI
end

section -- OAI.NumberTheory.PiExponent.Geometry.ProjectiveChartRingNaturalityCore
namespace OAI
namespace PiExponentSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MvPolynomial
open scoped Classical
private local instance {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
private local instance {R : CommRingCat} (U : (TopologicalSpace.Opens (PrimeSpectrum R))ᵒᵖ) : Algebra R ((AlgebraicGeometry.Spec.structureSheaf R).obj.obj U) := AlgebraicGeometry.StructureSheaf.openAlgebra (R := R) U
variable {R σ : Type*} [CommRing R] (i : σ)
lemma away_chart_preimage_self :
    Proj.awayι (PolyGrade R σ) (X i) (poly_X_mem i) (by decide) ⁻¹ᵁ
      Proj.basicOpen (PolyGrade R σ) (X i) = ⊤ := by
  rw [← Proj.opensRange_awayι _ _ (poly_X_mem i) (by decide)]
  exact Scheme.Hom.preimage_opensRange _
lemma away_chart_appLE_top :
    (Proj.awayι (PolyGrade R σ) (X i) (poly_X_mem i) (by decide)).appLE
      (Proj.basicOpen (PolyGrade R σ) (X i)) ⊤
      (by rw [away_chart_preimage_self]) =
    (Proj.basicOpen (PolyGrade R σ) (X i)).topIso.inv ≫
      (Proj.basicOpenIsoSpec (PolyGrade R σ) (X i) (poly_X_mem i) (by decide)).inv.appTop := by
  change ((Proj.basicOpenIsoSpec (PolyGrade R σ) (X i) (poly_X_mem i) (by decide)).inv ≫
    (Proj.basicOpen (PolyGrade R σ) (X i)).ι).appLE _ _ _ = _
  rw [← Scheme.Hom.appLE_comp_appLE _ _ _ ⊤ ⊤
    (by simp) (by simp)]
  simp only [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
  congr 1
private lemma chartIso_pullback_top {X : Scheme} (U : X.Opens) (A : CommRingCat)
    (e : U.toScheme ≅ Spec A) (g : A ⟶ Γ(X,U))
    (he : e.hom.appTop = (Scheme.ΓSpecIso A).hom ≫ g ≫ U.topIso.inv) :
    g ≫ U.topIso.inv ≫ e.inv.appTop = (Scheme.ΓSpecIso A).inv := by
  apply (cancel_epi (Scheme.ΓSpecIso A).hom).mp
  rw [Iso.hom_inv_id]
  calc
    _ = e.hom.appTop ≫ e.inv.appTop := by rw [he]; simp only [Category.assoc]
    _ = 𝟙 _ := by rw [← Scheme.Hom.comp_appTop, e.inv_hom_id, Scheme.Hom.id_appTop]
lemma awayToSection_pullback_top :
    Proj.awayToSection (PolyGrade R σ) (X i) ≫
      (Proj.awayι (PolyGrade R σ) (X i) (poly_X_mem i) (by decide)).appLE
        (Proj.basicOpen (PolyGrade R σ) (X i)) ⊤
        (by rw [away_chart_preimage_self]) =
      (Scheme.ΓSpecIso (CommRingCat.of (PolyChart (R := R) i))).inv := by
  rw [away_chart_appLE_top]
  apply chartIso_pullback_top
  exact Proj.basicOpenToSpec_app_top (PolyGrade R σ) (X i)
local instance chartOpenAlgebra
    (V : (Spec (CommRingCat.of (PolyChart (R := R) i))).Opens) :
    Algebra (PolyChart (R := R) i) Γ(Spec (CommRingCat.of (PolyChart (R := R) i)),V) :=
  AlgebraicGeometry.StructureSheaf.openAlgebra _ _
lemma awayToSection_pullback_open (V : (Spec (CommRingCat.of (PolyChart (R := R) i))).Opens)
    (hV : V ≤ Proj.awayι (PolyGrade R σ) (X i) (poly_X_mem i) (by decide) ⁻¹ᵁ
      Proj.basicOpen (PolyGrade R σ) (X i)) :
    Proj.awayToSection (PolyGrade R σ) (X i) ≫
      (Proj.awayι (PolyGrade R σ) (X i) (poly_X_mem i) (by decide)).appLE
        (Proj.basicOpen (PolyGrade R σ) (X i)) V hV =
      CommRingCat.ofHom (algebraMap (PolyChart (R := R) i) Γ(Spec (CommRingCat.of (PolyChart (R := R) i)),V)) := by
  change _ = (Scheme.ΓSpecIso (CommRingCat.of (PolyChart (R := R) i))).inv ≫
    (Spec (CommRingCat.of (PolyChart (R := R) i))).presheaf.map (homOfLE le_top).op
  rw [← awayToSection_pullback_top (R := R) i, Category.assoc]
  congr 1
private def relabeledSectionIso {Y Z : Scheme} (f : Y ⟶ Z) [IsOpenImmersion f]
    (V U : Z.Opens) (W : Y.Opens) (hU : f.opensRange = U) (hW : f ⁻¹ᵁ V = W) :
    Γ(Y,W) ≅ Γ(Z,U ⊓ V) := by
  have e := IsOpenImmersion.ΓIso f V
  rw [hU, hW] at e
  exact e
private lemma relabeledSectionIso_inv {Y Z : Scheme} (f : Y ⟶ Z) [IsOpenImmersion f]
    (V U : Z.Opens) (W : Y.Opens) (hU : f.opensRange = U) (hW : f ⁻¹ᵁ V = W) :
    (relabeledSectionIso f V U W hU hW).inv = f.appLE (U ⊓ V) W (by
      rw [← hU, ← hW, ← f.image_preimage_eq_opensRange_inf, f.preimage_image_eq]) := by
  subst U
  subst W
  exact IsOpenImmersion.ΓIso_inv f V
lemma chartFiniteSectionRingEquiv_restrict (s : Finset σ) (a : PolyChart (R := R) i) :
    chartFiniteSectionRingEquiv i s
      ((Proj (PolyGrade R σ)).presheaf.map (homOfLE inf_le_left).op
        (Proj.awayToSection (PolyGrade R σ) (X i) a)) =
      algebraMap _ _ a := by
  classical
  let z := ∏ j ∈ s, chartCoordinate (R := R) i j
  let : Algebra (PolyChart (R := R) i)
      Γ(Spec (CommRingCat.of (PolyChart (R := R) i)), PrimeSpectrum.basicOpen z) :=
    AlgebraicGeometry.StructureSheaf.openAlgebra _ _
  let : IsLocalization.Away z
      Γ(Spec (CommRingCat.of (PolyChart (R := R) i)), PrimeSpectrum.basicOpen z) :=
    AlgebraicGeometry.StructureSheaf.IsLocalization.to_basicOpen _ _
  let E := IsLocalization.algEquiv (Submonoid.powers z)
    Γ(Spec (CommRingCat.of (PolyChart (R := R) i)), PrimeSpectrum.basicOpen z)
    (Localization.Away z)
  change E ((relabeledSectionIso
    (Proj.awayι (PolyGrade R σ) (X i) (poly_X_mem i) (by decide))
    (s.inf fun j => Proj.basicOpen (PolyGrade R σ) (X j))
    (Proj.basicOpen (PolyGrade R σ) (X i)) (PrimeSpectrum.basicOpen z)
    (Proj.opensRange_awayι _ _ (poly_X_mem i) (by decide))
    (coordinate_finset_preimage i s)).inv
      ((Proj (PolyGrade R σ)).presheaf.map (homOfLE inf_le_left).op
        (Proj.awayToSection (PolyGrade R σ) (X i) a))) = _
  rw [← E.commutes a]
  apply congrArg E
  erw [relabeledSectionIso_inv]
  change (Proj.awayToSection (PolyGrade R σ) (X i) ≫
    (Proj (PolyGrade R σ)).presheaf.map (homOfLE inf_le_left).op ≫
    (Proj.awayι (PolyGrade R σ) (X i) (poly_X_mem i) (by decide)).appLE _ _ _) a = _
  erw [Scheme.Hom.map_appLE]
  exact congrArg (fun f : CommRingCat.of (PolyChart (R := R) i) ⟶
    Γ(Spec (CommRingCat.of (PolyChart (R := R) i)), PrimeSpectrum.basicOpen z) => f a)
    (awayToSection_pullback_open i (PrimeSpectrum.basicOpen z) _)
lemma chartFinitePolynomialRingEquiv_restrict (s : Finset σ) (a : PolyChart (R := R) i) :
    chartFinitePolynomialRingEquiv i s
      ((Proj (PolyGrade R σ)).presheaf.map (homOfLE inf_le_left).op
        (Proj.awayToSection (PolyGrade R σ) (X i) a)) =
      algebraMap _ _ (chartToPoly i a) := by
  rw [chartFinitePolynomialRingEquiv, RingEquiv.trans_apply, chartFiniteSectionRingEquiv_restrict]
  exact IsLocalization.ringEquivOfRingEquiv_eq _ _
lemma chartFinitePolynomialRingEquiv_restrict_poly (s : Finset σ)
    (p : MvPolynomial (ChartVariables i) R) :
    chartFinitePolynomialRingEquiv i s
      ((Proj (PolyGrade R σ)).presheaf.map (homOfLE inf_le_left).op
        (Proj.awayToSection (PolyGrade R σ) (X i) (polyToChart i p))) =
      algebraMap _ _ p := by
  rw [chartFinitePolynomialRingEquiv_restrict]
  have h := RingHom.congr_fun (chartToPoly_comp_polyToChart (R := R) i) p
  change chartToPoly i (polyToChart i p) = p at h
  rw [h]
end
end PiExponentSeshadri.Projective
end OAI
end

section -- OAI.NumberTheory.PiExponent.Geometry.ProjectiveChartRingNaturality
namespace OAI
namespace PiExponentSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MvPolynomial
open scoped Classical
private local instance {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
private local instance {R : CommRingCat} (U : (TopologicalSpace.Opens (PrimeSpectrum R))ᵒᵖ) : Algebra R ((AlgebraicGeometry.Spec.structureSheaf R).obj.obj U) := AlgebraicGeometry.StructureSheaf.openAlgebra (R := R) U
variable {R σ : Type*} [CommRing R] (i : σ)
private def relabeledOverlapEquiv {X : Scheme} {A : Type*} [CommRing A]
    (U V V' : X.Opens) (z z' : A)
    (e : Γ(X,U ⊓ V) ≃+* Localization.Away z) (hz : z = z') (hV : V = V') :
    Γ(X,U ⊓ V') ≃+* Localization.Away z' := by
  rw [hz, hV] at e
  exact e
private lemma relabeledOverlapEquiv_restrict {X : Scheme} {A : Type*} [CommRing A]
    (U V V' : X.Opens) (z z' : A)
    (e : Γ(X,U ⊓ V) ≃+* Localization.Away z) (hz : z = z') (hV : V = V')
    (a : Γ(X,U)) (p : A)
    (h : e (X.presheaf.map (homOfLE inf_le_left).op a) = algebraMap _ _ p) :
    relabeledOverlapEquiv U V V' z z' e hz hV
      (X.presheaf.map (homOfLE inf_le_left).op a) = algebraMap _ _ p := by
  subst z'
  subst V'
  exact h
lemma chartVariableOverlapRingEquiv_restrict (s : Finset (ChartVariables i))
    (p : MvPolynomial (ChartVariables i) R) :
    chartVariableOverlapRingEquiv i s
      ((Proj (PolyGrade R σ)).presheaf.map (homOfLE inf_le_left).op
        (Proj.awayToSection (PolyGrade R σ) (X i) (polyToChart i p))) =
      algebraMap _ _ p := by
  classical
  have hprod : (∏ j ∈ s.image Subtype.val,
      chartToPoly (R := R) i (chartCoordinate i j)) =
      ∏ j ∈ s, (X j : MvPolynomial (ChartVariables i) R) := by
    rw [Finset.prod_image]
    · apply Finset.prod_congr rfl
      intro j hj
      simp [chartToPoly_coordinate, j.property]
    · intro a ha b hb hab
      exact Subtype.ext hab
  change relabeledOverlapEquiv
    (Proj.basicOpen (PolyGrade R σ) (X i))
    ((s.image Subtype.val).inf fun j => Proj.basicOpen (PolyGrade R σ) (X j))
    (s.inf fun j => Proj.basicOpen (PolyGrade R σ) (X j.val)) _ _
    (chartFinitePolynomialRingEquiv i (s.image Subtype.val)) hprod
    (by rw [Finset.inf_image]; rfl) _ = _
  apply relabeledOverlapEquiv_restrict
  exact chartFinitePolynomialRingEquiv_restrict_poly i (s.image Subtype.val) p
lemma chartVariableOverlapRingEquiv_restrict_chart (s : Finset (ChartVariables i))
    (a : PolyChart (R := R) i) :
    chartVariableOverlapRingEquiv i s
      ((Proj (PolyGrade R σ)).presheaf.map (homOfLE inf_le_left).op
        (Proj.awayToSection (PolyGrade R σ) (X i) a)) =
      algebraMap _ _ (chartToPoly i a) := by
  have h := chartVariableOverlapRingEquiv_restrict i s (chartToPoly i a)
  have hid := RingHom.congr_fun (polyToChart_comp_chartToPoly (R := R) i) a
  change polyToChart i (chartToPoly i a) = a at hid
  simpa only [hid] using h
@[simp] lemma chartVariableOverlapRingEquiv_restrict_coordinate
    (s : Finset (ChartVariables i)) (j : ChartVariables i) :
    chartVariableOverlapRingEquiv i s
      ((Proj (PolyGrade R σ)).presheaf.map (homOfLE inf_le_left).op
        (Proj.awayToSection (PolyGrade R σ) (X i) (chartCoordinate i j.val))) =
      algebraMap _ _ (X (R := R) j) := by
  rw [chartVariableOverlapRingEquiv_restrict_chart]
  simp [chartToPoly_coordinate, j.property]
@[simp] lemma chartVariableOverlapRingEquiv_restrict_constant
    (s : Finset (ChartVariables i)) (r : R) :
    chartVariableOverlapRingEquiv i s
      ((Proj (PolyGrade R σ)).presheaf.map (homOfLE inf_le_left).op
        (Proj.awayToSection (PolyGrade R σ) (X i) (chartConstants i r))) =
      algebraMap _ _ (C (σ := ChartVariables i) r) := by
  rw [chartVariableOverlapRingEquiv_restrict_chart, chartToPoly_constants]
lemma chartVariableOverlapRingEquiv_restriction_algebraMap
    (s t : Finset (ChartVariables i))
    (h : Proj.basicOpen (PolyGrade R σ) (X i) ⊓
        t.inf (fun j => Proj.basicOpen (PolyGrade R σ) (X j.val)) ≤
      Proj.basicOpen (PolyGrade R σ) (X i) ⊓
        s.inf (fun j => Proj.basicOpen (PolyGrade R σ) (X j.val)))
    (p : MvPolynomial (ChartVariables i) R) :
    chartVariableOverlapRingEquiv i t
      ((Proj (PolyGrade R σ)).presheaf.map (homOfLE h).op
        ((chartVariableOverlapRingEquiv i s).symm (algebraMap _ _ p))) =
      algebraMap _ _ p := by
  have hs : (chartVariableOverlapRingEquiv i s).symm (algebraMap _ _ p) =
      (Proj (PolyGrade R σ)).presheaf.map (homOfLE inf_le_left).op
        (Proj.awayToSection (PolyGrade R σ) (X i) (polyToChart i p)) := by
    apply (chartVariableOverlapRingEquiv i s).injective
    rw [RingEquiv.apply_symm_apply]
    exact (chartVariableOverlapRingEquiv_restrict i s p).symm
  rw [hs]
  change chartVariableOverlapRingEquiv i t
    (((Proj (PolyGrade R σ)).presheaf.map (homOfLE inf_le_left).op ≫
      (Proj (PolyGrade R σ)).presheaf.map (homOfLE h).op) _) = _
  rw [← Functor.map_comp]
  exact chartVariableOverlapRingEquiv_restrict i t p
end
end PiExponentSeshadri.Projective
end OAI
end

section -- OAI.NumberTheory.PiExponent.Geometry.ProjectiveChartSections
namespace OAI
noncomputable section
namespace PiExponentSeshadri.ProjectiveChartSections
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry ModuleFlasque RestrictionCohomology
private abbrev schemeFreeOpen (X : Scheme) (U : X.Opens) : X.Modules :=
  freeOpen X.ringCatSheaf U
variable {X : Scheme} (U : X.Opens) (M : X.Modules)
public def framedSectionsEquiv (e : M.restrict U.ι ≅ structureSheaf U.toScheme) :
    Γ(M,U) ≃+ Γ(U.toScheme,⊤) :=
  (restrictionSectionsIso U M).addCommGroupIsoToAddEquiv.symm.trans
    { toFun := fun x => e.hom.val.app (op ⊤) x
      invFun := fun x => e.inv.val.app (op ⊤) x
      left_inv := fun x => by
        have h := congrArg (fun f => f.val.app (op ⊤) x) e.hom_inv_id
        exact h
      right_inv := fun x => by
        have h := congrArg (fun f => f.val.app (op ⊤) x) e.inv_hom_id
        exact h
      map_add' := fun x y => map_add _ _ _ }
public def framedCoefficientsEquiv (e : M.restrict U.ι ≅ structureSheaf U.toScheme) :
    Γ(M,U) ≃+ Γ(X,U) :=
  (framedSectionsEquiv U M e).trans U.topIso.commRingCatIsoToRingEquiv.toAddEquiv
public def freeOpenAddEquiv : (schemeFreeOpen X U ⟶ M) ≃+ Γ(M,U) :=
  { freeOpenEquiv X.ringCatSheaf M U with
    map_add' := fun f g => by rfl }
public def framedHomCoefficientsEquiv (e : M.restrict U.ι ≅ structureSheaf U.toScheme) :
    (schemeFreeOpen X U ⟶ M) ≃+ Γ(X,U) :=
  (freeOpenAddEquiv U M).trans (framedCoefficientsEquiv U M e)
public def framedHomRingEquiv {A : Type*} [CommRing A]
    (e : M.restrict U.ι ≅ structureSheaf U.toScheme) (r : Γ(X,U) ≃+* A) :
    (schemeFreeOpen X U ⟶ M) ≃+ A :=
  (framedHomCoefficientsEquiv U M e).trans r.toAddEquiv
open PiExponent.ProjectiveMonomialCech
open PiExponent.GeometrySupport.ProjectiveLaurentVertex
variable {R ι : Type} [CommRing R] [Fintype ι] (i : ι) (d : ℤ)
public def framedLaurentVertex (e : M.restrict U.ι ≅ structureSheaf U.toScheme)
    (r : Γ(X,U) ≃+* MvPolynomial {j : ι // j ≠ i} R) :
    (schemeFreeOpen X U ⟶ M) →+ Laurent ι R d :=
  (vertexLaurent i d).toAddMonoidHom.comp (framedHomRingEquiv U M e r).toAddMonoidHom
theorem framedLaurentVertex_regular (e : M.restrict U.ι ≅ structureSheaf U.toScheme)
    (r : Γ(X,U) ≃+* MvPolynomial {j : ι // j ≠ i} R)
    (s : schemeFreeOpen X U ⟶ M) :
    RegularOn {i} (framedLaurentVertex U M i d e r s) :=
  vertexLaurent_regular i d _
theorem framedLaurentVertex_injective (e : M.restrict U.ι ≅ structureSheaf U.toScheme)
    (r : Γ(X,U) ≃+* MvPolynomial {j : ι // j ≠ i} R) :
    Function.Injective (framedLaurentVertex U M i d e r) :=
  (vertexLaurent_injective i d).comp (framedHomRingEquiv U M e r).injective
theorem framedLaurentVertex_surjective_regular
    (e : M.restrict U.ι ≅ structureSheaf U.toScheme)
    (r : Γ(X,U) ≃+* MvPolynomial {j : ι // j ≠ i} R)
    (p : Laurent ι R d) (hp : RegularOn {i} p) :
    ∃ s : schemeFreeOpen X U ⟶ M, framedLaurentVertex U M i d e r s = p := by
  obtain ⟨b, hb⟩ := vertexLaurent_surjective_regular i d p hp
  refine ⟨(framedHomRingEquiv U M e r).symm b, ?_⟩
  change vertexLaurent i d ((framedHomRingEquiv U M e r)
    ((framedHomRingEquiv U M e r).symm b)) = p
  rw [AddEquiv.apply_symm_apply, hb]
public def powerHomRingEquiv {A : Type*} [CommRing A]
    (e : M.restrict U.ι ≅ structureSheaf U.toScheme) (r : Γ(X,U) ≃+* A) (n : ℕ) :
    (schemeFreeOpen X U ⟶ modulePow X M n) ≃+ A :=
  framedHomRingEquiv U (modulePow X M n) (modulePowFrame U e n) r
public def framedLaurentOverlap (s : Finset {j : ι // j ≠ i})
    (e : M.restrict U.ι ≅ structureSheaf U.toScheme)
    (r : Γ(X,U) ≃+* Localization.Away (chartProduct (R := R) i s)) :
    (schemeFreeOpen X U ⟶ M) →+ Laurent ι R d :=
  (overlapLaurent i d s).comp (framedHomRingEquiv U M e r).toAddMonoidHom
theorem framedLaurentOverlap_injective (s : Finset {j : ι // j ≠ i})
    (e : M.restrict U.ι ≅ structureSheaf U.toScheme)
    (r : Γ(X,U) ≃+* Localization.Away (chartProduct (R := R) i s)) :
    Function.Injective (framedLaurentOverlap U M i d s e r) :=
  (overlapLaurent_injective i d s).comp (framedHomRingEquiv U M e r).injective
theorem framedLaurentOverlap_regular (s : Finset {j : ι // j ≠ i})
    (e : M.restrict U.ι ≅ structureSheaf U.toScheme)
    (r : Γ(X,U) ≃+* Localization.Away (chartProduct (R := R) i s))
    (b : schemeFreeOpen X U ⟶ M) :
    RegularOn ({i} ∪ (Subtype.val '' (s : Set {j : ι // j ≠ i})))
      (framedLaurentOverlap U M i d s e r b) :=
  overlapLaurent_regular i d s _
theorem framedLaurentOverlap_surjective_regular (s : Finset {j : ι // j ≠ i})
    (e : M.restrict U.ι ≅ structureSheaf U.toScheme)
    (r : Γ(X,U) ≃+* Localization.Away (chartProduct (R := R) i s))
    (p : Laurent ι R d)
    (hp : RegularOn ({i} ∪ (Subtype.val '' (s : Set {j : ι // j ≠ i}))) p) :
    ∃ b : schemeFreeOpen X U ⟶ M,
      framedLaurentOverlap U M i d s e r b = p := by
  obtain ⟨a, ha⟩ := overlapLaurent_surjective_regular i d s p hp
  refine ⟨(framedHomRingEquiv U M e r).symm a, ?_⟩
  change overlapLaurent i d s ((framedHomRingEquiv U M e r)
    ((framedHomRingEquiv U M e r).symm a)) = p
  rw [AddEquiv.apply_symm_apply, ha]
end PiExponentSeshadri.ProjectiveChartSections
end
end OAI
end

section -- OAI.NumberTheory.PiExponent.Geometry.ProjectiveMonomialFinite
namespace OAI
namespace PiExponent.ProjectiveMonomialFinite
noncomputable section
open scoped Classical
open scoped BigOperators
open ProjectiveMonomialCech ProjectiveMonomialCechHigher
variable {ι K : Type*} [Fintype ι]
public def AllNegative {d : ℤ} (a : Monomial ι d) : Prop := ∀ i, a.val i < 0
theorem allNegative_coordinate_bounds {d : ℤ} {a : Monomial ι d}
    (ha : AllNegative a) (i : ι) : d ≤ a.val i ∧ a.val i ≤ 0 := by
  classical
  refine ⟨?_, le_of_lt (ha i)⟩
  calc
    d = ∑ j, a.val j := a.property.symm
    _ ≤ a.val i := by
      rw [← Finset.sum_sdiff (Finset.singleton_subset_iff.mpr (Finset.mem_univ i)), Finset.sum_singleton]
      exact add_le_of_nonpos_left (Finset.sum_nonpos fun j _ => le_of_lt (ha j))
public instance allNegative_finite (d : ℤ) : Finite {a : Monomial ι d // AllNegative a} := by
  let f : {a : Monomial ι d // AllNegative a} → (ι → Set.Icc d 0) :=
    fun a i => ⟨a.val.val i, allNegative_coordinate_bounds a.property i⟩
  exact Finite.of_injective f (by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun h i))
public instance allNonnegative_finite (d : ℤ) :
    Finite {a : Monomial ι d // ∀ i, 0 ≤ a.val i} := by
  classical
  have hb (a : Monomial ι d) (ha : ∀ i, 0 ≤ a.val i) (i : ι) :
      a.val i ∈ Set.Icc 0 d := by
    refine ⟨ha i, ?_⟩
    calc
      a.val i ≤ ∑ j, a.val j := Finset.single_le_sum (fun j _ => ha j) (by simp)
      _ = d := a.property
  let f : {a : Monomial ι d // ∀ i, 0 ≤ a.val i} → (ι → Set.Icc 0 d) :=
    fun a i => ⟨a.val.val i, hb a.val a.property i⟩
  exact Finite.of_injective f (by
    intro a b h
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun h i))
public instance monomial_subsingleton [Subsingleton ι] (d : ℤ) : Subsingleton (Monomial ι d) := by
  classical
  constructor
  intro a b
  apply Subtype.ext
  funext i
  have hi : (Finset.univ : Finset ι) = {i} := by
    ext j
    simp [Subsingleton.elim j i]
  have ha : a.val i = d := by simpa only [hi, Finset.sum_singleton] using a.property
  have hb : b.val i = d := by simpa only [hi, Finset.sum_singleton] using b.property
  exact ha.trans hb.symm
variable [AddCommGroup K]
public def filterCochain {d : ℤ} {q : ℕ} (p : Monomial ι d → Prop)
    (c : Cochain ι (Laurent ι K d) q) : Cochain ι (Laurent ι K d) q := by
  classical
  exact fun t => (c t).filter p
@[simp] theorem filterCochain_apply {d : ℤ} {q : ℕ} (p : Monomial ι d → Prop)
    (c : Cochain ι (Laurent ι K d) q) (t : Fin (q + 1) → ι)
    (a : Monomial ι d) : filterCochain p c t a = if p a then c t a else 0 := by
  classical
  rfl
theorem filterCochain_regular {d : ℤ} {q : ℕ} (p : Monomial ι d → Prop)
    (c : Cochain ι (Laurent ι K d) q) (hc : Regular c) :
    Regular (filterCochain p c) := by
  classical
  intro t a ha i hi
  have hn : c t a ≠ 0 := by
    intro hz
    simp [filterCochain_apply, hz] at ha
  exact hc t a hn i hi
theorem differential_filterCochain {d : ℤ} {q : ℕ}
    (p : Monomial ι d → Prop) (c : Cochain ι (Laurent ι K d) q) :
    differential (filterCochain p c) = filterCochain p (differential c) := by
  classical
  funext t
  ext a
  simp only [differential_apply, filterCochain_apply]
  by_cases h : p a
  · simp only [h, ite_true]
  · simp [differential, h]
theorem filterCochain_closed {d : ℤ} {q : ℕ} (p : Monomial ι d → Prop)
    (c : Cochain ι (Laurent ι K d) q) (hc : differential c = 0) :
    differential (filterCochain p c) = 0 := by
  rw [differential_filterCochain, hc]
  funext t
  ext a
  simp
theorem exact_of_obstruction_zero {d : ℤ} {q : ℕ}
    (c : Cochain ι (Laurent ι K d) (q + 1)) (hc : Regular c)
    (hclosed : differential c = 0)
    (hzero : ∀ t a, AllNegative a → c t a = 0) :
    ∃ b : Cochain ι (Laurent ι K d) q, Regular b ∧ differential b = c := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h =>
      refine ⟨fun t => isEmptyElim (t 0), ?_, ?_⟩
      · intro t
        exact isEmptyElim (t 0)
      · funext t
        exact isEmptyElim (t 0)
  | inr h =>
      let pivot : Monomial ι d → ι := fun a =>
        if ha : ∃ i, 0 ≤ a.val i then Classical.choose ha else Classical.choice h
      have hpivot (a : Monomial ι d) (ha : ¬ AllNegative a) : 0 ≤ a.val (pivot a) := by
        have hex : ∃ i, 0 ≤ a.val i := by
          simpa only [AllNegative, not_forall, not_lt] using ha
        simp only [pivot, dif_pos hex]
        exact Classical.choose_spec hex
      refine ⟨contraction pivot c, ?_, ?_⟩
      · intro t a ha k hk
        have hn : ¬ AllNegative a := by
          intro hb
          exact ha (hzero (Fin.cons (pivot a) t) a hb)
        obtain ⟨j, hj⟩ := hc (Fin.cons (pivot a) t) a ha k hk
        cases j using Fin.cases with
        | zero =>
            simp only [Fin.cons_zero] at hj
            rw [← hj] at hk
            exact False.elim ((not_lt_of_ge (hpivot a hn)) hk)
        | succ j => exact ⟨j, by simpa only [Fin.cons_succ] using hj⟩
      · have hid := contraction_identity pivot c
        rw [hclosed] at hid
        have hz : contraction pivot (0 : Cochain ι (Laurent ι K d) (q + 2)) = 0 := by
          funext t
          ext a
          rfl
        simpa only [hz, zero_add] using hid
theorem cocycle_eq_boundary_add_negative {d : ℤ} {q : ℕ}
    (c : Cochain ι (Laurent ι K d) (q + 1)) (hc : Regular c)
    (hclosed : differential c = 0) :
    ∃ b : Cochain ι (Laurent ι K d) q,
      Regular b ∧ c = differential b + filterCochain AllNegative c := by
  classical
  let good := filterCochain (fun a => ¬ AllNegative a) c
  have hgood : Regular good := filterCochain_regular _ c hc
  have hgoodclosed : differential good = 0 := filterCochain_closed _ c hclosed
  obtain ⟨b, hb, hdb⟩ := exact_of_obstruction_zero good hgood hgoodclosed (by
    intro t a ha
    simp [good, ha])
  refine ⟨b, hb, ?_⟩
  rw [hdb]
  funext t
  ext a
  simp only [Pi.add_apply, Finsupp.add_apply, good, filterCochain_apply]
  by_cases ha : AllNegative a <;> simp [ha]
end
end PiExponent.ProjectiveMonomialFinite
end OAI
end

section -- OAI.NumberTheory.PiExponent.Cohomology.ProjectiveMonomialCohomology
namespace OAI
namespace PiExponent.ProjectiveMonomialCohomology
noncomputable section
open scoped BigOperators
open ProjectiveMonomialCech ProjectiveMonomialCechHigher ProjectiveMonomialFinite
variable {ι K : Type*} [Fintype ι] [CommRing K]
public def differentialLinear (d : ℤ) (q : ℕ) :
    Cochain ι (Laurent ι K d) q →ₗ[K] Cochain ι (Laurent ι K d) (q + 1) where
  toFun := differential
  map_add' c e := by
    funext t
    simp only [differential, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' r c := by
    funext t
    simp only [differential, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact smul_comm _ _ _
public def regularCochains (d : ℤ) (q : ℕ) : Submodule K (Cochain ι (Laurent ι K d) q) where
  carrier := {c | Regular c}
  zero_mem' := by intro t a h; exact (h rfl).elim
  add_mem' {c e} hc he := by
    intro t a h i hi
    by_cases hca : c t a = 0
    · apply he t a _ i hi
      simpa only [Pi.add_apply, Finsupp.add_apply, hca, zero_add] using h
    · exact hc t a hca i hi
  smul_mem' r c hc := by
    intro t a h i hi
    apply hc t a _ i hi
    intro hz
    apply h
    simp [hz]
public def cycles (d : ℤ) (q : ℕ) : Submodule K (Cochain ι (Laurent ι K d) q) :=
  regularCochains d q ⊓ (differentialLinear d q).ker
theorem degreeZero_coeff_eq {d : ℤ} (c : cycles (ι := ι) (K := K) d 0) (i j : ι) :
    c.val (fun _ => i) = c.val (fun _ => j) := by
  have hc := congrFun c.property.2 ![i, j]
  change differential c.val ![i, j] = 0 at hc
  rw [differential, Fin.sum_univ_two] at hc
  have h0 : (![i, j] ∘ (0 : Fin 2).succAbove) = (fun _ : Fin 1 => j) := by
    funext k
    fin_cases k
    rfl
  have h1 : (![i, j] ∘ (1 : Fin 2).succAbove) = (fun _ : Fin 1 => i) := by
    funext k
    fin_cases k
    rfl
  have hh : c.val (fun _ => j) - c.val (fun _ => i) = 0 := by
    simpa only [h0, h1, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul,
      neg_one_zsmul, sub_eq_add_neg] using hc
  exact (sub_eq_zero.mp hh).symm
theorem degreeZero_nonnegative [Nontrivial ι] {d : ℤ}
    (c : cycles (ι := ι) (K := K) d 0) (t : Fin 1 → ι) (a : Monomial ι d)
    (ha : c.val t a ≠ 0) : ∀ i, 0 ≤ a.val i := by
  intro i
  by_contra hi
  have hin : a.val i < 0 := lt_of_not_ge hi
  obtain ⟨j, hj⟩ := exists_ne i
  have ht : t = (fun _ => t 0) := by
    funext k
    exact congrArg t (Fin.eq_zero k)
  have he : c.val t = c.val (fun _ => j) := by
    rw [ht]
    exact degreeZero_coeff_eq c (t 0) j
  rw [he] at ha
  obtain ⟨k, hk⟩ := c.property.1 (fun _ => j) a ha i hin
  exact hj hk
public def degreeZeroCoefficients (d : ℤ) (i : ι) :
    cycles (ι := ι) (K := K) d 0 →ₗ[K]
      ({a : Monomial ι d // ∀ j, 0 ≤ a.val j} → K) where
  toFun c a := c.val (fun _ => i) a.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem degreeZeroCoefficients_injective [Nontrivial ι] (d : ℤ) (i : ι) :
    Function.Injective (degreeZeroCoefficients (ι := ι) (K := K) d i) := by
  intro c e h
  apply Subtype.ext
  funext t
  ext a
  by_cases ha : ∀ j, 0 ≤ a.val j
  · have hc : c.val t = c.val (fun _ => i) := by
      have ht : t = (fun _ => t 0) := by
        funext k
        exact congrArg t (Fin.eq_zero k)
      rw [ht]
      exact degreeZero_coeff_eq c (t 0) i
    have he : e.val t = e.val (fun _ => i) := by
      have ht : t = (fun _ => t 0) := by
        funext k
        exact congrArg t (Fin.eq_zero k)
      rw [ht]
      exact degreeZero_coeff_eq e (t 0) i
    rw [hc, he]
    exact congrFun h ⟨a, ha⟩
  · have hc : c.val t a = 0 := by
      by_contra hh
      exact ha (degreeZero_nonnegative c t a hh)
    have he : e.val t a = 0 := by
      by_contra hh
      exact ha (degreeZero_nonnegative e t a hh)
    rw [hc, he]
public instance degreeZero_finite [IsNoetherianRing K] (d : ℤ) :
    Module.Finite K (cycles (ι := ι) (K := K) d 0) := by
  cases subsingleton_or_nontrivial ι with
  | inl h => infer_instance
  | inr h =>
      let i : ι := Classical.choice (inferInstance : Nonempty ι)
      exact Module.Finite.of_injective (degreeZeroCoefficients d i)
        (degreeZeroCoefficients_injective d i)
public def boundaryMap (d : ℤ) (q : ℕ) :
    regularCochains (ι := ι) (K := K) d q →ₗ[K] cycles (ι := ι) (K := K) d (q + 1) :=
  ((differentialLinear (ι := ι) (K := K) d q).comp (regularCochains d q).subtype).codRestrict
    (cycles d (q + 1)) (fun c =>
      ⟨differential_regular c.val c.property, differential_squared c.val⟩)
public def negativeCycles (d : ℤ) (q : ℕ) : Submodule K (cycles (ι := ι) (K := K) d (q + 1)) where
  carrier := {c | ∀ t a, ¬ AllNegative a → c.val t a = 0}
  zero_mem' := by
    intro t a ha
    rfl
  add_mem' {c e} hc he := by
    intro t a ha
    change c.val t a + e.val t a = 0
    rw [hc t a ha, he t a ha, zero_add]
  smul_mem' r c hc := by
    intro t a ha
    change r • (c.val t a) = 0
    rw [hc t a ha, smul_zero]
public def negativeCoefficients (d : ℤ) (q : ℕ) :
    negativeCycles (ι := ι) (K := K) d q →ₗ[K]
      ((Fin (q + 2) → ι) → ({a : Monomial ι d // AllNegative a} → K)) where
  toFun c t a := c.val.val t a.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem negativeCoefficients_injective (d : ℤ) (q : ℕ) :
    Function.Injective (negativeCoefficients (ι := ι) (K := K) d q) := by
  intro c e h
  apply Subtype.ext
  apply Subtype.ext
  funext t
  ext a
  by_cases ha : AllNegative a
  · exact congrFun (congrFun h t) ⟨a, ha⟩
  · rw [c.property t a ha, e.property t a ha]
public instance negativeCycles_finite [IsNoetherianRing K] (d : ℤ) (q : ℕ) :
    Module.Finite K (negativeCycles (ι := ι) (K := K) d q) :=
  Module.Finite.of_injective (negativeCoefficients d q) (negativeCoefficients_injective d q)
theorem exists_negative_representative (d : ℤ) (q : ℕ)
    (c : cycles (ι := ι) (K := K) d (q + 1)) :
    ∃ z : negativeCycles (ι := ι) (K := K) d q,
      ∃ b : regularCochains (ι := ι) (K := K) d q,
        c = boundaryMap d q b + z.val := by
  classical
  let z : cycles (ι := ι) (K := K) d (q + 1) :=
    ⟨filterCochain AllNegative c.val,
      filterCochain_regular _ c.val c.property.1,
      filterCochain_closed _ c.val c.property.2⟩
  have hz : z ∈ negativeCycles d q := by
    intro t a ha
    change filterCochain AllNegative c.val t a = 0
    simp [ha]
  obtain ⟨b, hb, heq⟩ := cocycle_eq_boundary_add_negative c.val c.property.1 c.property.2
  exact ⟨⟨z, hz⟩, ⟨b, hb⟩, Subtype.ext heq⟩
theorem finite_of_boundary_annihilating_surjective [IsNoetherianRing K] (d : ℤ) (q : ℕ)
    {V : Type*} [AddCommGroup V] [Module K V]
    (f : cycles (ι := ι) (K := K) d (q + 1) →ₗ[K] V)
    (hboundary : ∀ b, f (boundaryMap d q b) = 0)
    (hsurj : Function.Surjective f) : Module.Finite K V := by
  let g : negativeCycles (ι := ι) (K := K) d q →ₗ[K] V :=
    f.comp (negativeCycles d q).subtype
  apply Module.Finite.of_surjective g
  intro x
  obtain ⟨c, hc⟩ := hsurj x
  obtain ⟨z, b, heq⟩ := exists_negative_representative d q c
  refine ⟨z, ?_⟩
  change f z.val = x
  rw [← hc, heq, map_add, hboundary, zero_add]
end
end PiExponent.ProjectiveMonomialCohomology
end OAI
end

section -- OAI.NumberTheory.PiExponent.Cohomology.LaurentCechFinite
namespace OAI
namespace PiExponent.GeometrySupport.LaurentCechFinite
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
open ProjectiveTwistCech
variable {X : Scheme.{0}} {ι K : Type} [Fintype ι] [Field K]
  {U : ι → X.Opens} {M : X.Modules} {d : ℤ}
private abbrev schemeFreeOpen (V : X.Opens) : X.Modules :=
  PiExponentSeshadri.ModuleFlasque.freeOpen X.ringCatSheaf V
private local instance freeOpenHomAddCommGroup (V : X.Opens) (N : X.Modules) :
    AddCommGroup (PiExponentSeshadri.ModuleFlasque.freeOpen X.ringCatSheaf V ⟶ N) :=
  inferInstanceAs (AddCommGroup (schemeFreeOpen V ⟶ N))
local instance (V : X.Opens) (N : X.Modules) :
    Module Γ(X, ⊤) (PiExponentSeshadri.ModuleFlasque.freeOpen X.ringCatSheaf V ⟶ N) :=
  sheafHomModule X _ N
variable (ρ : K →+* Γ(X, ⊤)) (P : LaurentCechPresentation (K := K) U M d)
  (hlinear : ∀ q t (r : K) b,
    P.coefficient q t ((ρ r) • b) = r • P.coefficient q t b)
public def cochainMap (q : ℕ) :
    CechLinear.Cochain U ρ M q →ₗ[K] ProjectiveMonomialCohomology.regularCochains (ι := ι) (K := K) d q where
  toFun c := ⟨P.toLaurent c, fun t => P.regular q t (c t)⟩
  map_add' c e := by
    apply Subtype.ext
    funext t
    exact map_add (P.coefficient q t) (c t) (e t)
  map_smul' r c := by
    apply Subtype.ext
    funext t
    exact hlinear q t r (c t)
theorem cochainMap_injective (q : ℕ) :
    Function.Injective (cochainMap ρ P hlinear q) := by
  intro c e h
  funext t
  apply P.injective q t
  exact congrFun (congrArg Subtype.val h) t
theorem cochainMap_surjective (q : ℕ) :
    Function.Surjective (cochainMap ρ P hlinear q) := by
  intro c
  choose b hb using fun t => P.surjective q t (c.val t) (c.property t)
  exact ⟨b, Subtype.ext (funext hb)⟩
public def cochainEquiv (q : ℕ) :
    CechLinear.Cochain U ρ M q ≃ₗ[K] ProjectiveMonomialCohomology.regularCochains (ι := ι) (K := K) d q :=
  LinearEquiv.ofBijective (cochainMap ρ P hlinear q)
    ⟨cochainMap_injective ρ P hlinear q, cochainMap_surjective ρ P hlinear q⟩
public def cyclesMap (q : ℕ) :
    CechLinear.cycles U ρ M q →ₗ[K] ProjectiveMonomialCohomology.cycles (ι := ι) (K := K) d q where
  toFun c := ⟨P.toLaurent c.val, fun t => P.regular q t _, by
    change ProjectiveMonomialCechHigher.differential (P.toLaurent c.val) = 0
    have hc : CechLinear.differentialLinear U ρ M q c.val = 0 := c.property
    refine (P.toLaurent_differential c.val).symm.trans
      ((congrArg (fun c : CechLinear.Cochain U ρ M (q + 1) => P.toLaurent c) hc).trans ?_)
    funext t
    exact map_zero _⟩
  map_add' c e := by
    apply Subtype.ext
    funext t
    exact map_add (P.coefficient q t) (c.val t) (e.val t)
  map_smul' r c := by
    apply Subtype.ext
    funext t
    exact hlinear q t r (c.val t)
theorem cyclesMap_injective (q : ℕ) :
    Function.Injective (cyclesMap ρ P hlinear q) := by
  intro c e h
  apply Subtype.ext
  funext t
  apply P.injective q t
  exact congrFun (congrArg Subtype.val h) t
theorem cyclesMap_surjective (q : ℕ) :
    Function.Surjective (cyclesMap ρ P hlinear q) := by
  intro c
  choose b hb using fun t => P.surjective q t (c.val t) (c.property.1 t)
  have he : P.toLaurent b = c.val := funext hb
  have hc : CechLinear.differentialLinear U ρ M q b = 0 := by
    funext t
    apply P.injective (q + 1) t
    have h := P.toLaurent_differential b
    have hc : ProjectiveMonomialCechHigher.differential c.val = 0 := c.property.2
    rw [he, hc] at h
    exact (congrFun h t).trans (map_zero (P.coefficient (q + 1) t)).symm
  exact ⟨⟨b, hc⟩, Subtype.ext he⟩
public def cyclesEquiv (q : ℕ) :
    CechLinear.cycles U ρ M q ≃ₗ[K] ProjectiveMonomialCohomology.cycles (ι := ι) (K := K) d q :=
  LinearEquiv.ofBijective (cyclesMap ρ P hlinear q)
    ⟨cyclesMap_injective ρ P hlinear q, cyclesMap_surjective ρ P hlinear q⟩
theorem cyclesEquiv_boundary (q : ℕ) (c : CechLinear.Cochain U ρ M q) :
    cyclesEquiv ρ P hlinear (q + 1) (CechLinear.boundaryToCycles U ρ M q c) =
      ProjectiveMonomialCohomology.boundaryMap d q (cochainEquiv ρ P hlinear q c) := by
  apply Subtype.ext
  exact P.toLaurent_differential c
theorem cyclesEquiv_symm_boundary (q : ℕ) (b : ProjectiveMonomialCohomology.regularCochains (ι := ι) (K := K) d q) :
    (cyclesEquiv ρ P hlinear (q + 1)).symm (ProjectiveMonomialCohomology.boundaryMap d q b) =
      CechLinear.boundaryToCycles U ρ M q ((cochainEquiv ρ P hlinear q).symm b) := by
  apply (cyclesEquiv ρ P hlinear (q + 1)).injective
  rw [LinearEquiv.apply_symm_apply, cyclesEquiv_boundary, LinearEquiv.apply_symm_apply]
include P hlinear in
theorem degreeZero_finite : Module.Finite K (CechLinear.cycles U ρ M 0) := by
  let : Module.Finite K (ProjectiveMonomialCohomology.cycles (ι := ι) (K := K) d 0) :=
    ProjectiveMonomialCohomology.degreeZero_finite d
  exact Module.Finite.of_surjective (cyclesEquiv ρ P hlinear 0).symm.toLinearMap
    (cyclesEquiv ρ P hlinear 0).symm.surjective
include P hlinear in
theorem finite_of_comparison (q : ℕ) {V : Type*} [AddCommGroup V] [Module K V]
    (f : CechLinear.cycles U ρ M (q + 1) →ₗ[K] V)
    (hboundary : ∀ b, f (CechLinear.boundaryToCycles U ρ M q b) = 0)
    (hsurj : Function.Surjective f) : Module.Finite K V := by
  let g := f.comp (cyclesEquiv ρ P hlinear (q + 1)).symm.toLinearMap
  apply ProjectiveMonomialCohomology.finite_of_boundary_annihilating_surjective d q g
  · intro b
    change f ((cyclesEquiv ρ P hlinear (q + 1)).symm
      (ProjectiveMonomialCohomology.boundaryMap d q b)) = 0
    rw [cyclesEquiv_symm_boundary]
    exact hboundary _
  · exact hsurj.comp (cyclesEquiv ρ P hlinear (q + 1)).symm.surjective
end
end PiExponent.GeometrySupport.LaurentCechFinite
end OAI
end

section -- OAI.NumberTheory.PiExponent.Cohomology.LaurentExtFinite
namespace OAI
namespace PiExponent.GeometrySupport.ActualLaurentExtFinite
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry
variable {X : Scheme.{0}} {ι K : Type} [Fintype ι] [Field K]
variable {U : ι → X.Opens} {M : X.Modules} {d : ℤ}
variable (ρ : K →+* Γ(X,⊤)) (P : ProjectiveTwistCech.LaurentCechPresentation (K := K) U M d)
private abbrev schemeFreeOpen (V : X.Opens) : X.Modules :=
  PiExponentSeshadri.ModuleFlasque.freeOpen X.ringCatSheaf V
private local instance freeOpenHomAddCommGroup (V : X.Opens) (N : X.Modules) :
    AddCommGroup (PiExponentSeshadri.ModuleFlasque.freeOpen X.ringCatSheaf V ⟶ N) :=
  inferInstanceAs (AddCommGroup (schemeFreeOpen V ⟶ N))
local instance (V : X.Opens) (N : X.Modules) :
    Module Γ(X,⊤) (PiExponentSeshadri.ModuleFlasque.freeOpen X.ringCatSheaf V ⟶ N) :=
  sheafHomModule X _ N
variable (hlinear : ∀ q t (r : K) b,
  P.coefficient q t ((ρ r) • b) = r • P.coefficient q t b)
include P hlinear
theorem actualExt_zero_finite (hcover : ⊤ ≤ ⨆ i, U i) :
    Module.Finite K (CechExtFinite.ActualExt ρ (structureSheaf X) M 0) := by
  let := LaurentCechFinite.degreeZero_finite ρ P hlinear
  let F := CechExtFinite.zeroComparison U ρ M ⊤ (fun _ => le_top) hcover
  let e := CechExtFinite.sourceIso (X := X) ρ
    (A := schemeFreeOpen ⊤) (B := structureSheaf X)
    (PiExponentSeshadri.FreeOpenUnit.freeTopIso X.ringCatSheaf) M 0
  exact Module.Finite.of_surjective (e.toLinearMap.comp F)
    (e.surjective.comp (CechExtFinite.zeroComparison_surjective U ρ M ⊤
      (fun _ => le_top) hcover))
theorem actualExt_succ_finite [IsNoetherian X] [M.IsQuasicoherent]
    (hcover : ⊤ ≤ ⨆ i, U i)
    (haffine : ∀ (q : ℕ) (t : Fin (q+1) → ι),
      IsAffineOpen (CechHigher.intersection U t)) (q : ℕ) :
    Module.Finite K (CechExtFinite.ActualExt ρ (structureSheaf X) M (q+1)) := by
  obtain ⟨F, hF, hboundary⟩ :=
    CechExtFinite.affine_exists_comparison U ρ hcover M haffine q
  exact LaurentCechFinite.finite_of_comparison ρ P hlinear q F hboundary hF
theorem actualExt_finite [IsNoetherian X] [M.IsQuasicoherent]
    (hcover : ⊤ ≤ ⨆ i, U i)
    (haffine : ∀ (q : ℕ) (t : Fin (q+1) → ι),
      IsAffineOpen (CechHigher.intersection U t)) (q : ℕ) :
    Module.Finite K (CechExtFinite.ActualExt ρ (structureSheaf X) M q) := by
  cases q with
  | zero => exact actualExt_zero_finite ρ P hlinear hcover
  | succ q => exact actualExt_succ_finite ρ P hlinear hcover haffine q
theorem cohomology_finite [IsNoetherian X] [M.IsQuasicoherent]
    (hcover : ⊤ ≤ ⨆ i, U i)
    (haffine : ∀ (q : ℕ) (t : Fin (q+1) → ι),
      IsAffineOpen (CechHigher.intersection U t)) (q : ℕ) :
    letI := Module.compHom (cohomology M q) ρ
    Module.Finite K (cohomology M q) := by
  exact actualExt_finite ρ P hlinear hcover haffine q
end
end PiExponent.GeometrySupport.ActualLaurentExtFinite
end OAI
end

section -- OAI.NumberTheory.PiExponent.Geometry.ProjectiveRatioCocycle
namespace OAI
noncomputable section
namespace PiExponent.ProjectiveO1
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MvPolynomial
open HomogeneousLocalization PiExponentSeshadri.Projective
open PiExponentSeshadri.LineBundleGluing
variable {R σ : Type} [CommRing R]
private local instance {σ R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
public abbrev projectiveSpace (R σ : Type) [CommRing R] := Proj (PolyGrade R σ)
public abbrev coordinateOpen (i : σ) : (projectiveSpace R σ).Opens :=
  Proj.basicOpen (PolyGrade R σ) (X i)
public def coordinateRatio (i j : σ) (W : (projectiveSpace R σ).Opens)
    (hi : W ≤ coordinateOpen i) : Γ(projectiveSpace R σ, W) :=
  ⟨fun x => HomogeneousLocalization.mk
    ⟨1, ⟨X j, poly_X_mem j⟩, ⟨X i, poly_X_mem i⟩, hi x.2⟩,
   fun x => ⟨W, x.2, 𝟙 _, 1, ⟨X j, poly_X_mem j⟩, ⟨X i, poly_X_mem i⟩,
     (fun y => hi y.2), (fun _ => rfl)⟩⟩
theorem coordinateRatio_restrict (i j : σ) {V W : (projectiveSpace R σ).Opens}
    (h : V ≤ W) (hi : W ≤ coordinateOpen i) :
    (projectiveSpace R σ).presheaf.map (homOfLE h).op (coordinateRatio i j W hi) =
      coordinateRatio i j V (h.trans hi) := by
  apply Subtype.ext
  funext x
  rfl
theorem coordinateRatio_self (i : σ) (W : (projectiveSpace R σ).Opens)
    (hi : W ≤ coordinateOpen i) : coordinateRatio i i W hi = 1 := by
  apply Subtype.ext
  funext x
  let : x.1.asHomogeneousIdeal.toIdeal.IsPrime := x.1.isPrime
  apply HomogeneousLocalization.val_injective
  change (HomogeneousLocalization.mk ⟨1, ⟨X i, poly_X_mem i⟩, ⟨X i, poly_X_mem i⟩, hi x.2⟩).val = (1 : HomogeneousLocalization.AtPrime (PolyGrade R σ) x.1.asHomogeneousIdeal.toIdeal).val
  rw [HomogeneousLocalization.val_mk, HomogeneousLocalization.val_one]
  exact Localization.mk_self (⟨X i, hi x.2⟩ : x.1.asHomogeneousIdeal.toIdeal.primeCompl)
theorem coordinateRatio_mul (i j k : σ) (W : (projectiveSpace R σ).Opens)
    (hi : W ≤ coordinateOpen i) (hj : W ≤ coordinateOpen j) :
    coordinateRatio i j W hi * coordinateRatio j k W hj = coordinateRatio i k W hi := by
  apply Subtype.ext
  funext x
  let : x.1.asHomogeneousIdeal.toIdeal.IsPrime := x.1.isPrime
  apply HomogeneousLocalization.val_injective
  change ((HomogeneousLocalization.mk ⟨1, ⟨X j, poly_X_mem j⟩, ⟨X i, poly_X_mem i⟩, hi x.2⟩ :
      HomogeneousLocalization.AtPrime (PolyGrade R σ) x.1.asHomogeneousIdeal.toIdeal) *
    (HomogeneousLocalization.mk ⟨1, ⟨X k, poly_X_mem k⟩, ⟨X j, poly_X_mem j⟩, hj x.2⟩ :
      HomogeneousLocalization.AtPrime (PolyGrade R σ) x.1.asHomogeneousIdeal.toIdeal)).val =
    (HomogeneousLocalization.mk ⟨1, ⟨X k, poly_X_mem k⟩, ⟨X i, poly_X_mem i⟩, hi x.2⟩ :
      HomogeneousLocalization.AtPrime (PolyGrade R σ) x.1.asHomogeneousIdeal.toIdeal).val
  rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk, HomogeneousLocalization.val_mk]
  change Localization.mk (X j) (⟨X i, hi x.2⟩ : x.1.asHomogeneousIdeal.toIdeal.primeCompl) *
    Localization.mk (X k) (⟨X j, hj x.2⟩ : x.1.asHomogeneousIdeal.toIdeal.primeCompl) =
    Localization.mk (X k) (⟨X i, hi x.2⟩ : x.1.asHomogeneousIdeal.toIdeal.primeCompl)
  rw [Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul]
  ring
public def ratioUnit (i j : σ) (W : (projectiveSpace R σ).Opens)
    (hi : W ≤ coordinateOpen i) (hj : W ≤ coordinateOpen j) : Γ(projectiveSpace R σ, W)ˣ where
  val := coordinateRatio i j W hi
  inv := coordinateRatio j i W hj
  val_inv := (coordinateRatio_mul i j i W hi hj).trans (coordinateRatio_self i W hi)
  inv_val := (coordinateRatio_mul j i j W hj hi).trans (coordinateRatio_self j W hj)
public def coordinateCocycle : Cocycle (coordinateOpen (R := R) (σ := σ)) where
  transition := ratioUnit
  restriction := fun i j {_ _} h hi _ => coordinateRatio_restrict i j h hi
  identity i W hi := Units.ext (coordinateRatio_self i W hi)
  cocycle i j k W hi hj _ := Units.ext (coordinateRatio_mul i j k W hi hj)
public def lineBundle : PiExponentSeshadri.Geometry.LineBundle (projectiveSpace R σ) :=
  PiExponentSeshadri.LineBundleGluing.lineBundle coordinateCocycle
    (by rw [show (⨆ i : σ, coordinateOpen (R := R) i) = ⊤ from standardChart_cover])
end PiExponent.ProjectiveO1
end
end OAI
end

section -- OAI.NumberTheory.PiExponent.Geometry.SheafSectionGluing
namespace OAI
namespace PiExponent.SheafSectionGluing
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open PiExponent.GlobalSectionClearing
universe u
variable {X : Scheme.{u}} {P Q : X.Modules}
public def mapSection (f : P ⟶ Q) (U : X.Opens) :
    OpenSections P U →ₗ[Γ(X,⊤)] OpenSections Q U where
  toFun := f.app U
  map_add' := map_add _
  map_smul' r x := by
    exact f.app_smul (r := restrictScalar X U r) (x := x)
lemma mapSection_naturality (f : P ⟶ Q) {U V : X.Opens} (h : U ≤ V)
    (x : OpenSections P V) :
    mapSection f U (openRestriction P h x) = openRestriction Q h (mapSection f V x) :=
  CategoryTheory.congr_fun (f.mapPresheaf.naturality (homOfLE h).op) x
@[simp] lemma mapSection_comp {R : X.Modules} (f : P ⟶ Q) (g : Q ⟶ R)
    (U : X.Opens) (x : OpenSections P U) :
    mapSection (f ≫ g) U x = mapSection g U (mapSection f U x) := rfl
lemma mapSection_congr (f : P ⟶ Q) {U V : X.Opens} (h : U = V)
    (x : OpenSections P U) :
    openSectionsCongr Q h (mapSection f U x) = mapSection f V (openSectionsCongr P h x) := by
  subst V
  rfl
theorem glue_after_map (f : P ⟶ Q) {ι : Type*} (U : ι → X.Opens)
    (hcover : (⨆ i, U i) = ⊤) (y : ∀ i, OpenSections P (U i))
    (hy : ∀ i j,
      mapSection f (U i ⊓ U j) (openRestriction P inf_le_left (y i)) =
        mapSection f (U i ⊓ U j) (openRestriction P inf_le_right (y j))) :
    ∃ z : OpenSections Q ⊤,
      ∀ i, openRestriction Q (show U i ≤ ⊤ from le_top) z = mapSection f (U i) (y i) := by
  have h := TopCat.Sheaf.existsUnique_gluing' ⟨_, Q.isSheaf⟩ U ⊤
    (fun i => homOfLE (show U i ≤ ⊤ from le_top)) (by rw [hcover])
    (fun i => mapSection f (U i) (y i)) ?_
  · obtain ⟨z, hz, _⟩ := h
    exact ⟨z, hz⟩
  · intro i j
    change openRestriction Q (show U i ⊓ U j ≤ U i from inf_le_left) (mapSection f (U i) (y i)) =
      openRestriction Q (show U i ⊓ U j ≤ U j from inf_le_right) (mapSection f (U j) (y j))
    rw [← mapSection_naturality, ← mapSection_naturality]
    exact hy i j
theorem restriction_of_glued_map (f : P ⟶ Q) {ι : Type*} (U : ι → X.Opens)
    (hcover : (⨆ i, U i) = ⊤) (D : X.Opens) (x : OpenSections P D)
    (y : ∀ i, OpenSections P (U i))
    (hy : ∀ i, openRestriction P (show U i ⊓ D ≤ U i from inf_le_left) (y i) =
      openRestriction P inf_le_right x)
    (z : OpenSections Q ⊤)
    (hz : ∀ i, openRestriction Q (show U i ≤ ⊤ from le_top) z = mapSection f (U i) (y i)) :
    openRestriction Q (show D ≤ ⊤ from le_top) z = mapSection f D x := by
  apply TopCat.Sheaf.eq_of_locally_eq' ⟨_, Q.isSheaf⟩ (fun i => U i ⊓ D) D
    (fun i => homOfLE inf_le_right) (by rw [← iSup_inf_eq, hcover, top_inf_eq])
  intro i
  change openRestriction Q inf_le_right (openRestriction Q (show D ≤ ⊤ from le_top) z) =
    openRestriction Q inf_le_right (mapSection f D x)
  rw [openRestriction_comp_apply,
    ← openRestriction_comp_apply Q (show U i ⊓ D ≤ U i from inf_le_left) le_top z,
    hz i, ← mapSection_naturality, hy i, mapSection_naturality]
theorem overlap_difference_zero {ι : Type*} (U : ι → X.Opens) (D : X.Opens)
    (x : OpenSections P D) (y : ∀ i, OpenSections P (U i))
    (hy : ∀ i, openRestriction P (show U i ⊓ D ≤ U i from inf_le_left) (y i) =
      openRestriction P inf_le_right x) (i j : ι) :
    openRestriction P (show (U i ⊓ U j) ⊓ D ≤ U i ⊓ U j from inf_le_left)
      (openRestriction P inf_le_left (y i) - openRestriction P inf_le_right (y j)) = 0 := by
  rw [map_sub, openRestriction_comp_apply, openRestriction_comp_apply]
  have hi := congrArg (openRestriction P
    (show (U i ⊓ U j) ⊓ D ≤ U i ⊓ D from inf_le_inf inf_le_left le_rfl)) (hy i)
  have hj := congrArg (openRestriction P
    (show (U i ⊓ U j) ⊓ D ≤ U j ⊓ D from inf_le_inf inf_le_right le_rfl)) (hy j)
  simp only [openRestriction_comp_apply] at hi hj
  rw [hi, hj, sub_self]
end
end PiExponent.SheafSectionGluing
end OAI
end

section -- OAI.NumberTheory.PiExponent.Geometry.SheafificationUnitIso
namespace OAI
namespace PiExponentSeshadri.Geometry
noncomputable section
open AlgebraicGeometry CategoryTheory
variable {X : Scheme}
theorem sheafification_unit_isIso (M : X.Modules) :
    IsIso ((PiExponentSeshadri.TensorPure.adj X).unit.app M.val) := by
  exact (PiExponentSeshadri.TensorPure.adj X).isIso_unit_app_of_iso (Iso.refl M.val)
theorem sheafification_unit_isIso_of_iso (P : PresheafOfModules X.ringCatSheaf.obj)
    (M : X.Modules) (e : P ≅ M.val) :
    IsIso ((PiExponentSeshadri.TensorPure.adj X).unit.app P) :=
  (PiExponentSeshadri.TensorPure.adj X).isIso_unit_app_of_iso e
end
end PiExponentSeshadri.Geometry
end OAI
end

section -- OAI.NumberTheory.PiExponent.Approximation.ModuleLinePowerLaws
namespace OAI
namespace PiExponentSeshadri.Geometry
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace MonoidalCategory
open PiExponentSeshadri.TensorPure
variable {X : Scheme}
public def lineTensorPresheafRestrictFrame (L : LineBundle X) (N : X.Modules)
    (U : X.Opens) (e : L.sheaf.restrict U.ι ≅ structureSheaf U.toScheme) :
    (modulePresheafRestrict U.ι).obj
      (OAI.pmcrTensorObj (R := X.presheaf) L.sheaf.val N.val) ≅
        (N.restrict U.ι).val := by
  let : MonoidalCategory (PresheafOfModules U.toScheme.ringCatSheaf.obj) :=
    PresheafOfModules.monoidalCategory (R := U.toScheme.presheaf)
  let ep : (modulePresheafRestrict U.ι).obj L.sheaf.val ≅
      𝟙_ (PresheafOfModules U.toScheme.ringCatSheaf.obj) :=
    (SheafOfModules.forget _).mapIso e
  exact modulePresheafTensorRestrict U L.sheaf.val N.val ≪≫
    tensorIso ep (Iso.refl _) ≪≫ λ_ _
lemma lineTensorPresheaf_unit_restrict_isIso (L : LineBundle X) (N : X.Modules)
    (U : X.Opens) (e : L.sheaf.restrict U.ι ≅ structureSheaf U.toScheme) :
    IsIso ((modulePresheafRestrict U.ι).map
      ((adj X).unit.app
        (OAI.pmcrTensorObj (R := X.presheaf) L.sheaf.val N.val))) := by
  let P := OAI.pmcrTensorObj (R := X.presheaf) L.sheaf.val N.val
  let R : PresheafOfModules X.ringCatSheaf.obj ⥤
      PresheafOfModules U.toScheme.ringCatSheaf.obj := modulePresheafRestrict U.ι
  have hη : IsIso ((adj U.toScheme).unit.app (R.obj P)) :=
    sheafification_unit_isIso_of_iso (R.obj P) (N.restrict U.ι)
      (lineTensorPresheafRestrictFrame L N U e)
  have hh : IsIso (R.map ((adj X).unit.app P) ≫
      ((moduleSheafificationRestrict U.ι).hom.app P).val) := by
    erw [sheafify_restrict_unit]
    exact hη
  let V : U.toScheme.Modules ⥤ PresheafOfModules U.toScheme.ringCatSheaf.obj :=
    SheafOfModules.forget U.toScheme.ringCatSheaf
  let hv : IsIso (C := PresheafOfModules U.toScheme.ringCatSheaf.obj)
      (((moduleSheafificationRestrict U.ι).hom.app P).val) :=
    (V.mapIso ((moduleSheafificationRestrict U.ι).app P)).isIso_hom
  exact (@isIso_comp_right_iff (PresheafOfModules U.toScheme.ringCatSheaf.obj)
    _ _ _ _ _ _ hv).mp hh
lemma sheafification_tensor_left_line_unit_isIso (M : X.Modules) (L : LineBundle X)
    (N : X.Modules) :
    IsIso ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
      (OAI.pmcrTensorHom (R := X.presheaf) (𝟙 M.val)
        ((adj X).unit.app
          (OAI.pmcrTensorObj (R := X.presheaf) L.sheaf.val N.val)))) := by
  let P := OAI.pmcrTensorObj (R := X.presheaf) L.sheaf.val N.val
  let F : PresheafOfModules X.ringCatSheaf.obj ⥤ X.Modules :=
    PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  let η := (adj X).unit.app P
  let Q := (F ⋙ SheafOfModules.forget X.ringCatSheaf ⋙
    PresheafOfModules.restrictScalars (𝟙 X.ringCatSheaf.obj)).obj P
  let g := OAI.pmcrTensorHom (R := X.presheaf) (𝟙 M.val) η
  apply PiExponent.NumericalAmpleness.isIso_of_locally_isIso
  intro x
  obtain ⟨U,hx,⟨e⟩⟩ := L.locallyRankOne x
  refine ⟨U,hx,?_⟩
  let R : PresheafOfModules X.ringCatSheaf.obj ⥤
      PresheafOfModules U.toScheme.ringCatSheaf.obj := modulePresheafRestrict U.ι
  let S : PresheafOfModules U.toScheme.ringCatSheaf.obj ⥤ U.toScheme.Modules :=
    PresheafOfModules.sheafification (𝟙 U.toScheme.ringCatSheaf.obj)
  let : MonoidalCategory (PresheafOfModules U.toScheme.ringCatSheaf.obj) :=
    PresheafOfModules.monoidalCategory (R := U.toScheme.presheaf)
  have : IsIso (R.map η) := lineTensorPresheaf_unit_restrict_isIso L N U e
  apply (NatIso.isIso_map_iff (moduleSheafificationRestrict U.ι) g).mpr
  change IsIso (S.map (R.map g))
  have heq := modulePresheafTensorRestrict_natural U (𝟙 M.val) η
  let : IsIso (S.map (modulePresheafTensorRestrict U M.val P).hom) :=
    (S.mapIso (modulePresheafTensorRestrict U M.val P)).isIso_hom
  let : IsIso (S.map (modulePresheafTensorRestrict U M.val Q).hom) :=
    (S.mapIso (modulePresheafTensorRestrict U M.val Q)).isIso_hom
  have hcomp : IsIso (S.map (R.map g ≫
      (modulePresheafTensorRestrict U M.val Q).hom)) := by
    erw [heq, S.map_comp]
    have ht : IsIso (S.map
      (OAI.pmcrTensorHom (R := U.toScheme.presheaf)
        (R.map (𝟙 M.val)) (R.map η))) := by
      rw [R.map_id]
      change IsIso (S.map ((𝟙 (R.obj M.val)) ⊗ₘ (R.map η)))
      infer_instance
    exact (inferInstance : IsIso (C := U.toScheme.Modules)
      (S.map (modulePresheafTensorRestrict U M.val P).hom ≫ S.map
        (OAI.pmcrTensorHom (R := U.toScheme.presheaf)
          (R.map (𝟙 M.val)) (R.map η))))
  erw [S.map_comp] at hcomp
  exact (isIso_comp_right_iff (C := U.toScheme.Modules) _ _).mp hcomp
public def sheafificationTensorLeftLinePair (M : X.Modules) (L N : LineBundle X) :
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
      (OAI.pmcrTensorObj (R := X.presheaf) M.val
        (OAI.pmcrTensorObj (R := X.presheaf) L.sheaf.val N.sheaf.val)) ≅
    moduleTensor X M (moduleTensor X L.sheaf N.sheaf) := by
  let P := OAI.pmcrTensorObj (R := X.presheaf) L.sheaf.val N.sheaf.val
  let F := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  let η := (adj X).unit.app P
  let ht : IsIso (F.map (OAI.pmcrTensorHom
      (R := X.presheaf) (𝟙 M.val) η)) := sheafification_tensor_left_line_unit_isIso M L N.sheaf
  exact @asIso _ _ _ _ (F.map (OAI.pmcrTensorHom (R := X.presheaf)
    (𝟙 M.val) η)) ht
public def moduleLineTensorAssoc (M : X.Modules) (L N : LineBundle X) :
    moduleTensor X (moduleTensor X M L.sheaf) N.sheaf ≅
      moduleTensor X M (moduleTensor X L.sheaf N.sheaf) := by
  let : MonoidalCategory (PresheafOfModules X.ringCatSheaf.obj) :=
    PresheafOfModules.monoidalCategory (R := X.presheaf)
  exact (sheafificationTensorRight (M.val ⊗ L.sheaf.val) N).symm ≪≫
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso
      (α_ M.val L.sheaf.val N.sheaf.val) ≪≫
    sheafificationTensorLeftLinePair M L N
public def moduleTwistPowerIso (L : LineBundle X) (M : X.Modules) : ∀ n : ℕ,
    (moduleTwistFunctor L n).obj M ≅ moduleTensor X M (modulePow X L.sheaf n)
  | 0 => (moduleTensorRightUnit M).symm
  | n+1 => moduleTensorIso (moduleTwistPowerIso L M n) (Iso.refl L.sheaf) ≪≫
      moduleLineTensorAssoc M (L.pow n) L ≪≫
      moduleTensorIso (Iso.refl M) (moduleTensorComm (modulePow X L.sheaf n) L.sheaf)
public def moduleTwistPowerMulIso (L : LineBundle X) (M : X.Modules) (d n : ℕ) :
    (moduleTwistFunctor (L.pow d) n).obj M ≅ (moduleTwistFunctor L (d*n)).obj M :=
  moduleTwistPowerIso (L.pow d) M n ≪≫
    moduleTensorIso (Iso.refl M) (linePowerMul L d n) ≪≫
      (moduleTwistPowerIso L M (d*n)).symm
end
end PiExponentSeshadri.Geometry
end OAI
end

section -- OAI.NumberTheory.PiExponent.Geometry.WeightedCurveDegree
namespace OAI
open scoped BigOperators
namespace PiExponent.WeightedCurveDegree
public noncomputable def integerOrder {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (x : Kˣ) : ℤ :=
  (v (x : K)).untop ((AddValuation.top_iff v).not.mpr x.ne_zero)
@[simp] theorem coe_integerOrder {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (x : Kˣ) :
    (integerOrder v x : WithTop ℤ) = v (x : K) := WithTop.coe_untop _ _
@[simp] theorem integerOrder_one {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) : integerOrder v 1 = 0 := by
  apply WithTop.coe_injective
  simp
@[simp] theorem integerOrder_mul {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (x y : Kˣ) :
    integerOrder v (x * y) = integerOrder v x + integerOrder v y := by
  apply WithTop.coe_injective
  simp
@[simp] theorem integerOrder_pow {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (x : Kˣ) (n : ℕ) :
    integerOrder v (x ^ n) = n * integerOrder v x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, integerOrder_mul, ih]; push_cast; ring
@[simp] theorem integerOrder_prod {K ι : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (s : Finset ι) (x : ι → Kˣ) :
    integerOrder v (∏ i ∈ s, x i) = ∑ i ∈ s, integerOrder v (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih]
theorem integerOrder_monomial {K ι : Type*} [Field K] [Fintype ι]
    (v : AddValuation K (WithTop ℤ)) (x : ι → Kˣ) (a : ι → ℕ) :
    integerOrder v (∏ i, x i ^ a i) = ∑ i, (a i : ℤ) * integerOrder v (x i) := by
  simp
public noncomputable def weightedPole {ι : Type*} [Fintype ι]
    (w z : ι → ℚ) : ℚ :=
  (Finset.univ : Finset (Option ι)).sup' Finset.univ_nonempty
    (fun i => i.elim 0 (fun j => -z j / w j))
theorem weightedPole_nonneg {ι : Type*} [Fintype ι] (w z : ι → ℚ) :
    0 ≤ weightedPole w z := by
  exact Finset.le_sup' (fun i : Option ι => i.elim 0 (fun j => -z j / w j))
    (Finset.mem_univ (none : Option ι))
theorem div_le_weightedPole {ι : Type*} [Fintype ι] (w z : ι → ℚ) (i : ι) :
    -z i / w i ≤ weightedPole w z := by
  exact Finset.le_sup' (fun o : Option ι => o.elim 0 (fun j => -z j / w j))
    (Finset.mem_univ (some i))
theorem monomial_pole_le {ι : Type*} [Fintype ι]
    (w z : ι → ℚ) (hw : ∀ i, 0 < w i) (a : ι → ℕ) {R : ℚ}
    (ha : (∑ i, w i * (a i : ℚ)) ≤ R) :
    -(∑ i, (a i : ℚ) * z i) ≤ R * weightedPole w z := by
  have hcoord (i : ι) : -z i ≤ w i * weightedPole w z := by
    have h := (div_le_iff₀ (hw i)).mp (div_le_weightedPole w z i)
    simpa [mul_comm] using h
  calc
    _ = ∑ i, (a i : ℚ) * (-z i) := by simp [Finset.sum_neg_distrib]
    _ ≤ ∑ i, (a i : ℚ) * (w i * weightedPole w z) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (hcoord i) (Nat.cast_nonneg _)
    _ = (∑ i, w i * (a i : ℚ)) * weightedPole w z := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ R * weightedPole w z :=
      mul_le_mul_of_nonneg_right ha (weightedPole_nonneg w z)
theorem monomial_max_pole_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w z : ι → ℚ) (hw : ∀ i, 0 < w i) {R : ℚ} (_hR : 0 < R)
    (powers : ι → ℕ) (hpowers : ∀ i, w i * (powers i : ℚ) = R)
    (monomials : Finset (ι → ℕ)) (hzero : 0 ∈ monomials)
    (hpure : ∀ i, Pi.single i (powers i) ∈ monomials)
    (hbudget : ∀ a ∈ monomials, (∑ i, w i * (a i : ℚ)) ≤ R) :
    monomials.sup' ⟨0, hzero⟩ (fun a => -(∑ i, (a i : ℚ) * z i)) =
      R * weightedPole w z := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro a ha
    exact monomial_pole_le w z hw a (hbudget a ha)
  · obtain ⟨o, _, ho⟩ := Finset.exists_mem_eq_sup'
      (s := (Finset.univ : Finset (Option ι))) Finset.univ_nonempty
      (fun i => i.elim 0 (fun j => -z j / w j))
    change weightedPole w z = _ at ho
    rw [ho]
    cases o with
    | none =>
      simpa using Finset.le_sup' (fun a => -(∑ i, (a i : ℚ) * z i)) hzero
    | some i =>
      have hp := Finset.le_sup' (fun a => -(∑ j, (a j : ℚ) * z j)) (hpure i)
      have hs : (∑ j, (((Pi.single i (powers i) : ι → ℕ) j) : ℚ) * z j) = (powers i : ℚ) * z i := by
        simp [Pi.single_apply]
      rw [hs] at hp
      change R * (-z i / w i) ≤ _
      have he : R * (-z i / w i) = -(powers i : ℚ) * z i := by
        rw [← hpowers i]
        field_simp [ne_of_gt (hw i)]
      rw [he]
      simpa using hp
theorem valuation_monomial_max_pole_eq
    {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (v : AddValuation K (WithTop ℤ)) (x : ι → Kˣ)
    (w : ι → ℚ) (hw : ∀ i, 0 < w i) {R : ℚ} (hR : 0 < R)
    (powers : ι → ℕ) (hpowers : ∀ i, w i * (powers i : ℚ) = R)
    (monomials : Finset (ι → ℕ)) (hzero : 0 ∈ monomials)
    (hpure : ∀ i, Pi.single i (powers i) ∈ monomials)
    (hbudget : ∀ a ∈ monomials, (∑ i, w i * (a i : ℚ)) ≤ R) :
    monomials.sup' ⟨0, hzero⟩
        (fun a => -(integerOrder v (∏ i, x i ^ a i) : ℚ)) =
      R * weightedPole w (fun i => (integerOrder v (x i) : ℚ)) := by
  simpa only [integerOrder_monomial, Int.cast_sum, Int.cast_mul, Int.cast_natCast] using
    monomial_max_pole_eq w (fun i => (integerOrder v (x i) : ℚ)) hw hR
      powers hpowers monomials hzero hpure hbudget
public noncomputable def monomialPoleCoefficient
    {K ι : Type*} [Field K] [Fintype ι]
    (v : AddValuation K (WithTop ℤ)) (x : ι → Kˣ)
    (monomials : Finset (ι → ℕ)) (hzero : 0 ∈ monomials) : ℤ :=
  monomials.sup' ⟨0, hzero⟩ (fun a => -integerOrder v (∏ i, x i ^ a i))
theorem monomialPoleCoefficient_nonneg
    {K ι : Type*} [Field K] [Fintype ι]
    (v : AddValuation K (WithTop ℤ)) (x : ι → Kˣ)
    (monomials : Finset (ι → ℕ)) (hzero : 0 ∈ monomials) :
    0 ≤ monomialPoleCoefficient v x monomials hzero := by
  have h := Finset.le_sup' (fun a => -integerOrder v (∏ i, x i ^ a i)) hzero
  simpa [monomialPoleCoefficient] using h
theorem monomialPoleCoefficient_eq
    {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (v : AddValuation K (WithTop ℤ)) (x : ι → Kˣ)
    (w : ι → ℚ) (hw : ∀ i, 0 < w i) {R : ℚ} (hR : 0 < R)
    (powers : ι → ℕ) (hpowers : ∀ i, w i * (powers i : ℚ) = R)
    (monomials : Finset (ι → ℕ)) (hzero : 0 ∈ monomials)
    (hpure : ∀ i, Pi.single i (powers i) ∈ monomials)
    (hbudget : ∀ a ∈ monomials, (∑ i, w i * (a i : ℚ)) ≤ R) :
    (monomialPoleCoefficient v x monomials hzero : ℚ) =
      R * weightedPole w (fun i => (integerOrder v (x i) : ℚ)) := by
  unfold monomialPoleCoefficient
  rw [Finset.apply_sup'_eq_sup'_comp ⟨0, hzero⟩ (fun n : ℤ => (n : ℚ))
    (by intro a b; exact_mod_cast (show max a b = max a b from rfl))]
  simpa only [Function.comp_def, Int.cast_neg] using
    valuation_monomial_max_pole_eq v x w hw hR powers hpowers monomials hzero hpure hbudget
theorem monomialPoleCoefficient_eq_zero
    {K ι : Type*} [Field K] [Fintype ι]
    (v : AddValuation K (WithTop ℤ)) (x : ι → Kˣ)
    (monomials : Finset (ι → ℕ)) (hzero : 0 ∈ monomials)
    (hx : ∀ i, integerOrder v (x i) = 0) :
    monomialPoleCoefficient v x monomials hzero = 0 := by
  unfold monomialPoleCoefficient
  simp only [integerOrder_prod, integerOrder_pow, hx, mul_zero, Finset.sum_const_zero, neg_zero]
  exact Finset.sup'_const _ _
public noncomputable def monomialPoleDivisor
    {K ι P : Type*} [Field K] [Fintype ι]
    (v : P → AddValuation K (WithTop ℤ)) (x : ι → Kˣ)
    (monomials : Finset (ι → ℕ)) (hzero : 0 ∈ monomials)
    (support : Finset P)
    (hsupport : ∀ p ∉ support, ∀ i, integerOrder (v p) (x i) = 0) : P →₀ ℤ :=
  Finsupp.onFinset support (fun p => monomialPoleCoefficient (v p) x monomials hzero)
    (by
      intro p hp
      by_contra hnot
      exact hp (monomialPoleCoefficient_eq_zero (v p) x monomials hzero (hsupport p hnot)))
@[simp] theorem monomialPoleDivisor_apply
    {K ι P : Type*} [Field K] [Fintype ι]
    (v : P → AddValuation K (WithTop ℤ)) (x : ι → Kˣ)
    (monomials : Finset (ι → ℕ)) (hzero : 0 ∈ monomials)
    (support : Finset P)
    (hsupport : ∀ p ∉ support, ∀ i, integerOrder (v p) (x i) = 0) (p : P) :
    monomialPoleDivisor v x monomials hzero support hsupport p =
      monomialPoleCoefficient (v p) x monomials hzero := by
  unfold monomialPoleDivisor
  exact Finsupp.onFinset_apply
theorem monomialPoleDivisor_effective
    {K ι P : Type*} [Field K] [Fintype ι]
    (v : P → AddValuation K (WithTop ℤ)) (x : ι → Kˣ)
    (monomials : Finset (ι → ℕ)) (hzero : 0 ∈ monomials)
    (support : Finset P)
    (hsupport : ∀ p ∉ support, ∀ i, integerOrder (v p) (x i) = 0) :
    0 ≤ monomialPoleDivisor v x monomials hzero support hsupport := by
  intro p
  exact monomialPoleCoefficient_nonneg (v p) x monomials hzero
theorem monomialPoleDivisor_degree_eq
    {K ι P : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (v : P → AddValuation K (WithTop ℤ)) (x : ι → Kˣ)
    (w : ι → ℚ) (hw : ∀ i, 0 < w i) {R : ℚ} (hR : 0 < R)
    (powers : ι → ℕ) (hpowers : ∀ i, w i * (powers i : ℚ) = R)
    (monomials : Finset (ι → ℕ)) (hzero : 0 ∈ monomials)
    (hpure : ∀ i, Pi.single i (powers i) ∈ monomials)
    (hbudget : ∀ a ∈ monomials, (∑ i, w i * (a i : ℚ)) ≤ R)
    (support : Finset P)
    (hsupport : ∀ p ∉ support, ∀ i, integerOrder (v p) (x i) = 0) :
    ((monomialPoleDivisor v x monomials hzero support hsupport).sum (fun _ n => n) : ℚ) =
      R * ∑ p ∈ support, weightedPole w (fun i => (integerOrder (v p) (x i) : ℚ)) := by
  unfold monomialPoleDivisor
  rw [Finsupp.sum_onFinset _ _ _ _ (by intro p _; rfl)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  exact monomialPoleCoefficient_eq (v p) x w hw hR powers hpowers monomials hzero hpure hbudget
@[simp] theorem integerOrder_inv {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (x : Kˣ) :
    integerOrder v x⁻¹ = -integerOrder v x := by
  apply WithTop.coe_injective
  simp
@[simp] theorem integerOrder_div {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (x y : Kˣ) :
    integerOrder v (x / y) = integerOrder v x - integerOrder v y := by
  simp [div_eq_mul_inv, sub_eq_add_neg]
theorem mem_valuationSubring_iff_order_nonneg {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℤ)) (x : Kˣ) :
    (x : K) ∈ v.toValuation.valuationSubring ↔ 0 ≤ integerOrder v x := by
  change (0 : WithTop ℤ) ≤ v (x : K) ↔ 0 ≤ integerOrder v x
  rw [← coe_integerOrder]
  exact WithTop.coe_le_coe
theorem exists_regular_monomial_chart
    {K ι : Type*} [Field K] [Fintype ι]
    (v : AddValuation K (WithTop ℤ)) (x : ι → Kˣ)
    (monomials : Finset (ι → ℕ)) (hzero : 0 ∈ monomials) :
    ∃ a ∈ monomials,
      integerOrder v (∏ i, x i ^ a i) = -monomialPoleCoefficient v x monomials hzero ∧
      (∀ b ∈ monomials,
        (((∏ i, x i ^ b i) / (∏ i, x i ^ a i) : Kˣ) : K) ∈
          v.toValuation.valuationSubring) ∧
      (((∏ i, x i ^ a i) / (∏ i, x i ^ a i) : Kˣ) : K) = 1 := by
  obtain ⟨a, ha, hmax⟩ := Finset.exists_mem_eq_sup' ⟨0, hzero⟩
    (fun a => -integerOrder v (∏ i, x i ^ a i))
  change monomialPoleCoefficient v x monomials hzero = _ at hmax
  refine ⟨a, ha, by linarith, ?_, ?_⟩
  · intro b hb
    apply (mem_valuationSubring_iff_order_nonneg v _).mpr
    rw [integerOrder_div]
    have h := Finset.le_sup' (fun a => -integerOrder v (∏ i, x i ^ a i)) hb
    change -integerOrder v (∏ i, x i ^ b i) ≤ monomialPoleCoefficient v x monomials hzero at h
    linarith
  · simp
end PiExponent.WeightedCurveDegree
end OAI
end

section -- OAI.NumberTheory.PiExponent.Jets.CompactJetIdeal
namespace OAI
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
namespace PiExponent.CompactJetIdeal
universe u
variable {U X S : Scheme.{u}}
public def extend (I : U.IdealSheafData) (j : U ⟶ X) : X.IdealSheafData := I.map j
theorem restrict_extend (I : U.IdealSheafData) (j : U ⟶ X)
    [IsOpenImmersion j] [QuasiCompact j] : (extend I j).comap j = I := by
  apply Scheme.IdealSheafData.ext
  funext W
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  have hsq : IsPullback I.subschemeι (𝟙 I.subscheme) j (I.subschemeι ≫ j) :=
    IsPullback.of_vert_isIso_mono ⟨by simp⟩
  have h := Scheme.ker_ideal_of_isPullback_of_isOpenImmersion
    (I.subschemeι ≫ j) I.subschemeι (𝟙 I.subscheme) j hsq W
  simpa only [Scheme.IdealSheafData.ker_subschemeι, extend, Scheme.IdealSheafData.map] using h.symm
theorem section_isClosedImmersion (π : X ⟶ S) [IsSeparated π]
    (p : S ⟶ X) (hp : p ≫ π = 𝟙 S) : IsClosedImmersion p := by
  have : IsClosedImmersion (p ≫ π) := by rw [hp]; infer_instance
  exact IsClosedImmersion.of_comp p π
theorem image_support_isClosed {J : Type*} [Finite J]
    (I : U.IdealSheafData) (j : U ⟶ X)
    (π : X ⟶ S) [IsSeparated π]
    (p : J → (S ⟶ U)) (hp : ∀ a, (p a ≫ j) ≫ π = 𝟙 S)
    (hsupport : (I.support : Set U) = ⋃ a, Set.range (p a)) :
    IsClosed (j '' (I.support : Set U)) := by
  have heq : j '' (I.support : Set U) = ⋃ a, Set.range (p a ≫ j) := by
    rw [hsupport, Set.image_iUnion]
    congr 1
    funext a
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  rw [heq]
  apply isClosed_iUnion_of_finite
  intro a
  have := section_isClosedImmersion π (p a ≫ j) (hp a)
  exact (p a ≫ j).isClosedEmbedding.isClosed_range
theorem support_extend {J : Type*} [Finite J]
    (I : U.IdealSheafData) (j : U ⟶ X) [QuasiCompact j]
    (π : X ⟶ S) [IsSeparated π]
    (p : J → (S ⟶ U)) (hp : ∀ a, (p a ≫ j) ≫ π = 𝟙 S)
    (hsupport : (I.support : Set U) = ⋃ a, Set.range (p a)) :
    ((extend I j).support : Set X) = j '' (I.support : Set U) := by
  change ((I.map j).support : Set X) = _
  rw [Scheme.IdealSheafData.support_map]
  exact (image_support_isClosed I j π p hp hsupport).closure_eq
theorem restrict_eq_top_of_disjoint (I : X.IdealSheafData)
    {V : Scheme.{u}} (f : V ⟶ X)
    (havoid : ∀ v, f v ∉ I.support) : I.comap f = ⊤ := by
  apply (Scheme.IdealSheafData.support_eq_bot_iff (I.comap f)).mp
  rw [Scheme.IdealSheafData.support_comap]
  ext v
  exact ⟨fun h => (havoid v h).elim, False.elim⟩
public abbrev affineBlowup {R : Type u} [CommRing R] (I : Ideal R) : Scheme.{u} :=
  PiExponentSeshadri.ReesGrading.affineBlowup I
end PiExponent.CompactJetIdeal
end
end OAI
end

section -- OAI.NumberTheory.PiExponent.Jets.DVRBranchExpansion
namespace OAI
noncomputable section
namespace PiExponent.DVRBranchExpansion
open PowerSeries
variable {C A : Type*} [Field C] [CommRing A] [Algebra C A]
variable (ρ : A →ₐ[C] C) (π : A) (hπ : π ≠ 0)
variable (hker : RingHom.ker ρ.toRingHom = Ideal.span {π})
include hker in
theorem residue_sub_dvd (a : A) : π ∣ a - algebraMap C A (ρ a) := by
  apply Ideal.mem_span_singleton.mp
  rw [← hker]
  change ρ (a - algebraMap C A (ρ a)) = 0
  simp
public def remainder (a : A) : A := Classical.choose (residue_sub_dvd ρ π hker a)
theorem mul_remainder (a : A) : π * remainder ρ π hker a = a - algebraMap C A (ρ a) :=
  (Classical.choose_spec (residue_sub_dvd ρ π hker a)).symm
variable [IsDomain A]
include hπ in
@[simp] theorem remainder_add (a b : A) :
    remainder ρ π hker (a+b) = remainder ρ π hker a + remainder ρ π hker b := by
  apply mul_left_cancel₀ hπ
  rw [mul_add, mul_remainder, mul_remainder, mul_remainder, map_add, map_add]
  ring
include hπ in
@[simp] theorem remainder_smul (c : C) (a : A) :
    remainder ρ π hker (c • a) = c • remainder ρ π hker a := by
  apply mul_left_cancel₀ hπ
  rw [Algebra.smul_def, mul_remainder, map_mul, AlgHom.commutes, map_mul]
  rw [Algebra.smul_def, mul_left_comm, mul_remainder]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring
include hπ in
@[simp] theorem remainder_algebraMap (c : C) :
    remainder ρ π hker (algebraMap C A c) = 0 := by
  apply mul_left_cancel₀ hπ
  rw [mul_zero, mul_remainder, AlgHom.commutes]
  simp
include hker in
omit [IsDomain A] in
theorem residue_uniformizer : ρ π = 0 := by
  change π ∈ RingHom.ker ρ.toRingHom
  rw [hker]
  exact Ideal.subset_span (by simp)
include hπ in
@[simp] theorem remainder_uniformizer_mul (a : A) :
    remainder ρ π hker (π*a) = a := by
  apply mul_left_cancel₀ hπ
  rw [mul_remainder, map_mul, residue_uniformizer ρ π hker, zero_mul, map_zero, sub_zero]
public def remainderLinear : A →ₗ[C] A where
  toFun := remainder ρ π hker
  map_add' := remainder_add ρ π hπ hker
  map_smul' := remainder_smul ρ π hπ hker
public def expansionCoeff (n : ℕ) (a : A) : C := ρ ((remainderLinear ρ π hπ hker ^ n) a)
@[simp] theorem expansionCoeff_zero (a : A) : expansionCoeff ρ π hπ hker 0 a = ρ a := rfl
@[simp] theorem expansionCoeff_succ (n : ℕ) (a : A) :
    expansionCoeff ρ π hπ hker (n+1) a =
      expansionCoeff ρ π hπ hker n (remainder ρ π hker a) := by
  simp only [expansionCoeff, pow_succ, Module.End.mul_apply]
  rfl
@[simp] theorem expansionCoeff_add (n : ℕ) (a b : A) :
    expansionCoeff ρ π hπ hker n (a+b) =
      expansionCoeff ρ π hπ hker n a + expansionCoeff ρ π hπ hker n b := by
  simp [expansionCoeff]
@[simp] theorem expansionCoeff_smul (n : ℕ) (c : C) (a : A) :
    expansionCoeff ρ π hπ hker n (c • a) = c * expansionCoeff ρ π hπ hker n a := by
  simp [expansionCoeff]
public def expansion (a : A) : PowerSeries C := PowerSeries.mk (fun n => expansionCoeff ρ π hπ hker n a)
@[simp] theorem coeff_expansion (a : A) (n : ℕ) :
    PowerSeries.coeff n (expansion ρ π hπ hker a) = expansionCoeff ρ π hπ hker n a :=
  PowerSeries.coeff_mk _ _
@[simp] theorem expansion_add (a b : A) :
    expansion ρ π hπ hker (a+b) = expansion ρ π hπ hker a + expansion ρ π hπ hker b := by
  ext n
  simp only [map_add, coeff_expansion, expansionCoeff_add]
@[simp] theorem expansion_smul (c : C) (a : A) :
    expansion ρ π hπ hker (c • a) = c • expansion ρ π hπ hker a := by
  ext n
  simp only [map_smul, coeff_expansion, expansionCoeff_smul, smul_eq_mul]
@[simp] theorem expansion_algebraMap (c : C) :
    expansion ρ π hπ hker (algebraMap C A c) = PowerSeries.C c := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_expansion, expansionCoeff_succ, remainder_algebraMap ρ π hπ hker]
    simp [expansionCoeff]
theorem expansion_rec (a : A) :
    expansion ρ π hπ hker a = PowerSeries.C (ρ a) +
      expansion ρ π hπ hker (remainder ρ π hker a) * PowerSeries.X := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp only [map_add, coeff_expansion, PowerSeries.coeff_succ_C,
      PowerSeries.coeff_succ_mul_X, expansionCoeff_succ, zero_add]
include hπ in
theorem remainder_mul (a b : A) :
    remainder ρ π hker (a*b) = remainder ρ π hker a * b +
      algebraMap C A (ρ a) * remainder ρ π hker b := by
  apply mul_left_cancel₀ hπ
  rw [mul_add, ← mul_assoc, mul_remainder, mul_left_comm π,
    mul_remainder, mul_remainder, map_mul, map_mul]
  ring
theorem expansion_mul (a b : A) :
    expansion ρ π hπ hker (a*b) = expansion ρ π hπ hker a * expansion ρ π hπ hker b := by
  apply PowerSeries.ext
  intro n
  induction n generalizing a b with
  | zero =>
    simp only [coeff_expansion, expansionCoeff_zero, map_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_expansion]
  | succ n ih =>
    calc
      PowerSeries.coeff (n+1) (expansion ρ π hπ hker (a*b)) =
          expansionCoeff ρ π hπ hker n (remainder ρ π hker (a*b)) := by
        rw [coeff_expansion, expansionCoeff_succ]
      _ = expansionCoeff ρ π hπ hker n (remainder ρ π hker a * b) +
          ρ a * expansionCoeff ρ π hπ hker n (remainder ρ π hker b) := by
        rw [remainder_mul ρ π hπ hker, ← Algebra.smul_def, expansionCoeff_add,
          expansionCoeff_smul]
      _ = PowerSeries.coeff n (expansion ρ π hπ hker (remainder ρ π hker a) *
          expansion ρ π hπ hker b) +
          ρ a * PowerSeries.coeff (n+1) (expansion ρ π hπ hker b) := by
        rw [← coeff_expansion, ih]
        rw [coeff_expansion, expansionCoeff_succ]
      _ = PowerSeries.coeff (n+1)
          ((expansion ρ π hπ hker (remainder ρ π hker a) * expansion ρ π hπ hker b) *
            PowerSeries.X + PowerSeries.C (ρ a) * expansion ρ π hπ hker b) := by
        simp only [map_add, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C_mul]
      _ = PowerSeries.coeff (n+1) (expansion ρ π hπ hker a * expansion ρ π hπ hker b) := by
        conv_rhs => rw [expansion_rec ρ π hπ hker a]
        congr 1
        ring
public def expansionHom : A →ₐ[C] PowerSeries C where
  toFun := expansion ρ π hπ hker
  map_zero' := by ext n; simp [expansionCoeff]
  map_one' := by simpa using expansion_algebraMap ρ π hπ hker (1 : C)
  map_add' := expansion_add ρ π hπ hker
  map_mul' := expansion_mul ρ π hπ hker
  commutes' := expansion_algebraMap ρ π hπ hker
@[simp] theorem constantCoeff_expansionHom (a : A) :
    PowerSeries.constantCoeff (expansionHom ρ π hπ hker a) = ρ a := by
  change PowerSeries.constantCoeff (expansion ρ π hπ hker a) = ρ a
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_expansion, expansionCoeff_zero]
theorem expansionHom_uniformizer : expansionHom ρ π hπ hker π = PowerSeries.X := by
  change expansion ρ π hπ hker π = PowerSeries.X
  rw [expansion_rec, residue_uniformizer ρ π hker, map_zero, zero_add]
  have hr : remainder ρ π hker π = 1 := by
    simpa using remainder_uniformizer_mul ρ π hπ hker (1 : A)
  rw [hr]
  have he : expansion ρ π hπ hker (1 : A) = 1 := by
    simpa using expansion_algebraMap ρ π hπ hker (1 : C)
  rw [he, one_mul]
end PiExponent.DVRBranchExpansion
end
end OAI
end

section -- OAI.NumberTheory.PiExponent.Jets.DerivativeIdeals
namespace OAI
noncomputable section
namespace PiExponent.DerivativeIdeals
variable {C R ι : Type*} [CommRing C] [CommRing R] [Algebra C R]
public def wordDerivative (D : ι → Derivation C R R) (word : List ι) (f : R) : R :=
  word.foldr (fun i g => D i g) f
@[simp] theorem wordDerivative_nil (D : ι → Derivation C R R) (f : R) :
    wordDerivative D [] f = f := rfl
@[simp] theorem wordDerivative_cons (D : ι → Derivation C R R) (i : ι)
    (word : List ι) (f : R) : wordDerivative D (i :: word) f = D i (wordDerivative D word f) := rfl
public def wordCost (cost : ι → ℝ) (word : List ι) : ℝ := (word.map cost).sum
@[simp] theorem wordCost_nil (cost : ι → ℝ) : wordCost cost [] = 0 := rfl
@[simp] theorem wordCost_cons (cost : ι → ℝ) (i : ι) (word : List ι) :
    wordCost cost (i :: word) = cost i + wordCost cost word := rfl
theorem wordCost_nonneg (cost : ι → ℝ) (hcost : ∀ i, 0 ≤ cost i) (word : List ι) :
    0 ≤ wordCost cost word := by
  induction word with
  | nil => exact le_refl 0
  | cons i word ih => exact add_nonneg (hcost i) ih
public def derivativeIdeal (D : ι → Derivation C R R) (cost : ι → ℝ) (bound : ℝ) (f : R) :
    Ideal R := Ideal.span {g | ∃ word, wordCost cost word ≤ bound ∧ wordDerivative D word f = g}
theorem word_mem_derivativeIdeal (D : ι → Derivation C R R) (cost : ι → ℝ)
    (bound : ℝ) (f : R) (word : List ι) (hw : wordCost cost word ≤ bound) :
    wordDerivative D word f ∈ derivativeIdeal D cost bound f :=
  Ideal.subset_span ⟨word, hw, rfl⟩
theorem derivativeIdeal_mono (D : ι → Derivation C R R) (cost : ι → ℝ)
    (f : R) {a b : ℝ} (hab : a ≤ b) :
    derivativeIdeal D cost a f ≤ derivativeIdeal D cost b f := by
  apply Ideal.span_mono
  rintro g ⟨word, hw, rfl⟩
  exact ⟨word, hw.trans hab, rfl⟩
theorem self_mem_derivativeIdeal (D : ι → Derivation C R R) (cost : ι → ℝ)
    (bound : ℝ) (f : R) (hb : 0 ≤ bound) : f ∈ derivativeIdeal D cost bound f :=
  word_mem_derivativeIdeal D cost bound f [] hb
public def derivativeCore (D : Derivation C R R) (I : Ideal R) : Ideal R where
  carrier := {f | f ∈ I ∧ D f ∈ I}
  zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]; exact ⟨I.zero_mem, I.zero_mem⟩
  add_mem' := by
    intro f g hf hg
    refine ⟨I.add_mem hf.1 hg.1, ?_⟩
    rw [map_add]
    exact I.add_mem hf.2 hg.2
  smul_mem' := by
    intro r f hf
    change r * f ∈ I ∧ D (r * f) ∈ I
    refine ⟨I.mul_mem_left r hf.1, ?_⟩
    rw [Derivation.leibniz]
    exact I.add_mem (I.mul_mem_left r hf.2) (by
      simpa only [smul_eq_mul, mul_comm] using I.mul_mem_left (D r) hf.1)
theorem derivation_mem_derivativeIdeal (D : ι → Derivation C R R) (cost : ι → ℝ)
    (hcost : ∀ i, 0 ≤ cost i) (bound : ℝ) (f g : R) (i : ι)
    (hg : g ∈ derivativeIdeal D cost bound f) :
    D i g ∈ derivativeIdeal D cost (bound + cost i) f := by
  let I := derivativeIdeal D cost (bound + cost i) f
  have hle : derivativeIdeal D cost bound f ≤ derivativeCore (D i) I := by
    apply Ideal.span_le.mpr
    rintro g ⟨word, hw, rfl⟩
    refine ⟨?_, ?_⟩
    · exact word_mem_derivativeIdeal D cost (bound + cost i) f word
        (hw.trans (le_add_of_nonneg_right (hcost i)))
    · exact word_mem_derivativeIdeal D cost (bound + cost i) f (i :: word)
        (by simpa only [wordCost_cons, add_comm] using add_le_add_left hw (cost i))
  exact (hle hg).2
theorem wordDerivative_mem_derivativeIdeal (D : ι → Derivation C R R) (cost : ι → ℝ)
    (hcost : ∀ i, 0 ≤ cost i) (bound : ℝ) (f g : R) (word : List ι)
    (hg : g ∈ derivativeIdeal D cost bound f) :
    wordDerivative D word g ∈ derivativeIdeal D cost (bound + wordCost cost word) f := by
  induction word with
  | nil => simpa only [wordDerivative_nil, wordCost_nil, add_zero] using hg
  | cons i word ih =>
    have h := derivation_mem_derivativeIdeal D cost hcost
      (bound + wordCost cost word) f (wordDerivative D word g) i ih
    simpa only [wordDerivative_cons, wordCost_cons, add_assoc,
      add_comm (wordCost cost word) (cost i)] using h
theorem derivative_vanishes_on_persistent_ideal (D : ι → Derivation C R R)
    (cost : ι → ℝ) (hcost : ∀ i, 0 ≤ cost i) (bound delta : ℝ) (f g : R)
    (Q : Ideal R) (hg : g ∈ derivativeIdeal D cost bound f)
    (hpersist : derivativeIdeal D cost (bound + delta) f ≤ Q)
    (word : List ι) (hw : wordCost cost word ≤ delta) :
    wordDerivative D word g ∈ Q := by
  apply hpersist
  have hb : bound + wordCost cost word ≤ bound + delta := by linarith
  exact derivativeIdeal_mono D cost f hb
    (wordDerivative_mem_derivativeIdeal D cost hcost bound f g word hg)
theorem derivativeIdeal_levels_monotone (D : ι → Derivation C R R) (cost : ι → ℝ)
    (delta : ℝ) (hdelta : 0 ≤ delta) (f : R) :
    Monotone (fun r : ℕ => derivativeIdeal D cost ((r : ℝ) * delta) f) := by
  intro a b hab
  exact derivativeIdeal_mono D cost f
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) hdelta)
theorem exists_persistent_derivative_component [IsDomain R]
    (D : ι → Derivation C R R) (cost : ι → ℝ) (hcost : ∀ i, 0 ≤ cost i)
    (delta : ℝ) (hdelta : 0 ≤ delta) (f : R) (hf : f ≠ 0)
    (d : ℕ) (P : Ideal R) (hP : P.IsPrime) (hheight : P.height ≤ d)
    (hvanish : ∀ word : List ι, wordCost cost word ≤ ((d : ℝ) + 2) * delta →
      wordDerivative D word f ∈ P) :
    ∃ r < d + 2, ∃ Q : Ideal R,
      Q ∈ (derivativeIdeal D cost ((r : ℝ) * delta) f).minimalPrimes ∧
      Q ∈ (derivativeIdeal D cost (((r : ℝ) + 1) * delta) f).minimalPrimes ∧
      Q ≤ P ∧ 1 ≤ Q.height ∧ Q.height ≤ d ∧
      ∀ g ∈ derivativeIdeal D cost ((r : ℝ) * delta) f,
        ∀ word : List ι, wordCost cost word ≤ delta → wordDerivative D word g ∈ Q := by
  let I : ℕ → Ideal R := fun r => derivativeIdeal D cost ((r : ℝ) * delta) f
  have hI : Monotone I := derivativeIdeal_levels_monotone D cost delta hdelta f
  have htop : I (d + 2) ≤ P := by
    apply Ideal.span_le.mpr
    rintro g ⟨word, hw, rfl⟩
    apply hvanish word
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hw
  have hinitial : f ∈ I 0 := by
    simpa only [I, Nat.cast_zero, zero_mul] using self_mem_derivativeIdeal D cost 0 f (le_refl 0)
  obtain ⟨r, hr, Q, hQr, hQnext, hQP, hQlo, hQhi⟩ :=
    PiExponent.PersistentComponents.exists_persistent_component_positive_height
      I hI d P hP htop hheight hf hinitial
  refine ⟨r, hr, Q, hQr, ?_, hQP, hQlo, hQhi, ?_⟩
  · simpa only [I, Nat.cast_add, Nat.cast_one] using hQnext
  · intro g hg word hw
    apply derivative_vanishes_on_persistent_ideal D cost hcost
      ((r : ℝ) * delta) delta f g Q hg
    · have hb : (r : ℝ) * delta + delta = ((r + 1 : ℕ) : ℝ) * delta := by
        push_cast
        ring
      rw [hb]
      exact hQnext.le
    · exact hw
end PiExponent.DerivativeIdeals
end
end OAI
end

section -- OAI.NumberTheory.PiExponent.Jets.FormalBranchOrder
namespace OAI
noncomputable section
namespace PiExponent.FormalBranchOrder
open MvPowerSeries
variable {σ τ R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
theorem scaled_weightedOrder_subst
    (w : σ → ℕ) (v : τ → ℕ) (A B : ℕ) (hB : 0 < B)
    (f : MvPowerSeries σ R) (a : σ → MvPowerSeries τ S)
    (ha : HasSubst a) (N : ℕ∞) (hf : N ≤ f.weightedOrder w)
    (hcontact : ∀ i, (A : ℕ∞) * w i ≤ (B : ℕ∞) * (a i).weightedOrder v) :
    (A : ℕ∞) * N ≤ (B : ℕ∞) * (f.subst a).weightedOrder v := by
  have hB0 : (B : ℕ∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hB)
  apply le_trans _ (mul_le_mul_right (le_weightedOrder_subst v ha f) (B : ℕ∞))
  rw [ENat.mul_iInf_of_ne hB0]
  apply le_iInf
  intro d
  rw [ENat.mul_iInf_of_ne hB0]
  apply le_iInf
  intro hd
  calc
    (A : ℕ∞) * N ≤ (A : ℕ∞) * (d.weight w : ℕ∞) :=
      mul_le_mul_right (hf.trans (weightedOrder_le w hd)) _
    _ ≤ (B : ℕ∞) * d.weight (weightedOrder v ∘ a) := by
      simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul,
        Nat.cast_sum, Nat.cast_mul, Nat.cast_id, Finset.mul_sum, Function.comp_apply]
      apply Finset.sum_le_sum
      intro i hi
      simpa only [mul_assoc, mul_left_comm] using
        mul_le_mul_right (hcontact i) (d i : ℕ∞)
theorem scaled_order_subst
    (w : σ → ℕ) (A B : ℕ) (hB : 0 < B)
    (f : MvPowerSeries σ R) (a : σ → MvPowerSeries τ S)
    (ha : HasSubst a) (N : ℕ∞) (hf : N ≤ f.weightedOrder w)
    (hcontact : ∀ i, (A : ℕ∞) * w i ≤ (B : ℕ∞) * (a i).order) :
    (A : ℕ∞) * N ≤ (B : ℕ∞) * (f.subst a).order :=
  scaled_weightedOrder_subst w (fun _ => 1) A B hB f a ha N hf hcontact
theorem scaled_order_subst_of_jet_vanishing
    (w : σ → ℕ) (A B : ℕ) (hB : 0 < B)
    (f : MvPowerSeries σ R) (a : σ → MvPowerSeries τ S)
    (ha : HasSubst a) (N : ℕ∞)
    (hjet : ∀ d : σ →₀ ℕ, (d.weight w : ℕ∞) < N → coeff d f = 0)
    (hcontact : ∀ i, (A : ℕ∞) * w i ≤ (B : ℕ∞) * (a i).order) :
    (A : ℕ∞) * N ≤ (B : ℕ∞) * (f.subst a).order :=
  scaled_order_subst w A B hB f a ha N (le_weightedOrder w hjet) hcontact
theorem order_add_high_tail (f t : MvPowerSeries τ S) (ht : f.order < t.order) :
    (f + t).order = f.order := by
  rw [order_add_of_order_ne ht.ne, inf_eq_left.mpr ht.le]
theorem scaled_order_add_lower_bound (A B : ℕ) (n : ℕ)
    (f t : MvPowerSeries τ S)
    (hf : (A : ℕ∞) * n ≤ (B : ℕ∞) * f.order)
    (ht : (A : ℕ∞) * n ≤ (B : ℕ∞) * t.order) :
    (A : ℕ∞) * n ≤ (B : ℕ∞) * (f + t).order := by
  calc
    (A : ℕ∞) * n ≤ min ((B : ℕ∞) * f.order) ((B : ℕ∞) * t.order) :=
      le_min hf ht
    _ = (B : ℕ∞) * min f.order t.order := (mul_min _ _ _).symm
    _ ≤ (B : ℕ∞) * (f + t).order := mul_le_mul_right min_order_le_add _
theorem scaled_powerSeries_order_subst
    (w : σ → ℕ) (A B : ℕ) (hB : 0 < B)
    (f : MvPowerSeries σ R) (a : σ → PowerSeries S)
    (ha : HasSubst a) (N : ℕ∞) (hf : N ≤ f.weightedOrder w)
    (hcontact : ∀ i, (A : ℕ∞) * w i ≤ (B : ℕ∞) * (a i).order) :
    (A : ℕ∞) * N ≤ (B : ℕ∞) * PowerSeries.order (f.subst a) := by
  simp only [PowerSeries.order_eq_order] at hcontact ⊢
  exact scaled_order_subst w A B hB f a ha N hf hcontact
theorem scaled_order_subst_add_tail
    (w : σ → ℕ) (A B : ℕ) (hB : 0 < B)
    (f : MvPowerSeries σ R) (a t : σ → MvPowerSeries τ S)
    (hat : HasSubst (fun i => a i + t i)) (N : ℕ∞)
    (hf : N ≤ f.weightedOrder w)
    (ha : ∀ i, (A : ℕ∞) * w i ≤ (B : ℕ∞) * (a i).order)
    (ht : ∀ i, (A : ℕ∞) * w i ≤ (B : ℕ∞) * (t i).order) :
    (A : ℕ∞) * N ≤ (B : ℕ∞) * (f.subst (fun i => a i + t i)).order := by
  apply scaled_order_subst w A B hB f _ hat N hf
  intro i
  exact scaled_order_add_lower_bound A B (w i) (a i) (t i) (ha i) (ht i)
theorem minimum_order_add_high_tail [Nonempty σ]
    (a t : σ → MvPowerSeries τ S)
    (ht : ∀ i, (⨅ j, (a j).order) < (t i).order) :
    (⨅ i, (a i + t i).order) = ⨅ i, (a i).order := by
  obtain ⟨i, hi⟩ := ENat.exists_eq_iInf (fun i => (a i).order)
  apply le_antisymm
  · calc
      (⨅ j, (a j + t j).order) ≤ (a i + t i).order := iInf_le _ i
      _ = (a i).order := order_add_high_tail _ _ (hi ▸ ht i)
      _ = ⨅ j, (a j).order := hi
  · apply le_iInf
    intro j
    exact (le_min (iInf_le _ j) (ht j).le).trans min_order_le_add
theorem minimum_scaled_order_add_high_tail [Nonempty σ]
    (c : σ → ℕ) (hc : ∀ i, 0 < c i) (a t : σ → MvPowerSeries τ S)
    (ht : ∀ i, (⨅ j, (c j : ℕ∞) * (a j).order) < (c i : ℕ∞) * (t i).order) :
    (⨅ i, (c i : ℕ∞) * (a i + t i).order) =
      ⨅ i, (c i : ℕ∞) * (a i).order := by
  obtain ⟨i, hi⟩ := ENat.exists_eq_iInf (fun i => (c i : ℕ∞) * (a i).order)
  apply le_antisymm
  · have hc0 : (c i : ℕ∞) ≠ 0 := by exact_mod_cast (hc i).ne'
    have hlt : (c i : ℕ∞) * (a i).order < (c i : ℕ∞) * (t i).order := by
      rw [hi]
      exact ht i
    have hord : (a i).order < (t i).order :=
      (ENat.mul_right_strictMono hc0 (by simp)).lt_iff_lt.mp hlt
    calc
      (⨅ j, (c j : ℕ∞) * (a j + t j).order) ≤
          (c i : ℕ∞) * (a i + t i).order := iInf_le _ i
      _ = (c i : ℕ∞) * (a i).order := by rw [order_add_high_tail _ _ hord]
      _ = ⨅ j, (c j : ℕ∞) * (a j).order := hi
  · apply le_iInf
    intro j
    calc
      (⨅ i, (c i : ℕ∞) * (a i).order) ≤
          min ((c j : ℕ∞) * (a j).order) ((c j : ℕ∞) * (t j).order) :=
        le_min (iInf_le _ j) (ht j).le
      _ = (c j : ℕ∞) * min (a j).order (t j).order := (mul_min _ _ _).symm
      _ ≤ (c j : ℕ∞) * (a j + t j).order := mul_le_mul_right min_order_le_add _
end PiExponent.FormalBranchOrder
end
end OAI
end

section -- OAI.NumberTheory.PiExponent.Jets.IntrinsicLength
namespace OAI
namespace PiExponentJets.W24
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
theorem augmentation_surjective (ε : A →+* K)
    (hε : ∀ k : K, ε (algebraMap K A k) = k) : Function.Surjective ε :=
  fun k => ⟨algebraMap K A k, hε k⟩
variable [IsLocalRing A]
theorem simple_annihilator_eq_augmentation_kernel (ε : A →+* K)
    (hε : ∀ k : K, ε (algebraMap K A k) = k)
    {M : Type*} [AddCommGroup M] [Module A M] [IsSimpleModule A M] :
    Module.annihilator A M = RingHom.ker ε := by
  have hker : (RingHom.ker ε).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective ε (augmentation_surjective ε hε)
  exact (IsLocalRing.eq_maximalIdeal (IsSimpleModule.annihilator_isMaximal (R := A)
    (M := M))).trans (IsLocalRing.eq_maximalIdeal hker).symm
theorem simple_smul_eq_augmentation_smul (ε : A →+* K)
    (hε : ∀ k : K, ε (algebraMap K A k) = k)
    {M : Type*} [AddCommGroup M] [Module A M] [Module K M]
    [IsScalarTower K A M] [IsSimpleModule A M] (a : A) (x : M) :
    a • x = ε a • x := by
  have ha : a - algebraMap K A (ε a) ∈ Module.annihilator A M := by
    rw [simple_annihilator_eq_augmentation_kernel ε hε]
    rw [RingHom.mem_ker, map_sub, hε, sub_self]
  have hx := Module.mem_annihilator.mp ha x
  exact sub_eq_zero.mp (by simpa only [sub_smul, algebraMap_smul] using hx)
theorem simple_over_coefficient_field (ε : A →+* K)
    (hε : ∀ k : K, ε (algebraMap K A k) = k)
    {M : Type*} [AddCommGroup M] [Module A M] [Module K M]
    [IsScalarTower K A M] [IsSimpleModule A M] : IsSimpleModule K M := by
  apply isSimpleModule_iff_toSpanSingleton_surjective.mpr
  refine ⟨IsSimpleModule.nontrivial A M, ?_⟩
  intro x hx y
  obtain ⟨a, ha⟩ := IsSimpleModule.toSpanSingleton_surjective A hx y
  refine ⟨ε a, ?_⟩
  change ε a • x = y
  rw [← simple_smul_eq_augmentation_smul ε hε a x]
  exact ha
theorem length_eq_coefficient_length (ε : A →+* K)
    (hε : ∀ k : K, ε (algebraMap K A k) = k)
    {M : Type*} [AddCommGroup M] [Module A M] (hM : IsFiniteLength A M) :
    ∀ [Module K M] [IsScalarTower K A M], Module.length A M = Module.length K M := by
  induction hM with
  | of_subsingleton =>
    intro _ _
    simp only [Module.length_eq_zero]
  | @of_simple_quotient M _ _ N hsimple hN ih =>
    intro _ _
    have : IsSimpleModule K (M ⧸ N) := simple_over_coefficient_field ε hε
    have hexact : Function.Exact N.subtype N.mkQ := by
      rw [LinearMap.exact_iff, Submodule.range_subtype, Submodule.ker_mkQ]
    have hA := Module.length_eq_add_of_exact N.subtype N.mkQ
      (Submodule.subtype_injective N) (Submodule.mkQ_surjective N) hexact
    have hK := Module.length_eq_add_of_exact (N.subtype.restrictScalars K)
      (N.mkQ.restrictScalars K) (Submodule.subtype_injective N)
      (Submodule.mkQ_surjective N) hexact
    calc
      Module.length A M = Module.length A N + Module.length A (M ⧸ N) := hA
      _ = Module.length K N + Module.length K (M ⧸ N) := by
        rw [ih, Module.length_eq_one A (M ⧸ N), Module.length_eq_one K (M ⧸ N)]
      _ = Module.length K M := hK.symm
theorem module_length_eq_finrank_of_augmentation (ε : A →+* K)
    (hε : ∀ k : K, ε (algebraMap K A k) = k)
    {M : Type*} [AddCommGroup M] [Module A M] [Module K M]
    [IsScalarTower K A M] [Module.Finite K M] :
    Module.length A M = Module.finrank K M := by
  have : IsNoetherian A M := isNoetherian_of_tower K inferInstance
  have : IsArtinian A M := isArtinian_of_tower K inferInstance
  have hM : IsFiniteLength A M := isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨inferInstance, inferInstance⟩
  rw [length_eq_coefficient_length ε hε hM, Module.length_eq_finrank]
theorem ring_length_eq_finrank_of_augmentation [Module.Finite K A] (ε : A →+* K)
    (hε : ∀ k : K, ε (algebraMap K A k) = k) :
    Module.length A A = Module.finrank K A :=
  module_length_eq_finrank_of_augmentation ε hε
end PiExponentJets.W24
end OAI
end

section -- OAI.NumberTheory.PiExponent.Geometry.CurveLocalOrder
namespace OAI
open scoped BigOperators nonZeroDivisors
open IsLocalRing IsDiscreteValuationRing
namespace PiExponent.CurveLocalOrder
theorem length_quotient_span_eq_addVal
    {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    {a : A} (ha : a ≠ 0) :
    Module.length A (A ⧸ Ideal.span {a}) = IsDiscreteValuationRing.addVal A a := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
  rw [IsDiscreteValuationRing.addVal_def' u hϖ]
  rw [Ideal.span_singleton_mul_left_unit u.isUnit,
    ← Ideal.span_singleton_pow, ← hϖ.maximalIdeal_eq]
  exact IsDiscreteValuationRing.length_quotient_pow_maximalIdeal A n
public def enatToIntegerOrder : ℕ∞ →+ WithTop ℤ where
  toFun := ENat.map (fun n : ℕ => (n : ℤ))
  map_zero' := by simp
  map_add' a b := ENat.map_add (Nat.castAddMonoidHom ℤ) a b
@[simp] theorem enatToIntegerOrder_top : enatToIntegerOrder ⊤ = ⊤ := rfl
@[simp] theorem enatToIntegerOrder_natCast (n : ℕ) :
    enatToIntegerOrder n = (n : WithTop ℤ) := rfl
@[simp] theorem enatToIntegerOrder_eq_top_iff (n : ℕ∞) :
    enatToIntegerOrder n = ⊤ ↔ n = ⊤ := ENat.map_eq_top_iff
theorem enatToIntegerOrder_monotone : Monotone enatToIntegerOrder := by
  apply ENat.monotone_map_iff.mpr
  intro m n h
  change (m : ℤ) ≤ (n : ℤ)
  exact_mod_cast h
public noncomputable def localAddValuation
    (A : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] :
    AddValuation A (WithTop ℤ) :=
  (IsDiscreteValuationRing.addVal A).map enatToIntegerOrder
    enatToIntegerOrder_top enatToIntegerOrder_monotone
@[simp] theorem localAddValuation_apply
    {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] (a : A) :
    localAddValuation A a = enatToIntegerOrder (IsDiscreteValuationRing.addVal A a) := rfl
@[simp] theorem localAddValuation_eq_top_iff
    {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] (a : A) :
    localAddValuation A a = ⊤ ↔ a = 0 := by
  rw [localAddValuation_apply, enatToIntegerOrder_eq_top_iff,
    IsDiscreteValuationRing.addVal_eq_top_iff]
theorem nonZeroDivisors_le_primeCompl
    (A : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] :
    nonZeroDivisors A ≤ (localAddValuation A).toValuation.supp.primeCompl := by
  intro a ha
  change localAddValuation A a ≠ ⊤
  rw [ne_eq, localAddValuation_eq_top_iff]
  exact mem_nonZeroDivisors_iff_ne_zero.mp ha
public noncomputable def fractionAddValuation
    (A K : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] : AddValuation K (WithTop ℤ) :=
  AddValuation.ofValuation
    ((localAddValuation A).toValuation.extendToLocalization
      (nonZeroDivisors_le_primeCompl A) K)
@[simp] theorem fractionAddValuation_algebraMap
    {A K : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] (a : A) :
    fractionAddValuation A K (algebraMap A K a) = localAddValuation A a := by
  exact Valuation.extendToLocalization_apply_map_apply
    (localAddValuation A).toValuation (nonZeroDivisors_le_primeCompl A) K a
theorem fraction_order_eq_principal_colength
    {A K : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] {a : A} (ha : a ≠ 0) :
    fractionAddValuation A K (algebraMap A K a) =
      enatToIntegerOrder (Module.length A (A ⧸ Ideal.span {a})) := by
  rw [fractionAddValuation_algebraMap, localAddValuation_apply,
    length_quotient_span_eq_addVal ha]
theorem principal_colength_ne_top
    {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    {a : A} (ha : a ≠ 0) : Module.length A (A ⧸ Ideal.span {a}) ≠ ⊤ := by
  rw [length_quotient_span_eq_addVal ha]
  exact IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr ha
theorem integerOrder_field_image_eq_length
    {A K : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] {a : A} (ha : a ≠ 0) :
    WeightedCurveDegree.integerOrder (fractionAddValuation A K)
      (Units.mk0 (algebraMap A K a) ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr ha)) =
        ((Module.length A (A ⧸ Ideal.span {a})).toNat : ℤ) := by
  apply WithTop.coe_injective
  rw [WeightedCurveDegree.coe_integerOrder]
  change fractionAddValuation A K (algebraMap A K a) = _
  rw [fraction_order_eq_principal_colength ha]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (principal_colength_ne_top ha)
  rw [← hn]
  simp
theorem atPrime_principal_colength
    {S : Type*} [CommRing S] [IsDedekindDomain S]
    (q : IsDedekindDomain.HeightOneSpectrum S) {a : S} (ha : a ≠ 0) :
    let A := Localization.AtPrime q.asIdeal
    letI : IsDiscreteValuationRing A :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S q.ne_bot A
    Module.length A (A ⧸ Ideal.span {algebraMap S A a}) =
      IsDiscreteValuationRing.addVal A (algebraMap S A a) := by
  dsimp only
  let : IsDiscreteValuationRing (Localization.AtPrime q.asIdeal) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S q.ne_bot _
  apply length_quotient_span_eq_addVal
  exact (map_ne_zero_iff _ (IsLocalization.injective
    (Localization.AtPrime q.asIdeal) q.asIdeal.primeCompl_le_nonZeroDivisors)).mpr ha
theorem ramificationIdx_eq_local_order
    {R S : Type*} [CommRing R] [CommRing S] [IsDedekindDomain S]
    [Algebra R S] (t : R) (q : Ideal S) [q.IsPrime]
    [q.LiesOver (Ideal.span {t})] (hq : q ≠ ⊥)
    (ht : algebraMap R (Localization.AtPrime q) t ≠ 0) :
    letI : IsDiscreteValuationRing (Localization.AtPrime q) :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S hq _
    q.ramificationIdx R =
      (IsDiscreteValuationRing.addVal (Localization.AtPrime q)
        (algebraMap R (Localization.AtPrime q) t)).toNat := by
  let : IsDiscreteValuationRing (Localization.AtPrime q) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S hq _
  rw [Ideal.ramificationIdx_eq (Ideal.span {t}) q,
    Ideal.map_span, Set.image_singleton, length_quotient_span_eq_addVal ht]
theorem finite_over_coefficient_field_of_finite_length
    {F A M : Type*} [Field F] [CommRing A] [Algebra F A] [IsLocalRing A]
    [AddCommGroup M] [Module A M] [Module F M] [IsScalarTower F A M]
    (ε : A →+* F) (hε : ∀ c : F, ε (algebraMap F A c) = c)
    (hM : IsFiniteLength A M) : Module.Finite F M := by
  have hlength := PiExponentJets.W24.length_eq_coefficient_length ε hε hM
  have hF : IsFiniteLength F M := Module.length_ne_top_iff.mp (by
    rw [← hlength]
    exact Module.length_ne_top_iff.mpr hM)
  let : IsNoetherian F M := (isFiniteLength_iff_isNoetherian_isArtinian.mp hF).1
  infer_instance
theorem principal_quotient_finite_over_coefficient_field
    {F A : Type*} [Field F] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra F A] (ε : A →+* F) (hε : ∀ c : F, ε (algebraMap F A c) = c)
    {a : A} (ha : a ≠ 0) : Module.Finite F (A ⧸ Ideal.span {a}) := by
  exact finite_over_coefficient_field_of_finite_length ε hε
    (Module.length_ne_top_iff.mp (principal_colength_ne_top ha))
theorem principal_quotient_finrank_eq_order
    {F A : Type*} [Field F] [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra F A] (ε : A →+* F) (hε : ∀ c : F, ε (algebraMap F A c) = c)
    {a : A} (ha : a ≠ 0) :
    (Module.finrank F (A ⧸ Ideal.span {a}) : ℕ∞) = IsDiscreteValuationRing.addVal A a := by
  let := principal_quotient_finite_over_coefficient_field ε hε ha
  rw [← PiExponentJets.W24.module_length_eq_finrank_of_augmentation ε hε]
  exact length_quotient_span_eq_addVal ha
public noncomputable def residueCoefficientEquiv
    (F A : Type*) [Field F] [IsAlgClosed F] [CommRing A] [Algebra F A]
    [IsLocalRing A] [Algebra.IsIntegral F (IsLocalRing.ResidueField A)] :
    F ≃ₐ[F] IsLocalRing.ResidueField A :=
  AlgEquiv.ofBijective (Algebra.ofId F (IsLocalRing.ResidueField A))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
public noncomputable def residueAugmentation
    (F A : Type*) [Field F] [IsAlgClosed F] [CommRing A] [Algebra F A]
    [IsLocalRing A] [Algebra.IsIntegral F (IsLocalRing.ResidueField A)] : A →+* F :=
  (residueCoefficientEquiv F A).symm.toRingHom.comp (IsLocalRing.residue A)
@[simp] theorem residueAugmentation_algebraMap
    (F A : Type*) [Field F] [IsAlgClosed F] [CommRing A] [Algebra F A]
    [IsLocalRing A] [Algebra.IsIntegral F (IsLocalRing.ResidueField A)] (c : F) :
    residueAugmentation F A (algebraMap F A c) = c := by
  change (residueCoefficientEquiv F A).symm
    (algebraMap A (IsLocalRing.ResidueField A) (algebraMap F A c)) = c
  rw [← IsScalarTower.algebraMap_apply F A (IsLocalRing.ResidueField A)]
  exact (residueCoefficientEquiv F A).symm.commutes c
theorem principal_quotient_finrank_eq_order_of_algClosed
    {F A : Type*} [Field F] [IsAlgClosed F] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra F A]
    [Algebra.IsIntegral F (IsLocalRing.ResidueField A)] {a : A} (ha : a ≠ 0) :
    (Module.finrank F (A ⧸ Ideal.span {a}) : ℕ∞) = IsDiscreteValuationRing.addVal A a :=
  principal_quotient_finrank_eq_order (residueAugmentation F A)
    (residueAugmentation_algebraMap F A) ha
end PiExponent.CurveLocalOrder
end OAI
end

section -- OAI.NumberTheory.PiExponent.Cohomology.CurveZeroEuler
namespace OAI
noncomputable section
open CategoryTheory AlgebraicGeometry
open PiExponentSeshadri.Geometry
namespace PiExponent.CurveZeroEuler
public def algebraStructureMap (B : Type) [CommRing B] [Algebra ℂ B] :
    Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ B))
public def specStructureSectionsEquiv (B : Type) [CommRing B] [Algebra ℂ B] :
    letI : Module ℂ Γ(structureSheaf (Spec (CommRingCat.of B)), ⊤) :=
      Module.compHom _ (baseScalars (algebraStructureMap B))
    Γ(structureSheaf (Spec (CommRingCat.of B)), ⊤) ≃ₗ[ℂ] B := by
  letI : Module ℂ Γ(structureSheaf (Spec (CommRingCat.of B)), ⊤) :=
    Module.compHom _ (baseScalars (algebraStructureMap B))
  refine { ((Scheme.ΓSpecIso (CommRingCat.of B)).commRingCatIsoToRingEquiv).toAddEquiv with
    map_smul' := ?_ }
  intro c x
  change Γ(Spec (CommRingCat.of B), ⊤) at x
  change (Scheme.ΓSpecIso (CommRingCat.of B)).hom
    (baseScalars (algebraStructureMap B) c * x) =
      c • (Scheme.ΓSpecIso (CommRingCat.of B)).hom x
  rw [Algebra.smul_def]
  rw [map_mul]
  congr 1
  change ((Spec.map (CommRingCat.ofHom (algebraMap ℂ B))).appTop ≫
    (Scheme.ΓSpecIso (CommRingCat.of B)).hom)
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c) = _
  rw [Scheme.ΓSpecIso_naturality]
  simp
theorem affine_algebra_eulerCharacteristic (B : Type) [CommRing B] [Algebra ℂ B]
    [IsNoetherianRing B] (d : ℕ) :
    eulerCharacteristic (algebraStructureMap B) d
      (structureSheaf (Spec (CommRingCat.of B))) = (Module.finrank ℂ B : ℤ) := by
  let : (structureSheaf (Spec (CommRingCat.of B))).IsQuasicoherent :=
    (isQuasicoherent_iff_isIso_fromTildeΓ _).mpr (by
      exact AlgebraicGeometry.isIso_fromTildeΓ_iff.mpr ⟨_, ⟨AlgebraicGeometry.tildeSelf⟩⟩)
  rw [affine_eulerCharacteristic]
  let : Module ℂ Γ(structureSheaf (Spec (CommRingCat.of B)), ⊤) :=
    Module.compHom _ (baseScalars (algebraStructureMap B))
  exact congrArg (fun n : ℕ => (n : ℤ)) (specStructureSectionsEquiv B).finrank_eq
theorem principal_zero_euler_eq_order
    {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra ℂ A] [Algebra.IsIntegral ℂ (IsLocalRing.ResidueField A)]
    {a : A} (ha : a ≠ 0) (d : ℕ) :
    eulerCharacteristic (algebraStructureMap (A ⧸ Ideal.span {a})) d
      (structureSheaf (Spec (CommRingCat.of (A ⧸ Ideal.span {a})))) =
        ((IsDiscreteValuationRing.addVal A a).toNat : ℤ) := by
  rw [affine_algebra_eulerCharacteristic]
  have h := CurveLocalOrder.principal_quotient_finrank_eq_order_of_algClosed (F := ℂ) ha
  rw [← h]
  simp
theorem rational_order_eq_euler_difference
    {A K : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Algebra ℂ A] [Algebra.IsIntegral ℂ (IsLocalRing.ResidueField A)]
    [Field K] [Algebra A K] [IsFractionRing A K]
    {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) (d : ℕ) :
    WeightedCurveDegree.integerOrder (CurveLocalOrder.fractionAddValuation A K)
      (Units.mk0 (algebraMap A K a)
        ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr ha) /
       Units.mk0 (algebraMap A K b)
        ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hb)) =
      eulerCharacteristic (algebraStructureMap (A ⧸ Ideal.span {a})) d
        (structureSheaf (Spec (CommRingCat.of (A ⧸ Ideal.span {a})))) -
      eulerCharacteristic (algebraStructureMap (A ⧸ Ideal.span {b})) d
        (structureSheaf (Spec (CommRingCat.of (A ⧸ Ideal.span {b})))) := by
  rw [WeightedCurveDegree.integerOrder_div,
    CurveLocalOrder.integerOrder_field_image_eq_length ha,
    CurveLocalOrder.integerOrder_field_image_eq_length hb,
    principal_zero_euler_eq_order ha, principal_zero_euler_eq_order hb,
    CurveLocalOrder.length_quotient_span_eq_addVal ha,
    CurveLocalOrder.length_quotient_span_eq_addVal hb]
end PiExponent.CurveZeroEuler
end
end OAI
end

section -- OAI.NumberTheory.PiExponent.Cohomology.FiniteZeroEuler
namespace OAI
noncomputable section
open scoped BigOperators
open AlgebraicGeometry PiExponentSeshadri.Geometry
namespace PiExponent.FiniteZeroEuler
theorem finrank_eq_sum_localizations
    (B : Type*) [CommRing B] [IsArtinianRing B]
    (F : Type*) [Field F] [Algebra F B] [Module.Finite F B]
    [Fintype (MaximalSpectrum B)] :
    Module.finrank F B = ∑ m : MaximalSpectrum B,
      Module.finrank F (Localization.AtPrime m.asIdeal) := by
  let : ∀ m : MaximalSpectrum B, Module.Finite F (Localization.AtPrime m.asIdeal) :=
    fun m => Module.Finite.of_surjective (IsScalarTower.toAlgHom F B
      (Localization.AtPrime m.asIdeal)).toLinearMap
      (IsArtinianRing.localization_surjective m.asIdeal.primeCompl _)
  have e := (MaximalSpectrum.toPiLocalizationEquiv B).restrictScalars F
  rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
theorem finite_algebra_euler_eq_sum_local_lengths
    (B : Type) [CommRing B] [Algebra ℂ B] [Module.Finite ℂ B] (d : ℕ) :
    letI : IsArtinianRing B := IsArtinianRing.of_finite ℂ B
    letI : Fintype (MaximalSpectrum B) := Fintype.ofFinite _
    eulerCharacteristic (CurveZeroEuler.algebraStructureMap B) d
      (structureSheaf (Spec (CommRingCat.of B))) =
        ∑ m : MaximalSpectrum B,
          ((Module.length (Localization.AtPrime m.asIdeal)
            (Localization.AtPrime m.asIdeal)).toNat : ℤ) := by
  let : IsArtinianRing B := IsArtinianRing.of_finite ℂ B
  let : Fintype (MaximalSpectrum B) := Fintype.ofFinite _
  let : IsNoetherianRing B := isNoetherian_of_tower ℂ (inferInstance : IsNoetherian ℂ B)
  rw [CurveZeroEuler.affine_algebra_eulerCharacteristic,
    finrank_eq_sum_localizations B ℂ, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro m _
  let : Module.Finite ℂ (Localization.AtPrime m.asIdeal) :=
    Module.Finite.of_surjective (IsScalarTower.toAlgHom ℂ B
      (Localization.AtPrime m.asIdeal)).toLinearMap
      (IsArtinianRing.localization_surjective m.asIdeal.primeCompl _)
  have h := PiExponentJets.W24.ring_length_eq_finrank_of_augmentation
    (CurveLocalOrder.residueAugmentation ℂ (Localization.AtPrime m.asIdeal))
    (CurveLocalOrder.residueAugmentation_algebraMap ℂ (Localization.AtPrime m.asIdeal))
  rw [h]
  simp
end PiExponent.FiniteZeroEuler
end
end OAI
end

section -- OAI.NumberTheory.PiExponent.Geometry.CurveZeroPole
namespace OAI
noncomputable section
open scoped BigOperators Polynomial nonZeroDivisors
namespace PiExponent.CurveZeroPole
public def fiberDegree {R : Type*} [CommRing R] (S : Type*) [CommRing S]
    [Algebra R S] [Algebra.QuasiFinite R S] (p : Ideal R) : ℕ :=
  let := (Algebra.QuasiFinite.finite_primesOver (R := R) (S := S) p).fintype
  ∑ q : p.primesOver S, q.1.ramificationIdx R * q.1.inertiaDeg R
theorem fiberDegree_eq_rank {R : Type*} [CommRing R] [IsDomain R]
    (S : Type*) [CommRing S] [Algebra R S]
    [Module.Finite R S] [Module.Flat R S]
    (p : Ideal R) [p.IsPrime] :
    fiberDegree S p = Module.finrank R S := by
  let := (Algebra.QuasiFinite.finite_primesOver (R := R) (S := S) p).fintype
  exact Ideal.sum_ramification_inertia_eq_finrank p S
theorem fiberDegree_eq_fractionField_rank
    (R K S L : Type*) [CommRing R] [IsDomain R] [Field K]
    [CommRing S] [Field L] [Algebra R S] [Algebra K L]
    [Algebra R K] [Algebra S L] [Algebra R L]
    [IsScalarTower R K L] [IsScalarTower R S L]
    [IsFractionRing R K] [IsFractionRing S L]
    [Module.Finite R S] [Module.Flat R S]
    (p : Ideal R) [p.IsPrime] :
    fiberDegree S p = Module.finrank K L := by
  rw [fiberDegree_eq_rank, IsFractionRing.finrank_eq R K S L]
theorem functionField_fiberDegree
    (F E : Type*) [Field F] [Field E]
    [Algebra F[X] E] [Algebra (RatFunc F) E]
    [IsScalarTower F[X] (RatFunc F) E]
    [FunctionField F E] [Algebra.IsSeparable (RatFunc F) E]
    (p : Ideal F[X]) [p.IsPrime] :
    fiberDegree (FunctionField.ringOfIntegers F E) p =
      Module.finrank (RatFunc F) E := by
  let : Module.IsTorsionFree F[X] (FunctionField.ringOfIntegers F E) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (FunctionField.ringOfIntegers.algebraMap_injective F E)
  exact fiberDegree_eq_fractionField_rank F[X] (RatFunc F)
    (FunctionField.ringOfIntegers F E) E p
theorem adjoin_inverse_eq {F E : Type*} [Field F] [Field E] [Algebra F E] (f : E) :
    IntermediateField.adjoin F {f⁻¹} = IntermediateField.adjoin F {f} := by
  apply le_antisymm
  · exact IntermediateField.adjoin_simple_le_iff.mpr
      (IntermediateField.inv_mem _ (IntermediateField.subset_adjoin F {f} (by simp)))
  · apply IntermediateField.adjoin_simple_le_iff.mpr
    simpa using IntermediateField.inv_mem (IntermediateField.adjoin F {f⁻¹})
      (show f⁻¹ ∈ IntermediateField.adjoin F {f⁻¹} from
        IntermediateField.subset_adjoin F {f⁻¹} (Set.mem_singleton _))
theorem parameter_inverse_degree_eq
    {F E : Type*} [Field F] [Field E] [Algebra F E] (f : E) :
    Module.finrank (IntermediateField.adjoin F {f⁻¹}) E =
      Module.finrank (IntermediateField.adjoin F {f}) E := by
  rw [adjoin_inverse_eq]
public def parameterEmbedding {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) : RatFunc F →ₐ[F] E :=
  (IntermediateField.val (IntermediateField.adjoin F {f})).comp
    (RatFunc.algEquivOfTranscendental f hf).toAlgHom
@[simp] theorem parameterEmbedding_X {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) : parameterEmbedding f hf RatFunc.X = f := by
  simp [parameterEmbedding]
public abbrev parameterAlgebra {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) : Algebra (RatFunc F) E :=
  (parameterEmbedding f hf).toRingHom.toAlgebra
theorem parameter_finrank {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) :
    let := parameterAlgebra f hf
    Module.finrank (RatFunc F) E = Module.finrank (IntermediateField.adjoin F {f}) E := by
  let := parameterAlgebra f hf
  apply Algebra.finrank_eq_of_equiv_equiv
    (RatFunc.algEquivOfTranscendental f hf).toRingEquiv (RingEquiv.refl E)
  rfl
theorem parameter_finite {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    let := parameterAlgebra f hf
    FiniteDimensional (RatFunc F) E := by
  let := parameterAlgebra f hf
  let e := RatFunc.algEquivOfTranscendental f hf
  let b := Module.finBasis (IntermediateField.adjoin F {f}) E
  apply (b.mapCoeffs e.symm.toRingEquiv ?_).finiteDimensional_of_finite
  intro c x
  change (↑(e (e.symm c)) : E) * x = (c : E) * x
  rw [e.apply_symm_apply]
public abbrev parameterPolynomialAlgebra {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) : Algebra F[X] E :=
  ((parameterEmbedding f hf).toRingHom.comp (algebraMap F[X] (RatFunc F))).toAlgebra
theorem parameter_scalarTower {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) :
    let := parameterAlgebra f hf
    let := parameterPolynomialAlgebra f hf
    IsScalarTower F[X] (RatFunc F) E := by
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  apply IsScalarTower.of_algebraMap_eq
  intro x
  rfl
public def zeroPrime (F : Type*) [Field F] : Ideal F[X] :=
  RingHom.ker Polynomial.constantCoeff
public instance zeroPrime_isPrime (F : Type*) [Field F] : (zeroPrime F).IsPrime :=
  RingHom.ker_isPrime Polynomial.constantCoeff
theorem zeroPrime_eq_span_X (F : Type*) [Field F] :
    zeroPrime F = Ideal.span {Polynomial.X} := Polynomial.ker_constantCoeff
public def parameterFiberDegree {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] : ℕ :=
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  fiberDegree (FunctionField.ringOfIntegers F E) (zeroPrime F)
theorem parameterFiberDegree_eq {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    parameterFiberDegree f hf = Module.finrank (IntermediateField.adjoin F {f}) E := by
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  change fiberDegree (FunctionField.ringOfIntegers F E) (zeroPrime F) = _
  rw [functionField_fiberDegree]
  exact parameter_finrank f hf
theorem transcendental_inverse {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) : Transcendental F f⁻¹ := by
  simpa only [Transcendental, IsAlgebraic.inv_iff] using hf
theorem zero_infinity_fiberDegree_eq
    {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    letI : FiniteDimensional (IntermediateField.adjoin F {f⁻¹}) E :=
      (adjoin_inverse_eq (F := F) f).symm ▸ inferInstance
    parameterFiberDegree f hf = parameterFiberDegree f⁻¹ (transcendental_inverse f hf) := by
  let : FiniteDimensional (IntermediateField.adjoin F {f⁻¹}) E :=
    (adjoin_inverse_eq (F := F) f).symm ▸ inferInstance
  rw [parameterFiberDegree_eq, parameterFiberDegree_eq, parameter_inverse_degree_eq]
theorem constantCoeff_surjective (F : Type*) [Field F] :
    Function.Surjective (Polynomial.constantCoeff : F[X] →+* F) := by
  intro x
  exact ⟨Polynomial.C x, by simp⟩
public instance zeroPrime_isMaximal (F : Type*) [Field F] : (zeroPrime F).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective Polynomial.constantCoeff (constantCoeff_surjective F)
public def zeroPrimeQuotientEquiv (F : Type*) [Field F] : (F[X] ⧸ zeroPrime F) ≃+* F :=
  RingHom.quotientKerEquivOfSurjective (constantCoeff_surjective F)
theorem zeroFiber_inertiaDeg_eq_one (F S : Type*) [Field F] [IsAlgClosed F]
    [CommRing S] [Algebra F[X] S] [Module.Finite F[X] S]
    (q : Ideal S) [q.IsPrime] [q.LiesOver (zeroPrime F)] :
    q.inertiaDeg F[X] = 1 := by
  have : q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal q (zeroPrime F)
  let : Field (F[X] ⧸ zeroPrime F) := Ideal.Quotient.field _
  let : Field (S ⧸ q) := Ideal.Quotient.field _
  let : IsAlgClosed (F[X] ⧸ zeroPrime F) :=
    IsAlgClosed.of_ringEquiv F _ (zeroPrimeQuotientEquiv F).symm
  rw [Ideal.inertiaDeg_eq_of_isMaximal (zeroPrime F) q]
  apply Module.finrank_of_bijective_algebraMap
  apply IsAlgClosed.algebraMap_bijective_of_isIntegral
public def zeroFiberLength (F S : Type*) [Field F] [CommRing S]
    [Algebra F[X] S] [Module.Finite F[X] S] : ℕ :=
  let := (Algebra.QuasiFinite.finite_primesOver (R := F[X]) (S := S) (zeroPrime F)).fintype
  ∑ q : (zeroPrime F).primesOver S,
    (Module.length (Localization.AtPrime q.1)
      ((Localization.AtPrime q.1) ⧸
        Ideal.span {algebraMap F[X] (Localization.AtPrime q.1) Polynomial.X})).toNat
theorem zeroFiberLength_eq_fiberDegree (F S : Type*) [Field F] [IsAlgClosed F]
    [CommRing S] [Algebra F[X] S] [Module.Finite F[X] S] :
    zeroFiberLength F S = fiberDegree S (zeroPrime F) := by
  unfold zeroFiberLength fiberDegree
  apply Finset.sum_congr rfl
  intro q _
  rw [zeroFiber_inertiaDeg_eq_one F S q.1, mul_one,
    Ideal.ramificationIdx_eq (zeroPrime F) q.1]
  have hm : (zeroPrime F).map (algebraMap F[X] (Localization.AtPrime q.1)) =
      Ideal.span {algebraMap F[X] (Localization.AtPrime q.1) Polynomial.X} := by
    calc
      _ = (Ideal.span {Polynomial.X}).map
          (algebraMap F[X] (Localization.AtPrime q.1)) :=
        congrArg (Ideal.map (algebraMap F[X] (Localization.AtPrime q.1))) (zeroPrime_eq_span_X F)
      _ = _ := by rw [Ideal.map_span, Set.image_singleton]
  exact congrArg (fun I : Ideal (Localization.AtPrime q.1) =>
    (Module.length (Localization.AtPrime q.1) ((Localization.AtPrime q.1) ⧸ I)).toNat) hm.symm
public def parameterZeroLength {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] : ℕ :=
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  zeroFiberLength F (FunctionField.ringOfIntegers F E)
theorem parameterZeroLength_eq_degree
    {F E : Type*} [Field F] [CharZero F] [IsAlgClosed F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    parameterZeroLength f hf = Module.finrank (IntermediateField.adjoin F {f}) E := by
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  change zeroFiberLength F (FunctionField.ringOfIntegers F E) = _
  rw [zeroFiberLength_eq_fiberDegree]
  exact parameterFiberDegree_eq f hf
theorem zero_pole_length_eq
    {F E : Type*} [Field F] [CharZero F] [IsAlgClosed F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    letI : FiniteDimensional (IntermediateField.adjoin F {f⁻¹}) E :=
      (adjoin_inverse_eq (F := F) f).symm ▸ inferInstance
    parameterZeroLength f hf = parameterZeroLength f⁻¹ (transcendental_inverse f hf) := by
  let : FiniteDimensional (IntermediateField.adjoin F {f⁻¹}) E :=
    (adjoin_inverse_eq (F := F) f).symm ▸ inferInstance
  rw [parameterZeroLength_eq_degree, parameterZeroLength_eq_degree, parameter_inverse_degree_eq]
public def primeFieldValuation (S E : Type*) [CommRing S] [IsDedekindDomain S]
    [Field E] [Algebra S E] [IsFractionRing S E]
    (q : IsDedekindDomain.HeightOneSpectrum S) : AddValuation E (WithTop ℤ) :=
  let A := Localization.AtPrime q.asIdeal
  let := IsLocalization.localizationAlgebraOfSubmonoidLe A E
    q.asIdeal.primeCompl S⁰ q.asIdeal.primeCompl_le_nonZeroDivisors
  let := IsLocalization.localization_isScalarTower_of_submonoid_le A E
    q.asIdeal.primeCompl S⁰ q.asIdeal.primeCompl_le_nonZeroDivisors
  let := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q.asIdeal.primeCompl A E
  let := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S q.ne_bot A
  CurveLocalOrder.fractionAddValuation A E
theorem primeFieldValuation_algebraMap
    (S E : Type*) [CommRing S] [IsDedekindDomain S]
    [Field E] [Algebra S E] [IsFractionRing S E]
    (q : IsDedekindDomain.HeightOneSpectrum S) (a : S) (ha : a ≠ 0) :
    primeFieldValuation S E q (algebraMap S E a) =
      CurveLocalOrder.enatToIntegerOrder
        (Module.length (Localization.AtPrime q.asIdeal)
          ((Localization.AtPrime q.asIdeal) ⧸
            Ideal.span {algebraMap S (Localization.AtPrime q.asIdeal) a})) := by
  let A := Localization.AtPrime q.asIdeal
  let := IsLocalization.localizationAlgebraOfSubmonoidLe A E
    q.asIdeal.primeCompl S⁰ q.asIdeal.primeCompl_le_nonZeroDivisors
  let := IsLocalization.localization_isScalarTower_of_submonoid_le A E
    q.asIdeal.primeCompl S⁰ q.asIdeal.primeCompl_le_nonZeroDivisors
  let := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q.asIdeal.primeCompl A E
  let := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S q.ne_bot A
  change CurveLocalOrder.fractionAddValuation A E (algebraMap S E a) = _
  rw [IsScalarTower.algebraMap_apply S A E]
  apply CurveLocalOrder.fraction_order_eq_principal_colength
  exact (map_ne_zero_iff _ (IsLocalization.injective A
    q.asIdeal.primeCompl_le_nonZeroDivisors)).mpr ha
theorem primeField_integerOrder_algebraMap
    (S E : Type*) [CommRing S] [IsDedekindDomain S]
    [Field E] [Algebra S E] [IsFractionRing S E]
    (q : IsDedekindDomain.HeightOneSpectrum S) (a : S) (ha : a ≠ 0) :
    WeightedCurveDegree.integerOrder (primeFieldValuation S E q)
      (Units.mk0 (algebraMap S E a) ((map_ne_zero_iff _ (IsFractionRing.injective S E)).mpr ha)) =
      ((Module.length (Localization.AtPrime q.asIdeal)
        ((Localization.AtPrime q.asIdeal) ⧸
          Ideal.span {algebraMap S (Localization.AtPrime q.asIdeal) a})).toNat : ℤ) := by
  let A := Localization.AtPrime q.asIdeal
  let := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S q.ne_bot A
  have ha' : algebraMap S A a ≠ 0 :=
    (map_ne_zero_iff _ (IsLocalization.injective A
      q.asIdeal.primeCompl_le_nonZeroDivisors)).mpr ha
  apply WithTop.coe_injective
  rw [WeightedCurveDegree.coe_integerOrder]
  change primeFieldValuation S E q (algebraMap S E a) = _
  rw [primeFieldValuation_algebraMap S E q a ha]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp
    (CurveLocalOrder.principal_colength_ne_top ha')
  change CurveLocalOrder.enatToIntegerOrder
    (Module.length A (A ⧸ Ideal.span {algebraMap S A a})) = _
  rw [← hn]
  simp
theorem zeroPrime_ne_bot (F : Type*) [Field F] : zeroPrime F ≠ ⊥ := by
  intro h
  have hx : Polynomial.X ∈ zeroPrime F := by
    change Polynomial.constantCoeff Polynomial.X = (0 : F)
    simp
  rw [h, Ideal.mem_bot] at hx
  exact Polynomial.X_ne_zero hx
public def zeroFiberHeightOne (F S : Type*) [Field F] [CommRing S] [IsDomain S]
    [Algebra F[X] S] [FaithfulSMul F[X] S]
    (q : (zeroPrime F).primesOver S) : IsDedekindDomain.HeightOneSpectrum S :=
  ⟨q.1, q.2.1, Ideal.ne_bot_of_mem_primesOver (zeroPrime_ne_bot F) q.2⟩
theorem baseParameter_nonzero (F S E : Type*) [Field F] [CommRing S] [IsDomain S]
    [Field E] [Algebra F[X] S] [FaithfulSMul F[X] S]
    [Algebra S E] [IsFractionRing S E] [Algebra F[X] E] [IsScalarTower F[X] S E] :
    algebraMap F[X] E Polynomial.X ≠ 0 := by
  rw [IsScalarTower.algebraMap_apply F[X] S E]
  exact (map_ne_zero_iff _ (IsFractionRing.injective S E)).mpr
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective F[X] S)).mpr Polynomial.X_ne_zero)
public def zeroFiberIntegerOrderSum (F S E : Type*) [Field F] [CommRing S]
    [IsDedekindDomain S] [Field E] [Algebra F[X] S] [FaithfulSMul F[X] S]
    [Module.Finite F[X] S] [Algebra S E] [IsFractionRing S E]
    [Algebra F[X] E] [IsScalarTower F[X] S E] : ℤ :=
  let := (Algebra.QuasiFinite.finite_primesOver (R := F[X]) (S := S) (zeroPrime F)).fintype
  ∑ q : (zeroPrime F).primesOver S,
    WeightedCurveDegree.integerOrder (primeFieldValuation S E (zeroFiberHeightOne F S q))
      (Units.mk0 (algebraMap F[X] E Polynomial.X) (baseParameter_nonzero F S E))
theorem zeroFiberIntegerOrderSum_eq_length (F S E : Type*) [Field F] [CommRing S]
    [IsDedekindDomain S] [Field E] [Algebra F[X] S] [FaithfulSMul F[X] S]
    [Module.Finite F[X] S] [Algebra S E] [IsFractionRing S E]
    [Algebra F[X] E] [IsScalarTower F[X] S E] :
    zeroFiberIntegerOrderSum F S E = (zeroFiberLength F S : ℤ) := by
  unfold zeroFiberIntegerOrderSum zeroFiberLength
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro q _
  have hx : algebraMap F[X] S Polynomial.X ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective F[X] S)).mpr Polynomial.X_ne_zero
  have he := primeField_integerOrder_algebraMap S E
    (zeroFiberHeightOne F S q) (algebraMap F[X] S Polynomial.X) hx
  calc
    _ = WeightedCurveDegree.integerOrder
        (primeFieldValuation S E (zeroFiberHeightOne F S q))
        (Units.mk0 (algebraMap S E (algebraMap F[X] S Polynomial.X))
          ((map_ne_zero_iff _ (IsFractionRing.injective S E)).mpr hx)) := by
      congr 1
      ext
      exact IsScalarTower.algebraMap_apply F[X] S E Polynomial.X
    _ = _ := he
    _ = _ := by
      let A := Localization.AtPrime q.1
      have hi : Ideal.span {algebraMap S A (algebraMap F[X] S Polynomial.X)} =
          Ideal.span {algebraMap F[X] A Polynomial.X} :=
        congrArg (fun z : A => Ideal.span {z})
          (IsScalarTower.algebraMap_apply F[X] S A Polynomial.X).symm
      exact congrArg (fun I : Ideal A => ((Module.length A (A ⧸ I)).toNat : ℤ)) hi
public def parameterZeroOrder {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] : ℤ :=
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  let : Module.IsTorsionFree F[X] (FunctionField.ringOfIntegers F E) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (FunctionField.ringOfIntegers.algebraMap_injective F E)
  zeroFiberIntegerOrderSum F (FunctionField.ringOfIntegers F E) E
theorem parameterZeroOrder_eq_length
    {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    parameterZeroOrder f hf = (parameterZeroLength f hf : ℤ) := by
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  let : Module.IsTorsionFree F[X] (FunctionField.ringOfIntegers F E) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (FunctionField.ringOfIntegers.algebraMap_injective F E)
  exact zeroFiberIntegerOrderSum_eq_length F (FunctionField.ringOfIntegers F E) E
theorem zero_pole_order_eq
    {F E : Type*} [Field F] [CharZero F] [IsAlgClosed F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    letI : FiniteDimensional (IntermediateField.adjoin F {f⁻¹}) E :=
      (adjoin_inverse_eq (F := F) f).symm ▸ inferInstance
    parameterZeroOrder f hf = parameterZeroOrder f⁻¹ (transcendental_inverse f hf) := by
  let : FiniteDimensional (IntermediateField.adjoin F {f⁻¹}) E :=
    (adjoin_inverse_eq (F := F) f).symm ▸ inferInstance
  rw [parameterZeroOrder_eq_length, parameterZeroOrder_eq_length, zero_pole_length_eq]
public abbrev parameterChart {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) : Type _ :=
  let := parameterPolynomialAlgebra f hf
  FunctionField.ringOfIntegers F E
public abbrev parameterZeroPlaces {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) : Type _ :=
  let := parameterPolynomialAlgebra f hf
  (zeroPrime F).primesOver (parameterChart f hf)
public abbrev parameterZeroPlacesFintype
    {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    Fintype (parameterZeroPlaces f hf) :=
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  (Algebra.QuasiFinite.finite_primesOver
    (R := F[X]) (S := FunctionField.ringOfIntegers F E) (zeroPrime F)).fintype
public def parameterPlaceValuation
    {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (q : parameterZeroPlaces f hf) : AddValuation E (WithTop ℤ) :=
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  let : Module.IsTorsionFree F[X] (FunctionField.ringOfIntegers F E) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (FunctionField.ringOfIntegers.algebraMap_injective F E)
  primeFieldValuation (parameterChart f hf) E
    (zeroFiberHeightOne F (parameterChart f hf) q)
theorem parameterPolynomialAlgebra_map
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) (p : F[X]) :
    letI := parameterPolynomialAlgebra f hf
    algebraMap F[X] E p = Polynomial.aeval f p := by
  let := parameterPolynomialAlgebra f hf
  change parameterEmbedding f hf (algebraMap F[X] (RatFunc F) p) = Polynomial.aeval f p
  change (↑(RatFunc.algEquivOfTranscendental f hf (algebraMap F[X] (RatFunc F) p)) : E) = _
  rw [RatFunc.algEquivOfTranscendental_algebraMap]
  exact IntermediateField.AdjoinSimple.coe_aeval_gen_apply F f p
theorem parameterZeroOrder_eq_sum
    {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    letI := parameterZeroPlacesFintype f hf
    parameterZeroOrder f hf =
      ∑ q : parameterZeroPlaces f hf,
        WeightedCurveDegree.integerOrder (parameterPlaceValuation f hf q)
          (Units.mk0 f (OAI.transcendental_ne_zero hf)) := by
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  let : Module.IsTorsionFree F[X] (FunctionField.ringOfIntegers F E) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (FunctionField.ringOfIntegers.algebraMap_injective F E)
  dsimp only [parameterZeroOrder, zeroFiberIntegerOrderSum, parameterPlaceValuation]
  apply Finset.sum_congr rfl
  intro q _
  congr 1
  ext
  change parameterEmbedding f hf RatFunc.X = f
  exact parameterEmbedding_X f hf
end PiExponent.CurveZeroPole
end
end OAI
end

section -- OAI.NumberTheory.PiExponent.Jets.DVRBranchOrder
namespace OAI
noncomputable section
namespace PiExponent.DVRBranchOrder
variable {A C : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field C]
theorem order_eq_addVal (φ : A →+* PowerSeries C) (π : A)
    (hπ : Irreducible π) (hφπ : φ π = PowerSeries.X) (a : A) :
    PowerSeries.order (φ a) = IsDiscreteValuationRing.addVal A a := by
  by_cases ha : a = 0
  · subst a
    rw [map_zero, PowerSeries.order_zero, IsDiscreteValuationRing.addVal_zero]
  · obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
    rw [map_mul, map_pow, hφπ, PowerSeries.order_mul, PowerSeries.order_X_pow,
      PowerSeries.order_zero_of_unit (u.isUnit.map φ), zero_add,
      IsDiscreteValuationRing.addVal_def' u hπ]
theorem injective (φ : A →+* PowerSeries C) (π : A)
    (hπ : Irreducible π) (hφπ : φ π = PowerSeries.X) : Function.Injective φ := by
  intro a b hab
  have hz : φ (a - b) = 0 := by rw [map_sub, hab, sub_self]
  have ho := order_eq_addVal φ π hπ hφπ (a - b)
  rw [hz, PowerSeries.order_zero] at ho
  exact sub_eq_zero.mp (IsDiscreteValuationRing.addVal_eq_top_iff.mp ho.symm)
theorem order_eq_top_iff (φ : A →+* PowerSeries C) (π : A)
    (hπ : Irreducible π) (hφπ : φ π = PowerSeries.X) (a : A) :
    PowerSeries.order (φ a) = ⊤ ↔ a = 0 := by
  rw [order_eq_addVal φ π hπ hφπ, IsDiscreteValuationRing.addVal_eq_top_iff]
theorem order_eq_zero_iff_isUnit (φ : A →+* PowerSeries C) (π : A)
    (hπ : Irreducible π) (hφπ : φ π = PowerSeries.X) (a : A) :
    PowerSeries.order (φ a) = 0 ↔ IsUnit a := by
  rw [order_eq_addVal φ π hπ hφπ, IsDiscreteValuationRing.addVal_eq_zero_iff]
theorem order_le_iff_dvd (φ : A →+* PowerSeries C) (π : A)
    (hπ : Irreducible π) (hφπ : φ π = PowerSeries.X) (a b : A) :
    PowerSeries.order (φ a) ≤ PowerSeries.order (φ b) ↔ a ∣ b := by
  rw [order_eq_addVal φ π hπ hφπ, order_eq_addVal φ π hπ hφπ,
    IsDiscreteValuationRing.addVal_le_iff_dvd]
theorem order_eq_principal_colength (φ : A →+* PowerSeries C) (π : A)
    (hπ : Irreducible π) (hφπ : φ π = PowerSeries.X) {a : A} (ha : a ≠ 0) :
    PowerSeries.order (φ a) = Module.length A (A ⧸ Ideal.span {a}) := by
  rw [order_eq_addVal φ π hπ hφπ, CurveLocalOrder.length_quotient_span_eq_addVal ha]
theorem fraction_order_eq_branch_order {E : Type*} [Field E] [Algebra A E] [IsFractionRing A E]
    (φ : A →+* PowerSeries C) (π : A) (hπ : Irreducible π)
    (hφπ : φ π = PowerSeries.X) (a : A) :
    CurveLocalOrder.fractionAddValuation A E (algebraMap A E a) =
      CurveLocalOrder.enatToIntegerOrder (PowerSeries.order (φ a)) := by
  rw [CurveLocalOrder.fractionAddValuation_algebraMap, CurveLocalOrder.localAddValuation_apply,
    order_eq_addVal φ π hπ hφπ]
theorem integerOrder_eq_branch_order {E : Type*} [Field E] [Algebra A E] [IsFractionRing A E]
    (φ : A →+* PowerSeries C) (π : A) (hπ : Irreducible π)
    (hφπ : φ π = PowerSeries.X) {a : A} (ha : a ≠ 0) :
    WeightedCurveDegree.integerOrder (CurveLocalOrder.fractionAddValuation A E)
      (Units.mk0 (algebraMap A E a) ((map_ne_zero_iff _ (IsFractionRing.injective A E)).mpr ha)) =
        ((PowerSeries.order (φ a)).toNat : ℤ) := by
  rw [CurveLocalOrder.integerOrder_field_image_eq_length ha,
    ← order_eq_principal_colength φ π hπ hφπ ha]
variable [Algebra C A]
theorem algHom_order_eq_addVal (φ : A →ₐ[C] PowerSeries C) (π : A)
    (hπ : Irreducible π) (hφπ : φ π = PowerSeries.X) (a : A) :
    PowerSeries.order (φ a) = IsDiscreteValuationRing.addVal A a :=
  order_eq_addVal φ.toRingHom π hπ hφπ a
theorem algHom_injective (φ : A →ₐ[C] PowerSeries C) (π : A)
    (hπ : Irreducible π) (hφπ : φ π = PowerSeries.X) : Function.Injective φ :=
  injective φ.toRingHom π hπ hφπ
end PiExponent.DVRBranchOrder
end
end OAI
end

section -- OAI.NumberTheory.PiExponent.Jets.DVRBranch
namespace OAI
noncomputable section
namespace PiExponent.DVRBranch
open CurveLocalOrder
variable (C A : Type*) [Field C] [IsAlgClosed C] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Algebra C A]
    [Algebra.IsIntegral C (IsLocalRing.ResidueField A)]
public def residueCoefficientMap : A →ₐ[C] C where
  toRingHom := residueAugmentation C A
  commutes' := residueAugmentation_algebraMap C A
@[simp] theorem residueCoefficientMap_ker :
    RingHom.ker (residueCoefficientMap C A).toRingHom = IsLocalRing.maximalIdeal A := by
  ext a
  change (residueCoefficientEquiv C A).symm (IsLocalRing.residue A a) = 0 ↔
    a ∈ IsLocalRing.maximalIdeal A
  rw [map_eq_zero_iff _ (AlgEquiv.injective _)]
  exact IsLocalRing.residue_eq_zero_iff a
public def uniformizer : A := Classical.choose (IsDiscreteValuationRing.exists_irreducible A)
theorem uniformizer_irreducible : Irreducible (uniformizer A) :=
  Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible A)
theorem residueCoefficientMap_ker_span :
    RingHom.ker (residueCoefficientMap C A).toRingHom = Ideal.span {uniformizer A} := by
  rw [residueCoefficientMap_ker, (uniformizer_irreducible A).maximalIdeal_eq]
public def expansion : A →ₐ[C] PowerSeries C :=
  DVRBranchExpansion.expansionHom (residueCoefficientMap C A) (uniformizer A)
    (uniformizer_irreducible A).ne_zero (residueCoefficientMap_ker_span C A)
@[simp] theorem expansion_uniformizer : expansion C A (uniformizer A) = PowerSeries.X :=
  DVRBranchExpansion.expansionHom_uniformizer _ _ _ _
theorem expansion_order (a : A) :
    PowerSeries.order (expansion C A a) = IsDiscreteValuationRing.addVal A a :=
  DVRBranchOrder.algHom_order_eq_addVal (expansion C A) (uniformizer A)
    (uniformizer_irreducible A) (expansion_uniformizer C A) a
theorem expansion_injective : Function.Injective (expansion C A) :=
  DVRBranchOrder.algHom_injective (expansion C A) (uniformizer A)
    (uniformizer_irreducible A) (expansion_uniformizer C A)
@[simp] theorem expansion_constantCoeff (a : A) :
    PowerSeries.constantCoeff (expansion C A a) = residueAugmentation C A a :=
  DVRBranchExpansion.constantCoeff_expansionHom _ _ _ _ a
theorem expansion_order_eq_length {a : A} (ha : a ≠ 0) :
    PowerSeries.order (expansion C A a) = Module.length A (A ⧸ Ideal.span {a}) :=
  DVRBranchOrder.order_eq_principal_colength (expansion C A).toRingHom (uniformizer A)
    (uniformizer_irreducible A) (expansion_uniformizer C A) ha
end PiExponent.DVRBranch
end
end OAI
end

section -- OAI.NumberTheory.PiExponent.Jets.JetGeometry
namespace OAI
namespace PiExponent.JetGeometry
noncomputable section
open MvPowerSeries
variable {σ R : Type*} [CommRing R]
public def weightedIdeal (w : σ → ℕ) (N : ℕ) : Ideal (MvPowerSeries σ R) where
  carrier := {f | (N : ℕ∞) ≤ f.weightedOrder w}
  zero_mem' := by simp
  add_mem' hf hg := (le_min hf hg).trans (min_weightedOrder_le_add w)
  smul_mem' a f hf := by
    change (N : ℕ∞) ≤ weightedOrder w (a * f)
    exact hf.trans (le_add_self.trans (le_weightedOrder_mul w))
@[simp] theorem mem_weightedIdeal (w : σ → ℕ) (N : ℕ)
    (f : MvPowerSeries σ R) :
    f ∈ weightedIdeal w N ↔ (N : ℕ∞) ≤ f.weightedOrder w := Iff.rfl
theorem mem_weightedIdeal_iff (w : σ → ℕ) (N : ℕ)
    (f : MvPowerSeries σ R) :
    f ∈ weightedIdeal w N ↔ ∀ d, Finsupp.weight w d < N → coeff d f = 0 := by
  constructor
  · intro hf d hd
    have hd' : (Finsupp.weight w d : ℕ∞) < (N : ℕ∞) := by exact_mod_cast hd
    exact coeff_eq_zero_of_lt_weightedOrder w (hd'.trans_le hf)
  · intro hf
    exact nat_le_weightedOrder w hf
theorem weightedIdeal_mul_le (w : σ → ℕ) (M N : ℕ) :
    (weightedIdeal w M : Ideal (MvPowerSeries σ R)) * weightedIdeal w N ≤
      weightedIdeal w (M + N) := by
  apply Ideal.mul_le.mpr
  intro f hf g hg
  change ((M + N : ℕ) : ℕ∞) ≤ weightedOrder w (f * g)
  rw [Nat.cast_add]
  exact (add_le_add hf hg).trans (le_weightedOrder_mul w)
theorem ideal_pow_le_weightedIdeal (w : σ → ℕ) (I : Ideal (MvPowerSeries σ R))
    (R₀ : ℕ) (hI : I ≤ weightedIdeal w R₀) (n : ℕ) :
    I ^ n ≤ weightedIdeal w (n * R₀) := by
  induction n with
  | zero =>
      intro f hf
      change ((0 * R₀ : ℕ) : ℕ∞) ≤ weightedOrder w f
      simp
  | succ n ih =>
      rw [pow_succ, Nat.succ_mul]
      apply Ideal.mul_le.mpr
      intro f hf g hg
      exact (Ideal.mul_le.mp (weightedIdeal_mul_le w (n * R₀) R₀)) f (ih hf) g (hI hg)
public def coordinatePowerIdeal (e : σ → ℕ) : Ideal (MvPowerSeries σ R) :=
  Ideal.span (Set.range (fun i => (X i : MvPowerSeries σ R) ^ e i))
theorem X_pow_mem_weightedIdeal (w e : σ → ℕ) (R₀ : ℕ)
    (he : ∀ i, R₀ ≤ e i * w i) (i : σ) :
    (X i : MvPowerSeries σ R) ^ e i ∈ weightedIdeal w R₀ := by
  classical
  apply (mem_weightedIdeal_iff w R₀ _).mpr
  intro d hd
  rw [coeff_X_pow]
  split_ifs with h
  · subst d
    have hweight : Finsupp.weight w (Finsupp.single i (e i)) = e i * w i := by
      simp [Finsupp.weight]
    rw [hweight] at hd
    exact False.elim ((not_lt_of_ge (he i)) hd)
  · rfl
theorem coordinatePowerIdeal_pow_le (w e : σ → ℕ) (R₀ : ℕ)
    (he : ∀ i, R₀ ≤ e i * w i) (n : ℕ) :
    (coordinatePowerIdeal e : Ideal (MvPowerSeries σ R)) ^ n ≤
      weightedIdeal w (n * R₀) := by
  apply ideal_pow_le_weightedIdeal w _ R₀ _ n
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact X_pow_mem_weightedIdeal w e R₀ he i
theorem quotient_surjective_of_le {A α : Type*} [CommRing A]
    (I J : Ideal A) (hIJ : I ≤ J) (f : α → A)
    (hf : Function.Surjective (fun a => Ideal.Quotient.mk I (f a))) :
    Function.Surjective (fun a => Ideal.Quotient.mk J (f a)) := by
  intro y
  obtain ⟨x, hx⟩ := Ideal.Quotient.factor_surjective hIJ y
  obtain ⟨a, ha⟩ := hf x
  refine ⟨a, ?_⟩
  rw [← hx, ← ha]
  exact (Ideal.Quotient.factor_mk hIJ (f a)).symm
public def CoefficientPacket (w : σ → ℕ) (N : ℕ) :=
  {d : σ →₀ ℕ // Finsupp.weight w d < N} → R
public def coefficientPacket (w : σ → ℕ) (N : ℕ) (f : MvPowerSeries σ R) :
    CoefficientPacket (R := R) w N := fun d => coeff d.val f
theorem coefficientPacket_surjective_of_quotient {α : Type*}
    (w : σ → ℕ) (N : ℕ) (I : Ideal (MvPowerSeries σ R))
    (hI : I ≤ weightedIdeal w N) (f : α → MvPowerSeries σ R)
    (hf : Function.Surjective (fun a => Ideal.Quotient.mk I (f a))) :
    Function.Surjective (fun a => coefficientPacket w N (f a)) := by
  classical
  intro packet
  let F : MvPowerSeries σ R := fun d =>
    if hd : Finsupp.weight w d < N then packet ⟨d, hd⟩ else 0
  obtain ⟨a, ha⟩ := hf (Ideal.Quotient.mk I F)
  have hdiff : f a - F ∈ weightedIdeal w N :=
    hI (Ideal.Quotient.eq.mp ha)
  refine ⟨a, ?_⟩
  funext d
  have hzero := (mem_weightedIdeal_iff w N (f a - F)).mp hdiff d.val d.property
  rw [map_sub, sub_eq_zero] at hzero
  change coeff d.val (f a) = packet d
  rw [hzero]
  change (if hd : Finsupp.weight w d.val < N then packet ⟨d.val, hd⟩ else 0) = packet d
  simp only [dif_pos d.property]
theorem coefficientPacket_surjective_of_coordinatePowerIdeal {α : Type*}
    (w e : σ → ℕ) (R₀ : ℕ) (he : ∀ i, R₀ ≤ e i * w i)
    (n : ℕ) (f : α → MvPowerSeries σ R)
    (hf : Function.Surjective (fun a =>
      Ideal.Quotient.mk ((coordinatePowerIdeal e : Ideal (MvPowerSeries σ R)) ^ n) (f a))) :
    Function.Surjective (fun a => coefficientPacket w (n * R₀) (f a)) :=
  coefficientPacket_surjective_of_quotient w (n * R₀) _
    (coordinatePowerIdeal_pow_le w e R₀ he n) f hf
theorem rational_weight_nonneg (v : σ → ℚ) (hv : ∀ i, 0 ≤ v i)
    (d : σ →₀ ℕ) : 0 ≤ Finsupp.weight v d := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonneg (fun i _ => nsmul_nonneg (hv i) (d i))
public def rationalWeightedIdeal (v : σ → ℚ) (hv : ∀ i, 0 ≤ v i) (H : ℚ) :
    Ideal (MvPowerSeries σ R) where
  carrier := {f | ∀ d, Finsupp.weight v d < H → coeff d f = 0}
  zero_mem' := by simp
  add_mem' hf hg := by
    intro d hd
    rw [map_add, hf d hd, hg d hd, add_zero]
  smul_mem' a f hf := by
    classical
    intro d hd
    change coeff d (a * f) = 0
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro ij hij
    have he : ij.1 + ij.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have hw : Finsupp.weight v ij.2 ≤ Finsupp.weight v d := by
      rw [← he, map_add]
      exact le_add_of_nonneg_left (rational_weight_nonneg v hv ij.1)
    rw [hf ij.2 (hw.trans_lt hd), mul_zero]
@[simp] theorem mem_rationalWeightedIdeal (v : σ → ℚ) (hv : ∀ i, 0 ≤ v i)
    (H : ℚ) (f : MvPowerSeries σ R) :
    f ∈ rationalWeightedIdeal v hv H ↔
      ∀ d, Finsupp.weight v d < H → coeff d f = 0 := Iff.rfl
theorem rationalWeightedIdeal_mul_le (v : σ → ℚ) (hv : ∀ i, 0 ≤ v i) (H K : ℚ) :
    (rationalWeightedIdeal v hv H : Ideal (MvPowerSeries σ R)) *
      rationalWeightedIdeal v hv K ≤ rationalWeightedIdeal v hv (H + K) := by
  classical
  apply Ideal.mul_le.mpr
  intro f hf g hg d hd
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  have he : ij.1 + ij.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  by_cases hfirst : Finsupp.weight v ij.1 < H
  · rw [hf ij.1 hfirst, zero_mul]
  · have hsecond : Finsupp.weight v ij.2 < K := by
      apply lt_of_not_ge
      intro hsecond
      have hsum := add_le_add (le_of_not_gt hfirst) hsecond
      rw [← map_add, he] at hsum
      exact (not_le_of_gt hd) hsum
    rw [hg ij.2 hsecond, mul_zero]
theorem ideal_pow_le_rationalWeightedIdeal (v : σ → ℚ) (hv : ∀ i, 0 ≤ v i)
    (I : Ideal (MvPowerSeries σ R)) (H : ℚ)
    (hI : I ≤ rationalWeightedIdeal v hv H) (n : ℕ) :
    I ^ n ≤ rationalWeightedIdeal v hv (n * H) := by
  induction n with
  | zero =>
      intro f hf d hd
      have hzero := rational_weight_nonneg v hv d
      simp only [Nat.cast_zero, zero_mul] at hd
      exact False.elim ((not_lt_of_ge hzero) hd)
  | succ n ih =>
      rw [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      apply Ideal.mul_le.mpr
      intro f hf g hg
      exact (Ideal.mul_le.mp (rationalWeightedIdeal_mul_le v hv (n * H) H))
        f (ih hf) g (hI hg)
theorem coordinatePowerIdeal_pow_le_rational (v : σ → ℚ) (hv : ∀ i, 0 ≤ v i)
    (e : σ → ℕ) (H : ℚ) (he : ∀ i, H ≤ (e i : ℚ) * v i) (n : ℕ) :
    (coordinatePowerIdeal e : Ideal (MvPowerSeries σ R)) ^ n ≤
      rationalWeightedIdeal v hv (n * H) := by
  classical
  apply ideal_pow_le_rationalWeightedIdeal v hv _ H _ n
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩ d hd
  rw [coeff_X_pow]
  split_ifs with h
  · subst d
    rw [Finsupp.weight_single, nsmul_eq_mul] at hd
    exact False.elim ((not_lt_of_ge (he i)) hd)
  · rfl
public def RationalCoefficientPacket (v : σ → ℚ) (H : ℚ) :=
  {d : σ →₀ ℕ // Finsupp.weight v d < H} → R
public def rationalCoefficientPacket (v : σ → ℚ) (H : ℚ) (f : MvPowerSeries σ R) :
    RationalCoefficientPacket (R := R) v H := fun d => coeff d.val f
theorem rationalCoefficientPacket_surjective_of_coordinatePowerIdeal {α : Type*}
    (v : σ → ℚ) (hv : ∀ i, 0 ≤ v i) (e : σ → ℕ) (H : ℚ)
    (he : ∀ i, H ≤ (e i : ℚ) * v i) (n : ℕ)
    (f : α → MvPowerSeries σ R)
    (hf : Function.Surjective (fun a =>
      Ideal.Quotient.mk ((coordinatePowerIdeal e : Ideal (MvPowerSeries σ R)) ^ n) (f a))) :
    Function.Surjective (fun a => rationalCoefficientPacket v (n * H) (f a)) := by
  classical
  intro packet
  let F : MvPowerSeries σ R := fun d =>
    if hd : Finsupp.weight v d < n * H then packet ⟨d, hd⟩ else 0
  obtain ⟨a, ha⟩ := hf (Ideal.Quotient.mk _ F)
  have hdiff : f a - F ∈ rationalWeightedIdeal v hv (n * H) :=
    coordinatePowerIdeal_pow_le_rational v hv e H he n (Ideal.Quotient.eq.mp ha)
  refine ⟨a, ?_⟩
  funext d
  have hzero := hdiff d.val d.property
  rw [map_sub, sub_eq_zero] at hzero
  change coeff d.val (f a) = packet d
  rw [hzero]
  change (if hd : Finsupp.weight v d.val < n * H then packet ⟨d.val, hd⟩ else 0) = packet d
  simp only [dif_pos d.property]
theorem rationalCoefficientPackets_surjective_of_coordinatePowerIdeal {α J : Type*}
    (v : σ → ℚ) (hv : ∀ i, 0 ≤ v i) (e : σ → ℕ) (H : ℚ)
    (he : ∀ i, H ≤ (e i : ℚ) * v i) (n : ℕ)
    (f : α → J → MvPowerSeries σ R)
    (hf : Function.Surjective (fun a j =>
      Ideal.Quotient.mk ((coordinatePowerIdeal e : Ideal (MvPowerSeries σ R)) ^ n) (f a j))) :
    Function.Surjective (fun a j => rationalCoefficientPacket v (n * H) (f a j)) := by
  classical
  intro packets
  let F : J → MvPowerSeries σ R := fun j d =>
    if hd : Finsupp.weight v d < n * H then packets j ⟨d, hd⟩ else 0
  obtain ⟨a, ha⟩ := hf (fun j => Ideal.Quotient.mk _ (F j))
  refine ⟨a, ?_⟩
  funext j d
  have hdiff : f a j - F j ∈ rationalWeightedIdeal v hv (n * H) :=
    coordinatePowerIdeal_pow_le_rational v hv e H he n
      (Ideal.Quotient.eq.mp (congrFun ha j))
  have hzero := hdiff d.val d.property
  rw [map_sub, sub_eq_zero] at hzero
  change coeff d.val (f a j) = packets j d
  rw [hzero]
  change (if hd : Finsupp.weight v d.val < n * H then packets j ⟨d.val, hd⟩ else 0) = packets j d
  simp only [dif_pos d.property]
end
end PiExponent.JetGeometry
end OAI
end

section -- OAI.NumberTheory.PiExponent.Jets.FormalBranchOrderRational
namespace OAI
noncomputable section
namespace PiExponent.FormalBranchOrder
open MvPowerSeries
variable {σ τ R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
theorem rational_weight_le_of_contact
    (v : σ → ℚ) (μ : ℚ) (a : σ → MvPowerSeries τ S)
    (hcontact : ∀ i (k : ℕ), (a i).order = (k : ℕ∞) → μ * v i ≤ (k : ℚ))
    (d : σ →₀ ℕ) (n : ℕ)
    (hbound : d.weight (order ∘ a) ≤ (n : ℕ∞)) :
    μ * d.weight v ≤ (n : ℚ) := by
  classical
  have hfinite : ∀ i ∈ d.support, (a i).order ≠ ⊤ := by
    intro i hi
    apply ne_top_of_le_ne_top (by simp : (n : ℕ∞) ≠ ⊤)
    exact (Finsupp.le_weight_of_ne_zero' (order ∘ a)
      (Finsupp.mem_support_iff.mp hi)).trans hbound
  have hsum :
      ((∑ i ∈ d.support, d i * (a i).order.toNat : ℕ) : ℕ∞) =
        d.weight (order ∘ a) := by
    simp only [Nat.cast_sum, Nat.cast_mul, Finsupp.weight_apply,
      Finsupp.sum, Function.comp_apply, nsmul_eq_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [ENat.natCast_toNat (hfinite i hi)]
  have hnat : (∑ i ∈ d.support, d i * (a i).order.toNat : ℕ) ≤ n := by
    exact_mod_cast hsum.symm ▸ hbound
  calc
    μ * d.weight v = ∑ i ∈ d.support, (d i : ℚ) * (μ * v i) := by
      simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ ≤ ∑ i ∈ d.support, (d i : ℚ) * ((a i).order.toNat : ℚ) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left
        (hcontact i _ (ENat.natCast_toNat (hfinite i hi)).symm) (by positivity)
    _ ≤ (n : ℚ) := by exact_mod_cast hnat
theorem rational_order_subst_of_jet_vanishing
    (v : σ → ℚ) (μ H : ℚ) (hμ : 0 ≤ μ)
    (f : MvPowerSeries σ R) (a : σ → MvPowerSeries τ S)
    (ha : HasSubst a)
    (hjet : ∀ d : σ →₀ ℕ, d.weight v < H → coeff d f = 0)
    (hcontact : ∀ i (k : ℕ), (a i).order = (k : ℕ∞) → μ * v i ≤ (k : ℚ)) :
    (⌈μ * H⌉₊ : ℕ∞) ≤ (f.subst a).order := by
  classical
  by_cases htop : (f.subst a).order = ⊤
  · rw [htop]
    exact le_top
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
  rw [← hn, ENat.natCast_le_natCast, Nat.ceil_le]
  obtain ⟨d, hd⟩ := ENat.exists_eq_iInf
    (fun d : σ →₀ ℕ => ⨅ _ : coeff d f ≠ 0, d.weight (order ∘ a))
  have hbound : (⨅ _ : coeff d f ≠ 0, d.weight (order ∘ a)) ≤ (n : ℕ∞) :=
    hd.le.trans ((le_weightedOrder_subst (fun _ : τ => 1) ha f).trans hn.ge)
  have hdne : coeff d f ≠ 0 := by
    intro he
    simp [he] at hbound
  have hbound' : d.weight (order ∘ a) ≤ (n : ℕ∞) := by
    simpa [hdne] using hbound
  have hH : H ≤ d.weight v := by
    by_contra! h
    exact hdne (hjet d h)
  exact (mul_le_mul_of_nonneg_left hH hμ).trans
    (rational_weight_le_of_contact v μ a hcontact d n hbound')
theorem rational_order_subst_of_mem_weightedIdeal
    (v : σ → ℚ) (hv : ∀ i, 0 ≤ v i) (μ H : ℚ) (hμ : 0 ≤ μ)
    (f : MvPowerSeries σ R) (a : σ → MvPowerSeries τ S)
    (ha : HasSubst a) (hf : f ∈ JetGeometry.rationalWeightedIdeal v hv H)
    (hcontact : ∀ i (k : ℕ), (a i).order = (k : ℕ∞) → μ * v i ≤ (k : ℚ)) :
    (⌈μ * H⌉₊ : ℕ∞) ≤ (f.subst a).order :=
  rational_order_subst_of_jet_vanishing v μ H hμ f a ha hf hcontact
theorem hasSubst_of_positive_rational_contact [Finite σ]
    (v : σ → ℚ) (hv : ∀ i, 0 < v i) (μ : ℚ) (hμ : 0 < μ)
    (a : σ → MvPowerSeries τ S)
    (hcontact : ∀ i (k : ℕ), (a i).order = (k : ℕ∞) → μ * v i ≤ (k : ℚ)) :
    HasSubst a := by
  apply hasSubst_of_constantCoeff_zero
  intro i
  apply order_ne_zero_iff_constCoeff_eq_zero.mp
  intro hz
  have h := hcontact i 0 hz
  have hp := mul_pos hμ (hv i)
  norm_num at h
  exact (not_le_of_gt hp) h
theorem rational_powerSeries_order_subst_of_mem_weightedIdeal
    (v : σ → ℚ) (hv : ∀ i, 0 ≤ v i) (μ H : ℚ) (hμ : 0 ≤ μ)
    (f : MvPowerSeries σ R) (a : σ → PowerSeries S)
    (ha : HasSubst a) (hf : f ∈ JetGeometry.rationalWeightedIdeal v hv H)
    (hcontact : ∀ i (k : ℕ), (a i).order = (k : ℕ∞) → μ * v i ≤ (k : ℚ)) :
    (⌈μ * H⌉₊ : ℕ∞) ≤ PowerSeries.order (f.subst a) := by
  simp only [PowerSeries.order_eq_order] at hcontact ⊢
  exact rational_order_subst_of_mem_weightedIdeal v hv μ H hμ f a ha hf hcontact
theorem rational_mul_cutoff_le_order_toNat
    (v : σ → ℚ) (hv : ∀ i, 0 ≤ v i) (μ H : ℚ) (hμ : 0 ≤ μ)
    (f : MvPowerSeries σ R) (a : σ → MvPowerSeries τ S)
    (ha : HasSubst a) (hf : f ∈ JetGeometry.rationalWeightedIdeal v hv H)
    (hcontact : ∀ i (k : ℕ), (a i).order = (k : ℕ∞) → μ * v i ≤ (k : ℚ))
    (hne : f.subst a ≠ 0) :
    μ * H ≤ ((f.subst a).order.toNat : ℚ) := by
  have h := rational_order_subst_of_mem_weightedIdeal v hv μ H hμ f a ha hf hcontact
  have hn : (f.subst a).order ≠ ⊤ := order_eq_top_iff.not.mpr hne
  have hh := ENat.toNat_le_toNat h hn
  have hh' : ⌈μ * H⌉₊ ≤ (f.subst a).order.toNat := by simpa using hh
  exact Nat.ceil_le.mp hh'
end PiExponent.FormalBranchOrder
end
end OAI
end

section -- OAI.NumberTheory.PiExponent.Jets.BranchContact
namespace OAI
noncomputable section
namespace PiExponent.BranchContact
variable {ι : Type*} [Fintype ι]
public def active (a : ι → PowerSeries ℂ) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => a i ≠ 0)
@[simp] theorem mem_active (a : ι → PowerSeries ℂ) (i : ι) :
    i ∈ active a ↔ a i ≠ 0 := by
  classical
  simp [active]
theorem active_nonempty (a : ι → PowerSeries ℂ) (hne : ∃ i, a i ≠ 0) :
    (active a).Nonempty := by
  obtain ⟨i,hi⟩ := hne
  exact ⟨i,(mem_active a i).mpr hi⟩
public def contact (v : ι → ℚ) (a : ι → PowerSeries ℂ) (hne : ∃ i, a i ≠ 0) : ℚ :=
  (active a).inf' (active_nonempty a hne) (fun i => ((a i).order.toNat : ℚ) / v i)
theorem contact_le (v : ι → ℚ) (a : ι → PowerSeries ℂ) (hne : ∃ i, a i ≠ 0)
    (i : ι) (hi : a i ≠ 0) :
    contact v a hne ≤ ((a i).order.toNat : ℚ) / v i :=
  Finset.inf'_le _ ((mem_active a i).mpr hi)
theorem exists_attains (v : ι → ℚ) (a : ι → PowerSeries ℂ) (hne : ∃ i, a i ≠ 0) :
    ∃ i, a i ≠ 0 ∧ contact v a hne = ((a i).order.toNat : ℚ) / v i := by
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_inf' (active_nonempty a hne)
    (fun i => ((a i).order.toNat : ℚ) / v i)
  exact ⟨i,(mem_active a i).mp hi,he⟩
theorem contact_pos (v : ι → ℚ) (hv : ∀ i, 0 < v i)
    (a : ι → PowerSeries ℂ) (hne : ∃ i, a i ≠ 0)
    (hc : ∀ i, PowerSeries.constantCoeff (a i) = 0) : 0 < contact v a hne := by
  obtain ⟨i,hi,he⟩ := exists_attains v a hne
  rw [he]
  apply div_pos _ (hv i)
  have horder := PowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr (hc i)
  rw [← PowerSeries.coe_toNat_order hi] at horder
  have hnat : 1 ≤ (a i).order.toNat := by exact_mod_cast horder
  exact_mod_cast (show 0 < (a i).order.toNat by omega)
theorem contact_bound (v : ι → ℚ) (hv : ∀ i, 0 < v i)
    (a : ι → PowerSeries ℂ) (hne : ∃ i, a i ≠ 0) (i : ι) (k : ℕ)
    (hk : (a i).order = (k : ℕ∞)) : contact v a hne * v i ≤ (k : ℚ) := by
  have hi : a i ≠ 0 := by
    intro hz
    simp [hz] at hk
  have hnat : (a i).order.toNat = k := by simpa using congrArg ENat.toNat hk
  exact hnat ▸ (le_div_iff₀ (hv i)).mp (contact_le v a hne i hi)
theorem le_contact (v : ι → ℚ) (hv : ∀ i, 0 < v i)
    (a : ι → PowerSeries ℂ) (hne : ∃ i, a i ≠ 0) (μ : ℚ)
    (hμ : ∀ i (k : ℕ), (a i).order = (k : ℕ∞) → μ * v i ≤ (k : ℚ)) :
    μ ≤ contact v a hne := by
  apply Finset.le_inf'
  intro i hi
  apply (le_div_iff₀ (hv i)).mpr
  exact hμ i _ (PowerSeries.coe_toNat_order ((mem_active a i).mp hi)).symm
theorem order_add_lower (B : ℚ) (f g : PowerSeries ℂ)
    (hf : ∀ k : ℕ, f.order = (k : ℕ∞) → B ≤ (k : ℚ))
    (hg : ∀ k : ℕ, g.order = (k : ℕ∞) → B ≤ (k : ℚ))
    (k : ℕ) (hk : (f + g).order = (k : ℕ∞)) : B ≤ (k : ℚ) := by
  have hmin : min f.order g.order ≤ (k : ℕ∞) :=
    (PowerSeries.min_order_le_order_add f g).trans hk.le
  rcases min_le_iff.mp hmin with h | h
  · have hn : f.order ≠ ⊤ := ne_top_of_le_ne_top (by simp) h
    have he := ENat.natCast_toNat hn
    have hb := hf f.order.toNat he.symm
    have hnat : f.order.toNat ≤ k := by
      exact_mod_cast he.symm ▸ h
    exact hb.trans (by exact_mod_cast hnat)
  · have hn : g.order ≠ ⊤ := ne_top_of_le_ne_top (by simp) h
    have he := ENat.natCast_toNat hn
    have hb := hg g.order.toNat he.symm
    have hnat : g.order.toNat ≤ k := by
      exact_mod_cast he.symm ▸ h
    exact hb.trans (by exact_mod_cast hnat)
theorem exists_attaining_add (v : ι → ℚ) (hv : ∀ i, 0 < v i)
    (a t : ι → PowerSeries ℂ) (hne : ∃ i, a i ≠ 0)
    (ht : ∀ i (k : ℕ), (t i).order = (k : ℕ∞) → contact v a hne * v i < (k : ℚ)) :
    ∃ i, a i + t i ≠ 0 ∧ (a i + t i).order = (a i).order ∧
      contact v a hne = ((a i + t i).order.toNat : ℚ) / v i := by
  obtain ⟨i,hi,he⟩ := exists_attains v a hne
  have heq : contact v a hne * v i = ((a i).order.toNat : ℚ) :=
    (eq_div_iff (ne_of_gt (hv i))).mp he
  have hord : (a i).order < (t i).order := by
    by_cases hzero : t i = 0
    · simpa [hzero] using PowerSeries.order_finite_iff_ne_zero.mpr hi
    · have ht' := ht i (t i).order.toNat (PowerSeries.coe_toNat_order hzero).symm
      rw [heq] at ht'
      have hnat : (a i).order.toNat < (t i).order.toNat := by exact_mod_cast ht'
      rw [← PowerSeries.coe_toNat_order hi, ← PowerSeries.coe_toNat_order hzero]
      exact_mod_cast hnat
  have hsum : (a i + t i).order = (a i).order := by
    rw [PowerSeries.order_add_of_order_ne _ _ hord.ne, inf_eq_left.mpr hord.le]
  have hne' : a i + t i ≠ 0 := by
    intro hz
    have hh := PowerSeries.order_eq_top.mpr hz
    rw [hsum] at hh
    exact hi (PowerSeries.order_eq_top.mp hh)
  exact ⟨i,hne',hsum,hsum ▸ he⟩
theorem add_not_all_zero (v : ι → ℚ) (hv : ∀ i, 0 < v i)
    (a t : ι → PowerSeries ℂ) (hne : ∃ i, a i ≠ 0)
    (ht : ∀ i (k : ℕ), (t i).order = (k : ℕ∞) → contact v a hne * v i < (k : ℚ)) :
    ∃ i, a i + t i ≠ 0 := by
  obtain ⟨i,hi,_⟩ := exists_attaining_add v hv a t hne ht
  exact ⟨i,hi⟩
theorem contact_add_high_tail (v : ι → ℚ) (hv : ∀ i, 0 < v i)
    (a t : ι → PowerSeries ℂ) (hne : ∃ i, a i ≠ 0)
    (ht : ∀ i (k : ℕ), (t i).order = (k : ℕ∞) → contact v a hne * v i < (k : ℚ)) :
    contact v (fun i => a i + t i) (add_not_all_zero v hv a t hne ht) = contact v a hne := by
  apply le_antisymm
  · obtain ⟨i,hi,horder,he⟩ := exists_attaining_add v hv a t hne ht
    exact (contact_le v _ _ i hi).trans_eq he.symm
  · apply le_contact v hv _ _
    intro i k hk
    exact order_add_lower _ (a i) (t i) (contact_bound v hv a hne i)
      (fun n hn => (ht i n hn).le) k hk
end PiExponent.BranchContact
end
end OAI
end

section -- OAI.NumberTheory.PiExponent.Jets.FormalJetDerivatives
namespace OAI
noncomputable section
namespace PiExponent.FormalJetDerivatives
open MvPowerSeries
open PiExponent.JetGeometry
variable {σ R : Type*} [CommRing R]
theorem pderiv_mem_rationalWeightedIdeal (v : σ → ℚ) (hv : ∀ i, 0 ≤ v i)
    (H : ℚ) (f : MvPowerSeries σ R)
    (hf : f ∈ rationalWeightedIdeal v hv H) (i : σ) :
    pderiv R i f ∈ rationalWeightedIdeal v hv (H - v i) := by
  intro d hd
  rw [coeff_pderiv, hf, zero_mul]
  rw [map_add, Finsupp.weight_single, one_nsmul]
  linarith
theorem mul_pderiv_mem_rationalWeightedIdeal (v : σ → ℚ) (hv : ∀ i, 0 ≤ v i)
    (H : ℚ) (f g : MvPowerSeries σ R)
    (hf : f ∈ rationalWeightedIdeal v hv H) (i : σ) :
    g * pderiv R i f ∈ rationalWeightedIdeal v hv (H - v i) :=
  (rationalWeightedIdeal v hv (H - v i)).mul_mem_left g
    (pderiv_mem_rationalWeightedIdeal v hv H f hf i)
public def jetFrame (m : ℕ) (i : Fin (m + 1)) :
    Derivation R (MvPowerSeries (Fin (m + 1)) R) (MvPowerSeries (Fin (m + 1)) R) :=
  if i = 0 then (1 + X (0 : Fin (m + 1)) : MvPowerSeries (Fin (m+1)) R) • pderiv R 0 else pderiv R i
@[simp] theorem jetFrame_zero (m : ℕ) (f : MvPowerSeries (Fin (m + 1)) R) :
    jetFrame m 0 f = (1 + X 0) * pderiv R 0 f := by
  simp [jetFrame, Derivation.smul_apply, smul_eq_mul]
@[simp] theorem jetFrame_pos (m : ℕ) (i : Fin (m + 1)) (hi : i ≠ 0)
    (f : MvPowerSeries (Fin (m + 1)) R) : jetFrame m i f = pderiv R i f := by
  simp [jetFrame, hi]
theorem jetFrame_mem_rationalWeightedIdeal {m : ℕ}
    (v : Fin (m + 1) → ℚ) (hv : ∀ i, 0 ≤ v i)
    (H : ℚ) (f : MvPowerSeries (Fin (m + 1)) R)
    (hf : f ∈ rationalWeightedIdeal v hv H) (i : Fin (m + 1)) :
    jetFrame m i f ∈ rationalWeightedIdeal v hv (H - v i) := by
  by_cases hi : i = 0
  · subst i
    rw [jetFrame_zero]
    exact mul_pderiv_mem_rationalWeightedIdeal v hv H f (1 + X 0) hf 0
  · rw [jetFrame_pos m i hi]
    exact pderiv_mem_rationalWeightedIdeal v hv H f hf i
public def jetFrameWord (m : ℕ) (word : List (Fin (m + 1)))
    (f : MvPowerSeries (Fin (m + 1)) R) : MvPowerSeries (Fin (m + 1)) R :=
  word.foldr (fun i g => jetFrame m i g) f
theorem jetFrameWord_mem_rationalWeightedIdeal {m : ℕ}
    (v : Fin (m + 1) → ℚ) (hv : ∀ i, 0 ≤ v i)
    (H : ℚ) (f : MvPowerSeries (Fin (m + 1)) R)
    (hf : f ∈ rationalWeightedIdeal v hv H) (word : List (Fin (m + 1))) :
    jetFrameWord m word f ∈ rationalWeightedIdeal v hv (H - (word.map v).sum) := by
  induction word with
  | nil => simpa [jetFrameWord] using hf
  | cons i word ih =>
    have hh := jetFrame_mem_rationalWeightedIdeal v hv
      (H - (word.map v).sum) (jetFrameWord m word f) ih i
    simpa only [jetFrameWord, List.foldr_cons, List.map_cons, List.sum_cons,
      sub_sub, add_comm] using hh
end PiExponent.FormalJetDerivatives
end
end OAI
end

section -- OAI.NumberTheory.PiExponent.Jets.OrdinaryDerivativeIdeals
namespace OAI
noncomputable section
namespace PiExponent.OrdinaryDerivatives
open scoped BigOperators
open DerivativeIdeals
public abbrev Polynomial (n : ℕ) := MvPolynomial (Fin n) ℂ
public def partialFrame (n : ℕ) (i : Fin n) : Derivation ℚ (Polynomial n) (Polynomial n) :=
  (MvPolynomial.pderiv i).restrictScalars ℚ
@[simp] theorem partialFrame_apply (n : ℕ) (i : Fin n) (p : Polynomial n) :
    partialFrame n i p = MvPolynomial.pderiv i p := rfl
theorem partialFrame_commute (n : ℕ) (i j : Fin n) :
    Commute (partialFrame n i).toLinearMap (partialFrame n j).toLinearMap := by
  apply LinearMap.ext
  intro p
  change MvPolynomial.pderiv i (MvPolynomial.pderiv j p) =
    MvPolynomial.pderiv j (MvPolynomial.pderiv i p)
  by_cases hij : i = j
  · subst j
    rfl
  · apply MvPolynomial.ext
    intro d
    simp only [MvPolynomial.coeff_pderiv, Finsupp.add_apply,
      Finsupp.single_apply, if_neg hij, if_neg (Ne.symm hij), add_zero]
    rw [show d + Finsupp.single i 1 + Finsupp.single j 1 =
      d + Finsupp.single j 1 + Finsupp.single i 1 by ac_rfl]
    ring
public def word (n : ℕ) (l : List (Fin n)) (p : Polynomial n) : Polynomial n :=
  wordDerivative (partialFrame n) l p
@[simp] theorem word_nil (n : ℕ) (p : Polynomial n) : word n [] p = p := rfl
@[simp] theorem word_cons (n : ℕ) (i : Fin n) (l : List (Fin n)) (p : Polynomial n) :
    word n (i :: l) p = MvPolynomial.pderiv i (word n l p) := rfl
public def ideal (n : ℕ) (cost : Fin n → ℝ) (bound : ℝ) (p : Polynomial n) : Ideal (Polynomial n) :=
  derivativeIdeal (partialFrame n) cost bound p
theorem supportBound_pderiv {n : ℕ} (W : Fin n → ℝ) (N : ℝ)
    (p : Polynomial n) (hp : WeightedSliceDegree.SupportBound W N p) (i : Fin n) :
    WeightedSliceDegree.SupportBound W (N - W i) (MvPolynomial.pderiv i p) := by
  intro d hd
  have hshift : d + Finsupp.single i 1 ∈ p.support := by
    apply MvPolynomial.mem_support_iff.mpr
    intro hz
    have hh := MvPolynomial.mem_support_iff.mp hd
    apply hh
    rw [MvPolynomial.coeff_pderiv, hz, zero_mul]
  apply (le_sub_iff_add_le).mpr
  have h := hp _ hshift
  simpa only [map_add, Finsupp.weight_single, one_smul] using h
theorem supportBound_word {n : ℕ} (W : Fin n → ℝ) (N : ℝ)
    (p : Polynomial n) (hp : WeightedSliceDegree.SupportBound W N p)
    (hW : ∀ i, 0 ≤ W i) (l : List (Fin n)) :
    WeightedSliceDegree.SupportBound W N (word n l p) := by
  induction l with
  | nil => exact hp
  | cons i l ih =>
    exact (supportBound_pderiv W N (word n l p) ih i).mono (sub_le_self N (hW i))
public abbrev BoundedWords {n : ℕ} (cost : Fin n → ℝ) (bound : ℝ) :=
  {l : List (Fin n) // wordCost cost l ≤ bound}
public def equations {n : ℕ} (cost : Fin n → ℝ) (bound : ℝ) (p : Polynomial n) :
    BoundedWords cost bound → Polynomial n := fun l => word n l.1 p
theorem span_equations {n : ℕ} (cost : Fin n → ℝ) (bound : ℝ) (p : Polynomial n) :
    Ideal.span (Set.range (equations cost bound p)) = ideal n cost bound p := by
  unfold ideal derivativeIdeal
  congr 1
  ext g
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨l.1, l.2, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨⟨l, hl⟩, rfl⟩
theorem equation_supportBound {n : ℕ} (cost W : Fin n → ℝ) (bound N : ℝ)
    (p : Polynomial n) (hp : WeightedSliceDegree.SupportBound W N p)
    (hW : ∀ i, 0 ≤ W i) (l : BoundedWords cost bound) :
    WeightedSliceDegree.SupportBound W N (equations cost bound p l) :=
  supportBound_word W N p hp hW l.1
theorem exists_persistent_component {n : ℕ}
    (cost : Fin n → ℝ) (hcost : ∀ i, 0 ≤ cost i)
    (delta : ℝ) (hdelta : 0 ≤ delta) (p : Polynomial n) (hp : p ≠ 0)
    (d : ℕ) (P : Ideal (Polynomial n)) (hP : P.IsPrime) (hheight : P.height ≤ d)
    (hvanish : ∀ l : List (Fin n), wordCost cost l ≤ ((d : ℝ) + 2) * delta → word n l p ∈ P) :
    ∃ r < d + 2, ∃ Q : Ideal (Polynomial n),
      Q ∈ (ideal n cost ((r : ℝ) * delta) p).minimalPrimes ∧
      Q ∈ (ideal n cost (((r : ℝ) + 1) * delta) p).minimalPrimes ∧
      Q ≤ P ∧ 1 ≤ Q.height ∧ Q.height ≤ d ∧
      ∀ g ∈ ideal n cost ((r : ℝ) * delta) p,
        ∀ l : List (Fin n), wordCost cost l ≤ delta → word n l g ∈ Q :=
  exists_persistent_derivative_component (partialFrame n) cost hcost delta hdelta p hp
    d P hP hheight hvanish
end PiExponent.OrdinaryDerivatives
end
end OAI
end

section -- OAI.NumberTheory.PiExponent.LocalAlgebra.AssociatedPrimeAvoidance
namespace OAI
namespace PiExponent.GeometrySupport.AssociatedPrimeAvoidance
noncomputable section
open scoped BigOperators
theorem exists_regular_combination
    {K ι J : Type*} [Field K] [Infinite K] [Finite ι] [Fintype J]
    (R : ι → Type*) [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)]
    [∀ i, IsNoetherianRing (R i)] (a : ∀ i, J → R i)
    (hspan : ∀ i, Ideal.span (Set.range (a i)) = ⊤) :
    ∃ c : J → K, ∀ i, (∑ j, c j • a i j) ∈ nonZeroDivisors (R i) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let (i : ι) : Fintype (associatedPrimes (R i) (R i)) :=
    (associatedPrimes.finite (R i) (R i)).fintype
  let B := (i : ι) × associatedPrimes (R i) (R i)
  let L (i : ι) : (J → K) →ₗ[K] R i := Fintype.linearCombination K (a i)
  let bad (b : B) : Submodule K (J → K) :=
    (b.2.val.restrictScalars K).comap (L b.1)
  have hbad : ∀ b : B, bad b ≠ ⊤ := by
    intro b hb
    apply b.2.property.isPrime.ne_top
    apply top_unique
    rw [← hspan b.1]
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have hm : Pi.single j (1 : K) ∈ bad b := by
      rw [hb]
      trivial
    change Fintype.linearCombination K (a b.1) (Pi.single j 1) ∈ b.2.val at hm
    rw [Fintype.linearCombination_apply_single, one_smul] at hm
    exact hm
  obtain ⟨c, hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top bad hbad
  refine ⟨c, fun i => ?_⟩
  by_contra hn
  have hz : (∑ j, c j • a i j) ∈ (nonZeroDivisors (R i) : Set (R i))ᶜ := hn
  rw [← biUnion_associatedPrimes_eq_compl_nonZeroDivisors (R i)] at hz
  obtain ⟨P, hP, hmem⟩ := Set.mem_iUnion₂.mp hz
  apply hc ⟨i, ⟨P, hP⟩⟩
  change (∑ j, c j • a i j) ∈ P
  exact hmem
end
end PiExponent.GeometrySupport.AssociatedPrimeAvoidance
end OAI
end

section -- OAI.NumberTheory.PiExponent.LocalAlgebra.CoherentExtFiniteness
namespace OAI
namespace PiExponent.CoherentExtFiniteness
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
open PiExponentSeshadri.Geometry
theorem finite_middle_of_exact {K U V W : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Module.Finite K U] [Module.Finite K W]
    (f : U →ₗ[K] V) (g : V →ₗ[K] W) (h : Function.Exact f g) :
    Module.Finite K V := by
  have he : Function.Exact f g.rangeRestrict := by
    intro x
    rw [Subtype.ext_iff]
    exact h x
  exact Module.Finite.of_exact he g.surjective_rangeRestrict
universe w v u t k
variable {K : Type k} [Field K] {C : Type u} [Category.{v} C] [Abelian C]
    [Linear K C] [HasExt.{w} C]
public def extLinearEquivBiproduct (A : C) {J : Type*} [Fintype J]
    {B : J → C} {c : Bicone B} (hc : c.IsBilimit) (q : ℕ) :
    Ext.{w} A c.pt q ≃ₗ[K] ∀ j, Ext.{w} A (B j) q :=
  { Ext.addEquivBiproduct A hc q with
    map_smul' := by
      intro a x
      funext j
      exact Ext.smul_comp x (Ext.mk₀ (c.π j)) (add_zero q) a }
theorem ext_finite_of_biproduct (A : C) {J : Type*} [Fintype J]
    {B : J → C} {c : Bicone B} (hc : c.IsBilimit) (q : ℕ)
    (hfinite : ∀ j, Module.Finite K (Ext.{w} A (B j) q)) :
    Module.Finite K (Ext.{w} A c.pt q) := by
  let (j : J) : Module.Finite K (Ext.{w} A (B j) q) := hfinite j
  exact Module.Finite.of_surjective (extLinearEquivBiproduct (K := K) A hc q).symm.toLinearMap
    (extLinearEquivBiproduct (K := K) A hc q).symm.surjective
public structure FiniteCohomologyPresentation {ι : Type t} (A : C) (F : ι → C) (i : ι) where
  kernel : ι
  middle : C
  left : F kernel ⟶ middle
  right : middle ⟶ F i
  comp_zero : left ≫ right = 0
  shortExact : (ShortComplex.mk left right comp_zero).ShortExact
  finite : ∀ q, Module.Finite K (Ext.{w} A middle q)
theorem ext_finite_of_presentations {ι : Type t} (A : C) (F : ι → C) (l : ℕ)
    (hbound : ∀ i q, l ≤ q → ∀ x : Ext.{w} A (F i) q, x = 0)
    (presentation : ∀ i, FiniteCohomologyPresentation (K := K) A F i)
    (i : ι) (q : ℕ) : Module.Finite K (Ext.{w} A (F i) q) := by
  have hdown : ∀ k q, l ≤ q + k → ∀ i, Module.Finite K (Ext.{w} A (F i) q) := by
    intro k
    induction k with
    | zero =>
      intro q hq i
      let : Subsingleton (Ext.{w} A (F i) q) :=
        ⟨fun x y => (hbound i q (by omega) x).trans (hbound i q (by omega) y).symm⟩
      infer_instance
    | succ k ih =>
      intro q hq i
      let P := presentation i
      let S := ShortComplex.mk P.left P.right P.comp_zero
      let : Module.Finite K (Ext.{w} A S.X₂ q) := P.finite q
      let : Module.Finite K (Ext.{w} A S.X₁ (q+1)) := ih (q+1) (by omega) P.kernel
      exact finite_middle_of_exact
        (PiExponentSeshadri.Cohomology.cohomologyMap₂ (K := K) A (S := S) q)
        (PiExponentSeshadri.Cohomology.cohomologyBoundary (K := K) A P.shortExact q)
        (PiExponentSeshadri.Cohomology.cohomology_exact₃ (K := K) A P.shortExact q)
  exact hdown l q (Nat.le_add_left _ _) i
variable {X : Scheme.{0}}
theorem cohomology_finite_of_biproduct
    (p : X ⟶ Spec (CommRingCat.of ℂ)) {J : Type*} [Fintype J]
    {B : J → X.Modules} {c : Bicone B} (hc : c.IsBilimit) (q : ℕ)
    (hfinite : ∀ j, letI := Module.compHom (cohomology (B j) q) (baseScalars p)
      FiniteDimensional ℂ (cohomology (B j) q)) :
    letI := Module.compHom (cohomology c.pt q) (baseScalars p)
    FiniteDimensional ℂ (cohomology c.pt q) := by
  let := sheafComplexLinear p
  have hfin : ∀ j, Module.Finite ℂ (Ext.{1} (structureSheaf X) (B j) q) := by
    intro j
    change @Module.Finite ℂ (cohomology (B j) q) _ _ (complexExtModule p (B j) q)
    rw [complexExtModule_eq]
    exact hfinite j
  have hf := ext_finite_of_biproduct (K := ℂ) (structureSheaf X) hc q hfin
  change @Module.Finite ℂ (cohomology c.pt q) _ _ (complexExtModule p c.pt q) at hf
  rw [complexExtModule_eq] at hf
  exact hf
public structure CoherentFinitePresentation (p : X ⟶ Spec (CommRingCat.of ℂ)) (M : X.Modules) where
  kernel : X.Modules
  kernel_coherent : kernel.IsFinitePresentation
  middle : X.Modules
  left : kernel ⟶ middle
  right : middle ⟶ M
  comp_zero : left ≫ right = 0
  shortExact : (ShortComplex.mk left right comp_zero).ShortExact
  middle_finite : ∀ q, letI := Module.compHom (cohomology middle q) (baseScalars p)
    FiniteDimensional ℂ (cohomology middle q)
theorem coherent_cohomology_finite_of_presentations
    [IsNoetherian X] [IsAffineHom (pullback.diagonal (terminal.from X))]
    (p : X ⟶ Spec (CommRingCat.of ℂ))
    (l : ℕ) (hl : 0 < l) (U : Fin l → X.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hcover : (⨆ i, U i) = ⊤)
    (presentation : ∀ (M : X.Modules) [M.IsFinitePresentation],
      Nonempty (CoherentFinitePresentation p M))
    (M : X.Modules) [M.IsFinitePresentation] (q : ℕ) :
    letI := Module.compHom (cohomology M q) (baseScalars p)
    FiniteDimensional ℂ (cohomology M q) := by
  let := sheafComplexLinear p
  let F : {N : X.Modules // N.IsFinitePresentation} → X.Modules := Subtype.val
  let P (i : {N : X.Modules // N.IsFinitePresentation}) :
      FiniteCohomologyPresentation (K := ℂ) (structureSheaf X) F i := by
    letI : i.val.IsFinitePresentation := i.property
    let S := Classical.choice (presentation i.val)
    exact
      { kernel := ⟨S.kernel, S.kernel_coherent⟩
        middle := S.middle
        left := S.left
        right := S.right
        comp_zero := S.comp_zero
        shortExact := S.shortExact
        finite := fun n => by
          change @Module.Finite ℂ (cohomology S.middle n) _ _ (complexExtModule p S.middle n)
          rw [complexExtModule_eq]
          exact S.middle_finite n }
  have hbound : ∀ i n, l ≤ n → ∀ x : Ext.{1} (structureSheaf X) (F i) n, x = 0 := by
    intro i n hn x
    let : i.val.IsFinitePresentation := i.property
    let : i.val.IsQuasicoherent :=
      (SheafOfModules.IsFinitePresentation.exists_quasicoherentData i.val).choose.isQuasicoherent
    exact PiExponent.SerreVanishing.ext_eq_zero_of_affine_cover l hl U hU hcover i.val n hn x
  have hf := ext_finite_of_presentations (K := ℂ) (structureSheaf X) F l hbound P
    ⟨M, inferInstance⟩ q
  change @Module.Finite ℂ (cohomology M q) _ _ (complexExtModule p M q) at hf
  rw [complexExtModule_eq] at hf
  exact hf
end
end PiExponent.CoherentExtFiniteness
end OAI
end

section -- OAI.NumberTheory.PiExponent.LocalAlgebra.CyclicPrimeFactor
namespace OAI
namespace PiExponentJets.W22
variable {R : Type*} [CommRing R]
public noncomputable def cyclicFactorEquiv (I : Ideal R) (f : R) :
    (R ⧸ I.colon {f}) ≃ₗ[R]
      (↥(I ⊔ Ideal.span {f}) ⧸ I.submoduleOf (I ⊔ Ideal.span {f})) := by
  let J : Ideal R := I ⊔ Ideal.span {f}
  have hfJ : f ∈ J := (show Ideal.span {f} ≤ J from le_sup_right)
    (Ideal.subset_span (by simp))
  let F : R →ₗ[R] J ⧸ I.submoduleOf J :=
    (I.submoduleOf J).mkQ.comp (LinearMap.toSpanSingleton R J ⟨f, hfJ⟩)
  have hker : LinearMap.ker F = I.colon {f} := by
    ext a
    change ((Submodule.Quotient.mk (a • (⟨f, hfJ⟩ : J)) : J ⧸ I.submoduleOf J) = 0) ↔
      a ∈ I.colon {f}
    rw [Submodule.Quotient.mk_eq_zero]
    change a * f ∈ I ↔ a ∈ I.colon {f}
    simp only [Submodule.mem_colon_singleton, smul_eq_mul]
  have hsurj : Function.Surjective F := by
    intro y
    obtain ⟨x, rfl⟩ := (I.submoduleOf J).mkQ_surjective y
    have hx : (x : R) ∈ Ideal.span {f} ⊔ I := by
      simpa only [J, sup_comm] using x.property
    obtain ⟨a, b, hb, hab⟩ := Ideal.mem_span_singleton_sup.mp hx
    refine ⟨a, ?_⟩
    change (Submodule.Quotient.mk (a • (⟨f, hfJ⟩ : J)) : J ⧸ I.submoduleOf J) =
      Submodule.Quotient.mk x
    rw [Submodule.Quotient.eq]
    change a * f - (x : R) ∈ I
    rw [← hab]
    simpa only [sub_add_eq_sub_sub, sub_self, zero_sub] using I.neg_mem hb
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (F.quotKerEquivOfSurjective hsurj)
end PiExponentJets.W22
end OAI
end

section -- OAI.NumberTheory.PiExponent.LocalAlgebra.DVRValuationUnique
namespace OAI
noncomputable section
open scoped nonZeroDivisors
open PiExponent.WeightedCurveDegree PiExponent.CurveLocalOrder
namespace PiExponent.DVRValuationUnique
variable {A E : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field E] [Algebra A E] [IsFractionRing A E]
public def localFieldUnit (a : A) (ha : a ≠ 0) : Eˣ :=
  Units.mk0 (algebraMap A E a) ((map_ne_zero_iff _ (IsFractionRing.injective A E)).mpr ha)
omit [IsDomain A] [IsDiscreteValuationRing A] in
@[simp] theorem localFieldUnit_val (a : A) (ha : a ≠ 0) :
    ((localFieldUnit (E := E) a ha : Eˣ) : E) = algebraMap A E a := rfl
omit [IsDomain A] [IsDiscreteValuationRing A] [IsFractionRing A E] in
theorem integerOrder_unit_eq_zero
    (v : AddValuation E (WithTop ℤ))
    (hregular : ∀ a : A, 0 ≤ v (algebraMap A E a)) (u : Aˣ) :
    integerOrder v (Units.map (algebraMap A E) u) = 0 := by
  have hpos : 0 ≤ integerOrder v (Units.map (algebraMap A E) u) := by
    apply WithTop.coe_le_coe.mp
    simpa using hregular (u : A)
  have hneg : 0 ≤ integerOrder v (Units.map (algebraMap A E) u⁻¹) := by
    apply WithTop.coe_le_coe.mp
    simpa using hregular (u⁻¹ : Aˣ)
  simp only [map_inv, integerOrder_inv] at hneg
  omega
theorem exists_order_eq_uniformizer_multiple
    (v : AddValuation E (WithTop ℤ))
    (hregular : ∀ a : A, 0 ≤ v (algebraMap A E a))
    {π : A} (hπ : Irreducible π) (a : A) (ha : a ≠ 0) :
    ∃ n : ℕ, integerOrder v (localFieldUnit (E := E) a ha) =
      (n : ℤ) * integerOrder v (localFieldUnit (E := E) π hπ.ne_zero) ∧
      IsDiscreteValuationRing.addVal A a = n := by
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
  refine ⟨n, ?_, IsDiscreteValuationRing.addVal_def' u hπ n⟩
  have he : localFieldUnit (E := E) ((u : A) * π ^ n) ha =
      Units.map (algebraMap A E) u * localFieldUnit (E := E) π hπ.ne_zero ^ n := by
    ext
    simp [localFieldUnit, map_mul, map_pow]
  rw [he, integerOrder_mul, integerOrder_pow, integerOrder_unit_eq_zero v hregular]
  simp
theorem uniformizer_order_dvd
    (v : AddValuation E (WithTop ℤ))
    (hregular : ∀ a : A, 0 ≤ v (algebraMap A E a))
    {π : A} (hπ : Irreducible π) (z : Eˣ) :
    integerOrder v (localFieldUnit (E := E) π hπ.ne_zero) ∣ integerOrder v z := by
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective A (z : E)
  have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  have ha0 : a ≠ 0 := by
    intro ha
    apply z.ne_zero
    rw [← hab, ha, map_zero, zero_div]
  have hz : z = localFieldUnit (E := E) a ha0 / localFieldUnit (E := E) b hb0 := by
    ext
    simpa only [Units.val_div_eq_div_val, localFieldUnit_val] using hab.symm
  obtain ⟨m, hm, _⟩ := exists_order_eq_uniformizer_multiple v hregular hπ a ha0
  obtain ⟨n, hn, _⟩ := exists_order_eq_uniformizer_multiple v hregular hπ b hb0
  rw [hz, integerOrder_div, hm, hn]
  exact ⟨(m : ℤ) - n, by ring⟩
theorem eq_fractionAddValuation
    (v : AddValuation E (WithTop ℤ))
    (hregular : ∀ a : A, 0 ≤ v (algebraMap A E a))
    (hcenter : ∀ a ∈ IsLocalRing.maximalIdeal A, a ≠ 0 → 0 < v (algebraMap A E a))
    (hnormalized : ∃ z : Eˣ, integerOrder v z = 1) :
    v = fractionAddValuation A E := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hπmem : π ∈ IsLocalRing.maximalIdeal A := by
    rw [hπ.maximalIdeal_eq]
    exact Ideal.subset_span (Set.mem_singleton π)
  have hpos : 0 < integerOrder v (localFieldUnit (E := E) π hπ.ne_zero) := by
    apply WithTop.coe_lt_coe.mp
    simpa using hcenter π hπmem hπ.ne_zero
  have hone : integerOrder v (localFieldUnit (E := E) π hπ.ne_zero) = 1 := by
    obtain ⟨z, hz⟩ := hnormalized
    apply Int.eq_one_of_dvd_one hpos.le
    rw [← hz]
    exact uniformizer_order_dvd v hregular hπ z
  have hlocal (a : A) : v (algebraMap A E a) = localAddValuation A a := by
    by_cases ha : a = 0
    · simp [ha]
    obtain ⟨n, hn, hcanonical⟩ := exists_order_eq_uniformizer_multiple v hregular hπ a ha
    rw [hone, mul_one] at hn
    rw [localAddValuation_apply, hcanonical, enatToIntegerOrder_natCast]
    rw [← localFieldUnit_val a ha, ← coe_integerOrder, hn]
    rfl
  ext x
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective A x
  rw [AddValuation.map_div, AddValuation.map_div, hlocal, hlocal,
    fractionAddValuation_algebraMap, fractionAddValuation_algebraMap]
theorem fractionAddValuation_normalized :
    ∃ z : Eˣ, integerOrder (fractionAddValuation A E) z = 1 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  refine ⟨localFieldUnit (E := E) π hπ.ne_zero, ?_⟩
  apply WithTop.coe_injective
  rw [coe_integerOrder, localFieldUnit_val, fractionAddValuation_algebraMap,
    localAddValuation_apply, IsDiscreteValuationRing.addVal_uniformizer hπ]
  rfl
end PiExponent.DVRValuationUnique
end
end OAI
end

section -- OAI.NumberTheory.PiExponent.Geometry.CurveValuationCenter
namespace OAI
noncomputable section
open scoped Polynomial nonZeroDivisors
namespace PiExponent.CurveValuationCenter
open PiExponent.CurveZeroPole
theorem integral_mem_valuationSubring
    {R E Γ : Type*} [CommRing R] [Field E] [LinearOrderedCommGroupWithZero Γ]
    [Algebra R E] (v : Valuation E Γ)
    (hR : ∀ r : R, algebraMap R E r ∈ v.valuationSubring)
    {x : E} (hx : IsIntegral R x) : x ∈ v.valuationSubring := by
  let φ : R →+* v.valuationSubring :=
    { toFun := fun r => ⟨algebraMap R E r, hR r⟩
      map_zero' := by ext; simp
      map_one' := by ext; simp
      map_add' := by intros; ext; simp
      map_mul' := by intros; ext; simp }
  let : Algebra R v.valuationSubring := φ.toAlgebra
  let : IsScalarTower R v.valuationSubring E :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (Valuation.valuationSubring.integers v).mem_of_integral hx.tower_top
theorem aeval_mem_valuationSubring
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (v : AddValuation E (WithTop ℤ)) (hF : ∀ c : F, 0 ≤ v (algebraMap F E c))
    (f : E) (hf : 0 ≤ v f) (p : F[X]) :
    Polynomial.aeval f p ∈ v.toValuation.valuationSubring := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact v.toValuation.valuationSubring.toSubring.add_mem hp hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial]
    exact v.toValuation.valuationSubring.toSubring.mul_mem (hF a)
      (v.toValuation.valuationSubring.toSubring.pow_mem hf n)
theorem parameterChart_mem_valuationSubring
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    (v : AddValuation E (WithTop ℤ)) (hF : ∀ c : F, 0 ≤ v (algebraMap F E c))
    (hvf : 0 ≤ v f) (x : parameterChart f hf) :
    (x : E) ∈ v.toValuation.valuationSubring := by
  let := parameterPolynomialAlgebra f hf
  apply integral_mem_valuationSubring v.toValuation
    (fun p => ?_) x.property
  rw [parameterPolynomialAlgebra_map f hf p]
  exact aeval_mem_valuationSubring v hF f hvf p
public def parameterChartValuationHom
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    (v : AddValuation E (WithTop ℤ)) (hF : ∀ c : F, 0 ≤ v (algebraMap F E c))
    (hvf : 0 ≤ v f) : parameterChart f hf →+* v.toValuation.valuationSubring where
  toFun x := ⟨x, parameterChart_mem_valuationSubring f hf v hF hvf x⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
public def parameterValuationCenter
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    (v : AddValuation E (WithTop ℤ)) (hF : ∀ c : F, 0 ≤ v (algebraMap F E c))
    (hvf : 0 ≤ v f) : Ideal (parameterChart f hf) :=
  (IsLocalRing.maximalIdeal v.toValuation.valuationSubring).comap
    (parameterChartValuationHom f hf v hF hvf)
public instance parameterValuationCenter_isPrime
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    (v : AddValuation E (WithTop ℤ)) (hF : ∀ c : F, 0 ≤ v (algebraMap F E c))
    (hvf : 0 ≤ v f) : (parameterValuationCenter f hf v hF hvf).IsPrime :=
  inferInstanceAs (Ideal.comap _ (IsLocalRing.maximalIdeal _)).IsPrime
theorem mem_parameterValuationCenter_iff
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    (v : AddValuation E (WithTop ℤ)) (hF : ∀ c : F, 0 ≤ v (algebraMap F E c))
    (hvf : 0 ≤ v f) (x : parameterChart f hf) :
    x ∈ parameterValuationCenter f hf v hF hvf ↔ 0 < v (x : E) := by
  change parameterChartValuationHom f hf v hF hvf x ∈
    IsLocalRing.maximalIdeal v.toValuation.valuationSubring ↔ _
  exact v.toValuation.mem_maximalIdeal_iff
theorem parameterValuationCenter_liesOver
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    (v : AddValuation E (WithTop ℤ)) (hF : ∀ c : F, 0 ≤ v (algebraMap F E c))
    (hvf : 0 < v f) :
    letI := parameterPolynomialAlgebra f hf
    (parameterValuationCenter f hf v hF hvf.le).LiesOver (zeroPrime F) := by
  let := parameterPolynomialAlgebra f hf
  constructor
  apply (zeroPrime_isMaximal F).eq_of_le
  · exact Ideal.IsPrime.ne_top inferInstance
  rw [zeroPrime_eq_span_X, Ideal.span_singleton_le_iff_mem, Ideal.mem_under]
  rw [mem_parameterValuationCenter_iff]
  change 0 < v (algebraMap F[X] E Polynomial.X)
  rw [parameterPolynomialAlgebra_map f hf Polynomial.X, Polynomial.aeval_X]
  exact hvf
public def parameterCenterPlace
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    (v : AddValuation E (WithTop ℤ)) (hF : ∀ c : F, 0 ≤ v (algebraMap F E c))
    (hvf : 0 < v f) : parameterZeroPlaces f hf :=
  let := parameterPolynomialAlgebra f hf
  let := parameterValuationCenter_liesOver f hf v hF hvf
  Ideal.primesOver.mk (zeroPrime F) (parameterValuationCenter f hf v hF hvf.le)
public def parameterCenterLocalHom
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    (v : AddValuation E (WithTop ℤ)) (hF : ∀ c : F, 0 ≤ v (algebraMap F E c))
    (hvf : 0 ≤ v f) :
    Localization.AtPrime (parameterValuationCenter f hf v hF hvf) →+*
      v.toValuation.valuationSubring :=
  IsLocalization.lift (M := (parameterValuationCenter f hf v hF hvf).primeCompl)
    (g := parameterChartValuationHom f hf v hF hvf) (fun y => by
      have hy : parameterChartValuationHom f hf v hF hvf y ∉
          IsLocalRing.maximalIdeal v.toValuation.valuationSubring := y.property
      simpa only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] using hy)
@[simp] theorem parameterCenterLocalHom_algebraMap
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    (v : AddValuation E (WithTop ℤ)) (hF : ∀ c : F, 0 ≤ v (algebraMap F E c))
    (hvf : 0 ≤ v f) (x : parameterChart f hf) :
    parameterCenterLocalHom f hf v hF hvf
      (algebraMap (parameterChart f hf) _ x) = parameterChartValuationHom f hf v hF hvf x :=
  IsLocalization.lift_eq _ x
theorem parameterCenterLocalHom_comap_maximalIdeal
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    (v : AddValuation E (WithTop ℤ)) (hF : ∀ c : F, 0 ≤ v (algebraMap F E c))
    (hvf : 0 ≤ v f) :
    (IsLocalRing.maximalIdeal v.toValuation.valuationSubring).comap
      (parameterCenterLocalHom f hf v hF hvf) =
    IsLocalRing.maximalIdeal (Localization.AtPrime (parameterValuationCenter f hf v hF hvf)) := by
  apply (Localization.AtPrime.eq_maximalIdeal_iff_under_eq
    (I := parameterValuationCenter f hf v hF hvf)).mp
  ext x
  change parameterCenterLocalHom f hf v hF hvf
    (algebraMap (parameterChart f hf) _ x) ∈
      IsLocalRing.maximalIdeal v.toValuation.valuationSubring ↔ _
  rw [parameterCenterLocalHom_algebraMap]
  rfl
theorem parameterCenterLocalHom_coe
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    (v : AddValuation E (WithTop ℤ)) (hF : ∀ c : F, 0 ≤ v (algebraMap F E c))
    (hvf : 0 ≤ v f)
    [Algebra (Localization.AtPrime (parameterValuationCenter f hf v hF hvf)) E]
    [IsScalarTower (parameterChart f hf)
      (Localization.AtPrime (parameterValuationCenter f hf v hF hvf)) E]
    (a : Localization.AtPrime (parameterValuationCenter f hf v hF hvf)) :
    (parameterCenterLocalHom f hf v hF hvf a : E) = algebraMap _ E a := by
  have hm : v.toValuation.valuationSubring.subtype.comp
      (parameterCenterLocalHom f hf v hF hvf) = algebraMap _ E := by
    apply IsLocalization.ringHom_ext (parameterValuationCenter f hf v hF hvf).primeCompl
    ext x
    simp only [RingHom.comp_apply]
    rw [parameterCenterLocalHom_algebraMap]
    exact (IsScalarTower.algebraMap_apply (parameterChart f hf)
      (Localization.AtPrime (parameterValuationCenter f hf v hF hvf)) E x)
  exact RingHom.congr_fun hm a
theorem parameterCenterLocal_nonneg
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    (v : AddValuation E (WithTop ℤ)) (hF : ∀ c : F, 0 ≤ v (algebraMap F E c))
    (hvf : 0 ≤ v f)
    [Algebra (Localization.AtPrime (parameterValuationCenter f hf v hF hvf)) E]
    [IsScalarTower (parameterChart f hf)
      (Localization.AtPrime (parameterValuationCenter f hf v hF hvf)) E]
    (a : Localization.AtPrime (parameterValuationCenter f hf v hF hvf)) :
    0 ≤ v (algebraMap _ E a) := by
  rw [← parameterCenterLocalHom_coe f hf v hF hvf a]
  exact (parameterCenterLocalHom f hf v hF hvf a).property
theorem parameterCenterLocal_positive
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    (v : AddValuation E (WithTop ℤ)) (hF : ∀ c : F, 0 ≤ v (algebraMap F E c))
    (hvf : 0 ≤ v f)
    [Algebra (Localization.AtPrime (parameterValuationCenter f hf v hF hvf)) E]
    [IsScalarTower (parameterChart f hf)
      (Localization.AtPrime (parameterValuationCenter f hf v hF hvf)) E]
    (a : Localization.AtPrime (parameterValuationCenter f hf v hF hvf))
    (ha : a ∈ IsLocalRing.maximalIdeal _) : 0 < v (algebraMap _ E a) := by
  rw [← parameterCenterLocalHom_coe f hf v hF hvf a]
  apply v.toValuation.mem_maximalIdeal_iff.mp
  change a ∈ (IsLocalRing.maximalIdeal v.toValuation.valuationSubring).comap
    (parameterCenterLocalHom f hf v hF hvf)
  rw [parameterCenterLocalHom_comap_maximalIdeal]
  exact ha
theorem primeFieldValuation_algebraMap_localOrder
    (S E : Type*) [CommRing S] [IsDedekindDomain S]
    [Field E] [Algebra S E] [IsFractionRing S E]
    (q : IsDedekindDomain.HeightOneSpectrum S) (a : S) :
    letI := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S q.ne_bot
      (Localization.AtPrime q.asIdeal)
    primeFieldValuation S E q (algebraMap S E a) =
      CurveLocalOrder.enatToIntegerOrder
        (IsDiscreteValuationRing.addVal (Localization.AtPrime q.asIdeal)
          (algebraMap S (Localization.AtPrime q.asIdeal) a)) := by
  let A := Localization.AtPrime q.asIdeal
  let := IsLocalization.localizationAlgebraOfSubmonoidLe A E
    q.asIdeal.primeCompl S⁰ q.asIdeal.primeCompl_le_nonZeroDivisors
  let := IsLocalization.localization_isScalarTower_of_submonoid_le A E
    q.asIdeal.primeCompl S⁰ q.asIdeal.primeCompl_le_nonZeroDivisors
  let := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q.asIdeal.primeCompl A E
  let := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S q.ne_bot A
  change CurveLocalOrder.fractionAddValuation A E (algebraMap S E a) = _
  rw [IsScalarTower.algebraMap_apply S A E, CurveLocalOrder.fractionAddValuation_algebraMap]
  rfl
theorem primeFieldValuation_algebraMap_nonneg
    (S E : Type*) [CommRing S] [IsDedekindDomain S]
    [Field E] [Algebra S E] [IsFractionRing S E]
    (q : IsDedekindDomain.HeightOneSpectrum S) (a : S) :
    0 ≤ primeFieldValuation S E q (algebraMap S E a) := by
  rw [primeFieldValuation_algebraMap_localOrder]
  exact CurveLocalOrder.enatToIntegerOrder_monotone (show (0 : ℕ∞) ≤ _ from zero_le)
theorem enatToIntegerOrder_pos_iff (n : ℕ∞) :
    0 < CurveLocalOrder.enatToIntegerOrder n ↔ 0 < n := by
  rcases eq_or_ne n ⊤ with rfl | hn
  · simp
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hn
  rw [← hk]
  simp
theorem primeFieldValuation_positive_iff
    (S E : Type*) [CommRing S] [IsDedekindDomain S]
    [Field E] [Algebra S E] [IsFractionRing S E]
    (q : IsDedekindDomain.HeightOneSpectrum S) (a : S) :
    0 < primeFieldValuation S E q (algebraMap S E a) ↔ a ∈ q.asIdeal := by
  let := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S q.ne_bot
    (Localization.AtPrime q.asIdeal)
  rw [primeFieldValuation_algebraMap_localOrder, enatToIntegerOrder_pos_iff,
    pos_iff_ne_zero, ne_eq, IsDiscreteValuationRing.addVal_eq_zero_iff,
    IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime q.asIdeal) q.asIdeal]
  simp
public structure NormalizedPlace (F E : Type*) [Field F] [Field E] [Algebra F E] where
  valuation : AddValuation E (WithTop ℤ)
  constants_nonneg : ∀ c : F, 0 ≤ valuation (algebraMap F E c)
  normalized : ∃ z : Eˣ, WeightedCurveDegree.integerOrder valuation z = 1
theorem NormalizedPlace.ext
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    {p q : NormalizedPlace F E} (h : p.valuation = q.valuation) : p = q := by
  cases p
  cases q
  cases h
  rfl
theorem valuation_eq_parameterPlaceValuation
    {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (v : AddValuation E (WithTop ℤ)) (hF : ∀ c : F, 0 ≤ v (algebraMap F E c))
    (hvf : 0 < v f) (hnormalized : ∃ z : Eˣ, WeightedCurveDegree.integerOrder v z = 1) :
    v = parameterPlaceValuation f hf (parameterCenterPlace f hf v hF hvf) := by
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  let S := parameterChart f hf
  let : Module.IsTorsionFree F[X] S :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (FunctionField.ringOfIntegers.algebraMap_injective F E)
  let q := parameterValuationCenter f hf v hF hvf.le
  have hq : q ≠ ⊥ :=
    Ideal.ne_bot_of_mem_primesOver (zeroPrime_ne_bot F)
      (parameterCenterPlace f hf v hF hvf).property
  let A := Localization.AtPrime q
  let := IsLocalization.localizationAlgebraOfSubmonoidLe A E
    q.primeCompl S⁰ q.primeCompl_le_nonZeroDivisors
  let := IsLocalization.localization_isScalarTower_of_submonoid_le A E
    q.primeCompl S⁰ q.primeCompl_le_nonZeroDivisors
  let := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q.primeCompl A E
  let := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S hq A
  change v = CurveLocalOrder.fractionAddValuation A E
  apply PiExponent.DVRValuationUnique.eq_fractionAddValuation v
  · exact parameterCenterLocal_nonneg f hf v hF hvf.le
  · intro a ha _
    exact parameterCenterLocal_positive f hf v hF hvf.le a ha
  · exact hnormalized
theorem primeFieldValuation_normalized
    (S E : Type*) [CommRing S] [IsDedekindDomain S]
    [Field E] [Algebra S E] [IsFractionRing S E]
    (q : IsDedekindDomain.HeightOneSpectrum S) :
    ∃ z : Eˣ, WeightedCurveDegree.integerOrder (primeFieldValuation S E q) z = 1 := by
  let A := Localization.AtPrime q.asIdeal
  let := IsLocalization.localizationAlgebraOfSubmonoidLe A E
    q.asIdeal.primeCompl S⁰ q.asIdeal.primeCompl_le_nonZeroDivisors
  let := IsLocalization.localization_isScalarTower_of_submonoid_le A E
    q.asIdeal.primeCompl S⁰ q.asIdeal.primeCompl_le_nonZeroDivisors
  let := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q.asIdeal.primeCompl A E
  let := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S q.ne_bot A
  exact PiExponent.DVRValuationUnique.fractionAddValuation_normalized
theorem parameterPlaceValuation_constants_nonneg
    {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (q : parameterZeroPlaces f hf) (c : F) :
    0 ≤ parameterPlaceValuation f hf q (algebraMap F E c) := by
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  let S := parameterChart f hf
  let : Module.IsTorsionFree F[X] S :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (FunctionField.ringOfIntegers.algebraMap_injective F E)
  have hmap : algebraMap S E (algebraMap F[X] S (Polynomial.C c)) = algebraMap F E c := by
    rw [← IsScalarTower.algebraMap_apply F[X] S E,
      parameterPolynomialAlgebra_map f hf, Polynomial.aeval_C]
  change 0 ≤ primeFieldValuation S E (zeroFiberHeightOne F S q) (algebraMap F E c)
  rw [← hmap]
  exact primeFieldValuation_algebraMap_nonneg S E _ _
theorem parameterPlaceValuation_positive
    {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (q : parameterZeroPlaces f hf) : 0 < parameterPlaceValuation f hf q f := by
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  let S := parameterChart f hf
  let : Module.IsTorsionFree F[X] S :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (FunctionField.ringOfIntegers.algebraMap_injective F E)
  have hmap : algebraMap S E (algebraMap F[X] S Polynomial.X) = f := by
    rw [← IsScalarTower.algebraMap_apply F[X] S E,
      parameterPolynomialAlgebra_map f hf, Polynomial.aeval_X]
  change 0 < primeFieldValuation S E (zeroFiberHeightOne F S q) f
  have hx : algebraMap F[X] S Polynomial.X ∈ q.1 := by
    apply (Ideal.mem_of_liesOver q.1 (zeroPrime F) Polynomial.X).mp
    change Polynomial.constantCoeff Polynomial.X = (0 : F)
    simp
  have hp := (primeFieldValuation_positive_iff S E (zeroFiberHeightOne F S q)
    (algebraMap F[X] S Polynomial.X)).mpr hx
  exact lt_of_lt_of_eq hp (congrArg (primeFieldValuation S E (zeroFiberHeightOne F S q)) hmap)
public def parameterNormalizedPlace
    {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (q : parameterZeroPlaces f hf) : NormalizedPlace F E where
  valuation := parameterPlaceValuation f hf q
  constants_nonneg := parameterPlaceValuation_constants_nonneg f hf q
  normalized := by
    let := parameterAlgebra f hf
    let := parameterPolynomialAlgebra f hf
    let := parameter_scalarTower f hf
    let := parameter_finite f hf
    let S := parameterChart f hf
    let : Module.IsTorsionFree F[X] S :=
      Module.isTorsionFree_iff_algebraMap_injective.mpr
        (FunctionField.ringOfIntegers.algebraMap_injective F E)
    exact primeFieldValuation_normalized S E (zeroFiberHeightOne F S q)
theorem parameterCenterPlace_parameterNormalizedPlace
    {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (q : parameterZeroPlaces f hf) :
    parameterCenterPlace f hf (parameterNormalizedPlace f hf q).valuation
      (parameterNormalizedPlace f hf q).constants_nonneg
      (parameterPlaceValuation_positive f hf q) = q := by
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  let S := parameterChart f hf
  let : Module.IsTorsionFree F[X] S :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (FunctionField.ringOfIntegers.algebraMap_injective F E)
  apply Subtype.ext
  apply Ideal.ext
  intro x
  change x ∈ parameterValuationCenter f hf (parameterNormalizedPlace f hf q).valuation
    (parameterNormalizedPlace f hf q).constants_nonneg _ ↔ x ∈ q.1
  rw [mem_parameterValuationCenter_iff]
  exact primeFieldValuation_positive_iff S E (zeroFiberHeightOne F S q) x
public def positivePlaceEquivZeroPlaces
    {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    {p : NormalizedPlace F E // 0 < p.valuation f} ≃ parameterZeroPlaces f hf where
  toFun p := parameterCenterPlace f hf p.1.valuation p.1.constants_nonneg p.2
  invFun q := ⟨parameterNormalizedPlace f hf q, parameterPlaceValuation_positive f hf q⟩
  left_inv p := by
    apply Subtype.ext
    apply NormalizedPlace.ext
    exact (valuation_eq_parameterPlaceValuation f hf p.1.valuation
      p.1.constants_nonneg p.2 p.1.normalized).symm
  right_inv q := parameterCenterPlace_parameterNormalizedPlace f hf q
theorem finite_positivePlaces
    {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    Set.Finite {p : NormalizedPlace F E | 0 < p.valuation f} := by
  let := parameterZeroPlacesFintype f hf
  have : Finite {p : NormalizedPlace F E // 0 < p.valuation f} :=
    Finite.of_equiv (parameterZeroPlaces f hf) (positivePlaceEquivZeroPlaces f hf).symm
  exact Set.finite_coe_iff.mp this
end PiExponent.CurveValuationCenter
end
end OAI
end

section -- OAI.NumberTheory.PiExponent.Geometry.CurveProductFormula
namespace OAI
noncomputable section
open scoped BigOperators
namespace PiExponent.CurveProductFormula
open PiExponent.CurveZeroPole PiExponent.CurveValuationCenter
open PiExponent.WeightedCurveDegree
public def placeOrder {F E : Type*} [Field F] [Field E] [Algebra F E]
    (p : NormalizedPlace F E) (z : Eˣ) : ℤ := integerOrder p.valuation z
@[simp] theorem placeOrder_inv {F E : Type*} [Field F] [Field E] [Algebra F E]
    (p : NormalizedPlace F E) (z : Eˣ) : placeOrder p z⁻¹ = -placeOrder p z := by
  exact integerOrder_inv p.valuation z
theorem valuation_pos_iff_order_pos {F E : Type*} [Field F] [Field E] [Algebra F E]
    (p : NormalizedPlace F E) (z : Eˣ) : 0 < p.valuation (z : E) ↔ 0 < placeOrder p z := by
  rw [← coe_integerOrder]
  exact WithTop.coe_lt_coe
theorem order_ne_zero_iff_positive_or_inverse
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (p : NormalizedPlace F E) (z : Eˣ) :
    placeOrder p z ≠ 0 ↔ 0 < p.valuation (z : E) ∨ 0 < p.valuation ((z : E)⁻¹) := by
  rw [valuation_pos_iff_order_pos p z]
  rw [← Units.val_inv_eq_inv_val]
  rw [valuation_pos_iff_order_pos, placeOrder_inv]
  omega
public def positivePlaces {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] : Finset (NormalizedPlace F E) :=
  (finite_positivePlaces f hf).toFinset
@[simp] theorem mem_positivePlaces
    {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] (p : NormalizedPlace F E) :
    p ∈ positivePlaces f hf ↔ 0 < p.valuation f := by
  classical
  exact (finite_positivePlaces f hf).mem_toFinset
public abbrev positivePlacesFintype
    {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    Fintype {p : NormalizedPlace F E // 0 < p.valuation f} :=
  let := parameterZeroPlacesFintype f hf
  Fintype.ofEquiv (parameterZeroPlaces f hf) (positivePlaceEquivZeroPlaces f hf).symm
theorem sum_positiveOrders_eq
    {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    ∑ p ∈ positivePlaces f hf, placeOrder p (Units.mk0 f (OAI.transcendental_ne_zero hf)) = parameterZeroOrder f hf := by
  let := positivePlacesFintype f hf
  let := parameterZeroPlacesFintype f hf
  rw [Finset.sum_subtype (positivePlaces f hf) (mem_positivePlaces f hf)]
  calc
    _ = ∑ q : parameterZeroPlaces f hf,
        placeOrder (parameterNormalizedPlace f hf q) (Units.mk0 f (OAI.transcendental_ne_zero hf)) :=
      ((positivePlaceEquivZeroPlaces f hf).symm.sum_comp
        (fun p => placeOrder p.1 (Units.mk0 f (OAI.transcendental_ne_zero hf)))).symm
    _ = _ := (parameterZeroOrder_eq_sum f hf).symm
theorem finite_support_placeOrder
    {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    (Function.support (fun p : NormalizedPlace F E => placeOrder p (Units.mk0 f (OAI.transcendental_ne_zero hf)))).Finite := by
  let : FiniteDimensional (IntermediateField.adjoin F {f⁻¹}) E :=
    (adjoin_inverse_eq (F := F) f).symm ▸ inferInstance
  apply ((finite_positivePlaces f hf).union
    (finite_positivePlaces f⁻¹ (transcendental_inverse f hf))).subset
  intro p hp
  exact (order_ne_zero_iff_positive_or_inverse p (Units.mk0 f (OAI.transcendental_ne_zero hf))).mp hp
public def principalDivisor
    {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] : NormalizedPlace F E →₀ ℤ :=
  Finsupp.ofSupportFinite (fun p => placeOrder p (Units.mk0 f (OAI.transcendental_ne_zero hf)))
    (finite_support_placeOrder f hf)
@[simp] theorem principalDivisor_apply
    {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] (p : NormalizedPlace F E) :
    principalDivisor f hf p = placeOrder p (Units.mk0 f (OAI.transcendental_ne_zero hf)) := rfl
theorem principalDivisor_degree_zero
    {F E : Type*} [Field F] [CharZero F] [IsAlgClosed F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E] :
    (principalDivisor f hf).sum (fun _ n => n) = 0 := by
  classical
  let : FiniteDimensional (IntermediateField.adjoin F {f⁻¹}) E :=
    (adjoin_inverse_eq (F := F) f).symm ▸ inferInstance
  let z : Eˣ := Units.mk0 f (OAI.transcendental_ne_zero hf)
  let zi : Eˣ := Units.mk0 f⁻¹ (OAI.transcendental_ne_zero (transcendental_inverse f hf))
  have hiz : zi = z⁻¹ := by ext; simp [zi, z]
  have hsup : (principalDivisor f hf).support ⊆
      positivePlaces f hf ∪ positivePlaces f⁻¹ (transcendental_inverse f hf) := by
    intro p hp
    have hn : placeOrder p z ≠ 0 := by simpa [z] using Finsupp.mem_support_iff.mp hp
    simpa only [Finset.mem_union, mem_positivePlaces, z, Units.val_mk0] using
      (order_ne_zero_iff_positive_or_inverse p z).mp hn
  have hdisj : Disjoint (positivePlaces f hf)
      (positivePlaces f⁻¹ (transcendental_inverse f hf)) := by
    apply Finset.disjoint_left.mpr
    intro p hp hi
    have hp' : 0 < placeOrder p z :=
      (valuation_pos_iff_order_pos p z).mp ((mem_positivePlaces f hf p).mp hp)
    have hi' : 0 < placeOrder p zi :=
      (valuation_pos_iff_order_pos p zi).mp
        ((mem_positivePlaces f⁻¹ (transcendental_inverse f hf) p).mp hi)
    rw [hiz, placeOrder_inv] at hi'
    omega
  rw [Finsupp.sum_of_support_subset _ hsup _ (by intro _ _; rfl)]
  simp only [principalDivisor_apply]
  rw [Finset.sum_union hdisj, sum_positiveOrders_eq]
  have hi : (∑ p ∈ positivePlaces f⁻¹ (transcendental_inverse f hf), placeOrder p z) =
      -parameterZeroOrder f⁻¹ (transcendental_inverse f hf) := by
    calc
      _ = ∑ p ∈ positivePlaces f⁻¹ (transcendental_inverse f hf), -(placeOrder p zi) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [hiz, placeOrder_inv, neg_neg]
      _ = -(∑ p ∈ positivePlaces f⁻¹ (transcendental_inverse f hf), placeOrder p zi) :=
        Finset.sum_neg_distrib (fun p => placeOrder p zi)
      _ = _ := congrArg Neg.neg (sum_positiveOrders_eq f⁻¹ (transcendental_inverse f hf))
  change parameterZeroOrder f hf + (∑ p ∈ positivePlaces f⁻¹ (transcendental_inverse f hf),
    placeOrder p z) = 0
  rw [hi, parameterZeroOrder_eq_length, parameterZeroOrder_eq_length,
    parameterZeroLength_eq_degree, parameterZeroLength_eq_degree, parameter_inverse_degree_eq]
  exact add_neg_cancel _
theorem valuation_constant_eq_zero
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (p : NormalizedPlace F E) (c : F) (hc : c ≠ 0) :
    p.valuation (algebraMap F E c) = 0 := by
  let z : Eˣ := Units.mk0 (algebraMap F E c) ((map_ne_zero_iff _ (algebraMap F E).injective).mpr hc)
  have hpos : 0 ≤ integerOrder p.valuation z := by
    apply WithTop.coe_le_coe.mp
    rw [coe_integerOrder]
    exact p.constants_nonneg c
  have hinv : 0 ≤ integerOrder p.valuation z⁻¹ := by
    apply WithTop.coe_le_coe.mp
    rw [coe_integerOrder]
    simpa [z] using p.constants_nonneg c⁻¹
  rw [integerOrder_inv] at hinv
  have hz : integerOrder p.valuation z = 0 := by omega
  have he := coe_integerOrder p.valuation z
  rw [hz] at he
  exact he.symm
theorem placeOrder_constant_eq_zero
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (p : NormalizedPlace F E) (c : F) (hc : c ≠ 0) :
    placeOrder p (Units.mk0 (algebraMap F E c) ((map_ne_zero_iff _ (algebraMap F E).injective).mpr hc)) = 0 := by
  apply WithTop.coe_injective
  rw [placeOrder, coe_integerOrder]
  exact valuation_constant_eq_zero p c hc
end PiExponent.CurveProductFormula
end
end OAI
end

section -- OAI.NumberTheory.PiExponent.Geometry.PlaceValuationRing
namespace OAI
noncomputable section
namespace PiExponent.PlaceValuationRing
open CurveValuationCenter WeightedCurveDegree
variable {F E : Type*} [Field F] [Field E] [Algebra F E]
public abbrev ring (p : NormalizedPlace F E) : ValuationSubring E :=
  p.valuation.toValuation.valuationSubring
public def constantsHom (p : NormalizedPlace F E) : F →+* ring p where
  toFun c := ⟨algebraMap F E c, p.constants_nonneg c⟩
  map_zero' := by ext; exact map_zero _
  map_one' := by ext; exact map_one _
  map_add' _ _ := by ext; exact map_add _ _ _
  map_mul' _ _ := by ext; exact map_mul _ _ _
public instance constantsAlgebra (p : NormalizedPlace F E) : Algebra F (ring p) :=
  (constantsHom p).toAlgebra
public instance scalarTower (p : NormalizedPlace F E) : IsScalarTower F (ring p) E :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)
@[simp] theorem constants_algebraMap (p : NormalizedPlace F E) (c : F) :
    (algebraMap F (ring p) c : E) = algebraMap F E c := rfl
public instance valuation_nontrivial (p : NormalizedPlace F E) :
    p.valuation.toValuation.IsNontrivial := by
  obtain ⟨z, hz⟩ := p.normalized
  apply (Valuation.isNontrivial_iff_exists_lt_one _).mpr
  refine ⟨z, z.ne_zero, ?_⟩
  change (0 : WithTop ℤ) < p.valuation (z : E)
  rw [← coe_integerOrder, hz]
  norm_num
public instance discreteValuationRing (p : NormalizedPlace F E) :
    IsDiscreteValuationRing (ring p) := by
  let : IsCyclic (Multiplicative (OrderDual (WithTop ℤ)))ˣ :=
    inferInstanceAs (IsCyclic (WithZero (Multiplicative ℤ))ˣ)
  let : IsCyclic (MonoidWithZeroHom.valueGroup (.ofClass p.valuation.toValuation)) := by
    infer_instance
  exact Valuation.valuationSubring_isDiscreteValuationRing p.valuation.toValuation
theorem valuation_eq_fractionAddValuation (p : NormalizedPlace F E) :
    p.valuation = CurveLocalOrder.fractionAddValuation (ring p) E := by
  apply DVRValuationUnique.eq_fractionAddValuation p.valuation
  · intro a
    exact a.property
  · intro a ha _
    exact p.valuation.toValuation.mem_maximalIdeal_iff.mp ha
  · exact p.normalized
end PiExponent.PlaceValuationRing
end
end OAI
end

section -- OAI.NumberTheory.PiExponent.LocalAlgebra.FiltrationLength
namespace OAI
namespace PiExponentJets.W22
open scoped BigOperators
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
theorem length_filtration_step (A B : Submodule R M) (hAB : A ≤ B) :
    Module.length R B = Module.length R A + Module.length R (B ⧸ A.submoduleOf B) := by
  have h := Module.length_eq_add_of_exact (A.submoduleOf B).subtype
    (A.submoduleOf B).mkQ (Submodule.subtype_injective _)
    (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
  rw [(Submodule.submoduleOfEquivOfLe hAB).length_eq] at h
  exact h
theorem length_eq_sum_filtration
    (N : ℕ → Submodule R M) (hmono : ∀ i, N i ≤ N (i + 1))
    (hzero : N 0 = ⊥) (n : ℕ) :
    Module.length R (N n) =
      ∑ i ∈ Finset.range n, Module.length R (N (i + 1) ⧸ (N i).submoduleOf (N (i + 1))) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    have hlen := congrArg (fun A : Submodule R M => Module.length R A) hzero
    exact hlen.trans Module.length_eq_zero
  | succ n ih =>
    rw [length_filtration_step (N n) (N (n + 1)) (hmono n), ih,
      Finset.sum_range_succ]
theorem module_length_eq_sum_filtration
    (N : ℕ → Submodule R M) (hmono : ∀ i, N i ≤ N (i + 1))
    (hzero : N 0 = ⊥) (n : ℕ) (htop : N n = ⊤) :
    Module.length R M =
      ∑ i ∈ Finset.range n, Module.length R (N (i + 1) ⧸ (N i).submoduleOf (N (i + 1))) := by
  have hlen := congrArg (fun A : Submodule R M => Module.length R A) htop
  have hlen' : Module.length R (N n) = Module.length R M :=
    hlen.trans Module.length_top
  exact hlen'.symm.trans (length_eq_sum_filtration N hmono hzero n)
end PiExponentJets.W22
end OAI
end

section -- OAI.NumberTheory.PiExponent.LocalAlgebra.LocalComponentDegree
namespace OAI
namespace PiExponentJets.W22
open scoped Classical BigOperators
variable {R : Type*} [CommRing R]
theorem map_ideal_eq_top_of_not_le
    (P Q : Ideal R) [Q.IsPrime] (hPQ : ¬ P ≤ Q) :
    P.map (algebraMap R (Localization.AtPrime Q)) = ⊤ := by
  obtain ⟨x, hxP, hxQ⟩ := SetLike.not_le_iff_exists.mp hPQ
  have hu : IsUnit (algebraMap R (Localization.AtPrime Q) x) :=
    (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime Q) Q x).mpr hxQ
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hxP) hu
theorem localized_prime_factor_length_zero
    (P Q : Ideal R) [Q.IsPrime] (hPQ : ¬ P ≤ Q) :
    Module.length (Localization.AtPrime Q)
      (Localization.AtPrime Q ⧸ P.map (algebraMap R (Localization.AtPrime Q))) = 0 := by
  rw [map_ideal_eq_top_of_not_le P Q hPQ]
  exact Module.length_eq_zero
theorem localized_prime_factor_length_one
    (Q : Ideal R) [Q.IsPrime] :
    Module.length (Localization.AtPrime Q)
      (Localization.AtPrime Q ⧸ Q.map (algebraMap R (Localization.AtPrime Q))) = 1 := by
  rw [Localization.AtPrime.map_eq_maximalIdeal]
  let : IsSimpleModule (Localization.AtPrime Q)
      (Localization.AtPrime Q ⧸ IsLocalRing.maximalIdeal (Localization.AtPrime Q)) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp inferInstance)
  exact Module.length_eq_one _ _
theorem prime_not_le_of_ne_minimal
    (I P Q : Ideal R) [P.IsPrime]
    (hQ : Q ∈ I.minimalPrimes) (hIP : I ≤ P) (hne : P ≠ Q) : ¬ P ≤ Q := by
  intro hPQ
  exact hne (le_antisymm hPQ (hQ.2 ⟨inferInstance, hIP⟩ hPQ))
theorem localized_prime_factor_length
    (I P Q : Ideal R) [P.IsPrime] [Q.IsPrime]
    (hQ : Q ∈ I.minimalPrimes) (hIP : I ≤ P) :
    Module.length (Localization.AtPrime Q)
      (Localization.AtPrime Q ⧸ P.map (algebraMap R (Localization.AtPrime Q))) =
      if P = Q then 1 else 0 := by
  classical
  by_cases hPQ : P = Q
  · subst P
    simpa only [ite_true] using localized_prime_factor_length_one Q
  · rw [if_neg hPQ]
    exact localized_prime_factor_length_zero P Q
      (prime_not_le_of_ne_minimal I P Q hQ hIP hPQ)
theorem local_component_length_eq_prime_factor_count
    (I Q : Ideal R) [Q.IsPrime] (hQ : Q ∈ I.minimalPrimes)
    (N : ℕ → Submodule (Localization.AtPrime Q)
      (Localization.AtPrime Q ⧸ I.map (algebraMap R (Localization.AtPrime Q))))
    (hmono : ∀ i, N i ≤ N (i + 1)) (hzero : N 0 = ⊥)
    (n : ℕ) (htop : N n = ⊤)
    (P : ℕ → Ideal R) [∀ i, (P i).IsPrime]
    (hIP : ∀ i < n, I ≤ P i)
    (e : ∀ i < n,
      (N (i + 1) ⧸ (N i).submoduleOf (N (i + 1))) ≃ₗ[Localization.AtPrime Q]
        (Localization.AtPrime Q ⧸ (P i).map (algebraMap R (Localization.AtPrime Q)))) :
    Module.length (Localization.AtPrime Q)
      (Localization.AtPrime Q ⧸ I.map (algebraMap R (Localization.AtPrime Q))) =
      ∑ i ∈ Finset.range n, if P i = Q then 1 else 0 := by
  rw [module_length_eq_sum_filtration N hmono hzero n htop]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(e i (Finset.mem_range.mp hi)).length_eq]
  exact localized_prime_factor_length I (P i) Q hQ (hIP i (Finset.mem_range.mp hi))
end PiExponentJets.W22
end OAI
end

section -- OAI.NumberTheory.PiExponent.LocalAlgebra.LocalizedCyclicFactor
namespace OAI
namespace PiExponentJets.W22
variable {R : Type*} [CommRing R]
theorem map_colon_singleton_localization
    (S : Submonoid R) (L : Type*) [CommRing L] [Algebra R L] [IsLocalization S L]
    (I : Ideal R) (f : R) :
    (I.colon {f}).map (algebraMap R L) =
      (I.map (algebraMap R L)).colon {algebraMap R L f} := by
  apply (IsLocalization.orderEmbedding S L).injective
  ext a
  change algebraMap R L a ∈ (I.colon {f}).map (algebraMap R L) ↔
    algebraMap R L a ∈ (I.map (algebraMap R L)).colon {algebraMap R L f}
  simp only [Submodule.mem_colon_singleton, smul_eq_mul, ← map_mul,
    IsLocalization.algebraMap_mem_map_algebraMap_iff S L, mul_assoc]
public noncomputable def localizedCyclicFactorEquiv
    (S : Submonoid R) (L : Type*) [CommRing L] [Algebra R L] [IsLocalization S L]
    (I : Ideal R) (f : R) :
    (L ⧸ (I.colon {f}).map (algebraMap R L)) ≃ₗ[L]
      (((I ⊔ Ideal.span {f}).map (algebraMap R L)) ⧸
        (I.map (algebraMap R L)).submoduleOf
          ((I ⊔ Ideal.span {f}).map (algebraMap R L))) := by
  rw [map_colon_singleton_localization S L, Ideal.map_sup,
    Ideal.map_span, Set.image_singleton]
  exact cyclicFactorEquiv (I.map (algebraMap R L)) (algebraMap R L f)
public noncomputable def primeLocalizedCyclicFactorEquiv
    (Q : Ideal R) [Q.IsPrime] (I : Ideal R) (f : R) :
    (Localization.AtPrime Q ⧸ (I.colon {f}).map
      (algebraMap R (Localization.AtPrime Q))) ≃ₗ[Localization.AtPrime Q]
      (((I ⊔ Ideal.span {f}).map (algebraMap R (Localization.AtPrime Q))) ⧸
        (I.map (algebraMap R (Localization.AtPrime Q))).submoduleOf
          ((I ⊔ Ideal.span {f}).map (algebraMap R (Localization.AtPrime Q)))) :=
  localizedCyclicFactorEquiv Q.primeCompl (Localization.AtPrime Q) I f
end PiExponentJets.W22
end OAI
end

section -- OAI.NumberTheory.PiExponent.LocalAlgebra.ParameterKilledFiniteLength
namespace OAI
namespace PiExponentJets.W06
variable {A : Type*} [CommRing A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
theorem isArtinianRing_quotient_parameter {x : A} (hx : x ∈ nonZeroDivisors A) :
    IsArtinianRing (A ⧸ Ideal.span {x}) := by
  have hlength : IsFiniteLength A (A ⧸ Ideal.span {x}) :=
    isFiniteLength_quotient_span_singleton A hx
  have hart : IsArtinian A (A ⧸ Ideal.span {x}) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp hlength).2
  exact isArtinian_of_tower A hart
variable {M : Type*} [AddCommGroup M] [Module A M]
theorem isFiniteLength_of_parameter_killed [Module.Finite A M]
    {x : A} (hx : x ∈ nonZeroDivisors A) (hkill : ∀ m : M, x • m = 0) :
    IsFiniteLength A M := by
  have ht : Module.IsTorsionBy A M x := fun {m} => hkill m
  have hs : Module.IsTorsionBySet A M (Ideal.span {x}) :=
    (Module.isTorsionBySet_span_singleton_iff x).mpr ht
  let : Module (A ⧸ Ideal.span {x}) M := hs.module
  let : IsScalarTower A (A ⧸ Ideal.span {x}) M := hs.isScalarTower
  let : IsArtinianRing (A ⧸ Ideal.span {x}) := isArtinianRing_quotient_parameter hx
  let : Module.Finite (A ⧸ Ideal.span {x}) M :=
    Module.Finite.of_restrictScalars_finite A (A ⧸ Ideal.span {x}) M
  let : IsArtinian (A ⧸ Ideal.span {x}) M := inferInstance
  have hart : IsArtinian A M :=
    isArtinian_of_surjective_algebraMap (R := A ⧸ Ideal.span {x}) (S := A)
      (M := M) (Ideal.Quotient.mk_surjective (I := Ideal.span {x}))
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, hart⟩
theorem length_ne_top_of_parameter_killed [Module.Finite A M]
    {x : A} (hx : x ∈ nonZeroDivisors A) (hkill : ∀ m : M, x • m = 0) :
    Module.length A M ≠ ⊤ :=
  Module.length_ne_top_iff.mpr (isFiniteLength_of_parameter_killed hx hkill)
omit [IsNoetherianRing A] [Ring.KrullDimLE 1 A] in
theorem parameter_kills_mul_kernel (x : A) :
    ∀ m : LinearMap.ker (x • (LinearMap.id : M →ₗ[A] M)), x • m = 0 := by
  intro m
  apply Subtype.ext
  change x • (m : M) = 0
  simpa only [LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply] using m.property
omit [IsNoetherianRing A] [Ring.KrullDimLE 1 A] in
theorem parameter_kills_mul_cokernel (x : A) :
    ∀ m : M ⧸ LinearMap.range (x • (LinearMap.id : M →ₗ[A] M)), x • m = 0 := by
  have ht : Module.IsTorsionBy A
      (M ⧸ LinearMap.range (x • (LinearMap.id : M →ₗ[A] M))) x :=
    (Module.isTorsionBy_quotient_iff _ x).mpr (fun m => ⟨m, rfl⟩)
  exact fun m => @ht m
theorem isFiniteLength_ker_parameter_mul [Module.Finite A M]
    {x : A} (hx : x ∈ nonZeroDivisors A) :
    IsFiniteLength A (LinearMap.ker (x • (LinearMap.id : M →ₗ[A] M))) := by
  let : IsNoetherian A M := inferInstance
  let : Module.Finite A (LinearMap.ker (x • (LinearMap.id : M →ₗ[A] M))) := inferInstance
  exact isFiniteLength_of_parameter_killed hx (parameter_kills_mul_kernel x)
theorem isFiniteLength_coker_parameter_mul [Module.Finite A M]
    {x : A} (hx : x ∈ nonZeroDivisors A) :
    IsFiniteLength A (M ⧸ LinearMap.range (x • (LinearMap.id : M →ₗ[A] M))) := by
  exact isFiniteLength_of_parameter_killed hx (parameter_kills_mul_cokernel x)
theorem kernel_cokernel_parameter_lengths_ne_top [Module.Finite A M]
    {x : A} (hx : x ∈ nonZeroDivisors A) :
    Module.length A (LinearMap.ker (x • (LinearMap.id : M →ₗ[A] M))) ≠ ⊤ ∧
    Module.length A (M ⧸ LinearMap.range (x • (LinearMap.id : M →ₗ[A] M))) ≠ ⊤ :=
  ⟨Module.length_ne_top_iff.mpr (isFiniteLength_ker_parameter_mul hx),
    Module.length_ne_top_iff.mpr (isFiniteLength_coker_parameter_mul hx)⟩
end PiExponentJets.W06
end OAI
end

section -- OAI.NumberTheory.PiExponent.LocalAlgebra.ParameterResidueField
namespace OAI
noncomputable section
namespace PiExponent.ParameterResidueField
open scoped Polynomial nonZeroDivisors
open CurveZeroPole CurveValuationCenter
theorem residue_finite {F S : Type*} [Field F] [CommRing S] [Algebra F S]
    [Algebra.FiniteType F S] (q : Ideal S) [q.IsMaximal] : Module.Finite F q.ResidueField := by
  let : Algebra.FiniteType F q.ResidueField :=
    Algebra.FiniteType.of_surjective (IsScalarTower.toAlgHom F S q.ResidueField)
      (Ideal.algebraMap_residueField_surjective q)
  exact finite_of_finite_type_of_isJacobsonRing F q.ResidueField
public abbrev parameterChartConstants
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) : Algebra F (parameterChart f hf) :=
  let := parameterPolynomialAlgebra f hf
  ((algebraMap F[X] (parameterChart f hf)).comp Polynomial.C).toAlgebra
theorem parameterChartConstants_tower
    {F E : Type*} [Field F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f) :
    letI := parameterPolynomialAlgebra f hf
    letI := parameterChartConstants f hf
    IsScalarTower F F[X] (parameterChart f hf) := by
  let := parameterPolynomialAlgebra f hf
  let := parameterChartConstants f hf
  exact IsScalarTower.of_algebraMap_eq (fun _ => rfl)
theorem parameter_residue_finite
    {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (q : parameterZeroPlaces f hf) :
    letI := parameterChartConstants f hf
    Module.Finite F (IsLocalRing.ResidueField (Localization.AtPrime q.1)) := by
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  let := parameterChartConstants f hf
  let := parameterChartConstants_tower f hf
  let S := parameterChart f hf
  let : Module.IsTorsionFree F[X] S :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (FunctionField.ringOfIntegers.algebraMap_injective F E)
  let : Algebra.FiniteType F S := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType F F[X]) (inferInstance : Algebra.FiniteType F[X] S)
  let : q.1.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal q.1 (zeroPrime F)
  exact residue_finite q.1
theorem parameter_residue_integral
    {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (q : parameterZeroPlaces f hf) :
    letI := parameterChartConstants f hf
    Algebra.IsIntegral F (IsLocalRing.ResidueField (Localization.AtPrime q.1)) := by
  let := parameterChartConstants f hf
  let := parameter_residue_finite f hf q
  exact Algebra.IsIntegral.of_finite F _
end PiExponent.ParameterResidueField
end
end OAI
end

section -- OAI.NumberTheory.PiExponent.LocalAlgebra.PrimeHilbertDimension
namespace OAI
namespace PiExponentJets.W24
section OrderLifting
variable {α β : Type*} [PartialOrder α] [PartialOrder β]
theorem exists_chain_lift_last (f : α → β) (hs : Function.Surjective f)
    (hu : ∀ a b, f a < b → ∃ a', a < a' ∧ f a' = b)
    (p : LTSeries β) :
    ∃ q : LTSeries α, q.length = p.length ∧ f q.last = p.last := by
  induction p using RelSeries.inductionOn' with
  | singleton b =>
      obtain ⟨a, ha⟩ := hs b
      exact ⟨RelSeries.singleton _ a, rfl, ha⟩
  | snoc p b hb ih =>
      obtain ⟨q, hlen, hlast⟩ := ih
      obtain ⟨a, ha, hab⟩ := hu q.last b (hlast.symm ▸ hb)
      refine ⟨q.snoc a ha, ?_, ?_⟩
      · simp only [RelSeries.snoc_length, hlen]
      · simpa only [RelSeries.last_snoc] using hab
theorem krullDim_le_of_goingUp (f : α → β) (hs : Function.Surjective f)
    (hu : ∀ a b, f a < b → ∃ a', a < a' ∧ f a' = b) :
    Order.krullDim β ≤ Order.krullDim α := by
  unfold Order.krullDim
  refine iSup_le fun p => ?_
  obtain ⟨q, hlen, _⟩ := exists_chain_lift_last f hs hu p
  exact hlen ▸ le_iSup (fun q : LTSeries α => (q.length : WithBot ℕ∞)) q
end OrderLifting
section IntegralDimension
variable {A B : Type*} [CommRing A] [CommRing B]
theorem ringKrullDim_eq_of_integral_injective (f : A →+* B)
    (hf : Function.Injective f) (hi : f.IsIntegral) :
    ringKrullDim B = ringKrullDim A := by
  let : Algebra A B := f.toAlgebra
  have : Algebra.IsIntegral A B := ⟨hi⟩
  let c : PrimeSpectrum B → PrimeSpectrum A :=
    fun p => ⟨p.asIdeal.comap f, inferInstance⟩
  have hc : StrictMono c := by
    intro p q hpq
    obtain ⟨hpq', x, hxq, hxp⟩ := SetLike.lt_iff_le_and_exists.mp (show p.asIdeal < q.asIdeal from hpq)
    exact Ideal.comap_lt_comap_of_integral_mem_sdiff hpq' ⟨hxq, hxp⟩
      (Algebra.IsIntegral.isIntegral x)
  have hs : Function.Surjective c := by
    intro p
    obtain ⟨q, _, hq, hqp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
      p.asIdeal (⊥ : Ideal B) (by
        change RingHom.ker f ≤ p.asIdeal
        rw [(RingHom.injective_iff_ker_eq_bot f).mp hf]
        exact bot_le)
    exact ⟨⟨q, hq⟩, PrimeSpectrum.ext hqp⟩
  have hu : ∀ a b, c a < b → ∃ a', a < a' ∧ c a' = b := by
    intro a b hab
    obtain ⟨q, haq, hq, hqb⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime b.asIdeal a.asIdeal hab.le
    refine ⟨⟨q, hq⟩, lt_of_le_of_ne haq ?_, PrimeSpectrum.ext hqb⟩
    intro heq
    have he : c a = b := by
      rw [heq]
      exact PrimeSpectrum.ext hqb
    exact hab.ne he
  exact le_antisymm (Order.krullDim_le_of_strictMono c hc)
    (krullDim_le_of_goingUp c hs hu)
end IntegralDimension
variable (k R : Type*) [Field k] [CommRing R] [Nontrivial R] [Algebra k R]
  [Algebra.FiniteType k R]
theorem exists_finite_normalization_with_dimension :
    ∃ s : ℕ, ∃ g : MvPolynomial (Fin s) k →ₐ[k] R,
      Function.Injective g ∧ g.Finite ∧ ringKrullDim R = (s : WithBot ℕ∞) := by
  obtain ⟨s, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg k R
  refine ⟨s, g, hg, hfin, ?_⟩
  have hd := ringKrullDim_eq_of_integral_injective g.toRingHom hg hfin.to_isIntegral
  simpa only [MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field, ENat.card_eq_coe_natCard, Nat.card_fin, zero_add, WithBot.coe_natCast] using hd
end PiExponentJets.W24
end OAI
end

section -- OAI.NumberTheory.PiExponent.LocalAlgebra.AffineTranscendenceDimension
namespace OAI
namespace PiExponentJets.W24
section Normalization
variable (k B : Type*) [Field k] [CommRing B] [IsDomain B] [Algebra k B]
theorem normalization_trdeg_toNat (s : ℕ)
    (g : MvPolynomial (Fin s) k →ₐ[k] B)
    (hg : Function.Injective g) (hi : g.IsIntegral) :
    (Algebra.trdeg k B).toNat = s := by
  let : Algebra (MvPolynomial (Fin s) k) B := g.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin s) k) B :=
    IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  have : FaithfulSMul (MvPolynomial (Fin s) k) B :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) B := ⟨hi⟩
  have : Algebra.IsAlgebraic (MvPolynomial (Fin s) k) B :=
    ⟨fun x => (Algebra.IsIntegral.isIntegral x).isAlgebraic⟩
  have ht := congrArg Cardinal.toNat
    (lift_trdeg_add_eq k (MvPolynomial (Fin s) k) B)
  simpa [trdeg_eq_zero] using ht.symm
theorem finiteType_domain_krullDim_eq_trdeg [Algebra.FiniteType k B] :
    ringKrullDim B = ((Algebra.trdeg k B).toNat : WithBot ℕ∞) := by
  obtain ⟨s, g, hg, hfin, hdim⟩ := exists_finite_normalization_with_dimension k B
  rw [hdim, normalization_trdeg_toNat k B s g hg hfin.to_isIntegral]
end Normalization
section AlgebraicTower
variable (k B C : Type*) [Field k] [CommRing B] [IsDomain B]
  [CommRing C] [IsDomain C] [Algebra k B] [Algebra k C] [Algebra B C]
  [IsScalarTower k B C] [FaithfulSMul B C]
theorem trdeg_toNat_eq_of_algebraic_tower [Algebra.IsAlgebraic B C] :
    (Algebra.trdeg k B).toNat = (Algebra.trdeg k C).toNat := by
  have ht := congrArg Cardinal.toNat (lift_trdeg_add_eq k B C)
  simpa only [trdeg_eq_zero, Cardinal.lift_zero, add_zero, Cardinal.toNat_lift] using ht
theorem localization_trdeg_toNat_eq (M : Submonoid B) [IsLocalization M C] :
    (Algebra.trdeg k B).toNat = (Algebra.trdeg k C).toNat := by
  have : Algebra.IsAlgebraic B C := IsLocalization.isAlgebraic C M
  exact trdeg_toNat_eq_of_algebraic_tower k B C
end AlgebraicTower
variable (k F B C : Type*) [Field k] [Field F] [CommRing B] [IsDomain B]
  [CommRing C] [IsDomain C] [Algebra k F] [Algebra k B] [Algebra k C]
  [Algebra B C] [Algebra F C] [IsScalarTower k B C] [IsScalarTower k F C]
  [FaithfulSMul B C] [Algebra.FiniteType k B] [Algebra.FiniteType F C]
theorem coefficient_localization_dimension
    (M : Submonoid B) [IsLocalization M C]
    (hF : Algebra.trdeg k F < Cardinal.aleph0) :
    ringKrullDim C + ((Algebra.trdeg k F).toNat : WithBot ℕ∞) = ringKrullDim B := by
  have hFC : Algebra.trdeg F C < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType (R := F) (S := C)
  have ht := congrArg Cardinal.toNat (lift_trdeg_add_eq k F C)
  rw [Cardinal.toNat_lift_add_lift hF hFC, Cardinal.toNat_lift] at ht
  have hl := localization_trdeg_toNat_eq k B C M
  rw [finiteType_domain_krullDim_eq_trdeg F C,
    finiteType_domain_krullDim_eq_trdeg k B, hl, ← ht, Nat.cast_add]
  exact add_comm _ _
end PiExponentJets.W24
end OAI
end

section -- OAI.NumberTheory.PiExponent.LocalAlgebra.SerreDimensionShift
namespace OAI
namespace PiExponent.GeometrySupport.SerreDimensionShift
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
universe w v u t
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
theorem ext_eq_zero_of_shortExact (A : C) {S : ShortComplex C} (hS : S.ShortExact)
    (q : ℕ) (hmid : ∀ x : Ext.{w} A S.X₂ q, x = 0)
    (hleft : ∀ x : Ext.{w} A S.X₁ (q + 1), x = 0)
    (x : Ext.{w} A S.X₃ q) : x = 0 := by
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ A hS x rfl (hleft _)
  rw [hmid y, Ext.zero_comp] at hy
  exact hy.symm
theorem ext_eq_zero_of_biproduct (A : C) {J : Type*} [Fintype J]
    {B : J → C} {c : Bicone B} (hc : c.IsBilimit) (q : ℕ)
    (hzero : ∀ j, ∀ x : Ext.{w} A (B j) q, x = 0)
    (x : Ext.{w} A c.pt q) : x = 0 := by
  apply (Ext.addEquivBiproduct A hc q).injective
  ext j
  exact (hzero j _).trans ((map_zero (Ext.addEquivBiproduct A hc q)) ▸ rfl)
public structure AcyclicPresentation {ι : Type t} (A : C) (F : ι → ℕ → C) (i : ι) where
  kernel : ι
  shift : ℕ
  middle : ℕ → C
  left : ∀ n, F kernel n ⟶ middle n
  right : ∀ n, middle n ⟶ F i (shift + n)
  comp_zero : ∀ n, left n ≫ right n = 0
  shortExact : ∀ n, (ShortComplex.mk (left n) (right n) (comp_zero n)).ShortExact
  acyclic : ∀ n q, 0 < q → ∀ x : Ext.{w} A (middle n) q, x = 0
theorem eventual_ext_zero_of_presentations {ι : Type t} (A : C) (F : ι → ℕ → C)
    (l : ℕ)
    (hbound : ∀ i n q, l ≤ q → ∀ x : Ext.{w} A (F i n) q, x = 0)
    (presentation : ∀ i, AcyclicPresentation A F i)
    (q : ℕ) (hq : 0 < q) (i : ι) :
    ∃ N, ∀ n, N ≤ n → ∀ x : Ext.{w} A (F i n) q, x = 0 := by
  have hstep : ∀ r q, 0 < q → l ≤ q + r → ∀ i,
      ∃ N, ∀ n, N ≤ n → ∀ x : Ext.{w} A (F i n) q, x = 0 := by
    intro r
    induction r with
    | zero =>
      intro q hq hl i
      exact ⟨0, fun n _ x => hbound i n q (by simpa using hl) x⟩
    | succ r ih =>
      intro q hq hl i
      let P := presentation i
      obtain ⟨N, hN⟩ := ih (q + 1) (by omega) (by omega) P.kernel
      refine ⟨P.shift + N, fun n hn => ?_⟩
      have hnshift : P.shift ≤ n := by omega
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hnshift
      apply ext_eq_zero_of_shortExact A (P.shortExact t) q
      · exact P.acyclic t q hq
      · exact hN t (by omega)
  exact hstep l q hq (by omega) i
theorem eventual_all_positive_ext_zero_of_presentations {ι : Type t}
    (A : C) (F : ι → ℕ → C) (l : ℕ)
    (hbound : ∀ i n q, l ≤ q → ∀ x : Ext.{w} A (F i n) q, x = 0)
    (presentation : ∀ i, AcyclicPresentation A F i) (i : ι) :
    ∃ N, ∀ n, N ≤ n → ∀ q, 0 < q → ∀ x : Ext.{w} A (F i n) q, x = 0 := by
  classical
  have h : ∀ q : Fin l, ∃ N, ∀ n, N ≤ n →
      ∀ x : Ext.{w} A (F i n) (q.val + 1), x = 0 :=
    fun q => eventual_ext_zero_of_presentations A F l hbound presentation
      (q.val + 1) (by omega) i
  choose N hN using h
  refine ⟨Finset.univ.sup N, fun n hn q hq x => ?_⟩
  cases q with
  | zero => omega
  | succ q =>
    by_cases hl : l ≤ q + 1
    · exact hbound i n (q + 1) hl x
    · exact hN ⟨q, by omega⟩ n
        (le_trans (Finset.le_sup (f := N) (Finset.mem_univ _)) hn) x
end
end PiExponent.GeometrySupport.SerreDimensionShift
end OAI
end

section -- OAI.NumberTheory.PiExponent.LocalAlgebra.SubquotientLength
namespace OAI
namespace PiExponentJets.W22
open scoped BigOperators
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
public noncomputable def subquotientEquivImage (A B : Submodule R M) :
    (B ⧸ A.submoduleOf B) ≃ₗ[R] B.map A.mkQ := by
  let F : B →ₗ[R] M ⧸ A := A.mkQ.comp B.subtype
  have hker : LinearMap.ker F = A.submoduleOf B := by
    simp only [F, LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.submoduleOf]
  have hrange : LinearMap.range F = B.map A.mkQ := by
    simp only [F, LinearMap.range_comp, Submodule.range_subtype]
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (F.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange))
theorem quotient_length_step (A B : Submodule R M) (hAB : A ≤ B) :
    Module.length R (M ⧸ A) =
      Module.length R (B ⧸ A.submoduleOf B) + Module.length R (M ⧸ B) := by
  let T : Submodule R (M ⧸ A) := B.map A.mkQ
  have h := Module.length_eq_add_of_exact T.subtype T.mkQ
    (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)
    (LinearMap.exact_subtype_mkQ _)
  change Module.length R (M ⧸ A) = Module.length R (B.map A.mkQ) +
    Module.length R ((M ⧸ A) ⧸ B.map A.mkQ) at h
  rw [← (subquotientEquivImage A B).length_eq,
    (Submodule.quotientQuotientEquivQuotient A B hAB).length_eq] at h
  exact h
theorem quotient_length_eq_sum_and_last
    (N : ℕ → Submodule R M) (hmono : ∀ i, N i ≤ N (i + 1)) (n : ℕ) :
    Module.length R (M ⧸ N 0) =
      (∑ i ∈ Finset.range n,
        Module.length R (N (i + 1) ⧸ (N i).submoduleOf (N (i + 1)))) +
      Module.length R (M ⧸ N n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih, quotient_length_step (N n) (N (n + 1)) (hmono n),
      Finset.sum_range_succ, add_assoc]
theorem quotient_length_eq_sum_of_last_top
    (N : ℕ → Submodule R M) (hmono : ∀ i, N i ≤ N (i + 1))
    (n : ℕ) (htop : N n = ⊤) :
    Module.length R (M ⧸ N 0) =
      ∑ i ∈ Finset.range n,
        Module.length R (N (i + 1) ⧸ (N i).submoduleOf (N (i + 1))) := by
  have heq := congrArg (fun A : Submodule R M => Module.length R (M ⧸ A)) htop
  have hz : Module.length R (M ⧸ N n) = 0 := heq.trans Module.length_eq_zero
  simpa only [hz, add_zero] using quotient_length_eq_sum_and_last N hmono n
end PiExponentJets.W22
end OAI
end

section -- OAI.NumberTheory.PiExponent.LocalAlgebra.LocalIntersectionLength
namespace OAI
namespace PiExponentJets.W28.LocalIntersection
variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
theorem finite_length_kernel_eq_cokernel
    (u : M →ₗ[A] M) (hfin : IsFiniteLength A M) :
    Module.length A (LinearMap.ker u) =
      Module.length A (M ⧸ LinearMap.range u) := by
  have hk := Module.length_eq_add_of_exact (LinearMap.ker u).subtype
    (LinearMap.ker u).mkQ (Submodule.subtype_injective _)
    (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
  rw [u.quotKerEquivRange.length_eq] at hk
  have hr := Module.length_eq_add_of_exact (LinearMap.range u).subtype
    (LinearMap.range u).mkQ (Submodule.subtype_injective _)
    (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
  have hfiniteRange : Module.length A (LinearMap.range u) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr
      (hfin.of_injective (Submodule.subtype_injective (LinearMap.range u)))
  apply ENat.add_left_injective_of_ne_top hfiniteRange
  calc
    Module.length A (LinearMap.ker u) + Module.length A (LinearMap.range u) =
        Module.length A M := hk.symm
    _ = Module.length A (M ⧸ LinearMap.range u) +
        Module.length A (LinearMap.range u) := hr.trans (add_comm _ _)
public def quotientMul (I : Ideal A) (x : A) : (A ⧸ I) →ₗ[A] (A ⧸ I) :=
  x • LinearMap.id
@[simp] theorem quotientMul_apply (I : Ideal A) (x : A) (y : A ⧸ I) :
    quotientMul I x y = x • y := rfl
@[simp] theorem quotientMul_mk (I : Ideal A) (x a : A) :
    quotientMul I x (I.mkQ a) = I.mkQ (a * x) := by
  change x • I.mkQ a = I.mkQ (a * x)
  calc
    x • I.mkQ a = I.mkQ (x • a) := (I.mkQ.map_smul x a).symm
    _ = I.mkQ (a * x) := by rw [smul_eq_mul, mul_comm]
theorem quotientMul_kernel (I : Ideal A) (x : A) :
    LinearMap.ker (quotientMul I x) = Submodule.map I.mkQ (I.colon {x}) := by
  ext y
  constructor
  · intro hy
    obtain ⟨a, rfl⟩ := I.mkQ_surjective y
    have ha : a * x ∈ I := by
      have hz : quotientMul I x (I.mkQ a) = 0 := hy
      rw [quotientMul_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
      exact hz
    refine ⟨a, ?_, rfl⟩
    change a ∈ I.colon {x}
    simpa only [Submodule.mem_colon_singleton, smul_eq_mul] using ha
  · rintro ⟨a, ha, rfl⟩
    change a ∈ I.colon {x} at ha
    change quotientMul I x (I.mkQ a) = 0
    rw [quotientMul_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    simpa only [Submodule.mem_colon_singleton, smul_eq_mul] using ha
public noncomputable def colonQuotientEquivKernel (I : Ideal A) (x : A) :
    ((I.colon {x}) ⧸ I.submoduleOf (I.colon {x})) ≃ₗ[A]
      LinearMap.ker (quotientMul I x) :=
  (W22.subquotientEquivImage I (I.colon {x})).trans
    (LinearEquiv.ofEq _ _ (quotientMul_kernel I x).symm)
theorem quotientMul_range (I : Ideal A) (x : A) :
    LinearMap.range (quotientMul I x) = Submodule.map I.mkQ (Ideal.span {x}) := by
  have hcomp : (quotientMul I x).comp I.mkQ =
      I.mkQ.comp (LinearMap.toSpanSingleton A A x) := by
    apply LinearMap.ext
    intro a
    change quotientMul I x (I.mkQ a) = I.mkQ (a * x)
    exact quotientMul_mk I x a
  have hr := congrArg LinearMap.range hcomp
  simpa only [LinearMap.range_comp, Submodule.range_mkQ, Submodule.map_top,
    LinearMap.range_toSpanSingleton] using hr
public noncomputable def cokernelEquivCut (I : Ideal A) (x : A) :
    ((A ⧸ I) ⧸ LinearMap.range (quotientMul I x)) ≃ₗ[A]
      A ⧸ (I ⊔ Ideal.span {x}) :=
  (Submodule.quotEquivOfEq _ _ (quotientMul_range I x)).trans
    (Submodule.quotientQuotientEquivQuotientSup I (Ideal.span {x}))
theorem kernel_length_eq_colon (I : Ideal A) (x : A) :
    Module.length A (LinearMap.ker (quotientMul I x)) =
      Module.length A ((I.colon {x}) ⧸ I.submoduleOf (I.colon {x})) :=
  (colonQuotientEquivKernel I x).length_eq.symm
theorem cokernel_length_eq_cut (I : Ideal A) (x : A) :
    Module.length A ((A ⧸ I) ⧸ LinearMap.range (quotientMul I x)) =
      Module.length A (A ⧸ (I ⊔ Ideal.span {x})) :=
  (cokernelEquivCut I x).length_eq
theorem finite_length_cut_eq_colon (I : Ideal A) (x : A)
    (hfin : IsFiniteLength A (A ⧸ I)) :
    Module.length A (A ⧸ (I ⊔ Ideal.span {x})) =
      Module.length A ((I.colon {x}) ⧸ I.submoduleOf (I.colon {x})) := by
  rw [← cokernel_length_eq_cut, ← kernel_length_eq_colon]
  exact (finite_length_kernel_eq_cokernel (quotientMul I x) hfin).symm
theorem regular_colon_length_zero (I : Ideal A) (x : A)
    (hregular : Function.Injective (quotientMul I x)) :
    Module.length A ((I.colon {x}) ⧸ I.submoduleOf (I.colon {x})) = 0 := by
  rw [← kernel_length_eq_colon, LinearMap.ker_eq_bot.mpr hregular]
  exact Module.length_bot
end PiExponentJets.W28.LocalIntersection
end OAI
end

section -- OAI.NumberTheory.PiExponent.LocalAlgebra.LocalIntersectionPrimeFactors
namespace OAI
namespace PiExponentJets.W28.LocalIntersection
variable {A : Type*} [CommRing A]
theorem prime_quotientMul_injective (P : Ideal A) [P.IsPrime]
    (x : A) (hx : x ∉ P) : Function.Injective (quotientMul P x) := by
  have hx0 : Ideal.Quotient.mk P x ≠ 0 := by
    simpa only [ne_eq, Ideal.Quotient.eq_zero_iff_mem] using hx
  intro y z hyz
  change x • y = x • z at hyz
  simp only [Algebra.smul_def] at hyz
  exact mul_left_cancel₀ hx0 hyz
theorem prime_colon_length_zero (P : Ideal A) [P.IsPrime]
    (x : A) (hx : x ∉ P) :
    Module.length A ((P.colon {x}) ⧸ P.submoduleOf (P.colon {x})) = 0 :=
  regular_colon_length_zero P x (prime_quotientMul_injective P x hx)
theorem quotientMul_eq_zero_of_mem (P : Ideal A) (x : A) (hx : x ∈ P) :
    quotientMul P x = 0 := by
  apply LinearMap.ext
  intro y
  obtain ⟨a, rfl⟩ := P.mkQ_surjective y
  change quotientMul P x (P.mkQ a) = 0
  rw [quotientMul_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact P.mul_mem_left a hx
public noncomputable def minimalPrimeCutSum [IsNoetherianRing A]
    (I : Ideal A) (x : A) : ℕ∞ := by
  classical
  letI : Fintype I.minimalPrimes :=
    (I.finite_minimalPrimes_of_isNoetherianRing A).fintype
  exact ∑ P : I.minimalPrimes,
    letI : P.val.IsPrime := P.property.1.1
    Module.length (Localization.AtPrime P.val)
      (Localization.AtPrime P.val ⧸
        I.map (algebraMap A (Localization.AtPrime P.val))) *
      Module.length A (A ⧸ (P.val ⊔ Ideal.span {x}))
public def LocalOneCutLengthStatement (A : Type*) [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] : Prop :=
  ∀ (I : Ideal A) (x : A),
    ringKrullDim (A ⧸ I) = 1 →
    Function.Injective (quotientMul I x) →
    (I ⊔ Ideal.span {x}).IsPrimary →
    (I ⊔ Ideal.span {x}).radical = IsLocalRing.maximalIdeal A →
    Module.length A (A ⧸ (I ⊔ Ideal.span {x})) = minimalPrimeCutSum I x
end PiExponentJets.W28.LocalIntersection
end OAI
end

section -- OAI.NumberTheory.PiExponent.LocalAlgebra.LocalIntersectionDimensionOne
namespace OAI
namespace PiExponentJets.W28.LocalIntersection
variable {A : Type*} [CommRing A]
theorem maximal_factor_cut_eq_colon (P : Ideal A) [P.IsMaximal] (x : A) :
    Module.length A (A ⧸ (P ⊔ Ideal.span {x})) =
      Module.length A ((P.colon {x}) ⧸ P.submoduleOf (P.colon {x})) := by
  let : IsSimpleModule A (A ⧸ P) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp inferInstance)
  apply finite_length_cut_eq_colon P x
  apply Module.length_ne_top_iff.mp
  rw [Module.length_eq_one A (A ⧸ P)]
  exact ENat.one_ne_top
theorem regular_not_mem_minimalPrime (x : A) (hx : x ∈ nonZeroDivisors A)
    (P : Ideal A) (hP : P ∈ minimalPrimes A) : x ∉ P := by
  exact fun hxP => Set.disjoint_left.mp
    (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hP) hxP hx
theorem dimension_one_prime_factor_dichotomy
    [Ring.KrullDimLE 1 A] [IsLocalRing A]
    (x : A) (hx : x ∈ nonZeroDivisors A)
    (P : Ideal A) [P.IsPrime] :
    (P ∈ minimalPrimes A ∧ Function.Injective (quotientMul P x)) ∨
    (P = IsLocalRing.maximalIdeal A ∧
      Module.length A (A ⧸ (P ⊔ Ideal.span {x})) =
        Module.length A ((P.colon {x}) ⧸ P.submoduleOf (P.colon {x}))) := by
  rcases (Ring.krullDimLE_one_iff.mp inferInstance) P inferInstance with hP | hP
  · exact Or.inl ⟨hP,
      prime_quotientMul_injective P x (regular_not_mem_minimalPrime x hx P hP)⟩
  · let : P.IsMaximal := hP
    exact Or.inr ⟨IsLocalRing.eq_maximalIdeal hP, maximal_factor_cut_eq_colon P x⟩
end PiExponentJets.W28.LocalIntersection
end OAI
end

section -- OAI.NumberTheory.PiExponent.LocalAlgebra.LocalIntersectionTransport
namespace OAI
namespace PiExponentJets.W28.LocalIntersection
variable {A M N : Type*} [CommRing A]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
theorem map_scalar_kernel (e : M ≃ₗ[A] N) (x : A) :
    (LinearMap.ker (x • (LinearMap.id : M →ₗ[A] M))).map e.toLinearMap =
      LinearMap.ker (x • (LinearMap.id : N →ₗ[A] N)) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    change x • e z = 0
    change x • z = 0 at hz
    rw [← map_smul, hz, map_zero]
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    change x • e.symm y = 0
    change x • y = 0 at hy
    rw [← map_smul, hy, map_zero]
theorem map_scalar_range (e : M ≃ₗ[A] N) (x : A) :
    (LinearMap.range (x • (LinearMap.id : M →ₗ[A] M))).map e.toLinearMap =
      LinearMap.range (x • (LinearMap.id : N →ₗ[A] N)) := by
  ext y
  constructor
  · rintro ⟨z, ⟨w, rfl⟩, rfl⟩
    refine ⟨e w, ?_⟩
    change x • e w = e (x • w)
    exact (map_smul e x w).symm
  · rintro ⟨z, rfl⟩
    refine ⟨x • e.symm z, ⟨e.symm z, rfl⟩, ?_⟩
    change e (x • e.symm z) = x • z
    rw [map_smul, e.apply_symm_apply]
public noncomputable def scalarKernelEquiv (e : M ≃ₗ[A] N) (x : A) :
    LinearMap.ker (x • (LinearMap.id : M →ₗ[A] M)) ≃ₗ[A]
      LinearMap.ker (x • (LinearMap.id : N →ₗ[A] N)) :=
  e.ofSubmodules _ _ (map_scalar_kernel e x)
public noncomputable def scalarCokernelEquiv (e : M ≃ₗ[A] N) (x : A) :
    (M ⧸ LinearMap.range (x • (LinearMap.id : M →ₗ[A] M))) ≃ₗ[A]
      (N ⧸ LinearMap.range (x • (LinearMap.id : N →ₗ[A] N))) :=
  Submodule.Quotient.equiv _ _ e (map_scalar_range e x)
theorem scalar_kernel_length_eq (e : M ≃ₗ[A] N) (x : A) :
    Module.length A (LinearMap.ker (x • (LinearMap.id : M →ₗ[A] M))) =
      Module.length A (LinearMap.ker (x • (LinearMap.id : N →ₗ[A] N))) :=
  (scalarKernelEquiv e x).length_eq
theorem scalar_cokernel_length_eq (e : M ≃ₗ[A] N) (x : A) :
    Module.length A (M ⧸ LinearMap.range (x • (LinearMap.id : M →ₗ[A] M))) =
      Module.length A (N ⧸ LinearMap.range (x • (LinearMap.id : N →ₗ[A] N))) :=
  (scalarCokernelEquiv e x).length_eq
theorem cyclic_factor_kernel_length (I : Ideal A) (f x : A) :
    Module.length A (LinearMap.ker (x • (LinearMap.id :
      (↥(I ⊔ Ideal.span {f}) ⧸ I.submoduleOf (I ⊔ Ideal.span {f})) →ₗ[A]
      (↥(I ⊔ Ideal.span {f}) ⧸ I.submoduleOf (I ⊔ Ideal.span {f}))))) =
    Module.length A (((I.colon {f}).colon {x}) ⧸
      (I.colon {f}).submoduleOf ((I.colon {f}).colon {x})) := by
  rw [scalar_kernel_length_eq (W22.cyclicFactorEquiv I f).symm x]
  exact kernel_length_eq_colon (I.colon {f}) x
theorem cyclic_factor_cokernel_length (I : Ideal A) (f x : A) :
    Module.length A
      ((↥(I ⊔ Ideal.span {f}) ⧸ I.submoduleOf (I ⊔ Ideal.span {f})) ⧸
        LinearMap.range (x • (LinearMap.id :
          (↥(I ⊔ Ideal.span {f}) ⧸ I.submoduleOf (I ⊔ Ideal.span {f})) →ₗ[A]
          (↥(I ⊔ Ideal.span {f}) ⧸ I.submoduleOf (I ⊔ Ideal.span {f}))))) =
      Module.length A (A ⧸ ((I.colon {f}) ⊔ Ideal.span {x})) := by
  rw [scalar_cokernel_length_eq (W22.cyclicFactorEquiv I f).symm x]
  exact cokernel_length_eq_cut (I.colon {f}) x
end PiExponentJets.W28.LocalIntersection
end OAI
end

section -- OAI.NumberTheory.PiExponent.LocalAlgebra.LocalIntersectionExactStep
namespace OAI
namespace PiExponentJets.W28.LocalIntersection
variable {A M₁ M₂ M₃ : Type*} [CommRing A]
  [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂]
  [AddCommGroup M₃] [Module A M₃]
theorem scalar_euler_cross_add (x : A)
    (f : M₁ →ₗ[A] M₂) (g : M₂ →ₗ[A] M₃)
    (hExact : Function.Exact f g) (hf : Function.Injective f)
    (hg : Function.Surjective g) :
    Module.length A (M₂ ⧸ LinearMap.range (x • (LinearMap.id : M₂ →ₗ[A] M₂))) +
        Module.length A (LinearMap.ker (x • (LinearMap.id : M₁ →ₗ[A] M₁))) +
        Module.length A (LinearMap.ker (x • (LinearMap.id : M₃ →ₗ[A] M₃))) =
      Module.length A (LinearMap.ker (x • (LinearMap.id : M₂ →ₗ[A] M₂))) +
        Module.length A (M₁ ⧸ LinearMap.range (x • (LinearMap.id : M₁ →ₗ[A] M₁))) +
        Module.length A (M₃ ⧸ LinearMap.range (x • (LinearMap.id : M₃ →ₗ[A] M₃))) := by
  apply EndomorphismEuler.endomorphism_euler_cross_add
    (x • LinearMap.id) (x • LinearMap.id) (x • LinearMap.id) f g hExact
  · ext m
    exact map_smul f x m
  · ext m
    exact map_smul g x m
  · exact hf
  · exact hg
theorem cyclic_ideal_step_cross_add (I : Ideal A) (f x : A) :
    Module.length A (A ⧸ (I ⊔ Ideal.span {x})) +
        Module.length A (((I.colon {f}).colon {x}) ⧸
          (I.colon {f}).submoduleOf ((I.colon {f}).colon {x})) +
        Module.length A (((I ⊔ Ideal.span {f}).colon {x}) ⧸
          (I ⊔ Ideal.span {f}).submoduleOf ((I ⊔ Ideal.span {f}).colon {x})) =
      Module.length A ((I.colon {x}) ⧸ I.submoduleOf (I.colon {x})) +
        Module.length A (A ⧸ ((I.colon {f}) ⊔ Ideal.span {x})) +
        Module.length A (A ⧸ ((I ⊔ Ideal.span {f}) ⊔ Ideal.span {x})) := by
  let J : Ideal A := I ⊔ Ideal.span {f}
  let T : Submodule A (A ⧸ I) := Submodule.map I.mkQ J
  let eT : (A ⧸ I.colon {f}) ≃ₗ[A] T :=
    (W22.cyclicFactorEquiv I f).trans (W22.subquotientEquivImage I J)
  let eQ : ((A ⧸ I) ⧸ T) ≃ₗ[A] (A ⧸ J) :=
    Submodule.quotientQuotientEquivQuotient I J le_sup_left
  have h := scalar_euler_cross_add x T.subtype T.mkQ
    (LinearMap.exact_subtype_mkQ T) (Submodule.subtype_injective T)
    (Submodule.mkQ_surjective T)
  rw [scalar_kernel_length_eq eT.symm x, scalar_kernel_length_eq eQ x,
    scalar_cokernel_length_eq eT.symm x, scalar_cokernel_length_eq eQ x] at h
  change Module.length A ((A ⧸ I) ⧸ LinearMap.range (quotientMul I x)) +
      Module.length A (LinearMap.ker (quotientMul (I.colon {f}) x)) +
      Module.length A (LinearMap.ker (quotientMul J x)) =
    Module.length A (LinearMap.ker (quotientMul I x)) +
      Module.length A ((A ⧸ I.colon {f}) ⧸ LinearMap.range (quotientMul (I.colon {f}) x)) +
      Module.length A ((A ⧸ J) ⧸ LinearMap.range (quotientMul J x)) at h
  simpa only [cokernel_length_eq_cut, kernel_length_eq_colon, J] using h
end PiExponentJets.W28.LocalIntersection
end OAI
end

section -- OAI.NumberTheory.PiExponent.LocalAlgebra.LocalizedFiltrationLength
namespace OAI
namespace PiExponentJets.W22
open scoped BigOperators Classical
variable {R : Type*} [CommRing R]
theorem localized_cyclic_filtration_length
    (I Q : Ideal R) [Q.IsPrime] (hQ : Q ∈ I.minimalPrimes)
    (J : ℕ → Ideal R) (hmono : ∀ i, J i ≤ J (i + 1))
    (hstart : J 0 = I) (n : ℕ) (hend : J n = ⊤)
    (f : ℕ → R)
    (hstep : ∀ i < n, J (i + 1) = J i ⊔ Ideal.span {f i})
    (hprime : ∀ i < n, ((J i).colon {f i}).IsPrime) :
    Module.length (Localization.AtPrime Q)
      (Localization.AtPrime Q ⧸ I.map (algebraMap R (Localization.AtPrime Q))) =
      ∑ i ∈ Finset.range n, if (J i).colon {f i} = Q then 1 else 0 := by
  let L := Localization.AtPrime Q
  let N : ℕ → Ideal L := fun i => (J i).map (algebraMap R L)
  have hNmono : ∀ i, N i ≤ N (i + 1) := fun i => Ideal.map_mono (hmono i)
  have hNtop : N n = ⊤ := by simp only [N, hend, Ideal.map_top]
  have hstartlen := congrArg
    (fun A : Ideal R => Module.length L (L ⧸ A.map (algebraMap R L))) hstart
  have hlen := quotient_length_eq_sum_of_last_top N hNmono n hNtop
  have hbase : I ≤ J 0 := hstart.symm.le
  have hIle : ∀ i, I ≤ J i := fun i =>
    hbase.trans ((monotone_nat_of_le_succ hmono) (Nat.zero_le i))
  calc
    _ = Module.length L (L ⧸ N 0) := hstartlen.symm
    _ = ∑ i ∈ Finset.range n,
        Module.length L (N (i + 1) ⧸ (N i).submoduleOf (N (i + 1))) := hlen
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      have hin : i < n := Finset.mem_range.mp hi
      let := hprime i hin
      have hIP : I ≤ (J i).colon {f i} := by
        intro a ha
        apply Submodule.mem_colon_singleton.mpr
        exact (J i).mul_mem_right (f i) (hIle i ha)
      have heq : Module.length L (N (i + 1) ⧸ (N i).submoduleOf (N (i + 1))) =
          Module.length L (L ⧸ ((J i).colon {f i}).map (algebraMap R L)) := by
        have htransport := congrArg
          (fun K : Ideal R => Module.length L
            (↥(K.map (algebraMap R L)) ⧸
              ((J i).map (algebraMap R L)).submoduleOf (K.map (algebraMap R L))))
          (hstep i hin)
        exact htransport.trans
          (primeLocalizedCyclicFactorEquiv Q (J i) (f i)).symm.length_eq
      rw [heq]
      exact localized_prime_factor_length I ((J i).colon {f i}) Q hQ hIP
end PiExponentJets.W22
end OAI
end

section -- OAI.NumberTheory.PiExponent.LocalAlgebra.LocalIntersectionPrimeFiltration
namespace OAI
namespace PiExponentJets.W28.LocalIntersection
open scoped BigOperators
variable {A : Type*} [CommRing A] [IsNoetherianRing A]
omit [IsNoetherianRing A] in
theorem quotient_annihilator_eq_colon (J : Ideal A) (f : A) :
    (⊥ : Submodule A (A ⧸ J)).colon {J.mkQ f} = J.colon {f} := by
  ext a
  simp only [Submodule.mem_colon_singleton, Submodule.mem_bot]
  change a • J.mkQ f = 0 ↔ a * f ∈ J
  rw [← J.mkQ.map_smul, smul_eq_mul, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
theorem exists_cyclic_prime_filtration_nat :
    ∃ (n : ℕ) (J : ℕ → Ideal A) (f : ℕ → A),
      (∀ i, J i ≤ J (i + 1)) ∧ J 0 = ⊥ ∧ J n = ⊤ ∧
      ∀ i < n, ((J i).colon {f i}).IsPrime ∧
        J (i + 1) = J i ⊔ Ideal.span {f i} := by
  classical
  obtain ⟨s, hshead, hslast⟩ :=
    IsNoetherianRing.exists_relSeries_isQuotientEquivQuotientPrime A A
  have hsmono : Monotone s := Fin.monotone_iff_le_succ.mpr fun i => (s.step i).1
  let J : ℕ → Ideal A := fun i =>
    s ⟨min i s.length, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hd : ∀ i : Fin s.length, ∃ f : A,
      ((s i.castSucc).colon {f}).IsPrime ∧
        s i.succ = s i.castSucc ⊔ Ideal.span {f} := by
    intro i
    obtain ⟨f, hp, hf⟩ :=
      Submodule.isQuotientEquivQuotientPrime_iff.mp (s.step i)
    exact ⟨f, by simpa only [quotient_annihilator_eq_colon] using hp, hf⟩
  let generators : Fin s.length → A := fun i => (hd i).choose
  let f : ℕ → A := fun i => if hi : i < s.length then generators ⟨i, hi⟩ else 0
  refine ⟨s.length, J, f, ?_, ?_, ?_, ?_⟩
  · intro i
    apply hsmono
    exact min_le_min_right s.length (Nat.le_succ i)
  · change s.head = (⊥ : Submodule A A)
    exact hshead
  · simpa only [J, min_self, RelSeries.last, Fin.last] using hslast
  · intro i hi
    have hleft : J i = s (Fin.castSucc ⟨i, hi⟩) := by
      apply congrArg s
      apply Fin.ext
      exact min_eq_left (Nat.le_of_lt hi)
    have hright : J (i + 1) = s (Fin.succ ⟨i, hi⟩) := by
      apply congrArg s
      apply Fin.ext
      exact min_eq_left (Nat.succ_le_of_lt hi)
    simpa only [f, dif_pos hi, generators, hleft, hright] using (hd ⟨i, hi⟩).choose_spec
theorem exists_cyclic_filtration_all_local_counts :
    ∃ (n : ℕ) (J : ℕ → Ideal A) (f : ℕ → A),
      (∀ i, J i ≤ J (i + 1)) ∧ J 0 = ⊥ ∧ J n = ⊤ ∧
      (∀ i < n, ((J i).colon {f i}).IsPrime ∧
        J (i + 1) = J i ⊔ Ideal.span {f i}) ∧
      ∀ (P : Ideal A) [P.IsPrime], P ∈ minimalPrimes A →
        Module.length (Localization.AtPrime P)
          (Localization.AtPrime P ⧸ (⊥ : Ideal A).map
            (algebraMap A (Localization.AtPrime P))) =
          ∑ i ∈ Finset.range n, if (J i).colon {f i} = P then 1 else 0 := by
  obtain ⟨n, J, f, hmono, hstart, hend, hstep⟩ :=
    exists_cyclic_prime_filtration_nat (A := A)
  refine ⟨n, J, f, hmono, hstart, hend, hstep, ?_⟩
  intro P hP hp
  exact W22.localized_cyclic_filtration_length ⊥ P hp J hmono hstart n hend f
    (fun i hi => (hstep i hi).2) (fun i hi => (hstep i hi).1)
end PiExponentJets.W28.LocalIntersection
end OAI
end

section -- OAI.NumberTheory.PiExponent.Cohomology.LocalIntersectionEulerFiltration
namespace OAI
namespace PiExponentJets.W28.LocalIntersection
open scoped BigOperators
variable {A : Type*} [CommRing A]
public noncomputable def cutEuler (I : Ideal A) (x : A) : ℤ :=
  ((Module.length A (A ⧸ (I ⊔ Ideal.span {x}))).toNat : ℤ) -
    (Module.length A ((I.colon {x}) ⧸ I.submoduleOf (I.colon {x}))).toNat
private theorem finite_cross_add_to_integer
    (a b c d e f : ℕ∞) (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hc : c ≠ ⊤)
    (hd : d ≠ ⊤) (he : e ≠ ⊤) (hf : f ≠ ⊤)
    (h : a + b + c = d + e + f) :
    (a.toNat : ℤ) - d.toNat =
      ((e.toNat : ℤ) - b.toNat) + ((f.toNat : ℤ) - c.toNat) := by
  lift a to ℕ using ha
  lift b to ℕ using hb
  lift c to ℕ using hc
  lift d to ℕ using hd
  lift e to ℕ using he
  lift f to ℕ using hf
  have hn : a + b + c = d + e + f := by exact_mod_cast h
  simp only [ENat.toNat_natCast]
  omega
theorem cutEuler_cyclic_step (I : Ideal A) (f x : A)
    (hcut : ∀ J : Ideal A, Module.length A (A ⧸ (J ⊔ Ideal.span {x})) ≠ ⊤)
    (hker : ∀ J : Ideal A,
      Module.length A ((J.colon {x}) ⧸ J.submoduleOf (J.colon {x})) ≠ ⊤) :
    cutEuler I x = cutEuler (I.colon {f}) x + cutEuler (I ⊔ Ideal.span {f}) x := by
  exact finite_cross_add_to_integer _ _ _ _ _ _
    (hcut I) (hker (I.colon {f})) (hker (I ⊔ Ideal.span {f}))
    (hker I) (hcut (I.colon {f})) (hcut (I ⊔ Ideal.span {f}))
    (cyclic_ideal_step_cross_add I f x)
@[simp] theorem cutEuler_top (x : A) : cutEuler (⊤ : Ideal A) x = 0 := by
  simp [cutEuler, Module.length_eq_zero]
theorem cutEuler_filtration (J : ℕ → Ideal A) (f : ℕ → A) (x : A) (n : ℕ)
    (hstep : ∀ i < n, J (i + 1) = J i ⊔ Ideal.span {f i})
    (hcut : ∀ I : Ideal A, Module.length A (A ⧸ (I ⊔ Ideal.span {x})) ≠ ⊤)
    (hker : ∀ I : Ideal A,
      Module.length A ((I.colon {x}) ⧸ I.submoduleOf (I.colon {x})) ≠ ⊤) :
    cutEuler (J 0) x = (∑ i ∈ Finset.range n, cutEuler ((J i).colon {f i}) x) +
      cutEuler (J n) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi)),
      cutEuler_cyclic_step (J n) (f n) x hcut hker,
      ← hstep n (Nat.lt_succ_self n), Finset.sum_range_succ, add_assoc]
theorem exists_prime_factor_euler_sum [IsNoetherianRing A] (x : A)
    (hcut : ∀ I : Ideal A, Module.length A (A ⧸ (I ⊔ Ideal.span {x})) ≠ ⊤)
    (hker : ∀ I : Ideal A,
      Module.length A ((I.colon {x}) ⧸ I.submoduleOf (I.colon {x})) ≠ ⊤) :
    ∃ (n : ℕ) (J : ℕ → Ideal A) (f : ℕ → A),
      (∀ i, J i ≤ J (i + 1)) ∧ J 0 = ⊥ ∧ J n = ⊤ ∧
      (∀ i < n, ((J i).colon {f i}).IsPrime ∧
        J (i + 1) = J i ⊔ Ideal.span {f i}) ∧
      cutEuler (⊥ : Ideal A) x = ∑ i ∈ Finset.range n, cutEuler ((J i).colon {f i}) x := by
  obtain ⟨n, J, f, hm, h0, hn, hs⟩ := exists_cyclic_prime_filtration_nat (A := A)
  refine ⟨n, J, f, hm, h0, hn, hs, ?_⟩
  simpa only [h0, hn, cutEuler_top, add_zero] using
    cutEuler_filtration J f x n (fun i hi => (hs i hi).2) hcut hker
end PiExponentJets.W28.LocalIntersection
end OAI
end

section -- OAI.NumberTheory.PiExponent.Cohomology.LocalIntersectionRegularEuler
namespace OAI
namespace PiExponentJets.W28.LocalIntersection
open scoped BigOperators Classical
variable {A : Type*} [CommRing A] [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
theorem regular_cut_length_ne_top (x : A) (hx : x ∈ nonZeroDivisors A) (I : Ideal A) :
    Module.length A (A ⧸ (I ⊔ Ideal.span {x})) ≠ ⊤ := by
  rw [← cokernel_length_eq_cut]
  exact Module.length_ne_top_iff.mpr
    (W06.isFiniteLength_coker_parameter_mul (M := A ⧸ I) hx)
theorem regular_colon_length_ne_top (x : A) (hx : x ∈ nonZeroDivisors A) (I : Ideal A) :
    Module.length A ((I.colon {x}) ⧸ I.submoduleOf (I.colon {x})) ≠ ⊤ := by
  rw [← kernel_length_eq_colon]
  exact Module.length_ne_top_iff.mpr
    (W06.isFiniteLength_ker_parameter_mul (M := A ⧸ I) hx)
omit [IsNoetherianRing A] [Ring.KrullDimLE 1 A] in
theorem regular_colon_bot (x : A) (hx : x ∈ nonZeroDivisors A) :
    (⊥ : Ideal A).colon {x} = ⊥ := by
  ext a
  simp only [Submodule.mem_colon_singleton, smul_eq_mul, Submodule.mem_bot]
  exact mul_right_mem_nonZeroDivisors_eq_zero_iff hx
omit [IsNoetherianRing A] [Ring.KrullDimLE 1 A] in
theorem cutEuler_bot_regular (x : A) (hx : x ∈ nonZeroDivisors A) :
    cutEuler (⊥ : Ideal A) x =
      ((Module.length A (A ⧸ Ideal.span {x})).toNat : ℤ) := by
  have hz : Module.length A
      (((⊥ : Ideal A).colon {x}) ⧸ (⊥ : Ideal A).submoduleOf ((⊥ : Ideal A).colon {x})) = 0 := by
    rw [regular_colon_bot x hx]
    exact Module.length_eq_zero
  have hlen : Module.length A (A ⧸ ((⊥ : Ideal A) ⊔ Ideal.span {x})) =
      Module.length A (A ⧸ Ideal.span {x}) :=
    (Submodule.quotEquivOfEq _ _ (bot_sup_eq (Ideal.span {x}))).length_eq
  simp only [cutEuler, hz, ENat.toNat_zero, Nat.cast_zero, sub_zero]
  exact congrArg (fun n : ℕ∞ => (n.toNat : ℤ)) hlen
omit [IsNoetherianRing A] in
theorem cutEuler_prime_regular [IsLocalRing A]
    (x : A) (hx : x ∈ nonZeroDivisors A) (P : Ideal A) [P.IsPrime] :
    cutEuler P x = if P ∈ minimalPrimes A then
      ((Module.length A (A ⧸ (P ⊔ Ideal.span {x}))).toNat : ℤ) else 0 := by
  classical
  by_cases hp : P ∈ minimalPrimes A
  · have hz := prime_colon_length_zero P x (regular_not_mem_minimalPrime x hx P hp)
    simp [cutEuler, hp, hz]
  · rcases dimension_one_prime_factor_dichotomy x hx P with hmin | hmax
    · exact False.elim (hp hmin.1)
    · simp only [hp, ↓reduceIte, cutEuler, hmax.2, sub_self]
theorem exists_regular_onecut_sum_and_local_counts [IsLocalRing A]
    (x : A) (hx : x ∈ nonZeroDivisors A) :
    ∃ (n : ℕ) (J : ℕ → Ideal A) (f : ℕ → A),
      (∀ i < n, ((J i).colon {f i}).IsPrime) ∧
      (((Module.length A (A ⧸ Ideal.span {x})).toNat : ℤ) =
        ∑ i ∈ Finset.range n, if (J i).colon {f i} ∈ minimalPrimes A then
          ((Module.length A (A ⧸ ((J i).colon {f i} ⊔ Ideal.span {x}))).toNat : ℤ) else 0) ∧
      ∀ (P : Ideal A) [P.IsPrime], P ∈ minimalPrimes A →
        Module.length (Localization.AtPrime P)
          (Localization.AtPrime P ⧸ (⊥ : Ideal A).map
            (algebraMap A (Localization.AtPrime P))) =
          ∑ i ∈ Finset.range n, if (J i).colon {f i} = P then 1 else 0 := by
  classical
  obtain ⟨n, J, f, hm, h0, hn, hs, hcounts⟩ :=
    exists_cyclic_filtration_all_local_counts (A := A)
  refine ⟨n, J, f, (fun i hi => (hs i hi).1), ?_, hcounts⟩
  have he := cutEuler_filtration J f x n (fun i hi => (hs i hi).2)
    (regular_cut_length_ne_top x hx) (regular_colon_length_ne_top x hx)
  rw [h0, hn, cutEuler_top, add_zero, cutEuler_bot_regular x hx] at he
  refine he.trans (Finset.sum_congr rfl ?_)
  intro i hi
  let : ((J i).colon {f i}).IsPrime := (hs i (Finset.mem_range.mp hi)).1
  exact cutEuler_prime_regular x hx ((J i).colon {f i})
end PiExponentJets.W28.LocalIntersection
end OAI
end

section -- OAI.NumberTheory.PiExponent.LocalAlgebra.LocalIntersectionMinimalSum
namespace OAI
namespace PiExponentJets.W28.LocalIntersection
open scoped BigOperators Classical
variable {A : Type*} [CommRing A] [IsNoetherianRing A]
  [Ring.KrullDimLE 1 A] [IsLocalRing A]
omit [IsNoetherianRing A] [Ring.KrullDimLE 1 A] [IsLocalRing A] in
private theorem subtype_indicator_sum
    (S : Set (Ideal A)) [Fintype S] (P : Ideal A) (w : Ideal A → ℕ∞) :
    (∑ Q : S, if P = Q.val then w Q.val else 0) =
      if P ∈ S then w P else 0 := by
  classical
  by_cases hp : P ∈ S
  · rw [if_pos hp]
    calc
      (∑ Q : S, if P = Q.val then w Q.val else 0) =
          (if P = P then w P else 0) := by
        apply Finset.sum_eq_single (⟨P, hp⟩ : S)
        · intro Q hQ hne
          have hne' : P ≠ Q.val := by
            intro h
            apply hne
            exact Subtype.ext h.symm
          simp only [hne', ↓reduceIte]
        · simp
      _ = w P := if_pos rfl
  · rw [if_neg hp]
    apply Finset.sum_eq_zero
    intro Q hQ
    have hne : P ≠ Q.val := fun h => hp (h.symm ▸ Q.property)
    simp only [hne, ↓reduceIte]
theorem regular_ring_onecut_length (x : A) (hx : x ∈ nonZeroDivisors A) :
    Module.length A (A ⧸ Ideal.span {x}) =
      minimalPrimeCutSum (⊥ : Ideal A) x := by
  classical
  obtain ⟨n, J, f, hp, he, hcounts⟩ := exists_regular_onecut_sum_and_local_counts x hx
  let ps : ℕ → Ideal A := fun i => (J i).colon {f i}
  let w : Ideal A → ℕ∞ := fun P => Module.length A (A ⧸ (P ⊔ Ideal.span {x}))
  have hsumNat : (Module.length A (A ⧸ Ideal.span {x})).toNat =
      ∑ i ∈ Finset.range n, if ps i ∈ minimalPrimes A then (w (ps i)).toNat else 0 := by
    exact_mod_cast he
  have hsumENat : ((Module.length A (A ⧸ Ideal.span {x})).toNat : ℕ∞) =
      ∑ i ∈ Finset.range n, if ps i ∈ minimalPrimes A then ((w (ps i)).toNat : ℕ∞) else 0 := by
    exact_mod_cast hsumNat
  have hzeroCut : Module.length A (A ⧸ Ideal.span {x}) ≠ ⊤ := by
    exact Module.length_ne_top_iff.mpr (isFiniteLength_quotient_span_singleton A hx)
  rw [ENat.natCast_toNat hzeroCut] at hsumENat
  have hsum : Module.length A (A ⧸ Ideal.span {x}) =
      ∑ i ∈ Finset.range n, if ps i ∈ minimalPrimes A then w (ps i) else 0 := by
    refine hsumENat.trans (Finset.sum_congr rfl ?_)
    intro i hi
    split_ifs with hmin
    · exact ENat.natCast_toNat (regular_cut_length_ne_top x hx (ps i))
    · rfl
  let : Fintype ((⊥ : Ideal A).minimalPrimes) :=
    ((⊥ : Ideal A).finite_minimalPrimes_of_isNoetherianRing A).fintype
  have hterm (P : (⊥ : Ideal A).minimalPrimes) :
      (letI : P.val.IsPrime := P.property.1.1
       Module.length (Localization.AtPrime P.val)
          (Localization.AtPrime P.val ⧸ (⊥ : Ideal A).map
            (algebraMap A (Localization.AtPrime P.val))) * w P.val) =
        ∑ i ∈ Finset.range n, if ps i = P.val then w P.val else 0 := by
    let : P.val.IsPrime := P.property.1.1
    rw [hcounts P.val P.property, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : ps i = P.val
    · simp only [ps] at h
      simp only [h, ↓reduceIte, one_mul, ps]
    · simp only [ps] at h
      simp only [h, ↓reduceIte, zero_mul, ps]
  calc
    Module.length A (A ⧸ Ideal.span {x}) =
        ∑ i ∈ Finset.range n, if ps i ∈ minimalPrimes A then w (ps i) else 0 := hsum
    _ = ∑ i ∈ Finset.range n, ∑ P : (⊥ : Ideal A).minimalPrimes,
        if ps i = P.val then w P.val else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (subtype_indicator_sum ((⊥ : Ideal A).minimalPrimes) (ps i) w).symm
    _ = ∑ P : (⊥ : Ideal A).minimalPrimes, ∑ i ∈ Finset.range n,
        if ps i = P.val then w P.val else 0 := Finset.sum_comm
    _ = minimalPrimeCutSum (⊥ : Ideal A) x := by
      unfold minimalPrimeCutSum
      apply Finset.sum_congr rfl
      intro P hP
      exact (hterm P).symm
end PiExponentJets.W28.LocalIntersection
end OAI
end

section -- OAI.NumberTheory.PiExponent.LocalAlgebra.WeightedBezout
namespace OAI
namespace PiExponent.WeightedBezout
open scoped BigOperators
variable {k σ τ : Type*} [Field k]
public noncomputable def translatedPowerSubstitution (w : σ → ℕ) (a : σ → k) :
    MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (a i) + MvPolynomial.X i ^ w i)
@[simp] theorem translatedPowerSubstitution_X (w : σ → ℕ) (a : σ → k) (i : σ) :
    translatedPowerSubstitution w a (MvPolynomial.X i) =
      MvPolynomial.C (a i) + MvPolynomial.X i ^ w i := by
  simp [translatedPowerSubstitution]
@[simp] theorem translatedPowerSubstitution_C (w : σ → ℕ) (a : σ → k) (c : k) :
    translatedPowerSubstitution w a (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [translatedPowerSubstitution]
theorem totalDegree_aeval_monomial_le (w : σ → ℕ) (g : σ → MvPolynomial τ k)
    (hg : ∀ i, (g i).totalDegree ≤ w i) (d : σ →₀ ℕ) (c : k) :
    (MvPolynomial.aeval g (MvPolynomial.monomial d c)).totalDegree ≤
      Finsupp.weight w d := by
  classical
  rw [MvPolynomial.aeval_monomial]
  calc
    _ ≤ (MvPolynomial.C c).totalDegree +
        (d.prod fun i e => g i ^ e).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ ∑ i ∈ d.support, d i * w i := by
      simp only [MvPolynomial.totalDegree_C, zero_add, Finsupp.prod]
      apply (MvPolynomial.totalDegree_finsetProd _ _).trans
      exact Finset.sum_le_sum (fun i hi => (MvPolynomial.totalDegree_pow (g i) (d i)).trans
        (Nat.mul_le_mul_left (d i) (hg i)))
    _ = _ := by simp [Finsupp.weight, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
theorem totalDegree_aeval_le_weighted (w : σ → ℕ) (g : σ → MvPolynomial τ k)
    (hg : ∀ i, (g i).totalDegree ≤ w i) (p : MvPolynomial σ k) :
    (MvPolynomial.aeval g p).totalDegree ≤ p.weightedTotalDegree w := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
  apply (MvPolynomial.totalDegree_finsetSum _ _).trans
  apply Finset.sup_le
  intro d hd
  exact (totalDegree_aeval_monomial_le w g hg d (p.coeff d)).trans
    (MvPolynomial.le_weightedTotalDegree w hd)
theorem translatedPowerSubstitution_totalDegree (w : σ → ℕ) (a : σ → k)
    (p : MvPolynomial σ k) :
    (translatedPowerSubstitution w a p).totalDegree ≤ p.weightedTotalDegree w := by
  apply totalDegree_aeval_le_weighted
  intro i
  exact (MvPolynomial.totalDegree_add _ _).trans (by simp)
public noncomputable def translation (a : σ → k) : MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (a i) + MvPolynomial.X i)
theorem translatedPowerSubstitution_factor (w : σ → ℕ) (a : σ → k) :
    translatedPowerSubstitution w a =
      (MvPolynomial.aeval (fun i => MvPolynomial.X i ^ w i)).comp (translation a) := by
  ext i
  simp [translatedPowerSubstitution, translation]
public noncomputable def translationEquiv (a : σ → k) : MvPolynomial σ k ≃ₐ[k] MvPolynomial σ k :=
  AlgEquiv.ofAlgHom (translation a) (translation (-a))
    (by ext i; simp [translation])
    (by ext i; simp [translation])
public noncomputable def pointIdeal (a : σ → k) : Ideal (MvPolynomial σ k) :=
  RingHom.ker (MvPolynomial.aeval a).toRingHom
public instance pointIdeal_isMaximal (a : σ → k) : (pointIdeal a).IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective
  intro c
  exact ⟨MvPolynomial.C c, by simp⟩
@[simp] theorem mem_pointIdeal (a : σ → k) (p : MvPolynomial σ k) :
    p ∈ pointIdeal a ↔ MvPolynomial.aeval a p = 0 := Iff.rfl
theorem pointIdeal_eq_span (a : σ → k) :
    pointIdeal a = Ideal.span (Set.range (fun i =>
      MvPolynomial.X i - MvPolynomial.C (a i))) := by
  let J : Ideal (MvPolynomial σ k) := Ideal.span (Set.range (fun i =>
    MvPolynomial.X i - MvPolynomial.C (a i)))
  have hJ : J ≤ pointIdeal a := by
    apply Ideal.span_le.mpr
    rintro p ⟨i, rfl⟩
    simp
  apply le_antisymm _ hJ
  have heval : Ideal.Quotient.mk J =
      ((Ideal.Quotient.mk J).comp MvPolynomial.C).comp (MvPolynomial.aeval a).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X]
      apply sub_eq_zero.mp
      rw [← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span ⟨i, rfl⟩
  intro p hp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [heval]
  simp only [RingHom.comp_apply]
  change (Ideal.Quotient.mk J) (MvPolynomial.C (MvPolynomial.aeval a p)) = 0
  rw [(mem_pointIdeal a p).mp hp, map_zero, map_zero]
theorem translatedPowerSubstitution_eval_origin (w : σ → ℕ) (a : σ → k)
    (hw : ∀ i, 0 < w i) :
    (MvPolynomial.aeval (0 : σ → k)).comp (translatedPowerSubstitution w a) =
      MvPolynomial.aeval a := by
  ext i
  simp [translatedPowerSubstitution, zero_pow (hw i).ne']
theorem translatedPowerSubstitution_comap_origin (w : σ → ℕ) (a : σ → k)
    (hw : ∀ i, 0 < w i) :
    (pointIdeal (0 : σ → k)).comap (translatedPowerSubstitution w a).toRingHom =
      pointIdeal a := by
  ext p
  change MvPolynomial.aeval (0 : σ → k) (translatedPowerSubstitution w a p) = 0 ↔ _
  have h := congrArg (fun f : MvPolynomial σ k →ₐ[k] k => f p)
    (translatedPowerSubstitution_eval_origin w a hw)
  change MvPolynomial.aeval (0 : σ → k) (translatedPowerSubstitution w a p) =
    MvPolynomial.aeval a p at h
  rw [h]
  rfl
theorem prime_over_pointIdeal_eq_origin (w : σ → ℕ) (a : σ → k)
    (Q : Ideal (MvPolynomial σ k)) [Q.IsPrime]
    (hQ : pointIdeal a ≤ Q.comap (translatedPowerSubstitution w a).toRingHom) :
    Q = pointIdeal (0 : σ → k) := by
  have hle : pointIdeal (0 : σ → k) ≤ Q := by
    rw [pointIdeal_eq_span]
    apply Ideal.span_le.mpr
    rintro p ⟨i, rfl⟩
    have hi : MvPolynomial.X i - MvPolynomial.C (a i) ∈ pointIdeal a := by simp
    have hp := hQ hi
    change translatedPowerSubstitution w a (MvPolynomial.X i - MvPolynomial.C (a i)) ∈ Q at hp
    have hpow : MvPolynomial.X i ^ w i ∈ Q := by
      simpa only [map_sub, translatedPowerSubstitution_X, translatedPowerSubstitution_C,
        add_sub_cancel_left] using hp
    change MvPolynomial.X i - MvPolynomial.C (0 : k) ∈ Q
    rw [MvPolynomial.C_0, sub_zero]
    exact (inferInstance : Q.IsPrime).mem_of_pow_mem (w i) hpow
  exact ((inferInstance : (pointIdeal (0 : σ → k)).IsMaximal).eq_of_le
    (inferInstance : Q.IsPrime).ne_top hle).symm
theorem pointIdeal_map_translatedPowerSubstitution (w : σ → ℕ) (a : σ → k) :
    (pointIdeal a).map (translatedPowerSubstitution w a).toRingHom =
      Ideal.span (Set.range (fun i => (MvPolynomial.X i : MvPolynomial σ k) ^ w i)) := by
  rw [pointIdeal_eq_span, Ideal.map_span, ← Set.range_comp]
  congr 2
  funext i
  change translatedPowerSubstitution w a (MvPolynomial.X i - MvPolynomial.C (a i)) = _
  simp
theorem translatedPowerSubstitution_totalDegree_real (w : σ → ℕ) (a : σ → k)
    (ρ : σ → ℝ) (M N : ℝ) (hM : 0 ≤ M) (hMN : 0 ≤ M * N)
    (hw : ∀ i, (w i : ℝ) = M * ρ i) (p : MvPolynomial σ k)
    (hp : ∀ d ∈ p.support, (∑ i ∈ d.support, (d i : ℝ) * ρ i) ≤ N) :
    ((translatedPowerSubstitution w a p).totalDegree : ℝ) ≤ M * N := by
  have hb : p.weightedTotalDegree w ≤ ⌊M * N⌋₊ := by
    apply Finset.sup_le
    intro d hd
    apply (Nat.le_floor_iff hMN).mpr
    calc
      (Finsupp.weight w d : ℝ) = M * ∑ i ∈ d.support, (d i : ℝ) * ρ i := by
        rw [Finsupp.weight_apply]
        simp only [Finsupp.sum, smul_eq_mul, Nat.cast_sum, Nat.cast_mul]
        simp_rw [hw]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ ≤ M * N := mul_le_mul_of_nonneg_left (hp d hd) hM
  have hd := (translatedPowerSubstitution_totalDegree w a p).trans hb
  exact (Nat.cast_le.mpr hd).trans (Nat.floor_le hMN)
theorem origin_minimalPrimes_map (w : σ → ℕ) (a : σ → k)
    (hw : ∀ i, 0 < w i) (I : Ideal (MvPolynomial σ k))
    (hI : pointIdeal a ∈ I.minimalPrimes) :
    pointIdeal (0 : σ → k) ∈
      (I.map (translatedPowerSubstitution w a).toRingHom).minimalPrimes := by
  let φ := (translatedPowerSubstitution w a).toRingHom
  have hc : (pointIdeal (0 : σ → k)).comap φ = pointIdeal a :=
    translatedPowerSubstitution_comap_origin w a hw
  refine ⟨⟨inferInstance, ?_⟩, ?_⟩
  · apply Ideal.map_le_iff_le_comap.mpr
    rw [hc]
    exact hI.1.2
  · intro Q hQ hQle
    let : Q.IsPrime := hQ.1
    have hIQ : I ≤ Q.comap φ := Ideal.map_le_iff_le_comap.mp hQ.2
    have hQP : Q.comap φ ≤ pointIdeal a := by
      rw [← hc]
      exact Ideal.comap_mono hQle
    have hPQ : pointIdeal a ≤ Q.comap φ := hI.2 ⟨inferInstance, hIQ⟩ hQP
    have heq := prime_over_pointIdeal_eq_origin w a Q hPQ
    exact heq.symm.le
end PiExponent.WeightedBezout
end OAI
end

section -- OAI.NumberTheory.PiExponent.LocalAlgebra.WeightedLocalLattice
namespace OAI
noncomputable section
open scoped BigOperators nonZeroDivisors
open PiExponent.WeightedCurveDegree PiExponent.CurveLocalOrder
namespace PiExponent.WeightedLocalLattice
theorem exists_local_element_iff_nonnegative_order
    {A K : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] (x : K) :
    (∃ a : A, algebraMap A K a = x) ↔ 0 ≤ fractionAddValuation A K x := by
  constructor
  · rintro ⟨a, rfl⟩
    rw [fractionAddValuation_algebraMap, localAddValuation_apply]
    have h := enatToIntegerOrder_monotone (show (0 : ℕ∞) ≤ IsDiscreteValuationRing.addVal A a from bot_le)
    simpa using h
  · intro hx
    by_cases hx0 : x = 0
    · exact ⟨0, by simp [hx0]⟩
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective A x
    have hb0 : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
    have ha0 : a ≠ 0 := by
      intro ha
      apply hx0
      simp [ha]
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp
      (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr ha0)
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp
      (IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr hb0)
    rw [AddValuation.map_div, fractionAddValuation_algebraMap,
      fractionAddValuation_algebraMap, localAddValuation_apply,
      localAddValuation_apply, ← hm, ← hn] at hx
    change (0 : WithTop ℤ) ≤ ((m : ℤ) : WithTop ℤ) - ((n : ℤ) : WithTop ℤ) at hx
    rw [← WithTop.LinearOrderedAddCommGroup.coe_sub, ← WithTop.coe_zero, WithTop.coe_le_coe] at hx
    have hnm : n ≤ m := by exact_mod_cast (sub_nonneg.mp hx)
    have hdvd : b ∣ a := IsDiscreteValuationRing.addVal_le_iff_dvd.mp (by
      rw [← hm, ← hn]
      exact_mod_cast hnm)
    obtain ⟨c, rfl⟩ := hdvd
    refine ⟨c, ?_⟩
    rw [map_mul, mul_div_cancel_left₀]
    exact (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hb0
public def generatedLattice
    (A : Type*) {K ι : Type*} [CommRing A] [Field K] [Algebra A K]
    (y : ι → K) (s : Finset ι) : Submodule A K :=
  Submodule.span A {z | ∃ i ∈ s, z = y i}
theorem generatedLattice_eq_span_of_minimum
    {A K ι : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    (y : ι → K) (s : Finset ι) (a : ι) (ha : a ∈ s) (hya : y a ≠ 0)
    (hmin : ∀ b ∈ s, fractionAddValuation A K (y a) ≤ fractionAddValuation A K (y b)) :
    generatedLattice A y s = Submodule.span A {y a} := by
  have hva : fractionAddValuation A K (y a) ≠ ⊤ :=
    (AddValuation.top_iff _).not.mpr hya
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro z ⟨b, hb, rfl⟩
    have hv : 0 ≤ fractionAddValuation A K (y b / y a) := by
      rw [AddValuation.map_div]
      calc
        0 = fractionAddValuation A K (y a) - fractionAddValuation A K (y a) :=
          (LinearOrderedAddCommGroupWithTop.sub_self_eq_zero_of_ne_top hva).symm
        _ ≤ fractionAddValuation A K (y b) - fractionAddValuation A K (y a) :=
          (LinearOrderedAddCommGroupWithTop.sub_left_strictMono_of_ne_top hva).monotone (hmin b hb)
    obtain ⟨c, hc⟩ := (exists_local_element_iff_nonnegative_order _).mpr hv
    apply Submodule.mem_span_singleton.mpr
    refine ⟨c, ?_⟩
    rw [Algebra.smul_def, hc]
    exact div_mul_cancel₀ _ hya
  · apply Submodule.span_le.mpr
    intro z hz
    rcases Set.mem_singleton_iff.mp hz with rfl
    exact Submodule.subset_span ⟨a, ha, rfl⟩
theorem generatedLattice_rank_one_of_minimum
    {A K ι : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    (y : ι → K) (s : Finset ι) (a : ι) (ha : a ∈ s) (hya : y a ≠ 0)
    (hmin : ∀ b ∈ s, fractionAddValuation A K (y a) ≤ fractionAddValuation A K (y b)) :
    Nonempty (A ≃ₗ[A] generatedLattice A y s) := by
  rw [generatedLattice_eq_span_of_minimum y s a ha hya hmin]
  exact ⟨LinearEquiv.toSpanNonzeroSingleton A K _ hya⟩
public def monomialLattice
    (A : Type*) {K ι : Type*} [CommRing A] [Field K] [Algebra A K]
    [Fintype ι] (x : ι → Kˣ) (monomials : Finset (ι → ℕ)) : Submodule A K :=
  Submodule.span A {y | ∃ a ∈ monomials, y = ((∏ i, x i ^ a i : Kˣ) : K)}
theorem exists_monomialLattice_generator
    {A K ι : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Fintype ι]
    (x : ι → Kˣ) (monomials : Finset (ι → ℕ)) (hzero : 0 ∈ monomials) :
    ∃ a ∈ monomials,
      monomialLattice A x monomials =
        Submodule.span A {((∏ i, x i ^ a i : Kˣ) : K)} ∧
      integerOrder (fractionAddValuation A K) (∏ i, x i ^ a i) =
        -monomialPoleCoefficient (fractionAddValuation A K) x monomials hzero := by
  obtain ⟨a, ha, hord, hregular, _⟩ :=
    exists_regular_monomial_chart (fractionAddValuation A K) x monomials hzero
  refine ⟨a, ha, ?_, hord⟩
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro y ⟨b, hb, rfl⟩
    have hv : 0 ≤ fractionAddValuation A K
        (((∏ i, x i ^ b i) / (∏ i, x i ^ a i) : Kˣ) : K) := hregular b hb
    obtain ⟨c, hc⟩ := (exists_local_element_iff_nonnegative_order _).mpr hv
    apply Submodule.mem_span_singleton.mpr
    refine ⟨c, ?_⟩
    rw [Algebra.smul_def, hc]
    simp only [Units.val_div_eq_div_val]
    exact div_mul_cancel₀ _ (Units.ne_zero _)
  · apply Submodule.span_le.mpr
    intro y hy
    rcases Set.mem_singleton_iff.mp hy with rfl
    exact Submodule.subset_span ⟨a, ha, rfl⟩
theorem monomialLattice_rank_one
    {A K ι : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K] [Fintype ι]
    (x : ι → Kˣ) (monomials : Finset (ι → ℕ)) (hzero : 0 ∈ monomials) :
    Nonempty (A ≃ₗ[A] monomialLattice A x monomials) := by
  obtain ⟨a, ha, hspan, hord⟩ := exists_monomialLattice_generator (A := A) x monomials hzero
  rw [hspan]
  exact ⟨LinearEquiv.toSpanNonzeroSingleton A K _ (Units.ne_zero _)⟩
end PiExponent.WeightedLocalLattice
end
end OAI
end

section -- OAI.NumberTheory.PiExponent.Geometry.PlaceParameterModel
namespace OAI
noncomputable section
open scoped Polynomial nonZeroDivisors
namespace PiExponent.PlaceParameterModel
open CurveZeroPole CurveValuationCenter WeightedCurveDegree
public def parameterUnit {F E : Type*} [Field F] [Field E] [Algebra F E]
    (p : NormalizedPlace F E) : Eˣ := Classical.choose p.normalized
theorem parameterUnit_order {F E : Type*} [Field F] [Field E] [Algebra F E]
    (p : NormalizedPlace F E) : integerOrder p.valuation (parameterUnit p) = 1 :=
  Classical.choose_spec p.normalized
public def parameter {F E : Type*} [Field F] [Field E] [Algebra F E]
    (p : NormalizedPlace F E) : E := parameterUnit p
theorem parameter_nonzero {F E : Type*} [Field F] [Field E] [Algebra F E]
    (p : NormalizedPlace F E) : parameter p ≠ 0 := (parameterUnit p).ne_zero
theorem parameter_value {F E : Type*} [Field F] [Field E] [Algebra F E]
    (p : NormalizedPlace F E) : p.valuation (parameter p) = 1 := by
  have h := coe_integerOrder p.valuation (parameterUnit p)
  rw [parameterUnit_order] at h
  exact h.symm
theorem parameter_positive {F E : Type*} [Field F] [Field E] [Algebra F E]
    (p : NormalizedPlace F E) : 0 < p.valuation (parameter p) := by
  rw [parameter_value]
  norm_num
theorem parameter_transcendental
    {F E : Type*} [Field F] [IsAlgClosed F] [Field E] [Algebra F E]
    (p : NormalizedPlace F E) : Transcendental F (parameter p) := by
  intro ha
  have hm : parameter p ∈ algebraicClosure F E := mem_algebraicClosure_iff.mpr ha
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure F E)] at hm
  obtain ⟨c, hc⟩ := hm
  change algebraMap F E c = parameter p at hc
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, map_zero] at hc
    exact parameter_nonzero p hc.symm
  have hz := CurveProductFormula.valuation_constant_eq_zero p c hc0
  rw [hc, parameter_value] at hz
  exact one_ne_zero hz
public def parameterCenterLocalRingEquiv
    {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (p : NormalizedPlace F E) (hp : 0 < p.valuation f) :
    Localization.AtPrime (parameterCenterPlace f hf p.valuation p.constants_nonneg hp).1 ≃+*
      p.valuation.toValuation.valuationSubring := by
  let := parameterAlgebra f hf
  let := parameterPolynomialAlgebra f hf
  let := parameter_scalarTower f hf
  let := parameter_finite f hf
  let S := parameterChart f hf
  let : Module.IsTorsionFree F[X] S :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (FunctionField.ringOfIntegers.algebraMap_injective F E)
  let q := parameterValuationCenter f hf p.valuation p.constants_nonneg hp.le
  have hq : q ≠ ⊥ :=
    Ideal.ne_bot_of_mem_primesOver (zeroPrime_ne_bot F)
      (parameterCenterPlace f hf p.valuation p.constants_nonneg hp).property
  let A := Localization.AtPrime q
  let := IsLocalization.localizationAlgebraOfSubmonoidLe A E
    q.primeCompl S⁰ q.primeCompl_le_nonZeroDivisors
  let := IsLocalization.localization_isScalarTower_of_submonoid_le A E
    q.primeCompl S⁰ q.primeCompl_le_nonZeroDivisors
  let := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization q.primeCompl A E
  let := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain S hq A
  let φ := parameterCenterLocalHom f hf p.valuation p.constants_nonneg hp.le
  have he : p.valuation = CurveLocalOrder.fractionAddValuation A E :=
    valuation_eq_parameterPlaceValuation f hf p.valuation p.constants_nonneg hp p.normalized
  apply RingEquiv.ofBijective φ
  constructor
  · intro a b hab
    apply IsFractionRing.injective A E
    have hh := congrArg (fun x : p.valuation.toValuation.valuationSubring => (x : E)) hab
    simpa only [φ, parameterCenterLocalHom_coe] using hh
  · intro x
    have hx : 0 ≤ CurveLocalOrder.fractionAddValuation A E (x : E) := by
      rw [← he]
      exact x.property
    obtain ⟨a, ha⟩ := (WeightedLocalLattice.exists_local_element_iff_nonnegative_order
      (A := A) (x : E)).mpr hx
    refine ⟨a, ?_⟩
    apply Subtype.ext
    exact (parameterCenterLocalHom_coe f hf p.valuation p.constants_nonneg hp.le a).trans ha
public def parameterCenterLocalAlgEquiv
    {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E]
    (f : E) (hf : Transcendental F f)
    [FiniteDimensional (IntermediateField.adjoin F {f}) E]
    (p : NormalizedPlace F E) (hp : 0 < p.valuation f) :
    letI := ParameterResidueField.parameterChartConstants f hf
    Localization.AtPrime (parameterCenterPlace f hf p.valuation p.constants_nonneg hp).1 ≃ₐ[F]
      PlaceValuationRing.ring p := by
  let := ParameterResidueField.parameterChartConstants f hf
  refine { parameterCenterLocalRingEquiv f hf p hp with commutes' := ?_ }
  intro c
  apply Subtype.ext
  change (parameterCenterLocalHom f hf p.valuation p.constants_nonneg hp.le
    (algebraMap F _ c) : E) = algebraMap F E c
  rw [IsScalarTower.algebraMap_apply F (parameterChart f hf)
    (Localization.AtPrime (parameterValuationCenter f hf p.valuation p.constants_nonneg hp.le))]
  rw [parameterCenterLocalHom_algebraMap]
  let := parameterPolynomialAlgebra f hf
  change (algebraMap F[X] E (Polynomial.C c)) = algebraMap F E c
  rw [parameterPolynomialAlgebra_map f hf, Polynomial.aeval_C]
end PiExponent.PlaceParameterModel
end
end OAI
end

section -- OAI.NumberTheory.PiExponent.Geometry.PlaceLocalRing
namespace OAI
noncomputable section
namespace PiExponent.PlaceLocalRing
open CurveZeroPole CurveValuationCenter PlaceParameterModel
theorem residue_integral_of_algEquiv
    {F A B : Type*} [Field F] [CommRing A] [CommRing B]
    [Algebra F A] [Algebra F B] [IsLocalRing A] [IsLocalRing B]
    [Algebra.IsIntegral F (IsLocalRing.ResidueField A)] (e : A ≃ₐ[F] B) :
    Algebra.IsIntegral F (IsLocalRing.ResidueField B) := by
  constructor
  intro x
  obtain ⟨y,rfl⟩ := (IsLocalRing.ResidueField.mapAlgEquiv e).surjective x
  exact (Algebra.IsIntegral.isIntegral y).map (IsLocalRing.ResidueField.mapAlgEquiv e).toAlgHom
theorem residue_integral
    {E : Type*} [Field E] [Algebra ℂ E] [Algebra.EssFiniteType ℂ E]
    (htrdeg : Algebra.trdeg ℂ E ≤ 1) (p : NormalizedPlace ℂ E) :
    Algebra.IsIntegral ℂ (IsLocalRing.ResidueField (PlaceValuationRing.ring p)) := by
  let f := parameter p
  have hf : Transcendental ℂ f := parameter_transcendental p
  let := CurveParameterFinite.finiteDimensional_adjoin_singleton ℂ E htrdeg hf
  let := ParameterResidueField.parameterChartConstants f hf
  let q := parameterCenterPlace f hf p.valuation p.constants_nonneg (parameter_positive p)
  let := ParameterResidueField.parameter_residue_integral f hf q
  exact residue_integral_of_algEquiv (A := Localization.AtPrime q.1)
    (parameterCenterLocalAlgEquiv f hf p (parameter_positive p))
public def expansion
    {E : Type*} [Field E] [Algebra ℂ E] [Algebra.EssFiniteType ℂ E]
    (htrdeg : Algebra.trdeg ℂ E ≤ 1) (p : NormalizedPlace ℂ E) :
    PlaceValuationRing.ring p →ₐ[ℂ] PowerSeries ℂ :=
  letI := residue_integral htrdeg p
  DVRBranch.expansion ℂ (PlaceValuationRing.ring p)
theorem expansion_injective
    {E : Type*} [Field E] [Algebra ℂ E] [Algebra.EssFiniteType ℂ E]
    (htrdeg : Algebra.trdeg ℂ E ≤ 1) (p : NormalizedPlace ℂ E) :
    Function.Injective (expansion htrdeg p) := by
  let := residue_integral htrdeg p
  exact DVRBranch.expansion_injective ℂ (PlaceValuationRing.ring p)
theorem expansion_order
    {E : Type*} [Field E] [Algebra ℂ E] [Algebra.EssFiniteType ℂ E]
    (htrdeg : Algebra.trdeg ℂ E ≤ 1) (p : NormalizedPlace ℂ E)
    (a : PlaceValuationRing.ring p) :
    PowerSeries.order (expansion htrdeg p a) =
      IsDiscreteValuationRing.addVal (PlaceValuationRing.ring p) a := by
  let := residue_integral htrdeg p
  exact DVRBranch.expansion_order ℂ (PlaceValuationRing.ring p) a
end PiExponent.PlaceLocalRing
end
end OAI
end

section -- OAI.NumberTheory.PiExponent.Polynomials.FrameCoefficients
namespace OAI
universe u
namespace PiExponentSeshadri.Frames
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry
variable {X Y Z : Scheme.{u}}
public def O (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf
public def endValue (f : O X ⟶ O X) : Γ(X, ⊤) := f.app ⊤ (1 : Γ(X, ⊤))
lemma end_apply (f : O X ⟶ O X) (U : X.Opens) (a : Γ(X, U)) :
    f.app U a = a * (show Γ(X, U) from f.app U (1 : Γ(X, U))) := by
  have h := f.app_smul (r := a) (x := (1 : Γ(X, U)))
  change f.app U (a * 1 : Γ(X, U)) = a * (show Γ(X, U) from f.app U (1 : Γ(X, U))) at h
  simpa only [mul_one] using h
@[simp] lemma endValue_id : endValue (𝟙 (O X)) = 1 := rfl
lemma endValue_comp (f g : O X ⟶ O X) :
    endValue (f ≫ g) = endValue f * endValue g := by
  exact end_apply g ⊤ (endValue f)
public def frameChange {M : X.Modules} (e f : M ≅ O X) : Γ(X, ⊤)ˣ where
  val := endValue (e.inv ≫ f.hom)
  inv := endValue (f.inv ≫ e.hom)
  val_inv := by rw [← endValue_comp]; simp
  inv_val := by rw [← endValue_comp]; simp
public def coefficient {M : X.Modules} (e : M ≅ O X) (s : O X ⟶ M) : Γ(X, ⊤) :=
  endValue (s ≫ e.hom)
lemma coefficient_change {M : X.Modules} (e f : M ≅ O X) (s : O X ⟶ M) :
    coefficient f s = (frameChange e f : Γ(X, ⊤)) * coefficient e s := by
  change endValue (s ≫ f.hom) = endValue (e.inv ≫ f.hom) * endValue (s ≫ e.hom)
  rw [mul_comm, ← endValue_comp]
  simp
lemma coefficient_frame {M : X.Modules} (e : M ≅ O X) : coefficient e e.inv = 1 := by
  simp [coefficient]
public def restrictSection (φ : Y ⟶ X) [IsOpenImmersion φ] {M : X.Modules}
    (s : O X ⟶ M) : O Y ⟶ M.restrict φ :=
  (Scheme.Modules.restrictUnitIso φ).inv ≫ (Scheme.Modules.restrictFunctor φ).map s
public def restrictFrame (φ : Y ⟶ X) [IsOpenImmersion φ] {M : X.Modules}
    (e : M ≅ O X) : M.restrict φ ≅ O Y :=
  (Scheme.Modules.restrictFunctor φ).mapIso e ≪≫ Scheme.Modules.restrictUnitIso φ
lemma end_naturality (f : O X ⟶ O X) (U : X.Opens) :
    f.app U (1 : Γ(X, U)) =
      X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (endValue f) := by
  have h := CategoryTheory.congr_fun (f.mapPresheaf.naturality
    (homOfLE (show U ≤ ⊤ from le_top)).op) (1 : Γ(X, ⊤))
  change f.app U (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (1 : Γ(X, ⊤))) =
    X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op (endValue f) at h
  simpa only [map_one] using h
lemma endValue_restrict (φ : Y ⟶ X) [IsOpenImmersion φ] (f : O X ⟶ O X) :
    endValue (restrictSection φ f ≫ (Scheme.Modules.restrictUnitIso φ).hom) =
      φ.appTop (endValue f) := by
  change (φ.appIso ⊤).hom (f.app (φ ''ᵁ ⊤) ((φ.appIso ⊤).inv 1)) = _
  rw [map_one, end_naturality]
  change (X.presheaf.map (homOfLE (show φ ''ᵁ ⊤ ≤ ⊤ from le_top)).op ≫
    (φ.appIso ⊤).hom) (endValue f) = _
  rw [Scheme.Hom.appIso_hom']
  simp only [Scheme.Hom.appTop, Scheme.Hom.appLE,
    Scheme.Hom.naturality_assoc, ← Functor.map_comp]
  congr 1
  rw [show ((Opens.map φ.base).map (homOfLE (show φ ''ᵁ ⊤ ≤ ⊤ from le_top)).op.unop).op ≫
      (homOfLE (show (⊤ : Y.Opens) ≤ φ ⁻¹ᵁ (φ ''ᵁ ⊤) from by intro x _; exact ⟨x, Set.mem_univ _, rfl⟩)).op = 𝟙 _ from Subsingleton.elim _ _]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
lemma coefficient_restrict (φ : Y ⟶ X) [IsOpenImmersion φ] {M : X.Modules}
    (e : M ≅ O X) (s : O X ⟶ M) :
    coefficient (restrictFrame φ e) (restrictSection φ s) = φ.appTop (coefficient e s) := by
  change endValue ((Scheme.Modules.restrictUnitIso φ).inv ≫
    (Scheme.Modules.restrictFunctor φ).map s ≫
    (Scheme.Modules.restrictFunctor φ).map e.hom ≫
    (Scheme.Modules.restrictUnitIso φ).hom) = _
  erw [← Functor.map_comp_assoc]
  exact endValue_restrict φ (s ≫ e.hom)
lemma restrictUnit_comp (φ : Y ⟶ X) (ψ : X ⟶ Z)
    [IsOpenImmersion φ] [IsOpenImmersion ψ] :
    (Scheme.Modules.restrictUnitIso (φ ≫ ψ)).inv ≫
      (Scheme.Modules.restrictFunctorComp φ ψ).hom.app (O Z) =
    (Scheme.Modules.restrictUnitIso φ).inv ≫
      (Scheme.Modules.restrictFunctor φ).map (Scheme.Modules.restrictUnitIso ψ).inv := by
  ext U a
  change Z.presheaf.map (eqToHom (show ψ ''ᵁ (φ ''ᵁ U) = (φ ≫ ψ) ''ᵁ U from by simp)).op
    ((φ ≫ ψ).appIso U |>.inv |>.hom |>.toFun <| a) =
      (ψ.appIso (φ ''ᵁ U)).inv ((φ.appIso U).inv a)
  rw [Scheme.Hom.comp_appIso]
  simp only [Iso.trans_inv, Functor.mapIso_inv, Iso.op_inv, eqToIso.inv]
  change ( (φ.appIso U).inv ≫ (ψ.appIso (φ ''ᵁ U)).inv ≫
    Z.presheaf.map _ ≫ Z.presheaf.map _) a = _
  rw [← CategoryTheory.Functor.map_comp]
  simp
  rfl
lemma restrictSection_comp (φ : Y ⟶ X) (ψ : X ⟶ Z)
    [IsOpenImmersion φ] [IsOpenImmersion ψ] {M : Z.Modules} (s : O Z ⟶ M) :
    restrictSection (φ ≫ ψ) s ≫ (Scheme.Modules.restrictFunctorComp φ ψ).hom.app M =
      restrictSection φ (restrictSection ψ s) := by
  let F := Scheme.Modules.restrictFunctor φ
  let G := Scheme.Modules.restrictFunctor ψ
  let H := Scheme.Modules.restrictFunctor (φ ≫ ψ)
  let e := Scheme.Modules.restrictFunctorComp φ ψ
  let a : O Y ⟶ H.obj (O Z) := (Scheme.Modules.restrictUnitIso (φ ≫ ψ)).inv
  let b : O Y ⟶ F.obj (O X) := (Scheme.Modules.restrictUnitIso φ).inv
  let c : O X ⟶ G.obj (O Z) := (Scheme.Modules.restrictUnitIso ψ).inv
  change (a ≫ H.map s) ≫ e.hom.app M = b ≫ F.map (c ≫ G.map s)
  calc
    _ = a ≫ (H.map s ≫ e.hom.app M) := Category.assoc _ _ _
    _ = a ≫ (e.hom.app (O Z) ≫ F.map (G.map s)) :=
      congrArg (fun t => a ≫ t) (e.hom.naturality s)
    _ = (a ≫ e.hom.app (O Z)) ≫ F.map (G.map s) := (Category.assoc _ _ _).symm
    _ = (b ≫ F.map c) ≫ F.map (G.map s) :=
      congrArg (fun t => t ≫ F.map (G.map s)) (restrictUnit_comp φ ψ)
    _ = b ≫ (F.map c ≫ F.map (G.map s)) := Category.assoc _ _ _
    _ = _ := congrArg (fun t => b ≫ t) (F.map_comp c (G.map s)).symm
lemma coefficient_transport {M N : X.Modules} (e : M ≅ N) (f : N ≅ O X)
    (s : O X ⟶ M) : coefficient (e ≪≫ f) s = coefficient f (s ≫ e.hom) := by
  simp only [coefficient, Iso.trans_hom, Category.assoc]
lemma coefficient_restrict_comp (φ : Y ⟶ X) (ψ : X ⟶ Z)
    [IsOpenImmersion φ] [IsOpenImmersion ψ] {M : Z.Modules}
    (e : M.restrict ψ ≅ O X) (s : O Z ⟶ M) :
    coefficient ((Scheme.Modules.restrictFunctorComp φ ψ).app M ≪≫ restrictFrame φ e)
      (restrictSection (φ ≫ ψ) s) = φ.appTop (coefficient e (restrictSection ψ s)) := by
  rw [coefficient_transport]
  change coefficient (restrictFrame φ e)
    (restrictSection (φ ≫ ψ) s ≫ (Scheme.Modules.restrictFunctorComp φ ψ).hom.app M) = _
  rw [restrictSection_comp, coefficient_restrict]
lemma restrictSection_congr {φ ψ : Y ⟶ X} (h : φ = ψ)
    [IsOpenImmersion φ] [IsOpenImmersion ψ] {M : X.Modules} (s : O X ⟶ M) :
    restrictSection φ s ≫ (Scheme.Modules.restrictFunctorCongr h).hom.app M =
      restrictSection ψ s := by
  subst ψ
  have H : (Scheme.Modules.restrictFunctorCongr (show φ = φ from rfl)).hom.app M = 𝟙 _ := by
    ext U a
    simp
    rfl
  rw [H, Category.comp_id]
lemma overlap_coefficients {W : Scheme.{u}} (φ : Y ⟶ X) (ψ : Z ⟶ X)
    (a : W ⟶ Y) (b : W ⟶ Z) [IsOpenImmersion φ] [IsOpenImmersion ψ]
    [IsOpenImmersion a] [IsOpenImmersion b] (h : a ≫ φ = b ≫ ψ)
    {M : X.Modules} (e : M.restrict φ ≅ O Y) (f : M.restrict ψ ≅ O Z) :
    ∃ c : Γ(W, ⊤)ˣ, ∀ s : O X ⟶ M,
      b.appTop (coefficient f (restrictSection ψ s)) =
      (c : Γ(W, ⊤)) * a.appTop (coefficient e (restrictSection φ s)) := by
  let E : M.restrict (a ≫ φ) ≅ O W :=
    (Scheme.Modules.restrictFunctorComp a φ).app M ≪≫ restrictFrame a e
  let F : M.restrict (a ≫ φ) ≅ O W :=
    (Scheme.Modules.restrictFunctorCongr h).app M ≪≫
      (Scheme.Modules.restrictFunctorComp b ψ).app M ≪≫ restrictFrame b f
  refine ⟨frameChange E F, fun s => ?_⟩
  have H := coefficient_change E F (restrictSection (a ≫ φ) s)
  have hE : coefficient E (restrictSection (a ≫ φ) s) =
      a.appTop (coefficient e (restrictSection φ s)) := coefficient_restrict_comp a φ e s
  have hF : coefficient F (restrictSection (a ≫ φ) s) =
      b.appTop (coefficient f (restrictSection ψ s)) := by
    change coefficient ((Scheme.Modules.restrictFunctorCongr h).app M ≪≫
      ((Scheme.Modules.restrictFunctorComp b ψ).app M ≪≫ restrictFrame b f)) _ = _
    rw [coefficient_transport]
    change coefficient _ (restrictSection (a ≫ φ) s ≫
      (Scheme.Modules.restrictFunctorCongr h).hom.app M) = _
    rw [restrictSection_congr]
    exact coefficient_restrict_comp b ψ f s
  rwa [hE, hF] at H
end
end PiExponentSeshadri.Frames
end OAI
end

section -- OAI.NumberTheory.PiExponent.Approximation.FrameSections
namespace OAI
noncomputable section
universe u
namespace PiExponentSeshadri.Frames
section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry
variable {X Y : Scheme.{u}}
public def scalarEnd (r : Γ(X, ⊤)) : O X ⟶ O X where
  val.app U := by
    let S := X.ringCatSheaf.obj.obj U
    letI : CommRing S := inferInstanceAs (CommRing Γ(X, U.unop))
    exact ModuleCat.ofHom (LinearMap.mulLeft S
      ((X.presheaf.map (homOfLE le_top).op) r))
  val.naturality {U V} i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change Γ(X, U.unop) at a
    change (X.presheaf.map (homOfLE le_top).op r) * (X.presheaf.map i a) =
      X.presheaf.map i (X.presheaf.map (homOfLE le_top).op r * a)
    rw [map_mul, ← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
@[simp] lemma endValue_scalarEnd (r : Γ(X, ⊤)) : endValue (scalarEnd r) = r := by
  change X.presheaf.map (𝟙 _) r * 1 = r
  simp
lemma endValue_injective : Function.Injective (endValue (X := X)) := by
  intro f g h
  ext U a
  change Γ(X, U) at a
  change f.app U a = g.app U a
  rw [end_apply f U a, end_apply g U a]
  rw [end_naturality f U, end_naturality g U, h]
lemma end_isIso_iff (f : O X ⟶ O X) : IsIso f ↔ IsUnit (endValue f) := by
  constructor
  · intro h
    let := h
    refine isUnit_iff_exists_inv.mpr ⟨endValue (inv f), ?_⟩
    rw [← endValue_comp]
    simp
  · rintro ⟨u, hu⟩
    refine ⟨⟨scalarEnd ↑u⁻¹, ?_, ?_⟩⟩
    · apply endValue_injective
      rw [endValue_comp, ← hu, endValue_scalarEnd, endValue_id]
      exact Units.val_inv u
    · apply endValue_injective
      rw [endValue_comp, ← hu, endValue_scalarEnd, endValue_id]
      exact Units.inv_val u
lemma coefficient_isUnit_iff {M : X.Modules} (e : M ≅ O X) (s : O X ⟶ M) :
    IsUnit (coefficient e s) ↔ IsIso s := by
  change IsUnit (endValue (s ≫ e.hom)) ↔ _
  rw [← end_isIso_iff]
  exact isIso_comp_right_iff s e.hom
end
section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open scoped AlgebraicGeometry
variable {X : Scheme}
public def moduleSectionsTopEquiv {T : TopCat} (R : Sheaf (Opens.grothendieckTopology T) RingCat)
    (M : SheafOfModules R) : M.sections ≃ M.val.obj (op ⊤) where
  toFun s := s.val (op ⊤)
  invFun t := PresheafOfModules.sectionsMk
    (fun U => M.val.map (homOfLE le_top).op t)
    (by
      intro U V i
      rw [← M.val.map_comp_apply]
      exact M.val.congr_map_apply (Subsingleton.elim _ _) t)
  left_inv s := by
    apply PresheafOfModules.sections_ext
    intro U
    exact s.property (homOfLE le_top).op
  right_inv t := by
    change M.val.map (𝟙 (op ⊤)) t = t
    rw [M.val.map_id]
    rfl
public def moduleSectionEquiv (M : X.Modules) : (O X ⟶ M) ≃ Γ(M, ⊤) :=
  M.unitHomEquiv.trans (moduleSectionsTopEquiv X.ringCatSheaf M)
@[simp] lemma moduleSectionEquiv_apply (M : X.Modules) (s : O X ⟶ M) :
    moduleSectionEquiv M s = s.app ⊤ (1 : Γ(X, ⊤)) := rfl
public def openSectionEquiv (M : X.Modules) (U : X.Opens) :
    (O U.toScheme ⟶ M.restrict U.ι) ≃ Γ(M, U) :=
  (moduleSectionEquiv (M.restrict U.ι)).trans
    (let e := M.presheaf.mapIso (eqToIso U.ι_image_top.symm).op
     { toFun := e.hom
       invFun := e.inv
       left_inv := fun t => Iso.hom_inv_id_apply e t
       right_inv := fun t => Iso.inv_hom_id_apply e t })
lemma section_value_natural {M : X.Modules} (s : O X ⟶ M) {U V : X.Opens} (i : U ⟶ V) :
    M.presheaf.map i.op (s.app V (1 : Γ(X, V))) = s.app U (1 : Γ(X, U)) := by
  have h := CategoryTheory.congr_fun (s.mapPresheaf.naturality i.op) (1 : Γ(X, V))
  change s.app U (X.presheaf.map i.op (1 : Γ(X, V))) =
    M.presheaf.map i.op (s.app V (1 : Γ(X, V))) at h
  simpa only [map_one] using h.symm
@[simp] lemma openSectionEquiv_restrict {M : X.Modules} (s : O X ⟶ M) (U : X.Opens) :
    openSectionEquiv M U (restrictSection U.ι s) = s.app U (1 : Γ(X, U)) := by
  change M.presheaf.map (eqToHom U.ι_image_top.symm).op
    (s.app (U.ι ''ᵁ ⊤) ((U.ι.appIso ⊤).inv (1 : Γ(U.toScheme, ⊤)))) = _
  rw [map_one]
  exact section_value_natural s (eqToHom U.ι_image_top.symm)
end
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry
variable {X : Scheme}
lemma moduleSectionEquiv_scalar {M : X.Modules} (f : Γ(X, ⊤)) (s : O X ⟶ M) :
    moduleSectionEquiv M (scalarEnd f ≫ s) = f • moduleSectionEquiv M s := by
  change s.app ⊤ (endValue (scalarEnd f)) = f • s.app ⊤ (1 : Γ(X, ⊤))
  rw [endValue_scalarEnd]
  have h := s.app_smul (r := f) (x := (1 : Γ(X, ⊤)))
  change s.app ⊤ (f * 1 : Γ(X, ⊤)) = f • s.app ⊤ (1 : Γ(X, ⊤)) at h
  simpa only [mul_one] using h
lemma openSectionEquiv_scalar (M : X.Modules) (U : X.Opens)
    (f : Γ(U.toScheme, ⊤)) (s : O U.toScheme ⟶ M.restrict U.ι) :
    openSectionEquiv M U (scalarEnd f ≫ s) = U.topIso.hom f • openSectionEquiv M U s := by
  change M.presheaf.map (eqToHom U.ι_image_top.symm).op
    (moduleSectionEquiv (M.restrict U.ι) (scalarEnd f ≫ s)) = _
  rw [moduleSectionEquiv_scalar]
  change M.presheaf.map (eqToHom U.ι_image_top.symm).op
    ((U.ι.appIso ⊤).inv f • (show Γ(M, U.ι ''ᵁ ⊤) from moduleSectionEquiv (M.restrict U.ι) s)) = _
  rw [M.map_smul, U.ι_appIso]
  rfl
lemma openSectionEquiv_restrict_value (M : X.Modules) (U : X.Opens)
    (s : O U.toScheme ⟶ M.restrict U.ι) (W : U.toScheme.Opens) :
    M.presheaf.map (homOfLE (U.ι_image_le W)).op (openSectionEquiv M U s) =
      s.app W (1 : Γ(U.toScheme, W)) := by
  have h := section_value_natural s (homOfLE (show W ≤ ⊤ from le_top))
  change M.presheaf.map (U.ι.opensFunctor.map (homOfLE (show W ≤ ⊤ from le_top))).op
    (s.app ⊤ (1 : Γ(U.toScheme, ⊤))) = _ at h
  change M.presheaf.map (homOfLE (U.ι_image_le W)).op
    (M.presheaf.map (eqToHom U.ι_image_top.symm).op (s.app ⊤ (1 : Γ(U.toScheme, ⊤)))) = _
  erw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  exact h
lemma image_section_extension (M : X.Modules) (U : X.Opens)
    (s t : O U.toScheme ⟶ M.restrict U.ι) (W : U.toScheme.Opens)
    (f : Γ(W.toScheme, ⊤))
    (h : restrictSection W.ι t = scalarEnd f ≫ restrictSection W.ι s) :
    M.presheaf.map (homOfLE (U.ι_image_le W)).op (openSectionEquiv M U t) =
      (U.ι.appIso W).inv (W.topIso.hom f) • M.presheaf.map (homOfLE (U.ι_image_le W)).op
        (openSectionEquiv M U s) := by
  have hh := congrArg (openSectionEquiv (M.restrict U.ι) W) h
  rw [openSectionEquiv_restrict, openSectionEquiv_scalar, openSectionEquiv_restrict] at hh
  rw [openSectionEquiv_restrict_value, openSectionEquiv_restrict_value]
  exact hh
end PiExponentSeshadri.Frames
end
end OAI
end

section -- OAI.NumberTheory.PiExponent.Ampleness.NumericalAmpleness
namespace OAI
namespace PiExponent.NumericalAmpleness
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames
open scoped AlgebraicGeometry
theorem open_eq_top_of_subsingleton {X : Scheme} [Subsingleton X]
    (U : X.Opens) (x : X) (hx : x ∈ U) : U = ⊤ := by
  apply top_unique
  intro y _
  simpa only [Subsingleton.elim y x] using hx
theorem exists_global_frame_of_top_frame {X : Scheme} (M : X.Modules)
    (e : M.restrict (⊤ : X.Opens).ι ≅ O (⊤ : X.Opens).toScheme) :
    ∃ s : GlobalSections X M, sectionOpen X s = ⊤ := by
  let s := (moduleSectionEquiv M).symm (openSectionEquiv M ⊤ e.inv)
  have hs : restrictSection (⊤ : X.Opens).ι s = e.inv := by
    apply (openSectionEquiv M ⊤).injective
    rw [openSectionEquiv_restrict]
    exact (moduleSectionEquiv M).apply_symm_apply _
  have hi : IsIso (restrictSection (⊤ : X.Opens).ι s) := by rw [hs]; infer_instance
  let := (Scheme.Modules.restrictUnitIso (⊤ : X.Opens).ι).isIso_inv
  have hi' : IsIso ((Scheme.Modules.restrictFunctor (⊤ : X.Opens).ι).map s) := by
    exact (isIso_comp_left_iff (Scheme.Modules.restrictUnitIso (⊤ : X.Opens).ι).inv _).mp hi
  refine ⟨s, top_unique ?_⟩
  exact le_iSup_of_le ⊤ (le_iSup_of_le hi' le_rfl)
theorem isAmple_of_subsingleton {X : Scheme} [Subsingleton X]
    (L : LineBundle X) : L.IsAmple := by
  intro x V hx
  have hV : V = ⊤ := open_eq_top_of_subsingleton V x hx
  obtain ⟨U, hxU, ⟨e⟩⟩ := (L.pow 1).locallyRankOne x
  have hU : U = ⊤ := open_eq_top_of_subsingleton U x hxU
  subst U
  obtain ⟨s, hs⟩ := exists_global_frame_of_top_frame (L.pow 1).sheaf e
  change GlobalSections X (modulePow X L.sheaf 1) at s
  change sectionOpen X s = ⊤ at hs
  obtain ⟨W, hWa, hxW, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top x)
  have hW : W = ⊤ := open_eq_top_of_subsingleton W x hxW
  refine ⟨1, by decide, s, ?_, ?_, ?_⟩
  · rw [hs]; trivial
  · rw [hs, hV]
  · rw [hs, ← hW]; exact hWa
theorem isAmple_of_integral_dimension_zero {X : Scheme}
    [IsIntegral X] [IsLocallyNoetherian X] (hdim : topologicalKrullDim X ≤ 0)
    (L : LineBundle X) : L.IsAmple := by
  let : IsLocallyArtinian X := IsLocallyArtinian.of_topologicalKrullDim_le_zero hdim
  let : Subsingleton X := ⟨fun x y =>
    (PreirreducibleSpace.isPreirreducible_univ (X := X)).subsingleton
      (Set.mem_univ x) (Set.mem_univ y)⟩
  exact isAmple_of_subsingleton L
public structure IntegralCurve (X : Scheme) where
  scheme : Scheme
  embedding : scheme ⟶ X
  closedImmersion : IsClosedImmersion embedding
  integral : IsIntegral scheme
  dimension : topologicalKrullDim scheme = 1
public instance IntegralCurve.instClosedImmersion {X : Scheme} (C : IntegralCurve X) : IsClosedImmersion C.embedding := C.closedImmersion
public instance IntegralCurve.instIntegral {X : Scheme} (C : IntegralCurve X) : IsIntegral C.scheme := C.integral
theorem no_integralCurve_of_dimension_zero {X : Scheme}
    (hdim : topologicalKrullDim X ≤ 0) : IsEmpty (IntegralCurve X) := by
  refine ⟨fun C => ?_⟩
  have hh := C.embedding.isClosedEmbedding.isEmbedding.topologicalKrullDim_le
  rw [C.dimension] at hh
  have : (1 : WithBot ℕ∞) ≤ 0 := hh.trans hdim
  norm_num at this
end
end PiExponent.NumericalAmpleness
end OAI
end

section -- OAI.NumberTheory.PiExponent.Approximation.FrameSubopens
namespace OAI
namespace PiExponentSeshadri.Frames
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
variable {X : Scheme} {M : X.Modules}
public def restrictOpenFrame {U V : X.Opens} (h : V ≤ U) (e : M.restrict U.ι ≅ O U.toScheme) :
    M.restrict V.ι ≅ O V.toScheme :=
  ((Scheme.Modules.restrictFunctorCongr (X.homOfLE_ι h)).app M).symm ≪≫
    (Scheme.Modules.restrictFunctorComp (X.homOfLE h) U.ι).app M ≪≫
      restrictFrame (X.homOfLE h) e
lemma restrictOpenFrame_coefficient_global {U V : X.Opens} (h : V ≤ U)
    (e : M.restrict U.ι ≅ O U.toScheme) (s : O X ⟶ M) :
    coefficient (restrictOpenFrame h e) (restrictSection V.ι s) =
      (X.homOfLE h).appTop (coefficient e (restrictSection U.ι s)) := by
  unfold restrictOpenFrame
  rw [coefficient_transport]
  rw [← restrictSection_congr (X.homOfLE_ι h) s, Category.assoc]
  have he : (Scheme.Modules.restrictFunctorCongr (X.homOfLE_ι h)).hom.app M ≫
      ((Scheme.Modules.restrictFunctorCongr (X.homOfLE_ι h)).app M).symm.hom = 𝟙 _ :=
    Iso.hom_inv_id ((Scheme.Modules.restrictFunctorCongr (X.homOfLE_ι h)).app M)
  rw [he, Category.comp_id]
  exact coefficient_restrict_comp (X.homOfLE h) U.ι e s
lemma frameChange_restrictOpenFrame {U V W : X.Opens} (hWU : W ≤ U) (hWV : W ≤ V)
    (e : M.restrict U.ι ≅ O U.toScheme) (f : M.restrict V.ι ≅ O V.toScheme)
    (s : O X ⟶ M) (hs : coefficient e (restrictSection U.ι s) = 1) :
    (frameChange (restrictOpenFrame hWU e) (restrictOpenFrame hWV f) : Γ(W.toScheme,⊤)) =
      (X.homOfLE hWV).appTop (coefficient f (restrictSection V.ι s)) := by
  have h := coefficient_change (restrictOpenFrame hWU e) (restrictOpenFrame hWV f)
    (restrictSection W.ι s)
  rw [restrictOpenFrame_coefficient_global, restrictOpenFrame_coefficient_global,
    hs, map_one, mul_one] at h
  exact h.symm
end
end PiExponentSeshadri.Frames
end OAI
end

section -- OAI.NumberTheory.PiExponent.Approximation.FrameSubopensCoherence
namespace OAI
namespace PiExponentSeshadri.Frames
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
variable {X : Scheme} {M : X.Modules} {U V W : X.Opens}
lemma restrictOpenFrame_app (h : V ≤ U) (e : M.restrict U.ι ≅ O U.toScheme)
    (A : V.toScheme.Opens) (x : Γ(M.restrict V.ι,A)) :
    (restrictOpenFrame h e).hom.app A x =
      X.presheaf.map (homOfLE (show V.ι ''ᵁ A ≤ U.ι ''ᵁ (X.homOfLE h ''ᵁ A) from by
        simp [← Scheme.Hom.comp_image])).op
        (e.hom.app (X.homOfLE h ''ᵁ A)
          (M.presheaf.map (homOfLE
            (show U.ι ''ᵁ (X.homOfLE h ''ᵁ A) ≤ V.ι ''ᵁ A from by
              simp [← Scheme.Hom.comp_image])).op x)) := by
  simp only [restrictOpenFrame, Iso.trans_hom, Iso.symm_hom,
    Scheme.Modules.Hom.comp_app, Iso.app_inv, Iso.app_hom,
    Scheme.Modules.restrictFunctorCongr_inv_app_app,
    Scheme.Modules.restrictFunctorComp_hom_app_app]
  change ((X.homOfLE h).appIso A).hom (e.hom.app (X.homOfLE h ''ᵁ A)
    ((M.presheaf.map _ ≫ M.presheaf.map _) x)) = _
  simp only [Scheme.Hom.appIso_hom', Scheme.homOfLE_appLE]
  erw [← Functor.map_comp]
  rfl
lemma restrictOpenFrame_trans (h : W ≤ V) (k : V ≤ U)
    (e : M.restrict U.ι ≅ O U.toScheme) :
    restrictOpenFrame h (restrictOpenFrame k e) = restrictOpenFrame (h.trans k) e := by
  apply Iso.ext
  ext A x
  have hh := restrictOpenFrame_app h (restrictOpenFrame k e) A x
  let y := M.presheaf.map (homOfLE
    (show V.ι ''ᵁ (X.homOfLE h ''ᵁ A) ≤ W.ι ''ᵁ A from by
      simp [← Scheme.Hom.comp_image])).op x
  have hk := restrictOpenFrame_app k e (X.homOfLE h ''ᵁ A) y
  have hhk := congrArg (X.presheaf.map (homOfLE
    (show W.ι ''ᵁ A ≤ V.ι ''ᵁ (X.homOfLE h ''ᵁ A) from by
      simp [← Scheme.Hom.comp_image])).op) hk
  have hc := restrictOpenFrame_app (h.trans k) e A x
  refine hh.trans (hhk.trans (Eq.trans ?_ hc.symm))
  change (X.presheaf.map _ ≫ X.presheaf.map _)
    (e.hom.app (X.homOfLE k ''ᵁ (X.homOfLE h ''ᵁ A))
      ((M.presheaf.map _ ≫ M.presheaf.map _) x)) =
    X.presheaf.map _ (e.hom.app (X.homOfLE (h.trans k) ''ᵁ A)
      (M.presheaf.map _ x))
  erw [← Functor.map_comp, ← Functor.map_comp]
  let B := X.homOfLE k ''ᵁ (X.homOfLE h ''ᵁ A)
  let C := X.homOfLE (h.trans k) ''ᵁ A
  have hA : C ≤ B := by
    simp only [B, C, ← Scheme.Hom.comp_image, Scheme.homOfLE_homOfLE]
    exact le_rfl
  have hB : U.ι ''ᵁ B ≤ W.ι ''ᵁ A := by
    simp [B, ← Scheme.Hom.comp_image]
  have hC : W.ι ''ᵁ A ≤ U.ι ''ᵁ C := by
    simp [C, ← Scheme.Hom.comp_image]
  have hn := CategoryTheory.congr_fun
    (e.hom.mapPresheaf.naturality (homOfLE hA).op)
    (M.presheaf.map (homOfLE hB).op x)
  change e.hom.app C ((M.restrict U.ι).presheaf.map (homOfLE hA).op
    (M.presheaf.map (homOfLE hB).op x)) =
    U.toScheme.presheaf.map (homOfLE hA).op
      (e.hom.app B (M.presheaf.map (homOfLE hB).op x)) at hn
  refine Eq.trans ?_ (Eq.trans (congrArg (X.presheaf.map (homOfLE hC).op) hn).symm ?_)
  · change X.presheaf.map _ (e.hom.app B (M.presheaf.map _ x)) =
      (X.presheaf.map _ ≫ X.presheaf.map _) (e.hom.app B (M.presheaf.map _ x))
    erw [← Functor.map_comp]
    rfl
  · apply congrArg (X.presheaf.map (homOfLE hC).op)
    apply congrArg (e.hom.app C)
    change (M.presheaf.map _ ≫ M.presheaf.map _) x = M.presheaf.map _ x
    erw [← Functor.map_comp]
    rfl
end
end PiExponentSeshadri.Frames
end OAI
end


namespace OMA.R_mo_409550_R3_H2_R1

def H1 : Prop := ∀ ν : ℝ, 2 < ν → Nonempty (OAI.PiExponent.Parameters ν)

def H2 : Prop := (∀ ν : ℝ, 2 < ν → Nonempty (OAI.PiExponent.Parameters ν)) → ∀ ν : ℝ, 2 < ν → ∀ d : OAI.PiExponent.DeterminantContradiction.FixedData ν, ∀ L : ℝ, ∃ H : ℝ, L ≤ H ∧ Function.Surjective (OAI.PiExponent.DeterminantContradiction.actualMatrix d H).mulVecLin

theorem main : H1 → H2 → OMA.R_mo_409550_R3.H2 := by
  intro h1 h2
  exact h2 h1

end OMA.R_mo_409550_R3_H2_R1
