import OMAStatements.S_mo_454862
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Center.Linear
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

open CategoryTheory

namespace Reconstruction

noncomputable def endEquiv {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Full] [F.Faithful] [F.Additive]
    (X : C) : End X ≃+* End (F.obj X) where
  toEquiv := Equiv.ofBijective (fun f : End X => F.map f)
    ⟨F.map_injective, F.map_surjective⟩
  map_mul' f g := F.map_comp g f
  map_add' f g := F.map_add

noncomputable def centerEquiv {C D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.IsEquivalence] [F.Additive] :
    CatCenter C ≃+* CatCenter D :=
  (endEquiv ((Functor.whiskeringRight C C D).obj F) (𝟭 C)).trans
    (endEquiv ((Functor.whiskeringLeft C D D).obj F) (𝟭 D)).symm

noncomputable def scalarEquiv (R : Type) [CommRing R] :
    R ≃+* CatCenter (ModuleCat.{0} R) := by
  apply RingEquiv.ofBijective (Linear.toCatCenter R (ModuleCat.{0} R))
  constructor
  · intro a b h
    have e := congrArg (fun z : CatCenter (ModuleCat.{0} R) =>
      z.app (ModuleCat.of R R) (1 : R)) h
    change a * 1 = b * 1 at e
    simpa using e
  · intro z
    refine ⟨z.app (ModuleCat.of R R) (1 : R), ?_⟩
    apply CatCenter.ext
    intro M
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have h := CatCenter.naturality z (ModuleCat.ofHom (LinearMap.toSpanSingleton R M x))
    have e := congrArg (fun f : ModuleCat.of R R ⟶ M => f (1 : R)) h
    change z.app M ((1 : R) • x) = z.app (ModuleCat.of R R) (1 : R) • x at e
    rw [one_smul] at e
    exact e.symm

end Reconstruction

theorem OMA.solution : type_of% @OMA.S_mo_454862.main := by
  intro R S _ _
  constructor
  · rintro ⟨e⟩
    let : e.functor.Additive := e.functor.additive_of_preserves_binary_products
    exact ⟨((Reconstruction.scalarEquiv R).trans
      (Reconstruction.centerEquiv e.functor)).trans (Reconstruction.scalarEquiv S).symm⟩
  · rintro ⟨e⟩
    exact ⟨ModuleCat.restrictScalarsEquivalenceOfRingEquiv e.symm⟩
