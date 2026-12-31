import OMAStatements.S_mo_363130

namespace OMA.P_mo_363130

open CategoryTheory CategoryTheory.Limits Opposite
open OMA.S_mo_363130

noncomputable section

variable {K : Type} [Field K]

private def dualUnit (K : Type) [Field K] :
    𝟭 (ModuleCat.{0} K) ⟶ (linearDual K).rightOp ⋙ linearDual K where
  app V := ModuleCat.ofHom (Module.Dual.eval K V)
  naturality _ _ _ := rfl

/-- Transposition of bilinear forms makes dualization a right adjoint. -/
private def dualAdjunction (K : Type) [Field K] : (linearDual K).rightOp ⊣ linearDual K :=
  Adjunction.mkOfUnitCounit
    { unit := dualUnit K
      counit :=
        { app V := (ModuleCat.ofHom (Module.Dual.eval K (↑(unop V) : Type))).op
          naturality _ _ _ := rfl }
      left_triangle := rfl
      right_triangle := rfl }

/-- A linear map whose transpose is bijective is itself bijective. -/
private lemma dualReflectsIsomorphisms (K : Type) [Field K] :
    (linearDual K).ReflectsIsomorphisms where
  reflects f hf := by
    have h : Function.Bijective f.unop.hom.dualMap :=
      (ConcreteCategory.isIso_iff_bijective ((linearDual K).map f)).mp hf
    exact (isIso_unop_iff f).mp
      ((ConcreteCategory.isIso_iff_bijective f.unop).mpr (LinearMap.dualMap_bijective_iff.mp h))

private lemma isIso_dualUnit (V : ModuleCat.{0} K) [FiniteDimensional K V] :
    IsIso ((dualUnit K).app V) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr (Module.evalEquiv K V).bijective

private def dualIsColimit {J : Type} [SmallCategory J] {D : J ⥤ ModuleCat.{0} K}
    (L : Cone D) (hL : IsLimit L) [∀ j, FiniteDimensional K (D.obj j)]
    [FiniteDimensional K L.pt] : IsColimit ((linearDual K).mapCocone L.op) := by
  let F := linearDual K
  let s := F.mapCocone L.op
  let t := coneRightOpOfCocone s
  letI : F.IsRightAdjoint := (dualAdjunction K).isRightAdjoint
  letI : F.ReflectsIsomorphisms := dualReflectsIsomorphisms K
  letI : HasLimitsOfShape J (ModuleCat.{0} K)ᵒᵖ := hasLimitsOfShape_op_of_hasColimitsOfShape
  letI : ReflectsLimitsOfShape J F := reflectsLimitsOfShape_of_reflectsIsomorphisms
  let e : D ≅ (D.op ⋙ F).rightOp ⋙ F :=
    NatIso.ofComponents (F := D) (G := (D.op ⋙ F).rightOp ⋙ F) (fun j => by
      letI := isIso_dualUnit (D.obj j)
      exact asIso ((dualUnit K).app (D.obj j)))
      (fun p => (dualUnit K).naturality (D.map p))
  letI := isIso_dualUnit L.pt
  have he : (Cone.postcompose e.hom).obj L ≅ F.mapCone t :=
    Cone.ext (asIso ((dualUnit K).app L.pt)) (fun j => (dualUnit K).naturality (L.π.app j))
  have h : IsLimit (F.mapCone t) := (IsLimit.equivOfNatIsoOfIso e L _ he) hL
  exact isColimitOfConeRightOpOfCocone (D.op ⋙ F) (isLimitOfReflects F h)

end

end OMA.P_mo_363130

open CategoryTheory CategoryTheory.Limits OMA.P_mo_363130 in
theorem OMA.solution : type_of% @OMA.S_mo_363130.main := by
  intro K J _ _ c D L hD hL h
  obtain ⟨h⟩ := h
  refine ⟨HomologicalComplex.isColimitOfEval _ _ (fun n => ?_)⟩
  let E := HomologicalComplex.eval (ModuleCat.{0} K) c n
  letI (j : J) : FiniteDimensional K ((D ⋙ E).obj j) := hD j n
  letI : FiniteDimensional K (E.mapCone L).pt := hL n
  exact dualIsColimit (E.mapCone L) (isLimitOfPreserves E h)
