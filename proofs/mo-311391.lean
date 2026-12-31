import OMAStatements.S_mo_311391

open AlgebraicGeometry CategoryTheory Opposite Pretriangulated
open CategoryTheory.Pretriangulated.Opposite

theorem OMA.solution : type_of% @OMA.S_mo_311391.main := by
  intro C Y f omegaY omegaCD d T U F
  letI : HasDerivedCategory C.Modules := HasDerivedCategory.standard C.Modules
  have hT : T ∈ distTriang _ := DerivedCategory.mappingCone_triangle_distinguished _
  have hU : U ∈ distTriang _ := op_distinguished T hT
  refine ⟨hT, ?_, fun n => F.homologySequenceComposableArrows₅_exact U hU n (n + 1) rfl⟩
  rw [F.homologySequence_mono_shift_map_mor₁_iff U hU (-1) 0 (by norm_num)]
  ext x
  have h1 : DerivedCategory.TStructure.t.IsLE T.obj₁ 0 := by
    change DerivedCategory.TStructure.t.IsLE
      (DerivedCategory.Q.obj ((CochainComplex.singleFunctor C.Modules 0).obj _)) 0
    infer_instance
  have key : ∀ A : C.Modules, DerivedCategory.TStructure.t.IsGE
      (((DerivedCategory.singleFunctor C.Modules 0).obj A)⟦(-1 : ℤ)⟧) 1 := fun A =>
    DerivedCategory.TStructure.t.isGE_shift _ 0 (-1) 1
  have h2 := key (SheafOfModules.unit C.ringCatSheaf)
  have hx : x = 0 := DerivedCategory.TStructure.t.zero (X := T.obj₁) x 0 1
  rw [hx, map_zero]
  rfl
