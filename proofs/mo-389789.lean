import OMAStatements.S_mo_389789
import Mathlib

open CategoryTheory CategoryTheory.PreGaloisCategory

theorem OMA.solution : type_of% @OMA.S_mo_389789.main := by
  intro C _ _ F _
  refine ⟨fun {_ _} f => autMapHom f.val, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro A B f σ
    exact comp_autMap f.val σ
  · intro A
    apply MonoidHom.ext
    intro σ
    exact congrFun (autMap_id (A := A.obj)) σ
  · intro A B D f g
    apply MonoidHom.ext
    intro σ
    exact congrFun (autMap_comp f.val g.val) σ
  · intro transition h
    funext A B f
    apply MonoidHom.ext
    intro σ
    exact (autMap_unique f.val σ (transition f σ) (h.1 f σ)).symm
