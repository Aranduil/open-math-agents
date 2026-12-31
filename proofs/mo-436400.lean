import OMAStatements.S_mo_436400
import Mathlib

open CategoryTheory

namespace OMA_Helpers

theorem key {C D : Type} [Groupoid.{0} C] [Groupoid.{0} D] (F : C ⥤ D) (x : D)
    {P Y Z : C} (u : P ⟶ Y) (v : P ⟶ Z) (g : F.obj Y ⟶ x) (k : F.obj Z ⟶ x) :
    F.map u ≫ g = F.map v ≫ k ↔ ∃! f : Y ⟶ Z, u ≫ f = v ∧ F.map f ≫ k = g := by
  constructor
  · intro h
    refine ⟨Groupoid.inv u ≫ v, ⟨by simp, ?_⟩, ?_⟩
    · rw [F.map_comp, Category.assoc, ← h, ← Category.assoc, ← F.map_comp,
        Groupoid.inv_comp, F.map_id, Category.id_comp]
    · rintro f ⟨h1, _⟩
      rw [← h1, ← Category.assoc, Groupoid.inv_comp, Category.id_comp]
  · rintro ⟨f, ⟨h1, h2⟩, _⟩
    rw [← h1, ← h2, F.map_comp, Category.assoc]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_436400.main := by
  intro C D _ _ F x P
  constructor
  · intro g
    refine ⟨StructuredArrow.mk (Y := CostructuredArrow.mk g) (𝟙 P), ?_⟩
    change F.map (𝟙 P) ≫ g = g
    simp
  · intro a b
    exact OMA_Helpers.key F x a.hom b.hom a.right.hom b.right.hom
