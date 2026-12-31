import OMAStatements.S_mo_164616

-- Credit: @bigdegenenergy

namespace OMA.R_mo_164616_R1

open CategoryTheory AlgebraicGeometry
open OMA.S_mo_164616 (Base modP geometricGeneric Covers)

/-- In dimension at most zero, compare the geometric generic fibres themselves.
The special fibres need not split over `ZMod p`, and their degree is unrestricted.
The intended proof uses openness of the quasi-finite locus and properness over
 the local base to obtain finiteness. Smoothness then gives finite étaleness.
Finite flat rank can be read on the special fibre, and the generic fibres split
 over the algebraic closure as finite disjoint unions of points of that rank. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X₁ X₂ : Over (Base p)),
    Smooth X₁.hom → IsProper X₁.hom →
    Smooth X₂.hom → IsProper X₂.hom →
    Nonempty ((Over.pullback (modP p)).obj X₁ ≅ (Over.pullback (modP p)).obj X₂) →
    topologicalKrullDim ↥((Over.pullback (modP p)).obj X₁).left ≤ 0 →
    Nonempty ((Over.pullback (geometricGeneric p)).obj X₁ ≅
      (Over.pullback (geometricGeneric p)).obj X₂)

/-- The remaining comparison, when the common special fibre has a
positive-dimensional component. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X₁ X₂ : Over (Base p)),
    Smooth X₁.hom → IsProper X₁.hom →
    Smooth X₂.hom → IsProper X₂.hom →
    Nonempty ((Over.pullback (modP p)).obj X₁ ≅ (Over.pullback (modP p)).obj X₂) →
    0 < topologicalKrullDim ↥((Over.pullback (modP p)).obj X₁).left →
    Nonempty (Covers ((Over.pullback (geometricGeneric p)).obj X₁).left ≌
      Covers ((Over.pullback (geometricGeneric p)).obj X₂).left)

theorem covers_equiv_of_iso {X Y : Scheme.{0}} (e : X ≅ Y) :
    Nonempty (Covers X ≌ Covers Y) := by
  let W : MorphismProperty Scheme.{0} := @IsFinite ⊓ @Etale
  have hFin : MorphismProperty.RespectsIso (@IsFinite : MorphismProperty Scheme.{0}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hEt : MorphismProperty.RespectsIso (@Etale : MorphismProperty Scheme.{0}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have : W.RespectsIso := @MorphismProperty.RespectsIso.inf _ _ _ _ hFin hEt
  let E := Over.mapIso e
  have h : (W.overObj (X := Y)).inverseImage E.functor = W.overObj (X := X) := by
    funext A
    apply propext
    change W (A.hom ≫ e.hom) ↔ W A.hom
    exact W.cancel_right_of_respectsIso A.hom e.hom
  change Nonempty ((W.overObj (X := X)).FullSubcategory ≌
    (W.overObj (X := Y)).FullSubcategory)
  exact ⟨E.congrFullSubcategory h⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_164616.main := by
  intro h₁ h₂ p hp X₁ X₂ hs₁ hp₁ hs₂ hp₂ hiso
  by_cases hd : topologicalKrullDim ↥((Over.pullback (modP p)).obj X₁).left ≤ 0
  · obtain ⟨e⟩ := h₁ p X₁ X₂ hs₁ hp₁ hs₂ hp₂ hiso hd
    exact covers_equiv_of_iso ((Over.forget _).mapIso e)
  · exact h₂ p X₁ X₂ hs₁ hp₁ hs₂ hp₂ hiso (lt_of_not_ge hd)

end OMA.R_mo_164616_R1
