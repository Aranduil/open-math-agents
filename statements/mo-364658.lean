import Mathlib

/-!
# A normal proper model of a p-adic abelian variety

Source: https://mathoverflow.net/questions/364658
Credit: @xstreck1
-/

namespace OMA.S_mo_364658

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MonObj

/-- Normality of the model is a condition on every local ring. -/
def NormalModel (X : Scheme) : Prop :=
  ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)

/-- A proper flat model with the given generic fibre. The section must
extend the origin under the specified isomorphism. The final open
neighbourhood tests smoothness in the special fibre itself. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (A : Over (Spec (.of ℚ_[p]))) [GrpObj A],
    IsProper A.hom → Smooth A.hom → GeometricallyIntegral A.hom →
    let generic := Spec.map (CommRingCat.ofHom (algebraMap ℤ_[p] ℚ_[p]))
    let closed := Spec.map (CommRingCat.ofHom (PadicInt.toZMod : ℤ_[p] →+* ZMod p))
    ∃ (X : Scheme) (f : X ⟶ Spec (.of ℤ_[p])), NormalModel X ∧
      IsProper f ∧ Flat f ∧ GeometricallyIntegral (pullback.snd f closed) ∧
      ∃ (e : pullback f generic ≅ A.left) (s : Spec (.of ℤ_[p]) ⟶ X),
        e.hom ≫ A.hom = pullback.snd f generic ∧ s ≫ f = 𝟙 _ ∧
        η[A].left ≫ e.inv ≫ pullback.fst f generic = generic ≫ s ∧
        ∃ (t : Spec (.of (ZMod p)) ⟶ pullback f closed),
          t ≫ pullback.fst f closed = closed ≫ s ∧ t ≫ pullback.snd f closed = 𝟙 _ ∧
          ∃ U : (pullback f closed).Opens, (∀ z, t z ∈ U) ∧
            Smooth (U.ι ≫ pullback.snd f closed) := by
  sorry

end OMA.S_mo_364658
