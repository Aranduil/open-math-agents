-- corrects: mo-515360
import Mathlib

/- https://mathoverflow.net/questions/515360
The explicitly requested ordinary-site case, using the injective presentation
of space-valued presheaves by simplicial presheaves. -/

namespace OMA.S_mo_515360_c2

open CategoryTheory CategoryTheory.Limits

universe u

variable {C : Type u} [SmallCategory C]

/-- Extension against every objectwise anodyne extension. -/
def InjectivelyFibrant (A : Cᵒᵖ ⥤ SSet.{u}) : Prop :=
  ∀ (X Y : Cᵒᵖ ⥤ SSet.{u}) (i : X ⟶ Y),
    (∀ c, SSet.anodyneExtensions (i.app c)) →
    ∀ a : X ⟶ A, ∃ b : Y ⟶ A, i ≫ b = a

/-- The mapping-space restriction along i lifts against every simplicial
monomorphism, expressed by adjunction with pointwise product. -/
def RestrictionTrivialFibration {X Y : Cᵒᵖ ⥤ SSet.{u}} (i : X ⟶ Y)
    (A : Cᵒᵖ ⥤ SSet.{u}) : Prop :=
  ∀ (K L : SSet.{u}) (j : K ⟶ L), Mono j →
    ∀ (a : (Y ⨯ (Functor.const Cᵒᵖ).obj K) ⟶ A)
      (b : (X ⨯ (Functor.const Cᵒᵖ).obj L) ⟶ A),
      Limits.prod.map i (𝟙 ((Functor.const Cᵒᵖ).obj K)) ≫ a =
        Limits.prod.map (𝟙 X) ((Functor.const Cᵒᵖ).map j) ≫ b →
      ∃ d : (Y ⨯ (Functor.const Cᵒᵖ).obj L) ⟶ A,
        Limits.prod.map (𝟙 Y) ((Functor.const Cᵒᵖ).map j) ≫ d = a ∧
        Limits.prod.map i (𝟙 ((Functor.const Cᵒᵖ).obj L)) ≫ d = b

/-- Derived descent for an injectively fibrant target. -/
def Descent (A : Cᵒᵖ ⥤ SSet.{u}) {c : C} (U : Sieve c) : Prop :=
  RestrictionTrivialFibration
    (Functor.whiskerRight U.functorInclusion (Functor.const SimplexCategoryᵒᵖ)) A

theorem main :
    ∀ {D : Type u} [SmallCategory D] (J : ∀ c : D, Set (Sieve c)),
      (∀ ⦃c c' : D⦄ (f : c' ⟶ c) ⦃U : Sieve c⦄, U ∈ J c →
        ∃ V ∈ J c', V ≤ U.pullback f) →
      ∀ (A : Dᵒᵖ ⥤ SSet.{u}), InjectivelyFibrant A →
        (∀ ⦃c : D⦄ ⦃U : Sieve c⦄, U ∈ J c → Descent A U) →
        ∀ ⦃c : D⦄ ⦃U V : Sieve c⦄, U ∈ J c → U ≤ V → Descent A V := by sorry

end OMA.S_mo_515360_c2
