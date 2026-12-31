import OMAStatements.S_mo_49039_c2

/-!
# Reduction of the curve extension problem over a base ring

Separates the one-point property of Spec k and surjectivity of any
structure morphism admitting a section from the main descent statement.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OMA.R_mo_49039_c2_R1

def H1 : Prop :=
  ∀ (k : Type) [Field k],
    Nonempty (Spec (CommRingCat.of k)) ∧ Subsingleton (Spec (CommRingCat.of k))

def H2 : Prop :=
  ∀ (k : Type) [Field k] (C : Scheme.{0}) (c : C ⟶ Spec (CommRingCat.of k))
    (p : Spec (CommRingCat.of k) ⟶ C), p ≫ c = 𝟙 (Spec (CommRingCat.of k)) →
    AlgebraicGeometry.Surjective c

def H3 : Prop :=
  ∀ (k : Type) [Field k] (R : Type) [CommRing R] [Algebra k R] [IsNoetherianRing R],
  Nonempty (Spec (CommRingCat.of k)) ∧ Subsingleton (Spec (CommRingCat.of k)) →
  let S := Spec (CommRingCat.of k)
  let t := Spec.map (CommRingCat.ofHom (algebraMap k R))
  ∀ (C : Scheme.{0}) (c : C ⟶ S) (p : S ⟶ C),
  AlgebraicGeometry.IsIntegral C → AlgebraicGeometry.IsProper c →
  SmoothOfRelativeDimension 1 c → p ≫ c = 𝟙 S →
  AlgebraicGeometry.Surjective c →
  ∀ (U : Scheme.{0}) (j : U ⟶ C), IsOpenImmersion j → Set.range j = (Set.range p)ᶜ →
  let B := pullback c t
  let i := pullback.snd j (pullback.fst c t)
  ∀ (Y : Scheme.{0}) (y : Y ⟶ pullback j (pullback.fst c t)),
  (∃ (F : Scheme.{0}) (f : F ⟶ S), Nonempty F ∧ IsAffine F ∧ Smooth f ∧
    ∃ (V : Scheme.{0}) (v : V ⟶ pullback j (pullback.fst c t)),
    Etale v ∧ AlgebraicGeometry.Surjective v ∧
    ∃ a : pullback y v ⟶ F,
      IsPullback a (pullback.snd y v) f (v ≫ i ≫ pullback.fst c t ≫ c)) →
  ∃ (X : Scheme.{0}) (x : X ⟶ B), AlgebraicGeometry.Flat x ∧
    AlgebraicGeometry.Surjective x ∧ ∃ b : Y ⟶ X, IsPullback b y x i

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_49039_c2.main := by
  intro h1 h2 h3 k _ R _ _ _ S t C c p hInt hProp hSm hsec
  exact h3 k R (h1 k) C c p hInt hProp hSm hsec (h2 k C c p hsec)

end OMA.R_mo_49039_c2_R1
