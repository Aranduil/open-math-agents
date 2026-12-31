import OMAStatements.S_mo_328089

/-!
Credit: @bigdegenenergy

Separate the finite case from the nonfinite arithmetic Bertini problem.
In the finite case the source is affine, say `Spec B`. Here `B` is a nonzero
finite flat algebra over the number ring. Its generic algebra is a finite
field extension in characteristic zero, hence separable. After inverting a
nonzero base element the finite flat algebra is étale. Choose a rational
prime ℓ outside the finite set lying below the excluded primes of the number
ring. Then `B/ℓB` is nonzero (finite flat of positive rank) and finite étale
over the product of finite fields given by the base modulo ℓ, provided ℓ
also avoids ramification in the number ring. Thus its local rings are fields.

For generators `b₁, …, bᵣ` of `B` over the base, use the coordinates
`[ℓ : 1 : b₁ : … : bᵣ]`. On the chart at the coordinate `1` the resulting
map is a closed immersion by surjectivity of the coordinate-ring map. The
map to projective space is proper (the source is finite over the base and
projective space is separated), so this immersion is closed globally.
The generic point is off the cutting hyperplane, and on that chart the
scheme pullback of the reduced coordinate hyperplane is exactly `Spec (B/ℓB)`.
The finite case therefore does not need the original embedding or the
regularity assumption on the source.
-/

namespace OMA.R_mo_328089_R1

open CategoryTheory AlgebraicGeometry
open OMA.S_mo_328089 (ProjectiveOver HasRegularSection)

/-- The finite flat integral case, with no input projective embedding. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    let S := NumberField.RingOfIntegers K
    ∀ (X : Scheme.{0}) (p : X ⟶ Spec (CommRingCat.of S)),
      IsIntegral X → Flat p → IsFinite p → HasRegularSection S p

/-- The nonfinite projective case, retaining all the original assumptions. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    let S := NumberField.RingOfIntegers K
    ∀ (X : Scheme.{0}) (p : X ⟶ Spec (CommRingCat.of S)),
      IsIntegral X → Flat p → ProjectiveOver S p → OMA.S_mo_328089.Regular X →
        ¬ IsFinite p → HasRegularSection S p

theorem main : H1 → H2 → type_of% @OMA.S_mo_328089.main := by
  classical
  intro hfin hnonfin K _ _ S X p hi hf hp hr
  by_cases h : IsFinite p
  · exact hfin K X p hi hf h
  · exact hnonfin K X p hi hf hp hr h

end OMA.R_mo_328089_R1
