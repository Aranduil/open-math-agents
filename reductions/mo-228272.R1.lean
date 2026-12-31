import OMAStatements.S_mo_228272

-- Reduction mo-228272.R1 of Finiteness of torsion in $\mathcal{K}_2$-cohomology
-- Credit: @adavidzh

namespace OMA.R_mo_228272_R1
open OMA.S_mo_228272
open AlgebraicGeometry CategoryTheory
open scoped Classical DirectSum
open Classical in
open Classical in

/-- First half. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of (NumberField.RingOfIntegers F))) [IsIntegral X] [IsLocallyNoetherian X] [IsProper f] [Flat f], Nonempty F → (∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) →
      let S := Spec (CommRingCat.of (NumberField.RingOfIntegers F))
      let η := genericPoint S
      IsIntegral (f.fiber η) →
      Smooth (f.fiberToSpecResidueField η) →
      topologicalKrullDim (f.fiber η) = 1 →
      Set.Finite {a : H1K2 X | ∃ n : ℕ, 0 < n ∧ n • a = 0}

/-- Second half. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of (NumberField.RingOfIntegers F))) [IsIntegral X] [IsLocallyNoetherian X] [IsProper f] [Flat f], ¬ Nonempty F → (∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) →
      let S := Spec (CommRingCat.of (NumberField.RingOfIntegers F))
      let η := genericPoint S
      IsIntegral (f.fiber η) →
      Smooth (f.fiberToSpecResidueField η) →
      topologicalKrullDim (f.fiber η) = 1 →
      Set.Finite {a : H1K2 X | ∃ n : ℕ, 0 < n ∧ n • a = 0}

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_228272.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro F _inst1 _inst2 X f _inst5 _inst6 _inst7 _inst8
  by_cases hc : Nonempty F
  · exact @h1 F _inst1 _inst2 X f _inst5 _inst6 _inst7 _inst8 hc
  · exact @h2 F _inst1 _inst2 X f _inst5 _inst6 _inst7 _inst8 hc

end OMA.R_mo_228272_R1
