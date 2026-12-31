import OMAStatements.S_mo_242111

-- Reduction mo-242111.R1 of Center of affine W-algebras
-- Credit: @adavidzh

namespace OMA.R_mo_242111_R1
open OMA.S_mo_242111
open LieAlgebra LieAlgebra.IsKilling

/-- First half. -/
def H1 : Prop :=
  ∀ (g : Type) [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g] [LieAlgebra.IsSimple ℂ g] (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra] (b : (rootSystem H).Base) (χ : LieCharacter ℂ (nilp H b)) (B : LinearMap.BilinForm ℂ g) (k : ℂ), Nonempty g → NonDegenerate H b χ → IsNormalized H B →
      (HasNontrivialCenter (nilp H b) B k χ ↔ ∀ x y, killingForm ℂ g x y = -2 * k * B x y)

/-- Second half. -/
def H2 : Prop :=
  ∀ (g : Type) [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g] [LieAlgebra.IsSimple ℂ g] (H : LieSubalgebra ℂ g) [H.IsCartanSubalgebra] (b : (rootSystem H).Base) (χ : LieCharacter ℂ (nilp H b)) (B : LinearMap.BilinForm ℂ g) (k : ℂ), ¬ Nonempty g → NonDegenerate H b χ → IsNormalized H B →
      (HasNontrivialCenter (nilp H b) B k χ ↔ ∀ x y, killingForm ℂ g x y = -2 * k * B x y)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_242111.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro g _inst1 _inst2 _inst3 _inst4 _inst5 H _inst7 b χ B k
  by_cases hc : Nonempty g
  · exact @h1 g _inst1 _inst2 _inst3 _inst4 _inst5 H _inst7 b χ B k hc
  · exact @h2 g _inst1 _inst2 _inst3 _inst4 _inst5 H _inst7 b χ B k hc

end OMA.R_mo_242111_R1
