import OMAStatements.S_mo_430570

-- Reduction mo-430570.R1 of Lower bound for $h^0(X, \operatorname{Sym}^n \Omega_X)$
-- Credit: @adavidzh

namespace OMA.R_mo_430570_R1
open OMA.S_mo_430570
open scoped Manifold ContDiff

/-- First half. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace Plane X] [IsManifold 𝓘(ℂ, Plane) ∞ X], Nonempty X → GeneralType X → ∀ n : ℕ, GloballyGenerated n X →
        ∃ s : Fin ((n + 2) * (n + 1) / 2) → FieldOfCoeffs n X,
          (∀ i, SymmetricSection (s i)) ∧ LinearIndependent ℂ s

/-- Second half. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace Plane X] [IsManifold 𝓘(ℂ, Plane) ∞ X], ¬ Nonempty X → GeneralType X → ∀ n : ℕ, GloballyGenerated n X →
        ∃ s : Fin ((n + 2) * (n + 1) / 2) → FieldOfCoeffs n X,
          (∀ i, SymmetricSection (s i)) ∧ LinearIndependent ℂ s

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_430570.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro X _inst1 _inst2 _inst3 _inst4 _inst5 _inst6
  by_cases hc : Nonempty X
  · exact @h1 X _inst1 _inst2 _inst3 _inst4 _inst5 _inst6 hc
  · exact @h2 X _inst1 _inst2 _inst3 _inst4 _inst5 _inst6 hc

end OMA.R_mo_430570_R1
