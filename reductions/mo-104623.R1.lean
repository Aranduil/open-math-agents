import OMAStatements.S_mo_104623

-- Reduction mo-104623.R1 of Negative Einstein manifolds
-- Credit: @adavidzh

universe u

namespace OMA.R_mo_104623_R1
open OMA.S_mo_104623
open Manifold Bundle MeasureTheory Set
open scoped Manifold ContDiff BigOperators ENNReal

/-- First half. -/
def H1 : Prop :=
  ∃ (n : ℕ), n % 2 = 0 ∧ ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M) (_ : CompactSpace M) (_ : ConnectedSpace M) (_ : ChartedSpace (Coordinates n) M) (_ : IsManifold (𝓡 n) ∞ M) (g₁ g₂ : SmoothMetric n M), 2 ≤ n ∧ IsNegEinsteinNormalized g₁ ∧ IsNegEinsteinNormalized g₂ ∧
        riemannianVolume g₁ ≠ riemannianVolume g₂

/-- Second half. -/
def H2 : Prop :=
  ∃ (n : ℕ), n % 2 ≠ 0 ∧ ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M) (_ : CompactSpace M) (_ : ConnectedSpace M) (_ : ChartedSpace (Coordinates n) M) (_ : IsManifold (𝓡 n) ∞ M) (g₁ g₂ : SmoothMetric n M), 2 ≤ n ∧ IsNegEinsteinNormalized g₁ ∧ IsNegEinsteinNormalized g₂ ∧
        riemannianVolume g₁ ≠ riemannianVolume g₂

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_104623.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨n, _hc, hrest⟩
  exact ⟨n, hrest⟩

end OMA.R_mo_104623_R1
