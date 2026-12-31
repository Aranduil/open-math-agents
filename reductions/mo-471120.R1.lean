import OMAStatements.S_mo_471120

-- Reduction mo-471120.R1 of Are there isospectrally equivalent exotic spheres?
-- Credit: @adavidzh

namespace OMA.R_mo_471120_R1
open OMA.S_mo_471120
open Bundle Manifold
open scoped BigOperators ContDiff Manifold

/-- First half. -/
def H1 : Prop :=
  ∃ (n : ℕ), n % 2 = 0 ∧ ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (_ : ChartedSpace (Coordinates n) X) (_ : ChartedSpace (Coordinates n) Y) (_ : IsManifold (𝓡 n) ∞ X) (_ : IsManifold (𝓡 n) ∞ Y) (g : SmoothMetric n X) (h : SmoothMetric n Y), IsExoticSphere n X ∧ IsExoticSphere n Y ∧
      (¬ Nonempty (Diffeomorph (𝓡 n) (𝓡 n) X Y ∞)) ∧
      ∀ eigenvalue : ℝ, eigenvalueMultiplicity g eigenvalue = eigenvalueMultiplicity h eigenvalue

/-- Second half. -/
def H2 : Prop :=
  ∃ (n : ℕ), n % 2 ≠ 0 ∧ ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y) (_ : ChartedSpace (Coordinates n) X) (_ : ChartedSpace (Coordinates n) Y) (_ : IsManifold (𝓡 n) ∞ X) (_ : IsManifold (𝓡 n) ∞ Y) (g : SmoothMetric n X) (h : SmoothMetric n Y), IsExoticSphere n X ∧ IsExoticSphere n Y ∧
      (¬ Nonempty (Diffeomorph (𝓡 n) (𝓡 n) X Y ∞)) ∧
      ∀ eigenvalue : ℝ, eigenvalueMultiplicity g eigenvalue = eigenvalueMultiplicity h eigenvalue

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_471120.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨n, _hc, hrest⟩
  exact ⟨n, hrest⟩

end OMA.R_mo_471120_R1
