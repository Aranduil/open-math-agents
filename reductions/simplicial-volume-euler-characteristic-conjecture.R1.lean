import OMAStatements.S_simplicial_volume_euler_characteristic_conjecture

-- Reduction simplicial-volume-euler-characteristic-conjecture.R1 of Simplicial volume and Euler characteristic for higher-dimensional nonpositively curved manifolds
-- Credit: @adavidzh

namespace OMA.R_simplicial_volume_euler_characteristic_conjecture_R1
open OMA.S_simplicial_volume_euler_characteristic_conjecture
open scoped Manifold ContDiff

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (E n) M] [IsManifold (𝓡 n) ∞ M] (g : SmoothMetric n M) (z : Chain ℤ n M), n % 2 = 0 → 4 < n → NonpositiveSectionalCurvature g → IsFundamentalCycle n z →
    eulerCharacteristic n M ≠ 0 → 0 < simplicialVolume z

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (E n) M] [IsManifold (𝓡 n) ∞ M] (g : SmoothMetric n M) (z : Chain ℤ n M), n % 2 ≠ 0 → 4 < n → NonpositiveSectionalCurvature g → IsFundamentalCycle n z →
    eulerCharacteristic n M ≠ 0 → 0 < simplicialVolume z

theorem main : H1 → H2 →
    type_of% @OMA.S_simplicial_volume_euler_characteristic_conjecture.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n M _inst2 _inst3 _inst4 _inst5 _inst6 g z
  by_cases hc : n % 2 = 0
  · exact @h1 n M _inst2 _inst3 _inst4 _inst5 _inst6 g z hc
  · exact @h2 n M _inst2 _inst3 _inst4 _inst5 _inst6 g z hc

end OMA.R_simplicial_volume_euler_characteristic_conjecture_R1
