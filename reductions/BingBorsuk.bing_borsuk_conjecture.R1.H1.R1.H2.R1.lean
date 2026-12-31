import OMAReductions.R_BingBorsuk_bing_borsuk_conjecture_R1_H1_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_BingBorsuk_bing_borsuk_conjecture_R1_H1_R1_H2_R1

open Set Filter Topology TopologicalSpace
open scoped ENNReal

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → (n = 1 ∨ n = 2) →
    ∀ (Y : Type) [TopologicalSpace Y] [ConnectedSpace Y] [MetrizableSpace Y]
      [HomogeneousSpace Y] [LocallyCompactSpace Y],
      LocallyContractibleSpace Y → HasLebesgueCoveringDimensionEq Y n →
      Nonempty (ChartedSpace (Fin n → ℝ) Y)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → (n = 1 ∨ n = 2) →
    ∀ (Y : Type) [TopologicalSpace Y] [ConnectedSpace Y] [MetrizableSpace Y]
      [HomogeneousSpace Y] [LocallyCompactSpace Y],
      LocallyContractibleSpace Y → HasLebesgueCoveringDimensionEq Y n →
      Nonempty (ChartedSpace (Fin n → ℝ) Y)

theorem main : H1 → H2 → OMA.R_BingBorsuk_bing_borsuk_conjecture_R1_H1_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_BingBorsuk_bing_borsuk_conjecture_R1_H1_R1_H2_R1
