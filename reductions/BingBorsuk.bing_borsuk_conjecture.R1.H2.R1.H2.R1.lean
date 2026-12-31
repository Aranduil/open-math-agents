import OMAReductions.R_BingBorsuk_bing_borsuk_conjecture_R1_H2_R1

-- Reduction BingBorsuk.bing_borsuk_conjecture.R1.H2.R1.H2.R1 of step BingBorsuk.bing_borsuk_conjecture.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_BingBorsuk_bing_borsuk_conjecture_R1_H2_R1_H2_R1

open Set Filter Topology TopologicalSpace
open scoped ENNReal Manifold
open OMA.R_BingBorsuk_bing_borsuk_conjecture_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → n % 2 ≠ 0 → 3 ≤ n →
    ∀ (Y : Type) [TopologicalSpace Y] [ConnectedSpace Y] [MetrizableSpace Y]
      [HomogeneousSpace Y] [IsAbsoluteNeighborhoodRetract Y],
      HasLebesgueCoveringDimensionEq Y n →
      ∃ U : Set Y, IsOpen U ∧ U.Nonempty ∧ Nonempty (U ≃ₜ (Fin n → ℝ))

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → n % 2 ≠ 0 → 3 ≤ n →
    ∀ (Y : Type) [TopologicalSpace Y] [ConnectedSpace Y] [MetrizableSpace Y]
      [HomogeneousSpace Y] [IsAbsoluteNeighborhoodRetract Y],
      HasLebesgueCoveringDimensionEq Y n →
      ∃ U : Set Y, IsOpen U ∧ U.Nonempty ∧ Nonempty (U ≃ₜ (Fin n → ℝ))

theorem main : H1 → H2 →
    OMA.R_BingBorsuk_bing_borsuk_conjecture_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_BingBorsuk_bing_borsuk_conjecture_R1_H2_R1_H2_R1
