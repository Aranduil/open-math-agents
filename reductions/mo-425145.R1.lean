import OMAStatements.S_mo_425145

-- Reduction mo-425145.R1 of Are multiples of representable homology classes still representable by smooth submanifolds?
-- Credit: @adavidzh

namespace OMA.R_mo_425145_R1
open OMA.S_mo_425145
open CategoryTheory Limits
open scoped Manifold ContDiff

/-- First half. -/
def H1 : Prop :=
  ∀ (d c : ℕ), d % 2 = 0 → 3 ≤ d → 3 ≤ c →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin (d + c))) M] [IsManifold (𝓡 (d + c)) ∞ M]
      (h : H d (TopCat.of M)), IsEmbeddedRepresentable d c M h →
      ∀ n : ℤ, IsEmbeddedRepresentable d c M (n • h)

/-- Second half. -/
def H2 : Prop :=
  ∀ (d c : ℕ), d % 2 ≠ 0 → 3 ≤ d → 3 ≤ c →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin (d + c))) M] [IsManifold (𝓡 (d + c)) ∞ M]
      (h : H d (TopCat.of M)), IsEmbeddedRepresentable d c M h →
      ∀ n : ℤ, IsEmbeddedRepresentable d c M (n • h)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_425145.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d c
  by_cases hc : d % 2 = 0
  · exact @h1 d c hc
  · exact @h2 d c hc

end OMA.R_mo_425145_R1
