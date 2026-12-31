import OMAStatements.S_mo_500633

-- Reduction mo-500633.R1 of Topological Isotopy Extension Theorem for Hypersurfaces
-- Credit: @adavidzh

namespace OMA.R_mo_500633_R1
open OMA.S_mo_500633
open Manifold
open scoped Manifold ContDiff

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ) (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N] [ConnectedSpace N] [ChartedSpace (Eucl n) N] [IsManifold (euclideanModel n) ∞ N] (collar : OpenPartialHomeomorph (N × ℝ) (Ambient n)), n % 2 = 0 → Set.univ ×ˢ Set.Icc (-1 : ℝ) 1 ⊆ collar.source →
    ∀ U : Set (Ambient n), BoundedSide (fun x : N => collar (x, 0)) U →
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ g : N → Ambient n, IsSmoothEmbedding (euclideanModel n) (euclideanModel (n + 1)) ∞ g →
        Set.range g ⊆ U →
        Set.range g ⊆ collar '' (Set.univ ×ˢ Set.Ioo (-ε) ε) →
        (∀ x : N, dist (collar (x, 0)) (g x) < ε) →
        ∀ V : Set (Ambient n), BoundedSide g V →
          Nonempty (↥(closure U \ V) ≃ₜ (N × unitInterval))

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ) (N : Type) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N] [ConnectedSpace N] [ChartedSpace (Eucl n) N] [IsManifold (euclideanModel n) ∞ N] (collar : OpenPartialHomeomorph (N × ℝ) (Ambient n)), n % 2 ≠ 0 → Set.univ ×ˢ Set.Icc (-1 : ℝ) 1 ⊆ collar.source →
    ∀ U : Set (Ambient n), BoundedSide (fun x : N => collar (x, 0)) U →
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ g : N → Ambient n, IsSmoothEmbedding (euclideanModel n) (euclideanModel (n + 1)) ∞ g →
        Set.range g ⊆ U →
        Set.range g ⊆ collar '' (Set.univ ×ˢ Set.Ioo (-ε) ε) →
        (∀ x : N, dist (collar (x, 0)) (g x) < ε) →
        ∀ V : Set (Ambient n), BoundedSide g V →
          Nonempty (↥(closure U \ V) ≃ₜ (N × unitInterval))

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_500633.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n N _inst2 _inst3 _inst4 _inst5 _inst6 _inst7 _inst8 collar
  by_cases hc : n % 2 = 0
  · exact @h1 n N _inst2 _inst3 _inst4 _inst5 _inst6 _inst7 _inst8 collar hc
  · exact @h2 n N _inst2 _inst3 _inst4 _inst5 _inst6 _inst7 _inst8 collar hc

end OMA.R_mo_500633_R1
