import OMAReductions.R_mo_414063_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_mo_414063_R1_H2_R1_H1_R1

open scoped Bundle ContDiff Manifold
open Bundle Manifold Filter Set
open scoped ContDiff Topology ENNReal
open Bundle Manifold MeasureTheory
open scoped ContDiff ENNReal
open OMA.S_mo_414063 Filter Topology Set
open OMA.S_mo_414063 Set Filter Topology
open scoped Bundle ContDiff Manifold
open OMA.S_mo_414063 Filter Topology Set
open Set
open OMA.S_mo_414063 Set Filter Topology
open scoped Bundle ContDiff Manifold
open OMA.S_mo_414063 Set Filter Topology
open scoped Bundle ContDiff Manifold

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → ∀ (M : Type) [EMetricSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
      [Bundle.RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
        (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
      [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M]
      [CompactSpace M] [Nonempty M],
      2 ≤ n →
      (∀ x : M, Infinite (FundamentalGroup M x)) →
      {S : Set M | ∃ γ : ℝ → M, IsClosedGeodesic γ ∧ Set.range γ = S}.Infinite

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → ∀ (M : Type) [EMetricSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
      [Bundle.RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
      [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
        (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x)]
      [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M]
      [CompactSpace M] [Nonempty M],
      2 ≤ n →
      (∀ x : M, Infinite (FundamentalGroup M x)) →
      {S : Set M | ∃ γ : ℝ → M, IsClosedGeodesic γ ∧ Set.range γ = S}.Infinite

theorem main : H1 → H2 → OMA.R_mo_414063_R1_H2_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_414063_R1_H2_R1_H1_R1
