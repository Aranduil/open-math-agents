import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
-- Adapted to Lean 4.33.1 from GraphMinor 89c19b2f, M. Hajiaghayi & M. JafariRaviz, Apache-2.0.
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.Periodic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Ring.Parity
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.Convex.Strict
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Combinatorics.Graph.Lattice
import Mathlib.Combinatorics.Graph.Maps
import Mathlib.Combinatorics.Graph.Simple
import Mathlib.Combinatorics.Graph.Subgraph
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Data.Bool.Basic
import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Count
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Multiset.DershowitzManna
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Denumerable
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Function
import Mathlib.Data.Set.Insert
import Mathlib.Data.Set.Lattice
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.UnionLift
import Mathlib.Data.Sym.NatCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.FieldTheory.Finiteness
import Mathlib.Geometry.Euclidean.Sphere.SecondInter
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.GroupTheory.GroupAction.Period
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Countable
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation
import Mathlib.Logic.Small.Basic
import Mathlib.Order.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Minimal
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.OrderIsoNat
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.WellFoundedSet
import Mathlib.Order.WellQuasiOrder
import Mathlib.Order.WithBot
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Affine
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Bases
import Mathlib.Topology.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Complex
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Path
import Mathlib.Topology.Piecewise
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.ShrinkingLemma
import Mathlib.Topology.Subpath
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.OfCompactT2
import Mathlib.Topology.UnitInterval
section
namespace GraphMinor
variable {α β : Type}
structure Hypergraph (α β : Type) where
  vertexSet : Set α
  edgeSet : Set β
  Inc : β → α → Prop
  vertex_mem_of_inc : ∀ ⦃e : β⦄ ⦃v : α⦄, Inc e v → v ∈ vertexSet
  edge_mem_of_inc : ∀ ⦃e : β⦄ ⦃v : α⦄, Inc e v → e ∈ edgeSet
  vertexSet_finite : vertexSet.Finite
  edgeSet_finite : edgeSet.Finite
theorem Hypergraph.ext {G H : Hypergraph α β} (hv : G.vertexSet = H.vertexSet)
    (he : G.edgeSet = H.edgeSet) (hi : G.Inc = H.Inc) : G = H := by
  cases G; cases H; congr
namespace Hypergraph
def ends (G : Hypergraph α β) (e : β) : Set α := {v | G.Inc e v}
structure IsSubhypergraph (H G : Hypergraph α β) : Prop where
  vertexSet_subset : H.vertexSet ⊆ G.vertexSet
  edgeSet_subset : H.edgeSet ⊆ G.edgeSet
  ends_eq : ∀ e ∈ H.edgeSet, G.ends e = H.ends e
instance : PartialOrder (Hypergraph α β) where
  le H G := IsSubhypergraph H G
  le_refl G := ⟨subset_rfl, subset_rfl, fun _ _ ↦ rfl⟩
  le_trans G₁ G₂ G₃ h₁₂ h₂₃ :=
    ⟨h₁₂.vertexSet_subset.trans h₂₃.vertexSet_subset,
      h₁₂.edgeSet_subset.trans h₂₃.edgeSet_subset,
      fun e he ↦ (h₂₃.ends_eq e (h₁₂.edgeSet_subset he)).trans (h₁₂.ends_eq e he)⟩
  le_antisymm G H hGH hHG := by
    have hE : G.edgeSet = H.edgeSet := hGH.edgeSet_subset.antisymm hHG.edgeSet_subset
    refine Hypergraph.ext (hGH.vertexSet_subset.antisymm hHG.vertexSet_subset) hE ?_
    funext e v
    apply propext
    by_cases he : e ∈ G.edgeSet
    · have h := congrArg (v ∈ ·) (hGH.ends_eq e he)
      exact h.to_iff.symm
    · constructor
      · intro h
        exact absurd (G.edge_mem_of_inc h) he
      · intro h
        exact absurd (hE ▸ H.edge_mem_of_inc h) he
instance : Union (Hypergraph α β) where
  union G₁ G₂ :=
    { vertexSet := G₁.vertexSet ∪ G₂.vertexSet
      edgeSet := G₁.edgeSet ∪ G₂.edgeSet
      Inc := fun e v ↦ G₁.Inc e v ∨ G₂.Inc e v
      vertex_mem_of_inc := fun _ _ h ↦
        h.elim (fun h ↦ Or.inl (G₁.vertex_mem_of_inc h)) (fun h ↦ Or.inr (G₂.vertex_mem_of_inc h))
      edge_mem_of_inc := fun _ _ h ↦
        h.elim (fun h ↦ Or.inl (G₁.edge_mem_of_inc h)) (fun h ↦ Or.inr (G₂.edge_mem_of_inc h))
      vertexSet_finite := G₁.vertexSet_finite.union G₂.vertexSet_finite
      edgeSet_finite := G₁.edgeSet_finite.union G₂.edgeSet_finite }
instance : Inter (Hypergraph α β) where
  inter G₁ G₂ :=
    { vertexSet := G₁.vertexSet ∩ G₂.vertexSet
      edgeSet := G₁.edgeSet ∩ G₂.edgeSet
      Inc := fun e v ↦ G₁.Inc e v ∧ G₂.Inc e v
      vertex_mem_of_inc := fun _ _ h ↦ ⟨G₁.vertex_mem_of_inc h.1, G₂.vertex_mem_of_inc h.2⟩
      edge_mem_of_inc := fun _ _ h ↦ ⟨G₁.edge_mem_of_inc h.1, G₂.edge_mem_of_inc h.2⟩
      vertexSet_finite := G₁.vertexSet_finite.subset Set.inter_subset_left
      edgeSet_finite := G₁.edgeSet_finite.subset Set.inter_subset_left }
structure IsSeparation (G G₁ G₂ : Hypergraph α β) : Prop where
  left_le : G₁ ≤ G
  right_le : G₂ ≤ G
  union_eq : G₁ ∪ G₂ = G
  edgeSet_inter_eq : (G₁ ∩ G₂).edgeSet = ∅
noncomputable def separationOrder (G₁ G₂ : Hypergraph α β) : ℕ := (G₁ ∩ G₂).vertexSet.ncard
end Hypergraph
end GraphMinor
end
section
namespace GraphMinor
namespace GM10
open SimpleGraph Hypergraph
variable {α β ι ι' : Type}
def TangleAxiom1 (G : Hypergraph α β) (θ : ℕ)
    (𝒯 : Set (Hypergraph α β × Hypergraph α β)) : Prop :=
  ∀ ⦃A B : Hypergraph α β⦄, G.IsSeparation A B → separationOrder A B < θ →
    (A, B) ∈ 𝒯 ∨ (B, A) ∈ 𝒯
def TangleAxiom2 (G : Hypergraph α β) (𝒯 : Set (Hypergraph α β × Hypergraph α β)) : Prop :=
  ∀ ⦃A₁ B₁ A₂ B₂ A₃ B₃ : Hypergraph α β⦄,
    (A₁, B₁) ∈ 𝒯 → (A₂, B₂) ∈ 𝒯 → (A₃, B₃) ∈ 𝒯 → A₁ ∪ A₂ ∪ A₃ ≠ G
def TangleAxiom3 (G : Hypergraph α β) (𝒯 : Set (Hypergraph α β × Hypergraph α β)) : Prop :=
  ∀ ⦃A B : Hypergraph α β⦄, (A, B) ∈ 𝒯 → A.vertexSet ≠ G.vertexSet
structure IsTangle (G : Hypergraph α β) (θ : ℕ)
    (𝒯 : Set (Hypergraph α β × Hypergraph α β)) : Prop where
  one_le : 1 ≤ θ
  isSeparation : ∀ ⦃A B : Hypergraph α β⦄, (A, B) ∈ 𝒯 → G.IsSeparation A B
  order_lt : ∀ ⦃A B : Hypergraph α β⦄, (A, B) ∈ 𝒯 → separationOrder A B < θ
  axiom1 : TangleAxiom1 G θ 𝒯
  axiom2 : TangleAxiom2 G 𝒯
  axiom3 : TangleAxiom3 G 𝒯
end GM10
end GraphMinor
end
section
namespace GraphMinor.GM10
open Graph SimpleGraph Hypergraph
variable {α β α' ι : Type}
def Distinguishes (𝒯₁ 𝒯₂ : Set (Hypergraph α β × Hypergraph α β))
    (A B : Hypergraph α β) : Prop :=
  (A, B) ∈ 𝒯₁ ∧ (B, A) ∈ 𝒯₂
def IsDistinction {Λ : Type} [LE Λ]
    (lam : Hypergraph α β × Hypergraph α β → Λ)
    (𝒯₁ 𝒯₂ : Set (Hypergraph α β × Hypergraph α β)) (A B : Hypergraph α β) : Prop :=
  Distinguishes 𝒯₁ 𝒯₂ A B ∧
    ∀ ⦃A' B' : Hypergraph α β⦄, Distinguishes 𝒯₁ 𝒯₂ A' B' → lam (A, B) ≤ lam (A', B')
end GraphMinor.GM10
end
section
namespace GraphMinor.Surface
open Set Topology unitInterval Graph

abbrev EuclideanPlane : Type := EuclideanSpace ℝ (Fin 2)
def ClosedUnitDisc : Set EuclideanPlane :=
  Metric.closedBall 0 1
def OpenUnitDisc : Set EuclideanPlane :=
  Metric.ball 0 1
def UnitCircle : Set EuclideanPlane :=
  Metric.sphere 0 1
def componentsIn {S : Type} [TopologicalSpace S] (F : Set S) : Set (Set S) :=
  (connectedComponentIn F) '' F
def arcComponentsIn {S : Type} [TopologicalSpace S] (F : Set S) : Set (Set S) :=
  {C : Set S | C.Nonempty ∧ C ⊆ F ∧ IsPathConnected C ∧
    ∀ D : Set S, D ⊆ F → IsPathConnected D → C ⊆ D → D = C}
def IsInteriorPoint {S : Type} [TopologicalSpace S] (x : S) : Prop :=
  ∃ U : Set S, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ OpenUnitDisc)
def IsManifoldPoint {S : Type} [TopologicalSpace S] (x : S) : Prop :=
  ∃ (U : Set S) (V : Set (EuclideanHalfSpace 2)),
    IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ Nonempty (U ≃ₜ V)
def bd (S : Type) [TopologicalSpace S] : Set S :=
  {x : S | ¬ IsInteriorPoint x}
def IsSurface (S : Type) [TopologicalSpace S] : Prop :=
  CompactSpace S ∧ T2Space S ∧ ∀ x : S, IsManifoldPoint x
def IsClosedSurface (S : Type) [TopologicalSpace S] : Prop :=
  CompactSpace S ∧ T2Space S ∧ ∀ x : S, IsInteriorPoint x
def IsCuff {S : Type} [TopologicalSpace S] (C : Set S) : Prop :=
  C ∈ componentsIn (bd S)
def cuffs (S : Type) [TopologicalSpace S] : Set (Set S) :=
  componentsIn (bd S)
def subBd {S : Type} [TopologicalSpace S] (Δ : Set S) : Set S :=
  closure Δ ∩ closure (Set.univ \ Δ)
def tilde {S : Type} [TopologicalSpace S] (X : Set S) : Set S :=
  closure X \ X
def IsClosedDisc {S : Type} [TopologicalSpace S] (Δ : Set S) : Prop :=
  Nonempty (ClosedUnitDisc ≃ₜ Δ)
def discBd {S : Type} [TopologicalSpace S] (Δ : Set S) : Set S :=
  Subtype.val '' (bd Δ)
def IsOpenDisc {S : Type} [TopologicalSpace S] (Λ : Set S) : Prop :=
  IsOpen Λ ∧ Nonempty (OpenUnitDisc ≃ₜ Λ)
def IsLine {S : Type} [TopologicalSpace S] (L : Set S) : Prop :=
  Nonempty (unitInterval ≃ₜ L)
def IsLineWithEnds {S : Type} [TopologicalSpace S] (L : Set S) (u v : S) : Prop :=
  ∃ f : unitInterval ≃ₜ L, (f 0).1 = u ∧ (f 1).1 = v
def lineEnds {S : Type} [TopologicalSpace S] (L : Set S) : Set S :=
  {u : S | ∃ v : S, IsLineWithEnds L u v}
def IsOArc {S : Type} [TopologicalSpace S] (F : Set S) : Prop :=
  Nonempty (Circle ≃ₜ F)
def ClosedCurvesHomotopicIn {S : Type} [TopologicalSpace S] (Z : Set S)
    (φ₀ φ₁ : C(Circle, S)) : Prop :=
  ∃ ψ : C(Circle × unitInterval, S),
    (∀ p, ψ p ∈ Z) ∧
    (∀ x, ψ (x, 0) = φ₀ x) ∧
    (∀ x, ψ (x, 1) = φ₁ x)
def ClosedCurveIsNullHomotopicIn {S : Type} [TopologicalSpace S] (Z : Set S)
    (φ : C(Circle, S)) : Prop :=
  ∃ c : S, c ∈ Z ∧ ClosedCurvesHomotopicIn Z φ (ContinuousMap.const Circle c)
def IsNullHomotopicOArcIn {S : Type} [TopologicalSpace S] (Z : Set S) (F : Set S) : Prop :=
  ∃ φ : Circle ≃ₜ F,
    ClosedCurveIsNullHomotopicIn Z ⟨fun x => (φ x).1, continuous_subtype_val.comp φ.continuous⟩
def IsNullHomotopicOArc {S : Type} [TopologicalSpace S] (F : Set S) : Prop :=
  IsNullHomotopicOArcIn Set.univ F
structure Drawing (S : Type) [TopologicalSpace S] where
  U : Set S
  V : Set S
  V_subset_U : V ⊆ U
  isClosed_U : IsClosed U
  finite_V : V.Finite
  finite_edges : (arcComponentsIn (U \ V)).Finite
  edge_cond : ∀ e ∈ arcComponentsIn (U \ V),
    (∃ u v : S, u ≠ v ∧ closure e ∩ V = {u, v} ∧ IsLineWithEnds (closure e) u v) ∨
    (∃ u : S, closure e ∩ V = {u} ∧ IsOArc (closure e))
namespace Drawing
variable {S : Type} [TopologicalSpace S]
def E (Γ : Drawing S) : Set (Set S) :=
  arcComponentsIn (Γ.U \ Γ.V)
def R (Γ : Drawing S) : Set (Set S) :=
  componentsIn (Set.univ \ Γ.U)
def IsSubdrawing (Γ' Γ : Drawing S) : Prop :=
  Γ'.V ⊆ Γ.V ∧ Γ'.E ⊆ Γ.E
def toGraph (Γ : Drawing S) : Graph S (Set S) where
  vertexSet := Γ.V
  edgeSet := Γ.E
  IsLink e x y := e ∈ Γ.E ∧ x ∈ Γ.V ∧ y ∈ Γ.V ∧ closure e ∩ Γ.V = {x, y}
  isLink_symm _ _ := ⟨fun _ _ h => ⟨h.1, h.2.2.1, h.2.1, by rw [Set.pair_comm, h.2.2.2]⟩⟩
  eq_or_eq_of_isLink_of_isLink {e x y v w} h1 h2 := by
    have hpair : ({x, y} : Set S) = {v, w} := h1.2.2.2.symm.trans h2.2.2.2
    have hx := Set.mem_insert x {y}
    rw [hpair] at hx
    exact Set.mem_insert_iff.mp hx
  edge_mem_iff_exists_isLink e := by
    constructor
    · intro he
      rcases Γ.edge_cond e he with ⟨u, v, _, hcap, _⟩ | ⟨u, hcap, _⟩
      · have hu : u ∈ Γ.V := by
          have : u ∈ closure e ∩ Γ.V := by rw [hcap]; exact Set.mem_insert u {v}
          exact this.2
        have hv : v ∈ Γ.V := by
          have : v ∈ closure e ∩ Γ.V := by rw [hcap]; exact Set.mem_insert_of_mem u rfl
          exact this.2
        exact ⟨u, v, he, hu, hv, hcap⟩
      · have hu : u ∈ Γ.V := by
          have : u ∈ closure e ∩ Γ.V := by rw [hcap]; exact Set.mem_singleton u
          exact this.2
        exact ⟨u, u, he, hu, hu, by rw [Set.pair_eq_singleton, hcap]⟩
    · rintro ⟨_, _, he, _, _, _⟩
      exact he
  left_mem_of_isLink _ _ _ h := h.2.1
end Drawing
structure Painting (S : Type) [TopologicalSpace S] where
  U : Set S
  V : Set S
  V_subset_U : V ⊆ U
  finite_V : V.Finite
  finite_edges : (arcComponentsIn (U \ V)).Finite
  edge_cond : ∀ e ∈ arcComponentsIn (U \ V),
    IsClosedDisc (closure e) ∧ closure e ∩ V ⊆ subBd (closure e)
namespace Painting
variable {S : Type} [TopologicalSpace S]
def R (Γ : Painting S) : Set (Set S) :=
  componentsIn (Set.univ \ Γ.U)
end Painting
inductive GraphWalk {α : Type} {β : Type} (G : Graph α β) : α → α → Type
  | nil {v : α} (hv : v ∈ V(G)) : GraphWalk G v v
  | cons {u v w : α} {e : β} (hlink : G.IsLink e u v) (rest : GraphWalk G v w) :
      GraphWalk G u w
namespace GraphWalk
variable {α : Type} {β : Type} {G : Graph α β}
def support {u v : α} : GraphWalk G u v → List α
  | .nil _ => [u]
  | .cons _ rest => u :: rest.support
def edges {u v : α} : GraphWalk G u v → List β
  | .nil _ => []
  | .cons (e := e) _ rest => e :: rest.edges
def length {u v : α} (W : GraphWalk G u v) : ℕ :=
  W.edges.length
def IsSimple {u v : α} (W : GraphWalk G u v) : Prop :=
  W.support.Nodup
def IsSimpleClosed {u : α} (W : GraphWalk G u u) : Prop :=
  W.support.tail.Nodup ∧ W.edges.Nodup
end GraphWalk
end GraphMinor.Surface
end
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface

variable {S : Type} [TopologicalSpace S]
noncomputable def cuffPoint {Θ : Set S} (f : Circle ≃ₜ Θ) (t : ℝ) : S :=
  (f (Circle.exp t)).1
def InOrderOn (Θ : Set S) (n₁ n₂ n₃ n₄ : S) : Prop :=
  ∃ (f : Circle ≃ₜ Θ) (t₁ t₂ t₃ t₄ : ℝ), t₁ ≤ t₂ ∧ t₂ ≤ t₃ ∧ t₃ ≤ t₄ ∧ t₄ ≤ t₁ + 2 * Real.pi ∧
    cuffPoint f t₁ = n₁ ∧ cuffPoint f t₂ = n₂ ∧ cuffPoint f t₃ = n₃ ∧ cuffPoint f t₄ = n₄
def ImmediatelyPrecedes {Θ : Set S} (f : Circle ≃ₜ Θ) (n : S) (A : Set S) : Prop :=
  ∃ t₀ t₁ : ℝ, t₀ < t₁ ∧ t₁ ≤ t₀ + 2 * Real.pi ∧ cuffPoint f t₀ = n ∧
    A = cuffPoint f '' Ioo t₀ t₁
structure Painting (S : Type) [TopologicalSpace S] where
  U : Set S
  V : Set S
  γ : Set S → List S
  isClosed_U : IsClosed U
  V_subset : V ⊆ U
  finite_V : V.Finite
  bd_subset : bd S ⊆ U
  finite_edges : (arcComponentsIn (U \ V)).Finite
  edge_shape : ∀ e ∈ arcComponentsIn (U \ V),
    ((tilde e).ncard = 2 ∧ (tilde e).Finite ∧ IsLine (closure e) ∧ lineEnds (closure e) = tilde e) ∨
      ((tilde e).ncard = 3 ∧ (tilde e).Finite ∧ IsClosedDisc (closure e) ∧
        tilde e ⊆ discBd (closure e))
  γ_nodup : ∀ e ∈ arcComponentsIn (U \ V), (γ e).Nodup
  γ_set : ∀ e ∈ arcComponentsIn (U \ V), {v | v ∈ γ e} = tilde e
  border_edge : ∀ e ∈ arcComponentsIn (U \ V), (e ∩ bd S).Nonempty →
    (tilde e).ncard = 2 ∧ e ⊆ bd S
namespace Painting
def E (Γ : Painting S) : Set (Set S) := arcComponentsIn (Γ.U \ Γ.V)
def IsBorder (e : Set S) : Prop := (e ∩ bd S).Nonempty
def skAdj (Γ : Painting S) : SimpleGraph S where
  Adj x y := x ≠ y ∧ x ∈ Γ.V ∧ y ∈ Γ.V ∧ ∃ e ∈ Γ.E, x ∈ tilde e ∧ y ∈ tilde e
  symm := ⟨fun _ _ ⟨h, hx, hy, e, he, hxe, hye⟩ ↦ ⟨h.symm, hy, hx, e, he, hye, hxe⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
def IsInternallyThreeConnected (Γ : Painting S) : Prop :=
  Γ.E.Nonempty ∧ ∀ F : Set S, IsOArc F → F ∩ Γ.U ⊆ Γ.V → (F ∩ bd S).Finite →
    (F ∩ Γ.V).ncard + (F ∩ bd S).ncard ≤ 2 →
    ∃ Δ : Set S, IsClosedDisc Δ ∧ discBd Δ = F ∧ Δ ∩ Γ.V ⊆ F
end Painting
structure IsInflation (Γ Γ' : Painting S) (σv : S → Set S) (σe : Set S → Set S) : Prop where
  edge_mem : ∀ e ∈ Γ.E, σe e ∈ Γ'.E
  edge_size : ∀ e ∈ Γ.E, (tilde (σe e)).ncard = (tilde e).ncard
  edge_injOn : InjOn σe Γ.E
  vertex_nonempty : ∀ v ∈ Γ.V, (σv v).Nonempty
  vertex_subset : ∀ v ∈ Γ.V, σv v ⊆ Γ'.V
  vertex_connected : ∀ v ∈ Γ.V, (Γ'.skAdj.induce (σv v)).Preconnected
  vertex_disjoint : ∀ v₁ ∈ Γ.V, ∀ v₂ ∈ Γ.V, v₁ ≠ v₂ → Disjoint (σv v₁) (σv v₂)
  ends : ∀ e ∈ Γ.E, ∀ (i : ℕ) (hi : i < (Γ.γ e).length) (hi' : i < (Γ'.γ (σe e)).length),
    (Γ'.γ (σe e))[i] ∈ σv (Γ.γ e)[i]
structure IsLinearInflation (Γ Γ' : Painting S) (σv : S → Set S) (σe : Set S → Set S) : Prop
    extends IsInflation Γ Γ' σv σe where
  borders_iff : ∀ e ∈ Γ.E, ∀ Θ ∈ cuffs S, (e ∩ Θ).Nonempty ↔ (σe e ∩ Θ).Nonempty
  border_edge : ∀ e' ∈ Γ'.E, Painting.IsBorder e' → e' ∉ σe '' Γ.E →
    ∃ v ∈ Γ.V, tilde e' ⊆ σv v
  orientation : ∀ e ∈ Γ.E, ∀ Θ ∈ cuffs S, (e ∩ Θ).Nonempty → ∀ f : Circle ≃ₜ Θ,
    ∀ n n', (Γ.γ e).head? = some n → (Γ'.γ (σe e)).head? = some n' →
      ImmediatelyPrecedes f n e → ImmediatelyPrecedes f n' (σe e)
end GraphMinor.GM19
end
section
namespace GraphMinor.Surface
open Set Topology

def IsSphere (S : Type) [TopologicalSpace S] : Prop :=
  Nonempty (S ≃ₜ OnePoint EuclideanPlane)
def DiscBoundaryStatement : Prop :=
  ∀ {S : Type} [TopologicalSpace S] (Δ : Set S) (φ : ClosedUnitDisc ≃ₜ Δ),
    discBd Δ = (fun x => (φ x).1) '' {x | x.1 ∈ UnitCircle}
def CuffStatement : Prop :=
  ∀ (S : Type) [TopologicalSpace S], IsSurface S →
    IsClosed (bd S) ∧ (cuffs S).Finite ∧ ∀ C ∈ cuffs S, IsOArc C
def IsJordanSplit {S : Type} [TopologicalSpace S] (F A B : Set S) : Prop :=
  A ≠ B ∧ componentsIn (univ \ F) = {A, B} ∧ frontier A = F ∧ frontier B = F
def IsInsideDisc {S : Type} [TopologicalSpace S] (D F Δ : Set S) : Prop :=
  Δ ⊆ D ∧ IsClosedDisc Δ ∧ discBd Δ = F ∧
    Δ \ F ∈ componentsIn (D \ F) ∧ Disjoint (Δ \ F) (discBd D) ∧
    ∀ C ∈ componentsIn (D \ F), Disjoint C (discBd D) → C = Δ \ F
def DiscOArcStatement : Prop :=
  ∀ {S : Type} [TopologicalSpace S] (D F : Set S), IsClosedDisc D → F ⊆ D → IsOArc F →
    ∃ Δ : Set S, IsInsideDisc D F Δ ∧
      ∀ Δ' : Set S, Δ' ⊆ D → IsClosedDisc Δ' → discBd Δ' = F → Δ' = Δ
def DiscIArcStatement : Prop :=
  ∀ {S : Type} [TopologicalSpace S] (D F : Set S) (s t : S), IsClosedDisc D → F ⊆ D →
    s ≠ t → IsLineWithEnds F s t → F ∩ discBd D = {s, t} →
    ∃ A₁ A₂ Δ₁ Δ₂ : Set S, A₁ ≠ A₂ ∧ componentsIn (discBd D \ {s, t}) = {A₁, A₂} ∧
      IsClosedDisc Δ₁ ∧ IsClosedDisc Δ₂ ∧ Δ₁ ∪ Δ₂ = D ∧ Δ₁ ∩ Δ₂ = F ∧
      discBd Δ₁ = A₁ ∪ F ∧ discBd Δ₂ = A₂ ∪ F ∧
      componentsIn (D \ F) = {Δ₁ \ F, Δ₂ \ F}
def DiscUnionStatement : Prop :=
  ∀ {S : Type} [TopologicalSpace S] [T2Space S] (Δ₁ Δ₂ L : Set S) (s t : S),
    IsClosedDisc Δ₁ → IsClosedDisc Δ₂ → IsLineWithEnds L s t → Δ₁ ∩ Δ₂ = L →
    L ⊆ discBd Δ₁ → L ⊆ discBd Δ₂ →
    IsClosedDisc (Δ₁ ∪ Δ₂) ∧ discBd (Δ₁ ∪ Δ₂) = (discBd Δ₁ ∪ discBd Δ₂) \ (L \ {s, t})
noncomputable def modelCentre (i : ℕ) : EuclideanPlane :=
  !₂[3 * (i : ℝ), 0]
noncomputable def modelMirror (u : EuclideanPlane) : EuclideanPlane :=
  !₂[u 0, -u 1]
def modelBase (n : ℕ) : Set (OnePoint EuclideanPlane) :=
  {p | ∀ i < n, ∀ x : EuclideanPlane, p = x → 1 ≤ dist x (modelCentre i)}
inductive ModelGlue (a b n : ℕ) : modelBase n → modelBase n → Prop
  | handle (i : ℕ) (hi : i < a) (u : EuclideanPlane) (hu : ‖u‖ = 1) (p q : modelBase n)
      (hp : p.1 = ((modelCentre (2 * i) + u : EuclideanPlane) : OnePoint EuclideanPlane))
      (hq : q.1 = ((modelCentre (2 * i + 1) + modelMirror u : EuclideanPlane) :
        OnePoint EuclideanPlane)) : ModelGlue a b n p q
  | crosscap (i : ℕ) (hi : i < b) (u : EuclideanPlane) (hu : ‖u‖ = 1) (p q : modelBase n)
      (hp : p.1 = ((modelCentre (2 * a + i) + u : EuclideanPlane) : OnePoint EuclideanPlane))
      (hq : q.1 = ((modelCentre (2 * a + i) - u : EuclideanPlane) : OnePoint EuclideanPlane)) :
      ModelGlue a b n p q
def SurfaceModel (a b c : ℕ) : Type :=
  Quot (ModelGlue a b (2 * a + b + c))
noncomputable instance (a b c : ℕ) : TopologicalSpace (SurfaceModel a b c) :=
  inferInstanceAs (TopologicalSpace (Quot (ModelGlue a b (2 * a + b + c))))
def ClassificationStatement : Prop :=
  ∀ (S : Type) [TopologicalSpace S], IsSurface S → ConnectedSpace S →
    ∃ a b c : ℕ, Nonempty (S ≃ₜ SurfaceModel a b c)
def ModelCriterionStatement : Prop :=
  (∀ a b c : ℕ, IsSurface (SurfaceModel a b c) ∧ ConnectedSpace (SurfaceModel a b c)) ∧
  ∀ a b c a' b' c' : ℕ, Nonempty (SurfaceModel a b c ≃ₜ SurfaceModel a' b' c') ↔
    c = c' ∧ 2 * a + b = 2 * a' + b' ∧ (b = 0 ↔ b' = 0)
def IsSimplerThan (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] : Prop :=
  ∃ a b c a' b' c' : ℕ, Nonempty (X ≃ₜ SurfaceModel a b c) ∧ Nonempty (Y ≃ₜ SurfaceModel a' b' c') ∧
    a ≤ a' ∧ b ≤ b' ∧ 4 * a + 2 * b + c < 4 * a' + 2 * b' + c'
def SimplerWellFoundedStatement : Prop :=
  WellFounded fun X Y : (Σ X : Type, TopologicalSpace X) =>
    @IsSimplerThan X.1 Y.1 X.2 Y.2
def PasteDiscStatement : Prop :=
  ∀ (S : Type) [TopologicalSpace S] (C : Set S), IsSurface S → IsCuff C →
    ∃ (S' : Type) (_ : TopologicalSpace S') (ι : S → S') (Δ : Set S'),
      IsSurface S' ∧ IsClosedEmbedding ι ∧ IsClosedDisc Δ ∧ range ι ∪ Δ = univ ∧
      range ι ∩ Δ = ι '' C ∧ discBd Δ = ι '' C ∧ bd S' = ι '' (bd S \ C)
def EpsteinStatement : Prop :=
  ∀ (S : Type) [TopologicalSpace S] (Z F : Set S), IsSurface S → ConnectedSpace S →
    IsOArc F → F ⊆ Z → Disjoint F (bd S) →
    (IsNullHomotopicOArcIn Z F → ∃ Δ : Set S, Δ ⊆ Z ∧ IsClosedDisc Δ ∧ discBd Δ = F) ∧
    ((∃ Δ : Set S, Δ ⊆ Z ∧ IsClosedDisc Δ ∧ F ⊆ Δ) → IsNullHomotopicOArcIn Z F) ∧
    (∀ Δ₁ Δ₂ : Set S, IsClosedDisc Δ₁ → IsClosedDisc Δ₂ → discBd Δ₁ = F → discBd Δ₂ = F →
      ¬ IsSphere S → Δ₁ = Δ₂)
def OpenDiscStatement : Prop :=
  ∀ (S : Type) [TopologicalSpace S] (Y : Set S), IsClosedSurface S → ConnectedSpace S →
    IsConnected Y → IsOpen Y →
    (∀ F : Set S, F ⊆ Y → IsOArc F → ∃ Δ : Set S, Δ ⊆ Y ∧ IsClosedDisc Δ ∧ discBd Δ = F) →
    (IsSphere S ∧ Y = univ) ∨ IsOpenDisc Y
def PreservesCircleOrientation (h : Circle ≃ₜ Circle) : Prop :=
  ∃ l : ℝ → ℝ, Continuous l ∧ StrictMono l ∧ ∀ t : ℝ, h (Circle.exp t) = Circle.exp (l t)
def MoveCuffStatement : Prop :=
  ∀ (S : Type) [TopologicalSpace S] (C U : Set S) (φ : Circle ≃ₜ C) (h : Circle ≃ₜ Circle),
    IsSurface S → IsCuff C → IsOpen U → C ⊆ U → PreservesCircleOrientation h →
    ∃ α : S ≃ₜ S, (∀ x : Circle, α (φ x).1 = (φ (h x)).1) ∧ ∀ x ∉ U, α x = x
def HasNullSignature {S : Type} [TopologicalSpace S] (α : S ≃ₜ S) : Prop :=
  ∀ (C : Set S) (φ : Circle ≃ₜ C), C ∈ cuffs S →
    ∃ h : Circle ≃ₜ Circle, PreservesCircleOrientation h ∧ ∀ x, α (φ x).1 = (φ (h x)).1
def IsArcMap {X : Type} [TopologicalSpace X] (e : unitInterval → X) : Prop :=
  Continuous e ∧ Function.Injective e
def discInt {S : Type} [TopologicalSpace S] (D : Set S) : Set S := D \ discBd D
def inner (F : Set ℂ) : Set ℂ := {z | z ∉ F ∧ Bornology.IsBounded (connectedComponentIn Fᶜ z)}
def closedInner (F : Set ℂ) : Set ℂ := inner F ∪ F
def BdMatch (F F' : Set ℂ) (h k : ℂ → ℂ) : Prop :=
  MapsTo h F F' ∧ MapsTo k F' F ∧ LeftInvOn k h F ∧ RightInvOn k h F' ∧
    ContinuousOn h F ∧ ContinuousOn k F'
end GraphMinor.Surface
end

section
open GraphMinor.Surface Metric Set Topology
class SurfaceFacts : Prop where
  classification : ClassificationStatement
  modelCriterion : ModelCriterionStatement
  open_disc : OpenDiscStatement
  exists_disc_collar : ∀ {S : Type} [TopologicalSpace S] [T2Space S] {Δ Δ' : Set S} (hΔ : IsClosedDisc Δ) (hΔ' : IsClosedDisc Δ')
      (hin : Δ ⊆ Δ' \ discBd Δ') (p : Circle ≃ₜ discBd Δ),
      ∃ (c : ℂ → S) (c' : S → ℂ), ContinuousOn c (closedBall 0 2) ∧ ContinuousOn c' Δ' ∧
        MapsTo c (closedBall 0 2) Δ' ∧ MapsTo c' Δ' (closedBall 0 2) ∧
        LeftInvOn c' c (closedBall 0 2) ∧ RightInvOn c' c Δ' ∧ c '' closedBall 0 1 = Δ ∧
        c '' sphere 0 2 = discBd Δ' ∧ ∀ w : Circle, c w = (p w).1
  exists_disc_around : ∀ {S : Type} [TopologicalSpace S] [T2Space S] (hman : ∀ x : S, IsManifoldPoint x) {Δ W : Set S}
      (hΔ : IsClosedDisc Δ) (hint : ∀ x ∈ discBd Δ, IsInteriorPoint x) (hW : IsOpen W)
      (hsub : discBd Δ ⊆ W),
      ∃ Δ', IsClosedDisc Δ' ∧ Δ ⊆ Δ' \ discBd Δ' ∧ Δ' ⊆ Δ ∪ W
  exists_bdMatch_closedInner : ∀ {F F' : Set ℂ} (hF : Nonempty (Circle ≃ₜ F))
      (hF' : Nonempty (Circle ≃ₜ F')) {h₀ k₀ : ℂ → ℂ} (m : BdMatch F F' h₀ k₀),
      ∃ ψ χ : ℂ → ℂ, BdMatch (closedInner F) (closedInner F') ψ χ ∧ EqOn ψ h₀ F
  cuff_statement : CuffStatement
  paste_disc : PasteDiscStatement
  jordan_complex : ∀ {F : Set ℂ} (φ : Circle ≃ₜ F),
      ∃ A B, IsJordanSplit F A B ∧ Bornology.IsBounded A ∧ ¬ Bornology.IsBounded B
  exists_arc_of_path : ∀ {X : Type} [TopologicalSpace X] [T2Space X] {γ : unitInterval → X} (hγ : Continuous γ) (h01 : γ 0 ≠ γ 1),
      ∃ e : unitInterval → X, Continuous e ∧ Function.Injective e ∧ e 0 = γ 0 ∧ e 1 = γ 1 ∧
        range e ⊆ range γ
  disc_iArc : DiscIArcStatement

set_option maxHeartbeats 2500000 in
theorem readSurface (h : OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.surfaceFacts.choose) : SurfaceFacts := by
  have he := OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.surfaceFacts.choose_spec.mp h ModelGlue (by
    intro a b n x y
    constructor
    · intro q
      cases q with
      | handle i hi u hu x y hx hy => exact Or.inl ⟨i,hi,u,hu,hx,hy⟩
      | crosscap i hi u hu x y hx hy => exact Or.inr ⟨i,hi,u,hu,hx,hy⟩
    · rintro (⟨i,hi,u,hu,hx,hy⟩|⟨i,hi,u,hu,hx,hy⟩)
      · exact .handle i hi u hu x y hx hy
      · exact .crosscap i hi u hu x y hx hy)
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11,f12,f13,f14,f15,f16,f17,f18,f19,f20,f21⟩ := he
  exact ⟨f0,f4,f7,f11,f12,f13,f14,f15,f16,f17,f20⟩
class ArcFacts : Prop where
  disc_union : DiscUnionStatement

set_option maxHeartbeats 1600000 in
theorem readArcs (h : OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.arcSystems.choose) : ArcFacts := by
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9⟩ := OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.arcSystems.choose_spec.mp h
  exact ⟨f0⟩
class BoundaryInput : Prop where
  epstein : GraphMinor.Surface.EpsteinStatement
end
section
variable [sf : SurfaceFacts] [ep : BoundaryInput] [arc : ArcFacts]
include sf ep arc
open SurfaceFacts BoundaryInput ArcFacts
section
namespace GraphMinor.GM20
open Set Topology GraphMinor.Surface GraphMinor.GM10
open Hypergraph

def GM19Theorem21Statement : Prop :=
  ∀ (S : Type) [TopologicalSpace S] {Ω : Type} [Preorder Ω], IsSurface S → ConnectedSpace S →
    WellQuasiOrderedLE Ω → ∀ (Γ : ℕ → GM19.Painting S) (φ : ℕ → Set S → Ω),
    (∀ i, (Γ i).IsInternallyThreeConnected) →
    ∃ i j, i < j ∧ ∃ (σv : S → Set S) (σe : Set S → Set S),
      GM19.IsLinearInflation (Γ i) (Γ j) σv σe ∧ ∀ e ∈ (Γ i).E, φ i e ≤ φ j (σe e)
end GraphMinor.GM20
end
section
namespace GraphMinor.GM20
open Set Topology GraphMinor.Surface
variable {S : Type} [TopologicalSpace S]
theorem mem_arcComponentsIn_pathComponentIn {F : Set S} {x : S} (hx : x ∈ F) :
    pathComponentIn F x ∈ arcComponentsIn F :=
  ⟨⟨x, mem_pathComponentIn_self hx⟩, pathComponentIn_subset, isPathConnected_pathComponentIn hx,
    fun _ hDF hD hsub ↦ subset_antisymm
      (hD.subset_pathComponentIn (hsub (mem_pathComponentIn_self hx)) hDF) hsub⟩
end GraphMinor.GM20
end
section
namespace GraphMinor.Surface
open Set Topology Complex

def HasLogOn {T : Type} [TopologicalSpace T] (X : Set T) (f : T → ℂ) : Prop :=
  ∃ g : T → ℂ, ContinuousOn g X ∧ ∀ x ∈ X, f x = exp (g x)
section Basic
variable {T : Type} [TopologicalSpace T] {X Y : Set T} {f f₁ f₂ : T → ℂ}
theorem HasLogOn.mono (h : HasLogOn Y f) (hX : X ⊆ Y) : HasLogOn X f := by
  obtain ⟨g, hg, hf⟩ := h
  exact ⟨g, hg.mono hX, fun x hx => hf x (hX hx)⟩
theorem HasLogOn.congr (h : HasLogOn X f₁) (hf : ∀ x ∈ X, f₂ x = f₁ x) : HasLogOn X f₂ := by
  obtain ⟨g, hg, hf'⟩ := h
  exact ⟨g, hg, fun x hx => (hf x hx).trans (hf' x hx)⟩
theorem HasLogOn.mul (h₁ : HasLogOn X f₁) (h₂ : HasLogOn X f₂) :
    HasLogOn X fun x => f₁ x * f₂ x := by
  obtain ⟨g₁, hg₁, hf₁⟩ := h₁
  obtain ⟨g₂, hg₂, hf₂⟩ := h₂
  exact ⟨fun x => g₁ x + g₂ x, hg₁.add hg₂, fun x hx => by
    simp only [hf₁ x hx, hf₂ x hx, exp_add]⟩
theorem HasLogOn.inv (h : HasLogOn X f) : HasLogOn X fun x => (f x)⁻¹ := by
  obtain ⟨g, hg, hf⟩ := h
  exact ⟨fun x => - g x, hg.neg, fun x hx => by
    simp only [hf x hx, exp_neg]⟩
theorem hasLogOn_const {c : ℂ} (hc : c ≠ 0) : HasLogOn X fun _ => c :=
  ⟨fun _ => log c, continuousOn_const, fun _ _ => (exp_log hc).symm⟩
theorem eq_of_exp_eq_one {g : T → ℂ} (hX : IsPreconnected X) (hg : ContinuousOn g X)
    (h : ∀ x ∈ X, exp (g x) = 1) {x y : T} (hx : x ∈ X) (hy : y ∈ X) : g x = g y := by
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hint : ∀ x ∈ X, ∃ n : ℤ, g x = n * (2 * Real.pi * I) := fun x hx =>
    Complex.exp_eq_one_iff.mp (h x hx)
  have hre : ContinuousOn (fun x => (g x / (2 * Real.pi * I)).re) X :=
    Complex.continuous_re.comp_continuousOn (hg.div_const _)
  have himg : (fun x => (g x / (2 * Real.pi * I)).re) '' X ⊆ range ((↑) : ℤ → ℝ) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := hint x hx
    refine ⟨n, ?_⟩
    show _ = (g x / (2 * Real.pi * I)).re
    rw [hn, mul_div_assoc, div_self hpi, mul_one]
    simp
  have htd : IsTotallyDisconnected (range ((↑) : ℤ → ℝ)) :=
    Int.isClosedEmbedding_coe_real.isEmbedding.isTotallyDisconnected_range.mpr inferInstance
  have hsub := htd _ himg (hX.image _ hre)
  have heq := hsub (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  obtain ⟨n, hn⟩ := hint x hx
  obtain ⟨k, hk⟩ := hint y hy
  have hdiv : ∀ n : ℤ, ((n : ℂ) * (2 * Real.pi * I) / (2 * Real.pi * I)).re = n := fun n => by
    rw [mul_div_assoc, div_self hpi, mul_one]
    simp
  have heq' : (g x / (2 * Real.pi * I)).re = (g y / (2 * Real.pi * I)).re := heq
  rw [hn, hk, hdiv, hdiv, Int.cast_inj] at heq'
  have heq := heq'
  rw [hn, hk, heq]
theorem hasLogOn_iff_subtype {K : Set T} {f : T → ℂ} :
    HasLogOn K f ↔ ∃ g : C(K, ℂ), ∀ x : K, f x = exp (g x) := by
  classical
  constructor
  · rintro ⟨g, hg, hf⟩
    exact ⟨⟨K.domRestrict g, continuousOn_iff_continuous_domRestrict.mp hg⟩, fun x => hf x x.2⟩
  · rintro ⟨g, hf⟩
    refine ⟨fun x => if h : x ∈ K then g ⟨x, h⟩ else 0, ?_, fun x hx => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      convert g.continuous using 1
      ext x
      simp [Set.domRestrict, x.2]
    · simp only [hx, dite_true]
      exact hf ⟨x, hx⟩
end Basic
section Homotopy
theorem exists_log_of_homotopy {A : Type} [TopologicalSpace A] (H : C(unitInterval × A, ℂ))
    (h0 : ∀ a, H (0, a) = 1) (hne : ∀ p, H p ≠ 0) :
    ∃ g : C(unitInterval × A, ℂ), (∀ p, exp (g p) = H p) ∧ ∀ a, g (0, a) = 0 := by
  let H' : C(unitInterval × A, {z : ℂ // z ≠ 0}) := ⟨fun p => ⟨H p, hne p⟩, by fun_prop⟩
  have hH0 : ∀ a, H' (0, a) = (fun z : ℂ => (⟨exp z, exp_ne_zero z⟩ : {z : ℂ // z ≠ 0}))
      ((ContinuousMap.const A (0 : ℂ)) a) := by
    intro a
    apply Subtype.ext
    simp [H', h0]
  let G := isCoveringMap_exp.liftHomotopy H' (ContinuousMap.const A (0 : ℂ)) hH0
  refine ⟨G, fun p => ?_, fun a => ?_⟩
  · have := congr_fun (isCoveringMap_exp.liftHomotopy_lifts H' (ContinuousMap.const A (0 : ℂ)) hH0) p
    exact congr_arg Subtype.val this
  · exact isCoveringMap_exp.liftHomotopy_zero H' (ContinuousMap.const A (0 : ℂ)) hH0 a
variable {T : Type} [TopologicalSpace T]
theorem hasLogOn_of_homotopy {K : Set T} (H : unitInterval → T → ℂ)
    (hc : ContinuousOn (fun p : unitInterval × T => H p.1 p.2) (univ ×ˢ K))
    (h0 : ∀ x ∈ K, H 0 x = 1) (hne : ∀ t, ∀ x ∈ K, H t x ≠ 0) :
    HasLogOn K (H 1) := by
  rw [hasLogOn_iff_subtype]
  let H' : C(unitInterval × K, ℂ) := ⟨fun p => H p.1 p.2.1, by
    have : Continuous (fun p : unitInterval × K => ((p.1, p.2.1) : unitInterval × T)) := by fun_prop
    exact hc.comp_continuous this fun p => ⟨mem_univ _, p.2.2⟩⟩
  obtain ⟨g, hg, -⟩ := exists_log_of_homotopy H' (fun a => h0 a a.2)
    (fun p => hne p.1 p.2 p.2.2)
  exact ⟨⟨fun x => g (1, x), by fun_prop⟩, fun x => (hg (1, x)).symm⟩
theorem hasLogOn_univ_of_ne_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} (hf : Continuous f) (hne : ∀ x, f x ≠ 0) : HasLogOn univ f := by
  have h := hasLogOn_of_homotopy (K := (univ : Set E))
    (fun t x => f ((t : ℝ) • x) / f 0)
    (by apply Continuous.continuousOn; fun_prop)
    (fun x _ => by simp [hne 0]) (fun t x _ => div_ne_zero (hne _) (hne 0))
  have h2 := h.mul (hasLogOn_const (hne 0))
  refine h2.congr fun x _ => ?_
  simp [hne 0]
theorem hasLogOn_image {T' : Type} [TopologicalSpace T'] [T2Space T'] {K : Set T} (hK : IsCompact K)
    {g : T → T'} (hg : ContinuousOn g K) (hinj : InjOn g K) {f : T' → ℂ}
    (h : HasLogOn K fun x => f (g x)) : HasLogOn (g '' K) f := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let e₀ : K ≃ g '' K := Equiv.Set.imageOfInjOn g K hinj
  have he₀ : Continuous e₀ :=
    (continuousOn_iff_continuous_domRestrict.mp hg).subtype_mk _
  let e : K ≃ₜ g '' K := he₀.homeoOfEquivCompactToT2
  obtain ⟨l, hl⟩ := hasLogOn_iff_subtype.mp h
  rw [hasLogOn_iff_subtype]
  refine ⟨⟨fun y => l (e.symm y), by fun_prop⟩, fun y => ?_⟩
  have h1 := hl (e.symm y)
  have h2 : g (e.symm y).1 = y.1 := congr_arg Subtype.val (e.apply_symm_apply y)
  rw [← h2]
  exact h1
end Homotopy
section Circle
theorem eq_zero_of_hasLogOn_sphere {a : ℂ} {R : ℝ} (hR : 0 < R) {m : ℤ}
    (h : HasLogOn (Metric.sphere a R) fun z => (z - a) ^ m) : m = 0 := by
  obtain ⟨g, hg, hf⟩ := h
  let c : ℝ → ℂ := fun t => a + R * exp (t * I)
  have hc : Continuous c := by fun_prop
  have hmem : ∀ t, c t ∈ Metric.sphere a R := fun t => by
    simp only [Metric.mem_sphere, dist_eq_norm, c, add_sub_cancel_left, norm_mul, norm_real,
      norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs, abs_of_pos hR]
  let k : ℝ → ℂ := fun t => g (c t) - m * (t * I) - m * log R
  have hk : Continuous k := by
    have : Continuous fun t => g (c t) := hg.comp_continuous hc hmem
    exact (this.sub (continuous_const.mul (continuous_ofReal.mul continuous_const))).sub
      continuous_const
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hexp : ∀ t ∈ (univ : Set ℝ), exp (k t) = 1 := by
    intro t _
    have h1 : (c t - a) ^ m = _ := hf (c t) (hmem t)
    have h2 : c t - a = R * exp (t * I) := by simp [c]
    rw [h2, mul_zpow] at h1
    have h3 : exp (m * (t * I)) = exp (t * I) ^ m := exp_int_mul _ _
    have h4 : exp (m * log R) = (R : ℂ) ^ m := by rw [exp_int_mul, exp_log hR']
    simp only [k]
    rw [exp_sub, exp_sub, ← h1, h3, h4]
    have h5 : exp (t * I) ≠ 0 := exp_ne_zero _
    have h6 : (R : ℂ) ^ m ≠ 0 := zpow_ne_zero _ hR'
    have h7 : exp (t * I) ^ m ≠ 0 := zpow_ne_zero _ h5
    field_simp
  have heq := eq_of_exp_eq_one isPreconnected_univ hk.continuousOn hexp
    (mem_univ (2 * Real.pi)) (mem_univ 0)
  have hc2 : c (2 * Real.pi) = c 0 := by
    simp only [c]
    push_cast
    rw [exp_two_pi_mul_I]
    simp
  simp only [k, hc2] at heq
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have : (m : ℂ) * (2 * Real.pi * I) = 0 := by
    push_cast at heq
    linear_combination -heq
  have hm : (m : ℂ) = 0 := (mul_eq_zero.mp this).resolve_right hpi
  exact_mod_cast hm
end Circle
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Complex Metric
theorem isOpen_component {K : Set ℂ} (hK : IsClosed K) (a : ℂ) :
    IsOpen (connectedComponentIn Kᶜ a) :=
  hK.isOpen_compl.connectedComponentIn
theorem frontier_component_subset {K : Set ℂ} (hK : IsClosed K) (a : ℂ) :
    frontier (connectedComponentIn Kᶜ a) ⊆ K := by
  intro x hx
  by_contra hxK
  have hU := isOpen_component hK a
  rw [hU.frontier_eq] at hx
  have hV := isOpen_component hK x
  have hxV : x ∈ connectedComponentIn Kᶜ x := mem_connectedComponentIn hxK
  obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.mp hx.1 _ hV hxV
  have h1 := connectedComponentIn_eq hyU
  have h2 := connectedComponentIn_eq hyV
  exact hx.2 (by rw [h1, ← h2]; exact hxV)
theorem closure_component_subset {K : Set ℂ} (hK : IsClosed K) (a : ℂ) :
    closure (connectedComponentIn Kᶜ a) ⊆ connectedComponentIn Kᶜ a ∪ K := by
  intro x hx
  by_cases h : x ∈ connectedComponentIn Kᶜ a
  · exact Or.inl h
  · refine Or.inr (frontier_component_subset hK a ⟨hx, fun hi => h ?_⟩)
    exact interior_subset hi
theorem hasLogOn_div_of_same_component {K : Set ℂ} (hK : IsClosed K) {a b : ℂ} (ha : a ∉ K)
    (hb : b ∈ connectedComponentIn Kᶜ a) :
    HasLogOn K fun z => (z - b) / (z - a) := by
  have hU := isOpen_component hK a
  have hconn : IsPathConnected (connectedComponentIn Kᶜ a) :=
    (hU.isConnected_iff_isPathConnected).mp (isConnected_connectedComponentIn_iff.mpr ha)
  obtain ⟨γ, hγ⟩ := hconn.joinedIn a (mem_connectedComponentIn ha) b hb
  have hγK : ∀ t, γ t ∉ K := fun t h => connectedComponentIn_subset _ _ (hγ t) h
  have hne : ∀ z ∈ K, z - a ≠ 0 := fun z hz h => ha (by rwa [sub_eq_zero.mp h] at hz)
  have h := hasLogOn_of_homotopy (K := K) (fun t z => (z - γ t) / (z - a))
    (by
      apply ContinuousOn.div
      · exact (continuous_snd.continuousOn).sub
          (γ.continuous.comp continuous_fst).continuousOn
      · exact (continuous_snd.continuousOn).sub continuousOn_const
      · rintro ⟨t, z⟩ ⟨-, hz⟩
        exact hne z hz)
    (fun z hz => by
      simp only [γ.source]
      exact div_self (hne z hz))
    (fun t z hz => div_ne_zero (fun h => hγK t (by rwa [sub_eq_zero.mp h] at hz)) (hne z hz))
  simpa using h
theorem eq_zero_of_hasLogOn_frontier {U : Set ℂ} {a : ℂ} {m : ℤ} {h : ℂ → ℂ}
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (ha : a ∈ U)
    (hh : ContinuousOn h (closure U)) (hne : ∀ z ∈ closure U, h z ≠ 0)
    (hlog : HasLogOn (frontier U) fun z => (z - a) ^ m / h z) : m = 0 := by
  classical
  obtain ⟨g₀, hg₀⟩ := hasLogOn_iff_subtype.mp hlog
  obtain ⟨G, hG⟩ := g₀.exists_restrict_eq isClosed_frontier
  have hGeq : ∀ z (hz : z ∈ frontier U), G z = g₀ ⟨z, hz⟩ := fun z hz => by
    rw [← hG]; rfl
  let F : ℂ → ℂ := fun z => if z ∈ U then h z * exp (G z) else (z - a) ^ m
  have haU : ∀ z ∈ closure Uᶜ, z - a ≠ 0 := by
    intro z hz hza
    rw [closure_compl] at hz
    apply hz
    rw [hU.interior_eq, sub_eq_zero.mp hza]
    exact ha
  have hF : Continuous F := by
    refine continuous_if ?_ ?_ ?_
    · intro z hz
      have hz' : z ∈ frontier U := hz
      have h1 := hg₀ ⟨z, hz'⟩
      have h2 : z ∈ closure U := hz'.1
      rw [hGeq z hz']
      show _ = (z - a) ^ m
      have h3 : (z - a) ^ m / h z = exp (g₀ ⟨z, hz'⟩) := h1
      rw [← h3]
      field_simp [hne z h2]
    · exact hh.mul (G.continuous.comp continuous_id |>.cexp).continuousOn
    · refine ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) m ?_
      intro z hz
      exact Or.inl (haU z hz)
  have hFne : ∀ z, F z ≠ 0 := by
    intro z
    by_cases hz : z ∈ U
    · simp only [F, hz, ite_true]
      exact mul_ne_zero (hne z (subset_closure hz)) (exp_ne_zero _)
    · simp only [F, hz, ite_false]
      exact zpow_ne_zero _ (haU z (subset_closure hz))
  obtain ⟨R, hR⟩ := hb.subset_ball a
  have hRpos : 0 < R := by
    have := hR ha
    exact pos_of_mem_ball this
  refine eq_zero_of_hasLogOn_sphere (a := a) hRpos ?_
  refine ((hasLogOn_univ_of_ne_zero hF hFne).mono (subset_univ _)).congr fun z hz => ?_
  have hzU : z ∉ U := fun h' => by
    have h1 := hR h'
    rw [mem_ball] at h1
    rw [mem_sphere] at hz
    linarith
  simp [F, hzU]
theorem isPreconnected_compl_closedBall (R : ℝ) (hR : 0 ≤ R) :
    IsPreconnected (closedBall (0 : ℂ) R)ᶜ := by
  have h : (closedBall (0 : ℂ) R)ᶜ =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * exp (p.2 * I)) '' (Ioi R ×ˢ univ) := by
    ext z
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le, mem_image, mem_prod,
      mem_Ioi, mem_univ, and_true, Prod.exists]
    constructor
    · intro hz
      exact ⟨‖z‖, arg z, hz, norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨r, θ, hr, rfl⟩
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
        abs_of_pos (hR.trans_lt hr)]
      exact hr
  rw [h]
  refine ((isPreconnected_Ioi).prod isPreconnected_univ).image _ ?_
  apply Continuous.continuousOn
  fun_prop
theorem component_bounded_or {K : Set ℂ} (hK : IsCompact K) {a b : ℂ} (ha : a ∉ K) (hb : b ∉ K)
    (hab : connectedComponentIn Kᶜ a ≠ connectedComponentIn Kᶜ b) :
    Bornology.IsBounded (connectedComponentIn Kᶜ a) ∨
      Bornology.IsBounded (connectedComponentIn Kᶜ b) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨R', hR'pos, hR'⟩ : ∃ R' : ℝ, 0 ≤ R' ∧ K ⊆ closedBall (0 : ℂ) R' :=
    ⟨max R 0, le_max_right _ _, hR.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
  have hE := isPreconnected_compl_closedBall R' hR'pos
  have hEK : (closedBall (0 : ℂ) R')ᶜ ⊆ Kᶜ := compl_subset_compl.mpr hR'
  by_contra hcon
  push Not at hcon
  have key : ∀ c, c ∉ K → ¬ Bornology.IsBounded (connectedComponentIn Kᶜ c) →
      (closedBall (0 : ℂ) R')ᶜ ⊆ connectedComponentIn Kᶜ c := by
    intro c hc hunb
    have : ∃ x ∈ connectedComponentIn Kᶜ c, x ∈ (closedBall (0 : ℂ) R')ᶜ := by
      by_contra hno
      push Not at hno
      exact hunb ((isBounded_closedBall (x := (0 : ℂ)) (r := R')).subset fun x hx => by
        simpa using hno x hx)
    obtain ⟨x, hxc, hxE⟩ := this
    have h1 := hE.subset_connectedComponentIn hxE hEK
    rw [← connectedComponentIn_eq hxc] at h1
    exact h1
  have h1 := key a ha hcon.1
  have h2 := key b hb hcon.2
  obtain ⟨y, hy⟩ : ((closedBall (0 : ℂ) R')ᶜ).Nonempty := by
    refine ⟨((R' + 1 : ℝ) : ℂ), ?_⟩
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, norm_real, Real.norm_eq_abs,
      not_le]
    rw [abs_of_pos (by linarith)]
    linarith
  exact hab ((connectedComponentIn_eq (h1 hy)).trans (connectedComponentIn_eq (h2 hy)).symm)
theorem notMem_closure_component {K : Set ℂ} (hK : IsClosed K) {a b : ℂ} (hb : b ∉ K)
    (hab : connectedComponentIn Kᶜ a ≠ connectedComponentIn Kᶜ b) :
    b ∉ closure (connectedComponentIn Kᶜ a) := by
  intro h
  rcases closure_component_subset hK a h with h | h
  · exact hab (connectedComponentIn_eq h)
  · exact hb h
theorem component_eq_of_hasLogOn {K : Set ℂ} (hK : IsCompact K) {a b : ℂ} (ha : a ∉ K)
    (hb : b ∉ K) (hlog : HasLogOn K fun z => (z - a) / (z - b)) :
    connectedComponentIn Kᶜ a = connectedComponentIn Kᶜ b := by
  by_contra hab
  have main : ∀ {a b : ℂ}, a ∉ K → b ∉ K →
      connectedComponentIn Kᶜ a ≠ connectedComponentIn Kᶜ b →
      Bornology.IsBounded (connectedComponentIn Kᶜ a) →
      HasLogOn K (fun z => (z - a) / (z - b)) → False := by
    intro a b ha hb hab hbd hlog
    have hne : ∀ z ∈ closure (connectedComponentIn Kᶜ a), z - b ≠ 0 := fun z hz h => by
      rw [sub_eq_zero] at h
      exact notMem_closure_component hK.isClosed hb hab (h ▸ hz)
    have := eq_zero_of_hasLogOn_frontier (m := 1) (isOpen_component hK.isClosed a) hbd
      (mem_connectedComponentIn ha)
      (h := fun z => z - b) (continuousOn_id.sub continuousOn_const) hne
      ((hlog.mono (frontier_component_subset hK.isClosed a)).congr fun z _ => by simp)
    exact one_ne_zero this
  rcases component_bounded_or hK ha hb hab with h | h
  · exact main ha hb hab h hlog
  · refine main hb ha (Ne.symm hab) h (hlog.inv.congr fun z _ => ?_)
    rw [inv_div]
theorem inter_frontier_nonempty_of_isPreconnected {T : Type} [TopologicalSpace T] {C U : Set T}
    (hC : IsPreconnected C) (hin : (C ∩ U).Nonempty) (hout : (C ∩ Uᶜ).Nonempty) :
    (C ∩ frontier U).Nonempty := by
  by_contra hcon
  rw [not_nonempty_iff_eq_empty] at hcon
  obtain ⟨x, hxC, hxU⟩ := hin
  obtain ⟨y, hyC, hyU⟩ := hout
  have hin' : x ∈ interior U := by
    by_contra h
    have : x ∈ C ∩ frontier U := ⟨hxC, subset_closure hxU, h⟩
    rw [hcon] at this
    exact this
  have hout' : y ∉ closure U := fun h => by
    have : y ∈ C ∩ frontier U := ⟨hyC, h, fun h' => hyU (interior_subset h')⟩
    rw [hcon] at this
    exact this
  have hdisj : Disjoint (interior U) (closure U)ᶜ :=
    Set.disjoint_left.mpr fun z hz hz' => hz' (subset_closure (interior_subset hz))
  have hsub : C ⊆ interior U ∪ (closure U)ᶜ := by
    intro z hz
    by_cases h : z ∈ interior U
    · exact Or.inl h
    · refine Or.inr fun h' => ?_
      have : z ∈ C ∩ frontier U := ⟨hz, h', h⟩
      rw [hcon] at this
      exact this
  have := hC.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl hdisj hsub
    ⟨x, hxC, hin'⟩ hyC
  exact hout' (subset_closure (interior_subset this))
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Complex Metric

theorem hasLogOn_union {T : Type} [TopologicalSpace T] {A B : Set T} (hA : IsClosed A)
    (hB : IsClosed B) {f gA gB : T → ℂ} (hgA : ContinuousOn gA A) (hgB : ContinuousOn gB B)
    (hfA : ∀ x ∈ A, f x = exp (gA x)) (hfB : ∀ x ∈ B, f x = exp (gB x))
    (hag : ∀ x ∈ A ∩ B, gA x = gB x) : HasLogOn (A ∪ B) f := by
  classical
  let g : T → ℂ := fun x => if x ∈ A then gA x else gB x
  have h1 : ContinuousOn g A := hgA.congr fun x hx => by simp [g, hx]
  have h2 : ContinuousOn g B := hgB.congr fun x hx => by
    by_cases h : x ∈ A
    · simp only [g, h, ite_true]
      exact hag x ⟨h, hx⟩
    · simp [g, h]
  refine ⟨g, h1.union_of_isClosed h2 hA hB, ?_⟩
  rintro x (hx | hx)
  · simp only [g, hx, ite_true]
    exact hfA x hx
  · by_cases h : x ∈ A
    · simp only [g, h, ite_true]
      exact hfA x h
    · simp only [g, h, ite_false]
      exact hfB x hx
variable {F : Set ℂ}
theorem isCompact_of_oArc (φ : Circle ≃ₜ F) : IsCompact F := by
  have : CompactSpace F := φ.compactSpace
  exact isCompact_iff_compactSpace.mpr this
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric Complex

noncomputable def complexPlane : ℂ ≃ₗᵢ[ℝ] EuclideanPlane :=
  Complex.orthonormalBasisOneI.repr
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric Complex

theorem hasLogOn_closedBall {c : ℂ} {r : ℝ} (hr : 0 ≤ r) {f : ℂ → ℂ}
    (hf : ContinuousOn f (closedBall c r)) (hne : ∀ z ∈ closedBall c r, f z ≠ 0) :
    HasLogOn (closedBall c r) f := by
  have hc : c ∈ closedBall c r := mem_closedBall_self hr
  have hmem : ∀ (t : unitInterval), ∀ z ∈ closedBall c r, c + (t : ℝ) • (z - c) ∈ closedBall c r := by
    intro t z hz
    have := (convex_closedBall c r).add_smul_sub_mem hc hz t.2
    exact this
  have h := hasLogOn_of_homotopy (K := closedBall c r)
    (fun t z => f (c + (t : ℝ) • (z - c)) / f c) ?_ (fun z _ => by simp [hne c hc])
    (fun t z hz => div_ne_zero (hne _ (hmem t z hz)) (hne c hc))
  · refine (h.mul (hasLogOn_const (hne c hc))).congr fun z _ => ?_
    simp [hne c hc]
  · refine ContinuousOn.div_const (hf.comp (by fun_prop) ?_) _
    rintro ⟨t, z⟩ ⟨-, hz⟩
    exact hmem t z hz
theorem component_eq_of_image_closedBall {c : ℂ} {r : ℝ} (hr : 0 ≤ r) {g : ℂ → ℂ}
    (hg : ContinuousOn g (closedBall c r)) (hinj : InjOn g (closedBall c r)) {a b : ℂ}
    (ha : a ∉ g '' closedBall c r) (hb : b ∉ g '' closedBall c r) :
    connectedComponentIn (g '' closedBall c r)ᶜ a = connectedComponentIn (g '' closedBall c r)ᶜ b := by
  have hcomp : IsCompact (g '' closedBall c r) := (isCompact_closedBall c r).image_of_continuousOn hg
  refine component_eq_of_hasLogOn hcomp ha hb ?_
  have hsne : ∀ z ∈ closedBall c r, g z - a ≠ 0 ∧ g z - b ≠ 0 := fun z hz =>
    ⟨fun h => ha ⟨z, hz, sub_eq_zero.mp h⟩, fun h => hb ⟨z, hz, sub_eq_zero.mp h⟩⟩
  refine hasLogOn_image (isCompact_closedBall c r) hg hinj (hasLogOn_closedBall hr ?_ ?_)
  · exact (hg.sub continuousOn_const).div (hg.sub continuousOn_const) fun z hz => (hsne z hz).2
  · exact fun z hz => div_ne_zero (hsne z hz).1 (hsne z hz).2
theorem isOpen_image_of_injOn {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ} (hg : ContinuousOn g U)
    (hinj : InjOn g U) : IsOpen (g '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hp)
  have hgB : ContinuousOn g (closedBall p r) := hg.mono hball
  have hiB : InjOn g (closedBall p r) := hinj.mono hball
  have hK : IsCompact (g '' closedBall p r) := (isCompact_closedBall p r).image_of_continuousOn hgB
  let c : Circle → ℂ := fun w => p + r * (w : ℂ)
  have hcm : ∀ w, c w ∈ sphere p r := fun w => by
    simp [c, abs_of_pos hr, Circle.norm_coe w]
  have hcB : ∀ w, c w ∈ closedBall p r := fun w => sphere_subset_closedBall (hcm w)
  have hcsurj : ∀ z ∈ sphere p r, ∃ w, c w = z := by
    intro z hz
    have hz' : ‖z - p‖ = r := by simpa [dist_eq_norm] using hz
    have hne : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hn : ‖(z - p) / r‖ = 1 := by
      rw [norm_div, hz', norm_real, Real.norm_eq_abs, abs_of_pos hr, div_self hr.ne']
    refine ⟨⟨(z - p) / r, mem_sphere_zero_iff_norm.mpr hn⟩, ?_⟩
    show p + r * ((z - p) / r) = z
    field_simp
    ring
  have hccont : Continuous c := by fun_prop
  have hcinj : Function.Injective c := by
    intro x y hxy
    have hne : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have : (x : ℂ) = y := mul_left_cancel₀ hne (add_left_cancel hxy)
    exact Circle.ext this
  let γ : Circle → ℂ := fun w => g (c w)
  have hγc : Continuous γ := hgB.comp_continuous hccont hcB
  have hγi : Function.Injective γ := fun x y hxy => hcinj (hiB (hcB x) (hcB y) hxy)
  have hemb := hγc.isClosedEmbedding hγi
  obtain ⟨A, B, ⟨hne, hcomp, hAf, hBf⟩, hAb, hBb⟩ :=
    jordan_complex (F := range γ) hemb.isEmbedding.toHomeomorph
  have hJc : IsClosed (range γ) := hemb.isClosed_range
  have hset : (univ : Set ℂ) \ range γ = (range γ)ᶜ := (compl_eq_univ_sdiff _).symm
  rw [hset] at hcomp
  have hAmem : A ∈ componentsIn (range γ)ᶜ := by rw [hcomp]; simp
  have hBmem : B ∈ componentsIn (range γ)ᶜ := by rw [hcomp]; simp
  obtain ⟨xa, hxa, rfl⟩ := hAmem
  obtain ⟨xb, hxb, rfl⟩ := hBmem
  set A := connectedComponentIn (range γ)ᶜ xa with hAdef
  set B := connectedComponentIn (range γ)ᶜ xb with hBdef
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun y h1 h2 => hne (by
    rw [hAdef, hBdef, connectedComponentIn_eq h1, connectedComponentIn_eq h2])
  have hcover : ∀ y, y ∉ range γ → y ∈ A ∨ y ∈ B := by
    intro y hy
    have h1 : connectedComponentIn (range γ)ᶜ y ∈ ({A, B} : Set (Set ℂ)) :=
      hcomp ▸ mem_image_of_mem _ hy
    rcases h1 with h1 | h1
    · exact Or.inl (h1 ▸ mem_connectedComponentIn hy)
    · exact Or.inr (h1 ▸ mem_connectedComponentIn hy)
  have hJsub : range γ ⊆ g '' closedBall p r := by
    rintro _ ⟨w, rfl⟩
    exact ⟨_, hcB w, rfl⟩
  set W := (g '' closedBall p r)ᶜ with hW
  have hWsub : W ⊆ (range γ)ᶜ := compl_subset_compl.mpr hJsub
  have hWpre : IsPreconnected W := by
    by_cases hemp : W.Nonempty
    · obtain ⟨y, hy⟩ := hemp
      have : W = connectedComponentIn W y := by
        refine Subset.antisymm (fun z hz => ?_) (connectedComponentIn_subset _ _)
        rw [hW, component_eq_of_image_closedBall hr.le hgB hiB hy hz]
        exact mem_connectedComponentIn hz
      rw [this]
      exact isPreconnected_connectedComponentIn
    · rw [not_nonempty_iff_eq_empty] at hemp
      rw [hemp]
      exact isPreconnected_empty
  have hWbdd : ¬ Bornology.IsBounded W := fun h => by
    have : Bornology.IsBounded (univ : Set ℂ) := by
      rw [← union_compl_self (g '' closedBall p r)]
      exact hK.isBounded.union h
    exact NormedSpace.unbounded_univ ℝ ℂ this
  have hAo : IsOpen A := isOpen_component hJc xa
  have hBo : IsOpen B := isOpen_component hJc xb
  have hWB : W ⊆ B := by
    have hsub : W ⊆ A ∪ B := fun y hy => hcover y (hWsub hy)
    by_cases hcase : (W ∩ A).Nonempty
    · have := hWpre.subset_left_of_subset_union hAo hBo hdisj hsub hcase
      exact absurd (hAb.subset this) hWbdd
    · have hWne : W.Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        exact hWbdd (hemp ▸ Bornology.isBounded_empty)
      obtain ⟨y, hy⟩ := hWne
      refine hWpre.subset_right_of_subset_union hAo hBo hdisj hsub ⟨y, hy, ?_⟩
      exact (hcover y (hWsub hy)).resolve_left fun h => hcase ⟨y, hy, h⟩
  have hball2 : ∀ z ∈ ball p r, g z ∉ range γ := by
    rintro z hz ⟨w, hw⟩
    have h1 := hiB (hcB w) (ball_subset_closedBall hz) hw
    have h2 := hcm w
    rw [h1, mem_sphere] at h2
    rw [mem_ball] at hz
    exact hz.ne h2
  have hgball : IsPreconnected (g '' ball p r) :=
    (convex_ball p r).isPreconnected.image _ (hgB.mono ball_subset_closedBall)
  have hgsub : g '' ball p r ⊆ A ∪ B := by
    rintro _ ⟨z, hz, rfl⟩
    exact hcover _ (hball2 z hz)
  have hcl : ∀ z ∈ closedBall p r, z ∈ ball p r ∨ z ∈ sphere p r := by
    intro z hz
    rcases lt_or_eq_of_le (mem_closedBall.mp hz) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hAsub : A ⊆ g '' ball p r := by
    intro y hy
    have hyJ : y ∉ range γ := connectedComponentIn_subset _ _ hy
    have hyW : y ∉ W := fun h => Set.disjoint_left.mp hdisj hy (hWB h)
    obtain ⟨z, hz, rfl⟩ : y ∈ g '' closedBall p r := by simpa [hW] using hyW
    rcases hcl z hz with h | h
    · exact ⟨z, h, rfl⟩
    · obtain ⟨w, rfl⟩ := hcsurj z h
      exact absurd ⟨w, rfl⟩ hyJ
  have hgA : g '' ball p r ⊆ A := by
    have hnA : A.Nonempty := ⟨xa, mem_connectedComponentIn hxa⟩
    obtain ⟨y, hy⟩ := hnA
    obtain ⟨z, hz, rfl⟩ := hAsub hy
    exact hgball.subset_left_of_subset_union hAo hBo hdisj hgsub ⟨_, ⟨z, hz, rfl⟩, hy⟩
  have hAeq : A = g '' ball p r := Subset.antisymm hAsub hgA
  refine Filter.mem_of_superset (hAo.mem_nhds (hgA ⟨p, mem_ball_self hr, rfl⟩)) ?_
  rw [hAeq]
  exact image_mono (ball_subset_closedBall.trans hball)
theorem isInteriorPoint_homeomorph_iff {X : Type} {Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) : IsInteriorPoint (e x) ↔ IsInteriorPoint x := by
  have key : ∀ {X : Type} {Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
      (x : X), IsInteriorPoint x → IsInteriorPoint (e x) := by
    intro X Y _ _ e x ⟨U, hU, hx, ⟨f⟩⟩
    exact ⟨e '' U, e.isOpenMap _ hU, mem_image_of_mem _ hx, ⟨(e.image U).symm.trans f⟩⟩
  refine ⟨fun h => ?_, key e x⟩
  have h' : IsInteriorPoint (e.symm (e x)) := by
    obtain ⟨U, hU, hx, ⟨f⟩⟩ := h
    exact ⟨e.symm '' U, e.symm.isOpenMap _ hU, mem_image_of_mem _ hx, ⟨(e.symm.image U).symm.trans f⟩⟩
  simpa using h'
theorem image_bd_homeomorph {X : Type} {Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : e '' bd X = bd Y := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ h
    exact hx ((isInteriorPoint_homeomorph_iff e x).mp h)
  · intro hy
    refine ⟨e.symm y, fun h => hy ?_, by simp⟩
    have := (isInteriorPoint_homeomorph_iff e (e.symm y)).mpr h
    simpa using this
noncomputable def openPartHomeomorph :
    (Subtype.val ⁻¹' OpenUnitDisc : Set ClosedUnitDisc) ≃ₜ OpenUnitDisc where
  toFun y := ⟨y.1.1, y.2⟩
  invFun z := ⟨⟨z.1, ball_subset_closedBall z.2⟩, z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_subtype_val
theorem bd_closedUnitDisc : bd (ClosedUnitDisc) = {x | x.1 ∈ UnitCircle} := by
  classical
  ext x
  have hxn : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
  constructor
  · intro hx
    show x.1 ∈ UnitCircle
    rw [UnitCircle, mem_sphere_zero_iff_norm]
    by_contra hne
    apply hx
    have hlt : ‖x.1‖ < 1 := lt_of_le_of_ne hxn hne
    exact ⟨Subtype.val ⁻¹' OpenUnitDisc, isOpen_ball.preimage continuous_subtype_val,
      mem_ball_zero_iff.mpr hlt, ⟨openPartHomeomorph⟩⟩
  · intro hx hint
    have hx1 : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    obtain ⟨U, hU, hxU, ⟨f⟩⟩ := hint
    have hmem : ∀ z : ℂ, ‖z‖ < 1 → complexPlane z ∈ OpenUnitDisc := fun z hz => by
      refine mem_ball_zero_iff.mpr ?_
      rwa [LinearIsometryEquiv.norm_map]
    let g : ℂ → ℂ := fun z =>
      if h : ‖z‖ < 1 then complexPlane.symm (f.symm ⟨complexPlane z, hmem z h⟩).1.1 else 0
    have hgb : ∀ z (h : z ∈ ball (0 : ℂ) 1), g z =
        complexPlane.symm (f.symm ⟨complexPlane z, hmem z (by simpa using h)⟩).1.1 := by
      intro z h
      have h' : ‖z‖ < 1 := by simpa using h
      simp only [g, h', dite_true]
    have hgc : ContinuousOn g (ball (0 : ℂ) 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : (ball (0 : ℂ) 1).domRestrict g = fun z : ball (0 : ℂ) 1 =>
          complexPlane.symm (f.symm ⟨complexPlane z.1, hmem z.1 (mem_ball_zero_iff.mp z.2)⟩).1.1 := by
        ext z
        exact hgb z.1 z.2
      rw [this]
      have h2 : Continuous fun z : ball (0 : ℂ) 1 =>
          (⟨complexPlane z.1, hmem z.1 (mem_ball_zero_iff.mp z.2)⟩ : OpenUnitDisc) := by
        refine Continuous.subtype_mk ?_ _
        exact complexPlane.continuous.comp continuous_subtype_val
      exact complexPlane.symm.continuous.comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp (f.symm.continuous.comp h2)))
    have hgi : InjOn g (ball (0 : ℂ) 1) := by
      intro a ha b hb hab
      rw [hgb a ha, hgb b hb] at hab
      have h1 := complexPlane.symm.injective hab
      have h2 := f.symm.injective (Subtype.ext (Subtype.ext h1))
      exact complexPlane.injective (congr_arg Subtype.val h2)
    have hopen := isOpen_image_of_injOn isOpen_ball hgc hgi
    have hy : complexPlane.symm x.1 ∈ g '' ball (0 : ℂ) 1 := by
      have hn : ‖complexPlane.symm (f ⟨x, hxU⟩).1‖ < 1 := by
        rw [LinearIsometryEquiv.norm_map]
        exact mem_ball_zero_iff.mp (f ⟨x, hxU⟩).2
      refine ⟨complexPlane.symm (f ⟨x, hxU⟩).1, by simpa using hn, ?_⟩
      rw [hgb _ (by simpa using hn)]
      simp
    have hsmall : ∀ w ∈ g '' ball (0 : ℂ) 1, ‖w‖ ≤ 1 := by
      rintro _ ⟨z, hz, rfl⟩
      rw [hgb z hz, LinearIsometryEquiv.norm_map]
      exact mem_closedBall_zero_iff.mp (f.symm ⟨complexPlane z, hmem z (by simpa using hz)⟩).1.2
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen _ hy
    set y := complexPlane.symm x.1 with hydef
    have hyn : ‖y‖ = 1 := by rw [hydef, LinearIsometryEquiv.norm_map, hx1]
    have h1 : y + ((ε / 2 : ℝ) : ℂ) * y ∈ ball y ε := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, hyn, mul_one, norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    have h2 := hsmall _ (hball h1)
    have h3 : y + ((ε / 2 : ℝ) : ℂ) * y = ((1 + ε / 2 : ℝ) : ℂ) * y := by push_cast; ring
    rw [h3, norm_mul, hyn, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at h2
    linarith
theorem disc_boundary : DiscBoundaryStatement := by
  intro S _ Δ φ
  have h := image_bd_homeomorph φ
  rw [bd_closedUnitDisc] at h
  rw [discBd, ← h, image_image]
theorem IsClosedDisc.isOArc_discBd {S : Type} [TopologicalSpace S] {Δ : Set S}
    (hΔ : IsClosedDisc Δ) : IsOArc (discBd Δ) := by
  obtain ⟨φ⟩ := hΔ
  have hmem : ∀ w : Circle, complexPlane (w : ℂ) ∈ ClosedUnitDisc := fun w => by
    refine mem_closedBall_zero_iff.mpr ?_
    rw [LinearIsometryEquiv.norm_map, Circle.norm_coe]
  let c : Circle → S := fun w => (φ ⟨complexPlane w, hmem w⟩).1
  have hc : IsEmbedding c := by
    have h1 : IsEmbedding fun w : Circle => (⟨complexPlane w, hmem w⟩ : ClosedUnitDisc) := by
      refine IsEmbedding.of_comp ?_ continuous_subtype_val ?_
      · exact Continuous.subtype_mk (complexPlane.continuous.comp continuous_subtype_val) _
      · exact complexPlane.isometry.isEmbedding.comp IsEmbedding.subtypeVal
    exact IsEmbedding.subtypeVal.comp (φ.isEmbedding.comp h1)
  have hrange : range c = discBd Δ := by
    rw [disc_boundary Δ φ]
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨⟨complexPlane w, hmem w⟩, ?_, rfl⟩
      show complexPlane (w : ℂ) ∈ UnitCircle
      rw [UnitCircle, mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, Circle.norm_coe]
    · rintro ⟨x, hx, rfl⟩
      have hn : ‖complexPlane.symm x.1‖ = 1 := by
        rw [LinearIsometryEquiv.norm_map]
        exact mem_sphere_zero_iff_norm.mp hx
      refine ⟨⟨complexPlane.symm x.1, mem_sphere_zero_iff_norm.mpr hn⟩, ?_⟩
      show (φ ⟨complexPlane (complexPlane.symm x.1), _⟩).1 = _
      simp
  exact ⟨hc.toHomeomorph.trans (Homeomorph.setCongr hrange)⟩
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric Complex

theorem HasLogOn.union_of_isPreconnected {T : Type} [TopologicalSpace T] {A B : Set T}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : IsPreconnected (A ∩ B)) {f : T → ℂ}
    (h₁ : HasLogOn A f) (h₂ : HasLogOn B f) : HasLogOn (A ∪ B) f := by
  obtain ⟨gA, cA, eA⟩ := h₁
  obtain ⟨gB, cB, eB⟩ := h₂
  by_cases hne : (A ∩ B).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    let c := gA x₀ - gB x₀
    have hexp : ∀ x ∈ A ∩ B, exp (gA x - gB x) = 1 := fun x hx => by
      rw [exp_sub, ← eA x hx.1, ← eB x hx.2]
      have : exp (gB x) ≠ 0 := exp_ne_zero _
      rw [← eB x hx.2] at this
      exact div_self this
    have hc : exp c = 1 := hexp x₀ hx₀
    refine hasLogOn_union (gA := gA) (gB := fun x => gB x + c) hA hB cA
      (cB.add continuousOn_const) eA (fun x hx => ?_) fun x hx => ?_
    · simp only [exp_add, hc, mul_one]
      exact eB x hx
    · have := eq_of_exp_eq_one (g := fun x => gA x - gB x) hAB
        ((cA.mono inter_subset_left).sub (cB.mono inter_subset_right)) hexp hx hx₀
      simp only [c]
      linear_combination this
  · exact hasLogOn_union hA hB cA cB eA eB fun x hx => absurd ⟨x, hx⟩ hne
theorem janiszewski {K₁ K₂ : Set ℂ} (h₁ : IsCompact K₁) (h₂ : IsCompact K₂)
    (hK : IsPreconnected (K₁ ∩ K₂)) {a b : ℂ} (ha : a ∉ K₁ ∪ K₂) (hb : b ∉ K₁ ∪ K₂)
    (hab₁ : b ∈ connectedComponentIn K₁ᶜ a) (hab₂ : b ∈ connectedComponentIn K₂ᶜ a) :
    b ∈ connectedComponentIn (K₁ ∪ K₂)ᶜ a := by
  have l₁ := hasLogOn_div_of_same_component h₁.isClosed (fun h => ha (Or.inl h)) hab₁
  have l₂ := hasLogOn_div_of_same_component h₂.isClosed (fun h => ha (Or.inr h)) hab₂
  have l := (l₁.union_of_isPreconnected h₁.isClosed h₂.isClosed hK (h₂ := l₂)).inv
  have heq := component_eq_of_hasLogOn (h₁.union h₂) ha hb (l.congr fun z _ => by rw [inv_div])
  rw [heq]
  exact mem_connectedComponentIn hb
theorem IsClosedDisc.exists_chart {S : Type} [TopologicalSpace S] {D : Set S}
    (hD : IsClosedDisc D) : ∃ (h : S → ℂ) (g : ℂ → S),
      ContinuousOn h D ∧ ContinuousOn g (closedBall 0 1) ∧
      MapsTo h D (closedBall 0 1) ∧ MapsTo g (closedBall 0 1) D ∧
      LeftInvOn g h D ∧ RightInvOn g h (closedBall 0 1) ∧ h '' discBd D = sphere 0 1 := by
  classical
  obtain ⟨φ⟩ := id hD
  have hin₀ : complexPlane 0 ∈ ClosedUnitDisc := by
    refine mem_closedBall_zero_iff.mpr ?_
    simp
  have hz₀ : complexPlane 0 ∈ ClosedUnitDisc := hin₀
  have hin : ∀ z : ℂ, z ∈ closedBall (0 : ℂ) 1 → complexPlane z ∈ ClosedUnitDisc := fun z hz => by
    refine mem_closedBall_zero_iff.mpr ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.mp hz
  have hout : ∀ x : ClosedUnitDisc, complexPlane.symm x.1 ∈ closedBall (0 : ℂ) 1 := fun x => by
    refine mem_closedBall_zero_iff.mpr ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.mp x.2
  let h : S → ℂ := fun x => if hx : x ∈ D then complexPlane.symm (φ.symm ⟨x, hx⟩).1 else 0
  let g : ℂ → S := fun z => if hz : z ∈ closedBall (0 : ℂ) 1 then (φ ⟨complexPlane z, hin z hz⟩).1
    else (φ ⟨complexPlane 0, hz₀⟩).1
  have hh : ∀ x (hx : x ∈ D), h x = complexPlane.symm (φ.symm ⟨x, hx⟩).1 := fun x hx => by
    simp only [h, hx, dite_true]
  have hgz : ∀ z (hz : z ∈ closedBall (0 : ℂ) 1), g z = (φ ⟨complexPlane z, hin z hz⟩).1 :=
    fun z hz => by simp only [g, hz, dite_true]
  refine ⟨h, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : D.domRestrict h = fun x : D => complexPlane.symm (φ.symm x).1 := by
      ext x
      exact hh x.1 x.2
    rw [this]
    exact complexPlane.symm.continuous.comp (continuous_subtype_val.comp φ.symm.continuous)
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (closedBall (0 : ℂ) 1).domRestrict g =
        fun z : closedBall (0 : ℂ) 1 => (φ ⟨complexPlane z.1, hin z.1 z.2⟩).1 := by
      ext z
      exact hgz z.1 z.2
    rw [this]
    refine continuous_subtype_val.comp (φ.continuous.comp ?_)
    exact Continuous.subtype_mk (complexPlane.continuous.comp continuous_subtype_val) _
  · intro x hx
    rw [hh x hx]
    exact hout _
  · intro z hz
    rw [hgz z hz]
    exact (φ _).2
  · intro x hx
    show g (h x) = x
    rw [hgz _ (by rw [hh x hx]; exact hout _)]
    simp [hh x hx]
  · intro z hz
    show h (g z) = z
    rw [hgz z hz, hh _ (φ _).2]
    simp
  · rw [disc_boundary D φ]
    ext w
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [hh _ (φ x).2]
      simp only [Subtype.coe_eta, Homeomorph.symm_apply_apply]
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      exact mem_sphere_zero_iff_norm.mp hx
    · intro hw
      have hwn : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
      have hwb : w ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hw
      refine ⟨_, ⟨⟨complexPlane w, hin w hwb⟩, ?_, rfl⟩, ?_⟩
      · show complexPlane w ∈ UnitCircle
        rw [UnitCircle, mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, hwn]
      · rw [hh _ (φ _).2]
        simp
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric Complex
noncomputable def arcPoint {F : Set ℂ} (φ : Circle ≃ₜ F) (t : Circle) (θ : ℝ) : ℂ :=
  (φ (t * Circle.exp θ)).1
theorem continuous_arcPoint {F : Set ℂ} (φ : Circle ≃ₜ F) :
    Continuous fun p : Circle × ℝ => arcPoint φ p.1 p.2 := by
  unfold arcPoint
  have : Continuous fun p : Circle × ℝ => p.1 * Circle.exp p.2 := by
    exact continuous_fst.mul (Circle.exp.continuous.comp continuous_snd)
  exact continuous_subtype_val.comp (φ.continuous.comp this)
theorem exists_angle_near (t s : Circle) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ Real.pi) :
    ∃ θ : ℝ, -η ≤ θ ∧ θ ≤ 2 * Real.pi - η ∧ s = t * Circle.exp θ := by
  set a := (t⁻¹ * s) with ha
  have hrep : t⁻¹ * s = Circle.exp (Complex.arg (a : ℂ)) := (Circle.exp_arg a).symm
  have hs : s = t * Circle.exp (Complex.arg (a : ℂ)) := by
    rw [← hrep]
    group
  by_cases h : -η ≤ Complex.arg (a : ℂ)
  · refine ⟨Complex.arg (a : ℂ), h, ?_, hs⟩
    linarith [Complex.arg_le_pi (a : ℂ)]
  · rw [not_le] at h
    refine ⟨Complex.arg (a : ℂ) + 2 * Real.pi, by linarith [Complex.neg_pi_lt_arg (a : ℂ)],
      by linarith, ?_⟩
    rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
    exact hs
theorem exists_arc_constants {F : Set ℂ} (φ : Circle ≃ₜ F) {ε : ℝ} (hε : 0 < ε) :
    ∃ η ρ : ℝ, 0 < η ∧ η < Real.pi ∧ 0 < ρ ∧
      (∀ t θ, |θ| ≤ η → dist (arcPoint φ t θ) (arcPoint φ t 0) < ε) ∧
      (∀ t θ, θ ∈ Icc η (2 * Real.pi - η) → ρ ≤ dist (arcPoint φ t θ) (arcPoint φ t 0)) := by
  have hunif : UniformContinuous fun s : Circle => (φ s).1 :=
    CompactSpace.uniformContinuous_of_continuous (continuous_subtype_val.comp φ.continuous)
  obtain ⟨η₀, hη₀, hη⟩ := Metric.uniformContinuous_iff.mp hunif ε hε
  set η := min (η₀ / 2) 1 with hηdef
  have hηpos : 0 < η := lt_min (by positivity) one_pos
  have hηpi : η < Real.pi := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.two_le_pi])
  have hηle : η < η₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hcomp : IsCompact ((univ : Set Circle) ×ˢ Icc η (2 * Real.pi - η)) :=
    isCompact_univ.prod isCompact_Icc
  have hne : ((univ : Set Circle) ×ˢ Icc η (2 * Real.pi - η)).Nonempty :=
    ⟨(1, η), mem_univ _, by constructor <;> linarith [Real.two_le_pi]⟩
  let G : Circle × ℝ → ℝ := fun p => dist (arcPoint φ p.1 p.2) (arcPoint φ p.1 0)
  have hG : Continuous G := by
    have h1 := continuous_arcPoint φ
    have h2 : Continuous fun p : Circle × ℝ => arcPoint φ p.1 0 :=
      h1.comp (continuous_fst.prodMk continuous_const)
    exact h1.dist h2
  obtain ⟨p, hp, hmin⟩ := hcomp.exists_isMinOn hne hG.continuousOn
  have hpos : 0 < G p := by
    rw [dist_pos]
    intro heq
    have hinj := φ.injective (Subtype.ext heq)
    have h1 : Circle.exp p.2 = 1 := by
      have : p.1 * Circle.exp p.2 = p.1 * Circle.exp 0 := hinj
      simpa using this
    have hθ := hp.2
    have h2 : Circle.exp p.2 = Circle.exp 0 := by simpa using h1
    rw [Circle.exp_eq_exp] at h2
    obtain ⟨m, hm⟩ := h2
    have hle : ((m : ℝ)) * (2 * Real.pi) = p.2 := by linarith
    have hm0 : (0 : ℝ) < m := by
      by_contra hc
      rw [not_lt] at hc
      nlinarith [hθ.1, Real.pi_pos]
    have hm1 : (m : ℝ) < 1 := by
      by_contra hc
      rw [not_lt] at hc
      nlinarith [hθ.2, Real.pi_pos]
    have h3 : 0 < m := by exact_mod_cast hm0
    have h4 : m < 1 := by exact_mod_cast hm1
    omega
  refine ⟨η, G p, hηpos, hηpi, hpos, fun t θ hθ => ?_, fun t θ hθ => ?_⟩
  · refine hη ?_
    have : dist (t * Circle.exp θ) (t * Circle.exp 0) ≤ |θ| := by
      rw [Circle.exp_zero, mul_one]
      show dist ((t * Circle.exp θ : Circle) : ℂ) (t : ℂ) ≤ |θ|
      have h1 : ((t * Circle.exp θ : Circle) : ℂ) - (t : ℂ) = t * (exp (I * θ) - 1) := by
        rw [Circle.coe_mul, Circle.coe_exp]
        ring_nf
      rw [dist_eq_norm, h1, norm_mul, Circle.norm_coe, one_mul]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le
    exact lt_of_le_of_lt this (lt_of_le_of_lt hθ hηle)
  · exact isMinOn_iff.mp hmin (t, θ) ⟨mem_univ t, hθ⟩
theorem exists_small_connector {F : Set ℂ} (φ : Circle ≃ₜ F) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℂ, x ∉ F → y ∉ F → y ∈ connectedComponentIn Fᶜ x → dist x y < δ →
      ∃ C : Set ℂ, IsPathConnected C ∧ C ⊆ Fᶜ ∧ x ∈ C ∧ y ∈ C ∧ C ⊆ ball x ε := by
  obtain ⟨η, ρ, hη, hηπ, hρ, hnear, hfar⟩ := exists_arc_constants φ (half_pos hε)
  refine ⟨min ρ (ε / 2), lt_min hρ (half_pos hε), fun x y hx hy hxy hdist => ?_⟩
  have hδρ : dist x y < ρ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hδε : dist x y < ε / 2 := lt_of_lt_of_le hdist (min_le_right _ _)
  by_cases hseg : Disjoint (segment ℝ x y) F
  · refine ⟨segment ℝ x y, (convex_segment x y).isPathConnected ⟨x, left_mem_segment ℝ x y⟩, ?_,
      left_mem_segment ℝ x y, right_mem_segment ℝ x y, ?_⟩
    · exact fun z hz hzF => Set.disjoint_left.mp hseg hz hzF
    · refine (convex_ball x ε).segment_subset (mem_ball_self hε) ?_
      rw [mem_ball']
      linarith
  obtain ⟨u, huseg, huF⟩ := not_disjoint_iff.mp hseg
  have hFc : IsCompact F := isCompact_of_oArc φ
  let t : Circle := φ.symm ⟨u, huF⟩
  have hut : arcPoint φ t 0 = u := by
    simp [arcPoint, t]
  have hthetac : Continuous fun θ : ℝ => arcPoint φ t θ :=
    (continuous_arcPoint φ).comp (continuous_const.prodMk continuous_id)
  set A := (fun θ : ℝ => arcPoint φ t θ) '' Icc (-η) η with hA
  set A' := (fun θ : ℝ => arcPoint φ t θ) '' Icc η (2 * Real.pi - η) with hA'
  have hAc : IsCompact A := isCompact_Icc.image hthetac
  have hA'c : IsCompact A' := isCompact_Icc.image hthetac
  have hcover : F = A ∪ A' := by
    ext z
    constructor
    · intro hz
      obtain ⟨θ, h1, h2, h3⟩ := exists_angle_near t (φ.symm ⟨z, hz⟩) η hη.le hηπ.le
      have hzθ : arcPoint φ t θ = z := by
        simp [arcPoint, ← h3]
      by_cases hθ : θ ≤ η
      · exact Or.inl ⟨θ, ⟨h1, hθ⟩, hzθ⟩
      · exact Or.inr ⟨θ, ⟨(not_le.mp hθ).le, h2⟩, hzθ⟩
    · rintro (⟨θ, -, rfl⟩ | ⟨θ, -, rfl⟩) <;> exact (φ _).2
  have hAball : A ⊆ ball u (ε / 2) := by
    rintro _ ⟨θ, hθ, rfl⟩
    rw [mem_ball, ← hut]
    exact hnear t θ (abs_le.mpr hθ)
  have hA'far : ∀ z ∈ A', ρ ≤ dist z u := by
    rintro _ ⟨θ, hθ, rfl⟩
    rw [← hut]
    exact hfar t θ hθ
  have hxu : dist x u ≤ dist x y := by
    have h := (convex_closedBall x (dist x y)).segment_subset
      (mem_closedBall_self dist_nonneg) (mem_closedBall'.mpr le_rfl) huseg
    exact mem_closedBall'.mp h
  have hyu : dist y u ≤ dist x y := by
    have h := (convex_closedBall y (dist x y)).segment_subset
      (mem_closedBall.mpr le_rfl) (mem_closedBall_self dist_nonneg) huseg
    exact mem_closedBall'.mp h
  have hsegball : segment ℝ x y ⊆ ball u (dist x y + (min ρ (ε / 2) - dist x y) / 2) := by
    have hgap : 0 < min ρ (ε / 2) - dist x y := by linarith
    refine (convex_ball _ _).segment_subset ?_ ?_ <;> rw [mem_ball] <;> linarith
  have hsegmin : ∀ w ∈ segment ℝ x y, dist w u < min ρ (ε / 2) := by
    intro w hw
    have := mem_ball.mp (hsegball hw)
    linarith
  set E := sphere u (ε / 2) with hE
  have hEc : IsCompact E := isCompact_sphere u _
  set K := A' ∪ E with hK
  have hKc : IsCompact K := hA'c.union hEc
  have hsegK : segment ℝ x y ⊆ Kᶜ := by
    rintro w hw (h | h)
    · linarith [hA'far w h, hsegmin w hw, min_le_left ρ (ε / 2)]
    · have h' : dist w u = ε / 2 := h
      linarith [hsegmin w hw, min_le_right ρ (ε / 2)]
  have hxseg := left_mem_segment ℝ x y
  have hyseg := right_mem_segment ℝ x y
  have hyK : y ∈ connectedComponentIn Kᶜ x :=
    (convex_segment x y).isPreconnected.subset_connectedComponentIn hxseg hsegK hyseg
  obtain ⟨l₂, hl₂c, hl₂⟩ := hasLogOn_div_of_same_component hKc.isClosed (hsegK hxseg) hyK
  obtain ⟨l₁, hl₁c, hl₁⟩ := hasLogOn_div_of_same_component hFc.isClosed hx hxy
  have hA'F : A' ⊆ F := by rw [hcover]; exact subset_union_right
  have hAF : A ⊆ F := by rw [hcover]; exact subset_union_left
  have hA'pre : IsPreconnected A' := isPreconnected_Icc.image _ hthetac.continuousOn
  have hexp : ∀ z ∈ A', exp (l₂ z - l₁ z) = 1 := by
    intro z hz
    have h1 := hl₁ z (hA'F hz)
    have h2 := hl₂ z (Or.inl hz)
    rw [exp_sub, ← h1, ← h2]
    refine div_self ?_
    rw [h1]
    exact exp_ne_zero _
  have hdiff : ContinuousOn (fun z => l₂ z - l₁ z) A' :=
    (hl₂c.mono subset_union_left).sub (hl₁c.mono hA'F)
  have hp : arcPoint φ t η ∈ A' := ⟨η, ⟨le_rfl, by linarith⟩, rfl⟩
  set k := l₂ (arcPoint φ t η) - l₁ (arcPoint φ t η) with hk
  have hkexp : exp k = 1 := hexp _ hp
  have hlogU : HasLogOn (A ∪ K) fun z => (z - y) / (z - x) := by
    refine hasLogOn_union (gA := fun z => l₁ z + k) (gB := l₂) hAc.isClosed hKc.isClosed
      ((hl₁c.mono hAF).add continuousOn_const) hl₂c (fun z hz => ?_) hl₂ ?_
    · rw [exp_add, hkexp, mul_one]
      exact hl₁ z (hAF hz)
    · rintro z ⟨hzA, hzK⟩
      have hzA' : z ∈ A' := by
        rcases hzK with h | h
        · exact h
        · have h' : dist z u = ε / 2 := h
          exact absurd (mem_ball.mp (hAball hzA)) (by linarith)
      have := eq_of_exp_eq_one hA'pre hdiff hexp hzA' hp
      linear_combination -this
  have hUc : IsCompact (A ∪ K) := hAc.union hKc
  have hset : A ∪ K = F ∪ E := by rw [hK, ← union_assoc, ← hcover]
  rw [hset] at hlogU hUc
  have hxU : x ∉ F ∪ E := fun h => h.elim hx fun h' => hsegK hxseg (Or.inr h')
  have hyU : y ∉ F ∪ E := fun h => h.elim hy fun h' => hsegK hyseg (Or.inr h')
  have hcomp := component_eq_of_hasLogOn hUc hxU hyU
    (hlogU.inv.congr fun z _ => by rw [inv_div])
  have hyin : y ∈ connectedComponentIn (F ∪ E)ᶜ x := hcomp ▸ mem_connectedComponentIn hyU
  have hxin : x ∈ connectedComponentIn (F ∪ E)ᶜ x := mem_connectedComponentIn hxU
  refine ⟨connectedComponentIn (F ∪ E)ᶜ x,
    (isOpen_component hUc.isClosed x).isConnected_iff_isPathConnected.mp
      (isConnected_connectedComponentIn_iff.mpr hxU), ?_, hxin, hyin, ?_⟩
  · exact fun z hz hzF => connectedComponentIn_subset _ _ hz (Or.inl hzF)
  · intro z hz
    have hball : z ∈ ball u (ε / 2) := by
      by_contra hout
      obtain ⟨w, hw1, hw2⟩ := inter_frontier_nonempty_of_isPreconnected (U := ball u (ε / 2))
        (isPreconnected_connectedComponentIn (F := (F ∪ E)ᶜ) (x := x))
        ⟨x, hxin, by rw [mem_ball]; linarith⟩ ⟨z, hz, hout⟩
      exact connectedComponentIn_subset _ _ hw1 (Or.inr (frontier_ball_subset_sphere hw2))
    rw [mem_ball] at hball ⊢
    have := dist_triangle z u x
    rw [dist_comm u x] at this
    linarith
theorem exists_path_of_tendsto {p : ℕ → unitInterval → ℂ} (hp : ∀ n, Continuous (p n))
    (hlink : ∀ n, p n 1 = p (n + 1) 0) {L : ℂ} {r : ℕ → ℝ} (hr : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hclose : ∀ n t, dist (p n t) L ≤ r n) :
    ∃ γ : unitInterval → ℂ, Continuous γ ∧ γ 0 = p 0 0 ∧ γ 1 = L ∧ ∀ t, t ≠ 1 → ∃ n s, γ t = p n s := by
  classical
  let p' : ℕ → ℝ → ℂ := fun n s => p n (projIcc 0 1 zero_le_one s)
  have hp'c : ∀ n, Continuous (p' n) := fun n => (hp n).comp continuous_projIcc
  have hp'0 : ∀ n, p' n 0 = p n 0 := fun n => by
    simp only [p', projIcc_left]
    rfl
  have hp'1 : ∀ n, p' n 1 = p n 1 := fun n => by
    simp only [p', projIcc_right]
    rfl
  let Γ : ℝ → ℂ := fun s => p' ⌊s⌋₊ (s - ⌊s⌋₊)
  have hstep : ∀ n : ℕ, ContinuousOn Γ (Icc (n : ℝ) (n + 1)) := by
    intro n
    have hc : ContinuousOn (fun s : ℝ => p' n (s - n)) (Icc (n : ℝ) (n + 1)) :=
      ((hp'c n).comp (continuous_id.sub continuous_const)).continuousOn
    refine hc.congr fun s hs => ?_
    rcases eq_or_lt_of_le hs.2 with h | h
    · have hfl : ⌊s⌋₊ = n + 1 := by
        rw [h]
        exact_mod_cast Nat.floor_natCast (R := ℝ) (n + 1)
      simp only [Γ, hfl]
      rw [h]
      push_cast
      rw [show (n : ℝ) + 1 - (n + 1) = 0 by ring, show (n : ℝ) + 1 - n = 1 by ring, hp'0, hp'1,
        hlink]
    · have hfl : ⌊s⌋₊ = n := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) hs.1)).mpr ⟨hs.1, h⟩
      simp only [Γ, hfl]
  have hIic : ∀ N : ℕ, ContinuousOn Γ (Iic (N : ℝ)) := by
    intro N
    induction N with
    | zero =>
      have hc : ContinuousOn Γ (Iic (0 : ℝ)) :=
        (continuousOn_const (c := p 0 0)).congr fun s hs => by
          have hs' : s ≤ 0 := hs
          simp only [Γ, Nat.floor_of_nonpos hs', Nat.cast_zero, sub_zero, p']
          rw [projIcc_of_le_left _ hs']
          rfl
      simpa using hc
    | succ N ih =>
      have heq : Iic ((N + 1 : ℕ) : ℝ) = Iic (N : ℝ) ∪ Icc (N : ℝ) (N + 1) := by
        push_cast
        exact (Iic_union_Icc_eq_Iic (by linarith)).symm
      rw [heq]
      exact ih.union_of_isClosed (hstep N) isClosed_Iic isClosed_Icc
  have hΓ : Continuous Γ := by
    rw [continuous_iff_continuousAt]
    intro s
    obtain ⟨N, hN⟩ := exists_nat_gt s
    exact (hIic N).continuousAt (Iic_mem_nhds hN)
  have hΓclose : ∀ s, dist (Γ s) L ≤ r ⌊s⌋₊ := fun s => hclose _ _
  let γ : unitInterval → ℂ := fun t => if (t : ℝ) < 1 then Γ ((t : ℝ) / (1 - t)) else L
  have hγlt : ∀ t : unitInterval, (t : ℝ) < 1 → γ t = Γ ((t : ℝ) / (1 - t)) := fun t ht => by
    simp only [γ, ht, ite_true]
  have hγ1 : γ 1 = L := by
    simp [γ]
  refine ⟨γ, ?_, ?_, hγ1, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : (t : ℝ) < 1
    · have hev : ∀ᶠ u : unitInterval in 𝓝 t, γ u = Γ ((u : ℝ) / (1 - u)) := by
        have : IsOpen {u : unitInterval | (u : ℝ) < 1} := isOpen_lt continuous_subtype_val continuous_const
        filter_upwards [this.mem_nhds ht] with u hu using hγlt u hu
      refine ContinuousAt.congr ?_ (Filter.EventuallyEq.symm hev)
      have h1 : ContinuousAt (fun u : unitInterval => (u : ℝ) / (1 - u)) t :=
        continuous_subtype_val.continuousAt.div (continuous_const.sub continuous_subtype_val).continuousAt
          (by linarith)
      exact hΓ.continuousAt.comp h1
    · have ht1 : t = 1 := Subtype.ext (le_antisymm t.2.2 (not_lt.mp ht))
      subst ht1
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hr).2 ε hε)
      have hNpos : (0 : ℝ) < N + 1 := by positivity
      refine ⟨1 / (N + 1), by positivity, fun u hu => ?_⟩
      rw [hγ1]
      by_cases hu1 : (u : ℝ) < 1
      · rw [hγlt u hu1]
        have hd : 1 - (u : ℝ) < 1 / (N + 1) := by
          have h2 : dist (u : ℝ) 1 < 1 / (N + 1) := hu
          rw [Real.dist_eq, abs_lt] at h2
          linarith [h2.1]
        have hpos : 0 < 1 - (u : ℝ) := by linarith
        have hs : (N : ℝ) ≤ (u : ℝ) / (1 - u) := by
          rw [le_div_iff₀ hpos]
          rw [lt_div_iff₀ hNpos] at hd
          nlinarith
        have hfl : N ≤ ⌊(u : ℝ) / (1 - u)⌋₊ := Nat.le_floor hs
        exact lt_of_le_of_lt (hΓclose _) (hN _ hfl)
      · have hu' : u = 1 := Subtype.ext (le_antisymm u.2.2 (not_lt.mp hu1))
        rw [hu', hγ1, dist_self]
        exact hε
  · rw [hγlt 0 (by simp)]
    simp only [Γ, Icc.coe_zero, zero_div, Nat.floor_zero, Nat.cast_zero, sub_zero, hp'0]
  · intro t ht
    have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => ht (Subtype.ext h)
    exact ⟨_, _, hγlt t ht1⟩
theorem subset_closure_component {F : Set ℂ} (φ : Circle ≃ₜ F) {x : ℂ} (hx : x ∉ F) :
    F ⊆ closure (connectedComponentIn Fᶜ x) := by
  obtain ⟨A, B, ⟨-, hcomp, hAf, hBf⟩, -, -⟩ := jordan_complex φ
  rw [← compl_eq_univ_sdiff] at hcomp
  have hx' : connectedComponentIn Fᶜ x ∈ componentsIn Fᶜ := mem_image_of_mem _ hx
  rw [hcomp] at hx'
  rcases hx' with h | h
  · rw [h]
    exact hAf.symm.subset.trans frontier_subset_closure
  · rw [mem_singleton_iff.mp h]
    exact hBf.symm.subset.trans frontier_subset_closure
theorem exists_path_to_boundary {F : Set ℂ} (φ : Circle ≃ₜ F) {x p : ℂ} (hx : x ∉ F) (hp : p ∈ F) :
    ∃ γ : unitInterval → ℂ, Continuous γ ∧ γ 0 = x ∧ γ 1 = p ∧
      ∀ t, t ≠ 1 → γ t ∈ connectedComponentIn Fᶜ x := by
  classical
  set U := connectedComponentIn Fᶜ x with hU
  have hFc := (isCompact_of_oArc φ).isClosed
  have hε : ∀ n : ℕ, (0 : ℝ) < (1 / 2) ^ n := fun n => by positivity
  choose δ hδ hconn using fun n => exists_small_connector φ (hε n)
  let η : ℕ → ℝ := fun n => min (δ n / 2) ((1 / 2) ^ n)
  have hη : ∀ n, 0 < η n := fun n => lt_min (half_pos (hδ n)) (hε n)
  let e : ℕ → ℝ := fun n => Nat.casesOn n (η 0) fun k => min (η k) (η (k + 1))
  have he : ∀ n, 0 < e n := by
    intro n
    cases n with
    | zero => exact hη 0
    | succ k => exact lt_min (hη k) (hη (k + 1))
  have heη : ∀ n, e n ≤ η n := by
    intro n
    cases n with
    | zero => exact le_rfl
    | succ k => exact min_le_right _ _
  have heη' : ∀ n, e (n + 1) ≤ η n := fun n => min_le_left _ _
  have hclosure := subset_closure_component φ hx hp
  choose y hyU hyd using fun n => Metric.mem_closure_iff.mp hclosure (e n) (he n)
  have hUeq : ∀ n, connectedComponentIn Fᶜ (y n) = U := fun n => (connectedComponentIn_eq (hyU n)).symm
  have hyF : ∀ n, y n ∉ F := fun n => connectedComponentIn_subset _ _ (hyU n)
  have hdist : ∀ n, dist (y n) (y (n + 1)) < δ n := by
    intro n
    have h1 := hyd n
    have h2 := hyd (n + 1)
    have h3 := dist_triangle_right (y n) (y (n + 1)) p
    have h4 : η n ≤ δ n / 2 := min_le_left _ _
    rw [dist_comm p] at h1 h2
    linarith [heη n, heη' n]
  have hstep : ∀ n, ∃ q : Path (y n) (y (n + 1)), (∀ t, q t ∈ U) ∧ ∀ t, dist (q t) p ≤ 2 * (1 / 2) ^ n := by
    intro n
    obtain ⟨C, hC, hCF, h1, h2, h3⟩ := hconn n (y n) (y (n + 1)) (hyF n) (hyF (n + 1))
      (by rw [hUeq]; exact hyU (n + 1)) (hdist n)
    obtain ⟨q, hq⟩ := hC.joinedIn _ h1 _ h2
    refine ⟨q, fun t => ?_, fun t => ?_⟩
    · rw [← hUeq n]
      exact hC.isConnected.isPreconnected.subset_connectedComponentIn h1 hCF (hq t)
    · have h4 : dist (q t) (y n) < (1 / 2) ^ n := h3 (hq t)
      have h5 := hyd n
      have h6 : η n ≤ (1 / 2) ^ n := min_le_right _ _
      have h7 := dist_triangle (q t) (y n) p
      rw [dist_comm p] at h5
      linarith [heη n]
  choose q hqU hqd using hstep
  have hxy : y 0 ∈ U := hyU 0
  have hUopen : IsOpen U := isOpen_component hFc x
  have hUpath : IsPathConnected U :=
    hUopen.isConnected_iff_isPathConnected.mp (isConnected_connectedComponentIn_iff.mpr hx)
  obtain ⟨q₀, hq₀⟩ := hUpath.joinedIn x (mem_connectedComponentIn hx) _ hxy
  obtain ⟨B, hB⟩ := (isCompact_range q₀.continuous).isBounded.subset_closedBall p
  let P : ℕ → unitInterval → ℂ := fun n => Nat.casesOn n q₀ fun k => q k
  let r : ℕ → ℝ := fun n => Nat.casesOn n B fun k => 2 * (1 / 2) ^ k
  have hr : Filter.Tendsto r Filter.atTop (𝓝 0) := by
    refine (Filter.tendsto_add_atTop_iff_nat 1).mp ?_
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul (2 : ℝ)
    rw [mul_zero] at h
    exact h
  have hPc : ∀ n, Continuous (P n) := by
    intro n
    cases n with
    | zero => exact q₀.continuous
    | succ k => exact (q k).continuous
  have hlink : ∀ n, P n 1 = P (n + 1) 0 := by
    intro n
    cases n with
    | zero => exact q₀.target.trans (q 0).source.symm
    | succ k => exact (q k).target.trans (q (k + 1)).source.symm
  have hclose : ∀ n t, dist (P n t) p ≤ r n := by
    intro n t
    cases n with
    | zero => exact mem_closedBall.mp (hB ⟨t, rfl⟩)
    | succ k => exact hqd k t
  obtain ⟨γ, hγc, hγ0, hγ1, hγU⟩ := exists_path_of_tendsto hPc hlink hr hclose
  refine ⟨γ, hγc, hγ0.trans q₀.source, hγ1, fun t ht => ?_⟩
  obtain ⟨n, s, hs⟩ := hγU t ht
  rw [hs]
  cases n with
  | zero => exact hq₀ s
  | succ k => exact hqU k s
theorem exists_crossCut {F : Set ℂ} (φ : Circle ≃ₜ F) {x p q : ℂ} (hx : x ∉ F) (hp : p ∈ F)
    (hq : q ∈ F) (hpq : p ≠ q) :
    ∃ e : unitInterval → ℂ, Continuous e ∧ Function.Injective e ∧ e 0 = p ∧ e 1 = q ∧
      ∀ t, t ≠ 0 → t ≠ 1 → e t ∈ connectedComponentIn Fᶜ x := by
  obtain ⟨γ₁, hc₁, h1₀, h1₁, h1U⟩ := exists_path_to_boundary φ hx hp
  obtain ⟨γ₂, hc₂, h2₀, h2₁, h2U⟩ := exists_path_to_boundary φ hx hq
  let P₁ : Path x p := ⟨⟨γ₁, hc₁⟩, h1₀, h1₁⟩
  let P₂ : Path x q := ⟨⟨γ₂, hc₂⟩, h2₀, h2₁⟩
  let P : Path p q := P₁.symm.trans P₂
  obtain ⟨e, hec, hei, he0, he1, her⟩ := exists_arc_of_path P.continuous
    (by rw [P.source, P.target]; exact hpq)
  rw [P.source] at he0
  rw [P.target] at he1
  refine ⟨e, hec, hei, he0, he1, fun t ht0 ht1 => ?_⟩
  have htmem : e t ∈ range P := her ⟨t, rfl⟩
  have hrange : range P = range P₁.symm ∪ range P₂ := Path.trans_range _ _
  have hne0 : e t ≠ p := fun h => ht0 (hei (h.trans he0.symm))
  have hne1 : e t ≠ q := fun h => ht1 (hei (h.trans he1.symm))
  rw [hrange] at htmem
  rcases htmem with ⟨s, hs⟩ | ⟨s, hs⟩
  · have hs' : γ₁ (unitInterval.symm s) = e t := hs
    by_cases h : unitInterval.symm s = 1
    · rw [h, h1₁] at hs'
      exact absurd hs'.symm hne0
    · rw [← hs']
      exact h1U _ h
  · have hs' : γ₂ s = e t := hs
    by_cases h : s = 1
    · rw [h, h2₁] at hs'
      exact absurd hs'.symm hne1
    · rw [← hs']
      exact h2U _ h
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric

def outer (F : Set ℂ) : Set ℂ := {z | z ∉ F ∧ ¬ Bornology.IsBounded (connectedComponentIn Fᶜ z)}
structure IsJordanParts (F : Set ℂ) : Prop where
  isOpen_inner : IsOpen (inner F)
  isOpen_outer : IsOpen (outer F)
  isConnected_inner : IsConnected (inner F)
  isConnected_outer : IsConnected (outer F)
  isBounded_inner : Bornology.IsBounded (inner F)
  not_isBounded_outer : ¬ Bornology.IsBounded (outer F)
  disjoint : Disjoint (inner F) (outer F)
  union_eq : inner F ∪ outer F = Fᶜ
  frontier_inner : frontier (inner F) = F
  frontier_outer : frontier (outer F) = F
  isCompact : IsCompact F
theorem isJordanParts {F : Set ℂ} (φ : Circle ≃ₜ F) : IsJordanParts F := by
  obtain ⟨A, B, ⟨hne, hcomp, hAf, hBf⟩, hAb, hBb⟩ := jordan_complex φ
  rw [← compl_eq_univ_sdiff] at hcomp
  have hFc := isCompact_of_oArc φ
  have hAmem : A ∈ componentsIn Fᶜ := by rw [hcomp]; simp
  have hBmem : B ∈ componentsIn Fᶜ := by rw [hcomp]; simp
  obtain ⟨a, ha, rfl⟩ := hAmem
  obtain ⟨b, hb, rfl⟩ := hBmem
  have hsplit : ∀ z, z ∉ F → connectedComponentIn Fᶜ z = connectedComponentIn Fᶜ a ∨
      connectedComponentIn Fᶜ z = connectedComponentIn Fᶜ b := by
    intro z hz
    have : connectedComponentIn Fᶜ z ∈ componentsIn Fᶜ := mem_image_of_mem _ hz
    rw [hcomp] at this
    exact this
  have hinner : inner F = connectedComponentIn Fᶜ a := by
    ext z
    constructor
    · rintro ⟨hz, hzb⟩
      rcases hsplit z hz with h | h
      · exact h ▸ mem_connectedComponentIn hz
      · exact absurd (h ▸ hzb) hBb
    · intro hz
      have hzF : z ∉ F := connectedComponentIn_subset _ _ hz
      exact ⟨hzF, by rw [← connectedComponentIn_eq hz]; exact hAb⟩
  have houter : outer F = connectedComponentIn Fᶜ b := by
    ext z
    constructor
    · rintro ⟨hz, hzb⟩
      rcases hsplit z hz with h | h
      · exact absurd (h ▸ hAb) hzb
      · exact h ▸ mem_connectedComponentIn hz
    · intro hz
      have hzF : z ∉ F := connectedComponentIn_subset _ _ hz
      exact ⟨hzF, by rw [← connectedComponentIn_eq hz]; exact hBb⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hFc⟩
  · rw [hinner]; exact isOpen_component hFc.isClosed a
  · rw [houter]; exact isOpen_component hFc.isClosed b
  · rw [hinner]; exact isConnected_connectedComponentIn_iff.mpr ha
  · rw [houter]; exact isConnected_connectedComponentIn_iff.mpr hb
  · rw [hinner]; exact hAb
  · rw [houter]; exact hBb
  · exact Set.disjoint_left.mpr fun z h1 h2 => h2.2 h1.2
  · ext z
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hz
      by_cases hb' : Bornology.IsBounded (connectedComponentIn Fᶜ z)
      · exact Or.inl ⟨hz, hb'⟩
      · exact Or.inr ⟨hz, hb'⟩
  · rw [hinner]; exact hAf
  · rw [houter]; exact hBf
namespace IsJordanParts
variable {F : Set ℂ}
theorem inner_subset_compl (_h : IsJordanParts F) : inner F ⊆ Fᶜ := fun _ hz => hz.1
theorem outer_subset_compl (_h : IsJordanParts F) : outer F ⊆ Fᶜ := fun _ hz => hz.1
theorem closure_inner (h : IsJordanParts F) : closure (inner F) = inner F ∪ F := by
  rw [closure_eq_self_union_frontier, h.frontier_inner]
theorem closure_outer (h : IsJordanParts F) : closure (outer F) = outer F ∪ F := by
  rw [closure_eq_self_union_frontier, h.frontier_outer]
theorem isCompact_closure_inner (h : IsJordanParts F) : IsCompact (inner F ∪ F) :=
  h.closure_inner ▸ h.isBounded_inner.isCompact_closure
theorem subset_outer (h : IsJordanParts F) {C : Set ℂ} (hC : IsPreconnected C) (hF : Disjoint C F)
    (hne : (C ∩ outer F).Nonempty) : C ⊆ outer F := by
  have hsub : C ⊆ inner F ∪ outer F := by
    rw [h.union_eq]
    exact fun z hz hzF => Set.disjoint_left.mp hF hz hzF
  have := hC.subset_right_of_subset_union h.isOpen_inner h.isOpen_outer h.disjoint hsub hne
  exact this
theorem subset_inner (h : IsJordanParts F) {C : Set ℂ} (hC : IsPreconnected C) (hF : Disjoint C F)
    (hne : (C ∩ inner F).Nonempty) : C ⊆ inner F := by
  have hsub : C ⊆ inner F ∪ outer F := by
    rw [h.union_eq]
    exact fun z hz hzF => Set.disjoint_left.mp hF hz hzF
  exact hC.subset_left_of_subset_union h.isOpen_inner h.isOpen_outer h.disjoint hsub hne
theorem mem_outer_of_mem_closure (h : IsJordanParts F) {z : ℂ} (hz : z ∈ closure (outer F))
    (hzF : z ∉ F) : z ∈ outer F := by
  rw [h.closure_outer] at hz
  exact hz.resolve_right hzF
end IsJordanParts
structure IsTheta (F F₁ F₂ A₁ A₂ c : Set ℂ) (p q : ℂ) : Prop where
  parts : IsJordanParts F
  parts₁ : IsJordanParts F₁
  parts₂ : IsJordanParts F₂
  eq : F = A₁ ∪ A₂
  eq₁ : F₁ = A₁ ∪ c
  eq₂ : F₂ = A₂ ∪ c
  meet : A₁ ∩ A₂ ⊆ {p, q}
  ends : p ∈ c ∧ q ∈ c
  inside : c \ {p, q} ⊆ inner F
  ends₁ : p ∈ F ∧ q ∈ F
  conn : IsPreconnected c
  ne₁ : (A₁ \ {p, q}).Nonempty
  ne₂ : (A₂ \ {p, q}).Nonempty
namespace IsTheta
variable {F F₁ F₂ A₁ A₂ c : Set ℂ} {p q : ℂ}
theorem symm (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : IsTheta F F₂ F₁ A₂ A₁ c p q where
  parts := h.parts
  parts₁ := h.parts₂
  parts₂ := h.parts₁
  eq := by rw [h.eq, union_comm]
  eq₁ := h.eq₂
  eq₂ := h.eq₁
  meet := by rw [inter_comm]; exact h.meet
  ends := h.ends
  inside := h.inside
  ends₁ := h.ends₁
  conn := h.conn
  ne₁ := h.ne₂
  ne₂ := h.ne₁
theorem c_disjoint_outer (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : Disjoint c (outer F) := by
  refine Set.disjoint_left.mpr fun z hz hzo => ?_
  by_cases hpq : z ∈ ({p, q} : Set ℂ)
  · rcases hpq with rfl | hpq
    · exact hzo.1 h.ends₁.1
    · rw [mem_singleton_iff.mp hpq] at hzo
      exact hzo.1 h.ends₁.2
  · exact Set.disjoint_left.mp h.parts.disjoint (h.inside ⟨hz, hpq⟩) hzo
theorem outer_subset₁ (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : outer F ⊆ outer F₁ := by
  have hdisj : Disjoint (outer F) F₁ := by
    rw [h.eq₁, Set.disjoint_union_right]
    refine ⟨Set.disjoint_left.mpr fun z hz hzA => hz.1 ?_, h.c_disjoint_outer.symm⟩
    rw [h.eq]
    exact Or.inl hzA
  have hsub : outer F ⊆ inner F₁ ∪ outer F₁ := by
    rw [h.parts₁.union_eq]
    exact fun z hz hzF => Set.disjoint_left.mp hdisj hz hzF
  by_contra hcon
  have hin : outer F ⊆ inner F₁ := by
    refine h.parts.isConnected_outer.isPreconnected.subset_left_of_subset_union
      h.parts₁.isOpen_inner h.parts₁.isOpen_outer h.parts₁.disjoint hsub ?_
    obtain ⟨z, hz, hzn⟩ := not_subset.mp hcon
    exact ⟨z, hz, (hsub hz).resolve_right hzn⟩
  exact h.parts.not_isBounded_outer (h.parts₁.isBounded_inner.subset hin)
theorem open_arc_subset_outer (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : A₂ \ {p, q} ⊆ outer F₁ := by
  rintro z ⟨hzA, hz⟩
  have hzF : z ∈ F := by rw [h.eq]; exact Or.inr hzA
  have hcl : z ∈ closure (outer F) := h.parts.frontier_outer.symm ▸ hzF |> frontier_subset_closure
  refine h.parts₁.mem_outer_of_mem_closure (closure_mono h.outer_subset₁ hcl) ?_
  rw [h.eq₁]
  rintro (h1 | h1)
  · exact hz (h.meet ⟨h1, hzA⟩)
  · exact (Set.disjoint_left.mp h.parts.disjoint (h.inside ⟨h1, hz⟩)) (by
      exact absurd hzF ((h.inside ⟨h1, hz⟩).1))
theorem inner_disjoint_F (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : Disjoint (inner F₁) F := by
  refine Set.disjoint_left.mpr fun z hz hzF => ?_
  rw [h.eq] at hzF
  have hzF₁ : z ∉ F₁ := hz.1
  rcases hzF with hzA | hzA
  · exact hzF₁ (h.eq₁ ▸ Or.inl hzA)
  · by_cases hpq : z ∈ ({p, q} : Set ℂ)
    · rcases hpq with rfl | hpq
      · exact hzF₁ (h.eq₁ ▸ Or.inr h.ends.1)
      · rw [mem_singleton_iff.mp hpq] at hzF₁
        exact hzF₁ (h.eq₁ ▸ Or.inr h.ends.2)
    · exact Set.disjoint_left.mp h.parts₁.disjoint hz (h.open_arc_subset_outer ⟨hzA, hpq⟩)
theorem inner_subset₁ (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : inner F₁ ⊆ inner F := by
  intro z hz
  have hzF : z ∉ F := fun hzF => Set.disjoint_left.mp h.inner_disjoint_F hz hzF
  have hzU : z ∈ inner F ∪ outer F := by rw [h.parts.union_eq]; exact hzF
  refine hzU.resolve_right fun hzo => ?_
  exact Set.disjoint_left.mp h.parts₁.disjoint hz (h.outer_subset₁ hzo)
theorem disjoint_inner (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : Disjoint (inner F₁) (inner F₂) := by
  have hsub : inner F₁ ⊆ outer F₂ := by
    obtain ⟨a, ha⟩ := h.ne₁
    have haA : a ∈ A₁ := ha.1
    have hao : a ∈ outer F₂ := h.symm.open_arc_subset_outer ha
    have hfr : a ∈ frontier (inner F₁) := by
      rw [h.parts₁.frontier_inner, h.eq₁]
      exact Or.inl haA
    have hcl : a ∈ closure (inner F₁) := frontier_subset_closure hfr
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.mp hcl _ h.parts₂.isOpen_outer hao
    refine h.parts₂.subset_outer h.parts₁.isConnected_inner.isPreconnected ?_ ⟨z, hz2, hz1⟩
    refine Set.disjoint_left.mpr fun w hw hwF => ?_
    rw [h.eq₂] at hwF
    rcases hwF with hwA | hwc
    · exact Set.disjoint_left.mp h.inner_disjoint_F hw (h.eq ▸ Or.inr hwA)
    · exact hw.1 (h.eq₁ ▸ Or.inr hwc)
  exact Set.disjoint_left.mpr fun z h1 h2 =>
    Set.disjoint_left.mp h.parts₂.disjoint h2 (hsub h1)
theorem inter_eq (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : F₁ ∩ F₂ = c := by
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    rw [h.eq₁] at h1
    rw [h.eq₂] at h2
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · rcases h.meet ⟨h1, h2⟩ with rfl | h3
        · exact h.ends.1
        · rw [mem_singleton_iff.mp h3]
          exact h.ends.2
      · exact h2
    · exact h1
  · intro hz
    exact ⟨h.eq₁ ▸ Or.inr hz, h.eq₂ ▸ Or.inr hz⟩
theorem inner_sdiff (h : IsTheta F F₁ F₂ A₁ A₂ c p q) : inner F \ c = inner F₁ ∪ inner F₂ := by
  ext z
  constructor
  · rintro ⟨hz, hzc⟩
    have hzF : z ∉ F := hz.1
    have hz1 : z ∉ F₁ := by
      rw [h.eq₁]
      rintro (h1 | h1)
      · exact hzF (h.eq ▸ Or.inl h1)
      · exact hzc h1
    have hz2 : z ∉ F₂ := by
      rw [h.eq₂]
      rintro (h1 | h1)
      · exact hzF (h.eq ▸ Or.inr h1)
      · exact hzc h1
    by_contra hcon
    rw [mem_union, not_or] at hcon
    have hzo1 : z ∈ outer F₁ :=
      (show z ∈ inner F₁ ∪ outer F₁ by rw [h.parts₁.union_eq]; exact hz1).resolve_left hcon.1
    have hzo2 : z ∈ outer F₂ :=
      (show z ∈ inner F₂ ∪ outer F₂ by rw [h.parts₂.union_eq]; exact hz2).resolve_left hcon.2
    obtain ⟨w, hw⟩ := h.parts.isConnected_outer.nonempty
    have hw1 := h.outer_subset₁ hw
    have hw2 := h.symm.outer_subset₁ hw
    have hcomp : ∀ {G : Set ℂ}, IsJordanParts G → z ∈ outer G → w ∈ outer G →
        w ∈ connectedComponentIn Gᶜ z := fun hG hz' hw' =>
      hG.isConnected_outer.isPreconnected.subset_connectedComponentIn hz' hG.outer_subset_compl hw'
    have hK : IsPreconnected (F₁ ∩ F₂) := by rw [h.inter_eq]; exact h.conn
    have hunion : F ⊆ F₁ ∪ F₂ := by
      rw [h.eq, h.eq₁, h.eq₂]
      exact union_subset_union subset_union_left subset_union_left
    have hmain := janiszewski h.parts₁.isCompact h.parts₂.isCompact hK
      (fun hh => hh.elim hz1 hz2) (fun hh => hh.elim hw1.1 hw2.1)
      (hcomp h.parts₁ hzo1 hw1) (hcomp h.parts₂ hzo2 hw2)
    have hC : IsPreconnected (connectedComponentIn (F₁ ∪ F₂)ᶜ z) :=
      isPreconnected_connectedComponentIn
    have hdisj : Disjoint (connectedComponentIn (F₁ ∪ F₂)ᶜ z) F :=
      Set.disjoint_left.mpr fun y hy hyF => connectedComponentIn_subset _ _ hy (hunion hyF)
    have hout := h.parts.subset_outer hC hdisj ⟨w, hmain, hw⟩
    exact Set.disjoint_left.mp h.parts.disjoint hz
      (hout (mem_connectedComponentIn fun hh => hh.elim hz1 hz2))
  · rintro (hz | hz)
    · exact ⟨h.inner_subset₁ hz, fun hc => hz.1 (h.eq₁ ▸ Or.inr hc)⟩
    · exact ⟨h.symm.inner_subset₁ hz, fun hc => hz.1 (h.eq₂ ▸ Or.inr hc)⟩
end IsTheta

theorem oArc_of_two_arcs {X : Type} [TopologicalSpace X] [T2Space X] {a b : unitInterval → X}
    (ha : IsArcMap a) (hb : IsArcMap b) (h0 : a 0 = b 0) (h1 : a 1 = b 1)
    (h01 : ∀ s t, a s = b t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) :
    Nonempty (Circle ≃ₜ (range a ∪ range b : Set X)) := by
  classical
  have hbd : ∀ w : Circle, |(w : ℂ).re| ≤ 1 := fun w => by
    have := Complex.abs_re_le_norm (w : ℂ)
    rwa [Circle.norm_coe] at this
  let τ : Circle → unitInterval := fun w => ⟨(1 - (w : ℂ).re) / 2, by
    have := abs_le.mp (hbd w)
    constructor <;> linarith [this.1, this.2]⟩
  have hτ : Continuous τ := by
    refine Continuous.subtype_mk ?_ _
    have : Continuous fun w : Circle => (w : ℂ) := continuous_subtype_val
    exact ((continuous_const.sub (Complex.continuous_re.comp this)).div_const 2)
  let g : Circle → X := fun w => if 0 ≤ (w : ℂ).im then a (τ w) else b (τ w)
  have him : Continuous fun w : Circle => (w : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  have hsq : ∀ w : Circle, (w : ℂ).re * (w : ℂ).re + (w : ℂ).im * (w : ℂ).im = 1 := fun w => by
    have h := Complex.sq_norm (w : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply] at h
    linarith
  have hτ0 : ∀ w : Circle, (w : ℂ).im = 0 → τ w = 0 ∨ τ w = 1 := by
    intro w hw
    have h := hsq w
    rw [hw] at h
    have hfac : ((w : ℂ).re - 1) * ((w : ℂ).re + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h1
    · left
      refine Subtype.ext ?_
      show (1 - (w : ℂ).re) / 2 = 0
      rw [sub_eq_zero.mp h1]
      norm_num
    · right
      refine Subtype.ext ?_
      show (1 - (w : ℂ).re) / 2 = 1
      rw [eq_neg_of_add_eq_zero_left h1]
      norm_num
  have hg : Continuous g := by
    refine Continuous.if_le (ha.1.comp hτ) (hb.1.comp hτ) continuous_const him ?_
    intro w hw
    rcases hτ0 w hw.symm with h | h
    · simp only [Function.comp, h, h0]
    · simp only [Function.comp, h, h1]
  have hre : ∀ {w w' : Circle}, τ w = τ w' → (w : ℂ).re = (w' : ℂ).re := fun {w w'} h => by
    have : (1 - (w : ℂ).re) / 2 = (1 - (w' : ℂ).re) / 2 := congrArg Subtype.val h
    linarith
  have hsame : ∀ {w w' : Circle}, τ w = τ w' → 0 ≤ (w : ℂ).im → 0 ≤ (w' : ℂ).im → w = w' := by
    intro w w' h h1 h2
    have h3 := hre h
    have h4 := hsq w
    have h5 := hsq w'
    rw [h3] at h4
    have h6 : (w : ℂ).im = (w' : ℂ).im := by nlinarith [mul_self_nonneg ((w : ℂ).im - (w' : ℂ).im)]
    exact Circle.ext (Complex.ext h3 h6)
  have hsameneg : ∀ {w w' : Circle}, τ w = τ w' → (w : ℂ).im < 0 → (w' : ℂ).im < 0 → w = w' := by
    intro w w' h h1 h2
    have h3 := hre h
    have h4 := hsq w
    have h5 := hsq w'
    rw [h3] at h4
    have h6 : (w : ℂ).im = (w' : ℂ).im := by nlinarith [mul_self_nonneg ((w : ℂ).im - (w' : ℂ).im)]
    exact Circle.ext (Complex.ext h3 h6)
  have him0 : ∀ {w : Circle}, τ w = 0 ∨ τ w = 1 → (w : ℂ).im = 0 := by
    intro w h
    have h4 := hsq w
    have hre1 : (w : ℂ).re = 1 ∨ (w : ℂ).re = -1 := by
      rcases h with h | h
      · left
        have : (1 - (w : ℂ).re) / 2 = 0 := congrArg Subtype.val h
        linarith
      · right
        have : (1 - (w : ℂ).re) / 2 = 1 := congrArg Subtype.val h
        linarith
    rcases hre1 with h1 | h1 <;> rw [h1] at h4 <;> nlinarith [mul_self_nonneg (w : ℂ).im]
  have hmixed : ∀ {w w' : Circle}, 0 ≤ (w : ℂ).im → (w' : ℂ).im < 0 → a (τ w) = b (τ w') → False := by
    intro w w' h1 h2 h
    rcases h01 _ _ h with ⟨_, h3⟩ | ⟨_, h3⟩
    · exact absurd (him0 (Or.inl h3)) h2.ne
    · exact absurd (him0 (Or.inr h3)) h2.ne
  have hgi : Function.Injective g := by
    intro w w' h
    simp only [g] at h
    by_cases h1 : 0 ≤ (w : ℂ).im <;> by_cases h2 : 0 ≤ (w' : ℂ).im
    · simp only [h1, h2, ite_true] at h
      exact hsame (ha.2 h) h1 h2
    · simp only [h1, h2, ite_true, ite_false] at h
      exact (hmixed h1 (not_le.mp h2) h).elim
    · simp only [h1, h2, ite_true, ite_false] at h
      exact (hmixed h2 (not_le.mp h1) h.symm).elim
    · simp only [h1, h2, ite_false] at h
      exact hsameneg (hb.2 h) (not_le.mp h1) (not_le.mp h2)
  have hrange : range g = range a ∪ range b := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      by_cases h1 : 0 ≤ (w : ℂ).im
      · left
        simp only [g, h1, ite_true]
        exact ⟨_, rfl⟩
      · right
        simp only [g, h1, ite_false]
        exact ⟨_, rfl⟩
    · have hpt : ∀ t : unitInterval, ∃ w : Circle, τ w = t ∧ 0 ≤ (w : ℂ).im ∧
          ∃ w' : Circle, τ w' = t ∧ (w' : ℂ).im ≤ 0 := by
        intro t
        have ht0 := t.2.1
        have ht1 := t.2.2
        set x : ℝ := 1 - 2 * t with hx
        have hx2 : 0 ≤ 1 - x * x := by rw [hx]; nlinarith
        set y := Real.sqrt (1 - x * x) with hy
        have hy2 : y * y = 1 - x * x := Real.mul_self_sqrt hx2
        have hnorm : ∀ s : ℝ, s * s = y * y → ‖(⟨x, s⟩ : ℂ)‖ = 1 := by
          intro s hs
          have h := Complex.sq_norm (⟨x, s⟩ : ℂ)
          rw [Complex.normSq_mk, hs, hy2] at h
          have h3 : ‖(⟨x, s⟩ : ℂ)‖ ^ 2 = 1 ^ 2 := by rw [h]; ring
          exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h3
        have hτt : ∀ (s : ℝ) (hs : ‖(⟨x, s⟩ : ℂ)‖ = 1),
            τ ⟨⟨x, s⟩, mem_sphere_zero_iff_norm.mpr hs⟩ = t := by
          intro s hs
          refine Subtype.ext ?_
          show (1 - x) / 2 = t
          rw [hx]
          ring
        refine ⟨⟨⟨x, y⟩, mem_sphere_zero_iff_norm.mpr (hnorm y rfl)⟩, hτt y (hnorm y rfl),
          Real.sqrt_nonneg _, ⟨⟨x, -y⟩, mem_sphere_zero_iff_norm.mpr (hnorm (-y) (by ring))⟩,
          hτt (-y) (hnorm (-y) (by ring)), ?_⟩
        show -y ≤ 0
        linarith [Real.sqrt_nonneg (1 - x * x)]
      rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · obtain ⟨w, hw, h1, -⟩ := hpt t
        exact ⟨w, by simp only [g, h1, ite_true, hw]⟩
      · obtain ⟨-, -, -, w, hw, hle⟩ := hpt t
        rcases eq_or_lt_of_le hle with h2 | h2
        · refine ⟨w, ?_⟩
          simp only [g, h2, le_refl, ite_true, hw]
          rcases hτ0 w h2 with h3 | h3
          · rw [← hw, h3, h0]
          · rw [← hw, h3, h1]
        · exact ⟨w, by simp only [g, not_le.mpr h2, ite_false, hw]⟩
  have hemb := (hg.isClosedEmbedding hgi).isEmbedding
  exact ⟨hemb.toHomeomorph.trans (Homeomorph.setCongr hrange)⟩
theorem exists_two_arcs {F : Set ℂ} (φ : Circle ≃ₜ F) {p q : ℂ} (hp : p ∈ F) (hq : q ∈ F)
    (hpq : p ≠ q) : ∃ a b : unitInterval → ℂ, IsArcMap a ∧ IsArcMap b ∧ a 0 = p ∧ a 1 = q ∧ b 0 = p ∧ b 1 = q ∧
      range a ∪ range b = F ∧ (∀ s t, a s = b t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) := by
  have hpi := Real.pi_pos
  let t : Circle := φ.symm ⟨p, hp⟩
  let P : ℝ → ℂ := fun r => arcPoint φ t r
  have hPc : Continuous P := (continuous_arcPoint φ).comp (continuous_const.prodMk continuous_id)
  have hP0 : P 0 = p := by simp [P, arcPoint, t]
  have hP2 : P (2 * Real.pi) = p := by simp [P, arcPoint, t, Circle.exp_two_pi]
  have hexp : ∀ z (hz : z ∈ F), ∃ r, 0 ≤ r ∧ r ≤ 2 * Real.pi ∧ P r = z := by
    intro z hz
    obtain ⟨r, h1, h2, h3⟩ := exists_angle_near t (φ.symm ⟨z, hz⟩) 0 le_rfl hpi.le
    refine ⟨r, by simpa using h1, by simpa using h2, ?_⟩
    simp [P, arcPoint, ← h3]
  have hPinj : ∀ r r', 0 ≤ r → r ≤ 2 * Real.pi → 0 ≤ r' → r' ≤ 2 * Real.pi → P r = P r' →
      r = r' ∨ (r = 0 ∧ r' = 2 * Real.pi) ∨ (r = 2 * Real.pi ∧ r' = 0) := by
    intro r r' h1 h2 h3 h4 h
    have h5 : t * Circle.exp r = t * Circle.exp r' := φ.injective (Subtype.ext h)
    have h6 := mul_left_cancel h5
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h6
    have hle : (m : ℝ) * (2 * Real.pi) = r - r' := by linarith
    have hm1 : (m : ℝ) ≤ 1 := by
      by_contra hc
      rw [not_le] at hc
      nlinarith
    have hm2 : (-1 : ℝ) ≤ m := by
      by_contra hc
      rw [not_le] at hc
      nlinarith
    have hm3 : m ≤ 1 := by exact_mod_cast hm1
    have hm4 : -1 ≤ m := by exact_mod_cast hm2
    have hcases : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · right; left
      push_cast at hle
      constructor <;> nlinarith
    · left
      push_cast at hle
      linarith
    · right; right
      push_cast at hle
      constructor <;> nlinarith
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := hexp q hq
  have hθpos : 0 < θ := lt_of_le_of_ne hθ0 fun h => hpq (by rw [← hP0, h, hθ])
  have hθlt : θ < 2 * Real.pi := lt_of_le_of_ne hθ1 fun h => hpq (by rw [← hP2, ← h, hθ])
  have hgap : 0 < 2 * Real.pi - θ := by linarith
  let a : unitInterval → ℂ := fun s => P (θ * s)
  let b : unitInterval → ℂ := fun s => P (2 * Real.pi - (2 * Real.pi - θ) * s)
  have hs0 : ∀ s : unitInterval, 0 ≤ (s : ℝ) ∧ (s : ℝ) ≤ 1 := fun s => ⟨s.2.1, s.2.2⟩
  have hab : ∀ s : unitInterval, 0 ≤ θ * s ∧ θ * s ≤ θ := fun s =>
    ⟨mul_nonneg hθ0 (hs0 s).1, by nlinarith [(hs0 s).2]⟩
  have hbb : ∀ s : unitInterval, θ ≤ 2 * Real.pi - (2 * Real.pi - θ) * s ∧
      2 * Real.pi - (2 * Real.pi - θ) * s ≤ 2 * Real.pi := fun s => by
    constructor <;> nlinarith [(hs0 s).1, (hs0 s).2]
  have hac : IsArcMap a := by
    refine ⟨hPc.comp (continuous_const.mul continuous_subtype_val), fun s s' h => ?_⟩
    rcases hPinj _ _ (hab s).1 (by linarith [(hab s).2]) (hab s').1 (by linarith [(hab s').2]) h with
      h1 | ⟨-, h1⟩ | ⟨h1, -⟩
    · exact Subtype.ext (mul_left_cancel₀ hθpos.ne' h1)
    · linarith [(hab s').2]
    · linarith [(hab s).2]
  have hbc : IsArcMap b := by
    refine ⟨hPc.comp (continuous_const.sub (continuous_const.mul continuous_subtype_val)),
      fun s s' h => ?_⟩
    rcases hPinj _ _ (by linarith [(hbb s).1]) (hbb s).2 (by linarith [(hbb s').1]) (hbb s').2 h with
      h1 | ⟨h1, -⟩ | ⟨-, h1⟩
    · refine Subtype.ext (mul_left_cancel₀ hgap.ne' ?_)
      linarith
    · linarith [(hbb s).1]
    · linarith [(hbb s').1]
  refine ⟨a, b, hac, hbc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [a, Icc.coe_zero, mul_zero, hP0]
  · simp only [a, Icc.coe_one, mul_one, hθ]
  · simp only [b, Icc.coe_zero, mul_zero, sub_zero, hP2]
  · simp only [b, Icc.coe_one, mul_one, sub_sub_cancel, hθ]
  · ext z
    constructor
    · rintro (⟨s, rfl⟩ | ⟨s, rfl⟩) <;> exact (φ _).2
    · intro hz
      obtain ⟨r, h1, h2, rfl⟩ := hexp z hz
      by_cases hr : r ≤ θ
      · left
        refine ⟨⟨r / θ, div_nonneg h1 hθ0, (div_le_one hθpos).mpr hr⟩, ?_⟩
        simp only [a]
        rw [mul_div_cancel₀ _ hθpos.ne']
      · right
        rw [not_le] at hr
        refine ⟨⟨(2 * Real.pi - r) / (2 * Real.pi - θ), div_nonneg (by linarith) hgap.le,
          (div_le_one hgap).mpr (by linarith)⟩, ?_⟩
        simp only [b]
        rw [mul_div_cancel₀ _ hgap.ne']
        congr 1
        ring
  · intro s s' h
    rcases hPinj _ _ (hab s).1 (by linarith [(hab s).2]) (by linarith [(hbb s').1]) (hbb s').2 h with
      h1 | ⟨h1, h2⟩ | ⟨h1, -⟩
    · right
      have h2 := (hab s).2
      have h3 := (hbb s').1
      have h4 : θ * s = θ := by linarith
      have h5 : (2 * Real.pi - θ) * s' = 2 * Real.pi - θ := by linarith
      refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
      · exact mul_left_cancel₀ hθpos.ne' (h4.trans (mul_one θ).symm)
      · exact mul_left_cancel₀ hgap.ne' (h5.trans (mul_one _).symm)
    · left
      refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
      · exact mul_left_cancel₀ hθpos.ne' (h1.trans (mul_zero θ).symm)
      · refine mul_left_cancel₀ hgap.ne' ?_
        show (2 * Real.pi - θ) * (s' : ℝ) = (2 * Real.pi - θ) * 0
        linarith
    · linarith [(hab s).2]
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric

structure IsCut (F : Set ℂ) (a b e : unitInterval → ℂ) : Prop where
  arc_a : IsArcMap a
  arc_b : IsArcMap b
  arc_e : IsArcMap e
  a_zero : a 0 = e 0
  a_one : a 1 = e 1
  b_zero : b 0 = e 0
  b_one : b 1 = e 1
  ne : e 0 ≠ e 1
  union : range a ∪ range b = F
  meet : ∀ s t, a s = b t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)
  inside : ∀ t, t ≠ 0 → t ≠ 1 → e t ∈ inner F
def side (a e : unitInterval → ℂ) : Set ℂ := range a ∪ range e
namespace IsCut
variable {F : Set ℂ} {a b e : unitInterval → ℂ}
theorem symm (h : IsCut F a b e) : IsCut F b a e where
  arc_a := h.arc_b
  arc_b := h.arc_a
  arc_e := h.arc_e
  a_zero := h.b_zero
  a_one := h.b_one
  b_zero := h.a_zero
  b_one := h.a_one
  ne := h.ne
  union := by rw [union_comm]; exact h.union
  meet := fun s t hst => (h.meet t s hst.symm).imp And.symm And.symm
  inside := h.inside
theorem e_notMem (h : IsCut F a b e) {t : unitInterval} (h0 : t ≠ 0) (h1 : t ≠ 1) : e t ∉ F :=
  (h.inside t h0 h1).1
theorem a_mem (h : IsCut F a b e) (s : unitInterval) : a s ∈ F := h.union ▸ Or.inl ⟨s, rfl⟩
theorem b_mem (h : IsCut F a b e) (s : unitInterval) : b s ∈ F := h.union ▸ Or.inr ⟨s, rfl⟩
theorem a_eq_e (h : IsCut F a b e) (s t : unitInterval) (hst : a s = e t) :
    (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := by
  by_cases h0 : t = 0
  · left
    refine ⟨h.arc_a.2 ?_, h0⟩
    rw [hst, h0, h.a_zero]
  · by_cases h1 : t = 1
    · right
      refine ⟨h.arc_a.2 ?_, h1⟩
      rw [hst, h1, h.a_one]
    · exact absurd (hst ▸ h.a_mem s) (h.e_notMem h0 h1)
theorem oArc_side (h : IsCut F a b e) : Nonempty (Circle ≃ₜ side a e) :=
  oArc_of_two_arcs h.arc_a h.arc_e h.a_zero h.a_one h.a_eq_e
theorem isTheta (h : IsCut F a b e) (hF : IsJordanParts F) :
    IsTheta F (side a e) (side b e) (range a) (range b) (range e) (e 0) (e 1) := by
  obtain ⟨φ₁⟩ := h.oArc_side
  obtain ⟨φ₂⟩ := h.symm.oArc_side
  have hmid : (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) ≠ 0 ∧
      (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) ≠ 1 := by
    constructor <;> intro hh <;> have := congrArg Subtype.val hh <;> norm_num at this
  have hcase : ∀ {c : unitInterval → ℂ}, IsArcMap c → c 0 = e 0 → c 1 = e 1 → (range c \ {e 0, e 1}).Nonempty := by
    intro c hc h0 h1
    refine ⟨c ⟨1 / 2, by norm_num, by norm_num⟩, ⟨_, rfl⟩, ?_⟩
    rintro (hh | hh)
    · exact hmid.1 (hc.2 (hh.trans h0.symm))
    · exact hmid.2 (hc.2 (mem_singleton_iff.mp hh |>.trans h1.symm))
  refine ⟨hF, isJordanParts φ₁, isJordanParts φ₂, h.union.symm, rfl, rfl, ?_, ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩, ?_,
    ⟨h.a_zero ▸ h.a_mem 0, h.a_one ▸ h.a_mem 1⟩, ?_, hcase h.arc_a h.a_zero h.a_one,
    hcase h.arc_b h.b_zero h.b_one⟩
  · rintro _ ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
    rcases h.meet s t ht.symm with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl h.a_zero
    · exact Or.inr h.a_one
  · rintro _ ⟨⟨t, rfl⟩, hn⟩
    refine h.inside t (fun h0 => hn (Or.inl (by rw [h0]))) fun h1 => hn (Or.inr (by rw [h1]; rfl))
  · exact isPreconnected_range h.arc_e.1
end IsCut
theorem exists_isCut {F : Set ℂ} (φ : Circle ≃ₜ F) {e : unitInterval → ℂ} (he : IsArcMap e) (hne : e 0 ≠ e 1)
    (h0 : e 0 ∈ F) (h1 : e 1 ∈ F) (hin : ∀ t, t ≠ 0 → t ≠ 1 → e t ∈ inner F) :
    ∃ a b, IsCut F a b e := by
  obtain ⟨a, b, ha, hb, ha0, ha1, hb0, hb1, hu, hm⟩ := exists_two_arcs φ h0 h1 hne
  exact ⟨a, b, ha, hb, he, ha0, ha1, hb0, hb1, hne, hu, hm, hin⟩
inductive CutTree (P : Set ℂ → Prop) : Set ℂ → Prop
  | leaf {F : Set ℂ} : P (inner F) → CutTree P F
  | node {F : Set ℂ} {a b e : unitInterval → ℂ} : IsCut F a b e → CutTree P (side a e) →
      CutTree P (side b e) → CutTree P F
theorem IsCut.inner_side_subset {F : Set ℂ} {a b e : unitInterval → ℂ} (h : IsCut F a b e)
    (hF : IsJordanParts F) : inner (side a e) ⊆ inner F ∧ inner (side b e) ⊆ inner F :=
  ⟨(h.isTheta hF).inner_subset₁, (h.isTheta hF).symm.inner_subset₁⟩
theorem CutTree.strengthen {P Q : Set ℂ → Prop} (hQ : ∀ {U V}, U ⊆ V → Q V → Q U) {F : Set ℂ}
    (ht : CutTree P F) (hF : Nonempty (Circle ≃ₜ F)) (hq : Q (inner F)) :
    CutTree (fun U => Q U ∧ P U) F := by
  induction ht with
  | leaf h => exact .leaf ⟨hq, h⟩
  | @node F a b e hc _ _ ih₁ ih₂ =>
    obtain ⟨φ⟩ := hF
    have hsub := hc.inner_side_subset (isJordanParts φ)
    exact .node hc (ih₁ hc.oArc_side (hQ hsub.1 hq)) (ih₂ hc.symm.oArc_side (hQ hsub.2 hq))
theorem CutTree.bind {P Q : Set ℂ → Prop} (hQ : ∀ {U V}, U ⊆ V → Q V → Q U) {F : Set ℂ}
    (ht : CutTree Q F) (hF : Nonempty (Circle ≃ₜ F))
    (hnext : ∀ G : Set ℂ, Nonempty (Circle ≃ₜ G) → CutTree P G) :
    CutTree (fun U => Q U ∧ P U) F := by
  induction ht with
  | leaf h => exact (hnext _ hF).strengthen hQ hF h
  | @node F a b e hc _ _ ih₁ ih₂ =>
    exact .node hc (ih₁ hc.oArc_side) (ih₂ hc.symm.oArc_side)
theorem CutTree.map {P Q : Set ℂ → Prop} {F : Set ℂ} (ht : CutTree P F)
    (hF : Nonempty (Circle ≃ₜ F))
    (h : ∀ G : Set ℂ, Nonempty (Circle ≃ₜ G) → P (inner G) → Q (inner G)) : CutTree Q F := by
  induction ht with
  | leaf hp => exact .leaf (h _ hF hp)
  | @node F a b e hc _ _ ih₁ ih₂ =>
    exact .node hc (ih₁ hc.oArc_side) (ih₂ hc.symm.oArc_side)
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric Complex
theorem exists_small_arc {F : Set ℂ} (φ : Circle ≃ₜ F) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ F, ∀ v ∈ F, dist u v < δ →
      ∃ A ⊆ F, IsPreconnected A ∧ u ∈ A ∧ v ∈ A ∧ A ⊆ ball u ρ := by
  obtain ⟨η, δ, hη, hηπ, hδ, hnear, hfar⟩ := exists_arc_constants φ hρ
  refine ⟨δ, hδ, fun u hu v hv huv => ?_⟩
  let t : Circle := φ.symm ⟨u, hu⟩
  have hut : arcPoint φ t 0 = u := by simp [arcPoint, t]
  obtain ⟨θ, h1, h2, h3⟩ := exists_angle_near t (φ.symm ⟨v, hv⟩) η hη.le hηπ.le
  have hvθ : arcPoint φ t θ = v := by simp [arcPoint, ← h3]
  have hθ : θ ≤ η := by
    by_contra hc
    have := hfar t θ ⟨(not_le.mp hc).le, h2⟩
    rw [hvθ, hut, dist_comm] at this
    linarith
  have hthetac : Continuous fun θ : ℝ => arcPoint φ t θ :=
    (continuous_arcPoint φ).comp (continuous_const.prodMk continuous_id)
  refine ⟨(fun θ : ℝ => arcPoint φ t θ) '' Icc (-η) η, ?_, isPreconnected_Icc.image _ hthetac.continuousOn,
    ⟨0, ⟨by linarith, hη.le⟩, hut⟩, ⟨θ, ⟨h1, hθ⟩, hvθ⟩, ?_⟩
  · rintro _ ⟨r, -, rfl⟩
    exact (φ _).2
  · rintro _ ⟨r, hr, rfl⟩
    rw [mem_ball, ← hut]
    exact hnear t r (abs_le.mpr hr)
theorem exists_interval_of_mem {V : Set ℝ} (hV : IsOpen V) (hb : Bornology.IsBounded V) {r : ℝ}
    (hr : r ∈ V) : ∃ a b, r ∈ Ioo a b ∧ Ioo a b ⊆ V ∧ a ∉ V ∧ b ∉ V := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  have hout : ∀ x, R < |x| → x ∉ V := fun x hx hxV => by
    have := hR hxV
    rw [mem_closedBall, Real.dist_eq, sub_zero] at this
    linarith
  have hA : IsClosed (Vᶜ ∩ Iic r) := hV.isClosed_compl.inter isClosed_Iic
  have hB : IsClosed (Vᶜ ∩ Ici r) := hV.isClosed_compl.inter isClosed_Ici
  have hRabs : |r| ≤ R := by
    have := hR hr
    rwa [mem_closedBall, Real.dist_eq, sub_zero] at this
  have hRnn : 0 ≤ R := (abs_nonneg r).trans hRabs
  have hneA : (Vᶜ ∩ Iic r).Nonempty := by
    refine ⟨-R - 1, hout _ ?_, ?_⟩
    · rw [abs_of_nonpos (by linarith)]
      linarith
    · have := (abs_le.mp hRabs).1
      show -R - 1 ≤ r
      linarith
  have hneB : (Vᶜ ∩ Ici r).Nonempty := by
    refine ⟨R + 1, hout _ ?_, ?_⟩
    · rw [abs_of_nonneg (by linarith)]
      linarith
    · have := (abs_le.mp hRabs).2
      show r ≤ R + 1
      linarith
  have hbddA : BddAbove (Vᶜ ∩ Iic r) := ⟨r, fun _ h => h.2⟩
  have hbddB : BddBelow (Vᶜ ∩ Ici r) := ⟨r, fun _ h => h.2⟩
  have ha := hA.csSup_mem hneA hbddA
  have hb' := hB.csInf_mem hneB hbddB
  set a := sSup (Vᶜ ∩ Iic r)
  set b := sInf (Vᶜ ∩ Ici r)
  have har : a < r := lt_of_le_of_ne ha.2 fun h => ha.1 (h ▸ hr)
  have hrb : r < b := lt_of_le_of_ne hb'.2 fun h => hb'.1 (h.symm ▸ hr)
  refine ⟨a, b, ⟨har, hrb⟩, fun x hx => ?_, ha.1, hb'.1⟩
  by_contra hn
  rcases le_total x r with h | h
  · exact absurd (le_csSup hbddA ⟨hn, h⟩) (not_le.mpr hx.1)
  · exact absurd (csInf_le hbddB ⟨hn, h⟩) (not_le.mpr hx.2)
theorem interval_unique {V : Set ℝ} {a b c d : ℝ} (h1 : Ioo a b ⊆ V) (h2 : Ioo c d ⊆ V) (ha : a ∉ V)
    (hb : b ∉ V) (hc : c ∉ V) (hd : d ∉ V) {r : ℝ} (hr : r ∈ Ioo a b) (hr' : r ∈ Ioo c d) :
    a = c ∧ b = d := by
  have hac : a = c := by
    rcases lt_trichotomy a c with h | h | h
    · exact absurd (h1 ⟨h, hr'.1.trans hr.2⟩) hc
    · exact h
    · exact absurd (h2 ⟨h, hr.1.trans hr'.2⟩) ha
  have hbd : b = d := by
    rcases lt_trichotomy b d with h | h | h
    · exact absurd (h2 ⟨hr'.1.trans hr.2, h⟩) hb
    · exact h
    · exact absurd (h1 ⟨hr.1.trans hr'.2, h⟩) hd
  exact ⟨hac, hbd⟩
private theorem exp_sub_eq_one {w u v : ℂ} (h1 : w = exp u) (h2 : w = exp v) : exp (u - v) = 1 := by
  rw [exp_sub, ← h1, ← h2]
  exact div_self (h1 ▸ exp_ne_zero u)
private theorem two_pi_le_norm {u : ℂ} (h : exp u = 1) (hne : u ≠ 0) : 2 * Real.pi ≤ ‖u‖ := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hne (by simpa using hk)
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    have : 1 ≤ |k| := Int.one_le_abs hk0
    exact_mod_cast this
  rw [hk, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_intCast, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
  nlinarith [Real.pi_pos]
theorem no_cross {F : Set ℂ} (φ : Circle ≃ₜ F) {ρ δ : ℝ} (hρ : 0 < ρ) (hδρ : δ ≤ ρ)
    (hsmall : ∀ u ∈ F, ∀ v ∈ F, dist u v < δ →
      ∃ A ⊆ F, IsPreconnected A ∧ u ∈ A ∧ v ∈ A ∧ A ⊆ ball u ρ)
    {ι : ℝ → ℂ} (hι : Isometry ι) {ℓ : ℂ → ℝ} (hℓ : Continuous ℓ) {t : ℝ}
    (hline : ∀ z, ℓ z = t → z ∈ range ι) (hℓι : ∀ r, ℓ (ι r) = t)
    (hlip : ∀ z r, |ℓ z - t| ≤ dist z (ι r)) {G : Set ℂ} (hG : IsPreconnected G)
    (hGW : G ⊆ inner F)
    (hlong : ∀ a b, Ioo a b ⊆ ι ⁻¹' inner F → ι a ∉ inner F → ι b ∉ inner F → δ ≤ b - a →
      ∀ r ∈ Ioo a b, ι r ∉ G)
    {y₁ y₂ : ℂ} (hy₁ : y₁ ∈ G) (hy₂ : y₂ ∈ G) (h1 : ℓ y₁ < t - ρ) (h2 : t + ρ < ℓ y₂) : False := by
  classical
  have J := isJordanParts φ
  set W := inner F with hW
  have hWo : IsOpen W := J.isOpen_inner
  have hιc := hι.continuous
  have hιi := hι.injective
  obtain ⟨R, hR⟩ := J.isCompact_closure_inner.isBounded.subset_ball 0
  have hRW : ∀ z ∈ W, ‖z‖ < R := fun z hz => mem_ball_zero_iff.mp (hR (Or.inl hz))
  have hRF : ∀ z ∈ F, ‖z‖ < R := fun z hz => mem_ball_zero_iff.mp (hR (Or.inr hz))
  have hdistι : ∀ r s, dist (ι r) (ι s) = |r - s| := fun r s => by
    rw [hι.dist_eq, Real.dist_eq]
  have hnorm_le : ∀ r, ‖ι r‖ ≤ ‖ι 0‖ + |r| := fun r => by
    have h := norm_sub_norm_le (ι r) (ι 0)
    rw [← dist_eq_norm, hdistι, sub_zero] at h
    linarith
  have hnorm_ge : ∀ r, |r| ≤ ‖ι r‖ + ‖ι 0‖ := fun r => by
    have h := norm_sub_le (ι r) (ι 0)
    rw [← dist_eq_norm, hdistι, sub_zero] at h
    exact h
  have hR0 : 0 ≤ R := by
    obtain ⟨z, hz⟩ := J.isConnected_inner.nonempty
    exact (norm_nonneg z).trans (hRW z hz).le
  set N := R + ‖ι 0‖ + 1 with hN
  have hNpos : 0 < N := by positivity
  set R' := ‖ι 0‖ + N + R with hR'
  set V := ι ⁻¹' W with hV
  have hVo : IsOpen V := hWo.preimage hιc
  have hVb : Bornology.IsBounded V := by
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := N)).subset fun r hr => ?_
    have h3 := hRW _ hr
    have h4 := hnorm_ge r
    rw [mem_closedBall, Real.dist_eq, sub_zero]
    linarith
  let Z : Set ℝ := {r | r ∈ V ∧ ∃ a b, r ∈ Ioo a b ∧ Ioo a b ⊆ V ∧ a ∉ V ∧ b ∉ V ∧ δ ≤ b - a}
  let E : Set ℝ := Vᶜ ∪ Z
  have hEc : IsClosed E := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro r hr
    have hrV : r ∈ V := by
      by_contra hn
      exact hr (Or.inl hn)
    have hrZ : r ∉ Z := fun h => hr (Or.inr h)
    obtain ⟨a, b, hab, hsub, ha, hb⟩ := exists_interval_of_mem hVo hVb hrV
    refine Filter.mem_of_superset (isOpen_Ioo.mem_nhds hab) fun r' hr' hE => ?_
    rcases hE with hE | ⟨hr'V, c, d, hcd, hsub', hc, hd, hl⟩
    · exact hE (hsub hr')
    · obtain ⟨rfl, rfl⟩ := interval_unique hsub hsub' ha hb hc hd hr' hcd
      exact hrZ ⟨hrV, _, _, hab, hsub, ha, hb, hl⟩
  set Q := Icc (-N) N with hQ
  set P := E ∩ Q with hP
  have hPc : IsCompact P := isCompact_Icc.inter_left hEc
  set B := closedBall (0 : ℂ) R' with hB
  set K := (Wᶜ ∩ B) ∪ ι '' P with hK
  have hKc : IsCompact K :=
    ((isCompact_closedBall (0 : ℂ) R').inter_left hWo.isClosed_compl).union (hPc.image hιc)
  have hGK : G ⊆ Kᶜ := by
    rintro z hz (h | ⟨r, hr, rfl⟩)
    · exact h.1 (hGW hz)
    · rcases hr.1 with h | ⟨hrV, a, b, hab, hsub, ha, hb, hl⟩
      · exact h (hGW hz)
      · exact hlong a b hsub ha hb hl r hab hz
  have hcomp : y₂ ∈ connectedComponentIn Kᶜ y₁ := hG.subset_connectedComponentIn hy₁ hGK hy₂
  obtain ⟨l, hlc, hl⟩ := hasLogOn_div_of_same_component hKc.isClosed (hGK hy₁) hcomp
  let f : ℂ → ℂ := fun z => (z - y₂) / (z - y₁)
  have hy₁L : ∀ r, ι r ≠ y₁ := fun r h => by
    have := hℓι r
    rw [h] at this
    linarith
  have hy₂L : ∀ r, ι r ≠ y₂ := fun r h => by
    have := hℓι r
    rw [h] at this
    linarith
  have hfι : HasLogOn (univ : Set ℝ) fun r => f (ι r) := by
    refine hasLogOn_univ_of_ne_zero ?_ fun r => ?_
    · exact (hιc.sub continuous_const).div (hιc.sub continuous_const)
        fun r => sub_ne_zero.mpr (hy₁L r)
    · exact div_ne_zero (sub_ne_zero.mpr (hy₂L r)) (sub_ne_zero.mpr (hy₁L r))
  set I := ι '' Q with hI
  have hIc : IsCompact I := isCompact_Icc.image hιc
  obtain ⟨g, hgc, hg⟩ : HasLogOn I f :=
    hasLogOn_image isCompact_Icc hιc.continuousOn hιi.injOn (hfι.mono (subset_univ _))
  have hPK : ∀ r ∈ P, ι r ∈ K := fun r hr => Or.inr ⟨r, hr, rfl⟩
  have hPI : ∀ r ∈ P, ι r ∈ I := fun r hr => ⟨r, hr.2, rfl⟩
  let n : ℝ → ℂ := fun r => l (ι r) - g (ι r)
  have hnc : ContinuousOn n P := by
    refine ContinuousOn.sub ?_ ?_
    · exact hlc.comp hιc.continuousOn hPK
    · exact hgc.comp hιc.continuousOn hPI
  have hnexp : ∀ r ∈ P, exp (n r) = 1 := fun r hr => exp_sub_eq_one (hl _ (hPK r hr)) (hg _ (hPI r hr))
  have hstart : -N ∈ P := by
    refine ⟨Or.inl fun h => ?_, ⟨le_rfl, by linarith⟩⟩
    have h3 := hRW _ h
    have h4 := hnorm_ge (-N)
    rw [abs_neg, abs_of_pos hNpos] at h4
    linarith
  set n₀ := n (-N) with hn₀
  have hconst : ∀ r ∈ P, n r = n₀ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨r₂, hr₂, hne⟩ := hcon
    let d : ℝ → ℝ := fun r => ‖n r - n₀‖
    have hdc : ContinuousOn d P := (hnc.sub continuousOn_const).norm
    have hP₁ : IsClosed (P ∩ d ⁻¹' Iic 0) := hdc.preimage_isClosed_of_isClosed hPc.isClosed isClosed_Iic
    have hP₂ : IsClosed (P ∩ d ⁻¹' Ici (2 * Real.pi)) :=
      hdc.preimage_isClosed_of_isClosed hPc.isClosed isClosed_Ici
    have hcase : ∀ r ∈ P, r ∈ d ⁻¹' Iic 0 ∨ r ∈ d ⁻¹' Ici (2 * Real.pi) := by
      intro r hr
      by_cases h : n r = n₀
      · left
        show ‖n r - n₀‖ ≤ 0
        rw [h, sub_self, norm_zero]
      · right
        refine two_pi_le_norm ?_ (sub_ne_zero.mpr h)
        rw [exp_sub, hnexp r hr, hnexp _ hstart, div_one]
    have hd₀ : (-N) ∈ d ⁻¹' Iic 0 := by
      show ‖n (-N) - n₀‖ ≤ 0
      rw [← hn₀, sub_self, norm_zero]
    have hd₂ : r₂ ∈ d ⁻¹' Ici (2 * Real.pi) := by
      refine (hcase r₂ hr₂).resolve_left fun h => hne ?_
      have : ‖n r₂ - n₀‖ ≤ 0 := h
      exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
    have hdisj : ∀ r, r ∈ d ⁻¹' Iic 0 → r ∈ d ⁻¹' Ici (2 * Real.pi) → False := by
      intro r h1' h2'
      have h3 : d r ≤ 0 := h1'
      have h4 : 2 * Real.pi ≤ d r := h2'
      linarith [Real.pi_pos]
    obtain ⟨u, hu, humax⟩ := ((hPc.of_isClosed_subset hP₁ inter_subset_left).inter_right
      (isClosed_Iic (a := r₂))).exists_isGreatest ⟨-N, ⟨hstart, hd₀⟩, hr₂.2.1⟩
    obtain ⟨v, hv, hvmin⟩ := ((hPc.of_isClosed_subset hP₂ inter_subset_left).inter_right
      (isClosed_Ici (a := u))).exists_isLeast ⟨r₂, ⟨hr₂, hd₂⟩, hu.2⟩
    have huv : u < v := lt_of_le_of_ne hv.2 fun h => hdisj u hu.1.2 (h ▸ hv.1.2)
    have hgapP : ∀ r ∈ Ioo u v, r ∉ P := by
      intro r hr hrP
      rcases hcase r hrP with h | h
      · exact absurd (humax ⟨⟨hrP, h⟩, (hr.2.le.trans (hvmin ⟨⟨hr₂, hd₂⟩, hu.2⟩))⟩) (not_le.mpr hr.1)
      · exact absurd (hvmin ⟨⟨hrP, h⟩, hr.1.le⟩) (not_le.mpr hr.2)
    have huQ : u ∈ Q := hu.1.1.2
    have hvQ : v ∈ Q := hv.1.1.2
    have hgapV : ∀ r ∈ Ioo u v, r ∈ V ∧ r ∉ Z := by
      intro r hr
      have hrQ : r ∈ Q := ⟨huQ.1.trans hr.1.le, hr.2.le.trans hvQ.2⟩
      have hrE : r ∉ E := fun h => hgapP r hr ⟨h, hrQ⟩
      constructor
      · by_contra hn
        exact hrE (Or.inl hn)
      · exact fun h => hrE (Or.inr h)
    have hsub : Ioo u v ⊆ V := fun r hr => (hgapV r hr).1
    have huV : u ∉ V := by
      intro huV
      rcases hu.1.1.1 with h | ⟨-, c, e, hce, hs, hc, he, hl⟩
      · exact h huV
      · obtain ⟨r, hr⟩ := exists_between (lt_min huv hce.2)
        have hrIoo : r ∈ Ioo u v := ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_left _ _)⟩
        have hrce : r ∈ Ioo c e := ⟨hce.1.trans hr.1, lt_of_lt_of_le hr.2 (min_le_right _ _)⟩
        exact (hgapV r hrIoo).2 ⟨hs hrce, c, e, hrce, hs, hc, he, hl⟩
    have hvV : v ∉ V := by
      intro hvV
      rcases hv.1.1.1 with h | ⟨-, c, e, hce, hs, hc, he, hl⟩
      · exact h hvV
      · obtain ⟨r, hr⟩ := exists_between (max_lt huv hce.1)
        have hrIoo : r ∈ Ioo u v := ⟨lt_of_le_of_lt (le_max_left _ _) hr.1, hr.2⟩
        have hrce : r ∈ Ioo c e := ⟨lt_of_le_of_lt (le_max_right _ _) hr.1, hr.2.trans hce.2⟩
        exact (hgapV r hrIoo).2 ⟨hs hrce, c, e, hrce, hs, hc, he, hl⟩
    have hshort : v - u < δ := by
      by_contra hc
      rw [not_lt] at hc
      obtain ⟨r, hr⟩ := exists_between huv
      exact (hgapV r hr).2 ⟨hsub hr, u, v, hr, hsub, huV, hvV, hc⟩
    have hend : ∀ x ∈ Icc u v, x ∉ V → ι x ∈ F := by
      intro x hx hxV
      have h3 : ι x ∈ closure (ι '' Ioo u v) := by
        have h4 : x ∈ closure (Ioo u v) := by rw [closure_Ioo huv.ne]; exact hx
        exact image_closure_subset_closure_image hιc ⟨x, h4, rfl⟩
      have h5 : ι '' Ioo u v ⊆ W := by
        rintro _ ⟨r, hr, rfl⟩
        exact hsub hr
      have h6 := closure_mono h5 h3
      rw [hW, J.closure_inner] at h6
      exact h6.resolve_left hxV
    have huF := hend u ⟨le_rfl, huv.le⟩ huV
    have hvF := hend v ⟨huv.le, le_rfl⟩ hvV
    have hduv : dist (ι u) (ι v) < δ := by
      rw [hdistι, abs_sub_comm, abs_of_pos (by linarith)]
      exact hshort
    obtain ⟨A, hAF, hApre, huA, hvA, hAball⟩ := hsmall _ huF _ hvF hduv
    set D := closedBall (ι u) ρ with hD
    have hyD : ∀ y, ρ < |ℓ y - t| → y ∉ D := by
      intro y hy hyD
      have h3 := hlip y u
      have h4 : dist y (ι u) ≤ ρ := hyD
      linarith
    have hy₁D : y₁ ∉ D := hyD _ (by rw [abs_of_neg (by linarith)]; linarith)
    have hy₂D : y₂ ∉ D := hyD _ (by rw [abs_of_pos (by linarith)]; linarith)
    obtain ⟨lD, hlDc, hlD⟩ := hasLogOn_closedBall (f := f) hρ.le
      (ContinuousOn.div (continuousOn_id.sub continuousOn_const)
        (continuousOn_id.sub continuousOn_const) fun z hz => sub_ne_zero.mpr fun e => hy₁D (e ▸ hz))
      (fun z hz => div_ne_zero (sub_ne_zero.mpr fun e => hy₂D (e ▸ hz))
        (sub_ne_zero.mpr fun e => hy₁D (e ▸ hz)))
    have hAD : A ⊆ D := fun z hz => ball_subset_closedBall (hAball hz)
    have hFK : ∀ z ∈ F, z ∈ K := fun z hz => Or.inl ⟨hz |> fun hz' hzW => hzW.1 hz', by
      refine mem_closedBall_zero_iff.mpr ?_
      have := hRF z hz
      have h0 := norm_nonneg (ι 0)
      linarith⟩
    have hAK : A ⊆ K := fun z hz => hFK z (hAF hz)
    have hval1 : l (ι v) - lD (ι v) = l (ι u) - lD (ι u) :=
      eq_of_exp_eq_one hApre ((hlc.mono hAK).sub (hlDc.mono hAD))
        (fun z hz => exp_sub_eq_one (hl z (hAK hz)) (hlD z (hAD hz))) hvA huA
    let S := ι '' Icc u v
    have hSpre : IsPreconnected S := isPreconnected_Icc.image _ hιc.continuousOn
    have hSI : S ⊆ I := by
      rintro _ ⟨r, hr, rfl⟩
      exact ⟨r, ⟨huQ.1.trans hr.1, hr.2.trans hvQ.2⟩, rfl⟩
    have hSD : S ⊆ D := by
      rintro _ ⟨r, hr, rfl⟩
      rw [hD, mem_closedBall, hdistι, abs_of_nonneg (by linarith [hr.1])]
      linarith [hr.2]
    have hval2 : g (ι v) - lD (ι v) = g (ι u) - lD (ι u) :=
      eq_of_exp_eq_one hSpre ((hgc.mono hSI).sub (hlDc.mono hSD))
        (fun z hz => exp_sub_eq_one (hg z (hSI hz)) (hlD z (hSD hz)))
        ⟨v, ⟨huv.le, le_rfl⟩, rfl⟩ ⟨u, ⟨le_rfl, huv.le⟩, rfl⟩
    have hnuv : n v = n u := by
      simp only [n]
      linear_combination hval1 - hval2
    have hdv : d v = d u := by simp only [d, hnuv]
    exact hdisj u hu.1.2 (by
      have : d u ∈ Ici (2 * Real.pi) := hdv ▸ hv.1.2
      exact this)
  have hlog : HasLogOn (K ∪ I) f := by
    refine hasLogOn_union (gA := l) (gB := fun z => g z + n₀) hKc.isClosed hIc.isClosed hlc
      (hgc.add continuousOn_const) hl (fun z hz => ?_) ?_
    · rw [exp_add, show exp n₀ = 1 from hnexp _ hstart, mul_one]
      exact hg z hz
    · rintro _ ⟨hzK, r, hrQ, rfl⟩
      have hrP : r ∈ P := by
        refine ⟨?_, hrQ⟩
        rcases hzK with h | ⟨r', hr', he⟩
        · exact Or.inl h.1
        · rw [← hιi he]
          exact hr'.1
      have := hconst r hrP
      simp only [n] at this
      linear_combination this
  have hUc : IsCompact (K ∪ I) := hKc.union hIc
  have hy₁U : y₁ ∉ K ∪ I := by
    rintro (h | ⟨r, -, h⟩)
    · exact hGK hy₁ h
    · exact hy₁L r h
  have hy₂U : y₂ ∉ K ∪ I := by
    rintro (h | ⟨r, -, h⟩)
    · exact hGK hy₂ h
    · exact hy₂L r h
  have heq := component_eq_of_hasLogOn hUc hy₁U hy₂U (hlog.inv.congr fun z _ => by simp only [f, inv_div])
  have hin₂ : y₂ ∈ connectedComponentIn (K ∪ I)ᶜ y₁ := heq ▸ mem_connectedComponentIn hy₂U
  have hin₁ : y₁ ∈ connectedComponentIn (K ∪ I)ᶜ y₁ := mem_connectedComponentIn hy₁U
  have hCpre : IsPreconnected (connectedComponentIn (K ∪ I)ᶜ y₁) := isPreconnected_connectedComponentIn
  have hsph : ∀ z, ‖z‖ = R → z ∈ K := fun z hz => Or.inl ⟨fun hzW => (hRW z hzW).ne hz, by
    refine mem_closedBall_zero_iff.mpr ?_
    rw [hz]
    linarith [norm_nonneg (ι 0)]⟩
  have hCball : ∀ z ∈ connectedComponentIn (K ∪ I)ᶜ y₁, ‖z‖ < R := by
    intro z hz
    by_contra hc
    obtain ⟨w, hw1, hw2⟩ := inter_frontier_nonempty_of_isPreconnected (U := ball (0 : ℂ) R) hCpre
      ⟨y₁, hin₁, mem_ball_zero_iff.mpr (hRW _ (hGW hy₁))⟩
      ⟨z, hz, fun h => hc (mem_ball_zero_iff.mp h)⟩
    have hwn : ‖w‖ = R := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hw2)
    exact connectedComponentIn_subset _ _ hw1 (Or.inl (hsph w hwn))
  obtain ⟨w, hw1, hw2⟩ := inter_frontier_nonempty_of_isPreconnected (U := {z | ℓ z < t}) hCpre
    ⟨y₁, hin₁, show ℓ y₁ < t by linarith⟩ ⟨y₂, hin₂, fun h => by
      have : ℓ y₂ < t := h
      linarith⟩
  have hwt : ℓ w = t := frontier_lt_subset_eq hℓ continuous_const hw2
  obtain ⟨r, rfl⟩ := hline w hwt
  have hrN : |r| ≤ N := by
    have h3 := hCball _ hw1
    have h4 := hnorm_ge r
    linarith
  exact connectedComponentIn_subset _ _ hw1 (Or.inr ⟨r, abs_le.mp hrN, rfl⟩)
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric Complex
theorem tree_segments {ι : ℝ → ℂ} (hι : Isometry ι) (L : List (ℝ × ℝ)) :
    ∀ G : Set ℂ, Nonempty (Circle ≃ₜ G) → (∀ x ∈ L, x.1 < x.2) →
      L.Pairwise (fun x y => Disjoint (Ioo x.1 x.2) (Ioo y.1 y.2)) →
      (∀ x ∈ L, ι x.1 ∉ inner G ∧ ι x.2 ∉ inner G) →
      (∀ x ∈ L, ι '' Ioo x.1 x.2 ⊆ inner G ∨ Disjoint (ι '' Ioo x.1 x.2) (inner G)) →
      CutTree (fun U => ∀ x ∈ L, Disjoint (ι '' Ioo x.1 x.2) U) G := by
  induction L with
  | nil =>
    intro G _ _ _ _ _
    exact .leaf (by simp)
  | cons x L ih =>
    intro G hG hlt hpair hend hside
    obtain ⟨φ⟩ := id hG
    have J := isJordanParts φ
    have hanti : ∀ {U V : Set ℂ}, U ⊆ V → Disjoint (ι '' Ioo x.1 x.2) V →
        Disjoint (ι '' Ioo x.1 x.2) U := fun h hd => hd.mono_right h
    have hmap : ∀ {H : Set ℂ}, Nonempty (Circle ≃ₜ H) →
        CutTree (fun U => Disjoint (ι '' Ioo x.1 x.2) U ∧ ∀ y ∈ L, Disjoint (ι '' Ioo y.1 y.2) U) H →
        CutTree (fun U => ∀ y ∈ x :: L, Disjoint (ι '' Ioo y.1 y.2) U) H := fun hH t =>
      t.map hH fun H' _ hp y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hp.1
        · exact hp.2 y hy
    have hxlt := hlt x (List.mem_cons_self)
    have hrest : ∀ y ∈ L, y ∈ x :: L := fun y hy => List.mem_cons_of_mem _ hy
    obtain ⟨hpx, hpL⟩ := List.pairwise_cons.mp hpair
    rcases hside x List.mem_cons_self with hin | hout
    · 
      let e : unitInterval → ℂ := fun s => ι (x.1 + (x.2 - x.1) * s)
      have hgap : 0 < x.2 - x.1 := by linarith [hxlt]
      have hec : Continuous e := hι.continuous.comp (by fun_prop)
      have hei : Function.Injective e := fun s s' h => by
        have h1 := hι.injective h
        exact Subtype.ext (mul_left_cancel₀ hgap.ne' (add_left_cancel h1))
      have he0 : e 0 = ι x.1 := by simp [e]
      have he1 : e 1 = ι x.2 := by simp [e]
      have hmemIcc : ∀ s : unitInterval, x.1 + (x.2 - x.1) * s ∈ Icc x.1 x.2 := fun s => by
        have h0 : 0 ≤ (s : ℝ) := s.2.1
        have h1 : (s : ℝ) ≤ 1 := s.2.2
        constructor <;> nlinarith
      have hrange : range e = ι '' Icc x.1 x.2 := by
        ext z
        constructor
        · rintro ⟨s, rfl⟩
          exact ⟨_, hmemIcc s, rfl⟩
        · rintro ⟨r, hr, rfl⟩
          refine ⟨⟨(r - x.1) / (x.2 - x.1), div_nonneg (by linarith [hr.1]) hgap.le,
            (div_le_one hgap).mpr (by linarith [hr.2])⟩, ?_⟩
          simp only [e]
          rw [mul_div_cancel₀ _ hgap.ne']
          congr 1
          ring
      have hend' : ∀ r ∈ Icc x.1 x.2, ι r ∉ inner G → ι r ∈ G := by
        intro r hr hrn
        have h3 : ι r ∈ closure (ι '' Ioo x.1 x.2) := by
          have h4 : r ∈ closure (Ioo x.1 x.2) := by rw [closure_Ioo hxlt.ne]; exact hr
          exact image_closure_subset_closure_image hι.continuous ⟨r, h4, rfl⟩
        have h6 := closure_mono hin h3
        rw [J.closure_inner] at h6
        exact h6.resolve_left hrn
      have hx12 := hend x List.mem_cons_self
      have h0G : e 0 ∈ G := he0 ▸ hend' _ ⟨le_rfl, hxlt.le⟩ hx12.1
      have h1G : e 1 ∈ G := he1 ▸ hend' _ ⟨hxlt.le, le_rfl⟩ hx12.2
      have hne : e 0 ≠ e 1 := fun h => by
        have := hei h
        exact absurd (congrArg Subtype.val this) (by simp)
      have hinside : ∀ s, s ≠ 0 → s ≠ 1 → e s ∈ inner G := by
        intro s h0 h1
        have h0' : (0 : ℝ) < s := lt_of_le_of_ne s.2.1 fun h => h0 (Subtype.ext h.symm)
        have h1' : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 fun h => h1 (Subtype.ext h)
        refine hin ⟨_, ⟨?_, ?_⟩, rfl⟩ <;> nlinarith
      obtain ⟨a, b, hc⟩ := exists_isCut φ ⟨hec, hei⟩ hne h0G h1G hinside
      have hT := hc.isTheta J
      have hsplit : ∀ y ∈ L, ι '' Ioo y.1 y.2 ⊆ inner G →
          ι '' Ioo y.1 y.2 ⊆ inner (side a e) ∨ ι '' Ioo y.1 y.2 ⊆ inner (side b e) := by
        intro y hy hyin
        have hdisj : Disjoint (ι '' Ioo y.1 y.2) (range e) := by
          rw [hrange]
          refine Set.disjoint_left.mpr ?_
          rintro _ ⟨r, hr, rfl⟩ ⟨r', hr', he⟩
          have hrr : r' = r := hι.injective he
          subst hrr
          rcases eq_or_lt_of_le hr'.1 with h | h
          · exact hx12.1 (h ▸ hyin ⟨_, hr, rfl⟩)
          · rcases eq_or_lt_of_le hr'.2 with h' | h'
            · exact hx12.2 (h' ▸ hyin ⟨_, hr, rfl⟩)
            · exact Set.disjoint_left.mp (hpx y hy) ⟨h, h'⟩ hr
        have hsub : ι '' Ioo y.1 y.2 ⊆ inner (side a e) ∪ inner (side b e) := by
          rw [← hT.inner_sdiff]
          exact fun z hz => ⟨hyin hz, Set.disjoint_left.mp hdisj hz⟩
        have hpre : IsPreconnected (ι '' Ioo y.1 y.2) :=
          isPreconnected_Ioo.image _ hι.continuous.continuousOn
        have hJa := hT.parts₁
        have hJb := hT.parts₂
        by_cases hemp : (ι '' Ioo y.1 y.2 ∩ inner (side a e)).Nonempty
        · exact Or.inl (hpre.subset_left_of_subset_union hJa.isOpen_inner hJb.isOpen_inner
            hT.disjoint_inner hsub hemp)
        · right
          intro z hz
          exact (hsub hz).resolve_left fun hz' => hemp ⟨z, hz, hz'⟩
      have hchild : ∀ {c : unitInterval → ℂ} {d : unitInterval → ℂ}, IsCut G c d e →
          (∀ y ∈ L, ι '' Ioo y.1 y.2 ⊆ inner G → ι '' Ioo y.1 y.2 ⊆ inner (side c e) ∨
            ι '' Ioo y.1 y.2 ⊆ inner (side d e)) →
          (Disjoint (inner (side c e)) (inner (side d e))) →
          CutTree (fun U => ∀ y ∈ x :: L, Disjoint (ι '' Ioo y.1 y.2) U) (side c e) := by
        intro c d hcd hsp hdj
        have hsub' := (hcd.inner_side_subset J).1
        have hoa := hcd.oArc_side
        have ht := ih (side c e) hoa (fun y hy => hlt y (hrest y hy)) hpL
          (fun y hy => ⟨fun h => (hend y (hrest y hy)).1 (hsub' h),
            fun h => (hend y (hrest y hy)).2 (hsub' h)⟩)
          (fun y hy => by
            rcases hside y (hrest y hy) with h | h
            · rcases hsp y hy h with h' | h'
              · exact Or.inl h'
              · right
                exact (Set.disjoint_of_subset_left h' hdj.symm)
            · exact Or.inr (h.mono_right hsub'))
        refine hmap hoa (ht.strengthen hanti hoa ?_)
        refine Set.disjoint_left.mpr fun z hz hzin => ?_
        have hzr : z ∈ range e := by
          rw [hrange]
          obtain ⟨r, hr, rfl⟩ := hz
          exact ⟨r, ⟨hr.1.le, hr.2.le⟩, rfl⟩
        exact hzin.1 (Or.inr hzr)
      refine .node hc (hchild hc hsplit hT.disjoint_inner)
        (hchild hc.symm (fun y hy h => (hsplit y hy h).symm) hT.disjoint_inner.symm)
    · have ht := ih G hG (fun y hy => hlt y (hrest y hy)) hpL (fun y hy => hend y (hrest y hy))
        (fun y hy => hside y (hrest y hy))
      exact hmap hG (ht.strengthen hanti hG hout)
theorem line_tree {F : Set ℂ} (φ : Circle ≃ₜ F) {ρ : ℝ} (hρ : 0 < ρ) {ι : ℝ → ℂ} (hι : Isometry ι)
    {ℓ : ℂ → ℝ} (hℓ : Continuous ℓ) {t : ℝ} (hline : ∀ z, ℓ z = t → z ∈ range ι)
    (hℓι : ∀ r, ℓ (ι r) = t) (hlip : ∀ z r, |ℓ z - t| ≤ dist z (ι r)) :
    CutTree (fun U => ∀ y₁ ∈ U, ∀ y₂ ∈ U, ℓ y₁ < t - ρ → ℓ y₂ ≤ t + ρ) F := by
  classical
  have J := isJordanParts φ
  obtain ⟨δ₀, hδ₀, hsmall⟩ := exists_small_arc φ hρ
  set δ := min δ₀ ρ with hδ
  have hδpos : 0 < δ := lt_min hδ₀ hρ
  set V := ι ⁻¹' inner F with hV
  have hVb : Bornology.IsBounded V := by
    obtain ⟨R, hR⟩ := J.isBounded_inner.subset_ball 0
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R + ‖ι 0‖)).subset fun r hr => ?_
    have h3 : ‖ι r‖ < R := mem_ball_zero_iff.mp (hR hr)
    have h4 := norm_sub_le (ι r) (ι 0)
    rw [← dist_eq_norm, hι.dist_eq, Real.dist_eq, sub_zero] at h4
    rw [mem_closedBall, Real.dist_eq, sub_zero]
    linarith
  obtain ⟨N, hN⟩ := hVb.subset_closedBall 0
  let C : Set (ℝ × ℝ) := {x | Ioo x.1 x.2 ⊆ V ∧ x.1 ∉ V ∧ x.2 ∉ V ∧ δ ≤ x.2 - x.1}
  let κ : ℝ × ℝ → ℤ := fun x => ⌊2 * x.1 / δ⌋ + 1
  have hpoint : ∀ x ∈ C, (κ x : ℝ) * δ / 2 ∈ Ioo x.1 x.2 := by
    intro x hx
    have h1 := Int.floor_le (2 * x.1 / δ)
    have h2 := Int.lt_floor_add_one (2 * x.1 / δ)
    have h3 : (⌊2 * x.1 / δ⌋ : ℝ) * δ ≤ 2 * x.1 := by
      rwa [le_div_iff₀ hδpos] at h1
    have h4 : 2 * x.1 < ((⌊2 * x.1 / δ⌋ : ℝ) + 1) * δ := by
      rwa [div_lt_iff₀ hδpos] at h2
    have h5 := hx.2.2.2
    simp only [κ]
    push_cast
    constructor <;> nlinarith
  have hfin : C.Finite := by
    set K : ℤ := ⌈2 * N / δ⌉ + 1 with hK
    refine Set.Finite.of_injOn (f := κ) (t := Icc (-K) K) ?_ ?_ (Set.finite_Icc _ _)
    · intro x hx
      have h1 : (κ x : ℝ) * δ / 2 ∈ V := hx.1 (hpoint x hx)
      have h2 := hN h1
      rw [mem_closedBall, Real.dist_eq, sub_zero] at h2
      have h3 := abs_le.mp h2
      have h4 := Int.le_ceil (2 * N / δ)
      have h5 : 2 * N ≤ (⌈2 * N / δ⌉ : ℝ) * δ := by rwa [div_le_iff₀ hδpos] at h4
      have h6 : (κ x : ℝ) ≤ K := by
        have : (κ x : ℝ) * δ ≤ (K : ℝ) * δ := by
          rw [hK]
          push_cast
          nlinarith [h3.2]
        exact le_of_mul_le_mul_right this hδpos
      have h7 : (-K : ℝ) ≤ κ x := by
        have : (-(K : ℝ)) * δ ≤ (κ x : ℝ) * δ := by
          rw [hK]
          push_cast
          nlinarith [h3.1]
        exact le_of_mul_le_mul_right this hδpos
      exact ⟨by exact_mod_cast h7, by exact_mod_cast h6⟩
    · intro x hx y hy hxy
      have hp := hpoint x hx
      have hp' := hpoint y hy
      rw [show (κ x : ℝ) = κ y by rw [hxy]] at hp
      obtain ⟨h1, h2⟩ := interval_unique hx.1 hy.1 hx.2.1 hx.2.2.1 hy.2.1 hy.2.2.1 hp hp'
      exact Prod.ext h1 h2
  let L : List (ℝ × ℝ) := hfin.toFinset.toList
  have hL : ∀ x, x ∈ L ↔ x ∈ C := fun x => by simp [L]
  have hlt : ∀ x ∈ L, x.1 < x.2 := fun x hx => by
    have := ((hL x).mp hx).2.2.2
    linarith
  have hpair : L.Pairwise (fun x y => Disjoint (Ioo x.1 x.2) (Ioo y.1 y.2)) := by
    refine (hfin.toFinset.nodup_toList).imp_of_mem ?_
    intro x y hx hy hne
    have hx' := (hL x).mp hx
    have hy' := (hL y).mp hy
    refine Set.disjoint_left.mpr fun r h1 h2 => hne ?_
    obtain ⟨h3, h4⟩ := interval_unique hx'.1 hy'.1 hx'.2.1 hx'.2.2.1 hy'.2.1 hy'.2.2.1 h1 h2
    exact Prod.ext h3 h4
  have ht := tree_segments hι L F ⟨φ⟩ hlt hpair
    (fun x hx => ⟨((hL x).mp hx).2.1, ((hL x).mp hx).2.2.1⟩)
    (fun x hx => Or.inl (image_subset_iff.mpr ((hL x).mp hx).1))
  have hanti : ∀ {U W : Set ℂ}, U ⊆ W → W ⊆ inner F → U ⊆ inner F := fun h h' => h.trans h'
  refine (ht.strengthen hanti ⟨φ⟩ Subset.rfl).map ⟨φ⟩ fun G hG hp y₁ hy₁ y₂ hy₂ h1 => ?_
  obtain ⟨ψ⟩ := hG
  by_contra hc
  rw [not_le] at hc
  refine no_cross φ hρ (min_le_right _ _) (fun u hu v hv huv => hsmall u hu v hv
    (lt_of_lt_of_le huv (min_le_left _ _))) hι hℓ hline hℓι hlip
    (isJordanParts ψ).isConnected_inner.isPreconnected hp.1 ?_ hy₁ hy₂ h1 hc
  intro a b hsub ha hb hl r hr hrG
  have hx : (a, b) ∈ L := (hL _).mpr ⟨hsub, ha, hb, hl⟩
  exact Set.disjoint_left.mp (hp.2 _ hx) ⟨r, hr, rfl⟩ hrG
private def lineMap (b : Bool) (t r : ℝ) : ℂ := if b then ⟨t, r⟩ else ⟨r, t⟩
private def lineCoord (b : Bool) (z : ℂ) : ℝ := if b then z.re else z.im
private theorem isometry_lineMap (b : Bool) (t : ℝ) : Isometry (lineMap b t) := by
  refine Isometry.of_dist_eq fun r s => ?_
  cases b
  · simp only [lineMap, Bool.false_eq_true, ite_false]
    exact Complex.dist_of_im_eq (z := ⟨r, t⟩) (w := ⟨s, t⟩) rfl
  · simp only [lineMap, ite_true]
    exact Complex.dist_of_re_eq (z := ⟨t, r⟩) (w := ⟨t, s⟩) rfl
private theorem lineCoord_lip (b : Bool) (t : ℝ) (z : ℂ) (r : ℝ) :
    |lineCoord b z - t| ≤ dist z (lineMap b t r) := by
  rw [dist_eq_norm]
  cases b
  · simpa [lineCoord, lineMap] using Complex.abs_im_le_norm (z - ⟨r, t⟩)
  · simpa [lineCoord, lineMap] using Complex.abs_re_le_norm (z - ⟨t, r⟩)
private theorem tree_lines (ρ : ℝ) (hρ : 0 < ρ) (Ls : List (Bool × ℝ)) :
    ∀ G : Set ℂ, Nonempty (Circle ≃ₜ G) → CutTree (fun U => ∀ p ∈ Ls, ∀ y₁ ∈ U, ∀ y₂ ∈ U,
      lineCoord p.1 y₁ < p.2 - ρ → lineCoord p.1 y₂ ≤ p.2 + ρ) G := by
  induction Ls with
  | nil =>
    intro G _
    exact .leaf (by simp)
  | cons p Ls ih =>
    intro G hG
    obtain ⟨φ⟩ := id hG
    have hc : Continuous (lineCoord p.1) := by
      cases hb : p.1
      · exact Complex.continuous_im
      · exact Complex.continuous_re
    have ht := line_tree (t := p.2) φ hρ (isometry_lineMap p.1 p.2) hc
      (fun z hz => by
        cases hb : p.1
        · simp only [hb, lineCoord, Bool.false_eq_true, ite_false] at hz
          refine ⟨z.re, ?_⟩
          simp only [lineMap, Bool.false_eq_true, ite_false]
          exact Complex.ext rfl hz.symm
        · simp only [hb, lineCoord, ite_true] at hz
          refine ⟨z.im, ?_⟩
          simp only [lineMap, ite_true]
          exact Complex.ext hz.symm rfl)
      (fun r => by
        cases hb : p.1 <;> simp [lineCoord, lineMap])
      (lineCoord_lip p.1 p.2)
    have hbound := ht.bind (P := fun U => ∀ p ∈ Ls, ∀ y₁ ∈ U, ∀ y₂ ∈ U,
      lineCoord p.1 y₁ < p.2 - ρ → lineCoord p.1 y₂ ≤ p.2 + ρ)
      (fun h hq y₁ h1 y₂ h2 => hq y₁ (h h1) y₂ (h h2)) hG ih
    refine hbound.map hG fun H _ hp q hq => ?_
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp.1
    · exact hp.2 q hq
theorem cutTree_small {F : Set ℂ} (hF : Nonempty (Circle ≃ₜ F)) {ε : ℝ} (hε : 0 < ε) :
    CutTree (fun U => ∀ x ∈ U, ∀ y ∈ U, dist x y < ε) F := by
  classical
  obtain ⟨φ⟩ := id hF
  have J := isJordanParts φ
  obtain ⟨R, hR⟩ := J.isBounded_inner.subset_ball 0
  set η := ε / 8 with hη
  have hηpos : 0 < η := by positivity
  set K : ℤ := ⌈R / η⌉ + 3 with hK
  let Ls : List (Bool × ℝ) := (Finset.Icc (-K) K).toList.flatMap fun k =>
    [(true, (k : ℝ) * η), (false, (k : ℝ) * η)]
  have hLs : ∀ (b : Bool) (k : ℤ), k ∈ Icc (-K) K → (b, (k : ℝ) * η) ∈ Ls := by
    intro b k hk
    refine List.mem_flatMap.mpr ⟨k, by simpa using hk, ?_⟩
    cases b <;> simp
  have ht := tree_lines η hηpos Ls F hF
  refine ((ht.strengthen (Q := fun U => U ⊆ inner F) (fun h h' => h.trans h') hF
    Subset.rfl)).map hF fun G _ hp x hx y hy => ?_
  have hclose : ∀ (b : Bool) (x y : ℂ), x ∈ inner G → y ∈ inner G →
      lineCoord b y - lineCoord b x ≤ 3 * η := by
    intro b x y hx hy
    by_contra hc
    rw [not_le] at hc
    set A := lineCoord b x with hA
    have hxn : ‖x‖ < R := mem_ball_zero_iff.mp (hR (hp.1 hx))
    have hAabs : |A| < R := by
      refine lt_of_le_of_lt ?_ hxn
      cases b
      · exact Complex.abs_im_le_norm x
      · exact Complex.abs_re_le_norm x
    set k : ℤ := ⌊(A + η) / η⌋ + 1 with hkdef
    have h1 := Int.floor_le ((A + η) / η)
    have h2 := Int.lt_floor_add_one ((A + η) / η)
    have h3 : (⌊(A + η) / η⌋ : ℝ) * η ≤ A + η := by rwa [le_div_iff₀ hηpos] at h1
    have h4 : A + η < ((⌊(A + η) / η⌋ : ℝ) + 1) * η := by rwa [div_lt_iff₀ hηpos] at h2
    have hkc : (k : ℝ) = (⌊(A + η) / η⌋ : ℝ) + 1 := by rw [hkdef]; push_cast; ring
    have h5 : A + η < (k : ℝ) * η := by rw [hkc]; exact h4
    have h6 : (k : ℝ) * η ≤ A + 2 * η := by rw [hkc]; nlinarith
    have hRK := Int.le_ceil (R / η)
    have hRK' : R ≤ (⌈R / η⌉ : ℝ) * η := by rwa [div_le_iff₀ hηpos] at hRK
    have hKη : (K : ℝ) * η = (⌈R / η⌉ : ℝ) * η + 3 * η := by rw [hK]; push_cast; ring
    have hAb := abs_lt.mp hAabs
    have hkU : k ≤ K := by
      have : (k : ℝ) * η ≤ (K : ℝ) * η := by rw [hKη]; linarith [hAb.2]
      exact_mod_cast le_of_mul_le_mul_right this hηpos
    have hkL : -K ≤ k := by
      have : (-(K : ℝ)) * η ≤ (k : ℝ) * η := by
        have : (-(K : ℝ)) * η = -((K : ℝ) * η) := by ring
        rw [this, hKη]
        linarith [hAb.1]
      exact_mod_cast le_of_mul_le_mul_right this hηpos
    have hkey := hp.2 (b, (k : ℝ) * η) (hLs b k ⟨hkL, hkU⟩) x hx y hy (by simp only; linarith)
    simp only at hkey
    linarith
  have hre : |x.re - y.re| ≤ 3 * η := abs_le.mpr ⟨by
    have := hclose true x y hx hy
    simp only [lineCoord, ite_true] at this
    linarith, by
    have := hclose true y x hy hx
    simp only [lineCoord, ite_true] at this
    linarith⟩
  have him : |x.im - y.im| ≤ 3 * η := abs_le.mpr ⟨by
    have := hclose false x y hx hy
    simp only [lineCoord, Bool.false_eq_true, ite_false] at this
    linarith, by
    have := hclose false y x hy hx
    simp only [lineCoord, Bool.false_eq_true, ite_false] at this
    linarith⟩
  rw [dist_eq_norm]
  have hn := Complex.norm_le_abs_re_add_abs_im (x - y)
  simp only [Complex.sub_re, Complex.sub_im] at hn
  rw [hη] at hre him
  linarith
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric

theorem BdMatch.symm {F F' : Set ℂ} {h k : ℂ → ℂ} (m : BdMatch F F' h k) : BdMatch F' F k h :=
  ⟨m.2.1, m.1, m.2.2.2.1, m.2.2.1, m.2.2.2.2.2, m.2.2.2.2.1⟩
theorem BdMatch.congr {F F' : Set ℂ} {h k h' k' : ℂ → ℂ} (m : BdMatch F F' h k) (e : EqOn h' h F)
    (e' : EqOn k' k F') : BdMatch F F' h' k' := by
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := m
  refine ⟨fun x hx => e hx ▸ m1 hx, fun x hx => e' hx ▸ m2 hx, ?_, ?_, m5.congr e, m6.congr e'⟩
  · intro x hx
    show k' (h' x) = x
    rw [e hx, e' (m1 hx)]
    exact m3 hx
  · intro x hx
    show h' (k' x) = x
    rw [e' hx, e (m2 hx)]
    exact m4 hx
theorem IsArcMap.exists_inv {e : unitInterval → ℂ} (he : IsArcMap e) :
    ∃ ι : ℂ → unitInterval, (∀ t, ι (e t) = t) ∧ ContinuousOn ι (range e) := by
  classical
  have hemb := (he.1.isClosedEmbedding he.2).isEmbedding
  let E := hemb.toHomeomorph
  refine ⟨fun z => if hz : z ∈ range e then E.symm ⟨z, hz⟩ else 0, fun t => ?_, ?_⟩
  · have hm : e t ∈ range e := ⟨t, rfl⟩
    simp only [hm, dite_true]
    exact E.symm_apply_apply t
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (range e).domRestrict (fun z => if hz : z ∈ range e then E.symm ⟨z, hz⟩ else 0) =
        fun z : range e => E.symm z := by
      ext z
      simp [Set.domRestrict, z.2]
    rw [this]
    exact E.symm.continuous
theorem bdMatch_of_arcs {c e c' e' : unitInterval → ℂ} (hc : IsArcMap c) (he : IsArcMap e) (hc' : IsArcMap c')
    (he' : IsArcMap e') {h k : ℂ → ℂ} (h1 : ∀ s, h (c s) = c' s) (h2 : ∀ s, h (e s) = e' s)
    (k1 : ∀ s, k (c' s) = c s) (k2 : ∀ s, k (e' s) = e s) :
    BdMatch (range c ∪ range e) (range c' ∪ range e') h k := by
  have hclosed : ∀ {d : unitInterval → ℂ}, IsArcMap d → IsClosed (range d) := fun hd =>
    (isCompact_range hd.1).isClosed
  have hcont : ∀ {d d' : unitInterval → ℂ} {f : ℂ → ℂ}, IsArcMap d → IsArcMap d' → (∀ s, f (d s) = d' s) →
      ContinuousOn f (range d) := by
    intro d d' f hd hd' hf
    obtain ⟨ι, hι, hιc⟩ := hd.exists_inv
    refine (hd'.1.comp_continuousOn hιc).congr ?_
    rintro _ ⟨s, rfl⟩
    show f (d s) = d' (ι (d s))
    rw [hι, hf]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · exact Or.inl ⟨s, (h1 s).symm⟩
    · exact Or.inr ⟨s, (h2 s).symm⟩
  · rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · exact Or.inl ⟨s, (k1 s).symm⟩
    · exact Or.inr ⟨s, (k2 s).symm⟩
  · rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · show k (h (c s)) = c s
      rw [h1, k1]
    · show k (h (e s)) = e s
      rw [h2, k2]
  · rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · show h (k (c' s)) = c' s
      rw [k1, h1]
    · show h (k (e' s)) = e' s
      rw [k2, h2]
  · exact (hcont hc hc' h1).union_of_isClosed (hcont he he' h2) (hclosed hc) (hclosed he)
  · exact (hcont hc' hc k1).union_of_isClosed (hcont he' he k2) (hclosed hc') (hclosed he')
structure IsPairing (F₀ F₀' : Set ℂ) (h₀ k₀ : ℂ → ℂ) (S : Set (Set ℂ × Set ℂ)) (h k : ℂ → ℂ) :
    Prop where
  fin : S.Finite
  oarc : ∀ q ∈ S, Nonempty (Circle ≃ₜ q.1)
  oarc' : ∀ q ∈ S, Nonempty (Circle ≃ₜ q.2)
  bd : ∀ q ∈ S, BdMatch q.1 q.2 h k
  cov : ⋃ q ∈ S, closedInner q.1 = closedInner F₀
  cov' : ⋃ q ∈ S, closedInner q.2 = closedInner F₀'
  meet : ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → closedInner q.1 ∩ closedInner q'.1 ⊆ q.1 ∩ q'.1
  meet' : ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' → closedInner q.2 ∩ closedInner q'.2 ⊆ q.2 ∩ q'.2
  top : ∀ q ∈ S, closedInner q.1 ∩ F₀ ⊆ q.1
  top' : ∀ q ∈ S, closedInner q.2 ∩ F₀' ⊆ q.2
  ext : EqOn h h₀ F₀
  ext' : EqOn k k₀ F₀'
variable {F₀ F₀' : Set ℂ} {h₀ k₀ : ℂ → ℂ} {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}
theorem IsPairing.swap (P : IsPairing F₀ F₀' h₀ k₀ S h k) :
    IsPairing F₀' F₀ k₀ h₀ (Prod.swap '' S) k h := by
  refine ⟨P.fin.image _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, P.ext', P.ext⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact P.oarc' q hq
  · rintro _ ⟨q, hq, rfl⟩
    exact P.oarc q hq
  · rintro _ ⟨q, hq, rfl⟩
    exact (P.bd q hq).symm
  · rw [biUnion_image]
    exact P.cov'
  · rw [biUnion_image]
    exact P.cov
  · rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ hne
    exact P.meet' q hq q' hq' fun e => hne (e ▸ rfl)
  · rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ hne
    exact P.meet q hq q' hq' fun e => hne (e ▸ rfl)
  · rintro _ ⟨q, hq, rfl⟩
    exact P.top' q hq
  · rintro _ ⟨q, hq, rfl⟩
    exact P.top q hq
theorem IsCut.closedInner_facts {F : Set ℂ} {a b e : unitInterval → ℂ} (c : IsCut F a b e)
    (J : IsJordanParts F) :
    closedInner (side a e) ∪ closedInner (side b e) = closedInner F ∧
    closedInner (side a e) ⊆ closedInner F ∧ closedInner (side b e) ⊆ closedInner F ∧
    closedInner (side a e) ∩ closedInner (side b e) ⊆ range e ∧
    closedInner (side a e) ∩ F ⊆ range a ∧ closedInner (side b e) ∩ F ⊆ range b := by
  have T := c.isTheta J
  have hrange : range e ⊆ closedInner F := by
    rintro _ ⟨t, rfl⟩
    by_cases h0 : t = 0
    · exact Or.inr (by rw [h0, ← c.a_zero]; exact c.a_mem 0)
    · by_cases h1 : t = 1
      · exact Or.inr (by rw [h1, ← c.a_one]; exact c.a_mem 1)
      · exact Or.inl (c.inside t h0 h1)
  have hsub : ∀ {d : unitInterval → ℂ}, (range d ⊆ F) → inner (side d e) ⊆ inner F →
      closedInner (side d e) ⊆ closedInner F := by
    intro d hd hin z hz
    rcases hz with hz | hz | hz
    · exact Or.inl (hin hz)
    · exact Or.inr (hd hz)
    · exact hrange hz
  have ha : range a ⊆ F := by rintro _ ⟨s, rfl⟩; exact c.a_mem s
  have hb : range b ⊆ F := by rintro _ ⟨s, rfl⟩; exact c.b_mem s
  have h1 := hsub ha T.inner_subset₁
  have h2 := hsub hb T.symm.inner_subset₁
  have hnotF : ∀ {d : unitInterval → ℂ} {z : ℂ}, z ∈ closedInner (side d e) → z ∈ F → z ∉ inner (side d e) →
      z ∈ range d ∨ z ∈ range e := fun hz _ hn => hz.resolve_left hn
  refine ⟨?_, h1, h2, ?_, ?_, ?_⟩
  · refine Subset.antisymm (union_subset h1 h2) ?_
    intro z hz
    by_cases hze : z ∈ range e
    · exact Or.inl (Or.inr (Or.inr hze))
    rcases hz with hz | hz
    · have hmem : z ∈ inner F \ range e := ⟨hz, hze⟩
      rw [T.inner_sdiff] at hmem
      rcases hmem with h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inr (Or.inl h')
    · rw [← c.union] at hz
      rcases hz with h' | h'
      · exact Or.inl (Or.inr (Or.inl h'))
      · exact Or.inr (Or.inr (Or.inl h'))
  · rintro z ⟨hz1, hz2⟩
    rcases hz1 with hz1 | hz1 | hz1
    · rcases hz2 with hz2 | hz2 | hz2
      · exact absurd hz2 (Set.disjoint_left.mp T.disjoint_inner hz1)
      · exact absurd (hb hz2) (Set.disjoint_left.mp T.inner_disjoint_F hz1)
      · exact absurd (Or.inr hz2) hz1.1
    · rcases hz2 with hz2 | hz2 | hz2
      · exact absurd (ha hz1) (Set.disjoint_left.mp T.symm.inner_disjoint_F hz2)
      · rcases c.meet _ _ (show a (Classical.choose hz1) = b (Classical.choose hz2) by
          rw [Classical.choose_spec hz1, Classical.choose_spec hz2]) with ⟨h3, -⟩ | ⟨h3, -⟩
        · refine ⟨0, ?_⟩
          rw [← c.a_zero, ← h3, Classical.choose_spec hz1]
        · refine ⟨1, ?_⟩
          rw [← c.a_one, ← h3, Classical.choose_spec hz1]
      · exact hz2
    · exact hz1
  · rintro z ⟨hz1, hzF⟩
    rcases hz1 with hz1 | hz1 | hz1
    · exact absurd hzF (Set.disjoint_left.mp T.inner_disjoint_F hz1)
    · exact hz1
    · obtain ⟨t, rfl⟩ := hz1
      by_cases h0 : t = 0
      · exact ⟨0, by rw [h0, c.a_zero]⟩
      · by_cases h3 : t = 1
        · exact ⟨1, by rw [h3, c.a_one]⟩
        · exact absurd hzF (c.e_notMem h0 h3)
  · rintro z ⟨hz1, hzF⟩
    rcases hz1 with hz1 | hz1 | hz1
    · exact absurd hzF (Set.disjoint_left.mp T.symm.inner_disjoint_F hz1)
    · exact hz1
    · obtain ⟨t, rfl⟩ := hz1
      by_cases h0 : t = 0
      · exact ⟨0, by rw [h0, c.b_zero]⟩
      · by_cases h3 : t = 1
        · exact ⟨1, by rw [h3, c.b_one]⟩
        · exact absurd hzF (c.e_notMem h0 h3)
theorem IsCut.meet_side {F : Set ℂ} {a b e : unitInterval → ℂ} (c : IsCut F a b e) (J : IsJordanParts F)
    {G : Set ℂ} (hG : closedInner F ∩ closedInner G ⊆ F ∩ G) :
    closedInner (side a e) ∩ closedInner G ⊆ side a e ∩ G := by
  obtain ⟨-, h1, -, -, h5, -⟩ := c.closedInner_facts J
  rintro z ⟨hz1, hz2⟩
  have hz := hG ⟨h1 hz1, hz2⟩
  exact ⟨Or.inl (h5 ⟨hz1, hz.1⟩), hz.2⟩
theorem IsCut.meet_sides {F : Set ℂ} {a b e : unitInterval → ℂ} (c : IsCut F a b e) (J : IsJordanParts F) :
    closedInner (side a e) ∩ closedInner (side b e) ⊆ side a e ∩ side b e := by
  obtain ⟨-, -, -, h4, -, -⟩ := c.closedInner_facts J
  exact fun z hz => ⟨Or.inr (h4 hz), Or.inr (h4 hz)⟩
theorem IsCut.mem_range_of_mem {F : Set ℂ} {a b e : unitInterval → ℂ} (c : IsCut F a b e) {z : ℂ} (hz : z ∈ F)
    (he : z ∈ range e) : z = e 0 ∨ z = e 1 := by
  obtain ⟨t, rfl⟩ := he
  by_cases h0 : t = 0
  · left
    rw [h0]
  · by_cases h1 : t = 1
    · right
      rw [h1]
    · exact absurd hz (c.e_notMem h0 h1)
theorem IsPairing.cut (P : IsPairing F₀ F₀' h₀ k₀ S h k) {F F' : Set ℂ} (hq : (F, F') ∈ S)
    {a b e : unitInterval → ℂ} (c : IsCut F a b e) :
    ∃ (e' : unitInterval → ℂ) (h' k' : ℂ → ℂ), IsPairing F₀ F₀' h₀ k₀
      (insert (side a e, side (h ∘ a) e') (insert (side b e, side (h ∘ b) e') (S \ {(F, F')})))
      h' k' ∧
      closedInner (side (h ∘ a) e') ⊆ closedInner F' ∧ closedInner (side (h ∘ b) e') ⊆ closedInner F' ∧
      (side a e, side (h ∘ a) e') ≠ (side b e, side (h ∘ b) e') ∧
      (side a e, side (h ∘ a) e') ∉ S \ {(F, F')} ∧ (side b e, side (h ∘ b) e') ∉ S \ {(F, F')} := by
  classical
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := P.bd _ hq
  obtain ⟨φ⟩ := P.oarc _ hq
  obtain ⟨φ'⟩ := P.oarc' _ hq
  simp only at m1 m2 m3 m4 m5 m6 φ φ'
  have J := isJordanParts φ
  have J' := isJordanParts φ'
  have harc : ∀ {d : unitInterval → ℂ}, IsArcMap d → (∀ s, d s ∈ F) → IsArcMap (h ∘ d) := by
    intro d hd hmem
    refine ⟨m5.comp_continuous hd.1 hmem, fun s s' he => hd.2 ?_⟩
    have := congrArg k he
    simp only [Function.comp] at this
    rwa [m3 (hmem s), m3 (hmem s')] at this
  have hae : ∀ s, a s ∈ F := c.a_mem
  have hbe : ∀ s, b s ∈ F := c.b_mem
  have he0 : e 0 ∈ F := c.a_zero ▸ hae 0
  have he1 : e 1 ∈ F := c.a_one ▸ hae 1
  have hne' : h (e 0) ≠ h (e 1) := fun he => c.ne (by
    have := congrArg k he
    rwa [m3 he0, m3 he1] at this)
  obtain ⟨x', hx'⟩ := J'.isConnected_inner.nonempty
  have hx'F : x' ∉ F' := hx'.1
  obtain ⟨e', he'c, he'i, he'0, he'1, he'in⟩ := exists_crossCut φ' hx'F (m1 he0) (m1 he1) hne'
  have he'inner : ∀ t, t ≠ 0 → t ≠ 1 → e' t ∈ inner F' := fun t h0 h1 =>
    J'.subset_inner isPreconnected_connectedComponentIn
      (Set.disjoint_left.mpr fun z hz hzF => connectedComponentIn_subset F'ᶜ x' hz hzF)
      ⟨x', mem_connectedComponentIn hx'F, hx'⟩ (he'in t h0 h1)
  have he'arc : IsArcMap e' := ⟨he'c, he'i⟩
  have c' : IsCut F' (h ∘ a) (h ∘ b) e' := by
    refine ⟨harc c.arc_a hae, harc c.arc_b hbe, he'arc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, he'inner⟩
    · simp only [Function.comp, c.a_zero, he'0]
    · simp only [Function.comp, c.a_one, he'1]
    · simp only [Function.comp, c.b_zero, he'0]
    · simp only [Function.comp, c.b_one, he'1]
    · rw [he'0, he'1]
      exact hne'
    · ext w
      constructor
      · rintro (⟨s, rfl⟩ | ⟨s, rfl⟩)
        · exact m1 (hae s)
        · exact m1 (hbe s)
      · intro hw
        have hkw : k w ∈ F := m2 hw
        rw [← c.union] at hkw
        rcases hkw with ⟨s, hs⟩ | ⟨s, hs⟩
        · exact Or.inl ⟨s, by simp only [Function.comp, hs]; exact m4 hw⟩
        · exact Or.inr ⟨s, by simp only [Function.comp, hs]; exact m4 hw⟩
    · intro s t hst
      refine c.meet s t ?_
      have := congrArg k hst
      simp only [Function.comp] at this
      rwa [m3 (hae s), m3 (hbe t)] at this
  obtain ⟨ι, hι, -⟩ := c.arc_e.exists_inv
  obtain ⟨ι', hι', -⟩ := he'arc.exists_inv
  let H : ℂ → ℂ := fun z => if z ∈ range e then e' (ι z) else h z
  let K : ℂ → ℂ := fun w => if w ∈ range e' then e (ι' w) else k w
  have Hrange : ∀ t, H (e t) = e' t := fun t => by
    have : e t ∈ range e := ⟨t, rfl⟩
    simp only [H, this, ite_true, hι]
  have Krange : ∀ t, K (e' t) = e t := fun t => by
    have : e' t ∈ range e' := ⟨t, rfl⟩
    simp only [K, this, ite_true, hι']
  have HF : EqOn H h F := by
    intro z hz
    by_cases hze : z ∈ range e
    · rcases c.mem_range_of_mem hz hze with rfl | rfl
      · rw [Hrange, he'0]
      · rw [Hrange, he'1]
    · simp only [H, hze, ite_false]
  have KF : EqOn K k F' := by
    intro w hw
    by_cases hwe : w ∈ range e'
    · rcases c'.mem_range_of_mem hw hwe with rfl | rfl
      · rw [Krange, he'0, m3 he0]
      · rw [Krange, he'1, m3 he1]
    · simp only [K, hwe, ite_false]
  have hbdside : ∀ {d d' : unitInterval → ℂ}, IsArcMap d → (∀ s, d s ∈ F) → d' = h ∘ d →
      BdMatch (side d e) (side d' e') H K := by
    rintro d _ hd hmem rfl
    refine bdMatch_of_arcs hd c.arc_e (harc hd hmem) he'arc (fun s => HF (hmem s)) Hrange
      (fun s => ?_) Krange
    show K (h (d s)) = d s
    rw [KF (m1 (hmem s))]
    exact m3 (hmem s)
  have hrangesub : range e ⊆ closedInner F := by
    obtain ⟨-, h1, -, -, -, -⟩ := c.closedInner_facts J
    exact fun z hz => h1 (Or.inr (Or.inr hz))
  have hrangesub' : range e' ⊆ closedInner F' := by
    obtain ⟨-, h1, -, -, -, -⟩ := c'.closedInner_facts J'
    exact fun z hz => h1 (Or.inr (Or.inr hz))
  have hother : ∀ {G : Set ℂ}, closedInner F ∩ G ⊆ F → EqOn H h G := by
    intro G hG z hz
    by_cases hze : z ∈ range e
    · exact HF (hG ⟨hrangesub hze, hz⟩)
    · simp only [H, hze, ite_false]
  have hother' : ∀ {G : Set ℂ}, closedInner F' ∩ G ⊆ F' → EqOn K k G := by
    intro G hG z hz
    by_cases hze : z ∈ range e'
    · exact KF (hG ⟨hrangesub' hze, hz⟩)
    · simp only [K, hze, ite_false]
  have hp1 : (F, F').1 = F := rfl
  have hsubq : ∀ q ∈ S \ {(F, F')}, closedInner F ∩ closedInner q.1 ⊆ F ∩ q.1 ∧
      closedInner F' ∩ closedInner q.2 ⊆ F' ∩ q.2 := by
    rintro q ⟨hqS, hne⟩
    have hne' : (F, F') ≠ q := fun he => hne he.symm
    exact ⟨P.meet _ hq q hqS hne', P.meet' _ hq q hqS hne'⟩
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := c.closedInner_facts J
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := c'.closedInner_facts J'
  have T := c.isTheta J
  obtain ⟨z₁, hz₁⟩ := T.parts₁.isConnected_inner.nonempty
  obtain ⟨z₂, hz₂⟩ := T.parts₂.isConnected_inner.nonempty
  refine ⟨e', H, K, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, g2, g3, ?_, ?_, ?_⟩
  · exact ((P.fin.subset sdiff_subset).insert _).insert _
  · rintro q (rfl | rfl | hq')
    · exact c.oArc_side
    · exact c.symm.oArc_side
    · exact P.oarc q hq'.1
  · rintro q (rfl | rfl | hq')
    · exact c'.oArc_side
    · exact c'.symm.oArc_side
    · exact P.oarc' q hq'.1
  · rintro q (rfl | rfl | hq')
    · exact hbdside c.arc_a hae rfl
    · exact hbdside c.arc_b hbe rfl
    · have hs := hsubq q hq'
      have hz1 : ∀ {G : Set ℂ} {Z : Set ℂ}, closedInner F ∩ closedInner Z ⊆ F ∩ Z → G ⊆ Z →
          closedInner F ∩ G ⊆ F := by
        intro G Z h1 h2 z hz
        exact (h1 ⟨hz.1, Or.inr (h2 hz.2)⟩).1
      have h3 : closedInner F ∩ q.1 ⊆ F := fun z hz => (hs.1 ⟨hz.1, Or.inr hz.2⟩).1
      have h4 : closedInner F' ∩ q.2 ⊆ F' := fun z hz => (hs.2 ⟨hz.1, Or.inr hz.2⟩).1
      exact (P.bd q hq'.1).congr (hother h3) (hother' h4)
  · refine Subset.antisymm ?_ ?_
    · refine iUnion₂_subset ?_
      rintro q (rfl | rfl | hq')
      · exact f2.trans (subset_iUnion₂_of_subset _ hq Subset.rfl |>.trans P.cov.subset)
      · exact f3.trans (subset_iUnion₂_of_subset _ hq Subset.rfl |>.trans P.cov.subset)
      · exact (subset_iUnion₂_of_subset q hq'.1 Subset.rfl).trans P.cov.subset
    · rw [← P.cov]
      refine iUnion₂_subset fun q hqS => ?_
      by_cases heq : q = (F, F')
      · subst heq
        intro z hz
        have hz' : z ∈ closedInner (side a e) ∪ closedInner (side b e) := f1 ▸ hz
        rcases hz' with h' | h'
        · exact mem_iUnion₂.mpr ⟨_, Or.inl rfl, h'⟩
        · exact mem_iUnion₂.mpr ⟨_, Or.inr (Or.inl rfl), h'⟩
      · exact subset_iUnion₂_of_subset q (Or.inr (Or.inr ⟨hqS, heq⟩)) Subset.rfl
  · refine Subset.antisymm ?_ ?_
    · refine iUnion₂_subset ?_
      rintro q (rfl | rfl | hq')
      · exact g2.trans (subset_iUnion₂_of_subset _ hq Subset.rfl |>.trans P.cov'.subset)
      · exact g3.trans (subset_iUnion₂_of_subset _ hq Subset.rfl |>.trans P.cov'.subset)
      · exact (subset_iUnion₂_of_subset q hq'.1 Subset.rfl).trans P.cov'.subset
    · rw [← P.cov']
      refine iUnion₂_subset fun q hqS => ?_
      by_cases heq : q = (F, F')
      · subst heq
        intro z hz
        have hz' : z ∈ closedInner (side (h ∘ a) e') ∪ closedInner (side (h ∘ b) e') := g1 ▸ hz
        rcases hz' with h' | h'
        · exact mem_iUnion₂.mpr ⟨_, Or.inl rfl, h'⟩
        · exact mem_iUnion₂.mpr ⟨_, Or.inr (Or.inl rfl), h'⟩
      · exact subset_iUnion₂_of_subset q (Or.inr (Or.inr ⟨hqS, heq⟩)) Subset.rfl
  · rintro q (rfl | rfl | hq1) q' (rfl | rfl | hq2) hne
    · exact absurd rfl hne
    · exact c.meet_sides J
    · exact c.meet_side J (hsubq _ hq2).1
    · rw [inter_comm, inter_comm (side b e)]
      exact c.meet_sides J
    · exact absurd rfl hne
    · exact c.symm.meet_side J (hsubq _ hq2).1
    · rw [inter_comm, inter_comm q.1]
      exact c.meet_side J (hsubq _ hq1).1
    · rw [inter_comm, inter_comm q.1]
      exact c.symm.meet_side J (hsubq _ hq1).1
    · exact P.meet q hq1.1 q' hq2.1 hne
  · rintro q (rfl | rfl | hq1) q' (rfl | rfl | hq2) hne
    · exact absurd rfl hne
    · exact c'.meet_sides J'
    · exact c'.meet_side J' (hsubq _ hq2).2
    · rw [inter_comm, inter_comm (side (h ∘ b) e')]
      exact c'.meet_sides J'
    · exact absurd rfl hne
    · exact c'.symm.meet_side J' (hsubq _ hq2).2
    · rw [inter_comm, inter_comm q.2]
      exact c'.meet_side J' (hsubq _ hq1).2
    · rw [inter_comm, inter_comm q.2]
      exact c'.symm.meet_side J' (hsubq _ hq1).2
    · exact P.meet' q hq1.1 q' hq2.1 hne
  · rintro q (rfl | rfl | hq') z ⟨hz1, hz2⟩
    · exact Or.inl (f5 ⟨hz1, P.top _ hq ⟨f2 hz1, hz2⟩⟩)
    · exact Or.inl (f6 ⟨hz1, P.top _ hq ⟨f3 hz1, hz2⟩⟩)
    · exact P.top q hq'.1 ⟨hz1, hz2⟩
  · rintro q (rfl | rfl | hq') z ⟨hz1, hz2⟩
    · exact Or.inl (g5 ⟨hz1, P.top' _ hq ⟨g2 hz1, hz2⟩⟩)
    · exact Or.inl (g6 ⟨hz1, P.top' _ hq ⟨g3 hz1, hz2⟩⟩)
    · exact P.top' q hq'.1 ⟨hz1, hz2⟩
  · refine (hother fun z hz => ?_).trans P.ext
    exact P.top _ hq ⟨hz.1, hz.2⟩
  · refine (hother' fun z hz => ?_).trans P.ext'
    exact P.top' _ hq ⟨hz.1, hz.2⟩
  · intro he
    have h1 : side a e = side b e := congrArg Prod.fst he
    have hin : z₁ ∈ inner (side b e) := h1 ▸ hz₁
    exact Set.disjoint_left.mp T.disjoint_inner hz₁ hin
  · rintro ⟨hqS, hne⟩
    have hs := hsubq _ ⟨hqS, hne⟩
    have hz := hs.1 ⟨f2 (Or.inl hz₁), Or.inl hz₁⟩
    exact Set.disjoint_left.mp T.inner_disjoint_F hz₁ hz.1
  · rintro ⟨hqS, hne⟩
    have hs := hsubq _ ⟨hqS, hne⟩
    have hz := hs.1 ⟨f3 (Or.inl hz₂), Or.inl hz₂⟩
    exact Set.disjoint_left.mp T.symm.inner_disjoint_F hz₂ hz.1
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric
variable {F₀ F₀' : Set ℂ} {h₀ k₀ : ℂ → ℂ}
def Refines (S' S : Set (Set ℂ × Set ℂ)) : Prop :=
  ∀ q ∈ S', ∃ r ∈ S, closedInner q.1 ⊆ closedInner r.1 ∧ closedInner q.2 ⊆ closedInner r.2
theorem Refines.trans {S₁ S₂ S₃ : Set (Set ℂ × Set ℂ)} (h : Refines S₁ S₂) (h' : Refines S₂ S₃) :
    Refines S₁ S₃ := by
  intro q hq
  obtain ⟨r, hr, h1, h2⟩ := h q hq
  obtain ⟨s, hs, h3, h4⟩ := h' r hr
  exact ⟨s, hs, h1.trans h3, h2.trans h4⟩
theorem Refines.refl (S : Set (Set ℂ × Set ℂ)) : Refines S S :=
  fun q hq => ⟨q, hq, Subset.rfl, Subset.rfl⟩
theorem Refines.swap {S' S : Set (Set ℂ × Set ℂ)} (h : Refines S' S) :
    Refines (Prod.swap '' S') (Prod.swap '' S) := by
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨r, hr, h1, h2⟩ := h q hq
  exact ⟨_, ⟨r, hr, rfl⟩, h2, h1⟩
theorem IsPairing.refine {P : Set ℂ → Prop} {F : Set ℂ} (ht : CutTree P F) :
    ∀ {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}, IsPairing F₀ F₀' h₀ k₀ S h k → ∀ {F' : Set ℂ},
      (F, F') ∈ S → ∃ (S' : Set (Set ℂ × Set ℂ)) (h' k' : ℂ → ℂ), IsPairing F₀ F₀' h₀ k₀ S' h' k' ∧
        (∀ q ∈ S, q ≠ (F, F') → q ∈ S') ∧
        ∀ q ∈ S', (q ∈ S ∧ q ≠ (F, F')) ∨
          (P (inner q.1) ∧ closedInner q.1 ⊆ closedInner F ∧ closedInner q.2 ⊆ closedInner F') := by
  induction ht with
  | @leaf F hp =>
    intro S h k P' F' hq
    refine ⟨S, h, k, P', fun q hq' _ => hq', fun q hq' => ?_⟩
    by_cases he : q = (F, F')
    · subst he
      exact Or.inr ⟨hp, Subset.rfl, Subset.rfl⟩
    · exact Or.inl ⟨hq', he⟩
  | @node F a b e c _ _ ih₁ ih₂ =>
    intro S h k P' F' hq
    obtain ⟨φ⟩ := P'.oarc _ hq
    have J := isJordanParts φ
    obtain ⟨e', h₁, k₁, P₁, g2, g3, hne, hn1, hn2⟩ := P'.cut hq c
    obtain ⟨-, f2, f3, -, -, -⟩ := c.closedInner_facts J
    obtain ⟨S₂, h₂, k₂, P₂, h21, h22⟩ := ih₁ P₁ (Or.inl rfl)
    have hb₂ : (side b e, side (h ∘ b) e') ∈ S₂ := h21 _ (Or.inr (Or.inl rfl)) (Ne.symm hne)
    obtain ⟨S₃, h₃, k₃, P₃, h31, h32⟩ := ih₂ P₂ hb₂
    refine ⟨S₃, h₃, k₃, P₃, ?_, ?_⟩
    · intro q hqS hqne
      have hq1 : q ∈ S \ {(F, F')} := ⟨hqS, hqne⟩
      refine h31 q (h21 q (Or.inr (Or.inr hq1)) fun he => hn1 (he ▸ hq1)) fun he => hn2 (he ▸ hq1)
    · intro q hqS
      rcases h32 q hqS with ⟨hq2, hne2⟩ | ⟨hp, h1, h2⟩
      · rcases h22 q hq2 with ⟨hq1, hne1⟩ | ⟨hp, h1, h2⟩
        · rcases hq1 with he | he | he
          · exact absurd he hne1
          · exact absurd he hne2
          · exact Or.inl he
        · exact Or.inr ⟨hp, h1.trans f2, h2.trans g2⟩
      · exact Or.inr ⟨hp, h1.trans f3, h2.trans g3⟩
private theorem IsPairing.make_small_aux {ε : ℝ} (hε : 0 < ε) {T : Set (Set ℂ × Set ℂ)}
    (hT : T.Finite) : ∀ {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}, IsPairing F₀ F₀' h₀ k₀ S h k →
      T ⊆ S → ∃ (S' : Set (Set ℂ × Set ℂ)) (h' k' : ℂ → ℂ), IsPairing F₀ F₀' h₀ k₀ S' h' k' ∧
        Refines S' S ∧ ∀ q ∈ S', q ∈ S \ T ∨ ∀ x ∈ inner q.1, ∀ y ∈ inner q.1, dist x y < ε := by
  induction T, hT using Set.Finite.induction_on with
  | empty =>
    intro S h k P _
    exact ⟨S, h, k, P, Refines.refl S, fun q hq => Or.inl ⟨hq, fun h => h⟩⟩
  | @insert p T hpT _ ih =>
    intro S h k P hsub
    have hpS : p ∈ S := hsub (mem_insert _ _)
    have hpS' : (p.1, p.2) ∈ S := hpS
    obtain ⟨S₁, h₁, k₁, P₁, h1, h2⟩ := P.refine (cutTree_small (P.oarc p hpS) hε) hpS'
    have hTS₁ : T ⊆ S₁ := fun q hq => h1 q (hsub (mem_insert_of_mem _ hq))
      (fun he => hpT (by
        have he' : q = p := he
        exact he' ▸ hq))
    obtain ⟨S₂, h₂, k₂, P₂, h3, h4⟩ := ih P₁ hTS₁
    refine ⟨S₂, h₂, k₂, P₂, h3.trans ?_, fun q hq => ?_⟩
    · intro q hq
      rcases h2 q hq with ⟨hqS, -⟩ | ⟨-, h5, h6⟩
      · exact ⟨q, hqS, Subset.rfl, Subset.rfl⟩
      · exact ⟨p, hpS, h5, h6⟩
    · rcases h4 q hq with ⟨hq1, hq2⟩ | hsm
      · rcases h2 q hq1 with ⟨hqS, hne⟩ | ⟨hp, -, -⟩
        · left
          refine ⟨hqS, ?_⟩
          rintro (he | he)
          · exact hne he
          · exact hq2 he
        · exact Or.inr hp
      · exact Or.inr hsm
private theorem dist_le_of_closure {U : Set ℂ} {ε : ℝ} (hU : ∀ x ∈ U, ∀ y ∈ U, dist x y < ε)
    {x y : ℂ} (hx : x ∈ closure U) (hy : y ∈ closure U) : dist x y ≤ ε := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨x', hx', h1⟩ := Metric.mem_closure_iff.mp hx (η / 2) (half_pos hη)
  obtain ⟨y', hy', h2⟩ := Metric.mem_closure_iff.mp hy (η / 2) (half_pos hη)
  have h3 := hU x' hx' y' hy'
  have h4 := dist_triangle x x' y
  have h5 := dist_triangle x' y' y
  rw [dist_comm y' y] at h5
  linarith
def Mesh (ε : ℝ) (S : Set (Set ℂ × Set ℂ)) : Prop :=
  ∀ q ∈ S, (∀ x ∈ closedInner q.1, ∀ y ∈ closedInner q.1, dist x y ≤ ε) ∧
    ∀ x ∈ closedInner q.2, ∀ y ∈ closedInner q.2, dist x y ≤ ε
theorem IsPairing.exists_mesh {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}
    (P : IsPairing F₀ F₀' h₀ k₀ S h k) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S' : Set (Set ℂ × Set ℂ)) (h' k' : ℂ → ℂ), IsPairing F₀ F₀' h₀ k₀ S' h' k' ∧
      Refines S' S ∧ Mesh ε S' := by
  have hsmall : ∀ {G : Set ℂ}, Nonempty (Circle ≃ₜ G) →
      (∀ x ∈ inner G, ∀ y ∈ inner G, dist x y < ε) →
      ∀ x ∈ closedInner G, ∀ y ∈ closedInner G, dist x y ≤ ε := by
    rintro G ⟨φ⟩ hs x hx y hy
    have h1 : closedInner G = closure (inner G) := (isJordanParts φ).closure_inner.symm
    rw [h1] at hx hy
    exact dist_le_of_closure hs hx hy
  obtain ⟨S₁, h₁, k₁, P₁, r1, s1⟩ := P.make_small_aux hε P.fin Subset.rfl
  have hs1 : ∀ q ∈ S₁, ∀ x ∈ inner q.1, ∀ y ∈ inner q.1, dist x y < ε := fun q hq => by
    rcases s1 q hq with h' | h'
    · exact absurd h'.1 h'.2
    · exact h'
  obtain ⟨S₂, h₂, k₂, P₂, r2, s2⟩ := P₁.swap.make_small_aux hε P₁.swap.fin Subset.rfl
  have hs2 : ∀ q ∈ S₂, ∀ x ∈ inner q.1, ∀ y ∈ inner q.1, dist x y < ε := fun q hq => by
    rcases s2 q hq with h' | h'
    · exact absurd h'.1 h'.2
    · exact h'
  have P₃ := P₂.swap
  refine ⟨Prod.swap '' S₂, k₂, h₂, P₃, ?_, ?_⟩
  · refine Refines.trans ?_ r1
    have hsw := r2.swap
    rwa [image_image, show (fun x : Set ℂ × Set ℂ => Prod.swap (Prod.swap x)) = id from
      funext Prod.swap_swap, image_id] at hsw
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨?_, hsmall (P₂.oarc q hq) (hs2 q hq)⟩
    obtain ⟨r, ⟨r', hr', rfl⟩, h3, h4⟩ := r2 q hq
    exact fun x hx y hy => hsmall (P₁.oarc r' hr') (hs1 r' hr') x (h4 hx) y (h4 hy)
def stateRel (S : Set (Set ℂ × Set ℂ)) : Set (ℂ × ℂ) :=
  ⋃ q ∈ S, closedInner q.1 ×ˢ closedInner q.2
theorem IsPairing.dist_le {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}
    (P : IsPairing F₀ F₀' h₀ k₀ S h k) {ε : ℝ} (hm : Mesh ε S) {x y y' : ℂ}
    (hy : (x, y) ∈ stateRel S) (hy' : (x, y') ∈ stateRel S) : dist y y' ≤ 2 * ε := by
  obtain ⟨q, hq, hxy⟩ := mem_iUnion₂.mp hy
  obtain ⟨q', hq', hxy'⟩ := mem_iUnion₂.mp hy'
  have hε : 0 ≤ ε := by
    have := (hm q hq).2 y hxy.2 y hxy.2
    rwa [dist_self] at this
  by_cases he : q = q'
  · subst he
    have := (hm q hq).2 y hxy.2 y' hxy'.2
    linarith
  · have hz := P.meet q hq q' hq' he ⟨hxy.1, hxy'.1⟩
    have h1 : h x ∈ q.2 := (P.bd q hq).1 hz.1
    have h2 : h x ∈ q'.2 := (P.bd q' hq').1 hz.2
    have h3 := (hm q hq).2 y hxy.2 (h x) (Or.inr h1)
    have h4 := (hm q' hq').2 (h x) (Or.inr h2) y' hxy'.2
    have h5 := dist_triangle y (h x) y'
    linarith
theorem stateRel_swap {S : Set (Set ℂ × Set ℂ)} {x y : ℂ} :
    (x, y) ∈ stateRel S ↔ (y, x) ∈ stateRel (Prod.swap '' S) := by
  constructor
  · intro hxy
    obtain ⟨q, hq, h1⟩ := mem_iUnion₂.mp hxy
    exact mem_iUnion₂.mpr ⟨_, ⟨q, hq, rfl⟩, h1.2, h1.1⟩
  · intro hxy
    obtain ⟨_, ⟨q, hq, rfl⟩, h1⟩ := mem_iUnion₂.mp hxy
    exact mem_iUnion₂.mpr ⟨q, hq, h1.2, h1.1⟩
theorem Mesh.swap {ε : ℝ} {S : Set (Set ℂ × Set ℂ)} (h : Mesh ε S) : Mesh ε (Prod.swap '' S) := by
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨(h q hq).2, (h q hq).1⟩
private theorem IsPairing.exists_partner {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}
    (P : IsPairing F₀ F₀' h₀ k₀ S h k) {x : ℂ} (hx : x ∈ closedInner F₀) :
    ∃ y, (x, y) ∈ stateRel S := by
  rw [← P.cov] at hx
  obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hx
  obtain ⟨φ⟩ := P.oarc' q hq
  obtain ⟨y, hy⟩ := (isJordanParts φ).isConnected_inner.nonempty
  exact ⟨y, mem_iUnion₂.mpr ⟨q, hq, hxq, Or.inl hy⟩⟩
private theorem isCompact_closedInner {G : Set ℂ} (hG : Nonempty (Circle ≃ₜ G)) :
    IsCompact (closedInner G) := by
  obtain ⟨φ⟩ := hG
  exact (isJordanParts φ).isCompact_closure_inner
private theorem IsPairing.isCompact_stateRel {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}
    (P : IsPairing F₀ F₀' h₀ k₀ S h k) : IsCompact (stateRel S) :=
  P.fin.isCompact_biUnion fun q hq =>
    (isCompact_closedInner (P.oarc q hq)).prod (isCompact_closedInner (P.oarc' q hq))
private theorem nested_inter {R : ℕ → Set (ℂ × ℂ)} (hanti : Antitone R)
    (hc : ∀ n, IsCompact (R n)) {A : Set (ℂ × ℂ)} (hA : IsClosed A)
    (hne : ∀ n, (R n ∩ A).Nonempty) : ((⋂ n, R n) ∩ A).Nonempty := by
  have h := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => R n ∩ A) (fun n => inter_subset_inter_left _ (hanti (Nat.le_succ n))) hne
    ((hc 0).inter_right hA) (fun n => (hc n).isClosed.inter hA)
  obtain ⟨z, hz⟩ := h
  exact ⟨z, mem_iInter.mpr fun n => (mem_iInter.mp hz n).1, (mem_iInter.mp hz 0).2⟩
private theorem exists_state_seq {F F' : Set ℂ} (hF : Nonempty (Circle ≃ₜ F))
    (hF' : Nonempty (Circle ≃ₜ F')) {h₀ k₀ : ℂ → ℂ} (m : BdMatch F F' h₀ k₀) :
    ∃ (S : ℕ → Set (Set ℂ × Set ℂ)) (h k : ℕ → ℂ → ℂ),
      (∀ n, IsPairing F F' h₀ k₀ (S n) (h n) (k n)) ∧ (∀ n, Refines (S (n + 1)) (S n)) ∧
      ∀ n : ℕ, Mesh (1 / ((n : ℝ) + 1)) (S (n + 1)) := by
  classical
  have P₀ : IsPairing F F' h₀ k₀ {(F, F')} h₀ k₀ := by
    refine ⟨finite_singleton _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    · rintro _ rfl
      exact hF
    · rintro _ rfl
      exact hF'
    · rintro _ rfl
      exact m
    · simp
    · simp
    · rintro _ rfl _ rfl hne
      exact absurd rfl hne
    · rintro _ rfl _ rfl hne
      exact absurd rfl hne
    · rintro _ rfl z hz
      exact hz.2
    · rintro _ rfl z hz
      exact hz.2
  let St := {x : Set (Set ℂ × Set ℂ) × (ℂ → ℂ) × (ℂ → ℂ) // IsPairing F F' h₀ k₀ x.1 x.2.1 x.2.2}
  have hstep : ∀ (n : ℕ) (x : St), ∃ y : St, Refines y.1.1 x.1.1 ∧ Mesh (1 / ((n : ℝ) + 1)) y.1.1 := by
    intro n x
    obtain ⟨S', h', k', P', r, hm⟩ := x.2.exists_mesh (ε := 1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨⟨(S', h', k'), P'⟩, r, hm⟩
  choose next hnext1 hnext2 using hstep
  let X : ℕ → St := fun n => Nat.rec ⟨({(F, F')}, h₀, k₀), P₀⟩ next n
  have hXs : ∀ n, X (n + 1) = next n (X n) := fun n => rfl
  refine ⟨fun n => (X n).1.1, fun n => (X n).1.2.1, fun n => (X n).1.2.2, fun n => (X n).2,
    fun n => ?_, fun n => ?_⟩
  · show Refines (X (n + 1)).1.1 (X n).1.1
    rw [hXs]
    exact hnext1 n (X n)
  · show Mesh _ (X (n + 1)).1.1
    rw [hXs]
    exact hnext2 n (X n)
theorem exists_homeomorph_closedInner {F F' : Set ℂ} (hF : Nonempty (Circle ≃ₜ F))
    (hF' : Nonempty (Circle ≃ₜ F')) {h₀ k₀ : ℂ → ℂ} (m : BdMatch F F' h₀ k₀) :
    ∃ Ψ : closedInner F ≃ₜ closedInner F', ∀ x : closedInner F, x.1 ∈ F → (Ψ x).1 = h₀ x.1 := by
  classical
  obtain ⟨S, hs, ks, hP, hRef, hMesh⟩ := exists_state_seq hF hF' m
  let R : ℕ → Set (ℂ × ℂ) := fun n => stateRel (S n)
  have hRanti : Antitone R := antitone_nat_of_succ_le fun n z hz => by
    obtain ⟨q, hq, h1⟩ := mem_iUnion₂.mp hz
    obtain ⟨r, hr, h2, h3⟩ := hRef n q hq
    exact mem_iUnion₂.mpr ⟨r, hr, h2 h1.1, h3 h1.2⟩
  have hRc : ∀ n, IsCompact (R n) := fun n => (hP n).isCompact_stateRel
  have hsub : ∀ n, ∀ z ∈ R n, z.1 ∈ closedInner F ∧ z.2 ∈ closedInner F' := by
    intro n z hz
    obtain ⟨q, hq, h1⟩ := mem_iUnion₂.mp hz
    exact ⟨(hP n).cov ▸ mem_iUnion₂.mpr ⟨q, hq, h1.1⟩, (hP n).cov' ▸ mem_iUnion₂.mpr ⟨q, hq, h1.2⟩⟩
  set Rinf := ⋂ n, R n with hRinf
  have hRinfc : IsCompact Rinf :=
    (hRc 0).of_isClosed_subset (isClosed_iInter fun n => (hRc n).isClosed) (iInter_subset _ 0)
  have hmemR : ∀ {z}, z ∈ Rinf → ∀ n, z ∈ R n := fun hz n => mem_iInter.mp hz n
  have hsmall : ∀ {a b : ℂ}, (∀ n : ℕ, dist a b ≤ 2 * (1 / ((n : ℝ) + 1))) → a = b := by
    intro a b hab
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε)
    refine (hab n).trans ?_
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : 2 / ε < (n : ℝ) + 1 := by linarith
    rw [mul_one_div, div_le_iff₀ hpos]
    rw [div_lt_iff₀ hε] at h1
    linarith
  have huniq : ∀ {x y y' : ℂ}, (x, y) ∈ Rinf → (x, y') ∈ Rinf → y = y' := fun hy hy' =>
    hsmall fun n => (hP (n + 1)).dist_le (hMesh n) (hmemR hy _) (hmemR hy' _)
  have huniq' : ∀ {x x' y : ℂ}, (x, y) ∈ Rinf → (x', y) ∈ Rinf → x = x' := fun hy hy' =>
    hsmall fun n => (hP (n + 1)).swap.dist_le (hMesh n).swap (stateRel_swap.mp (hmemR hy _))
      (stateRel_swap.mp (hmemR hy' _))
  have hex : ∀ x ∈ closedInner F, ∃ y, (x, y) ∈ Rinf := by
    intro x hx
    obtain ⟨z, hz, hzA⟩ := nested_inter hRanti hRc (A := {x} ×ˢ univ)
      (isClosed_singleton.prod isClosed_univ) (fun n => by
        obtain ⟨y, hy⟩ := (hP n).exists_partner hx
        exact ⟨(x, y), hy, rfl, mem_univ _⟩)
    obtain ⟨z1, z2⟩ := z
    have : z1 = x := hzA.1
    subst this
    exact ⟨z2, hz⟩
  have hex' : ∀ y ∈ closedInner F', ∃ x, (x, y) ∈ Rinf := by
    intro y hy
    obtain ⟨z, hz, hzA⟩ := nested_inter hRanti hRc (A := univ ×ˢ {y})
      (isClosed_univ.prod isClosed_singleton) (fun n => by
        obtain ⟨x, hx⟩ := (hP n).swap.exists_partner hy
        exact ⟨(x, y), stateRel_swap.mpr hx, mem_univ _, rfl⟩)
    obtain ⟨z1, z2⟩ := z
    have : z2 = y := hzA.2
    subst this
    exact ⟨z1, hz⟩
  have : CompactSpace Rinf := isCompact_iff_compactSpace.mp hRinfc
  have hmem₀ : ∀ z : Rinf, z.1.1 ∈ closedInner F ∧ z.1.2 ∈ closedInner F' := fun z =>
    hsub 0 z.1 (hmemR z.2 0)
  let π₁ : Rinf → closedInner F := fun z => ⟨z.1.1, (hmem₀ z).1⟩
  let π₂ : Rinf → closedInner F' := fun z => ⟨z.1.2, (hmem₀ z).2⟩
  have hπ₁c : Continuous π₁ :=
    Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _
  have hπ₂c : Continuous π₂ :=
    Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) _
  have hπ₁b : Function.Bijective π₁ := by
    constructor
    · rintro ⟨⟨x, y⟩, hz⟩ ⟨⟨x', y'⟩, hz'⟩ he
      have h1 : x = x' := congrArg Subtype.val he
      subst h1
      have h2 := huniq hz hz'
      subst h2
      rfl
    · rintro ⟨x, hx⟩
      obtain ⟨y, hy⟩ := hex x hx
      exact ⟨⟨(x, y), hy⟩, rfl⟩
  have hπ₂b : Function.Bijective π₂ := by
    constructor
    · rintro ⟨⟨x, y⟩, hz⟩ ⟨⟨x', y'⟩, hz'⟩ he
      have h1 : y = y' := congrArg Subtype.val he
      subst h1
      have h2 := huniq' hz hz'
      subst h2
      rfl
    · rintro ⟨y, hy⟩
      obtain ⟨x, hx⟩ := hex' y hy
      exact ⟨⟨(x, y), hx⟩, rfl⟩
  have : CompactSpace (closedInner F) := isCompact_iff_compactSpace.mp (isCompact_closedInner hF)
  have : CompactSpace (closedInner F') := isCompact_iff_compactSpace.mp (isCompact_closedInner hF')
  let E₁ : Rinf ≃ₜ closedInner F :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective π₁ hπ₁b) hπ₁c
  let E₂ : Rinf ≃ₜ closedInner F' :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective π₂ hπ₂b) hπ₂c
  refine ⟨E₁.symm.trans E₂, fun x hxF => ?_⟩
  have hin : (x.1, h₀ x.1) ∈ Rinf := by
    refine mem_iInter.mpr fun n => ?_
    have hx : x.1 ∈ ⋃ q ∈ S n, closedInner q.1 := by
      rw [(hP n).cov]
      exact x.2
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp hx
    have hxq1 : x.1 ∈ q.1 := (hP n).top q hq ⟨hxq, hxF⟩
    have h1 := (hP n).bd q hq |>.1 hxq1
    rw [(hP n).ext hxF] at h1
    exact mem_iUnion₂.mpr ⟨q, hq, hxq, Or.inr h1⟩
  obtain ⟨z, hz⟩ := hπ₁b.2 x
  have hzs : E₁.symm x = z := by
    apply E₁.injective
    rw [E₁.apply_symm_apply]
    exact hz.symm
  show (E₂ (E₁.symm x)).1 = h₀ x.1
  rw [hzs]
  have h1 : z.1.1 = x.1 := congrArg Subtype.val hz
  have h2 : (z.1.1, z.1.2) ∈ Rinf := z.2
  rw [h1] at h2
  exact huniq h2 hin
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric Complex
theorem IsJordanParts.eq_of_cover {G : Set ℂ} (J : IsJordanParts G) {O I : Set ℂ} (hO : IsOpen O)
    (hI : IsOpen I) (hdis : Disjoint O I) (hcov : O ∪ I = Gᶜ) (hne : O.Nonempty)
    (hb : Bornology.IsBounded O) : inner G = O ∧ outer G = I := by
  have hsplit : ∀ {C : Set ℂ}, IsPreconnected C → C ⊆ Gᶜ → C ⊆ O ∨ C ⊆ I := by
    intro C hC hsub
    have hsub' : C ⊆ O ∪ I := hcov ▸ hsub
    by_cases hemp : (C ∩ O).Nonempty
    · exact Or.inl (hC.subset_left_of_subset_union hO hI hdis hsub' hemp)
    · right
      exact fun z hz => (hsub' hz).resolve_left fun h => hemp ⟨z, hz, h⟩
  have houter : outer G ⊆ I := by
    rcases hsplit J.isConnected_outer.isPreconnected J.outer_subset_compl with h | h
    · exact absurd (hb.subset h) J.not_isBounded_outer
    · exact h
  have hinner : inner G ⊆ O := by
    rcases hsplit J.isConnected_inner.isPreconnected J.inner_subset_compl with h | h
    · exact h
    · exfalso
      obtain ⟨z, hz⟩ := hne
      have hz' : z ∈ Gᶜ := hcov ▸ Or.inl hz
      rw [← J.union_eq] at hz'
      rcases hz' with h' | h'
      · exact Set.disjoint_left.mp hdis hz (h h')
      · exact Set.disjoint_left.mp hdis hz (houter h')
  constructor
  · refine Subset.antisymm hinner fun z hz => ?_
    have hz' : z ∈ Gᶜ := hcov ▸ Or.inl hz
    rw [← J.union_eq] at hz'
    exact hz'.resolve_right fun h => Set.disjoint_left.mp hdis hz (houter h)
  · refine Subset.antisymm houter fun z hz => ?_
    have hz' : z ∈ Gᶜ := hcov ▸ Or.inr hz
    rw [← J.union_eq] at hz'
    exact hz'.resolve_left fun h => Set.disjoint_left.mp hdis (hinner h) hz
theorem oArc_sphere : Nonempty (Circle ≃ₜ sphere (0 : ℂ) 1) := by
  have hemb : IsEmbedding fun w : Circle => (w : ℂ) := IsEmbedding.subtypeVal
  have hr : range (fun w : Circle => (w : ℂ)) = sphere 0 1 := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact mem_sphere_zero_iff_norm.mpr (Circle.norm_coe w)
    · intro hz
      exact ⟨⟨z, hz⟩, rfl⟩
  exact ⟨hemb.toHomeomorph.trans (Homeomorph.setCongr hr)⟩
theorem inner_sphere : inner (sphere (0 : ℂ) 1) = ball 0 1 := by
  obtain ⟨φ⟩ := oArc_sphere
  refine ((isJordanParts φ).eq_of_cover (I := (closedBall 0 1)ᶜ) isOpen_ball
    isClosed_closedBall.isOpen_compl ?_ ?_ ⟨0, by simp⟩ isBounded_ball).1
  · exact Set.disjoint_left.mpr fun z h1 h2 => h2 (ball_subset_closedBall h1)
  · ext z
    simp only [mem_union, mem_ball_zero_iff, mem_compl_iff, mem_closedBall_zero_iff,
      mem_sphere_zero_iff_norm]
    constructor
    · rintro (h | h) <;> intro h' <;> linarith
    · intro h
      rcases lt_trichotomy ‖z‖ 1 with h1 | h1 | h1
      · exact Or.inl h1
      · exact absurd h1 h
      · exact Or.inr (not_le.mpr h1)
theorem closedInner_sphere : closedInner (sphere (0 : ℂ) 1) = closedBall 0 1 := by
  rw [closedInner, inner_sphere, ball_union_sphere]
theorem exists_disc_push {c : ℂ} (hc : ‖c‖ < 1) :
    ∃ θ : ℂ → ℂ, Continuous θ ∧ BijOn θ (closedBall 0 1) (closedBall 0 1) ∧ θ 0 = c ∧
      ∀ z ∈ sphere (0 : ℂ) 1, θ z = z := by
  let θ : ℂ → ℂ := fun z => z + ((1 - ‖z‖ : ℝ) : ℂ) * c
  have hθc : Continuous θ := by fun_prop
  have hnorm : ∀ z, ‖z‖ ≤ 1 → ‖θ z‖ ≤ ‖z‖ + (1 - ‖z‖) * ‖c‖ := fun z hz => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hinj : InjOn θ univ := by
    intro z _ z' _ h
    by_contra hne
    have h1 : z - z' = ((‖z‖ - ‖z'‖ : ℝ) : ℂ) * c := by
      have : z + ((1 - ‖z‖ : ℝ) : ℂ) * c = z' + ((1 - ‖z'‖ : ℝ) : ℂ) * c := h
      push_cast at this ⊢
      linear_combination this
    have h2 : ‖z - z'‖ = |‖z‖ - ‖z'‖| * ‖c‖ := by
      rw [h1, norm_mul, norm_real, Real.norm_eq_abs]
    have h3 : |‖z‖ - ‖z'‖| ≤ ‖z - z'‖ := abs_norm_sub_norm_le z z'
    have h4 : 0 < ‖z - z'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have h5 : |‖z‖ - ‖z'‖| * ‖c‖ ≤ ‖z - z'‖ * ‖c‖ :=
      mul_le_mul_of_nonneg_right h3 (norm_nonneg c)
    nlinarith
  have hfix : ∀ z ∈ sphere (0 : ℂ) 1, θ z = z := fun z hz => by
    have : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    simp [θ, this]
  have hmaps : MapsTo θ (closedBall 0 1) (closedBall 0 1) := by
    intro z hz
    have hz' := mem_closedBall_zero_iff.mp hz
    refine mem_closedBall_zero_iff.mpr ((hnorm z hz').trans ?_)
    nlinarith [norm_nonneg c]
  have hopen : MapsTo θ (ball 0 1) (ball 0 1) := by
    intro z hz
    have hz' := mem_ball_zero_iff.mp hz
    refine mem_ball_zero_iff.mpr (lt_of_le_of_lt (hnorm z hz'.le) ?_)
    nlinarith [norm_nonneg c]
  have hzero : θ 0 = c := by simp [θ]
  refine ⟨θ, hθc, ⟨hmaps, hinj.mono (subset_univ _), ?_⟩, hzero, hfix⟩
  have hU : IsOpen (θ '' ball 0 1) :=
    isOpen_image_of_injOn isOpen_ball hθc.continuousOn (hinj.mono (subset_univ _))
  have hclosed : IsClosed (θ '' closedBall 0 1) :=
    ((isCompact_closedBall (0 : ℂ) 1).image hθc).isClosed
  have hball : ball (0 : ℂ) 1 ⊆ θ '' ball 0 1 := by
    refine (convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset hU
      ⟨c, mem_ball_zero_iff.mpr hc, 0, by simp, hzero⟩ ?_
    rintro y ⟨hy1, hy2⟩
    have hy3 : y ∈ θ '' closedBall 0 1 :=
      hclosed.closure_subset_iff.mpr (image_mono ball_subset_closedBall) hy1
    obtain ⟨z, hz, rfl⟩ := hy3
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz) with h | h
    · exact ⟨z, mem_ball_zero_iff.mpr h, rfl⟩
    · have hzs : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr h
      rw [hfix z hzs] at hy2
      exact absurd h (mem_ball_zero_iff.mp hy2).ne
  intro y hy
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hy) with h | h
  · obtain ⟨z, hz, rfl⟩ := hball (mem_ball_zero_iff.mpr h)
    exact ⟨z, ball_subset_closedBall hz, rfl⟩
  · exact ⟨y, hy, hfix y (mem_sphere_zero_iff_norm.mpr h)⟩
theorem exists_bdMatch {A B : Set ℂ} (e : A ≃ₜ B) :
    ∃ h k : ℂ → ℂ, BdMatch A B h k ∧ ∀ x : A, h x.1 = (e x).1 := by
  classical
  let h : ℂ → ℂ := fun z => if hz : z ∈ A then (e ⟨z, hz⟩).1 else 0
  let k : ℂ → ℂ := fun z => if hz : z ∈ B then (e.symm ⟨z, hz⟩).1 else 0
  have hv : ∀ x : A, h x.1 = (e x).1 := fun x => by simp [h]
  have kv : ∀ x : B, k x.1 = (e.symm x).1 := fun x => by simp [k]
  refine ⟨h, k, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hv⟩
  · intro z hz
    rw [hv ⟨z, hz⟩]
    exact (e _).2
  · intro z hz
    rw [kv ⟨z, hz⟩]
    exact (e.symm _).2
  · intro z hz
    show k (h z) = z
    rw [hv ⟨z, hz⟩, kv]
    simp
  · intro z hz
    show h (k z) = z
    rw [kv ⟨z, hz⟩, hv]
    simp
  · rw [continuousOn_iff_continuous_domRestrict]
    have : A.domRestrict h = fun x => (e x).1 := funext hv
    rw [this]
    exact continuous_subtype_val.comp e.continuous
  · rw [continuousOn_iff_continuous_domRestrict]
    have : B.domRestrict k = fun x => (e.symm x).1 := funext kv
    rw [this]
    exact continuous_subtype_val.comp e.symm.continuous
theorem exists_extension {F F' : Set ℂ} (hF : Nonempty (Circle ≃ₜ F))
    (hF' : Nonempty (Circle ≃ₜ F')) {h₀ k₀ : ℂ → ℂ} (m : BdMatch F F' h₀ k₀) :
    ∃ ψ : ℂ → ℂ, ContinuousOn ψ (closedInner F) ∧ BijOn ψ (closedInner F) (closedInner F') ∧
      EqOn ψ h₀ F := by
  obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_closedInner hF hF' m
  obtain ⟨ψ, χ, ⟨h1, h2, h3, h4, h5, -⟩, hv⟩ := exists_bdMatch Ψ
  have hsub : F ⊆ closedInner F := subset_union_right
  refine ⟨ψ, h5, ⟨h1, h3.injOn, h4.surjOn h2⟩, fun z hz => ?_⟩
  rw [hv ⟨z, hsub hz⟩]
  exact hΨ ⟨z, hsub hz⟩ hz
private noncomputable def invAt (a z : ℂ) : ℂ := a + z⁻¹
private theorem invAt_eq_iff {a z w : ℂ} : invAt a w = z ↔ w = (z - a)⁻¹ := by
  simp only [invAt]
  constructor
  · rintro rfl
    simp
  · rintro rfl
    simp
private theorem invAt_invAt {a z : ℂ} : invAt a (z - a)⁻¹ = z := invAt_eq_iff.mpr rfl
private theorem invAt_injective (a : ℂ) : Function.Injective (invAt a) := by
  intro w w' h
  have := invAt_eq_iff.mp h
  simpa [invAt] using this
private theorem invAt_zero (a : ℂ) : invAt a 0 = a := by simp [invAt]
private theorem continuousOn_invAt (a : ℂ) {A : Set ℂ} (hA : (0 : ℂ) ∉ A) :
    ContinuousOn (invAt a) A :=
  continuousOn_const.add (continuousOn_id.inv₀ fun _ hz h => hA (h ▸ hz))
private theorem oArc_preimage_invAt {F : Set ℂ} (φ : Circle ≃ₜ F) {a : ℂ} (ha : a ∉ F) :
    Nonempty (Circle ≃ₜ invAt a ⁻¹' F) := by
  let f : Circle → ℂ := fun w => ((φ w).1 - a)⁻¹
  have hne : ∀ w, (φ w).1 - a ≠ 0 := fun w h => ha (sub_eq_zero.mp h ▸ (φ w).2)
  have hc : Continuous f :=
    ((continuous_subtype_val.comp φ.continuous).sub continuous_const).inv₀ hne
  have hi : Function.Injective f := by
    intro w w' h
    have h1 : (φ w).1 - a = (φ w').1 - a := inv_injective h
    exact φ.injective (Subtype.ext (sub_left_inj.mp h1))
  have hr : range f = invAt a ⁻¹' F := by
    ext w
    constructor
    · rintro ⟨v, rfl⟩
      show invAt a _ ∈ F
      rw [invAt_invAt]
      exact (φ v).2
    · intro hw
      obtain ⟨v, hv⟩ := φ.surjective ⟨_, hw⟩
      refine ⟨v, ?_⟩
      show ((φ v).1 - a)⁻¹ = w
      rw [hv]
      exact (invAt_eq_iff.mp rfl).symm
  exact ⟨(hc.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)⟩
private theorem inner_preimage_invAt {F : Set ℂ} (φ : Circle ≃ₜ F) {a : ℂ} (ha : a ∈ inner F) :
    inner (invAt a ⁻¹' F) = invAt a ⁻¹' outer F ∪ {0} := by
  have J := isJordanParts φ
  have haF : a ∉ F := J.inner_subset_compl ha
  obtain ⟨φ'⟩ := oArc_preimage_invAt φ haF
  have J' := isJordanParts φ'
  have hdisj : ∀ {z}, z ∈ inner F → z ∉ outer F := fun h h' => Set.disjoint_left.mp J.disjoint h h'
  have hsplit : ∀ {z}, z ∉ F → z ∈ inner F ∨ z ∈ outer F := fun {z} hz => by
    have : z ∈ Fᶜ := hz
    rwa [← J.union_eq] at this
  have hopen : ∀ {U : Set ℂ}, IsOpen U → IsOpen ((invAt a ⁻¹' U) \ {0}) := by
    intro U hU
    have h1 := (continuousOn_invAt a (A := {0}ᶜ) (by simp)).isOpen_inter_preimage
      isOpen_compl_singleton hU
    have h2 : {0}ᶜ ∩ invAt a ⁻¹' U = (invAt a ⁻¹' U) \ {0} := by
      ext z
      simp only [mem_inter_iff, mem_compl_iff, mem_sdiff]
      tauto
    rwa [h2] at h1
  have hd : ∀ w : ℂ, dist (invAt a w) a = ‖w‖⁻¹ := fun w => by
    rw [dist_eq_norm, invAt, add_sub_cancel_left, norm_inv]
  obtain ⟨R₀, hR₀⟩ := J.isCompact_closure_inner.isBounded.subset_closedBall a
  have hR : 0 < max R₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set R := max R₀ 1 with hRdef
  have hfar : ∀ w : ℂ, w ≠ 0 → ‖w‖ < 1 / R → invAt a w ∈ outer F := by
    intro w hw hwR
    have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have h1 : ‖w‖ * ‖w‖⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
    have h2 : ‖w‖ * R < 1 := (lt_div_iff₀ hR).mp hwR
    have h3 : R < ‖w‖⁻¹ := by
      by_contra hn
      have := mul_le_mul_of_nonneg_left (not_lt.mp hn) hpos.le
      linarith
    have h4 : invAt a w ∉ inner F ∪ F := fun hin => by
      have h5 := hR₀ hin
      rw [mem_closedBall, hd] at h5
      exact absurd (h5.trans (le_max_left _ _)) (not_le.mpr h3)
    exact (hsplit fun h => h4 (Or.inr h)).resolve_left fun h => h4 (Or.inl h)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp J.isOpen_inner a ha
  have hOopen : IsOpen (invAt a ⁻¹' outer F ∪ {0}) := by
    have heq : invAt a ⁻¹' outer F ∪ {0} = (invAt a ⁻¹' outer F \ {0}) ∪ ball 0 (1 / R) := by
      ext w
      by_cases hw : w = 0
      · subst hw
        simp [hR]
      · have h1 := hfar w hw
        simp only [mem_union, mem_preimage, mem_singleton_iff, hw, or_false, mem_sdiff,
          not_false_eq_true, and_true, mem_ball_zero_iff]
        tauto
    rw [heq]
    exact (hopen J.isOpen_outer).union isOpen_ball
  refine (J'.eq_of_cover (I := invAt a ⁻¹' inner F \ {0}) hOopen (hopen J.isOpen_inner) ?_ ?_
    ⟨0, Or.inr rfl⟩ ?_).1
  · refine Set.disjoint_left.mpr ?_
    rintro w (h1 | h1) ⟨h2, h3⟩
    · exact hdisj h2 h1
    · exact h3 h1
  · ext w
    constructor
    · rintro ((h1 | h1) | ⟨h1, -⟩)
      · exact fun h => J.outer_subset_compl h1 h
      · rw [mem_singleton_iff.mp h1]
        show invAt a 0 ∉ F
        rwa [invAt_zero]
      · exact fun h => J.inner_subset_compl h1 h
    · intro hw
      by_cases h0 : w = 0
      · exact Or.inl (Or.inr h0)
      · rcases hsplit hw with h | h
        · exact Or.inr ⟨h, h0⟩
        · exact Or.inl (Or.inl h)
  · refine (isBounded_closedBall (x := (0 : ℂ)) (r := 1 / δ)).subset ?_
    rintro w (h1 | h1)
    · by_cases h0 : w = 0
      · subst h0
        simp [hδ.le]
      · rw [mem_closedBall_zero_iff, le_div_iff₀ hδ]
        have hpos : 0 < ‖w‖ := norm_pos_iff.mpr h0
        have h2 : ‖w‖ * ‖w‖⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
        have h3 : δ ≤ ‖w‖⁻¹ := by
          by_contra hn
          have h4 : invAt a w ∈ ball a δ := by
            rw [mem_ball, hd]
            exact not_le.mp hn
          exact hdisj (hball h4) h1
        have := mul_le_mul_of_nonneg_left h3 hpos.le
        linarith
    · rw [mem_singleton_iff.mp h1]
      simp [hδ.le]
theorem exists_homeomorph_of_bdMatch {F : Set ℂ} (hF : Nonempty (Circle ≃ₜ F)) {h₀ k₀ : ℂ → ℂ}
    (m : BdMatch (sphere 0 1) F h₀ k₀) : ∃ G : ℂ ≃ₜ ℂ, EqOn G h₀ (sphere 0 1) := by
  classical
  obtain ⟨φ⟩ := id hF
  have J := isJordanParts φ
  obtain ⟨a, ha⟩ := J.isConnected_inner.nonempty
  have haF : a ∉ F := J.inner_subset_compl ha
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := id m
  obtain ⟨ψ, ψc, ψb, ψe⟩ := exists_extension oArc_sphere hF m
  rw [closedInner_sphere] at ψc ψb
  set Fs := invAt a ⁻¹' F with hFs
  have h0F : (0 : ℂ) ∉ Fs := by
    show invAt a 0 ∉ F
    rwa [invAt_zero]
  have hs : ∀ {z : ℂ}, z ∈ sphere (0 : ℂ) 1 → z⁻¹ ∈ sphere (0 : ℂ) 1 := fun {z} hz => by
    rw [mem_sphere_zero_iff_norm] at hz ⊢
    rw [norm_inv, hz, inv_one]
  have hs0 : ∀ {z : ℂ}, z ∈ sphere (0 : ℂ) 1 → z ≠ 0 := fun {z} hz h => by
    rw [h, mem_sphere_zero_iff_norm, norm_zero] at hz
    exact zero_ne_one hz
  let hs' : ℂ → ℂ := fun z => (h₀ z⁻¹ - a)⁻¹
  let ks' : ℂ → ℂ := fun w => (k₀ (invAt a w))⁻¹
  have hmem : ∀ {z : ℂ}, z ∈ sphere (0 : ℂ) 1 → invAt a (hs' z) = h₀ z⁻¹ := fun _ => invAt_invAt
  have hc1 : ContinuousOn (fun z : ℂ => h₀ z⁻¹) (sphere 0 1) :=
    m5.comp (continuousOn_id.inv₀ fun z hz => hs0 hz) fun z hz => hs hz
  have ms : BdMatch (sphere 0 1) Fs hs' ks' := by
    refine ⟨fun z hz => ?_, fun w hw => hs (m2 hw), fun z hz => ?_, fun w hw => ?_, ?_, ?_⟩
    · show invAt a (hs' z) ∈ F
      rw [hmem hz]
      exact m1 (hs hz)
    · show ks' (hs' z) = z
      simp only [ks']
      rw [hmem hz, m3 (hs hz), inv_inv]
    · show hs' (ks' w) = w
      simp only [hs', ks']
      rw [inv_inv, m4 hw]
      exact (invAt_eq_iff.mp rfl).symm
    · exact (hc1.sub continuousOn_const).inv₀ fun z hz h =>
        haF (by
          have h' : h₀ z⁻¹ = a := sub_eq_zero.mp h
          rw [← h']
          exact m1 (hs hz))
    · exact (m6.comp (continuousOn_invAt a h0F) fun w hw => hw).inv₀ fun w hw => hs0 (m2 hw)
  have hFs' := oArc_preimage_invAt φ haF
  obtain ⟨ψ', ψ'c, ψ'b, ψ'e⟩ := exists_extension oArc_sphere hFs' ms
  rw [closedInner_sphere] at ψ'c ψ'b
  obtain ⟨φ'⟩ := id hFs'
  have hin : inner Fs = invAt a ⁻¹' outer F ∪ {0} := inner_preimage_invAt φ ha
  have h0in : (0 : ℂ) ∈ closedInner Fs := Or.inl (hin ▸ Or.inr rfl)
  obtain ⟨c, hc, hc0⟩ := ψ'b.2.2 h0in
  have hclt : ‖c‖ < 1 := by
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp hc) fun h => h0F ?_
    have hcs : c ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr h
    rw [← hc0, ψ'e hcs]
    exact ms.1 hcs
  obtain ⟨θ, θc, θb, θ0, θe⟩ := exists_disc_push hclt
  let χ : ℂ → ℂ := ψ' ∘ θ
  have χc : ContinuousOn χ (closedBall 0 1) := ψ'c.comp θc.continuousOn θb.1
  have χb : BijOn χ (closedBall 0 1) (closedInner Fs) := ψ'b.comp θb
  have χ0 : χ 0 = 0 := by
    show ψ' (θ 0) = 0
    rw [θ0, hc0]
  have χe : EqOn χ hs' (sphere 0 1) := fun z hz => by
    show ψ' (θ z) = hs' z
    rw [θe z hz, ψ'e hz]
  have hinv : ∀ {z : ℂ}, 1 ≤ ‖z‖ → z⁻¹ ∈ closedBall (0 : ℂ) 1 ∧ z⁻¹ ≠ 0 := fun {z} hz => by
    have hz0 : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le one_pos hz)
    refine ⟨?_, inv_ne_zero hz0⟩
    rw [mem_closedBall_zero_iff, norm_inv]
    exact inv_le_one_of_one_le₀ hz
  have h00 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hχne : ∀ {v : ℂ}, v ∈ closedBall (0 : ℂ) 1 → v ≠ 0 → χ v ≠ 0 := fun hv hv0 h =>
    hv0 (χb.2.1 hv h00 (h.trans χ0.symm))
  have hχF : ∀ {v : ℂ}, v ∈ closedBall (0 : ℂ) 1 → χ v ∈ Fs → v ∈ sphere (0 : ℂ) 1 := by
    intro v hv hvF
    have hk : ks' (χ v) ∈ sphere (0 : ℂ) 1 := ms.2.1 hvF
    have h1 : χ (ks' (χ v)) = χ v := by
      rw [χe hk]
      exact ms.2.2.2.1 hvF
    have h2 := χb.2.1 (sphere_subset_closedBall hk) hv h1
    rwa [h2] at hk
  have hout : ∀ {z : ℂ}, 1 < ‖z‖ → invAt a (χ z⁻¹) ∈ outer F := by
    intro z hz
    obtain ⟨hv, hv0⟩ := hinv hz.le
    have hvs : z⁻¹ ∉ sphere (0 : ℂ) 1 := fun h => by
      rw [mem_sphere_zero_iff_norm, norm_inv] at h
      have := inv_lt_one_of_one_lt₀ hz
      linarith
    rcases χb.1 hv with h | h
    · rw [hin] at h
      exact h.resolve_right (hχne hv hv0)
    · exact absurd (hχF hv h) hvs
  let G : ℂ → ℂ := fun z => if ‖z‖ ≤ 1 then ψ z else invAt a (χ z⁻¹)
  have Gin : ∀ {z : ℂ}, ‖z‖ ≤ 1 → G z = ψ z := fun {z} hz => by simp only [G, hz, ite_true]
  have Gout : ∀ {z : ℂ}, 1 < ‖z‖ → G z = invAt a (χ z⁻¹) := fun {z} hz => by
    simp only [G, not_le.mpr hz, ite_false]
  have hGe : EqOn G h₀ (sphere 0 1) := fun z hz => by
    rw [Gin (mem_sphere_zero_iff_norm.mp hz).le]
    exact ψe hz
  have hagree : ∀ {z : ℂ}, 1 ≤ ‖z‖ → G z = invAt a (χ z⁻¹) := by
    intro z hz
    rcases lt_or_eq_of_le hz with h | h
    · exact Gout h
    · have hzs : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr h.symm
      rw [hGe hzs, χe (hs hzs), hmem (hs hzs), inv_inv]
  have Gc : Continuous G := by
    have hc1 : ContinuousOn G (closedBall 0 1) :=
      ψc.congr fun z hz => Gin (mem_closedBall_zero_iff.mp hz)
    have hc2 : ContinuousOn G {z : ℂ | 1 ≤ ‖z‖} := by
      refine ContinuousOn.congr ?_ fun z hz => hagree hz
      have hi : ContinuousOn (fun z : ℂ => z⁻¹) {z : ℂ | 1 ≤ ‖z‖} :=
        continuousOn_id.inv₀ fun z hz => norm_pos_iff.mp (lt_of_lt_of_le one_pos hz)
      have hχi : ContinuousOn (fun z : ℂ => χ z⁻¹) {z : ℂ | 1 ≤ ‖z‖} :=
        χc.comp hi fun z hz => (hinv hz).1
      exact (continuousOn_invAt a (A := {0}ᶜ) (by simp)).comp hχi fun z hz =>
        hχne (hinv hz).1 (hinv hz).2
    have hcl : IsClosed {z : ℂ | 1 ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
    have hun := hc1.union_of_isClosed hc2 isClosed_closedBall hcl
    have hu : closedBall (0 : ℂ) 1 ∪ {z : ℂ | 1 ≤ ‖z‖} = univ := by
      ext z
      simp only [mem_union, mem_closedBall_zero_iff, mem_ofPred_eq, mem_univ, iff_true]
      exact le_total _ _
    rwa [hu, continuousOn_univ] at hun
  have hdisj : ∀ {z}, z ∈ closedInner F → z ∉ outer F := by
    rintro z (h | h) h'
    · exact Set.disjoint_left.mp J.disjoint h h'
    · exact J.outer_subset_compl h' h
  have Gi : Function.Injective G := by
    intro z z' he
    rcases le_or_gt ‖z‖ 1 with h1 | h1 <;> rcases le_or_gt ‖z'‖ 1 with h2 | h2
    · rw [Gin h1, Gin h2] at he
      exact ψb.2.1 (mem_closedBall_zero_iff.mpr h1) (mem_closedBall_zero_iff.mpr h2) he
    · rw [Gin h1, Gout h2] at he
      exact absurd (hout h2) (he ▸ hdisj (ψb.1 (mem_closedBall_zero_iff.mpr h1)))
    · rw [Gout h1, Gin h2] at he
      exact absurd (hout h1) (he.symm ▸ hdisj (ψb.1 (mem_closedBall_zero_iff.mpr h2)))
    · rw [Gout h1, Gout h2] at he
      have h3 := χb.2.1 (hinv h1.le).1 (hinv h2.le).1 (invAt_injective a he)
      exact inv_injective h3
  have Gs : Function.Surjective G := by
    intro y
    by_cases hy : y ∈ closedInner F
    · obtain ⟨z, hz, rfl⟩ := ψb.2.2 hy
      exact ⟨z, Gin (mem_closedBall_zero_iff.mp hz)⟩
    have hyF : y ∉ F := fun h => hy (Or.inr h)
    have hyo : y ∈ outer F := by
      have : y ∈ Fᶜ := hyF
      rw [← J.union_eq] at this
      exact this.resolve_left fun h => hy (Or.inl h)
    let w := (y - a)⁻¹
    have hwy : invAt a w = y := invAt_invAt
    have hw : w ∈ closedInner Fs := Or.inl (by
      rw [hin]
      exact Or.inl (show invAt a w ∈ outer F by rwa [hwy]))
    obtain ⟨v, hv, hvw⟩ := χb.2.2 hw
    have hw0 : w ≠ 0 := fun h => by
      rw [h, invAt_zero] at hwy
      exact hdisj (Or.inl ha) (hwy ▸ hyo)
    have hv0 : v ≠ 0 := fun h => hw0 (by rw [← hvw, h, χ0])
    have hvs : v ∉ sphere (0 : ℂ) 1 := fun h => by
      have h1 : χ v ∈ Fs := by
        rw [χe h]
        exact ms.1 h
      rw [hvw] at h1
      exact hyF (hwy ▸ h1)
    have hvn : ‖v‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp hv)
      fun h => hvs (mem_sphere_zero_iff_norm.mpr h)
    have hz : 1 < ‖v⁻¹‖ := by
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hv0)).mpr hvn
    refine ⟨v⁻¹, ?_⟩
    rw [Gout hz, inv_inv, hvw, hwy]
  have Go : IsOpenMap G := fun U hU =>
    isOpen_image_of_injOn hU Gc.continuousOn Gi.injOn
  exact ⟨(Equiv.ofBijective G ⟨Gi, Gs⟩).toHomeomorphOfContinuousOpen Gc Go, hGe⟩
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric

theorem exists_homeomorph_image {S : Type} {T : Type} [TopologicalSpace S] [TopologicalSpace T]
    {Δ : Set S} {f : S → T} {f' : T → S} (hf : ContinuousOn f Δ) (hf' : ContinuousOn f' (f '' Δ))
    (hl : LeftInvOn f' f Δ) : ∃ e : Δ ≃ₜ f '' Δ, ∀ x, (e x).1 = f x.1 := by
  have hmem : ∀ y : f '' Δ, f' y.1 ∈ Δ := by
    rintro ⟨_, x, hx, rfl⟩
    show f' (f x) ∈ Δ
    rw [hl hx]
    exact hx
  refine ⟨⟨⟨fun x => ⟨f x.1, mem_image_of_mem f x.2⟩, fun y => ⟨f' y.1, hmem y⟩, fun x => ?_,
    ?_⟩, ?_, ?_⟩, fun _ => rfl⟩
  · exact Subtype.ext (hl x.2)
  · rintro ⟨_, x, hx, rfl⟩
    refine Subtype.ext ?_
    show f (f' (f x)) = f x
    rw [hl hx]
  · exact Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hf) _
  · exact Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp hf') _
theorem IsClosedDisc.image {S : Type} {T : Type} [TopologicalSpace S] [TopologicalSpace T]
    {Δ : Set S} (hΔ : IsClosedDisc Δ) {f : S → T} {f' : T → S} (hf : ContinuousOn f Δ)
    (hf' : ContinuousOn f' (f '' Δ)) (hl : LeftInvOn f' f Δ) :
    IsClosedDisc (f '' Δ) ∧ discBd (f '' Δ) = f '' discBd Δ := by
  obtain ⟨e, he⟩ := exists_homeomorph_image hf hf' hl
  obtain ⟨φ⟩ := hΔ
  refine ⟨⟨φ.trans e⟩, ?_⟩
  rw [disc_boundary (f '' Δ) (φ.trans e), disc_boundary Δ φ, image_image]
  exact image_congr fun x _ => he (φ x)
theorem IsOArc.image {S : Type} {T : Type} [TopologicalSpace S] [TopologicalSpace T]
    {F : Set S} (hF : IsOArc F) {f : S → T} {f' : T → S} (hf : ContinuousOn f F)
    (hf' : ContinuousOn f' (f '' F)) (hl : LeftInvOn f' f F) : IsOArc (f '' F) := by
  obtain ⟨e, -⟩ := exists_homeomorph_image hf hf' hl
  obtain ⟨φ⟩ := hF
  exact ⟨φ.trans e⟩
theorem image_connectedComponentIn {S : Type} {T : Type} [TopologicalSpace S]
    [TopologicalSpace T] {X : Set S} {f : S → T} {f' : T → S} (hf : ContinuousOn f X)
    (hf' : ContinuousOn f' (f '' X)) (hl : LeftInvOn f' f X) {x : S} (hx : x ∈ X) :
    f '' connectedComponentIn X x = connectedComponentIn (f '' X) (f x) := by
  have hsub : connectedComponentIn X x ⊆ X := connectedComponentIn_subset X x
  have hsub' : connectedComponentIn (f '' X) (f x) ⊆ f '' X := connectedComponentIn_subset _ _
  have hxm : x ∈ connectedComponentIn X x := mem_connectedComponentIn hx
  have hfm : f x ∈ f '' X := mem_image_of_mem f hx
  have hym : f x ∈ connectedComponentIn (f '' X) (f x) := mem_connectedComponentIn hfm
  have h1 : f '' connectedComponentIn X x ⊆ connectedComponentIn (f '' X) (f x) :=
    IsPreconnected.subset_connectedComponentIn
      (isPreconnected_connectedComponentIn.image f (hf.mono hsub)) (mem_image_of_mem f hxm)
      (image_mono hsub)
  have h2 : f' '' connectedComponentIn (f '' X) (f x) ⊆ connectedComponentIn X x := by
    refine IsPreconnected.subset_connectedComponentIn
      (isPreconnected_connectedComponentIn.image f' (hf'.mono hsub')) ⟨f x, hym, hl hx⟩ ?_
    refine (image_mono hsub').trans ?_
    rw [hl.image_image]
  refine Subset.antisymm h1 fun y hy => ?_
  obtain ⟨z, hz, rfl⟩ := hsub' hy
  exact ⟨z, by simpa [hl hz] using h2 (mem_image_of_mem f' hy), rfl⟩
theorem componentsIn_image {S : Type} {T : Type} [TopologicalSpace S]
    [TopologicalSpace T] {X : Set S} {f : S → T} {f' : T → S} (hf : ContinuousOn f X)
    (hf' : ContinuousOn f' (f '' X)) (hl : LeftInvOn f' f X) :
    componentsIn (f '' X) = (fun C => f '' C) '' componentsIn X := by
  ext C
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, image_connectedComponentIn hf hf' hl hx⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, mem_image_of_mem f hx, (image_connectedComponentIn hf hf' hl hx).symm⟩
theorem BdMatch.image_eq {F F' : Set ℂ} {h k : ℂ → ℂ} (m : BdMatch F F' h k) : h '' F = F' := by
  refine Subset.antisymm (image_subset_iff.mpr m.1) fun w hw => ?_
  exact ⟨k w, m.2.1 hw, m.2.2.2.1 hw⟩
theorem BdMatch.leftInvOn {F F' : Set ℂ} {h k : ℂ → ℂ} (m : BdMatch F F' h k) : LeftInvOn k h F :=
  m.2.2.1
theorem isClosedDisc_closedBall : IsClosedDisc (closedBall (0 : ℂ) 1) ∧
    discBd (closedBall (0 : ℂ) 1) = sphere 0 1 := by
  have h0 : IsClosedDisc ClosedUnitDisc := ⟨Homeomorph.refl _⟩
  have hb : discBd ClosedUnitDisc = UnitCircle := by
    rw [discBd, bd_closedUnitDisc]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      have hx' : x ∈ ClosedUnitDisc := sphere_subset_closedBall hx
      exact ⟨⟨x, hx'⟩, hx, rfl⟩
  have himg : ∀ {r : ℝ}, complexPlane.symm '' closedBall 0 r = closedBall 0 r := by
    intro r
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
      exact mem_closedBall_zero_iff.mp hx
    · intro hz
      refine ⟨complexPlane z, ?_, complexPlane.symm_apply_apply z⟩
      rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]
      exact mem_closedBall_zero_iff.mp hz
  have himg' : complexPlane.symm '' UnitCircle = sphere 0 1 := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      exact mem_sphere_zero_iff_norm.mp hx
    · intro hz
      refine ⟨complexPlane z, ?_, complexPlane.symm_apply_apply z⟩
      rw [UnitCircle, mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
      exact mem_sphere_zero_iff_norm.mp hz
  have := h0.image (f := complexPlane.symm) (f' := complexPlane)
    complexPlane.symm.continuous.continuousOn complexPlane.continuous.continuousOn
    fun x _ => complexPlane.apply_symm_apply x
  rw [hb, himg', ClosedUnitDisc, himg] at this
  exact this
theorem isClosedDisc_closedInner {G : Set ℂ} (hG : Nonempty (Circle ≃ₜ G)) :
    IsClosedDisc (closedInner G) ∧ discBd (closedInner G) = G := by
  obtain ⟨φ₀⟩ := oArc_sphere
  obtain ⟨φ⟩ := id hG
  obtain ⟨h₀, k₀, m, -⟩ := exists_bdMatch (φ₀.symm.trans φ)
  obtain ⟨ψ, χ, m', he⟩ := exists_bdMatch_closedInner ⟨φ₀⟩ hG m
  rw [closedInner_sphere] at m'
  have himg := m'.image_eq
  obtain ⟨h1, h2⟩ := isClosedDisc_closedBall.1.image m'.2.2.2.2.1
    (by rw [himg]; exact m'.2.2.2.2.2) m'.leftInvOn
  rw [himg, isClosedDisc_closedBall.2, he.image_eq, m.image_eq] at h2
  rw [himg] at h1
  exact ⟨h1, h2⟩
theorem subset_of_side {T : Type} [TopologicalSpace T] {C W G : Set T} (hC : IsPreconnected C) (hW : IsOpen W)
    (hcl : IsClosed (W ∪ G)) (hCG : Disjoint C G) (hne : (C ∩ W).Nonempty) : C ⊆ W := by
  have hsub : C ⊆ W ∪ (W ∪ G)ᶜ := fun z hz => by
    by_cases h : z ∈ W
    · exact Or.inl h
    · exact Or.inr fun h' => h'.elim h (Set.disjoint_left.mp hCG hz)
  exact hC.subset_left_of_subset_union hW hcl.isOpen_compl
    (Set.disjoint_left.mpr fun z h h' => h' (Or.inl h)) hsub hne
theorem eq_closedInner_of_discBd {Δ G : Set ℂ} (hG : Nonempty (Circle ≃ₜ G)) (hΔ : IsClosedDisc Δ)
    (hb : discBd Δ = G) : Δ = closedInner G := by
  obtain ⟨φ⟩ := hG
  have J := isJordanParts φ
  obtain ⟨h, g, hh, hg, hhm, hgm, hgh, hhg, hbdh⟩ := hΔ.exists_chart
  have hginj : InjOn g (closedBall 0 1) := (show LeftInvOn h g (closedBall 0 1) from hhg).injOn
  have hgs : g '' sphere 0 1 = G := by
    rw [← hbdh, hgh.image_image' ?_, hb]
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  let W := g '' ball 0 1
  have hsplit : ball (0 : ℂ) 1 ∪ sphere 0 1 = closedBall 0 1 := ball_union_sphere
  have hW : IsOpen W := isOpen_image_of_injOn isOpen_ball
    (hg.mono ball_subset_closedBall) (hginj.mono ball_subset_closedBall)
  have hΔeq : g '' closedBall 0 1 = Δ := by
    refine Subset.antisymm (image_subset_iff.mpr hgm) fun x hx => ?_
    exact ⟨h x, hhm hx, hgh hx⟩
  have hun : W ∪ G = Δ := by
    rw [← hgs, ← image_union, hsplit, hΔeq]
  have hcomp : IsCompact Δ := by
    rw [← hΔeq]
    exact (isCompact_closedBall 0 1).image_of_continuousOn hg
  have hcl : IsClosed (W ∪ G) := hun ▸ hcomp.isClosed
  have hdis : Disjoint W G := by
    rw [← hgs]
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have := hginj (sphere_subset_closedBall hy) (ball_subset_closedBall hx) he
    subst this
    exact (mem_ball_zero_iff.mp hx).ne (mem_sphere_zero_iff_norm.mp hy)
  have hWc : IsPreconnected W :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image g (hg.mono ball_subset_closedBall)
  have hWne : W.Nonempty := ⟨g 0, 0, by simp, rfl⟩
  have hsub : W ⊆ inner G ∪ outer G := by
    rw [J.union_eq]
    exact fun z hz hzG => Set.disjoint_left.mp hdis hz hzG
  have hWin : W ⊆ inner G := by
    rcases (isPreconnected_iff_subset_of_disjoint.mp hWc) _ _ J.isOpen_inner J.isOpen_outer hsub
      (by rw [J.disjoint.inter_eq]; simp) with h1 | h1
    · exact h1
    · exfalso
      obtain ⟨z, hz⟩ := hWne
      have h2 := subset_of_side J.isConnected_outer.isPreconnected hW hcl
        (Set.disjoint_left.mpr fun z hz hzG => J.outer_subset_compl hz hzG) ⟨z, h1 hz, hz⟩
      exact J.not_isBounded_outer ((hcomp.isBounded.subset (hun ▸ subset_union_left)).subset h2)
  obtain ⟨z, hz⟩ := hWne
  have h2 := subset_of_side J.isConnected_inner.isPreconnected hW hcl
    (Set.disjoint_left.mpr fun z hz hzG => J.inner_subset_compl hz hzG) ⟨z, hWin hz, hz⟩
  rw [← hun, Subset.antisymm hWin h2]
  rfl
theorem outer_sphere : outer (sphere (0 : ℂ) 1) = (closedBall 0 1)ᶜ := by
  obtain ⟨φ⟩ := oArc_sphere
  have J := isJordanParts φ
  ext z
  have h1 : z ∈ inner (sphere (0 : ℂ) 1) ↔ ‖z‖ < 1 := by
    rw [inner_sphere, mem_ball_zero_iff]
  constructor
  · intro hz hz'
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz') with h | h
    · exact Set.disjoint_left.mp J.disjoint (h1.mpr h) hz
    · exact J.outer_subset_compl hz (mem_sphere_zero_iff_norm.mpr h)
  · intro hz
    have : z ∈ (sphere (0 : ℂ) 1)ᶜ := fun h => hz (sphere_subset_closedBall h)
    rw [← J.union_eq] at this
    exact this.resolve_left fun h => hz (ball_subset_closedBall (inner_sphere ▸ h))
theorem closedInner_subset_closedBall {G : Set ℂ} (hG : Nonempty (Circle ≃ₜ G))
    (hsub : G ⊆ closedBall 0 1) : closedInner G ⊆ closedBall 0 1 := by
  obtain ⟨φ⟩ := hG
  obtain ⟨φ₀⟩ := oArc_sphere
  have J := isJordanParts φ
  have J₀ := isJordanParts φ₀
  have hconn : IsPreconnected (closedBall (0 : ℂ) 1)ᶜ := by
    rw [← outer_sphere]
    exact J₀.isConnected_outer.isPreconnected
  have hdis : (closedBall (0 : ℂ) 1)ᶜ ⊆ inner G ∪ outer G := by
    rw [J.union_eq]
    exact fun z hz hzG => hz (hsub hzG)
  have hout : (closedBall (0 : ℂ) 1)ᶜ ⊆ outer G := by
    rcases (isPreconnected_iff_subset_of_disjoint.mp hconn) _ _ J.isOpen_inner J.isOpen_outer hdis
      (by rw [J.disjoint.inter_eq]; simp) with h | h
    · refine absurd (J.isBounded_inner.subset h) ?_
      rw [← outer_sphere]
      exact J₀.not_isBounded_outer
    · exact h
  rintro z (hz | hz)
  · by_contra hn
    exact Set.disjoint_left.mp J.disjoint hz (hout hn)
  · exact hsub hz
private theorem exists_sphere_mem_component {G : Set ℂ} (φ : Circle ≃ₜ G) {x : ℂ}
    (hx : x ∈ outer G) (hx1 : ‖x‖ ≤ 1) :
    ∃ y ∈ sphere (0 : ℂ) 1, y ∈ connectedComponentIn (closedBall 0 1 \ G) x := by
  have J := isJordanParts φ
  have hpath : IsPathConnected (outer G) :=
    (J.isOpen_outer.isConnected_iff_isPathConnected).mp J.isConnected_outer
  obtain ⟨w, hw, hw1⟩ : ∃ w ∈ outer G, 1 < ‖w‖ := by
    by_contra hn
    push Not at hn
    exact J.not_isBounded_outer ((isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset
      fun z hz => mem_closedBall_zero_iff.mpr (hn z hz))
  obtain ⟨p, hp⟩ := hpath.joinedIn x hx w hw
  have hT : IsCompact {t : unitInterval | 1 ≤ ‖p t‖} :=
    (isClosed_le continuous_const p.continuous.norm).isCompact
  obtain ⟨t, ht, hmin⟩ := hT.exists_isLeast ⟨1, by simpa using hw1.le⟩
  have hle : ∀ s ≤ t, ‖p s‖ ≤ 1 := by
    have hcl : IsClosed {s : unitInterval | ‖p s‖ ≤ 1} := isClosed_le p.continuous.norm continuous_const
    have hlt : Iio t ⊆ {s : unitInterval | ‖p s‖ ≤ 1} := fun s hs => by
      by_contra hn
      have h1 : 1 ≤ ‖p s‖ := le_of_lt (not_le.mp hn)
      exact absurd (hmin h1) (not_le.mpr hs)
    intro s hs
    rcases eq_or_ne t 0 with h0 | h0
    · have hs0 : s = 0 := le_antisymm (h0 ▸ hs) (show (0 : unitInterval) ≤ s from unitInterval.nonneg')
      subst hs0
      simpa using hx1
    · have hne : (Iio t).Nonempty := ⟨0, bot_lt_iff_ne_bot.mpr h0⟩
      have hc := closure_minimal hlt hcl
      rw [closure_Iio' hne] at hc
      exact hc hs
  refine ⟨p t, mem_sphere_zero_iff_norm.mpr (le_antisymm (hle t le_rfl) ht), ?_⟩
  have hsub' : p '' Iic t ⊆ closedBall 0 1 \ G := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨mem_closedBall_zero_iff.mpr (hle s hs), J.outer_subset_compl (hp s)⟩
  exact (isPreconnected_Iic.image p p.continuous.continuousOn).subset_connectedComponentIn
    ⟨0, (show (0 : unitInterval) ≤ t from unitInterval.nonneg'), by simp⟩ hsub' ⟨t, Set.mem_Iic.mpr le_rfl, rfl⟩
theorem components_closedBall_sdiff {G : Set ℂ} (hG : Nonempty (Circle ≃ₜ G))
    (hsub : G ⊆ closedBall 0 1) :
    inner G ∈ componentsIn (closedBall 0 1 \ G) ∧ Disjoint (inner G) (sphere 0 1) ∧
      ∀ C ∈ componentsIn (closedBall 0 1 \ G), Disjoint C (sphere 0 1) → C = inner G := by
  obtain ⟨φ⟩ := id hG
  have J := isJordanParts φ
  have hin : inner G ⊆ closedBall 0 1 \ G := fun z hz =>
    ⟨closedInner_subset_closedBall hG hsub (Or.inl hz), J.inner_subset_compl hz⟩
  have hcomp : ∀ x ∈ inner G, connectedComponentIn (closedBall 0 1 \ G) x = inner G := by
    intro x hx
    refine Subset.antisymm ?_ (J.isConnected_inner.isPreconnected.subset_connectedComponentIn hx hin)
    refine J.subset_inner isPreconnected_connectedComponentIn ?_
      ⟨x, mem_connectedComponentIn (hin hx), hx⟩
    exact Set.disjoint_left.mpr fun z hz => (connectedComponentIn_subset _ _ hz).2
  obtain ⟨x₀, hx₀⟩ := J.isConnected_inner.nonempty
  refine ⟨⟨x₀, hin hx₀, hcomp x₀ hx₀⟩, ?_, ?_⟩
  · refine Set.disjoint_left.mpr fun z hz hzs => ?_
    have hint : inner G ⊆ interior (closedBall (0 : ℂ) 1) :=
      interior_maximal (fun w hw => (hin hw).1) J.isOpen_inner
    rw [interior_closedBall _ one_ne_zero] at hint
    exact (mem_ball_zero_iff.mp (hint hz)).ne (mem_sphere_zero_iff_norm.mp hzs)
  · rintro _ ⟨x, hx, rfl⟩ hdis
    have hsplit : x ∈ inner G ∨ x ∈ outer G := by
      have : x ∈ Gᶜ := hx.2
      rwa [← J.union_eq] at this
    rcases hsplit with h | h
    · exact hcomp x h
    · obtain ⟨y, hy, hyc⟩ := exists_sphere_mem_component φ h (mem_closedBall_zero_iff.mp hx.1)
      exact absurd hy (Set.disjoint_left.mp hdis hyc)
theorem closedInner_sdiff {G : Set ℂ} (hG : Nonempty (Circle ≃ₜ G)) :
    closedInner G \ G = inner G := by
  obtain ⟨φ⟩ := hG
  have J := isJordanParts φ
  ext z
  constructor
  · rintro ⟨h | h, h'⟩
    · exact h
    · exact absurd h h'
  · exact fun h => ⟨Or.inl h, J.inner_subset_compl h⟩
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric

variable {S : Type} [TopologicalSpace S]
structure IsChart (D : Set S) (h : S → ℂ) (g : ℂ → S) : Prop where
  hc : ContinuousOn h D
  gc : ContinuousOn g (closedBall 0 1)
  hm : MapsTo h D (closedBall 0 1)
  gm : MapsTo g (closedBall 0 1) D
  gh : LeftInvOn g h D
  hg : LeftInvOn h g (closedBall 0 1)
  bd : h '' discBd D = sphere 0 1
theorem IsClosedDisc.exists_isChart {D : Set S} (hD : IsClosedDisc D) :
    ∃ h g, IsChart D h g := by
  obtain ⟨h, g, h1, h2, h3, h4, h5, h6, h7⟩ := hD.exists_chart
  exact ⟨h, g, h1, h2, h3, h4, h5, h6, h7⟩
theorem discBd_subset (D : Set S) : discBd D ⊆ D := by
  rintro _ ⟨x, -, rfl⟩
  exact x.2
namespace IsChart
variable {D : Set S} {h : S → ℂ} {g : ℂ → S}
theorem image_subset (c : IsChart D h g) {X : Set S} (hX : X ⊆ D) : h '' X ⊆ closedBall 0 1 :=
  image_subset_iff.mpr fun _ hx => c.hm (hX hx)
theorem g_subset (c : IsChart D h g) {Z : Set ℂ} (hZ : Z ⊆ closedBall 0 1) : g '' Z ⊆ D :=
  image_subset_iff.mpr fun _ hx => c.gm (hZ hx)
theorem g_h (c : IsChart D h g) {X : Set S} (hX : X ⊆ D) : g '' (h '' X) = X :=
  (c.gh.mono hX).image_image
theorem g_closedBall (c : IsChart D h g) : g '' closedBall 0 1 = D := by
  refine Subset.antisymm (c.g_subset Subset.rfl) fun x hx => ?_
  exact ⟨h x, c.hm hx, c.gh hx⟩
theorem g_sphere (c : IsChart D h g) : g '' sphere 0 1 = discBd D := by
  rw [← c.bd, c.g_h (discBd_subset D)]
theorem injOn (c : IsChart D h g) : InjOn g (closedBall 0 1) := c.hg.injOn
theorem g_inter (c : IsChart D h g) {Z W : Set ℂ} (hZ : Z ⊆ closedBall 0 1)
    (hW : W ⊆ closedBall 0 1) : g '' (Z ∩ W) = g '' Z ∩ g '' W := by
  refine Subset.antisymm (image_inter_subset _ _ _) ?_
  rintro _ ⟨⟨x, hx, rfl⟩, y, hy, he⟩
  obtain rfl := c.injOn (hW hy) (hZ hx) he
  exact ⟨y, ⟨hx, hy⟩, rfl⟩
theorem g_sdiff (c : IsChart D h g) {Z W : Set ℂ} (hZ : Z ⊆ closedBall 0 1)
    (hW : W ⊆ closedBall 0 1) : g '' (Z \ W) = g '' Z \ g '' W := by
  ext x
  constructor
  · rintro ⟨z, ⟨hz, hzW⟩, rfl⟩
    refine ⟨⟨z, hz, rfl⟩, ?_⟩
    rintro ⟨w, hw, he⟩
    obtain rfl := c.injOn (hW hw) (hZ hz) he
    exact hzW hw
  · rintro ⟨⟨z, hz, rfl⟩, hn⟩
    exact ⟨z, ⟨hz, fun h' => hn ⟨z, h', rfl⟩⟩, rfl⟩
theorem disc_g (c : IsChart D h g) {Z : Set ℂ} (hZ : Z ⊆ closedBall 0 1) (hd : IsClosedDisc Z) :
    IsClosedDisc (g '' Z) ∧ discBd (g '' Z) = g '' discBd Z :=
  hd.image (c.gc.mono hZ) (c.hc.mono (c.g_subset hZ)) (c.hg.mono hZ)
theorem disc_h (c : IsChart D h g) {X : Set S} (hX : X ⊆ D) (hd : IsClosedDisc X) :
    IsClosedDisc (h '' X) ∧ discBd (h '' X) = h '' discBd X :=
  hd.image (c.hc.mono hX) (c.gc.mono (c.image_subset hX)) (c.gh.mono hX)
theorem oArc_h (c : IsChart D h g) {X : Set S} (hX : X ⊆ D) (hd : IsOArc X) :
    Nonempty (Circle ≃ₜ h '' X) :=
  hd.image (c.hc.mono hX) (c.gc.mono (c.image_subset hX)) (c.gh.mono hX)
theorem components_g (c : IsChart D h g) {Z : Set ℂ} (hZ : Z ⊆ closedBall 0 1) :
    componentsIn (g '' Z) = (fun C => g '' C) '' componentsIn Z :=
  componentsIn_image (c.gc.mono hZ) (c.hc.mono (c.g_subset hZ)) (c.hg.mono hZ)
end IsChart
theorem disc_oArc : DiscOArcStatement := by
  intro S _ D F hD hFD hF
  obtain ⟨h, g, c⟩ := hD.exists_isChart
  have hGsub : h '' F ⊆ closedBall 0 1 := c.image_subset hFD
  have hG := c.oArc_h hFD hF
  have hFg : g '' (h '' F) = F := c.g_h hFD
  have hin := closedInner_subset_closedBall hG hGsub
  obtain ⟨d1, d2⟩ := isClosedDisc_closedInner hG
  obtain ⟨d3, d4⟩ := c.disc_g hin d1
  rw [d2, hFg] at d4
  have e1 : g '' closedInner (h '' F) \ F = g '' inner (h '' F) := by
    rw [← closedInner_sdiff hG, c.g_sdiff hin hGsub, hFg]
  have e2 : D \ F = g '' (closedBall 0 1 \ h '' F) := by
    rw [c.g_sdiff Subset.rfl hGsub, c.g_closedBall, hFg]
  obtain ⟨k1, k2, k3⟩ := components_closedBall_sdiff hG hGsub
  have hinner : inner (h '' F) ⊆ closedBall 0 1 := subset_union_left.trans hin
  refine ⟨g '' closedInner (h '' F), ⟨c.g_subset hin, d3, d4, ?_, ?_, ?_⟩, ?_⟩
  · rw [e1, e2, c.components_g sdiff_subset]
    exact mem_image_of_mem _ k1
  · rw [e1, ← c.g_sphere, Set.disjoint_iff_inter_eq_empty,
      ← c.g_inter hinner sphere_subset_closedBall, k2.inter_eq, image_empty]
  · intro C hC hd
    rw [e2, c.components_g sdiff_subset] at hC
    obtain ⟨C', hC', rfl⟩ := hC
    rw [e1]
    have hdis : Disjoint C' (sphere 0 1) := by
      rw [← c.g_sphere] at hd
      exact Set.disjoint_left.mpr fun z h1 h2 =>
        Set.disjoint_left.mp hd ⟨z, h1, rfl⟩ ⟨z, h2, rfl⟩
    simp only
    rw [k3 C' hC' hdis]
  · intro Δ' h1 h2 h3
    obtain ⟨a, b⟩ := c.disc_h h1 h2
    rw [h3] at b
    rw [← c.g_h h1, eq_closedInner_of_discBd hG a b]
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric

theorem exists_bdMatch_of_arcs {c d c' d' : unitInterval → ℂ} (hc : IsArcMap c) (hd : IsArcMap d)
    (hc' : IsArcMap c') (hd' : IsArcMap d') (h0 : d 0 = c 0) (h1 : d 1 = c 1) (h0' : d' 0 = c' 0)
    (h1' : d' 1 = c' 1) (hm : ∀ s t, c s = d t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1))
    (hm' : ∀ s t, c' s = d' t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) :
    ∃ h k : ℂ → ℂ, BdMatch (range c ∪ range d) (range c' ∪ range d') h k ∧
      (∀ s, h (c s) = c' s) ∧ ∀ s, h (d s) = d' s := by
  classical
  have key : ∀ {c d c' d' : unitInterval → ℂ}, IsArcMap c → IsArcMap d → d 0 = c 0 → d 1 = c 1 →
      d' 0 = c' 0 → d' 1 = c' 1 → (∀ s t, c s = d t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) →
      ∃ h : ℂ → ℂ, (∀ s, h (c s) = c' s) ∧ ∀ s, h (d s) = d' s := by
    intro c d c' d' hc hd h0 h1 h0' h1' hm
    obtain ⟨ι, hι, -⟩ := hc.exists_inv
    obtain ⟨κ, hκ, -⟩ := hd.exists_inv
    refine ⟨fun z => if z ∈ range c then c' (ι z) else d' (κ z), fun s => ?_, fun s => ?_⟩
    · have : c s ∈ range c := ⟨s, rfl⟩
      simp only [this, ite_true, hι]
    · by_cases hs : d s ∈ range c
      · obtain ⟨r, hr⟩ := hs
        have hin : d s ∈ range c := ⟨r, hr⟩
        simp only [hin, ite_true]
        rw [← hr, hι]
        rcases hm r s hr with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · rw [h2, h3, h0']
        · rw [h2, h3, h1']
      · simp only [hs, ite_false, hκ]
  obtain ⟨h, h2, h3⟩ := key (c' := c') (d' := d') hc hd h0 h1 h0' h1' hm
  obtain ⟨k, k2, k3⟩ := key (c' := c) (d' := d) hc' hd' h0' h1' h0 h1 hm'
  exact ⟨h, k, bdMatch_of_arcs hc hd hc' hd' h2 h3 k2 k3, h2, h3⟩
variable {S : Type} [TopologicalSpace S]
theorem IsChart.isCompact {D : Set S} {h : S → ℂ} {g : ℂ → S} (c : IsChart D h g) : IsCompact D :=
  c.g_closedBall ▸ (isCompact_closedBall 0 1).image_of_continuousOn c.gc
theorem IsClosedDisc.isCompact {D : Set S} (hD : IsClosedDisc D) : IsCompact D := by
  obtain ⟨h, g, c⟩ := hD.exists_isChart
  exact c.isCompact
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric Filter OnePoint

theorem exists_inv_of_isEmbedding {X : Type} {Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [Nonempty X] {f : X → Y} (hf : IsEmbedding f) :
    ∃ f' : Y → X, ContinuousOn f' (range f) ∧ ∀ x, f' (f x) = x := by
  classical
  let E := hf.toHomeomorph
  obtain ⟨x₀⟩ := ‹Nonempty X›
  refine ⟨fun z => if hz : z ∈ range f then E.symm ⟨z, hz⟩ else x₀, ?_, fun t => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (range f).domRestrict (fun z => if hz : z ∈ range f then E.symm ⟨z, hz⟩ else x₀) =
        fun z : range f => E.symm z := by
      ext z
      simp [Set.domRestrict, z.2]
    rw [this]
    exact E.symm.continuous
  · have hm : f t ∈ range f := ⟨t, rfl⟩
    simp only [hm, dite_true]
    exact E.symm_apply_apply t
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric

variable {S : Type} [TopologicalSpace S]
theorem exists_functions_of_homeomorph {T : Type} [TopologicalSpace T] [Nonempty S] [Nonempty T]
    {A : Set S} {B : Set T} (e : A ≃ₜ B) :
    ∃ (h : S → T) (k : T → S), ContinuousOn h A ∧ ContinuousOn k B ∧ MapsTo h A B ∧ MapsTo k B A ∧
      LeftInvOn k h A ∧ LeftInvOn h k B := by
  classical
  obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨t₀⟩ := ‹Nonempty T›
  let h : S → T := fun z => if hz : z ∈ A then (e ⟨z, hz⟩).1 else t₀
  let k : T → S := fun z => if hz : z ∈ B then (e.symm ⟨z, hz⟩).1 else s₀
  have hv : ∀ x : A, h x.1 = (e x).1 := fun x => by simp [h]
  have kv : ∀ x : B, k x.1 = (e.symm x).1 := fun x => by simp [k]
  refine ⟨h, k, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : A.domRestrict h = fun x => (e x).1 := funext hv
    rw [this]
    exact continuous_subtype_val.comp e.continuous
  · rw [continuousOn_iff_continuous_domRestrict]
    have : B.domRestrict k = fun x => (e.symm x).1 := funext kv
    rw [this]
    exact continuous_subtype_val.comp e.symm.continuous
  · intro z hz
    rw [hv ⟨z, hz⟩]
    exact (e _).2
  · intro z hz
    rw [kv ⟨z, hz⟩]
    exact (e.symm _).2
  · intro z hz
    show k (h z) = z
    rw [hv ⟨z, hz⟩, kv]
    simp
  · intro z hz
    show h (k z) = z
    rw [kv ⟨z, hz⟩, hv]
    simp
def halfPlane : Set ℂ := {z | 0 ≤ z.re}
theorem complexPlane_zero (z : ℂ) : (complexPlane z) 0 = z.re := by
  simp [complexPlane]
theorem IsManifoldPoint.exists_chart {x : S} (hx : IsManifoldPoint x) :
    ∃ (U : Set S) (O : Set ℂ) (j : S → ℂ) (k : ℂ → S), IsOpen U ∧ IsOpen O ∧ x ∈ U ∧
      ContinuousOn j U ∧ ContinuousOn k (O ∩ halfPlane) ∧ MapsTo j U (O ∩ halfPlane) ∧
      MapsTo k (O ∩ halfPlane) U ∧ LeftInvOn k j U ∧ LeftInvOn j k (O ∩ halfPlane) := by
  obtain ⟨U, V, hU, hV, hxU, ⟨e⟩⟩ := hx
  have : Nonempty S := ⟨x⟩
  obtain ⟨V', hV', hVV⟩ := isOpen_induced_iff.mp hV
  let O : Set ℂ := complexPlane ⁻¹' V'
  have hO : IsOpen O := hV'.preimage complexPlane.continuous
  let f : V → ℂ := fun v => complexPlane.symm v.1.1
  have hf : IsEmbedding f :=
    (complexPlane.symm.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal).comp
      IsEmbedding.subtypeVal
  have hr : range f = O ∩ halfPlane := by
    ext z
    constructor
    · rintro ⟨v, rfl⟩
      refine ⟨?_, ?_⟩
      · show complexPlane (complexPlane.symm v.1.1) ∈ V'
        rw [complexPlane.apply_symm_apply]
        have : v.1 ∈ Subtype.val ⁻¹' V' := hVV ▸ v.2
        exact this
      · have h1 := v.1.2
        show 0 ≤ (complexPlane.symm v.1.1).re
        rw [← complexPlane_zero, complexPlane.apply_symm_apply]
        exact h1
    · rintro ⟨h1, h2⟩
      have hz : 0 ≤ (complexPlane z) 0 := by
        rw [complexPlane_zero]
        exact h2
      have hmem : (⟨complexPlane z, hz⟩ : EuclideanHalfSpace 2) ∈ V := by
        rw [← hVV]
        exact h1
      exact ⟨⟨_, hmem⟩, complexPlane.symm_apply_apply z⟩
  let E : U ≃ₜ (O ∩ halfPlane : Set ℂ) :=
    e.trans (hf.toHomeomorph.trans (Homeomorph.setCongr hr))
  obtain ⟨j, k, h1, h2, h3, h4, h5, h6⟩ := exists_functions_of_homeomorph E
  exact ⟨U, O, j, k, hU, hO, hxU, h1, h2, h3, h4, h5, h6⟩
theorem exists_homeomorph_ball (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    Nonempty (ball c ρ ≃ₜ OpenUnitDisc) := by
  let f : ℂ → EuclideanPlane := fun z => complexPlane (((ρ : ℂ)⁻¹) * (z - c))
  let f' : EuclideanPlane → ℂ := fun w => c + (ρ : ℂ) * complexPlane.symm w
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  have hfc : Continuous f := complexPlane.continuous.comp (by fun_prop)
  have hf'c : Continuous f' := by
    refine continuous_const.add (continuous_const.mul ?_)
    exact complexPlane.symm.continuous
  have hl : LeftInvOn f' f (ball c ρ) := fun z _ => by
    simp only [f, f', complexPlane.symm_apply_apply]
    field_simp
    ring
  have hnorm : ∀ z, ‖f z‖ = ‖z - c‖ / ρ := fun z => by
    simp only [f]
    rw [LinearIsometryEquiv.norm_map, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hρ]
    field_simp
  have himg : f '' ball c ρ = OpenUnitDisc := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [OpenUnitDisc, mem_ball_zero_iff, hnorm, div_lt_one hρ]
      rwa [mem_ball, dist_eq_norm] at hz
    · intro hw
      have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      have hfw : f (f' w) = w := by
        simp only [f, f']
        rw [add_sub_cancel_left, inv_mul_cancel_left₀ hρ', complexPlane.apply_symm_apply]
      refine ⟨f' w, ?_, hfw⟩
      rw [mem_ball, dist_eq_norm]
      have h1 := hnorm (f' w)
      rw [hfw] at h1
      have h2 : ‖f' w - c‖ = ‖w‖ * ρ := by
        rw [h1]
        field_simp
      rw [h2]
      nlinarith
  obtain ⟨e, -⟩ := exists_homeomorph_image hfc.continuousOn hf'c.continuousOn hl
  exact ⟨e.trans (Homeomorph.setCongr himg)⟩
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology GraphMinor.Hypergraph

section Subdrawing
variable {S : Type} [TopologicalSpace S]
private theorem isPathConnected_line_interior {L : Set S} {u v : S} (hL : IsLineWithEnds L u v) :
    IsPathConnected (L \ {u, v}) := by
  obtain ⟨f, hf0, hf1⟩ := hL
  have hIoo : IsPathConnected (Ioo (0 : ℝ) 1) :=
    (convex_Ioo (0 : ℝ) 1).isPathConnected ⟨1 / 2, by norm_num, by norm_num⟩
  let g : ℝ → S := fun t => (f (projIcc 0 1 zero_le_one t)).1
  have hg : Continuous g :=
    continuous_subtype_val.comp (f.continuous.comp continuous_projIcc)
  have hEq : L \ {u, v} = g '' Ioo (0 : ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨hxL, hx⟩
      obtain ⟨t, ht⟩ := f.surjective ⟨x, hxL⟩
      have ht0 : t ≠ 0 := by
        rintro rfl
        apply hx
        have := congrArg Subtype.val ht
        simp only [hf0] at this
        simp [← this]
      have ht1 : t ≠ 1 := by
        rintro rfl
        apply hx
        have := congrArg Subtype.val ht
        simp only [hf1] at this
        simp [← this]
      have h0 : (0 : ℝ) < t.1 := lt_of_le_of_ne t.2.1 fun h => ht0 (Subtype.ext h.symm)
      have h1 : t.1 < 1 := lt_of_le_of_ne t.2.2 fun h => ht1 (Subtype.ext h)
      refine ⟨t.1, ⟨h0, h1⟩, ?_⟩
      have : projIcc (0 : ℝ) 1 zero_le_one t.1 = t := projIcc_val zero_le_one t
      simp only [g, this, ht]
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
      have hmem : (f (projIcc 0 1 zero_le_one t)).1 ∈ L := (f _).2
      refine ⟨hmem, ?_⟩
      have hp : projIcc (0 : ℝ) 1 zero_le_one t = ⟨t, h0.le, h1.le⟩ :=
        projIcc_of_mem zero_le_one ⟨h0.le, h1.le⟩
      intro hx
      rcases hx with hx | hx
      · have : f (projIcc 0 1 zero_le_one t) = f 0 := Subtype.ext (hx.trans hf0.symm)
        have := f.injective this
        rw [hp] at this
        have := congrArg Subtype.val this
        simp only [Icc.coe_zero] at this
        linarith
      · have : f (projIcc 0 1 zero_le_one t) = f 1 :=
          Subtype.ext ((mem_singleton_iff.mp hx).trans hf1.symm)
        have := f.injective this
        rw [hp] at this
        have := congrArg Subtype.val this
        simp only [Icc.coe_one] at this
        linarith
  rw [hEq]
  exact hIoo.image hg
private theorem isPathConnected_compl_singleton_circle (c : Circle) :
    IsPathConnected ({c}ᶜ : Set Circle) := by
  have hIoo : IsPathConnected (Ioo (0 : ℝ) (2 * Real.pi)) :=
    (convex_Ioo (0 : ℝ) (2 * Real.pi)).isPathConnected
      ⟨Real.pi, Real.pi_pos, by linarith [Real.pi_pos]⟩
  have hEq : ({c}ᶜ : Set Circle) = (fun t : ℝ => c * Circle.exp t) '' Ioo (0 : ℝ) (2 * Real.pi) := by
    ext z
    constructor
    · intro hz
      set w : Circle := c⁻¹ * z with hw
      have hw1 : w ≠ 1 := by
        intro h
        apply hz
        have : z = c := by
          have h2 : c * (c⁻¹ * z) = c * 1 := by rw [← hw, h]
          simpa using h2
        exact this
      have hexp : Circle.exp (Complex.arg w) = w := Circle.exp_arg w
      have harg0 : Complex.arg w ≠ 0 := by
        intro h
        rw [h, Circle.exp_zero] at hexp
        exact hw1 hexp.symm
      have hz' : c * w = z := by simp [hw]
      rcases lt_or_gt_of_ne harg0 with hneg | hpos
      · refine ⟨Complex.arg w + 2 * Real.pi, ⟨?_, by linarith⟩, ?_⟩
        · linarith [Complex.neg_pi_lt_arg (w : ℂ), Real.pi_pos]
        · simp only [Circle.periodic_exp _, hexp, hz']
      · refine ⟨Complex.arg w, ⟨hpos, ?_⟩, ?_⟩
        · linarith [Complex.arg_le_pi (w : ℂ), Real.pi_pos]
        · simp only [hexp, hz']
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩ h
      have h' : c * Circle.exp t = c * 1 := by simpa using h
      have h1' : Circle.exp t = 1 := mul_left_cancel h'
      obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp h1'
      have hpi := Real.pi_pos
      have hn0 : (0 : ℝ) < n := by
        by_contra hcon
        have : (n : ℝ) * (2 * Real.pi) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hcon) (by positivity)
        linarith
      have hn1 : (n : ℝ) < 1 := by
        by_contra hcon
        have : 1 * (2 * Real.pi) ≤ (n : ℝ) * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_right (not_lt.mp hcon) (by positivity)
        linarith
      have h3 : 0 < n := by exact_mod_cast hn0
      have h4 : n < 1 := by exact_mod_cast hn1
      omega
  rw [hEq]
  have hc : Continuous (fun t : ℝ => c * Circle.exp t) :=
    continuous_const.mul Circle.exp.continuous
  exact hIoo.image hc
theorem isPathConnected_oArc_diff {F : Set S} (hF : IsOArc F) {u : S} (hu : u ∈ F) :
    IsPathConnected (F \ {u}) := by
  obtain ⟨f⟩ := hF
  let c : Circle := f.symm ⟨u, hu⟩
  have hEq : F \ {u} = (fun z => (f z).1) '' ({c}ᶜ : Set Circle) := by
    ext x
    constructor
    · rintro ⟨hxF, hx⟩
      refine ⟨f.symm ⟨x, hxF⟩, ?_, by simp⟩
      intro h
      have h2 : f.symm ⟨x, hxF⟩ = f.symm ⟨u, hu⟩ := h
      have := f.symm.injective h2
      exact hx (congrArg Subtype.val this)
    · rintro ⟨z, hz, rfl⟩
      refine ⟨(f z).2, fun h => hz ?_⟩
      have : f z = ⟨u, hu⟩ := Subtype.ext h
      simp [c, ← this]
  rw [hEq]
  exact (isPathConnected_compl_singleton_circle c).image
    (continuous_subtype_val.comp f.continuous)
namespace Drawing
variable (Γ : Drawing S)
section
theorem closure_subset_U {e : Set S} (he : e ∈ Γ.E) : closure e ⊆ Γ.U :=
  closure_minimal (he.2.1.trans sdiff_subset) Γ.isClosed_U
theorem closure_diff_V {e : Set S} (he : e ∈ Γ.E) : closure e \ Γ.V = e := by
  have hsub : e ⊆ closure e \ Γ.V := fun x hx => ⟨subset_closure hx, (he.2.1 hx).2⟩
  have hU := Γ.closure_subset_U he
  rcases Γ.edge_cond e he with ⟨u, v, huv, hcap, hL⟩ | ⟨u, hcap, hF⟩
  · have hEq : closure e \ {u, v} = closure e \ Γ.V := by
      rw [← hcap]
      ext x
      simp only [mem_sdiff, mem_inter_iff, not_and]
      tauto
    have hconn := isPathConnected_line_interior hL
    rw [hEq] at hconn
    exact he.2.2.2 _ (fun x hx => ⟨hU hx.1, hx.2⟩) hconn hsub
  · have hEq : closure e \ {u} = closure e \ Γ.V := by
      rw [← hcap]
      ext x
      simp only [mem_sdiff, mem_inter_iff, not_and]
      tauto
    have huc : u ∈ closure e := by
      have : u ∈ closure e ∩ Γ.V := by rw [hcap]; exact mem_singleton u
      exact this.1
    have hconn := isPathConnected_oArc_diff hF huc
    rw [hEq] at hconn
    exact he.2.2.2 _ (fun x hx => ⟨hU hx.1, hx.2⟩) hconn hsub
theorem edge_eq_of_mem {e f : Set S} (he : e ∈ Γ.E) (hf : f ∈ Γ.E) {x : S} (hxe : x ∈ e)
    (hxf : x ∈ f) : e = f := by
  have hun : IsPathConnected (e ∪ f) := he.2.2.1.union hf.2.2.1 ⟨x, hxe, hxf⟩
  have h1 := he.2.2.2 (e ∪ f) (union_subset he.2.1 hf.2.1) hun subset_union_left
  have h2 := hf.2.2.2 (e ∪ f) (union_subset he.2.1 hf.2.1) hun subset_union_right
  exact h1.symm.trans h2
def spanV (V' : Set S) (E' : Set (Set S)) : Set S :=
  (V' ∩ Γ.V) ∪ ⋃ e ∈ E' ∩ Γ.E, closure e ∩ Γ.V
def spanU (V' : Set S) (E' : Set (Set S)) : Set S :=
  Γ.spanV V' E' ∪ ⋃ e ∈ E' ∩ Γ.E, closure e
theorem spanV_subset (V' : Set S) (E' : Set (Set S)) : Γ.spanV V' E' ⊆ Γ.V := by
  refine union_subset inter_subset_right ?_
  exact iUnion₂_subset fun _ _ => inter_subset_right
theorem spanU_diff_spanV (V' : Set S) (E' : Set (Set S)) :
    Γ.spanU V' E' \ Γ.spanV V' E' = ⋃₀ (E' ∩ Γ.E) := by
  ext x
  constructor
  · rintro ⟨hx, hxV⟩
    rcases hx with hx | hx
    · exact absurd hx hxV
    · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hx
      refine ⟨e, he, ?_⟩
      rw [← Γ.closure_diff_V he.2]
      refine ⟨hxe, fun hxv => hxV ?_⟩
      exact Or.inr (mem_iUnion₂.mpr ⟨e, he, hxe, hxv⟩)
  · rintro ⟨e, he, hxe⟩
    refine ⟨Or.inr (mem_iUnion₂.mpr ⟨e, he, subset_closure hxe⟩), fun hxV => ?_⟩
    exact (he.2.2.1 hxe).2 (Γ.spanV_subset V' E' hxV)
private theorem preconnected_subset_edge (E' : Set (Set S)) {D : Set S}
    (hD : IsPreconnected D) (hDsub : D ⊆ ⋃₀ (E' ∩ Γ.E)) {e : Set S} (he : e ∈ E' ∩ Γ.E) {x : S}
    (hxD : x ∈ D) (hxe : x ∈ e) : D ⊆ e := by
  have hfin : (E' ∩ Γ.E).Finite := Γ.finite_edges.subset inter_subset_right
  set B : Set S := ⋃ f ∈ (E' ∩ Γ.E) \ {e}, closure f with hB
  have hBcl : IsClosed B :=
    (hfin.subset sdiff_subset).isClosed_biUnion fun _ _ => isClosed_closure
  have hAcl : IsClosed (closure e) := isClosed_closure
  have hcover : D ⊆ closure e ∪ B := by
    intro y hy
    obtain ⟨f, hf, hyf⟩ := hDsub hy
    by_cases hfe : f = e
    · exact Or.inl (subset_closure (hfe ▸ hyf))
    · exact Or.inr (mem_iUnion₂.mpr ⟨f, ⟨hf, hfe⟩, subset_closure hyf⟩)
  have hdisj : ∀ y ∈ D, y ∈ closure e → y ∉ B := by
    intro y hy hye hyB
    obtain ⟨f, hf, hyf⟩ := mem_iUnion₂.mp hyB
    obtain ⟨g, hg, hyg⟩ := hDsub hy
    have hyV : y ∉ Γ.V := (hg.2.2.1 hyg).2
    have h1 : y ∈ e := by rw [← Γ.closure_diff_V he.2]; exact ⟨hye, hyV⟩
    have h2 : y ∈ f := by rw [← Γ.closure_diff_V hf.1.2]; exact ⟨hyf, hyV⟩
    exact hf.2 (Γ.edge_eq_of_mem hf.1.2 he.2 h2 h1)
  have hnone : ¬ (D ∩ B).Nonempty := by
    intro hne
    obtain ⟨y, hy, hyA, hyB⟩ := isPreconnected_closed_iff.mp hD _ _ hAcl hBcl hcover
      ⟨x, hxD, subset_closure hxe⟩ hne
    exact hdisj y hy hyA hyB
  intro y hy
  have hyA : y ∈ closure e := (hcover hy).resolve_right fun hyB => hnone ⟨y, hy, hyB⟩
  obtain ⟨g, hg, hyg⟩ := hDsub hy
  rw [← Γ.closure_diff_V he.2]
  exact ⟨hyA, (hg.2.2.1 hyg).2⟩
theorem arcComponentsIn_span (V' : Set S) (E' : Set (Set S)) :
    arcComponentsIn (Γ.spanU V' E' \ Γ.spanV V' E') = E' ∩ Γ.E := by
  rw [Γ.spanU_diff_spanV]
  ext C
  constructor
  · rintro ⟨⟨x, hx⟩, hsub, hconn, hmax⟩
    obtain ⟨e, he, hxe⟩ := hsub hx
    have hCe : C ⊆ e := Γ.preconnected_subset_edge E' hconn.isConnected.isPreconnected hsub he
      hx hxe
    have : e = C := hmax e (subset_sUnion_of_mem he) he.2.2.2.1 hCe
    exact this ▸ he
  · intro he
    refine ⟨he.2.1, subset_sUnion_of_mem he, he.2.2.2.1, fun D hD hconn heD => ?_⟩
    obtain ⟨x, hx⟩ := he.2.1
    exact (Γ.preconnected_subset_edge E' hconn.isConnected.isPreconnected hD he (heD hx)
      hx).antisymm heD
end
variable [T1Space S]
def span (V' : Set S) (E' : Set (Set S)) : Drawing S where
  U := Γ.spanU V' E'
  V := Γ.spanV V' E'
  V_subset_U := subset_union_left
  isClosed_U := by
    have hfin : (E' ∩ Γ.E).Finite := Γ.finite_edges.subset inter_subset_right
    refine IsClosed.union ?_ (hfin.isClosed_biUnion fun _ _ => isClosed_closure)
    exact ((Γ.finite_V.subset (Γ.spanV_subset V' E')).isClosed)
  finite_V := Γ.finite_V.subset (Γ.spanV_subset V' E')
  finite_edges := by
    rw [Γ.arcComponentsIn_span]
    exact Γ.finite_edges.subset inter_subset_right
  edge_cond := by
    intro e he
    rw [Γ.arcComponentsIn_span] at he
    have hcap : closure e ∩ Γ.spanV V' E' = closure e ∩ Γ.V := by
      apply subset_antisymm (inter_subset_inter_right _ (Γ.spanV_subset V' E'))
      rintro x ⟨hxe, hxV⟩
      exact ⟨hxe, Or.inr (mem_iUnion₂.mpr ⟨e, he, hxe, hxV⟩)⟩
    rw [hcap]
    exact Γ.edge_cond e he.2
theorem span_E (V' : Set S) (E' : Set (Set S)) : (Γ.span V' E').E = E' ∩ Γ.E :=
  Γ.arcComponentsIn_span V' E'
def deleteEdge (e : Set S) : Drawing S :=
  Γ.span Γ.V (Γ.E \ {e})
def IsCircuit : Prop :=
  ∃ (u : S) (W : GraphWalk Γ.toGraph u u), W.IsSimpleClosed ∧ 0 < W.length ∧
    Γ.V = {x | x ∈ W.support} ∧ Γ.E = {e | e ∈ W.edges}
def IsPathBetween (a b : S) : Prop :=
  ∃ W : GraphWalk Γ.toGraph a b, W.IsSimple ∧
    Γ.V = {x | x ∈ W.support} ∧ Γ.E = {e | e ∈ W.edges}
end Drawing
end Subdrawing
end GraphMinor.Surface
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface GraphMinor.Hypergraph

section Main
variable {S : Type} [TopologicalSpace S] [T1Space S]
inductive PaintingOrDrawing (S : Type) [TopologicalSpace S] where
  | painting (Γ : Painting S)
  | drawing (Γ : Drawing S)
namespace PaintingOrDrawing
def U : PaintingOrDrawing S → Set S
  | painting Γ => Γ.U
  | drawing Γ => Γ.U
def V : PaintingOrDrawing S → Set S
  | painting Γ => Γ.V
  | drawing Γ => Γ.V
def R : PaintingOrDrawing S → Set (Set S)
  | painting Γ => Γ.R
  | drawing Γ => Γ.R
def IsTwoCell (Γ : PaintingOrDrawing S) : Prop :=
  ConnectedSpace S ∧ ∀ r ∈ Γ.R, IsOpenDisc r
def IsPreRadialDrawing (Γ : PaintingOrDrawing S) (Γ' : Drawing S) : Prop :=
  Γ.U ∩ Γ'.U = Γ.V ∧
  Γ.V ⊆ Γ'.V ∧
  (∀ r ∈ Γ.R, ∃! w, w ∈ r ∧ w ∈ Γ'.V) ∧
  (∀ w ∈ Γ'.V \ Γ.V, ∃ r ∈ Γ.R, w ∈ r) ∧
  (∀ e ∈ Γ'.E, ∃ v ∈ Γ.V, ∃ w ∈ Γ'.V \ Γ.V, closure e ∩ Γ'.V = {v, w}) ∧
  (∀ e ∈ Γ'.E, ∀ f ∈ Γ'.E, e ≠ f → ∀ v ∈ Γ.V, ∀ r ∈ Γ.R, ∀ w ∈ r ∩ Γ'.V,
    closure e ∩ Γ'.V = {v, w} → closure f ∩ Γ'.V = {v, w} →
    ¬ ∃ Δ : Set S, IsClosedDisc Δ ∧ Δ ⊆ r ∪ {v} ∧ subBd Δ = closure e ∪ closure f)
end PaintingOrDrawing
def walkDrawing (Γ : Drawing S) {u v : S} (W : GraphWalk Γ.toGraph u v) : Drawing S :=
  Γ.span {x | x ∈ W.support} {e | e ∈ W.edges}
end Main
end GraphMinor.GM11
end
section
namespace GraphMinor.Surface
open Set Topology Graph

variable {S : Type} [TopologicalSpace S]
namespace GraphWalk
variable {α : Type} {β : Type} {G G' : Graph α β}
@[simp] theorem support_nil {v : α} (h : v ∈ V(G)) : (GraphWalk.nil h).support = [v] := rfl
@[simp] theorem edges_nil {v : α} (h : v ∈ V(G)) : (GraphWalk.nil h).edges = [] := rfl
@[simp] theorem support_cons {u v w : α} {e : β} (h : G.IsLink e u v) (r : GraphWalk G v w) :
    (GraphWalk.cons h r).support = u :: r.support := rfl
@[simp] theorem edges_cons {u v w : α} {e : β} (h : G.IsLink e u v) (r : GraphWalk G v w) :
    (GraphWalk.cons h r).edges = e :: r.edges := rfl
@[simp] theorem length_nil {v : α} (h : v ∈ V(G)) : (GraphWalk.nil h).length = 0 := rfl
@[simp] theorem length_cons {u v w : α} {e : β} (h : G.IsLink e u v) (r : GraphWalk G v w) :
    (GraphWalk.cons h r).length = r.length + 1 := by
  simp [length]
end GraphWalk
namespace Drawing
variable (Γ : Drawing S)
theorem exists_edge_of_mem {x : S} (hx : x ∈ Γ.U) (hxV : x ∉ Γ.V) : ∃ e ∈ Γ.E, x ∈ e := by
  have hxF : x ∈ Γ.U \ Γ.V := ⟨hx, hxV⟩
  refine ⟨pathComponentIn (Γ.U \ Γ.V) x, ⟨⟨x, mem_pathComponentIn_self hxF⟩,
    pathComponentIn_subset, isPathConnected_pathComponentIn hxF, ?_⟩,
    mem_pathComponentIn_self hxF⟩
  intro D hD hconn hsub
  exact subset_antisymm (hconn.subset_pathComponentIn (hsub (mem_pathComponentIn_self hxF)) hD) hsub
theorem U_eq : Γ.U = Γ.V ∪ ⋃ e ∈ Γ.E, closure e := by
  apply subset_antisymm
  · intro x hx
    by_cases hxV : x ∈ Γ.V
    · exact Or.inl hxV
    · obtain ⟨e, he, hxe⟩ := Γ.exists_edge_of_mem hx hxV
      exact Or.inr (mem_iUnion₂.mpr ⟨e, he, subset_closure hxe⟩)
  · refine union_subset Γ.V_subset_U (iUnion₂_subset fun e he => Γ.closure_subset_U he)
variable {Γ}
variable [T1Space S]
theorem span_isSubdrawing (Γ : Drawing S) (V' : Set S) (E' : Set (Set S)) :
    (Γ.span V' E').IsSubdrawing Γ := by
  refine ⟨Γ.spanV_subset V' E', ?_⟩
  rw [Γ.span_E]
  exact inter_subset_right
end Drawing
end GraphMinor.Surface
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface
end GraphMinor.GM11
namespace GraphMinor.Surface.Drawing
open Set Topology GraphMinor.GM11
end GraphMinor.Surface.Drawing
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface

variable {S : Type} [TopologicalSpace S]
theorem _root_.GraphMinor.Surface.IsClosedDisc.isClosed [T2Space S] {Δ : Set S}
    (h : IsClosedDisc Δ) : IsClosed Δ :=
  h.isCompact.isClosed
end GraphMinor.GM11
end
section
namespace GraphMinor.Surface
open Set Function Metric Topology unitInterval

theorem convex_closedUnitDisc : Convex ℝ ClosedUnitDisc :=
  convex_closedBall 0 1
theorem convex_openUnitDisc : Convex ℝ OpenUnitDisc :=
  convex_ball 0 1
theorem zero_mem_closedUnitDisc : (0 : EuclideanPlane) ∈ ClosedUnitDisc :=
  mem_closedBall_self zero_le_one
theorem isPathConnected_closedUnitDisc : IsPathConnected ClosedUnitDisc :=
  convex_closedUnitDisc.isPathConnected ⟨0, zero_mem_closedUnitDisc⟩
theorem IsClosedDisc.isPathConnected {S : Type} [TopologicalSpace S] {Δ : Set S}
    (hΔ : IsClosedDisc Δ) : IsPathConnected Δ := by
  rcases hΔ with ⟨h⟩
  have hpc : PathConnectedSpace ClosedUnitDisc :=
    isPathConnected_iff_pathConnectedSpace.mp isPathConnected_closedUnitDisc
  have hpc' : PathConnectedSpace Δ := h.surjective.pathConnectedSpace h.continuous
  exact isPathConnected_iff_pathConnectedSpace.mpr hpc'
end GraphMinor.Surface
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface

variable {S : Type} [TopologicalSpace S]
theorem exists_half_nbhd {Δ : Set S} (hΔ : IsClosedDisc Δ)
    {X : Set S} (hX : IsClosed X) {p : S} (hp : p ∈ discBd Δ) (hpX : p ∉ X) :
    ∃ A W : Set S, IsOpen W ∧ p ∈ W ∧ IsPreconnected A ∧ A ⊆ Δ ∧ Disjoint A (discBd Δ) ∧
      Disjoint A X ∧ (W ∩ Δ) \ discBd Δ ⊆ A ∧ W ∩ discBd Δ ⊆ closure A := by
  obtain ⟨φ⟩ := hΔ
  have hbd := disc_boundary Δ φ
  rw [hbd] at hp ⊢
  obtain ⟨c, hc, rfl⟩ := hp
  let f : ClosedUnitDisc → S := fun x => (φ x).1
  have hf : Continuous f := continuous_subtype_val.comp φ.continuous
  have hfinj : Function.Injective f := fun x y h => φ.injective (Subtype.ext h)
  have hopen : IsOpen {x : ClosedUnitDisc | f x ∉ X} := (hX.preimage hf).isOpen_compl
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen c hpX
  let N : Set ClosedUnitDisc := {x | dist x c < δ}
  have hNopen : IsOpen N := isOpen_lt (continuous_id.dist continuous_const) continuous_const
  have hfopen : IsOpen ((fun y : Δ => (φ.symm y)) ⁻¹' N) := hNopen.preimage φ.symm.continuous
  obtain ⟨W, hW, hWeq⟩ := isOpen_induced_iff.mp hfopen
  have hmemW : ∀ x : ClosedUnitDisc, f x ∈ W ↔ x ∈ N := by
    intro x
    have := congrArg (fun T : Set Δ => φ x ∈ T) hWeq
    simpa [f] using this
  let O : Set EuclideanPlane := Metric.ball (c : EuclideanPlane) δ ∩ OpenUnitDisc
  have hOconv : Convex ℝ O := (convex_ball _ _).inter convex_openUnitDisc
  have hOsub : O ⊆ ClosedUnitDisc := fun x hx => Metric.ball_subset_closedBall hx.2
  let O' : Set ClosedUnitDisc := Subtype.val ⁻¹' O
  have hO'conn : IsPreconnected O' := by
    have hemb : IsInducing (Subtype.val : ClosedUnitDisc → EuclideanPlane) := IsInducing.subtypeVal
    refine hemb.isPreconnected_image.mp ?_
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr hOsub]
    exact hOconv.isPreconnected
  refine ⟨f '' O', W, hW, ?_, hO'conn.image _ hf.continuousOn, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hmemW c).mpr (by simp [N, hδ])
  · rintro _ ⟨x, -, rfl⟩
    exact (φ x).2
  · refine disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have heq : y = x := hfinj hxy
    subst heq
    have h₁ : ‖y.1‖ < 1 := by simpa [OpenUnitDisc] using hx.2
    have h₂ : ‖y.1‖ = 1 := by simpa [UnitCircle] using hy
    linarith
  · refine disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ hxX
    exact hball (show dist x c < δ from hx.1) hxX
  · rintro q ⟨⟨hqW, hqΔ⟩, hqbd⟩
    let y : ClosedUnitDisc := φ.symm ⟨q, hqΔ⟩
    have hqy : f y = q := by simp [f, y]
    rw [← hqy] at hqW hqbd
    have hyN := (hmemW y).mp hqW
    refine ⟨y, ⟨hyN, ?_⟩, hqy⟩
    have hle : ‖y.1‖ ≤ 1 := by simpa [ClosedUnitDisc] using y.2
    have hne : ‖y.1‖ ≠ 1 := by
      intro h
      exact hqbd ⟨y, by simpa [UnitCircle] using h, rfl⟩
    simpa [OpenUnitDisc] using lt_of_le_of_ne hle hne
  · rintro _ ⟨hqW, x, hx, rfl⟩
    have hxN := (hmemW x).mp hqW
    refine image_closure_subset_closure_image hf ⟨x, ?_, rfl⟩
    rw [closure_subtype]
    have hxc : (x : EuclideanPlane) ∈ Metric.ball (c : EuclideanPlane) δ := hxN
    have hcl : (x : EuclideanPlane) ∈ closure (OpenUnitDisc : Set EuclideanPlane) := by
      have : closure (OpenUnitDisc : Set EuclideanPlane) = ClosedUnitDisc :=
        closure_ball _ one_ne_zero
      rw [this]
      exact x.2
    have := Metric.isOpen_ball.inter_closure ⟨hxc, hcl⟩
    rwa [Subtype.image_preimage_coe, inter_eq_right.mpr hOsub]
theorem exists_closedDisc_nbhd (hS : IsClosedSurface S) {O : Set S}
    (hO : IsOpen O) {p : S} (hp : p ∈ O) :
    ∃ D D' : Set S, IsClosedDisc D ∧ IsOpen D' ∧ p ∈ D' ∧ D' ⊆ D ∧ D ⊆ O ∧ D \ D' = discBd D := by
  obtain ⟨V, hV, hpV, ⟨h⟩⟩ := hS.2.2 p
  have : T2Space S := hS.2.1
  let c : OpenUnitDisc := h ⟨p, hpV⟩
  let P : Set OpenUnitDisc := {x | (h.symm x).1 ∈ O}
  have hP : IsOpen P := hO.preimage (continuous_subtype_val.comp h.symm.continuous)
  have hP' : IsOpen (Subtype.val '' P : Set EuclideanPlane) :=
    Metric.isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap _ hP
  have hc : (c : EuclideanPlane) ∈ (Subtype.val '' P : Set EuclideanPlane) :=
    ⟨c, by simpa [P, c] using hp, rfl⟩
  obtain ⟨ρ', hρ', hball⟩ := Metric.isOpen_iff.mp hP' _ hc
  let ρ : ℝ := ρ' / 2
  have hρ : 0 < ρ := half_pos hρ'
  have hclosed : Metric.closedBall (c : EuclideanPlane) ρ ⊆ Subtype.val '' P :=
    (Metric.closedBall_subset_ball (half_lt_self hρ')).trans hball
  have hto : Metric.closedBall (c : EuclideanPlane) ρ ⊆ OpenUnitDisc := by
    rintro x hx
    obtain ⟨y, -, rfl⟩ := hclosed hx
    exact y.2
  let g : EuclideanPlane → EuclideanPlane := fun x => (c : EuclideanPlane) + ρ • x
  have hg : Continuous g := by fun_prop
  have hgin : ∀ x : EuclideanPlane, g x ∈ Metric.closedBall (c : EuclideanPlane) ρ ↔
      x ∈ ClosedUnitDisc := by
    intro x
    simp only [g, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, ClosedUnitDisc,
      sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    exact ⟨fun h' => le_of_mul_le_mul_left (by simpa using h') hρ,
      fun h' => by nlinarith⟩
  have hgball : ∀ x : EuclideanPlane, g x ∈ Metric.ball (c : EuclideanPlane) ρ ↔
      x ∈ OpenUnitDisc := by
    intro x
    simp only [g, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, OpenUnitDisc,
      sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    exact ⟨fun h' => lt_of_mul_lt_mul_left (by simpa using h') hρ.le,
      fun h' => by nlinarith⟩
  have hginj : Function.Injective g := by
    intro x y hxy
    have := add_left_cancel hxy
    exact smul_right_injective _ hρ.ne' this
  let k : ClosedUnitDisc → S := fun x =>
    (h.symm ⟨g x.1, hto ((hgin x.1).mpr x.2)⟩).1
  have hk : Continuous k := by
    refine continuous_subtype_val.comp (h.symm.continuous.comp ?_)
    exact Continuous.subtype_mk (hg.comp continuous_subtype_val) _
  have hkinj : Function.Injective k := by
    intro x y hxy
    have h₁ := h.symm.injective (Subtype.ext hxy)
    exact Subtype.ext (hginj (congrArg Subtype.val h₁))
  have : CompactSpace ClosedUnitDisc :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : EuclideanPlane) 1)
  let D : Set S := range k
  have hk' : Continuous (rangeFactorization k) := hk.rangeFactorization
  let E : ClosedUnitDisc ≃ₜ D :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective k hkinj) hk'
  have hEv : ∀ x, (E x : S) = k x := fun _ => rfl
  let D' : Set S := Subtype.val '' ((fun y : V => (h y : EuclideanPlane)) ⁻¹'
    Metric.ball (c : EuclideanPlane) ρ)
  have hD'open : IsOpen D' := by
    refine hV.isOpenEmbedding_subtypeVal.isOpenMap _ (Metric.isOpen_ball.preimage ?_)
    exact continuous_subtype_val.comp h.continuous
  have hkD' : ∀ x : ClosedUnitDisc, k x ∈ D' ↔ x.1 ∈ OpenUnitDisc := by
    intro x
    rw [← hgball]
    constructor
    · rintro ⟨y, hy, hyx⟩
      have : y = h.symm ⟨g x.1, hto ((hgin x.1).mpr x.2)⟩ := Subtype.ext hyx
      rw [this] at hy
      simpa using hy
    · intro hx
      refine ⟨h.symm ⟨g x.1, hto ((hgin x.1).mpr x.2)⟩, ?_, rfl⟩
      simpa using hx
  have hbd := disc_boundary D E
  refine ⟨D, D', ⟨E⟩, hD'open, ⟨⟨p, hpV⟩, by simp [c, hρ], rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hy' : (h y : EuclideanPlane) ∈ Metric.ball (c : EuclideanPlane) ρ := hy
    let x : EuclideanPlane := ρ⁻¹ • ((h y : EuclideanPlane) - c)
    have hgx : g x = (h y : EuclideanPlane) := by
      simp only [g, x, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, add_sub_cancel]
    have hxm : x ∈ OpenUnitDisc := by
      rw [← hgball, hgx]
      exact hy'
    refine ⟨⟨x, Metric.ball_subset_closedBall hxm⟩, ?_⟩
    have : (⟨g x, hto ((hgin x).mpr (Metric.ball_subset_closedBall hxm))⟩ : OpenUnitDisc) = h y :=
      Subtype.ext hgx
    simp only [k, this, Homeomorph.symm_apply_apply]
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hclosed ((hgin x.1).mpr x.2)
    have : y = ⟨g x.1, hto ((hgin x.1).mpr x.2)⟩ := Subtype.ext hyx
    rw [this] at hy
    exact hy
  · rw [hbd]
    ext q
    constructor
    · rintro ⟨⟨x, rfl⟩, hq⟩
      refine ⟨x, ?_, rfl⟩
      have hle : ‖x.1‖ ≤ 1 := by simpa [ClosedUnitDisc] using x.2
      have hne : ¬ ‖x.1‖ < 1 := fun hlt => hq ((hkD' x).mpr (by simpa [OpenUnitDisc] using hlt))
      have : ‖x.1‖ = 1 := le_antisymm hle (not_lt.mp hne)
      simpa [UnitCircle] using this
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, rfl⟩, fun hin => ?_⟩
      have h₁ : ‖x.1‖ < 1 := by simpa [OpenUnitDisc] using (hkD' x).mp hin
      have h₂ : ‖x.1‖ = 1 := by simpa [UnitCircle] using hx
      linarith
variable [T2Space S]
theorem isClosed_U_sdiff_edge (Γ : Drawing S) {e : Set S} (he : e ∈ Γ.E) : IsClosed (Γ.U \ e) := by
  have hEq : Γ.U \ e = Γ.V ∪ ⋃ f ∈ Γ.E \ {e}, closure f := by
    ext x
    constructor
    · rintro ⟨hx, hxe⟩
      by_cases hxV : x ∈ Γ.V
      · exact Or.inl hxV
      rw [Γ.U_eq] at hx
      rcases hx with hx | hx
      · exact absurd hx hxV
      obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp hx
      refine Or.inr (mem_iUnion₂.mpr ⟨f, ⟨hf, ?_⟩, hxf⟩)
      rintro rfl
      exact hxe (by rw [← Γ.closure_diff_V hf]; exact ⟨hxf, hxV⟩)
    · rintro (hx | hx)
      · exact ⟨Γ.V_subset_U hx, fun hxe => (he.2.1 hxe).2 hx⟩
      · obtain ⟨f, ⟨hf, hfe⟩, hxf⟩ := mem_iUnion₂.mp hx
        refine ⟨Γ.closure_subset_U hf hxf, fun hxe => ?_⟩
        have hxV : x ∉ Γ.V := (he.2.1 hxe).2
        have hxf' : x ∈ f := by rw [← Γ.closure_diff_V hf]; exact ⟨hxf, hxV⟩
        exact hfe (Γ.edge_eq_of_mem hf he hxf' hxe)
  rw [hEq]
  exact Γ.finite_V.isClosed.union
    ((Γ.finite_edges.subset sdiff_subset).isClosed_biUnion fun _ _ => isClosed_closure)
theorem exists_edge_param (Γ : Drawing S) {e : Set S} (he : e ∈ Γ.E) :
    ∃ γ : unitInterval → S, Continuous γ ∧ γ 0 ∈ Γ.V ∧ γ 1 ∈ Γ.V ∧ InjOn γ (Ioo 0 1) ∧
      γ '' Ioo 0 1 = e := by
  rcases Γ.edge_cond e he with ⟨u, v, huv, hcap, f, hf0, hf1⟩ | ⟨u, hcap, ⟨g⟩⟩
  · have hu : u ∈ closure e ∩ Γ.V := by rw [hcap]; simp
    have hv : v ∈ closure e ∩ Γ.V := by rw [hcap]; simp
    have hinj : Function.Injective fun t => (f t).1 := fun x y h => f.injective (Subtype.ext h)
    refine ⟨fun t => (f t).1, continuous_subtype_val.comp f.continuous, ?_, ?_,
      hinj.injOn, ?_⟩
    · simpa [hf0] using hu.2
    · simpa [hf1] using hv.2
    · have hE := Γ.closure_diff_V he
      ext x
      constructor
      · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
        refine hE.subset ⟨(f t).2, fun hx => ?_⟩
        have hx' : (f t).1 ∈ closure e ∩ Γ.V := ⟨(f t).2, hx⟩
        rw [hcap] at hx'
        rcases hx' with hx' | hx'
        · exact ht0.ne' (f.injective (Subtype.ext (hx'.trans hf0.symm)))
        · exact ht1.ne (f.injective (Subtype.ext ((mem_singleton_iff.mp hx').trans hf1.symm)))
      · intro hx
        have hx' : x ∈ closure e \ Γ.V := by rw [hE]; exact hx
        refine ⟨f.symm ⟨x, hx'.1⟩, ⟨?_, ?_⟩, by simp⟩
        · refine unitInterval.pos_iff_ne_zero.mpr fun h => hx'.2 ?_
          have : x = u := by
            have h₂ := congrArg (fun t => (f t).1) h
            simpa [hf0] using h₂
          exact this ▸ hu.2
        · refine unitInterval.lt_one_iff_ne_one.mpr fun h => hx'.2 ?_
          have : x = v := by
            have h₂ := congrArg (fun t => (f t).1) h
            simpa [hf1] using h₂
          exact this ▸ hv.2
  · have hu : u ∈ closure e ∩ Γ.V := by rw [hcap]; simp
    let z₀ : Circle := g.symm ⟨u, hu.1⟩
    let w : unitInterval → Circle := fun t => z₀ * Circle.exp (2 * Real.pi * t.1)
    have hw : Continuous w := by fun_prop
    have hw0 : w 0 = z₀ := by simp [w]
    have hw1 : w 1 = z₀ := by simp [w]
    have hg0 : (g z₀).1 = u := by simp [z₀]
    have hE := Γ.closure_diff_V he
    have hwinj : InjOn w (Ioo 0 1) := by
      have key : ∀ s t : unitInterval, s < t → t < 1 → 0 < s → w s ≠ w t := by
        intro s t hst ht _ h
        have h₁ : Circle.exp (2 * Real.pi * s.1) = Circle.exp (2 * Real.pi * t.1) :=
          mul_left_cancel h
        have hlt : (s : ℝ) < t := hst
        have ht1 : (t : ℝ) < 1 := ht
        have hs0 : (0 : ℝ) ≤ s := s.2.1
        have hpi := Real.pi_pos
        have hmono : 2 * Real.pi * (s : ℝ) < 2 * Real.pi * t :=
          mul_lt_mul_of_pos_left hlt (by positivity)
        have hb : 2 * Real.pi * (t : ℝ) - 2 * Real.pi * s < 2 * Real.pi := by nlinarith
        have := Circle.exp_injOn_Icc hb ⟨le_rfl, hmono.le⟩ ⟨hmono.le, le_rfl⟩ h₁
        exact hmono.ne this
      intro s hs t ht h
      rcases lt_trichotomy s t with hst | hst | hst
      · exact absurd h (key s t hst ht.2 hs.1)
      · exact hst
      · exact absurd h.symm (key t s hst hs.2 ht.1)
    refine ⟨fun t => (g (w t)).1, continuous_subtype_val.comp (g.continuous.comp hw), ?_, ?_, ?_, ?_⟩
    · simpa [hw0, hg0] using hu.2
    · simpa [hw1, hg0] using hu.2
    · exact fun s hs t ht h => hwinj hs ht (g.injective (Subtype.ext h))
    · ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        refine hE.subset ⟨(g (w t)).2, fun hx => ?_⟩
        have hx' : (g (w t)).1 ∈ closure e ∩ Γ.V := ⟨(g (w t)).2, hx⟩
        rw [hcap] at hx'
        have h₁ : w t = z₀ := g.injective (Subtype.ext (hx'.trans hg0.symm))
        have h₂ : Circle.exp (2 * Real.pi * t.1) = Circle.exp 0 := by
          rw [Circle.exp_zero]
          exact mul_left_cancel (a := z₀) (by rw [mul_one]; exact h₁)
        have ht0 : (0 : ℝ) < t := ht.1
        have ht1 : (t : ℝ) < 1 := ht.2
        have hpi := Real.pi_pos
        have hb : 2 * Real.pi * (t : ℝ) - 0 < 2 * Real.pi := by nlinarith
        have hpos : 0 < 2 * Real.pi * (t : ℝ) := by positivity
        have := Circle.exp_injOn_Icc hb ⟨hpos.le, le_rfl⟩ ⟨le_rfl, hpos.le⟩ h₂
        exact hpos.ne' this
      · intro hx
        have hx' : x ∈ closure e \ Γ.V := by rw [hE]; exact hx
        let y : Circle := g.symm ⟨x, hx'.1⟩
        let q : Circle := z₀⁻¹ * y
        have hq : z₀ * q = y := by simp [q]
        have hq1 : q ≠ 1 := by
          intro h
          rw [h, mul_one] at hq
          have h' : (⟨u, hu.1⟩ : closure e) = ⟨x, hx'.1⟩ := g.symm.injective hq
          have hux : u = x := congrArg Subtype.val h'
          exact hx'.2 (hux ▸ hu.2)
        have hθ : ∃ θ : ℝ, 0 < θ ∧ θ < 2 * Real.pi ∧ Circle.exp θ = q := by
          have harg : Complex.arg q ≠ 0 := fun h => hq1 (Circle.arg_eq_zero.mp h)
          have hexp := Circle.exp_arg q
          have h₁ := Complex.neg_pi_lt_arg (q : ℂ)
          have h₂ := Complex.arg_le_pi (q : ℂ)
          have hpi := Real.pi_pos
          rcases lt_or_gt_of_ne harg with h | h
          · exact ⟨Complex.arg q + 2 * Real.pi, by linarith, by linarith,
              by rw [Circle.exp_add_two_pi, hexp]⟩
          · exact ⟨Complex.arg q, h, by linarith, hexp⟩
        obtain ⟨θ, hθ₀, hθ₁, hθq⟩ := hθ
        have hpi := Real.pi_pos
        have htm : θ / (2 * Real.pi) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one (by positivity)).mpr hθ₁.le⟩
        refine ⟨⟨θ / (2 * Real.pi), htm⟩, ⟨?_, ?_⟩, ?_⟩
        · exact Subtype.mk_lt_mk.mpr (by positivity)
        · exact Subtype.mk_lt_mk.mpr ((div_lt_one (by positivity)).mpr hθ₁)
        · have hmul : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by field_simp
          have hwt : w ⟨θ / (2 * Real.pi), htm⟩ = y := by
            simp only [w, hmul, hθq, hq]
          simp only [hwt, y, Homeomorph.apply_symm_apply]
theorem exists_edge_piece (hS : IsClosedSurface S)
    (Γ : Drawing S) {e : Set S} (he : e ∈ Γ.E) {γ : unitInterval → S} (hγ : Continuous γ)
    (hγ0 : γ 0 ∈ Γ.V) (hγ1 : γ 1 ∈ Γ.V) (hinj : InjOn γ (Ioo 0 1)) (hγe : γ '' Ioo 0 1 = e)
    {t₀ : unitInterval} (ht₀ : t₀ ∈ Ioo (0 : unitInterval) 1) {O : Set S} (hO : IsOpen O)
    (hpO : γ t₀ ∈ O) (hOdis : Disjoint O (Γ.U \ e)) :
    ∃ (D D' : Set S) (a b : unitInterval), IsClosedDisc D ∧ IsOpen D' ∧ γ t₀ ∈ D' ∧ D' ⊆ D ∧ D ⊆ O ∧
      D \ D' = discBd D ∧ a < t₀ ∧ t₀ < b ∧ Icc a b ⊆ Ioo 0 1 ∧ (∀ t, a < t → t < b → γ t ∈ D') ∧
      IsLineWithEnds (γ '' Icc a b) (γ a) (γ b) ∧ γ '' Icc a b ⊆ D ∧
      (γ '' Icc a b) ∩ discBd D = {γ a, γ b} ∧ γ a ≠ γ b := by
  have hpe : γ t₀ ∈ e := hγe ▸ mem_image_of_mem γ ht₀
  obtain ⟨D, D', hD, hD', hpD', hD'D, hDO, hbdD⟩ :=
    exists_closedDisc_nbhd hS hO hpO
  have hVout : ∀ x ∈ Γ.V, x ∉ D := fun x hx hxD =>
    disjoint_left.mp hOdis (hDO hxD) ⟨Γ.V_subset_U hx, fun hxe => (he.2.1 hxe).2 hx⟩
  have hDclosed : IsClosed D := hD.isClosed
  obtain ⟨ht₀0, ht₀1⟩ := ht₀
  have hC₁ : IsCompact {t : unitInterval | t ≤ t₀ ∧ γ t ∉ D'} :=
    (isClosed_Iic.inter (hD'.isClosed_compl.preimage hγ)).isCompact
  have hC₂ : IsCompact {t : unitInterval | t₀ ≤ t ∧ γ t ∉ D'} :=
    (isClosed_Ici.inter (hD'.isClosed_compl.preimage hγ)).isCompact
  obtain ⟨a, ⟨hat, hagamma⟩, hamax⟩ := hC₁.exists_isGreatest
    ⟨0, unitInterval.nonneg _, fun h => hVout _ hγ0 (hD'D h)⟩
  obtain ⟨b, ⟨htb, hbgamma⟩, hbmin⟩ := hC₂.exists_isLeast
    ⟨1, unitInterval.le_one _, fun h => hVout _ hγ1 (hD'D h)⟩
  have hat' : a < t₀ := lt_of_le_of_ne hat fun h => hagamma (h ▸ hpD')
  have htb' : t₀ < b := lt_of_le_of_ne htb fun h => hbgamma (h ▸ hpD')
  have hIoo : ∀ t, a < t → t < b → γ t ∈ D' := by
    intro t h₁ h₂
    by_contra hcon
    rcases le_total t t₀ with h | h
    · exact absurd (hamax ⟨h, hcon⟩) (not_le.mpr h₁)
    · exact absurd (hbmin ⟨h, hcon⟩) (not_le.mpr h₂)
  have hab : a < b := hat'.trans htb'
  have hclosure : ∀ t ∈ closure (Ioo a b), γ t ∈ D := by
    intro t ht
    have h₁ : γ t ∈ closure (γ '' Ioo a b) := image_closure_subset_closure_image hγ ⟨t, ht, rfl⟩
    have h₂ : γ '' Ioo a b ⊆ D := by
      rintro _ ⟨u, hu, rfl⟩
      exact hD'D (hIoo u hu.1 hu.2)
    exact hDclosed.closure_subset_iff.mpr h₂ h₁
  have hamem : γ a ∈ D := hclosure a (by rw [closure_Ioo hab.ne]; exact ⟨le_rfl, hab.le⟩)
  have hbmem : γ b ∈ D := hclosure b (by rw [closure_Ioo hab.ne]; exact ⟨hab.le, le_rfl⟩)
  have ha0 : 0 < a := unitInterval.pos_iff_ne_zero.mpr fun h => hVout _ hγ0 (h ▸ hamem)
  have hb1 : b < 1 := unitInterval.lt_one_iff_ne_one.mpr fun h => hVout _ hγ1 (h ▸ hbmem)
  have hIcc : Icc a b ⊆ Ioo 0 1 := fun t ht => ⟨ha0.trans_le ht.1, ht.2.trans_lt hb1⟩
  have habR : (a : ℝ) < b := hab
  have hρmem : ∀ u : unitInterval, (a : ℝ) + u.1 * (b - a) ∈ Set.Icc (0 : ℝ) 1 := by
    intro u
    have hu₀ := u.2.1
    have hu₁ := u.2.2
    have ha' := a.2.1
    have hb' := b.2.2
    constructor
    · have : 0 ≤ u.1 * ((b : ℝ) - a) := mul_nonneg hu₀ (by linarith)
      linarith
    · have : u.1 * ((b : ℝ) - a) ≤ 1 * ((b : ℝ) - a) :=
        mul_le_mul_of_nonneg_right hu₁ (by linarith)
      linarith
  let ρ : unitInterval → unitInterval := fun u => ⟨(a : ℝ) + u.1 * (b - a), hρmem u⟩
  have hρ : Continuous ρ := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hρIcc : ∀ u, ρ u ∈ Icc a b := by
    intro u
    have hu₀ := u.2.1
    have hu₁ := u.2.2
    constructor
    · have : 0 ≤ u.1 * ((b : ℝ) - a) := mul_nonneg hu₀ (by linarith)
      exact Subtype.mk_le_mk.mpr (by linarith)
    · have : u.1 * ((b : ℝ) - a) ≤ 1 * ((b : ℝ) - a) :=
        mul_le_mul_of_nonneg_right hu₁ (by linarith)
      exact Subtype.mk_le_mk.mpr (by linarith)
  have hρsurj : ∀ t ∈ Icc a b, ∃ u, ρ u = t := by
    intro t ht
    have ht₁ : (a : ℝ) ≤ t := ht.1
    have ht₂ : (t : ℝ) ≤ b := ht.2
    have hd : (0 : ℝ) < b - a := by linarith
    have hu : ((t : ℝ) - a) / (b - a) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by linarith)⟩
    refine ⟨⟨_, hu⟩, Subtype.ext ?_⟩
    change (a : ℝ) + ((t : ℝ) - a) / (b - a) * (b - a) = t
    field_simp
    ring
  have hρ0 : ρ 0 = a := Subtype.ext (by simp [ρ])
  have hρ1 : ρ 1 = b := Subtype.ext (by simp [ρ])
  have hρinj : Function.Injective ρ := by
    intro u v h
    have h₁ : (a : ℝ) + u.1 * (b - a) = a + v.1 * (b - a) := congrArg Subtype.val h
    have hd : ((b : ℝ) - a) ≠ 0 := by linarith
    exact Subtype.ext (mul_right_cancel₀ hd (add_left_cancel h₁))
  let k : unitInterval → S := fun u => γ (ρ u)
  have hk : Continuous k := hγ.comp hρ
  have hkinj : Function.Injective k := fun u v h =>
    hρinj (hinj (hIcc (hρIcc u)) (hIcc (hρIcc v)) h)
  let F : Set S := range k
  have hFmem : ∀ x, x ∈ F ↔ ∃ t ∈ Icc a b, γ t = x := by
    intro x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨ρ u, hρIcc u, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨u, rfl⟩ := hρsurj t ht
      exact ⟨u, rfl⟩
  have hFline : IsLineWithEnds F (γ a) (γ b) := by
    refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective k hkinj)
      hk.rangeFactorization, ?_, ?_⟩
    · change k 0 = γ a
      simp [k, hρ0]
    · change k 1 = γ b
      simp [k, hρ1]
  have hFD : F ⊆ D := by
    rintro x hx
    obtain ⟨t, ht, rfl⟩ := (hFmem x).mp hx
    rcases eq_or_lt_of_le ht.1 with rfl | h₁
    · exact hamem
    rcases eq_or_lt_of_le ht.2 with rfl | h₂
    · exact hbmem
    exact hD'D (hIoo t h₁ h₂)
  have hst : γ a ≠ γ b := fun h => hab.ne (hinj (hIcc ⟨le_rfl, hab.le⟩) (hIcc ⟨hab.le, le_rfl⟩) h)
  have hFcap : F ∩ discBd D = {γ a, γ b} := by
    rw [← hbdD]
    ext x
    constructor
    · rintro ⟨hx, -, hxD'⟩
      obtain ⟨t, ht, rfl⟩ := (hFmem x).mp hx
      rcases eq_or_lt_of_le ht.1 with rfl | h₁
      · exact Or.inl rfl
      rcases eq_or_lt_of_le ht.2 with rfl | h₂
      · exact Or.inr rfl
      exact absurd (hIoo t h₁ h₂) hxD'
    · rintro (rfl | hx)
      · exact ⟨(hFmem _).mpr ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩, hamem, hagamma⟩
      · rw [mem_singleton_iff.mp hx]
        exact ⟨(hFmem _).mpr ⟨b, ⟨hab.le, le_rfl⟩, rfl⟩, hbmem, hbgamma⟩
  have hFeq : F = γ '' Icc a b := by
    ext x
    rw [hFmem]
    rfl
  rw [hFeq] at hFline hFD hFcap
  exact ⟨D, D', a, b, hD, hD', hpD', hD'D, hDO, hbdD, hat', htb', hIcc, hIoo, hFline, hFD, hFcap, hst⟩
theorem exists_edge_sides_off (hS : IsClosedSurface S)
    (Γ : Drawing S) {e : Set S} (he : e ∈ Γ.E) {p : S} (hp : p ∈ e)
    {Z : Set S} (hZ : IsClosed Z) (hpZ : p ∉ Z) :
    ∃ W A₁ A₂ Δ₁ Δ₂ : Set S, IsOpen W ∧ p ∈ W ∧ W ∩ Γ.U ⊆ e ∧ W \ Γ.U ⊆ A₁ ∪ A₂ ∧
      IsPreconnected A₁ ∧ IsPreconnected A₂ ∧ Disjoint A₁ Γ.U ∧ Disjoint A₂ Γ.U ∧
      e ∩ W ⊆ closure A₁ ∧ e ∩ W ⊆ closure A₂ ∧ IsClosed Δ₁ ∧ IsClosed Δ₂ ∧ A₁ ⊆ Δ₁ ∧ A₂ ⊆ Δ₂ ∧
      W ⊆ Δ₁ ∪ Δ₂ ∧ Δ₁ ∩ Δ₂ ⊆ Γ.U ∧ Disjoint A₁ Z ∧ Disjoint A₂ Z := by
  obtain ⟨γ, hγ, hγ0, hγ1, hinj, hγe⟩ := exists_edge_param Γ he
  have hX₀ := isClosed_U_sdiff_edge Γ he
  have hpX₀ : p ∉ Γ.U \ e := fun h => h.2 hp
  obtain ⟨t₀, ht₀, rfl⟩ : p ∈ γ '' Ioo 0 1 := by rw [hγe]; exact hp
  obtain ⟨D, D', a, b, hD, hD', hpD', hD'D, -, hbdD, hat', htb', hIcc, hIoo, hFline, hFD, hFcap, hst⟩ :=
    exists_edge_piece hS Γ he hγ hγ0 hγ1 hinj hγe ht₀ hX₀.isOpen_compl hpX₀ disjoint_compl_left
  obtain ⟨ht₀0, ht₀1⟩ := ht₀
  have hat : a ≤ t₀ := hat'.le
  have htb : t₀ ≤ b := htb'.le
  set F : Set S := γ '' Icc a b with hF
  have hFmem : ∀ x, x ∈ F ↔ ∃ t ∈ Icc a b, γ t = x := fun x => Iff.rfl
  obtain ⟨A₁, A₂, Δ₁, Δ₂, -, hcomp, hΔ₁, hΔ₂, hunion, hmeet, hbd₁, hbd₂, -⟩ :=
    disc_iArc D F (γ a) (γ b) hD hFD hst hFline hFcap
  have hAsub : ∀ A ∈ componentsIn (discBd D \ {γ a, γ b}), A ⊆ discBd D := by
    rintro _ ⟨x, -, rfl⟩
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hA₁ : A₁ ⊆ discBd D := hAsub _ (by rw [hcomp]; simp)
  have hA₂ : A₂ ⊆ discBd D := hAsub _ (by rw [hcomp]; simp)
  have hFU : F ⊆ Γ.U := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := (hFmem x).mp hx
    have hmem : γ t ∈ e := by rw [← hγe]; exact ⟨t, hIcc ht, rfl⟩
    exact (he.2.1 hmem).1
  let Y : Set S := D'ᶜ ∪ (Γ.U \ e) ∪ γ '' {t | t ≤ a ∨ b ≤ t} ∪ Z
  have hY : IsClosed Y := by
    refine ((hD'.isClosed_compl.union hX₀).union ?_).union hZ
    exact ((isClosed_Iic.union isClosed_Ici).isCompact.image hγ).isClosed
  have hpY : γ t₀ ∉ Y := by
    rintro (((h | h) | ⟨t, ht, hteq⟩) | h)
    · exact h hpD'
    · exact h.2 hp
    · have hpV : t ∈ Ioo (0 : unitInterval) 1 := by
        refine ⟨unitInterval.pos_iff_ne_zero.mpr ?_, unitInterval.lt_one_iff_ne_one.mpr ?_⟩
        · rintro rfl
          exact (he.2.1 hp).2 (hteq ▸ hγ0)
        · rintro rfl
          exact (he.2.1 hp).2 (hteq ▸ hγ1)
      have := hinj hpV ⟨ht₀0, ht₀1⟩ hteq
      subst this
      rcases ht with h | h
      · exact absurd h (not_le.mpr hat')
      · exact absurd h (not_le.mpr htb')
    · exact hpZ h
  have hpF : γ t₀ ∈ F := (hFmem _).mpr ⟨t₀, ⟨hat, htb⟩, rfl⟩
  have hFsub : ∀ x ∈ e, x ∉ Y → x ∈ F := by
    intro x hx hxY
    obtain ⟨t, -, rfl⟩ : x ∈ γ '' Ioo 0 1 := by rw [hγe]; exact hx
    refine (hFmem _).mpr ⟨t, ?_, rfl⟩
    have hn : ¬ (t ≤ a ∨ b ≤ t) := fun h => hxY (Or.inl (Or.inr ⟨t, h, rfl⟩))
    push Not at hn
    exact ⟨hn.1.le, hn.2.le⟩
  have side : ∀ Δ A₀ : Set S, IsClosedDisc Δ → discBd Δ = A₀ ∪ F → A₀ ⊆ discBd D →
      ∃ A W : Set S, IsOpen W ∧ γ t₀ ∈ W ∧ IsPreconnected A ∧ A ⊆ Δ ∧ Disjoint A Γ.U ∧ Disjoint A Y ∧
        (∀ x ∈ W, x ∈ D' → x ∈ Δ → x ∉ Γ.U → x ∈ A) ∧
        (∀ x ∈ W, x ∈ e → x ∉ Y → x ∈ closure A) := by
    intro Δ A₀ hΔ hbdΔ hA₀
    have hpbd : γ t₀ ∈ discBd Δ := by rw [hbdΔ]; exact Or.inr hpF
    obtain ⟨A, W, hW, hpW, hconn, hAΔ, hAbd, hAY, hin, hcl⟩ :=
      exists_half_nbhd hΔ hY hpbd hpY
    refine ⟨A, W, hW, hpW, hconn, hAΔ, ?_, hAY, ?_, ?_⟩
    · refine disjoint_left.mpr fun x hxA hxU => ?_
      have hxY : x ∉ Y := disjoint_left.mp hAY hxA
      have hxe : x ∈ e := by
        by_contra hxe
        exact hxY (Or.inl (Or.inl (Or.inr ⟨hxU, hxe⟩)))
      refine disjoint_left.mp hAbd hxA ?_
      rw [hbdΔ]
      exact Or.inr (hFsub x hxe hxY)
    · intro x hxW hxD' hxΔ hxU
      refine hin ⟨⟨hxW, hxΔ⟩, ?_⟩
      rw [hbdΔ]
      rintro (h | h)
      · have hx' := hA₀ h
        rw [← hbdD] at hx'
        exact hx'.2 hxD'
      · exact hxU (hFU h)
    · intro x hxW hxe hxY
      refine hcl ⟨hxW, ?_⟩
      rw [hbdΔ]
      exact Or.inr (hFsub x hxe hxY)
  obtain ⟨S₁, W₁, hW₁, hpW₁, hconn₁, hs₁, hdis₁, hY₁, hin₁, hcl₁⟩ := side Δ₁ A₁ hΔ₁ hbd₁ hA₁
  obtain ⟨S₂, W₂, hW₂, hpW₂, hconn₂, hs₂, hdis₂, hY₂, hin₂, hcl₂⟩ := side Δ₂ A₂ hΔ₂ hbd₂ hA₂
  refine ⟨W₁ ∩ W₂ ∩ Yᶜ, S₁, S₂, Δ₁, Δ₂, (hW₁.inter hW₂).inter hY.isOpen_compl, ⟨⟨hpW₁, hpW₂⟩, hpY⟩,
    ?_, ?_, hconn₁, hconn₂, hdis₁, hdis₂, ?_, ?_, hΔ₁.isCompact.isClosed, hΔ₂.isCompact.isClosed, hs₁,
    hs₂, ?_, ?_, hY₁.mono_right subset_union_right, hY₂.mono_right subset_union_right⟩
  · rintro x ⟨⟨-, hxY⟩, hxU⟩
    by_contra hxe
    exact hxY (Or.inl (Or.inl (Or.inr ⟨hxU, hxe⟩)))
  · rintro x ⟨⟨⟨hx₁, hx₂⟩, hxY⟩, hxU⟩
    have hxD' : x ∈ D' := by
      by_contra h
      exact hxY (Or.inl (Or.inl (Or.inl h)))
    have hxD : x ∈ Δ₁ ∪ Δ₂ := by rw [hunion]; exact hD'D hxD'
    rcases hxD with h | h
    · exact Or.inl (hin₁ x hx₁ hxD' h hxU)
    · exact Or.inr (hin₂ x hx₂ hxD' h hxU)
  · rintro x ⟨hxe, ⟨hx₁, -⟩, hxY⟩
    exact hcl₁ x hx₁ hxe hxY
  · rintro x ⟨hxe, ⟨-, hx₂⟩, hxY⟩
    exact hcl₂ x hx₂ hxe hxY
  · rintro x ⟨-, hxY⟩
    have hxD' : x ∈ D' := by
      by_contra h
      exact hxY (Or.inl (Or.inl (Or.inl h)))
    rw [hunion]
    exact hD'D hxD'
  · rw [hmeet]
    exact hFU
theorem exists_edge_sides_split (hS : IsClosedSurface S)
    (Γ : Drawing S) {e : Set S} (he : e ∈ Γ.E) {p : S} (hp : p ∈ e) :
    ∃ W A₁ A₂ Δ₁ Δ₂ : Set S, IsOpen W ∧ p ∈ W ∧ W ∩ Γ.U ⊆ e ∧ W \ Γ.U ⊆ A₁ ∪ A₂ ∧
      IsPreconnected A₁ ∧ IsPreconnected A₂ ∧ Disjoint A₁ Γ.U ∧ Disjoint A₂ Γ.U ∧
      e ∩ W ⊆ closure A₁ ∧ e ∩ W ⊆ closure A₂ ∧ IsClosed Δ₁ ∧ IsClosed Δ₂ ∧ A₁ ⊆ Δ₁ ∧ A₂ ⊆ Δ₂ ∧
      W ⊆ Δ₁ ∪ Δ₂ ∧ Δ₁ ∩ Δ₂ ⊆ Γ.U := by
  obtain ⟨W, A₁, A₂, Δ₁, Δ₂, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, -, -⟩ :=
    exists_edge_sides_off hS Γ he hp isClosed_empty (notMem_empty p)
  exact ⟨W, A₁, A₂, Δ₁, Δ₂, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆⟩
theorem exists_edge_sides (hS : IsClosedSurface S)
    (Γ : Drawing S) {e : Set S} (he : e ∈ Γ.E) {p : S} (hp : p ∈ e) :
    ∃ W A₁ A₂ : Set S, IsOpen W ∧ p ∈ W ∧ W ∩ Γ.U ⊆ e ∧ W \ Γ.U ⊆ A₁ ∪ A₂ ∧
      IsPreconnected A₁ ∧ IsPreconnected A₂ ∧ Disjoint A₁ Γ.U ∧ Disjoint A₂ Γ.U ∧
      e ∩ W ⊆ closure A₁ ∧ e ∩ W ⊆ closure A₂ := by
  obtain ⟨W, A₁, A₂, -, -, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, -⟩ :=
    exists_edge_sides_split hS Γ he hp
  exact ⟨W, A₁, A₂, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface

variable {S : Type} [TopologicalSpace S]
theorem IsClosedSurface.locallyConnectedSpace (hS : IsClosedSurface S) :
    LocallyConnectedSpace S := by
  refine locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr fun x U hU => ?_
  obtain ⟨V, hV, hxV, ⟨h⟩⟩ := hS.2.2 x
  let P : Set OpenUnitDisc := {y | (h.symm y).1 ∈ interior U}
  have hP : IsOpen P :=
    isOpen_interior.preimage (continuous_subtype_val.comp h.symm.continuous)
  have hP' : IsOpen (Subtype.val '' P : Set EuclideanPlane) :=
    Metric.isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap _ hP
  let c : OpenUnitDisc := h ⟨x, hxV⟩
  have hc : (c : EuclideanPlane) ∈ (Subtype.val '' P : Set EuclideanPlane) :=
    ⟨c, by simpa [P, c] using mem_interior_iff_mem_nhds.mpr hU, rfl⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hP' _ hc
  let B : Set OpenUnitDisc := Subtype.val ⁻¹' Metric.ball (c : EuclideanPlane) δ
  have hBsub : Metric.ball (c : EuclideanPlane) δ ⊆ OpenUnitDisc := by
    intro y hy
    obtain ⟨z, -, rfl⟩ := hball hy
    exact z.2
  have hBconn : IsPreconnected B := by
    refine (IsInducing.subtypeVal :
      IsInducing (Subtype.val : OpenUnitDisc → EuclideanPlane)).isPreconnected_image.mp ?_
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr hBsub]
    exact (convex_ball _ _).isPreconnected
  let f : OpenUnitDisc → S := fun y => (h.symm y).1
  have hf : Continuous f := continuous_subtype_val.comp h.symm.continuous
  have hEq : f '' B = Subtype.val '' ((fun y : V => (h y : EuclideanPlane)) ⁻¹'
      Metric.ball (c : EuclideanPlane) δ) := by
    ext q
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨h.symm y, ?_, rfl⟩
      simp only [mem_preimage, Homeomorph.apply_symm_apply]
      exact hy
    · rintro ⟨y, hy, rfl⟩
      exact ⟨h y, hy, by simp [f]⟩
  refine ⟨f '' B, ?_, ?_, ?_, ⟨⟨f c, c, by simp [B, hδ], rfl⟩, hBconn.image _ hf.continuousOn⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzy⟩ := hball hy
    have : z = y := Subtype.ext hzy
    subst this
    exact interior_subset hz
  · rw [hEq]
    exact hV.isOpenEmbedding_subtypeVal.isOpenMap _
      (Metric.isOpen_ball.preimage (continuous_subtype_val.comp h.continuous))
  · exact ⟨c, by simp [B, hδ], by simp [f, c]⟩
variable (Γ : Drawing S)
theorem mem_R_iff {r : Set S} :
    r ∈ Γ.R ↔ ∃ x, x ∉ Γ.U ∧ r = connectedComponentIn (univ \ Γ.U) x := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx.2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, ⟨mem_univ _, hx⟩, rfl⟩
variable {Γ}
theorem region_subset {r : Set S} (hr : r ∈ Γ.R) : r ⊆ Γ.Uᶜ := by
  obtain ⟨x, -, rfl⟩ := (mem_R_iff Γ).mp hr
  exact fun y hy => (connectedComponentIn_subset _ _ hy).2
theorem region_isPreconnected {r : Set S} (hr : r ∈ Γ.R) : IsPreconnected r := by
  obtain ⟨x, -, rfl⟩ := (mem_R_iff Γ).mp hr
  exact isPreconnected_connectedComponentIn
theorem region_nonempty {r : Set S} (hr : r ∈ Γ.R) : r.Nonempty := by
  obtain ⟨x, hx, rfl⟩ := (mem_R_iff Γ).mp hr
  exact ⟨x, mem_connectedComponentIn ⟨mem_univ _, hx⟩⟩
theorem region_isOpen [LocallyConnectedSpace S] {r : Set S} (hr : r ∈ Γ.R) : IsOpen r := by
  obtain ⟨x, -, rfl⟩ := (mem_R_iff Γ).mp hr
  have : IsOpen (univ \ Γ.U) := isOpen_univ.sdiff Γ.isClosed_U
  exact this.connectedComponentIn
theorem region_eq_of_mem {r r' : Set S} (hr : r ∈ Γ.R) (hr' : r' ∈ Γ.R) {x : S} (hx : x ∈ r)
    (hx' : x ∈ r') : r = r' := by
  obtain ⟨y, -, rfl⟩ := (mem_R_iff Γ).mp hr
  obtain ⟨z, -, rfl⟩ := (mem_R_iff Γ).mp hr'
  rw [connectedComponentIn_eq hx, connectedComponentIn_eq hx']
theorem subset_region {r A : Set S} (hr : r ∈ Γ.R) (hA : IsPreconnected A)
    (hdis : Disjoint A Γ.U) {x : S} (hxA : x ∈ A) (hxr : x ∈ r) : A ⊆ r := by
  obtain ⟨y, -, rfl⟩ := (mem_R_iff Γ).mp hr
  rw [connectedComponentIn_eq hxr]
  exact hA.subset_connectedComponentIn hxA fun z hz => ⟨mem_univ _, disjoint_left.mp hdis hz⟩
theorem exists_region_of_notMem {x : S} (hx : x ∉ Γ.U) : ∃ r ∈ Γ.R, x ∈ r :=
  ⟨_, (mem_R_iff Γ).mpr ⟨x, hx, rfl⟩, mem_connectedComponentIn ⟨mem_univ _, hx⟩⟩
theorem closure_region_subset [LocallyConnectedSpace S] {r : Set S} (hr : r ∈ Γ.R) :
    closure r ⊆ r ∪ Γ.U := by
  intro y hy
  by_cases hyU : y ∈ Γ.U
  · exact Or.inr hyU
  obtain ⟨r', hr', hyr'⟩ := exists_region_of_notMem hyU
  obtain ⟨z, hz', hz⟩ := mem_closure_iff.mp hy r' (region_isOpen hr') hyr'
  rw [region_eq_of_mem hr hr' hz hz']
  exact Or.inl hyr'
theorem edge_subset_closure_of_incident (hS : IsClosedSurface S)
    {e r : Set S} (he : e ∈ Γ.E) (hr : r ∈ Γ.R)
    (hinc : (e ∩ closure r).Nonempty) : e ⊆ closure r := by
  have : T2Space S := hS.2.1
  have hstep : ∀ p ∈ e ∩ closure r, ∃ W : Set S, IsOpen W ∧ p ∈ W ∧ e ∩ W ⊆ closure r := by
    rintro p ⟨hpe, hpr⟩
    obtain ⟨W, A₁, A₂, hW, hpW, -, hsub, h₁, h₂, d₁, d₂, c₁, c₂⟩ := exists_edge_sides hS Γ he hpe
    refine ⟨W, hW, hpW, ?_⟩
    obtain ⟨x, hxW, hxr⟩ := mem_closure_iff.mp hpr W hW hpW
    have hxU : x ∉ Γ.U := region_subset hr hxr
    rcases hsub ⟨hxW, hxU⟩ with hx | hx
    · exact c₁.trans (closure_mono (subset_region hr h₁ d₁ hx hxr))
    · exact c₂.trans (closure_mono (subset_region hr h₂ d₂ hx hxr))
  choose! W hWo hpW hWs using hstep
  let O : Set S := ⋃ p ∈ e ∩ closure r, W p
  have hO : IsOpen O := isOpen_biUnion fun p hp => hWo p hp
  by_contra hcon
  obtain ⟨z, hze, hzr⟩ := not_subset.mp hcon
  have hconn : IsPreconnected e := he.2.2.1.isConnected.isPreconnected
  have hcov : e ⊆ O ∪ (closure r)ᶜ := by
    intro y hy
    by_cases hyr : y ∈ closure r
    · exact Or.inl (mem_iUnion₂.mpr ⟨y, ⟨hy, hyr⟩, hpW y ⟨hy, hyr⟩⟩)
    · exact Or.inr hyr
  obtain ⟨p, hp⟩ := hinc
  obtain ⟨y, hye, hyO, hyr⟩ := hconn O (closure r)ᶜ hO isClosed_closure.isOpen_compl hcov
    ⟨p, hp.1, mem_iUnion₂.mpr ⟨p, hp, hpW p hp⟩⟩ ⟨z, hze, hzr⟩
  obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.mp hyO
  exact hyr (hWs q hq ⟨hye, hyq⟩)
theorem region_incident_two (hS : IsClosedSurface S)
    {e r₁ r₂ r₃ : Set S} (he : e ∈ Γ.E) (h₁ : r₁ ∈ Γ.R) (h₂ : r₂ ∈ Γ.R)
    (h₃ : r₃ ∈ Γ.R) (i₁ : e ⊆ closure r₁) (i₂ : e ⊆ closure r₂) (i₃ : e ⊆ closure r₃) :
    r₁ = r₂ ∨ r₁ = r₃ ∨ r₂ = r₃ := by
  have : T2Space S := hS.2.1
  obtain ⟨p, hp⟩ := he.1
  obtain ⟨W, A₁, A₂, hW, hpW, -, hsub, c₁, c₂, d₁, d₂, -, -⟩ := exists_edge_sides hS Γ he hp
  have hside : ∀ r ∈ Γ.R, e ⊆ closure r → (∃ x ∈ A₁, x ∈ r) ∨ ∃ x ∈ A₂, x ∈ r := by
    intro r hr hi
    obtain ⟨x, hxW, hxr⟩ := mem_closure_iff.mp (hi hp) W hW hpW
    rcases hsub ⟨hxW, region_subset hr hxr⟩ with hx | hx
    · exact Or.inl ⟨x, hx, hxr⟩
    · exact Or.inr ⟨x, hx, hxr⟩
  have hsame : ∀ {A r r' : Set S}, IsPreconnected A → Disjoint A Γ.U → r ∈ Γ.R → r' ∈ Γ.R →
      (∃ x ∈ A, x ∈ r) → (∃ x ∈ A, x ∈ r') → r = r' := by
    rintro A r r' hA hd hr hr' ⟨x, hxA, hxr⟩ ⟨y, hyA, hyr⟩
    exact region_eq_of_mem hr hr' (subset_region hr hA hd hxA hxr hyA) hyr
  rcases hside r₁ h₁ i₁ with a | a <;> rcases hside r₂ h₂ i₂ with b | b <;>
    rcases hside r₃ h₃ i₃ with c | c
  · exact Or.inl (hsame c₁ d₁ h₁ h₂ a b)
  · exact Or.inl (hsame c₁ d₁ h₁ h₂ a b)
  · exact Or.inr (Or.inl (hsame c₁ d₁ h₁ h₃ a c))
  · exact Or.inr (Or.inr (hsame c₂ d₂ h₂ h₃ b c))
  · exact Or.inr (Or.inr (hsame c₁ d₁ h₂ h₃ b c))
  · exact Or.inr (Or.inl (hsame c₂ d₂ h₁ h₃ a c))
  · exact Or.inl (hsame c₂ d₂ h₁ h₂ a b)
  · exact Or.inl (hsame c₂ d₂ h₁ h₂ a b)
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface

variable {S : Type} [TopologicalSpace S]
theorem isPreconnected_sdiff_of_local [LocallyConnectedSpace S] {G T : Set S} (hG : IsOpen G)
    (hGc : IsPreconnected G) (hT : IsClosed (Gᶜ ∪ T)) (hTG : (G ∩ T).Nonempty) {a : S}
    (ha : a ∈ G \ T)
    (hloc : ∀ x ∈ G \ T, ((G ∩ T) ∩ closure (connectedComponentIn (G \ T) x)).Nonempty →
      a ∈ connectedComponentIn (G \ T) x) : IsPreconnected (G \ T) := by
  have hopen : IsOpen (G \ T) := by
    have : G \ T = (Gᶜ ∪ T)ᶜ := by
      ext y
      simp [not_or]
    rw [this]
    exact hT.isOpen_compl
  have hcomp : ∀ x ∈ G \ T, a ∈ connectedComponentIn (G \ T) x := by
    intro x hx
    refine hloc x hx ?_
    by_contra hcon
    set C := connectedComponentIn (G \ T) x with hC
    have hCo : IsOpen C := hopen.connectedComponentIn
    have hxC : x ∈ C := mem_connectedComponentIn hx
    obtain ⟨t, ht⟩ := hTG
    have htC : t ∉ closure C := fun h => hcon ⟨t, ht, h⟩
    have hcov : G ⊆ C ∪ (closure C)ᶜ := by
      intro y hy
      by_cases hyc : y ∈ closure C
      · refine Or.inl ?_
        by_cases hyT : y ∈ T
        · exact absurd ⟨y, ⟨hy, hyT⟩, hyc⟩ hcon
        have hy' : y ∈ G \ T := ⟨hy, hyT⟩
        have hop : IsOpen (connectedComponentIn (G \ T) y) := hopen.connectedComponentIn
        obtain ⟨z, hz, hzC⟩ := mem_closure_iff.mp hyc _ hop (mem_connectedComponentIn hy')
        rw [hC, connectedComponentIn_eq hzC, ← connectedComponentIn_eq hz]
        exact mem_connectedComponentIn hy'
      · exact Or.inr hyc
    obtain ⟨y, -, hy₁, hy₂⟩ := hGc C (closure C)ᶜ hCo isClosed_closure.isOpen_compl hcov
      ⟨x, (connectedComponentIn_subset _ _ hxC).1, hxC⟩ ⟨t, ht.1, htC⟩
    exact hy₂ (subset_closure hy₁)
  have hEq : G \ T = connectedComponentIn (G \ T) a := by
    refine subset_antisymm (fun x hx => ?_) (connectedComponentIn_subset _ _)
    rw [← connectedComponentIn_eq (hcomp x hx)]
    exact mem_connectedComponentIn hx
  rw [hEq]
  exact isPreconnected_connectedComponentIn
variable [T2Space S]
theorem deleteEdge_U (Γ : Drawing S) {e : Set S} (he : e ∈ Γ.E) :
    (Γ.deleteEdge e).U = Γ.U \ e := by
  have hV : (Γ.deleteEdge e).V = Γ.V := by
    apply subset_antisymm (Drawing.span_isSubdrawing Γ _ _).1
    intro x hx
    exact Or.inl ⟨hx, hx⟩
  have hE : (Γ.deleteEdge e).E = Γ.E \ {e} := by
    rw [Drawing.deleteEdge, Γ.span_E]
    ext f
    exact ⟨fun h => h.1, fun h => ⟨h, h.1⟩⟩
  rw [Drawing.U_eq, hV, hE]
  ext x
  constructor
  · rintro (hx | hx)
    · exact ⟨Γ.V_subset_U hx, fun hxe => (he.2.1 hxe).2 hx⟩
    · obtain ⟨f, ⟨hf, hfe⟩, hxf⟩ := mem_iUnion₂.mp hx
      refine ⟨Γ.closure_subset_U hf hxf, fun hxe => ?_⟩
      have hxV : x ∉ Γ.V := (he.2.1 hxe).2
      have hxf' : x ∈ f := by rw [← Γ.closure_diff_V hf]; exact ⟨hxf, hxV⟩
      exact hfe (Γ.edge_eq_of_mem hf he hxf' hxe)
  · rintro ⟨hx, hxe⟩
    rw [Γ.U_eq] at hx
    rcases hx with hx | hx
    · exact Or.inl hx
    obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp hx
    by_cases hfe : f = e
    · subst hfe
      refine Or.inl ?_
      by_contra hxV
      exact hxe (by rw [← Γ.closure_diff_V hf]; exact ⟨hxf, hxV⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨f, ⟨hf, hfe⟩, hxf⟩)
theorem deleteEdge_E (Γ : Drawing S) (e : Set S) : (Γ.deleteEdge e).E = Γ.E \ {e} := by
  rw [Drawing.deleteEdge, Γ.span_E]
  ext f
  exact ⟨fun h => h.1, fun h => ⟨h, h.1⟩⟩
omit [T2Space S] in
theorem IsLineWithEnds.symm {L : Set S} {u v : S} (h : IsLineWithEnds L u v) :
    IsLineWithEnds L v u := by
  obtain ⟨f, h₀, h₁⟩ := h
  refine ⟨unitInterval.symmHomeomorph.trans f, ?_, ?_⟩
  · simpa using h₁
  · simpa using h₀
end GraphMinor.GM11
end
section
namespace GraphMinor.Surface
open Set Function Complex Real Topology

noncomputable def circleOpenArc (x y : Circle) : Set Circle :=
  Circle.path x y '' Ioo 0 1
theorem compl_range_circlePath {x y : Circle} (h : x ≠ y) :
    (range (Circle.path x y))ᶜ = circleOpenArc y x :=
  Circle.compl_range_path h
theorem isPathConnected_circleOpenArc (x y : Circle) :
    IsPathConnected (circleOpenArc x y) := by
  have hIoo : (Ioo (0 : unitInterval) 1).Nonempty := by
    refine ⟨⟨2⁻¹, by constructor <;> linarith⟩, ?_⟩
    simp only [mem_Ioo, ← unitInterval.coe_pos, ← unitInterval.coe_lt_one]
    constructor <;> linarith
  have hconv : Convex ℝ (Subtype.val '' (Ioo (0 : unitInterval) 1)) := by
    have heq : Subtype.val '' (Ioo (0 : unitInterval) 1) = Ioo (0 : ℝ) 1 := by
      ext r
      simp only [mem_image, mem_Ioo, Subtype.exists]
      exact ⟨fun ⟨a, ⟨h0, h1⟩, ⟨ha0, ha1⟩, hr⟩ => hr ▸ ⟨ha0, ha1⟩,
        fun ⟨hr0, hr1⟩ => ⟨r, ⟨hr0.le, hr1.le⟩, ⟨hr0, hr1⟩, rfl⟩⟩
    rw [heq]
    exact convex_Ioo 0 1
  have hpc : IsPathConnected (Ioo (0 : unitInterval) 1) := by
    rw [IsInducing.subtypeVal.isPathConnected_iff]
    exact hconv.isPathConnected (hIoo.image _)
  exact hpc.image (Circle.path x y).continuous
theorem compl_pair_eq_union_circleOpenArc {x y : Circle} (h : x ≠ y) :
    ({x, y} : Set Circle)ᶜ = circleOpenArc x y ∪ circleOpenArc y x := by
  rw [← Circle.range_path_inter_range_path h, compl_inter,
    compl_range_circlePath h, compl_range_circlePath h.symm, union_comm]
end GraphMinor.Surface
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval

variable {S : Type} [TopologicalSpace S]
section Lines
theorem isLineWithEnds_range [T2Space S] (f : C(I, S)) (hf : Function.Injective f) :
    IsLineWithEnds (range f) (f 0) (f 1) := by
  let e : I ≃ₜ range f :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective f hf)
      f.continuous.rangeFactorization
  exact ⟨e, rfl, rfl⟩
theorem IsLineWithEnds.union [T2Space S] {L₁ L₂ : Set S} {v p q : S} (h₁ : IsLineWithEnds L₁ v p)
    (h₂ : IsLineWithEnds L₂ v q) (h : L₁ ∩ L₂ = {v}) : IsLineWithEnds (L₁ ∪ L₂) p q := by
  obtain ⟨f₁, hf₁0, hf₁1⟩ := h₁
  obtain ⟨f₂, hf₂0, hf₂1⟩ := h₂
  let c₁ : Path p v :=
    ⟨⟨fun t => (f₁ (σ t)).1, by fun_prop⟩, by simpa using hf₁1, by simpa using hf₁0⟩
  let c₂ : Path v q := ⟨⟨fun t => (f₂ t).1, by fun_prop⟩, hf₂0, hf₂1⟩
  have hc₁ : Function.Injective c₁ := fun x y hxy => by
    have := f₁.injective (Subtype.ext hxy)
    simpa using this
  have hc₂ : Function.Injective c₂ := fun x y hxy => f₂.injective (Subtype.ext hxy)
  have hr₁ : range c₁ = L₁ := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact (f₁ (σ t)).2
    · intro hx
      obtain ⟨t, ht⟩ := f₁.surjective ⟨x, hx⟩
      exact ⟨σ t, by simp [c₁, ht]⟩
  have hr₂ : range c₂ = L₂ := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact (f₂ t).2
    · intro hx
      obtain ⟨t, ht⟩ := f₂.surjective ⟨x, hx⟩
      exact ⟨t, by simp [c₂, ht]⟩
  have hinj : Function.Injective (c₁.trans c₂) := by
    have hcross : ∀ a b : I, c₁ a = c₂ b → a = 1 ∧ b = 0 := by
      intro a b hab
      have hv : c₁ a ∈ L₁ ∩ L₂ := ⟨hr₁ ▸ mem_range_self a, hab ▸ hr₂ ▸ mem_range_self b⟩
      rw [h] at hv
      have h₁ : c₁ a = c₁ 1 := by simpa using hv
      have h₂ : c₂ b = c₂ 0 := by rw [← hab, h₁]; simp
      exact ⟨hc₁ h₁, hc₂ h₂⟩
    intro x y hxy
    simp only [Path.trans_apply] at hxy
    split_ifs at hxy with h₁ h₂ h₂
    · have := hc₁ hxy
      have := congrArg Subtype.val this
      simp only at this
      exact Subtype.ext (by linarith)
    · obtain ⟨h₃, h₄⟩ := hcross _ _ hxy
      have := congrArg Subtype.val h₃
      have h₅ := congrArg Subtype.val h₄
      simp only [Icc.coe_one, Icc.coe_zero] at this h₅
      exact Subtype.ext (by linarith)
    · obtain ⟨h₃, h₄⟩ := hcross _ _ hxy.symm
      have := congrArg Subtype.val h₃
      have h₅ := congrArg Subtype.val h₄
      simp only [Icc.coe_one, Icc.coe_zero] at this h₅
      exact Subtype.ext (by linarith)
    · have := hc₂ hxy
      have := congrArg Subtype.val this
      simp only at this
      exact Subtype.ext (by linarith)
  have := isLineWithEnds_range (c₁.trans c₂).toContinuousMap hinj
  have hrange : range (c₁.trans c₂).toContinuousMap = L₁ ∪ L₂ := by
    change range (c₁.trans c₂) = _
    rw [Path.trans_range, hr₁, hr₂]
  rw [hrange] at this
  simpa using this
theorem IsLineWithEnds.isPreconnected_sdiff {L : Set S} {v p : S} (h : IsLineWithEnds L v p) :
    IsPreconnected (L \ {v}) := by
  obtain ⟨f, hf0, hf1⟩ := h
  have hEq : L \ {v} = (fun t => (f t).1) '' Ioc (0 : I) 1 := by
    ext x
    constructor
    · rintro ⟨hx, hxv⟩
      obtain ⟨t, ht⟩ := f.surjective ⟨x, hx⟩
      have ht0 : t ≠ 0 := by
        rintro rfl
        exact hxv (by rw [← hf0, ht]; rfl)
      exact ⟨t, ⟨unitInterval.pos_iff_ne_zero.mpr ht0, le_top⟩, by simp [ht]⟩
    · rintro ⟨t, ⟨h0, -⟩, rfl⟩
      refine ⟨(f t).2, fun hv => ?_⟩
      have : f t = f 0 := Subtype.ext (hv.trans hf0.symm)
      exact h0.ne (f.injective this).symm
  rw [hEq]
  exact (isPreconnected_Ioc).image _ (by fun_prop)
theorem IsLineWithEnds.mem_closure_sdiff {L : Set S} {v p : S} (h : IsLineWithEnds L v p) :
    v ∈ closure (L \ {v}) := by
  obtain ⟨f, hf0, hf1⟩ := h
  have h1 : (0 : I) ∈ closure (Ioc (0 : I) 1) := by
    rw [closure_Ioc (zero_ne_one)]
    simp
  have hc : Continuous fun t => (f t).1 := by fun_prop
  have h2 := map_mem_closure hc h1 (t := L \ {v}) (by
    rintro t ⟨h0, -⟩
    refine ⟨(f t).2, fun hv => ?_⟩
    have : f t = f 0 := Subtype.ext (hv.trans hf0.symm)
    exact h0.ne (f.injective this).symm)
  rwa [hf0] at h2
theorem mem_closure_of_mem_componentsIn {F A : Set S} (hF : IsOArc F) {x y : S} (hx : x ∈ F)
    (hy : y ∈ F) (hxy : x ≠ y) (hA : A ∈ componentsIn (F \ {x, y})) : x ∈ closure A := by
  obtain ⟨φ⟩ := hF
  obtain ⟨a, ha⟩ := φ.surjective ⟨x, hx⟩
  obtain ⟨b, hb⟩ := φ.surjective ⟨y, hy⟩
  have hab : a ≠ b := by
    rintro rfl
    exact hxy (congrArg Subtype.val (ha.symm.trans hb))
  let ι : Circle → S := fun w => (φ w).1
  have hι : Continuous ι := by fun_prop
  have hιinj : Function.Injective ι := fun u w h => φ.injective (Subtype.ext h)
  have hιa : ι a = x := by simp [ι, ha]
  have hιb : ι b = y := by simp [ι, hb]
  have hsub : ∀ c d : Circle, c ≠ d → (c = a ∧ d = b ∨ c = b ∧ d = a) →
      ι '' circleOpenArc c d ⊆ F \ {x, y} := by
    rintro c d hcd hor _ ⟨w, hw, rfl⟩
    refine ⟨(φ w).2, ?_⟩
    have h₁ : w ∈ ({a, b}ᶜ : Set Circle) := by
      rw [compl_pair_eq_union_circleOpenArc hab]
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl hw
      · exact Or.inr hw
    rintro (h | h)
    · exact h₁ (Or.inl (hιinj (h.trans hιa.symm)))
    · exact h₁ (Or.inr (hιinj (h.trans hιb.symm)))
  have hconn : ∀ c d : Circle, IsPreconnected (ι '' circleOpenArc c d) := fun c d =>
    (isPathConnected_circleOpenArc c d).isConnected.isPreconnected.image _ hι.continuousOn
  have hclos : ∀ c d : Circle, c ≠ d → ι c ∈ closure (ι '' circleOpenArc c d) ∧
      ι d ∈ closure (ι '' circleOpenArc c d) := by
    intro c d hcd
    have h0 : (0 : I) ∈ closure (Ioo (0 : I) 1) := by
      rw [closure_Ioo zero_ne_one]
      simp
    have h1 : (1 : I) ∈ closure (Ioo (0 : I) 1) := by
      rw [closure_Ioo zero_ne_one]
      simp
    have hc : Continuous fun t => ι (Circle.path c d t) := by fun_prop
    have m0 := map_mem_closure hc h0 (t := ι '' circleOpenArc c d) fun t ht =>
      mem_image_of_mem _ (mem_image_of_mem _ ht)
    have m1 := map_mem_closure hc h1 (t := ι '' circleOpenArc c d) fun t ht =>
      mem_image_of_mem _ (mem_image_of_mem _ ht)
    simpa using And.intro m0 m1
  obtain ⟨z, hz, rfl⟩ := hA
  have hz' : (⟨z, hz.1⟩ : F) = φ (φ.symm ⟨z, hz.1⟩) := by simp
  have hzι : z = ι (φ.symm ⟨z, hz.1⟩) := by simp [ι]
  set w := φ.symm ⟨z, hz.1⟩ with hw
  have hwc : w ∈ ({a, b}ᶜ : Set Circle) := by
    rintro (h | h)
    · exact hz.2 (Or.inl (by rw [hzι, h]; exact hιa))
    · exact hz.2 (Or.inr (by rw [hzι, h]; exact hιb))
  rw [compl_pair_eq_union_circleOpenArc hab] at hwc
  rcases hwc with hwc | hwc
  · have hs := (hconn a b).subset_connectedComponentIn (x := z) ⟨w, hwc, hzι.symm⟩
      (hsub a b hab (Or.inl ⟨rfl, rfl⟩))
    exact closure_mono hs (hιa ▸ (hclos a b hab).1)
  · have hs := (hconn b a).subset_connectedComponentIn (x := z) ⟨w, hwc, hzι.symm⟩
      (hsub b a hab.symm (Or.inr ⟨rfl, rfl⟩))
    exact closure_mono hs (hιa ▸ (hclos b a hab.symm).2)
theorem discBd_subset (Δ : Set S) : discBd Δ ⊆ Δ := by
  rintro _ ⟨x, -, rfl⟩
  exact x.2
private theorem disjoint_of_mem_componentsIn {T A B : Set S} (hA : A ∈ componentsIn T)
    (hB : B ∈ componentsIn T) (h : A ≠ B) : Disjoint A B := by
  obtain ⟨x, hx, rfl⟩ := hA
  obtain ⟨y, hy, rfl⟩ := hB
  refine Set.disjoint_left.mpr fun z hz hz' => h ?_
  rw [connectedComponentIn_eq hz, connectedComponentIn_eq hz']
private theorem exists_component_superset {T X : Set S} (hX : IsPreconnected X) (hne : X.Nonempty)
    (hsub : X ⊆ T) : ∃ A ∈ componentsIn T, X ⊆ A := by
  obtain ⟨x, hx⟩ := hne
  exact ⟨_, ⟨x, hsub hx, rfl⟩, hX.subset_connectedComponentIn hx hsub⟩
private theorem subset_of_mem_componentsIn {T A : Set S} (hA : A ∈ componentsIn T) : A ⊆ T := by
  obtain ⟨x, -, rfl⟩ := hA
  exact connectedComponentIn_subset _ _
private theorem split_sector_aux {Q Jk Jl Jc B A₁ A₂ Δ₁ Δ₂ : Set S} {v p : S}
    (hdisj : Disjoint A₁ A₂) (hunion : discBd Q \ {v, p} ⊆ A₁ ∪ A₂)
    (hA₁ : A₁ ⊆ discBd Q \ {v, p}) (h₁ : discBd Δ₁ = A₁ ∪ Jc) (h₂ : discBd Δ₂ = A₂ ∪ Jc)
    (hΔ : Δ₁ ∩ Δ₂ = Jc) (hv : v ∈ Jc) (hp : p ∈ Jc)
    (hbd : discBd Q = Jk ∪ Jl ∪ B) (hkA : Jk \ {v} ⊆ A₁) (hlA : Jl \ {v} ⊆ A₂)
    (hcl : Jc ∩ Jl = {v}) (hvk : v ∈ Jk) :
    (∃ B' ⊆ B, discBd Δ₁ = Jk ∪ Jc ∪ B') ∧ Δ₁ ∩ discBd Q ⊆ discBd Δ₁ ∧ Jl ∩ Δ₁ ⊆ {v} := by
  have hA₂Δ : A₂ ⊆ Δ₂ := fun x hx => discBd_subset _ (h₂ ▸ Or.inl hx)
  have hnot : ∀ x ∈ Jl, x ∈ Δ₁ → x = v := by
    intro x hx hxΔ
    by_cases hxv : x = v
    · exact hxv
    · have hx₂ : x ∈ Δ₁ ∩ Δ₂ := ⟨hxΔ, hA₂Δ (hlA ⟨hx, hxv⟩)⟩
      rw [hΔ] at hx₂
      have : x ∈ Jc ∩ Jl := ⟨hx₂, hx⟩
      rw [hcl] at this
      exact this
  refine ⟨⟨A₁ ∩ B, inter_subset_right, ?_⟩, ?_, fun x hx => hnot x hx.1 hx.2⟩
  · rw [h₁]
    ext x
    constructor
    · rintro (hx | hx)
      · have hxQ := (hA₁ hx).1
        rw [hbd] at hxQ
        rcases hxQ with (hxk | hxl) | hxB
        · exact Or.inl (Or.inl hxk)
        · have hxv : x ≠ v := fun h => (hA₁ hx).2 (Or.inl h)
          exact absurd (hlA ⟨hxl, hxv⟩) (Set.disjoint_left.mp hdisj hx)
        · exact Or.inr ⟨hx, hxB⟩
      · exact Or.inl (Or.inr hx)
    · rintro ((hx | hx) | hx)
      · by_cases hxv : x = v
        · exact Or.inr (hxv ▸ hv)
        · exact Or.inl (hkA ⟨hx, hxv⟩)
      · exact Or.inr hx
      · exact Or.inl hx.1
  · rintro x ⟨hxΔ, hxQ⟩
    rw [h₁]
    by_cases hxc : x ∈ ({v, p} : Set S)
    · rcases hxc with rfl | rfl
      · exact Or.inr hv
      · exact Or.inr hp
    · rcases hunion ⟨hxQ, hxc⟩ with hx | hx
      · exact Or.inl hx
      · have hx₂ : x ∈ Δ₁ ∩ Δ₂ := ⟨hxΔ, hA₂Δ hx⟩
        rw [hΔ] at hx₂
        exact Or.inr hx₂
theorem split_sector {Q Jk Jl Jc B E : Set S}
    {v pk pl pc : S} (hQ : IsClosedDisc Q) (hk : IsLineWithEnds Jk v pk)
    (hl : IsLineWithEnds Jl v pl) (hc : IsLineWithEnds Jc v pc) (hkv : v ≠ pk) (hlv : v ≠ pl)
    (hcv : v ≠ pc) (hbd : discBd Q = Jk ∪ Jl ∪ B) (hBE : B ⊆ E) (hE : IsClosed E) (hvE : v ∉ E)
    (hcQ : Jc ⊆ Q) (hcbd : Jc ∩ discBd Q = {v, pc}) (hck : Jc ∩ Jk = {v}) (hcl : Jc ∩ Jl = {v}) :
    ∃ Δ₁ Δ₂ : Set S, IsClosedDisc Δ₁ ∧ IsClosedDisc Δ₂ ∧ Δ₁ ∪ Δ₂ = Q ∧ Δ₁ ∩ Δ₂ = Jc ∧
      (∃ B' ⊆ B, discBd Δ₁ = Jk ∪ Jc ∪ B') ∧ (∃ B' ⊆ B, discBd Δ₂ = Jc ∪ Jl ∪ B') ∧
      Δ₁ ∩ discBd Q ⊆ discBd Δ₁ ∧ Δ₂ ∩ discBd Q ⊆ discBd Δ₂ ∧ Jl ∩ Δ₁ ⊆ {v} ∧ Jk ∩ Δ₂ ⊆ {v} := by
  obtain ⟨A₁, A₂, Δ₁, Δ₂, hne, hcomp, hd₁, hd₂, hun, hint, hb₁, hb₂, -⟩ :=
    disc_iArc Q Jc v pc hQ hcQ hcv hc hcbd
  have hvmem : v ∈ Jc ∩ discBd Q := by rw [hcbd]; simp
  have hpmem : pc ∈ Jc ∩ discBd Q := by rw [hcbd]; simp
  have hvc : v ∈ Jc := hvmem.1
  have hpc : pc ∈ Jc := hpmem.1
  have hA₁m : A₁ ∈ componentsIn (discBd Q \ {v, pc}) := by rw [hcomp]; simp
  have hA₂m : A₂ ∈ componentsIn (discBd Q \ {v, pc}) := by rw [hcomp]; simp
  have hdisj := disjoint_of_mem_componentsIn hA₁m hA₂m hne
  have hunion : discBd Q \ {v, pc} ⊆ A₁ ∪ A₂ := by
    intro x hx
    have : connectedComponentIn (discBd Q \ {v, pc}) x ∈ componentsIn (discBd Q \ {v, pc}) :=
      ⟨x, hx, rfl⟩
    rw [hcomp] at this
    rcases this with h | h
    · exact Or.inl (h ▸ mem_connectedComponentIn hx)
    · exact Or.inr ((mem_singleton_iff.mp h) ▸ mem_connectedComponentIn hx)
  have hA₁s := subset_of_mem_componentsIn hA₁m
  have hA₂s := subset_of_mem_componentsIn hA₂m
  have hO : IsOArc (discBd Q) := hQ.isOArc_discBd
  have hfar : ∀ A ∈ componentsIn (discBd Q \ {v, pc}), Disjoint A (Jk ∪ Jl) → False := by
    intro A hA hdis
    have hAE : A ⊆ E := by
      intro x hx
      have := (subset_of_mem_componentsIn hA hx).1
      rw [hbd] at this
      rcases this with h | h
      · exact absurd h (Set.disjoint_left.mp hdis hx)
      · exact hBE h
    have hcl' : v ∈ closure A :=
      mem_closure_of_mem_componentsIn hO hvmem.2 hpmem.2 hcv hA
    exact hvE (closure_minimal hAE hE hcl')
  have hin : ∀ J : Set S, ∀ p, IsLineWithEnds J v p → v ≠ p → J ⊆ discBd Q → Jc ∩ J = {v} →
      (J \ {v} ⊆ A₁ ∨ J \ {v} ⊆ A₂) := by
    intro J p hJ hvp hJQ hcJ
    have hpJ : p ∈ J := by
      obtain ⟨f, -, hf⟩ := hJ
      exact hf ▸ (f 1).2
    have hsub : J \ {v} ⊆ discBd Q \ {v, pc} := by
      rintro x ⟨hx, hxv⟩
      refine ⟨hJQ hx, ?_⟩
      rintro (h | h)
      · exact hxv h
      · have hxpc : x = pc := h
        have : x ∈ Jc ∩ J := ⟨hxpc ▸ hpc, hx⟩
        rw [hcJ] at this
        exact hxv this
    obtain ⟨A, hA, hsA⟩ := exists_component_superset (IsLineWithEnds.isPreconnected_sdiff hJ)
      ⟨p, hpJ, fun h => hvp (mem_singleton_iff.mp h).symm⟩ hsub
    rw [hcomp] at hA
    rcases hA with rfl | hA
    · exact Or.inl hsA
    · exact Or.inr ((mem_singleton_iff.mp hA) ▸ hsA)
  have hkQ : Jk ⊆ discBd Q := fun x hx => hbd ▸ Or.inl (Or.inl hx)
  have hlQ : Jl ⊆ discBd Q := fun x hx => hbd ▸ Or.inl (Or.inr hx)
  have hvk : v ∈ Jk := by obtain ⟨f, hf, -⟩ := hk; exact hf ▸ (f 0).2
  have hvl : v ∈ Jl := by obtain ⟨f, hf, -⟩ := hl; exact hf ▸ (f 0).2
  have hsamecase : ∀ A' ∈ componentsIn (discBd Q \ {v, pc}), Disjoint A' (Jk \ {v}) →
      Disjoint A' (Jl \ {v}) → False := by
    intro A' hA' h₁ h₂
    refine hfar A' hA' (Set.disjoint_left.mpr ?_)
    rintro x hx (hxk | hxl)
    · have hxv : x ≠ v := fun h => (subset_of_mem_componentsIn hA' hx).2 (Or.inl h)
      exact Set.disjoint_left.mp h₁ hx ⟨hxk, hxv⟩
    · have hxv : x ≠ v := fun h => (subset_of_mem_componentsIn hA' hx).2 (Or.inl h)
      exact Set.disjoint_left.mp h₂ hx ⟨hxl, hxv⟩
  have hpair : (Jk \ {v} ⊆ A₁ ∧ Jl \ {v} ⊆ A₂) ∨ (Jk \ {v} ⊆ A₂ ∧ Jl \ {v} ⊆ A₁) := by
    rcases hin Jk pk hk hkv hkQ hck with h₁ | h₁ <;> rcases hin Jl pl hl hlv hlQ hcl with h₂ | h₂
    · exact absurd (hsamecase A₂ hA₂m (hdisj.symm.mono_right h₁) (hdisj.symm.mono_right h₂)) id
    · exact Or.inl ⟨h₁, h₂⟩
    · exact Or.inr ⟨h₁, h₂⟩
    · exact absurd (hsamecase A₁ hA₁m (hdisj.mono_right h₁) (hdisj.mono_right h₂)) id
  have hun' : A₂ ∪ A₁ = A₁ ∪ A₂ := union_comm _ _
  have hclk : Jc ∩ Jk = {v} := hck
  have hint' : Δ₂ ∩ Δ₁ = Jc := by rw [inter_comm, hint]
  have comm : ∀ {X Y Z : Set S}, Y ∪ X ∪ Z = X ∪ Y ∪ Z := fun {X Y Z} => by rw [union_comm Y X]
  rcases hpair with ⟨hkA, hlA⟩ | ⟨hkA, hlA⟩
  · obtain ⟨c₁, c₂, c₃⟩ := split_sector_aux hdisj hunion hA₁s hb₁ hb₂ hint hvc hpc hbd hkA hlA hcl hvk
    obtain ⟨c₄, c₅, c₆⟩ := split_sector_aux hdisj.symm (by rwa [hun']) hA₂s hb₂ hb₁ hint' hvc hpc
      (hbd.trans comm.symm) hlA hkA hck hvl
    obtain ⟨B₁, hB₁, h₁⟩ := c₁
    obtain ⟨B₂, hB₂, h₂⟩ := c₄
    refine ⟨Δ₁, Δ₂, hd₁, hd₂, hun, hint, ⟨B₁, hB₁, h₁⟩, ⟨B₂, hB₂, ?_⟩, c₂, c₅, c₃, c₆⟩
    rw [h₂, union_comm Jl Jc]
  · 
    obtain ⟨c₁, c₂, c₃⟩ := split_sector_aux hdisj.symm (by rwa [hun']) hA₂s hb₂ hb₁ hint' hvc hpc
      hbd hkA hlA hcl hvk
    obtain ⟨c₄, c₅, c₆⟩ := split_sector_aux hdisj hunion hA₁s hb₁ hb₂ hint hvc hpc
      (hbd.trans comm.symm) hlA hkA hck hvl
    obtain ⟨B₁, hB₁, h₁⟩ := c₁
    obtain ⟨B₂, hB₂, h₂⟩ := c₄
    refine ⟨Δ₂, Δ₁, hd₂, hd₁, by rw [union_comm, hun], hint', ⟨B₁, hB₁, h₁⟩,
      ⟨B₂, hB₂, ?_⟩, c₂, c₅, c₃, c₆⟩
    rw [h₂, union_comm Jl Jc]
end Lines
section Fan
variable {ι : Type} [DecidableEq ι]
structure FanInv (D : Set S) (J : ι → Set S) (v : S) (s : Finset ι) (next : ι → ι)
    (Q : ι → Set S) : Prop where
  next_mem : ∀ k ∈ s, next k ∈ s
  next_ne : ∀ k ∈ s, next k ≠ k
  next_inj : ∀ k ∈ s, ∀ l ∈ s, next k = next l → k = l
  disc : ∀ k ∈ s, IsClosedDisc (Q k)
  bd : ∀ k ∈ s, ∃ B ⊆ discBd D, discBd (Q k) = J k ∪ J (next k) ∪ B
  cover : ⋃ k ∈ s, Q k = D
  inter : ∀ k ∈ s, ∀ l ∈ s, k ≠ l → Q k ∩ Q l ⊆ ⋃ i ∈ s, J i
  edge : ∀ k ∈ s, Q k ∩ discBd D ⊆ discBd (Q k)
  off : ∀ k ∈ s, ∀ i ∈ s, i ≠ k → i ≠ next k → J i ∩ Q k ⊆ {v} ∪ discBd D
  reach : ∀ a ∈ s, ∀ b ∈ s, Relation.ReflTransGen (fun x y => y = next x) a b
variable [T2Space S] {D : Set S} {J : ι → Set S} {v : S} {p : ι → S}
theorem fanInv_pair (hD : IsClosedDisc D)
    (hline : ∀ i, IsLineWithEnds (J i) v (p i)) (hsub : ∀ i, J i ⊆ D)
    (hbd : ∀ i, J i ∩ discBd D = {p i}) (hJJ : ∀ i j, i ≠ j → J i ∩ J j = {v})
    (hne : ∀ i, v ≠ p i) {a b : ι} (hab : a ≠ b) :
    ∃ next Q, FanInv D J v {a, b} next Q := by
  have hF : IsLineWithEnds (J a ∪ J b) (p a) (p b) := IsLineWithEnds.union (hline a) (hline b) (hJJ a b hab)
  have hpp : p a ≠ p b := by
    intro h
    have hpa : p a ∈ J a := by
      have : p a ∈ J a ∩ discBd D := by rw [hbd]; simp
      exact this.1
    have hpb : p a ∈ J b := by
      have : p b ∈ J b ∩ discBd D := by rw [hbd]; simp
      exact h ▸ this.1
    have : p a ∈ J a ∩ J b := ⟨hpa, hpb⟩
    rw [hJJ a b hab] at this
    exact hne a this.symm
  have hcap : (J a ∪ J b) ∩ discBd D = {p a, p b} := by
    rw [union_inter_distrib_right, hbd, hbd]
    rfl
  obtain ⟨A₁, A₂, Δ₁, Δ₂, hneA, hcomp, hd₁, hd₂, hun, hint, hb₁, hb₂, -⟩ :=
    disc_iArc D (J a ∪ J b) (p a) (p b) hD (union_subset (hsub a) (hsub b)) hpp hF hcap
  have hA₁m : A₁ ∈ componentsIn (discBd D \ {p a, p b}) := by rw [hcomp]; simp
  have hA₂m : A₂ ∈ componentsIn (discBd D \ {p a, p b}) := by rw [hcomp]; simp
  have hA₁s := subset_of_mem_componentsIn hA₁m
  have hA₂s := subset_of_mem_componentsIn hA₂m
  have hunion : discBd D \ {p a, p b} ⊆ A₁ ∪ A₂ := by
    intro x hx
    have : connectedComponentIn (discBd D \ {p a, p b}) x ∈ componentsIn (discBd D \ {p a, p b}) :=
      ⟨x, hx, rfl⟩
    rw [hcomp] at this
    rcases this with h | h
    · exact Or.inl (h ▸ mem_connectedComponentIn hx)
    · exact Or.inr ((mem_singleton_iff.mp h) ▸ mem_connectedComponentIn hx)
  have hbaF : ∀ x ∈ discBd D, x ∈ J a ∪ J b ∨ x ∈ A₁ ∨ x ∈ A₂ := by
    intro x hx
    by_cases h : x ∈ ({p a, p b} : Set S)
    · left
      rw [← hcap] at h
      exact h.1
    · exact Or.inr (hunion ⟨hx, h⟩)
  have hA₁Δ : A₁ ⊆ Δ₁ := fun x hx => discBd_subset _ (hb₁ ▸ Or.inl hx)
  have hA₂Δ : A₂ ⊆ Δ₂ := fun x hx => discBd_subset _ (hb₂ ▸ Or.inl hx)
  let next : ι → ι := fun k => if k = a then b else a
  let Q : ι → Set S := fun k => if k = a then Δ₁ else Δ₂
  have hna : next a = b := by simp [next]
  have hnb : next b = a := by simp [next, hab.symm]
  have hQa : Q a = Δ₁ := by simp [Q]
  have hQb : Q b = Δ₂ := by simp [Q, hab.symm]
  have hmem : ∀ k ∈ ({a, b} : Finset ι), k = a ∨ k = b := by simp
  refine ⟨next, Q, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro k hk
    rcases hmem k hk with rfl | rfl
    · simp [hna]
    · simp [hnb]
  · intro k hk
    rcases hmem k hk with rfl | rfl
    · rw [hna]; exact hab.symm
    · rw [hnb]; exact hab
  · intro k hk l hl h
    rcases hmem k hk with rfl | rfl <;> rcases hmem l hl with rfl | rfl
    · rfl
    · rw [hna, hnb] at h; exact h.symm ▸ rfl
    · rw [hna, hnb] at h; exact h.symm ▸ rfl
    · rfl
  · intro k hk
    rcases hmem k hk with rfl | rfl
    · rwa [hQa]
    · rwa [hQb]
  · intro k hk
    rcases hmem k hk with rfl | rfl
    · exact ⟨A₁, fun x hx => (hA₁s hx).1, by rw [hna, hQa, hb₁, union_comm]⟩
    · refine ⟨A₂, fun x hx => (hA₂s hx).1, ?_⟩
      rw [hnb, hQb, hb₂]
      ext x
      simp only [mem_union]
      tauto
  · simp only [Finset.mem_insert, Finset.mem_singleton, iUnion_iUnion_eq_or_left, iUnion_iUnion_eq_left,
      hQa, hQb, hun]
  · intro k hk l hl h
    rcases hmem k hk with rfl | rfl <;> rcases hmem l hl with rfl | rfl
    · exact absurd rfl h
    · rw [hQa, hQb, hint]
      rintro x (hx | hx)
      · exact mem_iUnion₂.mpr ⟨k, by simp, hx⟩
      · exact mem_iUnion₂.mpr ⟨l, by simp, hx⟩
    · rw [hQa, hQb, inter_comm, hint]
      rintro x (hx | hx)
      · exact mem_iUnion₂.mpr ⟨l, by simp, hx⟩
      · exact mem_iUnion₂.mpr ⟨k, by simp, hx⟩
    · exact absurd rfl h
  · intro k hk
    rintro x ⟨hxQ, hxD⟩
    rcases hmem k hk with rfl | rfl
    · rw [hQa] at hxQ ⊢
      rw [hb₁]
      rcases hbaF x hxD with h | h | h
      · exact Or.inr h
      · exact Or.inl h
      · have : x ∈ Δ₁ ∩ Δ₂ := ⟨hxQ, hA₂Δ h⟩
        rw [hint] at this
        exact Or.inr this
    · rw [hQb] at hxQ ⊢
      rw [hb₂]
      rcases hbaF x hxD with h | h | h
      · exact Or.inr h
      · have : x ∈ Δ₁ ∩ Δ₂ := ⟨hA₁Δ h, hxQ⟩
        rw [hint] at this
        exact Or.inr this
      · exact Or.inl h
  · intro k hk i hi h₁ h₂
    rcases hmem k hk with rfl | rfl <;> rcases hmem i hi with rfl | rfl
    · exact absurd rfl h₁
    · exact absurd hna.symm h₂
    · exact absurd hnb.symm h₂
    · exact absurd rfl h₁
  · intro x hx y hy
    have hstep : Relation.ReflTransGen (fun x y => y = next x) a b :=
      Relation.ReflTransGen.single hna.symm
    have hstep' : Relation.ReflTransGen (fun x y => y = next x) b a :=
      Relation.ReflTransGen.single hnb.symm
    rcases hmem x hx with rfl | rfl <;> rcases hmem y hy with rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact hstep
    · exact hstep'
    · exact Relation.ReflTransGen.refl
theorem fanInv_insert (hD : IsClosedDisc D)
    (hline : ∀ i, IsLineWithEnds (J i) v (p i)) (hsub : ∀ i, J i ⊆ D)
    (hbd : ∀ i, J i ∩ discBd D = {p i}) (hJJ : ∀ i j, i ≠ j → J i ∩ J j = {v})
    (hne : ∀ i, v ≠ p i) (hvD : v ∉ discBd D) {s : Finset ι} {next : ι → ι} {Q : ι → Set S}
    (h : FanInv D J v s next Q) {c : ι} (hc : c ∉ s) :
    ∃ next' Q', FanInv D J v (insert c s) next' Q' := by
  have hEclosed : IsClosed (discBd D) := by
    obtain ⟨φ⟩ := hD.isOArc_discBd
    have : CompactSpace (discBd D) := φ.compactSpace
    exact (isCompact_iff_compactSpace.mpr this).isClosed
  have hpc : p c ∈ J c ∩ discBd D := by rw [hbd]; simp
  have hvc : v ∈ J c := by obtain ⟨f, hf, -⟩ := hline c; exact hf ▸ (f 0).2
  have hvJ : ∀ i, v ∈ J i := fun i => by obtain ⟨f, hf, -⟩ := hline i; exact hf ▸ (f 0).2
  have hcJ : ∀ i ∈ s, J c ∩ J i = {v} := fun i hi => hJJ c i fun h' => hc (h' ▸ hi)
  have hpcD : p c ∈ D := hsub c hpc.1
  rw [← h.cover] at hpcD
  obtain ⟨k, hk, hpck⟩ := mem_iUnion₂.mp hpcD
  have hTne : p c ∈ J c \ {v} := ⟨hpc.1, fun h' => hne c (mem_singleton_iff.mp h').symm⟩
  have hTconn := IsLineWithEnds.isPreconnected_sdiff (hline c)
  have hcQ' : J c \ {v} ⊆ Q k := by
    by_contra hnot
    obtain ⟨x, hx, hxk⟩ := not_subset.mp hnot
    have hBclosed : IsClosed (⋃ l ∈ s.erase k, Q l) :=
      (s.erase k).finite_toSet.isClosed_biUnion fun l hl =>
        (h.disc l (Finset.mem_of_mem_erase hl)).isClosed
    have hcover : J c \ {v} ⊆ Q k ∪ ⋃ l ∈ s.erase k, Q l := by
      intro y hy
      have hyD : y ∈ D := hsub c hy.1
      rw [← h.cover] at hyD
      obtain ⟨l, hl, hyl⟩ := mem_iUnion₂.mp hyD
      by_cases hlk : l = k
      · exact Or.inl (hlk ▸ hyl)
      · exact Or.inr (mem_iUnion₂.mpr ⟨l, Finset.mem_erase.mpr ⟨hlk, hl⟩, hyl⟩)
    have hxB : x ∈ ⋃ l ∈ s.erase k, Q l := (hcover hx).resolve_left hxk
    obtain ⟨y, hy, hyk, hyB⟩ := isPreconnected_closed_iff.mp hTconn _ _ (h.disc k hk).isClosed
      hBclosed hcover ⟨p c, hTne, hpck⟩ ⟨x, hx, hxB⟩
    obtain ⟨l, hl, hyl⟩ := mem_iUnion₂.mp hyB
    have hle := Finset.mem_erase.mp hl
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (h.inter k hk l hle.2 (Ne.symm hle.1) ⟨hyk, hyl⟩)
    have : y ∈ J c ∩ J i := ⟨hy.1, hyi⟩
    rw [hcJ i hi] at this
    exact hy.2 this
  have hcQ : J c ⊆ Q k := by
    intro x hx
    by_cases hxv : x = v
    · have := closure_minimal hcQ' (h.disc k hk).isClosed
        (IsLineWithEnds.mem_closure_sdiff (hline c))
      exact hxv ▸ this
    · exact hcQ' ⟨hx, hxv⟩
  have hl := h.next_mem k hk
  obtain ⟨B, hBD, hbdQ⟩ := h.bd k hk
  have hkbd : J k ⊆ discBd (Q k) := fun x hx => hbdQ ▸ Or.inl (Or.inl hx)
  have hcbd : J c ∩ discBd (Q k) = {v, p c} := by
    ext x
    constructor
    · rintro ⟨hx, hxQ⟩
      rw [hbdQ] at hxQ
      rcases hxQ with (h₁ | h₁) | h₁
      · have : x ∈ J c ∩ J k := ⟨hx, h₁⟩
        rw [hcJ k hk] at this
        exact Or.inl this
      · have : x ∈ J c ∩ J (next k) := ⟨hx, h₁⟩
        rw [hcJ _ hl] at this
        exact Or.inl this
      · have : x ∈ J c ∩ discBd D := ⟨hx, hBD h₁⟩
        rw [hbd] at this
        exact Or.inr this
    · rintro (rfl | rfl)
      · exact ⟨hvc, hkbd (hvJ k)⟩
      · exact ⟨hpc.1, h.edge k hk ⟨hpck, hpc.2⟩⟩
  obtain ⟨Δ₁, Δ₂, hd₁, hd₂, hun, hint, ⟨B₁, hB₁, hb₁⟩, ⟨B₂, hB₂, hb₂⟩, he₁, he₂, hoff₁, hoff₂⟩ :=
    split_sector (h.disc k hk) (hline k) (hline (next k)) (hline c) (hne k) (hne _) (hne c) hbdQ
      hBD hEclosed hvD hcQ hcbd (hcJ k hk) (hcJ _ hl)
  have hΔ₁ : Δ₁ ⊆ Q k := hun ▸ subset_union_left
  have hΔ₂ : Δ₂ ⊆ Q k := hun ▸ subset_union_right
  set l := next k with hldef
  have hcs : ∀ x ∈ s, x ≠ c := fun x hx hxc => hc (hxc ▸ hx)
  let next' : ι → ι := fun x => if x = c then l else if x = k then c else next x
  let Q' : ι → Set S := fun x => if x = c then Δ₂ else if x = k then Δ₁ else Q x
  have nc : next' c = l := by simp [next']
  have nk : next' k = c := by simp [next', hcs k hk]
  have nx : ∀ x ∈ s, x ≠ k → next' x = next x := fun x hx hxk => by simp [next', hcs x hx, hxk]
  have Qc : Q' c = Δ₂ := by simp [Q']
  have Qk : Q' k = Δ₁ := by simp [Q', hcs k hk]
  have Qx : ∀ x ∈ s, x ≠ k → Q' x = Q x := fun x hx hxk => by simp [Q', hcs x hx, hxk]
  have hmem : ∀ x ∈ insert c s, x = c ∨ x = k ∨ (x ∈ s ∧ x ≠ k) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Or.inl rfl
    · by_cases hxk : x = k
      · exact Or.inr (Or.inl hxk)
      · exact Or.inr (Or.inr ⟨hx, hxk⟩)
  have hkin : k ∈ insert c s := Finset.mem_insert_of_mem hk
  have hlin : l ∈ insert c s := Finset.mem_insert_of_mem hl
  have hcin : c ∈ insert c s := Finset.mem_insert_self c s
  have hnextne : ∀ x ∈ s, x ≠ k → next x ≠ l := fun x hx hxk he => hxk (h.next_inj x hx k hk he)
  have hQsub : ∀ x ∈ s, x ≠ k → Q' x ⊆ Q x := fun x hx hxk => (Qx x hx hxk).subset
  have hbig : (⋃ i ∈ s, J i) ⊆ ⋃ i ∈ insert c s, J i := by
    refine iUnion₂_subset fun i hi => ?_
    exact subset_biUnion_of_mem (u := J) (show i ∈ (↑(insert c s) : Set ι) by simp [hi])
  have hJcbig : J c ⊆ ⋃ i ∈ insert c s, J i :=
    subset_biUnion_of_mem (u := J) (show c ∈ (↑(insert c s) : Set ι) by simp)
  refine ⟨next', Q', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x hx
    rcases hmem x hx with rfl | rfl | ⟨hxs, hxk⟩
    · rwa [nc]
    · rwa [nk]
    · rw [nx x hxs hxk]; exact Finset.mem_insert_of_mem (h.next_mem x hxs)
  · intro x hx
    rcases hmem x hx with rfl | rfl | ⟨hxs, hxk⟩
    · rw [nc]; exact hcs l hl
    · rw [nk]; exact (hcs x hk).symm
    · rw [nx x hxs hxk]; exact h.next_ne x hxs
  · intro x hx y hy he
    rcases hmem x hx with rfl | rfl | ⟨hxs, hxk⟩ <;> rcases hmem y hy with rfl | rfl | ⟨hys, hyk⟩
    · rfl
    · rw [nc, nk] at he; exact absurd he (hcs l hl)
    · rw [nc, nx y hys hyk] at he; exact absurd he.symm (hnextne y hys hyk)
    · rw [nc, nk] at he; exact absurd he.symm (hcs l hl)
    · rfl
    · rw [nk, nx y hys hyk] at he
      exact absurd (he ▸ h.next_mem y hys) hc
    · rw [nc, nx x hxs hxk] at he; exact absurd he (hnextne x hxs hxk)
    · rw [nk, nx x hxs hxk] at he
      exact absurd (he.symm ▸ h.next_mem x hxs) hc
    · rw [nx x hxs hxk, nx y hys hyk] at he
      exact h.next_inj x hxs y hys he
  · intro x hx
    rcases hmem x hx with rfl | rfl | ⟨hxs, hxk⟩
    · rwa [Qc]
    · rwa [Qk]
    · rw [Qx x hxs hxk]; exact h.disc x hxs
  · intro x hx
    rcases hmem x hx with rfl | rfl | ⟨hxs, hxk⟩
    · exact ⟨B₂, hB₂.trans hBD, by rw [Qc, nc, hb₂]⟩
    · exact ⟨B₁, hB₁.trans hBD, by rw [Qk, nk, hb₁]⟩
    · rw [Qx x hxs hxk, nx x hxs hxk]; exact h.bd x hxs
  · ext y
    constructor
    · intro hy
      obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp hy
      rw [← h.cover]
      rcases hmem x hx with rfl | rfl | ⟨hxs, hxk⟩
      · rw [Qc] at hyx; exact mem_iUnion₂.mpr ⟨k, hk, hΔ₂ hyx⟩
      · rw [Qk] at hyx; exact mem_iUnion₂.mpr ⟨x, hk, hΔ₁ hyx⟩
      · exact mem_iUnion₂.mpr ⟨x, hxs, hQsub x hxs hxk hyx⟩
    · intro hy
      rw [← h.cover] at hy
      obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.mp hy
      by_cases hxk : x = k
      · subst hxk
        rw [← hun] at hyx
        rcases hyx with hyx | hyx
        · exact mem_iUnion₂.mpr ⟨x, hkin, by rwa [Qk]⟩
        · exact mem_iUnion₂.mpr ⟨c, hcin, by rwa [Qc]⟩
      · exact mem_iUnion₂.mpr ⟨x, Finset.mem_insert_of_mem hx, by rwa [Qx x hx hxk]⟩
  · intro x hx y hy hxy
    rcases hmem x hx with rfl | rfl | ⟨hxs, hxk⟩ <;> rcases hmem y hy with rfl | rfl | ⟨hys, hyk⟩
    · exact absurd rfl hxy
    · rw [Qc, Qk, inter_comm, hint]; exact hJcbig
    · rw [Qc, Qx y hys hyk]
      exact (inter_subset_inter_left _ hΔ₂).trans ((h.inter k hk y hys (Ne.symm hyk)).trans hbig)
    · rw [Qc, Qk, hint]; exact hJcbig
    · exact absurd rfl hxy
    · rw [Qk, Qx y hys hyk]
      exact (inter_subset_inter_left _ hΔ₁).trans ((h.inter x hk y hys (Ne.symm hyk)).trans hbig)
    · rw [Qc, Qx x hxs hxk]
      exact (inter_subset_inter_right _ hΔ₂).trans ((h.inter x hxs k hk hxk).trans hbig)
    · rw [Qk, Qx x hxs hxk]
      exact (inter_subset_inter_right _ hΔ₁).trans ((h.inter x hxs y hk hxk).trans hbig)
    · rw [Qx x hxs hxk, Qx y hys hyk]
      exact (h.inter x hxs y hys hxy).trans hbig
  · intro x hx
    rcases hmem x hx with rfl | rfl | ⟨hxs, hxk⟩
    · rw [Qc]
      rintro y ⟨hy, hyD⟩
      exact he₂ ⟨hy, h.edge k hk ⟨hΔ₂ hy, hyD⟩⟩
    · rw [Qk]
      rintro y ⟨hy, hyD⟩
      exact he₁ ⟨hy, h.edge x hk ⟨hΔ₁ hy, hyD⟩⟩
    · rw [Qx x hxs hxk]; exact h.edge x hxs
  · intro x hx i hi h₁ h₂
    rcases hmem x hx with rfl | rfl | ⟨hxs, hxk⟩
    · rw [nc] at h₂
      rw [Qc]
      have his : i ∈ s := (Finset.mem_insert.mp hi).resolve_left h₁
      by_cases hik : i = k
      · subst hik
        exact hoff₂.trans subset_union_left
      · exact (inter_subset_inter_right _ hΔ₂).trans (h.off k hk i his hik h₂)
    · rw [nk] at h₂
      rw [Qk]
      have his : i ∈ s := (Finset.mem_insert.mp hi).resolve_left h₂
      by_cases hil : i = l
      · subst hil
        exact hoff₁.trans subset_union_left
      · exact (inter_subset_inter_right _ hΔ₁).trans (h.off x hk i his h₁ hil)
    · rw [nx x hxs hxk] at h₂
      rw [Qx x hxs hxk]
      rcases Finset.mem_insert.mp hi with rfl | his
      · rintro y ⟨hyc, hyx⟩
        obtain ⟨m, hm, hym⟩ := mem_iUnion₂.mp (h.inter x hxs k hk hxk ⟨hyx, hcQ hyc⟩)
        have : y ∈ J i ∩ J m := ⟨hyc, hym⟩
        rw [hcJ m hm] at this
        exact Or.inl this
      · exact h.off x hxs i his h₁ h₂
  · have hold : ∀ a ∈ s, ∀ y, Relation.ReflTransGen (fun x y => y = next x) a y →
        y ∈ s ∧ Relation.ReflTransGen (fun x y => y = next' x) a y := by
      intro a ha y hy
      induction hy with
      | refl => exact ⟨ha, Relation.ReflTransGen.refl⟩
      | @tail x y _ hstep ih =>
        obtain ⟨hx, hr⟩ := ih
        subst hstep
        refine ⟨h.next_mem x hx, ?_⟩
        by_cases hxk : x = k
        · subst hxk
          exact (hr.tail nk.symm).tail nc.symm
        · exact hr.tail (nx x hx hxk).symm
    have hold' : ∀ a ∈ s, ∀ b ∈ s, Relation.ReflTransGen (fun x y => y = next' x) a b :=
      fun a ha b hb => (hold a ha b (h.reach a ha b hb)).2
    intro a ha b hb
    rcases Finset.mem_insert.mp ha with rfl | has <;> rcases Finset.mem_insert.mp hb with rfl | hbs
    · exact Relation.ReflTransGen.refl
    · have hstep : Relation.ReflTransGen (fun x y => y = next' x) a l :=
        Relation.ReflTransGen.single nc.symm
      exact hstep.trans (hold' l hl b hbs)
    · exact (hold' a has k hk).tail nk.symm
    · exact hold' a has b hbs
theorem exists_fanInv (hD : IsClosedDisc D)
    (hline : ∀ i, IsLineWithEnds (J i) v (p i)) (hsub : ∀ i, J i ⊆ D)
    (hbd : ∀ i, J i ∩ discBd D = {p i}) (hJJ : ∀ i j, i ≠ j → J i ∩ J j = {v})
    (hne : ∀ i, v ≠ p i) (hvD : v ∉ discBd D) (s : Finset ι) (hs : 2 ≤ s.card) :
    ∃ next Q, FanInv D J v s next Q := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert c t hc ih =>
    rw [Finset.card_insert_of_notMem hc] at hs
    by_cases ht : 2 ≤ t.card
    · obtain ⟨next, Q, h⟩ := ih ht
      exact fanInv_insert hD hline hsub hbd hJJ hne hvD h hc
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (show t.card = 1 by omega)
      exact fanInv_pair hD hline hsub hbd hJJ hne (fun h' => hc (by simp [h']))
omit [T2Space S] in
theorem exists_sector_sets {s : Finset ι} {next : ι → ι}
    {Q : ι → Set S} (h : FanInv D J v s next Q) {G : Set S} (hG : IsOpen G) (hvG : v ∈ G)
    (hvJ : ∀ i, v ∈ J i) {X : Set S} (hX : IsClosed X) (hvX : v ∉ X) :
    ∃ (P : ι → Set S) (W : Set S), IsOpen W ∧ v ∈ W ∧ W ⊆ G ∧
      (∀ k ∈ s, IsPreconnected (P k) ∧ P k ⊆ Q k ∧ Disjoint (P k) (discBd (Q k)) ∧
        Disjoint (P k) X ∧ (W ∩ Q k) \ discBd (Q k) ⊆ P k ∧
        W ∩ discBd (Q k) ⊆ closure (P k)) := by
  classical
  have hvbd : ∀ k ∈ s, v ∈ discBd (Q k) := by
    intro k hk
    obtain ⟨B, -, hb⟩ := h.bd k hk
    exact hb ▸ Or.inl (Or.inl (hvJ k))
  have hex : ∀ k : ι, ∃ A W : Set S, k ∈ s → IsOpen W ∧ v ∈ W ∧ IsPreconnected A ∧ A ⊆ Q k ∧
      Disjoint A (discBd (Q k)) ∧ Disjoint A X ∧ (W ∩ Q k) \ discBd (Q k) ⊆ A ∧
      W ∩ discBd (Q k) ⊆ closure A := by
    intro k
    by_cases hk : k ∈ s
    · obtain ⟨A, W, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ :=
        exists_half_nbhd (h.disc k hk) hX (hvbd k hk) hvX
      exact ⟨A, W, fun _ => ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩⟩
    · exact ⟨∅, ∅, fun h' => absurd h' hk⟩
  choose P W₀ hPW using hex
  refine ⟨P, G ∩ ⋂ k ∈ s, W₀ k, ?_, ?_, inter_subset_left, ?_⟩
  · exact hG.inter (s.finite_toSet.isOpen_biInter fun k hk => (hPW k hk).1)
  · exact ⟨hvG, mem_iInter₂.mpr fun k hk => (hPW k hk).2.1⟩
  · intro k hk
    obtain ⟨-, -, a₃, a₄, a₅, a₆, a₇, a₈⟩ := hPW k hk
    have hsubW : G ∩ ⋂ k ∈ s, W₀ k ⊆ W₀ k := fun x hx => mem_iInter₂.mp hx.2 k hk
    exact ⟨a₃, a₄, a₅, a₆, fun x hx => a₇ ⟨⟨hsubW hx.1.1, hx.1.2⟩, hx.2⟩,
      fun x hx => a₈ ⟨hsubW hx.1, hx.2⟩⟩
omit [T2Space S] in
theorem sector_sets_props {s : Finset ι} {next : ι → ι} {Q : ι → Set S}
    (h : FanInv D J v s next Q) {P : ι → Set S} {W : Set S} (hW : IsOpen W)
    (hWD : W ⊆ D) (hWbd : Disjoint W (discBd D))
    (hclosed : ∀ k ∈ s, IsClosed (Q k))
    (hP : ∀ k ∈ s, (W ∩ Q k) \ discBd (Q k) ⊆ P k ∧ W ∩ discBd (Q k) ⊆ closure (P k)) :
    (W \ ⋃ i ∈ s, J i ⊆ ⋃ k ∈ s, P k) ∧
    ∀ k ∈ s, ∀ q ∈ W ∩ J (next k), q ≠ v → ∃ O, IsOpen O ∧ q ∈ O ∧
      O \ (⋃ i ∈ s, J i) ⊆ P k ∪ P (next k) ∧ q ∈ closure (P k) ∧ q ∈ closure (P (next k)) := by
  classical
  have hin : ∀ m ∈ s, ∀ x ∈ W, x ∈ Q m → x ∉ (⋃ i ∈ s, J i) → x ∈ P m := by
    intro m hm x hxW hxm hxJ
    refine (hP m hm).1 ⟨⟨hxW, hxm⟩, ?_⟩
    obtain ⟨B, hBD, hb⟩ := h.bd m hm
    rw [hb]
    rintro ((hx | hx) | hx)
    · exact hxJ (mem_iUnion₂.mpr ⟨m, hm, hx⟩)
    · exact hxJ (mem_iUnion₂.mpr ⟨_, h.next_mem m hm, hx⟩)
    · exact Set.disjoint_left.mp hWbd hxW (hBD hx)
  constructor
  · rintro x ⟨hxW, hxJ⟩
    have hxD := hWD hxW
    rw [← h.cover] at hxD
    obtain ⟨m, hm, hxm⟩ := mem_iUnion₂.mp hxD
    exact mem_iUnion₂.mpr ⟨m, hm, hin m hm x hxW hxm hxJ⟩
  · rintro k hk q ⟨hqW, hqJ⟩ hqv
    have hl := h.next_mem k hk
    obtain ⟨B₁, -, hb₁⟩ := h.bd k hk
    obtain ⟨B₂, -, hb₂⟩ := h.bd _ hl
    have hq₁ : q ∈ discBd (Q k) := hb₁ ▸ Or.inl (Or.inr hqJ)
    have hq₂ : q ∈ discBd (Q (next k)) := hb₂ ▸ Or.inl (Or.inl hqJ)
    have hclosedU : IsClosed (⋃ m ∈ (s.erase k).erase (next k), Q m) :=
      ((s.erase k).erase (next k)).finite_toSet.isClosed_biUnion fun m hm =>
        hclosed m (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
    have hqU : q ∉ ⋃ m ∈ (s.erase k).erase (next k), Q m := by
      intro hq
      obtain ⟨m, hm, hqm⟩ := mem_iUnion₂.mp hq
      have hm₁ := Finset.mem_erase.mp hm
      have hm₂ := Finset.mem_erase.mp hm₁.2
      have hne : next k ≠ next m := fun he => hm₂.1 (h.next_inj k hk m hm₂.2 he).symm
      rcases h.off m hm₂.2 (next k) hl (Ne.symm hm₁.1) hne ⟨hqJ, hqm⟩ with hx | hx
      · exact hqv hx
      · exact Set.disjoint_left.mp hWbd hqW hx
    refine ⟨W \ ⋃ m ∈ (s.erase k).erase (next k), Q m, hW.sdiff hclosedU, ⟨hqW, hqU⟩, ?_,
      (hP k hk).2 ⟨hqW, hq₁⟩, (hP _ hl).2 ⟨hqW, hq₂⟩⟩
    rintro x ⟨⟨hxW, hxU⟩, hxJ⟩
    have hxD := hWD hxW
    rw [← h.cover] at hxD
    obtain ⟨m, hm, hxm⟩ := mem_iUnion₂.mp hxD
    by_cases hmk : m = k
    · exact Or.inl (hmk ▸ hin m hm x hxW hxm hxJ)
    · by_cases hml : m = next k
      · exact Or.inr (hml ▸ hin m hm x hxW hxm hxJ)
      · exact absurd (mem_iUnion₂.mpr ⟨m, Finset.mem_erase.mpr ⟨hml,
          Finset.mem_erase.mpr ⟨hmk, hm⟩⟩, hxm⟩) hxU
end Fan
end GraphMinor.GM11
end
section
namespace GraphMinor.GM20
open Set Topology GraphMinor.Surface
variable {S : Type} [TopologicalSpace S]
theorem line_facts [T2Space S] {L : Set S} {a b : S} (h : IsLineWithEnds L a b) :
    a ≠ b ∧ IsPathConnected (L \ {a, b}) ∧ closure (L \ {a, b}) = L ∧ lineEnds L = {a, b} := by
  have hab : a ≠ b := by
    obtain ⟨f, rfl, rfl⟩ := h
    intro he
    have := f.injective (Subtype.ext he)
    exact zero_ne_one this
  have hL₀ : IsCompact L := by
    obtain ⟨f, -, -⟩ := h
    exact isCompact_iff_compactSpace.mpr f.compactSpace
  obtain ⟨f, ha, hb⟩ := id h
  let g : ℝ → S := fun x ↦ (f (projIcc 0 1 zero_le_one x)).1
  have hg : Continuous g :=
    continuous_subtype_val.comp (f.continuous.comp continuous_projIcc)
  have hgx : ∀ x (hx : x ∈ Icc (0 : ℝ) 1), g x = (f ⟨x, hx⟩).1 := fun x hx ↦ by
    simp only [g]
    rw [projIcc_of_mem zero_le_one hx]
  have hset : L \ {a, b} = g '' Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨hx, hxn⟩
      let t := f.symm ⟨x, hx⟩
      have hft : (f t).1 = x := by simp [t]
      have ht₀ : t.1 ≠ 0 := fun h₀ ↦ hxn (Or.inl (by
        rw [← hft, ← ha]
        congr 2
        exact Subtype.ext h₀))
      have ht₁ : t.1 ≠ 1 := fun h₁ ↦ hxn (Or.inr (by
        rw [← hft, ← hb]
        congr 2
        exact Subtype.ext h₁))
      refine ⟨t.1, ⟨lt_of_le_of_ne t.2.1 ht₀.symm, lt_of_le_of_ne t.2.2 ht₁⟩, ?_⟩
      rw [hgx _ t.2]
      exact hft
    · rintro ⟨x, hx, rfl⟩
      have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
      rw [hgx _ hx']
      refine ⟨(f _).2, ?_⟩
      rintro (h₁ | h₁)
      · rw [← ha] at h₁
        have := f.injective (Subtype.ext h₁)
        have h₂ := congrArg Subtype.val this
        simp only [unitInterval.coe_ne_zero, Icc.coe_zero] at h₂
        linarith [hx.1]
      · have h₁' : (f ⟨x, hx'⟩).1 = b := h₁
        rw [← hb] at h₁'
        have := f.injective (Subtype.ext h₁')
        have h₂ := congrArg Subtype.val this
        simp only [Icc.coe_one] at h₂
        linarith [hx.2]
  have himg : L = g '' Icc 0 1 := by
    ext x
    constructor
    · intro hx
      let t := f.symm ⟨x, hx⟩
      refine ⟨t.1, t.2, ?_⟩
      rw [hgx _ t.2]
      simp [t]
    · rintro ⟨x, hx, rfl⟩
      rw [hgx _ hx]
      exact (f _).2
  refine ⟨hab, ?_, ?_, ?_⟩
  · rw [hset]
    exact ((convex_Ioo 0 1).isPathConnected ⟨1 / 2, by norm_num, by norm_num⟩).image hg
  · apply subset_antisymm
    · exact closure_minimal diff_subset hL₀.isClosed
    · rw [hset]
      conv_lhs => rw [himg]
      rw [← closure_Ioo (zero_ne_one' ℝ)]
      exact image_closure_subset_closure_image hg
  · ext u
    constructor
    · rintro ⟨v, g', h₀, -⟩
      let φ : unitInterval ≃ₜ unitInterval := g'.trans f.symm
      have hφ : Continuous fun s ↦ (φ s).1 := continuous_subtype_val.comp φ.continuous
      have hinj : Function.Injective fun s ↦ (φ s).1 := fun s s' h ↦ φ.injective (Subtype.ext h)
      have hu : u = (f (φ 0)).1 := by simp [φ, h₀]
      rcases Continuous.strictMono_of_inj hφ hinj with hm | hm
      · have h₁ : φ 0 = 0 := by
          apply Subtype.ext
          apply le_antisymm _ (φ 0).2.1
          have h₂ := hm.monotone (show (0 : unitInterval) ≤ φ.symm 0 from (φ.symm 0).2.1)
          simpa using h₂
        left
        rw [hu, h₁, ha]
      · have h₁ : φ 0 = 1 := by
          apply Subtype.ext
          apply le_antisymm (φ 0).2.2
          have h₂ := hm.antitone (show (0 : unitInterval) ≤ φ.symm 1 from (φ.symm 1).2.1)
          simpa using h₂
        exact Or.inr (by rw [mem_singleton_iff, hu, h₁, hb])
    · rintro (rfl | rfl)
      · exact ⟨b, h⟩
      · exact ⟨a, GM11.IsLineWithEnds.symm h⟩
theorem exists_chord [T2Space S] {D : Set S} (hD : IsClosedDisc D) {a b : S} (ha : a ∈ discBd D)
    (hb : b ∈ discBd D) (hab : a ≠ b) :
    ∃ L, IsLineWithEnds L a b ∧ L ⊆ D ∧ L \ {a, b} ⊆ D \ discBd D := by
  obtain ⟨φ⟩ := hD
  have hbd := image_bd_homeomorph φ
  rw [bd_closedUnitDisc] at hbd
  obtain ⟨a', ha', rfl⟩ := ha
  obtain ⟨b', hb', rfl⟩ := hb
  rw [← hbd] at ha' hb'
  obtain ⟨p, hp, rfl⟩ := ha'
  obtain ⟨q, hq, rfl⟩ := hb'
  have hpq : p.1 ≠ q.1 := fun h ↦ hab (by rw [Subtype.ext h])
  have hconv : Convex ℝ ClosedUnitDisc := convex_closedBall 0 1
  let sg : unitInterval → ClosedUnitDisc := fun t ↦
    ⟨(1 - t.1) • p.1 + t.1 • q.1, hconv p.2 q.2 (by linarith [t.2.2]) t.2.1 (by ring)⟩
  have hsc : Continuous sg := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  let c : C(unitInterval, S) := ⟨fun t ↦ (φ (sg t)).1, continuous_subtype_val.comp
    (φ.continuous.comp hsc)⟩
  have hsi : Function.Injective sg := by
    intro s t h
    have h₁ := congrArg Subtype.val h
    simp only [sg] at h₁
    have h₂ : (s.1 - t.1) • (q.1 - p.1) = 0 := by
      have h₃ : (s.1 - t.1) • (q.1 - p.1) =
          ((1 - s.1) • p.1 + s.1 • q.1) - ((1 - t.1) • p.1 + t.1 • q.1) := by
        simp only [smul_sub, sub_smul, one_smul]
        abel
      rw [h₃, h₁, sub_self]
    rcases smul_eq_zero.mp h₂ with h₃ | h₃
    · exact Subtype.ext (by linarith)
    · exact absurd (sub_eq_zero.mp h₃).symm hpq
  have hci : Function.Injective c := fun s t h ↦
    hsi (φ.injective (Subtype.ext h))
  have hL := GM11.isLineWithEnds_range c hci
  have h0 : c 0 = (φ p).1 := by
    change (φ (sg 0)).1 = _
    congr 2
    exact Subtype.ext (by simp [sg])
  have h1 : c 1 = (φ q).1 := by
    change (φ (sg 1)).1 = _
    congr 2
    exact Subtype.ext (by simp [sg])
  rw [h0, h1] at hL
  refine ⟨_, hL, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact (φ (sg t)).2
  · rintro _ ⟨⟨t, rfl⟩, hne⟩
    refine ⟨(φ (sg t)).2, ?_⟩
    rintro ⟨y, hy, hyeq⟩
    rw [← hbd] at hy
    obtain ⟨r, hr, rfl⟩ := hy
    have h₂ : r = sg t := φ.injective (Subtype.ext hyeq)
    have ht₀ : t ≠ 0 := by
      rintro rfl
      exact hne (Or.inl h0)
    have ht₁ : t ≠ 1 := by
      rintro rfl
      exact hne (Or.inr h1)
    have ht₀' : 0 < t.1 := lt_of_le_of_ne t.2.1 (fun h ↦ ht₀ (Subtype.ext h.symm))
    have ht₁' : t.1 < 1 := lt_of_le_of_ne t.2.2 (fun h ↦ ht₁ (Subtype.ext h))
    have hs := (strictConvex_closedBall ℝ (0 : EuclideanPlane) 1) p.2 q.2 hpq
      (show 0 < 1 - t.1 by linarith) ht₀' (by ring)
    rw [interior_closedBall _ one_ne_zero] at hs
    have hr' : ‖r.1‖ = 1 := mem_sphere_zero_iff_norm.mp hr
    rw [h₂] at hr'
    have : ‖(sg t).1‖ < 1 := mem_ball_zero_iff.mp hs
    linarith
end GraphMinor.GM20
end
section
namespace GraphMinor.GM20
open Set Topology GraphMinor.Surface
variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T] (ψ : S ≃ₜ T)
theorem image_tilde (c : Set S) : tilde (ψ '' c) = ψ '' tilde c := by
  unfold tilde
  rw [← ψ.image_closure, image_diff ψ.injective]
theorem image_arcComponentsIn (F : Set S) :
    arcComponentsIn (ψ '' F) = (fun c ↦ ψ '' c) '' arcComponentsIn F := by
  have key : ∀ {S T : Type} [TopologicalSpace S] [TopologicalSpace T] (ψ : S ≃ₜ T) (F : Set S)
      (c : Set S), c ∈ arcComponentsIn F → ψ '' c ∈ arcComponentsIn (ψ '' F) := by
    intro S T _ _ ψ F c ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨h₁.image _, image_mono h₂, h₃.image ψ.continuous, fun D hD hpath hsub ↦ ?_⟩
    have hF : ψ.symm '' D ⊆ F := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, rfl⟩ := hD hx
      simpa using hy
    have hc : c ⊆ ψ.symm '' D := fun x hx ↦ ⟨ψ x, hsub ⟨x, hx, rfl⟩, by simp⟩
    have := h₄ _ hF (hpath.image ψ.symm.continuous) hc
    rw [← this, ← image_comp]
    simp
  ext c
  constructor
  · intro hc
    refine ⟨ψ.symm '' c, ?_, ?_⟩
    · have := key ψ.symm (ψ '' F) c hc
      rwa [← image_comp, show (ψ.symm ∘ ψ : S → S) = id from funext (by simp), image_id] at this
    · change ψ '' (ψ.symm '' c) = c
      rw [← image_comp]
      simp
  · rintro ⟨c', hc', rfl⟩
    exact key ψ F c' hc'
theorem image_isClosedDisc {Δ : Set S} (h : IsClosedDisc Δ) : IsClosedDisc (ψ '' Δ) := by
  obtain ⟨φ⟩ := h
  exact ⟨φ.trans (ψ.image Δ)⟩
theorem image_isOArc {F : Set S} (h : IsOArc F) : IsOArc (ψ '' F) := by
  obtain ⟨φ⟩ := h
  exact ⟨φ.trans (ψ.image F)⟩
theorem image_isLine {F : Set S} (h : IsLine F) : IsLine (ψ '' F) := by
  obtain ⟨φ⟩ := h
  exact ⟨φ.trans (ψ.image F)⟩
theorem image_discBd (Δ : Set S) : discBd (ψ '' Δ) = ψ '' discBd Δ := by
  unfold discBd
  rw [← image_bd_homeomorph (ψ.image Δ), ← image_comp, ← image_comp]
  rfl
theorem image_lineEnds_subset (F : Set S) : ψ '' lineEnds F ⊆ lineEnds (ψ '' F) := by
  rintro _ ⟨u, ⟨v, φ, h₀, h₁⟩, rfl⟩
  exact ⟨ψ v, φ.trans (ψ.image F), by rw [← h₀]; rfl, by rw [← h₁]; rfl⟩
theorem image_lineEnds (F : Set S) : lineEnds (ψ '' F) = ψ '' lineEnds F := by
  refine Subset.antisymm ?_ (image_lineEnds_subset ψ F)
  have h := image_lineEnds_subset ψ.symm (ψ '' F)
  rw [← image_comp, show (ψ.symm ∘ ψ : S → S) = id from funext (by simp), image_id] at h
  intro x hx
  exact ⟨ψ.symm x, h ⟨x, hx, rfl⟩, by simp⟩
end GraphMinor.GM20
end
section
namespace GraphMinor.Surface
open Set Topology Metric OnePoint

variable {S : Type} [TopologicalSpace S]
theorem isOpen_image_of_manifold {M : Set ℂ} {ρ : ℂ → S} (hM : IsOpen M) (hc : ContinuousOn ρ M)
    (hi : InjOn ρ M) (hman : ∀ z ∈ M, IsManifoldPoint (ρ z)) : IsOpen (ρ '' M) := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨U, O, j, k, hU, -, hxU, hj, -, -, -, hl, -⟩ := (hman z hz).exists_chart
  have hM' : IsOpen (M ∩ ρ ⁻¹' U) := hc.isOpen_inter_preimage hM hU
  have hG : ContinuousOn (j ∘ ρ) (M ∩ ρ ⁻¹' U) :=
    hj.comp (hc.mono inter_subset_left) fun w hw => hw.2
  have hGi : InjOn (j ∘ ρ) (M ∩ ρ ⁻¹' U) := fun w hw w' hw' he =>
    hi hw.1 hw'.1 (hl.injOn hw.2 hw'.2 he)
  have hopen := isOpen_image_of_injOn hM' hG hGi
  refine ⟨U ∩ j ⁻¹' ((j ∘ ρ) '' (M ∩ ρ ⁻¹' U)), ?_, hj.isOpen_inter_preimage hU hopen,
    hxU, ⟨z, ⟨hz, hxU⟩, rfl⟩⟩
  rintro y ⟨hyU, w, hw, he⟩
  exact ⟨w, hw.1, hl.injOn hw.2 hyU he⟩
theorem IsChart.isOpen_image_ball {D : Set S} {h : S → ℂ} {g : ℂ → S} (c : IsChart D h g)
    (hman : ∀ x : S, IsManifoldPoint x) : IsOpen (g '' ball 0 1) :=
  isOpen_image_of_manifold isOpen_ball (c.gc.mono ball_subset_closedBall)
    (c.injOn.mono ball_subset_closedBall) fun _ _ => hman _
theorem IsChart.union_ball {D : Set S} {h : S → ℂ} {g : ℂ → S} (c : IsChart D h g) :
    g '' ball 0 1 ∪ discBd D = D ∧ Disjoint (g '' ball 0 1) (discBd D) := by
  constructor
  · rw [← c.g_sphere, ← image_union, ball_union_sphere, c.g_closedBall]
  · rw [← c.g_sphere, Set.disjoint_iff_inter_eq_empty,
      ← c.g_inter ball_subset_closedBall sphere_subset_closedBall]
    have : ball (0 : ℂ) 1 ∩ sphere 0 1 = ∅ := by
      ext z
      simp only [mem_inter_iff, mem_ball_zero_iff, mem_sphere_zero_iff_norm, mem_empty_iff_false,
        iff_false, not_and]
      exact fun h1 h2 => h1.ne h2
    rw [this, image_empty]
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric

theorem IsInteriorPoint.isManifoldPoint {X : Type} [TopologicalSpace X] {x : X}
    (h : IsInteriorPoint x) : IsManifoldPoint x := by
  obtain ⟨U, hU, hx, ⟨f⟩⟩ := h
  let c : EuclideanPlane := EuclideanSpace.single 0 1
  have hc0 : c 0 = 1 := by simp [c]
  let V : Set (EuclideanHalfSpace 2) := {p | dist p.1 c < 1}
  have hV : IsOpen V := isOpen_lt (continuous_dist.comp₂ continuous_subtype_val continuous_const)
    continuous_const
  have hpos : ∀ y : EuclideanPlane, y ∈ OpenUnitDisc → 0 ≤ (y + c) 0 := by
    intro y hy
    have h1 : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
    have h2 : |y 0| ≤ ‖y‖ := by
      simpa using PiLp.norm_apply_le y 0
    have h3 := (abs_le.mp h2).1
    simp only [PiLp.add_apply, hc0]
    linarith
  have hsub : ∀ p : V, p.1.1 - c ∈ OpenUnitDisc := fun p => by
    have : dist p.1.1 c < 1 := p.2
    rwa [dist_eq_norm, ← mem_ball_zero_iff] at this
  let g : OpenUnitDisc ≃ₜ V :=
    { toFun := fun y => ⟨⟨y.1 + c, by
          exact hpos y.1 y.2⟩, by
          show dist (y.1 + c) c < 1
          rw [dist_eq_norm, add_sub_cancel_right]
          exact mem_ball_zero_iff.mp y.2⟩
      invFun := fun p => ⟨p.1.1 - c, hsub p⟩
      left_inv := fun y => Subtype.ext (add_sub_cancel_right _ _)
      right_inv := fun p => Subtype.ext (Subtype.ext (sub_add_cancel _ _))
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact continuous_subtype_val.add continuous_const
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_subtype_val.comp continuous_subtype_val).sub continuous_const }
  exact ⟨U, V, hU, hV, hx, ⟨f.trans g⟩⟩
theorem isManifoldPoint_of_isOpenEmbedding {X : Type} {Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {e : X → Y} (he : IsOpenEmbedding e) {x : X} (h : IsManifoldPoint x) :
    IsManifoldPoint (e x) := by
  obtain ⟨U, V, hU, hV, hx, ⟨f⟩⟩ := h
  exact ⟨e '' U, V, he.isOpenMap _ hU, hV, ⟨x, hx, rfl⟩,
    ⟨(he.isEmbedding.homeomorphImage U).symm.trans f⟩⟩
theorem IsInteriorPoint.exists_subset {Y : Type} [TopologicalSpace Y] {y : Y}
    (h : IsInteriorPoint y) {W : Set Y} (hW : IsOpen W) (hy : y ∈ W) :
    ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ U ⊆ W ∧ Nonempty (U ≃ₜ OpenUnitDisc) := by
  obtain ⟨U, hU, hyU, ⟨f⟩⟩ := h
  obtain ⟨b⟩ := exists_homeomorph_ball (0 : ℂ) one_pos
  have : Nonempty Y := ⟨y⟩
  obtain ⟨h', g, h1, h2, h3, h4, h5, h6⟩ := exists_functions_of_homeomorph (f.trans b.symm)
  have hO : IsOpen (ball (0 : ℂ) 1 ∩ g ⁻¹' W) := h2.isOpen_inter_preimage isOpen_ball hW
  have hmem : h' y ∈ ball (0 : ℂ) 1 ∩ g ⁻¹' W := ⟨h3 hyU, by
    show g (h' y) ∈ W
    rwa [h5 hyU]⟩
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp hO _ hmem
  have himg : g '' ball (h' y) ρ = U ∩ h' ⁻¹' ball (h' y) ρ := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨h4 (hsub hz).1, ?_⟩
      show h' (g z) ∈ ball (h' y) ρ
      rwa [h6 (hsub hz).1]
    · rintro ⟨h7, h8⟩
      exact ⟨h' p, h8, h5 h7⟩
  have hUo : IsOpen (U ∩ h' ⁻¹' ball (h' y) ρ) := h1.isOpen_inter_preimage hU isOpen_ball
  obtain ⟨E, -⟩ := exists_homeomorph_image (f := g) (f' := h') (Δ := ball (h' y) ρ)
    (h2.mono fun z hz => (hsub hz).1) (h1.mono (by rw [himg]; exact inter_subset_left))
    (h6.mono fun z hz => (hsub hz).1)
  obtain ⟨b'⟩ := exists_homeomorph_ball (h' y) hρ
  refine ⟨_, hUo, ⟨hyU, mem_ball_self hρ⟩, ?_, ⟨?_⟩⟩
  · rw [← himg]
    rintro _ ⟨z, hz, rfl⟩
    exact (hsub hz).2
  · exact (Homeomorph.setCongr himg.symm).trans (E.symm.trans b')
theorem exists_inv_of_compactOn {X : Type} {Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [Nonempty X] {K : Set X} (hK : IsCompact K) {f : X → Y} (hf : ContinuousOn f K)
    (hinj : InjOn f K) : ∃ f' : Y → X, ContinuousOn f' (f '' K) ∧ LeftInvOn f' f K := by
  classical
  by_cases hne : K.Nonempty
  · have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have : Nonempty K := hne.to_subtype
    have hemb : IsEmbedding (fun x : K => f x.1) :=
      ((continuousOn_iff_continuous_domRestrict.mp hf).isClosedEmbedding
        fun x y h => Subtype.ext (hinj x.2 y.2 h)).isEmbedding
    obtain ⟨f', hc, hl⟩ := exists_inv_of_isEmbedding hemb
    have hr : range (fun x : K => f x.1) = f '' K := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x.1, x.2, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
    rw [hr] at hc
    exact ⟨fun y => (f' y).1, continuous_subtype_val.comp_continuousOn hc,
      fun x hx => congrArg Subtype.val (hl ⟨x, hx⟩)⟩
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    refine ⟨fun _ => x₀, continuousOn_const, fun x hx => absurd ⟨x, hx⟩ hne⟩
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric

variable {S : Type} [TopologicalSpace S]
theorem exists_circle_angle (u w : Circle) : ∃ t ∈ Ico (0 : ℝ) (2 * Real.pi), w = u * Circle.exp t := by
  have hpi := Real.pi_pos
  have h := Complex.arg_mem_Ioc ((u⁻¹ * w : Circle) : ℂ)
  have he := Circle.exp_arg (u⁻¹ * w)
  have he' : w = u * Circle.exp (Complex.arg ((u⁻¹ * w : Circle) : ℂ)) := by
    rw [he]
    simp
  by_cases h0 : 0 ≤ Complex.arg ((u⁻¹ * w : Circle) : ℂ)
  · exact ⟨_, ⟨h0, by linarith [h.2]⟩, he'⟩
  · refine ⟨Complex.arg ((u⁻¹ * w : Circle) : ℂ) + 2 * Real.pi, ⟨by linarith [h.1], ?_⟩, ?_⟩
    · linarith
    · rw [Circle.exp_add_two_pi]
      exact he'
theorem circle_two_arcs {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * Real.pi)) :
    IsArcMap (fun r : unitInterval => Circle.exp (r.1 * θ)) ∧
    IsArcMap (fun r : unitInterval => Circle.exp (2 * Real.pi - r.1 * (2 * Real.pi - θ))) ∧
    (∀ s t : unitInterval, Circle.exp (s.1 * θ) = Circle.exp (2 * Real.pi - t.1 * (2 * Real.pi - θ)) →
      (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) ∧
    ∀ w : Circle, (∃ r : unitInterval, Circle.exp (r.1 * θ) = w) ∨
      ∃ r : unitInterval, Circle.exp (2 * Real.pi - r.1 * (2 * Real.pi - θ)) = w := by
  have hpi := Real.pi_pos
  obtain ⟨h1, h2⟩ := hθ
  have hθ' : 0 < 2 * Real.pi - θ := by linarith
  refine ⟨⟨by fun_prop, ?_⟩, ⟨by fun_prop, ?_⟩, ?_, ?_⟩
  · intro s t he
    have hin : ∀ r : unitInterval, r.1 * θ ∈ Icc (0 : ℝ) θ := fun r =>
      ⟨mul_nonneg r.2.1 h1.le, by nlinarith [r.2.2]⟩
    have := Circle.exp_injOn_Icc (a := 0) (b := θ) (by linarith) (hin s) (hin t) he
    exact Subtype.ext (mul_right_cancel₀ h1.ne' this)
  · intro s t he
    have hin : ∀ r : unitInterval, 2 * Real.pi - r.1 * (2 * Real.pi - θ) ∈ Icc θ (2 * Real.pi) :=
      fun r => ⟨by nlinarith [r.2.2], by nlinarith [r.2.1]⟩
    have h5 := Circle.exp_injOn_Icc (a := θ) (b := 2 * Real.pi) (by linarith) (hin s) (hin t) he
    exact Subtype.ext (mul_right_cancel₀ hθ'.ne' (by linarith))
  · intro s t he
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp he
    have hs0 := s.2.1
    have hs1 := s.2.2
    have ht0 := t.2.1
    have ht1 := t.2.2
    have h3 : s.1 * θ + t.1 * (2 * Real.pi - θ) = 2 * Real.pi * (m + 1) := by linarith
    have h4 : 0 ≤ s.1 * θ + t.1 * (2 * Real.pi - θ) := by positivity
    have h5 : s.1 * θ + t.1 * (2 * Real.pi - θ) ≤ 2 * Real.pi := by nlinarith
    have h6 : (0 : ℝ) ≤ m + 1 := by
      by_contra hc
      nlinarith
    have h7 : (m : ℝ) + 1 ≤ 1 := by
      by_contra hc
      nlinarith
    have h6' : 0 ≤ m + 1 := by exact_mod_cast h6
    have h7' : m + 1 ≤ 1 := by exact_mod_cast h7
    obtain h | h : m + 1 = 0 ∨ m + 1 = 1 := by omega
    · left
      have h8 : (m : ℝ) + 1 = 0 := by exact_mod_cast h
      rw [h8, mul_zero] at h3
      have h9 : 0 ≤ s.1 * θ := by positivity
      have h10 : 0 ≤ t.1 * (2 * Real.pi - θ) := by positivity
      have h11 : s.1 * θ = 0 := by linarith
      have h12 : t.1 * (2 * Real.pi - θ) = 0 := by linarith
      exact ⟨Subtype.ext ((mul_eq_zero.mp h11).resolve_right h1.ne'),
        Subtype.ext ((mul_eq_zero.mp h12).resolve_right hθ'.ne')⟩
    · right
      have h8 : (m : ℝ) + 1 = 1 := by exact_mod_cast h
      rw [h8, mul_one] at h3
      have h9 : s.1 * θ ≤ θ := by nlinarith
      have h10 : t.1 * (2 * Real.pi - θ) ≤ 2 * Real.pi - θ := by nlinarith
      have h11 : s.1 * θ = 1 * θ := by linarith
      have h12 : t.1 * (2 * Real.pi - θ) = 1 * (2 * Real.pi - θ) := by linarith
      exact ⟨Subtype.ext (mul_right_cancel₀ h1.ne' h11), Subtype.ext (mul_right_cancel₀ hθ'.ne' h12)⟩
  · intro w
    obtain ⟨x, hx, rfl⟩ := exists_circle_angle 1 w
    rw [one_mul]
    rcases le_total x θ with h | h
    · refine .inl ⟨⟨x / θ, div_nonneg hx.1 h1.le, (div_le_one h1).mpr h⟩, ?_⟩
      show Circle.exp (x / θ * θ) = _
      rw [div_mul_cancel₀ _ h1.ne']
    · refine .inr ⟨⟨(2 * Real.pi - x) / (2 * Real.pi - θ), div_nonneg (by linarith [hx.2]) hθ'.le,
        (div_le_one hθ').mpr (by linarith)⟩, ?_⟩
      show Circle.exp (2 * Real.pi - (2 * Real.pi - x) / (2 * Real.pi - θ) * (2 * Real.pi - θ)) = _
      rw [div_mul_cancel₀ _ hθ'.ne']
      congr 1
      ring
structure IsTwoArcs {X : Type} [TopologicalSpace X] (a b : unitInterval → X) : Prop where
  arc_left : IsArcMap a
  arc_right : IsArcMap b
  zero : b 0 = a 0
  one : b 1 = a 1
  meet : ∀ s t, a s = b t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)
theorem circle_two_arcs' (u : Circle) {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * Real.pi)) :
    ∃ a b : unitInterval → Circle, IsTwoArcs a b ∧ (∀ r : unitInterval, a r = u * Circle.exp (r.1 * θ)) ∧
      (∀ r : unitInterval, b r = u * Circle.exp (2 * Real.pi - r.1 * (2 * Real.pi - θ))) ∧
      range a ∪ range b = univ := by
  obtain ⟨h1, h2, h3, h4⟩ := circle_two_arcs hθ
  have hmul : Continuous fun w : Circle => u * w := by fun_prop
  have hinj : Function.Injective fun w : Circle => u * w := mul_right_injective u
  refine ⟨fun r => u * Circle.exp (r.1 * θ),
    fun r => u * Circle.exp (2 * Real.pi - r.1 * (2 * Real.pi - θ)), ⟨⟨hmul.comp h1.1, hinj.comp h1.2⟩,
      ⟨hmul.comp h2.1, hinj.comp h2.2⟩, ?_, ?_, ?_⟩, fun _ => rfl, fun _ => rfl, ?_⟩
  · simp
  · simp
  · intro s t he
    exact h3 s t (hinj he)
  · rw [eq_univ_iff_forall]
    intro w
    rcases h4 (u⁻¹ * w) with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact .inl ⟨r, by simp [hr]⟩
    · exact .inr ⟨r, by simp [hr]⟩
theorem IsOArc.exists_arcs {F : Set S} (hF : IsOArc F) {x y : S} (hx : x ∈ F) (hy : y ∈ F)
    (hxy : x ≠ y) :
    ∃ a b : unitInterval → S, IsTwoArcs a b ∧ a 0 = x ∧ a 1 = y ∧ range a ∪ range b = F := by
  obtain ⟨φ⟩ := hF
  let u : Circle := φ.symm ⟨x, hx⟩
  let v : Circle := φ.symm ⟨y, hy⟩
  have huv : u ≠ v := fun h => hxy (congrArg Subtype.val (φ.symm.injective h))
  obtain ⟨θ, hθ, hv⟩ := exists_circle_angle u v
  have hθ0 : θ ≠ 0 := fun h => huv (by simpa [h] using hv.symm)
  obtain ⟨a, b, hab, ha, hb, hr⟩ := circle_two_arcs' u (θ := θ)
    ⟨lt_of_le_of_ne hθ.1 hθ0.symm, hθ.2⟩
  have hc : Continuous fun w : Circle => (φ w).1 := continuous_subtype_val.comp φ.continuous
  have hi : Function.Injective fun w : Circle => (φ w).1 := fun _ _ h =>
    φ.injective (Subtype.ext h)
  refine ⟨fun r => (φ (a r)).1, fun r => (φ (b r)).1, ⟨⟨hc.comp hab.1.1, hi.comp hab.1.2⟩,
    ⟨hc.comp hab.2.1, hi.comp hab.2.2⟩, congrArg (fun w => (φ w).1) hab.3,
    congrArg (fun w => (φ w).1) hab.4, ?_⟩, ?_, ?_, ?_⟩
  · exact fun s t he => hab.5 s t (hi he)
  · simp [ha, u]
  · simp [ha, ← hv, v]
  · ext z
    constructor
    · rintro (⟨r, rfl⟩ | ⟨r, rfl⟩) <;> exact (φ _).2
    · intro hz
      have : φ.symm ⟨z, hz⟩ ∈ range a ∪ range b := hr ▸ mem_univ _
      rcases this with ⟨r, hr'⟩ | ⟨r, hr'⟩
      · exact .inl ⟨r, by simp [hr']⟩
      · exact .inr ⟨r, by simp [hr']⟩

theorem IsChart.discInt_eq {D : Set S} {h : S → ℂ} {g : ℂ → S} (c : IsChart D h g) :
    discInt D = g '' ball 0 1 := by
  obtain ⟨h1, h2⟩ := c.union_ball
  ext x
  constructor
  · rintro ⟨hx, hb⟩
    rw [← h1] at hx
    exact hx.resolve_right hb
  · intro hx
    exact ⟨h1 ▸ .inl hx, Set.disjoint_left.mp h2 hx⟩
theorem IsClosedDisc.isOpen_discInt (hman : ∀ x : S, IsManifoldPoint x) {D : Set S}
    (hD : IsClosedDisc D) : IsOpen (discInt D) := by
  obtain ⟨h, g, c⟩ := hD.exists_isChart
  rw [c.discInt_eq]
  exact c.isOpen_image_ball hman
theorem IsClosedDisc.isPreconnected_discInt {D : Set S} (hD : IsClosedDisc D) :
    IsPreconnected (discInt D) := by
  obtain ⟨h, g, c⟩ := hD.exists_isChart
  rw [c.discInt_eq]
  exact (convex_ball (0 : ℂ) 1).isPreconnected.image g (c.gc.mono ball_subset_closedBall)
theorem IsClosedDisc.nonempty_discInt {D : Set S} (hD : IsClosedDisc D) : (discInt D).Nonempty := by
  obtain ⟨h, g, c⟩ := hD.exists_isChart
  rw [c.discInt_eq]
  exact ⟨g 0, 0, by simp, rfl⟩
theorem IsClosedDisc.subset_closure_discInt {D : Set S} (hD : IsClosedDisc D) :
    D ⊆ closure (discInt D) := by
  obtain ⟨h, g, c⟩ := hD.exists_isChart
  rw [c.discInt_eq, ← c.g_closedBall]
  have : closedBall (0 : ℂ) 1 = closure (ball 0 1) := (closure_ball 0 one_ne_zero).symm
  rw [this]
  exact ContinuousOn.image_closure (by rw [← this]; exact c.gc)
theorem discInt_subset (D : Set S) : discInt D ⊆ D := diff_subset
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric

variable {S : Type} [TopologicalSpace S]
structure BallChart (R : ℝ) (U : Set S) (h : S → ℂ) (g : ℂ → S) : Prop where
  isOpen : IsOpen U
  hc : ContinuousOn h U
  gc : ContinuousOn g (ball 0 R)
  hm : MapsTo h U (ball 0 R)
  gm : MapsTo g (ball 0 R) U
  gh : LeftInvOn g h U
  hg : LeftInvOn h g (ball 0 R)
namespace BallChart
variable {R : ℝ} {U : Set S} {h : S → ℂ} {g : ℂ → S}
theorem image_disc (c : BallChart R U h g) {Z : Set ℂ} (hZ : IsClosedDisc Z) (hsub : Z ⊆ ball 0 R) :
    IsClosedDisc (g '' Z) ∧ discBd (g '' Z) = g '' discBd Z :=
  hZ.image (c.gc.mono hsub) (c.hc.mono (image_subset_iff.mpr fun _ hz => c.gm (hsub hz)))
    (c.hg.mono hsub)
end BallChart
theorem IsInteriorPoint.exists_ballChart {y : S} (hy : IsInteriorPoint y) {W : Set S}
    (hW : IsOpen W) (hyW : y ∈ W) {R : ℝ} (hR : 0 < R) :
    ∃ U h g, BallChart R U h g ∧ U ⊆ W ∧ g 0 = y := by
  obtain ⟨U₀, hU₀, hyU, hsub, ⟨f⟩⟩ := hy.exists_subset hW hyW
  obtain ⟨b⟩ := exists_homeomorph_ball (0 : ℂ) one_pos
  have : Nonempty S := ⟨y⟩
  obtain ⟨h₀, g₀, h1, h2, h3, h4, h5, h6⟩ := exists_functions_of_homeomorph (f.trans b.symm)
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_ball _ (h3 hyU)
  set c := h₀ y with hc
  have hscale : ((ρ / R : ℝ) : ℂ) ≠ 0 := by
    have : ρ / R ≠ 0 := by positivity
    exact_mod_cast this
  let e : ℂ → ℂ := fun z => c + ((ρ / R : ℝ) : ℂ) * z
  let e' : ℂ → ℂ := fun z => ((R / ρ : ℝ) : ℂ) * (z - c)
  have hee' : ∀ z, e (e' z) = z := fun z => by
    simp only [e, e']
    rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_div_comm, mul_comm ρ R, div_self (by positivity)]
    simp
  have he'e : ∀ z, e' (e z) = z := fun z => by
    simp only [e, e', add_sub_cancel_left]
    rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_div_comm, mul_comm R ρ, div_self (by positivity)]
    simp
  have hem : ∀ z ∈ ball (0 : ℂ) R, e z ∈ ball c ρ := fun z hz => by
    rw [mem_ball, dist_eq_norm]
    simp only [e, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity), div_mul_eq_mul_div, div_lt_iff₀ hR]
    have : ‖z‖ < R := mem_ball_zero_iff.mp hz
    nlinarith
  have he'm : ∀ z ∈ ball c ρ, e' z ∈ ball (0 : ℂ) R := fun z hz => by
    rw [mem_ball_zero_iff]
    simp only [e', norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (by positivity), div_mul_eq_mul_div, div_lt_iff₀ hρ]
    have : ‖z - c‖ < ρ := by rwa [mem_ball, dist_eq_norm] at hz
    nlinarith
  refine ⟨U₀ ∩ h₀ ⁻¹' ball c ρ, fun x => e' (h₀ x), fun z => g₀ (e z), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    inter_subset_left.trans hsub, ?_⟩
  · exact h1.isOpen_inter_preimage hU₀ isOpen_ball
  · exact ContinuousOn.mul continuousOn_const ((h1.mono inter_subset_left).sub continuousOn_const)
  · refine h2.comp (by fun_prop) fun z hz => hball (hem z hz)
  · exact fun x hx => he'm _ hx.2
  · refine fun z hz => ⟨h4 (hball (hem z hz)), ?_⟩
    show h₀ (g₀ (e z)) ∈ ball c ρ
    rw [h6 (hball (hem z hz))]
    exact hem z hz
  · intro x hx
    show g₀ (e (e' (h₀ x))) = x
    rw [hee', h5 hx.1]
  · intro z hz
    show e' (h₀ (g₀ (e z))) = z
    rw [h6 (hball (hem z hz)), he'e]
  · show g₀ (e 0) = y
    simp only [e, mul_zero, add_zero]
    exact h5 hyU
theorem IsOArc.isCompact {F : Set S} (hF : IsOArc F) : IsCompact F := by
  obtain ⟨φ⟩ := hF
  have h : range (fun w : Circle => (φ w).1) = F := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact (φ w).2
    · intro hz
      exact ⟨φ.symm ⟨z, hz⟩, by simp⟩
  rw [← h]
  exact isCompact_range (continuous_subtype_val.comp φ.continuous)
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric Filter

variable {S : Type} [TopologicalSpace S]
theorem not_injective_circle_real {f : Circle → ℝ} (hf : Continuous f) : ¬ Function.Injective f := by
  intro hinj
  let d : ℝ → ℝ := fun θ => f (Circle.exp θ) - f (Circle.exp (θ + Real.pi))
  have hd : Continuous d := by fun_prop
  have h2 : d Real.pi = - d 0 := by
    have : Circle.exp (Real.pi + Real.pi) = Circle.exp 0 := by
      rw [← two_mul, Circle.exp_two_pi, Circle.exp_zero]
    simp only [d, this, zero_add]
    ring
  have hzero : ∃ θ, d θ = 0 := by
    rcases le_total (d 0) 0 with h | h
    · obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc Real.pi_pos.le hd.continuousOn
        (show (0 : ℝ) ∈ Icc (d 0) (d Real.pi) from ⟨h, by rw [h2]; linarith⟩)
      exact ⟨θ, hθ⟩
    · obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc' Real.pi_pos.le hd.continuousOn
        (show (0 : ℝ) ∈ Icc (d Real.pi) (d 0) from ⟨by rw [h2]; linarith, h⟩)
      exact ⟨θ, hθ⟩
  obtain ⟨θ, hθ⟩ := hzero
  have h3 : Circle.exp θ = Circle.exp (θ + Real.pi) := hinj (sub_eq_zero.mp hθ)
  have hpi : Circle.exp Real.pi = -1 := Circle.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])
  have h4 : Circle.exp (θ + Real.pi) = - Circle.exp θ := by
    rw [Circle.exp_add, hpi, mul_neg, mul_one]
  rw [h4] at h3
  have h5 := congrArg (fun w : Circle => (w : ℂ)) h3
  simp only [Circle.coe_neg] at h5
  have h6 : (Circle.exp θ : ℂ) = 0 := by
    linear_combination h5 / 2
  exact Circle.coe_ne_zero _ h6
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric Filter

variable {S : Type} [TopologicalSpace S]
theorem exists_collar (hS : IsSurface S) {C U : Set S} (hC : IsCuff C) (φ : Circle ≃ₜ C)
    (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ b : Circle × unitInterval → S, Continuous b ∧ Function.Injective b ∧ range b ⊆ U ∧
      (∀ w, b (w, 0) = (φ w).1) ∧ IsOpen (range b \ b '' {x | x.2 = 1}) := by
  classical
  obtain ⟨hcpt, ht2, hman⟩ := id hS
  obtain ⟨S', _, ι, Δ, hS', hι, hΔ, hcov, hmeet, hbd, hbdS⟩ := paste_disc S C hS hC
  obtain ⟨hcpt', ht2', hman'⟩ := hS'
  have hιi : Function.Injective ι := hι.injective
  let W : Set S' := (ι '' Uᶜ)ᶜ
  have hW : IsOpen W := (hι.isClosedMap _ hU.isClosed_compl).isOpen_compl
  have hWi : ∀ x, ι x ∈ W → x ∈ U := fun x hx => by
    by_contra hcon
    exact hx ⟨x, hcon, rfl⟩
  have hsubW : discBd Δ ⊆ W := by
    rw [hbd]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    exact hy (hCU (hιi he ▸ hx))
  have hint : ∀ x ∈ discBd Δ, IsInteriorPoint x := by
    rw [hbd]
    rintro _ ⟨x, hx, rfl⟩
    by_contra hcon
    have h1 : ι x ∈ bd S' := hcon
    rw [hbdS] at h1
    obtain ⟨y, hy, he⟩ := h1
    exact hy.2 (hιi he ▸ hx)
  obtain ⟨Δ', hΔ', h2, h3⟩ := exists_disc_around hman' hΔ hint hW hsubW
  have hemb := hι.isEmbedding
  let p : Circle ≃ₜ discBd Δ := (φ.trans (hemb.homeomorphImage C)).trans
    (Homeomorph.setCongr hbd.symm)
  have hp : ∀ w, (p w).1 = ι (φ w).1 := fun _ => rfl
  obtain ⟨c, c', hcc, hcc', hcm, hcm', hl, hr, hc1, hc2, hcw⟩ := exists_disc_collar hΔ hΔ' h2 p
  haveI : Nonempty S := ⟨(φ 1).1⟩
  obtain ⟨j, hjc, hjl⟩ := exists_inv_of_compactOn isCompact_univ hι.continuous.continuousOn
    hιi.injOn
  rw [image_univ] at hjc
  let Λ : Set ℂ := closedBall 0 2 \ ball 0 1
  have hΛ2 : Λ ⊆ closedBall 0 2 := diff_subset
  have hcw' : ∀ w : Circle, c w = ι (φ w).1 := fun w => (hcw w).trans (hp w)
  have hsph : ∀ w : Circle, (w : ℂ) ∈ closedBall (0 : ℂ) 2 := fun w => by
    rw [mem_closedBall_zero_iff, Circle.norm_coe]
    norm_num
  have hrange : ∀ z ∈ Λ, c z ∈ range ι := by
    intro z hz
    by_contra hcon
    have h4 : c z ∈ Δ := by
      have h5 : c z ∈ range ι ∪ Δ := hcov ▸ mem_univ _
      exact h5.resolve_left hcon
    obtain ⟨z₁, hz₁, he⟩ : c z ∈ c '' closedBall 0 1 := hc1 ▸ h4
    have h6 : z₁ = z := hl.injOn (closedBall_subset_closedBall (by norm_num) hz₁) (hΛ2 hz) he
    subst h6
    have h7 : ‖z₁‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hz₁) (by
      have := hz.2
      rwa [mem_ball_zero_iff, not_lt] at this)
    exact hcon ⟨(φ ⟨z₁, by simpa [Submonoid.unitSphere] using h7⟩).1,
      (hcw' ⟨z₁, by simpa [Submonoid.unitSphere] using h7⟩).symm⟩
  have hιj : ∀ x ∈ range ι, ι (j x) = x := by
    rintro _ ⟨x, rfl⟩
    rw [hjl (mem_univ x)]
  let P : Circle × unitInterval → ℂ := fun x => ((1 + x.2.1 : ℝ) : ℂ) * x.1
  have hPc : Continuous P := by fun_prop
  have hPn : ∀ x, ‖P x‖ = 1 + x.2.1 := fun x => by
    simp only [P, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (by linarith [x.2.2.1])
  have hPΛ : ∀ x, P x ∈ Λ := fun x => by
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, hPn]
      linarith [x.2.2.2]
    · rw [mem_ball_zero_iff, hPn]
      linarith [x.2.2.1]
  have hPi : Function.Injective P := by
    rintro x y he
    have h4 := congrArg norm he
    rw [hPn, hPn] at h4
    have h5 : x.2 = y.2 := Subtype.ext (by linarith)
    have h6 : ((1 + x.2.1 : ℝ) : ℂ) ≠ 0 := by
      have : (1 + x.2.1 : ℝ) ≠ 0 := by linarith [x.2.2.1]
      exact_mod_cast this
    have h7 : ((1 + x.2.1 : ℝ) : ℂ) * x.1 = ((1 + x.2.1 : ℝ) : ℂ) * y.1 := by
      have : P x = P y := he
      simp only [P] at this
      rwa [← h5] at this
    exact Prod.ext (Circle.ext (mul_left_cancel₀ h6 h7)) h5
  have hPs : ∀ z ∈ Λ, ∃ x, P x = z := fun z hz => by
    have h4 : 1 ≤ ‖z‖ := by
      have := hz.2
      rwa [mem_ball_zero_iff, not_lt] at this
    have h5 : ‖z‖ ≤ 2 := mem_closedBall_zero_iff.mp hz.1
    have h6 : ‖z‖ ≠ 0 := by linarith
    refine ⟨(⟨z / ‖z‖, ?_⟩, ⟨‖z‖ - 1, by linarith, by linarith⟩), ?_⟩
    · simp [Submonoid.unitSphere, h6]
    · show (((1 + (‖z‖ - 1) : ℝ)) : ℂ) * (z / ‖z‖) = z
      have h7 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast h6
      rw [add_sub_cancel]
      field_simp
  let b : Circle × unitInterval → S := fun x => j (c (P x))
  have hιb : ∀ x, ι (b x) = c (P x) := fun x => hιj _ (hrange _ (hPΛ x))
  have hbc : Continuous b :=
    hjc.comp_continuous (hcc.comp_continuous hPc fun x => hΛ2 (hPΛ x)) fun x => hrange _ (hPΛ x)
  have hbi : Function.Injective b := fun x y he => by
    have h4 : c (P x) = c (P y) := by rw [← hιb, ← hιb, he]
    exact hPi (hl.injOn (hΛ2 (hPΛ x)) (hΛ2 (hPΛ y)) h4)
  have hbU : range b ⊆ U := by
    rintro _ ⟨x, rfl⟩
    have h4 : ι (b x) ∈ Δ ∪ W := h3 (by rw [hιb]; exact hcm (hΛ2 (hPΛ x)))
    rcases h4 with h4 | h4
    · have h5 : ι (b x) ∈ ι '' C := hmeet ▸ ⟨⟨_, rfl⟩, h4⟩
      obtain ⟨y, hy, he⟩ := h5
      exact hCU (hιi he ▸ hy)
    · exact hWi _ h4
  have hb0 : ∀ w, b (w, 0) = (φ w).1 := fun w => by
    apply hιi
    rw [hιb, ← hcw' w]
    congr 1
    simp [P]
  have hopen : range b \ b '' {x | x.2 = 1} = ι ⁻¹' (Δ' \ discBd Δ') := by
    ext x
    constructor
    · rintro ⟨⟨y, rfl⟩, hy⟩
      refine ⟨by rw [hιb]; exact hcm (hΛ2 (hPΛ y)), ?_⟩
      show ι (b y) ∉ _
      rw [hιb, ← hc2]
      rintro ⟨z, hz, he⟩
      have h4 : z = P y := hl.injOn (sphere_subset_closedBall hz) (hΛ2 (hPΛ y)) he
      have h5 := mem_sphere_zero_iff_norm.mp hz
      rw [h4, hPn] at h5
      exact hy ⟨y, Subtype.ext (by simp only [Set.Icc.coe_one]; linarith), rfl⟩
    · rintro ⟨h4, h5⟩
      set z := c' (ι x) with hz
      have hcz : c z = ι x := hr h4
      have hz2 : z ∈ closedBall (0 : ℂ) 2 := hcm' h4
      have hzΛ : z ∈ Λ := by
        refine ⟨hz2, fun hzb => ?_⟩
        have h6 : c z ∈ Δ := hc1 ▸ mem_image_of_mem c (ball_subset_closedBall hzb)
        have h7 : c z ∈ ι '' C := hmeet ▸ ⟨hcz ▸ mem_range_self x, h6⟩
        obtain ⟨y, hy, he⟩ := h7
        have h8 : c ((φ.symm ⟨y, hy⟩ : Circle) : ℂ) = c z := by
          rw [hcw', ← he]
          simp
        have h9 := hl.injOn (hsph _) hz2 h8
        have h10 := mem_ball_zero_iff.mp hzb
        rw [← h9, Circle.norm_coe] at h10
        exact lt_irrefl _ h10
      obtain ⟨y, hy⟩ := hPs z hzΛ
      have hxb : b y = x := hιi (by rw [hιb, hy, hcz])
      refine ⟨⟨y, hxb⟩, ?_⟩
      rintro ⟨y', hy', he⟩
      apply h5
      rw [← hc2, ← he, hιb]
      refine ⟨P y', ?_, rfl⟩
      rw [mem_sphere_zero_iff_norm, hPn, show y'.2 = 1 from hy']
      norm_num
  refine ⟨b, hbc, hbi, hbU, hb0, ?_⟩
  rw [hopen]
  exact (hΔ'.isOpen_discInt hman').preimage hι.continuous
theorem lift_period {h : Circle ≃ₜ Circle} {l : ℝ → ℝ} (hl : Continuous l) (hm : StrictMono l)
    (he : ∀ t : ℝ, h (Circle.exp t) = Circle.exp (l t)) (t : ℝ) :
    l (t + 2 * Real.pi) = l t + 2 * Real.pi := by
  have hpi := Real.pi_pos
  let k : ℝ → ℝ := fun t => (l (t + 2 * Real.pi) - l t) / (2 * Real.pi)
  have hkc : Continuous k := by fun_prop
  have hexp : ∀ t, Circle.exp (t + 2 * Real.pi) = Circle.exp t := fun t => by
    rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
  have hint : ∀ t, k t ∈ range ((↑) : ℤ → ℝ) := fun t => by
    have h1 : Circle.exp (l (t + 2 * Real.pi)) = Circle.exp (l t) := by
      rw [← he, ← he, hexp]
    obtain ⟨m, hm'⟩ := Circle.exp_eq_exp.mp h1
    refine ⟨m, ?_⟩
    show (m : ℝ) = (l (t + 2 * Real.pi) - l t) / (2 * Real.pi)
    rw [hm']
    field_simp
    ring
  have hdisc : IsDiscrete (range ((↑) : ℤ → ℝ)) :=
    Int.isClosedEmbedding_coe_real.isEmbedding.isDiscrete_range
  obtain ⟨y, hy, hconst⟩ := isPreconnected_univ.eqOn_const_of_mapsTo hdisc hkc.continuousOn
    (fun t _ => hint t) ⟨0, 0, by simp⟩
  obtain ⟨d, rfl⟩ := hy
  have hk : ∀ t, l (t + 2 * Real.pi) = l t + (d : ℝ) * (2 * Real.pi) := fun t => by
    have h1 : k t = d := hconst (mem_univ t)
    have h2 : (l (t + 2 * Real.pi) - l t) / (2 * Real.pi) = d := h1
    rw [div_eq_iff (by positivity)] at h2
    linarith
  have hd1 : 1 ≤ d := by
    have h1 := hm (show (0 : ℝ) < 0 + 2 * Real.pi by linarith)
    rw [hk] at h1
    have h2 : (0 : ℝ) < (d : ℝ) := by
      by_contra hcon
      have : (d : ℝ) * (2 * Real.pi) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hcon) (by positivity)
      linarith
    exact_mod_cast h2
  have hd2 : d = 1 := by
    by_contra hne
    have hd : (2 : ℝ) ≤ d := by
      have : 2 ≤ d := by omega
      exact_mod_cast this
    have h0 := hk 0
    rw [zero_add] at h0
    obtain ⟨u, hu, hul⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
      hl.continuousOn (show l 0 + 2 * Real.pi ∈ Icc (l 0) (l (2 * Real.pi)) from
        ⟨by linarith, by rw [h0]; nlinarith⟩)
    have h1 : Circle.exp (l u) = Circle.exp (l 0) := by
      rw [hul, Circle.exp_add, Circle.exp_two_pi, mul_one]
    rw [← he, ← he] at h1
    have h2 := h.injective h1
    obtain ⟨m, hm'⟩ := Circle.exp_eq_exp.mp h2
    have h3 : u ≠ 0 := fun h4 => by
      rw [h4] at hul
      linarith
    have h4 : u ≠ 2 * Real.pi := fun h5 => by
      rw [h5, h0] at hul
      nlinarith
    have h5 : 0 < u := lt_of_le_of_ne hu.1 h3.symm
    have h6 : u < 2 * Real.pi := lt_of_le_of_ne hu.2 h4
    rw [zero_add] at hm'
    have h7 : (0 : ℝ) < m := by
      by_contra hcon
      have : (m : ℝ) * (2 * Real.pi) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hcon) (by positivity)
      linarith
    have h8 : (m : ℝ) < 1 := by
      by_contra hcon
      have : (1 : ℝ) * (2 * Real.pi) ≤ (m : ℝ) * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_right (not_lt.mp hcon) (by positivity)
      linarith
    have h9 : 0 < m := by exact_mod_cast h7
    have h10 : m < 1 := by exact_mod_cast h8
    omega
  rw [hk, hd2]
  simp
theorem exists_circle_homotopy {h : Circle ≃ₜ Circle} (hh : PreservesCircleOrientation h) :
    ∃ μ : unitInterval × Circle → Circle, Continuous μ ∧ (∀ w, μ (0, w) = h w) ∧ (∀ w, μ (1, w) = w) ∧
      ∀ s, Function.Bijective fun w => μ (s, w) := by
  obtain ⟨l, hlc, hlm, hle⟩ := hh
  have hpi := Real.pi_pos
  have hper := lift_period hlc hlm hle
  have hsurj : Function.Surjective Circle.exp := fun w => by
    obtain ⟨θ, -, hθ⟩ := exists_circle_angle 1 w
    exact ⟨θ, by rw [hθ, one_mul]⟩
  have hq : IsQuotientMap Circle.exp :=
    isLocalHomeomorph_circleExp.isOpenMap.isQuotientMap Circle.exp.continuous hsurj
  let D : ℝ → ℝ := fun t => t - l t
  have hDp : Function.Periodic D (2 * Real.pi) := fun t => by
    show t + 2 * Real.pi - l (t + 2 * Real.pi) = t - l t
    rw [hper]
    ring
  let δ : Circle → ℝ := fun w => D (Function.surjInv hsurj w)
  have hδ : ∀ t, δ (Circle.exp t) = D t := fun t => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (Function.surjInv_eq hsurj (Circle.exp t))
    show D (Function.surjInv hsurj (Circle.exp t)) = D t
    rw [hm]
    exact (hDp.int_mul m) t
  have hδc : Continuous δ := by
    rw [hq.continuous_iff]
    have : δ ∘ Circle.exp = D := funext hδ
    rw [this]
    exact continuous_id.sub hlc
  let μ : unitInterval × Circle → Circle := fun x => h x.2 * Circle.exp (x.1.1 * δ x.2)
  let L : unitInterval → ℝ → ℝ := fun s t => l t + s.1 * (t - l t)
  have hμ : ∀ s t, μ (s, Circle.exp t) = Circle.exp (L s t) := fun s t => by
    show h (Circle.exp t) * Circle.exp (s.1 * δ (Circle.exp t)) = _
    rw [hle, hδ, ← Circle.exp_add]
  have hLm : ∀ s, StrictMono (L s) := fun s a b hab => by
    have h1 := hlm hab
    have h2 := s.2.1
    have h3 := s.2.2
    show l a + s.1 * (a - l a) < l b + s.1 * (b - l b)
    nlinarith [mul_nonneg h2 (sub_nonneg.mpr hab.le), mul_nonneg (sub_nonneg.mpr h3) (sub_pos.mpr h1).le]
  have hLp : ∀ s t, L s (t + 2 * Real.pi) = L s t + 2 * Real.pi := fun s t => by
    show l (t + 2 * Real.pi) + s.1 * (t + 2 * Real.pi - l (t + 2 * Real.pi)) = _
    rw [hper]
    show _ = l t + s.1 * (t - l t) + 2 * Real.pi
    ring
  have hLc : ∀ s, Continuous (L s) := fun s => by
    show Continuous fun t => l t + s.1 * (t - l t)
    fun_prop
  refine ⟨μ, by fun_prop, fun w => ?_, fun w => ?_, fun s => ⟨?_, ?_⟩⟩
  · simp [μ]
  · obtain ⟨t, rfl⟩ := hsurj w
    rw [hμ]
    congr 1
    show l t + (1 : ℝ) * (t - l t) = t
    ring
  · intro w w' he
    obtain ⟨t, rfl⟩ := hsurj w
    obtain ⟨θ, hθ, hw'⟩ := exists_circle_angle (Circle.exp t) w'
    subst hw'
    rw [← Circle.exp_add] at he ⊢
    have he' : Circle.exp (L s t) = Circle.exp (L s (t + θ)) := by
      rw [← hμ, ← hμ]
      exact he
    by_cases h0 : θ = 0
    · rw [h0, add_zero]
    · exfalso
      have hθ0 : 0 < θ := lt_of_le_of_ne hθ.1 (Ne.symm h0)
      have h1 := hLm s (show t < t + θ by linarith)
      have h2 := hLm s (show t + θ < t + 2 * Real.pi by linarith [hθ.2])
      rw [hLp] at h2
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp he'
      have h3 : (0 : ℝ) < -(m : ℝ) * (2 * Real.pi) := by linarith
      have h4 : -(m : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith
      have h5 : 0 < -(m : ℝ) := (pos_iff_pos_of_mul_pos h3).mpr (by positivity)
      have h6 : -(m : ℝ) < 1 := lt_of_mul_lt_mul_right h4 (by positivity)
      have h7 : 0 < -m := by exact_mod_cast h5
      have h8 : -m < 1 := by exact_mod_cast h6
      omega
  · intro v
    obtain ⟨θ, hθ, hv⟩ := exists_circle_angle (Circle.exp (L s 0)) v
    obtain ⟨u, -, hu⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
      (hLc s).continuousOn (show L s 0 + θ ∈ Icc (L s 0) (L s (2 * Real.pi)) by
        have := hLp s 0
        rw [zero_add] at this
        rw [this]
        exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
    refine ⟨Circle.exp u, ?_⟩
    show μ (s, Circle.exp u) = v
    rw [hμ, hu, hv, Circle.exp_add]
theorem move_cuff : MoveCuffStatement := by
  classical
  intro S _ C U φ h hS hC hU hCU hh
  obtain ⟨hcpt, ht2, hman⟩ := id hS
  obtain ⟨μ, hμc, hμ0, hμ1, hμb⟩ := exists_circle_homotopy hh
  obtain ⟨b, hbc, hbi, hbU, hb0, hopen⟩ := exists_collar hS hC φ hU hCU
  let K := Circle × unitInterval
  let M : K → K := fun x => (μ (x.2, x.1), x.2)
  have hMc : Continuous M := by fun_prop
  have hMi : Function.Injective M := fun x y (he : M x = M y) => by
    have h1 : x.2 = y.2 := (Prod.ext_iff.mp he).2
    have h2 : μ (x.2, x.1) = μ (y.2, y.1) := (Prod.ext_iff.mp he).1
    rw [← h1] at h2
    exact Prod.ext ((hμb x.2).1 h2) h1
  have hMs : Function.Surjective M := fun y => by
    obtain ⟨w, hw⟩ := (hμb y.2).2 y.1
    exact ⟨(w, y.2), Prod.ext hw rfl⟩
  have hemb := hbc.isClosedEmbedding hbi
  let e : K ≃ₜ range b := hemb.isEmbedding.toHomeomorph
  have hee : ∀ k, (e k).1 = b k := fun _ => rfl
  let A := range b
  let α : S → S := fun x => if hx : x ∈ A then b (M (e.symm ⟨x, hx⟩)) else x
  have hαb : ∀ k, α (b k) = b (M k) := fun k => by
    have hx : b k ∈ A := ⟨k, rfl⟩
    show (if hx : b k ∈ A then b (M (e.symm ⟨b k, hx⟩)) else b k) = _
    rw [dif_pos hx]
    congr 2
    exact e.symm_apply_apply k
  have hαn : ∀ x, x ∉ A → α x = x := fun x hx => dif_neg hx
  let V : Set S := A \ b '' {x | x.2 = 1}
  have hAc : IsClosed A := hemb.isClosed_range
  have hVo : IsOpen V := hopen
  have hcA : ContinuousOn α A := by
    rw [continuousOn_iff_continuous_restrict]
    have : A.domRestrict α = fun x : A => b (M (e.symm x)) := by
      ext x
      show (if hx : x.1 ∈ A then b (M (e.symm ⟨x.1, hx⟩)) else x.1) = _
      rw [dif_pos x.2]
    rw [this]
    exact hbc.comp (hMc.comp e.symm.continuous)
  have hcV : ContinuousOn α Vᶜ := by
    refine continuousOn_id.congr fun x hx => ?_
    by_cases hxA : x ∈ A
    · have hxT : x ∈ b '' {x | x.2 = 1} := by
        by_contra hcon
        exact hx ⟨hxA, hcon⟩
      obtain ⟨k, hk, rfl⟩ := hxT
      rw [hαb]
      have h1 : M k = k := by
        apply Prod.ext
        · show μ (k.2, k.1) = k.1
          rw [show k.2 = 1 from hk]
          exact hμ1 _
        · rfl
      rw [h1]
      rfl
    · exact hαn x hxA
  have hc : Continuous α := by
    rw [← continuousOn_univ]
    have huniv : A ∪ Vᶜ = univ := by
      rw [eq_univ_iff_forall]
      intro x
      by_cases hx : x ∈ V
      · exact .inl hx.1
      · exact .inr hx
    rw [← huniv]
    exact hcA.union_of_isClosed hcV hAc hVo.isClosed_compl
  have hαi : Function.Injective α := by
    intro x y he
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · obtain ⟨k, rfl⟩ := hx
      obtain ⟨k', rfl⟩ := hy
      rw [hαb, hαb] at he
      rw [hMi (hbi he)]
    · obtain ⟨k, rfl⟩ := hx
      rw [hαb, hαn y hy] at he
      exact absurd ⟨_, he⟩ hy
    · obtain ⟨k, rfl⟩ := hy
      rw [hαb, hαn x hx] at he
      exact absurd ⟨_, he.symm⟩ hx
    · rwa [hαn x hx, hαn y hy] at he
  have hαs : Function.Surjective α := by
    intro y
    by_cases hy : y ∈ A
    · obtain ⟨k, rfl⟩ := hy
      obtain ⟨k₀, rfl⟩ := hMs k
      exact ⟨b k₀, hαb k₀⟩
    · exact ⟨y, hαn y hy⟩
  let E : S ≃ S := Equiv.ofBijective α ⟨hαi, hαs⟩
  have hEc : Continuous E := hc
  refine ⟨hEc.homeoOfEquivCompactToT2, fun x => ?_, fun x hx => ?_⟩
  · show α (φ x).1 = _
    rw [← hb0 x, hαb, ← hb0]
    show b (μ (0, x), 0) = _
    rw [hμ0]
  · exact hαn x fun hxA => hx (hbU hxA)
end GraphMinor.Surface
end
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface
theorem exists_circle_lift_map (f : C(ℝ, Circle)) : ∃ L : ℝ → ℝ, Continuous L ∧
    ∀ t, Circle.exp (L t) = f t := by
  obtain ⟨z, hz⟩ : ∃ z : ℝ, Circle.exp z = f 0 := ⟨Complex.arg (f 0), Circle.exp_arg _⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0 z hz
  exact ⟨F, F.continuous, fun t ↦ congrFun hF t⟩
theorem eq_of_multiples {g : ℝ → ℝ} {c a b : ℝ} (hc : 0 < c) (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (hm : ∀ t ∈ Icc a b, ∃ m : ℤ, g t = m * c) : g b = g a := by
  obtain ⟨m, hma⟩ := hm a (left_mem_Icc.mpr hab)
  obtain ⟨n, hnb⟩ := hm b (right_mem_Icc.mpr hab)
  have key : ∀ k : ℤ, ¬ ((k + 1 / 2 : ℝ) * c ∈ uIcc (g a) (g b)) := by
    intro k hk
    obtain ⟨t, ht, he⟩ := intermediate_value_uIcc (uIcc_of_le hab ▸ hg) hk
    rw [uIcc_of_le hab] at ht
    obtain ⟨l, hl⟩ := hm t ht
    rw [hl] at he
    have h1 : (l : ℝ) = k + 1 / 2 := mul_right_cancel₀ hc.ne' he
    have h2 : (2 * l : ℤ) = 2 * k + 1 := by exact_mod_cast (by linarith : (2 * l : ℝ) = 2 * k + 1)
    omega
  by_contra hne
  have hmn : m ≠ n := fun h ↦ hne (by rw [hma, hnb, h])
  rcases lt_or_gt_of_ne hmn with h | h
  · refine key m ?_
    rw [hma, hnb, uIcc_of_le (by gcongr)]
    have h1 : (m + 1 : ℝ) ≤ n := by exact_mod_cast h
    constructor
    · nlinarith
    · nlinarith
  · refine key n ?_
    rw [hma, hnb, uIcc_of_ge (by gcongr)]
    have h1 : (n + 1 : ℝ) ≤ m := by exact_mod_cast h
    constructor
    · nlinarith
    · nlinarith
theorem exp_add_two_pi (t : ℝ) : Circle.exp (t + 2 * Real.pi) = Circle.exp t := by
  rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
theorem lift_diff_const {L M : ℝ → ℝ} (hL : Continuous L) (hM : Continuous M)
    (h : ∀ t, Circle.exp (L t) = Circle.exp (M t)) (s t : ℝ) : L s - M s = L t - M t := by
  have hpi := Real.pi_pos
  have hm : ∀ t, ∃ m : ℤ, L t - M t = m * (2 * Real.pi) := fun t ↦ by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (h t)
    exact ⟨m, by rw [hm]; ring⟩
  have hmm : ∀ s t, s ≤ t → L t - M t = L s - M s := fun s t hst ↦
    eq_of_multiples (by positivity) hst (hL.sub hM).continuousOn fun t _ ↦ hm t
  rcases le_total s t with h | h
  · exact (hmm s t h).symm
  · exact hmm t s h
theorem exists_circle_lift (τ : Circle ≃ₜ Circle) :
    ∃ L : ℝ → ℝ, Continuous L ∧ (StrictMono L ∨ StrictAnti L) ∧
      ∀ t, τ (Circle.exp t) = Circle.exp (L t) := by
  have hpi := Real.pi_pos
  obtain ⟨L, hLc, hL⟩ := exists_circle_lift_map
    ⟨fun t ↦ τ (Circle.exp t), τ.continuous.comp Circle.exp.continuous⟩
  have hL' : ∀ t, τ (Circle.exp t) = Circle.exp (L t) := fun t ↦ (hL t).symm
  have hper : ∀ s t, L (s + 2 * Real.pi) - L s = L (t + 2 * Real.pi) - L t := fun s t ↦ by
    have := lift_diff_const (L := fun t ↦ L (t + 2 * Real.pi)) (M := L)
      (hLc.comp (continuous_id.add continuous_const)) hLc (fun t ↦ by
        rw [← hL', ← hL', exp_add_two_pi]) s t
    exact this
  obtain ⟨d, hd⟩ : ∃ d : ℤ, L (0 + 2 * Real.pi) = L 0 + d * (2 * Real.pi) := by
    have h : Circle.exp (L (0 + 2 * Real.pi)) = Circle.exp (L 0) := by
      rw [← hL', ← hL', exp_add_two_pi]
    exact Circle.exp_eq_exp.mp h
  have hstep : ∀ t, L (t + 2 * Real.pi) = L t + d * (2 * Real.pi) := fun t ↦ by
    have := hper t 0
    rw [hd] at this
    linarith
  have hd0 : d ≠ 0 := by
    rintro rfl
    let D : ℝ → ℝ := fun θ ↦ L θ - L (θ + Real.pi)
    have hD : Continuous D := by fun_prop
    have h2 : D Real.pi = - D 0 := by
      have h3 := hstep 0
      simp only [Int.cast_zero, zero_mul, add_zero, zero_add] at h3
      have h4 : Real.pi + Real.pi = 2 * Real.pi := by ring
      simp only [D, h4, h3, zero_add]
      ring
    obtain ⟨θ, hθ⟩ : ∃ θ, D θ = 0 := by
      rcases le_total (D 0) 0 with h | h
      · obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc hpi.le hD.continuousOn
          (show (0 : ℝ) ∈ Icc (D 0) (D Real.pi) from ⟨h, by rw [h2]; linarith⟩)
        exact ⟨θ, hθ⟩
      · obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc' hpi.le hD.continuousOn
          (show (0 : ℝ) ∈ Icc (D Real.pi) (D 0) from ⟨by rw [h2]; linarith, h⟩)
        exact ⟨θ, hθ⟩
    have h5 : L θ = L (θ + Real.pi) := sub_eq_zero.mp hθ
    have h6 : Circle.exp θ = Circle.exp (θ + Real.pi) := τ.injective (by rw [hL', hL', h5])
    have h7 : Circle.exp Real.pi = 1 := by
      have := mul_left_cancel (a := Circle.exp θ) (b := 1) (c := Circle.exp Real.pi) (by
        rw [mul_one, ← Circle.exp_add]; exact h6)
      exact this.symm
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (h7.trans Circle.exp_zero.symm)
    have h8 : (1 : ℝ) = m * 2 := by
      have : Real.pi * 1 = Real.pi * (m * 2) := by linarith
      exact mul_left_cancel₀ hpi.ne' this
    have h9 : (1 : ℤ) = m * 2 := by exact_mod_cast h8
    omega
  have hmul : ∀ (k : ℤ) t, L (t + k * (2 * Real.pi)) = L t + k * d * (2 * Real.pi) := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih =>
      intro t
      have h1 := hstep (t + i * (2 * Real.pi))
      have h2 := ih t
      push_cast at h2 ⊢
      rw [show t + (i + 1) * (2 * Real.pi) = t + i * (2 * Real.pi) + 2 * Real.pi by ring, h1, h2]
      ring
    | pred i ih =>
      intro t
      have := hstep (t + (-(i : ℝ) - 1) * (2 * Real.pi))
      push_cast
      rw [show t + (-(i : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi = t + (-(i : ℝ)) * (2 * Real.pi) by ring] at this
      have h2 := ih t
      push_cast at h2
      linarith
  have hinj : Function.Injective L := fun s t he ↦ by
    have h1 : Circle.exp s = Circle.exp t := τ.injective (by rw [hL', hL', he])
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp h1
    have h2 := hmul k t
    rw [← hk, he] at h2
    have h3 : (k : ℝ) * d * (2 * Real.pi) = 0 := by linarith
    have h4 : (k : ℝ) * d = 0 := by
      rcases mul_eq_zero.mp h3 with h | h
      · exact h
      · exact absurd h (by positivity)
    have h5 : (k : ℝ) = 0 := by
      rcases mul_eq_zero.mp h4 with h | h
      · exact h
      · exact absurd (by exact_mod_cast h) hd0
    rw [hk, h5]
    ring
  exact ⟨L, hLc, hLc.strictMono_of_inj hinj, hL'⟩
theorem strictMono_of_lift_id {F : ℝ → ℝ} (hF : Continuous F)
    (h : ∀ t, Circle.exp (F t) = Circle.exp t) : StrictMono F := by
  intro s t hst
  have := lift_diff_const hF continuous_id h s t
  simp only [id] at this
  linarith
theorem preserves_symm {ψ : Circle ≃ₜ Circle} (hψ : PreservesCircleOrientation ψ) :
    PreservesCircleOrientation ψ.symm := by
  obtain ⟨l, hlc, hlm, hl⟩ := hψ
  obtain ⟨M, hMc, hM, hMe⟩ := exists_circle_lift ψ.symm
  have hcomp : StrictMono (M ∘ l) := strictMono_of_lift_id (hMc.comp hlc) fun t ↦ by
    rw [Function.comp, ← hMe, ← hl]
    simp
  rcases hM with hM | hM
  · exact ⟨M, hMc, hM, hMe⟩
  · exact absurd (hcomp (zero_lt_one)) (not_lt.mpr (hM.comp_strictMono hlm zero_lt_one).le)
theorem preserves_conj (τ : Circle ≃ₜ Circle) {ψ : Circle ≃ₜ Circle}
    (hψ : PreservesCircleOrientation ψ) :
    PreservesCircleOrientation (τ.trans (ψ.trans τ.symm)) := by
  obtain ⟨l, hlc, hlm, hl⟩ := hψ
  obtain ⟨L, hLc, hL, hLe⟩ := exists_circle_lift τ
  obtain ⟨M, hMc, hM, hMe⟩ := exists_circle_lift τ.symm
  have hcomp : StrictMono (M ∘ L) := strictMono_of_lift_id (hMc.comp hLc) fun t ↦ by
    rw [Function.comp, ← hMe, ← hLe]
    simp
  refine ⟨M ∘ l ∘ L, hMc.comp (hlc.comp hLc), ?_, fun t ↦ ?_⟩
  · rcases hL with hL | hL <;> rcases hM with hM | hM
    · exact hM.comp (hlm.comp hL)
    · exact absurd (hcomp zero_lt_one) (not_lt.mpr (hM.comp_strictMono hL zero_lt_one).le)
    · exact absurd (hcomp zero_lt_one) (not_lt.mpr (hM.comp_strictAnti hL zero_lt_one).le)
    · exact hM.comp (hlm.comp_strictAnti hL)
  · simp only [Homeomorph.trans_apply, Function.comp]
    rw [hLe, hl, hMe]
theorem exists_glue {a b a' b' : unitInterval → Circle} (h : IsTwoArcs a b) (h' : IsTwoArcs a' b')
    (hu : range a ∪ range b = univ) (hu' : range a' ∪ range b' = univ) :
    ∃ ψ : Circle ≃ₜ Circle, ∀ r, ψ (a r) = a' r ∧ ψ (b r) = b' r := by
  have key : ∀ {a b a' b' : unitInterval → Circle}, IsTwoArcs a b → IsTwoArcs a' b' →
      ∀ x y, Sum.elim a b x = Sum.elim a b y → Sum.elim a' b' x = Sum.elim a' b' y := by
    intro a b a' b' h h' x y he
    rcases x with s | s <;> rcases y with t | t <;> simp only [Sum.elim_inl, Sum.elim_inr] at he ⊢
    · rw [h.arc_left.2 he]
    · rcases h.meet s t he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h'.zero.symm
      · exact h'.one.symm
    · rcases h.meet t s he.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h'.zero
      · exact h'.one
    · rw [h.arc_right.2 he]
  have hq : ∀ {a b : unitInterval → Circle}, IsTwoArcs a b → range a ∪ range b = univ →
      Topology.IsQuotientMap (Sum.elim a b) ∧ Function.Surjective (Sum.elim a b) := by
    intro a b h hu
    have hc : Continuous (Sum.elim a b) := h.arc_left.1.sumElim h.arc_right.1
    have hs : Function.Surjective (Sum.elim a b) := fun z ↦ by
      have : z ∈ range a ∪ range b := hu ▸ mem_univ z
      rcases this with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨Sum.inl r, rfl⟩
      · exact ⟨Sum.inr r, rfl⟩
    exact ⟨hc.isClosedMap.isQuotientMap hc hs, hs⟩
  obtain ⟨hQ, hS⟩ := hq h hu
  obtain ⟨hQ', hS'⟩ := hq h' hu'
  let f : Circle → Circle := fun z ↦ Sum.elim a' b' (Function.surjInv hS z)
  let f' : Circle → Circle := fun z ↦ Sum.elim a b (Function.surjInv hS' z)
  have hf : ∀ x, f (Sum.elim a b x) = Sum.elim a' b' x := fun x ↦
    key h h' _ _ (Function.surjInv_eq hS _)
  have hf' : ∀ x, f' (Sum.elim a' b' x) = Sum.elim a b x := fun x ↦
    key h' h _ _ (Function.surjInv_eq hS' _)
  have hfc : Continuous f := by
    rw [hQ.continuous_iff]
    have : f ∘ Sum.elim a b = Sum.elim a' b' := funext hf
    rw [this]
    exact h'.arc_left.1.sumElim h'.arc_right.1
  have hfc' : Continuous f' := by
    rw [hQ'.continuous_iff]
    have : f' ∘ Sum.elim a' b' = Sum.elim a b := funext hf'
    rw [this]
    exact h.arc_left.1.sumElim h.arc_right.1
  refine ⟨⟨⟨f, f', fun z ↦ ?_, fun z ↦ ?_⟩, hfc, hfc'⟩, fun r ↦ ⟨hf (Sum.inl r), hf (Sum.inr r)⟩⟩
  · obtain ⟨x, rfl⟩ := hS z
    rw [hf, hf']
  · obtain ⟨x, rfl⟩ := hS' z
    rw [hf', hf]
theorem exists_circle_move (u : Circle) {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * Real.pi)) :
    ∃ ψ : Circle ≃ₜ Circle, PreservesCircleOrientation ψ ∧
      ∀ s ∈ Icc 0 θ, ψ (u * Circle.exp s) = Circle.exp (Real.pi * (s / θ)) := by
  have hpi := Real.pi_pos
  obtain ⟨a, b, hab, ha, hb, hun⟩ := circle_two_arcs' u hθ
  obtain ⟨a', b', hab', ha', hb', hun'⟩ := circle_two_arcs' 1
    (show Real.pi ∈ Ioo 0 (2 * Real.pi) from ⟨hpi, by linarith⟩)
  obtain ⟨ψ, hψ⟩ := exists_glue hab hab' hun hun'
  have hs : ∀ s ∈ Icc 0 θ, ψ (u * Circle.exp s) = Circle.exp (Real.pi * (s / θ)) := fun s hs ↦ by
    have hr : s / θ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hs.1 hθ.1.le, (div_le_one hθ.1).mpr hs.2⟩
    have h1 := (hψ ⟨s / θ, hr⟩).1
    rw [ha, ha'] at h1
    simp only [one_mul] at h1
    rw [show s / θ * θ = s from div_mul_cancel₀ _ hθ.1.ne'] at h1
    rw [h1, mul_comm]
  refine ⟨ψ, ?_, hs⟩
  obtain ⟨L, hLc, hL, hLe⟩ := exists_circle_lift ψ
  rcases hL with hL | hL
  · exact ⟨L, hLc, hL, hLe⟩
  · exfalso
    let α : ℝ := Complex.arg u
    have hα : u = Circle.exp α := (Circle.exp_arg u).symm
    have hconst := fun t (ht : t ∈ Icc 0 θ) ↦ hs t ht
    have hg : (fun s ↦ L (α + s) - Real.pi * (s / θ)) θ = (fun s ↦ L (α + s) - Real.pi * (s / θ)) 0 := by
      have hcont : Continuous fun s ↦ L (α + s) - Real.pi * (s / θ) := by
        have : Continuous fun s ↦ L (α + s) := hLc.comp (continuous_const.add continuous_id)
        fun_prop
      refine eq_of_multiples (c := 2 * Real.pi) (by positivity) hθ.1.le hcont.continuousOn fun t ht ↦ ?_
      have h1 := hs t ht
      rw [hα, ← Circle.exp_add, hLe] at h1
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h1
      exact ⟨m, by rw [hm]; ring⟩
    simp only [add_zero, zero_div, mul_zero, sub_zero] at hg
    have h2 : L (α + θ) < L α := hL (by linarith [hθ.1])
    have h3 : Real.pi * (θ / θ) = Real.pi := by rw [div_self hθ.1.ne', mul_one]
    rw [h3] at hg
    linarith
end GraphMinor.GM19
end
section
namespace GraphMinor.GM07
open Set Topology Classical GraphMinor.Surface GraphMinor.GM11

variable {S : Type} [TopologicalSpace S]
theorem arcComponentsIn_image_homeo {S' : Type} [TopologicalSpace S'] (α : S ≃ₜ S')
    (F : Set S) : arcComponentsIn (α '' F) = (image α) '' arcComponentsIn F := by
  ext C'
  simp only [arcComponentsIn, mem_ofPred_eq, mem_image]
  constructor
  · rintro ⟨hne', hsub', hpc', hmax'⟩
    refine ⟨α.symm '' C', ⟨hne'.image α.symm, ?_, hpc'.image α.symm.continuous, ?_⟩, ?_⟩
    · rintro x ⟨y, hy, rfl⟩
      rcases hsub' hy with ⟨z, hz, rfl⟩
      simpa using hz
    · intro D hDF hDpc hsubD
      have hD' : α '' D = C' := by
        refine hmax' (α '' D) (image_mono hDF) (hDpc.image α.continuous) ?_
        rintro y hy
        have : α.symm y ∈ D := hsubD ⟨y, hy, rfl⟩
        exact ⟨α.symm y, this, α.apply_symm_apply y⟩
      calc
        D = α.symm '' (α '' D) := by ext z; simp
        _ = α.symm '' C' := by rw [hD']
    · ext y
      simp
  · rintro ⟨C, ⟨hne, hsub, hpc, hmax⟩, rfl⟩
    refine ⟨hne.image α, image_mono hsub, hpc.image α.continuous, ?_⟩
    intro D' hD'F hD'pc hsubD'
    have hD : α.symm '' D' = C := by
      refine hmax (α.symm '' D') ?_ (hD'pc.image α.symm.continuous) ?_
      · rintro x ⟨y, hy, rfl⟩
        rcases hD'F hy with ⟨z, hz, rfl⟩
        simpa using hz
      · rintro x hx
        exact ⟨α x, hsubD' ⟨x, hx, rfl⟩, α.symm_apply_apply x⟩
    calc
      D' = α '' (α.symm '' D') := by ext y; simp
      _ = α '' C := by rw [hD]
end GraphMinor.GM07
end
section
namespace GraphMinor.GM19
open Set Function Topology GraphMinor.Surface GraphMinor.Hypergraph GraphMinor.GM11

variable {S : Type} [TopologicalSpace S]
abbrev Drawing (S : Type) [TopologicalSpace S] := Surface.Drawing S
namespace Drawing
def IsCircuitOf [T1Space S] (C G : Drawing S) : Prop :=
  C.IsSubdrawing G ∧ C.IsCircuit
def IsPathOf [T1Space S] (P G : Drawing S) (u v : S) : Prop :=
  P.IsSubdrawing G ∧ P.IsPathBetween u v
end Drawing
namespace Surface.Drawing
end Surface.Drawing
namespace Painting
def regions (Γ : Painting S) : Set (Set S) := componentsIn Γ.Uᶜ
def IsInternal (e : Set S) : Prop := Disjoint e (bd S)
def skU (Γ : Painting S) : Set S :=
  Γ.V ∪ (⋃ e ∈ {e ∈ Γ.E | (tilde e).ncard = 2}, e) ∪
    (⋃ e ∈ {e ∈ Γ.E | (tilde e).ncard = 3}, discBd (closure e))
def toHypergraph (Γ : Painting S) : Hypergraph S (Set S) where
  vertexSet := Γ.V
  edgeSet := Γ.E
  Inc e v := e ∈ Γ.E ∧ v ∈ Γ.V ∧ v ∈ tilde e
  vertex_mem_of_inc _ _ h := h.2.1
  edge_mem_of_inc _ _ h := h.1
  vertexSet_finite := Γ.finite_V
  edgeSet_finite := Γ.finite_edges
def restrict (Γ : Painting S) (Δ : Set S) : Hypergraph S (Set S) where
  vertexSet := Γ.V ∩ Δ
  edgeSet := {e ∈ Γ.E | e ⊆ Δ ∧ tilde e ∩ Γ.V ⊆ Δ}
  Inc e v := (e ∈ Γ.E ∧ e ⊆ Δ ∧ tilde e ∩ Γ.V ⊆ Δ) ∧ v ∈ Γ.V ∧ v ∈ tilde e
  vertex_mem_of_inc _ _ h := ⟨h.2.1, h.1.2.2 ⟨h.2.2, h.2.1⟩⟩
  edge_mem_of_inc _ _ h := h.1
  vertexSet_finite := Γ.finite_V.subset inter_subset_left
  edgeSet_finite := Γ.finite_edges.subset fun _ he ↦ he.1
end Painting
def DirAgrees (s : Set S) (γs : List S) (e : Set S) (γe : List S) : Prop :=
  ∃ (f : Icc (0 : ℝ) 1 ≃ₜ closure s) (t₁ t₂ : Icc (0 : ℝ) 1),
    t₁ < t₂ ∧ e ⊆ s ∧
    γs.head? = some (f ⟨0, left_mem_Icc.mpr zero_le_one⟩).1 ∧
    γs.getLast? = some (f ⟨1, right_mem_Icc.mpr zero_le_one⟩).1 ∧
    γe.head? = some (f t₁).1 ∧
    γe.getLast? = some (f t₂).1
structure Frame (S : Type) [TopologicalSpace S] where
  V : Set S
  γ : Set S → List S
  isLong : Set S → Prop
  V_subset : V ⊆ bd S
  finite_V : V.Finite
  finite_sides : (arcComponentsIn (bd S \ V)).Finite
  side_shape : ∀ s ∈ arcComponentsIn (bd S \ V),
    (tilde s).ncard = 2 ∧ (tilde s).Finite ∧ IsLine (closure s) ∧ lineEnds (closure s) = tilde s
  γ_nodup : ∀ s ∈ arcComponentsIn (bd S \ V), (γ s).Nodup
  γ_set : ∀ s ∈ arcComponentsIn (bd S \ V), {v | v ∈ γ s} = tilde s
  long_disjoint : ∀ s₁ ∈ arcComponentsIn (bd S \ V), ∀ s₂ ∈ arcComponentsIn (bd S \ V),
    s₁ ≠ s₂ → isLong s₁ → isLong s₂ → Disjoint (tilde s₁) (tilde s₂)
namespace Frame
def sides (Φ : Frame S) : Set (Set S) := arcComponentsIn (bd S \ Φ.V)
def longSides (Φ : Frame S) : Set (Set S) := {s ∈ Φ.sides | Φ.isLong s}
def shortSides (Φ : Frame S) : Set (Set S) := {s ∈ Φ.sides | ¬ Φ.isLong s}
end Frame
structure Painting.Fits (Γ : Painting S) (Φ : Frame S) : Prop where
  V_subset : Φ.V ⊆ Γ.V
  short_sides : Φ.shortSides ⊆ Γ.E
  border_dir : ∀ e ∈ Γ.E, Painting.IsBorder e → ∀ s ∈ Φ.sides, e ⊆ s →
    DirAgrees s (Φ.γ s) e (Γ.γ e)
  internally_three_connected : Γ.IsInternallyThreeConnected
  size_three_region : ∀ e ∈ Γ.E, (tilde e).ncard = 3 → ∀ r ∈ Γ.regions,
    3 ≤ (closure r ∩ Γ.V).ncard → ∀ f ∈ componentsIn (e ∩ closure r),
      (closure f ∩ bd S).Nonempty
def BordersSide (e s : Set S) : Prop := Painting.IsBorder e ∧ e ⊆ s
def RespectsFrame (Φ : Frame S) (Γ : Painting S) (σe : Set S → Set S) : Prop :=
  ∀ e ∈ Γ.E, Painting.IsBorder e →
    Painting.IsBorder (σe e) ∧ ∀ s ∈ Φ.sides, e ⊆ s ↔ σe e ⊆ s
structure QuasiOrder (α : Type) where
  E : Set α
  le : α → α → Prop
  refl : ∀ x ∈ E, le x x
  trans : ∀ x ∈ E, ∀ y ∈ E, ∀ z ∈ E, le x y → le y z → le x z
namespace QuasiOrder
variable {α : Type}
def IsWQO (Ω : QuasiOrder α) : Prop :=
  ∀ f : ℕ → α, (∀ i, f i ∈ Ω.E) → ∃ i j, i < j ∧ Ω.le (f i) (f j)
structure IsSubIdeal (Ω' Ω : QuasiOrder α) : Prop where
  E_subset : Ω'.E ⊆ Ω.E
  downward_closed : ∀ x' ∈ Ω'.E, ∀ x ∈ Ω.E, Ω.le x x' → x ∈ Ω'.E
  le_iff : ∀ x₁ ∈ Ω'.E, ∀ x₂ ∈ Ω'.E, Ω'.le x₁ x₂ ↔ Ω.le x₁ x₂
def IsStrictSubIdeal (Ω' Ω : QuasiOrder α) : Prop :=
  IsSubIdeal Ω' Ω ∧ Ω'.E ≠ Ω.E
end QuasiOrder
structure ColourScheme (S : Type) [TopologicalSpace S] (α : Type) where
  isSurface : IsSurface S
  connected : ConnectedSpace S
  Φ : Frame S
  Ω2 : QuasiOrder α
  Ω3 : QuasiOrder α
  ΩS : Set S → QuasiOrder α
  shortElem : Set S → α
  isWQO_2 : Ω2.IsWQO
  isWQO_3 : Ω3.IsWQO
  isWQO_S : ∀ s ∈ Φ.sides, (ΩS s).IsWQO
  short_singleton : ∀ s ∈ Φ.shortSides, (ΩS s).E = {shortElem s}
structure ColouredPainting {α : Type} (χ : ColourScheme S α) where
  Γ : Painting S
  φ : Set S → α
  fits : Γ.Fits χ.Φ
  internal_2_mem : ∀ e ∈ Γ.E, Painting.IsInternal e → (tilde e).ncard = 2 → φ e ∈ χ.Ω2.E
  internal_3_mem : ∀ e ∈ Γ.E, Painting.IsInternal e → (tilde e).ncard = 3 → φ e ∈ χ.Ω3.E
  border_mem : ∀ e ∈ Γ.E, ∀ s ∈ χ.Φ.sides, BordersSide e s → φ e ∈ (χ.ΩS s).E
structure IsColouredInflation {α : Type} (χ : ColourScheme S α)
    (P P' : ColouredPainting χ) (σv : S → Set S) (σe : Set S → Set S) : Prop where
  isInflation : IsInflation P.Γ P'.Γ σv σe
  respects : RespectsFrame χ.Φ P.Γ σe
  le_internal_2 : ∀ e ∈ P.Γ.E, Painting.IsInternal e → (tilde e).ncard = 2 →
    χ.Ω2.le (P.φ e) (P'.φ (σe e))
  le_internal_3 : ∀ e ∈ P.Γ.E, Painting.IsInternal e → (tilde e).ncard = 3 →
    χ.Ω3.le (P.φ e) (P'.φ (σe e))
  le_border : ∀ e ∈ P.Γ.E, ∀ s ∈ χ.Φ.sides, BordersSide e s →
    (χ.ΩS s).le (P.φ e) (P'.φ (σe e))
structure IsColouredLinearInflation {α : Type} (χ : ColourScheme S α)
    (P P' : ColouredPainting χ) (σv : S → Set S) (σe : Set S → Set S) : Prop
    extends IsColouredInflation χ P P' σv σe where
  isLinear : IsLinearInflation P.Γ P'.Γ σv σe
def IsBadSequence {α : Type} (χ : ColourScheme S α) (P : ℕ → ColouredPainting χ) : Prop :=
  ∀ i j, i < j → ¬ ∃ σv σe, IsColouredLinearInflation χ (P i) (P j) σv σe
def ColourScheme.IsBad {α : Type} (χ : ColourScheme S α) : Prop :=
  ∃ P : ℕ → ColouredPainting χ, IsBadSequence χ P
structure IsCappedSurface (S : Type) [TopologicalSpace S]
    (Shat : Type) [TopologicalSpace Shat] where
  isSurface : IsSurface Shat
  connected : ConnectedSpace Shat
  bd_empty : bd Shat = ∅
  emb : S → Shat
  isEmbedding : Topology.IsEmbedding emb
  cuffDisc : Set S → Set Shat
  cuffDisc_closedDisc : ∀ Θ ∈ cuffs S, IsClosedDisc (closure (cuffDisc Θ))
  cuffDisc_bd : ∀ Θ ∈ cuffs S, discBd (closure (cuffDisc Θ)) = emb '' Θ
  cuffDisc_disjoint : ∀ Θ₁ ∈ cuffs S, ∀ Θ₂ ∈ cuffs S, Θ₁ ≠ Θ₂ →
    Disjoint (closure (cuffDisc Θ₁)) (closure (cuffDisc Θ₂))
  compl_eq : (range emb)ᶜ = ⋃ Θ ∈ cuffs S, cuffDisc Θ
def CircleCyclic (a b c : Circle) : Prop :=
  ∃ s t : ℝ, 0 < s ∧ s < t ∧ t < 2 * Real.pi ∧ b = a * Circle.exp s ∧ c = a * Circle.exp t
structure SurfaceOrientation (S : Type) [TopologicalSpace S] where
  pos : Set S → S → S → S → Prop
  isDirection : ∀ Δ : Set S, IsClosedDisc Δ → ∃ φ : Circle → S,
    Continuous φ ∧ Function.Injective φ ∧ range φ = discBd Δ ∧
      ∀ a b c : Circle, a ≠ b → b ≠ c → a ≠ c → (pos Δ (φ a) (φ b) (φ c) ↔ CircleCyclic a b c)
  agree : ∀ Δ₁ Δ₂ : Set S, IsClosedDisc Δ₁ → IsClosedDisc Δ₂ → Δ₁ ⊆ Δ₂ → ∀ a b c : S,
    a ∈ discBd Δ₁ ∩ discBd Δ₂ → b ∈ discBd Δ₁ ∩ discBd Δ₂ → c ∈ discBd Δ₁ ∩ discBd Δ₂ →
    a ≠ b → b ≠ c → a ≠ c → (pos Δ₁ a b c ↔ pos Δ₂ a b c)
def SurfaceOrientation.IsPreservedBy (ω : SurfaceOrientation S) (f : S ≃ₜ S) : Prop :=
  ∀ Δ : Set S, IsClosedDisc Δ → ∀ a b c : S, a ∈ discBd Δ → b ∈ discBd Δ → c ∈ discBd Δ →
    a ≠ b → b ≠ c → a ≠ c → (ω.pos (f '' Δ) (f a) (f b) (f c) ↔ ω.pos Δ a b c)
def IsOrientableSurface (S : Type) [TopologicalSpace S] : Prop :=
  Nonempty (SurfaceOrientation S)
def IsSimilarlyOriented {α : Type} (χ : ColourScheme S α)
    (P : ℕ → ColouredPainting χ) : Prop :=
  ¬ IsOrientableSurface S ∨
    ∃ ω : SurfaceOrientation S,
      ∀ i, ∀ e ∈ (P i).Γ.E, (tilde e).ncard = 3 → ∀ a b c : S, (P i).Γ.γ e = [a, b, c] →
        ω.pos (closure e) a b c
def ColourScheme.IsOrientedlyBad {α : Type} (χ : ColourScheme S α) : Prop :=
  ∃ P : ℕ → ColouredPainting χ, IsBadSequence χ P ∧ IsSimilarlyOriented χ P
noncomputable def numCuffs (S : Type) [TopologicalSpace S] : ℕ := (cuffs S).ncard
def ColourScheme.IsRefinement {S₁ S₂ : Type} [TopologicalSpace S₁] [TopologicalSpace S₂]
    {α : Type} (χ' : ColourScheme S₁ α) (χ : ColourScheme S₂ α) : Prop :=
  Nonempty (S₁ ≃ₜ S₂) ∧ χ'.Ω2 = χ.Ω2 ∧ χ'.Ω3 = χ.Ω3 ∧
    ∃ f : Set S₁ → Set S₂,
      MapsTo f χ'.Φ.longSides χ.Φ.longSides ∧
      (∀ R ∈ χ'.Φ.longSides, (χ'.ΩS R).IsSubIdeal (χ.ΩS (f R))) ∧
      (∀ R₁ ∈ χ'.Φ.longSides, ∀ R₂ ∈ χ'.Φ.longSides, R₁ ≠ R₂ → f R₁ = f R₂ →
        (χ'.ΩS R₁).IsStrictSubIdeal (χ.ΩS (f R₁))) ∧
      ((∀ s ∈ χ.Φ.longSides, ∃ R ∈ χ'.Φ.longSides, f R = s ∧ (χ'.ΩS R).E = (χ.ΩS s).E) →
        χ'.Φ.shortSides.ncard < χ.Φ.shortSides.ncard)
def ConditionS1 (Shat : Type) [TopologicalSpace Shat] : Prop :=
  ∀ (S' Shat' : Type) [TopologicalSpace S'] [TopologicalSpace Shat'] (β : Type)
    (χ' : ColourScheme S' β), Nonempty (IsCappedSurface S' Shat') →
    IsSimplerThan Shat' Shat → ¬ χ'.IsBad
def ConditionS2 {Shat : Type} [TopologicalSpace Shat] {α : Type} (χ : ColourScheme S α)
    (_ : IsCappedSurface S Shat) : Prop :=
  ∀ (S' Shat' : Type) [TopologicalSpace S'] [TopologicalSpace Shat']
    (χ' : ColourScheme S' α), Nonempty (IsCappedSurface S' Shat') → Nonempty (Shat' ≃ₜ Shat) →
    χ'.Ω3.IsSubIdeal χ.Ω3 → χ'.Ω2.IsSubIdeal χ.Ω2 →
    (χ'.Ω3.IsStrictSubIdeal χ.Ω3 ∨ χ'.Ω2.IsStrictSubIdeal χ.Ω2) →
    ¬ χ'.IsOrientedlyBad
def ConditionS3 {Shat : Type} [TopologicalSpace Shat] {α : Type} (χ : ColourScheme S α)
    (_ : IsCappedSurface S Shat) : Prop :=
  ∀ (S' Shat' : Type) [TopologicalSpace S'] [TopologicalSpace Shat']
    (χ' : ColourScheme S' α), Nonempty (IsCappedSurface S' Shat') → Nonempty (Shat' ≃ₜ Shat) →
    χ'.Ω2 = χ.Ω2 → χ'.Ω3 = χ.Ω3 → numCuffs S' < numCuffs S →
    ¬ χ'.IsOrientedlyBad
def ConditionS4 {α : Type} (χ : ColourScheme S α) : Prop :=
  ∀ (S' : Type) [TopologicalSpace S'] (χ' : ColourScheme S' α),
    χ'.IsRefinement χ → ¬ χ'.IsOrientedlyBad
structure IsFramePreservingHomeo (Φ : Frame S) (f : S ≃ₜ S) : Prop where
  fix_V : ∀ v ∈ Φ.V, f v = v
  preserve_sides : ∀ s ∈ Φ.sides, f '' s = s
  preserves_orientation : ∀ ω : SurfaceOrientation S, ω.IsPreservedBy f
structure IsFeature (Φ : Frame S) (K : Drawing S) : Prop where
  no_border_edges : ∀ e ∈ K.E, Disjoint e (bd S)
  no_isolated_vertices : ∀ v ∈ K.V, ∃ e ∈ K.E, v ∈ tilde e
  disjoint_short_sides : ∀ s ∈ Φ.shortSides, Disjoint K.U s
def FeatureEquiv (Φ : Frame S) (K₁ K₂ : Drawing S) : Prop :=
  ∃ f : S ≃ₜ S, IsFramePreservingHomeo Φ f ∧ f '' K₁.U = K₂.U ∧ f '' K₁.V = K₂.V
def Painting.hatU {Shat : Type} [TopologicalSpace Shat] (cap : IsCappedSurface S Shat)
    (Γ : Painting S) : Set Shat :=
  cap.emb '' Γ.U
def Painting.hatV {Shat : Type} [TopologicalSpace Shat] (cap : IsCappedSurface S Shat)
    (Γ : Painting S) : Set Shat :=
  cap.emb '' Γ.V
def Painting.hatRegions {Shat : Type} [TopologicalSpace Shat] (cap : IsCappedSurface S Shat)
    (Γ : Painting S) : Set (Set Shat) :=
  componentsIn (Γ.hatU cap)ᶜ
def IsPreRadial {Shat : Type} [TopologicalSpace Shat] (U V : Set Shat) (G : Drawing Shat) :
    Prop :=
  U ∩ G.U = V ∧
  V ⊆ G.V ∧
  (∀ r ∈ componentsIn Uᶜ, ∃! w, w ∈ r ∧ w ∈ G.V) ∧
  (∀ w ∈ G.V \ V, ∃ r ∈ componentsIn Uᶜ, w ∈ r) ∧
  (∀ e ∈ G.E, ∃ v ∈ V, ∃ w ∈ G.V \ V, closure e ∩ G.V = {v, w}) ∧
  (∀ e ∈ G.E, ∀ f ∈ G.E, e ≠ f → ∀ v ∈ V, ∀ r ∈ componentsIn Uᶜ, ∀ w ∈ r ∩ G.V,
    closure e ∩ G.V = {v, w} → closure f ∩ G.V = {v, w} →
    ¬ ∃ Δ : Set Shat, IsClosedDisc Δ ∧ Δ ⊆ r ∪ {v} ∧ subBd Δ = closure e ∪ closure f)
structure RadialDrawing {Shat : Type} [TopologicalSpace Shat]
    (cap : IsCappedSurface S Shat) (Γ : Painting S) where
  G : Drawing Shat
  isPreRadial : IsPreRadial (Γ.hatU cap) (Γ.hatV cap) G
  maximal : ∀ G' : Drawing Shat, IsPreRadial (Γ.hatU cap) (Γ.hatV cap) G' →
    G.IsSubdrawing G' → G'.IsSubdrawing G
namespace RadialDrawing
variable {Shat : Type} [TopologicalSpace Shat]
  {cap : IsCappedSurface S Shat} {Γ : Painting S}
def Rstar (rad : RadialDrawing cap Γ) : Set Shat := rad.G.V \ Γ.hatV cap
def regionOf (_ : RadialDrawing cap Γ) (x : Shat) : Set Shat :=
  connectedComponentIn (Γ.hatU cap)ᶜ x
def poles (rad : RadialDrawing cap Γ) : Set Shat :=
  {w ∈ rad.Rstar | ¬ rad.regionOf w ⊆ range cap.emb}
def atomOf (rad : RadialDrawing cap Γ) (x : Shat) : Set Shat :=
  open Classical in if x ∈ Γ.hatV cap then {x} else rad.regionOf x
end RadialDrawing
noncomputable def Painting.dist {Shat : Type} [TopologicalSpace Shat] [T2Space Shat]
    {cap : IsCappedSurface S Shat} {Γ : Painting S} (rad : RadialDrawing cap Γ) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ (F : Drawing Shat) (p₁ p₂ : Shat),
    p₁ ∈ rad.poles ∧ p₂ ∈ rad.poles ∧ p₁ ≠ p₂ ∧
    F.IsPathOf rad.G p₁ p₂ ∧ n = (F.E.ncard / 2 : ℕ)}
noncomputable def Painting.rep {Shat : Type} [TopologicalSpace Shat] [T2Space Shat]
    {cap : IsCappedSurface S Shat} {Γ : Painting S} (rad : RadialDrawing cap Γ) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ F : Drawing Shat,
    F.IsCircuitOf rad.G ∧ ¬ IsNullHomotopicOArc F.U ∧ n = (F.E.ncard / 2 : ℕ)}
namespace Surface.Drawing
end Surface.Drawing
noncomputable def tangleRep {Shat : Type} [TopologicalSpace Shat] [T2Space Shat]
    {cap : IsCappedSurface S Shat} {Γ : Painting S} (rad : RadialDrawing cap Γ) (ord : ℕ)
    (𝒯 : Set (Hypergraph S (Set S) × Hypergraph S (Set S))) : ℕ :=
  sSup {k : ℕ | k ≤ ord ∧ ∀ F : Drawing Shat, F.IsCircuitOf rad.G → F.E.ncard < 2 * k →
    ∃ Δ : Set Shat, IsClosedDisc Δ ∧ discBd Δ = F.U ∧
      (Γ.restrict (cap.emb ⁻¹' Δ), Γ.restrict (cap.emb ⁻¹' closure Δᶜ)) ∈ 𝒯}
def IsInsOf {Shat : Type} [TopologicalSpace Shat] [T2Space Shat]
    {cap : IsCappedSurface S Shat} {Γ : Painting S} (rad : RadialDrawing cap Γ) (ord : ℕ)
    (𝒯 : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (F : Drawing Shat) (Δ : Set Shat) : Prop :=
  F.IsCircuitOf rad.G ∧ F.E.ncard < 2 * tangleRep rad ord 𝒯 ∧ IsClosedDisc Δ ∧ discBd Δ = F.U ∧
    (Γ.restrict (cap.emb ⁻¹' Δ), Γ.restrict (cap.emb ⁻¹' closure Δᶜ)) ∈ 𝒯
structure ClosedWalkIns {Shat : Type} [TopologicalSpace Shat] [T2Space Shat]
    {cap : IsCappedSurface S Shat} {Γ : Painting S} (rad : RadialDrawing cap Γ) (ord : ℕ)
    (𝒯 : Set (Hypergraph S (Set S) × Hypergraph S (Set S))) where
  base : Shat
  walk : GraphWalk rad.G.toGraph base base
  sub : Drawing Shat
  halfLen : ℕ
  ins : Set Shat
  sub_eq : sub = walkDrawing rad.G walk
  walk_len : walk.length = 2 * halfLen
  halfLen_lt : halfLen < tangleRep rad ord 𝒯
  ins_eq : ins = sub.U ∪ ⋃ (F : Drawing Shat) (_ : F.IsSubdrawing sub)
    (Δ : Set Shat) (_ : IsInsOf rad ord 𝒯 F Δ), Δ
noncomputable def tangleMetric {Shat : Type} [TopologicalSpace Shat] [T2Space Shat]
    {cap : IsCappedSurface S Shat} {Γ : Painting S} (rad : RadialDrawing cap Γ) (ord : ℕ)
    (𝒯 : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (a b : Set Shat) : ℕ :=
  open Classical in
  if a = b then 0
  else if ∃ W : ClosedWalkIns rad ord 𝒯, (a ∩ W.ins).Nonempty ∧ (b ∩ W.ins).Nonempty then
    sInf {k : ℕ | ∃ W : ClosedWalkIns rad ord 𝒯,
      (a ∩ W.ins).Nonempty ∧ (b ∩ W.ins).Nonempty ∧ W.halfLen = k}
  else tangleRep rad ord 𝒯
def Painting.IsSkEdgeIn (Γ : Painting S) (f c : Set S) : Prop :=
  c ∈ Γ.E ∧ (((tilde c).ncard = 2 ∧ f = c) ∨
    ((tilde c).ncard = 3 ∧ f ∈ arcComponentsIn (discBd (closure c) \ tilde c)))
def RadialDrawing.Splits {Shat : Type} [TopologicalSpace Shat]
    {cap : IsCappedSurface S Shat} {Γ : Painting S} (rad : RadialDrawing cap Γ)
    (A B : Hypergraph S (Set S)) (e : Set Shat) : Prop :=
  ∃ (v : S) (w : Shat), v ∈ Γ.V ∧ w ∈ rad.Rstar ∧ closure e ∩ rad.G.V = {cap.emb v, w} ∧
    ∃ f₁ f₂ c₁ c₂ : Set S, f₁ ≠ f₂ ∧ Γ.IsSkEdgeIn f₁ c₁ ∧ Γ.IsSkEdgeIn f₂ c₂ ∧
      v ∈ tilde f₁ ∧ v ∈ tilde f₂ ∧
      cap.emb '' f₁ ⊆ frontier (rad.regionOf w) ∧ cap.emb '' f₂ ⊆ frontier (rad.regionOf w) ∧
      ((c₁ ∈ A.edgeSet ∧ c₂ ∈ B.edgeSet) ∨ (c₁ ∈ B.edgeSet ∧ c₂ ∈ A.edgeSet))
structure TieBreaker {Shat : Type} [TopologicalSpace Shat]
    {cap : IsCappedSurface S Shat} {Γ : Painting S} (rad : RadialDrawing cap Γ) where
  wtE : Set Shat → ℝ
  wtV : S → ℝ
  wtE_pos : ∀ e ∈ rad.G.E, 0 < wtE e
  wtV_pos : ∀ v ∈ Γ.V, 0 < wtV v
  rationally_independent : ∀ (α : Set Shat → ℚ) (β : S → ℚ),
    ∑ᶠ e ∈ rad.G.E, (α e : ℝ) * wtE e = ∑ᶠ v ∈ Γ.V, (β v : ℝ) * wtV v →
    (∀ e ∈ rad.G.E, α e = 0) ∧ (∀ v ∈ Γ.V, β v = 0)
  cuff_lt_internal : ∀ e ∈ rad.G.E, ∀ f ∈ rad.G.E,
    Disjoint e (range cap.emb) → f ⊆ range cap.emb → wtE e < wtE f
namespace TieBreaker
variable {Shat : Type} [TopologicalSpace Shat]
  {cap : IsCappedSurface S Shat} {Γ : Painting S} {rad : RadialDrawing cap Γ}
noncomputable def N1 (_ : TieBreaker rad) (sep : Hypergraph S (Set S) × Hypergraph S (Set S)) :
    ℕ :=
  separationOrder sep.1 sep.2
noncomputable def N2 (tb : TieBreaker rad) (sep : Hypergraph S (Set S) × Hypergraph S (Set S)) :
    ℝ :=
  ∑ᶠ e ∈ {e ∈ rad.G.E | rad.Splits sep.1 sep.2 e}, tb.wtE e
noncomputable def N3 (tb : TieBreaker rad) (sep : Hypergraph S (Set S) × Hypergraph S (Set S)) :
    ℝ :=
  ∑ᶠ v ∈ (sep.1 ∩ sep.2).vertexSet, tb.wtV v
noncomputable def lambdaOrder (tb : TieBreaker rad)
    (sep : Hypergraph S (Set S) × Hypergraph S (Set S)) : ℕ ×ₗ ℝ ×ₗ ℝ :=
  toLex (tb.N1 sep, toLex (tb.N2 sep, tb.N3 sep))
end TieBreaker
structure Arm (Γ : Painting S) where
  minus : Hypergraph S (Set S)
  compl : Hypergraph S (Set S)
  isSeparation : Γ.toHypergraph.IsSeparation minus compl
  π : List S
  π_nodup : π.Nodup
  π_set : {v | v ∈ π} = (minus ∩ compl).vertexSet
namespace Arm
variable {Γ : Painting S}
def sep (A : Arm Γ) : Hypergraph S (Set S) × Hypergraph S (Set S) := (A.minus, A.compl)
def V (A : Arm Γ) : Set S := A.minus.vertexSet
noncomputable def order (A : Arm Γ) : ℕ := separationOrder A.minus A.compl
end Arm
structure RootedLocation (Γ : Painting S) where
  arms : Set (Arm Γ)
  finite_arms : arms.Finite
  disjoint_arms : ∀ A₁ ∈ arms, ∀ A₂ ∈ arms, A₁ ≠ A₂ → A₁.minus ≤ A₂.compl
namespace RootedLocation
variable {Γ : Painting S}
noncomputable def ord (L : RootedLocation Γ) : ℕ :=
  sSup (Arm.order '' L.arms)
def seps (L : RootedLocation Γ) : Set (Hypergraph S (Set S) × Hypergraph S (Set S)) :=
  Arm.sep '' L.arms
structure Isolates {Shat : Type} [TopologicalSpace Shat]
    {cap : IsCappedSurface S Shat} {rad : RadialDrawing cap Γ}
    (tb : TieBreaker rad) (L : RootedLocation Γ) (θ ord : ℕ)
    (𝒯 : Set (Hypergraph S (Set S) × Hypergraph S (Set S))) : Prop where
  seps_subset : L.seps ⊆ 𝒯
  ord_lt : L.ord < θ
  le_ord : θ ≤ ord
  distinction_le : ∀ A ∈ L.arms, ∀ (ord' : ℕ)
    (𝒯' : Set (Hypergraph S (Set S) × Hypergraph S (Set S))),
    GM10.IsTangle Γ.toHypergraph ord' 𝒯' → θ ≤ ord' → A.sep.swap ∈ 𝒯' →
    ∀ C D : Hypergraph S (Set S),
      GM10.IsDistinction tb.lambdaOrder 𝒯 𝒯' C D → C ≤ A.minus ∧ A.compl ≤ D
end RootedLocation
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface

def Theorem41Statement : Prop :=
  ∀ (S Shat : Type) [TopologicalSpace S] [TopologicalSpace Shat] (β : Type) [Infinite β]
    (cap : IsCappedSurface S Shat) (χ : ColourScheme S β),
    ConditionS1 Shat → ConditionS2 χ cap → ConditionS3 χ cap → ConditionS4 χ →
    ¬ χ.IsOrientedlyBad
def Theorem55Statement : Prop :=
  ∀ (S Shat : Type) [TopologicalSpace S] [T2Space S] [TopologicalSpace Shat] [T2Space Shat]
    (β : Type) [Infinite β] (cap : IsCappedSurface S Shat) (χ : ColourScheme S β),
    ConditionS1 Shat → ConditionS3 χ cap →
    ∀ P : ℕ → ColouredPainting χ, IsBadSequence χ P → IsSimilarlyOriented χ P →
    ∀ (rad : ∀ i, RadialDrawing cap (P i).Γ) (n : ℕ), ∃ h, ∀ i ≥ h, (n : ℕ∞) < Painting.rep (rad i)
def Theorem62Statement : Prop :=
  ∀ (S Shat : Type) [TopologicalSpace S] [T2Space S] [TopologicalSpace Shat] [T2Space Shat]
    (cap : IsCappedSurface S Shat), IsSurface S → ∃ n : ℕ, ∀ (Φ : Frame S) (Γ₁ Γ₂ : Painting S)
    (rad : RadialDrawing cap Γ₁), Γ₁.Fits Φ → Γ₂.Fits Φ → (n : ℕ∞) ≤ Painting.rep rad →
    ∀ σv σe, IsInflation Γ₁ Γ₂ σv σe → RespectsFrame Φ Γ₁ σe →
      ∃ σv', IsLinearInflation Γ₁ Γ₂ σv' σe ∧ ∀ v ∈ Γ₁.V, σv v ⊆ σv' v
end GraphMinor.GM19
end
section
namespace GraphMinor.Surface
open Set Topology

theorem IsClosedSurface.isSurface {S : Type} [TopologicalSpace S] (h : IsClosedSurface S) :
    IsSurface S :=
  ⟨h.1, h.2.1, fun x => (h.2.2 x).isManifoldPoint⟩
end GraphMinor.Surface
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface

variable {S : Type} [TopologicalSpace S]
theorem isPreconnected_ball_sdiff (c : EuclideanPlane) {δ : ℝ} (hδ : 0 < δ) :
    IsPreconnected (Metric.ball c δ \ {c}) := by
  have hrank : 1 < Module.rank ℝ EuclideanPlane := by
    apply Module.lt_rank_of_lt_finrank
    simp
  have hsph : IsPreconnected (Metric.sphere (0 : EuclideanPlane) 1) := isPreconnected_sphere hrank 0 1
  have hprod : IsPreconnected (Ioo (0 : ℝ) δ ×ˢ Metric.sphere (0 : EuclideanPlane) 1) :=
    isPreconnected_Ioo.prod hsph
  have hEq : Metric.ball c δ \ {c} =
      (fun q : ℝ × EuclideanPlane => c + q.1 • q.2) ''
        (Ioo (0 : ℝ) δ ×ˢ Metric.sphere (0 : EuclideanPlane) 1) := by
    ext x
    constructor
    · rintro ⟨hx, hxc⟩
      have hd : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxc)
      refine ⟨(‖x - c‖, ‖x - c‖⁻¹ • (x - c)), ⟨⟨hd, ?_⟩, ?_⟩, ?_⟩
      · simpa [dist_eq_norm] using hx
      · simp [norm_smul, hd.ne']
      · simp [smul_smul, hd.ne']
    · rintro ⟨⟨r, w⟩, ⟨⟨hr₀, hr₁⟩, hw⟩, rfl⟩
      have hw' : ‖w‖ = 1 := by simpa using hw
      refine ⟨?_, ?_⟩
      · simp [dist_eq_norm, norm_smul, hw', abs_of_pos hr₀, hr₁]
      · intro h
        have h₁ : r • w = 0 := by simpa using h
        rcases smul_eq_zero.mp h₁ with h₂ | h₂
        · exact hr₀.ne' h₂
        · simp [h₂] at hw'
  rw [hEq]
  exact hprod.image _ (by fun_prop)
theorem exists_punctured_nbhd (hS : IsClosedSurface S) {O : Set S} (hO : IsOpen O) {x : S}
    (hx : x ∈ O) :
    ∃ Z : Set S, IsOpen Z ∧ x ∈ Z ∧ Z ⊆ O ∧ IsPreconnected (Z \ {x}) ∧ x ∈ closure (Z \ {x}) := by
  obtain ⟨V, hV, hxV, ⟨h⟩⟩ := hS.2.2 x
  let T : OpenUnitDisc → S := fun y => (h.symm y).1
  have hT : Continuous T := continuous_subtype_val.comp h.symm.continuous
  have hTinj : Function.Injective T := fun p q hpq => h.symm.injective (Subtype.ext hpq)
  have hTopen : IsOpenMap T := hV.isOpenEmbedding_subtypeVal.isOpenMap.comp h.symm.isOpenMap
  let c : OpenUnitDisc := h ⟨x, hxV⟩
  have hTc : T c = x := by simp [T, c]
  let P : Set OpenUnitDisc := T ⁻¹' O
  have hP : IsOpen P := hO.preimage hT
  have hP' : IsOpen (Subtype.val '' P : Set EuclideanPlane) :=
    Metric.isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap _ hP
  have hcP : (c : EuclideanPlane) ∈ (Subtype.val '' P : Set EuclideanPlane) :=
    ⟨c, by simpa [P, hTc] using hx, rfl⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hP' _ hcP
  have hsub : Metric.ball (c : EuclideanPlane) δ ⊆ OpenUnitDisc := by
    intro y hy
    obtain ⟨z, -, rfl⟩ := hball hy
    exact z.2
  let B : Set OpenUnitDisc := Subtype.val ⁻¹' Metric.ball (c : EuclideanPlane) δ
  have hdiff : T '' B \ {x} = T '' (Subtype.val ⁻¹' (Metric.ball (c : EuclideanPlane) δ \ {(c : EuclideanPlane)})) := by
    ext q
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hne⟩
      refine ⟨y, ⟨hy, fun hyc => hne ?_⟩, rfl⟩
      have : y = c := Subtype.ext hyc
      rw [this, hTc]
      rfl
    · rintro ⟨y, ⟨hy, hne⟩, rfl⟩
      refine ⟨⟨y, hy, rfl⟩, fun hq => hne ?_⟩
      have : y = c := hTinj (hq.trans hTc.symm)
      rw [this]
      rfl
  refine ⟨T '' B, hTopen _ (Metric.isOpen_ball.preimage continuous_subtype_val),
    ⟨c, by simp [B, hδ], hTc⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzy⟩ := hball hy
    have : z = y := Subtype.ext hzy
    exact this ▸ hz
  · rw [hdiff]
    refine IsPreconnected.image ?_ _ hT.continuousOn
    refine (IsInducing.subtypeVal :
      IsInducing (Subtype.val : OpenUnitDisc → EuclideanPlane)).isPreconnected_image.mp ?_
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr (sdiff_subset.trans hsub)]
    exact isPreconnected_ball_sdiff _ hδ
  · rw [hdiff, ← hTc]
    refine image_closure_subset_closure_image hT ⟨c, ?_, rfl⟩
    rw [closure_subtype, Subtype.image_preimage_coe, inter_eq_right.mpr (sdiff_subset.trans hsub)]
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    have hr : 0 < min ε δ / 2 := by positivity
    obtain ⟨b, hb⟩ := (NormedSpace.sphere_nonempty (x := (c : EuclideanPlane))).mpr hr.le
    have hbd : dist b (c : EuclideanPlane) = min ε δ / 2 := hb
    have hlt₁ : min ε δ / 2 < δ := by
      have := min_le_right ε δ
      linarith
    have hlt₂ : min ε δ / 2 < ε := by
      have := min_le_left ε δ
      linarith
    refine ⟨b, ⟨by simpa [Metric.mem_ball, hbd] using hlt₁, ?_⟩, ?_⟩
    · intro hbc
      rw [mem_singleton_iff.mp hbc, dist_self] at hbd
      linarith
    · rw [dist_comm, hbd]
      exact hlt₂
theorem isPreconnected_compl_finite (hS : IsClosedSurface S) [PreconnectedSpace S] {F : Set S}
    (hF : F.Finite) : IsPreconnected Fᶜ := by
  have : T2Space S := hS.2.1
  have : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  induction F, hF using Set.Finite.induction_on with
  | empty =>
    rw [compl_empty]
    exact isPreconnected_univ
  | @insert x F hxF hF ih =>
    have hG : IsOpen Fᶜ := hF.isClosed.isOpen_compl
    have hxG : x ∈ Fᶜ := hxF
    obtain ⟨Z, hZ, hxZ, hZG, hZc, hZcl⟩ := exists_punctured_nbhd hS hG hxG
    obtain ⟨a, haZ⟩ : (Z \ {x}).Nonempty := by
      by_contra hcon
      rw [not_nonempty_iff_eq_empty] at hcon
      rw [hcon, closure_empty] at hZcl
      exact hZcl
    have hEq : (insert x F)ᶜ = Fᶜ \ {x} := by
      ext y
      simp [not_or, and_comm]
    rw [hEq]
    have hcl : IsClosed (Fᶜᶜ ∪ {x}) := by
      rw [compl_compl]
      exact hF.isClosed.union isClosed_singleton
    refine isPreconnected_sdiff_of_local hG ih hcl ⟨x, hxG, rfl⟩ ⟨hZG haZ.1, haZ.2⟩ ?_
    rintro y hy ⟨t, ⟨-, ht⟩, htc⟩
    obtain rfl : t = x := ht
    have hopen : IsOpen (Fᶜ \ {t}) := hG.sdiff isClosed_singleton
    obtain ⟨b, hbZ, hbC⟩ := mem_closure_iff.mp htc Z hZ hxZ
    have hbne : b ≠ t := (connectedComponentIn_subset _ _ hbC).2
    rw [connectedComponentIn_eq hbC]
    refine hZc.subset_connectedComponentIn ⟨hbZ, hbne⟩ ?_ haZ
    exact fun q hq => ⟨hZG hq.1, hq.2⟩
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface

variable {S : Type} [TopologicalSpace S] [T2Space S]
variable {Γ : Drawing S}
theorem region_deleteEdge_of_not_incident [LocallyConnectedSpace S] {e r : Set S} (he : e ∈ Γ.E)
    (hr : r ∈ Γ.R) (hinc : Disjoint e (closure r)) : r ∈ (Γ.deleteEdge e).R := by
  obtain ⟨x, hxr⟩ := region_nonempty hr
  have hxU : x ∉ Γ.U := region_subset hr hxr
  have hU := deleteEdge_U Γ he
  have hxU' : x ∉ (Γ.deleteEdge e).U := by
    rw [hU]
    exact fun h => hxU h.1
  refine (mem_R_iff _).mpr ⟨x, hxU', subset_antisymm ?_ ?_⟩
  · refine (region_isPreconnected hr).subset_connectedComponentIn hxr ?_
    intro y hy
    refine ⟨mem_univ _, ?_⟩
    rw [hU]
    exact fun h => region_subset hr hy h.1
  · have hcov : connectedComponentIn (univ \ (Γ.deleteEdge e).U) x ⊆ r ∪ (closure r)ᶜ := by
      intro y hy
      by_cases hyc : y ∈ closure r
      · refine Or.inl ?_
        rcases closure_region_subset hr hyc with h | h
        · exact h
        · exfalso
          have hy' := (connectedComponentIn_subset _ _ hy).2
          rw [hU] at hy'
          have hye : y ∈ e := by
            by_contra hye
            exact hy' ⟨h, hye⟩
          exact disjoint_left.mp hinc hye hyc
      · exact Or.inr hyc
    refine (isPreconnected_connectedComponentIn).subset_left_of_subset_union (region_isOpen hr)
      isClosed_closure.isOpen_compl ?_ hcov ⟨x, ?_, hxr⟩
    · exact disjoint_left.mpr fun y hy h => h (subset_closure hy)
    · exact mem_connectedComponentIn ⟨mem_univ _, hxU'⟩
theorem edge_incident_or_disjoint (hS : IsClosedSurface S)
    {e r : Set S} (he : e ∈ Γ.E) (hr : r ∈ Γ.R) :
    e ⊆ closure r ∨ Disjoint e (closure r) := by
  by_cases h : (e ∩ closure r).Nonempty
  · exact Or.inl (edge_subset_closure_of_incident hS he hr h)
  · exact Or.inr (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h))
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface

variable {S : Type} [TopologicalSpace S] [T2Space S] {Γ : Drawing S}
theorem finite_R (hS : IsClosedSurface S) [PreconnectedSpace S]
    (Γ : Drawing S) : Γ.R.Finite := by
  have : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  induction hn : Γ.E.ncard using Nat.strong_induction_on generalizing Γ with
  | _ n ih =>
    by_cases hE : Γ.E.Nonempty
    · obtain ⟨e, he⟩ := hE
      have hlt : (Γ.deleteEdge e).E.ncard < n := by
        rw [deleteEdge_E, ← hn]
        exact Set.ncard_diff_singleton_lt_of_mem he Γ.finite_edges
      have h₁ := ih _ hlt (Γ.deleteEdge e) rfl
      have h₂ : {r ∈ Γ.R | e ⊆ closure r}.Finite := by
        by_contra hinf
        obtain ⟨T, hT, hcard⟩ := (Set.not_finite.mp hinf |> Set.Infinite.exists_subset_ncard_eq) 3
        obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Set.ncard_eq_three.mp hcard.2
        have ha := hT (show a ∈ _ by simp)
        have hb := hT (show b ∈ _ by simp)
        have hc := hT (show c ∈ _ by simp)
        rcases region_incident_two hS he ha.1 hb.1 hc.1 ha.2 hb.2 hc.2 with h | h | h
        · exact hab h
        · exact hac h
        · exact hbc h
      refine (h₁.union h₂).subset fun r hr => ?_
      rcases edge_incident_or_disjoint hS he hr with h | h
      · exact Or.inr ⟨hr, h⟩
      · exact Or.inl (region_deleteEdge_of_not_incident he hr h)
    · have hU : Γ.U = Γ.V := by
        rw [Γ.U_eq, not_nonempty_iff_eq_empty.mp hE]
        simp
      have hc : IsPreconnected (univ \ Γ.U) := by
        rw [hU, ← compl_eq_univ_sdiff]
        exact isPreconnected_compl_finite hS Γ.finite_V
      refine Set.Subsingleton.finite fun r₁ h₁ r₂ h₂ => ?_
      obtain ⟨x, hx⟩ := region_nonempty h₁
      obtain ⟨y, hy⟩ := region_nonempty h₂
      refine region_eq_of_mem h₁ h₂ (subset_region h₁ hc ?_ ⟨mem_univ _, region_subset h₁ hx⟩ hx
        ⟨mem_univ _, region_subset h₂ hy⟩) hy
      exact disjoint_left.mpr fun q hq => hq.2
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval

variable {S : Type} [TopologicalSpace S]
structure EdgePar (Γ : Drawing S) (γ : Set S → I → S) : Prop where
  cont : ∀ e ∈ Γ.E, Continuous (γ e)
  zero : ∀ e ∈ Γ.E, γ e 0 ∈ Γ.V
  one : ∀ e ∈ Γ.E, γ e 1 ∈ Γ.V
  inj : ∀ e ∈ Γ.E, InjOn (γ e) (Ioo 0 1)
  image : ∀ e ∈ Γ.E, γ e '' Ioo 0 1 = e
theorem exists_edgePar [Nonempty S] [T2Space S] (Γ : Drawing S) : ∃ γ, EdgePar Γ γ := by
  choose! γ h using fun e (he : e ∈ Γ.E) => exists_edge_param Γ he
  exact ⟨γ, fun e he => (h e he).1, fun e he => (h e he).2.1, fun e he => (h e he).2.2.1,
    fun e he => (h e he).2.2.2.1, fun e he => (h e he).2.2.2.2⟩
def endOf (b : Bool) : I := if b then 1 else 0
def halfEdges (Γ : Drawing S) (γ : Set S → I → S) (v : S) : Set (Set S × Bool) :=
  {x | x.1 ∈ Γ.E ∧ γ x.1 (endOf x.2) = v}
theorem finite_halfEdges (Γ : Drawing S) (γ : Set S → I → S) (v : S) :
    (halfEdges Γ γ v).Finite :=
  (Γ.finite_edges.prod (finite_univ (α := Bool))).subset fun _ hx => ⟨hx.1, mem_univ _⟩
noncomputable def halfT (t : I) : I :=
  ⟨t.1 / 2, by have := t.2.1; positivity, by have := t.2.2; linarith⟩
noncomputable def halfPar : Bool → I → I
  | true, t => σ (halfT t)
  | false, t => halfT t
theorem continuous_halfPar (b : Bool) : Continuous (halfPar b) := by
  have h : Continuous halfT := Continuous.subtype_mk (by fun_prop) _
  cases b
  · exact h
  · exact unitInterval.continuous_symm.comp h
@[simp] theorem halfPar_zero (b : Bool) : halfPar b 0 = endOf b := by
  have h : halfT 0 = 0 := Subtype.ext (by simp [halfT])
  cases b
  · exact h
  · show σ (halfT 0) = 1
    rw [h]
    simp
theorem halfPar_coe (b : Bool) (t : I) :
    (halfPar b t : ℝ) = if b then 1 - t.1 / 2 else t.1 / 2 := by
  cases b <;> rfl
theorem halfPar_injective (b : Bool) : Function.Injective (halfPar b) := by
  intro s t h
  have h' := congrArg Subtype.val h
  rw [halfPar_coe, halfPar_coe] at h'
  apply Subtype.ext
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h' <;> linarith
theorem halfPar_mem_Ioo (b : Bool) {t : I} (ht : 0 < t) : halfPar b t ∈ Ioo (0 : I) 1 := by
  have ht₁ : (0 : ℝ) < t.1 := ht
  have ht₂ := t.2.2
  have h := halfPar_coe b t
  constructor
  · show (0 : ℝ) < _
    rw [h]
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> linarith
  · show _ < (1 : ℝ)
    rw [h]
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> linarith
theorem halfPar_eq_of_ne {b b' : Bool} (h : b ≠ b') {s t : I} (hst : halfPar b s = halfPar b' t) :
    s = 1 ∧ t = 1 := by
  have h' := congrArg Subtype.val hst
  rw [halfPar_coe, halfPar_coe] at h'
  have hs := s.2.2
  have ht := t.2.2
  cases b <;> cases b' <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h' <;>
    first
    | exact absurd rfl h
    | exact ⟨Subtype.ext (show s.1 = 1 by linarith), Subtype.ext (show t.1 = 1 by linarith)⟩
section Spoke
variable {Γ : Drawing S} {γ : Set S → I → S}
noncomputable def spoke (γ : Set S → I → S) (x : Set S × Bool) (t : I) : S :=
  γ x.1 (halfPar x.2 t)
theorem spoke_mem_edge (hγ : EdgePar Γ γ) {x : Set S × Bool} (hx : x.1 ∈ Γ.E) {t : I} (ht : 0 < t) :
    spoke γ x t ∈ x.1 := by
  have := mem_image_of_mem (γ x.1) (halfPar_mem_Ioo x.2 ht)
  rwa [hγ.image _ hx] at this
omit [TopologicalSpace S] in
theorem spoke_zero (γ : Set S → I → S) (x : Set S × Bool) : spoke γ x 0 = γ x.1 (endOf x.2) := by
  simp [spoke]
theorem continuous_spoke (hγ : EdgePar Γ γ) {x : Set S × Bool} (hx : x.1 ∈ Γ.E) :
    Continuous (spoke γ x) :=
  (hγ.cont _ hx).comp (continuous_halfPar x.2)
theorem edge_notMem_V {e : Set S} (he : e ∈ Γ.E) {x : S} (hx : x ∈ e) : x ∉ Γ.V :=
  (he.2.1 hx).2
theorem spoke_injective (hγ : EdgePar Γ γ) {x : Set S × Bool} (hx : x.1 ∈ Γ.E) :
    Function.Injective (spoke γ x) := by
  intro s t h
  by_cases hs : 0 < s
  · by_cases ht : 0 < t
    · exact halfPar_injective _ (hγ.inj _ hx (halfPar_mem_Ioo _ hs) (halfPar_mem_Ioo _ ht) h)
    · have ht0 : t = 0 := le_antisymm (not_lt.mp ht) (bot_le)
      subst ht0
      rw [spoke_zero] at h
      have hmem := spoke_mem_edge hγ hx hs
      rw [h] at hmem
      have hV : γ x.1 (endOf x.2) ∈ Γ.V := by
        cases hb : x.2
        · exact hγ.zero _ hx
        · exact hγ.one _ hx
      exact absurd hV (edge_notMem_V hx hmem)
  · have hs0 : s = 0 := le_antisymm (not_lt.mp hs) (bot_le)
    subst hs0
    by_cases ht : 0 < t
    · rw [spoke_zero] at h
      have hmem := spoke_mem_edge hγ hx ht
      rw [← h] at hmem
      have hV : γ x.1 (endOf x.2) ∈ Γ.V := by
        cases hb : x.2
        · exact hγ.zero _ hx
        · exact hγ.one _ hx
      exact absurd hV (edge_notMem_V hx hmem)
    · exact (le_antisymm (not_lt.mp ht) bot_le).symm
theorem spoke_eq_of_ne (hγ : EdgePar Γ γ) {x y : Set S × Bool} (hx : x.1 ∈ Γ.E) (hy : y.1 ∈ Γ.E)
    (hxy : x ≠ y) {s t : I} (hs : 0 < s) (ht : 0 < t) (h : spoke γ x s = spoke γ y t) :
    s = 1 ∧ t = 1 := by
  obtain ⟨e, b⟩ := x
  obtain ⟨e', b'⟩ := y
  have h₁ := spoke_mem_edge hγ hx hs
  have h₂ := spoke_mem_edge hγ hy ht
  rw [h] at h₁
  have he : e = e' := Γ.edge_eq_of_mem hx hy h₁ h₂
  subst he
  have hb : b ≠ b' := fun hb => hxy (by rw [hb])
  exact halfPar_eq_of_ne hb (hγ.inj _ hx (halfPar_mem_Ioo b hs) (halfPar_mem_Ioo b' ht) h)
theorem exists_truncation (hγ : EdgePar Γ γ) {x : Set S × Bool} (hx : x.1 ∈ Γ.E) {D D' : Set S}
    (hD : IsClosed D) (hD' : IsOpen D') (hsub : D' ⊆ D) (hbd : D \ D' = discBd D)
    (hv : spoke γ x 0 ∈ D') (hout : spoke γ x 1 ∉ D) :
    ∃ τ : I, 0 < τ ∧ τ < 1 ∧ (∀ t, t < τ → spoke γ x t ∈ D') ∧ spoke γ x τ ∈ discBd D := by
  have hc := continuous_spoke hγ hx
  have hC : IsCompact {t : I | spoke γ x t ∉ D'} := (hD'.isClosed_compl.preimage hc).isCompact
  obtain ⟨τ, hτ, hmin⟩ := hC.exists_isLeast ⟨1, fun h => hout (hsub h)⟩
  have hτ0 : 0 < τ := by
    refine unitInterval.pos_iff_ne_zero.mpr ?_
    rintro rfl
    exact hτ hv
  have hbefore : ∀ t, t < τ → spoke γ x t ∈ D' := fun t ht => by
    by_contra hcon
    exact absurd (hmin hcon) (not_le.mpr ht)
  have hτD : spoke γ x τ ∈ D := by
    have h₁ : τ ∈ closure (Iio τ) := by
      rw [closure_Iio' (a := τ) ⟨0, hτ0⟩]
      exact mem_Iic.mpr le_rfl
    have h₂ := map_mem_closure hc h₁ (t := D) fun t ht => hsub (hbefore t ht)
    rwa [hD.closure_eq] at h₂
  have hτ1 : τ < 1 := by
    refine lt_of_le_of_ne le_top ?_
    rintro rfl
    exact hout hτD
  exact ⟨τ, hτ0, hτ1, hbefore, hbd ▸ ⟨hτD, hτ⟩⟩
theorem isLine_spoke_piece [T2Space S] (hγ : EdgePar Γ γ) {x : Set S × Bool} (hx : x.1 ∈ Γ.E)
    {τ : I} (hτ : 0 < τ) : IsLineWithEnds (spoke γ x '' Icc 0 τ) (spoke γ x 0) (spoke γ x τ) := by
  have hc := continuous_spoke hγ hx
  let f : C(I, S) := ⟨fun t => spoke γ x (t * τ), hc.comp (by fun_prop)⟩
  have hinj : Function.Injective f := by
    intro s t h
    have h₁ := spoke_injective hγ hx h
    have h₂ : s.1 * τ.1 = t.1 * τ.1 := congrArg Subtype.val h₁
    have hτ' : (τ : ℝ) ≠ 0 := ne_of_gt hτ
    exact Subtype.ext (mul_right_cancel₀ hτ' h₂)
  have hr : range f = spoke γ x '' Icc 0 τ := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t * τ, ⟨bot_le, unitInterval.mul_le_right⟩, rfl⟩
    · rintro ⟨t, ⟨-, ht⟩, rfl⟩
      have hτ' : (0 : ℝ) < τ := hτ
      have ht' : t.1 ≤ τ.1 := ht
      refine ⟨⟨t.1 / τ.1, div_nonneg t.2.1 hτ'.le, (div_le_one hτ').mpr ht'⟩, ?_⟩
      show spoke γ x _ = _
      congr 1
      apply Subtype.ext
      show t.1 / τ.1 * τ.1 = t.1
      field_simp
  have := isLineWithEnds_range f hinj
  rw [hr] at this
  have h0 : f 0 = spoke γ x 0 := by simp [f]
  have h1 : f 1 = spoke γ x τ := by simp [f]
  rwa [h0, h1] at this
end Spoke
theorem exists_rotation_sectors (hS : IsClosedSurface S)
    (Γ : Drawing S) {γ : Set S → I → S} (hγ : EdgePar Γ γ) {v : S}
    (hv : v ∈ Γ.V) (h2 : 2 ≤ Nat.card (halfEdges Γ γ v)) :
    ∃ (next : halfEdges Γ γ v → halfEdges Γ γ v) (P : halfEdges Γ γ v → Set S) (W : Set S)
      (Q : halfEdges Γ γ v → Set S),
      IsOpen W ∧ v ∈ W ∧ Function.Injective next ∧ (∀ k, next k ≠ k) ∧
      (∀ a b, Relation.ReflTransGen (fun x y => y = next x) a b) ∧
      (∀ k, IsPreconnected (P k)) ∧ (∀ k, Disjoint (P k) Γ.U) ∧ (∀ k, v ∈ closure (P k)) ∧
      (W \ Γ.U ⊆ ⋃ k, P k) ∧
      (∀ k, ∃ q ∈ (next k).1.1, ∃ O, IsOpen O ∧ q ∈ O ∧ O \ Γ.U ⊆ P k ∪ P (next k) ∧
        q ∈ closure (P k) ∧ q ∈ closure (P (next k))) ∧
      (∀ k, IsClosedDisc (Q k) ∧ v ∈ discBd (Q k) ∧ P k ⊆ Q k ∧ (W ∩ Q k) \ discBd (Q k) ⊆ P k) ∧
      (∀ k j, k ≠ j → Q k ∩ Q j ⊆ Γ.U) ∧
      (∀ k (i : halfEdges Γ γ v), i ≠ k → i ≠ next k → ∀ t : I, 0 < t → spoke γ i.1 t ∈ W →
        spoke γ i.1 t ∉ Q k) ∧
      (∀ k, W ∩ discBd (Q k) ⊆ Γ.U) ∧
      ∃ τ : halfEdges Γ γ v → I, (∀ k, 0 < τ k) ∧
        (∀ k t, t ≤ τ k → spoke γ k.1 t ∈ discBd (Q k)) ∧
        ∀ k t, t ≤ τ (next k) → spoke γ (next k).1 t ∈ discBd (Q k) := by
  classical
  have : T2Space S := hS.2.1
  have : Fintype (halfEdges Γ γ v) := (finite_halfEdges Γ γ v).fintype
  let H := halfEdges Γ γ v
  have hmidE : ∀ x : H, spoke γ x.1 1 ∈ x.1.1 := fun x =>
    spoke_mem_edge hγ x.2.1 (by simp)
  have hmidfin : (range fun x : H => spoke γ x.1 1).Finite := finite_range _
  have hvmid : v ∉ range fun x : H => spoke γ x.1 1 := by
    rintro ⟨x, hx⟩
    exact edge_notMem_V x.2.1 (hmidE x) (by rw [show spoke γ x.1 1 = v from hx]; exact hv)
  obtain ⟨D, D', hD, hD', hvD', hD'D, hDO, hbdD⟩ :=
    exists_closedDisc_nbhd hS hmidfin.isClosed.isOpen_compl hvmid
  have hDc : IsClosed D := hD.isClosed
  have hspoke0 : ∀ x : H, spoke γ x.1 0 = v := fun x => by rw [spoke_zero]; exact x.2.2
  have htrunc : ∀ x : H, ∃ τ : I, 0 < τ ∧ τ < 1 ∧ (∀ t, t < τ → spoke γ x.1 t ∈ D') ∧
      spoke γ x.1 τ ∈ discBd D := fun x =>
    exists_truncation hγ x.2.1 hDc hD' hD'D hbdD (by rw [hspoke0]; exact hvD')
      fun h => hDO h ⟨x, rfl⟩
  choose τ hτ0 hτ1 hτb hτp using htrunc
  let J : H → Set S := fun x => spoke γ x.1 '' Icc 0 (τ x)
  let p : H → S := fun x => spoke γ x.1 (τ x)
  have hbdD' : Disjoint D' (discBd D) := by
    rw [← hbdD]
    exact Set.disjoint_left.mpr fun x hx hx' => hx'.2 hx
  have hvJ : ∀ i, v ∈ J i := fun i => ⟨0, ⟨le_rfl, bot_le⟩, hspoke0 i⟩
  have hline : ∀ i, IsLineWithEnds (J i) v (p i) := fun i => by
    have := isLine_spoke_piece hγ i.2.1 (hτ0 i)
    rwa [hspoke0] at this
  have hbdJ : ∀ i (t : I), t ≤ τ i → spoke γ i.1 t ∈ D := by
    intro i t ht
    rcases ht.eq_or_lt with rfl | ht
    · exact discBd_subset _ (hτp i)
    · exact hD'D (hτb i t ht)
  have hsub : ∀ i, J i ⊆ D := by
    rintro i _ ⟨t, ht, rfl⟩
    exact hbdJ i t ht.2
  have hbd : ∀ i, J i ∩ discBd D = {p i} := by
    intro i
    ext x
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hx⟩
      rcases ht.2.eq_or_lt with rfl | hlt
      · rfl
      · exact absurd hx (Set.disjoint_left.mp hbdD' (hτb i t hlt))
    · rintro rfl
      exact ⟨⟨τ i, ⟨bot_le, le_rfl⟩, rfl⟩, hτp i⟩
  have hJJ : ∀ i j, i ≠ j → J i ∩ J j = {v} := by
    intro i j hij
    ext x
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, ⟨t, ht, hst⟩⟩
      by_cases hs0 : 0 < s
      · by_cases ht0 : 0 < t
        · have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
          have := (spoke_eq_of_ne hγ i.2.1 j.2.1 hne hs0 ht0 hst.symm).1
          have hs1 : s < 1 := lt_of_le_of_lt hs.2 (hτ1 i)
          exact absurd this hs1.ne
        · have ht' : t = 0 := le_antisymm (not_lt.mp ht0) bot_le
          rw [← hst, ht', hspoke0]
          rfl
      · have hs' : s = 0 := le_antisymm (not_lt.mp hs0) bot_le
        rw [hs', hspoke0]
        rfl
    · rintro rfl
      exact ⟨hvJ i, hvJ j⟩
  have hne : ∀ i, v ≠ p i := fun i h =>
    edge_notMem_V i.2.1 (spoke_mem_edge hγ i.2.1 (hτ0 i))
      (by rw [show spoke γ i.1 (τ i) = v from h.symm]; exact hv)
  have hvD : v ∉ discBd D := fun h => Set.disjoint_left.mp hbdD' hvD' h
  obtain ⟨next, Q, hF⟩ := exists_fanInv hD hline hsub hbd hJJ hne hvD (Finset.univ : Finset H)
    (by rwa [Finset.card_univ, ← Nat.card_eq_fintype_card])
  let C : Set S → Set I := fun e => {t | ∀ x : H, x.1.1 = e →
    (if x.1.2 then t.1 ≤ 1 - (τ x).1 / 2 else (τ x).1 / 2 ≤ t.1)}
  have hCclosed : ∀ e, IsClosed (C e) := by
    intro e
    have : C e = ⋂ x : H, {t : I | x.1.1 = e →
        (if x.1.2 then t.1 ≤ 1 - (τ x).1 / 2 else (τ x).1 / 2 ≤ t.1)} := by
      ext t
      simp [C]
    rw [this]
    refine isClosed_iInter fun x => ?_
    by_cases hx : x.1.1 = e
    · cases hb : x.1.2
      · simpa [hx, hb] using isClosed_le continuous_const continuous_subtype_val
      · simpa [hx, hb] using isClosed_le continuous_subtype_val continuous_const
    · simp [hx]
  let K : Set S := (Γ.V \ {v}) ∪ ⋃ e ∈ Γ.E, γ e '' C e
  have hKclosed : IsClosed K := by
    refine ((Γ.finite_V.subset sdiff_subset).isClosed).union ?_
    exact Γ.finite_edges.isClosed_biUnion fun e he =>
      ((hCclosed e).isCompact.image (hγ.cont e he)).isClosed
  have hend : ∀ e ∈ Γ.E, ∀ t : I, t ∉ Ioo (0 : I) 1 → t = 0 ∨ t = 1 := by
    intro e _ t ht
    by_contra hcon
    push Not at hcon
    exact ht ⟨unitInterval.pos_iff_ne_zero.mpr hcon.1, lt_of_le_of_ne le_top hcon.2⟩
  have hvK : v ∉ K := by
    rintro (⟨-, h⟩ | h)
    · exact h rfl
    · obtain ⟨e, he, t, ht, hte⟩ := mem_iUnion₂.mp h
      by_cases hIoo : t ∈ Ioo (0 : I) 1
      · have : v ∈ e := by
          rw [← hγ.image e he]
          exact ⟨t, hIoo, hte⟩
        exact edge_notMem_V he this hv
      · rcases hend e he t hIoo with rfl | rfl
        · have hx : ((e, false) : Set S × Bool) ∈ halfEdges Γ γ v := ⟨he, hte⟩
          have := ht ⟨_, hx⟩ rfl
          simp only [Bool.false_eq_true, ite_false] at this
          have h0 : (0 : ℝ) < τ ⟨_, hx⟩ := hτ0 ⟨_, hx⟩
          simp at this
          linarith
        · have hx : ((e, true) : Set S × Bool) ∈ halfEdges Γ γ v := ⟨he, hte⟩
          have := ht ⟨_, hx⟩ rfl
          simp only [ite_true] at this
          have h0 : (0 : ℝ) < τ ⟨_, hx⟩ := hτ0 ⟨_, hx⟩
          simp at this
          linarith
  have hclosureE : ∀ e ∈ Γ.E, closure e ⊆ γ e '' univ := by
    intro e he
    refine closure_minimal ?_ ((isCompact_univ.image (hγ.cont e he)).isClosed)
    intro x hx
    have h' : x ∈ γ e '' Ioo 0 1 := by rw [hγ.image e he]; exact hx
    obtain ⟨t, -, rfl⟩ := h'
    exact ⟨t, mem_univ _, rfl⟩
  have hUsub : Γ.U ⊆ K ∪ ⋃ i, J i := by
    rw [Γ.U_eq]
    rintro x (hx | hx)
    · by_cases hxv : x = v
      · obtain ⟨k⟩ : Nonempty H := by
          have : 0 < Nat.card H := lt_of_lt_of_le (by norm_num) h2
          exact (Nat.card_pos_iff.mp this).1
        exact Or.inr (mem_iUnion.mpr ⟨k, hxv ▸ hvJ k⟩)
      · exact Or.inl (Or.inl ⟨hx, hxv⟩)
    · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hx
      obtain ⟨t, -, rfl⟩ := hclosureE e he hxe
      by_cases htC : t ∈ C e
      · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨e, he, t, htC, rfl⟩))
      · right
        simp only [C, mem_ofPred_eq, not_forall] at htC
        obtain ⟨y, hye, hcon⟩ := htC
        refine mem_iUnion.mpr ⟨y, ?_⟩
        subst hye
        have hy0 := (τ y).2.2
        cases hb : y.1.2
        · rw [hb] at hcon
          simp only [Bool.false_eq_true, ite_false, not_le] at hcon
          have ht0 := t.2.1
          refine ⟨⟨2 * t.1, by linarith, by linarith⟩, ⟨bot_le, ?_⟩, ?_⟩
          · show 2 * t.1 ≤ (τ y).1
            linarith
          · show γ y.1.1 (halfPar y.1.2 _) = _
            rw [hb]
            congr 1
            exact Subtype.ext (by simp [halfPar, halfT])
        · rw [hb] at hcon
          simp only [ite_true, not_le] at hcon
          have ht1 := t.2.2
          refine ⟨⟨2 * (1 - t.1), by linarith, by linarith⟩, ⟨bot_le, ?_⟩, ?_⟩
          · show 2 * (1 - t.1) ≤ (τ y).1
            linarith
          · show γ y.1.1 (halfPar y.1.2 _) = _
            rw [hb]
            congr 1
            exact Subtype.ext (by simp [halfPar, halfT])
  have hJU : ∀ i, J i ⊆ Γ.U := by
    rintro i _ ⟨t, -, rfl⟩
    by_cases ht : 0 < t
    · exact Γ.closure_subset_U i.2.1 (subset_closure (spoke_mem_edge hγ i.2.1 ht))
    · have : t = 0 := le_antisymm (not_lt.mp ht) bot_le
      rw [this, hspoke0]
      exact Γ.V_subset_U hv
  obtain ⟨P, W, hW, hvW, hWG, hP⟩ := exists_sector_sets hF (hD'.inter hKclosed.isOpen_compl)
    ⟨hvD', hvK⟩ hvJ hKclosed hvK
  have hWD' : W ⊆ D' := hWG.trans inter_subset_left
  have hWK : Disjoint W K := disjoint_left.mpr fun x hx => (hWG hx).2
  have hWbd : Disjoint W (discBd D) := hbdD'.mono_left hWD'
  have hWD : W ⊆ D := hWD'.trans hD'D
  obtain ⟨c₁, c₂⟩ := sector_sets_props hF hW hWD hWbd
    (fun k hk => (hF.disc k hk).isClosed)
    (fun k hk => ⟨(hP k hk).2.2.2.2.1, (hP k hk).2.2.2.2.2⟩)
  have mem : ∀ k : H, k ∈ (Finset.univ : Finset H) := Finset.mem_univ
  have hiU : (⋃ i ∈ (Finset.univ : Finset H), J i) ⊆ Γ.U :=
    iUnion₂_subset fun i _ => hJU i
  have hvbd : ∀ k, v ∈ discBd (Q k) := by
    intro k
    obtain ⟨B, -, hb⟩ := hF.bd k (mem k)
    exact hb ▸ Or.inl (Or.inl (hvJ k))
  have hdisjU : ∀ k, Disjoint (P k) Γ.U := by
    intro k
    obtain ⟨-, hPQ, hPbd, hPK, -, -⟩ := hP k (mem k)
    refine Set.disjoint_left.mpr fun x hx hxU => ?_
    obtain ⟨B, hBD, hb⟩ := hF.bd k (mem k)
    have hxbd : x ∉ discBd (Q k) := Set.disjoint_left.mp hPbd hx
    rw [hb] at hxbd
    rcases hUsub hxU with hxK | hxJ
    · exact Set.disjoint_left.mp hPK hx hxK
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hxJ
      by_cases hik : i = k
      · exact hxbd (Or.inl (Or.inl (hik ▸ hi)))
      · by_cases hin : i = next k
        · exact hxbd (Or.inl (Or.inr (hin ▸ hi)))
        · rcases hF.off k (mem k) i (mem i) hik hin ⟨hi, hPQ hx⟩ with h | h
          · have : x = v := h
            exact hxbd (Or.inl (Or.inl (this ▸ hvJ k)))
          · have := hF.edge k (mem k) ⟨hPQ hx, h⟩
            rw [hb] at this
            exact hxbd this
  refine ⟨next, P, W, Q, hW, hvW, ?_, fun k => hF.next_ne k (mem k), ?_, fun k => (hP k (mem k)).1,
    hdisjU, ?_, ?_, ?_, ?_, ?_, ?_, ?_, τ, hτ0, ?_, ?_⟩
  · intro a b he
    exact hF.next_inj a (mem a) b (mem b) he
  · intro a b
    exact hF.reach a (mem a) b (mem b)
  · intro k
    exact (hP k (mem k)).2.2.2.2.2 ⟨hvW, hvbd k⟩
  · rintro x ⟨hxW, hxU⟩
    obtain ⟨k, -, hk⟩ := mem_iUnion₂.mp
      (c₁ ⟨hxW, fun h => hxU (hiU h)⟩)
    exact mem_iUnion.mpr ⟨k, hk⟩
  · intro k
    have hl := next k
    have hmem := IsLineWithEnds.mem_closure_sdiff (hline (next k))
    obtain ⟨q, hqW, hqJ, hqv⟩ := mem_closure_iff.mp hmem W hW hvW
    obtain ⟨t, ht, rfl⟩ := hqJ
    have ht0 : 0 < t := by
      refine unitInterval.pos_iff_ne_zero.mpr ?_
      rintro rfl
      exact hqv (hspoke0 _)
    obtain ⟨O, hO, hqO, hsubO, hcl₁, hcl₂⟩ := c₂ k (mem k) _ ⟨hqW, ⟨t, ht, rfl⟩⟩ hqv
    exact ⟨_, spoke_mem_edge hγ (next k).2.1 ht0, O, hO, hqO,
      fun x hx => hsubO ⟨hx.1, fun h => hx.2 (hiU h)⟩, hcl₁, hcl₂⟩
  · intro k
    obtain ⟨-, hPQ, -, -, hsubP, -⟩ := hP k (mem k)
    exact ⟨hF.disc k (mem k), hvbd k, hPQ, hsubP⟩
  · intro k j hkj x hx
    obtain ⟨i, -, hi⟩ := mem_iUnion₂.mp (hF.inter k (mem k) j (mem j) hkj hx)
    exact hJU i hi
  · intro k i hik hin t ht hW' hQ
    have hmem : spoke γ i.1 t ∈ i.1.1 := spoke_mem_edge hγ i.2.1 ht
    have hne : spoke γ i.1 t ≠ v := fun h => edge_notMem_V i.2.1 hmem (by rw [h]; exact hv)
    have hWbd : Disjoint W (discBd D) := hbdD'.mono_left hWD'
    have hU : spoke γ i.1 t ∈ Γ.U := Γ.closure_subset_U i.2.1 (subset_closure hmem)
    rcases hUsub hU with hK | hJ
    · exact disjoint_left.mp hWK hW' hK
    obtain ⟨i', hi'⟩ := mem_iUnion.mp hJ
    have hkey : ∀ j : H, j ≠ i → spoke γ i.1 t ∉ J j := by
      rintro j hji ⟨s, hs, hst⟩
      have hs0 : 0 < s := by
        refine unitInterval.pos_iff_ne_zero.mpr ?_
        rintro rfl
        exact hne (hst.symm.trans (hspoke0 j))
      have hne' : j.1 ≠ i.1 := fun h => hji (Subtype.ext h)
      have := (spoke_eq_of_ne hγ j.2.1 i.2.1 hne' hs0 ht hst).1
      exact absurd this (lt_of_le_of_lt hs.2 (hτ1 j)).ne
    have hi'i : i' = i := by
      by_contra h
      exact hkey i' h hi'
    subst hi'i
    rcases hF.off k (mem k) i' (mem i') hik hin ⟨hi', hQ⟩ with h | h
    · exact hne h
    · exact disjoint_left.mp hWbd hW' h
  · intro k x hx
    obtain ⟨B, hB', hb⟩ := hF.bd k (mem k)
    rw [hb] at hx
    rcases hx.2 with (h | h) | h
    · exact hJU _ h
    · exact hJU _ h
    · exact (disjoint_left.mp hWbd hx.1 (hB' h)).elim
  · intro k t ht
    obtain ⟨B, -, hb⟩ := hF.bd k (mem k)
    rw [hb]
    exact Or.inl (Or.inl ⟨t, ⟨bot_le, ht⟩, rfl⟩)
  · intro k t ht
    obtain ⟨B, -, hb⟩ := hF.bd k (mem k)
    rw [hb]
    exact Or.inl (Or.inr ⟨t, ⟨bot_le, ht⟩, rfl⟩)
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval

variable {S : Type} [TopologicalSpace S]
structure IsCorners (Γ : Drawing S) (γ : Set S → I → S) (v : S)
    (next : halfEdges Γ γ v → halfEdges Γ γ v) (ρ : halfEdges Γ γ v → Set S) : Prop where
  inj : Function.Injective next
  reach : ∀ a b, Relation.ReflTransGen (fun x y => y = next x) a b
  region : ∀ k, ρ k ∈ Γ.R
  closure_v : ∀ k, v ∈ closure (ρ k)
  all : ∀ r ∈ Γ.R, v ∈ closure r → ∃ k, r = ρ k
  left : ∀ k, (next k).1.1 ⊆ closure (ρ k)
  right : ∀ k, (next k).1.1 ⊆ closure (ρ (next k))
  sides : ∀ k, ∀ r ∈ Γ.R, (next k).1.1 ⊆ closure r → r = ρ k ∨ r = ρ (next k)
structure IsSectors (Γ : Drawing S) (γ : Set S → I → S) (v : S)
    (next : halfEdges Γ γ v → halfEdges Γ γ v) (ρ P : halfEdges Γ γ v → Set S) (W : Set S)
    (Q : halfEdges Γ γ v → Set S) (τ : halfEdges Γ γ v → I) : Prop where
  corners : IsCorners Γ γ v next ρ
  next_ne : ∀ k, next k ≠ k
  isOpen : IsOpen W
  mem : v ∈ W
  sub : ∀ k, P k ⊆ ρ k
  cover : W \ Γ.U ⊆ ⋃ k, P k
  subQ : ∀ k, P k ⊆ Q k
  disc : ∀ k, IsClosedDisc (Q k)
  bd : ∀ k, v ∈ discBd (Q k)
  inside : ∀ k, (W ∩ Q k) \ discBd (Q k) ⊆ P k
  inter : ∀ k j, k ≠ j → Q k ∩ Q j ⊆ Γ.U
  off : ∀ k (i : halfEdges Γ γ v), i ≠ k → i ≠ next k → ∀ t : I, 0 < t → spoke γ i.1 t ∈ W →
    spoke γ i.1 t ∉ Q k
  bdU : ∀ k, W ∩ discBd (Q k) ⊆ Γ.U
  pos : ∀ k, 0 < τ k
  left : ∀ k t, t ≤ τ k → spoke γ k.1 t ∈ discBd (Q k)
  right : ∀ k t, t ≤ τ (next k) → spoke γ (next k).1 t ∈ discBd (Q k)
theorem exists_sectors (hS : IsClosedSurface S)
    (Γ : Drawing S) {γ : Set S → I → S} (hγ : EdgePar Γ γ) {v : S}
    (hv : v ∈ Γ.V) (h2 : 2 ≤ Nat.card (halfEdges Γ γ v)) :
    ∃ next ρ P W Q τ, IsSectors Γ γ v next ρ P W Q τ := by
  have : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  have : T2Space S := hS.2.1
  obtain ⟨next, P, W, Q, hW, hvW, hinj, hne, hreach, hconn, hdis, hcl, hcov, hsid, hQ, hQQ, hoff,
    hbdU, τ, hτ, hτl, hτr⟩ := exists_rotation_sectors hS Γ hγ hv h2
  have hex : ∀ k, ∃ r ∈ Γ.R, P k ⊆ r := by
    intro k
    obtain ⟨x, hx⟩ : (P k).Nonempty := by
      by_contra h
      have h0 := not_nonempty_iff_eq_empty.mp h
      have := hcl k
      rw [h0] at this
      simp at this
    obtain ⟨r, hr, hxr⟩ := exists_region_of_notMem (disjoint_left.mp (hdis k) hx)
    exact ⟨r, hr, subset_region hr (hconn k) (hdis k) hx hxr⟩
  choose ρ hρ hsub using hex
  have hin : ∀ {r x}, r ∈ Γ.R → x ∈ r → ∀ k, x ∈ P k → r = ρ k := fun hr hx k hk =>
    region_eq_of_mem hr (hρ k) hx (hsub k hk)
  refine ⟨next, ρ, P, W, Q, τ, ⟨⟨hinj, hreach, hρ, fun k => closure_mono (hsub k) (hcl k), ?_, ?_,
    ?_, ?_⟩, hne, hW, hvW, hsub, hcov, fun k => (hQ k).2.2.1, fun k => (hQ k).1,
    fun k => (hQ k).2.1, fun k => (hQ k).2.2.2, hQQ, hoff, hbdU, hτ, hτl, hτr⟩⟩
  · intro r hr hvr
    obtain ⟨x, hxW, hxr⟩ := mem_closure_iff.mp hvr W hW hvW
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hcov ⟨hxW, region_subset hr hxr⟩)
    exact ⟨k, hin hr hxr k hk⟩
  · intro k
    obtain ⟨q, hq, O, -, -, -, h₁, -⟩ := hsid k
    exact edge_subset_closure_of_incident hS (next k).2.1 (hρ k)
      ⟨q, hq, closure_mono (hsub k) h₁⟩
  · intro k
    obtain ⟨q, hq, O, -, -, -, -, h₂⟩ := hsid k
    exact edge_subset_closure_of_incident hS (next k).2.1 (hρ _)
      ⟨q, hq, closure_mono (hsub _) h₂⟩
  · intro k r hr hsubr
    obtain ⟨q, hq, O, hO, hqO, hOs, -, -⟩ := hsid k
    obtain ⟨x, hxO, hxr⟩ := mem_closure_iff.mp (hsubr hq) O hO hqO
    rcases hOs ⟨hxO, region_subset hr hxr⟩ with h | h
    · exact Or.inl (hin hr hxr _ h)
    · exact Or.inr (hin hr hxr _ h)
theorem end_mem_closure {Γ : Drawing S} {γ : Set S → I → S} (hγ : EdgePar Γ γ) {e : Set S}
    (he : e ∈ Γ.E) (b : Bool) : γ e (endOf b) ∈ closure e := by
  have h : endOf b ∈ closure (Ioo (0 : I) 1) := by
    rw [closure_Ioo (zero_ne_one' I)]
    cases b
    · simp [endOf]
    · simp [endOf]
  exact map_mem_closure (hγ.cont e he) h (t := e) fun t ht => by
    have h' : γ e t ∈ γ e '' Ioo 0 1 := ⟨t, ht, rfl⟩
    rwa [hγ.image e he] at h'
theorem exists_end_eq [T2Space S] {Γ : Drawing S} {γ : Set S → I → S} (hγ : EdgePar Γ γ) {e : Set S}
    (he : e ∈ Γ.E) {v : S} (hv : v ∈ Γ.V) (hve : v ∈ closure e) : ∃ b, γ e (endOf b) = v := by
  have hcl : closure e ⊆ range (γ e) := by
    refine closure_minimal ?_ (isCompact_range (hγ.cont e he)).isClosed
    intro x hx
    have h' : x ∈ γ e '' Ioo 0 1 := by rw [hγ.image e he]; exact hx
    obtain ⟨t, -, rfl⟩ := h'
    exact ⟨t, rfl⟩
  obtain ⟨t, rfl⟩ := hcl hve
  by_cases ht : t ∈ Ioo (0 : I) 1
  · have h' : γ e t ∈ γ e '' Ioo 0 1 := ⟨t, ht, rfl⟩
    rw [hγ.image e he] at h'
    exact absurd hv (he.2.1 h').2
  · by_cases h0 : t = 0
    · exact ⟨false, by simp [endOf, h0]⟩
    · have h1 : t = 1 := by
        by_contra h1
        exact ht ⟨unitInterval.pos_iff_ne_zero.mpr h0, lt_of_le_of_ne le_top h1⟩
      exact ⟨true, by simp [endOf, h1]⟩
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface Metric Complex

variable {S : Type} [TopologicalSpace S]
private theorem isOpen_image_ball (hS : IsClosedSurface S) {g : ℂ → S}
    (hg : ContinuousOn g (ball 0 1)) (hinj : InjOn g (ball 0 1)) : IsOpen (g '' ball 0 1) := by
  have : T2Space S := hS.2.1
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨U, hU, hxU, ⟨f⟩⟩ := hS.2.2 (g z)
  classical
  let F : S → ℂ := fun y => if hy : y ∈ U then complexPlane.symm (f ⟨y, hy⟩).1 else 0
  have hF : ∀ y (hy : y ∈ U), F y = complexPlane.symm (f ⟨y, hy⟩).1 := fun y hy => by
    simp only [F, hy, dite_true]
  have hFc : ContinuousOn F U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : U.domRestrict F = fun y : U => complexPlane.symm (f y).1 := by
      ext y
      exact hF y.1 y.2
    rw [this]
    exact complexPlane.symm.continuous.comp (continuous_subtype_val.comp f.continuous)
  have hFi : InjOn F U := by
    intro a ha b hb hab
    rw [hF a ha, hF b hb] at hab
    have h₁ := complexPlane.symm.injective hab
    have h₂ := f.injective (Subtype.ext h₁)
    exact congrArg Subtype.val h₂
  let B : Set ℂ := ball 0 1 ∩ g ⁻¹' U
  have hBo : IsOpen B := hg.isOpen_inter_preimage isOpen_ball hU
  have hzB : z ∈ B := ⟨hz, hxU⟩
  have hGc : ContinuousOn (F ∘ g) B :=
    hFc.comp (hg.mono inter_subset_left) fun w hw => hw.2
  have hGi : InjOn (F ∘ g) B := fun a ha b hb hab =>
    hinj ha.1 hb.1 (hFi ha.2 hb.2 hab)
  have hOpen := isOpen_image_of_injOn hBo hGc hGi
  have hO' : IsOpen (U ∩ F ⁻¹' ((F ∘ g) '' B)) := hFc.isOpen_inter_preimage hU hOpen
  refine Filter.mem_of_superset (hO'.mem_nhds ⟨hxU, z, hzB, rfl⟩) ?_
  rintro y ⟨hyU, w, hw, hwy⟩
  exact ⟨w, hw.1, hFi hw.2 hyU hwy⟩
theorem IsClosedDisc.isPreconnected_diff_frontier (hS : IsClosedSurface S) {D : Set S}
    (hD : IsClosedDisc D) : IsPreconnected (D \ frontier D) := by
  obtain ⟨h, g, -, hg, hhD, hgD, hl, hr, -⟩ := IsClosedDisc.exists_chart hD
  have hgb : ContinuousOn g (ball 0 1) := hg.mono ball_subset_closedBall
  have hinj : InjOn g (ball 0 1) := by
    intro a ha b hb hab
    have ha' := hr (ball_subset_closedBall ha)
    have hb' := hr (ball_subset_closedBall hb)
    rw [← ha', ← hb']
    exact congrArg h hab
  have hO := isOpen_image_ball hS hgb hinj
  have hsub : g '' ball 0 1 ⊆ D := by
    rintro _ ⟨z, hz, rfl⟩
    exact hgD (ball_subset_closedBall hz)
  have hpre : IsPreconnected (g '' ball 0 1) :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image g hgb
  refine hpre.subset_closure ?_ ?_
  · intro y hy
    refine ⟨hsub hy, fun hfr => hfr.2 ?_⟩
    exact interior_maximal hsub hO hy
  · rintro y ⟨hy, -⟩
    have hz := hhD hy
    have hzc : h y ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact hz
    have hwithin : ContinuousWithinAt g (ball 0 1) (h y) :=
      (hg (h y) hz).mono ball_subset_closedBall
    have := hwithin.mem_closure_image hzc
    rwa [hl hy] at this
theorem subset_or_disjoint_of_frontier {X A : Set S} (hX : IsClosed X) (hA : IsPreconnected A)
    (hdis : Disjoint A (frontier X)) : A ⊆ X ∨ Disjoint A X := by
  have hcov : A ⊆ interior X ∪ Xᶜ := by
    intro y hy
    by_cases hyX : y ∈ X
    · refine Or.inl ?_
      by_contra hi
      exact disjoint_left.mp hdis hy ⟨subset_closure hyX, hi⟩
    · exact Or.inr hyX
  by_cases hm : (A ∩ X).Nonempty
  · left
    obtain ⟨x, hxA, hxX⟩ := hm
    have hxi : x ∈ interior X := (hcov hxA).resolve_right fun h => h hxX
    intro y hy
    by_contra hyX
    obtain ⟨z, -, hz₁, hz₂⟩ := hA _ _ isOpen_interior hX.isOpen_compl hcov ⟨x, hxA, hxi⟩ ⟨y, hy, hyX⟩
    exact hz₂ (interior_subset hz₁)
  · exact Or.inr (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hm))
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval

variable {S : Type} [TopologicalSpace S]
theorem subBd_eq_frontier (X : Set S) : subBd X = frontier X := by
  rw [frontier_eq_closure_inter_closure, subBd, compl_eq_univ_sdiff]
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface Metric GraphMinor.Hypergraph

variable {S : Type} [TopologicalSpace S]
theorem IsClosedDisc.frontier_eq_discBd (hS : IsClosedSurface S) {D : Set S} (hD : IsClosedDisc D) :
    frontier D = discBd D := by
  have : T2Space S := hS.2.1
  have hman : ∀ x : S, IsManifoldPoint x := (IsClosedSurface.isSurface hS).2.2
  have hcl : IsClosed D := hD.isCompact.isClosed
  obtain ⟨h, g, c⟩ := hD.exists_isChart
  obtain ⟨u1, -⟩ := c.union_ball
  have hO := c.isOpen_image_ball hman
  have hsub : g '' ball 0 1 ⊆ D := fun x hx => u1 ▸ Or.inl hx
  apply subset_antisymm
  · intro x hx
    have hxD : x ∈ D := hcl.frontier_subset hx
    rw [← u1] at hxD
    rcases hxD with h' | h'
    · exact absurd (interior_maximal hsub hO h') hx.2
    · exact h'
  · intro x hx
    have hxD : x ∈ D := discBd_subset _ hx
    refine ⟨subset_closure hxD, fun hint => ?_⟩
    obtain ⟨U, hU, hxU, ⟨f⟩⟩ := hS.2.2 x
    classical
    let G : ℂ → S := fun w =>
      if hw : complexPlane w ∈ OpenUnitDisc then (f.symm ⟨_, hw⟩).1 else x
    let M : Set ℂ := complexPlane ⁻¹' OpenUnitDisc
    have hMo : IsOpen M := by
      have : IsOpen OpenUnitDisc := by
        exact Metric.isOpen_ball
      exact this.preimage complexPlane.continuous
    have hG : ∀ w (hw : w ∈ M), G w = (f.symm ⟨_, hw⟩).1 := fun w hw => by
      have hw' : complexPlane w ∈ OpenUnitDisc := hw
      simp only [G, hw', dite_true]
    have hGc : ContinuousOn G M := by
      rw [continuousOn_iff_continuous_domRestrict]
      have : M.domRestrict G = fun w : M => (f.symm ⟨complexPlane w.1, w.2⟩).1 := by
        ext w
        exact hG w.1 w.2
      rw [this]
      refine continuous_subtype_val.comp (f.symm.continuous.comp ?_)
      exact Continuous.subtype_mk (complexPlane.continuous.comp continuous_subtype_val) _
    have hGi : InjOn G M := by
      intro a ha b hb hab
      rw [hG a ha, hG b hb] at hab
      have h₁ := f.symm.injective (Subtype.ext hab)
      exact complexPlane.injective (congrArg Subtype.val h₁)
    let B : Set ℂ := M ∩ G ⁻¹' interior D
    have hBo : IsOpen B := hGc.isOpen_inter_preimage hMo isOpen_interior
    have hBD : MapsTo G B D := fun w hw => interior_subset hw.2
    have hHc : ContinuousOn (h ∘ G) B := c.hc.comp (hGc.mono inter_subset_left) hBD
    have hHi : InjOn (h ∘ G) B := by
      intro a ha b hb hab
      apply hGi ha.1 hb.1
      have := congrArg g hab
      simpa [c.gh (hBD ha), c.gh (hBD hb)] using this
    have hOpen := isOpen_image_of_injOn hBo hHc hHi
    set w₀ : ℂ := complexPlane.symm (f ⟨x, hxU⟩).1 with hw₀
    have hw₀M : w₀ ∈ M := by
      change complexPlane w₀ ∈ OpenUnitDisc
      rw [hw₀, LinearIsometryEquiv.apply_symm_apply]
      exact (f ⟨x, hxU⟩).2
    have hGw : G w₀ = x := by
      rw [hG w₀ hw₀M]
      have : (⟨complexPlane w₀, hw₀M⟩ : OpenUnitDisc) = f ⟨x, hxU⟩ := by
        apply Subtype.ext
        change complexPlane w₀ = _
        rw [hw₀, LinearIsometryEquiv.apply_symm_apply]
      rw [this, f.symm_apply_apply]
    have hw₀B : w₀ ∈ B := ⟨hw₀M, show G w₀ ∈ interior D from hGw ▸ hint⟩
    have hball : h x ∈ interior (closedBall (0 : ℂ) 1) := by
      refine mem_interior.mpr ⟨_, ?_, hOpen, ⟨w₀, hw₀B, by simp [hGw]⟩⟩
      rintro _ ⟨w, hw, rfl⟩
      exact c.hm (hBD hw)
    rw [interior_closedBall _ one_ne_zero] at hball
    have hsph : h x ∈ sphere (0 : ℂ) 1 := c.bd ▸ mem_image_of_mem h hx
    rw [mem_ball, mem_sphere.mp hsph] at hball
    exact lt_irrefl _ hball
theorem IsClosedDisc.subset_closure_diff_frontier (hS : IsClosedSurface S) {D : Set S}
    (hD : IsClosedDisc D) : D ⊆ closure (D \ frontier D) := by
  have : T2Space S := hS.2.1
  have hman : ∀ x : S, IsManifoldPoint x := (IsClosedSurface.isSurface hS).2.2
  obtain ⟨h, g, c⟩ := hD.exists_isChart
  obtain ⟨u1, -⟩ := c.union_ball
  have hO := c.isOpen_image_ball hman
  have hsub : g '' ball 0 1 ⊆ D := fun x hx => u1 ▸ Or.inl hx
  have hin : g '' ball 0 1 ⊆ D \ frontier D := fun x hx =>
    ⟨hsub hx, fun hfr => hfr.2 (interior_maximal hsub hO hx)⟩
  intro y hy
  refine closure_mono hin ?_
  have hz := c.hm hy
  have hzc : h y ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]
    exact hz
  have hwithin : ContinuousWithinAt g (ball 0 1) (h y) :=
    (c.gc (h y) hz).mono ball_subset_closedBall
  have := hwithin.mem_closure_image hzc
  rwa [c.gh hy] at this
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval

noncomputable def arcParam (z : Circle) : C(I, Circle) :=
  ⟨fun t => z * Circle.exp (2 * Real.pi * t), by fun_prop⟩
@[simp] theorem arcParam_zero (z : Circle) : arcParam z 0 = z := by
  simp [arcParam]
@[simp] theorem arcParam_one (z : Circle) : arcParam z 1 = z := by
  simp [arcParam, Circle.exp_two_pi]
theorem arcParam_surjective (z : Circle) : Function.Surjective (arcParam z) := by
  intro w
  set θ : ℝ := Complex.arg (z⁻¹ * w : Circle) with hθ
  have hexp : Circle.exp θ = z⁻¹ * w := Circle.exp_arg _
  have hlo : -Real.pi < θ := Complex.neg_pi_lt_arg _
  have hhi : θ ≤ Real.pi := Complex.arg_le_pi _
  have hpi := Real.pi_pos
  by_cases h : 0 ≤ θ
  · refine ⟨⟨θ / (2 * Real.pi), by positivity, ?_⟩, ?_⟩
    · rw [div_le_one (by positivity)]
      linarith
    · have : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by field_simp
      simp [arcParam, this, hexp]
  · push Not at h
    refine ⟨⟨θ / (2 * Real.pi) + 1, ?_, ?_⟩, ?_⟩
    · have : -1 ≤ θ / (2 * Real.pi) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      linarith
    · have : θ / (2 * Real.pi) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h.le (by positivity)
      linarith
    · have : 2 * Real.pi * (θ / (2 * Real.pi) + 1) = θ + 2 * Real.pi := by field_simp
      simp [arcParam, this, Circle.exp_add, Circle.exp_two_pi, hexp]
theorem arcParam_eq_iff (z : Circle) {s t : I} (h : arcParam z s = arcParam z t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  have h' : Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * t) :=
    mul_left_cancel (a := z) h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h'
  have hpi := Real.pi_pos
  have hst : (s : ℝ) = t + m := by
    have : 2 * Real.pi * ((s : ℝ) - t - m) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left (by positivity)
    linarith
  have hs0 := s.2.1
  have hs1 := s.2.2
  have ht0 := t.2.1
  have ht1 := t.2.2
  have hmle : (m : ℝ) ≤ 1 := by linarith
  have hmge : (-1 : ℝ) ≤ m := by linarith
  have h1 : m ≤ 1 := by exact_mod_cast hmle
  have h2 : -1 ≤ m := by exact_mod_cast hmge
  have hm3 : m = 0 ∨ m = 1 ∨ m = -1 := by omega
  rcases hm3 with rfl | rfl | rfl
  · left
    exact Subtype.ext (by simpa using hst)
  · right; right
    simp only [Int.cast_one] at hst
    exact ⟨Subtype.ext (show (s : ℝ) = 1 by linarith), Subtype.ext (show (t : ℝ) = 0 by linarith)⟩
  · right; left
    simp only [Int.cast_neg, Int.cast_one] at hst
    exact ⟨Subtype.ext (show (s : ℝ) = 0 by linarith), Subtype.ext (show (t : ℝ) = 1 by linarith)⟩
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface Metric

variable {S : Type} [TopologicalSpace S]
section Glue
variable {A B : Set S} {X Y : Set S}
theorem subset_or_subset_of_closed {C : Set S} (hC : IsPreconnected C) (hX : IsClosed X)
    (hY : IsClosed Y) (hsub : C ⊆ X ∪ Y) (hdis : ∀ x ∈ C, x ∈ X → x ∉ Y) : C ⊆ X ∨ C ⊆ Y := by
  by_contra hno
  push Not at hno
  obtain ⟨hnX, hnY⟩ := hno
  obtain ⟨y, hyC, hyX⟩ := not_subset.mp hnX
  obtain ⟨x, hxC, hxY⟩ := not_subset.mp hnY
  have hxX : x ∈ X := (hsub hxC).resolve_right hxY
  have hyY : y ∈ Y := (hsub hyC).resolve_left hyX
  obtain ⟨z, hzC, hzX, hzY⟩ := isPreconnected_closed_iff.mp hC X Y hX hY hsub ⟨x, hxC, hxX⟩
    ⟨y, hyC, hyY⟩
  exact hdis z hzC hzX hzY
end Glue
theorem arcComponentsIn_union {U₁ U₂ A B : Set S} (h₁ : IsClosed U₁) (h₂ : IsClosed U₂)
    (hA : A ⊆ U₁) (hB : B ⊆ U₂) (hAB : ∀ x ∈ A ∪ B, x ∈ U₁ → x ∉ U₂) :
    arcComponentsIn (A ∪ B) = arcComponentsIn A ∪ arcComponentsIn B := by
  have hdisj : ∀ x, x ∈ A → x ∈ B → False := fun x h h' =>
    hAB x (Or.inl h) (hA h) (hB h')
  have hsplit : ∀ {C : Set S}, IsPathConnected C → C ⊆ A ∪ B → C ⊆ A ∨ C ⊆ B := by
    intro C hC hsub
    have hc : C ⊆ U₁ ∪ U₂ := hsub.trans (union_subset_union hA hB)
    rcases subset_or_subset_of_closed hC.isConnected.isPreconnected h₁ h₂ hc
      (fun x hx => hAB x (hsub hx)) with h | h
    · refine Or.inl fun x hx => (hsub hx).resolve_right fun hxB => ?_
      exact hAB x (hsub hx) (h hx) (hB hxB)
    · refine Or.inr fun x hx => (hsub hx).resolve_left fun hxA => ?_
      exact hAB x (hsub hx) (hA hxA) (h hx)
  ext C
  constructor
  · rintro ⟨hne, hsub, hp, hmax⟩
    rcases hsplit hp hsub with h | h
    · exact Or.inl ⟨hne, h, hp, fun D hD hpD hCD => hmax D (hD.trans subset_union_left) hpD hCD⟩
    · exact Or.inr ⟨hne, h, hp, fun D hD hpD hCD => hmax D (hD.trans subset_union_right) hpD hCD⟩
  · rintro (⟨hne, hsub, hp, hmax⟩ | ⟨hne, hsub, hp, hmax⟩)
    · refine ⟨hne, hsub.trans subset_union_left, hp, fun D hD hpD hCD => ?_⟩
      obtain ⟨x, hx⟩ := hne
      rcases hsplit hpD hD with h | h
      · exact hmax D h hpD hCD
      · exact (hdisj x (hsub hx) (h (hCD hx))).elim
    · refine ⟨hne, hsub.trans subset_union_right, hp, fun D hD hpD hCD => ?_⟩
      obtain ⟨x, hx⟩ := hne
      rcases hsplit hpD hD with h | h
      · exact (hdisj x (h (hCD hx)) (hsub hx)).elim
      · exact hmax D h hpD hCD
theorem glue_sdiff {Γ₁ Γ₂ : Drawing S} (h : Γ₁.U ∩ Γ₂.U ⊆ Γ₁.V ∩ Γ₂.V) :
    (Γ₁.U ∪ Γ₂.U) \ (Γ₁.V ∪ Γ₂.V) = (Γ₁.U \ Γ₁.V) ∪ (Γ₂.U \ Γ₂.V) := by
  ext x
  constructor
  · rintro ⟨hx | hx, hn⟩
    · exact Or.inl ⟨hx, fun h' => hn (Or.inl h')⟩
    · exact Or.inr ⟨hx, fun h' => hn (Or.inr h')⟩
  · rintro (⟨hx, hn⟩ | ⟨hx, hn⟩)
    · refine ⟨Or.inl hx, ?_⟩
      rintro (h' | h')
      · exact hn h'
      · exact hn (h ⟨hx, Γ₂.V_subset_U h'⟩).1
    · refine ⟨Or.inr hx, ?_⟩
      rintro (h' | h')
      · exact hn (h ⟨Γ₁.V_subset_U h', hx⟩).2
      · exact hn h'
theorem glue_arc {Γ₁ Γ₂ : Drawing S} (h : Γ₁.U ∩ Γ₂.U ⊆ Γ₁.V ∩ Γ₂.V) :
    arcComponentsIn ((Γ₁.U ∪ Γ₂.U) \ (Γ₁.V ∪ Γ₂.V)) =
      arcComponentsIn (Γ₁.U \ Γ₁.V) ∪ arcComponentsIn (Γ₂.U \ Γ₂.V) := by
  rw [glue_sdiff h]
  refine arcComponentsIn_union Γ₁.isClosed_U Γ₂.isClosed_U sdiff_subset sdiff_subset ?_
  rintro x (⟨-, hn⟩ | ⟨-, hn⟩) hx₁ hx₂
  · exact hn (h ⟨hx₁, hx₂⟩).1
  · exact hn (h ⟨hx₁, hx₂⟩).2
def _root_.GraphMinor.Surface.Drawing.glue (Γ₁ Γ₂ : Drawing S) (h : Γ₁.U ∩ Γ₂.U ⊆ Γ₁.V ∩ Γ₂.V) : Drawing S where
  U := Γ₁.U ∪ Γ₂.U
  V := Γ₁.V ∪ Γ₂.V
  V_subset_U := union_subset_union Γ₁.V_subset_U Γ₂.V_subset_U
  isClosed_U := Γ₁.isClosed_U.union Γ₂.isClosed_U
  finite_V := Γ₁.finite_V.union Γ₂.finite_V
  finite_edges := by
    rw [glue_arc h]
    exact Γ₁.finite_edges.union Γ₂.finite_edges
  edge_cond := by
    intro e he
    rw [glue_arc h] at he
    rcases he with he | he
    · have hcap : closure e ∩ (Γ₁.V ∪ Γ₂.V) = closure e ∩ Γ₁.V := by
        ext x
        constructor
        · rintro ⟨hx, hv | hv⟩
          · exact ⟨hx, hv⟩
          · exact ⟨hx, (h ⟨Γ₁.closure_subset_U he hx, Γ₂.V_subset_U hv⟩).1⟩
        · exact fun hx => ⟨hx.1, Or.inl hx.2⟩
      rw [hcap]
      exact Γ₁.edge_cond e he
    · have hcap : closure e ∩ (Γ₁.V ∪ Γ₂.V) = closure e ∩ Γ₂.V := by
        ext x
        constructor
        · rintro ⟨hx, hv | hv⟩
          · exact ⟨hx, (h ⟨Γ₁.V_subset_U hv, Γ₂.closure_subset_U he hx⟩).2⟩
          · exact ⟨hx, hv⟩
        · exact fun hx => ⟨hx.1, Or.inr hx.2⟩
      rw [hcap]
      exact Γ₂.edge_cond e he
theorem _root_.GraphMinor.Surface.Drawing.glue_E {Γ₁ Γ₂ : Drawing S} (h : Γ₁.U ∩ Γ₂.U ⊆ Γ₁.V ∩ Γ₂.V) :
    (Γ₁.glue Γ₂ h).E = Γ₁.E ∪ Γ₂.E :=
  glue_arc h
theorem isOArc_union [T2Space S] {L₁ L₂ : Set S} {a b : S} (h₁ : IsLineWithEnds L₁ a b)
    (h₂ : IsLineWithEnds L₂ a b) (hcap : L₁ ∩ L₂ ⊆ {a, b}) : IsOArc (L₁ ∪ L₂) := by
  obtain ⟨f₁, a₁, b₁⟩ := h₁
  obtain ⟨f₂, a₂, b₂⟩ := h₂
  let I := unitInterval
  let up : I → I := fun t => Set.projIcc 0 1 zero_le_one (2 * t.1)
  let dn : I → I := fun t => Set.projIcc 0 1 zero_le_one (2 - 2 * t.1)
  let γ : I → S := fun t => if t.1 ≤ 1 / 2 then (f₁ (up t)).1 else (f₂ (dn t)).1
  have hup : ∀ t : I, t.1 ≤ 1 / 2 → (up t).1 = 2 * t.1 := fun t ht => by
    simp only [up]
    rw [Set.projIcc_of_mem zero_le_one ⟨by have := t.2.1; positivity, by linarith⟩]
  have hdn : ∀ t : I, 1 / 2 ≤ t.1 → (dn t).1 = 2 - 2 * t.1 := fun t ht => by
    simp only [dn]
    rw [Set.projIcc_of_mem zero_le_one ⟨by have := t.2.2; linarith, by linarith⟩]
  have hγ : Continuous γ := by
    refine Continuous.if_le ?_ ?_ continuous_subtype_val continuous_const ?_
    · exact continuous_subtype_val.comp (f₁.continuous.comp (by fun_prop))
    · exact continuous_subtype_val.comp (f₂.continuous.comp (by fun_prop))
    · intro t ht
      have e₁ : up t = 1 := Subtype.ext (by rw [hup t ht.le]; rw [ht]; norm_num)
      have e₂ : dn t = 1 := Subtype.ext (by rw [hdn t ht.ge]; rw [ht]; norm_num)
      rw [e₁, e₂, b₁, b₂]
  have hγ₀ : ∀ t : I, t.1 ≤ 1 / 2 → γ t = (f₁ (up t)).1 := fun t ht => by simp only [γ, ht, ite_true]
  have hγ₁ : ∀ t : I, ¬ t.1 ≤ 1 / 2 → γ t = (f₂ (dn t)).1 := fun t ht => by
    simp only [γ, ht, ite_false]
  have hup0 : ∀ t : I, t.1 ≤ 1 / 2 → up t = 0 → t = 0 := fun t ht h => by
    have := congrArg Subtype.val h
    rw [hup t ht] at this
    exact Subtype.ext (by simpa using this)
  have hup1 : ∀ t : I, t.1 ≤ 1 / 2 → up t = 1 → t.1 = 1 / 2 := fun t ht h => by
    have := congrArg Subtype.val h
    rw [hup t ht] at this
    have h' : 2 * t.1 = 1 := this
    linarith
  have hdn0 : ∀ t : I, ¬ t.1 ≤ 1 / 2 → dn t = 0 → t = 1 := fun t ht h => by
    have := congrArg Subtype.val h
    rw [hdn t (le_of_not_ge ht)] at this
    have h' : 2 - 2 * t.1 = 0 := this
    exact Subtype.ext (by show t.1 = 1; linarith)
  have hdn1 : ∀ t : I, ¬ t.1 ≤ 1 / 2 → dn t ≠ 1 := fun t ht h => by
    have := congrArg Subtype.val h
    rw [hdn t (le_of_not_ge ht)] at this
    have h' : 2 - 2 * t.1 = 1 := this
    exact ht (by linarith)
  have cross : ∀ s t : I, s.1 ≤ 1 / 2 → ¬ t.1 ≤ 1 / 2 → γ s = γ t → s = 0 ∧ t = 1 := by
    intro s t hs ht h
    rw [hγ₀ s hs, hγ₁ t ht] at h
    have hmem : (f₁ (up s)).1 ∈ L₁ ∩ L₂ := ⟨(f₁ _).2, h ▸ (f₂ _).2⟩
    rcases hcap hmem with h' | h'
    · have e₁ : up s = 0 := f₁.injective (Subtype.ext (h'.trans a₁.symm))
      have e₂ : dn t = 0 := f₂.injective (Subtype.ext ((h.symm.trans h').trans a₂.symm))
      exact ⟨hup0 s hs e₁, hdn0 t ht e₂⟩
    · have e₂ : dn t = 1 := f₂.injective (Subtype.ext ((h.symm.trans h').trans b₂.symm))
      exact absurd e₂ (hdn1 t ht)
  have hinj : ∀ s t : I, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
    intro s t h
    by_cases hs : s.1 ≤ 1 / 2 <;> by_cases ht : t.1 ≤ 1 / 2
    · rw [hγ₀ s hs, hγ₀ t ht] at h
      have e : up s = up t := f₁.injective (Subtype.ext h)
      have := congrArg Subtype.val e
      rw [hup s hs, hup t ht] at this
      exact Or.inl (Subtype.ext (by linarith))
    · exact Or.inr (Or.inl (cross s t hs ht h))
    · obtain ⟨e₁, e₂⟩ := cross t s ht hs h.symm
      exact Or.inr (Or.inr ⟨e₂, e₁⟩)
    · rw [hγ₁ s hs, hγ₁ t ht] at h
      have e : dn s = dn t := f₂.injective (Subtype.ext h)
      have := congrArg Subtype.val e
      rw [hdn s (le_of_not_ge hs), hdn t (le_of_not_ge ht)] at this
      exact Or.inl (Subtype.ext (by linarith))
  have hγ01 : γ 0 = γ 1 := by
    have e₀ : up 0 = 0 := Subtype.ext (by rw [hup 0 (by norm_num)]; simp)
    have e₁ : dn 1 = 0 := Subtype.ext (by rw [hdn 1 (by norm_num)]; norm_num)
    rw [hγ₀ 0 (by norm_num), hγ₁ 1 (by norm_num), e₀, e₁, a₁, a₂]
  let q : I → Circle := arcParam 1
  have hq : Continuous q := (arcParam 1).continuous
  have hqs : Function.Surjective q := arcParam_surjective 1
  have hqq : Topology.IsQuotientMap q := hq.isClosedMap.isQuotientMap hq hqs
  let G : Circle → S := fun z => γ (Function.surjInv hqs z)
  have hGq : G ∘ q = γ := by
    funext t
    have hsi : q (Function.surjInv hqs (q t)) = q t := Function.surjInv_eq hqs _
    show γ (Function.surjInv hqs (q t)) = γ t
    rcases arcParam_eq_iff 1 hsi with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h]
    · rw [h₁, h₂, hγ01]
    · rw [h₁, h₂, hγ01]
  have hG : Continuous G := hqq.continuous_iff.mpr (hGq ▸ hγ)
  have hGi : Function.Injective G := by
    intro z w h
    rw [← Function.surjInv_eq hqs z, ← Function.surjInv_eq hqs w]
    rcases hinj _ _ h with h' | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h']
    · rw [h₁, h₂]
      show arcParam 1 0 = arcParam 1 1
      simp
    · rw [h₁, h₂]
      show arcParam 1 1 = arcParam 1 0
      simp
  have hrange : range G = L₁ ∪ L₂ := by
    have hγr : range γ = L₁ ∪ L₂ := by
      apply subset_antisymm
      · rintro _ ⟨t, rfl⟩
        by_cases ht : t.1 ≤ 1 / 2
        · rw [hγ₀ t ht]
          exact Or.inl (f₁ _).2
        · rw [hγ₁ t ht]
          exact Or.inr (f₂ _).2
      · rintro x (hx | hx)
        · obtain ⟨u, hu⟩ := f₁.surjective ⟨x, hx⟩
          let t : I := ⟨u.1 / 2, by have := u.2.1; positivity, by have := u.2.2; linarith⟩
          have ht : t.1 ≤ 1 / 2 := by
            show u.1 / 2 ≤ 1 / 2
            have := u.2.2
            linarith
          have e : up t = u := Subtype.ext (by
            rw [hup t ht]
            show 2 * (u.1 / 2) = u.1
            ring)
          exact ⟨t, by rw [hγ₀ t ht, e, hu]⟩
        · obtain ⟨u, hu⟩ := f₂.surjective ⟨x, hx⟩
          by_cases hu1 : u = 1
          · subst hu1
            have hxb : x = b := by
              have := congrArg Subtype.val hu
              exact this.symm.trans b₂
            let t : I := ⟨1 / 2, by norm_num, by norm_num⟩
            have ht : t.1 ≤ 1 / 2 := le_rfl
            have e : up t = 1 := Subtype.ext (by rw [hup t ht]; show (2 : ℝ) * (1 / 2) = 1; norm_num)
            exact ⟨t, by rw [hγ₀ t ht, e, b₁, hxb]⟩
          · have hu' : u.1 < 1 := lt_of_le_of_ne u.2.2 fun h => hu1 (Subtype.ext h)
            let t : I := ⟨1 - u.1 / 2, by have := u.2.2; linarith, by have := u.2.1; linarith⟩
            have ht : ¬ t.1 ≤ 1 / 2 := by
              show ¬ 1 - u.1 / 2 ≤ 1 / 2
              linarith
            have e : dn t = u := Subtype.ext (by
              rw [hdn t (le_of_not_ge ht)]
              show 2 - 2 * (1 - u.1 / 2) = u.1
              ring)
            exact ⟨t, by rw [hγ₁ t ht, e, hu]⟩
    rw [← hγr, ← hGq, range_comp, hqs.range_eq, image_univ]
  have hemb := hG.isClosedEmbedding hGi
  rw [← hrange]
  exact ⟨hemb.isEmbedding.toHomeomorph⟩
theorem exists_disc_in_openDisc [T2Space S] {r J : Set S} (hr : IsOpenDisc r) (hJ : IsOArc J)
    (hsub : J ⊆ r) : ∃ Δ : Set S, Δ ⊆ r ∧ IsClosedDisc Δ ∧ discBd Δ = J := by
  obtain ⟨-, ⟨φ⟩⟩ := hr
  have hJc : IsCompact J := by
    obtain ⟨f⟩ := hJ
    have : J = range fun x : Circle => (f x).1 := by
      ext y
      constructor
      · intro hy
        obtain ⟨x, hx⟩ := f.surjective ⟨y, hy⟩
        exact ⟨x, by simp [hx]⟩
      · rintro ⟨x, rfl⟩
        exact (f x).2
    rw [this]
    exact isCompact_range (by fun_prop)
  let T : Set r := Subtype.val ⁻¹' J
  have hT : IsCompact T := Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (by
    rw [Subtype.image_preimage_coe]
    rwa [inter_eq_right.mpr hsub])
  have hT' : IsCompact (φ.symm '' T) := hT.image φ.symm.continuous
  have hbd : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ x ∈ φ.symm '' T, ‖(x : EuclideanPlane)‖ ≤ ρ := by
    by_cases hne : (φ.symm '' T).Nonempty
    · obtain ⟨x₀, hx₀, hmax⟩ := hT'.exists_isMaxOn hne
        (f := fun x : OpenUnitDisc => ‖(x : EuclideanPlane)‖) (by fun_prop)
      have hn : ‖(x₀ : EuclideanPlane)‖ < 1 := by
        have := x₀.2
        simpa [OpenUnitDisc] using this
      refine ⟨(‖(x₀ : EuclideanPlane)‖ + 1) / 2, by positivity, by linarith, fun x hx => ?_⟩
      have := hmax hx
      have this' : ‖(x : EuclideanPlane)‖ ≤ ‖(x₀ : EuclideanPlane)‖ := this
      linarith
    · refine ⟨1 / 2, by norm_num, by norm_num, fun x hx => ?_⟩
      exact absurd ⟨x, hx⟩ hne
  obtain ⟨ρ, h0, h1, hρ⟩ := hbd
  have hin : ∀ x : ClosedUnitDisc, ρ • (x : EuclideanPlane) ∈ OpenUnitDisc := by
    intro x
    have hx : ‖(x : EuclideanPlane)‖ ≤ 1 := by
      have := x.2
      simpa [ClosedUnitDisc] using this
    have : ‖ρ • (x : EuclideanPlane)‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg h0.le]
      nlinarith
    simpa [OpenUnitDisc] using this
  let m : ClosedUnitDisc → S := fun x => (φ ⟨ρ • x.1, hin x⟩).1
  have hmc : Continuous m := by
    refine continuous_subtype_val.comp (φ.continuous.comp ?_)
    exact Continuous.subtype_mk (by fun_prop) _
  have hmi : Function.Injective m := by
    intro x y hxy
    have h₁ := φ.injective (Subtype.ext hxy)
    have h₂ : ρ • x.1 = ρ • y.1 := congrArg Subtype.val h₁
    exact Subtype.ext (smul_right_injective _ h0.ne' h₂)
  have : CompactSpace ClosedUnitDisc := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have hemb := hmc.isClosedEmbedding hmi
  have hD : IsClosedDisc (range m) := ⟨hemb.isEmbedding.toHomeomorph⟩
  have hJD : J ⊆ range m := by
    intro y hy
    have hyr := hsub hy
    set z := φ.symm ⟨y, hyr⟩ with hz
    have hzn : ‖(z : EuclideanPlane)‖ ≤ ρ := hρ z ⟨⟨y, hyr⟩, hy, rfl⟩
    have hmem : ρ⁻¹ • (z : EuclideanPlane) ∈ ClosedUnitDisc := by
      have : ‖ρ⁻¹ • (z : EuclideanPlane)‖ ≤ 1 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le]
        exact (inv_mul_le_iff₀ h0).mpr (by simpa using hzn)
      simpa [ClosedUnitDisc] using this
    refine ⟨⟨_, hmem⟩, ?_⟩
    have heq : (⟨ρ • (ρ⁻¹ • (z : EuclideanPlane)), hin ⟨_, hmem⟩⟩ : OpenUnitDisc) = z :=
      Subtype.ext (smul_inv_smul₀ h0.ne' _)
    show (φ _).1 = y
    rw [heq, hz, φ.apply_symm_apply]
  obtain ⟨Δ, ⟨hsubΔ, hd, hb, -⟩, -⟩ := disc_oArc (range m) J hD hJD hJ
  refine ⟨Δ, hsubΔ.trans ?_, hd, hb⟩
  rintro _ ⟨x, rfl⟩
  exact (φ _).2
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval

variable {S : Type} [TopologicalSpace S]
theorem isLine_range [T2Space S] {g : I → S} (hg : Continuous g) (hi : Function.Injective g) :
    IsLineWithEnds (range g) (g 0) (g 1) := by
  have hemb := hg.isClosedEmbedding hi
  let f : I ≃ₜ range g := hemb.isEmbedding.toHomeomorph
  exact ⟨f, rfl, rfl⟩
section LineDrawing
variable [T2Space S] {K : Set S} {c x : S}
omit [T2Space S] in
theorem exists_line_param (hK : IsLineWithEnds K c x) :
    ∃ g : I → S, Continuous g ∧ range g = K ∧ K \ {c, x} = g '' Ioo (0 : I) 1 := by
  obtain ⟨f, h0, h1⟩ := hK
  refine ⟨fun t => (f t).1, by fun_prop, ?_, ?_⟩
  · ext y
    exact ⟨by rintro ⟨t, rfl⟩; exact (f t).2, fun hy => ⟨f.symm ⟨y, hy⟩, by simp⟩⟩
  ext y
  constructor
  · rintro ⟨hy, hn⟩
    refine ⟨f.symm ⟨y, hy⟩, ⟨?_, ?_⟩, by simp⟩
    · refine unitInterval.pos_iff_ne_zero.mpr fun h => hn (Or.inl ?_)
      have := congrArg f h
      simp only [Homeomorph.apply_symm_apply] at this
      exact (congrArg Subtype.val this).trans h0
    · refine lt_of_le_of_ne (unitInterval.le_one _) fun h => hn (Or.inr ?_)
      have := congrArg f h
      simp only [Homeomorph.apply_symm_apply] at this
      exact (congrArg Subtype.val this).trans h1
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨(f t).2, ?_⟩
    rintro (h | h)
    · exact ht0.ne' (f.injective (Subtype.ext (h.trans h0.symm)))
    · exact ht1.ne (f.injective (Subtype.ext (h.trans h1.symm)))
omit [T2Space S] in
theorem isPathConnected_sdiff_pair (hK : IsLineWithEnds K c x) : IsPathConnected (K \ {c, x}) := by
  obtain ⟨g, hg, -, hEq⟩ := exists_line_param hK
  rw [hEq]
  have hI : Ioo (0 : I) 1 = projIcc 0 1 zero_le_one '' Ioo (0 : ℝ) 1 := by
    ext t
    constructor
    · intro ht
      refine ⟨t, ⟨ht.1, ht.2⟩, ?_⟩
      exact projIcc_val _ t
    · rintro ⟨u, hu, rfl⟩
      rw [mem_Ioo, ← Subtype.coe_lt_coe, ← Subtype.coe_lt_coe,
        projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hu)]
      exact hu
  have hcon : IsPathConnected (Ioo (0 : I) 1) := by
    rw [hI]
    exact ((convex_Ioo (0 : ℝ) 1).isPathConnected (by norm_num)).image continuous_projIcc
  exact hcon.image hg
theorem closure_sdiff_pair (hK : IsLineWithEnds K c x) : closure (K \ {c, x}) = K := by
  obtain ⟨g, hg, hr, hEq⟩ := exists_line_param hK
  have hKc : IsClosed K := hr ▸ (isCompact_range hg).isClosed
  apply subset_antisymm (closure_minimal sdiff_subset hKc)
  rw [hEq, ← hr]
  rintro _ ⟨t, rfl⟩
  have ht : t ∈ closure (Ioo (0 : I) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨t.2.1, t.2.2⟩
  exact map_mem_closure hg ht fun s hs => ⟨s, hs, rfl⟩
noncomputable def lineDrawing (hK : IsLineWithEnds K c x) (hcx : c ≠ x) : Drawing S where
  U := K
  V := {c, x}
  V_subset_U := by
    obtain ⟨f, h0, h1⟩ := hK
    rintro y (rfl | rfl)
    · exact h0 ▸ (f 0).2
    · exact h1 ▸ (f 1).2
  isClosed_U := by
    rw [← closure_sdiff_pair hK]
    exact isClosed_closure
  finite_V := by simp
  finite_edges := by
    refine (finite_singleton (K \ {c, x})).subset ?_
    rintro C ⟨-, hsub, -, hmax⟩
    exact (hmax _ Subset.rfl (isPathConnected_sdiff_pair hK) hsub).symm ▸ rfl
  edge_cond := by
    rintro C ⟨-, hsub, -, hmax⟩
    have hC : C = K \ {c, x} := (hmax _ Subset.rfl (isPathConnected_sdiff_pair hK) hsub).symm
    subst hC
    rw [closure_sdiff_pair hK]
    refine Or.inl ⟨c, x, hcx, ?_, hK⟩
    apply inter_eq_right.mpr
    obtain ⟨f, h0, h1⟩ := hK
    rintro y (rfl | rfl)
    · exact h0 ▸ (f 0).2
    · exact h1 ▸ (f 1).2
end LineDrawing
variable [T2Space S] {K : Set S} {c x : S}
def PreRad (Γ : PaintingOrDrawing S) (Γ' : Drawing S) : Prop :=
  Γ.IsTwoCell ∧ Γ.IsPreRadialDrawing Γ'
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval

variable {S : Type} [TopologicalSpace S]
theorem subset_of_component [T2Space S] {F T A₁ A₂ : Set S} (hF : IsOArc F) {s t : S} (hst : s ≠ t)
    (hs : s ∈ F) (ht : t ∈ F) (hT : IsPreconnected T) (hTF : T ⊆ F) (hsT : s ∈ T) (htT : t ∈ T)
    (hne : A₁ ≠ A₂) (hcomp : componentsIn (F \ {s, t}) = {A₁, A₂}) (hsub : T \ {s, t} ⊆ A₁) :
    A₁ ⊆ T := by
  classical
  obtain ⟨φ⟩ := hF
  let ι : Circle → S := fun w => (φ w).1
  have hι : Continuous ι := by fun_prop
  have hinj : Function.Injective ι := fun u w h => φ.injective (Subtype.ext h)
  have hr : ∀ y ∈ F, ∃ w, ι w = y := fun y hy => ⟨φ.symm ⟨y, hy⟩, by simp [ι]⟩
  obtain ⟨a, rfl⟩ := hr s hs
  obtain ⟨b, rfl⟩ := hr t ht
  have hab : a ≠ b := fun h => hst (congrArg ι h)
  have hA₁ : A₁ ∈ componentsIn (F \ {ι a, ι b}) := by rw [hcomp]; simp
  have hA₂ : A₂ ∈ componentsIn (F \ {ι a, ι b}) := by rw [hcomp]; simp
  have harc : ∀ c d : Circle, (c = a ∧ d = b ∨ c = b ∧ d = a) →
      ι '' circleOpenArc c d ⊆ F \ {ι a, ι b} := by
    rintro c d hor _ ⟨w, hw, rfl⟩
    refine ⟨(φ w).2, ?_⟩
    have h₁ : w ∈ ({a, b}ᶜ : Set Circle) := by
      rw [compl_pair_eq_union_circleOpenArc hab]
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl hw
      · exact Or.inr hw
    rintro (h | h)
    · exact h₁ (Or.inl (hinj h))
    · exact h₁ (Or.inr (hinj h))
  have hconn : ∀ c d : Circle, IsPreconnected (ι '' circleOpenArc c d) := fun c d =>
    (isPathConnected_circleOpenArc c d).isConnected.isPreconnected.image _ hι.continuousOn
  have hdisj : ∀ y, y ∈ A₁ → y ∉ A₂ := by
    intro y hy hy'
    obtain ⟨u, -, rfl⟩ := hA₁
    obtain ⟨u', -, rfl⟩ := hA₂
    exact hne (by rw [connectedComponentIn_eq hy, connectedComponentIn_eq hy'])
  have hin : ∀ {A X : Set S}, A ∈ componentsIn (F \ {ι a, ι b}) → IsPreconnected X →
      X ⊆ F \ {ι a, ι b} → (X ∩ A).Nonempty → X ⊆ A := by
    rintro A X ⟨u, -, rfl⟩ hX hXs ⟨y, hyX, hyA⟩
    rw [connectedComponentIn_eq hyA]
    exact hX.subset_connectedComponentIn hyX hXs
  have hsplit : ∀ u : Circle, ι u ∉ ({ι a, ι b} : Set S) →
      u ∈ circleOpenArc a b ∨ u ∈ circleOpenArc b a := by
    intro u hu
    have : u ∈ ({a, b}ᶜ : Set Circle) := by
      rintro (h | h)
      · exact hu (Or.inl (congrArg ι h))
      · exact hu (Or.inr (congrArg ι h))
    rwa [compl_pair_eq_union_circleOpenArc hab] at this
  by_contra hn
  obtain ⟨z, hzA, hzT⟩ := not_subset.mp hn
  have hzF : z ∈ F \ {ι a, ι b} := by
    obtain ⟨u, hu, rfl⟩ := hA₁
    exact connectedComponentIn_subset _ _ hzA
  obtain ⟨w, rfl⟩ := hr z hzF.1
  have key : ∀ c d : Circle, (c = a ∧ d = b ∨ c = b ∧ d = a) → w ∈ circleOpenArc c d → False := by
    intro c d hor hw
    have hcd : c ≠ d := by
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab
      · exact hab.symm
    have hor' : d = a ∧ c = b ∨ d = b ∧ c = a := by tauto
    have hsplit' : ∀ u : Circle, ι u ∉ ({ι a, ι b} : Set S) →
        u ∈ circleOpenArc c d ∨ u ∈ circleOpenArc d c := by
      intro u hu
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsplit u hu
      · exact (hsplit u hu).symm
    have hX : ι '' circleOpenArc c d ⊆ A₁ :=
      hin hA₁ (hconn c d) (harc c d hor) ⟨ι w, ⟨w, hw, rfl⟩, hzA⟩
    have hX' : ι '' circleOpenArc d c ⊆ A₂ := by
      obtain ⟨y, hy⟩ : A₂.Nonempty := by
        obtain ⟨u, hu, rfl⟩ := hA₂
        exact ⟨u, mem_connectedComponentIn hu⟩
      have hyF : y ∈ F \ {ι a, ι b} := by
        obtain ⟨u, hu, rfl⟩ := hA₂
        exact connectedComponentIn_subset _ _ hy
      obtain ⟨u, rfl⟩ := hr y hyF.1
      rcases hsplit' u hyF.2 with h | h
      · exact (hdisj _ (hX ⟨u, h, rfl⟩) hy).elim
      · exact hin hA₂ (hconn d c) (harc d c hor') ⟨ι u, ⟨u, h, rfl⟩, hy⟩
    let C : I → S := fun t => ι (Circle.path c d t)
    have hC : Continuous C := hι.comp (Circle.path c d).continuous
    have hCi : Function.Injective C := fun _ _ h => Circle.path_injective_of_ne hcd (hinj h)
    have hend : ({ι a, ι b} : Set S) ⊆ range C := by
      have h0 : C 0 = ι c := by simp [C]
      have h1 : C 1 = ι d := by simp [C]
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rintro y (rfl | rfl)
        · exact ⟨0, h0⟩
        · exact ⟨1, h1⟩
      · rintro y (rfl | rfl)
        · exact ⟨1, h1⟩
        · exact ⟨0, h0⟩
    have hTr : T ⊆ range C := by
      intro y hy
      by_cases hye : y ∈ ({ι a, ι b} : Set S)
      · exact hend hye
      · obtain ⟨u, rfl⟩ := hr y (hTF hy)
        rcases hsplit' u hye with ⟨t, -, ht⟩ | h
        · exact ⟨t, congrArg ι ht⟩
        · exact (hdisj _ (hsub ⟨hy, hye⟩) (hX' ⟨u, h, rfl⟩)).elim
    have hemb := (hC.isClosedEmbedding hCi).isInducing
    have hpre : IsPreconnected (C ⁻¹' T) := by
      refine hemb.isPreconnected_image.mp ?_
      rwa [image_preimage_eq_of_subset hTr]
    have hm0 : (0 : I) ∈ C ⁻¹' T := by
      have h0 : C 0 = ι c := by simp [C]
      show C 0 ∈ T
      rw [h0]
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have hm1 : (1 : I) ∈ C ⁻¹' T := by
      have h1 : C 1 = ι d := by simp [C]
      show C 1 ∈ T
      rw [h1]
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    obtain ⟨τ, hτ, rfl⟩ := hw
    exact hzT (hpre.Icc_subset hm0 hm1 ⟨unitInterval.nonneg _, unitInterval.le_one _⟩)
  rcases hsplit w hzF.2 with h | h
  · exact key a b (Or.inl ⟨rfl, rfl⟩) h
  · exact key b a (Or.inr ⟨rfl, rfl⟩) h
theorem exists_cap (hS : IsClosedSurface S) {Q : Set S} (hQ : IsClosedDisc Q) {x : S}
    (hx : x ∈ discBd Q) {W : Set S} (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ W', IsOpen W' ∧ x ∈ W' ∧ ∀ (y₁ y₂ : S) (T : Set S), y₁ ≠ y₂ → IsLineWithEnds T y₁ y₂ →
      T ⊆ discBd Q → T ⊆ W' → x ∈ T → x ≠ y₁ → x ≠ y₂ →
      ∃ C Q₁ : Set S, IsLineWithEnds C y₁ y₂ ∧ C ⊆ W ∧ C ⊆ Q ∧ Disjoint (C \ {y₁, y₂}) (discBd Q) ∧
        IsClosedDisc Q₁ ∧ Q₁ ⊆ W ∧ Q₁ ⊆ Q ∧ discBd Q₁ = T ∪ C ∧ Q₁ ∩ discBd Q ⊆ T := by
  classical
  have : T2Space S := hS.2.1
  obtain ⟨φ⟩ := id hQ
  have hbd := disc_boundary Q φ
  rw [hbd] at hx
  obtain ⟨b, hb, rfl⟩ := hx
  have hbn : ‖(b : EuclideanPlane)‖ = 1 := by simpa [UnitCircle] using hb
  let f : ClosedUnitDisc → S := fun z => (φ z).1
  have hf : Continuous f := continuous_subtype_val.comp φ.continuous
  have hfi : Function.Injective f := fun _ _ h => φ.injective (Subtype.ext h)
  have hfmem : ∀ y ∈ Q, ∃ z, f z = y := fun y hy => ⟨φ.symm ⟨y, hy⟩, by simp [f]⟩
  have hopen : IsOpen {z : ClosedUnitDisc | f z ∈ W} := hW.preimage hf
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen b hxW
  let inner' : EuclideanPlane → ℝ := fun z => inner ℝ z (b : EuclideanPlane)
  have hinner : Continuous inner' := by fun_prop
  let η : ℝ := min (δ ^ 2 / 2) 1
  have hη : 0 < η := lt_min (by positivity) one_pos
  have hηle : η ≤ 1 := min_le_right _ _
  let N : Set ClosedUnitDisc := {z | 1 - η < inner' z}
  have hNo : IsOpen N := isOpen_lt continuous_const (hinner.comp continuous_subtype_val)
  have hNW : N ⊆ {z | f z ∈ W} := by
    intro z hz
    refine hball ?_
    have hzn : ‖(z : EuclideanPlane)‖ ≤ 1 := by
      have := z.2
      simpa [ClosedUnitDisc] using this
    have hz' : 1 - η < inner ℝ (z : EuclideanPlane) b := hz
    have h₁ : ‖(z : EuclideanPlane) - b‖ ^ 2 < δ ^ 2 := by
      rw [@norm_sub_sq_real, hbn]
      have : η ≤ δ ^ 2 / 2 := min_le_left _ _
      nlinarith [norm_nonneg (z : EuclideanPlane)]
    have h₂ : ‖(z : EuclideanPlane) - b‖ < δ := lt_of_pow_lt_pow_left₀ 2 hδ.le h₁
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
    exact h₂
  have hfopen : IsOpen ((fun y : Q => φ.symm y) ⁻¹' N) := hNo.preimage φ.symm.continuous
  obtain ⟨W', hW', hWeq⟩ := isOpen_induced_iff.mp hfopen
  have hmem : ∀ z : ClosedUnitDisc, f z ∈ W' ↔ z ∈ N := by
    intro z
    have := congrArg (fun T : Set Q => φ z ∈ T) hWeq
    simpa [f] using this
  have hbN : b ∈ N := by
    show 1 - η < inner ℝ (b : EuclideanPlane) b
    rw [real_inner_self_eq_norm_sq, hbn]
    linarith
  refine ⟨W', hW', (hmem b).mpr hbN, ?_⟩
  intro y₁ y₂ T hy hTline hTb hTW hxT hx₁ hx₂
  have hsubQ : discBd Q ⊆ Q := discBd_subset Q
  have hend : y₁ ∈ T ∧ y₂ ∈ T := by
    obtain ⟨g, h0, h1⟩ := hTline
    exact ⟨h0 ▸ (g 0).2, h1 ▸ (g 1).2⟩
  have hy₁b : y₁ ∈ discBd Q := hTb hend.1
  have hy₂b : y₂ ∈ discBd Q := hTb hend.2
  have hcirc : ∀ y ∈ discBd Q, ∃ z : ClosedUnitDisc, f z = y ∧ ‖(z : EuclideanPlane)‖ = 1 := by
    intro y hy'
    rw [hbd] at hy'
    obtain ⟨z, hz, rfl⟩ := hy'
    exact ⟨z, rfl, by simpa [UnitCircle] using hz⟩
  obtain ⟨z₁, rfl, hz₁⟩ := hcirc y₁ hy₁b
  obtain ⟨z₂, rfl, hz₂⟩ := hcirc y₂ hy₂b
  have hzne : (z₁ : EuclideanPlane) ≠ z₂ := fun h => hy (congrArg f (Subtype.ext h))
  have hdn : ∀ z : EuclideanPlane, z ∈ ClosedUnitDisc ↔ ‖z‖ ≤ 1 := fun z => by simp [ClosedUnitDisc]
  have hseg : ∀ t : I, (1 - (t : ℝ)) • (z₁ : EuclideanPlane) + (t : ℝ) • (z₂ : EuclideanPlane) ∈
      ClosedUnitDisc := by
    intro t
    exact (convex_closedBall (0 : EuclideanPlane) 1) z₁.2 z₂.2 (by linarith [t.2.2]) t.2.1 (by ring)
  let m : I → ClosedUnitDisc := fun t => ⟨_, hseg t⟩
  have hm : Continuous m := Continuous.subtype_mk (by fun_prop) _
  have hmi : Function.Injective m := by
    intro s t h
    have h' := congrArg Subtype.val h
    have h₂ : ((s : ℝ) - t) • ((z₂ : EuclideanPlane) - z₁) = 0 := by
      have h₃ : (1 - (s : ℝ)) • (z₁ : EuclideanPlane) + (s : ℝ) • (z₂ : EuclideanPlane) =
        (1 - (t : ℝ)) • (z₁ : EuclideanPlane) + (t : ℝ) • (z₂ : EuclideanPlane) := h'
      have h₄ : ((s : ℝ) - t) • ((z₂ : EuclideanPlane) - z₁) =
        ((1 - (s : ℝ)) • (z₁ : EuclideanPlane) + (s : ℝ) • (z₂ : EuclideanPlane)) -
        ((1 - (t : ℝ)) • (z₁ : EuclideanPlane) + (t : ℝ) • (z₂ : EuclideanPlane)) := by
        module
      rw [h₄, h₃, sub_self]
    have h₅ := (smul_eq_zero.mp h₂).resolve_right (sub_ne_zero.mpr hzne.symm)
    exact Subtype.ext (by linarith)
  have hm0 : m 0 = z₁ := Subtype.ext (by simp [m])
  have hm1 : m 1 = z₂ := Subtype.ext (by simp [m])
  let C : Set S := range (f ∘ m)
  have hCc : Continuous (f ∘ m) := hf.comp hm
  have hCline : IsLineWithEnds C (f z₁) (f z₂) := by
    have := isLine_range hCc (hfi.comp hmi)
    simpa [hm0, hm1] using this
  have hN₁ : z₁ ∈ N := (hmem z₁).mp (hTW hend.1)
  have hN₂ : z₂ ∈ N := (hmem z₂).mp (hTW hend.2)
  have hmN : ∀ t, m t ∈ N := by
    intro t
    have hlin : inner' (m t : EuclideanPlane) =
        (1 - (t : ℝ)) * inner' z₁ + (t : ℝ) * inner' z₂ := by
      simp only [inner', m, inner_add_left, real_inner_smul_left]
    show 1 - η < inner' (m t : EuclideanPlane)
    rw [hlin]
    have h₁ : 1 - η < inner' z₁ := hN₁
    have h₂ : 1 - η < inner' z₂ := hN₂
    have ht0 := t.2.1
    have ht1 := t.2.2
    have hl : 1 - η < min (inner' z₁) (inner' z₂) := lt_min h₁ h₂
    have h₃ := min_le_left (inner' z₁) (inner' z₂)
    have h₄ := min_le_right (inner' z₁) (inner' z₂)
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr h₃), mul_nonneg ht0 (sub_nonneg.mpr h₄)]
  have hCW' : C ⊆ f '' N := by
    rintro _ ⟨t, rfl⟩
    exact ⟨m t, hmN t, rfl⟩
  have hNWs : f '' N ⊆ W := by
    rintro _ ⟨z, hz, rfl⟩
    exact hNW hz
  have hCQ : C ⊆ Q := by
    rintro _ ⟨t, rfl⟩
    exact (φ _).2
  have hCin : Disjoint (C \ {f z₁, f z₂}) (discBd Q) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨⟨t, rfl⟩, hne⟩ hb'
    obtain ⟨z, hze, hzn⟩ := hcirc _ hb'
    have hzm : z = m t := hfi hze
    have ht0 : t ≠ 0 := fun h => hne (Or.inl (by simp [h, hm0]))
    have ht1 : t ≠ 1 := fun h => hne (Or.inr (by simp [h, hm1]))
    have ht0' : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun h => ht0 (Subtype.ext h.symm)
    have ht1' : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => ht1 (Subtype.ext h)
    have hin : inner ℝ (z₁ : EuclideanPlane) (z₂ : EuclideanPlane) < 1 := by
      have hpos : 0 < ‖(z₁ : EuclideanPlane) - z₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzne)
      have := norm_sub_sq_real (z₁ : EuclideanPlane) (z₂ : EuclideanPlane)
      rw [hz₁, hz₂] at this
      nlinarith
    have h₁ : ‖(1 - (t : ℝ)) • (z₁ : EuclideanPlane) + (t : ℝ) • (z₂ : EuclideanPlane)‖ ^ 2 < 1 := by
      rw [@norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
        hz₁, hz₂, Real.norm_of_nonneg (show 0 ≤ 1 - (t : ℝ) by linarith),
        Real.norm_of_nonneg (show 0 ≤ (t : ℝ) by linarith)]
      nlinarith [mul_pos ht0' (show 0 < 1 - (t : ℝ) by linarith)]
    have h₂ : ‖(1 - (t : ℝ)) • (z₁ : EuclideanPlane) + (t : ℝ) • (z₂ : EuclideanPlane)‖ < 1 := by
      nlinarith [norm_nonneg ((1 - (t : ℝ)) • (z₁ : EuclideanPlane) + (t : ℝ) • (z₂ : EuclideanPlane))]
    have : ‖(z : EuclideanPlane)‖ < 1 := by rw [hzm]; exact h₂
    linarith
  have hCinter : C ∩ discBd Q = {f z₁, f z₂} := by
    apply subset_antisymm
    · rintro y ⟨hyC, hyb⟩
      by_contra hn
      exact disjoint_left.mp hCin ⟨hyC, hn⟩ hyb
    · rintro y (rfl | rfl)
      · exact ⟨⟨0, by simp [hm0]⟩, hy₁b⟩
      · exact ⟨⟨1, by simp [hm1]⟩, hy₂b⟩
  obtain ⟨A₁, A₂, Δ₁, Δ₂, hne, hcomp, hd₁, hd₂, hcov, hmeet, hb₁, hb₂, -⟩ :=
    disc_iArc Q C (f z₁) (f z₂) hQ hCQ hy hCline hCinter
  have hF := hQ.isOArc_discBd
  have main : ∀ A₁ A₂ Δ₁ Δ₂ : Set S, A₁ ≠ A₂ →
      componentsIn (discBd Q \ {f z₁, f z₂}) = {A₁, A₂} → IsClosedDisc Δ₁ → IsClosedDisc Δ₂ →
      Δ₁ ∪ Δ₂ = Q → Δ₁ ∩ Δ₂ = C → discBd Δ₁ = A₁ ∪ C → discBd Δ₂ = A₂ ∪ C → f b ∈ A₁ →
      ∃ C Q₁ : Set S, IsLineWithEnds C (f z₁) (f z₂) ∧ C ⊆ W ∧ C ⊆ Q ∧
        Disjoint (C \ {f z₁, f z₂}) (discBd Q) ∧ IsClosedDisc Q₁ ∧ Q₁ ⊆ W ∧ Q₁ ⊆ Q ∧
        discBd Q₁ = T ∪ C ∧ Q₁ ∩ discBd Q ⊆ T := by
    clear hne hcomp hd₁ hd₂ hcov hmeet hb₁ hb₂ A₁ A₂ Δ₁ Δ₂
    intro A₁ A₂ Δ₁ Δ₂ hne hcomp hd₁ hd₂ hcov hmeet hb₁ hb₂ hxA
    have hA₁m : A₁ ∈ componentsIn (discBd Q \ {f z₁, f z₂}) := by rw [hcomp]; simp
    have hTo : IsPreconnected (T \ {f z₁, f z₂}) :=
      (isPathConnected_sdiff_pair hTline).isConnected.isPreconnected
    have hTc : IsPreconnected T := by
      obtain ⟨g, hg, hr, -⟩ := exists_line_param hTline
      rw [← hr]
      exact isPreconnected_range hg
    have hTsub : T \ {f z₁, f z₂} ⊆ A₁ := by
      obtain ⟨u, -, hu⟩ := hA₁m
      rw [← hu] at hxA ⊢
      rw [connectedComponentIn_eq hxA]
      exact hTo.subset_connectedComponentIn ⟨hxT, fun h => h.elim hx₁ hx₂⟩
        (fun y hy' => ⟨hTb hy'.1, hy'.2⟩)
    have hAT : A₁ ⊆ T := subset_of_component hF hy hy₁b hy₂b
      hTc hTb hend.1 hend.2 hne hcomp hTsub
    have hbdΔ : discBd Δ₁ = T ∪ C := by
      rw [hb₁]
      apply subset_antisymm
      · exact union_subset_union_left _ hAT
      · refine union_subset (fun y hy' => ?_) subset_union_right
        by_cases hye : y ∈ ({f z₁, f z₂} : Set S)
        · rcases hye with rfl | rfl
          · exact Or.inr ⟨0, by simp [hm0]⟩
          · exact Or.inr ⟨1, by simp [hm1]⟩
        · exact Or.inl (hTsub ⟨hy', hye⟩)
    have hΔQ : Δ₁ ⊆ Q := hcov ▸ subset_union_left
    have hΔ₂Q : Δ₂ ⊆ Q := hcov ▸ subset_union_right
    have hmb : (-(b : EuclideanPlane)) ∈ ClosedUnitDisc := by
      rw [hdn, norm_neg, hbn]
    let z₀ : ClosedUnitDisc := ⟨_, hmb⟩
    have hz₀ : z₀ ∉ N := by
      show ¬ 1 - η < inner ℝ (-(b : EuclideanPlane)) b
      rw [inner_neg_left, real_inner_self_eq_norm_sq, hbn]
      linarith
    have hz₀b : f z₀ ∈ discBd Q := by
      rw [hbd]
      exact ⟨z₀, by simpa [UnitCircle, z₀] using hbn, rfl⟩
    have hz₀T : f z₀ ∉ T := fun h => hz₀ ((hmem z₀).mp (hTW h))
    have hz₀C : f z₀ ∉ C := fun h => by
      obtain ⟨z, hz, hze⟩ := hCW' h
      exact hz₀ (hfi hze ▸ hz)
    have hz₀Δ : f z₀ ∉ Δ₁ := by
      intro h
      have hz₀A₂ : f z₀ ∈ A₂ := by
        have hcc : connectedComponentIn (discBd Q \ {f z₁, f z₂}) (f z₀) ∈
            componentsIn (discBd Q \ {f z₁, f z₂}) :=
          ⟨f z₀, ⟨hz₀b, fun h' => h'.elim (fun e => hz₀T (e ▸ hend.1)) fun e => hz₀T (e ▸ hend.2)⟩,
            rfl⟩
        rw [hcomp] at hcc
        have hmemc : f z₀ ∈ connectedComponentIn (discBd Q \ {f z₁, f z₂}) (f z₀) :=
          mem_connectedComponentIn
            ⟨hz₀b, fun h' => h'.elim (fun e => hz₀T (e ▸ hend.1)) fun e => hz₀T (e ▸ hend.2)⟩
        rcases hcc with e | e
        · exact (hz₀T (hAT (e ▸ hmemc))).elim
        · exact e ▸ hmemc
      have : f z₀ ∈ Δ₂ := by
        have : f z₀ ∈ discBd Δ₂ := by rw [hb₂]; exact Or.inl hz₀A₂
        exact discBd_subset _ this
      exact hz₀C (hmeet ▸ ⟨h, this⟩)
    let R : Set ClosedUnitDisc := Nᶜ
    have hRconn : IsPreconnected R := by
      have hlin : IsLinearMap ℝ inner' :=
        ⟨fun x y => inner_add_left _ _ _, fun c x => real_inner_smul_left _ _ _⟩
      have hconv : Convex ℝ (ClosedUnitDisc ∩ {z : EuclideanPlane | inner' z ≤ 1 - η}) :=
        (convex_closedBall (0 : EuclideanPlane) 1).inter (convex_halfSpace_le hlin _)
      refine (IsInducing.subtypeVal :
        IsInducing (Subtype.val : ClosedUnitDisc → EuclideanPlane)).isPreconnected_image.mp ?_
      have : Subtype.val '' R = ClosedUnitDisc ∩ {z : EuclideanPlane | inner' z ≤ 1 - η} := by
        ext z
        constructor
        · rintro ⟨y, hy', rfl⟩
          exact ⟨y.2, not_lt.mp (show ¬ 1 - η < inner' y from hy')⟩
        · rintro ⟨h₁, h₂⟩
          exact ⟨⟨z, h₁⟩, show ¬ 1 - η < inner' z from not_lt.mpr h₂, rfl⟩
      rw [this]
      exact hconv.isPreconnected
    have hRS : IsPreconnected (f '' R) := hRconn.image _ hf.continuousOn
    have hRdis : Disjoint (f '' R) (frontier Δ₁) := by
      rw [IsClosedDisc.frontier_eq_discBd hS hd₁, hbdΔ]
      refine disjoint_left.mpr ?_
      rintro _ ⟨z, hz, rfl⟩ (h | h)
      · exact hz ((hmem z).mp (hTW h))
      · obtain ⟨z', hz', hze⟩ := hCW' h
        exact hz (hfi hze ▸ hz')
    have hsep : Disjoint (f '' R) Δ₁ := by
      rcases subset_or_disjoint_of_frontier hd₁.isClosed hRS hRdis with h | h
      · exact (hz₀Δ (h ⟨z₀, hz₀, rfl⟩)).elim
      · exact h
    have hΔN : Δ₁ ⊆ f '' N := by
      intro y hy'
      obtain ⟨z, rfl⟩ := hfmem y (hΔQ hy')
      by_cases hz : z ∈ N
      · exact ⟨z, hz, rfl⟩
      · exact (disjoint_left.mp hsep ⟨z, hz, rfl⟩ hy').elim
    refine ⟨C, Δ₁, hCline, hCW'.trans hNWs, hCQ, hCin, hd₁, hΔN.trans hNWs, hΔQ, hbdΔ, ?_⟩
    rintro y ⟨hyΔ, hyb⟩
    by_cases hye : y ∈ ({f z₁, f z₂} : Set S)
    · rcases hye with rfl | rfl
      · exact hend.1
      · exact hend.2
    · have hcc : connectedComponentIn (discBd Q \ {f z₁, f z₂}) y ∈
          componentsIn (discBd Q \ {f z₁, f z₂}) := ⟨y, ⟨hyb, hye⟩, rfl⟩
      rw [hcomp] at hcc
      have hmemc : y ∈ connectedComponentIn (discBd Q \ {f z₁, f z₂}) y :=
        mem_connectedComponentIn ⟨hyb, hye⟩
      rcases hcc with e | e
      · exact hAT (e ▸ hmemc)
      · have hy₂ : y ∈ Δ₂ := discBd_subset _ (by rw [hb₂]; exact Or.inl (e ▸ hmemc))
        exact (hye (hCinter ▸ ⟨hmeet ▸ ⟨hyΔ, hy₂⟩, hyb⟩)).elim
  have hxnot : f b ∉ ({f z₁, f z₂} : Set S) := fun h => h.elim hx₁ hx₂
  have hcc : connectedComponentIn (discBd Q \ {f z₁, f z₂}) (f b) ∈
      componentsIn (discBd Q \ {f z₁, f z₂}) := ⟨f b, ⟨hTb hxT, hxnot⟩, rfl⟩
  have hmemc : f b ∈ connectedComponentIn (discBd Q \ {f z₁, f z₂}) (f b) :=
    mem_connectedComponentIn ⟨hTb hxT, hxnot⟩
  rw [hcomp] at hcc
  rcases hcc with e | e
  · exact main A₁ A₂ Δ₁ Δ₂ hne hcomp hd₁ hd₂ hcov hmeet hb₁ hb₂ (e ▸ hmemc)
  · exact main A₂ A₁ Δ₂ Δ₁ hne.symm (by rw [hcomp, pair_comm]) hd₂ hd₁ (by rw [union_comm, hcov])
      (by rw [inter_comm, hmeet]) hb₂ hb₁ (e ▸ hmemc)
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval

variable {S : Type} [TopologicalSpace S] {Γ Γ' : Drawing S} {e : Set S}
theorem radial_inter (hrad : PreRad (PaintingOrDrawing.drawing Γ) Γ') :
    Γ.U ∩ Γ'.U = Γ.V := hrad.2.1
theorem radial_V (hrad : PreRad (PaintingOrDrawing.drawing Γ) Γ') : Γ.V ⊆ Γ'.V :=
  hrad.2.2.1
theorem radial_meet (hrad : PreRad (PaintingOrDrawing.drawing Γ) Γ') :
    Γ.U ∩ Γ'.U ⊆ Γ.V ∩ Γ'.V := by
  rw [radial_inter hrad]
  exact fun x hx => ⟨hx, radial_V hrad hx⟩
def radialUnion (hrad : PreRad (PaintingOrDrawing.drawing Γ) Γ') : Drawing S :=
  Γ.glue Γ' (radial_meet hrad)
variable (hrad : PreRad (PaintingOrDrawing.drawing Γ) Γ')
include hrad
theorem radialUnion_V : (radialUnion hrad).V = Γ'.V := union_eq_right.mpr (radial_V hrad)
theorem radialUnion_E : (radialUnion hrad).E = Γ.E ∪ Γ'.E := Drawing.glue_E _
theorem spoke_disjoint (he : e ∈ Γ'.E) : Disjoint e Γ.U := by
  refine disjoint_left.mpr fun x hx hx' => ?_
  have : x ∈ Γ.V := radial_inter hrad ▸ ⟨hx', Γ'.closure_subset_U he (subset_closure hx)⟩
  exact edge_notMem_V he hx (radial_V hrad this)
theorem spoke_ends (hS : IsClosedSurface S) (he : e ∈ Γ'.E) :
    ∃ v ∈ Γ.V, ∃ r ∈ Γ.R, ∃ w, w ∈ r ∧ w ∈ Γ'.V ∧ closure e ∩ Γ'.V = {v, w} ∧ e ⊆ r := by
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  obtain ⟨v, hv, w, ⟨hwV, hwn⟩, hcap⟩ := hrad.2.2.2.2.2.1 e he
  obtain ⟨r, hr, hwr⟩ := hrad.2.2.2.2.1 w ⟨hwV, hwn⟩
  have hwe : w ∈ closure e := by
    have : w ∈ closure e ∩ Γ'.V := by rw [hcap]; simp
    exact this.1
  have hrΓ : r ∈ Γ.R := hr
  obtain ⟨y, hyr, hye⟩ := mem_closure_iff.mp hwe r (region_isOpen hrΓ) hwr
  refine ⟨v, hv, r, hr, w, hwr, hwV, hcap, ?_⟩
  exact subset_region hrΓ he.2.2.1.isConnected.isPreconnected (spoke_disjoint hrad he) hye hyr
theorem hub_unique {r : Set S} (hr : r ∈ Γ.R) {c w : S} (hc : c ∈ r) (hcV : c ∈ Γ'.V) (hw : w ∈ r)
    (hwV : w ∈ Γ'.V) : w = c :=
  (hrad.2.2.2.1 r hr).unique ⟨hw, hwV⟩ ⟨hc, hcV⟩
omit hrad in
theorem notMem_V_of_mem_region {r : Set S} (hr : r ∈ Γ.R) {c : S} (hc : c ∈ r) : c ∉ Γ.V :=
  fun h => region_subset hr hc (Γ.V_subset_U h)
variable [T2Space S]
omit [T2Space S] in
theorem exists_region_of_sub {p : Set S} (hp : p ∈ (radialUnion hrad).R) :
    ∃ r ∈ Γ.R, p ⊆ r := by
  obtain ⟨y, hy⟩ := region_nonempty hp
  have hyU : y ∉ Γ.U := fun h => region_subset hp hy (Or.inl h)
  obtain ⟨r, hr, hyr⟩ := exists_region_of_notMem hyU
  refine ⟨r, hr, subset_region hr (region_isPreconnected hp) ?_ hy hyr⟩
  exact disjoint_left.mpr fun z hz h => region_subset hp hz (Or.inl h)
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval

variable {S : Type} [TopologicalSpace S]
theorem exists_pos_le {g : I → S} (hg : Continuous g) {N : Set S} (hN : IsOpen N)
    (h0 : g 0 ∈ N) {a : I} (ha : 0 < a) : ∃ u, 0 < u ∧ u ≤ a ∧ ∀ s, s ≤ u → g s ∈ N := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hN.preimage hg) 0 h0
  have ha' : (0 : ℝ) < a := ha
  let u : I := ⟨min (δ / 2) a, le_min (by positivity) ha'.le, (min_le_right _ _).trans a.2.2⟩
  have hu : (0 : ℝ) < u := lt_min (half_pos hδ) ha'
  refine ⟨u, hu, Subtype.coe_le_coe.mp (min_le_right _ _), fun s hs => hball ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
  show |(s : ℝ) - ((0 : I) : ℝ)| < δ
  have hs' : (s : ℝ) ≤ u := hs
  have hu' : (u : ℝ) ≤ δ / 2 := min_le_left _ _
  rw [Icc.coe_zero, sub_zero, abs_of_nonneg s.2.1]
  linarith
theorem isLine_piece [T2Space S] {g : I → S} (hg : Continuous g) (hi : Function.Injective g)
    {a b : I} (hab : a < b) : IsLineWithEnds (g '' Icc a b) (g a) (g b) := by
  have hab' : (a : ℝ) < b := hab
  let m : I → I := fun t => ⟨(1 - (t : ℝ)) * a + t * b, by
    have := t.2.1
    have := t.2.2
    have := a.2.1
    have := b.2.1
    nlinarith, by
    have := t.2.1
    have := t.2.2
    have := a.2.2
    have := b.2.2
    nlinarith⟩
  have hm : Continuous m := Continuous.subtype_mk (by fun_prop) _
  have hmi : Function.Injective m := by
    intro s t h
    have h' : (1 - (s : ℝ)) * a + s * b = (1 - (t : ℝ)) * a + t * b := congrArg Subtype.val h
    have h₂ : ((s : ℝ) - t) * ((b : ℝ) - a) = 0 := by linarith
    have h₃ := (mul_eq_zero.mp h₂).resolve_right (by linarith)
    exact Subtype.ext (by linarith)
  have hm0 : m 0 = a := Subtype.ext (by simp [m])
  have hm1 : m 1 = b := Subtype.ext (by simp [m])
  have hr : g '' Icc a b = range (g ∘ m) := by
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hs₁ : (a : ℝ) ≤ s := hs.1
      have hs₂ : (s : ℝ) ≤ b := hs.2
      have hpos : (0 : ℝ) < (b : ℝ) - a := by linarith
      let t : I := ⟨((s : ℝ) - a) / ((b : ℝ) - a), div_nonneg (by linarith) hpos.le,
        (div_le_one hpos).mpr (by linarith)⟩
      refine ⟨t, ?_⟩
      have : m t = s := Subtype.ext (by
        show (1 - ((s : ℝ) - a) / ((b : ℝ) - a)) * a + ((s : ℝ) - a) / ((b : ℝ) - a) * b = s
        field_simp
        ring)
      simp [this]
    · rintro ⟨t, rfl⟩
      refine ⟨m t, ⟨?_, ?_⟩, rfl⟩
      · show (a : ℝ) ≤ (1 - (t : ℝ)) * a + t * b
        nlinarith [t.2.1]
      · show (1 - (t : ℝ)) * a + t * b ≤ b
        nlinarith [t.2.2]
  rw [hr]
  have := isLine_range (hg.comp hm) (hi.comp hmi)
  simpa [hm0, hm1] using this
variable {Γ Γ' : Drawing S} {e : Set S}
theorem closure_inter_subset_V {Γ : Drawing S} {e f : Set S} (he : e ∈ Γ.E) (hf : f ∈ Γ.E)
    (hef : e ≠ f) : closure e ∩ closure f ⊆ Γ.V := by
  rintro y ⟨h₁, h₂⟩
  by_contra hy
  exact hef (Γ.edge_eq_of_mem he hf ((Γ.closure_diff_V he).subset ⟨h₁, hy⟩)
    ((Γ.closure_diff_V hf).subset ⟨h₂, hy⟩))
theorem exists_fullPar [T2Space S] {Γ : Drawing S} {γ : Set S → I → S} (hγ : EdgePar Γ γ) {e : Set S}
    (he : e ∈ Γ.E) (b : Bool) (hne : γ e 0 ≠ γ e 1) :
    ∃ g : I → S, Continuous g ∧ Function.Injective g ∧ g 0 = γ e (endOf b) ∧
      g 1 = γ e (endOf (!b)) ∧ range g = closure e ∧ ∀ t, spoke γ (e, b) t = g (halfT t) := by
  have hc := hγ.cont e he
  have hsplit : ∀ t : I, t = 0 ∨ t = 1 ∨ t ∈ Ioo (0 : I) 1 := by
    intro t
    by_cases h0 : t = 0
    · exact Or.inl h0
    by_cases h1 : t = 1
    · exact Or.inr (Or.inl h1)
    exact Or.inr (Or.inr ⟨unitInterval.pos_iff_ne_zero.mpr h0, unitInterval.lt_one_iff_ne_one.mpr h1⟩)
  have hedge : ∀ t ∈ Ioo (0 : I) 1, γ e t ∈ e := fun t ht => (hγ.image e he).subset ⟨t, ht, rfl⟩
  have hinj : Function.Injective (γ e) := by
    intro s t h
    have hV0 : ∀ t ∈ Ioo (0 : I) 1, γ e t ≠ γ e 0 := fun t ht h' =>
      edge_notMem_V he (hedge t ht) (h' ▸ hγ.zero e he)
    have hV1 : ∀ t ∈ Ioo (0 : I) 1, γ e t ≠ γ e 1 := fun t ht h' =>
      edge_notMem_V he (hedge t ht) (h' ▸ hγ.one e he)
    rcases hsplit s with rfl | rfl | hs <;> rcases hsplit t with rfl | rfl | ht
    · rfl
    · exact (hne h).elim
    · exact (hV0 t ht h.symm).elim
    · exact (hne h.symm).elim
    · rfl
    · exact (hV1 t ht h.symm).elim
    · exact (hV0 s hs h).elim
    · exact (hV1 s hs h).elim
    · exact hγ.inj e he hs ht h
  have hrange : range (γ e) = closure e := by
    apply subset_antisymm
    · rintro _ ⟨t, rfl⟩
      rcases hsplit t with rfl | rfl | ht
      · exact end_mem_closure hγ he false
      · exact end_mem_closure hγ he true
      · exact subset_closure (hedge t ht)
    · refine closure_minimal ?_ (isCompact_range hc).isClosed
      exact (hγ.image e he).symm.subset.trans (image_subset_range _ _)
  cases b
  · exact ⟨γ e, hc, hinj, rfl, by simp [endOf], hrange, fun t => rfl⟩
  · refine ⟨fun t => γ e (σ t), hc.comp continuous_symm, hinj.comp symm_bijective.injective, ?_, ?_, ?_,
      fun t => rfl⟩
    · simp [endOf]
    · simp [endOf]
    · rw [← hrange]
      exact symm_bijective.surjective.range_comp _
theorem exists_disc_of_corner [T2Space S] (hS : IsClosedSurface S) {Q W r ρ' : Set S}
    (hQ : IsClosedDisc Q) {x c : S} (hxQ : x ∈ discBd Q) (hW : IsOpen W) (hxW : x ∈ W)
    (hr : IsOpenDisc r) (hxr : x ∉ r) {G₁ G₂ : I → S} (hG₁ : Continuous G₁) (hG₂ : Continuous G₂)
    (hi₁ : Function.Injective G₁) (hi₂ : Function.Injective G₂) (h₁0 : G₁ 0 = x) (h₂0 : G₂ 0 = x)
    (h₁1 : G₁ 1 = c) (h₂1 : G₂ 1 = c) (hmeet : range G₁ ∩ range G₂ ⊆ {x, c})
    (hr₁ : ∀ s, s ≠ 0 → G₁ s ∈ r) (hr₂ : ∀ s, s ≠ 0 → G₂ s ∈ r)
    (hin : ∀ y ∈ W, y ∈ Q → y ∉ discBd Q → y ∈ ρ') (hρr : ρ' ⊆ r)
    (hρ₁ : Disjoint ρ' (range G₁)) (hρ₂ : Disjoint ρ' (range G₂)) {a₁ a₂ : I} (ha₁ : 0 < a₁)
    (ha₂ : 0 < a₂) (ha₁' : a₁ < 1) (ha₂' : a₂ < 1) (hb₁ : ∀ s, s ≤ a₁ → G₁ s ∈ discBd Q)
    (hb₂ : ∀ s, s ≤ a₂ → G₂ s ∈ discBd Q) :
    ∃ Δ, IsClosedDisc Δ ∧ Δ ⊆ r ∪ {x} ∧ discBd Δ = range G₁ ∪ range G₂ := by
  obtain ⟨W', hW', hxW', hcap⟩ := exists_cap hS hQ hxQ hW hxW
  obtain ⟨u₁, hu₁, hu₁a, hu₁W⟩ := exists_pos_le hG₁ hW' (h₁0 ▸ hxW') ha₁
  obtain ⟨u₂, hu₂, hu₂a, hu₂W⟩ := exists_pos_le hG₂ hW' (h₂0 ▸ hxW') ha₂
  have hu₁1 : u₁ < 1 := hu₁a.trans_lt ha₁'
  have hu₂1 : u₂ < 1 := hu₂a.trans_lt ha₂'
  let T₁ := G₁ '' Icc 0 u₁
  let T₂ := G₂ '' Icc 0 u₂
  let R₁ := G₁ '' Icc u₁ 1
  let R₂ := G₂ '' Icc u₂ 1
  have lT₁ : IsLineWithEnds T₁ x (G₁ u₁) := h₁0 ▸ isLine_piece hG₁ hi₁ hu₁
  have lT₂ : IsLineWithEnds T₂ x (G₂ u₂) := h₂0 ▸ isLine_piece hG₂ hi₂ hu₂
  have lR₁ : IsLineWithEnds R₁ (G₁ u₁) c := h₁1 ▸ isLine_piece hG₁ hi₁ hu₁1
  have lR₂ : IsLineWithEnds R₂ (G₂ u₂) c := h₂1 ▸ isLine_piece hG₂ hi₂ hu₂1
  have hxT₁ : x ∈ T₁ := ⟨0, ⟨le_rfl, hu₁.le⟩, h₁0⟩
  have hxT₂ : x ∈ T₂ := ⟨0, ⟨le_rfl, hu₂.le⟩, h₂0⟩
  have hcR₁ : c ∈ R₁ := ⟨1, ⟨hu₁1.le, le_rfl⟩, h₁1⟩
  have hcR₂ : c ∈ R₂ := ⟨1, ⟨hu₂1.le, le_rfl⟩, h₂1⟩
  have hxR₁ : x ∉ R₁ := by
    rintro ⟨s, hs, hsx⟩
    have : s = 0 := hi₁ (hsx.trans h₁0.symm)
    exact absurd (this ▸ hs.1) (not_le.mpr hu₁)
  have hxR₂ : x ∉ R₂ := by
    rintro ⟨s, hs, hsx⟩
    have : s = 0 := hi₂ (hsx.trans h₂0.symm)
    exact absurd (this ▸ hs.1) (not_le.mpr hu₂)
  have hcT₁ : c ∉ T₁ := by
    rintro ⟨s, hs, hsx⟩
    have : s = 1 := hi₁ (hsx.trans h₁1.symm)
    exact absurd (this ▸ hs.2) (not_le.mpr hu₁1)
  have hcT₂ : c ∉ T₂ := by
    rintro ⟨s, hs, hsx⟩
    have : s = 1 := hi₂ (hsx.trans h₂1.symm)
    exact absurd (this ▸ hs.2) (not_le.mpr hu₂1)
  have hT₁r : T₁ ⊆ range G₁ := image_subset_range _ _
  have hT₂r : T₂ ⊆ range G₂ := image_subset_range _ _
  have hR₁r : R₁ ⊆ range G₁ := image_subset_range _ _
  have hR₂r : R₂ ⊆ range G₂ := image_subset_range _ _
  have hTT : T₁ ∩ T₂ = {x} := by
    apply subset_antisymm
    · rintro y ⟨h₁, h₂⟩
      rcases hmeet ⟨hT₁r h₁, hT₂r h₂⟩ with h | h
      · exact h
      · exact (hcT₁ (h ▸ h₁)).elim
    · rintro y rfl
      exact ⟨hxT₁, hxT₂⟩
  have hRR : R₁ ∩ R₂ = {c} := by
    apply subset_antisymm
    · rintro y ⟨h₁, h₂⟩
      rcases hmeet ⟨hR₁r h₁, hR₂r h₂⟩ with h | h
      · exact (hxR₁ (h ▸ h₁)).elim
      · exact h
    · rintro y rfl
      exact ⟨hcR₁, hcR₂⟩
  have hT : IsLineWithEnds (T₁ ∪ T₂) (G₁ u₁) (G₂ u₂) := IsLineWithEnds.union lT₁ lT₂ hTT
  have hL : IsLineWithEnds (R₁ ∪ R₂) (G₁ u₁) (G₂ u₂) :=
    IsLineWithEnds.union (GraphMinor.GM11.IsLineWithEnds.symm lR₁)
      (GraphMinor.GM11.IsLineWithEnds.symm lR₂) hRR
  have hy₁T : G₁ u₁ ∈ T₁ := ⟨u₁, ⟨hu₁.le, le_rfl⟩, rfl⟩
  have hy₂T : G₂ u₂ ∈ T₂ := ⟨u₂, ⟨hu₂.le, le_rfl⟩, rfl⟩
  have hy₁R : G₁ u₁ ∈ R₁ := ⟨u₁, ⟨le_rfl, hu₁1.le⟩, rfl⟩
  have hy₂R : G₂ u₂ ∈ R₂ := ⟨u₂, ⟨le_rfl, hu₂1.le⟩, rfl⟩
  have hxy₁ : x ≠ G₁ u₁ := fun h => hxR₁ (h ▸ hy₁R)
  have hxy₂ : x ≠ G₂ u₂ := fun h => hxR₂ (h ▸ hy₂R)
  have hy : G₁ u₁ ≠ G₂ u₂ := by
    intro h
    rcases hmeet ⟨⟨u₁, rfl⟩, h ▸ ⟨u₂, rfl⟩⟩ with h' | h'
    · exact hxy₁ h'.symm
    · exact hcT₁ (h' ▸ hy₁T)
  have hTL : (T₁ ∪ T₂) ∩ (R₁ ∪ R₂) ⊆ {G₁ u₁, G₂ u₂} := by
    rintro y ⟨h₁ | h₁, h₂ | h₂⟩
    · obtain ⟨s, hs, rfl⟩ := h₁
      obtain ⟨s', hs', hss⟩ := h₂
      have : s' = s := hi₁ hss
      have e : s = u₁ := le_antisymm hs.2 (this ▸ hs'.1)
      exact Or.inl (by rw [e])
    · rcases hmeet ⟨hT₁r h₁, hR₂r h₂⟩ with h | h
      · exact (hxR₂ (h ▸ h₂)).elim
      · exact (hcT₁ (h ▸ h₁)).elim
    · rcases hmeet ⟨hR₁r h₂, hT₂r h₁⟩ with h | h
      · exact (hxR₁ (h ▸ h₂)).elim
      · exact (hcT₂ (h ▸ h₁)).elim
    · obtain ⟨s, hs, rfl⟩ := h₁
      obtain ⟨s', hs', hss⟩ := h₂
      have : s' = s := hi₂ hss
      have e : s = u₂ := le_antisymm hs.2 (this ▸ hs'.1)
      exact Or.inr (by rw [e]; rfl)
  have hTb : T₁ ∪ T₂ ⊆ discBd Q := by
    rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact hb₁ s (hs.2.trans hu₁a)
    · exact hb₂ s (hs.2.trans hu₂a)
  have hTW : T₁ ∪ T₂ ⊆ W' := by
    rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact hu₁W s hs.2
    · exact hu₂W s hs.2
  obtain ⟨C, Q₁, hC, hCW, hCQ, hCd, hQ₁, hQ₁W, hQ₁Q, hbQ₁, hQ₁b⟩ :=
    hcap _ _ (T₁ ∪ T₂) hy hT hTb hTW (Or.inl hxT₁) hxy₁ hxy₂
  have hCρ : C \ {G₁ u₁, G₂ u₂} ⊆ ρ' := fun y hy' =>
    hin y (hCW hy'.1) (hCQ hy'.1) (disjoint_left.mp hCd hy')
  have hQρ : ∀ y ∈ Q₁, y ∉ T₁ ∪ T₂ → y ∈ ρ' := fun y hy' hn =>
    hin y (hQ₁W hy') (hQ₁Q hy') fun hyb => hn (hQ₁b ⟨hy', hyb⟩)
  have hρU : ∀ y ∈ ρ', y ∉ range G₁ ∧ y ∉ range G₂ := fun y hy' =>
    ⟨disjoint_left.mp hρ₁ hy', disjoint_left.mp hρ₂ hy'⟩
  have hLU : ∀ y ∈ R₁ ∪ R₂, y ∉ ρ' := by
    rintro y (h | h) hy'
    · exact (hρU y hy').1 (hR₁r h)
    · exact (hρU y hy').2 (hR₂r h)
  have hLC : (R₁ ∪ R₂) ∩ C ⊆ {G₁ u₁, G₂ u₂} := by
    rintro y ⟨h₁, h₂⟩
    by_contra hn
    exact hLU y h₁ (hCρ ⟨h₂, hn⟩)
  have hJ : IsOArc ((R₁ ∪ R₂) ∪ C) := isOArc_union hL hC hLC
  have hend : G₁ u₁ ∈ C ∧ G₂ u₂ ∈ C := by
    obtain ⟨g, h0, h1⟩ := hC
    exact ⟨h0 ▸ (g 0).2, h1 ▸ (g 1).2⟩
  have hu₁r : G₁ u₁ ∈ r := hr₁ _ hu₁.ne'
  have hu₂r : G₂ u₂ ∈ r := hr₂ _ hu₂.ne'
  have hJr : (R₁ ∪ R₂) ∪ C ⊆ r := by
    rintro y ((⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | h)
    · exact hr₁ s fun h => (hu₁.trans_le (h ▸ hs.1)).ne rfl
    · exact hr₂ s fun h => (hu₂.trans_le (h ▸ hs.1)).ne rfl
    · by_cases hye : y ∈ ({G₁ u₁, G₂ u₂} : Set S)
      · rcases hye with rfl | rfl
        · exact hu₁r
        · exact hu₂r
      · exact hρr (hCρ ⟨h, hye⟩)
  obtain ⟨Δ', hΔ'r, hΔ', hbΔ'⟩ := exists_disc_in_openDisc hr hJ hJr
  have hCb' : C ⊆ discBd Δ' := hbΔ' ▸ subset_union_right
  have hCbQ : C ⊆ discBd Q₁ := hbQ₁ ▸ subset_union_right
  have hxC : x ∉ C := fun h => by
    have hn : x ∉ ({G₁ u₁, G₂ u₂} : Set S) := fun h' => h'.elim hxy₁ hxy₂
    exact (hρU x (hCρ ⟨h, hn⟩)).1 ⟨0, h₁0⟩
  have hxQ₁ : x ∈ Q₁ := discBd_subset _ (hbQ₁ ▸ Or.inl (Or.inl hxT₁))
  have hYconn : IsPreconnected (Q₁ \ C) := by
    refine (IsClosedDisc.isPreconnected_diff_frontier hS hQ₁).subset_closure ?_ ?_
    · rintro y ⟨hy', hn⟩
      rw [IsClosedDisc.frontier_eq_discBd hS hQ₁] at hn
      exact ⟨hy', fun h => hn (hCbQ h)⟩
    · exact sdiff_subset.trans (IsClosedDisc.subset_closure_diff_frontier hS hQ₁)
  have hYfr : Disjoint (Q₁ \ C) (frontier Δ') := by
    rw [IsClosedDisc.frontier_eq_discBd hS hΔ', hbΔ']
    refine disjoint_left.mpr ?_
    rintro y ⟨hy', hnC⟩ (hyL | hyC)
    · by_cases hyT : y ∈ T₁ ∪ T₂
      · exact (hTL ⟨hyT, hyL⟩).elim (fun e => hnC (e ▸ hend.1)) fun e => hnC (e ▸ hend.2)
      · exact hLU y hyL (hQρ y hy' hyT)
    · exact hnC hyC
  have hYd : Disjoint (Q₁ \ C) Δ' := by
    rcases subset_or_disjoint_of_frontier hΔ'.isClosed hYconn hYfr with h | h
    · exact (hxr (hΔ'r (h ⟨hxQ₁, hxC⟩))).elim
    · exact h
  have hinter : Δ' ∩ Q₁ = C := by
    apply subset_antisymm
    · rintro y ⟨h₁, h₂⟩
      by_contra hn
      exact disjoint_left.mp hYd ⟨h₂, hn⟩ h₁
    · exact fun y hy' => ⟨discBd_subset _ (hCb' hy'), discBd_subset _ (hCbQ hy')⟩
  obtain ⟨hU, hUb⟩ := disc_union Δ' Q₁ C _ _ hΔ' hQ₁ hC hinter hCb' hCbQ
  have hcovG₁ : range G₁ = T₁ ∪ R₁ := by
    apply subset_antisymm
    · rintro _ ⟨s, rfl⟩
      rcases le_total s u₁ with h | h
      · exact Or.inl ⟨s, ⟨unitInterval.nonneg _, h⟩, rfl⟩
      · exact Or.inr ⟨s, ⟨h, unitInterval.le_one _⟩, rfl⟩
    · exact union_subset hT₁r hR₁r
  have hcovG₂ : range G₂ = T₂ ∪ R₂ := by
    apply subset_antisymm
    · rintro _ ⟨s, rfl⟩
      rcases le_total s u₂ with h | h
      · exact Or.inl ⟨s, ⟨unitInterval.nonneg _, h⟩, rfl⟩
      · exact Or.inr ⟨s, ⟨h, unitInterval.le_one _⟩, rfl⟩
    · exact union_subset hT₂r hR₂r
  have hnotρ : ∀ y, y ∈ range G₁ ∪ range G₂ → y ∉ ρ' := by
    rintro y (h | h) hy'
    · exact (hρU y hy').1 h
    · exact (hρU y hy').2 h
  refine ⟨Δ' ∪ Q₁, hU, ?_, ?_⟩
  · rintro y (h | h)
    · exact Or.inl (hΔ'r h)
    · by_cases hyT : y ∈ T₁ ∪ T₂
      · rcases hyT with ⟨s, -, rfl⟩ | ⟨s, -, rfl⟩
        · by_cases hs : s = 0
          · exact Or.inr (by rw [hs, h₁0]; rfl)
          · exact Or.inl (hr₁ s hs)
        · by_cases hs : s = 0
          · exact Or.inr (by rw [hs, h₂0]; rfl)
          · exact Or.inl (hr₂ s hs)
      · exact Or.inl (hρr (hQρ y h hyT))
  · rw [hUb, hbΔ', hbQ₁]
    apply subset_antisymm
    · rintro y ⟨h, hn⟩
      have hyC : y ∈ C → y ∈ T₁ ∪ T₂ := fun hc' => by
        by_contra hyT
        exact hn ⟨hc', fun he => hyT (he.elim (fun e => e ▸ Or.inl hy₁T)
          fun e => e ▸ Or.inr hy₂T)⟩
      have hyU : y ∈ (T₁ ∪ T₂) ∪ (R₁ ∪ R₂) := by
        rcases h with (h | h) | (h | h)
        · exact Or.inr h
        · exact Or.inl (hyC h)
        · exact Or.inl h
        · exact Or.inl (hyC h)
      rcases hyU with (h | h) | (h | h)
      · exact Or.inl (hT₁r h)
      · exact Or.inr (hT₂r h)
      · exact Or.inl (hR₁r h)
      · exact Or.inr (hR₂r h)
    · intro y hy'
      refine ⟨?_, fun h => hnotρ y hy' (hCρ h)⟩
      rcases hy' with h | h
      · rw [hcovG₁] at h
        rcases h with h | h
        · exact Or.inr (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inl h))
      · rw [hcovG₂] at h
        rcases h with h | h
        · exact Or.inr (Or.inl (Or.inr h))
        · exact Or.inl (Or.inl (Or.inr h))
variable [T2Space S] [ConnectedSpace S] (hrad : PreRad (PaintingOrDrawing.drawing Γ) Γ')
  (hS : IsClosedSurface S)
include hrad hS
omit [T2Space S] [ConnectedSpace S] in
theorem no_bigon {e f : Set S} (he : e ∈ Γ'.E) (hf : f ∈ Γ'.E) (hef : e ≠ f) {x c : S}
    (hx : x ∈ Γ.V) {r : Set S} (hr : r ∈ Γ.R) (hc : c ∈ r) (hcV : c ∈ Γ'.V)
    (hce : closure e ∩ Γ'.V = {x, c}) (hcf : closure f ∩ Γ'.V = {x, c}) {Δ : Set S}
    (hΔ : IsClosedDisc Δ) (hsub : Δ ⊆ r ∪ {x}) (hb : discBd Δ = closure e ∪ closure f) : False := by
  refine hrad.2.2.2.2.2.2 e he f hf hef x hx r hr c ⟨hc, hcV⟩ hce hcf ⟨Δ, hΔ, hsub, ?_⟩
  rw [subBd_eq_frontier, IsClosedDisc.frontier_eq_discBd hS hΔ, hb]
omit [T2Space S] [ConnectedSpace S] in
theorem spoke_facts {f p r : Set S} (hf : f ∈ Γ'.E) (hr : r ∈ Γ.R) (hpr : p ⊆ r) (hfp : f ⊆ closure p) {c x : S} (hc : c ∈ r) (hcV : c ∈ Γ'.V) (hx : x ∈ Γ.V)
    (hxf : x ∈ closure f) :
    closure f ∩ Γ'.V = {x, c} ∧ f ⊆ r ∧ ∀ y ∈ closure f, y ≠ x → y ∈ r := by
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  obtain ⟨v, hv, r', hr', w, hwr, hwV, hcap, hsubr⟩ := spoke_ends hrad hS hf
  obtain ⟨q, hq⟩ := hf.1
  obtain ⟨z, hz', hz⟩ := mem_closure_iff.mp (hfp hq) r' (region_isOpen hr') (hsubr hq)
  obtain rfl : r' = r := region_eq_of_mem hr' hr hz' (hpr hz)
  obtain rfl : w = c := hub_unique hrad hr hc hcV hwr hwV
  have hxm : x ∈ ({v, w} : Set S) := hcap ▸ ⟨hxf, radial_V hrad hx⟩
  have hxv : x = v := by
    rcases hxm with h | h
    · exact h
    · exact (notMem_V_of_mem_region hr hwr (h ▸ hx)).elim
  subst hxv
  refine ⟨hcap, hsubr, fun y hy hyx => ?_⟩
  by_cases hyV : y ∈ Γ'.V
  · have : y ∈ ({x, w} : Set S) := hcap ▸ ⟨hy, hyV⟩
    rcases this with h | h
    · exact (hyx h).elim
    · exact h ▸ hwr
  · exact hsubr ((Γ'.closure_diff_V hf).subset ⟨hy, hyV⟩)
omit [T2Space S] [ConnectedSpace S] hS hrad in
theorem next_surjective {H : Drawing S} {γ : Set S → I → S} {x : S}
    {next : halfEdges H γ x → halfEdges H γ x} {ρ : halfEdges H γ x → Set S}
    (hc : IsCorners H γ x next ρ) : Function.Surjective next := by
  have : Finite (halfEdges H γ x) := (finite_halfEdges H γ x).to_subtype
  exact Finite.surjective_of_injective (IsCorners.inj hc)
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval

variable {S : Type} [TopologicalSpace S] [T2Space S]
theorem isLine_of_injOn {p : ℝ → S} (hp : Continuous p) {a b : ℝ} (hab : a < b)
    (hi : InjOn p (Icc a b)) : IsLineWithEnds (p '' Icc a b) (p a) (p b) := by
  let m : I → ℝ := fun t => a + t * (b - a)
  have hm : ∀ t, m t ∈ Icc a b := fun t => by
    have h0 := t.2.1
    have h1 := t.2.2
    constructor
    · change a ≤ a + (t : ℝ) * (b - a)
      nlinarith
    · change a + (t : ℝ) * (b - a) ≤ b
      nlinarith
  have hg : Continuous fun t : I => p (m t) := hp.comp (by fun_prop)
  have hinj : Function.Injective fun t : I => p (m t) := by
    intro s t h
    have := hi (hm s) (hm t) h
    have h' : (s : ℝ) * (b - a) = t * (b - a) := by
      change a + (s : ℝ) * (b - a) = a + (t : ℝ) * (b - a) at this
      linarith
    exact Subtype.ext (mul_right_cancel₀ (by linarith : b - a ≠ 0) h')
  have hL := isLine_range hg hinj
  have hr : range (fun t : I => p (m t)) = p '' Icc a b := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨m t, hm t, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      have hd : 0 < b - a := by linarith
      refine ⟨⟨(s - a) / (b - a), div_nonneg (by linarith [hs.1]) hd.le,
        (div_le_one hd).mpr (by linarith [hs.2])⟩, ?_⟩
      change p (a + (s - a) / (b - a) * (b - a)) = p s
      rw [div_mul_cancel₀ _ hd.ne']
      congr 1
      ring
  have h0 : p (m 0) = p a := by
    change p (a + ((0 : I) : ℝ) * (b - a)) = p a
    simp
  have h1 : p (m 1) = p b := by
    change p (a + ((1 : I) : ℝ) * (b - a)) = p b
    simp
  simpa only [hr, h0, h1] using hL
theorem exists_drawing_on_line (n : ℕ) : ∀ {L A : Set S} {x y : S}, IsLineWithEnds L x y → x ≠ y →
    A.Finite → x ∈ A → y ∈ A → A ⊆ L → A.ncard ≤ n → ∃ D : Drawing S, D.U = L ∧ D.V = A := by
  induction n with
  | zero =>
    intro L A x y _ _ hA hx _ _ hn
    have : A = ∅ := (ncard_eq_zero hA).mp (by omega)
    simp [this] at hx
  | succ n ih =>
    intro L A x y hL hxy hA hx hy hAL hn
    by_cases hb : ∃ b ∈ A, b ≠ x ∧ b ≠ y
    · obtain ⟨b, hbA, hbx, hby⟩ := hb
      obtain ⟨f, hf0, hf1⟩ := id hL
      let g : I → S := fun t => (f t).1
      have hgc : Continuous g := continuous_subtype_val.comp f.continuous
      have hgi : Function.Injective g := Subtype.val_injective.comp f.injective
      have hrange : range g = L := by
        ext z
        constructor
        · rintro ⟨t, rfl⟩
          exact (f t).2
        · intro hz
          obtain ⟨t, ht⟩ := f.surjective ⟨z, hz⟩
          exact ⟨t, by simp [g, ht]⟩
      obtain ⟨τ, hτ⟩ : b ∈ range g := hrange ▸ hAL hbA
      have hτ0 : (0 : I) < τ := by
        refine bot_lt_iff_ne_bot.mpr fun h => hbx ?_
        rw [← hτ, ← hf0]
        exact congrArg g h
      have hτ1 : τ < 1 := by
        refine lt_top_iff_ne_top.mpr fun h => hby ?_
        rw [← hτ, ← hf1]
        exact congrArg g h
      have hL₁ : IsLineWithEnds (g '' Icc 0 τ) x b := by
        have := isLine_piece hgc hgi hτ0
        rwa [hτ, show g 0 = x from hf0] at this
      have hL₂ : IsLineWithEnds (g '' Icc τ 1) b y := by
        have := isLine_piece hgc hgi hτ1
        rwa [hτ, show g 1 = y from hf1] at this
      have hyn : y ∉ g '' Icc 0 τ := by
        rintro ⟨t, ht, h⟩
        have : t = 1 := hgi (h.trans (show g 1 = y from hf1).symm)
        exact absurd ht.2 (by rw [this]; exact not_le.mpr hτ1)
      have hxn : x ∉ g '' Icc τ 1 := by
        rintro ⟨t, ht, h⟩
        have : t = 0 := hgi (h.trans (show g 0 = x from hf0).symm)
        exact absurd ht.1 (by rw [this]; exact not_le.mpr hτ0)
      have hc₁ : (A ∩ g '' Icc 0 τ).ncard ≤ n := by
        have : (A ∩ g '' Icc 0 τ).ncard < A.ncard :=
          ncard_lt_ncard ⟨inter_subset_left, fun h => hyn (h hy).2⟩ hA
        omega
      have hc₂ : (A ∩ g '' Icc τ 1).ncard ≤ n := by
        have : (A ∩ g '' Icc τ 1).ncard < A.ncard :=
          ncard_lt_ncard ⟨inter_subset_left, fun h => hxn (h hx).2⟩ hA
        omega
      have hb₁ : b ∈ g '' Icc 0 τ := ⟨τ, ⟨hτ0.le, le_rfl⟩, hτ⟩
      have hb₂ : b ∈ g '' Icc τ 1 := ⟨τ, ⟨le_rfl, hτ1.le⟩, hτ⟩
      have hx₁ : x ∈ g '' Icc 0 τ := ⟨0, ⟨le_rfl, hτ0.le⟩, hf0⟩
      have hy₂ : y ∈ g '' Icc τ 1 := ⟨1, ⟨hτ1.le, le_rfl⟩, hf1⟩
      obtain ⟨D₁, hU₁, hV₁⟩ := ih hL₁ hbx.symm (hA.inter_of_left _) ⟨hx, hx₁⟩ ⟨hbA, hb₁⟩
        inter_subset_right hc₁
      obtain ⟨D₂, hU₂, hV₂⟩ := ih hL₂ hby (hA.inter_of_left _) ⟨hbA, hb₂⟩ ⟨hy, hy₂⟩
        inter_subset_right hc₂
      have hmeet : D₁.U ∩ D₂.U ⊆ D₁.V ∩ D₂.V := by
        rw [hU₁, hU₂, hV₁, hV₂]
        rintro z ⟨⟨s, hs, rfl⟩, ⟨t, ht, ht'⟩⟩
        have hst : t = s := hgi ht'
        have hs' : s = τ := le_antisymm hs.2 (hst ▸ ht.1)
        subst hs'
        rw [hτ]
        exact ⟨⟨hbA, hb₁⟩, ⟨hbA, hb₂⟩⟩
      refine ⟨D₁.glue D₂ hmeet, ?_, ?_⟩
      · change D₁.U ∪ D₂.U = L
        rw [hU₁, hU₂, ← image_union, ← hrange, ← image_univ]
        congr 1
        ext t
        simp only [mem_union, mem_Icc, mem_univ, iff_true]
        rcases le_total t τ with h | h
        · exact Or.inl ⟨t.2.1, h⟩
        · exact Or.inr ⟨h, t.2.2⟩
      · change D₁.V ∪ D₂.V = A
        rw [hV₁, hV₂, ← inter_union_distrib_left, inter_eq_left]
        intro z hz
        obtain ⟨t, rfl⟩ : z ∈ range g := hrange ▸ hAL hz
        rcases le_total t τ with h | h
        · exact Or.inl ⟨t, ⟨t.2.1, h⟩, rfl⟩
        · exact Or.inr ⟨t, ⟨h, t.2.2⟩, rfl⟩
    · refine ⟨lineDrawing hL hxy, rfl, ?_⟩
      apply subset_antisymm
      · rintro z (rfl | rfl)
        · exact hx
        · exact hy
      · intro z hz
        by_contra h
        exact hb ⟨z, hz, fun e => h (Or.inl e), fun e => h (Or.inr e)⟩
omit [T2Space S] in
theorem exists_oArc_par {F : Set S} (hF : IsOArc F) {a : S} (ha : a ∈ F) :
    ∃ p : ℝ → S, Continuous p ∧ p 0 = a ∧ p (2 * Real.pi) = a ∧
      (∀ s t, p s = p t → ∃ m : ℤ, s = t + m * (2 * Real.pi)) ∧
      p '' Ico 0 (2 * Real.pi) = F ∧ range p ⊆ F := by
  obtain ⟨f⟩ := hF
  obtain ⟨z, hz⟩ := f.surjective ⟨a, ha⟩
  let θ₀ : ℝ := Complex.arg (z : ℂ)
  have hθ : Circle.exp θ₀ = z := Circle.exp_arg z
  let p : ℝ → S := fun s => (f (Circle.exp (θ₀ + s))).1
  have hp : Continuous p :=
    continuous_subtype_val.comp (f.continuous.comp (Circle.exp.continuous.comp (by fun_prop)))
  have h0 : p 0 = a := by simp [p, hθ, hz]
  refine ⟨p, hp, h0, ?_, ?_, ?_, ?_⟩
  · have : Circle.exp (θ₀ + 2 * Real.pi) = Circle.exp θ₀ := by
      rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
    simp only [p, this, hθ, hz]
  · intro s t h
    have h₁ := f.injective (Subtype.ext h)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h₁
    exact ⟨m, by linarith⟩
  · apply subset_antisymm
    · rintro _ ⟨s, -, rfl⟩
      exact (f _).2
    · intro y hy
      obtain ⟨w, hw⟩ := f.surjective ⟨y, hy⟩
      have hpos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
      let s := toIcoMod hpos 0 (Complex.arg (w : ℂ) - θ₀)
      have hs : s ∈ Ico 0 (0 + 2 * Real.pi) := toIcoMod_mem_Ico hpos 0 _
      rw [zero_add] at hs
      refine ⟨s, hs, ?_⟩
      have hk : (Complex.arg (w : ℂ) - θ₀) - toIcoDiv hpos 0 (Complex.arg (w : ℂ) - θ₀) • (2 * Real.pi) = s :=
        self_sub_toIcoDiv_zsmul hpos 0 _
      have he : Circle.exp (θ₀ + s) = w := by
        rw [← Circle.exp_arg w]
        refine Circle.exp_eq_exp.mpr ⟨- toIcoDiv hpos 0 (Complex.arg (w : ℂ) - θ₀), ?_⟩
        rw [← hk, zsmul_eq_mul]
        push_cast
        ring
      simp only [p, he, hw]
  · rintro _ ⟨s, rfl⟩
    exact (f _).2
theorem exists_loop_drawing {F : Set S} (hF : IsOArc F) {a : S} (ha : a ∈ F) :
    ∃ D : Drawing S, D.U = F ∧ D.V = {a} := by
  obtain ⟨p, hp, h0, h2, hper, himg, hr⟩ := exists_oArc_par hF ha
  have hpos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hsd : F \ {a} = p '' Ioo 0 (2 * Real.pi) := by
    ext y
    constructor
    · rintro ⟨hy, hya⟩
      rw [← himg] at hy
      obtain ⟨s, hs, rfl⟩ := hy
      refine ⟨s, ⟨lt_of_le_of_ne hs.1 fun h => hya ?_, hs.2⟩, rfl⟩
      rw [← h, h0]
      rfl
    · rintro ⟨s, hs, rfl⟩
      refine ⟨hr ⟨s, rfl⟩, fun h => ?_⟩
      have h' : p s = p 0 := h.trans h0.symm
      obtain ⟨m, hm⟩ := hper s 0 h'
      rw [zero_add] at hm
      have h₁ : (0 : ℝ) < m := by
        by_contra hc
        push Not at hc
        nlinarith [hs.1]
      have h₂ : (m : ℝ) < 1 := by
        by_contra hc
        push Not at hc
        nlinarith [hs.2]
      have h₃ : (0 : ℤ) < m := by exact_mod_cast h₁
      have h₄ : m < (1 : ℤ) := by exact_mod_cast h₂
      omega
  have hpc : IsPathConnected (F \ {a}) := by
    rw [hsd]
    exact ((convex_Ioo _ _).isPathConnected (nonempty_Ioo.mpr hpos)).image hp
  have hFc : IsClosed F := by
    rw [← himg]
    have : p '' Ico 0 (2 * Real.pi) = p '' Icc 0 (2 * Real.pi) := by
      apply subset_antisymm (image_mono Ico_subset_Icc_self)
      rintro _ ⟨s, hs, rfl⟩
      rcases hs.2.lt_or_eq with h | h
      · exact ⟨s, ⟨hs.1, h⟩, rfl⟩
      · exact ⟨0, ⟨le_rfl, hpos⟩, by rw [h, h0, h2]⟩
    rw [this]
    exact (isCompact_Icc.image hp).isClosed
  have hcl : closure (F \ {a}) = F := by
    apply subset_antisymm (closure_minimal sdiff_subset hFc)
    rw [hsd]
    intro y hy
    rw [← himg] at hy
    obtain ⟨s, hs, rfl⟩ := hy
    have : s ∈ closure (Ioo 0 (2 * Real.pi)) := by
      rw [closure_Ioo hpos.ne]
      exact Ico_subset_Icc_self hs
    exact map_mem_closure hp this fun t ht => ⟨t, ht, rfl⟩
  have huniq : ∀ C ∈ arcComponentsIn (F \ {a}), C = F \ {a} := by
    rintro C ⟨-, hsub, -, hmax⟩
    exact (hmax _ Subset.rfl hpc hsub).symm
  refine ⟨{ U := F, V := {a}, V_subset_U := singleton_subset_iff.mpr ha, isClosed_U := hFc,
            finite_V := finite_singleton a, finite_edges := ?_, edge_cond := ?_ }, rfl, rfl⟩
  · exact (finite_singleton _).subset fun C hC => huniq C hC
  · intro e he
    obtain rfl := huniq e he
    rw [hcl]
    exact Or.inr ⟨a, inter_eq_right.mpr (singleton_subset_iff.mpr ha), hF⟩
theorem exists_drawing_on_oArc {F A : Set S} (hF : IsOArc F) (hA : A.Finite) (hne : A.Nonempty)
    (hAF : A ⊆ F) : ∃ D : Drawing S, D.U = F ∧ D.V = A := by
  by_cases hs : ∃ a, A = {a}
  · obtain ⟨a, rfl⟩ := hs
    exact exists_loop_drawing hF (hAF rfl)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ A, y ≠ x := by
    by_contra h
    push Not at h
    exact hs ⟨x, eq_singleton_iff_unique_mem.mpr ⟨hx, h⟩⟩
  obtain ⟨p, hp, h0, h2, hper, himg, hr⟩ := exists_oArc_par hF (hAF hx)
  have hpos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  obtain ⟨α, hα, rfl⟩ : y ∈ p '' Ico 0 (2 * Real.pi) := himg ▸ hAF hy
  have hα0 : 0 < α := by
    refine lt_of_le_of_ne hα.1 fun h => hxy ?_
    rw [← h, h0]
  have hclose : ∀ {s t : ℝ}, p s = p t → |s - t| < 2 * Real.pi → s = t := by
    intro s t h hd
    obtain ⟨m, hm⟩ := hper s t h
    have hm0 : m = 0 := by
      by_contra hc
      have h₁ : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hc
      have h₂ : |s - t| = |(m : ℝ)| * (2 * Real.pi) := by
        rw [hm, add_sub_cancel_left, abs_mul, abs_of_pos hpos]
      nlinarith
    rw [hm, hm0]
    simp
  have hi₁ : InjOn p (Icc 0 α) := fun s hs t ht h => hclose h (by
    rw [abs_lt]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2, hα.2])
  have hi₂ : InjOn p (Icc α (2 * Real.pi)) := fun s hs t ht h => hclose h (by
    rw [abs_lt]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2, hα0])
  have hL₁ := isLine_of_injOn hp hα0 hi₁
  have hL₂ := isLine_of_injOn hp hα.2 hi₂
  rw [h0] at hL₁
  rw [h2] at hL₂
  have hx₁ : x ∈ p '' Icc 0 α := ⟨0, ⟨le_rfl, hα0.le⟩, h0⟩
  have hx₂ : x ∈ p '' Icc α (2 * Real.pi) := ⟨2 * Real.pi, ⟨hα.2.le, le_rfl⟩, h2⟩
  have hy₁ : p α ∈ p '' Icc 0 α := ⟨α, ⟨hα0.le, le_rfl⟩, rfl⟩
  have hy₂ : p α ∈ p '' Icc α (2 * Real.pi) := ⟨α, ⟨le_rfl, hα.2.le⟩, rfl⟩
  have hFeq : p '' Icc 0 α ∪ p '' Icc α (2 * Real.pi) = F := by
    apply subset_antisymm
    · rintro _ (⟨s, -, rfl⟩ | ⟨s, -, rfl⟩) <;> exact hr ⟨s, rfl⟩
    · rw [← himg]
      rintro _ ⟨s, hs, rfl⟩
      rcases le_total s α with h | h
      · exact Or.inl ⟨s, ⟨hs.1, h⟩, rfl⟩
      · exact Or.inr ⟨s, ⟨h, hs.2.le⟩, rfl⟩
  obtain ⟨D₁, hU₁, hV₁⟩ := exists_drawing_on_line _ hL₁ hxy.symm (hA.inter_of_left _) ⟨hx, hx₁⟩
    ⟨hy, hy₁⟩ inter_subset_right le_rfl
  obtain ⟨D₂, hU₂, hV₂⟩ := exists_drawing_on_line _ hL₂ hxy (hA.inter_of_left _) ⟨hy, hy₂⟩
    ⟨hx, hx₂⟩ inter_subset_right le_rfl
  have hmeet : D₁.U ∩ D₂.U ⊆ D₁.V ∩ D₂.V := by
    rw [hU₁, hU₂, hV₁, hV₂]
    rintro _ ⟨⟨s, hs, rfl⟩, ⟨t, ht, ht'⟩⟩
    obtain ⟨m, hm⟩ := hper t s ht'
    by_cases hst : s = α
    · subst hst
      exact ⟨⟨hy, hy₁⟩, ⟨hy, hy₂⟩⟩
    have hs' : s < α := lt_of_le_of_ne hs.2 hst
    by_cases hs0 : s = 0
    · subst hs0
      rw [h0]
      exact ⟨⟨hx, hx₁⟩, ⟨hx, hx₂⟩⟩
    have hs0' : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
    have hmm : (0 : ℝ) < m ∧ (m : ℝ) < 1 := by
      constructor <;> nlinarith [ht.1, ht.2, Real.two_pi_pos]
    have h₃ : (0 : ℤ) < m := by exact_mod_cast hmm.1
    have h₄ : m < (1 : ℤ) := by exact_mod_cast hmm.2
    omega
  refine ⟨D₁.glue D₂ hmeet, ?_, ?_⟩
  · change D₁.U ∪ D₂.U = F
    rw [hU₁, hU₂, hFeq]
  · change D₁.V ∪ D₂.V = A
    rw [hV₁, hV₂, ← inter_union_distrib_left, hFeq]
    exact inter_eq_left.mpr hAF
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval

variable {S : Type} [TopologicalSpace S]
theorem arcComponent_eq {F C D : Set S} (hC : C ∈ arcComponentsIn F) (hD : D ∈ arcComponentsIn F)
    {x : S} (hxC : x ∈ C) (hxD : x ∈ D) : C = D := by
  have hu : IsPathConnected (C ∪ D) := hC.2.2.1.union hD.2.2.1 ⟨x, hxC, hxD⟩
  have h₁ := hC.2.2.2 _ (union_subset hC.2.1 hD.2.1) hu subset_union_left
  have h₂ := hD.2.2.2 _ (union_subset hC.2.1 hD.2.1) hu subset_union_right
  exact h₂.symm.trans h₁ |>.symm
def pointsDrawing [T1Space S] {A : Set S} (hA : A.Finite) : Drawing S where
  U := A
  V := A
  V_subset_U := Subset.rfl
  isClosed_U := hA.isClosed
  finite_V := hA
  finite_edges := by
    refine finite_empty.subset ?_
    rintro C ⟨⟨x, hx⟩, hsub, -⟩
    simpa using hsub hx
  edge_cond := by
    rintro C ⟨⟨x, hx⟩, hsub, -⟩
    simpa using hsub hx
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval

variable {S : Type} [TopologicalSpace S] {Γ Γ' : Drawing S}
theorem exists_halfT_eq {s t : I} (h : s ≤ halfT t) : ∃ t', t' ≤ t ∧ halfT t' = s := by
  have h' : (s : ℝ) ≤ (t : ℝ) / 2 := h
  have ht := t.2.2
  refine ⟨⟨2 * s, by have := s.2.1; positivity, by linarith⟩, ?_, ?_⟩
  · show 2 * (s : ℝ) ≤ t
    linarith
  · exact Subtype.ext (by show 2 * (s : ℝ) / 2 = s; ring)
theorem halfT_pos {t : I} (h : 0 < t) : 0 < halfT t := by
  have h' : (0 : ℝ) < t := h
  show (0 : ℝ) < (t : ℝ) / 2
  positivity
theorem halfT_lt_one (t : I) : halfT t < 1 := by
  show (t : ℝ) / 2 < 1
  linarith [t.2.2]
theorem exists_edge_path [T2Space S] {H : Drawing S} {γ : Set S → I → S} (hγ : EdgePar H γ)
    {x c : S} (i : halfEdges H γ x) (hxc : x ≠ c) (hc : c ∈ H.V) (hcl : c ∈ closure i.1.1) :
    ∃ G : I → S, Continuous G ∧ Function.Injective G ∧ G 0 = x ∧ G 1 = c ∧
      range G = closure i.1.1 ∧ ∀ t, spoke γ i.1 t = G (halfT t) := by
  obtain ⟨⟨e, b⟩, he, hb⟩ := i
  dsimp only at he hb hcl ⊢
  obtain ⟨b', hb'⟩ := exists_end_eq hγ he hc hcl
  have hbb : b' = !b := by
    cases b <;> cases b' <;> first | rfl | exact (hxc (hb.symm.trans hb')).elim
  subst hbb
  have hne : γ e 0 ≠ γ e 1 := by
    intro h
    apply hxc
    cases b
    · simpa [endOf, ← hb, ← hb'] using h
    · simpa [endOf, ← hb, ← hb'] using h.symm
  obtain ⟨G, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_fullPar hγ he b hne
  exact ⟨G, h₁, h₂, h₃.trans hb, h₄.trans hb', h₅, h₆⟩
variable [T2Space S] [ConnectedSpace S] (hrad : PreRad (PaintingOrDrawing.drawing Γ) Γ')
  (hS : IsClosedSurface S)
include hrad hS
omit [ConnectedSpace S] in
theorem corner_has_edge {γ : Set S → I → S} (hγ : EdgePar (radialUnion hrad) γ) {x : S}
    (hx : x ∈ Γ.V) {next : halfEdges (radialUnion hrad) γ x → halfEdges (radialUnion hrad) γ x}
    {ρ P Q : halfEdges (radialUnion hrad) γ x → Set S} {W : Set S}
    {τ : halfEdges (radialUnion hrad) γ x → I}
    (hsec : IsSectors (radialUnion hrad) γ x next ρ P W Q τ) (k : halfEdges (radialUnion hrad) γ x)
    (hk : k.1.1 ∈ Γ'.E) (hn : (next k).1.1 ∈ Γ'.E) : False := by
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  have hcor := IsSectors.corners hsec
  have hpR : ρ k ∈ (radialUnion hrad).R := IsCorners.region hcor k
  obtain ⟨r, hr, hpr⟩ := exists_region_of_sub hrad hpR
  obtain ⟨c, ⟨hc, hcV⟩, -⟩ := hrad.2.2.2.1 r hr
  have hxU : x ∉ r := fun h => region_subset hr h (Γ.V_subset_U hx)
  have hxc : x ≠ c := fun h => hxU (h ▸ hc)
  have hcH : c ∈ (radialUnion hrad).V := by
    rw [radialUnion_V]
    exact hcV
  obtain ⟨j, hj⟩ := next_surjective hcor k
  have hkcl : k.1.1 ⊆ closure (ρ k) := by
    have := IsCorners.right hcor j
    rwa [hj] at this
  have hncl : (next k).1.1 ⊆ closure (ρ k) := IsCorners.left hcor k
  have hxk : x ∈ closure k.1.1 := by
    have := end_mem_closure hγ k.2.1 k.1.2
    rwa [k.2.2] at this
  have hxn : x ∈ closure (next k).1.1 := by
    have := end_mem_closure hγ (next k).2.1 (next k).1.2
    rwa [(next k).2.2] at this
  obtain ⟨hcapk, -, hrk⟩ := spoke_facts hrad hS hk hr hpr hkcl hc hcV hx hxk
  obtain ⟨hcapn, -, hrn⟩ := spoke_facts hrad hS hn hr hpr hncl hc hcV hx hxn
  have hclk : c ∈ closure k.1.1 ∩ Γ'.V := by rw [hcapk]; simp
  have hcln : c ∈ closure (next k).1.1 ∩ Γ'.V := by rw [hcapn]; simp
  obtain ⟨G₁, hG₁, hi₁, h₁0, h₁1, hr₁, hs₁⟩ := exists_edge_path hγ k hxc hcH hclk.1
  obtain ⟨G₂, hG₂, hi₂, h₂0, h₂1, hr₂, hs₂⟩ := exists_edge_path hγ (next k) hxc hcH hcln.1
  have hne : k.1.1 ≠ (next k).1.1 := by
    intro he
    have hb : k.1.2 ≠ (next k).1.2 := fun h =>
      IsSectors.next_ne hsec k (Subtype.ext (Prod.ext he.symm h.symm))
    obtain ⟨b', hb'⟩ := exists_end_eq hγ k.2.1 hcH hclk.1
    have hk₂ := k.2.2
    have hn₂ := (next k).2.2
    rw [← he] at hn₂
    have : b' = k.1.2 ∨ b' = (next k).1.2 := by
      revert hb
      cases b' <;> cases k.1.2 <;> cases (next k).1.2 <;> simp
    rcases this with h | h
    · rw [h] at hb'
      exact hxc (hk₂.symm.trans hb')
    · rw [h] at hb'
      exact hxc (hn₂.symm.trans hb')
  have hmeet : range G₁ ∩ range G₂ ⊆ {x, c} := by
    rw [hr₁, hr₂, ← hcapk]
    exact fun y hy => ⟨hy.1, closure_inter_subset_V hk hn hne hy⟩
  have hU₁ : closure k.1.1 ⊆ (radialUnion hrad).U := fun y hy =>
    Or.inr (Γ'.closure_subset_U hk hy)
  have hU₂ : closure (next k).1.1 ⊆ (radialUnion hrad).U := fun y hy =>
    Or.inr (Γ'.closure_subset_U hn hy)
  have hsnz : ∀ {G : I → S}, G 0 = x → Function.Injective G → ∀ s, s ≠ 0 → G s ≠ x :=
    fun h0 hi s hs h => hs (hi (h.trans h0.symm))
  obtain ⟨Δ, hΔ, hsub, hb⟩ := exists_disc_of_corner hS (IsSectors.disc hsec k)
    (IsSectors.bd hsec k) (IsSectors.isOpen hsec) (IsSectors.mem hsec) (hrad.1.2 r hr) hxU hG₁ hG₂
    hi₁ hi₂ h₁0 h₂0 h₁1 h₂1 hmeet
    (fun s hs => hrk _ (hr₁ ▸ ⟨s, rfl⟩) (hsnz h₁0 hi₁ s hs))
    (fun s hs => hrn _ (hr₂ ▸ ⟨s, rfl⟩) (hsnz h₂0 hi₂ s hs))
    (ρ' := ρ k) (fun y hyW hyQ hyb => IsSectors.sub hsec k (IsSectors.inside hsec k ⟨⟨hyW, hyQ⟩, hyb⟩))
    hpr
    (disjoint_left.mpr fun y hy h => region_subset hpR hy (hU₁ (hr₁ ▸ h)))
    (disjoint_left.mpr fun y hy h => region_subset hpR hy (hU₂ (hr₂ ▸ h)))
    (halfT_pos (IsSectors.pos hsec k)) (halfT_pos (IsSectors.pos hsec (next k)))
    (halfT_lt_one _) (halfT_lt_one _)
    (fun s hs => by
      obtain ⟨t, ht, rfl⟩ := exists_halfT_eq hs
      rw [← hs₁]
      exact IsSectors.left hsec k t ht)
    (fun s hs => by
      obtain ⟨t, ht, rfl⟩ := exists_halfT_eq hs
      rw [← hs₂]
      exact IsSectors.right hsec k t ht)
  rw [hr₁, hr₂] at hb
  exact no_bigon hrad hS hk hn hne hx hr hc hcV hcapk hcapn hΔ hsub hb
omit [ConnectedSpace S] [T2Space S] hS in
theorem edge_cases {γ : Set S → I → S} {x : S} (k : halfEdges (radialUnion hrad) γ x) :
    k.1.1 ∈ Γ.E ∨ k.1.1 ∈ Γ'.E := by
  have := k.2.1
  rwa [radialUnion_E] at this
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval

variable {S : Type} [TopologicalSpace S] {Γ Γ' : Drawing S} [T2Space S] [ConnectedSpace S]
  (hrad : PreRad (PaintingOrDrawing.drawing Γ) Γ') (hS : IsClosedSurface S)
include hrad hS
omit [ConnectedSpace S] in
theorem spoke_half_unique {s : Set S} (hs : s ∈ Γ'.E) {γ : Set S → I → S}
    (hγ : EdgePar (radialUnion hrad) γ) :
    ∃ x : Γ.V, ∃ φ : halfEdges (radialUnion hrad) γ x.1, φ.1.1 = s ∧
      ∀ (x' : Γ.V) (φ' : halfEdges (radialUnion hrad) γ x'.1), φ'.1.1 = s → x' = x ∧ φ'.1 = φ.1 := by
  obtain ⟨v, hv, r, hr, w, hwr, hwV, hcap, -⟩ := spoke_ends hrad hS hs
  have hvcl : v ∈ closure s ∩ Γ'.V := by rw [hcap]; simp
  have hwcl : w ∈ closure s ∩ Γ'.V := by rw [hcap]; simp
  have hsH : s ∈ (radialUnion hrad).E := by
    rw [radialUnion_E]
    exact Or.inr hs
  have hvH : v ∈ (radialUnion hrad).V := by
    rw [radialUnion_V]
    exact hvcl.2
  have hwH : w ∈ (radialUnion hrad).V := by
    rw [radialUnion_V]
    exact hwV
  obtain ⟨b, hb⟩ := exists_end_eq hγ hsH hvH hvcl.1
  obtain ⟨b', hb'⟩ := exists_end_eq hγ hsH hwH hwcl.1
  have hvw : v ≠ w := fun h => notMem_V_of_mem_region hr hwr (h ▸ hv)
  have hbb : b' = !b := by
    cases b <;> cases b' <;> first | rfl | exact (hvw (hb.symm.trans hb')).elim
  refine ⟨⟨v, hv⟩, ⟨(s, b), hsH, hb⟩, rfl, ?_⟩
  rintro ⟨x', hx'⟩ ⟨⟨s', c⟩, hs', hc⟩ rfl
  dsimp only at hs' hc ⊢
  have hm : x' ∈ ({v, w} : Set S) := hcap ▸ ⟨hc ▸ end_mem_closure hγ hs' c, radial_V hrad hx'⟩
  have hx'v : x' = v := by
    rcases hm with h | h
    · exact h
    · exact (notMem_V_of_mem_region hr hwr (h ▸ hx')).elim
  subst hx'v
  refine ⟨rfl, ?_⟩
  have hcb : c = b := by
    subst hbb
    cases b <;> cases c <;> first | rfl | exact (hvw (hc.symm.trans hb')).elim
  rw [hcb]
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval

variable {S : Type} [TopologicalSpace S]
section Bound
variable [T2Space S] {Γ Γ' : Drawing S}
theorem ncard_spokes_le (hrad : PreRad (PaintingOrDrawing.drawing Γ) Γ') (hS : IsClosedSurface S) :
    Γ'.E.ncard ≤ Γ.V.ncard + 2 * Γ.E.ncard := by
  classical
  by_cases hemp : Γ'.E = ∅
  · simp [hemp]
  obtain ⟨s₀, hs₀⟩ := nonempty_iff_ne_empty.mpr hemp
  obtain ⟨y₀, -⟩ := hs₀.1
  have hne : Nonempty S := ⟨y₀⟩
  obtain ⟨γ, hγ⟩ := exists_edgePar (radialUnion hrad)
  let H := radialUnion hrad
  let Half := Σ y : Γ.V, halfEdges H γ y.1
  have hspoke : ∀ s : Γ'.E, ∃ p : Half, p.2.1.1 = s.1 := fun s => by
    obtain ⟨x, φ, h, -⟩ := spoke_half_unique hrad hS s.2 hγ
    exact ⟨⟨x, φ⟩, h⟩
  choose p hp using hspoke
  have hpinj : Function.Injective p := fun s t h => Subtype.ext (by rw [← hp, ← hp, h])
  have hsec : ∀ y : Γ.V, 2 ≤ Nat.card (halfEdges H γ y.1) →
      ∃ next ρ P W Q τ, IsSectors H γ y.1 next ρ P W Q τ := fun y h2 =>
    exists_sectors hS _ hγ
      (by rw [show H.V = Γ'.V from radialUnion_V hrad]; exact radial_V hrad y.2) h2
  let succ : ∀ y : Γ.V, halfEdges H γ y.1 → halfEdges H γ y.1 := fun y =>
    if h : 2 ≤ Nat.card (halfEdges H γ y.1) then (hsec y h).choose else id
  have hsucc : ∀ y (h : 2 ≤ Nat.card (halfEdges H γ y.1)),
      ∃ ρ P W Q τ, IsSectors H γ y.1 (succ y) ρ P W Q τ := fun y h => by
    simp only [succ, h, dite_true]
    exact (hsec y h).choose_spec
  let Φ : Half → S ⊕ (Set S × Bool) := fun q =>
    if 2 ≤ Nat.card (halfEdges H γ q.1.1) then Sum.inr (succ q.1 q.2).1 else Sum.inl q.1.1
  have hinj : Function.Injective Φ := by
    rintro ⟨y, a⟩ ⟨z, b⟩ hst
    by_cases hs : 2 ≤ Nat.card (halfEdges H γ y.1) <;> by_cases ht : 2 ≤ Nat.card (halfEdges H γ z.1)
    · simp only [Φ, hs, ht, ite_true, Sum.inr.injEq] at hst
      have hvx : y = z := by
        have h₁ := (succ y a).2.2
        have h₂ := (succ z b).2.2
        rw [hst] at h₁
        exact Subtype.ext (h₁.symm.trans h₂)
      subst hvx
      obtain ⟨ρ, P, W, Q, τ, hc⟩ := hsucc y hs
      have := hc.corners.inj (Subtype.ext hst)
      rw [this]
    · have h₁ : Φ ⟨y, a⟩ = Sum.inr (succ y a).1 := ite_eq_left_iff.mpr fun h => absurd hs h
      have h₂ : Φ ⟨z, b⟩ = Sum.inl z.1 := ite_eq_right_iff.mpr fun h => absurd h ht
      rw [h₁, h₂] at hst
      cases hst
    · have h₁ : Φ ⟨y, a⟩ = Sum.inl y.1 := ite_eq_right_iff.mpr fun h => absurd h hs
      have h₂ : Φ ⟨z, b⟩ = Sum.inr (succ z b).1 := ite_eq_left_iff.mpr fun h => absurd ht h
      rw [h₁, h₂] at hst
      cases hst
    · simp only [Φ, hs, ht, ite_false, Sum.inl.injEq] at hst
      have hvx : y = z := Subtype.ext hst
      subst hvx
      have hfin : Finite (halfEdges H γ y.1) := finite_halfEdges H γ y.1
      have : Subsingleton (halfEdges H γ y.1) := by
        rw [← Finite.card_le_one_iff_subsingleton]
        omega
      rw [Subsingleton.elim a b]
  let T : Set (S ⊕ (Set S × Bool)) := Sum.inl '' Γ.V ∪ Sum.inr '' (Γ.E ×ˢ univ)
  have hmaps : ∀ s, Φ (p s) ∈ T := by
    intro s
    by_cases h : 2 ≤ Nat.card (halfEdges H γ (p s).1.1)
    · simp only [Φ, h, ite_true]
      refine Or.inr ⟨(succ (p s).1 (p s).2).1, ⟨?_, mem_univ _⟩, rfl⟩
      obtain ⟨ρ, P, W, Q, τ, hc⟩ := hsucc _ h
      refine (edge_cases hrad (succ (p s).1 (p s).2)).resolve_right fun h' => ?_
      exact corner_has_edge hrad hS hγ (p s).1.2 hc (p s).2 (by rw [hp]; exact s.2) h'
    · simp only [Φ, h, ite_false]
      exact Or.inl ⟨_, (p s).1.2, rfl⟩
  have hVf : Γ.V.Finite := Γ.finite_V
  have hEf : Γ.E.Finite := Γ.finite_edges
  have hEf' : Γ'.E.Finite := Γ'.finite_edges
  have hTf : T.Finite := (hVf.image _).union ((hEf.prod finite_univ).image _)
  have hle : Γ'.E.ncard ≤ T.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    have := hTf.to_subtype
    exact Nat.card_le_card_of_injective (fun s => (⟨Φ (p s), hmaps s⟩ : T))
      fun s t h => hpinj (hinj (congrArg Subtype.val h))
  refine hle.trans ((ncard_union_le _ _).trans ?_)
  have h₁ : (Sum.inl '' Γ.V : Set (S ⊕ (Set S × Bool))).ncard ≤ Γ.V.ncard := ncard_image_le hVf
  have h₂ : (Sum.inr '' (Γ.E ×ˢ univ) : Set (S ⊕ (Set S × Bool))).ncard ≤ (Γ.E ×ˢ (univ : Set Bool)).ncard :=
    ncard_image_le (hEf.prod finite_univ)
  have h₃ : (Γ.E ×ˢ (univ : Set Bool)).ncard = Γ.E.ncard * 2 := by
    rw [ncard_prod]
    simp
  omega
end Bound
section Existence
variable [T2Space S]
theorem pointsDrawing_E {A : Set S} (hA : A.Finite) : (pointsDrawing hA).E = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro C ⟨⟨x, hx⟩, hsub, -⟩
  simpa [pointsDrawing] using hsub hx
end Existence
end GraphMinor.GM11
end
section
namespace GraphMinor.GM19
open Set Function Topology GraphMinor.Surface unitInterval

section Arc
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
instance : PathConnectedSpace I :=
  isPathConnected_iff_pathConnectedSpace.1 ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
theorem exists_arcComp_superset {F C : Set X} (hC : IsPathConnected C) (hCF : C ⊆ F) :
    ∃ c ∈ arcComponentsIn F, C ⊆ c := by
  obtain ⟨x, hx⟩ := hC.nonempty
  have hc : IsPathConnected (pathComponentIn F x) := isPathConnected_pathComponentIn (hCF hx)
  refine ⟨_, ⟨⟨x, mem_pathComponentIn_self (hCF hx)⟩, pathComponentIn_subset, hc,
    fun D hDF hD hcD ↦ ?_⟩, fun y hy ↦ (hC.joinedIn x hx y hy).mono hCF⟩
  refine Subset.antisymm (fun y hy ↦ ?_) hcD
  exact (hD.joinedIn x (hcD (mem_pathComponentIn_self (hCF hx))) y hy).mono hDF
theorem arcComp_eq_of_mem {F a b : Set X} (ha : a ∈ arcComponentsIn F) (hb : b ∈ arcComponentsIn F)
    {x : X} (hxa : x ∈ a) (hxb : x ∈ b) : a = b := by
  have hu : IsPathConnected (a ∪ b) := ha.2.2.1.union hb.2.2.1 ⟨x, hxa, hxb⟩
  have h₁ := ha.2.2.2 (a ∪ b) (union_subset ha.2.1 hb.2.1) hu subset_union_left
  have h₂ := hb.2.2.2 (a ∪ b) (union_subset ha.2.1 hb.2.1) hu subset_union_right
  rw [← h₁, h₂]
theorem mem_arcComp_of_path {F e : Set X} (he : e ∈ arcComponentsIn F) {φ : I → X}
    (hφ : Continuous φ) (hF : ∀ t, φ t ∈ F) (h1 : φ 1 ∈ e) : φ 0 ∈ e := by
  have hK : IsPathConnected (φ '' univ) := isPathConnected_univ.image hφ
  have hu := he.2.2.1.union hK ⟨φ 1, h1, mem_image_of_mem _ (mem_univ _)⟩
  have h := he.2.2.2 _ (union_subset he.2.1 (by rintro _ ⟨t, -, rfl⟩; exact hF t)) hu
    subset_union_left
  rw [← h]
  exact Or.inr (mem_image_of_mem _ (mem_univ _))
theorem arcComponentsIn_image {ι : X → Y} (hι : IsEmbedding ι) {F : Set X} {C : Set Y}
    (hC : C ∈ arcComponentsIn (ι '' F)) : ∃ c ∈ arcComponentsIn F, ι '' c = C := by
  have hCr : ι '' (ι ⁻¹' C) = C := image_preimage_eq_of_subset (hC.2.1.trans (image_subset_range _ _))
  have hpc : IsPathConnected (ι ⁻¹' C) := by
    rw [hι.isInducing.isPathConnected_iff, hCr]
    exact hC.2.2.1
  have hsub : ι ⁻¹' C ⊆ F := fun x hx ↦ by
    obtain ⟨y, hy, hyx⟩ := hC.2.1 hx
    exact hι.injective hyx ▸ hy
  refine ⟨ι ⁻¹' C, ⟨hpc.nonempty, hsub, hpc, fun D hDF hD hCD ↦ ?_⟩, hCr⟩
  have h := hC.2.2.2 (ι '' D) (image_mono hDF) (hD.image hι.continuous)
    (by rw [← hCr]; exact image_mono hCD)
  rw [← h, preimage_image_eq _ hι.injective]
theorem connectedComponentIn_union_left {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (hd : Disjoint A B) {x : X} (hx : x ∈ A) :
    connectedComponentIn (A ∪ B) x = connectedComponentIn A x := by
  refine Subset.antisymm ?_ (connectedComponentIn_mono _ subset_union_left)
  have hc : IsPreconnected (connectedComponentIn (A ∪ B) x) := isPreconnected_connectedComponentIn
  have hxc : x ∈ connectedComponentIn (A ∪ B) x := mem_connectedComponentIn (Or.inl hx)
  have hs : connectedComponentIn (A ∪ B) x ⊆ A :=
    hc.subset_left_of_subset_union hA hB hd (connectedComponentIn_subset _ _) ⟨x, hxc, hx⟩
  exact hc.subset_connectedComponentIn hxc hs
end Arc
variable {S : Type} [TopologicalSpace S]
namespace Painting
theorem isDisc_of_three (Γ : Painting S) {e : Set S} (he : e ∈ Γ.E) (h3 : (tilde e).ncard = 3) :
    IsClosedDisc (closure e) ∧ tilde e ⊆ discBd (closure e) ∧ (tilde e).Finite := by
  rcases Γ.edge_shape e he with h | h
  · have := h.1
    omega
  · exact ⟨h.2.2.1, h.2.2.2, h.2.1⟩
theorem size_cases (Γ : Painting S) {e : Set S} (he : e ∈ Γ.E) :
    (tilde e).ncard = 2 ∨ (tilde e).ncard = 3 := by
  rcases Γ.edge_shape e he with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1
theorem closure_subset_U (Γ : Painting S) {e : Set S} (he : e ∈ Γ.E) : closure e ⊆ Γ.U :=
  closure_minimal (he.2.1.trans sdiff_subset) Γ.isClosed_U
theorem disjoint_V (Γ : Painting S) {e : Set S} (he : e ∈ Γ.E) {x : S} (hx : x ∈ e) : x ∉ Γ.V :=
  (he.2.1 hx).2
theorem exists_line (Γ : Painting S) {e : Set S} (he : e ∈ Γ.E) (h2 : (tilde e).ncard = 2) :
    ∃ (f : I ≃ₜ closure e), (f 0).1 ≠ (f 1).1 ∧ tilde e = {(f 0).1, (f 1).1} := by
  rcases Γ.edge_shape e he with h | h
  · obtain ⟨-, hfin, ⟨f⟩, hends⟩ := h
    have hne : (f 0).1 ≠ (f 1).1 := fun h ↦ by
      have := f.injective (Subtype.ext h)
      exact zero_ne_one this
    have h0 : (f 0).1 ∈ tilde e := hends ▸ ⟨(f 1).1, f, rfl, rfl⟩
    have h1 : (f 1).1 ∈ tilde e := by
      rw [← hends]
      refine ⟨(f 0).1, (unitInterval.symmHomeomorph.trans f), ?_, ?_⟩ <;> simp
    refine ⟨f, hne, ?_⟩
    have hsub : ({(f 0).1, (f 1).1} : Set S) ⊆ tilde e := by
      rintro x (rfl | rfl)
      · exact h0
      · exact h1
    refine (eq_of_subset_of_ncard_le hsub ?_ hfin).symm
    rw [ncard_pair hne, h2]
  · have := h.1
    omega
theorem tilde_subset_V (Γ : Painting S) {e : Set S} (he : e ∈ Γ.E) : tilde e ⊆ Γ.V := by
  intro x hx
  by_contra hxV
  have hxU : x ∈ Γ.U := Γ.closure_subset_U he hx.1
  have hmem : ∀ y, y ∈ e ∨ y = x → y ∈ Γ.U \ Γ.V := by
    rintro y (hy | rfl)
    · exact he.2.1 hy
    · exact ⟨hxU, hxV⟩
  rcases Γ.size_cases he with h2 | h3
  · obtain ⟨f, hne, hset⟩ := Γ.exists_line he h2
    have hsame : ∀ t : I, t ≠ 0 → t ≠ 1 → (f t).1 ∈ e := by
      intro t h0 h1
      by_contra hn
      have : (f t).1 ∈ tilde e := ⟨(f t).2, hn⟩
      rw [hset] at this
      rcases this with h | h
      · exact h0 (f.injective (Subtype.ext h))
      · exact h1 (f.injective (Subtype.ext h))
    let half : I := ⟨1 / 2, by norm_num, by norm_num⟩
    have hhalf : (f half).1 ∈ e := hsame half
      (fun h ↦ by have := congrArg Subtype.val h; norm_num [half] at this)
      (fun h ↦ by have := congrArg Subtype.val h; norm_num [half] at this)
    have hx' : x = (f 0).1 ∨ x = (f 1).1 := by
      rw [hset] at hx
      exact hx
    rcases hx' with rfl | rfl
    · let φ : I → S := fun t ↦ (f ⟨t.1 / 2, by have := t.2.1; positivity, by
        have := t.2.2; linarith⟩).1
      have hφ : Continuous φ := by
        refine continuous_subtype_val.comp (f.continuous.comp (Continuous.subtype_mk ?_ _))
        exact continuous_subtype_val.div_const 2
      have h0 : φ 0 = (f 0).1 := by
        simp only [φ]
        congr 2
        exact Subtype.ext (by simp)
      have h1 : φ 1 = (f half).1 := by
        simp only [φ]
        congr 2
        all_goals exact Subtype.ext (by simp [half])
      refine hx.2 (h0 ▸ mem_arcComp_of_path he hφ (fun t ↦ hmem _ ?_) (h1 ▸ hhalf))
      by_cases ht : t = 0
      · exact Or.inr (by rw [ht]; exact h0)
      · refine Or.inl (hsame _ (fun h ↦ ht (Subtype.ext ?_)) (fun h ↦ ?_))
        · have := congrArg Subtype.val h
          simp only [Icc.coe_zero] at this
          simpa using (by linarith : t.1 = 0)
        · have := congrArg Subtype.val h
          have ht1 := t.2.2
          simp only [Icc.coe_one] at this
          linarith
    · let φ : I → S := fun t ↦ (f ⟨1 - t.1 / 2, by have := t.2.2; linarith, by
        have := t.2.1; linarith⟩).1
      have hφ : Continuous φ := by
        refine continuous_subtype_val.comp (f.continuous.comp (Continuous.subtype_mk ?_ _))
        exact continuous_const.sub (continuous_subtype_val.div_const 2)
      have h0 : φ 0 = (f 1).1 := by
        simp only [φ]
        congr 2
        exact Subtype.ext (by simp)
      have h1 : φ 1 = (f half).1 := by
        simp only [φ]
        congr 2
        all_goals exact Subtype.ext (by simp [half]; try norm_num)
      refine hx.2 (h0 ▸ mem_arcComp_of_path he hφ (fun t ↦ hmem _ ?_) (h1 ▸ hhalf))
      by_cases ht : t = 0
      · exact Or.inr (by rw [ht]; exact h0)
      · refine Or.inl (hsame _ (fun h ↦ ?_) (fun h ↦ ht (Subtype.ext ?_)))
        · have := congrArg Subtype.val h
          have ht1 := t.2.2
          simp only [Icc.coe_zero] at this
          linarith
        · have := congrArg Subtype.val h
          simp only [Icc.coe_one] at this
          simpa using (by linarith : t.1 = 0)
  · obtain ⟨hD, hbd, -⟩ := Γ.isDisc_of_three he h3
    obtain ⟨h, g, c⟩ := hD.exists_isChart
    have hxb := hbd hx
    have hp : h x ∈ Metric.sphere (0 : ℂ) 1 := c.bd ▸ mem_image_of_mem h hxb
    have hnorm : ‖h x‖ = 1 := by simpa using hp
    have hball : ∀ t : I, (1 - t.1 : ℝ) • h x ∈ Metric.closedBall (0 : ℂ) 1 := fun t ↦ by
      have h1 := t.2.1
      have h2 := t.2.2
      rw [mem_closedBall_zero_iff, norm_smul, hnorm, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.2 h2)]
      linarith
    have hint : ∀ z ∈ Metric.ball (0 : ℂ) 1, g z ∈ e := by
      intro z hz
      have hz' : g z ∈ discInt (closure e) := by
        rw [c.discInt_eq]
        exact mem_image_of_mem g hz
      by_contra hn
      exact hz'.2 (hbd ⟨hz'.1, hn⟩)
    let φ : I → S := fun t ↦ g ((1 - t.1 : ℝ) • h x)
    have hφ : Continuous φ := by
      refine c.gc.comp_continuous ?_ hball
      exact (continuous_const.sub continuous_subtype_val).smul continuous_const
    have h0 : φ 0 = x := by
      simp only [φ, Icc.coe_zero, sub_zero, one_smul]
      exact c.gh (discBd_subset _ hxb)
    have hnear : ∀ t : I, t ≠ 0 → φ t ∈ e := fun t ht ↦ by
      refine hint _ ?_
      have h1 : 0 < t.1 := lt_of_le_of_ne t.2.1 (fun h ↦ ht (Subtype.ext h.symm))
      have h2 := t.2.2
      simp only [Metric.mem_ball, dist_zero_right, norm_smul, hnorm, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.2 h2)]
      linarith
    have := mem_arcComp_of_path he hφ (fun t ↦ hmem _ (by
      by_cases ht : t = 0
      · exact Or.inr (by rw [ht]; exact h0)
      · exact Or.inl (hnear t ht))) (hnear 1 one_ne_zero)
    exact hx.2 (h0 ▸ this)
theorem closure_inter_V (Γ : Painting S) {e : Set S} (he : e ∈ Γ.E) :
    closure e ∩ Γ.V = tilde e := by
  ext x
  exact ⟨fun h ↦ ⟨h.1, fun hx ↦ Γ.disjoint_V he hx h.2⟩, fun h ↦ ⟨h.1, Γ.tilde_subset_V he h⟩⟩
theorem closure_subset (Γ : Painting S) {e : Set S} (he : e ∈ Γ.E) : closure e ⊆ e ∪ Γ.V := by
  intro x hx
  by_cases h : x ∈ e
  · exact Or.inl h
  · exact Or.inr (Γ.tilde_subset_V he ⟨hx, h⟩)
theorem skU_subset (Γ : Painting S) : Γ.skU ⊆ Γ.U := by
  rintro x ((hx | hx) | hx)
  · exact Γ.V_subset hx
  · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hx
    exact (he.1.2.1 hxe).1
  · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hx
    exact Γ.closure_subset_U he.1 (discBd_subset _ hxe)
theorem mem_discBd_of_skU (Γ : Painting S) {c : Set S} (hc : c ∈ Γ.E) (h3 : (tilde c).ncard = 3)
    {x : S} (hxc : x ∈ c) (hx : x ∈ Γ.skU) : x ∈ discBd (closure c) := by
  rcases hx with (hx | hx) | hx
  · exact absurd hx (Γ.disjoint_V hc hxc)
  · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hx
    have := arcComp_eq_of_mem he.1 hc hxe hxc
    rw [this] at he
    have := he.2
    omega
  · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.1 hx
    rcases Γ.closure_subset he.1 (discBd_subset _ hxe) with h | h
    · rw [← arcComp_eq_of_mem he.1 hc h hxc]
      exact hxe
    · exact absurd h (Γ.disjoint_V hc hxc)
theorem exists_skDrawing [T2Space S] (Γ : Painting S) :
    ∃ D : Drawing S, D.U = Γ.skU ∧ D.V = Γ.V := by
  classical
  have hDc : ∀ c, ∃ D : Drawing S, c ∈ Γ.E → (tilde c).ncard = 3 →
      D.U = discBd (closure c) ∧ D.V = tilde c := by
    intro c
    by_cases h : c ∈ Γ.E ∧ (tilde c).ncard = 3
    · obtain ⟨hD, hbd, hfin⟩ := Γ.isDisc_of_three h.1 h.2
      have hne : (tilde c).Nonempty := by
        rw [← ncard_pos hfin, h.2]
        norm_num
      obtain ⟨D, h₁, h₂⟩ := GM11.exists_drawing_on_oArc hD.isOArc_discBd hfin hne hbd
      exact ⟨D, fun _ _ ↦ ⟨h₁, h₂⟩⟩
    · exact ⟨GM11.pointsDrawing (finite_empty (α := S)), fun h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ h⟩
  choose Dc hDc using hDc
  set Z2 : Set (Set S) := {e ∈ Γ.E | (tilde e).ncard = 2} with hZ2
  set Z3 : Set (Set S) := {e ∈ Γ.E | (tilde e).ncard = 3} with hZ3
  have hfin2 : Z2.Finite := Γ.finite_edges.subset fun _ h ↦ h.1
  have hfin3 : Z3.Finite := Γ.finite_edges.subset fun _ h ↦ h.1
  have hclosed : IsClosed Γ.skU := by
    have hset : Γ.skU = Γ.V ∪ (⋃ e ∈ Z2, closure e) ∪
        (⋃ e ∈ Z3, discBd (closure e)) := by
      apply Subset.antisymm
      · refine union_subset_union_left _ (union_subset_union_right _ ?_)
        exact iUnion₂_mono fun e _ ↦ subset_closure
      · refine union_subset (union_subset (fun x hx ↦ Or.inl (Or.inl hx)) ?_) fun x hx ↦ Or.inr hx
        refine iUnion₂_subset fun e he ↦ fun x hx ↦ ?_
        rcases Γ.closure_subset he.1 hx with h | h
        · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨e, he, h⟩))
        · exact Or.inl (Or.inl h)
    rw [hset]
    refine ((Γ.finite_V.isClosed).union ?_).union ?_
    · exact hfin2.isClosed_biUnion fun _ _ ↦ isClosed_closure
    · refine hfin3.isClosed_biUnion fun e he ↦ ?_
      exact (IsOArc.isCompact (Γ.isDisc_of_three he.1 he.2).1.isOArc_discBd).isClosed
  have hAsub : Γ.skU \ Γ.V ⊆ Γ.U \ Γ.V := sdiff_subset_sdiff_left Γ.skU_subset
  have hcomp : ∀ C ∈ arcComponentsIn (Γ.skU \ Γ.V), C ∈ Z2 ∨ ∃ c ∈ Z3, C ∈ (Dc c).E := by
    intro C hC
    obtain ⟨c, hc, hCc⟩ := exists_arcComp_superset hC.2.2.1 (hC.2.1.trans hAsub)
    rcases Γ.size_cases hc with h2 | h3
    · left
      have hsub : c ⊆ Γ.skU \ Γ.V := fun x hx ↦
        ⟨Or.inl (Or.inr (mem_iUnion₂.2 ⟨c, ⟨hc, h2⟩, hx⟩)), Γ.disjoint_V hc hx⟩
      rw [← hC.2.2.2 c hsub hc.2.2.1 hCc]
      exact ⟨hc, h2⟩
    · right
      refine ⟨c, ⟨hc, h3⟩, ?_⟩
      obtain ⟨hU, hV⟩ := hDc c hc h3
      change C ∈ arcComponentsIn ((Dc c).U \ (Dc c).V)
      rw [hU, hV]
      refine ⟨hC.1, fun x hx ↦ ?_, hC.2.2.1, fun D hD hpc hCD ↦ ?_⟩
      · exact ⟨Γ.mem_discBd_of_skU hc h3 (hCc hx) (hC.2.1 hx).1, fun h ↦ h.2 (hCc hx)⟩
      · refine hC.2.2.2 D (fun x hx ↦ ⟨Or.inr (mem_iUnion₂.2 ⟨c, ⟨hc, h3⟩, (hD hx).1⟩), fun hV ↦ ?_⟩)
          hpc hCD
        have hxc := discBd_subset _ (hD hx).1
        rw [← Γ.closure_inter_V hc] at hD
        exact (hD hx).2 ⟨hxc, hV⟩
  refine ⟨{ U := Γ.skU, V := Γ.V, V_subset_U := fun x hx ↦ Or.inl (Or.inl hx), isClosed_U := hclosed,
            finite_V := Γ.finite_V, finite_edges := ?_, edge_cond := ?_ }, rfl, rfl⟩
  · refine (hfin2.union (hfin3.biUnion fun c _ ↦ (Dc c).finite_edges)).subset fun C hC ↦ ?_
    rcases hcomp C hC with h | ⟨c, hc, h⟩
    · exact Or.inl h
    · exact Or.inr (mem_iUnion₂.2 ⟨c, hc, h⟩)
  · intro e he
    rcases hcomp e he with h | ⟨c, hc, h⟩
    · obtain ⟨f, hne, hset⟩ := Γ.exists_line h.1 h.2
      left
      refine ⟨_, _, hne, ?_, f, rfl, rfl⟩
      rw [Γ.closure_inter_V h.1, hset]
    · obtain ⟨hU, hV⟩ := hDc c hc.1 hc.2
      have hsub : closure e ⊆ closure c := by
        have h₁ : closure e ⊆ (Dc c).U :=
          closure_minimal (h.2.1.trans sdiff_subset) (Dc c).isClosed_U
        exact h₁.trans (hU ▸ discBd_subset _)
      have hset : closure e ∩ Γ.V = closure e ∩ (Dc c).V := by
        rw [hV, ← Γ.closure_inter_V hc.1]
        ext x
        exact ⟨fun hx ↦ ⟨hx.1, hsub hx.1, hx.2⟩, fun hx ↦ ⟨hx.1, hx.2.2⟩⟩
      rw [hset]
      exact (Dc c).edge_cond e h
end Painting
section Hat
variable {T : Type} [TopologicalSpace T]
theorem exists_drawing_image (D : Drawing S) {ι : S → T} (hι : IsClosedEmbedding ι) :
    ∃ D' : Drawing T, D'.U = ι '' D.U ∧ D'.V = ι '' D.V := by
  have hset : ι '' D.U \ ι '' D.V = ι '' (D.U \ D.V) := (image_sdiff hι.injective _ _).symm
  refine ⟨{ U := ι '' D.U, V := ι '' D.V, V_subset_U := image_mono D.V_subset_U,
            isClosed_U := hι.isClosedMap _ D.isClosed_U, finite_V := D.finite_V.image _,
            finite_edges := ?_, edge_cond := ?_ }, rfl, rfl⟩
  · rw [hset]
    refine (D.finite_edges.image fun c ↦ ι '' c).subset fun C hC ↦ ?_
    obtain ⟨c, hc, rfl⟩ := arcComponentsIn_image hι.isEmbedding hC
    exact mem_image_of_mem _ hc
  · intro C hC
    rw [hset] at hC
    obtain ⟨c, hc, rfl⟩ := arcComponentsIn_image hι.isEmbedding hC
    rw [hι.closure_image_eq, ← image_inter hι.injective]
    let e := hι.isEmbedding.homeomorphImage (closure c)
    rcases D.edge_cond c hc with ⟨u, v, huv, hset', f, hf0, hf1⟩ | ⟨u, hset', ⟨f⟩⟩
    · refine Or.inl ⟨ι u, ι v, hι.injective.ne huv, ?_, f.trans e, ?_, ?_⟩
      · rw [hset', image_pair]
      · change ι (f 0).1 = ι u
        rw [hf0]
      · change ι (f 1).1 = ι v
        rw [hf1]
    · exact Or.inr ⟨ι u, by rw [hset', image_singleton], ⟨f.trans e⟩⟩
theorem exists_addPoints [T1Space T] (G : Drawing T) {W : Set T} (hW : W.Finite)
    (hd : Disjoint W G.U) : ∃ G' : Drawing T, G'.U = G.U ∪ W ∧ G'.V = G.V ∪ W ∧ G'.E = G.E := by
  have hset : (G.U ∪ W) \ (G.V ∪ W) = G.U \ G.V := by
    ext x
    constructor
    · rintro ⟨hx | hx, hn⟩
      · exact ⟨hx, fun h ↦ hn (Or.inl h)⟩
      · exact absurd (Or.inr hx) hn
    · rintro ⟨hx, hn⟩
      exact ⟨Or.inl hx, fun h ↦ h.elim hn fun h' ↦ disjoint_left.1 hd h' hx⟩
  refine ⟨{ U := G.U ∪ W, V := G.V ∪ W, V_subset_U := union_subset_union_left _ G.V_subset_U,
            isClosed_U := G.isClosed_U.union hW.isClosed, finite_V := G.finite_V.union hW,
            finite_edges := by rw [hset]; exact G.finite_edges, edge_cond := ?_ }, rfl, rfl, ?_⟩
  · intro e he
    rw [hset] at he
    have hcl : closure e ⊆ G.U := closure_minimal (he.2.1.trans sdiff_subset) G.isClosed_U
    have heq : closure e ∩ (G.V ∪ W) = closure e ∩ G.V := by
      ext x
      constructor
      · rintro ⟨hx, h | h⟩
        · exact ⟨hx, h⟩
        · exact absurd (hcl hx) (disjoint_left.1 hd h)
      · exact fun h ↦ ⟨h.1, Or.inl h.2⟩
    rw [heq]
    exact G.edge_cond e he
  · change arcComponentsIn ((G.U ∪ W) \ (G.V ∪ W)) = arcComponentsIn (G.U \ G.V)
    rw [hset]
theorem exists_preRadial_points [T2Space T] [Nonempty T] {U V : Set T} (hVU : V ⊆ U) (hV : V.Finite)
    (hR : (componentsIn Uᶜ).Finite) : ∃ G : Drawing T, IsPreRadial U V G := by
  classical
  have hne : ∀ r ∈ componentsIn Uᶜ, r.Nonempty := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, mem_connectedComponentIn hy⟩
  have hout : ∀ r ∈ componentsIn Uᶜ, ∀ x ∈ r, x ∉ U := by
    rintro _ ⟨y, hy, rfl⟩ x hx
    exact connectedComponentIn_subset _ _ hx
  have hsame : ∀ r₁ ∈ componentsIn Uᶜ, ∀ r₂ ∈ componentsIn Uᶜ, ∀ x, x ∈ r₁ → x ∈ r₂ → r₁ = r₂ := by
    rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ x ha hb
    rw [connectedComponentIn_eq ha, connectedComponentIn_eq hb]
  choose! hub hhub using hne
  have hA : (V ∪ hub '' componentsIn Uᶜ).Finite := hV.union (hR.image _)
  have hE := GM11.pointsDrawing_E hA
  have hUV : (GM11.pointsDrawing hA).U = V ∪ hub '' componentsIn Uᶜ := rfl
  have hVV : (GM11.pointsDrawing hA).V = V ∪ hub '' componentsIn Uᶜ := rfl
  refine ⟨GM11.pointsDrawing hA, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hUV]
    ext x
    constructor
    · rintro ⟨hxU, hx | ⟨r, hr, rfl⟩⟩
      · exact hx
      · exact absurd hxU (hout r hr _ (hhub r hr))
    · exact fun hx ↦ ⟨hVU hx, Or.inl hx⟩
  · rw [hVV]
    exact subset_union_left
  · intro r hr
    refine ⟨hub r, ⟨hhub r hr, Or.inr ⟨r, hr, rfl⟩⟩, ?_⟩
    rintro w ⟨hwr, hw | ⟨r', hr', rfl⟩⟩
    · exact absurd (hVU hw) (hout r hr _ hwr)
    · rw [hsame r hr r' hr' _ hwr (hhub r' hr')]
  · rintro w ⟨hw | ⟨r, hr, rfl⟩, hn⟩
    · exact absurd hw hn
    · exact ⟨r, hr, hhub r hr⟩
  · intro e he
    rw [hE] at he
    exact absurd he (notMem_empty _)
  · intro e he
    rw [hE] at he
    exact absurd he (notMem_empty _)
theorem isOpenDisc_discInt (hman : ∀ x : T, IsManifoldPoint x) {D : Set T} (hD : IsClosedDisc D) :
    IsOpenDisc (discInt D) := by
  refine ⟨hD.isOpen_discInt hman, ?_⟩
  obtain ⟨φ⟩ := hD
  have hsub : ∀ x : OpenUnitDisc, x.1 ∈ ClosedUnitDisc := fun x ↦
    Metric.ball_subset_closedBall x.2
  let j : OpenUnitDisc → T := fun x ↦ (φ ⟨x.1, hsub x⟩).1
  have hj : IsEmbedding j := by
    refine IsEmbedding.subtypeVal.comp (φ.isEmbedding.comp ?_)
    exact IsEmbedding.inclusion (fun x hx ↦ Metric.ball_subset_closedBall hx)
  have hr : range j = discInt D := by
    have hbd := disc_boundary D φ
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨(φ _).2, fun hy ↦ ?_⟩
      rw [hbd] at hy
      obtain ⟨z, hz, hzy⟩ := hy
      have hz' : z = ⟨x.1, hsub x⟩ := φ.injective (Subtype.ext hzy)
      have h₁ : ‖z.1‖ = 1 := mem_sphere_zero_iff_norm.1 hz
      have h₂ : ‖x.1‖ < 1 := mem_ball_zero_iff.1 x.2
      rw [hz'] at h₁
      exact absurd h₁ h₂.ne
    · rintro ⟨hyD, hn⟩
      let z := φ.symm ⟨y, hyD⟩
      have hzφ : (φ z).1 = y := by simp [z]
      have h₁ : ‖z.1‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
      have h₂ : ‖z.1‖ ≠ 1 := fun h ↦ hn (by
        rw [hbd]
        exact ⟨z, mem_sphere_zero_iff_norm.2 h, hzφ⟩)
      exact ⟨⟨z.1, mem_ball_zero_iff.2 (lt_of_le_of_ne h₁ h₂)⟩, hzφ⟩
  exact ⟨hj.toHomeomorph.trans (Homeomorph.setCongr hr)⟩
theorem isClosedDisc_image {Δ : Set S} (hΔ : IsClosedDisc Δ) {ι : S → T} (hι : IsEmbedding ι) :
    IsClosedDisc (ι '' Δ) ∧ discBd (ι '' Δ) = ι '' discBd Δ := by
  obtain ⟨φ⟩ := hΔ
  let e := hι.homeomorphImage Δ
  refine ⟨⟨φ.trans e⟩, ?_⟩
  rw [disc_boundary (ι '' Δ) (φ.trans e), disc_boundary Δ φ, image_image]
  rfl
end Hat
section Main
variable {Shat : Type} [TopologicalSpace Shat]
theorem Painting.exists_hubDrawing (hS : IsSurface S) (cap : IsCappedSurface S Shat)
    (Γ : Painting S) (h2 : ∀ r ∈ Γ.hatRegions cap, IsOpenDisc r) :
    ∃ (D : Drawing Shat) (W : Set Shat), D.U = cap.emb '' Γ.skU ∧ D.V = cap.emb '' Γ.V ∧
      (GM11.PaintingOrDrawing.drawing D).IsTwoCell ∧ (Γ.hatRegions cap).Finite ∧
      ∀ G : Drawing Shat, IsPreRadial (Γ.hatU cap) (Γ.hatV cap) G → ∃ G' : Drawing Shat,
        (GM11.PaintingOrDrawing.drawing D).IsPreRadialDrawing G' ∧ G'.U = G.U ∪ W ∧
        G'.V = G.V ∪ W ∧ G'.E = G.E := by
  classical
  obtain ⟨hcomp, hT2, -⟩ := hS
  have hsurf := cap.isSurface
  have hclosedS : IsClosedSurface Shat := by
    refine ⟨hsurf.1, hsurf.2.1, fun x ↦ ?_⟩
    by_contra hx
    have : x ∈ bd Shat := hx
    rw [cap.bd_empty] at this
    exact this
  haveI : CompactSpace Shat := hsurf.1
  haveI : T2Space Shat := hsurf.2.1
  haveI : ConnectedSpace Shat := cap.connected
  have hman : ∀ x : Shat, IsManifoldPoint x := hsurf.2.2
  set ι := cap.emb with hιdef
  have hιc : IsClosedEmbedding ι :=
    IsClosedEmbedding.of_continuous_injective_isClosedMap cap.isEmbedding.continuous
      cap.isEmbedding.injective cap.isEmbedding.continuous.isClosedMap
  obtain ⟨D₀, hD₀U, hD₀V⟩ := Γ.exists_skDrawing
  obtain ⟨D, hDU, hDV⟩ := exists_drawing_image D₀ hιc
  rw [hD₀U] at hDU
  rw [hD₀V] at hDV
  have hDV' : D.V = Γ.hatV cap := hDV
  have hUc : IsClosed (Γ.hatU cap) := hιc.isClosedMap _ Γ.isClosed_U
  set Z3 : Set (Set S) := {c ∈ Γ.E | (tilde c).ncard = 3} with hZ3
  have hZfin : Z3.Finite := Γ.finite_edges.subset fun _ h ↦ h.1
  let B : Set S → Set Shat := fun c ↦ discInt (ι '' closure c)
  have hdisc : ∀ c ∈ Z3, IsClosedDisc (ι '' closure c) ∧
      discBd (ι '' closure c) = ι '' discBd (closure c) := fun c hc ↦
    isClosedDisc_image (Γ.isDisc_of_three hc.1 hc.2).1 cap.isEmbedding
  have hBmem : ∀ c ∈ Z3, ∀ w ∈ B c, ∃ y ∈ c, ι y = w ∧ y ∉ discBd (closure c) := by
    rintro c hc w ⟨⟨y, hy, rfl⟩, hn⟩
    rw [(hdisc c hc).2] at hn
    have hnb : y ∉ discBd (closure c) := fun h ↦ hn (mem_image_of_mem _ h)
    refine ⟨y, ?_, rfl, hnb⟩
    by_contra hyc
    exact hnb ((Γ.isDisc_of_three hc.1 hc.2).2.1 ⟨hy, hyc⟩)
  have hBopen : ∀ c ∈ Z3, IsOpenDisc (B c) := fun c hc ↦ isOpenDisc_discInt hman (hdisc c hc).1
  have hBconn : ∀ c ∈ Z3, IsPreconnected (B c) := fun c hc ↦
    (hdisc c hc).1.isPreconnected_discInt
  have hBne : ∀ c ∈ Z3, (B c).Nonempty := fun c hc ↦ (hdisc c hc).1.nonempty_discInt
  have hBU : ∀ c ∈ Z3, Disjoint (B c) (Γ.hatU cap)ᶜ := fun c hc ↦ by
    refine disjoint_left.2 fun w hw hn ↦ ?_
    obtain ⟨y, hy, rfl, -⟩ := hBmem c hc w hw
    exact hn (mem_image_of_mem _ (hc.1.2.1 hy).1)
  have hBV : ∀ c ∈ Z3, ∀ w ∈ B c, w ∉ Γ.hatV cap := fun c hc w hw ⟨v, hv, hvw⟩ ↦ by
    obtain ⟨y, hy, rfl, -⟩ := hBmem c hc w hw
    exact Γ.disjoint_V hc.1 hy (hιc.injective hvw ▸ hv)
  have hBdisj : ∀ c ∈ Z3, ∀ c' ∈ Z3, c ≠ c' → Disjoint (B c) (B c') := fun c hc c' hc' hne ↦ by
    refine disjoint_left.2 fun w hw hw' ↦ ?_
    obtain ⟨y, hy, rfl, -⟩ := hBmem c hc w hw
    obtain ⟨y', hy', hyy, -⟩ := hBmem c' hc' _ hw'
    exact hne (arcComp_eq_of_mem hc.1 hc'.1 hy (hιc.injective hyy ▸ hy'))
  have hcompl : D.Uᶜ = (Γ.hatU cap)ᶜ ∪ ⋃ c ∈ Z3, B c := by
    rw [hDU]
    ext w
    constructor
    · intro hw
      by_cases hwU : w ∈ Γ.hatU cap
      · obtain ⟨y, hy, rfl⟩ := hwU
        have hyS : y ∉ Γ.skU := fun h ↦ hw (mem_image_of_mem _ h)
        have hyV : y ∉ Γ.V := fun h ↦ hyS (Or.inl (Or.inl h))
        obtain ⟨c, hc, hyc⟩ := exists_arcComp_superset (F := Γ.U \ Γ.V)
          (isPathConnected_singleton y) (singleton_subset_iff.2 ⟨hy, hyV⟩)
        have hyc' : y ∈ c := hyc rfl
        rcases Γ.size_cases hc with h | h
        · exact absurd (Or.inl (Or.inr (mem_iUnion₂.2 ⟨c, ⟨hc, h⟩, hyc'⟩))) hyS
        · refine Or.inr (mem_iUnion₂.2 ⟨c, ⟨hc, h⟩, mem_image_of_mem _ (subset_closure hyc'), ?_⟩)
          rw [(hdisc c ⟨hc, h⟩).2]
          rintro ⟨z, hz, hzy⟩
          exact hyS (Or.inr (mem_iUnion₂.2 ⟨c, ⟨hc, h⟩, hιc.injective hzy ▸ hz⟩))
      · exact Or.inl hwU
    · rintro (hw | hw) ⟨y, hy, rfl⟩
      · exact hw (mem_image_of_mem _ (Γ.skU_subset hy))
      · obtain ⟨c, hc, hyB⟩ := mem_iUnion₂.1 hw
        obtain ⟨z, hz, hzy, hn⟩ := hBmem c hc _ hyB
        obtain rfl := hιc.injective hzy
        exact hn (Γ.mem_discBd_of_skU hc.1 hc.2 hz hy)
  have hAopen : IsOpen (Γ.hatU cap)ᶜ := hUc.isOpen_compl
  have hBs : IsOpen (⋃ c ∈ Z3, B c) := isOpen_biUnion fun c hc ↦ (hBopen c hc).1
  have hABd : Disjoint (Γ.hatU cap)ᶜ (⋃ c ∈ Z3, B c) := by
    refine disjoint_left.2 fun w hw hb ↦ ?_
    obtain ⟨c, hc, hwc⟩ := mem_iUnion₂.1 hb
    exact disjoint_left.1 (hBU c hc) hwc hw
  have hRhat : Γ.hatRegions cap ⊆ componentsIn (univ \ D.U) := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨x, ?_, ?_⟩
    · rw [← compl_eq_univ_sdiff, hcompl]
      exact Or.inl hx
    · rw [← compl_eq_univ_sdiff, hcompl, connectedComponentIn_union_left hAopen hBs hABd hx]
  have hRB : ∀ c ∈ Z3, B c ∈ componentsIn (univ \ D.U) := by
    intro c hc
    obtain ⟨x, hx⟩ := hBne c hc
    refine ⟨x, ?_, ?_⟩
    · rw [← compl_eq_univ_sdiff, hcompl]
      exact Or.inr (mem_iUnion₂.2 ⟨c, hc, hx⟩)
    · have hsplit : D.Uᶜ = B c ∪ ((Γ.hatU cap)ᶜ ∪ ⋃ c' ∈ Z3 \ {c}, B c') := by
        rw [hcompl]
        ext w
        simp only [mem_union, mem_iUnion₂, mem_sdiff, mem_singleton_iff]
        constructor
        · rintro (h | ⟨c', hc', hw⟩)
          · exact Or.inr (Or.inl h)
          · by_cases he : c' = c
            · exact Or.inl (he ▸ hw)
            · exact Or.inr (Or.inr ⟨c', ⟨hc', he⟩, hw⟩)
        · rintro (h | h | ⟨c', ⟨hc', -⟩, hw⟩)
          · exact Or.inr ⟨c, hc, h⟩
          · exact Or.inl h
          · exact Or.inr ⟨c', hc', hw⟩
      have hopen : IsOpen ((Γ.hatU cap)ᶜ ∪ ⋃ c' ∈ Z3 \ {c}, B c') :=
        hAopen.union (isOpen_biUnion fun c' hc' ↦ (hBopen c' hc'.1).1)
      have hd : Disjoint (B c) ((Γ.hatU cap)ᶜ ∪ ⋃ c' ∈ Z3 \ {c}, B c') := by
        refine disjoint_union_right.2 ⟨hBU c hc, disjoint_iUnion₂_right.2 fun c' hc' ↦ ?_⟩
        exact hBdisj c hc c' hc'.1 (Ne.symm hc'.2)
      rw [← compl_eq_univ_sdiff, hsplit,
        connectedComponentIn_union_left (hBopen c hc).1 hopen hd hx,
        (hBconn c hc).connectedComponentIn hx]
  have hRcases : ∀ r ∈ componentsIn (univ \ D.U), r ∈ Γ.hatRegions cap ∨ ∃ c ∈ Z3, r = B c := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← compl_eq_univ_sdiff, hcompl] at hx ⊢
    rcases hx with hx | hx
    · left
      rw [connectedComponentIn_union_left hAopen hBs hABd hx]
      exact ⟨x, hx, rfl⟩
    · right
      obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 hx
      refine ⟨c, hc, ?_⟩
      have := hRB c hc
      obtain ⟨y, hy, hyc⟩ := this
      rw [← compl_eq_univ_sdiff, hcompl] at hy hyc
      have hxy : x ∈ connectedComponentIn ((Γ.hatU cap)ᶜ ∪ ⋃ c ∈ Z3, B c) y := by
        rw [hyc]
        exact hxc
      rw [← connectedComponentIn_eq hxy, hyc]
  have hD2 : (GM11.PaintingOrDrawing.drawing D).IsTwoCell := by
    refine ⟨inferInstance, fun r hr ↦ ?_⟩
    rcases hRcases r hr with h | ⟨c, hc, rfl⟩
    · exact h2 r h
    · exact hBopen c hc
  have hRfin : (Γ.hatRegions cap).Finite :=
    (GM11.finite_R hclosedS D).subset hRhat
  have hVU : Γ.hatV cap ⊆ Γ.hatU cap := image_mono Γ.V_subset
  have hVfin : (Γ.hatV cap).Finite := Γ.finite_V.image _
  obtain ⟨hub, hhub⟩ : ∃ hub : Set S → Shat, ∀ c ∈ Z3, hub c ∈ B c := by
    choose! f hf using hBne
    exact ⟨f, hf⟩
  refine ⟨D, hub '' Z3, hDU, hDV, hD2, hRfin, fun G hG ↦ ?_⟩
  ·
    obtain ⟨h1, h2', h3, h4, h5, h6⟩ := hG
    have hBG : ∀ c ∈ Z3, ∀ w ∈ B c, w ∉ G.U := fun c hc w hw hwG ↦ by
      have hwU : w ∈ Γ.hatU cap := by
        by_contra hn
        exact disjoint_left.1 (hBU c hc) hw hn
      exact hBV c hc w hw (h1 ▸ ⟨hwU, hwG⟩)
    have hWfin : (hub '' Z3).Finite := hZfin.image _
    have hWd : Disjoint (hub '' Z3) G.U := by
      refine disjoint_left.2 ?_
      rintro _ ⟨c, hc, rfl⟩
      exact hBG c hc _ (hhub c hc)
    obtain ⟨G', hU', hV', hE'⟩ := exists_addPoints G hWfin hWd
    have hcl : ∀ e ∈ G.E, closure e ⊆ G.U := fun e he ↦
      closure_minimal (he.2.1.trans sdiff_subset) G.isClosed_U
    have hcle : ∀ e ∈ G.E, closure e ∩ G'.V = closure e ∩ G.V := fun e he ↦ by
      rw [hV']
      ext x
      constructor
      · rintro ⟨hx, h | h⟩
        · exact ⟨hx, h⟩
        · exact absurd (hcl e he hx) (disjoint_left.1 hWd h)
      · exact fun h ↦ ⟨h.1, Or.inl h.2⟩
    have hout : ∀ r ∈ Γ.hatRegions cap, ∀ x ∈ r, x ∉ Γ.hatU cap := by
      rintro _ ⟨y, hy, rfl⟩ x hx
      exact connectedComponentIn_subset _ _ hx
    have hpre : (GM11.PaintingOrDrawing.drawing D).IsPreRadialDrawing G' := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · change D.U ∩ G'.U = D.V
        rw [hDU, hDV, hU']
        ext x
        constructor
        · rintro ⟨⟨y, hy, rfl⟩, h | ⟨c, hc, hcy⟩⟩
          · rw [← Painting.hatV, ← h1]
            exact ⟨mem_image_of_mem _ (Γ.skU_subset hy), h⟩
          · have hin : hub c ∈ D.Uᶜ := by
              rw [hcompl]
              exact Or.inr (mem_iUnion₂.2 ⟨c, hc, hhub c hc⟩)
            exact absurd (show hub c ∈ D.U by
              rw [hDU, hcy]
              exact mem_image_of_mem _ hy) hin
        · rintro ⟨v, hv, rfl⟩
          exact ⟨mem_image_of_mem _ (Or.inl (Or.inl hv)), Or.inl (G.V_subset_U (h2' ⟨v, hv, rfl⟩))⟩
      · change D.V ⊆ G'.V
        rw [hDV, hV']
        exact h2'.trans subset_union_left
      · intro r hr
        change r ∈ componentsIn (univ \ D.U) at hr
        rcases hRcases r hr with h | ⟨c, hc, rfl⟩
        · obtain ⟨w, ⟨hwr, hwV⟩, huniq⟩ := h3 r h
          refine ⟨w, ⟨hwr, hV' ▸ Or.inl hwV⟩, ?_⟩
          rintro w' ⟨hw'r, hw'⟩
          rw [hV'] at hw'
          rcases hw' with hw' | ⟨c, hc, rfl⟩
          · exact huniq w' ⟨hw'r, hw'⟩
          · exact absurd (hout r h _ hw'r) (fun hn ↦ hn (by
              by_contra hn'
              exact disjoint_left.1 (hBU c hc) (hhub c hc) hn'))
        · refine ⟨hub c, ⟨hhub c hc, hV' ▸ Or.inr ⟨c, hc, rfl⟩⟩, ?_⟩
          rintro w' ⟨hw'r, hw'⟩
          rw [hV'] at hw'
          rcases hw' with hw' | ⟨c', hc', rfl⟩
          · exact absurd (G.V_subset_U hw') (hBG c hc _ hw'r)
          · by_cases he : c = c'
            · rw [he]
            · exact absurd (hhub c' hc') (disjoint_left.1 (hBdisj c hc c' hc' he) hw'r)
      · rintro w ⟨hw, hn⟩
        change w ∈ G'.V at hw
        change w ∉ D.V at hn
        rw [hV'] at hw
        rcases hw with hw | ⟨c, hc, rfl⟩
        · obtain ⟨r, hr, hwr⟩ := h4 w ⟨hw, fun h ↦ hn (by rw [hDV']; exact h)⟩
          exact ⟨r, hRhat hr, hwr⟩
        · exact ⟨B c, hRB c hc, hhub c hc⟩
      · intro e he
        rw [hE'] at he
        obtain ⟨v, hv, w, ⟨hw, hwn⟩, hset⟩ := h5 e he
        refine ⟨v, (by change v ∈ D.V; rw [hDV']; exact hv), w, ⟨hV' ▸ Or.inl hw, fun h ↦ hwn (by
          rw [← hDV']; exact h)⟩, ?_⟩
        rw [hcle e he, hset]
      · intro e he f hf hne v hv r hr w hw h₁ h₂
        rw [hE'] at he hf
        rw [hcle e he] at h₁
        rw [hcle f hf] at h₂
        have hwG : w ∈ G.V := by
          have : w ∈ closure e ∩ G.V := by
            rw [h₁]
            exact Or.inr rfl
          exact this.2
        change r ∈ componentsIn (univ \ D.U) at hr
        change v ∈ D.V at hv
        rcases hRcases r hr with h | ⟨c, hc, rfl⟩
        · exact h6 e he f hf hne v (hDV' ▸ hv) r h w ⟨hw.1, hwG⟩ h₁ h₂
        · exact absurd (G.V_subset_U hwG) (hBG c hc _ hw.1)
    exact ⟨G', hpre, hU', hV', hE'⟩
theorem Painting.exists_radialDrawing (hS : IsSurface S) (cap : IsCappedSurface S Shat)
    (Γ : Painting S) (h2 : ∀ r ∈ Γ.hatRegions cap, IsOpenDisc r) :
    Nonempty (RadialDrawing cap Γ) := by
  classical
  have hsurf := cap.isSurface
  have hclosedS : IsClosedSurface Shat := by
    refine ⟨hsurf.1, hsurf.2.1, fun x ↦ ?_⟩
    by_contra hx
    have : x ∈ bd Shat := hx
    rw [cap.bd_empty] at this
    exact this
  haveI : CompactSpace Shat := hsurf.1
  haveI : T2Space Shat := hsurf.2.1
  haveI : ConnectedSpace Shat := cap.connected
  obtain ⟨D, W, -, -, hD2, hRfin, hG'⟩ := Γ.exists_hubDrawing hS cap h2
  have hVU : Γ.hatV cap ⊆ Γ.hatU cap := image_mono Γ.V_subset
  have hVfin : (Γ.hatV cap).Finite := Γ.finite_V.image _
  have hbound : ∀ G : Drawing Shat, IsPreRadial (Γ.hatU cap) (Γ.hatV cap) G →
      G.E.ncard ≤ D.V.ncard + 2 * D.E.ncard := by
    intro G hG
    obtain ⟨G', hpre, -, -, hE'⟩ := hG' G hG
    have := GM11.ncard_spokes_le (Γ := D) (Γ' := G') ⟨hD2, hpre⟩ hclosedS
    rwa [hE'] at this
  have hAne : {n | ∃ G : Drawing Shat, IsPreRadial (Γ.hatU cap) (Γ.hatV cap) G ∧ G.E.ncard = n}.Nonempty := by
    obtain ⟨G, hG⟩ := exists_preRadial_points hVU hVfin hRfin
    exact ⟨_, G, hG, rfl⟩
  have hbdd : BddAbove {n | ∃ G : Drawing Shat, IsPreRadial (Γ.hatU cap) (Γ.hatV cap) G ∧ G.E.ncard = n} :=
    ⟨_, by rintro _ ⟨G, h, rfl⟩; exact hbound G h⟩
  obtain ⟨G, hpre, hc⟩ := Nat.sSup_mem hAne hbdd
  refine ⟨⟨G, hpre, fun G' hG' hsub ↦ ⟨fun w hw ↦ ?_, ?_⟩⟩⟩
  · by_cases hwV : w ∈ Γ.hatV cap
    · exact hpre.2.1 hwV
    obtain ⟨r, hr, hwr⟩ := hG'.2.2.2.1 w ⟨hw, hwV⟩
    obtain ⟨w', ⟨hw'r, hw'⟩, -⟩ := hpre.2.2.1 r hr
    rw [(hG'.2.2.1 r hr).unique ⟨hwr, hw⟩ ⟨hw'r, hsub.1 hw'⟩]
    exact hw'
  · have hle : G'.E.ncard ≤ G.E.ncard := by
      rw [hc]
      exact le_csSup hbdd ⟨G', hG', rfl⟩
    exact (eq_of_subset_of_ncard_le hsub.2 hle G'.finite_edges).ge
theorem exists_disc_around {y : S} (hy : IsInteriorPoint y) :
    ∃ E : Set S, IsClosedDisc E ∧ y ∈ discInt E := by
  obtain ⟨U, h, g, c, -, hg0⟩ := hy.exists_ballChart isOpen_univ (mem_univ _) (R := 2) two_pos
  obtain ⟨hZ, hbd⟩ := isClosedDisc_closedBall
  have hsub : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball 0 2 :=
    Metric.closedBall_subset_ball (by norm_num)
  obtain ⟨hE, hEb⟩ := c.image_disc hZ hsub
  refine ⟨_, hE, ⟨0, by simp, hg0⟩, fun hy' ↦ ?_⟩
  rw [hEb, hbd] at hy'
  obtain ⟨z, hz, hzy⟩ := hy'
  have hz' : ‖z‖ = 1 := by simpa using hz
  have h₁ : z = 0 := by
    have ha := c.hg (show z ∈ Metric.ball (0 : ℂ) 2 from hsub (Metric.sphere_subset_closedBall hz))
    have hb := c.hg (show (0 : ℂ) ∈ Metric.ball (0 : ℂ) 2 by simp)
    rw [← ha, hzy, ← hg0, hb]
  rw [h₁] at hz'
  simp at hz'
theorem IsCappedSurface.cuffDisc_eq_discInt (hS : IsSurface S) (cap : IsCappedSurface S Shat)
    {Θ : Set S} (hΘ : Θ ∈ cuffs S) : cap.cuffDisc Θ = discInt (closure (cap.cuffDisc Θ)) := by
  have hsurf := cap.isSurface
  haveI : T2Space Shat := hsurf.2.1
  have hcomp : ∀ Θ' ∈ cuffs S, cap.cuffDisc Θ' ⊆ (range cap.emb)ᶜ := fun Θ' hΘ' x hx ↦ by
    rw [cap.compl_eq]
    exact mem_iUnion₂.2 ⟨Θ', hΘ', hx⟩
  apply Subset.antisymm
  · intro x hx
    refine ⟨subset_closure hx, fun hb ↦ ?_⟩
    rw [cap.cuffDisc_bd Θ hΘ] at hb
    obtain ⟨y, -, rfl⟩ := hb
    exact hcomp Θ hΘ hx (mem_range_self y)
  · rintro x ⟨hxD, hxb⟩
    by_contra hxc
    by_cases hxr : x ∈ range cap.emb
    · obtain ⟨y, rfl⟩ := hxr
      rw [cap.cuffDisc_bd Θ hΘ] at hxb
      have hyΘ : y ∉ Θ := fun h ↦ hxb (mem_image_of_mem _ h)
      by_cases hy : y ∈ bd S
      · have hΘ' : connectedComponentIn (bd S) y ∈ cuffs S := ⟨y, hy, rfl⟩
        have hne : connectedComponentIn (bd S) y ≠ Θ := fun h ↦
          hyΘ (h ▸ mem_connectedComponentIn hy)
        have hin : cap.emb y ∈ closure (cap.cuffDisc (connectedComponentIn (bd S) y)) := by
          apply discBd_subset
          rw [cap.cuffDisc_bd _ hΘ']
          exact mem_image_of_mem _ (mem_connectedComponentIn hy)
        exact disjoint_left.1 (cap.cuffDisc_disjoint _ hΘ' _ hΘ hne) hin hxD
      · have hyI : IsInteriorPoint y := by
          by_contra hn
          exact hy hn
        obtain ⟨E, hE, hyE⟩ := exists_disc_around hyI
        obtain ⟨hE', hEb⟩ := isClosedDisc_image hE cap.isEmbedding
        have hopen : IsOpen (discInt (cap.emb '' E)) := hE'.isOpen_discInt hsurf.2.2
        have hmem : cap.emb y ∈ discInt (cap.emb '' E) := by
          refine ⟨mem_image_of_mem _ hyE.1, fun h ↦ ?_⟩
          rw [hEb] at h
          obtain ⟨z, hz, hzy⟩ := h
          exact hyE.2 (cap.isEmbedding.injective hzy ▸ hz)
        obtain ⟨w, hw₁, hw₂⟩ := mem_closure_iff.1 hxD _ hopen hmem
        obtain ⟨z, -, rfl⟩ := discInt_subset _ hw₁
        exact hcomp Θ hΘ hw₂ (mem_range_self z)
    · have hmem : x ∈ ⋃ Θ' ∈ cuffs S, cap.cuffDisc Θ' := by
        rw [← cap.compl_eq]
        exact hxr
      obtain ⟨Θ', hΘ', hx'⟩ := mem_iUnion₂.1 hmem
      by_cases he : Θ' = Θ
      · exact hxc (he ▸ hx')
      · exact disjoint_left.1 (cap.cuffDisc_disjoint _ hΘ' _ hΘ he) (subset_closure hx') hxD
theorem IsCappedSurface.closure_cuffDisc (hS : IsSurface S) (cap : IsCappedSurface S Shat)
    {Θ : Set S} (hΘ : Θ ∈ cuffs S) :
    closure (cap.cuffDisc Θ) = cap.cuffDisc Θ ∪ cap.emb '' Θ := by
  rw [← cap.cuffDisc_bd Θ hΘ]
  ext x
  constructor
  · intro hx
    by_cases hb : x ∈ discBd (closure (cap.cuffDisc Θ))
    · exact Or.inr hb
    · left
      rw [cap.cuffDisc_eq_discInt hS hΘ]
      exact ⟨hx, hb⟩
  · rintro (hx | hx)
    · exact subset_closure hx
    · exact discBd_subset _ hx
theorem Painting.IsInternallyThreeConnected.hatRegions_isOpenDisc {Γ : Painting S}
    (h3 : Γ.IsInternallyThreeConnected) (hS : IsSurface S) (cap : IsCappedSurface S Shat) :
    ∀ r ∈ Γ.hatRegions cap, IsOpenDisc r := by
  classical
  have hS' := hS
  obtain ⟨hcomp, hT2, hmanS⟩ := hS
  have hsurf := cap.isSurface
  have hclosedS : IsClosedSurface Shat := by
    refine ⟨hsurf.1, hsurf.2.1, fun x ↦ ?_⟩
    by_contra hx
    have : x ∈ bd Shat := hx
    rw [cap.bd_empty] at this
    exact this
  haveI : CompactSpace Shat := hsurf.1
  haveI : T2Space Shat := hsurf.2.1
  haveI : ConnectedSpace Shat := cap.connected
  haveI : LocallyConnectedSpace Shat := GM11.IsClosedSurface.locallyConnectedSpace hclosedS
  have hman : ∀ x : Shat, IsManifoldPoint x := hsurf.2.2
  set ι := cap.emb with hιdef
  have hιc : IsClosedEmbedding ι :=
    IsClosedEmbedding.of_continuous_injective_isClosedMap cap.isEmbedding.continuous
      cap.isEmbedding.injective cap.isEmbedding.continuous.isClosedMap
  have hUc : IsClosed (Γ.hatU cap) := hιc.isClosedMap _ Γ.isClosed_U
  obtain ⟨-, hcfin, -⟩ := cuff_statement S hS'
  have hcapopen : ∀ Θ ∈ cuffs S, IsOpen (cap.cuffDisc Θ) := fun Θ hΘ ↦ by
    rw [cap.cuffDisc_eq_discInt hS' hΘ]
    exact (cap.cuffDisc_closedDisc Θ hΘ).isOpen_discInt hman
  have hcaprange : ∀ Θ ∈ cuffs S, ∀ x ∈ cap.cuffDisc Θ, x ∉ range ι := fun Θ hΘ x hx hr ↦ by
    have : x ∈ (range cap.emb)ᶜ := by
      rw [cap.compl_eq]
      exact mem_iUnion₂.2 ⟨Θ, hΘ, hx⟩
    exact this hr
  have hbdsub : ∀ y ∈ bd S, ι y ∈ ⋃ Θ ∈ cuffs S, closure (cap.cuffDisc Θ) := fun y hy ↦ by
    have hΘ : connectedComponentIn (bd S) y ∈ cuffs S := ⟨y, hy, rfl⟩
    refine mem_iUnion₂.2 ⟨_, hΘ, ?_⟩
    rw [cap.closure_cuffDisc hS' hΘ]
    exact Or.inr (mem_image_of_mem _ (mem_connectedComponentIn hy))
  let Y₀ : Set Shat := (⋃ Θ ∈ cuffs S, closure (cap.cuffDisc Θ))ᶜ
  have hY₀ : IsOpen Y₀ := (hcfin.isClosed_biUnion fun _ _ ↦ isClosed_closure).isOpen_compl
  have hY₀sub : ∀ w ∈ Y₀, w ∈ range ι := fun w hw ↦ by
    by_contra hn
    have hmem : w ∈ ⋃ Θ ∈ cuffs S, cap.cuffDisc Θ := by
      rw [← cap.compl_eq]
      exact hn
    obtain ⟨Θ, hΘ, hwΘ⟩ := mem_iUnion₂.1 hmem
    exact hw (mem_iUnion₂.2 ⟨Θ, hΘ, subset_closure hwΘ⟩)
  have hbdU : ∀ y ∈ bd S, ι y ∈ Γ.hatU cap := fun y hy ↦ mem_image_of_mem _ (Γ.bd_subset hy)
  rintro _ ⟨x, hx, rfl⟩
  set r := connectedComponentIn (Γ.hatU cap)ᶜ x with hr
  have hrpre : IsPreconnected r := isPreconnected_connectedComponentIn
  have hrU : r ⊆ (Γ.hatU cap)ᶜ := connectedComponentIn_subset _ _
  have hrx : x ∈ r := mem_connectedComponentIn hx
  by_cases hxcap : ∃ Θ ∈ cuffs S, x ∈ cap.cuffDisc Θ
  · obtain ⟨Θ, hΘ, hxΘ⟩ := hxcap
    have hcapU : cap.cuffDisc Θ ⊆ (Γ.hatU cap)ᶜ := fun w hw ⟨y, _, hy⟩ ↦
      hcaprange Θ hΘ w hw ⟨y, hy⟩
    have hconn : IsPreconnected (cap.cuffDisc Θ) := by
      rw [cap.cuffDisc_eq_discInt hS' hΘ]
      exact (cap.cuffDisc_closedDisc Θ hΘ).isPreconnected_discInt
    have h₁ : cap.cuffDisc Θ ⊆ r := hconn.subset_connectedComponentIn hxΘ hcapU
    have h₂ : r ⊆ cap.cuffDisc Θ := by
      refine hrpre.subset_left_of_subset_union (hcapopen Θ hΘ)
        (isClosed_closure (s := cap.cuffDisc Θ)).isOpen_compl ?_ (fun w hw ↦ ?_) ⟨x, hrx, hxΘ⟩
      · exact disjoint_left.2 fun w hw hn ↦ hn (subset_closure hw)
      · by_cases hwc : w ∈ cap.cuffDisc Θ
        · exact Or.inl hwc
        · refine Or.inr fun hcl ↦ ?_
          rw [cap.closure_cuffDisc hS' hΘ] at hcl
          rcases hcl with h | ⟨y, hy, rfl⟩
          · exact hwc h
          · have hyb : y ∈ bd S := by
              obtain ⟨z, hz, rfl⟩ := hΘ
              exact connectedComponentIn_subset _ _ hy
            exact hrU hw (hbdU y hyb)
    rw [Subset.antisymm h₂ h₁, cap.cuffDisc_eq_discInt hS' hΘ]
    exact isOpenDisc_discInt hman (cap.cuffDisc_closedDisc Θ hΘ)
  · have hxr : ∃ y, ι y = x := by
      by_contra hn
      have hmem : x ∈ ⋃ Θ ∈ cuffs S, cap.cuffDisc Θ := by
        rw [← cap.compl_eq]
        exact hn
      obtain ⟨Θ, hΘ, hxΘ⟩ := mem_iUnion₂.1 hmem
      exact hxcap ⟨Θ, hΘ, hxΘ⟩
    have hxY : x ∈ Y₀ := by
      intro hmem
      obtain ⟨Θ, hΘ, hcl⟩ := mem_iUnion₂.1 hmem
      rw [cap.closure_cuffDisc hS' hΘ] at hcl
      rcases hcl with h | ⟨y, hy, rfl⟩
      · exact hxcap ⟨Θ, hΘ, h⟩
      · have hyb : y ∈ bd S := by
          obtain ⟨z, hz, rfl⟩ := hΘ
          exact connectedComponentIn_subset _ _ hy
        exact hx (hbdU y hyb)
    have hrY : r ⊆ Y₀ := by
      refine hrpre.subset_left_of_subset_union hY₀
        (isOpen_biUnion fun Θ hΘ ↦ hcapopen Θ hΘ) ?_ (fun w hw ↦ ?_) ⟨x, hrx, hxY⟩
      · refine disjoint_left.2 fun w hw hn ↦ ?_
        obtain ⟨Θ, hΘ, hwΘ⟩ := mem_iUnion₂.1 hn
        exact hw (mem_iUnion₂.2 ⟨Θ, hΘ, subset_closure hwΘ⟩)
      · by_cases hwc : w ∈ ⋃ Θ ∈ cuffs S, cap.cuffDisc Θ
        · exact Or.inr hwc
        · left
          intro hmem
          obtain ⟨Θ, hΘ, hcl⟩ := mem_iUnion₂.1 hmem
          rw [cap.closure_cuffDisc hS' hΘ] at hcl
          rcases hcl with h | ⟨y, hy, rfl⟩
          · exact hwc (mem_iUnion₂.2 ⟨Θ, hΘ, h⟩)
          · have hyb : y ∈ bd S := by
              obtain ⟨z, hz, rfl⟩ := hΘ
              exact connectedComponentIn_subset _ _ hy
            exact hrU hw (hbdU y hyb)
    have hrO : IsOpen r := hUc.isOpen_compl.connectedComponentIn
    have hmain : ∀ F : Set Shat, F ⊆ r → IsOArc F →
        ∃ Δ : Set Shat, Δ ⊆ r ∧ IsClosedDisc Δ ∧ discBd Δ = F := by
      intro F hFr hF
      have hFrange : F ⊆ range ι := fun w hw ↦ hY₀sub w (hrY (hFr hw))
      have hFimg : ι '' (ι ⁻¹' F) = F := image_preimage_eq_of_subset hFrange
      set F₀ : Set S := ι ⁻¹' F with hF₀
      have hF₀O : IsOArc F₀ := by
        obtain ⟨φ⟩ := hF
        exact ⟨φ.trans ((Homeomorph.setCongr hFimg).symm.trans
          (cap.isEmbedding.homeomorphImage F₀).symm)⟩
      have hF₀U : ∀ y ∈ F₀, y ∉ Γ.U := fun y hy hyU ↦
        hrU (hFr hy) (mem_image_of_mem _ hyU)
      have hF₀b : F₀ ∩ bd S = ∅ := by
        refine eq_empty_of_forall_notMem fun y hy ↦ hF₀U y hy.1 (Γ.bd_subset hy.2)
      have hF₀V : F₀ ∩ Γ.V = ∅ := by
        refine eq_empty_of_forall_notMem fun y hy ↦ hF₀U y hy.1 (Γ.V_subset hy.2)
      obtain ⟨Δ₀, hΔ₀, hbΔ₀, hVΔ₀⟩ := h3.2 F₀ hF₀O
        (fun y hy ↦ absurd hy.2 (hF₀U y hy.1)) (by rw [hF₀b]; exact finite_empty)
        (by rw [hF₀b, hF₀V]; simp)
      have hΔV : ∀ y ∈ Δ₀, y ∉ Γ.V := fun y hy hyV ↦ by
        have := hVΔ₀ ⟨hy, hyV⟩
        exact hF₀U y this (Γ.V_subset hyV)
      have hΔU : ∀ y ∈ Δ₀, y ∉ Γ.U := by
        intro y hy hyU
        obtain ⟨c, hc, hyc⟩ := exists_arcComp_superset (F := Γ.U \ Γ.V)
          (isPathConnected_singleton y) (singleton_subset_iff.2 ⟨hyU, hΔV y hy⟩)
        have hyc' : y ∈ c := hyc rfl
        have hyint : y ∈ discInt Δ₀ := ⟨hy, fun h ↦ by
          rw [hbΔ₀] at h
          exact hF₀U y h hyU⟩
        have hcsub : c ⊆ discInt Δ₀ := by
          refine hc.2.2.1.isConnected.isPreconnected.subset_left_of_subset_union
            (hΔ₀.isOpen_discInt hmanS) (hΔ₀.isClosed.isOpen_compl) ?_ (fun w hw ↦ ?_) ⟨y, hyc', hyint⟩
          · exact disjoint_left.2 fun w hw hn ↦ hn hw.1
          · by_cases hwΔ : w ∈ Δ₀
            · refine Or.inl ⟨hwΔ, fun h ↦ ?_⟩
              rw [hbΔ₀] at h
              exact hF₀U w h (hc.2.1 hw).1
            · exact Or.inr hwΔ
        have hcl : closure c ⊆ Δ₀ := closure_minimal (hcsub.trans (discInt_subset _)) hΔ₀.isClosed
        have hne : (tilde c).Nonempty := by
          rcases Γ.size_cases hc with h | h <;>
          · by_contra hn
            rw [not_nonempty_iff_eq_empty.1 hn] at h
            simp at h
        obtain ⟨v, hv⟩ := hne
        exact hΔV v (hcl hv.1) (Γ.tilde_subset_V hc hv)
      obtain ⟨hD, hDb⟩ := isClosedDisc_image hΔ₀ cap.isEmbedding
      refine ⟨ι '' Δ₀, ?_, hD, by rw [hDb, hbΔ₀, hFimg]⟩
      obtain ⟨φ⟩ := hF
      have hFne : (F : Set Shat).Nonempty := ⟨_, (φ 1).2⟩
      obtain ⟨p, hp⟩ := hFne
      have hpr : connectedComponentIn (Γ.hatU cap)ᶜ x = connectedComponentIn (Γ.hatU cap)ᶜ p :=
        connectedComponentIn_eq (hFr hp)
      rw [hr, hpr]
      have hpre : IsPreconnected (ι '' Δ₀) :=
        ((IsClosedDisc.isPathConnected hΔ₀).image cap.isEmbedding.continuous).isConnected.isPreconnected
      refine hpre.subset_connectedComponentIn ?_ ?_
      · rw [← hFimg] at hp
        obtain ⟨y, hy, rfl⟩ := hp
        refine ⟨y, ?_, rfl⟩
        have : y ∈ discBd Δ₀ := by
          rw [hbΔ₀]
          exact hy
        exact discBd_subset _ this
      · rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, hzy⟩
        exact hΔU y hy (hιc.injective hzy ▸ hz)
    rcases open_disc Shat r hclosedS inferInstance ⟨⟨x, hrx⟩, hrpre⟩ hrO hmain with h | h
    · obtain ⟨c, hc⟩ := h3.1
      obtain ⟨y, hy⟩ := hc.1
      have hmem : ι y ∈ r := by
        rw [h.2]
        exact mem_univ _
      exact absurd (mem_image_of_mem ι (hc.2.1 hy).1) (hrU hmem)
    · exact h
theorem Painting.IsInternallyThreeConnected.nonempty_radialDrawing {Γ : Painting S}
    (h3 : Γ.IsInternallyThreeConnected) (hS : IsSurface S) (cap : IsCappedSurface S Shat) :
    Nonempty (RadialDrawing cap Γ) :=
  Γ.exists_radialDrawing hS cap (h3.hatRegions_isOpenDisc hS cap)
end Main
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Function Topology GraphMinor.Surface

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
theorem image_connectedComponentIn_of_isEmbedding {ι : S → T} (hι : IsEmbedding ι) {F : Set S}
    {y : S} (hy : y ∈ F) : ι '' connectedComponentIn F y = connectedComponentIn (ι '' F) (ι y) := by
  apply Subset.antisymm
  · refine (isPreconnected_connectedComponentIn.image ι hι.continuous.continuousOn
      |>.subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn hy))
      (image_mono (connectedComponentIn_subset _ _)))
  · set D := connectedComponentIn (ι '' F) (ι y) with hD
    have hDsub : D ⊆ ι '' F := connectedComponentIn_subset _ _
    have hDr : ι '' (ι ⁻¹' D) = D :=
      image_preimage_eq_of_subset (hDsub.trans (image_subset_range _ _))
    have hpre : IsPreconnected (ι ⁻¹' D) := by
      rw [← hι.isInducing.isPreconnected_image, hDr]
      exact isPreconnected_connectedComponentIn
    have hsub : ι ⁻¹' D ⊆ F := fun x hx ↦ by
      obtain ⟨z, hz, hzx⟩ := hDsub hx
      exact hι.injective hzx ▸ hz
    have hyD : y ∈ ι ⁻¹' D := mem_connectedComponentIn (mem_image_of_mem _ hy)
    rw [← hDr]
    exact image_mono (hpre.subset_connectedComponentIn hyD hsub)
theorem connectedComponentIn_bd_diff {C : Set S} (hC : C ∈ cuffs S) {y : S} (hy : y ∈ bd S \ C) :
    connectedComponentIn (bd S \ C) y = connectedComponentIn (bd S) y := by
  obtain ⟨z, hz, rfl⟩ := hC
  apply Subset.antisymm (connectedComponentIn_mono _ sdiff_subset)
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hy.1) fun w hw ↦ ⟨connectedComponentIn_subset _ _ hw, fun hw' ↦ ?_⟩
  apply hy.2
  rw [(connectedComponentIn_eq hw').trans (connectedComponentIn_eq hw).symm]
  exact mem_connectedComponentIn hy.1
theorem cuffs_paste {C : Set S} (hC : C ∈ cuffs S) {ι : S → T} (hι : IsEmbedding ι)
    (hbd : bd T = ι '' (bd S \ C)) : cuffs T = (fun Θ ↦ ι '' Θ) '' (cuffs S \ {C}) := by
  ext D
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [hbd] at hx ⊢
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨connectedComponentIn (bd S) y, ⟨⟨y, hy.1, rfl⟩, fun h ↦ ?_⟩, ?_⟩
    · exact hy.2 (by rw [← mem_singleton_iff.1 h]; exact mem_connectedComponentIn hy.1)
    · change ι '' _ = _
      rw [← connectedComponentIn_bd_diff hC hy, image_connectedComponentIn_of_isEmbedding hι hy]
  · rintro ⟨_, ⟨⟨y, hy, rfl⟩, hne⟩, rfl⟩
    have hyC : y ∉ C := fun h ↦ hne (by
      obtain ⟨z, hz, rfl⟩ := hC
      exact mem_singleton_iff.2 (connectedComponentIn_eq h).symm)
    refine ⟨ι y, hbd ▸ mem_image_of_mem _ ⟨hy, hyC⟩, ?_⟩
    change connectedComponentIn (bd T) (ι y) = ι '' _
    have hyd : y ∈ bd S \ C := ⟨hy, hyC⟩
    rw [hbd, ← connectedComponentIn_bd_diff hC hyd, image_connectedComponentIn_of_isEmbedding hι hyd]
theorem cuffs_disjoint {Θ₁ Θ₂ : Set S} (h₁ : Θ₁ ∈ cuffs S) (h₂ : Θ₂ ∈ cuffs S) (hne : Θ₁ ≠ Θ₂) :
    Disjoint Θ₁ Θ₂ := by
  obtain ⟨a, -, rfl⟩ := h₁
  obtain ⟨b, -, rfl⟩ := h₂
  refine disjoint_left.2 fun x ha hb ↦ hne ?_
  exact (connectedComponentIn_eq ha).trans (connectedComponentIn_eq hb).symm
theorem nonempty_capped_of_paste {Shat : Type} [TopologicalSpace Shat] (hS : IsSurface S)
    (hT : IsSurface T) {C : Set S} (hC : C ∈ cuffs S) {ι : S → T} (hι : IsClosedEmbedding ι)
    {Δ : Set T} (hΔ : IsClosedDisc Δ) (hcov : range ι ∪ Δ = univ) (hinter : range ι ∩ Δ = ι '' C)
    (hΔb : discBd Δ = ι '' C) (hbd : bd T = ι '' (bd S \ C)) (cap' : IsCappedSurface T Shat) :
    Nonempty (IsCappedSurface S Shat) := by
  classical
  have hsurf := cap'.isSurface
  haveI : T2Space Shat := hsurf.2.1
  haveI : T2Space T := hT.2.1
  haveI : CompactSpace T := hT.1
  set j := cap'.emb with hj
  have hjc : IsClosedEmbedding j :=
    IsClosedEmbedding.of_continuous_injective_isClosedMap cap'.isEmbedding.continuous
      cap'.isEmbedding.injective cap'.isEmbedding.continuous.isClosedMap
  have hcuffs := cuffs_paste hC hι.isEmbedding hbd
  have hmem : ∀ Θ ∈ cuffs S, Θ ≠ C → ι '' Θ ∈ cuffs T := fun Θ hΘ hne ↦ by
    rw [hcuffs]
    exact ⟨Θ, ⟨hΘ, hne⟩, rfl⟩
  have hcl : closure (j '' discInt Δ) = j '' Δ := by
    rw [hjc.closure_image_eq]
    congr 1
    exact Subset.antisymm (closure_minimal (discInt_subset _) hΔ.isClosed) hΔ.subset_closure_discInt
  have hcap : ∀ Θ' ∈ cuffs T, ∀ x ∈ cap'.cuffDisc Θ', x ∉ range j := fun Θ' hΘ' x hx hr ↦ by
    have : x ∈ (range cap'.emb)ᶜ := by
      rw [cap'.compl_eq]
      exact mem_iUnion₂.2 ⟨Θ', hΘ', hx⟩
    exact this hr
  have hdiscint : ∀ z ∈ discInt Δ, z ∉ range ι := fun z hz hr ↦
    hz.2 (hΔb ▸ (hinter ▸ ⟨hr, hz.1⟩))
  have hdisj : ∀ Θ ∈ cuffs S, Θ ≠ C →
      Disjoint (j '' Δ) (closure (cap'.cuffDisc (ι '' Θ))) := fun Θ hΘ hne ↦ by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hcl'
    rw [cap'.closure_cuffDisc hT (hmem Θ hΘ hne)] at hcl'
    rcases hcl' with h | ⟨w, ⟨y, hy, rfl⟩, hw⟩
    · exact hcap _ (hmem Θ hΘ hne) _ h (mem_range_self z)
    · obtain rfl := hjc.injective hw
      have : ι y ∈ ι '' C := hinter ▸ ⟨mem_range_self y, hz⟩
      obtain ⟨y', hy', hyy⟩ := this
      obtain rfl := hι.injective hyy
      exact disjoint_left.1 (cuffs_disjoint hΘ hC hne) hy hy'
  refine ⟨{ isSurface := cap'.isSurface, connected := cap'.connected, bd_empty := cap'.bd_empty
            emb := j ∘ ι
            isEmbedding := cap'.isEmbedding.comp hι.isEmbedding
            cuffDisc := fun Θ ↦ if Θ = C then j '' discInt Δ else cap'.cuffDisc (ι '' Θ)
            cuffDisc_closedDisc := ?_, cuffDisc_bd := ?_, cuffDisc_disjoint := ?_,
            compl_eq := ?_ }⟩
  · intro Θ hΘ
    by_cases he : Θ = C
    · simp only [he, if_true]
      rw [hcl]
      exact (isClosedDisc_image hΔ cap'.isEmbedding).1
    · simp only [he, if_false]
      exact cap'.cuffDisc_closedDisc _ (hmem Θ hΘ he)
  · intro Θ hΘ
    by_cases he : Θ = C
    · simp only [he, if_true]
      rw [hcl, (isClosedDisc_image hΔ cap'.isEmbedding).2, hΔb, image_image]
      rfl
    · simp only [he, if_false]
      rw [cap'.cuffDisc_bd _ (hmem Θ hΘ he), image_image]
      rfl
  · intro Θ₁ hΘ₁ Θ₂ hΘ₂ hne
    by_cases h₁ : Θ₁ = C
    · have h₂ : Θ₂ ≠ C := fun h ↦ hne (h₁.trans h.symm)
      simp only [h₁, h₂, if_true, if_false]
      rw [hcl]
      exact hdisj Θ₂ hΘ₂ h₂
    · by_cases h₂ : Θ₂ = C
      · simp only [h₁, h₂, if_true, if_false]
        rw [hcl]
        exact (hdisj Θ₁ hΘ₁ h₁).symm
      · simp only [h₁, h₂, if_false]
        exact cap'.cuffDisc_disjoint _ (hmem Θ₁ hΘ₁ h₁) _ (hmem Θ₂ hΘ₂ h₂)
          fun h ↦ hne (image_injective.2 hι.injective h)
  · ext w
    simp only [mem_compl_iff, mem_iUnion₂, exists_prop]
    constructor
    · intro hw
      by_cases hwr : w ∈ range j
      · obtain ⟨z, rfl⟩ := hwr
        have hzr : z ∉ range ι := fun ⟨y, hy⟩ ↦ hw ⟨y, by simp [hy]⟩
        have hzΔ : z ∈ Δ := by
          have : z ∈ range ι ∪ Δ := hcov ▸ mem_univ z
          exact this.resolve_left hzr
        refine ⟨C, hC, ?_⟩
        rw [if_pos rfl]
        refine mem_image_of_mem _ ⟨hzΔ, fun hb ↦ hzr ?_⟩
        rw [hΔb] at hb
        obtain ⟨y, -, rfl⟩ := hb
        exact mem_range_self y
      · have hmem' : w ∈ ⋃ Θ ∈ cuffs T, cap'.cuffDisc Θ := by
          rw [← cap'.compl_eq]
          exact hwr
        obtain ⟨Θ', hΘ', hwΘ⟩ := mem_iUnion₂.1 hmem'
        rw [hcuffs] at hΘ'
        obtain ⟨Θ, ⟨hΘ, hne⟩, rfl⟩ := hΘ'
        refine ⟨Θ, hΘ, ?_⟩
        rw [if_neg (show Θ ≠ C from hne)]
        exact hwΘ
    · rintro ⟨Θ, hΘ, hw⟩ ⟨y, rfl⟩
      by_cases he : Θ = C
      · rw [if_pos he] at hw
        obtain ⟨z, hz, hzy⟩ := hw
        obtain rfl := hjc.injective hzy
        exact hdiscint _ hz (mem_range_self y)
      · rw [if_neg he] at hw
        exact hcap _ (hmem Θ hΘ he) _ hw (mem_range_self _)
theorem exists_cappedSurface : ∀ (n : ℕ) (S : Type) [TopologicalSpace S], IsSurface S →
    ConnectedSpace S → (cuffs S).ncard = n →
    ∃ (Shat : Type) (_ : TopologicalSpace Shat), Nonempty (IsCappedSurface S Shat) := by
  intro n
  induction n with
  | zero =>
    intro S _ hS hconn hn
    obtain ⟨-, hfin, -⟩ := cuff_statement S hS
    have hempty : cuffs S = ∅ := (ncard_eq_zero hfin).1 hn
    have hbd : bd S = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy ↦ ?_
      have : connectedComponentIn (bd S) y ∈ cuffs S := ⟨y, hy, rfl⟩
      rw [hempty] at this
      exact this
    refine ⟨S, inferInstance, ⟨{ isSurface := hS, connected := hconn, bd_empty := hbd, emb := id
                                 isEmbedding := IsEmbedding.id, cuffDisc := fun _ ↦ ∅
                                 cuffDisc_closedDisc := ?_, cuffDisc_bd := ?_
                                 cuffDisc_disjoint := ?_, compl_eq := ?_ }⟩⟩
    · intro Θ hΘ
      rw [hempty] at hΘ
      exact absurd hΘ (notMem_empty _)
    · intro Θ hΘ
      rw [hempty] at hΘ
      exact absurd hΘ (notMem_empty _)
    · intro Θ hΘ
      rw [hempty] at hΘ
      exact absurd hΘ (notMem_empty _)
    · simp
  | succ n ih =>
    intro S _ hS hconn hn
    obtain ⟨-, hfin, -⟩ := cuff_statement S hS
    have hne : (cuffs S).Nonempty := by
      rw [← ncard_pos hfin, hn]
      omega
    obtain ⟨C, hC⟩ := hne
    obtain ⟨T, _, ι, Δ, hT, hι, hΔ, hcov, hinter, hΔb, hbd⟩ := paste_disc S C hS hC
    haveI : T2Space T := hT.2.1
    have hTconn : ConnectedSpace T := by
      refine connectedSpace_iff_univ.2 ?_
      rw [← hcov]
      have h₁ : IsConnected (range ι) := isConnected_range hι.continuous
      have h₂ : IsConnected Δ := (IsClosedDisc.isPathConnected hΔ).isConnected
      refine h₁.union ?_ h₂
      obtain ⟨c, hc, rfl⟩ := id hC
      exact ⟨ι c, hinter ▸ mem_image_of_mem _ (mem_connectedComponentIn hc)⟩
    have hcount : (cuffs T).ncard = n := by
      rw [cuffs_paste hC hι.isEmbedding hbd,
        ncard_image_of_injective _ (image_injective.2 hι.injective), ncard_diff_singleton_of_mem hC, hn]
      rfl
    obtain ⟨Shat, _, ⟨cap'⟩⟩ := ih T hT hTconn hcount
    exact ⟨Shat, inferInstance, nonempty_capped_of_paste hS hT hC hι hΔ hcov hinter hΔb hbd cap'⟩
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Function Topology GraphMinor.Surface

variable {α : Type}
namespace QuasiOrder
theorem IsSubIdeal.refl (Ω : QuasiOrder α) : Ω.IsSubIdeal Ω :=
  ⟨Subset.rfl, fun _ _ x hx _ ↦ hx, fun _ _ _ _ ↦ Iff.rfl⟩
theorem IsSubIdeal.trans {Ω₁ Ω₂ Ω₃ : QuasiOrder α} (h₁ : Ω₁.IsSubIdeal Ω₂)
    (h₂ : Ω₂.IsSubIdeal Ω₃) : Ω₁.IsSubIdeal Ω₃ where
  E_subset := h₁.E_subset.trans h₂.E_subset
  downward_closed x' hx' x hx hle := by
    have hx'2 := h₁.E_subset hx'
    have hx2 := h₂.downward_closed x' hx'2 x hx hle
    exact h₁.downward_closed x' hx' x hx2 ((h₂.le_iff x hx2 x' hx'2).2 hle)
  le_iff x hx y hy := (h₁.le_iff x hx y hy).trans
    (h₂.le_iff x (h₁.E_subset hx) y (h₁.E_subset hy))
theorem theorem_4_3_proof (Ω : ℕ → QuasiOrder α) (hwqo : (Ω 0).IsWQO)
    (hstrict : ∀ i, (Ω (i + 1)).IsStrictSubIdeal (Ω i)) : False := by
  have hsub : ∀ i k, (Ω (i + k)).IsSubIdeal (Ω i) := by
    intro i k
    induction k with
    | zero => exact IsSubIdeal.refl _
    | succ k ih => exact (hstrict (i + k)).1.trans ih
  have hex : ∀ i, ∃ x, x ∈ (Ω i).E ∧ x ∉ (Ω (i + 1)).E := by
    intro i
    by_contra hno
    push Not at hno
    exact (hstrict i).2 (Subset.antisymm (hstrict i).1.E_subset hno)
  choose x hx hx' using hex
  obtain ⟨i, j, hij, hle⟩ := hwqo x fun i ↦ by
    have := hsub 0 i
    rw [Nat.zero_add] at this
    exact this.E_subset (hx i)
  obtain ⟨k, rfl⟩ : ∃ k, j = i + 1 + k := ⟨j - (i + 1), by omega⟩
  have h0 : ∀ i, (Ω i).IsSubIdeal (Ω 0) := fun i ↦ by simpa using hsub 0 i
  have hxj : x (i + 1 + k) ∈ (Ω (i + 1)).E := (hsub (i + 1) k).E_subset (hx _)
  exact hx' i ((h0 (i + 1)).downward_closed _ hxj (x i) ((h0 i).E_subset (hx i)) hle)
def norm (Ω : QuasiOrder α) : QuasiOrder α where
  E := Ω.E
  le x y := x ∈ Ω.E ∧ y ∈ Ω.E ∧ Ω.le x y
  refl x hx := ⟨hx, hx, Ω.refl x hx⟩
  trans x hx y hy z hz h₁ h₂ := ⟨hx, hz, Ω.trans x hx y hy z hz h₁.2.2 h₂.2.2⟩
theorem norm_isWQO {Ω : QuasiOrder α} (h : Ω.IsWQO) : Ω.norm.IsWQO := fun f hf ↦ by
  obtain ⟨i, j, hij, hle⟩ := h f hf
  exact ⟨i, j, hij, hf i, hf j, hle⟩
theorem IsSubIdeal.norm {Ω' Ω : QuasiOrder α} (h : Ω'.IsSubIdeal Ω) : Ω'.norm.IsSubIdeal Ω.norm where
  E_subset := h.E_subset
  downward_closed x' hx' x hx hle := h.downward_closed x' hx' x hx hle.2.2
  le_iff x hx y hy := by
    constructor
    · exact fun hle ↦ ⟨h.E_subset hx, h.E_subset hy, (h.le_iff x hx y hy).1 hle.2.2⟩
    · exact fun hle ↦ ⟨hx, hy, (h.le_iff x hx y hy).2 hle.2.2⟩
theorem IsSubIdeal.norm_eq {Ω' Ω : QuasiOrder α} (h : Ω'.IsSubIdeal Ω) (hE : Ω'.E = Ω.E) :
    Ω'.norm = Ω.norm := by
  have hle : (Ω'.norm).le = (Ω.norm).le := by
    funext x y
    apply propext
    constructor
    · exact fun hxy ↦ ⟨hE ▸ hxy.1, hE ▸ hxy.2.1, (h.le_iff x hxy.1 y hxy.2.1).1 hxy.2.2⟩
    · intro hxy
      have hx : x ∈ Ω'.E := hE ▸ hxy.1
      have hy : y ∈ Ω'.E := hE ▸ hxy.2.1
      exact ⟨hx, hy, (h.le_iff x hx y hy).2 hxy.2.2⟩
  have hE' : (Ω'.norm).E = (Ω.norm).E := hE
  cases hA : Ω'.norm
  cases hB : Ω.norm
  simp only [hA, hB] at hE' hle
  subst hE'
  subst hle
  rfl
end QuasiOrder
def WQOKey (α : Type) : Type := {Ω : QuasiOrder α // Ω.IsWQO}
instance : Preorder (WQOKey α) where
  le a b := a.1.IsSubIdeal b.1
  le_refl a := QuasiOrder.IsSubIdeal.refl a.1
  le_trans _ _ _ h₁ h₂ := QuasiOrder.IsSubIdeal.trans h₁ h₂
theorem WQOKey.lt_iff {a b : WQOKey α} : a < b ↔ a.1.IsStrictSubIdeal b.1 := by
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨h₁, fun hE ↦ h₂ ⟨hE.ge, fun _ _ x hx _ ↦ hE ▸ hx, fun x hx y hy ↦ ?_⟩⟩
    exact (h₁.le_iff x (hE ▸ hx) y (hE ▸ hy)).symm
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁, fun h ↦ h₂ (Subset.antisymm h₁.E_subset h.E_subset)⟩
instance : WellFoundedLT (WQOKey α) := by
  suffices h : WellFounded ((· < ·) : WQOKey α → WQOKey α → Prop) from ⟨h⟩
  rw [RelEmbedding.wellFounded_iff_isEmpty]
  refine ⟨fun g ↦ ?_⟩
  exact QuasiOrder.theorem_4_3_proof (fun i ↦ (g i).1) (g 0).2 fun i ↦
    WQOKey.lt_iff.1 (g.map_rel_iff.2 (Nat.lt_succ_self i))
section Refinement
open Classical
variable {S₁ S₂ : Type} [TopologicalSpace S₁] [TopologicalSpace S₂]
theorem Frame.finite_longSides (Φ : Frame S₁) : Φ.longSides.Finite :=
  Φ.finite_sides.subset fun _ h ↦ h.1
noncomputable def ColourScheme.key (χ : ColourScheme S₁ α) (s : Set S₁) : WQOKey α :=
  if h : s ∈ χ.Φ.sides then ⟨(χ.ΩS s).norm, QuasiOrder.norm_isWQO (χ.isWQO_S s h)⟩
  else ⟨χ.Ω2.norm, QuasiOrder.norm_isWQO χ.isWQO_2⟩
theorem ColourScheme.key_of_mem (χ : ColourScheme S₁ α) {s : Set S₁} (h : s ∈ χ.Φ.sides) :
    (χ.key s).1 = (χ.ΩS s).norm := by
  simp [ColourScheme.key, h]
noncomputable def ColourScheme.longMultiset (χ : ColourScheme S₁ α) : Multiset (WQOKey α) :=
  ∑ s ∈ χ.Φ.finite_longSides.toFinset, {χ.key s}
theorem ColourScheme.IsRefinement.step {χ' : ColourScheme S₁ α} {χ : ColourScheme S₂ α}
    (h : χ'.IsRefinement χ) :
    Prod.Lex Multiset.IsDershowitzMannaLT (· < ·)
      (χ'.longMultiset, χ'.Φ.shortSides.ncard) (χ.longMultiset, χ.Φ.shortSides.ncard) := by
  obtain ⟨-, -, -, f, hmaps, hsub, hstrict, hthird⟩ := h
  set L' := χ'.Φ.finite_longSides.toFinset with hL'
  set L := χ.Φ.finite_longSides.toFinset with hL
  have memL' : ∀ {R}, R ∈ L' ↔ R ∈ χ'.Φ.longSides := by simp [hL']
  have memL : ∀ {s}, s ∈ L ↔ s ∈ χ.Φ.longSides := by simp [hL]
  let good : Set S₂ → Prop := fun s ↦ ∃ R ∈ L', f R = s ∧ (∀ R' ∈ L', f R' = s → R' = R) ∧
    (χ'.ΩS R).E = (χ.ΩS s).E
  have hkey : ∀ R ∈ L', (χ'.ΩS R).E = (χ.ΩS (f R)).E → χ'.key R = χ.key (f R) := by
    intro R hR hE
    have hR' := memL'.1 hR
    apply Subtype.ext
    rw [χ'.key_of_mem hR'.1, χ.key_of_mem (hmaps hR').1]
    exact (hsub R hR').norm_eq hE
  have hX : ∑ R ∈ L'.filter (fun R ↦ good (f R)), ({χ'.key R} : Multiset (WQOKey α)) =
      ∑ s ∈ L.filter good, {χ.key s} := by
    refine Finset.sum_bij (fun R _ ↦ f R) ?_ ?_ ?_ ?_
    · intro R hR
      obtain ⟨hR1, hg⟩ := Finset.mem_filter.1 hR
      exact Finset.mem_filter.2 ⟨memL.2 (hmaps (memL'.1 hR1)), hg⟩
    · intro R₁ h₁ R₂ h₂ he
      obtain ⟨hR1, R, -, hRf, huniq, -⟩ := Finset.mem_filter.1 h₁
      have hR2 := (Finset.mem_filter.1 h₂).1
      rw [huniq R₁ hR1 rfl, huniq R₂ hR2 he.symm]
    · intro s hs
      obtain ⟨-, R, hR, hRf, huniq, hE⟩ := Finset.mem_filter.1 hs
      subst hRf
      exact ⟨R, Finset.mem_filter.2 ⟨hR, R, hR, rfl, huniq, hE⟩, rfl⟩
    · intro R hR
      obtain ⟨hR1, R₀, hR₀, hRf, huniq, hE⟩ := Finset.mem_filter.1 hR
      obtain rfl := huniq R hR1 rfl
      rw [hkey _ hR₀ hE]
  have hM' : χ'.longMultiset = ∑ s ∈ L.filter good, {χ.key s} +
      ∑ R ∈ L'.filter (fun R ↦ ¬ good (f R)), {χ'.key R} := by
    rw [← hX, ColourScheme.longMultiset, Finset.sum_filter_add_sum_filter_not]
  have hM : χ.longMultiset = ∑ s ∈ L.filter good, {χ.key s} +
      ∑ s ∈ L.filter (fun s ↦ ¬ good s), {χ.key s} := by
    rw [ColourScheme.longMultiset, Finset.sum_filter_add_sum_filter_not]
  by_cases hB : (L.filter fun s ↦ ¬ good s) = ∅
  · have hall : ∀ s ∈ L, good s := by
      intro s hs
      by_contra hg
      have : s ∈ L.filter fun s ↦ ¬ good s := Finset.mem_filter.2 ⟨hs, hg⟩
      rw [hB] at this
      simp at this
    have hA : (L'.filter fun R ↦ ¬ good (f R)) = ∅ := by
      apply Finset.filter_eq_empty_iff.2
      intro R hR
      simpa using hall _ (memL.2 (hmaps (memL'.1 hR)))
    have hEq : χ'.longMultiset = χ.longMultiset := by
      rw [hM', hM, hA, hB]
      simp
    rw [hEq]
    refine Prod.Lex.right _ (hthird fun s hs ↦ ?_)
    obtain ⟨R, hR, hRf, -, hE⟩ := hall s (memL.2 hs)
    exact ⟨R, memL'.1 hR, hRf, hE⟩
  · refine Prod.Lex.left _ _ ⟨_, _, _, ?_, hM', hM, ?_⟩
    · obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.2 hB
      intro h0
      have hmem : χ.key s ∈ ∑ s ∈ L.filter (fun s ↦ ¬ good s), ({χ.key s} : Multiset _) :=
        Multiset.mem_sum.2 ⟨s, hs, by simp⟩
      have h0' : ∑ s ∈ L.filter (fun s ↦ ¬ good s), ({χ.key s} : Multiset _) = 0 := h0
      rw [h0'] at hmem
      simp at hmem
    · intro y hy
      obtain ⟨R, hR, hyR⟩ := Multiset.mem_sum.1 hy
      obtain ⟨hR1, hg⟩ := Finset.mem_filter.1 hR
      rw [Multiset.mem_singleton] at hyR
      subst hyR
      have hR' := memL'.1 hR1
      have hfR : f R ∈ χ.Φ.longSides := hmaps hR'
      refine ⟨χ.key (f R), Multiset.mem_sum.2 ⟨f R, Finset.mem_filter.2 ⟨memL.2 hfR, hg⟩, by simp⟩, ?_⟩
      rw [WQOKey.lt_iff, χ'.key_of_mem hR'.1, χ.key_of_mem hfR.1]
      by_cases huniq : ∀ R' ∈ L', f R' = f R → R' = R
      · refine ⟨(hsub R hR').norm, fun hE ↦ hg ⟨R, hR1, rfl, huniq, hE⟩⟩
      · push Not at huniq
        obtain ⟨R', hR'1, hff, hne⟩ := huniq
        have := hstrict R hR' R' (memL'.1 hR'1) hne.symm hff.symm
        exact ⟨this.1.norm, this.2⟩
end Refinement
theorem theorem_4_4_proof (S : ℕ → Type) [∀ i, TopologicalSpace (S i)]
    (χ : ∀ i, ColourScheme (S i) α) (h : ∀ i, (χ (i + 1)).IsRefinement (χ i)) : False := by
  have hwf : WellFounded (Prod.Lex (Multiset.IsDershowitzMannaLT (α := WQOKey α)) (· < · : ℕ → ℕ → Prop)) :=
    WellFounded.prod_lex Multiset.wellFounded_isDershowitzMannaLT wellFounded_lt
  obtain ⟨_, ⟨i, rfl⟩, hmin⟩ := hwf.has_min
    (range fun i ↦ ((χ i).longMultiset, (χ i).Φ.shortSides.ncard)) ⟨_, ⟨0, rfl⟩⟩
  exact hmin _ ⟨i + 1, rfl⟩ (h i).step
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Function Topology Classical
open GraphMinor.Surface GraphMinor.Hypergraph

variable {S : Type} [TopologicalSpace S] {α : Type}
structure ColourScheme.IsDisjoint (χ : ColourScheme S α) : Prop where
  disj_2_3 : Disjoint χ.Ω2.E χ.Ω3.E
  disj_2_S : ∀ s ∈ χ.Φ.sides, Disjoint χ.Ω2.E (χ.ΩS s).E
  disj_3_S : ∀ s ∈ χ.Φ.sides, Disjoint χ.Ω3.E (χ.ΩS s).E
  disj_S_S : ∀ s₁ ∈ χ.Φ.sides, ∀ s₂ ∈ χ.Φ.sides, s₁ ≠ s₂ → Disjoint (χ.ΩS s₁).E (χ.ΩS s₂).E
def ColourScheme.unionLE (χ : ColourScheme S α) (x y : α) : Prop :=
  (x ∈ χ.Ω2.E ∧ y ∈ χ.Ω2.E ∧ χ.Ω2.le x y) ∨
  (x ∈ χ.Ω3.E ∧ y ∈ χ.Ω3.E ∧ χ.Ω3.le x y) ∨
  (∃ s ∈ χ.Φ.sides, x ∈ (χ.ΩS s).E ∧ y ∈ (χ.ΩS s).E ∧ (χ.ΩS s).le x y)
structure IsSubInflationIn (Γ : Painting S) (H : Hypergraph S (Set S)) (Γ' : Painting S)
    (σv : S → Set S) (σe : Set S → Set S) : Prop where
  H_le : H ≤ Γ.toHypergraph
  edge_mem : ∀ e ∈ H.edgeSet, σe e ∈ Γ'.E
  edge_size : ∀ e ∈ H.edgeSet, (tilde (σe e)).ncard = (tilde e).ncard
  edge_injOn : InjOn σe H.edgeSet
  vertex_nonempty : ∀ v ∈ H.vertexSet, (σv v).Nonempty
  vertex_subset : ∀ v ∈ H.vertexSet, σv v ⊆ Γ'.V
  vertex_connected : ∀ v ∈ H.vertexSet, (Γ'.skAdj.induce (σv v)).Preconnected
  vertex_disjoint : ∀ v₁ ∈ H.vertexSet, ∀ v₂ ∈ H.vertexSet, v₁ ≠ v₂ → Disjoint (σv v₁) (σv v₂)
  ends : ∀ e ∈ H.edgeSet, ∀ (i : ℕ) (hi : i < (Γ.γ e).length) (hi' : i < (Γ'.γ (σe e)).length),
    (Γ'.γ (σe e))[i] ∈ σv (Γ.γ e)[i]
def RootedLocation.M {Γ : Painting S} (L : RootedLocation Γ) : Hypergraph S (Set S) where
  vertexSet := {v ∈ Γ.V | ∀ A ∈ L.arms, v ∈ A.compl.vertexSet}
  edgeSet := {e ∈ Γ.E | ∀ A ∈ L.arms, e ∈ A.compl.edgeSet}
  Inc e v := (e ∈ Γ.E ∧ ∀ A ∈ L.arms, e ∈ A.compl.edgeSet) ∧ v ∈ Γ.V ∧ v ∈ tilde e
  vertex_mem_of_inc e v h := ⟨h.2.1, fun A hA ↦ by
    have heA : e ∈ A.compl.edgeSet := h.1.2 A hA
    have hends : A.compl.ends e = Γ.toHypergraph.ends e := (A.isSeparation.right_le.ends_eq e heA).symm
    have hv_end : v ∈ A.compl.ends e := by
      rw [hends]
      exact ⟨h.1.1, h.2.1, h.2.2⟩
    exact A.compl.vertex_mem_of_inc hv_end⟩
  edge_mem_of_inc _ _ h := h.1
  vertexSet_finite := Γ.finite_V.subset fun _ hv ↦ hv.1
  edgeSet_finite := Γ.finite_edges.subset fun _ he ↦ he.1
structure Place (χ : ColourScheme S α) where
  disjoint : χ.IsDisjoint
  P : ColouredPainting χ
  L : RootedLocation P.Γ
def IsOutline {χ : ColourScheme S α} (X Y : Place χ)
    (τ : Arm X.P.Γ → Arm Y.P.Γ) : Prop :=
  (∀ A ∈ X.L.arms, τ A ∈ Y.L.arms) ∧
  InjOn τ X.L.arms ∧
  ∃ (σv : S → Set S) (σe : Set S → Set S),
    IsSubInflationIn X.P.Γ X.L.M Y.P.Γ σv σe ∧
    (∀ e ∈ X.L.M.edgeSet, σe e ∈ Y.L.M.edgeSet) ∧
    (∀ A ∈ X.L.arms, (τ A).π.length = A.π.length ∧
      ∀ (i : ℕ) (hi : i < A.π.length) (hi' : i < (τ A).π.length),
        (τ A).π[i] ∈ σv (A.π[i])) ∧
    (∀ A ∈ X.L.arms, ∀ v ∈ X.L.M.vertexSet, (σv v ∩ (τ A).V).ncard ≤ 1) ∧
    (∀ e ∈ X.L.M.edgeSet, χ.unionLE (X.P.φ e) (Y.P.φ (σe e)))
def IsWellBehavedPlaces {χ : ColourScheme S α} (P_set : Set (Place χ)) : Prop :=
  ∀ {β : Type} (Ω : QuasiOrder β), Ω.IsWQO →
    ∀ (seq : ℕ → Place χ), (∀ i, seq i ∈ P_set) →
    ∀ (ξ : ∀ i, Arm (seq i).P.Γ → β),
      (∀ i, ∀ A ∈ (seq i).L.arms, ξ i A ∈ Ω.E) →
      ∃ i j, i < j ∧ ∃ τ : Arm (seq i).P.Γ → Arm (seq j).P.Γ,
        IsOutline (seq i) (seq j) τ ∧
        ∀ A ∈ (seq i).L.arms, Ω.le (ξ i A) (ξ j (τ A))
structure TangleDatum {Shat : Type} [TopologicalSpace Shat]
    (cap : IsCappedSurface S Shat) (χ : ColourScheme S α) where
  P : ColouredPainting χ
  rad : RadialDrawing cap P.Γ
  tb : TieBreaker rad
  ord : ℕ
  𝒯 : Set (Hypergraph S (Set S) × Hypergraph S (Set S))
  isTangle : GM10.IsTangle P.Γ.toHypergraph ord 𝒯
namespace TangleDatum
variable {Shat : Type} [TopologicalSpace Shat] [T2Space Shat]
  {cap : IsCappedSurface S Shat} {χ : ColourScheme S α}
def Γ (D : TangleDatum cap χ) : Painting S := D.P.Γ
noncomputable def rep (D : TangleDatum cap χ) : ℕ :=
  tangleRep D.rad D.ord D.𝒯
noncomputable def dist (D : TangleDatum cap χ) (a b : Set Shat) : ℕ :=
  tangleMetric D.rad D.ord D.𝒯 a b
noncomputable def vDist (D : TangleDatum cap χ) (x y : Shat) : ℕ :=
  D.dist (D.rad.atomOf x) (D.rad.atomOf y)
noncomputable def edgeVertDist (D : TangleDatum cap χ) (e : Set S) (x : Shat) : ℕ :=
  D.dist (cap.emb '' e) (D.rad.atomOf x)
noncomputable def edgeDist (D : TangleDatum cap χ) (e₁ e₂ : Set S) : ℕ :=
  D.dist (cap.emb '' e₁) (cap.emb '' e₂)
noncomputable def ins (D : TangleDatum cap χ) (F : Drawing Shat) : Set Shat :=
  if h : ∃ Δ : Set Shat, IsInsOf D.rad D.ord D.𝒯 F Δ then Classical.choose h else ∅
def IsFlawedInDistance (D : TangleDatum cap χ) (n : ℕ) : Prop :=
  n < D.rep ∧
  ((n + 2 : ℕ) : ℕ∞) < 2 * Painting.dist D.rad ∧
  ∃ r₁ ∈ D.rad.poles, ∃ r₂ ∈ D.rad.poles, r₁ ≠ r₂ ∧ D.vDist r₁ r₂ ≤ n
def IsFlawedInFreedom (D : TangleDatum cap χ) (n : ℕ) : Prop :=
  n < D.rep ∧
  (∀ r₁ ∈ D.rad.poles, ∀ r₂ ∈ D.rad.poles, r₁ ≠ r₂ → n < D.vDist r₁ r₂) ∧
  ∃ F : Drawing Shat, F.IsCircuitOf D.rad.G ∧ F.E.ncard ≤ 2 * n ∧
    ((∃ side ∈ χ.Φ.longSides, cap.emb '' side ⊆ D.ins F) ∨
      F.E.ncard < 2 * ((cap.emb '' χ.Φ.V) ∩ D.ins F).ncard)
structure IsBiteAt (D : TangleDatum cap χ) (rstar : Shat) (F : Drawing Shat) : Prop where
  pole_mem : rstar ∈ D.rad.poles
  is_circuit : F.IsCircuitOf D.rad.G
  card_lt : F.E.ncard < 2 * D.rep
  rstar_mem : rstar ∈ F.V
noncomputable def borderEdgeDist (D : TangleDatum cap χ) (rstar : Shat) (e₁ e₂ : Set S) : ℕ :=
  if _h : ∃ F : Drawing Shat, D.IsBiteAt rstar F ∧
      cap.emb '' e₁ ⊆ D.ins F ∧ cap.emb '' e₂ ⊆ D.ins F then
    sInf {k : ℕ | ∃ F : Drawing Shat, D.IsBiteAt rstar F ∧
      cap.emb '' e₁ ⊆ D.ins F ∧ cap.emb '' e₂ ⊆ D.ins F ∧ F.E.ncard = 2 * k}
  else
    D.rep
def BordersInOrder (χ : ColourScheme S α) (Γ : Painting S) (side c : Set S) {m : ℕ}
    (e : Fin m → Set S) (u₀ u₁ : S) : Prop :=
  (χ.Φ.γ side).head? = some u₀ ∧ (χ.Φ.γ side).getLast? = some u₁ ∧ Function.Injective e ∧
    (∀ i : Fin m, e i ∈ Γ.E ∧ e i ⊆ side) ∧
    ∀ i j : Fin m, i < j → ∀ x ∈ e i, ∀ y ∈ e j, InOrderOn c u₀ x y u₁
def NoSideMatch (D : TangleDatum cap χ) (side : Set S) (n : ℕ) (ω : List α) : Prop :=
  ∀ rstar ∈ D.rad.poles, ∀ c ∈ cuffs S, rstar ∈ cap.cuffDisc c → side ⊆ c →
    ¬ ∃ (e : Fin ω.length → Set S) (u₀ u₁ : S), BordersInOrder χ D.Γ side c e u₀ u₁ ∧
      (∀ (i : Fin ω.length), (χ.ΩS side).le (ω[i.val]) (D.P.φ (e i))) ∧
      (∀ i j : Fin ω.length, i < j → n < D.borderEdgeDist rstar (e i) (e j)) ∧
      (∀ i : Fin ω.length, ∀ s ∈ χ.Φ.shortSides, s ⊆ c → n < D.borderEdgeDist rstar (e i) s)
def IsFlawedOnSide (D : TangleDatum cap χ) (side : Set S) (n : ℕ)
    (ω : List α) : Prop :=
  let m := ω.length
  2 * (m + 1) * n + 8 ≤ D.rep ∧
  (((m + 1) * n + 2 : ℕ) : ℕ∞) < 2 * Painting.dist D.rad ∧
  ¬ D.IsFlawedInDistance ((m + 1) * n) ∧
  ¬ D.IsFlawedInFreedom ((m + 1) * n) ∧
  D.NoSideMatch side n ω
def sizeLE (χ : ColourScheme S α) (k : ℕ) (x y : α) : Prop :=
  (k = 2 ∧ χ.Ω2.le x y) ∨ (k = 3 ∧ χ.Ω3.le x y)
def NoInternalMatch (D : TangleDatum cap χ) (m n k : ℕ) (ω₀ : α) : Prop :=
  ¬ ∃ e : Fin m → Set S,
    (∀ i : Fin m, e i ∈ D.Γ.E ∧ Painting.IsInternal (e i) ∧ (tilde (e i)).ncard = k ∧
      sizeLE χ k ω₀ (D.P.φ (e i))) ∧
    (∀ i j : Fin m, i < j → n < D.edgeDist (e i) (e j)) ∧
    (∀ i : Fin m, ∀ rstar ∈ D.rad.poles, n < D.edgeVertDist (e i) rstar)
def IsFlawedInternally (D : TangleDatum cap χ) (m n : ℕ) (k : ℕ) (ω₀ : α) : Prop :=
  5 ^ (2 * m + 2) * n < D.rep ∧
  ((5 ^ (2 * m + 2) * n + 2 : ℕ) : ℕ∞) < 2 * Painting.dist D.rad ∧
  ¬ D.IsFlawedInDistance (5 ^ (2 * m + 2) * n) ∧
  D.NoInternalMatch m n k ω₀
end TangleDatum
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Function Topology GraphMinor.Surface

variable {S : Type} [TopologicalSpace S] {α α' : Type}
namespace QuasiOrder
def map (Ω : QuasiOrder α) (i : α → α') (hi : Injective i) : QuasiOrder α' where
  E := i '' Ω.E
  le a b := ∃ x y, a = i x ∧ b = i y ∧ Ω.le x y
  refl := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, x, rfl, rfl, Ω.refl x hx⟩
  trans := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ ⟨a, b, h₁, h₂, h⟩ ⟨c, d, h₃, h₄, h'⟩
    obtain rfl := hi h₁
    obtain rfl := hi h₂
    obtain rfl := hi h₃
    obtain rfl := hi h₄
    exact ⟨_, _, rfl, rfl, Ω.trans _ hx _ hy _ hz h h'⟩
def comap (Ω : QuasiOrder α') (i : α → α') : QuasiOrder α where
  E := i ⁻¹' Ω.E
  le x y := Ω.le (i x) (i y)
  refl x hx := Ω.refl _ hx
  trans x hx y hy z hz := Ω.trans _ hx _ hy _ hz
theorem map_isWQO {Ω : QuasiOrder α} {i : α → α'} (hi : Injective i) (h : Ω.IsWQO) :
    (Ω.map i hi).IsWQO := by
  intro f hf
  choose g hg hgf using hf
  obtain ⟨a, b, hab, hle⟩ := h g hg
  exact ⟨a, b, hab, g a, g b, (hgf a).symm, (hgf b).symm, hle⟩
theorem comap_isWQO {Ω : QuasiOrder α'} {i : α → α'} (h : Ω.IsWQO) : (Ω.comap i).IsWQO :=
  fun f hf ↦ h (i ∘ f) hf
theorem comap_map (Ω : QuasiOrder α) {i : α → α'} (hi : Injective i) :
    (Ω.map i hi).comap i = Ω := by
  have hE : ((Ω.map i hi).comap i).E = Ω.E := preimage_image_eq _ hi
  have hle : ((Ω.map i hi).comap i).le = Ω.le := by
    funext x y
    refine propext ⟨?_, fun h ↦ ⟨x, y, rfl, rfl, h⟩⟩
    rintro ⟨a, b, h₁, h₂, h⟩
    rw [hi h₁, hi h₂]
    exact h
  cases h : (Ω.map i hi).comap i
  cases Ω
  simp only [h, mk.injEq] at hE hle ⊢
  exact ⟨hE, hle⟩
theorem comap_subIdeal {Ω' : QuasiOrder α'} {Ω : QuasiOrder α} {i : α → α'} (hi : Injective i)
    (h : Ω'.IsSubIdeal (Ω.map i hi)) : (Ω'.comap i).IsSubIdeal Ω where
  E_subset x hx := by
    obtain ⟨y, hy, hxy⟩ := h.E_subset hx
    rwa [← hi hxy]
  downward_closed x' hx' x hx hle :=
    h.downward_closed _ hx' _ (mem_image_of_mem _ hx) ⟨x, x', rfl, rfl, hle⟩
  le_iff x₁ hx₁ x₂ hx₂ := by
    refine (h.le_iff _ hx₁ _ hx₂).trans ⟨?_, fun h' ↦ ⟨_, _, rfl, rfl, h'⟩⟩
    rintro ⟨a, b, h₁, h₂, h'⟩
    rw [hi h₁, hi h₂]
    exact h'
theorem comap_E_ne {Ω' : QuasiOrder α'} {Ω : QuasiOrder α} {i : α → α'} (hi : Injective i)
    (h : Ω'.IsSubIdeal (Ω.map i hi)) (hne : Ω'.E ≠ (Ω.map i hi).E) : (Ω'.comap i).E ≠ Ω.E := by
  intro hE
  refine hne (Subset.antisymm h.E_subset ?_)
  rintro _ ⟨x, hx, rfl⟩
  rw [← hE] at hx
  exact hx
end QuasiOrder
structure LabelMap (χ : ColourScheme S α) (χ' : ColourScheme S α') where
  hΦ : χ'.Φ = χ.Φ
  f2 : α → α'
  f3 : α → α'
  fS : Set S → α → α'
  map_2 : ∀ x ∈ χ.Ω2.E, f2 x ∈ χ'.Ω2.E
  map_3 : ∀ x ∈ χ.Ω3.E, f3 x ∈ χ'.Ω3.E
  map_S : ∀ s ∈ χ.Φ.sides, ∀ x ∈ (χ.ΩS s).E, fS s x ∈ (χ'.ΩS s).E
  le_2 : ∀ x ∈ χ.Ω2.E, ∀ y ∈ χ.Ω2.E, χ'.Ω2.le (f2 x) (f2 y) → χ.Ω2.le x y
  le_3 : ∀ x ∈ χ.Ω3.E, ∀ y ∈ χ.Ω3.E, χ'.Ω3.le (f3 x) (f3 y) → χ.Ω3.le x y
  le_S : ∀ s ∈ χ.Φ.sides, ∀ x ∈ (χ.ΩS s).E, ∀ y ∈ (χ.ΩS s).E,
    (χ'.ΩS s).le (fS s x) (fS s y) → (χ.ΩS s).le x y
namespace LabelMap
variable {χ : ColourScheme S α} {χ' : ColourScheme S α'}
open Classical in
noncomputable def col (m : LabelMap χ χ') (P : ColouredPainting χ) (e : Set S) : α' :=
  if Painting.IsInternal e then
    (if (tilde e).ncard = 2 then m.f2 (P.φ e) else m.f3 (P.φ e))
  else if h : ∃ s ∈ χ.Φ.sides, BordersSide e s then m.fS h.choose (P.φ e) else m.f2 (P.φ e)
theorem col_two (m : LabelMap χ χ') (P : ColouredPainting χ) {e : Set S}
    (hi : Painting.IsInternal e) (h2 : (tilde e).ncard = 2) : m.col P e = m.f2 (P.φ e) := by
  simp [col, hi, h2]
theorem col_three (m : LabelMap χ χ') (P : ColouredPainting χ) {e : Set S}
    (hi : Painting.IsInternal e) (h3 : (tilde e).ncard = 3) : m.col P e = m.f3 (P.φ e) := by
  simp [col, hi, h3]
theorem not_internal {e s : Set S} (h : BordersSide e s) : ¬ Painting.IsInternal e := by
  obtain ⟨x, hx, hb⟩ := h.1
  exact fun hi ↦ disjoint_left.mp hi hx hb
theorem col_border (m : LabelMap χ χ') (P : ColouredPainting χ) {e s : Set S} (he : e ∈ P.Γ.E)
    (hs : s ∈ χ.Φ.sides) (hb : BordersSide e s) : m.col P e = m.fS s (P.φ e) := by
  classical
  have hex : ∃ s ∈ χ.Φ.sides, BordersSide e s := ⟨s, hs, hb⟩
  have hspec := hex.choose_spec
  obtain ⟨x, hx⟩ : e.Nonempty := he.2.2.1.nonempty
  have hsame : hex.choose = s := GM11.arcComponent_eq hspec.1 hs (hspec.2.2 hx) (hb.2 hx)
  rw [col, if_neg (not_internal hb), dif_pos hex, hsame]
noncomputable def map (m : LabelMap χ χ') (P : ColouredPainting χ) : ColouredPainting χ' where
  Γ := P.Γ
  φ := m.col P
  fits := by
    rw [m.hΦ]
    exact P.fits
  internal_2_mem e he hi h2 := by
    rw [m.col_two P hi h2]
    exact m.map_2 _ (P.internal_2_mem e he hi h2)
  internal_3_mem e he hi h3 := by
    rw [m.col_three P hi h3]
    exact m.map_3 _ (P.internal_3_mem e he hi h3)
  border_mem e he s hs hb := by
    rw [m.hΦ] at hs
    rw [m.col_border P he hs hb]
    exact m.map_S s hs _ (P.border_mem e he s hs hb)
theorem isInternal_of_linear {Γ Γ' : Painting S} {σv : S → Set S} {σe : Set S → Set S}
    (h : IsLinearInflation Γ Γ' σv σe) {e : Set S} (he : e ∈ Γ.E) (hi : Painting.IsInternal e) :
    Painting.IsInternal (σe e) := by
  rw [Painting.IsInternal, disjoint_left]
  intro x hx hb
  obtain ⟨Θ, hΘ, hxΘ⟩ : ∃ Θ ∈ cuffs S, x ∈ Θ := ⟨_, ⟨x, hb, rfl⟩, mem_connectedComponentIn hb⟩
  obtain ⟨y, hy, hyΘ⟩ := (h.borders_iff e he Θ hΘ).2 ⟨x, hx, hxΘ⟩
  obtain ⟨z, hz, rfl⟩ := hΘ
  exact disjoint_left.mp hi hy (connectedComponentIn_subset _ _ hyΘ)
theorem of_map (m : LabelMap χ χ') {P P' : ColouredPainting χ} {σv : S → Set S}
    {σe : Set S → Set S} (h : IsColouredLinearInflation χ' (m.map P) (m.map P') σv σe) :
    IsColouredLinearInflation χ P P' σv σe := by
  have hinf : IsInflation P.Γ P'.Γ σv σe := h.isInflation
  have hlin : IsLinearInflation P.Γ P'.Γ σv σe := h.isLinear
  have hresp : RespectsFrame χ.Φ P.Γ σe := by
    have := h.respects
    rwa [m.hΦ] at this
  refine ⟨⟨hinf, hresp, ?_, ?_, ?_⟩, hlin⟩
  · intro e he hi h2
    have hi' := isInternal_of_linear hlin he hi
    have h2' : (tilde (σe e)).ncard = 2 := (hinf.edge_size e he).trans h2
    have hm' := hinf.edge_mem e he
    have hle : χ'.Ω2.le (m.col P e) (m.col P' (σe e)) := h.le_internal_2 e he hi h2
    rw [m.col_two P hi h2, m.col_two P' hi' h2'] at hle
    exact m.le_2 _ (P.internal_2_mem e he hi h2) _ (P'.internal_2_mem _ hm' hi' h2') hle
  · intro e he hi h3
    have hi' := isInternal_of_linear hlin he hi
    have h3' : (tilde (σe e)).ncard = 3 := (hinf.edge_size e he).trans h3
    have hm' := hinf.edge_mem e he
    have hle : χ'.Ω3.le (m.col P e) (m.col P' (σe e)) := h.le_internal_3 e he hi h3
    rw [m.col_three P hi h3, m.col_three P' hi' h3'] at hle
    exact m.le_3 _ (P.internal_3_mem e he hi h3) _ (P'.internal_3_mem _ hm' hi' h3') hle
  · intro e he s hs hb
    have hm' := hinf.edge_mem e he
    obtain ⟨hb', hiff⟩ := hresp e he hb.1
    have hb₂ : BordersSide (σe e) s := ⟨hb', (hiff s hs).1 hb.2⟩
    have hle : (χ'.ΩS s).le (m.col P e) (m.col P' (σe e)) :=
      h.le_border e he s (by rw [m.hΦ]; exact hs) hb
    rw [m.col_border P he hs hb, m.col_border P' hm' hs hb₂] at hle
    exact m.le_S s hs _ (P.border_mem e he s hs hb) _ (P'.border_mem _ hm' s hs hb₂) hle
theorem isBadSequence (m : LabelMap χ χ') {P : ℕ → ColouredPainting χ} (h : IsBadSequence χ P) :
    IsBadSequence χ' fun i ↦ m.map (P i) :=
  fun i j hij ⟨σv, σe, hσ⟩ ↦ h i j hij ⟨σv, σe, m.of_map hσ⟩
theorem isBad (m : LabelMap χ χ') (h : χ.IsBad) : χ'.IsBad := by
  obtain ⟨P, hP⟩ := h
  exact ⟨_, m.isBadSequence hP⟩
theorem isOrientedlyBad (m : LabelMap χ χ') (h : χ.IsOrientedlyBad) : χ'.IsOrientedlyBad := by
  obtain ⟨P, hP, hsim⟩ := h
  exact ⟨_, m.isBadSequence hP, hsim⟩
end LabelMap
def ColourScheme.lift (χ : ColourScheme S α) : ColourScheme S (Option α × ℕ) where
  isSurface := χ.isSurface
  connected := χ.connected
  Φ := χ.Φ
  Ω2 := χ.Ω2.map (fun x ↦ (some x, 0)) fun _ _ h ↦ by simpa using h
  Ω3 := χ.Ω3.map (fun x ↦ (some x, 0)) fun _ _ h ↦ by simpa using h
  ΩS s := (χ.ΩS s).map (fun x ↦ (some x, 0)) fun _ _ h ↦ by simpa using h
  shortElem s := (some (χ.shortElem s), 0)
  isWQO_2 := QuasiOrder.map_isWQO _ χ.isWQO_2
  isWQO_3 := QuasiOrder.map_isWQO _ χ.isWQO_3
  isWQO_S s hs := QuasiOrder.map_isWQO _ (χ.isWQO_S s hs)
  short_singleton s hs := by
    change (fun x ↦ (some x, 0)) '' (χ.ΩS s).E = _
    rw [χ.short_singleton s hs, image_singleton]
def ColourScheme.liftMap (χ : ColourScheme S α) : LabelMap χ χ.lift where
  hΦ := rfl
  f2 x := (some x, 0)
  f3 x := (some x, 0)
  fS _ x := (some x, 0)
  map_2 _ hx := mem_image_of_mem _ hx
  map_3 _ hx := mem_image_of_mem _ hx
  map_S _ _ _ hx := mem_image_of_mem _ hx
  le_2 _ _ _ _ := by
    rintro ⟨a, b, h₁, h₂, h⟩
    simp only [Prod.mk.injEq, Option.some.injEq, and_true] at h₁ h₂
    rwa [h₁, h₂]
  le_3 _ _ _ _ := by
    rintro ⟨a, b, h₁, h₂, h⟩
    simp only [Prod.mk.injEq, Option.some.injEq, and_true] at h₁ h₂
    rwa [h₁, h₂]
  le_S _ _ _ _ _ _ := by
    rintro ⟨a, b, h₁, h₂, h⟩
    simp only [Prod.mk.injEq, Option.some.injEq, and_true] at h₁ h₂
    rwa [h₁, h₂]
section Disjoint
variable {β : Type} (e : β × ℕ ≃ β)
def tagged (n : ℕ) (x : β) : β := e (x, n)
theorem tagged_injective (n : ℕ) : Injective (tagged e n) := fun _ _ h ↦ by
  simpa [tagged] using h
theorem tagged_ne {n m : ℕ} (hnm : n ≠ m) (x y : β) : tagged e n x ≠ tagged e m y := fun h ↦ by
  have := e.injective h
  simp only [Prod.mk.injEq] at this
  exact hnm this.2
def untag (y : β) : β := (e.symm y).1
theorem untag_tagged (n : ℕ) (x : β) : untag e (tagged e n x) = x := by
  simp [untag, tagged]
theorem disjoint_map (Ω Ω' : QuasiOrder β) {n m : ℕ} (hnm : n ≠ m) :
    Disjoint (Ω.map (tagged e n) (tagged_injective e n)).E
      (Ω'.map (tagged e m) (tagged_injective e m)).E := by
  rw [disjoint_left]
  rintro _ ⟨x, -, rfl⟩ ⟨y, -, h⟩
  exact tagged_ne e hnm x y h.symm
variable {S' : Type} [TopologicalSpace S']
noncomputable def ColourScheme.pull (χ' : ColourScheme S' β) (t : Set S' → ℕ) (L : Set S' → Prop) :
    ColourScheme S' β where
  isSurface := χ'.isSurface
  connected := χ'.connected
  Φ := χ'.Φ
  Ω2 := χ'.Ω2.comap (tagged e 0)
  Ω3 := χ'.Ω3.comap (tagged e 1)
  ΩS s := open Classical in if L s ∧ s ∈ χ'.Φ.longSides then (χ'.ΩS s).comap (tagged e (t s)) else χ'.ΩS s
  shortElem := χ'.shortElem
  isWQO_2 := QuasiOrder.comap_isWQO χ'.isWQO_2
  isWQO_3 := QuasiOrder.comap_isWQO χ'.isWQO_3
  isWQO_S s hs := by
    by_cases h : L s ∧ s ∈ χ'.Φ.longSides
    · simpa only [if_pos h] using QuasiOrder.comap_isWQO (χ'.isWQO_S s hs)
    · simpa only [if_neg h] using χ'.isWQO_S s hs
  short_singleton s hs := by
    have h : ¬ (L s ∧ s ∈ χ'.Φ.longSides) := fun h ↦ hs.2 h.2.2
    simpa only [if_neg h] using χ'.short_singleton s hs
theorem tagged_untag {Ω : QuasiOrder β} {n : ℕ} {y : β}
    (hy : y ∈ (Ω.map (tagged e n) (tagged_injective e n)).E) : tagged e n (untag e y) = y := by
  obtain ⟨x, -, rfl⟩ := hy
  rw [untag_tagged]
noncomputable def ColourScheme.pullMap (χ' : ColourScheme S' β) (t : Set S' → ℕ) (L : Set S' → Prop)
    (h2 : ∀ y ∈ χ'.Ω2.E, tagged e 0 (untag e y) = y)
    (h3 : ∀ y ∈ χ'.Ω3.E, tagged e 1 (untag e y) = y)
    (hS : ∀ s, L s → s ∈ χ'.Φ.longSides → ∀ y ∈ (χ'.ΩS s).E, tagged e (t s) (untag e y) = y) :
    open Classical in LabelMap χ' (χ'.pull e t L) where
  hΦ := rfl
  f2 := untag e
  f3 := untag e
  fS s := open Classical in if L s ∧ s ∈ χ'.Φ.longSides then untag e else id
  map_2 x hx := by
    change tagged e 0 (untag e x) ∈ χ'.Ω2.E
    rwa [h2 x hx]
  map_3 x hx := by
    change tagged e 1 (untag e x) ∈ χ'.Ω3.E
    rwa [h3 x hx]
  map_S s hs x hx := by
    by_cases h : L s ∧ s ∈ χ'.Φ.longSides
    · simp only [ColourScheme.pull, if_pos h]
      change tagged e (t s) (untag e x) ∈ (χ'.ΩS s).E
      rwa [hS s h.1 h.2 x hx]
    · simp only [ColourScheme.pull, if_neg h]
      exact hx
  le_2 x hx y hy hle := by
    change χ'.Ω2.le (tagged e 0 (untag e x)) (tagged e 0 (untag e y)) at hle
    rwa [h2 x hx, h2 y hy] at hle
  le_3 x hx y hy hle := by
    change χ'.Ω3.le (tagged e 1 (untag e x)) (tagged e 1 (untag e y)) at hle
    rwa [h3 x hx, h3 y hy] at hle
  le_S s hs x hx y hy hle := by
    by_cases h : L s ∧ s ∈ χ'.Φ.longSides
    · simp only [ColourScheme.pull, if_pos h] at hle
      change (χ'.ΩS s).le (tagged e (t s) (untag e x)) (tagged e (t s) (untag e y)) at hle
      rwa [hS s h.1 h.2 x hx, hS s h.1 h.2 y hy] at hle
    · simp only [ColourScheme.pull, if_neg h] at hle
      exact hle
variable {S₀ : Type} [TopologicalSpace S₀]
def ColourScheme.tag (χ : ColourScheme S₀ β) (t : Set S₀ → ℕ) : ColourScheme S₀ β where
  isSurface := χ.isSurface
  connected := χ.connected
  Φ := χ.Φ
  Ω2 := χ.Ω2.map (tagged e 0) (tagged_injective e 0)
  Ω3 := χ.Ω3.map (tagged e 1) (tagged_injective e 1)
  ΩS s := (χ.ΩS s).map (tagged e (2 + t s)) (tagged_injective e _)
  shortElem s := tagged e (2 + t s) (χ.shortElem s)
  isWQO_2 := QuasiOrder.map_isWQO _ χ.isWQO_2
  isWQO_3 := QuasiOrder.map_isWQO _ χ.isWQO_3
  isWQO_S s hs := QuasiOrder.map_isWQO _ (χ.isWQO_S s hs)
  short_singleton s hs := by
    change tagged e (2 + t s) '' (χ.ΩS s).E = _
    rw [χ.short_singleton s hs, image_singleton]
def ColourScheme.tagMap (χ : ColourScheme S₀ β) (t : Set S₀ → ℕ) : LabelMap χ (χ.tag e t) where
  hΦ := rfl
  f2 := tagged e 0
  f3 := tagged e 1
  fS s := tagged e (2 + t s)
  map_2 _ hx := mem_image_of_mem _ hx
  map_3 _ hx := mem_image_of_mem _ hx
  map_S _ _ _ hx := mem_image_of_mem _ hx
  le_2 _ _ _ _ := by
    rintro ⟨a, b, h₁, h₂, h⟩
    rwa [tagged_injective e 0 h₁, tagged_injective e 0 h₂]
  le_3 _ _ _ _ := by
    rintro ⟨a, b, h₁, h₂, h⟩
    rwa [tagged_injective e 1 h₁, tagged_injective e 1 h₂]
  le_S s _ _ _ _ _ := by
    rintro ⟨a, b, h₁, h₂, h⟩
    rwa [tagged_injective e (2 + t s) h₁, tagged_injective e (2 + t s) h₂]
theorem ColourScheme.tag_disjoint (χ : ColourScheme S₀ β) {t : Set S₀ → ℕ}
    (ht : InjOn t χ.Φ.sides) : (χ.tag e t).IsDisjoint where
  disj_2_3 := disjoint_map e _ _ (by omega)
  disj_2_S _ _ := disjoint_map e _ _ (by omega)
  disj_3_S _ _ := disjoint_map e _ _ (by omega)
  disj_S_S s₁ h₁ s₂ h₂ hne := disjoint_map e _ _ fun h ↦ hne (ht h₁ h₂ (by omega))
variable {Shat Shat₀ : Type} [TopologicalSpace Shat] [TopologicalSpace Shat₀]
theorem ColourScheme.tag_S2 {χ : ColourScheme S₀ β} (t : Set S₀ → ℕ)
    {cap : IsCappedSurface S₀ Shat₀} (h : ConditionS2 χ cap) : ConditionS2 (χ.tag e t) cap := by
  classical
  rintro S' Shat' _ _ χ' hcap hhom h3 h2 hstrict hb
  have h3E : ∀ y ∈ χ'.Ω3.E, tagged e 1 (untag e y) = y := fun y hy ↦ tagged_untag e (h3.E_subset hy)
  have h2E : ∀ y ∈ χ'.Ω2.E, tagged e 0 (untag e y) = y := fun y hy ↦ tagged_untag e (h2.E_subset hy)
  refine h S' Shat' (χ'.pull e (fun _ ↦ 0) (fun _ ↦ False)) hcap hhom
    (QuasiOrder.comap_subIdeal (tagged_injective e 1) h3) (QuasiOrder.comap_subIdeal (tagged_injective e 0) h2) ?_
    ((χ'.pullMap e _ _ h2E h3E fun _ h ↦ h.elim).isOrientedlyBad hb)
  rcases hstrict with hs | hs
  · exact Or.inl ⟨QuasiOrder.comap_subIdeal (tagged_injective e 1) h3, QuasiOrder.comap_E_ne (tagged_injective e 1) h3 hs.2⟩
  · exact Or.inr ⟨QuasiOrder.comap_subIdeal (tagged_injective e 0) h2, QuasiOrder.comap_E_ne (tagged_injective e 0) h2 hs.2⟩
theorem ColourScheme.tag_S3 {χ : ColourScheme S₀ β} (t : Set S₀ → ℕ)
    {cap : IsCappedSurface S₀ Shat₀} (h : ConditionS3 χ cap) : ConditionS3 (χ.tag e t) cap := by
  classical
  rintro S' Shat' _ _ χ' hcap hhom h2 h3 hlt hb
  have h3E : ∀ y ∈ χ'.Ω3.E, tagged e 1 (untag e y) = y := fun y hy ↦ by
    rw [h3] at hy
    exact tagged_untag e hy
  have h2E : ∀ y ∈ χ'.Ω2.E, tagged e 0 (untag e y) = y := fun y hy ↦ by
    rw [h2] at hy
    exact tagged_untag e hy
  refine h S' Shat' (χ'.pull e (fun _ ↦ 0) (fun _ ↦ False)) hcap hhom ?_ ?_ hlt
    ((χ'.pullMap e _ _ h2E h3E fun _ h ↦ h.elim).isOrientedlyBad hb)
  · change χ'.Ω2.comap (tagged e 0) = _
    rw [h2]
    exact QuasiOrder.comap_map _ (tagged_injective e 0)
  · change χ'.Ω3.comap (tagged e 1) = _
    rw [h3]
    exact QuasiOrder.comap_map _ (tagged_injective e 1)
theorem ColourScheme.tag_S4 {χ : ColourScheme S₀ β} (t : Set S₀ → ℕ) (h : ConditionS4 χ) :
    ConditionS4 (χ.tag e t) := by
  classical
  rintro S' _ χ' ⟨hhom, h2, h3, f, hf, hsub, hstrict, hshort⟩ hb
  have h3E : ∀ y ∈ χ'.Ω3.E, tagged e 1 (untag e y) = y := fun y hy ↦ by
    rw [h3] at hy
    exact tagged_untag e hy
  have h2E : ∀ y ∈ χ'.Ω2.E, tagged e 0 (untag e y) = y := fun y hy ↦ by
    rw [h2] at hy
    exact tagged_untag e hy
  let t' : Set S' → ℕ := fun R ↦ 2 + t (f R)
  have hSE : ∀ R, True → R ∈ χ'.Φ.longSides → ∀ y ∈ (χ'.ΩS R).E, tagged e (t' R) (untag e y) = y :=
    fun R _ hR y hy ↦ tagged_untag e ((hsub R hR).E_subset hy)
  have hpull : ∀ R ∈ χ'.Φ.longSides, ((χ'.pull e t' fun _ ↦ True).ΩS R) =
      (χ'.ΩS R).comap (tagged e (t' R)) := fun R hR ↦ by
    simp only [ColourScheme.pull, true_and, if_pos hR]
  refine h S' (χ'.pull e t' fun _ ↦ True) ⟨hhom, ?_, ?_, f, hf, ?_, ?_, ?_⟩
    ((χ'.pullMap e t' _ h2E h3E hSE).isOrientedlyBad hb)
  · change χ'.Ω2.comap (tagged e 0) = _
    rw [h2]
    exact QuasiOrder.comap_map _ (tagged_injective e 0)
  · change χ'.Ω3.comap (tagged e 1) = _
    rw [h3]
    exact QuasiOrder.comap_map _ (tagged_injective e 1)
  · intro R hR
    rw [hpull R hR]
    exact QuasiOrder.comap_subIdeal (tagged_injective e _) (hsub R hR)
  · intro R₁ h₁ R₂ h₂ hne hff
    rw [hpull R₁ h₁]
    exact ⟨QuasiOrder.comap_subIdeal (tagged_injective e _) (hsub R₁ h₁),
      QuasiOrder.comap_E_ne (tagged_injective e _) (hsub R₁ h₁) (hstrict R₁ h₁ R₂ h₂ hne hff).2⟩
  · intro hall
    refine hshort fun s hs ↦ ?_
    obtain ⟨R, hR, hfR, hE⟩ := hall s hs
    refine ⟨R, hR, hfR, ?_⟩
    rw [hpull R hR] at hE
    subst hfR
    by_contra hne
    exact QuasiOrder.comap_E_ne (tagged_injective e _) (hsub R hR) hne hE
theorem ColourScheme.exists_disjoint [Infinite β] (χ : ColourScheme S₀ β)
    (cap : IsCappedSurface S₀ Shat₀) (h2 : ConditionS2 χ cap) (h3 : ConditionS3 χ cap)
    (h4 : ConditionS4 χ) (hb : χ.IsOrientedlyBad) :
    ∃ χ' : ColourScheme S₀ β, χ'.IsDisjoint ∧ ConditionS2 χ' cap ∧ ConditionS3 χ' cap ∧
      ConditionS4 χ' ∧ χ'.IsOrientedlyBad := by
  obtain ⟨e⟩ : Nonempty (β × ℕ ≃ β) := by
    rw [← Cardinal.eq]
    simp [Cardinal.mul_aleph0_eq (Cardinal.aleph0_le_mk β)]
  obtain ⟨t, ht⟩ := Set.countable_iff_exists_injOn.mp χ.Φ.finite_sides.countable
  exact ⟨χ.tag e t, χ.tag_disjoint e ht, ColourScheme.tag_S2 e t h2, ColourScheme.tag_S3 e t h3,
    ColourScheme.tag_S4 e t h4, (χ.tagMap e t).isOrientedlyBad hb⟩
end Disjoint
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Function Topology GraphMinor.Surface

variable {S : Type} [TopologicalSpace S] {α : Type}
theorem exists_angle {z : Circle} (hz : z ≠ 1) :
    ∃ s : ℝ, 0 < s ∧ s < 2 * Real.pi ∧ z = Circle.exp s := by
  have harg : Circle.exp (Complex.arg z) = z := Circle.exp_arg z
  have h0 : Complex.arg z ≠ 0 := fun h ↦ hz (by rw [← harg, h, Circle.exp_zero])
  have hlo := Complex.neg_pi_lt_arg (z : ℂ)
  have hhi := Complex.arg_le_pi (z : ℂ)
  have hpi := Real.pi_pos
  rcases lt_or_gt_of_ne h0 with h | h
  · refine ⟨Complex.arg z + 2 * Real.pi, by linarith, by linarith, ?_⟩
    rw [Circle.exp_add, Circle.exp_two_pi, mul_one, harg]
  · exact ⟨Complex.arg z, h, by linarith, harg.symm⟩
theorem circleCyclic_or {a b c : Circle} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    CircleCyclic a b c ∨ CircleCyclic a c b := by
  obtain ⟨s, hs0, hs1, hs⟩ := exists_angle (z := a⁻¹ * b) (fun h ↦ hab (by
    rw [inv_mul_eq_one] at h
    exact h))
  obtain ⟨t, ht0, ht1, ht⟩ := exists_angle (z := a⁻¹ * c) (fun h ↦ hac (by
    rw [inv_mul_eq_one] at h
    exact h))
  have hb : b = a * Circle.exp s := by rw [← hs]; simp
  have hc : c = a * Circle.exp t := by rw [← ht]; simp
  rcases lt_trichotomy s t with h | h | h
  · exact Or.inl ⟨s, t, hs0, h, ht1, hb, hc⟩
  · exact absurd (by rw [hb, hc, h]) hbc
  · exact Or.inr ⟨t, s, ht0, h, hs1, hc, hb⟩
theorem SurfaceOrientation.pos_or (ω : SurfaceOrientation S) {Δ : Set S} (hΔ : IsClosedDisc Δ)
    {a b c : S} (ha : a ∈ discBd Δ) (hb : b ∈ discBd Δ) (hc : c ∈ discBd Δ) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : ω.pos Δ a b c ∨ ω.pos Δ a c b := by
  obtain ⟨φ, -, hinj, hrange, hφ⟩ := ω.isDirection Δ hΔ
  rw [← hrange] at ha hb hc
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  obtain ⟨c, rfl⟩ := hc
  have hab' : a ≠ b := fun h ↦ hab (by rw [h])
  have hac' : a ≠ c := fun h ↦ hac (by rw [h])
  have hbc' : b ≠ c := fun h ↦ hbc (by rw [h])
  rcases circleCyclic_or hab' hac' hbc' with h | h
  · exact Or.inl ((hφ a b c hab' hbc' hac').2 h)
  · exact Or.inr ((hφ a c b hac' hbc'.symm hab').2 h)
namespace QuasiOrder
def liftTrue (Ω : QuasiOrder α) : QuasiOrder (α × Bool) where
  E := {p | p.1 ∈ Ω.E ∧ p.2 = true}
  le x y := Ω.le x.1 y.1 ∧ x.2 = y.2
  refl x hx := ⟨Ω.refl _ hx.1, rfl⟩
  trans x hx y hy z hz h₁ h₂ :=
    ⟨Ω.trans _ hx.1 _ hy.1 _ hz.1 h₁.1 h₂.1, h₁.2.trans h₂.2⟩
def prodBool (Ω : QuasiOrder α) : QuasiOrder (α × Bool) where
  E := {p | p.1 ∈ Ω.E}
  le x y := Ω.le x.1 y.1 ∧ x.2 = y.2
  refl x hx := ⟨Ω.refl _ hx, rfl⟩
  trans x hx y hy z hz h₁ h₂ := ⟨Ω.trans _ hx _ hy _ hz h₁.1 h₂.1, h₁.2.trans h₂.2⟩
theorem liftTrue_isWQO {Ω : QuasiOrder α} (h : Ω.IsWQO) : Ω.liftTrue.IsWQO := fun f hf ↦ by
  obtain ⟨i, j, hij, hle⟩ := h (fun n ↦ (f n).1) fun n ↦ (hf n).1
  exact ⟨i, j, hij, hle, (hf i).2.trans (hf j).2.symm⟩
theorem prodBool_isWQO {Ω : QuasiOrder α} (h : Ω.IsWQO) : Ω.prodBool.IsWQO := fun f hf ↦ by
  classical
  have key : ∀ b : Bool, {n | (f n).2 = b}.Infinite → ∃ i j, i < j ∧ Ω.prodBool.le (f i) (f j) := by
    intro b hb
    haveI : Infinite {n | (f n).2 = b} := hb.to_subtype
    let g := Nat.orderEmbeddingOfSet {n | (f n).2 = b}
    have hg : ∀ n, (f (g n)).2 = b := fun n ↦ by
      have := mem_range_self (f := g) n
      rwa [Nat.orderEmbeddingOfSet_range] at this
    obtain ⟨i, j, hij, hle⟩ := h (fun n ↦ (f (g n)).1) fun n ↦ hf (g n)
    exact ⟨g i, g j, g.strictMono hij, hle, (hg i).trans (hg j).symm⟩
  by_cases hT : {n | (f n).2 = true}.Infinite
  · exact key true hT
  · refine key false ?_
    intro hF
    have huniv : ({n | (f n).2 = true} ∪ {n | (f n).2 = false}) = univ := by
      ext n
      cases hb : (f n).2 <;> simp [hb]
    exact Set.infinite_univ (huniv ▸ (Set.not_infinite.1 hT).union hF)
end QuasiOrder
def ColourScheme.orient (χ : ColourScheme S α) : ColourScheme S (α × Bool) where
  isSurface := χ.isSurface
  connected := χ.connected
  Φ := χ.Φ
  Ω2 := χ.Ω2.liftTrue
  Ω3 := χ.Ω3.prodBool
  ΩS s := (χ.ΩS s).liftTrue
  shortElem s := (χ.shortElem s, true)
  isWQO_2 := QuasiOrder.liftTrue_isWQO χ.isWQO_2
  isWQO_3 := QuasiOrder.prodBool_isWQO χ.isWQO_3
  isWQO_S s hs := QuasiOrder.liftTrue_isWQO (χ.isWQO_S s hs)
  short_singleton s hs := by
    ext ⟨x, b⟩
    have := χ.short_singleton s hs
    simp only [QuasiOrder.liftTrue, mem_setOf_eq, mem_singleton_iff, Prod.mk.injEq, this]
def swapTail : List S → List S
  | [a, b, c] => [a, c, b]
  | l => l
theorem swapTail_perm (l : List S) : (swapTail l).Perm l := by
  match l with
  | [] => exact List.Perm.refl _
  | [_] => exact List.Perm.refl _
  | [_, _] => exact List.Perm.refl _
  | [_, _, _] => exact List.Perm.cons _ (List.Perm.swap _ _ _)
  | _ :: _ :: _ :: _ :: _ => exact List.Perm.refl _
theorem swapTail_head (l : List S) : (swapTail l).head? = l.head? := by
  match l with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl
  | _ :: _ :: _ :: _ :: _ => rfl
open Classical in
noncomputable def Painting.swapOn (Γ : Painting S) (B : Set S → Prop) : Painting S where
  U := Γ.U
  V := Γ.V
  γ e := if B e then swapTail (Γ.γ e) else Γ.γ e
  isClosed_U := Γ.isClosed_U
  V_subset := Γ.V_subset
  finite_V := Γ.finite_V
  bd_subset := Γ.bd_subset
  finite_edges := Γ.finite_edges
  edge_shape := Γ.edge_shape
  γ_nodup e he := by
    split_ifs
    · exact (swapTail_perm _).nodup_iff.2 (Γ.γ_nodup e he)
    · exact Γ.γ_nodup e he
  γ_set e he := by
    rw [← Γ.γ_set e he]
    split_ifs
    · ext v
      exact (swapTail_perm _).mem_iff
    · rfl
  border_edge := Γ.border_edge
theorem Painting.length_γ (Γ : Painting S) {e : Set S} (he : e ∈ Γ.E) :
    (Γ.γ e).length = (tilde e).ncard := by
  classical
  rw [← Γ.γ_set e he]
  have : {v | v ∈ Γ.γ e} = ((Γ.γ e).toFinset : Set S) := by
    ext v
    simp
  rw [this, ncard_coe_finset, List.toFinset_card_of_nodup (Γ.γ_nodup e he)]
theorem Painting.exists_three (Γ : Painting S) {e : Set S} (he : e ∈ Γ.E)
    (h3 : (tilde e).ncard = 3) : ∃ a b c, Γ.γ e = [a, b, c] := by
  have hlen := Γ.length_γ he
  rw [h3] at hlen
  match hl : Γ.γ e, hlen with
  | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
theorem Painting.ncard_of_border (Γ : Painting S) {e : Set S} (he : e ∈ Γ.E)
    (hb : Painting.IsBorder e) : (tilde e).ncard = 2 :=
  (Γ.border_edge e he hb).1
open Classical in
noncomputable def ColouredPainting.orient {χ : ColourScheme S α} (P : ColouredPainting χ)
    (B : Set S → Prop) (hB : ∀ e, B e → (tilde e).ncard = 3) : ColouredPainting χ.orient where
  Γ := P.Γ.swapOn B
  φ e := (P.φ e, decide (¬ B e))
  fits :=
    { V_subset := P.fits.V_subset
      short_sides := P.fits.short_sides
      border_dir := fun e he hb s hs hes ↦ by
        have h := P.fits.border_dir e he hb s hs hes
        have hnB : ¬ B e := fun h' ↦ by
          have h2 := P.Γ.ncard_of_border he hb
          have h3 := hB e h'
          omega
        have hγ : (P.Γ.swapOn B).γ e = P.Γ.γ e := by simp [Painting.swapOn, hnB]
        change DirAgrees s (χ.Φ.γ s) e _
        rw [hγ]
        exact h
      internally_three_connected := P.fits.internally_three_connected
      size_three_region := P.fits.size_three_region }
  internal_2_mem e he hi h2 := by
    have hnB : ¬ B e := fun h' ↦ by
      have h3 := hB e h'
      omega
    exact ⟨P.internal_2_mem e he hi h2, by simpa using hnB⟩
  internal_3_mem e he hi h3 := P.internal_3_mem e he hi h3
  border_mem e he s hs hes := by
    have hnB : ¬ B e := fun h' ↦ by
      have h2 := P.Γ.ncard_of_border he hes.1
      have h3 := hB e h'
      omega
    exact ⟨P.border_mem e he s hs hes, by simpa using hnB⟩
theorem IsColouredLinearInflation.of_orient {χ : ColourScheme S α} {P P' : ColouredPainting χ}
    {B B' : Set S → Prop} {hB : ∀ e, B e → (tilde e).ncard = 3}
    {hB' : ∀ e, B' e → (tilde e).ncard = 3} {σv : S → Set S} {σe : Set S → Set S}
    (h : IsColouredLinearInflation χ.orient (P.orient B hB) (P'.orient B' hB') σv σe) :
    IsColouredLinearInflation χ P P' σv σe := by
  classical
  have hinf := h.isInflation
  have hsize := hinf.edge_size
  have hE : ∀ e ∈ P.Γ.E, e ∈ (P.orient B hB).Γ.E := fun _ he ↦ he
  have hsame : ∀ e ∈ P.Γ.E, (B e ↔ B' (σe e)) := by
    intro e he
    by_cases h3 : (tilde e).ncard = 3
    · have hint : Painting.IsInternal e := by
        by_contra hn
        have hb : Painting.IsBorder e := by
          rw [Painting.IsBorder, Set.nonempty_iff_ne_empty]
          intro hem
          exact hn (Set.disjoint_iff_inter_eq_empty.2 hem)
        have := P.Γ.ncard_of_border he hb
        omega
      have := (h.le_internal_3 e he hint h3).2
      simpa [ColouredPainting.orient, not_iff_not] using this
    · constructor
      · exact fun h' ↦ absurd (hB e h') h3
      · intro h'
        have := hB' _ h'
        rw [hsize e he] at this
        exact absurd this h3
  have hγ : ∀ e, (P.orient B hB).Γ.γ e = if B e then swapTail (P.Γ.γ e) else P.Γ.γ e := fun _ ↦ rfl
  have hγ' : ∀ e, (P'.orient B' hB').Γ.γ e =
    if B' e then swapTail (P'.Γ.γ e) else P'.Γ.γ e := fun _ ↦ rfl
  have hends : ∀ e ∈ P.Γ.E, ∀ (i : ℕ) (hi : i < (P.Γ.γ e).length)
      (hi' : i < (P'.Γ.γ (σe e)).length), (P'.Γ.γ (σe e))[i] ∈ σv (P.Γ.γ e)[i] := by
    intro e he i hi hi'
    by_cases hb : B e
    · have hb' : B' (σe e) := (hsame e he).1 hb
      have he' : σe e ∈ P'.Γ.E := hinf.edge_mem e he
      have h3 := hB e hb
      obtain ⟨a, b, c, habc⟩ := P.Γ.exists_three he h3
      obtain ⟨a', b', c', habc'⟩ := P'.Γ.exists_three he' (by rw [hsize e he, h3])
      have hk := hinf.ends e he
      simp only [hγ, hγ', hb, hb', if_true, habc, habc', swapTail] at hk
      simp only [habc, habc'] at hi hi' ⊢
      have h0 := hk 0 (by simp) (by simp)
      have h1 := hk 1 (by simp) (by simp)
      have h2 := hk 2 (by simp) (by simp)
      simp only [List.length_cons, List.length_nil] at hi
      interval_cases i
      · exact h0
      · exact h2
      · exact h1
    · have hb' : ¬ B' (σe e) := fun h' ↦ hb ((hsame e he).2 h')
      have hk := hinf.ends e he i
      simp only [hγ, hγ', hb, hb', if_false] at hk
      exact hk hi hi'
  have hinfl : IsInflation P.Γ P'.Γ σv σe :=
    { edge_mem := hinf.edge_mem
      edge_size := hinf.edge_size
      edge_injOn := hinf.edge_injOn
      vertex_nonempty := hinf.vertex_nonempty
      vertex_subset := hinf.vertex_subset
      vertex_connected := hinf.vertex_connected
      vertex_disjoint := hinf.vertex_disjoint
      ends := hends }
  refine
    { isInflation := hinfl
      respects := h.respects
      le_internal_2 := fun e he hi h2 ↦ (h.le_internal_2 e he hi h2).1
      le_internal_3 := fun e he hi h3 ↦ (h.le_internal_3 e he hi h3).1
      le_border := fun e he s hs hes ↦ (h.le_border e he s hs hes).1
      isLinear :=
        { toIsInflation := hinfl
          borders_iff := h.isLinear.borders_iff
          border_edge := h.isLinear.border_edge
          orientation := fun e he Θ hΘ hne f n n' hn hn' hp ↦ ?_ } }
  have hhead : ((P.orient B hB).Γ.γ e).head? = some n := by
    rw [hγ]
    split_ifs
    · rw [swapTail_head, hn]
    · exact hn
  have hhead' : ((P'.orient B' hB').Γ.γ (σe e)).head? = some n' := by
    rw [hγ']
    split_ifs
    · rw [swapTail_head, hn']
    · exact hn'
  exact h.isLinear.orientation e he Θ hΘ hne f n n' hhead hhead' hp
theorem theorem_4_2_proof {χ : ColourScheme S α} (h : χ.IsBad) :
    ∃ χ' : ColourScheme S (α × Bool), χ'.Φ = χ.Φ ∧ χ'.IsOrientedlyBad := by
  classical
  obtain ⟨P, hbad⟩ := h
  refine ⟨χ.orient, rfl, ?_⟩
  by_cases hor : IsOrientableSurface S
  · obtain ⟨ω⟩ := hor
    let B : ℕ → Set S → Prop := fun i e ↦ (P i).Γ.E e ∧ (tilde e).ncard = 3 ∧
      ∃ a b c, (P i).Γ.γ e = [a, b, c] ∧ ¬ ω.pos (closure e) a b c
    have hB : ∀ i e, B i e → (tilde e).ncard = 3 := fun i e h ↦ h.2.1
    refine ⟨fun i ↦ (P i).orient (B i) (hB i), fun i j hij ⟨σv, σe, hσ⟩ ↦ ?_, Or.inr ⟨ω, ?_⟩⟩
    · exact hbad i j hij ⟨σv, σe, hσ.of_orient⟩
    · intro i e he h3 a b c habc
      have he' : e ∈ (P i).Γ.E := he
      have hγ : ((P i).orient (B i) (hB i)).Γ.γ e =
          if B i e then swapTail ((P i).Γ.γ e) else (P i).Γ.γ e := by
        by_cases hb : B i e
        · rw [if_pos hb]
          exact if_pos hb
        · rw [if_neg hb]
          exact if_neg hb
      obtain ⟨x, y, z, hxyz⟩ := (P i).Γ.exists_three he' h3
      have hnd := (P i).Γ.γ_nodup e he'
      have hset := (P i).Γ.γ_set e he'
      rw [hxyz] at hnd hset
      have hbdry : tilde e ⊆ discBd (closure e) := by
        rcases (P i).Γ.edge_shape e he' with h | h
        · have := h.1
          omega
        · exact h.2.2.2
      have hdisc : IsClosedDisc (closure e) := by
        rcases (P i).Γ.edge_shape e he' with h | h
        · have := h.1
          omega
        · exact h.2.2.1
      have hx : x ∈ tilde e := by rw [← hset]; simp
      have hy : y ∈ tilde e := by rw [← hset]; simp
      have hz : z ∈ tilde e := by rw [← hset]; simp
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true] at hnd
      by_cases hb : B i e
      · rw [hγ, if_pos hb, hxyz] at habc
        simp only [swapTail, List.cons.injEq, and_true] at habc
        obtain ⟨rfl, rfl, rfl⟩ := habc
        obtain ⟨_, _, a', b', c', habc', hneg⟩ := hb
        rw [hxyz] at habc'
        simp only [List.cons.injEq, and_true] at habc'
        obtain ⟨rfl, rfl, rfl⟩ := habc'
        exact (ω.pos_or hdisc (hbdry hx) (hbdry hy) (hbdry hz) hnd.1.1 hnd.1.2 hnd.2).resolve_left hneg
      · rw [hγ, if_neg hb, hxyz] at habc
        simp only [List.cons.injEq, and_true] at habc
        obtain ⟨rfl, rfl, rfl⟩ := habc
        by_contra hneg
        exact hb ⟨he', h3, x, y, z, hxyz, hneg⟩
  · refine ⟨fun i ↦ (P i).orient (fun _ ↦ False) (fun _ h ↦ h.elim),
      fun i j hij ⟨σv, σe, hσ⟩ ↦ ?_, Or.inl hor⟩
    exact hbad i j hij ⟨σv, σe, hσ.of_orient⟩
end GraphMinor.GM19
end
section
namespace GraphMinor.Surface
open Set Topology Metric Filter

noncomputable def tent (β l t y : ℝ) : ℝ := max 0 (min ((y - β) / (l - β)) ((t - y) / (t - l)))
noncomputable def tentMap (β l w t y : ℝ) : ℝ := y + (w - l) * tent β l t y
theorem tent_left {β l t y : ℝ} (h1 : β < l) (h2 : l < t) (h3 : β ≤ y) (h4 : y ≤ l) :
    tent β l t y = (y - β) / (l - β) := by
  have h5 : 0 < l - β := by linarith
  have h6 : 0 < t - l := by linarith
  have h7 : (y - β) / (l - β) ≤ 1 := (div_le_one h5).mpr (by linarith)
  have h8 : 1 ≤ (t - y) / (t - l) := (one_le_div h6).mpr (by linarith)
  have h9 : 0 ≤ (y - β) / (l - β) := div_nonneg (by linarith) h5.le
  rw [tent, min_eq_left (h7.trans h8), max_eq_right h9]
theorem tent_right {β l t y : ℝ} (h1 : β < l) (h2 : l < t) (h3 : l ≤ y) (h4 : y ≤ t) :
    tent β l t y = (t - y) / (t - l) := by
  have h5 : 0 < l - β := by linarith
  have h6 : 0 < t - l := by linarith
  have h7 : (t - y) / (t - l) ≤ 1 := (div_le_one h6).mpr (by linarith)
  have h8 : 1 ≤ (y - β) / (l - β) := (one_le_div h5).mpr (by linarith)
  have h9 : 0 ≤ (t - y) / (t - l) := div_nonneg (by linarith) h6.le
  rw [tent, min_eq_right (h7.trans h8), max_eq_right h9]
theorem tent_low {β l t y : ℝ} (h1 : β < l) (h2 : l < t) (h3 : y ≤ β) : tent β l t y = 0 := by
  have h5 : 0 < l - β := by linarith
  have h9 : (y - β) / (l - β) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h5.le
  rw [tent, max_eq_left ((min_le_left _ _).trans h9)]
theorem tent_high {β l t y : ℝ} (h1 : β < l) (h2 : l < t) (h3 : t ≤ y) : tent β l t y = 0 := by
  have h5 : 0 < t - l := by linarith
  have h9 : (t - y) / (t - l) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h5.le
  rw [tent, max_eq_left ((min_le_right _ _).trans h9)]
theorem tent_nonneg (β l t y : ℝ) : 0 ≤ tent β l t y := le_max_left _ _
theorem tent_le_one {β l t y : ℝ} (h1 : β < l) (h2 : l < t) : tent β l t y ≤ 1 := by
  rcases le_total y β with h | h
  · rw [tent_low h1 h2 h]
    exact zero_le_one
  rcases le_total y l with h' | h'
  · rw [tent_left h1 h2 h h']
    exact (div_le_one (by linarith)).mpr (by linarith)
  rcases le_total y t with h'' | h''
  · rw [tent_right h1 h2 h' h'']
    exact (div_le_one (by linarith)).mpr (by linarith)
  · rw [tent_high h1 h2 h'']
    exact zero_le_one
theorem tentMap_inv {β l w t y : ℝ} (h1 : β < l) (h2 : l < t) (h3 : β < w) (h4 : w < t) :
    tentMap β w l t (tentMap β l w t y) = y := by
  rcases le_total y β with h | h
  · have e1 : tentMap β l w t y = y := by
      rw [tentMap, tent_low h1 h2 h, mul_zero, add_zero]
    rw [e1, tentMap, tent_low h3 h4 h, mul_zero, add_zero]
  rcases le_total y l with h' | h'
  · have e1 : tentMap β l w t y = β + (y - β) * (w - β) / (l - β) := by
      rw [tentMap, tent_left h1 h2 h h']
      field_simp [show l - β ≠ 0 by linarith]
      ring
    have h5 : 0 < l - β := by linarith
    have h6 : 0 ≤ (y - β) / (l - β) := div_nonneg (by linarith) h5.le
    have h7 : (y - β) / (l - β) ≤ 1 := (div_le_one h5).mpr (by linarith)
    have e2 : β + (y - β) * (w - β) / (l - β) = β + (y - β) / (l - β) * (w - β) := by ring
    have h8 : β ≤ tentMap β l w t y := by
      rw [e1, e2]
      nlinarith
    have h9 : tentMap β l w t y ≤ w := by
      rw [e1, e2]
      nlinarith
    rw [tentMap, tent_left h3 h4 h8 h9, e1]
    field_simp [show l - β ≠ 0 by linarith, show w - β ≠ 0 by linarith]
    ring
  rcases le_total y t with h'' | h''
  · have e1 : tentMap β l w t y = t - (t - y) * (t - w) / (t - l) := by
      rw [tentMap, tent_right h1 h2 h' h'']
      field_simp [show t - l ≠ 0 by linarith]
      ring
    have h5 : 0 < t - l := by linarith
    have h6 : 0 ≤ (t - y) / (t - l) := div_nonneg (by linarith) h5.le
    have h7 : (t - y) / (t - l) ≤ 1 := (div_le_one h5).mpr (by linarith)
    have e2 : t - (t - y) * (t - w) / (t - l) = t - (t - y) / (t - l) * (t - w) := by ring
    have h8 : w ≤ tentMap β l w t y := by
      rw [e1, e2]
      nlinarith
    have h9 : tentMap β l w t y ≤ t := by
      rw [e1, e2]
      nlinarith
    rw [tentMap, tent_right h3 h4 h8 h9, e1]
    field_simp [show t - l ≠ 0 by linarith, show t - w ≠ 0 by linarith]
    ring
  · have e1 : tentMap β l w t y = y := by
      rw [tentMap, tent_high h1 h2 h'', mul_zero, add_zero]
    rw [e1, tentMap, tent_high h3 h4 h'', mul_zero, add_zero]
theorem w_lt_tentMap {β l w t y : ℝ} (h1 : β < l) (h2 : l < t) (h4 : w < t) (h5 : l < y) :
    w < tentMap β l w t y := by
  rcases le_total y t with h | h
  · have e1 : tentMap β l w t y = t - (t - y) / (t - l) * (t - w) := by
      rw [tentMap, tent_right h1 h2 h5.le h]
      field_simp [show t - l ≠ 0 by linarith]
      ring
    have h6 : 0 < t - l := by linarith
    have h7 : (t - y) / (t - l) < 1 := (div_lt_one h6).mpr (by linarith)
    rw [e1]
    nlinarith
  · rw [tentMap, tent_high h1 h2 h, mul_zero, add_zero]
    linarith
def IsPushData (β l w t : ℝ → ℝ) : Prop :=
  Continuous β ∧ Continuous l ∧ Continuous w ∧ Continuous t ∧
    (∀ x, |x| < 1 → β x < l x ∧ l x < t x ∧ β x < w x ∧ w x < t x) ∧
    ∀ x, 1 ≤ |x| → β x = l x ∧ l x = w x ∧ w x = t x
theorem IsPushData.symm {β l w t : ℝ → ℝ} (h : IsPushData β l w t) : IsPushData β w l t := by
  obtain ⟨hβ, hl, hw, ht, h5, h6⟩ := h
  refine ⟨hβ, hw, hl, ht, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := h5 x hx
    exact ⟨a3, a4, a1, a2⟩
  · obtain ⟨a1, a2, a3⟩ := h6 x hx
    exact ⟨a1.trans a2, a2.symm, a2.trans a3⟩
theorem IsPushData.continuous_tent {β l w t : ℝ → ℝ} (h : IsPushData β l w t) :
    Continuous fun z : ℂ => (z.im + (w z.re - l z.re) * tent (β z.re) (l z.re) (t z.re) z.im) := by
  obtain ⟨hβ, hl, hw, ht, h5, h6⟩ := h
  rw [continuous_iff_continuousAt]
  intro z
  have hre : Continuous Complex.re := Complex.continuous_re
  have him : Continuous Complex.im := Complex.continuous_im
  refine him.continuousAt.add ?_
  rcases lt_or_ge |z.re| 1 with hz | hz
  · obtain ⟨a1, a2, -, -⟩ := h5 _ hz
    have hc1 : ContinuousAt (fun z : ℂ => l z.re - β z.re) z :=
      ((hl.comp hre).sub (hβ.comp hre)).continuousAt
    have hc2 : ContinuousAt (fun z : ℂ => t z.re - l z.re) z :=
      ((ht.comp hre).sub (hl.comp hre)).continuousAt
    have hc3 : ContinuousAt (fun z : ℂ => z.im - β z.re) z :=
      (him.sub (hβ.comp hre)).continuousAt
    have hc4 : ContinuousAt (fun z : ℂ => t z.re - z.im) z :=
      ((ht.comp hre).sub him).continuousAt
    have hm : ContinuousAt (fun z : ℂ => tent (β z.re) (l z.re) (t z.re) z.im) z :=
      continuousAt_const.max
        ((hc3.div hc1 (sub_ne_zero.mpr a1.ne')).min
          (hc4.div hc2 (sub_ne_zero.mpr a2.ne')))
    exact ((hw.comp hre).sub (hl.comp hre)).continuousAt.mul hm
  · have h0 := h6 _ hz
    have hv : (w z.re - l z.re) * tent (β z.re) (l z.re) (t z.re) z.im = 0 := by
      rw [h0.2.1.symm]
      ring
    rw [ContinuousAt, hv]
    have hb : ∀ u : ℂ, ‖(w u.re - l u.re) * tent (β u.re) (l u.re) (t u.re) u.im‖ ≤ |w u.re - l u.re| := by
      intro u
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (tent_nonneg _ _ _ _)]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      rcases lt_or_ge |u.re| 1 with hu | hu
      · obtain ⟨a1, a2, -, -⟩ := h5 _ hu
        exact tent_le_one a1 a2
      · obtain ⟨a1, a2, a3⟩ := h6 _ hu
        have a4 : t u.re = l u.re := by rw [← a3, a2]
        rw [a1, a4]
        simp [tent]
    refine squeeze_zero_norm hb ?_
    have : Continuous fun u : ℂ => |w u.re - l u.re| := ((hw.comp hre).sub (hl.comp hre)).abs
    have h7 := this.tendsto z
    simpa [h0.2.1] using h7
theorem exists_vertical_push {β l w t : ℝ → ℝ} (h : IsPushData β l w t) :
    ∃ Θ : ℂ ≃ₜ ℂ, (∀ z, (Θ z).re = z.re) ∧
      ∀ z, (Θ z).im = tentMap (β z.re) (l z.re) (w z.re) (t z.re) z.im := by
  have key : ∀ {β l w t : ℝ → ℝ}, IsPushData β l w t → Continuous fun z : ℂ =>
      (⟨z.re, tentMap (β z.re) (l z.re) (w z.re) (t z.re) z.im⟩ : ℂ) := fun {β l w t} h =>
    Complex.equivRealProdCLM.symm.continuous.comp (Complex.continuous_re.prodMk h.continuous_tent)
  have hinv : ∀ {β l w t : ℝ → ℝ}, IsPushData β l w t → ∀ x y : ℝ,
      tentMap (β x) (w x) (l x) (t x) (tentMap (β x) (l x) (w x) (t x) y) = y := by
    intro β l w t h x y
    obtain ⟨-, -, -, -, h5, h6⟩ := h
    rcases lt_or_ge |x| 1 with hx | hx
    · obtain ⟨a1, a2, a3, a4⟩ := h5 x hx
      exact tentMap_inv a1 a2 a3 a4
    · obtain ⟨a1, a2, a3⟩ := h6 x hx
      simp [tentMap, a2]
  refine ⟨{ toFun := fun z => ⟨z.re, tentMap (β z.re) (l z.re) (w z.re) (t z.re) z.im⟩
            invFun := fun z => ⟨z.re, tentMap (β z.re) (w z.re) (l z.re) (t z.re) z.im⟩
            left_inv := fun z => Complex.ext rfl (hinv h z.re z.im)
            right_inv := fun z => Complex.ext rfl (hinv h.symm z.re z.im)
            continuous_toFun := key h
            continuous_invFun := key h.symm }, fun z => rfl, fun z => rfl⟩
section extend
variable {T : Type} [TopologicalSpace T] [T2Space T]
theorem exists_homeomorph_of_collar (hman : ∀ x : T, IsManifoldPoint x) {E : Set T} (hE : IsClosedDisc E)
    {c : ℂ → T} {c' : T → ℂ} (hcc : ContinuousOn c (closedBall 0 2)) (hcc' : ContinuousOn c' E)
    (hcm : MapsTo c (closedBall 0 2) E) (hcm' : MapsTo c' E (closedBall 0 2))
    (hl : LeftInvOn c' c (closedBall 0 2)) (hr : RightInvOn c' c E) (hs : c '' sphere 0 2 = discBd E)
    (Θ : ℂ ≃ₜ ℂ) (hΘ : ∀ z, 3 / 2 ≤ ‖z‖ → Θ z = z) :
    ∃ h : T ≃ₜ T, (∀ z ∈ closedBall (0 : ℂ) 2, h (c z) = c (Θ z)) ∧ ∀ x ∉ E, h x = x := by
  classical
  have hmap : ∀ {Θ : ℂ ≃ₜ ℂ}, (∀ z, 3 / 2 ≤ ‖z‖ → Θ z = z) → MapsTo Θ (closedBall 0 2) (closedBall 0 2) := by
    intro Θ hΘ z hz
    by_contra hcon
    have h1 : 2 < ‖Θ z‖ := by
      rw [mem_closedBall_zero_iff, not_le] at hcon
      exact hcon
    have h2 := hΘ (Θ z) (by linarith)
    have h3 := Θ.injective h2
    rw [h3] at h1
    linarith [mem_closedBall_zero_iff.mp hz]
  have hsym : ∀ z, 3 / 2 ≤ ‖z‖ → Θ.symm z = z := fun z hz => by
    rw [Homeomorph.symm_apply_eq, hΘ z hz]
  have hEc := hE.isClosed
  have hIo := hE.isOpen_discInt hman
  have key : ∀ {Θ : ℂ ≃ₜ ℂ}, (∀ z, 3 / 2 ≤ ‖z‖ → Θ z = z) →
      Continuous fun x => if x ∈ E then c (Θ (c' x)) else x := by
    intro Θ hΘ
    rw [← continuousOn_univ]
    have huniv : E ∪ (discInt E)ᶜ = univ := by
      rw [eq_univ_iff_forall]
      intro x
      by_cases hx : x ∈ discInt E
      · exact .inl (discInt_subset E hx)
      · exact .inr hx
    rw [← huniv]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hEc hIo.isClosed_compl
    · refine ContinuousOn.congr (f := fun x => c (Θ (c' x))) ?_ fun x hx => if_pos hx
      exact hcc.comp (Θ.continuous.comp_continuousOn hcc') fun x hx => hmap hΘ (hcm' hx)
    · refine continuousOn_id.congr fun x hx => ?_
      by_cases hxE : x ∈ E
      · have hxb : x ∈ discBd E := by
          by_contra hcon
          exact hx ⟨hxE, hcon⟩
        rw [← hs] at hxb
        obtain ⟨z, hz, rfl⟩ := hxb
        have hz2 : z ∈ closedBall (0 : ℂ) 2 := sphere_subset_closedBall hz
        have hn : ‖z‖ = 2 := mem_sphere_zero_iff_norm.mp hz
        show (if c z ∈ E then c (Θ (c' (c z))) else c z) = c z
        rw [if_pos (hcm hz2), hl hz2, hΘ z (by linarith)]
      · exact if_neg hxE
  have hinv : ∀ {Θ₁ Θ₂ : ℂ ≃ₜ ℂ}, (∀ z, Θ₂ (Θ₁ z) = z) → (∀ z, 3 / 2 ≤ ‖z‖ → Θ₁ z = z) → ∀ x,
      (if (if x ∈ E then c (Θ₁ (c' x)) else x) ∈ E then
        c (Θ₂ (c' (if x ∈ E then c (Θ₁ (c' x)) else x))) else
        (if x ∈ E then c (Θ₁ (c' x)) else x)) = x := by
    intro Θ₁ Θ₂ h12 h1 x
    by_cases hx : x ∈ E
    · have h2 := hmap h1 (hcm' hx)
      simp only [if_pos hx, if_pos (hcm h2), hl h2, h12]
      exact hr hx
    · simp only [if_neg hx]
  refine ⟨{ toFun := fun x => if x ∈ E then c (Θ (c' x)) else x
            invFun := fun x => if x ∈ E then c (Θ.symm (c' x)) else x
            left_inv := fun x => hinv (fun z => Θ.symm_apply_apply z) hΘ x
            right_inv := fun x => hinv (fun z => Θ.apply_symm_apply z) hsym x
            continuous_toFun := key hΘ
            continuous_invFun := key hsym }, fun z hz => ?_, fun x hx => if_neg hx⟩
  show (if c z ∈ E then c (Θ (c' (c z))) else c z) = c (Θ z)
  rw [if_pos (hcm hz), hl hz]
end extend
noncomputable def capH (x : ℝ) : ℝ := Real.sqrt (1 - x ^ 2)
theorem continuous_capH : Continuous capH := by
  unfold capH
  fun_prop
theorem capH_sq {x : ℝ} (h : |x| ≤ 1) : capH x ^ 2 = 1 - x ^ 2 := by
  have : x ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) h
  exact Real.sq_sqrt (by linarith)
theorem capH_pos {x : ℝ} (h : |x| < 1) : 0 < capH x := by
  have : x ^ 2 < 1 := by
    rw [← sq_abs]
    exact pow_lt_one₀ (abs_nonneg _) h (by norm_num)
  exact Real.sqrt_pos.mpr (by linarith)
theorem capH_eq_zero {x : ℝ} (h : 1 ≤ |x|) : capH x = 0 := by
  have : 1 ≤ x ^ 2 := by
    rw [← sq_abs]
    exact one_le_pow₀ h
  exact Real.sqrt_eq_zero'.mpr (by linarith)
noncomputable def lowArc (t : unitInterval) : ℂ := ⟨2 * t.1 - 1, - capH (2 * t.1 - 1)⟩
noncomputable def highArc (t : unitInterval) : ℂ := ⟨2 * t.1 - 1, capH (2 * t.1 - 1)⟩
theorem abs_two_sub_one_le (t : unitInterval) : |2 * t.1 - 1| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [t.2.1, t.2.2]
theorem norm_of_capH {x y : ℝ} (hx : |x| ≤ 1) (hy : y ^ 2 = capH x ^ 2) : ‖(⟨x, y⟩ : ℂ)‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_mk]
  rw [show x * x + y * y = x ^ 2 + y ^ 2 by ring, hy, capH_sq hx]
  simp
theorem isTwoArcs_low_high : IsTwoArcs lowArc highArc := by
  have hre : ∀ (f : unitInterval → ℂ), (∀ t, (f t).re = 2 * t.1 - 1) → Function.Injective f := fun f hf s t h => by
    have := congrArg Complex.re h
    rw [hf, hf] at this
    exact Subtype.ext (by linarith)
  have hc : Continuous fun t : unitInterval => capH (2 * t.1 - 1) :=
    continuous_capH.comp (by fun_prop)
  refine ⟨⟨?_, hre _ fun _ => rfl⟩, ⟨?_, hre _ fun _ => rfl⟩, ?_, ?_, ?_⟩
  · exact Complex.equivRealProdCLM.symm.continuous.comp ((by fun_prop : Continuous fun t : unitInterval => 2 * t.1 - 1).prodMk hc.neg)
  · exact Complex.equivRealProdCLM.symm.continuous.comp ((by fun_prop : Continuous fun t : unitInterval => 2 * t.1 - 1).prodMk hc)
  · simp [lowArc, highArc, capH]
  · simp [lowArc, highArc, capH]
    norm_num
  · intro s t h
    have h1 : s = t := Subtype.ext (by
      have := congrArg Complex.re h
      simp only [lowArc, highArc] at this
      linarith)
    subst h1
    have h2 := congrArg Complex.im h
    simp only [lowArc, highArc] at h2
    have h3 : capH (2 * s.1 - 1) = 0 := by linarith
    have h4 : |2 * s.1 - 1| = 1 := by
      by_contra hne
      have := capH_pos (lt_of_le_of_ne (abs_two_sub_one_le s) hne)
      linarith
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h4 with h5 | h5
    · have h6 : s = 1 := Subtype.ext (show s.1 = 1 by linarith)
      exact Or.inr ⟨h6, h6⟩
    · have h6 : s = 0 := Subtype.ext (show s.1 = 0 by linarith)
      exact Or.inl ⟨h6, h6⟩
theorem range_low_union_high : range lowArc ∪ range highArc = sphere 0 1 := by
  ext z
  constructor
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact mem_sphere_zero_iff_norm.mpr (norm_of_capH (abs_two_sub_one_le t) (by ring))
    · exact mem_sphere_zero_iff_norm.mpr (norm_of_capH (abs_two_sub_one_le t) rfl)
  · intro hz
    have hn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have h1 := Complex.abs_re_le_norm z
    rw [hn] at h1
    have h2 := abs_le.mp h1
    have ht : (z.re + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := Complex.sq_norm z
      rw [hn, Complex.normSq_apply] at this
      nlinarith
    have hc : capH z.re = |z.im| := by
      rw [capH, show 1 - z.re ^ 2 = z.im ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    have he : 2 * ((z.re + 1) / 2) - 1 = z.re := by ring
    rcases le_total 0 z.im with h3 | h3
    · refine .inr ⟨⟨_, ht⟩, Complex.ext ?_ ?_⟩
      · simp only [highArc, he]
      · simp only [highArc, he, hc, abs_of_nonneg h3]
    · refine .inl ⟨⟨_, ht⟩, Complex.ext ?_ ?_⟩
      · simp only [lowArc, he]
      · simp only [lowArc, he, hc, abs_of_nonpos h3, neg_neg]
section side
variable {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T]
theorem exists_chart_two_arcs (hman : ∀ x : T, IsManifoldPoint x) {D : Set T} {u v : unitInterval → T}
    (hD : IsClosedDisc D) (hint : ∀ x ∈ discBd D, IsInteriorPoint x) (huv : IsTwoArcs u v)
    (hbd : range u ∪ range v = discBd D) :
    ∃ (E : Set T) (c : ℂ → T) (c' : T → ℂ), IsClosedDisc E ∧ ContinuousOn c (closedBall 0 2) ∧
      ContinuousOn c' E ∧ MapsTo c (closedBall 0 2) E ∧ MapsTo c' E (closedBall 0 2) ∧
      LeftInvOn c' c (closedBall 0 2) ∧ RightInvOn c' c E ∧ c '' closedBall 0 1 = D ∧
      c '' sphere 0 2 = discBd E ∧ (∀ t, c (lowArc t) = u t) ∧ ∀ t, c (highArc t) = v t := by
  classical
  obtain ⟨E, hE, h2, -⟩ := exists_disc_around hman hD hint isOpen_univ (subset_univ _)
  obtain ⟨h₀, g₀, cD⟩ := hD.exists_isChart
  have hbdD : discBd D ⊆ D := discBd_subset D
  have hu : ∀ t, u t ∈ D := fun t => hbdD (hbd ▸ Or.inl ⟨t, rfl⟩)
  have hv : ∀ t, v t ∈ D := fun t => hbdD (hbd ▸ Or.inr ⟨t, rfl⟩)
  have harc : ∀ {a : unitInterval → T}, IsArcMap a → (∀ t, a t ∈ D) → IsArcMap fun t => h₀ (a t) := fun ha hm =>
    ⟨cD.hc.comp_continuous ha.1 hm, fun s t hst => ha.2 (cD.gh.injOn (hm s) (hm t) hst)⟩
  obtain ⟨hl₁, hh₁, h01, h11, hm₁⟩ := id isTwoArcs_low_high
  have hinjh := cD.gh.injOn
  obtain ⟨b, k, m, hb1, hb2⟩ := exists_bdMatch_of_arcs (c := lowArc) (d := highArc)
    (c' := fun t => h₀ (u t)) (d' := fun t => h₀ (v t)) hl₁ hh₁ (harc huv.1 hu) (harc huv.2 hv) h01 h11
    (by simp only [huv.3]) (by simp only [huv.4]) hm₁ (fun s t hst => huv.5 s t
      (hinjh (hu s) (hv t) hst))
  have hsr : range (fun t => h₀ (u t)) ∪ range (fun t => h₀ (v t)) = sphere 0 1 := by
    rw [← cD.bd, ← hbd, image_union, ← range_comp, ← range_comp]
    rfl
  rw [range_low_union_high, hsr] at m
  obtain ⟨G, hG⟩ := exists_homeomorph_of_bdMatch oArc_sphere m
  obtain ⟨m1, m2, m3, m4, m5, m6⟩ := id m
  have hsph : ∀ w : Circle, (w : ℂ) ∈ sphere (0 : ℂ) 1 := fun w =>
    mem_sphere_zero_iff_norm.mpr (Circle.norm_coe w)
  have hb0 : ∀ w : Circle, g₀ (G w) ∈ discBd D := fun w => by
    rw [← cD.g_sphere, hG (hsph w)]
    exact mem_image_of_mem _ (m1 (hsph w))
  let P : Circle → discBd D := fun w => ⟨g₀ (G w), hb0 w⟩
  have hPc : Continuous P := by
    refine Continuous.subtype_mk ?_ _
    have hcoe : Continuous fun w : Circle => (w : ℂ) := by fun_prop
    refine (cD.gc.comp_continuous (G.continuous.comp hcoe) fun w => ?_)
    rw [hG (hsph w)]
    exact sphere_subset_closedBall (m1 (hsph w))
  have hPi : Function.Injective P := fun w w' he => by
    have h3 : g₀ (G w) = g₀ (G w') := congrArg Subtype.val he
    have h4 : ∀ w : Circle, G w ∈ closedBall (0 : ℂ) 1 := fun w => by
      rw [hG (hsph w)]
      exact sphere_subset_closedBall (m1 (hsph w))
    have h5 : G w = G w' := cD.hg.injOn (h4 w) (h4 w') h3
    exact Circle.ext (G.injective h5)
  have hPs : Function.Surjective P := by
    rintro ⟨x, hx⟩
    have hx' : h₀ x ∈ sphere (0 : ℂ) 1 := by
      rw [← cD.bd]
      exact mem_image_of_mem _ hx
    have hk := m2 hx'
    refine ⟨⟨k (h₀ x), by
      simpa [Submonoid.unitSphere] using mem_sphere_zero_iff_norm.mp hk⟩, Subtype.ext ?_⟩
    show g₀ (G (k (h₀ x))) = x
    rw [hG hk, m4 hx']
    exact cD.gh (hbdD hx)
  let p : Circle ≃ₜ discBd D := hPc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective P ⟨hPi, hPs⟩)
  obtain ⟨c, c', q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := exists_disc_collar hD hE h2 p
  have hval : ∀ t : unitInterval, ∀ z (hz : z = lowArc t ∨ z = highArc t), ‖z‖ = 1 := by
    rintro t _ (rfl | rfl)
    · exact norm_of_capH (abs_two_sub_one_le t) (by ring)
    · exact norm_of_capH (abs_two_sub_one_le t) rfl
  have hcall : ∀ z, (hz : ‖z‖ = 1) → c z = g₀ (b z) := fun z hz => by
    have hw := q9 ⟨z, by simpa [Submonoid.unitSphere] using hz⟩
    have hzs : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr hz
    rw [show ((⟨z, by simpa [Submonoid.unitSphere] using hz⟩ : Circle) : ℂ) = z from rfl] at hw
    rw [hw]
    show g₀ (G z) = _
    rw [hG hzs]
  refine ⟨E, c, c', hE, q1, q2, q3, q4, q5, q6, q7, q8, fun t => ?_, fun t => ?_⟩
  · rw [hcall _ (hval t _ (.inl rfl)), hb1, cD.gh (hu t)]
  · rw [hcall _ (hval t _ (.inr rfl)), hb2, cD.gh (hv t)]
theorem push_side (hman : ∀ x : T, IsManifoldPoint x) {D Y C : Set T} {u v : unitInterval → T}
    (hD : IsClosedDisc D) (hint : ∀ x ∈ discBd D, IsInteriorPoint x) (huv : IsTwoArcs u v)
    (hbd : range u ∪ range v = discBd D) (hY : IsClosed Y) (hYD : Y ∩ D ⊆ range u) (h0 : u 0 ∈ Y)
    (h1 : u 1 ∈ Y) (hC : IsClosed C) (hCu : C ∩ range u ⊆ {u 0, u 1}) :
    ∃ h : T ≃ₜ T, (∀ y ∈ Y, h y = y) ∧ h '' C ∩ D ⊆ {u 0, u 1} := by
  classical
  obtain ⟨E, c, c', hE, q1, q2, q3, q4, q5, q6, q7, q8, cl, ch⟩ :=
    exists_chart_two_arcs hman hD hint huv hbd
  have hb12 : closedBall (0 : ℂ) 1 ⊆ closedBall 0 2 := closedBall_subset_closedBall (by norm_num)
  have hinj : InjOn c (closedBall 0 2) := q5.injOn
  have hDE : D ⊆ E := by
    rw [← q7]
    exact (image_mono hb12).trans q3.image_subset
  have hlow : ∀ t, lowArc t ∈ closedBall (0 : ℂ) 1 := fun t => by
    rw [mem_closedBall_zero_iff]
    exact (norm_of_capH (y := - capH _) (abs_two_sub_one_le t) (by ring)).le
  have hhigh : ∀ t, highArc t ∈ closedBall (0 : ℂ) 1 := fun t => by
    rw [mem_closedBall_zero_iff]
    exact (norm_of_capH (abs_two_sub_one_le t) rfl).le
  have hend0 : (⟨-1, 0⟩ : ℂ) = lowArc 0 := by simp [lowArc, capH]
  have hend1 : (⟨1, 0⟩ : ℂ) = lowArc 1 := by simp [lowArc, capH]; norm_num
  have hnsq : ∀ z : ℂ, z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hle1 : ∀ z : ℂ, ‖z‖ ≤ 1 → z.re ^ 2 + z.im ^ 2 ≤ 1 := fun z hz => by
    rw [hnsq]
    nlinarith [norm_nonneg z]
  have hpt : ∀ x : ℝ, |x| < 1 → ∃ t : unitInterval, t ≠ 0 ∧ t ≠ 1 ∧ 2 * t.1 - 1 = x := fun x hx => by
    obtain ⟨h3, h4⟩ := abs_lt.mp hx
    refine ⟨⟨(x + 1) / 2, by linarith, by linarith⟩, fun he => ?_, fun he => ?_, by simp; ring⟩
    · have := congrArg Subtype.val he
      simp only [Set.Icc.coe_zero] at this
      linarith
    · have := congrArg Subtype.val he
      simp only [Set.Icc.coe_one] at this
      linarith
  let Yc : Set ℂ := closedBall 0 2 ∩ c ⁻¹' Y
  let Cc : Set ℂ := (closedBall 0 2 ∩ c ⁻¹' C) ∪ {lowArc 0, lowArc 1}
  have hbdD : discBd D ⊆ D := discBd_subset D
  have hYc : IsClosed Yc := q1.preimage_isClosed_of_isClosed isClosed_closedBall hY
  have hCc : IsClosed Cc := (q1.preimage_isClosed_of_isClosed isClosed_closedBall hC).union
    (Set.toFinite _).isClosed
  have hYne : Yc.Nonempty := ⟨lowArc 0, hb12 (hlow 0), by
    show c _ ∈ Y
    rw [cl]
    exact h0⟩
  have hCne : Cc.Nonempty := ⟨lowArc 0, Or.inr (Or.inl rfl)⟩
  let d : ℝ → ℝ := fun x => infDist (⟨x, capH x⟩ : ℂ) Yc
  let d₂ : ℝ → ℝ := fun x => infDist (⟨x, - capH x⟩ : ℂ) Cc
  have hpc : ∀ {f : ℝ → ℝ}, Continuous f → Continuous fun x : ℝ => (⟨x, f x⟩ : ℂ) := fun hf =>
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk hf)
  have hdc : Continuous d := (continuous_infDist_pt Yc).comp (hpc continuous_capH)
  have hd₂c : Continuous d₂ := (continuous_infDist_pt Cc).comp (hpc continuous_capH.neg)
  have hdpos : ∀ x, |x| < 1 → 0 < d x := fun x hx => by
    refine (hYc.notMem_iff_infDist_pos hYne).mp fun hmem => ?_
    obtain ⟨t, ht0, ht1, ht⟩ := hpt x hx
    have he : highArc t = ⟨x, capH x⟩ := by simp only [highArc, ht]
    have h3 : v t ∈ Y := by
      have := hmem.2
      rwa [mem_preimage, ← he, ch] at this
    obtain ⟨s, hs⟩ := hYD ⟨h3, hbdD (hbd ▸ Or.inr ⟨t, rfl⟩)⟩
    rcases huv.5 s t hs with h4 | h4
    · exact ht0 h4.2
    · exact ht1 h4.2
  have hd₂pos : ∀ x, |x| < 1 → 0 < d₂ x := fun x hx => by
    refine (hCc.notMem_iff_infDist_pos hCne).mp fun hmem => ?_
    obtain ⟨t, ht0, ht1, ht⟩ := hpt x hx
    have he : lowArc t = ⟨x, - capH x⟩ := by simp only [lowArc, ht]
    rcases hmem with hmem | hmem
    · have h3 : u t ∈ C := by
        have := hmem.2
        rwa [mem_preimage, ← he, cl] at this
      rcases hCu ⟨h3, t, rfl⟩ with h4 | h4
      · exact ht0 (huv.1.2 h4)
      · exact ht1 (huv.1.2 h4)
    · obtain ⟨h3, h4⟩ := abs_lt.mp hx
      rcases hmem with h5 | h5
      · have := congrArg Complex.re h5
        simp only [lowArc, Set.Icc.coe_zero] at this
        linarith
      · have := congrArg Complex.re h5
        simp only [lowArc, Set.Icc.coe_one] at this
        linarith
  let e : ℝ → ℝ := fun x => min (d x / 2) (min (1 / 2) (capH x))
  let lam : ℝ → ℝ := fun x => min (d₂ x / 2) (capH x)
  have hHc := continuous_capH
  have hec : Continuous e := (hdc.div_const 2).min (continuous_const.min hHc)
  have hlc : Continuous lam := (hd₂c.div_const 2).min hHc
  have hepos : ∀ x, |x| < 1 → 0 < e x := fun x hx =>
    lt_min (half_pos (hdpos x hx)) (lt_min (by norm_num) (capH_pos hx))
  have hlpos : ∀ x, |x| < 1 → 0 < lam x := fun x hx =>
    lt_min (half_pos (hd₂pos x hx)) (capH_pos hx)
  have hele : ∀ x, e x ≤ 1 / 2 := fun x => (min_le_right _ _).trans (min_le_left _ _)
  have hlle : ∀ x, lam x ≤ capH x := fun x => min_le_right _ _
  have hdata : IsPushData (fun x => - capH x) (fun x => - capH x + lam x) capH
      (fun x => capH x + e x) := by
    refine ⟨hHc.neg, hHc.neg.add hlc, hHc, hHc.add hec, fun x hx => ?_, fun x hx => ?_⟩
    · have a1 := capH_pos hx
      have a2 := hepos x hx
      have a3 := hlpos x hx
      have a4 := hlle x
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only <;> linarith
    · have a1 := capH_eq_zero hx
      have a2 : e x = 0 := by
        simp only [e, a1]
        rw [min_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact min_eq_right (div_nonneg infDist_nonneg (by norm_num))
      have a3 : lam x = 0 := by
        simp only [lam, a1]
        exact min_eq_right (div_nonneg infDist_nonneg (by norm_num))
      simp [a1, a2, a3]
  obtain ⟨Θ, hre, him⟩ := exists_vertical_push hdata
  have hfix : ∀ z : ℂ, (1 ≤ |z.re| ∨ z.im ≤ - capH z.re ∨ capH z.re + e z.re ≤ z.im) → Θ z = z := by
    intro z hz
    refine Complex.ext (hre z) ?_
    rw [him]
    rcases lt_or_ge |z.re| 1 with hx | hx
    · obtain ⟨a1, a2, -, -⟩ := hdata.2.2.2.2.1 _ hx
      rcases hz with hz | hz | hz
      · exact absurd hx (not_lt.mpr hz)
      · rw [tentMap, tent_low a1 a2 hz, mul_zero, add_zero]
      · rw [tentMap, tent_high a1 a2 hz, mul_zero, add_zero]
    · have a1 := (hdata.2.2.2.2.2 _ hx).2.1
      simp only at a1
      rw [tentMap, show capH z.re - (- capH z.re + lam z.re) = 0 by linarith, zero_mul, add_zero]
  have hHle : ∀ x, capH x ≤ 1 := fun x => by
    rw [capH]
    exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg x])
  have hHnn : ∀ x, 0 ≤ capH x := fun x => Real.sqrt_nonneg _
  have hfar : ∀ z : ℂ, 3 / 2 ≤ ‖z‖ → Θ z = z := by
    intro z hz
    refine hfix z ?_
    by_contra hcon
    push_neg at hcon
    obtain ⟨a1, a2, a3⟩ := hcon
    have a4 := capH_sq a1.le
    have a5 := hele z.re
    have a6 := hHle z.re
    have a7 := hHnn z.re
    have a8 : z.im ^ 2 < (capH z.re + 1 / 2) ^ 2 := sq_lt_sq' (by linarith) (by linarith)
    have a9 := hnsq z
    nlinarith
  have hmap2 : ∀ z ∈ closedBall (0 : ℂ) 2, Θ z ∈ closedBall (0 : ℂ) 2 := by
    intro z hz
    by_contra hcon
    have h3 : 2 < ‖Θ z‖ := by
      rw [mem_closedBall_zero_iff, not_le] at hcon
      exact hcon
    have h4 := Θ.injective (hfar (Θ z) (by linarith))
    rw [h4] at h3
    linarith [mem_closedBall_zero_iff.mp hz]
  obtain ⟨h, hh1, hh2⟩ := exists_homeomorph_of_collar hman hE q1 q2 q3 q4 q5 q6 q8 Θ hfar
  refine ⟨h, fun y hy => ?_, ?_⟩
  · by_cases hyE : y ∈ E
    · have hz := q4 hyE
      have hcz : c (c' y) = y := q6 hyE
      set z := c' y with hzdef
      have hzY : z ∈ Yc := ⟨hz, by rw [mem_preimage, hcz]; exact hy⟩
      have hfixz : Θ z = z := by
        refine hfix z ?_
        by_contra hcon
        push_neg at hcon
        obtain ⟨a1, a2, a3⟩ := hcon
        rcases le_or_gt z.im (capH z.re) with a4 | a4
        · have a5 : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
            have := capH_sq a1.le
            have a6 : z.im ^ 2 ≤ capH z.re ^ 2 := sq_le_sq' (by linarith) a4
            linarith
          have a6 : ‖z‖ ≤ 1 := by
            have := hnsq z
            nlinarith [norm_nonneg z]
          have a7 : c z ∈ D := q7 ▸ mem_image_of_mem c (mem_closedBall_zero_iff.mpr a6)
          obtain ⟨s, hs⟩ := hYD ⟨hcz ▸ hy, a7⟩
          have a8 : lowArc s = z := hinj (hb12 (hlow s)) hz (by rw [cl, hs])
          have a9 := congrArg Complex.re a8
          have a10 := congrArg Complex.im a8
          simp only [lowArc] at a9 a10
          rw [a9] at a10
          linarith
        · have a5 : d z.re ≤ dist (⟨z.re, capH z.re⟩ : ℂ) z := infDist_le_dist_of_mem hzY
          rw [Complex.dist_of_re_eq (show (⟨z.re, capH z.re⟩ : ℂ).re = z.re from rfl), Real.dist_eq,
            abs_sub_comm, abs_of_pos (by simpa using a4)] at a5
          have a6 : e z.re ≤ d z.re / 2 := min_le_left _ _
          simp only at a5
          linarith [hdpos z.re a1, hepos z.re a1]
      rw [← hcz, hh1 z hz, hfixz]
    · exact hh2 y hyE
  · rintro _ ⟨⟨x, hx, rfl⟩, hxD⟩
    by_cases hxE : x ∈ E
    · have hz := q4 hxE
      have hcz : c (c' x) = x := q6 hxE
      set z := c' x with hzdef
      have hzC : z ∈ Cc := Or.inl ⟨hz, by rw [mem_preimage, hcz]; exact hx⟩
      rw [← hcz, hh1 z hz] at hxD ⊢
      obtain ⟨ζ, hζ, he⟩ : c (Θ z) ∈ c '' closedBall 0 1 := q7 ▸ hxD
      have hΘz : ζ = Θ z := hinj (hb12 hζ) (hmap2 z hz) he
      have hn1 : ‖Θ z‖ ≤ 1 := mem_closedBall_zero_iff.mp (hΘz ▸ hζ)
      have hn2 := hle1 _ hn1
      rw [hre] at hn2
      rcases lt_or_ge |z.re| 1 with a1 | a1
      · exfalso
        obtain ⟨a2, a3, -, a5⟩ := hdata.2.2.2.2.1 _ a1
        simp only at a2 a3 a5
        have a4 := capH_sq a1.le
        have a7 := capH_pos a1
        rcases lt_or_ge z.im (- capH z.re) with a8 | a8
        · have a9 : Θ z = z := hfix z (.inr (.inl a8.le))
          rw [a9] at hn2
          nlinarith
        rcases le_or_gt z.im (- capH z.re + lam z.re) with a9 | a9
        · have a10 : d₂ z.re ≤ dist (⟨z.re, - capH z.re⟩ : ℂ) z := infDist_le_dist_of_mem hzC
          rw [Complex.dist_of_re_eq (show (⟨z.re, - capH z.re⟩ : ℂ).re = z.re from rfl), Real.dist_eq,
            abs_sub_comm, abs_of_nonneg (by show 0 ≤ z.im - - capH z.re; linarith)] at a10
          have a11 : lam z.re ≤ d₂ z.re / 2 := min_le_left _ _
          simp only at a10
          linarith [hd₂pos z.re a1]
        · have a10 := w_lt_tentMap a2 a3 a5 a9
          rw [← him] at a10
          nlinarith
      · have a9 : Θ z = z := hfix z (.inl a1)
        rw [a9] at hn2 ⊢
        have a10 : z.re ^ 2 = 1 ∧ z.im = 0 := by
          have a11 : 1 ≤ z.re ^ 2 := by
            rw [← sq_abs]
            exact one_le_pow₀ a1
          have a12 : z.im ^ 2 ≤ 0 := by linarith
          have a13 : z.im = 0 := by nlinarith [sq_nonneg z.im]
          rw [a13] at hn2
          exact ⟨by nlinarith, a13⟩
        have a14 : z.re = 1 ∨ z.re = -1 := by
          have : (z.re - 1) * (z.re + 1) = 0 := by nlinarith [a10.1]
          rcases mul_eq_zero.mp this with h3 | h3
          · exact .inl (by linarith)
          · exact .inr (by linarith)
        rcases a14 with a14 | a14
        · right
          rw [show z = lowArc 1 from Complex.ext (by simp [lowArc, a14]; norm_num)
            (by simp [lowArc, capH, a10.2]; norm_num), cl]
          rfl
        · left
          rw [show z = lowArc 0 from Complex.ext (by simp [lowArc, a14])
            (by simp [lowArc, capH, a10.2]), cl]
    · exact absurd (hDE (by rwa [hh2 x hxE] at hxD)) hxE
end side
theorem exists_arcs_of_line {X : Type} [TopologicalSpace X] [T2Space X] {F L : Set X} {a b : X}
    (hF : IsOArc F) (hL : IsLineWithEnds L a b) (hLF : L ⊆ F) :
    ∃ u v : unitInterval → X, IsTwoArcs u v ∧ range u = L ∧ u 0 = a ∧ u 1 = b ∧ range u ∪ range v = F := by
  obtain ⟨f, hf0, hf1⟩ := hL
  let u : unitInterval → X := fun t => (f t).1
  have hu : IsArcMap u := ⟨continuous_subtype_val.comp f.continuous,
    fun s t h => f.injective (Subtype.ext h)⟩
  have hru : range u = L := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact (f t).2
    · intro hx
      exact ⟨f.symm ⟨x, hx⟩, by simp [u]⟩
  have hab : a ≠ b := fun he => by
    have : u 0 = u 1 := by simp only [u, hf0, hf1, he]
    exact zero_ne_one (hu.2 this)
  have ha : a ∈ F := hLF (hru ▸ ⟨0, hf0⟩)
  have hb : b ∈ F := hLF (hru ▸ ⟨1, hf1⟩)
  obtain ⟨p, q, hpq, hp0, hp1, hun⟩ := hF.exists_arcs ha hb hab
  have key : ∀ {p q : unitInterval → X}, IsTwoArcs p q → p 0 = a → p 1 = b → range p ∪ range q = F →
      u '' Ioo 0 1 ⊆ range p → ∃ u' v : unitInterval → X, IsTwoArcs u' v ∧ range u' = L ∧ u' 0 = a ∧ u' 1 = b ∧
        range u' ∪ range v = F := by
    intro p q hpq hp0 hp1 hun hsub
    have h1 : range u ⊆ range p := by
      rintro _ ⟨t, rfl⟩
      rcases eq_or_ne t 0 with rfl | h0
      · exact ⟨0, hp0.trans hf0.symm⟩
      rcases eq_or_ne t 1 with rfl | h1
      · exact ⟨1, hp1.trans hf1.symm⟩
      exact hsub ⟨t, ⟨unitInterval.pos_iff_ne_zero.mpr h0, unitInterval.lt_one_iff_ne_one.mpr h1⟩, rfl⟩
    have h2 : range p ⊆ range u := by
      rintro _ ⟨r, rfl⟩
      by_contra hcon
      have hA : IsClosed (p '' Iic r) := (isClosed_Iic.isCompact.image hpq.1.1).isClosed
      have hB : IsClosed (p '' Ici r) := (isClosed_Ici.isCompact.image hpq.1.1).isClosed
      have hcov : range u ⊆ p '' Iic r ∪ p '' Ici r := fun x hx => by
        obtain ⟨y, rfl⟩ := h1 hx
        rcases le_total y r with h | h
        · exact .inl ⟨y, h, rfl⟩
        · exact .inr ⟨y, h, rfl⟩
      obtain ⟨x, hx, hxA, hxB⟩ := isPreconnected_closed_iff.mp (isPreconnected_range hu.1) _ _ hA hB hcov
        ⟨a, ⟨0, hf0⟩, 0, unitInterval.nonneg', hp0⟩ ⟨b, ⟨1, hf1⟩, 1, unitInterval.le_one', hp1⟩
      obtain ⟨y, hy, rfl⟩ := hxA
      obtain ⟨y', hy', he⟩ := hxB
      have h3 : y' = y := hpq.1.2 he
      subst h3
      have h4 : y' = r := le_antisymm hy hy'
      subst h4
      exact hcon hx
    have hre : range u = range p := Subset.antisymm h1 h2
    refine ⟨u, q, ⟨hu, hpq.2, ?_, ?_, ?_⟩, hru, hf0, hf1, by rw [hre]; exact hun⟩
    · rw [hpq.3, hp0]
      exact hf0.symm
    · rw [hpq.4, hp1]
      exact hf1.symm
    · intro s t hst
      obtain ⟨r, hr⟩ := h1 ⟨s, rfl⟩
      have h3 := hpq.5 r t (hr.trans hst)
      rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · subst h3
        refine .inl ⟨hu.2 (?_ : u s = u 0), h4⟩
        rw [← hr, hp0]
        exact hf0.symm
      · subst h3
        refine .inr ⟨hu.2 (?_ : u s = u 1), h4⟩
        rw [← hr, hp1]
        exact hf1.symm
  have hswap : IsTwoArcs q p := ⟨hpq.2, hpq.1, hpq.3.symm, hpq.4.symm,
    fun s t h => (hpq.5 t s h.symm).imp And.symm And.symm⟩
  have hq0 : q 0 = a := hpq.3.trans hp0
  have hq1 : q 1 = b := hpq.4.trans hp1
  have hconn : IsPreconnected (u '' Ioo 0 1) := isPreconnected_Ioo.image _ hu.1.continuousOn
  have hAc : IsClosed (range p) := (isCompact_range hpq.1.1).isClosed
  have hBc : IsClosed (range q) := (isCompact_range hpq.2.1).isClosed
  have hcov : u '' Ioo 0 1 ⊆ range p ∪ range q := by
    rintro _ ⟨t, -, rfl⟩
    rw [hun]
    exact hLF (hru ▸ ⟨t, rfl⟩)
  by_cases hm : u '' Ioo 0 1 ⊆ range p
  · exact key hpq hp0 hp1 hun hm
  by_cases hm' : u '' Ioo 0 1 ⊆ range q
  · exact key hswap hq0 hq1 (by rw [union_comm]; exact hun) hm'
  exfalso
  obtain ⟨x, hx, hxp⟩ := not_subset.mp hm
  obtain ⟨y, hy, hyq⟩ := not_subset.mp hm'
  obtain ⟨z, ⟨t, ht, rfl⟩, ⟨r, hr⟩, ⟨r', hr'⟩⟩ := isPreconnected_closed_iff.mp hconn _ _ hAc hBc hcov
    ⟨y, hy, (hcov hy).resolve_right hyq⟩ ⟨x, hx, (hcov hx).resolve_left hxp⟩
  rcases hpq.5 r r' (hr.trans hr'.symm) with ⟨h1, -⟩ | ⟨h1, -⟩
  · subst h1
    have : t = 0 := hu.2 (hr.symm.trans (hp0.trans hf0.symm))
    exact ht.1.ne' this
  · subst h1
    have : t = 1 := hu.2 (hr.symm.trans (hp1.trans hf1.symm))
    exact ht.2.ne this
section disc
variable {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T]
theorem push_disc (hT : ∀ x : T, IsInteriorPoint x) {D L Y C : Set T} {a b : T} (hD : IsClosedDisc D)
    (hL : IsLineWithEnds L a b) (hLD : L ⊆ D)
    (hcase : (L ⊆ discBd D ∧ Y ∩ D ⊆ L) ∨ (L \ {a, b} ⊆ D \ discBd D ∧ Y ∩ D ⊆ {a, b}))
    (ha : a ∈ discBd D) (hb : b ∈ discBd D)
    (hY : IsClosed Y) (haY : a ∈ Y) (hbY : b ∈ Y) (hC : IsClosed C) (hCL : C ∩ L ⊆ {a, b}) :
    ∃ h : T ≃ₜ T, (∀ y ∈ Y, h y = y) ∧ h '' C ∩ D ⊆ {a, b} := by
  have hman : ∀ x : T, IsManifoldPoint x := fun x => (hT x).isManifoldPoint
  have one : ∀ {D Y C : Set T}, IsClosedDisc D → L ⊆ discBd D → IsClosed Y → Y ∩ D ⊆ L → a ∈ Y → b ∈ Y →
      IsClosed C → C ∩ L ⊆ {a, b} → ∃ h : T ≃ₜ T, (∀ y ∈ Y, h y = y) ∧ h '' C ∩ D ⊆ {a, b} := by
    intro D Y C hD hLb hY hYD haY hbY hC hCL
    obtain ⟨u, v, huv, hr, h0, h1, hun⟩ := exists_arcs_of_line hD.isOArc_discBd hL hLb
    subst h0 h1
    exact push_side hman hD (fun x _ => hT x) huv hun hY (hr ▸ hYD) haY hbY hC (hr ▸ hCL)
  rcases hcase with ⟨hLb, hYD⟩ | ⟨hLi, hYD⟩
  · exact one hD hLb hY hYD haY hbY hC hCL
  · have hab : a ≠ b := by
      obtain ⟨f, rfl, rfl⟩ := hL
      intro he
      exact zero_ne_one (f.injective (Subtype.ext he))
    have haL : a ∈ L := by
      obtain ⟨f, h0, -⟩ := hL
      exact h0 ▸ (f 0).2
    have hbL : b ∈ L := by
      obtain ⟨f, -, h1⟩ := hL
      exact h1 ▸ (f 1).2
    have hmeet : L ∩ discBd D = {a, b} := by
      ext x
      constructor
      · rintro ⟨hx, hxb⟩
        by_contra hcon
        exact (hLi ⟨hx, hcon⟩).2 hxb
      · rintro (rfl | rfl)
        · exact ⟨haL, ha⟩
        · exact ⟨hbL, hb⟩
    obtain ⟨A₁, A₂, Δ₁, Δ₂, -, -, d1, d2, hun, hint, b1, b2, -⟩ := disc_iArc D L a b hD hLD hab hL hmeet
    have hL1 : L ⊆ Δ₁ := fun x hx => (hint ▸ hx : x ∈ Δ₁ ∩ Δ₂).1
    have hL2 : L ⊆ Δ₂ := fun x hx => (hint ▸ hx : x ∈ Δ₁ ∩ Δ₂).2
    obtain ⟨h₁, g1, g2⟩ := one (Y := Y ∪ Δ₂) d1 (b1 ▸ subset_union_right)
      (hY.union d2.isClosed)
      (by
        rintro x ⟨hx | hx, hx'⟩
        · rcases hYD ⟨hx, hun ▸ Or.inl hx'⟩ with rfl | rfl
          · exact haL
          · exact hbL
        · exact hint ▸ ⟨hx', hx⟩)
      (.inl haY) (.inl hbY) hC hCL
    have hC' : IsClosed (h₁ '' C) := h₁.isClosed_image.mpr hC
    obtain ⟨h₂, g3, g4⟩ := one (Y := Y ∪ Δ₁) (C := h₁ '' C) d2 (b2 ▸ subset_union_right)
      (hY.union d1.isClosed)
      (by
        rintro x ⟨hx | hx, hx'⟩
        · rcases hYD ⟨hx, hun ▸ Or.inr hx'⟩ with rfl | rfl
          · exact haL
          · exact hbL
        · exact hint ▸ ⟨hx, hx'⟩)
      (.inl haY) (.inl hbY) hC'
      (by
        rintro _ ⟨⟨y, hy, rfl⟩, hyL⟩
        have h3 : h₁ (h₁ y) = h₁ y := g1 _ (.inr (hL2 hyL))
        have h4 : h₁ y = y := h₁.injective h3
        rw [h4] at hyL ⊢
        exact hCL ⟨hy, hyL⟩)
    refine ⟨h₁.trans h₂, fun y hy => ?_, ?_⟩
    · show h₂ (h₁ y) = y
      rw [g1 y (.inl hy), g3 y (.inl hy)]
    · rintro _ ⟨⟨y, hy, rfl⟩, hyD⟩
      show h₂ (h₁ y) ∈ _
      change h₂ (h₁ y) ∈ D at hyD
      rw [← hun] at hyD
      rcases hyD with hy1 | hy2
      · have h3 : h₂ (h₂ (h₁ y)) = h₂ (h₁ y) := g3 _ (.inr hy1)
        have h4 : h₂ (h₁ y) = h₁ y := h₂.injective h3
        rw [h4] at hy1 ⊢
        exact g2 ⟨mem_image_of_mem _ hy, hy1⟩
      · exact g4 ⟨mem_image_of_mem _ (mem_image_of_mem _ hy), hy2⟩
end disc
theorem exists_capAll_aux (n : ℕ) : ∀ (S : Type) [TopologicalSpace S] (l : List (Set S)),
    l.length = n → IsSurface S → (∀ F ∈ l, IsPreconnected F ∧ F ⊆ bd S) → bd S ⊆ ⋃ F ∈ l, F →
    ∃ (T : Type) (_ : TopologicalSpace T) (j : S → T) (K : Set T), IsClosedSurface T ∧
      IsClosedEmbedding j ∧ IsClosed K ∧ range j ∪ K = univ ∧ range j ∩ K = j '' bd S ∧
      (ConnectedSpace S → ConnectedSpace T) ∧
      ∃ 𝓓 : Set (Set T), 𝓓.Finite ∧ ⋃₀ 𝓓 = K ∧ (∀ D ∈ 𝓓, IsClosedDisc D ∧ IsPreconnected (D ∩ range j) ∧ (D ∩ range j).Nonempty) ∧
        ∀ D ∈ 𝓓, ∀ D' ∈ 𝓓, D ≠ D' → Disjoint D D' := by
  classical
  induction n with
  | zero =>
    intro S _ l hl hS _ hcov
    have hb : ∀ x : S, x ∉ bd S := fun x hx => by
      have := hcov hx
      rw [List.length_eq_zero_iff.mp hl] at this
      simpa using this
    refine ⟨S, _, id, ∅, ⟨hS.1, hS.2.1, fun x => ?_⟩, IsClosedEmbedding.id, isClosed_empty, by simp,
      by simp [Set.eq_empty_iff_forall_notMem.mpr hb], id, ∅, by simp, by simp, by simp, by simp⟩
    by_contra hcon
    exact hb x hcon
  | succ n ih =>
    intro S _ l hl hS hl1 hcov
    obtain ⟨F, l', rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    have hl' : l'.length = n := by simpa using hl
    rcases F.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · refine ih S l' hl' hS (fun F' h => hl1 F' (.tail _ h)) fun y hy => ?_
      have := hcov hy
      simpa using this
    have hxb : x ∈ bd S := (hl1 F (.head _)).2 hx
    let C := connectedComponentIn (bd S) x
    have hC : IsCuff C := ⟨x, hxb, rfl⟩
    have hCb : C ⊆ bd S := connectedComponentIn_subset _ _
    have hFC : F ⊆ C := (hl1 F (.head _)).1.subset_connectedComponentIn hx (hl1 F (.head _)).2
    obtain ⟨S', _, ι, Δ, hS', hι, hΔ, hcov', hmeet, -, hbdS⟩ := paste_disc S C hS hC
    have hιi := hι.injective
    haveI : T2Space S' := hS'.2.1
    obtain ⟨T, _, j, K, hT, hj, hK, hu, hi, hconn, 𝓓, h𝓓f, h𝓓u, h𝓓d, h𝓓j⟩ := ih S' (l'.map fun F' => ι '' (F' \ C)) (by simpa using hl') hS'
      (by
        intro G hG
        obtain ⟨F', hF', rfl⟩ := List.mem_map.mp hG
        obtain ⟨h1, h2⟩ := hl1 F' (.tail _ hF')
        constructor
        · by_cases hne : (F' ∩ C).Nonempty
          · obtain ⟨y, hy, hyC⟩ := hne
            have h3 : F' ⊆ C := by
              have h4 := h1.subset_connectedComponentIn hy h2
              rwa [← connectedComponentIn_eq hyC] at h4
            rw [diff_eq_empty.mpr h3, image_empty]
            exact isPreconnected_empty
          · have h3 : F' \ C = F' := by
              ext z
              exact ⟨fun h => h.1, fun h => ⟨h, fun hc => hne ⟨z, h, hc⟩⟩⟩
            rw [h3]
            exact h1.image _ hι.continuous.continuousOn
        · rw [hbdS]
          exact image_mono (diff_subset_diff_left h2))
      (by
        rw [hbdS]
        rintro _ ⟨y, ⟨hy, hyC⟩, rfl⟩
        have h1 := hcov hy
        simp only [List.mem_cons, iUnion_iUnion_eq_or_left, mem_union, mem_iUnion, exists_prop] at h1
        rcases h1 with h1 | ⟨F', hF', h1⟩
        · exact absurd (hFC h1) hyC
        · exact mem_biUnion (List.mem_map.mpr ⟨F', hF', rfl⟩) ⟨y, ⟨h1, hyC⟩, rfl⟩)
    have hΔK : Disjoint (j '' Δ) K := Set.disjoint_left.mpr fun y hy hyK => by
      obtain ⟨z, hz, rfl⟩ := hy
      have h2 : j z ∈ j '' bd S' := hi ▸ ⟨⟨z, rfl⟩, hyK⟩
      obtain ⟨z', hz', he⟩ := h2
      have h3 : z' = z := hj.injective he
      subst h3
      rw [hbdS] at hz'
      obtain ⟨w, hw, rfl⟩ := hz'
      have h4 : ι w ∈ ι '' C := hmeet ▸ ⟨⟨w, rfl⟩, hz⟩
      obtain ⟨v, hv, he'⟩ := h4
      have h5 : v = w := hιi he'
      exact hw.2 (h5 ▸ hv)
    have hrange : ∀ D ∈ 𝓓, D ∩ range (j ∘ ι) = D ∩ range j := fun D hD => by
      ext y
      constructor
      · rintro ⟨h1, w, rfl⟩
        exact ⟨h1, _, rfl⟩
      · rintro ⟨h1, z, rfl⟩
        refine ⟨h1, ?_⟩
        have h2 : z ∈ range ι ∪ Δ := hcov' ▸ mem_univ z
        rcases h2 with ⟨w, rfl⟩ | h2
        · exact ⟨w, rfl⟩
        · exact absurd (h𝓓u ▸ (⟨D, hD, h1⟩ : j z ∈ ⋃₀ 𝓓)) (Set.disjoint_left.mp hΔK ⟨z, h2, rfl⟩)
    have hΔj : IsClosedDisc (j '' Δ) := by
      obtain ⟨φ⟩ := id hΔ
      exact ⟨φ.trans (hj.isEmbedding.homeomorphImage Δ)⟩
    have hΔr : j '' Δ ∩ range (j ∘ ι) = (j ∘ ι) '' C := by
      ext y
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, w, he⟩
        have he' : ι w = z := hj.injective he
        have h4 : ι w ∈ ι '' C := hmeet ▸ ⟨⟨w, rfl⟩, he' ▸ hz⟩
        obtain ⟨v, hv, h5⟩ := h4
        exact ⟨v, hv, by simp only [Function.comp, h5, he']⟩
      · rintro ⟨w, hw, rfl⟩
        have h1 : ι w ∈ range ι ∩ Δ := hmeet ▸ mem_image_of_mem ι hw
        exact ⟨⟨_, h1.2, rfl⟩, w, rfl⟩
    have hnotin : j '' Δ ∉ 𝓓 := fun h' => by
      obtain ⟨y, hy⟩ := hΔ.nonempty_discInt
      exact Set.disjoint_left.mp hΔK ⟨y, hy.1, rfl⟩ (h𝓓u ▸ (⟨_, h', ⟨y, hy.1, rfl⟩⟩ : j y ∈ ⋃₀ 𝓓))
    refine ⟨T, _, j ∘ ι, K ∪ j '' Δ, hT, hj.comp hι, hK.union (hj.isClosedMap _ hΔ.isClosed), ?_, ?_, fun hc => hconn ?_,
      insert (j '' Δ) 𝓓, h𝓓f.insert _, ?_, ?_, ?_⟩
    rotate_left 3
    · rw [sUnion_insert, h𝓓u, union_comm]
    · rintro D (rfl | hD)
      · refine ⟨hΔj, ?_, ?_⟩
        · rw [hΔr]
          exact (isPreconnected_connectedComponentIn).image _ (hj.comp hι).continuous.continuousOn
        · rw [hΔr]
          exact ⟨_, x, mem_connectedComponentIn hxb, rfl⟩
      · rw [hrange D hD]
        exact h𝓓d D hD
    · have hdK : ∀ D ∈ 𝓓, Disjoint (j '' Δ) D := fun D hD =>
        hΔK.mono_right (h𝓓u ▸ subset_sUnion_of_mem hD)
      rintro D (rfl | hD) D' (rfl | hD') hne
      · exact absurd rfl hne
      · exact hdK D' hD'
      · exact (hdK D hD).symm
      · exact h𝓓j D hD D' hD' hne
    rotate_left 2
    · have hCne : (ι '' C).Nonempty := ⟨ι x, x, mem_connectedComponentIn hxb, rfl⟩
      obtain ⟨y, hy⟩ := hCne
      have hy' : y ∈ range ι ∩ Δ := hmeet ▸ hy
      have h1 : IsPreconnected (range ι) := isPreconnected_range hι.continuous
      have h2 : IsPreconnected Δ := by
        obtain ⟨φ⟩ := id hΔ
        have : Δ = range fun t => (φ t).1 := by
          ext z
          constructor
          · intro hz
            exact ⟨φ.symm ⟨z, hz⟩, by simp⟩
          · rintro ⟨t, rfl⟩
            exact (φ t).2
        rw [this]
        have : PreconnectedSpace ClosedUnitDisc := Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
        exact isPreconnected_range (continuous_subtype_val.comp φ.continuous)
      have h3 := h1.union' ⟨y, hy'.1, hy'.2⟩ h2
      rw [hcov'] at h3
      exact { toPreconnectedSpace := ⟨h3⟩, toNonempty := ⟨y⟩ }
    · rw [eq_univ_iff_forall]
      intro y
      have h1 : y ∈ range j ∪ K := hu ▸ mem_univ y
      rcases h1 with ⟨z, rfl⟩ | h1
      · have h2 : z ∈ range ι ∪ Δ := hcov' ▸ mem_univ z
        rcases h2 with ⟨w, rfl⟩ | h2
        · exact .inl ⟨w, rfl⟩
        · exact .inr (.inr ⟨z, h2, rfl⟩)
      · exact .inr (.inl h1)
    · ext y
      constructor
      · rintro ⟨⟨w, rfl⟩, h1 | ⟨z, hz, he⟩⟩
        · have h2 : (j ∘ ι) w ∈ j '' bd S' := hi ▸ ⟨⟨_, rfl⟩, h1⟩
          obtain ⟨z, hz, he⟩ := h2
          rw [hbdS] at hz
          obtain ⟨v, hv, rfl⟩ := hz
          have : v = w := hιi (hj.injective he)
          subst this
          exact ⟨v, hv.1, rfl⟩
        · have h3 : ι w = z := hj.injective he.symm
          have h4 : ι w ∈ ι '' C := hmeet ▸ ⟨⟨w, rfl⟩, h3 ▸ hz⟩
          obtain ⟨v, hv, he'⟩ := h4
          have : v = w := hιi he'
          subst this
          exact ⟨v, hCb hv, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        refine ⟨⟨w, rfl⟩, ?_⟩
        by_cases hwC : w ∈ C
        · have h1 : ι w ∈ range ι ∩ Δ := hmeet ▸ mem_image_of_mem ι hwC
          exact .inr ⟨_, h1.2, rfl⟩
        · have h1 : j (ι w) ∈ range j ∩ K := hi ▸ mem_image_of_mem j (hbdS ▸ ⟨w, ⟨hw, hwC⟩, rfl⟩)
          exact .inl h1.2
theorem exists_capAll_discs (S : Type) [TopologicalSpace S] (hS : IsSurface S) :
    ∃ (T : Type) (_ : TopologicalSpace T) (j : S → T) (K : Set T), IsClosedSurface T ∧
      IsClosedEmbedding j ∧ IsClosed K ∧ range j ∪ K = univ ∧ range j ∩ K = j '' bd S ∧
      (ConnectedSpace S → ConnectedSpace T) ∧
      ∃ 𝓓 : Set (Set T), 𝓓.Finite ∧ ⋃₀ 𝓓 = K ∧ (∀ D ∈ 𝓓, IsClosedDisc D ∧ IsPreconnected (D ∩ range j) ∧ (D ∩ range j).Nonempty) ∧
        ∀ D ∈ 𝓓, ∀ D' ∈ 𝓓, D ≠ D' → Disjoint D D' := by
  classical
  have hf := (cuff_statement S hS).2.1
  refine exists_capAll_aux _ S hf.toFinset.toList rfl hS (fun F hF => ?_) fun x hx => ?_
  · have hF' : F ∈ cuffs S := by simpa using hF
    obtain ⟨x, hx, rfl⟩ := hF'
    exact ⟨isPreconnected_connectedComponentIn, connectedComponentIn_subset _ _⟩
  · have hm : connectedComponentIn (bd S) x ∈ hf.toFinset.toList := by
      rw [Finset.mem_toList, Set.Finite.mem_toFinset]
      exact ⟨x, hx, rfl⟩
    exact mem_biUnion hm (mem_connectedComponentIn hx)
theorem exists_capAll (S : Type) [TopologicalSpace S] (hS : IsSurface S) :
    ∃ (T : Type) (_ : TopologicalSpace T) (j : S → T) (K : Set T), IsClosedSurface T ∧
      IsClosedEmbedding j ∧ IsClosed K ∧ range j ∪ K = univ ∧ range j ∩ K = j '' bd S ∧
      (ConnectedSpace S → ConnectedSpace T) := by
  obtain ⟨T, t, j, K, h1, h2, h3, h4, h5, h6, -⟩ := exists_capAll_discs S hS
  exact ⟨T, t, j, K, h1, h2, h3, h4, h5, h6⟩
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric

variable {Y : Type} [TopologicalSpace Y]
variable {a b c : ℕ} {f : ℕ × ℂ → Y}
theorem simplerWellFounded : SimplerWellFoundedStatement := by
  classical
  let rk : (Σ X : Type, TopologicalSpace X) → ℕ := fun X =>
    sInf {n | ∃ a b c, 4 * a + 2 * b + c = n ∧ @Nonempty (@Homeomorph X.1 (SurfaceModel a b c) X.2 _)}
  refine Subrelation.wf (r := InvImage (· < ·) rk) ?_ (InvImage.wf rk Nat.lt_wfRel.wf)
  rintro ⟨X, tX⟩ ⟨Y, tY⟩ ⟨a, b, c, a', b', c', ⟨e⟩, ⟨e'⟩, -, -, h⟩
  have h1 : rk ⟨X, tX⟩ ≤ 4 * a + 2 * b + c := Nat.sInf_le ⟨a, b, c, rfl, ⟨e⟩⟩
  have h2 : rk ⟨Y, tY⟩ = 4 * a' + 2 * b' + c' := by
    refine le_antisymm (Nat.sInf_le ⟨a', b', c', rfl, ⟨e'⟩⟩) ?_
    refine le_csInf ⟨_, a', b', c', rfl, ⟨e'⟩⟩ ?_
    rintro _ ⟨a₂, b₂, c₂, rfl, ⟨e₂⟩⟩
    obtain ⟨h3, h4, -⟩ := (modelCriterion.2 a' b' c' a₂ b₂ c₂).mp ⟨e'.symm.trans e₂⟩
    omega
  show rk ⟨X, tX⟩ < rk ⟨Y, tY⟩
  omega
end GraphMinor.Surface
end
section
namespace GraphMinor.GM19
open Set Function Topology GraphMinor.Surface

section Homeo
theorem IsInteriorPoint.image_homeo {S : Type} {T : Type} [TopologicalSpace S]
    [TopologicalSpace T] (h : S ≃ₜ T) {x : S} (hx : IsInteriorPoint x) : IsInteriorPoint (h x) := by
  obtain ⟨U, hU, hx, ⟨e⟩⟩ := hx
  exact ⟨h '' U, h.isOpenMap U hU, mem_image_of_mem h hx, ⟨(h.image U).symm.trans e⟩⟩
theorem image_bd {S : Type} {T : Type} [TopologicalSpace S] [TopologicalSpace T] (h : S ≃ₜ T) :
    h '' bd S = bd T := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ hy
    exact hx (by simpa using IsInteriorPoint.image_homeo h.symm hy)
  · intro hy
    refine ⟨h.symm y, fun hx ↦ hy ?_, by simp⟩
    simpa using IsInteriorPoint.image_homeo h hx
variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
theorem cuffs_eq_image (h : S ≃ₜ T) : cuffs T = (fun C ↦ h '' C) '' cuffs S := by
  ext C
  simp only [cuffs, componentsIn, mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [← image_bd h] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
    rw [← image_bd h]
    exact h.image_connectedComponentIn hx
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨h x, by rw [← image_bd h]; exact mem_image_of_mem h hx, ?_⟩
    rw [← image_bd h]
    exact (h.image_connectedComponentIn hx).symm
theorem numCuffs_eq (h : S ≃ₜ T) : numCuffs S = numCuffs T := by
  have hinj : Injective fun C : Set S ↦ h '' C := image_injective.2 h.injective
  rw [numCuffs, numCuffs, cuffs_eq_image h, ncard_image_of_injective _ hinj]
def IsCappedSurface.ofHomeo {Shat : Type} [TopologicalSpace Shat] (h : T ≃ₜ S)
    (cap : IsCappedSurface S Shat) : IsCappedSurface T Shat where
  isSurface := cap.isSurface
  connected := cap.connected
  bd_empty := cap.bd_empty
  emb := cap.emb ∘ h
  isEmbedding := cap.isEmbedding.comp h.isEmbedding
  cuffDisc Θ := cap.cuffDisc (h '' Θ)
  cuffDisc_closedDisc Θ hΘ := cap.cuffDisc_closedDisc _ (by
    rw [cuffs_eq_image h]; exact mem_image_of_mem _ hΘ)
  cuffDisc_bd Θ hΘ := by
    rw [cap.cuffDisc_bd _ (by rw [cuffs_eq_image h]; exact mem_image_of_mem _ hΘ), image_image,
      image_comp]
    simp [image_image]
  cuffDisc_disjoint Θ₁ hΘ₁ Θ₂ hΘ₂ hne := cap.cuffDisc_disjoint _
    (by rw [cuffs_eq_image h]; exact mem_image_of_mem _ hΘ₁) _
    (by rw [cuffs_eq_image h]; exact mem_image_of_mem _ hΘ₂)
    fun he ↦ hne (image_injective.2 h.injective he)
  compl_eq := by
    rw [h.surjective.range_comp, cap.compl_eq, cuffs_eq_image h, biUnion_image]
theorem IsSimplerThan.of_homeo {Z : Type} [TopologicalSpace Z] (hZ : IsSimplerThan Z S)
    (h : S ≃ₜ T) : IsSimplerThan Z T := by
  obtain ⟨a, b, c, a', b', c', h₁, ⟨h₂⟩, h₃⟩ := hZ
  exact ⟨a, b, c, a', b', c', h₁, ⟨h.symm.trans h₂⟩, h₃⟩
end Homeo
structure CappedScheme (β : Type) : Type 1 where
  S : Type
  Shat : Type
  [iS : TopologicalSpace S]
  [iH : TopologicalSpace Shat]
  cap : IsCappedSurface S Shat
  χ : ColourScheme S β
instance {β : Type} (X : CappedScheme β) : TopologicalSpace X.S := X.iS
instance {β : Type} (X : CappedScheme β) : TopologicalSpace X.Shat := X.iH
noncomputable def CappedScheme.key {β : Type} (D : CappedScheme β) :
    WQOKey β × WQOKey β :=
  (⟨D.χ.Ω3.norm, QuasiOrder.norm_isWQO D.χ.isWQO_3⟩, ⟨D.χ.Ω2.norm, QuasiOrder.norm_isWQO D.χ.isWQO_2⟩)
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Function Topology GraphMinor.Surface

variable {S : Type} [TopologicalSpace S]
structure IsThinning (Φ : Frame S) (Γ : Painting S) (h : S ≃ₜ S) (Γ' : Painting S)
    (s : Set S → Set S) : Prop where
  null : HasNullSignature h
  null_symm : HasNullSignature h.symm
  V_eq : Γ'.V = h '' Γ.V
  fits : Γ'.Fits Φ
  three : ∀ e ∈ Γ.E, (tilde e).ncard = 3 →
    s e ∈ Γ'.E ∧ tilde (s e) = h '' tilde e ∧ Γ'.γ (s e) = (Γ.γ e).map h
  three_inj : InjOn s {e ∈ Γ.E | (tilde e).ncard = 3}
  three_surj : ∀ e' ∈ Γ'.E, (tilde e').ncard = 3 → ∃ e ∈ Γ.E, (tilde e).ncard = 3 ∧ s e = e'
  two : ∀ e ∈ Γ.E, (tilde e).ncard = 2 → h '' e ∈ Γ'.E
  internal_γ : ∀ e ∈ Γ.E, (tilde e).ncard = 2 → Painting.IsInternal e →
    Γ'.γ (h '' e) = (Γ.γ e).map h
  border_γ : ∀ e ∈ Γ.E, Painting.IsBorder e →
    Γ'.γ (h '' e) = (Γ.γ e).map h ∨ Γ'.γ (h '' e) = ((Γ.γ e).map h).reverse
  rest : ∀ e' ∈ Γ'.E, (tilde e').ncard = 2 → (∃ e ∈ Γ.E, (tilde e).ncard = 2 ∧ h '' e = e') ∨
    (Painting.IsInternal e' ∧ ∃ c ∈ Γ.E, (tilde c).ncard = 3 ∧ tilde e' ⊆ h '' tilde c)
  short : ∀ t ∈ Φ.shortSides, ∃ e ∈ Γ.E, h '' e = t
def Theorem21TopologyStatement : Prop :=
  ∀ (S : Type) [TopologicalSpace S], IsSurface S → ConnectedSpace S →
    ∃ Φ : Frame S, ∀ Γ : Painting S, Γ.IsInternallyThreeConnected →
      ∃ (h : S ≃ₜ S) (Γ' : Painting S) (s : Set S → Set S), IsThinning Φ Γ h Γ' s
namespace QuasiOrder
def labelOrder (Ω : Type) [Preorder Ω] : QuasiOrder (Ω × Fin 6) where
  E := univ
  le x y := x.1 ≤ y.1 ∧ x.2 = y.2
  refl _ _ := ⟨le_rfl, rfl⟩
  trans _ _ _ _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
theorem labelOrder_isWQO (Ω : Type) [Preorder Ω] [WellQuasiOrderedLE Ω] :
    (labelOrder Ω).IsWQO := fun f _ ↦
  ((wellQuasiOrdered_le (α := Ω)).prod (Finite.wellQuasiOrdered (Eq : Fin 6 → Fin 6 → Prop))) f
def pointOrder {α : Type} (x : α) : QuasiOrder α where
  E := {x}
  le := Eq
  refl _ _ := rfl
  trans _ _ _ _ _ _ h₁ h₂ := h₁.trans h₂
theorem pointOrder_isWQO {α : Type} (x : α) : (pointOrder x).IsWQO := fun f hf ↦
  ⟨0, 1, Nat.zero_lt_one, (hf 0).trans (hf 1).symm⟩
end QuasiOrder
theorem continuous_cuffPoint {Θ : Set S} (f : Circle ≃ₜ Θ) : Continuous (cuffPoint f) :=
  continuous_subtype_val.comp (f.continuous.comp Circle.exp.continuous)
noncomputable def revParam {Θ : Set S} (f : Circle ≃ₜ Θ) : Circle ≃ₜ Θ :=
  (Homeomorph.inv Circle).trans f
theorem cuffPoint_revParam {Θ : Set S} (f : Circle ≃ₜ Θ) (t : ℝ) :
    cuffPoint (revParam f) t = cuffPoint f (-t) := by
  simp [cuffPoint, revParam, Circle.exp_neg]
theorem revParam_revParam {Θ : Set S} (f : Circle ≃ₜ Θ) : revParam (revParam f) = f := by
  ext x
  simp [revParam]
theorem ImmediatelyPrecedes.null {α : S ≃ₜ S} (hα : HasNullSignature α) {Θ : Set S}
    (hΘ : Θ ∈ cuffs S) {f : Circle ≃ₜ Θ} {n : S} {A : Set S} (h : ImmediatelyPrecedes f n A) :
    ImmediatelyPrecedes f (α n) (α '' A) := by
  obtain ⟨g, ⟨l, hlc, hlm, hl⟩, hg⟩ := hα Θ f hΘ
  obtain ⟨t₀, t₁, h01, h02, hn, rfl⟩ := h
  have hcp : ∀ t, α (cuffPoint f t) = cuffPoint f (l t) := fun t ↦ by
    simp only [cuffPoint]
    rw [hg, hl]
  have hIoo : l '' Ioo t₀ t₁ = Ioo (l t₀) (l t₁) := by
    apply Subset.antisymm
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨hlm ht.1, hlm ht.2⟩
    · exact intermediate_value_Ioo h01.le hlc.continuousOn
  refine ⟨l t₀, l t₁, hlm h01, ?_, by rw [← hcp, hn], ?_⟩
  · have := hlm.monotone h02
    rwa [lift_period hlc hlm hl] at this
  · rw [← hIoo, image_image, image_image]
    exact image_congr fun t _ ↦ hcp t
theorem ImmediatelyPrecedes.reverse [T2Space S] {Θ : Set S} {f : Circle ≃ₜ Θ} {n m : S} {A : Set S}
    (h : ImmediatelyPrecedes f n A) (hm : m ∈ tilde A) (hne : m ≠ n) :
    ImmediatelyPrecedes (revParam f) m A := by
  obtain ⟨t₀, t₁, h01, h02, rfl, rfl⟩ := h
  have hc := continuous_cuffPoint f
  have hcl : closure (cuffPoint f '' Ioo t₀ t₁) ⊆ cuffPoint f '' Icc t₀ t₁ :=
    closure_minimal (image_mono Ioo_subset_Icc_self) (isCompact_Icc.image hc).isClosed
  obtain ⟨t, ht, rfl⟩ := hcl hm.1
  have ht0 : t ≠ t₀ := fun h ↦ hne (by rw [h])
  have ht1 : t = t₁ := by
    by_contra hn'
    refine hm.2 (mem_image_of_mem _ ⟨lt_of_le_of_ne ht.1 ht0.symm, lt_of_le_of_ne ht.2 hn'⟩)
  subst ht1
  refine ⟨-t, -t₀, neg_lt_neg h01, by linarith, ?_, ?_⟩
  · rw [cuffPoint_revParam, neg_neg]
  · ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨-u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, by rw [cuffPoint_revParam, neg_neg]⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨-u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, by rw [cuffPoint_revParam]⟩
theorem null_mem {α : S ≃ₜ S} (hα : HasNullSignature α) {Θ : Set S} (hΘ : Θ ∈ cuffs S)
    (hO : IsOArc Θ) {a : S} (ha : a ∈ Θ) : α a ∈ Θ := by
  obtain ⟨f⟩ := hO
  obtain ⟨g, -, hg⟩ := hα Θ f hΘ
  have := hg (f.symm ⟨a, ha⟩)
  simp only [Homeomorph.apply_symm_apply] at this
  rw [this]
  exact (f _).2
theorem tilde_image_homeo (h : S ≃ₜ S) (e : Set S) : tilde (h '' e) = h '' tilde e := by
  rw [tilde, tilde, ← h.image_closure, image_sdiff h.injective]
theorem ncard_tilde_image (h : S ≃ₜ S) (e : Set S) :
    (tilde (h '' e)).ncard = (tilde e).ncard := by
  rw [tilde_image_homeo, ncard_image_of_injective _ h.injective]
theorem isBorder_image (h : S ≃ₜ S) {e : Set S} :
    Painting.IsBorder (h '' e) ↔ Painting.IsBorder e := by
  have hset : h '' e ∩ bd S = h '' (e ∩ bd S) := by
    conv_lhs => rw [← image_bd h]
    exact (image_inter h.injective).symm
  simp only [Painting.IsBorder]
  rw [hset, image_nonempty]
theorem isInternal_iff_not_border {e : Set S} : Painting.IsInternal e ↔ ¬ Painting.IsBorder e := by
  rw [Painting.IsInternal, Painting.IsBorder, not_nonempty_iff_eq_empty, disjoint_iff_inter_eq_empty]
theorem size_two_of_border (Γ : Painting S) {e : Set S} (he : e ∈ Γ.E)
    (hb : Painting.IsBorder e) : (tilde e).ncard = 2 :=
  (Γ.border_edge e he hb).1
theorem internal_of_three (Γ : Painting S) {e : Set S} (he : e ∈ Γ.E) (h3 : (tilde e).ncard = 3) :
    Painting.IsInternal e := by
  rw [isInternal_iff_not_border]
  intro hb
  have := size_two_of_border Γ he hb
  omega
namespace IsThinning
variable {Φ : Frame S} {Γ Γ' : Painting S} {h : S ≃ₜ S} {s : Set S → Set S}
theorem size_s (T : IsThinning Φ Γ h Γ' s) {e : Set S} (he : e ∈ Γ.E) (h3 : (tilde e).ncard = 3) :
    (tilde (s e)).ncard = 3 := by
  rw [(T.three e he h3).2.1, ncard_image_of_injective _ h.injective, h3]
noncomputable def edge (Γ : Painting S) (h : S ≃ₜ S) (s : Set S → Set S) (e : Set S) : Set S :=
  open Classical in if (tilde e).ncard = 3 then s e else h '' e
theorem edge_three {e : Set S} (h3 : (tilde e).ncard = 3) : edge Γ h s e = s e := if_pos h3
theorem edge_two {e : Set S} (h2 : (tilde e).ncard = 2) : edge Γ h s e = h '' e :=
  if_neg (by omega)
theorem edge_mem (T : IsThinning Φ Γ h Γ' s) {e : Set S} (he : e ∈ Γ.E) :
    edge Γ h s e ∈ Γ'.E := by
  rcases Γ.size_cases he with h2 | h3
  · rw [edge_two h2]
    exact T.two e he h2
  · rw [edge_three h3]
    exact (T.three e he h3).1
theorem edge_size (T : IsThinning Φ Γ h Γ' s) {e : Set S} (he : e ∈ Γ.E) :
    (tilde (edge Γ h s e)).ncard = (tilde e).ncard := by
  rcases Γ.size_cases he with h2 | h3
  · rw [edge_two h2, ncard_tilde_image]
  · rw [edge_three h3, T.size_s he h3, h3]
theorem edge_inj (T : IsThinning Φ Γ h Γ' s) {e₁ e₂ : Set S} (h₁ : e₁ ∈ Γ.E) (h₂ : e₂ ∈ Γ.E)
    (he : edge Γ h s e₁ = edge Γ h s e₂) : e₁ = e₂ := by
  have hsz : (tilde e₁).ncard = (tilde e₂).ncard := by
    rw [← T.edge_size h₁, ← T.edge_size h₂, he]
  rcases Γ.size_cases h₁ with h2 | h3
  · rw [edge_two h2, edge_two (hsz ▸ h2)] at he
    exact image_injective.2 h.injective he
  · rw [edge_three h3, edge_three (hsz ▸ h3)] at he
    exact T.three_inj ⟨h₁, h3⟩ ⟨h₂, hsz ▸ h3⟩ he
theorem skAdj_symm (T : IsThinning Φ Γ h Γ' s) {a b : S} (hab : Γ'.skAdj.Adj a b) :
    Γ.skAdj.Adj (h.symm a) (h.symm b) := by
  obtain ⟨hne, ha, hb, e', he', hae, hbe⟩ := hab
  have hV : ∀ {x}, x ∈ Γ'.V → h.symm x ∈ Γ.V := fun {x} hx ↦ by
    rw [T.V_eq] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simpa using hy
  have hsym : ∀ {X : Set S} {x}, x ∈ h '' X → h.symm x ∈ X := fun {X x} hx ↦ by
    obtain ⟨y, hy, rfl⟩ := hx
    simpa using hy
  refine ⟨fun he ↦ hne (h.symm.injective he), hV ha, hV hb, ?_⟩
  rcases Γ'.size_cases he' with h2 | h3
  · rcases T.rest e' he' h2 with ⟨e, he, -, rfl⟩ | ⟨-, c, hc, -, hsub⟩
    · rw [tilde_image_homeo] at hae hbe
      exact ⟨e, he, hsym hae, hsym hbe⟩
    · exact ⟨c, hc, hsym (hsub hae), hsym (hsub hbe)⟩
  · obtain ⟨e, he, h3', rfl⟩ := T.three_surj e' he' h3
    rw [(T.three e he h3').2.1] at hae hbe
    exact ⟨e, he, hsym hae, hsym hbe⟩
theorem side_of_border (T : IsThinning Φ Γ h Γ' s) {y : Set S} (hy : y ∈ Γ'.E)
    (hb : Painting.IsBorder y) : ∃ t ∈ Φ.sides, y ⊆ t := by
  have hsub : y ⊆ bd S \ Φ.V := fun x hx ↦
    ⟨(Γ'.border_edge y hy hb).2 hx, fun hV ↦ (hy.2.1 hx).2 (T.fits.V_subset hV)⟩
  obtain ⟨t, ht, hyt⟩ := exists_arcComp_superset hy.2.2.1 hsub
  exact ⟨t, ht, hyt⟩
end IsThinning
variable {Ω : Type} [Preorder Ω]
open Classical in
noncomputable def thinColour (Φ : Frame S) (Γ Γ' : Painting S) (h : S ≃ₜ S) (s : Set S → Set S)
    (φ : Set S → Ω) (x₀ : Ω) (e' : Set S) : Ω × Fin 6 :=
  if h₃ : ∃ e ∈ Γ.E, (tilde e).ncard = 3 ∧ s e = e' then (φ h₃.choose, 4)
  else if e' ∈ Φ.shortSides then (x₀, 5)
  else if h₂ : ∃ e ∈ Γ.E, (tilde e).ncard = 2 ∧ h '' e = e' then
    (φ h₂.choose, if Painting.IsInternal e' then 3
      else if Γ'.γ e' = (Γ.γ h₂.choose).map h then 2 else 0)
  else (x₀, 1)
section Colour
variable {Φ : Frame S} {Γ Γ' : Painting S} {h : S ≃ₜ S} {s : Set S → Set S}
  {φ : Set S → Ω} {x₀ : Ω}
theorem thinColour_three (T : IsThinning Φ Γ h Γ' s) {e : Set S} (he : e ∈ Γ.E)
    (h3 : (tilde e).ncard = 3) : thinColour Φ Γ Γ' h s φ x₀ (s e) = (φ e, 4) := by
  have hex : ∃ c ∈ Γ.E, (tilde c).ncard = 3 ∧ s c = s e := ⟨e, he, h3, rfl⟩
  rw [thinColour, dif_pos hex]
  have hc := hex.choose_spec
  rw [T.three_inj ⟨hc.1, hc.2.1⟩ ⟨he, h3⟩ hc.2.2]
theorem no_three_of_size (T : IsThinning Φ Γ h Γ' s) {e' : Set S} (h2 : (tilde e').ncard = 2) :
    ¬ ∃ e ∈ Γ.E, (tilde e).ncard = 3 ∧ s e = e' := by
  rintro ⟨e, he, h3, rfl⟩
  have := T.size_s he h3
  omega
theorem thinColour_short (T : IsThinning Φ Γ h Γ' s) {t : Set S} (ht : t ∈ Φ.shortSides) :
    thinColour Φ Γ Γ' h s φ x₀ t = (x₀, 5) := by
  rw [thinColour, dif_neg (no_three_of_size T (Φ.side_shape t ht.1).1), if_pos ht]
open Classical in
theorem thinColour_two (T : IsThinning Φ Γ h Γ' s) {e : Set S} (he : e ∈ Γ.E)
    (h2 : (tilde e).ncard = 2) (hs : h '' e ∉ Φ.shortSides) :
    thinColour Φ Γ Γ' h s φ x₀ (h '' e) = (φ e, if Painting.IsInternal (h '' e) then 3
      else if Γ'.γ (h '' e) = (Γ.γ e).map h then 2 else 0) := by
  classical
  have hex : ∃ c ∈ Γ.E, (tilde c).ncard = 2 ∧ h '' c = h '' e := ⟨e, he, h2, rfl⟩
  rw [thinColour, dif_neg (no_three_of_size T (by rw [ncard_tilde_image, h2])), if_neg hs, dif_pos hex]
  have hc : hex.choose = e := image_injective.2 h.injective hex.choose_spec.2.2
  rw [hc]
theorem thinColour_cases (T : IsThinning Φ Γ h Γ' s) {e' : Set S} (he' : e' ∈ Γ'.E)
    (h2 : (tilde e').ncard = 2) :
    e' ∈ Φ.shortSides ∨
    (∃ e ∈ Γ.E, (tilde e).ncard = 2 ∧ h '' e = e' ∧ e' ∉ Φ.shortSides) ∨
    (thinColour Φ Γ Γ' h s φ x₀ e').2 = 1 := by
  classical
  by_cases hs : e' ∈ Φ.shortSides
  · exact Or.inl hs
  by_cases hex : ∃ e ∈ Γ.E, (tilde e).ncard = 2 ∧ h '' e = e'
  · obtain ⟨e, he, h2', rfl⟩ := hex
    exact Or.inr (Or.inl ⟨e, he, h2', rfl, hs⟩)
  · refine Or.inr (Or.inr ?_)
    rw [thinColour, dif_neg (no_three_of_size T h2), if_neg hs, dif_neg hex]
theorem eq_of_subset_short (T : IsThinning Φ Γ h Γ' s) {y t : Set S} (hy : y ∈ Γ'.E)
    (ht : t ∈ Φ.shortSides) (hsub : y ⊆ t) : y = t := by
  obtain ⟨x, hx⟩ := hy.1
  exact arcComp_eq_of_mem hy (T.fits.short_sides ht) hx (hsub hx)
end Colour
noncomputable def thinScheme [WellQuasiOrderedLE Ω] (hS : IsSurface S) (hc : ConnectedSpace S)
    (Φ : Frame S) (x₀ : Ω) : ColourScheme S (Ω × Fin 6) :=
  open Classical in
  { isSurface := hS
    connected := hc
    Φ := Φ
    Ω2 := QuasiOrder.labelOrder Ω
    Ω3 := QuasiOrder.labelOrder Ω
    ΩS := fun t ↦ if t ∈ Φ.shortSides then QuasiOrder.pointOrder (x₀, 5)
      else QuasiOrder.labelOrder Ω
    shortElem := fun _ ↦ (x₀, 5)
    isWQO_2 := QuasiOrder.labelOrder_isWQO Ω
    isWQO_3 := QuasiOrder.labelOrder_isWQO Ω
    isWQO_S := fun t _ ↦ by
      split_ifs
      · exact QuasiOrder.pointOrder_isWQO _
      · exact QuasiOrder.labelOrder_isWQO Ω
    short_singleton := fun t ht ↦ by
      rw [if_pos ht]
      rfl }
noncomputable def thinPainting [WellQuasiOrderedLE Ω] {Φ : Frame S} {Γ Γ' : Painting S}
    {h : S ≃ₜ S} {s : Set S → Set S} (T : IsThinning Φ Γ h Γ' s) (hS : IsSurface S)
    (hc : ConnectedSpace S) (φ : Set S → Ω) (x₀ : Ω) : ColouredPainting (thinScheme hS hc Φ x₀) where
  Γ := Γ'
  φ := thinColour Φ Γ Γ' h s φ x₀
  fits := T.fits
  internal_2_mem _ _ _ _ := mem_univ _
  internal_3_mem _ _ _ _ := mem_univ _
  border_mem e he t ht hb := by
    classical
    by_cases hs : t ∈ Φ.shortSides
    · have heq := eq_of_subset_short T he hs hb.2
      change _ ∈ (if t ∈ Φ.shortSides then QuasiOrder.pointOrder (x₀, 5)
        else QuasiOrder.labelOrder Ω).E
      rw [if_pos hs, heq, thinColour_short T hs]
      rfl
    · change _ ∈ (if t ∈ Φ.shortSides then QuasiOrder.pointOrder (x₀, 5)
        else QuasiOrder.labelOrder Ω).E
      rw [if_neg hs]
      exact mem_univ _
section Pull
variable [WellQuasiOrderedLE Ω] {Φ : Frame S} {Γ₁ Γ₁' Γ₂ Γ₂' : Painting S} {h₁ h₂ : S ≃ₜ S}
  {s₁ s₂ : Set S → Set S} {φ₁ φ₂ : Set S → Ω} {x₀ : Ω}
def SameDir (Γ₁ Γ₁' Γ₂ Γ₂' : Painting S) (h₁ h₂ : S ≃ₜ S) (e f y z : Set S) : Prop :=
  (Γ₁'.γ y = (Γ₁.γ e).map h₁ ∧ Γ₂'.γ z = (Γ₂.γ f).map h₂) ∨
  (Γ₁'.γ y = ((Γ₁.γ e).map h₁).reverse ∧ Γ₂'.γ z = ((Γ₂.γ f).map h₂).reverse ∧
    Painting.IsBorder e)
theorem exists_partner (hS : IsSurface S) (hc : ConnectedSpace S)
    (T₁ : IsThinning Φ Γ₁ h₁ Γ₁' s₁) (T₂ : IsThinning Φ Γ₂ h₂ Γ₂' s₂)
    (hshort : ∀ t ∈ Φ.shortSides, ∀ e₁ ∈ Γ₁.E, ∀ e₂ ∈ Γ₂.E, h₁ '' e₁ = t → h₂ '' e₂ = t →
      φ₁ e₁ ≤ φ₂ e₂ ∧ (Γ₁'.γ t = (Γ₁.γ e₁).map h₁ ↔ Γ₂'.γ t = (Γ₂.γ e₂).map h₂))
    {σv : S → Set S} {σe : Set S → Set S}
    (hσ : IsColouredLinearInflation (thinScheme hS hc Φ x₀) (thinPainting T₁ hS hc φ₁ x₀)
      (thinPainting T₂ hS hc φ₂ x₀) σv σe)
    {e : Set S} (he : e ∈ Γ₁.E) :
    ∃ f ∈ Γ₂.E, (tilde f).ncard = (tilde e).ncard ∧ φ₁ e ≤ φ₂ f ∧
      σe (IsThinning.edge Γ₁ h₁ s₁ e) = IsThinning.edge Γ₂ h₂ s₂ f ∧
      SameDir Γ₁ Γ₁' Γ₂ Γ₂' h₁ h₂ e f (IsThinning.edge Γ₁ h₁ s₁ e) (IsThinning.edge Γ₂ h₂ s₂ f) := by
  classical
  have hmem : ∀ {y}, y ∈ Γ₁'.E → σe y ∈ Γ₂'.E := fun {y} hy ↦ hσ.isInflation.edge_mem y hy
  have hsz : ∀ {y}, y ∈ Γ₁'.E → (tilde (σe y)).ncard = (tilde y).ncard := fun {y} hy ↦
    hσ.isInflation.edge_size y hy
  rcases Γ₁.size_cases he with h2 | h3
  · have hy₁ : h₁ '' e ∈ Γ₁'.E := T₁.two e he h2
    have hy2 : (tilde (h₁ '' e)).ncard = 2 := by rw [ncard_tilde_image, h2]
    have hz2 : (tilde (σe (h₁ '' e))).ncard = 2 := by rw [hsz hy₁, hy2]
    have hedge : IsThinning.edge Γ₁ h₁ s₁ e = h₁ '' e := IsThinning.edge_two h2
    rw [hedge]
    have partner : ∀ c : Fin 6, c ≠ 1 → c ≠ 5 →
        (thinColour Φ Γ₂ Γ₂' h₂ s₂ φ₂ x₀ (σe (h₁ '' e))).2 = c →
        ∃ f ∈ Γ₂.E, (tilde f).ncard = 2 ∧ h₂ '' f = σe (h₁ '' e) ∧ σe (h₁ '' e) ∉ Φ.shortSides := by
      intro c hc1 hc5 hlab
      rcases thinColour_cases (φ := φ₂) (x₀ := x₀) T₂ (hmem hy₁) hz2 with hs | hf | h1
      · rw [thinColour_short T₂ hs] at hlab
        exact absurd hlab.symm hc5
      · exact hf
      · exact absurd (hlab.symm.trans h1) hc1
    by_cases hb : Painting.IsBorder e
    · have hyb : Painting.IsBorder (h₁ '' e) := (isBorder_image h₁).2 hb
      by_cases hsh : h₁ '' e ∈ Φ.shortSides
      · obtain ⟨hzb, hzs⟩ := hσ.respects _ hy₁ hyb
        have hzsub : σe (h₁ '' e) ⊆ h₁ '' e := (hzs _ hsh.1).1 Subset.rfl
        have hz : σe (h₁ '' e) = h₁ '' e := eq_of_subset_short T₂ (hmem hy₁) hsh hzsub
        obtain ⟨f, hf, hft⟩ := T₂.short _ hsh
        have hf2 : (tilde f).ncard = 2 := by
          rw [← ncard_tilde_image h₂, hft, hy2]
        obtain ⟨hle, hiff⟩ := hshort _ hsh e he f hf rfl hft
        have hedgef : IsThinning.edge Γ₂ h₂ s₂ f = h₁ '' e := by
          rw [IsThinning.edge_two hf2, hft]
        refine ⟨f, hf, hf2.trans h2.symm, hle, by rw [hz, hedgef], ?_⟩
        rw [hedgef]
        have hf' : Painting.IsBorder f := by
          rw [← isBorder_image h₂, hft]
          exact hyb
        have hfγ := T₂.border_γ f hf hf'
        rw [hft] at hfγ
        rcases T₁.border_γ e he hb with hg | hg
        · exact Or.inl ⟨hg, hiff.1 hg⟩
        · by_cases hg' : Γ₁'.γ (h₁ '' e) = (Γ₁.γ e).map h₁
          · exact Or.inl ⟨hg', hiff.1 hg'⟩
          · exact Or.inr ⟨hg, hfγ.resolve_left fun h ↦ hg' (hiff.2 h), hb⟩
      · obtain ⟨t, ht, hyt⟩ := T₁.side_of_border hy₁ hyb
        have htshort : t ∉ Φ.shortSides := fun hts ↦
          hsh ((eq_of_subset_short T₁ hy₁ hts hyt).symm ▸ hts)
        have hle := hσ.le_border _ hy₁ t ht ⟨hyb, hyt⟩
        have hle' : (thinColour Φ Γ₁ Γ₁' h₁ s₁ φ₁ x₀ (h₁ '' e)).1 ≤
            (thinColour Φ Γ₂ Γ₂' h₂ s₂ φ₂ x₀ (σe (h₁ '' e))).1 ∧
            (thinColour Φ Γ₁ Γ₁' h₁ s₁ φ₁ x₀ (h₁ '' e)).2 =
            (thinColour Φ Γ₂ Γ₂' h₂ s₂ φ₂ x₀ (σe (h₁ '' e))).2 := by
          change (if t ∈ Φ.shortSides then QuasiOrder.pointOrder ((x₀, 5) : Ω × Fin 6)
            else QuasiOrder.labelOrder Ω).le _ _ at hle
          rw [if_neg htshort] at hle
          exact hle
        have hyint : ¬ Painting.IsInternal (h₁ '' e) := fun hi ↦
          (isInternal_iff_not_border.1 hi) hyb
        rw [thinColour_two T₁ he h2 hsh, if_neg hyint] at hle'
        by_cases hdir : Γ₁'.γ (h₁ '' e) = (Γ₁.γ e).map h₁
        · rw [if_pos hdir] at hle'
          obtain ⟨f, hf, hf2, hfz, hzs⟩ := partner 2 (by decide) (by decide) hle'.2.symm
          have hedgef : IsThinning.edge Γ₂ h₂ s₂ f = σe (h₁ '' e) := by
            rw [IsThinning.edge_two hf2, hfz]
          rw [← hfz, thinColour_two T₂ hf hf2 (hfz ▸ hzs)] at hle'
          refine ⟨f, hf, hf2.trans h2.symm, hle'.1, hedgef.symm, ?_⟩
          rw [hedgef]
          refine Or.inl ⟨hdir, ?_⟩
          have hl := hle'.2
          rw [← hfz]
          by_contra hn
          simp only [hn, if_false] at hl
          split_ifs at hl <;> simp at hl
        · rw [if_neg hdir] at hle'
          obtain ⟨f, hf, hf2, hfz, hzs⟩ := partner 0 (by decide) (by decide) hle'.2.symm
          have hedgef : IsThinning.edge Γ₂ h₂ s₂ f = σe (h₁ '' e) := by
            rw [IsThinning.edge_two hf2, hfz]
          rw [← hfz, thinColour_two T₂ hf hf2 (hfz ▸ hzs)] at hle'
          refine ⟨f, hf, hf2.trans h2.symm, hle'.1, hedgef.symm, ?_⟩
          rw [hedgef]
          have hl := hle'.2
          have hni : ¬ Painting.IsInternal (h₂ '' f) := fun hi ↦ by
            simp only [hi, if_true] at hl
            simp at hl
          have hnd : Γ₂'.γ (h₂ '' f) ≠ (Γ₂.γ f).map h₂ := fun hd ↦ by
            simp only [hni, hd, if_false, if_true] at hl
            simp at hl
          have hf' : Painting.IsBorder f := by
            rw [← isBorder_image h₂]
            by_contra hn
            exact hni (isInternal_iff_not_border.2 hn)
          refine Or.inr ⟨(T₁.border_γ e he hb).resolve_left hdir, ?_, hb⟩
          rw [← hfz]
          exact (T₂.border_γ f hf hf').resolve_left hnd
    · have hint : Painting.IsInternal e := isInternal_iff_not_border.2 hb
      have hyint : Painting.IsInternal (h₁ '' e) := isInternal_iff_not_border.2 fun h' ↦
        hb ((isBorder_image h₁).1 h')
      have hsh : h₁ '' e ∉ Φ.shortSides := fun hts ↦ by
        obtain ⟨x, hx⟩ := hy₁.1
        have hxb : x ∈ bd S := (hts.1.2.1 hx).1
        exact disjoint_left.1 hyint hx hxb
      have hle : (thinColour Φ Γ₁ Γ₁' h₁ s₁ φ₁ x₀ (h₁ '' e)).1 ≤
          (thinColour Φ Γ₂ Γ₂' h₂ s₂ φ₂ x₀ (σe (h₁ '' e))).1 ∧
          (thinColour Φ Γ₁ Γ₁' h₁ s₁ φ₁ x₀ (h₁ '' e)).2 =
          (thinColour Φ Γ₂ Γ₂' h₂ s₂ φ₂ x₀ (σe (h₁ '' e))).2 :=
        hσ.le_internal_2 _ hy₁ hyint hy2
      rw [thinColour_two T₁ he h2 hsh, if_pos hyint] at hle
      obtain ⟨f, hf, hf2, hfz, hzs⟩ := partner 3 (by decide) (by decide) hle.2.symm
      have hedgef : IsThinning.edge Γ₂ h₂ s₂ f = σe (h₁ '' e) := by
        rw [IsThinning.edge_two hf2, hfz]
      rw [← hfz, thinColour_two T₂ hf hf2 (hfz ▸ hzs)] at hle
      refine ⟨f, hf, hf2.trans h2.symm, hle.1, hedgef.symm, ?_⟩
      rw [hedgef, ← hfz]
      have hl := hle.2
      have hi : Painting.IsInternal (h₂ '' f) := by
        by_contra hn
        simp only [hn, if_false] at hl
        split_ifs at hl <;> simp at hl
      have hi' : Painting.IsInternal f := isInternal_iff_not_border.2 fun h' ↦
        (isInternal_iff_not_border.1 hi) ((isBorder_image h₂).2 h')
      exact Or.inl ⟨T₁.internal_γ e he h2 hint, T₂.internal_γ f hf hf2 hi'⟩
  · have hy₁ := (T₁.three e he h3).1
    have hedge : IsThinning.edge Γ₁ h₁ s₁ e = s₁ e := IsThinning.edge_three h3
    rw [hedge]
    have hy3 := T₁.size_s he h3
    have hint : Painting.IsInternal (s₁ e) := internal_of_three Γ₁' hy₁ hy3
    have hz3 : (tilde (σe (s₁ e))).ncard = 3 := by rw [hsz hy₁, hy3]
    obtain ⟨f, hf, hf3, hfz⟩ := T₂.three_surj _ (hmem hy₁) hz3
    have hle : (thinColour Φ Γ₁ Γ₁' h₁ s₁ φ₁ x₀ (s₁ e)).1 ≤
        (thinColour Φ Γ₂ Γ₂' h₂ s₂ φ₂ x₀ (σe (s₁ e))).1 ∧
        (thinColour Φ Γ₁ Γ₁' h₁ s₁ φ₁ x₀ (s₁ e)).2 =
        (thinColour Φ Γ₂ Γ₂' h₂ s₂ φ₂ x₀ (σe (s₁ e))).2 :=
      hσ.le_internal_3 _ hy₁ hint hy3
    rw [thinColour_three T₁ he h3, ← hfz, thinColour_three T₂ hf hf3] at hle
    refine ⟨f, hf, hf3.trans h3.symm, hle.1, ?_, ?_⟩
    · rw [IsThinning.edge_three hf3, hfz]
    · rw [IsThinning.edge_three hf3]
      exact Or.inl ⟨(T₁.three e he h3).2.2, (T₂.three f hf hf3).2.2⟩
theorem ends_getElem? {Γ Γ' : Painting S} {σv : S → Set S} {σe : Set S → Set S}
    (hσ : IsInflation Γ Γ' σv σe) {e : Set S} (he : e ∈ Γ.E) {i : ℕ} {a b : S}
    (ha : (Γ.γ e)[i]? = some a) (hb : (Γ'.γ (σe e))[i]? = some b) : b ∈ σv a := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 ha
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 hb
  exact hσ.ends e he i hi hi'
theorem exists_pull (hS : IsSurface S) (hc : ConnectedSpace S)
    (T₁ : IsThinning Φ Γ₁ h₁ Γ₁' s₁) (T₂ : IsThinning Φ Γ₂ h₂ Γ₂' s₂)
    (hshort : ∀ t ∈ Φ.shortSides, ∀ e₁ ∈ Γ₁.E, ∀ e₂ ∈ Γ₂.E, h₁ '' e₁ = t → h₂ '' e₂ = t →
      φ₁ e₁ ≤ φ₂ e₂ ∧ (Γ₁'.γ t = (Γ₁.γ e₁).map h₁ ↔ Γ₂'.γ t = (Γ₂.γ e₂).map h₂))
    {σv' : S → Set S} {σe' : Set S → Set S}
    (hσ : IsColouredLinearInflation (thinScheme hS hc Φ x₀) (thinPainting T₁ hS hc φ₁ x₀)
      (thinPainting T₂ hS hc φ₂ x₀) σv' σe') :
    ∃ (σv : S → Set S) (σe : Set S → Set S), IsLinearInflation Γ₁ Γ₂ σv σe ∧
      ∀ e ∈ Γ₁.E, φ₁ e ≤ φ₂ (σe e) := by
  classical
  haveI : T2Space S := hS.2.1
  have hcuffO : ∀ Θ ∈ cuffs S, IsOArc Θ := (cuff_statement S hS).2.2
  have hinf : IsInflation Γ₁' Γ₂' σv' σe' := hσ.isInflation
  have hlin : IsLinearInflation Γ₁' Γ₂' σv' σe' := hσ.isLinear
  have hp : ∀ e, ∃ f, e ∈ Γ₁.E → f ∈ Γ₂.E ∧ (tilde f).ncard = (tilde e).ncard ∧ φ₁ e ≤ φ₂ f ∧
      σe' (IsThinning.edge Γ₁ h₁ s₁ e) = IsThinning.edge Γ₂ h₂ s₂ f ∧
      SameDir Γ₁ Γ₁' Γ₂ Γ₂' h₁ h₂ e f (IsThinning.edge Γ₁ h₁ s₁ e) (IsThinning.edge Γ₂ h₂ s₂ f) := by
    intro e
    by_cases he : e ∈ Γ₁.E
    · obtain ⟨f, hf⟩ := exists_partner hS hc T₁ T₂ hshort hσ he
      exact ⟨f, fun _ ↦ hf⟩
    · exact ⟨e, fun h ↦ absurd h he⟩
  choose σe hσe using hp
  let σv : S → Set S := fun v ↦ h₂.symm '' σv' (h₁ v)
  have hV₁ : ∀ {v}, v ∈ Γ₁.V → h₁ v ∈ Γ₁'.V := fun hv ↦ T₁.V_eq ▸ mem_image_of_mem _ hv
  have hsym : ∀ {X : Set S} {x}, h₂ x ∈ X → x ∈ h₂.symm '' X := fun {X x} hx ↦
    ⟨h₂ x, hx, by simp⟩
  have hbd₁ : ∀ {e}, e ∈ Γ₁.E → Painting.IsBorder e → IsThinning.edge Γ₁ h₁ s₁ e = h₁ '' e :=
    fun he hb ↦ IsThinning.edge_two (size_two_of_border Γ₁ he hb)
  have hlen : ∀ e ∈ Γ₁.E, (Γ₂.γ (σe e)).length = (Γ₁.γ e).length := fun e he ↦ by
    rw [Γ₂.length_γ (hσe e he).1, Γ₁.length_γ he, (hσe e he).2.1]
  have hends : ∀ e ∈ Γ₁.E, ∀ (i : ℕ) (hi : i < (Γ₁.γ e).length)
      (hi' : i < (Γ₂.γ (σe e)).length), (Γ₂.γ (σe e))[i] ∈ σv (Γ₁.γ e)[i] := by
    intro e he i hi hi'
    obtain ⟨hf, -, -, hz, hdir⟩ := hσe e he
    have hmemy := T₁.edge_mem he
    have key := fun (j : ℕ) (a b : S) ↦ ends_getElem? (i := j) (a := a) (b := b) hinf hmemy
    rw [hz] at key
    rcases hdir with ⟨h₁', h₂'⟩ | ⟨h₁', h₂', -⟩
    · rw [h₁', h₂'] at key
      exact hsym (key i _ _ (by simp [List.getElem?_eq_getElem hi])
        (by simp [List.getElem?_eq_getElem hi']))
    · rw [h₁', h₂'] at key
      have hl := hlen e he
      have hj : (Γ₁.γ e).length - 1 - i < (Γ₁.γ e).length := by omega
      refine hsym (key ((Γ₁.γ e).length - 1 - i) _ _ ?_ ?_)
      · rw [List.getElem?_reverse (by simpa using hj), List.length_map]
        have : (Γ₁.γ e).length - 1 - ((Γ₁.γ e).length - 1 - i) = i := by omega
        rw [this]
        simp [List.getElem?_eq_getElem hi]
      · rw [List.getElem?_reverse (by simpa [hl] using hj), List.length_map, hl]
        have : (Γ₁.γ e).length - 1 - ((Γ₁.γ e).length - 1 - i) = i := by omega
        rw [this]
        simp [List.getElem?_eq_getElem hi']
  have hinfl : IsInflation Γ₁ Γ₂ σv σe :=
    { edge_mem := fun e he ↦ (hσe e he).1
      edge_size := fun e he ↦ (hσe e he).2.1
      edge_injOn := fun e₁ h₁e e₂ h₂e heq ↦ by
        have hz₁ := (hσe e₁ h₁e).2.2.2.1
        have hz₂ := (hσe e₂ h₂e).2.2.2.1
        rw [heq, ← hz₂] at hz₁
        exact T₁.edge_inj h₁e h₂e (hinf.edge_injOn (T₁.edge_mem h₁e) (T₁.edge_mem h₂e) hz₁)
      vertex_nonempty := fun v hv ↦ (hinf.vertex_nonempty _ (hV₁ hv)).image _
      vertex_subset := fun v hv ↦ by
        rintro _ ⟨x, hx, rfl⟩
        have hx' := hinf.vertex_subset _ (hV₁ hv) hx
        rw [T₂.V_eq] at hx'
        obtain ⟨y, hy, rfl⟩ := hx'
        simpa using hy
      vertex_connected := fun v hv ↦ by
        have hpre := hinf.vertex_connected _ (hV₁ hv)
        let ψ : (Γ₂'.skAdj.induce (σv' (h₁ v))) →g (Γ₂.skAdj.induce (σv v)) :=
          { toFun := fun a ↦ ⟨h₂.symm a.1, mem_image_of_mem _ a.2⟩
            map_rel' := fun {a b} hab ↦ T₂.skAdj_symm hab }
        have hsurj : Surjective ψ := by
          rintro ⟨_, a, ha, rfl⟩
          exact ⟨⟨a, ha⟩, rfl⟩
        exact hpre.map ψ hsurj
      vertex_disjoint := fun v₁ hv₁ v₂ hv₂ hne ↦ by
        have := hinf.vertex_disjoint _ (hV₁ hv₁) _ (hV₁ hv₂) (h₁.injective.ne hne)
        exact (disjoint_image_iff h₂.symm.injective).2 this
      ends := hends }
  refine ⟨σv, σe, ⟨hinfl, ?_, ?_, ?_⟩, fun e he ↦ (hσe e he).2.2.1⟩
  · intro e he Θ hΘ
    have hbdΘ : Θ ⊆ bd S := by
      obtain ⟨z, -, rfl⟩ := hΘ
      exact connectedComponentIn_subset _ _
    have hborder : ∀ {E : Set S}, (E ∩ Θ).Nonempty → Painting.IsBorder E := fun ⟨x, hx, hxΘ⟩ ↦
      ⟨x, hx, hbdΘ hxΘ⟩
    rcases Γ₁.size_cases he with h2 | h3
    · have hf := hσe e he
      have hf2 : (tilde (σe e)).ncard = 2 := hf.2.1.trans h2
      have hz := hf.2.2.2.1
      rw [IsThinning.edge_two h2, IsThinning.edge_two hf2] at hz
      have hiff := hlin.borders_iff _ (T₁.two e he h2) Θ hΘ
      rw [hz] at hiff
      have himg : ∀ {α : S ≃ₜ S} {E : Set S}, HasNullSignature α → HasNullSignature α.symm →
          ((E ∩ Θ).Nonempty ↔ (α '' E ∩ Θ).Nonempty) := fun {α E} hα hα' ↦ by
        constructor
        · rintro ⟨x, hx, hxΘ⟩
          exact ⟨α x, mem_image_of_mem _ hx, null_mem hα hΘ (hcuffO Θ hΘ) hxΘ⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, hxΘ⟩
          have := null_mem hα' hΘ (hcuffO Θ hΘ) hxΘ
          simp only [Homeomorph.symm_apply_apply] at this
          exact ⟨x, hx, this⟩
      rw [himg T₁.null T₁.null_symm, himg (E := σe e) T₂.null T₂.null_symm]
      exact hiff
    · have h1 : ¬ (e ∩ Θ).Nonempty := fun hn ↦ by
        have := size_two_of_border Γ₁ he (hborder hn)
        omega
      have hf3 : (tilde (σe e)).ncard = 3 := (hσe e he).2.1.trans h3
      have h2' : ¬ (σe e ∩ Θ).Nonempty := fun hn ↦ by
        have := size_two_of_border Γ₂ (hσe e he).1 (hborder hn)
        omega
      exact iff_of_false h1 h2'
  · intro e' he' hb hne
    have h2 := size_two_of_border Γ₂ he' hb
    have hy' := T₂.two e' he' h2
    have hyb : Painting.IsBorder (h₂ '' e') := (isBorder_image h₂).2 hb
    have hnot : h₂ '' e' ∉ σe' '' Γ₁'.E := by
      rintro ⟨c, hc, hcz⟩
      have hcsize : (tilde c).ncard = 2 := by
        rw [← hinf.edge_size c hc, hcz, ncard_tilde_image, h2]
      rcases thinColour_cases (φ := φ₁) (x₀ := x₀) T₁ hc hcsize with hs | ⟨e, he, he2, rfl, -⟩ | hlab
      · obtain ⟨e, he, rfl⟩ := T₁.short c hs
        have he2 : (tilde e).ncard = 2 := by rw [← ncard_tilde_image h₁, hcsize]
        refine hne ⟨e, he, ?_⟩
        have hz := (hσe e he).2.2.2.1
        have hf2 : (tilde (σe e)).ncard = 2 := (hσe e he).2.1.trans he2
        rw [IsThinning.edge_two he2, IsThinning.edge_two hf2, hcz] at hz
        exact (image_injective.2 h₂.injective hz).symm
      · refine hne ⟨e, he, ?_⟩
        have hz := (hσe e he).2.2.2.1
        have hf2 : (tilde (σe e)).ncard = 2 := (hσe e he).2.1.trans he2
        rw [IsThinning.edge_two he2, IsThinning.edge_two hf2, hcz] at hz
        exact (image_injective.2 h₂.injective hz).symm
      · have hcint : Painting.IsInternal c := by
          rcases T₁.rest c hc hcsize with ⟨e, he, he2, rfl⟩ | ⟨hi, -⟩
          · exfalso
            by_cases hs : h₁ '' e ∈ Φ.shortSides
            · rw [thinColour_short T₁ hs] at hlab
              simp at hlab
            · rw [thinColour_two T₁ he he2 hs] at hlab
              simp only at hlab
              split_ifs at hlab <;> simp at hlab
          · exact hi
        have hle : (thinColour Φ Γ₁ Γ₁' h₁ s₁ φ₁ x₀ c).1 ≤
            (thinColour Φ Γ₂ Γ₂' h₂ s₂ φ₂ x₀ (σe' c)).1 ∧
            (thinColour Φ Γ₁ Γ₁' h₁ s₁ φ₁ x₀ c).2 =
            (thinColour Φ Γ₂ Γ₂' h₂ s₂ φ₂ x₀ (σe' c)).2 :=
          hσ.le_internal_2 c hc hcint hcsize
        have hl := hle.2
        rw [hlab, hcz] at hl
        by_cases hs : h₂ '' e' ∈ Φ.shortSides
        · rw [thinColour_short T₂ hs] at hl
          simp at hl
        · rw [thinColour_two T₂ he' h2 hs] at hl
          have hni : ¬ Painting.IsInternal (h₂ '' e') := fun hi ↦
            (isInternal_iff_not_border.1 hi) hyb
          simp only [hni, if_false] at hl
          split_ifs at hl <;> simp at hl
    obtain ⟨v', hv', hsub⟩ := hlin.border_edge _ hy' hyb hnot
    rw [T₁.V_eq] at hv'
    obtain ⟨v, hv, rfl⟩ := hv'
    refine ⟨v, hv, fun x hx ↦ ?_⟩
    exact hsym (hsub (by rw [tilde_image_homeo]; exact mem_image_of_mem _ hx))
  · intro e he Θ hΘ hne f n n' hn hn' hip
    have hbdΘ : Θ ⊆ bd S := by
      obtain ⟨z, -, rfl⟩ := hΘ
      exact connectedComponentIn_subset _ _
    obtain ⟨x, hxe, hxΘ⟩ := hne
    have hb : Painting.IsBorder e := ⟨x, hxe, hbdΘ hxΘ⟩
    have h2 := size_two_of_border Γ₁ he hb
    obtain ⟨hf, hf2', -, hz, hdir⟩ := hσe e he
    have hf2 : (tilde (σe e)).ncard = 2 := hf2'.trans h2
    rw [IsThinning.edge_two h2, IsThinning.edge_two hf2] at hz
    rw [IsThinning.edge_two h2, IsThinning.edge_two hf2] at hdir
    have hyΘ : (h₁ '' e ∩ Θ).Nonempty :=
      ⟨h₁ x, mem_image_of_mem _ hxe, null_mem T₁.null hΘ (hcuffO Θ hΘ) hxΘ⟩
    have hback : ∀ {g : Circle ≃ₜ Θ} {m : S}, ImmediatelyPrecedes g (h₂ m) (h₂ '' σe e) →
        ImmediatelyPrecedes g m (σe e) := fun {g m} hi ↦ by
      have := ImmediatelyPrecedes.null T₂.null_symm hΘ hi
      simpa [image_image] using this
    rcases hdir with ⟨h₁', h₂'⟩ | ⟨h₁', h₂', -⟩
    · refine hback (hz ▸ hlin.orientation _ (T₁.two e he h2) Θ hΘ hyΘ f (h₁ n) (h₂ n') ?_ ?_
        (ImmediatelyPrecedes.null T₁.null hΘ hip))
      · rw [h₁', List.head?_map, hn]
        rfl
      · rw [hz, h₂', List.head?_map, hn']
        rfl
    · have hlen₁ : (Γ₁.γ e).length = 2 := by rw [Γ₁.length_γ he, h2]
      have hlen₂ : (Γ₂.γ (σe e)).length = 2 := by rw [Γ₂.length_γ hf, hf2]
      obtain ⟨a, m, hl₁⟩ := List.length_eq_two.1 hlen₁
      obtain ⟨a', m', hl₂⟩ := List.length_eq_two.1 hlen₂
      rw [hl₁] at hn h₁'
      rw [hl₂] at hn' h₂'
      simp only [List.head?_cons, Option.some.injEq] at hn hn'
      subst hn hn'
      have hnd₁ := Γ₁.γ_nodup e he
      have hnd₂ := Γ₂.γ_nodup _ hf
      rw [hl₁] at hnd₁
      rw [hl₂] at hnd₂
      have hmt : m ∈ tilde e := by
        rw [← Γ₁.γ_set e he, hl₁]
        simp
      have hat : a' ∈ tilde (σe e) := by
        rw [← Γ₂.γ_set _ hf, hl₂]
        simp
      have hne₁ : m ≠ a := fun h ↦ by simp [h] at hnd₁
      have hne₂ : a' ≠ m' := fun h ↦ by simp [h] at hnd₂
      have step₁ := ImmediatelyPrecedes.null T₁.null hΘ (hip.reverse hmt hne₁)
      have step₂ := hlin.orientation _ (T₁.two e he h2) Θ hΘ hyΘ (revParam f) (h₁ m) (h₂ m')
        (by rw [h₁']; simp) (by rw [hz, h₂']; simp) step₁
      rw [hz] at step₂
      have step₃ := (hback step₂).reverse hat hne₂
      rwa [revParam_revParam] at step₃
end Pull
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface
variable {S : Type} [TopologicalSpace S] [T2Space S]
theorem subset_line_of_preconnected {F Y X : Set S} {p q b : S} (hF : IsOArc F)
    (hY : IsLineWithEnds Y p q) (hYF : Y ⊆ F) (hX : IsPreconnected X) (hXF : X ⊆ F \ {p, q})
    (hb : b ∈ X) (hbY : b ∈ Y) : X ⊆ Y := by
  obtain ⟨u, v, huv, hr, h0, h1, hun⟩ := exists_arcs_of_line hF hY hYF
  have hc₁ : IsClosed (range u) := (isCompact_range huv.arc_left.1).isClosed
  have hc₂ : IsClosed (range v) := (isCompact_range huv.arc_right.1).isClosed
  intro x hx
  by_contra hxY
  have hxv : x ∈ range v := by
    have := (hXF hx).1
    rw [← hun, hr] at this
    exact this.resolve_left hxY
  obtain ⟨y, hyX, hy₁, hy₂⟩ := isPreconnected_closed_iff.mp hX _ _ hc₁ hc₂
    (fun z hz ↦ by
      have := (hXF hz).1
      rwa [← hun] at this)
    ⟨b, hb, hr ▸ hbY⟩ ⟨x, hx, hxv⟩
  obtain ⟨s, rfl⟩ := hy₁
  obtain ⟨t, ht⟩ := hy₂
  rcases huv.meet s t ht.symm with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact (hXF hyX).2 (Or.inl h0)
  · exact (hXF hyX).2 (Or.inr h1)
theorem exists_cut {D : Set S} (hD : IsClosedDisc D) {a b c : S} (ha : a ∈ discBd D)
    (hb : b ∈ discBd D) (hc : c ∈ discBd D) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ L R Q : Set S, IsLineWithEnds L a b ∧ IsClosedDisc R ∧ IsClosedDisc Q ∧ R ∪ Q = D ∧ R ∩ Q = L ∧
      L ∩ discBd D = {a, b} ∧ L ⊆ discBd R ∧ L ⊆ discBd Q ∧ discBd R ⊆ L ∪ discBd D ∧
      discBd Q ⊆ L ∪ connectedComponentIn (discBd D \ {a, b}) c ∧ discBd D ∩ Q ⊆ discBd Q ∧
      ∀ X : Set S, IsPreconnected X → X ⊆ discBd D \ {a, b} → c ∈ X → X ⊆ discBd Q \ R := by
  obtain ⟨L, hL, hLD, hLi⟩ := GM20.exists_chord hD ha hb hab
  have haL : a ∈ L := by
    obtain ⟨f, h0, -⟩ := hL
    exact h0 ▸ (f 0).2
  have hbL : b ∈ L := by
    obtain ⟨f, -, h1⟩ := hL
    exact h1 ▸ (f 1).2
  have hcap : L ∩ discBd D = {a, b} := by
    ext x
    constructor
    · rintro ⟨hx, hxb⟩
      by_contra hn
      exact (hLi ⟨hx, hn⟩).2 hxb
    · rintro (rfl | rfl)
      · exact ⟨haL, ha⟩
      · exact ⟨hbL, hb⟩
  obtain ⟨A₁, A₂, Δ₁, Δ₂, -, hcomp, hd₁, hd₂, hun, hint, hbd₁, hbd₂, -⟩ :=
    disc_iArc D L a b hD hLD hab hL hcap
  have key : ∀ A₁ A₂ Δ₁ Δ₂ : Set S, componentsIn (discBd D \ {a, b}) = {A₁, A₂} → IsClosedDisc Δ₁ →
      IsClosedDisc Δ₂ → Δ₁ ∪ Δ₂ = D → Δ₁ ∩ Δ₂ = L → discBd Δ₁ = A₁ ∪ L → discBd Δ₂ = A₂ ∪ L →
      connectedComponentIn (discBd D \ {a, b}) c = A₂ →
      ∃ L R Q : Set S, IsLineWithEnds L a b ∧ IsClosedDisc R ∧ IsClosedDisc Q ∧ R ∪ Q = D ∧
        R ∩ Q = L ∧ L ∩ discBd D = {a, b} ∧ L ⊆ discBd R ∧ L ⊆ discBd Q ∧
        discBd R ⊆ L ∪ discBd D ∧ discBd Q ⊆ L ∪ connectedComponentIn (discBd D \ {a, b}) c ∧ discBd D ∩ Q ⊆ discBd Q ∧
        ∀ X : Set S, IsPreconnected X → X ⊆ discBd D \ {a, b} → c ∈ X → X ⊆ discBd Q \ R := by
    intro A₁ A₂ Δ₁ Δ₂ hcomp hd₁ hd₂ hun hint hbd₁ hbd₂ hA
    have hsub : ∀ A ∈ componentsIn (discBd D \ {a, b}), A ⊆ discBd D \ {a, b} := by
      rintro _ ⟨x, -, rfl⟩
      exact connectedComponentIn_subset _ _
    have hA₁ : A₁ ⊆ discBd D \ {a, b} := hsub _ (hcomp ▸ Or.inl rfl)
    have hA₂ : A₂ ⊆ discBd D \ {a, b} := hsub _ (hcomp ▸ Or.inr rfl)
    have hcov : discBd D \ {a, b} ⊆ A₁ ∪ A₂ := by
      intro x hx
      have : connectedComponentIn (discBd D \ {a, b}) x ∈ componentsIn (discBd D \ {a, b}) := ⟨x, hx, rfl⟩
      rw [hcomp] at this
      rcases this with h | h
      · exact Or.inl (h ▸ mem_connectedComponentIn hx)
      · exact Or.inr (h ▸ mem_connectedComponentIn hx)
    have hcm : c ∈ discBd D \ {a, b} := ⟨hc, by
      rintro (rfl | rfl)
      · exact hac rfl
      · exact hbc rfl⟩
    have hmeet : ∀ x ∈ Δ₁, x ∈ A₂ → False := fun x hx₁ hx₂ ↦ by
      have hxL : x ∈ L := hint ▸ ⟨hx₁, discBd_subset Δ₂ (hbd₂ ▸ Or.inl hx₂)⟩
      have hx : x ∈ L ∩ discBd D := ⟨hxL, (hA₂ hx₂).1⟩
      rw [hcap] at hx
      exact (hA₂ hx₂).2 hx
    refine ⟨L, Δ₁, Δ₂, hL, hd₁, hd₂, hun, hint, hcap, hbd₁ ▸ subset_union_right,
      hbd₂ ▸ subset_union_right, ?_, ?_, ?_, ?_⟩
    · rw [hbd₁]
      rintro x (hx | hx)
      · exact Or.inr (hA₁ hx).1
      · exact Or.inl hx
    · rw [hbd₂, hA, union_comm]
    · rintro x ⟨hxb, hxQ⟩
      by_cases hab' : x ∈ ({a, b} : Set S)
      · rw [hbd₂]
        rcases hab' with rfl | rfl
        · exact Or.inr haL
        · exact Or.inr hbL
      · rcases hcov ⟨hxb, hab'⟩ with h | h
        · have hx1 : x ∈ Δ₁ := discBd_subset Δ₁ (hbd₁ ▸ Or.inl h)
          have hxL : x ∈ L := hint ▸ ⟨hx1, hxQ⟩
          exact absurd (hcap ▸ (⟨hxL, hxb⟩ : x ∈ L ∩ discBd D)) hab'
        · rw [hbd₂]
          exact Or.inl h
    · intro X hX hXs hcX x hx
      have : x ∈ A₂ := hA ▸ hX.subset_connectedComponentIn hcX hXs hx
      refine ⟨hbd₂ ▸ Or.inl this, fun h ↦ hmeet x h this⟩
  have hcm : c ∈ discBd D \ {a, b} := ⟨hc, by
    rintro (rfl | rfl)
    · exact hac rfl
    · exact hbc rfl⟩
  have hin : connectedComponentIn (discBd D \ {a, b}) c ∈ componentsIn (discBd D \ {a, b}) :=
    ⟨c, hcm, rfl⟩
  rw [hcomp] at hin
  rcases hin with h | h
  · refine key A₂ A₁ Δ₂ Δ₁ (by rw [hcomp, pair_comm]) hd₂ hd₁ (by rw [union_comm, hun])
      (by rw [inter_comm, hint]) hbd₂ hbd₁ h
  · exact key A₁ A₂ Δ₁ Δ₂ hcomp hd₁ hd₂ hun hint hbd₁ hbd₂ h
structure IsLens (D Δ L R : Set S) (a b c : S) : Prop where
  line : IsLineWithEnds L a b
  disc : IsClosedDisc R
  sub : R ⊆ D
  sub_Δ : L ⊆ Δ
  inter : R ∩ Δ = L
  cap : L ∩ discBd D = {a, b}
  L_bd : L ⊆ discBd R
  bd : discBd R ⊆ L ∪ discBd D
  third : c ∉ R
theorem exists_lenses {D : Set S} (hD : IsClosedDisc D) {a b c : S} (ha : a ∈ discBd D)
    (hb : b ∈ discBd D) (hc : c ∈ discBd D) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ Δ L₁ L₂ L₃ R₁ R₂ R₃ : Set S, IsClosedDisc Δ ∧ Δ ⊆ D ∧ a ∈ discBd Δ ∧ b ∈ discBd Δ ∧
      c ∈ discBd Δ ∧ Δ ∩ discBd D = {a, b, c} ∧ discBd Δ ⊆ L₁ ∪ L₂ ∪ L₃ ∧
      IsLens D Δ L₁ R₁ a b c ∧ IsLens D Δ L₂ R₂ b c a ∧ IsLens D Δ L₃ R₃ c a b ∧
      R₁ ∩ R₂ ⊆ {a, b, c} ∧ R₁ ∩ R₃ ⊆ {a, b, c} ∧ R₂ ∩ R₃ ⊆ {a, b, c} ∧ D = Δ ∪ R₁ ∪ R₂ ∪ R₃ := by
  have hmemL : ∀ {L : Set S} {u v : S}, IsLineWithEnds L u v → u ∈ L ∧ v ∈ L := by
    rintro L u v ⟨f, h0, h1⟩
    exact ⟨h0 ▸ (f 0).2, h1 ▸ (f 1).2⟩
  obtain ⟨L₁, R₁, Q₁, hL₁, hR₁, hQ₁, hu₁, hi₁, hcap₁, hLR₁, hLQ₁, hbR₁, hbQ₁, hsub₁, hX₁⟩ :=
    exists_cut hD ha hb hc hab hac hbc
  have hcQ₁ := hX₁ {c} isPreconnected_singleton
    (singleton_subset_iff.mpr ⟨hc, by
      rintro (rfl | rfl)
      · exact hac rfl
      · exact hbc rfl⟩) rfl rfl
  have haQ₁ := hLQ₁ (hmemL hL₁).1
  have hbQ₁' := hLQ₁ (hmemL hL₁).2
  obtain ⟨L₂, R₂, Q₂, hL₂, hR₂, hQ₂, hu₂, hi₂, hcap₂, hLR₂, hLQ₂, hbR₂, hbQ₂, hsub₂, hX₂⟩ :=
    exists_cut hQ₁ hbQ₁' hcQ₁.1 haQ₁ hbc hab.symm hac.symm
  have hb₂ := hLQ₂ (hmemL hL₂).1
  have hc₂ := hLQ₂ (hmemL hL₂).2
  have hX₁₂ : L₁ \ {b} ⊆ discBd Q₂ \ R₂ := by
    refine hX₂ _ (GM11.IsLineWithEnds.isPreconnected_sdiff (GM11.IsLineWithEnds.symm hL₁)) ?_ ⟨(hmemL hL₁).1, hab⟩
    rintro x ⟨hx, hxb⟩
    refine ⟨hLQ₁ hx, ?_⟩
    rintro (rfl | rfl)
    · exact hxb rfl
    · exact (hX₁ {x} isPreconnected_singleton (singleton_subset_iff.mpr ⟨hc, by
        rintro (rfl | rfl)
        · exact hac rfl
        · exact hbc rfl⟩) rfl rfl).2 (hi₁ ▸ hx |>.1)
  have ha₂ : a ∈ discBd Q₂ := (hX₁₂ ⟨(hmemL hL₁).1, hab⟩).1
  have hL₁Q₂ : L₁ ⊆ discBd Q₂ := fun x hx ↦ by
    by_cases h : x = b
    · exact h ▸ hb₂
    · exact (hX₁₂ ⟨hx, h⟩).1
  have haR₂ : a ∉ R₂ := (hX₁₂ ⟨(hmemL hL₁).1, hab⟩).2
  obtain ⟨L₃, R₃, Q₃, hL₃, hR₃, hQ₃, hu₃, hi₃, hcap₃, hLR₃, hLQ₃, hbR₃, hbQ₃, hsub₃, hX₃⟩ :=
    exists_cut hQ₂ hc₂ ha₂ hb₂ hac.symm hbc.symm hab
  have hcL₁ : c ∉ L₁ := fun h ↦ (hcQ₁.2) (hi₁ ▸ h |>.1)
  have haL₂ : a ∉ L₂ := fun h ↦ haR₂ (hi₂ ▸ h |>.1)
  have hX₁₃ : L₁ \ {a} ⊆ discBd Q₃ \ R₃ := by
    refine hX₃ _ (GM11.IsLineWithEnds.isPreconnected_sdiff hL₁) ?_ ⟨(hmemL hL₁).2, hab.symm⟩
    rintro x ⟨hx, hxa⟩
    refine ⟨hL₁Q₂ hx, ?_⟩
    rintro (rfl | rfl)
    · exact hcL₁ hx
    · exact hxa rfl
  have hX₂₃ : L₂ \ {c} ⊆ discBd Q₃ \ R₃ := by
    refine hX₃ _ (GM11.IsLineWithEnds.isPreconnected_sdiff (GM11.IsLineWithEnds.symm hL₂)) ?_ ⟨(hmemL hL₂).1, hbc⟩
    rintro x ⟨hx, hxc⟩
    refine ⟨hLQ₂ hx, ?_⟩
    rintro (rfl | rfl)
    · exact hxc rfl
    · exact haL₂ hx
  have ha₃ := hLQ₃ (hmemL hL₃).2
  have hc₃ := hLQ₃ (hmemL hL₃).1
  have hb₃ : b ∈ discBd Q₃ := (hX₁₃ ⟨(hmemL hL₁).2, hab.symm⟩).1
  have hbnR₃ : b ∉ R₃ := (hX₁₃ ⟨(hmemL hL₁).2, hab.symm⟩).2
  have hQ₃₂ : Q₃ ⊆ Q₂ := hu₃ ▸ subset_union_right
  have hQ₂₁ : Q₂ ⊆ Q₁ := hu₂ ▸ subset_union_right
  have hQ₁D : Q₁ ⊆ D := hu₁ ▸ subset_union_right
  have hL₁Q₃ : L₁ ⊆ Q₃ := fun x hx ↦ by
    by_cases h : x = a
    · exact h ▸ discBd_subset _ ha₃
    · exact discBd_subset _ (hX₁₃ ⟨hx, h⟩).1
  have hL₂Q₃ : L₂ ⊆ Q₃ := fun x hx ↦ by
    by_cases h : x = c
    · exact h ▸ discBd_subset _ hc₃
    · exact discBd_subset _ (hX₂₃ ⟨hx, h⟩).1
  have hL₃Q₃ : L₃ ⊆ Q₃ := hi₃ ▸ inter_subset_right
  have hR₂Q₁ : R₂ ⊆ Q₁ := hu₂ ▸ subset_union_left
  have hR₃Q₂ : R₃ ⊆ Q₂ := hu₃ ▸ subset_union_left
  have hYline : IsLineWithEnds (L₁ ∪ L₂) a c := by
    refine GM11.IsLineWithEnds.union (v := b) (GM11.IsLineWithEnds.symm hL₁) hL₂ ?_
    ext x
    constructor
    · rintro ⟨hx₁, hx₂⟩
      by_contra hn
      exact (hX₁₂ ⟨hx₁, hn⟩).2 (hi₂ ▸ hx₂ |>.1)
    · rintro rfl
      exact ⟨(hmemL hL₁).2, (hmemL hL₂).1⟩
  have hbd₃ : discBd Q₃ ⊆ L₁ ∪ L₂ ∪ L₃ := by
    intro x hx
    rcases hbQ₃ hx with h | h
    · exact Or.inr h
    · have hY := subset_line_of_preconnected (F := discBd Q₂) hQ₂.isOArc_discBd (GM11.IsLineWithEnds.symm hYline)
        (union_subset hL₁Q₂ hLQ₂) (X := connectedComponentIn (discBd Q₂ \ {c, a}) b)
        isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
        (mem_connectedComponentIn ⟨hb₂, by
          rintro (rfl | rfl)
          · exact hbc rfl
          · exact hab.symm rfl⟩) (Or.inl (hmemL hL₁).2) h
      exact Or.inl hY
  have hbdQ₁ : ∀ {x}, x ∈ discBd D → x ∈ Q₂ → x ∈ discBd Q₂ := fun hx hxQ ↦
    hsub₂ ⟨hsub₁ ⟨hx, hQ₂₁ hxQ⟩, hxQ⟩
  have hbQ₁₂ : discBd Q₁ ⊆ L₁ ∪ discBd D := fun x hx ↦
    (hbQ₁ hx).imp_right fun h ↦ (connectedComponentIn_subset _ _ h).1
  have hbQ₂₂ : discBd Q₂ ⊆ L₂ ∪ discBd Q₁ := fun x hx ↦
    (hbQ₂ hx).imp_right fun h ↦ (connectedComponentIn_subset _ _ h).1
  have hL₂c : L₂ ∩ discBd D = {b, c} := by
    ext x
    constructor
    · rintro ⟨hx, hxb⟩
      have : x ∈ L₂ ∩ discBd Q₁ := ⟨hx, hsub₁ ⟨hxb, hR₂Q₁ (hi₂ ▸ hx |>.1)⟩⟩
      rwa [hcap₂] at this
    · rintro (rfl | rfl)
      · exact ⟨(hmemL hL₂).1, hb⟩
      · exact ⟨(hmemL hL₂).2, hc⟩
  have hL₃c : L₃ ∩ discBd D = {c, a} := by
    ext x
    constructor
    · rintro ⟨hx, hxb⟩
      have hxQ : x ∈ Q₂ := hR₃Q₂ (hi₃ ▸ hx |>.1)
      have : x ∈ L₃ ∩ discBd Q₂ := ⟨hx, hbdQ₁ hxb hxQ⟩
      rwa [hcap₃] at this
    · rintro (rfl | rfl)
      · exact ⟨(hmemL hL₃).1, hc⟩
      · exact ⟨(hmemL hL₃).2, ha⟩
  have hcapD : Q₃ ∩ discBd D = {a, b, c} := by
    ext x
    constructor
    · rintro ⟨hx, hxb⟩
      rcases hbd₃ (hsub₃ ⟨hbdQ₁ hxb (hQ₃₂ hx), hx⟩) with (h | h) | h
      · have : x ∈ L₁ ∩ discBd D := ⟨h, hxb⟩
        rw [hcap₁] at this
        rcases this with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · have : x ∈ L₂ ∩ discBd D := ⟨h, hxb⟩
        rw [hL₂c] at this
        rcases this with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · have : x ∈ L₃ ∩ discBd D := ⟨h, hxb⟩
        rw [hL₃c] at this
        rcases this with rfl | rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl rfl
    · rintro (rfl | rfl | rfl)
      · exact ⟨discBd_subset _ ha₃, ha⟩
      · exact ⟨discBd_subset _ hb₃, hb⟩
      · exact ⟨discBd_subset _ hc₃, hc⟩
  refine ⟨Q₃, L₁, L₂, L₃, R₁, R₂, R₃, hQ₃, (hQ₃₂.trans hQ₂₁).trans hQ₁D, ha₃, hb₃, hc₃, hcapD, hbd₃,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨hL₁, hR₁, hu₁ ▸ subset_union_left, hL₁Q₃, ?_, hcap₁, hLR₁, hbR₁, hcQ₁.2⟩
    ext x
    constructor
    · rintro ⟨hx, hxQ⟩
      exact hi₁ ▸ ⟨hx, hQ₂₁ (hQ₃₂ hxQ)⟩
    · intro hx
      exact ⟨(hi₁ ▸ hx : x ∈ R₁ ∩ Q₁).1, hL₁Q₃ hx⟩
  · refine ⟨hL₂, hR₂, hR₂Q₁.trans hQ₁D, hL₂Q₃, ?_, hL₂c, hLR₂, ?_, haR₂⟩
    · ext x
      constructor
      · rintro ⟨hx, hxQ⟩
        exact hi₂ ▸ ⟨hx, hQ₃₂ hxQ⟩
      · intro hx
        exact ⟨(hi₂ ▸ hx : x ∈ R₂ ∩ Q₂).1, hL₂Q₃ hx⟩
    · intro x hx
      rcases hbR₂ hx with h | h
      · exact Or.inl h
      · rcases hbQ₁₂ h with h' | h'
        · by_cases hxb : x = b
          · exact Or.inl (hxb ▸ (hmemL hL₂).1)
          · exact absurd (discBd_subset _ hx) (hX₁₂ ⟨h', hxb⟩).2
        · exact Or.inr h'
  · refine ⟨hL₃, hR₃, (hR₃Q₂.trans hQ₂₁).trans hQ₁D, hL₃Q₃, hi₃, hL₃c, hLR₃, ?_, hbnR₃⟩
    intro x hx
    have hxR := discBd_subset _ hx
    rcases hbR₃ hx with h | h
    · exact Or.inl h
    · rcases hbQ₂₂ h with h' | h'
      · by_cases hxc : x = c
        · exact Or.inl (hxc ▸ (hmemL hL₃).1)
        · exact absurd hxR (hX₂₃ ⟨h', hxc⟩).2
      · rcases hbQ₁₂ h' with h'' | h''
        · by_cases hxa : x = a
          · exact Or.inl (hxa ▸ (hmemL hL₃).2)
          · exact absurd hxR (hX₁₃ ⟨h'', hxa⟩).2
        · exact Or.inr h''
  · rintro x ⟨hx₁, hx₂⟩
    have hxL : x ∈ L₁ := hi₁ ▸ ⟨hx₁, hR₂Q₁ hx₂⟩
    by_contra hn
    exact (hX₁₂ ⟨hxL, fun h ↦ hn (Or.inr (Or.inl h))⟩).2 hx₂
  · rintro x ⟨hx₁, hx₃⟩
    have hxL : x ∈ L₁ := hi₁ ▸ ⟨hx₁, hQ₂₁ (hR₃Q₂ hx₃)⟩
    by_contra hn
    exact (hX₁₃ ⟨hxL, fun h ↦ hn (Or.inl h)⟩).2 hx₃
  · rintro x ⟨hx₂, hx₃⟩
    have hxL : x ∈ L₂ := hi₂ ▸ ⟨hx₂, hR₃Q₂ hx₃⟩
    by_contra hn
    exact (hX₂₃ ⟨hxL, fun h ↦ hn (Or.inr (Or.inr h))⟩).2 hx₃
  · rw [← hu₁, ← hu₂, ← hu₃]
    ext x
    simp only [mem_union]
    tauto
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Topology Metric Filter GraphMinor.Surface

theorem push_off_side {S : Type} [TopologicalSpace S] (hS : IsSurface S) {ι : Type} [Finite ι]
    {N Z : Set S} {D L : ι → Set S} (hN : N.Finite) (hZ : IsClosed Z) (hD : ∀ i, IsClosedDisc (D i))
    (hL : ∀ i, ∃ a b, IsLineWithEnds (L i) a b ∧ D i ∩ N = {a, b} ∧ L i ⊆ discBd (D i) ∧
      D i ∩ bd S ⊆ N)
    (hDD : ∀ i j, i ≠ j → D i ∩ D j ⊆ N) (hDZ : ∀ i, D i ∩ Z ⊆ L i)
    {F : Set S} (hF : IsOArc F) (hFZ : F ∩ Z ⊆ N) (hFL : ∀ i, F ∩ L i ⊆ N) :
    ∃ h : S ≃ₜ S, (∀ n ∈ N, h n = n) ∧ (h '' F) ∩ Z ⊆ N ∧ ∀ i, (h '' F) ∩ D i ⊆ N := by
  classical
  obtain ⟨hcpt, ht2, hman⟩ := id hS
  obtain ⟨T, _, j, K, hT, hj, hK, hu, hi⟩ := exists_capAll S hS
  obtain ⟨hTc, hTt, hTi⟩ := id hT
  obtain ⟨φ⟩ := id hF
  haveI : Nonempty S := ⟨(φ 1).1⟩
  haveI := Fintype.ofFinite ι
  have hji := hj.injective
  obtain ⟨j', hjc, hjl⟩ := exists_inv_of_compactOn isCompact_univ hj.continuous.continuousOn hji.injOn
  have hdisc : ∀ {E : Set S}, IsClosedDisc E → IsClosedDisc (j '' E) ∧ discBd (j '' E) = j '' discBd E :=
    fun hE => hE.image hj.continuous.continuousOn (hjc.mono (image_mono (subset_univ _)))
      (hjl.mono (subset_univ _))
  let Z' : Set T := K ∪ (j '' N ∪ j '' Z)
  have hZ' : IsClosed Z' := hK.union ((hj.isClosedMap _ hN.isClosed).union (hj.isClosedMap _ hZ))
  have hFc : IsClosed (j '' F) := hj.isClosedMap _ hF.isCompact.isClosed
  have main : ∀ s : Finset ι, ∃ h : T ≃ₜ T, (∀ y ∈ Z', h y = y) ∧ (∀ k, k ∉ s → ∀ y ∈ j '' D k, h y = y) ∧
      ∀ k ∈ s, h '' (j '' F) ∩ j '' D k ⊆ j '' N := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨Homeomorph.refl T, fun _ _ => rfl, fun _ _ _ _ => rfl, fun k hk => absurd hk (by simp)⟩
    | insert i s his ih =>
      obtain ⟨h, h1, h2, h3⟩ := ih
      obtain ⟨a, b, hLi, hDN, hLb, c2⟩ := hL i
      have hLD : L i ⊆ D i := hLb.trans (discBd_subset _)
      have haL : a ∈ L i := by
        obtain ⟨f, h4, -⟩ := hLi
        exact h4 ▸ (f 0).2
      have hbL : b ∈ L i := by
        obtain ⟨f, -, h4⟩ := hLi
        exact h4 ▸ (f 1).2
      have haN : a ∈ D i ∩ N := hDN ▸ Or.inl rfl
      have hbN : b ∈ D i ∩ N := hDN ▸ Or.inr rfl
      have hN' : D i ∩ N ⊆ L i := by
        rw [hDN]
        rintro _ (rfl | rfl)
        · exact haL
        · exact hbL
      let Y : Set T := Z' ∪ ⋃ k ∈ {k | k ≠ i}, j '' D k
      have hY : IsClosed Y := hZ'.union ((Set.toFinite _).isClosed_biUnion fun k _ =>
        hj.isClosedMap _ (hD k).isClosed)
      obtain ⟨d1, d2⟩ := hdisc (hD i)
      have hYN : ∀ x ∈ Y, ∀ y ∈ D i, x = j y → y ∈ L i ∨ y ∈ bd S := by
        rintro x (hx | hx) y hy rfl
        · rcases hx with hx | ⟨w, hw, he⟩ | ⟨w, hw, he⟩
          · obtain ⟨w, hw, he⟩ : j y ∈ j '' bd S := hi.1 ▸ ⟨⟨y, rfl⟩, hx⟩
            exact .inr (hji he ▸ hw)
          · exact .inl (hN' ⟨hy, hji he ▸ hw⟩)
          · exact .inl (hDZ i ⟨hy, hji he ▸ hw⟩)
        · obtain ⟨k, hk, w, hw, he⟩ := mem_iUnion₂.mp hx
          exact .inl (hN' ⟨hy, hDD i k hk.symm ⟨hy, hji he ▸ hw⟩⟩)
      have hline : IsLineWithEnds (j '' L i) (j a) (j b) := by
        obtain ⟨f, h4, h5⟩ := hLi
        refine ⟨f.trans (hj.isEmbedding.homeomorphImage (L i)), ?_, ?_⟩
        · exact congrArg j h4
        · exact congrArg j h5
      have hC : IsClosed (h '' (j '' F)) := h.isClosed_image.mpr hFc
      obtain ⟨h₂, g1, g2⟩ := push_disc (T := T) hTi (D := j '' D i) (L := j '' L i) (Y := Y)
        (C := h '' (j '' F)) d1 hline (image_mono hLD)
        (by
          left
          refine ⟨?_, ?_⟩
          · rw [d2]
            exact image_mono hLb
          · rintro x ⟨hx, y, hy, rfl⟩
            refine mem_image_of_mem j ?_
            rcases hYN _ hx y hy rfl with h4 | h4
            · exact h4
            · have h5 : y ∈ D i ∩ N := ⟨hy, c2 ⟨hy, h4⟩⟩
              rw [hDN] at h5
              rcases h5 with rfl | rfl
              · exact haL
              · exact hbL)
        (by rw [d2]; exact mem_image_of_mem j (hLb haL)) (by rw [d2]; exact mem_image_of_mem j (hLb hbL))
        hY (.inl (.inr (.inl (mem_image_of_mem j haN.2)))) (.inl (.inr (.inl (mem_image_of_mem j hbN.2))))
        hC
        (by
          rintro _ ⟨⟨_, ⟨y, hy, rfl⟩, rfl⟩, w, hw, he⟩
          have h4 : h (j w) = j w := h2 i (by simpa using his) _ (mem_image_of_mem j (hLD hw))
          have h5 : j w = j y := h.injective (h4.trans he)
          have h6 : w = y := hji h5
          subst h6
          have h7 : w ∈ D i ∩ N := ⟨hLD hw, hFL i ⟨hy, hw⟩⟩
          rw [hDN] at h7
          rw [← he]
          rcases h7 with rfl | rfl
          · exact .inl rfl
          · exact .inr rfl)
      refine ⟨h.trans h₂, fun y hy => ?_, fun k hk y hy => ?_, fun k hk => ?_⟩
      · show h₂ (h y) = y
        rw [h1 y hy, g1 y (.inl hy)]
      · have hk1 : k ≠ i := fun he => hk (by simp [he])
        have hk2 : k ∉ s := fun he => hk (by simp [he])
        show h₂ (h y) = y
        rw [h2 k hk2 y hy, g1 y (.inr (mem_iUnion₂.mpr ⟨k, hk1, hy⟩))]
      · rintro _ ⟨⟨_, ⟨y, hy, rfl⟩, rfl⟩, hx⟩
        by_cases hki : k = i
        · subst hki
          have h4 : (h.trans h₂) (j y) ∈ h₂ '' (h '' (j '' F)) ∩ j '' D k :=
            ⟨⟨_, ⟨_, mem_image_of_mem j hy, rfl⟩, rfl⟩, hx⟩
          rcases g2 h4 with h5 | h5
          · rw [h5]
            exact mem_image_of_mem j haN.2
          · rw [h5]
            exact mem_image_of_mem j hbN.2
        · have hks : k ∈ s := by simpa [hki] using hk
          have h4 : h₂ (h₂ (h (j y))) = h₂ (h (j y)) := g1 _ (.inr (mem_iUnion₂.mpr ⟨k, hki, hx⟩))
          have h5 : h₂ (h (j y)) = h (j y) := h₂.injective h4
          change h₂ (h (j y)) ∈ _ at hx
          show h₂ (h (j y)) ∈ _
          rw [h5] at hx ⊢
          exact h3 k hks ⟨⟨_, mem_image_of_mem j hy, rfl⟩, hx⟩
  obtain ⟨H, f1, -, f3⟩ := main Finset.univ
  have hfixK : ∀ y ∈ K, H y = y := fun y hy => f1 y (.inl hy)
  have hran : ∀ x, x ∈ range j ↔ H x ∈ range j := by
    intro x
    constructor
    · intro hx
      by_contra hcon
      have h1 : H x ∈ K := (hu ▸ mem_univ (H x) : H x ∈ range j ∪ K).resolve_left hcon
      have h2 := H.injective (hfixK _ h1)
      exact hcon (by rw [h2]; exact hx)
    · intro hx
      by_contra hcon
      have h1 : x ∈ K := (hu ▸ mem_univ x : x ∈ range j ∪ K).resolve_left hcon
      exact hcon (hfixK x h1 ▸ hx)
  let e : S ≃ₜ range j := hj.isEmbedding.toHomeomorph
  let h : S ≃ₜ S := e.trans ((H.subtype hran).trans e.symm)
  have hjh : ∀ x, j (h x) = H (j x) := fun x => by
    have h1 : e (h x) = (H.subtype hran) (e x) := e.apply_symm_apply _
    exact congrArg Subtype.val h1
  have hfixN : ∀ n ∈ N, h n = n := fun n hn =>
    hji ((hjh n).trans (f1 _ (.inr (.inl (mem_image_of_mem j hn)))))
  refine ⟨h, hfixN, ?_, fun i => ?_⟩
  · rintro _ ⟨⟨y, hy, rfl⟩, hz⟩
    have h1 : H (j (h y)) = j (h y) := f1 _ (.inr (.inr (mem_image_of_mem j hz)))
    rw [hjh] at h1
    have h2 : H (j y) = j y := H.injective h1
    have h3 : h y = y := hji ((hjh y).trans h2)
    rw [h3] at hz ⊢
    exact hFZ ⟨hy, hz⟩
  · rintro _ ⟨⟨y, hy, rfl⟩, hz⟩
    obtain ⟨w, hw, he⟩ := f3 i (Finset.mem_univ i)
      ⟨⟨j y, mem_image_of_mem j hy, (hjh y).symm⟩, mem_image_of_mem j hz⟩
    exact hji he ▸ hw
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Topology Metric GraphMinor.Surface
variable {S : Type} [TopologicalSpace S] [T2Space S]
theorem arcComponentsIn_of_pieces {W : Set S} {P : Set (Set S)} (hP : P.Finite)
    (hpc : ∀ p ∈ P, IsPathConnected p) (hd : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint p q)
    (hcl : ∀ p ∈ P, closure p ∩ W ⊆ p) (hW : W = ⋃₀ P) : arcComponentsIn W = P := by
  have hsub : ∀ p ∈ P, p ⊆ W := fun p hp ↦ hW ▸ subset_sUnion_of_mem hp
  have hmem : ∀ p ∈ P, p ∈ arcComponentsIn W := by
    intro p hp
    refine ⟨(hpc p hp).nonempty, hsub p hp, hpc p hp, fun D hD hDc hpD ↦ ?_⟩
    let Q : Set S := ⋃ q ∈ P \ {p}, closure q
    have hQ : IsClosed Q := (hP.subset sdiff_subset).isClosed_biUnion fun _ _ ↦ isClosed_closure
    have hcov : D ⊆ closure p ∪ Q := fun x hx ↦ by
      have hxW := hD hx
      rw [hW] at hxW
      obtain ⟨q, hq, hxq⟩ := hxW
      by_cases hqp : q = p
      · exact Or.inl (subset_closure (hqp ▸ hxq))
      · exact Or.inr (mem_biUnion (show q ∈ P \ {p} from ⟨hq, hqp⟩) (subset_closure hxq))
    refine Subset.antisymm (fun x hx ↦ ?_) hpD
    by_contra hxp
    have hxQ : x ∈ Q := (hcov hx).resolve_left fun h ↦ hxp (hcl p hp ⟨h, hD hx⟩)
    obtain ⟨y₀, hy₀⟩ := (hpc p hp).nonempty
    obtain ⟨y, hyD, hy₁, hy₂⟩ := isPreconnected_closed_iff.mp hDc.isConnected.isPreconnected _ _
      isClosed_closure hQ hcov ⟨y₀, hpD hy₀, subset_closure hy₀⟩ ⟨x, hx, hxQ⟩
    have hyp := hcl p hp ⟨hy₁, hD hyD⟩
    obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.mp hy₂
    have hyq' := hcl q hq.1 ⟨hyq, hD hyD⟩
    exact disjoint_left.mp (hd p hp q hq.1 (Ne.symm hq.2)) hyp hyq'
  ext C
  refine ⟨fun hC ↦ ?_, hmem C⟩
  obtain ⟨x, hx⟩ := hC.1
  have hxW := hC.2.1 hx
  rw [hW] at hxW
  obtain ⟨p, hp, hxp⟩ := hxW
  rw [arcComp_eq_of_mem hC (hmem p hp) hx hxp]
  exact hp
theorem isPathConnected_disc_sdiff {D T : Set S} (hD : IsClosedDisc D) (hT : T ⊆ discBd D) :
    IsPathConnected (D \ T) := by
  obtain ⟨h, g, c⟩ := hD.exists_isChart
  let B : Set ℂ := closedBall 0 1 \ h '' T
  have hTs : h '' T ⊆ sphere 0 1 := c.bd ▸ image_mono hT
  have hB : Convex ℝ B := by
    intro x hx y hy a b ha hb hab
    by_cases hxy : x = y
    · have : a • x + b • y = x := by
        rw [← hxy, ← add_smul, hab, one_smul]
      rwa [this]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1
      simpa using hy
    rcases eq_or_lt_of_le hb with rfl | hb'
    · have ha1 : a = 1 := by linarith
      subst ha1
      simpa using hx
    have hin := (strictConvex_closedBall ℝ (0 : ℂ) 1) hx.1 hy.1 hxy ha' hb' hab
    rw [interior_closedBall _ one_ne_zero] at hin
    refine ⟨ball_subset_closedBall hin, fun hmem ↦ ?_⟩
    have := hTs hmem
    rw [mem_sphere_zero_iff_norm] at this
    rw [mem_ball_zero_iff] at hin
    linarith
  have hB0 : (0 : ℂ) ∈ B := ⟨by simp, fun hmem ↦ by
    have := hTs hmem
    simp at this⟩
  have heq : D \ T = g '' B := by
    ext x
    constructor
    · rintro ⟨hx, hxT⟩
      refine ⟨h x, ⟨c.hm hx, ?_⟩, c.gh hx⟩
      rintro ⟨y, hy, he⟩
      have hyD := discBd_subset _ (hT hy)
      exact hxT (by rw [← c.gh hx, ← he, c.gh hyD]; exact hy)
    · rintro ⟨z, ⟨hz, hzT⟩, rfl⟩
      refine ⟨c.gm hz, fun hg ↦ hzT ⟨_, hg, c.hg hz⟩⟩
  rw [heq]
  exact (hB.isPathConnected ⟨0, hB0⟩).image' (c.gc.mono sdiff_subset)
theorem closure_disc_sdiff {D T : Set S} (hD : IsClosedDisc D) (hT : T ⊆ discBd D) :
    closure (D \ T) = D := by
  obtain ⟨h, g, c⟩ := hD.exists_isChart
  have hcl : IsClosed D := hD.isClosed
  refine Subset.antisymm (closure_minimal sdiff_subset hcl) ?_
  have hTs : h '' T ⊆ sphere 0 1 := c.bd ▸ image_mono hT
  have hsub : g '' ball 0 1 ⊆ D \ T := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' := ball_subset_closedBall hz
    refine ⟨c.gm hz', fun hg ↦ ?_⟩
    have := hTs ⟨_, hg, c.hg hz'⟩
    rw [mem_sphere_zero_iff_norm] at this
    rw [mem_ball_zero_iff] at hz
    linarith
  intro x hx
  have hz := c.hm hx
  have hzc : h x ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]
    exact hz
  have : g (h x) ∈ closure (g '' ball 0 1) :=
    ((c.gc _ hz).mono ball_subset_closedBall).mem_closure_image hzc
  rw [c.gh hx] at this
  exact closure_mono hsub this
theorem not_oArc_subset {E F : Set S} (hE : IsOArc E) (hF : IsOArc F) (hEF : E ⊆ F) {w : S}
    (hw : w ∈ F) (hwE : w ∉ E) : False := by
  obtain ⟨ψ⟩ := hE
  obtain ⟨φ⟩ := hF
  let z₀ : Circle := φ.symm ⟨w, hw⟩
  let u : Circle → Circle := fun t ↦ φ.symm ⟨(ψ t).1, hEF (ψ t).2⟩
  have hu : Continuous u :=
    φ.symm.continuous.comp ((continuous_subtype_val.comp ψ.continuous).subtype_mk _)
  have hne : ∀ t, u t ≠ z₀ := fun t he ↦ by
    have : (⟨(ψ t).1, hEF (ψ t).2⟩ : F) = ⟨w, hw⟩ := φ.symm.injective he
    have h : (ψ t).1 = w := congrArg Subtype.val this
    exact hwE (h ▸ (ψ t).2)
  let v : Circle → Circle := fun t ↦ Circle.exp Real.pi * (u t * z₀⁻¹)
  have hv : Continuous v := by fun_prop
  have hvne : ∀ t, v t ≠ Circle.exp Real.pi := fun t he ↦ by
    have h1 : u t * z₀⁻¹ = 1 := mul_left_cancel (he.trans (mul_one _).symm)
    exact hne t (mul_inv_eq_one.mp h1)
  have hvi : Function.Injective v := fun a b he ↦ by
    have h1 : u a = u b := mul_right_cancel (mul_left_cancel he)
    have h2 := φ.symm.injective h1
    have h3 : (ψ a).1 = (ψ b).1 := Subtype.mk.inj h2
    exact ψ.injective (Subtype.ext h3)
  refine not_injective_circle_real (f := fun t ↦ Complex.arg (v t)) ?_
    (Circle.injective_arg.comp hvi)
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  have hslit : (v t : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨fun h ↦ hvne t ?_, (v t).coe_ne_zero⟩
    rw [← Circle.exp_arg (v t), h]
  exact ContinuousAt.comp (f := fun t ↦ (v t : ℂ)) (Complex.continuousAt_arg hslit)
    (continuous_subtype_val.comp hv).continuousAt
namespace Painting
variable (Γ : Painting S)
theorem bd_subset_skU : bd S ⊆ Γ.skU := by
  intro x hx
  by_cases hV : x ∈ Γ.V
  · exact Or.inl (Or.inl hV)
  have hm : x ∈ Γ.U \ Γ.V := ⟨Γ.bd_subset hx, hV⟩
  have hc : pathComponentIn (Γ.U \ Γ.V) x ∈ Γ.E := GM20.mem_arcComponentsIn_pathComponentIn hm
  have hxc : x ∈ pathComponentIn (Γ.U \ Γ.V) x := mem_pathComponentIn_self hm
  have h2 := size_two_of_border Γ hc ⟨x, hxc, hx⟩
  exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨_, ⟨hc, h2⟩, hxc⟩))
theorem isClosed_skU : IsClosed Γ.skU := by
  obtain ⟨D, h₁, -⟩ := Γ.exists_skDrawing
  exact h₁ ▸ D.isClosed_U
theorem two_mem_sk {e : Set S} (he : e ∈ Γ.E) (h2 : (tilde e).ncard = 2) :
    e ∈ arcComponentsIn (Γ.skU \ Γ.V) := by
  refine ⟨he.1, fun x hx ↦ ⟨Or.inl (Or.inr (mem_iUnion₂.2 ⟨e, ⟨he, h2⟩, hx⟩)), Γ.disjoint_V he hx⟩,
    he.2.2.1, fun D hD hc hsub ↦ ?_⟩
  exact he.2.2.2 D (hD.trans (sdiff_subset_sdiff_left Γ.skU_subset)) hc hsub
theorem sk_cases {e : Set S} (he : e ∈ arcComponentsIn (Γ.skU \ Γ.V)) :
    (e ∈ Γ.E ∧ (tilde e).ncard = 2) ∨
      ∃ c ∈ Γ.E, (tilde c).ncard = 3 ∧ e ⊆ c ∧ e ⊆ discBd (closure c) := by
  obtain ⟨c, hc, hsub⟩ := exists_arcComp_superset he.2.2.1
    (he.2.1.trans (sdiff_subset_sdiff_left Γ.skU_subset))
  rcases Γ.size_cases hc with h2 | h3
  · left
    have heq : e = c := arcComp_eq_of_mem he (Γ.two_mem_sk hc h2) (he.1.some_mem) (hsub he.1.some_mem)
    exact heq ▸ ⟨hc, h2⟩
  · exact Or.inr ⟨c, hc, h3, hsub, fun x hx ↦ Γ.mem_discBd_of_skU hc h3 (hsub hx) (he.2.1 hx).1⟩
theorem sk_line {e : Set S} (he : e ∈ arcComponentsIn (Γ.skU \ Γ.V)) :
    ∃ u v, u ≠ v ∧ tilde e = {u, v} ∧ tilde e ⊆ Γ.V ∧ IsLineWithEnds (closure e) u v := by
  obtain ⟨D, hU, hV⟩ := Γ.exists_skDrawing
  have he' : e ∈ arcComponentsIn (D.U \ D.V) := by rw [hU, hV]; exact he
  have hline : ∃ u v, u ≠ v ∧ closure e ∩ Γ.V = {u, v} ∧ IsLineWithEnds (closure e) u v := by
    rcases D.edge_cond e he' with ⟨u, v, h₁, h₂, h₃⟩ | ⟨u, h₁, h₂⟩
    · exact ⟨u, v, h₁, hV ▸ h₂, h₃⟩
    · exfalso
      rw [hV] at h₁
      rcases Γ.sk_cases he with ⟨h, h2⟩ | ⟨c, hc, h3, hsub, hbd⟩
      · have := h₁ ▸ Γ.closure_inter_V h
        have hcard : ({u} : Set S).ncard = 2 := by rw [this]; exact h2
        simp at hcard
      · obtain ⟨hdisc, hT, hfin⟩ := Γ.isDisc_of_three hc h3
        have hF := hdisc.isOArc_discBd
        have hsub' : closure e ⊆ discBd (closure c) :=
          closure_minimal hbd (IsOArc.isCompact hF).isClosed
        obtain ⟨w, hw, hne⟩ : ∃ w ∈ tilde c, w ≠ u := by
          by_contra hn
          push Not at hn
          have : tilde c ⊆ {u} := hn
          have := ncard_le_ncard this (finite_singleton u)
          simp at this
          omega
        refine not_oArc_subset h₂ hF hsub' (hT hw) fun hwe ↦ hne ?_
        have : w ∈ closure e ∩ Γ.V := ⟨hwe, Γ.tilde_subset_V hc hw⟩
        rw [h₁] at this
        exact this
  obtain ⟨u, v, huv, hset, hL⟩ := hline
  suffices h : tilde e = {u, v} from
    ⟨u, v, huv, h, by rw [h, ← hset]; exact inter_subset_right, hL⟩
  obtain ⟨-, hpc, -, -⟩ := GM20.line_facts hL
  have hsub : e ⊆ closure e \ {u, v} := fun x hx ↦ ⟨subset_closure hx, fun hm ↦ by
    rw [← hset] at hm
    exact (he.2.1 hx).2 hm.2⟩
  have hin : closure e \ {u, v} ⊆ Γ.skU \ Γ.V := fun x hx ↦ by
    refine ⟨closure_minimal (he.2.1.trans sdiff_subset) Γ.isClosed_skU hx.1, fun hV' ↦ hx.2 ?_⟩
    rw [← hset]
    exact ⟨hx.1, hV'⟩
  have heq : closure e \ {u, v} = e := he.2.2.2 _ hin hpc hsub
  rw [tilde, ← hset]
  ext x
  constructor
  · rintro ⟨hx, hxe⟩
    by_contra hn
    exact hxe (heq ▸ ⟨hx, fun h ↦ hn (hset ▸ h)⟩)
  · rintro ⟨hx, hxV⟩
    exact ⟨hx, fun h ↦ (he.2.1 h).2 hxV⟩
theorem sk_size {e : Set S} (he : e ∈ arcComponentsIn (Γ.skU \ Γ.V)) :
    (tilde e).ncard = 2 ∧ (tilde e).Finite := by
  obtain ⟨u, v, huv, ht, -, -⟩ := Γ.sk_line he
  exact ⟨by rw [ht, ncard_pair huv], by rw [ht]; exact (finite_singleton v).insert u⟩
end Painting
def IsCore (Γ : Painting S) (Δ : Set S → Set S) : Prop :=
  ∀ c ∈ Γ.E, (tilde c).ncard = 3 → IsClosedDisc (Δ c) ∧ Δ c ⊆ closure c ∧ tilde c ⊆ discBd (Δ c) ∧
    Δ c ∩ discBd (closure c) = tilde c
def core (Δ : Set S → Set S) (c : Set S) : Set S := Δ c \ tilde c
noncomputable def anyMarch (e : Set S) : List S :=
  open Classical in if h : (tilde e).Finite then h.toFinset.toList else []
theorem anyMarch_set {e : Set S} (h : (tilde e).Finite) : {v | v ∈ anyMarch e} = tilde e := by
  ext x
  simp [anyMarch, h]
theorem anyMarch_nodup (e : Set S) : (anyMarch e).Nodup := by
  classical
  unfold anyMarch
  split_ifs
  · exact Finset.nodup_toList _
  · exact List.nodup_nil
section Thin
variable {Γ : Painting S} {Δ : Set S → Set S}
theorem IsCore.core_subset (hΔ : IsCore Γ Δ) {c : Set S} (hc : c ∈ Γ.E) (h3 : (tilde c).ncard = 3) :
    core Δ c ⊆ c := by
  rintro x ⟨hx, hn⟩
  by_contra hxc
  exact hn ⟨(hΔ c hc h3).2.1 hx, hxc⟩
theorem IsCore.isPathConnected (hΔ : IsCore Γ Δ) {c : Set S} (hc : c ∈ Γ.E)
    (h3 : (tilde c).ncard = 3) : IsPathConnected (core Δ c) :=
  isPathConnected_disc_sdiff (hΔ c hc h3).1 (hΔ c hc h3).2.2.1
theorem IsCore.closure_core (hΔ : IsCore Γ Δ) {c : Set S} (hc : c ∈ Γ.E)
    (h3 : (tilde c).ncard = 3) : closure (core Δ c) = Δ c :=
  closure_disc_sdiff (hΔ c hc h3).1 (hΔ c hc h3).2.2.1
theorem IsCore.tilde_core (hΔ : IsCore Γ Δ) {c : Set S} (hc : c ∈ Γ.E)
    (h3 : (tilde c).ncard = 3) : tilde (core Δ c) = tilde c := by
  rw [tilde, hΔ.closure_core hc h3]
  ext x
  constructor
  · rintro ⟨hx, hn⟩
    by_contra hxc
    exact hn ⟨hx, hxc⟩
  · intro hx
    exact ⟨discBd_subset _ ((hΔ c hc h3).2.2.1 hx), fun h ↦ h.2 hx⟩
def pieces (Γ : Painting S) (Δ : Set S → Set S) : Set (Set S) :=
  arcComponentsIn (Γ.skU \ Γ.V) ∪ core Δ '' {c ∈ Γ.E | (tilde c).ncard = 3}
def thinU (Γ : Painting S) (Δ : Set S → Set S) : Set S :=
  Γ.skU ∪ ⋃ c ∈ {c ∈ Γ.E | (tilde c).ncard = 3}, Δ c
theorem finite_pieces : (pieces Γ Δ).Finite := by
  obtain ⟨D, hU, hV⟩ := Γ.exists_skDrawing
  refine Finite.union ?_ ((Γ.finite_edges.subset fun _ h ↦ h.1).image _)
  have := D.finite_edges
  rwa [hU, hV] at this
theorem disjoint_sk_core (hΔ : IsCore Γ Δ) {e c : Set S} (he : e ∈ arcComponentsIn (Γ.skU \ Γ.V))
    (hc : c ∈ Γ.E) (h3 : (tilde c).ncard = 3) : Disjoint e (core Δ c) := by
  refine disjoint_left.mpr fun x hxe hxc ↦ ?_
  have hb := Γ.mem_discBd_of_skU hc h3 (hΔ.core_subset hc h3 hxc) (he.2.1 hxe).1
  have : x ∈ Δ c ∩ discBd (closure c) := ⟨hxc.1, hb⟩
  rw [(hΔ c hc h3).2.2.2] at this
  exact hxc.2 this
theorem pieces_eq (hΔ : IsCore Γ Δ) : arcComponentsIn (thinU Γ Δ \ Γ.V) = pieces Γ Δ := by
  have hpc : ∀ p ∈ pieces Γ Δ, IsPathConnected p := by
    rintro p (hp | ⟨c, hc, rfl⟩)
    · exact hp.2.2.1
    · exact hΔ.isPathConnected hc.1 hc.2
  refine arcComponentsIn_of_pieces finite_pieces hpc ?_ ?_ ?_
  · rintro p (hp | ⟨c, hc, rfl⟩) q (hq | ⟨c', hc', rfl⟩) hne
    · exact disjoint_iff_forall_ne.mpr fun x hx y hy he ↦ hne
        (arcComp_eq_of_mem hp hq hx (he ▸ hy))
    · exact disjoint_sk_core hΔ hp hc'.1 hc'.2
    · exact (disjoint_sk_core hΔ hq hc.1 hc.2).symm
    · refine disjoint_iff_forall_ne.mpr fun x hx y hy he ↦ hne ?_
      have := arcComp_eq_of_mem hc.1 hc'.1 (hΔ.core_subset hc.1 hc.2 hx)
        (hΔ.core_subset hc'.1 hc'.2 (he ▸ hy))
      rw [this]
  · rintro p (hp | ⟨c, hc, rfl⟩) x ⟨hx, hxW⟩
    · obtain ⟨u, v, -, -, htl, -⟩ := Γ.sk_line hp
      by_contra hn
      exact hxW.2 (htl ⟨hx, hn⟩)
    · rw [hΔ.closure_core hc.1 hc.2] at hx
      exact ⟨hx, fun h ↦ hxW.2 (Γ.tilde_subset_V hc.1 h)⟩
  · ext x
    constructor
    · rintro ⟨hx | hx, hV⟩
      · exact ⟨_, Or.inl (GM20.mem_arcComponentsIn_pathComponentIn ⟨hx, hV⟩),
          mem_pathComponentIn_self ⟨hx, hV⟩⟩
      · obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp hx
        exact ⟨_, Or.inr ⟨c, hc, rfl⟩, hxc, fun h ↦ hV (Γ.tilde_subset_V hc.1 h)⟩
    · rintro ⟨p, hp | ⟨c, hc, rfl⟩, hx⟩
      · exact ⟨Or.inl (hp.2.1 hx).1, (hp.2.1 hx).2⟩
      · exact ⟨Or.inr (mem_biUnion hc hx.1), Γ.disjoint_V hc.1 (hΔ.core_subset hc.1 hc.2 hx)⟩
noncomputable def thinγ (Γ : Painting S) (Δ : Set S → Set S) (g : Set S → List S) (e : Set S) : List S :=
  open Classical in
  if h : ∃ c ∈ Γ.E, (tilde c).ncard = 3 ∧ core Δ c = e then Γ.γ h.choose
  else if e ∈ Γ.E then g e else anyMarch e
theorem core_injOn (hΔ : IsCore Γ Δ) : InjOn (core Δ) {c ∈ Γ.E | (tilde c).ncard = 3} := by
  intro c hc c' hc' he
  obtain ⟨x, hx⟩ := (hΔ.isPathConnected hc.1 hc.2).nonempty
  exact arcComp_eq_of_mem hc.1 hc'.1 (hΔ.core_subset hc.1 hc.2 hx)
    (hΔ.core_subset hc'.1 hc'.2 (he ▸ hx))
theorem thinγ_core (hΔ : IsCore Γ Δ) (g : Set S → List S) {c : Set S} (hc : c ∈ Γ.E)
    (h3 : (tilde c).ncard = 3) : thinγ Γ Δ g (core Δ c) = Γ.γ c := by
  have h : ∃ c' ∈ Γ.E, (tilde c').ncard = 3 ∧ core Δ c' = core Δ c := ⟨c, hc, h3, rfl⟩
  rw [thinγ, dif_pos h]
  obtain ⟨h₁, h₂, h₃⟩ := h.choose_spec
  rw [core_injOn hΔ ⟨h₁, h₂⟩ ⟨hc, h3⟩ h₃]
theorem not_core_of_two (hΔ : IsCore Γ Δ) {e : Set S} (he : e ∈ arcComponentsIn (Γ.skU \ Γ.V)) :
    ¬ ∃ c ∈ Γ.E, (tilde c).ncard = 3 ∧ core Δ c = e := by
  rintro ⟨c, hc, h3, rfl⟩
  obtain ⟨x, hx⟩ := (hΔ.isPathConnected hc h3).nonempty
  exact disjoint_left.mp (disjoint_sk_core hΔ he hc h3) hx hx
theorem thinγ_two (hΔ : IsCore Γ Δ) (g : Set S → List S) {e : Set S} (he : e ∈ Γ.E)
    (h2 : (tilde e).ncard = 2) : thinγ Γ Δ g e = g e := by
  rw [thinγ, dif_neg (not_core_of_two hΔ (Γ.two_mem_sk he h2)), if_pos he]
theorem thinγ_new (hΔ : IsCore Γ Δ) (g : Set S → List S) {e : Set S}
    (he : e ∈ arcComponentsIn (Γ.skU \ Γ.V)) (hn : e ∉ Γ.E) : thinγ Γ Δ g e = anyMarch e := by
  rw [thinγ, dif_neg (not_core_of_two hΔ he), if_neg hn]
noncomputable def thinP (hΔ : IsCore Γ Δ) (g : Set S → List S)
    (hg : ∀ e ∈ Γ.E, (tilde e).ncard = 2 → g e = Γ.γ e ∨ g e = (Γ.γ e).reverse) : Painting S where
  U := thinU Γ Δ
  V := Γ.V
  γ := thinγ Γ Δ g
  isClosed_U := by
    refine Γ.isClosed_skU.union ?_
    refine (Γ.finite_edges.subset fun _ h ↦ h.1).isClosed_biUnion fun c hc ↦ ?_
    exact (hΔ c hc.1 hc.2).1.isClosed
  V_subset := fun x hx ↦ Or.inl (Or.inl (Or.inl hx))
  finite_V := Γ.finite_V
  bd_subset := fun x hx ↦ Or.inl (Γ.bd_subset_skU hx)
  finite_edges := by
    rw [pieces_eq hΔ]
    exact finite_pieces
  edge_shape := by
    rw [pieces_eq hΔ]
    rintro e (he | ⟨c, hc, rfl⟩)
    · obtain ⟨u, v, huv, ht, -, hL⟩ := Γ.sk_line he
      left
      obtain ⟨f, hf⟩ := id hL
      refine ⟨by rw [ht, ncard_pair huv], by rw [ht]; exact (finite_singleton v).insert u, ⟨f⟩, ?_⟩
      rw [ht]
      exact (GM20.line_facts hL).2.2.2
    · right
      rw [hΔ.tilde_core hc.1 hc.2, hΔ.closure_core hc.1 hc.2]
      exact ⟨hc.2, (Γ.isDisc_of_three hc.1 hc.2).2.2, (hΔ c hc.1 hc.2).1, (hΔ c hc.1 hc.2).2.2.1⟩
  γ_nodup := by
    rw [pieces_eq hΔ]
    rintro e (he | ⟨c, hc, rfl⟩)
    · by_cases hE : e ∈ Γ.E
      · rw [thinγ_two hΔ g hE (Γ.sk_size he).1]
        rcases hg e hE (Γ.sk_size he).1 with h | h
        · exact h ▸ Γ.γ_nodup e hE
        · exact h ▸ List.nodup_reverse.mpr (Γ.γ_nodup e hE)
      · rw [thinγ_new hΔ g he hE]
        exact anyMarch_nodup _
    · rw [thinγ_core hΔ g hc.1 hc.2]
      exact Γ.γ_nodup c hc.1
  γ_set := by
    rw [pieces_eq hΔ]
    rintro e (he | ⟨c, hc, rfl⟩)
    · by_cases hE : e ∈ Γ.E
      · rw [thinγ_two hΔ g hE (Γ.sk_size he).1]
        rcases hg e hE (Γ.sk_size he).1 with h | h
        · rw [h]
          exact Γ.γ_set e hE
        · rw [h]
          simpa using Γ.γ_set e hE
      · rw [thinγ_new hΔ g he hE]
        exact anyMarch_set (Γ.sk_size he).2
    · rw [thinγ_core hΔ g hc.1 hc.2, hΔ.tilde_core hc.1 hc.2]
      exact Γ.γ_set c hc.1
  border_edge := by
    rw [pieces_eq hΔ]
    rintro e (he | ⟨c, hc, rfl⟩) hb
    · refine ⟨(Γ.sk_size he).1, ?_⟩
      obtain ⟨x, hxe, hxb⟩ := id hb
      rcases Γ.sk_cases he with ⟨h, -⟩ | ⟨c, hc, h3, hsub, -⟩
      · exact (Γ.border_edge e h hb).2
      · have := size_two_of_border Γ hc ⟨x, hsub hxe, hxb⟩
        omega
    · obtain ⟨x, hxe, hxb⟩ := id hb
      have := size_two_of_border Γ hc.1 ⟨x, hΔ.core_subset hc.1 hc.2 hxe, hxb⟩
      have := hc.2
      omega
end Thin
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Topology Metric GraphMinor.Surface
variable {S : Type} [TopologicalSpace S] [T2Space S]
structure LensAt (D Δ T : Set S) (L R : Fin 3 → Set S) : Prop where
  disc : IsClosedDisc Δ
  sub : Δ ⊆ D
  T_bd : T ⊆ discBd Δ
  cap : Δ ∩ discBd D = T
  bdΔ : discBd Δ ⊆ ⋃ i, L i
  lens : ∀ i, ∃ a b d, T = {a, b, d} ∧ a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ IsLens D Δ (L i) (R i) a b d
  inter : ∀ i j, i ≠ j → R i ∩ R j ⊆ T
  cover : D = Δ ∪ ⋃ i, R i
theorem exists_lensAt {D T : Set S} (hD : IsClosedDisc D) (hT : T ⊆ discBd D) (h3 : T.ncard = 3) :
    ∃ Δ, ∃ L R : Fin 3 → Set S, LensAt D Δ T L R := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := ncard_eq_three.mp h3
  have ha : a ∈ discBd D := hT (by simp)
  have hb : b ∈ discBd D := hT (by simp)
  have hc : c ∈ discBd D := hT (by simp)
  obtain ⟨Δ, L₁, L₂, L₃, R₁, R₂, R₃, h₁, h₂, h₃, h₄, h₅, h₆, h₇, l₁, l₂, l₃, i₁, i₂, i₃, hcov⟩ :=
    exists_lenses hD ha hb hc hab hac hbc
  refine ⟨Δ, ![L₁, L₂, L₃], ![R₁, R₂, R₃], ⟨h₁, h₂, ?_, h₆, ?_, ?_, ?_, ?_⟩⟩
  · rintro x (rfl | rfl | rfl)
    · exact h₃
    · exact h₄
    · exact h₅
  · intro x hx
    rcases h₇ hx with (h | h) | h
    · exact mem_iUnion.2 ⟨0, h⟩
    · exact mem_iUnion.2 ⟨1, h⟩
    · exact mem_iUnion.2 ⟨2, h⟩
  · intro i
    fin_cases i
    · exact ⟨a, b, c, rfl, hab, hac, hbc, l₁⟩
    · refine ⟨b, c, a, ?_, hbc, hab.symm, hac.symm, l₂⟩
      ext x
      simp only [mem_insert_iff, mem_singleton_iff]
      tauto
    · refine ⟨c, a, b, ?_, hac.symm, hbc.symm, hab, l₃⟩
      ext x
      simp only [mem_insert_iff, mem_singleton_iff]
      tauto
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact i₁
      | exact i₂
      | exact i₃
      | (rw [inter_comm]; first | exact i₁ | exact i₂ | exact i₃)
  · rw [hcov]
    ext x
    simp only [mem_union, mem_iUnion, Fin.exists_fin_succ, Fin.exists_fin_one]
    simp
    tauto
namespace LensAt
variable {D Δ T : Set S} {L R : Fin 3 → Set S}
theorem line_mem {M : Set S} {u v : S} (h : IsLineWithEnds M u v) : u ∈ M ∧ v ∈ M := by
  obtain ⟨f, h0, h1⟩ := h
  exact ⟨h0 ▸ (f 0).2, h1 ▸ (f 1).2⟩
theorem inter_T (h : LensAt D Δ T L R) (i : Fin 3) :
    ∃ a b, IsLineWithEnds (L i) a b ∧ R i ∩ T = {a, b} ∧ a ≠ b := by
  obtain ⟨a, b, d, rfl, hab, had, hbd, hl⟩ := h.lens i
  refine ⟨a, b, hl.line, ?_, hab⟩
  have hsub : L i ⊆ R i := hl.L_bd.trans (discBd_subset _)
  obtain ⟨ha, hb⟩ := line_mem hl.line
  ext x
  constructor
  · rintro ⟨hx, rfl | rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hx hl.third
  · rintro (rfl | rfl)
    · exact ⟨hsub ha, by simp⟩
    · exact ⟨hsub hb, by simp⟩
end LensAt
def IsLensed (Γ : Painting S) (Δ : Set S → Set S) (L R : Set S → Fin 3 → Set S) : Prop :=
  ∀ c ∈ Γ.E, (tilde c).ncard = 3 → LensAt (closure c) (Δ c) (tilde c) (L c) (R c)
theorem exists_isLensed (Γ : Painting S) : ∃ Δ L R, IsLensed Γ Δ L R := by
  classical
  have h : ∀ c : Set S, ∃ Δ, ∃ L R : Fin 3 → Set S, c ∈ Γ.E → (tilde c).ncard = 3 →
      LensAt (closure c) Δ (tilde c) L R := by
    intro c
    by_cases hc : c ∈ Γ.E ∧ (tilde c).ncard = 3
    · obtain ⟨hD, hT, -⟩ := Γ.isDisc_of_three hc.1 hc.2
      obtain ⟨Δ, L, R, h⟩ := exists_lensAt hD hT hc.2
      exact ⟨Δ, L, R, fun _ _ ↦ h⟩
    · exact ⟨∅, fun _ ↦ ∅, fun _ ↦ ∅, fun h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ hc⟩
  choose Δ L R h using h
  exact ⟨Δ, L, R, h⟩
section
variable {Γ : Painting S} {Δ : Set S → Set S} {L R : Set S → Fin 3 → Set S}
theorem IsLensed.isCore (hl : IsLensed Γ Δ L R) : IsCore Γ Δ := fun c hc h3 ↦
  ⟨(hl c hc h3).disc, (hl c hc h3).sub, (hl c hc h3).T_bd, (hl c hc h3).cap⟩
theorem closure_inter_closure_subset {c c' : Set S} (hc : c ∈ Γ.E) (hc' : c' ∈ Γ.E) (hne : c ≠ c') :
    closure c ∩ closure c' ⊆ Γ.V := by
  rintro x ⟨h₁, h₂⟩
  by_contra hn
  rcases Γ.closure_subset hc h₁ with h₃ | h₃
  · rcases Γ.closure_subset hc' h₂ with h₄ | h₄
    · exact hne (arcComp_eq_of_mem hc hc' h₃ h₄)
    · exact hn h₄
  · exact hn h₃
def fixedZ (Γ : Painting S) (Δ : Set S → Set S) : Set S :=
  Γ.V ∪ (⋃ e ∈ {e ∈ Γ.E | (tilde e).ncard = 2}, closure e) ∪
    ⋃ c ∈ {c ∈ Γ.E | (tilde c).ncard = 3}, Δ c
theorem isClosed_fixedZ (hΔ : IsCore Γ Δ) : IsClosed (fixedZ Γ Δ) := by
  refine (Γ.finite_V.isClosed.union ?_).union ?_
  · exact (Γ.finite_edges.subset fun _ h ↦ h.1).isClosed_biUnion fun _ _ ↦ isClosed_closure
  · exact (Γ.finite_edges.subset fun _ h ↦ h.1).isClosed_biUnion fun c hc ↦
      (hΔ c hc.1 hc.2).1.isClosed
theorem fixedZ_subset : fixedZ Γ Δ ⊆ thinU Γ Δ := by
  rintro x ((hx | hx) | hx)
  · exact Or.inl (Or.inl (Or.inl hx))
  · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hx
    rcases Γ.closure_subset he.1 hxe with h | h
    · exact Or.inl (Or.inl (Or.inr (mem_iUnion₂.2 ⟨e, he, h⟩)))
    · exact Or.inl (Or.inl (Or.inl h))
  · exact Or.inr hx
theorem lens_inter_fixedZ (hl : IsLensed Γ Δ L R) {c : Set S} (hc : c ∈ Γ.E)
    (h3 : (tilde c).ncard = 3) (i : Fin 3) : R c i ∩ fixedZ Γ Δ ⊆ L c i := by
  obtain ⟨a, b, d, ht, -, -, -, hlens⟩ := (hl c hc h3).lens i
  have hV : ∀ x ∈ R c i, x ∈ Γ.V → x ∈ L c i := fun x hx hxV ↦ by
    have h₁ : x ∈ closure c ∩ Γ.V := ⟨hlens.sub hx, hxV⟩
    rw [Γ.closure_inter_V hc] at h₁
    obtain ⟨u, v, hline, hset, -⟩ := (hl c hc h3).inter_T i
    have h₂ : x ∈ R c i ∩ tilde c := ⟨hx, h₁⟩
    rw [hset] at h₂
    obtain ⟨hu, hv⟩ := LensAt.line_mem hline
    rcases h₂ with rfl | rfl
    · exact hu
    · exact hv
  rintro x ⟨hx, (hz | hz) | hz⟩
  · exact hV x hx hz
  · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hz
    have hne : c ≠ e := fun h ↦ by
      have := he.2
      rw [← h] at this
      omega
    exact hV x hx (closure_inter_closure_subset hc he.1 hne ⟨hlens.sub hx, hxe⟩)
  · obtain ⟨c', hc', hxc⟩ := mem_iUnion₂.mp hz
    by_cases hcc : c = c'
    · subst hcc
      rw [← hlens.inter]
      exact ⟨hx, hxc⟩
    · exact hV x hx (closure_inter_closure_subset hc hc'.1 hcc
        ⟨hlens.sub hx, (hl c' hc'.1 hc'.2).sub hxc⟩)
theorem exists_push (hS : IsSurface S) (hl : IsLensed Γ Δ L R) {F : Set S} (hF : IsOArc F)
    (hFU : F ∩ thinU Γ Δ ⊆ Γ.V) :
    ∃ h : S ≃ₜ S, (∀ n ∈ Γ.V, h n = n) ∧ (h '' F) ∩ Γ.U ⊆ Γ.V := by
  let Z3 : Type := {c : Set S // c ∈ Γ.E ∧ (tilde c).ncard = 3}
  haveI : Finite Z3 := (Γ.finite_edges.subset fun _ h ↦ h.1).to_subtype
  let ι : Type := Z3 × Fin 3
  obtain ⟨h, hfix, hZ', hD'⟩ := push_off_side (ι := ι) hS (N := Γ.V) (Z := fixedZ Γ Δ)
    (D := fun i ↦ R i.1.1 i.2) (L := fun i ↦ L i.1.1 i.2) Γ.finite_V (isClosed_fixedZ hl.isCore)
    (fun i ↦ by
      obtain ⟨a, b, d, ht, -, -, -, hlens⟩ := (hl _ i.1.2.1 i.1.2.2).lens i.2
      exact hlens.disc)
    (fun i ↦ by
      rcases i with ⟨⟨c, hc, h3⟩, i⟩
      obtain ⟨a, b, hline, hset, -⟩ := (hl c hc h3).inter_T i
      obtain ⟨a', b', d', ht, -, -, -, hlens⟩ := (hl c hc h3).lens i
      refine ⟨a, b, hline, ?_, hlens.L_bd, ?_⟩
      · have heq : R c i ∩ Γ.V = R c i ∩ tilde c := by
          rw [← Γ.closure_inter_V hc]
          ext x
          exact ⟨fun hx ↦ ⟨hx.1, hlens.sub hx.1, hx.2⟩, fun hx ↦ ⟨hx.1, hx.2.2⟩⟩
        exact heq.trans hset
      · rintro x ⟨hx, hxb⟩
        rcases Γ.closure_subset hc (hlens.sub hx) with h | h
        · have := size_two_of_border Γ hc ⟨x, h, hxb⟩
          omega
        · exact h)
    (fun i j hij ↦ by
      obtain ⟨⟨c, hc, h3⟩, i'⟩ := i
      obtain ⟨⟨c', hc', h3'⟩, j'⟩ := j
      obtain ⟨_, _, _, -, -, -, -, l₁⟩ := (hl c hc h3).lens i'
      obtain ⟨_, _, _, -, -, -, -, l₂⟩ := (hl c' hc' h3').lens j'
      by_cases hcc : c = c'
      · subst hcc
        have hne : i' ≠ j' := fun he ↦ hij (by rw [he])
        exact ((hl c hc h3).inter _ _ hne).trans (Γ.tilde_subset_V hc)
      · exact (inter_subset_inter l₁.sub l₂.sub).trans (closure_inter_closure_subset hc hc' hcc))
    (fun i ↦ lens_inter_fixedZ hl i.1.2.1 i.1.2.2 i.2)
    hF (fun x hx ↦ hFU ⟨hx.1, fixedZ_subset hx.2⟩)
    (fun i x hx ↦ by
      rcases i with ⟨⟨c, hc, h3⟩, i⟩
      obtain ⟨_, _, _, -, -, -, -, l₁⟩ := (hl c hc h3).lens i
      exact hFU ⟨hx.1, Or.inr (mem_biUnion (show c ∈ {c ∈ Γ.E | (tilde c).ncard = 3} from ⟨hc, h3⟩)
        (l₁.sub_Δ hx.2))⟩)
  refine ⟨h, hfix, ?_⟩
  rintro x ⟨hxF, hxU⟩
  by_contra hn
  have hm : x ∈ Γ.U \ Γ.V := ⟨hxU, hn⟩
  have hc : pathComponentIn (Γ.U \ Γ.V) x ∈ Γ.E := GM20.mem_arcComponentsIn_pathComponentIn hm
  have hxc : x ∈ pathComponentIn (Γ.U \ Γ.V) x := mem_pathComponentIn_self hm
  rcases Γ.size_cases hc with h2 | h3
  · exact hn (hZ' ⟨hxF, Or.inl (Or.inr (mem_iUnion₂.2 ⟨_, ⟨hc, h2⟩, subset_closure hxc⟩))⟩)
  · have hcov := (hl _ hc h3).cover
    have hx' : x ∈ closure (pathComponentIn (Γ.U \ Γ.V) x) := subset_closure hxc
    rw [hcov] at hx'
    rcases hx' with hx' | hx'
    · exact hn (hZ' ⟨hxF, Or.inr (mem_biUnion (show _ ∈ {c ∈ Γ.E | (tilde c).ncard = 3} from ⟨hc, h3⟩) hx')⟩)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx'
      exact hn (hD' (⟨⟨_, hc, h3⟩, i⟩ : ι) ⟨hxF, hi⟩)
theorem thin_internally (hS : IsSurface S) (hΓ : Γ.IsInternallyThreeConnected)
    (hl : IsLensed Γ Δ L R) (g : Set S → List S)
    (hg : ∀ e ∈ Γ.E, (tilde e).ncard = 2 → g e = Γ.γ e ∨ g e = (Γ.γ e).reverse) :
    (thinP hl.isCore g hg).IsInternallyThreeConnected := by
  have hΔ := hl.isCore
  refine ⟨?_, ?_⟩
  · change (arcComponentsIn (thinU Γ Δ \ Γ.V)).Nonempty
    rw [pieces_eq hΔ]
    obtain ⟨e, he⟩ := hΓ.1
    rcases Γ.size_cases he with h2 | h3
    · exact ⟨e, Or.inl (Γ.two_mem_sk he h2)⟩
    · exact ⟨_, Or.inr ⟨e, ⟨he, h3⟩, rfl⟩⟩
  · intro F hF hFU hfin hcard
    change F ∩ thinU Γ Δ ⊆ Γ.V at hFU
    change (F ∩ Γ.V).ncard + _ ≤ 2 at hcard
    obtain ⟨h, hfix, hnorm⟩ := exists_push hS hl hF hFU
    have hsymm : ∀ n ∈ Γ.V, h.symm n = n := fun n hn ↦ by
      rw [Homeomorph.symm_apply_eq, hfix n hn]
    have hF' : (h '' F) ∩ Γ.V ⊆ F ∩ Γ.V := by
      rintro _ ⟨⟨y, hy, rfl⟩, hn⟩
      have h₁ := hsymm _ hn
      rw [h.symm_apply_apply] at h₁
      rw [← h₁] at hn ⊢
      exact ⟨hy, hn⟩
    have hbd : (h '' F) ∩ bd S = h '' (F ∩ bd S) := by
      rw [image_inter h.injective, image_bd h]
    have hcard' : ((h '' F) ∩ bd S).ncard = (F ∩ bd S).ncard := by
      rw [hbd, ncard_image_of_injective _ h.injective]
    have hle : ((h '' F) ∩ Γ.V).ncard + ((h '' F) ∩ bd S).ncard ≤ 2 := by
      have := Set.ncard_le_ncard hF' (Γ.finite_V.inter_of_right _)
      rw [hcard']
      omega
    obtain ⟨D, h₁, h₂, h₄⟩ := hΓ.2 _ (GM20.image_isOArc h hF) hnorm
      (by rw [hbd]; exact hfin.image _) hle
    refine ⟨h.symm '' D, GM20.image_isClosedDisc h.symm h₁, ?_, ?_⟩
    · rw [GM20.image_discBd, h₂, ← image_comp]
      simp
    · rintro _ ⟨⟨y, hy, rfl⟩, hn⟩
      have h₅ : h.symm y ∈ Γ.V := hn
      have hyN : y = h (h.symm y) := by simp
      rw [hfix _ h₅] at hyN
      have h₆ : y ∈ Γ.V := by rw [hyN]; exact h₅
      rw [hsymm y h₆]
      exact (hF' ⟨h₄ ⟨hy, h₆⟩, h₆⟩).1
theorem thin_region (hS : IsSurface S) (hl : IsLensed Γ Δ L R) (g : Set S → List S)
    (hg : ∀ e ∈ Γ.E, (tilde e).ncard = 2 → g e = Γ.γ e ∨ g e = (Γ.γ e).reverse) :
    ∀ e ∈ (thinP hl.isCore g hg).E, (tilde e).ncard = 3 → ∀ r ∈ (thinP hl.isCore g hg).regions,
      3 ≤ (closure r ∩ (thinP hl.isCore g hg).V).ncard →
      ∀ f ∈ componentsIn (e ∩ closure r), (closure f ∩ bd S).Nonempty := by
  have hΔ := hl.isCore
  obtain ⟨-, -, hman⟩ := id hS
  intro e he h3e r hr hcard f hf
  exfalso
  change e ∈ arcComponentsIn (thinU Γ Δ \ Γ.V) at he
  rw [pieces_eq hΔ] at he
  obtain ⟨y₀, hy₀, rfl⟩ := id hf
  obtain ⟨c, hc, rfl⟩ : ∃ c, (c ∈ Γ.E ∧ (tilde c).ncard = 3) ∧ core Δ c = e := by
    rcases he with he | ⟨c, hc, rfl⟩
    · have := (Γ.sk_size he).1
      omega
    · exact ⟨c, hc, rfl⟩
  obtain ⟨hc, h3⟩ := hc
  obtain ⟨hxc, hxr⟩ := hy₀
  obtain ⟨r₀, hr₀, hrr⟩ := id hr
  have hrU : r ⊆ (thinU Γ Δ)ᶜ := hrr ▸ connectedComponentIn_subset _ _
  have hrc : IsPreconnected r := hrr ▸ isPreconnected_connectedComponentIn
  have hlc := hl c hc h3
  have hΔU : Δ c ⊆ thinU Γ Δ := fun x hx ↦ Or.inr (mem_biUnion (show c ∈ {c ∈ Γ.E | (tilde c).ncard = 3}
    from ⟨hc, h3⟩) hx)
  have hbdU : discBd (closure c) ⊆ thinU Γ Δ := fun x hx ↦ Or.inl (Or.inr (mem_biUnion
    (show c ∈ {c ∈ Γ.E | (tilde c).ncard = 3} from ⟨hc, h3⟩) hx))
  have hopen : ∀ {W : Set S}, IsOpen W → y₀ ∈ W → (W ∩ r).Nonempty := fun hW hy ↦
    mem_closure_iff.mp hxr _ hW hy
  by_cases hint : y₀ ∈ discBd (Δ c)
  · obtain ⟨i, hi⟩ := mem_iUnion.mp (hlc.bdΔ hint)
    obtain ⟨a, b, d, ht, -, -, -, hlens⟩ := hlc.lens i
    have hyT : y₀ ∉ tilde c := hxc.2
    have hyR : y₀ ∈ R c i := hlens.L_bd.trans (discBd_subset _) hi
    have hyD : y₀ ∉ discBd (closure c) := fun h ↦ hyT (by
      rw [← hlc.cap]
      exact ⟨hlens.sub_Δ hi, h⟩)
    let W : Set S := discInt (closure c) \ ⋃ j ∈ ({i}ᶜ : Set (Fin 3)), R c j
    have hW : IsOpen W := by
      refine ((Γ.isDisc_of_three hc h3).1.isOpen_discInt hman).sdiff ?_
      refine (Set.toFinite _).isClosed_biUnion fun j _ ↦ ?_
      obtain ⟨_, _, _, -, -, -, -, hlj⟩ := hlc.lens j
      exact hlj.disc.isClosed
    have hyW : y₀ ∈ W := by
      refine ⟨⟨hlens.sub hyR, hyD⟩, fun hm ↦ ?_⟩
      obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp hm
      exact hyT (hlc.inter i j (Ne.symm hj) ⟨hyR, hyj⟩)
    obtain ⟨y, hyw, hyr⟩ := hopen hW hyW
    have hyR' : y ∈ R c i := by
      have hyD' : y ∈ closure c := hyw.1.1
      rw [hlc.cover] at hyD'
      rcases hyD' with h | h
      · exact absurd (hΔU h) (hrU hyr)
      · obtain ⟨j, hj⟩ := mem_iUnion.mp h
        by_cases hji : j = i
        · exact hji ▸ hj
        · exact absurd (mem_biUnion (show j ∈ ({i}ᶜ : Set (Fin 3)) from hji) hj) hyw.2
    have hdisj : Disjoint r (discBd (R c i)) := disjoint_left.mpr fun x hxr hxb ↦ by
      rcases hlens.bd hxb with h | h
      · exact hrU hxr (hΔU (hlens.sub_Δ h))
      · exact hrU hxr (hbdU h)
    have hsubR : r ⊆ discInt (R c i) := by
      have hcover : r ⊆ discInt (R c i) ∪ (R c i)ᶜ := fun x hx ↦ by
        by_cases hxR : x ∈ R c i
        · exact Or.inl ⟨hxR, disjoint_left.mp hdisj hx⟩
        · exact Or.inr hxR
      refine hrc.subset_left_of_subset_union (hlens.disc.isOpen_discInt hman)
        hlens.disc.isClosed.isOpen_compl ?_ hcover ?_
      · exact disjoint_left.mpr fun x hx hxn ↦ hxn hx.1
      · exact ⟨y, hyr, hyR', disjoint_left.mp hdisj hyr⟩
    have hclR : closure r ⊆ R c i :=
      closure_minimal (hsubR.trans sdiff_subset) hlens.disc.isClosed
    obtain ⟨u, v, -, hset, -⟩ := hlc.inter_T i
    have hsub : closure r ∩ Γ.V ⊆ {u, v} := fun x hx ↦ by
      rw [← hset]
      refine ⟨hclR hx.1, ?_⟩
      rw [← Γ.closure_inter_V hc]
      exact ⟨hlens.sub (hclR hx.1), hx.2⟩
    have hle := Set.ncard_le_ncard hsub (toFinite _)
    have h2 : ({u, v} : Set S).ncard ≤ 2 := (Set.ncard_insert_le u {v}).trans (by simp)
    change 3 ≤ (closure r ∩ Γ.V).ncard at hcard
    omega
  · obtain ⟨y, hyw, hyr⟩ := hopen (hlc.disc.isOpen_discInt hman) ⟨hxc.1, hint⟩
    exact hrU hyr (hΔU hyw.1)
end
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface
variable {S : Type} [TopologicalSpace S] [T2Space S]
section Arc
variable {Θ : Set S} (f : Circle ≃ₜ Θ)
def arcOf (a b : ℝ) : Set S := cuffPoint f '' Ioo a b
theorem cuffPoint_eq {s t : ℝ} (h : cuffPoint f s = cuffPoint f t) :
    ∃ m : ℤ, s = t + m * (2 * Real.pi) := by
  have h1 : f (Circle.exp s) = f (Circle.exp t) := Subtype.ext h
  exact Circle.exp_eq_exp.mp (f.injective h1)
theorem cuffPoint_injOn {a b : ℝ} (hab : b ≤ a + 2 * Real.pi) {s t : ℝ} (hs : s ∈ Ico a b)
    (ht : t ∈ Ico a b) (h : cuffPoint f s = cuffPoint f t) : s = t := by
  obtain ⟨m, hm⟩ := cuffPoint_eq f h
  have hpi := Real.pi_pos
  have h0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · have h2 : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
      nlinarith [hs.1, ht.2]
    · have h2 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      nlinarith [ht.1, hs.2]
  rw [hm, h0]
  simp
theorem cuffPoint_injOn_Icc {a b : ℝ} (hab : b < a + 2 * Real.pi) :
    InjOn (cuffPoint f) (Icc a b) := fun s hs t ht h ↦
  cuffPoint_injOn f (b := a + 2 * Real.pi) le_rfl ⟨hs.1, by linarith [hs.2]⟩
    ⟨ht.1, by linarith [ht.2]⟩ h
theorem isPathConnected_arcOf {a b : ℝ} (hab : a < b) : IsPathConnected (arcOf f a b) :=
  ((convex_Ioo a b).isPathConnected (nonempty_Ioo.mpr hab)).image (continuous_cuffPoint f)
theorem closure_arcOf {a b : ℝ} (hab : a < b) : closure (arcOf f a b) = cuffPoint f '' Icc a b := by
  have h := image_closure_of_isCompact (f := cuffPoint f) (s := Ioo a b)
    (by rw [closure_Ioo hab.ne]; exact isCompact_Icc) (continuous_cuffPoint f).continuousOn
  rw [closure_Ioo hab.ne] at h
  exact h.symm
theorem isLine_arcOf {a b : ℝ} (hab : a < b) (hb : b < a + 2 * Real.pi) :
    IsLineWithEnds (closure (arcOf f a b)) (cuffPoint f a) (cuffPoint f b) := by
  rw [closure_arcOf f hab]
  exact GM11.isLine_of_injOn (continuous_cuffPoint f) hab (cuffPoint_injOn_Icc f hb)
theorem tilde_arcOf {a b : ℝ} (hab : a < b) (hb : b < a + 2 * Real.pi) :
    tilde (arcOf f a b) = {cuffPoint f a, cuffPoint f b} := by
  rw [tilde, closure_arcOf f hab]
  ext x
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hn⟩
    rcases eq_or_lt_of_le ht.1 with rfl | h1
    · exact Or.inl rfl
    rcases eq_or_lt_of_le ht.2 with rfl | h2
    · exact Or.inr rfl
    exact absurd ⟨t, ⟨h1, h2⟩, rfl⟩ hn
  · rintro (rfl | rfl)
    · refine ⟨⟨a, ⟨le_rfl, hab.le⟩, rfl⟩, ?_⟩
      rintro ⟨t, ht, he⟩
      have := cuffPoint_injOn_Icc f hb ⟨ht.1.le, ht.2.le⟩ ⟨le_rfl, hab.le⟩ he
      linarith [ht.1]
    · refine ⟨⟨b, ⟨hab.le, le_rfl⟩, rfl⟩, ?_⟩
      rintro ⟨t, ht, he⟩
      have := cuffPoint_injOn_Icc f hb ⟨ht.1.le, ht.2.le⟩ ⟨hab.le, le_rfl⟩ he
      linarith [ht.2]
theorem cuffPoint_mem (t : ℝ) : cuffPoint f t ∈ Θ := (f _).2
theorem arcOf_subset (a b : ℝ) : arcOf f a b ⊆ Θ := by
  rintro _ ⟨t, -, rfl⟩
  exact cuffPoint_mem f t
theorem cuffPoint_add_two_pi (t : ℝ) : cuffPoint f (t + 2 * Real.pi) = cuffPoint f t := by
  simp only [cuffPoint]
  rw [exp_add_two_pi]
theorem exists_angle_in (a : ℝ) (x : Θ) : ∃ t ∈ Ico a (a + 2 * Real.pi), cuffPoint f t = x := by
  have hpi := Real.pi_pos
  by_cases hx : (f.symm x) = Circle.exp a
  · refine ⟨a, ⟨le_rfl, by linarith⟩, ?_⟩
    simp only [cuffPoint, ← hx]
    simp
  have hne : (Circle.exp a)⁻¹ * f.symm x ≠ 1 := fun h ↦ hx (inv_mul_eq_one.mp h).symm
  obtain ⟨s, hs0, hs1, hs⟩ := exists_angle hne
  refine ⟨a + s, ⟨by linarith, by linarith⟩, ?_⟩
  simp only [cuffPoint]
  rw [Circle.exp_add, ← hs]
  simp
end Arc
section Frame
variable (par : ∀ C : cuffs S, Circle ≃ₜ C.1)
def upSide (C : cuffs S) : Set S := arcOf (par C) 0 Real.pi
def lowSide (C : cuffs S) : Set S := arcOf (par C) Real.pi (2 * Real.pi)
noncomputable def pt₀ (C : cuffs S) : S := cuffPoint (par C) 0
noncomputable def pt₁ (C : cuffs S) : S := cuffPoint (par C) Real.pi
def frameV : Set S := ⋃ C, {pt₀ par C, pt₁ par C}
theorem cuff_subset_bd (C : cuffs S) : C.1 ⊆ bd S := by
  obtain ⟨C, x, -, rfl⟩ := C
  exact connectedComponentIn_subset _ _
theorem cuffs_disjoint' {C C' : cuffs S} (hne : C ≠ C') : Disjoint C.1 C'.1 := by
  obtain ⟨_, x, hx, rfl⟩ := C
  obtain ⟨_, y, hy, rfl⟩ := C'
  refine disjoint_left.mpr fun z hzx hzy ↦ hne (Subtype.ext ?_)
  simp only
  rw [connectedComponentIn_eq hzx, connectedComponentIn_eq hzy]
theorem pi_lt : Real.pi < 0 + 2 * Real.pi := by linarith [Real.pi_pos]
theorem two_pi_lt : 2 * Real.pi < Real.pi + 2 * Real.pi := by linarith [Real.pi_pos]
theorem tilde_up (C : cuffs S) : tilde (upSide par C) = {pt₀ par C, pt₁ par C} :=
  tilde_arcOf (par C) Real.pi_pos pi_lt
theorem tilde_low (C : cuffs S) : tilde (lowSide par C) = {pt₁ par C, pt₀ par C} := by
  have h := tilde_arcOf (par C) (a := Real.pi) (b := 2 * Real.pi) (by linarith [Real.pi_pos]) two_pi_lt
  have h2 : cuffPoint (par C) (2 * Real.pi) = cuffPoint (par C) 0 := by
    have := cuffPoint_add_two_pi (par C) 0
    rwa [zero_add] at this
  rw [h2] at h
  exact h
theorem pt_ne (C : cuffs S) : pt₀ par C ≠ pt₁ par C :=
  (GM20.line_facts (isLine_arcOf (par C) Real.pi_pos pi_lt)).1
theorem line_up (C : cuffs S) : IsLineWithEnds (closure (upSide par C)) (pt₀ par C) (pt₁ par C) :=
  isLine_arcOf (par C) Real.pi_pos pi_lt
theorem line_low (C : cuffs S) : IsLineWithEnds (closure (lowSide par C)) (pt₁ par C) (pt₀ par C) := by
  have h := isLine_arcOf (par C) (a := Real.pi) (b := 2 * Real.pi) (by linarith [Real.pi_pos]) two_pi_lt
  have h2 : cuffPoint (par C) (2 * Real.pi) = cuffPoint (par C) 0 := by
    have := cuffPoint_add_two_pi (par C) 0
    rwa [zero_add] at this
  rw [h2] at h
  exact h
theorem up_nonempty (C : cuffs S) : (upSide par C).Nonempty :=
  (isPathConnected_arcOf _ Real.pi_pos).nonempty
theorem low_nonempty (C : cuffs S) : (lowSide par C).Nonempty :=
  (isPathConnected_arcOf _ (by linarith [Real.pi_pos])).nonempty
theorem disjoint_up_low (C : cuffs S) : Disjoint (upSide par C) (lowSide par C) := by
  have hpi := Real.pi_pos
  refine disjoint_left.mpr ?_
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, he⟩
  have := cuffPoint_injOn (par C) (a := 0) (b := 2 * Real.pi) (by linarith)
    ⟨hs.1.le, by linarith [hs.2]⟩ ⟨by linarith [ht.1], ht.2⟩ he.symm
  linarith [hs.2, ht.1]
def sidePieces : Set (Set S) := range (upSide par) ∪ range (lowSide par)
theorem sidePieces_mem_cases {s : Set S} (hs : s ∈ sidePieces par) :
    ∃ C : cuffs S, s ⊆ C.1 ∧ s.Nonempty ∧ (s = upSide par C ∨ s = lowSide par C) := by
  rcases hs with ⟨C, rfl⟩ | ⟨C, rfl⟩
  · exact ⟨C, arcOf_subset _ _ _, up_nonempty par C, Or.inl rfl⟩
  · exact ⟨C, arcOf_subset _ _ _, low_nonempty par C, Or.inr rfl⟩
theorem sides_eq (hS : IsSurface S) : arcComponentsIn (bd S \ frameV par) = sidePieces par := by
  have hpi := Real.pi_pos
  have hfin : Finite (cuffs S) := (cuff_statement S hS).2.1.to_subtype
  have hVt : ∀ C : cuffs S, pt₀ par C ∈ frameV par ∧ pt₁ par C ∈ frameV par := fun C ↦
    ⟨mem_iUnion.2 ⟨C, Or.inl rfl⟩, mem_iUnion.2 ⟨C, Or.inr rfl⟩⟩
  refine arcComponentsIn_of_pieces ((finite_range _).union (finite_range _)) ?_ ?_ ?_ ?_
  · rintro s (⟨C, rfl⟩ | ⟨C, rfl⟩)
    · exact isPathConnected_arcOf _ hpi
    · exact isPathConnected_arcOf _ (by linarith)
  · intro s hs t ht hne
    obtain ⟨C, hsC, -, hs'⟩ := sidePieces_mem_cases par hs
    obtain ⟨C', htC, -, ht'⟩ := sidePieces_mem_cases par ht
    by_cases hCC : C = C'
    · subst hCC
      rcases hs' with rfl | rfl <;> rcases ht' with rfl | rfl
      · exact absurd rfl hne
      · exact disjoint_up_low par C
      · exact (disjoint_up_low par C).symm
      · exact absurd rfl hne
    · exact (cuffs_disjoint' hCC).mono hsC htC
  · rintro s (⟨C, rfl⟩ | ⟨C, rfl⟩) x ⟨hx, hxW⟩
    · by_contra hn
      have : x ∈ tilde (upSide par C) := ⟨hx, hn⟩
      rw [tilde_up] at this
      rcases this with rfl | rfl
      · exact hxW.2 (hVt C).1
      · exact hxW.2 (hVt C).2
    · by_contra hn
      have : x ∈ tilde (lowSide par C) := ⟨hx, hn⟩
      rw [tilde_low] at this
      rcases this with rfl | rfl
      · exact hxW.2 (hVt C).2
      · exact hxW.2 (hVt C).1
  · ext x
    constructor
    · rintro ⟨hx, hxV⟩
      let C : cuffs S := ⟨_, x, hx, rfl⟩
      have hxC : x ∈ C.1 := mem_connectedComponentIn hx
      obtain ⟨t, ht, he⟩ := exists_angle_in (par C) 0 ⟨x, hxC⟩
      have he' : cuffPoint (par C) t = x := he
      rcases eq_or_lt_of_le ht.1 with rfl | h0
      · exact absurd (he' ▸ (hVt C).1) hxV
      rcases lt_trichotomy t Real.pi with h1 | rfl | h1
      · exact ⟨_, Or.inl ⟨C, rfl⟩, t, ⟨h0, h1⟩, he'⟩
      · exact absurd (he' ▸ (hVt C).2) hxV
      · exact ⟨_, Or.inr ⟨C, rfl⟩, t, ⟨h1, by linarith [ht.2]⟩, he'⟩
    · rintro ⟨s, hs, hx⟩
      obtain ⟨C, hsC, -, hs'⟩ := sidePieces_mem_cases par hs
      refine ⟨cuff_subset_bd C (hsC hx), fun hxV ↦ ?_⟩
      obtain ⟨C', hC'⟩ := mem_iUnion.mp hxV
      have hxC' : x ∈ C'.1 := by
        rcases hC' with rfl | rfl <;> exact cuffPoint_mem _ _
      by_cases hCC : C = C'
      · subst hCC
        rcases hs' with rfl | rfl
        · have : x ∉ tilde (upSide par C) := fun h ↦ h.2 hx
          rw [tilde_up] at this
          exact this hC'
        · have : x ∉ tilde (lowSide par C) := fun h ↦ h.2 hx
          rw [tilde_low] at this
          rcases hC' with h | h
          · exact this (Or.inr h)
          · exact this (Or.inl h)
      · exact disjoint_left.mp (cuffs_disjoint' hCC) (hsC hx) hxC'
theorem up_injective : Function.Injective (upSide par) := fun C C' he ↦ by
  by_contra hne
  obtain ⟨x, hx⟩ := up_nonempty par C
  exact disjoint_left.mp (cuffs_disjoint' hne) (arcOf_subset _ _ _ hx)
    (arcOf_subset _ _ _ (he ▸ hx))
theorem low_injective : Function.Injective (lowSide par) := fun C C' he ↦ by
  by_contra hne
  obtain ⟨x, hx⟩ := low_nonempty par C
  exact disjoint_left.mp (cuffs_disjoint' hne) (arcOf_subset _ _ _ hx)
    (arcOf_subset _ _ _ (he ▸ hx))
theorem up_ne_low (C C' : cuffs S) : upSide par C ≠ lowSide par C' := fun he ↦ by
  by_cases hCC : C = C'
  · subst hCC
    obtain ⟨x, hx⟩ := up_nonempty par C
    exact disjoint_left.mp (disjoint_up_low par C) hx (he ▸ hx)
  · obtain ⟨x, hx⟩ := up_nonempty par C
    exact disjoint_left.mp (cuffs_disjoint' hCC) (arcOf_subset _ _ _ hx)
      (arcOf_subset _ _ _ (he ▸ hx))
noncomputable def sideγ (s : Set S) : List S :=
  open Classical in
  if h : ∃ C, upSide par C = s then [pt₀ par h.choose, pt₁ par h.choose]
  else if h : ∃ C, lowSide par C = s then [pt₁ par h.choose, pt₀ par h.choose]
  else []
theorem sideγ_up (C : cuffs S) : sideγ par (upSide par C) = [pt₀ par C, pt₁ par C] := by
  have h : ∃ C', upSide par C' = upSide par C := ⟨C, rfl⟩
  rw [sideγ, dif_pos h, up_injective par h.choose_spec]
theorem sideγ_low (C : cuffs S) : sideγ par (lowSide par C) = [pt₁ par C, pt₀ par C] := by
  have h₁ : ¬ ∃ C', upSide par C' = lowSide par C := fun ⟨C', h⟩ ↦ up_ne_low par C' C h
  have h : ∃ C', lowSide par C' = lowSide par C := ⟨C, rfl⟩
  rw [sideγ, dif_neg h₁, dif_pos h, low_injective par h.choose_spec]
theorem side_line {s : Set S} (hs : s ∈ sidePieces par) :
    ∃ x y, x ≠ y ∧ sideγ par s = [x, y] ∧ tilde s = {x, y} ∧ IsLineWithEnds (closure s) x y := by
  rcases hs with ⟨C, rfl⟩ | ⟨C, rfl⟩
  · exact ⟨_, _, pt_ne par C, sideγ_up par C, tilde_up par C, line_up par C⟩
  · exact ⟨_, _, (pt_ne par C).symm, sideγ_low par C, tilde_low par C, line_low par C⟩
noncomputable def stdFrame (hS : IsSurface S) : Frame S where
  V := frameV par
  γ := sideγ par
  isLong s := s ∈ range (lowSide par)
  V_subset := by
    refine iUnion_subset fun C x hx ↦ ?_
    rcases hx with rfl | rfl <;> exact cuff_subset_bd C (cuffPoint_mem _ _)
  finite_V := by
    haveI : Finite (cuffs S) := (cuff_statement S hS).2.1.to_subtype
    exact finite_iUnion fun C ↦ (finite_singleton _).insert _
  finite_sides := by
    haveI : Finite (cuffs S) := (cuff_statement S hS).2.1.to_subtype
    rw [sides_eq par hS]
    exact (finite_range _).union (finite_range _)
  side_shape := by
    rw [sides_eq par hS]
    intro s hs
    obtain ⟨x, y, hxy, -, ht, hL⟩ := side_line par hs
    obtain ⟨f, hf⟩ := id hL
    exact ⟨by rw [ht, ncard_pair hxy], by rw [ht]; exact (finite_singleton y).insert x, ⟨f⟩,
      by rw [ht]; exact (GM20.line_facts hL).2.2.2⟩
  γ_nodup := by
    rw [sides_eq par hS]
    intro s hs
    obtain ⟨x, y, hxy, hγ, -, -⟩ := side_line par hs
    rw [hγ]
    simpa using hxy
  γ_set := by
    rw [sides_eq par hS]
    intro s hs
    obtain ⟨x, y, hxy, hγ, ht, -⟩ := side_line par hs
    rw [hγ, ht]
    ext z
    simp
  long_disjoint := by
    rw [sides_eq par hS]
    rintro _ - _ - hne ⟨C, rfl⟩ ⟨C', rfl⟩
    have hCC : C ≠ C' := fun h ↦ hne (by rw [h])
    rw [tilde_low, tilde_low]
    refine (cuffs_disjoint' hCC).mono ?_ ?_
    · rintro _ (rfl | rfl) <;> exact cuffPoint_mem _ _
    · rintro _ (rfl | rfl) <;> exact cuffPoint_mem _ _
theorem stdFrame_short (hS : IsSurface S) {t : Set S} (ht : t ∈ (stdFrame par hS).shortSides) :
    ∃ C, t = upSide par C := by
  obtain ⟨hs, hl⟩ := ht
  change t ∈ arcComponentsIn (bd S \ frameV par) at hs
  rw [sides_eq par hS] at hs
  rcases hs with ⟨C, rfl⟩ | h
  · exact ⟨C, rfl⟩
  · exact absurd h hl
theorem dirAgrees_or (hS : IsSurface S) {s e : Set S} (hs : s ∈ (stdFrame par hS).sides) {x y : S}
    (hxy : x ≠ y) (hes : e ⊆ s) (hx : x ∈ closure s) (hy : y ∈ closure s) :
    DirAgrees s ((stdFrame par hS).γ s) e [x, y] ∨ DirAgrees s ((stdFrame par hS).γ s) e [y, x] := by
  change s ∈ arcComponentsIn (bd S \ frameV par) at hs
  rw [sides_eq par hS] at hs
  obtain ⟨u, v, -, hγ, -, f, hf0, hf1⟩ := side_line par hs
  change Set.Icc (0 : ℝ) 1 ≃ₜ closure s at f
  have hG : (stdFrame par hS).γ s = [u, v] := hγ
  rw [hG]
  let a := f.symm ⟨x, hx⟩
  let b := f.symm ⟨y, hy⟩
  have hfa : (f a).1 = x := by simp [a]
  have hfb : (f b).1 = y := by simp [b]
  have hne : a ≠ b := fun h ↦ hxy (by rw [← hfa, ← hfb, h])
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl ⟨f, a, b, h, hes, by simpa using hf0.symm, by simpa using hf1.symm,
      by simpa using hfa.symm, by simpa using hfb.symm⟩
  · exact Or.inr ⟨f, b, a, h, hes, by simpa using hf0.symm, by simpa using hf1.symm,
      by simpa using hfb.symm, by simpa using hfa.symm⟩
end Frame
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface
variable {S : Type} [TopologicalSpace S] [T2Space S]
theorem exists_edge_on_cuff (Γ : Painting S) (C : cuffs S) (f : Circle ≃ₜ C.1) :
    ∃ e ∈ Γ.E, e ⊆ C.1 ∧ Painting.IsBorder e := by
  have hpi := Real.pi_pos
  have hinf : (arcOf f 0 1).Infinite := by
    refine (Ioo_infinite (zero_lt_one' ℝ)).image ?_
    refine (cuffPoint_injOn_Icc f (a := 0) (b := 1) (by linarith [Real.pi_gt_three])).mono ?_
    exact Ioo_subset_Icc_self
  obtain ⟨x, hx, hxV⟩ := (hinf.diff Γ.finite_V).nonempty
  have hxC : x ∈ C.1 := arcOf_subset f _ _ hx
  have hxb : x ∈ bd S := cuff_subset_bd C hxC
  have hm : x ∈ Γ.U \ Γ.V := ⟨Γ.bd_subset hxb, hxV⟩
  have hc : pathComponentIn (Γ.U \ Γ.V) x ∈ Γ.E := GM20.mem_arcComponentsIn_pathComponentIn hm
  have hxc : x ∈ pathComponentIn (Γ.U \ Γ.V) x := mem_pathComponentIn_self hm
  have hbo : Painting.IsBorder (pathComponentIn (Γ.U \ Γ.V) x) := ⟨x, hxc, hxb⟩
  refine ⟨_, hc, ?_, hbo⟩
  have key : ∀ C' ∈ cuffs S, x ∈ C' → C' = connectedComponentIn (bd S) x := by
    rintro _ ⟨y, -, rfl⟩ hx'
    exact connectedComponentIn_eq hx'
  rw [key _ C.2 hxC]
  exact hc.2.2.1.isConnected.isPreconnected.subset_connectedComponentIn hxc (Γ.border_edge _ hc hbo).2
theorem arc_eq_of_mem {Θ e : Set S} (f : Circle ≃ₜ Θ) {a b : ℝ} (hab : a < b)
    (hb : b < a + 2 * Real.pi) (he : IsPathConnected e) (heΘ : e ⊆ Θ) (hcl : closure e ⊆ Θ)
    (hL : IsLineWithEnds (closure e) (cuffPoint f a) (cuffPoint f b))
    (ht : tilde e = {cuffPoint f a, cuffPoint f b}) {z : S} (hz : z ∈ e)
    (hza : z ∈ arcOf f a b) : e = arcOf f a b := by
  have hF : IsOArc Θ := ⟨f⟩
  have hLA := isLine_arcOf f hab hb
  have htA := tilde_arcOf f hab hb
  have hsubA : arcOf f a b ⊆ Θ \ {cuffPoint f a, cuffPoint f b} := fun x hx ↦
    ⟨arcOf_subset f _ _ hx, fun hm ↦ (htA ▸ hm : x ∈ tilde (arcOf f a b)).2 hx⟩
  have hsube : e ⊆ Θ \ {cuffPoint f a, cuffPoint f b} := fun x hx ↦
    ⟨heΘ hx, fun hm ↦ (ht ▸ hm : x ∈ tilde e).2 hx⟩
  have hc₁ : closure (arcOf f a b) ⊆ Θ :=
    closure_minimal (arcOf_subset f _ _) (IsOArc.isCompact hF).isClosed
  apply Subset.antisymm
  · intro x hx
    have := subset_line_of_preconnected hF hLA hc₁ he.isConnected.isPreconnected hsube hz
      (subset_closure hza) hx
    by_contra hn
    have hm : x ∈ tilde (arcOf f a b) := ⟨this, hn⟩
    rw [htA] at hm
    exact (hsube hx).2 hm
  · intro x hx
    have := subset_line_of_preconnected hF hL hcl
      (isPathConnected_arcOf f hab).isConnected.isPreconnected hsubA hza (subset_closure hz) hx
    by_contra hn
    have hm : x ∈ tilde e := ⟨this, hn⟩
    rw [ht] at hm
    exact (hsubA hx).2 hm
theorem edge_arc (Γ : Painting S) {e Θ : Set S} (f : Circle ≃ₜ Θ) (he : e ∈ Γ.E)
    (h2 : (tilde e).ncard = 2) (heΘ : e ⊆ Θ) :
    ∃ α θ : ℝ, θ ∈ Ioo 0 (2 * Real.pi) ∧ e = arcOf f α (α + θ) := by
  have hpi := Real.pi_pos
  have hF : IsOArc Θ := ⟨f⟩
  have hcl : closure e ⊆ Θ := closure_minimal heΘ (IsOArc.isCompact hF).isClosed
  obtain ⟨g, hne, ht⟩ := Γ.exists_line he h2
  have hL : IsLineWithEnds (closure e) (g 0).1 (g 1).1 := ⟨g, rfl, rfl⟩
  obtain ⟨a, ha, hax⟩ := exists_angle_in f 0 ⟨(g 0).1, hcl (g 0).2⟩
  obtain ⟨b, hb, hby⟩ := exists_angle_in f a ⟨(g 1).1, hcl (g 1).2⟩
  change cuffPoint f a = _ at hax
  change cuffPoint f b = _ at hby
  rw [← hax, ← hby] at hL ht
  have hab : a < b := by
    rcases eq_or_lt_of_le hb.1 with h | h
    · exact absurd (by rw [← hax, ← hby, h]) hne
    · exact h
  have hb2 := hb.2
  obtain ⟨z, hz⟩ := he.1
  have hzΘ := heΘ hz
  obtain ⟨t, ht₁, htz⟩ := exists_angle_in f a ⟨z, hzΘ⟩
  change cuffPoint f t = z at htz
  have hza : t ≠ a := fun h ↦ by
    have : z ∈ tilde e := ht ▸ Or.inl (by rw [← htz, h])
    exact this.2 hz
  have hzb : t ≠ b := fun h ↦ by
    have : z ∈ tilde e := ht ▸ Or.inr (by rw [← htz, h]; rfl)
    exact this.2 hz
  have hta : a < t := lt_of_le_of_ne ht₁.1 (Ne.symm hza)
  rcases lt_or_gt_of_ne hzb with h | h
  · exact ⟨a, b - a, ⟨by linarith, by linarith⟩, by
      rw [add_sub_cancel]
      exact arc_eq_of_mem f hab hb2 he.2.2.1 heΘ hcl hL ht hz ⟨t, ⟨hta, h⟩, htz⟩⟩
  · have hend : cuffPoint f (a + 2 * Real.pi) = cuffPoint f a := cuffPoint_add_two_pi f a
    refine ⟨b, a + 2 * Real.pi - b, ⟨by linarith, by linarith⟩, ?_⟩
    rw [add_sub_cancel]
    refine arc_eq_of_mem f (a := b) (b := a + 2 * Real.pi) hb2 (by linarith) he.2.2.1 heΘ hcl
      ?_ ?_ hz ⟨t, ⟨h, ht₁.2⟩, htz⟩
    · rw [hend]
      exact GM11.IsLineWithEnds.symm hL
    · rw [hend, ht, pair_comm]
def MovesAlong (h : S ≃ₜ S) {Θ : Set S} (f : Circle ≃ₜ Θ) : Prop :=
  ∃ ψ : Circle ≃ₜ Circle, PreservesCircleOrientation ψ ∧ ∀ z, h (f z).1 = (f (ψ z)).1
theorem MovesAlong.symm {h : S ≃ₜ S} {Θ : Set S} {f : Circle ≃ₜ Θ} (hm : MovesAlong h f) :
    MovesAlong h.symm f := by
  obtain ⟨ψ, hψ, he⟩ := hm
  refine ⟨ψ.symm, preserves_symm hψ, fun z ↦ ?_⟩
  rw [Homeomorph.symm_apply_eq, he]
  simp
theorem MovesAlong.trans {h h' : S ≃ₜ S} {Θ : Set S} {f : Circle ≃ₜ Θ} (hm : MovesAlong h f)
    (hm' : MovesAlong h' f) : MovesAlong (h.trans h') f := by
  obtain ⟨ψ, ⟨l, lc, lm, hl⟩, he⟩ := hm
  obtain ⟨ψ', ⟨l', lc', lm', hl'⟩, he'⟩ := hm'
  refine ⟨ψ.trans ψ', ⟨l' ∘ l, lc'.comp lc, lm'.comp lm, fun t ↦ ?_⟩, fun z ↦ ?_⟩
  · simp only [Homeomorph.trans_apply, Function.comp]
    rw [hl, hl']
  · simp only [Homeomorph.trans_apply]
    rw [he, he']
theorem movesAlong_refl {Θ : Set S} (f : Circle ≃ₜ Θ) : MovesAlong (Homeomorph.refl S) f :=
  ⟨Homeomorph.refl _, ⟨id, continuous_id, strictMono_id, fun _ ↦ rfl⟩, fun _ ↦ rfl⟩
theorem movesAlong_of_fix {h : S ≃ₜ S} {Θ : Set S} (f : Circle ≃ₜ Θ) (hfix : ∀ x ∈ Θ, h x = x) :
    MovesAlong h f :=
  ⟨Homeomorph.refl _, ⟨id, continuous_id, strictMono_id, fun _ ↦ rfl⟩, fun z ↦ hfix _ (f z).2⟩
theorem hasNullSignature_of_moves {h : S ≃ₜ S} {par : ∀ C : cuffs S, Circle ≃ₜ C.1}
    (hm : ∀ C, MovesAlong h (par C)) : HasNullSignature h := by
  intro C φ hC
  obtain ⟨ψ, hψ, he⟩ := hm ⟨C, hC⟩
  let τ : Circle ≃ₜ Circle := φ.trans (par ⟨C, hC⟩).symm
  refine ⟨τ.trans (ψ.trans τ.symm), preserves_conj τ hψ, fun x ↦ ?_⟩
  have h1 : (φ x).1 = ((par ⟨C, hC⟩) (τ x)).1 := by simp [τ]
  rw [h1, he]
  simp [τ]
variable (par : ∀ C : cuffs S, Circle ≃ₜ C.1)
theorem isClosed_cuff (hS : IsSurface S) (C : cuffs S) : IsClosed C.1 :=
  (IsOArc.isCompact ((cuff_statement S hS).2.2 C.1 C.2)).isClosed
theorem exists_move_one (hS : IsSurface S) (C : cuffs S) {e : Set S} {α θ : ℝ}
    (hθ : θ ∈ Ioo 0 (2 * Real.pi)) (he : e = arcOf (par C) α (α + θ)) :
    ∃ h : S ≃ₜ S, MovesAlong h (par C) ∧ (∀ C', C' ≠ C → ∀ x ∈ C'.1, h x = x) ∧
      h '' e = upSide par C := by
  have hpi := Real.pi_pos
  obtain ⟨ψ, hψ, hs⟩ := exists_circle_move (Circle.exp α) hθ
  have hopen : IsOpen (bd S \ C.1)ᶜ := by
    refine (?_ : IsClosed (bd S \ C.1)).isOpen_compl
    have heq : bd S \ C.1 = ⋃ C' ∈ {C' : cuffs S | C' ≠ C}, C'.1 := by
      ext x
      constructor
      · rintro ⟨hx, hn⟩
        exact mem_iUnion₂.2 ⟨⟨_, x, hx, rfl⟩, fun h ↦ hn (by
          rw [← h]
          exact mem_connectedComponentIn hx), mem_connectedComponentIn hx⟩
      · intro hx
        obtain ⟨C', hC', hxC⟩ := mem_iUnion₂.mp hx
        exact ⟨cuff_subset_bd C' hxC, disjoint_left.mp (cuffs_disjoint' hC') hxC⟩
    rw [heq]
    haveI : Finite (cuffs S) := (cuff_statement S hS).2.1.to_subtype
    exact (Set.toFinite _).isClosed_biUnion fun C' _ ↦ isClosed_cuff hS C'
  obtain ⟨h, hh, hfix⟩ := move_cuff S C.1 (bd S \ C.1)ᶜ (par C) ψ hS C.2 hopen
    (fun x hx hn ↦ hn.2 hx) hψ
  have hstep : ∀ s ∈ Icc 0 θ, h (cuffPoint (par C) (α + s)) = cuffPoint (par C) (Real.pi * (s / θ)) := by
    intro s hsm
    simp only [cuffPoint]
    rw [hh, Circle.exp_add, hs s hsm]
  refine ⟨h, ⟨ψ, hψ, hh⟩, fun C' hne x hx ↦ hfix x ?_, ?_⟩
  · intro hU
    exact hU ⟨cuff_subset_bd C' hx, disjoint_left.mp (cuffs_disjoint' hne) hx⟩
  · rw [he]
    ext y
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      have hs₀ : t - α ∈ Ioo 0 θ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hrw := hstep (t - α) ⟨hs₀.1.le, hs₀.2.le⟩
      rw [add_sub_cancel] at hrw
      rw [hrw]
      refine ⟨_, ⟨by
        have := div_pos hs₀.1 hθ.1
        positivity, ?_⟩, rfl⟩
      have : (t - α) / θ < 1 := (div_lt_one hθ.1).mpr hs₀.2
      nlinarith
    · rintro ⟨t, ht, rfl⟩
      have ht' : θ * (t / Real.pi) ∈ Ioo 0 θ := by
        have h1 : 0 < t / Real.pi := div_pos ht.1 hpi
        have h2 : t / Real.pi < 1 := (div_lt_one hpi).mpr ht.2
        exact ⟨mul_pos hθ.1 h1, by nlinarith [hθ.1]⟩
      refine ⟨cuffPoint (par C) (α + θ * (t / Real.pi)), ⟨_, ⟨by linarith [ht'.1], by linarith [ht'.2]⟩,
        rfl⟩, ?_⟩
      rw [hstep _ ⟨ht'.1.le, ht'.2.le⟩]
      have h3 : θ * (t / Real.pi) / θ = t / Real.pi := mul_div_cancel_left₀ _ hθ.1.ne'
      rw [h3, mul_div_cancel₀ _ hpi.ne']
theorem exists_move (hS : IsSurface S) (Γ : Painting S) :
    ∃ h : S ≃ₜ S, (∀ C, MovesAlong h (par C)) ∧
      ∀ C, ∃ e ∈ Γ.E, e ⊆ C.1 ∧ (tilde e).ncard = 2 ∧ h '' e = upSide par C := by
  haveI : Finite (cuffs S) := (cuff_statement S hS).2.1.to_subtype
  haveI := Fintype.ofFinite (cuffs S)
  classical
  have main : ∀ s : Finset (cuffs S), ∃ h : S ≃ₜ S, (∀ C, MovesAlong h (par C)) ∧
      (∀ C, C ∉ s → ∀ x ∈ C.1, h x = x) ∧
      ∀ C ∈ s, ∃ e ∈ Γ.E, e ⊆ C.1 ∧ (tilde e).ncard = 2 ∧ h '' e = upSide par C := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨Homeomorph.refl S, fun C ↦ movesAlong_refl _, fun _ _ _ _ ↦ rfl, fun C hC ↦
        absurd hC (by simp)⟩
    | insert C s hCs ih =>
      obtain ⟨h, h₁, h₂, h₃⟩ := ih
      obtain ⟨e, he, heC, hbo⟩ := exists_edge_on_cuff Γ C (par C)
      have h2 := size_two_of_border Γ he hbo
      obtain ⟨α, θ, hθ, heq⟩ := edge_arc Γ (par C) he h2 heC
      obtain ⟨k, k₁, k₂, k₃⟩ := exists_move_one par hS C hθ heq
      refine ⟨h.trans k, fun C' ↦ ?_, fun C' hC' x hx ↦ ?_, fun C' hC' ↦ ?_⟩
      · refine (h₁ C').trans ?_
        by_cases hCC : C' = C
        · subst hCC
          exact k₁
        · exact movesAlong_of_fix _ (k₂ C' hCC)
      · have hne : C' ≠ C := fun he ↦ hC' (by simp [he])
        have hns : C' ∉ s := fun he ↦ hC' (by simp [he])
        change k (h x) = x
        rw [h₂ C' hns x hx, k₂ C' hne x hx]
      · by_cases hCC : C' = C
        · subst hCC
          refine ⟨e, he, heC, h2, ?_⟩
          have : (h.trans k) '' e = k '' (h '' e) := by
            rw [← image_comp]
            rfl
          rw [this, ← k₃]
          congr 1
          ext y
          constructor
          · rintro ⟨x, hx, rfl⟩
            rwa [h₂ C' hCs x (heC hx)]
          · intro hy
            exact ⟨y, hy, h₂ C' hCs y (heC hy)⟩
        · have hs : C' ∈ s := by simpa [hCC] using hC'
          obtain ⟨e', he', hsub, h2', himg⟩ := h₃ C' hs
          refine ⟨e', he', hsub, h2', ?_⟩
          have : (h.trans k) '' e' = k '' (h '' e') := by
            rw [← image_comp]
            rfl
          rw [this, himg]
          ext y
          constructor
          · rintro ⟨x, hx, rfl⟩
            rwa [k₂ C' hCC x (arcOf_subset _ _ _ hx)]
          · intro hy
            exact ⟨y, hy, k₂ C' hCC y (arcOf_subset _ _ _ hy)⟩
  obtain ⟨h, h₁, -, h₃⟩ := main Finset.univ
  exact ⟨h, h₁, fun C ↦ h₃ C (Finset.mem_univ C)⟩
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface

variable {S : Type} [TopologicalSpace S] [T2Space S]
theorem symm_image_image' (h : S ≃ₜ S) (e : Set S) : h.symm '' (h '' e) = e := by
  rw [← image_comp]
  simp
noncomputable def Painting.push (h : S ≃ₜ S) (Γ : Painting S) : Painting S where
  U := h '' Γ.U
  V := h '' Γ.V
  γ e := (Γ.γ (h.symm '' e)).map h
  isClosed_U := h.isClosed_image.mpr Γ.isClosed_U
  V_subset := image_mono Γ.V_subset
  finite_V := Γ.finite_V.image _
  bd_subset := by
    rw [← image_bd h]
    exact image_mono Γ.bd_subset
  finite_edges := by
    rw [← image_sdiff h.injective, GM20.image_arcComponentsIn]
    exact Γ.finite_edges.image _
  edge_shape := by
    rw [← image_sdiff h.injective, GM20.image_arcComponentsIn]
    rintro _ ⟨c, hc, rfl⟩
    simp only
    rw [GM20.image_tilde, ncard_image_of_injective _ h.injective, ← h.image_closure]
    rcases Γ.edge_shape c hc with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩
    · refine Or.inl ⟨h₁, h₂.image _, GM20.image_isLine h h₃, ?_⟩
      rw [GM20.image_lineEnds, h₄]
    · refine Or.inr ⟨h₁, h₂.image _, GM20.image_isClosedDisc h h₃, ?_⟩
      rw [GM20.image_discBd]
      exact image_mono h₄
  γ_nodup := by
    rw [← image_sdiff h.injective, GM20.image_arcComponentsIn]
    rintro _ ⟨c, hc, rfl⟩
    simp only
    rw [symm_image_image' h]
    exact (Γ.γ_nodup c hc).map h.injective
  γ_set := by
    rw [← image_sdiff h.injective, GM20.image_arcComponentsIn]
    rintro _ ⟨c, hc, rfl⟩
    simp only
    rw [symm_image_image' h, GM20.image_tilde, ← Γ.γ_set c hc]
    ext x
    simp
  border_edge := by
    rw [← image_sdiff h.injective, GM20.image_arcComponentsIn]
    rintro _ ⟨c, hc, rfl⟩ hb
    simp only at hb ⊢
    have hb' : Painting.IsBorder c := (isBorder_image h).mp hb
    obtain ⟨h₁, h₂⟩ := Γ.border_edge c hc hb'
    refine ⟨by rw [GM20.image_tilde, ncard_image_of_injective _ h.injective, h₁], ?_⟩
    rw [← image_bd h]
    exact image_mono h₂
section Push
variable (h : S ≃ₜ S) (Γ : Painting S)
theorem push_E : (Γ.push h).E = (fun c ↦ h '' c) '' Γ.E := by
  change arcComponentsIn (h '' Γ.U \ h '' Γ.V) = _
  rw [← image_sdiff h.injective, GM20.image_arcComponentsIn]
  rfl
theorem push_mem {e : Set S} (he : e ∈ Γ.E) : h '' e ∈ (Γ.push h).E := by
  rw [push_E]
  exact ⟨e, he, rfl⟩
theorem push_γ (e : Set S) : (Γ.push h).γ (h '' e) = (Γ.γ e).map h := by
  change (Γ.γ (h.symm '' (h '' e))).map h = _
  rw [symm_image_image' h]
theorem push_internally (hΓ : Γ.IsInternallyThreeConnected) :
    (Γ.push h).IsInternallyThreeConnected := by
  refine ⟨?_, ?_⟩
  · obtain ⟨e, he⟩ := hΓ.1
    exact ⟨_, push_mem h Γ he⟩
  · intro F hF hFU hfin hcard
    change F ∩ h '' Γ.U ⊆ h '' Γ.V at hFU
    change (F ∩ h '' Γ.V).ncard + _ ≤ 2 at hcard
    have himg : ∀ A : Set S, h.symm '' (F ∩ h '' A) = (h.symm '' F) ∩ A := fun A ↦ by
      rw [image_inter h.symm.injective, symm_image_image' h]
    have hbd : h.symm '' (F ∩ bd S) = (h.symm '' F) ∩ bd S := by
      rw [image_inter h.symm.injective, image_bd h.symm]
    obtain ⟨D, h₁, h₂, h₃⟩ := hΓ.2 (h.symm '' F) (GM20.image_isOArc h.symm hF)
      (by
        rw [← himg]
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨v, hv, rfl⟩ := hFU hy
        simpa using hv)
      (by rw [← hbd]; exact hfin.image _)
      (by
        rw [← himg, ← hbd, ncard_image_of_injective _ h.symm.injective,
          ncard_image_of_injective _ h.symm.injective]
        exact hcard)
    refine ⟨h '' D, GM20.image_isClosedDisc h h₁, ?_, ?_⟩
    · rw [GM20.image_discBd, h₂, ← image_comp]
      simp
    · rintro _ ⟨⟨y, hy, rfl⟩, ⟨v, hv, he⟩⟩
      have hyv : y = v := h.injective he.symm
      subst hyv
      obtain ⟨z, hz, hzy⟩ := h₃ ⟨hy, hv⟩
      have : h y = z := by rw [← hzy]; simp
      rw [this]
      exact hz
end Push
theorem list_two (Γ : Painting S) {e : Set S} (he : e ∈ Γ.E) (h2 : (tilde e).ncard = 2) :
    ∃ x y, Γ.γ e = [x, y] ∧ x ≠ y := by
  classical
  have h1 : ((Γ.γ e).toFinset : Set S) = tilde e := by
    rw [← Γ.γ_set e he]
    ext x
    simp
  have hl : (Γ.γ e).length = 2 := by
    rw [← List.toFinset_card_of_nodup (Γ.γ_nodup e he), ← Set.ncard_coe_finset, h1, h2]
  obtain ⟨x, y, hxy⟩ := List.length_eq_two.mp hl
  refine ⟨x, y, hxy, ?_⟩
  have := Γ.γ_nodup e he
  rw [hxy] at this
  simpa using this
theorem theorem21Topology : Theorem21TopologyStatement := by
  classical
  intro S _ hS _
  haveI : T2Space S := hS.2.1
  have hpar : ∀ C : cuffs S, Nonempty (Circle ≃ₜ C.1) := fun C ↦ (cuff_statement S hS).2.2 C.1 C.2
  let par : ∀ C : cuffs S, Circle ≃ₜ C.1 := fun C ↦ (hpar C).some
  let Φ := stdFrame par hS
  refine ⟨Φ, fun Γ hΓ ↦ ?_⟩
  obtain ⟨h, hm, hedge⟩ := exists_move par hS Γ
  let Γ₁ := Γ.push h
  obtain ⟨Δ, L, R, hl⟩ := exists_isLensed Γ₁
  have hΔ := hl.isCore
  let g : Set S → List S := fun e ↦
    if Painting.IsBorder e ∧ ¬ ∀ s ∈ Φ.sides, e ⊆ s → DirAgrees s (Φ.γ s) e (Γ₁.γ e)
    then (Γ₁.γ e).reverse else Γ₁.γ e
  have hg : ∀ e ∈ Γ₁.E, (tilde e).ncard = 2 → g e = Γ₁.γ e ∨ g e = (Γ₁.γ e).reverse := by
    intro e _ _
    by_cases hc : Painting.IsBorder e ∧ ¬ ∀ s ∈ Φ.sides, e ⊆ s → DirAgrees s (Φ.γ s) e (Γ₁.γ e)
    · exact Or.inr (if_pos hc)
    · exact Or.inl (if_neg hc)
  let Γ' := thinP hΔ g hg
  have hE' : Γ'.E = pieces Γ₁ Δ := pieces_eq hΔ
  have hint₁ := push_internally h Γ hΓ
  have hbcase : ∀ e' ∈ Γ'.E, Painting.IsBorder e' → e' ∈ Γ₁.E ∧ (tilde e').ncard = 2 := by
    intro e' he' hb
    rw [hE'] at he'
    obtain ⟨x, hxe, hxb⟩ := id hb
    rcases he' with he' | ⟨c, hc, rfl⟩
    · rcases Γ₁.sk_cases he' with h' | ⟨c, hc, h3, hsub, -⟩
      · exact h'
      · have := size_two_of_border Γ₁ hc ⟨x, hsub hxe, hxb⟩
        omega
    · have := size_two_of_border Γ₁ hc.1 ⟨x, hΔ.core_subset hc.1 hc.2 hxe, hxb⟩
      have := hc.2
      omega
  have hthree : ∀ e ∈ Γ.E, (tilde e).ncard = 3 → h '' e ∈ Γ₁.E ∧ (tilde (h '' e)).ncard = 3 := by
    intro e he h3
    exact ⟨push_mem h Γ he, by rw [ncard_tilde_image, h3]⟩
  have htwo : ∀ e ∈ Γ.E, (tilde e).ncard = 2 → h '' e ∈ Γ₁.E ∧ (tilde (h '' e)).ncard = 2 := by
    intro e he h2
    exact ⟨push_mem h Γ he, by rw [ncard_tilde_image, h2]⟩
  refine ⟨h, Γ', fun e ↦ core Δ (h '' e), ?_⟩
  refine
    { null := hasNullSignature_of_moves hm
      null_symm := hasNullSignature_of_moves fun C ↦ (hm C).symm
      V_eq := rfl
      fits := ?_
      three := ?_
      three_inj := ?_
      three_surj := ?_
      two := ?_
      internal_γ := ?_
      border_γ := ?_
      rest := ?_
      short := ?_ }
  · refine
      { V_subset := ?_
        short_sides := ?_
        border_dir := ?_
        internally_three_connected := thin_internally hS hint₁ hl g hg
        size_three_region := thin_region hS hl g hg }
    · refine iUnion_subset fun C x hx ↦ ?_
      obtain ⟨e, he, -, -, heq⟩ := hedge C
      have hxt : x ∈ tilde (upSide par C) := by
        rw [tilde_up]
        exact hx
      rw [← heq, tilde_image_homeo] at hxt
      exact image_mono (Γ.tilde_subset_V he) hxt
    · intro t ht
      obtain ⟨C, rfl⟩ := stdFrame_short par hS ht
      obtain ⟨e, he, -, h2, heq⟩ := hedge C
      change _ ∈ Γ'.E
      rw [hE', ← heq]
      exact Or.inl (Γ₁.two_mem_sk (htwo e he h2).1 (htwo e he h2).2)
    · intro e' he' hb s hs hes
      obtain ⟨h₁, h₂⟩ := hbcase e' he' hb
      change DirAgrees s (Φ.γ s) e' (thinγ Γ₁ Δ g e')
      rw [thinγ_two hΔ g h₁ h₂]
      by_cases hall : ∀ s ∈ Φ.sides, e' ⊆ s → DirAgrees s (Φ.γ s) e' (Γ₁.γ e')
      · have hgq : g e' = Γ₁.γ e' := if_neg fun hc ↦ hc.2 hall
        rw [hgq]
        exact hall s hs hes
      · have hgq : g e' = (Γ₁.γ e').reverse := if_pos ⟨hb, hall⟩
        rw [hgq]
        push Not at hall
        obtain ⟨s', hs', hes', hn⟩ := hall
        obtain ⟨z, hz⟩ := h₁.1
        have hss : s' = s := arcComp_eq_of_mem hs' hs (hes' hz) (hes hz)
        subst hss
        obtain ⟨x, y, hγ, hxy⟩ := list_two Γ₁ h₁ h₂
        have hset := Γ₁.γ_set e' h₁
        rw [hγ] at hset
        have hxt : x ∈ tilde e' := hset ▸ (by simp)
        have hyt : y ∈ tilde e' := hset ▸ (by simp)
        have hcl : closure e' ⊆ closure s' := closure_mono hes
        rw [hγ] at hn ⊢
        rcases dirAgrees_or par hS hs hxy hes (hcl hxt.1) (hcl hyt.1) with h' | h'
        · exact absurd h' hn
        · simpa using h'
  · intro e he h3
    obtain ⟨h₁, h₂⟩ := hthree e he h3
    refine ⟨?_, ?_, ?_⟩
    · change _ ∈ Γ'.E
      rw [hE']
      exact Or.inr ⟨_, ⟨h₁, h₂⟩, rfl⟩
    · rw [hΔ.tilde_core h₁ h₂, tilde_image_homeo]
    · change thinγ Γ₁ Δ g _ = _
      rw [thinγ_core hΔ g h₁ h₂, push_γ]
  · intro e he e' he' heq
    have := core_injOn hΔ ⟨(hthree e he.1 he.2).1, (hthree e he.1 he.2).2⟩
      ⟨(hthree e' he'.1 he'.2).1, (hthree e' he'.1 he'.2).2⟩ heq
    exact h.injective.image_injective this
  · intro e' he' h3
    rw [hE'] at he'
    rcases he' with he' | ⟨c, hc, rfl⟩
    · have := (Γ₁.sk_size he').1
      omega
    · obtain ⟨e, he, rfl⟩ := (push_E h Γ) ▸ hc.1
      have h3' := hc.2
      simp only [] at h3'
      rw [ncard_tilde_image] at h3'
      exact ⟨e, he, h3', rfl⟩
  · intro e he h2
    change _ ∈ Γ'.E
    rw [hE']
    exact Or.inl (Γ₁.two_mem_sk (htwo e he h2).1 (htwo e he h2).2)
  · intro e he h2 hi
    change thinγ Γ₁ Δ g _ = _
    rw [thinγ_two hΔ g (htwo e he h2).1 (htwo e he h2).2]
    have hnb : ¬ Painting.IsBorder (h '' e) := fun hb ↦
      (isInternal_iff_not_border.mp hi) ((isBorder_image h).mp hb)
    change (if _ then _ else _) = _
    rw [if_neg (fun hc ↦ hnb hc.1), push_γ]
  · intro e he hb
    have h2 := size_two_of_border Γ he hb
    change thinγ Γ₁ Δ g _ = _ ∨ thinγ Γ₁ Δ g _ = _
    rw [thinγ_two hΔ g (htwo e he h2).1 (htwo e he h2).2, ← push_γ h Γ e]
    exact hg _ (htwo e he h2).1 (htwo e he h2).2
  · intro e' he' h2
    rw [hE'] at he'
    rcases he' with he' | ⟨c, hc, rfl⟩
    · rcases Γ₁.sk_cases he' with ⟨h₁, -⟩ | ⟨c, hc, h3, hsub, -⟩
      · obtain ⟨e, he, rfl⟩ := (push_E h Γ) ▸ h₁
        refine Or.inl ⟨e, he, ?_, rfl⟩
        rw [← ncard_tilde_image h]
        exact h2
      · obtain ⟨e, he, rfl⟩ := (push_E h Γ) ▸ hc
        have h3' : (tilde e).ncard = 3 := by
          rw [← ncard_tilde_image h]
          exact h3
        right
        refine ⟨?_, e, he, h3', ?_⟩
        · exact (internal_of_three Γ₁ hc h3).mono_left hsub
        · obtain ⟨u, v, -, -, hV, -⟩ := Γ₁.sk_line he'
          rw [← tilde_image_homeo, ← Γ₁.closure_inter_V hc]
          exact fun x hx ↦ ⟨closure_mono hsub hx.1, hV hx⟩
    · have := hc.2
      rw [hΔ.tilde_core hc.1 hc.2] at h2
      omega
  · intro t ht
    obtain ⟨C, rfl⟩ := stdFrame_short par hS ht
    obtain ⟨e, he, -, -, heq⟩ := hedge C
    exact ⟨e, he, heq⟩
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface

variable {S : Type} [TopologicalSpace S] [T2Space S]
section Image
variable {α₀ : Type} {χ : ColourScheme S α₀}
structure IsColouredImage (α : S ≃ₜ S) (P P' : ColouredPainting χ) : Prop where
  U : P'.Γ.U = α '' P.Γ.U
  V : P'.Γ.V = α '' P.Γ.V
  γ : ∀ e ∈ P.Γ.E, P'.Γ.γ (α '' e) = (P.Γ.γ e).map α
  φ : ∀ e ∈ P.Γ.E, P'.φ (α '' e) = P.φ e
end Image
section Transfer
variable {α₀ : Type} {χ : ColourScheme S α₀} {P₁ P₂ P₁' P₂' : ColouredPainting χ}
  {α₁ α₂ : S ≃ₜ S}
theorem IsColouredImage.E_eq {α : S ≃ₜ S} {P P' : ColouredPainting χ} (I : IsColouredImage α P P') :
    P'.Γ.E = (fun c ↦ α '' c) '' P.Γ.E := by
  change arcComponentsIn (P'.Γ.U \ P'.Γ.V) = _
  rw [I.U, I.V, ← image_sdiff α.injective, GM20.image_arcComponentsIn]
  rfl
end Transfer
end GraphMinor.GM19
end
section
namespace GraphMinor.Surface
open Set Topology Metric

variable {S S' : Type} [TopologicalSpace S] [TopologicalSpace S'] [T2Space S'] {ψ : S' → S}
def LiftPair (ψ : S' → S) (Z : Set S) (u v : S) (X Y : Set S') : Prop :=
  ∃ x0 x1 y0 y1, IsLineWithEnds X x0 x1 ∧ IsLineWithEnds Y y0 y1 ∧ Disjoint X Y ∧ X ∪ Y = ψ ⁻¹' Z ∧ BijOn ψ X Z ∧
    BijOn ψ Y Z ∧ ψ x0 = u ∧ ψ y0 = u ∧ ψ x1 = v ∧ ψ y1 = v
end GraphMinor.Surface
end
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface GraphMinor.GM10 GraphMinor.GM11

variable {S Shat : Type} [TopologicalSpace S] [T2Space S] [TopologicalSpace Shat] [T2Space Shat]
  {α : Type}
structure IsPaintingClass (χ : ColourScheme S α) (𝒮 : Set (ColouredPainting χ)) : Prop where
  similarly_oriented : ¬ IsOrientableSurface S ∨ ∃ ω : SurfaceOrientation S, ∀ P ∈ 𝒮, ∀ e ∈ P.Γ.E,
    (tilde e).ncard = 3 → ∀ a b c : S, P.Γ.γ e = [a, b, c] → ω.pos (closure e) a b c
  image_mem : ∀ P ∈ 𝒮, ∀ (f : S ≃ₜ S) (P' : ColouredPainting χ), IsFramePreservingHomeo χ.Φ f →
    IsColouredImage f P P' → P' ∈ 𝒮
def IsBorderLabels {χ : ColourScheme S α} (P : ColouredPainting χ) (side : Set S) (ω : List α) :
    Prop :=
  ω ≠ [] ∧ (∀ x ∈ ω, x ∈ (χ.ΩS side).E) ∧ ∃ (c : Set S) (f : Fin ω.length → Set S) (u₀ u₁ : S),
    c ∈ cuffs S ∧ side ⊆ c ∧ TangleDatum.BordersInOrder χ P.Γ side c f u₀ u₁ ∧
    (∀ e ∈ P.Γ.E, e ⊆ side → ∃ i, f i = e) ∧ ∀ i, ω[i.val] = P.φ (f i)
def Theorem52Statement : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S], IsSurface S → ConnectedSpace S → ∀ (Φ : Frame S) (n : ℕ),
    ∃ 𝓕 : Set (Drawing S), 𝓕.Finite ∧ ∀ K : Drawing S, IsFeature Φ K → K.V.ncard + K.E.ncard ≤ n →
      ∃ K₀ ∈ 𝓕, FeatureEquiv Φ K₀ K
def Theorem54Statement : Prop :=
  ∀ (S Shat : Type) [TopologicalSpace S] [T2Space S] [TopologicalSpace Shat] [T2Space Shat]
    (β : Type) [Infinite β] (cap : IsCappedSurface S Shat) (χ : ColourScheme S β),
    ConditionS3 χ cap → ∀ P : ℕ → ColouredPainting χ, IsBadSequence χ P → IsSimilarlyOriented χ P →
    ∀ (rad : ∀ i, RadialDrawing cap (P i).Γ) (n : ℕ), ∃ h, ∀ i ≥ h, (n : ℕ∞) < Painting.dist (rad i)
def Theorem103Statement : Prop :=
  ∀ (S Shat : Type) [TopologicalSpace S] [T2Space S] [TopologicalSpace Shat] [T2Space Shat]
    (β : Type) [Infinite β] (cap : IsCappedSurface S Shat)
    (χ : ColourScheme S β) (hd : χ.IsDisjoint)
    (𝒮 : Set (ColouredPainting χ)), IsPaintingClass χ 𝒮 → ConditionS1 Shat → ∀ n : ℕ, 1 ≤ n →
    ∃ 𝒞 : Set (Place χ), IsWellBehavedPlaces 𝒞 ∧ ∀ D : TangleDatum cap χ, D.P ∈ 𝒮 →
      (n : ℕ∞) ≤ Painting.rep D.rad → n ≤ D.ord → D.rep < n →
      ((n + 2 : ℕ) : ℕ∞) ≤ 2 * Painting.dist D.rad →
      ∃ L : RootedLocation D.P.Γ, L.Isolates D.tb n D.ord D.𝒯 ∧ (⟨hd, D.P, L⟩ : Place χ) ∈ 𝒞
def Theorem104Statement : Prop :=
  ∀ (S Shat : Type) [TopologicalSpace S] [T2Space S] [TopologicalSpace Shat] [T2Space Shat]
    (β : Type) [Infinite β] (cap : IsCappedSurface S Shat)
    (χ : ColourScheme S β) (hd : χ.IsDisjoint)
    (𝒮 : Set (ColouredPainting χ)), IsPaintingClass χ 𝒮 → ConditionS3 χ cap → ∀ n : ℕ, 1 ≤ n →
    ∃ 𝒞 : Set (Place χ), IsWellBehavedPlaces 𝒞 ∧ ∀ D : TangleDatum cap χ, D.P ∈ 𝒮 →
      D.IsFlawedInDistance n →
      ∃ L : RootedLocation D.P.Γ, L.Isolates D.tb (n + 1) D.ord D.𝒯 ∧ (⟨hd, D.P, L⟩ : Place χ) ∈ 𝒞
def Theorem105Statement : Prop :=
  ∀ (S Shat : Type) [TopologicalSpace S] [T2Space S] [TopologicalSpace Shat] [T2Space Shat]
    (β : Type) [Infinite β] (cap : IsCappedSurface S Shat)
    (χ : ColourScheme S β) (hd : χ.IsDisjoint)
    (𝒮 : Set (ColouredPainting χ)), IsPaintingClass χ 𝒮 → ConditionS3 χ cap → ConditionS4 χ → ∀ n : ℕ,
    ∃ 𝒞 : Set (Place χ), IsWellBehavedPlaces 𝒞 ∧ ∀ D : TangleDatum cap χ, D.P ∈ 𝒮 →
      D.IsFlawedInFreedom n →
      ∃ L : RootedLocation D.P.Γ, L.Isolates D.tb (n + 1) D.ord D.𝒯 ∧ (⟨hd, D.P, L⟩ : Place χ) ∈ 𝒞
def Theorem111Statement : Prop :=
  ∀ (S Shat : Type) [TopologicalSpace S] [T2Space S] [TopologicalSpace Shat] [T2Space Shat]
    (β : Type) [Infinite β] (cap : IsCappedSurface S Shat)
    (χ : ColourScheme S β) (hd : χ.IsDisjoint)
    (𝒮 : Set (ColouredPainting χ)), IsPaintingClass χ 𝒮 → ConditionS4 χ →
    ∀ side ∈ χ.Φ.longSides, ∀ ω : List β, ω ≠ [] → (∀ x ∈ ω, x ∈ (χ.ΩS side).E) → ∀ n : ℕ, 4 ≤ n →
    ∃ 𝒞 : Set (Place χ), IsWellBehavedPlaces 𝒞 ∧ ∀ D : TangleDatum cap χ, D.P ∈ 𝒮 →
      D.IsFlawedOnSide side n ω →
      ∃ L : RootedLocation D.P.Γ, L.Isolates D.tb ((ω.length + 1) * n) D.ord D.𝒯 ∧
        (⟨hd, D.P, L⟩ : Place χ) ∈ 𝒞
def Theorem141Statement : Prop :=
  ∀ (S Shat : Type) [TopologicalSpace S] [T2Space S] [TopologicalSpace Shat] [T2Space Shat]
    (β : Type) [Infinite β] (cap : IsCappedSurface S Shat)
    (χ : ColourScheme S β) (hd : χ.IsDisjoint)
    (𝒮 : Set (ColouredPainting χ)), IsPaintingClass χ 𝒮 → ConditionS2 χ cap →
    ∀ (k : ℕ) (ω₀ : β), (k = 2 ∧ ω₀ ∈ χ.Ω2.E) ∨ (k = 3 ∧ ω₀ ∈ χ.Ω3.E) → ∀ m n : ℕ, 1 ≤ m → 4 ≤ n →
    ∃ 𝒞 : Set (Place χ), IsWellBehavedPlaces 𝒞 ∧ ∀ D : TangleDatum cap χ, D.P ∈ 𝒮 →
      D.IsFlawedInternally m n k ω₀ →
      ∃ L : RootedLocation D.P.Γ, L.Isolates D.tb (4 * n * 5 ^ (2 * m) + 3) D.ord D.𝒯 ∧
        (⟨hd, D.P, L⟩ : Place χ) ∈ 𝒞
def Theorem152Statement : Prop :=
  ∀ (S Shat : Type) [TopologicalSpace S] [T2Space S] [TopologicalSpace Shat] [T2Space Shat]
    (β : Type) (cap : IsCappedSurface S Shat) (χ : ColourScheme S β) (P₀ : ColouredPainting χ),
    ∃ n : ℕ, 8 ≤ n ∧ Even n ∧ ∃ ω : Set S → List β,
    (∀ side ∈ χ.Φ.longSides, IsBorderLabels P₀ side (ω side)) ∧ ∀ D : TangleDatum cap χ,
      (¬ IsOrientableSurface S ∨ ∃ o : SurfaceOrientation S, ∀ P ∈ ({P₀, D.P} : Set _), ∀ e ∈ P.Γ.E,
        (tilde e).ncard = 3 → ∀ a b c : S, P.Γ.γ e = [a, b, c] → o.pos (closure e) a b c) →
      (¬ ∃ σv σe, IsColouredInflation χ P₀ D.P σv σe) → 3 * n < 2 * D.rep →
      (∃ r₁ ∈ D.rad.poles, ∃ r₂ ∈ D.rad.poles, r₁ ≠ r₂ ∧ D.vDist r₁ r₂ ≤ n) ∨
      (∃ F : Drawing Shat, F.IsCircuitOf D.rad.G ∧ F.E.ncard ≤ 2 * n ∧
        ((∃ side ∈ χ.Φ.longSides, cap.emb '' side ⊆ D.ins F) ∨
          F.E.ncard < 2 * ((cap.emb '' χ.Φ.V) ∩ D.ins F).ncard)) ∨
      (∃ side ∈ χ.Φ.longSides, D.NoSideMatch side (n / 2) (ω side)) ∨
      (∃ f ∈ P₀.Γ.E, Painting.IsInternal f ∧ D.NoInternalMatch P₀.Γ.E.ncard n (tilde f).ncard (P₀.φ f))
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface GraphMinor.GM10 GraphMinor.GM11

variable {S Shat : Type} [TopologicalSpace S] [T2Space S] [TopologicalSpace Shat] [T2Space Shat]
  {α : Type} {χ : ColourScheme S α}
theorem IsFramePreservingHomeo.refl' (Φ : Frame S) : IsFramePreservingHomeo Φ (Homeomorph.refl S) where
  fix_V _ _ := rfl
  preserve_sides s _ := by simp
  preserves_orientation ω Δ _ a b c _ _ _ _ _ _ := by simp
theorem IsFramePreservingHomeo.comp {Φ : Frame S} {f g : S ≃ₜ S}
    (hf : IsFramePreservingHomeo Φ f) (hg : IsFramePreservingHomeo Φ g) :
    IsFramePreservingHomeo Φ (f.trans g) where
  fix_V v hv := by simp [hf.fix_V v hv, hg.fix_V v hv]
  preserve_sides s hs := by
    rw [show ⇑(f.trans g) = g ∘ f from rfl, image_comp, hf.preserve_sides s hs, hg.preserve_sides s hs]
  preserves_orientation ω Δ hΔ a b c ha hb hc hab hbc hac := by
    have h₁ := hf.preserves_orientation ω Δ hΔ a b c ha hb hc hab hbc hac
    have hΔ' : IsClosedDisc (f '' Δ) := GM20.image_isClosedDisc f hΔ
    have hbd := GM20.image_discBd f Δ
    have h₂ := hg.preserves_orientation ω (f '' Δ) hΔ' (f a) (f b) (f c)
      (hbd ▸ mem_image_of_mem _ ha) (hbd ▸ mem_image_of_mem _ hb) (hbd ▸ mem_image_of_mem _ hc)
      (fun h ↦ hab (f.injective h)) (fun h ↦ hbc (f.injective h)) (fun h ↦ hac (f.injective h))
    change ω.pos ((g ∘ f) '' Δ) (g (f a)) (g (f b)) (g (f c)) ↔ _
    rw [image_comp]
    exact h₂.trans h₁
theorem IsColouredImage.refl' (P : ColouredPainting χ) :
    IsColouredImage (Homeomorph.refl S) P P where
  U := by simp
  V := by simp
  γ e _ := by simp
  φ e _ := by simp
theorem IsColouredImage.comp {f g : S ≃ₜ S} {P P' P'' : ColouredPainting χ}
    (I : IsColouredImage f P P') (J : IsColouredImage g P' P'') :
    IsColouredImage (f.trans g) P P'' where
  U := by rw [J.U, I.U]; exact (image_comp g f _).symm
  V := by rw [J.V, I.V]; exact (image_comp g f _).symm
  γ e he := by
    have hm : f '' e ∈ P'.Γ.E := I.E_eq ▸ mem_image_of_mem _ he
    change P''.Γ.γ ((g ∘ f) '' e) = List.map (g ∘ f) (P.Γ.γ e)
    rw [image_comp, J.γ _ hm, I.γ e he, List.map_map]
  φ e he := by
    have hm : f '' e ∈ P'.Γ.E := I.E_eq ▸ mem_image_of_mem _ he
    change P''.φ ((g ∘ f) '' e) = P.φ e
    rw [image_comp, J.φ _ hm, I.φ e he]
theorem IsColouredImage.oriented {f : S ≃ₜ S} {P P' : ColouredPainting χ}
    (I : IsColouredImage f P P') (hf : IsFramePreservingHomeo χ.Φ f) {ω : SurfaceOrientation S}
    (hω : ∀ e ∈ P.Γ.E, (tilde e).ncard = 3 → ∀ a b c : S, P.Γ.γ e = [a, b, c] →
      ω.pos (closure e) a b c) {e' : Set S} (he' : e' ∈ P'.Γ.E) (h3 : (tilde e').ncard = 3)
    {a b c : S} (hγ : P'.Γ.γ e' = [a, b, c]) : ω.pos (closure e') a b c := by
  rw [I.E_eq] at he'
  obtain ⟨d, hd, rfl⟩ := he'
  have h3' : (tilde d).ncard = 3 := by rwa [ncard_tilde_image] at h3
  rw [I.γ d hd] at hγ
  obtain ⟨a₀, b₀, c₀, h₀, rfl, rfl, rfl⟩ : ∃ a₀ b₀ c₀, P.Γ.γ d = [a₀, b₀, c₀] ∧ f a₀ = a ∧ f b₀ = b ∧
      f c₀ = c := by
    generalize P.Γ.γ d = l at hγ
    match l, hγ with
    | [a₀, b₀, c₀], h =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
      exact ⟨a₀, b₀, c₀, rfl, h.1, h.2.1, h.2.2⟩
  have hdisc : IsClosedDisc (closure d) ∧ tilde d ⊆ discBd (closure d) := by
    rcases P.Γ.edge_shape d hd with h | h
    · omega
    · exact ⟨h.2.2.1, h.2.2.2⟩
  have hset := P.Γ.γ_set d hd
  have hnd := P.Γ.γ_nodup d hd
  rw [h₀] at hset hnd
  have hmem : ∀ x, x ∈ [a₀, b₀, c₀] → x ∈ discBd (closure d) := fun x hx ↦
    hdisc.2 (hset ▸ hx)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true, not_false_eq_true] at hnd
  change ω.pos (closure (f '' d)) _ _ _
  rw [← f.image_closure]
  exact (hf.preserves_orientation ω _ hdisc.1 a₀ b₀ c₀ (hmem _ (by simp)) (hmem _ (by simp))
    (hmem _ (by simp)) hnd.1.1 hnd.2 hnd.1.2).mpr (hω d hd h3' a₀ b₀ c₀ h₀)
def imageClass (P : ℕ → ColouredPainting χ) : Set (ColouredPainting χ) :=
  {P' | ∃ i, ∃ f : S ≃ₜ S, IsFramePreservingHomeo χ.Φ f ∧ IsColouredImage f (P i) P'}
theorem mem_imageClass (P : ℕ → ColouredPainting χ) (i : ℕ) : P i ∈ imageClass P :=
  ⟨i, _, IsFramePreservingHomeo.refl' _, IsColouredImage.refl' _⟩
theorem isPaintingClass_imageClass {P : ℕ → ColouredPainting χ} (h : IsSimilarlyOriented χ P) :
    IsPaintingClass χ (imageClass P) := by
  refine ⟨?_, ?_⟩
  · rcases h with h | ⟨ω, hω⟩
    · exact Or.inl h
    · refine Or.inr ⟨ω, ?_⟩
      rintro P' ⟨i, f, hf, I⟩ e he h3 a b c hγ
      exact I.oriented hf (hω i) he h3 hγ
  · rintro P' ⟨i, f, hf, I⟩ g P'' hg J
    exact ⟨i, f.trans g, hf.comp hg, I.comp J⟩
theorem IsWellBehavedPlaces.iUnion {ι : Type} [Finite ι] {C : ι → Set (Place χ)}
    (hC : ∀ i, IsWellBehavedPlaces (C i)) : IsWellBehavedPlaces (⋃ i, C i) := by
  intro β Ω hΩ seq hseq ξ hξ
  classical
  choose c hc using fun n ↦ mem_iUnion.mp (hseq n)
  obtain ⟨j, hj⟩ := Finite.exists_infinite_fiber c
  have hfreq : ∀ N, ∃ n > N, c n = j := by
    intro N
    have hinf : (c ⁻¹' {j}).Infinite := infinite_coe_iff.mp hj
    obtain ⟨n, hn, hN⟩ := hinf.exists_gt N
    exact ⟨n, hN, hn⟩
  obtain ⟨g, hg, hgj⟩ := Nat.exists_strictMono_subsequence hfreq
  obtain ⟨a, b, hab, τ, hτ, hle⟩ := hC j Ω hΩ (fun n ↦ seq (g n))
    (fun n ↦ hgj n ▸ hc (g n)) (fun n ↦ ξ (g n)) (fun n ↦ hξ (g n))
  exact ⟨g a, g b, hg hab, τ, hτ, hle⟩
theorem IsWellBehavedPlaces.union {C D : Set (Place χ)} (hC : IsWellBehavedPlaces C)
    (hD : IsWellBehavedPlaces D) : IsWellBehavedPlaces (C ∪ D) := by
  rw [union_eq_iUnion]
  exact IsWellBehavedPlaces.iUnion fun b ↦ by
    cases b
    · exact hD
    · exact hC
theorem RootedLocation.Isolates.mono {Γ : Painting S} {cap : IsCappedSurface S Shat}
    {rad : RadialDrawing cap Γ} {tb : TieBreaker rad} {L : RootedLocation Γ} {θ₁ θ₂ ord : ℕ}
    {𝒯 : Set (Hypergraph S (Set S) × Hypergraph S (Set S))} (h : L.Isolates tb θ₁ ord 𝒯)
    (h₁ : θ₁ ≤ θ₂) (h₂ : θ₂ ≤ ord) : L.Isolates tb θ₂ ord 𝒯 where
  seps_subset := h.seps_subset
  ord_lt := lt_of_lt_of_le h.ord_lt h₁
  le_ord := h₂
  distinction_le A hA ord' 𝒯' h𝒯' hθ := h.distinction_le A hA ord' 𝒯' h𝒯' (h₁.trans hθ)
theorem two_mul_le_of_lt {N x : ℕ} {d : ℕ∞} (h : (N : ℕ∞) < d) (hx : x ≤ 2 * N + 2) :
    (x : ℕ∞) ≤ 2 * d := by
  induction d using ENat.recTopCoe with
  | top =>
    rw [ENat.mul_top (by simp)]
    exact le_top
  | coe n =>
    have h₁ : N < n := by exact_mod_cast h
    have h₂ : x ≤ 2 * n := by omega
    exact_mod_cast h₂
theorem two_mul_lt_of_lt {N x : ℕ} {d : ℕ∞} (h : (N : ℕ∞) < d) (hx : x < 2 * N + 2) :
    (x : ℕ∞) < 2 * d := by
  induction d using ENat.recTopCoe with
  | top =>
    rw [ENat.mul_top (by simp)]
    exact ENat.coe_lt_top _
  | coe n =>
    have h₁ : N < n := by exact_mod_cast h
    have h₂ : x < 2 * n := by omega
    exact_mod_cast h₂
end GraphMinor.GM19
end
section
namespace GraphMinor.Surface
open Set Topology

theorem isSurface_of_homeo {A : Type} {B : Type} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) (h : IsSurface A) : IsSurface B := by
  have : CompactSpace A := h.1
  have : T2Space A := h.2.1
  refine ⟨e.surjective.compactSpace e.continuous, e.symm.isEmbedding.t2Space, fun x => ?_⟩
  simpa using isManifoldPoint_of_isOpenEmbedding e.isOpenEmbedding (h.2.2 (e.symm x))
end GraphMinor.Surface
end
section
namespace GraphMinor.GM19
open Set Function Topology GraphMinor.Surface

section BasicHomeo
variable {S : Type} {S' : Type} [TopologicalSpace S] [TopologicalSpace S'] (ψ : S ≃ₜ S')
theorem symm_image_image_u (A : Set S) : ψ.symm '' (ψ '' A) = A := by
  rw [← image_comp]
  simp
theorem image_symm_image_u (A : Set S') : ψ '' (ψ.symm '' A) = A := by
  rw [← image_comp]
  simp
theorem image_tilde_u (c : Set S) : tilde (ψ '' c) = ψ '' tilde c := by
  unfold tilde
  rw [← ψ.image_closure, image_sdiff ψ.injective]
theorem ncard_tilde_image_u (c : Set S) : (tilde (ψ '' c)).ncard = (tilde c).ncard := by
  rw [image_tilde_u, ncard_image_of_injective _ ψ.injective]
theorem image_arcComponentsIn_u (F : Set S) :
    arcComponentsIn (ψ '' F) = (fun c ↦ ψ '' c) '' arcComponentsIn F :=
  GM07.arcComponentsIn_image_homeo ψ F
theorem image_componentsIn_u (F : Set S) :
    componentsIn (ψ '' F) = (fun c ↦ ψ '' c) '' componentsIn F :=
  componentsIn_image (f' := ψ.symm) ψ.continuous.continuousOn ψ.symm.continuous.continuousOn
    (fun x _ ↦ by simp)
theorem image_isClosedDisc_u {Δ : Set S} (h : IsClosedDisc Δ) : IsClosedDisc (ψ '' Δ) := by
  obtain ⟨φ⟩ := h
  exact ⟨φ.trans (ψ.image Δ)⟩
theorem image_isOArc_u {F : Set S} (h : IsOArc F) : IsOArc (ψ '' F) := by
  obtain ⟨φ⟩ := h
  exact ⟨φ.trans (ψ.image F)⟩
theorem image_isLine_u {F : Set S} (h : IsLine F) : IsLine (ψ '' F) := by
  obtain ⟨φ⟩ := h
  exact ⟨φ.trans (ψ.image F)⟩
theorem image_discBd_u (Δ : Set S) : discBd (ψ '' Δ) = ψ '' discBd Δ := by
  unfold discBd
  rw [← image_bd_homeomorph (ψ.image Δ), ← image_comp, ← image_comp]
  rfl
theorem image_lineEnds_subset_u (F : Set S) : ψ '' lineEnds F ⊆ lineEnds (ψ '' F) := by
  rintro _ ⟨u, ⟨v, φ, h₀, h₁⟩, rfl⟩
  exact ⟨ψ v, φ.trans (ψ.image F), by rw [← h₀]; rfl, by rw [← h₁]; rfl⟩
theorem image_lineEnds_u {S : Type} {S' : Type} [TopologicalSpace S] [TopologicalSpace S']
    (ψ : S ≃ₜ S') (F : Set S) : lineEnds (ψ '' F) = ψ '' lineEnds F := by
  refine Subset.antisymm ?_ (image_lineEnds_subset_u ψ F)
  have h := image_lineEnds_subset_u ψ.symm (ψ '' F)
  rw [symm_image_image_u] at h
  intro x hx
  exact ⟨ψ.symm x, h ⟨x, hx, rfl⟩, by simp⟩
theorem cuffs_eq_image_u : cuffs S' = (fun C ↦ ψ '' C) '' cuffs S := by
  unfold cuffs
  rw [← image_bd ψ]
  exact image_componentsIn_u ψ (bd S)
include ψ in
theorem numCuffs_eq_u : numCuffs S = numCuffs S' := by
  have hinj : Injective fun C : Set S ↦ ψ '' C := image_injective.2 ψ.injective
  unfold numCuffs
  rw [cuffs_eq_image_u ψ, ncard_image_of_injective _ hinj]
theorem isBorder_image_u {e : Set S} : Painting.IsBorder (ψ '' e) ↔ Painting.IsBorder e := by
  have hset : ψ '' e ∩ bd S' = ψ '' (e ∩ bd S) := by
    conv_lhs => rw [← image_bd ψ]
    exact (image_inter ψ.injective).symm
  simp only [Painting.IsBorder, hset, image_nonempty]
theorem isInternal_image_u {e : Set S} : Painting.IsInternal (ψ '' e) ↔ Painting.IsInternal e := by
  rw [isInternal_iff_not_border, isInternal_iff_not_border, isBorder_image_u]
end BasicHomeo
section PaintingAndFrame
variable {S : Type} {S' : Type} [TopologicalSpace S] [TopologicalSpace S'] (ψ : S ≃ₜ S')
noncomputable def Painting.mapHomeo (Γ : Painting S) : Painting S' where
  U := ψ '' Γ.U
  V := ψ '' Γ.V
  γ e := (Γ.γ (ψ.symm '' e)).map ψ
  isClosed_U := ψ.isClosed_image.mpr Γ.isClosed_U
  V_subset := image_mono Γ.V_subset
  finite_V := Γ.finite_V.image _
  bd_subset := by
    rw [← image_bd ψ]
    exact image_mono Γ.bd_subset
  finite_edges := by
    rw [← image_sdiff ψ.injective, image_arcComponentsIn_u]
    exact Γ.finite_edges.image _
  edge_shape := by
    rw [← image_sdiff ψ.injective, image_arcComponentsIn_u]
    rintro _ ⟨c, hc, rfl⟩
    simp only
    rw [image_tilde_u, ncard_image_of_injective _ ψ.injective, ← ψ.image_closure]
    rcases Γ.edge_shape c hc with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩
    · refine Or.inl ⟨h₁, h₂.image _, image_isLine_u ψ h₃, ?_⟩
      rw [image_lineEnds_u, h₄]
    · refine Or.inr ⟨h₁, h₂.image _, image_isClosedDisc_u ψ h₃, ?_⟩
      rw [image_discBd_u]
      exact image_mono h₄
  γ_nodup := by
    rw [← image_sdiff ψ.injective, image_arcComponentsIn_u]
    rintro _ ⟨c, hc, rfl⟩
    simp only
    rw [symm_image_image_u ψ]
    exact (Γ.γ_nodup c hc).map ψ.injective
  γ_set := by
    rw [← image_sdiff ψ.injective, image_arcComponentsIn_u]
    rintro _ ⟨c, hc, rfl⟩
    simp only
    rw [symm_image_image_u ψ, image_tilde_u, ← Γ.γ_set c hc]
    ext x
    simp
  border_edge := by
    rw [← image_sdiff ψ.injective, image_arcComponentsIn_u]
    rintro _ ⟨c, hc, rfl⟩ hb
    simp only at hb ⊢
    have hb' : Painting.IsBorder c := (isBorder_image_u ψ).mp hb
    obtain ⟨h₁, h₂⟩ := Γ.border_edge c hc hb'
    refine ⟨by rw [image_tilde_u, ncard_image_of_injective _ ψ.injective, h₁], ?_⟩
    rw [← image_bd ψ]
    exact image_mono h₂
theorem Painting.mapHomeo_E (Γ : Painting S) : (Γ.mapHomeo ψ).E = (fun c ↦ ψ '' c) '' Γ.E := by
  change arcComponentsIn (ψ '' Γ.U \ ψ '' Γ.V) = (fun c ↦ ψ '' c) '' arcComponentsIn (Γ.U \ Γ.V)
  rw [← image_sdiff ψ.injective, image_arcComponentsIn_u]
theorem Painting.mapHomeo_mem (Γ : Painting S) {e : Set S} (he : e ∈ Γ.E) :
    ψ '' e ∈ (Γ.mapHomeo ψ).E := by
  rw [Γ.mapHomeo_E ψ]
  exact ⟨e, he, rfl⟩
theorem Painting.mapHomeo_γ (Γ : Painting S) (e : Set S) :
    (Γ.mapHomeo ψ).γ (ψ '' e) = (Γ.γ e).map ψ := by
  change (Γ.γ (ψ.symm '' (ψ '' e))).map ψ = _
  rw [symm_image_image_u ψ]
theorem Painting.mapHomeo_regions (Γ : Painting S) :
    (Γ.mapHomeo ψ).regions = (fun r ↦ ψ '' r) '' Γ.regions := by
  change componentsIn (ψ '' Γ.U)ᶜ = (fun r ↦ ψ '' r) '' componentsIn Γ.Uᶜ
  rw [← image_compl_eq ψ.bijective]
  exact image_componentsIn_u ψ Γ.Uᶜ
theorem Painting.ext {Γ₁ Γ₂ : Painting S} (hU : Γ₁.U = Γ₂.U) (hV : Γ₁.V = Γ₂.V)
    (hγ : Γ₁.γ = Γ₂.γ) : Γ₁ = Γ₂ := by
  cases Γ₁; cases Γ₂; congr
theorem Painting.mapHomeo_symm_mapHomeo (Γ : Painting S) :
    (Γ.mapHomeo ψ).mapHomeo ψ.symm = Γ := by
  apply Painting.ext
  · exact symm_image_image_u ψ _
  · exact symm_image_image_u ψ _
  · funext e
    change List.map ψ.symm (List.map ψ (Γ.γ (ψ.symm '' (ψ '' e)))) = Γ.γ e
    rw [symm_image_image_u ψ, List.map_map,
      show (ψ.symm ∘ ψ : S → S) = id from funext (by simp), List.map_id]
theorem Painting.mapHomeo_internally {Γ : Painting S} (hΓ : Γ.IsInternallyThreeConnected) :
    (Γ.mapHomeo ψ).IsInternallyThreeConnected := by
  refine ⟨?_, ?_⟩
  · obtain ⟨e, he⟩ := hΓ.1
    exact ⟨_, Γ.mapHomeo_mem ψ he⟩
  · intro F hF hFU hfin hcard
    change F ∩ ψ '' Γ.U ⊆ ψ '' Γ.V at hFU
    change (F ∩ ψ '' Γ.V).ncard + _ ≤ 2 at hcard
    have himg : ∀ A : Set S, ψ.symm '' (F ∩ ψ '' A) = (ψ.symm '' F) ∩ A := fun A ↦ by
      rw [image_inter ψ.symm.injective, symm_image_image_u ψ]
    have hbd : ψ.symm '' (F ∩ bd S') = (ψ.symm '' F) ∩ bd S := by
      rw [image_inter ψ.symm.injective, image_bd ψ.symm]
    obtain ⟨D, h₁, h₂, h₃⟩ := hΓ.2 (ψ.symm '' F) (image_isOArc_u ψ.symm hF)
      (by
        rw [← himg]
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨v, hv, rfl⟩ := hFU hy
        simpa using hv)
      (by rw [← hbd]; exact hfin.image _)
      (by
        rw [← himg, ← hbd, ncard_image_of_injective _ ψ.symm.injective,
          ncard_image_of_injective _ ψ.symm.injective]
        exact hcard)
    refine ⟨ψ '' D, image_isClosedDisc_u ψ h₁, ?_, ?_⟩
    · rw [image_discBd_u, h₂, image_symm_image_u]
    · rintro _ ⟨⟨y, hy, rfl⟩, ⟨v, hv, he⟩⟩
      obtain rfl : y = v := ψ.injective he.symm
      obtain ⟨z, hz, hzy⟩ := h₃ ⟨hy, hv⟩
      have : ψ y = z := by rw [← hzy]; simp
      rw [this]
      exact hz
noncomputable def Frame.mapHomeo (Φ : Frame S) : Frame S' where
  V := ψ '' Φ.V
  γ s := (Φ.γ (ψ.symm '' s)).map ψ
  isLong s := Φ.isLong (ψ.symm '' s)
  V_subset := by
    rw [← image_bd ψ]
    exact image_mono Φ.V_subset
  finite_V := Φ.finite_V.image _
  finite_sides := by
    rw [← image_bd ψ, ← image_sdiff ψ.injective, image_arcComponentsIn_u]
    exact Φ.finite_sides.image _
  side_shape := by
    rw [← image_bd ψ, ← image_sdiff ψ.injective, image_arcComponentsIn_u]
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := Φ.side_shape s hs
    rw [image_tilde_u, ncard_image_of_injective _ ψ.injective, ← ψ.image_closure, image_lineEnds_u, h₄]
    exact ⟨h₁, h₂.image _, image_isLine_u ψ h₃, rfl⟩
  γ_nodup := by
    rw [← image_bd ψ, ← image_sdiff ψ.injective, image_arcComponentsIn_u]
    rintro _ ⟨s, hs, rfl⟩
    simp only [symm_image_image_u]
    exact (Φ.γ_nodup s hs).map ψ.injective
  γ_set := by
    rw [← image_bd ψ, ← image_sdiff ψ.injective, image_arcComponentsIn_u]
    rintro _ ⟨s, hs, rfl⟩
    simp only [symm_image_image_u, image_tilde_u, ← Φ.γ_set s hs]
    ext x
    simp
  long_disjoint := by
    rw [← image_bd ψ, ← image_sdiff ψ.injective, image_arcComponentsIn_u]
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ hne hl₁ hl₂
    simp only [symm_image_image_u] at hl₁ hl₂
    rw [image_tilde_u, image_tilde_u]
    exact (disjoint_image_iff ψ.injective).mpr
      (Φ.long_disjoint s₁ hs₁ s₂ hs₂ (fun h ↦ hne (by rw [h])) hl₁ hl₂)
theorem Frame.mapHomeo_sides (Φ : Frame S) :
    (Φ.mapHomeo ψ).sides = (fun s ↦ ψ '' s) '' Φ.sides := by
  change arcComponentsIn (bd S' \ ψ '' Φ.V) = (fun s ↦ ψ '' s) '' arcComponentsIn (bd S \ Φ.V)
  rw [← image_bd ψ, ← image_sdiff ψ.injective, image_arcComponentsIn_u]
theorem Frame.mapHomeo_longSides (Φ : Frame S) :
    (Φ.mapHomeo ψ).longSides = (fun s ↦ ψ '' s) '' Φ.longSides := by
  ext s'
  simp only [Frame.longSides, mem_ofPred_eq, Φ.mapHomeo_sides ψ, mem_image]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, hl⟩
    change Φ.isLong (ψ.symm '' (ψ '' s)) at hl
    rw [symm_image_image_u] at hl
    exact ⟨s, ⟨hs, hl⟩, rfl⟩
  · rintro ⟨s, ⟨hs, hl⟩, rfl⟩
    refine ⟨⟨s, hs, rfl⟩, ?_⟩
    change Φ.isLong (ψ.symm '' (ψ '' s))
    rwa [symm_image_image_u]
theorem Frame.mapHomeo_shortSides (Φ : Frame S) :
    (Φ.mapHomeo ψ).shortSides = (fun s ↦ ψ '' s) '' Φ.shortSides := by
  ext s'
  simp only [Frame.shortSides, mem_ofPred_eq, Φ.mapHomeo_sides ψ, mem_image]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, hl⟩
    change ¬ Φ.isLong (ψ.symm '' (ψ '' s)) at hl
    rw [symm_image_image_u] at hl
    exact ⟨s, ⟨hs, hl⟩, rfl⟩
  · rintro ⟨s, ⟨hs, hl⟩, rfl⟩
    refine ⟨⟨s, hs, rfl⟩, ?_⟩
    change ¬ Φ.isLong (ψ.symm '' (ψ '' s))
    rwa [symm_image_image_u]
theorem Frame.mapHomeo_γ (Φ : Frame S) (s : Set S) :
    (Φ.mapHomeo ψ).γ (ψ '' s) = (Φ.γ s).map ψ := by
  change (Φ.γ (ψ.symm '' (ψ '' s))).map ψ = _
  rw [symm_image_image_u ψ]
theorem Frame.ext {Φ₁ Φ₂ : Frame S} (hV : Φ₁.V = Φ₂.V) (hγ : Φ₁.γ = Φ₂.γ)
    (hl : Φ₁.isLong = Φ₂.isLong) : Φ₁ = Φ₂ := by
  cases Φ₁; cases Φ₂; congr
theorem Frame.mapHomeo_symm_mapHomeo (Φ : Frame S) :
    (Φ.mapHomeo ψ).mapHomeo ψ.symm = Φ := by
  apply Frame.ext
  · exact symm_image_image_u ψ _
  · funext s
    change List.map ψ.symm (List.map ψ (Φ.γ (ψ.symm '' (ψ '' s)))) = Φ.γ s
    rw [symm_image_image_u ψ, List.map_map,
      show (ψ.symm ∘ ψ : S → S) = id from funext (by simp), List.map_id]
  · funext s
    change Φ.isLong (ψ.symm '' (ψ '' s)) = Φ.isLong s
    rw [symm_image_image_u ψ]
theorem dirAgrees_image_u {s : Set S} {γs : List S} {e : Set S} {γe : List S}
    (h : DirAgrees s γs e γe) :
    DirAgrees (ψ '' s) (γs.map ψ) (ψ '' e) (γe.map ψ) := by
  obtain ⟨f, t₁, t₂, hlt, hsub, h₁, h₂, h₃, h₄⟩ := h
  have hcl : closure (ψ '' s) = ψ '' closure s := (ψ.image_closure s).symm
  let f' : Icc (0 : ℝ) 1 ≃ₜ closure (ψ '' s) :=
    f.trans ((ψ.image (closure s)).trans (Homeomorph.setCongr hcl.symm))
  refine ⟨f', t₁, t₂, hlt, image_mono hsub, ?_, ?_, ?_, ?_⟩
  · rw [List.head?_map, h₁]
    rfl
  · rw [List.getLast?_map, h₂]
    rfl
  · rw [List.head?_map, h₃]
    rfl
  · rw [List.getLast?_map, h₄]
    rfl
theorem Painting.Fits.mapHomeo {Γ : Painting S} {Φ : Frame S} (hf : Γ.Fits Φ) :
    (Γ.mapHomeo ψ).Fits (Φ.mapHomeo ψ) := by
  refine
    { V_subset := image_mono hf.V_subset
      short_sides := by
        rw [Φ.mapHomeo_shortSides ψ, Γ.mapHomeo_E ψ]
        exact image_mono hf.short_sides
      border_dir := ?_
      internally_three_connected := Γ.mapHomeo_internally ψ hf.internally_three_connected
      size_three_region := ?_ }
  · rw [Γ.mapHomeo_E ψ, Φ.mapHomeo_sides ψ]
    rintro _ ⟨e, he, rfl⟩ hb _ ⟨s, hs, rfl⟩ hes
    rw [Φ.mapHomeo_γ ψ, Γ.mapHomeo_γ ψ]
    exact dirAgrees_image_u ψ (hf.border_dir e he ((isBorder_image_u ψ).mp hb) s hs
      ((image_subset_image_iff ψ.injective).mp hes))
  · rw [Γ.mapHomeo_E ψ, Γ.mapHomeo_regions ψ]
    rintro _ ⟨e, he, rfl⟩ h3 _ ⟨r, hr, rfl⟩ hcard f' hf'
    rw [ncard_tilde_image_u ψ] at h3
    have hcard₀ : 3 ≤ (closure r ∩ Γ.V).ncard := by
      have : closure (ψ '' r) ∩ (Γ.mapHomeo ψ).V = ψ '' (closure r ∩ Γ.V) := by
        change closure (ψ '' r) ∩ ψ '' Γ.V = _
        rw [← ψ.image_closure, image_inter ψ.injective]
      rw [this, ncard_image_of_injective _ ψ.injective] at hcard
      exact hcard
    have hf₀ : f' ∈ (fun c ↦ ψ '' c) '' componentsIn (e ∩ closure r) := by
      rw [← image_componentsIn_u ψ, image_inter ψ.injective, ψ.image_closure]
      exact hf'
    obtain ⟨f, hf_mem, rfl⟩ := hf₀
    obtain ⟨x, hx⟩ := hf.size_three_region e he h3 r hr hcard₀ f hf_mem
    refine ⟨ψ x, ?_⟩
    rw [← ψ.image_closure, ← image_bd ψ, ← image_inter ψ.injective]
    exact mem_image_of_mem _ hx
end PaintingAndFrame
section Thinning
variable {S : Type} {S₀ : Type} [TopologicalSpace S] [TopologicalSpace S₀] (ψ : S ≃ₜ S₀)
theorem hasNullSignature_conj {h₀ : S₀ ≃ₜ S₀} (hh₀ : HasNullSignature h₀) :
    HasNullSignature (ψ.trans (h₀.trans ψ.symm)) := by
  intro C φ hC
  have hC₀ : ψ '' C ∈ cuffs S₀ := by
    rw [cuffs_eq_image_u ψ]
    exact mem_image_of_mem _ hC
  let φ₀ : Circle ≃ₜ ↥(ψ '' C) := φ.trans (ψ.image C)
  obtain ⟨g, hg₁, hg₂⟩ := hh₀ (ψ '' C) φ₀ hC₀
  refine ⟨g, hg₁, fun x ↦ ?_⟩
  have hx := hg₂ x
  change h₀ (ψ (φ x).1) = ψ (φ (g x)).1 at hx
  change ψ.symm (h₀ (ψ (φ x).1)) = (φ (g x)).1
  rw [hx, ψ.symm_apply_apply]
theorem IsThinning.pull {Φ₀ : Frame S₀} {Γ : Painting S} {h₀ : S₀ ≃ₜ S₀} {Γ₀' : Painting S₀}
    {s₀ : Set S₀ → Set S₀} (T₀ : IsThinning Φ₀ (Γ.mapHomeo ψ) h₀ Γ₀' s₀) :
    IsThinning (Φ₀.mapHomeo ψ.symm) Γ (ψ.trans (h₀.trans ψ.symm)) (Γ₀'.mapHomeo ψ.symm)
      (fun e ↦ ψ.symm '' s₀ (ψ '' e)) := by
  set h : S ≃ₜ S := ψ.trans (h₀.trans ψ.symm)
  have h_img : ∀ A : Set S, h '' A = ψ.symm '' (h₀ '' (ψ '' A)) := fun A ↦ by
    ext x
    simp [h]
  have h_map : ∀ l : List S, l.map h = ((l.map ψ).map h₀).map ψ.symm := fun l ↦ by
    simp [h, List.map_map, Function.comp_def]
  have hsymm_eq : h.symm = ψ.trans (h₀.symm.trans ψ.symm) := by
    ext x
    rfl
  refine
    { null := hasNullSignature_conj ψ T₀.null
      null_symm := hsymm_eq ▸ hasNullSignature_conj ψ T₀.null_symm
      V_eq := by
        change ψ.symm '' Γ₀'.V = h '' Γ.V
        rw [T₀.V_eq, h_img]
        rfl
      fits := T₀.fits.mapHomeo ψ.symm
      three := ?_
      three_inj := ?_
      three_surj := ?_
      two := ?_
      internal_γ := ?_
      border_γ := ?_
      rest := ?_
      short := ?_ }
  · intro e he h3
    obtain ⟨h₁, h₂, h₃⟩ := T₀.three (ψ '' e) (Γ.mapHomeo_mem ψ he)
      (by rw [ncard_tilde_image_u, h3])
    refine ⟨Γ₀'.mapHomeo_mem ψ.symm h₁, ?_, ?_⟩
    · rw [image_tilde_u, h₂, image_tilde_u, ← h_img]
    · rw [Γ₀'.mapHomeo_γ ψ.symm, h₃, Γ.mapHomeo_γ ψ, h_map]
  · intro e₁ he₁ e₂ he₂ heq
    have hs := image_injective.2 ψ.symm.injective heq
    have h₁ : ψ '' e₁ ∈ {e' ∈ (Γ.mapHomeo ψ).E | (tilde e').ncard = 3} :=
      ⟨Γ.mapHomeo_mem ψ he₁.1, by rw [ncard_tilde_image_u, he₁.2]⟩
    have h₂ : ψ '' e₂ ∈ {e' ∈ (Γ.mapHomeo ψ).E | (tilde e').ncard = 3} :=
      ⟨Γ.mapHomeo_mem ψ he₂.1, by rw [ncard_tilde_image_u, he₂.2]⟩
    exact image_injective.2 ψ.injective (T₀.three_inj h₁ h₂ hs)
  · intro e' he' h3
    rw [Γ₀'.mapHomeo_E ψ.symm] at he'
    obtain ⟨c₀, hc₀, rfl⟩ := he'
    rw [ncard_tilde_image_u] at h3
    obtain ⟨e₀, he₀, h3₀, rfl⟩ := T₀.three_surj c₀ hc₀ h3
    rw [Γ.mapHomeo_E ψ] at he₀
    obtain ⟨e, he, rfl⟩ := he₀
    rw [ncard_tilde_image_u] at h3₀
    exact ⟨e, he, h3₀, rfl⟩
  · intro e he h2
    rw [h_img]
    exact Γ₀'.mapHomeo_mem ψ.symm (T₀.two (ψ '' e) (Γ.mapHomeo_mem ψ he)
      (by rw [ncard_tilde_image_u, h2]))
  · intro e he h2 hi
    rw [h_img, Γ₀'.mapHomeo_γ ψ.symm, T₀.internal_γ (ψ '' e) (Γ.mapHomeo_mem ψ he)
      (by rw [ncard_tilde_image_u, h2]) ((isInternal_image_u ψ).mpr hi),
      Γ.mapHomeo_γ ψ, h_map]
  · intro e he hb
    rw [h_img, Γ₀'.mapHomeo_γ ψ.symm]
    rcases T₀.border_γ (ψ '' e) (Γ.mapHomeo_mem ψ he) ((isBorder_image_u ψ).mpr hb) with hγ | hγ
    · left
      rw [hγ, Γ.mapHomeo_γ ψ, h_map]
    · right
      rw [hγ, Γ.mapHomeo_γ ψ, h_map]
      exact List.map_reverse
  · intro e' he' h2
    rw [Γ₀'.mapHomeo_E ψ.symm] at he'
    obtain ⟨c₀, hc₀, rfl⟩ := he'
    rw [ncard_tilde_image_u] at h2
    rcases T₀.rest c₀ hc₀ h2 with ⟨e₀, he₀, h2₀, rfl⟩ | ⟨hi₀, d₀, hd₀, h3₀, hsub₀⟩
    · rw [Γ.mapHomeo_E ψ] at he₀
      obtain ⟨e, he, rfl⟩ := he₀
      rw [ncard_tilde_image_u] at h2₀
      dsimp only
      exact Or.inl ⟨e, he, h2₀, h_img e⟩
    · rw [Γ.mapHomeo_E ψ] at hd₀
      obtain ⟨d, hd, rfl⟩ := hd₀
      rw [ncard_tilde_image_u] at h3₀
      refine Or.inr ⟨(isInternal_image_u ψ.symm).mpr hi₀, d, hd, h3₀, ?_⟩
      rw [image_tilde_u, h_img, ← image_tilde_u ψ]
      exact image_mono hsub₀
  · intro t ht
    rw [Φ₀.mapHomeo_shortSides ψ.symm] at ht
    obtain ⟨t₀, ht₀, rfl⟩ := ht
    obtain ⟨e₀, he₀, rfl⟩ := T₀.short t₀ ht₀
    rw [Γ.mapHomeo_E ψ] at he₀
    obtain ⟨e, he, rfl⟩ := he₀
    dsimp only
    exact ⟨e, he, h_img e⟩
theorem theorem21Topology_of_zero (h0 : Theorem21TopologyStatement) :
    Theorem21TopologyStatement := by
  intro S _ hS hc
  obtain ⟨a, b, c, ⟨ψ⟩⟩ := classification S hS hc
  have hS₀ : IsSurface (SurfaceModel a b c) := isSurface_of_homeo ψ hS
  have hc₀ : ConnectedSpace (SurfaceModel a b c) := ψ.surjective.connectedSpace ψ.continuous
  obtain ⟨Φ₀, hΦ₀⟩ := h0 (SurfaceModel a b c) hS₀ hc₀
  refine ⟨Φ₀.mapHomeo ψ.symm, fun Γ hΓ ↦ ?_⟩
  obtain ⟨h₀, Γ₀', s₀, T₀⟩ := hΦ₀ (Γ.mapHomeo ψ) (Γ.mapHomeo_internally ψ hΓ)
  exact ⟨_, _, _, T₀.pull ψ⟩
theorem theorem21Topology_u : Theorem21TopologyStatement :=
  theorem21Topology_of_zero theorem21Topology
end Thinning
section Inflation
variable {S : Type} {S' : Type} [TopologicalSpace S] [TopologicalSpace S'] (ψ : S ≃ₜ S')
theorem skAdj_mapHomeo (Γ : Painting S) {x y : S} :
    (Γ.mapHomeo ψ).skAdj.Adj (ψ x) (ψ y) ↔ Γ.skAdj.Adj x y := by
  constructor
  · rintro ⟨hne, hx, hy, e', he', hxe, hye⟩
    change ψ x ∈ ψ '' Γ.V at hx
    change ψ y ∈ ψ '' Γ.V at hy
    rw [Γ.mapHomeo_E ψ] at he'
    obtain ⟨e, he, rfl⟩ := he'
    rw [image_tilde_u] at hxe hye
    exact ⟨fun h ↦ hne (congrArg ψ h), (ψ.injective.mem_set_image).mp hx,
      (ψ.injective.mem_set_image).mp hy, e, he,
      (ψ.injective.mem_set_image).mp hxe, (ψ.injective.mem_set_image).mp hye⟩
  · rintro ⟨hne, hx, hy, e, he, hxe, hye⟩
    refine ⟨fun h ↦ hne (ψ.injective h), mem_image_of_mem _ hx, mem_image_of_mem _ hy,
      ψ '' e, Γ.mapHomeo_mem ψ he, ?_, ?_⟩ <;>
    · rw [image_tilde_u]
      exact mem_image_of_mem _ ‹_›
theorem preconnected_induce_mapHomeo (Γ : Painting S) {A : Set S}
    (h : (Γ.skAdj.induce A).Preconnected) :
    ((Γ.mapHomeo ψ).skAdj.induce (ψ '' A)).Preconnected := by
  rintro ⟨_, ⟨x, hx, rfl⟩⟩ ⟨_, ⟨y, hy, rfl⟩⟩
  have hwalk : ∀ {a b : A}, (Γ.skAdj.induce A).Walk a b →
      ((Γ.mapHomeo ψ).skAdj.induce (ψ '' A)).Reachable
        ⟨ψ a.1, mem_image_of_mem _ a.2⟩ ⟨ψ b.1, mem_image_of_mem _ b.2⟩ := by
    intro a b w
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons u v w hadj _ ih =>
      have hadj' : ((Γ.mapHomeo ψ).skAdj.induce (ψ '' A)).Adj
          ⟨ψ u.1, mem_image_of_mem _ u.2⟩ ⟨ψ v.1, mem_image_of_mem _ v.2⟩ :=
        (skAdj_mapHomeo ψ Γ).mpr hadj
      exact hadj'.reachable.trans ih
  obtain ⟨w⟩ := h ⟨x, hx⟩ ⟨y, hy⟩
  exact hwalk w
theorem IsInflation.mapHomeo {Γ₁ Γ₂ : Painting S} {σv : S → Set S} {σe : Set S → Set S}
    (h : IsInflation Γ₁ Γ₂ σv σe) :
    IsInflation (Γ₁.mapHomeo ψ) (Γ₂.mapHomeo ψ)
      (fun v' ↦ ψ '' σv (ψ.symm v')) (fun e' ↦ ψ '' σe (ψ.symm '' e')) where
  edge_mem := by
    rw [Γ₁.mapHomeo_E ψ]
    rintro _ ⟨e, he, rfl⟩
    rw [symm_image_image_u]
    exact Γ₂.mapHomeo_mem ψ (h.edge_mem e he)
  edge_size := by
    rw [Γ₁.mapHomeo_E ψ]
    rintro _ ⟨e, he, rfl⟩
    rw [symm_image_image_u, ncard_tilde_image_u, ncard_tilde_image_u]
    exact h.edge_size e he
  edge_injOn := by
    rw [Γ₁.mapHomeo_E ψ]
    rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ heq
    dsimp only at heq ⊢
    rw [symm_image_image_u, symm_image_image_u] at heq
    rw [h.edge_injOn he₁ he₂ (image_injective.2 ψ.injective heq)]
  vertex_nonempty := by
    rintro _ ⟨v, hv, rfl⟩
    rw [ψ.symm_apply_apply]
    exact (h.vertex_nonempty v hv).image _
  vertex_subset := by
    rintro _ ⟨v, hv, rfl⟩
    rw [ψ.symm_apply_apply]
    exact image_mono (h.vertex_subset v hv)
  vertex_connected := by
    rintro _ ⟨v, hv, rfl⟩
    rw [ψ.symm_apply_apply]
    exact preconnected_induce_mapHomeo ψ Γ₂ (h.vertex_connected v hv)
  vertex_disjoint := by
    rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩ hne
    rw [ψ.symm_apply_apply, ψ.symm_apply_apply]
    exact (disjoint_image_iff ψ.injective).mpr
      (h.vertex_disjoint v₁ hv₁ v₂ hv₂ (fun he ↦ hne (congrArg ψ he)))
  ends := by
    rw [Γ₁.mapHomeo_E ψ]
    rintro _ ⟨e, he, rfl⟩ i hi hi'
    simp only [symm_image_image_u, Γ₁.mapHomeo_γ ψ, Γ₂.mapHomeo_γ ψ, List.length_map] at hi hi' ⊢
    simp only [List.getElem_map, ψ.symm_apply_apply]
    exact mem_image_of_mem _ (h.ends e he i hi hi')
theorem RespectsFrame.mapHomeo {Φ : Frame S} {Γ₁ : Painting S} {σe : Set S → Set S}
    (h : RespectsFrame Φ Γ₁ σe) :
    RespectsFrame (Φ.mapHomeo ψ) (Γ₁.mapHomeo ψ) (fun e' ↦ ψ '' σe (ψ.symm '' e')) := by
  intro e' he' hb
  rw [Γ₁.mapHomeo_E ψ] at he'
  obtain ⟨e, he, rfl⟩ := he'
  dsimp only at hb ⊢
  rw [symm_image_image_u]
  obtain ⟨hb', hs'⟩ := h e he ((isBorder_image_u ψ).mp hb)
  refine ⟨(isBorder_image_u ψ).mpr hb', ?_⟩
  rw [Φ.mapHomeo_sides ψ]
  rintro _ ⟨s, hs, rfl⟩
  rw [image_subset_image_iff ψ.injective, image_subset_image_iff ψ.injective]
  exact hs' s hs
theorem immediatelyPrecedes_image_u {Θ : Set S} (f : Circle ≃ₜ Θ) {n : S} {A : Set S} :
    ImmediatelyPrecedes (f.trans (ψ.image Θ)) (ψ n) (ψ '' A) ↔ ImmediatelyPrecedes f n A := by
  have hcp : ∀ t : ℝ, cuffPoint (f.trans (ψ.image Θ)) t = ψ (cuffPoint f t) := fun _ ↦ rfl
  constructor
  · rintro ⟨t₀, t₁, h01, h02, hn, hA⟩
    rw [hcp] at hn
    refine ⟨t₀, t₁, h01, h02, ψ.injective hn, ?_⟩
    apply image_injective.2 ψ.injective
    rw [hA, ← image_comp]
    rfl
  · rintro ⟨t₀, t₁, h01, h02, rfl, rfl⟩
    refine ⟨t₀, t₁, h01, h02, hcp t₀, ?_⟩
    rw [← image_comp]
    rfl
theorem IsLinearInflation.mapHomeo {Γ₁ Γ₂ : Painting S} {σv : S → Set S} {σe : Set S → Set S}
    (h : IsLinearInflation Γ₁ Γ₂ σv σe) :
    IsLinearInflation (Γ₁.mapHomeo ψ) (Γ₂.mapHomeo ψ)
      (fun v' ↦ ψ '' σv (ψ.symm v')) (fun e' ↦ ψ '' σe (ψ.symm '' e')) where
  toIsInflation := h.toIsInflation.mapHomeo ψ
  borders_iff := by
    rw [Γ₁.mapHomeo_E ψ, cuffs_eq_image_u ψ]
    rintro _ ⟨e, he, rfl⟩ _ ⟨Θ, hΘ, rfl⟩
    dsimp only
    rw [symm_image_image_u, ← image_inter ψ.injective, ← image_inter ψ.injective,
      image_nonempty, image_nonempty]
    exact h.borders_iff e he Θ hΘ
  border_edge := by
    rw [Γ₂.mapHomeo_E ψ]
    rintro _ ⟨e', he', rfl⟩ hb hnot
    have hnot₀ : e' ∉ σe '' Γ₁.E := by
      rintro ⟨e, he, rfl⟩
      refine hnot ⟨ψ '' e, Γ₁.mapHomeo_mem ψ he, ?_⟩
      simp [symm_image_image_u]
    obtain ⟨v, hv, hsub⟩ := h.border_edge e' he' ((isBorder_image_u ψ).mp hb) hnot₀
    refine ⟨ψ v, mem_image_of_mem _ hv, ?_⟩
    rw [ψ.symm_apply_apply, image_tilde_u]
    exact image_mono hsub
  orientation := by
    rw [Γ₁.mapHomeo_E ψ, cuffs_eq_image_u ψ]
    rintro _ ⟨e, he, rfl⟩ _ ⟨Θ, hΘ, rfl⟩ hne f' n₁' n₂' hn₁' hn₂' hip
    dsimp only at hne hn₁' hn₂' hip ⊢
    simp only [symm_image_image_u, Γ₁.mapHomeo_γ ψ, Γ₂.mapHomeo_γ ψ,
      List.head?_map] at hn₁' hn₂' ⊢
    obtain ⟨n₁, hn₁, rfl⟩ := Option.map_eq_some_iff.mp hn₁'
    obtain ⟨n₂, hn₂, rfl⟩ := Option.map_eq_some_iff.mp hn₂'
    have hne₀ : (e ∩ Θ).Nonempty := by
      rw [← image_inter ψ.injective, image_nonempty] at hne
      exact hne
    let f : Circle ≃ₜ Θ := f'.trans (ψ.image Θ).symm
    have hf' : f' = f.trans (ψ.image Θ) := by
      ext x
      simp [f]
    rw [hf', immediatelyPrecedes_image_u] at hip ⊢
    exact h.orientation e he Θ hΘ hne₀ f n₁ n₂ hn₁ hn₂ hip
end Inflation
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Function Topology GraphMinor.Surface GraphMinor.GM07 GraphMinor.GM11

section CappedAndRadial
variable {S : Type} {Shat : Type} {S' : Type} {Shat' : Type}
  [TopologicalSpace S] [TopologicalSpace Shat] [TopologicalSpace S'] [TopologicalSpace Shat']
  (eS : S ≃ₜ S') (eShat : Shat ≃ₜ Shat')
noncomputable def IsCappedSurface.mapHomeo (cap : IsCappedSurface S Shat) :
    IsCappedSurface S' Shat' where
  isSurface := isSurface_of_homeo eShat cap.isSurface
  connected := by
    have := cap.connected
    exact eShat.surjective.connectedSpace eShat.continuous
  bd_empty := by
    rw [← image_bd eShat, cap.bd_empty, image_empty]
  emb := eShat ∘ cap.emb ∘ eS.symm
  isEmbedding := eShat.isEmbedding.comp (cap.isEmbedding.comp eS.symm.isEmbedding)
  cuffDisc Θ' := eShat '' cap.cuffDisc (eS.symm '' Θ')
  cuffDisc_closedDisc Θ' hΘ' := by
    have hΘ : eS.symm '' Θ' ∈ cuffs S := by
      rw [cuffs_eq_image_u eS.symm]
      exact mem_image_of_mem _ hΘ'
    rw [← eShat.image_closure]
    exact image_isClosedDisc_u eShat (cap.cuffDisc_closedDisc _ hΘ)
  cuffDisc_bd Θ' hΘ' := by
    have hΘ : eS.symm '' Θ' ∈ cuffs S := by
      rw [cuffs_eq_image_u eS.symm]
      exact mem_image_of_mem _ hΘ'
    rw [← eShat.image_closure, image_discBd_u, cap.cuffDisc_bd _ hΘ, image_comp, image_comp]
  cuffDisc_disjoint Θ₁' hΘ₁' Θ₂' hΘ₂' hne := by
    have hΘ₁ : eS.symm '' Θ₁' ∈ cuffs S := by
      rw [cuffs_eq_image_u eS.symm]
      exact mem_image_of_mem _ hΘ₁'
    have hΘ₂ : eS.symm '' Θ₂' ∈ cuffs S := by
      rw [cuffs_eq_image_u eS.symm]
      exact mem_image_of_mem _ hΘ₂'
    rw [← eShat.image_closure, ← eShat.image_closure]
    exact (disjoint_image_iff eShat.injective).mpr
      (cap.cuffDisc_disjoint _ hΘ₁ _ hΘ₂ (fun h ↦ hne (image_injective.2 eS.symm.injective h)))
  compl_eq := by
    have hrange : range (eShat ∘ cap.emb ∘ eS.symm) = eShat '' range cap.emb := by
      rw [range_comp, (Function.Surjective.range_comp eS.symm.surjective cap.emb)]
    rw [hrange, ← image_compl_eq eShat.bijective, cap.compl_eq, image_iUnion₂,
      cuffs_eq_image_u eS, biUnion_image]
    ext x
    simp [symm_image_image_u]
end CappedAndRadial
section ColourSchemeAndOrientation
variable {S : Type} {S' : Type} [TopologicalSpace S] [TopologicalSpace S']
  {α : Type} (ψ : S ≃ₜ S')
noncomputable def ColourScheme.mapHomeo (χ : ColourScheme S α) : ColourScheme S' α where
  isSurface := isSurface_of_homeo ψ χ.isSurface
  connected := by
    have := χ.connected
    exact ψ.surjective.connectedSpace ψ.continuous
  Φ := χ.Φ.mapHomeo ψ
  Ω2 := χ.Ω2
  Ω3 := χ.Ω3
  ΩS s' := χ.ΩS (ψ.symm '' s')
  shortElem s' := χ.shortElem (ψ.symm '' s')
  isWQO_2 := χ.isWQO_2
  isWQO_3 := χ.isWQO_3
  isWQO_S := by
    rw [χ.Φ.mapHomeo_sides ψ]
    rintro _ ⟨s, hs, rfl⟩
    rw [symm_image_image_u]
    exact χ.isWQO_S s hs
  short_singleton := by
    rw [χ.Φ.mapHomeo_shortSides ψ]
    rintro _ ⟨s, hs, rfl⟩
    rw [symm_image_image_u]
    exact χ.short_singleton s hs
noncomputable def ColouredPainting.mapHomeo {χ : ColourScheme S α} (P : ColouredPainting χ) :
    ColouredPainting (χ.mapHomeo ψ) where
  Γ := P.Γ.mapHomeo ψ
  φ e' := P.φ (ψ.symm '' e')
  fits := P.fits.mapHomeo ψ
  internal_2_mem := by
    rw [P.Γ.mapHomeo_E ψ]
    rintro _ ⟨e, he, rfl⟩ hi h2
    rw [symm_image_image_u]
    exact P.internal_2_mem e he ((isInternal_image_u ψ).mp hi) (by rwa [ncard_tilde_image_u] at h2)
  internal_3_mem := by
    rw [P.Γ.mapHomeo_E ψ]
    rintro _ ⟨e, he, rfl⟩ hi h3
    rw [symm_image_image_u]
    exact P.internal_3_mem e he ((isInternal_image_u ψ).mp hi) (by rwa [ncard_tilde_image_u] at h3)
  border_mem := by
    change ∀ e ∈ (P.Γ.mapHomeo ψ).E, ∀ s ∈ (χ.Φ.mapHomeo ψ).sides, _
    rw [P.Γ.mapHomeo_E ψ, χ.Φ.mapHomeo_sides ψ]
    rintro _ ⟨e, he, rfl⟩ _ ⟨s, hs, rfl⟩ ⟨hb, hsub⟩
    dsimp only [ColourScheme.mapHomeo]
    rw [symm_image_image_u, symm_image_image_u]
    exact P.border_mem e he s hs ⟨(isBorder_image_u ψ).mp hb,
      (image_subset_image_iff ψ.injective).mp hsub⟩
theorem IsColouredLinearInflation.mapHomeo {χ : ColourScheme S α}
    {P₁ P₂ : ColouredPainting χ} {σv : S → Set S} {σe : Set S → Set S}
    (h : IsColouredLinearInflation χ P₁ P₂ σv σe) :
    IsColouredLinearInflation (χ.mapHomeo ψ) (P₁.mapHomeo ψ) (P₂.mapHomeo ψ)
      (fun v' ↦ ψ '' σv (ψ.symm v')) (fun e' ↦ ψ '' σe (ψ.symm '' e')) where
  isInflation := h.isInflation.mapHomeo ψ
  respects := h.respects.mapHomeo ψ
  le_internal_2 := by
    change ∀ e ∈ (P₁.Γ.mapHomeo ψ).E, _
    rw [P₁.Γ.mapHomeo_E ψ]
    rintro _ ⟨e, he, rfl⟩ hi h2
    dsimp only [ColouredPainting.mapHomeo, ColourScheme.mapHomeo]
    rw [symm_image_image_u, symm_image_image_u]
    exact h.le_internal_2 e he ((isInternal_image_u ψ).mp hi) (by rwa [ncard_tilde_image_u] at h2)
  le_internal_3 := by
    change ∀ e ∈ (P₁.Γ.mapHomeo ψ).E, _
    rw [P₁.Γ.mapHomeo_E ψ]
    rintro _ ⟨e, he, rfl⟩ hi h3
    dsimp only [ColouredPainting.mapHomeo, ColourScheme.mapHomeo]
    rw [symm_image_image_u, symm_image_image_u]
    exact h.le_internal_3 e he ((isInternal_image_u ψ).mp hi) (by rwa [ncard_tilde_image_u] at h3)
  le_border := by
    change ∀ e ∈ (P₁.Γ.mapHomeo ψ).E, ∀ s ∈ (χ.Φ.mapHomeo ψ).sides, _
    rw [P₁.Γ.mapHomeo_E ψ, χ.Φ.mapHomeo_sides ψ]
    rintro _ ⟨e, he, rfl⟩ _ ⟨s, hs, rfl⟩ ⟨hb, hsub⟩
    dsimp only [ColouredPainting.mapHomeo, ColourScheme.mapHomeo]
    rw [symm_image_image_u, symm_image_image_u, symm_image_image_u]
    exact h.le_border e he s hs ⟨(isBorder_image_u ψ).mp hb,
      (image_subset_image_iff ψ.injective).mp hsub⟩
  isLinear := h.isLinear.mapHomeo ψ
theorem IsColouredLinearInflation.unmapHomeo {χ : ColourScheme S α}
    {P₁ P₂ : ColouredPainting χ} {σv' : S' → Set S'} {σe' : Set S' → Set S'}
    (h : IsColouredLinearInflation (χ.mapHomeo ψ) (P₁.mapHomeo ψ) (P₂.mapHomeo ψ) σv' σe') :
    IsColouredLinearInflation χ P₁ P₂
      (fun v ↦ ψ.symm '' σv' (ψ v)) (fun e ↦ ψ.symm '' σe' (ψ '' e)) := by
  have h₁ := h.mapHomeo ψ.symm
  have hΓ₁ : (P₁.mapHomeo ψ).Γ.mapHomeo ψ.symm = P₁.Γ := P₁.Γ.mapHomeo_symm_mapHomeo ψ
  have hΓ₂ : (P₂.mapHomeo ψ).Γ.mapHomeo ψ.symm = P₂.Γ := P₂.Γ.mapHomeo_symm_mapHomeo ψ
  have hΦ : (χ.mapHomeo ψ).Φ.mapHomeo ψ.symm = χ.Φ := χ.Φ.mapHomeo_symm_mapHomeo ψ
  refine
    { isInflation := hΓ₁ ▸ hΓ₂ ▸ h.isInflation.mapHomeo ψ.symm
      respects := hΦ ▸ hΓ₁ ▸ h.respects.mapHomeo ψ.symm
      le_internal_2 := fun e he hi h2 ↦ by
        have := h.le_internal_2 (ψ '' e) (P₁.Γ.mapHomeo_mem ψ he)
          ((isInternal_image_u ψ).mpr hi) (by rwa [ncard_tilde_image_u])
        dsimp only [ColouredPainting.mapHomeo, ColourScheme.mapHomeo] at this
        rwa [symm_image_image_u] at this
      le_internal_3 := fun e he hi h3 ↦ by
        have := h.le_internal_3 (ψ '' e) (P₁.Γ.mapHomeo_mem ψ he)
          ((isInternal_image_u ψ).mpr hi) (by rwa [ncard_tilde_image_u])
        dsimp only [ColouredPainting.mapHomeo, ColourScheme.mapHomeo] at this
        rwa [symm_image_image_u] at this
      le_border := fun e he s hs ⟨hb, hsub⟩ ↦ by
        have hs' : ψ '' s ∈ (χ.mapHomeo ψ).Φ.sides := by
          change ψ '' s ∈ (χ.Φ.mapHomeo ψ).sides
          rw [χ.Φ.mapHomeo_sides ψ]
          exact ⟨s, hs, rfl⟩
        have := h.le_border (ψ '' e) (P₁.Γ.mapHomeo_mem ψ he) (ψ '' s) hs'
          ⟨(isBorder_image_u ψ).mpr hb, image_mono hsub⟩
        dsimp only [ColouredPainting.mapHomeo, ColourScheme.mapHomeo] at this
        rwa [symm_image_image_u, symm_image_image_u] at this
      isLinear := hΓ₁ ▸ hΓ₂ ▸ h.isLinear.mapHomeo ψ.symm }
theorem IsBadSequence.mapHomeo {χ : ColourScheme S α} {P : ℕ → ColouredPainting χ}
    (h : IsBadSequence χ P) :
    IsBadSequence (χ.mapHomeo ψ) (fun i ↦ (P i).mapHomeo ψ) := by
  intro i j hij ⟨σv', σe', hlin⟩
  exact h i j hij ⟨_, _, hlin.unmapHomeo ψ⟩
theorem ColourScheme.IsBad.mapHomeo {χ : ColourScheme S α} (h : χ.IsBad) :
    (χ.mapHomeo ψ).IsBad := by
  obtain ⟨P, hP⟩ := h
  exact ⟨fun i ↦ (P i).mapHomeo ψ, hP.mapHomeo ψ⟩
def SurfaceOrientation.mapHomeo (ω : SurfaceOrientation S) : SurfaceOrientation S' where
  pos Δ' a' b' c' := ω.pos (ψ.symm '' Δ') (ψ.symm a') (ψ.symm b') (ψ.symm c')
  isDirection Δ' hΔ' := by
    obtain ⟨φ, hcont, hinj, hrange, hpos⟩ :=
      ω.isDirection (ψ.symm '' Δ') (image_isClosedDisc_u ψ.symm hΔ')
    refine ⟨ψ ∘ φ, ψ.continuous.comp hcont, ψ.injective.comp hinj, ?_, ?_⟩
    · rw [range_comp, hrange, ← image_discBd_u, image_symm_image_u]
    · intro a b c hab hbc hac
      dsimp only [Function.comp_apply]
      rw [ψ.symm_apply_apply, ψ.symm_apply_apply, ψ.symm_apply_apply]
      exact hpos a b c hab hbc hac
  agree Δ₁' Δ₂' h₁ h₂ hsub a' b' c' ha' hb' hc' hab hbc hac := by
    have hbd : ∀ {x' : S'} {D' : Set S'}, x' ∈ discBd D' → ψ.symm x' ∈ discBd (ψ.symm '' D') := by
      intro x' D' hx'
      rw [image_discBd_u]
      exact mem_image_of_mem _ hx'
    exact ω.agree (ψ.symm '' Δ₁') (ψ.symm '' Δ₂')
      (image_isClosedDisc_u ψ.symm h₁) (image_isClosedDisc_u ψ.symm h₂) (image_mono hsub)
      (ψ.symm a') (ψ.symm b') (ψ.symm c')
      ⟨hbd ha'.1, hbd ha'.2⟩ ⟨hbd hb'.1, hbd hb'.2⟩ ⟨hbd hc'.1, hbd hc'.2⟩
      (fun h ↦ hab (ψ.symm.injective h))
      (fun h ↦ hbc (ψ.symm.injective h))
      (fun h ↦ hac (ψ.symm.injective h))
include ψ in
theorem isOrientableSurface_iff_u : IsOrientableSurface S' ↔ IsOrientableSurface S :=
  ⟨fun ⟨ω'⟩ ↦ ⟨ω'.mapHomeo ψ.symm⟩, fun ⟨ω⟩ ↦ ⟨ω.mapHomeo ψ⟩⟩
theorem IsSimilarlyOriented.mapHomeo {χ : ColourScheme S α} {P : ℕ → ColouredPainting χ}
    (h : IsSimilarlyOriented χ P) :
    IsSimilarlyOriented (χ.mapHomeo ψ) (fun i ↦ (P i).mapHomeo ψ) := by
  rcases h with hno | ⟨ω, hω⟩
  · exact Or.inl (mt (isOrientableSurface_iff_u ψ).mp hno)
  · refine Or.inr ⟨ω.mapHomeo ψ, fun i e' he' h3 a' b' c' hγ' ↦ ?_⟩
    change e' ∈ ((P i).Γ.mapHomeo ψ).E at he'
    rw [(P i).Γ.mapHomeo_E ψ] at he'
    obtain ⟨e, he, rfl⟩ := he'
    rw [ncard_tilde_image_u] at h3
    change ((P i).Γ.mapHomeo ψ).γ (ψ '' e) = [a', b', c'] at hγ'
    rw [(P i).Γ.mapHomeo_γ ψ] at hγ'
    have hγ : (P i).Γ.γ e = [ψ.symm a', ψ.symm b', ψ.symm c'] := by
      have := congrArg (List.map ψ.symm) hγ'
      rw [List.map_map, show (ψ.symm ∘ ψ : S → S) = id from funext (by simp), List.map_id] at this
      exact this
    change ω.pos (ψ.symm '' closure (ψ '' e)) (ψ.symm a') (ψ.symm b') (ψ.symm c')
    rw [ψ.symm.image_closure, symm_image_image_u]
    exact hω i e he h3 (ψ.symm a') (ψ.symm b') (ψ.symm c') hγ
theorem ColourScheme.IsOrientedlyBad.mapHomeo {χ : ColourScheme S α} (h : χ.IsOrientedlyBad) :
    (χ.mapHomeo ψ).IsOrientedlyBad := by
  obtain ⟨P, hbad, hor⟩ := h
  exact ⟨fun i ↦ (P i).mapHomeo ψ, hbad.mapHomeo ψ, hor.mapHomeo ψ⟩
end ColourSchemeAndOrientation
end GraphMinor.GM19
end
section
open GraphMinor GraphMinor.GM19
def IsolationLaw : Prop :=
  ∀ {S T B : Type} [TopologicalSpace S] [T2Space S] [TopologicalSpace T] [T2Space T]
    {χ : ColourScheme S B} {cap : IsCappedSurface S T} (hd : χ.IsDisjoint) (seq : ℕ → ColouredPainting χ)
    (rad : ∀ i, RadialDrawing cap (seq i).Γ) (tb : ∀ i, TieBreaker (rad i)) {θ : ℕ}, 1 ≤ θ →
    ∀ {Pl : Set (Place χ)}, IsWellBehavedPlaces Pl →
    (∀ i ord (U : Set (Hypergraph S (Set S) × Hypergraph S (Set S))), GraphMinor.GM10.IsTangle (seq i).Γ.toHypergraph ord U →
      θ ≤ ord → ∃ L : RootedLocation (seq i).Γ, (⟨hd,seq i,L⟩ : Place χ) ∈ Pl ∧ L.Isolates (tb i) θ ord U) →
    ∃ i j, i < j ∧ ∃ f g, IsColouredInflation χ (seq i) (seq j) f g

class FinishInput : Prop where
  step54 : Theorem54Statement
  step55 : Theorem55Statement
  step62 : Theorem62Statement
  step92 : IsolationLaw
  step103 : Theorem103Statement
  step104 : Theorem104Statement
  step105 : Theorem105Statement
  step111 : Theorem111Statement
  step141 : Theorem141Statement
  step152 : Theorem152Statement
end
section
variable [fi40 : FinishInput]
include fi40

section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface

theorem theorem_6_1_proof
    {S Shat : Type} [TopologicalSpace S] [T2Space S] [TopologicalSpace Shat] [T2Space Shat]
    {β : Type} [Infinite β] (cap : IsCappedSurface S Shat) (χ : ColourScheme S β)
    (hS1 : ConditionS1 Shat) (hS3 : ConditionS3 χ cap)
    (P : ℕ → ColouredPainting χ) (hbad : IsBadSequence χ P) (hsim : IsSimilarlyOriented χ P)
    (rad : ∀ i, RadialDrawing cap (P i).Γ) :
    ∃ h, ∀ i ≥ h, ∀ j > i, ¬ ∃ σv σe, IsColouredInflation χ (P i) (P j) σv σe := by
  obtain ⟨n, hn⟩ := FinishInput.step62 S Shat cap χ.isSurface
  obtain ⟨h, hh⟩ := FinishInput.step55 S Shat β cap χ hS1 hS3 P hbad hsim rad n
  refine ⟨h, fun i hi j hj ⟨σv, σe, hσ⟩ ↦ ?_⟩
  obtain ⟨σv', hσ', -⟩ := hn χ.Φ (P i).Γ (P j).Γ (rad i) (P i).fits (P j).fits (hh i hi).le σv σe
    hσ.isInflation hσ.respects
  exact hbad i j hj ⟨σv', σe, ⟨⟨hσ'.toIsInflation, hσ.respects, hσ.le_internal_2, hσ.le_internal_3, hσ.le_border⟩,
    hσ'⟩⟩
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Function Topology GraphMinor.Surface

theorem exists_independent (ι : Type) [Fintype ι] :
    ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ LinearIndependent ℚ x := by
  classical
  have hrank : ((Fintype.card ι : ℕ) : Cardinal) ≤ Module.rank ℚ ℝ := by
    have hnf : ¬ Module.Finite ℚ ℝ := fun _ ↦ by
      have h : Countable ℝ := Finsupp.Countable.of_moduleFinite (R := ℚ) (M := ℝ)
      exact not_countable (α := ℝ) h
    have h₀ : Cardinal.aleph0 ≤ Module.rank ℚ ℝ := not_lt.1 fun h ↦
      hnf (Module.rank_lt_aleph0_iff.1 h)
    exact (Cardinal.natCast_lt_aleph0).le.trans h₀
  obtain ⟨s, hs, hli⟩ := le_rank_iff_exists_linearIndependent_finset.1 hrank
  let e : ι ≃ s := Fintype.equivOfCardEq (by simpa using hs.symm)
  have h₁ : LinearIndependent ℚ fun i ↦ ((e i : s) : ℝ) := hli.comp e e.injective
  have hne : ∀ i, ((e i : s) : ℝ) ≠ 0 := fun i ↦ h₁.ne_zero i
  let u : ι → ℚˣ := fun i ↦ if 0 < ((e i : s) : ℝ) then 1 else -1
  refine ⟨fun i ↦ u i • ((e i : s) : ℝ), fun i ↦ ?_, h₁.units_smul u⟩
  by_cases h : 0 < ((e i : s) : ℝ)
  · simp [u, h]
  · have hneg : ((e i : s) : ℝ) < 0 := lt_of_le_of_ne (not_lt.1 h) (hne i)
    simpa [u, h, Units.smul_def] using hneg
variable {S : Type} [TopologicalSpace S] {Shat : Type} [TopologicalSpace Shat]
theorem nonempty_tieBreaker {cap : IsCappedSurface S Shat} {Γ : Painting S}
    (rad : RadialDrawing cap Γ) : Nonempty (TieBreaker rad) := by
  classical
  haveI : Fintype rad.G.E := rad.G.finite_edges.fintype
  haveI : Fintype Γ.V := Γ.finite_V.fintype
  obtain ⟨x, hpos, hli⟩ := exists_independent (rad.G.E ⊕ Γ.V)
  obtain ⟨q, hq0, hq⟩ : ∃ q : ℚ, 0 < q ∧ ∀ i j, (q : ℝ) * x i < x j := by
    by_cases hne : Nonempty (rad.G.E ⊕ Γ.V)
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min x
      obtain ⟨i₁, hi₁⟩ := Finite.exists_max x
      have h₁ : 0 < x i₀ / (x i₁) := div_pos (hpos _) (hpos _)
      obtain ⟨q, hq0, hq1⟩ := exists_rat_btwn h₁
      refine ⟨q, by exact_mod_cast hq0, fun i j ↦ ?_⟩
      have hq' : (q : ℝ) * x i₁ < x i₀ := (lt_div_iff₀ (hpos _)).1 hq1
      calc (q : ℝ) * x i ≤ q * x i₁ := mul_le_mul_of_nonneg_left (hi₁ i) hq0.le
        _ < x i₀ := hq'
        _ ≤ x j := hi₀ j
    · exact ⟨1, one_pos, fun i ↦ absurd ⟨i⟩ hne⟩
  let c : rad.G.E ⊕ Γ.V → ℚˣ := fun i ↦ match i with
    | Sum.inl e => if Disjoint e.1 (range cap.emb) then Units.mk0 q hq0.ne' else 1
    | Sum.inr _ => 1
  let y : rad.G.E ⊕ Γ.V → ℝ := fun i ↦ c i • x i
  have hy : LinearIndependent ℚ y := hli.units_smul c
  have hcoe : ∀ i, c i • x i = ((c i : ℚˣ) : ℚ) * x i := fun i ↦ by
    rw [Units.smul_def, Rat.smul_def]
  have hypos : ∀ i, 0 < y i := fun i ↦ by
    change 0 < c i • x i
    rw [hcoe]
    refine mul_pos ?_ (hpos i)
    rcases i with e | v
    · by_cases h : Disjoint e.1 (range cap.emb)
      · simpa [c, h] using hq0
      · simp [c, h]
    · simp [c]
  refine ⟨{ wtE := fun e ↦ if h : e ∈ rad.G.E then y (Sum.inl ⟨e, h⟩) else 1
            wtV := fun v ↦ if h : v ∈ Γ.V then y (Sum.inr ⟨v, h⟩) else 1
            wtE_pos := fun e he ↦ by
              rw [dif_pos he]
              have := hypos (Sum.inl ⟨e, he⟩)
              first | exact_mod_cast this | linarith
            wtV_pos := fun v hv ↦ by
              rw [dif_pos hv]
              have := hypos (Sum.inr ⟨v, hv⟩)
              first | exact_mod_cast this | linarith
            rationally_independent := ?_
            cuff_lt_internal := ?_ }⟩
  · intro α β hsum
    have hE : ∑ᶠ e ∈ rad.G.E, (α e : ℝ) * (if h : e ∈ rad.G.E then y (Sum.inl ⟨e, h⟩) else 1) =
        ∑ e : rad.G.E, (α e.1 : ℝ) * y (Sum.inl e) := by
      rw [← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp
    have hV : ∑ᶠ v ∈ Γ.V, (β v : ℝ) * (if h : v ∈ Γ.V then y (Sum.inr ⟨v, h⟩) else 1) =
        ∑ v : Γ.V, (β v.1 : ℝ) * y (Sum.inr v) := by
      rw [← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp
    rw [hE, hV] at hsum
    let g : rad.G.E ⊕ Γ.V → ℚ := fun i ↦ match i with
      | Sum.inl e => α e.1
      | Sum.inr v => - β v.1
    have hzero : ∑ i, g i • y i = 0 := by
      rw [Fintype.sum_sum_type]
      simp only [g, Rat.smul_def, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib]
      linarith
    have hall := Fintype.linearIndependent_iff.1 hy g hzero
    refine ⟨fun e he ↦ hall (Sum.inl ⟨e, he⟩), fun v hv ↦ ?_⟩
    have := hall (Sum.inr ⟨v, hv⟩)
    simpa [g] using this
  · intro e he f hf hd hsub
    have hne : ¬ Disjoint f (range cap.emb) := fun h ↦ by
      obtain ⟨z, hz⟩ := hf.1
      exact disjoint_left.1 h hz (hsub hz)
    simp only [dif_pos he, dif_pos hf]
    change c (Sum.inl ⟨e, he⟩) • x (Sum.inl ⟨e, he⟩) < c (Sum.inl ⟨f, hf⟩) • x (Sum.inl ⟨f, hf⟩)
    rw [hcoe (Sum.inl ⟨e, he⟩), hcoe (Sum.inl ⟨f, hf⟩)]
    simpa [c, hd, hne] using hq _ _
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface GraphMinor.GM10 GraphMinor.GM11

variable {S Shat : Type} [TopologicalSpace S] [T2Space S] [TopologicalSpace Shat] [T2Space Shat]
  {β : Type} {cap : IsCappedSurface S Shat} {χ : ColourScheme S β}
theorem level_bound (m n : ℕ) : 25 * ((m + 1) * n) ≤ 5 ^ (2 * m + 2) * n := by
  refine Nat.mul_le_mul_right _ ?_ |>.trans' (by rw [Nat.mul_assoc]) |>.trans (le_refl _)
  have h : 2 * m < 5 ^ (2 * m) := Nat.lt_pow_self (by norm_num)
  rw [pow_add]
  omega
theorem exists_isolating (hd : χ.IsDisjoint) {𝒮 : Set (ColouredPainting χ)}
    {P₀ : ColouredPainting χ} {n : ℕ} (hn : 8 ≤ n) (hEven : Even n) {ω : Set S → List β}
    (hω : ∀ side ∈ χ.Φ.longSides, IsBorderLabels P₀ side (ω side))
    {𝒞₁ : Set (Place χ)} {𝒞₂ 𝒞₃ : ℕ → Set (Place χ)} {𝒞₄ 𝒞₅ : Set (Place χ)}
    {B : ℕ} (hB : B = 5 ^ (2 * P₀.Γ.E.ncard + 2) * n)
    (p₁ : ∀ D : TangleDatum cap χ, D.P ∈ 𝒮 → ((B + 1 : ℕ) : ℕ∞) ≤ Painting.rep D.rad → B + 1 ≤ D.ord →
      D.rep < B + 1 → ((B + 1 + 2 : ℕ) : ℕ∞) ≤ 2 * Painting.dist D.rad →
      ∃ L : RootedLocation D.P.Γ, L.Isolates D.tb (B + 1) D.ord D.𝒯 ∧ (⟨hd, D.P, L⟩ : Place χ) ∈ 𝒞₁)
    (p₂ : ∀ a, ∀ D : TangleDatum cap χ, D.P ∈ 𝒮 → D.IsFlawedInDistance (a + 1) →
      ∃ L : RootedLocation D.P.Γ, L.Isolates D.tb (a + 1 + 1) D.ord D.𝒯 ∧
        (⟨hd, D.P, L⟩ : Place χ) ∈ 𝒞₂ a)
    (p₃ : ∀ a, ∀ D : TangleDatum cap χ, D.P ∈ 𝒮 → D.IsFlawedInFreedom a →
      ∃ L : RootedLocation D.P.Γ, L.Isolates D.tb (a + 1) D.ord D.𝒯 ∧
        (⟨hd, D.P, L⟩ : Place χ) ∈ 𝒞₃ a)
    (p₄ : ∀ side ∈ χ.Φ.longSides, ∀ D : TangleDatum cap χ, D.P ∈ 𝒮 →
      D.IsFlawedOnSide side (n / 2) (ω side) →
      ∃ L : RootedLocation D.P.Γ, L.Isolates D.tb (((ω side).length + 1) * (n / 2)) D.ord D.𝒯 ∧
        (⟨hd, D.P, L⟩ : Place χ) ∈ 𝒞₄)
    (p₅ : ∀ f ∈ P₀.Γ.E, Painting.IsInternal f → ∀ D : TangleDatum cap χ, D.P ∈ 𝒮 →
      D.IsFlawedInternally P₀.Γ.E.ncard n (tilde f).ncard (P₀.φ f) →
      ∃ L : RootedLocation D.P.Γ,
        L.Isolates D.tb (4 * n * 5 ^ (2 * P₀.Γ.E.ncard) + 3) D.ord D.𝒯 ∧
        (⟨hd, D.P, L⟩ : Place χ) ∈ 𝒞₅)
    {𝒞 : Set (Place χ)} (h₁ : 𝒞₁ ⊆ 𝒞) (h₂ : ∀ a ≤ B, 𝒞₂ a ⊆ 𝒞) (h₃ : ∀ a ≤ B, 𝒞₃ a ⊆ 𝒞)
    (h₄ : 𝒞₄ ⊆ 𝒞) (h₅ : 𝒞₅ ⊆ 𝒞)
    (D : TangleDatum cap χ) (hD : D.P ∈ 𝒮) (hrep : (B : ℕ∞) < Painting.rep D.rad)
    (hdist : (B : ℕ∞) < Painting.dist D.rad) (hord : B + 1 ≤ D.ord)
    (h152 : 3 * n < 2 * D.rep →
      (∃ r₁ ∈ D.rad.poles, ∃ r₂ ∈ D.rad.poles, r₁ ≠ r₂ ∧ D.vDist r₁ r₂ ≤ n) ∨
      (∃ F : Drawing Shat, F.IsCircuitOf D.rad.G ∧ F.E.ncard ≤ 2 * n ∧
        ((∃ side ∈ χ.Φ.longSides, cap.emb '' side ⊆ D.ins F) ∨
          F.E.ncard < 2 * ((cap.emb '' χ.Φ.V) ∩ D.ins F).ncard)) ∨
      (∃ side ∈ χ.Φ.longSides, D.NoSideMatch side (n / 2) (ω side)) ∨
      (∃ f ∈ P₀.Γ.E, Painting.IsInternal f ∧
        D.NoInternalMatch P₀.Γ.E.ncard n (tilde f).ncard (P₀.φ f))) :
    ∃ L : RootedLocation D.P.Γ, L.Isolates D.tb (B + 1) D.ord D.𝒯 ∧ (⟨hd, D.P, L⟩ : Place χ) ∈ 𝒞 := by
  have hlev : 25 * ((P₀.Γ.E.ncard + 1) * n) ≤ B := hB ▸ level_bound _ _
  set m := P₀.Γ.E.ncard with hm
  have hnc : n ≤ (m + 1) * n := Nat.le_mul_of_pos_left _ (by omega)
  have hB25 : 25 * n ≤ B := by omega
  have G : ∀ a, 1 ≤ a → a ≤ B → D.IsFlawedInDistance a → ∃ L : RootedLocation D.P.Γ,
      L.Isolates D.tb (B + 1) D.ord D.𝒯 ∧ (⟨hd, D.P, L⟩ : Place χ) ∈ 𝒞 := by
    intro a ha₁ haB hf
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    obtain ⟨L, hL, hmem⟩ := p₂ b D hD hf
    exact ⟨L, hL.mono (by omega) hord, h₂ b (by omega) hmem⟩
  have H : ∀ a, a ≤ B → D.IsFlawedInFreedom a → ∃ L : RootedLocation D.P.Γ,
      L.Isolates D.tb (B + 1) D.ord D.𝒯 ∧ (⟨hd, D.P, L⟩ : Place χ) ∈ 𝒞 := by
    intro a haB hf
    obtain ⟨L, hL, hmem⟩ := p₃ a D hD hf
    exact ⟨L, hL.mono (by omega) hord, h₃ a haB hmem⟩
  by_cases hrepT : D.rep < B + 1
  · 
    obtain ⟨L, hL, hmem⟩ := p₁ D hD (Order.add_one_le_of_lt hrep |>.trans' (by norm_cast)) hord hrepT
      (two_mul_le_of_lt hdist (by omega))
    exact ⟨L, hL, h₁ hmem⟩
  have hrepB : B < D.rep := by omega
  rcases h152 (by omega) with ⟨r₁, h₁', r₂, h₂', hne, hle⟩ | ⟨F, hF, hcard, hbad⟩ | ⟨s, hs, hno⟩ |
    ⟨f, hf, hi, hno⟩
  · 
    exact G n (by omega) (by omega) ⟨by omega, two_mul_lt_of_lt hdist (by omega), r₁, h₁', r₂, h₂', hne, hle⟩
  · 
    by_cases hclose : ∃ r₁ ∈ D.rad.poles, ∃ r₂ ∈ D.rad.poles, r₁ ≠ r₂ ∧ D.vDist r₁ r₂ ≤ (m + 1) * n
    · obtain ⟨r₁, h₁', r₂, h₂', hne, hle⟩ := hclose
      exact G ((m + 1) * n) (by omega) (by omega)
        ⟨by omega, two_mul_lt_of_lt hdist (by omega), r₁, h₁', r₂, h₂', hne, hle⟩
    · push Not at hclose
      exact H ((m + 1) * n) (by omega) ⟨by omega, hclose, F, hF, by omega, hbad⟩
  · 
    have hlen : (ω s).length ≤ m := by
      obtain ⟨-, -, c, g, u₀, u₁, -, -, hg, -, -⟩ := hω s hs
      have hinj := hg.2.2.1
      have hmaps : ∀ i, g i ∈ P₀.Γ.E := fun i ↦ (hg.2.2.2.1 i).1
      have hcardg := Set.ncard_le_ncard (s := range g) (t := P₀.Γ.E)
        (by rintro _ ⟨i, rfl⟩; exact hmaps i) P₀.Γ.finite_edges
      rw [← image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ] at hcardg
      simpa using hcardg
    set a := ((ω s).length + 1) * (n / 2) with ha
    have ha₁ : a ≤ (m + 1) * n := Nat.mul_le_mul (by omega) (Nat.div_le_self _ _)
    have ha₂ : 1 ≤ a := Nat.mul_pos (by omega) (by omega)
    by_cases hfd : D.IsFlawedInDistance a
    · exact G a ha₂ (by omega) hfd
    by_cases hff : D.IsFlawedInFreedom a
    · exact H a (by omega) hff
    have hflaw : D.IsFlawedOnSide s (n / 2) (ω s) := by
      refine ⟨?_, two_mul_lt_of_lt hdist (by omega), hfd, hff, hno⟩
      have : 2 * ((ω s).length + 1) * (n / 2) = 2 * a := by rw [ha]; ring
      omega
    obtain ⟨L, hL, hmem⟩ := p₄ s hs D hD hflaw
    exact ⟨L, hL.mono (by omega) hord, h₄ hmem⟩
  · 
    by_cases hfd : D.IsFlawedInDistance B
    · exact G B (by omega) le_rfl hfd
    have hflaw : D.IsFlawedInternally m n (tilde f).ncard (P₀.φ f) := by
      refine ⟨?_, ?_, ?_, hno⟩
      · rw [← hB]
        exact hrepB
      · rw [← hB]
        exact two_mul_lt_of_lt hdist (by omega)
      · rwa [← hB]
    obtain ⟨L, hL, hmem⟩ := p₅ f hf hi D hD hflaw
    have hu : 5 ^ (2 * m + 2) * n = 25 * (5 ^ (2 * m) * n) := by rw [pow_add]; ring
    have hv : 4 * n * 5 ^ (2 * m) = 4 * (5 ^ (2 * m) * n) := by ring
    have hw : n ≤ 5 ^ (2 * m) * n := Nat.le_mul_of_pos_left _ (by positivity)
    exact ⟨L, hL.mono (by omega) hord, h₅ hmem⟩
theorem not_orientedlyBad_of_disjoint
     [Infinite β] (hd : χ.IsDisjoint)
    (hS1 : ConditionS1 Shat) (hS2 : ConditionS2 χ cap) (hS3 : ConditionS3 χ cap)
    (hS4 : ConditionS4 χ) : ¬ χ.IsOrientedlyBad := by
  classical
  rintro ⟨P, hbad, hsim⟩
  have rad : ∀ i, RadialDrawing cap (P i).Γ := fun i ↦
    ((P i).fits.internally_three_connected.nonempty_radialDrawing χ.isSurface cap).some
  obtain ⟨h₀, hno⟩ := theorem_6_1_proof cap χ hS1 hS3 P hbad hsim rad
  let Q : ℕ → ColouredPainting χ := fun i ↦ P (h₀ + i)
  have hbadQ : IsBadSequence χ Q := fun i j hij ↦ hbad _ _ (by omega)
  have hsimQ : IsSimilarlyOriented χ Q := hsim.imp id fun ⟨o, ho⟩ ↦ ⟨o, fun i ↦ ho _⟩
  let radQ : ∀ i, RadialDrawing cap (Q i).Γ := fun i ↦ rad _
  obtain ⟨n, hn, hEven, ω, hω, hn152⟩ := FinishInput.step152 S Shat β cap χ (Q 0)
  set B := 5 ^ (2 * (Q 0).Γ.E.ncard + 2) * n with hB
  obtain ⟨h₁, hh₁⟩ := FinishInput.step54 S Shat β cap χ hS3 Q hbadQ hsimQ radQ B
  obtain ⟨h₂, hh₂⟩ := FinishInput.step55 S Shat β cap χ hS1 hS3 Q hbadQ hsimQ radQ B
  let T : ℕ → ColouredPainting χ := fun i ↦ Q (max h₁ h₂ + 1 + i)
  let radT : ∀ i, RadialDrawing cap (T i).Γ := fun i ↦ radQ _
  have tb : ∀ i, TieBreaker (radT i) := fun i ↦ (nonempty_tieBreaker (radT i)).some
  let 𝒮 := imageClass P
  have hcl : IsPaintingClass χ 𝒮 := isPaintingClass_imageClass hsim
  have hmem : ∀ i, T i ∈ 𝒮 := fun i ↦ mem_imageClass P _
  obtain ⟨𝒞₁, w₁, p₁⟩ := FinishInput.step103 S Shat β cap χ hd 𝒮 hcl hS1 (B + 1) (by omega)
  choose 𝒞₂ w₂ p₂ using fun a : ℕ ↦ FinishInput.step104 S Shat β cap χ hd 𝒮 hcl hS3 (a + 1) (by omega)
  choose 𝒞₃ w₃ p₃ using fun a : ℕ ↦ FinishInput.step105 S Shat β cap χ hd 𝒮 hcl hS3 hS4 a
  have : Finite χ.Φ.longSides := χ.Φ.finite_longSides.to_subtype
  have hne : ∀ s ∈ χ.Φ.longSides, (ω s) ≠ [] := fun s hs ↦ (hω s hs).1
  choose 𝒞₄ w₄ p₄ using fun s : χ.Φ.longSides ↦ FinishInput.step111 S Shat β cap χ hd 𝒮 hcl hS4 s.1 s.2 (ω s)
    (hne s s.2) (hω s s.2).2.1 (n / 2) (by omega)
  have : Finite (Q 0).Γ.E := (Q 0).Γ.finite_edges.to_subtype
  have hsize : ∀ f : (Q 0).Γ.E, Painting.IsInternal f.1 →
      ((tilde f.1).ncard = 2 ∧ (Q 0).φ f.1 ∈ χ.Ω2.E) ∨
        ((tilde f.1).ncard = 3 ∧ (Q 0).φ f.1 ∈ χ.Ω3.E) := by
    intro f hi
    rcases (Q 0).Γ.edge_shape f.1 f.2 with h | h
    · exact Or.inl ⟨h.1, (Q 0).internal_2_mem f.1 f.2 hi h.1⟩
    · exact Or.inr ⟨h.1, (Q 0).internal_3_mem f.1 f.2 hi h.1⟩
  have hm : ∀ f : (Q 0).Γ.E, 1 ≤ (Q 0).Γ.E.ncard := fun f ↦
    (Set.ncard_pos (Q 0).Γ.finite_edges).2 ⟨f.1, f.2⟩
  have hfam : ∀ f : (Q 0).Γ.E, ∃ 𝒞 : Set (Place χ), IsWellBehavedPlaces 𝒞 ∧
      (Painting.IsInternal f.1 → ∀ D : TangleDatum cap χ, D.P ∈ 𝒮 →
        D.IsFlawedInternally (Q 0).Γ.E.ncard n (tilde f.1).ncard ((Q 0).φ f.1) →
        ∃ L : RootedLocation D.P.Γ,
          L.Isolates D.tb (4 * n * 5 ^ (2 * (Q 0).Γ.E.ncard) + 3) D.ord D.𝒯 ∧
          (⟨hd, D.P, L⟩ : Place χ) ∈ 𝒞) := by
    intro f
    by_cases hi : Painting.IsInternal f.1
    · obtain ⟨𝒞, hw, hp⟩ := FinishInput.step141 S Shat β cap χ hd 𝒮 hcl hS2 _ _ (hsize f hi) (Q 0).Γ.E.ncard n
        (hm f) (by omega)
      exact ⟨𝒞, hw, fun _ ↦ hp⟩
    · refine ⟨∅, fun Ω _ seq hseq ↦ ?_, fun h ↦ absurd h hi⟩
      exact absurd (hseq 0) (notMem_empty _)
  choose 𝒞₅ w₅ p₅ using hfam
  let A₁ : Set (Place χ) := 𝒞₁
  let A₂ : Set (Place χ) := ⋃ a : Fin (B + 1), 𝒞₂ a
  let A₃ : Set (Place χ) := ⋃ a : Fin (B + 1), 𝒞₃ a
  let A₄ : Set (Place χ) := ⋃ s, 𝒞₄ s
  let A₅ : Set (Place χ) := ⋃ f, 𝒞₅ f
  have wA₂ : IsWellBehavedPlaces A₂ := IsWellBehavedPlaces.iUnion fun a : Fin (B + 1) ↦ @w₂ a.1
  have wA₃ : IsWellBehavedPlaces A₃ := IsWellBehavedPlaces.iUnion fun a : Fin (B + 1) ↦ @w₃ a.1
  have wA₄ : IsWellBehavedPlaces A₄ := IsWellBehavedPlaces.iUnion fun s ↦ @w₄ s
  have wA₅ : IsWellBehavedPlaces A₅ := IsWellBehavedPlaces.iUnion fun f ↦ @w₅ f
  have hwell : IsWellBehavedPlaces (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅) :=
    IsWellBehavedPlaces.union (IsWellBehavedPlaces.union (IsWellBehavedPlaces.union
      (IsWellBehavedPlaces.union w₁ wA₂) wA₃) wA₄) wA₅
  obtain ⟨i, j, hij, σv, σe, hσ⟩ := FinishInput.step92 hd T radT tb (θ := B + 1) (by omega) hwell (by
    intro i ord 𝒯 ht hθ
    let D : TangleDatum cap χ := ⟨T i, radT i, tb i, ord, 𝒯, ht⟩
    suffices hsuff : ∃ L : RootedLocation D.P.Γ, L.Isolates D.tb (B + 1) D.ord D.𝒯 ∧
        (⟨hd, D.P, L⟩ : Place χ) ∈ (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅) by
      obtain ⟨L, hL, hm'⟩ := hsuff
      exact ⟨L, hm', hL⟩
    refine exists_isolating hd hn hEven hω (𝒮 := 𝒮) hB p₁ p₂ p₃
      (𝒞₄ := A₄) (𝒞₅ := A₅)
      (fun s hs D hD hf ↦ ?_) (fun f hf hi D hD hfl ↦ ?_)
      (fun x hx ↦ Or.inl (Or.inl (Or.inl (Or.inl hx))))
      (fun a ha x hx ↦ Or.inl (Or.inl (Or.inl (Or.inr (show x ∈ A₂ from
        mem_iUnion.2 ⟨⟨a, Nat.lt_succ_of_le ha⟩, hx⟩)))))
      (fun a ha x hx ↦ Or.inl (Or.inl (Or.inr (show x ∈ A₃ from
        mem_iUnion.2 ⟨⟨a, Nat.lt_succ_of_le ha⟩, hx⟩))))
      (fun x hx ↦ Or.inl (Or.inr hx)) (fun x hx ↦ Or.inr hx) D (hmem i) ?_ ?_ hθ ?_
    · obtain ⟨L, hL, hm'⟩ := p₄ ⟨s, hs⟩ D hD hf
      exact ⟨L, hL, show _ ∈ A₄ from mem_iUnion.2 ⟨⟨s, hs⟩, hm'⟩⟩
    · obtain ⟨L, hL, hm'⟩ := p₅ ⟨f, hf⟩ hi D hD hfl
      exact ⟨L, hL, show _ ∈ A₅ from mem_iUnion.2 ⟨⟨f, hf⟩, hm'⟩⟩
    · exact hh₂ _ (by omega)
    · exact hh₁ _ (by omega)
    · intro hrep
      refine hn152 D ?_ ?_ hrep
      · rcases hsimQ with h | ⟨o, ho⟩
        · exact Or.inl h
        · refine Or.inr ⟨o, fun P' hP' ↦ ?_⟩
          rcases hP' with rfl | rfl
          · exact ho 0
          · exact ho _
      · exact hno _ (by omega) _ (by omega))
  exact hno _ (by omega) _ (by omega) ⟨σv, σe, hσ⟩
private theorem theorem_4_1_zero
     : Theorem41Statement := by
  intro S Shat _ _ β _ cap χ hS1 hS2 hS3 hS4 hb
  have : T2Space S := χ.isSurface.2.1
  have : T2Space Shat := cap.isSurface.2.1
  obtain ⟨χ', hd, hS2', hS3', hS4', hb'⟩ := χ.exists_disjoint cap hS2 hS3 hS4 hb
  exact not_orientedlyBad_of_disjoint hd hS1 hS2' hS3' hS4'
    hb'
theorem theorem_4_1_proof : Theorem41Statement :=
  theorem_4_1_zero
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Function Topology GraphMinor.Surface

theorem theorem_3_1_proof
    {S Shat : Type} [TopologicalSpace S] [TopologicalSpace Shat] {α : Type}
    (cap : IsCappedSurface S Shat) (χ : ColourScheme S α) : ¬ χ.IsBad := by
  intro hbad
  obtain ⟨X₀, ⟨β₀, D₀, hX₀, hbad₀⟩, hmin⟩ := (simplerWellFounded).has_min
    {X | ∃ (β : Type) (D : CappedScheme β), (⟨D.Shat, D.iH⟩ : Σ X : Type, TopologicalSpace X) = X ∧ D.χ.IsBad}
    ⟨_, α, ⟨S, Shat, cap, χ⟩, rfl, hbad⟩
  subst hX₀
  have hS1 : ∀ (Z : Type) [TopologicalSpace Z], Nonempty (Z ≃ₜ D₀.Shat) → ConditionS1 Z := by
    rintro Z _ ⟨e⟩ S' Shat' _ _ β χ' ⟨cap'⟩ hsimp hb
    exact hmin ⟨Shat', _⟩ ⟨β, ⟨S', Shat', cap', χ'⟩, rfl, hb⟩ (IsSimplerThan.of_homeo hsimp e)
  obtain ⟨χ₁, -, hor₁⟩ := theorem_4_2_proof (D₀.χ.liftMap.isBad hbad₀)
  let 𝒜 : Set (CappedScheme ((Option β₀ × ℕ) × Bool)) :=
    {D | Nonempty (D.Shat ≃ₜ D₀.Shat) ∧ D.χ.IsOrientedlyBad}
  have hne : 𝒜.Nonempty := ⟨⟨_, _, D₀.cap, χ₁⟩, ⟨Homeomorph.refl _⟩, hor₁⟩
  have hwf : WellFounded (Prod.Lex (fun a b : WQOKey ((Option β₀ × ℕ) × Bool) ↦ a < b)
      (fun a b : WQOKey ((Option β₀ × ℕ) × Bool) ↦ a < b)) :=
    WellFounded.prod_lex wellFounded_lt wellFounded_lt
  obtain ⟨_, ⟨D₁, hD₁, rfl⟩, hmin₁⟩ := hwf.has_min (CappedScheme.key '' 𝒜) (hne.image _)
  let 𝒜₁ : Set (CappedScheme ((Option β₀ × ℕ) × Bool)) :=
    {D | D ∈ 𝒜 ∧ D.χ.Ω2 = D₁.χ.Ω2 ∧ D.χ.Ω3 = D₁.χ.Ω3}
  have hS2 : ∀ D ∈ 𝒜₁, ConditionS2 D.χ D.cap := by
    rintro D ⟨hD, h2, h3⟩ S' Shat' _ _ χ' ⟨cap'⟩ ⟨e⟩ h3' h2' hstrict hb
    rw [h3] at h3' hstrict
    rw [h2] at h2' hstrict
    obtain ⟨e₀⟩ := hD.1
    refine hmin₁ _ ⟨⟨S', Shat', cap', χ'⟩, ⟨⟨e.trans e₀⟩, hb⟩, rfl⟩ ?_
    by_cases hE : χ'.Ω3.E = D₁.χ.Ω3.E
    · have hk : (⟨χ'.Ω3.norm, QuasiOrder.norm_isWQO χ'.isWQO_3⟩ : WQOKey _) =
          ⟨D₁.χ.Ω3.norm, QuasiOrder.norm_isWQO D₁.χ.isWQO_3⟩ := Subtype.ext (h3'.norm_eq hE)
      have hs2 := hstrict.resolve_left fun h ↦ h.2 hE
      simp only [CappedScheme.key]
      rw [hk]
      exact Prod.Lex.right _ (WQOKey.lt_iff.2 ⟨h2'.norm, hs2.2⟩)
    · exact Prod.Lex.left _ _ (WQOKey.lt_iff.2 ⟨h3'.norm, hE⟩)
  have hne₁ : 𝒜₁.Nonempty := ⟨D₁, hD₁, rfl, rfl⟩
  obtain ⟨_, ⟨D₂, hD₂, rfl⟩, hmin₂⟩ := wellFounded_lt.has_min
    ((fun D : CappedScheme ((Option β₀ × ℕ) × Bool) ↦ numCuffs D.S) '' 𝒜₁) (hne₁.image _)
  let 𝒜₂ : Set (CappedScheme ((Option β₀ × ℕ) × Bool)) := {D | D ∈ 𝒜₁ ∧ numCuffs D.S = numCuffs D₂.S}
  have hS3 : ∀ D ∈ 𝒜₂, ConditionS3 D.χ D.cap := by
    rintro D ⟨⟨hD, h2, h3⟩, hc⟩ S' Shat' _ _ χ' ⟨cap'⟩ ⟨e⟩ h2' h3' hlt hb
    obtain ⟨e₀⟩ := hD.1
    exact hmin₂ _ ⟨⟨S', Shat', cap', χ'⟩, ⟨⟨⟨e.trans e₀⟩, hb⟩, h2'.trans h2, h3'.trans h3⟩, rfl⟩
      (by simpa [hc] using hlt)
  have hstep : ∃ D ∈ 𝒜₂, ∀ D' ∈ 𝒜₂, ¬ D'.χ.IsRefinement D.χ := by
    by_contra hno
    push Not at hno
    choose! next hnext hrefn using hno
    have hD₂' : D₂ ∈ 𝒜₂ := ⟨hD₂, rfl⟩
    let g : ℕ → CappedScheme ((Option β₀ × ℕ) × Bool) := fun n ↦ next^[n] D₂
    have hg : ∀ n, g n ∈ 𝒜₂ := by
      intro n
      induction n with
      | zero => exact hD₂'
      | succ n ih =>
        change next^[n + 1] D₂ ∈ 𝒜₂
        rw [iterate_succ_apply']
        exact hnext _ ih
    refine theorem_4_4_proof (fun n ↦ (g n).S) (fun n ↦ (g n).χ) fun n ↦ ?_
    have := hrefn _ (hg n)
    change (next^[n + 1] D₂).χ.IsRefinement (g n).χ
    rw [iterate_succ_apply']
    exact this
  obtain ⟨D₃, hD₃, hno⟩ := hstep
  have hS4 : ConditionS4 D₃.χ := by
    intro S' _ χ' hrefn hb
    obtain ⟨⟨e⟩, h2, h3, -⟩ := id hrefn
    obtain ⟨⟨⟨⟨e₀⟩, -⟩, h2₃, h3₃⟩, hc⟩ := hD₃
    exact hno ⟨S', _, D₃.cap.ofHomeo e, χ'⟩
      ⟨⟨⟨⟨e₀⟩, hb⟩, h2.trans h2₃, h3.trans h3₃⟩, (numCuffs_eq e).trans hc⟩ hrefn
  obtain ⟨e₃⟩ := hD₃.1.1.1
  exact theorem_4_1_proof D₃.S D₃.Shat _ D₃.cap D₃.χ (hS1 _ ⟨e₃⟩) (hS2 D₃ hD₃.1) (hS3 D₃ hD₃) hS4 hD₃.1.1.2
theorem theorem_2_1_proof
    (S : Type) [TopologicalSpace S] {Ω : Type} [Preorder Ω] (hS : IsSurface S)
    (hc : ConnectedSpace S) (hwqo : WellQuasiOrderedLE Ω) (Γ : ℕ → Painting S)
    (φ : ℕ → Set S → Ω) (h3 : ∀ i, (Γ i).IsInternallyThreeConnected) :
    ∃ i j, i < j ∧ ∃ (σv : S → Set S) (σe : Set S → Set S),
      IsLinearInflation (Γ i) (Γ j) σv σe ∧ ∀ e ∈ (Γ i).E, φ i e ≤ φ j (σe e) := by
  classical
  obtain ⟨Φ, hΦ⟩ := theorem21Topology_u S hS hc
  choose h Γ' s T using fun i ↦ hΦ (Γ i) (h3 i)
  obtain ⟨Shat, _, ⟨cap⟩⟩ := exists_cappedSurface _ S hS hc rfl
  let x₀ : Ω := φ 0 ∅
  have hshfin : Φ.shortSides.Finite := Φ.finite_sides.subset fun _ h ↦ h.1
  haveI : Finite Φ.shortSides := hshfin.to_subtype
  choose e he hEt using fun i (t : Φ.shortSides) ↦ (T i).short t.1 t.2
  let L : ℕ → Φ.shortSides → Ω × Prop := fun i t ↦
    (φ i (e i t), ((Γ' i).γ t.1 = ((Γ i).γ (e i t)).map (h i)))
  let r : Ω × Prop → Ω × Prop → Prop := fun a b ↦ a.1 ≤ b.1 ∧ (a.2 ↔ b.2)
  have hr : WellQuasiOrdered r := by
    have h₁ := (wellQuasiOrdered_le (α := Ω)).prod
      (Finite.wellQuasiOrdered (fun a b : Prop ↦ a ↔ b))
    exact h₁
  haveI : IsPreorder (Ω × Prop) r :=
    { refl := fun a ↦ ⟨le_rfl, Iff.rfl⟩
      trans := fun a b c h₁ h₂ ↦ ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩ }
  have hpi : WellQuasiOrdered fun a b : Φ.shortSides → Ω × Prop ↦ ∀ t, r (a t) (b t) :=
    WellQuasiOrdered.pi fun _ ↦ hr
  haveI : IsPreorder (Φ.shortSides → Ω × Prop) (fun a b ↦ ∀ t, r (a t) (b t)) :=
    { refl := fun a t ↦ ⟨le_rfl, Iff.rfl⟩
      trans := fun a b c h₁ h₂ t ↦ ⟨(h₁ t).1.trans (h₂ t).1, (h₁ t).2.trans (h₂ t).2⟩ }
  obtain ⟨g, hg⟩ := hpi.exists_monotone_subseq L
  have hnotbad := theorem_3_1_proof cap (thinScheme hS hc Φ x₀)
  have hgood : ¬ IsBadSequence (thinScheme hS hc Φ x₀)
      fun n ↦ thinPainting (T (g n)) hS hc (φ (g n)) x₀ := fun hb ↦ hnotbad ⟨_, hb⟩
  rw [IsBadSequence] at hgood
  push Not at hgood
  obtain ⟨n, m, hnm, σv', σe', hσ⟩ := hgood
  have hunique : ∀ i (t : Φ.shortSides) e', e' ∈ (Γ i).E → h i '' e' = t.1 → e' = e i t :=
    fun i t e' _ he' ↦ image_injective.2 (h i).injective (he'.trans (hEt i t).symm)
  obtain ⟨σv, σe, hlin, hle⟩ := exists_pull hS hc (T (g n)) (T (g m)) (fun t ht e₁ he₁ e₂ he₂ h₁ h₂ ↦ by
    have hu₁ := hunique (g n) ⟨t, ht⟩ e₁ he₁ h₁
    have hu₂ := hunique (g m) ⟨t, ht⟩ e₂ he₂ h₂
    have := hg n m hnm.le ⟨t, ht⟩
    rw [hu₁, hu₂]
    exact this) hσ
  exact ⟨g n, g m, g.strictMono hnm, σv, σe, hlin, hle⟩
theorem gm19Theorem21
     : GM20.GM19Theorem21Statement := by
  intro S _ Ω _ hS hc hwqo Γ φ h3
  exact theorem_2_1_proof S hS hc hwqo Γ φ h3
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface

theorem gm19Theorem21'  :
    GM20.GM19Theorem21Statement :=
  gm19Theorem21
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19

theorem gm19_main : GM20.GM19Theorem21Statement := gm19Theorem21'
end GraphMinor.GM19
end
end

end

section
variable [sf : SurfaceFacts] [ep : BoundaryInput] [arc : ArcFacts]
open Set Topology OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1
open Graph Function OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
open GraphMinor GraphMinor.Surface

theorem cellsOn_eq (S : Type) [TopologicalSpace S] :
    (cellsOn S).exists.choose = fun U V => arcComponentsIn (U \ V) := by
  funext U V
  exact Set.ext ((cellsOn S).exists.choose_spec U V)

section Maps
variable {S : Type} [TopologicalSpace S]

theorem readDrawing (U V : Set S) :
    (drawingSets S).choose U V ↔ ∃ H : Drawing S, H.U = U ∧ H.V = V := by
  rw [(drawingSets S).choose_spec,cellsOn_eq]
  constructor
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨⟨U,V,a,b,c,d,e⟩,rfl,rfl⟩
  · rintro ⟨H,rfl,rfl⟩
    exact ⟨H.V_subset_U,H.isClosed_U,H.finite_V,H.finite_edges,H.edge_cond⟩


end Maps
open Set Topology OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1
open Graph Function OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
open Set Topology OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1
open Graph Function OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
section Distances
variable {S : Type} [TopologicalSpace S] [T2Space S]

theorem readWalkData (H : Drawing S) (a b : S) (L : List S) (F : List (Set S)) :
    (walkData S).choose H.U H.V a b L F ↔
    ∃ W : GraphMinor.Surface.GraphWalk H.toGraph a b, W.support = L ∧ W.edges = F := by
  rw [(walkData S).choose_spec,cellsOn_eq]
  constructor
  · intro h
    exact h (fun x y l f => ∃ W : GraphMinor.Surface.GraphWalk H.toGraph x y,
      W.support = l ∧ W.edges = f)
      (fun _ hv => ⟨.nil hv,rfl,rfl⟩)
      (fun u v w e l f he hh => by obtain ⟨p,rfl,rfl⟩ := hh; exact ⟨.cons he p,rfl,rfl⟩)
  · rintro ⟨w,rfl,rfl⟩ r nil cons
    induction w with
    | nil h => exact nil _ h
    | cons h w ih => exact cons _ _ _ _ _ _ h ih

theorem readCycle (H : Drawing S) : (drawnCycles S).choose H.U H.V ↔ H.IsCircuit := by
  rw [(drawnCycles S).choose_spec]
  simp only [cellsOn_eq]
  constructor
  · rintro ⟨u,L,F,h,a,b,c,d,e⟩
    obtain ⟨W,rfl,rfl⟩ := (readWalkData H u u L F).mp h
    exact ⟨u,W,⟨a,b⟩,c,d,e⟩
  · rintro ⟨u,W,⟨a,b⟩,c,d,e⟩
    exact ⟨u,W.support,W.edges,(readWalkData H _ _ _ _).mpr ⟨W,rfl,rfl⟩,a,b,c,d,e⟩

end Distances
theorem readPaint (S : Type) [TopologicalSpace S] (U V : Set S) (γ : Set S → List S) :
    (admissiblePainting S).exists.choose U V γ ↔
    ∃ G : GM19.Painting S, G.U = U ∧ G.V = V ∧ G.γ = γ ∧ G.IsInternallyThreeConnected := by
  rw [(admissiblePainting S).exists.choose_spec, cellsOn_eq]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,j⟩
    exact ⟨⟨U,V,γ,a,b,c,d,e,f,g,h,i⟩, rfl, rfl, rfl, j⟩
  · rintro ⟨G,rfl,rfl,rfl,h⟩
    exact ⟨G.isClosed_U,G.V_subset,G.finite_V,G.bd_subset,G.finite_edges,G.edge_shape,
      G.γ_nodup,G.γ_set,G.border_edge,h⟩

theorem readInflation (S : Type) [TopologicalSpace S] (G H : GM19.Painting S)
    (f : S → Set S) (g : Set S → Set S) :
    (linearInflations S).exists.choose G.U G.V G.γ H.U H.V H.γ f g ↔
    GM19.IsLinearInflation G H f g := by
  rw [(linearInflations S).exists.choose_spec, cellsOn_eq]
  constructor
  · rintro ⟨a,b,c,d,e,p,q,r,x,y,z⟩
    exact ⟨⟨a,b,c,d,e,p,q,r⟩,x,y,z⟩
  · intro h
    exact ⟨h.edge_mem,h.edge_size,h.edge_injOn,h.vertex_nonempty,h.vertex_subset,
      h.vertex_connected,h.vertex_disjoint,h.ends,h.borders_iff,h.border_edge,h.orientation⟩

open GraphMinor.GM19
section Signs
variable {S : Type} [TopologicalSpace S]
theorem readFrame (V : Set S) (γ : Set S → List S) (l : Set S → Prop) :
    (markedFrame S).choose V γ l ↔ ∃ Φ : Frame S, Φ.V = V ∧ Φ.γ = γ ∧ Φ.isLong = l := by
  rw [(markedFrame S).choose_spec,cellsOn_eq]
  constructor
  · rintro ⟨a,b,c,d,e,f,g⟩
    exact ⟨⟨V,γ,l,a,b,c,d,e,f,g⟩,rfl,rfl,rfl⟩
  · rintro ⟨Φ,rfl,rfl,rfl⟩
    exact ⟨Φ.V_subset,Φ.finite_V,Φ.finite_sides,Φ.side_shape,Φ.γ_nodup,Φ.γ_set,Φ.long_disjoint⟩

theorem readSign (p : Set S → S → S → S → Prop) :
    (coherentSign S).choose p ↔ ∃ ω : SurfaceOrientation S, ω.pos = p := by
  rw [(coherentSign S).choose_spec]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨⟨p,a,b⟩,rfl⟩
  · rintro ⟨ω,rfl⟩
    exact ⟨ω.isDirection,ω.agree⟩
end Signs

set_option maxHeartbeats 2300000 in
theorem readFeature : featureCover.choose ↔ Theorem52Statement := by
  rw [featureCover.choose_spec]
  constructor
  · intro h S top t2 hs hc Φ n
    obtain ⟨A,ha,w⟩ := h S hs hc Φ.V Φ.γ Φ.isLong ((readFrame _ _ _).mpr ⟨Φ,rfl,rfl,rfl⟩) n
    let code := fun K : GraphMinor.Surface.Drawing S => (K.U,K.V)
    have inj : Injective code := by
      rintro ⟨_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_⟩ h
      simp only [code,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      rfl
    refine ⟨code ⁻¹' A,ha.preimage inj.injOn,?_⟩
    intro K hK hk
    simp only [cellsOn_eq] at w
    obtain ⟨⟨U,V⟩,m,q,f,v,e,p,u,b⟩ := w K.U K.V ((readDrawing _ _).mpr ⟨K,rfl,rfl⟩)
      hK.no_border_edges hK.no_isolated_vertices (fun s a b => hK.disjoint_short_sides s ⟨a,b⟩) hk
    obtain ⟨J,rfl,rfl⟩ := (readDrawing U V).mp q
    exact ⟨J,m,f,⟨v,e,fun ω => p ω.pos ((readSign _).mpr ⟨ω,rfl⟩)⟩,u,b⟩
  · intro h S top t2 P F B D E hs hc V γ l a n
    obtain ⟨Φ,rfl,rfl,rfl⟩ := (readFrame _ _ _).mp a
    obtain ⟨A,ha,w⟩ := h S hs hc Φ n
    refine ⟨(fun K : GraphMinor.Surface.Drawing S => (K.U,K.V)) '' A,ha.image _,?_⟩
    dsimp only [E]
    simp only [cellsOn_eq]
    intro U W k x y z r
    obtain ⟨K,rfl,rfl⟩ := (readDrawing _ _).mp k
    obtain ⟨J,j,f,b,c,d⟩ := w K ⟨x,y,fun s m => z s m.1 m.2⟩ r
    refine ⟨(J.U,J.V),⟨J,j,rfl⟩,(readDrawing _ _).mpr ⟨J,rfl,rfl⟩,f,b.fix_V,b.preserve_sides,?_,c,d⟩
    intro p h
    obtain ⟨ω,rfl⟩ := (readSign _).mp h
    exact b.preserves_orientation ω
open GraphMinor.GM19
section Radial
variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T]

theorem readFitting (F : Frame S) (P : GraphMinor.GM19.Painting S) (h : P.IsInternallyThreeConnected) :
    (fitting S).choose F.V F.γ F.isLong P.U P.V P.γ ↔ P.Fits F := by
  rw [(fitting S).choose_spec,cellsOn_eq]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,h,d⟩,fun q => ⟨q.V_subset,q.short_sides,q.border_dir,q.size_three_region⟩⟩

theorem readFilled (j : S → T) (D : Set S → Set T) :
    (filledCuffs S T).choose j D ↔ ∃ cap : IsCappedSurface S T, cap.emb = j ∧ cap.cuffDisc = D := by
  rw [(filledCuffs S T).choose_spec]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h⟩
    exact ⟨⟨a,b,c,j,d,D,e,f,g,h⟩,rfl,rfl⟩
  · rintro ⟨c,rfl,rfl⟩
    exact ⟨c.isSurface,c.connected,c.bd_empty,c.isEmbedding,c.cuffDisc_closedDisc,c.cuffDisc_bd,
      c.cuffDisc_disjoint,c.compl_eq⟩

theorem readSpoke (U V : Set T) (G : GraphMinor.Surface.Drawing T) :
    (preRadial T).choose U V G.U G.V ↔ @IsPreRadial T _ U V G := by
  rw [(preRadial T).choose_spec,cellsOn_eq]
  simp only [IsPreRadial,compl_eq_univ_diff,componentsIn]
  rfl

theorem readGrid (cap : IsCappedSurface S T) (P : GraphMinor.GM19.Painting S) (M N : Set T) :
    (radialGrid T).choose (cap.emb '' P.U) (cap.emb '' P.V) M N ↔
      ∃ R : RadialDrawing cap P, R.G.U = M ∧ R.G.V = N := by
  rw [(radialGrid T).choose_spec]
  simp only [cellsOn_eq]
  constructor
  · rintro ⟨k,a,b⟩
    obtain ⟨G,rfl,rfl⟩ := (readDrawing M N).mp k
    refine ⟨⟨G,(readSpoke _ _ _).mp a,?_⟩,rfl,rfl⟩
    intro H h
    exact b H.U H.V ((readDrawing _ _).mpr ⟨H,rfl,rfl⟩) ((readSpoke _ _ _).mpr h)
  · rintro ⟨R,rfl,rfl⟩
    refine ⟨(readDrawing _ _).mpr ⟨R.G,rfl,rfl⟩,(readSpoke _ _ _).mpr R.isPreRadial,?_⟩
    intro X Y z
    obtain ⟨H,rfl,rfl⟩ := (readDrawing X Y).mp z
    exact fun h => R.maximal H ((readSpoke _ _ _).mp h)

theorem readOrder [T2Space T] {cap : IsCappedSurface S T} {P : GraphMinor.GM19.Painting S} (R : RadialDrawing cap P) :
    (radialOrder T).choose R.G.U R.G.V = GraphMinor.GM19.Painting.rep R := by
  rw [(radialOrder T).choose_spec]
  simp only [cellsOn_eq]
  apply congrArg sInf
  apply Set.ext
  intro n
  constructor
  · rintro ⟨X,Y,a,⟨b,c⟩,d,e⟩
    obtain ⟨G,rfl,rfl⟩ := (readDrawing X Y).mp a
    exact ⟨G,⟨b,(readCycle G).mp c⟩,d,e⟩
  · rintro ⟨G,⟨b,c⟩,d,e⟩
    exact ⟨G.U,G.V,(readDrawing _ _).mpr ⟨G,rfl,rfl⟩,⟨b,(readCycle G).mpr c⟩,d,e⟩

theorem readRespect (F : Frame S) (P : GraphMinor.GM19.Painting S) (g : Set S → Set S) :
    (frameRespect S).choose F.V P.U P.V g ↔ RespectsFrame F P g := by
  rw [(frameRespect S).choose_spec,cellsOn_eq]
  rfl

theorem readPlain (G H : GraphMinor.GM19.Painting S) (f : S → Set S) (g : Set S → Set S) :
    (plainInflations S).choose G.U G.V G.γ H.U H.V H.γ f g ↔ IsInflation G H f g := by
  rw [(plainInflations S).choose_spec,cellsOn_eq]
  exact ⟨fun ⟨a,b,c,d,e,p,q,r⟩ => ⟨a,b,c,d,e,p,q,r⟩,fun h =>
    ⟨h.edge_mem,h.edge_size,h.edge_injOn,h.vertex_nonempty,h.vertex_subset,
      h.vertex_connected,h.vertex_disjoint,h.ends⟩⟩
end Radial

section Colour
variable {S T B : Type} [TopologicalSpace S] [TopologicalSpace T]
def palette (R : QuasiOrder B) := (R.E,R.le)
def scheme (c : ColourScheme S B) :=
  (c.Φ.V,c.Φ.γ,c.Φ.isLong,palette c.Ω2,palette c.Ω3,(fun s => palette (c.ΩS s)),c.shortElem)
def labelCode {c : ColourScheme S B} (P : ColouredPainting c) := (P.Γ.U,P.Γ.V,P.Γ.γ,P.φ)

theorem readPalette (r : Set B × (B → B → Prop)) :
    (orderedPalette B).choose r ↔ ∃ R : QuasiOrder B, r = palette R := by
  rw [(orderedPalette B).choose_spec]
  constructor
  · exact fun ⟨a,b⟩ => ⟨⟨r.1,r.2,a,b⟩,rfl⟩
  · rintro ⟨R,rfl⟩
    exact ⟨R.refl,R.trans⟩

theorem paletteInj : Injective (@palette B) := by
  rintro ⟨x,y,_,_⟩ ⟨a,b,_,_⟩ h
  simp only [palette,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩
  rfl

theorem readGood (R : QuasiOrder B) : (goodPalette B).choose (palette R) ↔ R.IsWQO := by
  rw [(goodPalette B).choose_spec]
  rfl

set_option maxHeartbeats 1600000 in
theorem readScheme (c : Set S × (Set S → List S) × (Set S → Prop) ×
    (Set B × (B → B → Prop)) × (Set B × (B → B → Prop)) ×
    (Set S → Set B × (B → B → Prop)) × (Set S → B)) :
    (colourData S B).choose c ↔ ∃ χ : ColourScheme S B, c = scheme χ := by
  rw [(colourData S B).choose_spec]
  simp only [cellsOn_eq]
  constructor
  · rcases c with ⟨V,γ,l,A,B',W,t⟩
    rintro ⟨a,b,f,r,s,u,h,k,p,z⟩
    obtain ⟨F,rfl,rfl,rfl⟩ := (readFrame V γ l).mp f
    obtain ⟨R,rfl⟩ := (readPalette A).mp r
    obtain ⟨J,rfl⟩ := (readPalette B').mp s
    choose D e using fun x => (readPalette (W x)).mp (u x)
    have : W = (fun x => palette (D x)) := funext e
    subst W
    exact ⟨⟨a,b,F,R,J,D,t,(readGood _).mp h,(readGood _).mp k,
      fun x hx => (readGood _).mp (p x hx),z⟩,rfl⟩
  · rintro ⟨χ,rfl⟩
    exact ⟨χ.isSurface,χ.connected,(readFrame _ _ _).mpr ⟨χ.Φ,rfl,rfl,rfl⟩,
      (readPalette _).mpr ⟨χ.Ω2,rfl⟩,(readPalette _).mpr ⟨χ.Ω3,rfl⟩,
      fun s => (readPalette _).mpr ⟨χ.ΩS s,rfl⟩,(readGood _).mpr χ.isWQO_2,
      (readGood _).mpr χ.isWQO_3,fun s hs => (readGood _).mpr (χ.isWQO_S s hs),χ.short_singleton⟩

theorem readLabel (χ : ColourScheme S B) (p : Set S × Set S × (Set S → List S) × (Set S → B)) :
    (labelledData S B).choose (scheme χ) p ↔ ∃ P : ColouredPainting χ, p = labelCode P := by
  rw [(labelledData S B).choose_spec]
  simp only [cellsOn_eq]
  constructor
  · rcases p with ⟨U,V,γ,φ⟩
    rintro ⟨h,a,b,c,d⟩
    obtain ⟨G,rfl,rfl,rfl,k⟩ := (readPaint S U V γ).mp h
    exact ⟨⟨G,φ,(readFitting χ.Φ G k).mp a,b,c,d⟩,rfl⟩
  · rintro ⟨P,rfl⟩
    exact ⟨(readPaint S _ _ _).mpr ⟨P.Γ,rfl,rfl,rfl,P.fits.internally_three_connected⟩,
      (readFitting _ _ P.fits.internally_three_connected).mpr P.fits,
      P.internal_2_mem,P.internal_3_mem,P.border_mem⟩

variable {χ : ColourScheme S B}

theorem readPaintedExpansion (P R : ColouredPainting χ) (f : S → Set S) (g : Set S → Set S) :
    (colourExpansion S B).choose (scheme χ) (labelCode P) (labelCode R) f g ↔
      IsColouredInflation χ P R f g := by
  rw [(colourExpansion S B).choose_spec]
  simp only [cellsOn_eq]
  exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨(readPlain P.Γ R.Γ f g).mp a,(readRespect χ.Φ P.Γ g).mp b,c,d,e⟩,
    fun h => ⟨(readPlain P.Γ R.Γ f g).mpr h.isInflation,(readRespect χ.Φ P.Γ g).mpr h.respects,
      h.le_internal_2,h.le_internal_3,h.le_border⟩⟩

theorem readBad (P : ℕ → ColouredPainting χ) :
    (badPaintings S B).choose (scheme χ) (fun i => labelCode (P i)) ↔ IsBadSequence χ P := by
  rw [(badPaintings S B).choose_spec]
  constructor
  · rintro h i j hij ⟨f,g,k⟩
    exact h i j hij ⟨f,g,(readPaintedExpansion _ _ _ _).mpr k.toIsColouredInflation,
      (readInflation S _ _ _ _).mpr k.isLinear⟩
  · rintro h i j hij ⟨f,g,k,l⟩
    exact h i j hij ⟨f,g,(readPaintedExpansion (P i) (P j) _ _).mp k,
      (readInflation S (P i).Γ (P j).Γ _ _).mp l⟩

theorem readSigns (P : ℕ → ColouredPainting χ) :
    (alignedSigns S B).choose (fun i => labelCode (P i)) ↔ IsSimilarlyOriented χ P := by
  rw [(alignedSigns S B).choose_spec]
  simp only [cellsOn_eq]
  constructor
  · rintro (a|⟨p,b,h⟩)
    · exact Or.inl fun ⟨ω⟩ => a ⟨ω.pos,(readSign _).mpr ⟨ω,rfl⟩⟩
    obtain ⟨ω,rfl⟩ := (readSign _).mp b
    exact Or.inr ⟨ω,h⟩
  · rintro (a|⟨ω,h⟩)
    · exact Or.inl fun ⟨p,b⟩ => a ⟨((readSign _).mp b).choose⟩
    exact Or.inr ⟨ω.pos,(readSign _).mpr ⟨ω,rfl⟩,h⟩

theorem readList (χ : ColourScheme S B)
    (p : ℕ → Set S × Set S × (Set S → List S) × (Set S → B))
    (h : ∀ i, (labelledData S B).choose (scheme χ) (p i)) :
    ∃ P : ℕ → ColouredPainting χ, p = fun i => labelCode (P i) := by
  choose P k using fun i => (readLabel χ (p i)).mp (h i)
  exact ⟨P,funext k⟩
end Colour
section Orders
variable {S T B : Type} [TopologicalSpace S] [TopologicalSpace T]

theorem nonemptyCap (S T : Type) [TopologicalSpace S] [TopologicalSpace T] :
    (∃ j D, (filledCuffs S T).choose j D) ↔ Nonempty (IsCappedSurface S T) := by
  exact ⟨fun ⟨j,D,h⟩ => ⟨((readFilled _ _).mp h).choose⟩,
    fun ⟨c⟩ => ⟨c.emb,c.cuffDisc,(readFilled _ _).mpr ⟨c,rfl,rfl⟩⟩⟩

set_option maxHeartbeats 1400000 in
theorem readS3 (χ : ColourScheme S B) (cap : IsCappedSurface S T) :
    (fewerBorders S T B).choose (scheme χ) ↔ ConditionS3 χ cap := by
  rw [(fewerBorders S T B).choose_spec]
  constructor
  · rintro h M N u v d a b x y z ⟨P,j,k⟩
    exact h M N (scheme d) ((readScheme _).mpr ⟨d,rfl⟩) ((nonemptyCap M N).mpr a) b
      (congrArg palette x) (congrArg palette y) z ⟨fun i => labelCode (P i),
        fun i => (readLabel _ _).mpr ⟨P i,rfl⟩,(readBad P).mpr j,(readSigns P).mpr k⟩
  · rintro h M N u v r l a b x y z ⟨p,g,j,k⟩
    obtain ⟨d,rfl⟩ := (readScheme r).mp l
    obtain ⟨P,rfl⟩ := readList d p g
    exact h M N d ((nonemptyCap M N).mp a) b (paletteInj x) (paletteInj y) z
      ⟨P,(readBad P).mp j,(readSigns P).mp k⟩

theorem readPoleGap [T2Space T] {cap : IsCappedSurface S T} {P : GraphMinor.GM19.Painting S} (R : RadialDrawing cap P) :
    (poleGap S T).choose cap.emb P.U P.V R.G.U R.G.V = GraphMinor.GM19.Painting.dist R := by
  rw [(poleGap S T).choose_spec]
  simp only [cellsOn_eq]
  apply congrArg sInf
  apply Set.ext
  intro n
  constructor
  · rintro ⟨X,Y,a,b,h,u,v,w,⟨z,L,W,q,s,k,l⟩,m⟩
    obtain ⟨G,rfl,rfl⟩ := (readDrawing X Y).mp h
    obtain ⟨D,rfl,rfl⟩ := (readWalkData G a b L W).mp q
    exact ⟨G,a,b,u,v,w,⟨z,D,s,k,l⟩,m⟩
  · rintro ⟨G,a,b,u,v,w,⟨z,D,s,k,l⟩,m⟩
    exact ⟨G.U,G.V,a,b,(readDrawing _ _).mpr ⟨G,rfl,rfl⟩,u,v,w,
      ⟨z,D.support,D.edges,(readWalkData G _ _ _ _).mpr ⟨D,rfl,rfl⟩,s,k,l⟩,m⟩

theorem readGrids {cap : IsCappedSurface S T} {χ : ColourScheme S B} (P : ℕ → ColouredPainting χ)
    (M N : ℕ → Set T)
    (h : ∀ i, (radialGrid T).choose (cap.emb '' (P i).Γ.U) (cap.emb '' (P i).Γ.V) (M i) (N i)) :
    ∃ R : ∀ i, RadialDrawing cap (P i).Γ, M = (fun i => (R i).G.U) ∧ N = (fun i => (R i).G.V) := by
  choose R a b using fun i => (readGrid cap (P i).Γ _ _).mp (h i)
  exact ⟨R,(funext a).symm,(funext b).symm⟩
end Orders

set_option maxHeartbeats 1200000 in
theorem readLower (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    (lowerOrder X Y).choose ↔ IsSimplerThan X Y := by
  rw [(lowerOrder X Y).choose_spec]
  constructor
  · intro h
    exact h ModelGlue (by
      intro a b n x y
      constructor
      · intro q
        cases q with
        | handle i hi u hu x y hx hy => exact Or.inl ⟨i,hi,u,hu,hx,hy⟩
        | crosscap i hi u hu x y hx hy => exact Or.inr ⟨i,hi,u,hu,hx,hy⟩
      · rintro (⟨i,hi,u,hu,hx,hy⟩|⟨i,hi,u,hu,hx,hy⟩)
        · exact .handle i hi u hu x y hx hy
        · exact .crosscap i hi u hu x y hx hy)
  · intro hv rel h
    have e : rel = ModelGlue := by
      funext a b n x y
      apply propext
      rw [h]
      constructor
      · rintro (⟨i,hi,u,hu,hx,hy⟩|⟨i,hi,u,hu,hx,hy⟩)
        · exact .handle i hi u hu x y hx hy
        · exact .crosscap i hi u hu x y hx hy
      · intro q
        cases q with
        | handle i hi u hu x y hx hy => exact Or.inl ⟨i,hi,u,hu,hx,hy⟩
        | crosscap i hi u hu x y hx hy => exact Or.inr ⟨i,hi,u,hu,hx,hy⟩
    subst rel
    exact hv
set_option maxHeartbeats 1300000 in
theorem readS1 (T : Type) [TopologicalSpace T] :
    (smallerSurfaces T).choose ↔ ConditionS1 T := by
  rw [(smallerSurfaces T).choose_spec]
  constructor
  · rintro h M N u v B d a b ⟨P,j⟩
    exact h M N B (scheme d) ((readScheme _).mpr ⟨d,rfl⟩) ((nonemptyCap M N).mpr a)
      ((readLower N T).mpr b) ⟨fun i => labelCode (P i),
        fun i => (readLabel _ _).mpr ⟨P i,rfl⟩,(readBad P).mpr j⟩
  · rintro h M N u v B r l a b ⟨p,g,j⟩
    obtain ⟨d,rfl⟩ := (readScheme r).mp l
    obtain ⟨P,rfl⟩ := readList d p g
    exact h M N B d ((nonemptyCap M N).mp a) ((readLower N T).mp b) ⟨P,(readBad P).mp j⟩

set_option maxHeartbeats 2800000 in
theorem readPoleGrowth : poleGrowth.choose ↔ Theorem54Statement := by
  rw [poleGrowth.choose_spec]
  constructor
  · intro h S T s s2 t t2 B bi cap χ s3 P a b R n
    obtain ⟨k,l⟩ := h S T B cap.emb cap.cuffDisc (scheme χ) ((readFilled _ _).mpr ⟨cap,rfl,rfl⟩)
      ((readScheme _).mpr ⟨χ,rfl⟩) ((readS3 χ cap).mpr s3) (fun i => labelCode (P i))
      (fun i => (readLabel _ _).mpr ⟨P i,rfl⟩) ((readBad P).mpr a) ((readSigns P).mpr b)
      (fun i => (R i).G.U) (fun i => (R i).G.V) (fun i => (readGrid cap (P i).Γ _ _).mpr ⟨R i,rfl,rfl⟩) n
    exact ⟨k,fun i hi => (l i hi).trans_eq (readPoleGap (R i))⟩
  · intro h S T s s2 t t2 B bi j D c z y s3 p q a b M N r n
    obtain ⟨cap,rfl,rfl⟩ := (readFilled j D).mp z
    obtain ⟨χ,rfl⟩ := (readScheme c).mp y
    obtain ⟨P,rfl⟩ := readList χ p q
    obtain ⟨R,rfl,rfl⟩ := readGrids (cap := cap) P M N r
    obtain ⟨k,l⟩ := h S T B cap χ ((readS3 χ cap).mp s3) P ((readBad P).mp a) ((readSigns P).mp b) R n
    exact ⟨k,fun i hi => (l i hi).trans_eq (readPoleGap (R i)).symm⟩

set_option maxHeartbeats 2800000 in
theorem readOrderGrowth : orderGrowth.choose ↔ Theorem55Statement := by
  rw [orderGrowth.choose_spec]
  constructor
  · intro h S T s s2 t t2 B bi cap χ s1 s3 P a b R n
    obtain ⟨k,l⟩ := h S T B cap.emb cap.cuffDisc (scheme χ) ((readFilled _ _).mpr ⟨cap,rfl,rfl⟩)
      ((readScheme _).mpr ⟨χ,rfl⟩) ((readS1 T).mpr s1) ((readS3 χ cap).mpr s3) (fun i => labelCode (P i))
      (fun i => (readLabel _ _).mpr ⟨P i,rfl⟩) ((readBad P).mpr a) ((readSigns P).mpr b)
      (fun i => (R i).G.U) (fun i => (R i).G.V) (fun i => (readGrid cap (P i).Γ _ _).mpr ⟨R i,rfl,rfl⟩) n
    exact ⟨k,fun i hi => (l i hi).trans_eq (readOrder (R i))⟩
  · intro h S T s s2 t t2 B bi j D c z y s1 s3 p q a b M N r n
    obtain ⟨cap,rfl,rfl⟩ := (readFilled j D).mp z
    obtain ⟨χ,rfl⟩ := (readScheme c).mp y
    obtain ⟨P,rfl⟩ := readList χ p q
    obtain ⟨R,rfl,rfl⟩ := readGrids (cap := cap) P M N r
    obtain ⟨k,l⟩ := h S T B cap χ ((readS1 T).mp s1) ((readS3 χ cap).mp s3) P ((readBad P).mp a) ((readSigns P).mp b) R n
    exact ⟨k,fun i hi => (l i hi).trans_eq (readOrder (R i)).symm⟩
theorem paint_equivalence : (
  ∀ (S : Type) [TopologicalSpace S] {Ω : Type} [Preorder Ω],
  (CompactSpace S ∧ T2Space S ∧ ∀ x : S, ∃ A : Set S, ∃ B : Set (EuclideanHalfSpace 2),
    IsOpen A ∧ IsOpen B ∧ x ∈ A ∧ Nonempty (A ≃ₜ B)) →
  ConnectedSpace S → WellQuasiOrderedLE Ω →
  ∀ (U V : ℕ → Set S) (γ : ℕ → Set S → List S) (φ : ℕ → Set S → Ω),
    (∀ i, (admissiblePainting S).exists.choose (U i) (V i) (γ i)) →
    ∃ i j, i < j ∧ ∃ (f : S → Set S) (g : Set S → Set S),
      (linearInflations S).exists.choose (U i) (V i) (γ i) (U j) (V j) (γ j) f g ∧
        ∀ e ∈ (cellsOn S).exists.choose (U i) (V i), φ i e ≤ φ j (g e)) ↔ GraphMinor.GM20.GM19Theorem21Statement := by
  constructor
  · intro h S top Ω ord hs hc hw G φ h3
    obtain ⟨i,j,lt,f,g,hfg,he⟩ := h S hs hc hw (fun i => (G i).U)
      (fun i => (G i).V) (fun i => (G i).γ) φ
      (fun i => (readPaint S _ _ _).mpr ⟨G i,rfl,rfl,rfl,h3 i⟩)
    rw [cellsOn_eq] at he
    exact ⟨i,j,lt,f,g,(readInflation S _ _ f g).mp hfg,he⟩
  · intro h S top Ω ord hs hc hw U V γ φ ha
    choose G hG using fun i => (readPaint S _ _ _).mp (ha i)
    obtain ⟨i,j,lt,f,g,hfg,he⟩ := h S hs hc hw G φ (fun i => (hG i).2.2.2)
    refine ⟨i,j,lt,f,g,?_⟩
    rw [← (hG i).1, ← (hG i).2.1, ← (hG i).2.2.1, ← (hG j).1, ← (hG j).2.1, ← (hG j).2.2.1]
    refine ⟨(readInflation S _ _ f g).mpr hfg,?_⟩
    rw [cellsOn_eq]
    exact he


set_option maxHeartbeats 3000000 in
theorem readTurn : turnLinear.choose ↔ Theorem62Statement := by
  rw [turnLinear.choose_spec]
  constructor
  · intro h S T s s2 t t2 cap hs
    obtain ⟨n,z⟩ := h S T cap.emb cap.cuffDisc ((readFilled _ _).mpr ⟨cap,rfl,rfl⟩) hs
    refine ⟨n,?_⟩
    intro F G H R a b l f g i j
    obtain ⟨f',h',u⟩ := z F.V F.γ F.isLong G.U G.V G.γ H.U H.V H.γ R.G.U R.G.V
      ((readFrame _ _ _).mpr ⟨F,rfl,rfl,rfl⟩)
      ((readPaint S _ _ _).mpr ⟨G,rfl,rfl,rfl,a.internally_three_connected⟩)
      ((readPaint S _ _ _).mpr ⟨H,rfl,rfl,rfl,b.internally_three_connected⟩)
      ((readGrid cap G _ _).mpr ⟨R,rfl,rfl⟩)
      ((readFitting _ _ a.internally_three_connected).mpr a) ((readFitting _ _ b.internally_three_connected).mpr b)
      (by rw [readOrder R];exact l) f g ((readPlain _ _ _ _).mpr i) ((readRespect _ _ _).mpr j)
    exact ⟨f',(readInflation S G H f' g).mp h',u⟩
  · intro h S T s s2 t t2 j D d hs
    obtain ⟨cap,rfl,rfl⟩ := (readFilled j D).mp d
    obtain ⟨n,z⟩ := h S T cap hs
    refine ⟨n,?_⟩
    intro A δ l U V γ W X μ M N w p q r a b k f g i y
    obtain ⟨F,rfl,rfl,rfl⟩ := (readFrame _ _ _).mp w
    obtain ⟨G,rfl,rfl,rfl,hG⟩ := (readPaint S _ _ _).mp p
    obtain ⟨H,rfl,rfl,rfl,hH⟩ := (readPaint S _ _ _).mp q
    obtain ⟨R,rfl,rfl⟩ := (readGrid cap G _ _).mp r
    rw [readOrder R] at k
    obtain ⟨f',h',u⟩ := z F G H R ((readFitting F G hG).mp a) ((readFitting F H hH).mp b)
      k f g ((readPlain G H f g).mp i) ((readRespect F G g).mp y)
    exact ⟨f',(readInflation S G H f' g).mpr h',u⟩
open Set Topology OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1
open Graph Function OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
open GraphMinor GraphMinor.GM10

variable {α β : Type}

abbrev Rows (α β : Type) := ↥(finiteIncidences α β).exists.choose

noncomputable def incidCode (α β : Type) : Hypergraph α β ≃ Rows α β where
  toFun G := ⟨(G.vertexSet,G.edgeSet,G.Inc), ((finiteIncidences α β).exists.choose_spec _ _ _).mpr
    ⟨G.vertex_mem_of_inc,G.edge_mem_of_inc,G.vertexSet_finite,G.edgeSet_finite⟩⟩
  invFun X :=
    let h := ((finiteIncidences α β).exists.choose_spec X.1.1 X.1.2.1 X.1.2.2).mp X.property
    ⟨X.1.1,X.1.2.1,X.1.2.2,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem readSep (G A B : Hypergraph α β) :
    let c := incidCode α β
    (separationsOn α β).exists.choose (c G) (c A) (c B) ↔ G.IsSeparation A B := by
  intro c
  have hh (X Y : Hypergraph α β) : (c X).val = (c Y).val ↔ X = Y :=
    Subtype.val_injective.eq_iff.trans c.injective.eq_iff
  rw [(separationsOn α β).exists.choose_spec]
  constructor
  · rintro ⟨⟨a,b,d⟩,⟨e,f,g⟩,h,i⟩
    exact ⟨⟨a,b,d⟩,⟨e,f,g⟩,(hh (A ∪ B) G).mp h,i⟩
  · rintro ⟨⟨a,b,d⟩,⟨e,f,g⟩,h,i⟩
    exact ⟨⟨a,b,d⟩,⟨e,f,g⟩,(hh (A ∪ B) G).mpr h,i⟩

noncomputable def pairCode (α β : Type) :
    Set (Hypergraph α β × Hypergraph α β) ≃ Set (Rows α β × Rows α β) where
  toFun T := {p | ((incidCode α β).symm p.1,(incidCode α β).symm p.2) ∈ T}
  invFun T := {p | (incidCode α β p.1,incidCode α β p.2) ∈ T}
  left_inv _ := rfl
  right_inv _ := rfl

theorem readTangle (G : Hypergraph α β) (k : ℕ) (T : Set (Hypergraph α β × Hypergraph α β)) :
    (tanglesOn α β).exists.choose (incidCode α β G) k (pairCode α β T) ↔ IsTangle G k T := by
  let c := incidCode α β
  have hn (A B : Hypergraph α β) : (c A).val ≠ (c B).val ↔ A ≠ B :=
    not_congr (Subtype.val_injective.eq_iff.trans c.injective.eq_iff)
  rw [(tanglesOn α β).exists.choose_spec]
  constructor
  · rintro ⟨a,b,d,e,f,g⟩
    exact ⟨a, fun A B h => (readSep G A B).mp (b (c A) (c B) h),
      fun A B h => d (c A) (c B) h,
      fun A B h l => e (c A) (c B) ((readSep G A B).mpr h) l,
      fun A B C D E F h i j => (hn (A ∪ C ∪ E) G).mp (f (c A) (c B) (c C) (c D) (c E) (c F) h i j),
      fun A B h => g (c A) (c B) h⟩
  · intro h
    exact ⟨h.one_le, fun A B e => (readSep G (c.symm A) (c.symm B)).mpr (h.isSeparation e),
      fun _ _ e => h.order_lt e,
      fun A B e => h.axiom1 ((readSep G (c.symm A) (c.symm B)).mp e),
      fun A B C D E F t u v => (hn (c.symm A ∪ c.symm C ∪ c.symm E) G).mpr (h.axiom2 t u v),
      fun _ _ e => h.axiom3 e⟩

open GraphMinor.GM19
section Ranks
variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
  {cap : IsCappedSurface S T} {P : GraphMinor.GM19.Painting S} {R : RadialDrawing cap P}

theorem readWeights (R : RadialDrawing cap P) (x : Set T → ℝ) (y : S → ℝ) :
    (tieWeights S T).choose cap.emb P.V R.G.U R.G.V x y ↔
      ∃ w : TieBreaker R, w.wtE = x ∧ w.wtV = y := by
  rw [(tieWeights S T).choose_spec,cellsOn_eq]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨⟨x,y,a,b,c,d⟩,rfl,rfl⟩,fun ⟨w,hx,hy⟩ => hx ▸ hy ▸
    ⟨w.wtE_pos,w.wtV_pos,w.rationally_independent,w.cuff_lt_internal⟩⟩

noncomputable def score (w : TieBreaker R) :=
  (cutsWeight S T).choose cap.emb P.U P.V R.G.U R.G.V w.wtE w.wtV

theorem score_eq (w : TieBreaker R) (A B : Hypergraph S (Set S)) :
    score w A.vertexSet A.edgeSet B.vertexSet B.edgeSet = w.lambdaOrder (A,B) := by
  unfold score
  rw [(cutsWeight S T).choose_spec]
  simp only [cellsOn_eq]
  rfl

end Ranks
open GraphMinor.GM19 GraphMinor.Hypergraph
section Locations
variable {S T B : Type} [TopologicalSpace S] [TopologicalSpace T]
  {P : GraphMinor.GM19.Painting S} {χ : ColourScheme S B}

abbrev Row37 (S : Type) := Rows S (Set S)
abbrev Path37 (S : Type) := Row37 S × Row37 S × List S
abbrev Pl37 (S B : Type) := (Set S × Set S × (Set S → List S) × (Set S → B)) × Set (Path37 S)
abbrev HG37 (S : Type) := Hypergraph S (Set S)

theorem readDisjoint (χ : ColourScheme S B) :
    (disjointData S B).choose (scheme χ) ↔ χ.IsDisjoint := by
  rw [(disjointData S B).choose_spec,cellsOn_eq]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩

theorem readContained (A B : HG37 S) :
    (containedRows S).choose (incidCode _ _ A) (incidCode _ _ B) ↔ A ≤ B := by
  rw [(containedRows S).choose_spec]
  exact ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩,fun ⟨a,b,c⟩ => ⟨a,b,c⟩⟩

noncomputable def armCode (a : Arm P) : Path37 S := (incidCode _ _ a.minus,incidCode _ _ a.compl,a.π)
noncomputable def locCode (L : RootedLocation P) : Set (Path37 S) := armCode '' L.arms
noncomputable def placeCode (X : Place χ) : Pl37 S B := (labelCode X.P,locCode X.L)

theorem armInj : Injective (armCode (P := P)) := by
  rintro ⟨a,b,_,l,_,_⟩ ⟨c,d,_,m,_,_⟩ e
  simp only [armCode,Prod.mk.injEq,(incidCode S (Set S)).injective.eq_iff] at e
  rcases e with ⟨rfl,rfl,rfl⟩
  rfl

theorem labelInj : Injective (labelCode (c := χ)) := by
  rintro ⟨⟨u,v,g,_,_,_,_,_,_,_,_,_⟩,f,_,_,_,_⟩ ⟨⟨a,b,c,_,_,_,_,_,_,_,_,_⟩,d,_,_,_,_⟩ h
  simp only [labelCode,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl⟩
  rfl

theorem placeInj : Injective (placeCode (χ := χ)) := by
  rintro ⟨_,p,L⟩ ⟨_,q,K⟩ h
  have u : p = q := labelInj (congrArg Prod.fst h)
  subst q
  have v : L.arms = K.arms := armInj.image_injective (congrArg Prod.snd h)
  cases L
  cases K
  cases v
  rfl

theorem armExists (P : GraphMinor.GM19.Painting S) : Nonempty (Arm P) := by
  let A : HG37 S := ⟨∅,∅,fun _ _ => False,fun _ _ h => h.elim,fun _ _ h => h.elim,finite_empty,finite_empty⟩
  let G := P.toHypergraph
  have e : A ∪ G = G := by
    apply Hypergraph.ext
    · exact empty_union _
    · exact empty_union _
    · funext e v
      exact propext ⟨fun h => h.elim False.elim id,Or.inr⟩
  refine ⟨⟨A,G,⟨⟨empty_subset _,empty_subset _,fun _ h => False.elim h⟩,le_rfl,e,empty_inter _⟩,
    [],List.nodup_nil,?_⟩⟩
  change {v : S | v ∈ ([] : List S)} = ∅ ∩ G.vertexSet
  simp

noncomputable def pickArm (P : GraphMinor.GM19.Painting S) : Path37 S → Arm P :=
  letI := armExists P
  Function.invFun armCode

theorem pickArm_code (a : Arm P) : pickArm P (armCode a) = a := by
  letI := armExists P
  exact Function.leftInverse_invFun armInj a

theorem code_mem (a : Arm P) (L : RootedLocation P) :
    armCode a ∈ locCode L ↔ a ∈ L.arms := by
  exact ⟨fun ⟨b,h,e⟩ => armInj e ▸ h,Set.mem_image_of_mem _⟩

theorem readLocation (P : GraphMinor.GM19.Painting S) (L : Set (Path37 S)) :
    (legalLocation S).choose P.U P.V L ↔ ∃ K : RootedLocation P, L = locCode K := by
  rw [(legalLocation S).choose_spec,cellsOn_eq]
  let c := incidCode S (Set S)
  constructor
  · rintro ⟨G,e,h,a,b⟩
    have hg : G = c P.toHypergraph := Subtype.ext e
    subst G
    let K : Set (Arm P) := armCode ⁻¹' L
    have z : L = armCode '' K := by
      refine subset_antisymm ?_ (Set.image_preimage_subset _ _)
      rintro ⟨u,v,l⟩ hu
      obtain ⟨s,d,m⟩ := a _ hu
      let w : Arm P := ⟨c.symm u,c.symm v,(readSep P.toHypergraph _ _).mp s,l,d,m⟩
      exact ⟨w,hu,rfl⟩
    refine ⟨⟨K,(Set.finite_image_iff armInj.injOn).mp (z ▸ h),?_⟩,z⟩
    intro u hu v hv ne
    exact (readContained _ _).mp (b _ hu _ hv (armInj.ne ne))
  · rintro ⟨K,rfl⟩
    refine ⟨c P.toHypergraph,rfl,K.finite_arms.image _,?_,?_⟩
    · rintro _ ⟨a,_,rfl⟩
      exact ⟨(readSep _ _ _).mpr a.isSeparation,a.π_nodup,a.π_set⟩
    · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ h
      exact (readContained _ _).mpr (K.disjoint_arms a ha b hb fun e => h (congrArg armCode e))

theorem readCore (L : RootedLocation P) :
    (coreSets S).choose P.U P.V (locCode L) = (L.M.vertexSet,L.M.edgeSet) := by
  rw [(coreSets S).choose_spec,cellsOn_eq]
  simp only [locCode,Set.forall_mem_image]
  rfl

theorem core_le (L : RootedLocation P) : L.M ≤ P.toHypergraph where
  vertexSet_subset _ hv := hv.1
  edgeSet_subset _ he := he.1
  ends_eq _ he := by
    ext v
    exact ⟨fun h => ⟨he,h.2.1,h.2.2⟩, fun h => ⟨he.1,h.2.1,h.2.2⟩⟩

set_option maxHeartbeats 2000000 in
theorem readOutline (X Y : Place χ) (τ : Arm X.P.Γ → Arm Y.P.Γ) (t : Path37 S → Path37 S)
    (eq : ∀ a ∈ X.L.arms, t (armCode a) = armCode (τ a)) :
    (outlineData S B).choose (scheme χ) (placeCode X) (placeCode Y) t ↔ IsOutline X Y τ := by
  rw [(outlineData S B).choose_spec]
  simp only [cellsOn_eq]
  dsimp only [placeCode,labelCode]
  rw [readCore,readCore]
  constructor
  · rintro ⟨m,i,f,g,⟨a,b,c,d,e,h,k,l⟩,u,v,w,r⟩
    refine ⟨?_,?_,f,g,⟨core_le X.L,a,b,c,d,e,h,k,l⟩,u,?_,?_,r⟩
    · intro A hA
      apply (code_mem _ _).mp
      rw [← eq A hA]
      exact m _ ((code_mem _ _).mpr hA)
    · intro A hA B hB z
      apply armInj
      apply i ((code_mem _ _).mpr hA) ((code_mem _ _).mpr hB)
      rw [eq _ hA,eq _ hB,z]
    · intro A hA
      have z := v _ ((code_mem _ _).mpr hA)
      rw [eq A hA] at z
      exact z
    · intro A hA
      have z := w _ ((code_mem _ _).mpr hA)
      rw [eq A hA] at z
      exact z
  · rintro ⟨m,i,f,g,⟨_,a,b,c,d,e,h,k,l⟩,u,v,w,r⟩
    refine ⟨?_,?_,f,g,⟨a,b,c,d,e,h,k,l⟩,u,?_,?_,r⟩
    · rintro _ ⟨A,hA,rfl⟩
      rw [eq A hA]
      exact (code_mem _ _).mpr (m A hA)
    · rintro _ ⟨A,hA,rfl⟩ _ ⟨B,hB,rfl⟩ z
      rw [eq _ hA,eq _ hB] at z
      exact congrArg armCode (i hA hB (armInj z))
    · rintro _ ⟨A,hA,rfl⟩
      rw [eq A hA]
      exact v A hA
    · rintro _ ⟨A,hA,rfl⟩
      rw [eq A hA]
      exact w A hA

theorem readStable (hd : χ.IsDisjoint) (Z : Set (Pl37 S B)) :
    (stableLocations S B).choose (scheme χ) Z ↔
      IsWellBehavedPlaces (placeCode (χ := χ) ⁻¹' Z) := by
  rw [(stableLocations S B).choose_spec]
  constructor
  · intro h D Ω hw X m ξ e
    let z := fun i a => ξ i (pickArm (X i).P.Γ a)
    have a (i) : placeCode (X i) ∈ Z ∧
        (labelledData S B).choose (scheme χ) (placeCode (X i)).1 ∧
        (legalLocation S).choose (placeCode (X i)).1.1 (placeCode (X i)).1.2.1 (placeCode (X i)).2 :=
      ⟨m i,(readLabel _ _).mpr ⟨(X i).P,rfl⟩,(readLocation _ _).mpr ⟨(X i).L,rfl⟩⟩
    have b : ∀ i, ∀ a ∈ (placeCode (X i)).2, z i a ∈ Ω.E := by
      rintro i _ ⟨A,hA,rfl⟩
      simpa only [z,pickArm_code] using e i A hA
    obtain ⟨i,j,l,t,o,u⟩ := h D (palette Ω) ((readPalette _).mpr ⟨Ω,rfl⟩) ((readGood _).mpr hw)
      (fun i => placeCode (X i)) a z b
    let τ := fun A : Arm (X i).P.Γ => pickArm (X j).P.Γ (t (armCode A))
    have eq : ∀ A ∈ (X i).L.arms, t (armCode A) = armCode (τ A) := by
      intro A hA
      have v := ((outlineData S B).choose_spec _ _ _ _).mp o
      obtain ⟨B,_,k⟩ := v.1 _ ((code_mem _ _).mpr hA)
      unfold τ
      rw [← k,pickArm_code]
    refine ⟨i,j,l,τ,(readOutline _ _ τ t eq).mp o,?_⟩
    intro A hA
    have w := u _ ((code_mem _ _).mpr hA)
    dsimp only [z,palette] at w
    rw [pickArm_code] at w
    exact w
  · intro h D Ω a b X m ξ e
    obtain ⟨Ω,rfl⟩ := (readPalette Ω).mp a
    have v (i) : ∃ Y : Place χ, X i = placeCode Y := by
      have k := m i
      generalize X i = z at k ⊢
      rcases z with ⟨p,L⟩
      obtain ⟨P,rfl⟩ := (readLabel χ p).mp k.2.1
      obtain ⟨K,rfl⟩ := (readLocation P.Γ L).mp k.2.2
      exact ⟨⟨hd,P,K⟩,rfl⟩
    choose Y k using v
    have ek : X = fun i => placeCode (Y i) := funext k
    subst X
    obtain ⟨i,j,l,τ,o,w⟩ := h Ω ((readGood _).mp b) Y (fun i => (m i).1)
      (fun i A => ξ i (armCode A)) (fun i A hA => e i _ ((code_mem _ _).mpr hA))
    let t := fun u => armCode (τ (pickArm (Y i).P.Γ u))
    have eq : ∀ A ∈ (Y i).L.arms, t (armCode A) = armCode (τ A) := by
      intro A _
      unfold t
      rw [pickArm_code]
    refine ⟨i,j,l,t,(readOutline _ _ τ t eq).mpr o,?_⟩
    rintro _ ⟨A,hA,rfl⟩
    rw [eq A hA]
    exact w A hA

variable {cap : IsCappedSurface S T} {rad : RadialDrawing cap P}
theorem readMinimal (w : TieBreaker rad) (U V : Set (HG37 S × HG37 S)) (A B : HG37 S) :
    (minimalCut S).choose (score w) (pairCode _ _ U) (pairCode _ _ V) (incidCode _ _ A) (incidCode _ _ B) ↔
      GraphMinor.GM10.IsDistinction w.lambdaOrder U V A B := by
  rw [(minimalCut S).choose_spec]
  let c := incidCode S (Set S)
  constructor
  · rintro ⟨d,m⟩
    refine ⟨d,?_⟩
    intro C D t
    rw [← score_eq,← score_eq]
    exact m (c C) (c D) t
  · rintro ⟨d,m⟩
    refine ⟨d,?_⟩
    intro C D t
    have e := @m (c.symm C) (c.symm D) t
    rw [← score_eq,← score_eq] at e
    exact e

theorem readIsolates (w : TieBreaker rad) (L : RootedLocation P) (θ k : ℕ)
    (U : Set (HG37 S × HG37 S)) :
    (isolatesAt S).choose (incidCode _ _ P.toHypergraph) (score w) (locCode L) θ k (pairCode _ _ U) ↔
      L.Isolates w θ k U := by
  rw [(isolatesAt S).choose_spec]
  simp only [locCode,Set.forall_mem_image,Set.image_image]
  let c := incidCode S (Set S)
  let p := pairCode S (Set S)
  constructor
  · rintro ⟨s,o,m,h⟩
    refine ⟨?_,o,m,?_⟩
    · rintro _ ⟨A,hA,rfl⟩
      exact s hA
    intro A hA n V b l t C D d
    have e := h hA n (p V) ((readTangle _ _ _).mpr b) l t (c C) (c D) ((readMinimal w _ _ _ _).mpr d)
    exact ⟨(readContained _ _).mp e.1,(readContained _ _).mp e.2⟩
  · rintro ⟨s,o,m,h⟩
    refine ⟨fun A hA => s (Set.mem_image_of_mem Arm.sep hA),o,m,?_⟩
    intro A hA n V b l t C D d
    have e := h A hA n (p.symm V) ((readTangle P.toHypergraph n (p.symm V)).mp b)
      l t (c.symm C) (c.symm D) ((readMinimal w U (p.symm V) (c.symm C) (c.symm D)).mp d)
    exact ⟨(readContained _ _).mpr e.1,(readContained _ _).mpr e.2⟩

theorem readWeightsList {χ : ColourScheme S B} (P : ℕ → ColouredPainting χ)
    (R : ∀ i, RadialDrawing cap (P i).Γ) (x : ℕ → Set T → ℝ) (y : ℕ → S → ℝ)
    (h : ∀ i, (tieWeights S T).choose cap.emb (P i).Γ.V (R i).G.U (R i).G.V (x i) (y i)) :
    ∃ w : ∀ i, TieBreaker (R i), x = (fun i => (w i).wtE) ∧ y = (fun i => (w i).wtV) := by
  choose w a b using fun i => (readWeights (R i) _ _).mp (h i)
  exact ⟨w,(funext a).symm,(funext b).symm⟩
end Locations

set_option maxHeartbeats 4000000 in
theorem readPlacement : placement.choose ↔ IsolationLaw := by
  rw [placement.choose_spec]
  constructor
  · intro h S T B s s2 t t2 χ cap hd P R w θ l Pl q u
    have z : (stableLocations S B).choose (scheme χ) (placeCode '' Pl) := by
      rw [readStable hd,Set.preimage_image_eq _ placeInj]
      exact q
    have v := h S T B cap.emb cap.cuffDisc ((readFilled _ _).mpr ⟨cap,rfl,rfl⟩) (scheme χ)
      ((readScheme _).mpr ⟨χ,rfl⟩) ((readDisjoint _).mpr hd) (fun i => labelCode (P i))
      (fun i => (readLabel _ _).mpr ⟨P i,rfl⟩) (fun i => (R i).G.U) (fun i => (R i).G.V)
      (fun i => (w i).wtE) (fun i => (w i).wtV) (fun i => (readGrid cap (P i).Γ _ _).mpr ⟨R i,rfl,rfl⟩)
      (fun i => (readWeights (R i) _ _).mpr ⟨w i,rfl,rfl⟩) θ l _ z
    simp only [cellsOn_eq] at v
    refine (fun k => ?_) (v ?_)
    · obtain ⟨i,j,a,f,g,e⟩ := k
      exact ⟨i,j,a,f,g,(readPaintedExpansion _ _ _ _).mp e⟩
    intro i k G W a e b
    have hg : G = incidCode _ _ (P i).Γ.toHypergraph := Subtype.ext e
    subst G
    obtain ⟨U,rfl⟩ := (pairCode S (Set S)).surjective W
    obtain ⟨L,m,d⟩ := u i k U ((readTangle _ _ _).mp a) b
    exact ⟨locCode L,(readLocation _ _).mpr ⟨L,rfl⟩,⟨_,m,rfl⟩,(readIsolates _ _ _ _ _).mpr d⟩
  · intro h S T B s s2 t t2 j D a c b d p e M N x y f g θ l Z q u
    obtain ⟨cap,rfl,rfl⟩ := (readFilled j D).mp a
    obtain ⟨χ,rfl⟩ := (readScheme c).mp b
    obtain ⟨P,rfl⟩ := readList χ p e
    obtain ⟨R,rfl,rfl⟩ := readGrids (cap := cap) P M N f
    obtain ⟨w,rfl,rfl⟩ := readWeightsList P R x y g
    have hd := (readDisjoint χ).mp d
    have v := h hd P R w l ((readStable hd _).mp q)
    simp only [cellsOn_eq] at u
    refine (fun k => ?_) (v ?_)
    · obtain ⟨i,k,a,f,g,e⟩ := k
      exact ⟨i,k,a,f,g,(readPaintedExpansion _ _ _ _).mpr e⟩
    intro i k U z r
    obtain ⟨L,t,m,o⟩ := u i k _ _ ((readTangle _ _ _).mpr z) rfl r
    obtain ⟨L,rfl⟩ := (readLocation (P i).Γ _).mp t
    exact ⟨L,m,(readIsolates _ _ _ _ _).mp o⟩
open GraphMinor.GM19
section Records
variable {S T B : Type} [TopologicalSpace S] [TopologicalSpace T]
  {χ : ColourScheme S B} {cap : IsCappedSurface S T}

abbrev Paint40 (S B : Type) := Set S × Set S × (Set S → List S) × (Set S → B)
abbrev Data40 (S T B : Type) :=
  Paint40 S B × (Set T × Set T) × ((Set T → ℝ) × (S → ℝ)) × ℕ × Set (Row37 S × Row37 S)
noncomputable def datum (D : TangleDatum cap χ) : Data40 S T B :=
  (labelCode D.P,(D.rad.G.U,D.rad.G.V),(D.tb.wtE,D.tb.wtV),D.ord,pairCode _ _ D.𝒯)

theorem readRecord (cap : IsCappedSurface S T) (χ : ColourScheme S B) (u : Data40 S T B) :
    (tangleRecord S T B).choose cap.emb (scheme χ) u ↔ ∃ D : TangleDatum cap χ, u = datum D := by
  rw [(tangleRecord S T B).choose_spec]
  simp only [cellsOn_eq]
  constructor
  · rcases u with ⟨p,⟨m,n⟩,⟨x,y⟩,k,U⟩
    rintro ⟨a,b,c,G,e,t⟩
    obtain ⟨P,rfl⟩ := (readLabel χ p).mp a
    obtain ⟨R,rfl,rfl⟩ := (readGrid cap P.Γ m n).mp b
    obtain ⟨w,rfl,rfl⟩ := (readWeights R x y).mp c
    have : G = incidCode _ _ P.Γ.toHypergraph := Subtype.ext e
    subst G
    obtain ⟨W,rfl⟩ := (pairCode S (Set S)).surjective U
    exact ⟨⟨P,R,w,k,W,(readTangle _ _ _).mp t⟩,rfl⟩
  · rintro ⟨D,rfl⟩
    exact ⟨(readLabel _ _).mpr ⟨D.P,rfl⟩,(readGrid _ _ _ _).mpr ⟨D.rad,rfl,rfl⟩,
      (readWeights D.rad _ _).mpr ⟨D.tb,rfl,rfl⟩,incidCode _ _ D.P.Γ.toHypergraph,rfl,
      (readTangle _ _ _).mpr D.isTangle⟩

theorem readIsolatedLocation (hd : χ.IsDisjoint) (D : TangleDatum cap χ) (n : ℕ)
    (Z : Set (Pl37 S B)) :
    (isolatedLocation S T B).choose cap.emb (datum D) n Z ↔
    ∃ L : RootedLocation D.P.Γ, L.Isolates D.tb n D.ord D.𝒯 ∧
      (⟨hd,D.P,L⟩ : Place χ) ∈ placeCode ⁻¹' Z := by
  rw [(isolatedLocation S T B).choose_spec]
  simp only [cellsOn_eq]
  constructor
  · rintro ⟨G,L,e,h,a,b⟩
    have : G = incidCode _ _ D.P.Γ.toHypergraph := Subtype.ext e
    subst G
    obtain ⟨K,rfl⟩ := (readLocation D.P.Γ L).mp h
    exact ⟨K,(readIsolates _ _ _ _ _).mp a,b⟩
  · rintro ⟨K,a,b⟩
    exact ⟨incidCode _ _ D.P.Γ.toHypergraph,locCode K,rfl,(readLocation _ _).mpr ⟨K,rfl⟩,
      (readIsolates _ _ _ _ _).mpr a,b⟩

theorem readDiscPart (D : TangleDatum cap χ) (X Z : Set T) :
    (discPart S T B).choose cap.emb (datum D) X Z ↔
      IsClosedDisc Z ∧ discBd Z = X ∧
      (D.P.Γ.restrict (cap.emb ⁻¹' Z),D.P.Γ.restrict (cap.emb ⁻¹' closure Zᶜ)) ∈ D.𝒯 := by
  rw [(discPart S T B).choose_spec,cellsOn_eq]
  let a := incidCode _ _ (D.P.Γ.restrict (cap.emb ⁻¹' Z))
  let b := incidCode _ _ (D.P.Γ.restrict (cap.emb ⁻¹' closure Zᶜ))
  constructor
  · rintro ⟨p,q,u,v,e,f,m⟩
    have hu : u = a := Subtype.ext e
    have hv : v = b := Subtype.ext f
    subst u
    subst v
    exact ⟨p,q,m⟩
  · exact fun ⟨p,q,m⟩ => ⟨p,q,a,b,rfl,rfl,m⟩

theorem readPoles (D : TangleDatum cap χ) :
    (outerPoles S T B).choose cap.emb (datum D) = D.rad.poles := by
  rw [(outerPoles S T B).choose_spec]
  rfl

theorem readAtomFor (D : TangleDatum cap χ) (x : T) :
    (atomFor S T B).choose cap.emb (datum D) x = D.rad.atomOf x := by
  rw [(atomFor S T B).choose_spec]
  rfl

variable [T2Space T]
theorem readCircuit (G H : GraphMinor.Surface.Drawing T) :
    (circuitIn T).choose G.U G.V H.U H.V ↔ GraphMinor.GM19.Drawing.IsCircuitOf H G := by
  rw [(circuitIn T).choose_spec]
  simp only [cellsOn_eq,readCycle]
  rfl

theorem readDepth (D : TangleDatum cap χ) :
    (tangleDepth S T B).choose cap.emb (datum D) = D.rep := by
  rw [(tangleDepth S T B).choose_spec]
  simp only [cellsOn_eq]
  apply congrArg sSup
  apply Set.ext
  intro k
  constructor
  · rintro ⟨a,b⟩
    refine ⟨a,?_⟩
    intro G c h
    obtain ⟨Z,q⟩ := b G.U G.V ((readDrawing _ _).mpr ⟨G,rfl,rfl⟩) ((readCircuit _ _).mpr c) h
    exact ⟨Z,(readDiscPart _ _ _).mp q⟩
  · rintro ⟨a,b⟩
    refine ⟨a,?_⟩
    intro X Y t c h
    obtain ⟨G,rfl,rfl⟩ := (readDrawing X Y).mp t
    obtain ⟨Z,q⟩ := b G ((readCircuit _ _).mp c) h
    exact ⟨Z,(readDiscPart D _ _).mpr q⟩

theorem readChoice (D : TangleDatum cap χ) (G : GraphMinor.Surface.Drawing T) (Z : Set T) :
    (insideChoice S T B).choose cap.emb (datum D) G.U G.V Z ↔ IsInsOf D.rad D.ord D.𝒯 G Z := by
  rw [(insideChoice S T B).choose_spec]
  simp only [cellsOn_eq,readDepth,readDiscPart]
  change (circuitIn T).choose D.rad.G.U D.rad.G.V G.U G.V ∧ _ ↔ _
  rw [readCircuit]
  rfl

theorem readChosen (D : TangleDatum cap χ) (G : GraphMinor.Surface.Drawing T) :
    (chosenInside S T B).choose cap.emb (datum D) G.U G.V = D.ins G := by
  have eq : (insideChoice S T B).choose cap.emb (datum D) G.U G.V = IsInsOf D.rad D.ord D.𝒯 G :=
    funext fun Z => propext (readChoice D G Z)
  rw [(chosenInside S T B).choose_spec,eq]
  rfl

theorem readWalkInterior (D : TangleDatum cap χ) {v : T} (W : GraphWalk D.rad.G.toGraph v v) :
    (walkInterior S T B).choose cap.emb (datum D) W.support W.edges =
      (GraphMinor.GM11.walkDrawing D.rad.G W).U ∪ ⋃ (F : GraphMinor.Surface.Drawing T)
        (_ : F.IsSubdrawing (GraphMinor.GM11.walkDrawing D.rad.G W)) (Z : Set T) (_ : IsInsOf D.rad D.ord D.𝒯 F Z), Z := by
  rw [(walkInterior S T B).choose_spec]
  simp only [cellsOn_eq]
  apply congrArg ((GraphMinor.GM11.walkDrawing D.rad.G W).U ∪ ·)
  ext x
  simp only [Set.mem_iUnion,Set.mem_setOf_eq]
  constructor
  · rintro ⟨X,Y,d,a,Z,b,h⟩
    obtain ⟨G,rfl,rfl⟩ := (readDrawing X Y).mp d
    exact ⟨G,a,Z,(readChoice D G Z).mp b,h⟩
  · rintro ⟨G,a,Z,b,h⟩
    exact ⟨G.U,G.V,(readDrawing _ _).mpr ⟨G,rfl,rfl⟩,a,Z,(readChoice D G Z).mpr b,h⟩

theorem readCovers (D : TangleDatum cap χ) (X Y : Set T) (k : ℕ) :
    (walkCovers S T B).choose cap.emb (datum D) X Y k ↔
    ∃ W : ClosedWalkIns D.rad D.ord D.𝒯, (X ∩ W.ins).Nonempty ∧ (Y ∩ W.ins).Nonempty ∧ W.halfLen = k := by
  rw [(walkCovers S T B).choose_spec,readDepth]
  constructor
  · rintro ⟨v,L,F,h,e,l,a,b⟩
    obtain ⟨W,rfl,rfl⟩ := (readWalkData D.rad.G v v L F).mp h
    exact ⟨⟨v,W,_,k,_,rfl,e,l,readWalkInterior D W⟩,a,b,rfl⟩
  · rintro ⟨⟨v,W,G,m,Z,rfl,e,l,rfl⟩,a,b,rfl⟩
    refine ⟨v,W.support,W.edges,(readWalkData _ _ _ _ _).mpr ⟨W,rfl,rfl⟩,e,l,?_⟩
    rw [readWalkInterior]
    exact ⟨a,b⟩

theorem readGap (D : TangleDatum cap χ) (X Y : Set T) :
    (tangleGap S T B).choose cap.emb (datum D) X Y = D.dist X Y := by
  classical
  have e : (∃ k, (walkCovers S T B).choose cap.emb (datum D) X Y k) ↔
      ∃ W : ClosedWalkIns D.rad D.ord D.𝒯, (X ∩ W.ins).Nonempty ∧ (Y ∩ W.ins).Nonempty := by
    constructor
    · rintro ⟨k,h⟩
      obtain ⟨W,a,b,_⟩ := (readCovers D X Y k).mp h
      exact ⟨W,a,b⟩
    · exact fun ⟨W,a,b⟩ => ⟨_,(readCovers _ _ _ _).mpr ⟨W,a,b,rfl⟩⟩
  rw [(tangleGap S T B).choose_spec,readDepth]
  simp only [e]
  have q := funext fun k => propext (readCovers D X Y k)
  rw [q]
  rfl

theorem readBiteCount (D : TangleDatum cap χ) (r : T) (e f : Set S) (h : ℕ → Prop) :
    (biteCount S T B).choose cap.emb (datum D) r e f h ↔
    ∃ G : GraphMinor.Surface.Drawing T, D.IsBiteAt r G ∧ cap.emb '' e ⊆ D.ins G ∧ cap.emb '' f ⊆ D.ins G ∧
      h G.E.ncard := by
  rw [(biteCount S T B).choose_spec]
  simp only [cellsOn_eq,readPoles,readDepth]
  constructor
  · rintro ⟨X,Y,p,⟨a,b,c,d⟩,u,v,w⟩
    obtain ⟨G,rfl,rfl⟩ := (readDrawing X Y).mp p
    rw [readChosen] at u v
    exact ⟨G,⟨a,(readCircuit _ _).mp b,c,d⟩,u,v,w⟩
  · rintro ⟨G,⟨a,b,c,d⟩,u,v,w⟩
    refine ⟨G.U,G.V,(readDrawing _ _).mpr ⟨G,rfl,rfl⟩,⟨a,(readCircuit _ _).mpr b,c,d⟩,?_⟩
    rw [readChosen]
    exact ⟨u,v,w⟩

theorem readBiteGap (D : TangleDatum cap χ) (r : T) (e f : Set S) :
    (biteGap S T B).choose cap.emb (datum D) r e f = D.borderEdgeDist r e f := by
  classical
  have a := readBiteCount D r e f (fun _ => True)
  simp only [and_true] at a
  rw [(biteGap S T B).choose_spec,readDepth]
  simp only [a,readBiteCount]
  rfl
end Records
open GraphMinor.GM19
section Classes
variable {S T B : Type} [TopologicalSpace S] [TopologicalSpace T] {χ : ColourScheme S B}

theorem readFrameMap (χ : ColourScheme S B) (f : S ≃ₜ S) :
    (frameMap S B).choose (scheme χ) f ↔ IsFramePreservingHomeo χ.Φ f := by
  rw [(frameMap S B).choose_spec,cellsOn_eq]
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨a,b,fun ω => c ω.pos ((readSign _).mpr ⟨ω,rfl⟩)⟩
  · intro h
    refine ⟨h.fix_V,h.preserve_sides,?_⟩
    intro p m
    obtain ⟨ω,rfl⟩ := (readSign _).mp m
    exact h.preserves_orientation ω

theorem readSameSign (M : Set (ColouredPainting χ)) :
    (sameSign S B).choose (labelCode '' M) ↔
      (¬ IsOrientableSurface S ∨ ∃ ω : SurfaceOrientation S, ∀ P ∈ M, ∀ e ∈ P.Γ.E,
        (tilde e).ncard = 3 → ∀ a b c : S, P.Γ.γ e = [a,b,c] → ω.pos (closure e) a b c) := by
  rw [(sameSign S B).choose_spec,cellsOn_eq]
  simp only [Set.forall_mem_image]
  constructor
  · rintro (a|⟨p,b,h⟩)
    · exact Or.inl fun ⟨ω⟩ => a ⟨ω.pos,(readSign _).mpr ⟨ω,rfl⟩⟩
    obtain ⟨ω,rfl⟩ := (readSign _).mp b
    exact Or.inr ⟨ω,h⟩
  · rintro (a|⟨ω,h⟩)
    · exact Or.inl fun ⟨p,b⟩ => a ⟨((readSign _).mp b).choose⟩
    exact Or.inr ⟨ω.pos,(readSign _).mpr ⟨ω,rfl⟩,h⟩

theorem readCollection (χ : ColourScheme S B) (Z : Set (Paint40 S B)) :
    (closedCollection S B).choose (scheme χ) Z ↔
    ∃ M : Set (ColouredPainting χ), Z = labelCode '' M ∧ IsPaintingClass χ M := by
  rw [(closedCollection S B).choose_spec]
  simp only [cellsOn_eq]
  constructor
  · rintro ⟨m,a,b⟩
    let M := labelCode (c := χ) ⁻¹' Z
    have z : Z = labelCode '' M := by
      refine subset_antisymm ?_ (Set.image_preimage_subset _ _)
      intro p hp
      obtain ⟨P,rfl⟩ := (readLabel χ p).mp (m p hp)
      exact ⟨P,hp,rfl⟩
    rw [z] at a
    refine ⟨M,z,⟨(readSameSign M).mp a,?_⟩⟩
    intro P hP f Q k e
    exact b _ hP f _ ((readLabel _ _).mpr ⟨Q,rfl⟩) ((readFrameMap χ f).mpr k) e.U e.V e.γ e.φ
  · rintro ⟨M,rfl,h⟩
    refine ⟨?_,(readSameSign _).mpr h.similarly_oriented,?_⟩
    · rintro _ ⟨P,_,rfl⟩
      exact (readLabel _ _).mpr ⟨P,rfl⟩
    rintro _ ⟨P,hP,rfl⟩ f t k m a b d e
    obtain ⟨Q,rfl⟩ := (readLabel χ t).mp k
    exact ⟨Q,h.image_mem P hP f Q ((readFrameMap χ f).mp m) ⟨a,b,d,e⟩,rfl⟩

theorem readIdeal (p q : QuasiOrder B) :
    (paletteIdeal B).choose (palette p) (palette q) ↔ p.IsSubIdeal q := by
  rw [(paletteIdeal B).choose_spec]
  exact ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩, fun ⟨a,b,c⟩ => ⟨a,b,c⟩⟩

theorem readRefine (c : ColourScheme S B) (p : ColourScheme T B) :
    (refinedColours S T B).choose (scheme c) (scheme p) ↔ c.IsRefinement p := by
  rw [(refinedColours S T B).choose_spec]
  simp only [cellsOn_eq]
  dsimp only [scheme]
  simp only [readIdeal,paletteInj.eq_iff]
  rfl

theorem readNoBad (χ : ColourScheme S B) :
    (noBad S B).choose (scheme χ) ↔ ¬ χ.IsOrientedlyBad := by
  rw [(noBad S B).choose_spec]
  constructor
  · rintro h ⟨P,j,k⟩
    exact h ⟨fun i => labelCode (P i),fun i => (readLabel _ _).mpr ⟨P i,rfl⟩,
      (readBad P).mpr j,(readSigns P).mpr k⟩
  · rintro h ⟨p,g,j,k⟩
    obtain ⟨P,rfl⟩ := readList χ p g
    exact h ⟨P,(readBad P).mp j,(readSigns P).mp k⟩

theorem readS2 (χ : ColourScheme S B) (cap : IsCappedSurface S T) :
    (properIdeals S T B).choose (scheme χ) ↔ ConditionS2 χ cap := by
  rw [(properIdeals S T B).choose_spec]
  constructor
  · intro h M N m n d a b
    have w := h M N (scheme d) ((readScheme _).mpr ⟨d,rfl⟩) ((nonemptyCap M N).mpr a) b
    rw [readNoBad] at w
    dsimp only [scheme] at w
    simp only [readIdeal] at w
    exact w
  · intro h M N m n d j a b
    obtain ⟨d,rfl⟩ := (readScheme d).mp j
    rw [readNoBad]
    dsimp only [scheme]
    simp only [readIdeal]
    exact h M N d ((nonemptyCap M N).mp a) b

theorem readS4 (χ : ColourScheme S B) :
    (properFrames S B).choose (scheme χ) ↔ ConditionS4 χ := by
  rw [(properFrames S B).choose_spec]
  constructor
  · intro h M t d a
    exact (readNoBad _).mp (h M (scheme d) ((readScheme _).mpr ⟨d,rfl⟩) ((readRefine d χ).mpr a))
  · intro h M t d a v
    obtain ⟨d,rfl⟩ := (readScheme d).mp a
    exact (readNoBad _).mpr (h M d ((readRefine d χ).mp v))
end Classes
open GraphMinor.GM19
section Flaws
variable {S T B : Type} [TopologicalSpace S] [TopologicalSpace T]
  {χ : ColourScheme S B} {cap : IsCappedSurface S T}
theorem readBorderList (P : ColouredPainting χ) (s K : Set S) {m : ℕ} (e : Fin m → Set S) (x y : S) :
    (borderList S B).choose (scheme χ) (labelCode P) s K m e x y ↔
      TangleDatum.BordersInOrder χ P.Γ s K e x y := by
  rw [(borderList S B).choose_spec,cellsOn_eq]
  rfl

theorem readRimLabels (P : ColouredPainting χ) (s : Set S) (w : List B) :
    (rimLabels S B).choose (scheme χ) (labelCode P) s w ↔ IsBorderLabels P s w := by
  rw [(rimLabels S B).choose_spec]
  simp only [cellsOn_eq]
  simp only [readBorderList]
  rfl

variable [T2Space T]
theorem readPairs (D : TangleDatum cap χ) (n : ℕ) :
    (polePairs S T B).choose cap.emb (datum D) n ↔ ∃ r ∈ D.rad.poles, ∃ s ∈ D.rad.poles,
      r ≠ s ∧ D.vDist r s ≤ n := by
  rw [(polePairs S T B).choose_spec]
  simp only [readPoles,readGap,readAtomFor]
  rfl

theorem readShort (D : TangleDatum cap χ) (n : ℕ) :
    (shortCircuit S T B).choose cap.emb (datum D) (scheme χ) n ↔
    ∃ G : GraphMinor.Surface.Drawing T, GraphMinor.GM19.Drawing.IsCircuitOf G D.rad.G ∧ G.E.ncard ≤ 2*n ∧
      ((∃ s ∈ χ.Φ.longSides, cap.emb '' s ⊆ D.ins G) ∨
       G.E.ncard < 2 * ((cap.emb '' χ.Φ.V) ∩ D.ins G).ncard) := by
  rw [(shortCircuit S T B).choose_spec]
  simp only [cellsOn_eq]
  constructor
  · rintro ⟨X,Y,d,a,b,c⟩
    obtain ⟨G,rfl,rfl⟩ := (readDrawing X Y).mp d
    rw [readChosen] at c
    exact ⟨G,(readCircuit D.rad.G G).mp a,b,c⟩
  · rintro ⟨G,a,b,c⟩
    refine ⟨G.U,G.V,(readDrawing _ _).mpr ⟨G,rfl,rfl⟩,(readCircuit _ _).mpr a,b,?_⟩
    rw [readChosen]
    exact c

theorem readMissingSide (D : TangleDatum cap χ) (s : Set S) (n : ℕ) (w : List B) :
    (missingSide S T B).choose cap.emb (datum D) cap.cuffDisc (scheme χ) s n w ↔ D.NoSideMatch s n w := by
  rw [(missingSide S T B).choose_spec]
  simp only [cellsOn_eq]
  have e : (datum D).1 = labelCode D.P := rfl
  simp only [e,readPoles,readBiteGap,readBorderList]
  rfl

theorem readMissingInternal (D : TangleDatum cap χ) (m n k : ℕ) (b : B) :
    (missingInternal S T B).choose cap.emb (datum D) (scheme χ) m n k b ↔ D.NoInternalMatch m n k b := by
  rw [(missingInternal S T B).choose_spec]
  simp only [cellsOn_eq]
  simp only [readPoles,readGap,readAtomFor]
  rfl

theorem poleGapReal (D : TangleDatum cap χ) :
    (poleGap S T).choose cap.emb (datum D).1.1 (datum D).1.2.1 (datum D).2.1.1 (datum D).2.1.2 =
      GraphMinor.GM19.Painting.dist D.rad := readPoleGap D.rad

theorem readDistanceFault (D : TangleDatum cap χ) (n : ℕ) :
    (distanceFault S T B).choose cap.emb (datum D) n ↔ D.IsFlawedInDistance n := by
  rw [(distanceFault S T B).choose_spec,readDepth,poleGapReal,readPairs]
  rfl

theorem readFreedomFault (D : TangleDatum cap χ) (n : ℕ) :
    (freedomFault S T B).choose cap.emb (datum D) (scheme χ) n ↔ D.IsFlawedInFreedom n := by
  rw [(freedomFault S T B).choose_spec,readDepth,readPairs,readShort]
  unfold TangleDatum.IsFlawedInFreedom
  simp only [not_exists,not_and,not_le]

theorem readSideFault (D : TangleDatum cap χ) (s : Set S) (n : ℕ) (w : List B) :
    (sideFault S T B).choose cap.emb (datum D) cap.cuffDisc (scheme χ) s n w ↔
      D.IsFlawedOnSide s n w := by
  rw [(sideFault S T B).choose_spec]
  dsimp only
  rw [readDepth,poleGapReal,readDistanceFault,readFreedomFault,readMissingSide]
  rfl

theorem readInternalFault (D : TangleDatum cap χ) (m n k : ℕ) (b : B) :
    (internalFault S T B).choose cap.emb (datum D) (scheme χ) m n k b ↔ D.IsFlawedInternally m n k b := by
  rw [(internalFault S T B).choose_spec]
  dsimp only
  rw [readDepth,poleGapReal,readDistanceFault,readMissingInternal]
  rfl
end Flaws
set_option maxHeartbeats 4200000 in
theorem readCase103 : contractibleCase.choose ↔ Theorem103Statement := by
  rw [contractibleCase.choose_spec]
  constructor
  · intro q S T ts s2 tt t2 B bi cap χ hd M mcl s1 n hn
    obtain ⟨Z,wz,z⟩ := q S T B cap.emb cap.cuffDisc ((readFilled _ _).mpr ⟨cap,rfl,rfl⟩) (scheme χ)
      ((readScheme _).mpr ⟨χ,rfl⟩) ((readDisjoint _).mpr hd) (labelCode '' M)
      ((readCollection _ _).mpr ⟨M,rfl,mcl⟩) ((readS1 T).mpr s1) n hn
    refine ⟨_,(readStable hd Z).mp wz,?_⟩
    intro D hD a b d e
    have tD := z (datum D) ((readRecord _ _ _).mpr ⟨D,rfl⟩) (Set.mem_image_of_mem labelCode hD)
    have ho : (radialOrder T).choose (datum D).2.1.1 (datum D).2.1.2 =
        GraphMinor.GM19.Painting.rep D.rad := readOrder D.rad
    rw [ho,readDepth,poleGapReal] at tD
    exact (readIsolatedLocation hd D _ _).mp (tD a b d e)
  · intro q S T ts s2 tt t2 B bi j Y a0
    dsimp only
    intro c c0 d0 U u0 s1 n hn
    obtain ⟨cap,rfl,rfl⟩ := (readFilled j Y).mp a0
    obtain ⟨χ,rfl⟩ := (readScheme c).mp c0
    have hd := (readDisjoint χ).mp d0
    obtain ⟨M,rfl,mcl⟩ := (readCollection χ U).mp u0
    obtain ⟨Z,wz,z⟩ := q S T B cap χ hd M mcl ((readS1 T).mp s1) n hn
    refine ⟨placeCode '' Z,?_,?_⟩
    · rw [readStable hd,Set.preimage_image_eq _ placeInj]
      exact wz
    intro u d1 hD a b d e
    obtain ⟨D,rfl⟩ := (readRecord cap χ u).mp d1
    have hD : D.P ∈ M := by
      obtain ⟨p,hp,e⟩ := (show labelCode D.P ∈ labelCode '' M from hD)
      exact labelInj e ▸ hp
    rw [readIsolatedLocation hd,Set.preimage_image_eq _ placeInj]
    have ho : (radialOrder T).choose (datum D).2.1.1 (datum D).2.1.2 =
        GraphMinor.GM19.Painting.rep D.rad := readOrder D.rad
    rw [ho] at a
    rw [readDepth] at d
    rw [poleGapReal] at e
    exact z D hD a b d e

set_option maxHeartbeats 4200000 in
theorem readCase104 : distanceCase.choose ↔ Theorem104Statement := by
  rw [distanceCase.choose_spec]
  constructor
  · intro q S T ts s2 tt t2 B bi cap χ hd M mcl s3 n hn
    obtain ⟨Z,wz,z⟩ := q S T B cap.emb cap.cuffDisc ((readFilled _ _).mpr ⟨cap,rfl,rfl⟩) (scheme χ)
      ((readScheme _).mpr ⟨χ,rfl⟩) ((readDisjoint _).mpr hd) (labelCode '' M)
      ((readCollection _ _).mpr ⟨M,rfl,mcl⟩) ((readS3 χ cap).mpr s3) n hn
    refine ⟨_,(readStable hd Z).mp wz,?_⟩
    intro D hD a
    exact (readIsolatedLocation hd D _ _).mp (z (datum D) ((readRecord _ _ _).mpr ⟨D,rfl⟩)
      (Set.mem_image_of_mem labelCode hD) ((readDistanceFault D n).mpr a))
  · intro q S T ts s2 tt t2 B bi j Y a0
    dsimp only
    intro c c0 d0 U u0 s3 n hn
    obtain ⟨cap,rfl,rfl⟩ := (readFilled j Y).mp a0
    obtain ⟨χ,rfl⟩ := (readScheme c).mp c0
    have hd := (readDisjoint χ).mp d0
    obtain ⟨M,rfl,mcl⟩ := (readCollection χ U).mp u0
    obtain ⟨Z,wz,z⟩ := q S T B cap χ hd M mcl ((readS3 χ cap).mp s3) n hn
    refine ⟨placeCode '' Z,?_,?_⟩
    · rw [readStable hd,Set.preimage_image_eq _ placeInj]
      exact wz
    intro u d1 hD a
    obtain ⟨D,rfl⟩ := (readRecord cap χ u).mp d1
    have hD : D.P ∈ M := by
      obtain ⟨p,hp,e⟩ := (show labelCode D.P ∈ labelCode '' M from hD)
      exact labelInj e ▸ hp
    rw [readIsolatedLocation hd,Set.preimage_image_eq _ placeInj]
    exact z D hD ((readDistanceFault D n).mp a)

set_option maxHeartbeats 4200000 in
theorem readCase105 : freedomCase.choose ↔ Theorem105Statement := by
  rw [freedomCase.choose_spec]
  constructor
  · intro q S T ts s2 tt t2 B bi cap χ hd M mcl s3 s4 n
    obtain ⟨Z,wz,z⟩ := q S T B cap.emb cap.cuffDisc ((readFilled _ _).mpr ⟨cap,rfl,rfl⟩) (scheme χ)
      ((readScheme _).mpr ⟨χ,rfl⟩) ((readDisjoint _).mpr hd) (labelCode '' M)
      ((readCollection _ _).mpr ⟨M,rfl,mcl⟩) ((readS3 χ cap).mpr s3) ((readS4 χ).mpr s4) n
    refine ⟨_,(readStable hd Z).mp wz,?_⟩
    intro D hD a
    exact (readIsolatedLocation hd D _ _).mp (z (datum D) ((readRecord _ _ _).mpr ⟨D,rfl⟩)
      (Set.mem_image_of_mem labelCode hD) ((readFreedomFault D n).mpr a))
  · intro q S T ts s2 tt t2 B bi j Y a0
    dsimp only
    intro c c0 d0 U u0 s3 s4 n
    obtain ⟨cap,rfl,rfl⟩ := (readFilled j Y).mp a0
    obtain ⟨χ,rfl⟩ := (readScheme c).mp c0
    have hd := (readDisjoint χ).mp d0
    obtain ⟨M,rfl,mcl⟩ := (readCollection χ U).mp u0
    obtain ⟨Z,wz,z⟩ := q S T B cap χ hd M mcl ((readS3 χ cap).mp s3) ((readS4 χ).mp s4) n
    refine ⟨placeCode '' Z,?_,?_⟩
    · rw [readStable hd,Set.preimage_image_eq _ placeInj]
      exact wz
    intro u d1 hD a
    obtain ⟨D,rfl⟩ := (readRecord cap χ u).mp d1
    have hD : D.P ∈ M := by
      obtain ⟨p,hp,e⟩ := (show labelCode D.P ∈ labelCode '' M from hD)
      exact labelInj e ▸ hp
    rw [readIsolatedLocation hd,Set.preimage_image_eq _ placeInj]
    exact z D hD ((readFreedomFault D n).mp a)

set_option maxHeartbeats 4200000 in
theorem readCase111 : boundaryCase.choose ↔ Theorem111Statement := by
  rw [boundaryCase.choose_spec]
  constructor
  · intro q S T ts s2 tt t2 B bi cap χ hd M mcl s4 s hh w hw e n hn
    simp only [cellsOn_eq] at q
    obtain ⟨Z,wz,z⟩ := q S T B cap.emb cap.cuffDisc ((readFilled _ _).mpr ⟨cap,rfl,rfl⟩) (scheme χ)
      ((readScheme _).mpr ⟨χ,rfl⟩) ((readDisjoint _).mpr hd) (labelCode '' M)
      ((readCollection _ _).mpr ⟨M,rfl,mcl⟩) ((readS4 χ).mpr s4) s hh w hw e n hn
    refine ⟨_,(readStable hd Z).mp wz,?_⟩
    intro D hD a
    exact (readIsolatedLocation hd D _ _).mp (z (datum D) ((readRecord _ _ _).mpr ⟨D,rfl⟩)
      (Set.mem_image_of_mem labelCode hD) ((readSideFault D s n w).mpr a))
  · intro q S T ts s2 tt t2 B bi j Y a0
    dsimp only
    intro c c0 d0 U u0 s4 s hh w hw e n hn
    obtain ⟨cap,rfl,rfl⟩ := (readFilled j Y).mp a0
    obtain ⟨χ,rfl⟩ := (readScheme c).mp c0
    have hd := (readDisjoint χ).mp d0
    obtain ⟨M,rfl,mcl⟩ := (readCollection χ U).mp u0
    rw [cellsOn_eq] at hh
    obtain ⟨Z,wz,z⟩ := q S T B cap χ hd M mcl ((readS4 χ).mp s4) s hh w hw e n hn
    refine ⟨placeCode '' Z,?_,?_⟩
    · rw [readStable hd,Set.preimage_image_eq _ placeInj]
      exact wz
    intro u d1 hD a
    obtain ⟨D,rfl⟩ := (readRecord cap χ u).mp d1
    have hD : D.P ∈ M := by
      obtain ⟨p,hp,e⟩ := (show labelCode D.P ∈ labelCode '' M from hD)
      exact labelInj e ▸ hp
    rw [readIsolatedLocation hd,Set.preimage_image_eq _ placeInj]
    exact z D hD ((readSideFault D s n w).mp a)

set_option maxHeartbeats 4200000 in
theorem readCase141 : interiorCase.choose ↔ Theorem141Statement := by
  rw [interiorCase.choose_spec]
  constructor
  · intro q S T ts s2 tt t2 B bi cap χ hd M mcl s2a k b hk m n hm hn
    obtain ⟨Z,wz,z⟩ := q S T B cap.emb cap.cuffDisc ((readFilled _ _).mpr ⟨cap,rfl,rfl⟩) (scheme χ)
      ((readScheme _).mpr ⟨χ,rfl⟩) ((readDisjoint _).mpr hd) (labelCode '' M)
      ((readCollection _ _).mpr ⟨M,rfl,mcl⟩) ((readS2 χ cap).mpr s2a) k b hk m n hm hn
    refine ⟨_,(readStable hd Z).mp wz,?_⟩
    intro D hD a
    exact (readIsolatedLocation hd D _ _).mp (z (datum D) ((readRecord _ _ _).mpr ⟨D,rfl⟩)
      (Set.mem_image_of_mem labelCode hD) ((readInternalFault D m n k b).mpr a))
  · intro q S T ts s2 tt t2 B bi j Y a0
    dsimp only
    intro c c0 d0 U u0 s2a k b hk m n hm hn
    obtain ⟨cap,rfl,rfl⟩ := (readFilled j Y).mp a0
    obtain ⟨χ,rfl⟩ := (readScheme c).mp c0
    have hd := (readDisjoint χ).mp d0
    obtain ⟨M,rfl,mcl⟩ := (readCollection χ U).mp u0
    obtain ⟨Z,wz,z⟩ := q S T B cap χ hd M mcl ((readS2 χ cap).mp s2a) k b hk m n hm hn
    refine ⟨placeCode '' Z,?_,?_⟩
    · rw [readStable hd,Set.preimage_image_eq _ placeInj]
      exact wz
    intro u d1 hD a
    obtain ⟨D,rfl⟩ := (readRecord cap χ u).mp d1
    have hD : D.P ∈ M := by
      obtain ⟨p,hp,e⟩ := (show labelCode D.P ∈ labelCode '' M from hD)
      exact labelInj e ▸ hp
    rw [readIsolatedLocation hd,Set.preimage_image_eq _ placeInj]
    exact z D hD ((readInternalFault D m n k b).mp a)

section LastCase
variable {S T B : Type} [TopologicalSpace S] [TopologicalSpace T] {χ : ColourScheme S B}

theorem samePair (P Q : ColouredPainting χ) :
    (sameSign S B).choose {labelCode P,labelCode Q} ↔
    (¬ IsOrientableSurface S ∨ ∃ ω : SurfaceOrientation S, ∀ R ∈ ({P,Q} : Set _), ∀ e ∈ R.Γ.E,
      (tilde e).ncard = 3 → ∀ a b c : S, R.Γ.γ e = [a,b,c] → ω.pos (closure e) a b c) := by
  simpa only [Set.image_insert_eq,Set.image_singleton] using readSameSign ({P,Q} : Set (ColouredPainting χ))

theorem paintedPair (P Q : ColouredPainting χ) :
    (¬ ∃ f g, (colourExpansion S B).choose (scheme χ) (labelCode P) (labelCode Q) f g) ↔
    (¬ ∃ f g, IsColouredInflation χ P Q f g) := by
  simp only [readPaintedExpansion]

set_option maxHeartbeats 4600000 in
theorem readCase152 : alternativeCase.choose ↔ Theorem152Statement := by
  rw [alternativeCase.choose_spec]
  simp only [cellsOn_eq]
  constructor
  · intro q S T ts s2 tt t2 B cap χ P
    obtain ⟨n,h,e,w,b,u⟩ := q S T B cap.emb cap.cuffDisc ((readFilled _ _).mpr ⟨cap,rfl,rfl⟩)
      (scheme χ) ((readScheme _).mpr ⟨χ,rfl⟩) (labelCode P) ((readLabel _ _).mpr ⟨P,rfl⟩)
    refine ⟨n,h,e,w,fun s hs => (readRimLabels _ _ _).mp (b s hs),?_⟩
    intro D a r k
    have v := u (datum D) ((readRecord _ _ _).mpr ⟨D,rfl⟩) ((samePair P D.P).mpr a)
      ((paintedPair P D.P).mpr r) (by rw [readDepth]; exact k)
    simp only [readPairs,readShort,readMissingSide,readMissingInternal] at v
    exact v
  · intro q S T ts s2 tt t2 B j Y a c b p d
    obtain ⟨cap,rfl,rfl⟩ := (readFilled j Y).mp a
    obtain ⟨χ,rfl⟩ := (readScheme c).mp b
    obtain ⟨P,rfl⟩ := (readLabel χ p).mp d
    obtain ⟨n,h,e,w,b,u⟩ := q S T B cap χ P
    refine ⟨n,h,e,w,fun s hs => (readRimLabels _ _ _).mpr (b s hs),?_⟩
    intro r t a l k
    obtain ⟨D,rfl⟩ := (readRecord cap χ r).mp t
    rw [readDepth] at k
    simp only [readPairs,readShort,readMissingSide,readMissingInternal]
    exact u D ((samePair P D.P).mp a) ((paintedPair P D.P).mp l) k
end LastCase

end
open Set Topology OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1
open Graph Function OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1

theorem OMA.solution : OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H4 := by
  intro he hs ha h62 h54 h55 h92 h103 h104 h105 h111 h141 h152
  letI : BoundaryInput := ⟨boundaryDiscs.choose_spec.mp he⟩
  letI : SurfaceFacts := readSurface hs
  letI : ArcFacts := readArcs ha
  letI : FinishInput := ⟨readPoleGrowth.mp h54,
    readOrderGrowth.mp h55,
    readTurn.mp h62,
    readPlacement.mp h92,
    readCase103.mp h103,
    readCase104.mp h104,
    readCase105.mp h105,
    readCase111.mp h111,
    readCase141.mp h141,
    readCase152.mp h152⟩
  exact OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1.paintedClaim.choose_spec.mpr (paint_equivalence.mpr GraphMinor.GM19.gm19_main)
