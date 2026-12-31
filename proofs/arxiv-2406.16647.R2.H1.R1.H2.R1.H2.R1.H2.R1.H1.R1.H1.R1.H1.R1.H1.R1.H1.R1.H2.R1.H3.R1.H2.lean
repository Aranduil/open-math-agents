import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
def deleteEdges (G : Hypergraph α β) (F : Set β) : Hypergraph α β where
  vertexSet := G.vertexSet
  edgeSet := G.edgeSet \ F
  Inc e v := G.Inc e v ∧ e ∉ F
  vertex_mem_of_inc _ _ h := G.vertex_mem_of_inc h.1
  edge_mem_of_inc _ _ h := ⟨G.edge_mem_of_inc h.1, h.2⟩
  vertexSet_finite := G.vertexSet_finite
  edgeSet_finite := G.edgeSet_finite.subset Set.sdiff_subset
def IsGraph (G : Hypergraph α β) : Prop :=
  ∀ e ∈ G.edgeSet, (G.ends e).Nonempty ∧ (G.ends e).ncard ≤ 2
structure IsSeparation (G G₁ G₂ : Hypergraph α β) : Prop where
  left_le : G₁ ≤ G
  right_le : G₂ ≤ G
  union_eq : G₁ ∪ G₂ = G
  edgeSet_inter_eq : (G₁ ∩ G₂).edgeSet = ∅
noncomputable def separationOrder (G₁ G₂ : Hypergraph α β) : ℕ := (G₁ ∩ G₂).vertexSet.ncard
def skeleton (G : Hypergraph α β) : SimpleGraph α where
  Adj x y := x ≠ y ∧ ∃ e, G.Inc e x ∧ G.Inc e y
  symm := ⟨fun _ _ ⟨hxy, e, hx, hy⟩ ↦ ⟨hxy.symm, e, hy, hx⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
end Hypergraph
end GraphMinor
end
section
namespace GraphMinor
namespace Hypergraph
variable {α β : Type}
def deleteVertices (G : Hypergraph α β) (X : Set α) : Hypergraph α β where
  vertexSet := G.vertexSet \ X
  edgeSet := {e ∈ G.edgeSet | ∀ v ∈ X, ¬ G.Inc e v}
  Inc e v := G.Inc e v ∧ ∀ w ∈ X, ¬ G.Inc e w
  vertex_mem_of_inc _ _ h := ⟨G.vertex_mem_of_inc h.1, fun hv ↦ h.2 _ hv h.1⟩
  edge_mem_of_inc _ _ h := ⟨G.edge_mem_of_inc h.1, h.2⟩
  vertexSet_finite := G.vertexSet_finite.subset Set.sdiff_subset
  edgeSet_finite := G.edgeSet_finite.subset fun _ h ↦ h.1
instance : Bot (Hypergraph α β) where
  bot :=
    { vertexSet := ∅
      edgeSet := ∅
      Inc := fun _ _ ↦ False
      vertex_mem_of_inc := fun _ _ h ↦ h.elim
      edge_mem_of_inc := fun _ _ h ↦ h.elim
      vertexSet_finite := Set.finite_empty
      edgeSet_finite := Set.finite_empty }
end Hypergraph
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
noncomputable def edgeSize (G : Hypergraph α β) (e : β) : ℕ :=
  (G.ends e).ncard
def edgeHypergraph (G : Hypergraph α β) (e : β) : Hypergraph α β where
  vertexSet := G.ends e
  edgeSet := {e}
  Inc e' v := e' = e ∧ G.Inc e v
  vertex_mem_of_inc _ _ h := h.2
  edge_mem_of_inc _ _ h := h.1
  vertexSet_finite := G.vertexSet_finite.subset fun _ h ↦ G.vertex_mem_of_inc h
  edgeSet_finite := Set.finite_singleton e
def vertexHypergraph (v : α) : Hypergraph α β where
  vertexSet := {v}
  edgeSet := ∅
  Inc _ _ := False
  vertex_mem_of_inc _ _ h := h.elim
  edge_mem_of_inc _ _ h := h.elim
  vertexSet_finite := Set.finite_singleton v
  edgeSet_finite := Set.finite_empty
def IsNonNull (G : Hypergraph α β) : Prop :=
  G.vertexSet.Nonempty ∨ G.edgeSet.Nonempty
def IsExtreme (𝒯 : Set (Hypergraph α β × Hypergraph α β)) (A B : Hypergraph α β) : Prop :=
  (A, B) ∈ 𝒯 ∧ ∀ ⦃A' B' : Hypergraph α β⦄, (A', B') ∈ 𝒯 → A ≤ A' → B' ≤ B → A' = A ∧ B' = B
end GM10
end GraphMinor
end
section
namespace GraphMinor
open Graph
variable {α β α' β' : Type}
def GraphConnected (K : Graph α β) : Prop :=
  V(K).Nonempty ∧ ∀ x ∈ V(K), ∀ y ∈ V(K), Relation.ReflTransGen K.Adj x y
def Hypergraph.ofGraph (G : Graph α β) (hV : V(G).Finite) (hE : E(G).Finite) :
    Hypergraph α β where
  vertexSet := V(G)
  edgeSet := E(G)
  Inc := G.Inc
  vertex_mem_of_inc _ _ h := h.vertex_mem
  edge_mem_of_inc _ _ h := h.edge_mem
  vertexSet_finite := hV
  edgeSet_finite := hE
end GraphMinor
end
section
namespace GraphMinor.GM10
open Graph SimpleGraph Hypergraph
variable {α β α' ι : Type}
def deleteVerticesTangle (G : Hypergraph α β) (W : Set α)
    (𝒯 : Set (Hypergraph α β × Hypergraph α β)) (θ : ℕ) :
    Set (Hypergraph α β × Hypergraph α β) :=
  {p' | (G.deleteVertices W).IsSeparation p'.1 p'.2 ∧ separationOrder p'.1 p'.2 < θ - W.ncard ∧
    ∃ p ∈ 𝒯, W ⊆ (p.1 ∩ p.2).vertexSet ∧
      p.1.deleteVertices W = p'.1 ∧ p.2.deleteVertices W = p'.2}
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
def ClosedCylinder : Set (ℝ × Circle) :=
  Set.Icc (1 : ℝ) 2 ×ˢ Set.univ
def mobiusSetoid : Setoid (unitInterval × unitInterval) :=
  Relation.EqvGen.setoid fun p q => p.1 = 0 ∧ q.1 = 1 ∧ q.2 = unitInterval.symm p.2
abbrev MobiusBand : Type :=
  Quotient mobiusSetoid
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
def subBd {S : Type} [TopologicalSpace S] (Δ : Set S) : Set S :=
  closure Δ ∩ closure (Set.univ \ Δ)
def IsClosedDisc {S : Type} [TopologicalSpace S] (Δ : Set S) : Prop :=
  Nonempty (ClosedUnitDisc ≃ₜ Δ)
def discBd {S : Type} [TopologicalSpace S] (Δ : Set S) : Set S :=
  Subtype.val '' (bd Δ)
def IsOpenDisc {S : Type} [TopologicalSpace S] (Λ : Set S) : Prop :=
  IsOpen Λ ∧ Nonempty (OpenUnitDisc ≃ₜ Λ)
def IsLineWithEnds {S : Type} [TopologicalSpace S] (L : Set S) (u v : S) : Prop :=
  ∃ f : unitInterval ≃ₜ L, (f 0).1 = u ∧ (f 1).1 = v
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
def A (Γ : Drawing S) : Set (Set S) :=
  (fun v : S => ({v} : Set S)) '' Γ.V ∪ Γ.E ∪ Γ.R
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
def toHypergraph (Γ : Drawing S) : Hypergraph S (Set S) where
  vertexSet := Γ.V
  edgeSet := Γ.E
  Inc e v := e ∈ Γ.E ∧ v ∈ Γ.V ∧ v ∈ closure e
  vertex_mem_of_inc _ _ h := h.2.1
  edge_mem_of_inc _ _ h := h.1
  vertexSet_finite := Γ.finite_V
  edgeSet_finite := Γ.finite_edges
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
def E (Γ : Painting S) : Set (Set S) :=
  arcComponentsIn (Γ.U \ Γ.V)
def R (Γ : Painting S) : Set (Set S) :=
  componentsIn (Set.univ \ Γ.U)
def toHypergraph (Γ : Painting S) : Hypergraph S (Set S) where
  vertexSet := Γ.V
  edgeSet := Γ.E
  Inc e v := e ∈ Γ.E ∧ v ∈ Γ.V ∧ v ∈ closure e
  vertex_mem_of_inc _ _ h := h.2.1
  edge_mem_of_inc _ _ h := h.1
  vertexSet_finite := Γ.finite_V
  edgeSet_finite := Γ.finite_edges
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
namespace GraphMinor.Surface
open Set Topology

def IsSphere (S : Type) [TopologicalSpace S] : Prop :=
  Nonempty (S ≃ₜ OnePoint EuclideanPlane)
def DiscBoundaryStatement : Prop :=
  ∀ {S : Type} [TopologicalSpace S] (Δ : Set S) (φ : ClosedUnitDisc ≃ₜ Δ),
    discBd Δ = (fun x => (φ x).1) '' {x | x.1 ∈ UnitCircle}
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
def EpsteinStatement : Prop :=
  ∀ (S : Type) [TopologicalSpace S] (Z F : Set S), IsSurface S → ConnectedSpace S →
    IsOArc F → F ⊆ Z → Disjoint F (bd S) →
    (IsNullHomotopicOArcIn Z F → ∃ Δ : Set S, Δ ⊆ Z ∧ IsClosedDisc Δ ∧ discBd Δ = F) ∧
    ((∃ Δ : Set S, Δ ⊆ Z ∧ IsClosedDisc Δ ∧ F ⊆ Δ) → IsNullHomotopicOArcIn Z F) ∧
    (∀ Δ₁ Δ₂ : Set S, IsClosedDisc Δ₁ → IsClosedDisc Δ₂ → discBd Δ₁ = F → discBd Δ₂ = F →
      ¬ IsSphere S → Δ₁ = Δ₂)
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
  exists_bdMatch_closedInner : ∀ {F F' : Set ℂ} (hF : Nonempty (Circle ≃ₜ F))
      (hF' : Nonempty (Circle ≃ₜ F')) {h₀ k₀ : ℂ → ℂ} (m : BdMatch F F' h₀ k₀),
      ∃ ψ χ : ℂ → ℂ, BdMatch (closedInner F) (closedInner F') ψ χ ∧ EqOn ψ h₀ F
  jordan_complex : ∀ {F : Set ℂ} (φ : Circle ≃ₜ F),
      ∃ A B, IsJordanSplit F A B ∧ Bornology.IsBounded A ∧ ¬ Bornology.IsBounded B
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
  exact ⟨f13,f16,f20⟩
class BoundaryInput : Prop where
  epstein : GraphMinor.Surface.EpsteinStatement
end
section
variable [sf : SurfaceFacts] [ep : BoundaryInput]
include sf ep
open SurfaceFacts BoundaryInput
section
namespace GraphMinor
variable {α β ι : Type}
namespace Hypergraph
@[simp]
theorem union_vertexSet (G₁ G₂ : Hypergraph α β) :
    (G₁ ∪ G₂).vertexSet = G₁.vertexSet ∪ G₂.vertexSet := rfl
@[simp]
theorem union_edgeSet (G₁ G₂ : Hypergraph α β) :
    (G₁ ∪ G₂).edgeSet = G₁.edgeSet ∪ G₂.edgeSet := rfl
@[simp]
theorem union_inc (G₁ G₂ : Hypergraph α β) (e : β) (v : α) :
    (G₁ ∪ G₂).Inc e v ↔ G₁.Inc e v ∨ G₂.Inc e v := Iff.rfl
@[simp]
theorem inter_vertexSet (G₁ G₂ : Hypergraph α β) :
    (G₁ ∩ G₂).vertexSet = G₁.vertexSet ∩ G₂.vertexSet := rfl
@[simp]
theorem inter_edgeSet (G₁ G₂ : Hypergraph α β) :
    (G₁ ∩ G₂).edgeSet = G₁.edgeSet ∩ G₂.edgeSet := rfl
@[simp]
theorem inter_inc (G₁ G₂ : Hypergraph α β) (e : β) (v : α) :
    (G₁ ∩ G₂).Inc e v ↔ G₁.Inc e v ∧ G₂.Inc e v := Iff.rfl
theorem inter_comm (G₁ G₂ : Hypergraph α β) : G₁ ∩ G₂ = G₂ ∩ G₁ :=
  Hypergraph.ext (Set.inter_comm _ _) (Set.inter_comm _ _) (funext₂ fun _ _ ↦ propext and_comm)
theorem union_comm (G₁ G₂ : Hypergraph α β) : G₁ ∪ G₂ = G₂ ∪ G₁ :=
  Hypergraph.ext (Set.union_comm _ _) (Set.union_comm _ _) (funext₂ fun _ _ ↦ propext or_comm)
theorem IsSeparation.symm {G G₁ G₂ : Hypergraph α β} (h : G.IsSeparation G₁ G₂) :
    G.IsSeparation G₂ G₁ where
  left_le := h.right_le
  right_le := h.left_le
  union_eq := (union_comm G₂ G₁).trans h.union_eq
  edgeSet_inter_eq := by rw [inter_comm, h.edgeSet_inter_eq]
end Hypergraph
namespace GM04
open Hypergraph
end GM04
end GraphMinor
end
section
namespace GraphMinor.GM10
open Hypergraph
variable {α β : Type}
@[simp]
theorem bot_inc (e : β) (v : α) : ¬ (⊥ : Hypergraph α β).Inc e v := id
theorem isNonNull_iff_ne_bot (G : Hypergraph α β) : IsNonNull G ↔ G ≠ ⊥ := by
  unfold IsNonNull
  constructor
  · rintro (⟨v, hv⟩ | ⟨e, he⟩) rfl
    · exact hv
    · exact he
  · intro h
    by_contra! hc
    apply h
    refine Hypergraph.ext hc.1 hc.2 ?_
    funext e v
    simp only [bot_inc, eq_iff_iff, iff_false]
    intro hinc
    have he : e ∈ (∅ : Set β) := hc.2 ▸ G.edge_mem_of_inc hinc
    exact he
@[simp]
theorem union_vertexSet (G₁ G₂ : Hypergraph α β) :
    (G₁ ∪ G₂).vertexSet = G₁.vertexSet ∪ G₂.vertexSet := rfl
@[simp]
theorem union_edgeSet (G₁ G₂ : Hypergraph α β) :
    (G₁ ∪ G₂).edgeSet = G₁.edgeSet ∪ G₂.edgeSet := rfl
@[simp]
theorem union_inc (G₁ G₂ : Hypergraph α β) (e : β) (v : α) :
    (G₁ ∪ G₂).Inc e v ↔ G₁.Inc e v ∨ G₂.Inc e v := Iff.rfl
@[simp]
theorem inter_vertexSet (G₁ G₂ : Hypergraph α β) :
    (G₁ ∩ G₂).vertexSet = G₁.vertexSet ∩ G₂.vertexSet := rfl
@[simp]
theorem inter_edgeSet (G₁ G₂ : Hypergraph α β) :
    (G₁ ∩ G₂).edgeSet = G₁.edgeSet ∩ G₂.edgeSet := rfl
@[simp]
theorem inter_inc (G₁ G₂ : Hypergraph α β) (e : β) (v : α) :
    (G₁ ∩ G₂).Inc e v ↔ G₁.Inc e v ∧ G₂.Inc e v := Iff.rfl
theorem union_comm (G₁ G₂ : Hypergraph α β) : G₁ ∪ G₂ = G₂ ∪ G₁ := by
  apply Hypergraph.ext <;> ext <;> simp [Set.union_comm, or_comm]
theorem union_assoc (G₁ G₂ G₃ : Hypergraph α β) : G₁ ∪ G₂ ∪ G₃ = G₁ ∪ (G₂ ∪ G₃) := by
  apply Hypergraph.ext <;> ext <;> simp [Set.union_assoc, or_assoc]
theorem union_self (G : Hypergraph α β) : G ∪ G = G := by
  apply Hypergraph.ext <;> ext <;> simp
theorem inter_comm (G₁ G₂ : Hypergraph α β) : G₁ ∩ G₂ = G₂ ∩ G₁ := by
  apply Hypergraph.ext <;> ext <;> simp [Set.inter_comm, and_comm]
theorem inc_iff_of_le {H G : Hypergraph α β} (h : H ≤ G) {e : β} {v : α} (he : e ∈ H.edgeSet) :
    H.Inc e v ↔ G.Inc e v := by
  have := Set.ext_iff.1 (h.ends_eq e he) v
  exact this.symm
theorem inc_of_le {H G : Hypergraph α β} (h : H ≤ G) {e : β} {v : α} (hinc : H.Inc e v) :
    G.Inc e v :=
  (inc_iff_of_le h (H.edge_mem_of_inc hinc)).1 hinc
theorem eq_of_le_of_vertexSet_eq_of_edgeSet_eq {H₁ H₂ G : Hypergraph α β}
    (h₁ : H₁ ≤ G) (h₂ : H₂ ≤ G) (hV : H₁.vertexSet = H₂.vertexSet)
    (hE : H₁.edgeSet = H₂.edgeSet) : H₁ = H₂ := by
  refine Hypergraph.ext hV hE ?_
  funext e v
  apply propext
  by_cases he : e ∈ H₁.edgeSet
  · rw [inc_iff_of_le h₁ he, inc_iff_of_le h₂ (hE ▸ he)]
  · constructor <;> intro h
    · exact (he (H₁.edge_mem_of_inc h)).elim
    · exact (he (hE.symm ▸ H₂.edge_mem_of_inc h)).elim
theorem le_iff_of_le {H₁ H₂ G : Hypergraph α β} (h₁ : H₁ ≤ G) (h₂ : H₂ ≤ G) :
    H₁ ≤ H₂ ↔ H₁.vertexSet ⊆ H₂.vertexSet ∧ H₁.edgeSet ⊆ H₂.edgeSet := by
  refine ⟨fun h ↦ ⟨h.vertexSet_subset, h.edgeSet_subset⟩, fun ⟨hV, hE⟩ ↦ ⟨hV, hE, fun e he ↦ ?_⟩⟩
  rw [← h₂.ends_eq e (hE he), ← h₁.ends_eq e he]
theorem union_le {H₁ H₂ G : Hypergraph α β} (h₁ : H₁ ≤ G) (h₂ : H₂ ≤ G) : H₁ ∪ H₂ ≤ G where
  vertexSet_subset := Set.union_subset h₁.vertexSet_subset h₂.vertexSet_subset
  edgeSet_subset := Set.union_subset h₁.edgeSet_subset h₂.edgeSet_subset
  ends_eq e he := by
    ext v
    simp only [ends, Set.mem_ofPred_eq, union_inc]
    rcases he with he₁ | he₂
    · exact ⟨fun h ↦ Or.inl ((inc_iff_of_le h₁ he₁).2 h),
        fun h ↦ h.elim (inc_of_le h₁) (inc_of_le h₂)⟩
    · exact ⟨fun h ↦ Or.inr ((inc_iff_of_le h₂ he₂).2 h),
        fun h ↦ h.elim (inc_of_le h₁) (inc_of_le h₂)⟩
theorem le_union_left {H₁ H₂ G : Hypergraph α β} (h₁ : H₁ ≤ G) (h₂ : H₂ ≤ G) :
    H₁ ≤ H₁ ∪ H₂ :=
  (le_iff_of_le h₁ (union_le h₁ h₂)).2 ⟨Set.subset_union_left, Set.subset_union_left⟩
theorem le_union_right {H₁ H₂ G : Hypergraph α β} (h₁ : H₁ ≤ G) (h₂ : H₂ ≤ G) :
    H₂ ≤ H₁ ∪ H₂ :=
  (le_iff_of_le h₂ (union_le h₁ h₂)).2 ⟨Set.subset_union_right, Set.subset_union_right⟩
theorem inter_le {H₁ H₂ G : Hypergraph α β} (h₁ : H₁ ≤ G) (h₂ : H₂ ≤ G) : H₁ ∩ H₂ ≤ G where
  vertexSet_subset := Set.inter_subset_left.trans h₁.vertexSet_subset
  edgeSet_subset := Set.inter_subset_left.trans h₁.edgeSet_subset
  ends_eq e he := by
    ext v
    simp only [ends, Set.mem_ofPred_eq, inter_inc]
    rw [inc_iff_of_le h₁ he.1, inc_iff_of_le h₂ he.2, and_self]
theorem eq_of_le_of_ncard_eq {H₁ H₂ : Hypergraph α β} (h : H₁ ≤ H₂)
    (hV : H₂.vertexSet.ncard ≤ H₁.vertexSet.ncard)
    (hE : H₂.edgeSet.ncard ≤ H₁.edgeSet.ncard) : H₁ = H₂ := by
  have hV_eq : H₁.vertexSet = H₂.vertexSet :=
    Set.eq_of_subset_of_ncard_le h.vertexSet_subset hV H₂.vertexSet_finite
  have hE_eq : H₁.edgeSet = H₂.edgeSet :=
    Set.eq_of_subset_of_ncard_le h.edgeSet_subset hE H₂.edgeSet_finite
  exact eq_of_le_of_vertexSet_eq_of_edgeSet_eq h le_rfl hV_eq hE_eq






theorem separationOrder_comm (A B : Hypergraph α β) :
    separationOrder A B = separationOrder B A := by
  simp [separationOrder, Set.inter_comm]
theorem _root_.GraphMinor.Hypergraph.IsSeparation.vertexSet_union {G A B : Hypergraph α β}
    (h : G.IsSeparation A B) : A.vertexSet ∪ B.vertexSet = G.vertexSet :=
  congrArg Hypergraph.vertexSet h.union_eq
theorem _root_.GraphMinor.Hypergraph.IsSeparation.edgeSet_union {G A B : Hypergraph α β}
    (h : G.IsSeparation A B) : A.edgeSet ∪ B.edgeSet = G.edgeSet :=
  congrArg Hypergraph.edgeSet h.union_eq
theorem _root_.GraphMinor.Hypergraph.IsSeparation.disjoint_edgeSet {G A B : Hypergraph α β}
    (h : G.IsSeparation A B) : Disjoint A.edgeSet B.edgeSet :=
  Set.disjoint_iff_inter_eq_empty.2 h.edgeSet_inter_eq
theorem _root_.GraphMinor.Hypergraph.IsSeparation.notMem_edgeSet_left {G A B : Hypergraph α β}
    (h : G.IsSeparation A B) {e : β} (he : e ∈ B.edgeSet) : e ∉ A.edgeSet :=
  Set.disjoint_right.1 h.disjoint_edgeSet he
theorem _root_.GraphMinor.Hypergraph.IsSeparation.notMem_edgeSet_right {G A B : Hypergraph α β}
    (h : G.IsSeparation A B) {e : β} (he : e ∈ A.edgeSet) : e ∉ B.edgeSet :=
  Set.disjoint_left.1 h.disjoint_edgeSet he
theorem isSeparation_iff_of_le {G A B : Hypergraph α β} (hA : A ≤ G) (hB : B ≤ G) :
    G.IsSeparation A B ↔
      A.vertexSet ∪ B.vertexSet = G.vertexSet ∧
      A.edgeSet ∪ B.edgeSet = G.edgeSet ∧
      A.edgeSet ∩ B.edgeSet = ∅ := by
  refine ⟨fun h ↦ ⟨h.vertexSet_union, h.edgeSet_union, h.edgeSet_inter_eq⟩,
    fun ⟨hV, hE, hI⟩ ↦ ⟨hA, hB, ?_, hI⟩⟩
  exact eq_of_le_of_vertexSet_eq_of_edgeSet_eq (union_le hA hB) le_rfl hV hE
theorem deleteEdges_le (G : Hypergraph α β) (F : Set β) : G.deleteEdges F ≤ G where
  vertexSet_subset := subset_rfl
  edgeSet_subset := Set.sdiff_subset
  ends_eq e he := by
    ext v
    simp [ends, deleteEdges, he.2]
theorem deleteVertices_le (G : Hypergraph α β) (X : Set α) : G.deleteVertices X ≤ G where
  vertexSet_subset := Set.sdiff_subset
  edgeSet_subset _ h := h.1
  ends_eq e he := by
    ext v
    exact ⟨fun h ↦ ⟨h, he.2⟩, fun h ↦ h.1⟩
theorem edgeHypergraph_le {G : Hypergraph α β} {e : β} (he : e ∈ G.edgeSet) :
    edgeHypergraph G e ≤ G where
  vertexSet_subset _ h := G.vertex_mem_of_inc h
  edgeSet_subset := Set.singleton_subset_iff.2 he
  ends_eq e' he' := by
    rcases Set.mem_singleton_iff.1 he' with rfl
    ext v
    simp [ends, edgeHypergraph]
theorem vertexHypergraph_le {G : Hypergraph α β} {v : α} (hv : v ∈ G.vertexSet) :
    (vertexHypergraph v : Hypergraph α β) ≤ G where
  vertexSet_subset := Set.singleton_subset_iff.2 hv
  edgeSet_subset := Set.empty_subset _
  ends_eq _ h := h.elim
theorem isSeparation_edgeHypergraph_deleteEdges {G : Hypergraph α β} {e : β}
    (he : e ∈ G.edgeSet) :
    G.IsSeparation (edgeHypergraph G e) (G.deleteEdges {e}) := by
  rw [isSeparation_iff_of_le (edgeHypergraph_le he) (deleteEdges_le G {e})]
  refine ⟨?_, ?_, ?_⟩
  · exact Set.union_eq_right.2 fun _ hv ↦ G.vertex_mem_of_inc hv
  · simpa [edgeHypergraph, deleteEdges] using Set.insert_sdiff_self_of_mem he
  · simp [edgeHypergraph, deleteEdges]
theorem separationOrder_edgeHypergraph_deleteEdges (G : Hypergraph α β) (e : β) :
    separationOrder (edgeHypergraph G e) (G.deleteEdges {e}) = edgeSize G e := by
  have : G.ends e ⊆ G.vertexSet := fun _ h ↦ G.vertex_mem_of_inc h
  simp [separationOrder, edgeHypergraph, deleteEdges, edgeSize, Set.inter_eq_left.2 this]
theorem isSeparation_vertexHypergraph_deleteVertices {G : Hypergraph α β} {v : α}
    (hv : v ∈ G.vertexSet) (hiso : ∀ e, ¬ G.Inc e v) :
    G.IsSeparation (vertexHypergraph v) (G.deleteVertices {v}) := by
  rw [isSeparation_iff_of_le (vertexHypergraph_le hv) (deleteVertices_le G {v})]
  refine ⟨?_, ?_, ?_⟩
  · simpa [vertexHypergraph, deleteVertices] using Set.insert_sdiff_self_of_mem hv
  · ext e
    simp [vertexHypergraph, deleteVertices, hiso e]
  · simp [vertexHypergraph, deleteVertices]
theorem separationOrder_vertexHypergraph_deleteVertices (G : Hypergraph α β) (v : α) :
    separationOrder (vertexHypergraph v) (G.deleteVertices {v}) = 0 := by
  simp [separationOrder, vertexHypergraph, deleteVertices]
theorem theorem_2_1_proof {G : Hypergraph α β} {θ : ℕ}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} (h𝒯 : IsTangle G θ 𝒯)
    {A B : Hypergraph α β} (hAB : (A, B) ∈ 𝒯) :
    (B, A) ∉ 𝒯 := by
  intro hBA
  have hsep := h𝒯.isSeparation hAB
  apply h𝒯.axiom2 hAB hAB hBA
  rw [union_self, hsep.union_eq]
theorem IsTangle.exists_isExtreme {G : Hypergraph α β} {θ : ℕ}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} (h𝒯 : IsTangle G θ 𝒯)
    {A₀ B₀ : Hypergraph α β} (h₀ : (A₀, B₀) ∈ 𝒯) :
    ∃ A B, IsExtreme 𝒯 A B ∧ A₀ ≤ A ∧ B ≤ B₀ := by
  let score (A B : Hypergraph α β) : ℕ :=
    A.vertexSet.ncard + A.edgeSet.ncard +
      (G.vertexSet.ncard - B.vertexSet.ncard) + (G.edgeSet.ncard - B.edgeSet.ncard)
  let S : Set ℕ := {n : ℕ | ∃ A B, (A, B) ∈ 𝒯 ∧ A₀ ≤ A ∧ B ≤ B₀ ∧ score A B = n}
  have hSne : S.Nonempty := ⟨score A₀ B₀, A₀, B₀, h₀, le_rfl, le_rfl, rfl⟩
  have hSbdd : BddAbove S := by
    refine ⟨2 * (G.vertexSet.ncard + G.edgeSet.ncard), ?_⟩
    rintro n ⟨A, B, hAB, -, -, rfl⟩
    have hV : A.vertexSet.ncard ≤ G.vertexSet.ncard :=
      Set.ncard_le_ncard (h𝒯.isSeparation hAB).left_le.vertexSet_subset G.vertexSet_finite
    have hE : A.edgeSet.ncard ≤ G.edgeSet.ncard :=
      Set.ncard_le_ncard (h𝒯.isSeparation hAB).left_le.edgeSet_subset G.edgeSet_finite
    dsimp [score]
    omega
  obtain ⟨A, B, hAB, hA₀, hB₀, hmax⟩ := Nat.sSup_mem hSne hSbdd
  refine ⟨A, B, ⟨hAB, ?_⟩, hA₀, hB₀⟩
  intro A' B' hA'B' hAA' hB'B
  have hle_score : score A' B' ≤ score A B := by
    rw [hmax]
    exact le_csSup hSbdd ⟨A', B', hA'B', hA₀.trans hAA', hB'B.trans hB₀, rfl⟩
  have hAV : A.vertexSet.ncard ≤ A'.vertexSet.ncard :=
    Set.ncard_le_ncard hAA'.vertexSet_subset A'.vertexSet_finite
  have hAE : A.edgeSet.ncard ≤ A'.edgeSet.ncard :=
    Set.ncard_le_ncard hAA'.edgeSet_subset A'.edgeSet_finite
  have hBV : B'.vertexSet.ncard ≤ B.vertexSet.ncard :=
    Set.ncard_le_ncard hB'B.vertexSet_subset B.vertexSet_finite
  have hBE : B'.edgeSet.ncard ≤ B.edgeSet.ncard :=
    Set.ncard_le_ncard hB'B.edgeSet_subset B.edgeSet_finite
  have hBGV : B.vertexSet.ncard ≤ G.vertexSet.ncard :=
    Set.ncard_le_ncard (h𝒯.isSeparation hAB).right_le.vertexSet_subset G.vertexSet_finite
  have hBGE : B.edgeSet.ncard ≤ G.edgeSet.ncard :=
    Set.ncard_le_ncard (h𝒯.isSeparation hAB).right_le.edgeSet_subset G.edgeSet_finite
  dsimp [score] at hle_score
  refine ⟨(eq_of_le_of_ncard_eq hAA' (by omega) (by omega)).symm,
    eq_of_le_of_ncard_eq hB'B (by omega) (by omega)⟩
theorem theorem_2_8_order {G : Hypergraph α β} {θ : ℕ}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} (h𝒯 : IsTangle G θ 𝒯)
    {A B : Hypergraph α β} (hext : IsExtreme 𝒯 A B) :
    separationOrder A B = θ - 1 := by
  have hAB := hext.1
  have hsep := h𝒯.isSeparation hAB
  have hord := h𝒯.order_lt hAB
  have hVA_ne := h𝒯.axiom3 hAB
  obtain ⟨v, hvG, hv_notA⟩ := Set.exists_of_ssubset
    (ssubset_of_subset_of_ne hsep.left_le.vertexSet_subset hVA_ne)
  have hvB : v ∈ B.vertexSet :=
    (hsep.vertexSet_union.symm ▸ hvG).resolve_left hv_notA
  let Kv : Hypergraph α β := vertexHypergraph v
  have hKv_le_B : Kv ≤ B := vertexHypergraph_le hvB
  have hKv_le_G : Kv ≤ G := vertexHypergraph_le hvG
  have hsep' : G.IsSeparation (A ∪ Kv) B := by
    rw [isSeparation_iff_of_le (union_le hsep.left_le hKv_le_G) hsep.right_le]
    refine ⟨?_, ?_, ?_⟩
    · change (A.vertexSet ∪ {v}) ∪ B.vertexSet = G.vertexSet
      rw [Set.union_assoc, Set.singleton_union, Set.insert_eq_of_mem hvB, hsep.vertexSet_union]
    · simp [union_edgeSet, Kv, vertexHypergraph, hsep.edgeSet_union]
    · simpa [union_edgeSet, Kv, vertexHypergraph] using hsep.edgeSet_inter_eq
  have hAK_not : (A ∪ Kv, B) ∉ 𝒯 := by
    intro hm
    have hAK_eq := (hext.2 hm (le_union_left hsep.left_le hKv_le_G) le_rfl).1
    have hvA : v ∈ A.vertexSet := by
      rw [← hAK_eq]
      exact Or.inr (Set.mem_singleton v)
    exact hv_notA hvA
  have hBAK_not : (B, A ∪ Kv) ∉ 𝒯 := by
    intro hm
    apply h𝒯.axiom2 hAB hAB hm
    rw [union_self, hsep.union_eq]
  have hord_ge : θ ≤ separationOrder (A ∪ Kv) B := by
    by_contra! hlt
    rcases h𝒯.axiom1 hsep' hlt with h | h
    · exact hAK_not h
    · exact hBAK_not h
  have hset_eq : ((A ∪ Kv) ∩ B).vertexSet = insert v (A ∩ B).vertexSet := by
    ext x
    simp only [inter_vertexSet, union_vertexSet, Kv, vertexHypergraph, Set.mem_inter_iff,
      Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨hxA | rfl, hxB⟩
      · exact Or.inr ⟨hxA, hxB⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨hxA, hxB⟩)
      · exact ⟨Or.inr rfl, hvB⟩
      · exact ⟨Or.inl hxA, hxB⟩
  have hv_notAB : v ∉ (A ∩ B).vertexSet := fun h ↦ hv_notA h.1
  have hcard : separationOrder (A ∪ Kv) B = separationOrder A B + 1 := by
    rw [separationOrder, hset_eq, Set.ncard_insert_of_notMem hv_notAB (A ∩ B).vertexSet_finite,
      separationOrder]
  omega
theorem theorem_2_8_separation {G : Hypergraph α β} {θ : ℕ}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} (h𝒯 : IsTangle G θ 𝒯)
    {A B B₁ B₂ : Hypergraph α β} (hext : IsExtreme 𝒯 A B) (hB : B.IsSeparation B₁ B₂) :
    (B₁ ≤ A ∩ B ∧ B₂ = B) ∨ (B₂ ≤ A ∩ B ∧ B₁ = B) ∨
      min (A ∩ B₁).vertexSet.ncard (A ∩ B₂).vertexSet.ncard < separationOrder B₁ B₂ := by
  have hAB := hext.1
  have hsep := h𝒯.isSeparation hAB
  have hB₁_G : B₁ ≤ G := hB.left_le.trans hsep.right_le
  have hB₂_G : B₂ ≤ G := hB.right_le.trans hsep.right_le
  have hsep1 : G.IsSeparation (A ∪ B₁) B₂ := by
    rw [isSeparation_iff_of_le (union_le hsep.left_le hB₁_G) hB₂_G]
    refine ⟨?_, ?_, ?_⟩
    · rw [union_vertexSet, Set.union_assoc, hB.vertexSet_union, hsep.vertexSet_union]
    · rw [union_edgeSet, Set.union_assoc, hB.edgeSet_union, hsep.edgeSet_union]
    · ext e
      simp only [union_edgeSet, Set.mem_inter_iff, Set.mem_union, Set.mem_empty_iff_false,
        iff_false, not_and]
      rintro (heA | heB₁) heB₂
      · exact hsep.notMem_edgeSet_right heA (hB.right_le.edgeSet_subset heB₂)
      · exact hB.notMem_edgeSet_right heB₁ heB₂
  have hsep2 : G.IsSeparation (A ∪ B₂) B₁ := by
    rw [isSeparation_iff_of_le (union_le hsep.left_le hB₂_G) hB₁_G]
    refine ⟨?_, ?_, ?_⟩
    · rw [union_vertexSet, Set.union_assoc, Set.union_comm B₂.vertexSet, hB.vertexSet_union,
        hsep.vertexSet_union]
    · rw [union_edgeSet, Set.union_assoc, Set.union_comm B₂.edgeSet, hB.edgeSet_union,
        hsep.edgeSet_union]
    · ext e
      simp only [union_edgeSet, Set.mem_inter_iff, Set.mem_union, Set.mem_empty_iff_false,
        iff_false, not_and]
      rintro (heA | heB₂) heB₁
      · exact hsep.notMem_edgeSet_right heA (hB.left_le.edgeSet_subset heB₁)
      · exact hB.notMem_edgeSet_left heB₂ heB₁
  by_cases heq1 : A ∪ B₁ = A ∧ B₂ = B
  · left
    refine ⟨?_, heq1.2⟩
    have hB₁_A : B₁ ≤ A := heq1.1 ▸ le_union_right hsep.left_le hB₁_G
    exact (le_iff_of_le hB₁_G (inter_le hsep.left_le hsep.right_le)).2
      ⟨Set.subset_inter hB₁_A.vertexSet_subset hB.left_le.vertexSet_subset,
       Set.subset_inter hB₁_A.edgeSet_subset hB.left_le.edgeSet_subset⟩
  by_cases heq2 : A ∪ B₂ = A ∧ B₁ = B
  · right; left
    refine ⟨?_, heq2.2⟩
    have hB₂_A : B₂ ≤ A := heq2.1 ▸ le_union_right hsep.left_le hB₂_G
    exact (le_iff_of_le hB₂_G (inter_le hsep.left_le hsep.right_le)).2
      ⟨Set.subset_inter hB₂_A.vertexSet_subset hB.right_le.vertexSet_subset,
       Set.subset_inter hB₂_A.edgeSet_subset hB.right_le.edgeSet_subset⟩
  right; right
  have hnot1 : (A ∪ B₁, B₂) ∉ 𝒯 := fun hm ↦
    heq1 (hext.2 hm (le_union_left hsep.left_le hB₁_G) hB.right_le)
  have hnot2 : (A ∪ B₂, B₁) ∉ 𝒯 := fun hm ↦
    heq2 (hext.2 hm (le_union_left hsep.left_le hB₂_G) hB.left_le)
  have hnot_both : ¬ ((B₂, A ∪ B₁) ∈ 𝒯 ∧ (B₁, A ∪ B₂) ∈ 𝒯) := by
    rintro ⟨hm1, hm2⟩
    apply h𝒯.axiom2 hAB hm1 hm2
    rw [union_assoc, union_comm B₂ B₁, hB.union_eq, hsep.union_eq]
  have hord_AB : separationOrder A B = θ - 1 := theorem_2_8_order h𝒯 hext
  have h1_le : 1 ≤ θ := h𝒯.one_le
  have bound_of_not_swap : ∀ {C D : Hypergraph α β}, B.IsSeparation C D →
      G.IsSeparation (A ∪ C) D → (A ∪ C, D) ∉ 𝒯 → (D, A ∪ C) ∉ 𝒯 →
      (A ∩ C).vertexSet.ncard < separationOrder C D := by
    intro C D hCD hsepCD hnotCD hnotDC
    have hge : θ ≤ separationOrder (A ∪ C) D := by
      by_contra! hlt
      exact (h𝒯.axiom1 hsepCD hlt).elim hnotCD hnotDC
    have hsub : ((A ∪ C) ∩ D).vertexSet ⊆
        (C ∩ D).vertexSet ∪ ((A ∩ B).vertexSet \ (A ∩ C).vertexSet) := by
      intro v hv
      simp only [inter_vertexSet, union_vertexSet, Set.mem_inter_iff, Set.mem_union,
        Set.mem_sdiff] at hv ⊢
      rcases hv with ⟨hvA | hvC, hvD⟩
      · by_cases hvC : v ∈ C.vertexSet
        · exact Or.inl ⟨hvC, hvD⟩
        · exact Or.inr ⟨⟨hvA, hCD.right_le.vertexSet_subset hvD⟩, fun h ↦ hvC h.2⟩
      · exact Or.inl ⟨hvC, hvD⟩
    have hcard_union : ((A ∪ C) ∩ D).vertexSet.ncard ≤
        (C ∩ D).vertexSet.ncard + ((A ∩ B).vertexSet \ (A ∩ C).vertexSet).ncard :=
      (Set.ncard_le_ncard hsub
        ((C ∩ D).vertexSet_finite.union ((A ∩ B).vertexSet_finite.sdiff))).trans
        (Set.ncard_union_le _ _)
    have hAC_sub_AB : (A ∩ C).vertexSet ⊆ (A ∩ B).vertexSet :=
      Set.inter_subset_inter_right _ hCD.left_le.vertexSet_subset
    have hcard_diff : ((A ∩ B).vertexSet \ (A ∩ C).vertexSet).ncard =
        (A ∩ B).vertexSet.ncard - (A ∩ C).vertexSet.ncard :=
      Set.ncard_sdiff hAC_sub_AB (A ∩ C).vertexSet_finite
    have hAC_le : (A ∩ C).vertexSet.ncard ≤ (A ∩ B).vertexSet.ncard :=
      Set.ncard_le_ncard hAC_sub_AB (A ∩ B).vertexSet_finite
    rw [separationOrder] at hge hord_AB ⊢
    omega
  by_cases hm1 : (B₂, A ∪ B₁) ∈ 𝒯
  · have hm2 : (B₁, A ∪ B₂) ∉ 𝒯 := fun h ↦ hnot_both ⟨hm1, h⟩
    have hlt := bound_of_not_swap hB.symm hsep2 hnot2 hm2
    rw [separationOrder_comm] at hlt
    exact (min_le_right _ _).trans_lt hlt
  · have hlt := bound_of_not_swap hB hsep1 hnot1 hm1
    exact (min_le_left _ _).trans_lt hlt
theorem theorem_2_8_no_order_zero {G : Hypergraph α β} {θ : ℕ}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} (h𝒯 : IsTangle G θ 𝒯)
    {A B B₁ B₂ : Hypergraph α β} (hext : IsExtreme 𝒯 A B) (hB : B.IsSeparation B₁ B₂)
    (h1 : IsNonNull B₁) (h2 : IsNonNull B₂) :
    separationOrder B₁ B₂ ≠ 0 := by
  intro hord0
  have hV_inter : (B₁ ∩ B₂).vertexSet = ∅ :=
    (Set.ncard_eq_zero (B₁ ∩ B₂).vertexSet_finite).1 hord0
  rcases theorem_2_8_separation h𝒯 hext hB with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hlt
  · have hV₁ : B₁.vertexSet = ∅ := by
      rw [← Set.inter_eq_left.2 hB.left_le.vertexSet_subset]
      exact hV_inter
    have hE₁ : B₁.edgeSet = ∅ := by
      rw [← Set.inter_eq_left.2 hB.left_le.edgeSet_subset]
      exact hB.edgeSet_inter_eq
    rcases h1 with ⟨v, hv⟩ | ⟨e, he⟩
    · exact Set.notMem_empty v (hV₁ ▸ hv)
    · exact Set.notMem_empty e (hE₁ ▸ he)
  · have hV₂ : B₂.vertexSet = ∅ := by
      rw [← Set.inter_eq_right.2 hB.right_le.vertexSet_subset]
      exact hV_inter
    have hE₂ : B₂.edgeSet = ∅ := by
      rw [← Set.inter_eq_right.2 hB.right_le.edgeSet_subset]
      exact hB.edgeSet_inter_eq
    rcases h2 with ⟨v, hv⟩ | ⟨e, he⟩
    · exact Set.notMem_empty v (hV₂ ▸ hv)
    · exact Set.notMem_empty e (hE₂ ▸ he)
  · omega
theorem theorem_2_8_no_edge_ends_subset {G : Hypergraph α β} {θ : ℕ}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} (h𝒯 : IsTangle G θ 𝒯)
    {A B : Hypergraph α β} (hext : IsExtreme 𝒯 A B) {e : β} (heB : e ∈ B.edgeSet) :
    ¬ B.ends e ⊆ A.vertexSet := by
  intro hsub
  have hAB := hext.1
  have hsep := h𝒯.isSeparation hAB
  let Ke := edgeHypergraph B e
  have hsepB : B.IsSeparation Ke (B.deleteEdges {e}) :=
    isSeparation_edgeHypergraph_deleteEdges heB
  have hKe_not_le : ¬ Ke ≤ A ∩ B := by
    intro hle
    have heAB : e ∈ (A ∩ B).edgeSet := hle.edgeSet_subset (Set.mem_singleton e)
    exact hsep.notMem_edgeSet_left heB heAB.1
  have hBe_not_le : ¬ B.deleteEdges {e} ≤ A ∩ B := by
    intro hle
    have hVB : B.vertexSet ⊆ A.vertexSet :=
      hle.vertexSet_subset.trans Set.inter_subset_left
    have hVA : A.vertexSet = G.vertexSet := by
      rw [← hsep.vertexSet_union, Set.union_eq_left.2 hVB]
    exact h𝒯.axiom3 hAB hVA
  rcases theorem_2_8_separation h𝒯 hext hsepB with ⟨h1, _⟩ | ⟨h2, _⟩ | hlt
  · exact hKe_not_le h1
  · exact hBe_not_le h2
  · have hord : separationOrder Ke (B.deleteEdges {e}) = (B.ends e).ncard :=
      separationOrder_edgeHypergraph_deleteEdges B e
    have h1 : (A ∩ Ke).vertexSet = B.ends e := by
      simpa [Ke, edgeHypergraph] using Set.inter_eq_right.2 hsub
    have h2 : B.ends e ⊆ (A ∩ B.deleteEdges {e}).vertexSet :=
      Set.subset_inter hsub fun _ hv ↦ B.vertex_mem_of_inc hv
    have hle2 : (B.ends e).ncard ≤ (A ∩ B.deleteEdges {e}).vertexSet.ncard :=
      Set.ncard_le_ncard h2 (A ∩ B.deleteEdges {e}).vertexSet_finite
    rw [hord, h1] at hlt
    omega
theorem theorem_2_9_case_1 {G : Hypergraph α β} {θ : ℕ}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} (h𝒯 : IsTangle G θ 𝒯)
    {A₁ B₁ A₂ B₂ : Hypergraph α β} (h₁ : (A₁, B₁) ∈ 𝒯)
    (hsep₂ : G.IsSeparation A₂ B₂) (hord₂ : separationOrder A₂ B₂ < θ)
    (hV : B₁.vertexSet ⊆ B₂.vertexSet) :
    (A₂, B₂) ∈ 𝒯 := by
  by_contra hnot
  have hB₂A₂ : (B₂, A₂) ∈ 𝒯 := (h𝒯.axiom1 hsep₂ hord₂).resolve_left hnot
  obtain ⟨A, B, hext, hB₂A, hBA₂⟩ := h𝒯.exists_isExtreme hB₂A₂
  have hsepAB := h𝒯.isSeparation hext.1
  have hsep₁ := h𝒯.isSeparation h₁
  have hB₁_not_le_A : ¬ B₁ ≤ A := by
    intro hle
    apply h𝒯.axiom2 hext.1 h₁ h₁
    rw [union_assoc, union_self]
    exact eq_of_le_of_vertexSet_eq_of_edgeSet_eq (union_le hsepAB.left_le hsep₁.left_le) le_rfl
      (by
        rw [union_vertexSet, ← Set.union_eq_left.2 hle.vertexSet_subset, Set.union_assoc,
          Set.union_comm B₁.vertexSet A₁.vertexSet, hsep₁.vertexSet_union,
          Set.union_eq_right.2 hsepAB.left_le.vertexSet_subset])
      (by
        rw [union_edgeSet, ← Set.union_eq_left.2 hle.edgeSet_subset, Set.union_assoc,
          Set.union_comm B₁.edgeSet A₁.edgeSet, hsep₁.edgeSet_union,
          Set.union_eq_right.2 hsepAB.left_le.edgeSet_subset])
  have hVB₁_A : B₁.vertexSet ⊆ A.vertexSet := hV.trans hB₂A.vertexSet_subset
  have hEB₁_A : B₁.edgeSet ⊆ A.edgeSet := by
    intro e heB₁
    have heG : e ∈ G.edgeSet := hsep₁.right_le.edgeSet_subset heB₁
    have heAB : e ∈ A.edgeSet ∪ B.edgeSet := by rwa [hsepAB.edgeSet_union]
    rcases heAB with heA | heB
    · exact heA
    · exfalso
      apply theorem_2_8_no_edge_ends_subset h𝒯 hext heB
      rw [← hsepAB.right_le.ends_eq e heB, hsep₁.right_le.ends_eq e heB₁]
      exact Set.Subset.trans (fun _ hv ↦ B₁.vertex_mem_of_inc hv) hVB₁_A
  exact hB₁_not_le_A ((le_iff_of_le hsep₁.right_le hsepAB.left_le).2 ⟨hVB₁_A, hEB₁_A⟩)
theorem theorem_2_9_proof {G : Hypergraph α β} {θ : ℕ}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} (h𝒯 : IsTangle G θ 𝒯)
    {A₁ B₁ A₂ B₂ : Hypergraph α β} (h₁ : (A₁, B₁) ∈ 𝒯)
    (hsep₂ : G.IsSeparation A₂ B₂) (hord₂ : separationOrder A₂ B₂ < θ)
    (h : B₁.vertexSet ⊆ B₂.vertexSet ∨ A₂.vertexSet ⊆ A₁.vertexSet ∨
      (2 ≤ θ ∧ A₂.edgeSet ⊆ A₁.edgeSet)) :
    (A₂, B₂) ∈ 𝒯 := by
  rcases h with hV | hV | ⟨hθ, hE⟩
  · exact theorem_2_9_case_1 h𝒯 h₁ hsep₂ hord₂ hV
  · by_contra hnot
    have hB₂A₂ : (B₂, A₂) ∈ 𝒯 := (h𝒯.axiom1 hsep₂ hord₂).resolve_left hnot
    have hsep₁ := (h𝒯.isSeparation h₁).symm
    have hord₁ : separationOrder B₁ A₁ < θ := by
      rw [separationOrder_comm]
      exact h𝒯.order_lt h₁
    have hB₁A₁ : (B₁, A₁) ∈ 𝒯 := theorem_2_9_case_1 h𝒯 hB₂A₂ hsep₁ hord₁ hV
    exact theorem_2_1_proof h𝒯 h₁ hB₁A₁
  · by_contra hnot
    have hB₂A₂ : (B₂, A₂) ∈ 𝒯 := (h𝒯.axiom1 hsep₂ hord₂).resolve_left hnot
    obtain ⟨A, B, hext, hB₂A, hBA₂⟩ := h𝒯.exists_isExtreme hB₂A₂
    have hsepAB := h𝒯.isSeparation hext.1
    have hsep₁ := h𝒯.isSeparation h₁
    have hB_not_le_A₁ : ¬ B ≤ A₁ := by
      intro hle
      apply h𝒯.axiom2 hext.1 h₁ h₁
      rw [union_assoc, union_self]
      exact eq_of_le_of_vertexSet_eq_of_edgeSet_eq (union_le hsepAB.left_le hsep₁.left_le) le_rfl
        (by
          rw [union_vertexSet, ← Set.union_eq_right.2 hle.vertexSet_subset, ← Set.union_assoc,
            hsepAB.vertexSet_union, Set.union_eq_left.2 hsep₁.left_le.vertexSet_subset])
        (by
          rw [union_edgeSet, ← Set.union_eq_right.2 hle.edgeSet_subset, ← Set.union_assoc,
            hsepAB.edgeSet_union, Set.union_eq_left.2 hsep₁.left_le.edgeSet_subset])
    have hEB_A₁ : B.edgeSet ⊆ A₁.edgeSet := hBA₂.edgeSet_subset.trans hE
    have hVB_not_sub : ¬ B.vertexSet ⊆ A₁.vertexSet := fun hV ↦
      hB_not_le_A₁ ((le_iff_of_le hsepAB.right_le hsep₁.left_le).2 ⟨hV, hEB_A₁⟩)
    obtain ⟨v, hvB, hv_notA₁⟩ := Set.not_subset.1 hVB_not_sub
    have hisoB : ∀ e, ¬ B.Inc e v := by
      intro e hinc
      have heA₁ : e ∈ A₁.edgeSet := hEB_A₁ (B.edge_mem_of_inc hinc)
      have hincG : G.Inc e v := inc_of_le hsepAB.right_le hinc
      have hincA₁ : A₁.Inc e v := (inc_iff_of_le hsep₁.left_le heA₁).2 hincG
      exact hv_notA₁ (A₁.vertex_mem_of_inc hincA₁)
    let Kv : Hypergraph α β := vertexHypergraph v
    have hsepBv : B.IsSeparation Kv (B.deleteVertices {v}) :=
      isSeparation_vertexHypergraph_deleteVertices hvB hisoB
    have hordBv : separationOrder Kv (B.deleteVertices {v}) = 0 :=
      separationOrder_vertexHypergraph_deleteVertices B v
    have hKv_nn : IsNonNull Kv := Or.inl ⟨v, Set.mem_singleton v⟩
    have hBv_not_nn : ¬ IsNonNull (B.deleteVertices {v}) := fun hnn ↦
      theorem_2_8_no_order_zero h𝒯 hext hsepBv hKv_nn hnn hordBv
    rw [isNonNull_iff_ne_bot, not_not] at hBv_not_nn
    have hVB_eq : B.vertexSet = {v} := by
      have hdiff : B.vertexSet \ {v} = ∅ := congrArg Hypergraph.vertexSet hBv_not_nn
      exact Set.Subset.antisymm (Set.sdiff_eq_empty.1 hdiff) (Set.singleton_subset_iff.2 hvB)
    have hv_notA : v ∉ A.vertexSet := by
      intro hvA
      apply h𝒯.axiom3 hext.1
      rw [← hsepAB.vertexSet_union, hVB_eq, Set.union_eq_left.2 (Set.singleton_subset_iff.2 hvA)]
    have hAB_empty : (A ∩ B).vertexSet = ∅ := by
      simp [inter_vertexSet, hVB_eq, hv_notA]
    have hord0 : separationOrder A B = 0 := by
      simp [separationOrder, hAB_empty]
    have hord_eq := theorem_2_8_order h𝒯 hext
    omega
end GraphMinor.GM10
end
section
namespace GraphMinor.GM10
open Hypergraph

variable {α : Type} {β : Type}
private lemma subsingleton_ends_sdiff_of_isGraph {G : Hypergraph α β}
    (hG : G.IsGraph) {W : Set α} {e : β} (he : e ∈ G.edgeSet)
    {w : α} (hwW : w ∈ W) (hw_inc : G.Inc e w) :
    (G.ends e \ W).Subsingleton := by
  intro u hu v hv
  by_contra hne
  have hcard_le : (G.ends e).ncard ≤ 2 := (hG e he).2
  have hsub : {w, u, v} ⊆ G.ends e := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hw_inc
    · exact hu.1
    · exact hv.1
  have hwu : w ≠ u := fun h ↦ hu.2 (h ▸ hwW)
  have hwv : w ≠ v := fun h ↦ hv.2 (h ▸ hwW)
  have h3 : ({w, u, v} : Set α).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
    · simpa using hne
    · simp [hwu, hwv]
  have hle := Set.ncard_le_ncard hsub (G.vertexSet_finite.subset fun _ h ↦ G.vertex_mem_of_inc h)
  omega
private def liftDeleteVerticesLeft (G : Hypergraph α β) (W : Set α) (hW : W ⊆ G.vertexSet)
    (A' : Hypergraph α β) (hA' : A' ≤ G.deleteVertices W) : Hypergraph α β where
  vertexSet := A'.vertexSet ∪ W
  edgeSet := A'.edgeSet ∪
    {e ∈ G.edgeSet \ (G.deleteVertices W).edgeSet | G.ends e ⊆ A'.vertexSet ∪ W}
  Inc e v :=
    (e ∈ A'.edgeSet ∪
      {e ∈ G.edgeSet \ (G.deleteVertices W).edgeSet | G.ends e ⊆ A'.vertexSet ∪ W}) ∧
    G.Inc e v
  vertex_mem_of_inc e v h := by
    rcases h.1 with heA' | ⟨_, hsub⟩
    · have hinc_del : (G.deleteVertices W).Inc e v :=
        ⟨h.2, (hA'.edgeSet_subset heA').2⟩
      have hincA' : A'.Inc e v := (inc_iff_of_le hA' heA').2 hinc_del
      exact Or.inl (A'.vertex_mem_of_inc hincA')
    · exact hsub h.2
  edge_mem_of_inc _ _ h := h.1
  vertexSet_finite := A'.vertexSet_finite.union (G.vertexSet_finite.subset hW)
  edgeSet_finite :=
    A'.edgeSet_finite.union (G.edgeSet_finite.subset fun _ h ↦ h.1.1)
private def liftDeleteVerticesRight (G : Hypergraph α β) (W : Set α) (hW : W ⊆ G.vertexSet)
    (hG : G.IsGraph)
    {A' B' : Hypergraph α β} (hsep' : (G.deleteVertices W).IsSeparation A' B') :
    Hypergraph α β where
  vertexSet := B'.vertexSet ∪ W
  edgeSet := B'.edgeSet ∪
    {e ∈ G.edgeSet \ (G.deleteVertices W).edgeSet | ¬ G.ends e ⊆ A'.vertexSet ∪ W}
  Inc e v :=
    (e ∈ B'.edgeSet ∪
      {e ∈ G.edgeSet \ (G.deleteVertices W).edgeSet | ¬ G.ends e ⊆ A'.vertexSet ∪ W}) ∧
    G.Inc e v
  vertex_mem_of_inc e v h := by
    rcases h.1 with heB' | ⟨⟨heG, he_not_del⟩, hnot_sub⟩
    · have hinc_del : (G.deleteVertices W).Inc e v :=
        ⟨h.2, (hsep'.right_le.edgeSet_subset heB').2⟩
      have hincB' : B'.Inc e v := (inc_iff_of_le hsep'.right_le heB').2 hinc_del
      exact Or.inl (B'.vertex_mem_of_inc hincB')
    · by_cases hvW : v ∈ W
      · exact Or.inr hvW
      · have hw_ex : ∃ w ∈ W, G.Inc e w := by
          by_contra! hno
          exact he_not_del ⟨heG, hno⟩
        obtain ⟨w, hwW, hw_inc⟩ := hw_ex
        obtain ⟨u, hu_inc, hu_not⟩ := Set.not_subset.1 hnot_sub
        have huW : u ∉ W := fun h ↦ hu_not (Or.inr h)
        have hu_eq_v : u = v :=
          subsingleton_ends_sdiff_of_isGraph hG heG hwW hw_inc ⟨hu_inc, huW⟩ ⟨h.2, hvW⟩
        have hv_del : v ∈ (G.deleteVertices W).vertexSet := ⟨G.vertex_mem_of_inc h.2, hvW⟩
        have hvAB : v ∈ A'.vertexSet ∪ B'.vertexSet := hsep'.vertexSet_union.symm ▸ hv_del
        exact Or.inl (hvAB.resolve_left fun hvA' ↦ hu_not (Or.inl (hu_eq_v.symm ▸ hvA')))
  edge_mem_of_inc _ _ h := h.1
  vertexSet_finite := B'.vertexSet_finite.union (G.vertexSet_finite.subset hW)
  edgeSet_finite :=
    B'.edgeSet_finite.union (G.edgeSet_finite.subset fun _ h ↦ h.1.1)
private lemma deleteVertices_mono {G A : Hypergraph α β} (hA : A ≤ G) (W : Set α) :
    A.deleteVertices W ≤ G.deleteVertices W where
  vertexSet_subset := Set.sdiff_subset_sdiff hA.vertexSet_subset subset_rfl
  edgeSet_subset e he :=
    ⟨hA.edgeSet_subset he.1, fun v hvW hincG ↦
      he.2 v hvW ((inc_iff_of_le hA he.1).2 hincG)⟩
  ends_eq e he := by
    ext v
    simp only [Hypergraph.ends, Set.mem_ofPred_eq, deleteVertices]
    simp_rw [inc_iff_of_le hA he.1]
private lemma liftDeleteVerticesLeft_le {G : Hypergraph α β} {W : Set α}
    (hW : W ⊆ G.vertexSet) {A' : Hypergraph α β} (hA' : A' ≤ G.deleteVertices W) :
    liftDeleteVerticesLeft G W hW A' hA' ≤ G where
  vertexSet_subset :=
    Set.union_subset (hA'.vertexSet_subset.trans Set.sdiff_subset) hW
  edgeSet_subset :=
    Set.union_subset
      (hA'.edgeSet_subset.trans (deleteVertices_le G W).edgeSet_subset)
      (fun _ h ↦ h.1.1)
  ends_eq _ he := Set.ext fun _ ↦ ⟨fun h ↦ ⟨he, h⟩, fun h ↦ h.2⟩
private lemma liftDeleteVerticesRight_le {G : Hypergraph α β} {W : Set α}
    (hW : W ⊆ G.vertexSet) (hG : G.IsGraph)
    {A' B' : Hypergraph α β} (hsep' : (G.deleteVertices W).IsSeparation A' B') :
    liftDeleteVerticesRight G W hW hG hsep' ≤ G where
  vertexSet_subset :=
    Set.union_subset (hsep'.right_le.vertexSet_subset.trans Set.sdiff_subset) hW
  edgeSet_subset :=
    Set.union_subset
      (hsep'.right_le.edgeSet_subset.trans (deleteVertices_le G W).edgeSet_subset)
      (fun _ h ↦ h.1.1)
  ends_eq _ he := Set.ext fun _ ↦ ⟨fun h ↦ ⟨he, h⟩, fun h ↦ h.2⟩
private lemma liftDeleteVertices_isSeparation {G : Hypergraph α β} {W : Set α}
    (hW : W ⊆ G.vertexSet) (hG : G.IsGraph)
    {A' B' : Hypergraph α β} (hsep' : (G.deleteVertices W).IsSeparation A' B') :
    G.IsSeparation
      (liftDeleteVerticesLeft G W hW A' hsep'.left_le)
      (liftDeleteVerticesRight G W hW hG hsep') := by
  let A_pos := liftDeleteVerticesLeft G W hW A' hsep'.left_le
  let B_neg := liftDeleteVerticesRight G W hW hG hsep'
  have hA_le : A_pos ≤ G := liftDeleteVerticesLeft_le hW hsep'.left_le
  have hB_le : B_neg ≤ G := liftDeleteVerticesRight_le hW hG hsep'
  rw [isSeparation_iff_of_le hA_le hB_le]
  refine ⟨?_, ?_, ?_⟩
  · change (A'.vertexSet ∪ W) ∪ (B'.vertexSet ∪ W) = G.vertexSet
    have h1 : (A'.vertexSet ∪ W) ∪ (B'.vertexSet ∪ W) = (A'.vertexSet ∪ B'.vertexSet) ∪ W := by
      ext v; simp only [Set.mem_union]; tauto
    rw [h1, hsep'.vertexSet_union]
    exact Set.sdiff_union_of_subset hW
  · ext e
    simp only [A_pos, B_neg, liftDeleteVerticesLeft, liftDeleteVerticesRight, Set.mem_union,
      Set.mem_ofPred_eq, Set.mem_sdiff]
    constructor
    · rintro ((heA' | ⟨⟨heG, _⟩, _⟩) | (heB' | ⟨⟨heG, _⟩, _⟩))
      · exact (hsep'.left_le.edgeSet_subset heA').1
      · exact heG
      · exact (hsep'.right_le.edgeSet_subset heB').1
      · exact heG
    · intro heG
      by_cases he_del : e ∈ (G.deleteVertices W).edgeSet
      · rcases (hsep'.edgeSet_union.symm ▸ he_del) with heA' | heB'
        · exact Or.inl (Or.inl heA')
        · exact Or.inr (Or.inl heB')
      · by_cases hsub : G.ends e ⊆ A'.vertexSet ∪ W
        · exact Or.inl (Or.inr ⟨⟨heG, he_del⟩, hsub⟩)
        · exact Or.inr (Or.inr ⟨⟨heG, he_del⟩, hsub⟩)
  · ext e
    simp only [A_pos, B_neg, liftDeleteVerticesLeft, liftDeleteVerticesRight, Set.mem_inter_iff,
      Set.mem_union, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨heA' | ⟨⟨_, he_not⟩, hsub⟩, heB' | ⟨⟨_, he_not'⟩, hnot_sub⟩⟩
    · exact hsep'.notMem_edgeSet_right heA' heB'
    · exact he_not' (hsep'.left_le.edgeSet_subset heA')
    · exact he_not (hsep'.right_le.edgeSet_subset heB')
    · exact hnot_sub hsub
private lemma deleteVertices_liftDeleteVerticesLeft {G : Hypergraph α β} {W : Set α}
    (hW : W ⊆ G.vertexSet) {A' : Hypergraph α β} (hA' : A' ≤ G.deleteVertices W) :
    (liftDeleteVerticesLeft G W hW A' hA').deleteVertices W = A' := by
  let A_pos := liftDeleteVerticesLeft G W hW A' hA'
  have hAdel_le : A_pos.deleteVertices W ≤ G.deleteVertices W :=
    deleteVertices_mono (liftDeleteVerticesLeft_le hW hA') W
  have hdisj : Disjoint A'.vertexSet W :=
    Set.disjoint_left.2 fun _ hvA' hvW ↦ (hA'.vertexSet_subset hvA').2 hvW
  have hV : (A'.vertexSet ∪ W) \ W = A'.vertexSet :=
    Set.union_sdiff_cancel_right (Set.disjoint_iff.1 hdisj)
  have hE : (A_pos.deleteVertices W).edgeSet = A'.edgeSet := by
    ext e
    simp only [A_pos, deleteVertices, liftDeleteVerticesLeft, Set.mem_ofPred_eq, Set.mem_union,
      Set.mem_sdiff]
    constructor
    · rintro ⟨heA' | ⟨⟨heG, he_not_del⟩, _⟩, hnoW⟩
      · exact heA'
      · exfalso
        exact he_not_del ⟨heG, fun v hvW hincG ↦
          hnoW v hvW ⟨Or.inr ⟨⟨heG, he_not_del⟩, ‹_›⟩, hincG⟩⟩
    · intro heA'
      exact ⟨Or.inl heA', fun v hvW hinc ↦ (hA'.edgeSet_subset heA').2 v hvW hinc.2⟩
  exact eq_of_le_of_vertexSet_eq_of_edgeSet_eq hAdel_le hA' hV hE
private lemma deleteVertices_liftDeleteVerticesRight {G : Hypergraph α β} {W : Set α}
    (hW : W ⊆ G.vertexSet) (hG : G.IsGraph)
    {A' B' : Hypergraph α β} (hsep' : (G.deleteVertices W).IsSeparation A' B') :
    (liftDeleteVerticesRight G W hW hG hsep').deleteVertices W = B' := by
  let B_neg := liftDeleteVerticesRight G W hW hG hsep'
  have hBdel_le : B_neg.deleteVertices W ≤ G.deleteVertices W :=
    deleteVertices_mono (liftDeleteVerticesRight_le hW hG hsep') W
  have hdisj : Disjoint B'.vertexSet W :=
    Set.disjoint_left.2 fun _ hvB' hvW ↦ (hsep'.right_le.vertexSet_subset hvB').2 hvW
  have hV : (B'.vertexSet ∪ W) \ W = B'.vertexSet :=
    Set.union_sdiff_cancel_right (Set.disjoint_iff.1 hdisj)
  have hE : (B_neg.deleteVertices W).edgeSet = B'.edgeSet := by
    ext e
    simp only [B_neg, deleteVertices, liftDeleteVerticesRight, Set.mem_ofPred_eq, Set.mem_union,
      Set.mem_sdiff]
    constructor
    · rintro ⟨heB' | ⟨⟨heG, he_not_del⟩, _⟩, hnoW⟩
      · exact heB'
      · exfalso
        exact he_not_del ⟨heG, fun v hvW hincG ↦
          hnoW v hvW ⟨Or.inr ⟨⟨heG, he_not_del⟩, ‹_›⟩, hincG⟩⟩
    · intro heB'
      exact ⟨Or.inl heB', fun v hvW hinc ↦ (hsep'.right_le.edgeSet_subset heB').2 v hvW hinc.2⟩
  exact eq_of_le_of_vertexSet_eq_of_edgeSet_eq hBdel_le hsep'.right_le hV hE
private lemma liftDeleteVertices_separationOrder {G : Hypergraph α β} {W : Set α}
    (hW : W ⊆ G.vertexSet) (hG : G.IsGraph)
    {A' B' : Hypergraph α β} (hsep' : (G.deleteVertices W).IsSeparation A' B') :
    separationOrder
      (liftDeleteVerticesLeft G W hW A' hsep'.left_le)
      (liftDeleteVerticesRight G W hW hG hsep') =
      separationOrder A' B' + W.ncard := by
  have h_inter :
      ((liftDeleteVerticesLeft G W hW A' hsep'.left_le) ∩
        (liftDeleteVerticesRight G W hW hG hsep')).vertexSet =
      (A' ∩ B').vertexSet ∪ W := by
    ext v
    simp only [inter_vertexSet, liftDeleteVerticesLeft, liftDeleteVerticesRight,
      Set.mem_inter_iff, Set.mem_union]
    tauto
  have hdisj : Disjoint (A' ∩ B').vertexSet W :=
    Set.disjoint_left.2 fun _ hv hvW ↦ (hsep'.left_le.vertexSet_subset hv.1).2 hvW
  rw [separationOrder, h_inter,
    Set.ncard_union_eq hdisj (A' ∩ B').vertexSet_finite (G.vertexSet_finite.subset hW),
    separationOrder]
theorem theorem_8_5_proof {G : Hypergraph α β} (hG : G.IsGraph) {θ : ℕ}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} (h𝒯 : IsTangle G θ 𝒯)
    {W : Set α} (hW : W ⊆ G.vertexSet) (hW_lt : W.ncard < θ) :
    IsTangle (G.deleteVertices W) (θ - W.ncard) (deleteVerticesTangle G W 𝒯 θ) where
  one_le := by omega
  isSeparation _ _ h := h.1
  order_lt _ _ h := h.2.1
  axiom1 A' B' hsep' hord' := by
    let A_pos := liftDeleteVerticesLeft G W hW A' hsep'.left_le
    let B_neg := liftDeleteVerticesRight G W hW hG hsep'
    have hsep := liftDeleteVertices_isSeparation hW hG hsep'
    have hord : separationOrder A_pos B_neg < θ := by
      rw [liftDeleteVertices_separationOrder hW hG hsep']
      omega
    have hW_AB : W ⊆ (A_pos ∩ B_neg).vertexSet :=
      Set.subset_inter Set.subset_union_right Set.subset_union_right
    have hW_BA : W ⊆ (B_neg ∩ A_pos).vertexSet :=
      Set.subset_inter Set.subset_union_right Set.subset_union_right
    have hA_del : A_pos.deleteVertices W = A' :=
      deleteVertices_liftDeleteVerticesLeft hW hsep'.left_le
    have hB_del : B_neg.deleteVertices W = B' :=
      deleteVertices_liftDeleteVerticesRight hW hG hsep'
    rcases h𝒯.axiom1 hsep hord with hm | hm
    · exact Or.inl ⟨hsep', hord', ⟨(A_pos, B_neg), hm, hW_AB, hA_del, hB_del⟩⟩
    · exact Or.inr ⟨hsep'.symm, by rwa [separationOrder_comm],
        ⟨(B_neg, A_pos), hm, hW_BA, hB_del, hA_del⟩⟩
  axiom2 A₁' B₁' A₂' B₂' A₃' B₃' h₁ h₂ h₃ hU' := by
    let A₁_pos := liftDeleteVerticesLeft G W hW A₁' h₁.1.left_le
    let B₁_neg := liftDeleteVerticesRight G W hW hG h₁.1
    let A₂_pos := liftDeleteVerticesLeft G W hW A₂' h₂.1.left_le
    let B₂_neg := liftDeleteVerticesRight G W hW hG h₂.1
    let A₃_pos := liftDeleteVerticesLeft G W hW A₃' h₃.1.left_le
    let B₃_neg := liftDeleteVerticesRight G W hW hG h₃.1
    have lift_mem : ∀ {A' B' : Hypergraph α β} (h : (A', B') ∈ deleteVerticesTangle G W 𝒯 θ),
        (liftDeleteVerticesLeft G W hW A' h.1.left_le,
          liftDeleteVerticesRight G W hW hG h.1) ∈ 𝒯 := by
      intro A' B' h
      rcases h.2.2 with ⟨⟨A, B⟩, hm, hW_sub, hA_eq, hB_eq⟩
      dsimp only at hm hW_sub hA_eq hB_eq
      have hsep := liftDeleteVertices_isSeparation hW hG h.1
      have hord : separationOrder
          (liftDeleteVerticesLeft G W hW A' h.1.left_le)
          (liftDeleteVerticesRight G W hW hG h.1) < θ := by
        rw [liftDeleteVertices_separationOrder hW hG h.1]
        have := h.2.1
        omega
      have hVB : B.vertexSet ⊆ (liftDeleteVerticesRight G W hW hG h.1).vertexSet := by
        have hWB : W ⊆ B.vertexSet := hW_sub.trans Set.inter_subset_right
        have hB'_eq : B.vertexSet \ W = B'.vertexSet := congrArg Hypergraph.vertexSet hB_eq
        change B.vertexSet ⊆ B'.vertexSet ∪ W
        rw [← hB'_eq, Set.sdiff_union_of_subset hWB]
      exact theorem_2_9_case_1 h𝒯 hm hsep hord hVB
    have hm₁ := lift_mem h₁
    have hm₂ := lift_mem h₂
    have hm₃ := lift_mem h₃
    apply h𝒯.axiom2 hm₁ hm₂ hm₃
    have hU_le : A₁_pos ∪ A₂_pos ∪ A₃_pos ≤ G :=
      union_le (union_le (h𝒯.isSeparation hm₁).left_le (h𝒯.isSeparation hm₂).left_le)
        (h𝒯.isSeparation hm₃).left_le
    have hVU' : A₁'.vertexSet ∪ A₂'.vertexSet ∪ A₃'.vertexSet = G.vertexSet \ W :=
      congrArg Hypergraph.vertexSet hU'
    have hEU' : A₁'.edgeSet ∪ A₂'.edgeSet ∪ A₃'.edgeSet = (G.deleteVertices W).edgeSet :=
      congrArg Hypergraph.edgeSet hU'
    refine eq_of_le_of_vertexSet_eq_of_edgeSet_eq hU_le le_rfl ?_ ?_
    · change (A₁'.vertexSet ∪ W) ∪ (A₂'.vertexSet ∪ W) ∪ (A₃'.vertexSet ∪ W) = G.vertexSet
      have h1 : (A₁'.vertexSet ∪ W) ∪ (A₂'.vertexSet ∪ W) ∪ (A₃'.vertexSet ∪ W) =
          (A₁'.vertexSet ∪ A₂'.vertexSet ∪ A₃'.vertexSet) ∪ W := by
        ext v; simp only [Set.mem_union]; tauto
      rw [h1, hVU', Set.sdiff_union_of_subset hW]
    · ext e
      simp only [union_edgeSet, Set.mem_union]
      refine ⟨fun h ↦ hU_le.edgeSet_subset h, fun heG ↦ ?_⟩
      by_cases he_del : e ∈ (G.deleteVertices W).edgeSet
      · rcases (hEU'.symm ▸ he_del) with (he₁' | he₂') | he₃'
        · exact Or.inl (Or.inl (Or.inl he₁'))
        · exact Or.inl (Or.inr (Or.inl he₂'))
        · exact Or.inr (Or.inl he₃')
      · have hw_ex : ∃ w ∈ W, G.Inc e w := by
          by_contra! hno
          exact he_del ⟨heG, hno⟩
        obtain ⟨w, hwW, hw_inc⟩ := hw_ex
        have hsub_sdiff := subsingleton_ends_sdiff_of_isGraph hG heG hwW hw_inc
        rcases Set.eq_empty_or_nonempty (G.ends e \ W) with hemp | ⟨u, hu⟩
        · have hsub₁ : G.ends e ⊆ A₁'.vertexSet ∪ W := by
            intro v hv
            by_cases hvW : v ∈ W
            · exact Or.inr hvW
            · exact (Set.notMem_empty v (hemp ▸ ⟨hv, hvW⟩)).elim
          exact Or.inl (Or.inl (Or.inr ⟨⟨heG, he_del⟩, hsub₁⟩))
        · have hu_del : u ∈ G.vertexSet \ W := ⟨G.vertex_mem_of_inc hu.1, hu.2⟩
          have hu_ends : ∀ {V : Set α}, u ∈ V → G.ends e ⊆ V ∪ W := by
            intro V huV v hv
            by_cases hvW : v ∈ W
            · exact Or.inr hvW
            · have hvu : v = u := hsub_sdiff ⟨hv, hvW⟩ hu
              exact Or.inl (hvu ▸ huV)
          rcases (hVU'.symm ▸ hu_del) with (hu₁ | hu₂) | hu₃
          · exact Or.inl (Or.inl (Or.inr ⟨⟨heG, he_del⟩, hu_ends hu₁⟩))
          · exact Or.inl (Or.inr (Or.inr ⟨⟨heG, he_del⟩, hu_ends hu₂⟩))
          · exact Or.inr (Or.inr ⟨⟨heG, he_del⟩, hu_ends hu₃⟩)
  axiom3 A' B' h hVA' := by
    rcases h.2.2 with ⟨⟨A, B⟩, hm, hW_sub, hA_eq, _⟩
    dsimp only at hm hW_sub hA_eq
    apply h𝒯.axiom3 hm
    have hWA : W ⊆ A.vertexSet := hW_sub.trans Set.inter_subset_left
    have hVA'_eq : A.vertexSet \ W = G.vertexSet \ W :=
      (congrArg Hypergraph.vertexSet hA_eq).trans hVA'
    calc
      A.vertexSet = (A.vertexSet \ W) ∪ W := (Set.sdiff_union_of_subset hWA).symm
      _ = (G.vertexSet \ W) ∪ W := by rw [hVA'_eq]
      _ = G.vertexSet := Set.sdiff_union_of_subset hW
end GraphMinor.GM10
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
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric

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
variable {F₀ F₀' : Set ℂ} {h₀ k₀ : ℂ → ℂ} {S : Set (Set ℂ × Set ℂ)} {h k : ℂ → ℂ}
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
theorem IsPreconnected.subset_or_of_separated {T : Type} [TopologicalSpace T] {A B C : Set T}
    (hC : IsPreconnected C) (hsub : C ⊆ A ∪ B) (h1 : Disjoint (closure A) B)
    (h2 : Disjoint A (closure B)) : C ⊆ A ∨ C ⊆ B := by
  by_contra hn
  push Not at hn
  obtain ⟨hA, hB⟩ := hn
  obtain ⟨y, hyC, hyA⟩ := not_subset.mp hA
  obtain ⟨x, hxC, hxB⟩ := not_subset.mp hB
  have hxA : x ∈ A := (hsub hxC).resolve_right hxB
  have hyB : y ∈ B := (hsub hyC).resolve_left hyA
  obtain ⟨z, hzC, hz1, hz2⟩ := hC (closure B)ᶜ (closure A)ᶜ isClosed_closure.isOpen_compl
    isClosed_closure.isOpen_compl (fun z hz => by
      rcases hsub hz with h | h
      · exact Or.inl (Set.disjoint_left.mp h2 h)
      · exact Or.inr (Set.disjoint_right.mp h1 h))
    ⟨x, hxC, Set.disjoint_left.mp h2 hxA⟩ ⟨y, hyC, Set.disjoint_right.mp h1 hyB⟩
  rcases hsub hzC with h | h
  · exact hz2 (subset_closure h)
  · exact hz1 (subset_closure h)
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
theorem mem_Ioo_iff_ne {t : unitInterval} : t ∈ Ioo (0 : unitInterval) 1 ↔ t ≠ 0 ∧ t ≠ 1 := by
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨h0.ne', h1.ne⟩
  · rintro ⟨h0, h1⟩
    exact ⟨bot_lt_iff_ne_bot.mpr h0, lt_top_iff_ne_top.mpr h1⟩
private theorem disjoint_closure_open_arc {a b : unitInterval → ℂ} (ha : IsArcMap a)
    (hm : ∀ s t, a s = b t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) :
    Disjoint (closure (a '' Ioo 0 1)) (b '' Ioo 0 1) := by
  have hcl : closure (a '' Ioo 0 1) ⊆ range a :=
    closure_minimal (image_subset_range _ _) (isCompact_range ha.1).isClosed
  refine Set.disjoint_left.mpr fun z hz => ?_
  obtain ⟨s, rfl⟩ := hcl hz
  rintro ⟨t, ht, he⟩
  obtain ⟨h0, h1⟩ := mem_Ioo_iff_ne.mp ht
  rcases hm s t he.symm with h | h
  · exact h0 h.2
  · exact h1 h.2
private theorem swap_meet {a b : unitInterval → ℂ}
    (hm : ∀ s t, a s = b t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) :
    ∀ s t, b s = a t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := fun s t h =>
  (hm t s h.symm).imp And.symm And.symm
theorem range_eq_of_subset {a c : unitInterval → ℂ} (ha : IsArcMap a) (hc : IsArcMap c)
    (hsub : range c ⊆ range a) (h0 : c 0 = a 0) (h1 : c 1 = a 1) : range c = range a := by
  refine Subset.antisymm hsub ?_
  obtain ⟨ι, hι, hιc⟩ := ha.exists_inv
  have hcont : Continuous fun t => ι (c t) :=
    hιc.comp_continuous hc.1 fun t => hsub ⟨t, rfl⟩
  rintro _ ⟨s, rfl⟩
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hcont
    ⟨0, by
      show ι (c 0) ≤ s
      rw [h0, hι]
      exact unitInterval.nonneg'⟩
    ⟨1, by
      show s ≤ ι (c 1)
      rw [h1, hι]
      exact unitInterval.le_one'⟩
  obtain ⟨r, hr⟩ := hsub ⟨t, rfl⟩
  refine ⟨t, ?_⟩
  rw [← hr, ← ht]
  show a r = a (ι (c t))
  rw [← hr, hι]
theorem exists_other_arc {F : Set ℂ} (φ : Circle ≃ₜ F) {c : unitInterval → ℂ} (hc : IsArcMap c)
    (hsub : range c ⊆ F) : ∃ d : unitInterval → ℂ, IsArcMap d ∧ d 0 = c 0 ∧ d 1 = c 1 ∧ range c ∪ range d = F ∧
      ∀ s t, c s = d t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := by
  have hne : c 0 ≠ c 1 := fun h => zero_ne_one (hc.2 h)
  obtain ⟨a, b, ha, hb, ha0, ha1, hb0, hb1, hu, hm⟩ :=
    exists_two_arcs φ (hsub ⟨0, rfl⟩) (hsub ⟨1, rfl⟩) hne
  have key : ∀ a b : unitInterval → ℂ, IsArcMap a → IsArcMap b → a 0 = c 0 → a 1 = c 1 → b 0 = c 0 →
      b 1 = c 1 → range a ∪ range b = F →
      (∀ s t, a s = b t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) → c '' Ioo 0 1 ⊆ a '' Ioo 0 1 →
      ∃ d : unitInterval → ℂ, IsArcMap d ∧ d 0 = c 0 ∧ d 1 = c 1 ∧ range c ∪ range d = F ∧
        ∀ s t, c s = d t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := by
    intro a b ha hb ha0 ha1 hb0 hb1 hu hm hs
    have hsub' : range c ⊆ range a := by
      rintro _ ⟨t, rfl⟩
      by_cases h0 : t = 0
      · exact ⟨0, by rw [h0, ha0]⟩
      · by_cases h1 : t = 1
        · exact ⟨1, by rw [h1, ha1]⟩
        · exact image_subset_range _ _ (hs ⟨t, mem_Ioo_iff_ne.mpr ⟨h0, h1⟩, rfl⟩)
    have hr := range_eq_of_subset ha hc hsub' ha0.symm ha1.symm
    refine ⟨b, hb, hb0, hb1, by rw [hr, hu], fun s t he => ?_⟩
    obtain ⟨r, hr'⟩ := hsub' ⟨s, rfl⟩
    rw [← hr'] at he
    rcases hm r t he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      refine ⟨hc.2 ?_, h2⟩
      rw [← hr', h1, ha0]
    · right
      refine ⟨hc.2 ?_, h2⟩
      rw [← hr', h1, ha1]
  have hsplit : c '' Ioo 0 1 ⊆ a '' Ioo 0 1 ∪ b '' Ioo 0 1 := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨h0, h1⟩ := mem_Ioo_iff_ne.mp ht
    have hF : c t ∈ F := hsub ⟨t, rfl⟩
    have hend : ∀ {d : unitInterval → ℂ}, d 0 = c 0 → d 1 = c 1 → ∀ s, d s = c t → s ∈ Ioo (0 : unitInterval) 1 := by
      intro d h2 h3 s hs
      refine mem_Ioo_iff_ne.mpr ⟨fun h => h0 (hc.2 ?_), fun h => h1 (hc.2 ?_)⟩
      · rw [← hs, h, h2]
      · rw [← hs, h, h3]
    rw [← hu] at hF
    rcases hF with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact Or.inl ⟨s, hend ha0 ha1 s hs, hs⟩
    · exact Or.inr ⟨s, hend hb0 hb1 s hs, hs⟩
  rcases IsPreconnected.subset_or_of_separated (isPreconnected_Ioo.image c hc.1.continuousOn) hsplit
    (disjoint_closure_open_arc ha hm)
    (by rw [disjoint_comm]; exact disjoint_closure_open_arc hb (swap_meet hm)) with h | h
  · exact key a b ha hb ha0 ha1 hb0 hb1 hu hm h
  · exact key b a hb ha hb0 hb1 ha0 ha1 (by rw [union_comm, hu]) (swap_meet hm) h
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
private theorem exists_half {Δ : Set S} (hΔ : IsClosedDisc Δ) {ℓ : unitInterval → S} (hℓ : Continuous ℓ)
    (hinj : Function.Injective ℓ) (hr : range ℓ ⊆ discBd Δ) {a e : unitInterval → ℂ} (ha : IsArcMap a)
    (he : IsArcMap e) (h0 : a 0 = e 0) (h1 : a 1 = e 1)
    (hm : ∀ s t, a s = e t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) :
    ∃ (p : S → ℂ) (q : ℂ → S), ContinuousOn p Δ ∧ ContinuousOn q (closedInner (side a e)) ∧
      MapsTo p Δ (closedInner (side a e)) ∧ MapsTo q (closedInner (side a e)) Δ ∧
      LeftInvOn q p Δ ∧ LeftInvOn p q (closedInner (side a e)) ∧ (∀ u, p (ℓ u) = e u) ∧
      discBd Δ = q '' side a e := by
  obtain ⟨h, g, c⟩ := hΔ.exists_isChart
  have hrΔ : ∀ u, ℓ u ∈ Δ := fun u => discBd_subset Δ (hr ⟨u, rfl⟩)
  let c₀ : unitInterval → ℂ := fun u => h (ℓ u)
  have hc₀ : IsArcMap c₀ := ⟨c.hc.comp_continuous hℓ hrΔ, fun u v huv =>
    hinj (c.gh.injOn (hrΔ u) (hrΔ v) huv)⟩
  have hsub : range c₀ ⊆ sphere 0 1 := by
    rintro _ ⟨u, rfl⟩
    rw [← c.bd]
    exact mem_image_of_mem h (hr ⟨u, rfl⟩)
  obtain ⟨φ₀⟩ := oArc_sphere
  obtain ⟨d, hd, d0, d1, hu, hmd⟩ := exists_other_arc φ₀ hc₀ hsub
  obtain ⟨h₀, k₀, m, -, v2⟩ := exists_bdMatch_of_arcs hd hc₀ ha he d0.symm d1.symm h0.symm h1.symm
    (fun s t hst => (hmd t s hst.symm).imp And.symm And.symm) hm
  rw [union_comm (range d), hu] at m
  have hO : Nonempty (Circle ≃ₜ side a e) := oArc_of_two_arcs ha he h0 h1 hm
  obtain ⟨ψ, χ, m', hψ⟩ := exists_bdMatch_closedInner ⟨φ₀⟩ hO m
  rw [closedInner_sphere] at m'
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := id m'
  refine ⟨ψ ∘ h, g ∘ χ, n5.comp c.hc c.hm, c.gc.comp n6 n2, n1.comp c.hm, c.gm.comp n2, ?_, ?_, ?_,
    ?_⟩
  · intro x hx
    show g (χ (ψ (h x))) = x
    rw [n3 (c.hm hx)]
    exact c.gh hx
  · intro z hz
    show ψ (h (g (χ z))) = z
    rw [c.hg (n2 hz)]
    exact n4 hz
  · intro u
    show ψ (c₀ u) = e u
    rw [hψ (hsub ⟨u, rfl⟩), v2]
  · rw [← show h₀ '' sphere 0 1 = side a e from m.image_eq, ← hψ.image_eq, image_image]
    rw [← c.g_sphere]
    refine image_congr fun z hz => ?_
    show g z = g (χ (ψ z))
    rw [n3 (sphere_subset_closedBall hz)]
theorem IsChart.isCompact {D : Set S} {h : S → ℂ} {g : ℂ → S} (c : IsChart D h g) : IsCompact D :=
  c.g_closedBall ▸ (isCompact_closedBall 0 1).image_of_continuousOn c.gc
theorem IsClosedDisc.isCompact {D : Set S} (hD : IsClosedDisc D) : IsCompact D := by
  obtain ⟨h, g, c⟩ := hD.exists_isChart
  exact c.isCompact
private noncomputable def diameter (u : unitInterval) : ℂ := ((2 * u.1 - 1 : ℝ) : ℂ)
private theorem isArcMap_diameter : IsArcMap diameter := by
  refine ⟨Complex.continuous_ofReal.comp (by fun_prop), fun u v h => ?_⟩
  have h1 : 2 * u.1 - 1 = 2 * v.1 - 1 := Complex.ofReal_injective h
  exact Subtype.ext (by linarith)
private theorem exists_cut_diameter : ∃ a b, IsCut (sphere (0 : ℂ) 1) a b diameter := by
  obtain ⟨φ₀⟩ := oArc_sphere
  refine exists_isCut φ₀ isArcMap_diameter ?_ ?_ ?_ ?_
  · intro h
    have h1 : 2 * (0 : ℝ) - 1 = 2 * 1 - 1 := Complex.ofReal_injective h
    norm_num at h1
  · rw [mem_sphere_zero_iff_norm, diameter, Complex.norm_real]
    simp
  · rw [mem_sphere_zero_iff_norm, diameter, Complex.norm_real]
    norm_num
  · intro t h0 h1
    rw [inner_sphere, mem_ball_zero_iff, diameter, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    have h2 : 0 < t.1 := lt_of_le_of_ne t.2.1 fun h => h0 (Subtype.ext h.symm)
    have h3 : t.1 < 1 := lt_of_le_of_ne t.2.2 fun h => h1 (Subtype.ext h)
    constructor <;> linarith
theorem disc_union : DiscUnionStatement := by
  classical
  intro S _ _ Δ₁ Δ₂ L s t h₁ h₂ hL hmeet hL₁ hL₂
  obtain ⟨f, hf0, hf1⟩ := hL
  let ℓ : unitInterval → S := fun u => (f u).1
  have hℓ : Continuous ℓ := continuous_subtype_val.comp f.continuous
  have hinj : Function.Injective ℓ := fun u v h => f.injective (Subtype.ext h)
  have hrL : range ℓ = L := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact (f u).2
    · intro hx
      exact ⟨f.symm ⟨x, hx⟩, by simp [ℓ]⟩
  obtain ⟨a, b, cut⟩ := exists_cut_diameter
  let e : unitInterval → ℂ := diameter
  obtain ⟨p₁, q₁, pc₁, qc₁, pm₁, qm₁, l₁, r₁, v₁, b₁⟩ := exists_half h₁ hℓ hinj (hrL ▸ hL₁) cut.arc_a
    cut.arc_e cut.a_zero cut.a_one cut.a_eq_e
  obtain ⟨p₂, q₂, pc₂, qc₂, pm₂, qm₂, l₂, r₂, v₂, b₂⟩ := exists_half h₂ hℓ hinj (hrL ▸ hL₂) cut.arc_b
    cut.arc_e cut.b_zero cut.b_one cut.symm.a_eq_e
  obtain ⟨φ₀⟩ := oArc_sphere
  obtain ⟨f1, -, -, f4, -, -⟩ := cut.closedInner_facts (isJordanParts φ₀)
  rw [closedInner_sphere] at f1
  set H₁ := closedInner (side a diameter) with hH₁
  set H₂ := closedInner (side b diameter) with hH₂
  have hcl₁ : IsClosed H₁ := by
    obtain ⟨φ⟩ := cut.oArc_side
    exact (isJordanParts φ).isCompact_closure_inner.isClosed
  have hcl₂ : IsClosed H₂ := by
    obtain ⟨φ⟩ := cut.symm.oArc_side
    exact (isJordanParts φ).isCompact_closure_inner.isClosed
  have hLΔ₁ : ∀ u, ℓ u ∈ Δ₁ := fun u => discBd_subset _ (hL₁ (f u).2)
  have hLΔ₂ : ∀ u, ℓ u ∈ Δ₂ := fun u => discBd_subset _ (hL₂ (f u).2)
  have hq₁ : ∀ u, q₁ (diameter u) = ℓ u := fun u => by rw [← v₁ u, l₁ (hLΔ₁ u)]
  have hq₂ : ∀ u, q₂ (diameter u) = ℓ u := fun u => by rw [← v₂ u, l₂ (hLΔ₂ u)]
  let P : S → ℂ := fun x => if x ∈ Δ₁ then p₁ x else p₂ x
  let Q : ℂ → S := fun z => if z ∈ H₁ then q₁ z else q₂ z
  have Pon₁ : EqOn P p₁ Δ₁ := fun x hx => by simp only [P, hx, ite_true]
  have Pon₂ : EqOn P p₂ Δ₂ := fun x hx => by
    by_cases h : x ∈ Δ₁
    · have hxL : x ∈ range ℓ := hrL ▸ hmeet ▸ ⟨h, hx⟩
      obtain ⟨u, rfl⟩ := hxL
      rw [Pon₁ h, v₁, v₂]
    · simp only [P, h, ite_false]
  have Qon₁ : EqOn Q q₁ H₁ := fun z hz => by simp only [Q, hz, ite_true]
  have Qon₂ : EqOn Q q₂ H₂ := fun z hz => by
    by_cases h : z ∈ H₁
    · obtain ⟨u, rfl⟩ := f4 ⟨h, hz⟩
      rw [Qon₁ h, hq₁, hq₂]
    · simp only [Q, h, ite_false]
  have Pc : ContinuousOn P (Δ₁ ∪ Δ₂) := (pc₁.congr Pon₁).union_of_isClosed (pc₂.congr Pon₂)
    h₁.isCompact.isClosed h₂.isCompact.isClosed
  have Qc : ContinuousOn Q (closedBall 0 1) := f1 ▸ (qc₁.congr Qon₁).union_of_isClosed
    (qc₂.congr Qon₂) hcl₁ hcl₂
  have hl : LeftInvOn P Q (closedBall 0 1) := by
    intro z hz
    rw [← f1] at hz
    show P (Q z) = z
    rcases hz with hz | hz
    · rw [Qon₁ hz, Pon₁ (qm₁ hz)]
      exact r₁ hz
    · rw [Qon₂ hz, Pon₂ (qm₂ hz)]
      exact r₂ hz
  have hr : LeftInvOn Q P (Δ₁ ∪ Δ₂) := by
    rintro x (hx | hx)
    · show Q (P x) = x
      rw [Pon₁ hx, Qon₁ (pm₁ hx)]
      exact l₁ hx
    · show Q (P x) = x
      rw [Pon₂ hx, Qon₂ (pm₂ hx)]
      exact l₂ hx
  have himg : Q '' closedBall 0 1 = Δ₁ ∪ Δ₂ := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rw [← f1]
      rintro _ ⟨z, hz | hz, rfl⟩
      · rw [Qon₁ hz]
        exact Or.inl (qm₁ hz)
      · rw [Qon₂ hz]
        exact Or.inr (qm₂ hz)
    · refine ⟨P x, ?_, hr hx⟩
      rw [← f1]
      rcases hx with hx | hx
      · rw [Pon₁ hx]
        exact Or.inl (pm₁ hx)
      · rw [Pon₂ hx]
        exact Or.inr (pm₂ hx)
  obtain ⟨r1, r2⟩ := isClosedDisc_closedBall.1.image (f := Q) (f' := P) Qc (himg ▸ Pc) hl
  rw [himg, isClosedDisc_closedBall.2] at r2
  rw [himg] at r1
  refine ⟨r1, r2.trans ?_⟩
  have hLe : ∀ {x}, x ∈ L → ∃ u, ℓ u = x := by
    intro x hx
    rw [← hrL] at hx
    exact hx
  have hs0 : ℓ 0 = s := hf0
  have ht1 : ℓ 1 = t := hf1
  have hae : ∀ v u, a v = diameter u → ℓ u ∈ ({s, t} : Set S) := fun v u h => by
    rcases cut.a_eq_e v u h with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact Or.inl hs0
    · exact Or.inr ht1
  have hbe : ∀ v u, b v = diameter u → ℓ u ∈ ({s, t} : Set S) := fun v u h => by
    rcases cut.symm.a_eq_e v u h with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact Or.inl hs0
    · exact Or.inr ht1
  have hma : ∀ v, a v ∈ H₁ := fun v => Or.inr (Or.inl ⟨v, rfl⟩)
  have hmb : ∀ v, b v ∈ H₂ := fun v => Or.inr (Or.inl ⟨v, rfl⟩)
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [← cut.union] at hz
    rcases hz with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [Qon₁ (hma v)]
      refine ⟨Or.inl (b₁ ▸ ⟨a v, Or.inl ⟨v, rfl⟩, rfl⟩), ?_⟩
      rintro ⟨hx, hn⟩
      obtain ⟨u, hu⟩ := hLe hx
      refine hn ?_
      rw [← hu]
      refine hae v u ?_
      rw [← v₁ u, hu, r₁ (hma v)]
    · rw [Qon₂ (hmb v)]
      refine ⟨Or.inr (b₂ ▸ ⟨b v, Or.inl ⟨v, rfl⟩, rfl⟩), ?_⟩
      rintro ⟨hx, hn⟩
      obtain ⟨u, hu⟩ := hLe hx
      refine hn ?_
      rw [← hu]
      refine hbe v u ?_
      rw [← v₂ u, hu, r₂ (hmb v)]
  · rintro ⟨hx, hn⟩
    have hend : x ∈ L → x ∈ ({s, t} : Set S) := fun hL' => by
      by_contra h
      exact hn ⟨hL', h⟩
    have hs : s ∈ Q '' sphere 0 1 := ⟨diameter 0, cut.a_zero ▸ cut.a_mem 0, by
      rw [Qon₁ (show diameter 0 ∈ H₁ from Or.inr (Or.inr ⟨0, rfl⟩)), hq₁, hs0]⟩
    have ht : t ∈ Q '' sphere 0 1 := ⟨diameter 1, cut.a_one ▸ cut.a_mem 1, by
      rw [Qon₁ (show diameter 1 ∈ H₁ from Or.inr (Or.inr ⟨1, rfl⟩)), hq₁, ht1]⟩
    have hLcase : x ∈ L → x ∈ Q '' sphere 0 1 := fun hL' => by
      rcases hend hL' with rfl | h'
      · exact hs
      · rw [mem_singleton_iff.mp h']
        exact ht
    rcases hx with hx | hx
    · rw [b₁] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      rcases hz with ⟨v, rfl⟩ | ⟨u, rfl⟩
      · exact ⟨a v, cut.a_mem v, Qon₁ (hma v)⟩
      · exact hLcase (by rw [hq₁]; exact (f u).2)
    · rw [b₂] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      rcases hz with ⟨v, rfl⟩ | ⟨u, rfl⟩
      · exact ⟨b v, cut.b_mem v, Qon₂ (hmb v)⟩
      · exact hLcase (by rw [hq₂]; exact (f u).2)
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
def interSet (T : Set S) : Drawing S :=
  Γ.span (Γ.V ∩ T) {e | e ∈ Γ.E ∧ e ⊆ T}
def deleteEdge (e : Set S) : Drawing S :=
  Γ.span Γ.V (Γ.E \ {e})
def sup (Γ₁ Γ₂ : Drawing S) : Drawing S :=
  Γ.span (Γ₁.V ∪ Γ₂.V) (Γ₁.E ∪ Γ₂.E)
noncomputable def length : ℕ := Γ.E.ncard
def IsCircuit : Prop :=
  ∃ (u : S) (W : GraphWalk Γ.toGraph u u), W.IsSimpleClosed ∧ 0 < W.length ∧
    Γ.V = {x | x ∈ W.support} ∧ Γ.E = {e | e ∈ W.edges}
def IsPathBetween (a b : S) : Prop :=
  ∃ W : GraphWalk Γ.toGraph a b, W.IsSimple ∧
    Γ.V = {x | x ∈ W.support} ∧ Γ.E = {e | e ∈ W.edges}
end Drawing
end Subdrawing
namespace GraphWalk
variable {α : Type} {β : Type} {G : Graph α β}
def append {u v w : α} : GraphWalk G u v → GraphWalk G v w → GraphWalk G u w
  | .nil _, W' => W'
  | .cons h r, W' => .cons h (r.append W')
def reverse {u v : α} : GraphWalk G u v → GraphWalk G v u
  | .nil h => .nil h
  | .cons h r => r.reverse.append (.cons h.symm (.nil h.left_mem))
end GraphWalk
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
def E : PaintingOrDrawing S → Set (Set S)
  | painting Γ => Γ.E
  | drawing Γ => Γ.E
def R : PaintingOrDrawing S → Set (Set S)
  | painting Γ => Γ.R
  | drawing Γ => Γ.R
def toHypergraph : PaintingOrDrawing S → Hypergraph S (Set S)
  | painting Γ => Γ.toHypergraph
  | drawing Γ => Γ.toHypergraph
def IsTwoCell (Γ : PaintingOrDrawing S) : Prop :=
  ConnectedSpace S ∧ ∀ r ∈ Γ.R, IsOpenDisc r
def IsNormal (Γ : PaintingOrDrawing S) (Z : Set S) : Prop :=
  Z ∩ Γ.U ⊆ Γ.V
omit [T1Space S] in
@[simp] theorem toHypergraph_vertexSet (Γ : PaintingOrDrawing S) :
    Γ.toHypergraph.vertexSet = Γ.V := by
  cases Γ <;> rfl
omit [T1Space S] in
@[simp] theorem toHypergraph_edgeSet (Γ : PaintingOrDrawing S) :
    Γ.toHypergraph.edgeSet = Γ.E := by
  cases Γ <;> rfl
def inter (Γ : PaintingOrDrawing S) (Δ : Set S) : Hypergraph S (Set S) where
  vertexSet := Γ.V ∩ Δ
  edgeSet := {e | e ∈ Γ.E ∧ e ⊆ Δ}
  Inc e v := Γ.toHypergraph.Inc e v ∧ e ⊆ Δ ∧ v ∈ Δ
  vertex_mem_of_inc _ _ h :=
    ⟨Γ.toHypergraph_vertexSet ▸ Γ.toHypergraph.vertex_mem_of_inc h.1, h.2.2⟩
  edge_mem_of_inc _ _ h := ⟨Γ.toHypergraph_edgeSet ▸ Γ.toHypergraph.edge_mem_of_inc h.1, h.2.1⟩
  vertexSet_finite := (Γ.toHypergraph_vertexSet ▸ Γ.toHypergraph.vertexSet_finite).subset
    inter_subset_left
  edgeSet_finite := (Γ.toHypergraph_edgeSet ▸ Γ.toHypergraph.edgeSet_finite).subset fun _ h => h.1
def interOutside (Γ : PaintingOrDrawing S) (Δ : Set S) : Hypergraph S (Set S) :=
  Γ.inter (closure (univ \ Δ))
def IsRespectful (Γ : PaintingOrDrawing S) (θ : ℕ)
    (𝒯 : Set (Hypergraph S (Set S) × Hypergraph S (Set S))) : Prop :=
  ConnectedSpace S ∧
    ∀ F : Set S, IsOArc F → Γ.IsNormal F → (F ∩ Γ.V).ncard < θ →
      ∃ Δ : Set S, IsClosedDisc Δ ∧ subBd Δ = F ∧ (Γ.inter Δ, Γ.interOutside Δ) ∈ 𝒯
def IsPreRadialDrawing (Γ : PaintingOrDrawing S) (Γ' : Drawing S) : Prop :=
  Γ.U ∩ Γ'.U = Γ.V ∧
  Γ.V ⊆ Γ'.V ∧
  (∀ r ∈ Γ.R, ∃! w, w ∈ r ∧ w ∈ Γ'.V) ∧
  (∀ w ∈ Γ'.V \ Γ.V, ∃ r ∈ Γ.R, w ∈ r) ∧
  (∀ e ∈ Γ'.E, ∃ v ∈ Γ.V, ∃ w ∈ Γ'.V \ Γ.V, closure e ∩ Γ'.V = {v, w}) ∧
  (∀ e ∈ Γ'.E, ∀ f ∈ Γ'.E, e ≠ f → ∀ v ∈ Γ.V, ∀ r ∈ Γ.R, ∀ w ∈ r ∩ Γ'.V,
    closure e ∩ Γ'.V = {v, w} → closure f ∩ Γ'.V = {v, w} →
    ¬ ∃ Δ : Set S, IsClosedDisc Δ ∧ Δ ⊆ r ∪ {v} ∧ subBd Δ = closure e ∪ closure f)
def IsRadialDrawing (Γ : PaintingOrDrawing S) (Γ' : Drawing S) : Prop :=
  Γ.IsTwoCell ∧ Γ.IsPreRadialDrawing Γ' ∧
    ∀ Γ'' : Drawing S, Γ.IsPreRadialDrawing Γ'' → Γ'.IsSubdrawing Γ'' → Γ''.IsSubdrawing Γ'
end PaintingOrDrawing
def walkDrawing (Γ : Drawing S) {u v : S} (W : GraphWalk Γ.toGraph u v) : Drawing S :=
  Γ.span {x | x ∈ W.support} {e | e ∈ W.edges}
def insOf (ins : Drawing S → Set S) (Γ' : Drawing S) : Set S :=
  Γ'.U ∪ ⋃ C ∈ {C : Drawing S | C.IsCircuit ∧ C.IsSubdrawing Γ'}, ins C
def insWalk (ins : Drawing S → Set S) (Γ : Drawing S) {u : S} (W : GraphWalk Γ.toGraph u u) :
    Set S :=
  insOf ins (walkDrawing Γ W)
def IsDerivedSlope (Γ : PaintingOrDrawing S) (Γ' : Drawing S) (θ : ℕ)
    (𝒯 : Set (Hypergraph S (Set S) × Hypergraph S (Set S))) (ins : Drawing S → Set S) : Prop :=
  ∀ C : Drawing S, C.IsCircuit → C.IsSubdrawing Γ' → C.length < 2 * θ →
    IsClosedDisc (ins C) ∧ subBd (ins C) = C.U ∧ (Γ.inter (ins C), Γ.interOutside (ins C)) ∈ 𝒯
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
theorem start_mem_support {u v : α} (W : GraphWalk G u v) : u ∈ W.support := by
  cases W <;> simp
theorem end_mem_support {u v : α} (W : GraphWalk G u v) : v ∈ W.support := by
  induction W with
  | nil h => simp
  | cons h r ih => simp [ih]
theorem support_eq_cons {u v : α} (W : GraphWalk G u v) : W.support = u :: W.support.tail := by
  cases W <;> simp
theorem mem_vertexSet_of_mem_support {u v : α} (W : GraphWalk G u v) {x : α}
    (hx : x ∈ W.support) : x ∈ V(G) := by
  induction W with
  | nil h =>
    simp only [support_nil, List.mem_singleton] at hx
    exact hx ▸ h
  | cons h r ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.left_mem
    · exact ih hx
theorem support_append {u v w : α} (W : GraphWalk G u v) (W' : GraphWalk G v w) :
    (W.append W').support = W.support ++ W'.support.tail := by
  induction W with
  | nil h =>
    change W'.support = _
    exact W'.support_eq_cons
  | cons h r ih => simp [append, ih]
theorem edges_append {u v w : α} (W : GraphWalk G u v) (W' : GraphWalk G v w) :
    (W.append W').edges = W.edges ++ W'.edges := by
  induction W with
  | nil h => rfl
  | cons h r ih => simp [append, ih]
theorem mem_support_append {u v w x : α} (W : GraphWalk G u v) (W' : GraphWalk G v w) :
    x ∈ (W.append W').support ↔ x ∈ W.support ∨ x ∈ W'.support := by
  rw [support_append, List.mem_append]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (List.mem_of_mem_tail h)
  · rintro (h | h)
    · exact Or.inl h
    · rw [W'.support_eq_cons] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl W.end_mem_support
      · exact Or.inr h
theorem eq_of_length_eq_zero {u v : α} {W : GraphWalk G u v} (h : W.length = 0) : u = v := by
  cases W with
  | nil _ => rfl
  | cons h' r => simp at h
theorem length_append {u v w : α} (W : GraphWalk G u v) (W' : GraphWalk G v w) :
    (W.append W').length = W.length + W'.length := by
  simp [length, edges_append]
theorem support_reverse {u v : α} (W : GraphWalk G u v) : W.reverse.support = W.support.reverse := by
  induction W with
  | nil h => rfl
  | cons h r ih => simp [reverse, support_append, ih]
theorem edges_reverse {u v : α} (W : GraphWalk G u v) : W.reverse.edges = W.edges.reverse := by
  induction W with
  | nil h => rfl
  | cons h r ih => simp [reverse, edges_append, ih]
theorem exists_append_of_mem {u v x : α} (W : GraphWalk G u v) (hx : x ∈ W.support) :
    ∃ (W₁ : GraphWalk G u x) (W₂ : GraphWalk G x v), W = W₁.append W₂ := by
  induction W with
  | nil h =>
    simp only [support_nil, List.mem_singleton] at hx
    subst hx
    exact ⟨.nil h, .nil h, rfl⟩
  | cons h r ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨.nil h.left_mem, .cons h r, rfl⟩
    · obtain ⟨W₁, W₂, rfl⟩ := ih hx
      exact ⟨.cons h W₁, W₂, rfl⟩
theorem left_mem_support_of_mem_edges {u v : α} (W : GraphWalk G u v) {e : β} (he : e ∈ W.edges)
    {x y : α} (hl : G.IsLink e x y) : x ∈ W.support := by
  induction W with
  | nil h => simp at he
  | cons h r ih =>
    rcases List.mem_cons.mp he with rfl | he
    · rcases hl.left_eq_or_eq h with rfl | rfl
      · simp
      · simp [r.start_mem_support]
    · simp [ih he]
theorem IsSimple.of_cons {u v w : α} {e : β} {h : G.IsLink e u v} {r : GraphWalk G v w}
    (hW : (GraphWalk.cons h r).IsSimple) : r.IsSimple :=
  (List.nodup_cons.mp hW).2
theorem IsSimple.edges_nodup {u v : α} {W : GraphWalk G u v} (hW : W.IsSimple) : W.edges.Nodup := by
  induction W with
  | nil h => simp
  | cons h r ih =>
    refine List.nodup_cons.mpr ⟨fun he => ?_, ih hW.of_cons⟩
    exact (List.nodup_cons.mp hW).1 (r.left_mem_support_of_mem_edges he h)
theorem IsSimple.reverse {u v : α} {W : GraphWalk G u v} (hW : W.IsSimple) : W.reverse.IsSimple := by
  unfold GraphWalk.IsSimple at *
  rw [support_reverse]
  exact List.nodup_reverse.mpr hW
theorem IsSimple.length_eq_zero {u : α} {W : GraphWalk G u u} (hW : W.IsSimple) : W.length = 0 := by
  cases W with
  | nil h => rfl
  | cons h r => exact absurd r.end_mem_support (List.nodup_cons.mp hW).1
theorem exists_transfer {u v : α} (W : GraphWalk G u v)
    (hl : ∀ e x y, e ∈ W.edges → G.IsLink e x y → G'.IsLink e x y)
    (hV : ∀ x ∈ W.support, x ∈ V(G')) :
    ∃ W' : GraphWalk G' u v, W'.support = W.support ∧ W'.edges = W.edges := by
  induction W with
  | nil h => exact ⟨.nil (hV _ (by simp)), rfl, rfl⟩
  | cons h r ih =>
    obtain ⟨W', hs, he⟩ := ih (fun e x y he hxy => hl e x y (by simp [he]) hxy)
      (fun x hx => hV x (by simp [hx]))
    exact ⟨.cons (hl _ _ _ (by simp) h) W', by simp [hs], by simp [he]⟩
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
theorem ext_of_V_E {Γ₁ Γ₂ : Drawing S} (hV : Γ₁.V = Γ₂.V) (hE : Γ₁.E = Γ₂.E) : Γ₁ = Γ₂ := by
  have hU : Γ₁.U = Γ₂.U := by rw [Γ₁.U_eq, Γ₂.U_eq, hV, hE]
  cases Γ₁
  cases Γ₂
  simp only at hU hV
  subst hU hV
  rfl
theorem IsSubdrawing.U_subset {Γ₁ Γ₂ : Drawing S} (h : Γ₁.IsSubdrawing Γ₂) : Γ₁.U ⊆ Γ₂.U := by
  rw [Γ₁.U_eq, Γ₂.U_eq]
  exact union_subset_union h.1 (biUnion_subset_biUnion_left h.2)
theorem IsSubdrawing.closure_inter_V {Γ₁ Γ₂ : Drawing S} (h : Γ₁.IsSubdrawing Γ₂) {e : Set S}
    (he : e ∈ Γ₁.E) : closure e ∩ Γ₁.V = closure e ∩ Γ₂.V := by
  have h₁ := Γ₁.closure_diff_V he
  have h₂ := Γ₂.closure_diff_V (h.2 he)
  ext x
  constructor
  · rintro ⟨hx, hxV⟩
    exact ⟨hx, h.1 hxV⟩
  · rintro ⟨hx, hxV⟩
    refine ⟨hx, ?_⟩
    by_contra hx₁
    have : x ∈ e := by rw [← h₁]; exact ⟨hx, hx₁⟩
    exact (by rw [← h₂] at this; exact this.2 : x ∉ Γ₂.V) hxV
theorem IsSubdrawing.isLink_iff {Γ₁ Γ₂ : Drawing S} (h : Γ₁.IsSubdrawing Γ₂) {e : Set S}
    (he : e ∈ Γ₁.E) {x y : S} : Γ₁.toGraph.IsLink e x y ↔ Γ₂.toGraph.IsLink e x y := by
  constructor
  · rintro ⟨_, hx, hy, hc⟩
    exact ⟨h.2 he, h.1 hx, h.1 hy, by rw [← h.closure_inter_V he, hc]⟩
  · rintro ⟨_, _, _, hc⟩
    have hc' : closure e ∩ Γ₁.V = {x, y} := by rw [h.closure_inter_V he, hc]
    have hx : x ∈ closure e ∩ Γ₁.V := by rw [hc']; simp
    have hy : y ∈ closure e ∩ Γ₁.V := by rw [hc']; simp
    exact ⟨he, hx.2, hy.2, hc'⟩
theorem IsSubdrawing.exists_walk_up {Γ₁ Γ₂ : Drawing S} (h : Γ₁.IsSubdrawing Γ₂) {u v : S}
    (W : GraphWalk Γ₁.toGraph u v) :
    ∃ W' : GraphWalk Γ₂.toGraph u v, W'.support = W.support ∧ W'.edges = W.edges :=
  W.exists_transfer (fun _ _ _ _ hl => (h.isLink_iff hl.1).mp hl)
    (fun _ hx => h.1 (W.mem_vertexSet_of_mem_support hx))
theorem IsSubdrawing.exists_walk_down {Γ₁ Γ₂ : Drawing S} (h : Γ₁.IsSubdrawing Γ₂) {u v : S}
    (W : GraphWalk Γ₂.toGraph u v) (hV : ∀ x ∈ W.support, x ∈ Γ₁.V)
    (hE : ∀ e ∈ W.edges, e ∈ Γ₁.E) :
    ∃ W' : GraphWalk Γ₁.toGraph u v, W'.support = W.support ∧ W'.edges = W.edges :=
  W.exists_transfer (fun _ _ _ he hl => (h.isLink_iff (hE _ he)).mpr hl) hV
variable [T1Space S]
theorem span_isSubdrawing (Γ : Drawing S) (V' : Set S) (E' : Set (Set S)) :
    (Γ.span V' E').IsSubdrawing Γ := by
  refine ⟨Γ.spanV_subset V' E', ?_⟩
  rw [Γ.span_E]
  exact inter_subset_right
theorem sup_V {Γ Γ₁ Γ₂ : Drawing S} (h₁ : Γ₁.IsSubdrawing Γ) (h₂ : Γ₂.IsSubdrawing Γ) :
    (Γ.sup Γ₁ Γ₂).V = Γ₁.V ∪ Γ₂.V := by
  apply subset_antisymm
  · rintro x (⟨hx, -⟩ | hx)
    · exact hx
    · obtain ⟨e, ⟨he, -⟩, hxe, hxV⟩ := mem_iUnion₂.mp hx
      rcases he with he | he
      · have : x ∈ closure e ∩ Γ₁.V := by rw [h₁.closure_inter_V he]; exact ⟨hxe, hxV⟩
        exact Or.inl this.2
      · have : x ∈ closure e ∩ Γ₂.V := by rw [h₂.closure_inter_V he]; exact ⟨hxe, hxV⟩
        exact Or.inr this.2
  · intro x hx
    refine Or.inl ⟨hx, ?_⟩
    rcases hx with hx | hx
    · exact h₁.1 hx
    · exact h₂.1 hx
theorem sup_E {Γ Γ₁ Γ₂ : Drawing S} (h₁ : Γ₁.IsSubdrawing Γ) (h₂ : Γ₂.IsSubdrawing Γ) :
    (Γ.sup Γ₁ Γ₂).E = Γ₁.E ∪ Γ₂.E := by
  rw [sup, Γ.span_E]
  exact inter_eq_left.mpr (union_subset h₁.2 h₂.2)
end Drawing
end GraphMinor.Surface
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface

variable {S : Type} [TopologicalSpace S] [T1Space S]
theorem walkDrawing_isSubdrawing (Γ : Drawing S) {u v : S} (W : GraphWalk Γ.toGraph u v) :
    (walkDrawing Γ W).IsSubdrawing Γ :=
  Drawing.span_isSubdrawing Γ _ _
theorem walkDrawing_V (Γ : Drawing S) {u v : S} (W : GraphWalk Γ.toGraph u v) :
    (walkDrawing Γ W).V = {x | x ∈ W.support} := by
  apply subset_antisymm
  · rintro x (⟨hx, -⟩ | hx)
    · exact hx
    · obtain ⟨e, ⟨he, heE⟩, hxe, hxV⟩ := mem_iUnion₂.mp hx
      obtain ⟨a, b, hab⟩ := (Γ.toGraph.edge_mem_iff_exists_isLink e).mp heE
      have hxab : x ∈ closure e ∩ Γ.V := ⟨hxe, hxV⟩
      rw [hab.2.2.2] at hxab
      rcases hxab with rfl | hxab
      · exact W.left_mem_support_of_mem_edges he hab
      · exact (mem_singleton_iff.mp hxab) ▸ W.left_mem_support_of_mem_edges he hab.symm
  · intro x hx
    exact Or.inl ⟨hx, W.mem_vertexSet_of_mem_support hx⟩
theorem walkDrawing_E (Γ : Drawing S) {u v : S} (W : GraphWalk Γ.toGraph u v) :
    (walkDrawing Γ W).E = {e | e ∈ W.edges} := by
  rw [walkDrawing, Γ.span_E]
  refine inter_eq_left.mpr fun e he => ?_
  induction W with
  | nil h => simp at he
  | cons h r ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact h.1
    · exact ih he
theorem walkDrawing_isPathBetween (Γ : Drawing S) {u v : S} {W : GraphWalk Γ.toGraph u v}
    (hW : W.IsSimple) : (walkDrawing Γ W).IsPathBetween u v := by
  obtain ⟨W', hs, he⟩ := (walkDrawing_isSubdrawing Γ W).exists_walk_down W
    (by rw [walkDrawing_V]; exact fun x hx => hx) (by rw [walkDrawing_E]; exact fun e he => he)
  refine ⟨W', by unfold GraphWalk.IsSimple; rw [hs]; exact hW, ?_, ?_⟩
  · rw [walkDrawing_V, hs]
  · rw [walkDrawing_E, he]
end GraphMinor.GM11
namespace GraphMinor.Surface.Drawing
open Set Topology GraphMinor.GM11

variable {S : Type} [TopologicalSpace S] [T1Space S]
theorem IsCircuit.exists_two_paths {C : Drawing S} (hC : C.IsCircuit) {a b : S} (ha : a ∈ C.V)
    (hb : b ∈ C.V) (hab : a ≠ b) :
    ∃ P Q : Drawing S, P.IsPathBetween a b ∧ Q.IsPathBetween a b ∧ P.IsSubdrawing C ∧
      Q.IsSubdrawing C ∧ 0 < P.length ∧ 0 < Q.length ∧ P.V ∩ Q.V = {a, b} ∧ Disjoint P.E Q.E ∧
      C.sup P Q = C := by
  obtain ⟨u, W, ⟨hnd, hed⟩, -, hV, hE⟩ := hC
  rw [hV] at ha hb
  obtain ⟨W₁, W₂, rfl⟩ := W.exists_append_of_mem ha
  set Rot := W₂.append W₁ with hRot
  have hmemRot : ∀ x, x ∈ Rot.support ↔ x ∈ (W₁.append W₂).support := by
    intro x
    rw [hRot, GraphWalk.mem_support_append, GraphWalk.mem_support_append, or_comm]
  have hmemE : ∀ e, e ∈ Rot.edges ↔ e ∈ (W₁.append W₂).edges := by
    intro e
    rw [hRot, GraphWalk.edges_append, GraphWalk.edges_append, List.mem_append, List.mem_append,
      or_comm]
  have htail : Rot.support.tail.Nodup := by
    have h1 : (W₁.append W₂).support.tail = W₁.support.tail ++ W₂.support.tail := by
      rw [GraphWalk.support_append, W₁.support_eq_cons]; simp
    have h2 : Rot.support.tail = W₂.support.tail ++ W₁.support.tail := by
      rw [hRot, GraphWalk.support_append, W₂.support_eq_cons]; simp
    rw [h2]
    rw [h1] at hnd
    exact (List.perm_append_comm.nodup_iff).mp hnd
  have hedRot : Rot.edges.Nodup := by
    rw [hRot, GraphWalk.edges_append]
    rw [GraphWalk.edges_append] at hed
    exact (List.perm_append_comm.nodup_iff).mp hed
  obtain ⟨R₁, R₂, hR⟩ := Rot.exists_append_of_mem ((hmemRot b).mpr hb)
  have htail' : (R₁.support.tail ++ R₂.support.tail).Nodup := by
    have : Rot.support.tail = R₁.support.tail ++ R₂.support.tail := by
      rw [hR, GraphWalk.support_append, R₁.support_eq_cons]; simp
    rwa [this] at htail
  have hdisjT := List.nodup_append.mp htail'
  have hbt₁ : b ∈ R₁.support.tail := by
    have h := R₁.end_mem_support
    rw [R₁.support_eq_cons] at h
    exact (List.mem_cons.mp h).resolve_left hab.symm
  have hat₂ : a ∈ R₂.support.tail := by
    have h := R₂.end_mem_support
    rw [R₂.support_eq_cons] at h
    exact (List.mem_cons.mp h).resolve_left hab
  have hS₁ : R₁.IsSimple := by
    unfold GraphWalk.IsSimple
    rw [R₁.support_eq_cons]
    exact List.nodup_cons.mpr ⟨fun h => hdisjT.2.2 a h a hat₂ rfl, hdisjT.1⟩
  have hS₂ : R₂.IsSimple := by
    unfold GraphWalk.IsSimple
    rw [R₂.support_eq_cons]
    exact List.nodup_cons.mpr ⟨fun h => hdisjT.2.2 b hbt₁ b h rfl, hdisjT.2.1⟩
  have hedR : (R₁.edges ++ R₂.edges).Nodup := by
    rw [hR, GraphWalk.edges_append] at hedRot
    exact hedRot
  have hedD := List.nodup_append.mp hedR
  have hP₀ := walkDrawing_isPathBetween C hS₁
  have hQ₀ := walkDrawing_isPathBetween C hS₂.reverse
  have hPs := walkDrawing_isSubdrawing C R₁
  have hQs := walkDrawing_isSubdrawing C R₂.reverse
  have hlenpos : ∀ {x y : S} (R : GraphWalk C.toGraph x y), x ≠ y →
      0 < (walkDrawing C R).length := by
    intro x y R hxy
    have hne : R.edges ≠ [] := by
      intro h
      have : R.length = 0 := by simp [GraphWalk.length, h]
      exact hxy (GraphWalk.eq_of_length_eq_zero this)
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
    have hfin : (walkDrawing C R).E.Finite := (walkDrawing C R).finite_edges
    refine Set.ncard_pos hfin |>.mpr ⟨e, ?_⟩
    rw [walkDrawing_E]
    exact he
  refine ⟨_, _, hP₀, hQ₀, hPs, hQs, hlenpos _ hab, hlenpos _ hab, ?_, ?_, ?_⟩
  · rw [walkDrawing_V, walkDrawing_V]
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, GraphWalk.support_reverse, List.mem_reverse,
      mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨h₁, h₂⟩
      rw [R₁.support_eq_cons] at h₁
      rw [R₂.support_eq_cons] at h₂
      rcases List.mem_cons.mp h₁ with h₁ | h₁
      · exact Or.inl h₁
      · rcases List.mem_cons.mp h₂ with h₂ | h₂
        · exact Or.inr h₂
        · exact (hdisjT.2.2 x h₁ x h₂ rfl).elim
    · rintro (rfl | rfl)
      · exact ⟨R₁.start_mem_support, R₂.end_mem_support⟩
      · exact ⟨R₁.end_mem_support, R₂.start_mem_support⟩
  · rw [walkDrawing_E, walkDrawing_E]
    refine disjoint_left.mpr fun e he₁ he₂ => ?_
    simp only [mem_ofPred_eq, GraphWalk.edges_reverse, List.mem_reverse] at he₁ he₂
    exact hedD.2.2 e he₁ e he₂ rfl
  · apply ext_of_V_E
    · rw [sup_V hPs hQs, walkDrawing_V, walkDrawing_V, hV]
      ext x
      simp only [mem_union, mem_ofPred_eq, GraphWalk.support_reverse, List.mem_reverse]
      rw [← hmemRot x, hR, GraphWalk.mem_support_append]
    · rw [sup_E hPs hQs, walkDrawing_E, walkDrawing_E, hE]
      ext e
      simp only [mem_union, mem_ofPred_eq, GraphWalk.edges_reverse, List.mem_reverse]
      rw [← hmemE e, hR, GraphWalk.edges_append, List.mem_append]
end GraphMinor.Surface.Drawing
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface

variable {S : Type} [TopologicalSpace S]
theorem _root_.GraphMinor.Surface.IsClosedDisc.isClosed [T2Space S] {Δ : Set S}
    (h : IsClosedDisc Δ) : IsClosed Δ :=
  h.isCompact.isClosed
variable [T2Space S]
omit [T2Space S] in
theorem exists_split_edge {Γ : Drawing S} {a b : S} (W : GraphWalk Γ.toGraph a b) {e : Set S}
    (he : e ∈ W.edges) :
    ∃ (x y : S) (W₁ : GraphWalk Γ.toGraph a x) (h : Γ.toGraph.IsLink e x y)
      (W₂ : GraphWalk Γ.toGraph y b), W = W₁.append (.cons h W₂) := by
  induction W with
  | nil h => simp at he
  | cons h r ih =>
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨_, _, .nil h.left_mem, h, r, rfl⟩
    · obtain ⟨x, y, W₁, h', W₂, rfl⟩ := ih he
      exact ⟨x, y, .cons h W₁, h', W₂, rfl⟩
omit [TopologicalSpace S] [T2Space S] in
theorem support_of_length_zero {G : Graph S (Set S)} {a b : S} {W : GraphWalk G a b}
    (h : W.length = 0) : W.support = [a] ∧ W.edges = [] := by
  cases W with
  | nil _ => exact ⟨rfl, rfl⟩
  | cons h' r => simp at h
omit [T2Space S] in
theorem exists_walk_at {C : Drawing S} (hC : C.IsCircuit) {v : S} (hv : v ∈ C.V) :
    ∃ W : GraphWalk C.toGraph v v, W.IsSimpleClosed ∧ 0 < W.length ∧
      C.V = {x | x ∈ W.support} ∧ C.E = {e | e ∈ W.edges} := by
  obtain ⟨u, W, ⟨hnd, hed⟩, hpos, hV, hE⟩ := hC
  rw [hV] at hv
  obtain ⟨W₁, W₂, rfl⟩ := W.exists_append_of_mem hv
  refine ⟨W₂.append W₁, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have h1 : (W₁.append W₂).support.tail = W₁.support.tail ++ W₂.support.tail := by
      rw [GraphWalk.support_append, W₁.support_eq_cons]; simp
    have h2 : (W₂.append W₁).support.tail = W₂.support.tail ++ W₁.support.tail := by
      rw [GraphWalk.support_append, W₂.support_eq_cons]; simp
    rw [h2]
    rw [h1] at hnd
    exact (List.perm_append_comm.nodup_iff).mp hnd
  · rw [GraphWalk.edges_append]
    rw [GraphWalk.edges_append] at hed
    exact (List.perm_append_comm.nodup_iff).mp hed
  · rw [GraphWalk.length_append] at hpos ⊢
    omega
  · rw [hV]
    ext x
    simp only [mem_ofPred_eq, GraphWalk.mem_support_append, or_comm]
  · rw [hE]
    ext e
    simp only [mem_ofPred_eq, GraphWalk.edges_append, List.mem_append, or_comm]
omit [T2Space S] in
theorem IsCircuit.E_eq_of_loop {C : Drawing S} (hC : C.IsCircuit) {f : Set S} (hf : f ∈ C.E)
    {v : S} (hl : closure f ∩ C.V = {v}) : C.E = {f} := by
  have hv : v ∈ C.V := by
    have : v ∈ closure f ∩ C.V := by rw [hl]; simp
    exact this.2
  obtain ⟨W, ⟨hnd, hed⟩, hpos, hV, hE⟩ := exists_walk_at hC hv
  have hloop : C.toGraph.IsLink f v v := ⟨hf, hv, hv, by simpa using hl⟩
  cases W with
  | nil _ => simp at hpos
  | @cons _ w _ e h r =>
    have hr : r.IsSimple := by simpa [GraphWalk.IsSimple] using hnd
    have hfr : f ∉ r.edges := by
      intro hfr
      obtain ⟨x, y, R₁, h', R₂, rfl⟩ := exists_split_edge r hfr
      have hxv : x = v := by
        have : x ∈ closure f ∩ C.V := by rw [h'.2.2.2]; simp
        rw [hl] at this
        exact this
      have hyv : y = v := by
        have : y ∈ closure f ∩ C.V := by rw [h'.2.2.2]; simp
        rw [hl] at this
        exact this
      subst hxv
      obtain rfl := hyv
      have hsplit : ((R₁.support ++ (GraphWalk.cons h' R₂).support.tail).Nodup) := by
        have h'' : (R₁.append (GraphWalk.cons h' R₂)).support.Nodup := hr
        rwa [GraphWalk.support_append] at h''
      have hd := List.nodup_append.mp hsplit
      exact hd.2.2 y R₁.end_mem_support y R₂.start_mem_support rfl
    have hfe : e = f := by
      have hmem : f ∈ (GraphWalk.cons h r).edges := by
        rw [hE] at hf
        exact hf
      rcases List.mem_cons.mp hmem with h1 | h1
      · exact h1.symm
      · exact absurd h1 hfr
    subst hfe
    have hwv : w = v := by
      have : w ∈ closure e ∩ C.V := by rw [h.2.2.2]; simp
      rw [hl] at this
      exact this
    subst hwv
    have h₀ := support_of_length_zero hr.length_eq_zero
    rw [hE]
    ext x
    simp [h₀.2]
end GraphMinor.GM11
end
section
namespace GraphMinor.Surface
open Set Function Metric Topology unitInterval

theorem convex_openUnitDisc : Convex ℝ OpenUnitDisc :=
  convex_ball 0 1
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
theorem length_support {α β : Type} {G : Graph α β} {a b : α} (W : GraphWalk G a b) :
    W.support.length = W.length + 1 := by
  induction W with
  | nil _ => simp
  | cons h r ih => simp [ih]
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
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric
end GraphMinor.Surface
end
section
namespace GraphMinor.GM09
open Set Topology Graph Function GraphMinor.Surface

structure CyclicPerm (α : Type) where
  bar : Set α
  toFun : α → α
  finite_bar : bar.Finite
  bijOn : BijOn toFun bar bar
  single_orbit : ∀ x ∈ bar, ∀ y ∈ bar, ∃ k : ℕ, (toFun^[k]) x = y
instance {α : Type} : CoeFun (CyclicPerm α) (fun _ => α → α) :=
  ⟨CyclicPerm.toFun⟩
namespace CyclicPerm
variable {α : Type} (Ω : CyclicPerm α)
def FirstHitIn (X : Set α) (x y : α) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ (Ω.toFun^[k]) x = y ∧ y ∈ X ∧ ∀ j : ℕ, 1 ≤ j → j < k → (Ω.toFun^[j]) x ∉ X
def IsClockwiseSeq (L : List α) : Prop :=
  L.Nodup ∧ (∀ v ∈ L, v ∈ Ω.bar) ∧
    ∀ (i : ℕ) (hi : i < L.length),
      Ω.FirstHitIn {v | v ∈ L} (L[i]) (L[(i + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)))
def IsClockwise3 (v₁ v₂ v₃ : α) : Prop :=
  Ω.IsClockwiseSeq [v₁, v₂, v₃]
def interval (v₁ v₂ : α) : Set α :=
  {v ∈ Ω.bar \ {v₁, v₂} | Ω.IsClockwise3 v₁ v v₂}
end CyclicPerm
def IsGraphPathWithEnds {α : Type} {β : Type} (G P : Graph α β) (a b : α) : Prop :=
  P ≤ G ∧ ∃ W : GraphWalk P a b, W.IsSimple ∧
    V(P) = {x | x ∈ W.support} ∧ E(P) = {e | e ∈ W.edges}
def subgraphUnion {α : Type} {β : Type} (G G₁ G₂ : Graph α β) : Graph α β :=
  (G.induce (V(G₁) ∪ V(G₂))).restrict (E(G₁) ∪ E(G₂))
def subgraphSUnion {α : Type} {β : Type} (G : Graph α β) (P_set : Set (Graph α β)) :
    Graph α β :=
  (G.induce (⋃ P ∈ P_set, V(P))).restrict (⋃ P ∈ P_set, E(P))
def deleteVertices {α : Type} {β : Type} (G : Graph α β) (X : Set α) : Graph α β :=
  G.induce (V(G) \ X)
structure Society (α : Type) (β : Type) where
  G : Graph α β
  Ω : CyclicPerm α
  finite_V : V(G).Finite
  finite_E : E(G).Finite
  bar_subset : Ω.bar ⊆ V(G)
def AgreesWithOArcHomeo {S : Type} [TopologicalSpace S] {α : Type}
    (ν : α → S) (Ω : CyclicPerm α) (C : Set S) (φ : Circle ≃ₜ C) : Prop :=
  (∀ v ∈ Ω.bar, ν v ∈ C) ∧
    ∀ v₁ v₂ v₃ : α, Ω.IsClockwise3 v₁ v₂ v₃ →
      ∃ (t₁ t₂ t₃ : ℝ), t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < t₁ + 2 * Real.pi ∧
        (φ (Circle.exp t₁)).1 = ν v₁ ∧
        (φ (Circle.exp t₂)).1 = ν v₂ ∧
        (φ (Circle.exp t₃)).1 = ν v₃
def Avoids {α : Type} {β : Type} (P : Graph α β) (Z : Set α) : Prop :=
  Disjoint Z V(P)
end GraphMinor.GM09
end
section
namespace GraphMinor.GM14
open Set Topology Graph GraphMinor.Surface GraphMinor.GM09 GraphMinor.GM10
  GraphMinor.GM11 Hypergraph

section SurfaceDefs
variable {S : Type} [TopologicalSpace S] [T1Space S]
def IsCorrespondingAtom (H K : Drawing S) (x x' : Set S) : Prop :=
  x ∈ H.A ∧ x' ∈ K.A ∧
    ((∃ v ∈ H.V, x = {v} ∧ x' = {v}) ∨
      (x ∈ H.E ∧ x' ∈ K.R ∧ x ⊆ x') ∨
      (x ∈ H.R ∧ ∃ v ∈ K.V ∩ x, x' = {v}))
def IsRespectfulDrawingTangle (H : Drawing S) (θ : ℕ)
    (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))) : Prop :=
  (PaintingOrDrawing.drawing H).IsTwoCell ∧
    IsTangle H.toHypergraph θ T ∧
    (PaintingOrDrawing.drawing H).IsRespectful θ T
noncomputable def tangleMetric (H K : Drawing S) (ins : Drawing S → Set S) (θ : ℕ)
    (x y : Set S) : ℕ :=
  open Classical in
  if x = y then 0
  else if ∃ (u : S) (W : GraphWalk K.toGraph u u) (x' y' : Set S),
      IsCorrespondingAtom H K x x' ∧ IsCorrespondingAtom H K y y' ∧
      W.length < 2 * θ ∧ x' ⊆ insWalk ins K W ∧ y' ⊆ insWalk ins K W then
    sInf {k : ℕ | ∃ (u : S) (W : GraphWalk K.toGraph u u) (x' y' : Set S),
      IsCorrespondingAtom H K x x' ∧ IsCorrespondingAtom H K y y' ∧
      W.length < 2 * θ ∧ W.length = 2 * k ∧ x' ⊆ insWalk ins K W ∧ y' ⊆ insWalk ins K W}
  else θ
def HasTangleMetric (H : Drawing S) (θ : ℕ)
    (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d : Set S → Set S → ℕ) : Prop :=
  IsRespectfulDrawingTangle H θ T ∧
    ∃ (K : Drawing S) (ins : Drawing S → Set S),
      (PaintingOrDrawing.drawing H).IsRadialDrawing K ∧
      IsDerivedSlope (PaintingOrDrawing.drawing H) K θ T ins ∧
      ∀ x ∈ H.A, ∀ y ∈ H.A, d x y = tangleMetric H K ins θ x y
def IsHPathWithEnds {α : Type} {β : Type} (G H P : Graph α β) (a b : α) : Prop :=
  H ≤ G ∧ IsGraphPathWithEnds G P a b ∧ a ≠ b ∧ a ∈ V(H) ∧ b ∈ V(H) ∧
    V(P) ∩ V(H) = {a, b} ∧ Disjoint E(P) E(H)
structure SpanEmbedding {α : Type} {β : Type} (H : Drawing S) (G : Graph α β) where
  imageGraph : Graph α β
  vMap : S → α
  eMap : Set S → β
  imageGraph_le : imageGraph ≤ G
  bijOn_v : BijOn vMap H.V V(imageGraph)
  bijOn_e : BijOn eMap H.E E(imageGraph)
  inc_iff : ∀ e ∈ H.E, ∀ v ∈ H.V, imageGraph.Inc (eMap e) (vMap v) ↔ v ∈ closure e
def IsDial (H : Drawing S) (F Δ : Set S) : Prop :=
  IsClosedDisc Δ ∧ subBd Δ = F ∧
    (Δ ∩ H.U ⊆ F ∨
      ∃ u v : S, u ≠ v ∧ F ∩ H.V = {u, v} ∧ (H.interSet Δ).IsPathBetween u v)
def IsRigid (H : Drawing S) : Prop :=
  ∀ F : Set S, IsOArc F → F ∩ H.U ⊆ H.V → (F ∩ H.V).ncard ≤ 2 →
    ∃ Δ : Set S, IsDial H F Δ
def IsNaturalOrderFrom {α : Type} (α_pt : α → S) (Ω : CyclicPerm α) (F : Set S) : Prop :=
  IsOArc F ∧ ∃ φ : Circle ≃ₜ F, AgreesWithOArcHomeo α_pt Ω F φ
structure IsGraphSegregation {α : Type} {β : Type} (G : Graph α β)
    (S_seg : Set (Society α β)) : Prop where
  finite : S_seg.Finite
  le : ∀ S₀ ∈ S_seg, S₀.G ≤ G
  union_eq : subgraphSUnion G ((fun S₀ : Society α β => S₀.G) '' S_seg) = G
  vertex_inter_subset : ∀ S₁ ∈ S_seg, ∀ S₂ ∈ S_seg, S₁ ≠ S₂ →
    V(S₁.G) ∩ V(S₂.G) ⊆ S₁.Ω.bar ∩ S₂.Ω.bar
  edge_disjoint : ∀ S₁ ∈ S_seg, ∀ S₂ ∈ S_seg, S₁ ≠ S₂ → Disjoint E(S₁.G) E(S₂.G)
def segregationVertices {α : Type} {β : Type} (S_seg : Set (Society α β)) : Set α :=
  ⋃ S₀ ∈ S_seg, S₀.Ω.bar
structure IsSurfaceArrangement {α : Type} {β : Type}
    (S_seg : Set (Society α β)) (α_disc : Society α β → Set S) (α_pt : α → S) : Prop where
  isClosedDisc : ∀ S₀ ∈ S_seg, IsClosedDisc (α_disc S₀) ∧
    ∀ x ∈ S₀.Ω.bar, α_pt x ∈ subBd (α_disc S₀)
  inter_discs : ∀ S₁ ∈ S_seg, ∀ S₂ ∈ S_seg, S₁ ≠ S₂ →
    α_disc S₁ ∩ α_disc S₂ ⊆ α_pt '' (S₁.Ω.bar ∩ S₂.Ω.bar)
  inter_bd : ∀ S₀ ∈ S_seg, α_disc S₀ ∩ bd S ⊆ α_pt '' S₀.Ω.bar
  injOn_pts : InjOn α_pt (segregationVertices S_seg)
  natural_order : ∀ S₀ ∈ S_seg, IsNaturalOrderFrom α_pt S₀.Ω (subBd (α_disc S₀))
end SurfaceDefs
end GraphMinor.GM14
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
theorem IsCircuit.E_nonempty {C : Drawing S} (hC : C.IsCircuit) : C.E.Nonempty := by
  obtain ⟨u, W, -, hpos, -, hE⟩ := hC
  cases W with
  | nil _ => simp at hpos
  | @cons _ w _ e h r => exact ⟨e, h.1⟩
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
open Set Topology GraphMinor.Surface unitInterval

variable {S : Type} [TopologicalSpace S] [T1Space S]
omit [T1Space S] in
theorem mem_E_of_mem_edges {N : Drawing S} {u v : S} (W : GraphWalk N.toGraph u v) {e : Set S}
    (he : e ∈ W.edges) : e ∈ N.E := by
  induction W with
  | nil => exact absurd he List.not_mem_nil
  | cons h r ih =>
    rcases List.mem_cons.mp he with rfl | h'
    · exact h.1
    · exact ih h'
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
section Paths
variable [T2Space S]
omit [T2Space S] in
theorem mem_V_of_mem_support {Γ : Drawing S} {a b : S} (W : GraphWalk Γ.toGraph a b) {x : S}
    (hx : x ∈ W.support) : x ∈ Γ.V := by
  induction W with
  | nil h =>
    rcases List.mem_singleton.mp hx with rfl
    exact h
  | @cons a y b e hl r ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hl.2.1
    · exact ih hx
omit [T2Space S] in
theorem mem_support_of_mem_edges {Γ : Drawing S} {a b : S} (W : GraphWalk Γ.toGraph a b) {f : Set S}
    (hf : f ∈ W.edges) {x : S} (hxf : x ∈ closure f) (hxV : x ∈ Γ.V) : x ∈ W.support := by
  induction W with
  | nil _ => simp [GraphWalk.edges] at hf
  | @cons a y b e hl r ih =>
    rcases List.mem_cons.mp hf with rfl | hf
    · have : x ∈ closure f ∩ Γ.V := ⟨hxf, hxV⟩
      rw [hl.2.2.2] at this
      rcases this with rfl | rfl
      · exact (GraphWalk.cons hl r).start_mem_support
      · exact List.mem_cons_of_mem _ r.start_mem_support
    · exact List.mem_cons_of_mem _ (ih hf)
theorem walk_isLine (Γ : Drawing S) {a b : S} (W : GraphWalk Γ.toGraph a b) (hW : W.IsSimple)
    (hab : a ≠ b) : IsLineWithEnds ({x | x ∈ W.support} ∪ ⋃ e ∈ {e | e ∈ W.edges}, closure e) a b := by
  induction W with
  | nil _ => exact absurd rfl hab
  | @cons a y b e hl r ih =>
    have hnd : a ∉ r.support ∧ r.IsSimple := by
      have := List.nodup_cons.mp hW
      exact ⟨this.1, this.2⟩
    have hay : a ≠ y := fun h => hnd.1 (h ▸ r.start_mem_support)
    have hline : IsLineWithEnds (closure e) y a := by
      rcases Γ.edge_cond e hl.1 with ⟨u, v, -, hcap, hL⟩ | ⟨u, hcap, -⟩
      · have heq : ({u, v} : Set S) = {a, y} := hcap.symm.trans hl.2.2.2
        have hu : u ∈ ({a, y} : Set S) := heq ▸ mem_insert u _
        have hv : v ∈ ({a, y} : Set S) := heq ▸ mem_insert_of_mem u rfl
        have ha : a ∈ ({u, v} : Set S) := heq ▸ mem_insert a _
        have hy : y ∈ ({u, v} : Set S) := heq ▸ mem_insert_of_mem a rfl
        rcases hu with rfl | rfl
        · rcases hy with rfl | rfl
          · exact absurd rfl hay
          · exact GraphMinor.GM11.IsLineWithEnds.symm hL
        · rcases ha with rfl | rfl
          · exact absurd rfl hay
          · exact hL
      · exfalso
        have heq : ({u} : Set S) = {a, y} := hcap.symm.trans hl.2.2.2
        have h₁ : a ∈ ({u} : Set S) := heq ▸ mem_insert a _
        have h₂ : y ∈ ({u} : Set S) := heq ▸ mem_insert_of_mem a rfl
        exact hay (h₁.trans h₂.symm)
    have hae : a ∈ closure e := by
      have : a ∈ closure e ∩ Γ.V := by rw [hl.2.2.2]; exact mem_insert a _
      exact this.1
    have hye : y ∈ closure e := by
      have : y ∈ closure e ∩ Γ.V := by rw [hl.2.2.2]; exact mem_insert_of_mem a rfl
      exact this.1
    have hcons : ({x | x ∈ (GraphWalk.cons hl r).support} ∪
        ⋃ f ∈ {f | f ∈ (GraphWalk.cons hl r).edges}, closure f) =
        closure e ∪ ({x | x ∈ r.support} ∪ ⋃ f ∈ {f | f ∈ r.edges}, closure f) := by
      ext x
      constructor
      · rintro (hx | hx)
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inl hae
          · exact Or.inr (Or.inl hx)
        · obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp hx
          rcases List.mem_cons.mp hf with rfl | hf
          · exact Or.inl hxf
          · exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨f, hf, hxf⟩))
      · rintro (hx | hx | hx)
        · exact Or.inr (mem_iUnion₂.mpr ⟨e, List.mem_cons_self .., hx⟩)
        · exact Or.inl (List.mem_cons_of_mem _ hx)
        · obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp hx
          exact Or.inr (mem_iUnion₂.mpr ⟨f, List.mem_cons_of_mem _ hf, hxf⟩)
    rw [hcons]
    have hcap : closure e ∩ ({x | x ∈ r.support} ∪ ⋃ f ∈ {f | f ∈ r.edges}, closure f) = {y} := by
      apply subset_antisymm
      · rintro x ⟨hxe, hx⟩
        have hV : x ∈ Γ.V → x = y := fun hxV => by
          have h₁ : x ∈ closure e ∩ Γ.V := ⟨hxe, hxV⟩
          rw [hl.2.2.2] at h₁
          rcases h₁ with rfl | h₁
          · exfalso
            rcases hx with hx | hx
            · exact hnd.1 hx
            · obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp hx
              exact hnd.1 (mem_support_of_mem_edges r hf hxf hxV)
          · exact h₁
        by_cases hxV : x ∈ Γ.V
        · exact hV hxV
        · exfalso
          rcases hx with hx | hx
          · exact hxV (mem_V_of_mem_support r hx)
          · obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp hx
            have hfE : f ∈ Γ.E := mem_E_of_mem_edges r hf
            have h₁ : x ∈ e := by
              rw [← Γ.closure_diff_V hl.1]
              exact ⟨hxe, hxV⟩
            have h₂ : x ∈ f := by
              rw [← Γ.closure_diff_V hfE]
              exact ⟨hxf, hxV⟩
            have := Γ.edge_eq_of_mem hl.1 hfE h₁ h₂
            subst this
            exact hnd.1 (mem_support_of_mem_edges r hf hae hl.2.1)
      · rintro x rfl
        exact ⟨hye, Or.inl r.start_mem_support⟩
    by_cases hyb : y = b
    · subst hyb
      cases r with
      | nil h =>
        have : closure e ∪ ({x | x ∈ (GraphWalk.nil h).support} ∪
            ⋃ f ∈ {f | f ∈ (GraphWalk.nil h : GraphWalk Γ.toGraph y y).edges}, closure f) =
            closure e := by
          refine union_eq_left.mpr (union_subset ?_ ?_)
          · intro x hx
            rcases List.mem_singleton.mp hx with rfl
            exact hye
          · intro x hx
            obtain ⟨f, hf, -⟩ := mem_iUnion₂.mp hx
            exact absurd hf (List.not_mem_nil)
        rw [this]
        exact GraphMinor.GM11.IsLineWithEnds.symm hline
      | cons h r' =>
        exfalso
        have := (List.nodup_cons.mp hnd.2).1
        exact this r'.end_mem_support
    · exact IsLineWithEnds.union hline (ih hnd.2 hyb) hcap
theorem isLine_of_isPathBetween {P : Drawing S} {a b : S} (hP : P.IsPathBetween a b)
    (hab : a ≠ b) : IsLineWithEnds P.U a b := by
  obtain ⟨W, hW, hV, hE⟩ := hP
  have := walk_isLine P W hW hab
  rwa [← hV, ← hE, ← Drawing.U_eq] at this
end Paths
section Tangle
variable [T1Space S] {Γ : PaintingOrDrawing S} {Γ' : Drawing S} {θ : ℕ}
  {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))} {ins : Drawing S → Set S}
omit [T1Space S] in
theorem two_mul_count_le {G : Drawing S} (X : Set S) [DecidablePred (· ∈ X)]
    (hb : ∀ e x y, G.toGraph.IsLink e x y → (x ∈ X ↔ y ∉ X)) {u v : S}
    (W : GraphWalk G.toGraph u v) :
    W.length + (if v ∈ X then 1 else 0) ≤
      2 * (W.support.tail.countP (· ∈ X)) + (if u ∈ X then 1 else 0) := by
  induction W with
  | nil _ => simp [GraphWalk.length, GraphWalk.edges, GraphWalk.support]
  | @cons a y b e hl r ih =>
    have h₁ := hb e a y hl
    have hsup : (GraphWalk.cons hl r).support.tail = r.support := rfl
    have hsup₂ : r.support = y :: r.support.tail := by
      cases r <;> rfl
    have hlen : (GraphWalk.cons hl r).length = r.length + 1 := rfl
    rw [hsup, hlen]
    rw [hsup₂, List.countP_cons]
    by_cases hy : y ∈ X
    · have ha : a ∉ X := fun h => (h₁.mp h) hy
      simp only [hy, ha, ite_true, ite_false, decide_true] at ih ⊢
      omega
    · have ha : a ∈ X := h₁.mpr hy
      simp only [hy, ha, ite_true, ite_false, decide_false] at ih ⊢
      omega
omit [T1Space S] in
theorem bipartite_of_preRadial (hrad : Γ.IsPreRadialDrawing Γ') :
    ∀ e x y, Γ'.toGraph.IsLink e x y → (x ∈ Γ.V ↔ y ∉ Γ.V) := by
  intro e x y hl
  obtain ⟨v, hv, w, ⟨-, hw⟩, hcap⟩ := hrad.2.2.2.2.1 e hl.1
  have heq : ({x, y} : Set S) = {v, w} := hl.2.2.2.symm.trans hcap
  have hx : x ∈ ({v, w} : Set S) := heq ▸ mem_insert x _
  have hy : y ∈ ({v, w} : Set S) := heq ▸ mem_insert_of_mem x rfl
  have hv' : v ∈ ({x, y} : Set S) := heq ▸ mem_insert v _
  have hw' : w ∈ ({x, y} : Set S) := heq ▸ mem_insert_of_mem v rfl
  rcases hx with rfl | rfl
  · rcases hw' with rfl | rfl
    · exact absurd hv hw
    · exact ⟨fun _ => hw, fun _ => hv⟩
  · rcases hy with rfl | rfl
    · exact ⟨fun h => absurd h hw, fun h => absurd hv h⟩
    · rcases hv' with rfl | rfl <;> exact absurd hv hw
end Tangle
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
theorem lineDrawing_E (hK : IsLineWithEnds K c x) (hcx : c ≠ x) :
    (lineDrawing hK hcx).E = {K \ {c, x}} := by
  apply subset_antisymm
  · rintro C ⟨-, hsub, -, hmax⟩
    exact (hmax _ Subset.rfl (isPathConnected_sdiff_pair hK) hsub).symm
  · rintro _ rfl
    refine ⟨(isPathConnected_sdiff_pair hK).nonempty, Subset.rfl,
      isPathConnected_sdiff_pair hK, fun D hD _ hsub => subset_antisymm hD hsub⟩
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
def scaleDisc (t : I) (z : ClosedUnitDisc) : ClosedUnitDisc :=
  ⟨(t : ℝ) • z.1, by
    have hz : ‖z.1‖ ≤ 1 := by simpa [ClosedUnitDisc] using z.2
    have ht : (t : ℝ) ≤ 1 := t.2.2
    have h0 : (0 : ℝ) ≤ t := t.2.1
    have : ‖(t : ℝ) • z.1‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg h0]
      nlinarith [norm_nonneg z.1]
    simpa [ClosedUnitDisc] using this⟩
theorem continuous_scaleDisc (z : ClosedUnitDisc) : Continuous fun t : I => scaleDisc t z :=
  Continuous.subtype_mk (by fun_prop) _
theorem scaleDisc_one (z : ClosedUnitDisc) : scaleDisc 1 z = z := by
  apply Subtype.ext
  simp [scaleDisc]
theorem norm_scaleDisc (t : I) (z : ClosedUnitDisc) : ‖(scaleDisc t z).1‖ = t * ‖z.1‖ := by
  simp only [scaleDisc, norm_smul]
  rw [Real.norm_of_nonneg t.2.1]
theorem norm_le_one_disc (z : ClosedUnitDisc) : ‖z.1‖ ≤ 1 := by
  simpa [ClosedUnitDisc] using z.2
def discCentre : ClosedUnitDisc := ⟨0, by simp [ClosedUnitDisc]⟩
theorem scaleDisc_zero_eq (z : ClosedUnitDisc) : scaleDisc 0 z = discCentre := by
  apply Subtype.ext
  simp [scaleDisc, discCentre]
theorem isPathConnected_disc_sdiff {D A : Set S} (hD : IsClosedDisc D) (hA : A ∩ D ⊆ discBd D) :
    IsPathConnected (D \ A) := by
  obtain ⟨φ⟩ := id hD
  have hb := disc_boundary D φ
  let c : S := (φ discCentre).1
  have hbd : ∀ z : ClosedUnitDisc, ‖z.1‖ < 1 → (φ z).1 ∉ A := by
    intro z hz hzA
    have : (φ z).1 ∈ discBd D := hA ⟨hzA, (φ z).2⟩
    rw [hb] at this
    obtain ⟨w, hw, he⟩ := this
    have : w = z := φ.injective (Subtype.ext he)
    subst this
    have hw' : ‖w.1‖ = 1 := by simpa [UnitCircle] using hw
    linarith
  have hcA : c ∈ D \ A := ⟨(φ _).2, hbd _ (by simp [discCentre])⟩
  refine ⟨c, hcA, fun {y} hy => ?_⟩
  obtain ⟨z, hz⟩ := φ.surjective ⟨y, hy.1⟩
  have hzy : (φ z).1 = y := by rw [hz]
  let g : I → S := fun t => (φ (scaleDisc t z)).1
  have hg : Continuous g :=
    continuous_subtype_val.comp (φ.continuous.comp (continuous_scaleDisc z))
  have h0 : g 0 = c := by simp only [g, c, scaleDisc_zero_eq]
  have h1 : g 1 = y := by simp only [g, scaleDisc_one, hzy]
  refine ⟨⟨⟨g, hg⟩, h0, h1⟩, fun t => ⟨(φ _).2, ?_⟩⟩
  change g t ∉ A
  have hle := norm_le_one_disc z
  by_cases ht : t = 1
  · rw [ht, h1]
    exact hy.2
  · have ht' : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => ht (Subtype.ext h)
    refine hbd _ ?_
    rw [norm_scaleDisc]
    nlinarith [t.2.1, norm_nonneg z.1]
theorem interior_eq_sdiff_discBd (hS : IsClosedSurface S) {D : Set S} (hD : IsClosedDisc D) :
    interior D = D \ discBd D := by
  have : T2Space S := hS.2.1
  rw [← IsClosedDisc.frontier_eq_discBd hS hD]
  have hc : IsClosed D := hD.isCompact.isClosed
  ext x
  constructor
  · intro hx
    exact ⟨interior_subset hx, fun h => h.2 hx⟩
  · rintro ⟨hx, hn⟩
    by_contra h
    exact hn ⟨subset_closure hx, h⟩
theorem isOpenDisc_interior (hS : IsClosedSurface S) {D : Set S} (hD : IsClosedDisc D) :
    IsOpenDisc (D \ discBd D) := by
  refine ⟨interior_eq_sdiff_discBd hS hD ▸ isOpen_interior, ?_⟩
  obtain ⟨φ⟩ := id hD
  have hsub : OpenUnitDisc ⊆ ClosedUnitDisc := Metric.ball_subset_closedBall
  let m : OpenUnitDisc → S := fun z => (φ (inclusion hsub z)).1
  have hm : IsEmbedding m :=
    IsEmbedding.subtypeVal.comp (φ.isEmbedding.comp (IsEmbedding.inclusion hsub))
  have hr : range m = D \ discBd D := by
    rw [disc_boundary D φ]
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨(φ _).2, ?_⟩
      rintro ⟨w, hw, he⟩
      have hw' : w = inclusion hsub z := φ.injective (Subtype.ext he)
      subst hw'
      have h₁ : ‖z.1‖ < 1 := by simpa [OpenUnitDisc] using z.2
      have h₂ : ‖z.1‖ = 1 := by simpa [UnitCircle] using hw
      linarith
    · rintro ⟨hy, hn⟩
      obtain ⟨w, hw⟩ := φ.surjective ⟨y, hy⟩
      have hle := norm_le_one_disc w
      have hlt : ‖w.1‖ < 1 := by
        refine lt_of_le_of_ne hle fun h => hn ⟨w, by simpa [UnitCircle] using h, by simp [hw]⟩
      refine ⟨⟨w.1, by simpa [OpenUnitDisc] using hlt⟩, ?_⟩
      simp [m, inclusion, hw]
  exact ⟨hm.toHomeomorph.trans (Homeomorph.setCongr hr)⟩
theorem exists_mem_arcComponent {F : Set S} {x : S} (hx : x ∈ F) :
    ∃ C ∈ arcComponentsIn F, x ∈ C := by
  refine ⟨pathComponentIn F x, ⟨⟨x, mem_pathComponentIn_self hx⟩, pathComponentIn_subset,
    isPathConnected_pathComponentIn hx, fun D hD hc hsub => ?_⟩, mem_pathComponentIn_self hx⟩
  exact subset_antisymm (hc.subset_pathComponentIn (hsub (mem_pathComponentIn_self hx)) hD) hsub
theorem arcComponent_eq {F C D : Set S} (hC : C ∈ arcComponentsIn F) (hD : D ∈ arcComponentsIn F)
    {x : S} (hxC : x ∈ C) (hxD : x ∈ D) : C = D := by
  have hu : IsPathConnected (C ∪ D) := hC.2.2.1.union hD.2.2.1 ⟨x, hxC, hxD⟩
  have h₁ := hC.2.2.2 _ (union_subset hC.2.1 hD.2.1) hu subset_union_left
  have h₂ := hD.2.2.2 _ (union_subset hC.2.1 hD.2.1) hu subset_union_right
  exact h₂.symm.trans h₁ |>.symm
theorem componentsIn_of_partition {Y : Set S} {F : Set (Set S)}
    (hF : ∀ a ∈ F, IsOpen a ∧ IsPreconnected a ∧ a.Nonempty)
    (hd : ∀ a ∈ F, ∀ b ∈ F, (a ∩ b).Nonempty → a = b) (hY : ⋃₀ F = Y) : componentsIn Y = F := by
  have key : ∀ a ∈ F, ∀ x ∈ a, connectedComponentIn Y x = a := by
    intro a ha x hx
    have haY : a ⊆ Y := fun y hy => hY ▸ ⟨a, ha, hy⟩
    have hxY := haY hx
    apply subset_antisymm _ ((hF a ha).2.1.subset_connectedComponentIn hx haY)
    have hrest : IsOpen (⋃₀ (F \ {a})) := isOpen_sUnion fun b hb => (hF b hb.1).1
    refine (isPreconnected_connectedComponentIn).subset_left_of_subset_union (hF a ha).1 hrest ?_ ?_
      ⟨x, mem_connectedComponentIn hxY, hx⟩
    · refine disjoint_left.mpr ?_
      rintro y hya ⟨b, hb, hyb⟩
      exact hb.2 (hd a ha b hb.1 ⟨y, hya, hyb⟩).symm
    · intro y hy
      have hy' : y ∈ Y := connectedComponentIn_subset _ _ hy
      rw [← hY] at hy'
      obtain ⟨b, hb, hyb⟩ := hy'
      by_cases hab : b = a
      · exact Or.inl (hab ▸ hyb)
      · exact Or.inr ⟨b, ⟨hb, hab⟩, hyb⟩
  ext a
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← hY] at hx
    obtain ⟨b, hb, hxb⟩ := hx
    rw [key b hb x hxb]
    exact hb
  · intro ha
    obtain ⟨x, hx⟩ := (hF a ha).2.2
    exact ⟨x, hY ▸ ⟨a, ha, hx⟩, key a ha x hx⟩
namespace Cell
variable (Γ : Painting S)
theorem isClosed_U (hP : ∀ r ∈ Γ.R, IsOpen r) : IsClosed Γ.U := by
  rw [← isOpen_compl_iff]
  have : Γ.Uᶜ = ⋃₀ Γ.R := by
    ext x
    constructor
    · intro hx
      have hx' : x ∈ univ \ Γ.U := ⟨trivial, hx⟩
      exact ⟨_, ⟨x, hx', rfl⟩, mem_connectedComponentIn hx'⟩
    · rintro ⟨r, ⟨y, -, rfl⟩, hx⟩
      exact (connectedComponentIn_subset _ _ hx).2
  rw [this]
  exact isOpen_sUnion hP
theorem mem_V_or_cell {x : S} (hx : x ∈ Γ.U) : x ∈ Γ.V ∨ ∃ e ∈ Γ.E, x ∈ e := by
  by_cases hV : x ∈ Γ.V
  · exact Or.inl hV
  · exact Or.inr (exists_mem_arcComponent ⟨hx, hV⟩)
variable {Γ}
theorem isClosedDisc_closure {e : Set S} (he : e ∈ Γ.E) : IsClosedDisc (closure e) :=
  (Γ.edge_cond e he).1
theorem closure_inter_V_subset (hS : IsClosedSurface S) {e : Set S} (he : e ∈ Γ.E) :
    closure e ∩ Γ.V ⊆ discBd (closure e) := by
  have := (Γ.edge_cond e he).2
  rwa [subBd_eq_frontier, IsClosedDisc.frontier_eq_discBd hS (isClosedDisc_closure he)] at this
theorem closure_sdiff_V (hS : IsClosedSurface S) (hU : IsClosed Γ.U) {e : Set S} (he : e ∈ Γ.E) :
    closure e \ Γ.V = e := by
  have hsub : e ⊆ Γ.U \ Γ.V := he.2.1
  have hcl : closure e ⊆ Γ.U := closure_minimal (hsub.trans sdiff_subset) hU
  have hpc := isPathConnected_disc_sdiff (isClosedDisc_closure he) (A := Γ.V) (by
    rw [inter_comm]
    exact closure_inter_V_subset hS he)
  refine he.2.2.2 _ (fun x hx => ⟨hcl hx.1, hx.2⟩) hpc fun x hx => ⟨subset_closure hx, (hsub hx).2⟩
theorem closure_inter_subset_V (hS : IsClosedSurface S) (hU : IsClosed Γ.U) {e f : Set S}
    (he : e ∈ Γ.E) (hf : f ∈ Γ.E) (hef : e ≠ f) : closure e ∩ closure f ⊆ Γ.V := by
  rintro x ⟨hxe, hxf⟩
  by_contra hV
  have h₁ : x ∈ e := closure_sdiff_V hS hU he ▸ (⟨hxe, hV⟩ : x ∈ closure e \ Γ.V)
  have h₂ : x ∈ f := closure_sdiff_V hS hU hf ▸ (⟨hxf, hV⟩ : x ∈ closure f \ Γ.V)
  exact hef (arcComponent_eq he hf h₁ h₂)
end Cell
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
variable [T2Space S]
theorem exists_boundary_drawing (hS : IsClosedSurface S) {Γ : Painting S} (hU : IsClosed Γ.U)
    {V₀ : Set S} (hfin : V₀.Finite) (hsub : Γ.V ⊆ V₀)
    (hne : ∀ e ∈ Γ.E, (V₀ ∩ discBd (closure e)).Nonempty) :
    ∃ D : Drawing S, D.U = V₀ ∪ ⋃ e ∈ Γ.E, discBd (closure e) ∧ D.V = V₀ := by
  classical
  have key : ∀ T : Finset (Set S), (∀ e ∈ T, e ∈ Γ.E) →
      ∃ D : Drawing S, D.U = V₀ ∪ ⋃ e ∈ T, discBd (closure e) ∧ D.V = V₀ := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨pointsDrawing hfin, by simp [pointsDrawing], rfl⟩
    | insert e T he ih =>
      intro hT
      obtain ⟨D, hU', hV'⟩ := ih fun f hf => hT f (Finset.mem_insert_of_mem hf)
      have hee := hT e (Finset.mem_insert_self _ _)
      obtain ⟨C, hCU, hCV⟩ := exists_drawing_on_oArc
        (Cell.isClosedDisc_closure hee).isOArc_discBd (hfin.inter_of_left _)
        (hne e hee) inter_subset_right
      have hmeet : D.U ∩ C.U ⊆ D.V ∩ C.V := by
        rw [hU', hV', hCU, hCV]
        rintro x ⟨hx | hx, hxb⟩
        · exact ⟨hx, hx, hxb⟩
        · obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp hx
          have hfe : e ≠ f := fun h => he (h ▸ hf)
          have hxV := Cell.closure_inter_subset_V hS hU hee (hT f (Finset.mem_insert_of_mem hf))
            hfe ⟨discBd_subset _ hxb, discBd_subset _ hxf⟩
          exact ⟨hsub hxV, hsub hxV, hxb⟩
      refine ⟨D.glue C hmeet, ?_, ?_⟩
      · change D.U ∪ C.U = _
        rw [hU', hCU]
        ext x
        simp only [mem_union, mem_iUnion, Finset.mem_insert, exists_prop]
        constructor
        · rintro ((h | ⟨f, hf, h⟩) | h)
          · exact Or.inl h
          · exact Or.inr ⟨f, Or.inr hf, h⟩
          · exact Or.inr ⟨e, Or.inl rfl, h⟩
        · rintro (h | ⟨f, rfl | hf, h⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
          · exact Or.inl (Or.inr ⟨f, hf, h⟩)
      · change D.V ∪ C.V = V₀
        rw [hV', hCV]
        exact union_eq_left.mpr inter_subset_left
  have hfe : Γ.E.Finite := Γ.finite_edges
  obtain ⟨D, hD, hV⟩ := key hfe.toFinset fun e he => hfe.mem_toFinset.mp he
  refine ⟨D, ?_, hV⟩
  rw [hD]
  simp only [hfe.mem_toFinset]
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval

variable {S : Type} [TopologicalSpace S]
theorem isPreconnected_iInter_of_antitone [CompactSpace S] [T2Space S] {K : ℕ → Set S}
    (hanti : ∀ n, K (n + 1) ⊆ K n) (hc : ∀ n, IsClosed (K n)) (hp : ∀ n, IsPreconnected (K n)) :
    IsPreconnected (⋂ n, K n) := by
  rw [isPreconnected_closed_iff]
  intro t t' ht ht' hsub hne hne'
  by_contra hemp
  let s := ⋂ n, K n
  have hs : IsClosed s := isClosed_iInter hc
  have hdis : Disjoint (s ∩ t) (s ∩ t') := by
    refine disjoint_left.mpr fun x hx hx' => hemp ⟨x, hx.1, hx.2, hx'.2⟩
  obtain ⟨O₁, O₂, h₁, h₂, hs₁, hs₂, hO⟩ := SeparatedNhds.of_isCompact_isCompact
    (hs.inter ht).isCompact (hs.inter ht').isCompact hdis
  have hex : ∃ n, K n ⊆ O₁ ∪ O₂ := by
    by_contra hno
    push Not at hno
    let L : ℕ → Set S := fun n => K n \ (O₁ ∪ O₂)
    have hLc : ∀ n, IsClosed (L n) := fun n => (hc n).sdiff (h₁.union h₂)
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed L
      (fun n x hx => ⟨hanti n hx.1, hx.2⟩)
      (fun n => by
        obtain ⟨x, hx, hn⟩ := not_subset.mp (hno n)
        exact ⟨x, hx, hn⟩) (hLc 0).isCompact hLc
    have hxs : x ∈ s := mem_iInter.mpr fun n => (mem_iInter.mp hx n).1
    have hn := (mem_iInter.mp hx 0).2
    rcases hsub hxs with h | h
    · exact hn (Or.inl (hs₁ ⟨hxs, h⟩))
    · exact hn (Or.inr (hs₂ ⟨hxs, h⟩))
  obtain ⟨n, hn⟩ := hex
  obtain ⟨x, hxs, hxt⟩ := hne
  obtain ⟨y, hys, hyt⟩ := hne'
  obtain ⟨z, -, hz₁, hz₂⟩ := hp n O₁ O₂ h₁ h₂ hn ⟨x, mem_iInter.mp hxs n, hs₁ ⟨hxs, hxt⟩⟩
    ⟨y, mem_iInter.mp hys n, hs₂ ⟨hys, hyt⟩⟩
  exact disjoint_left.mp hO hz₁ hz₂
theorem isPreconnected_annulus {a : ℝ} (ha : 0 ≤ a) :
    IsPreconnected {x : EuclideanPlane | a < ‖x‖ ∧ ‖x‖ < 1} := by
  have hrank : 1 < Module.rank ℝ EuclideanPlane := by
    apply Module.lt_rank_of_lt_finrank
    simp
  have hsph : IsPreconnected (Metric.sphere (0 : EuclideanPlane) 1) :=
    isPreconnected_sphere hrank 0 1
  have hI : IsPreconnected (Ioo a 1) := isPreconnected_Ioo
  have himg : {x : EuclideanPlane | a < ‖x‖ ∧ ‖x‖ < 1} =
      (fun p : ℝ × EuclideanPlane => p.1 • p.2) '' (Ioo a 1 ×ˢ Metric.sphere 0 1) := by
    ext x
    constructor
    · rintro ⟨h₁, h₂⟩
      have hx : ‖x‖ ≠ 0 := by linarith
      refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨⟨h₁, h₂⟩, ?_⟩, ?_⟩
      · simp [norm_smul, hx]
      · simp [smul_smul, hx]
    · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
      have hu' : ‖u‖ = 1 := by simpa using hu
      have ht0 : 0 ≤ t := by linarith [ht.1]
      simp only [mem_ofPred_eq, norm_smul, hu', mul_one, Real.norm_of_nonneg ht0]
      exact ht
  rw [himg]
  exact (hI.prod hsph).image _ (by fun_prop)
theorem isPreconnected_frontier [CompactSpace S] [T2Space S] {r : Set S} (hr : IsOpenDisc r) :
    IsPreconnected (frontier r) := by
  obtain ⟨hopen, ⟨φ⟩⟩ := hr
  let f : OpenUnitDisc → S := fun z => (φ z).1
  have hf : IsOpenEmbedding f := hopen.isOpenEmbedding_subtypeVal.comp φ.isOpenEmbedding
  have hfr : range f = r := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact (φ z).2
    · intro hy
      obtain ⟨z, hz⟩ := φ.surjective ⟨y, hy⟩
      exact ⟨z, by simp [f, hz]⟩
  let a : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have ha0 : ∀ n, 0 ≤ a n := fun n => by
    have : 1 / ((n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    simp only [a]
    linarith
  have ha1 : ∀ n, a n < 1 := fun n => by
    have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    simp only [a]
    linarith
  have hamono : ∀ n, a n ≤ a (n + 1) := fun n => by
    have : 1 / (((n + 1 : ℕ) : ℝ) + 2) ≤ 1 / ((n : ℝ) + 2) := by
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      linarith
    simp only [a]
    linarith
  let A : ℕ → Set OpenUnitDisc := fun n => {z | a n < ‖z.1‖}
  let K : ℕ → Set S := fun n => closure (f '' A n)
  have hAconn : ∀ n, IsPreconnected (A n) := fun n => by
    rw [← IsEmbedding.subtypeVal.isInducing.isPreconnected_image]
    have : Subtype.val '' A n = {x : EuclideanPlane | a n < ‖x‖ ∧ ‖x‖ < 1} := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hz, by simpa [OpenUnitDisc] using z.2⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨⟨x, by simpa [OpenUnitDisc] using h₂⟩, h₁, rfl⟩
    rw [this]
    exact isPreconnected_annulus (ha0 n)
  have hK : frontier r = ⋂ n, K n := by
    have hsplit : ∀ n, r = f '' {z | ‖z.1‖ ≤ a n} ∪ f '' A n := fun n => by
      rw [← image_union, ← hfr, ← image_univ]
      congr 1
      ext z
      simp only [mem_univ, mem_union, mem_ofPred_eq, A, true_iff]
      exact le_or_gt _ _
    have hCc : ∀ n, IsClosed (f '' {z | ‖z.1‖ ≤ a n}) := fun n => by
      have hcomp : IsCompact {z : OpenUnitDisc | ‖z.1‖ ≤ a n} := by
        rw [IsEmbedding.subtypeVal.isCompact_iff]
        have : Subtype.val '' {z : OpenUnitDisc | ‖z.1‖ ≤ a n} = Metric.closedBall 0 (a n) := by
          ext x
          constructor
          · rintro ⟨z, hz, rfl⟩
            simpa using hz
          · intro hx
            have hx' : ‖x‖ ≤ a n := by simpa using hx
            exact ⟨⟨x, by simpa [OpenUnitDisc] using lt_of_le_of_lt hx' (ha1 n)⟩, hx', rfl⟩
        rw [this]
        exact isCompact_closedBall _ _
      exact (hcomp.image hf.continuous).isClosed
    apply subset_antisymm
    · intro y hy
      refine mem_iInter.mpr fun n => ?_
      have hcl : y ∈ closure r := hy.1
      have hyn : y ∉ r := fun h => hy.2 (by rwa [hopen.interior_eq])
      rw [hsplit n, closure_union, (hCc n).closure_eq] at hcl
      rcases hcl with h | h
      · exact (hyn ((hsplit n).symm ▸ Or.inl h)).elim
      · exact h
    · intro y hy
      have hcl : y ∈ closure r := by
        have h0 := mem_iInter.mp hy 0
        exact closure_mono (fun w hw => (hsplit 0).symm ▸ Or.inr hw) h0
      refine ⟨hcl, ?_⟩
      rw [hopen.interior_eq]
      intro hyr
      obtain ⟨z, rfl⟩ : y ∈ range f := hfr ▸ hyr
      have hz : ‖z.1‖ < 1 := by simpa [OpenUnitDisc] using z.2
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - ‖z.1‖))
      have hd : 0 < 1 - ‖z.1‖ := by linarith
      have hlt : ‖z.1‖ < a n := by
        have hn0 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have h₁ : 1 / ((n : ℝ) + 2) < 1 - ‖z.1‖ := by
          rw [div_lt_iff₀ hn0]
          rw [div_lt_iff₀ hd] at hn
          nlinarith [mul_comm (n : ℝ) (1 - ‖z.1‖)]
        simp only [a]
        linarith
      have hO : IsOpen (f '' {w | ‖w.1‖ < a n}) :=
        hf.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
      obtain ⟨_, ⟨w, hw, rfl⟩, ⟨w', hw', he⟩⟩ := mem_closure_iff.mp (mem_iInter.mp hy n) _ hO
        ⟨z, hlt, rfl⟩
      obtain rfl := hf.injective he
      exact lt_asymm (show ‖w'.1‖ < a n from hw) hw'
  rw [hK]
  refine isPreconnected_iInter_of_antitone (fun n => closure_mono ?_) (fun n => isClosed_closure)
    fun n => ((hAconn n).image f hf.continuous.continuousOn).closure
  exact image_mono fun z hz => lt_of_le_of_lt (hamono n) hz
variable [T2Space S]
theorem eq_empty_of_split (hS : IsClosedSurface S) [ConnectedSpace S] {D : Drawing S}
    (hD : ∀ r ∈ D.R, IsOpenDisc r) {C₁ C₂ : Set S} (h₁ : IsClosed C₁) (h₂ : IsClosed C₂)
    (hdis : Disjoint C₁ C₂) (hU : C₁ ∪ C₂ = D.U) (hne : C₁.Nonempty) : C₂ = ∅ := by
  classical
  have : CompactSpace S := hS.1
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  have hfin := finite_R hS D
  have hfr : ∀ r ∈ D.R, frontier r ⊆ D.U := by
    intro r hr x hx
    by_contra hxU
    obtain ⟨r', hr', hxr'⟩ := exists_region_of_notMem hxU
    obtain ⟨z, hz', hz⟩ := mem_closure_iff.mp hx.1 r' (region_isOpen hr') hxr'
    obtain rfl := region_eq_of_mem hr' hr hz' hz
    exact hx.2 (by rwa [(region_isOpen hr').interior_eq])
  have isClosed_of_frontier_subset' : ∀ {r : Set S}, r ∈ D.R → frontier r = ∅ → IsClosed r := by
    intro r _ h
    exact isClosed_of_closure_subset fun x hx => by
      by_contra hn
      have : x ∈ frontier r := ⟨hx, fun hi => hn (interior_subset hi)⟩
      rw [h] at this
      exact this
  have hfrne : ∀ r ∈ D.R, (frontier r).Nonempty := by
    intro r hr
    by_contra hemp
    have hemp' : frontier r = ∅ := not_nonempty_iff_eq_empty.mp hemp
    have hcl : IsClopen r := ⟨isClosed_of_frontier_subset' hr hemp', region_isOpen hr⟩
    rcases isClopen_iff.mp hcl with h | h
    · exact (region_nonempty hr).ne_empty h
    · obtain ⟨x, hx⟩ := hne
      exact region_subset hr (h ▸ mem_univ x) (hU ▸ Or.inl hx)
  let Reg : Set S → Set S := fun C => C ∪ ⋃ r ∈ {r ∈ D.R | frontier r ⊆ C}, r
  have hclosed : ∀ C, IsClosed C → IsClosed (Reg C) := by
    intro C hC
    have heq : Reg C = C ∪ ⋃ r ∈ {r ∈ D.R | frontier r ⊆ C}, closure r := by
      apply subset_antisymm
      · refine union_subset_union_right _ (iUnion₂_mono fun r _ => subset_closure)
      · refine union_subset subset_union_left (iUnion₂_subset fun r hr x hx => ?_)
        by_cases hxr : x ∈ r
        · exact Or.inr (mem_iUnion₂.mpr ⟨r, hr, hxr⟩)
        · exact Or.inl (hr.2 ⟨hx, by rwa [(region_isOpen hr.1).interior_eq]⟩)
    rw [heq]
    exact hC.union ((hfin.subset fun _ h => h.1).isClosed_biUnion fun _ _ => isClosed_closure)
  have hcover : Reg C₁ ∪ Reg C₂ = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ D.U
    · rw [← hU] at hx
      exact hx.elim (fun h => Or.inl (Or.inl h)) fun h => Or.inr (Or.inl h)
    · obtain ⟨r, hr, hxr⟩ := exists_region_of_notMem hx
      have hsub : frontier r ⊆ C₁ ∪ C₂ := hU ▸ hfr r hr
      rcases subset_or_subset_of_closed (isPreconnected_frontier (hD r hr)) h₁ h₂ hsub
        (fun _ _ h h' => disjoint_left.mp hdis h h') with h | h
      · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨r, ⟨hr, h⟩, hxr⟩))
      · exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨r, ⟨hr, h⟩, hxr⟩))
  have hdisj : Disjoint (Reg C₁) (Reg C₂) := by
    refine disjoint_left.mpr ?_
    have hoff : ∀ {C r x}, C ⊆ D.U → r ∈ D.R → x ∈ r → x ∉ C := fun hC hr hx hxC =>
      region_subset hr hx (hC hxC)
    have hC₁ : C₁ ⊆ D.U := hU ▸ subset_union_left
    have hC₂ : C₂ ⊆ D.U := hU ▸ subset_union_right
    rintro x (hx | hx) (hy | hy)
    · exact disjoint_left.mp hdis hx hy
    · obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.mp hy
      exact hoff hC₁ hr.1 hxr hx
    · obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.mp hx
      exact hoff hC₂ hr.1 hxr hy
    · obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.mp hx
      obtain ⟨r', hr', hxr'⟩ := mem_iUnion₂.mp hy
      obtain rfl := region_eq_of_mem hr.1 hr'.1 hxr hxr'
      obtain ⟨z, hz⟩ := hfrne r hr.1
      exact disjoint_left.mp hdis (hr.2 hz) (hr'.2 hz)
  have hclopen : IsClopen (Reg C₁) := by
    refine ⟨hclosed C₁ h₁, ?_⟩
    have : Reg C₁ = (Reg C₂)ᶜ := by
      ext x
      constructor
      · exact fun h h' => disjoint_left.mp hdisj h h'
      · intro h
        exact (mem_union _ _ _).mp (hcover ▸ mem_univ x) |>.resolve_right h
    rw [this]
    exact (hclosed C₂ h₂).isOpen_compl
  rcases isClopen_iff.mp hclopen with h | h
  · obtain ⟨x, hx⟩ := hne
    have : x ∈ Reg C₁ := Or.inl hx
    rw [h] at this
    exact this.elim
  · refine eq_empty_of_forall_notMem fun x hx => ?_
    exact disjoint_left.mp hdisj (h ▸ mem_univ x) (Or.inl hx)
omit [T2Space S] in
theorem isCompact_of_isOArc {F : Set S} (hF : IsOArc F) : IsCompact F := by
  obtain ⟨f⟩ := hF
  have : F = range fun x : Circle => (f x).1 := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := f.surjective ⟨y, hy⟩
      exact ⟨x, by simp [hx]⟩
    · rintro ⟨x, rfl⟩
      exact (f x).2
  rw [this]
  exact isCompact_range (by fun_prop)
omit [T2Space S] in
theorem boundary_R (hS : IsClosedSurface S) {Γ : Painting S} (hP : ∀ r ∈ Γ.R, IsOpenDisc r)
    {D : Drawing S} {V₀ : Set S} (hsub : Γ.V ⊆ V₀) (hV₀ : V₀ ⊆ Γ.U)
    (hbd : ∀ e ∈ Γ.E, V₀ ∩ closure e ⊆ discBd (closure e))
    (hDU : D.U = V₀ ∪ ⋃ e ∈ Γ.E, discBd (closure e)) :
    D.R = Γ.R ∪ (fun e => closure e \ discBd (closure e)) '' Γ.E := by
  have hU : IsClosed Γ.U := Cell.isClosed_U Γ fun r hr => (hP r hr).1
  have hclU : ∀ e ∈ Γ.E, closure e ⊆ Γ.U := fun e he =>
    closure_minimal (he.2.1.trans sdiff_subset) hU
  have hintne : ∀ e ∈ Γ.E, (closure e \ discBd (closure e)).Nonempty := fun e he => by
    obtain ⟨-, ⟨φ⟩⟩ := isOpenDisc_interior hS (Cell.isClosedDisc_closure he)
    exact ⟨(φ ⟨0, by simp [OpenUnitDisc]⟩).1, (φ _).2⟩
  have hintV : ∀ e ∈ Γ.E, Disjoint (closure e \ discBd (closure e)) V₀ := fun e he => by
    refine disjoint_left.mpr fun x hx hxV => hx.2 (hbd e he ⟨hxV, hx.1⟩)
  have hintint : ∀ e ∈ Γ.E, ∀ f ∈ Γ.E, e ≠ f →
      Disjoint (closure e \ discBd (closure e)) (closure f) := fun e he f hf hef => by
    refine disjoint_left.mpr fun x hx hxf => ?_
    exact disjoint_left.mp (hintV e he) hx (hsub (Cell.closure_inter_subset_V hS hU he hf hef
      ⟨hx.1, hxf⟩))
  refine componentsIn_of_partition ?_ ?_ ?_
  · rintro a (ha | ⟨e, he, rfl⟩)
    · obtain ⟨x, hx, rfl⟩ := id ha
      exact ⟨(hP _ ha).1, isPreconnected_connectedComponentIn, ⟨x, mem_connectedComponentIn hx⟩⟩
    · have hd := Cell.isClosedDisc_closure he
      refine ⟨(isOpenDisc_interior hS hd).1, ?_, hintne e he⟩
      have := IsClosedDisc.isPreconnected_diff_frontier hS hd
      rwa [IsClosedDisc.frontier_eq_discBd hS hd] at this
  · have hreg : ∀ a ∈ Γ.R, ∀ e ∈ Γ.E, ¬ (a ∩ (closure e \ discBd (closure e))).Nonempty := by
      rintro a ⟨y, -, rfl⟩ e he ⟨x, hxa, hxe⟩
      exact (connectedComponentIn_subset _ _ hxa).2 (hclU e he hxe.1)
    rintro a (ha | ⟨e, he, rfl⟩) b (hb | ⟨f, hf, rfl⟩) hne
    · obtain ⟨x, hxa, hxb⟩ := hne
      obtain ⟨y, -, rfl⟩ := id ha
      obtain ⟨z, -, rfl⟩ := id hb
      rw [connectedComponentIn_eq hxa, connectedComponentIn_eq hxb]
    · exact (hreg a ha f hf hne).elim
    · exact (hreg b hb e he (by rwa [inter_comm] at hne)).elim
    · by_cases hef : e = f
      · rw [hef]
      · obtain ⟨x, hxa, hxb⟩ := hne
        exact (disjoint_left.mp (hintint e he f hf hef) hxa hxb.1).elim
  · ext x
    rw [hDU]
    constructor
    · rintro ⟨a, ha | ⟨e, he, rfl⟩, hx⟩
      · refine ⟨trivial, ?_⟩
        obtain ⟨y, -, rfl⟩ := id ha
        have hxU := (connectedComponentIn_subset _ _ hx).2
        rintro (h | h)
        · exact hxU (hV₀ h)
        · obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp h
          exact hxU (hclU f hf (discBd_subset _ hxf))
      · refine ⟨trivial, ?_⟩
        rintro (h | h)
        · exact disjoint_left.mp (hintV e he) hx h
        · obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp h
          by_cases hef : e = f
          · subst hef
            exact hx.2 hxf
          · exact disjoint_left.mp (hintint e he f hf hef) hx (discBd_subset _ hxf)
    · rintro ⟨-, hx⟩
      by_cases hxU : x ∈ Γ.U
      · rcases Cell.mem_V_or_cell Γ hxU with h | ⟨e, he, hxe⟩
        · exact (hx (Or.inl (hsub h))).elim
        · refine ⟨_, Or.inr ⟨e, he, rfl⟩, subset_closure hxe, fun h => hx (Or.inr ?_)⟩
          exact mem_iUnion₂.mpr ⟨e, he, h⟩
      · have hx' : x ∈ univ \ Γ.U := ⟨trivial, hxU⟩
        exact ⟨_, Or.inl ⟨x, hx', rfl⟩, mem_connectedComponentIn hx'⟩
theorem free_cell (hS : IsClosedSurface S) [ConnectedSpace S] {Γ : Painting S}
    (hP : ∀ r ∈ Γ.R, IsOpenDisc r) {e : Set S} (he : e ∈ Γ.E) (hfree : closure e ∩ Γ.V = ∅) :
    Γ.V = ∅ ∧ Γ.E = {e} := by
  classical
  have hU : IsClosed Γ.U := Cell.isClosed_U Γ fun r hr => (hP r hr).1
  have hclU : ∀ e ∈ Γ.E, closure e ⊆ Γ.U := fun e he =>
    closure_minimal (he.2.1.trans sdiff_subset) hU
  have hbdne : ∀ f ∈ Γ.E, (discBd (closure f)).Nonempty := fun f hf => by
    obtain ⟨g⟩ := (Cell.isClosedDisc_closure hf).isOArc_discBd
    exact ⟨_, (g 1).2⟩
  choose! w hw using hbdne
  let V₀ : Set S := Γ.V ∪ w '' {f ∈ Γ.E | closure f ∩ Γ.V = ∅}
  have hfe : Γ.E.Finite := Γ.finite_edges
  have hfin : V₀.Finite := Γ.finite_V.union ((hfe.subset fun _ h => h.1).image w)
  have hV₀U : V₀ ⊆ Γ.U := by
    refine union_subset Γ.V_subset_U ?_
    rintro _ ⟨f, hf, rfl⟩
    exact hclU f hf.1 (discBd_subset _ (hw f hf.1))
  have hbd : ∀ f ∈ Γ.E, V₀ ∩ closure f ⊆ discBd (closure f) := by
    rintro f hf x ⟨h | ⟨g, hg, rfl⟩, hxf⟩
    · exact Cell.closure_inter_V_subset hS hf ⟨hxf, h⟩
    · by_cases hfg : f = g
      · subst hfg
        exact hw f hf
      · have := Cell.closure_inter_subset_V hS hU hf hg.1 hfg
          ⟨hxf, discBd_subset _ (hw g hg.1)⟩
        have h' : w g ∈ closure g ∩ Γ.V := ⟨discBd_subset _ (hw g hg.1), this⟩
        rw [hg.2] at h'
        exact h'.elim
  have hne : ∀ f ∈ Γ.E, (V₀ ∩ discBd (closure f)).Nonempty := by
    intro f hf
    by_cases hc : closure f ∩ Γ.V = ∅
    · exact ⟨w f, Or.inr ⟨f, ⟨hf, hc⟩, rfl⟩, hw f hf⟩
    · obtain ⟨x, hx, hxV⟩ := nonempty_iff_ne_empty.mpr hc
      exact ⟨x, Or.inl hxV, Cell.closure_inter_V_subset hS hf ⟨hx, hxV⟩⟩
  obtain ⟨D, hDU, hDV⟩ := exists_boundary_drawing hS hU hfin subset_union_left hne
  have hR := boundary_R hS hP subset_union_left hV₀U hbd hDU
  have hDisc : ∀ r ∈ D.R, IsOpenDisc r := by
    rw [hR]
    rintro r (hr | ⟨f, hf, rfl⟩)
    · exact hP r hr
    · exact isOpenDisc_interior hS (Cell.isClosedDisc_closure hf)
  let C₁ : Set S := discBd (closure e)
  let C₂ : Set S := (V₀ \ {w e}) ∪ ⋃ f ∈ Γ.E \ {e}, discBd (closure f)
  have hcl₁ : IsClosed C₁ := (isCompact_of_isOArc (Cell.isClosedDisc_closure he).isOArc_discBd).isClosed
  have hcl₂ : IsClosed C₂ := by
    refine (hfin.subset sdiff_subset).isClosed.union ((hfe.subset sdiff_subset).isClosed_biUnion
      fun f hf => ?_)
    exact (isCompact_of_isOArc (Cell.isClosedDisc_closure hf.1).isOArc_discBd).isClosed
  have hcapV : V₀ ∩ closure e ⊆ {w e} := by
    rintro x ⟨h | ⟨g, hg, rfl⟩, hxe⟩
    · have : x ∈ closure e ∩ Γ.V := ⟨hxe, h⟩
      rw [hfree] at this
      exact this.elim
    · by_cases hfg : e = g
      · rw [hfg]
        rfl
      · have := Cell.closure_inter_subset_V hS hU he hg.1 hfg ⟨hxe, discBd_subset _ (hw g hg.1)⟩
        have h' : w g ∈ closure e ∩ Γ.V := ⟨hxe, this⟩
        rw [hfree] at h'
        exact h'.elim
  have hsep : ∀ f ∈ Γ.E, f ≠ e → Disjoint (closure e) (closure f) := by
    intro f hf hfe'
    refine disjoint_left.mpr fun x hx hxf => ?_
    have := Cell.closure_inter_subset_V hS hU he hf hfe'.symm ⟨hx, hxf⟩
    have h' : x ∈ closure e ∩ Γ.V := ⟨hx, this⟩
    rw [hfree] at h'
    exact h'
  have hdis : Disjoint C₁ C₂ := by
    refine disjoint_left.mpr ?_
    rintro x hx (⟨hxV, hn⟩ | hxU)
    · exact hn (hcapV ⟨hxV, discBd_subset _ hx⟩)
    · obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp hxU
      exact disjoint_left.mp (hsep f hf.1 hf.2) (discBd_subset _ hx) (discBd_subset _ hxf)
  have hcover : C₁ ∪ C₂ = D.U := by
    rw [hDU]
    apply subset_antisymm
    · rintro x (hx | ⟨hx, -⟩ | hx)
      · exact Or.inr (mem_iUnion₂.mpr ⟨e, he, hx⟩)
      · exact Or.inl hx
      · obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp hx
        exact Or.inr (mem_iUnion₂.mpr ⟨f, hf.1, hxf⟩)
    · rintro x (hx | hx)
      · by_cases hxw : x = w e
        · exact Or.inl (hxw ▸ hw e he)
        · exact Or.inr (Or.inl ⟨hx, hxw⟩)
      · obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp hx
        by_cases hfe' : f = e
        · subst hfe'
          exact Or.inl hxf
        · exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨f, ⟨hf, hfe'⟩, hxf⟩))
  have hemp : C₂ = ∅ := eq_empty_of_split hS hDisc hcl₁ hcl₂ hdis hcover ⟨w e, hw e he⟩
  constructor
  · refine eq_empty_of_forall_notMem fun x hx => ?_
    have hxw : x ≠ w e := by
      intro h
      have h' : x ∈ closure e ∩ Γ.V := ⟨h ▸ discBd_subset _ (hw e he), hx⟩
      rw [hfree] at h'
      exact h'
    have : x ∈ C₂ := Or.inl ⟨Or.inl hx, hxw⟩
    rw [hemp] at this
    exact this
  · refine eq_singleton_iff_unique_mem.mpr ⟨he, fun f hf => ?_⟩
    by_contra hfe'
    have : w f ∈ C₂ := Or.inr (mem_iUnion₂.mpr ⟨f, ⟨hf, hfe'⟩, hw f hf⟩)
    rw [hemp] at this
    exact this
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval

variable {S : Type} [TopologicalSpace S]
def cellInt (e : Set S) : Set S := closure e \ discBd (closure e)
structure CellStars (Γ : Painting S) (c : Set S → S) (K : Set S → S → Set S) : Prop where
  hub : ∀ e ∈ Γ.E, c e ∈ cellInt e
  line : ∀ e ∈ Γ.E, ∀ b ∈ discBd (closure e), IsLineWithEnds (K e b) (c e) b
  sub : ∀ e ∈ Γ.E, ∀ b ∈ discBd (closure e), K e b \ {b} ⊆ cellInt e
  inter : ∀ e ∈ Γ.E, ∀ b ∈ discBd (closure e), ∀ b' ∈ discBd (closure e), b ≠ b' →
    K e b ∩ K e b' = {c e}
variable [T2Space S]
theorem exists_disc_star {D : Set S} (hD : IsClosedDisc D) :
    ∃ (c : S) (K : S → Set S), c ∈ D \ discBd D ∧
      (∀ b ∈ discBd D, IsLineWithEnds (K b) c b) ∧ (∀ b ∈ discBd D, K b \ {b} ⊆ D \ discBd D) ∧
      ∀ b ∈ discBd D, ∀ b' ∈ discBd D, b ≠ b' → K b ∩ K b' = {c} := by
  classical
  obtain ⟨φ⟩ := id hD
  have hbd := disc_boundary D φ
  let g : ClosedUnitDisc → I → S := fun z t => (φ (scaleDisc t z)).1
  have hgc : ∀ z, Continuous (g z) := fun z =>
    continuous_subtype_val.comp (φ.continuous.comp (continuous_scaleDisc z))
  have hbdiff : ∀ z : ClosedUnitDisc, ‖z.1‖ < 1 → (φ z).1 ∉ discBd D := by
    intro z hz h
    rw [hbd] at h
    obtain ⟨w, hw, he⟩ := h
    obtain rfl : w = z := φ.injective (Subtype.ext he)
    have hw' : ‖w.1‖ = 1 := by simpa [UnitCircle] using hw
    linarith
  have hsplit : ∀ b ∈ discBd D, ∃ z : ClosedUnitDisc, ‖z.1‖ = 1 ∧ (φ z).1 = b := by
    intro b hb
    rw [hbd] at hb
    obtain ⟨z, hz, rfl⟩ := hb
    exact ⟨z, by simpa [UnitCircle] using hz, rfl⟩
  have : Nonempty ClosedUnitDisc := ⟨discCentre⟩
  choose! z hz1 hzb using hsplit
  let c : S := (φ discCentre).1
  have hg1 : ∀ w, g w 1 = (φ w).1 := fun w => by simp only [g, scaleDisc_one]
  have hg0 : ∀ w, g w 0 = c := fun w => by simp only [g, c, scaleDisc_zero_eq]
  have hnorm : ∀ b ∈ discBd D, ∀ t : I, ‖(scaleDisc t (z b)).1‖ = t := fun b hb t => by
    rw [norm_scaleDisc, hz1 b hb, mul_one]
  have hinj : ∀ b ∈ discBd D, Function.Injective (g (z b)) := by
    intro b hb s t h
    have h' := φ.injective (Subtype.ext h)
    have := congrArg (fun w : ClosedUnitDisc => ‖w.1‖) h'
    simp only [hnorm b hb] at this
    exact Subtype.ext this
  refine ⟨c, fun b => range (g (z b)), ⟨(φ _).2, hbdiff _ (by simp [discCentre])⟩, ?_, ?_, ?_⟩
  · intro b hb
    have := isLine_range (hgc (z b)) (hinj b hb)
    rwa [hg0, hg1, hzb b hb] at this
  · rintro b hb _ ⟨⟨t, rfl⟩, hn⟩
    refine ⟨(φ _).2, hbdiff _ ?_⟩
    rw [hnorm b hb]
    refine lt_of_le_of_ne t.2.2 fun h => hn ?_
    have ht : t = 1 := Subtype.ext h
    rw [ht, hg1, hzb b hb]
    rfl
  · intro b hb b' hb' hne
    apply subset_antisymm
    · rintro _ ⟨⟨t, rfl⟩, ⟨t', ht'⟩⟩
      have h' := φ.injective (Subtype.ext ht')
      have hn := congrArg (fun w : ClosedUnitDisc => ‖w.1‖) h'
      simp only [hnorm b hb, hnorm b' hb'] at hn
      have htt : t' = t := Subtype.ext hn
      subst htt
      by_cases h0 : t' = 0
      · rw [h0, hg0]
        rfl
      · exfalso
        have hpos : (t' : ℝ) ≠ 0 := fun h => h0 (Subtype.ext h)
        have hv := congrArg (fun w : ClosedUnitDisc => w.1) h'
        have hzz : (z b').1 = (z b).1 := smul_right_injective _ hpos hv
        exact hne (by rw [← hzb b hb, ← hzb b' hb', Subtype.ext hzz])
    · rintro _ rfl
      exact ⟨⟨0, hg0 _⟩, ⟨0, hg0 _⟩⟩
theorem exists_cellStars [Nonempty S] {Γ : Painting S} :
    ∃ (c : Set S → S) (K : Set S → S → Set S), CellStars Γ c K := by
  classical
  have h : ∀ e ∈ Γ.E, ∃ (c : S) (K : S → Set S), c ∈ cellInt e ∧
      (∀ b ∈ discBd (closure e), IsLineWithEnds (K b) c b) ∧
      (∀ b ∈ discBd (closure e), K b \ {b} ⊆ cellInt e) ∧
      ∀ b ∈ discBd (closure e), ∀ b' ∈ discBd (closure e), b ≠ b' → K b ∩ K b' = {c} :=
    fun e he => exists_disc_star (Cell.isClosedDisc_closure he)
  choose! c K h₁ h₂ h₃ h₄ using h
  exact ⟨c, K, h₁, h₂, h₃, h₄⟩
def cellPairs (Γ : Painting S) : Set (Set S × S) := {t | t.1 ∈ Γ.E ∧ t.2 ∈ Γ.V ∧ t.2 ∈ closure t.1}
omit [T2Space S] in
theorem finite_cellPairs (Γ : Painting S) : (cellPairs Γ).Finite := by
  have hfe : Γ.E.Finite := Γ.finite_edges
  exact (hfe.prod Γ.finite_V).subset fun t ht => ⟨ht.1, ht.2.1⟩
variable {Γ : Painting S} {Γ' : Drawing S} {c : Set S → S} {K : Set S → S → Set S}
structure IsStarDrawing (Γ : Painting S) (Γ' : Drawing S) (c : Set S → S) (K : Set S → S → Set S)
    (G : Drawing S) : Prop where
  U : G.U = Γ'.U ∪ ⋃ t ∈ cellPairs Γ, K t.1 t.2
  V : G.V = Γ'.V ∪ (fun t : Set S × S => c t.1) '' cellPairs Γ
  E : G.E = Γ'.E ∪ (fun t : Set S × S => K t.1 t.2 \ {c t.1, t.2}) '' cellPairs Γ
section
variable (hrad : PreRad (PaintingOrDrawing.painting Γ) Γ') (hst : CellStars Γ c K)
  (hS : IsClosedSurface S)
omit [T2Space S] in
theorem cell_isClosed_U (hrad : PreRad (PaintingOrDrawing.painting Γ) Γ') :
    IsClosed Γ.U :=
  Cell.isClosed_U Γ fun r hr => (hrad.1.2 r hr).1
omit [T2Space S] in
theorem closure_subset_cell_U (hrad : PreRad (PaintingOrDrawing.painting Γ) Γ') {e : Set S}
    (he : e ∈ Γ.E) : closure e ⊆ Γ.U :=
  closure_minimal (he.2.1.trans sdiff_subset) (cell_isClosed_U hrad)
omit [T2Space S] in
theorem cellInt_subset_U (hrad : PreRad (PaintingOrDrawing.painting Γ) Γ') {e : Set S}
    (he : e ∈ Γ.E) : cellInt e ⊆ Γ.U :=
  sdiff_subset.trans (closure_subset_cell_U hrad he)
omit [T2Space S] in
theorem cellInt_disjoint_V (hS : IsClosedSurface S) {e : Set S} (he : e ∈ Γ.E) :
    Disjoint (cellInt e) Γ.V :=
  disjoint_left.mpr fun _ hx hxV => hx.2 (Cell.closure_inter_V_subset hS he ⟨hx.1, hxV⟩)
omit [T2Space S] in
theorem cellInt_disjoint (hrad : PreRad (PaintingOrDrawing.painting Γ) Γ')
    (hS : IsClosedSurface S) {e f : Set S} (he : e ∈ Γ.E) (hf : f ∈ Γ.E) (hef : e ≠ f) :
    Disjoint (cellInt e) (closure f) :=
  disjoint_left.mpr fun _ hx hxf => disjoint_left.mp (cellInt_disjoint_V hS he) hx
    (Cell.closure_inter_subset_V hS (cell_isClosed_U hrad) he hf hef ⟨hx.1, hxf⟩)
include hst in
omit [T2Space S] in
theorem star_subset_closure {e : Set S} (he : e ∈ Γ.E) {b : S} (hb : b ∈ discBd (closure e)) :
    K e b ⊆ closure e := fun x hx => by
  by_cases hxb : x = b
  · exact hxb ▸ discBd_subset _ hb
  · exact (hst.sub e he b hb ⟨hx, hxb⟩).1
include hst hS
omit [T2Space S] in
theorem hub_notMem_V {e : Set S} (he : e ∈ Γ.E) : c e ∉ Γ.V :=
  disjoint_left.mp (cellInt_disjoint_V hS he) (hst.hub e he)
include hrad
omit [T2Space S] in
theorem star_inter_U {t : Set S × S} (ht : t ∈ cellPairs Γ) {x : S} (hx : x ∈ K t.1 t.2)
    (hx' : x ∈ Γ'.U) : x = t.2 := by
  have hb := Cell.closure_inter_V_subset hS ht.1 ⟨ht.2.2, ht.2.1⟩
  have hxU : x ∈ Γ.U := closure_subset_cell_U hrad ht.1 (star_subset_closure hst ht.1 hb hx)
  have hxV : x ∈ Γ.V := (show Γ.U ∩ Γ'.U = Γ.V from hrad.2.1) ▸ ⟨hxU, hx'⟩
  by_contra hne
  exact disjoint_left.mp (cellInt_disjoint_V hS ht.1) (hst.sub _ ht.1 _ hb ⟨hx, hne⟩) hxV
theorem exists_star_drawing : ∃ G : Drawing S, IsStarDrawing Γ Γ' c K G := by
  classical
  have key : ∀ F : Finset (Set S × S), (∀ t ∈ F, t ∈ cellPairs Γ) → ∃ G : Drawing S,
      G.U = Γ'.U ∪ (⋃ t ∈ F, K t.1 t.2) ∧
      G.V = Γ'.V ∪ (fun t : Set S × S => c t.1) '' F ∧
      G.E = Γ'.E ∪ (fun t : Set S × S => K t.1 t.2 \ {c t.1, t.2}) '' F := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨Γ', by simp, by simp, by simp⟩
    | insert t F htF ih =>
      intro hF
      obtain ⟨G, hU, hV, hE⟩ := ih fun u hu => hF u (Finset.mem_insert_of_mem hu)
      have ht := hF t (Finset.mem_insert_self _ _)
      obtain ⟨e, b⟩ := t
      have he : e ∈ Γ.E := ht.1
      have hbV : b ∈ Γ.V := ht.2.1
      have hb : b ∈ discBd (closure e) := Cell.closure_inter_V_subset hS he ⟨ht.2.2, hbV⟩
      have hL := hst.line e he b hb
      have hcb : c e ≠ b := fun h => hub_notMem_V hst hS he (h ▸ hbV)
      have hbG : b ∈ G.V := hV ▸ Or.inl (hrad.2.2.1 hbV)
      have hmeet : G.U ∩ (lineDrawing hL hcb).U ⊆ G.V ∩ (lineDrawing hL hcb).V := by
        rintro x ⟨hxG, hxL⟩
        have hxL' : x ∈ K e b := hxL
        by_cases hxb : x = b
        · subst hxb
          exact ⟨hbG, Or.inr rfl⟩
        have hxint := hst.sub e he b hb ⟨hxL', hxb⟩
        rw [hU] at hxG
        rcases hxG with hx' | hx'
        · exact (hxb (star_inter_U hrad hst hS ht hxL' hx')).elim
        · obtain ⟨⟨e', b'⟩, ht', hx''⟩ := mem_iUnion₂.mp hx'
          have ht'P := hF _ (Finset.mem_insert_of_mem ht')
          have he' : e' ∈ Γ.E := ht'P.1
          have hb' : b' ∈ discBd (closure e') :=
            Cell.closure_inter_V_subset hS he' ⟨ht'P.2.2, ht'P.2.1⟩
          have hxK : x ∈ K e' b' := hx''
          by_cases hee : e = e'
          · subst hee
            have hbb : b ≠ b' := fun h => htF (by rw [h]; exact ht')
            have : x ∈ K e b ∩ K e b' := ⟨hxL', hxK⟩
            rw [hst.inter e he b hb b' hb' hbb] at this
            have hxc : x = c e := this
            refine ⟨?_, Or.inl hxc⟩
            rw [hV, hxc]
            exact Or.inr ⟨(e, b'), ht', rfl⟩
          · exact (disjoint_left.mp (cellInt_disjoint hrad hS he he' hee) hxint
              (star_subset_closure hst he' hb' hxK)).elim
      refine ⟨G.glue (lineDrawing hL hcb) hmeet, ?_, ?_, ?_⟩
      · change G.U ∪ K e b = _
        rw [hU, Finset.set_biUnion_insert, union_assoc, union_comm (⋃ t ∈ F, K t.1 t.2) (K e b)]
      · change G.V ∪ {c e, b} = _
        rw [hV, Finset.coe_insert, image_insert_eq]
        ext x
        simp only [mem_union, mem_insert_iff, mem_singleton_iff]
        constructor
        · rintro ((h | h) | (h | h))
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl (h ▸ hrad.2.2.1 hbV)
        · rintro (h | h | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl (Or.inr h)
      · rw [Drawing.glue_E, lineDrawing_E, hE, Finset.coe_insert, image_insert_eq, union_assoc]
        congr 1
        rw [union_comm, ← insert_eq]
  have hfin := finite_cellPairs Γ
  obtain ⟨G, hU, hV, hE⟩ := key hfin.toFinset fun t ht => hfin.mem_toFinset.mp ht
  refine ⟨G, ⟨?_, ?_, ?_⟩⟩
  · rw [hU]
    simp only [hfin.mem_toFinset]
  · rw [hV, hfin.coe_toFinset]
  · rw [hE, hfin.coe_toFinset]
end
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval

variable {S : Type} [TopologicalSpace S] [T2Space S]
  {Γ : Painting S} {Γ' G D : Drawing S} {c : Set S → S} {K : Set S → S → Set S}
  (hrad : PreRad (PaintingOrDrawing.painting Γ) Γ') (hst : CellStars Γ c K)
  (hS : IsClosedSurface S) (hG : IsStarDrawing Γ Γ' c K G)
  (hDU : D.U = Γ.V ∪ ⋃ e ∈ Γ.E, discBd (closure e))
  (hDV : D.V = Γ.V) (hv : ∀ e ∈ Γ.E, (closure e ∩ Γ.V).Nonempty)
theorem boundary_twoCell (hS : IsClosedSurface S) (hP : ∀ r ∈ Γ.R, IsOpenDisc r) [ConnectedSpace S]
    (hDR : D.R = Γ.R ∪ cellInt '' Γ.E) : (PaintingOrDrawing.drawing D).IsTwoCell := by
  refine ⟨inferInstance, ?_⟩
  intro r hr
  have hr' : r ∈ D.R := hr
  rw [hDR] at hr'
  rcases hr' with h | ⟨e, he, rfl⟩
  · exact hP r h
  · exact isOpenDisc_interior hS (Cell.isClosedDisc_closure he)
include hrad hst hS hG
omit hG [T2Space S] in
theorem hub_notMem_U' {e : Set S} (he : e ∈ Γ.E) : c e ∉ Γ'.U := fun h =>
  hub_notMem_V hst hS he ((show Γ.U ∩ Γ'.U = Γ.V from hrad.2.1) ▸
    ⟨cellInt_subset_U hrad he (hst.hub e he), h⟩)
omit hS hrad hst [T2Space S] in
theorem G_V_cases {x : S} (hx : x ∈ G.V) : x ∈ Γ'.V ∨ ∃ e ∈ Γ.E, x = c e := by
  rw [hG.V] at hx
  rcases hx with h | ⟨t, ht, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨t.1, ht.1, rfl⟩
omit hrad hG in
theorem star_closure {t : Set S × S} (ht : t ∈ cellPairs Γ) :
    closure (K t.1 t.2 \ {c t.1, t.2}) = K t.1 t.2 :=
  closure_sdiff_pair (hst.line _ ht.1 _ (Cell.closure_inter_V_subset hS ht.1 ⟨ht.2.2, ht.2.1⟩))
omit [T2Space S] in
theorem star_inter_V {t : Set S × S} (ht : t ∈ cellPairs Γ) :
    K t.1 t.2 ∩ G.V = {t.2, c t.1} := by
  have hb : t.2 ∈ discBd (closure t.1) := Cell.closure_inter_V_subset hS ht.1 ⟨ht.2.2, ht.2.1⟩
  obtain ⟨f, h0, h1⟩ := hst.line t.1 ht.1 t.2 hb
  apply subset_antisymm
  · rintro x ⟨hx, hxG⟩
    by_cases hxb : x = t.2
    · exact Or.inl hxb
    refine Or.inr ?_
    have hxint := hst.sub _ ht.1 _ hb ⟨hx, hxb⟩
    rcases G_V_cases hG hxG with h | ⟨e, he, rfl⟩
    · exact (hxb (star_inter_U hrad hst hS ht hx (Γ'.V_subset_U h))).elim
    · by_cases hee : e = t.1
      · rw [hee]
        rfl
      · exact (disjoint_left.mp (cellInt_disjoint hrad hS he ht.1 hee) (hst.hub e he) hxint.1).elim
  · rintro x (rfl | rfl)
    · refine ⟨by have := (f 1).2; rwa [h1] at this, ?_⟩
      rw [hG.V]
      exact Or.inl (hrad.2.2.1 ht.2.1)
    · refine ⟨by have := (f 0).2; rwa [h0] at this, ?_⟩
      rw [hG.V]
      exact Or.inr ⟨t, ht, rfl⟩
omit [T2Space S] in
theorem closure_inter_G_V {e : Set S} (he : e ∈ Γ'.E) : closure e ∩ G.V = closure e ∩ Γ'.V := by
  apply subset_antisymm
  · rintro x ⟨hx, hxG⟩
    rcases G_V_cases hG hxG with h | ⟨f, hf, rfl⟩
    · exact ⟨hx, h⟩
    · exact (hub_notMem_U' hrad hst hS hf (Γ'.closure_subset_U he hx)).elim
  · rintro x ⟨hx, hxG⟩
    refine ⟨hx, ?_⟩
    rw [hG.V]
    exact Or.inl hxG
include hDU in
omit hst hG hS [T2Space S] in
theorem D_U_subset : D.U ⊆ Γ.U := by
  rw [hDU]
  refine union_subset Γ.V_subset_U (iUnion₂_subset fun e he => ?_)
  exact (discBd_subset _).trans (closure_subset_cell_U hrad he)
include hDU in
omit hst hG [T2Space S] in
theorem cellInt_disjoint_D {e : Set S} (he : e ∈ Γ.E) : Disjoint (cellInt e) D.U := by
  rw [hDU]
  refine disjoint_left.mpr fun x hx h => ?_
  rcases h with h | h
  · exact disjoint_left.mp (cellInt_disjoint_V hS he) hx h
  · obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp h
    by_cases hef : e = f
    · subst hef
      exact hx.2 hxf
    · exact disjoint_left.mp (cellInt_disjoint hrad hS he hf hef) hx (discBd_subset _ hxf)
include hDU hDV in
omit [T2Space S] in
theorem star_cond_one : D.U ∩ G.U = D.V := by
  have hUU' : Γ.U ∩ Γ'.U = Γ.V := hrad.2.1
  rw [hDV]
  apply subset_antisymm
  · rintro x ⟨hx, hxG⟩
    rw [hG.U] at hxG
    rcases hxG with h | h
    · exact hUU' ▸ ⟨D_U_subset hrad hDU hx, h⟩
    · obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp h
      by_cases hxb : x = t.2
      · exact hxb ▸ ht.2.1
      · have hb := Cell.closure_inter_V_subset hS ht.1 ⟨ht.2.2, ht.2.1⟩
        exact (disjoint_left.mp (cellInt_disjoint_D hrad hS hDU ht.1)
          (hst.sub _ ht.1 _ hb ⟨hxt, hxb⟩) hx).elim
  · intro x hx
    refine ⟨?_, ?_⟩
    · rw [hDU]
      exact Or.inl hx
    · rw [hG.U]
      exact Or.inl (Γ'.V_subset_U (hrad.2.2.1 hx))
include hv in
omit hrad hst hS [T2Space S] in
theorem hub_mem_G {e : Set S} (he : e ∈ Γ.E) : c e ∈ G.V := by
  obtain ⟨b, hb, hbV⟩ := hv e he
  rw [hG.V]
  exact Or.inr ⟨(e, b), ⟨he, hbV, hb⟩, rfl⟩
include hv in
omit [T2Space S] in
theorem star_cond_two {r : Set S} (hr : r ∈ Γ.R ∪ cellInt '' Γ.E) : ∃! w, w ∈ r ∧ w ∈ G.V := by
  have hUU' : Γ.U ∩ Γ'.U = Γ.V := hrad.2.1
  have hoff : ∀ {a x}, a ∈ Γ.R → x ∈ a → x ∉ Γ.U := by
    rintro a x ⟨y, -, rfl⟩ hx
    exact (connectedComponentIn_subset _ _ hx).2
  rcases hr with hr | ⟨e, he, rfl⟩
  · obtain ⟨w, ⟨hwr, hwV⟩, huniq⟩ := hrad.2.2.2.1 r hr
    refine ⟨w, ⟨hwr, ?_⟩, ?_⟩
    · rw [hG.V]
      exact Or.inl hwV
    · rintro y ⟨hyr, hyG⟩
      rcases G_V_cases hG hyG with h | ⟨f, hf, rfl⟩
      · exact huniq y ⟨hyr, h⟩
      · exact (hoff hr hyr (cellInt_subset_U hrad hf (hst.hub f hf))).elim
  · refine ⟨c e, ⟨hst.hub e he, hub_mem_G hG hv he⟩, ?_⟩
    rintro y ⟨hyr, hyG⟩
    rcases G_V_cases hG hyG with h | ⟨f, hf, rfl⟩
    · by_cases hyV : y ∈ Γ.V
      · exact (disjoint_left.mp (cellInt_disjoint_V hS he) hyr hyV).elim
      · obtain ⟨a, ha, hya⟩ := hrad.2.2.2.2.1 y ⟨h, hyV⟩
        exact (hoff ha hya (cellInt_subset_U hrad he hyr)).elim
    · by_cases hfe : f = e
      · rw [hfe]
      · exact (disjoint_left.mp (cellInt_disjoint hrad hS hf he hfe) (hst.hub f hf) hyr.1).elim
include hDV in
omit hS [T2Space S] in
theorem star_cond_three {w : S} (hw : w ∈ G.V \ D.V) : ∃ r ∈ Γ.R ∪ cellInt '' Γ.E, w ∈ r := by
  rw [hDV] at hw
  rcases G_V_cases hG hw.1 with h | ⟨e, he, rfl⟩
  · obtain ⟨a, ha, hwa⟩ := hrad.2.2.2.2.1 w ⟨h, hw.2⟩
    exact ⟨a, Or.inl ha, hwa⟩
  · exact ⟨cellInt e, Or.inr ⟨e, he, rfl⟩, hst.hub e he⟩
include hDV in
theorem star_cond_four {e : Set S} (he : e ∈ G.E) :
    ∃ v ∈ D.V, ∃ w ∈ G.V \ D.V, closure e ∩ G.V = {v, w} := by
  rw [hDV]
  rw [hG.E] at he
  rcases he with he | ⟨t, ht, rfl⟩
  · obtain ⟨v, hv', w, ⟨hwV, hwn⟩, hcap⟩ := hrad.2.2.2.2.2.1 e he
    refine ⟨v, hv', w, ⟨?_, hwn⟩, ?_⟩
    · rw [hG.V]
      exact Or.inl hwV
    · rw [closure_inter_G_V hrad hst hS hG he]
      exact hcap
  · have hcG := star_inter_V hrad hst hS hG ht
    refine ⟨t.2, ht.2.1, c t.1, ⟨?_, hub_notMem_V hst hS ht.1⟩, ?_⟩
    · have : c t.1 ∈ K t.1 t.2 ∩ G.V := by rw [hcG]; simp
      exact this.2
    · rw [star_closure hst hS ht, hcG]
include hDV hv in
theorem star_cond_five {e f : Set S} (he : e ∈ G.E) (hf : f ∈ G.E) (hef : e ≠ f) {v : S}
    (hvD : v ∈ D.V) {r : Set S} (hr : r ∈ Γ.R ∪ cellInt '' Γ.E) {w : S} (hw : w ∈ r ∩ G.V)
    (he' : closure e ∩ G.V = {v, w}) (hf' : closure f ∩ G.V = {v, w}) :
    ¬ ∃ Δ : Set S, IsClosedDisc Δ ∧ Δ ⊆ r ∪ {v} ∧ subBd Δ = closure e ∪ closure f := by
  have hoff : ∀ {a x}, a ∈ Γ.R → x ∈ a → x ∉ Γ.U := by
    rintro a x ⟨y, -, rfl⟩ hx
    exact (connectedComponentIn_subset _ _ hx).2
  rw [hDV] at hvD
  have hwcap : ∀ {g : Set S}, closure g ∩ G.V = {v, w} → w ∈ closure g := by
    intro g h
    have : w ∈ closure g ∩ G.V := by rw [h]; simp
    exact this.1
  rcases hr with hr | ⟨g, hg, rfl⟩
  · 
    have hin : ∀ {g : Set S}, g ∈ G.E → closure g ∩ G.V = {v, w} → g ∈ Γ'.E := by
      intro g hg hc
      rw [hG.E] at hg
      rcases hg with h | ⟨t, ht, rfl⟩
      · exact h
      · exfalso
        have hb := Cell.closure_inter_V_subset hS ht.1 ⟨ht.2.2, ht.2.1⟩
        have hwK := hwcap hc
        rw [star_closure hst hS ht] at hwK
        exact hoff hr hw.1 (closure_subset_cell_U hrad ht.1 (star_subset_closure hst ht.1 hb hwK))
    have he₁ := hin he he'
    have hf₁ := hin hf hf'
    have hw' : w ∈ Γ'.V := by
      rcases G_V_cases hG hw.2 with h | ⟨g, hg, rfl⟩
      · exact h
      · exact (hoff hr hw.1 (cellInt_subset_U hrad hg (hst.hub g hg))).elim
    rw [closure_inter_G_V hrad hst hS hG he₁] at he'
    rw [closure_inter_G_V hrad hst hS hG hf₁] at hf'
    exact hrad.2.2.2.2.2.2 e he₁ f hf₁ hef v hvD r hr w ⟨hw.1, hw'⟩ he' hf'
  · exfalso
    have hwc : w = c g := (star_cond_two hrad hst hS hG hv (Or.inr ⟨g, hg, rfl⟩)).unique
      hw ⟨hst.hub g hg, hub_mem_G hG hv hg⟩
    subst hwc
    have hne : v ≠ c g := fun h => hub_notMem_V hst hS hg (h ▸ hvD)
    have hin : ∀ {x : Set S}, x ∈ G.E → closure x ∩ G.V = {v, c g} →
        x = K g v \ {c g, v} := by
      intro x hx hc
      rw [hG.E] at hx
      rcases hx with h | ⟨t, ht, rfl⟩
      · exact (hub_notMem_U' hrad hst hS hg (Γ'.closure_subset_U h (hwcap hc))).elim
      · rw [star_closure hst hS ht, star_inter_V hrad hst hS hG ht] at hc
        have h₁ : c g ∈ ({t.2, c t.1} : Set S) := hc ▸ (Or.inr rfl)
        have h₂ : v ∈ ({t.2, c t.1} : Set S) := hc ▸ (Or.inl rfl)
        have hcc : c g = c t.1 := by
          rcases h₁ with h | h
          · exact (hub_notMem_V hst hS hg (h ▸ ht.2.1)).elim
          · exact h
        have htg : t.1 = g := by
          by_contra hn
          exact disjoint_left.mp (cellInt_disjoint hrad hS hg ht.1 (Ne.symm hn)) (hst.hub g hg)
            (hcc ▸ (hst.hub t.1 ht.1).1)
        have hv2 : v = t.2 := by
          rcases h₂ with h | h
          · exact h
          · exact (hne (h.trans hcc.symm)).elim
        change K t.1 t.2 \ {c t.1, t.2} = _
        rw [htg, ← hv2]
    exact hef ((hin he he').trans (hin hf hf').symm)
include hDU hDV hv in
theorem star_preRadial (hDR : D.R = Γ.R ∪ cellInt '' Γ.E) :
    (PaintingOrDrawing.drawing D).IsPreRadialDrawing G := by
  refine ⟨star_cond_one hrad hst hS hG hDU hDV, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ Γ.V := hDV ▸ hx
    change x ∈ G.V
    rw [hG.V]
    exact Or.inl (hrad.2.2.1 hx')
  · intro r hr
    have hr' : r ∈ D.R := hr
    rw [hDR] at hr'
    exact star_cond_two hrad hst hS hG hv hr'
  · intro w hw
    obtain ⟨r, hr, hwr⟩ := star_cond_three hrad hst hG hDV hw
    refine ⟨r, ?_, hwr⟩
    change r ∈ D.R
    rw [hDR]
    exact hr
  · intro e he
    exact star_cond_four hrad hst hS hG hDV he
  · intro e he f hf hef v hvD r hr w hw he' hf'
    have hr' : r ∈ D.R := hr
    rw [hDR] at hr'
    exact star_cond_five hrad hst hS hG hDV hv he hf hef hvD hr' hw he' hf'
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
theorem exists_spoke_bound_drawing (hT : (PaintingOrDrawing.drawing Γ).IsTwoCell)
    (hS : IsClosedSurface S) :
    ∃ N : ℕ, ∀ Γ' : Drawing S, (PaintingOrDrawing.drawing Γ).IsPreRadialDrawing Γ' →
      Γ'.E.ncard ≤ N :=
  ⟨Γ.V.ncard + 2 * Γ.E.ncard, fun _ h => ncard_spokes_le ⟨hT, h⟩ hS⟩
end Bound
section BoundPainting
variable [T2Space S] {Γ : Painting S}
theorem exists_spoke_bound_painting (hT : (PaintingOrDrawing.painting Γ).IsTwoCell)
    (hS : IsClosedSurface S) :
    Γ.R.Finite ∧ ∃ N : ℕ, ∀ Γ' : Drawing S, (PaintingOrDrawing.painting Γ).IsPreRadialDrawing Γ' →
      Γ'.E.ncard ≤ N := by
  classical
  obtain ⟨hconn, hP⟩ := hT
  have hP' : ∀ r ∈ Γ.R, IsOpenDisc r := hP
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  have hne : Nonempty S := hconn.toNonempty
  by_cases hfree : ∃ e ∈ Γ.E, closure e ∩ Γ.V = ∅
  · obtain ⟨e, he, hf⟩ := hfree
    obtain ⟨hV, hE⟩ := free_cell hS hP' he hf
    refine ⟨?_, 0, fun Γ' hpre => ?_⟩
    · have hU : IsClosed Γ.U := Cell.isClosed_U Γ fun r hr => (hP' r hr).1
      have hd := Cell.isClosedDisc_closure he
      obtain ⟨a, ha⟩ : (discBd (closure e)).Nonempty :=
        hd.isOArc_discBd.elim fun f => ⟨(f (Classical.arbitrary _)).1, (f _).2⟩
      have hcl : closure e ⊆ Γ.U := closure_minimal (fun x hx => (he.2.1 hx).1) hU
      have haU : a ∈ Γ.U := hcl (discBd_subset _ ha)
      have hsub : Γ.V ⊆ {a} := by rw [hV]; exact empty_subset _
      obtain ⟨D, hDU, hDV⟩ := exists_boundary_drawing hS hU (finite_singleton a) hsub fun f hf => by
        rw [hE] at hf
        rw [mem_singleton_iff.mp hf]
        exact ⟨a, rfl, ha⟩
      have hbd : ∀ f ∈ Γ.E, ({a} : Set S) ∩ closure f ⊆ discBd (closure f) := by
        intro f hf x hx
        rw [hE] at hf
        rw [mem_singleton_iff.mp hf, mem_singleton_iff.mp hx.1]
        exact ha
      have hDR := boundary_R hS hP' hsub (singleton_subset_iff.mpr haU) hbd hDU
      exact (finite_R hS D).subset (hDR ▸ subset_union_left)
    · have : Γ'.E = ∅ := by
        refine eq_empty_of_forall_notMem fun s hs => ?_
        obtain ⟨v, hv, -⟩ := hpre.2.2.2.2.1 s hs
        have hv' : v ∈ Γ.V := hv
        rw [hV] at hv'
        exact hv'
      simp [this]
  have hv : ∀ e ∈ Γ.E, (closure e ∩ Γ.V).Nonempty := fun e he => by
    by_contra h
    exact hfree ⟨e, he, not_nonempty_iff_eq_empty.mp h⟩
  have hU : IsClosed Γ.U := Cell.isClosed_U Γ fun r hr => (hP' r hr).1
  obtain ⟨c, K, hst⟩ := exists_cellStars (Γ := Γ)
  have hbd : ∀ e ∈ Γ.E, Γ.V ∩ closure e ⊆ discBd (closure e) := fun e he x hx =>
    Cell.closure_inter_V_subset hS he ⟨hx.2, hx.1⟩
  obtain ⟨D, hDU, hDV⟩ := exists_boundary_drawing hS hU Γ.finite_V Subset.rfl fun e he => by
    obtain ⟨x, hx, hxV⟩ := hv e he
    exact ⟨x, hxV, hbd e he ⟨hxV, hx⟩⟩
  have hDR : D.R = Γ.R ∪ cellInt '' Γ.E := boundary_R hS hP' Subset.rfl Γ.V_subset_U hbd hDU
  have hRf : D.R.Finite := finite_R hS D
  refine ⟨hRf.subset (hDR ▸ subset_union_left), ?_⟩
  obtain ⟨N, hN⟩ := exists_spoke_bound_drawing (boundary_twoCell hS hP' hDR) hS
  refine ⟨N, fun Γ' hpre => ?_⟩
  have hrad : PreRad (PaintingOrDrawing.painting Γ) Γ' := ⟨⟨hconn, hP⟩, hpre⟩
  obtain ⟨G, hG⟩ := exists_star_drawing hrad hst hS
  have hb := hN G (star_preRadial hrad hst hS hG hDU hDV hv hDR)
  have hsub : Γ'.E ⊆ G.E := fun s hs => hG.E ▸ Or.inl hs
  exact (ncard_le_ncard hsub G.finite_edges).trans hb
end BoundPainting
section Existence
variable [T2Space S] {Γ : PaintingOrDrawing S}
omit [T2Space S] in
theorem not_mem_U_of_region {r : Set S} (hr : r ∈ Γ.R) {x : S} (hx : x ∈ r) : x ∉ Γ.U := by
  cases Γ with
  | painting Γ =>
    obtain ⟨y, -, rfl⟩ := hr
    exact (connectedComponentIn_subset _ _ hx).2
  | drawing Γ =>
    obtain ⟨y, -, rfl⟩ := hr
    exact (connectedComponentIn_subset _ _ hx).2
omit [T2Space S] in
theorem region_eq_of_common {r₁ r₂ : Set S} (h₁ : r₁ ∈ Γ.R) (h₂ : r₂ ∈ Γ.R) {x : S} (hx₁ : x ∈ r₁)
    (hx₂ : x ∈ r₂) : r₁ = r₂ := by
  have key : ∀ {F : Set S} {r₁ r₂ : Set S}, r₁ ∈ componentsIn F → r₂ ∈ componentsIn F → x ∈ r₁ →
      x ∈ r₂ → r₁ = r₂ := by
    rintro F _ _ ⟨a, -, rfl⟩ ⟨b, -, rfl⟩ ha hb
    rw [connectedComponentIn_eq ha, connectedComponentIn_eq hb]
  cases Γ with
  | painting Γ => exact key h₁ h₂ hx₁ hx₂
  | drawing Γ => exact key h₁ h₂ hx₁ hx₂
omit [T2Space S] in
theorem V_subset_U' : Γ.V ⊆ Γ.U := by
  cases Γ with
  | painting Γ => exact Γ.V_subset_U
  | drawing Γ => exact Γ.V_subset_U
omit [T2Space S] in
theorem finite_V' : Γ.V.Finite := by
  cases Γ with
  | painting Γ => exact Γ.finite_V
  | drawing Γ => exact Γ.finite_V
theorem pointsDrawing_E {A : Set S} (hA : A.Finite) : (pointsDrawing hA).E = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro C ⟨⟨x, hx⟩, hsub, -⟩
  simpa [pointsDrawing] using hsub hx
theorem exists_preRadial [Nonempty S] (hR : Γ.R.Finite) (hne : ∀ r ∈ Γ.R, r.Nonempty) :
    ∃ Γ' : Drawing S, Γ.IsPreRadialDrawing Γ' := by
  classical
  choose! hub hhub using hne
  have hA : (Γ.V ∪ hub '' Γ.R).Finite := finite_V'.union (hR.image _)
  have hV : (pointsDrawing hA).V = Γ.V ∪ hub '' Γ.R := rfl
  have hU : (pointsDrawing hA).U = Γ.V ∪ hub '' Γ.R := rfl
  have hE := pointsDrawing_E hA
  refine ⟨pointsDrawing hA, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hU]
    ext x
    constructor
    · rintro ⟨hxU, hx | ⟨r, hr, rfl⟩⟩
      · exact hx
      · exact absurd hxU (not_mem_U_of_region hr (hhub r hr))
    · exact fun hx => ⟨V_subset_U' hx, Or.inl hx⟩
  · rw [hV]
    exact subset_union_left
  · intro r hr
    refine ⟨hub r, ⟨hhub r hr, Or.inr ⟨r, hr, rfl⟩⟩, ?_⟩
    rintro w ⟨hwr, hw | ⟨r', hr', rfl⟩⟩
    · exact absurd (V_subset_U' hw) (not_mem_U_of_region hr hwr)
    · rw [region_eq_of_common hr hr' hwr (hhub r' hr')]
  · rintro w ⟨hw | ⟨r, hr, rfl⟩, hn⟩
    · exact absurd hw hn
    · exact ⟨r, hr, hhub r hr⟩
  · intro e he
    rw [hE] at he
    exact absurd he (notMem_empty _)
  · intro e he
    rw [hE] at he
    exact absurd he (notMem_empty _)
theorem exists_radial_of_bound (hT : Γ.IsTwoCell) (hR : Γ.R.Finite) (hne : ∀ r ∈ Γ.R, r.Nonempty)
    {N : ℕ} (hN : ∀ Γ' : Drawing S, Γ.IsPreRadialDrawing Γ' → Γ'.E.ncard ≤ N) :
    ∃ Γ' : Drawing S, Γ.IsRadialDrawing Γ' := by
  classical
  have hS' : Nonempty S := hT.1.toNonempty
  let A : Set ℕ := {n | ∃ Γ' : Drawing S, Γ.IsPreRadialDrawing Γ' ∧ Γ'.E.ncard = n}
  have hAne : A.Nonempty := by
    obtain ⟨Γ', h⟩ := exists_preRadial hR hne
    exact ⟨_, Γ', h, rfl⟩
  have hbdd : BddAbove A := ⟨N, by rintro _ ⟨Γ', h, rfl⟩; exact hN Γ' h⟩
  obtain ⟨Γ', hpre, hc⟩ := Nat.sSup_mem hAne hbdd
  refine ⟨Γ', hT, hpre, ?_⟩
  rintro Γ'' hpre' ⟨hV, hE⟩
  refine ⟨?_, ?_⟩
  · intro w hw
    by_cases hwV : w ∈ Γ.V
    · exact hpre.2.1 hwV
    obtain ⟨r, hr, hwr⟩ := hpre'.2.2.2.1 w ⟨hw, hwV⟩
    obtain ⟨w', ⟨hw'r, hw'⟩, -⟩ := hpre.2.2.1 r hr
    rw [(hpre'.2.2.1 r hr).unique ⟨hwr, hw⟩ ⟨hw'r, hV hw'⟩]
    exact hw'
  · have hle : Γ''.E.ncard ≤ Γ'.E.ncard := by
      rw [hc]
      exact le_csSup hbdd ⟨Γ'', hpre', rfl⟩
    exact (eq_of_subset_of_ncard_le hE hle Γ''.finite_edges).ge
omit [T2Space S] in
theorem region_nonempty' {r : Set S} (hr : r ∈ Γ.R) : r.Nonempty := by
  cases Γ with
  | painting Γ =>
    obtain ⟨y, hy, rfl⟩ := hr
    exact ⟨y, mem_connectedComponentIn hy⟩
  | drawing Γ =>
    obtain ⟨y, hy, rfl⟩ := hr
    exact ⟨y, mem_connectedComponentIn hy⟩
theorem exists_radialDrawing (hS : IsClosedSurface S) (hT : Γ.IsTwoCell) :
    ∃ Γ' : Drawing S, Γ.IsRadialDrawing Γ' := by
  cases Γ with
  | painting Γ =>
    obtain ⟨hR, N, hN⟩ := exists_spoke_bound_painting hT hS
    exact exists_radial_of_bound hT hR (fun _ h => region_nonempty' h) hN
  | drawing Γ =>
    obtain ⟨N, hN⟩ := exists_spoke_bound_drawing hT hS
    have : ConnectedSpace S := hT.1
    exact exists_radial_of_bound hT (finite_R hS Γ)
      (fun _ h => region_nonempty' h) hN
end Existence
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval

variable {S : Type} [TopologicalSpace S] [T2Space S]
theorem IsCircuit.isOArc_U {C : Drawing S} (hC : C.IsCircuit) : IsOArc C.U := by
  classical
  obtain ⟨u₀, W₀, -, hpos₀, hV₀, hE₀⟩ := id hC
  have hu : u₀ ∈ C.V := by
    rw [hV₀]
    cases W₀ <;> simp [GraphWalk.support]
  by_cases hone : ∃ b ∈ C.V, b ≠ u₀
  · obtain ⟨b, hb, hne⟩ := hone
    obtain ⟨P, Q, hP, hQ, hPs, hQs, -, -, hVc, hEd, hsup⟩ := Drawing.IsCircuit.exists_two_paths hC hu hb hne.symm
    have hl₁ := isLine_of_isPathBetween hP hne.symm
    have hl₂ := isLine_of_isPathBetween hQ hne.symm
    have hU : C.U = P.U ∪ Q.U := by
      apply subset_antisymm
      · rw [C.U_eq]
        rintro x (hx | hx)
        · rw [← hsup, Drawing.sup_V hPs hQs] at hx
          rcases hx with h | h
          · exact Or.inl (P.V_subset_U h)
          · exact Or.inr (Q.V_subset_U h)
        · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hx
          rw [← hsup, Drawing.sup_E hPs hQs] at he
          rcases he with h | h
          · exact Or.inl (P.closure_subset_U h hxe)
          · exact Or.inr (Q.closure_subset_U h hxe)
      · exact union_subset hPs.U_subset hQs.U_subset
    rw [hU]
    refine isOArc_union hl₁ hl₂ ?_
    rintro x ⟨hxP, hxQ⟩
    have hV : x ∈ C.V := by
      by_contra hx
      have hxPV : x ∉ P.V := fun h => hx (hPs.1 h)
      have hxQV : x ∉ Q.V := fun h => hx (hQs.1 h)
      rw [P.U_eq] at hxP
      rw [Q.U_eq] at hxQ
      obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp (hxP.resolve_left hxPV)
      obtain ⟨g, hg, hxg⟩ := mem_iUnion₂.mp (hxQ.resolve_left hxQV)
      have h₁ : x ∈ f := (P.closure_diff_V hf).subset ⟨hxf, hxPV⟩
      have h₂ : x ∈ g := (Q.closure_diff_V hg).subset ⟨hxg, hxQV⟩
      have := C.edge_eq_of_mem (hPs.2 hf) (hQs.2 hg) h₁ h₂
      exact disjoint_left.mp hEd hf (this ▸ hg)
    have hmem : ∀ {R : Drawing S}, R.IsSubdrawing C → x ∈ R.U → x ∈ R.V := by
      intro R hR hx
      by_contra hxV
      rw [R.U_eq] at hx
      obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp (hx.resolve_left hxV)
      exact ((C.closure_diff_V (hR.2 hf)).superset ((R.closure_diff_V hf).subset ⟨hxf, hxV⟩)).2 hV
    exact hVc ▸ (⟨hmem hPs hxP, hmem hQs hxQ⟩ : x ∈ P.V ∩ Q.V)
  · push Not at hone
    have hVs : C.V = {u₀} := subset_antisymm (fun x hx => hone x hx) (singleton_subset_iff.mpr hu)
    obtain ⟨f, hf⟩ := IsCircuit.E_nonempty hC
    have hl : closure f ∩ C.V = {u₀} := by
      rcases C.edge_cond f hf with ⟨x, y, hxy, hcap, -⟩ | ⟨x, hcap, -⟩
      · have hx : x ∈ closure f ∩ C.V := by rw [hcap]; simp
        have hy : y ∈ closure f ∩ C.V := by rw [hcap]; simp
        exact (hxy ((hone x hx.2).trans (hone y hy.2).symm)).elim
      · have hx : x ∈ closure f ∩ C.V := by rw [hcap]; simp
        rw [hcap, hone x hx.2]
    have hEs := IsCircuit.E_eq_of_loop hC hf hl
    have hU : C.U = closure f := by
      rw [C.U_eq, hEs]
      simp only [mem_singleton_iff, iUnion_iUnion_eq_left]
      exact union_eq_right.mpr (by
        rw [hVs, singleton_subset_iff]
        exact (hl.ge rfl).1)
    rw [hU]
    rcases C.edge_cond f hf with ⟨x, y, hxy, hcap, -⟩ | ⟨x, hcap, hF⟩
    · have hx : x ∈ closure f ∩ C.V := by rw [hcap]; simp
      have hy : y ∈ closure f ∩ C.V := by rw [hcap]; simp
      exact (hxy ((hone x hx.2).trans (hone y hy.2).symm)).elim
    · exact hF
end GraphMinor.GM11
end
section
namespace GraphMinor
open Set Function TopologicalSpace Topology
open Graph SimpleGraph GraphMinor.Hypergraph Surface GM09 GM10 GM11 GM14

variable {α : Type} {β : Type}
namespace GM15
structure IsGraphTangle (G : Graph α β) (θ : ℕ)
    (T : Set (Hypergraph α β × Hypergraph α β)) : Prop where
  finite_V : V(G).Finite
  finite_E : E(G).Finite
  isTangle : GM10.IsTangle (Hypergraph.ofGraph G finite_V finite_E) θ T
def SubhypergraphInGraph (B : Hypergraph α β) (A : Graph α β) : Prop :=
  B.vertexSet ⊆ V(A) ∧ B.edgeSet ⊆ E(A)
def IsCentralSegregation (G : Graph α β)
    (T_star : Set (Hypergraph α β × Hypergraph α β))
    (S_seg : Set (Society α β)) : Prop :=
  IsGraphSegregation G S_seg ∧
    ∀ ⦃S : Society α β⦄, S ∈ S_seg →
      ∀ ⦃A_star B_star : Hypergraph α β⦄, (A_star, B_star) ∈ T_star →
        ¬ SubhypergraphInGraph B_star S.G
def IsRestrictedSeparation {S : Type} [TopologicalSpace S]
    (H : Drawing S) (G : Graph α β) (η : SpanEmbedding H G)
    (A B : Hypergraph α β) (A_H B_H : Hypergraph S (Set S)) : Prop :=
  H.toHypergraph.IsSeparation A_H B_H ∧
    η.vMap '' A_H.vertexSet = A.vertexSet ∩ V(η.imageGraph) ∧
    η.eMap '' A_H.edgeSet = A.edgeSet ∩ E(η.imageGraph) ∧
    η.vMap '' B_H.vertexSet = B.vertexSet ∩ V(η.imageGraph) ∧
    η.eMap '' B_H.edgeSet = B.edgeSet ∩ E(η.imageGraph)
structure IsControllingTangle {S : Type} [TopologicalSpace S]
    (G : Graph α β) (H : Drawing S) (η : SpanEmbedding H G)
    (θ_star θ : ℕ) (T_star : Set (Hypergraph α β × Hypergraph α β))
    (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))) : Prop where
  theta_le : θ ≤ θ_star
  isTangle_star : IsGraphTangle G θ_star T_star
  isTangle_H : GM10.IsTangle H.toHypergraph θ T
  controls : ∀ ⦃A B : Hypergraph α β⦄,
    (Hypergraph.ofGraph G isTangle_star.finite_V isTangle_star.finite_E).IsSeparation A B →
    separationOrder A B < θ →
    ∀ ⦃A_H B_H : Hypergraph S (Set S)⦄,
      IsRestrictedSeparation H G η A B A_H B_H →
      ((A, B) ∈ T_star ↔ (A_H, B_H) ∈ T)
structure IsSigmaSpan {S : Type} [TopologicalSpace S] [T2Space S]
    (G : Graph α β) (H : Drawing S) (η : SpanEmbedding H G)
    (θ_star θ : ℕ) (T_star : Set (Hypergraph α β × Hypergraph α β))
    (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))) : Prop where
  isSurface : IsSurface S
  isConnected : ConnectedSpace S
  bd_empty : bd S = ∅
  isRigid : IsRigid H
  isRespectful : IsRespectfulDrawingTangle H θ T
  isControlling : IsControllingTangle G H η θ_star θ T_star T
noncomputable def pointAtomDist {S : Type} [TopologicalSpace S]
    (H : Drawing S) (d : Set S → Set S → ℕ) (σ : S) (b : Set S) : ℕ :=
  sInf {k : ℕ | ∃ a ∈ H.A, σ ∈ a ∧ d a b = k}
noncomputable def pointDist {S : Type} [TopologicalSpace S]
    (H : Drawing S) (d : Set S → Set S → ℕ) (σ₁ σ₂ : S) : ℕ :=
  sInf {k : ℕ | ∃ a₁ ∈ H.A, ∃ a₂ ∈ H.A, σ₁ ∈ a₁ ∧ σ₂ ∈ a₂ ∧ d a₁ a₂ = k}
structure IsLambdaCompression {S : Type} [TopologicalSpace S] [T2Space S]
    (H H' : Drawing S) (θ lam : ℕ)
    (T T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d d' : Set S → Set S → ℕ) : Prop where
  lam_lt : lam < θ
  hasMetric : HasTangleMetric H θ T d
  hasMetric' : HasTangleMetric H' (θ - lam) T' d'
  dist_le : ∀ σ₁ σ₂ : S, pointDist H d σ₁ σ₂ ≤ pointDist H' d' σ₁ σ₂ + lam
structure IsRearrangedWithin {S : Type} [TopologicalSpace S] [T2Space S]
    (G : Graph α β) (H H' : Drawing S) (η : SpanEmbedding H G) (η' : SpanEmbedding H' G)
    (θ_star θ lam : ℕ) (T_star : Set (Hypergraph α β × Hypergraph α β))
    (T T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d d' : Set S → Set S → ℕ) (z : Set S) : Prop where
  z_mem : z ∈ H.A
  isSpan : IsSigmaSpan G H η θ_star θ T_star T
  isSpan' : IsSigmaSpan G H' η' θ_star (θ - (4 * lam + 2)) T_star T'
  atom_mem : ∀ a ∈ H.A, lam < d z a → a ∈ H'.A
  vMap_eq : ∀ v ∈ H.V, lam < d z {v} → v ∈ H'.V ∧ η'.vMap v = η.vMap v
  eMap_eq : ∀ e ∈ H.E, lam < d z e → e ∈ H'.E ∧ η'.eMap e = η.eMap e
  isCompression : IsLambdaCompression H H' θ (4 * lam + 2) T T' d d'
def IsMuStepped {S : Type} [TopologicalSpace S]
    (G : Graph α β) (H : Drawing S) (η : SpanEmbedding H G)
    (d : Set S → Set S → ℕ) (μ : ℕ) (P : Graph α β) (u v : S) : Prop :=
  u ∈ H.V ∧ v ∈ H.V ∧ IsHPathWithEnds G η.imageGraph P (η.vMap u) (η.vMap v) ∧ μ ≤ d {u} {v}
def IsMuSteppedSpan {S : Type} [TopologicalSpace S]
    (G : Graph α β) (H : Drawing S) (η : SpanEmbedding H G)
    (d : Set S → Set S → ℕ) (μ : ℕ) : Prop :=
  ∃ (P : Graph α β) (u v : S), IsMuStepped G H η d μ P u v
def IsObtainedByAddingCrosscap
    (S : Type) [TopologicalSpace S] (S' : Type) [TopologicalSpace S'] : Prop :=
  IsSurface S ∧ IsSurface S' ∧ bd S' = ∅ ∧
    ∃ (Λ : Set S) (S₁ S₂ : Set S'),
      IsOpenDisc Λ ∧ Disjoint (closure Λ) (bd S) ∧
      S₁ ∪ S₂ = univ ∧
      S₁ ∩ S₂ = (↑) '' bd S₁ ∧
      S₁ ∩ S₂ = (↑) '' bd S₂ ∧
      Nonempty (↥((univ : Set S) \ Λ) ≃ₜ S₁) ∧
      Nonempty (MobiusBand ≃ₜ S₂)
def IsObtainedByAddingHandle
    (S : Type) [TopologicalSpace S] (S' : Type) [TopologicalSpace S'] : Prop :=
  IsSurface S ∧ IsSurface S' ∧ bd S' = ∅ ∧
    ∃ (Λ₁ Λ₂ : Set S) (S₁ S₂ : Set S'),
      IsOpenDisc Λ₁ ∧ IsOpenDisc Λ₂ ∧ Disjoint (closure Λ₁) (closure Λ₂) ∧
      Disjoint (closure Λ₁) (bd S) ∧ Disjoint (closure Λ₂) (bd S) ∧
      S₁ ∪ S₂ = univ ∧
      S₁ ∩ S₂ = (↑) '' bd S₁ ∧
      S₁ ∩ S₂ = (↑) '' bd S₂ ∧
      Nonempty (↥((univ : Set S) \ (Λ₁ ∪ Λ₂)) ≃ₜ S₁) ∧
      Nonempty (ClosedCylinder ≃ₜ S₂)
structure IsLevelSpan {S : Type} [TopologicalSpace S] [T2Space S]
    (G : Graph α β) (H : Drawing S) (η : SpanEmbedding H G)
    (θ_star θ lam μ : ℕ) (T_star : Set (Hypergraph α β × Hypergraph α β))
    (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d : Set S → Set S → ℕ) : Prop where
  isSpan : IsSigmaSpan G H η θ_star θ T_star T
  hasMetric : HasTangleMetric H θ T d
  order_ge : 4 * lam + μ + 2 ≤ θ
  not_stepped : ¬ IsMuSteppedSpan G H η d μ
  no_local_stepped_rearrangement :
    ∀ ⦃H' : Drawing S⦄ ⦃η' : SpanEmbedding H' G⦄
      ⦃T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S))⦄
      ⦃d' : Set S → Set S → ℕ⦄ ⦃z : Set S⦄,
      IsRearrangedWithin G H H' η η' θ_star θ lam T_star T T' d d' z →
      ∀ ⦃P : Graph α β⦄ ⦃u v : S⦄,
        IsMuStepped G H' η' d' μ P u v →
        ¬ (pointAtomDist H d u z ≤ lam ∧ pointAtomDist H d v z ≤ lam)
end GM15
end GraphMinor
end
section
namespace GraphMinor.GM15
open Set Function Topology
open Graph SimpleGraph GraphMinor.Hypergraph Surface GM09 GM10 GM11 GM14

def GM11Theorem91Statement : Prop :=
  ∀ {S : Type} [TopologicalSpace S] [T2Space S]
    (H : Drawing S) (θ : ℕ) (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d : Set S → Set S → ℕ),
    IsClosedSurface S → ConnectedSpace S →
    HasTangleMetric H θ T d →
    (∀ σ : S, ∃! a : Set S, a ∈ H.A ∧ σ ∈ a) ∧
    (∀ a ∈ H.A, d a a = 0) ∧
    (∀ a ∈ H.A, ∀ b ∈ H.A, d a b ≤ θ) ∧
    (∀ a ∈ H.A, ∀ b ∈ H.A, d a b = d b a) ∧
    (∀ a ∈ H.A, ∀ b ∈ H.A, ∀ c ∈ H.A, d a c ≤ d a b + d b c) ∧
    (H.E.Nonempty → ∀ v ∈ H.V, ∀ r ∈ H.R, v ∈ closure r → d {v} r ≤ 1) ∧
    (∀ v ∈ H.V, ∀ e ∈ H.E, v ∈ closure e → d {v} e ≤ 2)
def completeGraph (n : ℕ) : Graph (Fin n) (Sym2 (Fin n)) where
  vertexSet := Set.univ
  edgeSet := {e : Sym2 (Fin n) | ∃ x y : Fin n, x ≠ y ∧ e = s(x, y)}
  IsLink e x y := x ≠ y ∧ e = s(x, y)
  isLink_symm _ _ := ⟨fun _ _ ⟨hne, he⟩ => ⟨hne.symm, he.trans Sym2.eq_swap⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    have heq : s(_, _) = s(_, _) := h1.2.symm.trans h2.2
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  edge_mem_iff_exists_isLink _ := Iff.rfl
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _
end GraphMinor.GM15
end
section
namespace GraphMinor.GM16
open Set Function Topology
open Graph SimpleGraph GraphMinor.Hypergraph
open GraphMinor.Surface GraphMinor.GM09 GraphMinor.GM10 GraphMinor.GM11
  GraphMinor.GM14 GraphMinor.GM15

section Section1
variable {α : Type} {β : Type}
def completeGraph (n : ℕ) : Graph (Fin n) (Sym2 (Fin n)) where
  vertexSet := Set.univ
  edgeSet := {e : Sym2 (Fin n) | ∃ x y : Fin n, x ≠ y ∧ e = s(x, y)}
  IsLink e x y := x ≠ y ∧ e = s(x, y)
  isLink_symm _ _ := ⟨fun _ _ ⟨hne, he⟩ => ⟨hne.symm, he.trans Sym2.eq_swap⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    have heq : s(_, _) = s(_, _) := h1.2.symm.trans h2.2
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  edge_mem_iff_exists_isLink _ := Iff.rfl
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _
end Section1
section Section3
variable {α : Type} {β : Type}
def IsProperArrangement {S : Type} [TopologicalSpace S] [T1Space S]
    (S_seg : Set (Society α β)) (α_disc : Society α β → Set S) (α_pt : α → S) : Prop :=
  IsSurfaceArrangement S_seg α_disc α_pt ∧
    ∀ ⦃S₁ : Society α β⦄, S₁ ∈ S_seg → ∀ ⦃S₂ : Society α β⦄, S₂ ∈ S_seg →
      S₁ ≠ S₂ → 3 < S₁.Ω.bar.ncard → 3 < S₂.Ω.bar.ncard →
      Disjoint (α_disc S₁) (α_disc S₂)
def IsRhoVortex (S : Society α β) (ρ : ℕ) : Prop :=
  ∀ u ∈ S.Ω.bar, ∀ v ∈ S.Ω.bar, u ≠ v →
    ¬ ∃ P : Fin (ρ + 1) → Graph α β,
      Pairwise (fun i j => Disjoint V(P i) V(P j)) ∧
      ∀ i : Fin (ρ + 1),
        ∃ a ∈ S.Ω.interval u v ∪ {u}, ∃ b ∈ S.Ω.interval v u ∪ {v},
          IsGraphPathWithEnds S.G (P i) a b
structure IsSegregationOfType (G : Graph α β) (ρ κ : ℕ) (S_seg : Set (Society α β)) : Prop where
  isSegregation : IsGraphSegregation G S_seg
  vortex_count_le : {S ∈ S_seg | 3 < S.Ω.bar.ncard}.ncard ≤ κ
  is_rho_vortex : ∀ ⦃S : Society α β⦄, S ∈ S_seg → 3 < S.Ω.bar.ncard → IsRhoVortex S ρ
def ControlsMinor {α' : Type} {β' : Type} (G : Graph α β) (L : Graph α' β')
    (T_star : Set (Hypergraph α β × Hypergraph α β)) : Prop :=
  ∃ (α_v : α' → Graph α β) (α_e : β' → β),
    (∀ v ∈ V(L), α_v v ≤ G ∧ V(α_v v).Nonempty ∧ GraphConnected (α_v v)) ∧
    (∀ u ∈ V(L), ∀ v ∈ V(L), u ≠ v → Disjoint V(α_v u) V(α_v v)) ∧
    (∀ e ∈ E(L), ∀ u ∈ V(L), ∀ v ∈ V(L), u ≠ v → L.IsLink e u v →
      α_e e ∈ E(G) ∧ ∃ x ∈ V(α_v u), ∃ y ∈ V(α_v v), G.IsLink (α_e e) x y) ∧
    (∀ e ∈ E(L), ∀ v ∈ V(L), L.IsLoopAt e v →
      α_e e ∈ E(G) \ E(α_v v) ∧ ∃ x ∈ V(α_v v), ∃ y ∈ V(α_v v), G.IsLink (α_e e) x y) ∧
    InjOn α_e E(L) ∧
    ∀ ⦃A B : Hypergraph α β⦄, (A, B) ∈ T_star → separationOrder A B < V(L).ncard →
      ∀ v ∈ V(L), ¬ V(α_v v) ⊆ A.vertexSet
def deleteGraphVerticesTangle (G : Graph α β) (hV : V(G).Finite) (hE : E(G).Finite)
    (Z : Set α) (T : Set (Hypergraph α β × Hypergraph α β)) (θ : ℕ) :
    Set (Hypergraph α β × Hypergraph α β) :=
  GM10.deleteVerticesTangle (Hypergraph.ofGraph G hV hE) Z T θ
end Section3
section Section5And6
variable {S : Type} [TopologicalSpace S] [T2Space S] {α : Type} {β : Type}
def IsHorn (G : Graph α β) (H : Drawing S) (η : SpanEmbedding H G)
    (d : Set S → Set S → ℕ) (v : α) (θ σ : ℕ)
    (P : Fin σ → Graph α β) (u : Fin σ → S) : Prop :=
  v ∈ V(G) \ V(η.imageGraph) ∧
  (∀ i : Fin σ, u i ∈ H.V) ∧
  (∀ i : Fin σ, IsGraphPathWithEnds G (P i) v (η.vMap (u i))) ∧
  (∀ i : Fin σ, V(P i) ∩ V(η.imageGraph) = {η.vMap (u i)}) ∧
  (∀ i j : Fin σ, i ≠ j → V(P i) ∩ V(P j) = {v} ∧ Disjoint E(P i) E(P j)) ∧
  (∀ i j : Fin σ, i ≠ j → θ ≤ d {u i} {u j})
def IsAnimal (G : Graph α β)
    (T_star : Set (Hypergraph α β × Hypergraph α β)) (θ_star : ℕ)
    (H : Drawing S) (η : SpanEmbedding H G) (θ_span : ℕ)
    (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d : Set S → Set S → ℕ)
    (X : Set α) (Y : Set S) (χ δ θ σ : ℕ) : Prop :=
  1 ≤ θ ∧ θ ≤ θ_span ∧
  IsSigmaSpan G H η θ_star θ_span T_star T ∧
  HasTangleMetric H θ_span T d ∧
  X ⊆ V(G) \ V(η.imageGraph) ∧ X.ncard = χ ∧
  Y ⊆ H.V ∧ Y.ncard = δ ∧
  (∀ v ∈ X, ∃ (P : Fin σ → Graph α β) (u : Fin σ → S),
    IsHorn G H η d v θ σ P u) ∧
  (∀ u ∈ Y, ∃ (v : S) (P : Graph α β),
    v ∈ H.V ∧ u ≠ v ∧ IsHPathWithEnds G η.imageGraph P (η.vMap u) (η.vMap v) ∧
    Disjoint X V(P) ∧ θ ≤ d {u} {v}) ∧
  (∀ u₁ ∈ Y, ∀ u₂ ∈ Y, u₁ ≠ u₂ → θ ≤ d {u₁} {u₂})
def HasAnimal (S : Type) [TopologicalSpace S] [T2Space S]
    (G : Graph α β) (T_star : Set (Hypergraph α β × Hypergraph α β)) (θ_star : ℕ)
    (χ δ θ σ : ℕ) : Prop :=
  ∃ (H : Drawing S) (η : SpanEmbedding H G) (θ_span : ℕ)
    (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d : Set S → Set S → ℕ) (X : Set α) (Y : Set S),
    IsAnimal G T_star θ_star H η θ_span T d X Y χ δ θ σ
def HasHairlessAnimal (S : Type) [TopologicalSpace S] [T2Space S]
    (G : Graph α β) (T_star : Set (Hypergraph α β × Hypergraph α β)) (θ_star : ℕ)
    (χ θ σ : ℕ) : Prop :=
  HasAnimal S G T_star θ_star χ 0 θ σ
end Section5And6
end GraphMinor.GM16
end
open Graph in
theorem Graph.IsSubgraph.isLink_iff' {α β : Type} {H G : Graph α β} (h : H ≤ G) {e : β} {x y : α} :
    H.IsLink e x y ↔ G.IsLink e x y ∧ e ∈ E(H) :=
  ⟨fun l => ⟨l.mono h, l.edge_mem⟩, fun p => (h.isLink_iff p.2).mpr p.1⟩
section
namespace GraphMinor.GM09
open Set Graph GraphMinor.Surface

variable {α : Type} {β : Type}
@[simp]
theorem vertexSet_subgraphUnion (G G₁ G₂ : Graph α β) :
    V(subgraphUnion G G₁ G₂) = V(G₁) ∪ V(G₂) := rfl
theorem subgraphUnion_le {G G₁ G₂ : Graph α β} (h₁ : G₁ ≤ G) (h₂ : G₂ ≤ G) :
    subgraphUnion G G₁ G₂ ≤ G :=
  restrict_le.trans (G.induce_le (union_subset h₁.vertexSet_mono h₂.vertexSet_mono))
@[simp]
theorem edgeSet_subgraphUnion {G G₁ G₂ : Graph α β} (h₁ : G₁ ≤ G) (h₂ : G₂ ≤ G) :
    E(subgraphUnion G G₁ G₂) = E(G₁) ∪ E(G₂) := by
  unfold subgraphUnion
  rw [edgeSet_restrict, inter_eq_right]
  rintro e (he | he)
  · obtain ⟨x, y, hxy⟩ := G₁.exists_isLink_of_mem_edgeSet he
    exact ⟨x, y, hxy.mono h₁, Or.inl hxy.left_mem, Or.inl hxy.right_mem⟩
  · obtain ⟨x, y, hxy⟩ := G₂.exists_isLink_of_mem_edgeSet he
    exact ⟨x, y, hxy.mono h₂, Or.inr hxy.left_mem, Or.inr hxy.right_mem⟩
theorem subgraphUnion_isLink {G G₁ G₂ : Graph α β} (h₁ : G₁ ≤ G) (h₂ : G₂ ≤ G) {e : β} {x y : α} :
    (subgraphUnion G G₁ G₂).IsLink e x y ↔ G₁.IsLink e x y ∨ G₂.IsLink e x y := by
  rw [(subgraphUnion_le h₁ h₂).isLink_iff', edgeSet_subgraphUnion h₁ h₂]
  constructor
  · rintro ⟨hG, he | he⟩
    · exact Or.inl ((h₁.isLink_iff he).mpr hG)
    · exact Or.inr ((h₂.isLink_iff he).mpr hG)
  · rintro (h | h)
    · exact ⟨h.mono h₁, Or.inl h.edge_mem⟩
    · exact ⟨h.mono h₂, Or.inr h.edge_mem⟩
theorem le_subgraphUnion_left {G G₁ G₂ : Graph α β} (h₁ : G₁ ≤ G) (h₂ : G₂ ≤ G) :
    G₁ ≤ subgraphUnion G G₁ G₂ := by
  refine ⟨subset_union_left, fun e x y h => ?_⟩
  rw [subgraphUnion_isLink h₁ h₂]
  exact Or.inl h
theorem le_subgraphUnion_right {G G₁ G₂ : Graph α β} (h₁ : G₁ ≤ G) (h₂ : G₂ ≤ G) :
    G₂ ≤ subgraphUnion G G₁ G₂ := by
  refine ⟨subset_union_right, fun e x y h => ?_⟩
  rw [subgraphUnion_isLink h₁ h₂]
  exact Or.inr h
@[simp]
theorem vertexSet_subgraphSUnion (G : Graph α β) (P_set : Set (Graph α β)) :
    V(subgraphSUnion G P_set) = ⋃ P ∈ P_set, V(P) := rfl
theorem subgraphSUnion_le {G : Graph α β} {P_set : Set (Graph α β)} (hP : ∀ P ∈ P_set, P ≤ G) :
    subgraphSUnion G P_set ≤ G :=
  restrict_le.trans (G.induce_le (iUnion₂_subset fun P hP_mem => (hP P hP_mem).vertexSet_mono))
@[simp]
theorem edgeSet_subgraphSUnion {G : Graph α β} {P_set : Set (Graph α β)}
    (hP : ∀ P ∈ P_set, P ≤ G) :
    E(subgraphSUnion G P_set) = ⋃ P ∈ P_set, E(P) := by
  unfold subgraphSUnion
  rw [edgeSet_restrict, inter_eq_right]
  intro e he
  obtain ⟨P, hP_mem, heP⟩ := mem_iUnion₂.mp he
  obtain ⟨x, y, hxy⟩ := P.exists_isLink_of_mem_edgeSet heP
  exact ⟨x, y, hxy.mono (hP P hP_mem), mem_iUnion₂.mpr ⟨P, hP_mem, hxy.left_mem⟩,
    mem_iUnion₂.mpr ⟨P, hP_mem, hxy.right_mem⟩⟩
theorem le_subgraphSUnion {G P : Graph α β} {P_set : Set (Graph α β)}
    (hP_set : ∀ Q ∈ P_set, Q ≤ G) (hP : P ∈ P_set) :
    P ≤ subgraphSUnion G P_set := by
  have hsub := subgraphSUnion_le hP_set
  rw [(Compatible.of_le_le (hP_set P hP) hsub).le_iff, vertexSet_subgraphSUnion,
    edgeSet_subgraphSUnion hP_set]
  exact ⟨subset_iUnion₂ (s := fun Q _ => V(Q)) P hP, subset_iUnion₂ (s := fun Q _ => E(Q)) P hP⟩
@[simp]
theorem deleteVertices_le (G : Graph α β) (X : Set α) :
    deleteVertices G X ≤ G := G.induce_le sdiff_subset
@[simp]
theorem deleteVertices_isLink (G : Graph α β) (X : Set α) {e : β} {x y : α} :
    (deleteVertices G X).IsLink e x y ↔ G.IsLink e x y ∧ x ∉ X ∧ y ∉ X := by
  simp only [deleteVertices, induce_isLink, mem_sdiff, and_congr_right_iff]
  exact fun h => by simp [h.left_mem, h.right_mem]
def walkSubgraph {G : Graph α β} {a b : α} (W : GraphWalk G a b) : Graph α β :=
  (G.induce {x | x ∈ W.support}).restrict {e | e ∈ W.edges}
theorem walkSubgraph_le {G : Graph α β} {a b : α} (W : GraphWalk G a b) :
    walkSubgraph W ≤ G :=
  restrict_le.trans (G.induce_le fun _ hx => W.mem_vertexSet_of_mem_support hx)
@[simp]
theorem vertexSet_walkSubgraph {G : Graph α β} {a b : α} (W : GraphWalk G a b) :
    V(walkSubgraph W) = {x | x ∈ W.support} := by rfl
theorem walk_edges_subset_edgeSet {G : Graph α β} {a b : α} (W : GraphWalk G a b) :
    ∀ e ∈ W.edges, e ∈ E(G) := by
  induction W with
  | nil _ => simp
  | cons h _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact h.edge_mem
    · exact ih e he
theorem walk_isLink_mem_support {G : Graph α β} {a b : α} (W : GraphWalk G a b)
    {e : β} (he : e ∈ W.edges) {x y : α} (hxy : G.IsLink e x y) :
    x ∈ W.support ∧ y ∈ W.support :=
  ⟨W.left_mem_support_of_mem_edges he hxy, W.left_mem_support_of_mem_edges he hxy.symm⟩
@[simp]
theorem edgeSet_walkSubgraph {G : Graph α β} {a b : α} (W : GraphWalk G a b) :
    E(walkSubgraph W) = {e | e ∈ W.edges} := by
  unfold walkSubgraph
  rw [edgeSet_restrict, inter_eq_right]
  intro e he
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet (walk_edges_subset_edgeSet W e he)
  have hm := walk_isLink_mem_support W he hxy
  exact ⟨x, y, hxy, hm.1, hm.2⟩
theorem walkSubgraph_isLink {G : Graph α β} {a b : α} (W : GraphWalk G a b)
    {e : β} {x y : α} :
    (walkSubgraph W).IsLink e x y ↔ e ∈ W.edges ∧ G.IsLink e x y := by
  rw [(walkSubgraph_le W).isLink_iff', edgeSet_walkSubgraph, mem_ofPred_eq, and_comm]
theorem isSimple_of_append {G : Graph α β} {a x b : α} {W₁ : GraphWalk G a x}
    {W₂ : GraphWalk G x b} (h : (W₁.append W₂).IsSimple) :
    W₁.IsSimple ∧ W₂.IsSimple := by
  have hs : (W₁.support ++ W₂.support.tail).Nodup := by
    have h' : (W₁.append W₂).support.Nodup := h
    rwa [GraphWalk.support_append] at h'
  have hd := List.nodup_append.mp hs
  refine ⟨hd.1, ?_⟩
  unfold GraphWalk.IsSimple
  rw [W₂.support_eq_cons]
  exact List.nodup_cons.mpr ⟨fun hx => hd.2.2 x W₁.end_mem_support x hx rfl, hd.2.1⟩
theorem exists_walk_walkSubgraph {G : Graph α β} {a b : α} (W : GraphWalk G a b) :
    ∃ W' : GraphWalk (walkSubgraph W) a b,
      W'.support = W.support ∧ W'.edges = W.edges :=
  W.exists_transfer
    (fun _ _ _ he hl => (walkSubgraph_isLink W).mpr ⟨he, hl⟩)
    (fun _ hx => hx)
theorem isGraphPathWithEnds_walkSubgraph {G : Graph α β} {a b : α} {W : GraphWalk G a b}
    (hW : W.IsSimple) : IsGraphPathWithEnds G (walkSubgraph W) a b := by
  obtain ⟨W', hs, he⟩ := exists_walk_walkSubgraph W
  refine ⟨walkSubgraph_le W, W', ?_, ?_, ?_⟩
  · unfold GraphWalk.IsSimple; rw [hs]; exact hW
  · rw [vertexSet_walkSubgraph, hs]
  · rw [edgeSet_walkSubgraph, he]
theorem IsGraphPathWithEnds.le {G P : Graph α β} {a b : α} (h : IsGraphPathWithEnds G P a b) :
    P ≤ G := h.1
theorem IsGraphPathWithEnds.left_mem {G P : Graph α β} {a b : α}
    (h : IsGraphPathWithEnds G P a b) : a ∈ V(P) := by
  obtain ⟨_, W, _, hV, _⟩ := h
  rw [hV]
  exact W.start_mem_support
theorem IsGraphPathWithEnds.right_mem {G P : Graph α β} {a b : α}
    (h : IsGraphPathWithEnds G P a b) : b ∈ V(P) := by
  obtain ⟨_, W, _, hV, _⟩ := h
  rw [hV]
  exact W.end_mem_support
theorem IsGraphPathWithEnds.symm {G P : Graph α β} {a b : α}
    (h : IsGraphPathWithEnds G P a b) : IsGraphPathWithEnds G P b a := by
  obtain ⟨hPG, W, hW, hV, hE⟩ := h
  refine ⟨hPG, W.reverse, hW.reverse, ?_, ?_⟩
  · rw [hV]
    ext x
    simp [GraphWalk.support_reverse]
  · rw [hE]
    ext e
    simp [GraphWalk.edges_reverse]
theorem IsGraphPathWithEnds.mono {G H P : Graph α β} {a b : α}
    (h : IsGraphPathWithEnds H P a b) (hHG : H ≤ G) : IsGraphPathWithEnds G P a b :=
  ⟨h.1.trans hHG, h.2⟩
theorem IsGraphPathWithEnds.of_le {G H P : Graph α β} {a b : α}
    (h : IsGraphPathWithEnds G P a b) (hPH : P ≤ H) : IsGraphPathWithEnds H P a b :=
  ⟨hPH, h.2⟩
theorem IsGraphPathWithEnds.exists_split_at {G P : Graph α β} {a b x : α}
    (hP : IsGraphPathWithEnds G P a b) (hx : x ∈ V(P)) :
    ∃ P₁ P₂ : Graph α β,
      P₁ ≤ P ∧ P₂ ≤ P ∧
      IsGraphPathWithEnds P P₁ a x ∧ IsGraphPathWithEnds P P₂ x b ∧
      subgraphUnion P P₁ P₂ = P ∧
      V(P₁) ∩ V(P₂) = {x} ∧ Disjoint E(P₁) E(P₂) := by
  obtain ⟨_, W, hW, hVP, hEP⟩ := hP
  have hxW : x ∈ W.support := by rwa [hVP] at hx
  obtain ⟨W₁, W₂, rfl⟩ := W.exists_append_of_mem hxW
  have hsp := isSimple_of_append hW
  let P₁ := walkSubgraph W₁
  let P₂ := walkSubgraph W₂
  have hP₁P : P₁ ≤ P := walkSubgraph_le W₁
  have hP₂P : P₂ ≤ P := walkSubgraph_le W₂
  have hP₁ : IsGraphPathWithEnds P P₁ a x := isGraphPathWithEnds_walkSubgraph hsp.1
  have hP₂ : IsGraphPathWithEnds P P₂ x b := isGraphPathWithEnds_walkSubgraph hsp.2
  have hnd_V : (W₁.support ++ W₂.support.tail).Nodup := by
    have h' : (W₁.append W₂).support.Nodup := hW
    rwa [GraphWalk.support_append] at h'
  have hd_V := List.nodup_append.mp hnd_V
  have hnd_E : (W₁.edges ++ W₂.edges).Nodup := by
    have h' : (W₁.append W₂).edges.Nodup := hW.edges_nodup
    rwa [GraphWalk.edges_append] at h'
  have hd_E := List.nodup_append.mp hnd_E
  refine ⟨P₁, P₂, hP₁P, hP₂P, hP₁, hP₂, ?_, ?_, ?_⟩
  · refine (Compatible.of_le_le (subgraphUnion_le hP₁P hP₂P) le_rfl).ext ?_ ?_
    · rw [vertexSet_subgraphUnion, vertexSet_walkSubgraph, vertexSet_walkSubgraph, hVP]
      ext z
      simp [GraphWalk.mem_support_append]
    · rw [edgeSet_subgraphUnion hP₁P hP₂P, edgeSet_walkSubgraph, edgeSet_walkSubgraph, hEP]
      ext e
      simp [GraphWalk.edges_append]
  · rw [vertexSet_walkSubgraph, vertexSet_walkSubgraph]
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hz₁, hz₂⟩
      rw [W₂.support_eq_cons] at hz₂
      rcases List.mem_cons.mp hz₂ with rfl | hz₂
      · rfl
      · exact False.elim (hd_V.2.2 z hz₁ z hz₂ rfl)
    · rintro rfl
      exact ⟨W₁.end_mem_support, W₂.start_mem_support⟩
  · rw [edgeSet_walkSubgraph, edgeSet_walkSubgraph]
    exact disjoint_left.mpr fun e he₁ he₂ => hd_E.2.2 e he₁ e he₂ rfl
theorem IsGraphPathWithEnds.exists_subpath {G P : Graph α β} {a b u v : α}
    (hP : IsGraphPathWithEnds G P a b) (hu : u ∈ V(P)) (hv : v ∈ V(P)) :
    ∃ Q : Graph α β, Q ≤ P ∧ IsGraphPathWithEnds P Q u v ∧ IsGraphPathWithEnds G Q u v := by
  obtain ⟨P₁, P₂, hP₁P, hP₂P, hP₁, hP₂, hunion, _, _⟩ := hP.exists_split_at hu
  have hv_union : v ∈ V(P₁) ∪ V(P₂) := by
    rw [← vertexSet_subgraphUnion P P₁ P₂, hunion]
    exact hv
  rcases hv_union with hv₁ | hv₂
  · obtain ⟨Q₁, Q₂, _, hQ₂P₁, _, hQ₂, _, _, _⟩ := hP₁.exists_split_at hv₁
    have hQ₂P : Q₂ ≤ P := hQ₂P₁.trans hP₁P
    have hQ₂' : IsGraphPathWithEnds P Q₂ u v := (hQ₂.mono hP₁P).symm
    exact ⟨Q₂, hQ₂P, hQ₂', hQ₂'.mono hP.le⟩
  · obtain ⟨Q₁, Q₂, hQ₁P₂, _, hQ₁, _, _, _, _⟩ := hP₂.exists_split_at hv₂
    have hQ₁P : Q₁ ≤ P := hQ₁P₂.trans hP₂P
    have hQ₁' : IsGraphPathWithEnds P Q₁ u v := hQ₁.mono hP₂P
    exact ⟨Q₁, hQ₁P, hQ₁', hQ₁'.mono hP.le⟩
theorem IsGraphPathWithEnds.subgraphUnion {G P₁ P₂ : Graph α β} {a b c : α}
    (h₁ : IsGraphPathWithEnds G P₁ a b) (h₂ : IsGraphPathWithEnds G P₂ b c)
    (hV : V(P₁) ∩ V(P₂) = {b}) :
    IsGraphPathWithEnds G (subgraphUnion G P₁ P₂) a c := by
  obtain ⟨hP₁G, W₁, hW₁, hV₁, hE₁⟩ := h₁
  obtain ⟨hP₂G, W₂, hW₂, hV₂, hE₂⟩ := h₂
  have hl₁ := le_subgraphUnion_left hP₁G hP₂G
  have hl₂ := le_subgraphUnion_right hP₁G hP₂G
  obtain ⟨W₁', hs₁, he₁⟩ := W₁.exists_transfer (fun _ _ _ _ hl => hl.mono hl₁)
    (fun _ hx => hl₁.vertexSet_mono (W₁.mem_vertexSet_of_mem_support hx))
  obtain ⟨W₂', hs₂, he₂⟩ := W₂.exists_transfer (fun _ _ _ _ hl => hl.mono hl₂)
    (fun _ hx => hl₂.vertexSet_mono (W₂.mem_vertexSet_of_mem_support hx))
  refine ⟨subgraphUnion_le hP₁G hP₂G, W₁'.append W₂', ?_, ?_, ?_⟩
  · unfold GraphWalk.IsSimple
    rw [GraphWalk.support_append, hs₁, hs₂]
    refine List.nodup_append.mpr ⟨hW₁, List.Nodup.tail hW₂, fun x hx₁ y hy₂ hxy => ?_⟩
    subst hxy
    have hxP₁ : x ∈ V(P₁) := by rw [hV₁]; exact hx₁
    have hxW₂ : x ∈ W₂.support := by
      rw [W₂.support_eq_cons]
      exact List.mem_cons_of_mem _ hy₂
    have hxP₂ : x ∈ V(P₂) := by rw [hV₂]; exact hxW₂
    have hxb : x = b := by
      have : x ∈ V(P₁) ∩ V(P₂) := ⟨hxP₁, hxP₂⟩
      rwa [hV, mem_singleton_iff] at this
    subst hxb
    have hnd₂ : W₂.support.Nodup := hW₂
    rw [W₂.support_eq_cons] at hnd₂
    exact (List.nodup_cons.mp hnd₂).1 hy₂
  · rw [vertexSet_subgraphUnion, hV₁, hV₂]
    ext x
    simp [GraphWalk.mem_support_append, hs₁, hs₂]
  · rw [edgeSet_subgraphUnion hP₁G hP₂G, hE₁, hE₂]
    ext e
    simp [GraphWalk.edges_append, he₁, he₂]
theorem exists_walk_up_of_le {G H : Graph α β} (h : H ≤ G) {u v : α} (W : GraphWalk H u v) :
    ∃ W' : GraphWalk G u v, W'.support = W.support ∧ W'.edges = W.edges :=
  W.exists_transfer (fun _ _ _ _ hl => hl.mono h)
    (fun _ hx => h.vertexSet_mono (W.mem_vertexSet_of_mem_support hx))
theorem IsGraphPathWithEnds.vertexSet_finite {G P : Graph α β} {a b : α}
    (hP : IsGraphPathWithEnds G P a b) : V(P).Finite := by
  classical
  rcases hP with ⟨_, W, _, hV, _⟩
  rw [hV]
  exact W.support.toFinset.finite_toSet.subset fun x hx => List.mem_toFinset.2 hx
theorem le_deleteVertices {G H : Graph α β} {Z : Set α} (hHG : H ≤ G)
    (hdisj : Disjoint V(H) Z) : H ≤ deleteVertices G Z := by
  rw [(Compatible.of_le_le hHG (deleteVertices_le G Z)).le_iff]
  refine ⟨subset_sdiff.mpr ⟨hHG.vertexSet_mono, hdisj⟩, fun e he => ?_⟩
  obtain ⟨x, y, hxy⟩ := H.exists_isLink_of_mem_edgeSet he
  exact ⟨x, y, (deleteVertices_isLink G Z).mpr
    ⟨hxy.mono hHG, disjoint_left.mp hdisj hxy.left_mem, disjoint_left.mp hdisj hxy.right_mem⟩⟩
theorem IsGraphPathWithEnds.le_deleteVertices {G P : Graph α β} {a b : α} {Z : Set α}
    (hP : IsGraphPathWithEnds G P a b) (hav : Avoids P Z) :
    P ≤ deleteVertices G Z :=
  GraphMinor.GM09.le_deleteVertices hP.1 hav.symm
theorem IsGraphPathWithEnds.in_deleteVertices {G P : Graph α β} {a b : α} {Z : Set α}
    (hP : IsGraphPathWithEnds G P a b) (hav : Avoids P Z) :
    IsGraphPathWithEnds (deleteVertices G Z) P a b :=
  hP.of_le (hP.le_deleteVertices hav)
end GraphMinor.GM09
end
section
namespace GraphMinor.GM16
open Set Function Graph SimpleGraph GraphMinor.Hypergraph
open GraphMinor.Surface GraphMinor.GM09 GraphMinor.GM10 GraphMinor.GM11
  GraphMinor.GM14 GraphMinor.GM15

variable {α : Type} {β : Type}
theorem isLink_of_inc_of_inc_of_ne {G : Graph α β} {e : β} {u v : α}
    (hu : G.Inc e u) (hv : G.Inc e v) (huv : u ≠ v) : G.IsLink e u v := by
  rcases hu with ⟨x, hux⟩
  rcases hv with ⟨y, hvy⟩
  rcases G.eq_or_eq_of_isLink_of_isLink hvy hux.symm with rfl | rfl
  · exact hux
  · exact (huv rfl).elim
theorem skeleton_reachable_of_reflTransGen_adj {H : Graph α β}
    (hVH : V(H).Finite) (hEH : E(H).Finite) {u v : α}
    (h : Relation.ReflTransGen H.Adj u v) :
    (Hypergraph.ofGraph H hVH hEH).skeleton.Reachable u v := by
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail b c _ hadj ih =>
    by_cases hbc : b = c
    · subst hbc; exact ih
    · rcases hadj with ⟨e, hlink⟩
      have hadj_skel : (Hypergraph.ofGraph H hVH hEH).skeleton.Adj b c :=
        ⟨hbc, e, ⟨c, hlink⟩, ⟨b, hlink.symm⟩⟩
      exact ih.trans hadj_skel.reachable
theorem exists_graphWalk_of_skeleton_walk {H : Graph α β} (hVH : V(H).Finite) (hEH : E(H).Finite)
    {u v : α} (hu : u ∈ V(H)) (w : (Hypergraph.ofGraph H hVH hEH).skeleton.Walk u v) :
    ∃ W : GraphWalk H u v, W.support = w.support := by
  induction w with
  | nil => exact ⟨GraphWalk.nil hu, rfl⟩
  | @cons a b c hadj rest ih =>
    rcases hadj with ⟨hab, e, ha_inc, hb_inc⟩
    have hlink : H.IsLink e a b := isLink_of_inc_of_inc_of_ne ha_inc hb_inc hab
    obtain ⟨W_rest, hsupp⟩ := ih hlink.right_mem
    refine ⟨GraphWalk.cons hlink W_rest, ?_⟩
    change a :: W_rest.support = a :: rest.support
    rw [hsupp]
private theorem exists_graphWalk_in_sub {G P : Graph α β} {u v : α} (W : GraphWalk G u v)
    (hVP : ∀ x ∈ W.support, x ∈ V(P))
    (hlinkP : ∀ {e x y}, e ∈ W.edges → x ∈ W.support → y ∈ W.support →
      G.IsLink e x y → P.IsLink e x y) :
    ∃ W_P : GraphWalk P u v, W_P.support = W.support ∧ W_P.edges = W.edges := by
  induction W with
  | @nil a ha =>
    refine ⟨GraphWalk.nil (hVP a (by simp [GraphWalk.support])), rfl, rfl⟩
  | @cons a b c e hlink rest ih =>
    have hVP_rest : ∀ x ∈ rest.support, x ∈ V(P) := fun x hx =>
      hVP x (by simp [GraphWalk.support, hx])
    have hlinkP_rest : ∀ {e' x y}, e' ∈ rest.edges → x ∈ rest.support → y ∈ rest.support →
        G.IsLink e' x y → P.IsLink e' x y := fun he' hx hy hl =>
      hlinkP (by simp [GraphWalk.edges, he']) (by simp [GraphWalk.support, hx])
        (by simp [GraphWalk.support, hy]) hl
    obtain ⟨W_rest, hsupp, hedges⟩ := ih hVP_rest hlinkP_rest
    have ha_supp : a ∈ (GraphWalk.cons hlink rest).support := by simp [GraphWalk.support]
    have hb_supp : b ∈ (GraphWalk.cons hlink rest).support := by
      cases rest <;> simp [GraphWalk.support]
    have he_edges : e ∈ (GraphWalk.cons hlink rest).edges := by simp [GraphWalk.edges]
    have hlink_P : P.IsLink e a b := hlinkP he_edges ha_supp hb_supp hlink
    refine ⟨GraphWalk.cons hlink_P W_rest, ?_, ?_⟩
    · simp [GraphWalk.support, hsupp]
    · simp [GraphWalk.edges, hedges]
private theorem graphWalk_support_subset_vertexSet {G : Graph α β} {u v : α}
    (W : GraphWalk G u v) : ∀ x ∈ W.support, x ∈ V(G) := by
  induction W with
  | nil hv =>
    intro x hx
    simp only [GraphWalk.support, List.mem_singleton] at hx
    exact hx ▸ hv
  | cons hlink _ ih =>
    intro x hx
    simp only [GraphWalk.support, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hlink.left_mem
    · exact ih x hx
private theorem exists_isLink_of_mem_graphWalk_edges {G : Graph α β} {u v : α}
    (W : GraphWalk G u v) {e : β} (he : e ∈ W.edges) :
    ∃ x y, G.IsLink e x y ∧ x ∈ W.support ∧ y ∈ W.support := by
  induction W with
  | nil _ => simp [GraphWalk.edges] at he
  | @cons a b c e' hlink rest ih =>
    simp only [GraphWalk.edges, List.mem_cons] at he
    rcases he with rfl | he
    · refine ⟨a, b, hlink, by simp [GraphWalk.support], ?_⟩
      cases rest <;> simp [GraphWalk.support]
    · obtain ⟨x, y, hl, hx, hy⟩ := ih he
      exact ⟨x, y, hl, by simp [GraphWalk.support, hx], by simp [GraphWalk.support, hy]⟩
theorem exists_isGraphPathWithEnds_of_skeleton_isPath {G : Graph α β}
    (hV : V(G).Finite) (hE : E(G).Finite) {a b : α} (ha : a ∈ V(G))
    (w : (Hypergraph.ofGraph G hV hE).skeleton.Walk a b) (hw : w.IsPath) :
    ∃ P : Graph α β, IsGraphPathWithEnds G P a b ∧ V(P) = {x | x ∈ w.support} := by
  obtain ⟨W, hsupp⟩ := exists_graphWalk_of_skeleton_walk hV hE ha w
  let P : Graph α β := (G.induce {x | x ∈ W.support}).restrict {e | e ∈ W.edges}
  have hP_le : P ≤ G := restrict_le.trans (G.induce_le (graphWalk_support_subset_vertexSet W))
  obtain ⟨W_P, hsupp_P, hedges_P⟩ := exists_graphWalk_in_sub (P := P) W
    (fun x hx => hx)
    (fun he hx hy hlink => ⟨he, hlink, hx, hy⟩)
  refine ⟨P, ⟨hP_le, W_P, ?_, ?_, ?_⟩, ?_⟩
  · unfold GraphWalk.IsSimple
    rw [hsupp_P, hsupp]
    exact hw.support_nodup
  · change {x | x ∈ W.support} = {x | x ∈ W_P.support}
    rw [hsupp_P]
  · ext e
    simp only [P, edgeSet_restrict, mem_inter_iff, edgeSet_induce, Set.mem_ofPred_eq, hedges_P]
    exact ⟨fun h => h.2, fun he => ⟨exists_isLink_of_mem_graphWalk_edges W he, he⟩⟩
  · change {x | x ∈ W.support} = {x | x ∈ w.support}
    rw [hsupp]
@[simp]
theorem vertexSet_completeGraph_ncard (p : ℕ) : V(completeGraph p).ncard = p := by
  change (Set.univ : Set (Fin p)).ncard = p
  simp
end GraphMinor.GM16
end
section
namespace GraphMinor.GM09
open Set Graph Surface

variable {α : Type} {β : Type}
theorem IsGraphPathWithEnds.exists_last_hit {G P : Graph α β} {u v : α}
    (hP : IsGraphPathWithEnds G P u v) {S : Set α} (hne : (V(P) ∩ S).Nonempty) :
    ∃ z ∈ V(P) ∩ S, ∃ P₂ : Graph α β,
      P₂ ≤ P ∧ IsGraphPathWithEnds P P₂ z v ∧ V(P₂) ∩ S = {z} ∧ (u ∈ V(P₂) → z = u) := by
  classical
  have hind : ∀ (n : ℕ) {a : α} {Q : Graph α β},
      Q ≤ P → IsGraphPathWithEnds P Q a v → V(Q).ncard = n → (V(Q) ∩ S).Nonempty →
      ∃ z ∈ V(Q) ∩ S, ∃ Q₂ : Graph α β,
        Q₂ ≤ Q ∧ IsGraphPathWithEnds Q Q₂ z v ∧ V(Q₂) ∩ S = {z} ∧ (a ∈ V(Q₂) → z = a) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a Q hQP hQ hcard ⟨w, hwQ, hwS⟩
      by_cases hhit : ∃ w' ∈ V(Q) ∩ S, w' ≠ a
      · obtain ⟨w', ⟨hw'Q, hw'S⟩, hw'a⟩ := hhit
        obtain ⟨Q₁, Q₂, _, hQ₂Q, hQ₁, hQ₂, _, hinter, _⟩ := hQ.exists_split_at hw'Q
        have ha_not_Q₂ : a ∉ V(Q₂) := by
          intro haQ₂
          have : a ∈ V(Q₁) ∩ V(Q₂) := ⟨hQ₁.left_mem, haQ₂⟩
          rw [hinter, mem_singleton_iff] at this
          exact hw'a this.symm
        have hlt : V(Q₂).ncard < n := by
          rw [← hcard]
          exact ncard_lt_ncard ⟨hQ₂Q.vertexSet_mono, fun h => ha_not_Q₂ (h hQ.left_mem)⟩
            hQ.vertexSet_finite
        obtain ⟨z, ⟨hzQ₂, hzS⟩, R₂, hR₂Q₂, hR₂, hR₂S, _⟩ :=
          ih V(Q₂).ncard hlt (hQ₂Q.trans hQP) (hQ₂.mono hQP) rfl ⟨w', hQ₂.left_mem, hw'S⟩
        exact ⟨z, ⟨hQ₂Q.vertexSet_mono hzQ₂, hzS⟩, R₂, hR₂Q₂.trans hQ₂Q, hR₂.mono hQ₂Q, hR₂S,
          fun haR₂ => (ha_not_Q₂ (hR₂Q₂.vertexSet_mono haR₂)).elim⟩
      · have haS : a ∈ S := by
          by_contra ha_not_S
          exact hhit ⟨w, ⟨hwQ, hwS⟩, fun h => ha_not_S (h ▸ hwS)⟩
        refine ⟨a, ⟨hQ.left_mem, haS⟩, Q, le_rfl, hQ.of_le le_rfl, ?_, fun _ => rfl⟩
        ext x
        simp only [mem_inter_iff, mem_singleton_iff]
        exact ⟨fun ⟨hxQ, hxS⟩ => by_contra fun hne => hhit ⟨x, ⟨hxQ, hxS⟩, hne⟩,
          fun h => h ▸ ⟨hQ.left_mem, haS⟩⟩
  exact hind V(P).ncard le_rfl (hP.of_le le_rfl) rfl hne
theorem IsGraphPathWithEnds.exists_first_hit {G P : Graph α β} {u v : α}
    (hP : IsGraphPathWithEnds G P u v) {S : Set α} (hne : (V(P) ∩ S).Nonempty) :
    ∃ z ∈ V(P) ∩ S, ∃ P₁ : Graph α β,
      P₁ ≤ P ∧ IsGraphPathWithEnds P P₁ u z ∧ V(P₁) ∩ S = {z} ∧ (v ∈ V(P₁) → z = v) := by
  obtain ⟨z, hz, P₁, hP₁, hpath₁, hS, hv⟩ := hP.symm.exists_last_hit hne
  exact ⟨z, hz, P₁, hP₁, hpath₁.symm, hS, hv⟩
end GraphMinor.GM09
end
section
namespace GraphMinor.GM09
open Set Graph GraphMinor GraphMinor.Surface

variable {α : Type} {β : Type}
private theorem walk_not_isLoopAt_of_isSimple {G : Graph α β} {a b : α}
    {W : GraphWalk G a b} (hW : W.IsSimple) {e : β} (he : e ∈ W.edges) (z : α) :
    ¬ G.IsLink e z z := by
  induction W with
  | nil _ => simp [GraphWalk.edges] at he
  | @cons u w _ f hfu W' ih =>
    have hnodup : (u :: W'.support).Nodup := hW
    have hu_not_in : u ∉ W'.support := (List.nodup_cons.mp hnodup).1
    have hW'_simple : W'.IsSimple := (List.nodup_cons.mp hnodup).2
    simp only [GraphWalk.edges, List.mem_cons] at he
    rcases he with rfl | he'
    · intro hloop
      have huz : u = z := (hfu.left_eq_or_eq hloop).elim id id
      have hwz : w = z := (hfu.symm.left_eq_or_eq hloop).elim id id
      exact hu_not_in (huz.trans hwz.symm ▸ W'.start_mem_support)
    · exact ih hW'_simple he'
theorem IsGraphPathWithEnds.not_isLoopAt {G R : Graph α β} {a b : α}
    (hR : IsGraphPathWithEnds G R a b) {e : β} (he : e ∈ E(R)) (z : α) :
    ¬ G.IsLink e z z := by
  rcases hR with ⟨hRG, W, hW, _, hER⟩
  rw [hER, mem_ofPred_eq] at he
  intro hloop
  exact walk_not_isLoopAt_of_isSimple hW he z ((hRG.isLink_iff (hER ▸ he)).mpr hloop)
theorem disjoint_edgeSet_of_inter_singleton {G R P : Graph α β} {a b z : α}
    (hR : IsGraphPathWithEnds G R a b) (hPG : P ≤ G)
    (hinter : V(R) ∩ V(P) ⊆ {z}) :
    Disjoint E(R) E(P) := by
  rw [disjoint_left]
  intro e heR heP
  obtain ⟨x, y, hxyR⟩ := R.exists_isLink_of_mem_edgeSet heR
  have hxyG : G.IsLink e x y := hxyR.mono hR.le
  have hxyP : P.IsLink e x y := (hPG.isLink_iff heP).mpr hxyG
  have hxz : x = z := mem_singleton_iff.mp (hinter ⟨hxyR.left_mem, hxyP.left_mem⟩)
  have hyz : y = z := mem_singleton_iff.mp (hinter ⟨hxyR.right_mem, hxyP.right_mem⟩)
  rw [hxz, hyz] at hxyG
  exact hR.not_isLoopAt heR z hxyG
end GraphMinor.GM09
end
section
namespace GraphMinor.GM12
open Set Topology Surface GM11 GM14 GraphMinor.Hypergraph

variable {S : Type} [TopologicalSpace S] [T1Space S]
omit [T1Space S] in
theorem closed_walk_length_eq_two_mul {H K : Drawing S}
    (hP : (PaintingOrDrawing.drawing H).IsPreRadialDrawing K) {u : S}
    (W : GraphWalk K.toGraph u u) :
    by classical exact W.length = 2 * (W.support.tail.countP (· ∈ H.V)) := by
  classical
  have hb₁ : ∀ e x y, K.toGraph.IsLink e x y → (x ∈ H.V ↔ y ∉ H.V) :=
    bipartite_of_preRadial hP
  have hb₂ : ∀ e x y, K.toGraph.IsLink e x y → (x ∈ H.Vᶜ ↔ y ∉ H.Vᶜ) := by
    intro e x y hl
    simp only [mem_compl_iff, not_not]
    exact ⟨fun hx => not_not.mp ((hb₁ e x y hl).not.mp hx),
      fun hy hx => (hb₁ e x y hl).mp hx hy⟩
  have hle₁ := two_mul_count_le H.V hb₁ W
  have hle₂ := two_mul_count_le H.Vᶜ hb₂ W
  have hsum_list : ∀ l : List S, l.countP (· ∈ H.V) + l.countP (· ∈ H.Vᶜ) = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.countP_cons, List.countP_cons, List.length_cons, ← ih]
      by_cases hx : x ∈ H.V <;> (simp [hx]; omega)
  have hsum : W.support.tail.countP (· ∈ H.V) + W.support.tail.countP (· ∈ H.Vᶜ) = W.length := by
    rw [hsum_list, List.length_tail, length_support]
    rfl
  omega
omit [T1Space S] in
theorem circuit_length_eq_two_mul_ncard {H K D : Drawing S}
    (hP : (PaintingOrDrawing.drawing H).IsPreRadialDrawing K)
    (hD : D.IsCircuit) (hDs : D.IsSubdrawing K) :
    D.length = 2 * (D.V ∩ H.V).ncard ∧ (D.V ∩ H.V).Nonempty := by
  classical
  obtain ⟨u, W_D, ⟨hnd, hed⟩, hpos, hDV, hDE⟩ := hD
  obtain ⟨W, hs, he⟩ := hDs.exists_walk_up W_D
  have hDlen : D.length = W.length := by
    rw [Drawing.length, hDE, ← he]
    have h : {e | e ∈ W.edges} = (W.edges.toFinset : Set (Set S)) := by ext; simp
    rw [h, ncard_coe_finset, List.toFinset_card_of_nodup (he ▸ hed)]
    rfl
  have heven := closed_walk_length_eq_two_mul hP W
  have htail_mem : ∀ x, x ∈ W.support.tail ↔ x ∈ D.V := by
    intro x
    rw [hDV, hs, mem_ofPred_eq]
    cases W_D with
    | nil _ => exact absurd hpos (Nat.lt_irrefl 0)
    | cons _ r =>
      change x ∈ r.support ↔ x ∈ _ :: r.support
      constructor
      · exact fun hx => List.mem_cons_of_mem _ hx
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact r.end_mem_support
        · exact hx
  have hset_eq : ((W.support.tail.filter (· ∈ H.V)).toFinset : Set S) = D.V ∩ H.V := by
    ext x
    simp [htail_mem]
  have hcard : W.support.tail.countP (· ∈ H.V) = (D.V ∩ H.V).ncard := by
    rw [← hset_eq, ncard_coe_finset,
      List.toFinset_card_of_nodup ((hs ▸ hnd).filter _), List.countP_eq_length_filter]
  have hlen_eq : D.length = 2 * (D.V ∩ H.V).ncard := by
    rw [hDlen, heven, hcard]
  refine ⟨hlen_eq, ?_⟩
  have hWlen : W.length = W_D.length := by
    change W.edges.length = W_D.edges.length
    rw [he]
  have hpos' : 0 < (D.V ∩ H.V).ncard := by omega
  exact (ncard_pos (D.finite_V.subset inter_subset_left)).mp hpos'
end GraphMinor.GM12
end
section
namespace GraphMinor.GM16
open Set Function Topology
open Graph SimpleGraph GraphMinor.Hypergraph
open GraphMinor.Surface GraphMinor.GM09 GraphMinor.GM10 GraphMinor.GM11
  GraphMinor.GM14 GraphMinor.GM15

variable {α : Type} {β : Type}
def IsObtainedByAddingHandleOrCrosscap
    (S : Type) [TopologicalSpace S] (S' : Type) [TopologicalSpace S'] : Prop :=
  IsObtainedByAddingHandle S S' ∨ IsObtainedByAddingCrosscap S S'
def GM16Theorem41Statement : Prop :=
  ∀ {S : Type} [TopologicalSpace S] [T2Space S],
    IsClosedSurface S → ConnectedSpace S →
    ∀ p φ : ℕ, 1 ≤ φ →
      ∃ κ ρ ζ θ : ℕ, 1 ≤ θ ∧
        ∀ {α : Type} {β : Type} (G : Graph α β) (θ_star θ_span : ℕ)
          (T_star : Set (Hypergraph α β × Hypergraph α β))
          (H : Drawing S) (η : SpanEmbedding H G)
          (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
          (hT : IsGraphTangle G θ_star T_star),
          θ ≤ θ_span → IsSigmaSpan G H η θ_star θ_span T_star T →
          (∃ (S' : Type) (_ : TopologicalSpace S') (_ : T2Space S')
            (H' : Drawing S') (η' : SpanEmbedding H' G) (θ_span' : ℕ)
            (T' : Set (Hypergraph S' (Set S') × Hypergraph S' (Set S'))),
            IsClosedSurface S' ∧ ConnectedSpace S' ∧
            IsObtainedByAddingHandleOrCrosscap S S' ∧
            φ ≤ θ_span' ∧ IsSigmaSpan G H' η' θ_star θ_span' T_star T') ∨
          (∃ (Z : Set α) (S_seg : Set (Society α β))
            (α_disc : Society α β → Set S) (α_pt : α → S),
            Z ⊆ V(G) ∧ Z.ncard ≤ ζ ∧ Z.ncard < θ_star ∧
            IsCentralSegregation (deleteVertices G Z)
              (deleteGraphVerticesTangle G hT.finite_V hT.finite_E Z T_star θ_star) S_seg ∧
            IsSegregationOfType (deleteVertices G Z) ρ κ S_seg ∧
            IsProperArrangement S_seg α_disc α_pt) ∨
          ControlsMinor G (completeGraph p) T_star
theorem IsRhoVortex.mono {S : Society α β} {ρ₁ ρ₂ : ℕ} (h : IsRhoVortex S ρ₁) (hle : ρ₁ ≤ ρ₂) :
    IsRhoVortex S ρ₂ := by
  intro u hu v hv huv ⟨P, hdisj, hends⟩
  refine h u hu v hv huv ⟨fun i => P ⟨i.1, by omega⟩, ?_, fun i => hends ⟨i.1, by omega⟩⟩
  intro i j hij
  exact hdisj (fun h_eq => hij (Fin.ext (Fin.mk.inj h_eq)))
theorem IsSegregationOfType.mono {G : Graph α β} {ρ₁ κ₁ ρ₂ κ₂ : ℕ}
    {S_seg : Set (Society α β)} (h : IsSegregationOfType G ρ₁ κ₁ S_seg)
    (hρ : ρ₁ ≤ ρ₂) (hκ : κ₁ ≤ κ₂) :
    IsSegregationOfType G ρ₂ κ₂ S_seg where
  isSegregation := h.isSegregation
  vortex_count_le := h.vortex_count_le.trans hκ
  is_rho_vortex _ hS h3 := (h.is_rho_vortex hS h3).mono hρ
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set GraphMinor.Surface GraphMinor.GM11 GraphMinor.GM14

variable {S : Type} [TopologicalSpace S] [T2Space S]
theorem exists_tangleMetric (hS : IsClosedSurface S) {H : Drawing S} {θ : ℕ}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    (hT : IsRespectfulDrawingTangle H θ T) :
    ∃ d, HasTangleMetric H θ T d := by
  classical
  obtain ⟨K, hK⟩ := exists_radialDrawing hS hT.1
  have hdisc : ∀ C : Drawing S, C.IsCircuit → C.IsSubdrawing K → C.length < 2 * θ →
      ∃ Δ : Set S, IsClosedDisc Δ ∧ subBd Δ = C.U ∧
        ((PaintingOrDrawing.drawing H).inter Δ,
          (PaintingOrDrawing.drawing H).interOutside Δ) ∈ T := by
    intro C hC hCK hlen
    have hnormal : (PaintingOrDrawing.drawing H).IsNormal C.U := by
      intro x hx
      exact hK.2.1.1 ▸ ⟨hx.2, hCK.U_subset hx.1⟩
    have hinter : C.U ∩ H.V = C.V ∩ H.V := by
      ext x
      constructor
      · rintro ⟨hx, hxH⟩
        rw [C.U_eq] at hx
        rcases hx with hx | hx
        · exact ⟨hx, hxH⟩
        · obtain ⟨e, heC, hxe⟩ := mem_iUnion₂.mp hx
          have hxK := hK.2.1.2.1 hxH
          have hxC : x ∈ closure e ∩ C.V := by
            rw [hCK.closure_inter_V heC]
            exact ⟨hxe, hxK⟩
          exact ⟨hxC.2, hxH⟩
      · exact fun hx => ⟨C.V_subset_U hx.1, hx.2⟩
    have hcount := (GM12.circuit_length_eq_two_mul_ncard hK.2.1 hC hCK).1
    have hsmall : (C.U ∩ H.V).ncard < θ := by
      rw [hinter]
      omega
    exact hT.2.2.2 C.U (IsCircuit.isOArc_U hC) hnormal hsmall
  let ins : Drawing S → Set S := fun C =>
    if hc : C.IsCircuit ∧ C.IsSubdrawing K ∧ C.length < 2 * θ then
      (hdisc C hc.1 hc.2.1 hc.2.2).choose else ∅
  have hins : IsDerivedSlope (PaintingOrDrawing.drawing H) K θ T ins := by
    intro C hC hCK hlen
    dsimp only [ins]
    rw [dif_pos ⟨hC, hCK, hlen⟩]
    exact (hdisc C hC hCK hlen).choose_spec
  exact ⟨tangleMetric H K ins θ, hT, K, ins, hK, hins,
    fun _ _ _ _ => rfl⟩
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set Function Topology
open Graph SimpleGraph GraphMinor.Hypergraph
open GraphMinor.Surface GraphMinor.GM09 GraphMinor.GM10 GraphMinor.GM11
  GraphMinor.GM14 GraphMinor.GM15

variable {S : Type} [TopologicalSpace S] [T2Space S] {α : Type} {β : Type}
omit [T2Space S] in
theorem IsHorn.mono {G : Graph α β} {H : Drawing S} {η : SpanEmbedding H G}
    {d : Set S → Set S → ℕ} {v : α} {θ₁ σ₁ θ₂ σ₂ : ℕ}
    {P : Fin σ₁ → Graph α β} {u : Fin σ₁ → S}
    (h : IsHorn G H η d v θ₁ σ₁ P u) (hθ : θ₂ ≤ θ₁) (hσ : σ₂ ≤ σ₁) :
    IsHorn G H η d v θ₂ σ₂ (fun i => P ⟨i.1, by omega⟩) (fun i => u ⟨i.1, by omega⟩) := by
  rcases h with ⟨hv, hu, hP, hinter_H, hinter_P, hdist⟩
  refine ⟨hv, fun i => hu ⟨i.1, by omega⟩, fun i => hP ⟨i.1, by omega⟩,
    fun i => hinter_H ⟨i.1, by omega⟩, ?_, ?_⟩
  · intro i j hij
    exact hinter_P ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ (fun h_eq => hij (Fin.ext (Fin.mk.inj h_eq)))
  · intro i j hij
    exact hθ.trans (hdist ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
      (fun h_eq => hij (Fin.ext (Fin.mk.inj h_eq))))
theorem IsAnimal.mono {G : Graph α β}
    {T_star : Set (Hypergraph α β × Hypergraph α β)} {θ_star : ℕ}
    {H : Drawing S} {η : SpanEmbedding H G} {θ_span : ℕ}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ} {X : Set α} {Y : Set S}
    {χ δ θ₁ σ₁ θ₂ σ₂ : ℕ}
    (h : IsAnimal G T_star θ_star H η θ_span T d X Y χ δ θ₁ σ₁)
    (hθ₂_pos : 1 ≤ θ₂) (hθ : θ₂ ≤ θ₁) (hσ : σ₂ ≤ σ₁) :
    IsAnimal G T_star θ_star H η θ_span T d X Y χ δ θ₂ σ₂ := by
  rcases h with ⟨_, hθ₁_span, hSpan, hMet, hX_sub, hX_card, hY_sub, hY_card, hHorns, hHairs, hY_dist⟩
  refine ⟨hθ₂_pos, hθ.trans hθ₁_span, hSpan, hMet, hX_sub, hX_card, hY_sub, hY_card, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨P, u, hHorn⟩ := hHorns v hv
    exact ⟨_, _, hHorn.mono hθ hσ⟩
  · intro u hu
    obtain ⟨v, P, hv, huv, hP, hdisj, hd⟩ := hHairs u hu
    exact ⟨v, P, hv, huv, hP, hdisj, hθ.trans hd⟩
  · intro u₁ hu₁ u₂ hu₂ hne
    exact hθ.trans (hY_dist u₁ hu₁ u₂ hu₂ hne)
theorem HasAnimal.mono {G : Graph α β}
    {T_star : Set (Hypergraph α β × Hypergraph α β)} {θ_star : ℕ}
    {χ δ θ₁ σ₁ θ₂ σ₂ : ℕ}
    (h : HasAnimal S G T_star θ_star χ δ θ₁ σ₁)
    (hθ₂_pos : 1 ≤ θ₂) (hθ : θ₂ ≤ θ₁) (hσ : σ₂ ≤ σ₁) :
    HasAnimal S G T_star θ_star χ δ θ₂ σ₂ := by
  obtain ⟨H, η, θ_span, T, d, X, Y, hAnim⟩ := h
  exact ⟨H, η, θ_span, T, d, X, Y, hAnim.mono hθ₂_pos hθ hσ⟩
theorem hasHairlessAnimal_zero_of_isSigmaSpan {G : Graph α β}
    {T_star : Set (Hypergraph α β × Hypergraph α β)} {θ_star θ_span θ σ : ℕ}
    {H : Drawing S} {η : SpanEmbedding H G}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ}
    (hθ_pos : 1 ≤ θ) (hθ_le : θ ≤ θ_span)
    (hSpan : IsSigmaSpan G H η θ_star θ_span T_star T)
    (hMet : HasTangleMetric H θ_span T d) :
    HasHairlessAnimal S G T_star θ_star 0 θ σ := by
  refine ⟨H, η, θ_span, T, d, ∅, ∅, hθ_pos, hθ_le, hSpan, hMet,
    empty_subset _, ncard_empty α, empty_subset _, ncard_empty S, ?_, ?_, ?_⟩
  · intro _ hv; exact False.elim hv
  · intro _ hu; exact False.elim hu
  · intro _ hu₁; exact False.elim hu₁
def GM16Theorem51Statement : Prop :=
  ∀ {S : Type} [TopologicalSpace S] [T2Space S],
    IsClosedSurface S → ConnectedSpace S →
    ∀ p τ χ φ ψ : ℕ, 1 ≤ φ → 1 ≤ ψ →
      ∃ σ κ ρ ζ θ : ℕ, 1 ≤ θ ∧
        ∀ {α : Type} {β : Type} (G : Graph α β) (θ_star : ℕ)
          (T_star : Set (Hypergraph α β × Hypergraph α β))
          (hT : IsGraphTangle G θ_star T_star),
          HasHairlessAnimal S G T_star θ_star χ θ σ →
          (∃ (S' : Type) (_ : TopologicalSpace S') (_ : T2Space S')
            (H' : Drawing S') (η' : SpanEmbedding H' G) (θ_span' : ℕ)
            (T' : Set (Hypergraph S' (Set S') × Hypergraph S' (Set S'))),
            IsClosedSurface S' ∧ ConnectedSpace S' ∧
            IsObtainedByAddingHandleOrCrosscap S S' ∧
            φ ≤ θ_span' ∧ IsSigmaSpan G H' η' θ_star θ_span' T_star T') ∨
          HasHairlessAnimal S G T_star θ_star (χ + 1) ψ τ ∨
          (∃ (Z : Set α) (S_seg : Set (Society α β))
            (α_disc : Society α β → Set S) (α_pt : α → S),
            Z ⊆ V(G) ∧ Z.ncard ≤ ζ ∧ Z.ncard < θ_star ∧
            IsCentralSegregation (deleteVertices G Z)
              (deleteGraphVerticesTangle G hT.finite_V hT.finite_E Z T_star θ_star) S_seg ∧
            IsSegregationOfType (deleteVertices G Z) ρ κ S_seg ∧
            IsProperArrangement S_seg α_disc α_pt) ∨
          ControlsMinor G (completeGraph p) T_star
def GM16Theorem52Statement : Prop :=
  ∀ {S : Type} [TopologicalSpace S] [T2Space S],
    IsClosedSurface S → ConnectedSpace S →
    ∀ p : ℕ, ∃ θ : ℕ, 1 ≤ θ ∧
      let μ := p * (p - 1) / 2
      ∀ {α : Type} {β : Type} (G : Graph α β) (θ_star θ_span : ℕ)
        (T_star : Set (Hypergraph α β × Hypergraph α β))
        (H : Drawing S) (η : SpanEmbedding H G)
        (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
        (d : Set S → Set S → ℕ)
        (s t : Fin μ → S) (Q : Fin μ → Graph α β),
        IsSigmaSpan G H η θ_star θ_span T_star T →
        HasTangleMetric H θ_span T d →
        θ ≤ θ_span →
        (∀ i : Fin μ, s i ∈ H.V ∧ t i ∈ H.V ∧ s i ≠ t i) →
        Injective s → Injective t → Disjoint (range s) (range t) →
        (∀ u ∈ range s ∪ range t, ∀ v ∈ range s ∪ range t, u ≠ v → θ ≤ d {u} {v}) →
        (∀ i : Fin μ, IsHPathWithEnds G η.imageGraph (Q i) (η.vMap (s i)) (η.vMap (t i))) →
        Pairwise (fun i j => Disjoint V(Q i) V(Q j)) →
        ControlsMinor G (completeGraph p) T_star
def GM16Theorem53Statement : Prop :=
  ∀ {α : Type} {β : Type} (G : Graph α β) (Y : Set α) (μ τ : ℕ),
    V(G).Finite → E(G).Finite → Y ⊆ V(G) →
    (∀ y ∈ Y, ∃ y' ∈ Y, y' ≠ y ∧ Relation.ReflTransGen G.Adj y y') →
    τ * (μ - 1) < Y.ncard →
    (∃ (P : Fin μ → Graph α β) (s t : Fin μ → α),
      Pairwise (fun i j => Disjoint V(P i) V(P j)) ∧
      ∀ i : Fin μ, s i ∈ Y ∧ t i ∈ Y ∧ s i ≠ t i ∧
        IsGraphPathWithEnds G (P i) (s i) (t i) ∧
        V(P i) ∩ Y = {s i, t i}) ∨
    (∃ (v : α) (P : Fin τ → Graph α β) (u : Fin τ → α),
      v ∈ V(G) ∧
      (∀ i j : Fin τ, i ≠ j → V(P i) ∩ V(P j) = {v} ∧ Disjoint E(P i) E(P j)) ∧
      ∀ i : Fin τ, u i ∈ Y ∧ u i ≠ v ∧
        IsGraphPathWithEnds G (P i) v (u i) ∧
        V(P i) ∩ Y ⊆ {v, u i})
def GM16Theorem54Statement : Prop :=
  ∀ {α : Type} {β : Type} (G : Graph α β) (v : α) (n m : ℕ)
    (P : Fin n → Graph α β) (u : Fin n → α)
    (Q : Fin m → Graph α β) (s t : Fin m → α),
    V(G).Finite → E(G).Finite → v ∈ V(G) →
    (∀ i : Fin n, u i ≠ v ∧ IsGraphPathWithEnds G (P i) v (u i)) →
    (∀ i j : Fin n, i ≠ j → V(P i) ∩ V(P j) = {v} ∧ Disjoint E(P i) E(P j)) →
    (∀ j : Fin m, v ∉ V(Q j) ∧ IsGraphPathWithEnds G (Q j) (s j) (t j)) →
    (∀ j : Fin m, s j ≠ t j) →
    Pairwise (fun i j => Disjoint V(Q i) V(Q j)) →
    5 * m + 2 ≤ n →
    let Z := range u ∪ range s ∪ range t
    ∃ (R : Fin (m + 1) → Graph α β) (a b : Fin (m + 1) → α),
      Pairwise (fun i j => Disjoint V(R i) V(R j)) ∧
      ∀ i : Fin (m + 1), a i ∈ Z ∧ b i ∈ Z ∧ a i ≠ b i ∧
        IsGraphPathWithEnds G (R i) (a i) (b i)
def GM16Theorem55Statement : Prop :=
  ∀ {S : Type} [TopologicalSpace S] [T2Space S],
    IsClosedSurface S → ConnectedSpace S →
    ∀ p : ℕ, ∃ θ : ℕ, 1 ≤ θ ∧
      ∀ {α : Type} {β : Type} (G : Graph α β) (θ_star : ℕ)
        (T_star : Set (Hypergraph α β × Hypergraph α β)),
        IsGraphTangle G θ_star T_star →
        HasHairlessAnimal S G T_star θ_star (p * (p - 1) / 2) θ (4 * p * (p - 1)) →
        ControlsMinor G (completeGraph p) T_star
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set Function Topology
open Graph SimpleGraph GraphMinor.Hypergraph
open GraphMinor.Surface GraphMinor.GM09 GraphMinor.GM10 GraphMinor.GM11
  GraphMinor.GM14 GraphMinor.GM15

variable {S : Type} [TopologicalSpace S] [T2Space S] {α : Type} {β : Type}
def GM16Theorem61Statement : Prop :=
  ∀ {S : Type} [TopologicalSpace S] [T2Space S],
    IsClosedSurface S → ConnectedSpace S →
    ∀ p τ χ δ φ ψ : ℕ, 1 ≤ φ → 1 ≤ ψ →
      ∃ σ κ ρ ζ θ : ℕ, 1 ≤ θ ∧
        ∀ {α : Type} {β : Type} (G : Graph α β) (θ_star : ℕ)
          (T_star : Set (Hypergraph α β × Hypergraph α β))
          (hT : IsGraphTangle G θ_star T_star),
          HasAnimal S G T_star θ_star χ δ θ σ →
          (∃ (S' : Type) (_ : TopologicalSpace S') (_ : T2Space S')
            (H' : Drawing S') (η' : SpanEmbedding H' G) (θ_span' : ℕ)
            (T' : Set (Hypergraph S' (Set S') × Hypergraph S' (Set S'))),
            IsClosedSurface S' ∧ ConnectedSpace S' ∧
            IsObtainedByAddingHandleOrCrosscap S S' ∧
            φ ≤ θ_span' ∧ IsSigmaSpan G H' η' θ_star θ_span' T_star T') ∨
          HasAnimal S G T_star θ_star χ (δ + 1) ψ τ ∨
          (∃ (Z : Set α) (S_seg : Set (Society α β))
            (α_disc : Society α β → Set S) (α_pt : α → S),
            Z ⊆ V(G) ∧ Z.ncard ≤ ζ ∧ Z.ncard < θ_star ∧
            IsCentralSegregation (deleteVertices G Z)
              (deleteGraphVerticesTangle G hT.finite_V hT.finite_E Z T_star θ_star) S_seg ∧
            IsSegregationOfType (deleteVertices G Z) ρ κ S_seg ∧
            IsProperArrangement S_seg α_disc α_pt) ∨
          ControlsMinor G (completeGraph p) T_star
def GM16Theorem63Statement : Prop :=
  ∀ {S : Type} [TopologicalSpace S] [T2Space S],
    IsClosedSurface S → ConnectedSpace S →
    ∀ p τ χ ψ : ℕ, 1 ≤ ψ →
      ∃ δ θ : ℕ, 1 ≤ θ ∧
        ∀ {α : Type} {β : Type} (G : Graph α β) (θ_star : ℕ)
          (T_star : Set (Hypergraph α β × Hypergraph α β)),
          IsGraphTangle G θ_star T_star →
          HasAnimal S G T_star θ_star χ δ θ (τ + 1) →
          HasHairlessAnimal S G T_star θ_star (χ + 1) ψ τ ∨
          ControlsMinor G (completeGraph p) T_star
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set Function Topology
open Graph SimpleGraph GraphMinor.Hypergraph
open GraphMinor.Surface GraphMinor.GM09 GraphMinor.GM10 GraphMinor.GM11
  GraphMinor.GM14 GraphMinor.GM15

variable {S : Type} [TopologicalSpace S] [T2Space S] {α : Type} {β : Type}
theorem isGraph_ofGraph (G : Graph α β) (hV : V(G).Finite) (hE : E(G).Finite) :
    (Hypergraph.ofGraph G hV hE).IsGraph := by
  intro e he
  change e ∈ E(G) at he
  rw [G.edge_mem_iff_exists_isLink] at he
  obtain ⟨x, y, hlink⟩ := he
  have hne : ((Hypergraph.ofGraph G hV hE).ends e).Nonempty := ⟨x, ⟨y, hlink⟩⟩
  refine ⟨hne, ?_⟩
  have hsub : (Hypergraph.ofGraph G hV hE).ends e ⊆ {x, y} := by
    intro a ⟨z, haz⟩
    rcases G.eq_or_eq_of_isLink_of_isLink haz hlink with rfl | rfl
    · exact mem_insert a {y}
    · exact mem_insert_of_mem x (mem_singleton a)
  have hle1 : ((Hypergraph.ofGraph G hV hE).ends e).ncard ≤ ({x, y} : Set α).ncard :=
    ncard_le_ncard hsub ((finite_singleton y).insert x)
  have hle2 : ({x, y} : Set α).ncard ≤ 2 := by
    have := ncard_insert_le x {y}
    rw [ncard_singleton] at this
    exact this
  exact hle1.trans hle2
theorem deleteVertices_inter_vertexSet (H : Hypergraph α β) (Z : Set α) :
    H.deleteVertices (Z ∩ H.vertexSet) = H.deleteVertices Z := by
  have h1 : H.deleteVertices (Z ∩ H.vertexSet) ≤ H := deleteVertices_le H _
  have h2 : H.deleteVertices Z ≤ H := deleteVertices_le H _
  refine eq_of_le_of_vertexSet_eq_of_edgeSet_eq h1 h2 ?_ ?_
  · ext v
    simp only [Hypergraph.deleteVertices, mem_sdiff, mem_inter_iff]
    tauto
  · ext e
    simp only [Hypergraph.deleteVertices, mem_ofPred_eq, mem_inter_iff]
    refine ⟨fun ⟨he, hno⟩ => ⟨he, fun v hvZ hinc => hno v ⟨hvZ, H.vertex_mem_of_inc hinc⟩ hinc⟩,
      fun ⟨he, hno⟩ => ⟨he, fun v ⟨hvZ, _⟩ hinc => hno v hvZ hinc⟩⟩
theorem isSeparation_deleteVertices {G_H A B : Hypergraph α β}
    (hsep : G_H.IsSeparation A B) (Z : Set α) :
    (G_H.deleteVertices Z).IsSeparation (A.deleteVertices Z) (B.deleteVertices Z) ∧
      separationOrder (A.deleteVertices Z) (B.deleteVertices Z) ≤ separationOrder A B := by
  have hA_le : A.deleteVertices Z ≤ G_H.deleteVertices Z := by
    refine ⟨sdiff_subset_sdiff hsep.left_le.vertexSet_subset Subset.rfl, ?_, ?_⟩
    · intro e ⟨heA, hno⟩
      exact ⟨hsep.left_le.edgeSet_subset heA, fun v hvZ hincG =>
        hno v hvZ ((GraphMinor.GM10.inc_iff_of_le hsep.left_le heA).mpr hincG)⟩
    · intro e ⟨heA, _⟩
      ext v
      simp only [Hypergraph.ends, mem_ofPred_eq, Hypergraph.deleteVertices]
      simp_rw [GraphMinor.GM10.inc_iff_of_le hsep.left_le heA]
  have hB_le : B.deleteVertices Z ≤ G_H.deleteVertices Z := by
    refine ⟨sdiff_subset_sdiff hsep.right_le.vertexSet_subset Subset.rfl, ?_, ?_⟩
    · intro e ⟨heB, hno⟩
      exact ⟨hsep.right_le.edgeSet_subset heB, fun v hvZ hincG =>
        hno v hvZ ((GraphMinor.GM10.inc_iff_of_le hsep.right_le heB).mpr hincG)⟩
    · intro e ⟨heB, _⟩
      ext v
      simp only [Hypergraph.ends, mem_ofPred_eq, Hypergraph.deleteVertices]
      simp_rw [GraphMinor.GM10.inc_iff_of_le hsep.right_le heB]
  constructor
  · rw [isSeparation_iff_of_le hA_le hB_le]
    refine ⟨?_, ?_, ?_⟩
    · change (A.vertexSet \ Z) ∪ (B.vertexSet \ Z) = G_H.vertexSet \ Z
      rw [← union_sdiff_distrib, hsep.vertexSet_union]
    · ext e
      simp only [Hypergraph.deleteVertices, mem_union, mem_ofPred_eq]
      constructor
      · rintro (⟨heA, hno⟩ | ⟨heB, hno⟩)
        · exact ⟨hsep.left_le.edgeSet_subset heA, fun v hvZ hincG =>
            hno v hvZ ((GraphMinor.GM10.inc_iff_of_le hsep.left_le heA).mpr hincG)⟩
        · exact ⟨hsep.right_le.edgeSet_subset heB, fun v hvZ hincG =>
            hno v hvZ ((GraphMinor.GM10.inc_iff_of_le hsep.right_le heB).mpr hincG)⟩
      · rintro ⟨heG, hno⟩
        rcases hsep.edgeSet_union.symm ▸ heG with heA | heB
        · exact Or.inl ⟨heA, fun v hvZ hincA =>
            hno v hvZ ((GraphMinor.GM10.inc_iff_of_le hsep.left_le heA).mp hincA)⟩
        · exact Or.inr ⟨heB, fun v hvZ hincB =>
            hno v hvZ ((GraphMinor.GM10.inc_iff_of_le hsep.right_le heB).mp hincB)⟩
    · ext e
      simp only [Hypergraph.deleteVertices, mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false,
        iff_false]
      rintro ⟨⟨heA, _⟩, ⟨heB, _⟩⟩
      exact hsep.notMem_edgeSet_right heA heB
  · have hsub : (A.deleteVertices Z ∩ B.deleteVertices Z).vertexSet ⊆ (A ∩ B).vertexSet := by
      intro v ⟨⟨hvA, _⟩, ⟨hvB, _⟩⟩
      exact ⟨hvA, hvB⟩
    exact ncard_le_ncard hsub (A ∩ B).vertexSet_finite
theorem ofGraph_deleteVertices_eq (G : Graph α β) (hV : V(G).Finite) (hE : E(G).Finite)
    (Z : Set α)
    (hV' : V(GM09.deleteVertices G Z).Finite := hV.subset (by simp [GM09.deleteVertices]))
    (hE' : E(GM09.deleteVertices G Z).Finite :=
      hE.subset (G.induce_le sdiff_subset).edgeSet_mono) :
    Hypergraph.ofGraph (GM09.deleteVertices G Z) hV' hE' =
      (Hypergraph.ofGraph G hV hE).deleteVertices Z := by
  have hle1 : Hypergraph.ofGraph (GM09.deleteVertices G Z) hV' hE' ≤
      Hypergraph.ofGraph G hV hE := by
    have hle_G : GM09.deleteVertices G Z ≤ G := G.induce_le sdiff_subset
    refine ⟨hle_G.vertexSet_mono, hle_G.edgeSet_mono, fun e he => ?_⟩
    ext v
    simp only [Hypergraph.ends, Hypergraph.ofGraph, GM09.deleteVertices, Graph.Inc,
      induce_isLink, mem_ofPred_eq, mem_sdiff]
    change e ∈ E(G.induce (V(G) \ Z)) at he
    rw [edgeSet_induce, mem_ofPred_eq] at he
    obtain ⟨x, y, hlink, ⟨hxG, hxZ⟩, ⟨hyG, hyZ⟩⟩ := he
    constructor
    · rintro ⟨z, hlink'⟩
      have hv : v ∈ V(G) ∧ v ∉ Z := by
        rcases G.eq_or_eq_of_isLink_of_isLink hlink' hlink with rfl | rfl
        · exact ⟨hxG, hxZ⟩
        · exact ⟨hyG, hyZ⟩
      have hz : z ∈ V(G) ∧ z ∉ Z := by
        rcases G.eq_or_eq_of_isLink_of_isLink hlink'.symm hlink with rfl | rfl
        · exact ⟨hxG, hxZ⟩
        · exact ⟨hyG, hyZ⟩
      exact ⟨z, hlink', hv, hz⟩
    · rintro ⟨z, hlink', _, _⟩
      exact ⟨z, hlink'⟩
  have hle2 : (Hypergraph.ofGraph G hV hE).deleteVertices Z ≤
      Hypergraph.ofGraph G hV hE := deleteVertices_le _ _
  refine eq_of_le_of_vertexSet_eq_of_edgeSet_eq hle1 hle2 rfl ?_
  ext e
  simp only [Hypergraph.ofGraph, GM09.deleteVertices, Hypergraph.deleteVertices, edgeSet_induce,
    mem_ofPred_eq, mem_sdiff]
  constructor
  · rintro ⟨u, v, hlink, ⟨huG, huZ⟩, ⟨hvG, hvZ⟩⟩
    refine ⟨(G.edge_mem_iff_exists_isLink e).mpr ⟨u, v, hlink⟩, fun w hwZ ⟨z, hwz⟩ => ?_⟩
    rcases G.eq_or_eq_of_isLink_of_isLink hwz hlink with rfl | rfl
    · exact huZ hwZ
    · exact hvZ hwZ
  · rintro ⟨heG, hno⟩
    rw [G.edge_mem_iff_exists_isLink] at heG
    obtain ⟨u, v, hlink⟩ := heG
    exact ⟨u, v, hlink,
      ⟨G.left_mem_of_isLink hlink, fun huZ => hno u huZ ⟨v, hlink⟩⟩,
      ⟨G.left_mem_of_isLink hlink.symm, fun hvZ => hno v hvZ ⟨u, hlink.symm⟩⟩⟩
theorem isGraphTangle_deleteGraphVerticesTangle {G : Graph α β} {θ_star : ℕ}
    {T_star : Set (Hypergraph α β × Hypergraph α β)}
    (hT : IsGraphTangle G θ_star T_star) {Z : Set α}
    (hZ_sub : Z ⊆ V(G)) (hZ_lt : Z.ncard < θ_star) :
    IsGraphTangle (GM09.deleteVertices G Z) (θ_star - Z.ncard)
      (deleteGraphVerticesTangle G hT.finite_V hT.finite_E Z T_star θ_star) where
  finite_V := hT.finite_V.subset (by simp [GM09.deleteVertices])
  finite_E := hT.finite_E.subset (G.induce_le sdiff_subset).edgeSet_mono
  isTangle := by
    rw [ofGraph_deleteVertices_eq G hT.finite_V hT.finite_E Z]
    exact GM10.theorem_8_5_proof (isGraph_ofGraph G hT.finite_V hT.finite_E)
      hT.isTangle hZ_sub hZ_lt
def GM16Theorem73Statement : Prop :=
  ∀ {α : Type} {β : Type} (G : Graph α β) (θ_star : ℕ)
    (T_star : Set (Hypergraph α β × Hypergraph α β))
    (hT : IsGraphTangle G θ_star T_star)
    (Z : Set α) (A B : Hypergraph α β),
    Z ⊆ V(G) → Z.ncard < θ_star →
    (Hypergraph.ofGraph G hT.finite_V hT.finite_E).IsSeparation A B →
    separationOrder A B < θ_star - Z.ncard →
    ((A, B) ∈ T_star ↔
      (A.deleteVertices (Z ∩ A.vertexSet), B.deleteVertices (Z ∩ B.vertexSet)) ∈
        deleteGraphVerticesTangle G hT.finite_V hT.finite_E Z T_star θ_star)
theorem theorem_7_3_proof : GM16Theorem73Statement := by
  intro α β G θ_star T_star hT Z A B hZ_sub hZ_lt hsep hord
  rw [deleteVertices_inter_vertexSet A Z, deleteVertices_inter_vertexSet B Z]
  let G_H := Hypergraph.ofGraph G hT.finite_V hT.finite_E
  have hT_del : IsTangle (G_H.deleteVertices Z) (θ_star - Z.ncard)
      (deleteGraphVerticesTangle G hT.finite_V hT.finite_E Z T_star θ_star) :=
    GM10.theorem_8_5_proof (isGraph_ofGraph G hT.finite_V hT.finite_E) hT.isTangle hZ_sub hZ_lt
  have hback : ∀ {X Y : Hypergraph α β},
      G_H.IsSeparation X Y → separationOrder X Y < θ_star - Z.ncard →
      (X.deleteVertices Z, Y.deleteVertices Z) ∈
        deleteGraphVerticesTangle G hT.finite_V hT.finite_E Z T_star θ_star →
      (X, Y) ∈ T_star := by
    intro X Y hsepXY hordXY hmem_del
    rcases hmem_del.2.2 with ⟨⟨A_star, B_star⟩, hm, hZ_AB, hA_eq, hB_eq⟩
    dsimp only at hm hZ_AB hA_eq hB_eq
    have hVX_sub : X.vertexSet ⊆ A_star.vertexSet := by
      intro v hvX
      by_cases hvZ : v ∈ Z
      · exact (hZ_AB hvZ).1
      · have hv_del : v ∈ (X.deleteVertices Z).vertexSet := ⟨hvX, hvZ⟩
        rw [← hA_eq] at hv_del
        exact hv_del.1
    exact GM10.theorem_2_9_proof hT.isTangle hm hsepXY (by omega) (Or.inr (Or.inl hVX_sub))
  constructor
  · intro hAB
    by_contra hnot_del
    have ⟨hsep_del, hord_del_le⟩ := isSeparation_deleteVertices hsep Z
    have hBA_del : (B.deleteVertices Z, A.deleteVertices Z) ∈
        deleteGraphVerticesTangle G hT.finite_V hT.finite_E Z T_star θ_star :=
      (hT_del.axiom1 hsep_del (hord_del_le.trans_lt hord)).resolve_left hnot_del
    have hord_BA : separationOrder B A < θ_star - Z.ncard := by
      rwa [GraphMinor.GM10.separationOrder_comm]
    have hBA : (B, A) ∈ T_star := hback hsep.symm hord_BA hBA_del
    exact GM10.theorem_2_1_proof hT.isTangle hAB hBA
  · exact hback hsep hord
def liftSpanEmbedding {H : Drawing S} {G' G : Graph α β}
    (η : SpanEmbedding H G') (hle : G' ≤ G) :
    SpanEmbedding H G where
  imageGraph := η.imageGraph
  vMap := η.vMap
  eMap := η.eMap
  imageGraph_le := η.imageGraph_le.trans hle
  bijOn_v := η.bijOn_v
  bijOn_e := η.bijOn_e
  inc_iff := η.inc_iff
def GM16Theorem74Statement : Prop :=
  ∀ {S : Type} [TopologicalSpace S] [T2Space S]
    {α : Type} {β : Type} (G : Graph α β) (θ_star θ : ℕ)
    (T_star : Set (Hypergraph α β × Hypergraph α β))
    (hT : IsGraphTangle G θ_star T_star)
    (Z : Set α)
    (H : Drawing S) (η : SpanEmbedding H (GM09.deleteVertices G Z))
    (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))),
    Z ⊆ V(G) → Z.ncard < θ_star →
    IsSigmaSpan (GM09.deleteVertices G Z) H η (θ_star - Z.ncard) θ
      (deleteGraphVerticesTangle G hT.finite_V hT.finite_E Z T_star θ_star) T →
    IsSigmaSpan G H (liftSpanEmbedding η (G.induce_le sdiff_subset)) θ_star θ T_star T
theorem theorem_7_4_proof : GM16Theorem74Statement := by
  intro S _ _ α β G θ_star θ T_star hT Z H η T hZ_sub hZ_lt hSpan
  let η' := liftSpanEmbedding η (G.induce_le sdiff_subset)
  have hθ_le_del : θ ≤ θ_star - Z.ncard := hSpan.isControlling.theta_le
  refine ⟨hSpan.isSurface, hSpan.isConnected, hSpan.bd_empty, hSpan.isRigid, hSpan.isRespectful,
    ⟨by omega, hT, hSpan.isControlling.isTangle_H, ?_⟩⟩
  intro A B hsep hord A_H B_H hRestr
  have hord_lt_del : separationOrder A B < θ_star - Z.ncard := by omega
  have h73 := theorem_7_3_proof G θ_star T_star hT Z A B hZ_sub hZ_lt hsep hord_lt_del
  rw [deleteVertices_inter_vertexSet A Z, deleteVertices_inter_vertexSet B Z] at h73
  have ⟨hsep_del, hord_del_le⟩ := isSeparation_deleteVertices hsep Z
  have hsep_del' :
      (Hypergraph.ofGraph (GM09.deleteVertices G Z)
        hSpan.isControlling.isTangle_star.finite_V
        hSpan.isControlling.isTangle_star.finite_E).IsSeparation
        (A.deleteVertices Z) (B.deleteVertices Z) := by
    rwa [ofGraph_deleteVertices_eq G hT.finite_V hT.finite_E Z]
  have hV_img_sub : V(η.imageGraph) ⊆ V(G) \ Z := by
    simpa [GM09.deleteVertices] using η.imageGraph_le.vertexSet_mono
  have hRestr_del :
      IsRestrictedSeparation H (GM09.deleteVertices G Z) η
        (A.deleteVertices Z) (B.deleteVertices Z) A_H B_H := by
    rcases hRestr with ⟨hsepH, hVA, hEA, hVB, hEB⟩
    change η.vMap '' A_H.vertexSet = A.vertexSet ∩ V(η.imageGraph) at hVA
    change η.eMap '' A_H.edgeSet = A.edgeSet ∩ E(η.imageGraph) at hEA
    change η.vMap '' B_H.vertexSet = B.vertexSet ∩ V(η.imageGraph) at hVB
    change η.eMap '' B_H.edgeSet = B.edgeSet ∩ E(η.imageGraph) at hEB
    refine ⟨hsepH, ?_, ?_, ?_, ?_⟩
    · rw [hVA]
      ext v
      simp only [Hypergraph.deleteVertices, mem_inter_iff, mem_sdiff]
      exact ⟨fun ⟨hvA, hvI⟩ => ⟨⟨hvA, (hV_img_sub hvI).2⟩, hvI⟩,
        fun ⟨⟨hvA, _⟩, hvI⟩ => ⟨hvA, hvI⟩⟩
    · rw [hEA]
      ext e
      simp only [Hypergraph.deleteVertices, mem_inter_iff, mem_ofPred_eq]
      refine ⟨fun ⟨heA, heI⟩ => ⟨⟨heA, fun v hvZ hincA => ?_⟩, heI⟩,
        fun ⟨⟨heA, _⟩, heI⟩ => ⟨heA, heI⟩⟩
      have hincG : (Hypergraph.ofGraph G hT.finite_V hT.finite_E).Inc e v :=
        (GraphMinor.GM10.inc_iff_of_le hsep.left_le heA).mp hincA
      obtain ⟨w, hlinkG⟩ := hincG
      have heI_save := heI
      rw [η.imageGraph.edge_mem_iff_exists_isLink] at heI
      obtain ⟨x, y, hlinkI⟩ := heI
      have hlinkG' : G.IsLink e x y := (η'.imageGraph_le.isLink_iff heI_save).mp hlinkI
      rcases G.eq_or_eq_of_isLink_of_isLink hlinkG hlinkG' with rfl | rfl
      · exact (hV_img_sub (η.imageGraph.left_mem_of_isLink hlinkI)).2 hvZ
      · exact (hV_img_sub (η.imageGraph.left_mem_of_isLink hlinkI.symm)).2 hvZ
    · rw [hVB]
      ext v
      simp only [Hypergraph.deleteVertices, mem_inter_iff, mem_sdiff]
      exact ⟨fun ⟨hvB, hvI⟩ => ⟨⟨hvB, (hV_img_sub hvI).2⟩, hvI⟩,
        fun ⟨⟨hvB, _⟩, hvI⟩ => ⟨hvB, hvI⟩⟩
    · rw [hEB]
      ext e
      simp only [Hypergraph.deleteVertices, mem_inter_iff, mem_ofPred_eq]
      refine ⟨fun ⟨heB, heI⟩ => ⟨⟨heB, fun v hvZ hincB => ?_⟩, heI⟩,
        fun ⟨⟨heB, _⟩, heI⟩ => ⟨heB, heI⟩⟩
      have hincG : (Hypergraph.ofGraph G hT.finite_V hT.finite_E).Inc e v :=
        (GraphMinor.GM10.inc_iff_of_le hsep.right_le heB).mp hincB
      obtain ⟨w, hlinkG⟩ := hincG
      have heI_save := heI
      rw [η.imageGraph.edge_mem_iff_exists_isLink] at heI
      obtain ⟨x, y, hlinkI⟩ := heI
      have hlinkG' : G.IsLink e x y := (η'.imageGraph_le.isLink_iff heI_save).mp hlinkI
      rcases G.eq_or_eq_of_isLink_of_isLink hlinkG hlinkG' with rfl | rfl
      · exact (hV_img_sub (η.imageGraph.left_mem_of_isLink hlinkI)).2 hvZ
      · exact (hV_img_sub (η.imageGraph.left_mem_of_isLink hlinkI.symm)).2 hvZ
  rw [h73]
  exact hSpan.isControlling.controls hsep_del' (hord_del_le.trans_lt hord) hRestr_del
theorem controlsMinor_of_deleteGraphVerticesTangle
    {α' : Type} {β' : Type} {G : Graph α β} {L : Graph α' β'} {θ_star : ℕ}
    {T_star : Set (Hypergraph α β × Hypergraph α β)}
    (hT : IsGraphTangle G θ_star T_star) {Z : Set α}
    (hZ_sub : Z ⊆ V(G)) (hZ_lt : Z.ncard < θ_star)
    (hVL_le : V(L).ncard ≤ θ_star - Z.ncard)
    (hCtrl : ControlsMinor (GM09.deleteVertices G Z) L
      (deleteGraphVerticesTangle G hT.finite_V hT.finite_E Z T_star θ_star)) :
    ControlsMinor G L T_star := by
  have hle_del : GM09.deleteVertices G Z ≤ G := G.induce_le sdiff_subset
  obtain ⟨α_v, α_e, hconn, hdisj, hlink, hloop, hinj, htangle⟩ := hCtrl
  refine ⟨α_v, α_e, ?_, hdisj, ?_, ?_, hinj, ?_⟩
  · intro v hv
    obtain ⟨h_le, h_ne, h_gc⟩ := hconn v hv
    exact ⟨h_le.trans hle_del, h_ne, h_gc⟩
  · intro e he u hu v hv huv hLlink
    obtain ⟨he_del, x, hx, y, hy, hlink_del⟩ := hlink e he u hu v hv huv hLlink
    exact ⟨hle_del.edgeSet_mono he_del, x, hx, y, hy, hlink_del.1⟩
  · intro e he v hv hLloop
    obtain ⟨⟨he_del, he_not⟩, x, hx, y, hy, hlink_del⟩ := hloop e he v hv hLloop
    exact ⟨⟨hle_del.edgeSet_mono he_del, he_not⟩, x, hx, y, hy, hlink_del.1⟩
  · intro A B hAB hord v hv hv_sub
    have hsep : (Hypergraph.ofGraph G hT.finite_V hT.finite_E).IsSeparation A B :=
      hT.isTangle.isSeparation hAB
    have hord_lt : separationOrder A B < θ_star - Z.ncard := hord.trans_le hVL_le
    have h73 := (theorem_7_3_proof G θ_star T_star hT Z A B hZ_sub hZ_lt hsep hord_lt).mp hAB
    rw [deleteVertices_inter_vertexSet A Z, deleteVertices_inter_vertexSet B Z] at h73
    have ⟨_, hord_del_le⟩ := isSeparation_deleteVertices hsep Z
    have hv_del_sub : V(α_v v) ⊆ (A.deleteVertices Z).vertexSet := by
      intro x hx
      have hx_in : x ∈ V(GM09.deleteVertices G Z) := (hconn v hv).1.vertexSet_mono hx
      have hx_not_Z : x ∉ Z := by
        change x ∈ V(G) \ Z at hx_in
        exact hx_in.2
      exact ⟨hv_sub hx, hx_not_Z⟩
    exact htangle h73 (hord_del_le.trans_lt hord) v hv hv_del_sub
def GM16Theorem71Statement : Prop :=
  ∀ {S : Type} [TopologicalSpace S] [T2Space S],
    IsClosedSurface S → ConnectedSpace S →
    ∀ τ χ δ lam θ' φ ψ : ℕ, 1 ≤ θ' → 3 ≤ φ → 3 ≤ ψ →
      ∃ θ σ : ℕ, 1 ≤ θ ∧
        ∀ {α : Type} {β : Type} (G : Graph α β) (θ_star : ℕ)
          (T_star : Set (Hypergraph α β × Hypergraph α β))
          (hT : IsGraphTangle G θ_star T_star),
          HasAnimal S G T_star θ_star χ δ θ σ →
          (∃ (S' : Type) (_ : TopologicalSpace S') (_ : T2Space S')
            (H' : Drawing S') (η' : SpanEmbedding H' G) (θ_span' : ℕ)
            (T' : Set (Hypergraph S' (Set S') × Hypergraph S' (Set S'))),
            IsClosedSurface S' ∧ ConnectedSpace S' ∧
            IsObtainedByAddingHandle S S' ∧
            φ ≤ θ_span' ∧ IsSigmaSpan G H' η' θ_star θ_span' T_star T') ∨
          HasAnimal S G T_star θ_star χ (δ + 1) ψ τ ∨
          (∃ (Z : Set α) (H_l : Drawing S) (η_l : SpanEmbedding H_l (GM09.deleteVertices G Z))
            (θ_l : ℕ)
            (T_l : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
            (d_l : Set S → Set S → ℕ),
            Z ⊆ V(G) ∧ Z.ncard ≤ χ + δ ^ 2 * φ ^ 2 / 2 ∧ Z.ncard < θ_star ∧
            θ' ≤ θ_l ∧
            IsLevelSpan (GM09.deleteVertices G Z) H_l η_l (θ_star - Z.ncard) θ_l lam (2 * ψ)
              (deleteGraphVerticesTangle G hT.finite_V hT.finite_E Z T_star θ_star) T_l d_l)
def GM16Theorem72Statement : Prop :=
  ∀ {S : Type} [TopologicalSpace S] [T2Space S],
    IsClosedSurface S → ConnectedSpace S →
    ∀ p φ μ : ℕ,
      ∃ κ lam ρ θ : ℕ, 1 ≤ θ ∧
        ∀ {α : Type} {β : Type} (G : Graph α β) (θ_star θ_span : ℕ)
          (T_star : Set (Hypergraph α β × Hypergraph α β))
          (H : Drawing S) (η : SpanEmbedding H G)
          (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
          (d : Set S → Set S → ℕ),
          IsGraphTangle G θ_star T_star →
          θ ≤ θ_span →
          IsLevelSpan G H η θ_star θ_span lam μ T_star T d →
          (∃ (S' : Type) (_ : TopologicalSpace S') (_ : T2Space S')
            (H' : Drawing S') (η' : SpanEmbedding H' G) (θ_span' : ℕ)
            (T' : Set (Hypergraph S' (Set S') × Hypergraph S' (Set S'))),
            IsClosedSurface S' ∧ ConnectedSpace S' ∧
            IsObtainedByAddingCrosscap S S' ∧
            φ ≤ θ_span' ∧ IsSigmaSpan G H' η' θ_star θ_span' T_star T') ∨
          (∃ (S_seg : Set (Society α β))
            (α_disc : Society α β → Set S) (α_pt : α → S),
            IsCentralSegregation G T_star S_seg ∧
            IsSegregationOfType G ρ κ S_seg ∧
            IsProperArrangement S_seg α_disc α_pt) ∨
          ControlsMinor G (completeGraph p) T_star
end GraphMinor.GM16
end

section
open GraphMinor.GM16 GraphMinor.GM15
class InductionInput : Prop where
  distance9 : GM11Theorem91Statement
  paths52 : GM16Theorem52Statement
  horn63 : GM16Theorem63Statement
  hair71 : GM16Theorem71Statement
  split72 : GM16Theorem72Statement
end
variable [ii : InductionInput]
include ii
open InductionInput
section
namespace GraphMinor.GM16
open Set Graph GraphMinor.Surface GraphMinor.GM09

theorem path_start_neighbors_subsingleton
    {α : Type} {β : Type} {G P : Graph α β} {a b : α}
    (hP : IsGraphPathWithEnds G P a b) : {z | P.Adj a z}.Subsingleton := by
  obtain ⟨_, W, hsimple, _, hE⟩ := hP
  cases W with
  | nil ha =>
    intro z hz
    obtain ⟨e, he⟩ := hz
    have heE := he.edge_mem
    rw [hE] at heE
    have : e ∈ ([] : List β) := heE
    exact False.elim (List.not_mem_nil this)
  | @cons a c b e he W =>
    have haW : a ∉ W.support := (List.nodup_cons.mp hsimple).1
    have hneighbor : ∀ z, P.Adj a z → z = c := by
      intro z ⟨f, hf⟩
      have hfE := hf.edge_mem
      rw [hE] at hfE
      change f ∈ e :: W.edges at hfE
      rcases List.mem_cons.mp hfE with rfl | hfE
      · exact hf.right_unique he
      · exact False.elim (haW (walk_isLink_mem_support W hfE hf).1)
    intro z hz z' hz'
    exact (hneighbor z hz).trans (hneighbor z' hz').symm
theorem path_neighbors_ncard_le_two
    {α : Type} {β : Type} {G P : Graph α β} {a b x : α}
    (hP : IsGraphPathWithEnds G P a b) : {z | P.Adj x z}.ncard ≤ 2 := by
  classical
  by_cases hx : x ∈ V(P)
  · obtain ⟨P₁, P₂, h₁, h₂, hp₁, hp₂, hunion, _, _⟩ := hP.exists_split_at hx
    have hs₁ := path_start_neighbors_subsingleton hp₁.symm
    have hs₂ := path_start_neighbors_subsingleton hp₂
    have heq : {z | P.Adj x z} = {z | P₁.Adj x z} ∪ {z | P₂.Adj x z} := by
      ext z
      rw [← hunion]
      constructor
      · rintro ⟨e, he⟩
        rcases (subgraphUnion_isLink h₁ h₂).mp he with h | h
        · exact Or.inl ⟨e, h⟩
        · exact Or.inr ⟨e, h⟩
      · rintro (⟨e, he⟩ | ⟨e, he⟩)
        · exact ⟨e, (subgraphUnion_isLink h₁ h₂).mpr (Or.inl he)⟩
        · exact ⟨e, (subgraphUnion_isLink h₁ h₂).mpr (Or.inr he)⟩
    rw [heq]
    have hc₁ := (ncard_le_one hs₁.finite).mpr (fun _ ha _ hb => hs₁ ha hb)
    have hc₂ := (ncard_le_one hs₂.finite).mpr (fun _ ha _ hb => hs₂ ha hb)
    have hc := ncard_union_le {z | P₁.Adj x z} {z | P₂.Adj x z}
    omega
  · have heq : {z | P.Adj x z} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro z ⟨e, he⟩
      exact hx he.left_mem
    rw [heq, ncard_empty]
    exact Nat.zero_le _
theorem path_family_neighbors_ncard_le_two
    {α : Type} {β : Type} {ι : Type} {G : Graph α β}
    {P : ι → Graph α β} {a b : ι → α} {x : α}
    (hP : ∀ i, IsGraphPathWithEnds G (P i) (a i) (b i))
    (hunique : ∀ i j, x ∈ V(P i) → x ∈ V(P j) → i = j) :
    {z | (subgraphSUnion G (range P)).Adj x z}.ncard ≤ 2 := by
  classical
  let H := subgraphSUnion G (range P)
  have hPG : ∀ R ∈ range P, R ≤ G := by
    rintro R ⟨i, rfl⟩
    exact (hP i).le
  have hHG : H ≤ G := subgraphSUnion_le hPG
  have hmem : ∀ z, H.Adj x z → ∃ i, (P i).Adj x z := by
    intro z ⟨e, he⟩
    have heE := he.edge_mem
    rw [edgeSet_subgraphSUnion hPG] at heE
    obtain ⟨R, ⟨i, rfl⟩, hei⟩ := mem_iUnion₂.mp heE
    exact ⟨i, e, ((hP i).le.isLink_iff hei).mpr (he.mono hHG)⟩
  by_cases hex : ∃ i, x ∈ V(P i)
  · obtain ⟨i, hxi⟩ := hex
    have hsub : {z | H.Adj x z} ⊆ {z | (P i).Adj x z} := by
      intro z hz
      obtain ⟨j, hj⟩ := hmem z hz
      obtain ⟨e, he⟩ := hj
      have hji := hunique j i he.left_mem hxi
      subst j
      exact ⟨e, he⟩
    have hfin : {z | (P i).Adj x z}.Finite := (hP i).vertexSet_finite.subset
      (by rintro z ⟨e, he⟩; exact he.right_mem)
    exact (ncard_le_ncard hsub hfin).trans (path_neighbors_ncard_le_two (hP i))
  · have heq : {z | H.Adj x z} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨i, e, he⟩ := hmem z hz
      exact hex ⟨i, he.left_mem⟩
    rw [heq, ncard_empty]
    exact Nat.zero_le _
theorem path_exists_neighbor_at_start
    {α : Type} {β : Type} {G P : Graph α β} {a b : α}
    (hP : IsGraphPathWithEnds G P a b) (hab : a ≠ b) :
    ∃ y, P.Adj a y ∧ y ≠ a := by
  obtain ⟨_, W, hsimple, _, _⟩ := hP
  cases W with
  | nil _ => exact False.elim (hab rfl)
  | @cons a c b e he W =>
    refine ⟨c, ⟨e, he⟩, ?_⟩
    intro hca
    have haW := (List.nodup_cons.mp hsimple).1
    exact haW (hca ▸ W.start_mem_support)
theorem fan_card_le_neighbors_ncard
    {α : Type} {β : Type} {G : Graph α β} {x : α} {n : ℕ}
    {P : Fin n → Graph α β} {b : Fin n → α}
    (hV : V(G).Finite)
    (hP : ∀ i, b i ≠ x ∧ IsGraphPathWithEnds G (P i) x (b i))
    (hinter : ∀ i j, i ≠ j → V(P i) ∩ V(P j) ⊆ {x}) :
    n ≤ {z | G.Adj x z}.ncard := by
  classical
  have hex := fun i => path_exists_neighbor_at_start (hP i).2 (hP i).1.symm
  choose y hy hne using hex
  have hyinj : Function.Injective y := by
    intro i j hyij
    by_contra hij
    obtain ⟨e, hei⟩ := hy i
    obtain ⟨f, hfj⟩ := hy j
    have hyj : y i ∈ V(P j) := hyij ▸ hfj.right_mem
    have heq := mem_singleton_iff.mp (hinter i j hij ⟨hei.right_mem, hyj⟩)
    exact hne i heq
  have hsub : range y ⊆ {z | G.Adj x z} := by
    rintro z ⟨i, rfl⟩
    obtain ⟨e, he⟩ := hy i
    exact ⟨e, he.mono (hP i).2.le⟩
  have hfin : {z | G.Adj x z}.Finite := hV.subset
    (by rintro z ⟨e, he⟩; exact he.right_mem)
  have hc := ncard_le_ncard hsub hfin
  simpa only [ncard_range_of_injective hyinj, Nat.card_fin] using hc
theorem two_path_families_neighbors_ncard_le_four
    {α : Type} {β : Type} {ι κ : Type} {G : Graph α β}
    {P : ι → Graph α β} {a b : ι → α}
    {Q : κ → Graph α β} {s t : κ → α} {x : α}
    (hV : V(G).Finite)
    (hP : ∀ i, IsGraphPathWithEnds G (P i) (a i) (b i))
    (hQ : ∀ j, IsGraphPathWithEnds G (Q j) (s j) (t j))
    (hPu : ∀ i j, x ∈ V(P i) → x ∈ V(P j) → i = j)
    (hQu : ∀ i j, x ∈ V(Q i) → x ∈ V(Q j) → i = j) :
    {z | (subgraphSUnion G (range P ∪ range Q)).Adj x z}.ncard ≤ 4 := by
  classical
  let HP := subgraphSUnion G (range P)
  let HQ := subgraphSUnion G (range Q)
  let H := subgraphSUnion G (range P ∪ range Q)
  have hPG : ∀ R ∈ range P, R ≤ G := by
    rintro R ⟨i, rfl⟩
    exact (hP i).le
  have hQG : ∀ R ∈ range Q, R ≤ G := by
    rintro R ⟨j, rfl⟩
    exact (hQ j).le
  have hRG : ∀ R ∈ range P ∪ range Q, R ≤ G := by
    intro R hR
    exact hR.elim (hPG R) (hQG R)
  have hHP : HP ≤ G := subgraphSUnion_le hPG
  have hHQ : HQ ≤ G := subgraphSUnion_le hQG
  have hH : H ≤ G := subgraphSUnion_le hRG
  have hsub : {z | H.Adj x z} ⊆ {z | HP.Adj x z} ∪ {z | HQ.Adj x z} := by
    rintro z ⟨e, he⟩
    have heE := he.edge_mem
    rw [edgeSet_subgraphSUnion hRG] at heE
    obtain ⟨R, hR, heR⟩ := mem_iUnion₂.mp heE
    have heR' := ((hRG R hR).isLink_iff heR).mpr (he.mono hH)
    rcases hR with hR | hR
    · exact Or.inl ⟨e, heR'.mono (le_subgraphSUnion hPG hR)⟩
    · exact Or.inr ⟨e, heR'.mono (le_subgraphSUnion hQG hR)⟩
  have hfin : ({z | HP.Adj x z} ∪ {z | HQ.Adj x z}).Finite := hV.subset (by
    rintro z (⟨e, he⟩ | ⟨e, he⟩)
    · exact hHP.vertexSet_mono he.right_mem
    · exact hHQ.vertexSet_mono he.right_mem)
  have hc := (ncard_le_ncard hsub hfin).trans
    (ncard_union_le {z | HP.Adj x z} {z | HQ.Adj x z})
  have hcP := path_family_neighbors_ncard_le_two hP hPu
  have hcQ := path_family_neighbors_ncard_le_two hQ hQu
  change {z | HP.Adj x z}.ncard ≤ 2 at hcP
  change {z | HQ.Adj x z}.ncard ≤ 2 at hcQ
  change {z | H.Adj x z}.ncard ≤ 4
  omega
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set Graph GraphMinor.Surface GraphMinor.GM09

theorem graphWalk_adj_reachable
    {α : Type} {β : Type} {G : Graph α β} {a b : α}
    (W : GraphWalk G a b) : Relation.ReflTransGen G.Adj a b := by
  induction W with
  | nil _ => exact .refl
  | cons he W ih => exact .head ⟨_, he⟩ ih
theorem graphPath_exists_walk
    {α : Type} {β : Type} {G P : Graph α β} {a b : α}
    (hP : IsGraphPathWithEnds G P a b) : Nonempty (GraphWalk G a b) := by
  obtain ⟨hPG, W, _, _, _⟩ := hP
  obtain ⟨W', _, _⟩ := exists_walk_up_of_le hPG W
  exact ⟨W'⟩
theorem path_suffix_avoids_start
    {α : Type} {β : Type} {G P : Graph α β} {a b w : α}
    (hP : IsGraphPathWithEnds G P a b) (hw : w ∈ V(P)) (hwa : w ≠ a) :
    ∃ R : Graph α β, R ≤ P ∧ IsGraphPathWithEnds G R w b ∧ a ∉ V(R) := by
  obtain ⟨L, R, _, hRP, hL, hR, _, hinter, _⟩ := hP.exists_split_at hw
  refine ⟨R, hRP, hR.mono hP.le, ?_⟩
  intro haR
  have hamem : a ∈ ({w} : Set α) := hinter ▸ ⟨hL.left_mem, haR⟩
  have haw := mem_singleton_iff.mp hamem
  exact hwa haw.symm
theorem spoke_end_reaches_other_marked_end
    {α : Type} {β : Type} {G P Q : Graph α β} {v a s t : α}
    (hP : IsGraphPathWithEnds G P v a)
    (hQ : IsGraphPathWithEnds G Q s t) (hst : s ≠ t)
    (hvQ : v ∉ V(Q)) (hmeet : (V(P) ∩ V(Q)).Nonempty) :
    ∃ z ∈ ({s, t} : Set α), z ≠ a ∧
      Nonempty (GraphWalk (deleteVertices G {v}) a z) := by
  classical
  obtain ⟨w, hwP, hwQ⟩ := hmeet
  have hwv : w ≠ v := fun h => hvQ (h ▸ hwQ)
  obtain ⟨R, _, hR, hvR⟩ := path_suffix_avoids_start hP hwP hwv
  have hRD : IsGraphPathWithEnds (deleteVertices G {v}) R w a :=
    hR.in_deleteVertices (Set.disjoint_singleton_left.mpr hvR)
  have hQD : IsGraphPathWithEnds (deleteVertices G {v}) Q s t :=
    hQ.in_deleteVertices (Set.disjoint_singleton_left.mpr hvQ)
  have hreach : ∀ z ∈ V(Q), Nonempty (GraphWalk (deleteVertices G {v}) a z) := by
    intro z hz
    obtain ⟨L, _, _, hL⟩ := hQD.exists_subpath hwQ hz
    obtain ⟨W₁⟩ := graphPath_exists_walk hRD.symm
    obtain ⟨W₂⟩ := graphPath_exists_walk hL
    exact ⟨W₁.append W₂⟩
  by_cases hsa : s = a
  · refine ⟨t, mem_insert_of_mem s (mem_singleton t), ?_, hreach t hQ.right_mem⟩
    exact fun hta => hst (hsa.trans hta.symm)
  · exact ⟨s, mem_insert s {t}, hsa, hreach s hQ.left_mem⟩
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set Graph GraphMinor.Surface GraphMinor.GM09

theorem exists_many_marked_vertices_at_one_vertex
    {α : Type} {X Y : Set α} {τ : ℕ} {f : α → α}
    (hX : X.Finite) (hY : Y.Finite) (hf : ∀ y ∈ Y, f y ∈ X)
    (hcard : τ * X.ncard < Y.ncard) :
    ∃ x ∈ X, ∃ Y' ⊆ Y, τ + 1 ≤ Y'.ncard ∧ ∀ y ∈ Y', f y = x := by
  classical
  have hmaps : ∀ y ∈ hY.toFinset, f y ∈ hX.toFinset := by
    intro y hy
    exact hX.mem_toFinset.mpr (hf y (hY.mem_toFinset.mp hy))
  have hcount : hX.toFinset.card * τ < hY.toFinset.card := by
    rw [← ncard_eq_toFinset_card _ hX, ← ncard_eq_toFinset_card _ hY]
    simpa only [Nat.mul_comm] using hcard
  obtain ⟨x, hx, hlarge⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hcount
  let A := hY.toFinset.filter (fun y => f y = x)
  refine ⟨x, hX.mem_toFinset.mp hx, (A : Set α), ?_, ?_, ?_⟩
  · intro y hy
    exact hY.mem_toFinset.mp (Finset.mem_filter.mp hy).1
  · rw [Set.ncard_coe_finset]
    exact hlarge
  · intro y hy
    exact (Finset.mem_filter.mp hy).2
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set SimpleGraph

def IsSubtreeSet {V : Type} (G : SimpleGraph V) (A : Set V) : Prop :=
  A.Nonempty ∧ ∀ a ∈ A, ∀ b ∈ A,
    ∃ p : G.Walk a b, p.IsPath ∧ ∀ x ∈ p.support, x ∈ A
theorem exists_leaf_of_finite_forest {V : Type} [Finite V] [Nonempty V]
    {G : SimpleGraph V} (hG : G.IsAcyclic) :
    ∃ x, (G.neighborSet x).Subsingleton := by
  classical
  obtain ⟨a, b, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  refine ⟨a, ?_⟩
  have hneighbor : ∀ x, G.Adj a x → x = p.snd := by
    intro x hx
    by_cases hxp : x ∈ p.support
    · exact hG.eq_snd_of_adj_start hp hx hxp
    · have hlong := hmax x b (p.cons hx.symm) (hp.cons hxp)
      simp only [Walk.length_cons] at hlong
      omega
  intro x hx y hy
  exact (hneighbor x hx).trans (hneighbor y hy).symm
theorem IsSubtreeSet.remove_leaf {V : Type} {G : SimpleGraph V} {A : Set V}
    (hA : IsSubtreeSet G A) {x : V} (hx : (G.neighborSet x).Subsingleton)
    (hne : A ≠ {x}) :
    IsSubtreeSet (G.induce {x}ᶜ) {a | a.val ∈ A} := by
  classical
  constructor
  · obtain ⟨a, ha⟩ := hA.1
    by_cases hax : a = x
    · subst a
      have hex : ∃ b ∈ A, b ≠ x := by
        by_contra h
        apply hne
        apply Set.Subset.antisymm
        · intro b hb
          by_contra hbx
          exact h ⟨b, hb, fun he => hbx (mem_singleton_iff.mpr he)⟩
        · exact singleton_subset_iff.mpr ha
      obtain ⟨b, hb, hbx⟩ := hex
      exact ⟨⟨b, hbx⟩, hb⟩
    · exact ⟨⟨a, hax⟩, ha⟩
  · intro a ha b hb
    obtain ⟨p, hp, hsupport⟩ := hA.2 a.val ha b.val hb
    have havoid : ∀ z ∈ p.support, z ∈ ({x}ᶜ : Set V) := by
      intro z hz hzx
      have hzx' : z = x := mem_singleton_iff.mp hzx
      subst z
      exact hp.isTrail.not_mem_support_of_subsingleton_neighborSet
        (fun h => a.property (mem_singleton_iff.mpr h.symm))
        (fun h => b.property (mem_singleton_iff.mpr h.symm)) hx hz
    refine ⟨p.induce {x}ᶜ havoid, ?_, ?_⟩
    · apply Walk.IsPath.of_map (f := (Embedding.induce {x}ᶜ).toHom)
      simpa using hp
    · intro z hz
      rw [Walk.support_induce] at hz
      obtain ⟨w, hw, hzw⟩ := List.mem_pmap.mp hz
      have hval := congrArg Subtype.val hzw
      change z.val ∈ A
      exact hval ▸ hsupport w hw
theorem IsSubtreeSet.exists_neighbor {V : Type} {G : SimpleGraph V} {A : Set V}
    (hA : IsSubtreeSet G A) {x : V} (hx : x ∈ A) (hne : A ≠ {x}) :
    ∃ y ∈ A, G.Adj x y := by
  classical
  have hex : ∃ b ∈ A, b ≠ x := by
    by_contra h
    apply hne
    apply Set.Subset.antisymm
    · intro b hb
      by_contra hbx
      exact h ⟨b, hb, fun he => hbx (mem_singleton_iff.mpr he)⟩
    · exact singleton_subset_iff.mpr hx
  obtain ⟨b, hb, hbx⟩ := hex
  obtain ⟨p, _, hsupport⟩ := hA.2 x hx b hb
  have hn : ¬p.Nil := Walk.not_nil_of_ne hbx.symm
  exact ⟨p.snd, hsupport _ (p.getVert_mem_support 1), p.adj_snd hn⟩
theorem disjoint_of_disjoint_remove_leaf
    {V : Type} {G : SimpleGraph V} {A B : Set V} {x : V}
    (hA : IsSubtreeSet G A) (hB : IsSubtreeSet G B)
    (hx : (G.neighborSet x).Subsingleton) (hAx : A ≠ {x}) (hBx : B ≠ {x})
    (hd : Disjoint {a : ({x}ᶜ : Set V) | a.val ∈ A}
      {a : ({x}ᶜ : Set V) | a.val ∈ B}) : Disjoint A B := by
  apply Set.disjoint_left.mpr
  intro z hzA hzB
  by_cases hzx : z = x
  · subst z
    obtain ⟨a, ha, hxa⟩ := hA.exists_neighbor hzA hAx
    obtain ⟨b, hb, hxb⟩ := hB.exists_neighbor hzB hBx
    have hab : a = b := hx hxa hxb
    have hbA : b ∈ A := hab ▸ ha
    exact (Set.disjoint_left.mp hd)
      (show (⟨b, by simpa using hxb.ne.symm⟩ : ({x}ᶜ : Set V)).val ∈ A from hbA) hb
  · exact (Set.disjoint_left.mp hd)
      (show (⟨z, by simpa using hzx⟩ : ({x}ᶜ : Set V)).val ∈ A from hzA) hzB
private theorem forest_packing_cover_aux (n : ℕ) :
    ∀ {V : Type} [Fintype V], Fintype.card V = n →
      ∀ {ι : Type} (G : SimpleGraph V) (A : ι → Set V),
        G.IsAcyclic → (∀ i, IsSubtreeSet G (A i)) →
        ∃ (I : Finset ι) (X : Finset V), X.card = I.card ∧
          (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i) (A j)) ∧
          ∀ i, ∃ x ∈ X, x ∈ A i := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ hn ι G A hG hA
    by_cases hnon : Nonempty V
    · let := hnon
      obtain ⟨x, hx⟩ := exists_leaf_of_finite_forest hG
      let W := ({x}ᶜ : Set V)
      let : Fintype W := Fintype.ofFinite W
      have hcard : Fintype.card W < n := by
        rw [← hn]
        exact Fintype.card_subtype_lt (x := x) (by simp [W])
      let eV : W ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
      have hnotX : ∀ X : Finset W, x ∉ X.map eV := by
        intro X hmem
        obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hmem
        exact y.property (mem_singleton_iff.mpr hy)
      by_cases hsing : ∃ i, A i = {x}
      · obtain ⟨i₀, hi₀⟩ := hsing
        let J := {i : ι // x ∉ A i}
        let eI : J ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
        have hJ : ∀ j : J, A j.val ≠ {x} := by
          intro j h
          exact j.property (h ▸ mem_singleton x)
        obtain ⟨I, X, hsize, hdisj, hcover⟩ :=
          ih (Fintype.card W) hcard rfl (G.induce W)
            (fun j : J => {w | w.val ∈ A j.val})
            (hG.induce W) (fun j => (hA j.val).remove_leaf hx (hJ j))
        have hnotI : i₀ ∉ I.map eI := by
          intro hmem
          obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hmem
          have hj₀ : j.val = i₀ := hj
          exact j.property (hj₀.symm ▸ (hi₀ ▸ mem_singleton x))
        refine ⟨insert i₀ (I.map eI), insert x (X.map eV), ?_, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem (hnotX X),
            Finset.card_insert_of_notMem hnotI, Finset.card_map, Finset.card_map, hsize]
        · intro i hi j hj hij
          rcases Finset.mem_insert.mp hi with rfl | hi
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp
              ((Finset.mem_insert.mp hj).resolve_left (Ne.symm hij))
            rw [hi₀, disjoint_singleton_left]
            exact j.property
          · obtain ⟨i, hiI, rfl⟩ := Finset.mem_map.mp hi
            rcases Finset.mem_insert.mp hj with rfl | hj
            · rw [hi₀, disjoint_singleton_right]
              exact i.property
            · obtain ⟨j, hjI, rfl⟩ := Finset.mem_map.mp hj
              apply disjoint_of_disjoint_remove_leaf (hA i.val) (hA j.val) hx (hJ i) (hJ j)
              exact hdisj i hiI j hjI (fun h => hij (congrArg Subtype.val h))
        · intro i
          by_cases hxi : x ∈ A i
          · exact ⟨x, Finset.mem_insert_self _ _, hxi⟩
          · obtain ⟨w, hw, hwA⟩ := hcover ⟨i, hxi⟩
            exact ⟨w.val, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨w, hw, rfl⟩), hwA⟩
      · have hne : ∀ i, A i ≠ {x} := by
          intro i hi
          exact hsing ⟨i, hi⟩
        obtain ⟨I, X, hsize, hdisj, hcover⟩ :=
          ih (Fintype.card W) hcard rfl (G.induce W)
            (fun i : ι => {w | w.val ∈ A i})
            (hG.induce W) (fun i => (hA i).remove_leaf hx (hne i))
        refine ⟨I, X.map eV, ?_, ?_, ?_⟩
        · rw [Finset.card_map, hsize]
        · intro i hi j hj hij
          exact disjoint_of_disjoint_remove_leaf (hA i) (hA j) hx (hne i) (hne j)
            (hdisj i hi j hj hij)
        · intro i
          obtain ⟨w, hw, hwA⟩ := hcover i
          exact ⟨w.val, Finset.mem_map.mpr ⟨w, hw, rfl⟩, hwA⟩
    · refine ⟨∅, ∅, rfl, ?_, ?_⟩
      · intro i hi
        exact False.elim (Finset.notMem_empty i hi)
      · intro i
        obtain ⟨x, _⟩ := (hA i).1
        exact False.elim (hnon ⟨x⟩)
theorem forest_packing_cover {V : Type} [Finite V] {ι : Type}
    (G : SimpleGraph V) (A : ι → Set V)
    (hG : G.IsAcyclic) (hA : ∀ i, IsSubtreeSet G (A i)) :
    ∃ (I : Finset ι) (X : Finset V), X.card = I.card ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i) (A j)) ∧
      ∀ i, ∃ x ∈ X, x ∈ A i := by
  classical
  let := Fintype.ofFinite V
  exact forest_packing_cover_aux (Fintype.card V) rfl G A hG hA
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set SimpleGraph

structure MarkedPath {V : Type} (G : SimpleGraph V) (Y : Set V) where
  start : V
  finish : V
  start_mem : start ∈ Y
  finish_mem : finish ∈ Y
  ne : start ≠ finish
  path : G.Path start finish
  marked : ∀ z ∈ path.val.support, z ∈ Y → z = start ∨ z = finish
theorem exists_path_first_hit {V : Type} {G : SimpleGraph V} {a b : V}
    {X U : Set V} (p : G.Walk a b) (hb : b ∈ X)
    (hU : ∀ z ∈ p.support, z ∈ U) :
    ∃ x ∈ X, ∃ q : G.Path a x,
      (∀ z ∈ q.val.support, z ∈ U) ∧
      ∀ z ∈ q.val.support, z ∈ X → z = x := by
  classical
  let P : (Σ x, G.Path a x) → Prop := fun q =>
    q.1 ∈ X ∧ ∀ z ∈ q.2.val.support, z ∈ U
  obtain ⟨q, hq⟩ := exists_minimalFor_of_wellFoundedLT P
    (fun q => q.2.val.length)
    ⟨⟨b, p.toPath⟩, hb, fun z hz => hU z (p.support_toPath_subset_support hz)⟩
  refine ⟨q.1, hq.1.1, q.2, hq.1.2, ?_⟩
  intro z hz hzX
  by_contra hne
  let r : G.Path a z := ⟨q.2.val.takeUntil z hz, q.2.isPath.takeUntil hz⟩
  have hr : P ⟨z, r⟩ :=
    ⟨hzX, fun w hw => hq.1.2 w (q.2.val.support_takeUntil_subset_support hz hw)⟩
  have hlt : r.val.length < q.2.val.length := Walk.length_takeUntil_lt_length hz hne
  have hle := hq.2 hr hlt.le
  change q.2.val.length ≤ r.val.length at hle
  omega
theorem exists_markedPath_in_walk {V : Type} {G : SimpleGraph V} {Y : Set V}
    {a b : V} (p : G.Walk a b) (ha : a ∈ Y) (hb : b ∈ Y) (hne : a ≠ b) :
    ∃ q : MarkedPath G Y, ∀ z ∈ q.path.val.support, z ∈ p.support := by
  obtain ⟨z, ⟨hzY, hza⟩, q, hsub, hhit⟩ :=
    exists_path_first_hit (X := Y \ {a}) (U := {z | z ∈ p.support}) p
      ⟨hb, by simpa using hne.symm⟩ (fun _ h => h)
  refine ⟨⟨a, z, ha, hzY, ?_, q, ?_⟩, hsub⟩
  · exact fun h => hza (mem_singleton_iff.mpr h.symm)
  · intro w hw hwY
    by_cases hwa : w = a
    · exact Or.inl hwa
    · exact Or.inr (hhit w hw ⟨hwY, by simpa using hwa⟩)
theorem walk_isSubtreeSet {V : Type} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) : IsSubtreeSet G {z | z ∈ p.support} := by
  classical
  refine ⟨⟨a, p.start_mem_support⟩, ?_⟩
  intro x hx y hy
  let q := (p.takeUntil x hx).reverse.append (p.takeUntil y hy)
  refine ⟨q.toPath.val, q.toPath.isPath, ?_⟩
  intro z hz
  have hzq := q.support_toPath_subset_support hz
  change z ∈ ((p.takeUntil x hx).reverse.append (p.takeUntil y hy)).support at hzq
  rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hzq
  rcases hzq with hzq | hzq
  · exact p.support_takeUntil_subset_support hx hzq
  · exact p.support_takeUntil_subset_support hy hzq
theorem marked_cover_meets_walk {V : Type} {G : SimpleGraph V} {Y X : Set V}
    (hX : ∀ q : MarkedPath G Y, ∃ x ∈ X, x ∈ q.path.val.support)
    {a b : V} (p : G.Walk a b) (ha : a ∈ Y) (hb : b ∈ Y) (hne : a ≠ b) :
    ∃ x ∈ X, x ∈ p.support := by
  obtain ⟨q, hsub⟩ := exists_markedPath_in_walk p ha hb hne
  obtain ⟨x, hxX, hxq⟩ := hX q
  exact ⟨x, hxX, hsub x hxq⟩
theorem first_hit_prefix_avoids {V : Type} [DecidableEq V] {G : SimpleGraph V} {X : Set V}
    {a x z : V} (p : G.Path a x)
    (hfirst : ∀ w ∈ p.val.support, w ∈ X → w = x)
    (hz : z ∈ p.val.support) (hzx : z ≠ x) :
    ∀ w ∈ (p.val.takeUntil z hz).support, w ∉ X := by
  intro w hw hwX
  have hwx := hfirst w (p.val.support_takeUntil_subset_support hz hw) hwX
  subst w
  exact Walk.endpoint_notMem_support_takeUntil p.isPath hz hzx.symm hw
theorem first_hit_path_marked_only_at_ends
    {V : Type} {G : SimpleGraph V} {Y X : Set V}
    (hX : ∀ q : MarkedPath G Y, ∃ x ∈ X, x ∈ q.path.val.support)
    {a x : V} (ha : a ∈ Y) (p : G.Path a x)
    (hfirst : ∀ w ∈ p.val.support, w ∈ X → w = x) :
    ∀ z ∈ p.val.support, z ∈ Y → z = a ∨ z = x := by
  classical
  intro z hz hzY
  by_cases hza : z = a
  · exact Or.inl hza
  · by_cases hzx : z = x
    · exact Or.inr hzx
    · obtain ⟨w, hwX, hw⟩ := marked_cover_meets_walk hX
        (p.val.takeUntil z hz) ha hzY (Ne.symm hza)
      exact False.elim (first_hit_prefix_avoids p hfirst hz hzx w hw hwX)
theorem first_hit_paths_inter_eq
    {V : Type} {G : SimpleGraph V} {Y X : Set V}
    (hX : ∀ q : MarkedPath G Y, ∃ x ∈ X, x ∈ q.path.val.support)
    {a b x : V} (ha : a ∈ Y) (hb : b ∈ Y) (hab : a ≠ b)
    (p : G.Path a x) (q : G.Path b x)
    (hp : ∀ w ∈ p.val.support, w ∈ X → w = x)
    (hq : ∀ w ∈ q.val.support, w ∈ X → w = x) :
    {z | z ∈ p.val.support} ∩ {z | z ∈ q.val.support} = {x} := by
  classical
  apply Set.Subset.antisymm
  · rintro z ⟨hzp, hzq⟩
    apply mem_singleton_iff.mpr
    by_contra hzx
    let r := (p.val.takeUntil z hzp).append (q.val.takeUntil z hzq).reverse
    obtain ⟨w, hwX, hw⟩ := marked_cover_meets_walk hX r ha hb hab
    change w ∈ ((p.val.takeUntil z hzp).append (q.val.takeUntil z hzq).reverse).support at hw
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hw
    rcases hw with hw | hw
    · exact first_hit_prefix_avoids p hp hzp hzx w hw hwX
    · exact first_hit_prefix_avoids q hq hzq hzx w hw hwX
  · rintro z rfl
    exact ⟨p.val.end_mem_support, q.val.end_mem_support⟩
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set SimpleGraph

theorem forest_marked_paths_or_fan
    {V : Type} [Finite V] (G : SimpleGraph V) (Y : Set V) (μ τ : ℕ)
    (hG : G.IsAcyclic)
    (hcomp : ∀ y ∈ Y, ∃ z ∈ Y, z ≠ y ∧ G.Reachable y z)
    (hcount : τ * (μ - 1) < Y.ncard) :
    (∃ Q : Fin μ → MarkedPath G Y,
      Pairwise (fun i j => Disjoint {z | z ∈ (Q i).path.val.support}
        {z | z ∈ (Q j).path.val.support})) ∨
    (∃ (x : V) (s : Fin τ → V) (P : ∀ i, G.Path (s i) x),
      Function.Injective s ∧
      (∀ i j, i ≠ j → {z | z ∈ (P i).val.support} ∩
        {z | z ∈ (P j).val.support} = {x}) ∧
      ∀ i, s i ∈ Y ∧ s i ≠ x ∧
        ∀ z ∈ (P i).val.support, z ∈ Y → z = x ∨ z = s i) := by
  classical
  obtain ⟨I, X, hsize, hdisj, hcover⟩ :=
    forest_packing_cover G (fun q : MarkedPath G Y => {z | z ∈ q.path.val.support})
      hG (fun q => walk_isSubtreeSet q.path.val)
  by_cases hlarge : μ ≤ I.card
  · obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset
      (α := Fin μ) (s := I) (by simpa using hlarge)
    refine Or.inl ⟨e, ?_⟩
    intro i j hij
    exact hdisj (e i) (he ⟨i, rfl⟩) (e j) (he ⟨j, rfl⟩) (e.injective.ne hij)
  · have hsmall : X.card ≤ μ - 1 := by omega
    have hX : ∀ q : MarkedPath G Y,
        ∃ x ∈ (X : Set V), x ∈ q.path.val.support := hcover
    have hpaths : ∀ y : Y, ∃ x ∈ (X : Set V), ∃ p : G.Path y.val x,
        ∀ z ∈ p.val.support, z ∈ (X : Set V) → z = x := by
      intro y
      obtain ⟨z, hz, hzy, ⟨r⟩⟩ := hcomp y.val y.property
      obtain ⟨w, hwX, hwr⟩ := marked_cover_meets_walk hX r y.property hz hzy.symm
      obtain ⟨x, hx, p, _, hfirst⟩ := exists_path_first_hit
        (X := (X : Set V)) (U := univ) (r.takeUntil w hwr) hwX (by simp)
      exact ⟨x, hx, p, hfirst⟩
    choose f hf p hp using hpaths
    have hY : Y.Finite := Set.toFinite Y
    obtain ⟨y₀, hy₀⟩ := (ncard_pos hY).mp (lt_of_le_of_lt (Nat.zero_le _) hcount)
    let f' : V → V := fun y => if hy : y ∈ Y then f ⟨y, hy⟩ else f ⟨y₀, hy₀⟩
    have hf' : ∀ y ∈ Y, f' y ∈ (X : Set V) := by
      intro y hy
      simpa only [f', dif_pos hy] using hf ⟨y, hy⟩
    have hnum : τ * (X : Set V).ncard < Y.ncard := by
      simpa only [Set.ncard_coe_finset] using
        lt_of_le_of_lt (Nat.mul_le_mul_left τ hsmall) hcount
    obtain ⟨x, _, Y', hY'Y, hY'card, hY'f⟩ :=
      exists_many_marked_vertices_at_one_vertex X.finite_toSet hY hf' hnum
    let B := Y' \ {x}
    have hB : B.Finite := (hY.subset hY'Y).sdiff
    have hBcard : τ ≤ B.ncard := by
      have hsub := ncard_le_ncard_sdiff_add_ncard Y' {x} (finite_singleton x)
      rw [ncard_singleton] at hsub
      dsimp only [B]
      omega
    obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset
      (α := Fin τ) (s := hB.toFinset) (by
        rw [Fintype.card_fin, ← ncard_eq_toFinset_card B hB]
        exact hBcard)
    have heB : ∀ i, e i ∈ B := fun i => hB.mem_toFinset.mp (he ⟨i, rfl⟩)
    have heY : ∀ i, e i ∈ Y := fun i => hY'Y (heB i).1
    have hfx : ∀ i, f ⟨e i, heY i⟩ = x := by
      intro i
      simpa only [f', dif_pos (heY i)] using hY'f (e i) (heB i).1
    have hP : ∀ i, ∃ q : G.Path (e i) x,
        ∀ z ∈ q.val.support, z ∈ (X : Set V) → z = x := by
      intro i
      have h : ∃ q : G.Path (e i) (f ⟨e i, heY i⟩),
          ∀ z ∈ q.val.support, z ∈ (X : Set V) → z = f ⟨e i, heY i⟩ :=
        ⟨p ⟨e i, heY i⟩, hp ⟨e i, heY i⟩⟩
      rw [hfx i] at h
      exact h
    choose P hP using hP
    refine Or.inr ⟨x, e, P, e.injective, ?_, ?_⟩
    · intro i j hij
      exact first_hit_paths_inter_eq hX (heY i) (heY j) (e.injective.ne hij)
        (P i) (P j) (hP i) (hP j)
    · intro i
      refine ⟨heY i, ?_, ?_⟩
      · exact fun h => (heB i).2 (mem_singleton_iff.mpr h)
      · intro z hz hzY
        exact (first_hit_path_marked_only_at_ends hX (heY i) (P i) (hP i) z hz hzY).symm
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set SimpleGraph

theorem exists_minimal_marked_forest {V : Type} [Finite V]
    (G : SimpleGraph V) (Y : Set V) :
    ∃ F ≤ G, F.IsAcyclic ∧
      ∀ a ∈ Y, ∀ b ∈ Y, G.Reachable a b → F.Reachable a b := by
  classical
  let := Fintype.ofFinite V
  let P : SimpleGraph V → Prop := fun F =>
    F ≤ G ∧ ∀ a ∈ Y, ∀ b ∈ Y, G.Reachable a b → F.Reachable a b
  obtain ⟨F, hF⟩ := exists_minimalFor_of_wellFoundedLT P
    (fun F => F.edgeFinset.card) ⟨G, le_rfl, fun _ _ _ _ h => h⟩
  obtain ⟨H, hHF, hH, hreach⟩ := F.exists_isAcyclic_reachable_eq_le
  have hHP : P H := by
    refine ⟨hHF.trans hF.1.1, ?_⟩
    intro a ha b hb hab
    rw [hreach]
    exact hF.1.2 a ha b hb hab
  have hcard := hF.2 hHP (Finset.card_le_card (edgeFinset_mono hHF))
  have heq : H.edgeFinset = F.edgeFinset :=
    Finset.eq_of_subset_of_card_le (edgeFinset_mono hHF) hcard
  have hFH : F ≤ H := edgeFinset_subset_edgeFinset.mp (le_of_eq heq.symm)
  have hFH_eq : F = H := le_antisymm hFH hHF
  exact ⟨F, hF.1.1, hFH_eq ▸ hH, hF.1.2⟩
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set Graph SimpleGraph GraphMinor.Surface GraphMinor.GM09

theorem exists_graph_path_of_vertex_forest_path
    {α : Type} {β : Type} (G : Graph α β)
    (hV : V(G).Finite) (hE : E(G).Finite)
    {F : SimpleGraph V(G)}
    (hF : F ≤ (Hypergraph.ofGraph G hV hE).skeleton.induce V(G))
    {a b : V(G)} (p : F.Path a b) :
    ∃ R : Graph α β, IsGraphPathWithEnds G R a.val b.val ∧
      V(R) = Subtype.val '' {z | z ∈ p.val.support} := by
  let f : F →g (Hypergraph.ofGraph G hV hE).skeleton :=
    ⟨Subtype.val, fun h => hF h⟩
  have hp : (p.val.map f).IsPath := p.isPath.map Subtype.val_injective
  obtain ⟨R, hR, hverts⟩ := exists_isGraphPathWithEnds_of_skeleton_isPath
    hV hE a.property (p.val.map f) hp
  have hsupp : (p.val.map f).support = p.val.support.map Subtype.val :=
    SimpleGraph.Walk.support_map f p.val
  refine ⟨R, hR, ?_⟩
  rw [hverts, hsupp]
  ext z
  exact List.mem_map
theorem theorem_5_3_proof : GM16Theorem53Statement := by
  classical
  intro α β G Y μ τ hV hE hYG hcomp hcount
  let U := V(G)
  let : Finite U := hV.to_subtype
  let K := (Hypergraph.ofGraph G hV hE).skeleton.induce V(G)
  let Y₀ : Set U := {y | y.val ∈ Y}
  have hYcard : Y₀.ncard = Y.ncard := by
    apply Set.ncard_congr (fun y _ => y.val)
    · intro y hy
      exact hy
    · intro a b _ _ hab
      exact Subtype.ext hab
    · intro y hy
      exact ⟨⟨y, hYG hy⟩, hy, rfl⟩
  have hKcomp : ∀ y ∈ Y₀, ∃ z ∈ Y₀, z ≠ y ∧ K.Reachable y z := by
    intro y hy
    obtain ⟨z, hz, hzy, hreach⟩ := hcomp y.val hy
    obtain ⟨w⟩ := skeleton_reachable_of_reflTransGen_adj hV hE hreach
    obtain ⟨W, hW⟩ := exists_graphWalk_of_skeleton_walk hV hE y.property w
    have hsupp : ∀ x ∈ w.support, x ∈ V(G) := by
      intro x hx
      apply W.mem_vertexSet_of_mem_support
      rwa [hW]
    refine ⟨⟨z, hYG hz⟩, hz, ?_, ⟨w.induce V(G) hsupp⟩⟩
    exact fun h => hzy (congrArg Subtype.val h)
  obtain ⟨F, hFK, hF, hconn⟩ := exists_minimal_marked_forest K Y₀
  have hFcomp : ∀ y ∈ Y₀, ∃ z ∈ Y₀, z ≠ y ∧ F.Reachable y z := by
    intro y hy
    obtain ⟨z, hz, hzy, hr⟩ := hKcomp y hy
    exact ⟨z, hz, hzy, hconn y hy z hz hr⟩
  have hnum : τ * (μ - 1) < Y₀.ncard := hYcard.symm ▸ hcount
  rcases forest_marked_paths_or_fan F Y₀ μ τ hF hFcomp hnum with
    ⟨Q, hQdisj⟩ | ⟨x, s, P, hs, hPinter, hPmarked⟩
  · have hlift := fun i => exists_graph_path_of_vertex_forest_path G hV hE hFK (Q i).path
    choose R hR hverts using hlift
    refine Or.inl ⟨R, fun i => (Q i).start.val, fun i => (Q i).finish.val, ?_, ?_⟩
    · intro i j hij
      apply Set.disjoint_left.mpr
      intro z hzi hzj
      rw [hverts i] at hzi
      rw [hverts j] at hzj
      obtain ⟨a, ha, rfl⟩ := hzi
      obtain ⟨b, hb, hba⟩ := hzj
      have hba' : b = a := Subtype.ext hba
      exact (Set.disjoint_left.mp (hQdisj hij)) ha (hba' ▸ hb)
    · intro i
      refine ⟨(Q i).start_mem, (Q i).finish_mem,
        fun h => (Q i).ne (Subtype.ext h), hR i, Set.Subset.antisymm ?_ ?_⟩
      · rintro z ⟨hzR, hzY⟩
        rw [hverts i] at hzR
        obtain ⟨a, ha, rfl⟩ := hzR
        rcases (Q i).marked a ha hzY with h | h
        · exact Or.inl (congrArg Subtype.val h)
        · exact Or.inr (mem_singleton_iff.mpr (congrArg Subtype.val h))
      · rintro z (rfl | hz)
        · exact ⟨IsGraphPathWithEnds.left_mem (hR i), (Q i).start_mem⟩
        · have hz' := mem_singleton_iff.mp hz
          subst z
          exact ⟨IsGraphPathWithEnds.right_mem (hR i), (Q i).finish_mem⟩
  · have hlift := fun i => exists_graph_path_of_vertex_forest_path G hV hE hFK (P i)
    choose R hR hverts using hlift
    have hinter : ∀ i j, i ≠ j → V(R i) ∩ V(R j) = {x.val} := by
      intro i j hij
      apply Set.Subset.antisymm
      · rintro z ⟨hzi, hzj⟩
        rw [hverts i] at hzi
        rw [hverts j] at hzj
        obtain ⟨a, ha, rfl⟩ := hzi
        obtain ⟨b, hb, hba⟩ := hzj
        have hba' : b = a := Subtype.ext hba
        have hai : a ∈ ({x} : Set U) := hPinter i j hij ▸ ⟨ha, hba' ▸ hb⟩
        exact mem_singleton_iff.mpr (congrArg Subtype.val (mem_singleton_iff.mp hai))
      · rintro z rfl
        exact ⟨IsGraphPathWithEnds.right_mem (hR i), IsGraphPathWithEnds.right_mem (hR j)⟩
    refine Or.inr ⟨x.val, R, fun i => (s i).val, x.property, ?_, ?_⟩
    · intro i j hij
      refine ⟨hinter i j hij, ?_⟩
      apply disjoint_edgeSet_of_inter_singleton (hR i) (IsGraphPathWithEnds.le (hR j))
      exact (hinter i j hij).subset
    · intro i
      refine ⟨(hPmarked i).1, fun h => (hPmarked i).2.1 (Subtype.ext h),
        IsGraphPathWithEnds.symm (hR i), ?_⟩
      rintro z ⟨hzR, hzY⟩
      rw [hverts i] at hzR
      obtain ⟨a, ha, rfl⟩ := hzR
      rcases (hPmarked i).2.2 a ha hzY with h | h
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (mem_singleton_iff.mpr (congrArg Subtype.val h))
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set Graph GraphMinor.GM09

theorem spoke_ends_injective
    {α : Type} {β : Type} {G : Graph α β} {v : α}
    {n : ℕ} {P : Fin n → Graph α β} {u : Fin n → α}
    (hP : ∀ i, u i ≠ v ∧ IsGraphPathWithEnds G (P i) v (u i))
    (hinter : ∀ i j, i ≠ j → V(P i) ∩ V(P j) = {v}) :
    Function.Injective u := by
  intro i j heq
  by_contra hne
  have hui : u i ∈ V(P j) := heq ▸ (hP j).2.right_mem
  have : u i ∈ ({v} : Set α) :=
    hinter i j hne ▸ ⟨(hP i).2.right_mem, hui⟩
  exact (hP i).1 (mem_singleton_iff.mp this)
theorem exists_two_spoke_ends_outside
    {α : Type} {n m : ℕ} {u : Fin n → α} {Y : Set α}
    (hu : Function.Injective u) (hY : Y.Finite)
    (hcard : Y.ncard ≤ 5 * m) (hn : 5 * m + 2 ≤ n) :
    ∃ i j, i ≠ j ∧ u i ∉ Y ∧ u j ∉ Y := by
  have hrange : (range u).ncard = n := by
    simpa using ncard_range_of_injective hu
  have hcount := ncard_le_ncard_sdiff_add_ncard (range u) Y hY
  have htwo : 1 < (range u \ Y).ncard := by omega
  obtain ⟨a, ⟨⟨i, rfl⟩, hi⟩, b, ⟨⟨j, rfl⟩, hj⟩, hab⟩ :=
    (one_lt_ncard ((finite_range u).sdiff)).mp htwo
  exact ⟨i, j, fun h => hab (congrArg u h), hi, hj⟩
theorem theorem_5_4_of_two_avoiding_spokes
    {α : Type} {β : Type} {G P P' : Graph α β} {v a b : α}
    {m : ℕ} {Q : Fin m → Graph α β} {s t : Fin m → α} {Z : Set α}
    (hP : IsGraphPathWithEnds G P v a)
    (hP' : IsGraphPathWithEnds G P' v b)
    (hav : a ≠ v) (hPP' : V(P) ∩ V(P') = {v})
    (ha : a ∈ Z) (hb : b ∈ Z)
    (hQ : ∀ j, IsGraphPathWithEnds G (Q j) (s j) (t j))
    (hst : ∀ j, s j ∈ Z ∧ t j ∈ Z ∧ s j ≠ t j)
    (hdisj : Pairwise (fun i j => Disjoint V(Q i) V(Q j)))
    (hPQ : ∀ j, Disjoint V(P) V(Q j))
    (hP'Q : ∀ j, Disjoint V(P') V(Q j)) :
    ∃ (R : Fin (m + 1) → Graph α β) (x y : Fin (m + 1) → α),
      Pairwise (fun i j => Disjoint V(R i) V(R j)) ∧
      ∀ i, x i ∈ Z ∧ y i ∈ Z ∧ x i ≠ y i ∧
        IsGraphPathWithEnds G (R i) (x i) (y i) := by
  have hab : a ≠ b := by
    intro hab
    have haP' : a ∈ V(P') := hab ▸ hP'.right_mem
    have : a ∈ ({v} : Set α) := hPP' ▸ ⟨hP.right_mem, haP'⟩
    exact hav (mem_singleton_iff.mp this)
  let L := subgraphUnion G P P'
  have hL : IsGraphPathWithEnds G L a b := hP.symm.subgraphUnion hP' hPP'
  have hLQ : ∀ j, Disjoint V(L) V(Q j) := by
    intro j
    rw [vertexSet_subgraphUnion, disjoint_union_left]
    exact ⟨hPQ j, hP'Q j⟩
  refine ⟨Fin.cons L Q, Fin.cons a s, Fin.cons b t, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · intro hij
        exact False.elim (hij rfl)
      · intro _
        exact hLQ j
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · intro _
        exact (hLQ i).symm
      · intro hij
        exact hdisj (fun h => hij (congrArg Fin.succ h))
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨ha, hb, hab, hL⟩
    · exact ⟨(hst j).1, (hst j).2.1, (hst j).2.2, hQ j⟩
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set Graph GraphMinor.Surface GraphMinor.GM09

theorem theorem_5_4_proof : GM16Theorem54Statement := by
  classical
  intro α β G v n m P u Q s t hV hE hv hP hPP hQ hst hQQ hn
  dsimp only
  let Z := range u ∪ range s ∪ range t
  let H := subgraphSUnion G (range P ∪ range Q)
  let D := deleteVertices H {v}
  have hfamily : ∀ R ∈ range P ∪ range Q, R ≤ G := by
    rintro R (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact (hP i).2.le
    · exact (hQ j).2.le
  have hHG : H ≤ G := subgraphSUnion_le hfamily
  have hDH : D ≤ H := deleteVertices_le H {v}
  have hDG : D ≤ G := hDH.trans hHG
  have hDV : V(D).Finite := hV.subset hDG.vertexSet_mono
  have hDE : E(D).Finite := hE.subset hDG.edgeSet_mono
  have hPH : ∀ i, IsGraphPathWithEnds H (P i) v (u i) := fun i =>
    (hP i).2.of_le (le_subgraphSUnion hfamily (Or.inl ⟨i, rfl⟩))
  have hQH : ∀ j, IsGraphPathWithEnds H (Q j) (s j) (t j) := fun j =>
    (hQ j).2.of_le (le_subgraphSUnion hfamily (Or.inr ⟨j, rfl⟩))
  let Y : Set α := {y | y ∈ Z ∧ ∃ z ∈ Z, z ≠ y ∧ Nonempty (GraphWalk D y z)}
  have hYD : Y ⊆ V(D) := by
    rintro y ⟨_, z, _, _, ⟨W⟩⟩
    exact W.mem_vertexSet_of_mem_support W.start_mem_support
  have hYfin : Y.Finite := hDV.subset hYD
  have hcomp : ∀ y ∈ Y, ∃ z ∈ Y, z ≠ y ∧ Relation.ReflTransGen D.Adj y z := by
    rintro y ⟨hyZ, z, hzZ, hzy, ⟨W⟩⟩
    exact ⟨z, ⟨hzZ, y, hyZ, hzy.symm, ⟨W.reverse⟩⟩, hzy, graphWalk_adj_reachable W⟩
  have hdegree : ∀ x ∈ V(D), {z | D.Adj x z}.ncard ≤ 4 := by
    intro x hxD
    have hxv : x ≠ v := by
      have hx : x ∈ V(H) \ {v} := hxD
      exact fun h => hx.2 (mem_singleton_iff.mpr h)
    have hPu : ∀ i j, x ∈ V(P i) → x ∈ V(P j) → i = j := by
      intro i j hxi hxj
      by_contra hij
      have hx : x ∈ ({v} : Set α) := (hPP i j hij).1 ▸ ⟨hxi, hxj⟩
      exact hxv (mem_singleton_iff.mp hx)
    have hQu : ∀ i j, x ∈ V(Q i) → x ∈ V(Q j) → i = j := by
      intro i j hxi hxj
      by_contra hij
      exact (Set.disjoint_left.mp (hQQ hij)) hxi hxj
    have hHdegree := two_path_families_neighbors_ncard_le_four hV
      (fun i => (hP i).2) (fun j => (hQ j).2) hPu hQu
    change {z | H.Adj x z}.ncard ≤ 4 at hHdegree
    have hsub : {z | D.Adj x z} ⊆ {z | H.Adj x z} := by
      rintro z ⟨e, he⟩
      exact ⟨e, he.mono hDH⟩
    have hfin : {z | H.Adj x z}.Finite := hV.subset (by
      rintro z ⟨e, he⟩
      exact hHG.vertexSet_mono he.right_mem)
    exact (ncard_le_ncard hsub hfin).trans hHdegree
  by_cases hlarge : 5 * m < Y.ncard
  · have hcount : 5 * ((m + 1) - 1) < Y.ncard := by simpa using hlarge
    rcases theorem_5_3_proof D Y (m + 1) 5 hDV hDE hYD hcomp hcount with
      ⟨R, a, b, hdisj, hR⟩ | ⟨x, R, b, hxD, hinter, hR⟩
    · refine ⟨R, a, b, hdisj, ?_⟩
      intro i
      obtain ⟨ha, hb, hab, hp, _⟩ := hR i
      exact ⟨ha.1, hb.1, hab, hp.mono hDG⟩
    · have hfan := fan_card_le_neighbors_ncard hDV
        (fun i => ⟨(hR i).2.1, (hR i).2.2.1⟩)
        (fun i j hij => (hinter i j hij).1.subset)
      have hbound := hdegree x hxD
      omega
  · have hsmall : Y.ncard ≤ 5 * m := Nat.le_of_not_gt hlarge
    have huinj : Function.Injective u := spoke_ends_injective hP
      (fun i j hij => (hPP i j hij).1)
    obtain ⟨i, j, hij, hiY, hjY⟩ := exists_two_spoke_ends_outside huinj hYfin hsmall hn
    have havoid : ∀ i, u i ∉ Y → ∀ j, Disjoint V(P i) V(Q j) := by
      intro i hi j
      apply Set.disjoint_left.mpr
      intro w hwP hwQ
      obtain ⟨z, hz, hzu, hwalk⟩ := spoke_end_reaches_other_marked_end
        (hPH i) (hQH j) (hst j) (hQ j).1 ⟨w, hwP, hwQ⟩
      have hzZ : z ∈ Z := by
        rcases hz with rfl | hz
        · exact Or.inl (Or.inr ⟨j, rfl⟩)
        · have hzt := mem_singleton_iff.mp hz
          subst z
          exact Or.inr ⟨j, rfl⟩
      exact hi ⟨Or.inl (Or.inl ⟨i, rfl⟩), z, hzZ, hzu, hwalk⟩
    exact theorem_5_4_of_two_avoiding_spokes (hP i).2 (hP j).2 (hP i).1
      (hPP i j hij).1 (Or.inl (Or.inl ⟨i, rfl⟩)) (Or.inl (Or.inl ⟨j, rfl⟩))
      (fun k => (hQ k).2)
      (fun k => ⟨Or.inl (Or.inr ⟨k, rfl⟩), Or.inr ⟨k, rfl⟩, hst k⟩)
      hQQ (havoid i hiY) (havoid j hjY)
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set Graph GraphMinor.Surface GraphMinor.GM09 GraphMinor.GM14

theorem path_trim_marked
    {α : Type} {β : Type} {G P : Graph α β} {a b : α} {Z : Set α}
    (hP : IsGraphPathWithEnds G P a b) (ha : a ∈ Z) (hb : b ∈ Z) (hab : a ≠ b) :
    ∃ (c : α) (R : Graph α β), c ∈ Z ∧ a ≠ c ∧ R ≤ P ∧
      IsGraphPathWithEnds G R a c ∧ V(R) ∩ Z = {a, c} := by
  obtain ⟨c, ⟨_, hcZ, hca⟩, R, hRP, hR, hhit, _⟩ :=
    hP.exists_first_hit (S := Z \ {a}) ⟨b, hP.right_mem, hb, by simpa using hab.symm⟩
  have hRG := hR.mono hP.le
  refine ⟨c, R, hcZ, fun h => hca (mem_singleton_iff.mpr h.symm), hRP, hRG,
    Set.Subset.antisymm ?_ ?_⟩
  · rintro z ⟨hzR, hzZ⟩
    by_cases hza : z = a
    · exact Or.inl hza
    · have hz : z ∈ ({c} : Set α) := hhit ▸ ⟨hzR, hzZ, by simpa using hza⟩
      exact Or.inr hz
  · rintro z (rfl | hz)
    · exact ⟨hRG.left_mem, ha⟩
    · have hzc := mem_singleton_iff.mp hz
      subst z
      exact ⟨hRG.right_mem, hcZ⟩
theorem theorem_5_5_reroute
    {α : Type} {β : Type} {G H : Graph α β} {X : Set α}
    {x : α} {n m : ℕ} {P : Fin n → Graph α β} {u : Fin n → α}
    {Q : Fin m → Graph α β} {s t : Fin m → α}
    (hV : V(G).Finite) (hE : E(G).Finite) (hHG : H ≤ G)
    (hX : X.Finite) (_hxG : x ∈ V(G))
    (hP : ∀ i, u i ≠ x ∧ IsGraphPathWithEnds G (P i) x (u i))
    (hPu : ∀ i, u i ∈ V(H))
    (hPH : ∀ i, V(P i) ∩ V(H) = {u i})
    (hPP : ∀ i j, i ≠ j → V(P i) ∩ V(P j) = {x} ∧ Disjoint E(P i) E(P j))
    (hPX : ∀ i, V(P i) ∩ X = {x})
    (hQ : ∀ j, IsHPathWithEnds G H (Q j) (s j) (t j))
    (hQQ : Pairwise (fun i j => Disjoint V(Q i) V(Q j)))
    (hxQ : ∀ j, x ∉ V(Q j))
    (hcount : ((⋃ j, V(Q j)) ∩ X).ncard ≤ m)
    (hn : 5 * m + 2 ≤ n) :
    ∃ (R : Fin (m + 1) → Graph α β) (a b : Fin (m + 1) → α),
      (∀ i, IsHPathWithEnds G H (R i) (a i) (b i)) ∧
      Pairwise (fun i j => Disjoint V(R i) V(R j)) ∧
      ((⋃ i, V(R i)) ∩ X).ncard ≤ m + 1 ∧
      ∀ i, a i ∈ range u ∪ range s ∪ range t ∧ b i ∈ range u ∪ range s ∪ range t := by
  classical
  let Z := range u ∪ range s ∪ range t
  let J := subgraphSUnion G (range P ∪ range Q)
  have hfamily : ∀ R ∈ range P ∪ range Q, R ≤ G := by
    rintro R (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact (hP i).2.le
    · exact (hQ j).2.1.le
  have hJG : J ≤ G := subgraphSUnion_le hfamily
  have hPJ : ∀ i, IsGraphPathWithEnds J (P i) x (u i) := fun i =>
    (hP i).2.of_le (le_subgraphSUnion hfamily (Or.inl ⟨i, rfl⟩))
  have hQJ : ∀ j, IsGraphPathWithEnds J (Q j) (s j) (t j) := fun j =>
    (hQ j).2.1.of_le (le_subgraphSUnion hfamily (Or.inr ⟨j, rfl⟩))
  have hnpos : 0 < n := by omega
  let i₀ : Fin n := ⟨0, hnpos⟩
  have hxJ : x ∈ V(J) := (hPJ i₀).le.vertexSet_mono (hPJ i₀).left_mem
  obtain ⟨R₀, a, b₀, hdisj₀, hR₀⟩ := theorem_5_4_proof J x n m P u Q s t
    (hV.subset hJG.vertexSet_mono) (hE.subset hJG.edgeSet_mono) hxJ
    (fun i => ⟨(hP i).1, hPJ i⟩) hPP
    (fun j => ⟨hxQ j, hQJ j⟩) (fun j => (hQ j).2.2.1) hQQ hn
  have htrim : ∀ i, ∃ (b : α) (R : Graph α β), b ∈ Z ∧ a i ≠ b ∧ R ≤ R₀ i ∧
      IsGraphPathWithEnds J R (a i) b ∧ V(R) ∩ Z = {a i, b} := by
    intro i
    obtain ⟨ha, hb, hab, hp⟩ := hR₀ i
    exact path_trim_marked hp ha hb hab
  choose b R hb hab hRR hR hRZ using htrim
  have hZH : Z ⊆ V(H) := by
    rintro z ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · exact hPu i
    · exact (hQ j).2.2.2.1
    · exact (hQ j).2.2.2.2.1
  have hJH : V(J) ∩ V(H) ⊆ Z := by
    rintro z ⟨hzJ, hzH⟩
    obtain ⟨L, hL, hzL⟩ := mem_iUnion₂.mp hzJ
    rcases hL with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · have hzu := mem_singleton_iff.mp ((hPH i).subset ⟨hzL, hzH⟩)
      exact Or.inl (Or.inl ⟨i, hzu.symm⟩)
    · have hzst : z ∈ ({s j, t j} : Set α) := (hQ j).2.2.2.2.2.1 ▸ ⟨hzL, hzH⟩
      rcases hzst with hzs | hzt
      · exact Or.inl (Or.inr ⟨j, hzs.symm⟩)
      · exact Or.inr ⟨j, (mem_singleton_iff.mp hzt).symm⟩
  have hJedges : Disjoint E(J) E(H) := by
    apply Set.disjoint_left.mpr
    intro e heJ heH
    rw [edgeSet_subgraphSUnion hfamily] at heJ
    obtain ⟨L, hL, heL⟩ := mem_iUnion₂.mp heJ
    rcases hL with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · have hd := disjoint_edgeSet_of_inter_singleton (hP i).2 hHG (hPH i).subset
      exact (Set.disjoint_left.mp hd) heL heH
    · exact (Set.disjoint_left.mp (hQ j).2.2.2.2.2.2) heL heH
  have hRX : ((⋃ i, V(R i)) ∩ X).ncard ≤ m + 1 := by
    have hsub : (⋃ i, V(R i)) ∩ X ⊆ insert x ((⋃ j, V(Q j)) ∩ X) := by
      rintro z ⟨hzR, hzX⟩
      obtain ⟨i, hzi⟩ := mem_iUnion.mp hzR
      have hzJ := (hR i).le.vertexSet_mono hzi
      obtain ⟨L, hL, hzL⟩ := mem_iUnion₂.mp hzJ
      rcases hL with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · exact Or.inl (mem_singleton_iff.mp ((hPX j).subset ⟨hzL, hzX⟩))
      · exact Or.inr ⟨mem_iUnion.mpr ⟨j, hzL⟩, hzX⟩
    have hfin := (hX.subset (inter_subset_right (s := ⋃ j, V(Q j)))).insert x
    have hc := (ncard_le_ncard hsub hfin).trans (ncard_insert_le x ((⋃ j, V(Q j)) ∩ X))
    omega
  refine ⟨R, a, b, ?_, ?_, hRX, ?_⟩
  · intro i
    have ha : a i ∈ Z := (hR₀ i).1
    refine ⟨hHG, (hR i).mono hJG, hab i, hZH ha, hZH (hb i),
      Set.Subset.antisymm ?_ ?_, ?_⟩
    · rintro z ⟨hzR, hzH⟩
      exact (hRZ i).subset ⟨hzR, hJH ⟨(hR i).le.vertexSet_mono hzR, hzH⟩⟩
    · rintro z (rfl | hz)
      · exact ⟨(hR i).left_mem, hZH ha⟩
      · have hzb := mem_singleton_iff.mp hz
        subst z
        exact ⟨(hR i).right_mem, hZH (hb i)⟩
    · exact hJedges.mono_left (hR i).le.edgeSet_mono
  · intro i j hij
    exact (hdisj₀ hij).mono (hRR i).vertexSet_mono (hRR j).vertexSet_mono
  · intro i
    exact ⟨(hR₀ i).1, hb i⟩
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set Function Graph GraphMinor.Surface GraphMinor.GM11 GraphMinor.GM14 GraphMinor.GM15

theorem theorem_5_5_select_spokes
    {S : Type} [TopologicalSpace S] {α : Type} {β : Type}
    {G : Graph α β} {H : Drawing S} {η : SpanEmbedding H G}
    {d : Set S → Set S → ℕ} {x : α} {r μ m : ℕ}
    {P : Fin (8 * μ) → Graph α β} {ends : Fin (8 * μ) → S}
    (h : IsHorn G H η d x (2 * r) (8 * μ) P ends)
    {X : Set α} (hX : X.Finite) (hxX : x ∈ X) (hXcard : X.ncard = μ)
    {W : Set S} (hW : W.Finite) (hWH : W ⊆ H.V) (hWcard : W.ncard ≤ 2 * m)
    (hm : m < μ)
    (hsymm : ∀ a ∈ H.V, ∀ b ∈ H.V, d {a} {b} = d {b} {a})
    (htri : ∀ a ∈ H.V, ∀ b ∈ H.V, ∀ c ∈ H.V,
      d {a} {c} ≤ d {a} {b} + d {b} {c}) :
    ∃ f : Fin (5 * μ) ↪ Fin (8 * μ), ∀ i,
      V(P (f i)) ∩ X = {x} ∧ ∀ z ∈ W, r ≤ d {ends (f i)} {z} := by
  classical
  let bad : Set (Fin (8 * μ)) := {i | ∃ y ∈ X, y ∈ V(P i) ∧ y ≠ x}
  let near : Set (Fin (8 * μ)) := {i | ∃ z ∈ W, d {ends i} {z} < r}
  have hbad : bad.ncard ≤ μ - 1 := by
    let witness : Fin (8 * μ) → α := fun i =>
      if hi : i ∈ bad then (show ∃ y ∈ X, y ∈ V(P i) ∧ y ≠ x from hi).choose else x
    have hw : ∀ i ∈ bad, witness i ∈ X ∧ witness i ∈ V(P i) ∧ witness i ≠ x := by
      intro i hi
      dsimp only [witness]
      rw [dif_pos hi]
      exact (show ∃ y ∈ X, y ∈ V(P i) ∧ y ≠ x from hi).choose_spec
    have hinj : InjOn witness bad := by
      intro i hi j hj heq
      by_contra hij
      have hy : witness i ∈ V(P i) ∩ V(P j) :=
        ⟨(hw i hi).2.1, heq ▸ (hw j hj).2.1⟩
      rw [(h.2.2.2.2.1 i j hij).1] at hy
      exact (hw i hi).2.2 (mem_singleton_iff.mp hy)
    have hbound := ncard_le_ncard_of_injOn witness
      (fun i hi => show witness i ∈ X \ {x} from ⟨(hw i hi).1, (hw i hi).2.2⟩)
      hinj hX.sdiff
    have hcount := ncard_sdiff' (singleton_subset_iff.mpr hxX) hX
    rw [ncard_singleton, hXcard] at hcount
    omega
  have hnear : near.ncard ≤ W.ncard := by
    let witness : Fin (8 * μ) → S := fun i =>
      if hi : i ∈ near then (show ∃ z ∈ W, d {ends i} {z} < r from hi).choose else ends i
    have hw : ∀ i ∈ near, witness i ∈ W ∧ d {ends i} {witness i} < r := by
      intro i hi
      dsimp only [witness]
      rw [dif_pos hi]
      exact (show ∃ z ∈ W, d {ends i} {z} < r from hi).choose_spec
    have hinj : InjOn witness near := by
      intro i hi j hj heq
      by_contra hij
      have hbound := htri (ends i) (h.2.1 i) (witness i) (hWH (hw i hi).1)
        (ends j) (h.2.1 j)
      rw [hsymm (witness i) (hWH (hw i hi).1) (ends j) (h.2.1 j)] at hbound
      have hd := h.2.2.2.2.2 i j hij
      have hdi := (hw i hi).2
      have hdj := (hw j hj).2
      rw [← heq] at hdj
      omega
    exact ncard_le_ncard_of_injOn witness (fun i hi => (hw i hi).1) hinj hW
  let good : Set (Fin (8 * μ)) := univ \ (bad ∪ near)
  have hgood : 5 * μ ≤ good.ncard := by
    have hu := ncard_union_le bad near
    have hc := ncard_sdiff' (subset_univ (bad ∪ near)) (toFinite univ)
    have hall : (univ : Set (Fin (8 * μ))).ncard = 8 * μ := by simp
    change 5 * μ ≤ (univ \ (bad ∪ near)).ncard
    omega
  let : Fintype good := Fintype.ofFinite good
  have hcard : Fintype.card (Fin (5 * μ)) ≤ Fintype.card good := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact hgood
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨f.trans ⟨Subtype.val, Subtype.val_injective⟩, ?_⟩
  intro i
  have hi : (f i).val ∉ bad ∧ (f i).val ∉ near := by
    simpa only [good, mem_sdiff, mem_univ, true_and, mem_union, not_or] using (f i).property
  constructor
  · apply Set.Subset.antisymm
    · rintro y ⟨hyP, hyX⟩
      apply mem_singleton_iff.mpr
      by_contra hne
      exact hi.1 ⟨y, hyX, hyP, hne⟩
    · rintro y rfl
      exact ⟨(h.2.2.1 (f i).val).left_mem, hxX⟩
  · intro z hz
    exact Nat.le_of_not_gt (fun hd => hi.2 ⟨z, hz, hd⟩)
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set Function Graph GraphMinor.Surface GraphMinor.GM11 GraphMinor.GM14 GraphMinor.GM15

theorem theorem_5_5_claim_1
    {S : Type} [TopologicalSpace S] {α : Type} {β : Type}
    {G : Graph α β} {H : Drawing S} {η : SpanEmbedding H G}
    {d : Set S → Set S → ℕ} {X : Set α} {μ r : ℕ}
    (hV : V(G).Finite) (hE : E(G).Finite)
    (hX : X.Finite) (hXcard : X.ncard = μ)
    (hhorns : ∀ x ∈ X, ∃ (P : Fin (8 * μ) → Graph α β) (ends : Fin (8 * μ) → S),
      IsHorn G H η d x (2 * r) (8 * μ) P ends)
    (hsymm : ∀ a ∈ H.V, ∀ b ∈ H.V, d {a} {b} = d {b} {a})
    (htri : ∀ a ∈ H.V, ∀ b ∈ H.V, ∀ c ∈ H.V,
      d {a} {c} ≤ d {a} {b} + d {b} {c}) :
    ∀ m, m ≤ μ → ∃ (Q : Fin m → Graph α β) (s t : Fin m → S),
      (∀ i, s i ∈ H.V ∧ t i ∈ H.V ∧ s i ≠ t i) ∧
      (∀ i, IsHPathWithEnds G η.imageGraph (Q i) (η.vMap (s i)) (η.vMap (t i))) ∧
      Pairwise (fun i j => Disjoint V(Q i) V(Q j)) ∧
      ((⋃ i, V(Q i)) ∩ X).ncard ≤ m ∧
      ∀ a ∈ range s ∪ range t, ∀ b ∈ range s ∪ range t,
        a ≠ b → r ≤ d {a} {b} := by
  classical
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_, ?_⟩
    · simp
    · rintro a (⟨i, _⟩ | ⟨i, _⟩) <;> exact i.elim0
  | succ m ih =>
    intro hmμ
    have hm : m < μ := by omega
    obtain ⟨Q, s, t, hst, hQ, hQQ, hcount, hdist⟩ := ih (by omega)
    have hex : ∃ x ∈ X, x ∉ ⋃ j, V(Q j) := by
      by_contra h
      have hsub : X ⊆ (⋃ j, V(Q j)) ∩ X := by
        intro x hx
        refine ⟨?_, hx⟩
        by_contra hxQ
        exact h ⟨x, hx, hxQ⟩
      have hc := ncard_le_ncard hsub (hX.subset inter_subset_right)
      omega
    obtain ⟨x, hxX, hxQ⟩ := hex
    obtain ⟨P, ends, hhorn⟩ := hhorns x hxX
    let W := range s ∪ range t
    have hW : W.Finite := (finite_range s).union (finite_range t)
    have hWH : W ⊆ H.V := by
      rintro z (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact (hst i).1
      · exact (hst i).2.1
    have hWcard : W.ncard ≤ 2 * m := by
      have hs : (range s).ncard ≤ m := by
        rw [← image_univ]
        simpa using (ncard_image_le (f := s) (s := univ))
      have ht : (range t).ncard ≤ m := by
        rw [← image_univ]
        simpa using (ncard_image_le (f := t) (s := univ))
      have hc := ncard_union_le (range s) (range t)
      change (range s ∪ range t).ncard ≤ 2 * m
      omega
    obtain ⟨f, hf⟩ := theorem_5_5_select_spokes hhorn hX hxX hXcard hW hWH hWcard hm hsymm htri
    have hendsH : ∀ i, ends (f i) ∈ H.V := fun i => hhorn.2.1 (f i)
    have hPne : ∀ i, η.vMap (ends (f i)) ≠ x := by
      intro i h
      exact hhorn.1.2 (h ▸ η.bijOn_v.mapsTo (hendsH i))
    have hpair : ∀ i j, i ≠ j → V(P (f i)) ∩ V(P (f j)) = {x} ∧
        Disjoint E(P (f i)) E(P (f j)) := by
      intro i j hij
      exact hhorn.2.2.2.2.1 (f i) (f j) (f.injective.ne hij)
    have hxQi : ∀ j, x ∉ V(Q j) := fun j h => hxQ (mem_iUnion.mpr ⟨j, h⟩)
    obtain ⟨R, a, b, hR, hRR, hnewcount, hnewends⟩ := theorem_5_5_reroute
      hV hE η.imageGraph_le hX hhorn.1.1
      (fun i => ⟨hPne i, hhorn.2.2.1 (f i)⟩)
      (fun i => η.bijOn_v.mapsTo (hendsH i))
      (fun i => hhorn.2.2.2.1 (f i)) hpair (fun i => (hf i).1)
      hQ hQQ hxQi hcount (by omega : 5 * m + 2 ≤ 5 * μ)
    let A := range (fun i : Fin (5 * μ) => ends (f i)) ∪ W
    have hAH : A ⊆ H.V := by
      rintro z (⟨i, rfl⟩ | hz)
      · exact hendsH i
      · exact hWH hz
    have hAsep : ∀ z ∈ A, ∀ w ∈ A, z ≠ w → r ≤ d {z} {w} := by
      rintro z (⟨i, rfl⟩ | hz) w (⟨j, rfl⟩ | hw) hne
      · have hij : f i ≠ f j := fun h => hne (congrArg ends h)
        have hd := hhorn.2.2.2.2.2 (f i) (f j) hij
        change r ≤ d {ends (f i)} {ends (f j)}
        omega
      · exact (hf i).2 w hw
      · rw [hsymm z (hWH hz) (ends (f j)) (hendsH j)]
        exact (hf j).2 z hz
      · exact hdist z hz w hw hne
    have hlabels : ∀ z ∈ range (fun i : Fin (5 * μ) => η.vMap (ends (f i))) ∪
        range (fun j => η.vMap (s j)) ∪ range (fun j => η.vMap (t j)),
        ∃ y ∈ A, η.vMap y = z := by
      rintro z ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
      · exact ⟨ends (f i), Or.inl ⟨i, rfl⟩, rfl⟩
      · exact ⟨s j, Or.inr (Or.inl ⟨j, rfl⟩), rfl⟩
      · exact ⟨t j, Or.inr (Or.inr ⟨j, rfl⟩), rfl⟩
    have hsa := fun i => hlabels (a i) (hnewends i).1
    have htb := fun i => hlabels (b i) (hnewends i).2
    choose s' hs'A hs'a using hsa
    choose t' ht'A ht'b using htb
    have hR' : ∀ i, IsHPathWithEnds G η.imageGraph (R i)
        (η.vMap (s' i)) (η.vMap (t' i)) := by
      intro i
      rw [hs'a i, ht'b i]
      exact hR i
    refine ⟨R, s', t', ?_, hR', hRR, hnewcount, ?_⟩
    · intro i
      refine ⟨hAH (hs'A i), hAH (ht'A i), ?_⟩
      intro heq
      exact (hR' i).2.2.1 (congrArg η.vMap heq)
    · intro z hz w hw hne
      have hzA : z ∈ A := by
        rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · exact hs'A i
        · exact ht'A i
      have hwA : w ∈ A := by
        rcases hw with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · exact hs'A i
        · exact ht'A i
      exact hAsep z hzA w hwA hne
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set Function Graph GraphMinor.Surface GraphMinor.GM09 GraphMinor.GM11 GraphMinor.GM14 GraphMinor.GM15

theorem theorem_5_5_proof
     : GM16Theorem55Statement := by
  classical
  intro S _ _ hS hConn p
  let μ := p * (p - 1) / 2
  obtain ⟨r, hr, h52⟩ := paths52 hS hConn p
  refine ⟨2 * r, by omega, ?_⟩
  intro α β G θ_star T_star hT hAnimal
  obtain ⟨H, η, θ_span, T, d, X, Y, hAnim⟩ := hAnimal
  have hσ : 8 * μ ≤ 4 * p * (p - 1) := by
    calc
      8 * μ = 4 * (μ * 2) := by ring
      _ ≤ 4 * (p * (p - 1)) := Nat.mul_le_mul_left 4 (Nat.div_mul_le_self _ _)
      _ = 4 * p * (p - 1) := by ring
  have hAnim' : IsAnimal G T_star θ_star H η θ_span T d X Y μ 0 (2 * r) (8 * μ) :=
    hAnim.mono (by omega) le_rfl hσ
  obtain ⟨_, horder, hSpan, hMet, hXsub, hXcard, _, _, hhorns, _, _⟩ := hAnim'
  have hXfin : X.Finite := hT.finite_V.subset (fun x hx => (hXsub hx).1)
  obtain ⟨_, _, _, hsymm, htri, _⟩ := distance9 H θ_span T d hS hConn hMet
  have hsymV : ∀ a ∈ H.V, ∀ b ∈ H.V, d {a} {b} = d {b} {a} := by
    intro a ha b hb
    exact hsymm {a} ((Or.inl (Or.inl ⟨a, ha, rfl⟩))) {b} ((Or.inl (Or.inl ⟨b, hb, rfl⟩)))
  have htriV : ∀ a ∈ H.V, ∀ b ∈ H.V, ∀ c ∈ H.V,
      d {a} {c} ≤ d {a} {b} + d {b} {c} := by
    intro a ha b hb c hc
    exact htri {a} ((Or.inl (Or.inl ⟨a, ha, rfl⟩))) {b} ((Or.inl (Or.inl ⟨b, hb, rfl⟩)))
      {c} ((Or.inl (Or.inl ⟨c, hc, rfl⟩)))
  obtain ⟨Q, s, t, hst, hQ, hQQ, _, hdist⟩ := theorem_5_5_claim_1
    hT.finite_V hT.finite_E hXfin hXcard hhorns hsymV htriV μ le_rfl
  have hs : Injective s := by
    intro i j hij
    by_contra hne
    have hsi := IsGraphPathWithEnds.left_mem (hQ i).2.1
    have hsj := IsGraphPathWithEnds.left_mem (hQ j).2.1
    have heq := congrArg η.vMap hij
    exact (Set.disjoint_left.mp (hQQ hne)) hsi (heq ▸ hsj)
  have ht : Injective t := by
    intro i j hij
    by_contra hne
    have hti := IsGraphPathWithEnds.right_mem (hQ i).2.1
    have htj := IsGraphPathWithEnds.right_mem (hQ j).2.1
    have heq := congrArg η.vMap hij
    exact (Set.disjoint_left.mp (hQQ hne)) hti (heq ▸ htj)
  have hstdisj : Disjoint (range s) (range t) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨i, rfl⟩ ⟨j, htj⟩
    by_cases hij : i = j
    · subst j
      exact (hst i).2.2 htj.symm
    · have hsi := IsGraphPathWithEnds.left_mem (hQ i).2.1
      have htj' := IsGraphPathWithEnds.right_mem (hQ j).2.1
      have heq := congrArg η.vMap htj
      exact (Set.disjoint_left.mp (hQQ hij)) hsi (heq ▸ htj')
  exact h52 G θ_star θ_span T_star H η T d s t Q hSpan hMet (by omega)
    hst hs ht hstdisj hdist hQ hQQ
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set Function Topology
open Graph SimpleGraph GraphMinor.Hypergraph
open GraphMinor.Surface GraphMinor.GM09 GraphMinor.GM10 GraphMinor.GM11
  GraphMinor.GM14 GraphMinor.GM15

theorem theorem_6_1_of_7_1_and_7_2
     :
    GM16Theorem61Statement := by
  intro S _ _ hS hconn p τ χ δ φ ψ hφ hψ
  let φ' := max φ 3
  let ψ' := max ψ 3
  have hφ'3 : 3 ≤ φ' := le_max_right _ _
  have hψ'3 : 3 ≤ ψ' := le_max_right _ _
  obtain ⟨κ, lam, ρ, θ₂, hθ₂_pos, h72_prop⟩ := split72 hS hconn p φ' (2 * ψ')
  let θ' := max θ₂ p
  have hθ'_pos : 1 ≤ θ' := le_trans hθ₂_pos (le_max_left _ _)
  obtain ⟨θ, σ, hθ_pos, h71_prop⟩ := hair71 hS hconn τ χ δ lam θ' φ' ψ' hθ'_pos hφ'3 hψ'3
  let ζ := χ + δ ^ 2 * φ' ^ 2 / 2
  refine ⟨σ, κ, ρ, ζ, θ, hθ_pos, ?_⟩
  intro α β G θ_star T_star hT hAnim
  rcases h71_prop G θ_star T_star hT hAnim with
    ⟨S', htopS', ht2S', H', η', θ_span', T', hCS', hconnS', hHandle, hφ'_le, hSpan'⟩ |
    hAnim_next |
    ⟨Z, H_l, η_l, θ_l, T_l, d_l, hZ_sub, hZ_le, hZ_lt, hθ'_le, hLevel⟩
  · exact Or.inl ⟨S', htopS', ht2S', H', η', θ_span', T', hCS', hconnS',
      Or.inl hHandle, (le_max_left _ _).trans hφ'_le, hSpan'⟩
  · exact Or.inr (Or.inl (hAnim_next.mono hψ (le_max_left _ _) le_rfl))
  · have hT_del : IsGraphTangle (GM09.deleteVertices G Z) (θ_star - Z.ncard)
        (deleteGraphVerticesTangle G hT.finite_V hT.finite_E Z T_star θ_star) :=
      isGraphTangle_deleteGraphVerticesTangle hT hZ_sub hZ_lt
    have hθ₂_le : θ₂ ≤ θ_l := (le_max_left _ _).trans hθ'_le
    rcases h72_prop (GM09.deleteVertices G Z) (θ_star - Z.ncard) θ_l
        (deleteGraphVerticesTangle G hT.finite_V hT.finite_E Z T_star θ_star)
        H_l η_l T_l d_l hT_del hθ₂_le hLevel with
      ⟨S', htopS', ht2S', H', η', θ_span', T', hCS', hconnS', hCross, hφ'_le, hSpan_del⟩ |
      ⟨S_seg, α_disc, α_pt, hCent, hType, hProp⟩ |
      hCtrl_del
    · have hSpan_G :=
        @theorem_7_4_proof _ _ S' htopS' ht2S' α β G θ_star θ_span' T_star hT Z H' η' T' hZ_sub hZ_lt hSpan_del
      exact Or.inl ⟨S', htopS', ht2S', H',
        liftSpanEmbedding (H := H') (G := G) η'
          (G.induce_le sdiff_subset),
        θ_span', T', hCS', hconnS', Or.inr hCross, (le_max_left _ _).trans hφ'_le, hSpan_G⟩
    · exact Or.inr (Or.inr (Or.inl ⟨Z, S_seg, α_disc, α_pt,
        hZ_sub, hZ_le, hZ_lt, hCent, hType, hProp⟩))
    · have hp_le_del : V(completeGraph p).ncard ≤ θ_star - Z.ncard := by
        rw [vertexSet_completeGraph_ncard]
        have hp_le_θ' : p ≤ θ_l := (le_max_right _ _).trans hθ'_le
        exact hp_le_θ'.trans hLevel.isSpan.isControlling.theta_le
      exact Or.inr (Or.inr (Or.inr
        (controlsMinor_of_deleteGraphVerticesTangle hT hZ_sub hZ_lt hp_le_del hCtrl_del)))
theorem theorem_6_1_proof : GM16Theorem61Statement :=
  theorem_6_1_of_7_1_and_7_2
theorem theorem_5_1_of_6_1_and_6_3
     :
    GM16Theorem51Statement := by
  intro S _ _ hS hconn p τ χ φ ψ hφ hψ
  obtain ⟨δ, θ_δ, hθ_δ_pos, h63_prop⟩ := horn63 hS hconn p τ χ ψ hψ
  let σ_δ := τ + 1
  have hind : ∀ m : ℕ, m ≤ δ →
      ∃ σ_m κ_m ρ_m ζ_m θ_m : ℕ, 1 ≤ θ_m ∧
        ∀ {α : Type} {β : Type} (G : Graph α β) (θ_star : ℕ)
          (T_star : Set (Hypergraph α β × Hypergraph α β))
          (hT : IsGraphTangle G θ_star T_star),
          HasAnimal S G T_star θ_star χ (δ - m) θ_m σ_m →
          (∃ (S' : Type) (_ : TopologicalSpace S') (_ : T2Space S')
            (H' : Drawing S') (η' : SpanEmbedding H' G) (θ_span' : ℕ)
            (T' : Set (Hypergraph S' (Set S') × Hypergraph S' (Set S'))),
            IsClosedSurface S' ∧ ConnectedSpace S' ∧
            IsObtainedByAddingHandleOrCrosscap S S' ∧
            φ ≤ θ_span' ∧ IsSigmaSpan G H' η' θ_star θ_span' T_star T') ∨
          HasHairlessAnimal S G T_star θ_star (χ + 1) ψ τ ∨
          (∃ (Z : Set α) (S_seg : Set (Society α β))
            (α_disc : Society α β → Set S) (α_pt : α → S),
            Z ⊆ V(G) ∧ Z.ncard ≤ ζ_m ∧ Z.ncard < θ_star ∧
            IsCentralSegregation (deleteVertices G Z)
              (deleteGraphVerticesTangle G hT.finite_V hT.finite_E Z T_star θ_star) S_seg ∧
            IsSegregationOfType (deleteVertices G Z) ρ_m κ_m S_seg ∧
            IsProperArrangement S_seg α_disc α_pt) ∨
          ControlsMinor G (completeGraph p) T_star := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨σ_δ, 0, 0, 0, θ_δ, hθ_δ_pos, ?_⟩
      intro α β G θ_star T_star hT hAnim
      rw [Nat.sub_zero] at hAnim
      rcases h63_prop G θ_star T_star hT hAnim with hOut2 | hOut4
      · exact Or.inr (Or.inl hOut2)
      · exact Or.inr (Or.inr (Or.inr hOut4))
    | succ m ih =>
      intro hm_le
      obtain ⟨σ_next, κ_next, ρ_next, ζ_next, θ_next, hθ_next_pos, hnext⟩ := ih (by omega)
      let i := δ - (m + 1)
      obtain ⟨σ_i, κ_i, ρ_i, ζ_i, θ_i, hθ_i_pos, h61_prop⟩ :=
        GraphMinor.GM16.theorem_6_1_proof hS hconn p σ_next χ i φ θ_next hφ hθ_next_pos
      let κ_new := max κ_next κ_i
      let ρ_new := max ρ_next ρ_i
      let ζ_new := max ζ_next ζ_i
      refine ⟨σ_i, κ_new, ρ_new, ζ_new, θ_i, hθ_i_pos, ?_⟩
      intro α β G θ_star T_star hT hAnim
      rcases h61_prop G θ_star T_star hT hAnim with
        hOut1 | hOut2 | ⟨Z, S_seg, α_disc, α_pt, hZ_sub, hZ_le, hZ_lt, hCent, hType, hProp⟩ | hOut4
      · exact Or.inl hOut1
      · have hi_succ : i + 1 = δ - m := by omega
        rw [hi_succ] at hOut2
        rcases hnext G θ_star T_star hT hOut2 with
          hOut1' | hOut2' | ⟨Z, S_seg, α_disc, α_pt, hZ_sub, hZ_le, hZ_lt, hCent, hType, hProp⟩ | hOut4'
        · exact Or.inl hOut1'
        · exact Or.inr (Or.inl hOut2')
        · exact Or.inr (Or.inr (Or.inl ⟨Z, S_seg, α_disc, α_pt,
            hZ_sub, hZ_le.trans (le_max_left _ _), hZ_lt, hCent,
            hType.mono (le_max_left _ _) (le_max_left _ _), hProp⟩))
        · exact Or.inr (Or.inr (Or.inr hOut4'))
      · exact Or.inr (Or.inr (Or.inl ⟨Z, S_seg, α_disc, α_pt,
          hZ_sub, hZ_le.trans (le_max_right _ _), hZ_lt, hCent,
          hType.mono (le_max_right _ _) (le_max_right _ _), hProp⟩))
      · exact Or.inr (Or.inr (Or.inr hOut4))
  obtain ⟨σ₀, κ, ρ, ζ, θ₀, hθ₀_pos, hfull⟩ := hind δ le_rfl
  refine ⟨σ₀, κ, ρ, ζ, θ₀, hθ₀_pos, ?_⟩
  intro α β G θ_star T_star hT hAnim
  have hAnim₀ : HasAnimal S G T_star θ_star χ (δ - δ) θ₀ σ₀ := by
    rw [Nat.sub_self]
    exact hAnim
  exact hfull G θ_star T_star hT hAnim₀
theorem theorem_5_1_proof : GM16Theorem51Statement :=
  theorem_5_1_of_6_1_and_6_3
theorem theorem_4_1_of_5_1_and_5_5
     :
    GM16Theorem41Statement := by
  intro S _ _ hS hconn p φ hφ
  let μ := p * (p - 1) / 2
  obtain ⟨θ_μ, hθ_μ_pos, h55_prop⟩ := GraphMinor.GM16.theorem_5_5_proof hS hconn p
  let σ_μ := 4 * p * (p - 1)
  have hind : ∀ m : ℕ, m ≤ μ →
      ∃ σ_m κ_m ρ_m ζ_m θ_m : ℕ, 1 ≤ θ_m ∧
        ∀ {α : Type} {β : Type} (G : Graph α β) (θ_star : ℕ)
          (T_star : Set (Hypergraph α β × Hypergraph α β))
          (hT : IsGraphTangle G θ_star T_star),
          HasHairlessAnimal S G T_star θ_star (μ - m) θ_m σ_m →
          (∃ (S' : Type) (_ : TopologicalSpace S') (_ : T2Space S')
            (H' : Drawing S') (η' : SpanEmbedding H' G) (θ_span' : ℕ)
            (T' : Set (Hypergraph S' (Set S') × Hypergraph S' (Set S'))),
            IsClosedSurface S' ∧ ConnectedSpace S' ∧
            IsObtainedByAddingHandleOrCrosscap S S' ∧
            φ ≤ θ_span' ∧ IsSigmaSpan G H' η' θ_star θ_span' T_star T') ∨
          (∃ (Z : Set α) (S_seg : Set (Society α β))
            (α_disc : Society α β → Set S) (α_pt : α → S),
            Z ⊆ V(G) ∧ Z.ncard ≤ ζ_m ∧ Z.ncard < θ_star ∧
            IsCentralSegregation (deleteVertices G Z)
              (deleteGraphVerticesTangle G hT.finite_V hT.finite_E Z T_star θ_star) S_seg ∧
            IsSegregationOfType (deleteVertices G Z) ρ_m κ_m S_seg ∧
            IsProperArrangement S_seg α_disc α_pt) ∨
          ControlsMinor G (completeGraph p) T_star := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨σ_μ, 0, 0, 0, θ_μ, hθ_μ_pos, ?_⟩
      intro α β G θ_star T_star hT hAnim
      rw [Nat.sub_zero] at hAnim
      exact Or.inr (Or.inr (h55_prop G θ_star T_star hT hAnim))
    | succ m ih =>
      intro hm_le
      obtain ⟨σ_next, κ_next, ρ_next, ζ_next, θ_next, hθ_next_pos, hnext⟩ := ih (by omega)
      let i := μ - (m + 1)
      obtain ⟨σ_i, κ_i, ρ_i, ζ_i, θ_i, hθ_i_pos, h51_prop⟩ :=
        GraphMinor.GM16.theorem_5_1_proof hS hconn p σ_next i φ θ_next hφ hθ_next_pos
      let κ_new := max κ_next κ_i
      let ρ_new := max ρ_next ρ_i
      let ζ_new := max ζ_next ζ_i
      refine ⟨σ_i, κ_new, ρ_new, ζ_new, θ_i, hθ_i_pos, ?_⟩
      intro α β G θ_star T_star hT hAnim
      rcases h51_prop G θ_star T_star hT hAnim with
        hOut1 | hOut2 | ⟨Z, S_seg, α_disc, α_pt, hZ_sub, hZ_le, hZ_lt, hCent, hType, hProp⟩ | hOut4
      · exact Or.inl hOut1
      · have hi_succ : i + 1 = μ - m := by omega
        rw [hi_succ] at hOut2
        rcases hnext G θ_star T_star hT hOut2 with
          hOut1' | ⟨Z, S_seg, α_disc, α_pt, hZ_sub, hZ_le, hZ_lt, hCent, hType, hProp⟩ | hOut4'
        · exact Or.inl hOut1'
        · exact Or.inr (Or.inl ⟨Z, S_seg, α_disc, α_pt,
            hZ_sub, hZ_le.trans (le_max_left _ _), hZ_lt, hCent,
            hType.mono (le_max_left _ _) (le_max_left _ _), hProp⟩)
        · exact Or.inr (Or.inr hOut4')
      · exact Or.inr (Or.inl ⟨Z, S_seg, α_disc, α_pt,
          hZ_sub, hZ_le.trans (le_max_right _ _), hZ_lt, hCent,
          hType.mono (le_max_right _ _) (le_max_right _ _), hProp⟩)
      · exact Or.inr (Or.inr hOut4)
  obtain ⟨σ₀, κ, ρ, ζ, θ₀, hθ₀_pos, hfull⟩ := hind μ le_rfl
  refine ⟨κ, ρ, ζ, θ₀, hθ₀_pos, ?_⟩
  intro α β G θ_star θ_span T_star H η T hT hθ₀_le hSpan
  obtain ⟨d, hMet⟩ := exists_tangleMetric hS hSpan.isRespectful
  have hAnim₀ : HasHairlessAnimal S G T_star θ_star (μ - μ) θ₀ σ₀ := by
    rw [Nat.sub_self]
    exact hasHairlessAnimal_zero_of_isSigmaSpan hθ₀_pos hθ₀_le hSpan hMet
  exact hfull G θ_star T_star hT hAnim₀
theorem theorem_4_1_proof : GM16Theorem41Statement :=
  theorem_4_1_of_5_1_and_5_5
end GraphMinor.GM16
end
end

section
variable [sf : SurfaceFacts] [ep : BoundaryInput]
open Set Topology OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
open GraphMinor GraphMinor.Surface

theorem cellsOn_eq (S : Type) [TopologicalSpace S] :
    (cellsOn S).exists.choose = fun U V => arcComponentsIn (U \ V) := by
  funext U V
  exact Set.ext ((cellsOn S).exists.choose_spec U V)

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

variable {γ δ : Type}
theorem readInduced (G : Hypergraph α β) (W : Set α) :
    (inducedDeletion α β).choose (incidCode α β G) W = incidCode α β (G.deleteVertices W) :=
  Subtype.ext ((inducedDeletion α β).choose_spec _ _)

theorem readRemoved (G : Hypergraph α β) (T : Set (Hypergraph α β × Hypergraph α β)) (W : Set α) (k : ℕ) :
    (deleteTangles α β).choose (incidCode α β G) (pairCode α β T) W k =
      pairCode α β (deleteVerticesTangle G W T k) := by
  let c := incidCode α β
  apply Set.ext
  rintro ⟨A,B⟩
  rw [(deleteTangles α β).choose_spec,readInduced]
  constructor
  · rintro ⟨h,i,X,Y,hxy,hw,rfl,rfl⟩
    obtain ⟨X,rfl⟩ := (incidCode α β).surjective X
    obtain ⟨Y,rfl⟩ := (incidCode α β).surjective Y
    rw [readInduced,readInduced] at h i ⊢
    exact ⟨(readSep _ _ _).mp h,i,(X,Y),hxy,hw,rfl,rfl⟩
  · rintro ⟨h,i,⟨X,Y⟩,hxy,hw,hx,hy⟩
    exact ⟨(readSep _ (c.symm A) (c.symm B)).mpr h,i,c X,c Y,hxy,hw,
      (readInduced X W).trans (congrArg c hx),(readInduced Y W).trans (congrArg c hy)⟩

open GraphMinor.GM09 GraphMinor.GM14 GraphMinor.GM15 GraphMinor.GM16 Graph Function

abbrev SocRow (α β : Type) := ↥(finiteSocieties α β).choose

noncomputable def soc (α β : Type) : Society α β ≃ SocRow α β where
  toFun s := ⟨(s.G,s.Ω.bar,s.Ω.toFun),((finiteSocieties α β).choose_spec _ _ _).mpr
    ⟨⟨s.Ω.finite_bar,s.Ω.bijOn,s.Ω.single_orbit⟩,s.finite_V,s.finite_E,s.bar_subset⟩⟩
  invFun d :=
    let h := ((finiteSocieties α β).choose_spec d.1.1 d.1.2.1 d.1.2.2).mp d.property
    ⟨d.1.1,⟨d.1.2.1,d.1.2.2,h.1.1,h.1.2.1,h.1.2.2⟩,h.2.1,h.2.2.1,h.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def packSoc (α β : Type) : Set (Society α β) ≃ Set (SocRow α β) where
  toFun U := {s | (soc α β).symm s ∈ U}
  invFun U := {s | soc α β s ∈ U}
  left_inv _ := rfl
  right_inv _ := rfl

theorem readTrails (G P : Graph α β) (x y : α) :
    (graphTrails α β).choose G P x y ↔ IsGraphPathWithEnds G P x y := by
  rw [(graphTrails α β).choose_spec]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨l,f,h,n,v,e⟩
    obtain ⟨w,rfl,rfl⟩ := h (fun a b l f => ∃ w : GraphMinor.Surface.GraphWalk P a b,
      w.support = l ∧ w.edges = f)
      (fun _ hu => ⟨.nil hu,rfl,rfl⟩)
      (fun u v w e l f he hh => by obtain ⟨p,rfl,rfl⟩ := hh; exact ⟨.cons he p,rfl,rfl⟩)
    exact ⟨w,n,v,e⟩
  · rintro ⟨w,n,v,e⟩
    refine ⟨w.support,w.edges,?_,n,v,e⟩
    intro r nil cons
    clear n v e
    induction w with
    | nil h => exact nil _ h
    | cons h w ih => exact cons _ _ _ _ _ _ h ih

theorem readVortex (s : Society α β) (r : ℕ) :
    (vortexOrder α β).choose (soc α β s) r ↔ IsRhoVortex s r := by
  rw [(vortexOrder α β).choose_spec]
  have c : (clockOrder α).choose s.Ω.bar s.Ω.toFun = s.Ω.IsClockwiseSeq :=
    funext fun L => propext ((clockOrder α).choose_spec _ _ L)
  have cc : (clockOrder α).choose (soc α β s).1.2.1 (soc α β s).1.2.2 = s.Ω.IsClockwiseSeq := c
  simp only [cc,readTrails]
  <;> rfl

theorem readDivided (G : Graph α β) (U : Set (Society α β)) :
    (dividedGraph α β).choose G (packSoc α β U) ↔ IsGraphSegregation G U := by
  rw [(dividedGraph α β).choose_spec]
  let c := soc α β
  have h : (fun s : SocRow α β => s.1.1) '' (packSoc α β U) = (fun s : Society α β => s.G) '' U := by
    ext X
    exact ⟨fun ⟨s,h,e⟩ => ⟨c.symm s,h,e⟩,fun ⟨s,h,e⟩ => ⟨c s,h,e⟩⟩
  dsimp only
  rw [h]
  constructor
  · rintro ⟨a,b,d,e,f⟩
    have r : U = c.symm '' packSoc α β U := by
      ext s
      exact ⟨fun hs => ⟨c s,hs,rfl⟩,fun ⟨t,ht,h⟩ => h ▸ (show c.symm t ∈ U from ht)⟩
    exact ⟨r.symm ▸ a.image c.symm,fun s => b (c s),d,
      fun s hs t ht hst => e (c s) hs (c t) ht (c.injective.ne hst),
      fun s hs t ht hst => f (c s) hs (c t) ht (c.injective.ne hst)⟩
  · rintro ⟨a,b,d,e,f⟩
    have r : packSoc α β U = c '' U := by
      ext s
      exact ⟨fun hs => ⟨c.symm s,hs,rfl⟩,fun ⟨t,ht,h⟩ => h ▸ (show c t ∈ packSoc α β U from ht)⟩
    exact ⟨r.symm ▸ a.image c,fun s => b (c.symm s),d,
      fun s hs t ht hst => e (c.symm s) hs (c.symm t) ht (c.symm.injective.ne hst),
      fun s hs t ht hst => f (c.symm s) hs (c.symm t) ht (c.symm.injective.ne hst)⟩

theorem readDividedBy (G : Graph α β) (T : Set (Hypergraph α β × Hypergraph α β))
    (U : Set (Society α β)) :
    (dividedBy α β).choose G (pairCode α β T) (packSoc α β U) ↔ IsCentralSegregation G T U := by
  rw [(dividedBy α β).choose_spec,readDivided]
  let c := incidCode α β
  let d := soc α β
  exact and_congr Iff.rfl ⟨fun h s hs A B => h (d s) hs (c A) (c B),
    fun h s hs A B => @h (d.symm s) hs (c.symm A) (c.symm B)⟩

theorem readRestricted (G : Graph α β) (r k : ℕ) (U : Set (Society α β)) :
    (restrictedType α β).choose G r k (packSoc α β U) ↔ GraphMinor.GM16.IsSegregationOfType G r k U := by
  rw [(restrictedType α β).choose_spec,readDivided]
  let c := soc α β
  have eq : {s ∈ packSoc α β U | 3 < s.1.2.1.ncard} = c '' {s ∈ U | 3 < s.Ω.bar.ncard} := by
    ext s
    exact ⟨fun hs => ⟨c.symm s,hs,rfl⟩,fun ⟨t,ht,h⟩ =>
      h ▸ (show c t ∈ {u ∈ packSoc α β U | 3 < u.1.2.1.ncard} from ht)⟩
  rw [eq,Set.ncard_image_of_injective _ c.injective]
  constructor
  · rintro ⟨a,b,d⟩
    exact ⟨a,b,fun s h i => (readVortex _ _).mp (d (c s) h i)⟩
  · rintro ⟨a,b,d⟩
    exact ⟨a,b,fun s h i => (readVortex (c.symm s) _).mpr (d h i)⟩

set_option maxHeartbeats 750000 in
theorem readDisc {S : Type} [TopologicalSpace S] [T1Space S]
    (U : Set (Society α β)) (d : Society α β → Set S) (p : α → S) :
    (discArrangement α β S).choose (packSoc α β U) (fun t => d ((soc α β).symm t)) p ↔
    IsProperArrangement U d p := by
  rw [(discArrangement α β S).choose_spec]
  let c := soc α β
  have e : (⋃ s ∈ packSoc α β U, s.1.2.1) = segregationVertices U := by
    ext x
    simp only [segregationVertices,mem_iUnion]
    exact ⟨fun ⟨s,h,v⟩ => ⟨c.symm s,h,v⟩,fun ⟨s,h,v⟩ => ⟨c s,h,v⟩⟩
  rw [e]
  constructor
  · rintro ⟨a,b,f,i,n,t⟩
    refine ⟨⟨fun s => a (c s),fun s hs y hy h => b (c s) hs (c y) hy (c.injective.ne h),
      fun s => f (c s),i,?_⟩,fun s hs y hy h => t (c s) hs (c y) hy (c.injective.ne h)⟩
    intro s hs
    obtain ⟨l,φ,g,j⟩ := n (c s) hs
    exact ⟨l,φ,g,fun x y z h => j x y z (((clockOrder α).choose_spec _ _ _).mpr h)⟩
  · rintro ⟨⟨a,b,f,i,n⟩,t⟩
    refine ⟨fun s => a (c.symm s),fun s hs y hy h =>
      b (c.symm s) hs (c.symm y) hy (c.symm.injective.ne h),fun s => f (c.symm s),i,?_,
      fun s hs y hy h => @t (c.symm s) hs (c.symm y) hy (c.symm.injective.ne h)⟩
    intro s hs
    obtain ⟨l,φ,g,j⟩ := n (c.symm s) hs
    exact ⟨l,φ,g,fun x y z h => j x y z (((clockOrder α).choose_spec _ _ _).mp h)⟩

theorem readControlledGraph (G : Graph α β) (L : Graph γ δ)
    (T : Set (Hypergraph α β × Hypergraph α β)) :
    (controlledGraph α β γ δ).choose G L (pairCode α β T) ↔
    GraphMinor.GM16.ControlsMinor G L T := by
  rw [(controlledGraph α β γ δ).choose_spec]
  let c := incidCode α β
  constructor
  · rintro ⟨a,b,d,e,f,g,i,h⟩
    exact ⟨a,b,d,e,f,g,i,fun A B => h (c A) (c B)⟩
  · rintro ⟨a,b,d,e,f,g,i,h⟩
    exact ⟨a,b,d,e,f,g,i,fun A B => @h (c.symm A) (c.symm B)⟩

theorem readIncidence (G : Graph α β) (hv : V(G).Finite) (he : E(G).Finite) :
    (incidenceOfGraph α β).choose G hv he = incidCode α β (Hypergraph.ofGraph G hv he) :=
  Subtype.ext ((incidenceOfGraph α β).choose_spec _ _ _)

open GraphMinor.GM11

theorem readSealed (S : Type) [TopologicalSpace S] :
    (sealedSurface S).choose ↔ IsClosedSurface S := (sealedSurface S).choose_spec

section Maps
variable {S : Type} [TopologicalSpace S] [T2Space S]

theorem readDrawing (U V : Set S) :
    (drawingSets S).choose U V ↔ ∃ H : Drawing S, H.U = U ∧ H.V = V := by
  rw [(drawingSets S).choose_spec,cellsOn_eq]
  constructor
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨⟨U,V,a,b,c,d,e⟩,rfl,rfl⟩
  · rintro ⟨H,rfl,rfl⟩
    exact ⟨H.V_subset_U,H.isClosed_U,H.finite_V,H.finite_edges,H.edge_cond⟩

set_option maxHeartbeats 700000 in
theorem readRegion (H : Drawing S) (D : Set S) (u v : S) :
    (linesInRegion S).choose H.U H.V D u v ↔ (H.interSet D).IsPathBetween u v := by
  rw [(linesInRegion S).choose_spec,cellsOn_eq]
  let L := (H.interSet D).toGraph
  constructor
  · rintro ⟨K,a,_,c,p⟩
    have h : K = L := Graph.ext a c
    subst K
    exact ((readTrails _ _ _ _).mp p).2
  · intro h
    exact ⟨L,rfl,rfl,fun _ _ _ => Iff.rfl,(readTrails L L u v).mpr ⟨le_rfl,h⟩⟩

theorem readRigid (H : Drawing S) :
    (rigidRegions S).choose H.U H.V ↔ IsRigid H := by
  rw [(rigidRegions S).choose_spec]
  simp only [readRegion]
  <;> rfl

theorem readRespect (H : Drawing S) (n : ℕ)
    (W : Set (Hypergraph S (Set S) × Hypergraph S (Set S))) :
    (respectfulRegions S).choose H.U H.V n (pairCode S (Set S) W) ↔
      (PaintingOrDrawing.drawing H).IsTwoCell ∧ (PaintingOrDrawing.drawing H).IsRespectful n W := by
  rw [(respectfulRegions S).choose_spec,cellsOn_eq]
  let m := PaintingOrDrawing.drawing H
  let c := incidCode S (Set S)
  constructor
  · rintro ⟨a,b,h⟩
    refine ⟨a,b,?_⟩
    intro F f i l
    obtain ⟨D,p,q,A,B,ha,hb,h⟩ := h F f i l
    have e : A = c (m.inter D) := Subtype.ext ha
    have e' : B = c (m.interOutside D) := Subtype.ext hb
    subst A B
    exact ⟨D,p,q,h⟩
  · rintro ⟨a,b,h⟩
    refine ⟨a,b,?_⟩
    intro F f i l
    obtain ⟨D,p,q,h⟩ := h F f i l
    exact ⟨D,p,q,c (m.inter D),c (m.interOutside D),rfl,rfl,h⟩

set_option maxHeartbeats 700000 in
theorem readRestrictions (G : Graph α β) (H : Drawing S) (η : SpanEmbedding H G)
    (k n : ℕ) (T : Set (Hypergraph α β × Hypergraph α β))
    (W : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (ht : IsGraphTangle G k T) (hw : IsTangle H.toHypergraph n W) (hn : n ≤ k) :
    (restrictedSides S α β).choose (incidCode α β (Hypergraph.ofGraph G ht.finite_V ht.finite_E))
      (incidCode S (Set S) H.toHypergraph) η.imageGraph η.vMap η.eMap n
      (pairCode α β T) (pairCode S (Set S) W) ↔ IsControllingTangle G H η k n T W := by
  rw [(restrictedSides S α β).choose_spec]
  let c := incidCode α β
  let d := incidCode S (Set S)
  constructor
  · intro h
    refine ⟨hn,ht,hw,?_⟩
    intro A B hs hi L M hm
    exact h (c A) (c B) ((readSep _ _ _).mpr hs) hi (d L) (d M)
      ⟨(readSep _ _ _).mpr hm.1,hm.2⟩
  · intro h A B hs hi L M hm
    exact @h.controls (c.symm A) (c.symm B) ((readSep _ _ _).mp hs) hi (d.symm L) (d.symm M)
      ⟨(readSep _ _ _).mp hm.1,hm.2⟩

set_option maxHeartbeats 1700000 in
theorem readSigma (hs : IsClosedSurface S) (hc : ConnectedSpace S)
    (G : Graph α β) (k n : ℕ) (T : Set (Hypergraph α β × Hypergraph α β))
    (ht : IsGraphTangle G k T) (U V : Set S) (K : Graph α β) (v : S → α) (e : Set S → β)
    (W : Set (Hypergraph S (Set S) × Hypergraph S (Set S))) :
    (surfaceSpans S α β).choose G (incidCode α β (Hypergraph.ofGraph G ht.finite_V ht.finite_E))
      k n (pairCode α β T) U V K v e (pairCode S (Set S) W) ↔
    ∃ (H : Drawing S) (η : SpanEmbedding H G), H.U = U ∧ H.V = V ∧ η.imageGraph = K ∧
      η.vMap = v ∧ η.eMap = e ∧ IsSigmaSpan G H η k n T W := by
  rw [(surfaceSpans S α β).choose_spec,readDrawing]
  simp only [cellsOn_eq]
  constructor
  · rintro ⟨⟨H,rfl,rfl⟩,a,b,f,g,r,y,hn,J,hj,w,t⟩
    let η : SpanEmbedding H G := ⟨K,v,e,a,b,f,g⟩
    have eq : J = incidCode S (Set S) H.toHypergraph := Subtype.ext hj
    subst J
    have hw := (readTangle _ _ _).mp w
    have hy := (readRespect H n W).mp y
    refine ⟨H,η,rfl,rfl,rfl,rfl,rfl,⟨hs.1,hs.2.1,fun x => (hs.2.2 x).isManifoldPoint⟩,hc,
      ?_,(readRigid H).mp r,⟨hy.1,hw,hy.2⟩,(readRestrictions G H η k n T W ht hw hn).mp t⟩
    exact Set.eq_empty_of_forall_notMem fun x h => h (hs.2.2 x)
  · rintro ⟨H,η,rfl,rfl,rfl,rfl,rfl,h⟩
    have a := h.isControlling
    have b := h.isRespectful
    exact ⟨⟨H,rfl,rfl⟩,η.imageGraph_le,η.bijOn_v,η.bijOn_e,η.inc_iff,(readRigid H).mpr h.isRigid,
      (readRespect H n W).mpr ⟨b.1,b.2.2⟩,a.theta_le,incidCode S (Set S) H.toHypergraph,rfl,
      (readTangle _ _ _).mpr b.2.1,
      (readRestrictions G H η k n T W ht b.2.1 a.theta_le).mpr a⟩

set_option maxHeartbeats 700000 in
theorem readLarge (hs : IsClosedSurface S) (hc : ConnectedSpace S) (G : Graph α β)
    (k l : ℕ) (T : Set (Hypergraph α β × Hypergraph α β)) (ht : IsGraphTangle G k T) :
    (largeSpan S α β).choose G (incidCode α β (Hypergraph.ofGraph G ht.finite_V ht.finite_E))
      (pairCode α β T) k l ↔
    ∃ (H : Drawing S) (η : SpanEmbedding H G) (n : ℕ)
      (W : Set (Hypergraph S (Set S) × Hypergraph S (Set S))),
      l ≤ n ∧ IsSigmaSpan G H η k n T W := by
  rw [(largeSpan S α β).choose_spec]
  constructor
  · rintro ⟨n,U,V,K,v,e,W,hl,h⟩
    obtain ⟨W,rfl⟩ := (pairCode S (Set S)).surjective W
    obtain ⟨H,η,_,_,_,_,_,h⟩ := (readSigma hs hc G k n T ht U V K v e W).mp h
    exact ⟨H,η,n,W,hl,h⟩
  · rintro ⟨H,η,n,W,hl,h⟩
    exact ⟨n,H.U,H.V,η.imageGraph,η.vMap,η.eMap,pairCode S (Set S) W,hl,
      (readSigma hs hc G k n T ht _ _ _ _ _ W).mpr ⟨H,η,rfl,rfl,rfl,rfl,rfl,h⟩⟩
end Maps

theorem readChange (S S' : Type) [TopologicalSpace S] [TopologicalSpace S'] :
    ((newHandle S S').choose true ∨ (newHandle S S').choose false) ↔
      IsObtainedByAddingHandleOrCrosscap S S' :=
  or_congr ((newHandle S S').choose_spec true) ((newHandle S S').choose_spec false)

theorem readLinks (n : ℕ) : (allLinks n).choose = GraphMinor.GM16.completeGraph n :=
  Graph.ext (allLinks n).choose_spec.1 (allLinks n).choose_spec.2


open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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

theorem readPre (H K : Drawing S) : (preRadial S).choose H.U H.V K.U K.V ↔
    (PaintingOrDrawing.drawing H).IsPreRadialDrawing K := by
  rw [(preRadial S).choose_spec,cellsOn_eq]
  rfl

theorem readRadial (H K : Drawing S) : (radialOn S).choose H.U H.V K.U K.V ↔
    (PaintingOrDrawing.drawing H).IsRadialDrawing K := by
  rw [(radialOn S).choose_spec,readPre]
  simp only [cellsOn_eq]
  constructor
  · rintro ⟨a,b,d⟩
    exact ⟨a,b,fun C h => d C.U C.V ((readDrawing _ _).mpr ⟨C,rfl,rfl⟩) ((readPre _ _).mpr h)⟩
  · rintro ⟨a,b,d⟩
    refine ⟨a,b,?_⟩
    intro X Y h
    obtain ⟨C,rfl,rfl⟩ := (readDrawing X Y).mp h
    exact fun p => d C ((readPre _ _).mp p)

def actualInside (f : Set S → Set S → Set S) (K : Drawing S) : Set S := f K.U K.V

theorem extendInside (f : Drawing S → Set S) : ∃ g, actualInside g = f := by
  refine ⟨fun X Y => {x | ∃ C : Drawing S, C.U = X ∧ C.V = Y ∧ x ∈ f C},?_⟩
  funext C
  apply Set.ext
  intro x
  constructor
  · rintro ⟨K,a,b,h⟩
    have he : K = C := by cases C; cases K; cases a; cases b; rfl
    exact he ▸ h
  · intro h
    exact ⟨C,rfl,rfl,h⟩

set_option maxHeartbeats 600000 in
theorem readInner (K : Drawing S) (f : Set S → Set S → Set S) {u : S}
    (W : GraphMinor.Surface.GraphWalk K.toGraph u u) :
    (innerRegions S).choose f K.U K.V W.support W.edges = insWalk (actualInside f) K W := by
  ext x
  rw [(innerRegions S).choose_spec]
  simp only [cellsOn_eq]
  unfold insWalk insOf
  apply or_congr Iff.rfl
  simp only [Set.mem_iUnion,Set.mem_setOf_eq]
  constructor
  · rintro ⟨X,Y,h,c,b,e⟩
    obtain ⟨C,rfl,rfl⟩ := (readDrawing X Y).mp h
    exact ⟨C,⟨(readCycle C).mp c,b⟩,e⟩
  · rintro ⟨C,⟨c,b⟩,e⟩
    exact ⟨C.U,C.V,(readDrawing _ _).mpr ⟨C,rfl,rfl⟩,(readCycle _).mpr c,b,e⟩

theorem readAtoms (H : Drawing S) : (edgeAtoms S).choose H.U H.V = H.A := by
  rw [(edgeAtoms S).choose_spec,cellsOn_eq]
  rfl

theorem readCorresponding (H K : Drawing S) (x y : Set S) :
    (corresponding S).choose H.U H.V K.U K.V x y ↔ IsCorrespondingAtom H K x y := by
  rw [(corresponding S).choose_spec,readAtoms,readAtoms,cellsOn_eq]
  rfl

set_option maxHeartbeats 600000 in
theorem readDistances (H K : Drawing S) (f : Set S → Set S → Set S) (n : ℕ)
    (x y : Set S) (r : ℕ → Prop) :
    (distancesIn S).choose H.U H.V K.U K.V f n x y r ↔
    ∃ (u : S) (W : GraphMinor.Surface.GraphWalk K.toGraph u u) (a b : Set S),
      IsCorrespondingAtom H K x a ∧ IsCorrespondingAtom H K y b ∧ W.length < 2*n ∧
      r W.length ∧ a ⊆ insWalk (actualInside f) K W ∧ b ⊆ insWalk (actualInside f) K W := by
  rw [(distancesIn S).choose_spec]
  simp only [readCorresponding]
  constructor
  · rintro ⟨u,L,F,a,b,h,i,j,k,t,s,z⟩
    obtain ⟨W,rfl,rfl⟩ := (readWalkData K u u L F).mp h
    rw [readInner] at s z
    exact ⟨u,W,a,b,i,j,k,t,s,z⟩
  · rintro ⟨u,W,a,b,i,j,k,t,s,z⟩
    exact ⟨u,W.support,W.edges,a,b,(readWalkData K _ _ _ _).mpr ⟨W,rfl,rfl⟩,i,j,k,t,
      by rw [readInner]; exact s,by rw [readInner]; exact z⟩

theorem readMetric (H K : Drawing S) (f : Set S → Set S → Set S) (n : ℕ) (x y : Set S) :
    (metricOn S).choose H.U H.V K.U K.V f n x y = tangleMetric H K (actualInside f) n x y := by
  rw [(metricOn S).choose_spec]
  unfold tangleMetric
  have h := readDistances H K f n x y (fun _ => True)
  simp only [true_and] at h
  simp only [readDistances,true_and]
  by_cases hx : x = y
  · rw [if_pos hx,if_pos hx]
  rw [if_neg hx,if_neg hx]
  by_cases hd : (distancesIn S).choose H.U H.V K.U K.V f n x y (fun _ => True)
  · rw [if_pos hd,if_pos (h.mp hd)]
  · rw [if_neg hd,if_neg (mt h.mpr hd)]
set_option maxHeartbeats 700000 in
theorem readSlopes (H K : Drawing S) (n : ℕ) (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (f : Set S → Set S → Set S) :
    (slopesOn S).choose H.U H.V K.U K.V n (pairCode S (Set S) T) f ↔
    IsDerivedSlope (PaintingOrDrawing.drawing H) K n T (actualInside f) := by
  rw [(slopesOn S).choose_spec]
  simp only [cellsOn_eq]
  let h := PaintingOrDrawing.drawing H
  let c := incidCode S (Set S)
  constructor
  · intro a C hc hs hl
    obtain ⟨l,b,X,Y,xe,ye,t⟩ := a C.U C.V ((readDrawing _ _).mpr ⟨C,rfl,rfl⟩)
      ((readCycle C).mpr hc) hs hl
    have e : X = c (h.inter (actualInside f C)) := Subtype.ext xe
    have e' : Y = c (h.interOutside (actualInside f C)) := Subtype.ext ye
    subst X Y
    exact ⟨l,b,t⟩
  · intro a X Y p
    obtain ⟨C,rfl,rfl⟩ := (readDrawing _ _).mp p
    intro hc hs hl
    obtain ⟨l,b,t⟩ := a C ((readCycle C).mp hc) hs hl
    exact ⟨l,b,c (h.inter (actualInside f C)),c (h.interOutside (actualInside f C)),rfl,rfl,t⟩

theorem readGoodTangle (H : Drawing S) (n : ℕ) (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))) :
    (drawingTangle S).choose H.U H.V n (pairCode S (Set S) T) ↔ IsRespectfulDrawingTangle H n T := by
  rw [(drawingTangle S).choose_spec,readRespect]
  simp only [cellsOn_eq]
  constructor
  · rintro ⟨⟨a,b⟩,J,h,t⟩
    have e : J = incidCode S (Set S) H.toHypergraph := Subtype.ext h
    subst J
    exact ⟨a,(readTangle _ _ _).mp t,b⟩
  · rintro ⟨a,b,t⟩
    exact ⟨⟨a,t⟩,incidCode S (Set S) H.toHypergraph,rfl,(readTangle _ _ _).mpr b⟩

set_option maxHeartbeats 600000 in
theorem readTangleDistances (H : Drawing S) (n : ℕ) (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d : Set S → Set S → ℕ) :
    (tangleDistances S).choose H.U H.V n (pairCode S (Set S) T) d ↔ HasTangleMetric H n T d := by
  rw [(tangleDistances S).choose_spec,readGoodTangle]
  simp only [readAtoms]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨A,B,f,h,r,s,t⟩
    obtain ⟨K,rfl,rfl⟩ := (readDrawing _ _).mp h
    exact ⟨K,actualInside f,(readRadial _ _).mp r,(readSlopes _ _ _ _ _).mp s,
      fun x hx y hy => (t x hx y hy).trans (readMetric H K f n x y)⟩
  · rintro ⟨K,f,h,r,t⟩
    obtain ⟨f,rfl⟩ := extendInside f
    exact ⟨K.U,K.V,f,(readDrawing _ _).mpr ⟨K,rfl,rfl⟩,(readRadial _ _).mpr h,
      (readSlopes _ _ _ _ _).mpr r,fun x hx y hy => (t x hx y hy).trans (readMetric H K f n x y).symm⟩

end Distances
set_option maxHeartbeats 850000 in
theorem readFacts : metricFacts.choose ↔ GraphMinor.GM15.GM11Theorem91Statement := by
  rw [metricFacts.choose_spec]
  constructor
  · intro h S top t2 H n T d hs hc ht
    have a := h S H.U H.V n (pairCode S (Set S) T) d ((readDrawing _ _).mpr ⟨H,rfl,rfl⟩)
      ((readSealed S).mpr hs) hc ((readTangleDistances H n T d).mpr ht)
    simp only [readAtoms,cellsOn_eq] at a
    exact a
  · intro h S top t2 R U V n T d A E F hv hs hc ht
    obtain ⟨H,rfl,rfl⟩ := (readDrawing _ _).mp hv
    obtain ⟨T,rfl⟩ := (pairCode S (Set S)).surjective T
    dsimp only [A,E,F]
    simp only [readAtoms,cellsOn_eq]
    exact h H n T d ((readSealed S).mp hs) hc ((readTangleDistances H n T d).mp ht)
set_option maxHeartbeats 2300000 in
theorem readWide : widePaths.choose ↔ GraphMinor.GM16.GM16Theorem52Statement := by
  rw [widePaths.choose_spec]
  constructor
  · intro h S top t2 hs hc p
    obtain ⟨l,hl,q⟩ := h S ((readSealed S).mpr hs) hc p
    refine ⟨l,hl,?_⟩
    intro m α β G k n T H η W d s t Q hσ hd hn ha hb hq hx hy hz hw
    have ht := hσ.isControlling.isTangle_star
    have u := q α β G k n (pairCode α β T) ht.finite_V ht.finite_E H.U H.V η.imageGraph
      η.vMap η.eMap (pairCode S (Set S) W) d s t Q
    dsimp only at u
    rw [readIncidence,readTangle,readLinks,readControlledGraph] at u
    apply u ht.isTangle ((readSigma hs hc G k n T ht _ _ _ _ _ W).mpr
      ⟨H,η,rfl,rfl,rfl,rfl,rfl,hσ⟩) ((readTangleDistances H n W d).mpr hd) hn ha hb hq hx hy _ hw
    intro i
    rw [readTrails]
    exact hz i
  · intro h S top t2 hs hc p
    have sf := (readSealed S).mp hs
    obtain ⟨l,hl,q⟩ := h sf hc p
    refine ⟨l,hl,?_⟩
    intro m B α β R G k n T hv he U V K v e W d s t Q
    obtain ⟨T,rfl⟩ := (pairCode α β).surjective T
    obtain ⟨W,rfl⟩ := (pairCode S (Set S)).surjective W
    dsimp only
    rw [readIncidence,readTangle,readLinks,readControlledGraph]
    intro ht hσ
    obtain ⟨H,η,rfl,rfl,rfl,rfl,rfl,b⟩ :=
      (readSigma sf hc G k n T ⟨hv,he,ht⟩ U V K v e W).mp hσ
    intro hd hn ha hb hq hx hy hz hw
    apply q G k n T H η W d s t Q b ((readTangleDistances H n W d).mp hd) hn ha hb hq hx hy _ hw
    intro i
    have a := hz i
    rw [readTrails] at a
    exact a

set_option maxHeartbeats 1800000 in
theorem readAlt : spanAlternatives.choose ↔ GM16Theorem41Statement := by
  rw [spanAlternatives.choose_spec]
  constructor
  · intro h S top t2 hs hc a b hb
    obtain ⟨k,r,z,l,hl,u⟩ := h S ((readSealed S).mpr hs) hc a b hb
    refine ⟨k,r,z,l,hl,?_⟩
    intro α β G n m T H η W ht hm h
    have w := u α β G n (pairCode α β T) ht.finite_V ht.finite_E
    dsimp only at w
    rw [readIncidence,readTangle,readLinks,readControlledGraph] at w
    rcases w ht.isTangle ((readLarge hs hc G n l T ht).mpr ⟨H,η,m,W,hm,h⟩) with
      ⟨S',top',t2',hs',hc',hh,y⟩|⟨Z,U,d,p,i,j,t,o,q,f⟩|h
    · have sf := (readSealed S').mp hs'
      obtain ⟨J,ι,n',W',hn',g⟩ := (readLarge sf hc' G n b T ht).mp y
      exact .inl ⟨S',top',t2',J,ι,n',W',sf,hc',(readChange S S').mp hh,hn',g⟩
    · obtain ⟨U,rfl⟩ := (packSoc α β).surjective U
      let g := fun s => d (soc α β s)
      rw [readRemoved,readDividedBy] at o
      rw [readRestricted] at q
      exact .inr (.inl ⟨Z,U,g,p,i,j,t,o,q,(readDisc U g p).mp f⟩)
    · exact .inr (.inr h)
  · intro h S top t2 hs hc a b hb
    have sf := (readSealed S).mp hs
    obtain ⟨k,r,z,l,hl,u⟩ := h sf hc a b hb
    refine ⟨k,r,z,l,hl,?_⟩
    intro α β D R G n T v e
    obtain ⟨T,rfl⟩ := (pairCode α β).surjective T
    dsimp only
    rw [readIncidence,readTangle,readLinks,readControlledGraph]
    intro ht w
    let tg : IsGraphTangle G n T := ⟨v,e,ht⟩
    obtain ⟨H,η,m,W,hm,h⟩ := (readLarge sf hc G n l T tg).mp w
    rcases u G n m T H η W tg hm h with
      ⟨S',top',t2',J,ι,n',W',hs',hc',hh,hn',y⟩|⟨Z,U,d,p,i,j,t,o,q,f⟩|h
    · exact .inl ⟨S',top',t2',(readSealed S').mpr hs',hc',(readChange S S').mpr hh,
        (readLarge hs' hc' G n b T tg).mpr ⟨J,ι,n',W',hn',y⟩⟩
    · refine .inr (.inl ⟨Z,packSoc α β U,(fun t => d ((soc α β).symm t)),p,i,j,t,?_,
        (readRestricted _ _ _ _).mpr q,(readDisc U d p).mpr f⟩)
      rw [readRemoved,readDividedBy]
      exact o
    · exact .inr (.inr h)
theorem readBetween (G K P : Graph α β) (a b : α) :
    (pathBetween α β).choose G K P a b ↔ IsHPathWithEnds G K P a b := by
  rw [(pathBetween α β).choose_spec,readTrails]
  rfl

section Animals
variable {S : Type} [TopologicalSpace S] [T2Space S]

set_option maxHeartbeats 1500000 in
theorem readAnimals (hs : IsClosedSurface S) (hc : ConnectedSpace S)
    (G : Graph α β) (k : ℕ) (T : Set (Hypergraph α β × Hypergraph α β))
    (ht : IsGraphTangle G k T) (a b l r : ℕ) :
    (animals S α β).choose G (incidCode α β (Hypergraph.ofGraph G ht.finite_V ht.finite_E))
      (pairCode α β T) k a b l r ↔ HasAnimal S G T k a b l r := by
  rw [(animals S α β).choose_spec]
  simp only [readTrails,readBetween]
  constructor
  · rintro ⟨U,V,K,v,e,n,W,d,X,Y,i,j,p,h,q⟩
    obtain ⟨W,rfl⟩ := (pairCode S (Set S)).surjective W
    obtain ⟨H,η,rfl,rfl,rfl,rfl,rfl,g⟩ := (readSigma hs hc G k n T ht U V K v e W).mp p
    exact ⟨H,η,n,W,d,X,Y,i,j,g,(readTangleDistances H n W d).mp h,q⟩
  · rintro ⟨H,η,n,W,d,X,Y,i,j,p,h,q⟩
    exact ⟨H.U,H.V,η.imageGraph,η.vMap,η.eMap,n,pairCode S (Set S) W,d,X,Y,i,j,
      (readSigma hs hc G k n T ht _ _ _ _ _ W).mpr ⟨H,η,rfl,rfl,rfl,rfl,rfl,p⟩,
      (readTangleDistances H n W d).mpr h,q⟩

set_option maxHeartbeats 1450000 in
theorem readMove (G : Graph α β) (k n l : ℕ) (T : Set (Hypergraph α β × Hypergraph α β))
    (ht : IsGraphTangle G k T) (H H' : Drawing S) (η : SpanEmbedding H G) (η' : SpanEmbedding H' G)
    (W W' : Set (Hypergraph S (Set S) × Hypergraph S (Set S))) (d d' : Set S → Set S → ℕ) (z : Set S)
    (h : IsSigmaSpan G H η k n T W) (h' : IsSigmaSpan G H' η' k (n-(4*l+2)) T W') :
    (spanMove S α β).choose G (incidCode α β (Hypergraph.ofGraph G ht.finite_V ht.finite_E))
      (pairCode α β T) k n l H.U H.V η.vMap η.eMap (pairCode S (Set S) W) d
      H'.U H'.V η'.vMap η'.eMap (pairCode S (Set S) W') d' z ↔
      IsRearrangedWithin G H H' η η' k n l T W W' d d' z := by
  rw [(spanMove S α β).choose_spec]
  simp only [readAtoms,cellsOn_eq,readTangleDistances]
  constructor
  · rintro ⟨a,b,c,e,f,g,i,j⟩
    exact ⟨a,h,h',b,c,e,⟨f,g,i,j⟩⟩
  · rintro ⟨a,_,_,b,c,e,⟨f,g,i,j⟩⟩
    exact ⟨a,b,c,e,f,g,i,j⟩

set_option maxHeartbeats 2600000 in
theorem readStable (hs : IsClosedSurface S) (hc : ConnectedSpace S)
    (G : Graph α β) (k : ℕ) (T : Set (Hypergraph α β × Hypergraph α β))
    (ht : IsGraphTangle G k T) (l m h : ℕ) :
    (stableSpan S α β).choose G (incidCode α β (Hypergraph.ofGraph G ht.finite_V ht.finite_E))
      (pairCode α β T) k l m h ↔ ∃ (H : Drawing S) (η : SpanEmbedding H G) (n : ℕ)
        (W : Set (Hypergraph S (Set S) × Hypergraph S (Set S))) (d : Set S → Set S → ℕ),
        h ≤ n ∧ IsLevelSpan G H η k n l m T W d := by
  rw [(stableSpan S α β).choose_spec]
  simp only [readBetween]
  constructor
  · rintro ⟨U,V,K,v,e,n,W,d,hn,p,a,b,c,u⟩
    obtain ⟨W,rfl⟩ := (pairCode S (Set S)).surjective W
    obtain ⟨H,η,rfl,rfl,rfl,rfl,rfl,g⟩ := (readSigma hs hc G k n T ht U V K v e W).mp p
    simp only [readAtoms] at u
    refine ⟨H,η,n,W,d,hn,g,(readTangleDistances H n W d).mp a,b,c,?_⟩
    intro H' η' W' d' z f P x y t
    exact u H'.U H'.V η'.imageGraph η'.vMap η'.eMap (pairCode S (Set S) W') d' z
      ((readSigma hs hc G k _ T ht _ _ _ _ _ W').mpr ⟨H',η',rfl,rfl,rfl,rfl,rfl,f.isSpan'⟩)
      ((readMove G k n l T ht H H' η η' W W' d d' z g f.isSpan').mpr f) P x y t
  · rintro ⟨H,η,n,W,d,hn,g⟩
    refine ⟨H.U,H.V,η.imageGraph,η.vMap,η.eMap,n,pairCode S (Set S) W,d,hn,
      (readSigma hs hc G k n T ht _ _ _ _ _ W).mpr ⟨H,η,rfl,rfl,rfl,rfl,rfl,g.isSpan⟩,
      (readTangleDistances H n W d).mpr g.hasMetric,g.order_ge,g.not_stepped,?_⟩
    intro U' V' K' v' e' W' d' z p f P x y t
    obtain ⟨W',rfl⟩ := (pairCode S (Set S)).surjective W'
    obtain ⟨H',η',rfl,rfl,rfl,rfl,rfl,j⟩ := (readSigma hs hc G k _ T ht U' V' K' v' e' W').mp p
    simp only [readAtoms]
    exact g.no_local_stepped_rearrangement
      ((readMove G k n l T ht H H' η η' W W' d d' z g.isSpan j).mp f) (P := P) (u := x) (v := y) t
end Animals
set_option maxHeartbeats 1400000 in
theorem readHorn : addHorn.choose ↔ GM16Theorem63Statement := by
  rw [addHorn.choose_spec]
  constructor
  · intro x S top t2 hs hc p t a m hm
    obtain ⟨b,h,hh,y⟩ := x S ((readSealed S).mpr hs) hc p t a m hm
    refine ⟨b,h,hh,?_⟩
    intro α β G k T ht
    have u := y α β G k (pairCode α β T) ht.finite_V ht.finite_E
    dsimp only at u
    rw [readIncidence,readTangle,readLinks,readControlledGraph,readAnimals hs hc G k T ht,
      readAnimals hs hc G k T ht] at u
    exact u ht.isTangle
  · intro x S top t2 hs hc p t a m hm
    have sf := (readSealed S).mp hs
    obtain ⟨b,h,hh,y⟩ := x sf hc p t a m hm
    refine ⟨b,h,hh,?_⟩
    intro α β R G k T v e
    obtain ⟨T,rfl⟩ := (pairCode α β).surjective T
    dsimp only
    rw [readIncidence,readTangle,readLinks,readControlledGraph]
    intro ht
    let tg : IsGraphTangle G k T := ⟨v,e,ht⟩
    rw [readAnimals sf hc G k T tg, readAnimals sf hc G k T tg]
    exact y G k T tg

set_option maxHeartbeats 2400000 in
theorem readHair : addHair.choose ↔ GM16Theorem71Statement := by
  rw [addHair.choose_spec]
  constructor
  · intro x S top t2 hs hc t a b l h f m hh hf hm
    obtain ⟨n,r,hn,y⟩ := x S ((readSealed S).mpr hs) hc t a b l h f m hh hf hm
    refine ⟨n,r,hn,?_⟩
    intro α β G k T ht A
    have u := y α β G k (pairCode α β T) ht.finite_V ht.finite_E
    dsimp only at u
    rw [readIncidence,readTangle,readAnimals hs hc G k T ht,readAnimals hs hc G k T ht] at u
    rcases u ht.isTangle A with ⟨S',top',t2',hs',hc',hh',w⟩|i|⟨Z,v,e,i,j,g,w⟩
    · have sf := (readSealed S').mp hs'
      obtain ⟨J,ι,n',W',hn',s⟩ := (readLarge sf hc' G k f T ht).mp w
      exact .inl ⟨S',top',t2',J,ι,n',W',sf,hc',((newHandle S S').choose_spec true).mp hh',hn',s⟩
    · exact .inr (.inl i)
    · have hd := isGraphTangle_deleteGraphVerticesTangle ht i g
      rw [readIncidence,readRemoved] at w
      obtain ⟨J,ι,n',W',d',hn',s⟩ := (readStable hs hc _ _ _ hd l (2*m) h).mp w
      exact .inr (.inr ⟨Z,J,ι,n',W',d',i,j,g,hn',s⟩)
  · intro x S top t2 hs hc t a b l h f m hh hf hm
    have sf := (readSealed S).mp hs
    obtain ⟨n,r,hn,y⟩ := x sf hc t a b l h f m hh hf hm
    refine ⟨n,r,hn,?_⟩
    intro α β R G k T v e
    obtain ⟨T,rfl⟩ := (pairCode α β).surjective T
    dsimp only
    rw [readIncidence,readTangle]
    intro ht
    let tg : IsGraphTangle G k T := ⟨v,e,ht⟩
    rw [readAnimals sf hc G k T tg,readAnimals sf hc G k T tg]
    intro A
    rcases y G k T tg A with ⟨S',top',t2',J,ι,n',W',hs',hc',hh',hn',w⟩|i|⟨Z,J,ι,n',W',d',i,j,g,hn',w⟩
    · exact .inl ⟨S',top',t2',(readSealed S').mpr hs',hc',((newHandle S S').choose_spec true).mpr hh',
        (readLarge hs' hc' G k f T tg).mpr ⟨J,ι,n',W',hn',w⟩⟩
    · exact .inr (.inl i)
    · have hd := isGraphTangle_deleteGraphVerticesTangle tg i g
      have vf : V(G.induce (V(G) \ Z)).Finite := hd.finite_V
      have ef : E(G.induce (V(G) \ Z)).Finite := hd.finite_E
      refine .inr (.inr ⟨Z,vf,ef,i,j,g,?_⟩)
      rw [readIncidence,readRemoved]
      exact (readStable sf hc _ _ _ hd l (2*m) h).mpr ⟨J,ι,n',W',d',hn',w⟩

set_option maxHeartbeats 2300000 in
theorem readSplit : spanOrSplit.choose ↔ GM16Theorem72Statement := by
  rw [spanOrSplit.choose_spec]
  constructor
  · intro x S top t2 hs hc p f m
    obtain ⟨c,l,r,h,hh,y⟩ := x S ((readSealed S).mpr hs) hc p f m
    refine ⟨c,l,r,h,hh,?_⟩
    intro α β G k n T H η W d ht hn z
    have u := y α β G k (pairCode α β T) ht.finite_V ht.finite_E
    dsimp only at u
    rw [readIncidence,readTangle,readLinks,readControlledGraph] at u
    rcases u ht.isTangle ((readStable hs hc G k T ht l m h).mpr ⟨H,η,n,W,d,hn,z⟩) with
      ⟨S',top',t2',hs',hc',hh',w⟩|⟨U,D,v,i,j,g⟩|w
    · have sf := (readSealed S').mp hs'
      obtain ⟨J,ι,n',W',hn',s⟩ := (readLarge sf hc' G k f T ht).mp w
      exact .inl ⟨S',top',t2',J,ι,n',W',sf,hc',((newHandle S S').choose_spec false).mp hh',hn',s⟩
    · obtain ⟨U,rfl⟩ := (packSoc α β).surjective U
      let a := fun t => D (soc α β t)
      exact .inr (.inl ⟨U,a,v,(readDividedBy _ _ _).mp i,(readRestricted _ _ _ _).mp j,
        (readDisc U a v).mp g⟩)
    · exact .inr (.inr w)
  · intro x S top t2 hs hc p f m
    have sf := (readSealed S).mp hs
    obtain ⟨c,l,r,h,hh,y⟩ := x sf hc p f m
    refine ⟨c,l,r,h,hh,?_⟩
    intro α β D R G k T v e
    obtain ⟨T,rfl⟩ := (pairCode α β).surjective T
    dsimp only
    rw [readIncidence,readTangle,readLinks,readControlledGraph]
    intro ht u
    let tg : IsGraphTangle G k T := ⟨v,e,ht⟩
    obtain ⟨H,η,n,W,d,hn,z⟩ := (readStable sf hc G k T tg l m h).mp u
    rcases y G k n T H η W d tg hn z with ⟨S',top',t2',J,ι,n',W',hs',hc',hh',hn',w⟩|⟨U,A,b,i,j,g⟩|w
    · exact .inl ⟨S',top',t2',(readSealed S').mpr hs',hc',((newHandle S S').choose_spec false).mpr hh',
        (readLarge hs' hc' G k f T tg).mpr ⟨J,ι,n',W',hn',w⟩⟩
    · exact .inr (.inl ⟨packSoc α β U,(fun t => A ((soc α β).symm t)),b,(readDividedBy _ _ _).mpr i,
        (readRestricted _ _ _ _).mpr j,(readDisc U A b).mpr g⟩)
    · exact .inr (.inr w)

end

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro he hs
  letI : SurfaceFacts := readSurface hs
  letI : BoundaryInput := ⟨OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.boundaryDiscs.choose_spec.mp he⟩
  intro hm hw ha hb hc
  letI : InductionInput := ⟨readFacts.mp hm,readWide.mp hw,readHorn.mp ha,readHair.mp hb,readSplit.mp hc⟩
  exact readAlt.mpr GraphMinor.GM16.theorem_4_1_proof
