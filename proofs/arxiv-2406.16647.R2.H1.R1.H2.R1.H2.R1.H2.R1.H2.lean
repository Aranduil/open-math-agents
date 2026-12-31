import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1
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
variable {α β : Type*}
structure Hypergraph (α β : Type*) where
  vertexSet : Set α
  edgeSet : Set β
  Inc : β → α → Prop
  vertex_mem_of_inc : ∀ ⦃e : β⦄ ⦃v : α⦄, Inc e v → v ∈ vertexSet
  edge_mem_of_inc : ∀ ⦃e : β⦄ ⦃v : α⦄, Inc e v → e ∈ edgeSet
  vertexSet_finite : vertexSet.Finite
  edgeSet_finite : edgeSet.Finite
namespace Hypergraph
def ends (G : Hypergraph α β) (e : β) : Set α := {v | G.Inc e v}
def deleteEdges (G : Hypergraph α β) (F : Set β) : Hypergraph α β where
  vertexSet := G.vertexSet
  edgeSet := G.edgeSet \ F
  Inc e v := G.Inc e v ∧ e ∉ F
  vertex_mem_of_inc _ _ h := G.vertex_mem_of_inc h.1
  edge_mem_of_inc _ _ h := ⟨G.edge_mem_of_inc h.1, h.2⟩
  vertexSet_finite := G.vertexSet_finite
  edgeSet_finite := G.edgeSet_finite.subset Set.sdiff_subset
def skeleton (G : Hypergraph α β) : SimpleGraph α where
  Adj x y := x ≠ y ∧ ∃ e, G.Inc e x ∧ G.Inc e y
  symm := ⟨fun _ _ ⟨hxy, e, hx, hy⟩ ↦ ⟨hxy.symm, e, hy, hx⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
end Hypergraph
structure RootedHypergraph (α β : Type*) extends Hypergraph α β where
  roots : List α
  roots_nodup : roots.Nodup
  roots_subset : ∀ v ∈ roots, v ∈ vertexSet
namespace RootedHypergraph
end RootedHypergraph
def Hypergraph.toRooted (G : Hypergraph α β) : RootedHypergraph α β where
  toHypergraph := G
  roots := []
  roots_nodup := List.nodup_nil
  roots_subset _ h := absurd h List.not_mem_nil
end GraphMinor
end
section
namespace GraphMinor
open Graph
variable {α β α' β' : Type*}
def GraphConnected (K : Graph α β) : Prop :=
  V(K).Nonempty ∧ ∀ x ∈ V(K), ∀ y ∈ V(K), Relation.ReflTransGen K.Adj x y
structure IsMinorModel (H : Graph α' β') (G : Graph α β) (ηv : α' → Set α) (ηe : β' → β) :
    Prop where
  vertex_nonempty : ∀ v ∈ V(H), (ηv v).Nonempty
  vertex_subset : ∀ v ∈ V(H), ηv v ⊆ V(G)
  edge_mem : ∀ e ∈ E(H), ηe e ∈ E(G)
  vertex_disjoint : ∀ v₁ ∈ V(H), ∀ v₂ ∈ V(H), v₁ ≠ v₂ → Disjoint (ηv v₁) (ηv v₂)
  edge_injOn : Set.InjOn ηe E(H)
  inc_iff : ∀ v ∈ V(H), ∀ e ∈ E(H), H.Inc e v ↔ ∃ x ∈ ηv v, G.Inc (ηe e) x
  isLoopAt_iff : ∀ v ∈ V(H), ∀ e ∈ E(H), H.IsLoopAt e v ↔ ∀ x, G.Inc (ηe e) x → x ∈ ηv v
  connected : ∀ v ∈ V(H), ∃ K ≤ G.deleteEdges (ηe '' E(H)), V(K) = ηv v ∧ GraphConnected K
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
namespace GraphMinor.Surface
open Set Topology unitInterval Graph
universe u v w
abbrev EuclideanPlane : Type := EuclideanSpace ℝ (Fin 2)
def ClosedUnitDisc : Set EuclideanPlane :=
  Metric.closedBall 0 1
def OpenUnitDisc : Set EuclideanPlane :=
  Metric.ball 0 1
def UnitCircle : Set EuclideanPlane :=
  Metric.sphere 0 1
def componentsIn {S : Type u} [TopologicalSpace S] (F : Set S) : Set (Set S) :=
  (connectedComponentIn F) '' F
def arcComponentsIn {S : Type u} [TopologicalSpace S] (F : Set S) : Set (Set S) :=
  {C : Set S | C.Nonempty ∧ C ⊆ F ∧ IsPathConnected C ∧
    ∀ D : Set S, D ⊆ F → IsPathConnected D → C ⊆ D → D = C}
def IsInteriorPoint {S : Type u} [TopologicalSpace S] (x : S) : Prop :=
  ∃ U : Set S, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ OpenUnitDisc)
def IsManifoldPoint {S : Type u} [TopologicalSpace S] (x : S) : Prop :=
  ∃ (U : Set S) (V : Set (EuclideanHalfSpace 2)),
    IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ Nonempty (U ≃ₜ V)
def bd (S : Type u) [TopologicalSpace S] : Set S :=
  {x : S | ¬ IsInteriorPoint x}
def IsSurface (S : Type u) [TopologicalSpace S] : Prop :=
  CompactSpace S ∧ T2Space S ∧ ∀ x : S, IsManifoldPoint x
def cuffs (S : Type u) [TopologicalSpace S] : Set (Set S) :=
  componentsIn (bd S)
def tilde {S : Type u} [TopologicalSpace S] (X : Set S) : Set S :=
  closure X \ X
def IsClosedDisc {S : Type u} [TopologicalSpace S] (Δ : Set S) : Prop :=
  Nonempty (ClosedUnitDisc ≃ₜ Δ)
def discBd {S : Type u} [TopologicalSpace S] (Δ : Set S) : Set S :=
  Subtype.val '' (bd Δ)
def IsLine {S : Type u} [TopologicalSpace S] (L : Set S) : Prop :=
  Nonempty (unitInterval ≃ₜ L)
def IsLineWithEnds {S : Type u} [TopologicalSpace S] (L : Set S) (u v : S) : Prop :=
  ∃ f : unitInterval ≃ₜ L, (f 0).1 = u ∧ (f 1).1 = v
def lineEnds {S : Type u} [TopologicalSpace S] (L : Set S) : Set S :=
  {u : S | ∃ v : S, IsLineWithEnds L u v}
def IsOArc {S : Type u} [TopologicalSpace S] (F : Set S) : Prop :=
  Nonempty (Circle ≃ₜ F)
namespace Drawing
variable {S : Type u} [TopologicalSpace S]
end Drawing
namespace Painting
variable {S : Type u} [TopologicalSpace S]
end Painting
namespace GraphWalk
variable {α : Type u} {β : Type v} {G : Graph α β}
end GraphWalk
end GraphMinor.Surface
end
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface
universe u
variable {S : Type u} [TopologicalSpace S]
noncomputable def cuffPoint {Θ : Set S} (f : Circle ≃ₜ Θ) (t : ℝ) : S :=
  (f (Circle.exp t)).1
def InOrderOn (Θ : Set S) (n₁ n₂ n₃ n₄ : S) : Prop :=
  ∃ (f : Circle ≃ₜ Θ) (t₁ t₂ t₃ t₄ : ℝ), t₁ ≤ t₂ ∧ t₂ ≤ t₃ ∧ t₃ ≤ t₄ ∧ t₄ ≤ t₁ + 2 * Real.pi ∧
    cuffPoint f t₁ = n₁ ∧ cuffPoint f t₂ = n₂ ∧ cuffPoint f t₃ = n₃ ∧ cuffPoint f t₄ = n₄
def ImmediatelyPrecedes {Θ : Set S} (f : Circle ≃ₜ Θ) (n : S) (A : Set S) : Prop :=
  ∃ t₀ t₁ : ℝ, t₀ < t₁ ∧ t₁ ≤ t₀ + 2 * Real.pi ∧ cuffPoint f t₀ = n ∧
    A = cuffPoint f '' Ioo t₀ t₁
structure Painting (S : Type u) [TopologicalSpace S] where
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
universe u
def CuffStatement : Prop :=
  ∀ (S : Type u) [TopologicalSpace S], IsSurface S →
    IsClosed (bd S) ∧ (cuffs S).Finite ∧ ∀ C ∈ cuffs S, IsOArc C
def IsJordanSplit {S : Type u} [TopologicalSpace S] (F A B : Set S) : Prop :=
  A ≠ B ∧ componentsIn (univ \ F) = {A, B} ∧ frontier A = F ∧ frontier B = F
def PushOffStatement : Prop :=
  ∀ (S : Type) [TopologicalSpace S], IsSurface S → ∀ (ι : Type) [Finite ι] (N Z : Set S)
    (D L : ι → Set S), N.Finite → IsClosed Z → (∀ i, IsClosedDisc (D i)) →
    (∀ i, ∃ a b, IsLineWithEnds (L i) a b ∧ D i ∩ N = {a, b} ∧ a ∈ discBd (D i) ∧
      b ∈ discBd (D i) ∧ L i ⊆ D i ∧
      ((L i \ {a, b} ⊆ D i \ discBd (D i) ∧ D i ∩ bd S ⊆ N) ∨ L i = D i ∩ bd S)) →
    (∀ i j, i ≠ j → D i ∩ D j ⊆ N) → (∀ i, D i ∩ Z ⊆ N) →
    ∀ F : Set S, IsOArc F → F ∩ Z ⊆ N → (∀ i, F ∩ L i ⊆ N) →
    ∃ h : S ≃ₜ S, (∀ n ∈ N, h n = n) ∧ (h '' F) ∩ Z ⊆ N ∧ ∀ i, (h '' F) ∩ D i ⊆ N
end GraphMinor.Surface
end
section
namespace GraphMinor.GM04
open SimpleGraph
variable {Ω α β α' β' : Type*}
def completeSubgraph (V : Set α) : (⊤ : SimpleGraph α).Subgraph :=
  (⊤ : (⊤ : SimpleGraph α).Subgraph).induce V
@[simp]
theorem completeSubgraph_adj {V : Set α} {u v : α} :
    (completeSubgraph V).Adj u v ↔ u ∈ V ∧ v ∈ V ∧ u ≠ v := Iff.rfl
@[simp]
theorem le_completeSubgraph_iff {V : Set α} {K : (⊤ : SimpleGraph α).Subgraph} :
    K ≤ completeSubgraph V ↔ K.verts ⊆ V := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun u v hadj ↦ ?_⟩⟩
  exact ⟨h (K.edge_vert hadj), h (K.edge_vert hadj.symm), hadj.ne⟩
def emptySubgraph (V : Set α) : (⊤ : SimpleGraph α).Subgraph where
  verts := V
  Adj _ _ := False
  adj_sub := False.elim
  edge_vert := False.elim
@[simp]
theorem emptySubgraph_verts (V : Set α) : (emptySubgraph V).verts = V := rfl
@[simp]
theorem not_emptySubgraph_adj {V : Set α} {u v : α} : ¬(emptySubgraph V).Adj u v := id
def componentVerts (K : (⊤ : SimpleGraph α).Subgraph) (x : K.verts) : Set α :=
  {w | ∃ hw : w ∈ K.verts, K.coe.Reachable x ⟨w, hw⟩}
@[simp]
theorem mem_componentVerts_iff {K : (⊤ : SimpleGraph α).Subgraph} {x : K.verts} {w : α} :
    w ∈ componentVerts K x ↔ ∃ hw : w ∈ K.verts, K.coe.Reachable x ⟨w, hw⟩ := Iff.rfl
theorem componentVerts_subset (K : (⊤ : SimpleGraph α).Subgraph) (x : K.verts) :
    componentVerts K x ⊆ K.verts :=
  fun _ ⟨hw, _⟩ ↦ hw
theorem self_mem_componentVerts (K : (⊤ : SimpleGraph α).Subgraph) (x : K.verts) :
    (x : α) ∈ componentVerts K x :=
  ⟨x.2, Reachable.refl x⟩
theorem componentVerts_eq_iff {K : (⊤ : SimpleGraph α).Subgraph} {x y : K.verts} :
    componentVerts K x = componentVerts K y ↔ K.coe.Reachable x y := by
  constructor
  · intro h
    have hy : (y : α) ∈ componentVerts K x := h ▸ self_mem_componentVerts K y
    obtain ⟨_, hr⟩ := hy
    exact hr
  · intro hxy
    ext w
    simp only [mem_componentVerts_iff]
    exact ⟨fun ⟨hw, hr⟩ ↦ ⟨hw, hxy.symm.trans hr⟩, fun ⟨hw, hr⟩ ↦ ⟨hw, hxy.trans hr⟩⟩
def component (K : (⊤ : SimpleGraph α).Subgraph) (x : K.verts) : (⊤ : SimpleGraph α).Subgraph :=
  K.induce (componentVerts K x)
@[simp]
theorem component_verts (K : (⊤ : SimpleGraph α).Subgraph) (x : K.verts) :
    (component K x).verts = componentVerts K x := rfl
theorem component_eq_iff {K : (⊤ : SimpleGraph α).Subgraph} {x y : K.verts} :
    component K x = component K y ↔ K.coe.Reachable x y := by
  refine ⟨fun h ↦ componentVerts_eq_iff.mp (congrArg Subgraph.verts h), fun h ↦ ?_⟩
  have hv : componentVerts K x = componentVerts K y := componentVerts_eq_iff.mpr h
  simp only [component, hv]
def IsComponent (K D : (⊤ : SimpleGraph α).Subgraph) : Prop :=
  ∃ x : K.verts, D = component K x
theorem IsComponent.eq_of_mem {K D₁ D₂ : (⊤ : SimpleGraph α).Subgraph}
    (h₁ : IsComponent K D₁) (h₂ : IsComponent K D₂) {v : α} (hv₁ : v ∈ D₁.verts)
    (hv₂ : v ∈ D₂.verts) : D₁ = D₂ := by
  obtain ⟨x₁, rfl⟩ := h₁
  obtain ⟨x₂, rfl⟩ := h₂
  obtain ⟨hv, hr₁⟩ := hv₁
  obtain ⟨_, hr₂⟩ := hv₂
  exact component_eq_iff.mpr (hr₁.trans hr₂.symm)
def IsCompleteSubgraph (D : (⊤ : SimpleGraph α).Subgraph) : Prop :=
  D = completeSubgraph D.verts
theorem isCompleteSubgraph_iff {D : (⊤ : SimpleGraph α).Subgraph} :
    IsCompleteSubgraph D ↔ ∀ u ∈ D.verts, ∀ v ∈ D.verts, u ≠ v → D.Adj u v := by
  refine ⟨fun h u hu v hv hne ↦ ?_, fun h ↦ ?_⟩
  · rw [h]
    exact ⟨hu, hv, hne⟩
  · ext u v
    · rfl
    · exact ⟨fun hadj ↦ ⟨D.edge_vert hadj, D.edge_vert hadj.symm, hadj.ne⟩,
        fun ⟨hu, hv, hne⟩ ↦ h u hu v hv hne⟩
def IsGrouping (V : Set α) (K : (⊤ : SimpleGraph α).Subgraph) : Prop :=
  K ≤ completeSubgraph V ∧ ∀ D, IsComponent K D → IsCompleteSubgraph D
theorem isGrouping_iff {V : Set α} {K : (⊤ : SimpleGraph α).Subgraph} :
    IsGrouping V K ↔ K.verts ⊆ V ∧ ∀ a b c, a ≠ c → K.Adj a b → K.Adj b c → K.Adj a c := by
  constructor
  · rintro ⟨hKV, hcomp⟩
    refine ⟨le_completeSubgraph_iff.mp hKV, fun a b c hac hab hbc ↦ ?_⟩
    have ha : a ∈ K.verts := K.edge_vert hab
    have hb : b ∈ K.verts := K.edge_vert hbc
    have hc : c ∈ K.verts := K.edge_vert hbc.symm
    let x : K.verts := ⟨a, ha⟩
    have hD := isCompleteSubgraph_iff.mp (hcomp (component K x) ⟨x, rfl⟩)
    have haD : a ∈ (component K x).verts := self_mem_componentVerts K x
    have hcD : c ∈ (component K x).verts := by
      refine ⟨hc, ?_⟩
      exact (Adj.reachable hab.coe).trans (Adj.reachable hbc.coe)
    exact (hD a haD c hcD hac).2.2
  · rintro ⟨hKV, htrans⟩
    refine ⟨le_completeSubgraph_iff.mpr hKV, ?_⟩
    rintro D ⟨x, rfl⟩
    rw [isCompleteSubgraph_iff]
    intro u ⟨hu, hxu⟩ v ⟨hv, hxv⟩ huv
    refine ⟨⟨hu, hxu⟩, ⟨hv, hxv⟩, ?_⟩
    have hreach : K.coe.Reachable ⟨u, hu⟩ ⟨v, hv⟩ := hxu.symm.trans hxv
    suffices ∀ (y z : K.verts), K.coe.Reachable y z → y.1 ≠ z.1 → K.Adj y.1 z.1 from
      this ⟨u, hu⟩ ⟨v, hv⟩ hreach huv
    intro y z hr
    rw [reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => intro hne; exact absurd rfl hne
    | @tail w z _ hwz ih =>
      intro hyz
      by_cases hyw : y.1 = w.1
      · rw [hyw]
        exact hwz
      · exact htrans y.1 w.1 z.1 hyz (ih hyw) hwz
def IsPairing (V : Set α) (K : (⊤ : SimpleGraph α).Subgraph) : Prop :=
  IsGrouping V K ∧ ∀ D, IsComponent K D → D.verts.ncard ≤ 2
theorem isPairing_iff {V : Set α} (hV : V.Finite) {K : (⊤ : SimpleGraph α).Subgraph} :
    IsPairing V K ↔ K.verts ⊆ V ∧ ∀ a b c, K.Adj a b → K.Adj a c → b = c := by
  constructor
  · rintro ⟨⟨hKV, _⟩, hcard⟩
    have hKsub : K.verts ⊆ V := le_completeSubgraph_iff.mp hKV
    refine ⟨hKsub, fun a b c hab hac ↦ ?_⟩
    by_contra hbc
    have ha : a ∈ K.verts := K.edge_vert hab
    have hb : b ∈ K.verts := K.edge_vert hab.symm
    have hc : c ∈ K.verts := K.edge_vert hac.symm
    let x : K.verts := ⟨a, ha⟩
    have hle : (componentVerts K x).ncard ≤ 2 := hcard (component K x) ⟨x, rfl⟩
    have haD : a ∈ componentVerts K x := self_mem_componentVerts K x
    have hbD : b ∈ componentVerts K x := ⟨hb, Adj.reachable hab.coe⟩
    have hcD : c ∈ componentVerts K x := ⟨hc, Adj.reachable hac.coe⟩
    have hsub : ({a, b, c} : Set α) ⊆ componentVerts K x := by
      intro z hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have h3 : ({a, b, c} : Set α).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem, Set.ncard_pair hbc]
      simp [hab.ne, hac.ne]
    have hfin : (componentVerts K x).Finite :=
      hV.subset ((componentVerts_subset K x).trans hKsub)
    have hle3 := Set.ncard_le_ncard hsub hfin
    omega
  · rintro ⟨hKV, huniq⟩
    have hgrp : IsGrouping V K := by
      rw [isGrouping_iff]
      refine ⟨hKV, fun a b c hac hab hbc ↦ ?_⟩
      exfalso
      exact hac (huniq b a c hab.symm hbc)
    refine ⟨hgrp, ?_⟩
    rintro D ⟨x, rfl⟩
    have hreach_sub : ∀ y : K.verts, K.coe.Reachable x y →
        y.1 = x.1 ∨ K.Adj x.1 y.1 := by
      intro y hr
      rw [reachable_iff_reflTransGen] at hr
      induction hr with
      | refl => exact Or.inl rfl
      | @tail z w _ hzw ih =>
        rcases ih with hzx | hxz
        · right
          rw [← hzx]
          exact hzw
        · left
          exact (huniq z.1 x.1 w.1 hxz.symm hzw).symm
    by_cases h : ∃ b, K.Adj x.1 b
    · obtain ⟨b, hab⟩ := h
      have hsub : (component K x).verts ⊆ {x.1, b} := by
        rintro w ⟨hw, hr⟩
        rcases hreach_sub ⟨w, hw⟩ hr with hwx | hxw
        · exact Or.inl hwx
        · exact Or.inr (huniq x.1 b w hab hxw).symm
      exact (Set.ncard_le_ncard hsub (Set.toFinite {x.1, b})).trans (Set.ncard_pair hab.ne).le
    · push Not at h
      have hsub : (component K x).verts ⊆ {x.1} := by
        rintro w ⟨hw, hr⟩
        rcases hreach_sub ⟨w, hw⟩ hr with hwx | hxw
        · exact hwx
        · exact (h w hxw).elim
      exact (Set.ncard_le_ncard hsub (Set.toFinite {x.1})).trans (by simp)
structure Patch (α : Type*) where
  verts : Set α
  groupings : Set ((⊤ : SimpleGraph α).Subgraph)
  isGrouping : ∀ δ ∈ groupings, IsGrouping verts δ
  verts_eq : ∀ δ ∈ groupings, δ.verts = verts
instance : Membership ((⊤ : SimpleGraph α).Subgraph) (Patch α) where
  mem Δ δ := δ ∈ Δ.groupings
def Patch.IsFree (Δ : Patch α) : Prop :=
  ∀ δ : (⊤ : SimpleGraph α).Subgraph, IsGrouping Δ.verts δ → δ.verts = Δ.verts → δ ∈ Δ
structure Patchwork (Ω α β : Type*) where
  G : RootedHypergraph α β
  dom : Set β
  μ : β → List α
  Δ : β → Patch α
  φ : β → Ω
  dom_subset : dom ⊆ G.edgeSet
  μ_nodup : ∀ e ∈ dom, (μ e).Nodup
  μ_set : ∀ e ∈ dom, {v | v ∈ μ e} = G.ends e
  Δ_verts : ∀ e ∈ G.edgeSet, (Δ e).verts = G.ends e
  Δ_free : ∀ e ∈ G.edgeSet, e ∉ dom → (Δ e).IsFree
def realizationOf (G : Hypergraph α β) (δ : β → (⊤ : SimpleGraph α).Subgraph) :
    (⊤ : SimpleGraph α).Subgraph :=
  emptySubgraph G.vertexSet ⊔ ⨆ e ∈ G.edgeSet, δ e
@[simp]
theorem realizationOf_adj {G : Hypergraph α β} {δ : β → (⊤ : SimpleGraph α).Subgraph} {u v : α} :
    (realizationOf G δ).Adj u v ↔ ∃ e ∈ G.edgeSet, (δ e).Adj u v := by
  simp [realizationOf]
def Patchwork.IsRealization (P : Patchwork Ω α β) (H : (⊤ : SimpleGraph α).Subgraph) : Prop :=
  ∃ δ : β → (⊤ : SimpleGraph α).Subgraph,
    (∀ e ∈ P.G.edgeSet, δ e ∈ P.Δ e) ∧ H = realizationOf P.G.toHypergraph δ
def MarchCorresponds (π : List α) (π' : List α') (x : α) (y : α') : Prop :=
  ∃ (i : ℕ) (hi : i < π.length) (hi' : i < π'.length), π[i] = x ∧ π'[i] = y
def marchMapSubgraph (π : List α) (π' : List α') (δ : (⊤ : SimpleGraph α).Subgraph) :
    (⊤ : SimpleGraph α').Subgraph where
  verts := {y | ∃ x ∈ δ.verts, MarchCorresponds π π' x y}
  Adj y₁ y₂ := y₁ ≠ y₂ ∧ ∃ x₁ x₂, MarchCorresponds π π' x₁ y₁ ∧ MarchCorresponds π π' x₂ y₂ ∧
    δ.Adj x₁ x₂
  adj_sub h := h.1
  edge_vert := by
    rintro y₁ y₂ ⟨_, x₁, x₂, hx₁, _, hadj⟩
    exact ⟨x₁, δ.edge_vert hadj, hx₁⟩
  symm := ⟨by
    rintro y₁ y₂ ⟨hne, x₁, x₂, hx₁, hx₂, hadj⟩
    exact ⟨hne.symm, x₂, x₁, hx₂, hx₁, δ.adj_symm hadj⟩⟩
structure IsExpansion [Preorder Ω] (P : Patchwork Ω α β) (P' : Patchwork Ω α' β')
    (ηv : α → Set α') (ηe : β → β') : Prop where
  vertex_nonempty : ∀ v ∈ P.G.vertexSet, (ηv v).Nonempty
  vertex_subset : ∀ v ∈ P.G.vertexSet, ηv v ⊆ P'.G.vertexSet
  edge_mem : ∀ e ∈ P.G.edgeSet, ηe e ∈ P'.G.edgeSet
  vertex_disjoint : ∀ v₁ ∈ P.G.vertexSet, ∀ v₂ ∈ P.G.vertexSet, v₁ ≠ v₂ →
    Disjoint (ηv v₁) (ηv v₂)
  edge_injOn : Set.InjOn ηe P.G.edgeSet
  mem_dom_iff : ∀ e ∈ P.G.edgeSet, e ∈ P.dom ↔ ηe e ∈ P'.dom
  ends_nonempty : ∀ e ∈ P.G.edgeSet, e ∉ P.dom → ∀ v, P.G.Inc e v →
    ∃ v' ∈ ηv v, P'.G.Inc (ηe e) v'
  μ_length : ∀ e ∈ P.dom, (P.μ e).length = (P'.μ (ηe e)).length
  μ_mem : ∀ e ∈ P.dom, ∀ (i : ℕ) (hi : i < (P.μ e).length) (hi' : i < (P'.μ (ηe e)).length),
    (P'.μ (ηe e))[i] ∈ ηv (P.μ e)[i]
  roots_length : P.G.roots.length = P'.G.roots.length
  roots_mem : ∀ (i : ℕ) (hi : i < P.G.roots.length) (hi' : i < P'.G.roots.length),
    P'.G.roots[i] ∈ ηv P.G.roots[i]
  maps_Δ : ∀ e ∈ P.dom,
    Set.MapsTo (marchMapSubgraph (P.μ e) (P'.μ (ηe e))) (P.Δ e).groupings (P'.Δ (ηe e)).groupings
  φ_le : ∀ e ∈ P.G.edgeSet, P.φ e ≤ P'.φ (ηe e)
def _root_.GraphMinor.RootedHypergraph.deleteEdges (G : RootedHypergraph α β) (F : Set β) :
    RootedHypergraph α β where
  toHypergraph := G.toHypergraph.deleteEdges F
  roots := G.roots
  roots_nodup := G.roots_nodup
  roots_subset := G.roots_subset
def Patchwork.deleteEdges (P : Patchwork Ω α β) (F : Set β) : Patchwork Ω α β where
  G := P.G.deleteEdges F
  dom := P.dom \ F
  μ := P.μ
  Δ := P.Δ
  φ := P.φ
  dom_subset := Set.sdiff_subset_sdiff P.dom_subset subset_rfl
  μ_nodup e he := P.μ_nodup e he.1
  μ_set e he := by
    rw [P.μ_set e he.1]
    ext v
    exact ⟨fun hv ↦ ⟨hv, he.2⟩, fun hv ↦ hv.1⟩
  Δ_verts e he := by
    rw [P.Δ_verts e he.1]
    ext v
    exact ⟨fun hv ↦ ⟨hv, he.2⟩, fun hv ↦ hv.1⟩
  Δ_free e he hnd := P.Δ_free e he.1 fun hd ↦ hnd ⟨hd, he.2⟩
def Realizes (P : Patchwork Ω α β) (P' : Patchwork Ω α' β') (ηv : α → Set α') (ηe : β → β')
    (H : (⊤ : SimpleGraph α').Subgraph) : Prop :=
  (P'.deleteEdges (ηe '' P.G.edgeSet)).IsRealization H ∧
    ∀ v ∈ P.G.vertexSet, ∃ D, IsComponent H D ∧ D.verts = ηv v
def IsRealizableExpansion [Preorder Ω] (P : Patchwork Ω α β) (P' : Patchwork Ω α' β')
    (ηv : α → Set α') (ηe : β → β') : Prop :=
  IsExpansion P P' ηv ηe ∧ ∃ H, Realizes P P' ηv ηe H
def Simulated [Preorder Ω] (P : Patchwork Ω α β) (P' : Patchwork Ω α' β') : Prop :=
  ∃ (ηv : α → Set α') (ηe : β → β'), IsRealizableExpansion P P' ηv ηe
end GraphMinor.GM04
end
section
namespace GraphMinor.GM04
open SimpleGraph
universe u v w
variable {Ω : Type w} {α : Type u} {β : Type v}
theorem emptySubgraph_isGrouping (V : Set α) : IsGrouping V (emptySubgraph V) := by
  rw [isGrouping_iff]
  exact ⟨subset_rfl, fun _ _ _ _ h ↦ False.elim h⟩
theorem completeSubgraph_isGrouping (V : Set α) : IsGrouping V (completeSubgraph V) := by
  rw [isGrouping_iff]
  exact ⟨subset_rfl, fun a b c hac ⟨ha, _, _⟩ ⟨_, hc, _⟩ ↦ ⟨ha, hc, hac⟩⟩
@[simp]
theorem realizationOf_verts {G : Hypergraph α β} {δ : β → (⊤ : SimpleGraph α).Subgraph}
    (hδ : ∀ e ∈ G.edgeSet, (δ e).verts = G.ends e) :
    (realizationOf G δ).verts = G.vertexSet := by
  ext v
  simp only [realizationOf, Subgraph.verts_sup, emptySubgraph_verts, Subgraph.verts_iSup,
    Set.mem_union, Set.mem_iUnion, exists_prop]
  refine ⟨?_, fun hv ↦ Or.inl hv⟩
  rintro (hv | ⟨e, he, hv⟩)
  · exact hv
  · rw [hδ e he] at hv
    exact G.vertex_mem_of_inc hv
theorem Patchwork.IsRealization.verts_eq {P : Patchwork Ω α β}
    {H : (⊤ : SimpleGraph α).Subgraph} (hH : P.IsRealization H) :
    H.verts = P.G.vertexSet := by
  obtain ⟨δ, hδ, rfl⟩ := hH
  exact realizationOf_verts fun e he ↦ ((P.Δ e).verts_eq (δ e) (hδ e he)).trans (P.Δ_verts e he)
end GraphMinor.GM04
end
section
namespace GraphMinor.GM18
open Hypergraph SimpleGraph
universe u v w
variable {α : Type u} {β : Type v} {Ω : Type w} {ι : Type*}
abbrev UnlabeledPatchwork (α : Type u) (β : Type v) := GM04.Patchwork Unit α β
inductive DisjointUnionLE {Ω₁ Ω₂ : Type*} [LE Ω₁] [LE Ω₂] : Ω₁ ⊕ Ω₂ → Ω₁ ⊕ Ω₂ → Prop
  | inl {x y : Ω₁} : x ≤ y → DisjointUnionLE (Sum.inl x) (Sum.inl y)
  | inr {x y : Ω₂} : x ≤ y → DisjointUnionLE (Sum.inr x) (Sum.inr y)
def DisjointUnionQuasiOrder (Ω₁ Ω₂ : Type*) := Ω₁ ⊕ Ω₂
instance {Ω₁ Ω₂ : Type*} [Preorder Ω₁] [Preorder Ω₂] :
    Preorder (DisjointUnionQuasiOrder Ω₁ Ω₂) where
  le := DisjointUnionLE
  le_refl x := by
    cases x with
    | inl a => exact DisjointUnionLE.inl (le_refl a)
    | inr b => exact DisjointUnionLE.inr (le_refl b)
  le_trans x y z hxy hyz := by
    cases hxy with
    | inl h₁ =>
      cases hyz with
      | inl h₂ => exact DisjointUnionLE.inl (le_trans h₁ h₂)
    | inr h₁ =>
      cases hyz with
      | inr h₂ => exact DisjointUnionLE.inr (le_trans h₁ h₂)
end GraphMinor.GM18
end
section
namespace GraphMinor.GM20
open Set Topology GraphMinor.Surface GraphMinor.GM18
universe u v w
variable {α : Type u} {β : Type v}
structure IsCompletionOf {Ω Ω' : Type*} (P : GM04.Patchwork Ω' α β) (Q : GM04.Patchwork Ω α β) :
    Prop where
  G_eq : Q.G = P.G
  dom_eq : Q.dom = P.dom
  μ_eq : ∀ ⦃e⦄, e ∈ P.dom → Q.μ e = P.μ e
  Δ_eq : ∀ ⦃e⦄, e ∈ P.G.edgeSet → Q.Δ e = P.Δ e
def WellBehaved (𝓕 : Set (UnlabeledPatchwork α β)) : Prop :=
  ∀ (Ω : Type (max u v)) [Preorder Ω], WellQuasiOrderedLE Ω →
    ∀ Q : ℕ → GM04.Patchwork Ω α β, (∀ i, ∃ P ∈ 𝓕, IsCompletionOf P (Q i)) →
      ∃ i j, i < j ∧ GM04.Simulated (Q i) (Q j)
section Distinction
variable {Λ : Type*} [LE Λ] (lam : Hypergraph α β × Hypergraph α β → Λ)
  (G : Hypergraph α β) (𝒯 : Set (Hypergraph α β × Hypergraph α β)) (W : Set (α ⊕ β)) (θ : ℕ)
end Distinction
def IsFree {Ω : Type*} (P : GM04.Patchwork Ω α β) : Prop := ∀ e ∈ P.G.edgeSet, (P.Δ e).IsFree
structure Painting (S : Type) [TopologicalSpace S] where
  U : Set S
  N : Set S
  γ : Set S → List S
  isClosed_U : IsClosed U
  N_subset : N ⊆ U
  finite_N : N.Finite
  bd_subset : bd S ⊆ U
  finite_cells : (arcComponentsIn (U \ N)).Finite
  cell_disc : ∀ c ∈ arcComponentsIn (U \ N), IsClosedDisc (closure c)
  cell_size : ∀ c ∈ arcComponentsIn (U \ N), (tilde c).Finite ∧
    ((tilde c).ncard = 2 ∨ (tilde c).ncard = 3)
  closure_inter : ∀ c ∈ arcComponentsIn (U \ N), closure c ∩ N = tilde c
  tilde_subset : ∀ c ∈ arcComponentsIn (U \ N), tilde c ⊆ discBd (closure c)
  border_cell : ∀ c ∈ arcComponentsIn (U \ N), (c ∩ bd S).Nonempty →
    (tilde c).ncard = 2 ∧ IsLine (closure c ∩ bd S) ∧ lineEnds (closure c ∩ bd S) = tilde c
  γ_nodup : ∀ c ∈ arcComponentsIn (U \ N), (γ c).Nodup
  γ_set : ∀ c ∈ arcComponentsIn (U \ N), {n | n ∈ γ c} = tilde c
namespace Painting
variable {S : Type} [TopologicalSpace S]
def C (Γ : Painting S) : Set (Set S) := arcComponentsIn (Γ.U \ Γ.N)
def IsBorder (c : Set S) : Prop := (c ∩ bd S).Nonempty
def IsThreeConnected (Γ : Painting S) : Prop :=
  (∀ F : Set S, IsOArc F → F ∩ Γ.U ⊆ Γ.N → (F ∩ Γ.N).ncard ≤ 2 →
    ∃ Δ : Set S, IsClosedDisc Δ ∧ discBd Δ = F ∧ {c ∈ Γ.C | c ⊆ Δ}.ncard ≤ 1 ∧ Δ ∩ Γ.N ⊆ F) ∧
  (∀ F : Set S, IsLine F → F ∩ Γ.U ⊆ Γ.N → (F ∩ Γ.N).ncard ≤ 2 → F ∩ bd S = lineEnds F →
    ∃ Δ : Set S, IsClosedDisc Δ ∧ F ⊆ discBd Δ ∧ discBd Δ ⊆ F ∪ bd S ∧
      {c ∈ Γ.C | c ⊆ Δ}.ncard ≤ 1 ∧ Δ ∩ Γ.N ⊆ F)
def sk (Γ : Painting S) : SimpleGraph S where
  Adj x y := x ≠ y ∧ x ∈ Γ.N ∧ y ∈ Γ.N ∧ ∃ c ∈ Γ.C, x ∈ tilde c ∧ y ∈ tilde c
  symm := ⟨fun _ _ ⟨h, hx, hy, c, hc, hxc, hyc⟩ ↦ ⟨h.symm, hy, hx, c, hc, hyc, hxc⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
end Painting
structure IsLinearInflation {S : Type} [TopologicalSpace S] (Γ Γ' : Painting S) (ζn : S → Set S)
    (ζc : Set S → Set S) : Prop where
  cell_mem : ∀ c ∈ Γ.C, ζc c ∈ Γ'.C
  cell_size : ∀ c ∈ Γ.C, (tilde (ζc c)).ncard = (tilde c).ncard
  borders_iff : ∀ c ∈ Γ.C, ∀ Θ ∈ cuffs S, (c ∩ Θ).Nonempty ↔ (ζc c ∩ Θ).Nonempty
  cell_injOn : InjOn ζc Γ.C
  orientation : ∀ c ∈ Γ.C, ∀ Θ ∈ cuffs S, (c ∩ Θ).Nonempty → ∀ f : Circle ≃ₜ Θ,
    ∀ n n', (Γ.γ c).head? = some n → (Γ'.γ (ζc c)).head? = some n' →
      GM19.ImmediatelyPrecedes f n (c ∩ Θ) → GM19.ImmediatelyPrecedes f n' (ζc c ∩ Θ)
  node_nonempty : ∀ n ∈ Γ.N, (ζn n).Nonempty
  node_subset : ∀ n ∈ Γ.N, ζn n ⊆ Γ'.N
  node_connected : ∀ n ∈ Γ.N, (Γ'.sk.induce (ζn n)).Preconnected
  node_disjoint : ∀ n₁ ∈ Γ.N, ∀ n₂ ∈ Γ.N, n₁ ≠ n₂ → Disjoint (ζn n₁) (ζn n₂)
  nodes : ∀ n ∈ Γ.N, ∀ c ∈ Γ.C, ∀ (i : ℕ) (hi : i < (Γ.γ c).length)
    (hi' : i < (Γ'.γ (ζc c)).length), (Γ.γ c)[i] = n ↔ (Γ'.γ (ζc c))[i] ∈ ζn n
  border_cell : ∀ c' ∈ Γ'.C, Painting.IsBorder c' → c' ∉ ζc '' Γ.C → ∃ n ∈ Γ.N, tilde c' ⊆ ζn n
structure GradedSurface where
  S : Type
  [top : TopologicalSpace S]
  isSurface : IsSurface S
  connected : ConnectedSpace S
  ρ : Set S → ℕ
instance (X : GradedSurface) : TopologicalSpace X.S := X.top
structure Hull {X : GradedSurface} (Γ : Painting X.S) (G : Hypergraph α β) where
  node : X.S → α
  cell : Set X.S → β
  border : X.S → Set α
  node_injOn : InjOn node Γ.N
  node_mem : ∀ n ∈ Γ.N, node n ∈ G.vertexSet
  cell_bijOn : BijOn cell Γ.C G.edgeSet
  inc_iff : ∀ n ∈ Γ.N, ∀ c ∈ Γ.C, n ∈ tilde c ↔ G.Inc (cell c) (node n)
  border_subset : ∀ n ∈ Γ.N ∩ bd X.S, border n ⊆ G.vertexSet
  border_disjoint : ∀ n ∈ Γ.N ∩ bd X.S, Disjoint (border n) (node '' Γ.N)
  border_ncard : ∀ Θ ∈ cuffs X.S, ∀ n ∈ Γ.N ∩ Θ, (border n).ncard = X.ρ Θ
  border_cuffs : ∀ Θ₁ ∈ cuffs X.S, ∀ Θ₂ ∈ cuffs X.S, Θ₁ ≠ Θ₂ → ∀ n₁ ∈ Γ.N ∩ Θ₁, ∀ n₂ ∈ Γ.N ∩ Θ₂,
    Disjoint (border n₁) (border n₂)
  vertexSet_eq : G.vertexSet = node '' Γ.N ∪ ⋃ n ∈ Γ.N ∩ bd X.S, border n
  ends_internal : ∀ c ∈ Γ.C, ¬ Painting.IsBorder c → G.ends (cell c) = node '' tilde c
  ends_border : ∀ c ∈ Γ.C, Painting.IsBorder c →
    G.ends (cell c) = node '' tilde c ∪ ⋃ n ∈ tilde c, border n
  border_order : ∀ Θ ∈ cuffs X.S, ∀ n₁ ∈ Γ.N ∩ Θ, ∀ n₂ ∈ Γ.N ∩ Θ, ∀ n₃ ∈ Γ.N ∩ Θ, ∀ n₄ ∈ Γ.N ∩ Θ,
    GM19.InOrderOn Θ n₁ n₂ n₃ n₄ → border n₁ ∩ border n₃ ⊆ border n₂ ∪ border n₄
structure IsCellPairing {X : GradedSurface} {Γ : Painting X.S} {G : Hypergraph α β}
    (h : Hull Γ G) (n₁ n₂ : X.S) (M : (⊤ : SimpleGraph α).Subgraph) : Prop where
  isPairing : GM04.IsPairing M.verts M
  verts_eq : M.verts = h.border n₁ ∪ h.border n₂ ∪ {h.node n₁, h.node n₂}
  adj : M.Adj (h.node n₁) (h.node n₂)
  components : ∀ D, GM04.IsComponent M D →
    (D.verts ∩ (h.border n₁ ∪ {h.node n₁})).ncard = 1 ∧
      (D.verts ∩ (h.border n₂ ∪ {h.node n₂})).ncard = 1
structure IsHulledBy {X : GradedSurface} {Γ : Painting X.S} (P : UnlabeledPatchwork α β)
    (h : Hull Γ P.G.toHypergraph) : Prop where
  three_connected : Γ.IsThreeConnected
  free_internal : ∀ c ∈ Γ.C, ¬ Painting.IsBorder c → (P.Δ (h.cell c)).IsFree
  border_pairing : ∀ c ∈ Γ.C, Painting.IsBorder c → ∀ n₁ ∈ tilde c, ∀ n₂ ∈ tilde c, n₁ ≠ n₂ →
    ∃ M, IsCellPairing h n₁ n₂ M ∧ (M ∈ P.Δ (h.cell c) ∨
      (M.deleteEdges {s(h.node n₁, h.node n₂)} ∈ P.Δ (h.cell c) ∧
        ∃ c' ∈ Γ.C, ¬ Painting.IsBorder c' ∧ n₁ ∈ tilde c' ∧ n₂ ∈ tilde c'))
  roots_nil : P.G.roots = []
  dom_eq : P.dom = P.G.edgeSet
  μ_internal : ∀ c ∈ Γ.C, ¬ Painting.IsBorder c → P.μ (h.cell c) = (Γ.γ c).map h.node
def IsHulled (X : GradedSurface) (P : UnlabeledPatchwork α β) : Prop :=
  ∃ (Γ : Painting X.S) (h : Hull Γ P.G.toHypergraph), IsHulledBy P h
end GraphMinor.GM20
end
section
namespace GraphMinor.GM20
open Set Topology GraphMinor.Surface GraphMinor.GM18
universe u v w
def GM19Theorem21Statement : Prop :=
  ∀ (S : Type) [TopologicalSpace S] {Ω : Type w} [Preorder Ω], IsSurface S → ConnectedSpace S →
    WellQuasiOrderedLE Ω → ∀ (Γ : ℕ → GM19.Painting S) (φ : ℕ → Set S → Ω),
    (∀ i, (Γ i).IsInternallyThreeConnected) →
    ∃ i j, i < j ∧ ∃ (σv : S → Set S) (σe : Set S → Set S),
      GM19.IsLinearInflation (Γ i) (Γ j) σv σe ∧ ∀ e ∈ (Γ i).E, φ i e ≤ φ j (σe e)
namespace GM17
variable {α : Type u} {β : Type v}
end GM17
end GraphMinor.GM20
end
section
namespace GraphMinor.GM04
open SimpleGraph
universe u v w
variable {Ω : Type w} [Preorder Ω] {α α' α'' : Type*} {β β' β'' : Type*}
theorem marchCorresponds_unique_left {π : List α} {π' : List α'} (hπ' : π'.Nodup)
    {x₁ x₂ : α} {y : α'} (h₁ : MarchCorresponds π π' x₁ y) (h₂ : MarchCorresponds π π' x₂ y) :
    x₁ = x₂ := by
  obtain ⟨i₁, hi₁, hi₁', rfl, hy₁⟩ := h₁
  obtain ⟨i₂, hi₂, hi₂', rfl, hy₂⟩ := h₂
  have hidx : i₁ = i₂ := (hπ'.getElem_inj_iff (hi := hi₁') (hj := hi₂')).mp (hy₁.trans hy₂.symm)
  subst hidx
  rfl
theorem marchCorresponds_unique_right {π : List α} {π' : List α'} (hπ : π.Nodup)
    {x : α} {y₁ y₂ : α'} (h₁ : MarchCorresponds π π' x y₁) (h₂ : MarchCorresponds π π' x y₂) :
    y₁ = y₂ := by
  obtain ⟨i₁, hi₁, hi₁', hx₁, rfl⟩ := h₁
  obtain ⟨i₂, hi₂, hi₂', hx₂, rfl⟩ := h₂
  have hidx : i₁ = i₂ := (hπ.getElem_inj_iff (hi := hi₁) (hj := hi₂)).mp (hx₁.trans hx₂.symm)
  subst hidx
  rfl
def sameComponent (K : (⊤ : SimpleGraph α).Subgraph) (p q : α) : Prop :=
  ∃ D, IsComponent K D ∧ p ∈ D.verts ∧ q ∈ D.verts
theorem sameComponent_iff {K : (⊤ : SimpleGraph α).Subgraph} {p q : α} :
    sameComponent K p q ↔
      ∃ (hp : p ∈ K.verts) (hq : q ∈ K.verts), K.coe.Reachable ⟨p, hp⟩ ⟨q, hq⟩ := by
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, ⟨hp, hxp⟩, ⟨hq, hxq⟩⟩
    exact ⟨hp, hq, hxp.symm.trans hxq⟩
  · rintro ⟨hp, hq, hr⟩
    exact ⟨component K ⟨p, hp⟩, ⟨⟨p, hp⟩, rfl⟩,
      self_mem_componentVerts K ⟨p, hp⟩, ⟨hq, hr⟩⟩
theorem sameComponent.symm {K : (⊤ : SimpleGraph α).Subgraph} {p q : α}
    (h : sameComponent K p q) : sameComponent K q p := by
  obtain ⟨D, hD, hp, hq⟩ := h
  exact ⟨D, hD, hq, hp⟩
theorem sameComponent.trans {K : (⊤ : SimpleGraph α).Subgraph} {p q r : α}
    (hpq : sameComponent K p q) (hqr : sameComponent K q r) : sameComponent K p r := by
  obtain ⟨D₁, hD₁, hp, hq₁⟩ := hpq
  obtain ⟨D₂, hD₂, hq₂, hr⟩ := hqr
  have hEq : D₁ = D₂ := hD₁.eq_of_mem hD₂ hq₁ hq₂
  exact ⟨D₁, hD₁, hp, hEq ▸ hr⟩
theorem sameComponent_of_adj {K : (⊤ : SimpleGraph α).Subgraph} {p q : α}
    (h : K.Adj p q) : sameComponent K p q :=
  sameComponent_iff.mpr ⟨K.edge_vert h, K.edge_vert h.symm, Adj.reachable h.coe⟩
theorem exists_isComponent_verts_eq_iff {H : (⊤ : SimpleGraph α).Subgraph} {S : Set α}
    (hne : S.Nonempty) (hsub : S ⊆ H.verts) :
    (∃ D, IsComponent H D ∧ D.verts = S) ↔
      (∀ a ∈ S, ∀ b, H.Adj a b → b ∈ S) ∧
      (∀ a ∈ S, ∀ b ∈ S, sameComponent H a b) := by
  constructor
  · rintro ⟨D, hD, rfl⟩
    refine ⟨?_, fun a ha b hb ↦ ⟨D, hD, ha, hb⟩⟩
    obtain ⟨x, rfl⟩ := hD
    rintro a ⟨ha, hxa⟩ b hab
    exact ⟨H.edge_vert hab.symm, hxa.trans (Adj.reachable hab.coe)⟩
  · rintro ⟨hclosed, hconn⟩
    obtain ⟨a₀, ha₀⟩ := hne
    let x : H.verts := ⟨a₀, hsub ha₀⟩
    refine ⟨component H x, ⟨x, rfl⟩, ?_⟩
    ext b
    simp only [component_verts, mem_componentVerts_iff]
    constructor
    · rintro ⟨hbH, hxb⟩
      suffices ∀ y : H.verts, H.coe.Reachable x y → y.1 ∈ S from this ⟨b, hbH⟩ hxb
      intro y hy
      rw [reachable_iff_reflTransGen] at hy
      induction hy with
      | refl => exact ha₀
      | @tail u w _ huw ih => exact hclosed u.1 ih w.1 huw
    · intro hbS
      obtain ⟨_, hbH, hreach⟩ := sameComponent_iff.mp (hconn a₀ ha₀ b hbS)
      exact ⟨hbH, hreach⟩
end GraphMinor.GM04
end
section
namespace GraphMinor.GM04
open SimpleGraph Graph _root_.GraphMinor.Hypergraph
open Classical
universe u v u₁ u₂
variable {α : Type u} {β : Type v}
def graphPatch (U : Set α) : Patch α where
  verts := U
  groupings := {emptySubgraph U, completeSubgraph U}
  isGrouping := by
    rintro K (rfl | rfl)
    · exact emptySubgraph_isGrouping U
    · exact completeSubgraph_isGrouping U
  verts_eq := by
    rintro K (rfl | rfl) <;> rfl
@[simp]
theorem mem_graphPatch_iff {U : Set α} {K : (⊤ : SimpleGraph α).Subgraph} :
    K ∈ graphPatch U ↔ K = emptySubgraph U ∨ K = completeSubgraph U := Iff.rfl
end GraphMinor.GM04
end
section
namespace GraphMinor.GM20
open Set GraphMinor.GM18 Hypergraph GraphMinor.GM04
universe u v w
variable {α : Type u} {β : Type v} {Ω Ω' Ω₁ Ω₂ : Type*}
def Discrete (X : Type*) := X
instance {X : Type*} : Preorder (Discrete X) where
  le := Eq
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
theorem wqo_discrete (X : Type*) [Finite X] : WellQuasiOrderedLE (Discrete X) := by
  have : Finite (Discrete X) := ‹Finite X›
  exact ⟨Finite.wellQuasiOrdered _⟩
theorem exists_strictMono_of_or (p q : ℕ → Prop) (h : ∀ n, p n ∨ q n) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ((∀ n, p (g n)) ∨ ∀ n, q (g n)) := by
  by_cases hp : ∀ N, ∃ n > N, p n
  · obtain ⟨g, hg, hpg⟩ := Nat.exists_strictMono_subsequence hp
    exact ⟨g, hg, Or.inl hpg⟩
  · push Not at hp
    obtain ⟨N, hN⟩ := hp
    obtain ⟨g, hg, hqg⟩ := Nat.exists_strictMono_subsequence (P := q)
      fun M ↦ ⟨max M N + 1, by omega, (h _).resolve_left (hN _ (by omega))⟩
    exact ⟨g, hg, Or.inr hqg⟩
theorem wqo_disjointUnion {Ω₁ Ω₂ : Type*} [Preorder Ω₁] [Preorder Ω₂] (h₁ : WellQuasiOrderedLE Ω₁)
    (h₂ : WellQuasiOrderedLE Ω₂) : WellQuasiOrderedLE (DisjointUnionQuasiOrder Ω₁ Ω₂) := by
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨g, hg, hor⟩ := exists_strictMono_of_or (fun n ↦ ∃ a, f n = Sum.inl a)
    (fun n ↦ ∃ b, f n = Sum.inr b) fun n ↦ by
      have h : ∀ x : Ω₁ ⊕ Ω₂, (∃ a, x = Sum.inl a) ∨ ∃ b, x = Sum.inr b := by
        rintro (a | b)
        · exact Or.inl ⟨a, rfl⟩
        · exact Or.inr ⟨b, rfl⟩
      exact h (f n)
  rcases hor with h | h
  · choose a ha using h
    obtain ⟨i, j, hij, hle⟩ := h₁.wqo a
    exact ⟨g i, g j, hg hij, by rw [ha, ha]; exact DisjointUnionLE.inl hle⟩
  · choose a ha using h
    obtain ⟨i, j, hij, hle⟩ := h₂.wqo a
    exact ⟨g i, g j, hg hij, by rw [ha, ha]; exact DisjointUnionLE.inr hle⟩
theorem WellBehaved.union {𝓕₁ 𝓕₂ : Set (UnlabeledPatchwork α β)} (h₁ : WellBehaved 𝓕₁)
    (h₂ : WellBehaved 𝓕₂) : WellBehaved (𝓕₁ ∪ 𝓕₂) := by
  intro Ω _ hΩ Q hQ
  obtain ⟨g, hg, hor⟩ := exists_strictMono_of_or (fun n ↦ ∃ P ∈ 𝓕₁, IsCompletionOf P (Q n))
    (fun n ↦ ∃ P ∈ 𝓕₂, IsCompletionOf P (Q n)) fun n ↦ by
      obtain ⟨P, hP | hP, hc⟩ := hQ n
      · exact Or.inl ⟨P, hP, hc⟩
      · exact Or.inr ⟨P, hP, hc⟩
  rcases hor with h | h
  · obtain ⟨i, j, hij, hs⟩ := h₁ Ω hΩ (fun n ↦ Q (g n)) h
    exact ⟨g i, g j, hg hij, hs⟩
  · obtain ⟨i, j, hij, hs⟩ := h₂ Ω hΩ (fun n ↦ Q (g n)) h
    exact ⟨g i, g j, hg hij, hs⟩
theorem WellBehaved.mono {𝓕₁ 𝓕₂ : Set (UnlabeledPatchwork α β)} (h₁ : WellBehaved 𝓕₁)
    (hs : 𝓕₂ ⊆ 𝓕₁) : WellBehaved 𝓕₂ := fun Ω _ hΩ Q hQ ↦
  h₁ Ω hΩ Q fun i ↦ (hQ i).imp fun _ h ↦ ⟨hs h.1, h.2⟩
end GraphMinor.GM20
end
section
namespace GraphMinor.GM20
open Set GraphMinor.GM04
universe u
variable {α : Type u}
def indexSet (k : ℕ) (r : List α) (X : Set α) : Set (Fin k) :=
  {i | ∃ x ∈ X, r[i.1]? = some x}
def marchCode (k : ℕ) (r m : List α) : Set (Fin k × Fin k) :=
  {c | ∃ x, m[c.1.1]? = some x ∧ r[c.2.1]? = some x}
def groupingCode (k : ℕ) (r : List α) (δ : (⊤ : SimpleGraph α).Subgraph) :
    Set (Fin k) × Set (Fin k × Fin k) :=
  (indexSet k r δ.verts, {c | ∃ x y, r[c.1.1]? = some x ∧ r[c.2.1]? = some y ∧ δ.Adj x y})
def patchCode (k : ℕ) (r : List α) (Δ : Patch α) : Set (Set (Fin k) × Set (Fin k × Fin k)) :=
  groupingCode k r '' Δ.groupings
theorem exists_index {r : List α} {k : ℕ} (hk : r.length ≤ k) {x : α} (hx : x ∈ r) :
    ∃ i : Fin k, r[i.1]? = some x := by
  obtain ⟨i, hi, h⟩ := List.getElem_of_mem hx
  exact ⟨⟨i, hi.trans_le hk⟩, List.getElem?_eq_some_iff.mpr ⟨hi, h⟩⟩
theorem marchCorresponds_of_getElem? {m m' : List α} {p : ℕ} {x y : α} (h : m[p]? = some x)
    (h' : m'[p]? = some y) : MarchCorresponds m m' x y := by
  obtain ⟨h₁, h₂⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨h₁', h₂'⟩ := List.getElem?_eq_some_iff.mp h'
  exact ⟨p, h₁, h₁', h₂, h₂'⟩
theorem getElem?_of_marchCorresponds {m m' : List α} {x y : α} (h : MarchCorresponds m m' x y) :
    ∃ p : ℕ, m[p]? = some x ∧ m'[p]? = some y := by
  obtain ⟨p, h₁, h₁', h₂, h₂'⟩ := h
  exact ⟨p, List.getElem?_eq_some_iff.mpr ⟨h₁, h₂⟩, List.getElem?_eq_some_iff.mpr ⟨h₁', h₂'⟩⟩
theorem marchCode_forward {k : ℕ} {r r' m m' : List α} (hc : marchCode k r m = marchCode k r' m')
    {x : α} {i : Fin k} {p : ℕ} (hk : m.length ≤ k) (hm : m[p]? = some x)
    (hi : r[i.1]? = some x) : ∃ y, m'[p]? = some y ∧ r'[i.1]? = some y := by
  have hp : p < k := (List.getElem?_eq_some_iff.mp hm).1.trans_le hk
  have : ((⟨p, hp⟩, i) : Fin k × Fin k) ∈ marchCode k r m := ⟨x, hm, hi⟩
  rw [hc] at this
  exact this
theorem length_le_of_subset {r m : List α} (hm : m.Nodup) (h : ∀ x ∈ m, x ∈ r) :
    m.length ≤ r.length :=
  (hm.subperm h).length_le
theorem length_eq_of_code {k : ℕ} {r r' m m' : List α} (hr : r.length ≤ k) (hr' : r'.length ≤ k)
    (hm : m.Nodup) (hm' : m'.Nodup) (hs : ∀ x ∈ m, x ∈ r) (hs' : ∀ x ∈ m', x ∈ r')
    (hc : marchCode k r m = marchCode k r' m') : m.length = m'.length := by
  have key : ∀ {r r' m m' : List α}, r.length ≤ k → m.Nodup → (∀ x ∈ m, x ∈ r) →
      marchCode k r m = marchCode k r' m' → m.length ≤ m'.length := by
    intro r r' m m' hr hm hs hc
    by_contra hlt
    push Not at hlt
    have hp : m'.length < m.length := hlt
    have hx := List.getElem_mem hp
    obtain ⟨i, hi⟩ := exists_index hr (hs _ hx)
    have hle : m.length ≤ k := (length_le_of_subset hm hs).trans hr
    obtain ⟨y, hy, -⟩ := marchCode_forward hc hle (List.getElem?_eq_getElem hp) hi
    have := (List.getElem?_eq_some_iff.mp hy).1
    omega
  exact le_antisymm (key hr hm hs hc) (key hr' hm' hs' hc.symm)
theorem mapsTo_of_code {k : ℕ} {r r' m m' : List α} {Δ Δ' : Patch α} (hr : r.length ≤ k)
    (hr' : r'.length ≤ k) (hm : m.Nodup) (hm' : m'.Nodup) (hs : ∀ x ∈ m, x ∈ r)
    (hs' : ∀ x ∈ m', x ∈ r') (hV : Δ.verts = {x | x ∈ m}) (hV' : Δ'.verts = {x | x ∈ m'})
    (hc : marchCode k r m = marchCode k r' m') (hpc : patchCode k r Δ = patchCode k r' Δ') :
    MapsTo (marchMapSubgraph m m') Δ.groupings Δ'.groupings := by
  intro δ hδ
  have hmem : groupingCode k r δ ∈ patchCode k r' Δ' := hpc ▸ mem_image_of_mem _ hδ
  obtain ⟨δ', hδ', hcode⟩ := hmem
  have hle : m.length ≤ k := (length_le_of_subset hm hs).trans hr
  have hle' : m'.length ≤ k := (length_le_of_subset hm' hs').trans hr'
  have hvδ : δ.verts = {x | x ∈ m} := (Δ.verts_eq δ hδ).trans hV
  have hvδ' : δ'.verts = {x | x ∈ m'} := (Δ'.verts_eq δ' hδ').trans hV'
  have hvm : ∀ {x}, x ∈ δ.verts → x ∈ m := fun {x} hx ↦ by
    rw [hvδ] at hx
    exact hx
  have hvm' : ∀ {x}, x ∈ δ'.verts → x ∈ m' := fun {x} hx ↦ by
    rw [hvδ'] at hx
    exact hx
  have hI : indexSet k r' δ'.verts = indexSet k r δ.verts := congrArg Prod.fst hcode
  have hA : ∀ c : Fin k × Fin k, (∃ x y, r'[c.1.1]? = some x ∧ r'[c.2.1]? = some y ∧ δ'.Adj x y) ↔
      ∃ x y, r[c.1.1]? = some x ∧ r[c.2.1]? = some y ∧ δ.Adj x y := fun c ↦
    Set.ext_iff.mp (congrArg Prod.snd hcode) c
  have fwd : ∀ {x y}, x ∈ δ.verts → MarchCorresponds m m' x y →
      ∃ i : Fin k, r[i.1]? = some x ∧ r'[i.1]? = some y := by
    intro x y hx hxy
    obtain ⟨p, h₁, h₂⟩ := getElem?_of_marchCorresponds hxy
    obtain ⟨i, hi⟩ := exists_index hr (hs x (hvm hx))
    obtain ⟨y', h₃, h₄⟩ := marchCode_forward hc hle h₁ hi
    have : y' = y := by rw [h₂] at h₃; exact (Option.some.inj h₃).symm
    exact ⟨i, hi, this ▸ h₄⟩
  have bwd : ∀ {y}, y ∈ δ'.verts → ∃ x ∈ δ.verts, MarchCorresponds m m' x y ∧
      ∃ i : Fin k, r[i.1]? = some x ∧ r'[i.1]? = some y := by
    intro y hy
    obtain ⟨i, hi⟩ := exists_index hr' (hs' y (hvm' hy))
    have hmem : i ∈ indexSet k r δ.verts := hI ▸ (⟨y, hy, hi⟩ : i ∈ indexSet k r' δ'.verts)
    obtain ⟨x, hx, hxi⟩ := hmem
    have hxm : x ∈ m := hvm hx
    obtain ⟨p, hp, hpx⟩ := List.getElem_of_mem hxm
    have hpx' : m[p]? = some x := List.getElem?_eq_some_iff.mpr ⟨hp, hpx⟩
    obtain ⟨y', h₃, h₄⟩ := marchCode_forward hc hle hpx' hxi
    have : y' = y := by rw [hi] at h₄; exact (Option.some.inj h₄).symm
    exact ⟨x, hx, marchCorresponds_of_getElem? hpx' (this ▸ h₃), i, hxi, hi⟩
  suffices marchMapSubgraph m m' δ = δ' from this ▸ hδ'
  apply SimpleGraph.Subgraph.ext
  · ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨i, hi, hi'⟩ := fwd hx hxy
      have hmem : i ∈ indexSet k r' δ'.verts := hI ▸ (⟨x, hx, hi⟩ : i ∈ indexSet k r δ.verts)
      obtain ⟨y', hy', hyi⟩ := hmem
      have : y' = y := by rw [hi'] at hyi; exact (Option.some.inj hyi).symm
      exact this ▸ hy'
    · intro hy
      obtain ⟨x, hx, hxy, -⟩ := bwd hy
      exact ⟨x, hx, hxy⟩
  · funext y₁ y₂
    apply propext
    constructor
    · rintro ⟨-, x₁, x₂, h₁, h₂, hadj⟩
      obtain ⟨i₁, hi₁, hi₁'⟩ := fwd (δ.edge_vert hadj) h₁
      obtain ⟨i₂, hi₂, hi₂'⟩ := fwd (δ.edge_vert hadj.symm) h₂
      obtain ⟨u, v, hu, hv, huv⟩ := (hA (i₁, i₂)).mpr ⟨x₁, x₂, hi₁, hi₂, hadj⟩
      have e₁ : u = y₁ := by rw [hi₁'] at hu; exact (Option.some.inj hu).symm
      have e₂ : v = y₂ := by rw [hi₂'] at hv; exact (Option.some.inj hv).symm
      exact e₁ ▸ e₂ ▸ huv
    · intro hadj
      obtain ⟨x₁, -, h₁, i₁, hi₁, hi₁'⟩ := bwd (δ'.edge_vert hadj)
      obtain ⟨x₂, -, h₂, i₂, hi₂, hi₂'⟩ := bwd (δ'.edge_vert hadj.symm)
      obtain ⟨u, v, hu, hv, huv⟩ := (hA (i₁, i₂)).mp ⟨y₁, y₂, hi₁', hi₂', hadj⟩
      have e₁ : u = x₁ := by rw [hi₁] at hu; exact (Option.some.inj hu).symm
      have e₂ : v = x₂ := by rw [hi₂] at hv; exact (Option.some.inj hv).symm
      exact ⟨hadj.ne, x₁, x₂, h₁, h₂, e₁ ▸ e₂ ▸ huv⟩
end GraphMinor.GM20
end
section
namespace GraphMinor.GM20
open Set Topology GraphMinor.Surface GraphMinor.GM18 GraphMinor.Hypergraph GraphMinor.GM04
universe u v
variable {α : Type u} {β : Type v} {Ω : Type*}
section Pairing
variable {K : SimpleGraph α} {X Y : Set α} {ι : Type*} [Finite ι]
end Pairing
section Cuff
variable {S : Type} [TopologicalSpace S]
theorem node_mem_cuff (Γ : Painting S) {c : Set S} (hc : c ∈ Γ.C) {Θ : Set S} (hΘ : Θ ∈ cuffs S)
    (hcΘ : (c ∩ Θ).Nonempty) {n : S} (hn : n ∈ tilde c) : n ∈ Θ := by
  obtain ⟨x, hxc, hxΘ⟩ := hcΘ
  obtain ⟨p, hp, rfl⟩ := hΘ
  have hxbd : x ∈ bd S := connectedComponentIn_subset _ _ hxΘ
  obtain ⟨hcard, ⟨hL⟩, hends⟩ := Γ.border_cell c hc ⟨x, hxc, hxbd⟩
  have hnL : n ∈ closure c ∩ bd S := by
    rw [← hends] at hn
    obtain ⟨v, f, hf, -⟩ := hn
    exact hf ▸ (f 0).2
  have hconn : IsPreconnected (closure c ∩ bd S) := by
    have := (isPreconnected_univ (α := unitInterval)).image (fun t ↦ (hL t).1)
      (continuous_subtype_val.comp hL.continuous).continuousOn
    have himg : (fun t ↦ (hL t).1) '' univ = closure c ∩ bd S := by
      ext y
      constructor
      · rintro ⟨t, -, rfl⟩
        exact (hL t).2
      · intro hy
        exact ⟨hL.symm ⟨y, hy⟩, trivial, by simp⟩
    rwa [himg] at this
  rw [connectedComponentIn_eq hxΘ]
  exact hconn.subset_connectedComponentIn ⟨subset_closure hxc, hxbd⟩ inter_subset_right hnL
theorem exists_cuff_of_isBorder {c : Set S} (hb : Painting.IsBorder c) :
    ∃ Θ ∈ cuffs S, (c ∩ Θ).Nonempty := by
  obtain ⟨x, hxc, hx⟩ := hb
  exact ⟨_, ⟨x, hx, rfl⟩, x, hxc, mem_connectedComponentIn hx⟩
end Cuff
section Cell
variable {X : GradedSurface} {Γ : Painting X.S} {G : Hypergraph α β} (h : Hull Γ G)
end Cell
end GraphMinor.GM20
end
section
namespace GraphMinor.GM20
open Set Topology GraphMinor.Surface
theorem exists_angle_seq (s : Finset ℝ) (hs : s.Nonempty)
    (h : ∀ x ∈ s, ∀ y ∈ s, x - y < 2 * Real.pi) :
    ∃ (k : ℕ) (T : ℕ → ℝ), 0 < k ∧ StrictMono T ∧ (∀ m, T (m + k) = T m + 2 * Real.pi) ∧
      (∀ x ∈ s, ∃ m < k, T m = x) ∧ ∀ m < k, T m ∈ s := by
  set k := s.card with hk
  have hk0 : 0 < k := Finset.card_pos.mpr hs
  let L := s.orderEmbOfFin hk.symm
  let T : ℕ → ℝ := fun m ↦ L ⟨m % k, Nat.mod_lt _ hk0⟩ + (m / k : ℕ) * (2 * Real.pi)
  have hpi := Real.pi_pos
  have hmem : ∀ i, L i ∈ s := fun i ↦ Finset.orderEmbOfFin_mem _ _ _
  have hT : ∀ m (hm : m < k), T m = L ⟨m, hm⟩ := by
    intro m hm
    simp only [T, Nat.mod_eq_of_lt hm, Nat.div_eq_of_lt hm]
    simp
  refine ⟨k, T, hk0, strictMono_nat_of_lt_succ fun m ↦ ?_, fun m ↦ ?_, fun x hx ↦ ?_,
    fun m hm ↦ ?_⟩
  · by_cases hm : (m + 1) % k = 0
    · have h₁ : (m + 1) / k = m / k + 1 := by
        rw [Nat.succ_div]
        rw [if_pos ((Nat.dvd_iff_mod_eq_zero).mpr hm)]
      simp only [T, h₁]
      have h₂ := h _ (hmem ⟨m % k, Nat.mod_lt _ hk0⟩) _ (hmem ⟨(m + 1) % k, Nat.mod_lt _ hk0⟩)
      push_cast
      nlinarith
    · have hdiv : (m + 1) / k = m / k := by
        rw [Nat.succ_div, if_neg (fun h' ↦ hm (Nat.dvd_iff_mod_eq_zero.mp h'))]
        rfl
      have hk1 : 1 < k := by
        by_contra hc
        have hk2 : k = 1 := by omega
        exact hm (by rw [hk2, Nat.mod_one])
      have hmod : (m + 1) % k = m % k + 1 := by
        have h₄ := Nat.mod_lt m hk0
        have h₅ : (m + 1) % k = (m % k + 1) % k := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt hk1]
        by_cases h' : m % k + 1 = k
        · exact absurd (by rw [h₅, h', Nat.mod_self]) hm
        · rw [h₅, Nat.mod_eq_of_lt (by omega)]
      simp only [T, hdiv]
      have h₃ : L ⟨m % k, Nat.mod_lt _ hk0⟩ < L ⟨(m + 1) % k, Nat.mod_lt _ hk0⟩ :=
        L.strictMono (by simp [Fin.lt_def, hmod])
      linarith
  · simp only [T, Nat.add_mod_right, Nat.add_div_right _ hk0]
    push_cast
    ring
  · have hx' : x ∈ Set.range L := by
      rw [Finset.range_orderEmbOfFin]
      exact hx
    obtain ⟨i, rfl⟩ := hx'
    exact ⟨i.1, i.2, hT _ i.2⟩
  · rw [hT m hm]
    exact hmem _
theorem exists_exp_eq_Ico (a : ℝ) (x : Circle) :
    ∃ t ∈ Ico a (a + 2 * Real.pi), Circle.exp t = x := by
  have hpi : 0 < 2 * Real.pi := by positivity
  refine ⟨toIcoMod hpi a (Complex.arg x), toIcoMod_mem_Ico hpi a _, ?_⟩
  have h₁ : toIcoMod hpi a (Complex.arg x) =
      Complex.arg x - toIcoDiv hpi a (Complex.arg x) • (2 * Real.pi) := rfl
  have h₂ : Circle.exp (toIcoMod hpi a (Complex.arg x)) = Circle.exp (Complex.arg x) := by
    rw [h₁, zsmul_eq_mul]
    exact Circle.exp_eq_exp.2 ⟨-toIcoDiv hpi a (Complex.arg x), by push_cast; ring⟩
  exact h₂.trans (Circle.exp_arg x)
theorem eq_of_exp_eq {s t : ℝ} (h : Circle.exp s = Circle.exp t) (h₁ : s ≤ t)
    (h₂ : t < s + 2 * Real.pi) : s = t := by
  have hle : t ∈ Ico s (s + 2 * Real.pi) := ⟨h₁, h₂⟩
  exact Circle.exp_injOn_Ico (a := s) (b := s + 2 * Real.pi) (by simp)
    ⟨le_rfl, by linarith⟩ hle h
theorem not_homeomorph_circle_unitInterval (g : Circle ≃ₜ unitInterval) : False := by
  have hpi : 0 < 2 * Real.pi := by positivity
  let m : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let a : ℝ := Complex.arg (g.symm m)
  have hconn : IsPreconnected ((fun t ↦ g (Circle.exp t)) '' Ioo a (a + 2 * Real.pi)) :=
    isPreconnected_Ioo.image _ (g.continuous.comp Circle.exp.continuous).continuousOn
  have hmem : ∀ y : unitInterval, y ≠ m → y ∈ (fun t ↦ g (Circle.exp t)) '' Ioo a (a + 2 * Real.pi) := by
    intro y hy
    obtain ⟨t, ht, hte⟩ := exists_exp_eq_Ico a (g.symm y)
    have hne : t ≠ a := by
      rintro rfl
      apply hy
      have : g.symm y = g.symm m := by rw [← hte, Circle.exp_arg]
      exact g.symm.injective this
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 hne.symm, ht.2⟩, ?_⟩
    simp only [hte, Homeomorph.apply_symm_apply]
  have h0 : (0 : unitInterval) ≠ m := fun h ↦ by
    have := congrArg Subtype.val h
    norm_num [m] at this
  have h1 : (1 : unitInterval) ≠ m := fun h ↦ by
    have := congrArg Subtype.val h
    norm_num [m] at this
  obtain ⟨t, ht, hte⟩ := hconn.Icc_subset (hmem 0 h0) (hmem 1 h1)
    (show m ∈ Icc 0 1 from ⟨unitInterval.nonneg _, unitInterval.le_one _⟩)
  have h₂ : Circle.exp t = Circle.exp a := by
    rw [Circle.exp_arg]
    exact (g.symm_apply_eq.mpr hte.symm).symm
  exact absurd (eq_of_exp_eq h₂.symm ht.1.le (by linarith [ht.2])) ht.1.ne
variable {S : Type} [TopologicalSpace S]
theorem mem_arcComponentsIn_pathComponentIn {F : Set S} {x : S} (hx : x ∈ F) :
    pathComponentIn F x ∈ arcComponentsIn F :=
  ⟨⟨x, mem_pathComponentIn_self hx⟩, pathComponentIn_subset, isPathConnected_pathComponentIn hx,
    fun _ hDF hD hsub ↦ subset_antisymm
      (hD.subset_pathComponentIn (hsub (mem_pathComponentIn_self hx)) hDF) hsub⟩
theorem eq_pathComponentIn {F c : Set S} (hc : c ∈ arcComponentsIn F) {x : S} (hx : x ∈ c) :
    c = pathComponentIn F x := by
  have hsub := hc.2.2.1.subset_pathComponentIn hx hc.2.1
  exact (hc.2.2.2 _ pathComponentIn_subset (isPathConnected_pathComponentIn (hc.2.1 hx)) hsub).symm
theorem arcComponent_eq {F c c' : Set S} (hc : c ∈ arcComponentsIn F)
    (hc' : c' ∈ arcComponentsIn F) {x : S} (hx : x ∈ c) (hx' : x ∈ c') : c = c' :=
  (eq_pathComponentIn hc hx).trans (eq_pathComponentIn hc' hx').symm
structure CuffCycle (Γ : Painting S) {Θ : Set S} (f : Circle ≃ₜ Θ) where
  k : ℕ
  two_le : 2 ≤ k
  T : ℕ → ℝ
  strictMono : StrictMono T
  T_add : ∀ m, T (m + k) = T m + 2 * Real.pi
  cell : ℕ → Set S
  cell_add : ∀ m, cell (m + k) = cell m
  pos_mem : ∀ m, GM19.cuffPoint f (T m) ∈ Γ.N
  exists_pos : ∀ n ∈ Γ.N ∩ Θ, ∃ m < k, GM19.cuffPoint f (T m) = n
  cell_mem : ∀ m, cell m ∈ Γ.C
  cell_inter : ∀ m, cell m ∩ Θ = GM19.cuffPoint f '' Ioo (T m) (T (m + 1))
  tilde_eq : ∀ m, tilde (cell m) = {GM19.cuffPoint f (T m), GM19.cuffPoint f (T (m + 1))}
  cell_ne : ∀ m m', m < m' → m' < m + k → cell m ≠ cell m'
  exists_cell : ∀ c ∈ Γ.C, (c ∩ Θ).Nonempty → ∃ m < k, cell m = c
theorem cuffPoint_mem {Θ : Set S} (f : Circle ≃ₜ Θ) (t : ℝ) : GM19.cuffPoint f t ∈ Θ :=
  (f (Circle.exp t)).2
theorem continuous_cuffPoint {Θ : Set S} (f : Circle ≃ₜ Θ) :
    Continuous (GM19.cuffPoint f) :=
  continuous_subtype_val.comp (f.continuous.comp Circle.exp.continuous)
theorem cuffPoint_add {Θ : Set S} (f : Circle ≃ₜ Θ) (t : ℝ) :
    GM19.cuffPoint f (t + 2 * Real.pi) = GM19.cuffPoint f t := by
  simp only [GM19.cuffPoint, Circle.exp_add_two_pi]
theorem cuffPoint_eq_iff {Θ : Set S} (f : Circle ≃ₜ Θ) {s t : ℝ} :
    GM19.cuffPoint f s = GM19.cuffPoint f t ↔ Circle.exp s = Circle.exp t := by
  simp only [GM19.cuffPoint]
  exact ⟨fun h ↦ f.injective (Subtype.ext h), fun h ↦ by rw [h]⟩
theorem exists_cuffPoint_eq {Θ : Set S} (f : Circle ≃ₜ Θ) (a : ℝ) {x : S} (hx : x ∈ Θ) :
    ∃ t ∈ Ico a (a + 2 * Real.pi), GM19.cuffPoint f t = x := by
  obtain ⟨t, ht, hte⟩ := exists_exp_eq_Ico a (f.symm ⟨x, hx⟩)
  exact ⟨t, ht, by simp [GM19.cuffPoint, hte]⟩
theorem Painting.cuff_subset_U (Γ : Painting S) {Θ : Set S} (hΘ : Θ ∈ cuffs S) : Θ ⊆ Γ.U := by
  obtain ⟨p, hp, rfl⟩ := hΘ
  exact (connectedComponentIn_subset _ _).trans Γ.bd_subset
theorem tilde_subset_N (Γ : Painting S) {c : Set S} (hc : c ∈ Γ.C) : tilde c ⊆ Γ.N := by
  rw [← Γ.closure_inter c hc]
  exact inter_subset_right
theorem closure_inter_bd_subset (Γ : Painting S) {c : Set S} (hc : c ∈ Γ.C) {Θ : Set S}
    (hΘ : Θ ∈ cuffs S) (hcΘ : (c ∩ Θ).Nonempty) : closure c ∩ bd S ⊆ Θ := by
  obtain ⟨x, hxc, hxΘ⟩ := hcΘ
  obtain ⟨p, hp, rfl⟩ := hΘ
  have hxbd : x ∈ bd S := connectedComponentIn_subset _ _ hxΘ
  obtain ⟨hcard, ⟨hL⟩, hends⟩ := Γ.border_cell c hc ⟨x, hxc, hxbd⟩
  have hconn : IsPreconnected (closure c ∩ bd S) := by
    have := (isPreconnected_univ (α := unitInterval)).image (fun t ↦ (hL t).1)
      (continuous_subtype_val.comp hL.continuous).continuousOn
    have himg : (fun t ↦ (hL t).1) '' univ = closure c ∩ bd S := by
      ext y
      constructor
      · rintro ⟨t, -, rfl⟩
        exact (hL t).2
      · intro hy
        exact ⟨hL.symm ⟨y, hy⟩, trivial, by simp⟩
    rwa [himg] at this
  rw [connectedComponentIn_eq hxΘ]
  exact hconn.subset_connectedComponentIn ⟨subset_closure hxc, hxbd⟩ inter_subset_right
theorem not_cuff_subset_closure (Γ : Painting S) {c : Set S} (hc : c ∈ Γ.C) {Θ : Set S}
    (hΘ : Θ ∈ cuffs S) (hcΘ : (c ∩ Θ).Nonempty) (f : Circle ≃ₜ Θ) : ¬ Θ ⊆ closure c := by
  intro hsub
  have hbd : Θ ⊆ bd S := by
    obtain ⟨p, hp, rfl⟩ := hΘ
    exact connectedComponentIn_subset _ _
  have heq : closure c ∩ bd S = Θ :=
    subset_antisymm (closure_inter_bd_subset Γ hc hΘ hcΘ) (subset_inter hsub hbd)
  obtain ⟨x, hxc, hxΘ⟩ := hcΘ
  obtain ⟨-, ⟨hL⟩, -⟩ := Γ.border_cell c hc ⟨x, hxc, hbd hxΘ⟩
  rw [heq] at hL
  exact not_homeomorph_circle_unitInterval (f.trans hL.symm)
theorem exists_mem_Ioo_of_seq {T : ℕ → ℝ} (hT : StrictMono T) {a b : ℕ} (hab : a ≤ b) {t : ℝ}
    (h₁ : T a ≤ t) (h₂ : t < T b) : ∃ j, a ≤ j ∧ j < b ∧ T j ≤ t ∧ t < T (j + 1) := by
  induction b, hab using Nat.le_induction with
  | base => exact absurd h₂ (not_lt.mpr h₁)
  | succ b hab ih =>
    by_cases h : t < T b
    · obtain ⟨j, h₃, h₄, h₅, h₆⟩ := ih h
      exact ⟨j, h₃, by omega, h₅, h₆⟩
    · exact ⟨b, hab, by omega, not_lt.mp h, h₂⟩
theorem T_add_mul {k : ℕ} {T : ℕ → ℝ} (h : ∀ m, T (m + k) = T m + 2 * Real.pi) (m q : ℕ) :
    T (m + q * k) = T m + q * (2 * Real.pi) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, h, ih]
    push_cast
    ring
theorem exists_T_eq {k : ℕ} {T : ℕ → ℝ} (hk : 0 < k) (hT : StrictMono T)
    (h : ∀ m, T (m + k) = T m + 2 * Real.pi) {m : ℕ} (hm : m < k) {t : ℝ}
    (ht : Circle.exp t = Circle.exp (T m)) (h₀ : T 0 ≤ t) : ∃ j, T j = t := by
  obtain ⟨z, hz⟩ := Circle.exp_eq_exp.mp ht
  have hpi := Real.pi_pos
  have hT0 : T m < T 0 + 2 * Real.pi := by
    have := hT (show m < 0 + k by omega)
    rwa [h] at this
  have hz0 : 0 ≤ z := by
    by_contra hc
    have hle : (z : ℝ) ≤ -1 := by exact_mod_cast (by omega : z ≤ -1)
    nlinarith
  obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hz0
  refine ⟨m + q * k, ?_⟩
  rw [T_add_mul h, hz]
  simp
theorem cuffPoint_add_mul {Θ : Set S} (f : Circle ≃ₜ Θ) (t : ℝ) (q : ℕ) :
    GM19.cuffPoint f (t + q * (2 * Real.pi)) = GM19.cuffPoint f t := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [← ih, ← cuffPoint_add f (t + q * (2 * Real.pi))]
    congr 1
    push_cast
    ring
theorem exists_cuffCycle (Γ : Painting S) {Θ : Set S} (hΘ : Θ ∈ cuffs S) (f : Circle ≃ₜ Θ) :
    Nonempty (CuffCycle Γ f) := by
  classical
  have hpi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hbd : Θ ⊆ bd S := by
    obtain ⟨p, hp, rfl⟩ := hΘ
    exact connectedComponentIn_subset _ _
  have hU := Γ.cuff_subset_U hΘ
  have hfin : (Γ.N ∩ Θ).Finite := Γ.finite_N.inter_of_left _
  choose! g hg hgf using fun x (hx : x ∈ Γ.N ∩ Θ) ↦ exists_cuffPoint_eq f 0 hx.2
  have hinj : InjOn (GM19.cuffPoint f) (Ico 0 (0 + 2 * Real.pi)) := fun a ha b hb hab ↦
    Circle.exp_injOn_Ico (a := 0) (b := 0 + 2 * Real.pi) (by simp) ha hb
      ((cuffPoint_eq_iff f).mp hab)
  have hinf : (GM19.cuffPoint f '' Ico 0 (0 + 2 * Real.pi)).Infinite :=
    (Ico_infinite (by linarith)).image hinj
  obtain ⟨x, ⟨⟨t, -, rfl⟩, hxN⟩⟩ := (hinf.diff Γ.finite_N).nonempty
  have hxΘ := cuffPoint_mem f t
  set x := GM19.cuffPoint f t with hx
  have hxc₀ : pathComponentIn (Γ.U \ Γ.N) x ∈ Γ.C := mem_arcComponentsIn_pathComponentIn ⟨hU hxΘ, hxN⟩
  have hxm₀ : x ∈ pathComponentIn (Γ.U \ Γ.N) x := mem_pathComponentIn_self ⟨hU hxΘ, hxN⟩
  obtain ⟨hcard₀, -, -⟩ := Γ.border_cell _ hxc₀ ⟨x, hxm₀, hbd hxΘ⟩
  obtain ⟨a, b, hab, hti⟩ := Set.ncard_eq_two.mp hcard₀
  have hmemN : ∀ {y}, y ∈ tilde (pathComponentIn (Γ.U \ Γ.N) x) → y ∈ Γ.N ∩ Θ := fun hy ↦
    ⟨tilde_subset_N Γ hxc₀ hy, node_mem_cuff Γ hxc₀ hΘ ⟨x, hxm₀, hxΘ⟩ hy⟩
  have ha : a ∈ Γ.N ∩ Θ := hmemN (by rw [hti]; exact Or.inl rfl)
  have hb : b ∈ Γ.N ∩ Θ := hmemN (by rw [hti]; exact Or.inr rfl)
  let s : Finset ℝ := hfin.toFinset.image g
  have hmems : ∀ {y}, y ∈ Γ.N ∩ Θ → g y ∈ s := fun hy ↦
    Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hy)
  have hdiff : ∀ y ∈ s, ∀ z ∈ s, y - z < 2 * Real.pi := by
    intro y hy z hz
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hz
    have h₁ := (hg _ (hfin.mem_toFinset.mp hy')).2
    have h₂ := (hg _ (hfin.mem_toFinset.mp hz')).1
    linarith
  obtain ⟨k, T, hk, hT, hadd, hsurj, hins⟩ := exists_angle_seq s ⟨_, hmems ha⟩ hdiff
  have htwo : 2 ≤ k := by
    by_contra hc
    have hk1 : k = 1 := by omega
    subst hk1
    obtain ⟨m, hm, hTm⟩ := hsurj _ (hmems ha)
    obtain ⟨m', hm', hTm'⟩ := hsurj _ (hmems hb)
    have : m = m' := by omega
    subst this
    apply hab
    rw [← hgf a ha, ← hgf b hb, ← hTm, ← hTm']
  let P := GM19.cuffPoint f
  have hposN : ∀ m, P (T m) ∈ Γ.N ∩ Θ := by
    intro m
    have hm : m = m % k + (m / k) * k := by
      rw [Nat.mul_comm]
      exact (Nat.mod_add_div m k).symm
    have h₁ : P (T m) = P (T (m % k)) := by
      rw [hm, T_add_mul hadd, Nat.add_mul_mod_self_right, Nat.mod_mod]
      exact cuffPoint_add_mul f _ _
    obtain ⟨n, hn, hne⟩ := Finset.mem_image.mp (hins _ (Nat.mod_lt m hk))
    have hn' := hfin.mem_toFinset.mp hn
    rw [h₁, ← hne, show P (g n) = n from hgf n hn']
    exact hn'
  have hnone : ∀ m t, T m < t → t < T (m + 1) → P t ∉ Γ.N := by
    intro m t h₁ h₂ hN
    have hn : P t ∈ Γ.N ∩ Θ := ⟨hN, cuffPoint_mem f t⟩
    obtain ⟨j, hj, hTj⟩ := hsurj _ (hmems hn)
    have hexp : Circle.exp t = Circle.exp (T j) := by
      refine (cuffPoint_eq_iff f).mp ?_
      rw [hTj]
      exact (hgf _ hn).symm
    obtain ⟨j', hj'⟩ := exists_T_eq hk hT hadd hj hexp
      ((hT.monotone (Nat.zero_le m)).trans h₁.le)
    rw [← hj'] at h₁ h₂
    have h₃ := hT.lt_iff_lt.mp h₁
    have h₄ := hT.lt_iff_lt.mp h₂
    omega
  have hpos_ne : ∀ m m', m < m' → m' < m + k → P (T m) ≠ P (T m') := by
    intro m m' h₁ h₂ heq
    have h₃ : T m' < T m + 2 * Real.pi := by
      rw [← hadd]
      exact hT h₂
    exact (hT h₁).ne (eq_of_exp_eq ((cuffPoint_eq_iff f).mp heq) (hT h₁).le h₃)
  let mid : ℕ → ℝ := fun m ↦ (T m + T (m + 1)) / 2
  have hmid : ∀ m, mid m ∈ Ioo (T m) (T (m + 1)) := fun m ↦ by
    have := hT (Nat.lt_succ_self m)
    exact ⟨by simp only [mid]; linarith, by simp only [mid]; linarith⟩
  let cell : ℕ → Set S := fun m ↦ pathComponentIn (Γ.U \ Γ.N) (P (mid m))
  have hAU : ∀ m, P '' Ioo (T m) (T (m + 1)) ⊆ Γ.U \ Γ.N := by
    rintro m _ ⟨t, ht, rfl⟩
    exact ⟨hU (cuffPoint_mem f t), hnone m t ht.1 ht.2⟩
  have hmidU : ∀ m, P (mid m) ∈ Γ.U \ Γ.N := fun m ↦ hAU m ⟨_, hmid m, rfl⟩
  have hAconn : ∀ m, IsPathConnected (P '' Ioo (T m) (T (m + 1))) := fun m ↦
    ((convex_Ioo _ _).isPathConnected ⟨_, hmid m⟩).image (continuous_cuffPoint f)
  have hAsub : ∀ m, P '' Ioo (T m) (T (m + 1)) ⊆ cell m := fun m ↦
    (hAconn m).subset_pathComponentIn ⟨_, hmid m, rfl⟩ (hAU m)
  have hcell : ∀ m, cell m ∈ Γ.C := fun m ↦ mem_arcComponentsIn_pathComponentIn (hmidU m)
  have hmeet : ∀ m, (cell m ∩ Θ).Nonempty := fun m ↦
    ⟨_, hAsub m ⟨_, hmid m, rfl⟩, cuffPoint_mem f _⟩
  have hcl : ∀ m, P (T m) ∈ closure (cell m) ∧ P (T (m + 1)) ∈ closure (cell m) := by
    intro m
    have hlt := hT (Nat.lt_succ_self m)
    have hcont := continuous_cuffPoint f
    have hmaps : MapsTo P (Ioo (T m) (T (m + 1))) (cell m) := fun t ht ↦ hAsub m ⟨t, ht, rfl⟩
    refine ⟨map_mem_closure hcont ?_ hmaps, map_mem_closure hcont ?_ hmaps⟩
    · rw [closure_Ioo hlt.ne]
      exact ⟨le_rfl, hlt.le⟩
    · rw [closure_Ioo hlt.ne]
      exact ⟨hlt.le, le_rfl⟩
  have htilde : ∀ m, tilde (cell m) = {P (T m), P (T (m + 1))} := by
    intro m
    obtain ⟨y, hy, hyΘ⟩ := hmeet m
    obtain ⟨hcard, -, -⟩ := Γ.border_cell _ (hcell m) ⟨y, hy, hbd hyΘ⟩
    have hsub : ({P (T m), P (T (m + 1))} : Set S) ⊆ tilde (cell m) := by
      rw [← Γ.closure_inter _ (hcell m)]
      rintro z (rfl | rfl)
      · exact ⟨(hcl m).1, (hposN m).1⟩
      · exact ⟨(hcl m).2, (hposN _).1⟩
    refine (Set.eq_of_subset_of_ncard_le hsub ?_ (Γ.cell_size _ (hcell m)).1).symm
    rw [Set.ncard_pair (hpos_ne m (m + 1) (by omega) (by omega)), hcard]
  have hcell_ne : ∀ m m', m < m' → m' < m + k → cell m ≠ cell m' := by
    intro m m' h₁ h₂ heq
    have ht : ({P (T m), P (T (m + 1))} : Set S) = {P (T m'), P (T (m' + 1))} := by
      rw [← htilde, ← htilde, heq]
    have h₃ : P (T m) ∈ ({P (T m'), P (T (m' + 1))} : Set S) := ht ▸ Or.inl rfl
    have h₄ : P (T (m + 1)) ∈ ({P (T m'), P (T (m' + 1))} : Set S) := ht ▸ Or.inr rfl
    have h₅ : m' + 1 = m + k := by
      rcases h₃ with h₃ | h₃
      · exact absurd h₃ (hpos_ne _ _ h₁ h₂)
      · by_contra hc
        exact hpos_ne _ _ (by omega) (by omega) h₃
    have h₆ : m' = m + 1 := by
      rcases h₄ with h₄ | h₄
      · by_contra hc
        exact hpos_ne _ _ (by omega) (by omega) h₄
      · have h₇ : P (T (m + 1)) = P (T m) := by
          have h₈ : P (T (m' + 1)) = P (T m) := by
            rw [h₅, hadd]
            exact cuffPoint_add f _
          exact (show P (T (m + 1)) = P (T (m' + 1)) from h₄).trans h₈
        exact absurd h₇.symm (hpos_ne _ _ (by omega) (by omega))
    subst h₆
    have hk2 : k = 2 := by omega
    subst hk2
    refine not_cuff_subset_closure Γ (hcell m) hΘ (hmeet m) f fun y hy ↦ ?_
    obtain ⟨t, ht₀, rfl⟩ := exists_cuffPoint_eq f (T m) hy
    have ht₁ : t < T (m + 2) := by
      rw [hadd]
      exact ht₀.2
    obtain ⟨j, h₇, h₈, h₉, h₁₀⟩ := exists_mem_Ioo_of_seq hT (by omega) ht₀.1 ht₁
    have hj : j = m ∨ j = m + 1 := by omega
    have hcj : cell j = cell m := by
      rcases hj with rfl | rfl
      · rfl
      · exact heq.symm
    rcases h₉.eq_or_lt with h₁₁ | h₁₁
    · rw [← h₁₁]
      rcases hj with rfl | rfl
      · exact (hcl _).1
      · exact (hcl _).2
    · exact subset_closure (hcj ▸ hAsub j ⟨t, ⟨h₁₁, h₁₀⟩, rfl⟩)
  have hfind : ∀ a b, a < b → ∀ t, T a ≤ t → t < T b → P t ∉ Γ.N →
      ∃ j, a ≤ j ∧ j < b ∧ P t ∈ cell j ∧ t ∈ Ioo (T j) (T (j + 1)) := by
    intro a b hab t h₁ h₂ hN
    obtain ⟨j, h₃, h₄, h₅, h₆⟩ := exists_mem_Ioo_of_seq hT hab.le h₁ h₂
    have h₇ : T j < t := by
      refine lt_of_le_of_ne h₅ fun heq ↦ hN ?_
      rw [← heq]
      exact (hposN j).1
    exact ⟨j, h₃, h₄, hAsub j ⟨t, ⟨h₇, h₆⟩, rfl⟩, h₇, h₆⟩
  refine ⟨⟨k, htwo, T, hT, hadd, cell, fun m ↦ ?_, fun m ↦ (hposN m).1, fun n hn ↦ ?_, hcell,
    fun m ↦ ?_, htilde, hcell_ne, fun c hc hcΘ ↦ ?_⟩⟩
  · have h₁ : T (m + k + 1) = T (m + 1) + 2 * Real.pi := by
      rw [show m + k + 1 = m + 1 + k by omega, hadd]
    have h₂ : mid (m + k) = mid m + 2 * Real.pi := by
      simp only [mid]
      rw [h₁, hadd]
      ring
    change pathComponentIn _ (P (mid (m + k))) = pathComponentIn _ (P (mid m))
    rw [h₂]
    exact congrArg _ (cuffPoint_add f _)
  · obtain ⟨m, hm, hTm⟩ := hsurj _ (hmems hn)
    exact ⟨m, hm, by rw [hTm]; exact hgf n hn⟩
  · refine subset_antisymm ?_ fun y hy ↦ ?_
    · rintro y ⟨hy, hyΘ⟩
      have hyN : y ∉ Γ.N := (pathComponentIn_subset hy).2
      obtain ⟨t, ht, rfl⟩ := exists_cuffPoint_eq f (T m) hyΘ
      have ht₂ : t < T (m + k) := by
        rw [hadd]
        exact ht.2
      obtain ⟨j, h₁, h₂, h₃, h₄⟩ := hfind m (m + k) (by omega) t ht.1 ht₂ hyN
      have heq : cell m = cell j := arcComponent_eq (hcell m) (hcell j) hy h₃
      have hjm : j = m := by
        by_contra hc
        exact hcell_ne m j (by omega) h₂ heq
      subst hjm
      exact ⟨t, h₄, rfl⟩
    · exact ⟨hAsub m hy, by obtain ⟨t, -, rfl⟩ := hy; exact cuffPoint_mem f t⟩
  · obtain ⟨y, hy, hyΘ⟩ := hcΘ
    have hyN : y ∉ Γ.N := (pathComponentIn_subset (eq_pathComponentIn hc hy ▸ hy)).2
    obtain ⟨t, ht, rfl⟩ := exists_cuffPoint_eq f (T 0) hyΘ
    have ht₂ : t < T (0 + k) := by
      rw [hadd]
      exact ht.2
    obtain ⟨j, h₁, h₂, h₃, h₄⟩ := hfind 0 (0 + k) (by omega) t ht.1 ht₂ hyN
    exact ⟨j, by omega, arcComponent_eq (hcell j) hc h₃ hy⟩
end GraphMinor.GM20
end
section
namespace GraphMinor.GM20
open Set Topology GraphMinor.Surface
variable {S : Type} [TopologicalSpace S]
noncomputable def CuffCycle.pos {Γ : Painting S} {Θ : Set S} {f : Circle ≃ₜ Θ} (C : CuffCycle Γ f)
    (m : ℕ) : S :=
  GM19.cuffPoint f (C.T m)
theorem eq_of_immediatelyPrecedes {Θ : Set S} {f : Circle ≃ₜ Θ} {n : S} {a b : ℝ} (hab : a < b)
    (hb : b ≤ a + 2 * Real.pi) (h : GM19.ImmediatelyPrecedes f n (GM19.cuffPoint f '' Ioo a b)) :
    n = GM19.cuffPoint f a := by
  obtain ⟨t₀, t₁, h₀, h₁, rfl, hA⟩ := h
  by_contra hne
  have hpi := Real.pi_pos
  obtain ⟨r, hr, hre⟩ := exists_cuffPoint_eq f t₀ (cuffPoint_mem f a)
  have hnot : GM19.cuffPoint f a ∉ GM19.cuffPoint f '' Ioo a b := by
    rintro ⟨t, ht, hte⟩
    have := eq_of_exp_eq ((cuffPoint_eq_iff f).mp hte.symm) ht.1.le (by linarith [ht.2])
    exact absurd this ht.1.ne
  have hrt : t₁ ≤ r := by
    by_contra hc
    have hr₀ : t₀ < r := lt_of_le_of_ne hr.1 fun heq ↦ hne (by rw [heq, hre])
    exact hnot (hA ▸ ⟨r, ⟨hr₀, not_le.mp hc⟩, hre⟩)
  obtain ⟨ε, hε₀, hε₁, hε₂⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < b - a ∧ ε < t₀ + 2 * Real.pi - r :=
    ⟨min (b - a) (t₀ + 2 * Real.pi - r) / 2, by
      have h₃ : 0 < b - a := by linarith
      have h₄ : 0 < t₀ + 2 * Real.pi - r := by linarith [hr.2]
      constructor
      · positivity
      · constructor
        · have := min_le_left (b - a) (t₀ + 2 * Real.pi - r)
          have : 0 < min (b - a) (t₀ + 2 * Real.pi - r) := lt_min h₃ h₄
          linarith
        · have := min_le_right (b - a) (t₀ + 2 * Real.pi - r)
          have : 0 < min (b - a) (t₀ + 2 * Real.pi - r) := lt_min h₃ h₄
          linarith⟩
  have hmem : GM19.cuffPoint f (a + ε) ∈ GM19.cuffPoint f '' Ioo t₀ t₁ :=
    hA ▸ ⟨a + ε, ⟨by linarith, by linarith⟩, rfl⟩
  obtain ⟨u, hu, hue⟩ := hmem
  have hexp : Circle.exp (a + ε) = Circle.exp (r + ε) := by
    rw [Circle.exp_add, Circle.exp_add, (cuffPoint_eq_iff f).mp hre]
  have hu' : Circle.exp u = Circle.exp (r + ε) := ((cuffPoint_eq_iff f).mp hue).trans hexp
  have huIco : u ∈ Ico t₀ (t₀ + 2 * Real.pi) := ⟨hu.1.le, by linarith [hu.2]⟩
  have hrIco : r + ε ∈ Ico t₀ (t₀ + 2 * Real.pi) := ⟨by linarith [hr.1], by linarith⟩
  have heq : u = r + ε := Circle.exp_injOn_Ico (a := t₀) (b := t₀ + 2 * Real.pi) (by simp)
    huIco hrIco hu'
  linarith [hu.2]
noncomputable def revParam {Θ : Set S} (f : Circle ≃ₜ Θ) : Circle ≃ₜ Θ :=
  (Homeomorph.inv Circle).trans f
theorem cuffPoint_revParam {Θ : Set S} (f : Circle ≃ₜ Θ) (t : ℝ) :
    GM19.cuffPoint (revParam f) t = GM19.cuffPoint f (-t) := by
  simp [GM19.cuffPoint, revParam, Circle.exp_neg]
theorem image_revParam {Θ : Set S} (f : Circle ≃ₜ Θ) (a b : ℝ) :
    GM19.cuffPoint (revParam f) '' Ioo (-b) (-a) = GM19.cuffPoint f '' Ioo a b := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, (cuffPoint_revParam f t).symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by
      rw [cuffPoint_revParam, neg_neg]⟩
section Cycle
variable {Γ : Painting S} {Θ : Set S} {f : Circle ≃ₜ Θ} (C : CuffCycle Γ f)
namespace CuffCycle
theorem pos_add (m : ℕ) : C.pos (m + C.k) = C.pos m := by
  simp only [pos, C.T_add]
  exact cuffPoint_add f _
theorem pos_mod (m : ℕ) : C.pos (m % C.k) = C.pos m := by
  have hm : m = m % C.k + (m / C.k) * C.k := by
    rw [Nat.mul_comm]
    exact (Nat.mod_add_div m C.k).symm
  conv_rhs => rw [hm]
  simp only [pos, T_add_mul C.T_add]
  exact (cuffPoint_add_mul f _ _).symm
theorem cell_mod (m : ℕ) : C.cell (m % C.k) = C.cell m := by
  have key : ∀ a q, C.cell (a + q * C.k) = C.cell a := by
    intro a q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, ← Nat.add_assoc, C.cell_add, ih]
  have hm : m = m % C.k + (m / C.k) * C.k := by
    rw [Nat.mul_comm]
    exact (Nat.mod_add_div m C.k).symm
  conv_rhs => rw [hm]
  exact (key _ _).symm
theorem k_pos : 0 < C.k := by
  have := C.two_le
  omega
theorem pos_ne {m m' : ℕ} (h₁ : m < m') (h₂ : m' < m + C.k) : C.pos m ≠ C.pos m' := by
  intro heq
  have h₃ : C.T m' < C.T m + 2 * Real.pi := by
    rw [← C.T_add]
    exact C.strictMono h₂
  exact (C.strictMono h₁).ne (eq_of_exp_eq ((cuffPoint_eq_iff f).mp heq) (C.strictMono h₁).le h₃)
theorem mod_eq_of_pos_eq {a b : ℕ} (h : C.pos a = C.pos b) : a % C.k = b % C.k := by
  have hk := C.k_pos
  have h₁ : C.pos (a % C.k) = C.pos (b % C.k) := by rw [pos_mod, pos_mod, h]
  have ha := Nat.mod_lt a hk
  have hb := Nat.mod_lt b hk
  rcases lt_trichotomy (a % C.k) (b % C.k) with h₂ | h₂ | h₂
  · exact absurd h₁ (C.pos_ne h₂ (by omega))
  · exact h₂
  · exact absurd h₁.symm (C.pos_ne h₂ (by omega))
theorem cell_eq_of_pos_eq {a b : ℕ} (h : C.pos a = C.pos b) : C.cell a = C.cell b := by
  rw [← C.cell_mod a, ← C.cell_mod b, C.mod_eq_of_pos_eq h]
theorem mem_N (m : ℕ) : C.pos m ∈ Γ.N := C.pos_mem m
theorem mem_cuff (m : ℕ) : C.pos m ∈ Θ := cuffPoint_mem f _
theorem pos_ne_succ (m : ℕ) : C.pos m ≠ C.pos (m + 1) :=
  C.pos_ne (Nat.lt_succ_self m) (by have := C.two_le; omega)
theorem meets (m : ℕ) : (C.cell m ∩ Θ).Nonempty := by
  have hlt := C.strictMono (Nat.lt_succ_self m)
  rw [C.cell_inter]
  obtain ⟨t, ht⟩ := nonempty_Ioo.mpr hlt
  exact ⟨_, t, ht, rfl⟩
theorem T_succ_le (m : ℕ) : C.T (m + 1) ≤ C.T m + 2 * Real.pi := by
  rw [← C.T_add]
  exact C.strictMono.monotone (by have := C.two_le; omega)
theorem inOrder {m₁ m₂ m₃ m₄ : ℕ} (h₁ : m₁ ≤ m₂) (h₂ : m₂ ≤ m₃) (h₃ : m₃ ≤ m₄) (h₄ : m₄ ≤ m₁ + C.k) :
    GM19.InOrderOn Θ (C.pos m₁) (C.pos m₂) (C.pos m₃) (C.pos m₄) :=
  ⟨f, C.T m₁, C.T m₂, C.T m₃, C.T m₄, C.strictMono.monotone h₁, C.strictMono.monotone h₂,
    C.strictMono.monotone h₃, by rw [← C.T_add]; exact C.strictMono.monotone h₄, rfl, rfl, rfl, rfl⟩
theorem precedes (m : ℕ) : GM19.ImmediatelyPrecedes f (C.pos m) (C.cell m ∩ Θ) :=
  ⟨C.T m, C.T (m + 1), C.strictMono (Nat.lt_succ_self m), C.T_succ_le m, rfl, C.cell_inter m⟩
theorem precedes_rev (m : ℕ) :
    GM19.ImmediatelyPrecedes (revParam f) (C.pos (m + 1)) (C.cell m ∩ Θ) := by
  refine ⟨-C.T (m + 1), -C.T m, ?_, ?_, ?_, ?_⟩
  · linarith [C.strictMono (Nat.lt_succ_self m)]
  · linarith [C.T_succ_le m]
  · rw [cuffPoint_revParam, neg_neg]
    rfl
  · rw [image_revParam]
    exact C.cell_inter m
theorem γ_eq (m : ℕ) : Γ.γ (C.cell m) = [C.pos m, C.pos (m + 1)] ∨
    Γ.γ (C.cell m) = [C.pos (m + 1), C.pos m] := by
  have hset := Γ.γ_set _ (C.cell_mem m)
  have hnd := Γ.γ_nodup _ (C.cell_mem m)
  have hne := C.pos_ne_succ m
  have ht : {n | n ∈ Γ.γ (C.cell m)} = {C.pos m, C.pos (m + 1)} := hset.trans (C.tilde_eq m)
  have h₁ : C.pos m ∈ Γ.γ (C.cell m) := by
    have : C.pos m ∈ {n | n ∈ Γ.γ (C.cell m)} := ht ▸ Or.inl rfl
    exact this
  have h₂ : C.pos (m + 1) ∈ Γ.γ (C.cell m) := by
    have : C.pos (m + 1) ∈ {n | n ∈ Γ.γ (C.cell m)} := ht ▸ Or.inr rfl
    exact this
  have hsub : ∀ n ∈ Γ.γ (C.cell m), n = C.pos m ∨ n = C.pos (m + 1) := fun n hn ↦ by
    have : n ∈ {n | n ∈ Γ.γ (C.cell m)} := hn
    rw [ht] at this
    exact this
  generalize Γ.γ (C.cell m) = l at *
  match l, hnd, h₁, h₂, hsub with
  | [], _, h₁, _, _ => simp at h₁
  | [x], _, h₁, h₂, _ =>
    simp only [List.mem_singleton] at h₁ h₂
    exact absurd (h₁.trans h₂.symm) hne
  | [x, y], hnd, h₁, h₂, _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact absurd (h₁.trans h₂.symm) hne
    · exact Or.inl (by rw [h₁, h₂])
    · exact Or.inr (by rw [h₁, h₂])
    · exact absurd (h₁.trans h₂.symm) hne
  | x :: y :: z :: l, hnd, _, _, hsub =>
    exfalso
    have hxy := (List.nodup_cons.mp hnd).1
    have hyz := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
    simp only [List.mem_cons, not_or] at hxy hyz
    have hx := hsub x (by simp)
    have hy := hsub y (by simp)
    have hz := hsub z (by simp)
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;>
      first
      | exact hxy.1 (hx.trans hy.symm)
      | exact hxy.2.1 (hx.trans hz.symm)
      | exact hyz.1 (hy.trans hz.symm)
end CuffCycle
end Cycle
section Inflation
variable {Γ Γ' : Painting S} {ζn : S → Set S} {ζc : Set S → Set S} {Θ : Set S} {f : Circle ≃ₜ Θ}
  (hζ : IsLinearInflation Γ Γ' ζn ζc) (hΘ : Θ ∈ cuffs S) (C : CuffCycle Γ f) (C' : CuffCycle Γ' f)
include hζ hΘ in
theorem image_cell {m m' : ℕ} (h : ζc (C.cell m) = C'.cell m') :
    C'.pos m' ∈ ζn (C.pos m) ∧ C'.pos (m' + 1) ∈ ζn (C.pos (m + 1)) := by
  have hc := C.cell_mem m
  have hne := C.pos_ne_succ m
  have hne' := C'.pos_ne_succ m'
  have hstart : ∀ {g : Circle ≃ₜ Θ} {n n' : S}, (Γ.γ (C.cell m)).head? = some n →
      (Γ'.γ (C'.cell m')).head? = some n' → GM19.ImmediatelyPrecedes g n (C.cell m ∩ Θ) →
      GM19.ImmediatelyPrecedes g n' (C'.cell m' ∩ Θ) := by
    intro g n n' h₁ h₂ h₃
    have := hζ.orientation _ hc Θ hΘ (C.meets m) g n n' h₁ (h ▸ h₂) h₃
    rwa [h] at this
  have hnodes : ∀ (a b a' b' : S), Γ.γ (C.cell m) = [a, b] → Γ'.γ (C'.cell m') = [a', b'] →
      a ∈ Γ.N → b ∈ Γ.N → a' ∈ ζn a ∧ b' ∈ ζn b := by
    intro a b a' b' h₁ h₂ ha hb
    have h₃ := hζ.nodes a ha _ hc 0 (by rw [h₁]; simp) (by rw [h, h₂]; simp)
    have h₄ := hζ.nodes b hb _ hc 1 (by rw [h₁]; simp) (by rw [h, h₂]; simp)
    simp only [h, h₁, h₂] at h₃ h₄
    exact ⟨h₃.mp (by simp), h₄.mp (by simp)⟩
  have hN := C.mem_N m
  have hN' := C.mem_N (m + 1)
  rcases C.γ_eq m with h₁ | h₁
  · rcases C'.γ_eq m' with h₂ | h₂
    · exact hnodes _ _ _ _ h₁ h₂ hN hN'
    · have h₃ := hstart (n := C.pos m) (n' := C'.pos (m' + 1)) (g := f) (by rw [h₁]; rfl)
        (by rw [h₂]; rfl) (C.precedes m)
      rw [C'.cell_inter] at h₃
      exact absurd (eq_of_immediatelyPrecedes (C'.strictMono (Nat.lt_succ_self m'))
        (C'.T_succ_le m') h₃).symm hne'
  · have hlt := C'.strictMono (Nat.lt_succ_self m')
    have hrev : C'.cell m' ∩ Θ =
        GM19.cuffPoint (revParam f) '' Ioo (-C'.T (m' + 1)) (-C'.T m') := by
      rw [image_revParam]
      exact C'.cell_inter m'
    rcases C'.γ_eq m' with h₂ | h₂
    · have h₃ := hstart (n := C.pos (m + 1)) (n' := C'.pos m') (g := revParam f)
        (by rw [h₁]; rfl) (by rw [h₂]; rfl) (C.precedes_rev m)
      rw [hrev] at h₃
      have h₄ := eq_of_immediatelyPrecedes (by linarith) (by linarith [C'.T_succ_le m']) h₃
      rw [cuffPoint_revParam, neg_neg] at h₄
      exact absurd h₄ hne'
    · obtain ⟨h₃, h₄⟩ := hnodes _ _ _ _ h₁ h₂ hN' hN
      exact ⟨h₄, h₃⟩
open Classical in
noncomputable def liftIdx (Γ : Painting S) (ζc : Set S → Set S) (C' : CuffCycle Γ' f) : ℕ → ℕ
  | 0 => 0
  | m + 1 => if C'.cell m ∈ ζc '' Γ.C then liftIdx Γ ζc C' m + 1 else liftIdx Γ ζc C' m
include hζ in
theorem pos_eq_of_mem {m₁ m₂ : ℕ} {n' : S} (h₁ : n' ∈ ζn (C.pos m₁)) (h₂ : n' ∈ ζn (C.pos m₂)) :
    C.pos m₁ = C.pos m₂ := by
  by_contra hne
  exact Set.disjoint_left.mp (hζ.node_disjoint _ (C.mem_N m₁) _ (C.mem_N m₂) hne) h₁ h₂
theorem CuffCycle.pos_succ_eq_of_pos_eq {Γ : Painting S} {f : Circle ≃ₜ Θ} (C : CuffCycle Γ f)
    {a b : ℕ} (h : C.pos a = C.pos b) : C.pos (a + 1) = C.pos (b + 1) := by
  have h₁ := C.mod_eq_of_pos_eq h
  rw [← C.pos_mod (a + 1), ← C.pos_mod (b + 1), Nat.add_mod, h₁, ← Nat.add_mod]
include hΘ in
theorem cuff_subset_bd : Θ ⊆ bd S := by
  obtain ⟨p, hp, rfl⟩ := hΘ
  exact connectedComponentIn_subset _ _
include hζ hΘ in
theorem exists_cell_of_image {m' : ℕ} (h : C'.cell m' ∈ ζc '' Γ.C) :
    ∃ l < C.k, ζc (C.cell l) = C'.cell m' := by
  obtain ⟨c, hc, hcz⟩ := h
  obtain ⟨l, hl, rfl⟩ := C.exists_cell c hc
    ((hζ.borders_iff c hc Θ hΘ).mpr (by rw [hcz]; exact C'.meets m'))
  exact ⟨l, hl, hcz⟩
include hζ hΘ in
theorem exists_lift (hcut : ζc (C.cell (C.k - 1)) = C'.cell (C'.k - 1)) :
    ∃ L : ℕ → ℕ, L 0 = 0 ∧ Monotone L ∧ (∀ m', C'.pos m' ∈ ζn (C.pos (L m'))) ∧
      (∀ m', (L (m' + 1) = L m' ∧ C'.cell m' ∉ ζc '' Γ.C) ∨
        (L (m' + 1) = L m' + 1 ∧ ζc (C.cell (L m')) = C'.cell m')) ∧
      (∀ m' < C'.k, L m' < C.k) ∧ (∀ l < C.k, ∃ m' < C'.k, L m' = l) := by
  classical
  have hk := C.two_le
  have hk' := C'.two_le
  let L := liftIdx Γ ζc C'
  have hsucc : ∀ m, L (m + 1) = if C'.cell m ∈ ζc '' Γ.C then L m + 1 else L m := fun _ ↦ rfl
  have hbase : C'.pos 0 ∈ ζn (C.pos 0) := by
    have h₁ := (image_cell hζ hΘ C C' hcut).2
    rw [show C'.k - 1 + 1 = 0 + C'.k by omega, show C.k - 1 + 1 = 0 + C.k by omega, C'.pos_add,
      C.pos_add] at h₁
    exact h₁
  have hstep : ∀ m', C'.pos m' ∈ ζn (C.pos (L m')) → C'.cell m' ∈ ζc '' Γ.C →
      ζc (C.cell (L m')) = C'.cell m' ∧ C'.pos (m' + 1) ∈ ζn (C.pos (L m' + 1)) := by
    intro m' h₁ h₂
    obtain ⟨l, -, hl⟩ := exists_cell_of_image hζ hΘ C C' h₂
    obtain ⟨h₃, h₄⟩ := image_cell hζ hΘ C C' hl
    have heq := pos_eq_of_mem hζ C h₃ h₁
    exact ⟨by rw [← hl, C.cell_eq_of_pos_eq heq], C.pos_succ_eq_of_pos_eq heq ▸ h₄⟩
  have hpos : ∀ m', C'.pos m' ∈ ζn (C.pos (L m')) := by
    intro m'
    induction m' with
    | zero => exact hbase
    | succ m' ih =>
      rw [hsucc]
      split_ifs with himg
      · exact (hstep m' ih himg).2
      · obtain ⟨y, hy, hyΘ⟩ := C'.meets m'
        obtain ⟨n, hn, hsub⟩ := hζ.border_cell _ (C'.cell_mem m') ⟨y, hy, cuff_subset_bd hΘ hyΘ⟩ himg
        have h₁ : C'.pos m' ∈ tilde (C'.cell m') := by
          rw [C'.tilde_eq]
          exact Or.inl rfl
        have h₂ : C'.pos (m' + 1) ∈ tilde (C'.cell m') := by
          rw [C'.tilde_eq]
          exact Or.inr rfl
        have heq : n = C.pos (L m') := by
          by_contra hne
          exact Set.disjoint_left.mp (hζ.node_disjoint _ hn _ (C.mem_N _) hne) (hsub h₁) ih
        exact heq ▸ hsub h₂
  have hmono : Monotone L := monotone_nat_of_le_succ fun m ↦ by
    rw [hsucc]
    split_ifs <;> omega
  have hcard : ∀ n, L n = ((Finset.range n).filter fun m ↦ C'.cell m ∈ ζc '' Γ.C).card := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hsucc, Finset.range_add_one, Finset.filter_insert]
      split_ifs with himg
      · rw [Finset.card_insert_of_notMem (by simp), ih]
      · exact ih
  have hle : L C'.k ≤ C.k := by
    rw [hcard]
    refine (Finset.card_le_card_of_injOn (fun m ↦ L m % C.k) (fun m _ ↦ ?_) ?_).trans_eq
      (Finset.card_range C.k)
    · exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ C.k_pos))
    · intro a ha b hb hab
      obtain ⟨ha₁, ha₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
      obtain ⟨hb₁, hb₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
      have ha₃ := Finset.mem_range.mp ha₁
      have hb₃ := Finset.mem_range.mp hb₁
      have h₁ := (hstep a (hpos a) ha₂).1
      have h₂ := (hstep b (hpos b) hb₂).1
      have h₃ : C'.cell a = C'.cell b := by
        rw [← h₁, ← h₂, ← C.cell_mod (L a), ← C.cell_mod (L b)]
        exact congrArg (fun i ↦ ζc (C.cell i)) hab
      rcases lt_trichotomy a b with h₄ | h₄ | h₄
      · exact absurd h₃ (C'.cell_ne a b h₄ (by omega))
      · exact h₄
      · exact absurd h₃.symm (C'.cell_ne b a h₄ (by omega))
  have hcutimg : C'.cell (C'.k - 1) ∈ ζc '' Γ.C := ⟨_, C.cell_mem _, hcut⟩
  have hlast : L C'.k = L (C'.k - 1) + 1 := by
    conv_lhs => rw [show C'.k = C'.k - 1 + 1 by omega]
    rw [hsucc, if_pos hcutimg]
  have hfull : L C'.k = C.k := by
    have h₁ : C.pos (L C'.k) = C.pos 0 := by
      have h₂ := hpos C'.k
      have h₃ : C'.pos C'.k = C'.pos 0 := by
        have := C'.pos_add 0
        rwa [Nat.zero_add] at this
      rw [h₃] at h₂
      exact pos_eq_of_mem hζ C h₂ hbase
    have h₂ := C.mod_eq_of_pos_eq h₁
    rw [Nat.zero_mod] at h₂
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h₂
    rcases q with _ | q
    · omega
    · have : C.k * (q + 1) = C.k * q + C.k := by ring
      have h₄ : 0 ≤ C.k * q := Nat.zero_le _
      have : q = 0 := by
        by_contra hq0
        have : C.k * 1 ≤ C.k * q := Nat.mul_le_mul_left _ (by omega)
        omega
      subst this
      omega
  have hreach : ∀ n l, l ≤ L n → ∃ m' ≤ n, L m' = l := by
    intro n l
    induction n with
    | zero => exact fun h ↦ ⟨0, le_rfl, by have : L 0 = 0 := rfl; omega⟩
    | succ n ih =>
      intro h
      by_cases h₁ : l ≤ L n
      · obtain ⟨m', h₂, h₃⟩ := ih h₁
        exact ⟨m', by omega, h₃⟩
      · have h₂ : L (n + 1) ≤ L n + 1 := by
          rw [hsucc]
          split_ifs <;> omega
        exact ⟨n + 1, le_rfl, by omega⟩
  refine ⟨L, rfl, hmono, hpos, fun m' ↦ ?_, fun m' hm' ↦ ?_, fun l hl ↦ ?_⟩
  · by_cases himg : C'.cell m' ∈ ζc '' Γ.C
    · exact Or.inr ⟨by rw [hsucc, if_pos himg], (hstep m' (hpos m') himg).1⟩
    · exact Or.inl ⟨by rw [hsucc, if_neg himg], himg⟩
  · have := hmono (show m' ≤ C'.k - 1 by omega)
    omega
  · obtain ⟨m', h₁, h₂⟩ := hreach C'.k l (by omega)
    refine ⟨m', ?_, h₂⟩
    rcases h₁.eq_or_lt with h₃ | h₃
    · subst h₃
      omega
    · exact h₃
end Inflation
end GraphMinor.GM20
end
section
namespace GraphMinor.GM20
open Set Topology GraphMinor.Surface GraphMinor.GM04 GraphMinor.GM18
universe u v
variable {α : Type u} {β : Type v}
def Linked (M : (⊤ : SimpleGraph α).Subgraph) (x y : α) : Prop := x = y ∨ M.Adj x y
theorem Linked.symm {M : (⊤ : SimpleGraph α).Subgraph} {x y : α} (h : Linked M x y) : Linked M y x :=
  h.elim (fun h ↦ Or.inl h.symm) fun h ↦ Or.inr h.symm
section Pairing
variable {X : GradedSurface} {Γ : Painting X.S} {G : Hypergraph α β} {h : Hull Γ G} {n₁ n₂ : X.S}
  {M : (⊤ : SimpleGraph α).Subgraph}
theorem IsCellPairing.symm (hM : IsCellPairing h n₁ n₂ M) : IsCellPairing h n₂ n₁ M where
  isPairing := hM.isPairing
  verts_eq := by
    rw [hM.verts_eq, Set.union_comm (h.border n₁), Set.pair_comm]
  adj := hM.adj.symm
  components D hD := (hM.components D hD).symm
theorem isPairing_verts_finite (hfin : (h.border n₁).Finite) (hfin' : (h.border n₂).Finite)
    (hM : IsCellPairing h n₁ n₂ M) : M.verts.Finite := by
  rw [hM.verts_eq]
  exact (hfin.union hfin').union (Set.toFinite _)
theorem mem_component_iff (hfin : M.verts.Finite) (hp : IsPairing M.verts M) (x : M.verts) (y : α) :
    y ∈ (component M x).verts ↔ y ∈ M.verts ∧ Linked M x.1 y := by
  have huniq := ((isPairing_iff hfin).mp hp).2
  constructor
  · rintro ⟨hy, hr⟩
    refine ⟨hy, ?_⟩
    have key : ∀ b : M.verts, M.coe.Reachable x b → Linked M x.1 b.1 := by
      intro b hb
      rw [SimpleGraph.reachable_iff_reflTransGen] at hb
      induction hb with
      | refl => exact Or.inl rfl
      | @tail z w _ hzw ih =>
        rcases ih with hzx | hxz
        · right
          rw [hzx]
          exact hzw
        · left
          exact huniq z.1 x.1 w.1 hxz.symm hzw
    exact key ⟨y, hy⟩ hr
  · rintro ⟨hy, hl⟩
    refine ⟨hy, ?_⟩
    rcases hl with heq | hadj
    · subst heq
      exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (show M.coe.Adj x ⟨y, hy⟩ from hadj)
theorem IsCellPairing.existsUnique (hM : IsCellPairing h n₁ n₂ M) (hfin : M.verts.Finite) {x : α}
    (hx : x ∈ M.verts) : ∃ y, y ∈ h.border n₂ ∪ {h.node n₂} ∧ Linked M x y ∧
      ∀ y' ∈ h.border n₂ ∪ {h.node n₂}, Linked M x y' → y' = y := by
  have hp : IsPairing M.verts M := hM.isPairing
  have hD : IsComponent M (component M ⟨x, hx⟩) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp (hM.components _ hD).2
  have hmem : y ∈ (component M ⟨x, hx⟩).verts ∩ (h.border n₂ ∪ {h.node n₂}) := by
    rw [hy]
    exact rfl
  refine ⟨y, hmem.2, ((mem_component_iff hfin hp _ _).mp hmem.1).2, fun y' hy' hl ↦ ?_⟩
  have hv : y' ∈ M.verts := by
    rcases hl with heq | hadj
    · exact heq ▸ hx
    · exact M.edge_vert hadj.symm
  have : y' ∈ (component M ⟨x, hx⟩).verts ∩ (h.border n₂ ∪ {h.node n₂}) :=
    ⟨(mem_component_iff hfin hp _ _).mpr ⟨hv, hl⟩, hy'⟩
  rw [hy] at this
  exact this
open Classical in
noncomputable def partner (M : (⊤ : SimpleGraph α).Subgraph) (B : Set α) (x : α) : α :=
  if h : ∃ y ∈ B, Linked M x y then h.choose else x
theorem partner_spec {B : Set α} {x : α} (hx : ∃ y ∈ B, Linked M x y) :
    partner M B x ∈ B ∧ Linked M x (partner M B x) := by
  classical
  simp only [partner, dif_pos hx]
  exact hx.choose_spec
theorem IsCellPairing.linked_ne (hM : IsCellPairing h n₁ n₂ M) (hfin : M.verts.Finite) {x : α}
    (hx : x ∈ h.border n₁) (hn : h.node n₁ ∉ h.border n₁) (hl : Linked M x (h.node n₂)) : False := by
  have hv : h.node n₂ ∈ M.verts := M.edge_vert hM.adj.symm
  obtain ⟨y, -, -, hu⟩ := hM.symm.existsUnique hfin hv
  have h₁ := hu x (Or.inl hx) hl.symm
  have h₂ := hu (h.node n₁) (Or.inr rfl) (Or.inr hM.adj.symm)
  exact hn (h₂.trans h₁.symm ▸ hx)
theorem IsCellPairing.partner_mapsTo (hM : IsCellPairing h n₁ n₂ M) (hfin : M.verts.Finite)
    (hn : h.node n₁ ∉ h.border n₁) {x : α} (hx : x ∈ h.border n₁) :
    partner M (h.border n₂ ∪ {h.node n₂}) x ∈ h.border n₂ ∧
      Linked M x (partner M (h.border n₂ ∪ {h.node n₂}) x) := by
  have hv : x ∈ M.verts := by
    rw [hM.verts_eq]
    exact Or.inl (Or.inl hx)
  obtain ⟨y, hy, hl, -⟩ := hM.existsUnique hfin hv
  obtain ⟨h₁, h₂⟩ := partner_spec (M := M) ⟨y, hy, hl⟩
  refine ⟨h₁.resolve_right fun h₃ ↦ ?_, h₂⟩
  rw [Set.mem_singleton_iff] at h₃
  exact hM.linked_ne hfin hx hn (h₃ ▸ h₂)
theorem IsCellPairing.partner_injOn (hM : IsCellPairing h n₁ n₂ M) (hfin : M.verts.Finite)
    (hn : h.node n₁ ∉ h.border n₁) :
    InjOn (partner M (h.border n₂ ∪ {h.node n₂})) (h.border n₁) := by
  intro x hx x' hx' heq
  have h₁ := (hM.partner_mapsTo hfin hn hx)
  have h₂ := (hM.partner_mapsTo hfin hn hx')
  rw [← heq] at h₂
  have hv : partner M (h.border n₂ ∪ {h.node n₂}) x ∈ M.verts := by
    rw [hM.verts_eq]
    exact Or.inl (Or.inr h₁.1)
  obtain ⟨y, -, -, hu⟩ := hM.symm.existsUnique hfin hv
  rw [hu x (Or.inl hx) h₁.2.symm, hu x' (Or.inl hx') h₂.2.symm]
theorem IsCellPairing.partner_surjOn (hM : IsCellPairing h n₁ n₂ M) (hfin : M.verts.Finite)
    (hn₂ : h.node n₂ ∉ h.border n₂) {y : α} (hy : y ∈ h.border n₂) :
    ∃ x ∈ h.border n₁, partner M (h.border n₂ ∪ {h.node n₂}) x = y := by
  have hv : y ∈ M.verts := by
    rw [hM.verts_eq]
    exact Or.inl (Or.inr hy)
  obtain ⟨x, hx, hl, -⟩ := hM.symm.existsUnique hfin hv
  have hx' : x ∈ h.border n₁ := hx.resolve_right fun h₃ ↦ by
    rw [Set.mem_singleton_iff] at h₃
    exact hM.symm.linked_ne hfin hy hn₂ (h₃ ▸ hl)
  refine ⟨x, hx', ?_⟩
  have hvx : x ∈ M.verts := by
    rw [hM.verts_eq]
    exact Or.inl (Or.inl hx')
  obtain ⟨z, -, -, hu⟩ := hM.existsUnique hfin hvx
  obtain ⟨h₁, h₂⟩ := partner_spec (M := M) (x := x) (B := h.border n₂ ∪ {h.node n₂})
    ⟨y, Or.inl hy, hl.symm⟩
  rw [hu _ h₁ h₂, hu y (Or.inl hy) hl.symm]
end Pairing
structure IsLabelled {X : GradedSurface} {Γ : Painting X.S} {G : Hypergraph α β} (h : Hull Γ G)
    {Θ : Set X.S} {f : Circle ≃ₜ Θ} (C : CuffCycle Γ f) (ρ : ℕ) (π : X.S → List α)
    (M : Set X.S → (⊤ : SimpleGraph α).Subgraph) : Prop where
  nodup : ∀ m, (π (C.pos m)).Nodup
  set_eq : ∀ m, {x | x ∈ π (C.pos m)} = h.border (C.pos m)
  length_eq : ∀ m, (π (C.pos m)).length = ρ
  pair : ∀ m, IsCellPairing h (C.pos m) (C.pos (m + 1)) (M (C.cell m))
  link : ∀ m, m + 1 < C.k → ∀ (i : ℕ) (x y : α), (π (C.pos m))[i]? = some x → (π (C.pos (m + 1)))[i]? = some y →
    Linked (M (C.cell m)) x y
section Labels
variable {X : GradedSurface} {Γ : Painting X.S} {G : Hypergraph α β} (h : Hull Γ G)
  {Θ : Set X.S} {f : Circle ≃ₜ Θ} (C : CuffCycle Γ f)
noncomputable def labelSeq (M : Set X.S → (⊤ : SimpleGraph α).Subgraph) (l : List α) : ℕ → List α
  | 0 => l
  | m + 1 => (labelSeq M l m).map
      (partner (M (C.cell m)) (h.border (C.pos (m + 1)) ∪ {h.node (C.pos (m + 1))}))
theorem exists_cuffLabels {ρ : ℕ} (M : Set X.S → (⊤ : SimpleGraph α).Subgraph)
    (hfin : ∀ m, (h.border (C.pos m)).Finite) (hcard : ∀ m, (h.border (C.pos m)).ncard = ρ)
    (hn : ∀ m, h.node (C.pos m) ∉ h.border (C.pos m))
    (hpair : ∀ m, IsCellPairing h (C.pos m) (C.pos (m + 1)) (M (C.cell m))) :
    ∃ s : ℕ → List α, (∀ m, (s m).Nodup) ∧ (∀ m, {x | x ∈ s m} = h.border (C.pos m)) ∧
      (∀ m, (s m).length = ρ) ∧ ∀ m (i : ℕ) (x y : α), (s m)[i]? = some x → (s (m + 1))[i]? = some y →
        Linked (M (C.cell m)) x y := by
  classical
  let l := (hfin 0).toFinset.toList
  have hl₀ : {x | x ∈ l} = h.border (C.pos 0) := by
    ext x
    simp [l]
  have hfinM : ∀ m, (M (C.cell m)).verts.Finite := fun m ↦
    isPairing_verts_finite (hfin _) (hfin _) (hpair m)
  have hset : ∀ m, {x | x ∈ labelSeq h C M l m} = h.border (C.pos m) := by
    intro m
    induction m with
    | zero => exact hl₀
    | succ m ih =>
      ext y
      simp only [labelSeq, mem_setOf_eq, List.mem_map]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx' : x ∈ h.border (C.pos m) := ih ▸ hx
        exact ((hpair m).partner_mapsTo (hfinM m) (hn m) hx').1
      · intro hy
        obtain ⟨x, hx, hxy⟩ := (hpair m).partner_surjOn (hfinM m) (hn _) hy
        have hx' : x ∈ {x | x ∈ labelSeq h C M l m} := ih ▸ hx
        exact ⟨x, hx', hxy⟩
  have hnd : ∀ m, (labelSeq h C M l m).Nodup := by
    intro m
    induction m with
    | zero => exact Finset.nodup_toList _
    | succ m ih =>
      refine ih.map_on fun x hx y hy heq ↦ ?_
      have hx' : x ∈ h.border (C.pos m) := hset m ▸ hx
      have hy' : y ∈ h.border (C.pos m) := hset m ▸ hy
      exact (hpair m).partner_injOn (hfinM m) (hn m) hx' hy' heq
  have hlen : ∀ m, (labelSeq h C M l m).length = ρ := by
    intro m
    have h₁ : {x | x ∈ labelSeq h C M l m} = ↑(labelSeq h C M l m).toFinset := by
      ext x
      simp
    rw [← hcard m, ← hset m, h₁, Set.ncard_coe_finset, List.toFinset_card_of_nodup (hnd m)]
  refine ⟨labelSeq h C M l, hnd, hset, hlen, fun m i x y hx hy ↦ ?_⟩
  simp only [labelSeq, List.getElem?_map, hx, Option.map_some, Option.some.injEq] at hy
  have hxm : x ∈ h.border (C.pos m) := by
    have : x ∈ labelSeq h C M l m := List.mem_of_getElem? hx
    exact hset m ▸ this
  rw [← hy]
  exact ((hpair m).partner_mapsTo (hfinM m) (hn m) hxm).2
end Labels
def Hull.transfer {X : GradedSurface} {Γ : Painting X.S} {G G' : Hypergraph α β} (h : Hull Γ G)
    (e : G = G') : Hull Γ G' where
  node := h.node
  cell := h.cell
  border := h.border
  node_injOn := h.node_injOn
  node_mem := by subst e; exact h.node_mem
  cell_bijOn := by subst e; exact h.cell_bijOn
  inc_iff := by subst e; exact h.inc_iff
  border_subset := by subst e; exact h.border_subset
  border_disjoint := h.border_disjoint
  border_ncard := h.border_ncard
  border_cuffs := h.border_cuffs
  vertexSet_eq := by subst e; exact h.vertexSet_eq
  ends_internal := by subst e; exact h.ends_internal
  ends_border := by subst e; exact h.ends_border
  border_order := h.border_order
abbrev CuffParam (S : Type) [TopologicalSpace S] := ∀ Θ ∈ cuffs S, Circle ≃ₜ Θ
structure Side {Ω : Type*} (X : GradedSurface) (F : CuffParam X.S) (Q : Patchwork Ω α β) where
  Γ : Painting X.S
  h : Hull Γ Q.G.toHypergraph
  M : Set X.S → (⊤ : SimpleGraph α).Subgraph
  π : X.S → List α
  C : ∀ Θ (hΘ : Θ ∈ cuffs X.S), CuffCycle Γ (F Θ hΘ)
  three_connected : Γ.IsThreeConnected
  free_internal : ∀ c ∈ Γ.C, ¬ Painting.IsBorder c → (Q.Δ (h.cell c)).IsFree
  M_mem : ∀ c ∈ Γ.C, Painting.IsBorder c → ∀ n₁ n₂, Γ.γ c = [n₁, n₂] → (M c ∈ Q.Δ (h.cell c) ∨
    ((M c).deleteEdges {s(h.node n₁, h.node n₂)} ∈ Q.Δ (h.cell c) ∧
      ∃ c' ∈ Γ.C, ¬ Painting.IsBorder c' ∧ n₁ ∈ tilde c' ∧ n₂ ∈ tilde c'))
  roots_nil : Q.G.roots = []
  dom_eq : Q.dom = Q.G.edgeSet
  μ_internal : ∀ c ∈ Γ.C, ¬ Painting.IsBorder c → Q.μ (h.cell c) = (Γ.γ c).map h.node
  labelled : ∀ Θ (hΘ : Θ ∈ cuffs X.S), IsLabelled h (C Θ hΘ) (X.ρ Θ) π M
theorem cuff_eq_of_mem {S : Type} [TopologicalSpace S] {Θ₁ Θ₂ : Set S} (h₁ : Θ₁ ∈ cuffs S)
    (h₂ : Θ₂ ∈ cuffs S) {x : S} (hx₁ : x ∈ Θ₁) (hx₂ : x ∈ Θ₂) : Θ₁ = Θ₂ := by
  obtain ⟨p, hp, rfl⟩ := h₁
  obtain ⟨q, hq, rfl⟩ := h₂
  rw [connectedComponentIn_eq hx₁, connectedComponentIn_eq hx₂]
theorem exists_side {Ω : Type*} (X : GradedSurface) (F : CuffParam X.S) {P : UnlabeledPatchwork α β}
    {Q : Patchwork Ω α β} (hP : IsHulled X P) (hQ : IsCompletionOf P Q) : Nonempty (Side X F Q) := by
  classical
  obtain ⟨Γ, h, hb⟩ := hP
  have hG : P.G.toHypergraph = Q.G.toHypergraph := by rw [hQ.G_eq]
  have hEe : ∀ e ∈ Q.G.edgeSet, e ∈ P.G.edgeSet := fun e he ↦ by
    rw [hQ.G_eq] at he
    exact he
  let h' : Hull Γ Q.G.toHypergraph := h.transfer hG
  have hcell : ∀ c ∈ Γ.C, h'.cell c ∈ Q.G.edgeSet := fun c hc ↦ h'.cell_bijOn.mapsTo hc
  have hΔ : ∀ c ∈ Γ.C, Q.Δ (h.cell c) = P.Δ (h.cell c) := fun c hc ↦
    hQ.Δ_eq (hEe _ (hcell c hc))
  have hpm : ∀ {n₁ n₂ M}, IsCellPairing h n₁ n₂ M → IsCellPairing h' n₁ n₂ M := fun hM ↦
    ⟨hM.isPairing, hM.verts_eq, hM.adj, hM.components⟩
  obtain ⟨C⟩ : Nonempty (∀ Θ (hΘ : Θ ∈ cuffs X.S), CuffCycle Γ (F Θ hΘ)) :=
    ⟨fun Θ hΘ ↦ (exists_cuffCycle Γ hΘ (F Θ hΘ)).some⟩
  have hbΘ : ∀ {Θ}, Θ ∈ cuffs X.S → Θ ⊆ bd X.S := fun hΘ ↦ cuff_subset_bd hΘ
  have hborder : ∀ {Θ} (hΘ : Θ ∈ cuffs X.S) m, Painting.IsBorder ((C Θ hΘ).cell m) := by
    intro Θ hΘ m
    obtain ⟨y, hy, hyΘ⟩ := (C Θ hΘ).meets m
    exact ⟨y, hy, hbΘ hΘ hyΘ⟩
  let R : Set X.S → (⊤ : SimpleGraph α).Subgraph → Prop := fun c M ↦
    ∀ n₁ n₂, Γ.γ c = [n₁, n₂] → IsCellPairing h' n₁ n₂ M ∧ (M ∈ Q.Δ (h.cell c) ∨
    (M.deleteEdges {s(h.node n₁, h.node n₂)} ∈ Q.Δ (h.cell c) ∧
      ∃ c' ∈ Γ.C, ¬ Painting.IsBorder c' ∧ n₁ ∈ tilde c' ∧ n₂ ∈ tilde c'))
  have hR : ∀ c, c ∈ Γ.C ∧ Painting.IsBorder c → ∃ M, R c M := by
    rintro c ⟨hc, hbc⟩
    obtain ⟨Θ, hΘ, hcΘ⟩ := exists_cuff_of_isBorder hbc
    obtain ⟨m, -, rfl⟩ := (C Θ hΘ).exists_cell c hc hcΘ
    have hsome : ∃ a b, Γ.γ ((C Θ hΘ).cell m) = [a, b] ∧ a ≠ b ∧
        a ∈ tilde ((C Θ hΘ).cell m) ∧ b ∈ tilde ((C Θ hΘ).cell m) := by
      have h₁ : (C Θ hΘ).pos m ∈ tilde ((C Θ hΘ).cell m) := by
        rw [(C Θ hΘ).tilde_eq]
        exact Or.inl rfl
      have h₂ : (C Θ hΘ).pos (m + 1) ∈ tilde ((C Θ hΘ).cell m) := by
        rw [(C Θ hΘ).tilde_eq]
        exact Or.inr rfl
      have hne := (C Θ hΘ).pos_ne_succ m
      rcases (C Θ hΘ).γ_eq m with h₃ | h₃
      · exact ⟨_, _, h₃, hne, h₁, h₂⟩
      · exact ⟨_, _, h₃, hne.symm, h₂, h₁⟩
    obtain ⟨a, b, hab, hne, ha, hb'⟩ := hsome
    obtain ⟨M, h₁, h₂⟩ := hb.border_pairing _ hc hbc a ha b hb' hne
    refine ⟨M, fun n₁ n₂ hn ↦ ?_⟩
    rw [hab] at hn
    simp only [List.cons.injEq, and_true] at hn
    obtain ⟨rfl, rfl⟩ := hn
    rw [hΔ _ hc]
    exact ⟨hpm h₁, h₂⟩
  choose! M hM using hR
  have hpair : ∀ Θ (hΘ : Θ ∈ cuffs X.S) m, IsCellPairing h' ((C Θ hΘ).pos m) ((C Θ hΘ).pos (m + 1))
      (M ((C Θ hΘ).cell m)) := by
    intro Θ hΘ m
    have h₁ := hM _ ⟨(C Θ hΘ).cell_mem m, hborder hΘ m⟩
    rcases (C Θ hΘ).γ_eq m with h₂ | h₂
    · exact (h₁ _ _ h₂).1
    · exact (h₁ _ _ h₂).1.symm
  have hdisj : ∀ Θ (hΘ : Θ ∈ cuffs X.S) m, h'.node ((C Θ hΘ).pos m) ∉ h'.border ((C Θ hΘ).pos m) := by
    intro Θ hΘ m hmem
    have hN := (C Θ hΘ).mem_N m
    exact Set.disjoint_left.mp (h'.border_disjoint _ ⟨hN, hbΘ hΘ ((C Θ hΘ).mem_cuff m)⟩) hmem
      ⟨_, hN, rfl⟩
  have hfin : ∀ Θ (hΘ : Θ ∈ cuffs X.S) m, (h'.border ((C Θ hΘ).pos m)).Finite := fun Θ hΘ m ↦
    Q.G.vertexSet_finite.subset (h'.border_subset _ ⟨(C Θ hΘ).mem_N m, hbΘ hΘ ((C Θ hΘ).mem_cuff m)⟩)
  have hseq := fun Θ (hΘ : Θ ∈ cuffs X.S) ↦ exists_cuffLabels (ρ := X.ρ Θ) h' (C Θ hΘ) M (hfin Θ hΘ)
    (fun m ↦ h'.border_ncard Θ hΘ _ ⟨(C Θ hΘ).mem_N m, (C Θ hΘ).mem_cuff m⟩) (hdisj Θ hΘ) (hpair Θ hΘ)
  choose s hs₁ hs₂ hs₃ hs₄ using hseq
  let π : X.S → List α := fun n ↦
    if hn : ∃ (Θ : Set X.S) (hΘ : Θ ∈ cuffs X.S) (m : ℕ), m < (C Θ hΘ).k ∧ (C Θ hΘ).pos m = n then
      s hn.choose hn.choose_spec.choose hn.choose_spec.choose_spec.choose else []
  have huniq : ∀ Θ₁ (h₁ : Θ₁ ∈ cuffs X.S) m₁ Θ₂ (h₂ : Θ₂ ∈ cuffs X.S) m₂, m₁ < (C Θ₁ h₁).k →
      m₂ < (C Θ₂ h₂).k → (C Θ₁ h₁).pos m₁ = (C Θ₂ h₂).pos m₂ → s Θ₁ h₁ m₁ = s Θ₂ h₂ m₂ := by
    intro Θ₁ h₁ m₁ Θ₂ h₂ m₂ hm₁ hm₂ heq
    obtain rfl := cuff_eq_of_mem h₁ h₂ ((C Θ₁ h₁).mem_cuff m₁) (heq ▸ (C Θ₂ h₂).mem_cuff m₂)
    rcases lt_trichotomy m₁ m₂ with h₃ | h₃ | h₃
    · exact absurd heq ((C Θ₁ h₁).pos_ne h₃ (by omega))
    · rw [h₃]
    · exact absurd heq.symm ((C Θ₁ h₁).pos_ne h₃ (by omega))
  have hπ : ∀ Θ (hΘ : Θ ∈ cuffs X.S) m, m < (C Θ hΘ).k → π ((C Θ hΘ).pos m) = s Θ hΘ m := by
    intro Θ hΘ m hm
    have hn : ∃ (Θ' : Set X.S) (hΘ' : Θ' ∈ cuffs X.S) (m' : ℕ), m' < (C Θ' hΘ').k ∧
        (C Θ' hΘ').pos m' = (C Θ hΘ).pos m := ⟨Θ, hΘ, m, hm, rfl⟩
    simp only [π, dif_pos hn]
    have h₂ := hn.choose_spec.choose_spec.choose_spec
    exact huniq _ _ _ _ _ _ h₂.1 hm h₂.2
  have hπ' : ∀ Θ (hΘ : Θ ∈ cuffs X.S) m, π ((C Θ hΘ).pos m) = s Θ hΘ (m % (C Θ hΘ).k) := by
    intro Θ hΘ m
    rw [← (C Θ hΘ).pos_mod m]
    exact hπ Θ hΘ _ (Nat.mod_lt _ (C Θ hΘ).k_pos)
  refine ⟨⟨Γ, h', M, π, C, hb.three_connected, fun c hc hbc ↦ ?_, fun c hc hbc n₁ n₂ hn ↦ (hM c ⟨hc, hbc⟩ n₁ n₂ hn).2,
    ?_, ?_, fun c hc hbc ↦ ?_, fun Θ hΘ ↦ ⟨fun m ↦ ?_, fun m ↦ ?_, fun m ↦ ?_, hpair Θ hΘ, ?_⟩⟩⟩
  · change (Q.Δ (h.cell c)).IsFree
    rw [hΔ c hc]
    exact hb.free_internal c hc hbc
  · rw [hQ.G_eq]
    exact hb.roots_nil
  · rw [hQ.dom_eq, hb.dom_eq, hQ.G_eq]
  · have hmem : h.cell c ∈ P.dom := by
      rw [hb.dom_eq]
      exact hEe _ (hcell c hc)
    exact (hQ.μ_eq hmem).trans (hb.μ_internal c hc hbc)
  · rw [hπ']
    exact hs₁ Θ hΘ _
  · rw [hπ', hs₂, (C Θ hΘ).pos_mod]
  · rw [hπ']
    exact hs₃ Θ hΘ _
  · intro m hm i x y hx hy
    rw [hπ Θ hΘ m (by omega)] at hx
    rw [hπ Θ hΘ (m + 1) hm] at hy
    exact hs₄ Θ hΘ m i x y hx hy
end GraphMinor.GM20
end
section
namespace GraphMinor.GM20
open Set Topology GraphMinor.Surface GraphMinor.GM04 GraphMinor.GM18
universe u v
variable {α : Type u} {β : Type v}
abbrev CellCode (K : ℕ) : Type :=
  Prop × Set (Fin K × Fin K) × Set (Fin K × Fin K) × Set (Fin K × Fin K) × Set (Fin K × Fin K) ×
    Set (Set (Fin K) × Set (Fin K × Fin K))
instance (K : ℕ) : Finite (CellCode K) := inferInstance
abbrev LabelOrder (Ω : Type*) [Preorder Ω] (K : ℕ) : Type _ :=
  DisjointUnionQuasiOrder Ω (Ω × Discrete (CellCode K))
theorem wqo_labelOrder {Ω : Type*} [Preorder Ω] (hΩ : WellQuasiOrderedLE Ω) (K : ℕ) :
    WellQuasiOrderedLE (LabelOrder Ω K) := by
  have h₂ : WellQuasiOrderedLE (Discrete (CellCode K)) := wqo_discrete _
  exact wqo_disjointUnion hΩ inferInstance
section Label
variable {Ω : Type*} {X : GradedSurface} {F : CuffParam X.S} {Q : Patchwork Ω α β}
  (A : Side X F Q)
def Side.IsCut (c : Set X.S) : Prop :=
  ∃ Θ, ∃ hΘ : Θ ∈ cuffs X.S, c = (A.C Θ hΘ).cell ((A.C Θ hΘ).k - 1)
def Side.termπ (c : Set X.S) (i : ℕ) : List α := ((A.Γ.γ c)[i]?).elim [] A.π
noncomputable def Side.code (K : ℕ) (c : Set X.S) : CellCode K :=
  (A.IsCut c,
    marchCode K (Q.μ (A.h.cell c)) (Q.μ (A.h.cell c)),
    marchCode K (Q.μ (A.h.cell c)) ((A.Γ.γ c).map A.h.node),
    marchCode K (Q.μ (A.h.cell c)) (A.termπ c 0),
    marchCode K (Q.μ (A.h.cell c)) (A.termπ c 1),
    patchCode K (Q.μ (A.h.cell c)) (Q.Δ (A.h.cell c)))
open Classical in
noncomputable def Side.ψ [Preorder Ω] (K : ℕ) (c : Set X.S) : LabelOrder Ω K :=
  if Painting.IsBorder c then Sum.inr (Q.φ (A.h.cell c), A.code K c) else Sum.inl (Q.φ (A.h.cell c))
theorem Side.ψ_border [Preorder Ω] (K : ℕ) {c : Set X.S} (hb : Painting.IsBorder c) :
    A.ψ K c = Sum.inr (Q.φ (A.h.cell c), A.code K c) := by
  classical
  exact if_pos hb
theorem Side.ψ_internal [Preorder Ω] (K : ℕ) {c : Set X.S} (hb : ¬ Painting.IsBorder c) :
    A.ψ K c = Sum.inl (Q.φ (A.h.cell c)) := by
  classical
  exact if_neg hb
end Label
theorem Painting.isBorder_image {S : Type} [TopologicalSpace S] {Γ Γ' : Painting S} {ζn : S → Set S}
    {ζc : Set S → Set S} (hζ : IsLinearInflation Γ Γ' ζn ζc) {c : Set S} (hc : c ∈ Γ.C) :
    Painting.IsBorder (ζc c) ↔ Painting.IsBorder c := by
  constructor
  · intro h
    obtain ⟨Θ, hΘ, hm⟩ := exists_cuff_of_isBorder h
    obtain ⟨y, hy, hyΘ⟩ := (hζ.borders_iff c hc Θ hΘ).mpr hm
    exact ⟨y, hy, cuff_subset_bd hΘ hyΘ⟩
  · intro h
    obtain ⟨Θ, hΘ, hm⟩ := exists_cuff_of_isBorder h
    obtain ⟨y, hy, hyΘ⟩ := (hζ.borders_iff c hc Θ hΘ).mp hm
    exact ⟨y, hy, cuff_subset_bd hΘ hyΘ⟩
theorem term_of_code {K : ℕ} {r r' m₁ m₂ m₁' m₂' : List α} (hr : r.length ≤ K)
    (h₁ : marchCode K r m₁ = marchCode K r' m₁') (h₂ : marchCode K r m₂ = marchCode K r' m₂')
    (hl₁ : m₁.length ≤ K) (hl₂ : m₂.length ≤ K) {i j : ℕ} {x : α} (hx : x ∈ r)
    (hm₁ : m₁[i]? = some x) (hm₂ : m₂[j]? = some x) :
    ∃ x', m₁'[i]? = some x' ∧ m₂'[j]? = some x' := by
  obtain ⟨q, hq⟩ := exists_index hr hx
  obtain ⟨y₁, hy₁, hq₁⟩ := marchCode_forward h₁ hl₁ hm₁ hq
  obtain ⟨y₂, hy₂, hq₂⟩ := marchCode_forward h₂ hl₂ hm₂ hq
  have : y₁ = y₂ := by
    rw [hq₁] at hq₂
    exact Option.some.inj hq₂
  subst this
  exact ⟨y₁, hy₁, hy₂⟩
section Inflation
variable {Ω : Type*} [Preorder Ω] {X : GradedSurface} {F : CuffParam X.S} {Q Q' : Patchwork Ω α β}
  (A : Side X F Q) (A' : Side X F Q') {ζn : X.S → Set X.S} {ζc : Set X.S → Set X.S} {K : ℕ}
theorem φ_le_of_ψ {c : Set X.S} (hc : c ∈ A.Γ.C) (hζ : IsLinearInflation A.Γ A'.Γ ζn ζc)
    (h : A.ψ K c ≤ A'.ψ K (ζc c)) : Q.φ (A.h.cell c) ≤ Q'.φ (A'.h.cell (ζc c)) := by
  classical
  by_cases hb : Painting.IsBorder c
  · have hb' := (Painting.isBorder_image hζ hc).mpr hb
    rw [A.ψ_border K hb, A'.ψ_border K hb'] at h
    cases h with
    | inr h₁ => exact h₁.1
  · have hb' : ¬ Painting.IsBorder (ζc c) := fun h₁ ↦ hb ((Painting.isBorder_image hζ hc).mp h₁)
    rw [A.ψ_internal K hb, A'.ψ_internal K hb'] at h
    cases h with
    | inl h₁ => exact h₁
theorem code_eq_of_ψ {c : Set X.S} (hc : c ∈ A.Γ.C) (hb : Painting.IsBorder c)
    (hζ : IsLinearInflation A.Γ A'.Γ ζn ζc) (h : A.ψ K c ≤ A'.ψ K (ζc c)) :
    A.code K c = A'.code K (ζc c) := by
  classical
  have hb' := (Painting.isBorder_image hζ hc).mpr hb
  rw [A.ψ_border K hb, A'.ψ_border K hb'] at h
  cases h with
  | inr h₁ => exact h₁.2
theorem cut_image (hζ : IsLinearInflation A.Γ A'.Γ ζn ζc)
    (hψ : ∀ c ∈ A.Γ.C, A.ψ K c ≤ A'.ψ K (ζc c)) {Θ : Set X.S} (hΘ : Θ ∈ cuffs X.S) :
    ζc ((A.C Θ hΘ).cell ((A.C Θ hΘ).k - 1)) = (A'.C Θ hΘ).cell ((A'.C Θ hΘ).k - 1) := by
  set c := (A.C Θ hΘ).cell ((A.C Θ hΘ).k - 1) with hcdef
  have hc : c ∈ A.Γ.C := (A.C Θ hΘ).cell_mem _
  have hm : (c ∩ Θ).Nonempty := (A.C Θ hΘ).meets _
  obtain ⟨y₀, hy₀, hy₀Θ⟩ := hm
  have hb : Painting.IsBorder c := ⟨y₀, hy₀, cuff_subset_bd hΘ hy₀Θ⟩
  have hcode := code_eq_of_ψ A A' hc hb hζ (hψ c hc)
  have hcut : A.IsCut c := ⟨Θ, hΘ, rfl⟩
  have hiff : A.IsCut c = A'.IsCut (ζc c) := congrArg Prod.fst hcode
  obtain ⟨Θ₂, hΘ₂, heq⟩ := (hiff ▸ hcut : A'.IsCut (ζc c))
  have hmeet := (hζ.borders_iff c hc Θ hΘ).mp ⟨y₀, hy₀, hy₀Θ⟩
  have hmeet₂ : (ζc c ∩ Θ₂).Nonempty := by
    rw [heq]
    exact (A'.C Θ₂ hΘ₂).meets _
  obtain ⟨y, hy, hyΘ₂⟩ := hmeet₂
  have hyΘ : y ∈ Θ := closure_inter_bd_subset A'.Γ (hζ.cell_mem c hc) hΘ hmeet
    ⟨subset_closure hy, cuff_subset_bd hΘ₂ hyΘ₂⟩
  obtain rfl := cuff_eq_of_mem hΘ hΘ₂ hyΘ hyΘ₂
  exact heq
structure Aligned (K : ℕ) (c c' : Set X.S) (a b a' b' : X.S) : Prop where
  length_eq : (Q.μ (A.h.cell c)).length = (Q'.μ (A'.h.cell c')).length
  code₁ : marchCode K (Q.μ (A.h.cell c)) (A.π a) = marchCode K (Q'.μ (A'.h.cell c')) (A'.π a')
  code₂ : marchCode K (Q.μ (A.h.cell c)) (A.π b) = marchCode K (Q'.μ (A'.h.cell c')) (A'.π b')
  node₁ : ∀ q : Fin K, (Q.μ (A.h.cell c))[q.1]? = some (A.h.node a) →
    (Q'.μ (A'.h.cell c'))[q.1]? = some (A'.h.node a')
  node₂ : ∀ q : Fin K, (Q.μ (A.h.cell c))[q.1]? = some (A.h.node b) →
    (Q'.μ (A'.h.cell c'))[q.1]? = some (A'.h.node b')
variable {A A'}
theorem Aligned.swap {c c' : Set X.S} {a b a' b' : X.S} (h : Aligned A A' K c c' a b a' b') :
    Aligned A A' K c c' b a b' a' :=
  ⟨h.length_eq, h.code₂, h.code₁, h.node₂, h.node₁⟩
variable (A A')
theorem aligned_of_code {c c' : Set X.S} {a b a' b' : X.S} (hγ : A.Γ.γ c = [a, b])
    (hγ' : A'.Γ.γ c' = [a', b']) (hcode : A.code K c = A'.code K c') (hK : 2 ≤ K)
    (hr : (Q.μ (A.h.cell c)).length ≤ K) (hr' : (Q'.μ (A'.h.cell c')).length ≤ K)
    (hnd : (Q.μ (A.h.cell c)).Nodup) (hnd' : (Q'.μ (A'.h.cell c')).Nodup) :
    Aligned A A' K c c' a b a' b' := by
  simp only [Side.code, Prod.mk.injEq] at hcode
  obtain ⟨-, h₀, h₁, h₂, h₃, -⟩ := hcode
  have hl : (A.Γ.γ c).map A.h.node = [A.h.node a, A.h.node b] := by rw [hγ]; rfl
  have hl' : (A'.Γ.γ c').map A'.h.node = [A'.h.node a', A'.h.node b'] := by rw [hγ']; rfl
  have ht₀ : A.termπ c 0 = A.π a := by simp [Side.termπ, hγ]
  have ht₁ : A.termπ c 1 = A.π b := by simp [Side.termπ, hγ]
  have ht₀' : A'.termπ c' 0 = A'.π a' := by simp [Side.termπ, hγ']
  have ht₁' : A'.termπ c' 1 = A'.π b' := by simp [Side.termπ, hγ']
  rw [hl, hl'] at h₁
  rw [ht₀, ht₀'] at h₂
  rw [ht₁, ht₁'] at h₃
  refine ⟨length_eq_of_code hr hr' hnd hnd' (fun _ h ↦ h) (fun _ h ↦ h) h₀, h₂, h₃,
    fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · obtain ⟨y, hy, hq'⟩ := marchCode_forward h₁ (p := 0) (by simpa using hK) rfl hq
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hy
    rwa [← hy] at hq'
  · obtain ⟨y, hy, hq'⟩ := marchCode_forward h₁ (p := 1) (by simpa using hK) rfl hq
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hy
    rwa [← hy] at hq'
def Side.Bounded (K : ℕ) : Prop :=
  ∀ c ∈ A.Γ.C, Painting.IsBorder c → (Q.μ (A.h.cell c)).length ≤ K
theorem Side.μ_nodup {c : Set X.S} (hc : c ∈ A.Γ.C) : (Q.μ (A.h.cell c)).Nodup := by
  refine Q.μ_nodup _ ?_
  rw [A.dom_eq]
  exact A.h.cell_bijOn.mapsTo hc
theorem aligned_cell (hζ : IsLinearInflation A.Γ A'.Γ ζn ζc)
    (hψ : ∀ c ∈ A.Γ.C, A.ψ K c ≤ A'.ψ K (ζc c)) (hK : 2 ≤ K) (hB : A.Bounded K) (hB' : A'.Bounded K)
    {Θ : Set X.S} (hΘ : Θ ∈ cuffs X.S) {m m' : ℕ}
    (h : ζc ((A.C Θ hΘ).cell m) = (A'.C Θ hΘ).cell m') :
    Aligned A A' K ((A.C Θ hΘ).cell m) ((A'.C Θ hΘ).cell m') ((A.C Θ hΘ).pos m)
      ((A.C Θ hΘ).pos (m + 1)) ((A'.C Θ hΘ).pos m') ((A'.C Θ hΘ).pos (m' + 1)) := by
  set C := A.C Θ hΘ
  set C' := A'.C Θ hΘ
  have hc := C.cell_mem m
  obtain ⟨y, hy, hyΘ⟩ := C.meets m
  have hb : Painting.IsBorder (C.cell m) := ⟨y, hy, cuff_subset_bd hΘ hyΘ⟩
  have hb' : Painting.IsBorder (C'.cell m') := h ▸ (Painting.isBorder_image hζ hc).mpr hb
  have hcode : A.code K (C.cell m) = A'.code K (C'.cell m') :=
    h ▸ code_eq_of_ψ A A' hc hb hζ (hψ _ hc)
  have hr := hB _ hc hb
  have hr' := hB' _ (C'.cell_mem m') hb'
  have hnd := A.μ_nodup hc
  have hnd' := A'.μ_nodup (C'.cell_mem m')
  obtain ⟨h₁, h₂⟩ := image_cell hζ hΘ C C' h
  have hdis := hζ.node_disjoint _ (C.mem_N m) _ (C.mem_N (m + 1)) (C.pos_ne_succ m)
  have hnode : ∀ (u v u' v' : X.S), A.Γ.γ (C.cell m) = [u, v] → A'.Γ.γ (C'.cell m') = [u', v'] →
      u ∈ A.Γ.N → u' ∈ ζn u := by
    intro u v u' v' hu hu' hN
    have h₃ := hζ.nodes u hN _ hc 0 (by rw [hu]; simp) (by rw [h, hu']; simp)
    simp only [h, hu, hu'] at h₃
    exact h₃.mp (by simp)
  rcases C.γ_eq m with h₃ | h₃ <;> rcases C'.γ_eq m' with h₄ | h₄
  · exact aligned_of_code A A' h₃ h₄ hcode hK hr hr' hnd hnd'
  · exact absurd h₂ (Set.disjoint_left.mp hdis (hnode _ _ _ _ h₃ h₄ (C.mem_N m)))
  · exact absurd h₁ (Set.disjoint_right.mp hdis (hnode _ _ _ _ h₃ h₄ (C.mem_N (m + 1))))
  · exact (aligned_of_code A A' h₃ h₄ hcode hK hr hr' hnd hnd').swap
end Inflation
end GraphMinor.GM20
end
section
namespace GraphMinor.GM20
open Set Topology GraphMinor.Surface GraphMinor.GM04 GraphMinor.GM18
universe u v
variable {α : Type u} {β : Type v}
theorem eq_of_getElem?_eq {l : List α} (hnd : l.Nodup) {i j : ℕ} {x : α} (h₁ : l[i]? = some x)
    (h₂ : l[j]? = some x) : i = j := by
  obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp h₁
  obtain ⟨hj, hy⟩ := List.getElem?_eq_some_iff.mp h₂
  exact (hnd.getElem_inj_iff (hi := hi) (hj := hj)).mp (hx.trans hy.symm)
section SideLemmas
variable {Ω : Type*} {X : GradedSurface} {F : CuffParam X.S} {Q : Patchwork Ω α β}
  (A : Side X F Q) {Θ : Set X.S} (hΘ : Θ ∈ cuffs X.S)
namespace Side
theorem isBorder_cell (m : ℕ) : Painting.IsBorder ((A.C Θ hΘ).cell m) := by
  obtain ⟨y, hy, hyΘ⟩ := (A.C Θ hΘ).meets m
  exact ⟨y, hy, cuff_subset_bd hΘ hyΘ⟩
theorem mem_of_getElem? {n : ℕ} {i : ℕ} {x : α}
    (h : (A.π ((A.C Θ hΘ).pos n))[i]? = some x) : x ∈ A.h.border ((A.C Θ hΘ).pos n) := by
  have h₁ : x ∈ A.π ((A.C Θ hΘ).pos n) := List.mem_of_getElem? h
  have h₂ := (A.labelled Θ hΘ).set_eq n
  rw [← h₂]
  exact h₁
theorem exists_getElem? {n : ℕ} {x : α} (h : x ∈ A.h.border ((A.C Θ hΘ).pos n)) :
    ∃ i : ℕ, (A.π ((A.C Θ hΘ).pos n))[i]? = some x := by
  rw [← (A.labelled Θ hΘ).set_eq n] at h
  obtain ⟨i, hi, hx⟩ := List.getElem_of_mem h
  exact ⟨i, List.getElem?_eq_some_iff.mpr ⟨hi, hx⟩⟩
theorem exists_term {m m' i : ℕ} {x : α} (h : (A.π ((A.C Θ hΘ).pos m))[i]? = some x) :
    ∃ y, (A.π ((A.C Θ hΘ).pos m'))[i]? = some y := by
  have hi := (List.getElem?_eq_some_iff.mp h).1
  rw [(A.labelled Θ hΘ).length_eq m, ← (A.labelled Θ hΘ).length_eq m'] at hi
  exact ⟨_, List.getElem?_eq_getElem hi⟩
theorem border_finite (m : ℕ) : (A.h.border ((A.C Θ hΘ).pos m)).Finite :=
  Q.G.vertexSet_finite.subset (A.h.border_subset _
    ⟨(A.C Θ hΘ).mem_N m, cuff_subset_bd hΘ ((A.C Θ hΘ).mem_cuff m)⟩)
theorem pair_finite (m : ℕ) : (A.M ((A.C Θ hΘ).cell m)).verts.Finite :=
  isPairing_verts_finite (A.border_finite hΘ m) (A.border_finite hΘ (m + 1))
    ((A.labelled Θ hΘ).pair m)
theorem eq_of_linked_left {m : ℕ} {x y : α} (hl : Linked (A.M ((A.C Θ hΘ).cell m)) x y)
    (hx : x ∈ A.h.border ((A.C Θ hΘ).pos (m + 1)))
    (hy : y ∈ A.h.border ((A.C Θ hΘ).pos (m + 1))) : y = x := by
  have hp := (A.labelled Θ hΘ).pair m
  have hv : x ∈ (A.M ((A.C Θ hΘ).cell m)).verts := by
    rw [hp.verts_eq]
    exact Or.inl (Or.inr hx)
  obtain ⟨z, -, -, hu⟩ := hp.existsUnique (A.pair_finite hΘ m) hv
  rw [hu y (Or.inl hy) hl, hu x (Or.inl hx) (Or.inl rfl)]
theorem eq_of_linked_right {m : ℕ} {x y : α} (hl : Linked (A.M ((A.C Θ hΘ).cell m)) x y)
    (hx : x ∈ A.h.border ((A.C Θ hΘ).pos m)) (hy : y ∈ A.h.border ((A.C Θ hΘ).pos m)) : x = y := by
  have hp := ((A.labelled Θ hΘ).pair m).symm
  have hv : y ∈ (A.M ((A.C Θ hΘ).cell m)).verts := by
    rw [hp.verts_eq]
    exact Or.inl (Or.inr hy)
  obtain ⟨z, -, -, hu⟩ := hp.existsUnique (A.pair_finite hΘ m) hv
  rw [hu x (Or.inl hx) hl.symm, hu y (Or.inl hy) (Or.inl rfl)]
theorem link_of_ne {m : ℕ} (hm : (A.C Θ hΘ).cell m ≠ (A.C Θ hΘ).cell ((A.C Θ hΘ).k - 1)) {i : ℕ}
    {x y : α} (hx : (A.π ((A.C Θ hΘ).pos m))[i]? = some x)
    (hy : (A.π ((A.C Θ hΘ).pos (m + 1)))[i]? = some y) :
    Linked (A.M ((A.C Θ hΘ).cell m)) x y := by
  set C := A.C Θ hΘ
  have hk := C.k_pos
  have hlt : m % C.k + 1 < C.k := by
    have h₁ := Nat.mod_lt m hk
    by_contra hc
    have h₂ : m % C.k = C.k - 1 := by omega
    exact hm (by rw [← C.cell_mod m, h₂])
  have h₁ : C.pos m = C.pos (m % C.k) := (C.pos_mod m).symm
  have h₂ : C.pos (m + 1) = C.pos (m % C.k + 1) := C.pos_succ_eq_of_pos_eq h₁
  rw [h₁] at hx
  rw [h₂] at hy
  rw [← C.cell_mod m]
  exact (A.labelled Θ hΘ).link _ hlt i x y hx hy
theorem interval {v : α} {a b : ℕ} (ha : v ∈ A.h.border ((A.C Θ hΘ).pos a))
    (hb : v ∈ A.h.border ((A.C Θ hΘ).pos b)) (hab : a ≤ b) (hb₂ : b ≤ a + (A.C Θ hΘ).k) :
    (∀ j, a ≤ j → j ≤ b → v ∈ A.h.border ((A.C Θ hΘ).pos j)) ∨
      ∀ j, b ≤ j → j ≤ a + (A.C Θ hΘ).k → v ∈ A.h.border ((A.C Θ hΘ).pos j) := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨j₁, h₁, h₂, h₃⟩, j₂, h₄, h₅, h₆⟩ := hc
  set C := A.C Θ hΘ
  have hmem : ∀ j, C.pos j ∈ A.Γ.N ∩ Θ := fun j ↦ ⟨C.mem_N j, C.mem_cuff j⟩
  rcases A.h.border_order Θ hΘ _ (hmem a) _ (hmem j₁) _ (hmem b) _ (hmem j₂)
    (C.inOrder h₁ h₂ h₄ h₅) ⟨ha, hb⟩ with h₇ | h₇
  · exact h₃ h₇
  · exact h₆ h₇
theorem walk_fwd (R : X.S → Prop) {v : α}
    (hs : ∀ j, v ∈ A.h.border ((A.C Θ hΘ).pos j) → v ∈ A.h.border ((A.C Θ hΘ).pos (j + 1)) →
      R ((A.C Θ hΘ).pos j) → R ((A.C Θ hΘ).pos (j + 1))) {a b : ℕ} (hab : a ≤ b)
    (hv : ∀ j, a ≤ j → j ≤ b → v ∈ A.h.border ((A.C Θ hΘ).pos j)) (hR : R ((A.C Θ hΘ).pos a)) :
    R ((A.C Θ hΘ).pos b) := by
  induction b, hab using Nat.le_induction with
  | base => exact hR
  | succ b hab ih =>
    exact hs b (hv b hab (by omega)) (hv _ (by omega) le_rfl)
      (ih fun j h₁ h₂ ↦ hv j h₁ (by omega))
theorem walk_bwd (R : X.S → Prop) {v : α}
    (hs : ∀ j, v ∈ A.h.border ((A.C Θ hΘ).pos j) → v ∈ A.h.border ((A.C Θ hΘ).pos (j + 1)) →
      R ((A.C Θ hΘ).pos (j + 1)) → R ((A.C Θ hΘ).pos j)) {a b : ℕ} (hab : a ≤ b)
    (hv : ∀ j, a ≤ j → j ≤ b → v ∈ A.h.border ((A.C Θ hΘ).pos j)) (hR : R ((A.C Θ hΘ).pos b)) :
    R ((A.C Θ hΘ).pos a) := by
  induction b, hab using Nat.le_induction with
  | base => exact hR
  | succ b hab ih =>
    exact ih (fun j h₁ h₂ ↦ hv j h₁ (by omega))
      (hs b (hv b hab (by omega)) (hv _ (by omega) le_rfl) hR)
theorem walk (R : X.S → Prop) {v : α}
    (hs₁ : ∀ j, v ∈ A.h.border ((A.C Θ hΘ).pos j) → v ∈ A.h.border ((A.C Θ hΘ).pos (j + 1)) →
      R ((A.C Θ hΘ).pos j) → R ((A.C Θ hΘ).pos (j + 1)))
    (hs₂ : ∀ j, v ∈ A.h.border ((A.C Θ hΘ).pos j) → v ∈ A.h.border ((A.C Θ hΘ).pos (j + 1)) →
      R ((A.C Θ hΘ).pos (j + 1)) → R ((A.C Θ hΘ).pos j)) {a b : ℕ}
    (ha : v ∈ A.h.border ((A.C Θ hΘ).pos a)) (hb : v ∈ A.h.border ((A.C Θ hΘ).pos b))
    (hR : R ((A.C Θ hΘ).pos a)) : R ((A.C Θ hΘ).pos b) := by
  set C := A.C Θ hΘ
  have hk := C.k_pos
  have ha' := Nat.mod_lt a hk
  have hb' := Nat.mod_lt b hk
  rw [← C.pos_mod a] at ha hR
  rw [← C.pos_mod b] at hb ⊢
  generalize a % C.k = a at ha hR ha'
  generalize b % C.k = b at hb hb' ⊢
  rcases le_total a b with hab | hab
  · have hab₂ : b ≤ a + C.k := by omega
    rcases A.interval hΘ ha hb hab hab₂ with h₁ | h₁
    · exact A.walk_fwd hΘ R hs₁ hab h₁ hR
    · refine A.walk_bwd hΘ R hs₂ hab₂ h₁ ?_
      rwa [C.pos_add]
  · have hab₂ : a ≤ b + C.k := by omega
    rcases A.interval hΘ hb ha hab hab₂ with h₁ | h₁
    · exact A.walk_bwd hΘ R hs₂ hab h₁ hR
    · have := A.walk_fwd hΘ R hs₁ hab₂ h₁ hR
      rwa [C.pos_add] at this
theorem mem_μ {c : Set X.S} (hc : c ∈ A.Γ.C) (hb : Painting.IsBorder c) {n : X.S} (hn : n ∈ tilde c)
    {x : α} (hx : x ∈ A.h.border n) : x ∈ Q.μ (A.h.cell c) := by
  have hd : A.h.cell c ∈ Q.dom := by
    rw [A.dom_eq]
    exact A.h.cell_bijOn.mapsTo hc
  have h₁ : x ∈ {v | v ∈ Q.μ (A.h.cell c)} := by
    rw [Q.μ_set _ hd]
    refine (A.h.ends_border c hc hb).symm ▸ Or.inr ?_
    exact Set.mem_biUnion hn hx
  exact h₁
theorem mem_tilde_left (m : ℕ) : (A.C Θ hΘ).pos m ∈ tilde ((A.C Θ hΘ).cell m) := by
  rw [(A.C Θ hΘ).tilde_eq]
  exact Or.inl rfl
theorem mem_tilde_right (m : ℕ) : (A.C Θ hΘ).pos (m + 1) ∈ tilde ((A.C Θ hΘ).cell m) := by
  rw [(A.C Θ hΘ).tilde_eq]
  exact Or.inr rfl
theorem length_π_le {K : ℕ} (hB : A.Bounded K) (m : ℕ) : (A.π ((A.C Θ hΘ).pos m)).length ≤ K := by
  have hc := (A.C Θ hΘ).cell_mem m
  have hb := A.isBorder_cell hΘ m
  refine (length_le_of_subset ((A.labelled Θ hΘ).nodup m) fun x hx ↦ ?_).trans (hB _ hc hb)
  exact A.mem_μ hc hb (A.mem_tilde_left hΘ m) (by
    rw [← (A.labelled Θ hΘ).set_eq m]
    exact hx)
theorem mem_border_of_term (hΘ : Θ ∈ cuffs X.S) {n : X.S} (hn : n ∈ A.Γ.N ∩ Θ) {i : ℕ} {x : α}
    (h : (A.π n)[i]? = some x) : x ∈ A.h.border n := by
  obtain ⟨m, -, rfl⟩ := (A.C Θ hΘ).exists_pos n hn
  exact A.mem_of_getElem? hΘ h
end Side
end SideLemmas
structure InflationHyp {Ω : Type*} [Preorder Ω] {X : GradedSurface} {F : CuffParam X.S}
    {Q Q' : Patchwork Ω α β} (A : Side X F Q) (A' : Side X F Q') (ζn : X.S → Set X.S)
    (ζc : Set X.S → Set X.S) (K : ℕ) : Prop where
  infl : IsLinearInflation A.Γ A'.Γ ζn ζc
  ψ_le : ∀ c ∈ A.Γ.C, A.ψ K c ≤ A'.ψ K (ζc c)
  two_le : 2 ≤ K
  bounded : A.Bounded K
  bounded' : A'.Bounded K
def etaVert {Ω : Type*} {X : GradedSurface} {F : CuffParam X.S} {Q Q' : Patchwork Ω α β}
    (A : Side X F Q) (A' : Side X F Q') (ζn : X.S → Set X.S) (v : α) : Set α :=
  {v' | (∃ n ∈ A.Γ.N, A.h.node n = v ∧ ∃ n' ∈ ζn n, A'.h.node n' = v') ∨
    ∃ Θ ∈ cuffs X.S, ∃ n ∈ A.Γ.N ∩ Θ, ∃ n' ∈ ζn n ∩ Θ, ∃ i : ℕ,
      (A.π n)[i]? = some v ∧ (A'.π n')[i]? = some v'}
section Main
variable {Ω : Type*} [Preorder Ω] {X : GradedSurface} {F : CuffParam X.S} {Q Q' : Patchwork Ω α β}
  {A : Side X F Q} {A' : Side X F Q'} {ζn : X.S → Set X.S} {ζc : Set X.S → Set X.S} {K : ℕ}
  (H : InflationHyp A A' ζn ζc K)
namespace InflationHyp
include H
theorem exists_lift' {Θ : Set X.S} (hΘ : Θ ∈ cuffs X.S) :
    ∃ L : ℕ → ℕ, L 0 = 0 ∧ Monotone L ∧
      (∀ m', (A'.C Θ hΘ).pos m' ∈ ζn ((A.C Θ hΘ).pos (L m'))) ∧
      (∀ m', (L (m' + 1) = L m' ∧ (A'.C Θ hΘ).cell m' ∉ ζc '' A.Γ.C) ∨
        (L (m' + 1) = L m' + 1 ∧ ζc ((A.C Θ hΘ).cell (L m')) = (A'.C Θ hΘ).cell m')) ∧
      (∀ m' < (A'.C Θ hΘ).k, L m' < (A.C Θ hΘ).k) ∧
      (∀ l < (A.C Θ hΘ).k, ∃ m' < (A'.C Θ hΘ).k, L m' = l) :=
  exists_lift H.infl hΘ _ _ (cut_image A A' H.infl H.ψ_le hΘ)
theorem cell_ne_cut {Θ : Set X.S} (hΘ : Θ ∈ cuffs X.S) {j : ℕ}
    (hj : (A'.C Θ hΘ).cell j ∉ ζc '' A.Γ.C) :
    (A'.C Θ hΘ).cell j ≠ (A'.C Θ hΘ).cell ((A'.C Θ hΘ).k - 1) := fun heq ↦
  hj ⟨_, (A.C Θ hΘ).cell_mem _, (cut_image A A' H.infl H.ψ_le hΘ).trans heq.symm⟩
theorem transfer_fwd {Θ : Set X.S} (hΘ : Θ ∈ cuffs X.S) {m m' : ℕ}
    (h : ζc ((A.C Θ hΘ).cell m) = (A'.C Θ hΘ).cell m') {i j : ℕ} {x : α}
    (h₁ : (A.π ((A.C Θ hΘ).pos m))[i]? = some x)
    (h₂ : (A.π ((A.C Θ hΘ).pos (m + 1)))[j]? = some x) :
    ∃ x', (A'.π ((A'.C Θ hΘ).pos m'))[i]? = some x' ∧
      (A'.π ((A'.C Θ hΘ).pos (m' + 1)))[j]? = some x' := by
  have ha := aligned_cell A A' H.infl H.ψ_le H.two_le H.bounded H.bounded' hΘ h
  have hc := (A.C Θ hΘ).cell_mem m
  have hb := A.isBorder_cell hΘ m
  refine term_of_code (H.bounded _ hc hb) ha.code₁ ha.code₂ (A.length_π_le hΘ H.bounded m)
    (A.length_π_le hΘ H.bounded (m + 1)) ?_ h₁ h₂
  exact A.mem_μ hc hb (A.mem_tilde_left hΘ m) (A.mem_of_getElem? hΘ h₁)
theorem transfer_bwd {Θ : Set X.S} (hΘ : Θ ∈ cuffs X.S) {m m' : ℕ}
    (h : ζc ((A.C Θ hΘ).cell m) = (A'.C Θ hΘ).cell m') {i j : ℕ} {x : α}
    (h₁ : (A'.π ((A'.C Θ hΘ).pos m'))[i]? = some x)
    (h₂ : (A'.π ((A'.C Θ hΘ).pos (m' + 1)))[j]? = some x) :
    ∃ x', (A.π ((A.C Θ hΘ).pos m))[i]? = some x' ∧
      (A.π ((A.C Θ hΘ).pos (m + 1)))[j]? = some x' := by
  have ha := aligned_cell A A' H.infl H.ψ_le H.two_le H.bounded H.bounded' hΘ h
  have hc := (A'.C Θ hΘ).cell_mem m'
  have hb := A'.isBorder_cell hΘ m'
  refine term_of_code (H.bounded' _ hc hb) ha.code₁.symm ha.code₂.symm
    (A'.length_π_le hΘ H.bounded' m') (A'.length_π_le hΘ H.bounded' (m' + 1)) ?_ h₁ h₂
  exact A'.mem_μ hc hb (A'.mem_tilde_left hΘ m') (A'.mem_of_getElem? hΘ h₁)
theorem pos_eq_of_mem' {Θ : Set X.S} (hΘ : Θ ∈ cuffs X.S) {n : X.S} (hn : n ∈ A.Γ.N) {l : ℕ}
    {n' : X.S} (h₁ : n' ∈ ζn n) (h₂ : n' ∈ ζn ((A.C Θ hΘ).pos l)) : n = (A.C Θ hΘ).pos l := by
  by_contra hne
  exact Set.disjoint_left.mp (H.infl.node_disjoint _ hn _ ((A.C Θ hΘ).mem_N l) hne) h₁ h₂
theorem claim_3 {Θ : Set X.S} (hΘ : Θ ∈ cuffs X.S) {n₁ n₂ n₁' n₂' : X.S} (hn₁ : n₁ ∈ A.Γ.N)
    (hn₂ : n₂ ∈ A.Γ.N) (h₁ : n₁' ∈ ζn n₁ ∩ Θ) (h₂ : n₂' ∈ ζn n₂ ∩ Θ) {i j : ℕ} {v v' : α}
    (hv : (A.π n₁)[i]? = some v) (hv' : (A'.π n₁')[i]? = some v') (hj : (A'.π n₂')[j]? = some v') :
    (A.π n₂)[j]? = some v := by
  obtain ⟨L, -, -, hpos, hstep, -, -⟩ := H.exists_lift' hΘ
  set C := A.C Θ hΘ
  set C' := A'.C Θ hΘ
  let R : X.S → Prop := fun n' ↦ ∃ n ∈ A.Γ.N, n' ∈ ζn n ∧ ∃ i : ℕ, (A'.π n')[i]? = some v' ∧
    (A.π n)[i]? = some v
  obtain ⟨a, -, rfl⟩ := C'.exists_pos n₁' ⟨H.infl.node_subset _ hn₁ h₁.1, h₁.2⟩
  obtain ⟨b, -, rfl⟩ := C'.exists_pos n₂' ⟨H.infl.node_subset _ hn₂ h₂.1, h₂.2⟩
  change (A'.π (C'.pos a))[i]? = some v' at hv'
  change (A'.π (C'.pos b))[j]? = some v' at hj
  have hR : R (C'.pos b) := by
    refine A'.walk hΘ R (a := a) ?_ ?_ (A'.mem_of_getElem? hΘ hv') (A'.mem_of_getElem? hΘ hj)
      ⟨n₁, hn₁, h₁.1, i, hv', hv⟩
    · rintro k hk₁ hk₂ ⟨n, hn, hkn, i₀, hi₀, hi₀'⟩
      obtain rfl := H.pos_eq_of_mem' hΘ hn hkn (hpos k)
      rcases hstep k with ⟨hL, hni⟩ | ⟨hL, hz⟩
      · obtain ⟨y, hy⟩ := A'.exists_term hΘ (m' := k + 1) hi₀
        have hl := A'.link_of_ne hΘ (H.cell_ne_cut hΘ hni) hi₀ hy
        obtain rfl := A'.eq_of_linked_left hΘ hl hk₂ (A'.mem_of_getElem? hΘ hy)
        exact ⟨_, hn, hL ▸ hpos (k + 1), i₀, hy, hi₀'⟩
      · obtain ⟨i₂, hi₂⟩ := A'.exists_getElem? hΘ hk₂
        obtain ⟨x, hx₁, hx₂⟩ := H.transfer_bwd hΘ hz hi₀ hi₂
        obtain rfl : x = v := by
          rw [hi₀'] at hx₁
          exact (Option.some.inj hx₁).symm
        exact ⟨_, C.mem_N _, hL ▸ hpos (k + 1), i₂, hi₂, hx₂⟩
    · rintro k hk₁ hk₂ ⟨n, hn, hkn, i₀, hi₀, hi₀'⟩
      obtain rfl := H.pos_eq_of_mem' hΘ hn hkn (hpos (k + 1))
      rcases hstep k with ⟨hL, hni⟩ | ⟨hL, hz⟩
      · obtain ⟨y, hy⟩ := A'.exists_term hΘ (m' := k) hi₀
        have hl := A'.link_of_ne hΘ (H.cell_ne_cut hΘ hni) hy hi₀
        have heq := A'.eq_of_linked_right hΘ hl (A'.mem_of_getElem? hΘ hy) hk₁
        subst heq
        exact ⟨_, hn, hL.symm ▸ hpos k, i₀, hy, hi₀'⟩
      · obtain ⟨i₂, hi₂⟩ := A'.exists_getElem? hΘ hk₁
        obtain ⟨x, hx₁, hx₂⟩ := H.transfer_bwd hΘ hz hi₂ hi₀
        obtain rfl : x = v := by
          rw [hL, hx₂] at hi₀'
          exact Option.some.inj hi₀'
        exact ⟨_, C.mem_N _, hpos k, i₂, hi₂, hx₁⟩
  obtain ⟨n, hn, hkn, i₀, hi₀, hi₀'⟩ := hR
  obtain rfl := (H.pos_eq_of_mem' (Θ := Θ) hΘ hn hkn (hpos b)).trans
    (H.pos_eq_of_mem' hΘ hn₂ h₂.1 (hpos b)).symm
  obtain rfl := eq_of_getElem?_eq ((A'.labelled Θ hΘ).nodup b) hi₀ hj
  exact hi₀'
theorem claim_2 {v : α} (hv : v ∈ Q.G.vertexSet) : (etaVert A A' ζn v).Nonempty := by
  have hvs := hv
  rw [show Q.G.vertexSet = _ from A.h.vertexSet_eq] at hvs
  rcases hvs with ⟨n, hn, rfl⟩ | hvs
  · obtain ⟨n', hn'⟩ := H.infl.node_nonempty n hn
    exact ⟨_, Or.inl ⟨n, hn, rfl, n', hn', rfl⟩⟩
  · simp only [mem_iUnion, exists_prop] at hvs
    obtain ⟨n, ⟨hnN, hnb⟩, hvn⟩ := hvs
    obtain ⟨Θ, hΘ, hnΘ⟩ : ∃ Θ ∈ cuffs X.S, n ∈ Θ :=
      ⟨_, ⟨n, hnb, rfl⟩, mem_connectedComponentIn hnb⟩
    obtain ⟨L, -, -, hpos, -, -, hsurj⟩ := H.exists_lift' hΘ
    obtain ⟨a, ha, rfl⟩ := (A.C Θ hΘ).exists_pos n ⟨hnN, hnΘ⟩
    obtain ⟨m', -, hm'⟩ := hsurj a ha
    obtain ⟨i, hi⟩ := A.exists_getElem? hΘ hvn
    have hlen : i < (A'.π ((A'.C Θ hΘ).pos m')).length := by
      rw [(A'.labelled Θ hΘ).length_eq, ← (A.labelled Θ hΘ).length_eq a]
      exact (List.getElem?_eq_some_iff.mp hi).1
    exact ⟨_, Or.inr ⟨Θ, hΘ, _, ⟨hnN, hnΘ⟩, (A'.C Θ hΘ).pos m', ⟨hm' ▸ hpos m',
      (A'.C Θ hΘ).mem_cuff m'⟩, i, hi, List.getElem?_eq_getElem hlen⟩⟩
theorem eta_subset (v : α) : etaVert A A' ζn v ⊆ Q'.G.vertexSet := by
  rintro v' (⟨n, hn, -, n', hn', rfl⟩ | ⟨Θ, hΘ, n, hn, n', hn', i, -, hi⟩)
  · exact A'.h.node_mem _ (H.infl.node_subset _ hn hn')
  · have hN' : n' ∈ A'.Γ.N ∩ Θ := ⟨H.infl.node_subset _ hn.1 hn'.1, hn'.2⟩
    exact A'.h.border_subset _ ⟨hN'.1, cuff_subset_bd hΘ hN'.2⟩ (A'.mem_border_of_term hΘ hN' hi)
theorem claim_4 {v₁ v₂ : α} (hne : v₁ ≠ v₂) :
    Disjoint (etaVert A A' ζn v₁) (etaVert A A' ζn v₂) := by
  have hnodes : ∀ {a : α} {n n' : X.S} {Θ : Set X.S}, Θ ∈ cuffs X.S → n ∈ A'.Γ.N ∩ Θ → n' ∈ A'.Γ.N →
      A'.h.node n' = a → ∀ i : ℕ, (A'.π n)[i]? = some a → False := by
    intro a n n' Θ hΘ hn hn' hna i hi
    have h₁ := A'.mem_border_of_term hΘ hn hi
    exact Set.disjoint_left.mp (A'.h.border_disjoint _ ⟨hn.1, cuff_subset_bd hΘ hn.2⟩) h₁
      ⟨n', hn', hna⟩
  rw [Set.disjoint_left]
  rintro a (⟨n₁, h₁, rfl, n₁', h₃, h₄⟩ | ⟨Θ₁, hΘ₁, n₁, h₁, n₁', h₃, i, h₅, h₆⟩)
    (⟨n₂, h₁', hv, n₂', h₃', h₄'⟩ | ⟨Θ₂, hΘ₂, n₂, h₁', n₂', h₃', j, h₅', h₆'⟩)
  · have hN₁ := H.infl.node_subset _ h₁ h₃
    have hN₂ := H.infl.node_subset _ h₁' h₃'
    have heq : n₁' = n₂' := A'.h.node_injOn hN₁ hN₂ (h₄.trans h₄'.symm)
    subst heq
    have hnn : n₁ = n₂ := by
      by_contra hc
      exact Set.disjoint_left.mp (H.infl.node_disjoint _ h₁ _ h₁' hc) h₃ h₃'
    exact hne (by rw [hnn, hv])
  · exact hnodes hΘ₂ ⟨H.infl.node_subset _ h₁'.1 h₃'.1, h₃'.2⟩ (H.infl.node_subset _ h₁ h₃) h₄ j h₆'
  · exact hnodes hΘ₁ ⟨H.infl.node_subset _ h₁.1 h₃.1, h₃.2⟩ (H.infl.node_subset _ h₁' h₃') h₄' i h₆
  · have hN₁ : n₁' ∈ A'.Γ.N ∩ Θ₁ := ⟨H.infl.node_subset _ h₁.1 h₃.1, h₃.2⟩
    have hN₂ : n₂' ∈ A'.Γ.N ∩ Θ₂ := ⟨H.infl.node_subset _ h₁'.1 h₃'.1, h₃'.2⟩
    have hm₁ := A'.mem_border_of_term hΘ₁ hN₁ h₆
    have hm₂ := A'.mem_border_of_term hΘ₂ hN₂ h₆'
    by_cases hΘ : Θ₁ = Θ₂
    · subst hΘ
      have := H.claim_3 hΘ₁ h₁.1 h₁'.1 h₃ h₃' h₅ h₆ h₆'
      rw [h₅'] at this
      exact hne (Option.some.inj this).symm
    · exact Set.disjoint_left.mp (A'.h.border_cuffs _ hΘ₁ _ hΘ₂ hΘ _ hN₁ _ hN₂) hm₁ hm₂
end InflationHyp
end Main
end GraphMinor.GM20
end
section
namespace GraphMinor.GM20
open Set Topology GraphMinor.Surface GraphMinor.GM04 GraphMinor.GM18
universe u v
variable {α : Type u} {β : Type v}
theorem marchMap_mem_of_isFree {α' : Type*} {μ : List α} {μ' : List α'} {Δ : Patch α} {Δ' : Patch α'}
    (hnd : μ.Nodup) (hnd' : μ'.Nodup) (hlen : μ.length = μ'.length) (hV : Δ.verts = {x | x ∈ μ})
    (hV' : Δ'.verts = {x | x ∈ μ'}) (hfree : Δ'.IsFree) {δ : (⊤ : SimpleGraph α).Subgraph}
    (hδ : δ ∈ Δ) : marchMapSubgraph μ μ' δ ∈ Δ' := by
  have hverts := Δ.verts_eq δ hδ
  have huniq₁ : ∀ {x y y'}, MarchCorresponds μ μ' x y → MarchCorresponds μ μ' x y' → y = y' :=
    fun h₁ h₂ ↦ marchCorresponds_unique_right hnd h₁ h₂
  have huniq₂ : ∀ {x x' y}, MarchCorresponds μ μ' x y → MarchCorresponds μ μ' x' y → x = x' :=
    fun h₁ h₂ ↦ marchCorresponds_unique_left hnd' h₁ h₂
  have hset : (marchMapSubgraph μ μ' δ).verts = Δ'.verts := by
    rw [hV']
    ext y
    constructor
    · rintro ⟨x, -, p, -, h₂, -, rfl⟩
      exact List.getElem_mem h₂
    · intro hy
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      have hi' : i < μ.length := hlen ▸ hi
      refine ⟨μ[i], ?_, i, hi', hi, rfl, rfl⟩
      rw [hverts, hV]
      exact List.getElem_mem hi'
  refine hfree _ ?_ hset
  have hg := isGrouping_iff.mp (Δ.isGrouping δ hδ)
  refine isGrouping_iff.mpr ⟨hset.le, ?_⟩
  rintro a b c hac ⟨-, x₁, x₂, h₁, h₂, h₃⟩ ⟨-, x₃, x₄, h₄, h₅, h₆⟩
  obtain rfl := huniq₂ h₂ h₄
  have hne : x₁ ≠ x₄ := fun heq ↦ hac (huniq₁ h₁ (heq ▸ h₅))
  exact ⟨hac, x₁, x₄, h₁, h₅, hg.2 _ _ _ hne h₃ h₆⟩
section Main
variable {Ω : Type*} [Preorder Ω] {X : GradedSurface} {F : CuffParam X.S} {Q Q' : Patchwork Ω α β}
  {A : Side X F Q} {A' : Side X F Q'} {ζn : X.S → Set X.S} {ζc : Set X.S → Set X.S} {K : ℕ}
  (H : InflationHyp A A' ζn ζc K)
open Classical in
noncomputable def etaEdge (A : Side X F Q) (A' : Side X F Q') (ζc : Set X.S → Set X.S) (e : β) : β :=
  A'.h.cell (ζc (Function.invFunOn A.h.cell A.Γ.C e))
theorem etaEdge_cell {c : Set X.S} (hc : c ∈ A.Γ.C) :
    etaEdge A A' ζc (A.h.cell c) = A'.h.cell (ζc c) := by
  have h₁ : Function.invFunOn A.h.cell A.Γ.C (A.h.cell c) = c :=
    A.h.cell_bijOn.injOn (Function.invFunOn_mem ⟨c, hc, rfl⟩) hc
      (Function.invFunOn_eq ⟨c, hc, rfl⟩)
  simp only [etaEdge, h₁]
theorem Side.length_γ {Γ : Painting X.S} {c : Set X.S} (hc : c ∈ Γ.C) :
    (Γ.γ c).length = (tilde c).ncard := by
  classical
  rw [← Γ.γ_set c hc]
  have h₁ : {n | n ∈ Γ.γ c} = ↑(Γ.γ c).toFinset := by
    ext x
    simp
  rw [h₁, Set.ncard_coe_finset, List.toFinset_card_of_nodup (Γ.γ_nodup c hc)]
namespace InflationHyp
include H
theorem length_γ_image {c : Set X.S} (hc : c ∈ A.Γ.C) :
    (A.Γ.γ c).length = (A'.Γ.γ (ζc c)).length := by
  rw [Side.length_γ hc, Side.length_γ (H.infl.cell_mem c hc), H.infl.cell_size c hc]
theorem isBorder_image {c : Set X.S} (hc : c ∈ A.Γ.C) :
    Painting.IsBorder (ζc c) ↔ Painting.IsBorder c := Painting.isBorder_image H.infl hc
theorem border_cell_facts {Θ : Set X.S} (hΘ : Θ ∈ cuffs X.S) (m : ℕ) :
    ∃ m', ζc ((A.C Θ hΘ).cell m) = (A'.C Θ hΘ).cell m' ∧
      (A'.C Θ hΘ).pos m' ∈ ζn ((A.C Θ hΘ).pos m) ∧
      (A'.C Θ hΘ).pos (m' + 1) ∈ ζn ((A.C Θ hΘ).pos (m + 1)) := by
  have hc := (A.C Θ hΘ).cell_mem m
  obtain ⟨m', -, hm'⟩ := (A'.C Θ hΘ).exists_cell _ (H.infl.cell_mem _ hc)
    ((H.infl.borders_iff _ hc Θ hΘ).mp ((A.C Θ hΘ).meets m))
  obtain ⟨h₁, h₂⟩ := image_cell H.infl hΘ _ _ hm'.symm
  exact ⟨m', hm'.symm, h₁, h₂⟩
theorem μ_mem_internal {c : Set X.S} (hc : c ∈ A.Γ.C) (hb : ¬ Painting.IsBorder c) (i : ℕ)
    (hi : i < (Q.μ (A.h.cell c)).length) (hi' : i < (Q'.μ (A'.h.cell (ζc c))).length) :
    (Q'.μ (A'.h.cell (ζc c)))[i] ∈ etaVert A A' ζn (Q.μ (A.h.cell c))[i] := by
  have hc' := H.infl.cell_mem c hc
  have hb' : ¬ Painting.IsBorder (ζc c) := fun h₁ ↦ hb ((H.isBorder_image hc).mp h₁)
  have hμ := A.μ_internal c hc hb
  have hμ' := A'.μ_internal _ hc' hb'
  have hlen : i < (A.Γ.γ c).length := by
    rw [hμ] at hi
    simpa using hi
  have hlen' : i < (A'.Γ.γ (ζc c)).length := by
    rw [hμ'] at hi'
    simpa using hi'
  have hn : (A.Γ.γ c)[i] ∈ A.Γ.N := by
    have h₁ : (A.Γ.γ c)[i] ∈ {n | n ∈ A.Γ.γ c} := List.getElem_mem hlen
    rw [A.Γ.γ_set c hc] at h₁
    exact tilde_subset_N A.Γ hc h₁
  refine Or.inl ⟨_, hn, ?_, _, (H.infl.nodes _ hn c hc i hlen hlen').mp rfl, ?_⟩
  · simp only [hμ, List.getElem_map]
  · simp only [hμ', List.getElem_map]
theorem μ_mem_border {c : Set X.S} (hc : c ∈ A.Γ.C) (hb : Painting.IsBorder c) (i : ℕ)
    (hi : i < (Q.μ (A.h.cell c)).length) (hi' : i < (Q'.μ (A'.h.cell (ζc c))).length) :
    (Q'.μ (A'.h.cell (ζc c)))[i] ∈ etaVert A A' ζn (Q.μ (A.h.cell c))[i] := by
  obtain ⟨Θ, hΘ, hcΘ⟩ := exists_cuff_of_isBorder hb
  obtain ⟨m, -, rfl⟩ := (A.C Θ hΘ).exists_cell c hc hcΘ
  obtain ⟨m', hm', h₁, h₂⟩ := H.border_cell_facts hΘ m
  have ha := aligned_cell A A' H.infl H.ψ_le H.two_le H.bounded H.bounded' hΘ hm'
  revert hi'
  rw [hm']
  intro hi'
  set r := Q.μ (A.h.cell ((A.C Θ hΘ).cell m))
  set r' := Q'.μ (A'.h.cell ((A'.C Θ hΘ).cell m'))
  have hbk := H.bounded _ hc hb
  have hq : i < K := hi.trans_le hbk
  have hri : r[(⟨i, hq⟩ : Fin K).1]? = some r[i] := List.getElem?_eq_getElem hi
  have hri' : r'[(⟨i, hq⟩ : Fin K).1]? = some r'[i] := List.getElem?_eq_getElem hi'
  have hd : A.h.cell ((A.C Θ hΘ).cell m) ∈ Q.dom := by
    rw [A.dom_eq]
    exact A.h.cell_bijOn.mapsTo hc
  have hvs : r[i] ∈ Q.G.ends (A.h.cell ((A.C Θ hΘ).cell m)) := by
    rw [← Q.μ_set _ hd]
    exact List.getElem_mem hi
  rw [show Q.G.ends (A.h.cell ((A.C Θ hΘ).cell m)) = _ from A.h.ends_border _ hc hb,
    (A.C Θ hΘ).tilde_eq] at hvs
  have hN₁ := (A.C Θ hΘ).mem_N m
  have hN₂ := (A.C Θ hΘ).mem_N (m + 1)
  have hΘ₁ := (A.C Θ hΘ).mem_cuff m
  have hΘ₂ := (A.C Θ hΘ).mem_cuff (m + 1)
  have hlab : ∀ {n n' : X.S} {code : Prop} (_ : n ∈ A.Γ.N ∩ Θ) (_ : n' ∈ ζn n ∩ Θ)
      (_ : marchCode K r (A.π n) = marchCode K r' (A'.π n')) (_ : (A.π n).length ≤ K)
      (_ : r[i] ∈ A.h.border n) (_ : code), r'[i] ∈ etaVert A A' ζn r[i] := by
    intro n n' code hn hn' hcd hlen hmem _
    obtain ⟨a, -, rfl⟩ := (A.C Θ hΘ).exists_pos n hn
    change r[i] ∈ A.h.border ((A.C Θ hΘ).pos a) at hmem
    obtain ⟨j, hj⟩ := A.exists_getElem? hΘ hmem
    obtain ⟨y, hy, hy'⟩ := marchCode_forward hcd hlen hj hri
    have : r'[i] = y := by
      rw [hri'] at hy'
      exact Option.some.inj hy'
    rw [this]
    exact Or.inr ⟨Θ, hΘ, _, hn, n', hn', j, hj, hy⟩
  rcases hvs with ⟨n, hn, hnv⟩ | hvs
  · rcases hn with rfl | rfl
    · have heq : r[i] = A.h.node ((A.C Θ hΘ).pos m) := hnv.symm
      have h₃ := ha.node₁ ⟨i, hq⟩ (by rw [hri, heq])
      rw [hri'] at h₃
      exact Or.inl ⟨_, hN₁, hnv, _, h₁, (Option.some.inj h₃).symm⟩
    · have heq : r[i] = A.h.node ((A.C Θ hΘ).pos (m + 1)) := hnv.symm
      have h₃ := ha.node₂ ⟨i, hq⟩ (by rw [hri, heq])
      rw [hri'] at h₃
      exact Or.inl ⟨_, hN₂, hnv, _, h₂, (Option.some.inj h₃).symm⟩
  · simp only [mem_iUnion, exists_prop] at hvs
    obtain ⟨n, hn, hvn⟩ := hvs
    rcases hn with rfl | rfl
    · exact hlab (code := True) ⟨hN₁, hΘ₁⟩ ⟨h₁, (A'.C Θ hΘ).mem_cuff m'⟩ ha.code₁
        (A.length_π_le hΘ H.bounded m) hvn trivial
    · exact hlab (code := True) ⟨hN₂, hΘ₂⟩ ⟨h₂, (A'.C Θ hΘ).mem_cuff (m' + 1)⟩ ha.code₂
        (A.length_π_le hΘ H.bounded (m + 1)) hvn trivial
theorem isExpansion : IsExpansion Q Q' (etaVert A A' ζn) (etaEdge A A' ζc) := by
  have hdom : ∀ {c}, c ∈ A.Γ.C → A.h.cell c ∈ Q.dom := fun hc ↦ by
    rw [A.dom_eq]
    exact A.h.cell_bijOn.mapsTo hc
  have hdom' : ∀ {c}, c ∈ A'.Γ.C → A'.h.cell c ∈ Q'.dom := fun hc ↦ by
    rw [A'.dom_eq]
    exact A'.h.cell_bijOn.mapsTo hc
  have hsurj : ∀ {e}, e ∈ Q.G.edgeSet → ∃ c ∈ A.Γ.C, A.h.cell c = e := fun he ↦
    A.h.cell_bijOn.surjOn he
  have hsurjd : ∀ {e}, e ∈ Q.dom → ∃ c ∈ A.Γ.C, A.h.cell c = e := fun he ↦ by
    rw [A.dom_eq] at he
    exact hsurj he
  have hlength : ∀ c ∈ A.Γ.C, (Q.μ (A.h.cell c)).length = (Q'.μ (A'.h.cell (ζc c))).length := by
    intro c hc
    have hc' := H.infl.cell_mem c hc
    by_cases hb : Painting.IsBorder c
    · obtain ⟨Θ, hΘ, hcΘ⟩ := exists_cuff_of_isBorder hb
      obtain ⟨m, -, rfl⟩ := (A.C Θ hΘ).exists_cell c hc hcΘ
      obtain ⟨m', hm', -, -⟩ := H.border_cell_facts hΘ m
      rw [hm']
      exact (aligned_cell A A' H.infl H.ψ_le H.two_le H.bounded H.bounded' hΘ hm').length_eq
    · have hb' : ¬ Painting.IsBorder (ζc c) := fun h₁ ↦ hb ((H.isBorder_image hc).mp h₁)
      rw [A.μ_internal c hc hb, A'.μ_internal _ hc' hb', List.length_map, List.length_map]
      exact H.length_γ_image hc
  refine ⟨fun v hv ↦ H.claim_2 hv, fun v _ ↦ H.eta_subset v, fun e he ↦ ?_,
    fun v₁ _ v₂ _ hne ↦ H.claim_4 hne, ?_, fun e he ↦ ?_, fun e he hnd ↦ ?_, fun e he ↦ ?_,
    fun e he i hi hi' ↦ ?_, ?_, ?_, fun e he ↦ ?_, fun e he ↦ ?_⟩
  · obtain ⟨c, hc, rfl⟩ := hsurj he
    rw [etaEdge_cell hc]
    exact A'.h.cell_bijOn.mapsTo (H.infl.cell_mem c hc)
  · intro e₁ he₁ e₂ he₂ heq
    obtain ⟨c₁, hc₁, rfl⟩ := hsurj he₁
    obtain ⟨c₂, hc₂, rfl⟩ := hsurj he₂
    rw [etaEdge_cell hc₁, etaEdge_cell hc₂] at heq
    exact congrArg _ (H.infl.cell_injOn hc₁ hc₂ (A'.h.cell_bijOn.injOn (H.infl.cell_mem _ hc₁)
      (H.infl.cell_mem _ hc₂) heq))
  · obtain ⟨c, hc, rfl⟩ := hsurj he
    rw [etaEdge_cell hc]
    exact ⟨fun _ ↦ hdom' (H.infl.cell_mem c hc), fun _ ↦ hdom hc⟩
  · exact absurd (by rw [A.dom_eq]; exact he) hnd
  · obtain ⟨c, hc, rfl⟩ := hsurjd he
    rw [etaEdge_cell hc]
    exact hlength c hc
  · obtain ⟨c, hc, rfl⟩ := hsurjd he
    revert hi'
    rw [etaEdge_cell hc]
    intro hi'
    by_cases hb : Painting.IsBorder c
    · exact H.μ_mem_border hc hb i hi hi'
    · exact H.μ_mem_internal hc hb i hi hi'
  · rw [A.roots_nil, A'.roots_nil]
  · intro i hi
    rw [A.roots_nil] at hi
    exact absurd hi (Nat.not_lt_zero i)
  · obtain ⟨c, hc, rfl⟩ := hsurjd he
    rw [etaEdge_cell hc]
    have hc' := H.infl.cell_mem c hc
    have hE := A.h.cell_bijOn.mapsTo hc
    have hE' := A'.h.cell_bijOn.mapsTo hc'
    have hV : (Q.Δ (A.h.cell c)).verts = {x | x ∈ Q.μ (A.h.cell c)} := by
      rw [Q.Δ_verts _ hE, Q.μ_set _ (hdom hc)]
    have hV' : (Q'.Δ (A'.h.cell (ζc c))).verts = {x | x ∈ Q'.μ (A'.h.cell (ζc c))} := by
      rw [Q'.Δ_verts _ hE', Q'.μ_set _ (hdom' hc')]
    by_cases hb : Painting.IsBorder c
    · have hb' := (H.isBorder_image hc).mpr hb
      have hcode := code_eq_of_ψ A A' hc hb H.infl (H.ψ_le c hc)
      simp only [Side.code, Prod.mk.injEq] at hcode
      obtain ⟨-, h₀, -, -, -, hp⟩ := hcode
      exact mapsTo_of_code (H.bounded _ hc hb) (H.bounded' _ hc' hb') (A.μ_nodup hc)
        (A'.μ_nodup hc') (fun _ h ↦ h) (fun _ h ↦ h) hV hV' h₀ hp
    · have hb' : ¬ Painting.IsBorder (ζc c) := fun h₁ ↦ hb ((H.isBorder_image hc).mp h₁)
      intro δ hδ
      exact marchMap_mem_of_isFree (A.μ_nodup hc) (A'.μ_nodup hc') (hlength c hc) hV hV'
        (A'.free_internal _ hc' hb') hδ
  · obtain ⟨c, hc, rfl⟩ := hsurj he
    rw [etaEdge_cell hc]
    exact φ_le_of_ψ A A' hc H.infl (H.ψ_le c hc)
end InflationHyp
end Main
end GraphMinor.GM20
end
section
namespace GraphMinor.GM20
open Set Topology GraphMinor.Surface GraphMinor.GM04 GraphMinor.GM18
universe u v
variable {α : Type u} {β : Type v}
section Main
variable {Ω : Type*} [Preorder Ω] {X : GradedSurface} {F : CuffParam X.S} {Q Q' : Patchwork Ω α β}
  {A : Side X F Q} {A' : Side X F Q'} {ζn : X.S → Set X.S} {ζc : Set X.S → Set X.S} {K : ℕ}
def innerGrouping (A : Side X F Q) (A' : Side X F Q') (ζn : X.S → Set X.S) (c' : Set X.S) :
    (⊤ : SimpleGraph α).Subgraph where
  verts := A'.h.node '' tilde c'
  Adj x y := x ≠ y ∧ ∃ n ∈ A.Γ.N, ∃ a ∈ ζn n ∩ tilde c', ∃ b ∈ ζn n ∩ tilde c',
    x = A'.h.node a ∧ y = A'.h.node b
  adj_sub h := h.1
  edge_vert := by
    rintro x y ⟨-, n, -, a, ha, b, -, rfl, -⟩
    exact ⟨a, ha.2, rfl⟩
  symm := ⟨by
    rintro x y ⟨hne, n, hn, a, ha, b, hb, rfl, rfl⟩
    exact ⟨hne.symm, n, hn, b, hb, a, ha, rfl, rfl⟩⟩
variable (H : InflationHyp A A' ζn ζc K)
include H
theorem innerGrouping_mem {c' : Set X.S} (hc' : c' ∈ A'.Γ.C) (hb : ¬ Painting.IsBorder c') :
    innerGrouping A A' ζn c' ∈ Q'.Δ (A'.h.cell c') := by
  have hE := A'.h.cell_bijOn.mapsTo hc'
  have hV : (Q'.Δ (A'.h.cell c')).verts = A'.h.node '' tilde c' := by
    rw [Q'.Δ_verts _ hE]
    exact A'.h.ends_internal c' hc' hb
  refine A'.free_internal c' hc' hb _ ?_ hV.symm
  rw [hV]
  refine isGrouping_iff.mpr ⟨subset_rfl, ?_⟩
  rintro x y z hxz ⟨-, n, hn, a, ha, b, hb₁, rfl, rfl⟩ ⟨-, n₂, hn₂, a₂, ha₂, b₂, hb₂, h₁, rfl⟩
  have hsub := tilde_subset_N A'.Γ hc'
  have heq : b = a₂ := A'.h.node_injOn (hsub hb₁.2) (hsub ha₂.2) h₁
  subst heq
  have hnn : n = n₂ := by
    by_contra hc
    exact Set.disjoint_left.mp (H.infl.node_disjoint _ hn _ hn₂ hc) hb₁.1 ha₂.1
  subst hnn
  exact ⟨hxz, n, hn, a, ha, b₂, hb₂, rfl, rfl⟩
theorem exists_delta {c' : Set X.S} (hc' : c' ∈ A'.Γ.C) :
    ∃ δ, δ ∈ Q'.Δ (A'.h.cell c') ∧
      (¬ Painting.IsBorder c' → δ = innerGrouping A A' ζn c') ∧
      (Painting.IsBorder c' → (∀ x y, δ.Adj x y → (A'.M c').Adj x y) ∧
        (∀ x y, (A'.M c').Adj x y → x ∉ A'.h.node '' A'.Γ.N → δ.Adj x y) ∧
        ∀ a b, a ≠ b → a ∈ tilde c' → b ∈ tilde c' → δ.Adj (A'.h.node a) (A'.h.node b) ∨
          ∃ c'' ∈ A'.Γ.C, ¬ Painting.IsBorder c'' ∧ a ∈ tilde c'' ∧ b ∈ tilde c'') := by
  by_cases hb : Painting.IsBorder c'
  · obtain ⟨Θ, hΘ, hcΘ⟩ := exists_cuff_of_isBorder hb
    obtain ⟨m, -, rfl⟩ := (A'.C Θ hΘ).exists_cell c' hc' hcΘ
    have hp := (A'.labelled Θ hΘ).pair m
    have hsym : ∀ a b, a ≠ b → a ∈ tilde ((A'.C Θ hΘ).cell m) → b ∈ tilde ((A'.C Θ hΘ).cell m) →
        (a = (A'.C Θ hΘ).pos m ∧ b = (A'.C Θ hΘ).pos (m + 1)) ∨
          (a = (A'.C Θ hΘ).pos (m + 1) ∧ b = (A'.C Θ hΘ).pos m) := by
      intro a b hne ha hb
      rw [(A'.C Θ hΘ).tilde_eq] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hne
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl hne
    have hmain : ∀ u v, A'.Γ.γ ((A'.C Θ hΘ).cell m) = [u, v] →
        (u = (A'.C Θ hΘ).pos m ∧ v = (A'.C Θ hΘ).pos (m + 1)) ∨
          (u = (A'.C Θ hΘ).pos (m + 1) ∧ v = (A'.C Θ hΘ).pos m) →
        ∃ δ, δ ∈ Q'.Δ (A'.h.cell ((A'.C Θ hΘ).cell m)) ∧
        (¬ Painting.IsBorder ((A'.C Θ hΘ).cell m) → δ = innerGrouping A A' ζn ((A'.C Θ hΘ).cell m)) ∧
        (Painting.IsBorder ((A'.C Θ hΘ).cell m) → (∀ x y, δ.Adj x y → (A'.M ((A'.C Θ hΘ).cell m)).Adj x y) ∧
        (∀ x y, (A'.M ((A'.C Θ hΘ).cell m)).Adj x y → x ∉ A'.h.node '' A'.Γ.N → δ.Adj x y) ∧
        ∀ a b, a ≠ b → a ∈ tilde ((A'.C Θ hΘ).cell m) → b ∈ tilde ((A'.C Θ hΘ).cell m) →
          δ.Adj (A'.h.node a) (A'.h.node b) ∨
          ∃ c'' ∈ A'.Γ.C, ¬ Painting.IsBorder c'' ∧ a ∈ tilde c'' ∧ b ∈ tilde c'') := by
      intro u v hγ huv
      rcases A'.M_mem _ hc' hb u v hγ with h₁ | ⟨h₁, c'', hc'', hin, hu, hv⟩
      · refine ⟨_, h₁, fun h₂ ↦ absurd hb h₂, fun _ ↦ ⟨fun _ _ h ↦ h, fun _ _ h _ ↦ h, ?_⟩⟩
        intro a b hne ha hb₂
        left
        rcases hsym a b hne ha hb₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hp.adj
        · exact hp.adj.symm
      · refine ⟨_, h₁, fun h₂ ↦ absurd hb h₂, fun _ ↦ ⟨fun _ _ h ↦ h.1, fun x y h hx ↦ ⟨h, ?_⟩, ?_⟩⟩
        · intro hmem
          have h₂ : s(x, y) = s(A'.h.node u, A'.h.node v) := hmem
          have hN : ∀ {n}, n = (A'.C Θ hΘ).pos m ∨ n = (A'.C Θ hΘ).pos (m + 1) →
              A'.h.node n ∈ A'.h.node '' A'.Γ.N := by
            rintro n (rfl | rfl)
            · exact ⟨_, (A'.C Θ hΘ).mem_N _, rfl⟩
            · exact ⟨_, (A'.C Θ hΘ).mem_N _, rfl⟩
          have hu' : A'.h.node u ∈ A'.h.node '' A'.Γ.N :=
            hN (huv.elim (fun h ↦ Or.inl h.1) fun h ↦ Or.inr h.1)
          have hv' : A'.h.node v ∈ A'.h.node '' A'.Γ.N :=
            hN (huv.elim (fun h ↦ Or.inr h.2) fun h ↦ Or.inl h.2)
          rcases Sym2.eq_iff.mp h₂ with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact hx hu'
          · exact hx hv'
        · intro a b hne ha hb₂
          right
          refine ⟨c'', hc'', hin, ?_⟩
          rcases hsym a b hne ha hb₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hu, hv⟩
          · exact ⟨hv, hu⟩
          · exact ⟨hv, hu⟩
          · exact ⟨hu, hv⟩
    rcases (A'.C Θ hΘ).γ_eq m with h₁ | h₁
    · exact hmain _ _ h₁ (Or.inl ⟨rfl, rfl⟩)
    · exact hmain _ _ h₁ (Or.inr ⟨rfl, rfl⟩)
  · exact ⟨_, innerGrouping_mem H hc' hb, fun _ ↦ rfl, fun h₂ ↦ absurd h₂ hb⟩
theorem not_image_of_two_nodes {c' : Set X.S} {n a b : X.S} (hn : n ∈ A.Γ.N) (hne : a ≠ b)
    (ha : a ∈ ζn n ∩ tilde c') (hb : b ∈ ζn n ∩ tilde c') : c' ∉ ζc '' A.Γ.C := by
  rintro ⟨c, hc, rfl⟩
  have hc' := H.infl.cell_mem c hc
  have hset := A'.Γ.γ_set _ hc'
  have ha₁ : a ∈ A'.Γ.γ (ζc c) := by
    have : a ∈ {n | n ∈ A'.Γ.γ (ζc c)} := hset ▸ ha.2
    exact this
  have hb₁ : b ∈ A'.Γ.γ (ζc c) := by
    have : b ∈ {n | n ∈ A'.Γ.γ (ζc c)} := hset ▸ hb.2
    exact this
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha₁
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb₁
  have hlen := H.length_γ_image hc
  have hi' : i < (A.Γ.γ c).length := hlen ▸ hi
  have hj' : j < (A.Γ.γ c).length := hlen ▸ hj
  have h₁ := (H.infl.nodes n hn c hc i hi' hi).mpr ha.1
  have h₂ := (H.infl.nodes n hn c hc j hj' hj).mpr hb.1
  have hij : i = j := (A.Γ.γ_nodup c hc).getElem_inj_iff.mp (h₁.trans h₂.symm)
  subst hij
  exact hne rfl
def NodeEdge (A : Side X F Q) (A' : Side X F Q') (ζn : X.S → Set X.S) (x y : α) : Prop :=
  ∃ n ∈ A.Γ.N, ∃ a ∈ ζn n, ∃ b ∈ ζn n, x = A'.h.node a ∧ y = A'.h.node b
def TermEdge (A : Side X F Q) (A' : Side X F Q') (ζc : Set X.S → Set X.S) (x y : α) : Prop :=
  ∃ Θ, ∃ hΘ : Θ ∈ cuffs X.S, ∃ (j i : ℕ), (A'.C Θ hΘ).cell j ∉ ζc '' A.Γ.C ∧
    (((A'.π ((A'.C Θ hΘ).pos j))[i]? = some x ∧ (A'.π ((A'.C Θ hΘ).pos (j + 1)))[i]? = some y) ∨
      ((A'.π ((A'.C Θ hΘ).pos j))[i]? = some y ∧ (A'.π ((A'.C Θ hΘ).pos (j + 1)))[i]? = some x))
theorem adj_border {c' : Set X.S} (hc' : c' ∈ A'.Γ.C) (hb : Painting.IsBorder c')
    (hni : c' ∉ ζc '' A.Γ.C) {x y : α} (hadj : (A'.M c').Adj x y) :
    NodeEdge A A' ζn x y ∨ TermEdge A A' ζc x y := by
  obtain ⟨Θ, hΘ, hcΘ⟩ := exists_cuff_of_isBorder hb
  obtain ⟨j, -, rfl⟩ := (A'.C Θ hΘ).exists_cell c' hc' hcΘ
  have hp := (A'.labelled Θ hΘ).pair j
  have hfin := A'.pair_finite hΘ j
  have huniq := ((isPairing_iff hfin).mp hp.isPairing).2
  obtain ⟨n, hn, hsub⟩ := H.infl.border_cell _ hc' hb hni
  set C' := A'.C Θ hΘ
  have h₁ : C'.pos j ∈ ζn n := hsub (A'.mem_tilde_left hΘ j)
  have h₂ : C'.pos (j + 1) ∈ ζn n := hsub (A'.mem_tilde_right hΘ j)
  have hterm : ∀ {u w : α}, (A'.M (C'.cell j)).Adj u w → u ∈ A'.h.border (C'.pos j) →
      w ∈ A'.h.border (C'.pos (j + 1)) →
      ∃ i : ℕ, (A'.π (C'.pos j))[i]? = some u ∧ (A'.π (C'.pos (j + 1)))[i]? = some w := by
    intro u w huw hu hw
    obtain ⟨i, hi⟩ := A'.exists_getElem? hΘ hu
    obtain ⟨y₀, hy₀⟩ := A'.exists_term hΘ (m' := j + 1) hi
    have hl := A'.link_of_ne hΘ (H.cell_ne_cut hΘ hni) hi hy₀
    have hy₀m := A'.mem_of_getElem? hΘ hy₀
    have hv : u ∈ (A'.M (C'.cell j)).verts := (A'.M (C'.cell j)).edge_vert huw
    obtain ⟨z, -, -, hu₂⟩ := hp.existsUnique hfin hv
    have : y₀ = w := (hu₂ y₀ (Or.inl hy₀m) hl).trans (hu₂ w (Or.inl hw) (Or.inr huw)).symm
    subst this
    exact ⟨i, hi, hy₀⟩
  have hvx : x ∈ (A'.M (C'.cell j)).verts := (A'.M (C'.cell j)).edge_vert hadj
  have hvy : y ∈ (A'.M (C'.cell j)).verts := (A'.M (C'.cell j)).edge_vert hadj.symm
  rw [hp.verts_eq] at hvx hvy
  have hnodeL : ∀ {u w : α}, (A'.M (C'.cell j)).Adj u w →
      (u = A'.h.node (C'.pos j) ∨ u = A'.h.node (C'.pos (j + 1))) →
      (u = A'.h.node (C'.pos j) ∧ w = A'.h.node (C'.pos (j + 1))) ∨
        (u = A'.h.node (C'.pos (j + 1)) ∧ w = A'.h.node (C'.pos j)) := by
    rintro u w huw (rfl | rfl)
    · exact Or.inl ⟨rfl, huniq _ _ _ huw hp.adj⟩
    · exact Or.inr ⟨rfl, huniq _ _ _ huw hp.adj.symm⟩
  by_cases hxn : x = A'.h.node (C'.pos j) ∨ x = A'.h.node (C'.pos (j + 1))
  · left
    rcases hnodeL hadj hxn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨n, hn, _, h₁, _, h₂, rfl, rfl⟩
    · exact ⟨n, hn, _, h₂, _, h₁, rfl, rfl⟩
  by_cases hyn : y = A'.h.node (C'.pos j) ∨ y = A'.h.node (C'.pos (j + 1))
  · left
    rcases hnodeL hadj.symm hyn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨n, hn, _, h₂, _, h₁, rfl, rfl⟩
    · exact ⟨n, hn, _, h₁, _, h₂, rfl, rfl⟩
  have hxb : x ∈ A'.h.border (C'.pos j) ∪ A'.h.border (C'.pos (j + 1)) :=
    hvx.resolve_right hxn
  have hyb : y ∈ A'.h.border (C'.pos j) ∪ A'.h.border (C'.pos (j + 1)) :=
    hvy.resolve_right hyn
  right
  refine ⟨Θ, hΘ, j, ?_⟩
  rcases hxb with hx | hx
  · rcases hyb with hy | hy
    · exact absurd (A'.eq_of_linked_right hΘ (Or.inr hadj) hx hy) hadj.ne
    · obtain ⟨i, h₃, h₄⟩ := hterm hadj hx hy
      exact ⟨i, hni, Or.inl ⟨h₃, h₄⟩⟩
  · rcases hyb with hy | hy
    · obtain ⟨i, h₃, h₄⟩ := hterm hadj.symm hy hx
      exact ⟨i, hni, Or.inr ⟨h₃, h₄⟩⟩
    · exact absurd (A'.eq_of_linked_left hΘ (Or.inr hadj) hx hy).symm hadj.ne
theorem exists_realization : ∃ R : (⊤ : SimpleGraph α).Subgraph,
    (Q'.deleteEdges (etaEdge A A' ζc '' Q.G.edgeSet)).IsRealization R ∧
    (∀ x y, R.Adj x y → NodeEdge A A' ζn x y ∨ TermEdge A A' ζc x y) ∧
    (∀ n ∈ A.Γ.N, ∀ a ∈ ζn n, ∀ b ∈ ζn n, A'.Γ.sk.Adj a b → R.Adj (A'.h.node a) (A'.h.node b)) ∧
    (∀ c' ∈ A'.Γ.C, Painting.IsBorder c' → c' ∉ ζc '' A.Γ.C → ∀ x y, (A'.M c').Adj x y →
      x ∉ A'.h.node '' A'.Γ.N → R.Adj x y) := by
  classical
  choose! δ hδ₁ hδ₂ hδ₃ using fun c' (hc' : c' ∈ A'.Γ.C) ↦ exists_delta H hc'
  let g : β → (⊤ : SimpleGraph α).Subgraph := fun e ↦ δ (Function.invFunOn A'.h.cell A'.Γ.C e)
  have hg : ∀ {c'}, c' ∈ A'.Γ.C → g (A'.h.cell c') = δ c' := fun {c'} hc' ↦ by
    have h₁ : Function.invFunOn A'.h.cell A'.Γ.C (A'.h.cell c') = c' :=
      A'.h.cell_bijOn.injOn (Function.invFunOn_mem ⟨c', hc', rfl⟩) hc'
        (Function.invFunOn_eq ⟨c', hc', rfl⟩)
    simp only [g, h₁]
  have hedge : ∀ {c'}, c' ∈ A'.Γ.C → c' ∉ ζc '' A.Γ.C →
      A'.h.cell c' ∉ etaEdge A A' ζc '' Q.G.edgeSet := by
    rintro c' hc' hni ⟨e, he, heq⟩
    obtain ⟨c, hc, rfl⟩ := A.h.cell_bijOn.surjOn he
    rw [etaEdge_cell hc] at heq
    exact hni ⟨c, hc, A'.h.cell_bijOn.injOn (H.infl.cell_mem c hc) hc' heq⟩
  have hedge₂ : ∀ {e}, e ∈ Q'.G.edgeSet → e ∉ etaEdge A A' ζc '' Q.G.edgeSet →
      ∃ c' ∈ A'.Γ.C, c' ∉ ζc '' A.Γ.C ∧ A'.h.cell c' = e := by
    intro e he hne
    obtain ⟨c', hc', rfl⟩ := A'.h.cell_bijOn.surjOn he
    refine ⟨c', hc', ?_, rfl⟩
    rintro ⟨c, hc, rfl⟩
    exact hne ⟨A.h.cell c, A.h.cell_bijOn.mapsTo hc, etaEdge_cell hc⟩
  let P₀ := Q'.deleteEdges (etaEdge A A' ζc '' Q.G.edgeSet)
  refine ⟨realizationOf P₀.G.toHypergraph g, ⟨g, ?_, rfl⟩, ?_, ?_, ?_⟩
  · rintro e ⟨he, hne⟩
    obtain ⟨c', hc', -, rfl⟩ := hedge₂ he hne
    rw [hg hc']
    exact hδ₁ c' hc'
  · intro x y hadj
    obtain ⟨e, ⟨he, hne⟩, hxy⟩ := realizationOf_adj.mp hadj
    obtain ⟨c', hc', hni, rfl⟩ := hedge₂ he hne
    rw [hg hc'] at hxy
    by_cases hb : Painting.IsBorder c'
    · exact adj_border H hc' hb hni ((hδ₃ c' hc' hb).1 x y hxy)
    · rw [hδ₂ c' hc' hb] at hxy
      obtain ⟨-, n, hn, a, ha, b, hb₂, rfl, rfl⟩ := hxy
      exact Or.inl ⟨n, hn, a, ha.1, b, hb₂.1, rfl, rfl⟩
  · rintro n hn a ha b hb ⟨hne, haN, hbN, c', hc', hac, hbc⟩
    have hni := not_image_of_two_nodes H hn hne ⟨ha, hac⟩ ⟨hb, hbc⟩
    have hrel : ∀ {c}, c ∈ A'.Γ.C → ¬ Painting.IsBorder c → a ∈ tilde c → b ∈ tilde c →
        (realizationOf P₀.G.toHypergraph g).Adj (A'.h.node a) (A'.h.node b) := by
      intro c hc hbc₂ ha₂ hb₂
      have hni₂ := not_image_of_two_nodes H hn hne ⟨ha, ha₂⟩ ⟨hb, hb₂⟩
      refine realizationOf_adj.mpr ⟨A'.h.cell c, ⟨A'.h.cell_bijOn.mapsTo hc, hedge hc hni₂⟩, ?_⟩
      rw [hg hc, hδ₂ c hc hbc₂]
      exact ⟨fun heq ↦ hne (A'.h.node_injOn haN hbN heq), n, hn, a, ⟨ha, ha₂⟩, b, ⟨hb, hb₂⟩, rfl, rfl⟩
    by_cases hbc' : Painting.IsBorder c'
    · rcases (hδ₃ c' hc' hbc').2.2 a b hne hac hbc with h₁ | ⟨c'', hc'', hin, ha₂, hb₂⟩
      · refine realizationOf_adj.mpr ⟨A'.h.cell c', ⟨A'.h.cell_bijOn.mapsTo hc', hedge hc' hni⟩, ?_⟩
        rw [hg hc']
        exact h₁
      · exact hrel hc'' hin ha₂ hb₂
    · exact hrel hc' hbc' hac hbc
  · intro c' hc' hb hni x y hadj hx
    refine realizationOf_adj.mpr ⟨A'.h.cell c', ⟨A'.h.cell_bijOn.mapsTo hc', hedge hc' hni⟩, ?_⟩
    rw [hg hc']
    exact (hδ₃ c' hc' hb).2.1 x y hadj hx
end Main
end GraphMinor.GM20
end
section
namespace GraphMinor.Surface
open Set Topology Complex
universe u
def HasLogOn {T : Type u} [TopologicalSpace T] (X : Set T) (f : T → ℂ) : Prop :=
  ∃ g : T → ℂ, ContinuousOn g X ∧ ∀ x ∈ X, f x = exp (g x)
section Basic
variable {T : Type u} [TopologicalSpace T] {X Y : Set T} {f f₁ f₂ : T → ℂ}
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
theorem HasLogOn.div (h₁ : HasLogOn X f₁) (h₂ : HasLogOn X f₂) :
    HasLogOn X fun x => f₁ x / f₂ x := by
  simpa [div_eq_mul_inv] using h₁.mul h₂.inv
theorem hasLogOn_const {c : ℂ} (hc : c ≠ 0) : HasLogOn X fun _ => c :=
  ⟨fun _ => log c, continuousOn_const, fun _ _ => (exp_log hc).symm⟩
theorem hasLogOn_of_slitPlane (hf : ContinuousOn f X) (h : ∀ x ∈ X, f x ∈ slitPlane) :
    HasLogOn X f :=
  ⟨fun x => log (f x), hf.clog h, fun x hx => (exp_log (slitPlane_ne_zero (h x hx))).symm⟩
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
theorem exists_log_of_homotopy {A : Type u} [TopologicalSpace A] (H : C(unitInterval × A, ℂ))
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
variable {T : Type u} [TopologicalSpace T]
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
theorem hasLogOn_univ_of_ne_zero {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} (hf : Continuous f) (hne : ∀ x, f x ≠ 0) : HasLogOn univ f := by
  have h := hasLogOn_of_homotopy (K := (univ : Set E))
    (fun t x => f ((t : ℝ) • x) / f 0)
    (by apply Continuous.continuousOn; fun_prop)
    (fun x _ => by simp [hne 0]) (fun t x _ => div_ne_zero (hne _) (hne 0))
  have h2 := h.mul (hasLogOn_const (hne 0))
  refine h2.congr fun x _ => ?_
  simp [hne 0]
theorem hasLogOn_image {T' : Type*} [TopologicalSpace T'] [T2Space T'] {K : Set T} (hK : IsCompact K)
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
theorem inter_frontier_nonempty_of_isPreconnected {T : Type*} [TopologicalSpace T] {C U : Set T}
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
universe u
theorem hasLogOn_compl_range (α : C(unitInterval, ℂ)) :
    HasLogOn (range α)ᶜ fun z => (z - α 1) / (z - α 0) := by
  have hne : ∀ t, ∀ z ∈ (range α)ᶜ, z - α t ≠ 0 := fun t z hz h =>
    hz ⟨t, (sub_eq_zero.mp h).symm⟩
  refine hasLogOn_of_homotopy (K := (range α)ᶜ) (fun t z => (z - α t) / (z - α 0)) ?_
    (fun z hz => div_self (hne 0 z hz)) (fun t z hz => div_ne_zero (hne t z hz) (hne 0 z hz))
  apply ContinuousOn.div
  · exact continuous_snd.continuousOn.sub (α.continuous.comp continuous_fst).continuousOn
  · exact continuous_snd.continuousOn.sub continuousOn_const
  · rintro ⟨t, z⟩ ⟨-, hz⟩
    exact hne 0 z hz
theorem hasLogOn_sub_sphere {p q : ℂ} {ρ : ℝ} (hpq : ρ < ‖p - q‖) (hρ : 0 < ρ) :
    HasLogOn (sphere p ρ) fun z => z - q := by
  have hne : p - q ≠ 0 := norm_pos_iff.mp (hρ.trans hpq)
  have h : HasLogOn (sphere p ρ) fun z => (z - q) / (p - q) := by
    refine hasLogOn_of_slitPlane (by fun_prop) fun z hz => ?_
    rw [mem_sphere, dist_eq_norm] at hz
    have h1 : (z - q) / (p - q) = 1 + (z - p) / (p - q) := by field_simp; ring
    rw [h1]
    have h2 : ‖(z - p) / (p - q)‖ < 1 := by
      rw [norm_div, hz, div_lt_one (hρ.trans hpq)]
      exact hpq
    refine mem_slitPlane_iff.mpr (Or.inl ?_)
    have h3 := abs_lt.mp ((abs_re_le_norm _).trans_lt h2)
    simp only [add_re, one_re]
    linarith [h3.1]
  refine (h.mul (hasLogOn_const hne)).congr fun z _ => ?_
  field_simp
theorem not_isPreconnected_compl_union {α β : C(unitInterval, ℂ)} {p q : ℂ} (hα0 : α 0 = p) (hα1 : α 1 = q)
    (hβ0 : β 0 = p) (hβ1 : β 1 = q) (hpq : p ≠ q) (hinter : range α ∩ range β = {p, q}) :
    ¬ IsPreconnected (range α ∪ range β)ᶜ := by
  classical
  intro hconn
  have hAc : IsClosed (range α) := (isCompact_range α.continuous).isClosed
  have hBc : IsClosed (range β) := (isCompact_range β.continuous).isClosed
  obtain ⟨gA, hgA, hfA⟩ := hasLogOn_compl_range α
  obtain ⟨gB, hgB, hfB⟩ := hasLogOn_compl_range β
  simp only [hα0, hα1] at hfA
  simp only [hβ0, hβ1] at hfB
  have hbdd : Bornology.IsBounded (range α ∪ range β) :=
    (isCompact_range α.continuous).isBounded.union (isCompact_range β.continuous).isBounded
  obtain ⟨z₀, hz₀⟩ : ((range α ∪ range β)ᶜ).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hemp
    rw [hemp] at hbdd
    exact NormedSpace.unbounded_univ ℝ ℂ hbdd
  have hsplit : ∀ {z}, z ∈ (range α ∪ range β)ᶜ → z ∈ (range α)ᶜ ∧ z ∈ (range β)ᶜ := fun hz =>
    ⟨fun h => hz (Or.inl h), fun h => hz (Or.inr h)⟩
  have hratio : ∀ z ∈ (range α ∪ range β)ᶜ, exp (gA z) = exp (gB z) := fun z hz => by
    rw [← hfA z (hsplit hz).1, ← hfB z (hsplit hz).2]
  set c := gA z₀ - gB z₀ with hc
  have hexpc : exp c = 1 := by
    rw [hc, exp_sub, hratio z₀ hz₀, div_self (exp_ne_zero _)]
  have hUo : IsOpen (range α ∪ range β)ᶜ := (hAc.union hBc).isOpen_compl
  have hdiff : ∀ z ∈ (range α ∪ range β)ᶜ, gA z = gB z + c := by
    intro z hz
    have hcontA : ContinuousOn gA (range α ∪ range β)ᶜ := hgA.mono fun w hw => (hsplit hw).1
    have hcontB : ContinuousOn gB (range α ∪ range β)ᶜ := hgB.mono fun w hw => (hsplit hw).2
    have h := eq_of_exp_eq_one (g := fun w => gA w - gB w) hconn (hcontA.sub hcontB)
      (fun w hw => by simp only [exp_sub, hratio w hw]; exact div_self (exp_ne_zero _)) hz hz₀
    rw [hc]
    linear_combination h
  let L : ℂ → ℂ := fun z => if z ∈ range α then gB z + c else gA z
  set ρ := ‖p - q‖ / 2 with hρdef
  have hpqpos : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
  have hρ : 0 < ρ := by positivity
  have hρlt : ρ < ‖p - q‖ := by rw [hρdef]; linarith
  have hnotp : ∀ z ∈ sphere p ρ, z ≠ p := fun z hz h => by
    rw [mem_sphere, h, dist_self] at hz
    exact hρ.ne hz
  have hnotq : ∀ z ∈ sphere p ρ, z ≠ q := fun z hz h => by
    rw [mem_sphere, h, dist_eq_norm, norm_sub_rev] at hz
    exact hρlt.ne hz.symm
  have hLA : ∀ z ∈ (range α)ᶜ, L =ᶠ[𝓝 z] gA := fun z hz => by
    filter_upwards [hAc.isOpen_compl.mem_nhds hz] with w hw
    have hw' : w ∉ range α := hw
    simp only [L, hw', ite_false]
  have hLB : ∀ z ∈ (range β)ᶜ, L =ᶠ[𝓝 z] fun w => gB w + c := fun z hz => by
    filter_upwards [hBc.isOpen_compl.mem_nhds hz] with w hw
    by_cases h : w ∈ range α
    · simp only [L, h, ite_true]
    · simp only [L, h, ite_false]
      exact hdiff w fun h' => h'.elim h hw
  have hnotB : ∀ z ∈ sphere p ρ, z ∈ range α → z ∈ (range β)ᶜ := fun z hz hza hzb => by
    have : z ∈ ({p, q} : Set ℂ) := hinter ▸ ⟨hza, hzb⟩
    rcases this with h | h
    · exact hnotp z hz h
    · exact hnotq z hz h
  have hLcont : ContinuousOn L (sphere p ρ) := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    by_cases hza : z ∈ range α
    · have hzb := hnotB z hz hza
      exact (((hgB.continuousAt (hBc.isOpen_compl.mem_nhds hzb)).add continuousAt_const)).congr
        (hLB z hzb).symm
    · exact (hgA.continuousAt (hAc.isOpen_compl.mem_nhds hza)).congr (hLA z hza).symm
  have hlogr : HasLogOn (sphere p ρ) fun z => (z - q) / (z - p) := by
    refine ⟨L, hLcont, fun z hz => ?_⟩
    by_cases hza : z ∈ range α
    · simp only [L, hza, ite_true]
      rw [exp_add, hexpc, mul_one]
      exact hfB z (hnotB z hz hza)
    · simp only [L, hza, ite_false]
      exact hfA z hza
  have hfinal : HasLogOn (sphere p ρ) fun z => (z - p) ^ (1 : ℤ) := by
    refine ((hasLogOn_sub_sphere hρlt hρ).div hlogr).congr fun z hz => ?_
    have h1 : z - p ≠ 0 := sub_ne_zero.mpr (hnotp z hz)
    have h2 : z - q ≠ 0 := sub_ne_zero.mpr (hnotq z hz)
    field_simp
  exact one_ne_zero (eq_zero_of_hasLogOn_sphere hρ hfinal)
theorem hasLogOn_union {T : Type u} [TopologicalSpace T] {A B : Set T} (hA : IsClosed A)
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
theorem exists_zpow_mul_zpow_hasLogOn {T : Type u} [TopologicalSpace T] {A B : Set T}
    (hA : IsClosed A) (hB : IsClosed B) {p q : T} (hp : p ∈ A ∩ B) (hq : q ∈ A ∩ B)
    (hinter : A ∩ B = {p, q}) {f₁ f₂ : T → ℂ}
    (h1A : HasLogOn A f₁) (h1B : HasLogOn B f₁) (h2A : HasLogOn A f₂) (h2B : HasLogOn B f₂) :
    ∃ m₁ m₂ : ℤ, (m₁ ≠ 0 ∨ m₂ ≠ 0) ∧ HasLogOn (A ∪ B) fun x => f₁ x ^ m₁ * f₂ x ^ m₂ := by
  obtain ⟨g1A, c1A, e1A⟩ := h1A
  obtain ⟨g1B, c1B, e1B⟩ := h1B
  obtain ⟨g2A, c2A, e2A⟩ := h2A
  obtain ⟨g2B, c2B, e2B⟩ := h2B
  have hint : ∀ {f gA gB : T → ℂ}, (∀ x ∈ A, f x = exp (gA x)) → (∀ x ∈ B, f x = exp (gB x)) →
      ∀ x ∈ A ∩ B, ∃ n : ℤ, gA x - gB x = n * (2 * Real.pi * I) := by
    intro f gA gB hA hB x hx
    refine Complex.exp_eq_one_iff.mp ?_
    rw [exp_sub, ← hA x hx.1, ← hB x hx.2]
    have : exp (gB x) ≠ 0 := exp_ne_zero _
    rw [← hB x hx.2] at this
    exact div_self this
  obtain ⟨n1p, h1p⟩ := hint e1A e1B p hp
  obtain ⟨n1q, h1q⟩ := hint e1A e1B q hq
  obtain ⟨n2p, h2p⟩ := hint e2A e2B p hp
  obtain ⟨n2q, h2q⟩ := hint e2A e2B q hq
  set n₁ := n1q - n1p
  set n₂ := n2q - n2p
  obtain ⟨m₁, m₂, hm, hzero⟩ : ∃ m₁ m₂ : ℤ, (m₁ ≠ 0 ∨ m₂ ≠ 0) ∧ m₁ * n₁ + m₂ * n₂ = 0 := by
    by_cases h : n₁ = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h]⟩
    · exact ⟨n₂, -n₁, Or.inr (neg_ne_zero.mpr h), by ring⟩
  let c : ℂ := ((m₁ * n1p + m₂ * n2p : ℤ) : ℂ) * (2 * Real.pi * I)
  have hexpc : exp c = 1 := Complex.exp_eq_one_iff.mpr ⟨_, rfl⟩
  have hzero' : (m₁ : ℂ) * ((n1q : ℂ) - n1p) + (m₂ : ℂ) * ((n2q : ℂ) - n2p) = 0 := by
    have : ((m₁ * n₁ + m₂ * n₂ : ℤ) : ℂ) = 0 := by rw [hzero]; simp
    simpa [n₁, n₂] using this
  refine ⟨m₁, m₂, hm, ?_⟩
  refine hasLogOn_union (gA := fun x => (m₁ : ℂ) * g1A x + (m₂ : ℂ) * g2A x)
    (gB := fun x => (m₁ : ℂ) * g1B x + (m₂ : ℂ) * g2B x + c) hA hB
    ((continuousOn_const.mul c1A).add (continuousOn_const.mul c2A))
    (((continuousOn_const.mul c1B).add (continuousOn_const.mul c2B)).add continuousOn_const)
    (fun x hx => by
      simp only [e1A x hx, e2A x hx, exp_add, exp_int_mul])
    (fun x hx => by
      simp only [e1B x hx, e2B x hx, exp_add, exp_int_mul, hexpc, mul_one]) ?_
  rw [hinter]
  rintro x (rfl | rfl)
  · simp only [c]
    push_cast
    linear_combination (m₁ : ℂ) * h1p + (m₂ : ℂ) * h2p
  · simp only [c]
    push_cast
    linear_combination (m₁ : ℂ) * h1q + (m₂ : ℂ) * h2q +
      (2 * Real.pi * I) * hzero'
theorem circle_mem_slitPlane {z : Circle} (hz : (z : ℂ) ≠ -1) : (z : ℂ) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h3 : normSq (z : ℂ) = 1 := Circle.normSq_coe z
  rw [normSq_apply, h2] at h3
  have h4 : (z : ℂ).re = -1 := by nlinarith
  exact hz (Complex.ext (by simp [h4]) (by simp [h2]))
theorem hasLogOn_diff_point {T : Type u} [TopologicalSpace T] {F : Set T} (φ : Circle ≃ₜ F)
    {f : T → ℂ} (hf : ContinuousOn f F) (hne : ∀ x ∈ F, f x ≠ 0) {x : T} (hx : x ∈ F) :
    HasLogOn (F \ {x}) f := by
  set w : Circle := φ.symm ⟨x, hx⟩ * Circle.exp Real.pi with hw
  let u : ℝ → ℂ := fun t => f (φ (w * Circle.exp t) : T)
  have hu : Continuous u := hf.comp_continuous (by fun_prop) fun t => (φ _).2
  obtain ⟨l, hl, hul⟩ := hasLogOn_univ_of_ne_zero hu fun t => hne _ (φ _).2
  have hlc : Continuous l := continuousOn_univ.mp hl
  let c : (F \ {x} : Set T) → Circle := fun y => φ.symm ⟨y.1, y.2.1⟩ * w⁻¹
  have hc : Continuous c := by fun_prop
  have hsl : ∀ y, ((c y : Circle) : ℂ) ∈ slitPlane := by
    intro y
    refine circle_mem_slitPlane fun h => y.2.2 ?_
    have h1 : c y = Circle.exp Real.pi := by
      apply Circle.ext
      rw [h, Circle.coe_exp, exp_pi_mul_I]
    have h2 : φ.symm ⟨y.1, y.2.1⟩ = φ.symm ⟨x, hx⟩ := by
      have h3 : φ.symm ⟨y.1, y.2.1⟩ = c y * w := by simp [c]
      rw [h3, h1, hw, mul_comm, mul_assoc]
      have h4 : Circle.exp Real.pi * Circle.exp Real.pi = 1 := by
        rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
      rw [h4, mul_one]
    have h5 := φ.symm.injective h2
    exact congr_arg Subtype.val h5
  rw [hasLogOn_iff_subtype]
  refine ⟨⟨fun y => l (arg (c y)), ?_⟩, fun y => ?_⟩
  · refine hlc.comp (continuous_iff_continuousAt.mpr fun y => ?_)
    have hcc : Continuous fun y => ((c y : Circle) : ℂ) := by fun_prop
    exact ContinuousAt.comp (f := fun y => ((c y : Circle) : ℂ)) (g := arg)
      (continuousAt_arg (hsl y)) hcc.continuousAt
  · have h1 := hul (arg (c y)) (mem_univ _)
    have h2 : w * Circle.exp (arg (c y)) = φ.symm ⟨y.1, y.2.1⟩ := by
      rw [Circle.exp_arg]
      simp [c]
    simp only [u, h2, Homeomorph.apply_symm_apply] at h1
    exact h1
variable {F : Set ℂ}
private theorem exists_semicircle (w : Circle) :
    ∃ t : unitInterval, w = Circle.exp (Real.pi * t) ∨ w = Circle.exp (-(Real.pi * t)) := by
  have hpi := Real.pi_pos
  have hdiv : ∀ {θ : ℝ}, 0 ≤ θ → θ ≤ Real.pi → θ / Real.pi ∈ unitInterval := fun h0 h1 =>
    ⟨div_nonneg h0 hpi.le, (div_le_one hpi).mpr h1⟩
  rcases le_total 0 (arg (w : ℂ)) with h | h
  · refine ⟨⟨_, hdiv h (arg_le_pi _)⟩, Or.inl ?_⟩
    simp only
    rw [mul_div_cancel₀ _ hpi.ne', Circle.exp_arg]
  · refine ⟨⟨_, hdiv (neg_nonneg.mpr h) (by linarith [neg_pi_lt_arg (w : ℂ)])⟩, Or.inr ?_⟩
    simp only
    rw [mul_div_cancel₀ _ hpi.ne', neg_neg, Circle.exp_arg]
private theorem semicircle_inter {s t : unitInterval} (h : Circle.exp (Real.pi * s) =
    Circle.exp (-(Real.pi * t))) :
    (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
  have hpi := Real.pi_pos
  have hs := s.2
  have ht := t.2
  have hst : (s : ℝ) + t = 2 * m := by
    have : Real.pi * ((s : ℝ) + t) = Real.pi * (2 * m) := by linarith
    exact mul_left_cancel₀ hpi.ne' this
  have hm0 : (0 : ℝ) ≤ m := by linarith [hs.1, ht.1]
  have hm1 : (m : ℝ) ≤ 1 := by linarith [hs.2, ht.2]
  have hm0' : 0 ≤ m := by exact_mod_cast hm0
  have hm1' : m ≤ 1 := by exact_mod_cast hm1
  obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
  · left
    simp only [Int.cast_zero, mul_zero] at hst
    exact ⟨Subtype.ext (show (s : ℝ) = 0 by linarith [ht.1, hs.1]),
      Subtype.ext (show (t : ℝ) = 0 by linarith [ht.1, hs.1])⟩
  · right
    simp only [Int.cast_one, mul_one] at hst
    exact ⟨Subtype.ext (show (s : ℝ) = 1 by linarith [ht.2, hs.2]),
      Subtype.ext (show (t : ℝ) = 1 by linarith [ht.2, hs.2])⟩
noncomputable def upperArc (φ : Circle ≃ₜ F) : C(unitInterval, ℂ) :=
  ⟨fun t => (φ (Circle.exp (Real.pi * t))).1, by fun_prop⟩
noncomputable def lowerArc (φ : Circle ≃ₜ F) : C(unitInterval, ℂ) :=
  ⟨fun t => (φ (Circle.exp (-(Real.pi * t)))).1, by fun_prop⟩
theorem lowerArc_zero (φ : Circle ≃ₜ F) : lowerArc φ 0 = upperArc φ 0 := by
  show (φ (Circle.exp (-(Real.pi * ((0 : unitInterval) : ℝ))))).1 = (φ (Circle.exp (Real.pi * ((0 : unitInterval) : ℝ)))).1
  simp
theorem lowerArc_one (φ : Circle ≃ₜ F) : lowerArc φ 1 = upperArc φ 1 := by
  have h3 : Circle.exp (-(Real.pi * ((1 : unitInterval) : ℝ))) = Circle.exp (Real.pi * ((1 : unitInterval) : ℝ)) :=
    Circle.exp_eq_exp.mpr ⟨-1, by push_cast; ring⟩
  show (φ (Circle.exp (-(Real.pi * ((1 : unitInterval) : ℝ))))).1 = (φ (Circle.exp (Real.pi * ((1 : unitInterval) : ℝ)))).1
  rw [h3]
theorem range_upper_union_lower (φ : Circle ≃ₜ F) :
    range (upperArc φ) ∪ range (lowerArc φ) = F := by
  ext x
  constructor
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩) <;> exact (φ _).2
  · intro hx
    obtain ⟨t, ht | ht⟩ := exists_semicircle (φ.symm ⟨x, hx⟩)
    · refine Or.inl ⟨t, ?_⟩
      show (φ (Circle.exp (Real.pi * t))).1 = x
      rw [← ht]; simp
    · refine Or.inr ⟨t, ?_⟩
      show (φ (Circle.exp (-(Real.pi * t)))).1 = x
      rw [← ht]; simp
theorem range_upper_inter_lower (φ : Circle ≃ₜ F) :
    range (upperArc φ) ∩ range (lowerArc φ) = {upperArc φ 0, upperArc φ 1} := by
  ext x
  constructor
  · rintro ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
    have h : Circle.exp (Real.pi * s) = Circle.exp (-(Real.pi * t)) :=
      φ.injective (Subtype.ext ht.symm)
    rcases semicircle_inter h with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · have h1 := lowerArc_zero φ
    have h2 := lowerArc_one φ
    rintro (rfl | rfl)
    · exact ⟨⟨0, rfl⟩, ⟨0, h1⟩⟩
    · exact ⟨⟨1, rfl⟩, ⟨1, h2⟩⟩
theorem upperArc_zero_ne_one (φ : Circle ≃ₜ F) : upperArc φ 0 ≠ upperArc φ 1 := by
  intro h
  have h1 : Circle.exp (Real.pi * ((0 : unitInterval) : ℝ)) = Circle.exp (Real.pi * ((1 : unitInterval) : ℝ)) :=
    φ.injective (Subtype.ext h)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h1
  simp only [Icc.coe_zero, mul_zero, Icc.coe_one, mul_one] at hm
  have hpi := Real.pi_pos
  have h2 : (2 * m + 1 : ℝ) = 0 := by
    have : Real.pi * (2 * m + 1) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hpi.ne'
  have h3 : (2 * m + 1 : ℤ) = 0 := by exact_mod_cast h2
  omega
theorem isCompact_of_oArc (φ : Circle ≃ₜ F) : IsCompact F := by
  have : CompactSpace F := φ.compactSpace
  exact isCompact_iff_compactSpace.mpr this
private theorem hasLogOn_semicircles (φ : Circle ≃ₜ F) {f : ℂ → ℂ} (hf : ContinuousOn f F)
    (hne : ∀ x ∈ F, f x ≠ 0) :
    HasLogOn (range (upperArc φ)) f ∧ HasLogOn (range (lowerArc φ)) f := by
  let m : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hm0 : m ≠ 0 := fun h => by
    have := congr_arg Subtype.val h
    norm_num [m] at this
  have hm1 : m ≠ 1 := fun h => by
    have := congr_arg Subtype.val h
    norm_num [m] at this
  constructor
  · refine (hasLogOn_diff_point φ hf hne (x := lowerArc φ m) (φ _).2).mono ?_
    rintro _ ⟨t, rfl⟩
    refine ⟨(φ _).2, fun h => ?_⟩
    have h' : Circle.exp (Real.pi * t) = Circle.exp (-(Real.pi * m)) :=
      φ.injective (Subtype.ext h)
    rcases semicircle_inter h' with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact hm0 h2
    · exact hm1 h2
  · refine (hasLogOn_diff_point φ hf hne (x := upperArc φ m) (φ _).2).mono ?_
    rintro _ ⟨t, rfl⟩
    refine ⟨(φ _).2, fun h => ?_⟩
    have h' : Circle.exp (Real.pi * m) = Circle.exp (-(Real.pi * t)) :=
      (φ.injective (Subtype.ext h)).symm
    rcases semicircle_inter h' with ⟨h2, -⟩ | ⟨h2, -⟩
    · exact hm0 h2
    · exact hm1 h2
private theorem div_sub_continuousOn {K : Set ℂ} {a b : ℂ} (hb : b ∉ K) :
    ContinuousOn (fun z => (z - a) / (z - b)) K := by
  refine (continuousOn_id.sub continuousOn_const).div (continuousOn_id.sub continuousOn_const) ?_
  intro z hz h
  exact hb (by rwa [sub_eq_zero.mp h] at hz)
private theorem div_sub_ne_zero {K : Set ℂ} {a b : ℂ} (ha : a ∉ K) (hb : b ∉ K) :
    ∀ z ∈ K, (z - a) / (z - b) ≠ 0 := by
  intro z hz
  refine div_ne_zero (fun h => ha ?_) (fun h => hb ?_)
  · rwa [sub_eq_zero.mp h] at hz
  · rwa [sub_eq_zero.mp h] at hz
private theorem exponent_eq_zero (hF : IsClosed F) {a b c : ℂ} (hb : b ∉ F) (hc : c ∉ F)
    (ha : a ∉ F) (hbdd : Bornology.IsBounded (connectedComponentIn Fᶜ a))
    (hab : connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b)
    (hac : connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ c) {m₁ m₂ : ℤ}
    (hlog : HasLogOn F fun z => ((z - a) / (z - c)) ^ m₁ * ((z - b) / (z - c)) ^ m₂) : m₁ = 0 := by
  have hbU := notMem_closure_component hF hb hab
  have hcU := notMem_closure_component hF hc hac
  have hbne : ∀ z ∈ closure (connectedComponentIn Fᶜ a), z - b ≠ 0 := fun z hz h => by
    rw [sub_eq_zero] at h
    exact hbU (h ▸ hz)
  have hcne : ∀ z ∈ closure (connectedComponentIn Fᶜ a), z - c ≠ 0 := fun z hz h => by
    rw [sub_eq_zero] at h
    exact hcU (h ▸ hz)
  refine eq_zero_of_hasLogOn_frontier (isOpen_component hF a) hbdd (mem_connectedComponentIn ha)
    (h := fun z => (z - c) ^ m₁ * (z - b) ^ (-m₂) * (z - c) ^ m₂) ?_ ?_
    ((hlog.mono (frontier_component_subset hF a)).congr fun z hz => ?_)
  · refine ((ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) m₁
      fun z hz => Or.inl (hcne z hz)).mul (ContinuousOn.zpow₀
      (continuousOn_id.sub continuousOn_const) (-m₂) fun z hz => Or.inl (hbne z hz))).mul
      (ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) m₂
      fun z hz => Or.inl (hcne z hz))
  · intro z hz
    exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (hcne z hz)) (zpow_ne_zero _ (hbne z hz)))
      (zpow_ne_zero _ (hcne z hz))
  · have hzcl : z ∈ closure (connectedComponentIn Fᶜ a) := by
      exact (frontier_subset_closure hz)
    have h1 := hcne z hzcl
    have h2 := hbne z hzcl
    rw [div_zpow, div_zpow, zpow_neg]
    have h3 := zpow_ne_zero m₁ h1
    have h4 := zpow_ne_zero m₂ h1
    have h5 := zpow_ne_zero m₂ h2
    field_simp
theorem component_eq_or_eq (φ : Circle ≃ₜ F) {a b c : ℂ} (ha : a ∉ F) (hb : b ∉ F) (hc : c ∉ F)
    (hab : connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b)
    (hac : connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ c)
    (hbc : connectedComponentIn Fᶜ b ≠ connectedComponentIn Fᶜ c) : False := by
  have hcomp := isCompact_of_oArc φ
  have hF := hcomp.isClosed
  have main : ∀ {a b c : ℂ}, a ∉ F → b ∉ F → c ∉ F →
      connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b →
      connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ c →
      connectedComponentIn Fᶜ b ≠ connectedComponentIn Fᶜ c →
      Bornology.IsBounded (connectedComponentIn Fᶜ a) →
      Bornology.IsBounded (connectedComponentIn Fᶜ b) → False := by
    intro a b c ha hb hc hab hac hbc hba hbb
    obtain ⟨h1A, h1B⟩ := hasLogOn_semicircles φ (div_sub_continuousOn (a := a) hc)
      (div_sub_ne_zero ha hc)
    obtain ⟨h2A, h2B⟩ := hasLogOn_semicircles φ (div_sub_continuousOn (a := b) hc)
      (div_sub_ne_zero hb hc)
    have hA : IsClosed (range (upperArc φ)) := (isCompact_range (upperArc φ).continuous).isClosed
    have hB : IsClosed (range (lowerArc φ)) := (isCompact_range (lowerArc φ).continuous).isClosed
    have hinter := range_upper_inter_lower φ
    have hp : upperArc φ 0 ∈ range (upperArc φ) ∩ range (lowerArc φ) := by rw [hinter]; simp
    have hq : upperArc φ 1 ∈ range (upperArc φ) ∩ range (lowerArc φ) := by rw [hinter]; simp
    obtain ⟨m₁, m₂, hm, hlog⟩ := exists_zpow_mul_zpow_hasLogOn hA hB hp hq hinter h1A h1B h2A h2B
    rw [range_upper_union_lower] at hlog
    rcases hm with hm | hm
    · exact hm (exponent_eq_zero hF hb hc ha hba hab hac hlog)
    · refine hm (exponent_eq_zero (m₂ := m₁) hF ha hc hb hbb hab.symm hbc ?_)
      exact hlog.congr fun z _ => mul_comm _ _
  rcases component_bounded_or hcomp ha hb hab with h1 | h1
  · rcases component_bounded_or hcomp hb hc hbc with h2 | h2
    · exact main ha hb hc hab hac hbc h1 h2
    · exact main ha hc hb hac hab hbc.symm h1 h2
  · rcases component_bounded_or hcomp ha hc hac with h2 | h2
    · exact main ha hb hc hab hac hbc h2 h1
    · exact main hb hc ha hbc hab.symm hac.symm h1 h2
theorem subset_frontier_component (φ : Circle ≃ₜ F) {a b : ℂ} (ha : a ∉ F) (hb : b ∉ F)
    (hab : connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b) :
    F ⊆ frontier (connectedComponentIn Fᶜ a) := by
  intro x hx
  by_contra hxU
  have hF := (isCompact_of_oArc φ).isClosed
  set U := connectedComponentIn Fᶜ a with hUdef
  have hUo : IsOpen U := isOpen_component hF a
  have hsub : frontier U ⊆ F := frontier_component_subset hF a
  have hK : IsCompact (frontier U) := (isCompact_of_oArc φ).of_isClosed_subset isClosed_frontier hsub
  have haU : a ∈ U := mem_connectedComponentIn ha
  have hbU : b ∉ U := fun h => hab (connectedComponentIn_eq h)
  have hlog : HasLogOn (frontier U) fun z => (z - a) / (z - b) :=
    (hasLogOn_diff_point φ (div_sub_continuousOn hb) (div_sub_ne_zero ha hb) hx).mono
      fun y hy => ⟨hsub hy, fun h => hxU (h ▸ hy)⟩
  have haK : a ∉ frontier U := fun h => ha (hsub h)
  have hbK : b ∉ frontier U := fun h => hb (hsub h)
  have heq := component_eq_of_hasLogOn hK haK hbK hlog
  have hbC : b ∈ connectedComponentIn (frontier U)ᶜ a := by
    rw [heq]; exact mem_connectedComponentIn hbK
  have hC := isPreconnected_connectedComponentIn (F := (frontier U)ᶜ) (x := a)
  obtain ⟨y, hy1, hy2⟩ := inter_frontier_nonempty_of_isPreconnected hC
    ⟨a, mem_connectedComponentIn haK, haU⟩ ⟨b, hbC, hbU⟩
  exact connectedComponentIn_subset _ _ hy1 hy2
theorem componentsIn_eq_pair {T : Type u} [TopologicalSpace T] {X U V : Set T} (hU : IsOpen U)
    (hV : IsOpen V) (hUc : IsPreconnected U) (hVc : IsPreconnected V) (hUn : U.Nonempty)
    (hVn : V.Nonempty) (hdisj : Disjoint U V) (hX : X = U ∪ V) :
    componentsIn X = {U, V} := by
  have key : ∀ {U V : Set T}, IsOpen U → IsOpen V → IsPreconnected U → Disjoint U V →
      ∀ x ∈ U, connectedComponentIn (U ∪ V) x = U := by
    intro U V hU hV hUc hdisj x hx
    refine Subset.antisymm ?_ (hUc.subset_connectedComponentIn hx subset_union_left)
    have hC := isPreconnected_connectedComponentIn (F := U ∪ V) (x := x)
    have hsub := connectedComponentIn_subset (U ∪ V) x
    have := hC.subset_left_of_subset_union hU hV hdisj hsub
      ⟨x, mem_connectedComponentIn (Or.inl hx), hx⟩
    exact this
  subst hX
  ext C
  simp only [componentsIn, mem_image, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨x, hx | hx, rfl⟩
    · exact Or.inl (key hU hV hUc hdisj x hx)
    · right
      rw [union_comm]
      exact key hV hU hVc hdisj.symm x hx
  · rintro (rfl | rfl)
    · obtain ⟨x, hx⟩ := hUn
      exact ⟨x, Or.inl hx, key hU hV hUc hdisj x hx⟩
    · obtain ⟨x, hx⟩ := hVn
      refine ⟨x, Or.inr hx, ?_⟩
      rw [union_comm]
      exact key hV hU hVc hdisj.symm x hx
theorem jordan_complex (φ : Circle ≃ₜ F) :
    ∃ A B, IsJordanSplit F A B ∧ Bornology.IsBounded A ∧ ¬ Bornology.IsBounded B := by
  have hcomp := isCompact_of_oArc φ
  have hF := hcomp.isClosed
  have hnotconn : ¬ IsPreconnected Fᶜ := by
    have h := not_isPreconnected_compl_union (α := upperArc φ) (β := lowerArc φ) rfl rfl
      (lowerArc_zero φ) (lowerArc_one φ) (upperArc_zero_ne_one φ) (range_upper_inter_lower φ)
    rwa [range_upper_union_lower] at h
  have hne : ∃ a b, a ∉ F ∧ b ∉ F ∧ connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b := by
    by_contra hcon
    push Not at hcon
    apply hnotconn
    by_cases hemp : (Fᶜ).Nonempty
    · obtain ⟨x, hx⟩ := hemp
      have : Fᶜ = connectedComponentIn Fᶜ x := by
        refine Subset.antisymm (fun y hy => ?_) (connectedComponentIn_subset _ _)
        rw [hcon x y hx hy]
        exact mem_connectedComponentIn hy
      rw [this]
      exact isPreconnected_connectedComponentIn
    · rw [not_nonempty_iff_eq_empty] at hemp
      rw [hemp]
      exact isPreconnected_empty
  obtain ⟨a₀, b₀, ha₀, hb₀, hab₀⟩ := hne
  obtain ⟨a, b, ha, hb, hab, hbdd⟩ : ∃ a b, a ∉ F ∧ b ∉ F ∧
      connectedComponentIn Fᶜ a ≠ connectedComponentIn Fᶜ b ∧
      Bornology.IsBounded (connectedComponentIn Fᶜ a) := by
    rcases component_bounded_or hcomp ha₀ hb₀ hab₀ with h | h
    · exact ⟨a₀, b₀, ha₀, hb₀, hab₀, h⟩
    · exact ⟨b₀, a₀, hb₀, ha₀, hab₀.symm, h⟩
  have hcover : ∀ c, c ∉ F → c ∈ connectedComponentIn Fᶜ a ∨ c ∈ connectedComponentIn Fᶜ b := by
    intro c hc
    by_contra hcon
    push Not at hcon
    refine component_eq_or_eq φ ha hb hc hab (fun h => hcon.1 ?_) (fun h => hcon.2 ?_)
    · rw [h]; exact mem_connectedComponentIn hc
    · rw [h]; exact mem_connectedComponentIn hc
  have hunion : Fᶜ = connectedComponentIn Fᶜ a ∪ connectedComponentIn Fᶜ b := by
    refine Subset.antisymm (fun c hc => hcover c hc) (union_subset ?_ ?_) <;>
      exact connectedComponentIn_subset _ _
  have hdisj : Disjoint (connectedComponentIn Fᶜ a) (connectedComponentIn Fᶜ b) := by
    refine Set.disjoint_left.mpr fun x hxa hxb => hab ?_
    rw [connectedComponentIn_eq hxa, connectedComponentIn_eq hxb]
  refine ⟨_, _, ⟨hab, ?_, ?_, ?_⟩, hbdd, ?_⟩
  · rw [← compl_eq_univ_sdiff]
    exact componentsIn_eq_pair (isOpen_component hF a) (isOpen_component hF b)
      isPreconnected_connectedComponentIn isPreconnected_connectedComponentIn
      ⟨a, mem_connectedComponentIn ha⟩ ⟨b, mem_connectedComponentIn hb⟩ hdisj hunion
  · exact Subset.antisymm (frontier_component_subset hF a) (subset_frontier_component φ ha hb hab)
  · exact Subset.antisymm (frontier_component_subset hF b)
      (subset_frontier_component φ hb ha hab.symm)
  · intro hbddb
    have huniv : (univ : Set ℂ) = F ∪ (connectedComponentIn Fᶜ a ∪ connectedComponentIn Fᶜ b) := by
      rw [← hunion, union_compl_self]
    have : Bornology.IsBounded (univ : Set ℂ) := by
      rw [huniv]
      exact hcomp.isBounded.union (hbdd.union hbddb)
    exact NormedSpace.unbounded_univ ℝ ℂ this
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric Complex
universe u v
noncomputable def complexPlane : ℂ ≃ₗᵢ[ℝ] EuclideanPlane :=
  Complex.orthonormalBasisOneI.repr
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric Complex
universe u v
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
theorem isInteriorPoint_homeomorph_iff {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) : IsInteriorPoint (e x) ↔ IsInteriorPoint x := by
  have key : ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
      (x : X), IsInteriorPoint x → IsInteriorPoint (e x) := by
    intro X Y _ _ e x ⟨U, hU, hx, ⟨f⟩⟩
    exact ⟨e '' U, e.isOpenMap _ hU, mem_image_of_mem _ hx, ⟨(e.image U).symm.trans f⟩⟩
  refine ⟨fun h => ?_, key e x⟩
  have h' : IsInteriorPoint (e.symm (e x)) := by
    obtain ⟨U, hU, hx, ⟨f⟩⟩ := h
    exact ⟨e.symm '' U, e.symm.isOpenMap _ hU, mem_image_of_mem _ hx, ⟨(e.symm.image U).symm.trans f⟩⟩
  simpa using h'
theorem image_bd_homeomorph {X : Type u} {Y : Type v} [TopologicalSpace X]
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
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric
namespace IsJordanParts
variable {F : Set ℂ}
end IsJordanParts
namespace IsTheta
variable {F F₁ F₂ A₁ A₂ c : Set ℂ} {p q : ℂ}
end IsTheta
def IsArcMap {X : Type*} [TopologicalSpace X] (e : unitInterval → X) : Prop :=
  Continuous e ∧ Function.Injective e
theorem oArc_of_two_arcs {X : Type*} [TopologicalSpace X] [T2Space X] {a b : unitInterval → X}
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
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Filter
universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X]
def IsCurveChart (ψ : ℝ → X) : Prop :=
  ContinuousOn ψ (Icc (-1) 1) ∧ InjOn ψ (Icc (-1) 1) ∧ IsOpen (ψ '' Ioo (-1) 1)
private theorem exists_inv_Icc {a b : ℝ} {f : ℝ → X} (hc : ContinuousOn f (Icc a b))
    (hi : InjOn f (Icc a b)) :
    ∃ f' : X → ℝ, ContinuousOn f' (f '' Icc a b) ∧ LeftInvOn f' f (Icc a b) := by
  classical
  by_cases hne : (Icc a b).Nonempty
  · have hcs : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
    have hemb : IsEmbedding (fun x : Icc a b => f x.1) :=
      ((continuousOn_iff_continuous_domRestrict.mp hc).isClosedEmbedding
        fun x y h => Subtype.ext (hi x.2 y.2 h)).isEmbedding
    let E := hemb.toHomeomorph
    have hmem : ∀ y ∈ f '' Icc a b, y ∈ range fun x : Icc a b => f x.1 := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    refine ⟨fun y => if hy : y ∈ f '' Icc a b then (E.symm ⟨y, hmem y hy⟩).1 else 0, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have h1 : (f '' Icc a b).domRestrict
          (fun y => if hy : y ∈ f '' Icc a b then (E.symm ⟨y, hmem y hy⟩).1 else 0) =
          fun y : f '' Icc a b => (E.symm ⟨y.1, hmem y.1 y.2⟩).1 := by
        ext y
        simp [Set.domRestrict, y.2]
      rw [h1]
      exact continuous_subtype_val.comp (E.symm.continuous.comp (Continuous.subtype_mk
        continuous_subtype_val _))
    · intro x hx
      have hm : f x ∈ f '' Icc a b := mem_image_of_mem f hx
      simp only [hm, dite_true]
      have h2 : (⟨f x, hmem _ hm⟩ : range fun x : Icc a b => f x.1) = E ⟨x, hx⟩ := rfl
      rw [h2, E.symm_apply_apply]
  · exact ⟨fun _ => 0, continuousOn_const, fun x hx => absurd ⟨x, hx⟩ hne⟩
namespace IsCurveChart
variable {ψ : ℝ → X}
theorem isOpen_image (h : IsCurveChart ψ) {O : Set ℝ} (hO : IsOpen O) (hsub : O ⊆ Ioo (-1) 1) :
    IsOpen (ψ '' O) := by
  obtain ⟨ψ', hc, hl⟩ := exists_inv_Icc h.1 h.2.1
  have hc' : ContinuousOn ψ' (ψ '' Ioo (-1) 1) := hc.mono (image_mono Ioo_subset_Icc_self)
  have heq : ψ '' O = ψ '' Ioo (-1) 1 ∩ ψ' ⁻¹' O := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨mem_image_of_mem ψ (hsub hx), ?_⟩
      show ψ' (ψ x) ∈ O
      rwa [hl (Ioo_subset_Icc_self (hsub hx))]
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      have hy' : ψ' (ψ x) ∈ O := hy
      rw [hl (Ioo_subset_Icc_self hx)] at hy'
      exact ⟨x, hy', rfl⟩
  rw [heq]
  exact hc'.isOpen_inter_preimage h.2.2 hO
theorem image_mem_nhds (h : IsCurveChart ψ) {f : ℝ → X} {t ε : ℝ} (hε : 0 < ε)
    (hc : ContinuousOn f (Icc (t - ε) (t + ε))) (hi : InjOn f (Icc (t - ε) (t + ε))) {s : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) (hft : f t = ψ s) : f '' Ioo (t - ε) (t + ε) ∈ 𝓝 (f t) := by
  obtain ⟨ψ', hψc, hl⟩ := exists_inv_Icc h.1 h.2.1
  have ht : t ∈ Icc (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
  have hW : ψ '' Ioo (-1) 1 ∈ 𝓝 (f t) := h.2.2.mem_nhds (hft ▸ mem_image_of_mem ψ hs)
  have hfW : ∀ᶠ r in 𝓝 t, f r ∈ ψ '' Ioo (-1) 1 := by
    have hcAt : ContinuousAt f t :=
      hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
    exact hcAt hW
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff_ball.mp hfW
  let δ := min (δ₀ / 2) ε
  have hδ : 0 < δ := lt_min (half_pos hδ₀) hε
  have hδε : δ ≤ ε := min_le_right _ _
  have hsubI : Icc (t - δ) (t + δ) ⊆ Icc (t - ε) (t + ε) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hmemW : ∀ r ∈ Icc (t - δ) (t + δ), f r ∈ ψ '' Ioo (-1) 1 := by
    intro r hr
    refine hball r (Metric.mem_ball.mpr ?_)
    rw [Real.dist_eq, abs_lt]
    have : δ ≤ δ₀ / 2 := min_le_left _ _
    constructor <;> linarith [hr.1, hr.2]
  let g : ℝ → ℝ := fun r => ψ' (f r)
  have hψsub : ψ '' Ioo (-1) 1 ⊆ ψ '' Icc (-1) 1 := image_mono Ioo_subset_Icc_self
  have hgc : ContinuousOn g (Icc (t - δ) (t + δ)) :=
    hψc.comp (hc.mono hsubI) fun r hr => hψsub (hmemW r hr)
  have hψf : ∀ r ∈ Icc (t - δ) (t + δ), ψ (g r) = f r := by
    intro r hr
    obtain ⟨x, hx, hxe⟩ := hmemW r hr
    show ψ (ψ' (f r)) = f r
    rw [← hxe, hl (Ioo_subset_Icc_self hx)]
  have hgi : InjOn g (Icc (t - δ) (t + δ)) := fun x hx y hy he =>
    hi (hsubI hx) (hsubI hy) (by rw [← hψf x hx, ← hψf y hy, he])
  have hgIoo : ∀ r ∈ Icc (t - δ) (t + δ), g r ∈ Ioo (-1 : ℝ) 1 := by
    intro r hr
    obtain ⟨x, hx, hxe⟩ := hmemW r hr
    show ψ' (f r) ∈ _
    rwa [← hxe, hl (Ioo_subset_Icc_self hx)]
  have hgimg : ∃ O : Set ℝ, IsOpen O ∧ g t ∈ O ∧ O ⊆ g '' Ioo (t - δ) (t + δ) := by
    have hlo : t - δ < t + δ := by linarith
    have hint : IsOpen (g '' Ioo (t - δ) (t + δ)) := by
      rcases hgc.strictMonoOn_of_injOn_Icc' hlo.le hgi with hm | hm
      · have himg : g '' Ioo (t - δ) (t + δ) = Ioo (g (t - δ)) (g (t + δ)) := by
          refine Subset.antisymm ?_ fun y hy => ?_
          · rintro _ ⟨r, hr, rfl⟩
            exact ⟨hm (left_mem_Icc.mpr hlo.le) (Ioo_subset_Icc_self hr) hr.1,
              hm (Ioo_subset_Icc_self hr) (right_mem_Icc.mpr hlo.le) hr.2⟩
          · obtain ⟨r, hr, hre⟩ := intermediate_value_Ioo hlo.le hgc hy
            exact ⟨r, hr, hre⟩
        rw [himg]
        exact isOpen_Ioo
      · have himg : g '' Ioo (t - δ) (t + δ) = Ioo (g (t + δ)) (g (t - δ)) := by
          refine Subset.antisymm ?_ fun y hy => ?_
          · rintro _ ⟨r, hr, rfl⟩
            exact ⟨hm (Ioo_subset_Icc_self hr) (right_mem_Icc.mpr hlo.le) hr.2,
              hm (left_mem_Icc.mpr hlo.le) (Ioo_subset_Icc_self hr) hr.1⟩
          · obtain ⟨r, hr, hre⟩ := intermediate_value_Ioo' hlo.le hgc hy
            exact ⟨r, hr, hre⟩
        rw [himg]
        exact isOpen_Ioo
    exact ⟨_, hint, ⟨t, ⟨by linarith, by linarith⟩, rfl⟩, Subset.rfl⟩
  obtain ⟨O, hO, htO, hOsub⟩ := hgimg
  have hOI : O ⊆ Ioo (-1) 1 := by
    intro y hy
    obtain ⟨r, hr, rfl⟩ := hOsub hy
    exact hgIoo r (Ioo_subset_Icc_self hr)
  have hopen := h.isOpen_image hO hOI
  refine mem_of_superset (hopen.mem_nhds ?_) ?_
  · rw [← hψf t ⟨by linarith, by linarith⟩]
    exact mem_image_of_mem ψ htO
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨r, hr, rfl⟩ := hOsub hy
    refine ⟨r, ⟨?_, ?_⟩, (hψf r (Ioo_subset_Icc_self hr)).symm⟩
    · linarith [hr.1]
    · linarith [hr.2]
theorem exists_free_side (h : IsCurveChart ψ) {a : unitInterval → X} (ha : IsArcMap a) {q' : ℝ}
    (hq : q' ∈ Ioo (-1 : ℝ) 1) (heq : a 1 = ψ q') :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ r > 0, ∀ s ∈ Ioc 0 r, q' + σ * s ∈ Ioo (-1 : ℝ) 1 ∧
      ψ (q' + σ * s) ∉ range a := by
  obtain ⟨ψ', hψc, hl⟩ := exists_inv_Icc h.1 h.2.1
  have hW : a ⁻¹' (ψ '' Ioo (-1) 1) ∈ 𝓝 (1 : unitInterval) :=
    (h.2.2.preimage ha.1).mem_nhds (by
      show a 1 ∈ ψ '' Ioo (-1) 1
      rw [heq]
      exact mem_image_of_mem ψ hq)
  obtain ⟨t₀, ht₀, hsub⟩ := exists_Ioc_subset_of_mem_nhds hW ⟨0, zero_lt_one⟩
  have hsub' : ψ '' Ioo (-1) 1 ⊆ ψ '' Icc (-1) 1 := image_mono Ioo_subset_Icc_self
  let c : unitInterval → ℝ := fun t => ψ' (a t)
  have hψa : ∀ t ∈ Ioc t₀ 1, ψ (c t) = a t := by
    intro t ht
    obtain ⟨x, hx, hxe⟩ := hsub ht
    show ψ (ψ' (a t)) = a t
    rw [← hxe, hl (Ioo_subset_Icc_self hx)]
  have hcc : ContinuousOn c (Ioo t₀ 1) :=
    hψc.comp ha.1.continuousOn fun t ht => hsub' (hsub (Ioo_subset_Ioc_self ht))
  have hne : ∀ t ∈ Ioo t₀ 1, c t ≠ q' := fun t ht he => by
    have h1 := hψa t (Ioo_subset_Ioc_self ht)
    rw [he, ← heq] at h1
    exact ht.2.ne (ha.2 h1.symm)
  have hpre : IsPreconnected (c '' Ioo t₀ 1) := isPreconnected_Ioo.image c hcc
  have hsplit : c '' Ioo t₀ 1 ⊆ Iio q' ∪ Ioi q' := by
    rintro _ ⟨t, ht, rfl⟩
    exact (lt_or_gt_of_ne (hne t ht)).imp id id
  have hlt : t₀ < 1 := ht₀
  obtain ⟨t₁, ht₁0, ht₁1⟩ := exists_between hlt
  have hA : IsClosed (a '' Iic t₁) := (isClosed_Iic.isCompact.image ha.1).isClosed
  have hq1 : ψ q' ∉ a '' Iic t₁ := by
    rintro ⟨t, ht, he⟩
    have h1 : t = 1 := ha.2 (he.trans heq.symm)
    rw [h1] at ht
    exact absurd ht (not_le.mpr ht₁1)
  have hcont : ContinuousAt ψ q' :=
    h.1.continuousAt (Icc_mem_nhds hq.1 hq.2)
  have hev : ∀ᶠ x in 𝓝 q', ψ x ∉ a '' Iic t₁ ∧ x ∈ Ioo (-1 : ℝ) 1 :=
    (hcont.eventually (hA.isOpen_compl.mem_nhds hq1)).and (Ioo_mem_nhds hq.1 hq.2)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  have hfree : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → (∀ t ∈ Ioo t₀ 1, σ * (c t - q') ≤ 0) →
      ∃ r > 0, ∀ s ∈ Ioc 0 r, q' + σ * s ∈ Ioo (-1 : ℝ) 1 ∧ ψ (q' + σ * s) ∉ range a := by
    intro σ hσ hside
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    refine ⟨δ / 2, half_pos hδ, fun s hs => ?_⟩
    have hd : q' + σ * s ∈ Metric.ball q' δ := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul]
      have : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
      rw [this, one_mul, abs_of_pos hs.1]
      linarith [hs.2]
    obtain ⟨h1, h2⟩ := hball _ hd
    refine ⟨h2, ?_⟩
    rintro ⟨t, he⟩
    have ht : t₁ < t := by
      by_contra hn
      exact h1 ⟨t, not_lt.mp hn, he⟩
    by_cases ht1 : t = 1
    · rw [ht1, heq] at he
      have h3 := h.2.1 (Ioo_subset_Icc_self hq) (Ioo_subset_Icc_self h2) he
      have h4 : σ * s = 0 := by linarith
      rcases mul_eq_zero.mp h4 with h5 | h5
      · rcases hσ with rfl | rfl <;> norm_num at h5
      · exact hs.1.ne' h5
    · have ht2 : t ∈ Ioo t₀ 1 := ⟨ht₁0.trans ht, lt_of_le_of_ne unitInterval.le_one' ht1⟩
      have h6 : c t = q' + σ * s := by
        show ψ' (a t) = _
        rw [he, hl (Ioo_subset_Icc_self h2)]
      have h7 := hside t ht2
      rw [h6] at h7
      have h8 : σ * (q' + σ * s - q') = s := by
        rw [add_sub_cancel_left, ← mul_assoc, hσ2, one_mul]
      linarith [hs.1]
  have hdis : Disjoint (Iio q') (Ioi q') :=
    Set.disjoint_left.mpr fun _ h1 h2 => lt_asymm (Set.mem_Iio.mp h1) (Set.mem_Ioi.mp h2)
  rcases (isPreconnected_iff_subset_of_disjoint.mp hpre) _ _ isOpen_Iio isOpen_Ioi hsplit
    (by rw [hdis.inter_eq]; simp) with h1 | h1
  · refine ⟨1, Or.inl rfl, hfree 1 (Or.inl rfl) fun t ht => ?_⟩
    have : c t < q' := h1 (mem_image_of_mem c ht)
    linarith
  · refine ⟨-1, Or.inr rfl, hfree (-1) (Or.inr rfl) fun t ht => ?_⟩
    have : q' < c t := h1 (mem_image_of_mem c ht)
    linarith
end IsCurveChart
omit [T2Space X] in
theorem exists_arc_join {a b : unitInterval → X} (ha : IsArcMap a) (hb : IsArcMap b) (h : a 1 = b 0)
    (hm : ∀ s t, a s = b t → s = 1 ∧ t = 0) :
    ∃ c : unitInterval → X, IsArcMap c ∧ range c = range a ∪ range b ∧ c 0 = a 0 ∧ c 1 = b 1 := by
  let p : Path (a 0) (a 1) := ⟨⟨a, ha.1⟩, rfl, rfl⟩
  let p' : Path (a 1) (b 1) := ⟨⟨b, hb.1⟩, h.symm, rfl⟩
  refine ⟨p.trans p', ⟨(p.trans p').continuous, ?_⟩, ?_, (p.trans p').source,
    (p.trans p').target⟩
  · have hp : ∀ t, p t = a t := fun _ => rfl
    have hp' : ∀ t, p' t = b t := fun _ => rfl
    intro s t he
    rw [Path.trans_apply, Path.trans_apply] at he
    by_cases hs : s.1 ≤ 1 / 2 <;> by_cases ht : t.1 ≤ 1 / 2
    · simp only [hs, ht, ↓reduceDIte, hp] at he
      have h1 := congrArg Subtype.val (ha.2 he)
      simp only at h1
      exact Subtype.ext (by linarith)
    · simp only [hs, ht, ↓reduceDIte, hp, hp'] at he
      have h1 := congrArg Subtype.val (hm _ _ he).2
      simp only at h1
      have h2 : (0 : unitInterval).1 = 0 := rfl
      exact absurd ht (by rw [not_le]; linarith)
    · simp only [hs, ht, ↓reduceDIte, hp', hp] at he
      have h1 := congrArg Subtype.val (hm _ _ he.symm).2
      simp only at h1
      have h2 : (0 : unitInterval).1 = 0 := rfl
      exact absurd hs (by rw [not_le]; linarith)
    · simp only [hs, ht, ↓reduceDIte, hp'] at he
      have h1 := congrArg Subtype.val (hb.2 he)
      simp only at h1
      exact Subtype.ext (by linarith)
  · rw [Path.trans_range]
    rfl
private noncomputable def toReal (a : unitInterval → X) (t : ℝ) : X := a (projIcc 0 1 zero_le_one t)
omit [TopologicalSpace X] [T2Space X] in
private theorem toReal_coe (a : unitInterval → X) (t : unitInterval) : toReal a t.1 = a t := by
  rw [toReal, projIcc_val]
private theorem isOpen_range_of_circle {f : Circle → X} (hf : Continuous f)
    (hi : Function.Injective f) (hch : ∀ x : X, ∃ ψ : ℝ → X, IsCurveChart ψ ∧ x ∈ ψ '' Ioo (-1) 1) :
    IsOpen (range f) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨w, rfl⟩
  obtain ⟨χ, hχ, s, hs, hse⟩ := hch (f w)
  let F : ℝ → X := fun r => f (w * Circle.exp r)
  have hFc : Continuous F := hf.comp (continuous_const.mul Circle.exp.continuous)
  have hF0 : F 0 = f w := by simp [F]
  have hpi := Real.two_le_pi
  have hFi : InjOn F (Icc (0 - 1) (0 + 1)) := by
    intro r hr r' hr' he
    have h1 : Circle.exp r = Circle.exp r' := mul_left_cancel (hi he)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h1
    have h2 : (m : ℝ) * (2 * Real.pi) = r - r' := by linarith
    have h3 : |r - r'| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [hr.1, hr.2, hr'.1, hr'.2]
    by_contra hne
    have hm0 : m ≠ 0 := by
      rintro rfl
      apply hne
      simp only [Int.cast_zero, zero_mul] at h2
      linarith
    have h4 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    have h5 : |r - r'| = |(m : ℝ)| * (2 * Real.pi) := by
      rw [← h2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith
  have h1 := hχ.image_mem_nhds one_pos (t := 0) hFc.continuousOn hFi hs (by rw [hF0, hse])
  rw [hF0] at h1
  refine mem_of_superset h1 ?_
  rintro _ ⟨r, -, rfl⟩
  exact ⟨_, rfl⟩
private theorem circle_of_two_arcs [CompactSpace X] [ConnectedSpace X] {a b : unitInterval → X}
    (ha : IsArcMap a) (hb : IsArcMap b) (h0 : a 0 = b 0) (h1 : a 1 = b 1)
    (hm : ∀ s t, a s = b t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1))
    (hch : ∀ x : X, ∃ ψ : ℝ → X, IsCurveChart ψ ∧ x ∈ ψ '' Ioo (-1) 1) : Nonempty (Circle ≃ₜ X) := by
  obtain ⟨φ⟩ := oArc_of_two_arcs ha hb h0 h1 hm
  let f : Circle → X := fun w => (φ w).1
  have hfc : Continuous f := continuous_subtype_val.comp φ.continuous
  have hfi : Function.Injective f := fun w w' he => φ.injective (Subtype.ext he)
  have hr : range f = range a ∪ range b := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact (φ w).2
    · intro hx
      exact ⟨φ.symm ⟨x, hx⟩, by simp [f]⟩
  have hO := isOpen_range_of_circle hfc hfi hch
  have hC : IsClosed (range f) := (isCompact_range hfc).isClosed
  have hu : range f = univ := IsClopen.eq_univ ⟨hC, hO⟩ (range_nonempty f)
  exact ⟨φ.trans ((Homeomorph.setCongr (hr.symm.trans hu)).trans (Homeomorph.Set.univ X))⟩
private theorem extend_arc [CompactSpace X] [ConnectedSpace X]
    (hch : ∀ x : X, ∃ ψ : ℝ → X, IsCurveChart ψ ∧ x ∈ ψ '' Ioo (-1) 1) {N : Set X}
    (hN : ∀ x : X, ∃ ψ : ℝ → X, IsCurveChart ψ ∧ x ∈ ψ '' Ioo (-1) 1 ∧ ψ (-1) ∈ N ∧ ψ 1 ∈ N)
    {a : unitInterval → X} (ha : IsArcMap a) :
    Nonempty (Circle ≃ₜ X) ∨ ∃ a', IsArcMap a' ∧ range a ⊆ range a' ∧ ∃ y ∈ N, y ∉ range a ∧
      y ∈ range a' := by
  obtain ⟨ψ, hψ, ⟨q', hq', hqe⟩, hN1, hN2⟩ := hN (a 1)
  obtain ⟨σ, hσ, r, hr, hfree⟩ := hψ.exists_free_side ha hq' hqe.symm
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let L : ℝ := 1 - σ * q'
  have hL : 0 < L := by
    rcases hσ with rfl | rfl
    · show 0 < 1 - 1 * q'
      linarith [hq'.2]
    · show 0 < 1 - -1 * q'
      linarith [hq'.1]
  let seg : ℝ → X := fun s => ψ (q' + σ * s)
  have hmem : ∀ s ∈ Icc 0 L, q' + σ * s ∈ Icc (-1 : ℝ) 1 := by
    intro s hs
    have h1 := hs.1
    have h2 : s ≤ 1 - σ * q' := hs.2
    have hq1 := hq'.1
    have hq2 := hq'.2
    rcases hσ with rfl | rfl
    · constructor <;> linarith
    · constructor <;> linarith
  have hsegc : ContinuousOn seg (Icc 0 L) :=
    hψ.1.comp (by fun_prop) hmem
  have hsegi : InjOn seg (Icc 0 L) := by
    intro s hs s' hs' he
    have h1 := hψ.2.1 (hmem s hs) (hmem s' hs') he
    have h2 : σ * s = σ * s' := by linarith
    have h3 : σ * (σ * s) = σ * (σ * s') := by rw [h2]
    rwa [← mul_assoc, ← mul_assoc, hσ2, one_mul, one_mul] at h3
  have hseg0 : seg 0 = a 1 := by
    show ψ (q' + σ * 0) = a 1
    rw [mul_zero, add_zero]
    exact hqe
  have hsegL : seg L ∈ N := by
    have h1 : q' + σ * L = σ := by
      show q' + σ * (1 - σ * q') = σ
      have : σ * (1 - σ * q') = σ - σ * σ * q' := by ring
      rw [this, hσ2]
      ring
    show ψ (q' + σ * L) ∈ N
    rw [h1]
    rcases hσ with rfl | rfl
    · exact hN2
    · exact hN1
  let r' := min r L
  have hr' : 0 < r' := lt_min hr hL
  have hr'L : r' ≤ L := min_le_right _ _
  have hAcl : IsClosed (range a) := (isCompact_range ha.1).isClosed
  have hB : IsCompact (Icc r' L ∩ seg ⁻¹' range a) := by
    have hcl : IsClosed (Icc r' L ∩ seg ⁻¹' range a) :=
      (hsegc.mono (Icc_subset_Icc_left hr'.le)).preimage_isClosed_of_isClosed isClosed_Icc hAcl
    exact isCompact_Icc.of_isClosed_subset hcl inter_subset_left
  have hnear : ∀ s ∈ Ioc 0 r', seg s ∉ range a := fun s hs =>
    (hfree s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩).2
  have hsmall : ∀ u : unitInterval, 0 ≤ L * u.1 ∧ L * u.1 ≤ L := fun u => by
    constructor
    · exact mul_nonneg hL.le u.2.1
    · nlinarith [u.2.2]
  by_cases hemp : (Icc r' L ∩ seg ⁻¹' range a).Nonempty
  · left
    obtain ⟨s₀, ⟨hs₀, hs₀a⟩, hleast⟩ := hB.exists_isLeast hemp
    have hs0pos : 0 < s₀ := lt_of_lt_of_le hr' hs₀.1
    have hbefore : ∀ s ∈ Ioo 0 s₀, seg s ∉ range a := by
      intro s hs hin
      by_cases hsr : s ≤ r'
      · exact hnear s ⟨hs.1, hsr⟩ hin
      · have := hleast ⟨⟨(not_le.mp hsr).le, hs.2.le.trans hs₀.2⟩, hin⟩
        exact absurd hs.2 (not_lt.mpr this)
    have hsL : Icc 0 s₀ ⊆ Icc 0 L := Icc_subset_Icc_right hs₀.2
    obtain ⟨t, ht⟩ := hs₀a
    have ht1 : t ≠ 1 := by
      rintro rfl
      have := hsegi (right_mem_Icc.mpr hL.le |> fun _ => (⟨le_rfl, hL.le⟩ : (0 : ℝ) ∈ Icc 0 L))
        (⟨hs0pos.le, hs₀.2⟩ : s₀ ∈ Icc 0 L) (hseg0.trans ht)
      exact hs0pos.ne this
    have ht0 : t = 0 := by
      by_contra ht0
      have hpos : 0 < t.1 := lt_of_le_of_ne t.2.1 fun h => ht0 (Subtype.ext h.symm)
      have hlt : t.1 < 1 := lt_of_le_of_ne t.2.2 fun h => ht1 (Subtype.ext h)
      obtain ⟨χ, hχ, s, hs, hse⟩ := hch (a t)
      let ε := min t.1 (1 - t.1)
      have hε : 0 < ε := lt_min hpos (by linarith)
      have hε1 : ε ≤ t.1 := min_le_left _ _
      have hε2 : ε ≤ 1 - t.1 := min_le_right _ _
      have hI : Icc (t.1 - ε) (t.1 + ε) ⊆ Icc (0 : ℝ) 1 :=
        Icc_subset_Icc (by linarith) (by linarith)
      have hfc : ContinuousOn (toReal a) (Icc (t.1 - ε) (t.1 + ε)) :=
        (ha.1.comp continuous_projIcc).continuousOn
      have hfi : InjOn (toReal a) (Icc (t.1 - ε) (t.1 + ε)) := by
        intro x hx y hy he
        have h1 := ha.2 he
        have h2 := congrArg Subtype.val h1
        rwa [projIcc_of_mem zero_le_one (hI hx), projIcc_of_mem zero_le_one (hI hy)] at h2
      have hnh := hχ.image_mem_nhds hε hfc hfi hs (by rw [toReal_coe, hse])
      rw [toReal_coe, ht] at hnh
      have hcl : seg s₀ ∈ closure (seg '' Ioo 0 s₀) := by
        refine ContinuousOn.image_closure (s := Ioo 0 s₀) ?_ ?_
        · rw [closure_Ioo hs0pos.ne]
          exact hsegc.mono hsL
        · exact mem_image_of_mem seg (by
            rw [closure_Ioo hs0pos.ne]
            exact ⟨hs0pos.le, le_rfl⟩)
      obtain ⟨_, hz, s', hs', rfl⟩ := mem_closure_iff_nhds.mp hcl _ hnh
      refine hbefore s' hs' ?_
      obtain ⟨x, -, hx⟩ := hz
      exact ⟨_, hx⟩
    subst ht0
    let b : unitInterval → X := fun u => seg (s₀ * (1 - u.1))
    have hbmem : ∀ u : unitInterval, s₀ * (1 - u.1) ∈ Icc 0 s₀ := fun u =>
      ⟨mul_nonneg hs0pos.le (by linarith [u.2.2]), by nlinarith [u.2.1]⟩
    have hb : IsArcMap b := by
      refine ⟨hsegc.comp_continuous (by fun_prop) fun u => hsL (hbmem u), fun u v he => ?_⟩
      have h1 := hsegi (hsL (hbmem u)) (hsL (hbmem v)) he
      have h2 : 1 - u.1 = 1 - v.1 := mul_left_cancel₀ hs0pos.ne' h1
      exact Subtype.ext (by linarith)
    refine circle_of_two_arcs ha hb ?_ ?_ ?_ hch
    · show a 0 = seg (s₀ * (1 - (0 : ℝ)))
      rw [sub_zero, mul_one, ht]
    · show a 1 = seg (s₀ * (1 - (1 : ℝ)))
      rw [sub_self, mul_zero, hseg0]
    · intro v u he
      have hu0 : u = 0 ∨ u = 1 := by
        by_contra hn
        push Not at hn
        have h1 : 0 < u.1 := lt_of_le_of_ne u.2.1 fun h => hn.1 (Subtype.ext h.symm)
        have h2 : u.1 < 1 := lt_of_le_of_ne u.2.2 fun h => hn.2 (Subtype.ext h)
        refine hbefore _ ⟨mul_pos hs0pos (by linarith), ?_⟩ ⟨v, he⟩
        nlinarith
      rcases hu0 with rfl | rfl
      · left
        refine ⟨ha.2 ?_, rfl⟩
        rw [he]
        show seg (s₀ * (1 - (0 : ℝ))) = a 0
        rw [sub_zero, mul_one, ← ht]
      · right
        refine ⟨ha.2 ?_, rfl⟩
        rw [he]
        show seg (s₀ * (1 - (1 : ℝ))) = a 1
        rw [sub_self, mul_zero, hseg0]
  · right
    have hoff : ∀ s ∈ Ioc 0 L, seg s ∉ range a := by
      intro s hs hin
      by_cases hsr : s ≤ r'
      · exact hnear s ⟨hs.1, hsr⟩ hin
      · exact hemp ⟨s, ⟨(not_le.mp hsr).le, hs.2⟩, hin⟩
    let b : unitInterval → X := fun u => seg (L * u.1)
    have hb : IsArcMap b := by
      refine ⟨hsegc.comp_continuous (by fun_prop) fun u => hsmall u, fun u v he => ?_⟩
      have h1 := hsegi (hsmall u) (hsmall v) he
      exact Subtype.ext (mul_left_cancel₀ hL.ne' h1)
    have hb0 : b 0 = a 1 := by
      show seg (L * (0 : ℝ)) = a 1
      rw [mul_zero, hseg0]
    obtain ⟨c, hc, hrc, -, -⟩ := exists_arc_join ha hb hb0.symm (fun s t he => by
      have ht : t = 0 := by
        by_contra hn
        have h1 : 0 < t.1 := lt_of_le_of_ne t.2.1 fun h => hn (Subtype.ext h.symm)
        exact hoff _ ⟨mul_pos hL h1, (hsmall t).2⟩ ⟨s, he⟩
      subst ht
      exact ⟨ha.2 (he.trans hb0), rfl⟩)
    refine ⟨c, hc, hrc ▸ subset_union_left, seg L, hsegL, hoff L ⟨hL, le_rfl⟩, ?_⟩
    rw [hrc]
    refine Or.inr ⟨1, ?_⟩
    show seg (L * (1 : ℝ)) = seg L
    rw [mul_one]
theorem exists_homeomorph_circle [CompactSpace X] [ConnectedSpace X]
    (hch : ∀ x : X, ∃ ψ, IsCurveChart ψ ∧ x ∈ ψ '' Ioo (-1) 1) : Nonempty (Circle ≃ₜ X) := by
  classical
  choose ψ hψ hmem using hch
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x => ψ x '' Ioo (-1) 1)
    (fun x _ => (hψ x).2.2.mem_nhds (hmem x))
  have hcov : ∀ x, ∃ y ∈ t, x ∈ ψ y '' Ioo (-1) 1 := fun x => by
    have := ht.2 (mem_univ x)
    simpa using this
  let N : Set X := ⋃ y ∈ t, {ψ y (-1), ψ y 1}
  have hNfin : N.Finite := t.finite_toSet.biUnion fun _ _ => by simp
  have hN : ∀ x, ∃ χ, IsCurveChart χ ∧ x ∈ χ '' Ioo (-1) 1 ∧ χ (-1) ∈ N ∧ χ 1 ∈ N := fun x => by
    obtain ⟨y, hy, hx⟩ := hcov x
    exact ⟨ψ y, hψ y, hx, mem_biUnion hy (Or.inl rfl), mem_biUnion hy (Or.inr rfl)⟩
  have hch : ∀ x : X, ∃ χ, IsCurveChart χ ∧ x ∈ χ '' Ioo (-1) 1 := fun x => ⟨ψ x, hψ x, hmem x⟩
  have key : ∀ n : ℕ, ∀ a : unitInterval → X, IsArcMap a → (N \ range a).ncard = n →
      Nonempty (Circle ≃ₜ X) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a ha hn
      rcases extend_arc hch hN ha with h | ⟨a', ha', hsub, y, hyN, hy, hy'⟩
      · exact h
      · refine ih _ ?_ a' ha' rfl
        rw [← hn]
        refine ncard_lt_ncard ⟨fun z hz => ⟨hz.1, fun h => hz.2 (?_)⟩, fun h => ?_⟩
          (hNfin.subset sdiff_subset)
        · exact absurd (hsub h) hz.2
        · exact (h ⟨hyN, hy⟩).2 hy'
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let a₀ : unitInterval → X := fun u => ψ x₀ (2 * u.1 - 1)
  have ha₀ : IsArcMap a₀ := by
    have hmemI : ∀ u : unitInterval, 2 * u.1 - 1 ∈ Icc (-1 : ℝ) 1 := fun u => by
      constructor <;> linarith [u.2.1, u.2.2]
    refine ⟨(hψ x₀).1.comp_continuous (by fun_prop) hmemI, fun u v he => ?_⟩
    have h1 := (hψ x₀).2.1 (hmemI u) (hmemI v) he
    exact Subtype.ext (by linarith)
  exact key _ a₀ ha₀ rfl
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric
universe u v
theorem exists_homeomorph_image {S : Type u} {T : Type v} [TopologicalSpace S] [TopologicalSpace T]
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
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric
universe u v
variable {S : Type u} [TopologicalSpace S]
theorem exists_functions_of_homeomorph {T : Type v} [TopologicalSpace T] [Nonempty S] [Nonempty T]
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
theorem isInteriorPoint_of_chart {U : Set S} {O : Set ℂ} {j : S → ℂ} {k : ℂ → S} (hU : IsOpen U)
    (hO : IsOpen O) (hj : ContinuousOn j U) (hk : ContinuousOn k (O ∩ halfPlane))
    (hm : MapsTo j U (O ∩ halfPlane)) (hk' : MapsTo k (O ∩ halfPlane) U) (hl : LeftInvOn k j U)
    (hr : LeftInvOn j k (O ∩ halfPlane)) {y : S} (hy : y ∈ U) (hre : 0 < (j y).re) :
    IsInteriorPoint y := by
  have hopen : IsOpen (O ∩ {z : ℂ | 0 < z.re}) :=
    hO.inter (isOpen_lt continuous_const Complex.continuous_re)
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hopen (j y) ⟨(hm hy).1, hre⟩
  have hsub : ball (j y) ρ ⊆ O ∩ halfPlane := fun z hz =>
    ⟨(hball hz).1, (show 0 < z.re from (hball hz).2).le⟩
  have hW : IsOpen (U ∩ j ⁻¹' ball (j y) ρ) := hj.isOpen_inter_preimage hU isOpen_ball
  have hkm : k '' ball (j y) ρ = U ∩ j ⁻¹' ball (j y) ρ := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨hk' (hsub hz), ?_⟩
      show j (k z) ∈ ball (j y) ρ
      rwa [hr (hsub hz)]
    · rintro ⟨h1, h2⟩
      exact ⟨j p, h2, hl h1⟩
  obtain ⟨E, -⟩ := exists_homeomorph_image (hk.mono hsub)
    (hj.mono (by rw [hkm]; exact inter_subset_left)) (hr.mono hsub)
  obtain ⟨b⟩ := exists_homeomorph_ball (j y) hρ
  refine ⟨_, hW, ⟨hy, mem_ball_self hρ⟩, ⟨?_⟩⟩
  exact (Homeomorph.setCongr hkm.symm).trans (E.symm.trans b)
theorem not_isInteriorPoint_of_chart {U : Set S} {O : Set ℂ} {j : S → ℂ} (hU : IsOpen U)
    (hj : ContinuousOn j U) (hm : MapsTo j U (O ∩ halfPlane)) (hinj : InjOn j U) {y : S}
    (hy : y ∈ U) (hre : (j y).re = 0) : ¬ IsInteriorPoint y := by
  rintro ⟨W, hW, hyW, ⟨f⟩⟩
  have : Nonempty S := ⟨y⟩
  obtain ⟨b⟩ := exists_homeomorph_ball (0 : ℂ) one_pos
  obtain ⟨a, a', h1, h2, h3, h4, h5, h6⟩ := exists_functions_of_homeomorph (b.trans f.symm)
  have hD : IsOpen (ball (0 : ℂ) 1 ∩ a ⁻¹' U) := h1.isOpen_inter_preimage isOpen_ball hU
  have hG : ContinuousOn (j ∘ a) (ball (0 : ℂ) 1 ∩ a ⁻¹' U) :=
    hj.comp (h1.mono inter_subset_left) fun z hz => hz.2
  have hGi : InjOn (j ∘ a) (ball (0 : ℂ) 1 ∩ a ⁻¹' U) := fun z hz w hw he =>
    h5.injOn hz.1 hw.1 (hinj hz.2 hw.2 he)
  have hopen := isOpen_image_of_injOn hD hG hGi
  have hmem : j y ∈ (j ∘ a) '' (ball (0 : ℂ) 1 ∩ a ⁻¹' U) := by
    refine ⟨a' y, ⟨h4 hyW, ?_⟩, ?_⟩
    · show a (a' y) ∈ U
      rwa [h6 hyW]
    · show j (a (a' y)) = j y
      rw [h6 hyW]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen _ hmem
  have hz : j y - ((ε / 2 : ℝ) : ℂ) ∈ ball (j y) ε := by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  obtain ⟨v, hv, he⟩ := hball hz
  have hH : 0 ≤ ((j ∘ a) v).re := (hm hv.2).2
  rw [he, Complex.sub_re, hre, Complex.ofReal_re] at hH
  linarith
theorem isClosed_bd (S : Type u) [TopologicalSpace S] : IsClosed (bd S) := by
  rw [← isOpen_compl_iff]
  refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  have hx' : IsInteriorPoint x := not_not.mp hx
  obtain ⟨U, hU, hxU, ⟨f⟩⟩ := hx'
  exact ⟨U, fun y hy hn => hn ⟨U, hU, hy, ⟨f⟩⟩, hU, hxU⟩
theorem exists_boundary_chart {x : S} (hx : IsManifoldPoint x) (hb : x ∈ bd S) :
    ∃ (ψ : ℝ → S) (W : Set S), ContinuousOn ψ (Icc (-1) 1) ∧ InjOn ψ (Icc (-1) 1) ∧ IsOpen W ∧
      x ∈ W ∧ ψ '' Ioo (-1) 1 = W ∩ bd S ∧ ψ '' Icc (-1) 1 ⊆ bd S := by
  obtain ⟨U, O, j, k, hU, hO, hxU, hj, hk, hm, hk', hl, hr⟩ := hx.exists_chart
  have hre : (j x).re = 0 := by
    refine le_antisymm (not_lt.mp fun h => hb ?_) (hm hxU).2
    exact isInteriorPoint_of_chart hU hO hj hk hm hk' hl hr hxU h
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hO _ (hm hxU).1
  let c : ℝ → ℂ := fun s => j x + (((ρ / 2) * s : ℝ) : ℂ) * Complex.I
  have hcn : ∀ s : ℝ, ‖c s - j x‖ = ρ / 2 * |s| := fun s => by
    simp only [c, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_mul]
    rw [abs_of_pos (half_pos hρ)]
  have hcre : ∀ s : ℝ, (c s).re = 0 := fun s => by
    simp [c, hre]
  have hcO : ∀ s ∈ Icc (-1 : ℝ) 1, c s ∈ O ∩ halfPlane := fun s hs => by
    refine ⟨hball ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, hcn]
      have h1 : |s| ≤ 1 := abs_le.mpr hs
      nlinarith
    · show 0 ≤ (c s).re
      rw [hcre]
  have hcc : Continuous c := by fun_prop
  have hci : Function.Injective c := fun s s' he => by
    have h1 : ((ρ / 2) * s : ℝ) = (ρ / 2) * s' := by
      have h2 : (((ρ / 2) * s : ℝ) : ℂ) * Complex.I = (((ρ / 2) * s' : ℝ) : ℂ) * Complex.I :=
        add_left_cancel he
      exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h2)
    exact mul_left_cancel₀ (half_pos hρ).ne' h1
  have hbd : ∀ s ∈ Icc (-1 : ℝ) 1, k (c s) ∈ bd S := by
    intro s hs
    refine not_isInteriorPoint_of_chart hU hj hm hl.injOn (hk' (hcO s hs)) ?_
    rw [hr (hcO s hs), hcre]
  refine ⟨k ∘ c, U ∩ j ⁻¹' ball (j x) (ρ / 2), hk.comp hcc.continuousOn hcO, ?_,
    hj.isOpen_inter_preimage hU isOpen_ball, ⟨hxU, mem_ball_self (half_pos hρ)⟩, ?_, ?_⟩
  · intro s hs s' hs' he
    exact hci ((show LeftInvOn j k (O ∩ halfPlane) from hr).injOn (hcO s hs) (hcO s' hs') he)
  · ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hs' := Ioo_subset_Icc_self hs
      refine ⟨⟨hk' (hcO s hs'), ?_⟩, hbd s hs'⟩
      show j (k (c s)) ∈ ball (j x) (ρ / 2)
      rw [hr (hcO s hs'), mem_ball, dist_eq_norm, hcn]
      have h1 : |s| < 1 := abs_lt.mpr hs
      nlinarith [half_pos hρ]
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hyre : (j y).re = 0 := by
        refine le_antisymm (not_lt.mp fun h => h3 ?_) (hm h1).2
        exact isInteriorPoint_of_chart hU hO hj hk hm hk' hl hr h1 h
      have hd : ‖j y - j x‖ < ρ / 2 := by
        have : j y ∈ ball (j x) (ρ / 2) := h2
        rwa [mem_ball, dist_eq_norm] at this
      let s : ℝ := (j y - j x).im / (ρ / 2)
      have hρ2 := half_pos hρ
      have hcs : c s = j y := by
        refine Complex.ext ?_ ?_
        · rw [hcre, hyre]
        · simp only [c, s, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
            Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero, Complex.sub_im]
          field_simp
          ring
      have hsa : |s| < 1 := by
        have h4 := hcn s
        rw [hcs] at h4
        rw [h4] at hd
        nlinarith
      refine ⟨s, abs_lt.mp hsa, ?_⟩
      show k (c s) = y
      rw [hcs]
      exact hl h1
  · rintro _ ⟨s, hs, rfl⟩
    exact hbd s hs
theorem cuff_statement : CuffStatement.{u} := by
  classical
  intro S _ hS
  obtain ⟨hcpt, ht2, hman⟩ := hS
  have hcl := isClosed_bd S
  refine ⟨hcl, ?_, ?_⟩
  · have hchart : ∀ x : bd S, ∃ W : Set S, IsOpen W ∧ x.1 ∈ W ∧
        W ∩ bd S ⊆ connectedComponentIn (bd S) x.1 := by
      rintro ⟨x, hx⟩
      obtain ⟨ψ, W, hc, -, hW, hxW, he, hsub⟩ := exists_boundary_chart (hman x) hx
      refine ⟨W, hW, hxW, ?_⟩
      rw [← he]
      have hmem : x ∈ ψ '' Ioo (-1) 1 := he ▸ ⟨hxW, hx⟩
      exact ((isPreconnected_Ioo).image ψ (hc.mono Ioo_subset_Icc_self)).subset_connectedComponentIn
        hmem ((image_mono Ioo_subset_Icc_self).trans hsub)
    choose W hWo hxW hWsub using hchart
    obtain ⟨t, ht⟩ := hcl.isCompact.elim_finite_subcover (fun x => W x) (fun x => hWo x)
      (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxW _⟩)
    refine (t.finite_toSet.image fun x => connectedComponentIn (bd S) x.1).subset ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hxt, hyW⟩ := mem_iUnion₂.mp (ht hy)
    exact ⟨x, hxt, connectedComponentIn_eq (hWsub x ⟨hyW, hy⟩)⟩
  · rintro _ ⟨x, hx, rfl⟩
    set C := connectedComponentIn (bd S) x with hC
    have hxC : x ∈ C := mem_connectedComponentIn hx
    have hCsub : C ⊆ bd S := connectedComponentIn_subset _ _
    have hCcl : IsClosed C := by
      refine isClosed_of_closure_subset ?_
      exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure hxC) (closure_minimal hCsub hcl)
    have : CompactSpace C := isCompact_iff_compactSpace.mp hCcl.isCompact
    have : ConnectedSpace C := isConnected_iff_connectedSpace.mp ⟨⟨x, hxC⟩,
      isPreconnected_connectedComponentIn⟩
    refine exists_homeomorph_circle fun y => ?_
    obtain ⟨ψ, W, hc, hi, hW, hyW, he, hsub⟩ := exists_boundary_chart (hman y.1) (hCsub y.2)
    have hIcc : ψ '' Icc (-1) 1 ⊆ C := by
      obtain ⟨s, hs, hse⟩ : y.1 ∈ ψ '' Ioo (-1) 1 := he ▸ ⟨hyW, hCsub y.2⟩
      have h1 : IsPreconnected (ψ '' Icc (-1) 1) := isPreconnected_Icc.image ψ hc
      have h2 := h1.subset_connectedComponentIn ⟨s, Ioo_subset_Icc_self hs, hse⟩ hsub
      have h3 : connectedComponentIn (bd S) y.1 = C := (connectedComponentIn_eq y.2).symm
      rwa [h3] at h2
    have hm1 : (-1 : ℝ) ≤ 1 := by norm_num
    let cl : ℝ → ℝ := fun s => (projIcc (-1) 1 hm1 s).1
    have hcl1 : ∀ s, cl s ∈ Icc (-1 : ℝ) 1 := fun s => (projIcc (-1) 1 hm1 s).2
    have hcl2 : ∀ s ∈ Icc (-1 : ℝ) 1, cl s = s := fun s hs => by
      show (projIcc (-1) 1 hm1 s).1 = s
      rw [projIcc_of_mem hm1 hs]
    have hclc : Continuous cl := continuous_subtype_val.comp continuous_projIcc
    let χ : ℝ → C := fun s => ⟨ψ (cl s), hIcc (mem_image_of_mem ψ (hcl1 s))⟩
    refine ⟨χ, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact (Continuous.subtype_mk (hc.comp_continuous hclc hcl1) _).continuousOn
    · intro s hs s' hs' he
      have h1 : ψ (cl s) = ψ (cl s') := congrArg Subtype.val he
      rw [hcl2 s hs, hcl2 s' hs'] at h1
      exact hi hs hs' h1
    · have heq : χ '' Ioo (-1) 1 = Subtype.val ⁻¹' W := by
        ext p
        constructor
        · rintro ⟨s, hs, rfl⟩
          have h1 : ψ s ∈ ψ '' Ioo (-1) 1 := mem_image_of_mem ψ hs
          rw [he] at h1
          show ψ (cl s) ∈ W
          rw [hcl2 s (Ioo_subset_Icc_self hs)]
          exact h1.1
        · intro hp
          have h1 : p.1 ∈ ψ '' Ioo (-1) 1 := by
            rw [he]
            exact ⟨hp, hCsub p.2⟩
          obtain ⟨s, hs, hse⟩ := h1
          refine ⟨s, hs, Subtype.ext ?_⟩
          show ψ (cl s) = p.1
          rw [hcl2 s (Ioo_subset_Icc_self hs), hse]
      rw [heq]
      exact hW.preimage continuous_subtype_val
    · have h1 : y.1 ∈ ψ '' Ioo (-1) 1 := by
        rw [he]
        exact ⟨hyW, hCsub y.2⟩
      obtain ⟨s, hs, hse⟩ := h1
      refine ⟨s, hs, Subtype.ext ?_⟩
      show ψ (cl s) = y.1
      rw [hcl2 s (Ioo_subset_Icc_self hs), hse]
end GraphMinor.Surface
end
section
namespace GraphMinor.GM20
open Set Topology GraphMinor.Surface GraphMinor.GM04 GraphMinor.GM18
universe u v w
variable {α : Type u} {β : Type v}
section Main
variable {Ω : Type*} [Preorder Ω] {X : GradedSurface} {F : CuffParam X.S} {Q Q' : Patchwork Ω α β}
  {A : Side X F Q} {A' : Side X F Q'} {ζn : X.S → Set X.S} {ζc : Set X.S → Set X.S} {K : ℕ}
  (H : InflationHyp A A' ζn ζc K) {R : (⊤ : SimpleGraph α).Subgraph}
  (hR : (Q'.deleteEdges (etaEdge A A' ζc '' Q.G.edgeSet)).IsRealization R)
  (hadj : ∀ x y, R.Adj x y → NodeEdge A A' ζn x y ∨ TermEdge A A' ζc x y)
  (hnode : ∀ n ∈ A.Γ.N, ∀ a ∈ ζn n, ∀ b ∈ ζn n, A'.Γ.sk.Adj a b →
    R.Adj (A'.h.node a) (A'.h.node b))
  (hterm : ∀ c' ∈ A'.Γ.C, Painting.IsBorder c' → c' ∉ ζc '' A.Γ.C → ∀ x y, (A'.M c').Adj x y →
    x ∉ A'.h.node '' A'.Γ.N → R.Adj x y)
include H in
theorem claim_12 {x y : α} (h : NodeEdge A A' ζn x y ∨ TermEdge A A' ζc x y) :
    ∃ u, x ∈ etaVert A A' ζn u ∧ y ∈ etaVert A A' ζn u := by
  rcases h with ⟨n, hn, a, ha, b, hb, rfl, rfl⟩ | ⟨Θ, hΘ, j, i, hni, hor⟩
  · exact ⟨A.h.node n, Or.inl ⟨n, hn, rfl, a, ha, rfl⟩, Or.inl ⟨n, hn, rfl, b, hb, rfl⟩⟩
  · obtain ⟨L, -, -, hpos, hstep, -, -⟩ := H.exists_lift' hΘ
    set C := A.C Θ hΘ
    set C' := A'.C Θ hΘ
    have hL : L (j + 1) = L j := by
      rcases hstep j with ⟨h₁, -⟩ | ⟨-, h₂⟩
      · exact h₁
      · exact absurd ⟨_, C.cell_mem _, h₂⟩ hni
    have hN : C.pos (L j) ∈ A.Γ.N ∩ Θ := ⟨C.mem_N _, C.mem_cuff _⟩
    have h₁ : C'.pos j ∈ ζn (C.pos (L j)) ∩ Θ := ⟨hpos j, C'.mem_cuff _⟩
    have h₂ : C'.pos (j + 1) ∈ ζn (C.pos (L j)) ∩ Θ := ⟨hL ▸ hpos (j + 1), C'.mem_cuff _⟩
    have hterm : ∀ {z : α}, (A'.π (C'.pos j))[i]? = some z →
        ∃ u, (A.π (C.pos (L j)))[i]? = some u := by
      intro z hz
      have hi := (List.getElem?_eq_some_iff.mp hz).1
      rw [(A'.labelled Θ hΘ).length_eq, ← (A.labelled Θ hΘ).length_eq (L j)] at hi
      exact ⟨_, List.getElem?_eq_getElem hi⟩
    rcases hor with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
    · obtain ⟨u, hu⟩ := hterm h₃
      exact ⟨u, Or.inr ⟨Θ, hΘ, _, hN, _, h₁, i, hu, h₃⟩, Or.inr ⟨Θ, hΘ, _, hN, _, h₂, i, hu, h₄⟩⟩
    · obtain ⟨u, hu⟩ := hterm h₃
      exact ⟨u, Or.inr ⟨Θ, hΘ, _, hN, _, h₂, i, hu, h₄⟩, Or.inr ⟨Θ, hΘ, _, hN, _, h₁, i, hu, h₃⟩⟩
include hR hterm H in
theorem same_of_step {Θ : Set X.S} (hΘ : Θ ∈ cuffs X.S) {j i : ℕ}
    (hni : (A'.C Θ hΘ).cell j ∉ ζc '' A.Γ.C) {x y : α}
    (hx : (A'.π ((A'.C Θ hΘ).pos j))[i]? = some x)
    (hy : (A'.π ((A'.C Θ hΘ).pos (j + 1)))[i]? = some y) : sameComponent R x y := by
  have hl := A'.link_of_ne hΘ (H.cell_ne_cut hΘ hni) hx hy
  have hxm := A'.mem_of_getElem? hΘ hx
  rcases hl with rfl | hl
  · have hV : x ∈ R.verts := by
      rw [hR.verts_eq]
      exact A'.h.border_subset _ ⟨(A'.C Θ hΘ).mem_N j, cuff_subset_bd hΘ ((A'.C Θ hΘ).mem_cuff j)⟩ hxm
    exact sameComponent_iff.mpr ⟨hV, hV, SimpleGraph.Reachable.refl _⟩
  · refine sameComponent_of_adj (hterm _ ((A'.C Θ hΘ).cell_mem j) (A'.isBorder_cell hΘ j) hni x y hl ?_)
    intro hmem
    exact Set.disjoint_left.mp (A'.h.border_disjoint _ ⟨(A'.C Θ hΘ).mem_N j,
      cuff_subset_bd hΘ ((A'.C Θ hΘ).mem_cuff j)⟩) hxm hmem
include hR hterm H in
theorem claim_9 {Θ : Set X.S} (hΘ : Θ ∈ cuffs X.S) {n n₁' n₂' : X.S} (hn : n ∈ A.Γ.N ∩ Θ)
    (h₁ : n₁' ∈ ζn n ∩ Θ) (h₂ : n₂' ∈ ζn n ∩ Θ) {i : ℕ} {x y : α} (hx : (A'.π n₁')[i]? = some x)
    (hy : (A'.π n₂')[i]? = some y) : sameComponent R x y := by
  obtain ⟨L, -, hmono, hpos, hstep, hlt, -⟩ := H.exists_lift' hΘ
  set C := A.C Θ hΘ
  set C' := A'.C Θ hΘ
  have hchain : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → L m₁ = L m₂ → ∀ {x y : α},
      (A'.π (C'.pos m₁))[i]? = some x → (A'.π (C'.pos m₂))[i]? = some y → sameComponent R x y := by
    intro m₁ m₂ hm
    induction m₂, hm using Nat.le_induction with
    | base =>
      intro _ x y hx hy
      rw [hx] at hy
      obtain rfl := Option.some.inj hy
      have hV : x ∈ R.verts := by
        rw [hR.verts_eq]
        exact A'.h.border_subset _ ⟨C'.mem_N m₁, cuff_subset_bd hΘ (C'.mem_cuff m₁)⟩
          (A'.mem_of_getElem? hΘ hx)
      exact sameComponent_iff.mpr ⟨hV, hV, SimpleGraph.Reachable.refl _⟩
    | succ m hm ih =>
      intro hL x y hx hy
      have h₃ : L m = L m₁ := le_antisymm (hL ▸ hmono (Nat.le_succ m)) (hmono hm)
      obtain ⟨z, hz⟩ := A'.exists_term hΘ (m' := m) hx
      have hni : C'.cell m ∉ ζc '' A.Γ.C := by
        rcases hstep m with ⟨-, h₄⟩ | ⟨h₄, -⟩
        · exact h₄
        · omega
      exact (ih h₃.symm hx hz).trans (same_of_step H hR hterm hΘ hni hz hy)
  obtain ⟨m₁, hm₁, rfl⟩ := C'.exists_pos n₁' ⟨H.infl.node_subset _ hn.1 h₁.1, h₁.2⟩
  obtain ⟨m₂, hm₂, rfl⟩ := C'.exists_pos n₂' ⟨H.infl.node_subset _ hn.1 h₂.1, h₂.2⟩
  have heq : L m₁ = L m₂ := by
    have h₃ := H.pos_eq_of_mem' hΘ hn.1 h₁.1 (hpos m₁)
    have h₄ := H.pos_eq_of_mem' hΘ hn.1 h₂.1 (hpos m₂)
    have h₅ := C.mod_eq_of_pos_eq (h₃.symm.trans h₄)
    rwa [Nat.mod_eq_of_lt (hlt m₁ hm₁), Nat.mod_eq_of_lt (hlt m₂ hm₂)] at h₅
  rcases le_total m₁ m₂ with h₃ | h₃
  · exact hchain h₃ heq hx hy
  · exact (hchain h₃ heq.symm hy hx).symm
include hR hterm H in
theorem claim_10 {Θ : Set X.S} (hΘ : Θ ∈ cuffs X.S) {n₁ n₂ n₁' n₂' : X.S} (hn₁ : n₁ ∈ A.Γ.N ∩ Θ)
    (hn₂ : n₂ ∈ A.Γ.N ∩ Θ) (h₁ : n₁' ∈ ζn n₁ ∩ Θ) (h₂ : n₂' ∈ ζn n₂ ∩ Θ) {i j : ℕ} {v x y : α}
    (hv₁ : (A.π n₁)[i]? = some v) (hv₂ : (A.π n₂)[j]? = some v) (hx : (A'.π n₁')[i]? = some x)
    (hy : (A'.π n₂')[j]? = some y) : sameComponent R x y := by
  set C := A.C Θ hΘ
  set C' := A'.C Θ hΘ
  let G : X.S → Prop := fun n ↦ ∀ n' ∈ ζn n ∩ Θ, ∀ (i : ℕ) (y : α), (A.π n)[i]? = some v →
    (A'.π n')[i]? = some y → sameComponent R x y
  obtain ⟨a, -, rfl⟩ := C.exists_pos n₁ hn₁
  obtain ⟨b, -, rfl⟩ := C.exists_pos n₂ hn₂
  have hb₁ := A.mem_of_getElem? hΘ hv₁
  have hb₂ := A.mem_of_getElem? hΘ hv₂
  have hmem : ∀ m, C.pos m ∈ A.Γ.N ∩ Θ := fun m ↦ ⟨C.mem_N m, C.mem_cuff m⟩
  have hbase : G (C.pos a) := by
    intro n' hn' i₂ y hi₂ hy₂
    obtain rfl := eq_of_getElem?_eq ((A.labelled Θ hΘ).nodup a) hi₂ hv₁
    exact claim_9 H hR hterm hΘ (hmem a) h₁ hn' hx hy₂
  have hG : G (C.pos b) := by
    refine A.walk hΘ G (a := a) ?_ ?_ hb₁ hb₂ hbase
    · intro k hk₁ hk₂ hk n' hn' i₂ y₂ hi₂ hy₂
      obtain ⟨i₁, hi₁⟩ := A.exists_getElem? hΘ hk₁
      obtain ⟨m', hm', hp₁, hp₂⟩ := H.border_cell_facts hΘ k
      obtain ⟨w, hw₁, hw₂⟩ := H.transfer_fwd hΘ hm' hi₁ hi₂
      exact (hk _ ⟨hp₁, C'.mem_cuff m'⟩ i₁ w hi₁ hw₁).trans
        (claim_9 H hR hterm hΘ (hmem _) ⟨hp₂, C'.mem_cuff _⟩ hn' hw₂ hy₂)
    · intro k hk₁ hk₂ hk n' hn' i₁ y₂ hi₁ hy₂
      obtain ⟨i₂, hi₂⟩ := A.exists_getElem? hΘ hk₂
      obtain ⟨m', hm', hp₁, hp₂⟩ := H.border_cell_facts hΘ k
      obtain ⟨w, hw₁, hw₂⟩ := H.transfer_fwd hΘ hm' hi₁ hi₂
      exact (hk _ ⟨hp₂, C'.mem_cuff _⟩ i₂ w hi₂ hw₂).trans
        (claim_9 H hR hterm hΘ (hmem _) ⟨hp₁, C'.mem_cuff m'⟩ hn' hw₁ hy₂)
  exact hG _ h₂ j y hv₂ hy
include hR hnode H in
theorem claim_8 {n a b : X.S} (hn : n ∈ A.Γ.N) (ha : a ∈ ζn n) (hb : b ∈ ζn n) :
    sameComponent R (A'.h.node a) (A'.h.node b) := by
  have key : ∀ w : ζn n, (A'.Γ.sk.induce (ζn n)).Reachable ⟨a, ha⟩ w →
      sameComponent R (A'.h.node a) (A'.h.node w.1) := by
    intro w hw
    rw [SimpleGraph.reachable_iff_reflTransGen] at hw
    induction hw with
    | refl =>
      have hV : A'.h.node a ∈ R.verts := by
        rw [hR.verts_eq]
        exact A'.h.node_mem _ (H.infl.node_subset _ hn ha)
      exact sameComponent_iff.mpr ⟨hV, hV, SimpleGraph.Reachable.refl _⟩
    | @tail z w _ hzw ih =>
      exact ih.trans (sameComponent_of_adj (hnode n hn _ z.2 _ w.2 hzw))
  exact key ⟨b, hb⟩ (H.infl.node_connected n hn _ _)
include hR hnode hterm H in
theorem claim_11 {v : α} (hv : v ∈ Q.G.vertexSet) {a b : α} (ha : a ∈ etaVert A A' ζn v)
    (hb : b ∈ etaVert A A' ζn v) : sameComponent R a b := by
  have hnot : ∀ {n n₀ : X.S} {Θ : Set X.S} {i : ℕ}, Θ ∈ cuffs X.S → n ∈ A.Γ.N → n₀ ∈ A.Γ.N ∩ Θ →
      (A.π n₀)[i]? = some (A.h.node n) → False := by
    intro n n₀ Θ i hΘ hn hn₀ hi
    exact Set.disjoint_left.mp (A.h.border_disjoint _ ⟨hn₀.1, cuff_subset_bd hΘ hn₀.2⟩)
      (A.mem_border_of_term hΘ hn₀ hi) ⟨n, hn, rfl⟩
  rcases ha with ⟨n₁, h₁, rfl, n₁', h₃, rfl⟩ | ⟨Θ₁, hΘ₁, n₁, h₁, n₁', h₃, i, h₅, h₆⟩ <;>
    rcases hb with ⟨n₂, h₁', hv', n₂', h₃', rfl⟩ | ⟨Θ₂, hΘ₂, n₂, h₁', n₂', h₃', j, h₅', h₆'⟩
  · obtain rfl := A.h.node_injOn h₁ h₁' hv'.symm
    exact claim_8 H hR hnode h₁ h₃ h₃'
  · exact (hnot hΘ₂ h₁ h₁' h₅').elim
  · subst hv'
    exact (hnot hΘ₁ h₁' h₁ h₅).elim
  · have hm₁ := A.mem_border_of_term hΘ₁ h₁ h₅
    have hm₂ := A.mem_border_of_term hΘ₂ h₁' h₅'
    by_cases hΘ : Θ₁ = Θ₂
    · subst hΘ
      exact claim_10 H hR hterm hΘ₁ h₁ h₁' h₃ h₃' h₅ h₅' h₆ h₆'
    · exact (Set.disjoint_left.mp (A.h.border_cuffs _ hΘ₁ _ hΘ₂ hΘ _ h₁ _ h₁') hm₁ hm₂).elim
include H in
theorem InflationHyp.simulated : Simulated Q Q' := by
  obtain ⟨R, hR, hadj, hnode, hterm⟩ := exists_realization H
  refine ⟨_, _, H.isExpansion, R, hR, fun v hv ↦ ?_⟩
  have hsub : etaVert A A' ζn v ⊆ R.verts := by
    rw [hR.verts_eq]
    exact H.eta_subset v
  refine (exists_isComponent_verts_eq_iff (H.claim_2 hv) hsub).mpr
    ⟨fun a ha b hab ↦ ?_, fun a ha b hb ↦ claim_11 H hR hnode hterm hv ha hb⟩
  obtain ⟨u, h₁, h₂⟩ := claim_12 H (hadj a b hab)
  by_cases huv : u = v
  · exact huv ▸ h₂
  · exact absurd ha (Set.disjoint_left.mp (H.claim_4 huv) h₁)
end Main
def Theorem81Statement : Prop :=
  ∀ (S : Type) [TopologicalSpace S] {Ω : Type w} [Preorder Ω], IsSurface S → ConnectedSpace S →
    WellQuasiOrderedLE Ω → ∀ (Γ : ℕ → Painting S) (φ : ℕ → Set S → Ω),
    (∀ i, (Γ i).IsThreeConnected) →
    ∃ i j, i < j ∧ ∃ (ζn : S → Set S) (ζc : Set S → Set S), IsLinearInflation (Γ i) (Γ j) ζn ζc ∧
      ∀ c ∈ (Γ i).C, φ i c ≤ φ j (ζc c)
theorem Side.bounded {Ω : Type*} [Preorder Ω] {X : GradedSurface} {F : CuffParam X.S} {Q : Patchwork Ω α β}
    (A : Side X F Q) {r : ℕ} (hr : ∀ Θ ∈ cuffs X.S, X.ρ Θ ≤ r) : A.Bounded (2 * r + 2) := by
  intro c hc hb
  obtain ⟨Θ, hΘ, hcΘ⟩ := exists_cuff_of_isBorder hb
  obtain ⟨m, -, rfl⟩ := (A.C Θ hΘ).exists_cell c hc hcΘ
  set C := A.C Θ hΘ
  let l : List α := [A.h.node (C.pos m), A.h.node (C.pos (m + 1))] ++ A.π (C.pos m) ++
    A.π (C.pos (m + 1))
  have hl : l.length = 2 + X.ρ Θ + X.ρ Θ := by
    have h₁ : (A.π (C.pos m)).length = X.ρ Θ := (A.labelled Θ hΘ).length_eq m
    have h₂ : (A.π (C.pos (m + 1))).length = X.ρ Θ := (A.labelled Θ hΘ).length_eq (m + 1)
    simp only [l, List.length_append, List.length_cons, List.length_nil]
    omega
  have hsub : ∀ x ∈ Q.μ (A.h.cell (C.cell m)), x ∈ l := by
    intro x hx
    have hd : A.h.cell (C.cell m) ∈ Q.dom := by
      rw [A.dom_eq]
      exact A.h.cell_bijOn.mapsTo hc
    have h₁ : x ∈ {v | v ∈ Q.μ (A.h.cell (C.cell m))} := hx
    rw [Q.μ_set _ hd, show Q.G.ends (A.h.cell (C.cell m)) = _ from A.h.ends_border _ hc hb,
      C.tilde_eq] at h₁
    have hmem : ∀ k, x ∈ A.h.border (C.pos k) → x ∈ A.π (C.pos k) := fun k hk ↦ by
      rw [← (A.labelled Θ hΘ).set_eq k] at hk
      exact hk
    simp only [l, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rcases h₁ with ⟨n, hn, rfl⟩ | h₁
    · rcases hn with rfl | rfl
      · exact Or.inl (Or.inl (Or.inl rfl))
      · exact Or.inl (Or.inl (Or.inr rfl))
    · simp only [mem_iUnion, exists_prop] at h₁
      obtain ⟨n, hn, hx₂⟩ := h₁
      rcases hn with rfl | rfl
      · exact Or.inl (Or.inr (hmem _ hx₂))
      · exact Or.inr (hmem _ hx₂)
  have := length_le_of_subset (A.μ_nodup hc) hsub
  have h₂ := hr Θ hΘ
  omega
end GraphMinor.GM20
end
section
namespace GraphMinor.GM20
open Set Topology GraphMinor.Surface GraphMinor.GM18
open GraphMinor.GM04
universe u v
variable {α : Type u} {β : Type v}
def HasCliqueMinor (G : Hypergraph α β) (p : ℕ) : Prop :=
  ∃ a : Fin p → Set α, (∀ i, (a i).Nonempty ∧ a i ⊆ G.vertexSet ∧ ∀ x ∈ a i, ∀ y ∈ a i,
      Relation.ReflTransGen (fun u v ↦ G.skeleton.Adj u v ∧ u ∈ a i ∧ v ∈ a i) x y) ∧
    (∀ i j, i ≠ j → Disjoint (a i) (a j)) ∧
    ∀ i j, i ≠ j → ∃ x ∈ a i, ∃ y ∈ a j, G.skeleton.Adj x y
theorem wellBehaved_empty : WellBehaved (∅ : Set (UnlabeledPatchwork α β)) := by
  intro Ω _ _ Q hQ
  obtain ⟨P, hP, -⟩ := hQ 0
  exact hP.elim
theorem wellBehaved_biUnion {ι : Type*} {𝒮 : Set ι} (h𝒮 : 𝒮.Finite)
    {𝓕 : ι → Set (UnlabeledPatchwork α β)} (h : ∀ X ∈ 𝒮, WellBehaved (𝓕 X)) :
    WellBehaved (⋃ X ∈ 𝒮, 𝓕 X) := by
  induction 𝒮, h𝒮 using Set.Finite.induction_on with
  | empty => simpa using wellBehaved_empty
  | @insert a s _ _ ih =>
    rw [Set.biUnion_insert]
    exact (h a (mem_insert _ _)).union (ih fun X hX ↦ h X (mem_insert_of_mem _ hX))
end GraphMinor.GM20
end
section
namespace GraphMinor.GM20
open Set Graph Relation GraphMinor.GM18 GraphMinor.GM04
universe u v u' v' u'' v''
variable {α : Type u} {β : Type v} {α' : Type u'} {β' : Type v'} {α'' : Type u''} {β'' : Type v''}
structure Digraph (α : Type u) (β : Type v) where
  toGraph : Graph α β
  tail : E(toGraph) → α
  head : E(toGraph) → α
  isLink_of_mem : ∀ e : E(toGraph), toGraph.IsLink e.1 (tail e) (head e)
namespace Digraph
theorem tail_mem (G : Digraph α β) (e : E(G.toGraph)) : G.tail e ∈ V(G.toGraph) :=
  (G.isLink_of_mem e).left_mem
theorem head_mem (G : Digraph α β) (e : E(G.toGraph)) : G.head e ∈ V(G.toGraph) :=
  (G.isLink_of_mem e).right_mem
noncomputable def ofGraph (G : Graph α β) : Digraph α β where
  toGraph := G
  tail e := (exists_isLink_of_mem_edgeSet e.2).choose
  head e := (exists_isLink_of_mem_edgeSet e.2).choose_spec.choose
  isLink_of_mem e := (exists_isLink_of_mem_edgeSet e.2).choose_spec.choose_spec
end Digraph
structure IsDirMinorModel (H : Digraph α' β') (G : Digraph α β) (ηv : α' → Set α) (ηe : β' → β) :
    Prop extends IsMinorModel H.toGraph G.toGraph ηv ηe where
  tail_mem : ∀ e : E(H.toGraph), G.tail ⟨ηe e.1, edge_mem e.1 e.2⟩ ∈ ηv (H.tail e)
  head_mem : ∀ e : E(H.toGraph), G.head ⟨ηe e.1, edge_mem e.1 e.2⟩ ∈ ηv (H.head e)
section DirModelToMinor
variable {H : Digraph α' β'} {G : Digraph α β} {ηv : α' → Set α} {ηe : β' → β}
end DirModelToMinor
private theorem isLink_of_inc_of_ne_aux {G : Graph α β} {e : β} {x y : α} (hx : G.Inc e x)
    (hy : G.Inc e y) (hne : x ≠ y) : G.IsLink e x y := by
  have h₁ := hx.isLink_other
  rcases hy.eq_or_eq_of_isLink h₁ with h | h
  · exact absurd h.symm hne
  · rw [h]
    exact h₁
theorem isDirMinorModel_of_hasCliqueMinor [Nonempty β] {H : Digraph α' β'} {G : Digraph α β}
    (hVH : V(H.toGraph).Finite) (hEH : E(H.toGraph).Finite)
    (hVG : V(G.toGraph).Finite) (hEG : E(G.toGraph).Finite) {p : ℕ}
    (hp : V(H.toGraph).ncard + 2 * E(H.toGraph).ncard ≤ p)
    (hc : HasCliqueMinor (Hypergraph.ofGraph G.toGraph hVG hEG) p) :
    ∃ (ηv : α' → Set α) (ηe : β' → β), IsDirMinorModel H G ηv ηe := by
  classical
  obtain ⟨a, h₁, h₂, h₃⟩ := hc
  have : Finite V(H.toGraph) := hVH
  have : Finite E(H.toGraph) := hEH
  let ι := V(H.toGraph) ⊕ (E(H.toGraph) × Bool)
  have : Fintype ι := Fintype.ofFinite ι
  have hcard : Fintype.card ι ≤ Fintype.card (Fin p) := by
    have h₄ : Nat.card ι = V(H.toGraph).ncard + E(H.toGraph).ncard * 2 := by
      rw [show Nat.card ι = _ + _ from Nat.card_sum, Nat.card_prod, Nat.card_coe_set_eq,
        Nat.card_coe_set_eq, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, h₄]
    omega
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hcard
  let b : ι → Set α := fun i ↦ a (j i)
  have hne' : ∀ {i i' : ι}, i ≠ i' → j i ≠ j i' := fun h h' ↦ h (j.injective h')
  have huniq : ∀ {i i' x}, x ∈ b i → x ∈ b i' → i = i' := by
    intro i i' x hi hi'
    by_contra hne
    exact Set.disjoint_left.mp (h₂ _ _ (hne' hne)) hi hi'
  have hlink : ∀ (i i' : ι), i ≠ i' → ∃ u ∈ b i, ∃ w ∈ b i', ∃ f, G.toGraph.IsLink f u w := by
    intro i i' hne
    obtain ⟨u, hu, w, hw, huw, f, hf₁, hf₂⟩ := h₃ _ _ (hne' hne)
    exact ⟨u, hu, w, hw, f, isLink_of_inc_of_ne_aux hf₁ hf₂ huw⟩
  choose cu hcu cw hcw cf hcf using hlink
  have hbne : ∀ e : E(H.toGraph), (Sum.inr (e, true) : ι) ≠ Sum.inr (e, false) := fun e ↦ by
    simp
  let dir : E(H.toGraph) → Prop := fun e ↦
    G.tail ⟨cf _ _ (hbne e), (hcf _ _ (hbne e)).edge_mem⟩ = cu _ _ (hbne e)
  let tl : E(H.toGraph) → V(H.toGraph) := fun e ↦
    if dir e then ⟨H.tail e, H.tail_mem e⟩ else ⟨H.head e, H.head_mem e⟩
  let hd : E(H.toGraph) → V(H.toGraph) := fun e ↦
    if dir e then ⟨H.head e, H.head_mem e⟩ else ⟨H.tail e, H.tail_mem e⟩
  have htl : ∀ e : E(H.toGraph), H.toGraph.IsLink e.1 (tl e).1 (hd e).1 := fun e ↦ by
    dsimp [tl, hd]
    split_ifs
    · exact H.isLink_of_mem e
    · exact (H.isLink_of_mem e).symm
  let en : E(H.toGraph) × Bool → V(H.toGraph) := fun e ↦ if e.2 then tl e.1 else hd e.1
  let own : ι → α' := fun i ↦ Sum.elim (fun v ↦ v.1) (fun e ↦ (en e).1) i
  let ηv : α' → Set α := fun v ↦ ⋃ i ∈ {i | own i = v}, b i
  let ηe : β' → β := fun e ↦
    if h : e ∈ E(H.toGraph) then cf _ _ (hbne ⟨e, h⟩) else Classical.arbitrary β
  have hηe : ∀ e : E(H.toGraph),
      G.toGraph.IsLink (ηe e.1) (cu _ _ (hbne e)) (cw _ _ (hbne e)) := fun e ↦ by
    simp only [ηe, dif_pos e.2]
    exact hcf _ _ (hbne e)
  have hmemv : ∀ {i x}, x ∈ b i → x ∈ ηv (own i) := fun {i x} hx ↦
    mem_biUnion (x := i) rfl hx
  have hownv : ∀ {v x}, x ∈ ηv v → ∃ i, own i = v ∧ x ∈ b i := fun {v x} hx ↦ by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    exact ⟨i, hi, hxi⟩
  have hsubV : ∀ {i}, b i ⊆ V(G.toGraph) := fun {i} ↦ (h₁ (j i)).2.1
  have hnot : ∀ {f s t i i'}, G.toGraph.IsLink f s t → s ∈ b i → t ∈ b i' →
      (∀ e : E(H.toGraph), ¬ (i = Sum.inr (e, true) ∧ i' = Sum.inr (e, false)) ∧
        ¬ (i = Sum.inr (e, false) ∧ i' = Sum.inr (e, true))) →
      f ∉ ηe '' E(H.toGraph) := by
    rintro f s t i i' hf hs ht hno ⟨e, he, rfl⟩
    have hl := hηe ⟨e, he⟩
    rcases hf.eq_and_eq_or_eq_and_eq hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hno ⟨e, he⟩).1 ⟨huniq hs (hcu _ _ _), huniq ht (hcw _ _ _)⟩
    · exact (hno ⟨e, he⟩).2 ⟨huniq hs (hcw _ _ _), huniq ht (hcu _ _ _)⟩
  have hadjK : ∀ {v f s t}, G.toGraph.IsLink f s t → f ∉ ηe '' E(H.toGraph) →
      s ∈ ηv v → t ∈ ηv v →
      ((G.toGraph.deleteEdges (ηe '' E(H.toGraph))).induce (ηv v)).Adj s t :=
    fun hf hn hs ht ↦ ⟨_, ⟨(deleteEdges_isLink ..).mpr ⟨hf, hn⟩, hs, ht⟩⟩
  have hblock : ∀ {v i}, own i = v → ∀ x ∈ b i, ∀ y ∈ b i, Relation.ReflTransGen
      ((G.toGraph.deleteEdges (ηe '' E(H.toGraph))).induce (ηv v)).Adj x y := by
    rintro v i rfl x hx y hy
    refine Relation.ReflTransGen.mono (fun u w huw ↦ ?_) _ _ ((h₁ (j i)).2.2 x hx y hy)
    obtain ⟨⟨hne, f, hf₁, hf₂⟩, hu, hw⟩ := huw
    have hl := isLink_of_inc_of_ne_aux hf₁ hf₂ hne
    refine hadjK hl (hnot hl hu hw fun e ↦ ⟨?_, ?_⟩) (hmemv hu) (hmemv hw)
    · rintro ⟨rfl, h₄⟩
      exact hbne e h₄
    · rintro ⟨rfl, h₄⟩
      exact hbne e h₄.symm
  have hsubη : ∀ {v}, ηv v ⊆ V(G.toGraph) := fun {v} x hx ↦ by
    obtain ⟨i, -, hxi⟩ := hownv hx
    exact hsubV hxi
  have hconnected : ∀ v ∈ V(H.toGraph),
      ∃ K ≤ G.toGraph.deleteEdges (ηe '' E(H.toGraph)), V(K) = ηv v ∧ GraphConnected K := by
    intro v hv
    set K := (G.toGraph.deleteEdges (ηe '' E(H.toGraph))).induce (ηv v)
    have hsymm : ∀ ⦃a b⦄, K.Adj a b → K.Adj b a := fun _ _ h ↦ h.symm
    let i₀ : ι := Sum.inl ⟨v, hv⟩
    obtain ⟨r, hr⟩ := (h₁ (j i₀)).1
    have hto : ∀ i, own i = v → ∀ y ∈ b i, Relation.ReflTransGen K.Adj y r := by
      rintro (w | e) hown y hy
      · have hw : w = ⟨v, hv⟩ := Subtype.ext hown
        subst hw
        exact hblock rfl y hy r hr
      · have hne : (i₀ : ι) ≠ Sum.inr e := Sum.inl_ne_inr
        have hl := hcf _ _ hne
        have hnt : cf _ _ hne ∉ ηe '' E(H.toGraph) := hnot hl (hcu _ _ hne) (hcw _ _ hne) fun e' ↦
          ⟨fun h ↦ Sum.inl_ne_inr h.1, fun h ↦ Sum.inl_ne_inr h.1⟩
        have hm₁ : cu _ _ hne ∈ ηv v := hmemv (i := i₀) (hcu _ _ hne)
        have hm₂ : cw _ _ hne ∈ ηv v := by
          have := hmemv (hcw _ _ hne)
          rwa [hown] at this
        have hadj : K.Adj (cw _ _ hne) (cu _ _ hne) := (hadjK hl hnt hm₁ hm₂).symm
        exact (hblock hown y hy _ (hcw _ _ hne)).trans
          (Relation.ReflTransGen.head hadj (hblock (i := i₀) rfl _ (hcu _ _ hne) r hr))
    refine ⟨K, Graph.induce_le hsubη, rfl, ⟨r, hmemv (i := i₀) hr⟩, fun x hx y hy ↦ ?_⟩
    obtain ⟨i, hi, hxi⟩ := hownv hx
    obtain ⟨i', hi', hyi⟩ := hownv hy
    have hrev : ∀ {a b}, Relation.ReflTransGen K.Adj a b → Relation.ReflTransGen K.Adj b a := by
      intro a b h
      induction h with
      | refl => exact .refl
      | tail _ hbc ih => exact .head (hsymm hbc) ih
    exact (hto i hi x hxi).trans (hrev (hto i' hi' y hyi))
  have hownT : ∀ e : E(H.toGraph), own (Sum.inr (e, true)) = (tl e).1 := fun e ↦ by simp [own, en]
  have hownF : ∀ e : E(H.toGraph), own (Sum.inr (e, false)) = (hd e).1 := fun e ↦ by simp [own, en]
  have hmemT : ∀ e : E(H.toGraph), cu _ _ (hbne e) ∈ ηv (tl e).1 := fun e ↦ by
    rw [← hownT]
    exact hmemv (hcu _ _ _)
  have hmemF : ∀ e : E(H.toGraph), cw _ _ (hbne e) ∈ ηv (hd e).1 := fun e ↦ by
    rw [← hownF]
    exact hmemv (hcw _ _ _)
  have hownT' : ∀ {e : E(H.toGraph)} {v}, cu _ _ (hbne e) ∈ ηv v → (tl e).1 = v := fun {e v} h ↦ by
    obtain ⟨i, hi, hxi⟩ := hownv h
    rw [← hownT, ← hi, huniq (hcu _ _ (hbne e)) hxi]
  have hownF' : ∀ {e : E(H.toGraph)} {v}, cw _ _ (hbne e) ∈ ηv v → (hd e).1 = v := fun {e v} h ↦ by
    obtain ⟨i, hi, hxi⟩ := hownv h
    rw [← hownF, ← hi, huniq (hcw _ _ (hbne e)) hxi]
  have hm : IsMinorModel H.toGraph G.toGraph ηv ηe :=
    { vertex_nonempty := fun v hv ↦ by
        obtain ⟨r, hr⟩ := (h₁ (j (Sum.inl ⟨v, hv⟩))).1
        exact ⟨r, hmemv (i := Sum.inl ⟨v, hv⟩) hr⟩
      vertex_subset := fun v _ ↦ hsubη
      edge_mem := fun e he ↦ (hηe ⟨e, he⟩).edge_mem
      vertex_disjoint := fun v₁ _ v₂ _ hne ↦ Set.disjoint_left.mpr fun x h₄ h₅ ↦ by
        obtain ⟨i, rfl, hxi⟩ := hownv h₄
        obtain ⟨i', rfl, hxi'⟩ := hownv h₅
        exact hne (congrArg own (huniq hxi hxi'))
      edge_injOn := fun e₁ h₄ e₂ h₅ heq ↦ by
        by_contra hne
        have hl₁ := hηe ⟨e₁, h₄⟩
        have hl₂ := hηe ⟨e₂, h₅⟩
        rw [heq] at hl₁
        have hE : ∀ {t t' : Bool} {z}, z ∈ b (Sum.inr (⟨e₁, h₄⟩, t)) →
            z ∈ b (Sum.inr (⟨e₂, h₅⟩, t')) → False := fun {t t' z} hz hz' ↦ by
          have h₇ : ((⟨e₁, h₄⟩, t) : E(H.toGraph) × Bool) = (⟨e₂, h₅⟩, t') :=
            Sum.inr_injective (huniq hz hz')
          exact hne (congrArg Subtype.val (congrArg Prod.fst h₇))
        rcases hl₁.eq_and_eq_or_eq_and_eq hl₂ with ⟨h₆, -⟩ | ⟨h₆, -⟩
        · exact hE (t := true) (t' := true) (hcu _ _ _) (by rw [h₆]; exact hcu _ _ _)
        · exact hE (t := true) (t' := false) (hcu _ _ _) (by rw [h₆]; exact hcw _ _ _)
      inc_iff := fun v hv e he ↦ by
        have hl := hηe ⟨e, he⟩
        constructor
        · intro hinc
          rcases hinc.eq_or_eq_of_isLink (htl ⟨e, he⟩) with rfl | rfl
          · exact ⟨_, hmemT _, hl.inc_left⟩
          · exact ⟨_, hmemF _, hl.inc_right⟩
        · rintro ⟨x, hx, hinc⟩
          rcases hinc.eq_or_eq_of_isLink hl with rfl | rfl
          · rw [← hownT' hx]
            exact (htl ⟨e, he⟩).inc_left
          · rw [← hownF' hx]
            exact (htl ⟨e, he⟩).inc_right
      isLoopAt_iff := fun v hv e he ↦ by
        have hl := hηe ⟨e, he⟩
        have hL := htl ⟨e, he⟩
        constructor
        · intro hloop x hinc
          have h₄ := hloop.eq_of_inc hL.inc_left
          have h₅ := hloop.eq_of_inc hL.inc_right
          rcases hinc.eq_or_eq_of_isLink hl with rfl | rfl
          · have := hmemT ⟨e, he⟩
            rwa [← h₄] at this
          · have := hmemF ⟨e, he⟩
            rwa [← h₅] at this
        · intro hall
          have h₄ := hownT' (hall _ hl.inc_left)
          have h₅ := hownF' (hall _ hl.inc_right)
          rw [h₄, h₅] at hL
          exact hL
      connected := hconnected }
  refine ⟨ηv, ηe, hm, fun e ↦ ?_, fun e ↦ ?_⟩
  · have hcf_eq : (⟨ηe e.1, hm.edge_mem e.1 e.2⟩ : E(G.toGraph)) =
        ⟨cf _ _ (hbne e), (hcf _ _ (hbne e)).edge_mem⟩ := by
      apply Subtype.ext
      simp [ηe, e.2]
    rw [hcf_eq]
    by_cases hdir : dir e
    · have htl_eq : (tl e).1 = H.tail e := by simp [tl, hdir]
      rw [← htl_eq, hdir]
      exact hmemT e
    · have hhd_eq : (hd e).1 = H.tail e := by simp [hd, hdir]
      have hlG := G.isLink_of_mem ⟨cf _ _ (hbne e), (hcf _ _ (hbne e)).edge_mem⟩
      rcases hlG.eq_and_eq_or_eq_and_eq (hcf _ _ (hbne e)) with ⟨h₁, _⟩ | ⟨h₁, _⟩
      · exact absurd h₁ hdir
      · rw [← hhd_eq, h₁]
        exact hmemF e
  · have hcf_eq : (⟨ηe e.1, hm.edge_mem e.1 e.2⟩ : E(G.toGraph)) =
        ⟨cf _ _ (hbne e), (hcf _ _ (hbne e)).edge_mem⟩ := by
      apply Subtype.ext
      simp [ηe, e.2]
    rw [hcf_eq]
    have hcu_ne_cw : cu _ _ (hbne e) ≠ cw _ _ (hbne e) := fun h ↦
      hbne e (huniq (hcu _ _ (hbne e)) (h ▸ hcw _ _ (hbne e)))
    have hlG := G.isLink_of_mem ⟨cf _ _ (hbne e), (hcf _ _ (hbne e)).edge_mem⟩
    by_cases hdir : dir e
    · have hhd_eq : (hd e).1 = H.head e := by simp [hd, hdir]
      rcases hlG.eq_and_eq_or_eq_and_eq (hcf _ _ (hbne e)) with ⟨_, h₂⟩ | ⟨h₁, _⟩
      · rw [← hhd_eq, h₂]
        exact hmemF e
      · exact absurd (hdir.symm.trans h₁) hcu_ne_cw
    · have htl_eq : (tl e).1 = H.head e := by simp [tl, hdir]
      rcases hlG.eq_and_eq_or_eq_and_eq (hcf _ _ (hbne e)) with ⟨h₁, _⟩ | ⟨_, h₂⟩
      · exact absurd h₁ hdir
      · rw [← htl_eq, h₂]
        exact hmemT e
noncomputable def digraphPatchwork (G : Digraph α β) (hV : V(G.toGraph).Finite)
    (hE : E(G.toGraph).Finite) : Patchwork Unit α β where
  G := (Hypergraph.ofGraph G.toGraph hV hE).toRooted
  dom := E(G.toGraph)
  μ e := open Classical in
    if he : e ∈ E(G.toGraph) then
      if G.tail ⟨e, he⟩ = G.head ⟨e, he⟩ then [G.tail ⟨e, he⟩]
      else [G.tail ⟨e, he⟩, G.head ⟨e, he⟩]
    else []
  Δ e := graphPatch ((Hypergraph.ofGraph G.toGraph hV hE).ends e)
  φ _ := ()
  dom_subset := le_rfl
  μ_nodup e he := by
    rw [dif_pos he]
    split_ifs with h
    · simp
    · simp [h]
  μ_set e he := by
    rw [dif_pos he]
    ext v
    have hl := G.isLink_of_mem ⟨e, he⟩
    split_ifs with h
    · simp only [mem_ofPred_eq, List.mem_singleton]
      change v = G.tail ⟨e, he⟩ ↔ G.toGraph.Inc e v
      refine ⟨?_, fun hinc ↦ ?_⟩
      · rintro rfl
        exact hl.inc_left
      · rcases hinc.eq_or_eq_of_isLink hl with rfl | rfl
        · rfl
        · exact h.symm
    · simp only [mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false]
      change (v = G.tail ⟨e, he⟩ ∨ v = G.head ⟨e, he⟩) ↔ G.toGraph.Inc e v
      refine ⟨?_, fun hinc ↦ hinc.eq_or_eq_of_isLink hl⟩
      rintro (rfl | rfl)
      · exact hl.inc_left
      · exact hl.inc_right
  Δ_verts _ _ := rfl
  Δ_free _ he hne := absurd he hne
@[simp]
theorem digraphPatchwork_ends (G : Digraph α β) (hV : V(G.toGraph).Finite)
    (hE : E(G.toGraph).Finite) (e : β) :
    (digraphPatchwork G hV hE).G.ends e = {v | G.toGraph.Inc e v} := rfl
@[simp]
theorem digraphPatchwork_Δ (G : Digraph α β) (hV : V(G.toGraph).Finite)
    (hE : E(G.toGraph).Finite) (e : β) :
    (digraphPatchwork G hV hE).Δ e = graphPatch {v | G.toGraph.Inc e v} := rfl
theorem isFree_digraphPatchwork (G : Digraph α β) (hV : V(G.toGraph).Finite)
    (hE : E(G.toGraph).Finite) : IsFree (digraphPatchwork G hV hE) := by
  intro e _ δ hg hv
  replace hv : δ.verts = (Hypergraph.ofGraph G.toGraph hV hE).ends e := hv
  replace hg : IsGrouping ((Hypergraph.ofGraph G.toGraph hV hE).ends e) δ := hg
  change δ = emptySubgraph _ ∨ δ = completeSubgraph _
  by_cases h : ∃ a b, δ.Adj a b
  · right
    obtain ⟨a, b, hab⟩ := h
    have hin : ∀ {x}, x ∈ δ.verts → G.toGraph.Inc e x := fun {x} hx ↦ by
      rw [hv] at hx
      exact hx
    have ha : G.toGraph.Inc e a := hin (δ.edge_vert hab)
    have hb : G.toGraph.Inc e b := hin (δ.edge_vert hab.symm)
    refine SimpleGraph.Subgraph.ext hv ?_
    ext x y
    rw [completeSubgraph_adj]
    constructor
    · intro hxy
      exact ⟨hv ▸ δ.edge_vert hxy, hv ▸ δ.edge_vert hxy.symm, hxy.ne⟩
    · rintro ⟨hx, hy, hne⟩
      have hx' : G.toGraph.Inc e x := hx
      have hy' : G.toGraph.Inc e y := hy
      have hl := isLink_of_inc_of_ne_aux ha hb hab.ne
      rcases hx'.eq_or_eq_of_isLink hl with rfl | rfl <;>
        rcases hy'.eq_or_eq_of_isLink hl with rfl | rfl
      · exact absurd rfl hne
      · exact hab
      · exact hab.symm
      · exact absurd rfl hne
  · left
    refine SimpleGraph.Subgraph.ext hv ?_
    ext x y
    exact ⟨fun hxy ↦ h ⟨x, y, hxy⟩, fun hxy ↦ (not_emptySubgraph_adj hxy).elim⟩
theorem isDirMinorModel_of_simulated {H G : Digraph α β}
    {hVH : V(H.toGraph).Finite} {hEH : E(H.toGraph).Finite}
    {hVG : V(G.toGraph).Finite} {hEG : E(G.toGraph).Finite}
    (hsim : Simulated (digraphPatchwork H hVH hEH) (digraphPatchwork G hVG hEG)) :
    ∃ (ηv : α → Set α) (ηe : β → β), IsDirMinorModel H G ηv ηe := by
  let PH := digraphPatchwork H hVH hEH
  let PG := digraphPatchwork G hVG hEG
  obtain ⟨ηv, ηe, hexp, R, hreal⟩ := hsim
  have hVP : ∀ v, v ∈ PH.G.vertexSet ↔ v ∈ V(H.toGraph) := fun _ ↦ Iff.rfl
  have hEP : ∀ e, e ∈ PH.G.edgeSet ↔ e ∈ E(H.toGraph) := fun _ ↦ Iff.rfl
  have hdomH : ∀ e, e ∈ PH.dom ↔ e ∈ E(H.toGraph) := fun _ ↦ Iff.rfl
  have hdomG : ∀ e, e ∈ PG.dom ↔ e ∈ E(G.toGraph) := fun _ ↦ Iff.rfl
  have hinc_iff : ∀ v ∈ V(H.toGraph), ∀ e ∈ E(H.toGraph),
      H.toGraph.Inc e v ↔ ∃ x ∈ ηv v, G.toGraph.Inc (ηe e) x := by
    intro v hv e he
    have he' : ηe e ∈ E(G.toGraph) := hexp.edge_mem e ((hEP e).mpr he)
    have hμH := PH.μ_set e ((hdomH e).mpr he)
    have hμG := PG.μ_set (ηe e) ((hdomG (ηe e)).mpr he')
    rw [digraphPatchwork_ends] at hμH hμG
    constructor
    · intro hinc
      have hv_mem : v ∈ PH.μ e := by
        have hv_ends : v ∈ {u | H.toGraph.Inc e u} := hinc
        rw [← hμH] at hv_ends
        exact hv_ends
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hv_mem
      have hr' : r < (PG.μ (ηe e)).length := hexp.μ_length e ((hdomH e).mpr he) ▸ hr
      refine ⟨(PG.μ (ηe e))[r], hexp.μ_mem e ((hdomH e).mpr he) r hr hr', ?_⟩
      have hx_mem : (PG.μ (ηe e))[r] ∈ {x | x ∈ PG.μ (ηe e)} := List.getElem_mem hr'
      rw [hμG] at hx_mem
      exact hx_mem
    · rintro ⟨x, hxv, hinc'⟩
      have hx_mem : x ∈ PG.μ (ηe e) := by
        have hx_ends : x ∈ {u | G.toGraph.Inc (ηe e) u} := hinc'
        rw [← hμG] at hx_ends
        exact hx_ends
      obtain ⟨r, hr', rfl⟩ := List.mem_iff_getElem.mp hx_mem
      have hr : r < (PH.μ e).length := (hexp.μ_length e ((hdomH e).mpr he)).symm ▸ hr'
      let w := (PH.μ e)[r]
      have hw_inc : H.toGraph.Inc e w := by
        have hw_mem : w ∈ {u | u ∈ PH.μ e} := List.getElem_mem hr
        rw [hμH] at hw_mem
        exact hw_mem
      have hw_v : w ∈ V(H.toGraph) := hw_inc.vertex_mem
      have hxw : (PG.μ (ηe e))[r] ∈ ηv w := hexp.μ_mem e ((hdomH e).mpr he) r hr hr'
      have hvw : v = w := by
        by_contra hne
        exact Set.disjoint_left.mp
          (hexp.vertex_disjoint v ((hVP v).mpr hv) w ((hVP w).mpr hw_v) hne) hxv hxw
      exact hvw ▸ hw_inc
  have hisLoopAt_iff : ∀ v ∈ V(H.toGraph), ∀ e ∈ E(H.toGraph),
      H.toGraph.IsLoopAt e v ↔ ∀ x, G.toGraph.Inc (ηe e) x → x ∈ ηv v := by
    intro v hv e he
    have he' : ηe e ∈ E(G.toGraph) := hexp.edge_mem e ((hEP e).mpr he)
    have hμH := PH.μ_set e ((hdomH e).mpr he)
    have hμG := PG.μ_set (ηe e) ((hdomG (ηe e)).mpr he')
    rw [digraphPatchwork_ends] at hμH hμG
    constructor
    · intro hloop x hinc'
      have hx_mem : x ∈ PG.μ (ηe e) := by
        have hx_ends : x ∈ {u | G.toGraph.Inc (ηe e) u} := hinc'
        rw [← hμG] at hx_ends
        exact hx_ends
      obtain ⟨r, hr', rfl⟩ := List.mem_iff_getElem.mp hx_mem
      have hr : r < (PH.μ e).length := (hexp.μ_length e ((hdomH e).mpr he)).symm ▸ hr'
      let w := (PH.μ e)[r]
      have hw_inc : H.toGraph.Inc e w := by
        have hw_mem : w ∈ {u | u ∈ PH.μ e} := List.getElem_mem hr
        rw [hμH] at hw_mem
        exact hw_mem
      have hvw : v = w := hloop.eq_of_inc hw_inc
      exact hvw ▸ hexp.μ_mem e ((hdomH e).mpr he) r hr hr'
    · intro hall
      obtain ⟨a, b, hab⟩ := H.toGraph.exists_isLink_of_mem_edgeSet he
      have ha_eq : a = v := by
        obtain ⟨x, hxa, hinc_x⟩ := (hinc_iff a hab.left_mem e he).mp hab.inc_left
        have hxv := hall x hinc_x
        by_contra hne
        exact Set.disjoint_left.mp
          (hexp.vertex_disjoint a ((hVP a).mpr hab.left_mem) v ((hVP v).mpr hv) hne) hxa hxv
      have hb_eq : b = v := by
        obtain ⟨x, hxb, hinc_x⟩ := (hinc_iff b hab.right_mem e he).mp hab.inc_right
        have hxv := hall x hinc_x
        by_contra hne
        exact Set.disjoint_left.mp
          (hexp.vertex_disjoint b ((hVP b).mpr hab.right_mem) v ((hVP v).mpr hv) hne) hxb hxv
      rw [← isLink_self_iff]
      rw [ha_eq, hb_eq] at hab
      exact hab
  have hconnected : ∀ v ∈ V(H.toGraph),
      ∃ K ≤ G.toGraph.deleteEdges (ηe '' E(H.toGraph)), V(K) = ηv v ∧ GraphConnected K := by
    intro v hv
    let K : Graph α β := (G.toGraph.deleteEdges (ηe '' E(H.toGraph))).induce (ηv v)
    have hK_le : K ≤ G.toGraph.deleteEdges (ηe '' E(H.toGraph)) :=
      Graph.induce_le (hexp.vertex_subset v ((hVP v).mpr hv))
    refine ⟨K, hK_le, rfl, hexp.vertex_nonempty v ((hVP v).mpr hv), ?_⟩
    intro x hx y hy
    obtain ⟨D, ⟨z, rfl⟩, hD_verts⟩ := hreal.2 v ((hVP v).mpr hv)
    obtain ⟨δ, hδ, hR_eq⟩ := hreal.1
    have hR_adj_to_K : ∀ a b : R.verts,
        a.1 ∈ ηv v → b.1 ∈ ηv v → R.coe.Adj a b → K.Adj a.1 b.1 := by
      intro a b ha hb hab
      have hR_adj : (realizationOf (PG.deleteEdges (ηe '' PH.G.edgeSet)).G.toHypergraph δ).Adj
          a.1 b.1 := by
        rw [← hR_eq]
        exact hab
      rw [realizationOf_adj] at hR_adj
      obtain ⟨e', he', hδ_adj⟩ := hR_adj
      have hδ_mem := hδ e' he'
      have he'_sdiff : e' ∈ PG.G.edgeSet ∧ e' ∉ ηe '' PH.G.edgeSet := he'
      have hδ_cases : δ e' = emptySubgraph {w | G.toGraph.Inc e' w} ∨
          δ e' = completeSubgraph {w | G.toGraph.Inc e' w} := by
        change δ e' ∈ PG.Δ e' at hδ_mem
        rw [digraphPatchwork_Δ, mem_graphPatch_iff] at hδ_mem
        exact hδ_mem
      rcases hδ_cases with hEq | hEq
      · rw [hEq] at hδ_adj
        exact (not_emptySubgraph_adj hδ_adj).elim
      · rw [hEq, completeSubgraph_adj] at hδ_adj
        obtain ⟨ha_inc, hb_inc, hne⟩ := hδ_adj
        change G.toGraph.Inc e' a.1 at ha_inc
        change G.toGraph.Inc e' b.1 at hb_inc
        have hlink : G.toGraph.IsLink e' a.1 b.1 := isLink_of_inc_of_ne_aux ha_inc hb_inc hne
        refine ⟨e', ?_⟩
        simp only [K, Graph.induce_isLink, Graph.deleteEdges_isLink]
        exact ⟨⟨hlink, he'_sdiff.2⟩, ha, hb⟩
    have hreach_K : ∀ u : R.verts, R.coe.Reachable z u → Relation.ReflTransGen K.Adj z.1 u.1 := by
      intro u hr
      rw [SimpleGraph.reachable_iff_reflTransGen] at hr
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | @tail a b ha_rel hab ih =>
        have ha_reach : R.coe.Reachable z a := by
          rw [SimpleGraph.reachable_iff_reflTransGen]
          exact ha_rel
        have hb_reach : R.coe.Reachable z b := ha_reach.trans (SimpleGraph.Adj.reachable hab)
        have ha_v : a.1 ∈ ηv v := hD_verts ▸ ⟨a.2, ha_reach⟩
        have hb_v : b.1 ∈ ηv v := hD_verts ▸ ⟨b.2, hb_reach⟩
        exact ih.tail (hR_adj_to_K a b ha_v hb_v hab)
    have hxD : x ∈ (component R z).verts := hD_verts.symm ▸ hx
    have hyD : y ∈ (component R z).verts := hD_verts.symm ▸ hy
    obtain ⟨hxR, hx_reach⟩ := hxD
    obtain ⟨hyR, hy_reach⟩ := hyD
    have hzx : Relation.ReflTransGen K.Adj z.1 x := hreach_K ⟨x, hxR⟩ hx_reach
    have hzy : Relation.ReflTransGen K.Adj z.1 y := hreach_K ⟨y, hyR⟩ hy_reach
    have hxz : Relation.ReflTransGen K.Adj x z.1 := by
      clear *- hzx
      induction hzx with
      | refl => exact Relation.ReflTransGen.refl
      | @tail a b _ hab ih => exact (Relation.ReflTransGen.single hab.symm).trans ih
    exact hxz.trans hzy
  have hm : IsMinorModel H.toGraph G.toGraph ηv ηe :=
    { vertex_nonempty := fun v hv ↦ hexp.vertex_nonempty v ((hVP v).mpr hv)
      vertex_subset := fun v hv ↦ hexp.vertex_subset v ((hVP v).mpr hv)
      edge_mem := fun e he ↦ hexp.edge_mem e ((hEP e).mpr he)
      vertex_disjoint := fun v₁ hv₁ v₂ hv₂ ↦
        hexp.vertex_disjoint v₁ ((hVP v₁).mpr hv₁) v₂ ((hVP v₂).mpr hv₂)
      edge_injOn := hexp.edge_injOn
      inc_iff := hinc_iff
      isLoopAt_iff := hisLoopAt_iff
      connected := hconnected }
  refine ⟨ηv, ηe, hm, fun e ↦ ?_, fun e ↦ ?_⟩
  · classical
    have he' : ηe e.1 ∈ E(G.toGraph) := hm.edge_mem e.1 e.2
    have hμH : PH.μ e.1 =
        (if H.tail e = H.head e then [H.tail e] else [H.tail e, H.head e]) := by
      change (if he : e.1 ∈ E(H.toGraph) then _ else _) = _
      rw [dif_pos e.2]
    have hμG : PG.μ (ηe e.1) =
        (if G.tail ⟨ηe e.1, he'⟩ = G.head ⟨ηe e.1, he'⟩ then [G.tail ⟨ηe e.1, he'⟩]
          else [G.tail ⟨ηe e.1, he'⟩, G.head ⟨ηe e.1, he'⟩]) := by
      change (if he : ηe e.1 ∈ E(G.toGraph) then _ else _) = _
      rw [dif_pos he']
    have hr : 0 < (PH.μ e.1).length := by
      rw [hμH]
      split_ifs <;> simp
    have hr' : 0 < (PG.μ (ηe e.1)).length := hexp.μ_length e.1 ((hdomH e.1).mpr e.2) ▸ hr
    have h0H : (PH.μ e.1)[0] = H.tail e := by
      revert hr; rw [hμH]; split_ifs <;> intro _ <;> rfl
    have h0G : (PG.μ (ηe e.1))[0] = G.tail ⟨ηe e.1, he'⟩ := by
      revert hr'; rw [hμG]; split_ifs <;> intro _ <;> rfl
    have hmem0 := hexp.μ_mem e.1 ((hdomH e.1).mpr e.2) 0 hr hr'
    rwa [h0H, h0G] at hmem0
  · classical
    have he' : ηe e.1 ∈ E(G.toGraph) := hm.edge_mem e.1 e.2
    have hμH : PH.μ e.1 =
        (if H.tail e = H.head e then [H.tail e] else [H.tail e, H.head e]) := by
      change (if he : e.1 ∈ E(H.toGraph) then _ else _) = _
      rw [dif_pos e.2]
    have hμG : PG.μ (ηe e.1) =
        (if G.tail ⟨ηe e.1, he'⟩ = G.head ⟨ηe e.1, he'⟩ then [G.tail ⟨ηe e.1, he'⟩]
          else [G.tail ⟨ηe e.1, he'⟩, G.head ⟨ηe e.1, he'⟩]) := by
      change (if he : ηe e.1 ∈ E(G.toGraph) then _ else _) = _
      rw [dif_pos he']
    have hlen : (PH.μ e.1).length = (PG.μ (ηe e.1)).length :=
      hexp.μ_length e.1 ((hdomH e.1).mpr e.2)
    by_cases hH : H.tail e = H.head e
    · have hlenH : (PH.μ e.1).length = 1 := by simp [hμH, hH]
      have hG : G.tail ⟨ηe e.1, he'⟩ = G.head ⟨ηe e.1, he'⟩ := by
        by_contra hne
        have hlenG : (PG.μ (ηe e.1)).length = 2 := by simp [hμG, hne]
        omega
      have hr : 0 < (PH.μ e.1).length := by omega
      have hr' : 0 < (PG.μ (ηe e.1)).length := hlen ▸ hr
      have h0H : (PH.μ e.1)[0] = H.head e := by
        revert hr; rw [hμH, if_pos hH]; intro _; exact hH
      have h0G : (PG.μ (ηe e.1))[0] = G.head ⟨ηe e.1, he'⟩ := by
        revert hr'; rw [hμG, if_pos hG]; intro _; exact hG
      have hmem0 := hexp.μ_mem e.1 ((hdomH e.1).mpr e.2) 0 hr hr'
      rwa [h0H, h0G] at hmem0
    · have hlenH : (PH.μ e.1).length = 2 := by simp [hμH, hH]
      have hG : G.tail ⟨ηe e.1, he'⟩ ≠ G.head ⟨ηe e.1, he'⟩ := by
        intro heq
        have hlenG : (PG.μ (ηe e.1)).length = 1 := by simp [hμG, heq]
        omega
      have hr : 1 < (PH.μ e.1).length := by omega
      have hr' : 1 < (PG.μ (ηe e.1)).length := hlen ▸ hr
      have h1H : (PH.μ e.1)[1] = H.head e := by
        revert hr; rw [hμH, if_neg hH]; intro _; rfl
      have h1G : (PG.μ (ηe e.1))[1] = G.head ⟨ηe e.1, he'⟩ := by
        revert hr'; rw [hμG, if_neg hG]; intro _; rfl
      have hmem1 := hexp.μ_mem e.1 ((hdomH e.1).mpr e.2) 1 hr hr'
      rwa [h1H, h1G] at hmem1
end GraphMinor.GM20
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface
universe u
variable {S : Type u} [TopologicalSpace S]
variable [T2Space S]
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
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval
universe u
variable {S : Type u} [TopologicalSpace S]
section Lines
theorem isLineWithEnds_range [T2Space S] (f : C(I, S)) (hf : Function.Injective f) :
    IsLineWithEnds (range f) (f 0) (f 1) := by
  let e : I ≃ₜ range f :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective f hf)
      f.continuous.rangeFactorization
  exact ⟨e, rfl, rfl⟩
end Lines
section Fan
variable {ι : Type*} [DecidableEq ι]
variable [T2Space S] {D : Set S} {J : ι → Set S} {v : S} {p : ι → S}
end Fan
end GraphMinor.GM11
end
section
namespace GraphMinor.GM20.Draw
open Set Topology GraphMinor.Surface unitInterval
variable {a b c : ℕ}
theorem mem_of_line {S : Type*} [TopologicalSpace S] {L : Set S} {u v : S}
    (h : IsLineWithEnds L u v) : u ∈ L ∧ v ∈ L := by
  obtain ⟨f, rfl, rfl⟩ := h
  exact ⟨(f 0).2, (f 1).2⟩
end GraphMinor.GM20.Draw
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
def IsChordData (Γ : Painting S) (L : Set S → Set S) : Prop :=
  ∀ c ∈ Γ.C, (tilde c).ncard = 2 → ∃ a b, IsLineWithEnds (L c) a b ∧ tilde c = {a, b} ∧
    L c ⊆ closure c ∧
    ((¬ Painting.IsBorder c ∧ L c \ {a, b} ⊆ closure c \ discBd (closure c)) ∨
      (Painting.IsBorder c ∧ L c = closure c ∩ bd S))
theorem exists_chordData [T2Space S] (Γ : Painting S) : ∃ L, IsChordData Γ L := by
  classical
  have key : ∀ c, ∃ Lc : Set S, c ∈ Γ.C → (tilde c).ncard = 2 → ∃ a b, IsLineWithEnds Lc a b ∧
      tilde c = {a, b} ∧ Lc ⊆ closure c ∧
      ((¬ Painting.IsBorder c ∧ Lc \ {a, b} ⊆ closure c \ discBd (closure c)) ∨
        (Painting.IsBorder c ∧ Lc = closure c ∩ bd S)) := by
    intro c
    by_cases hc : c ∈ Γ.C ∧ (tilde c).ncard = 2
    · obtain ⟨hc, h₂⟩ := hc
      obtain ⟨a, b, hab, hset⟩ := Set.ncard_eq_two.mp h₂
      by_cases hb : Painting.IsBorder c
      · obtain ⟨-, ⟨f⟩, h₄⟩ := Γ.border_cell c hc hb
        refine ⟨closure c ∩ bd S, fun _ _ ↦ ?_⟩
        have hend : IsLineWithEnds (closure c ∩ bd S) (f 0).1 (f 1).1 := ⟨f, rfl, rfl⟩
        have h₅ := (line_facts hend).2.2.2
        rw [h₄, hset] at h₅
        exact ⟨(f 0).1, (f 1).1, hend, by rw [hset, h₅], inter_subset_left,
          Or.inr ⟨hb, rfl⟩⟩
      · have ha' : a ∈ discBd (closure c) := Γ.tilde_subset c hc (by rw [hset]; exact Or.inl rfl)
        have hb' : b ∈ discBd (closure c) := Γ.tilde_subset c hc (by rw [hset]; exact Or.inr rfl)
        obtain ⟨Lc, h₃, h₄, h₅⟩ := exists_chord (Γ.cell_disc c hc) ha' hb' hab
        exact ⟨Lc, fun _ _ ↦ ⟨a, b, h₃, hset, h₄, Or.inl ⟨hb, h₅⟩⟩⟩
    · exact ⟨∅, fun h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ hc⟩
  choose L hL using key
  exact ⟨L, hL⟩
namespace Thin
open Classical in
noncomputable def τ (L : Set S → Set S) (c : Set S) : Set S :=
  if (tilde c).ncard = 2 then L c \ tilde c else c
open Classical in
noncomputable def W (L : Set S → Set S) (c : Set S) : Set S :=
  if (tilde c).ncard = 2 then L c else closure c
variable [T2Space S] {Γ : Painting S} {L : Set S → Set S} {c : Set S}
theorem closure_diff (hc : c ∈ Γ.C) : closure c \ Γ.N = c := by
  ext x
  constructor
  · rintro ⟨h₁, h₂⟩
    by_contra h₃
    exact h₂ (tilde_subset_N Γ hc ⟨h₁, h₃⟩)
  · intro hx
    exact ⟨subset_closure hx, (hc.2.1 hx).2⟩
theorem closure_subset_U (hc : c ∈ Γ.C) : closure c ⊆ Γ.U :=
  closure_minimal (hc.2.1.trans diff_subset) Γ.isClosed_U
theorem τ_subset (hL : IsChordData Γ L) (hc : c ∈ Γ.C) : τ L c ⊆ c := by
  unfold τ
  split_ifs with h
  · obtain ⟨a, b, -, -, h₃, -⟩ := hL c hc h
    rintro x ⟨hx, hxn⟩
    by_contra h₄
    exact hxn ⟨h₃ hx, h₄⟩
  · exact subset_rfl
theorem W_subset (hL : IsChordData Γ L) (hc : c ∈ Γ.C) : W L c ⊆ closure c := by
  unfold W
  split_ifs with h
  · obtain ⟨a, b, -, -, h₃, -⟩ := hL c hc h
    exact h₃
  · exact subset_rfl
theorem closure_τ (hL : IsChordData Γ L) (hc : c ∈ Γ.C) : closure (τ L c) = W L c := by
  unfold τ W
  split_ifs with h
  · obtain ⟨a, b, h₁, h₂, -, -⟩ := hL c hc h
    rw [h₂]
    exact (line_facts h₁).2.2.1
  · rfl
theorem tilde_τ (hL : IsChordData Γ L) (hc : c ∈ Γ.C) : tilde (τ L c) = tilde c := by
  unfold τ
  split_ifs with h
  · obtain ⟨a, b, h₁, h₂, -, -⟩ := hL c hc h
    obtain ⟨h₃, -, h₄, -⟩ := line_facts h₁
    rw [h₂]
    unfold tilde
    rw [h₄]
    ext x
    constructor
    · rintro ⟨h₅, h₆⟩
      by_contra h₇
      exact h₆ ⟨h₅, h₇⟩
    · intro h₅
      exact ⟨by
        rcases h₅ with rfl | rfl
        · exact (Draw.mem_of_line h₁).1
        · exact (Draw.mem_of_line h₁).2, fun h₆ ↦ h₆.2 h₅⟩
  · rfl
theorem isPathConnected_τ (hL : IsChordData Γ L) (hc : c ∈ Γ.C) : IsPathConnected (τ L c) := by
  unfold τ
  split_ifs with h
  · obtain ⟨a, b, h₁, h₂, -, -⟩ := hL c hc h
    rw [h₂]
    exact (line_facts h₁).2.1
  · exact hc.2.2.1
theorem W_diff (hL : IsChordData Γ L) (hc : c ∈ Γ.C) : W L c \ Γ.N = τ L c := by
  ext x
  constructor
  · rintro ⟨h₁, h₂⟩
    have h₃ : x ∈ c := by
      rw [← closure_diff hc]
      exact ⟨W_subset hL hc h₁, h₂⟩
    unfold W at h₁
    unfold τ
    split_ifs at h₁ ⊢ with h
    · exact ⟨h₁, fun h₄ ↦ h₄.2 h₃⟩
    · exact h₃
  · intro hx
    refine ⟨?_, (hc.2.1 (τ_subset hL hc hx)).2⟩
    rw [← closure_τ hL hc]
    exact subset_closure hx
def U' (Γ : Painting S) (L : Set S → Set S) : Set S := Γ.N ∪ ⋃ c ∈ Γ.C, W L c
theorem isClosed_W (hL : IsChordData Γ L) (hc : c ∈ Γ.C) : IsClosed (W L c) := by
  rw [← closure_τ hL hc]
  exact isClosed_closure
theorem U'_subset (hL : IsChordData Γ L) : U' Γ L ⊆ Γ.U := by
  rintro x (hx | hx)
  · exact Γ.N_subset hx
  · simp only [mem_iUnion, exists_prop] at hx
    obtain ⟨c, hc, hx⟩ := hx
    exact closure_subset_U hc (W_subset hL hc hx)
theorem mem_U'_diff {x : S} (hL : IsChordData Γ L) (hx : x ∈ U' Γ L \ Γ.N) :
    ∃ c ∈ Γ.C, x ∈ τ L c := by
  obtain ⟨hx | hx, hn⟩ := hx
  · exact absurd hx hn
  · simp only [mem_iUnion, exists_prop] at hx
    obtain ⟨c, hc, hx⟩ := hx
    exact ⟨c, hc, by rw [← W_diff hL hc]; exact ⟨hx, hn⟩⟩
theorem τ_subset_U' (hL : IsChordData Γ L) (hc : c ∈ Γ.C) : τ L c ⊆ U' Γ L \ Γ.N := by
  intro x hx
  have h₁ := hx
  rw [← W_diff hL hc] at h₁
  exact ⟨Or.inr (mem_biUnion hc h₁.1), h₁.2⟩
theorem τ_mem (hL : IsChordData Γ L) (hc : c ∈ Γ.C) : τ L c ∈ arcComponentsIn (U' Γ L \ Γ.N) := by
  have hp := isPathConnected_τ hL hc
  refine ⟨hp.nonempty, τ_subset_U' hL hc, hp, ?_⟩
  intro D hD hDp hsub
  have hne := hp.nonempty
  have hDc : D ⊆ c := by
    have h₁ : c ∪ D = c := by
      refine hc.2.2.2 _ ?_ (hc.2.2.1.union hDp ?_) subset_union_left
      · rintro x (hx | hx)
        · exact hc.2.1 hx
        · exact ⟨U'_subset hL (hD hx).1, (hD hx).2⟩
      · obtain ⟨x, hx⟩ := hne
        exact ⟨x, τ_subset hL hc hx, hsub hx⟩
    exact subset_union_right.trans h₁.subset
  refine subset_antisymm ?_ hsub
  intro x hx
  obtain ⟨c', hc', hxc'⟩ := mem_U'_diff hL (hD hx)
  have h₂ : c = c' := arcComponent_eq hc hc' (hDc hx) (τ_subset hL hc' hxc')
  rw [h₂]
  exact hxc'
theorem arcComponents_eq (hL : IsChordData Γ L) :
    arcComponentsIn (U' Γ L \ Γ.N) = τ L '' Γ.C := by
  ext e
  constructor
  · intro he
    obtain ⟨x, hx⟩ := he.1
    obtain ⟨c, hc, hxc⟩ := mem_U'_diff hL (he.2.1 hx)
    exact ⟨c, hc, arcComponent_eq (τ_mem hL hc) he hxc hx⟩
  · rintro ⟨c, hc, rfl⟩
    exact τ_mem hL hc
theorem τ_injOn (hL : IsChordData Γ L) : InjOn (τ L) Γ.C := by
  intro c hc c' hc' h
  obtain ⟨x, hx⟩ := (isPathConnected_τ hL hc).nonempty
  exact arcComponent_eq hc hc' (τ_subset hL hc hx) (τ_subset hL hc' (h ▸ hx))
theorem inter_bd (hL : IsChordData Γ L) (hc : c ∈ Γ.C) : c ∩ bd S = τ L c ∩ bd S := by
  apply subset_antisymm _ (inter_subset_inter_left _ (τ_subset hL hc))
  rintro x ⟨hx, hb⟩
  refine ⟨?_, hb⟩
  have hb' : Painting.IsBorder c := ⟨x, hx, hb⟩
  have h₂ := (Γ.border_cell c hc hb').1
  unfold τ
  rw [if_pos h₂]
  obtain ⟨a, b, -, h₄, -, h₅⟩ := hL c hc h₂
  rcases h₅ with h₅ | ⟨-, h₅⟩
  · exact absurd hb' h₅.1
  · rw [h₅]
    exact ⟨⟨subset_closure hx, hb⟩, fun h₆ ↦ h₆.2 hx⟩
theorem τ_subset_bd (hL : IsChordData Γ L) (hc : c ∈ Γ.C) (hb : (τ L c ∩ bd S).Nonempty) :
    τ L c ⊆ bd S ∧ (tilde c).ncard = 2 := by
  have hb' : Painting.IsBorder c := by
    obtain ⟨x, hx, hxb⟩ := hb
    exact ⟨x, τ_subset hL hc hx, hxb⟩
  have h₂ := (Γ.border_cell c hc hb').1
  refine ⟨?_, h₂⟩
  unfold τ
  rw [if_pos h₂]
  obtain ⟨a, b, -, h₄, -, h₅⟩ := hL c hc h₂
  rcases h₅ with h₅ | ⟨-, h₅⟩
  · exact absurd hb' h₅.1
  · rw [h₅]
    exact fun x hx ↦ hx.1.2
noncomputable def back (Γ : Painting S) (L : Set S → Set S) (e : Set S) : Set S :=
  Function.invFunOn (τ L) Γ.C e
theorem back_τ (hL : IsChordData Γ L) (hc : c ∈ Γ.C) : back Γ L (τ L c) = c :=
  (τ_injOn hL).leftInvOn_invFunOn hc
noncomputable def painting (Γ : Painting S) (L : Set S → Set S) (hL : IsChordData Γ L) :
    GM19.Painting S where
  U := U' Γ L
  V := Γ.N
  γ e := Γ.γ (back Γ L e)
  isClosed_U := by
    have h₁ : IsClosed (⋃ c ∈ Γ.C, W L c) :=
      Set.Finite.isClosed_biUnion Γ.finite_cells fun c hc ↦ isClosed_W hL hc
    exact Γ.finite_N.isClosed.union h₁
  V_subset := subset_union_left
  finite_V := Γ.finite_N
  bd_subset := by
    intro x hx
    by_cases hn : x ∈ Γ.N
    · exact Or.inl hn
    · have hc : pathComponentIn (Γ.U \ Γ.N) x ∈ Γ.C :=
        mem_arcComponentsIn_pathComponentIn ⟨Γ.bd_subset hx, hn⟩
      have hxc : x ∈ pathComponentIn (Γ.U \ Γ.N) x := mem_pathComponentIn_self ⟨Γ.bd_subset hx, hn⟩
      have h₁ : x ∈ τ L (pathComponentIn (Γ.U \ Γ.N) x) := by
        have h₂ := inter_bd hL hc
        have h₃ : x ∈ pathComponentIn (Γ.U \ Γ.N) x ∩ bd S := ⟨hxc, hx⟩
        rw [h₂] at h₃
        exact h₃.1
      exact (τ_subset_U' hL hc h₁).1
  finite_edges := by
    rw [arcComponents_eq hL]
    exact Γ.finite_cells.image _
  edge_shape := by
    intro e he
    rw [arcComponents_eq hL] at he
    obtain ⟨c, hc, rfl⟩ := he
    rw [tilde_τ hL hc, closure_τ hL hc]
    have hf := (Γ.cell_size c hc).1
    by_cases h : (tilde c).ncard = 2
    · left
      obtain ⟨a, b, h₁, h₂, -, -⟩ := hL c hc h
      refine ⟨h, hf, ?_, ?_⟩
      · simp only [W, if_pos h]
        obtain ⟨g, -, -⟩ := h₁
        exact ⟨g⟩
      · simp only [W, if_pos h]
        rw [h₂]
        exact (line_facts h₁).2.2.2
    · right
      have h₃ := (Γ.cell_size c hc).2.resolve_left h
      refine ⟨h₃, hf, ?_, ?_⟩
      · simp only [W, if_neg h]
        exact Γ.cell_disc c hc
      · simp only [W, if_neg h]
        exact Γ.tilde_subset c hc
  γ_nodup := by
    intro e he
    rw [arcComponents_eq hL] at he
    obtain ⟨c, hc, rfl⟩ := he
    rw [back_τ hL hc]
    exact Γ.γ_nodup c hc
  γ_set := by
    intro e he
    rw [arcComponents_eq hL] at he
    obtain ⟨c, hc, rfl⟩ := he
    rw [back_τ hL hc, tilde_τ hL hc]
    exact Γ.γ_set c hc
  border_edge := by
    intro e he hb
    rw [arcComponents_eq hL] at he
    obtain ⟨c, hc, rfl⟩ := he
    obtain ⟨h₁, h₂⟩ := τ_subset_bd hL hc hb
    rw [tilde_τ hL hc]
    exact ⟨h₂, h₁⟩
@[simp] theorem painting_E (hL : IsChordData Γ L) : (painting Γ L hL).E = τ L '' Γ.C :=
  arcComponents_eq hL
theorem painting_skAdj (hL : IsChordData Γ L) : (painting Γ L hL).skAdj = Γ.sk := by
  ext x y
  change (x ≠ y ∧ x ∈ Γ.N ∧ y ∈ Γ.N ∧ ∃ e ∈ (painting Γ L hL).E, x ∈ tilde e ∧ y ∈ tilde e) ↔
    (x ≠ y ∧ x ∈ Γ.N ∧ y ∈ Γ.N ∧ ∃ c ∈ Γ.C, x ∈ tilde c ∧ y ∈ tilde c)
  rw [painting_E]
  constructor
  · rintro ⟨h₁, h₂, h₃, _, ⟨c, hc, rfl⟩, h₄, h₅⟩
    rw [tilde_τ hL hc] at h₄ h₅
    exact ⟨h₁, h₂, h₃, c, hc, h₄, h₅⟩
  · rintro ⟨h₁, h₂, h₃, c, hc, h₄, h₅⟩
    exact ⟨h₁, h₂, h₃, _, ⟨c, hc, rfl⟩, by rwa [tilde_τ hL hc], by rwa [tilde_τ hL hc]⟩
end Thin
end GraphMinor.GM20
end
section
namespace GraphMinor.GM20
open Set Topology GraphMinor.Surface
variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T] (ψ : S ≃ₜ T)
theorem image_isClosedDisc {Δ : Set S} (h : IsClosedDisc Δ) : IsClosedDisc (ψ '' Δ) := by
  obtain ⟨φ⟩ := h
  exact ⟨φ.trans (ψ.image Δ)⟩
theorem image_isOArc {F : Set S} (h : IsOArc F) : IsOArc (ψ '' F) := by
  obtain ⟨φ⟩ := h
  exact ⟨φ.trans (ψ.image F)⟩
theorem image_discBd (Δ : Set S) : discBd (ψ '' Δ) = ψ '' discBd Δ := by
  unfold discBd
  rw [← image_bd_homeomorph (ψ.image Δ), ← image_comp, ← image_comp]
  rfl
theorem preimage_image_symm (F : Set T) : ψ '' (ψ.symm '' F) = F := by
  rw [← image_comp]
  simp
theorem symm_image_image (F : Set S) : ψ.symm '' (ψ '' F) = F := by
  simpa using preimage_image_symm ψ.symm F
end GraphMinor.GM20
end
section
namespace GraphMinor.GM20
open Set Topology GraphMinor.Surface
universe w
variable {S : Type} [TopologicalSpace S] [T2Space S]
open Thin
theorem isInternallyThreeConnected (hpull : GraphMinor.Surface.PushOffStatement)  (hS : IsSurface S) {Γ : Painting S}
    {L : Set S → Set S} (hL : IsChordData Γ L) (h3 : Γ.IsThreeConnected) (hne : Γ.C.Nonempty) :
    (Thin.painting Γ L hL).IsInternallyThreeConnected := by
  refine ⟨by rw [painting_E]; exact hne.image _, ?_⟩
  intro F hF hFU _ hcard
  change F ∩ U' Γ L ⊆ Γ.N at hFU
  change (F ∩ Γ.N).ncard + _ ≤ 2 at hcard
  let ι : Set (Set S) := {c | c ∈ Γ.C ∧ (tilde c).ncard = 2}
  haveI : Finite ι := (Γ.finite_cells.subset fun _ h ↦ h.1).to_subtype
  let T : Set (Set S) := {c | c ∈ Γ.C ∧ (tilde c).ncard ≠ 2}
  have hT : T.Finite := Γ.finite_cells.subset fun _ h ↦ h.1
  let Z : Set S := Γ.N ∪ ⋃ c ∈ T, closure c
  have hZ : IsClosed Z :=
    Γ.finite_N.isClosed.union (hT.isClosed_biUnion fun _ _ ↦ isClosed_closure)
  have hZU : Z ⊆ U' Γ L := by
    rintro x (hx | hx)
    · exact Or.inl hx
    · simp only [mem_iUnion, exists_prop] at hx
      obtain ⟨c, hc, hx⟩ := hx
      refine Or.inr (mem_biUnion hc.1 ?_)
      simp only [W, if_neg hc.2]
      exact hx
  have hmeet : ∀ {c c' : Set S}, c ∈ Γ.C → c' ∈ Γ.C → c ≠ c' → closure c ∩ closure c' ⊆ Γ.N := by
    intro c c' hc hc' hne x hx
    by_contra hn
    have h₁ : x ∈ c := by
      rw [← closure_diff hc]
      exact ⟨hx.1, hn⟩
    have h₂ : x ∈ c' := by
      rw [← closure_diff hc']
      exact ⟨hx.2, hn⟩
    exact hne (arcComponent_eq hc hc' h₁ h₂)
  obtain ⟨h, hfix, hZ', hD'⟩ := hpull S hS ι Γ.N Z (fun i ↦ closure i.1) (fun i ↦ L i.1) Γ.finite_N
    hZ (fun i ↦ Γ.cell_disc _ i.2.1)
    (fun i ↦ by
      obtain ⟨a, b, h₁, h₂, h₃, h₄⟩ := hL i.1 i.2.1 i.2.2
      have ha : a ∈ tilde i.1 := by rw [h₂]; exact Or.inl rfl
      have hb : b ∈ tilde i.1 := by rw [h₂]; exact Or.inr rfl
      refine ⟨a, b, h₁, ?_, Γ.tilde_subset _ i.2.1 ha, Γ.tilde_subset _ i.2.1 hb, h₃, ?_⟩
      · rw [Γ.closure_inter _ i.2.1, h₂]
      · rcases h₄ with ⟨h₅, h₆⟩ | ⟨-, h₅⟩
        · refine Or.inl ⟨h₆, ?_⟩
          rintro x ⟨hx, hxb⟩
          by_contra hn
          have : x ∈ i.1 := by
            rw [← closure_diff i.2.1]
            exact ⟨hx, hn⟩
          exact h₅ ⟨x, this, hxb⟩
        · exact Or.inr h₅)
    (fun i j hij ↦ hmeet i.2.1 j.2.1 fun he ↦ hij (Subtype.ext he))
    (fun i ↦ by
      rintro x ⟨hx, hx' | hx'⟩
      · exact hx'
      · simp only [mem_iUnion, exists_prop] at hx'
        obtain ⟨c, hc, hx'⟩ := hx'
        exact hmeet i.2.1 hc.1 (fun he ↦ hc.2 (he ▸ i.2.2)) ⟨hx, hx'⟩)
    F hF (fun x hx ↦ hFU ⟨hx.1, hZU hx.2⟩)
    (fun i x hx ↦ by
      refine hFU ⟨hx.1, Or.inr (mem_biUnion i.2.1 ?_)⟩
      simp only [W, if_pos i.2.2]
      exact hx.2)
  have hnorm : (h '' F) ∩ Γ.U ⊆ Γ.N := by
    rintro x ⟨hxF, hxU⟩
    by_contra hn
    have hc : pathComponentIn (Γ.U \ Γ.N) x ∈ Γ.C :=
      mem_arcComponentsIn_pathComponentIn ⟨hxU, hn⟩
    have hxc : x ∈ closure (pathComponentIn (Γ.U \ Γ.N) x) :=
      subset_closure (mem_pathComponentIn_self ⟨hxU, hn⟩)
    by_cases h₂ : (tilde (pathComponentIn (Γ.U \ Γ.N) x)).ncard = 2
    · exact hn (hD' ⟨_, hc, h₂⟩ ⟨hxF, hxc⟩)
    · exact hn (hZ' ⟨hxF, Or.inr (mem_biUnion (show _ ∈ T from ⟨hc, h₂⟩) hxc)⟩)
  have hsymm : ∀ n ∈ Γ.N, h.symm n = n := fun n hn ↦ by
    rw [Homeomorph.symm_apply_eq, hfix n hn]
  have hF' : (h '' F) ∩ Γ.N ⊆ F ∩ Γ.N := by
    rintro _ ⟨⟨y, hy, rfl⟩, hn⟩
    have h₁ := hsymm _ hn
    rw [h.symm_apply_apply] at h₁
    rw [← h₁] at hn ⊢
    exact ⟨hy, hn⟩
  have hle : ((h '' F) ∩ Γ.N).ncard ≤ 2 :=
    (Set.ncard_le_ncard hF' (Γ.finite_N.inter_of_right _)).trans (by omega)
  obtain ⟨Δ, h₁, h₂, -, h₄⟩ := h3.1 _ (image_isOArc h hF) hnorm hle
  refine ⟨h.symm '' Δ, image_isClosedDisc h.symm h₁, ?_, ?_⟩
  · rw [image_discBd, h₂, symm_image_image]
  · rintro _ ⟨⟨y, hy, rfl⟩, hn⟩
    have hyN : y = h (h.symm y) := by simp
    have h₅ : h.symm y ∈ Γ.N := hn
    rw [hfix _ h₅] at hyN
    have h₆ : y ∈ Γ.N := by rw [hyN]; exact h₅
    have h₇ := hF' ⟨h₄ ⟨hy, h₆⟩, h₆⟩
    rw [hsymm y h₆]
    exact h₇.1
theorem inter_cuff {Γ : Painting S} {L : Set S → Set S} (hL : IsChordData Γ L) {c Θ : Set S}
    (hc : c ∈ Γ.C) (hΘ : Θ ∈ cuffs S) (hne : (c ∩ Θ).Nonempty) : c ∩ Θ = τ L c := by
  obtain ⟨x, hxb, rfl⟩ := hΘ
  have hΘb : connectedComponentIn (bd S) x ⊆ bd S := connectedComponentIn_subset _ _
  have h₁ := inter_bd hL hc
  have hsub : ∀ y ∈ c ∩ connectedComponentIn (bd S) x, y ∈ τ L c := fun y hy ↦ by
    have h₂ : y ∈ c ∩ bd S := ⟨hy.1, hΘb hy.2⟩
    rw [h₁] at h₂
    exact h₂.1
  obtain ⟨y, hy⟩ := hne
  have hyτ := hsub y hy
  have hbd := (τ_subset_bd hL hc ⟨y, hyτ, hΘb hy.2⟩).1
  have hτ : τ L c ⊆ connectedComponentIn (bd S) x := by
    have h₂ := (isPathConnected_τ hL hc).isConnected.isPreconnected
    rw [connectedComponentIn_eq hy.2]
    exact h₂.subset_connectedComponentIn hyτ hbd
  exact subset_antisymm hsub fun z hz ↦ ⟨τ_subset hL hc hz, hτ hz⟩
theorem isLinearInflation_of_narrow {Γ Γ' : Painting S} {L L' : Set S → Set S}
    (hL : IsChordData Γ L) (hL' : IsChordData Γ' L') {σv : S → Set S} {σe : Set S → Set S}
    (hσ : GM19.IsLinearInflation (Thin.painting Γ L hL) (Thin.painting Γ' L' hL') σv σe) :
    IsLinearInflation Γ Γ' σv (fun c ↦ back Γ' L' (σe (τ L c))) := by
  have hmem : ∀ c ∈ Γ.C, τ L c ∈ (Thin.painting Γ L hL).E := fun c hc ↦ by
    rw [painting_E]
    exact ⟨c, hc, rfl⟩
  have key : ∀ c ∈ Γ.C, ∃ c' ∈ Γ'.C, σe (τ L c) = τ L' c' ∧ back Γ' L' (σe (τ L c)) = c' := by
    intro c hc
    have h₁ := hσ.edge_mem _ (hmem c hc)
    rw [painting_E] at h₁
    obtain ⟨c', hc', h₂⟩ := h₁
    exact ⟨c', hc', h₂.symm, by rw [← h₂, back_τ hL' hc']⟩
  have hγ : ∀ c ∈ Γ.C, (Thin.painting Γ L hL).γ (τ L c) = Γ.γ c := fun c hc ↦ by
    change Γ.γ (back Γ L (τ L c)) = _
    rw [back_τ hL hc]
  have hγ' : ∀ e, (Thin.painting Γ' L' hL').γ e = Γ'.γ (back Γ' L' e) := fun _ ↦ rfl
  have hnode : ∀ c ∈ Γ.C, ∀ (i : ℕ) (hi : i < (Γ.γ c).length), (Γ.γ c)[i] ∈ Γ.N := by
    intro c hc i hi
    have h₁ : (Γ.γ c)[i] ∈ {n | n ∈ Γ.γ c} := List.getElem_mem hi
    rw [Γ.γ_set c hc] at h₁
    exact tilde_subset_N Γ hc h₁
  have hends : ∀ c ∈ Γ.C, ∀ (i : ℕ) (hi : i < (Γ.γ c).length)
      (hi' : i < (Γ'.γ (back Γ' L' (σe (τ L c)))).length),
      (Γ'.γ (back Γ' L' (σe (τ L c))))[i] ∈ σv (Γ.γ c)[i] := by
    intro c hc i hi hi'
    have h₁ := hσ.ends _ (hmem c hc) i (by rw [hγ c hc]; exact hi) hi'
    rwa [List.getElem_of_eq (hγ c hc)] at h₁
  refine
    { cell_mem := ?_, cell_size := ?_, borders_iff := ?_, cell_injOn := ?_, orientation := ?_,
      node_nonempty := hσ.vertex_nonempty, node_subset := hσ.vertex_subset, node_connected := ?_,
      node_disjoint := hσ.vertex_disjoint, nodes := ?_, border_cell := ?_ }
  · intro c hc
    obtain ⟨c', hc', -, h₂⟩ := key c hc
    simpa only [h₂] using hc'
  · intro c hc
    obtain ⟨c', hc', h₁, h₂⟩ := key c hc
    have h₃ := hσ.edge_size _ (hmem c hc)
    rw [h₁, tilde_τ hL' hc', tilde_τ hL hc] at h₃
    simpa only [h₂] using h₃
  · intro c hc Θ hΘ
    obtain ⟨c', hc', h₁, h₂⟩ := key c hc
    have h₃ := hσ.borders_iff _ (hmem c hc) Θ hΘ
    rw [h₁] at h₃
    simp only [h₂]
    have hb : ∀ {Γ₀ : Painting S} {L₀ : Set S → Set S} (_ : IsChordData Γ₀ L₀) {c₀ : Set S},
        c₀ ∈ Γ₀.C → ((c₀ ∩ Θ).Nonempty ↔ (τ L₀ c₀ ∩ Θ).Nonempty) := by
      intro Γ₀ L₀ h₀ c₀ hc₀
      constructor
      · intro h₄
        have h₅ := inter_cuff h₀ hc₀ hΘ h₄
        obtain ⟨y, hy⟩ := h₄
        exact ⟨y, h₅ ▸ hy, hy.2⟩
      · rintro ⟨y, hy, hy'⟩
        exact ⟨y, τ_subset h₀ hc₀ hy, hy'⟩
    rw [hb hL hc, h₃, ← hb hL' hc']
  · intro c₁ h₁ c₂ h₂ he
    obtain ⟨c₁', -, h₃, h₄⟩ := key c₁ h₁
    obtain ⟨c₂', -, h₅, h₆⟩ := key c₂ h₂
    have h₇ : c₁' = c₂' := by rw [← h₄, ← h₆]; exact he
    have h₈ : σe (τ L c₁) = σe (τ L c₂) := by rw [h₃, h₅, h₇]
    exact τ_injOn hL h₁ h₂ (hσ.edge_injOn (hmem _ h₁) (hmem _ h₂) h₈)
  · intro c hc Θ hΘ hne f n n' hn hn' hpre
    obtain ⟨c', hc', h₁, h₂⟩ := key c hc
    simp only [h₂] at hn' ⊢
    have hne' : (τ L c ∩ Θ).Nonempty := by
      have h₃ := inter_cuff hL hc hΘ hne
      obtain ⟨y, hy⟩ := hne
      exact ⟨y, h₃ ▸ hy, hy.2⟩
    have h₃ := hσ.orientation _ (hmem c hc) Θ hΘ hne' f n n' (by rw [hγ c hc]; exact hn)
      (by rw [hγ', h₁, back_τ hL' hc']; exact hn') (by rw [← inter_cuff hL hc hΘ hne]; exact hpre)
    have hb := (hσ.borders_iff _ (hmem c hc) Θ hΘ).mp hne'
    rw [h₁] at hb h₃
    have hne'' : (c' ∩ Θ).Nonempty := by
      obtain ⟨y, hy, hy'⟩ := hb
      exact ⟨y, τ_subset hL' hc' hy, hy'⟩
    rw [inter_cuff hL' hc' hΘ hne'']
    exact h₃
  · intro n hn
    have h₁ := hσ.vertex_connected n hn
    rw [painting_skAdj] at h₁
    exact h₁
  · intro n hn c hc i hi hi'
    have h₁ := hends c hc i hi hi'
    constructor
    · rintro rfl
      exact h₁
    · intro h₂
      by_contra hne
      exact Set.disjoint_left.mp (hσ.vertex_disjoint _ (hnode c hc i hi) n hn hne) h₁ h₂
  · intro c' hc' hb hni
    have hb' : GM19.Painting.IsBorder (τ L' c') := by
      obtain ⟨x, hx, hx'⟩ := hb
      have h₁ : x ∈ c' ∩ bd S := ⟨hx, hx'⟩
      rw [inter_bd hL' hc'] at h₁
      exact ⟨x, h₁⟩
    have hni' : τ L' c' ∉ σe '' (Thin.painting Γ L hL).E := by
      rintro ⟨_, he, h₁⟩
      rw [painting_E] at he
      obtain ⟨c, hc, rfl⟩ := he
      refine hni ⟨c, hc, ?_⟩
      change back Γ' L' (σe (τ L c)) = c'
      rw [h₁, back_τ hL' hc']
    obtain ⟨v, hv, h₁⟩ := hσ.border_edge _ (by rw [painting_E]; exact ⟨c', hc', rfl⟩) hb' hni'
    rw [tilde_τ hL' hc'] at h₁
    exact ⟨v, hv, h₁⟩
theorem isLinearInflation_of_empty [Nonempty S] {Γ Γ' : Painting S} (hC : Γ.C = ∅) (hC' : Γ'.C = ∅)
    (hle : Γ.N.ncard ≤ Γ'.N.ncard) :
    ∃ ζn : S → Set S, IsLinearInflation Γ Γ' ζn id := by
  have hle' : Γ.N.encard ≤ Γ'.N.encard := by
    rw [← Γ.finite_N.cast_ncard_eq, ← Γ'.finite_N.cast_ncard_eq]
    exact_mod_cast hle
  obtain ⟨g, hg, hinj⟩ := Γ.finite_N.exists_injOn_of_encard_le hle'
  refine ⟨fun n ↦ {g n}, ?_⟩
  refine
    { cell_mem := ?_, cell_size := ?_, borders_iff := ?_, cell_injOn := ?_, orientation := ?_,
      node_nonempty := fun n _ ↦ singleton_nonempty _, node_subset := ?_, node_connected := ?_,
      node_disjoint := ?_, nodes := ?_, border_cell := ?_ }
  · simp [hC]
  · simp [hC]
  · simp [hC]
  · simp [hC]
  · simp [hC]
  · intro n hn _ hx
    obtain rfl := mem_singleton_iff.mp hx
    exact hg hn
  · intro n _ x y
    have : x = y := Subtype.ext (by rw [mem_singleton_iff.mp x.2, mem_singleton_iff.mp y.2])
    rw [this]
  · intro n₁ h₁ n₂ h₂ hne
    exact Set.disjoint_singleton.mpr fun he ↦ hne (hinj h₁ h₂ he)
  · simp [hC]
  · simp [hC']
theorem theorem_8_1_proof (hpaint : GraphMinor.GM20.GM19Theorem21Statement.{w}) (hpull : GraphMinor.Surface.PushOffStatement)   :
    Theorem81Statement.{w} := by
  classical
  intro S _ Ω _ hS hc hΩ Γ φ h3
  have : T2Space S := hS.2.1
  choose L hL using fun i ↦ exists_chordData (Γ i)
  by_cases hinf : {i | (Γ i).C.Nonempty}.Infinite
  · let g : ℕ → ℕ := Nat.nth fun i ↦ (Γ i).C.Nonempty
    have hg : StrictMono g := Nat.nth_strictMono hinf
    have hgm : ∀ k, (Γ (g k)).C.Nonempty := fun k ↦ Nat.nth_mem_of_infinite hinf k
    obtain ⟨k, l, hkl, σv, σe, hσ, hφ⟩ := hpaint S hS hc hΩ
      (fun k ↦ Thin.painting (Γ (g k)) (L (g k)) (hL (g k)))
      (fun k e ↦ φ (g k) (back (Γ (g k)) (L (g k)) e))
      (fun k ↦ isInternallyThreeConnected hpull hS (hL _) (h3 _) (hgm k))
    refine ⟨g k, g l, hg hkl, σv, _, isLinearInflation_of_narrow (hL _) (hL _) hσ, fun c hc ↦ ?_⟩
    have h₁ := hφ (τ (L (g k)) c) (by rw [painting_E]; exact ⟨c, hc, rfl⟩)
    simp only [back_τ (hL _) hc] at h₁
    exact h₁
  · obtain ⟨B, hB⟩ := (Set.not_infinite.mp hinf).bddAbove
    have hemp : ∀ n, (Γ (B + 1 + n)).C = ∅ := fun n ↦ by
      by_contra hne
      have := hB (nonempty_iff_ne_empty.mpr hne)
      omega
    obtain ⟨k, l, hkl, hle⟩ := (wellQuasiOrdered_le (α := ℕ))
      (fun n ↦ (Γ (B + 1 + n)).N.ncard)
    have : Nonempty S := hc.toNonempty
    obtain ⟨ζn, hζ⟩ := isLinearInflation_of_empty (hemp k) (hemp l) hle
    refine ⟨B + 1 + k, B + 1 + l, by omega, ζn, id, hζ, fun c hc' ↦ ?_⟩
    rw [hemp k] at hc'
    exact hc'.elim
end GraphMinor.GM20
end
section
namespace GraphMinor.GM20
open Set Topology GraphMinor.Surface GraphMinor.GM04 GraphMinor.GM18
universe u v
variable {α : Type u} {β : Type v}
theorem theorem_9_1_proof (hpaint : GraphMinor.GM20.GM19Theorem21Statement.{max u v}) (hpull : GraphMinor.Surface.PushOffStatement)
    (X : GradedSurface) : WellBehaved {P : UnlabeledPatchwork α β | IsHulled X P} := by
  classical
  intro Ω _ hΩ Q hQ
  obtain ⟨-, hfin, harc⟩ := cuff_statement.{0} X.S X.isSurface
  have hF : ∀ Θ ∈ cuffs X.S, Nonempty (Circle ≃ₜ Θ) := fun Θ hΘ ↦ harc Θ hΘ
  let F : CuffParam X.S := fun Θ hΘ ↦ (hF Θ hΘ).some
  obtain ⟨r, hr⟩ := (hfin.image X.ρ).bddAbove
  have hr' : ∀ Θ ∈ cuffs X.S, X.ρ Θ ≤ r := fun Θ hΘ ↦ hr ⟨Θ, hΘ, rfl⟩
  choose P hP hPc using hQ
  let A : ∀ i, Side X F (Q i) := fun i ↦ (exists_side X F (hP i) (hPc i)).some
  obtain ⟨i, j, hij, ζn, ζc, hζ, hle⟩ := GraphMinor.GM20.theorem_8_1_proof.{max u v} hpaint hpull X.S X.isSurface X.connected
    (wqo_labelOrder hΩ (2 * r + 2)) (fun i ↦ (A i).Γ) (fun i c ↦ (A i).ψ (2 * r + 2) c)
    fun i ↦ (A i).three_connected
  exact ⟨i, j, hij, InflationHyp.simulated ⟨hζ, hle, by omega, (A i).bounded hr', (A j).bounded hr'⟩⟩
end GraphMinor.GM20
end

open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1 Set
open GraphMinor GraphMinor.Surface

theorem cellsOn_eq (S : Type) [TopologicalSpace S] :
    (cellsOn S).exists.choose = fun U V => arcComponentsIn (U \ V) := by
  funext U V
  exact Set.ext ((cellsOn S).exists.choose_spec U V)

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

theorem paint_equivalence : (
  ∀ (S : Type) [TopologicalSpace S] {Ω : Type} [Preorder Ω],
  (CompactSpace S ∧ T2Space S ∧ ∀ x : S, ∃ A : Set S, ∃ B : Set (EuclideanHalfSpace 2),
    IsOpen A ∧ IsOpen B ∧ x ∈ A ∧ Nonempty (A ≃ₜ B)) →
  ConnectedSpace S → WellQuasiOrderedLE Ω →
  ∀ (U V : ℕ → Set S) (γ : ℕ → Set S → List S) (φ : ℕ → Set S → Ω),
    (∀ i, (admissiblePainting S).exists.choose (U i) (V i) (γ i)) →
    ∃ i j, i < j ∧ ∃ (f : S → Set S) (g : Set S → Set S),
      (linearInflations S).exists.choose (U i) (V i) (γ i) (U j) (V j) (γ j) f g ∧
        ∀ e ∈ (cellsOn S).exists.choose (U i) (V i), φ i e ≤ φ j (g e)) ↔ GraphMinor.GM20.GM19Theorem21Statement.{0} := by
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
open GraphMinor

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


open GraphMinor.GM04
abbrev RootRows (α β : Type) := ↥(rootedIncidences α β).exists.choose
abbrev PatchRows (α : Type) := ↥(patchesOn α).exists.choose
abbrev WorkRows (Ω α β : Type) := ↥(patchworksOn Ω α β).exists.choose

noncomputable def rootCode (α β : Type) : RootedHypergraph α β ≃ RootRows α β where
  toFun G := ⟨(incidCode α β G.toHypergraph,G.roots),
    ((rootedIncidences α β).exists.choose_spec _ _).mpr ⟨G.roots_nodup,G.roots_subset⟩⟩
  invFun X :=
    let h := ((rootedIncidences α β).exists.choose_spec X.1.1 X.1.2).mp X.property
    ⟨(incidCode α β).symm X.1.1,X.1.2,h.1,h.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem readGrp (V : Set α) (K : (⊤ : SimpleGraph α).Subgraph) :
    (groupingsOn α).exists.choose V K ↔ IsGrouping V K :=
  ((groupingsOn α).exists.choose_spec V K).trans isGrouping_iff.symm

noncomputable def patchRowCode (α : Type) : Patch α ≃ PatchRows α where
  toFun P := ⟨(P.verts,P.groupings), ((patchesOn α).exists.choose_spec _ _).mpr
    ⟨fun K h => (readGrp _ _).mpr (P.isGrouping K h),P.verts_eq⟩⟩
  invFun X :=
    let h := ((patchesOn α).exists.choose_spec X.1.1 X.1.2).mp X.property
    ⟨X.1.1,X.1.2,fun K e => (readGrp _ _).mp (h.1 K e),h.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem readFree (P : Patch α) :
    (freePatchesOn α).exists.choose (patchRowCode α P) ↔ P.IsFree := by
  rw [(freePatchesOn α).exists.choose_spec]
  exact ⟨fun h K g => h K ((readGrp _ _).mpr g), fun h K g => h K ((readGrp _ _).mp g)⟩

noncomputable def workCode (Ω α β : Type) : Patchwork Ω α β ≃ WorkRows Ω α β where
  toFun P := ⟨(rootCode α β P.G,P.dom,P.μ,fun e => patchRowCode α (P.Δ e),P.φ),
    ((patchworksOn Ω α β).exists.choose_spec _ _ _ _ _).mpr
      ⟨P.dom_subset,P.μ_nodup,P.μ_set,P.Δ_verts,fun e h t => (readFree _).mpr (P.Δ_free e h t)⟩⟩
  invFun X :=
    let h := ((patchworksOn Ω α β).exists.choose_spec X.1.1 X.1.2.1 X.1.2.2.1 X.1.2.2.2.1 X.1.2.2.2.2).mp X.property
    ⟨(rootCode α β).symm X.1.1,X.1.2.1,X.1.2.2.1,fun e => (patchRowCode α).symm (X.1.2.2.2.1 e),X.1.2.2.2.2,
      h.1,h.2.1,h.2.2.1,h.2.2.2.1,fun e he hd => (readFree _).mp (h.2.2.2.2 e he hd)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem workRow_val {Ω : Type} (P : Patchwork Ω α β) :
    (workCode Ω α β P).val = (rootCode α β P.G,P.dom,P.μ,fun e => patchRowCode α (P.Δ e),P.φ) := rfl

theorem rootRow_val (G : RootedHypergraph α β) :
    (rootCode α β G).val = (incidCode α β G.toHypergraph,G.roots) := rfl

theorem patchRow_val (D : Patch α) :
    (patchRowCode α D).val = (D.verts,D.groupings) := rfl

theorem readSimulation {Ω : Type} [Preorder Ω] (P Q : Patchwork Ω α β) :
    (simulationsOn Ω α β).exists.choose (workCode Ω α β P) (workCode Ω α β Q) ↔ Simulated P Q := by
  rw [(simulationsOn Ω α β).exists.choose_spec]
  constructor
  · rintro ⟨f,g,a,b,c,d,e,h,i,j,k,l,m,n,o,p⟩
    exact ⟨f,g,⟨a,b,c,d,e,h,i,j,k,l,m,n,o⟩,p⟩
  · rintro ⟨f,g,⟨a,b,c,d,e,h,i,j,k,l,m,n,o⟩,p⟩
    exact ⟨f,g,a,b,c,d,e,h,i,j,k,l,m,n,o,p⟩

open GraphMinor.GM18 GraphMinor.GM20

noncomputable def workSetCode (Ω α β : Type) :
    Set (Patchwork Ω α β) ≃ Set (WorkRows Ω α β) where
  toFun F := {x | (workCode Ω α β).symm x ∈ F}
  invFun F := {x | workCode Ω α β x ∈ F}
  left_inv _ := rfl
  right_inv _ := rfl

theorem readWell (F : Set (UnlabeledPatchwork α β)) :
    (wellBehavedOn α β).exists.choose (workSetCode Unit α β F) ↔ WellBehaved F := by
  rw [(wellBehavedOn α β).exists.choose_spec]
  constructor
  · intro h Ω ord ho Q hQ
    obtain ⟨i,j,lt,hs⟩ := h Ω ho (fun n => workCode Ω α β (Q n)) (by
      intro i
      obtain ⟨P,hP,hc⟩ := hQ i
      exact ⟨workCode Unit α β P,hP,congrArg (rootCode α β) hc.G_eq,hc.dom_eq,
        hc.μ_eq,fun e he => congrArg (patchRowCode α) (hc.Δ_eq he)⟩)
    exact ⟨i,j,lt,(readSimulation _ _).mp hs⟩
  · intro h Ω ord ho Q hQ
    obtain ⟨i,j,lt,hs⟩ := h Ω ho (fun n => (workCode Ω α β).symm (Q n)) (by
      intro i
      obtain ⟨P,hP,a,b,c,d⟩ := hQ i
      exact ⟨(workCode Unit α β).symm P,hP,
        congrArg (rootCode α β).symm a,b,c,fun _ he => congrArg (patchRowCode α).symm (d _ he)⟩)
    exact ⟨i,j,lt,(readSimulation _ _).mpr hs⟩

theorem readDisc (S : Type) [TopologicalSpace S] (U N : Set S) (γ : Set S → List S) :
    (discPaintings S).exists.choose U N γ ↔
    ∃ G : GM20.Painting S, G.U = U ∧ G.N = N ∧ G.γ = γ ∧ G.IsThreeConnected := by
  rw [(discPaintings S).exists.choose_spec, cellsOn_eq]
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l,m⟩
    exact ⟨⟨U,N,γ,a,b,c,d,e,f,g,h,i,j,k,l⟩,rfl,rfl,rfl,m⟩
  · rintro ⟨G,rfl,rfl,rfl,h⟩
    exact ⟨G.isClosed_U,G.N_subset,G.finite_N,G.bd_subset,G.finite_cells,G.cell_disc,
      G.cell_size,G.closure_inter,G.tilde_subset,G.border_cell,G.γ_nodup,G.γ_set,h⟩

theorem readMatch {X : GradedSurface} {G : GM20.Painting X.S} {D : Hypergraph α β}
    (h : Hull G D) (x y : X.S) (M : (⊤ : SimpleGraph α).Subgraph) :
    (matchedCells α).exists.choose (h.node x) (h.node y) (h.border x) (h.border y) M ↔
    IsCellPairing h x y M := by
  rw [(matchedCells α).exists.choose_spec,readGrp]
  exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨⟨a,b⟩,c,d,e⟩,
    fun k => ⟨k.isPairing.1,k.isPairing.2,k.verts_eq,k.adj,k.components⟩⟩

set_option maxHeartbeats 1500000 in
theorem readHull (X : GradedSurface) (P : UnlabeledPatchwork α β) :
    (hulledOn X.S α β).exists.choose X.ρ (workCode Unit α β P) ↔ IsHulled X P := by
  rw [(hulledOn X.S α β).exists.choose_spec]
  simp only [cellsOn_eq]
  constructor
  · rintro ⟨U,N,γ,f,g,b,hp,a,c,d,e,j,k,l,m,n,o,p,q,r,t,u,v,w⟩
    obtain ⟨Γ,rfl,rfl,rfl,h3⟩ := (readDisc X.S U N γ).mp hp
    let h : Hull (X := X) Γ P.G.toHypergraph := ⟨f,g,b,a,c,d,e,j,k,l,m,n,o,p,q⟩
    refine ⟨Γ,h,h3,fun z hz hn => (readFree _).mp (r z hz hn),?_,u,v,w⟩
    intro z hz hn x hx y hy hxy
    obtain ⟨M,hM,hc⟩ := t z hz hn x hx y hy hxy
    exact ⟨M,(readMatch h x y M).mp hM,hc⟩
  · rintro ⟨Γ,h,a⟩
    refine ⟨Γ.U,Γ.N,Γ.γ,h.node,h.cell,h.border,
      (readDisc X.S _ _ _).mpr ⟨Γ,rfl,rfl,rfl,a.three_connected⟩,
      h.node_injOn,h.node_mem,h.cell_bijOn,h.inc_iff,h.border_subset,h.border_disjoint,
      h.border_ncard,h.border_cuffs,h.vertexSet_eq,h.ends_internal,h.ends_border,h.border_order,
      fun z hz hn => (readFree _).mpr (a.free_internal z hz hn),?_,a.roots_nil,a.dom_eq,a.μ_internal⟩
    intro z hz hn x hx y hy hxy
    obtain ⟨M,hM,hc⟩ := a.border_pairing z hz hn x hx y hy hxy
    exact ⟨M,(readMatch h x y M).mpr hM,hc⟩

theorem readClique (G : Hypergraph α β) (p : ℕ) :
    (hasCliqueOn α β).exists.choose (incidCode α β G) p ↔ HasCliqueMinor G p :=
  (hasCliqueOn α β).exists.choose_spec _ _

open Graph

theorem gridComparison (hpaint : GraphMinor.GM20.GM19Theorem21Statement.{0})
    (hpull : GraphMinor.Surface.PushOffStatement)
    (hd : finiteHullDecomposition.exists.choose α β)
    (hp : patchability.exists.choose α β)
    (p : ℕ) (P : ℕ → UnlabeledPatchwork α β)
    (hf : ∀ i, IsFree (P i)) (hr : ∀ i, (P i).G.roots = [])
    (hc : ∀ i, ¬ HasCliqueMinor (P i).G.toHypergraph p) :
    ∃ i j, i < j ∧ Simulated (P i) (P j) := by
  rw [finiteHullDecomposition.exists.choose_spec] at hd
  rw [patchability.exists.choose_spec] at hp
  obtain ⟨θ,T,ht,htf,hT,hw⟩ := hd p
  let c := workCode Unit α β
  let s := workSetCode Unit α β
  have hgood : WellBehaved (⋃ F ∈ T, s.symm F) := by
    refine wellBehaved_biUnion htf ?_
    intro F hF
    obtain ⟨S,t,r,hs,hs',hh⟩ := hT F hF
    let X : GradedSurface := ⟨S,hs,hs',r⟩
    apply (theorem_9_1_proof hpaint hpull X).mono
    intro w h
    exact (readHull X w).mp (hh (c w) h)
  have he : s.symm (⋃₀ T) = ⋃ F ∈ T, s.symm F := by
    ext w
    exact ⟨fun ⟨F,hF,hw⟩ => mem_biUnion hF hw,fun hw =>
      let ⟨F,hF,h⟩ := mem_iUnion₂.mp hw
      ⟨F,hF,h⟩⟩
  rw [← he] at hgood
  have free (i : ℕ) (e : β) (h : e ∈ (P i).G.edgeSet) :=
    (readFree _).mpr (hf i e h)
  obtain ⟨i,j,lt,a⟩ := hp (⋃₀ T) ((readWell _).mpr hgood) θ ht (fun i => c (P i)) free
    (fun i => Set.eq_empty_of_forall_notMem fun x hx =>
      List.not_mem_nil (hr i ▸ (show x ∈ (P i).G.roots from hx)))
    (fun i => hw _ (free i) (hr i) (fun h => hc i ((readClique _ p).mp h)))
  exact ⟨i,j,lt,(readSimulation _ _).mp a⟩

section
namespace GraphMinor.GM20
open Set Graph GraphMinor.GM18 GraphMinor.GM04
universe u v
variable {α : Type u} {β : Type v}
theorem exists_isDirMinorModel_nat
    (hd : finiteHullDecomposition.exists.choose ℕ (Sym2 ℕ))
    (hpatch : patchability.exists.choose ℕ (Sym2 ℕ)) (hpaint : GraphMinor.GM20.GM19Theorem21Statement.{0}) (hpull : GraphMinor.Surface.PushOffStatement)
    (G : ℕ → Digraph ℕ (Sym2 ℕ)) (hV : ∀ n, V((G n).toGraph).Finite)
    (hE : ∀ n, E((G n).toGraph).Finite) :
    ∃ i j, i < j ∧ ∃ (ηv : ℕ → Set ℕ) (ηe : Sym2 ℕ → Sym2 ℕ), IsDirMinorModel (G i) (G j) ηv ηe := by
  let p := V((G 0).toGraph).ncard + 2 * E((G 0).toGraph).ncard
  by_cases hc : ∃ i, HasCliqueMinor (Hypergraph.ofGraph (G (i + 1)).toGraph (hV _) (hE _)) p
  · obtain ⟨i, hi⟩ := hc
    obtain ⟨ηv, ηe, hm⟩ :=
      isDirMinorModel_of_hasCliqueMinor (hV 0) (hE 0) (hV _) (hE _) le_rfl hi
    exact ⟨0, i + 1, Nat.succ_pos i, ηv, ηe, hm⟩
  · push Not at hc
    obtain ⟨i, j, hij, hsim⟩ := gridComparison hpaint hpull hd hpatch p
      (fun i ↦ digraphPatchwork (G (i + 1)) (hV _) (hE _))
      (fun i ↦ isFree_digraphPatchwork _ _ _)
      (fun i ↦ rfl) hc
    obtain ⟨ηv, ηe, hm⟩ := isDirMinorModel_of_simulated hsim
    exact ⟨i + 1, j + 1, by omega, ηv, ηe, hm⟩

end GraphMinor.GM20
end
open GraphMinor.GM20

theorem OMA.solution : OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hd hpatch hpaint hp L hv he
  obtain ⟨i,j,hij,B,f,h⟩ := exists_isDirMinorModel_nat hd hpatch (paint_equivalence.mp hpaint) hp (fun n => Digraph.ofGraph (L n)) hv he
  exact ⟨i,j,hij,B,f,h.vertex_nonempty,h.vertex_subset,h.edge_mem,h.vertex_disjoint,
    h.edge_injOn,h.inc_iff,h.isLoopAt_iff,h.connected⟩
