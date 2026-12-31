import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1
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
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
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
def skeleton (G : Hypergraph α β) : SimpleGraph α where
  Adj x y := x ≠ y ∧ ∃ e, G.Inc e x ∧ G.Inc e y
  symm := ⟨fun _ _ ⟨hxy, e, hx, hy⟩ ↦ ⟨hxy.symm, e, hy, hx⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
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
def truncation (𝒯 : Set (Hypergraph α β × Hypergraph α β)) (θ' : ℕ) :
    Set (Hypergraph α β × Hypergraph α β) :=
  {p ∈ 𝒯 | separationOrder p.1 p.2 < θ'}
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
open Metric in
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
def DiscIArcStatement : Prop :=
  ∀ {S : Type} [TopologicalSpace S] (D F : Set S) (s t : S), IsClosedDisc D → F ⊆ D →
    s ≠ t → IsLineWithEnds F s t → F ∩ discBd D = {s, t} →
    ∃ A₁ A₂ Δ₁ Δ₂ : Set S, A₁ ≠ A₂ ∧ componentsIn (discBd D \ {s, t}) = {A₁, A₂} ∧
      IsClosedDisc Δ₁ ∧ IsClosedDisc Δ₂ ∧ Δ₁ ∪ Δ₂ = D ∧ Δ₁ ∩ Δ₂ = F ∧
      discBd Δ₁ = A₁ ∪ F ∧ discBd Δ₂ = A₂ ∪ F ∧
      componentsIn (D \ F) = {Δ₁ \ F, Δ₂ \ F}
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
end GraphMinor.Surface
end

section
open GraphMinor.Surface Metric Set Topology
class SurfaceFacts : Prop where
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
  exact ⟨f16,f20⟩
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
theorem inter_le {H₁ H₂ G : Hypergraph α β} (h₁ : H₁ ≤ G) (h₂ : H₂ ≤ G) : H₁ ∩ H₂ ≤ G where
  vertexSet_subset := Set.inter_subset_left.trans h₁.vertexSet_subset
  edgeSet_subset := Set.inter_subset_left.trans h₁.edgeSet_subset
  ends_eq e he := by
    ext v
    simp only [ends, Set.mem_ofPred_eq, inter_inc]
    rw [inc_iff_of_le h₁ he.1, inc_iff_of_le h₂ he.2, and_self]
theorem inter_le_right {H₁ H₂ G : Hypergraph α β} (h₁ : H₁ ≤ G) (h₂ : H₂ ≤ G) :
    H₁ ∩ H₂ ≤ H₂ :=
  (le_iff_of_le (inter_le h₁ h₂) h₂).2 ⟨Set.inter_subset_right, Set.inter_subset_right⟩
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
theorem IsTangle.truncation {G : Hypergraph α β} {θ θ' : ℕ}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} (h𝒯 : IsTangle G θ 𝒯)
    (h1 : 1 ≤ θ') (hle : θ' ≤ θ) :
    IsTangle G θ' (truncation 𝒯 θ') where
  one_le := h1
  isSeparation _ _ h := h𝒯.isSeparation h.1
  order_lt _ _ h := h.2
  axiom1 A B hsep hord := by
    rcases h𝒯.axiom1 hsep (hord.trans_le hle) with h | h
    · exact Or.inl ⟨h, hord⟩
    · exact Or.inr ⟨h, by rwa [separationOrder_comm]⟩
  axiom2 _ _ _ _ _ _ h1 h2 h3 := h𝒯.axiom2 h1.1 h2.1 h3.1
  axiom3 _ _ h := h𝒯.axiom3 h.1
theorem theorem_2_1_proof {G : Hypergraph α β} {θ : ℕ}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} (h𝒯 : IsTangle G θ 𝒯)
    {A B : Hypergraph α β} (hAB : (A, B) ∈ 𝒯) :
    (B, A) ∉ 𝒯 := by
  intro hBA
  have hsep := h𝒯.isSeparation hAB
  apply h𝒯.axiom2 hAB hAB hBA
  rw [union_self, hsep.union_eq]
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
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric Complex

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
open Set Topology Metric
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
namespace IsChart
variable {D : Set S} {h : S → ℂ} {g : ℂ → S}
theorem g_subset (c : IsChart D h g) {Z : Set ℂ} (hZ : Z ⊆ closedBall 0 1) : g '' Z ⊆ D :=
  image_subset_iff.mpr fun _ hx => c.gm (hZ hx)
theorem g_closedBall (c : IsChart D h g) : g '' closedBall 0 1 = D := by
  refine Subset.antisymm (c.g_subset Subset.rfl) fun x hx => ?_
  exact ⟨h x, c.hm hx, c.gh hx⟩
end IsChart
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric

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
def IsConnected : Prop :=
  Γ.V.Nonempty ∧ ∀ u ∈ Γ.V, ∀ v ∈ Γ.V, Nonempty (GraphWalk Γ.toGraph u v)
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
theorem IsSubdrawing.trans {Γ₁ Γ₂ Γ₃ : Drawing S} (h₁ : Γ₁.IsSubdrawing Γ₂)
    (h₂ : Γ₂.IsSubdrawing Γ₃) : Γ₁.IsSubdrawing Γ₃ :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩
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
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface GraphMinor.Hypergraph

variable {S : Type} [TopologicalSpace S]
theorem GraphWalk.exists_isSimple {α : Type} {β : Type} {G : Graph α β} [DecidableEq α]
    {u v : α} (W : GraphWalk G u v) :
    ∃ W' : GraphWalk G u v, W'.IsSimple ∧ (∀ x ∈ W'.support, x ∈ W.support) ∧
      ∀ e ∈ W'.edges, e ∈ W.edges := by
  induction W with
  | nil h => exact ⟨.nil h, by simp [GraphWalk.IsSimple], fun _ h => h, fun _ h => h⟩
  | @cons u v w e h r ih =>
    obtain ⟨R, hR, hs, he⟩ := ih
    by_cases hu : u ∈ R.support
    · obtain ⟨R₁, R₂, rfl⟩ := R.exists_append_of_mem hu
      have hR₂ : R₂.IsSimple := by
        have hn : (R₁.support ++ R₂.support.tail).Nodup := by
          have h' : (R₁.append R₂).support.Nodup := hR
          rwa [GraphWalk.support_append] at h'
        have hd := List.nodup_append.mp hn
        unfold GraphWalk.IsSimple
        rw [R₂.support_eq_cons]
        exact List.nodup_cons.mpr ⟨fun hx => hd.2.2 u R₁.end_mem_support u hx rfl, hd.2.1⟩
      refine ⟨R₂, hR₂, fun x hx => ?_, fun e' he' => ?_⟩
      · exact List.mem_cons_of_mem _ (hs x ((GraphWalk.mem_support_append _ _).mpr (Or.inr hx)))
      · refine List.mem_cons_of_mem _ (he e' ?_)
        rw [GraphWalk.edges_append]
        exact List.mem_append_right _ he'
    · refine ⟨.cons h R, List.nodup_cons.mpr ⟨hu, hR⟩, fun x hx => ?_, fun e' he' => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · simp
        · exact List.mem_cons_of_mem _ (hs x hx)
      · rcases List.mem_cons.mp he' with rfl | he'
        · simp
        · exact List.mem_cons_of_mem _ (he _ he')
end GraphMinor.GM11
end
section
namespace GraphMinor.Surface
open Set Function Metric Topology unitInterval

theorem convex_openUnitDisc : Convex ℝ OpenUnitDisc :=
  convex_ball 0 1
theorem zero_mem_openUnitDisc : (0 : EuclideanPlane) ∈ OpenUnitDisc :=
  mem_ball_self zero_lt_one
theorem isPathConnected_openUnitDisc : IsPathConnected OpenUnitDisc :=
  convex_openUnitDisc.isPathConnected ⟨0, zero_mem_openUnitDisc⟩
theorem IsOpenDisc.isPathConnected {S : Type} [TopologicalSpace S] {Λ : Set S}
    (hΛ : IsOpenDisc Λ) : IsPathConnected Λ := by
  rcases hΛ with ⟨_, ⟨h⟩⟩
  have hpc : PathConnectedSpace OpenUnitDisc :=
    isPathConnected_iff_pathConnectedSpace.mp isPathConnected_openUnitDisc
  have hpc' : PathConnectedSpace Λ := h.surjective.pathConnectedSpace h.continuous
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
theorem deleteEdge_isSubdrawing (Γ : Drawing S) (e : Set S) : (Γ.deleteEdge e).IsSubdrawing Γ :=
  Drawing.span_isSubdrawing Γ _ _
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
end Lines
end GraphMinor.GM11
end
section
namespace GraphMinor.Surface
open Set Topology Metric
end GraphMinor.Surface
end
section
namespace GraphMinor.GM06
open Set Function Real Topology unitInterval Graph GraphMinor.Surface

def IsGraphConnected {α : Type} {β : Type} (G : Graph α β) : Prop :=
  V(G).Nonempty ∧ ∀ u ∈ V(G), ∀ v ∈ V(G), Nonempty (GraphWalk G u v)
end GraphMinor.GM06
end
section
namespace GraphMinor.GM09
open Set Topology Graph GraphMinor.Surface GraphMinor.GM06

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
def Avoids {α : Type} {β : Type} (P : Graph α β) (Z : Set α) : Prop :=
  Disjoint Z V(P)
end GraphMinor.GM09
end
section
namespace GraphMinor.GM14
open Set Topology Graph GraphMinor.Surface GraphMinor.GM06 GraphMinor.GM09 GraphMinor.GM10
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
structure IsLambdaZoneAround (H : Drawing S) (d : Set S → Set S → ℕ) (lam : ℕ)
    (z Λ : Set S) : Prop where
  z_mem : z ∈ H.A
  isOpenDisc : IsOpenDisc Λ
  z_subset : z ⊆ Λ
  isOArc_bd : IsOArc (subBd Λ)
  isClosedDisc_closure : IsClosedDisc (closure Λ)
  bd_subset_U : subBd Λ ⊆ H.U
  dist_le : ∀ x ∈ H.A, x ⊆ closure Λ → d z x ≤ lam
  two_le_of_edge : z ∈ H.E → 2 ≤ lam
def IsLambdaZone (H : Drawing S) (d : Set S → Set S → ℕ) (lam : ℕ) (Λ : Set S) : Prop :=
  ∃ z ∈ H.A, IsLambdaZoneAround H d lam z Λ
def clearedSubdrawing (H : Drawing S) (Λ : Set S) : Drawing S :=
  H.interSet (univ \ Λ)
structure IsClearedTangle (H : Drawing S)
    (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d : Set S → Set S → ℕ) (θ lam : ℕ) (Λ : Set S)
    (T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d' : Set S → Set S → ℕ) : Prop where
  hasMetric : HasTangleMetric (clearedSubdrawing H Λ) (θ - 4 * lam - 2) T' d'
  mem_of_order_lt : ∀ A B : Hypergraph S (Set S),
    (A, B) ∈ T → separationOrder A B < θ - 4 * lam - 2 →
      (A ∩ (clearedSubdrawing H Λ).toHypergraph,
        B ∩ (clearedSubdrawing H Λ).toHypergraph) ∈ T'
  dist_bounds : ∀ x ∈ H.A, ∀ y ∈ H.A,
    ∀ x' ∈ (clearedSubdrawing H Λ).A, ∀ y' ∈ (clearedSubdrawing H Λ).A,
      x ⊆ x' → y ⊆ y' → d x y - 4 * lam - 2 ≤ d' x' y' ∧ d' x' y' ≤ d x y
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
end SurfaceDefs
end GraphMinor.GM14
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

variable {S : Type} [TopologicalSpace S]
variable [T2Space S] {Γ : Drawing S}
theorem deleteEdge_V (Γ : Drawing S) (e : Set S) : (Γ.deleteEdge e).V = Γ.V := by
  apply subset_antisymm (Drawing.span_isSubdrawing Γ _ _).1
  intro x hx
  exact Or.inl ⟨hx, hx⟩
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
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval

variable {S : Type} [TopologicalSpace S]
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
theorem end_mem_V {Γ : Drawing S} {γ : Set S → I → S} (hγ : EdgePar Γ γ) {e : Set S}
    (he : e ∈ Γ.E) (b : Bool) : γ e (endOf b) ∈ Γ.V := by
  cases b
  · simpa [endOf] using hγ.zero e he
  · simpa [endOf] using hγ.one e he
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
theorem isCircuit_walkDrawing (N : Drawing S) {u : S} {W : GraphWalk N.toGraph u u}
    (hW : W.IsSimpleClosed) (hpos : 0 < W.length) : (walkDrawing N W).IsCircuit := by
  obtain ⟨W', hs, he⟩ := (walkDrawing_isSubdrawing N W).exists_walk_down W
    (by rw [walkDrawing_V]; exact fun x hx => hx) (by rw [walkDrawing_E]; exact fun e he => he)
  refine ⟨u, W', ?_, ?_, ?_, ?_⟩
  · unfold GraphWalk.IsSimpleClosed
    rw [hs, he]
    exact hW
  · have : W'.edges.length = W.edges.length := by rw [he]
    exact lt_of_lt_of_eq hpos this.symm
  · rw [walkDrawing_V, hs]
  · rw [walkDrawing_E, he]
omit [T1Space S] in
theorem mem_E_of_mem_edges {N : Drawing S} {u v : S} (W : GraphWalk N.toGraph u v) {e : Set S}
    (he : e ∈ W.edges) : e ∈ N.E := by
  induction W with
  | nil => exact absurd he List.not_mem_nil
  | cons h r ih =>
    rcases List.mem_cons.mp he with rfl | h'
    · exact h.1
    · exact ih h'
variable [T2Space S] {Γ N : Drawing S} {γ : Set S → I → S}
omit [T1Space S] in
theorem closure_inter_V_eq (hγ : EdgePar Γ γ) {e : Set S} (he : e ∈ Γ.E) :
    closure e ∩ Γ.V = {γ e (endOf false), γ e (endOf true)} := by
  ext x
  constructor
  · rintro ⟨hx, hxV⟩
    obtain ⟨b, rfl⟩ := exists_end_eq hγ he hxV hx
    cases b <;> simp
  · rintro (rfl | rfl)
    · exact ⟨end_mem_closure hγ he _, end_mem_V hγ he _⟩
    · exact ⟨end_mem_closure hγ he _, end_mem_V hγ he _⟩
omit [T1Space S] in
theorem isLink_ends (hγ : EdgePar Γ γ) (hN : N.IsSubdrawing Γ) {e : Set S} (he : e ∈ N.E) (b : Bool) :
    N.toGraph.IsLink e (γ e (endOf b)) (γ e (endOf (!b))) := by
  have hcap := closure_inter_V_eq hγ (hN.2 he)
  have hcap' : closure e ∩ N.V = {γ e (endOf false), γ e (endOf true)} := by
    rw [← hcap]
    exact hN.closure_inter_V he
  have hm : ∀ c, γ e (endOf c) ∈ N.V := fun c => by
    have : γ e (endOf c) ∈ closure e ∩ N.V := by
      rw [hcap']
      cases c <;> simp
    exact this.2
  refine ⟨he, hm _, hm _, ?_⟩
  rw [hcap']
  cases b
  · rfl
  · exact pair_comm _ _
theorem exists_circuit_of_reach (hγ : EdgePar Γ γ) (hN : N.IsSubdrawing Γ) {e : Set S} (he : e ∈ N.E)
    (hreach : Nonempty (GraphWalk (N.deleteEdge e).toGraph (γ e (endOf false)) (γ e (endOf true)))) :
    ∃ C : Drawing S, C.IsCircuit ∧ C.IsSubdrawing N ∧ e ∈ C.E := by
  classical
  set a := γ e (endOf false) with ha
  set b := γ e (endOf true) with hb
  let D := N.deleteEdge e
  have hDN : D.IsSubdrawing N := deleteEdge_isSubdrawing N e
  have hDE : D.E = N.E \ {e} := deleteEdge_E N e
  have hlink := isLink_ends hγ hN he false
  obtain ⟨P₀⟩ := hreach
  obtain ⟨P₁, hP₁, -, hP₁e⟩ := GraphWalk.exists_isSimple P₀
  have hP₁e' : ∀ f ∈ P₁.edges, f ∈ D.E := fun f hf => by
    exact mem_E_of_mem_edges P₀ (hP₁e f hf)
  obtain ⟨P, hPs, hPe⟩ := hDN.exists_walk_up P₁
  have hPsimple : P.IsSimple := by
    unfold GraphWalk.IsSimple
    rw [hPs]
    exact hP₁
  let W : GraphWalk N.toGraph a a := .cons hlink P.reverse
  have heP : e ∉ P.reverse.edges := by
    intro h
    rw [GraphWalk.edges_reverse, List.mem_reverse, hPe] at h
    have := hP₁e' e h
    rw [hDE] at this
    exact this.2 rfl
  have hW : W.IsSimpleClosed := by
    refine ⟨?_, ?_⟩
    · exact hPsimple.reverse
    · exact List.nodup_cons.mpr ⟨heP, hPsimple.reverse.edges_nodup⟩
  have hlen : 0 < W.length := by
    show 0 < (e :: P.reverse.edges).length
    simp
  refine ⟨_, isCircuit_walkDrawing N hW hlen, walkDrawing_isSubdrawing N W, ?_⟩
  rw [walkDrawing_E]
  exact List.mem_cons_self
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface Metric Complex

variable {S : Type} [TopologicalSpace S]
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
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval

variable {S : Type} [TopologicalSpace S]
variable {Γ Γ' : Drawing S} {e : Set S}
theorem closure_inter_subset_V {Γ : Drawing S} {e f : Set S} (he : e ∈ Γ.E) (hf : f ∈ Γ.E)
    (hef : e ≠ f) : closure e ∩ closure f ⊆ Γ.V := by
  rintro y ⟨h₁, h₂⟩
  by_contra hy
  exact hef (Γ.edge_eq_of_mem he hf ((Γ.closure_diff_V he).subset ⟨h₁, hy⟩)
    ((Γ.closure_diff_V hf).subset ⟨h₂, hy⟩))
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval

variable {S : Type} [TopologicalSpace S] [T2Space S]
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
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval

variable {S : Type} [TopologicalSpace S]
theorem infinite_of_isOArc {F : Set S} (hF : IsOArc F) : F.Infinite := by
  obtain ⟨f⟩ := id hF
  obtain ⟨p, -, -, -, hper, himg, -⟩ := exists_oArc_par hF (f 1).2
  have hpos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hinj : InjOn p (Ico 0 (2 * Real.pi)) := by
    intro s hs t ht h
    obtain ⟨m, hm⟩ := hper s t h
    have h₁ : (m : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith [hs.2, ht.1]
    have h₂ : -(2 * Real.pi) < (m : ℝ) * (2 * Real.pi) := by linarith [hs.1, ht.2]
    have h₃ : (m : ℝ) < 1 := by nlinarith
    have h₄ : (-1 : ℝ) < m := by nlinarith
    have h₅ : m < 1 := by exact_mod_cast h₃
    have h₆ : -1 < m := by exact_mod_cast h₄
    have h₇ : m = 0 := by omega
    rw [hm, h₇]
    simp
  rw [← himg]
  exact (Ico_infinite hpos).image hinj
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
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval

variable {S : Type} [TopologicalSpace S]
theorem not_injective_circle_real {g : Circle → ℝ} (hg : Continuous g) : ¬ Function.Injective g := by
  intro hi
  have hK : IsCompact (range g) := isCompact_range hg
  obtain ⟨z₁, hz₁⟩ : ∃ z, IsMinOn g univ z := by
    obtain ⟨z, -, h⟩ := isCompact_univ.exists_isMinOn univ_nonempty hg.continuousOn
    exact ⟨z, h⟩
  obtain ⟨z₂, hz₂⟩ : ∃ z, IsMaxOn g univ z := by
    obtain ⟨z, -, h⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hg.continuousOn
    exact ⟨z, h⟩
  have hU : IsOArc (univ : Set Circle) := ⟨(Homeomorph.Set.univ Circle).symm⟩
  have hinf : (univ : Set Circle).Infinite := infinite_of_isOArc hU
  obtain ⟨z, -, hzne⟩ : ∃ z ∈ (univ : Set Circle), z ∉ ({z₁, z₂} : Set Circle) :=
    (hinf.sdiff (toFinite _)).nonempty.imp fun z h => ⟨h.1, h.2⟩
  have hne₁ : z ≠ z₁ := fun h => hzne (Or.inl h)
  have hne₂ : z ≠ z₂ := fun h => hzne (Or.inr h)
  have hc : IsPreconnected ({z}ᶜ : Set Circle) := by
    have := (isPathConnected_oArc_diff hU (mem_univ z)).isConnected.isPreconnected
    rwa [← compl_eq_univ_sdiff] at this
  have hsub := hc.image g hg.continuousOn
  have hle₁ : g z₁ < g z := lt_of_le_of_ne (hz₁ (mem_univ z)) (fun h => hne₁ (hi h).symm)
  have hle₂ : g z < g z₂ := lt_of_le_of_ne (hz₂ (mem_univ z)) (fun h => hne₂ (hi h))
  have hord : (g '' {z}ᶜ).OrdConnected := hsub.ordConnected
  obtain ⟨w, hw, hwz⟩ := hord.out ⟨z₁, Ne.symm hne₁, rfl⟩ ⟨z₂, Ne.symm hne₂, rfl⟩ ⟨hle₁.le, hle₂.le⟩
  exact hw (hi hwz)
theorem eq_of_oArc_subset [T2Space S] {F₁ F : Set S} (h₁ : IsOArc F₁) (h : IsOArc F) (hsub : F₁ ⊆ F) :
    F₁ = F := by
  by_contra hne
  obtain ⟨a, haF, ha₁⟩ : ∃ a ∈ F, a ∉ F₁ := by
    by_contra hall
    push Not at hall
    exact hne (subset_antisymm hsub hall)
  obtain ⟨p, hp, h0, h2, hper, himg, hr⟩ := exists_oArc_par h haF
  have hpos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  obtain ⟨φ⟩ := id h₁
  have hc₁ : IsCompact F₁ := isCompact_of_isOArc h₁
  let T : Set ℝ := Icc 0 (2 * Real.pi) ∩ p ⁻¹' F₁
  have hTc : IsCompact T := isCompact_Icc.inter_right (hc₁.isClosed.preimage hp)
  have hcT : CompactSpace T := isCompact_iff_compactSpace.mp hTc
  let j : T → F₁ := fun t => ⟨p t.1, t.2.2⟩
  have hjc : Continuous j := Continuous.subtype_mk (hp.comp continuous_subtype_val) _
  have hjb : Function.Bijective j := by
    constructor
    · rintro ⟨s, hs₁, hs₂⟩ ⟨t, ht₁, ht₂⟩ hst
      have heq : p s = p t := congrArg Subtype.val hst
      have hs0 : s ≠ 0 := fun h' => ha₁ (by rw [← h0, ← h']; exact hs₂)
      have ht0 : t ≠ 0 := fun h' => ha₁ (by rw [← h0, ← h']; exact ht₂)
      have hs2 : s ≠ 2 * Real.pi := fun h' => ha₁ (by rw [← h2, ← h']; exact hs₂)
      have ht2 : t ≠ 2 * Real.pi := fun h' => ha₁ (by rw [← h2, ← h']; exact ht₂)
      have hs' : 0 < s := lt_of_le_of_ne hs₁.1 (Ne.symm hs0)
      have ht' : 0 < t := lt_of_le_of_ne ht₁.1 (Ne.symm ht0)
      have hs'' : s < 2 * Real.pi := lt_of_le_of_ne hs₁.2 hs2
      have ht'' : t < 2 * Real.pi := lt_of_le_of_ne ht₁.2 ht2
      obtain ⟨m, hm⟩ := hper s t heq
      have hm0 : m = 0 := by
        by_contra hm0
        have h₃ : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
        have h₄ : |s - t| = |(m : ℝ)| * (2 * Real.pi) := by
          rw [hm, add_sub_cancel_left, abs_mul, abs_of_pos hpos]
        have h₅ : |s - t| < 2 * Real.pi := abs_lt.mpr ⟨by linarith, by linarith⟩
        nlinarith
      exact Subtype.ext (by simpa [hm0] using hm)
    · rintro ⟨y, hy⟩
      have hyF := hsub hy
      rw [← himg] at hyF
      obtain ⟨t, ht, rfl⟩ := hyF
      exact ⟨⟨t, ⟨ht.1, ht.2.le⟩, hy⟩, rfl⟩
  have hT2 : T2Space F₁ := inferInstance
  let J := hjc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective j hjb)
  let g : Circle → ℝ := fun z => (J.symm (φ z)).1
  have hgc : Continuous g := continuous_subtype_val.comp (J.symm.continuous.comp φ.continuous)
  refine not_injective_circle_real hgc fun x y hxy => φ.injective (J.symm.injective ?_)
  exact Subtype.ext hxy
theorem edge_subset_of_oArc [T2Space S] [ConnectedSpace S] {N : Drawing S} {F e : Set S} (hF : IsOArc F)
    (hFU : F ⊆ N.U) (he : e ∈ N.E) (hne : (e ∩ F).Nonempty) : e ⊆ F := by
  obtain ⟨γ, hγ⟩ := exists_edgePar N
  have hc := hγ.cont e he
  have hFc : IsClosed F := (isCompact_of_isOArc hF).isClosed
  have hsplit : ∀ t ∈ Ioo (0 : I) 1, γ e t ∈ F → ∃ O : Set I, IsOpen O ∧ t ∈ O ∧ O ⊆ γ e ⁻¹' F := by
    intro t ht htF
    obtain ⟨p, hp, h0, -, hper, -, hr⟩ := exists_oArc_par hF htF
    have hpos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
    have hO : IsOpen (p ⁻¹' (N.U \ e)ᶜ) := (isClosed_U_sdiff_edge N he).isOpen_compl.preimage hp
    have h0O : (0 : ℝ) ∈ p ⁻¹' (N.U \ e)ᶜ := by
      change p 0 ∈ (N.U \ e)ᶜ
      rw [h0]
      exact fun h => h.2 ((hγ.image e he).subset ⟨t, ht, rfl⟩)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hO 0 h0O
    let ε : ℝ := min (δ / 2) 1
    have hε : 0 < ε := by positivity
    have hεδ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hε1 : ε ≤ 1 := min_le_right _ _
    have hpe : ∀ θ ∈ Icc (-ε) ε, p θ ∈ e := by
      intro θ hθ
      have hmem : θ ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]
        exact (abs_le.mpr hθ).trans_lt hεδ
      by_contra hn
      exact hball hmem ⟨hFU (hr (mem_range_self θ)), hn⟩
    let K : Set S := p '' Icc (-ε) ε
    have hKc : IsCompact K := isCompact_Icc.image hp
    let T' : Set I := γ e ⁻¹' K
    have hT'c : IsCompact T' := (hKc.isClosed.preimage hc).isCompact
    have hT'I : T' ⊆ Ioo 0 1 := by
      intro s hs
      obtain ⟨θ, hθ, hθs⟩ := hs
      have hsV : γ e s ∉ N.V := by
        rw [← hθs]
        exact (he.2.1 (hpe θ hθ)).2
      refine ⟨unitInterval.pos_iff_ne_zero.mpr ?_, unitInterval.lt_one_iff_ne_one.mpr ?_⟩
      · rintro rfl
        exact hsV (hγ.zero e he)
      · rintro rfl
        exact hsV (hγ.one e he)
    have hcT : CompactSpace T' := isCompact_iff_compactSpace.mp hT'c
    let j : T' → K := fun s => ⟨γ e s.1, s.2⟩
    have hjc : Continuous j := Continuous.subtype_mk (hc.comp continuous_subtype_val) _
    have hjb : Function.Bijective j := by
      constructor
      · rintro ⟨s₁, h₁⟩ ⟨s₂, h₂⟩ hs
        exact Subtype.ext (hγ.inj e he (hT'I h₁) (hT'I h₂) (congrArg Subtype.val hs))
      · rintro ⟨y, θ, hθ, rfl⟩
        obtain ⟨s, -, hs⟩ := (hγ.image e he).superset (hpe θ hθ)
        exact ⟨⟨s, θ, hθ, hs.symm⟩, Subtype.ext hs⟩
    let J := hjc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective j hjb)
    have hJ : ∀ y, γ e (J.symm y).1 = y.1 := fun y => by
      have := congrArg Subtype.val (J.apply_symm_apply y)
      exact this
    have hmemK : ∀ θ : Icc (-ε) ε, p θ.1 ∈ K := fun θ => ⟨θ.1, θ.2, rfl⟩
    let f : ℝ → ℝ := fun θ =>
      ((J.symm ⟨p (projIcc (-ε) ε (by linarith) θ).1, hmemK _⟩).1.1 : ℝ)
    have hfc : Continuous f := by
      refine continuous_subtype_val.comp (continuous_subtype_val.comp (J.symm.continuous.comp ?_))
      exact Continuous.subtype_mk (hp.comp (continuous_subtype_val.comp continuous_projIcc)) _
    have hfγ : ∀ θ ∈ Icc (-ε) ε, ∃ s : I, s.1 = f θ ∧ γ e s = p θ := by
      intro θ hθ
      refine ⟨(J.symm ⟨p (projIcc (-ε) ε (by linarith) θ).1, hmemK _⟩).1, rfl, ?_⟩
      rw [hJ]
      simp [projIcc_of_mem _ hθ]
    have hfi : InjOn f (Icc (-ε) ε) := by
      intro a ha b hb hab
      obtain ⟨s₁, h₁, h₂⟩ := hfγ a ha
      obtain ⟨s₂, h₃, h₄⟩ := hfγ b hb
      have hss : s₁ = s₂ := Subtype.ext (by rw [h₁, h₃, hab])
      have hpp : p a = p b := by rw [← h₂, ← h₄, hss]
      obtain ⟨m, hm⟩ := hper a b hpp
      have hm0 : m = 0 := by
        by_contra hm0
        have h₃ : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
        have h₄ : |a - b| = |(m : ℝ)| * (2 * Real.pi) := by
          rw [hm, add_sub_cancel_left, abs_mul, abs_of_pos hpos]
        have h₅ : |a - b| ≤ 2 := by
          rw [abs_le]
          constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
        have hpi := Real.two_le_pi
        nlinarith
      simpa [hm0] using hm
    obtain ⟨s₀, hs₀, hs₀γ⟩ := hfγ 0 ⟨by linarith, hε.le⟩
    have hs₀t : s₀ = t := hγ.inj e he (hT'I (show s₀ ∈ T' from ⟨0, ⟨by linarith, hε.le⟩, hs₀γ.symm⟩))
      ht (by rw [hs₀γ, h0])
    have hmono := hfc.continuousOn.strictMonoOn_of_injOn_Icc' (a := -ε) (b := ε) (by linarith) hfi
    let m₁ : ℝ := min (f (-ε)) (f ε)
    let m₂ : ℝ := max (f (-ε)) (f ε)
    have hbet : m₁ < f 0 ∧ f 0 < m₂ := by
      have ha : -ε ∈ Icc (-ε) ε := ⟨le_rfl, by linarith⟩
      have hb : ε ∈ Icc (-ε) ε := ⟨by linarith, le_rfl⟩
      have h0' : (0 : ℝ) ∈ Icc (-ε) ε := ⟨by linarith, hε.le⟩
      rcases hmono with h | h
      · have h₁ := h ha h0' (by linarith)
        have h₂ := h h0' hb hε
        exact ⟨(min_le_left _ _).trans_lt h₁, h₂.trans_le (le_max_right _ _)⟩
      · have h₁ := h ha h0' (by linarith)
        have h₂ := h h0' hb hε
        exact ⟨(min_le_right _ _).trans_lt h₂, h₁.trans_le (le_max_left _ _)⟩
    refine ⟨Subtype.val ⁻¹' Ioo m₁ m₂, isOpen_Ioo.preimage continuous_subtype_val, ?_, ?_⟩
    · change t.1 ∈ Ioo m₁ m₂
      rw [← hs₀t, hs₀]
      exact hbet
    · intro s hs
      have hIVT : Ioo m₁ m₂ ⊆ f '' Icc (-ε) ε := by
        have hle : -ε ≤ ε := by linarith
        have h₁ := intermediate_value_uIcc (a := -ε) (b := ε) (f := f)
          (by rw [uIcc_of_le hle]; exact hfc.continuousOn)
        rw [uIcc_of_le hle] at h₁
        intro y hy
        exact h₁ (by
          rw [mem_uIcc]
          rcases le_total (f (-ε)) (f ε) with hc' | hc'
          · left
            simp only [m₁, m₂, min_eq_left hc', max_eq_right hc'] at hy
            exact ⟨hy.1.le, hy.2.le⟩
          · right
            simp only [m₁, m₂, min_eq_right hc', max_eq_left hc'] at hy
            exact ⟨hy.1.le, hy.2.le⟩)
      obtain ⟨θ, hθ, hθs⟩ := hIVT hs
      obtain ⟨s', hs', hγs⟩ := hfγ θ hθ
      have hss : s' = s := Subtype.ext (hs'.trans hθs)
      change γ e s ∈ F
      rw [← hss, hγs]
      exact hr (mem_range_self θ)
  choose! O hOo hOm hOs using hsplit
  let u : Set I := ⋃ t ∈ Ioo (0 : I) 1 ∩ γ e ⁻¹' F, O t
  have hu : IsOpen u := isOpen_biUnion fun t ht => hOo t ht.1 ht.2
  obtain ⟨y, hye, hyF⟩ := hne
  obtain ⟨t₀, ht₀, rfl⟩ := (hγ.image e he).superset hye
  have hus : u ⊆ γ e ⁻¹' F := iUnion₂_subset fun t ht => hOs t ht.1 ht.2
  have hconn : IsPreconnected (Ioo (0 : I) 1) := isPreconnected_Ioo
  have hsub : Ioo (0 : I) 1 ⊆ u := hconn.subset_of_closure_inter_subset hu
    ⟨t₀, ht₀, mem_biUnion ⟨ht₀, hyF⟩ (hOm t₀ ht₀ hyF)⟩ (by
      rintro s ⟨hs₁, hs₂⟩
      have : s ∈ γ e ⁻¹' F := closure_minimal hus (hFc.preimage hc) hs₁
      exact mem_biUnion ⟨hs₂, this⟩ (hOm s hs₂ this))
  intro x hx
  obtain ⟨s, hs, rfl⟩ := (hγ.image e he).superset hx
  exact hus (hsub hs)
theorem exists_circuit_of_oArc [T2Space S] [ConnectedSpace S] {N : Drawing S} {F : Set S} (hF : IsOArc F)
    (hFU : F ⊆ N.U) : ∃ C : Drawing S, C.IsCircuit ∧ C.IsSubdrawing N ∧ C.U = F := by
  classical
  obtain ⟨γ, hγ⟩ := exists_edgePar N
  have hFc : IsClosed F := (isCompact_of_isOArc hF).isClosed
  let H := N.interSet F
  have hHN : H.IsSubdrawing N := Drawing.span_isSubdrawing N _ _
  have hHE : ∀ f, f ∈ H.E ↔ f ∈ N.E ∧ f ⊆ F := by
    intro f
    change f ∈ (N.span _ _).E ↔ _
    rw [N.span_E]
    exact ⟨fun h => h.1, fun h => ⟨h, h.1⟩⟩
  have hHU : H.U ⊆ F := by
    rw [H.U_eq]
    rintro x (hx | hx)
    · rcases hx with ⟨⟨-, hx⟩, -⟩ | hx
      · exact hx
      · obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp hx
        exact closure_minimal hf.1.2 hFc hxf.1
    · obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp hx
      exact closure_minimal ((hHE f).mp hf).2 hFc hxf
  obtain ⟨y₀, hy₀F, hy₀V⟩ : ∃ y ∈ F, y ∉ N.V :=
    ((infinite_of_isOArc hF).sdiff N.finite_V).nonempty.imp fun _ h => ⟨h.1, h.2⟩
  obtain ⟨e, heN, hy₀e⟩ := N.exists_edge_of_mem (hFU hy₀F) hy₀V
  have heF : e ⊆ F := edge_subset_of_oArc hF hFU heN ⟨y₀, hy₀e, hy₀F⟩
  have heH : e ∈ H.E := (hHE e).mpr ⟨heN, heF⟩
  let D := H.deleteEdge e
  have hDH : D.IsSubdrawing H := deleteEdge_isSubdrawing H e
  have hDN : D.IsSubdrawing N := hDH.trans hHN
  have hDE : D.E = H.E \ {e} := deleteEdge_E H e
  have hDV : D.V = H.V := deleteEdge_V H e
  have hDU : D.U = H.U \ e := deleteEdge_U H heH
  set a := γ e (endOf false) with ha
  set b := γ e (endOf true) with hb
  have haV : a ∈ H.V := by
    have := (isLink_ends hγ hHN heH false).2.1
    exact this
  have hbV : b ∈ H.V := (isLink_ends hγ hHN heH false).2.2.1
  have hreach : Nonempty (GraphWalk D.toGraph a b) := by
    by_contra hno
    let A : Set S := {x | Nonempty (GraphWalk D.toGraph a x)}
    have haA : a ∈ A := ⟨.nil (show a ∈ D.V from hDV ▸ haV)⟩
    have hbA : b ∉ A := hno
    have hAV : A ⊆ D.V := by
      rintro x ⟨W⟩
      exact mem_V_of_mem_support W W.end_mem_support
    have hstep : ∀ f ∈ D.E, ∀ c, γ f (endOf c) ∈ A → γ f (endOf (!c)) ∈ A := by
      rintro f hf c ⟨W⟩
      exact ⟨W.append (.cons (isLink_ends hγ hDN hf c)
        (.nil (isLink_ends hγ hDN hf c).2.2.1))⟩
    let side : Set S → Prop := fun f => γ f (endOf false) ∈ A
    have hside : ∀ f ∈ D.E, ∀ x ∈ closure f, x ∈ N.V → (side f ↔ x ∈ A) := by
      intro f hf x hxf hxV
      obtain ⟨c, rfl⟩ := exists_end_eq hγ (hDN.2 hf) hxV hxf
      cases c with
      | false => exact Iff.rfl
      | true => exact ⟨hstep f hf false, hstep f hf true⟩
    let G₁ : Set S := A ∪ ⋃ f ∈ {f | f ∈ D.E ∧ side f}, closure f
    let G₂ : Set S := (D.V \ A) ∪ ⋃ f ∈ {f | f ∈ D.E ∧ ¬ side f}, closure f
    have hfinE : ∀ P : Set S → Prop, {f | f ∈ D.E ∧ P f}.Finite := fun P =>
      D.finite_edges.subset fun _ h => h.1
    have hG₁c : IsClosed G₁ := ((D.finite_V.subset hAV).isClosed).union
      ((hfinE _).isClosed_biUnion fun _ _ => isClosed_closure)
    have hG₂c : IsClosed G₂ := ((D.finite_V.subset sdiff_subset).isClosed).union
      ((hfinE _).isClosed_biUnion fun _ _ => isClosed_closure)
    have hcl : ∀ f ∈ D.E, closure f ⊆ D.U := fun f hf => D.closure_subset_U hf
    have hG₁U : G₁ ⊆ D.U := by
      rintro x (hx | hx)
      · exact D.V_subset_U (hAV hx)
      · obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp hx
        exact hcl f hf.1 hxf
    have hG₂U : G₂ ⊆ D.U := by
      rintro x (hx | hx)
      · exact D.V_subset_U hx.1
      · obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp hx
        exact hcl f hf.1 hxf
    have hmeet : Disjoint G₁ G₂ := by
      refine disjoint_left.mpr ?_
      rintro x (hx₁ | hx₁) (hx₂ | hx₂)
      · exact hx₂.2 hx₁
      · obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp hx₂
        exact hf.2 ((hside f hf.1 x hxf (hDN.1 (hAV hx₁))).mpr hx₁)
      · obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp hx₁
        exact hx₂.2 ((hside f hf.1 x hxf (hDN.1 hx₂.1)).mp hf.2)
      · obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp hx₁
        obtain ⟨g, hg, hxg⟩ := mem_iUnion₂.mp hx₂
        have hfg : f ≠ g := fun h => hg.2 (h ▸ hf.2)
        have hxV : x ∈ N.V := closure_inter_subset_V (hDN.2 hf.1) (hDN.2 hg.1) hfg ⟨hxf, hxg⟩
        exact hg.2 ((hside g hg.1 x hxg hxV).mpr ((hside f hf.1 x hxf hxV).mp hf.2))
    obtain ⟨s₀, hs₀, rfl⟩ := (hγ.image e heN).superset hy₀e
    let P₁ : Set S := γ e '' Icc 0 s₀
    let P₂ : Set S := γ e '' Icc s₀ 1
    have hc := hγ.cont e heN
    have hP₁c : IsClosed P₁ := (isCompact_Icc.image hc).isClosed
    have hP₂c : IsClosed P₂ := (isCompact_Icc.image hc).isClosed
    have hPmem : ∀ {t : I}, t ∈ Ioo (0 : I) 1 → γ e t ∈ e := fun ht =>
      (hγ.image e heN).subset ⟨_, ht, rfl⟩
    have hsplit : ∀ t : I, t = 0 ∨ t = 1 ∨ t ∈ Ioo (0 : I) 1 := fun t => by
      by_cases h0 : t = 0
      · exact Or.inl h0
      by_cases h1 : t = 1
      · exact Or.inr (Or.inl h1)
      exact Or.inr (Or.inr ⟨unitInterval.pos_iff_ne_zero.mpr h0, unitInterval.lt_one_iff_ne_one.mpr h1⟩)
    have ha0 : γ e 0 = a := by simp [ha, endOf]
    have hb1 : γ e 1 = b := by simp [hb, endOf]
    have haF : a ∈ F := hHU (H.V_subset_U haV)
    have hbF : b ∈ F := hHU (H.V_subset_U hbV)
    have hnoe : ∀ x ∈ G₁ ∪ G₂, x ∉ e := fun x hx hxe =>
      (hDU ▸ (hx.elim (fun h => hG₁U h) fun h => hG₂U h) : x ∈ H.U \ e).2 hxe
    have hcover : F \ {γ e s₀} ⊆ (P₁ ∪ G₁) ∪ (P₂ ∪ G₂) := by
      intro x hx
      by_cases hxe : x ∈ e
      · obtain ⟨t, ht, rfl⟩ := (hγ.image e heN).superset hxe
        rcases le_total t s₀ with h | h
        · exact Or.inl (Or.inl ⟨t, ⟨unitInterval.nonneg _, h⟩, rfl⟩)
        · exact Or.inr (Or.inl ⟨t, ⟨h, unitInterval.le_one _⟩, rfl⟩)
      · by_cases hxV : x ∈ N.V
        · have hxD : x ∈ D.V := hDV ▸ (Or.inl ⟨⟨hxV, hx.1⟩, hxV⟩ : x ∈ H.V)
          by_cases hxA : x ∈ A
          · exact Or.inl (Or.inr (Or.inl hxA))
          · exact Or.inr (Or.inr (Or.inl ⟨hxD, hxA⟩))
        · obtain ⟨g, hgN, hxg⟩ := N.exists_edge_of_mem (hFU hx.1) hxV
          have hgH : g ∈ H.E := (hHE g).mpr ⟨hgN, edge_subset_of_oArc hF hFU hgN ⟨x, hxg, hx.1⟩⟩
          have hgD : g ∈ D.E := hDE ▸ ⟨hgH, fun h => hxe (mem_singleton_iff.mp h ▸ hxg)⟩
          by_cases hgs : side g
          · exact Or.inl (Or.inr (Or.inr (mem_iUnion₂.mpr ⟨g, ⟨hgD, hgs⟩, subset_closure hxg⟩)))
          · exact Or.inr (Or.inr (Or.inr (mem_iUnion₂.mpr ⟨g, ⟨hgD, hgs⟩, subset_closure hxg⟩)))
    have hpc : IsPreconnected (F \ {γ e s₀}) :=
      (isPathConnected_oArc_diff hF hy₀F).isConnected.isPreconnected
    have hes : γ e s₀ ∈ e := hPmem hs₀
    have haN : a ∈ N.V := hHN.1 haV
    have hbN : b ∈ N.V := hHN.1 hbV
    have hoff : ∀ {x}, x ∈ N.V → x ∉ e := fun hx hxe => (heN.2.1 hxe).2 hx
    obtain ⟨x, hx, hx₁, hx₂⟩ := isPreconnected_closed_iff.mp hpc (P₁ ∪ G₁) (P₂ ∪ G₂)
      (hP₁c.union hG₁c) (hP₂c.union hG₂c) hcover
      ⟨a, ⟨haF, fun h => hoff haN (mem_singleton_iff.mp h ▸ hes)⟩,
        Or.inl ⟨0, ⟨le_rfl, unitInterval.nonneg _⟩, ha0⟩⟩
      ⟨b, ⟨hbF, fun h => hoff hbN (mem_singleton_iff.mp h ▸ hes)⟩,
        Or.inl ⟨1, ⟨unitInterval.le_one _, le_rfl⟩, hb1⟩⟩
    have hs₀1 : s₀ ≠ 1 := hs₀.2.ne
    have hs₀0 : (0 : I) ≠ s₀ := hs₀.1.ne
    rcases hx₁ with ⟨t, ht, rfl⟩ | hg₁ <;> rcases hx₂ with hx₂ | hg₂
    · obtain ⟨t', ht', hte⟩ := hx₂
      rcases hsplit t with rfl | rfl | hi
      · rcases hsplit t' with rfl | rfl | hi'
        · exact not_le.mpr hs₀.1 ht'.1
        · exact hbA (by
            have h₁ : b = a := by rw [← hb1, hte, ha0]
            exact h₁ ▸ haA)
        · exact hoff haN (by
            have := hPmem hi'
            rwa [hte, ha0] at this)
      · exact hs₀1 (le_antisymm (unitInterval.le_one _) ht.2)
      · rcases hsplit t' with rfl | rfl | hi'
        · exact not_le.mpr hs₀.1 ht'.1
        · exact hoff hbN (by
            have := hPmem hi
            rwa [← hte, hb1] at this)
        · have htt : t' = t := hγ.inj e heN hi' hi hte
          subst htt
          have hts : t' = s₀ := le_antisymm ht.2 ht'.1
          exact hx.2 (by rw [hts]; rfl)
    · have hne : γ e t ∉ e := hnoe _ (Or.inr hg₂)
      rcases hsplit t with rfl | rfl | hi
      · rw [ha0] at hg₂
        rcases hg₂ with h | h
        · exact h.2 haA
        · obtain ⟨g, hg, hxg⟩ := mem_iUnion₂.mp h
          exact hg.2 ((hside g hg.1 a hxg haN).mpr haA)
      · exact hs₀1 (le_antisymm (unitInterval.le_one _) ht.2)
      · exact hne (hPmem hi)
    · obtain ⟨t', ht', hte⟩ := hx₂
      have hne : x ∉ e := hnoe _ (Or.inl hg₁)
      subst hte
      rcases hsplit t' with rfl | rfl | hi
      · exact not_le.mpr hs₀.1 ht'.1
      · rw [hb1] at hg₁
        rcases hg₁ with h | h
        · exact hbA h
        · obtain ⟨g, hg, hxg⟩ := mem_iUnion₂.mp h
          exact hbA ((hside g hg.1 b hxg hbN).mp hg.2)
      · exact hne (hPmem hi)
    · exact disjoint_left.mp hmeet hg₁ hg₂
  obtain ⟨C, hC, hCs, -⟩ := exists_circuit_of_reach hγ hHN heH hreach
  exact ⟨C, hC, hCs.trans hHN, eq_of_oArc_subset (IsCircuit.isOArc_U hC) hF (hCs.U_subset.trans hHU)⟩
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval

variable {S : Type} [TopologicalSpace S] [T2Space S] {Γ : Drawing S}
theorem exists_atom (Γ : Drawing S) (x : S) : ∃ a ∈ Γ.A, x ∈ a := by
  by_cases hV : x ∈ Γ.V
  · exact ⟨{x}, Or.inl (Or.inl ⟨x, hV, rfl⟩), rfl⟩
  by_cases hU : x ∈ Γ.U
  · obtain ⟨e, he, hx⟩ := Γ.exists_edge_of_mem hU hV
    exact ⟨e, Or.inl (Or.inr he), hx⟩
  · obtain ⟨r, hr, hx⟩ := exists_region_of_notMem hU
    exact ⟨r, Or.inr hr, hx⟩
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval

variable {S : Type} [TopologicalSpace S]
variable [T2Space S]
variable {Γ : Drawing S} {k : ℕ} {ins : Drawing S → Set S}
theorem interSet_U_subset {T : Set S} (hT : IsClosed T) : (Γ.interSet T).U ⊆ T := by
  rw [Drawing.U_eq]
  have hE : ∀ f, f ∈ (Γ.interSet T).E → f ⊆ T := fun f hf => by
    change f ∈ (Γ.span _ _).E at hf
    rw [Γ.span_E] at hf
    exact hf.1.2
  rintro x (hx | hx)
  · rcases hx with ⟨⟨-, hx⟩, -⟩ | hx
    · exact hx
    · obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp hx
      exact closure_minimal hf.1.2 hT hxf.1
  · obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp hx
    exact closure_minimal (hE f hf) hT hxf
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval

variable {S : Type} [TopologicalSpace S] {Γ : Drawing S}
variable [T2Space S] {T : Set S}
variable [ConnectedSpace S] {k : ℕ} {ins : Drawing S → Set S}
omit [ConnectedSpace S] in
theorem interSet_isSub : (Γ.interSet T).IsSubdrawing Γ := Drawing.span_isSubdrawing Γ _ _
omit [ConnectedSpace S] in
theorem mem_interSet_V {y : S} (hy : y ∈ Γ.V) (hT : y ∈ T) : y ∈ (Γ.interSet T).V := Or.inl ⟨⟨hy, hT⟩, hy⟩
end GraphMinor.GM11
end
section
namespace GraphMinor.GM14
open Set Topology Graph GraphMinor.Surface GraphMinor.GM09 GraphMinor.GM10 GraphMinor.GM11
  Hypergraph

def IsClearedTangleAux {S : Type} [TopologicalSpace S] [T1Space S]
    (Γ Γ' : Drawing S)
    (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d : Set S → Set S → ℕ) (θ k : ℕ)
    (T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d' : Set S → Set S → ℕ) : Prop :=
  HasTangleMetric Γ' (θ - 4 * k - 2) T' d' ∧
  (∀ A B : Hypergraph S (Set S),
    (A, B) ∈ T → separationOrder A B < θ - 4 * k - 2 →
      (A ∩ Γ'.toHypergraph, B ∩ Γ'.toHypergraph) ∈ T') ∧
  (∀ a ∈ Γ.A, ∀ b ∈ Γ.A, ∀ a' ∈ Γ'.A, ∀ b' ∈ Γ'.A,
    a ⊆ a' → b ⊆ b' → d a b - 4 * k - 2 ≤ d' a' b' ∧ d' a' b' ≤ d a b)
def GM12Theorem710Statement : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T1Space S],
    IsClosedSurface S → ConnectedSpace S →
    ∀ (Γ Γ' : Drawing S) (θ k : ℕ)
      (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
      (d : Set S → Set S → ℕ) (c : Set S),
      4 * k + 3 ≤ θ →
      HasTangleMetric Γ θ T d →
      c ∈ Γ.A →
      Γ'.IsSubdrawing Γ →
      (PaintingOrDrawing.drawing Γ').IsTwoCell →
      (∀ e ∈ Γ.E \ Γ'.E, d c e ≤ k) →
      (c ∈ Γ.E \ Γ'.E → 2 ≤ k) →
      (∃ (T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S))) (d' : Set S → Set S → ℕ),
        IsClearedTangleAux Γ Γ' T d θ k T' d' ∧
        ∀ (T'' : Set (Hypergraph S (Set S) × Hypergraph S (Set S))) (d'' : Set S → Set S → ℕ),
          HasTangleMetric Γ' (θ - 4 * k - 2) T'' d'' →
          (∀ a ∈ Γ.A, ∀ b ∈ Γ.A, ∀ a' ∈ Γ'.A, ∀ b' ∈ Γ'.A,
            a ⊆ a' → b ⊆ b' → d a b - 4 * k - 2 ≤ d'' a' b') →
          T'' = T')
end GraphMinor.GM14
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval

variable {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] {Γ : Drawing S}
variable {k K : ℕ} {ins : Drawing S → Set S}
omit [T2Space S] [ConnectedSpace S] in
theorem mem_interSet_V_iff [T2Space S] {T : Set S} (hT : IsClosed T) {x : S} :
    x ∈ (Γ.interSet T).V ↔ x ∈ Γ.V ∧ x ∈ T :=
  ⟨fun h => ⟨(interSet_isSub (Γ := Γ)).1 h, interSet_U_subset hT ((Γ.interSet T).V_subset_U h)⟩,
    fun h => mem_interSet_V h.1 h.2⟩
end GraphMinor.GM11
end
section
namespace GraphMinor.GM12
open Set Topology GraphMinor.Surface GraphMinor.GM11 GraphMinor.Hypergraph

def IsConnectedSub {α β : Type} (H : Hypergraph α β) : Prop :=
  ∀ a ∈ H.vertexSet, ∀ b ∈ H.vertexSet, H.skeleton.Reachable a b
def ControlsMinor {α β γ δ : Type} (G : Hypergraph α β) (θ : ℕ)
    (𝒯 : Set (Hypergraph α β × Hypergraph α β)) (L : Graph γ δ) : Prop :=
  ∃ (a : γ → Hypergraph α β) (b : δ → β),
    (∀ v ∈ L.vertexSet, (a v).IsSubhypergraph G ∧ (a v).vertexSet.Nonempty ∧ IsConnectedSub (a v)) ∧
    (∀ u ∈ L.vertexSet, ∀ v ∈ L.vertexSet, u ≠ v → Disjoint (a u).vertexSet (a v).vertexSet) ∧
    (∀ e u v, L.IsLink e u v → u ≠ v → b e ∈ G.edgeSet ∧
      (∃ x ∈ (a u).vertexSet, G.Inc (b e) x) ∧ ∃ y ∈ (a v).vertexSet, G.Inc (b e) y) ∧
    (∀ e v, L.IsLink e v v → b e ∈ G.edgeSet ∧ b e ∉ (a v).edgeSet ∧
      ∀ x, G.Inc (b e) x → x ∈ (a v).vertexSet) ∧
    (∀ e ∈ L.edgeSet, ∀ f ∈ L.edgeSet, e ≠ f → b e ≠ b f) ∧
    L.vertexSet.ncard ≤ θ ∧
    ∀ A B : Hypergraph α β, (A, B) ∈ 𝒯 → separationOrder A B < L.vertexSet.ncard →
      ∀ v ∈ L.vertexSet, ¬ (a v).vertexSet ⊆ A.vertexSet
end GraphMinor.GM12
end
section
namespace GraphMinor
open Set Function TopologicalSpace Topology
open Graph SimpleGraph GraphMinor.Hypergraph Surface GM06 GM09 GM10 GM11 GM14

variable {α : Type} {β : Type}
namespace GM15
structure IsGraphTangle (G : Graph α β) (θ : ℕ)
    (T : Set (Hypergraph α β × Hypergraph α β)) : Prop where
  finite_V : V(G).Finite
  finite_E : E(G).Finite
  isTangle : GM10.IsTangle (Hypergraph.ofGraph G finite_V finite_E) θ T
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
end GM15
end GraphMinor
end
section
namespace GraphMinor.GM15
open Set Function Topology
open Graph SimpleGraph GraphMinor.Hypergraph Surface GM06 GM09 GM10 GM11 GM14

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
open GraphMinor.Surface GraphMinor.GM06 GraphMinor.GM09 GraphMinor.GM10 GraphMinor.GM11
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
section
namespace GraphMinor.GM16
open Set Function Topology
open Graph SimpleGraph GraphMinor.Hypergraph
open GraphMinor.Surface GraphMinor.GM06 GraphMinor.GM09 GraphMinor.GM10 GraphMinor.GM11
  GraphMinor.GM14 GraphMinor.GM15

def GM12Theorem44Statement : Prop :=
  ∀ {S : Type} [TopologicalSpace S] [T2Space S],
    IsClosedSurface S → ConnectedSpace S →
    ∀ p : ℕ, ∃ θ : ℕ, 1 ≤ θ ∧
      let μ := p * (p - 1) / 2
      ∀ {α : Type} {β : Type} (G : Graph α β) (θ_star θ_span : ℕ)
        (T_star : Set (Hypergraph α β × Hypergraph α β))
        (H : Drawing S) (η : SpanEmbedding H G)
        (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
        (d : Set S → Set S → ℕ)
        (s t : Fin μ → S) (Q : Fin μ → Graph α β)
        (hSpan : IsSigmaSpan G H η θ_star θ_span T_star T),
        HasTangleMetric H θ_span T d →
        θ ≤ θ_span →
        (∀ i : Fin μ, s i ∈ H.V ∧ t i ∈ H.V ∧ s i ≠ t i) →
        Injective s → Injective t → Disjoint (range s) (range t) →
        (∀ u ∈ range s ∪ range t, ∀ v ∈ range s ∪ range t, u ≠ v → θ ≤ d {u} {v}) →
        (∀ i : Fin μ, IsHPathWithEnds G η.imageGraph (Q i) (η.vMap (s i)) (η.vMap (t i))) →
        Pairwise (fun i j => Disjoint V(Q i) V(Q j)) →
        GM12.ControlsMinor
          (Hypergraph.ofGraph G hSpan.isControlling.isTangle_star.finite_V
            hSpan.isControlling.isTangle_star.finite_E)
          θ_star T_star (completeGraph p)
def GM14Theorem92Statement : Prop :=
  ∀ {S : Type} [TopologicalSpace S] [T2Space S]
    (H : Drawing S) (θ κ : ℕ)
    (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d : Set S → Set S → ℕ) (z : Set S),
    IsClosedSurface S → ConnectedSpace S →
    HasTangleMetric H θ T d → z ∈ H.A →
    2 ≤ κ → κ + 3 ≤ θ →
    ∃ Λ : Set S, IsLambdaZoneAround H d (κ + 2) z Λ ∧
      ∀ x ∈ H.A, d z x < κ → x ⊆ Λ
def GM14Theorem93Statement : Prop :=
  ∀ {S : Type} [TopologicalSpace S] [T2Space S]
    (H : Drawing S) (θ κ : ℕ)
    (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
    (d : Set S → Set S → ℕ) (z : Set S),
    IsClosedSurface S → ConnectedSpace S →
    IsRigid H → HasTangleMetric H θ T d → z ∈ H.A →
    2 ≤ κ → κ + 6 ≤ θ →
    ∃ Λ : Set S, IsLambdaZoneAround H d (κ + 5) z Λ ∧
      IsRigid (clearedSubdrawing H Λ) ∧
      ∀ x ∈ H.A, d z x < κ → x ⊆ Λ
end GraphMinor.GM16
end
open Graph in
theorem Graph.IsSubgraph.isLink_iff' {α β : Type} {H G : Graph α β} (h : H ≤ G) {e : β} {x y : α} :
    H.IsLink e x y ↔ G.IsLink e x y ∧ e ∈ E(H) :=
  ⟨fun l => ⟨l.mono h, l.edge_mem⟩, fun p => (h.isLink_iff p.2).mpr p.1⟩
section
namespace GraphMinor.GM09
open Set Graph GraphMinor.Surface GraphMinor.GM06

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
theorem IsGraphPathWithEnds.edgeSet_finite {G P : Graph α β} {a b : α}
    (hP : IsGraphPathWithEnds G P a b) : E(P).Finite := by
  classical
  rcases hP with ⟨_, W, _, _, hE⟩
  rw [hE]
  exact W.edges.toFinset.finite_toSet.subset fun e he => List.mem_toFinset.2 he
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
namespace GraphMinor.GM14
open Set Topology Graph GraphMinor.Surface GraphMinor.GM10 GraphMinor.GM11
open GraphMinor.Hypergraph hiding union_vertexSet union_edgeSet union_inc inter_vertexSet inter_edgeSet inter_inc inter_comm union_comm

variable {S : Type} [TopologicalSpace S] [T1Space S]
omit [T1Space S] in
theorem IsOArc.isClosed [T2Space S] {F : Set S} (hF : IsOArc F) : IsClosed F := by
  obtain ⟨φ⟩ := hF
  have : CompactSpace F := φ.compactSpace
  exact (isCompact_iff_compactSpace.mpr this).isClosed
omit [T1Space S] in
theorem edge_subset_or_disjoint_of_isOArc [T2Space S] {H : Drawing S} {F e : Set S}
    (hF : IsOArc F) (hFU : F ⊆ H.U) (he : e ∈ H.E) : e ⊆ F ∨ Disjoint e F := by
  by_cases hdis : Disjoint e F
  · exact Or.inr hdis
  refine Or.inl ?_
  by_contra hnot
  obtain ⟨p, hpe, hpF⟩ := not_disjoint_iff.mp hdis
  obtain ⟨q, hqe, hqF⟩ := not_subset.mp hnot
  obtain ⟨γ, hγ, hγ0, hγ1, hinj, hγe⟩ := exists_edge_param H he
  have hFcl : IsClosed F := IsOArc.isClosed hF
  obtain ⟨φ⟩ := hF
  let T : Set unitInterval := {t ∈ Ioo (0 : unitInterval) 1 | γ t ∈ F}
  have hTopen : ∃ U : Set unitInterval, IsOpen U ∧ T = Ioo (0 : unitInterval) 1 ∩ U := by
    have hstep : ∀ t₀ ∈ T, ∃ U : Set unitInterval, IsOpen U ∧ t₀ ∈ U ∧
        Ioo (0 : unitInterval) 1 ∩ U ⊆ T := by
      rintro t₀ ⟨ht₀, ht₀F⟩
      let z₀ : Circle := φ.symm ⟨γ t₀, ht₀F⟩
      let g : ℝ → S := fun θ => (φ (z₀ * Circle.exp θ)).1
      have hg : Continuous g := by fun_prop
      have hg0 : g 0 = γ t₀ := by simp [g, z₀]
      have hge : IsOpen {θ : ℝ | g θ ∈ e} := by
        have hEq : {θ : ℝ | g θ ∈ e} = g ⁻¹' (H.U \ e)ᶜ := by
          ext θ
          simp only [mem_ofPred_eq, mem_preimage, mem_compl_iff, mem_sdiff, not_and, not_not]
          exact ⟨fun h _ => h, fun h => h (hFU (φ _).2)⟩
        rw [hEq]
        exact (isClosed_U_sdiff_edge H he).isOpen_compl.preimage hg
      have hg0e : (0 : ℝ) ∈ {θ : ℝ | g θ ∈ e} := by
        change g 0 ∈ e
        rw [hg0, ← hγe]
        exact mem_image_of_mem γ ht₀
      obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hge 0 hg0e
      have hpi := Real.pi_pos
      let ε : ℝ := min (δ₀ / 2) (Real.pi / 2)
      have hε : 0 < ε := lt_min (half_pos hδ₀) (half_pos hpi)
      have hεpi : ε ≤ Real.pi / 2 := min_le_right _ _
      let J : Set ℝ := Icc (-ε) ε
      have hJe : ∀ x ∈ J, g x ∈ e := by
        intro x hx
        refine hball ?_
        rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_lt]
        have hlt : ε < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀)
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hginj : InjOn g J := by
        intro x hx y hy hxy
        have h₁ : z₀ * Circle.exp x = z₀ * Circle.exp y := φ.injective (Subtype.ext hxy)
        have h₂ : Circle.exp x = Circle.exp y := mul_left_cancel h₁
        have hb : ε - (-ε) < 2 * Real.pi := by linarith
        exact Circle.exp_injOn_Icc hb hx hy h₂
      let Y : Set S := g '' J
      have hYcpt : IsCompact Y := isCompact_Icc.image hg
      let K : Set unitInterval := γ ⁻¹' Y
      have hKcpt : IsCompact K := (hYcpt.isClosed.preimage hγ).isCompact
      have : CompactSpace K := isCompact_iff_compactSpace.mp hKcpt
      have hKIoo : K ⊆ Ioo 0 1 := by
        intro t ⟨x, hxJ, hxt⟩
        have hte : γ t ∈ e := hxt ▸ hJe x hxJ
        refine ⟨unitInterval.pos_iff_ne_zero.mpr ?_, unitInterval.lt_one_iff_ne_one.mpr ?_⟩
        · rintro rfl; exact (he.2.1 hte).2 hγ0
        · rintro rfl; exact (he.2.1 hte).2 hγ1
      let γK : K → S := fun t => γ t.1
      have hγK : Continuous γK := hγ.comp continuous_subtype_val
      have hγKinj : Function.Injective γK := fun s t h =>
        Subtype.ext (hinj (hKIoo s.2) (hKIoo t.2) h)
      have hγKemb : IsClosedEmbedding γK := hγK.isClosedEmbedding hγKinj
      have hch : ∀ x : J, ∃ t : K, γK t = g x.1 := by
        intro x
        have hmem : g x.1 ∈ e := hJe x.1 x.2
        rw [← hγe] at hmem
        obtain ⟨t, ht, htx⟩ := hmem
        exact ⟨⟨t, ⟨x.1, x.2, htx.symm⟩⟩, htx⟩
      choose τ hτ using hch
      have hτc : Continuous τ := by
        refine hγKemb.isInducing.continuous_iff.mpr ?_
        have : γK ∘ τ = fun x : J => g x.1 := funext hτ
        rw [this]
        exact hg.comp continuous_subtype_val
      let τR : J → ℝ := fun x => (τ x).1.1
      have hτRc : Continuous τR :=
        continuous_subtype_val.comp (continuous_subtype_val.comp hτc)
      have hτRinj : Function.Injective τR := by
        intro x y hxy
        have h₁ : τ x = τ y := Subtype.ext (Subtype.ext hxy)
        have h₂ : g x.1 = g y.1 := by rw [← hτ, ← hτ, h₁]
        exact Subtype.ext (hginj x.2 y.2 h₂)
      let xL : J := ⟨-ε, by simp [J, hε.le]⟩
      let xM : J := ⟨0, by simp [J, hε.le]⟩
      let xR : J := ⟨ε, by simp [J, hε.le]⟩
      have hxLM : xL ≠ xM := fun h => by
        have : (-ε : ℝ) = 0 := congrArg Subtype.val h
        linarith
      have hxMR : xM ≠ xR := fun h => by
        have : (0 : ℝ) = ε := congrArg Subtype.val h
        linarith
      have hxLR : xL ≠ xR := fun h => by
        have : (-ε : ℝ) = ε := congrArg Subtype.val h
        linarith
      have hτM : (τ xM).1 = t₀ := by
        apply hinj (hKIoo (τ xM).2) ht₀
        change γK (τ xM) = γ t₀
        rw [hτ xM]
        exact hg0
      have hτMR : τR xM = (t₀ : ℝ) := congrArg Subtype.val hτM
      let JL : Set J := {x : J | x.1 ≤ 0}
      let JR : Set J := {x : J | 0 ≤ x.1}
      have hJL : IsPreconnected JL := by
        have hEq : JL = Subtype.val ⁻¹' Icc (-ε) 0 := by
          ext x; simp [JL, x.2.1]
        rw [hEq]
        refine (IsInducing.subtypeVal : IsInducing (Subtype.val : J → ℝ)).isPreconnected_image.mp ?_
        rw [Subtype.image_preimage_coe, inter_eq_right.mpr (Icc_subset_Icc_right hε.le)]
        exact isPreconnected_Icc
      have hJR : IsPreconnected JR := by
        have hEq : JR = Subtype.val ⁻¹' Icc 0 ε := by
          ext x; simp [JR, x.2.2]
        rw [hEq]
        refine (IsInducing.subtypeVal : IsInducing (Subtype.val : J → ℝ)).isPreconnected_image.mp ?_
        rw [Subtype.image_preimage_coe, inter_eq_right.mpr (Icc_subset_Icc_left (by linarith))]
        exact isPreconnected_Icc
      have hivL : Icc (min (τR xL) (τR xM)) (max (τR xL) (τR xM)) ⊆ τR '' JL := by
        rcases le_total (τR xL) (τR xM) with h | h
        · rw [min_eq_left h, max_eq_right h]
          exact hJL.intermediate_value (by simp [JL, xL, hε.le]) (by simp [JL, xM]) hτRc.continuousOn
        · rw [min_eq_right h, max_eq_left h]
          exact hJL.intermediate_value (by simp [JL, xM]) (by simp [JL, xL, hε.le]) hτRc.continuousOn
      have hivR : Icc (min (τR xM) (τR xR)) (max (τR xM) (τR xR)) ⊆ τR '' JR := by
        rcases le_total (τR xM) (τR xR) with h | h
        · rw [min_eq_left h, max_eq_right h]
          exact hJR.intermediate_value (by simp [JR, xM]) (by simp [JR, xR, hε.le]) hτRc.continuousOn
        · rw [min_eq_right h, max_eq_left h]
          exact hJR.intermediate_value (by simp [JR, xR, hε.le]) (by simp [JR, xM]) hτRc.continuousOn
      have hneLM : τR xL ≠ τR xM := fun h => hxLM (hτRinj h)
      have hneMR : τR xM ≠ τR xR := fun h => hxMR (hτRinj h)
      have hbetween : (τR xL < τR xM ∧ τR xM < τR xR) ∨ (τR xR < τR xM ∧ τR xM < τR xL) := by
        rcases lt_or_gt_of_ne hneLM with h₁ | h₁ <;> rcases lt_or_gt_of_ne hneMR with h₂ | h₂
        · exact Or.inl ⟨h₁, h₂⟩
        · exfalso
          rcases le_total (τR xL) (τR xR) with h₃ | h₃
          · have hm : τR xR ∈ Icc (min (τR xL) (τR xM)) (max (τR xL) (τR xM)) :=
              ⟨le_trans (min_le_left _ _) h₃, le_trans h₂.le (le_max_right _ _)⟩
            obtain ⟨z, hzJL, hz⟩ := hivL hm
            have hzxR : z = xR := hτRinj hz
            have : ε ≤ (0 : ℝ) := by simpa [JL, hzxR, xR] using hzJL
            linarith
          · have hm : τR xL ∈ Icc (min (τR xM) (τR xR)) (max (τR xM) (τR xR)) :=
              ⟨le_trans (min_le_right _ _) h₃, le_trans h₁.le (le_max_left _ _)⟩
            obtain ⟨z, hzJR, hz⟩ := hivR hm
            have hzxL : z = xL := hτRinj hz
            have : (0 : ℝ) ≤ -ε := by simpa [JR, hzxL, xL] using hzJR
            linarith
        · exfalso
          rcases le_total (τR xL) (τR xR) with h₃ | h₃
          · have hm : τR xL ∈ Icc (min (τR xM) (τR xR)) (max (τR xM) (τR xR)) :=
              ⟨le_trans (min_le_left _ _) h₁.le, le_trans h₃ (le_max_right _ _)⟩
            obtain ⟨z, hzJR, hz⟩ := hivR hm
            have hzxL : z = xL := hτRinj hz
            have : (0 : ℝ) ≤ -ε := by simpa [JR, hzxL, xL] using hzJR
            linarith
          · have hm : τR xR ∈ Icc (min (τR xL) (τR xM)) (max (τR xL) (τR xM)) :=
              ⟨le_trans (min_le_right _ _) h₂.le, le_trans h₃ (le_max_left _ _)⟩
            obtain ⟨z, hzJL, hz⟩ := hivL hm
            have hzxR : z = xR := hτRinj hz
            have : ε ≤ (0 : ℝ) := by simpa [JL, hzxR, xR] using hzJL
            linarith
        · exact Or.inr ⟨h₂, h₁⟩
      let aR : ℝ := min (τR xL) (τR xR)
      let bR : ℝ := max (τR xL) (τR xR)
      refine ⟨Subtype.val ⁻¹' Ioo aR bR, isOpen_Ioo.preimage continuous_subtype_val, ?_, ?_⟩
      · change aR < (t₀ : ℝ) ∧ (t₀ : ℝ) < bR
        rw [← hτMR]
        rcases hbetween with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact ⟨lt_of_le_of_lt (min_le_left _ _) h₁, lt_of_lt_of_le h₂ (le_max_right _ _)⟩
        · exact ⟨lt_of_le_of_lt (min_le_right _ _) h₁, lt_of_lt_of_le h₂ (le_max_left _ _)⟩
      · rintro t ⟨htI, hta, htb⟩
        have hta' : min (τR xL) (τR xR) < (t : ℝ) := hta
        have htb' : (t : ℝ) < max (τR xL) (τR xR) := htb
        refine ⟨htI, ?_⟩
        have hcov : (t : ℝ) ∈ τR '' JL ∪ τR '' JR := by
          rcases le_total (t : ℝ) (τR xM) with hle | hle
          · rcases hbetween with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
            · refine Or.inl (hivL ⟨?_, ?_⟩)
              · rw [min_eq_left h₁.le]
                rw [min_eq_left (h₁.trans h₂).le] at hta'
                exact hta'.le
              · rw [max_eq_right h₁.le]
                exact hle
            · refine Or.inr (hivR ⟨?_, ?_⟩)
              · rw [min_eq_right h₁.le]
                rw [min_eq_right (h₁.trans h₂).le] at hta'
                exact hta'.le
              · rw [max_eq_left h₁.le]
                exact hle
          · rcases hbetween with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
            · refine Or.inr (hivR ⟨?_, ?_⟩)
              · rw [min_eq_left h₂.le]
                exact hle
              · rw [max_eq_right h₂.le]
                rw [max_eq_right (h₁.trans h₂).le] at htb'
                exact htb'.le
            · refine Or.inl (hivL ⟨?_, ?_⟩)
              · rw [min_eq_right h₂.le]
                exact hle
              · rw [max_eq_left h₂.le]
                rw [max_eq_left (h₁.trans h₂).le] at htb'
                exact htb'.le
        have hmem : ∃ x : J, τR x = (t : ℝ) := by
          rcases hcov with ⟨x, -, hx⟩ | ⟨x, -, hx⟩ <;> exact ⟨x, hx⟩
        obtain ⟨x, hx⟩ := hmem
        have htx : t = (τ x).1 := Subtype.ext hx.symm
        rw [htx]
        change γK (τ x) ∈ F
        rw [hτ x]
        exact (φ _).2
    choose! U hUo htU hUs using hstep
    refine ⟨⋃ t ∈ T, U t, isOpen_biUnion fun t ht => hUo t ht, ?_⟩
    ext t
    constructor
    · intro ht
      exact ⟨ht.1, mem_iUnion₂.mpr ⟨t, ht, htU t ht⟩⟩
    · rintro ⟨htI, htU'⟩
      obtain ⟨s, hs, hts⟩ := mem_iUnion₂.mp htU'
      exact hUs s hs ⟨htI, hts⟩
  obtain ⟨U, hUo, hTU⟩ := hTopen
  have hcov : Ioo (0 : unitInterval) 1 ⊆ U ∪ (γ ⁻¹' F)ᶜ := by
    intro t ht
    by_cases htF : γ t ∈ F
    · have htT : t ∈ T := ⟨ht, htF⟩
      rw [hTU] at htT
      exact Or.inl htT.2
    · exact Or.inr htF
  obtain ⟨t₁, ht₁, rfl⟩ : p ∈ γ '' Ioo 0 1 := by rwa [hγe]
  obtain ⟨t₂, ht₂, rfl⟩ : q ∈ γ '' Ioo 0 1 := by rwa [hγe]
  have ht₁U : t₁ ∈ U := by
    have : t₁ ∈ T := ⟨ht₁, hpF⟩
    rw [hTU] at this
    exact this.2
  obtain ⟨t, htI, htU, htF⟩ := isPreconnected_Ioo U (γ ⁻¹' F)ᶜ hUo
    (hFcl.preimage hγ).isOpen_compl hcov ⟨t₁, ht₁, ht₁U⟩ ⟨t₂, ht₂, hqF⟩
  have htT : t ∈ T := by rw [hTU]; exact ⟨htI, htU⟩
  exact htF htT.2
omit [T1Space S] in
theorem isOpen_disjoint_subBd_and_closure_eq {Λ : Set S} (hΛ : IsOpen Λ) :
    Disjoint Λ (subBd Λ) ∧ closure Λ = Λ ∪ subBd Λ := by
  have hdis : Disjoint Λ (subBd Λ) := by
    refine disjoint_left.mpr fun x hx ⟨_, hxout⟩ => ?_
    obtain ⟨y, hyΛ, hyn⟩ := mem_closure_iff.mp hxout Λ hΛ hx
    exact hyn.2 hyΛ
  refine ⟨hdis, subset_antisymm ?_ (union_subset subset_closure fun _ h => h.1)⟩
  intro x hx
  by_cases hxΛ : x ∈ Λ
  · exact Or.inl hxΛ
  · exact Or.inr ⟨hx, subset_closure ⟨mem_univ _, hxΛ⟩⟩
omit [T1Space S] in
theorem edge_subset_or_subset_compl_of_zone [T2Space S] {H : Drawing S}
    {d : Set S → Set S → ℕ} {lam : ℕ} {z Λ e : Set S}
    (hZone : IsLambdaZoneAround H d lam z Λ) (he : e ∈ H.E) :
    e ⊆ Λ ∨ e ⊆ univ \ Λ := by
  obtain ⟨hdisL, hclL⟩ := isOpen_disjoint_subBd_and_closure_eq hZone.isOpenDisc.1
  rcases edge_subset_or_disjoint_of_isOArc hZone.isOArc_bd hZone.bd_subset_U he with hsub | hdis
  · exact Or.inr fun x hx => ⟨mem_univ _, fun hxΛ => disjoint_left.mp hdisL hxΛ (hsub hx)⟩
  · have hcov : e ⊆ Λ ∪ (closure Λ)ᶜ := by
      intro x hx
      by_cases hxcl : x ∈ closure Λ
      · rw [hclL] at hxcl
        exact Or.inl (hxcl.resolve_right (disjoint_left.mp hdis hx))
      · exact Or.inr hxcl
    have hdisO : Disjoint Λ (closure Λ)ᶜ :=
      disjoint_left.mpr fun x hx hxc => hxc (subset_closure hx)
    by_cases hmeet : (e ∩ Λ).Nonempty
    · obtain ⟨x, hxe, hxΛ⟩ := hmeet
      exact Or.inl ((he.2.2.1.isConnected.isPreconnected).subset_left_of_subset_union
        hZone.isOpenDisc.1 isClosed_closure.isOpen_compl hdisO hcov ⟨x, hxe, hxΛ⟩)
    · refine Or.inr fun x hxe => ⟨mem_univ _, fun hxΛ => hmeet ⟨x, hxe, hxΛ⟩⟩
theorem clearedSubdrawing_isSubdrawing (H : Drawing S) (Λ : Set S) :
    (clearedSubdrawing H Λ).IsSubdrawing H :=
  Drawing.span_isSubdrawing H _ _
theorem clearedSubdrawing_U [T2Space S] {H : Drawing S}
    {d : Set S → Set S → ℕ} {lam : ℕ} {z Λ : Set S}
    (hZone : IsLambdaZoneAround H d lam z Λ) :
    (clearedSubdrawing H Λ).U = H.U \ Λ := by
  have hcl_compl : IsClosed (univ \ Λ) := by
    rw [← compl_eq_univ_sdiff]
    exact hZone.isOpenDisc.1.isClosed_compl
  have hE : (clearedSubdrawing H Λ).E = {e | e ∈ H.E ∧ e ⊆ univ \ Λ} := by
    change (H.span _ _).E = _
    rw [H.span_E]
    ext e
    simp only [mem_inter_iff, mem_ofPred_eq]
    tauto
  apply subset_antisymm
  · rw [(clearedSubdrawing H Λ).U_eq]
    refine union_subset ?_ (iUnion₂_subset fun e he => ?_)
    · rintro x (⟨hx, hxV⟩ | hx)
      · exact ⟨H.V_subset_U hxV, hx.2.2⟩
      · obtain ⟨e, he', hxe, hxV⟩ := mem_iUnion₂.mp hx
        exact ⟨H.V_subset_U hxV, (hcl_compl.closure_subset_iff.mpr he'.1.2 hxe).2⟩
    · rw [hE] at he
      exact fun x hx => ⟨H.closure_subset_U he.1 hx,
        (hcl_compl.closure_subset_iff.mpr he.2 hx).2⟩
  · rintro x ⟨hxU, hxΛ⟩
    by_cases hxV : x ∈ H.V
    · refine (clearedSubdrawing H Λ).V_subset_U ?_
      exact Or.inl ⟨⟨hxV, mem_univ _, hxΛ⟩, hxV⟩
    · obtain ⟨e, he, hxe⟩ := H.exists_edge_of_mem hxU hxV
      rcases edge_subset_or_subset_compl_of_zone hZone he with heΛ | hec
      · exact absurd (heΛ hxe) hxΛ
      · have he' : e ∈ (clearedSubdrawing H Λ).E := by
          rw [hE]
          exact ⟨he, hec⟩
        exact (clearedSubdrawing H Λ).closure_subset_U he' (subset_closure hxe)
theorem clearedSubdrawing_region_eq_or_mem_R [T2Space S] {H : Drawing S}
    {d : Set S → Set S → ℕ} {lam : ℕ} {z Λ : Set S}
    (hZone : IsLambdaZoneAround H d lam z Λ) {r' : Set S}
    (hr' : r' ∈ (clearedSubdrawing H Λ).R) :
    r' = Λ ∨ r' ∈ H.R := by
  have hU := clearedSubdrawing_U hZone
  obtain ⟨hdisL, hclL⟩ := isOpen_disjoint_subBd_and_closure_eq hZone.isOpenDisc.1
  have hbdU' : subBd Λ ⊆ (clearedSubdrawing H Λ).U := by
    rw [hU]
    exact fun x hx => ⟨hZone.bd_subset_U hx, disjoint_right.mp hdisL hx⟩
  let O₂ : Set S := univ \ (H.U ∪ closure Λ)
  have hO₂ : IsOpen O₂ := isOpen_univ.sdiff (H.isClosed_U.union isClosed_closure)
  have hdisO : Disjoint Λ O₂ :=
    disjoint_left.mpr fun x hx hxO => hxO.2 (Or.inr (subset_closure hx))
  have hcompl : univ \ (clearedSubdrawing H Λ).U = Λ ∪ O₂ := by
    rw [hU]
    ext x
    constructor
    · rintro ⟨_, hx⟩
      by_cases hxΛ : x ∈ Λ
      · exact Or.inl hxΛ
      · refine Or.inr ⟨mem_univ _, ?_⟩
        rintro (hxU | hxcl)
        · exact hx ⟨hxU, hxΛ⟩
        · rw [hclL] at hxcl
          exact hx ⟨hZone.bd_subset_U (hxcl.resolve_left hxΛ), hxΛ⟩
    · rintro (hxΛ | ⟨_, hx⟩)
      · exact ⟨mem_univ _, fun h => h.2 hxΛ⟩
      · exact ⟨mem_univ _, fun h => hx (Or.inl h.1)⟩
  obtain ⟨x, hxU', rfl⟩ := (mem_R_iff (clearedSubdrawing H Λ)).mp hr'
  have hx_mem : x ∈ univ \ (clearedSubdrawing H Λ).U := ⟨mem_univ _, hxU'⟩
  have hcov' : connectedComponentIn (univ \ (clearedSubdrawing H Λ).U) x ⊆ Λ ∪ O₂ := by
    rw [← hcompl]
    exact connectedComponentIn_subset _ _
  rcases hcompl ▸ hx_mem with hxΛ | hxO₂
  · refine Or.inl (subset_antisymm ?_ ?_)
    · exact isPreconnected_connectedComponentIn.subset_left_of_subset_union
        hZone.isOpenDisc.1 hO₂ hdisO hcov' ⟨x, mem_connectedComponentIn hx_mem, hxΛ⟩
    · refine hZone.isOpenDisc.isPathConnected.isConnected.isPreconnected.subset_connectedComponentIn
        hxΛ ?_
      rw [hcompl]
      exact subset_union_left
  · refine Or.inr ?_
    have hxHU : x ∉ H.U := fun h => hxO₂.2 (Or.inl h)
    refine (mem_R_iff H).mpr ⟨x, hxHU, subset_antisymm ?_ ?_⟩
    · have hsubO₂ : connectedComponentIn (univ \ (clearedSubdrawing H Λ).U) x ⊆ O₂ :=
        isPreconnected_connectedComponentIn.subset_right_of_subset_union
          hZone.isOpenDisc.1 hO₂ hdisO hcov' ⟨x, mem_connectedComponentIn hx_mem, hxO₂⟩
      refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hx_mem) ?_
      exact hsubO₂.trans fun y hy => ⟨mem_univ _, fun h => hy.2 (Or.inl h)⟩
    · have hrH : connectedComponentIn (univ \ H.U) x ∈ H.R :=
        (mem_R_iff H).mpr ⟨x, hxHU, rfl⟩
      have hcovH : connectedComponentIn (univ \ H.U) x ⊆ Λ ∪ O₂ := by
        intro y hy
        have hyU : y ∉ H.U := (connectedComponentIn_subset _ _ hy).2
        by_cases hycl : y ∈ closure Λ
        · rw [hclL] at hycl
          exact Or.inl (hycl.resolve_right fun hbd => hyU (hZone.bd_subset_U hbd))
        · exact Or.inr ⟨mem_univ _, fun h => h.elim hyU hycl⟩
      have hsubO₂ : connectedComponentIn (univ \ H.U) x ⊆ O₂ :=
        isPreconnected_connectedComponentIn.subset_right_of_subset_union
          hZone.isOpenDisc.1 hO₂ hdisO hcovH
          ⟨x, mem_connectedComponentIn ⟨mem_univ _, hxHU⟩, hxO₂⟩
      refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn ⟨mem_univ _, hxHU⟩) ?_
      rw [hcompl]
      exact hsubO₂.trans subset_union_right
theorem clearedSubdrawing_isTwoCell [T2Space S] {H : Drawing S}
    {d : Set S → Set S → ℕ} {lam : ℕ} {z Λ : Set S}
    (h2cell : (PaintingOrDrawing.drawing H).IsTwoCell)
    (hZone : IsLambdaZoneAround H d lam z Λ) :
    (PaintingOrDrawing.drawing (clearedSubdrawing H Λ)).IsTwoCell := by
  refine ⟨h2cell.1, fun r' hr' => ?_⟩
  rcases clearedSubdrawing_region_eq_or_mem_R hZone hr' with rfl | hr'H
  · exact hZone.isOpenDisc
  · exact h2cell.2 r' hr'H
end GraphMinor.GM14
end
section
namespace GraphMinor.GM16
open Set Function Graph SimpleGraph GraphMinor.Hypergraph
open GraphMinor.Surface GraphMinor.GM06 GraphMinor.GM09 GraphMinor.GM10 GraphMinor.GM11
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
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set Topology GraphMinor.Surface GraphMinor.GM11

theorem drawing_walk_of_isPreconnected_U {S : Type} [TopologicalSpace S] [T2Space S]
    {D : Drawing S} (hU : IsPreconnected D.U) {a b : S} (ha : a ∈ D.V) (hb : b ∈ D.V) :
    Nonempty (GraphWalk D.toGraph a b) := by
  classical
  let R : Set S := {x | Nonempty (GraphWalk D.toGraph a x)}
  have hRV : R ⊆ D.V := by
    rintro x ⟨W⟩
    exact W.mem_vertexSet_of_mem_support W.end_mem_support
  let E₁ : Set (Set S) := {e ∈ D.E | ∃ x ∈ R, x ∈ closure e}
  let E₂ : Set (Set S) := D.E \ E₁
  have hprop : ∀ e ∈ E₁, ∀ x ∈ closure e ∩ D.V, x ∈ R := by
    rintro e ⟨he, u, ⟨W⟩, hue⟩ x hx
    by_cases hux : u = x
    · exact hux ▸ ⟨W⟩
    obtain ⟨p, q, hpq⟩ := D.toGraph.exists_isLink_of_mem_edgeSet he
    have hu : u ∈ ({p, q} : Set S) := hpq.2.2.2 ▸
      ⟨hue, W.mem_vertexSet_of_mem_support W.end_mem_support⟩
    have hx' : x ∈ ({p, q} : Set S) := hpq.2.2.2 ▸ hx
    have hlink : D.toGraph.IsLink e u x := by
      rcases hu with rfl | hu <;> rcases hx' with rfl | hx'
      · exact (hux rfl).elim
      · rw [mem_singleton_iff] at hx'
        exact hx' ▸ hpq
      · rw [mem_singleton_iff] at hu
        exact hu ▸ hpq.symm
      · rw [mem_singleton_iff] at hu hx'
        exact (hux (hu.trans hx'.symm)).elim
    exact ⟨W.append (.cons hlink (.nil hlink.right_mem))⟩
  let C₁ : Set S := R ∪ ⋃ e ∈ E₁, closure e
  let C₂ : Set S := (D.V \ R) ∪ ⋃ e ∈ E₂, closure e
  have hC₁V : ∀ x ∈ C₁, x ∈ D.V → x ∈ R := by
    rintro x (hx | hx) hxV
    · exact hx
    · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hx
      exact hprop e he x ⟨hxe, hxV⟩
  have hC₂V : ∀ x ∈ C₂, x ∈ D.V → x ∉ R := by
    rintro x (hx | hx) _
    · exact hx.2
    · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hx
      intro hxR
      exact he.2 ⟨he.1, x, hxR, hxe⟩
  have hdis : Disjoint C₁ C₂ := by
    apply disjoint_left.mpr
    intro x hx hy
    by_cases hxV : x ∈ D.V
    · exact hC₂V x hy hxV (hC₁V x hx hxV)
    obtain ⟨e, he, hxe⟩ : ∃ e ∈ E₁, x ∈ closure e :=
      by
        obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp (hx.resolve_left (fun hxR => hxV (hRV hxR)))
        exact ⟨e, he, hxe⟩
    obtain ⟨f, hf, hxf⟩ : ∃ f ∈ E₂, x ∈ closure f :=
      by
        obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp (hy.resolve_left (fun hyV => hxV hyV.1))
        exact ⟨f, hf, hxf⟩
    have hxe' : x ∈ e := by rw [← D.closure_diff_V he.1]; exact ⟨hxe, hxV⟩
    have hxf' : x ∈ f := by rw [← D.closure_diff_V hf.1]; exact ⟨hxf, hxV⟩
    have hef := D.edge_eq_of_mem he.1 hf.1 hxe' hxf'
    exact hf.2 (hef ▸ he)
  have hclosed₁ : IsClosed C₁ :=
    (D.finite_V.subset hRV).isClosed.union
      ((D.finite_edges.subset fun _ h => h.1).isClosed_biUnion fun _ _ => isClosed_closure)
  have hclosed₂ : IsClosed C₂ :=
    (D.finite_V.subset sdiff_subset).isClosed.union
      ((D.finite_edges.subset fun _ h => h.1).isClosed_biUnion fun _ _ => isClosed_closure)
  have hcover : C₁ ∪ C₂ = D.U := by
    apply subset_antisymm
    · rintro x ((hx | hx) | hx | hx)
      · exact D.V_subset_U (hRV hx)
      · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hx
        exact D.closure_subset_U he.1 hxe
      · exact D.V_subset_U hx.1
      · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hx
        exact D.closure_subset_U he.1 hxe
    · intro x hx
      rw [D.U_eq] at hx
      rcases hx with hx | hx
      · by_cases hxR : x ∈ R
        · exact Or.inl (Or.inl hxR)
        · exact Or.inr (Or.inl ⟨hx, hxR⟩)
      · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hx
        by_cases he₁ : e ∈ E₁
        · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨e, he₁, hxe⟩))
        · exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨e, ⟨he, he₁⟩, hxe⟩))
  by_contra hn
  have haPart : (D.U ∩ C₁).Nonempty := ⟨a,D.V_subset_U ha,Or.inl ⟨.nil ha⟩⟩
  have hbPart : (D.U ∩ C₂).Nonempty := ⟨b,D.V_subset_U hb,Or.inl ⟨hb,hn⟩⟩
  obtain ⟨x,_,hx₁,hx₂⟩ := (isPreconnected_closed_iff.mp hU) C₁ C₂ hclosed₁ hclosed₂
    hcover.ge haPart hbPart
  exact (disjoint_left.mp hdis) hx₁ hx₂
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
theorem tangleMetric_le_of_walk {H K : Drawing S} {ins : Drawing S → Set S}
    {θ k : ℕ} {x y x' y' : Set S}
    (hx : IsCorrespondingAtom H K x x') (hy : IsCorrespondingAtom H K y y')
    {u : S} (W : GraphWalk K.toGraph u u) (hW : W.length < 2 * θ)
    (hlen : W.length = 2 * k)
    (hxW : x' ⊆ insWalk ins K W) (hyW : y' ⊆ insWalk ins K W) :
    tangleMetric H K ins θ x y ≤ k := by
  classical
  unfold tangleMetric
  split_ifs with heq hex
  · exact Nat.zero_le _
  · exact Nat.sInf_le ⟨u, W, x', y', hx, hy, hW, hlen, hxW, hyW⟩
  · exact (hex ⟨u, W, x', y', hx, hy, hW, hxW, hyW⟩).elim
theorem tangleMetric_le_order {H K : Drawing S}
    (hK : (PaintingOrDrawing.drawing H).IsRadialDrawing K)
    (ins : Drawing S → Set S) (θ : ℕ) (x y : Set S) :
    tangleMetric H K ins θ x y ≤ θ := by
  classical
  by_cases heq : x = y
  · simp only [tangleMetric, heq, ↓reduceIte, Nat.zero_le]
  by_cases hex : ∃ (u : S) (W : GraphWalk K.toGraph u u) (x' y' : Set S),
      IsCorrespondingAtom H K x x' ∧ IsCorrespondingAtom H K y y' ∧
      W.length < 2 * θ ∧ x' ⊆ insWalk ins K W ∧ y' ⊆ insWalk ins K W
  · obtain ⟨u, W, x', y', hx, hy, hlen, hxW, hyW⟩ := hex
    have heven := closed_walk_length_eq_two_mul hK.2.1 W
    exact (tangleMetric_le_of_walk hx hy W hlen heven hxW hyW).trans (by omega)
  · simp only [tangleMetric, heq, hex, ↓reduceIte, le_refl]
end GraphMinor.GM12
end
section
namespace GraphMinor.GM12
open Set GraphMinor.Hypergraph GM10
variable {α β : Type} {G H A B : Hypergraph α β}
theorem separation_inter_subgraph (hs : G.IsSeparation A B) (hH : H ≤ G) :
    H.IsSeparation (A ∩ H) (B ∩ H) := by
  refine (isSeparation_iff_of_le (GraphMinor.GM10.inter_le_right hs.left_le hH)
    (GraphMinor.GM10.inter_le_right hs.right_le hH)).mpr ⟨?_, ?_, ?_⟩
  · rw [GraphMinor.GM10.inter_vertexSet, GraphMinor.GM10.inter_vertexSet, ← Set.union_inter_distrib_right,
      hs.vertexSet_union, Set.inter_eq_right.mpr hH.vertexSet_subset]
  · rw [GraphMinor.GM10.inter_edgeSet, GraphMinor.GM10.inter_edgeSet, ← Set.union_inter_distrib_right,
      hs.edgeSet_union, Set.inter_eq_right.mpr hH.edgeSet_subset]
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro e he
    exact hs.notMem_edgeSet_right he.1.1 he.2.1
end GraphMinor.GM12
end
section
namespace GraphMinor.GM16
open Set Function Topology
open Graph SimpleGraph GraphMinor.Hypergraph
open GraphMinor.Surface GraphMinor.GM06 GraphMinor.GM09 GraphMinor.GM10 GraphMinor.GM11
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
end GraphMinor.GM16
end

class PointInput : Prop where
  facts91 : GraphMinor.GM15.GM11Theorem91Statement
  trim : GraphMinor.GM14.GM12Theorem710Statement
  wide : GraphMinor.GM16.GM16Theorem52Statement
  broad : GraphMinor.GM16.GM14Theorem92Statement
  rigid : GraphMinor.GM16.GM14Theorem93Statement
variable [zi : PointInput]
include zi
section
namespace GraphMinor.GM16
open Set Function Topology
open Graph SimpleGraph GraphMinor.Hypergraph
open GraphMinor.Surface GraphMinor.GM06 GraphMinor.GM09 GraphMinor.GM10 GraphMinor.GM11
  GraphMinor.GM14 GraphMinor.GM15

variable {S : Type} [TopologicalSpace S] [T2Space S] {α : Type} {β : Type}
omit [T2Space S] in
theorem singleton_mem_A_of_mem_V {Γ : Drawing S} {v : S} (hv : v ∈ Γ.V) :
    ({v} : Set S) ∈ Γ.A :=
  Or.inl (Or.inl ⟨v, hv, rfl⟩)
theorem mem_clearedSubdrawing_V {H : Drawing S} {Λ : Set S} {w : S}
    (hw : w ∈ H.V) (hnot : w ∉ Λ) :
    w ∈ (clearedSubdrawing H Λ).V :=
  Or.inl ⟨⟨hw, mem_univ w, hnot⟩, hw⟩
def restrictSpan {H : Drawing S} {G : Graph α β}
    (η : SpanEmbedding H G) (V' : Set S) (E' : Set (Set S)) :
    SpanEmbedding (H.span V' E') G where
  imageGraph :=
    (η.imageGraph.induce (η.vMap '' (H.span V' E').V)).restrict (η.eMap '' (H.span V' E').E)
  vMap := η.vMap
  eMap := η.eMap
  imageGraph_le := by
    have hV_sub : η.vMap '' (H.span V' E').V ⊆ V(η.imageGraph) := by
      rw [← η.bijOn_v.image_eq]
      exact image_mono (H.spanV_subset V' E')
    exact (Graph.restrict_le.trans (Graph.induce_le hV_sub)).trans η.imageGraph_le
  bijOn_v := by
    have hV_eq :
        V((η.imageGraph.induce (η.vMap '' (H.span V' E').V)).restrict
          (η.eMap '' (H.span V' E').E)) = η.vMap '' (H.span V' E').V := by
      simp
    rw [hV_eq]
    exact (η.bijOn_v.injOn.mono (H.spanV_subset V' E')).bijOn_image
  bijOn_e := by
    have hE_eq :
        E((η.imageGraph.induce (η.vMap '' (H.span V' E').V)).restrict
          (η.eMap '' (H.span V' E').E)) = η.eMap '' (H.span V' E').E := by
      apply Subset.antisymm
      · intro b hb
        rw [edge_mem_iff_exists_isLink] at hb
        obtain ⟨x, y, hb, _⟩ := hb
        exact hb
      · rintro b ⟨e, he, rfl⟩
        have he_span : e ∈ E' ∩ H.E := by rwa [← H.span_E V' E']
        have he_img : η.eMap e ∈ E(η.imageGraph) := η.bijOn_e.mapsTo he_span.2
        rw [edge_mem_iff_exists_isLink] at he_img ⊢
        obtain ⟨x, y, hlink⟩ := he_img
        have hx_V : x ∈ V(η.imageGraph) := η.imageGraph.left_mem_of_isLink hlink
        have hy_V : y ∈ V(η.imageGraph) := η.imageGraph.left_mem_of_isLink hlink.symm
        rw [← η.bijOn_v.image_eq] at hx_V hy_V
        obtain ⟨u, huH, rfl⟩ := hx_V
        obtain ⟨v, hvH, rfl⟩ := hy_V
        have hu_cl : u ∈ closure e := (η.inc_iff e he_span.2 u huH).mp ⟨η.vMap v, hlink⟩
        have hv_cl : v ∈ closure e := (η.inc_iff e he_span.2 v hvH).mp ⟨η.vMap u, hlink.symm⟩
        have hu_span : u ∈ (H.span V' E').V :=
          Or.inr (mem_iUnion₂.mpr ⟨e, he_span, hu_cl, huH⟩)
        have hv_span : v ∈ (H.span V' E').V :=
          Or.inr (mem_iUnion₂.mpr ⟨e, he_span, hv_cl, hvH⟩)
        exact ⟨η.vMap u, η.vMap v, ⟨e, he, rfl⟩, hlink,
          ⟨u, hu_span, rfl⟩, ⟨v, hv_span, rfl⟩⟩
    rw [hE_eq]
    have hE_sub : (H.span V' E').E ⊆ H.E := by
      rw [H.span_E V' E']
      exact inter_subset_right
    exact (η.bijOn_e.injOn.mono hE_sub).bijOn_image
  inc_iff e he v hv := by
    have he_span : e ∈ E' ∩ H.E := by rwa [← H.span_E V' E']
    have hv_H : v ∈ H.V := H.spanV_subset V' E' hv
    rw [← η.inc_iff e he_span.2 v hv_H]
    constructor
    · rintro ⟨w, _, hlink, _, _⟩
      exact ⟨w, hlink⟩
    · rintro ⟨w, hlink⟩
      have hw_V : w ∈ V(η.imageGraph) := η.imageGraph.left_mem_of_isLink hlink.symm
      rw [← η.bijOn_v.image_eq] at hw_V
      obtain ⟨u, huH, rfl⟩ := hw_V
      have hu_cl : u ∈ closure e := (η.inc_iff e he_span.2 u huH).mp ⟨η.vMap v, hlink.symm⟩
      have hu_span : u ∈ (H.span V' E').V :=
        Or.inr (mem_iUnion₂.mpr ⟨e, he_span, hu_cl, huH⟩)
      exact ⟨η.vMap u, ⟨e, he, rfl⟩, hlink, ⟨v, hv, rfl⟩, ⟨u, hu_span, rfl⟩⟩
def restrictCleared {H : Drawing S} {G : Graph α β}
    (η : SpanEmbedding H G) (Λ : Set S) :
    SpanEmbedding (clearedSubdrawing H Λ) G :=
  restrictSpan η (H.V ∩ (univ \ Λ)) {e | e ∈ H.E ∧ e ⊆ univ \ Λ}
theorem restrictCleared_vMap {H : Drawing S} {G : Graph α β}
    (η : SpanEmbedding H G) (Λ : Set S) :
    (restrictCleared η Λ).vMap = η.vMap := rfl
theorem restrictCleared_imageGraph_le {H : Drawing S} {G : Graph α β}
    (η : SpanEmbedding H G) (Λ : Set S) :
    (restrictCleared η Λ).imageGraph ≤ η.imageGraph := by
  have hV_sub : η.vMap '' (clearedSubdrawing H Λ).V ⊆ V(η.imageGraph) := by
    rw [← η.bijOn_v.image_eq]
    exact image_mono (H.spanV_subset _ _)
  exact Graph.restrict_le.trans (Graph.induce_le hV_sub)
def GM16Theorem62Statement : Prop :=
  ∀ {S : Type} [TopologicalSpace S] [T2Space S],
    IsClosedSurface S → ConnectedSpace S →
    ∀ {α : Type} {β : Type} (G : Graph α β) (θ_star θ lam σ : ℕ)
      (T_star : Set (Hypergraph α β × Hypergraph α β))
      (H : Drawing S) (η : SpanEmbedding H G)
      (T T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
      (d d' : Set S → Set S → ℕ)
      (Λ : Set S) (v : α)
      (P : Fin (σ + 1) → Graph α β) (u : Fin (σ + 1) → S),
      IsSigmaSpan G H η θ_star θ T_star T →
      HasTangleMetric H θ T d →
      2 ≤ lam → 4 * lam + 3 ≤ θ →
      IsLambdaZone H d lam Λ →
      IsRigid (clearedSubdrawing H Λ) →
      IsClearedTangle H T d θ lam Λ T' d' →
      IsHorn G H η d v θ (σ + 1) P u →
      ∃ (P' : Fin σ → Graph α β) (u' : Fin σ → S),
        IsHorn G (clearedSubdrawing H Λ) (restrictCleared η Λ) d' v (θ - 4 * lam - 2) σ P' u'
theorem theorem_6_2_proof :
    GM16Theorem62Statement := by
  classical
  intro S _ _ hS hconn α β G θ_star θ lam σ T_star H η T T' d d' Λ v P u
    _hSpan hMet _hlam2 hθ_le hZone _hRigid hCleared hHorn
  rcases hHorn with ⟨hv, hu_V, hP_path, hP_inter, hP_disj, hu_dist⟩
  obtain ⟨z, hzA, hZoneAround⟩ := hZone
  obtain ⟨_, _, _, hsymm, htri, _⟩ := PointInput.facts91 H θ T d hS hconn hMet
  have hat_most_one : ∀ i j : Fin (σ + 1), u i ∈ Λ → u j ∈ Λ → i = j := by
    intro i j hui huj
    by_contra hij
    have hui_A : ({u i} : Set S) ∈ H.A := singleton_mem_A_of_mem_V (hu_V i)
    have huj_A : ({u j} : Set S) ∈ H.A := singleton_mem_A_of_mem_V (hu_V j)
    have hdi : d z {u i} ≤ lam :=
      hZoneAround.dist_le {u i} hui_A (singleton_subset_iff.mpr (subset_closure hui))
    have hdj : d z {u j} ≤ lam :=
      hZoneAround.dist_le {u j} huj_A (singleton_subset_iff.mpr (subset_closure huj))
    have hdi_symm : d {u i} z = d z {u i} := hsymm {u i} hui_A z hzA
    have htri_ij : d {u i} {u j} ≤ d {u i} z + d z {u j} := htri {u i} hui_A z hzA {u j} huj_A
    have hge : θ ≤ d {u i} {u j} := hu_dist i j hij
    omega
  have hex_emb : ∃ emb : Fin σ → Fin (σ + 1), Injective emb ∧ ∀ i : Fin σ, u (emb i) ∉ Λ := by
    by_cases hex : ∃ k : Fin (σ + 1), u k ∈ Λ
    · obtain ⟨k₀, hk₀⟩ := hex
      refine ⟨k₀.succAbove, Fin.succAbove_right_injective, fun i hui => ?_⟩
      exact Fin.succAbove_ne k₀ i (hat_most_one (k₀.succAbove i) k₀ hui hk₀)
    · refine ⟨Fin.castSucc, Fin.castSucc_injective σ, fun i hui => hex ⟨Fin.castSucc i, hui⟩⟩
  obtain ⟨emb, hemb_inj, hu_not_mem⟩ := hex_emb
  refine ⟨fun i => P (emb i), fun i => u (emb i), ?_⟩
  have hsub_V : V((restrictCleared η Λ).imageGraph) ⊆ V(η.imageGraph) :=
    (restrictCleared_imageGraph_le η Λ).vertexSet_mono
  refine ⟨⟨hv.1, fun hv' => hv.2 (hsub_V hv')⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact mem_clearedSubdrawing_V (hu_V (emb i)) (hu_not_mem i)
  · intro i
    simpa [restrictCleared_vMap] using hP_path (emb i)
  · intro i
    apply Subset.antisymm
    · calc
        V(P (emb i)) ∩ V((restrictCleared η Λ).imageGraph)
          ⊆ V(P (emb i)) ∩ V(η.imageGraph) := inter_subset_inter_right _ hsub_V
        _ = {η.vMap (u (emb i))} := hP_inter (emb i)
    · rw [singleton_subset_iff]
      have hmem_Pi : η.vMap (u (emb i)) ∈ V(P (emb i)) := by
        have : η.vMap (u (emb i)) ∈ V(P (emb i)) ∩ V(η.imageGraph) := by
          rw [hP_inter (emb i)]
          exact mem_singleton _
        exact this.1
      have hmem_H' : η.vMap (u (emb i)) ∈ V((restrictCleared η Λ).imageGraph) :=
        (restrictCleared η Λ).bijOn_v.mapsTo
          (mem_clearedSubdrawing_V (hu_V (emb i)) (hu_not_mem i))
      exact ⟨hmem_Pi, hmem_H'⟩
  · intro i j hij
    exact hP_disj (emb i) (emb j) (fun h_eq => hij (hemb_inj h_eq))
  · intro i j hij
    have hemb_ne : emb i ≠ emb j := fun h_eq => hij (hemb_inj h_eq)
    have hui_A : ({u (emb i)} : Set S) ∈ H.A := singleton_mem_A_of_mem_V (hu_V (emb i))
    have huj_A : ({u (emb j)} : Set S) ∈ H.A := singleton_mem_A_of_mem_V (hu_V (emb j))
    have hui_A' : ({u (emb i)} : Set S) ∈ (clearedSubdrawing H Λ).A :=
      singleton_mem_A_of_mem_V (mem_clearedSubdrawing_V (hu_V (emb i)) (hu_not_mem i))
    have huj_A' : ({u (emb j)} : Set S) ∈ (clearedSubdrawing H Λ).A :=
      singleton_mem_A_of_mem_V (mem_clearedSubdrawing_V (hu_V (emb j)) (hu_not_mem j))
    have hbd := (hCleared.dist_bounds {u (emb i)} hui_A {u (emb j)} huj_A
      {u (emb i)} hui_A' {u (emb j)} huj_A' Subset.rfl Subset.rfl).1
    have hge := hu_dist (emb i) (emb j) hemb_ne
    dsimp only
    omega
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
namespace GraphMinor.GM14
open Set Topology Graph GraphMinor.Surface GraphMinor.GM10 GraphMinor.GM11
open GraphMinor.Hypergraph hiding union_vertexSet union_edgeSet union_inc inter_vertexSet inter_edgeSet inter_inc inter_comm union_comm

variable {S : Type} [TopologicalSpace S] [T1Space S]
theorem theorem_3_2_of_710
    (hS : IsClosedSurface S) (hConn : ConnectedSpace S)
    {H : Drawing S} {θ lam : ℕ}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ} {z Λ : Set S}
    (hθ : 4 * lam + 3 ≤ θ)
    (hMetric : HasTangleMetric H θ T d)
    (hZone : IsLambdaZoneAround H d lam z Λ) :
    ∃ (T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S))) (d' : Set S → Set S → ℕ),
      IsClearedTangle H T d θ lam Λ T' d' ∧
      ∀ (T'' : Set (Hypergraph S (Set S) × Hypergraph S (Set S))) (d'' : Set S → Set S → ℕ),
        IsClearedTangle H T d θ lam Λ T'' d'' → T'' = T' := by
  have : T2Space S := hS.2.1
  have hSub : (clearedSubdrawing H Λ).IsSubdrawing H := clearedSubdrawing_isSubdrawing H Λ
  have h2cell' : (PaintingOrDrawing.drawing (clearedSubdrawing H Λ)).IsTwoCell :=
    clearedSubdrawing_isTwoCell hMetric.1.1 hZone
  have hEdist : ∀ e ∈ H.E \ (clearedSubdrawing H Λ).E, d z e ≤ lam := by
    rintro e ⟨heH, henot⟩
    rcases edge_subset_or_subset_compl_of_zone hZone heH with heΛ | hec
    · exact hZone.dist_le e (Or.inl (Or.inr heH)) (heΛ.trans subset_closure)
    · exfalso
      apply henot
      change e ∈ (H.span _ _).E
      rw [H.span_E]
      exact ⟨⟨heH, hec⟩, heH⟩
  have hEdge2 : z ∈ H.E \ (clearedSubdrawing H Λ).E → 2 ≤ lam :=
    fun hz => hZone.two_le_of_edge hz.1
  obtain ⟨T', d', ⟨hM', hMem', hDist'⟩, hUniq⟩ :=
    PointInput.trim S hS hConn H (clearedSubdrawing H Λ) θ lam T d z
      hθ hMetric hZone.z_mem hSub h2cell' hEdist hEdge2
  refine ⟨T', d', ⟨hM', hMem', hDist'⟩, fun T'' d'' hC'' => ?_⟩
  exact hUniq T'' d'' hC''.hasMetric fun a ha b hb a' ha' b' hb' haa' hbb' =>
    (hC''.dist_bounds a ha b hb a' ha' b' hb' haa' hbb').1
end GraphMinor.GM14
end
section
namespace GraphMinor.GM14
open Set Topology Graph GraphMinor.Surface GraphMinor.GM10 GraphMinor.GM11
open GraphMinor.Hypergraph hiding union_vertexSet union_edgeSet union_inc inter_vertexSet inter_edgeSet inter_inc inter_comm union_comm

variable {S : Type} [TopologicalSpace S] [T1Space S]
theorem theorem_3_2_proof
    (hS : IsClosedSurface S) (hConn : ConnectedSpace S)
    {H : Drawing S} {θ lam : ℕ}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ} {z Λ : Set S}
    (hθ : 4 * lam + 3 ≤ θ)
    (hMetric : HasTangleMetric H θ T d)
    (hZone : IsLambdaZoneAround H d lam z Λ) :
    ∃ (T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S))) (d' : Set S → Set S → ℕ),
      IsClearedTangle H T d θ lam Λ T' d' ∧
      ∀ (T'' : Set (Hypergraph S (Set S) × Hypergraph S (Set S))) (d'' : Set S → Set S → ℕ),
        IsClearedTangle H T d θ lam Λ T'' d'' → T'' = T' :=
  theorem_3_2_of_710 hS hConn hθ hMetric hZone
end GraphMinor.GM14
end
section
namespace GraphMinor.GM16
open Set Function Topology
open Graph SimpleGraph GraphMinor.Hypergraph
open GraphMinor.Surface GraphMinor.GM06 GraphMinor.GM09 GraphMinor.GM10 GraphMinor.GM11
  GraphMinor.GM14 GraphMinor.GM15

variable {S : Type} [TopologicalSpace S] [T2Space S] {α : Type} {β : Type}
omit [T2Space S] in
theorem IsRespectfulDrawingTangle.truncation {H : Drawing S} {θ θ' : ℕ}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    (hResp : IsRespectfulDrawingTangle H θ T) (h1 : 1 ≤ θ') (hle : θ' ≤ θ) :
    IsRespectfulDrawingTangle H θ' (GM10.truncation T θ') := by
  rcases hResp with ⟨hTwoCell, hTangle, hConn, hOArc⟩
  refine ⟨hTwoCell, hTangle.truncation h1 hle, hConn, fun F hF_oarc hF_norm hF_card => ?_⟩
  obtain ⟨Δ, hΔ_disc, hΔ_bd, hΔ_mem⟩ :=
    hOArc F hF_oarc hF_norm (lt_of_lt_of_le hF_card hle)
  refine ⟨Δ, hΔ_disc, hΔ_bd, hΔ_mem, ?_⟩
  let Γ := PaintingOrDrawing.drawing H
  have hsub : ((Γ.inter Δ) ∩ (Γ.interOutside Δ)).vertexSet ⊆ F ∩ H.V := by
    rintro v ⟨⟨hvV, hvΔ⟩, ⟨_, hvOut⟩⟩
    have hv_bd : v ∈ subBd Δ := ⟨subset_closure hvΔ, hvOut⟩
    rw [hΔ_bd] at hv_bd
    exact ⟨hv_bd, hvV⟩
  have hfin : (F ∩ H.V).Finite := H.toHypergraph.vertexSet_finite.subset inter_subset_right
  exact (ncard_le_ncard hsub hfin).trans_lt hF_card
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set GraphMinor.Surface GraphMinor.GM11 GraphMinor.GM14

variable {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
theorem zone_atom_subset_closure {H : Drawing S} {d : Set S → Set S → ℕ}
    {lam : ℕ} {z Λ a : Set S} (h : IsLambdaZoneAround H d lam z Λ)
    (ha : a ∈ H.A) (hmeet : (a ∩ closure Λ).Nonempty) : a ⊆ closure Λ := by
  have hfront : frontier (closure Λ) ⊆ subBd Λ := by
    rw [subBd_eq_frontier]
    exact frontier_closure_subset
  have hpre : ∀ {A : Set S}, IsPreconnected A → Disjoint A (frontier (closure Λ)) →
      (A ∩ closure Λ).Nonempty → A ⊆ closure Λ := by
    intro A hA hdis ⟨x, hxA, hxΛ⟩
    exact (GraphMinor.GM11.subset_or_disjoint_of_frontier isClosed_closure hA hdis).resolve_right
      (fun hd => hd.notMem_of_mem_left hxA hxΛ)
  rcases ha with (⟨x, hx, rfl⟩ | he) | hr
  · obtain ⟨y, hy, hyΛ⟩ := hmeet
    rw [mem_singleton_iff] at hy
    exact singleton_subset_iff.mpr (hy ▸ hyΛ)
  · by_cases hbd : (a ∩ subBd Λ).Nonempty
    · exact (edge_subset_of_oArc h.isOArc_bd h.bd_subset_U he hbd).trans
        (fun _ hx => hx.1)
    · apply hpre he.2.2.1.isConnected.isPreconnected _ hmeet
      exact disjoint_left.mpr fun x hxa hxfr => hbd ⟨x, hxa, hfront hxfr⟩
  · apply hpre (region_isPreconnected hr) _ hmeet
    exact disjoint_left.mpr fun x hxr hxfr =>
      region_subset hr hxr (h.bd_subset_U (hfront hxfr))
theorem subdrawing_interSet_of_U_subset {H K : Drawing S} {T : Set S}
    (hKH : K.IsSubdrawing H) (hKT : K.U ⊆ T) : K.IsSubdrawing (H.interSet T) := by
  constructor
  · intro x hx
    exact Or.inl ⟨⟨hKH.1 hx, hKT (K.V_subset_U hx)⟩, hKH.1 hx⟩
  · intro e he
    change e ∈ (H.span _ _).E
    rw [H.span_E]
    exact ⟨⟨hKH.2 he, (fun x hx => hKT (K.closure_subset_U he (subset_closure hx)))⟩, hKH.2 he⟩
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set GraphMinor.Surface GraphMinor.GM11 GraphMinor.GM14

variable {S : Type} [TopologicalSpace S] [T2Space S]
private theorem metric_walk_of_lt {H K : Drawing S}
    (hK : (PaintingOrDrawing.drawing H).IsRadialDrawing K)
    (ins : Drawing S → Set S) {θ : ℕ} {x y : Set S} (hne : x ≠ y)
    (hlt : tangleMetric H K ins θ x y < θ) :
    ∃ (u : S) (W : GraphWalk K.toGraph u u) (x' y' : Set S),
      IsCorrespondingAtom H K x x' ∧ IsCorrespondingAtom H K y y' ∧
      W.length < 2 * θ ∧ W.length = 2 * tangleMetric H K ins θ x y ∧
      x' ⊆ insWalk ins K W ∧ y' ⊆ insWalk ins K W := by
  classical
  unfold tangleMetric at hlt ⊢
  simp only [hne, ↓reduceIte] at hlt ⊢
  split_ifs at hlt ⊢ with hex
  · have hnonempty : {k : ℕ | ∃ (u : S) (W : GraphWalk K.toGraph u u) (x' y' : Set S),
        IsCorrespondingAtom H K x x' ∧ IsCorrespondingAtom H K y y' ∧
        W.length < 2 * θ ∧ W.length = 2 * k ∧
        x' ⊆ insWalk ins K W ∧ y' ⊆ insWalk ins K W}.Nonempty := by
      obtain ⟨u, W, x', y', hx, hy, hlen, hxW, hyW⟩ := hex
      refine ⟨W.support.tail.countP (· ∈ H.V), u, W, x', y', hx, hy, hlen, ?_, hxW, hyW⟩
      exact GM12.closed_walk_length_eq_two_mul hK.2.1 W
    exact Nat.sInf_mem hnonempty
  · exact (Nat.lt_irrefl _ hlt).elim
theorem tangleMetric_truncation {H K : Drawing S}
    (hK : (PaintingOrDrawing.drawing H).IsRadialDrawing K)
    (ins : Drawing S → Set S) {θ θ' : ℕ} (hle : θ' ≤ θ) (x y : Set S) :
    tangleMetric H K ins θ' x y = min (tangleMetric H K ins θ x y) θ' := by
  classical
  by_cases heq : x = y
  · subst y
    simp only [tangleMetric, ↓reduceIte, Nat.zero_min]
  have hsmall := GM12.tangleMetric_le_order hK ins θ' x y
  have hlarge := GM12.tangleMetric_le_order hK ins θ x y
  apply le_antisymm
  · apply le_min _ hsmall
    by_cases hlt : tangleMetric H K ins θ x y < θ'
    · obtain ⟨u, W, x', y', hx, hy, _, hlen, hxW, hyW⟩ :=
        metric_walk_of_lt hK ins heq (hlt.trans_le hle)
      exact GM12.tangleMetric_le_of_walk hx hy W (by omega) hlen hxW hyW
    · exact hsmall.trans (Nat.le_of_not_gt hlt)
  · by_cases hlt : tangleMetric H K ins θ' x y < θ'
    · obtain ⟨u, W, x', y', hx, hy, hshort, hlen, hxW, hyW⟩ :=
        metric_walk_of_lt hK ins heq hlt
      have hw : W.length < 2 * θ := lt_of_lt_of_le hshort (Nat.mul_le_mul_left 2 hle)
      exact (min_le_left _ _).trans (GM12.tangleMetric_le_of_walk hx hy W hw hlen hxW hyW)
    · exact (min_le_right _ _).trans (Nat.le_of_not_gt hlt)
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set GraphMinor.Surface GraphMinor.GM11 GraphMinor.GM14 GraphMinor.GM15
open GraphMinor.Hypergraph

variable {S : Type} [TopologicalSpace S] [T2Space S]
theorem HasTangleMetric.truncation {H : Drawing S} {θ θ' : ℕ}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ} (h : HasTangleMetric H θ T d)
    (hpos : 1 ≤ θ') (hle : θ' ≤ θ) :
    HasTangleMetric H θ' (GM10.truncation T θ') (fun a b => min (d a b) θ') := by
  classical
  obtain ⟨hresp, K, ins, hK, hins, hd⟩ := h
  refine ⟨IsRespectfulDrawingTangle.truncation hresp hpos hle, K, ins, hK, ?_, ?_⟩
  · intro C hC hCK hlen
    obtain ⟨hD, hbd, hmem⟩ := hins C hC hCK (lt_of_lt_of_le hlen (Nat.mul_le_mul_left 2 hle))
    refine ⟨hD, hbd, hmem, ?_⟩
    have hsub : (((PaintingOrDrawing.drawing H).inter (ins C)) ∩
        ((PaintingOrDrawing.drawing H).interOutside (ins C))).vertexSet ⊆ C.V ∩ H.V := by
      rintro x ⟨⟨hxH, hxD⟩, ⟨_, hxout⟩⟩
      have hxC : x ∈ C.U := hbd ▸ (show x ∈ subBd (ins C) from ⟨subset_closure hxD, hxout⟩)
      rw [C.U_eq] at hxC
      rcases hxC with hxCV | hxE
      · exact ⟨hxCV, hxH⟩
      · obtain ⟨e, heC, hxe⟩ := mem_iUnion₂.mp hxE
        have hxK := hK.2.1.2.1 hxH
        have hxCV : x ∈ closure e ∩ C.V := by
          rw [hCK.closure_inter_V heC]
          exact ⟨hxe, hxK⟩
        exact ⟨hxCV.2, hxH⟩
    have hc := (GM12.circuit_length_eq_two_mul_ncard hK.2.1 hC hCK).1
    have hcount := ncard_le_ncard hsub (C.finite_V.subset inter_subset_left)
    change (((PaintingOrDrawing.drawing H).inter (ins C)) ∩
        ((PaintingOrDrawing.drawing H).interOutside (ins C))).vertexSet.ncard < θ'
    omega
  · intro a ha b hb
    change min (d a b) θ' = _
    rw [hd a ha b hb, tangleMetric_truncation hK ins hle]
omit [T2Space S] in
theorem restrictedSeparation_order_le {α : Type} {β : Type}
    {G : Graph α β} {H : Drawing S} {η : SpanEmbedding H G}
    {A B : Hypergraph α β} {A_H B_H : Hypergraph S (Set S)}
    (h : IsRestrictedSeparation H G η A B A_H B_H) :
    separationOrder A_H B_H ≤ separationOrder A B := by
  have hinj : Set.InjOn η.vMap (A_H ∩ B_H).vertexSet :=
    η.bijOn_v.injOn.mono (inter_subset_left.trans h.1.left_le.vertexSet_subset)
  have hsub : η.vMap '' (A_H ∩ B_H).vertexSet ⊆ (A ∩ B).vertexSet := by
    rintro x ⟨y, ⟨hyA, hyB⟩, rfl⟩
    have ha : η.vMap y ∈ η.vMap '' A_H.vertexSet := ⟨y, hyA, rfl⟩
    have hb : η.vMap y ∈ η.vMap '' B_H.vertexSet := ⟨y, hyB, rfl⟩
    rw [h.2.1] at ha
    rw [h.2.2.2.1] at hb
    exact ⟨ha.1, hb.1⟩
  have heq : (η.vMap '' (A_H ∩ B_H).vertexSet).ncard = separationOrder A_H B_H :=
    hinj.ncard_image
  rw [← heq]
  exact ncard_le_ncard hsub (A ∩ B).vertexSet_finite
theorem IsSigmaSpan.truncation {α : Type} {β : Type}
    {G : Graph α β} {H : Drawing S} {η : SpanEmbedding H G}
    {θ_star θ θ' : ℕ}
    {T_star : Set (Hypergraph α β × Hypergraph α β)}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    (h : IsSigmaSpan G H η θ_star θ T_star T) (hpos : 1 ≤ θ') (hle : θ' ≤ θ) :
    IsSigmaSpan G H η θ_star θ' T_star (GM10.truncation T θ') := by
  have hresp := IsRespectfulDrawingTangle.truncation h.isRespectful hpos hle
  refine ⟨h.isSurface, h.isConnected, h.bd_empty, h.isRigid, hresp,
    ⟨hle.trans h.isControlling.theta_le, h.isControlling.isTangle_star, hresp.2.1, ?_⟩⟩
  intro A B hsep hord A_H B_H hrestr
  have hc := h.isControlling.controls hsep (hord.trans_le hle) hrestr
  have hsmall := (restrictedSeparation_order_le hrestr).trans_lt hord
  exact ⟨fun hm => ⟨hc.mp hm, hsmall⟩, fun hm => hc.mpr hm.1⟩
theorem theorem_8_3_claim_1 {α : Type} {β : Type}
    {G : Graph α β} {H : Drawing S} {η : SpanEmbedding H G}
    {θ_star θ_span χ δ θ σ : ℕ}
    {T_star : Set (Hypergraph α β × Hypergraph α β)}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ} {X : Set α} {Y : Set S}
    (h : IsAnimal G T_star θ_star H η θ_span T d X Y χ δ θ σ) :
    IsAnimal G T_star θ_star H η θ (GM10.truncation T θ)
      (fun a b => min (d a b) θ) X Y χ δ θ σ := by
  rcases h with ⟨hpos, hle, hspan, hmet, hX, hXcard, hY, hYcard, hhorn, hhair, hsep⟩
  refine ⟨hpos, le_rfl, IsSigmaSpan.truncation hspan hpos hle,
    HasTangleMetric.truncation hmet hpos hle, hX, hXcard, hY, hYcard, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨P, u, hvG, hu, hpath, hinter, hpair, hdist⟩ := hhorn v hv
    refine ⟨P, u, hvG, hu, hpath, hinter, hpair, ?_⟩
    intro i j hij
    exact le_min (hdist i j hij) le_rfl
  · intro y hy
    obtain ⟨v, P, hv, hne, hp, hd, hdist⟩ := hhair y hy
    exact ⟨v, P, hv, hne, hp, hd, le_min hdist le_rfl⟩
  · intro y₁ hy₁ y₂ hy₂ hne
    exact le_min (hsep y₁ hy₁ y₂ hy₂ hne) le_rfl
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set Graph GraphMinor.Hypergraph GraphMinor.Surface GraphMinor.GM10 GraphMinor.GM11 GraphMinor.GM14 GraphMinor.GM15

private def spanPullback {S : Type} [TopologicalSpace S] {α : Type} {β : Type}
    {G : Graph α β} (hV : V(G).Finite) (hE : E(G).Finite)
    (H : Drawing S) (η : SpanEmbedding H G) (A : Hypergraph α β)
    (hA : A ≤ Hypergraph.ofGraph G hV hE) : Hypergraph S (Set S) where
  vertexSet := {v ∈ H.V | η.vMap v ∈ A.vertexSet}
  edgeSet := {e ∈ H.E | η.eMap e ∈ A.edgeSet}
  Inc e v := H.toHypergraph.Inc e v ∧ e ∈ H.E ∧ η.eMap e ∈ A.edgeSet
  vertex_mem_of_inc e v h := by
    refine ⟨h.1.2.1, ?_⟩
    have hinc_im : η.imageGraph.Inc (η.eMap e) (η.vMap v) :=
      (η.inc_iff e h.2.1 v h.1.2.1).mpr h.1.2.2
    obtain ⟨w, hlink_im⟩ := hinc_im
    have hlink_G : G.IsLink (η.eMap e) (η.vMap v) w :=
      (η.imageGraph_le.isLink_iff (η.bijOn_e.mapsTo h.2.1)).mp hlink_im
    have hinc_G : (Hypergraph.ofGraph G hV hE).Inc (η.eMap e) (η.vMap v) := ⟨w, hlink_G⟩
    have hv_ends : η.vMap v ∈ A.ends (η.eMap e) := by
      rw [← hA.ends_eq (η.eMap e) h.2.2]
      exact hinc_G
    exact A.vertex_mem_of_inc hv_ends
  edge_mem_of_inc _ _ h := h.2
  vertexSet_finite := H.finite_V.subset fun _ h => h.1
  edgeSet_finite := H.finite_edges.subset fun _ h => h.1
private theorem spanPullback_le {S : Type} [TopologicalSpace S] {α : Type} {β : Type}
    {G : Graph α β} (hV : V(G).Finite) (hE : E(G).Finite)
    (H : Drawing S) (η : SpanEmbedding H G) (A : Hypergraph α β)
    (hA : A ≤ Hypergraph.ofGraph G hV hE) :
    spanPullback hV hE H η A hA ≤ H.toHypergraph := by
  refine ⟨fun _ h => h.1, fun _ h => h.1, fun e he => ?_⟩
  ext v
  change H.toHypergraph.Inc e v ↔ H.toHypergraph.Inc e v ∧ e ∈ H.E ∧ η.eMap e ∈ A.edgeSet
  exact ⟨fun h => ⟨h, he.1, he.2⟩, fun h => h.1⟩
private theorem isRestrictedSeparation_spanPullback
    {S : Type} [TopologicalSpace S] {α : Type} {β : Type}
    {G : Graph α β} (hV : V(G).Finite) (hE : E(G).Finite)
    (H : Drawing S) (η : SpanEmbedding H G) {A B : Hypergraph α β}
    (hsep : (Hypergraph.ofGraph G hV hE).IsSeparation A B) :
    IsRestrictedSeparation H G η A B
      (spanPullback hV hE H η A hsep.left_le)
      (spanPullback hV hE H η B hsep.right_le) := by
  have hAl := spanPullback_le hV hE H η A hsep.left_le
  have hBl := spanPullback_le hV hE H η B hsep.right_le
  refine ⟨(isSeparation_iff_of_le hAl hBl).mpr ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · ext v
    change (v ∈ H.V ∧ η.vMap v ∈ A.vertexSet ∨ v ∈ H.V ∧ η.vMap v ∈ B.vertexSet) ↔ v ∈ H.V
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      have hvG : η.vMap v ∈ A.vertexSet ∪ B.vertexSet := by
        rw [hsep.vertexSet_union]
        exact η.imageGraph_le.vertexSet_mono (η.bijOn_v.mapsTo hv)
      rcases hvG with hvA | hvB
      · exact Or.inl ⟨hv, hvA⟩
      · exact Or.inr ⟨hv, hvB⟩
  · ext e
    change (e ∈ H.E ∧ η.eMap e ∈ A.edgeSet ∨ e ∈ H.E ∧ η.eMap e ∈ B.edgeSet) ↔ e ∈ H.E
    constructor
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    · intro he
      have heG : η.eMap e ∈ A.edgeSet ∪ B.edgeSet := by
        rw [hsep.edgeSet_union]
        exact η.imageGraph_le.edgeSet_mono (η.bijOn_e.mapsTo he)
      rcases heG with heA | heB
      · exact Or.inl ⟨he, heA⟩
      · exact Or.inr ⟨he, heB⟩
  · ext e
    change ((e ∈ H.E ∧ η.eMap e ∈ A.edgeSet) ∧ (e ∈ H.E ∧ η.eMap e ∈ B.edgeSet)) ↔
      e ∈ (∅ : Set (Set S))
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, heA⟩, ⟨_, heB⟩⟩
    exact hsep.notMem_edgeSet_right heA heB
  · ext x
    constructor
    · rintro ⟨v, ⟨hvH, hvA⟩, rfl⟩
      exact ⟨hvA, η.bijOn_v.mapsTo hvH⟩
    · rintro ⟨hxA, hxIm⟩
      obtain ⟨v, hvH, rfl⟩ := η.bijOn_v.surjOn hxIm
      exact ⟨v, ⟨hvH, hxA⟩, rfl⟩
  · ext f
    constructor
    · rintro ⟨e, ⟨heH, heA⟩, rfl⟩
      exact ⟨heA, η.bijOn_e.mapsTo heH⟩
    · rintro ⟨hfA, hfIm⟩
      obtain ⟨e, heH, rfl⟩ := η.bijOn_e.surjOn hfIm
      exact ⟨e, ⟨heH, hfA⟩, rfl⟩
  · ext x
    constructor
    · rintro ⟨v, ⟨hvH, hvB⟩, rfl⟩
      exact ⟨hvB, η.bijOn_v.mapsTo hvH⟩
    · rintro ⟨hxB, hxIm⟩
      obtain ⟨v, hvH, rfl⟩ := η.bijOn_v.surjOn hxIm
      exact ⟨v, ⟨hvH, hxB⟩, rfl⟩
  · ext f
    constructor
    · rintro ⟨e, ⟨heH, heB⟩, rfl⟩
      exact ⟨heB, η.bijOn_e.mapsTo heH⟩
    · rintro ⟨hfB, hfIm⟩
      obtain ⟨e, heH, rfl⟩ := η.bijOn_e.surjOn hfIm
      exact ⟨e, ⟨heH, hfB⟩, rfl⟩
theorem restrictedSeparation_unique
    {S : Type} [TopologicalSpace S] {α : Type} {β : Type}
    {G : Graph α β} {H : Drawing S} {η : SpanEmbedding H G}
    {A B : Hypergraph α β} {A₁ B₁ A₂ B₂ : Hypergraph S (Set S)}
    (h₁ : IsRestrictedSeparation H G η A B A₁ B₁)
    (h₂ : IsRestrictedSeparation H G η A B A₂ B₂) : A₁ = A₂ ∧ B₁ = B₂ := by
  constructor
  · apply eq_of_le_of_vertexSet_eq_of_edgeSet_eq h₁.1.left_le h₂.1.left_le
    · apply (η.bijOn_v.injOn.image_eq_image_iff h₁.1.left_le.vertexSet_subset
        h₂.1.left_le.vertexSet_subset).mp
      rw [h₁.2.1, h₂.2.1]
    · apply (η.bijOn_e.injOn.image_eq_image_iff h₁.1.left_le.edgeSet_subset
        h₂.1.left_le.edgeSet_subset).mp
      rw [h₁.2.2.1, h₂.2.2.1]
  · apply eq_of_le_of_vertexSet_eq_of_edgeSet_eq h₁.1.right_le h₂.1.right_le
    · apply (η.bijOn_v.injOn.image_eq_image_iff h₁.1.right_le.vertexSet_subset
        h₂.1.right_le.vertexSet_subset).mp
      rw [h₁.2.2.2.1, h₂.2.2.2.1]
    · apply (η.bijOn_e.injOn.image_eq_image_iff h₁.1.right_le.edgeSet_subset
        h₂.1.right_le.edgeSet_subset).mp
      rw [h₁.2.2.2.2, h₂.2.2.2.2]
theorem restrictedSeparation_clear
    {S : Type} [TopologicalSpace S] [T2Space S] {α : Type} {β : Type}
    {G : Graph α β} {H : Drawing S} {η : SpanEmbedding H G}
    {A B : Hypergraph α β} {A_H B_H : Hypergraph S (Set S)} (Λ : Set S)
    (h : IsRestrictedSeparation H G η A B A_H B_H) :
    IsRestrictedSeparation (clearedSubdrawing H Λ) G (restrictCleared η Λ) A B
      (A_H ∩ (clearedSubdrawing H Λ).toHypergraph)
      (B_H ∩ (clearedSubdrawing H Λ).toHypergraph) := by
  let H' := clearedSubdrawing H Λ
  let η' := restrictCleared η Λ
  have hsub := clearedSubdrawing_isSubdrawing H Λ
  have hHyp : H'.toHypergraph ≤ H.toHypergraph := by
    refine ⟨hsub.1, hsub.2, fun e he => ?_⟩
    ext z
    change (e ∈ H.E ∧ z ∈ H.V ∧ z ∈ closure e) ↔
      (e ∈ H'.E ∧ z ∈ H'.V ∧ z ∈ closure e)
    constructor
    · rintro ⟨_, hz, hze⟩
      have hz' : z ∈ closure e ∩ H'.V := by
        rw [hsub.closure_inter_V he]
        exact ⟨hze, hz⟩
      exact ⟨he, hz'.2, hze⟩
    · rintro ⟨_, hz, hze⟩
      exact ⟨hsub.2 he, hsub.1 hz, hze⟩
  have hηsub := restrictCleared_imageGraph_le η Λ
  refine ⟨GM12.separation_inter_subgraph h.1 hHyp, ?_, ?_, ?_, ?_⟩
  · change η.vMap '' (A_H.vertexSet ∩ H'.V) = A.vertexSet ∩ V(η'.imageGraph)
    rw [η.bijOn_v.injOn.image_inter h.1.left_le.vertexSet_subset hsub.1, h.2.1]
    change (A.vertexSet ∩ V(η.imageGraph)) ∩ (η'.vMap '' H'.V) = _
    rw [η'.bijOn_v.image_eq, Set.inter_assoc, Set.inter_eq_right.mpr hηsub.vertexSet_mono]
  · change η.eMap '' (A_H.edgeSet ∩ H'.E) = A.edgeSet ∩ E(η'.imageGraph)
    rw [η.bijOn_e.injOn.image_inter h.1.left_le.edgeSet_subset hsub.2, h.2.2.1]
    change (A.edgeSet ∩ E(η.imageGraph)) ∩ (η'.eMap '' H'.E) = _
    rw [η'.bijOn_e.image_eq, Set.inter_assoc, Set.inter_eq_right.mpr hηsub.edgeSet_mono]
  · change η.vMap '' (B_H.vertexSet ∩ H'.V) = B.vertexSet ∩ V(η'.imageGraph)
    rw [η.bijOn_v.injOn.image_inter h.1.right_le.vertexSet_subset hsub.1, h.2.2.2.1]
    change (B.vertexSet ∩ V(η.imageGraph)) ∩ (η'.vMap '' H'.V) = _
    rw [η'.bijOn_v.image_eq, Set.inter_assoc, Set.inter_eq_right.mpr hηsub.vertexSet_mono]
  · change η.eMap '' (B_H.edgeSet ∩ H'.E) = B.edgeSet ∩ E(η'.imageGraph)
    rw [η.bijOn_e.injOn.image_inter h.1.right_le.edgeSet_subset hsub.2, h.2.2.2.2]
    change (B.edgeSet ∩ E(η.imageGraph)) ∩ (η'.eMap '' H'.E) = _
    rw [η'.bijOn_e.image_eq, Set.inter_assoc, Set.inter_eq_right.mpr hηsub.edgeSet_mono]
theorem IsSigmaSpan.clear
    {S : Type} [TopologicalSpace S] [T2Space S] {α : Type} {β : Type}
    {G : Graph α β} {H : Drawing S} {η : SpanEmbedding H G}
    {θ_star θ lam : ℕ} {Λ : Set S}
    {T_star : Set (Hypergraph α β × Hypergraph α β)}
    {T T' : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d d' : Set S → Set S → ℕ}
    (hSpan : IsSigmaSpan G H η θ_star θ T_star T)
    (hclear : IsClearedTangle H T d θ lam Λ T' d')
    (hrigid : IsRigid (clearedSubdrawing H Λ)) :
    IsSigmaSpan G (clearedSubdrawing H Λ) (restrictCleared η Λ)
      θ_star (θ - 4 * lam - 2) T_star T' := by
  have hT := hSpan.isControlling.isTangle_star
  have hforward : ∀ {A B : Hypergraph α β},
      (Hypergraph.ofGraph G hT.finite_V hT.finite_E).IsSeparation A B →
      separationOrder A B < θ - 4 * lam - 2 →
      ∀ {A' B'}, IsRestrictedSeparation (clearedSubdrawing H Λ) G
        (restrictCleared η Λ) A B A' B' →
      (A, B) ∈ T_star → (A', B') ∈ T' := by
    intro A B hsep hord A' B' hrestr hm
    have hrest := isRestrictedSeparation_spanPullback hT.finite_V hT.finite_E H η hsep
    have horder := restrictedSeparation_order_le hrest
    have hmem := (hSpan.isControlling.controls hsep (by omega) hrest).mp hm
    have hmem' := hclear.mem_of_order_lt _ _ hmem (horder.trans_lt hord)
    obtain ⟨ha, hb⟩ := restrictedSeparation_unique (restrictedSeparation_clear Λ hrest) hrestr
    rwa [ha, hb] at hmem'
  refine ⟨hSpan.isSurface, hSpan.isConnected, hSpan.bd_empty, hrigid,
    hclear.hasMetric.1, ⟨?_, hT, hclear.hasMetric.1.2.1, ?_⟩⟩
  · exact (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans hSpan.isControlling.theta_le)
  · intro A B hsep hord A' B' hrestr
    refine ⟨hforward hsep hord hrestr, ?_⟩
    intro hm
    by_contra hnot
    have hordstar : separationOrder A B < θ_star :=
      hord.trans_le ((Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans hSpan.isControlling.theta_le))
    have hswap := (hT.isTangle.axiom1 hsep hordstar).resolve_left hnot
    have hrestrswap : IsRestrictedSeparation (clearedSubdrawing H Λ) G
        (restrictCleared η Λ) B A B' A' :=
      ⟨hrestr.1.symm, hrestr.2.2.2.1, hrestr.2.2.2.2, hrestr.2.1, hrestr.2.2.1⟩
    have hm' := hforward hsep.symm (by rwa [GraphMinor.GM10.separationOrder_comm]) hrestrswap hswap
    exact GM10.theorem_2_1_proof hclear.hasMetric.1.2.1 hm hm'
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set GraphMinor.Surface GraphMinor.GM11

variable {S : Type} [TopologicalSpace S] [T2Space S]
theorem drawing_walk_of_twoCell (hS : IsClosedSurface S) {D : Drawing S}
    (hD : (PaintingOrDrawing.drawing D).IsTwoCell)
    {a b : S} (ha : a ∈ D.V) (hb : b ∈ D.V) : Nonempty (GraphWalk D.toGraph a b) := by
  classical
  let : ConnectedSpace S := hD.1
  apply drawing_walk_of_isPreconnected_U (a := a) (b := b) ?_ ha hb
  apply isPreconnected_closed_iff.mpr
  intro C₁ C₂ hc₁ hc₂ hcover hne₁ hne₂
  by_contra hn
  have hdis : Disjoint (D.U ∩ C₁) (D.U ∩ C₂) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact hn ⟨x, hx.1, hx.2, hy.2⟩
  have heq : (D.U ∩ C₁) ∪ (D.U ∩ C₂) = D.U := by
    apply subset_antisymm (union_subset inter_subset_left inter_subset_left)
    intro x hx
    exact (hcover hx).elim (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)
  have hempty := eq_empty_of_split hS hD.2 (D.isClosed_U.inter hc₁)
    (D.isClosed_U.inter hc₂) hdis heq hne₁
  exact hne₂.ne_empty hempty
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set GraphMinor.Surface GraphMinor.GM11 GraphMinor.GM14

variable {S : Type} [TopologicalSpace S] [T2Space S]
theorem zone_closure_subset_of_atom_neighborhood [ConnectedSpace S]
    {H : Drawing S} {d : Set S → Set S → ℕ} {z Λ₁ Λ : Set S} {lam : ℕ}
    (h₁ : IsLambdaZoneAround H d lam z Λ₁)
    (hΛ : ∀ a ∈ H.A, d z a < lam + 1 → a ⊆ Λ) : closure Λ₁ ⊆ Λ := by
  intro x hx
  obtain ⟨a, ha, hxa⟩ := exists_atom H x
  have hd := h₁.dist_le a ha (zone_atom_subset_closure h₁ ha ⟨x, hxa, hx⟩)
  exact hΛ a ha (by omega) hxa
theorem walk_to_zone_boundary
    {H : Drawing S} {d : Set S → Set S → ℕ} {z Λ : Set S} {lam : ℕ}
    (hZone : IsLambdaZoneAround H d lam z Λ) {a b : S} (W : GraphWalk H.toGraph a b) :
    a ∈ closure Λ → b ∈ subBd Λ →
    ∃ c ∈ subBd Λ, Nonempty (GraphWalk (H.interSet (closure Λ)).toGraph a c) := by
  have hSub : (H.interSet (closure Λ)).IsSubdrawing H := H.span_isSubdrawing _ _
  have hmem : ∀ a ∈ H.V, a ∈ closure Λ → a ∈ (H.interSet (closure Λ)).V := by
    intro a ha hcl
    exact Or.inl ⟨⟨ha, hcl⟩, ha⟩
  induction W with
  | @nil a ha =>
    intro hcl hb
    exact ⟨a, hb, ⟨.nil (hmem a ha hcl)⟩⟩
  | @cons a c b e he W ih =>
    intro ha hb
    by_cases habd : a ∈ subBd Λ
    · exact ⟨a, habd, ⟨.nil (hmem a he.2.1 ha)⟩⟩
    have haΛ : a ∈ Λ := by
      rw [(isOpen_disjoint_subBd_and_closure_eq hZone.isOpenDisc.1).2] at ha
      exact ha.resolve_right habd
    have hacl : a ∈ closure e := (he.2.2.2 ▸ mem_insert a {c}).1
    have hccl : c ∈ closure e := (he.2.2.2 ▸ mem_insert_of_mem a (mem_singleton c)).1
    have heΛ : e ⊆ Λ := by
      rcases edge_subset_or_subset_compl_of_zone hZone he.1 with heΛ | heout
      · exact heΛ
      · have hout : closure e ⊆ univ \ Λ := closure_minimal heout
          (by simpa only [← compl_eq_univ_sdiff] using hZone.isOpenDisc.1.isClosed_compl)
        exact False.elim ((hout hacl).2 haΛ)
    have hecl : closure e ⊆ closure Λ := closure_mono heΛ
    obtain ⟨w, hwbd, ⟨W'⟩⟩ := ih (hecl hccl) hb
    have heH' : e ∈ (H.interSet (closure Λ)).E := by
      change e ∈ (H.span _ _).E
      rw [H.span_E]
      exact ⟨⟨he.1, heΛ.trans subset_closure⟩, he.1⟩
    exact ⟨w, hwbd, ⟨.cons ((hSub.isLink_iff heH').mpr he) W'⟩⟩
omit [T2Space S] in
private theorem subdrawing_mem_V_of_mem_U
    {C H : Drawing S} (hCH : C.IsSubdrawing H) {x : S} (hxU : x ∈ C.U) (hxH : x ∈ H.V) :
    x ∈ C.V := by
  rw [C.U_eq] at hxU
  rcases hxU with hx | hx
  · exact hx
  · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hx
    have hx : x ∈ closure e ∩ C.V := by
      rw [hCH.closure_inter_V he]
      exact ⟨hxe, hxH⟩
    exact hx.2
omit [T2Space S] in
private theorem circuit_walk_between
    {C : Drawing S} (hC : C.IsCircuit) {a b : S} (ha : a ∈ C.V) (hb : b ∈ C.V) :
    Nonempty (GraphWalk C.toGraph a b) := by
  obtain ⟨u, W, _, _, hV, _⟩ := hC
  rw [hV] at ha hb
  obtain ⟨W₁, _, _⟩ := W.exists_append_of_mem ha
  obtain ⟨W₂, _, _⟩ := W.exists_append_of_mem hb
  exact ⟨W₁.reverse.append W₂⟩
theorem zone_interSet_connected (hS : IsClosedSurface S) [ConnectedSpace S]
    {H : Drawing S} {d : Set S → Set S → ℕ} {z Λ : Set S} {lam : ℕ}
    (hH : (PaintingOrDrawing.drawing H).IsTwoCell)
    (hZone : IsLambdaZoneAround H d lam z Λ) :
    (H.interSet (closure Λ)).IsConnected := by
  obtain ⟨C, hC, hCH, hCU⟩ := exists_circuit_of_oArc hZone.isOArc_bd hZone.bd_subset_U
  obtain ⟨b, W₀, hclosed, hpos, hCV, hCE⟩ := hC
  have hC' : C.IsCircuit := ⟨b, W₀, hclosed, hpos, hCV, hCE⟩
  have hbC : b ∈ C.V := hCV.symm ▸ W₀.start_mem_support
  have hbH : b ∈ H.V := hCH.1 hbC
  have hbbd : b ∈ subBd Λ := hCU ▸ C.V_subset_U hbC
  have hCJ : C.IsSubdrawing (H.interSet (closure Λ)) :=
    subdrawing_interSet_of_U_subset hCH (by rw [hCU]; exact fun _ h => h.1)
  have htoB : ∀ a ∈ (H.interSet (closure Λ)).V,
      Nonempty (GraphWalk (H.interSet (closure Λ)).toGraph a b) := by
    intro a ha
    have haH : a ∈ H.V := (Drawing.span_isSubdrawing H _ _).1 ha
    have hacl : a ∈ closure Λ :=
      interSet_U_subset isClosed_closure ((H.interSet (closure Λ)).V_subset_U ha)
    obtain ⟨W⟩ := drawing_walk_of_twoCell hS hH haH hbH
    obtain ⟨c, hcbd, ⟨W₁⟩⟩ := walk_to_zone_boundary hZone W hacl hbbd
    have hcH : c ∈ H.V := (Drawing.span_isSubdrawing H _ _).1
      (W₁.mem_vertexSet_of_mem_support W₁.end_mem_support)
    have hcC : c ∈ C.V := subdrawing_mem_V_of_mem_U hCH (hCU.symm ▸ hcbd) hcH
    obtain ⟨W₂⟩ := circuit_walk_between hC' hcC hbC
    obtain ⟨W₂', _, _⟩ := hCJ.exists_walk_up W₂
    exact ⟨W₁.append W₂'⟩
  refine ⟨⟨b, hCJ.1 hbC⟩, ?_⟩
  intro a ha b' hb'
  obtain ⟨W₁⟩ := htoB a ha
  obtain ⟨W₂⟩ := htoB b' hb'
  exact ⟨W₁.append W₂.reverse⟩
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set Graph GraphMinor.Surface GraphMinor.GM11 GraphMinor.GM14 GraphMinor.GM15

variable {S : Type} [TopologicalSpace S] {α : Type} {β : Type}
theorem spanEmbedding_map_isLink {H : Drawing S} {G : Graph α β}
    (η : SpanEmbedding H G) {e : Set S} {x y : S} (he : H.toGraph.IsLink e x y) :
    η.imageGraph.IsLink (η.eMap e) (η.vMap x) (η.vMap y) := by
  have hx : x ∈ closure e := (he.2.2.2 ▸ mem_insert x {y}).1
  have hy : y ∈ closure e := (he.2.2.2 ▸ mem_insert_of_mem x (mem_singleton y)).1
  rw [Graph.isLink_iff_inc]
  refine ⟨(η.inc_iff e he.1 x he.2.1).mpr hx,
    (η.inc_iff e he.1 y he.2.2.1).mpr hy, ?_⟩
  intro z hz
  obtain ⟨a, ha, rfl⟩ := η.bijOn_v.surjOn (hz.vertex_mem)
  have haz := (η.inc_iff e he.1 a ha).mp hz
  have haa : a ∈ ({x, y} : Set S) := he.2.2.2 ▸ ⟨haz, ha⟩
  rcases haa with rfl | haa
  · exact Or.inl rfl
  · exact Or.inr (congrArg η.vMap (mem_singleton_iff.mp haa))
def mapSpanWalk {H : Drawing S} {G : Graph α β}
    (η : SpanEmbedding H G) {x y : S} (W : GraphWalk H.toGraph x y) :
    GraphWalk η.imageGraph (η.vMap x) (η.vMap y) :=
  match W with
  | .nil hx => .nil (η.bijOn_v.mapsTo hx)
  | .cons he W => .cons (spanEmbedding_map_isLink η he) (mapSpanWalk η W)
end GraphMinor.GM16
end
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
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set Graph GraphMinor.Surface GraphMinor.GM06 GraphMinor.GM09

theorem subgraphSUnion_adj_iff
    {α : Type} {β : Type} {G : Graph α β} {F : Set (Graph α β)}
    (hF : ∀ R ∈ F, R ≤ G) {x y : α} :
    (subgraphSUnion G F).Adj x y ↔ ∃ R ∈ F, R.Adj x y := by
  constructor
  · rintro ⟨e, he⟩
    have heE := he.edge_mem
    rw [edgeSet_subgraphSUnion hF] at heE
    obtain ⟨R, hR, heR⟩ := mem_iUnion₂.mp heE
    exact ⟨R, hR, e, ((hF R hR).isLink_iff heR).mpr (he.mono (subgraphSUnion_le hF))⟩
  · rintro ⟨R, hR, e, he⟩
    exact ⟨e, he.mono (le_subgraphSUnion hF hR)⟩
theorem hair_union_old_neighbors_subsingleton
    {α : Type} {β : Type} {ι : Type} {G H : Graph α β}
    {P Q : ι → Graph α β} {a b : ι → α}
    (hP : ∀ i, IsGraphPathWithEnds G (P i) (a i) (b i))
    (hQP : ∀ i, Q i ≤ P i) (hQH : ∀ i, V(Q i) ∩ V(H) = {a i})
    (ha : Function.Injective a) {x : α} (hx : x ∈ V(H)) :
    {z | (subgraphSUnion G (range Q)).Adj x z}.Subsingleton := by
  have hF : ∀ R ∈ range Q, R ≤ G := by
    rintro R ⟨i, rfl⟩
    exact (hQP i).trans (hP i).le
  intro z hz w hw
  obtain ⟨R, ⟨i, rfl⟩, e, he⟩ := (subgraphSUnion_adj_iff hF).mp hz
  obtain ⟨R, ⟨j, rfl⟩, f, hf⟩ := (subgraphSUnion_adj_iff hF).mp hw
  have hxi : x = a i := mem_singleton_iff.mp ((hQH i).subset ⟨he.left_mem, hx⟩)
  have hxj : x = a j := mem_singleton_iff.mp ((hQH j).subset ⟨hf.left_mem, hx⟩)
  have hij : i = j := ha (hxi.symm.trans hxj)
  subst j
  subst x
  exact path_start_neighbors_subsingleton (hP i) ⟨e, he.mono (hQP i)⟩ ⟨f, hf.mono (hQP i)⟩
theorem graphPath_isGraphConnected
    {α : Type} {β : Type} {G P : Graph α β} {a b : α}
    (hP : IsGraphPathWithEnds G P a b) : IsGraphConnected P := by
  refine ⟨⟨a, hP.left_mem⟩, ?_⟩
  intro x hx y hy
  obtain ⟨R, _, hR, _⟩ := hP.exists_subpath hx hy
  exact graphPath_exists_walk hR
theorem connected_union_of_core
    {α : Type} {β : Type} {ι : Type} {G C : Graph α β} {P : ι → Graph α β}
    (hCG : C ≤ G) (hC : IsGraphConnected C)
    (hPG : ∀ i, P i ≤ G) (hP : ∀ i, IsGraphConnected (P i))
    (hmeet : ∀ i, (V(C) ∩ V(P i)).Nonempty) :
    IsGraphConnected (subgraphSUnion G ({C} ∪ range P)) := by
  let J := subgraphSUnion G ({C} ∪ range P)
  have hF : ∀ R ∈ ({C} : Set (Graph α β)) ∪ range P, R ≤ G := by
    rintro R (hR | ⟨i, rfl⟩)
    · exact (mem_singleton_iff.mp hR) ▸ hCG
    · exact hPG i
  have hCJ : C ≤ J := le_subgraphSUnion hF (Or.inl (mem_singleton C))
  have hPJ : ∀ i, P i ≤ J := fun i => le_subgraphSUnion hF (Or.inr ⟨i, rfl⟩)
  obtain ⟨b, hb⟩ := hC.1
  have htoB : ∀ a ∈ V(J), Nonempty (GraphWalk J a b) := by
    intro a ha
    obtain ⟨R, hR, haR⟩ := mem_iUnion₂.mp ha
    rcases hR with hR | ⟨i, rfl⟩
    · have hRC : R = C := mem_singleton_iff.mp hR
      subst R
      obtain ⟨W⟩ := hC.2 a haR b hb
      obtain ⟨W', _, _⟩ := exists_walk_up_of_le hCJ W
      exact ⟨W'⟩
    · obtain ⟨c, hcC, hcP⟩ := hmeet i
      obtain ⟨W₁⟩ := (hP i).2 a haR c hcP
      obtain ⟨W₂⟩ := hC.2 c hcC b hb
      obtain ⟨W₁', _, _⟩ := exists_walk_up_of_le (hPJ i) W₁
      obtain ⟨W₂', _, _⟩ := exists_walk_up_of_le hCJ W₂
      exact ⟨W₁'.append W₂'⟩
  refine ⟨⟨b, hCJ.vertexSet_mono hb⟩, ?_⟩
  intro a ha c hc
  obtain ⟨W₁⟩ := htoB a ha
  obtain ⟨W₂⟩ := htoB c hc
  exact ⟨W₁.append W₂.reverse⟩
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set Graph GraphMinor.Surface GraphMinor.GM06 GraphMinor.GM09 GraphMinor.GM14

theorem path_delete_endpoint_connected
    {α : Type} {β : Type} {G P : Graph α β} {a b : α}
    (hP : IsGraphPathWithEnds G P a b) (hab : a ≠ b) :
    IsGraphConnected (deleteVertices P {b}) := by
  classical
  have hPV := hP.vertexSet_finite
  have hPE := hP.edgeSet_finite
  let K := (Hypergraph.ofGraph P hPV hPE).skeleton
  have hleafP := path_start_neighbors_subsingleton hP.symm
  have hleaf : (K.neighborSet b).Subsingleton := by
    intro y hy z hz
    obtain ⟨hby, e, hbe, hye⟩ := hy
    obtain ⟨hbz, f, hbf, hzf⟩ := hz
    exact hleafP ⟨e, isLink_of_inc_of_inc_of_ne hbe hye hby⟩
      ⟨f, isLink_of_inc_of_inc_of_ne hbf hzf hbz⟩
  refine ⟨⟨a, hP.left_mem, by simpa using hab⟩, ?_⟩
  intro y hy z hz
  have hyP : y ∈ V(P) := hy.1
  have hzP : z ∈ V(P) := hz.1
  have hyb : y ≠ b := by simpa using hy.2
  have hzb : z ≠ b := by simpa using hz.2
  obtain ⟨L, _, hL, _⟩ := hP.exists_subpath hyP hzP
  obtain ⟨W⟩ := graphPath_exists_walk hL
  obtain ⟨q⟩ := skeleton_reachable_of_reflTransGen_adj hPV hPE (graphWalk_adj_reachable W)
  have havoid : b ∉ q.toPath.val.support :=
    q.toPath.isPath.isTrail.not_mem_support_of_subsingleton_neighborSet hyb.symm hzb.symm hleaf
  obtain ⟨R, hR, hverts⟩ := exists_isGraphPathWithEnds_of_skeleton_isPath
    hPV hPE hyP q.toPath.val q.toPath.isPath
  have hbR : b ∉ V(R) := by
    rw [hverts]
    exact havoid
  have hRD := hR.in_deleteVertices (Set.disjoint_singleton_left.mpr hbR)
  exact graphPath_exists_walk hRD
theorem truncated_hair_inter
    {α : Type} {β : Type} {G H P : Graph α β} {a b : α}
    (hP : IsHPathWithEnds G H P a b) :
    V(deleteVertices P {b}) ∩ V(H) = {a} := by
  apply Set.Subset.antisymm
  · rintro z ⟨⟨hzP, hzb⟩, hzH⟩
    have hz : z ∈ ({a, b} : Set α) := hP.2.2.2.2.2.1 ▸ ⟨hzP, hzH⟩
    exact hz.resolve_right hzb
  · rintro z rfl
    exact ⟨⟨hP.2.1.left_mem, by simpa using hP.2.2.1⟩, hP.2.2.2.1⟩
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set Graph GraphMinor.Surface GraphMinor.GM06 GraphMinor.GM09

def activeMarkedVertices {α : Type} {β : Type} (G : Graph α β) (Z : Set α) : Set α :=
  {y | y ∈ Z ∧ ∃ z ∈ Z, z ≠ y ∧ Nonempty (GraphWalk G y z)}
theorem activeMarkedVertices_subset_vertexSet
    {α : Type} {β : Type} (G : Graph α β) (Z : Set α) :
    activeMarkedVertices G Z ⊆ V(G) := by
  rintro y ⟨_, z, _, _, ⟨W⟩⟩
  exact W.mem_vertexSet_of_mem_support W.start_mem_support
theorem activeMarkedVertices_component_hyp
    {α : Type} {β : Type} (G : Graph α β) (Z : Set α) :
    ∀ y ∈ activeMarkedVertices G Z, ∃ z ∈ activeMarkedVertices G Z,
      z ≠ y ∧ Relation.ReflTransGen G.Adj y z := by
  rintro y ⟨hy, z, hz, hzy, ⟨W⟩⟩
  exact ⟨z, ⟨hz, y, hy, hzy.symm, ⟨W.reverse⟩⟩, hzy, graphWalk_adj_reachable W⟩
theorem disjoint_connected_hairs_of_not_active
    {α : Type} {β : Type} {G P Q : Graph α β} {Z : Set α} {a b : α}
    (hPG : P ≤ G) (hQG : Q ≤ G)
    (hP : IsGraphConnected P) (hQ : IsGraphConnected Q)
    (haP : a ∈ V(P)) (hbQ : b ∈ V(Q))
    (haZ : a ∈ Z) (hbZ : b ∈ Z) (hab : a ≠ b)
    (ha : a ∉ activeMarkedVertices G Z) : Disjoint V(P) V(Q) := by
  apply Set.disjoint_left.mpr
  intro w hwP hwQ
  obtain ⟨W₁⟩ := hP.2 a haP w hwP
  obtain ⟨W₂⟩ := hQ.2 w hwQ b hbQ
  obtain ⟨W₁', _, _⟩ := exists_walk_up_of_le hPG W₁
  obtain ⟨W₂', _, _⟩ := exists_walk_up_of_le hQG W₂
  exact ha ⟨haZ, b, hbZ, hab.symm, ⟨W₁'.append W₂'⟩⟩
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set Graph GraphMinor.Surface GraphMinor.GM06 GraphMinor.GM09 GraphMinor.GM11
  GraphMinor.GM14 GraphMinor.GM15

variable {S : Type} [TopologicalSpace S] {α : Type} {β : Type}
structure HairFamily (G : Graph α β) (H : Drawing S) (η : SpanEmbedding H G)
    (d : Set S → Set S → ℕ) (X : Set α) (Y : Set S) (θ : ℕ) where
  far : S → S
  path : S → Graph α β
  far_mem : ∀ y ∈ Y, far y ∈ H.V
  ne : ∀ y ∈ Y, y ≠ far y
  is_hPath : ∀ y ∈ Y, IsHPathWithEnds G η.imageGraph (path y) (η.vMap y) (η.vMap (far y))
  avoids_horns : ∀ y ∈ Y, Disjoint X V(path y)
  dist : ∀ y ∈ Y, θ ≤ d {y} {far y}
theorem IsAnimal.exists_hairFamily [T2Space S]
    {G : Graph α β} {H : Drawing S} {η : SpanEmbedding H G} {d : Set S → Set S → ℕ}
    {X : Set α} {Y : Set S} {θ_star θ_span χ δ θ σ : ℕ}
    {T_star : Set (Hypergraph α β × Hypergraph α β)}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    (h : IsAnimal G T_star θ_star H η θ_span T d X Y χ δ θ σ) :
    Nonempty (HairFamily G H η d X Y θ) := by
  classical
  have hh := h.2.2.2.2.2.2.2.2.2.1
  choose far path hfar hne hpath hdisj hdist using (fun y : Y => hh y.val y.property)
  let far' : S → S := fun y => if hy : y ∈ Y then far ⟨y, hy⟩ else y
  let path' : S → Graph α β := fun y => if hy : y ∈ Y then path ⟨y, hy⟩ else G
  refine ⟨⟨far', path', ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro y hy
    simpa only [far', dif_pos hy] using hfar ⟨y, hy⟩
  · intro y hy
    simpa only [far', dif_pos hy] using hne ⟨y, hy⟩
  · intro y hy
    simpa only [far', path', dif_pos hy] using hpath ⟨y, hy⟩
  · intro y hy
    simpa only [path', dif_pos hy] using hdisj ⟨y, hy⟩
  · intro y hy
    simpa only [far', dif_pos hy] using hdist ⟨y, hy⟩
namespace HairFamily
variable {G : Graph α β} {H : Drawing S} {η : SpanEmbedding H G}
  {d : Set S → Set S → ℕ} {X : Set α} {Y : Set S} {θ : ℕ}
def tail (F : HairFamily G H η d X Y θ) (y : S) : Graph α β :=
  deleteVertices (F.path y) {η.vMap (F.far y)}
def unionGraph (F : HairFamily G H η d X Y θ) : Graph α β :=
  subgraphSUnion G (range (fun y : Y => F.tail y.val))
def active (F : HairFamily G H η d X Y θ) : Set S :=
  {y ∈ Y | η.vMap y ∈ activeMarkedVertices F.unionGraph (η.vMap '' Y)}
theorem tail_le (F : HairFamily G H η d X Y θ) {y : S} (hy : y ∈ Y) : F.tail y ≤ G :=
  (deleteVertices_le _ _).trans (F.is_hPath y hy).2.1.le
theorem union_le (F : HairFamily G H η d X Y θ) : F.unionGraph ≤ G := by
  apply subgraphSUnion_le
  rintro R ⟨y, rfl⟩
  exact F.tail_le y.property
theorem tail_le_union (F : HairFamily G H η d X Y θ) {y : S} (hy : y ∈ Y) :
    F.tail y ≤ F.unionGraph := by
  apply le_subgraphSUnion
  · rintro R ⟨z, rfl⟩
    exact F.tail_le z.property
  · exact ⟨⟨y, hy⟩, rfl⟩
theorem tail_connected (F : HairFamily G H η d X Y θ) {y : S} (hy : y ∈ Y) :
    IsGraphConnected (F.tail y) :=
  path_delete_endpoint_connected (F.is_hPath y hy).2.1 (F.is_hPath y hy).2.2.1
theorem tail_inter_old (F : HairFamily G H η d X Y θ) {y : S} (hy : y ∈ Y) :
    V(F.tail y) ∩ V(η.imageGraph) = {η.vMap y} :=
  truncated_hair_inter (F.is_hPath y hy)
theorem near_mem_tail (F : HairFamily G H η d X Y θ) {y : S} (hy : y ∈ Y) :
    η.vMap y ∈ V(F.tail y) := by
  have hm : η.vMap y ∈ V(F.tail y) ∩ V(η.imageGraph) := by
    rw [F.tail_inter_old hy]
    exact mem_singleton _
  exact hm.1
theorem union_inter_old (F : HairFamily G H η d X Y θ) :
    V(F.unionGraph) ∩ V(η.imageGraph) = η.vMap '' Y := by
  apply Set.Subset.antisymm
  · rintro x ⟨hx, hxH⟩
    obtain ⟨R, ⟨y, rfl⟩, hxR⟩ := mem_iUnion₂.mp hx
    have heq := mem_singleton_iff.mp ((F.tail_inter_old y.property).subset ⟨hxR, hxH⟩)
    exact ⟨y.val, y.property, heq.symm⟩
  · rintro x ⟨y, hy, rfl⟩
    exact ⟨(F.tail_le_union hy).vertexSet_mono (F.near_mem_tail hy),
      ((F.tail_inter_old hy).symm ▸ mem_singleton (η.vMap y)).2⟩
theorem union_old_neighbors_subsingleton (F : HairFamily G H η d X Y θ)
    (hY : Y ⊆ H.V) {x : α} (hx : x ∈ V(η.imageGraph)) :
    {z | F.unionGraph.Adj x z}.Subsingleton := by
  apply hair_union_old_neighbors_subsingleton
    (P := fun y : Y => F.path y.val) (a := fun y : Y => η.vMap y.val)
    (b := fun y : Y => η.vMap (F.far y.val))
    (fun y => (F.is_hPath y.val y.property).2.1)
    (fun _ => deleteVertices_le _ _) (fun y => F.tail_inter_old y.property) ?_ hx
  intro y z heq
  exact Subtype.ext (η.bijOn_v.injOn (hY y.property) (hY z.property) heq)
theorem tails_disjoint_of_not_active (F : HairFamily G H η d X Y θ)
    (hY : Y ⊆ H.V) {y z : S} (hy : y ∈ Y) (hz : z ∈ Y) (hyz : y ≠ z)
    (hyactive : y ∉ F.active) : Disjoint V(F.tail y) V(F.tail z) := by
  apply disjoint_connected_hairs_of_not_active (Z := η.vMap '' Y) (F.tail_le_union hy) (F.tail_le_union hz)
    (F.tail_connected hy) (F.tail_connected hz) (F.near_mem_tail hy) (F.near_mem_tail hz)
    ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
    (fun h => hyz (η.bijOn_v.injOn (hY hy) (hY hz) h))
  intro hactive
  exact hyactive ⟨hy, hactive⟩
theorem union_avoids_horns (F : HairFamily G H η d X Y θ) : Disjoint X V(F.unionGraph) := by
  apply Set.disjoint_left.mpr
  intro x hxX hxU
  obtain ⟨R, ⟨y, rfl⟩, hxR⟩ := mem_iUnion₂.mp hxU
  exact (Set.disjoint_left.mp (F.avoids_horns y.val y.property)) hxX
    ((deleteVertices_le _ _).vertexSet_mono hxR)
theorem union_edges_disjoint_old (F : HairFamily G H η d X Y θ) :
    Disjoint E(F.unionGraph) E(η.imageGraph) := by
  have hFG : ∀ R ∈ range (fun y : Y => F.tail y.val), R ≤ G := by
    rintro R ⟨y, rfl⟩
    exact F.tail_le y.property
  apply Set.disjoint_left.mpr
  intro e heU heH
  change e ∈ E(subgraphSUnion G (range (fun y : Y => F.tail y.val))) at heU
  rw [edgeSet_subgraphSUnion hFG] at heU
  obtain ⟨R, ⟨y, rfl⟩, heR⟩ := mem_iUnion₂.mp heU
  exact (Set.disjoint_left.mp (F.is_hPath y.val y.property).2.2.2.2.2.2)
    ((deleteVertices_le _ _).edgeSet_mono heR) heH
theorem active_card_eq (F : HairFamily G H η d X Y θ) (hY : Y ⊆ H.V) :
    F.active.ncard = (activeMarkedVertices F.unionGraph (η.vMap '' Y)).ncard := by
  have hinj : InjOn η.vMap F.active := η.bijOn_v.injOn.mono (fun _ h => hY h.1)
  have heq : η.vMap '' F.active = activeMarkedVertices F.unionGraph (η.vMap '' Y) := by
    apply Set.Subset.antisymm
    · rintro x ⟨y, hy, rfl⟩
      exact hy.2
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := hx.1
      exact ⟨y, ⟨hy, hx⟩, rfl⟩
  rw [← heq, hinj.ncard_image]
theorem full_hairs_disjoint (F : HairFamily G H η d X Y θ)
    (hY : Y ⊆ H.V) {y z : S} (hy : y ∈ Y) (hz : z ∈ Y) (hyz : y ≠ z)
    (hyactive : y ∉ F.active)
    (hfy_z : F.far y ≠ z) (hfy_fz : F.far y ≠ F.far z)
    (hy_fz : y ≠ F.far z) : Disjoint V(F.path y) V(F.path z) := by
  apply Set.disjoint_left.mpr
  intro a hay haz
  by_cases hafy : a = η.vMap (F.far y)
  · have haH : a ∈ V(η.imageGraph) := hafy ▸ η.bijOn_v.mapsTo (F.far_mem y hy)
    have haends : a ∈ ({η.vMap z, η.vMap (F.far z)} : Set α) :=
      (F.is_hPath z hz).2.2.2.2.2.1 ▸ ⟨haz, haH⟩
    rcases haends with haz' | haz'
    · exact hfy_z (η.bijOn_v.injOn (F.far_mem y hy) (hY hz) (hafy.symm.trans haz'))
    · exact hfy_fz (η.bijOn_v.injOn (F.far_mem y hy) (F.far_mem z hz)
        (hafy.symm.trans (mem_singleton_iff.mp haz')))
  · by_cases hafz : a = η.vMap (F.far z)
    · have haH : a ∈ V(η.imageGraph) := hafz ▸ η.bijOn_v.mapsTo (F.far_mem z hz)
      have haends : a ∈ ({η.vMap y, η.vMap (F.far y)} : Set α) :=
        (F.is_hPath y hy).2.2.2.2.2.1 ▸ ⟨hay, haH⟩
      rcases haends with hay' | hay'
      · exact hy_fz (η.bijOn_v.injOn (hY hy) (F.far_mem z hz) (hay'.symm.trans hafz))
      · exact hafy (mem_singleton_iff.mp hay')
    · exact (Set.disjoint_left.mp (F.tails_disjoint_of_not_active hY hy hz hyz hyactive))
        ⟨hay, by simpa using hafy⟩ ⟨haz, by simpa using hafz⟩
end HairFamily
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
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set Graph GraphMinor.Surface GraphMinor.GM09 GraphMinor.GM11 GraphMinor.GM14 GraphMinor.GM15

theorem hPaths_of_disjoint_paths_in_subgraph
    {S : Type} [TopologicalSpace S] {α : Type} {β : Type}
    {G K : Graph α β} {H : Drawing S} {η : SpanEmbedding H G} {Y : Set S}
    {n : ℕ} {P : Fin n → Graph α β} {a b : Fin n → α}
    (hKG : K ≤ G) (hKH : Disjoint E(K) E(η.imageGraph))
    (hKY : V(K) ∩ V(η.imageGraph) ⊆ η.vMap '' Y)
    (hP : ∀ i, a i ∈ V(η.imageGraph) ∧ b i ∈ V(η.imageGraph) ∧ a i ≠ b i ∧
      IsGraphPathWithEnds K (P i) (a i) (b i))
    (hPP : Pairwise (fun i j => Disjoint V(P i) V(P j))) :
    ∃ (R : Fin n → Graph α β) (s t : Fin n → S),
      (∀ i, s i ∈ Y ∧ t i ∈ Y ∧ s i ≠ t i) ∧
      (∀ i, IsHPathWithEnds G η.imageGraph (R i) (η.vMap (s i)) (η.vMap (t i))) ∧
      Pairwise (fun i j => Disjoint V(R i) V(R j)) := by
  classical
  have htrim : ∀ i, ∃ (c : α) (R : Graph α β), c ∈ V(η.imageGraph) ∧ a i ≠ c ∧ R ≤ P i ∧
      IsGraphPathWithEnds K R (a i) c ∧ V(R) ∩ V(η.imageGraph) = {a i, c} := by
    intro i
    exact path_trim_marked (hP i).2.2.2 (hP i).1 (hP i).2.1 (hP i).2.2.1
  choose c R hc hac hRP hR hinter using htrim
  have hsa : ∀ i, ∃ y ∈ Y, η.vMap y = a i := by
    intro i
    exact hKY ⟨(hR i).le.vertexSet_mono (hR i).left_mem, (hP i).1⟩
  have htc : ∀ i, ∃ y ∈ Y, η.vMap y = c i := by
    intro i
    exact hKY ⟨(hR i).le.vertexSet_mono (hR i).right_mem, hc i⟩
  choose s hs hsa using hsa
  choose t ht htc using htc
  refine ⟨R, s, t, ?_, ?_, ?_⟩
  · intro i
    refine ⟨hs i, ht i, ?_⟩
    intro heq
    apply hac i
    rw [← hsa i, ← htc i, heq]
  · intro i
    rw [hsa i, htc i]
    exact ⟨η.imageGraph_le, (hR i).mono hKG, hac i, (hP i).1, hc i, hinter i,
      hKH.mono_left (hR i).le.edgeSet_mono⟩
  · intro i j hij
    exact (hPP hij).mono (hRP i).vertexSet_mono (hRP j).vertexSet_mono
theorem horn_of_fan_in_subgraph
    {S : Type} [TopologicalSpace S] {α : Type} {β : Type}
    {G K : Graph α β} {H : Drawing S} {η : SpanEmbedding H G}
    {Y : Set S} {d : Set S → Set S → ℕ} {x : α} {n r : ℕ}
    {P : Fin n → Graph α β} {b : Fin n → α}
    (hKG : K ≤ G) (hxK : x ∈ V(K)) (hxH : x ∉ V(η.imageGraph))
    (hKY : V(K) ∩ V(η.imageGraph) ⊆ η.vMap '' Y) (hY : Y ⊆ H.V)
    (hsep : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → r ≤ d {y} {z})
    (hP : ∀ i, b i ∈ V(η.imageGraph) ∧ IsGraphPathWithEnds K (P i) x (b i))
    (hPP : ∀ i j, i ≠ j → V(P i) ∩ V(P j) = {x} ∧ Disjoint E(P i) E(P j)) :
    ∃ (R : Fin n → Graph α β) (ends : Fin n → S), IsHorn G H η d x r n R ends := by
  classical
  have htrim : ∀ i, ∃ c ∈ V(η.imageGraph), ∃ R : Graph α β,
      R ≤ P i ∧ IsGraphPathWithEnds K R x c ∧ V(R) ∩ V(η.imageGraph) = {c} := by
    intro i
    obtain ⟨c, ⟨_, hc⟩, R, hRP, hR, hhit, _⟩ := (hP i).2.exists_first_hit
      (S := V(η.imageGraph)) ⟨b i, (hP i).2.right_mem, (hP i).1⟩
    exact ⟨c, hc, R, hRP, hR.mono (hP i).2.le, hhit⟩
  choose c hc R hRP hR hinter using htrim
  have hlabels : ∀ i, ∃ y ∈ Y, η.vMap y = c i := by
    intro i
    exact hKY ⟨(hR i).le.vertexSet_mono (hR i).right_mem, hc i⟩
  choose ends hends heq using hlabels
  have hRR : ∀ i j, i ≠ j → V(R i) ∩ V(R j) = {x} ∧ Disjoint E(R i) E(R j) := by
    intro i j hij
    constructor
    · apply Set.Subset.antisymm
      · exact (inter_subset_inter (hRP i).vertexSet_mono (hRP j).vertexSet_mono).trans
          (hPP i j hij).1.subset
      · rintro z rfl
        exact ⟨(hR i).left_mem, (hR j).left_mem⟩
    · exact ((hPP i j hij).2).mono (hRP i).edgeSet_mono (hRP j).edgeSet_mono
  refine ⟨R, ends, ⟨hKG.vertexSet_mono hxK, hxH⟩, fun i => hY (hends i), ?_, ?_, hRR, ?_⟩
  · intro i
    rw [heq i]
    exact (hR i).mono hKG
  · intro i
    rw [heq i]
    exact hinter i
  · intro i j hij
    apply hsep (ends i) (hends i) (ends j) (hends j)
    intro hendsij
    have hcij : c i = c j := by rw [← heq i, ← heq j, hendsij]
    have hci : c i ∈ V(R i) ∩ V(R j) :=
      ⟨(hR i).right_mem, hcij ▸ (hR j).right_mem⟩
    rw [(hRR i j hij).1, mem_singleton_iff] at hci
    exact hxH (hci ▸ hc i)
theorem hPath_end_labels_injective
    {S : Type} [TopologicalSpace S] {α : Type} {β : Type}
    {G : Graph α β} {H : Drawing S} {η : SpanEmbedding H G}
    {n : ℕ} {P : Fin n → Graph α β} {s t : Fin n → S}
    (hP : ∀ i, IsHPathWithEnds G η.imageGraph (P i) (η.vMap (s i)) (η.vMap (t i)))
    (hPP : Pairwise (fun i j => Disjoint V(P i) V(P j))) :
    Function.Injective s ∧ Function.Injective t ∧ Disjoint (range s) (range t) := by
  constructor
  · intro i j hij
    by_contra hne
    have hsi := IsGraphPathWithEnds.left_mem (hP i).2.1
    have hsj := IsGraphPathWithEnds.left_mem (hP j).2.1
    have heq := congrArg η.vMap hij
    exact (Set.disjoint_left.mp (hPP hne)) hsi (heq ▸ hsj)
  constructor
  · intro i j hij
    by_contra hne
    have hti := IsGraphPathWithEnds.right_mem (hP i).2.1
    have htj := IsGraphPathWithEnds.right_mem (hP j).2.1
    have heq := congrArg η.vMap hij
    exact (Set.disjoint_left.mp (hPP hne)) hti (heq ▸ htj)
  · apply Set.disjoint_left.mpr
    rintro z ⟨i, rfl⟩ ⟨j, htj⟩
    by_cases hij : i = j
    · subst j
      exact (hP i).2.2.1 (congrArg η.vMap htj.symm)
    · have hsi := IsGraphPathWithEnds.left_mem (hP i).2.1
      have htj' := IsGraphPathWithEnds.right_mem (hP j).2.1
      have heq := congrArg η.vMap htj
      exact (Set.disjoint_left.mp (hPP hij)) hsi (heq ▸ htj')
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set Graph GraphMinor.Surface GraphMinor.GM11 GraphMinor.GM14 GraphMinor.GM15

theorem clique_threshold_for_marked_paths
    {S : Type} [TopologicalSpace S] [T2Space S]
    (hS : IsClosedSurface S) (hConn : ConnectedSpace S) (p : ℕ) :
    ∃ r : ℕ, 1 ≤ r ∧
      ∀ {α : Type} {β : Type} (G K : Graph α β) (θ_star θ_span : ℕ)
        (T_star : Set (Hypergraph α β × Hypergraph α β))
        (H : Drawing S) (η : SpanEmbedding H G)
        (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
        (d : Set S → Set S → ℕ) (Y : Set S)
        (P : Fin (p * (p - 1) / 2) → Graph α β)
        (a b : Fin (p * (p - 1) / 2) → α),
        IsSigmaSpan G H η θ_star θ_span T_star T → HasTangleMetric H θ_span T d →
        r ≤ θ_span → Y ⊆ H.V →
        (∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → r ≤ d {y} {z}) →
        K ≤ G → Disjoint E(K) E(η.imageGraph) →
        V(K) ∩ V(η.imageGraph) ⊆ η.vMap '' Y →
        (∀ i, a i ∈ V(η.imageGraph) ∧ b i ∈ V(η.imageGraph) ∧ a i ≠ b i ∧
          GraphMinor.GM09.IsGraphPathWithEnds K (P i) (a i) (b i)) →
        Pairwise (fun i j => Disjoint V(P i) V(P j)) → ControlsMinor G (completeGraph p) T_star := by
  obtain ⟨r, hr, h52⟩ := PointInput.wide hS hConn p
  refine ⟨r, hr, ?_⟩
  intro α β G K θ_star θ_span T_star H η T d Y P a b
    hSpan hMet horder hY hsep hKG hKH hKY hP hPP
  obtain ⟨R, s, t, hst, hR, hRR⟩ :=
    hPaths_of_disjoint_paths_in_subgraph hKG hKH hKY hP hPP
  obtain ⟨hs, ht, hstdisj⟩ := hPath_end_labels_injective hR hRR
  apply h52 G θ_star θ_span T_star H η T d s t R hSpan hMet horder
    (fun i => ⟨hY (hst i).1, hY (hst i).2.1, (hst i).2.2⟩) hs ht hstdisj
  · intro y hy z hz hyz
    have hyY : y ∈ Y := by
      rcases hy with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact (hst i).1
      · exact (hst i).2.1
    have hzY : z ∈ Y := by
      rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact (hst i).1
      · exact (hst i).2.1
    exact hsep y hyY z hzY hyz
  · exact hR
  · exact hRR
noncomputable def cliquePathThreshold
    {S : Type} [TopologicalSpace S] [T2Space S]
    (hS : IsClosedSurface S) (hConn : ConnectedSpace S) (p : ℕ) : ℕ :=
  (clique_threshold_for_marked_paths hS hConn p).choose
theorem cliquePathThreshold_spec
    {S : Type} [TopologicalSpace S] [T2Space S]
    (hS : IsClosedSurface S) (hConn : ConnectedSpace S) (p : ℕ) :
    1 ≤ cliquePathThreshold hS hConn p ∧
    ∀ {α : Type} {β : Type} (G K : Graph α β) (θ_star θ_span : ℕ)
        (T_star : Set (Hypergraph α β × Hypergraph α β))
        (H : Drawing S) (η : SpanEmbedding H G)
        (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
        (d : Set S → Set S → ℕ) (Y : Set S)
        (P : Fin (p * (p - 1) / 2) → Graph α β)
        (a b : Fin (p * (p - 1) / 2) → α),
        IsSigmaSpan G H η θ_star θ_span T_star T → HasTangleMetric H θ_span T d →
        cliquePathThreshold hS hConn p ≤ θ_span → Y ⊆ H.V →
        (∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → cliquePathThreshold hS hConn p ≤ d {y} {z}) →
        K ≤ G → Disjoint E(K) E(η.imageGraph) →
        V(K) ∩ V(η.imageGraph) ⊆ η.vMap '' Y →
        (∀ i, a i ∈ V(η.imageGraph) ∧ b i ∈ V(η.imageGraph) ∧ a i ≠ b i ∧
          GraphMinor.GM09.IsGraphPathWithEnds K (P i) (a i) (b i)) →
        Pairwise (fun i j => Disjoint V(P i) V(P j)) → ControlsMinor G (completeGraph p) T_star := by
  exact (clique_threshold_for_marked_paths hS hConn p).choose_spec
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set Graph GraphMinor.Surface GraphMinor.GM11 GraphMinor.GM14 GraphMinor.GM15

theorem IsAnimal.add_horn
    {S : Type} [TopologicalSpace S] [T2Space S] {α : Type} {β : Type}
    {G : Graph α β} {H : Drawing S} {η : SpanEmbedding H G}
    {θ_star θ_span χ δ θ σ ψ τ : ℕ}
    {T_star : Set (Hypergraph α β × Hypergraph α β)}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ} {X : Set α} {Y : Set S}
    (h : IsAnimal G T_star θ_star H η θ_span T d X Y χ δ θ σ)
    (hψ : 1 ≤ ψ) (hψθ : ψ ≤ θ) (hτσ : τ ≤ σ)
    {v : α} (hvX : v ∉ X)
    (hnew : ∃ (P : Fin τ → Graph α β) (ends : Fin τ → S), IsHorn G H η d v ψ τ P ends) :
    HasHairlessAnimal S G T_star θ_star (χ + 1) ψ τ := by
  obtain ⟨_, hθorder, hSpan, hMet, hXsub, hXcard, _, _, hHorns, _, _⟩ := h
  obtain ⟨P, ends, hnew⟩ := hnew
  have hXfin : X.Finite := hSpan.isControlling.isTangle_star.finite_V.subset
    (fun x hx => (hXsub hx).1)
  refine ⟨H, η, θ_span, T, d, insert v X, ∅, hψ, hψθ.trans hθorder,
    hSpan, hMet, ?_, ?_, empty_subset _, ncard_empty S, ?_, ?_, ?_⟩
  · rintro x (rfl | hx)
    · exact hnew.1
    · exact hXsub hx
  · rw [ncard_insert_of_notMem hvX hXfin, hXcard]
  · rintro x (rfl | hx)
    · exact ⟨P, ends, hnew⟩
    · obtain ⟨Q, u, hQ⟩ := hHorns x hx
      exact ⟨_, _, hQ.mono hψθ hτσ⟩
  · intro x hx
    exact False.elim hx
  · intro x hx
    exact False.elim hx
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set Graph GraphMinor.Surface GraphMinor.GM11 GraphMinor.GM14 GraphMinor.GM15

theorem theorem_6_3_active_bound
    {S : Type} [TopologicalSpace S] [T2Space S]
    (hS : IsClosedSurface S) (hConn : ConnectedSpace S)
    {α : Type} {β : Type} {G : Graph α β} {H : Drawing S} {η : SpanEmbedding H G}
    {p τ τ' χ δ θ_star θ_span θ σ ψ : ℕ}
    {T_star : Set (Hypergraph α β × Hypergraph α β)}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ} {X : Set α} {Y : Set S}
    (hAnim : IsAnimal G T_star θ_star H η θ_span T d X Y χ δ θ σ)
    (F : HairFamily G H η d X Y θ)
    (hθ : cliquePathThreshold hS hConn p ≤ θ)
    (hψ : 1 ≤ ψ) (hψθ : ψ ≤ θ) (hτσ : τ ≤ σ) (hττ' : τ ≤ τ') (hτ' : 2 ≤ τ')
    (hNoClique : ¬ ControlsMinor G (completeGraph p) T_star)
    (hNoHorn : ¬ HasHairlessAnimal S G T_star θ_star (χ + 1) ψ τ) :
    F.active.ncard ≤ (p * (p - 1) / 2 - 1) * τ' := by
  classical
  have hSaved := hAnim
  obtain ⟨_, horder, hSpan, hMet, _, _, hYsub, _, _, _, hsep⟩ := hAnim
  let μ := p * (p - 1) / 2
  let A := activeMarkedVertices F.unionGraph (η.vMap '' Y)
  have hG0V := hSpan.isControlling.isTangle_star.finite_V.subset F.union_le.vertexSet_mono
  have hG0E := hSpan.isControlling.isTangle_star.finite_E.subset F.union_le.edgeSet_mono
  have hAold : A ⊆ V(η.imageGraph) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hx.1
    exact η.bijOn_v.mapsTo (hYsub hy)
  by_contra hnot
  have hlarge : τ' * (μ - 1) < A.ncard := by
    have hc := F.active_card_eq hYsub
    change F.active.ncard = A.ncard at hc
    rw [← hc]
    simpa only [Nat.mul_comm] using Nat.lt_of_not_ge hnot
  rcases theorem_5_3_proof F.unionGraph A μ τ' hG0V hG0E
      (activeMarkedVertices_subset_vertexSet _ _) (activeMarkedVertices_component_hyp _ _) hlarge with
    ⟨P, a, b, hPP, hP⟩ | ⟨x, P, b, hxG0, hinter, hP⟩
  · apply hNoClique
    apply (cliquePathThreshold_spec hS hConn p).2 G F.unionGraph θ_star θ_span
      T_star H η T d Y P a b hSpan hMet (hθ.trans horder) hYsub
      (fun y hy z hz hyz => hθ.trans (hsep y hy z hz hyz)) F.union_le
      F.union_edges_disjoint_old F.union_inter_old.subset
    · intro i
      obtain ⟨ha, hb, hab, hp, _⟩ := hP i
      exact ⟨hAold ha, hAold hb, hab, hp⟩
    · exact hPP
  · have hxH : x ∉ V(η.imageGraph) := by
      intro hxH
      have hleaf := F.union_old_neighbors_subsingleton hYsub hxH
      have hbound : {z | F.unionGraph.Adj x z}.ncard ≤ 1 :=
        (ncard_le_one hleaf.finite).mpr (fun _ ha _ hb => hleaf ha hb)
      have hfan := fan_card_le_neighbors_ncard hG0V
        (fun i => ⟨(hP i).2.1, (hP i).2.2.1⟩)
        (fun i j hij => (hinter i j hij).1.subset)
      omega
    obtain ⟨R, ends, hHorn⟩ := horn_of_fan_in_subgraph F.union_le hxG0 hxH
      F.union_inter_old.subset hYsub
      (fun y hy z hz hyz => hψθ.trans (hsep y hy z hz hyz))
      (fun i => ⟨hAold (hP i).1, (hP i).2.2.1⟩) hinter
    have hxX : x ∉ X := by
      intro hxX
      exact (Set.disjoint_left.mp F.union_avoids_horns) hxX hxG0
    apply hNoHorn
    apply hSaved.add_horn hψ hψθ hτσ hxX
    exact ⟨_, _, hHorn.mono le_rfl hττ'⟩
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set Function

theorem separated_pairs_or_far_end_cluster
    {S : Type} {U Y : Set S} {far : S → S} {d : S → S → ℕ} {r μ k : ℕ}
    (hY : Y.Finite) (hYU : Y ⊆ U) (hfarU : ∀ y ∈ Y, far y ∈ U)
    (hr : 1 ≤ r)
    (hself : ∀ z ∈ U, d z z = 0)
    (hsymm : ∀ a ∈ U, ∀ b ∈ U, d a b = d b a)
    (htri : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, d a c ≤ d a b + d b c)
    (hsep : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → 2 * r < d y z)
    (hcount : 2 * (μ - 1) * k < Y.ncard) :
    (∃ f : Fin μ ↪ S, (∀ i, f i ∈ Y) ∧
      ∀ i j, i ≠ j → ∀ a ∈ ({f i, far (f i)} : Set S),
        ∀ b ∈ ({f j, far (f j)} : Set S), r ≤ d a b) ∨
    (∃ w ∈ U, ∃ Y₄ ⊆ Y, k ≤ Y₄.ncard ∧ ∀ y ∈ Y₄, d (far y) w < r) := by
  classical
  let cross : S → S → Prop := fun y z =>
    ∀ a ∈ ({y, far y} : Set S), ∀ b ∈ ({z, far z} : Set S), r ≤ d a b
  let good : Finset S → Prop := fun I =>
    ∀ y ∈ I, ∀ z ∈ I, y ≠ z → cross y z
  let candidates := hY.toFinset.powerset.filter good
  have hempty : (∅ : Finset S) ∈ candidates := by
    simp only [candidates, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.empty_subset _, by intro y hy; exact False.elim (Finset.notMem_empty y hy)⟩
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image candidates Finset.card ⟨∅, hempty⟩
  have hIY : (I : Set S) ⊆ Y := by
    intro y hy
    exact hY.mem_toFinset.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1) hy)
  have hIgood : good I := (Finset.mem_filter.mp hI).2
  by_cases hlarge : μ ≤ I.card
  · obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
      (α := Fin μ) (s := I) (by simpa using hlarge)
    refine Or.inl ⟨f, fun i => hIY (hf ⟨i, rfl⟩), ?_⟩
    intro i j hij
    exact hIgood (f i) (hf ⟨i, rfl⟩) (f j) (hf ⟨j, rfl⟩) (f.injective.ne hij)
  · let W := (I : Set S) ∪ far '' (I : Set S)
    have hW : W.Finite := I.finite_toSet.union (I.finite_toSet.image far)
    have hWU : W ⊆ U := by
      rintro z (hz | ⟨y, hy, rfl⟩)
      · exact hYU (hIY hz)
      · exact hfarU y (hIY hy)
    have hWcard : W.ncard ≤ 2 * (μ - 1) := by
      have hc := ncard_union_le (I : Set S) (far '' (I : Set S))
      have himg := ncard_image_le (f := far) (s := (I : Set S))
      rw [ncard_coe_finset] at hc himg
      change ((I : Set S) ∪ far '' (I : Set S)).ncard ≤ 2 * (μ - 1)
      omega
    have hnear : ∀ y ∈ Y, ∃ w ∈ W, d y w < r ∨ d (far y) w < r := by
      intro y hy
      by_cases hyI : y ∈ I
      · refine ⟨y, Or.inl hyI, Or.inl ?_⟩
        rw [hself y (hYU hy)]
        exact hr
      · by_contra hnone
        have hfar : ∀ w ∈ W, r ≤ d y w ∧ r ≤ d (far y) w := by
          intro w hw
          exact ⟨Nat.le_of_not_gt (fun h => hnone ⟨w, hw, Or.inl h⟩),
            Nat.le_of_not_gt (fun h => hnone ⟨w, hw, Or.inr h⟩)⟩
        have hcross : ∀ z ∈ I, cross y z := by
          intro z hz a ha b hb
          have hbW : b ∈ W := by
            rcases hb with rfl | hb
            · exact Or.inl hz
            · exact Or.inr ⟨z, hz, (mem_singleton_iff.mp hb).symm⟩
          rcases ha with rfl | ha
          · exact (hfar b hbW).1
          · have hay := mem_singleton_iff.mp ha
            subst a
            exact (hfar b hbW).2
        have hgood : good (insert y I) := by
          intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with hay | haI
          · subst a
            rcases Finset.mem_insert.mp hb with hby | hbI
            · exact False.elim (hab hby.symm)
            · exact hcross b hbI
          · rcases Finset.mem_insert.mp hb with hby | hbI
            · subst b
              intro z hz w hw
              have hzU : z ∈ U := by
                rcases hz with rfl | hz
                · exact hYU (hIY haI)
                · exact (mem_singleton_iff.mp hz) ▸ hfarU a (hIY haI)
              have hwU : w ∈ U := by
                rcases hw with rfl | hw
                · exact hYU hy
                · exact (mem_singleton_iff.mp hw) ▸ hfarU y hy
              rw [hsymm z hzU w hwU]
              exact hcross a haI w hw z hz
            · exact hIgood a haI b hbI hab
        have hinsert : insert y I ∈ candidates := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_powerset.mpr ?_, hgood⟩
          exact Finset.insert_subset (hY.mem_toFinset.mpr hy)
            (Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1)
        have hc := hmax (insert y I) hinsert
        rw [Finset.card_insert_of_notMem hyI] at hc
        omega
    let witness : S → S := fun y => if hy : y ∈ Y then (hnear y hy).choose else y
    have hwitness : ∀ y ∈ Y, witness y ∈ W ∧
        (d y (witness y) < r ∨ d (far y) (witness y) < r) := by
      intro y hy
      dsimp only [witness]
      rw [dif_pos hy]
      exact (hnear y hy).choose_spec
    have hnum : k * W.ncard < Y.ncard := by
      have hc := Nat.mul_le_mul_right k hWcard
      rw [Nat.mul_comm W.ncard k] at hc
      exact hc.trans_lt hcount
    obtain ⟨w, hwW, Y₃, hY₃Y, hY₃card, hY₃w⟩ :=
      exists_many_marked_vertices_at_one_vertex hW hY
        (fun y hy => (hwitness y hy).1) hnum
    have hoptions : ∀ y ∈ Y₃, d y w < r ∨ d (far y) w < r := by
      intro y hy
      have hopt := (hwitness y (hY₃Y hy)).2
      rwa [hY₃w y hy] at hopt
    let bad := {y ∈ Y₃ | d y w < r}
    have hbadfin : bad.Finite := hY.subset (fun _ h => hY₃Y h.1)
    have hbad : bad.ncard ≤ 1 := by
      apply (ncard_le_one hbadfin).mpr
      intro y hy z hz
      by_contra hyz
      have hyY := hY₃Y hy.1
      have hzY := hY₃Y hz.1
      have hc := htri y (hYU hyY) w (hWU hwW) z (hYU hzY)
      rw [hsymm w (hWU hwW) z (hYU hzY)] at hc
      have hd := hsep y hyY z hzY hyz
      have hynear : d y w < r := hy.2
      have hznear : d z w < r := hz.2
      omega
    refine Or.inr ⟨w, hWU hwW, Y₃ \ bad, fun y hy => hY₃Y hy.1, ?_, ?_⟩
    · have hc := ncard_le_ncard_sdiff_add_ncard Y₃ bad hbadfin
      omega
    · intro y hy
      exact (hoptions y hy.1).resolve_left (fun h => hy.2 ⟨hy.1, h⟩)
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set Graph GraphMinor.Surface GraphMinor.GM09 GraphMinor.GM11 GraphMinor.GM14 GraphMinor.GM15

theorem controlsMinor_of_separated_hPaths
    {S : Type} [TopologicalSpace S] [T2Space S]
    (hS : IsClosedSurface S) (hConn : ConnectedSpace S) (p : ℕ)
    {α : Type} {β : Type} {G : Graph α β} {H : Drawing S} {η : SpanEmbedding H G}
    {θ_star θ_span : ℕ}
    {T_star : Set (Hypergraph α β × Hypergraph α β)}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ}
    {P : Fin (p * (p - 1) / 2) → Graph α β} {s t : Fin (p * (p - 1) / 2) → S}
    (hSpan : IsSigmaSpan G H η θ_star θ_span T_star T) (hMet : HasTangleMetric H θ_span T d)
    (horder : cliquePathThreshold hS hConn p ≤ θ_span)
    (hst : ∀ i, s i ∈ H.V ∧ t i ∈ H.V)
    (hP : ∀ i, IsHPathWithEnds G η.imageGraph (P i) (η.vMap (s i)) (η.vMap (t i)))
    (hPP : Pairwise (fun i j => Disjoint V(P i) V(P j)))
    (hsep : ∀ a ∈ range s ∪ range t, ∀ b ∈ range s ∪ range t,
      a ≠ b → cliquePathThreshold hS hConn p ≤ d {a} {b}) :
    ControlsMinor G (completeGraph p) T_star := by
  let K := subgraphSUnion G (range P)
  let Y := range s ∪ range t
  have hF : ∀ R ∈ range P, R ≤ G := by
    rintro R ⟨i, rfl⟩
    exact (hP i).2.1.le
  have hKG : K ≤ G := subgraphSUnion_le hF
  have hKH : Disjoint E(K) E(η.imageGraph) := by
    apply Set.disjoint_left.mpr
    intro e heK heH
    rw [edgeSet_subgraphSUnion hF] at heK
    obtain ⟨R, ⟨i, rfl⟩, heR⟩ := mem_iUnion₂.mp heK
    exact (Set.disjoint_left.mp (hP i).2.2.2.2.2.2) heR heH
  have hKY : V(K) ∩ V(η.imageGraph) ⊆ η.vMap '' Y := by
    rintro x ⟨hxK, hxH⟩
    obtain ⟨R, ⟨i, rfl⟩, hxR⟩ := mem_iUnion₂.mp hxK
    have hx : x ∈ ({η.vMap (s i), η.vMap (t i)} : Set α) :=
      (hP i).2.2.2.2.2.1 ▸ ⟨hxR, hxH⟩
    rcases hx with hx | hx
    · exact ⟨s i, Or.inl ⟨i, rfl⟩, hx.symm⟩
    · exact ⟨t i, Or.inr ⟨i, rfl⟩, (mem_singleton_iff.mp hx).symm⟩
  have hY : Y ⊆ H.V := by
    rintro y (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact (hst i).1
    · exact (hst i).2
  apply (cliquePathThreshold_spec hS hConn p).2 G K θ_star θ_span T_star H η T d Y
    P (fun i => η.vMap (s i)) (fun i => η.vMap (t i)) hSpan hMet horder hY hsep hKG hKH hKY
  · intro i
    exact ⟨(hP i).2.2.2.1, (hP i).2.2.2.2.1, (hP i).2.2.1,
      (hP i).2.1.of_le (le_subgraphSUnion hF ⟨i, rfl⟩)⟩
  · exact hPP
theorem controlsMinor_of_zero_pairs
    {S : Type} [TopologicalSpace S] [T2Space S]
    (hS : IsClosedSurface S) (hConn : ConnectedSpace S) (p : ℕ)
    {α : Type} {β : Type} {G : Graph α β} {H : Drawing S} {η : SpanEmbedding H G}
    {θ_star θ_span : ℕ}
    {T_star : Set (Hypergraph α β × Hypergraph α β)}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ}
    (hSpan : IsSigmaSpan G H η θ_star θ_span T_star T) (hMet : HasTangleMetric H θ_span T d)
    (horder : cliquePathThreshold hS hConn p ≤ θ_span)
    (hμ : p * (p - 1) / 2 = 0) : ControlsMinor G (completeGraph p) T_star := by
  have hempty : Fin (p * (p - 1) / 2) → False := by
    intro i
    have hi := i.isLt
    omega
  apply controlsMinor_of_separated_hPaths hS hConn p
    (P := fun i => (hempty i).elim) (s := fun i => (hempty i).elim)
    (t := fun i => (hempty i).elim) hSpan hMet horder
    (fun i => (hempty i).elim) (fun i => (hempty i).elim) (fun i => (hempty i).elim)
  rintro a (⟨i, _⟩ | ⟨i, _⟩) <;> exact (hempty i).elim
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set Graph GraphMinor.Surface GraphMinor.GM11 GraphMinor.GM14 GraphMinor.GM15

private theorem hair_cluster_count_arithmetic {μ τ' : ℕ} (hμ : 1 ≤ μ) (hτ : 2 ≤ τ') :
    2 * (μ - 1) * (μ * τ') + (μ - 1) * τ' < 2 * μ ^ 2 * τ' ^ 2 := by
  have hμsq : μ ≤ μ ^ 2 := by nlinarith
  have hτsq : 2 * τ' ≤ τ' ^ 2 := by nlinarith
  have hB := Nat.mul_le_mul_right τ' ((Nat.sub_le μ 1).trans hμsq)
  have hA := Nat.mul_le_mul_right (μ * τ') (Nat.sub_le μ 1)
  have hδ := Nat.mul_le_mul_left (2 * μ ^ 2) hτsq
  have hpos : 0 < μ ^ 2 * τ' := Nat.mul_pos (pow_pos (by omega) _) (by omega)
  nlinarith
theorem theorem_6_3_far_end_cluster
    {S : Type} [TopologicalSpace S] [T2Space S]
    (hS : IsClosedSurface S) (hConn : ConnectedSpace S)
    {α : Type} {β : Type} {G : Graph α β} {H : Drawing S} {η : SpanEmbedding H G}
    {p τ τ' χ δ θ_star θ_span θ σ ψ r : ℕ}
    {T_star : Set (Hypergraph α β × Hypergraph α β)}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ} {X : Set α} {Y : Set S}
    (hAnim : IsAnimal G T_star θ_star H η θ_span T d X Y χ δ θ σ)
    (F : HairFamily G H η d X Y θ)
    (hμ : 1 ≤ p * (p - 1) / 2)
    (hδ : δ = 2 * (p * (p - 1) / 2) ^ 2 * τ' ^ 2)
    (hr₀ : cliquePathThreshold hS hConn p ≤ r) (hr : 1 ≤ r) (hθ : 2 * r < θ)
    (hψ : 1 ≤ ψ) (hψθ : ψ ≤ θ) (hτσ : τ ≤ σ) (hττ' : τ ≤ τ') (hτ' : 2 ≤ τ')
    (hself : ∀ a ∈ H.V, d {a} {a} = 0)
    (hsymm : ∀ a ∈ H.V, ∀ b ∈ H.V, d {a} {b} = d {b} {a})
    (htri : ∀ a ∈ H.V, ∀ b ∈ H.V, ∀ c ∈ H.V,
      d {a} {c} ≤ d {a} {b} + d {b} {c})
    (hNoClique : ¬ ControlsMinor G (completeGraph p) T_star)
    (hNoHorn : ¬ HasHairlessAnimal S G T_star θ_star (χ + 1) ψ τ) :
    ∃ w ∈ H.V, ∃ Y₄ ⊆ Y, (p * (p - 1) / 2) * τ' ≤ Y₄.ncard ∧
      ∀ y ∈ Y₄, d {F.far y} {w} < r := by
  classical
  let μ := p * (p - 1) / 2
  have hSaved := hAnim
  obtain ⟨_, horder, hSpan, hMet, _, _, hYsub, hYcard, _, _, hsep⟩ := hAnim
  have hrθ : r ≤ θ := by omega
  have hYfin : Y.Finite := H.finite_V.subset hYsub
  have hsmall := theorem_6_3_active_bound hS hConn hSaved F (hr₀.trans hrθ)
    hψ hψθ hτσ hττ' hτ' hNoClique hNoHorn
  have hnum : 2 * (μ - 1) * (μ * τ') < (Y \ F.active).ncard := by
    have ha := hair_cluster_count_arithmetic hμ hτ'
    have hc := ncard_le_ncard_sdiff_add_ncard Y F.active
      (hYfin.subset (fun _ h => h.1))
    rw [hδ] at hYcard
    change F.active.ncard ≤ (μ - 1) * τ' at hsmall
    change 2 * (μ - 1) * (μ * τ') + (μ - 1) * τ' < 2 * μ ^ 2 * τ' ^ 2 at ha
    change Y.ncard = 2 * μ ^ 2 * τ' ^ 2 at hYcard
    omega
  rcases separated_pairs_or_far_end_cluster (hYfin.sdiff) (fun _ h => hYsub h.1)
      (fun y hy => F.far_mem y hy.1) hr hself hsymm htri
      (fun y hy z hz hyz => lt_of_lt_of_le hθ (hsep y hy.1 z hz.1 hyz)) hnum with
    ⟨f, hf, hcross⟩ | ⟨w, hw, Y₄, hY₄, hY₄card, hnear⟩
  · have hpairH : ∀ i, ∀ a ∈ ({f i, F.far (f i)} : Set S), a ∈ H.V := by
      intro i a ha
      rcases ha with rfl | ha
      · exact hYsub (hf i).1
      · exact (mem_singleton_iff.mp ha) ▸ F.far_mem (f i) (hf i).1
    have hcross_ne : ∀ i j, i ≠ j → ∀ a ∈ ({f i, F.far (f i)} : Set S),
        ∀ b ∈ ({f j, F.far (f j)} : Set S), a ≠ b := by
      intro i j hij a ha b hb heq
      have hd := hcross i j hij a ha b hb
      rw [heq, hself b (hpairH j b hb)] at hd
      omega
    have hPP : Pairwise (fun i j => Disjoint V(F.path (f i)) V(F.path (f j))) := by
      intro i j hij
      exact F.full_hairs_disjoint hYsub (hf i).1 (hf j).1 (f.injective.ne hij) (hf i).2
        (hcross_ne i j hij _ (mem_insert_of_mem _ (mem_singleton _)) _ (mem_insert _ _))
        (hcross_ne i j hij _ (mem_insert_of_mem _ (mem_singleton _)) _
          (mem_insert_of_mem _ (mem_singleton _)))
        (hcross_ne i j hij _ (mem_insert _ _) _ (mem_insert_of_mem _ (mem_singleton _)))
    have hsepR : ∀ a ∈ range f ∪ range (fun i => F.far (f i)),
        ∀ b ∈ range f ∪ range (fun i => F.far (f i)), a ≠ b → r ≤ d {a} {b} := by
      rintro a (⟨i, rfl⟩ | ⟨i, rfl⟩) b (⟨j, rfl⟩ | ⟨j, rfl⟩) hab
      · have hij : i ≠ j := fun h => hab (congrArg f h)
        exact hcross i j hij _ (mem_insert _ _) _ (mem_insert _ _)
      · by_cases hij : i = j
        · subst j
          exact hrθ.trans (F.dist (f i) (hf i).1)
        · exact hcross i j hij _ (mem_insert _ _) _ (mem_insert_of_mem _ (mem_singleton _))
      · by_cases hij : i = j
        · subst j
          rw [hsymm (F.far (f i)) (F.far_mem (f i) (hf i).1) (f i) (hYsub (hf i).1)]
          exact hrθ.trans (F.dist (f i) (hf i).1)
        · exact hcross i j hij _ (mem_insert_of_mem _ (mem_singleton _)) _ (mem_insert _ _)
      · have hij : i ≠ j := fun h => hab (congrArg (fun i => F.far (f i)) h)
        exact hcross i j hij _ (mem_insert_of_mem _ (mem_singleton _)) _
          (mem_insert_of_mem _ (mem_singleton _))
    apply False.elim
    apply hNoClique
    exact controlsMinor_of_separated_hPaths hS hConn p hSpan hMet
      (hr₀.trans (hrθ.trans horder))
      (fun i => ⟨hYsub (hf i).1, F.far_mem (f i) (hf i).1⟩)
      (fun i => F.is_hPath (f i) (hf i).1) hPP
      (fun a ha b hb hab => hr₀.trans (hsepR a ha b hb hab))
  · exact ⟨w, hw, Y₄, fun y hy => (hY₄ hy).1, hY₄card, hnear⟩
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set Graph GraphMinor.Surface GraphMinor.GM06 GraphMinor.GM09 GraphMinor.GM11
  GraphMinor.GM14 GraphMinor.GM15

variable {S : Type} [TopologicalSpace S] [T2Space S] {α : Type} {β : Type}
omit [T2Space S] in
private theorem span_image_connected {G : Graph α β} {H : Drawing S}
    (η : SpanEmbedding H G) (hH : H.IsConnected) : IsGraphConnected η.imageGraph := by
  constructor
  · obtain ⟨a, ha⟩ := hH.1
    exact ⟨η.vMap a, η.bijOn_v.mapsTo ha⟩
  · intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := η.bijOn_v.surjOn hx
    obtain ⟨b, hb, rfl⟩ := η.bijOn_v.surjOn hy
    obtain ⟨W⟩ := hH.2 a ha b hb
    exact ⟨mapSpanWalk η W⟩
private theorem disjoint_edges_of_disjoint_vertices {G C H : Graph α β}
    (hCG : C ≤ G) (hHG : H ≤ G) (hd : Disjoint V(C) V(H)) : Disjoint E(C) E(H) := by
  apply Set.disjoint_left.mpr
  intro e heC heH
  obtain ⟨a, b, he⟩ := C.exists_isLink_of_mem_edgeSet heC
  have heH' := (hHG.isLink_iff heH).mpr (he.mono hCG)
  exact (Set.disjoint_left.mp hd) he.left_mem heH'.left_mem
theorem cleared_image_vertex_not_mem
    {G : Graph α β} {H : Drawing S} (η : SpanEmbedding H G) {Λ : Set S}
    (hΛ : IsOpen Λ) {y : S} (hy : y ∈ H.V) (hyΛ : y ∈ Λ) :
    η.vMap y ∉ V((restrictCleared η Λ).imageGraph) := by
  intro hyIm
  obtain ⟨z, hz, heq⟩ := (restrictCleared η Λ).bijOn_v.surjOn hyIm
  have hz' : z ∈ H.V ∧ z ∈ univ \ Λ :=
    (mem_interSet_V_iff (Γ := H) (by simpa only [← compl_eq_univ_sdiff] using hΛ.isClosed_compl)).mp hz
  have hzy : z = y := η.bijOn_v.injOn hz'.1 hy heq
  exact hz'.2.2 (hzy.symm ▸ hyΛ)
theorem exists_connected_cleared_hair_graph
    (hS : IsClosedSurface S) [ConnectedSpace S]
    {G : Graph α β} {H : Drawing S} {η : SpanEmbedding H G}
    {d : Set S → Set S → ℕ} {X : Set α} {Y Y₄ : Set S} {θ lam : ℕ}
    (F : HairFamily G H η d X Y θ) (hY : Y ⊆ H.V)
    (hX : X ⊆ V(G) \ V(η.imageGraph))
    (hH : (PaintingOrDrawing.drawing H).IsTwoCell)
    {z Λ₁ Λ : Set S} (hZone : IsLambdaZoneAround H d lam z Λ₁)
    (hΛ : IsOpen Λ) (hnest : closure Λ₁ ⊆ Λ) (hY₄ : Y₄ ⊆ Y)
    (hfar : ∀ y ∈ Y₄, F.far y ∈ closure Λ₁)
    (hnear : ∀ y ∈ Y₄, y ∉ Λ) :
    ∃ K : Graph α β, K ≤ G ∧ IsGraphConnected K ∧ Disjoint X V(K) ∧
      Disjoint E(K) E((restrictCleared η Λ).imageGraph) ∧
      V(K) ∩ V((restrictCleared η Λ).imageGraph) = (restrictCleared η Λ).vMap '' Y₄ ∧
      ∀ x ∈ V((restrictCleared η Λ).imageGraph), {y | K.Adj x y}.Subsingleton := by
  classical
  let D := H.interSet (closure Λ₁)
  let ηD := restrictSpan η (H.V ∩ closure Λ₁) {e | e ∈ H.E ∧ e ⊆ closure Λ₁}
  let C := ηD.imageGraph
  let η' := restrictCleared η Λ
  let paths : Y₄ → Graph α β := fun y => F.path y.val
  let K := subgraphSUnion G ({C} ∪ range paths)
  have hC : IsGraphConnected C := span_image_connected ηD (zone_interSet_connected hS hH hZone)
  have hCG : C ≤ G := ηD.imageGraph_le
  have hCold : C ≤ η.imageGraph := by
    apply Graph.restrict_le.trans
    apply Graph.induce_le
    rintro x ⟨y, hy, rfl⟩
    exact η.bijOn_v.mapsTo (H.spanV_subset _ _ hy)
  have hCΛ : ∀ x ∈ V(C), ∃ y ∈ H.V, y ∈ Λ ∧ η.vMap y = x := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := ηD.bijOn_v.surjOn hx
    have hyH := (Drawing.span_isSubdrawing H _ _).1 hy
    have hycl : y ∈ closure Λ₁ := interSet_U_subset isClosed_closure (D.V_subset_U hy)
    exact ⟨y, hyH, hnest hycl, rfl⟩
  have hCdisj : Disjoint V(C) V(η'.imageGraph) := by
    apply Set.disjoint_left.mpr
    intro x hxC hx'
    obtain ⟨y, hy, hyΛ, rfl⟩ := hCΛ x hxC
    exact cleared_image_vertex_not_mem η hΛ hy hyΛ hx'
  have hfarC : ∀ y ∈ Y₄, η.vMap (F.far y) ∈ V(C) := by
    intro y hy
    apply ηD.bijOn_v.mapsTo
    exact Or.inl ⟨⟨F.far_mem y (hY₄ hy), hfar y hy⟩, F.far_mem y (hY₄ hy)⟩
  have hPG : ∀ y : Y₄, paths y ≤ G := fun y => (F.is_hPath y.val (hY₄ y.property)).2.1.le
  have hKG : K ≤ G := subgraphSUnion_le (by
    rintro R (hR | ⟨y, rfl⟩)
    · exact (mem_singleton_iff.mp hR) ▸ hCG
    · exact hPG y)
  have hConn : IsGraphConnected K := connected_union_of_core hCG hC hPG
    (fun y => graphPath_isGraphConnected (F.is_hPath y.val (hY₄ y.property)).2.1)
    (fun y => ⟨η.vMap (F.far y.val), hfarC y.val y.property,
      (F.is_hPath y.val (hY₄ y.property)).2.1.right_mem⟩)
  have hfamily : ∀ R ∈ ({C} : Set (Graph α β)) ∪ range paths, R ≤ G := by
    rintro R (hR | ⟨y, rfl⟩)
    · exact (mem_singleton_iff.mp hR) ▸ hCG
    · exact hPG y
  have hPinter : ∀ y : Y₄, V(paths y) ∩ V(η'.imageGraph) = {η.vMap y.val} := by
    intro y
    apply Set.Subset.antisymm
    · rintro x ⟨hxP, hxH'⟩
      have hxH := (restrictCleared_imageGraph_le η Λ).vertexSet_mono hxH'
      have hx : x ∈ ({η.vMap y.val, η.vMap (F.far y.val)} : Set α) :=
        (F.is_hPath y.val (hY₄ y.property)).2.2.2.2.2.1 ▸ ⟨hxP, hxH⟩
      rcases hx with hx | hx
      · exact hx
      · have heq := mem_singleton_iff.mp hx
        have hfarNot := cleared_image_vertex_not_mem η hΛ (F.far_mem y.val (hY₄ y.property))
          (hnest (hfar y.val y.property))
        exact False.elim (hfarNot (heq ▸ hxH'))
    · rintro x rfl
      exact ⟨(F.is_hPath y.val (hY₄ y.property)).2.1.left_mem,
        η'.bijOn_v.mapsTo (mem_clearedSubdrawing_V (hY (hY₄ y.property)) (hnear y.val y.property))⟩
  have hinter : V(K) ∩ V(η'.imageGraph) = η'.vMap '' Y₄ := by
    apply Set.Subset.antisymm
    · rintro x ⟨hxK, hxH'⟩
      obtain ⟨R, hR, hxR⟩ := mem_iUnion₂.mp hxK
      rcases hR with hR | ⟨y, rfl⟩
      · have hRC := mem_singleton_iff.mp hR
        exact False.elim ((Set.disjoint_left.mp hCdisj) (hRC ▸ hxR) hxH')
      · have hxy := mem_singleton_iff.mp ((hPinter y).subset ⟨hxR, hxH'⟩)
        exact ⟨y.val, y.property, hxy.symm⟩
    · rintro x ⟨y, hy, rfl⟩
      have hPnear : η.vMap y ∈ V(paths ⟨y, hy⟩) := (F.is_hPath y (hY₄ hy)).2.1.left_mem
      exact ⟨(le_subgraphSUnion hfamily (Or.inr ⟨⟨y, hy⟩, rfl⟩)).vertexSet_mono hPnear,
        η'.bijOn_v.mapsTo (mem_clearedSubdrawing_V (hY (hY₄ hy)) (hnear y hy))⟩
  refine ⟨K, hKG, hConn, ?_, ?_, hinter, ?_⟩
  · apply Set.disjoint_left.mpr
    intro x hxX hxK
    obtain ⟨R, hR, hxR⟩ := mem_iUnion₂.mp hxK
    rcases hR with hR | ⟨y, rfl⟩
    · have hRC := mem_singleton_iff.mp hR
      exact (hX hxX).2 (hCold.vertexSet_mono (hRC ▸ hxR))
    · exact (Set.disjoint_left.mp (F.avoids_horns y.val (hY₄ y.property))) hxX hxR
  · apply Set.disjoint_left.mpr
    intro e heK heH'
    rw [edgeSet_subgraphSUnion hfamily] at heK
    obtain ⟨R, hR, heR⟩ := mem_iUnion₂.mp heK
    rcases hR with hR | ⟨y, rfl⟩
    · have hRC := mem_singleton_iff.mp hR
      exact (Set.disjoint_left.mp (disjoint_edges_of_disjoint_vertices hCG η'.imageGraph_le hCdisj))
        (hRC ▸ heR) heH'
    · exact (Set.disjoint_left.mp (F.is_hPath y.val (hY₄ y.property)).2.2.2.2.2.2) heR
        ((restrictCleared_imageGraph_le η Λ).edgeSet_mono heH')
  · intro x hxH'
    have hleaf : {z | (subgraphSUnion G (range paths)).Adj x z}.Subsingleton := by
      apply hair_union_old_neighbors_subsingleton
        (P := paths) (a := fun y : Y₄ => η.vMap y.val)
        (b := fun y : Y₄ => η.vMap (F.far y.val))
        (fun y => (F.is_hPath y.val (hY₄ y.property)).2.1)
        (fun _ => le_rfl) hPinter ?_ hxH'
      intro y z heq
      exact Subtype.ext (η.bijOn_v.injOn (hY (hY₄ y.property)) (hY (hY₄ z.property)) heq)
    have hsub : {z | K.Adj x z} ⊆ {z | (subgraphSUnion G (range paths)).Adj x z} := by
      intro z hz
      obtain ⟨R, hR, hAdj⟩ := (subgraphSUnion_adj_iff hfamily).mp hz
      rcases hR with hR | hR
      · have hRC := mem_singleton_iff.mp hR
        obtain ⟨e, he⟩ := hAdj
        exact False.elim ((Set.disjoint_left.mp hCdisj) (hRC ▸ he.left_mem) hxH')
      · apply (subgraphSUnion_adj_iff (fun R hR => hfamily R (Or.inr hR))).mpr
        exact ⟨R, hR, hAdj⟩
    intro a ha b hb
    exact hleaf (hsub ha) (hsub hb)
end GraphMinor.GM16
end
section
namespace GraphMinor.GM16
open Set Graph GraphMinor.Surface GraphMinor.GM06 GraphMinor.GM09 GraphMinor.GM11
  GraphMinor.GM14 GraphMinor.GM15

theorem theorem_6_3_proof
     : GM16Theorem63Statement := by
  classical
  intro S _ _ hS hConn p τ χ ψ hψ
  let : ConnectedSpace S := hConn
  let μ := p * (p - 1) / 2
  let τ' := max τ 2
  let r := max ψ (max 3 (cliquePathThreshold hS hConn p))
  let θ := 5 * r + 34
  let δ := 2 * μ ^ 2 * τ' ^ 2
  have hψr : ψ ≤ r := le_max_left _ _
  have h3r : 3 ≤ r := (le_max_left _ _).trans (le_max_right _ _)
  have hr₀ : cliquePathThreshold hS hConn p ≤ r :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hττ' : τ ≤ τ' := le_max_left _ _
  have hτ' : 2 ≤ τ' := le_max_right _ _
  have hrθ : r ≤ θ := by dsimp only [θ]; omega
  refine ⟨δ, θ, by dsimp only [θ]; omega, ?_⟩
  intro α β G θ_star T_star hT hAnimal
  by_cases hClique : ControlsMinor G (completeGraph p) T_star
  · exact Or.inr hClique
  by_cases hNew : HasHairlessAnimal S G T_star θ_star (χ + 1) ψ τ
  · exact Or.inl hNew
  apply False.elim
  obtain ⟨H, η, θ_span, T₀, d₀, X, Y, hAnim₀⟩ := hAnimal
  let T := GM10.truncation T₀ θ
  let d : Set S → Set S → ℕ := fun a b => min (d₀ a b) θ
  have hAnim : IsAnimal G T_star θ_star H η θ T d X Y χ δ θ (τ + 1) :=
    theorem_8_3_claim_1 hAnim₀
  have hSaved := hAnim
  obtain ⟨_, _, hSpan, hMet, hXsub, hXcard, hYsub, _, hHorns, _, hSep⟩ := hAnim
  by_cases hμzero : μ = 0
  · exact hClique (controlsMinor_of_zero_pairs hS hConn p hSpan hMet (hr₀.trans hrθ) hμzero)
  have hμ : 1 ≤ μ := by omega
  obtain ⟨F⟩ := hSaved.exists_hairFamily
  obtain ⟨_, hself, _, hsymm, htri, _⟩ := PointInput.facts91 H θ T d hS hConn hMet
  have hselfV : ∀ a ∈ H.V, d {a} {a} = 0 := fun a ha =>
    hself {a} (singleton_mem_A_of_mem_V ha)
  have hsymV : ∀ a ∈ H.V, ∀ b ∈ H.V, d {a} {b} = d {b} {a} := fun a ha b hb =>
    hsymm {a} (singleton_mem_A_of_mem_V ha) {b} (singleton_mem_A_of_mem_V hb)
  have htriV : ∀ a ∈ H.V, ∀ b ∈ H.V, ∀ c ∈ H.V,
      d {a} {c} ≤ d {a} {b} + d {b} {c} := fun a ha b hb c hc =>
    htri {a} (singleton_mem_A_of_mem_V ha) {b} (singleton_mem_A_of_mem_V hb)
      {c} (singleton_mem_A_of_mem_V hc)
  obtain ⟨w, hw, Y₄, hY₄, hY₄card, hnearFar⟩ := theorem_6_3_far_end_cluster hS hConn
    hSaved F hμ rfl hr₀ (by omega) (by dsimp only [θ]; omega)
    hψ (hψr.trans hrθ) (Nat.le_succ τ) hττ' hτ' hselfV hsymV htriV hClique hNew
  have hwA := singleton_mem_A_of_mem_V hw
  obtain ⟨Λ₁, hZone₁, hcontain₁⟩ := PointInput.broad H θ r T d {w} hS hConn hMet hwA
    (by omega) (by dsimp only [θ]; omega)
  obtain ⟨Λ, hZone, hRigid, hcontain⟩ := PointInput.rigid H θ (r + 3) T d {w} hS hConn hSpan.isRigid hMet hwA
    (by omega) (by dsimp only [θ]; omega)
  change IsLambdaZoneAround H d (r + 8) {w} Λ at hZone
  have hnest : closure Λ₁ ⊆ Λ := zone_closure_subset_of_atom_neighborhood hZone₁
    (by intro a ha hd; exact hcontain a ha hd)
  have hfarΛ₁ : ∀ y ∈ Y₄, F.far y ∈ closure Λ₁ := by
    intro y hy
    have hfarH := F.far_mem y (hY₄ hy)
    have hd : d {w} {F.far y} < r := by
      rw [hsymV w hw (F.far y) hfarH]
      exact hnearFar y hy
    exact subset_closure (hcontain₁ {F.far y} (singleton_mem_A_of_mem_V hfarH) hd (mem_singleton _))
  have hnearOut : ∀ y ∈ Y₄, y ∉ Λ := by
    intro y hy hyΛ
    have hyH := hYsub (hY₄ hy)
    have hfarH := F.far_mem y (hY₄ hy)
    have hbound := hZone.dist_le {y} (singleton_mem_A_of_mem_V hyH)
      (singleton_subset_iff.mpr (subset_closure hyΛ))
    have htri' := htriV y hyH w hw (F.far y) hfarH
    rw [hsymV y hyH w hw, hsymV w hw (F.far y) hfarH] at htri'
    have hfar := F.dist y (hY₄ hy)
    have hnear := hnearFar y hy
    change 5 * r + 34 ≤ d {y} {F.far y} at hfar
    omega
  let H' := clearedSubdrawing H Λ
  let η' := restrictCleared η Λ
  obtain ⟨T', d', hClear, _⟩ := GraphMinor.GM14.theorem_3_2_proof hS hConn
    (by dsimp only [θ]; omega : 4 * (r + 8) + 3 ≤ θ) hMet hZone
  have horder : θ - 4 * (r + 8) - 2 = r := by dsimp only [θ]; omega
  have hSpan' : IsSigmaSpan G H' η' θ_star r T_star T' := by
    simpa only [horder] using IsSigmaSpan.clear hSpan hClear hRigid
  have hMet' : HasTangleMetric H' r T' d' := by
    simpa only [horder] using hClear.hasMetric
  have hY₄new : ∀ y ∈ Y₄, y ∈ H'.V := fun y hy =>
    mem_clearedSubdrawing_V (hYsub (hY₄ hy)) (hnearOut y hy)
  have hSep' : ∀ y ∈ Y₄, ∀ z ∈ Y₄, y ≠ z → r ≤ d' {y} {z} := by
    intro y hy z hz hyz
    have hdist := hSep y (hY₄ hy) z (hY₄ hz) hyz
    have hbound := (hClear.dist_bounds {y} (singleton_mem_A_of_mem_V (hYsub (hY₄ hy)))
      {z} (singleton_mem_A_of_mem_V (hYsub (hY₄ hz)))
      {y} (singleton_mem_A_of_mem_V (hY₄new y hy))
      {z} (singleton_mem_A_of_mem_V (hY₄new z hz)) Subset.rfl Subset.rfl).1
    change 5 * r + 34 ≤ d {y} {z} at hdist
    omega
  have hXnew : X ⊆ V(G) \ V(η'.imageGraph) := by
    intro x hx
    exact ⟨(hXsub hx).1, fun hx' => (hXsub hx).2
      ((restrictCleared_imageGraph_le η Λ).vertexSet_mono hx')⟩
  have hOldHorns : ∀ x ∈ X, ∃ (P : Fin τ → Graph α β) (ends : Fin τ → S),
      IsHorn G H' η' d' x r τ P ends := by
    intro x hx
    obtain ⟨P, ends, hHorn⟩ := hHorns x hx
    have h62 := theorem_6_2_proof hS hConn G θ_star θ (r + 8) τ T_star H η T T' d d' Λ x P ends
      hSpan hMet (by omega) (by dsimp only [θ]; omega)
      ⟨{w}, hwA, hZone⟩ hRigid hClear hHorn
    simpa only [horder] using h62
  have hBase : IsAnimal G T_star θ_star H' η' r T' d' X ∅ χ 0 r τ :=
    ⟨by omega, le_rfl, hSpan', hMet', hXnew, hXcard, empty_subset _, ncard_empty S,
      hOldHorns, fun _ h => False.elim h, fun _ h => False.elim h⟩
  obtain ⟨K, hKG, hConnK, hXK, hKH, hInter, hLeaf⟩ := exists_connected_cleared_hair_graph
    hS F hYsub hXsub hMet.1.1 hZone₁ hZone.isOpenDisc.1 hnest hY₄ hfarΛ₁ hnearOut
  let A := η'.vMap '' Y₄
  have hAK : A ⊆ V(K) := by
    intro x hx
    have hx' : x ∈ V(K) ∩ V(η'.imageGraph) := hInter.symm ▸ hx
    exact hx'.1
  have hAH : A ⊆ V(η'.imageGraph) := by
    rintro x ⟨y, hy, rfl⟩
    exact η'.bijOn_v.mapsTo (hY₄new y hy)
  have hAcard : A.ncard = Y₄.ncard := (η'.bijOn_v.injOn.mono hY₄new).ncard_image
  have hμτ : 2 ≤ μ * τ' := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul hμ hτ'
  change μ * τ' ≤ Y₄.ncard at hY₄card
  have hA2 : 1 < A.ncard := by omega
  have hcompA : ∀ a ∈ A, ∃ b ∈ A, b ≠ a ∧ Relation.ReflTransGen K.Adj a b := by
    intro a ha
    obtain ⟨b, hb, hba⟩ := exists_ne_of_one_lt_ncard hA2 a
    obtain ⟨W⟩ := hConnK.2 a (hAK ha) b (hAK hb)
    exact ⟨b, hb, hba, graphWalk_adj_reachable W⟩
  have hcountA : τ' * (μ - 1) < A.ncard := by
    have hpred : μ - 1 + 1 = μ := by omega
    have hsum : τ' * (μ - 1) + τ' = μ * τ' := by
      calc
        τ' * (μ - 1) + τ' = (μ - 1 + 1) * τ' := by ring
        _ = μ * τ' := by rw [hpred]
    have hstrict : τ' * (μ - 1) < μ * τ' := by omega
    omega
  have hKV := hT.finite_V.subset hKG.vertexSet_mono
  have hKE := hT.finite_E.subset hKG.edgeSet_mono
  rcases theorem_5_3_proof K A μ τ' hKV hKE hAK hcompA hcountA with
    ⟨P, a, b, hPP, hP⟩ | ⟨x, P, b, hxK, hinter, hP⟩
  · apply hClique
    apply (cliquePathThreshold_spec hS hConn p).2 G K θ_star r T_star H' η' T' d' Y₄
      P a b hSpan' hMet' hr₀ hY₄new
      (fun y hy z hz hyz => hr₀.trans (hSep' y hy z hz hyz)) hKG hKH hInter.subset
    · intro i
      obtain ⟨ha, hb, hab, hp, _⟩ := hP i
      exact ⟨hAH ha, hAH hb, hab, hp⟩
    · exact hPP
  · have hxH : x ∉ V(η'.imageGraph) := by
      intro hxH
      have hl := hLeaf x hxH
      have hc : {z | K.Adj x z}.ncard ≤ 1 :=
        (ncard_le_one hl.finite).mpr (fun _ ha _ hb => hl ha hb)
      have hf := fan_card_le_neighbors_ncard hKV
        (fun i => ⟨(hP i).2.1, (hP i).2.2.1⟩)
        (fun i j hij => (hinter i j hij).1.subset)
      omega
    obtain ⟨R, ends, hHorn⟩ := horn_of_fan_in_subgraph hKG hxK hxH hInter.subset hY₄new
      (fun y hy z hz hyz => hψr.trans (hSep' y hy z hz hyz))
      (fun i => ⟨hAH (hP i).1, (hP i).2.2.1⟩) hinter
    have hxX : x ∉ X := fun hxX => (Set.disjoint_left.mp hXK) hxX hxK
    exact hNew (hBase.add_horn hψ hψr le_rfl hxX ⟨_, _, hHorn.mono le_rfl hττ'⟩)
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
open GraphMinor.GM09 GraphMinor.GM14 GraphMinor.GM15 GraphMinor.GM16 Graph Function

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

end Maps
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1 GraphMinor.GM12
theorem readLinks (n : ℕ) : (allLinks n).choose = GraphMinor.GM16.completeGraph n :=
  Graph.ext (allLinks n).choose_spec.1 (allLinks n).choose_spec.2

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

open GraphMinor.GM12 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1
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

open GraphMinor.GM12
section Clear
variable {S : Type} [TopologicalSpace S] [T2Space S]

theorem readCellular (H : Drawing S) :
    (isCellular S).choose H.U ↔ (PaintingOrDrawing.drawing H).IsTwoCell :=
  (isCellular S).choose_spec _

end Clear
section
variable {S : Type} [TopologicalSpace S] [T2Space S]

theorem readSubChart (H : Drawing S) (D : Set S) :
    (subChart S).choose H.U H.V D = ((H.interSet D).U,(H.interSet D).V) := by
  rw [(subChart S).choose_spec,cellsOn_eq]
  rfl

end
open GraphMinor.Hypergraph in
theorem readInducedSides {S : Type} [TopologicalSpace S] [T2Space S] (H : Drawing S)
    (T W : Set (Hypergraph S (Set S) × Hypergraph S (Set S))) (n : ℕ) :
    (inducedSides S).choose H.U H.V (pairCode _ _ T) (pairCode _ _ W) n ↔
      ∀ A B : Hypergraph S (Set S), (A,B) ∈ T → separationOrder A B < n →
        (A ∩ H.toHypergraph,B ∩ H.toHypergraph) ∈ W := by
  let c := incidCode S (Set S)
  rw [(inducedSides S).choose_spec,cellsOn_eq]
  constructor
  · intro h A B a b
    obtain ⟨X,Y,i,j,w⟩ := h (c A) (c B) a b
    have u : X = c (A ∩ H.toHypergraph) := Subtype.ext i
    have v : Y = c (B ∩ H.toHypergraph) := Subtype.ext j
    subst X Y
    exact w
  · intro h trim A B a b
    exact ⟨c (c.symm A ∩ H.toHypergraph),c (c.symm B ∩ H.toHypergraph),rfl,rfl,h (c.symm A) (c.symm B) a b⟩

set_option maxHeartbeats 3600000 in
theorem readTrim : clearedDistance.choose ↔ GraphMinor.GM14.GM12Theorem710Statement := by
  rw [clearedDistance.choose_spec]
  constructor
  · intro h S top t1 hs hc H G n k T d z hn hm hz hg hq hw hu
    have : T2Space S := hs.2.1
    have t := h S ((readSealed S).mpr hs) hc H.U H.V G.U G.V n k (pairCode _ _ T) d z
      ((readDrawing _ _).mpr ⟨H,rfl,rfl⟩) ((readDrawing _ _).mpr ⟨G,rfl,rfl⟩) hn
      ((readTangleDistances H n T d).mpr hm)
    simp only [readAtoms,cellsOn_eq,readCellular] at t
    obtain ⟨W,f,⟨a,b,c⟩,w⟩ := t hz hg hq hw hu
    obtain ⟨W,rfl⟩ := (pairCode S (Set S)).surjective W
    refine ⟨W,f,⟨(readTangleDistances G _ W f).mp a,(readInducedSides G T W _).mp b,c⟩,?_⟩
    intro P g hp hq
    exact (pairCode S (Set S)).injective (w (pairCode _ _ P) g ((readTangleDistances G _ P g).mpr hp) hq)
  · intro h S top t2 R E hs hc U V X Y n k T d z A B l u x hn hm
    obtain ⟨H,rfl,rfl⟩ := (readDrawing _ _).mp u
    obtain ⟨G,rfl,rfl⟩ := (readDrawing _ _).mp x
    obtain ⟨T,rfl⟩ := (pairCode S (Set S)).surjective T
    dsimp only [A,B,E]
    simp only [readAtoms,cellsOn_eq,readCellular]
    intro hz hg hq hw hu
    obtain ⟨W,f,⟨a,b,c⟩,w⟩ := h S ((readSealed S).mp hs) hc H G n k T d z hn
      ((readTangleDistances H n T d).mp hm) hz hg hq hw hu
    refine ⟨pairCode _ _ W,f,⟨(readTangleDistances G _ W f).mpr a,(readInducedSides G T W _).mpr b,c⟩,?_⟩
    intro P g hp hq
    obtain ⟨P,rfl⟩ := (pairCode S (Set S)).surjective P
    exact congrArg (pairCode S (Set S)) (w P g ((readTangleDistances G _ P g).mp hp) hq)
theorem readZone {S : Type} [TopologicalSpace S] [T2Space S]
    (H : Drawing S) (d : Set S → Set S → ℕ) (l : ℕ) (z D : Set S) :
    (zoneAround S).choose H.U H.V d l z D ↔ IsLambdaZoneAround H d l z D := by
  rw [(zoneAround S).choose_spec]
  simp only [readAtoms,cellsOn_eq]
  constructor <;> rintro ⟨a,b,c,e,f,g,h,i⟩ <;> exact ⟨a,b,c,e,f,g,h,i⟩

set_option maxHeartbeats 1200000 in
theorem readBroad : broadZone.choose ↔ GraphMinor.GM16.GM14Theorem92Statement := by
  rw [broadZone.choose_spec]
  constructor
  · intro h S top t2 H n k T d z hs hc
    have t := h S H.U H.V n k (pairCode _ _ T) d z ((readDrawing _ _).mpr ⟨H,rfl,rfl⟩) ((readSealed S).mpr hs) hc
    simp only [readTangleDistances,readAtoms,readZone] at t
    exact t
  · intro h S top t2 R U V n k T d z u hs hc
    obtain ⟨H,rfl,rfl⟩ := (readDrawing _ _).mp u
    obtain ⟨T,rfl⟩ := (pairCode S (Set S)).surjective T
    simp only [readTangleDistances,readAtoms,readZone]
    exact h H n k T d z ((readSealed S).mp hs) hc

set_option maxHeartbeats 1600000 in
theorem readRigidZone : rigidZone.choose ↔ GraphMinor.GM16.GM14Theorem93Statement := by
  rw [rigidZone.choose_spec]
  constructor
  · intro h S top t2 H n k T d z hs hc
    have t := h S H.U H.V n k (pairCode _ _ T) d z ((readDrawing _ _).mpr ⟨H,rfl,rfl⟩) ((readSealed S).mpr hs) hc
    simp only [readTangleDistances,readRigid,readSubChart,readAtoms,readZone] at t
    exact t
  · intro h S top t2 R U V n k T d z u hs hc
    obtain ⟨H,rfl,rfl⟩ := (readDrawing _ _).mp u
    obtain ⟨T,rfl⟩ := (pairCode S (Set S)).surjective T
    simp only [readTangleDistances,readRigid,readSubChart,readAtoms,readZone]
    exact h H n k T d z ((readSealed S).mp hs) hc


end

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro he hs
  letI : SurfaceFacts := readSurface hs
  letI : BoundaryInput := ⟨OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.boundaryDiscs.choose_spec.mp he⟩
  intro hm hw ht hb hr
  letI : PointInput := ⟨readFacts.mp hm,readTrim.mp ht,readWide.mp hw,readBroad.mp hb,readRigidZone.mp hr⟩
  exact readHorn.mpr GraphMinor.GM16.theorem_6_3_proof
