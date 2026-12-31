import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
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
import Mathlib.Data.Finset.Max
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
end GM10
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
def IsLine {S : Type} [TopologicalSpace S] (L : Set S) : Prop :=
  Nonempty (unitInterval ≃ₜ L)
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
def VertexIncident (Γ : Drawing S) (v : S) (x : Set S) : Prop :=
  v ∈ Γ.V ∧ (x ∈ Γ.E ∨ x ∈ Γ.R) ∧ v ∈ closure x
def EdgeRegionIncident (Γ : Drawing S) (e r : Set S) : Prop :=
  e ∈ Γ.E ∧ r ∈ Γ.R ∧ (e ∩ closure r).Nonempty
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
def SphereDiscStatement : Prop :=
  ∀ (S : Type) [TopologicalSpace S], IsSphere S → ∀ F : Set S, IsOArc F →
    ∃ Δ₁ Δ₂ : Set S, Δ₁ ≠ Δ₂ ∧ IsClosedDisc Δ₁ ∧ IsClosedDisc Δ₂ ∧
      discBd Δ₁ = F ∧ discBd Δ₂ = F ∧ Δ₁ ∪ Δ₂ = univ ∧ Δ₁ ∩ Δ₂ = F ∧
      componentsIn (univ \ F) = {Δ₁ \ F, Δ₂ \ F} ∧
      ∀ Δ : Set S, IsClosedDisc Δ → discBd Δ = F → Δ = Δ₁ ∨ Δ = Δ₂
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
def IsCutting {S' S : Type} [TopologicalSpace S'] [TopologicalSpace S]
    (ψ : S' → S) (F : Set S) : Prop :=
  Continuous ψ ∧ Function.Surjective ψ ∧ InjOn ψ (ψ ⁻¹' Fᶜ) ∧
    (∀ x ∈ F, (ψ ⁻¹' {x}).ncard = 2) ∧ ψ ⁻¹' F ⊆ bd S'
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
namespace GraphMinor.Surface
variable {S S' : Type} [TopologicalSpace S] [TopologicalSpace S']
def LiftPair (ψ : S' → S) (Z : Set S) (u v : S) (X Y : Set S') : Prop :=
  ∃ x0 x1 y0 y1, IsLineWithEnds X x0 x1 ∧ IsLineWithEnds Y y0 y1 ∧ Disjoint X Y ∧ X ∪ Y = ψ ⁻¹' Z ∧ BijOn ψ X Z ∧
    BijOn ψ Y Z ∧ ψ x0 = u ∧ ψ y0 = u ∧ ψ x1 = v ∧ ψ y1 = v
end GraphMinor.Surface
class SurfaceFacts : Prop where
  closure_disc : ∀ {S : Type} [TopologicalSpace S] [ConnectedSpace S] (hS : IsSurface S) {Λ : Set S} (hΛ : IsOpenDisc Λ) (hbd : Disjoint (closure Λ) (bd S))
      (hF : IsOArc (closure Λ \ Λ)) (hout : ∀ x ∈ closure Λ \ Λ, x ∈ closure (closure Λ)ᶜ),
      IsClosedDisc (closure Λ) ∧ discBd (closure Λ) = closure Λ \ Λ
  exists_cut_loop : ∀ {S₁ : Type} [TopologicalSpace S₁] [T2Space S₁] (hS : IsSurface S₁) [ConnectedSpace S₁] {F : Set S₁} (hO : IsOArc F) (hd : Disjoint F (bd S₁)),
      ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (ψ : Y → S₁), IsSurface Y ∧ IsCutting ψ F ∧
        ((∃ X X', Disjoint X X' ∧ X ∪ X' = ψ ⁻¹' F ∧ IsOArc X ∧ IsOArc X' ∧ BijOn ψ X F ∧ BijOn ψ X' F) ∨ IsOArc (ψ ⁻¹' F)) ∧
        ∃ Z₁ Z₂ u c X₁ Y₁ X₂ Y₂, LiftPair ψ Z₁ u c X₁ Y₁ ∧ LiftPair ψ Z₂ c u X₂ Y₂ ∧ Z₁ ∩ Z₂ = {u, c} ∧ Z₁ ∪ Z₂ = F ∧ u ≠ c ∧
          (ψ ⁻¹' {u}).encard ≤ 2 ∧ (ψ ⁻¹' {c}).encard ≤ 2
  exists_bdMatch_closedInner : ∀ {F F' : Set ℂ} (hF : Nonempty (Circle ≃ₜ F))
      (hF' : Nonempty (Circle ≃ₜ F')) {h₀ k₀ : ℂ → ℂ} (m : BdMatch F F' h₀ k₀),
      ∃ ψ χ : ℂ → ℂ, BdMatch (closedInner F) (closedInner F') ψ χ ∧ EqOn ψ h₀ F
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
  exact ⟨f1,f9,f13,f16,f17,f20⟩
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
theorem _root_.GraphMinor.Hypergraph.IsSeparation.union_inter {G A B A' B' : Hypergraph α β}
    (h : G.IsSeparation A B) (h' : G.IsSeparation A' B') :
    G.IsSeparation (A ∪ A') (B ∩ B') := by
  have h1 : A ∪ A' ≤ G := union_le h.left_le h'.left_le
  have h2 : B ∩ B' ≤ G := inter_le h.right_le h'.right_le
  rw [isSeparation_iff_of_le h1 h2]
  refine ⟨?_, ?_, ?_⟩
  · ext v
    simp only [union_vertexSet, inter_vertexSet, Set.mem_union, Set.mem_inter_iff]
    constructor
    · rintro ((hv | hv) | ⟨hv, _⟩)
      · exact h.left_le.vertexSet_subset hv
      · exact h'.left_le.vertexSet_subset hv
      · exact h.right_le.vertexSet_subset hv
    · intro hv
      have hv1 : v ∈ A.vertexSet ∪ B.vertexSet := by rwa [h.vertexSet_union]
      have hv2 : v ∈ A'.vertexSet ∪ B'.vertexSet := by rwa [h'.vertexSet_union]
      rcases hv1 with hvA | hvB <;> rcases hv2 with hvA' | hvB' <;> tauto
  · ext e
    simp only [union_edgeSet, inter_edgeSet, Set.mem_union, Set.mem_inter_iff]
    constructor
    · rintro ((he | he) | ⟨he, _⟩)
      · exact h.left_le.edgeSet_subset he
      · exact h'.left_le.edgeSet_subset he
      · exact h.right_le.edgeSet_subset he
    · intro he
      have he1 : e ∈ A.edgeSet ∪ B.edgeSet := by rwa [h.edgeSet_union]
      have he2 : e ∈ A'.edgeSet ∪ B'.edgeSet := by rwa [h'.edgeSet_union]
      rcases he1 with heA | heB <;> rcases he2 with heA' | heB' <;> tauto
  · ext e
    change e ∈ (A.edgeSet ∪ A'.edgeSet) ∩ (B.edgeSet ∩ B'.edgeSet) ↔ e ∈ (∅ : Set β)
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_empty_iff_false, iff_false]
    rintro ⟨he | he, heB, heB'⟩
    · exact h.notMem_edgeSet_right he heB
    · exact h'.notMem_edgeSet_right he heB'
theorem deleteEdges_le (G : Hypergraph α β) (F : Set β) : G.deleteEdges F ≤ G where
  vertexSet_subset := subset_rfl
  edgeSet_subset := Set.sdiff_subset
  ends_eq e he := by
    ext v
    simp [ends, deleteEdges, he.2]
theorem edgeHypergraph_le {G : Hypergraph α β} {e : β} (he : e ∈ G.edgeSet) :
    edgeHypergraph G e ≤ G where
  vertexSet_subset _ h := G.vertex_mem_of_inc h
  edgeSet_subset := Set.singleton_subset_iff.2 he
  ends_eq e' he' := by
    rcases Set.mem_singleton_iff.1 he' with rfl
    ext v
    simp [ends, edgeHypergraph]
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
theorem IsTangle.order_le_ncard_vertexSet {G : Hypergraph α β} {θ : ℕ}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} (h𝒯 : IsTangle G θ 𝒯) :
    θ ≤ G.vertexSet.ncard := by
  by_contra! hlt
  have hsep : G.IsSeparation G (G.deleteEdges G.edgeSet) := by
    rw [isSeparation_iff_of_le le_rfl (deleteEdges_le G G.edgeSet)]
    simp [deleteEdges]
  have hord : separationOrder G (G.deleteEdges G.edgeSet) < θ := by
    simpa [separationOrder, deleteEdges] using hlt
  rcases h𝒯.axiom1 hsep hord with h1 | h2
  · exact h𝒯.axiom3 h1 rfl
  · exact h𝒯.axiom3 h2 rfl
theorem theorem_2_7_proof {G : Hypergraph α β} {θ : ℕ} (hθ : 1 ≤ θ)
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)}
    (hsep : ∀ ⦃A B : Hypergraph α β⦄, (A, B) ∈ 𝒯 → G.IsSeparation A B)
    (hord : ∀ ⦃A B : Hypergraph α β⦄, (A, B) ∈ 𝒯 → separationOrder A B < θ)
    (hax1 : TangleAxiom1 G θ 𝒯) (hax2 : TangleAxiom2 G 𝒯) :
    IsTangle G θ 𝒯 ↔
      ∀ e ∈ G.edgeSet, edgeSize G e < θ →
        (edgeHypergraph G e, G.deleteEdges {e}) ∈ 𝒯 := by
  constructor
  · intro h𝒯 e he hsize
    have hs := isSeparation_edgeHypergraph_deleteEdges he
    have ho : separationOrder (edgeHypergraph G e) (G.deleteEdges {e}) < θ := by
      rwa [separationOrder_edgeHypergraph_deleteEdges]
    rcases h𝒯.axiom1 hs ho with h | h
    · exact h
    · exfalso
      exact h𝒯.axiom3 h rfl
  · intro hKe
    refine ⟨hθ, hsep, hord, hax1, hax2, ?_⟩
    unfold TangleAxiom3
    by_contra! hnot3
    rcases hnot3 with ⟨A₀, B₀, hAB₀, hVA₀⟩
    let S : Set ℕ := {n : ℕ | ∃ A B, (A, B) ∈ 𝒯 ∧ A.vertexSet = G.vertexSet ∧ B.edgeSet.ncard = n}
    have hSne : S.Nonempty := ⟨B₀.edgeSet.ncard, A₀, B₀, hAB₀, hVA₀, rfl⟩
    obtain ⟨A, B, hAB, hVA, hmin⟩ := Nat.sInf_mem hSne
    have hle_min : ∀ A' B', (A', B') ∈ 𝒯 → A'.vertexSet = G.vertexSet →
        B.edgeSet.ncard ≤ B'.edgeSet.ncard := by
      intro A' B' hm hV'
      rw [hmin]
      exact Nat.sInf_le ⟨A', B', hm, hV', rfl⟩
    have hsepAB := hsep hAB
    have hA_ne_G : A ≠ G := by
      intro hAG
      apply hax2 hAB hAB hAB
      simp [union_self, hAG]
    have hEB_ne : B.edgeSet.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hEB
      apply hA_ne_G
      have hEA : A.edgeSet = G.edgeSet := by
        simpa [hEB] using hsepAB.edgeSet_union
      exact eq_of_le_of_vertexSet_eq_of_edgeSet_eq hsepAB.left_le le_rfl hVA hEA
    obtain ⟨e, heB⟩ := hEB_ne
    have heG : e ∈ G.edgeSet := hsepAB.right_le.edgeSet_subset heB
    have hends_sub : G.ends e ⊆ (A ∩ B).vertexSet := by
      intro v hv
      exact ⟨hVA.symm ▸ G.vertex_mem_of_inc hv,
        B.vertex_mem_of_inc ((inc_iff_of_le hsepAB.right_le heB).2 hv)⟩
    have hsize : edgeSize G e < θ :=
      (Set.ncard_le_ncard hends_sub (A ∩ B).vertexSet_finite).trans_lt (hord hAB)
    let Ke := edgeHypergraph G e
    have hsep' : G.IsSeparation (A ∪ Ke) (B.deleteEdges {e}) := by
      have h1 : A ∪ Ke ≤ G := union_le hsepAB.left_le (edgeHypergraph_le heG)
      have h2 : B.deleteEdges {e} ≤ G := (deleteEdges_le B {e}).trans hsepAB.right_le
      rw [isSeparation_iff_of_le h1 h2]
      refine ⟨?_, ?_, ?_⟩
      · have hVK : Ke.vertexSet ⊆ G.vertexSet := (edgeHypergraph_le heG).vertexSet_subset
        change (A.vertexSet ∪ Ke.vertexSet) ∪ B.vertexSet = G.vertexSet
        rw [hVA, Set.union_eq_left.2 hVK, Set.union_eq_left.2 hsepAB.right_le.vertexSet_subset]
      · ext f
        simp only [union_edgeSet, Ke, edgeHypergraph, deleteEdges, Set.mem_union,
          Set.mem_singleton_iff, Set.mem_sdiff]
        constructor
        · rintro ((hf | rfl) | ⟨hf, _⟩)
          · exact hsepAB.left_le.edgeSet_subset hf
          · exact heG
          · exact hsepAB.right_le.edgeSet_subset hf
        · intro hfG
          by_cases hfe : f = e
          · exact Or.inl (Or.inr hfe)
          · have hfAB : f ∈ A.edgeSet ∪ B.edgeSet := by rwa [hsepAB.edgeSet_union]
            rcases hfAB with hfA | hfB
            · exact Or.inl (Or.inl hfA)
            · exact Or.inr ⟨hfB, hfe⟩
      · ext f
        change f ∈ (A.edgeSet ∪ {e}) ∩ (B.edgeSet \ {e}) ↔ f ∈ (∅ : Set β)
        simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨hfA | rfl, hfB, hne⟩
        · exact hsepAB.notMem_edgeSet_right hfA hfB
        · exact hne rfl
    have hVA' : (A ∪ Ke).vertexSet = G.vertexSet := by
      have hVK : Ke.vertexSet ⊆ G.vertexSet := (edgeHypergraph_le heG).vertexSet_subset
      simp [union_vertexSet, hVA, Set.union_eq_left.2 hVK]
    have hord' : separationOrder (A ∪ Ke) (B.deleteEdges {e}) < θ := by
      have : ((A ∪ Ke) ∩ B.deleteEdges {e}).vertexSet = (A ∩ B).vertexSet := by
        simp [inter_vertexSet, deleteEdges, hVA', hVA]
      rw [separationOrder, this]
      exact hord hAB
    have hnot_mem : (A ∪ Ke, B.deleteEdges {e}) ∉ 𝒯 := by
      intro hm
      have hle := hle_min (A ∪ Ke) (B.deleteEdges {e}) hm hVA'
      have hlt : (B.deleteEdges {e}).edgeSet.ncard < B.edgeSet.ncard :=
        Set.ncard_lt_ncard (Set.sdiff_singleton_ssubset.2 heB) B.edgeSet_finite
      omega
    have hmem_swap : (B.deleteEdges {e}, A ∪ Ke) ∈ 𝒯 :=
      (hax1 hsep' hord').resolve_left hnot_mem
    have hKe_mem : (Ke, G.deleteEdges {e}) ∈ 𝒯 := hKe e heG hsize
    apply hax2 hAB hmem_swap hKe_mem
    rw [union_assoc, union_comm (B.deleteEdges {e}) Ke, ← union_assoc, hsep'.union_eq]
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
theorem hasLogOn_unitInterval {f : unitInterval → ℂ} (hf : Continuous f) (hne : ∀ t, f t ≠ 0) :
    HasLogOn (univ : Set unitInterval) f := by
  have h := hasLogOn_of_homotopy (K := (univ : Set unitInterval))
    (fun t x => f (⟨(t : ℝ) * x, unitInterval.mul_mem t.2 x.2⟩ : unitInterval) / f 0)
    (by apply Continuous.continuousOn; fun_prop)
    (fun x _ => by simp [hne 0]) (fun t x _ => div_ne_zero (hne _) (hne 0))
  have h2 := h.mul (hasLogOn_const (hne 0))
  refine h2.congr fun x _ => ?_
  simp [hne 0]
theorem hasLogOn_of_arc {L : Set T} (φ : unitInterval ≃ₜ L) {f : T → ℂ} (hf : ContinuousOn f L)
    (hne : ∀ x ∈ L, f x ≠ 0) : HasLogOn L f := by
  have hcont : Continuous fun t : unitInterval => f (φ t).1 :=
    hf.comp_continuous (by fun_prop) fun t => (φ t).2
  obtain ⟨g, hg, hfg⟩ := hasLogOn_unitInterval hcont fun t => hne _ (φ t).2
  rw [hasLogOn_iff_subtype]
  refine ⟨⟨fun x => g (φ.symm x), ?_⟩, fun x => ?_⟩
  · exact (continuousOn_univ.mp hg).comp φ.symm.continuous
  · have := hfg (φ.symm x) (mem_univ _)
    simpa using this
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
theorem component_eq_of_arc {L : Set ℂ} (φ : unitInterval ≃ₜ L) {a b : ℂ} (ha : a ∉ L) (hb : b ∉ L) :
    connectedComponentIn Lᶜ a = connectedComponentIn Lᶜ b := by
  have hcomp : IsCompact L := by
    have : CompactSpace L := φ.compactSpace
    exact isCompact_iff_compactSpace.mpr this
  refine component_eq_of_hasLogOn hcomp ha hb (hasLogOn_of_arc φ ?_ ?_)
  · refine (continuousOn_id.sub continuousOn_const).div (continuousOn_id.sub continuousOn_const) ?_
    intro z hz h
    exact hb (by rwa [sub_eq_zero.mp h] at hz)
  · intro z hz
    refine div_ne_zero (fun h => ha ?_) (fun h => hb ?_)
    · rwa [sub_eq_zero.mp h] at hz
    · rwa [sub_eq_zero.mp h] at hz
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
theorem componentsIn_eq_pair {T : Type} [TopologicalSpace T] {X U V : Set T} (hU : IsOpen U)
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
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric Complex

noncomputable def complexPlane : ℂ ≃ₗᵢ[ℝ] EuclideanPlane :=
  Complex.orthonormalBasisOneI.repr
theorem exists_homeomorph_onePoint (x : OnePoint EuclideanPlane) :
    ∃ h : OnePoint EuclideanPlane ≃ₜ OnePoint EuclideanPlane, h x = OnePoint.infty := by
  let T := onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := EuclideanPlane) (by simp)
  let v : EuclideanSpace ℝ (Fin 3) := (T x).1
  let w : EuclideanSpace ℝ (Fin 3) := (T OnePoint.infty).1
  have hv : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp (T x).2
  have hw : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp (T OnePoint.infty).2
  let R := Submodule.reflection (ℝ ∙ (v - w))ᗮ
  let r : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    R.toHomeomorph.subtype (fun y => by simp [R])
  refine ⟨T.trans (r.trans T.symm), ?_⟩
  have hr : r (T x) = T OnePoint.infty := by
    apply Subtype.ext
    exact Submodule.reflection_sub (by rw [hv, hw])
  simp [hr]
theorem not_injective_real {f : ℂ → ℝ} (hf : Continuous f) : ¬ Function.Injective f := by
  intro hinj
  let g : ℝ → ℝ := fun t => f (exp (t * I)) - f (-exp (t * I))
  have hg : Continuous g := by fun_prop
  have hanti : g Real.pi = - g 0 := by
    simp only [g]
    simp [exp_pi_mul_I]
  obtain ⟨t, ht⟩ : ∃ t, g t = 0 := by
    have h1 : ∃ a, g a ≤ 0 := by
      rcases le_total (g 0) 0 with h | h
      · exact ⟨0, h⟩
      · exact ⟨Real.pi, by linarith⟩
    have h2 : ∃ b, 0 ≤ g b := by
      rcases le_total (g 0) 0 with h | h
      · exact ⟨Real.pi, by linarith⟩
      · exact ⟨0, h⟩
    exact mem_range_of_exists_le_of_exists_ge hg h1 h2
  have h3 := hinj (sub_eq_zero.mp ht)
  have h4 : exp (t * I) ≠ 0 := exp_ne_zero _
  have h5 : (2 : ℂ) * exp (t * I) = 0 := by linear_combination h3
  simp [h4] at h5
theorem exists_notMem_oArc {F : Set (OnePoint EuclideanPlane)} (hF : IsOArc F) : ∃ x, x ∉ F := by
  by_contra hcon
  push Not at hcon
  obtain ⟨φ⟩ := hF
  let j : ℂ → Circle := fun z => φ.symm ⟨((complexPlane z : EuclideanPlane) : OnePoint _), hcon _⟩
  have hj : Continuous j := by
    apply φ.symm.continuous.comp
    apply Continuous.subtype_mk
    exact OnePoint.continuous_coe.comp complexPlane.continuous
  obtain ⟨g, hg, hfg⟩ := hasLogOn_univ_of_ne_zero (f := fun z => ((j z : Circle) : ℂ))
    (by fun_prop) (fun z => Circle.coe_ne_zero _)
  have hgc : Continuous g := continuousOn_univ.mp hg
  refine not_injective_real (f := fun z => (g z).im) (by fun_prop) fun x y hxy => ?_
  have hre : ∀ z, (g z).re = 0 := by
    intro z
    have h1 : ‖((j z : Circle) : ℂ)‖ = 1 := Circle.norm_coe _
    have h2 : ((j z : Circle) : ℂ) = exp (g z) := hfg z (mem_univ _)
    rw [h2, norm_exp] at h1
    simpa using h1
  have hgg : g x = g y := Complex.ext (by rw [hre, hre]) hxy
  have hjj : j x = j y := by
    apply Circle.ext
    have h2 : ((j x : Circle) : ℂ) = exp (g x) := hfg x (mem_univ _)
    have h3 : ((j y : Circle) : ℂ) = exp (g y) := hfg y (mem_univ _)
    rw [h2, h3, hgg]
  have h1 := φ.symm.injective hjj
  have h2 := OnePoint.coe_injective (congr_arg Subtype.val h1)
  exact complexPlane.injective h2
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
def SphereDiscAt (S : Type) [TopologicalSpace S] (F : Set S) : Prop :=
  ∃ Δ₁ Δ₂ : Set S, Δ₁ ≠ Δ₂ ∧ IsClosedDisc Δ₁ ∧ IsClosedDisc Δ₂ ∧
    discBd Δ₁ = F ∧ discBd Δ₂ = F ∧ Δ₁ ∪ Δ₂ = univ ∧ Δ₁ ∩ Δ₂ = F ∧
    componentsIn (univ \ F) = {Δ₁ \ F, Δ₂ \ F} ∧
    ∀ Δ : Set S, IsClosedDisc Δ → discBd Δ = F → Δ = Δ₁ ∨ Δ = Δ₂
theorem SphereDiscAt.transport {S : Type} {S' : Type} [TopologicalSpace S] [TopologicalSpace S']
    (T : S ≃ₜ S') {F : Set S} (h : SphereDiscAt S F) : SphereDiscAt S' (T '' F) := by
  obtain ⟨Δ₁, Δ₂, ne, d1, d2, b1, b2, cov, meet, comp, uniq⟩ := h
  have hd : ∀ {Δ : Set S}, IsClosedDisc Δ → IsClosedDisc (T '' Δ) ∧ discBd (T '' Δ) = T '' discBd Δ :=
    fun h => h.image T.continuous.continuousOn T.symm.continuous.continuousOn
      fun x _ => T.symm_apply_apply x
  have hl : ∀ {X : Set S'}, T '' (T.symm '' X) = X := fun {X} => by
    rw [image_image]
    simp
  have hl' : ∀ {X : Set S}, T.symm '' (T '' X) = X := fun {X} => by
    rw [image_image]
    simp
  have himg : ∀ {X Y : Set S}, T '' (X \ Y) = T '' X \ T '' Y := fun {X Y} => by
    ext y
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨x, h1, rfl⟩, fun ⟨z, hz, he⟩ => h2 (T.injective he ▸ hz)⟩
    · rintro ⟨⟨x, h1, rfl⟩, h2⟩
      exact ⟨x, ⟨h1, fun h' => h2 ⟨x, h', rfl⟩⟩, rfl⟩
  refine ⟨T '' Δ₁, T '' Δ₂, fun e => ne (T.injective.image_injective e), (hd d1).1, (hd d2).1, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [(hd d1).2, b1]
  · rw [(hd d2).2, b2]
  · rw [← image_union, cov, image_univ, T.surjective.range_eq]
  · rw [← image_inter T.injective, meet]
  · have hu : univ \ T '' F = T '' (univ \ F) := by
      rw [himg, image_univ, T.surjective.range_eq]
    rw [hu, componentsIn_image T.continuous.continuousOn T.symm.continuous.continuousOn
      (fun x _ => T.symm_apply_apply x), comp, image_pair, himg, himg]
  · intro Δ hΔ hb
    have h1 : IsClosedDisc (T.symm '' Δ) ∧ discBd (T.symm '' Δ) = T.symm '' discBd Δ :=
      hΔ.image T.symm.continuous.continuousOn T.continuous.continuousOn
        fun x _ => T.apply_symm_apply x
    rw [hb, hl'] at h1
    rcases uniq _ h1.1 h1.2 with h2 | h2
    · exact Or.inl (by rw [← h2, hl])
    · exact Or.inr (by rw [← h2, hl])
noncomputable def sph (z : ℂ) : OnePoint EuclideanPlane := ((complexPlane z : EuclideanPlane) : _)
noncomputable def rsph : ℂ → OnePoint EuclideanPlane := Function.update (fun z => sph z⁻¹) 0 ∞
theorem isOpenEmbedding_sph : IsOpenEmbedding sph :=
  OnePoint.isOpenEmbedding_coe.comp complexPlane.toHomeomorph.isOpenEmbedding
theorem rsph_zero : rsph 0 = ∞ := by simp [rsph]
theorem rsph_of_ne {z : ℂ} (hz : z ≠ 0) : rsph z = sph z⁻¹ := by simp [rsph, hz]
theorem sph_ne_infty (z : ℂ) : sph z ≠ ∞ := OnePoint.coe_ne_infty _
theorem eq_infty_or_sph (p : OnePoint EuclideanPlane) : p = ∞ ∨ ∃ z, p = sph z := by
  induction p using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe y => exact Or.inr ⟨complexPlane.symm y, by simp [sph]⟩
theorem continuous_rsph : Continuous rsph := by
  have hsph : Continuous sph := isOpenEmbedding_sph.continuous
  refine continuous_iff_continuousAt.mpr fun z => ?_
  by_cases hz : z = 0
  · subst hz
    refine continuousAt_update_same.mpr ?_
    have h1 : Tendsto (fun z : ℂ => z⁻¹) (𝓝[≠] 0) (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_nhdsNE_zero
    have h2 : Tendsto sph (cocompact ℂ) (𝓝 ∞) := by
      have h3 : Tendsto (fun x : EuclideanPlane => (x : OnePoint EuclideanPlane))
          (cocompact EuclideanPlane) (𝓝 ∞) := by
        rw [← coclosedCompact_eq_cocompact, OnePoint.nhds_infty_eq]
        exact tendsto_map.mono_right le_sup_left
      exact h3.comp complexPlane.toHomeomorph.isClosedEmbedding.tendsto_cocompact
    exact h2.comp h1
  · refine (continuousAt_update_of_ne hz).mpr ?_
    exact hsph.continuousAt.comp (continuousAt_inv₀ hz)
theorem rsph_injective : Function.Injective rsph := by
  intro z w h
  by_cases hz : z = 0
  · subst hz
    by_contra hw
    rw [rsph_zero, rsph_of_ne (Ne.symm hw)] at h
    exact sph_ne_infty _ h.symm
  · by_cases hw : w = 0
    · subst hw
      rw [rsph_zero, rsph_of_ne hz] at h
      exact absurd h (sph_ne_infty _)
    · rw [rsph_of_ne hz, rsph_of_ne hw] at h
      exact inv_injective (isOpenEmbedding_sph.injective h)
theorem exists_inv_of_compact {T : Type} [TopologicalSpace T] [T2Space T] {K : Set ℂ}
    (hK : IsCompact K) {f : ℂ → T} (hf : Continuous f) (hinj : InjOn f K) :
    ∃ f' : T → ℂ, ContinuousOn f' (f '' K) ∧ LeftInvOn f' f K := by
  classical
  by_cases hne : K.Nonempty
  · have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have : Nonempty K := hne.to_subtype
    have hemb : IsEmbedding (fun x : K => f x.1) :=
      ((hf.comp continuous_subtype_val).isClosedEmbedding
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
  · refine ⟨fun _ => 0, continuousOn_const, fun x hx => absurd ⟨x, hx⟩ hne⟩
theorem inv_mem_sphere {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) : z⁻¹ ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm] at hz ⊢
  rw [norm_inv, hz, inv_one]
theorem ne_zero_of_sphere {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) : z ≠ 0 := fun h => by
  rw [h, mem_sphere_zero_iff_norm, norm_zero] at hz
  exact zero_ne_one hz
theorem rsph_sphere : rsph '' sphere 0 1 = sph '' sphere 0 1 := by
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z⁻¹, inv_mem_sphere hz, (rsph_of_ne (ne_zero_of_sphere hz)).symm⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z⁻¹, inv_mem_sphere hz, ?_⟩
    rw [rsph_of_ne (inv_ne_zero (ne_zero_of_sphere hz)), inv_inv]
theorem cover_sph : sph '' closedBall 0 1 ∪ rsph '' closedBall 0 1 = univ := by
  refine eq_univ_of_forall fun p => ?_
  rcases eq_infty_or_sph p with rfl | ⟨z, rfl⟩
  · exact Or.inr ⟨0, by simp, rsph_zero⟩
  · rcases le_or_gt ‖z‖ 1 with h | h
    · exact Or.inl ⟨z, mem_closedBall_zero_iff.mpr h, rfl⟩
    · have hz0 : z ≠ 0 := norm_pos_iff.mp (one_pos.trans h)
      refine Or.inr ⟨z⁻¹, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_inv]
        exact inv_le_one_of_one_le₀ h.le
      · rw [rsph_of_ne (inv_ne_zero hz0), inv_inv]
theorem meet_sph : sph '' closedBall 0 1 ∩ rsph '' closedBall 0 1 = sph '' sphere 0 1 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨z, hz, rfl⟩, w, hw, he⟩
    have hw0 : w ≠ 0 := fun h => sph_ne_infty z (by rw [← he, h, rsph_zero])
    rw [rsph_of_ne hw0] at he
    have h1 : w⁻¹ = z := isOpenEmbedding_sph.injective he
    have h2 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    have h3 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw
    have h4 : ‖z‖ * ‖w‖ = 1 := by
      rw [← h1, norm_inv]
      exact inv_mul_cancel₀ (norm_pos_iff.mpr hw0).ne'
    have h5 : ‖z‖ = 1 := by nlinarith [norm_nonneg z, norm_nonneg w]
    exact ⟨z, mem_sphere_zero_iff_norm.mpr h5, rfl⟩
  · refine subset_inter (image_mono sphere_subset_closedBall) ?_
    rw [← rsph_sphere]
    exact image_mono sphere_subset_closedBall
private theorem rsph_ball : rsph '' ball 0 1 = (sph '' closedBall 0 1)ᶜ := by
  ext p
  constructor
  · rintro ⟨w, hw, rfl⟩ hm
    have h1 : rsph w ∈ sph '' sphere 0 1 := by
      rw [← meet_sph]
      exact ⟨hm, w, ball_subset_closedBall hw, rfl⟩
    rw [← rsph_sphere] at h1
    obtain ⟨v, hv, he⟩ := h1
    obtain rfl := rsph_injective he
    exact (mem_ball_zero_iff.mp hw).ne (mem_sphere_zero_iff_norm.mp hv)
  · intro hp
    have h1 : p ∈ sph '' closedBall 0 1 ∪ rsph '' closedBall 0 1 := by
      rw [cover_sph]
      exact mem_univ _
    obtain ⟨w, hw, rfl⟩ := h1.resolve_left hp
    refine ⟨w, ?_, rfl⟩
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hw) with h | h
    · exact mem_ball_zero_iff.mpr h
    · exfalso
      refine hp (image_mono sphere_subset_closedBall ?_)
      rw [← rsph_sphere]
      exact mem_image_of_mem _ (mem_sphere_zero_iff_norm.mpr h)
private theorem disc_of_embedding {f : ℂ → OnePoint EuclideanPlane} (hf : Continuous f)
    (hinj : Function.Injective f) :
    IsClosedDisc (f '' closedBall 0 1) ∧ discBd (f '' closedBall 0 1) = f '' sphere 0 1 := by
  obtain ⟨f', hc, hl⟩ := exists_inv_of_compact (isCompact_closedBall (0 : ℂ) 1) hf hinj.injOn
  have := isClosedDisc_closedBall.1.image hf.continuousOn hc hl
  rwa [isClosedDisc_closedBall.2] at this
private theorem isOpen_image_ball {D : Set (OnePoint EuclideanPlane)} {h : OnePoint EuclideanPlane → ℂ}
    {g : ℂ → OnePoint EuclideanPlane} (c : IsChart D h g) : IsOpen (g '' ball 0 1) := by
  have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨q, hq, hqv⟩ : ∃ q ∈ ball (0 : ℂ) 1, q ≠ v := by
    by_cases hv0 : v = 0
    · exact ⟨1 / 2, hhalf, by rw [hv0]; norm_num⟩
    · exact ⟨0, h0, Ne.symm hv0⟩
  obtain ⟨H, hH⟩ := exists_homeomorph_onePoint (g q)
  obtain ⟨s', hs', hl⟩ := exists_inv_of_isEmbedding isOpenEmbedding_sph.isEmbedding
  let U : Set ℂ := ball 0 1 \ {q}
  have hUo : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hUb : U ⊆ closedBall 0 1 := sdiff_subset.trans ball_subset_closedBall
  have hrange : ∀ z ∈ U, H (g z) ∈ range sph := fun z hz => by
    rcases eq_infty_or_sph (H (g z)) with h' | ⟨w, hw⟩
    · exfalso
      have h1 : g z = g q := H.injective (h'.trans hH.symm)
      exact hz.2 (c.injOn (hUb hz) (ball_subset_closedBall hq) h1)
    · exact ⟨w, hw.symm⟩
  let j : ℂ → ℂ := fun z => s' (H (g z))
  have hjc : ContinuousOn j U :=
    hs'.comp (H.continuous.comp_continuousOn (c.gc.mono hUb)) hrange
  have hsj : ∀ z ∈ U, sph (j z) = H (g z) := fun z hz => by
    obtain ⟨w, hw⟩ := hrange z hz
    show sph (s' (H (g z))) = H (g z)
    rw [← hw, hl]
  have hji : InjOn j U := fun z hz w hw he => by
    have h1 : H (g z) = H (g w) := by rw [← hsj z hz, ← hsj w hw, he]
    exact c.injOn (hUb hz) (hUb hw) (H.injective h1)
  have hopen := isOpen_image_of_injOn hUo hjc hji
  have hO : IsOpen (sph '' (j '' U)) := isOpenEmbedding_sph.isOpenMap _ hopen
  have heq : sph '' (j '' U) = H '' (g '' U) := by
    rw [image_image, image_image]
    exact image_congr hsj
  refine ⟨g '' U, image_mono sdiff_subset, ?_, ⟨v, ⟨hv, Ne.symm hqv⟩, rfl⟩⟩
  have hO' : IsOpen (H '' (g '' U)) := heq ▸ hO
  exact (H.isOpen_image).mp hO'
private theorem sphereDiscAt_model : SphereDiscAt (OnePoint EuclideanPlane) (sph '' sphere 0 1) := by
  have hsphc : Continuous sph := isOpenEmbedding_sph.continuous
  obtain ⟨d1, b1⟩ := disc_of_embedding hsphc isOpenEmbedding_sph.injective
  obtain ⟨d2, b2⟩ := disc_of_embedding continuous_rsph rsph_injective
  rw [rsph_sphere] at b2
  set F₀ := sph '' sphere 0 1 with hF₀
  have hd1 : sph '' closedBall 0 1 \ F₀ = sph '' ball 0 1 := by
    rw [hF₀, ← ball_union_sphere, image_union]
    ext p
    constructor
    · rintro ⟨h | h, hn⟩
      · exact h
      · exact absurd h hn
    · intro h
      refine ⟨Or.inl h, ?_⟩
      rintro ⟨z, hz, rfl⟩
      obtain ⟨w, hw, he⟩ := h
      obtain rfl := isOpenEmbedding_sph.injective he
      exact (mem_ball_zero_iff.mp hw).ne (mem_sphere_zero_iff_norm.mp hz)
  have hd2 : rsph '' closedBall 0 1 \ F₀ = rsph '' ball 0 1 := by
    rw [hF₀, ← rsph_sphere, ← ball_union_sphere, image_union]
    ext p
    constructor
    · rintro ⟨h | h, hn⟩
      · exact h
      · exact absurd h hn
    · intro h
      refine ⟨Or.inl h, ?_⟩
      rintro ⟨z, hz, rfl⟩
      obtain ⟨w, hw, he⟩ := h
      obtain rfl := rsph_injective he
      exact (mem_ball_zero_iff.mp hw).ne (mem_sphere_zero_iff_norm.mp hz)
  have hU₁ : IsOpen (sph '' ball 0 1) := isOpenEmbedding_sph.isOpenMap _ isOpen_ball
  have hcl : IsClosed (sph '' closedBall 0 1) :=
    ((isCompact_closedBall (0 : ℂ) 1).image hsphc).isClosed
  have hcl₂ : IsClosed (rsph '' closedBall 0 1) :=
    ((isCompact_closedBall (0 : ℂ) 1).image continuous_rsph).isClosed
  have hU₂ : IsOpen (rsph '' ball 0 1) := by
    rw [rsph_ball]
    exact hcl.isOpen_compl
  have hconn : ∀ {f : ℂ → OnePoint EuclideanPlane}, Continuous f → IsPreconnected (f '' ball 0 1) :=
    fun hf => (convex_ball (0 : ℂ) 1).isPreconnected.image _ hf.continuousOn
  have hdisj : Disjoint (sph '' ball 0 1) (rsph '' ball 0 1) := by
    rw [rsph_ball]
    exact Set.disjoint_left.mpr fun p h1 h2 => h2 (image_mono ball_subset_closedBall h1)
  have hne : ∀ f : ℂ → OnePoint EuclideanPlane, (f '' ball 0 1).Nonempty := fun f =>
    ⟨f 0, 0, by simp, rfl⟩
  have huniv : univ \ F₀ = sph '' ball 0 1 ∪ rsph '' ball 0 1 := by
    rw [← hd1, ← hd2, ← union_sdiff_distrib, cover_sph]
  have hcomp := componentsIn_eq_pair hU₁ hU₂ (hconn hsphc) (hconn continuous_rsph) (hne _) (hne _)
    hdisj huniv
  refine ⟨_, _, ?_, d1, d2, b1, b2, cover_sph, meet_sph, ?_, ?_⟩
  · intro he
    have h1 := congrArg (fun X => X \ F₀) he
    simp only [hd1, hd2] at h1
    obtain ⟨p, hp⟩ := hne sph
    exact Set.disjoint_left.mp hdisj hp (h1 ▸ hp)
  · rw [hd1, hd2]
    exact hcomp
  · intro Δ hΔ hb
    obtain ⟨h, g, c⟩ := hΔ.exists_isChart
    have hW := isOpen_image_ball c
    have hgs : g '' sphere 0 1 = F₀ := by rw [c.g_sphere, hb]
    have hun : g '' ball 0 1 ∪ F₀ = Δ := by
      rw [← hgs, ← image_union, ball_union_sphere, c.g_closedBall]
    have hclΔ : IsClosed (g '' ball 0 1 ∪ F₀) := hun ▸ c.isCompact.isClosed
    have hWF : Disjoint (g '' ball 0 1) F₀ := by
      rw [← hgs, Set.disjoint_iff_inter_eq_empty, ← c.g_inter ball_subset_closedBall
        sphere_subset_closedBall]
      have : ball (0 : ℂ) 1 ∩ sphere 0 1 = ∅ := by
        ext z
        simp only [mem_inter_iff, mem_ball_zero_iff, mem_sphere_zero_iff_norm, mem_empty_iff_false,
          iff_false, not_and]
        exact fun h1 h2 => h1.ne h2
      rw [this, image_empty]
    have hsub : g '' ball 0 1 ⊆ sph '' ball 0 1 ∪ rsph '' ball 0 1 := by
      rw [← huniv]
      exact fun p hp => ⟨mem_univ _, Set.disjoint_left.mp hWF hp⟩
    have hWc : IsPreconnected (g '' ball 0 1) :=
      (convex_ball (0 : ℂ) 1).isPreconnected.image g (c.gc.mono ball_subset_closedBall)
    have hF₁ : Disjoint (sph '' ball 0 1) F₀ := by
      rw [← hd1]
      exact disjoint_sdiff_left
    have hF₂ : Disjoint (rsph '' ball 0 1) F₀ := by
      rw [← hd2]
      exact disjoint_sdiff_left
    have hWne : (g '' ball 0 1).Nonempty := hne g
    have hfin : ∀ {C : Set (OnePoint EuclideanPlane)}, IsPreconnected C → Disjoint C F₀ →
        g '' ball 0 1 ⊆ C → C ∪ F₀ = Δ := by
      intro C hCc hCF hin
      have hsubC := subset_of_side hCc hW hclΔ hCF (hWne.mono (subset_inter hin Subset.rfl))
      rw [← hun, Subset.antisymm hsubC hin]
    rcases (isPreconnected_iff_subset_of_disjoint.mp hWc) _ _ hU₁ hU₂ hsub
      (by rw [hdisj.inter_eq]; simp) with h1 | h1
    · left
      rw [← hfin (hconn hsphc) hF₁ h1, ← hd1, sdiff_union_of_subset]
      rw [hF₀]
      exact image_mono sphere_subset_closedBall
    · right
      rw [← hfin (hconn continuous_rsph) hF₂ h1, ← hd2, sdiff_union_of_subset]
      rw [hF₀, ← rsph_sphere]
      exact image_mono sphere_subset_closedBall
theorem exists_homeomorph_model {S : Type} [TopologicalSpace S] (hS : IsSphere S) {F : Set S}
    (hF : IsOArc F) :
    ∃ T : S ≃ₜ OnePoint EuclideanPlane, T '' F = sph '' sphere 0 1 := by
  obtain ⟨e⟩ := hS
  obtain ⟨φ⟩ := id hF
  obtain ⟨x, hx⟩ := exists_notMem_oArc (F := e '' F) ⟨φ.trans (e.image F)⟩
  obtain ⟨h, hh⟩ := exists_homeomorph_onePoint x
  let E : S ≃ₜ OnePoint EuclideanPlane := e.trans h
  have hinf : (∞ : OnePoint EuclideanPlane) ∉ E '' F := by
    rintro ⟨y, hy, hyE⟩
    have : e y = x := h.injective (hyE.trans hh.symm)
    exact hx ⟨y, hy, this⟩
  have hsub : E '' F ⊆ range sph := fun p hp => by
    rcases eq_infty_or_sph p with rfl | ⟨z, rfl⟩
    · exact absurd hp hinf
    · exact ⟨z, rfl⟩
  have himg : sph '' (sph ⁻¹' (E '' F)) = E '' F := image_preimage_eq_of_subset hsub
  obtain ⟨s', hs', hl⟩ := exists_inv_of_isEmbedding isOpenEmbedding_sph.isEmbedding
  have hG : IsOArc (sph ⁻¹' (E '' F)) := by
    have h1 := isOpenEmbedding_sph.isEmbedding.homeomorphImage (sph ⁻¹' (E '' F))
    have h2 : (E '' F : Set _) ≃ₜ (sph '' (sph ⁻¹' (E '' F)) : Set _) :=
      Homeomorph.setCongr himg.symm
    exact ⟨(φ.trans (E.image F)).trans (h2.trans h1.symm)⟩
  obtain ⟨φ₀⟩ := oArc_sphere
  obtain ⟨φ'⟩ := id hG
  obtain ⟨h₀, k₀, m, -⟩ := exists_bdMatch (φ₀.symm.trans φ')
  obtain ⟨G, hGe⟩ := exists_homeomorph_of_bdMatch hG m
  let g : EuclideanPlane ≃ₜ EuclideanPlane :=
    complexPlane.symm.toHomeomorph.trans (G.trans complexPlane.toHomeomorph)
  let C : OnePoint EuclideanPlane ≃ₜ OnePoint EuclideanPlane := g.onePointCongr
  have hC : ∀ z, C (sph z) = sph (G z) := fun z => by
    show ((g (complexPlane z) : EuclideanPlane) : OnePoint EuclideanPlane) = sph (G z)
    simp [g, sph]
  refine ⟨E.trans C.symm, ?_⟩
  have h3 : C '' (sph '' sphere 0 1) = E '' F := by
    rw [image_image]
    simp only [hC]
    rw [← image_image (g := sph) (f := G), hGe.image_eq, m.image_eq, himg]
  have h4 : (E.trans C.symm) '' F = C.symm '' (E '' F) := by
    rw [image_image]
    rfl
  rw [h4, ← h3, image_image]
  simp
theorem sphere_disc : SphereDiscStatement := by
  intro S _ hS F hF
  obtain ⟨T, hT⟩ := exists_homeomorph_model hS hF
  have h := sphereDiscAt_model.transport T.symm
  have h1 : T.symm '' (sph '' sphere 0 1) = F := by
    rw [← hT, image_image]
    simp
  rw [h1] at h
  exact h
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

structure IsPretangle {α β : Type} (G : Hypergraph α β) (θ : ℕ)
    (𝒯 : Set (Hypergraph α β × Hypergraph α β)) : Prop where
  one_le : 1 ≤ θ
  isSeparation : ∀ ⦃A B : Hypergraph α β⦄, (A, B) ∈ 𝒯 → G.IsSeparation A B
  order_lt : ∀ ⦃A B : Hypergraph α β⦄, (A, B) ∈ 𝒯 → separationOrder A B < θ
  axiom1 : GM10.TangleAxiom1 G θ 𝒯
  axiom2 : GM10.TangleAxiom2 G 𝒯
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
def regionsIncludingEdge (Γ' : Drawing S) (A : Hypergraph S (Set S)) : Set (Set S) :=
  {r | r ∈ Γ'.R ∧ ∃ e ∈ A.edgeSet, e ⊆ r}
end PaintingOrDrawing
def walkDrawing (Γ : Drawing S) {u v : S} (W : GraphWalk Γ.toGraph u v) : Drawing S :=
  Γ.span {x | x ∈ W.support} {e | e ∈ W.edges}
structure IsSlope (Γ : Drawing S) (k : ℕ) (ins : Drawing S → Set S) : Prop where
  two_le : 2 ≤ k
  isClosedDisc : ∀ C : Drawing S, C.IsCircuit → C.IsSubdrawing Γ → C.length < k →
    IsClosedDisc (ins C)
  subBd_eq : ∀ C : Drawing S, C.IsCircuit → C.IsSubdrawing Γ → C.length < k →
    subBd (ins C) = C.U
  monotone : ∀ C₁ C₂ : Drawing S, C₁.IsCircuit → C₁.IsSubdrawing Γ → C₁.length < k →
    C₂.IsCircuit → C₂.IsSubdrawing Γ → C₂.length < k → C₁.U ⊆ ins C₂ → ins C₁ ⊆ ins C₂
  three_paths : ∀ (P₀ P₁ P₂ : Drawing S) (a b : S),
    P₀.IsPathBetween a b → P₁.IsPathBetween a b → P₂.IsPathBetween a b →
    P₀.IsSubdrawing Γ → P₁.IsSubdrawing Γ → P₂.IsSubdrawing Γ →
    0 < P₀.length → 0 < P₁.length → 0 < P₂.length →
    P₀.V ∩ P₁.V = {a, b} → P₁.V ∩ P₂.V = {a, b} → P₂.V ∩ P₀.V = {a, b} →
    Disjoint P₀.E P₁.E → Disjoint P₁.E P₂.E → Disjoint P₂.E P₀.E →
    (Γ.sup P₁ P₂).length < k → (Γ.sup P₂ P₀).length < k → (Γ.sup P₀ P₁).length < k →
    (ins (Γ.sup P₂ P₀) ⊆ ins (Γ.sup P₁ P₂) ∧ ins (Γ.sup P₀ P₁) ⊆ ins (Γ.sup P₁ P₂)) ∨
    (ins (Γ.sup P₁ P₂) ⊆ ins (Γ.sup P₂ P₀) ∧ ins (Γ.sup P₀ P₁) ⊆ ins (Γ.sup P₂ P₀)) ∨
    (ins (Γ.sup P₁ P₂) ⊆ ins (Γ.sup P₀ P₁) ∧ ins (Γ.sup P₂ P₀) ⊆ ins (Γ.sup P₀ P₁))
def Captures (ins : Drawing S → Set S) (k : ℕ) (Γ' : Drawing S) (X : Set S) : Prop :=
  ∃ C : Drawing S, C.IsCircuit ∧ C.IsSubdrawing Γ' ∧ C.length < k ∧ X ⊆ ins C
def IsConfined (k : ℕ) (Γ' : Drawing S) : Prop :=
  ∀ C : Drawing S, C.IsCircuit → C.IsSubdrawing Γ' → C.length < k
def insOf (ins : Drawing S → Set S) (Γ' : Drawing S) : Set S :=
  Γ'.U ∪ ⋃ C ∈ {C : Drawing S | C.IsCircuit ∧ C.IsSubdrawing Γ'}, ins C
def insWalk (ins : Drawing S → Set S) (Γ : Drawing S) {u : S} (W : GraphWalk Γ.toGraph u u) :
    Set S :=
  insOf ins (walkDrawing Γ W)
structure IsWeighting (Γ : Drawing S) (k : ℕ) (Ω : Set S) (ω : ℕ) : Prop where
  subset : Ω ⊆ Γ.V
  one_le : 1 ≤ ω
  le_ncard : ∀ C : Drawing S, C.IsCircuit → C.IsSubdrawing Γ → k ≤ C.length →
    ω ≤ (Ω ∩ C.V).ncard
def boundaryDrawing (Γ : Drawing S) (Z : Set (Set S)) : Drawing S :=
  Γ.span {v | (∃ r ∈ Z, Γ.VertexIncident v r) ∧ ∃ r ∈ Γ.R \ Z, Γ.VertexIncident v r}
    {e | (∃ r ∈ Z, Γ.EdgeRegionIncident e r) ∧ ∃ r ∈ Γ.R \ Z, Γ.EdgeRegionIncident e r}
def IsSmall (Γ : Drawing S) (ins : Drawing S → Set S) (k : ℕ) (Ω : Set S) (ω : ℕ)
    (Z : Set (Set S)) : Prop :=
  (Ω ∩ (boundaryDrawing Γ Z).V).ncard < ω ∧ ∀ r ∈ Z, Captures ins k (boundaryDrawing Γ Z) r
def IsDerivedSlope (Γ : PaintingOrDrawing S) (Γ' : Drawing S) (θ : ℕ)
    (𝒯 : Set (Hypergraph S (Set S) × Hypergraph S (Set S))) (ins : Drawing S → Set S) : Prop :=
  ∀ C : Drawing S, C.IsCircuit → C.IsSubdrawing Γ' → C.length < 2 * θ →
    IsClosedDisc (ins C) ∧ subBd (ins C) = C.U ∧ (Γ.inter (ins C), Γ.interOutside (ins C)) ∈ 𝒯
def inducedPretangle (Γ : PaintingOrDrawing S) (Γ' : Drawing S) (θ : ℕ)
    (ins : Drawing S → Set S) : Set (Hypergraph S (Set S) × Hypergraph S (Set S)) :=
  {p | Γ.toHypergraph.IsSeparation p.1 p.2 ∧ separationOrder p.1 p.2 < θ ∧
    IsSmall Γ' ins (2 * θ) Γ.V θ (PaintingOrDrawing.regionsIncludingEdge Γ' p.1)}
def perimeter (Γ : Drawing S) (r : Set S) : Drawing S :=
  Γ.interSet (closure r)
noncomputable def perimeterLength (Γ : Drawing S) (r : Set S) : ℕ :=
  ∑ᶠ e ∈ (perimeter Γ r).E,
    open Classical in if ∃ r' ∈ Γ.R, r' ≠ r ∧ Γ.EdgeRegionIncident e r' then 1 else 2
def IsEvenSlope (Γ : Drawing S) (k : ℕ) (ins : Drawing S → Set S) : Prop :=
  ∀ r ∈ Γ.R, perimeterLength Γ r < k → Captures ins k Γ r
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
theorem isSimpleClosed_append {a b : α} {W₁ : GraphWalk G a b} {W₂ : GraphWalk G b a}
    (h₁ : W₁.IsSimple) (h₂ : W₂.IsSimple)
    (hV : ∀ x, x ∈ W₁.support → x ∈ W₂.support → x = a ∨ x = b)
    (hE : ∀ e, e ∈ W₁.edges → e ∉ W₂.edges) : (W₁.append W₂).IsSimpleClosed := by
  constructor
  · rw [support_append, W₁.support_eq_cons, List.cons_append, List.tail_cons]
    have ht₁ : W₁.support.tail.Nodup := List.Nodup.tail h₁
    have ht₂ : W₂.support.tail.Nodup := List.Nodup.tail h₂
    refine List.nodup_append.mpr ⟨ht₁, ht₂, ?_⟩
    intro x hx y hy hxy
    subst hxy
    have hx' : x ∈ W₁.support := by
      rw [W₁.support_eq_cons]
      exact List.mem_cons_of_mem _ hx
    have hx₂ : x ∈ W₂.support := by
      rw [W₂.support_eq_cons]
      exact List.mem_cons_of_mem _ hy
    rcases hV x hx' hx₂ with rfl | rfl
    · have h : W₁.support.Nodup := h₁
      rw [W₁.support_eq_cons] at h
      exact (List.nodup_cons.mp h).1 hx
    · have h : W₂.support.Nodup := h₂
      rw [W₂.support_eq_cons] at h
      exact (List.nodup_cons.mp h).1 hy
  · rw [edges_append]
    exact List.nodup_append.mpr ⟨h₁.edges_nodup, h₂.edges_nodup, fun e he f hf hef =>
      hE e he (hef ▸ hf)⟩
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
theorem sup_isSubdrawing (Γ Γ₁ Γ₂ : Drawing S) : (Γ.sup Γ₁ Γ₂).IsSubdrawing Γ :=
  span_isSubdrawing Γ _ _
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
theorem le_sup_left {Γ Γ₁ Γ₂ : Drawing S} (h₁ : Γ₁.IsSubdrawing Γ) (h₂ : Γ₂.IsSubdrawing Γ) :
    Γ₁.IsSubdrawing (Γ.sup Γ₁ Γ₂) :=
  ⟨by rw [sup_V h₁ h₂]; exact subset_union_left, by rw [sup_E h₁ h₂]; exact subset_union_left⟩
theorem le_sup_right {Γ Γ₁ Γ₂ : Drawing S} (h₁ : Γ₁.IsSubdrawing Γ) (h₂ : Γ₂.IsSubdrawing Γ) :
    Γ₂.IsSubdrawing (Γ.sup Γ₁ Γ₂) :=
  ⟨by rw [sup_V h₁ h₂]; exact subset_union_right, by rw [sup_E h₁ h₂]; exact subset_union_right⟩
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
theorem mem_walkDrawing_U (Γ : Drawing S) {u v : S} (W : GraphWalk Γ.toGraph u v) {x : S} :
    x ∈ (walkDrawing Γ W).U ↔ x ∈ W.support ∨ ∃ e ∈ W.edges, x ∈ closure e := by
  rw [Drawing.U_eq, walkDrawing_V, walkDrawing_E]
  simp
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
theorem isCircuit_sup {Γ P Q : Drawing S} {a b : S} (hP : P.IsPathBetween a b)
    (hQ : Q.IsPathBetween a b) (hPs : P.IsSubdrawing Γ) (hQs : Q.IsSubdrawing Γ) (hab : a ≠ b)
    (hV : P.V ∩ Q.V = {a, b}) (hE : Disjoint P.E Q.E) : (Γ.sup P Q).IsCircuit := by
  obtain ⟨W₁, hW₁, hV₁, hE₁⟩ := hP
  obtain ⟨W₂, hW₂, hV₂, hE₂⟩ := hQ
  have hl := le_sup_left hPs hQs
  have hr := le_sup_right hPs hQs
  obtain ⟨X₁, hs₁, he₁⟩ := hl.exists_walk_up W₁
  obtain ⟨X₂, hs₂, he₂⟩ := hr.exists_walk_up W₂.reverse
  have hX₁ : X₁.IsSimple := by unfold GraphWalk.IsSimple; rw [hs₁]; exact hW₁
  have hX₂ : X₂.IsSimple := by
    unfold GraphWalk.IsSimple
    rw [hs₂]
    exact hW₂.reverse
  have hmem₂ : ∀ x, x ∈ X₂.support ↔ x ∈ W₂.support := by
    intro x
    rw [hs₂, GraphWalk.support_reverse, List.mem_reverse]
  have hmemE₂ : ∀ e, e ∈ X₂.edges ↔ e ∈ W₂.edges := by
    intro e
    rw [he₂, GraphWalk.edges_reverse, List.mem_reverse]
  have hsc := GraphWalk.isSimpleClosed_append hX₁ hX₂ (fun x hx₁ hx₂ => by
      have h₁ : x ∈ P.V := by rw [hV₁, mem_ofPred_eq]; rwa [hs₁] at hx₁
      have h₂ : x ∈ Q.V := by rw [hV₂, mem_ofPred_eq]; exact (hmem₂ x).mp hx₂
      have : x ∈ P.V ∩ Q.V := ⟨h₁, h₂⟩
      rwa [hV] at this)
    (fun e he₁' he₂' => by
      have h₁ : e ∈ P.E := by rw [hE₁, mem_ofPred_eq]; rwa [he₁] at he₁'
      have h₂ : e ∈ Q.E := by rw [hE₂, mem_ofPred_eq]; exact (hmemE₂ e).mp he₂'
      exact disjoint_left.mp hE h₁ h₂)
  refine ⟨a, X₁.append X₂, hsc, ?_, ?_, ?_⟩
  · rw [GraphWalk.length_append]
    have : X₁.length ≠ 0 := fun h => hab (GraphWalk.eq_of_length_eq_zero h)
    omega
  · rw [sup_V hPs hQs, hV₁, hV₂]
    ext x
    simp only [mem_union, mem_ofPred_eq, GraphWalk.mem_support_append, hmem₂, hs₁]
  · rw [sup_E hPs hQs, hE₁, hE₂]
    ext e
    simp only [mem_union, mem_ofPred_eq, GraphWalk.edges_append, List.mem_append, hmemE₂, he₁]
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
theorem subBd_eq_frontier' (X : Set S) : frontier X = subBd X := by
  rw [frontier_eq_closure_inter_closure, subBd, compl_eq_univ_sdiff]
theorem subBd_subset_of_isClosed {X : Set S} (hX : IsClosed X) : subBd X ⊆ X :=
  fun _ hx => hX.closure_subset_iff.mpr subset_rfl hx.1
variable [T2Space S]
theorem theorem_4_2_proof {Γ Γ' : Drawing S} {k : ℕ} {ins : Drawing S → Set S} (hs : IsSlope Γ k ins)
    (hsub : Γ'.IsSubdrawing Γ) : IsSlope Γ' k ins where
  two_le := hs.two_le
  isClosedDisc C hC hCs hlen := hs.isClosedDisc C hC (hCs.trans hsub) hlen
  subBd_eq C hC hCs hlen := hs.subBd_eq C hC (hCs.trans hsub) hlen
  monotone C₁ C₂ h₁ h₁s hl₁ h₂ h₂s hl₂ hU :=
    hs.monotone C₁ C₂ h₁ (h₁s.trans hsub) hl₁ h₂ (h₂s.trans hsub) hl₂ hU
  three_paths P₀ P₁ P₂ a b h₀ h₁ h₂ h₀s h₁s h₂s l₀ l₁ l₂ i₀ i₁ i₂ d₀ d₁ d₂ c₀ c₁ c₂ := by
    have hsup : ∀ {P Q : Drawing S}, P.IsSubdrawing Γ' → Q.IsSubdrawing Γ' →
        Γ'.sup P Q = Γ.sup P Q := by
      intro P Q hP hQ
      apply Drawing.ext_of_V_E
      · rw [Drawing.sup_V hP hQ, Drawing.sup_V (hP.trans hsub) (hQ.trans hsub)]
      · rw [Drawing.sup_E hP hQ, Drawing.sup_E (hP.trans hsub) (hQ.trans hsub)]
    rw [hsup h₁s h₂s] at c₀ ⊢
    rw [hsup h₂s h₀s] at c₁ ⊢
    rw [hsup h₀s h₁s] at c₂ ⊢
    exact hs.three_paths P₀ P₁ P₂ a b h₀ h₁ h₂ (h₀s.trans hsub) (h₁s.trans hsub) (h₂s.trans hsub)
      l₀ l₁ l₂ i₀ i₁ i₂ d₀ d₁ d₂ c₀ c₁ c₂
theorem IsSlope.U_subset_ins {Γ : Drawing S} {k : ℕ} {ins : Drawing S → Set S}
    (hs : IsSlope Γ k ins) {C : Drawing S} (hC : C.IsCircuit) (hCs : C.IsSubdrawing Γ)
    (hlen : C.length < k) : C.U ⊆ ins C := by
  rw [← hs.subBd_eq C hC hCs hlen]
  exact subBd_subset_of_isClosed (hs.isClosedDisc C hC hCs hlen).isClosed
omit [T2Space S] in
theorem isSimple_of_append {Γ : Drawing S} {a x b : S} {W₁ : GraphWalk Γ.toGraph a x}
    {W₂ : GraphWalk Γ.toGraph x b} (h : (W₁.append W₂).IsSimple) :
    W₁.IsSimple ∧ W₂.IsSimple := by
  have hs : (W₁.support ++ W₂.support.tail).Nodup := by
    have h' : (W₁.append W₂).support.Nodup := h
    rwa [GraphWalk.support_append] at h'
  have hd := List.nodup_append.mp hs
  refine ⟨hd.1, ?_⟩
  unfold GraphWalk.IsSimple
  rw [W₂.support_eq_cons]
  exact List.nodup_cons.mpr ⟨fun hx => hd.2.2 x W₁.end_mem_support x hx rfl, hd.2.1⟩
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
private theorem walk_subset_of_common_edge {C Γ' : Drawing S} (hCs : C.IsSubdrawing Γ') {a b : S}
    (W : GraphWalk Γ'.toGraph a b) (hW : W.IsSimple) (ha : a ∈ C.V) (hb : b ∈ C.V)
    (hint : ∀ x ∈ W.support, x ∈ C.V → x = a ∨ x = b) {e : Set S} (he : e ∈ W.edges)
    (heC : e ∈ C.E) : (walkDrawing Γ' W).U ⊆ C.U := by
  obtain ⟨x, y, W₁, h, W₂, rfl⟩ := exists_split_edge W he
  have hs := isSimple_of_append hW
  have hsplit : ((W₁.support ++ (GraphWalk.cons h W₂).support.tail).Nodup) := by
    have h' : (W₁.append (GraphWalk.cons h W₂)).support.Nodup := hW
    rwa [GraphWalk.support_append] at h'
  have hd := List.nodup_append.mp hsplit
  have hyneW₁ : y ∉ W₁.support := fun hy => hd.2.2 y hy y W₂.start_mem_support rfl
  have hbneW₁ : b ∉ W₁.support := fun hy => hd.2.2 b hy b W₂.end_mem_support rfl
  have haneW₂ : a ∉ W₂.support := fun hy => hd.2.2 a W₁.start_mem_support a hy rfl
  have hlC : C.toGraph.IsLink e x y := (hCs.isLink_iff heC).mpr h
  have hxC : x ∈ C.V := hlC.2.1
  have hyC : y ∈ C.V := hlC.2.2.1
  have hxW : x ∈ (W₁.append (GraphWalk.cons h W₂)).support :=
    (GraphWalk.mem_support_append _ _).mpr (Or.inl W₁.end_mem_support)
  have hyW : y ∈ (W₁.append (GraphWalk.cons h W₂)).support :=
    (GraphWalk.mem_support_append _ _).mpr (Or.inr (by simp [W₂.start_mem_support]))
  have hxa : x = a := (hint x hxW hxC).resolve_right fun hxb => hbneW₁ (hxb ▸ W₁.end_mem_support)
  have hyb : y = b := (hint y hyW hyC).resolve_left fun hya => haneW₂ (hya ▸ W₂.start_mem_support)
  subst hxa hyb
  have h₁ := support_of_length_zero hs.1.length_eq_zero
  have hs₂ : W₂.IsSimple := hs.2.of_cons
  have h₂ := support_of_length_zero hs₂.length_eq_zero
  intro z hz
  rw [mem_walkDrawing_U] at hz
  rcases hz with hz | ⟨f, hf, hz⟩
  · rw [GraphWalk.support_append, h₁.1] at hz
    simp only [GraphWalk.support_cons, List.tail_cons, h₂.1] at hz
    rw [C.U_eq]
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact Or.inl hxC
    · exact Or.inl hyC
  · rw [GraphWalk.edges_append, h₁.2] at hf
    simp only [GraphWalk.edges_cons, h₂.2, List.nil_append, List.mem_singleton] at hf
    subst hf
    rw [C.U_eq]
    exact Or.inr (mem_iUnion₂.mpr ⟨f, heC, hz⟩)
theorem theorem_4_3_i {Γ Γ' C : Drawing S} {k : ℕ} {ins : Drawing S → Set S}
    (hs : IsSlope Γ k ins) (hsub : Γ'.IsSubdrawing Γ) (hconf : IsConfined k Γ')
    (hC : C.IsCircuit) (hCs : C.IsSubdrawing Γ')
    (hmax : ∀ C' : Drawing S, C'.IsCircuit → C'.IsSubdrawing Γ' → ins C ⊆ ins C' → ins C' ⊆ ins C)
    {a b : S} (W : GraphWalk Γ'.toGraph a b) (hW : W.IsSimple) (ha : a ∈ C.V) (hb : b ∈ C.V) :
    (walkDrawing Γ' W).U ⊆ ins C := by
  have hs' := theorem_4_2_proof hs hsub
  have hCl := hconf C hC hCs
  have hUC := hs'.U_subset_ins hC hCs hCl
  induction hn : W.length using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    by_cases hint : ∃ x ∈ W.support, x ∈ C.V ∧ x ≠ a ∧ x ≠ b
    · 
      obtain ⟨x, hx, hxC, hxa, hxb⟩ := hint
      obtain ⟨W₁, W₂, rfl⟩ := W.exists_append_of_mem hx
      have hsp := isSimple_of_append hW
      have hl₁ : W₁.length ≠ 0 := fun h => hxa (GraphWalk.eq_of_length_eq_zero h).symm
      have hl₂ : W₂.length ≠ 0 := fun h => hxb (GraphWalk.eq_of_length_eq_zero h)
      rw [GraphWalk.length_append] at hn
      have i₁ := ih W₁.length (by omega) W₁ hsp.1 ha hxC rfl
      have i₂ := ih W₂.length (by omega) W₂ hsp.2 hxC hb rfl
      intro z hz
      rw [mem_walkDrawing_U] at hz
      rcases hz with hz | ⟨f, hf, hz⟩
      · rcases (GraphWalk.mem_support_append _ _).mp hz with hz | hz
        · exact i₁ ((mem_walkDrawing_U _ _).mpr (Or.inl hz))
        · exact i₂ ((mem_walkDrawing_U _ _).mpr (Or.inl hz))
      · rw [GraphWalk.edges_append, List.mem_append] at hf
        rcases hf with hf | hf
        · exact i₁ ((mem_walkDrawing_U _ _).mpr (Or.inr ⟨f, hf, hz⟩))
        · exact i₂ ((mem_walkDrawing_U _ _).mpr (Or.inr ⟨f, hf, hz⟩))
    · have hint' : ∀ x ∈ W.support, x ∈ C.V → x = a ∨ x = b := by
        intro x hx hxC
        by_contra hcon
        push Not at hcon
        exact hint ⟨x, hx, hxC, hcon.1, hcon.2⟩
      by_cases hab : a = b
      · subst hab
        have h₀ := support_of_length_zero hW.length_eq_zero
        intro z hz
        rw [mem_walkDrawing_U, h₀.1, h₀.2] at hz
        simp only [List.mem_singleton, List.not_mem_nil, false_and, exists_false, or_false] at hz
        subst hz
        exact hUC (C.V_subset_U ha)
      by_cases hedge : ∃ e ∈ W.edges, e ∈ C.E
      · obtain ⟨e, he, heC⟩ := hedge
        exact (walk_subset_of_common_edge hCs W hW ha hb hint' he heC).trans hUC
      obtain ⟨P₁, P₂, hP₁, hP₂, hP₁s, hP₂s, hl₁, hl₂, hV₁₂, hE₁₂, hsupC⟩ := hC.exists_two_paths ha hb hab
      set P := walkDrawing Γ' W with hPdef
      have hPs : P.IsSubdrawing Γ' := walkDrawing_isSubdrawing Γ' W
      have hP : P.IsPathBetween a b := walkDrawing_isPathBetween Γ' hW
      have hP₁' := hP₁s.trans hCs
      have hP₂' := hP₂s.trans hCs
      have habV : a ∈ P₁.V ∩ P₂.V ∧ b ∈ P₁.V ∩ P₂.V := by rw [hV₁₂]; simp
      have hPlen : 0 < P.length := by
        have hne : W.edges ≠ [] := by
          intro h
          have : W.length = 0 := by simp [GraphWalk.length, h]
          exact hab (GraphWalk.eq_of_length_eq_zero this)
        obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
        have heP : e ∈ P.E := by
          rw [hPdef, walkDrawing_E]
          exact he
        exact Set.ncard_pos P.finite_edges |>.mpr ⟨e, heP⟩
      have hVP : ∀ {Q : Drawing S}, Q.IsSubdrawing C → a ∈ Q.V → b ∈ Q.V → P.V ∩ Q.V = {a, b} := by
        intro Q hQ haQ hbQ
        ext x
        constructor
        · rintro ⟨hxP, hxQ⟩
          rw [hPdef, walkDrawing_V] at hxP
          exact hint' x hxP (hQ.1 hxQ)
        · rintro (rfl | hx)
          · refine ⟨?_, haQ⟩
            rw [hPdef, walkDrawing_V]
            exact W.start_mem_support
          · rw [mem_singleton_iff.mp hx]
            refine ⟨?_, hbQ⟩
            rw [hPdef, walkDrawing_V]
            exact W.end_mem_support
      have hEP : ∀ {Q : Drawing S}, Q.IsSubdrawing C → Disjoint P.E Q.E := by
        intro Q hQ
        refine disjoint_left.mpr fun e he heQ => hedge ⟨e, ?_, hQ.2 heQ⟩
        rw [hPdef, walkDrawing_E] at he
        exact he
      have hV01 := hVP hP₁s habV.1.1 habV.2.1
      have hV02 := hVP hP₂s habV.1.2 habV.2.2
      have hsupC' : Γ'.sup P₁ P₂ = C := by
        rw [← hsupC]
        apply Drawing.ext_of_V_E
        · rw [Drawing.sup_V hP₁' hP₂', Drawing.sup_V hP₁s hP₂s]
        · rw [Drawing.sup_E hP₁' hP₂', Drawing.sup_E hP₁s hP₂s]
      have hc₁ : (Γ'.sup P P₁).IsCircuit := Drawing.isCircuit_sup hP hP₁ hPs hP₁' hab hV01 (hEP hP₁s)
      have hc₂ : (Γ'.sup P₂ P).IsCircuit :=
        Drawing.isCircuit_sup hP₂ hP hP₂' hPs hab (by rw [inter_comm]; exact hV02)
          (hEP hP₂s).symm
      have hc₁s := Drawing.sup_isSubdrawing Γ' P P₁
      have hc₂s := Drawing.sup_isSubdrawing Γ' P₂ P
      have hl₁' := hconf _ hc₁ hc₁s
      have hl₂' := hconf _ hc₂ hc₂s
      have hUP₁ : P.U ⊆ ins (Γ'.sup P P₁) :=
        ((Drawing.le_sup_left hPs hP₁').U_subset).trans (hs'.U_subset_ins hc₁ hc₁s hl₁')
      have hUP₂ : P.U ⊆ ins (Γ'.sup P₂ P) :=
        ((Drawing.le_sup_right hP₂' hPs).U_subset).trans (hs'.U_subset_ins hc₂ hc₂s hl₂')
      have h3 := hs'.three_paths P P₁ P₂ a b hP hP₁ hP₂ hPs hP₁' hP₂' hPlen hl₁ hl₂ hV01 hV₁₂
        (by rw [inter_comm]; exact hV02) (hEP hP₁s) hE₁₂ (hEP hP₂s).symm
        (by rw [hsupC']; exact hCl) hl₂' hl₁'
      rw [hsupC'] at h3
      rcases h3 with ⟨h, -⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact hUP₂.trans h
      · exact hUP₂.trans (hmax _ hc₂ hc₂s h)
      · exact hUP₁.trans (hmax _ hc₁ hc₁s h)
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
private theorem isPreconnected_closure_diff (Γ : Drawing S) {e : Set S} (he : e ∈ Γ.E) {v : S}
    (hv : v ∈ Γ.V) : IsPreconnected (closure e \ {v}) := by
  have h₁ : IsPreconnected e := he.2.2.1.isConnected.isPreconnected
  refine h₁.subset_closure (fun x hx => ⟨subset_closure hx, ?_⟩) sdiff_subset
  rintro rfl
  exact (he.2.1 hx).2 hv
omit [T2Space S] in
private theorem isPreconnected_walk_diff (Γ : Drawing S) {a v : S} (hv : v ∈ Γ.V)
    (W : GraphWalk Γ.toGraph a v) (hW : W.IsSimple) :
    IsPreconnected ({x | x ∈ W.support ∨ ∃ e ∈ W.edges, x ∈ closure e} \ {v}) := by
  induction W with
  | nil h =>
    convert isPreconnected_empty using 1
    ext x
    simp
  | @cons u w v e h r ih =>
    have hr := hW.of_cons
    have hu : u ≠ v := fun huv => (List.nodup_cons.mp hW).1 (huv ▸ r.end_mem_support)
    have hEq : {x | x ∈ (GraphWalk.cons h r).support ∨ ∃ e' ∈ (GraphWalk.cons h r).edges,
        x ∈ closure e'} \ {v} = (closure e \ {v}) ∪
          ({x | x ∈ r.support ∨ ∃ e' ∈ r.edges, x ∈ closure e'} \ {v}) := by
      have hul : u ∈ closure e := by
        have : u ∈ closure e ∩ Γ.V := by rw [h.2.2.2]; simp
        exact this.1
      ext x
      simp only [GraphWalk.support_cons, GraphWalk.edges_cons, List.mem_cons, mem_sdiff, mem_ofPred_eq,
        mem_singleton_iff, mem_union, exists_eq_or_imp]
      constructor
      · rintro ⟨(h1 | h1) | (h1 | h1), hx⟩
        · exact Or.inl ⟨h1 ▸ hul, hx⟩
        · exact Or.inr ⟨Or.inl h1, hx⟩
        · exact Or.inl ⟨h1, hx⟩
        · exact Or.inr ⟨Or.inr h1, hx⟩
      · rintro (⟨h1, hx⟩ | ⟨h1 | h1, hx⟩)
        · exact ⟨Or.inr (Or.inl h1), hx⟩
        · exact ⟨Or.inl (Or.inr h1), hx⟩
        · exact ⟨Or.inr (Or.inr h1), hx⟩
    rw [hEq]
    by_cases hwv : w = v
    · subst hwv
      have h₀ := support_of_length_zero hr.length_eq_zero
      have hsmall : {x | x ∈ r.support ∨ ∃ e' ∈ r.edges, x ∈ closure e'} \ {w} = ∅ := by
        ext x
        simp [h₀.1, h₀.2]
      rw [hsmall, union_empty]
      exact isPreconnected_closure_diff Γ h.1 hv
    · refine IsPreconnected.union w ⟨?_, hwv⟩ ⟨Or.inl r.start_mem_support, hwv⟩
        (isPreconnected_closure_diff Γ h.1 hv) (ih hv hr)
      have : w ∈ closure e ∩ Γ.V := by rw [h.2.2.2]; simp
      exact this.1
omit [T2Space S] in
theorem isPreconnected_U_diff {C : Drawing S} (hC : C.IsCircuit) {v : S} (hv : v ∈ C.V) :
    IsPreconnected (C.U \ {v}) := by
  obtain ⟨W, ⟨hnd, -⟩, hpos, hV, hE⟩ := exists_walk_at hC hv
  have hU : C.U = {x | x ∈ W.support ∨ ∃ e ∈ W.edges, x ∈ closure e} := by
    rw [C.U_eq, hV, hE]
    ext x
    simp
  rw [hU]
  cases W with
  | nil _ => simp at hpos
  | @cons _ w _ e h r =>
    have hr : r.IsSimple := by simpa [GraphWalk.IsSimple] using hnd
    have hEq : {x | x ∈ (GraphWalk.cons h r).support ∨ ∃ e' ∈ (GraphWalk.cons h r).edges,
        x ∈ closure e'} \ {v} = (closure e \ {v}) ∪
          ({x | x ∈ r.support ∨ ∃ e' ∈ r.edges, x ∈ closure e'} \ {v}) := by
      ext x
      simp only [GraphWalk.support_cons, GraphWalk.edges_cons, List.mem_cons, mem_sdiff, mem_ofPred_eq,
        mem_singleton_iff, mem_union, exists_eq_or_imp]
      constructor
      · rintro ⟨(h1 | h1) | (h1 | h1), hx⟩
        · exact absurd h1 hx
        · exact Or.inr ⟨Or.inl h1, hx⟩
        · exact Or.inl ⟨h1, hx⟩
        · exact Or.inr ⟨Or.inr h1, hx⟩
      · rintro (⟨h1, hx⟩ | ⟨h1 | h1, hx⟩)
        · exact ⟨Or.inr (Or.inl h1), hx⟩
        · exact ⟨Or.inl (Or.inr h1), hx⟩
        · exact ⟨Or.inr (Or.inr h1), hx⟩
    rw [hEq]
    by_cases hwv : w = v
    · subst hwv
      have h₀ := support_of_length_zero hr.length_eq_zero
      have hsmall : {x | x ∈ r.support ∨ ∃ e' ∈ r.edges, x ∈ closure e'} \ {w} = ∅ := by
        ext x
        simp [h₀.1, h₀.2]
      rw [hsmall, union_empty]
      exact isPreconnected_closure_diff C h.1 hv
    · refine IsPreconnected.union w ⟨?_, hwv⟩ ⟨Or.inl r.start_mem_support, hwv⟩
        (isPreconnected_closure_diff C h.1 hv) (isPreconnected_walk_diff C hv r hr)
      have : w ∈ closure e ∩ C.V := by rw [h.2.2.2]; simp
      exact this.1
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
theorem path_U_subset {Γ' P : Drawing S} {a b : S} (hP : P.IsPathBetween a b)
    (hPs : P.IsSubdrawing Γ') {X : Set S}
    (h : ∀ {W : GraphWalk Γ'.toGraph a b}, W.IsSimple → (walkDrawing Γ' W).U ⊆ X) : P.U ⊆ X := by
  obtain ⟨W, hW, hV, hE⟩ := hP
  obtain ⟨W', hs, he⟩ := hPs.exists_walk_up W
  have hsimple : W'.IsSimple := by
    unfold GraphWalk.IsSimple
    rw [hs]
    exact hW
  refine subset_trans ?_ (h hsimple)
  intro z hz
  rw [mem_walkDrawing_U, hs, he]
  rw [P.U_eq, hV, hE] at hz
  rcases hz with hz | hz
  · exact Or.inl hz
  · obtain ⟨e, he', hz⟩ := mem_iUnion₂.mp hz
    exact Or.inr ⟨e, he', hz⟩
theorem theorem_4_3_ii {Γ Γ' C : Drawing S} {k : ℕ} {ins : Drawing S → Set S}
    (hs : IsSlope Γ k ins) (hsub : Γ'.IsSubdrawing Γ) (hconf : IsConfined k Γ')
    (hC : C.IsCircuit) (hCs : C.IsSubdrawing Γ')
    (hmax : ∀ C' : Drawing S, C'.IsCircuit → C'.IsSubdrawing Γ' → ins C ⊆ ins C' → ins C' ⊆ ins C)
    {e r : Set S} (he : e ∈ C.E) (hinc : (e ∩ closure r).Nonempty) (hnot : ¬ r ⊆ ins C) :
    ¬ Captures ins k Γ' r := by
  rintro ⟨C', hC', hC's, hl', hr⟩
  have hs' := theorem_4_2_proof hs hsub
  have hCl := hconf C hC hCs
  have hclosed' : IsClosed (ins C') := (hs'.isClosedDisc C' hC' hC's hl').isClosed
  have hUC' := hs'.U_subset_ins hC' hC's hl'
  obtain ⟨x, hxe, hxr⟩ := hinc
  have hxin : x ∈ ins C' := hclosed'.closure_subset_iff.mpr hr hxr
  by_cases hUU : C.U ⊆ ins C'
  · exact hnot (hr.trans (hmax C' hC' hC's (hs'.monotone C C' hC hCs hCl hC' hC's hl' hUU)))
  obtain ⟨y, hyC, hyout⟩ := not_subset.mp hUU
  have hdone : ∀ a b : S, a ∈ C.V → a ∈ C'.V → b ∈ C.V → b ∈ C'.V → a ≠ b → False := by
    intro a b haC haC' hbC hbC' hab
    obtain ⟨P, Q, hP, hQ, hPs, hQs, -, -, -, -, hsup⟩ := hC'.exists_two_paths haC' hbC' hab
    have hP' : P.U ⊆ ins C := path_U_subset hP (hPs.trans hC's) fun hW =>
      theorem_4_3_i hs hsub hconf hC hCs hmax _ hW haC hbC
    have hQ' : Q.U ⊆ ins C := path_U_subset hQ (hQs.trans hC's) fun hW =>
      theorem_4_3_i hs hsub hconf hC hCs hmax _ hW haC hbC
    have hU : C'.U ⊆ ins C := by
      rw [← hsup]
      intro z hz
      rw [Drawing.U_eq, Drawing.sup_V hPs hQs, Drawing.sup_E hPs hQs] at hz
      rcases hz with (hz | hz) | hz
      · exact hP' (P.V_subset_U hz)
      · exact hQ' (Q.V_subset_U hz)
      · obtain ⟨f, hf | hf, hz⟩ := mem_iUnion₂.mp hz
        · exact hP' (P.closure_subset_U hf hz)
        · exact hQ' (Q.closure_subset_U hf hz)
    exact hnot (hr.trans (hs'.monotone C' C hC' hC's hl' hC hCs hCl hU))
  have hnoedge : ∀ f, f ∈ C.E → f ∉ C'.E := by
    intro f hf hf'
    obtain ⟨p, q, hpq⟩ := (C.toGraph.edge_mem_iff_exists_isLink f).mp hf
    have hlC' : C'.toGraph.IsLink f p q :=
      ((hC's.isLink_iff hf').mpr ((hCs.isLink_iff hf).mp hpq))
    by_cases hpqe : p = q
    · subst hpqe
      have hl₁ : closure f ∩ C.V = {p} := by simpa using hpq.2.2.2
      have hl₂ : closure f ∩ C'.V = {p} := by simpa using hlC'.2.2.2
      have hE₁ := IsCircuit.E_eq_of_loop hC hf hl₁
      have hE₂ := IsCircuit.E_eq_of_loop hC' hf' hl₂
      apply hUU
      have hUeq : C.U ⊆ C'.U := by
        rw [C.U_eq, C'.U_eq, hE₁, hE₂]
        refine union_subset_union ?_ subset_rfl
        intro z hz
        have hzc : z ∈ C.U := C.V_subset_U hz
        have hzz : z = p := by
          by_contra hzp
          have hzE : ∃ e' ∈ C.E, z ∈ e' ∨ True := by
            exact ⟨f, hf, Or.inr trivial⟩
          obtain ⟨u, W, -, hpos, hV, hE⟩ := hC
          have hzW : z ∈ W.support := by rw [hV] at hz; exact hz
          have hedges : ∀ e' ∈ W.edges, e' = f := by
            intro e' he'
            have : e' ∈ C.E := by rw [hE]; exact he'
            rw [hE₁] at this
            exact this
          have hall : ∀ w ∈ W.support, w = p := by
            have hgen : ∀ {a b : S} (R : GraphWalk C.toGraph a b), (∀ e' ∈ R.edges, e' = f) →
                0 < R.length → ∀ w ∈ R.support, w = p := by
              intro a b R
              induction R with
              | nil _ => simp
              | @cons u' v' w' e' h' R' ih =>
                intro hed _ w hw
                have hee : e' = f := hed _ (by simp)
                subst hee
                have huu : u' = p := by
                  have : u' ∈ closure e' ∩ C.V := by rw [h'.2.2.2]; simp
                  rw [hl₁] at this
                  exact this
                have hvv : v' = p := by
                  have : v' ∈ closure e' ∩ C.V := by rw [h'.2.2.2]; simp
                  rw [hl₁] at this
                  exact this
                rcases List.mem_cons.mp hw with rfl | hw
                · exact huu
                · cases R' with
                  | nil _ =>
                    simp only [GraphWalk.support_nil, List.mem_singleton] at hw
                    exact hw.trans hvv
                  | cons h'' R'' =>
                    exact ih (fun e'' he'' => hed e'' (List.mem_cons_of_mem _ he'')) (by simp) w hw
            exact hgen W hedges hpos
          exact hzp (hall z hzW)
        rw [hzz]
        have : p ∈ closure f ∩ C'.V := by rw [hl₂]; simp
        exact this.2
      exact hUeq.trans hUC'
    · exact hdone p q hpq.2.1 hlC'.2.1 hpq.2.2.1 hlC'.2.2.1 hpqe
  have hsep : ∀ T : Set S, IsPreconnected T → T ⊆ C.U → x ∈ T → y ∈ T →
      (∀ z ∈ T, z ∈ C.V → z ∉ C'.V) → False := by
    intro T hT hTC hxT hyT hTV
    have hnon : (T ∩ frontier (ins C')).Nonempty := by
      by_contra hcon
      have hcon' : ∀ z ∈ T, z ∉ frontier (ins C') := fun z hz hzf => hcon ⟨z, hz, hzf⟩
      have hcov : T ⊆ interior (ins C') ∪ (ins C')ᶜ := by
        intro z hz
        by_cases hzin : z ∈ ins C'
        · refine Or.inl ?_
          by_contra hzi
          exact hcon' z hz ⟨subset_closure hzin, hzi⟩
        · exact Or.inr hzin
      have hxi : x ∈ interior (ins C') := by
        by_contra hxi
        exact hcon' x hxT ⟨subset_closure hxin, hxi⟩
      obtain ⟨z, -, hz₁, hz₂⟩ := hT _ _ isOpen_interior hclosed'.isOpen_compl hcov ⟨x, hxT, hxi⟩
        ⟨y, hyT, hyout⟩
      exact hz₂ (interior_subset hz₁)
    obtain ⟨z, hzT, hzf⟩ := hnon
    rw [subBd_eq_frontier', hs'.subBd_eq C' hC' hC's hl'] at hzf
    have hzC := hTC hzT
    by_cases hzV : z ∈ C.V
    · have hzV' : z ∉ C'.V := hTV z hzT hzV
      obtain ⟨f, hf, hzf'⟩ := C'.exists_edge_of_mem hzf hzV'
      exact (((hC's.trans hsub).2 hf).2.1 hzf').2 ((hCs.trans hsub).1 hzV)
    · obtain ⟨g, hg, hzg⟩ := C.exists_edge_of_mem hzC hzV
      by_cases hzV' : z ∈ C'.V
      · exact (((hCs.trans hsub).2 hg).2.1 hzg).2 ((hC's.trans hsub).1 hzV')
      · obtain ⟨f, hf, hzf'⟩ := C'.exists_edge_of_mem hzf hzV'
        have hgf := Γ.edge_eq_of_mem ((hCs.trans hsub).2 hg) ((hC's.trans hsub).2 hf) hzg hzf'
        exact hnoedge g hg (hgf ▸ hf)
  have hxV : x ∉ Γ.V := ((hCs.trans hsub).2 he).2.1 hxe |>.2
  have hxC : x ∈ C.U := C.closure_subset_U he (subset_closure hxe)
  by_cases hcom : ∃ v, v ∈ C.V ∧ v ∈ C'.V
  · obtain ⟨v, hvC, hvC'⟩ := hcom
    have huniq : ∀ z, z ∈ C.V → z ∈ C'.V → z = v := by
      intro z hz hz'
      by_contra hne
      exact hdone z v hz hz' hvC hvC' hne
    refine hsep (C.U \ {v}) (isPreconnected_U_diff hC hvC) sdiff_subset ⟨hxC, ?_⟩ ⟨hyC, ?_⟩ ?_
    · rintro rfl
      exact hxV ((hCs.trans hsub).1 hvC)
    · rintro rfl
      exact hyout (hUC' (C'.V_subset_U hvC'))
    · intro z hz hzC hzC'
      exact hz.2 (huniq z hzC hzC')
  · obtain ⟨v, hv⟩ : C.V.Nonempty := by
      obtain ⟨u, W, -, -, hV, -⟩ := hC
      exact ⟨u, by rw [hV]; exact W.start_mem_support⟩
    have hprec : IsPreconnected (C.U \ {v}) := isPreconnected_U_diff hC hv
    have hclo : C.U ⊆ closure (C.U \ {v}) := by
      intro z hz
      by_cases hzv : z = v
      · subst hzv
        obtain ⟨W, -, hpos, hV, hE⟩ := exists_walk_at hC hv
        cases W with
        | nil _ => simp at hpos
        | @cons _ w _ e' h r =>
          have he' : e' ∈ C.E := h.1
          have hzc : z ∈ closure e' := by
            have : z ∈ closure e' ∩ C.V := by rw [h.2.2.2]; simp
            exact this.1
          have hsubs : e' ⊆ C.U \ {z} := by
            intro q hq
            refine ⟨C.closure_subset_U he' (subset_closure hq), ?_⟩
            rintro rfl
            exact (he'.2.1 hq).2 hv
          exact closure_mono hsubs hzc
      · exact subset_closure ⟨hz, hzv⟩
    exact hsep C.U (hprec.subset_closure sdiff_subset hclo) subset_rfl hxC hyC
      fun z _ hz hz' => hcom ⟨z, hz, hz'⟩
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
theorem exists_region_incident (hS : IsClosedSurface S)
    {e : Set S} (he : e ∈ Γ.E) :
    ∃ r ∈ Γ.R, e ⊆ closure r := by
  have : T2Space S := hS.2.1
  obtain ⟨p, hp⟩ := he.1
  obtain ⟨W, A₁, A₂, -, hpW, -, -, h₁, -, d₁, -, c₁, -⟩ := exists_edge_sides hS Γ he hp
  have hne : A₁.Nonempty := by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    have := c₁ ⟨hp, hpW⟩
    rw [hcon, closure_empty] at this
    exact this
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, hxr⟩ := exists_region_of_notMem (disjoint_left.mp d₁ hx)
  refine ⟨r, hr, edge_subset_closure_of_incident hS he hr ⟨p, hp, ?_⟩⟩
  exact closure_mono (subset_region hr h₁ d₁ hx hxr) (c₁ ⟨hp, hpW⟩)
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
theorem exists_ends_of_noCircuit {Γ : Drawing S}
    (hno : ∀ C : Drawing S, C.IsCircuit → C.IsSubdrawing Γ → False) {e : Set S} (he : e ∈ Γ.E) :
    ∃ u v : S, u ≠ v ∧ closure e ∩ Γ.V = {u, v} ∧ IsLineWithEnds (closure e) u v := by
  rcases Γ.edge_cond e he with ⟨u, v, huv, hcap, hL⟩ | ⟨u, hcap, -⟩
  · exact ⟨u, v, huv, hcap, hL⟩
  · exfalso
    have hu : u ∈ Γ.V := by
      have : u ∈ closure e ∩ Γ.V := by rw [hcap]; simp
      exact this.2
    have hl : Γ.toGraph.IsLink e u u := ⟨he, hu, hu, by simpa using hcap⟩
    let W : GraphWalk Γ.toGraph u u := .cons hl (.nil hu)
    have hsub := walkDrawing_isSubdrawing Γ W
    obtain ⟨W', hs, hed⟩ := hsub.exists_walk_down W
      (fun x hx => by rw [walkDrawing_V]; exact hx) (fun f hf => by rw [walkDrawing_E]; exact hf)
    refine hno _ ⟨u, W', ⟨?_, ?_⟩, ?_, ?_, ?_⟩ hsub
    · rw [hs]
      exact List.nodup_singleton u
    · rw [hed]
      exact List.nodup_singleton e
    · have : W'.edges ≠ [] := by
        rw [hed]
        simp [W]
      exact List.length_pos_iff.mpr this
    · rw [walkDrawing_V, hs]
    · rw [walkDrawing_E, hed]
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
theorem exists_leaf {Γ : Drawing S}
    (hno : ∀ C : Drawing S, C.IsCircuit → C.IsSubdrawing Γ → False) (hE : Γ.E.Nonempty) :
    ∃ e ∈ Γ.E, ∃ u v : S, u ≠ v ∧ closure e ∩ Γ.V = {u, v} ∧ IsLineWithEnds (closure e) u v ∧
      ∀ f ∈ Γ.E, f ≠ e → v ∉ closure f := by
  classical
  let P : ℕ → Prop := fun n => ∃ (a b : S) (W : GraphWalk Γ.toGraph a b), W.IsSimple ∧ W.length = n
  have hbound : ∀ n, P n → n ≤ Γ.finite_V.toFinset.card := by
    rintro n ⟨a, b, W, hW, rfl⟩
    have hsub : W.support.toFinset ⊆ Γ.finite_V.toFinset := by
      intro x hx
      simp only [List.mem_toFinset] at hx
      have : x ∈ Γ.V := W.mem_vertexSet_of_mem_support hx
      simpa using this
    have h₁ := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hW, length_support] at h₁
    omega
  have hlink : ∀ f ∈ Γ.E, ∀ x ∈ Γ.V, x ∈ closure f → ∃ y, x ≠ y ∧ Γ.toGraph.IsLink f x y := by
    intro f hf x hxV hxf
    obtain ⟨u, v, huv, hcap, -⟩ := exists_ends_of_noCircuit hno hf
    have hx : x ∈ closure f ∩ Γ.V := ⟨hxf, hxV⟩
    have hu : u ∈ Γ.V := by
      have : u ∈ closure f ∩ Γ.V := by rw [hcap]; simp
      exact this.2
    have hv : v ∈ Γ.V := by
      have : v ∈ closure f ∩ Γ.V := by rw [hcap]; simp
      exact this.2
    rw [hcap] at hx
    rcases hx with rfl | hx
    · exact ⟨v, huv, hf, hu, hv, by simpa using hcap⟩
    · rw [mem_singleton_iff.mp hx]
      exact ⟨u, huv.symm, hf, hv, hu, by simpa [pair_comm] using hcap⟩
  obtain ⟨e₀, he₀⟩ := hE
  obtain ⟨u₀, v₀, huv₀, hcap₀, -⟩ := exists_ends_of_noCircuit hno he₀
  have hu₀ : u₀ ∈ closure e₀ ∩ Γ.V := by rw [hcap₀]; simp
  obtain ⟨y₀, hne₀, hl₀⟩ := hlink e₀ he₀ u₀ hu₀.2 hu₀.1
  have hP1 : P 1 := by
    refine ⟨u₀, y₀, .cons hl₀ (.nil hl₀.right_mem), ?_, rfl⟩
    exact List.nodup_cons.mpr ⟨by simpa using hne₀, List.nodup_singleton _⟩
  let N := Nat.findGreatest P Γ.finite_V.toFinset.card
  have hmax : ∀ n, P n → n ≤ N := fun n hn => Nat.le_findGreatest (hbound n hn) hn
  have hN : P N := Nat.findGreatest_spec (hbound 1 hP1) hP1
  obtain ⟨a, b, W, hW, hlen⟩ := hN
  have hN1 := hmax 1 hP1
  cases W with
  | nil _ => simp at hlen; omega
  | @cons _ w _ e h r =>
    have hnd := List.nodup_cons.mp hW
    have hrem : ∀ f ∈ Γ.E, f ≠ e → a ∉ closure f := by
      intro f hf hfe haf
      obtain ⟨y, hay, hl⟩ := hlink f hf a h.left_mem haf
      by_cases hy : y ∈ (GraphWalk.cons h r).support
      · obtain ⟨W₁, W₂, hsplit⟩ := (GraphWalk.cons h r).exists_append_of_mem hy
        have hsimple : (W₁.append W₂).IsSimple := by rw [← hsplit]; exact hW
        have hW₁ := (isSimple_of_append hsimple).1
        have hfW : f ∉ W₁.edges := by
          intro hfW
          have h₁ : f ∈ (GraphWalk.cons h r).edges := by
            rw [hsplit, GraphWalk.edges_append]
            exact List.mem_append_left _ hfW
          rcases List.mem_cons.mp h₁ with h₂ | h₂
          · exact hfe h₂
          · exact hnd.1 (r.left_mem_support_of_mem_edges h₂ hl)
        let Q : GraphWalk Γ.toGraph a y := .cons hl (.nil hl.right_mem)
        have hQ : Q.IsSimple :=
          List.nodup_cons.mpr ⟨by simpa [Q] using hay, List.nodup_singleton _⟩
        have hPs := walkDrawing_isSubdrawing Γ W₁
        have hQs := walkDrawing_isSubdrawing Γ Q
        have hV : (walkDrawing Γ W₁).V ∩ (walkDrawing Γ Q).V = {a, y} := by
          rw [walkDrawing_V, walkDrawing_V]
          ext x
          constructor
          · rintro ⟨-, hx⟩
            simpa [Q] using hx
          · rintro (rfl | hx)
            · exact ⟨W₁.start_mem_support, by simp [Q]⟩
            · rw [mem_singleton_iff.mp hx]
              exact ⟨W₁.end_mem_support, by simp [Q]⟩
        have hEd : Disjoint (walkDrawing Γ W₁).E (walkDrawing Γ Q).E := by
          rw [walkDrawing_E, walkDrawing_E]
          refine disjoint_left.mpr fun x hx hxQ => ?_
          have hxf : x = f := by simpa [Q] using hxQ
          exact hfW (hxf ▸ hx)
        exact hno _ (Drawing.isCircuit_sup (walkDrawing_isPathBetween Γ hW₁)
          (walkDrawing_isPathBetween Γ hQ) hPs hQs hay hV hEd) (Drawing.sup_isSubdrawing _ _ _)
      · have := hmax (N + 1) ⟨y, b, .cons hl.symm (.cons h r), List.nodup_cons.mpr ⟨hy, hW⟩, by
          simp only [GraphWalk.length_cons] at hlen ⊢
          omega⟩
        omega
    obtain ⟨u, v, huv, hcap, hL⟩ := exists_ends_of_noCircuit hno h.1
    have ha : a ∈ closure e ∩ Γ.V := ⟨by
      have : a ∈ closure e ∩ Γ.V := by rw [h.2.2.2]; simp
      exact this.1, h.left_mem⟩
    rw [hcap] at ha
    rcases ha with rfl | ha
    · exact ⟨e, h.1, v, a, huv.symm, by rw [hcap, pair_comm], GraphMinor.GM11.IsLineWithEnds.symm hL, hrem⟩
    · rw [mem_singleton_iff.mp ha] at hrem
      exact ⟨e, h.1, u, v, huv, hcap, hL, hrem⟩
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
theorem exists_sphere_map [T2Space S] {Δ₁ Δ₂ : Set S} (h₁ : IsClosedDisc Δ₁) (h₂ : IsClosedDisc Δ₂)
    (hb : discBd Δ₁ = discBd Δ₂) (hm : Δ₁ ∩ Δ₂ = discBd Δ₁) :
    ∃ T : OnePoint EuclideanPlane → S, Continuous T ∧ Function.Injective T ∧
      range T = Δ₁ ∪ Δ₂ := by
  classical
  obtain ⟨h₁', g₁, c₁⟩ := h₁.exists_isChart
  obtain ⟨h₂', g₂, c₂⟩ := h₂.exists_isChart
  obtain ⟨φ₀⟩ := oArc_sphere
  have hA : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  have hg₁s : MapsTo g₁ (sphere 0 1) (discBd Δ₁) := fun z hz => c₁.g_sphere ▸ mem_image_of_mem g₁ hz
  have hg₂s : MapsTo g₂ (sphere 0 1) (discBd Δ₂) := fun z hz => c₂.g_sphere ▸ mem_image_of_mem g₂ hz
  have hsub₁ := discBd_subset Δ₁
  have hsub₂ := discBd_subset Δ₂
  have hh₁s : MapsTo h₁' (discBd Δ₁) (sphere 0 1) := fun x hx => c₁.bd ▸ mem_image_of_mem h₁' hx
  have hh₂s : MapsTo h₂' (discBd Δ₂) (sphere 0 1) := fun x hx => c₂.bd ▸ mem_image_of_mem h₂' hx
  let β : ℂ → ℂ := fun z => h₂' (g₁ z⁻¹)
  let γ : ℂ → ℂ := fun w => (h₁' (g₂ w))⁻¹
  have hinv : ContinuousOn (fun z : ℂ => z⁻¹) (sphere 0 1) :=
    continuousOn_id.inv₀ fun z hz => ne_zero_of_sphere hz
  have m : BdMatch (sphere 0 1) (sphere 0 1) β γ := by
    refine ⟨fun z hz => hh₂s (hb ▸ hg₁s (inv_mem_sphere hz)), fun w hw =>
      inv_mem_sphere (hh₁s (hb ▸ hg₂s hw)), fun z hz => ?_, fun w hw => ?_, ?_, ?_⟩
    · show (h₁' (g₂ (h₂' (g₁ z⁻¹))))⁻¹ = z
      have h1 : g₁ z⁻¹ ∈ Δ₂ := hsub₂ (hb ▸ hg₁s (inv_mem_sphere hz))
      rw [c₂.gh h1, c₁.hg (hA (inv_mem_sphere hz)), inv_inv]
    · show h₂' (g₁ (h₁' (g₂ w))⁻¹⁻¹) = w
      have h1 : g₂ w ∈ Δ₁ := hsub₁ (hb.symm ▸ hg₂s hw)
      rw [inv_inv, c₁.gh h1, c₂.hg (hA hw)]
    · refine c₂.hc.comp ((c₁.gc.mono hA).comp hinv fun z hz => inv_mem_sphere hz) fun z hz => ?_
      exact hsub₂ (hb ▸ hg₁s (inv_mem_sphere hz))
    · exact ((c₁.hc.comp (c₂.gc.mono hA) fun w hw => hsub₁ (hb.symm ▸ hg₂s hw)).inv₀ fun w hw =>
        ne_zero_of_sphere (hh₁s (hb ▸ hg₂s hw)))
  obtain ⟨ψ, χ, m', hψ⟩ := exists_bdMatch_closedInner ⟨φ₀⟩ ⟨φ₀⟩ m
  rw [closedInner_sphere] at m'
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := id m'
  let G₂ : ℂ → S := g₂ ∘ ψ
  have hG₂c : ContinuousOn G₂ (closedBall 0 1) := c₂.gc.comp n5 n1
  have hG₂s : ∀ z ∈ sphere (0 : ℂ) 1, G₂ z = g₁ z⁻¹ := fun z hz => by
    show g₂ (ψ z) = g₁ z⁻¹
    rw [hψ hz]
    exact c₂.gh (hsub₂ (hb ▸ hg₁s (inv_mem_sphere hz)))
  have hG₂i : InjOn G₂ (closedBall 0 1) := fun z hz w hw he => by
    have h1 := c₂.injOn (n1 hz) (n1 hw) he
    exact n3.injOn hz hw h1
  have hsph : Continuous sph := isOpenEmbedding_sph.continuous
  obtain ⟨s₁, hs₁c, hs₁l⟩ := exists_inv_of_compact (isCompact_closedBall (0 : ℂ) 1) hsph
    isOpenEmbedding_sph.injective.injOn
  obtain ⟨s₂, hs₂c, hs₂l⟩ := exists_inv_of_compact (isCompact_closedBall (0 : ℂ) 1) continuous_rsph
    rsph_injective.injOn
  let D₁ := sph '' closedBall 0 1
  let D₂ := rsph '' closedBall 0 1
  have hD₁cl : IsClosed D₁ := ((isCompact_closedBall (0 : ℂ) 1).image hsph).isClosed
  have hD₂cl : IsClosed D₂ := ((isCompact_closedBall (0 : ℂ) 1).image continuous_rsph).isClosed
  let T : OnePoint EuclideanPlane → S := fun p => if p ∈ D₁ then g₁ (s₁ p) else G₂ (s₂ p)
  have hT₁ : ∀ z ∈ closedBall (0 : ℂ) 1, T (sph z) = g₁ z := fun z hz => by
    have h1 : sph z ∈ D₁ := mem_image_of_mem sph hz
    simp only [T, h1, ite_true]
    rw [hs₁l hz]
  have hT₂ : ∀ z ∈ closedBall (0 : ℂ) 1, T (rsph z) = G₂ z := fun z hz => by
    by_cases h1 : rsph z ∈ D₁
    · have h2 : rsph z ∈ sph '' sphere 0 1 := by
        rw [← meet_sph]
        exact ⟨h1, z, hz, rfl⟩
      rw [← rsph_sphere] at h2
      obtain ⟨w, hw, he⟩ := h2
      obtain rfl := rsph_injective he
      rw [rsph_of_ne (ne_zero_of_sphere hw), hT₁ _ (hA (inv_mem_sphere hw)), hG₂s w hw]
    · simp only [T, h1, ite_false]
      rw [hs₂l hz]
  have hTc : Continuous T := by
    have hon₁ : ContinuousOn T D₁ := by
      refine (c₁.gc.comp hs₁c ?_).congr ?_
      · rintro _ ⟨z, hz, rfl⟩
        show s₁ (sph z) ∈ closedBall 0 1
        rwa [hs₁l hz]
      · rintro _ ⟨z, hz, rfl⟩
        show T (sph z) = g₁ (s₁ (sph z))
        rw [hT₁ z hz, hs₁l hz]
    have hon₂ : ContinuousOn T D₂ := by
      refine (hG₂c.comp hs₂c ?_).congr ?_
      · rintro _ ⟨z, hz, rfl⟩
        show s₂ (rsph z) ∈ closedBall 0 1
        rwa [hs₂l hz]
      · rintro _ ⟨z, hz, rfl⟩
        show T (rsph z) = G₂ (s₂ (rsph z))
        rw [hT₂ z hz, hs₂l hz]
    have h1 := hon₁.union_of_isClosed hon₂ hD₁cl hD₂cl
    rw [show D₁ ∪ D₂ = univ from cover_sph, continuousOn_univ] at h1
    exact h1
  have hcross : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ w ∈ closedBall (0 : ℂ) 1, g₁ z = G₂ w →
      sph z = rsph w := by
    intro z hz w hw he
    have hmem : g₁ z ∈ Δ₁ ∩ Δ₂ := ⟨c₁.gm hz, by rw [he]; exact c₂.gm (n1 hw)⟩
    rw [hm] at hmem
    have hzs : z ∈ sphere (0 : ℂ) 1 := by
      rw [← c₁.g_sphere] at hmem
      obtain ⟨v, hv, hve⟩ := hmem
      obtain rfl := c₁.injOn (hA hv) hz hve
      exact hv
    have hws : w ∈ sphere (0 : ℂ) 1 := by
      rw [hb, he, ← c₂.g_sphere] at hmem
      obtain ⟨v, hv, hve⟩ := hmem
      have h3 : v = ψ w := c₂.injOn (hA hv) (n1 hw) hve
      have h4 : sphere (0 : ℂ) 1 = ψ '' sphere 0 1 := by
        rw [hψ.image_eq, m.image_eq]
      rw [h3, h4] at hv
      obtain ⟨v', hv', hve'⟩ := hv
      obtain rfl := n3.injOn (hA hv') hw hve'
      exact hv'
    rw [hG₂s w hws] at he
    have h5 := c₁.injOn hz (hA (inv_mem_sphere hws)) he
    rw [rsph_of_ne (ne_zero_of_sphere hws), h5]
  have hcov : ∀ p, (∃ z ∈ closedBall (0 : ℂ) 1, p = sph z) ∨ ∃ z ∈ closedBall (0 : ℂ) 1, p = rsph z :=
    fun p => by
      have h1 : p ∈ D₁ ∪ D₂ := by
        rw [show D₁ ∪ D₂ = univ from cover_sph]
        exact mem_univ p
      rcases h1 with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
      · exact Or.inl ⟨z, hz, rfl⟩
      · exact Or.inr ⟨z, hz, rfl⟩
  refine ⟨T, hTc, ?_, ?_⟩
  · intro p p' he
    rcases hcov p with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ <;> rcases hcov p' with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · rw [hT₁ z hz, hT₁ w hw] at he
      rw [c₁.injOn hz hw he]
    · rw [hT₁ z hz, hT₂ w hw] at he
      exact hcross z hz w hw he
    · rw [hT₂ z hz, hT₁ w hw] at he
      exact (hcross w hw z hz he.symm).symm
    · rw [hT₂ z hz, hT₂ w hw] at he
      rw [hG₂i hz hw he]
  · ext x
    constructor
    · rintro ⟨p, rfl⟩
      rcases hcov p with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
      · rw [hT₁ z hz]
        exact Or.inl (c₁.gm hz)
      · rw [hT₂ z hz]
        exact Or.inr (c₂.gm (n1 hz))
    · rintro (hx | hx)
      · exact ⟨sph (h₁' x), by rw [hT₁ _ (c₁.hm hx)]; exact c₁.gh hx⟩
      · refine ⟨rsph (χ (h₂' x)), ?_⟩
        rw [hT₂ _ (n2 (c₂.hm hx))]
        show g₂ (ψ (χ (h₂' x))) = x
        rw [n4 (c₂.hm hx)]
        exact c₂.gh hx
theorem isSphere_of_map [CompactSpace S] [T2Space S] [PreconnectedSpace S]
    (hman : ∀ x : S, IsManifoldPoint x) {T : OnePoint EuclideanPlane → S} (hT : Continuous T)
    (hi : Function.Injective T) : IsSphere S := by
  have hopen : IsOpen (range T) := by
    refine isOpen_iff_forall_mem_open.mpr ?_
    rintro _ ⟨p, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q : OnePoint EuclideanPlane, q ≠ p := by
      by_cases hp : p = ∞
      · exact ⟨sph 0, hp ▸ sph_ne_infty 0⟩
      · exact ⟨∞, Ne.symm hp⟩
    obtain ⟨H, hH⟩ := exists_homeomorph_onePoint q
    let ρ : ℂ → S := fun z => T (H.symm (sph z))
    have hρc : Continuous ρ :=
      hT.comp (H.symm.continuous.comp isOpenEmbedding_sph.continuous)
    have hρi : InjOn ρ univ := fun z _ w _ he =>
      isOpenEmbedding_sph.injective (H.symm.injective (hi he))
    have hO := isOpen_image_of_manifold isOpen_univ hρc.continuousOn hρi fun _ _ => hman _
    refine ⟨_, ?_, hO, ?_⟩
    · rintro _ ⟨z, -, rfl⟩
      exact ⟨_, rfl⟩
    · rcases eq_infty_or_sph (H p) with h | ⟨z, hz⟩
      · exact absurd (H.injective (h.trans hH.symm)) (Ne.symm hq)
      · exact ⟨z, mem_univ _, by
          show T (H.symm (sph z)) = T p
          rw [← hz, H.symm_apply_apply]⟩
  have hcl : IsClosed (range T) := (isCompact_range hT).isClosed
  have hu : range T = univ := IsClopen.eq_univ ⟨hcl, hopen⟩ (range_nonempty T)
  have hb : Function.Bijective T := ⟨hi, range_eq_univ.mp hu⟩
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective T hb) hT).symm⟩
theorem eq_of_discBd_eq (hS : IsSurface S) [PreconnectedSpace S] (hns : ¬ IsSphere S) {Δ₁ Δ₂ : Set S}
    (h₁ : IsClosedDisc Δ₁) (h₂ : IsClosedDisc Δ₂) (hb : discBd Δ₁ = discBd Δ₂) : Δ₁ = Δ₂ := by
  obtain ⟨hcpt, ht2, hman⟩ := hS
  obtain ⟨h₁', g₁, c₁⟩ := h₁.exists_isChart
  obtain ⟨h₂', g₂, c₂⟩ := h₂.exists_isChart
  obtain ⟨u1, d1⟩ := c₁.union_ball
  obtain ⟨u2, d2⟩ := c₂.union_ball
  have o1 := c₁.isOpen_image_ball hman
  have o2 := c₂.isOpen_image_ball hman
  have p1 : IsPreconnected (g₁ '' ball 0 1) :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image g₁ (c₁.gc.mono ball_subset_closedBall)
  have p2 : IsPreconnected (g₂ '' ball 0 1) :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image g₂ (c₂.gc.mono ball_subset_closedBall)
  have cl1 : IsClosed (g₁ '' ball 0 1 ∪ discBd Δ₁) := by
    rw [u1]
    exact h₁.isCompact.isClosed
  have cl2 : IsClosed (g₂ '' ball 0 1 ∪ discBd Δ₁) := by
    rw [hb, u2]
    exact h₂.isCompact.isClosed
  by_cases hne : (g₁ '' ball 0 1 ∩ g₂ '' ball 0 1).Nonempty
  · have s1 := subset_of_side p1 o2 cl2 d1 hne
    have s2 := subset_of_side p2 o1 cl1 (hb ▸ d2) (by rwa [inter_comm])
    rw [← u1, ← u2, Subset.antisymm s1 s2, hb]
  · exfalso
    have hm : Δ₁ ∩ Δ₂ = discBd Δ₁ := by
      refine Subset.antisymm ?_ fun x hx => ⟨discBd_subset _ hx, discBd_subset _ (hb ▸ hx)⟩
      rintro x ⟨hx1, hx2⟩
      rw [← u1] at hx1
      rw [← u2] at hx2
      rcases hx1 with h1 | h1
      · rcases hx2 with h2 | h2
        · exact absurd ⟨x, h1, h2⟩ hne
        · exact hb ▸ h2
      · exact h1
    obtain ⟨T, hT, hi, -⟩ := exists_sphere_map h₁ h₂ hb hm
    exact hns (isSphere_of_map hman hT hi)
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
namespace GraphMinor.Surface
open Set Topology Metric

variable {S : Type} [TopologicalSpace S]
theorem IsOArc.isPreconnected {F : Set S} (hF : IsOArc F) : IsPreconnected F := by
  obtain ⟨φ⟩ := hF
  have h : range (fun w : Circle => (φ w).1) = F := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact (φ w).2
    · intro hz
      exact ⟨φ.symm ⟨z, hz⟩, by simp⟩
  rw [← h]
  exact isPreconnected_range (continuous_subtype_val.comp φ.continuous)
end GraphMinor.Surface
end
section
namespace GraphMinor.GM14
open Set Topology Graph GraphMinor.Surface GraphMinor.GM10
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
end SurfaceDefs
end GraphMinor.GM14
end
section
namespace GraphMinor.Surface
open Set Topology

private noncomputable def complexPlaneHomeo : ℂ ≃ₜ EuclideanPlane := complexPlane.toHomeomorph
private theorem image_component (A : Set ℂ) {a : ℂ} (ha : a ∈ Aᶜ) :
    complexPlaneHomeo '' connectedComponentIn Aᶜ a =
      connectedComponentIn (complexPlaneHomeo '' A)ᶜ (complexPlaneHomeo a) := by
  rw [complexPlaneHomeo.image_connectedComponentIn ha, image_compl_eq complexPlaneHomeo.bijective]
private theorem image_symm (A : Set EuclideanPlane) :
    complexPlaneHomeo '' (complexPlaneHomeo.symm '' A) = A := by
  rw [← image_comp]
  simp
theorem isPreconnected_compl_of_isLine {L : Set EuclideanPlane} (hL : IsLine L) :
    IsPreconnected Lᶜ := by
  obtain ⟨φ⟩ := hL
  set L' : Set ℂ := complexPlaneHomeo.symm '' L with hL'
  have φ' : unitInterval ≃ₜ L' := φ.trans (complexPlaneHomeo.symm.image L)
  have hcomp : ∀ a b : EuclideanPlane, a ∈ Lᶜ → b ∈ Lᶜ → b ∈ connectedComponentIn Lᶜ a := by
    intro a b ha hb
    have ha' : complexPlaneHomeo.symm a ∉ L' := by
      rintro ⟨x, hx, h⟩
      rw [complexPlaneHomeo.symm.injective h] at hx
      exact ha hx
    have hb' : complexPlaneHomeo.symm b ∉ L' := by
      rintro ⟨x, hx, h⟩
      rw [complexPlaneHomeo.symm.injective h] at hx
      exact hb hx
    have heq := component_eq_of_arc φ' ha' hb'
    have hmem : complexPlaneHomeo.symm b ∈ connectedComponentIn L'ᶜ (complexPlaneHomeo.symm a) := by
      rw [heq]
      exact mem_connectedComponentIn hb'
    have himg := mem_image_of_mem complexPlaneHomeo hmem
    rw [image_component _ ha', hL', image_symm] at himg
    simpa using himg
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  exact ⟨connectedComponentIn Lᶜ a, connectedComponentIn_subset _ _,
    mem_connectedComponentIn ha, hcomp a b ha hb, isPreconnected_connectedComponentIn⟩
theorem janiszewski_plane {A B : Set EuclideanPlane} (hA : IsCompact A) (hB : IsCompact B)
    (hAB : IsPreconnected (A ∩ B)) {x y : EuclideanPlane} (hx : x ∉ A ∪ B) (hy : y ∉ A ∪ B)
    (h₁ : y ∈ connectedComponentIn Aᶜ x) (h₂ : y ∈ connectedComponentIn Bᶜ x) :
    y ∈ connectedComponentIn (A ∪ B)ᶜ x := by
  let f := complexPlaneHomeo.symm
  have hn : ∀ {C : Set EuclideanPlane} {z : EuclideanPlane}, z ∉ C → f z ∉ f '' C := by
    rintro C z hz ⟨w, hw, h⟩
    rw [f.injective h] at hw
    exact hz hw
  have comp : ∀ {C : Set EuclideanPlane}, y ∈ connectedComponentIn Cᶜ x → x ∉ C →
      f y ∈ connectedComponentIn (f '' C)ᶜ (f x) := by
    intro C h hxC
    have hm := mem_image_of_mem f h
    rw [f.image_connectedComponentIn hxC, image_compl_eq f.bijective] at hm
    exact hm
  have hxA : x ∉ A := fun h => hx (Or.inl h)
  have hxB : x ∉ B := fun h => hx (Or.inr h)
  have hmem := janiszewski (K₁ := f '' A) (K₂ := f '' B) (hA.image f.continuous)
    (hB.image f.continuous)
    (by rw [← image_inter f.injective]; exact hAB.image _ f.continuous.continuousOn)
    (by rw [← image_union]; exact hn hx) (by rw [← image_union]; exact hn hy)
    (comp h₁ hxA) (comp h₂ hxB)
  rw [← image_union] at hmem
  have him := mem_image_of_mem complexPlaneHomeo hmem
  have hmemc : f x ∈ (f '' (A ∪ B))ᶜ := hn hx
  rw [image_component _ hmemc] at him
  have himg : complexPlaneHomeo '' (f '' (A ∪ B)) = A ∪ B := image_symm _
  rw [himg] at him
  simpa [f] using him
theorem IsClosedSurface.isSurface {S : Type} [TopologicalSpace S] (h : IsClosedSurface S) :
    IsSurface S :=
  ⟨h.1, h.2.1, fun x => (h.2.2 x).isManifoldPoint⟩
end GraphMinor.Surface
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface

variable {S : Type} [TopologicalSpace S]
theorem exists_reparam {a b : unitInterval} (hab : a < b) :
    ∃ ρ : unitInterval → unitInterval, Continuous ρ ∧ Function.Injective ρ ∧
      range ρ = Icc a b ∧ ρ 0 = a ∧ ρ 1 = b := by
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
  refine ⟨ρ, ?_, ?_, ?_, Subtype.ext (by simp [ρ]), Subtype.ext (by simp [ρ])⟩
  · refine Continuous.subtype_mk ?_ _
    fun_prop
  · intro u v h
    have h₁ : (a : ℝ) + u.1 * (b - a) = a + v.1 * (b - a) := congrArg Subtype.val h
    have hd : ((b : ℝ) - a) ≠ 0 := by linarith
    exact Subtype.ext (mul_right_cancel₀ hd (add_left_cancel h₁))
  · ext t
    constructor
    · rintro ⟨u, rfl⟩
      have hu₀ := u.2.1
      have hu₁ := u.2.2
      constructor
      · have : 0 ≤ u.1 * ((b : ℝ) - a) := mul_nonneg hu₀ (by linarith)
        exact Subtype.mk_le_mk.mpr (by linarith)
      · have : u.1 * ((b : ℝ) - a) ≤ 1 * ((b : ℝ) - a) :=
          mul_le_mul_of_nonneg_right hu₁ (by linarith)
        exact Subtype.mk_le_mk.mpr (by linarith)
    · intro ht
      have ht₁ : (a : ℝ) ≤ t := ht.1
      have ht₂ : (t : ℝ) ≤ b := ht.2
      have hd : (0 : ℝ) < b - a := by linarith
      have hu : ((t : ℝ) - a) / (b - a) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by linarith)⟩
      refine ⟨⟨_, hu⟩, Subtype.ext ?_⟩
      change (a : ℝ) + ((t : ℝ) - a) / (b - a) * (b - a) = t
      field_simp
      ring
variable [T2Space S]
theorem exists_leaf_nbhd (hS : IsClosedSurface S) (Γ : Drawing S) {e : Set S} (he : e ∈ Γ.E)
    {u v : S} (huv : u ≠ v) (hcap : closure e ∩ Γ.V = {u, v}) (hL : IsLineWithEnds (closure e) u v)
    (hleaf : ∀ f ∈ Γ.E, f ≠ e → v ∉ closure f) {N : Set S} (hN : IsOpen N) (hvN : v ∈ N) :
    ∃ Z : Set S, IsOpen Z ∧ v ∈ Z ∧ ∀ x ∈ Z, x ∉ Γ.U → ∀ y ∈ Z, y ∉ Γ.U →
      ∃ A : Set S, IsPreconnected A ∧ Disjoint A Γ.U ∧ x ∈ A ∧ y ∈ A ∧ A ⊆ N := by
  obtain ⟨f, hf0, hf1⟩ := hL
  let φ : unitInterval → S := fun t => (f t).1
  have hφ : Continuous φ := continuous_subtype_val.comp f.continuous
  have hφinj : Function.Injective φ := fun s t h => f.injective (Subtype.ext h)
  have hφr : ∀ x ∈ closure e, ∃ t, φ t = x := fun x hx => ⟨f.symm ⟨x, hx⟩, by simp [φ]⟩
  have huV : u ∈ Γ.V := by
    have : u ∈ closure e ∩ Γ.V := by rw [hcap]; simp
    exact this.2
  have hvV : v ∈ Γ.V := by
    have : v ∈ closure e ∩ Γ.V := by rw [hcap]; simp
    exact this.2
  let Bad : Set S := (Γ.V \ {v}) ∪ ⋃ g ∈ Γ.E \ {e}, closure g
  have hBad : IsClosed Bad :=
    (Γ.finite_V.subset sdiff_subset).isClosed.union
      ((Γ.finite_edges.subset sdiff_subset).isClosed_biUnion fun _ _ => isClosed_closure)
  have hvBad : v ∉ Bad := by
    rintro (h | h)
    · exact h.2 rfl
    · obtain ⟨g, ⟨hg, hge⟩, hvg⟩ := mem_iUnion₂.mp h
      exact hleaf g hg hge hvg
  have huBad : u ∈ Bad := Or.inl ⟨huV, huv⟩
  have hUsub : ∀ x ∈ Γ.U, x ∈ Bad ∨ x ∈ closure e := by
    intro x hx
    rw [Γ.U_eq] at hx
    rcases hx with hx | hx
    · by_cases hxv : x = v
      · refine Or.inr ?_
        rw [hxv]
        have : v ∈ closure e ∩ Γ.V := by rw [hcap]; simp
        exact this.1
      · exact Or.inl (Or.inl ⟨hx, hxv⟩)
    · obtain ⟨g, hg, hxg⟩ := mem_iUnion₂.mp hx
      by_cases hge : g = e
      · exact Or.inr (hge ▸ hxg)
      · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨g, ⟨hg, hge⟩, hxg⟩))
  obtain ⟨V₀, hV₀, hvV₀, ⟨h⟩⟩ := hS.2.2 v
  let T : OpenUnitDisc → S := fun y => (h.symm y).1
  have hT : Continuous T := continuous_subtype_val.comp h.symm.continuous
  have hTinj : Function.Injective T := fun x y hxy => h.symm.injective (Subtype.ext hxy)
  have hTopen : IsOpenMap T :=
    hV₀.isOpenEmbedding_subtypeVal.isOpenMap.comp h.symm.isOpenMap
  have hTV : ∀ y, T y ∈ V₀ := fun y => (h.symm y).2
  have hTh : ∀ (x : S) (hx : x ∈ V₀), T (h ⟨x, hx⟩) = x := by intro x hx; simp [T]
  have hhT : ∀ y, h ⟨T y, hTV y⟩ = y := by intro y; simp [T]
  let c : OpenUnitDisc := h ⟨v, hvV₀⟩
  have hTc : T c = v := hTh v hvV₀
  let Pb : Set OpenUnitDisc := {y | T y ∉ Bad ∧ T y ∈ N}
  have hPb : IsOpen Pb := (hBad.isOpen_compl.inter hN).preimage hT
  have hPb' : IsOpen (Subtype.val '' Pb : Set EuclideanPlane) :=
    Metric.isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap _ hPb
  have hcPb : (c : EuclideanPlane) ∈ (Subtype.val '' Pb : Set EuclideanPlane) :=
    ⟨c, by simpa [Pb, hTc] using ⟨hvBad, hvN⟩, rfl⟩
  obtain ⟨ρ', hρ', hball⟩ := Metric.isOpen_iff.mp hPb' _ hcPb
  let ρ₀ : ℝ := ρ' / 2
  have hρ₀ : 0 < ρ₀ := half_pos hρ'
  have hCB : Metric.closedBall (c : EuclideanPlane) ρ₀ ⊆ Subtype.val '' Pb :=
    (Metric.closedBall_subset_ball (half_lt_self hρ')).trans hball
  have hCBo : ∀ z ∈ Metric.closedBall (c : EuclideanPlane) ρ₀, z ∈ OpenUnitDisc := by
    intro z hz
    obtain ⟨y, -, rfl⟩ := hCB hz
    exact y.2
  have hCBgood : ∀ z (hz : z ∈ Metric.closedBall (c : EuclideanPlane) ρ₀),
      T ⟨z, hCBo z hz⟩ ∉ Bad := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := hCB hz
    exact hy.1
  let BO : Set OpenUnitDisc := Subtype.val ⁻¹' Metric.ball (c : EuclideanPlane) ρ₀
  have hBO : IsOpen BO := Metric.isOpen_ball.preimage continuous_subtype_val
  have hYO : IsOpen (T '' BO) := hTopen _ hBO
  let BC : Set OpenUnitDisc := Subtype.val ⁻¹' Metric.closedBall (c : EuclideanPlane) ρ₀
  have hBCcpt : IsCompact BC := by
    have : (Subtype.val '' BC : Set EuclideanPlane) =
        Metric.closedBall (c : EuclideanPlane) ρ₀ := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hz
        exact ⟨⟨z, hCBo z hz⟩, hz, rfl⟩
    have hh : IsCompact (Subtype.val '' BC : Set EuclideanPlane) := by
      rw [this]
      exact isCompact_closedBall _ _
    exact Metric.isOpen_ball.isOpenEmbedding_subtypeVal.isInducing.isCompact_iff.mpr hh
  have hYC : IsClosed (T '' BC) := (hBCcpt.image hT).isClosed
  have hBOC : BO ⊆ BC := fun y hy => Metric.ball_subset_closedBall hy
  have hφ0 : φ 0 = u := hf0
  have hφ1 : φ 1 = v := hf1
  have huBC : u ∉ T '' BC := by
    rintro ⟨y, hy, hyu⟩
    exact hCBgood y.1 hy (by simpa [hyu] using huBad)
  have hcBO : c ∈ BO := by simp [BO, hρ₀]
  have hvYO : v ∈ T '' BO := ⟨c, hcBO, hTc⟩
  have hC₁ : IsCompact {t : unitInterval | φ t ∉ T '' BO} :=
    (hYO.isClosed_compl.preimage hφ).isCompact
  obtain ⟨a, ha, hamax⟩ := hC₁.exists_isGreatest
    ⟨0, fun h' => huBC (hφ0 ▸ image_mono hBOC h')⟩
  have ha1 : a < 1 := lt_of_le_of_ne (unitInterval.le_one _) fun h' => ha (h' ▸ hφ1 ▸ hvYO)
  have hlate : ∀ t, a < t → φ t ∈ T '' BO := by
    intro t ht
    by_contra hcon
    exact absurd (hamax hcon) (not_le.mpr ht)
  have hφaBC : φ a ∈ T '' BC := by
    have h₁ : a ∈ closure (Ioi a) := by
      rw [closure_Ioi' (⟨1, ha1⟩ : (Ioi a).Nonempty)]
      exact self_mem_Ici
    have h₂ : φ a ∈ closure (φ '' Ioi a) := image_closure_subset_closure_image hφ ⟨a, h₁, rfl⟩
    refine hYC.closure_subset_iff.mpr ?_ h₂
    rintro _ ⟨t, ht, rfl⟩
    exact image_mono hBOC (hlate t ht)
  obtain ⟨σ, hσ, hσinj, hσr, hσ0, hσ1⟩ := exists_reparam ha1
  have hσa : ∀ s, a ≤ σ s := fun s => (show σ s ∈ Icc a 1 from hσr ▸ mem_range_self s).1
  have hkBC : ∀ s, φ (σ s) ∈ T '' BC := by
    intro s
    rcases eq_or_lt_of_le (hσa s) with h' | h'
    · rw [← h']
      exact hφaBC
    · exact image_mono hBOC (hlate _ h')
  have hkV : ∀ s, φ (σ s) ∈ V₀ := by
    intro s
    obtain ⟨y, -, hy⟩ := hkBC s
    exact hy ▸ hTV y
  let ψ : unitInterval → EuclideanPlane := fun s => (h ⟨φ (σ s), hkV s⟩).1
  have hψ : Continuous ψ := by
    refine continuous_subtype_val.comp (h.continuous.comp ?_)
    exact Continuous.subtype_mk (hφ.comp hσ) _
  have hψinj : Function.Injective ψ := by
    intro s s' hss
    have h₁ := h.injective (Subtype.ext hss)
    have h₂ : φ (σ s) = φ (σ s') := congrArg (fun z : V₀ => z.1) h₁
    exact hσinj (hφinj h₂)
  have hTψ : ∀ s, T (h ⟨φ (σ s), hkV s⟩) = φ (σ s) := fun s => hTh _ _
  have hψBC : ∀ s, ψ s ∈ Metric.closedBall (c : EuclideanPlane) ρ₀ := by
    intro s
    obtain ⟨y, hy, hyeq⟩ := hkBC s
    have : h ⟨φ (σ s), hkV s⟩ = y := hTinj ((hTψ s).trans hyeq.symm)
    change (h ⟨φ (σ s), hkV s⟩ : EuclideanPlane) ∈ _
    rw [this]
    exact hy
  have hψBO : ∀ s, a < σ s → ψ s ∈ Metric.ball (c : EuclideanPlane) ρ₀ := by
    intro s hs
    obtain ⟨y, hy, hyeq⟩ := hlate _ hs
    have : h ⟨φ (σ s), hkV s⟩ = y := hTinj ((hTψ s).trans hyeq.symm)
    change (h ⟨φ (σ s), hkV s⟩ : EuclideanPlane) ∈ _
    rw [this]
    exact hy
  have hJline : IsLine (range ψ) := by
    refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective ψ hψinj)
      hψ.rangeFactorization⟩
  let M : Set EuclideanPlane := Subtype.val '' (BC ∩ T ⁻¹' (φ '' Iic a))
  have hMcpt : IsCompact M := by
    have hcl : IsClosed (φ '' Iic a) := (isClosed_Iic.isCompact.image hφ).isClosed
    have : IsCompact (BC ∩ T ⁻¹' (φ '' Iic a)) := hBCcpt.inter_right (hcl.preimage hT)
    exact this.image continuous_subtype_val
  let K : Set EuclideanPlane := Metric.sphere (c : EuclideanPlane) ρ₀ ∪ M
  have hKcpt : IsCompact K := (isCompact_sphere _ _).union hMcpt
  have hKJ : K ∩ range ψ = {ψ 0} := by
    ext x
    constructor
    · rintro ⟨hxK, s, rfl⟩
      have hs : σ s = a := by
        by_contra hne
        have hlt : a < σ s := lt_of_le_of_ne (hσa s) (Ne.symm hne)
        rcases hxK with hxK | ⟨z, ⟨-, t, ht, htz⟩, hzs⟩
        · have h₁ := hψBO s hlt
          exact absurd hxK (ne_of_lt (Metric.mem_ball.mp h₁))
        · have hzeq : z = h ⟨φ (σ s), hkV s⟩ := Subtype.ext hzs
          have h₁ : φ t = φ (σ s) := by rw [htz, hzeq, hTψ]
          have h₂ : t = σ s := hφinj h₁
          exact absurd (h₂ ▸ ht) (not_le.mpr hlt)
      have : s = 0 := hσinj (hs.trans hσ0.symm)
      rw [this]
      exact rfl
    · intro hx
      rw [mem_singleton_iff.mp hx]
      refine ⟨Or.inr ⟨h ⟨φ (σ 0), hkV 0⟩, ⟨hψBC 0, a, le_refl a, ?_⟩, rfl⟩, mem_range_self 0⟩
      rw [hTψ, hσ0]
  have hKJconn : IsConnected (K ∩ range ψ) := by
    rw [hKJ]
    exact isConnected_singleton
  have hcK : (c : EuclideanPlane) ∉ K := by
    rintro (h' | ⟨z, ⟨-, t, ht, htz⟩, hzc⟩)
    · have : dist (c : EuclideanPlane) c = ρ₀ := h'
      rw [dist_self] at this
      exact hρ₀.ne this
    · have hzeq : z = c := Subtype.ext hzc
      have h₁ : φ t = φ 1 := by rw [htz, hzeq, hTc, hφ1]
      have h₂ : t = 1 := hφinj h₁
      exact absurd (h₂ ▸ ht) (not_le.mpr ha1)
  obtain ⟨ρ₂, hρ₂, hballK⟩ := Metric.isOpen_iff.mp hKcpt.isClosed.isOpen_compl _ hcK
  let ρ₃ : ℝ := min ρ₂ ρ₀
  have hρ₃ : 0 < ρ₃ := lt_min hρ₂ hρ₀
  have hsmall : Metric.ball (c : EuclideanPlane) ρ₃ ⊆ Kᶜ :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hballK
  have hsmall₀ : Metric.ball (c : EuclideanPlane) ρ₃ ⊆ Metric.ball (c : EuclideanPlane) ρ₀ :=
    Metric.ball_subset_ball (min_le_right _ _)
  let B₃ : Set OpenUnitDisc := Subtype.val ⁻¹' Metric.ball (c : EuclideanPlane) ρ₃
  refine ⟨T '' B₃, hTopen _ (Metric.isOpen_ball.preimage continuous_subtype_val),
    ⟨c, by simp [B₃, hρ₃], hTc⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ hxU _ ⟨y, hy, rfl⟩ hyU
  have hoff : ∀ z : OpenUnitDisc, T z ∉ Γ.U → (z : EuclideanPlane) ∉ range ψ := by
    rintro z hz ⟨s, hs⟩
    have hzeq : h ⟨φ (σ s), hkV s⟩ = z := Subtype.ext hs
    have h₁ : T z = φ (σ s) := by rw [← hzeq, hTψ]
    exact hz (h₁ ▸ Γ.closure_subset_U he (f (σ s)).2)
  have hxnot : (x : EuclideanPlane) ∉ K ∪ range ψ := by
    rintro (h' | h')
    · exact hsmall hx h'
    · exact hoff x hxU h'
  have hynot : (y : EuclideanPlane) ∉ K ∪ range ψ := by
    rintro (h' | h')
    · exact hsmall hy h'
    · exact hoff y hyU h'
  have hsameK : (y : EuclideanPlane) ∈ connectedComponentIn Kᶜ (x : EuclideanPlane) :=
    (convex_ball _ _).isPreconnected.subset_connectedComponentIn hx hsmall hy
  have hsameJ : (y : EuclideanPlane) ∈ connectedComponentIn (range ψ)ᶜ (x : EuclideanPlane) :=
    (isPreconnected_compl_of_isLine hJline).subset_connectedComponentIn (fun h' => hxnot (Or.inr h')) subset_rfl
      (fun h' => hynot (Or.inr h'))
  have hsame := janiszewski_plane hKcpt (isCompact_range hψ) hKJconn.isPreconnected hxnot hynot hsameK
    hsameJ
  let Cc : Set EuclideanPlane := connectedComponentIn (K ∪ range ψ)ᶜ (x : EuclideanPlane)
  have hCcconn : IsPreconnected Cc := isPreconnected_connectedComponentIn
  have hCcsub : Cc ⊆ (K ∪ range ψ)ᶜ := connectedComponentIn_subset _ _
  have hxCc : (x : EuclideanPlane) ∈ Cc := mem_connectedComponentIn hxnot
  have hCcball : Cc ⊆ Metric.ball (c : EuclideanPlane) ρ₀ := by
    refine hCcconn.subset_left_of_subset_union Metric.isOpen_ball
      (show IsOpen (Metric.closedBall (c : EuclideanPlane) ρ₀)ᶜ from
        Metric.isClosed_closedBall.isOpen_compl) ?_ ?_ ⟨x, hxCc, hsmall₀ hx⟩
    · exact disjoint_left.mpr fun z hz h' => h' (Metric.ball_subset_closedBall hz)
    · intro z hz
      by_cases hzb : z ∈ Metric.ball (c : EuclideanPlane) ρ₀
      · exact Or.inl hzb
      · refine Or.inr fun hzc => ?_
        have h₁ : dist z c = ρ₀ :=
          le_antisymm hzc (not_lt.mp hzb)
        exact hCcsub hz (Or.inl (Or.inl h₁))
  have hCcO : Cc ⊆ OpenUnitDisc := fun z hz => hCBo z (Metric.ball_subset_closedBall (hCcball hz))
  have hconn' : IsPreconnected (Subtype.val ⁻¹' Cc : Set OpenUnitDisc) := by
    refine (IsInducing.subtypeVal :
      IsInducing (Subtype.val : OpenUnitDisc → EuclideanPlane)).isPreconnected_image.mp ?_
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr hCcO]
    exact hCcconn
  refine ⟨T '' (Subtype.val ⁻¹' Cc), hconn'.image _ hT.continuousOn, ?_, ⟨x, hxCc, rfl⟩,
    ⟨y, hsame, rfl⟩, ?_⟩
  swap
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hwz⟩ := hCB (Metric.ball_subset_closedBall (hCcball hz))
    have : w = z := Subtype.ext hwz
    exact this ▸ hw.2
  refine disjoint_left.mpr ?_
  rintro _ ⟨z, hz, rfl⟩ hzU
  have hzB : (z : EuclideanPlane) ∈ Metric.closedBall (c : EuclideanPlane) ρ₀ :=
    Metric.ball_subset_closedBall (hCcball hz)
  rcases hUsub _ hzU with h' | h'
  · exact hCBgood z.1 hzB h'
  obtain ⟨t, ht⟩ := hφr _ h'
  rcases le_or_gt t a with hta | hta
  · exact hCcsub hz (Or.inl (Or.inr ⟨z, ⟨hzB, t, hta, ht⟩, rfl⟩))
  · have htm : t ∈ Icc a 1 := ⟨hta.le, unitInterval.le_one _⟩
    rw [← hσr] at htm
    obtain ⟨s, rfl⟩ := htm
    refine hCcsub hz (Or.inr ⟨s, ?_⟩)
    have : h ⟨φ (σ s), hkV s⟩ = z := hTinj ((hTψ s).trans ht)
    exact congrArg Subtype.val this
end GraphMinor.GM11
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
private theorem isPreconnected_compl_of_leaf (hS : IsClosedSurface S)
    (Γ : Drawing S) {e : Set S} (he : e ∈ Γ.E) {u v : S} (huv : u ≠ v)
    (hcap : closure e ∩ Γ.V = {u, v}) (hL : IsLineWithEnds (closure e) u v)
    (hleaf : ∀ f ∈ Γ.E, f ≠ e → v ∉ closure f) (hc : IsPreconnected (Γ.U \ e)ᶜ) :
    IsPreconnected Γ.Uᶜ := by
  have : T2Space S := hS.2.1
  have : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  have hvV : v ∈ Γ.V := by
    have : v ∈ closure e ∩ Γ.V := by rw [hcap]; simp
    exact this.2
  have hve : v ∈ closure e := by
    have : v ∈ closure e ∩ Γ.V := by rw [hcap]; simp
    exact this.1
  have hvnot : v ∉ e := fun h => (he.2.1 h).2 hvV
  let Bad : Set S := (Γ.V \ {v}) ∪ ⋃ g ∈ Γ.E \ {e}, closure g
  have hBad : IsClosed Bad :=
    (Γ.finite_V.subset sdiff_subset).isClosed.union
      ((Γ.finite_edges.subset sdiff_subset).isClosed_biUnion fun _ _ => isClosed_closure)
  have hBadeq : (Γ.U \ e) \ {v} = Bad := by
    rw [← deleteEdge_U Γ he, Drawing.U_eq, deleteEdge_E]
    have hV : (Γ.deleteEdge e).V = Γ.V := by
      apply subset_antisymm (Drawing.span_isSubdrawing Γ _ _).1
      intro x hx
      exact Or.inl ⟨hx, hx⟩
    rw [hV]
    ext x
    constructor
    · rintro ⟨hx | hx, hxv⟩
      · exact Or.inl ⟨hx, hxv⟩
      · exact Or.inr hx
    · rintro (hx | hx)
      · exact ⟨Or.inl hx.1, hx.2⟩
      · refine ⟨Or.inr hx, ?_⟩
        obtain ⟨g, ⟨hg, hge⟩, hxg⟩ := mem_iUnion₂.mp hx
        rintro rfl
        exact hleaf g hg hge hxg
  have hvBad : v ∉ Bad := by
    rw [← hBadeq]
    exact fun h => h.2 rfl
  have hBadU : ∀ x ∈ Bad, x ∈ Γ.U ∧ x ∉ e := by
    intro x hx
    rw [← hBadeq] at hx
    exact hx.1
  obtain ⟨Z₁, hZ₁, hvZ₁, hZ₁B, -, hZ₁cl⟩ := exists_punctured_nbhd hS hBad.isOpen_compl hvBad
  have hG : IsPreconnected Badᶜ := by
    refine hc.subset_closure ?_ ?_
    · intro x hx hxB
      exact hx (hBadU x hxB)
    · intro x hx
      by_cases hxv : x = v
      · rw [hxv]
        refine closure_mono ?_ hZ₁cl
        rintro y ⟨hyZ, hyv⟩ hyU
        exact hZ₁B hyZ (by rw [← hBadeq]; exact ⟨hyU, hyv⟩)
      · refine subset_closure fun hxU => hx ?_
        rw [← hBadeq]
        exact ⟨hxU, hxv⟩
  let T : Set S := e ∪ {v}
  have hGT : Badᶜ \ T = univ \ Γ.U := by
    ext x
    constructor
    · rintro ⟨hxB, hxT⟩
      refine ⟨mem_univ _, fun hxU => hxB ?_⟩
      rw [← hBadeq]
      exact ⟨⟨hxU, fun hxe => hxT (Or.inl hxe)⟩, fun hxv => hxT (Or.inr hxv)⟩
    · rintro ⟨-, hxU⟩
      refine ⟨fun hxB => hxU (hBadU x hxB).1, ?_⟩
      rintro (hxe | hxv)
      · exact hxU (he.2.1 hxe).1
      · exact hxU (Γ.V_subset_U (by rw [mem_singleton_iff.mp hxv]; exact hvV))
  have hclosed : IsClosed (Badᶜᶜ ∪ T) := by
    have : Badᶜᶜ ∪ T = Γ.U := by
      rw [compl_compl]
      ext x
      constructor
      · rintro (hx | hx | hx)
        · exact (hBadU x hx).1
        · exact (he.2.1 hx).1
        · exact Γ.V_subset_U (by rw [mem_singleton_iff.mp hx]; exact hvV)
      · intro hx
        by_cases hxe : x ∈ e
        · exact Or.inr (Or.inl hxe)
        by_cases hxv : x = v
        · exact Or.inr (Or.inr hxv)
        · refine Or.inl ?_
          rw [← hBadeq]
          exact ⟨⟨hx, hxe⟩, hxv⟩
    rw [this]
    exact Γ.isClosed_U
  obtain ⟨Z, hZ, hvZ, hZpts⟩ := exists_leaf_nbhd hS Γ he huv hcap hL hleaf isOpen_univ (mem_univ v)
  obtain ⟨p, hpZ, hpe⟩ := mem_closure_iff.mp hve Z hZ hvZ
  obtain ⟨W, A₁, A₂, hW, hpW, -, hsub, h₁, h₂, d₁, d₂, c₁, c₂⟩ := exists_edge_sides hS Γ he hpe
  have hWZ : IsOpen (W ∩ Z) := hW.inter hZ
  have hpWZ : p ∈ W ∩ Z := ⟨hpW, hpZ⟩
  obtain ⟨a₁, ha₁WZ, ha₁⟩ := mem_closure_iff.mp (c₁ ⟨hpe, hpW⟩) _ hWZ hpWZ
  obtain ⟨a₂, ha₂WZ, ha₂⟩ := mem_closure_iff.mp (c₂ ⟨hpe, hpW⟩) _ hWZ hpWZ
  have ha₁U : a₁ ∉ Γ.U := disjoint_left.mp d₁ ha₁
  have ha₂U : a₂ ∉ Γ.U := disjoint_left.mp d₂ ha₂
  have hcomp : IsPreconnected (univ \ Γ.U) → IsPreconnected Γ.Uᶜ := by
    intro h
    rwa [← compl_eq_univ_sdiff] at h
  apply hcomp
  rw [← hGT]
  refine isPreconnected_sdiff_of_local hBad.isOpen_compl hG hclosed
    ⟨v, hvBad, Or.inr rfl⟩ (a := a₁) (by rw [hGT]; exact ⟨mem_univ _, ha₁U⟩) ?_
  rw [hGT]
  rintro x hx ⟨t, ⟨-, ht⟩, htc⟩
  have hreg : connectedComponentIn (univ \ Γ.U) x ∈ Γ.R := (mem_R_iff Γ).mpr ⟨x, hx.2, rfl⟩
  set C := connectedComponentIn (univ \ Γ.U) x with hC
  have hCo : IsOpen C := region_isOpen hreg
  have hjoin : ∀ b ∈ C, b ∈ Z → ∀ a ∈ Z, a ∉ Γ.U → a ∈ C := by
    intro b hbC hbZ a haZ haU
    obtain ⟨A, hA, hAd, hbA, haA⟩ := hZpts b hbZ (region_subset hreg hbC) a haZ haU
    exact subset_region hreg hA hAd hbA hbC haA.1
  rcases ht with hte | htv
  · have hpc : p ∈ closure C := edge_subset_closure_of_incident hS he hreg ⟨t, hte, htc⟩ hpe
    obtain ⟨b, hbWZ, hbC⟩ := mem_closure_iff.mp hpc _ hWZ hpWZ
    rcases hsub ⟨hbWZ.1, region_subset hreg hbC⟩ with hb | hb
    · exact subset_region hreg h₁ d₁ hb hbC ha₁
    · have ha₂C : a₂ ∈ C := subset_region hreg h₂ d₂ hb hbC ha₂
      exact hjoin a₂ ha₂C ha₂WZ.2 a₁ ha₁WZ.2 ha₁U
  · obtain rfl : t = v := htv
    obtain ⟨b, hbZ, hbC⟩ := mem_closure_iff.mp htc Z hZ hvZ
    exact hjoin b hbC hbZ a₁ ha₁WZ.2 ha₁U
theorem isPreconnected_compl_of_noCircuit (hS : IsClosedSurface S) [PreconnectedSpace S]
    (Γ : Drawing S)
    (hno : ∀ C : Drawing S, C.IsCircuit → C.IsSubdrawing Γ → False) : IsPreconnected Γ.Uᶜ := by
  have : T2Space S := hS.2.1
  induction hn : Γ.E.ncard using Nat.strong_induction_on generalizing Γ with
  | _ n ih =>
    by_cases hE : Γ.E.Nonempty
    · obtain ⟨e, he, u, v, huv, hcap, hL, hleaf⟩ := exists_leaf hno hE
      refine isPreconnected_compl_of_leaf hS Γ he huv hcap hL hleaf ?_
      rw [← deleteEdge_U Γ he]
      have hlt : (Γ.deleteEdge e).E.ncard < n := by
        rw [deleteEdge_E, ← hn]
        exact Set.ncard_diff_singleton_lt_of_mem he Γ.finite_edges
      exact ih _ hlt (Γ.deleteEdge e)
        (fun C hC hCs => hno C hC (hCs.trans (deleteEdge_isSubdrawing Γ e))) rfl
    · have hU : Γ.U = Γ.V := by
        rw [Γ.U_eq]
        have hemp : Γ.E = ∅ := not_nonempty_iff_eq_empty.mp hE
        rw [hemp]
        simp
      rw [hU]
      exact isPreconnected_compl_finite hS Γ.finite_V
theorem region_eq_of_noCircuit (hS : IsClosedSurface S) [PreconnectedSpace S]
    {Γ : Drawing S}
    (hno : ∀ C : Drawing S, C.IsCircuit → C.IsSubdrawing Γ → False) {r₁ r₂ : Set S}
    (h₁ : r₁ ∈ Γ.R) (h₂ : r₂ ∈ Γ.R) : r₁ = r₂ := by
  have hc := isPreconnected_compl_of_noCircuit hS Γ hno
  obtain ⟨x, hx⟩ := region_nonempty h₁
  obtain ⟨y, hy⟩ := region_nonempty h₂
  have hy₁ : y ∈ r₁ := by
    obtain ⟨z, -, rfl⟩ := (mem_R_iff Γ).mp h₁
    rw [connectedComponentIn_eq hx]
    refine (compl_eq_univ_sdiff Γ.U ▸ hc).subset_connectedComponentIn
      (connectedComponentIn_subset _ _ hx) subset_rfl ?_
    exact ⟨mem_univ _, region_subset h₂ hy⟩
  exact region_eq_of_mem h₁ h₂ hy₁ hy
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface

theorem not_injective_sphere {c : EuclideanPlane} {s : ℝ} (hs : 0 < s)
    (g : Metric.sphere c s → ℝ) (hg : Continuous g) : ¬ Function.Injective g := by
  intro hinj
  have hrank : 1 < Module.rank ℝ EuclideanPlane := by
    apply Module.lt_rank_of_lt_finrank
    simp
  have hconn : IsPreconnected (univ : Set (Metric.sphere c s)) :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_sphere hrank c s) |>.isPreconnected_univ
  have hanti : ∀ x : Metric.sphere c s, c - (x.1 - c) ∈ Metric.sphere c s := by
    intro x
    have hx : ‖x.1 - c‖ = s := by simpa [dist_eq_norm] using x.2
    simp only [mem_sphere_iff_norm, sub_sub_cancel_left, norm_neg, hx]
  let σ : Metric.sphere c s → Metric.sphere c s := fun x => ⟨c - (x.1 - c), hanti x⟩
  have hσ : Continuous σ := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hσσ : ∀ x, σ (σ x) = x := fun x => Subtype.ext (by simp [σ])
  have hne : ∀ x, σ x ≠ x := by
    intro x h
    have hx : ‖x.1 - c‖ = s := by simpa [dist_eq_norm] using x.2
    have h₁ : c - (x.1 - c) = x.1 := congrArg Subtype.val h
    have h₂ : (2 : ℝ) • (x.1 - c) = 0 := by
      rw [two_smul]
      have : x.1 - c = -(x.1 - c) := by
        nth_rw 1 [← h₁]
        abel
      nth_rw 1 [this]
      simp
    have h₃ : x.1 - c = 0 := by simpa using h₂
    rw [h₃, norm_zero] at hx
    exact hs.ne hx
  let d : Metric.sphere c s → ℝ := fun x => g x - g (σ x)
  have hd : Continuous d := hg.sub (hg.comp hσ)
  obtain ⟨x⟩ : Nonempty (Metric.sphere c s) := by
    obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := c)).mpr hs.le
    exact ⟨⟨x, hx⟩⟩
  have hdσ : d (σ x) = - d x := by simp [d, hσσ]
  have hzero : (0 : ℝ) ∈ Icc (min (d x) (d (σ x))) (max (d x) (d (σ x))) := by
    rw [hdσ]
    rcases le_total (d x) 0 with h | h
    · exact ⟨le_trans (min_le_left _ _) h, le_trans (by linarith) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (by linarith), le_trans h (le_max_left _ _)⟩
  have hsub : Icc (min (d x) (d (σ x))) (max (d x) (d (σ x))) ⊆ d '' univ := by
    rcases le_total (d x) (d (σ x)) with h | h
    · rw [min_eq_left h, max_eq_right h]
      exact hconn.intermediate_value (mem_univ _) (mem_univ _) hd.continuousOn
    · rw [min_eq_right h, max_eq_left h]
      exact hconn.intermediate_value (mem_univ _) (mem_univ _) hd.continuousOn
  obtain ⟨y, -, hy⟩ := hsub hzero
  have : g y = g (σ y) := by linarith [show g y - g (σ y) = 0 from hy]
  exact hne y (hinj this).symm
variable {S : Type} [TopologicalSpace S] [T2Space S]
theorem closedDisc_not_subset_edge {Δ W : Set S} (hΔ : IsClosedDisc Δ) (hW : IsOpen W) {p : S}
    (hpW : p ∈ W) (hp : p ∈ Δ) (Γ : Drawing S) {e : Set S} (he : e ∈ Γ.E) : ¬ W ∩ Δ ⊆ e := by
  intro hsub
  obtain ⟨φ⟩ := hΔ
  let f : ClosedUnitDisc → S := fun x => (φ x).1
  have hf : Continuous f := continuous_subtype_val.comp φ.continuous
  have hfinj : Function.Injective f := fun x y h => φ.injective (Subtype.ext h)
  let c₀ : ClosedUnitDisc := φ.symm ⟨p, hp⟩
  have hfc : f c₀ = p := by simp [f, c₀]
  have hopen : IsOpen {x : ClosedUnitDisc | f x ∈ W} := hW.preimage hf
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen c₀ (by simpa [hfc] using hpW)
  have hcl : (c₀ : EuclideanPlane) ∈ closure (OpenUnitDisc : Set EuclideanPlane) := by
    have : closure (OpenUnitDisc : Set EuclideanPlane) = ClosedUnitDisc :=
      closure_ball _ one_ne_zero
    rw [this]
    exact c₀.2
  obtain ⟨w, hwb, hwO⟩ := Metric.mem_closure_iff.mp hcl δ hδ
  let P : Set EuclideanPlane := Metric.ball (c₀ : EuclideanPlane) δ ∩ OpenUnitDisc
  have hP : IsOpen P := Metric.isOpen_ball.inter Metric.isOpen_ball
  have hwP : w ∈ P := ⟨by rw [Metric.mem_ball, dist_comm]; exact hwO, hwb⟩
  obtain ⟨ρ, hρ, hρP⟩ := Metric.isOpen_iff.mp hP w hwP
  let s : ℝ := ρ / 2
  have hs : 0 < s := half_pos hρ
  have hsphere : Metric.sphere w s ⊆ P :=
    (Metric.sphere_subset_closedBall.trans
      (Metric.closedBall_subset_ball (half_lt_self hρ))).trans hρP
  let i : Metric.sphere w s → ClosedUnitDisc := fun x =>
    ⟨x.1, Metric.ball_subset_closedBall (hsphere x.2).2⟩
  have hi : Continuous i := Continuous.subtype_mk continuous_subtype_val _
  have hiW : ∀ x, f (i x) ∈ W := fun x => hball (hsphere x.2).1
  have hie : ∀ x, f (i x) ∈ e := fun x => hsub ⟨hiW x, (φ (i x)).2⟩
  obtain ⟨γ, hγ, hγ0, hγ1, hinj, hγe⟩ := exists_edge_param Γ he
  let Y : Set S := range (fun x => f (i x))
  have : CompactSpace (Metric.sphere w s) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hYcpt : IsCompact Y := isCompact_range (hf.comp hi)
  let K : Set unitInterval := γ ⁻¹' Y
  have hKcpt : IsCompact K := (hYcpt.isClosed.preimage hγ).isCompact
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKcpt
  have hKIoo : K ⊆ Ioo 0 1 := by
    intro t ht
    obtain ⟨x, hx⟩ := ht
    have hte : γ t ∈ e := by
      have := hie x
      simpa [hx] using this
    refine ⟨unitInterval.pos_iff_ne_zero.mpr ?_, unitInterval.lt_one_iff_ne_one.mpr ?_⟩
    · rintro rfl
      exact (he.2.1 hte).2 hγ0
    · rintro rfl
      exact (he.2.1 hte).2 hγ1
  let γK : K → S := fun t => γ t.1
  have hγK : Continuous γK := hγ.comp continuous_subtype_val
  have hγKinj : Function.Injective γK := fun s t h =>
    Subtype.ext (hinj (hKIoo s.2) (hKIoo t.2) h)
  have hγKemb : IsClosedEmbedding γK := hγK.isClosedEmbedding hγKinj
  have hch : ∀ x, ∃ t : K, γK t = f (i x) := by
    intro x
    have hmem : f (i x) ∈ e := hie x
    rw [← hγe] at hmem
    obtain ⟨t, -, ht⟩ := hmem
    exact ⟨⟨t, ⟨x, ht.symm⟩⟩, ht⟩
  choose τ hτ using hch
  have hτc : Continuous τ := by
    refine hγKemb.isInducing.continuous_iff.mpr ?_
    have : γK ∘ τ = fun x => f (i x) := funext hτ
    rw [this]
    exact hf.comp hi
  have hinj' : Function.Injective fun x => ((τ x).1 : ℝ) := by
    intro x y hxy
    have h₁ : τ x = τ y := Subtype.ext (Subtype.ext hxy)
    have h₂ : f (i x) = f (i y) := by rw [← hτ, ← hτ, h₁]
    have h₃ := hfinj h₂
    have h₄ : (x : EuclideanPlane) = y := congrArg (fun z : ClosedUnitDisc => z.1) h₃
    exact Subtype.ext h₄
  exact not_injective_sphere hs _ (continuous_subtype_val.comp
    (continuous_subtype_val.comp hτc)) hinj'
variable {Γ : Drawing S}
theorem region_subset_or_disjoint {Γ' C : Drawing S} {k : ℕ} {ins : Drawing S → Set S}
    (hs : IsSlope Γ' k ins) (hC : C.IsCircuit) (hCs : C.IsSubdrawing Γ') (hl : C.length < k)
    {r : Set S} (hr : r ∈ Γ'.R) : r ⊆ ins C ∨ Disjoint r (ins C) := by
  have hcl : IsClosed (ins C) := (hs.isClosedDisc C hC hCs hl).isClosed
  have hfr : frontier (ins C) = C.U := by rw [subBd_eq_frontier', hs.subBd_eq C hC hCs hl]
  have hcov : r ⊆ interior (ins C) ∪ (ins C)ᶜ := by
    intro x hx
    by_cases hxi : x ∈ ins C
    · refine Or.inl ?_
      by_contra hxn
      exact region_subset hr hx (hCs.U_subset (hfr ▸ ⟨subset_closure hxi, hxn⟩))
    · exact Or.inr hxi
  have hdis : Disjoint (interior (ins C)) (ins C)ᶜ :=
    disjoint_left.mpr fun x hx hx' => hx' (interior_subset hx)
  by_cases hmeet : (r ∩ ins C).Nonempty
  · refine Or.inl (subset_trans ?_ interior_subset)
    obtain ⟨x, hxr, hxi⟩ := hmeet
    have hxint : x ∈ interior (ins C) := by
      rcases hcov hxr with h | h
      · exact h
      · exact absurd hxi h
    exact (region_isPreconnected hr).subset_left_of_subset_union isOpen_interior
      hcl.isOpen_compl hdis hcov ⟨x, hxr, hxint⟩
  · exact Or.inr (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hmeet))
theorem exists_regions_of_circuit_edge (hS : IsClosedSurface S)
    {Γ' C : Drawing S} {k : ℕ} {ins : Drawing S → Set S}
    (hs : IsSlope Γ' k ins) (hC : C.IsCircuit) (hCs : C.IsSubdrawing Γ') (hl : C.length < k)
    {e : Set S} (he : e ∈ C.E) :
    (∃ r ∈ Γ'.R, e ⊆ closure r ∧ r ⊆ ins C) ∧ ∃ r ∈ Γ'.R, e ⊆ closure r ∧ ¬ r ⊆ ins C := by
  have heΓ : e ∈ Γ'.E := hCs.2 he
  obtain ⟨p, hp⟩ := he.1
  obtain ⟨W, A₁, A₂, hW, hpW, hsub, hcov, h₁, h₂, d₁, d₂, c₁, c₂⟩ :=
    exists_edge_sides hS Γ' heΓ hp
  have heU : e ⊆ C.U := fun x hx => (he.2.1 hx).1
  have hUins := hs.U_subset_ins hC hCs hl
  have hreg : ∀ x ∈ W, x ∉ Γ'.U → ∃ r ∈ Γ'.R, x ∈ r ∧ e ⊆ closure r := by
    intro x hxW hxU
    obtain ⟨r, hr, hxr⟩ := exists_region_of_notMem hxU
    refine ⟨r, hr, hxr, edge_subset_closure_of_incident hS heΓ hr ⟨p, hp, ?_⟩⟩
    rcases hcov ⟨hxW, hxU⟩ with hx | hx
    · exact closure_mono (subset_region hr h₁ d₁ hx hxr) (c₁ ⟨hp, hpW⟩)
    · exact closure_mono (subset_region hr h₂ d₂ hx hxr) (c₂ ⟨hp, hpW⟩)
  constructor
  · 
    have hnot := closedDisc_not_subset_edge (hs.isClosedDisc C hC hCs hl) hW hpW (hUins (heU hp))
      Γ' heΓ
    obtain ⟨x, ⟨hxW, hxin⟩, hxe⟩ := not_subset.mp hnot
    have hxU : x ∉ Γ'.U := fun h => hxe (hsub ⟨hxW, h⟩)
    obtain ⟨r, hr, hxr, hinc⟩ := hreg x hxW hxU
    refine ⟨r, hr, hinc, ?_⟩
    rcases region_subset_or_disjoint hs hC hCs hl hr with h | h
    · exact h
    · exact absurd hxin (disjoint_left.mp h hxr)
  · 
    have hpfr : p ∈ closure (univ \ ins C) := by
      have : p ∈ subBd (ins C) := by
        rw [hs.subBd_eq C hC hCs hl]
        exact heU hp
      exact this.2
    obtain ⟨x, hxW, hxout⟩ := mem_closure_iff.mp hpfr W hW hpW
    have hxU : x ∉ Γ'.U := fun h => hxout.2 (hUins (heU (hsub ⟨hxW, h⟩)))
    obtain ⟨r, hr, hxr, hinc⟩ := hreg x hxW hxU
    exact ⟨r, hr, hinc, fun h => hxout.2 (h hxr)⟩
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
theorem exists_region_superset {Γ' : Drawing S} (hsub : Γ'.IsSubdrawing Γ) {r : Set S}
    (hr : r ∈ Γ.R) : ∃ r' ∈ Γ'.R, r ⊆ r' := by
  obtain ⟨x, hxr⟩ := region_nonempty hr
  have hxU : x ∉ Γ'.U := fun h => region_subset hr hxr (hsub.U_subset h)
  obtain ⟨r', hr', hxr'⟩ := exists_region_of_notMem hxU
  exact ⟨r', hr', subset_region hr' (region_isPreconnected hr)
    (disjoint_left.mpr fun y hy h => region_subset hr hy (hsub.U_subset h)) hxr hxr'⟩
theorem exists_notMem_U (hS : IsClosedSurface S)
    {O : Set S} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ y ∈ O, y ∉ Γ.U := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hyO, hyV⟩ : ∃ y ∈ O, y ∉ Γ.V := by
    have hF : IsOpen (O ∩ (Γ.V \ {x})ᶜ) :=
      hO.inter (Γ.finite_V.subset sdiff_subset).isClosed.isOpen_compl
    obtain ⟨Z, -, -, hZsub, -, hZcl⟩ := exists_punctured_nbhd hS hF ⟨hx, fun h => h.2 rfl⟩
    obtain ⟨y, hy⟩ : (Z \ {x}).Nonempty := by
      by_contra hcon
      rw [not_nonempty_iff_eq_empty] at hcon
      rw [hcon, closure_empty] at hZcl
      exact hZcl
    exact ⟨y, (hZsub hy.1).1, fun hyV => (hZsub hy.1).2 ⟨hyV, hy.2⟩⟩
  by_cases hyU : y ∈ Γ.U
  · obtain ⟨e, he, hye⟩ := Γ.exists_edge_of_mem hyU hyV
    obtain ⟨W, A₁, A₂, hW, hyW, -, -, -, -, d₁, -, c₁, -⟩ := exists_edge_sides hS Γ he hye
    obtain ⟨a, ⟨haW, haO⟩, ha⟩ := mem_closure_iff.mp (c₁ ⟨hye, hyW⟩) _ (hW.inter hO) ⟨hyW, hyO⟩
    exact ⟨a, haO, disjoint_left.mp d₁ ha⟩
  · exact ⟨y, hyO, hyU⟩
theorem exists_maximal_circuit {Γ' C₀ : Drawing S} (ins : Drawing S → Set S) (hC₀ : C₀.IsCircuit)
    (hC₀s : C₀.IsSubdrawing Γ') :
    ∃ C : Drawing S, C.IsCircuit ∧ C.IsSubdrawing Γ' ∧
      ∀ C' : Drawing S, C'.IsCircuit → C'.IsSubdrawing Γ' → ins C ⊆ ins C' → ins C' ⊆ ins C := by
  let 𝓒 : Set (Drawing S) := {C | C.IsCircuit ∧ C.IsSubdrawing Γ'}
  have hfin : 𝓒.Finite := by
    refine Set.Finite.of_finite_image (f := fun C : Drawing S => (C.V, C.E)) ?_ ?_
    · refine (Γ'.finite_V.finite_subsets.prod Γ'.finite_edges.finite_subsets).subset ?_
      rintro _ ⟨C, ⟨-, hs⟩, rfl⟩
      exact ⟨hs.1, hs.2⟩
    · intro C _ D _ h
      have h₁ : C.V = D.V := congrArg Prod.fst h
      have h₂ : C.E = D.E := congrArg Prod.snd h
      exact Drawing.ext_of_V_E h₁ h₂
  obtain ⟨X, hX⟩ := (hfin.image ins).exists_maximal ⟨_, C₀, ⟨hC₀, hC₀s⟩, rfl⟩
  obtain ⟨C, ⟨hC, hCs⟩, rfl⟩ := hX.1
  exact ⟨C, hC, hCs, fun C' hC' hC's h => hX.2 ⟨C', ⟨hC', hC's⟩, rfl⟩ h⟩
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
theorem captures_of_ne (hS : IsClosedSurface S) [PreconnectedSpace S]
    {k : ℕ} {ins : Drawing S → Set S} (hs : IsSlope Γ k ins)
    {Γ' : Drawing S} (hsub : Γ'.IsSubdrawing Γ) (hconf : IsConfined k Γ') {r₁ r₂ : Set S}
    (h₁ : r₁ ∈ Γ'.R) (h₂ : r₂ ∈ Γ'.R) (hne : r₁ ≠ r₂) :
    Captures ins k Γ' r₁ ∨ Captures ins k Γ' r₂ := by
  have : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  induction hn : Γ'.E.ncard using Nat.strong_induction_on generalizing Γ' r₁ r₂ with
  | _ n ih =>
    have hs' := theorem_4_2_proof hs hsub
    by_cases hcirc : ∃ C : Drawing S, C.IsCircuit ∧ C.IsSubdrawing Γ'
    · obtain ⟨C, hC, hCs⟩ := hcirc
      have hl := hconf C hC hCs
      obtain ⟨e, he⟩ := IsCircuit.E_nonempty hC
      have heΓ : e ∈ Γ'.E := hCs.2 he
      obtain ⟨⟨r', hr', hinc', hsubC⟩, -⟩ := exists_regions_of_circuit_edge hS hs' hC hCs hl he
      have hcap : ∀ r, r = r' → Captures ins k Γ' r := fun r hrr => ⟨C, hC, hCs, hl, hrr ▸ hsubC⟩
      by_cases he₁ : r₁ = r'
      · exact Or.inl (hcap _ he₁)
      by_cases he₂ : r₂ = r'
      · exact Or.inr (hcap _ he₂)
      have hstep : ∀ {a b : Set S}, a ∈ Γ'.R → b ∈ Γ'.R → a ≠ b → Disjoint e (closure a) →
          Captures ins k Γ' a ∨ Captures ins k Γ' b := by
        intro a b ha hb hab hda
        have hdel := deleteEdge_isSubdrawing Γ' e
        have ha' := region_deleteEdge_of_not_incident heΓ ha hda
        obtain ⟨b', hb', hbsub⟩ := exists_region_superset hdel hb
        have hab' : a ≠ b' := by
          rintro rfl
          obtain ⟨x, hx⟩ := region_nonempty hb
          exact hab (region_eq_of_mem ha hb (hbsub hx) hx)
        have hlt : (Γ'.deleteEdge e).E.ncard < n := by
          rw [deleteEdge_E, ← hn]
          exact Set.ncard_diff_singleton_lt_of_mem heΓ Γ'.finite_edges
        have hconf' : IsConfined k (Γ'.deleteEdge e) := fun D hD hDs => hconf D hD (hDs.trans hdel)
        rcases ih _ hlt (hdel.trans hsub) hconf' ha' hb' hab' rfl with
          ⟨D, hD, hDs, hl', hin⟩ | ⟨D, hD, hDs, hl', hin⟩
        · exact Or.inl ⟨D, hD, hDs.trans hdel, hl', hin⟩
        · exact Or.inr ⟨D, hD, hDs.trans hdel, hl', hbsub.trans hin⟩
      rcases edge_incident_or_disjoint hS heΓ h₁ with i₁ | d₁
      · rcases edge_incident_or_disjoint hS heΓ h₂ with i₂ | d₂
        · rcases region_incident_two hS heΓ hr' h₁ h₂ hinc' i₁ i₂ with h | h | h
          · exact absurd h.symm he₁
          · exact absurd h.symm he₂
          · exact absurd h hne
        · exact (hstep h₂ h₁ (Ne.symm hne) d₂).symm
      · exact hstep h₁ h₂ hne d₁
    · push Not at hcirc
      exact absurd (region_eq_of_noCircuit hS (Γ := Γ')
        (fun C hC hCs => hcirc C hC hCs) h₁ h₂) hne
theorem theorem_4_4_proof (hS : IsClosedSurface S) [ConnectedSpace S]
    {k : ℕ} {ins : Drawing S → Set S} (hs : IsSlope Γ k ins)
    {Γ' : Drawing S} (hsub : Γ'.IsSubdrawing Γ) (hconf : IsConfined k Γ') :
    univ \ insOf ins Γ' ∈ Γ'.R := by
  have : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  have hs' := theorem_4_2_proof hs hsub
  obtain ⟨r₀, hr₀, hnot⟩ : ∃ r₀ ∈ Γ'.R, ¬ Captures ins k Γ' r₀ := by
    by_cases hcirc : ∃ C : Drawing S, C.IsCircuit ∧ C.IsSubdrawing Γ'
    · obtain ⟨C₀, hC₀, hC₀s⟩ := hcirc
      obtain ⟨C, hC, hCs, hmax⟩ := exists_maximal_circuit ins hC₀ hC₀s
      obtain ⟨e, he⟩ := IsCircuit.E_nonempty hC
      obtain ⟨-, r, hr, hinc, hnsub⟩ :=
        exists_regions_of_circuit_edge hS hs' hC hCs (hconf C hC hCs) he
      obtain ⟨x, hx⟩ := he.1
      exact ⟨r, hr, theorem_4_3_ii hs hsub hconf hC hCs hmax he ⟨x, hx, hinc hx⟩ hnsub⟩
    · push Not at hcirc
      obtain ⟨y, -, hy⟩ := exists_notMem_U (Γ := Γ') hS isOpen_univ univ_nonempty
      obtain ⟨r, hr, -⟩ := exists_region_of_notMem hy
      refine ⟨r, hr, ?_⟩
      rintro ⟨C, hC, hCs, -⟩
      exact hcirc C hC hCs
  have hEq : univ \ insOf ins Γ' = r₀ := by
    ext x
    constructor
    · rintro ⟨-, hx⟩
      have hxU : x ∉ Γ'.U := fun h => hx (Or.inl h)
      obtain ⟨r, hr, hxr⟩ := exists_region_of_notMem hxU
      have hrc : ¬ Captures ins k Γ' r := by
        rintro ⟨C, hC, hCs, -, hin⟩
        exact hx (Or.inr (mem_iUnion₂.mpr ⟨C, ⟨hC, hCs⟩, hin hxr⟩))
      by_cases hre : r = r₀
      · exact hre ▸ hxr
      · rcases captures_of_ne hS hs hsub hconf hr hr₀ hre with h | h
        · exact absurd h hrc
        · exact absurd h hnot
    · intro hx
      refine ⟨mem_univ _, ?_⟩
      rintro (hxU | hxC)
      · exact region_subset hr₀ hx hxU
      · obtain ⟨C, ⟨hC, hCs⟩, hxC⟩ := mem_iUnion₂.mp hxC
        have hl := hconf C hC hCs
        rcases region_subset_or_disjoint hs' hC hCs hl hr₀ with h | h
        · exact hnot ⟨C, hC, hCs, hl, h⟩
        · exact disjoint_left.mp h hx hxC
  rw [hEq]
  exact hr₀
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface

variable {S : Type} [TopologicalSpace S]
theorem isPreconnected_sdiff_finite (hS : IsClosedSurface S) {G F : Set S} (hG : IsOpen G)
    (hGc : IsPreconnected G) (hF : F.Finite) : IsPreconnected (G \ F) := by
  have : T2Space S := hS.2.1
  have : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  induction F, hF using Set.Finite.induction_on with
  | empty => simpa using hGc
  | @insert x F hxF hF ih =>
    have hEq : G \ insert x F = (G \ F) \ {x} := by
      ext y
      simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]
      tauto
    rw [hEq]
    by_cases hx : x ∈ G \ F
    · have hG' : IsOpen (G \ F) := hG.sdiff hF.isClosed
      obtain ⟨Z, hZ, hxZ, hZG, hZc, hZcl⟩ := exists_punctured_nbhd hS hG' hx
      obtain ⟨a, haZ⟩ : (Z \ {x}).Nonempty := by
        by_contra hcon
        rw [not_nonempty_iff_eq_empty] at hcon
        rw [hcon, closure_empty] at hZcl
        exact hZcl
      have hcl : IsClosed ((G \ F)ᶜ ∪ {x}) := hG'.isClosed_compl.union isClosed_singleton
      refine isPreconnected_sdiff_of_local hG' ih hcl ⟨x, hx, rfl⟩ ⟨hZG haZ.1, haZ.2⟩ ?_
      rintro y hy ⟨t, ⟨-, ht⟩, htc⟩
      obtain rfl : t = x := ht
      obtain ⟨b, hbZ, hbC⟩ := mem_closure_iff.mp htc Z hZ hxZ
      have hbne : b ≠ t := (connectedComponentIn_subset _ _ hbC).2
      rw [connectedComponentIn_eq hbC]
      refine hZc.subset_connectedComponentIn ⟨hbZ, hbne⟩ ?_ haZ
      exact fun q hq => ⟨hZG hq.1, hq.2⟩
    · have : (G \ F) \ {x} = G \ F := by
        ext y
        constructor
        · exact fun h => h.1
        · intro hy
          exact ⟨hy, fun h => hx (by rw [← mem_singleton_iff.mp h]; exact hy)⟩
      rw [this]
      exact ih
variable [T2Space S] {Γ : Drawing S}
theorem deleteEdge_V (Γ : Drawing S) (e : Set S) : (Γ.deleteEdge e).V = Γ.V := by
  apply subset_antisymm (Drawing.span_isSubdrawing Γ _ _).1
  intro x hx
  exact Or.inl ⟨hx, hx⟩
theorem theorem_5_1_proof (hS : IsClosedSurface S)
    {Γ' : Drawing S} (hsub : Γ'.IsSubdrawing Γ) {Z : Set (Set S)}
    {r' r₁ r₂ : Set S} (hr' : r' ∈ Γ'.R) (h₁ : r₁ ∈ Γ.R) (hz₁ : r₁ ∈ Z) (h₂ : r₂ ∈ Γ.R)
    (hz₂ : r₂ ∉ Z) (hs₁ : r₁ ⊆ r') (hs₂ : r₂ ⊆ r') :
    ∃ e ∈ Γ.E, e ∉ Γ'.E ∧ ∃ a b : Set S, a ∈ Z ∧ b ∉ Z ∧ a ⊆ r' ∧ b ⊆ r' ∧
      Γ.EdgeRegionIncident e a ∧ Γ.EdgeRegionIncident e b := by
  have : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  induction hn : (Γ.E \ Γ'.E).ncard using Nat.strong_induction_on generalizing Γ Z r₁ r₂ with
  | _ n ih =>
    by_cases hE : (Γ.E \ Γ'.E).Nonempty
    · obtain ⟨e, heΓ, heΓ'⟩ := hE
      have hdel := deleteEdge_isSubdrawing Γ e
      have hUe := deleteEdge_U Γ heΓ
      have hsub'' : Γ'.IsSubdrawing (Γ.deleteEdge e) := by
        refine ⟨by rw [deleteEdge_V]; exact hsub.1, ?_⟩
        rw [deleteEdge_E]
        exact fun f hf => ⟨hsub.2 hf, fun hfe => heΓ' (hfe ▸ hf)⟩
      by_cases hA : ∃ a b : Set S, a ∈ Γ.R ∧ b ∈ Γ.R ∧ a ∈ Z ∧ b ∉ Z ∧ a ⊆ r' ∧ b ⊆ r' ∧
          e ⊆ closure a ∧ e ⊆ closure b
      · obtain ⟨a, b, ha, hb, haZ, hbZ, has, hbs, hia, hib⟩ := hA
        obtain ⟨p, hp⟩ := heΓ.1
        exact ⟨e, heΓ, heΓ', a, b, haZ, hbZ, has, hbs, ⟨heΓ, ha, p, hp, hia hp⟩,
          ⟨heΓ, hb, p, hp, hib hp⟩⟩
      push Not at hA
      have hsame : ∀ s ∈ (Γ.deleteEdge e).R, s ⊆ r' → ∀ c ∈ Γ.R, ∀ d ∈ Γ.R, c ⊆ s → d ⊆ s →
          c ∈ Z → d ∈ Z := by
        intro s hs hsr c hc d hd hcs hds hcZ
        by_contra hdZ
        have hne : c ≠ d := fun h => hdZ (h ▸ hcZ)
        have honly : ∀ {t u : Set S}, t ∈ Γ.R → u ∈ Γ.R → t ⊆ s → u ⊆ s → t ≠ u →
            e ⊆ closure t := by
          intro t u ht hu hts hus htu
          rcases edge_incident_or_disjoint hS heΓ ht with h | h
          · exact h
          · exfalso
            have htdel := region_deleteEdge_of_not_incident heΓ ht h
            obtain ⟨x, hx⟩ := region_nonempty ht
            have hts' : t = s := region_eq_of_mem htdel hs hx (hts hx)
            obtain ⟨y, hy⟩ := region_nonempty hu
            exact htu (region_eq_of_mem ht hu (hts' ▸ hus hy) hy)
        exact hA c d hc hd hcZ hdZ (hcs.trans hsr) (hds.trans hsr) (honly hc hd hcs hds hne)
          (honly hd hc hds hcs hne.symm)
      have hinr : ∀ s ∈ (Γ.deleteEdge e).R, ∀ z : Set S, z.Nonempty → z ⊆ s → z ⊆ r' → s ⊆ r' := by
        intro s hs z ⟨x, hx⟩ hzs hzr
        refine subset_region hr' (region_isPreconnected hs) ?_ (hzs hx) (hzr hx)
        exact disjoint_left.mpr fun y hy h => region_subset hs hy (hsub''.U_subset h)
      let Z'' : Set (Set S) := {s | ∃ z ∈ Γ.R, z ∈ Z ∧ z ⊆ r' ∧ z ⊆ s}
      obtain ⟨s₁, hs₁', hs₁s⟩ := exists_region_superset hdel h₁
      obtain ⟨s₂, hs₂', hs₂s⟩ := exists_region_superset hdel h₂
      have hs₂r : s₂ ⊆ r' := hinr s₂ hs₂' r₂ (region_nonempty h₂) hs₂s hs₂
      have hs₁Z : s₁ ∈ Z'' := ⟨r₁, h₁, hz₁, hs₁, hs₁s⟩
      have hs₂Z : s₂ ∉ Z'' := by
        rintro ⟨z, hz, hzZ, -, hzs⟩
        exact hz₂ (hsame s₂ hs₂' hs₂r z hz r₂ h₂ hzs hs₂s hzZ)
      have hlt : ((Γ.deleteEdge e).E \ Γ'.E).ncard < n := by
        have hEq : (Γ.deleteEdge e).E \ Γ'.E = (Γ.E \ Γ'.E) \ {e} := by
          rw [deleteEdge_E]
          ext f
          simp only [mem_sdiff, mem_singleton_iff]
          tauto
        rw [hEq, ← hn]
        exact Set.ncard_diff_singleton_lt_of_mem ⟨heΓ, heΓ'⟩
          (Γ.finite_edges.subset sdiff_subset)
      obtain ⟨e', he', he'Γ', a, b, haZ, hbZ, has, hbs, hia, hib⟩ :=
        ih _ hlt hsub'' hs₁' hs₁Z hs₂' hs₂Z
          ((hinr s₁ hs₁' r₁ (region_nonempty h₁) hs₁s hs₁)) hs₂r rfl
      have he'Γ : e' ∈ Γ.E := hdel.2 he'
      have he'e : e' ≠ e := by
        have := he'
        rw [deleteEdge_E] at this
        exact this.2
      have hlift : ∀ s ∈ (Γ.deleteEdge e).R, (e' ∩ closure s).Nonempty →
          ∃ c ∈ Γ.R, c ⊆ s ∧ Γ.EdgeRegionIncident e' c := by
        rintro s hs ⟨p, hpe, hps⟩
        obtain ⟨W, A₁, A₂, hW, hpW, hWU, hcov, c₁, c₂, d₁, d₂, cl₁, cl₂⟩ :=
          exists_edge_sides hS Γ he'Γ hpe
        obtain ⟨x, hxW, hxs⟩ := mem_closure_iff.mp hps W hW hpW
        have hxU'' := region_subset hs hxs
        have hxU : x ∉ Γ.U := by
          intro hxU
          have hxe' : x ∈ e' := hWU ⟨hxW, hxU⟩
          have hxe : x ∉ e := fun hxe => he'e (Γ.edge_eq_of_mem he'Γ heΓ hxe' hxe)
          exact hxU'' (by rw [hUe]; exact ⟨hxU, hxe⟩)
        obtain ⟨c, hc, hxc⟩ := exists_region_of_notMem hxU
        have hcs : c ⊆ s := subset_region hs (region_isPreconnected hc)
          (disjoint_left.mpr fun y hy h => region_subset hc hy (hdel.U_subset h)) hxc hxs
        refine ⟨c, hc, hcs, he'Γ, hc, p, hpe, ?_⟩
        rcases hcov ⟨hxW, hxU⟩ with hx | hx
        · exact closure_mono (subset_region hc c₁ d₁ hx hxc) (cl₁ ⟨hpe, hpW⟩)
        · exact closure_mono (subset_region hc c₂ d₂ hx hxc) (cl₂ ⟨hpe, hpW⟩)
      obtain ⟨c, hc, hca, hic⟩ := hlift a hia.2.1 hia.2.2
      obtain ⟨d, hd, hdb, hid⟩ := hlift b hib.2.1 hib.2.2
      obtain ⟨z, hz, hzZ, hzr, hza⟩ := haZ
      have hcZ : c ∈ Z := hsame a hia.2.1 has z hz c hc hza hca hzZ
      have hdZ : d ∉ Z := fun h => hbZ ⟨d, hd, h, hdb.trans hbs, hdb⟩
      exact ⟨e', he'Γ, he'Γ', c, d, hcZ, hdZ, hca.trans has, hdb.trans hbs, hic, hid⟩
    · 
      exfalso
      have hEsub : Γ.E ⊆ Γ'.E := by
        intro f hf
        by_contra hf'
        exact hE ⟨f, hf, hf'⟩
      have hconn : IsPreconnected (r' \ Γ.V) :=
        isPreconnected_sdiff_finite hS (region_isOpen hr') (region_isPreconnected hr') Γ.finite_V
      have hdisj : Disjoint (r' \ Γ.V) Γ.U := by
        refine disjoint_left.mpr fun x hx hxU => ?_
        obtain ⟨f, hf, hxf⟩ := Γ.exists_edge_of_mem hxU hx.2
        exact region_subset hr' hx.1 ((Γ'.closure_subset_U (hEsub hf)) (subset_closure hxf))
      have hin : ∀ {r : Set S}, r ∈ Γ.R → r ⊆ r' → r ⊆ r' \ Γ.V := fun hr hrr x hx =>
        ⟨hrr hx, fun hxV => region_subset hr hx (Γ.V_subset_U hxV)⟩
      obtain ⟨x, hx⟩ := region_nonempty h₁
      obtain ⟨y, hy⟩ := region_nonempty h₂
      have hy₁ : y ∈ r₁ := subset_region h₁ hconn hdisj (hin h₁ hs₁ hx) hx (hin h₂ hs₂ hy)
      exact hz₂ (region_eq_of_mem h₁ h₂ hy₁ hy ▸ hz₁)
theorem boundaryDrawing_isConfined {k ω : ℕ} {Ω : Set S} {Z : Set (Set S)}
    (hw : IsWeighting Γ k Ω ω) (hlt : (Ω ∩ (boundaryDrawing Γ Z).V).ncard < ω) :
    IsConfined k (boundaryDrawing Γ Z) := by
  intro C hC hCs
  by_contra hcon
  have hsub : (boundaryDrawing Γ Z).IsSubdrawing Γ := Drawing.span_isSubdrawing Γ _ _
  have h₁ := hw.le_ncard C hC (hCs.trans hsub) (not_lt.mp hcon)
  have hfin : (Ω ∩ (boundaryDrawing Γ Z).V).Finite :=
    (Γ.finite_V.subset hw.subset).subset inter_subset_left
  have h₂ : (Ω ∩ C.V).ncard ≤ (Ω ∩ (boundaryDrawing Γ Z).V).ncard :=
    Set.ncard_le_ncard (inter_subset_inter_right _ hCs.1) hfin
  omega
theorem boundaryDrawing_compl {Z : Set (Set S)} (hZ : Z ⊆ Γ.R) :
    boundaryDrawing Γ (Γ.R \ Z) = boundaryDrawing Γ Z := by
  have hEq : Γ.R \ (Γ.R \ Z) = Z := by
    ext r
    constructor
    · rintro ⟨h₁, h₂⟩
      by_contra h
      exact h₂ ⟨h₁, h⟩
    · exact fun h => ⟨hZ h, fun h' => h'.2 h⟩
  unfold boundaryDrawing
  rw [hEq]
  simp only [and_comm]
theorem mem_boundaryDrawing_E {Z : Set (Set S)} {e : Set S} :
    e ∈ (boundaryDrawing Γ Z).E ↔ (∃ r ∈ Z, Γ.EdgeRegionIncident e r) ∧
      ∃ r ∈ Γ.R \ Z, Γ.EdgeRegionIncident e r := by
  unfold boundaryDrawing
  rw [Γ.span_E]
  constructor
  · exact fun h => h.1
  · rintro ⟨h₁, h₂⟩
    obtain ⟨r, hrZ, hr⟩ := h₁
    exact ⟨⟨⟨r, hrZ, hr⟩, h₂⟩, hr.1⟩
theorem theorem_5_2_proof (hS : IsClosedSurface S) [ConnectedSpace S]
    {k ω : ℕ} {ins : Drawing S → Set S} {Ω : Set S}
    {Z : Set (Set S)} (hs : IsSlope Γ k ins) (hw : IsWeighting Γ k Ω ω) (hZ : Z ⊆ Γ.R)
    (hlt : (Ω ∩ (boundaryDrawing Γ Z).V).ncard < ω) :
    (IsSmall Γ ins k Ω ω Z ∨ IsSmall Γ ins k Ω ω (Γ.R \ Z)) ∧
      ¬ (IsSmall Γ ins k Ω ω Z ∧ IsSmall Γ ins k Ω ω (Γ.R \ Z)) := by
  have : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  set N := boundaryDrawing Γ Z with hN
  have hsub : N.IsSubdrawing Γ := Drawing.span_isSubdrawing Γ _ _
  have hconf : IsConfined k N := boundaryDrawing_isConfined hw hlt
  have hcomp : boundaryDrawing Γ (Γ.R \ Z) = N := boundaryDrawing_compl hZ
  have hr₀ := theorem_4_4_proof hS hs hsub hconf
  set r₀ := univ \ insOf ins N with hr₀def
  have hnotcap : ∀ r : Set S, r.Nonempty → r ⊆ r₀ → ¬ Captures ins k N r := by
    rintro r ⟨x, hx⟩ hrr ⟨C, hC, hCs, -, hin⟩
    exact (hrr hx).2 (Or.inr (mem_iUnion₂.mpr ⟨C, ⟨hC, hCs⟩, hin hx⟩))
  have hcap : ∀ r ∈ Γ.R, ¬ Captures ins k N r → r ⊆ r₀ := by
    intro r hr hnot
    obtain ⟨r', hr', hrr'⟩ := exists_region_superset hsub hr
    by_cases he : r' = r₀
    · exact he ▸ hrr'
    · exfalso
      obtain ⟨x, hx⟩ := region_nonempty hr
      rcases captures_of_ne hS hs hsub hconf hr' hr₀ he with
        ⟨C, hC, hCs, hl, hin⟩ | h
      · exact hnot ⟨C, hC, hCs, hl, hrr'.trans hin⟩
      · exact hnotcap r₀ (region_nonempty hr₀) subset_rfl h
  constructor
  · by_contra hcon
    push Not at hcon
    obtain ⟨hnZ, hnc⟩ := hcon
    have hexists : ∀ {Y : Set (Set S)}, boundaryDrawing Γ Y = N → ¬ IsSmall Γ ins k Ω ω Y →
        ∃ r ∈ Y, ¬ Captures ins k N r := by
      intro Y hY hnot
      by_contra hall
      push Not at hall
      refine hnot ⟨by rw [hY]; exact hlt, ?_⟩
      rw [hY]
      exact hall
    obtain ⟨r₁, hr₁, hn₁⟩ := hexists rfl hnZ
    obtain ⟨r₂, hr₂, hn₂⟩ := hexists hcomp hnc
    obtain ⟨e, -, heN, a, b, haZ, hbZ, -, -, hia, hib⟩ :=
      theorem_5_1_proof hS hsub hr₀ (hZ hr₁) hr₁ hr₂.1 hr₂.2 (hcap _ (hZ hr₁) hn₁)
        (hcap _ hr₂.1 hn₂)
    exact heN (mem_boundaryDrawing_E.mpr ⟨⟨a, haZ, hia⟩, b, ⟨hib.2.1, hbZ⟩, hib⟩)
  · rintro ⟨⟨-, h₁⟩, ⟨-, h₂⟩⟩
    rw [hcomp] at h₂
    obtain ⟨y, hy⟩ := region_nonempty hr₀
    have hO : IsOpen r₀ := region_isOpen hr₀
    obtain ⟨z, hz, hzU⟩ := exists_notMem_U (Γ := Γ) hS hO ⟨y, hy⟩
    obtain ⟨r, hr, hzr⟩ := exists_region_of_notMem hzU
    have hrr₀ : r ⊆ r₀ := subset_region hr₀ (region_isPreconnected hr)
      (disjoint_left.mpr fun q hq h => region_subset hr hq (hsub.U_subset h)) hzr hz
    by_cases hrZ : r ∈ Z
    · exact hnotcap r (region_nonempty hr) hrr₀ (h₁ r hrZ)
    · exact hnotcap r (region_nonempty hr) hrr₀ (h₂ r ⟨hr, hrZ⟩)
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
theorem mem_boundaryDrawing_V (hS : IsClosedSurface S)
    {Z : Set (Set S)} {v : S} :
    v ∈ (boundaryDrawing Γ Z).V ↔ (∃ r ∈ Z, Γ.VertexIncident v r) ∧
      ∃ r ∈ Γ.R \ Z, Γ.VertexIncident v r := by
  constructor
  · intro hv
    rcases hv with ⟨hv, -⟩ | hv
    · exact hv
    · obtain ⟨e, ⟨he, heΓ⟩, hve, hvV⟩ := mem_iUnion₂.mp hv
      obtain ⟨⟨r₁, hr₁, hi₁⟩, r₂, hr₂, hi₂⟩ := he
      have hclosure : ∀ r ∈ Γ.R, Γ.EdgeRegionIncident e r → Γ.VertexIncident v r := by
        intro r hr hi
        have hsub := edge_subset_closure_of_incident hS heΓ hr hi.2.2
        exact ⟨hvV, Or.inr hr, closure_minimal hsub isClosed_closure hve⟩
      exact ⟨⟨r₁, hr₁, hclosure r₁ hi₁.2.1 hi₁⟩, r₂, hr₂, hclosure r₂ hr₂.1 hi₂⟩
  · intro hv
    exact Or.inl ⟨hv, hv.1.choose_spec.2.1⟩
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
variable [T1Space S]
theorem exists_single_nbhd (hS : IsClosedSurface S) {Γ : Drawing S} {γ : Set S → I → S}
    (hγ : EdgePar Γ γ) {v : S} (k : halfEdges Γ γ v) (hk : ∀ l : halfEdges Γ γ v, l = k) :
    ∃ Z : Set S, IsOpen Z ∧ v ∈ Z ∧ ∀ x ∈ Z, x ∉ Γ.U → ∀ y ∈ Z, y ∉ Γ.U →
      ∃ A : Set S, IsPreconnected A ∧ Disjoint A Γ.U ∧ x ∈ A ∧ y ∈ A ∧ A ⊆ univ := by
  have : T2Space S := hS.2.1
  obtain ⟨⟨e, b⟩, he, hb⟩ := k
  dsimp only at he hb hk
  have hvV : v ∈ Γ.V := hb ▸ end_mem_V hγ he b
  have hve : v ∈ closure e := hb ▸ end_mem_closure hγ he b
  have hother : γ e (endOf (!b)) ≠ v := by
    intro h
    have := hk ⟨(e, !b), he, h⟩
    have h' := congrArg (fun x => x.1.2) this
    simp at h'
  have hleaf : ∀ f ∈ Γ.E, f ≠ e → v ∉ closure f := by
    intro f hf hfe hvf
    obtain ⟨c, hc⟩ := exists_end_eq hγ hf hvV hvf
    have := hk ⟨(f, c), hf, hc⟩
    exact hfe (congrArg (fun x => x.1.1) this)
  have hu : γ e (endOf (!b)) ∈ closure e := end_mem_closure hγ he _
  have huV := end_mem_V hγ he (!b)
  set u := γ e (endOf (!b)) with hudef
  have hcase : closure e ∩ Γ.V = {u, v} ∧ IsLineWithEnds (closure e) u v := by
    rcases Γ.edge_cond e he with ⟨x, y, hxy, hcap, hL⟩ | ⟨x, hcap, -⟩
    · have hu' : u ∈ ({x, y} : Set S) := hcap ▸ ⟨hu, huV⟩
      have hv' : v ∈ ({x, y} : Set S) := hcap ▸ ⟨hve, hvV⟩
      rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
      · exact absurd rfl hother
      · exact ⟨hcap, hL⟩
      · exact ⟨by rw [hcap, pair_comm], IsLineWithEnds.symm hL⟩
      · exact absurd rfl hother
    · have hu' : u ∈ ({x} : Set S) := hcap ▸ ⟨hu, huV⟩
      have hv' : v ∈ ({x} : Set S) := hcap ▸ ⟨hve, hvV⟩
      exact absurd ((mem_singleton_iff.mp hu').trans (mem_singleton_iff.mp hv').symm) hother
  exact exists_leaf_nbhd hS Γ he hother hcase.1 hcase.2 hleaf isOpen_univ (mem_univ _)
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
open GraphMinor.Hypergraph GraphMinor.GM10
variable {α β : Type}
private theorem exists_mem_of_list {G : Hypergraph α β} {θ : ℕ}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} (h𝒯 : IsPretangle G θ 𝒯)
    {W : Set α} (hWfin : W.Finite) (hW : W.ncard < θ)
    (L : List (Hypergraph α β × Hypergraph α β)) (hL : ∀ p ∈ L, p ∈ 𝒯)
    (hLW : ∀ p ∈ L, (p.1 ∩ p.2).vertexSet ⊆ W) :
    ∀ {A B : Hypergraph α β}, (A, B) ∈ 𝒯 → (A ∩ B).vertexSet ⊆ W →
      ∃ A' B', (A', B') ∈ 𝒯 ∧ A.vertexSet ⊆ A'.vertexSet ∧ A.edgeSet ⊆ A'.edgeSet ∧
        (∀ p ∈ L, p.1.vertexSet ⊆ A'.vertexSet ∧ p.1.edgeSet ⊆ A'.edgeSet) := by
  induction L with
  | nil =>
    intro A B h _
    exact ⟨A, B, h, Set.Subset.rfl, Set.Subset.rfl, by simp⟩
  | cons p L ih =>
    intro A B h hABW
    have hp : p ∈ 𝒯 := hL p (by simp)
    have hsep₁ := h𝒯.isSeparation h
    have hsep₂ : G.IsSeparation p.1 p.2 := h𝒯.isSeparation (A := p.1) (B := p.2) hp
    have hsep : G.IsSeparation (A ∪ p.1) (B ∩ p.2) := hsep₁.union_inter hsep₂
    have hsubW : ((A ∪ p.1) ∩ (B ∩ p.2)).vertexSet ⊆ W := by
      rintro v ⟨hv | hv, hvB, hvp⟩
      · exact hABW ⟨hv, hvB⟩
      · exact hLW p (by simp) ⟨hv, hvp⟩
    have hord : separationOrder (A ∪ p.1) (B ∩ p.2) < θ :=
      lt_of_le_of_lt (Set.ncard_le_ncard hsubW hWfin) hW
    have hmem : (A ∪ p.1, B ∩ p.2) ∈ 𝒯 := by
      rcases h𝒯.axiom1 hsep hord with h' | h'
      · exact h'
      · exact absurd hsep.union_eq (h𝒯.axiom2 h (show (p.1, p.2) ∈ 𝒯 from hp) h')
    obtain ⟨A', B', hmem', hV, hE, hrest⟩ := ih (fun q hq => hL q (by simp [hq]))
      (fun q hq => hLW q (by simp [hq])) hmem hsubW
    refine ⟨A', B', hmem', fun v hv => hV (Or.inl hv), fun e he => hE (Or.inl he), ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨fun v hv => hV (Or.inr hv), fun e he => hE (Or.inr he)⟩
    · exact hrest q hq
theorem theorem_6_2_proof {G : Hypergraph α β} {θ : ℕ}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)} (h𝒯 : IsPretangle G θ 𝒯)
    {A B : Hypergraph α β} (hAB : (A, B) ∈ 𝒯)
    (L : List (Hypergraph α β × Hypergraph α β)) (hL : ∀ p ∈ L, p ∈ 𝒯)
    (hLW : ∀ p ∈ L, (p.1 ∩ p.2).vertexSet ⊆ (A ∩ B).vertexSet)
    (hV : ∀ v ∈ B.vertexSet, ∃ p ∈ L, v ∈ p.1.vertexSet)
    (hE : ∀ e ∈ B.edgeSet, ∃ p ∈ L, e ∈ p.1.edgeSet) : False := by
  have hsep := h𝒯.isSeparation hAB
  have hWfin : (A ∩ B).vertexSet.Finite :=
    (G.vertexSet_finite.subset hsep.left_le.vertexSet_subset).subset Set.inter_subset_left
  obtain ⟨A', B', hmem, hAV, hAE, hrest⟩ := exists_mem_of_list h𝒯 hWfin (h𝒯.order_lt hAB) L hL hLW
    hAB subset_rfl
  have hsep' := h𝒯.isSeparation hmem
  have hEq : A' = G := by
    refine eq_of_le_of_vertexSet_eq_of_edgeSet_eq hsep'.left_le le_rfl ?_ ?_
    · refine hsep'.left_le.vertexSet_subset.antisymm ?_
      intro v hv
      have hv' : v ∈ (A ∪ B).vertexSet := hsep.union_eq ▸ hv
      rcases hv' with h | h
      · exact hAV h
      · obtain ⟨p, hp, hvp⟩ := hV v h
        exact (hrest p hp).1 hvp
    · refine hsep'.left_le.edgeSet_subset.antisymm ?_
      intro e he
      have he' : e ∈ (A ∪ B).edgeSet := hsep.union_eq ▸ he
      rcases he' with h | h
      · exact hAE h
      · obtain ⟨p, hp, hep⟩ := hE e h
        exact (hrest p hp).2 hep
  apply h𝒯.axiom2 hmem hmem hmem
  rw [hEq, union_self, union_self]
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
theorem cover_of_discBd_eq [ConnectedSpace S] (hS : IsClosedSurface S) {Δ₁ Δ₂ : Set S}
    (h₁ : IsClosedDisc Δ₁) (h₂ : IsClosedDisc Δ₂) (hb : discBd Δ₁ = discBd Δ₂) (hne : Δ₁ ≠ Δ₂) :
    Δ₁ ∪ Δ₂ = univ := by
  by_cases hsph : IsSphere S
  · obtain ⟨a, b, -, -, -, -, -, hcov, -, -, hall⟩ := sphere_disc S hsph _ h₁.isOArc_discBd
    rcases hall Δ₁ h₁ rfl with e₁ | e₁ <;> rcases hall Δ₂ h₂ hb.symm with e₂ | e₂
    · exact absurd (e₁.trans e₂.symm) hne
    · rw [e₁, e₂, hcov]
    · rw [e₁, e₂, Set.union_comm, hcov]
    · exact absurd (e₁.trans e₂.symm) hne
  · exact absurd (eq_of_discBd_eq (IsClosedSurface.isSurface hS) hsph h₁ h₂ hb) hne
theorem IsLineWithEnds.isPreconnected_sdiff_pair {L : Set S} {a b : S} (h : IsLineWithEnds L a b) :
    IsPreconnected (L \ {a, b}) := by
  obtain ⟨f, hf0, hf1⟩ := h
  have hEq : L \ {a, b} = (fun t => (f t).1) '' Ioo (0 : unitInterval) 1 := by
    ext x
    constructor
    · rintro ⟨hxL, hx⟩
      obtain ⟨t, ht⟩ := f.surjective ⟨x, hxL⟩
      have hx' : (f t).1 = x := by rw [ht]
      refine ⟨t, ⟨lt_of_le_of_ne unitInterval.nonneg' ?_, lt_of_le_of_ne unitInterval.le_one' ?_⟩, hx'⟩
      · rintro rfl
        exact hx (Or.inl (hx'.symm.trans hf0))
      · rintro rfl
        exact hx (Or.inr (hx'.symm.trans hf1))
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
      refine ⟨(f t).2, ?_⟩
      rintro (h' | h')
      · have := f.injective (Subtype.ext (h'.trans hf0.symm))
        exact h0.ne this.symm
      · have := f.injective (Subtype.ext (h'.trans hf1.symm))
        exact h1.ne this
  rw [hEq]
  exact isPreconnected_Ioo.image _ (by fun_prop)
theorem theta_union [ConnectedSpace S] (hS : IsClosedSurface S) {A₀ A₁ A₂ Δ₀ Δ₁ Δ₂ : Set S} {a b : S}
    (l₀ : IsLineWithEnds A₀ a b) (l₁ : IsLineWithEnds A₁ a b) (l₂ : IsLineWithEnds A₂ a b)
    (i₀₁ : A₀ ∩ A₁ = {a, b}) (i₁₂ : A₁ ∩ A₂ = {a, b}) (i₂₀ : A₂ ∩ A₀ = {a, b})
    (d₀ : IsClosedDisc Δ₀) (d₁ : IsClosedDisc Δ₁) (d₂ : IsClosedDisc Δ₂)
    (f₀ : frontier Δ₀ = A₁ ∪ A₂) (f₁ : frontier Δ₁ = A₂ ∪ A₀) (f₂ : frontier Δ₂ = A₀ ∪ A₁)
    (h₀ : ¬ A₀ ⊆ Δ₀) (h₁ : ¬ A₁ ⊆ Δ₁) (h₂ : ¬ A₂ ⊆ Δ₂) :
    IsClosedDisc (Δ₀ ∪ Δ₁) ∧ discBd (Δ₀ ∪ Δ₁) = discBd Δ₂ ∧ Δ₀ ∪ Δ₁ ≠ Δ₂ := by
  have : T2Space S := hS.2.1
  have c₀ : IsClosed Δ₀ := d₀.isCompact.isClosed
  have c₁ : IsClosed Δ₁ := d₁.isCompact.isClosed
  have sub₀ : A₁ ∪ A₂ ⊆ Δ₀ := f₀ ▸ c₀.frontier_subset
  have sub₁ : A₂ ∪ A₀ ⊆ Δ₁ := f₁ ▸ d₁.isCompact.isClosed.frontier_subset
  have m₂ : ∀ x, x ∈ A₂ → x ∈ A₀ → x = a ∨ x = b := fun x h h' => by
    have : x ∈ A₂ ∩ A₀ := ⟨h, h'⟩
    rwa [i₂₀] at this
  have m₁ : ∀ x, x ∈ A₁ → x ∈ A₂ → x = a ∨ x = b := fun x h h' => by
    have : x ∈ A₁ ∩ A₂ := ⟨h, h'⟩
    rwa [i₁₂] at this
  have m₀ : ∀ x, x ∈ A₀ → x ∈ A₁ → x = a ∨ x = b := fun x h h' => by
    have : x ∈ A₀ ∩ A₁ := ⟨h, h'⟩
    rwa [i₀₁] at this
  have ha : a ∈ A₀ ∩ A₁ := by rw [i₀₁]; simp
  have hb : b ∈ A₀ ∩ A₁ := by rw [i₀₁]; simp
  have ha₂ : a ∈ A₁ ∩ A₂ := by rw [i₁₂]; simp
  have hb₂ : b ∈ A₁ ∩ A₂ := by rw [i₁₂]; simp
  have out₀ : Disjoint (A₀ \ {a, b}) Δ₀ := by
    have hdis : Disjoint (A₀ \ {a, b}) (frontier Δ₀) := by
      rw [f₀, disjoint_left]
      rintro x ⟨hx, hxn⟩ (h' | h')
      · exact hxn (m₀ x hx h')
      · exact hxn (m₂ x h' hx)
    refine (subset_or_disjoint_of_frontier c₀ (IsLineWithEnds.isPreconnected_sdiff_pair l₀) hdis).resolve_left ?_
    intro hsub
    refine h₀ fun x hx => ?_
    by_cases hxab : x ∈ ({a, b} : Set S)
    · rcases hxab with rfl | rfl
      · exact sub₀ (Or.inl ha.2)
      · exact sub₀ (Or.inl hb.2)
    · exact hsub ⟨hx, hxab⟩
  have out₁ : Disjoint (A₁ \ {a, b}) Δ₁ := by
    have hdis : Disjoint (A₁ \ {a, b}) (frontier Δ₁) := by
      rw [f₁, disjoint_left]
      rintro x ⟨hx, hxn⟩ (h' | h')
      · exact hxn (m₁ x hx h')
      · exact hxn (m₀ x h' hx)
    refine (subset_or_disjoint_of_frontier c₁ (IsLineWithEnds.isPreconnected_sdiff_pair l₁) hdis).resolve_left ?_
    intro hsub
    refine h₁ fun x hx => ?_
    by_cases hxab : x ∈ ({a, b} : Set S)
    · rcases hxab with rfl | rfl
      · exact sub₁ (Or.inl ha₂.2)
      · exact sub₁ (Or.inl hb₂.2)
    · exact hsub ⟨hx, hxab⟩
  have hint : Disjoint (Δ₁ \ frontier Δ₁) Δ₀ := by
    have hdis : Disjoint (Δ₁ \ frontier Δ₁) (frontier Δ₀) := by
      rw [f₀, disjoint_left]
      rintro x ⟨hxD, hxf⟩ (h' | h')
      · by_cases hxab : x ∈ ({a, b} : Set S)
        · apply hxf
          rw [f₁]
          rcases hxab with rfl | rfl
          · exact Or.inl ha₂.2
          · exact Or.inl hb₂.2
        · exact disjoint_left.mp out₁ ⟨h', hxab⟩ hxD
      · exact hxf (f₁ ▸ Or.inl h')
    refine (subset_or_disjoint_of_frontier c₀ (IsClosedDisc.isPreconnected_diff_frontier hS d₁) hdis).resolve_left ?_
    intro hsub
    refine h₀ fun x hx => ?_
    have hxD : x ∈ Δ₁ := sub₁ (Or.inr hx)
    exact c₀.closure_subset_iff.mpr hsub (IsClosedDisc.subset_closure_diff_frontier hS d₁ hxD)
  have hcap : Δ₀ ∩ Δ₁ = A₂ := by
    apply subset_antisymm
    · rintro x ⟨hx₀, hx₁⟩
      have hxf : x ∈ frontier Δ₁ := by
        by_contra hn
        exact disjoint_left.mp hint ⟨hx₁, hn⟩ hx₀
      rw [f₁] at hxf
      rcases hxf with h' | h'
      · exact h'
      · by_cases hxab : x ∈ ({a, b} : Set S)
        · rcases hxab with rfl | rfl
          · exact ha₂.2
          · exact hb₂.2
        · exact absurd hx₀ (disjoint_left.mp out₀ ⟨h', hxab⟩)
    · exact fun x hx => ⟨sub₀ (Or.inr hx), sub₁ (Or.inl hx)⟩
  have e₀ := IsClosedDisc.frontier_eq_discBd hS d₀
  have e₁ := IsClosedDisc.frontier_eq_discBd hS d₁
  have e₂ := IsClosedDisc.frontier_eq_discBd hS d₂
  obtain ⟨dU, hU⟩ := disc_union Δ₀ Δ₁ A₂ a b d₀ d₁ l₂ hcap
    (by rw [← e₀, f₀]; exact subset_union_right) (by rw [← e₁, f₁]; exact subset_union_left)
  have hbd : discBd (Δ₀ ∪ Δ₁) = discBd Δ₂ := by
    rw [hU, ← e₀, ← e₁, ← e₂, f₀, f₁, f₂]
    ext x
    constructor
    · rintro ⟨(h' | h') | h' | h', hn⟩
      · exact Or.inr h'
      · have hab : x ∈ ({a, b} : Set S) := by
          by_contra hab
          exact hn ⟨h', hab⟩
        rcases hab with rfl | rfl
        · exact Or.inr ha.2
        · exact Or.inr hb.2
      · have hab : x ∈ ({a, b} : Set S) := by
          by_contra hab
          exact hn ⟨h', hab⟩
        rcases hab with rfl | rfl
        · exact Or.inr ha.2
        · exact Or.inr hb.2
      · exact Or.inl h'
    · rintro (h' | h')
      · refine ⟨Or.inr (Or.inr h'), fun hx => hx.2 (m₂ x hx.1 h')⟩
      · refine ⟨Or.inl (Or.inl h'), fun hx => hx.2 (m₁ x h' hx.1)⟩
  exact ⟨dU, hbd, fun heq => h₂ fun x hx => heq ▸ Or.inl (sub₀ (Or.inr hx))⟩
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
omit [T2Space S] in
theorem ne_of_isPathBetween {P : Drawing S} {a b : S} (hP : P.IsPathBetween a b)
    (hl : 0 < P.length) : a ≠ b := by
  rintro rfl
  obtain ⟨W, hW, -, hE⟩ := hP
  cases W with
  | nil _ =>
    rw [Drawing.length, hE] at hl
    simp [GraphWalk.edges] at hl
  | cons h r =>
    exact (List.nodup_cons.mp hW).1 r.end_mem_support
theorem isLine_of_isPathBetween {P : Drawing S} {a b : S} (hP : P.IsPathBetween a b)
    (hab : a ≠ b) : IsLineWithEnds P.U a b := by
  obtain ⟨W, hW, hV, hE⟩ := hP
  have := walk_isLine P W hW hab
  rwa [← hV, ← hE, ← Drawing.U_eq] at this
omit [T2Space S] in
theorem U_inter_of_disjoint {Γ C D : Drawing S} (hC : C.IsSubdrawing Γ) (hD : D.IsSubdrawing Γ)
    (hE : Disjoint C.E D.E) : C.U ∩ D.U = C.V ∩ D.V := by
  apply subset_antisymm
  · rintro x ⟨hxC, hxD⟩
    have key : ∀ {C D : Drawing S}, C.IsSubdrawing Γ → D.IsSubdrawing Γ → x ∈ C.U → x ∈ D.U →
        x ∉ C.V → ∃ f ∈ C.E, x ∈ f ∧ x ∉ D.V := by
      intro C D hC hD hxC hxD hn
      obtain ⟨f, hf, hxf⟩ := C.exists_edge_of_mem hxC hn
      exact ⟨f, hf, hxf, fun h => ((hC.2 hf).2.1 hxf).2 (hD.1 h)⟩
    by_cases h₁ : x ∈ C.V
    · by_cases h₂ : x ∈ D.V
      · exact ⟨h₁, h₂⟩
      · obtain ⟨g, hg, hxg, -⟩ := key hD hC hxD hxC h₂
        exact absurd (hC.1 h₁) ((hD.2 hg).2.1 hxg).2
    · obtain ⟨f, hf, hxf, hn⟩ := key hC hD hxC hxD h₁
      obtain ⟨g, hg, hxg⟩ := D.exists_edge_of_mem hxD hn
      have := Γ.edge_eq_of_mem (hC.2 hf) (hD.2 hg) hxf hxg
      exact absurd (this ▸ hg) (disjoint_left.mp hE hf)
  · exact fun x hx => ⟨C.V_subset_U hx.1, D.V_subset_U hx.2⟩
end Paths
section Tangle
variable [T1Space S] {Γ : PaintingOrDrawing S} {Γ' : Drawing S} {θ : ℕ}
  {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))} {ins : Drawing S → Set S}
omit [T1Space S] in
theorem PaintingOrDrawing.toHypergraph_inc {Γ : PaintingOrDrawing S} {e : Set S} {v : S} :
    Γ.toHypergraph.Inc e v ↔ e ∈ Γ.E ∧ v ∈ Γ.V ∧ v ∈ closure e := by
  cases Γ <;> rfl
omit [T1Space S] in
theorem PaintingOrDrawing.edge_props {Γ : PaintingOrDrawing S} {e : Set S} (he : e ∈ Γ.E) :
    IsPreconnected e ∧ Disjoint e Γ.V ∧ e ⊆ Γ.U ∧ e.Nonempty := by
  cases Γ with
  | painting Γ =>
    exact ⟨he.2.2.1.isConnected.isPreconnected, disjoint_left.mpr fun x hx => (he.2.1 hx).2,
      fun x hx => (he.2.1 hx).1, he.1⟩
  | drawing Γ =>
    exact ⟨he.2.2.1.isConnected.isPreconnected, disjoint_left.mpr fun x hx => (he.2.1 hx).2,
      fun x hx => (he.2.1 hx).1, he.1⟩
omit [T1Space S] in
theorem edge_subset_or_disjoint_of_radial (hrad : Γ.U ∩ Γ'.U = Γ.V) {Δ : Set S} (hΔ : IsClosed Δ)
    (hb : frontier Δ ⊆ Γ'.U) {e : Set S} (he : e ∈ Γ.E) : e ⊆ Δ ∨ Disjoint e Δ := by
  obtain ⟨hp, hd, hU, -⟩ := Γ.edge_props he
  refine subset_or_disjoint_of_frontier hΔ hp (disjoint_left.mpr fun x hx hf => ?_)
  have : x ∈ Γ.U ∩ Γ'.U := ⟨hU hx, hb hf⟩
  rw [hrad] at this
  exact disjoint_left.mp hd hx this
omit [T1Space S] in
theorem not_cover (hT : IsPretangle Γ.toHypergraph θ T) (hrad : Γ.U ∩ Γ'.U = Γ.V)
    {Δ₁ Δ₂ Δ₃ : Set S} (c₁ : IsClosed Δ₁) (c₂ : IsClosed Δ₂) (c₃ : IsClosed Δ₃)
    (b₁ : frontier Δ₁ ⊆ Γ'.U) (b₂ : frontier Δ₂ ⊆ Γ'.U) (b₃ : frontier Δ₃ ⊆ Γ'.U)
    (m₁ : (Γ.inter Δ₁, Γ.interOutside Δ₁) ∈ T) (m₂ : (Γ.inter Δ₂, Γ.interOutside Δ₂) ∈ T)
    (m₃ : (Γ.inter Δ₃, Γ.interOutside Δ₃) ∈ T) (hcov : Δ₁ ∪ Δ₂ ∪ Δ₃ = univ) : False := by
  have hedge : ∀ e ∈ Γ.E, e ⊆ Δ₁ ∨ e ⊆ Δ₂ ∨ e ⊆ Δ₃ := by
    intro e he
    obtain ⟨x, hx⟩ := (Γ.edge_props he).2.2.2
    have hxc : x ∈ Δ₁ ∪ Δ₂ ∪ Δ₃ := hcov ▸ mem_univ x
    have side : ∀ {Δ : Set S}, IsClosed Δ → frontier Δ ⊆ Γ'.U → x ∈ Δ → e ⊆ Δ := fun c b h =>
      (edge_subset_or_disjoint_of_radial hrad c b he).resolve_right
        fun hd => disjoint_left.mp hd hx h
    rcases hxc with (h | h) | h
    · exact Or.inl (side c₁ b₁ h)
    · exact Or.inr (Or.inl (side c₂ b₂ h))
    · exact Or.inr (Or.inr (side c₃ b₃ h))
  refine hT.axiom2 m₁ m₂ m₃ (Hypergraph.ext ?_ ?_ ?_)
  · ext v
    simp only [PaintingOrDrawing.toHypergraph_vertexSet]
    constructor
    · rintro ((h | h) | h) <;> exact h.1
    · intro hv
      have hvc : v ∈ Δ₁ ∪ Δ₂ ∪ Δ₃ := hcov ▸ mem_univ v
      rcases hvc with (h | h) | h
      · exact Or.inl (Or.inl ⟨hv, h⟩)
      · exact Or.inl (Or.inr ⟨hv, h⟩)
      · exact Or.inr ⟨hv, h⟩
  · ext e
    simp only [PaintingOrDrawing.toHypergraph_edgeSet]
    constructor
    · rintro ((h | h) | h) <;> exact h.1
    · intro he
      rcases hedge e he with h | h | h
      · exact Or.inl (Or.inl ⟨he, h⟩)
      · exact Or.inl (Or.inr ⟨he, h⟩)
      · exact Or.inr ⟨he, h⟩
  · funext e v
    apply propext
    constructor
    · rintro ((h | h) | h) <;> exact h.1
    · intro hi
      have hcl : ∀ {Δ : Set S}, IsClosed Δ → e ⊆ Δ → v ∈ Δ := fun c h =>
        c.closure_subset_iff.mpr h (PaintingOrDrawing.toHypergraph_inc.mp hi).2.2
      rcases hedge e (PaintingOrDrawing.toHypergraph_inc.mp hi).1 with h | h | h
      · exact Or.inl (Or.inl ⟨hi, h, hcl c₁ h⟩)
      · exact Or.inl (Or.inr ⟨hi, h, hcl c₂ h⟩)
      · exact Or.inr ⟨hi, h, hcl c₃ h⟩
theorem isSlope_of_mono [ConnectedSpace S] {Γ' : Drawing S} {k : ℕ} {ins : Drawing S → Set S} (hS : IsClosedSurface S)
    (hk : 2 ≤ k)
    (hd : ∀ C : Drawing S, C.IsCircuit → C.IsSubdrawing Γ' → C.length < k → IsClosedDisc (ins C) ∧ subBd (ins C) = C.U)
    (hmono : ∀ C₁ C₂ : Drawing S, C₁.IsCircuit → C₁.IsSubdrawing Γ' → C₁.length < k →
      C₂.IsCircuit → C₂.IsSubdrawing Γ' → C₂.length < k → C₁.U ⊆ ins C₂ → ins C₁ ⊆ ins C₂)
    (htheta : IsSphere S → ∀ C₀, C₀.IsCircuit → C₀.IsSubdrawing Γ' → C₀.length < k →
      ∀ C₁, C₁.IsCircuit → C₁.IsSubdrawing Γ' → C₁.length < k →
      ∀ C₂, C₂.IsCircuit → C₂.IsSubdrawing Γ' → C₂.length < k → ins C₀ ∪ ins C₁ ∪ ins C₂ ≠ univ) :
    IsSlope Γ' k ins := by
  have : T2Space S := hS.2.1
  have hfr : ∀ C : Drawing S, C.IsCircuit → C.IsSubdrawing Γ' → C.length < k →
      IsClosedDisc (ins C) ∧ frontier (ins C) = C.U ∧ IsClosed (ins C) := by
    intro C h s l
    obtain ⟨d, b⟩ := hd C h s l
    rw [subBd_eq_frontier] at b
    exact ⟨d, b, d.isCompact.isClosed⟩
  refine ⟨hk, fun C h s l => (hd C h s l).1, fun C h s l => (hd C h s l).2, hmono, ?_⟩
  intro P₀ P₁ P₂ a b hP₀ hP₁ hP₂ s₀ s₁ s₂ p₀ p₁ p₂ v₀₁ v₁₂ v₂₀ e₀₁ e₁₂ e₂₀ l₀ l₁ l₂
  have hab := ne_of_isPathBetween hP₀ p₀
  have supU : ∀ {P Q : Drawing S}, P.IsSubdrawing Γ' → Q.IsSubdrawing Γ' →
      (Γ'.sup P Q).U = P.U ∪ Q.U := by
    intro P Q hP hQ
    rw [Drawing.U_eq, Drawing.sup_V hP hQ, Drawing.sup_E hP hQ, P.U_eq, Q.U_eq, biUnion_union]
    ext x
    simp only [mem_union]
    tauto
  have circ : ∀ {P Q : Drawing S}, P.IsPathBetween a b → Q.IsPathBetween a b →
      P.IsSubdrawing Γ' → Q.IsSubdrawing Γ' → P.V ∩ Q.V = {a, b} → Disjoint P.E Q.E →
      (Γ'.sup P Q).IsCircuit ∧ (Γ'.sup P Q).IsSubdrawing Γ' := fun hP hQ sP sQ v e =>
    ⟨Drawing.isCircuit_sup hP hQ sP sQ hab v e, Drawing.sup_isSubdrawing Γ' _ _⟩
  obtain ⟨c₀, ss₀⟩ := circ hP₁ hP₂ s₁ s₂ v₁₂ e₁₂
  obtain ⟨c₁, ss₁⟩ := circ hP₂ hP₀ s₂ s₀ v₂₀ e₂₀
  obtain ⟨c₂, ss₂⟩ := circ hP₀ hP₁ s₀ s₁ v₀₁ e₀₁
  obtain ⟨d₀, f₀, cl₀⟩ := hfr _ c₀ ss₀ l₀
  obtain ⟨d₁, f₁, cl₁⟩ := hfr _ c₁ ss₁ l₁
  obtain ⟨d₂, f₂, cl₂⟩ := hfr _ c₂ ss₂ l₂
  have f₀' := f₀
  have f₁' := f₁
  have f₂' := f₂
  rw [supU s₁ s₂] at f₀
  rw [supU s₂ s₀] at f₁
  rw [supU s₀ s₁] at f₂
  have sub : ∀ {Δ F : Set S}, IsClosed Δ → frontier Δ = F → F ⊆ Δ := fun c h => h ▸ c.frontier_subset
  have sb₀ := sub cl₀ f₀
  have sb₁ := sub cl₁ f₁
  have sb₂ := sub cl₂ f₂
  by_cases h₀ : P₀.U ⊆ ins (Γ'.sup P₁ P₂)
  · refine Or.inl ⟨hmono _ _ c₁ ss₁ l₁ c₀ ss₀ l₀ ?_, hmono _ _ c₂ ss₂ l₂ c₀ ss₀ l₀ ?_⟩
    · rw [supU s₂ s₀]
      exact union_subset (subset_union_right.trans sb₀) h₀
    · rw [supU s₀ s₁]
      exact union_subset h₀ (subset_union_left.trans sb₀)
  by_cases h₁ : P₁.U ⊆ ins (Γ'.sup P₂ P₀)
  · refine Or.inr (Or.inl ⟨hmono _ _ c₀ ss₀ l₀ c₁ ss₁ l₁ ?_, hmono _ _ c₂ ss₂ l₂ c₁ ss₁ l₁ ?_⟩)
    · rw [supU s₁ s₂]
      exact union_subset h₁ (subset_union_left.trans sb₁)
    · rw [supU s₀ s₁]
      exact union_subset (subset_union_right.trans sb₁) h₁
  by_cases h₂ : P₂.U ⊆ ins (Γ'.sup P₀ P₁)
  · refine Or.inr (Or.inr ⟨hmono _ _ c₀ ss₀ l₀ c₂ ss₂ l₂ ?_, hmono _ _ c₁ ss₁ l₁ c₂ ss₂ l₂ ?_⟩)
    · rw [supU s₁ s₂]
      exact union_subset (subset_union_right.trans sb₂) h₂
    · rw [supU s₂ s₀]
      exact union_subset h₂ (subset_union_left.trans sb₂)
  exfalso
  obtain ⟨dU, hbd, hne⟩ := theta_union hS (isLine_of_isPathBetween hP₀ hab) (isLine_of_isPathBetween hP₁ hab)
    (isLine_of_isPathBetween hP₂ hab) (by rw [U_inter_of_disjoint s₀ s₁ e₀₁, v₀₁])
    (by rw [U_inter_of_disjoint s₁ s₂ e₁₂, v₁₂]) (by rw [U_inter_of_disjoint s₂ s₀ e₂₀, v₂₀])
    d₀ d₁ d₂ f₀ f₁ f₂ h₀ h₁ h₂
  by_cases hsph : IsSphere S
  · refine htheta hsph _ c₀ ss₀ l₀ _ c₁ ss₁ l₁ _ c₂ ss₂ l₂ ?_
    rw [cover_of_discBd_eq hS dU d₂ hbd hne]
  · exact hne (eq_of_discBd_eq (IsClosedSurface.isSurface hS) hsph dU d₂ hbd)
theorem isSlope_of_derived [ConnectedSpace S] (hS : IsClosedSurface S)
    (hT : IsPretangle Γ.toHypergraph θ T) (hrad : Γ.U ∩ Γ'.U = Γ.V)
    (hd : IsDerivedSlope Γ Γ' θ T ins) : IsSlope Γ' (2 * θ) ins := by
  have : T2Space S := hS.2.1
  have hfr : ∀ C : Drawing S, C.IsCircuit → C.IsSubdrawing Γ' → C.length < 2 * θ →
      IsClosedDisc (ins C) ∧ frontier (ins C) = C.U ∧ IsClosed (ins C) ∧
      frontier (ins C) ⊆ Γ'.U ∧ (Γ.inter (ins C), Γ.interOutside (ins C)) ∈ T := by
    intro C h s l
    obtain ⟨d, b, m⟩ := hd C h s l
    rw [subBd_eq_frontier] at b
    exact ⟨d, b, d.isCompact.isClosed, b ▸ s.U_subset, m⟩
  have hmono : ∀ C₁ C₂ : Drawing S, C₁.IsCircuit → C₁.IsSubdrawing Γ' → C₁.length < 2 * θ →
      C₂.IsCircuit → C₂.IsSubdrawing Γ' → C₂.length < 2 * θ → C₁.U ⊆ ins C₂ →
      ins C₁ ⊆ ins C₂ := by
    intro C₁ C₂ h₁ s₁ l₁ h₂ s₂ l₂ hsub
    obtain ⟨d₁, f₁, c₁, b₁, m₁⟩ := hfr C₁ h₁ s₁ l₁
    obtain ⟨d₂, f₂, c₂, b₂, m₂⟩ := hfr C₂ h₂ s₂ l₂
    obtain ⟨Δ, ⟨hΔD, dΔ, bΔ, -⟩, -⟩ := disc_oArc (ins C₂) (discBd (ins C₁)) d₂
      (by rw [← IsClosedDisc.frontier_eq_discBd hS d₁, f₁]; exact hsub) (d₁.isOArc_discBd)
    by_cases heq : ins C₁ = Δ
    · exact heq ▸ hΔD
    · exfalso
      have hcov := cover_of_discBd_eq hS d₁ dΔ bΔ.symm heq
      refine not_cover hT hrad c₁ c₂ c₂ b₁ b₂ b₂ m₁ m₂ m₂ (eq_univ_of_univ_subset ?_)
      rw [← hcov]
      exact fun x hx => hx.elim (fun h => Or.inl (Or.inl h)) fun h => Or.inr (hΔD h)
  refine isSlope_of_mono hS (by have := hT.one_le; omega) (fun C h s l => ⟨(hd C h s l).1, (hd C h s l).2.1⟩) hmono ?_
  rintro - C₀ h₀ s₀ l₀ C₁ h₁ s₁ l₁ C₂ h₂ s₂ l₂ hcov
  obtain ⟨-, -, cl₀, b₀, m₀⟩ := hfr C₀ h₀ s₀ l₀
  obtain ⟨-, -, cl₁, b₁, m₁⟩ := hfr C₁ h₁ s₁ l₁
  obtain ⟨-, -, cl₂, b₂, m₂⟩ := hfr C₂ h₂ s₂ l₂
  exact not_cover hT hrad cl₀ cl₁ cl₂ b₀ b₁ b₂ m₀ m₁ m₂ hcov
omit [T1Space S] in
theorem inter_outside_vertex (hV : Γ.V ⊆ Γ'.V) {C : Drawing S} (hCs : C.IsSubdrawing Γ')
    {Δ : Set S} (hb : frontier Δ = C.U) {x : S}
    (hx : x ∈ (Γ.inter Δ ∩ Γ.interOutside Δ).vertexSet) : x ∈ C.V ∩ Γ.V := by
  obtain ⟨⟨hxV, hxΔ⟩, -, hxc⟩ := hx
  have hxf : x ∈ C.U := by
    rw [← hb, frontier_eq_closure_inter_closure]
    exact ⟨subset_closure hxΔ, by rwa [compl_eq_univ_sdiff]⟩
  have hxV' : x ∈ Γ.V := Γ.toHypergraph_vertexSet ▸ hxV
  by_contra hn
  have hxC : x ∉ C.V := fun h => hn ⟨h, hxV'⟩
  obtain ⟨f, hf, hxef⟩ := C.exists_edge_of_mem hxf hxC
  exact ((hCs.2 hf).2.1 hxef).2 (hV hxV')
omit [T1Space S] in
theorem mem_of_circuits [T2Space S] (hT : IsPretangle Γ.toHypergraph θ T) (hVs : Γ.V ⊆ Γ'.V)
    (hd : IsDerivedSlope Γ Γ' θ T ins) (hiso : ∀ v ∈ Γ.V, ∃ e ∈ Γ.E, v ∈ closure e)
    {A B : Hypergraph S (Set S)} (hsep : Γ.toHypergraph.IsSeparation A B)
    (hord : separationOrder A B < θ) {k : ℕ} {C : Fin k → Drawing S}
    (hC : ∀ i, (C i).IsCircuit ∧ (C i).IsSubdrawing Γ' ∧ (C i).length < 2 * θ ∧
      (C i).V ∩ Γ.V ⊆ (A ∩ B).vertexSet)
    (hin : ∀ e ∈ A.edgeSet, ∃ i, e ⊆ ins (C i)) : (A, B) ∈ T := by
  rcases hT.axiom1 hsep hord with h | hBA
  · exact h
  exfalso
  have hinf : (A ∩ B) ≤ Γ.toHypergraph := by
    refine le_trans ?_ hsep.left_le
    refine ⟨inter_subset_left, inter_subset_left, fun e he => ?_⟩
    have h₀ : (A ∩ B).edgeSet = ∅ := hsep.edgeSet_inter_eq
    rw [h₀] at he
    exact absurd he (notMem_empty e)
  have hE₀ : (A ∩ B).edgeSet = ∅ := hsep.edgeSet_inter_eq
  have hsep₀ : Γ.toHypergraph.IsSeparation (A ∩ B) Γ.toHypergraph := by
    refine ⟨hinf, le_rfl, ?_, ?_⟩
    · exact le_antisymm (by
        refine ⟨union_subset hinf.vertexSet_subset subset_rfl,
          union_subset hinf.edgeSet_subset subset_rfl, fun e he => ?_⟩
        rcases he with he | he
        · rw [hE₀] at he
          exact absurd he (notMem_empty e)
        · ext v
          constructor
          · exact fun h => Or.inr h
          · rintro (h | h)
            · exact absurd ((A ∩ B).edge_mem_of_inc h) (by rw [hE₀]; exact notMem_empty e)
            · exact h)
        (Hypergraph.IsSubhypergraph.mk subset_union_right subset_union_right fun e he => by
          ext v
          constructor
          · rintro (h | h)
            · exact absurd ((A ∩ B).edge_mem_of_inc h) (by rw [hE₀]; exact notMem_empty e)
            · exact h
          · exact fun h => Or.inr h)
    · have : ((A ∩ B) ∩ Γ.toHypergraph).edgeSet ⊆ ∅ := fun e he => hE₀ ▸ he.1
      exact subset_empty_iff.mp this
  have hord₀ : separationOrder (A ∩ B) Γ.toHypergraph < θ := by
    refine lt_of_le_of_lt (ncard_le_ncard inter_subset_left (A ∩ B).vertexSet_finite) hord
  have hm₀ : (A ∩ B, Γ.toHypergraph) ∈ T := by
    rcases hT.axiom1 hsep₀ hord₀ with h | h
    · exact h
    · have heq : Γ.toHypergraph ∪ Γ.toHypergraph ∪ Γ.toHypergraph = Γ.toHypergraph := by
        rw [GM10.union_self, GM10.union_self]
      exact absurd heq (hT.axiom2 h h h)
  classical
  let L : List (Hypergraph S (Set S) × Hypergraph S (Set S)) :=
    (A ∩ B, Γ.toHypergraph) ::
      (List.finRange k).map fun i => (Γ.inter (ins (C i)), Γ.interOutside (ins (C i)))
  have hcirc : ∀ i, IsClosed (ins (C i)) ∧ frontier (ins (C i)) = (C i).U ∧
      (Γ.inter (ins (C i)), Γ.interOutside (ins (C i))) ∈ T := fun i => by
    obtain ⟨c, s, l, -⟩ := hC i
    obtain ⟨d, b, m⟩ := hd _ c s l
    exact ⟨d.isCompact.isClosed, by rwa [subBd_eq_frontier] at b, m⟩
  have hmem : ∀ i, (Γ.inter (ins (C i)), Γ.interOutside (ins (C i))) ∈ L := fun i =>
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  refine theorem_6_2_proof hT hBA L ?_ ?_ ?_ ?_
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hm₀
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
      exact (hcirc i).2.2
  · intro p hp x hx
    rw [GM10.inter_comm B A]
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hx.1
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hp
      exact (hC i).2.2.2 (inter_outside_vertex hVs (hC i).2.1 (hcirc i).2.1 hx)
  · intro v hv
    by_cases hvB : v ∈ B.vertexSet
    · exact ⟨_, List.mem_cons_self .., ⟨hv, hvB⟩⟩
    have hvΓ : v ∈ Γ.V := Γ.toHypergraph_vertexSet ▸ hsep.left_le.vertexSet_subset hv
    obtain ⟨e, he, hve⟩ := hiso v hvΓ
    have hinc : Γ.toHypergraph.Inc e v := PaintingOrDrawing.toHypergraph_inc.mpr ⟨he, hvΓ, hve⟩
    rw [← hsep.union_eq] at hinc
    rcases hinc with hinc | hinc
    · obtain ⟨i, hi⟩ := hin e (A.edge_mem_of_inc hinc)
      exact ⟨_, hmem i, hvΓ, (hcirc i).1.closure_subset_iff.mpr hi hve⟩
    · exact absurd (B.vertex_mem_of_inc hinc) hvB
  · intro e he
    obtain ⟨i, hi⟩ := hin e he
    refine ⟨_, hmem i, ?_, hi⟩
    have : e ∈ Γ.toHypergraph.edgeSet := hsep.left_le.edgeSet_subset he
    exact Γ.toHypergraph_edgeSet ▸ this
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
theorem isWeighting_radial (hθ : 1 ≤ θ) (hV : Γ.V ⊆ Γ'.V)
    (hbip : ∀ e x y, Γ'.toGraph.IsLink e x y → (x ∈ Γ.V ↔ y ∉ Γ.V)) :
    IsWeighting Γ' (2 * θ) Γ.V θ := by
  classical
  refine ⟨hV, hθ, fun C hC hCs hl => ?_⟩
  obtain ⟨u, W, ⟨hnd, hed⟩, -, hCV, hCE⟩ := hC
  have hlen : C.length = W.length := by
    rw [Drawing.length, hCE]
    have h : {e | e ∈ W.edges} = (W.edges.toFinset : Set (Set S)) := by
      ext x
      simp
    rw [h, ncard_coe_finset, List.toFinset_card_of_nodup hed]
    rfl
  have hb' : ∀ e x y, C.toGraph.IsLink e x y → (x ∈ Γ.V ↔ y ∉ Γ.V) := by
    intro e x y hl'
    refine hbip e x y ⟨hCs.2 hl'.1, hCs.1 hl'.2.1, hCs.1 hl'.2.2.1, ?_⟩
    rw [← hCs.closure_inter_V hl'.1]
    exact hl'.2.2.2
  have hc := two_mul_count_le Γ.V hb' W
  have hcard : W.support.tail.countP (· ∈ Γ.V) ≤ (Γ.V ∩ C.V).ncard := by
    have hf : (W.support.tail.filter (· ∈ Γ.V)).Nodup := hnd.filter _
    have hsub : ((W.support.tail.filter (· ∈ Γ.V)).toFinset : Set S) ⊆ Γ.V ∩ C.V := by
      intro x hx
      have hx' : x ∈ W.support.tail ∧ x ∈ Γ.V := by simpa using hx
      refine ⟨hx'.2, ?_⟩
      rw [hCV]
      exact List.mem_of_mem_tail hx'.1
    have := ncard_le_ncard hsub (C.finite_V.subset fun x hx => hx.2)
    rw [ncard_coe_finset, List.toFinset_card_of_nodup hf] at this
    rwa [List.countP_eq_length_filter]
  omega
def RegionFacts (Γ : PaintingOrDrawing S) (Γ' : Drawing S) : Prop :=
  (∀ s ∈ Γ'.R, ∃ e ∈ Γ.E, e ⊆ s) ∧ (∀ s ∈ Γ'.R, ∀ e ∈ Γ.E, ∀ f ∈ Γ.E, e ⊆ s → f ⊆ s → e = f) ∧
    ∀ s ∈ Γ'.R, ∀ e ∈ Γ.E, e ⊆ s → ∀ v ∈ Γ.V, v ∈ closure s → v ∈ closure e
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
omit [T1Space S] in
theorem exists_edge_of_regionFacts [ConnectedSpace S] (hS : IsClosedSurface S)
    (hf : RegionFacts Γ Γ') {v : S} (hv : v ∈ Γ.V) : ∃ e ∈ Γ.E, v ∈ closure e := by
  have : T2Space S := hS.2.1
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  have hfin := finite_R hS Γ'
  have hdense : v ∈ closure (⋃₀ Γ'.R) := by
    refine mem_closure_iff.mpr fun O hO hvO => ?_
    obtain ⟨y, hyO, hyU⟩ := exists_notMem_U (Γ := Γ') hS hO ⟨v, hvO⟩
    obtain ⟨s, hs, hys⟩ := exists_region_of_notMem hyU
    exact ⟨y, hyO, s, hs, hys⟩
  rw [hfin.closure_sUnion] at hdense
  obtain ⟨s, hs, hvs⟩ := mem_iUnion₂.mp hdense
  obtain ⟨e, he, hes⟩ := hf.1 s hs
  exact ⟨e, he, hf.2.2 s hs e he hes v hv hvs⟩
section Sep
variable {A B : Hypergraph S (Set S)}
omit [T1Space S] in
theorem compl_regions (hf : RegionFacts Γ Γ') (hsep : Γ.toHypergraph.IsSeparation A B) :
    Γ'.R \ PaintingOrDrawing.regionsIncludingEdge Γ' A =
      PaintingOrDrawing.regionsIncludingEdge Γ' B := by
  have hE : (A ∩ B).edgeSet = ∅ := hsep.edgeSet_inter_eq
  have hA : ∀ {e}, e ∈ A.edgeSet → e ∈ Γ.E := fun h =>
    Γ.toHypergraph_edgeSet ▸ hsep.left_le.edgeSet_subset h
  have hB : ∀ {e}, e ∈ B.edgeSet → e ∈ Γ.E := fun h =>
    Γ.toHypergraph_edgeSet ▸ hsep.right_le.edgeSet_subset h
  ext s
  constructor
  · rintro ⟨hs, hn⟩
    obtain ⟨e, he, hes⟩ := hf.1 s hs
    have he' : e ∈ (A ∪ B).edgeSet := by
      rw [hsep.union_eq]
      exact Γ.toHypergraph_edgeSet ▸ he
    rcases he' with h | h
    · exact absurd ⟨hs, e, h, hes⟩ hn
    · exact ⟨hs, e, h, hes⟩
  · rintro ⟨hs, e, he, hes⟩
    refine ⟨hs, ?_⟩
    rintro ⟨-, f, hfa, hfs⟩
    have := hf.2.1 s hs f (hA hfa) e (hB he) hfs hes
    subst this
    have : f ∈ (A ∩ B).edgeSet := ⟨hfa, he⟩
    rw [hE] at this
    exact notMem_empty _ this
omit [T1Space S] in
theorem mem_side (hf : RegionFacts Γ Γ') (hsep : Γ.toHypergraph.IsSeparation A B) {v : S}
    (hv : v ∈ Γ.V) {s : Set S} (hs : s ∈ PaintingOrDrawing.regionsIncludingEdge Γ' A)
    (hvs : v ∈ closure s) : v ∈ A.vertexSet := by
  obtain ⟨hR, e, he, hes⟩ := hs
  have heΓ : e ∈ Γ.E := Γ.toHypergraph_edgeSet ▸ hsep.left_le.edgeSet_subset he
  have hinc : Γ.toHypergraph.Inc e v :=
    PaintingOrDrawing.toHypergraph_inc.mpr ⟨heΓ, hv, hf.2.2 s hR e heΓ hes v hv hvs⟩
  rw [← hsep.union_eq] at hinc
  rcases hinc with hinc | hinc
  · exact A.vertex_mem_of_inc hinc
  · have : e ∈ (A ∩ B).edgeSet := ⟨he, B.edge_mem_of_inc hinc⟩
    rw [show (A ∩ B).edgeSet = ∅ from hsep.edgeSet_inter_eq] at this
    exact absurd this (notMem_empty _)
theorem boundary_vertex (hS : IsClosedSurface S) (hf : RegionFacts Γ Γ')
    (hsep : Γ.toHypergraph.IsSeparation A B) {v : S} (hv : v ∈ Γ.V)
    (hN : v ∈ (boundaryDrawing Γ' (PaintingOrDrawing.regionsIncludingEdge Γ' A)).V) :
    v ∈ (A ∩ B).vertexSet := by
  have : T2Space S := hS.2.1
  obtain ⟨⟨r, hr, hir⟩, s, hs, his⟩ := (mem_boundaryDrawing_V hS).mp hN
  rw [compl_regions hf hsep] at hs
  exact ⟨mem_side hf hsep hv hr hir.2.2, mem_side hf hsep.symm hv hs his.2.2⟩
theorem circuits_of_small (hS : IsClosedSurface S) (hf : RegionFacts Γ Γ')
    (hrad : Γ.U ∩ Γ'.U = Γ.V) (hsep : Γ.toHypergraph.IsSeparation A B)
    (hsm : IsSmall Γ' ins (2 * θ) Γ.V θ (PaintingOrDrawing.regionsIncludingEdge Γ' A)) :
    ∃ (k : ℕ) (C : Fin k → Drawing S),
      (∀ i : Fin k, (C i).IsCircuit ∧ (C i).IsSubdrawing Γ' ∧ (C i).length < 2 * θ ∧
        (C i).V ∩ Γ.V ⊆ (A ∩ B).vertexSet) ∧
      ∀ e ∈ A.edgeSet, ∃ i : Fin k, e ⊆ ins (C i) := by
  have : T2Space S := hS.2.1
  set N := boundaryDrawing Γ' (PaintingOrDrawing.regionsIncludingEdge Γ' A) with hN
  have hNs : N.IsSubdrawing Γ' := Drawing.span_isSubdrawing Γ' _ _
  have hex : ∀ e : A.edgeSet, ∃ C : Drawing S, C.IsCircuit ∧ C.IsSubdrawing N ∧
      C.length < 2 * θ ∧ e.1 ⊆ ins C := by
    intro e
    have heΓ : e.1 ∈ Γ.E := Γ.toHypergraph_edgeSet ▸ hsep.left_le.edgeSet_subset e.2
    obtain ⟨hp, hd, hU, x, hx⟩ := Γ.edge_props heΓ
    have hoff : ∀ y ∈ e.1, y ∉ Γ'.U := fun y hy hyU => by
      have : y ∈ Γ.U ∩ Γ'.U := ⟨hU hy, hyU⟩
      rw [hrad] at this
      exact disjoint_left.mp hd hy this
    have hr : connectedComponentIn (univ \ Γ'.U) x ∈ Γ'.R :=
      (mem_R_iff Γ').mpr ⟨x, hoff x hx, rfl⟩
    have hsub : e.1 ⊆ connectedComponentIn (univ \ Γ'.U) x :=
      hp.subset_connectedComponentIn hx fun y hy => ⟨mem_univ y, hoff y hy⟩
    obtain ⟨C, hC, hCs, hl, hin⟩ := hsm.2 _ ⟨hr, e.1, e.2, hsub⟩
    exact ⟨C, hC, hCs, hl, hsub.trans hin⟩
  choose C' hC' using hex
  have : Fintype A.edgeSet := A.edgeSet_finite.fintype
  refine ⟨Fintype.card A.edgeSet, fun i => C' ((Fintype.equivFin _).symm i), fun i => ?_, ?_⟩
  · obtain ⟨c, s, l, -⟩ := hC' ((Fintype.equivFin _).symm i)
    refine ⟨c, s.trans hNs, l, fun x hx => ?_⟩
    exact boundary_vertex hS hf hsep hx.2 (s.1 hx.1)
  · intro e he
    refine ⟨Fintype.equivFin _ ⟨e, he⟩, ?_⟩
    have := (hC' ⟨e, he⟩).2.2.2
    simpa using this
theorem small_or_small (hS : IsClosedSurface S) [ConnectedSpace S] (hf : RegionFacts Γ Γ')
    (hsl : IsSlope Γ' (2 * θ) ins) (hw : IsWeighting Γ' (2 * θ) Γ.V θ)
    (hsep : Γ.toHypergraph.IsSeparation A B) (hord : separationOrder A B < θ) :
    (IsSmall Γ' ins (2 * θ) Γ.V θ (PaintingOrDrawing.regionsIncludingEdge Γ' A) ∨
      IsSmall Γ' ins (2 * θ) Γ.V θ (PaintingOrDrawing.regionsIncludingEdge Γ' B)) ∧
    ¬ (IsSmall Γ' ins (2 * θ) Γ.V θ (PaintingOrDrawing.regionsIncludingEdge Γ' A) ∧
      IsSmall Γ' ins (2 * θ) Γ.V θ (PaintingOrDrawing.regionsIncludingEdge Γ' B)) := by
  have : T2Space S := hS.2.1
  have hsub : Γ.V ∩ (boundaryDrawing Γ' (PaintingOrDrawing.regionsIncludingEdge Γ' A)).V ⊆
      (A ∩ B).vertexSet := fun x hx => boundary_vertex hS hf hsep hx.1 hx.2
  have hlt := lt_of_le_of_lt (ncard_le_ncard hsub (A ∩ B).vertexSet_finite) hord
  have := theorem_5_2_proof hS hsl hw (fun s hs => hs.1) hlt
  rwa [compl_regions hf hsep] at this
end Sep
theorem theorem_6_3_of_regionFacts [ConnectedSpace S] (hS : IsClosedSurface S)
    (hT : IsPretangle Γ.toHypergraph θ T) (hrad : Γ.IsPreRadialDrawing Γ')
    (hd : IsDerivedSlope Γ Γ' θ T ins) (hf : RegionFacts Γ Γ') :
    (∀ A B : Hypergraph S (Set S), Γ.toHypergraph.IsSeparation A B → separationOrder A B < θ →
      ((A, B) ∈ T ↔
        ∃ (k : ℕ) (C : Fin k → Drawing S),
          (∀ i : Fin k, (C i).IsCircuit ∧ (C i).IsSubdrawing Γ' ∧ (C i).length < 2 * θ ∧
            (C i).V ∩ Γ.V ⊆ (A ∩ B).vertexSet) ∧
          ∀ e ∈ A.edgeSet, ∃ i : Fin k, e ⊆ ins (C i))) ∧
    T = inducedPretangle Γ Γ' θ ins := by
  have : T2Space S := hS.2.1
  have hr₁ : Γ.U ∩ Γ'.U = Γ.V := hrad.1
  have hVs : Γ.V ⊆ Γ'.V := hrad.2.1
  have hsl := isSlope_of_derived hS hT hr₁ hd
  have hw : IsWeighting Γ' (2 * θ) Γ.V θ :=
    isWeighting_radial hT.one_le hVs (bipartite_of_preRadial hrad)
  have hiso : ∀ v ∈ Γ.V, ∃ e ∈ Γ.E, v ∈ closure e := fun v hv =>
    exists_edge_of_regionFacts hS hf hv
  have hsmall : ∀ {A B : Hypergraph S (Set S)}, Γ.toHypergraph.IsSeparation A B →
      separationOrder A B < θ →
      IsSmall Γ' ins (2 * θ) Γ.V θ (PaintingOrDrawing.regionsIncludingEdge Γ' A) → (A, B) ∈ T := by
    intro A B hsep hord hsm
    obtain ⟨k, C, hC, hin⟩ := circuits_of_small hS hf hr₁ hsep hsm
    exact mem_of_circuits hT hVs hd hiso hsep hord hC hin
  have hmem : ∀ {A B : Hypergraph S (Set S)}, Γ.toHypergraph.IsSeparation A B →
      separationOrder A B < θ → (A, B) ∈ T →
      IsSmall Γ' ins (2 * θ) Γ.V θ (PaintingOrDrawing.regionsIncludingEdge Γ' A) := by
    intro A B hsep hord hAB
    refine (small_or_small hS hf hsl hw hsep hord).1.resolve_right fun hsm => ?_
    have hBA := hsmall hsep.symm (by rwa [GM10.separationOrder_comm]) hsm
    refine hT.axiom2 hAB hBA hBA ?_
    rw [GM10.union_assoc, GM10.union_self, hsep.union_eq]
  refine ⟨fun A B hsep hord => ⟨fun h => ?_, ?_⟩, ?_⟩
  · exact circuits_of_small hS hf hr₁ hsep (hmem hsep hord h)
  · rintro ⟨k, C, hC, hin⟩
    exact mem_of_circuits hT hVs hd hiso hsep hord hC hin
  · ext p
    constructor
    · intro hp
      have hs := hT.isSeparation (A := p.1) (B := p.2) hp
      have ho := hT.order_lt (A := p.1) (B := p.2) hp
      exact ⟨hs, ho, hmem hs ho hp⟩
    · rintro ⟨hs, ho, hsm⟩
      exact hsmall hs ho hsm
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
open Set Topology GraphMinor.Surface Filter unitInterval

variable {S : Type} [TopologicalSpace S]
theorem IsClosedSurface.locPathConnected (hS : IsClosedSurface S) : LocallyPathConnectedSpace S := by
  have hP : LocallyPathConnectedSpace OpenUnitDisc :=
    (Metric.isOpen_ball : IsOpen (Metric.ball (0 : EuclideanPlane) 1)).locallyPathConnectedSpace
  refine ⟨fun x => ⟨fun U => ⟨fun hU => ?_, fun h => ?_⟩⟩⟩
  swap
  · obtain ⟨s, ⟨hs, -⟩, hsub⟩ := h
    exact mem_of_superset hs hsub
  obtain ⟨V, hV, hxV, ⟨h⟩⟩ := hS.2.2 x
  let T : OpenUnitDisc → S := fun y => (h.symm y).1
  have hTe : IsOpenEmbedding T := hV.isOpenEmbedding_subtypeVal.comp h.symm.isOpenEmbedding
  let c : OpenUnitDisc := h ⟨x, hxV⟩
  have hTc : T c = x := by simp [T, c]
  have hU' : T ⁻¹' U ∈ 𝓝 c := (hTe.continuous.tendsto c).mono_right (by rw [hTc]) hU
  obtain ⟨s, ⟨hs, hsp⟩, hsub⟩ := (path_connected_basis c).mem_iff.mp hU'
  refine ⟨T '' s, ⟨?_, hsp.image hTe.continuous⟩, image_subset_iff.mpr hsub⟩
  rw [← hTc, ← hTe.map_nhds_eq]
  exact image_mem_map hs
theorem isPathConnected_of_isOpen (hS : IsClosedSurface S) {A : Set S} (hA : IsOpen A)
    (hc : IsPreconnected A) (hne : A.Nonempty) : IsPathConnected A := by
  have := IsClosedSurface.locPathConnected hS
  exact hA.isConnected_iff_isPathConnected.mp ⟨hne, hc⟩
theorem exists_path_of_steps {x : S} {y : ℕ → S} (p : ∀ n, Path (y n) (y (n + 1)))
    {N : ℕ → Set S} (hN : ∀ O ∈ 𝓝 x, ∃ n₀, ∀ n ≥ n₀, N n ⊆ O) (hpN : ∀ n t, p n t ∈ N n) :
    ∃ g : I → S, Continuous g ∧ g 0 = x ∧ ∀ t, 0 < t → ∃ n s, g t = p n s := by
  classical
  let cl : ℝ → I := projIcc 0 1 zero_le_one
  have hcl : Continuous cl := continuous_projIcc
  let F : ℝ → S := fun u => p ⌊u⌋₊ (cl (u - ⌊u⌋₊))
  let C : ℕ → Set ℝ := fun n => if n = 0 then Iic 1 else Icc (n : ℝ) (n + 1)
  have hfl : ∀ (u : ℝ) (m : ℕ), ⌊u⌋₊ = m → F u = p m (cl (u - m)) := by
    rintro u m rfl
    rfl
  have hFeq : ∀ (n : ℕ) (u : ℝ), u ∈ C n → F u = p n (cl (u - n)) := by
    have key : ∀ (n : ℕ) (u : ℝ), u ∈ Icc (n : ℝ) (n + 1) → F u = p n (cl (u - n)) := by
      intro n u hu
      rcases eq_or_lt_of_le hu.2 with h | h
      · have hf : ⌊u⌋₊ = n + 1 := by
          rw [h]
          exact_mod_cast Nat.floor_natCast (R := ℝ) (n + 1)
        rw [hfl u _ hf]
        have e₁ : cl (u - (n + 1 : ℕ)) = 0 := by
          rw [h]
          have : ((n : ℝ) + 1 - (n + 1 : ℕ)) = 0 := by push_cast; ring
          rw [this]
          exact projIcc_left _
        have e₂ : cl (u - n) = 1 := by
          rw [h]
          have : ((n : ℝ) + 1 - n) = 1 := by ring
          rw [this]
          exact projIcc_right _
        rw [e₁, e₂, (p (n + 1)).source, (p n).target]
      · exact hfl u n ((Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) hu.1)).mpr ⟨hu.1, h⟩)
    intro n u hu
    by_cases hn : n = 0
    · subst hn
      have hu1 : u ≤ 1 := by simpa [C] using hu
      rcases le_or_gt 0 u with h0 | h0
      · exact key 0 u (by simpa using ⟨h0, hu1⟩)
      · exact hfl u 0 (Nat.floor_of_nonpos h0.le)
    · have : u ∈ Icc (n : ℝ) (n + 1) := by simpa [C, hn] using hu
      exact key n u this
  have hFc : Continuous F := by
    have hlf : LocallyFinite C := by
      intro u
      refine ⟨Ioo (u - 1) (u + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
      refine (finite_Iic ⌈u + 1⌉₊).subset ?_
      rintro n ⟨z, hz, hzI⟩
      by_cases hn : n = 0
      · subst hn
        exact Nat.zero_le _
      · have hz' : z ∈ Icc (n : ℝ) (n + 1) := by simpa [C, hn] using hz
        have : (n : ℝ) ≤ ⌈u + 1⌉₊ := calc
          (n : ℝ) ≤ z := hz'.1
          _ ≤ u + 1 := hzI.2.le
          _ ≤ _ := Nat.le_ceil _
        exact_mod_cast this
    refine hlf.continuous ?_ ?_ ?_
    · refine eq_univ_of_forall fun u => mem_iUnion.mpr ?_
      rcases le_or_gt u 1 with h | h
      · exact ⟨0, by simpa [C] using h⟩
      · have hf : 1 ≤ ⌊u⌋₊ := Nat.le_floor (by simpa using h.le)
        refine ⟨⌊u⌋₊, ?_⟩
        have hn : ⌊u⌋₊ ≠ 0 := by omega
        simp only [C, hn, ite_false]
        exact ⟨Nat.floor_le (by linarith), (Nat.lt_floor_add_one u).le⟩
    · intro n
      by_cases hn : n = 0 <;> simp [C, hn, isClosed_Iic, isClosed_Icc]
    · intro n
      have hc : Continuous fun u : ℝ => p n (cl (u - n)) :=
        (p n).continuous.comp (hcl.comp (by fun_prop))
      exact hc.continuousOn.congr (hFeq n)
  let g : I → S := fun t => if (t : ℝ) = 0 then x else F ((t : ℝ)⁻¹ - 1)
  have hg0 : g 0 = x := by simp [g]
  have hgF : ∀ t : I, (t : ℝ) ≠ 0 → g t = F ((t : ℝ)⁻¹ - 1) := fun t ht => if_neg ht
  refine ⟨g, ?_, hg0, ?_⟩
  · refine continuous_iff_continuousAt.mpr fun t => ?_
    by_cases ht : (t : ℝ) = 0
    · have ht0 : t = 0 := Subtype.ext ht
      subst ht0
      show Tendsto g (𝓝 0) (𝓝 (g 0))
      rw [hg0]
      refine fun O hO => ?_
      obtain ⟨n₀, hn₀⟩ := hN O hO
      have hpos : (0 : ℝ) < ((n₀ : ℝ) + 1)⁻¹ := by positivity
      have : ∀ᶠ t : I in 𝓝 0, (t : ℝ) < ((n₀ : ℝ) + 1)⁻¹ :=
        continuous_subtype_val.continuousAt.eventually_lt_const (by simpa using hpos)
      refine mem_map.mpr ?_
      filter_upwards [this] with t ht
      by_cases ht0 : (t : ℝ) = 0
      · have e : g t = x := if_pos ht0
        rw [mem_preimage, e]
        exact mem_of_mem_nhds hO
      · have htp : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
        rw [mem_preimage, hgF t ht0]
        have hu : (n₀ : ℝ) ≤ (t : ℝ)⁻¹ - 1 := by
          have := (inv_lt_inv₀ (by positivity) htp).mpr ht
          rw [inv_inv] at this
          linarith
        exact hn₀ ⌊(t : ℝ)⁻¹ - 1⌋₊ (Nat.le_floor hu) (hpN _ _)
    · have hev : g =ᶠ[𝓝 t] fun t' : I => F ((t' : ℝ)⁻¹ - 1) := by
        have : ∀ᶠ t' : I in 𝓝 t, (t' : ℝ) ≠ 0 :=
          continuous_subtype_val.continuousAt.eventually_ne ht
        filter_upwards [this] with t' ht' using hgF t' ht'
      refine ContinuousAt.congr ?_ hev.symm
      refine hFc.continuousAt.comp ?_
      exact (ContinuousAt.inv₀ continuous_subtype_val.continuousAt ht).sub continuousAt_const
  · intro t ht
    have ht' : (t : ℝ) ≠ 0 := fun h => ht.ne' (Subtype.ext h)
    exact ⟨_, _, hgF t ht'⟩
theorem exists_path_into_disc {Q : Set S} (hQ : IsClosedDisc Q) {x : S} (hx : x ∈ discBd Q)
    {W : Set S} (hW : IsOpen W) (hxW : x ∈ W) :
    ∃ g : I → S, Continuous g ∧ Function.Injective g ∧ g 0 = x ∧
      ∀ t, 0 < t → g t ∈ W ∧ g t ∈ Q ∧ g t ∉ discBd Q := by
  obtain ⟨φ⟩ := hQ
  have hbd := disc_boundary Q φ
  rw [hbd] at hx
  obtain ⟨b, hb, rfl⟩ := hx
  have hbn : ‖(b : EuclideanPlane)‖ = 1 := by simpa [UnitCircle] using hb
  let pt : I → ClosedUnitDisc := fun s => ⟨(1 - (s : ℝ)) • (b : EuclideanPlane), by
    have : ‖(1 - (s : ℝ)) • (b : EuclideanPlane)‖ ≤ 1 := by
      rw [norm_smul, hbn, mul_one, Real.norm_of_nonneg (by linarith [s.2.2])]
      linarith [s.2.1]
    simpa [ClosedUnitDisc] using this⟩
  have hpt : Continuous pt := Continuous.subtype_mk (by fun_prop) _
  have hpt0 : pt 0 = b := Subtype.ext (by simp [pt])
  let m : I → S := fun s => (φ (pt s)).1
  have hm : Continuous m := continuous_subtype_val.comp (φ.continuous.comp hpt)
  have hmW : IsOpen (m ⁻¹' W) := hW.preimage hm
  have h0W : (0 : I) ∈ m ⁻¹' W := by
    show (φ (pt 0)).1 ∈ W
    rw [hpt0]
    exact hxW
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hmW 0 h0W
  let d : ℝ := min (δ / 2) 1
  have hd0 : 0 < d := lt_min (half_pos hδ) one_pos
  have hd1 : d ≤ 1 := min_le_right _ _
  let sc : I → I := fun t => ⟨d * t, mul_nonneg hd0.le t.2.1, by nlinarith [t.2.1, t.2.2]⟩
  have hsc : Continuous sc := Continuous.subtype_mk (by fun_prop) _
  refine ⟨m ∘ sc, hm.comp hsc, ?_, ?_, ?_⟩
  · intro s t h
    have h₁ : pt (sc s) = pt (sc t) := φ.injective (Subtype.ext h)
    have h₂ := congrArg Subtype.val h₁
    have hne : (b : EuclideanPlane) ≠ 0 := fun h0 => by simp [h0] at hbn
    have h₃ := smul_left_injective ℝ hne h₂
    exact Subtype.ext (mul_left_cancel₀ hd0.ne' (by linarith [h₃, show (sc s : ℝ) = d * s from rfl,
      show (sc t : ℝ) = d * t from rfl]))
  · show (φ (pt (sc 0))).1 = _
    have : sc 0 = 0 := Subtype.ext (by simp [sc])
    rw [this, hpt0]
  · intro t ht
    have ht' : (0 : ℝ) < t := ht
    have hs : (sc t : ℝ) = d * t := rfl
    have hs0 : 0 < (sc t : ℝ) := by rw [hs]; positivity
    refine ⟨hball ?_, (φ _).2, ?_⟩
    · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have : (sc t : ℝ) ≤ δ / 2 := by
        rw [hs]
        have h₁ : d ≤ δ / 2 := min_le_left _ _
        nlinarith [t.2.1, t.2.2]
      show |(sc t : ℝ) - ((0 : I) : ℝ)| < δ
      rw [Icc.coe_zero, sub_zero, abs_of_pos hs0]
      linarith
    · rw [hbd]
      rintro ⟨z, hz, hze⟩
      have hzp : z = pt (sc t) := φ.injective (Subtype.ext hze)
      have hzn : ‖(z : EuclideanPlane)‖ = 1 := by simpa [UnitCircle] using hz
      rw [hzp] at hzn
      have hle : (sc t : ℝ) ≤ 1 := (sc t).2.2
      have : ‖(1 - (sc t : ℝ)) • (b : EuclideanPlane)‖ = 1 - (sc t : ℝ) := by
        rw [norm_smul, hbn, mul_one, Real.norm_of_nonneg (by linarith)]
      have h₂ : ‖(pt (sc t) : EuclideanPlane)‖ = 1 - (sc t : ℝ) := this
      linarith
theorem exists_path_of_leaf (hS : IsClosedSurface S) (Γ : Drawing S) {e : Set S} (he : e ∈ Γ.E)
    {u v : S} (huv : u ≠ v) (hcap : closure e ∩ Γ.V = {u, v}) (hL : IsLineWithEnds (closure e) u v)
    (hleaf : ∀ f ∈ Γ.E, f ≠ e → v ∉ closure f) {p : Set S} (hp : p ∈ Γ.R)
    (hvp : v ∈ closure p) :
    ∃ g : I → S, Continuous g ∧ g 0 = v ∧ ∀ t, 0 < t → g t ∈ p := by
  classical
  have : T2Space S := hS.2.1
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  have hC : (𝓝 v).IsCountablyGenerated := by
    obtain ⟨V₀, hV₀, hvV₀, ⟨h⟩⟩ := hS.2.2 v
    let T : OpenUnitDisc → S := fun y => (h.symm y).1
    have hTe : IsOpenEmbedding T := hV₀.isOpenEmbedding_subtypeVal.comp h.symm.isOpenEmbedding
    have hTc : T (h ⟨v, hvV₀⟩) = v := by simp [T]
    rw [← hTc, ← hTe.map_nhds_eq]
    infer_instance
  obtain ⟨B, hB⟩ := (𝓝 v).exists_antitone_basis
  let Nb := {N : Set S // IsOpen N ∧ v ∈ N}
  have hstep : ∀ N : Nb, ∃ Z : Nb, ∀ x ∈ Z.1, x ∉ Γ.U → ∀ y ∈ Z.1, y ∉ Γ.U →
      ∃ A : Set S, IsPreconnected A ∧ Disjoint A Γ.U ∧ x ∈ A ∧ y ∈ A ∧ A ⊆ N.1 := fun N => by
    obtain ⟨Z, h₁, h₂, h₃⟩ := exists_leaf_nbhd hS Γ he huv hcap hL hleaf N.2.1 N.2.2
    exact ⟨⟨Z, h₁, h₂⟩, h₃⟩
  choose Z hZ using hstep
  let O : ℕ → Nb := fun n => Nat.rec ⟨univ, isOpen_univ, mem_univ _⟩
    (fun n N => ⟨(Z N).1 ∩ interior (B n) ∩ N.1, ((Z N).2.1.inter isOpen_interior).inter N.2.1,
      ⟨(Z N).2.2, mem_interior_iff_mem_nhds.mpr (hB.mem n)⟩, N.2.2⟩) n
  have hOs : ∀ n, (O (n + 1)).1 = (Z (O n)).1 ∩ interior (B n) ∩ (O n).1 := fun _ => rfl
  have hy : ∀ n, ∃ y, y ∈ (O (n + 1)).1 ∧ y ∈ p := fun n =>
    mem_closure_iff.mp hvp _ (O (n + 1)).2.1 (O (n + 1)).2.2
  choose y hyO hyp using hy
  have hyU : ∀ n, y n ∉ Γ.U := fun n => region_subset hp (hyp n)
  have hpath : ∀ n, ∃ P : Path (y n) (y (n + 1)), ∀ t, P t ∈ (O n).1 ∧ P t ∈ p := by
    intro n
    have h₁ : y n ∈ (Z (O n)).1 := by
      exact (show y n ∈ (Z (O n)).1 ∩ interior (B n) ∩ (O n).1 from hyO n).1.1
    have h₂ : y (n + 1) ∈ (Z (O n)).1 := by
      have h₃ : y (n + 1) ∈ (O (n + 1)).1 :=
        (show y (n + 1) ∈ (Z (O (n + 1))).1 ∩ interior (B (n + 1)) ∩ (O (n + 1)).1 from hyO (n + 1)).2
      exact (show y (n + 1) ∈ (Z (O n)).1 ∩ interior (B n) ∩ (O n).1 from h₃).1.1
    obtain ⟨A, hA, hAU, hyA, hyA', hAO⟩ := hZ (O n) _ h₁ (hyU n) _ h₂ (hyU (n + 1))
    have hE : IsOpen ((O n).1 \ Γ.U) := (O n).2.1.sdiff Γ.isClosed_U
    let E : Set S := connectedComponentIn ((O n).1 \ Γ.U) (y n)
    have hEo : IsOpen E := hE.connectedComponentIn
    have hEs : E ⊆ (O n).1 \ Γ.U := connectedComponentIn_subset _ _
    have hyAs : A ⊆ (O n).1 \ Γ.U := fun z hz => ⟨hAO hz, disjoint_left.mp hAU hz⟩
    have hyE : y n ∈ E := mem_connectedComponentIn (hyAs hyA)
    have hAE : A ⊆ E := hA.subset_connectedComponentIn hyA hyAs
    have hEp : IsPathConnected E := isPathConnected_of_isOpen hS hEo
      isPreconnected_connectedComponentIn ⟨_, hyE⟩
    have hEd : Disjoint E Γ.U := disjoint_left.mpr fun z hz => (hEs hz).2
    have hEr : E ⊆ p := subset_region hp isPreconnected_connectedComponentIn hEd hyE (hyp n)
    obtain ⟨P, hP⟩ := hEp.joinedIn _ hyE _ (hAE hyA')
    exact ⟨P, fun t => ⟨(hEs (hP t)).1, hEr (hP t)⟩⟩
  choose P hP using hpath
  have hN : ∀ O' ∈ 𝓝 v, ∃ n₀, ∀ n ≥ n₀, (O n).1 ⊆ O' := by
    intro O' hO'
    obtain ⟨m, -, hm⟩ := hB.1.mem_iff.mp hO'
    refine ⟨m + 1, fun n hn => ?_⟩
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    exact fun z hz => hm (hB.2 (show m ≤ n' by omega) (interior_subset
      (show z ∈ (Z (O n')).1 ∩ interior (B n') ∩ (O n').1 from hz).1.2))
  obtain ⟨g, hg, hg0, hgt⟩ := exists_path_of_steps P hN fun n t => (hP n t).1
  refine ⟨g, hg, hg0, fun t ht => ?_⟩
  obtain ⟨n, s, hs⟩ := hgt t ht
  rw [hs]
  exact (hP n s).2
theorem exists_access (hS : IsClosedSurface S) (Γ : Drawing S) {γ : Set S → I → S}
    (hγ : EdgePar Γ γ) {x : S} (hx : x ∈ Γ.V) (hne : (halfEdges Γ γ x).Nonempty) {p : Set S}
    (hp : p ∈ Γ.R) (hxp : x ∈ closure p) :
    ∃ g : I → S, Continuous g ∧ g 0 = x ∧ ∀ t, 0 < t → g t ∈ p := by
  classical
  have : T2Space S := hS.2.1
  by_cases h2 : 2 ≤ Nat.card (halfEdges Γ γ x)
  · obtain ⟨next, ρ, P, W, Q, τ, h⟩ := exists_sectors hS Γ hγ hx h2
    obtain ⟨k, rfl⟩ := IsCorners.all (IsSectors.corners h) p hp hxp
    obtain ⟨g, hg, -, hg0, hgt⟩ := exists_path_into_disc (IsSectors.disc h k) (IsSectors.bd h k)
      (IsSectors.isOpen h) (IsSectors.mem h)
    refine ⟨g, hg, hg0, fun t ht => IsSectors.sub h k (IsSectors.inside h k ?_)⟩
    obtain ⟨h₁, h₂, h₃⟩ := hgt t ht
    exact ⟨⟨h₁, h₂⟩, h₃⟩
  · have hfin := finite_halfEdges Γ γ x
    have : Fintype (halfEdges Γ γ x) := hfin.fintype
    obtain ⟨⟨e, b⟩, he, hb⟩ := hne
    dsimp only at he hb
    have hsingle : ∀ y ∈ halfEdges Γ γ x, y = (e, b) := by
      intro y hy
      by_contra hne'
      apply h2
      have hc : 1 < (halfEdges Γ γ x).ncard := (one_lt_ncard hfin).mpr
        ⟨y, hy, (e, b), ⟨he, hb⟩, hne'⟩
      exact hc
    have hother : γ e (endOf (!b)) ≠ x := by
      intro h'
      have := hsingle (e, !b) ⟨he, h'⟩
      simp at this
    have hxcl : x ∈ closure e := hb ▸ end_mem_closure hγ he b
    have hoV := end_mem_V hγ he (!b)
    have hocl := end_mem_closure hγ he (!b)
    have hleaf : ∀ f ∈ Γ.E, f ≠ e → x ∉ closure f := by
      intro f hf hfe hxf
      obtain ⟨c, hc⟩ := exists_end_eq hγ hf hx hxf
      have := hsingle (f, c) ⟨hf, hc⟩
      exact hfe (congrArg Prod.fst this)
    rcases Γ.edge_cond e he with ⟨u, v, huv, hcap, hL⟩ | ⟨u, hcap, -⟩
    · have hxm : x ∈ ({u, v} : Set S) := by
        rw [← hcap]
        exact ⟨hxcl, hx⟩
      rcases hxm with rfl | hxv
      · rw [pair_comm] at hcap
        exact exists_path_of_leaf hS Γ he huv.symm hcap (IsLineWithEnds.symm hL) hleaf hp hxp
      · obtain rfl : x = v := hxv
        exact exists_path_of_leaf hS Γ he huv hcap hL hleaf hp hxp
    · have h₁ : x ∈ ({u} : Set S) := by
        rw [← hcap]
        exact ⟨hxcl, hx⟩
      have h₂ : γ e (endOf (!b)) ∈ ({u} : Set S) := by
        rw [← hcap]
        exact ⟨hocl, hoV⟩
      exact absurd (h₂.trans h₁.symm) hother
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
theorem exists_chord [T2Space S] {p : Set S} (hp : IsPathConnected p) {x c : S} (hxc : x ≠ c)
    (hxp : x ∉ p) {g₁ g₂ : I → S} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (h₁0 : g₁ 0 = x) (h₂0 : g₂ 0 = c) (h₁ : ∀ t, 0 < t → g₁ t ∈ p) (h₂ : ∀ t, 0 < t → g₂ t ∈ p) :
    ∃ e : I → S, Continuous e ∧ Function.Injective e ∧ e 0 = x ∧ e 1 = c ∧
      (∀ t, t ≠ 0 → t ≠ 1 → e t ∈ p) ∧
      ∃ O, IsOpen O ∧ x ∈ O ∧ ∀ t, e t ∈ O → e t ∈ range g₁ := by
  have h₁1 : g₁ 1 ∈ p := h₁ 1 one_pos
  have h₂1 : g₂ 1 ∈ p := h₂ 1 one_pos
  let a : Path x (g₁ 1) := ⟨⟨g₁, hg₁⟩, h₁0, rfl⟩
  let b : Path c (g₂ 1) := ⟨⟨g₂, hg₂⟩, h₂0, rfl⟩
  obtain ⟨m, hm⟩ := hp.joinedIn _ h₁1 _ h₂1
  let ℓ : Path x c := (a.trans m).trans b.symm
  have hr : range ℓ = range g₁ ∪ range m ∪ range g₂ := by
    simp only [ℓ, Path.trans_range, Path.symm_range]
    rfl
  obtain ⟨e, he, hi, he0, he1, hsub⟩ := exists_arc_of_path (γ := ℓ) ℓ.continuous (by simpa using hxc)
  have he0' : e 0 = x := by simpa using he0
  have he1' : e 1 = c := by simpa using he1
  have hsub' : ∀ t, e t ∈ range g₁ ∪ range m ∪ range g₂ := fun t => hr ▸ hsub ⟨t, rfl⟩
  have hgood : ∀ {g : I → S} {z : S}, (g 0 = z) → (∀ t, 0 < t → g t ∈ p) → ∀ y ∈ range g, y ≠ z →
      y ∈ p := by
    rintro g z h0 h _ ⟨t, rfl⟩ hy
    by_cases ht : t = 0
    · exact absurd (ht ▸ h0) hy
    · exact h t (unitInterval.pos_iff_ne_zero.mpr ht)
  refine ⟨e, he, hi, he0', he1', ?_, ?_⟩
  · intro t ht0 ht1
    have hne0 : e t ≠ x := fun h => ht0 (hi (h.trans he0'.symm))
    have hne1 : e t ≠ c := fun h => ht1 (hi (h.trans he1'.symm))
    rcases hsub' t with (h' | h') | h'
    · exact hgood h₁0 h₁ _ h' hne0
    · obtain ⟨s, hs⟩ := h'
      exact hs ▸ hm s
    · exact hgood h₂0 h₂ _ h' hne1
  · let B : Set S := range m ∪ range g₂
    have hB : IsClosed B := ((isCompact_range m.continuous).union (isCompact_range hg₂)).isClosed
    refine ⟨Bᶜ, hB.isOpen_compl, ?_, fun t ht => ?_⟩
    · rintro (⟨s, hs⟩ | ⟨s, hs⟩)
      · exact hxp (hs ▸ hm s)
      · by_cases h0 : s = 0
        · exact hxc ((h0 ▸ hs).symm.trans h₂0)
        · exact hxp (hs ▸ h₂ s (unitInterval.pos_iff_ne_zero.mpr h0))
    · rcases hsub' t with (h' | h') | h'
      · exact h'
      · exact absurd (Or.inl h') ht
      · exact absurd (Or.inr h') ht
theorem exists_chord_to_point [T2Space S] {p : Set S} (hp : IsPathConnected p) {x c : S}
    (hxp : x ∉ p) (hcp : c ∈ p) {g₁ : I → S} (hg₁ : Continuous g₁) (h₁0 : g₁ 0 = x)
    (h₁ : ∀ t, 0 < t → g₁ t ∈ p) :
    ∃ e : I → S, Continuous e ∧ Function.Injective e ∧ e 0 = x ∧ e 1 = c ∧ (∀ t, t ≠ 0 → e t ∈ p) ∧
      ∃ O, IsOpen O ∧ x ∈ O ∧ ∀ t, e t ∈ O → e t ∈ range g₁ := by
  have h₁1 : g₁ 1 ∈ p := h₁ 1 one_pos
  have hxc : x ≠ c := fun h => hxp (h ▸ hcp)
  let a : Path x (g₁ 1) := ⟨⟨g₁, hg₁⟩, h₁0, rfl⟩
  obtain ⟨m, hm⟩ := hp.joinedIn _ h₁1 _ hcp
  let ℓ : Path x c := a.trans m
  have hr : range ℓ = range g₁ ∪ range m := by
    simp only [ℓ, Path.trans_range]
    rfl
  obtain ⟨e, he, hi, he0, he1, hsub⟩ := exists_arc_of_path (γ := ℓ) ℓ.continuous (by simpa using hxc)
  have he0' : e 0 = x := by simpa using he0
  have he1' : e 1 = c := by simpa using he1
  have hsub' : ∀ t, e t ∈ range g₁ ∪ range m := fun t => hr ▸ hsub ⟨t, rfl⟩
  refine ⟨e, he, hi, he0', he1', fun t ht => ?_, (range m)ᶜ,
    (isCompact_range m.continuous).isClosed.isOpen_compl, ?_, fun t ht => ?_⟩
  · have hne0 : e t ≠ x := fun h => ht (hi (h.trans he0'.symm))
    rcases hsub' t with ⟨s, hs⟩ | ⟨s, hs⟩
    · by_cases h0 : s = 0
      · exact absurd (hs.symm.trans (h0 ▸ h₁0)) hne0
      · exact hs ▸ h₁ s (unitInterval.pos_iff_ne_zero.mpr h0)
    · exact hs ▸ hm s
  · rintro ⟨s, hs⟩
    exact hxp (hs ▸ hm s)
  · exact (hsub' t).resolve_right ht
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
def RadMax (Γ : PaintingOrDrawing S) (Γ' : Drawing S) : Prop :=
  ∀ Γ'' : Drawing S, Γ.IsPreRadialDrawing Γ'' → Γ'.IsSubdrawing Γ'' → Γ''.IsSubdrawing Γ'
theorem exists_parallel_spoke {Γ : PaintingOrDrawing S} {Γ' : Drawing S}
    (hpre : Γ.IsPreRadialDrawing Γ') (hmax : RadMax Γ Γ')
    {r : Set S} (hr : r ∈ Γ.R) (hcr : c ∈ r) (hc : c ∈ Γ'.V) (hx : x ∈ Γ.V)
    (hK : IsLineWithEnds K c x) (hcx : c ≠ x) (hKr : K \ {c, x} ⊆ r)
    (hKU : Disjoint (K \ {c, x}) Γ'.U) (hrU : Disjoint r Γ.U)
    (hrr : ∀ {r₁ r₂ : Set S}, r₁ ∈ Γ.R → r₂ ∈ Γ.R → ∀ {y : S}, y ∈ r₁ → y ∈ r₂ → r₁ = r₂) :
    ∃ h ∈ Γ'.E, closure h ∩ Γ'.V = {x, c} ∧ ∃ Δ : Set S, IsClosedDisc Δ ∧ Δ ⊆ r ∪ {x} ∧
      subBd Δ = closure h ∪ K := by
  classical
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hpre
  have hxV : x ∈ Γ'.V := h₂ hx
  have hVsub : (lineDrawing hK hcx).V ⊆ Γ'.V := by
    rintro y (rfl | rfl)
    · exact hc
    · exact hxV
  have hmeet : Γ'.U ∩ (lineDrawing hK hcx).U ⊆ Γ'.V ∩ (lineDrawing hK hcx).V := by
    rintro y ⟨hy, hyK⟩
    have : y ∈ ({c, x} : Set S) := by
      by_contra hn
      exact disjoint_left.mp hKU ⟨hyK, hn⟩ hy
    exact ⟨hVsub this, this⟩
  let G : Drawing S := Γ'.glue (lineDrawing hK hcx) hmeet
  have hGV : G.V = Γ'.V := union_eq_left.mpr hVsub
  have hGE : G.E = Γ'.E ∪ {K \ {c, x}} := by
    show (Γ'.glue (lineDrawing hK hcx) hmeet).E = _
    rw [Drawing.glue_E, lineDrawing_E]
  have hKcl : closure (K \ {c, x}) = K := closure_sdiff_pair hK
  have hKV : K ∩ Γ'.V = {x, c} := by
    apply subset_antisymm
    · rintro y ⟨hyK, hyV⟩
      by_contra hn
      have hn' : y ∉ ({c, x} : Set S) := fun h => hn (by rw [pair_comm]; exact h)
      exact disjoint_left.mp hKU ⟨hyK, hn'⟩ (Γ'.V_subset_U hyV)
    · have hend : ({c, x} : Set S) ⊆ K := (lineDrawing hK hcx).V_subset_U
      rintro y (rfl | rfl)
      · exact ⟨hend (Or.inr rfl), hxV⟩
      · exact ⟨hend (Or.inl rfl), hc⟩
  have hVU : Γ.V ⊆ Γ.U := by
    rw [← h₁]
    exact inter_subset_left
  have hcnV : c ∉ Γ.V := fun h => disjoint_left.mp hrU hcr (hVU h)
  by_contra hno
  have hiv : ∀ e ∈ G.E, ∀ f ∈ G.E, e ≠ f → ∀ v ∈ Γ.V, ∀ r' ∈ Γ.R, ∀ w ∈ r' ∩ G.V,
      closure e ∩ G.V = {v, w} → closure f ∩ G.V = {v, w} →
      ¬ ∃ Δ : Set S, IsClosedDisc Δ ∧ Δ ⊆ r' ∪ {v} ∧ subBd Δ = closure e ∪ closure f := by
    have key : ∀ f ∈ Γ'.E, ∀ v ∈ Γ.V, ∀ r' ∈ Γ.R, ∀ w ∈ r' ∩ Γ'.V,
        K ∩ Γ'.V = {v, w} → closure f ∩ Γ'.V = {v, w} →
        ¬ ∃ Δ : Set S, IsClosedDisc Δ ∧ Δ ⊆ r' ∪ {v} ∧ subBd Δ = closure f ∪ K := by
      intro f hf v hv r' hr' w hw hKe hfe hΔ
      have hmx : x ∈ ({v, w} : Set S) := hKe ▸ (show x ∈ K ∩ Γ'.V by rw [hKV]; simp)
      have hmc : c ∈ ({v, w} : Set S) := hKe ▸ (show c ∈ K ∩ Γ'.V by rw [hKV]; simp)
      have hvc : c ≠ v := fun h => hcnV (h ▸ hv)
      have hcw : c = w := hmc.resolve_left hvc
      subst hcw
      have hr'r : r' = r := hrr hr' hr hw.1 hcr
      have hxv : x = v := by
        rcases hmx with h | h
        · exact h
        · exact absurd h.symm hcx
      subst hxv
      subst hr'r
      obtain ⟨Δ, hd, hsubΔ, hb⟩ := hΔ
      exact hno ⟨f, hf, hfe, Δ, hd, hsubΔ, hb⟩
    rw [hGE, hGV]
    rintro e (he | rfl) f (hf | rfl) hef v hv r' hr' w hw hee hfe hΔ
    · exact h₆ e he f hf hef v hv r' hr' w hw hee hfe hΔ
    · rw [hKcl] at hfe hΔ
      exact key e he v hv r' hr' w hw hfe hee hΔ
    · rw [hKcl] at hee hΔ
      obtain ⟨Δ, a, b, c'⟩ := hΔ
      exact key f hf v hv r' hr' w hw hee hfe ⟨Δ, a, b, by rw [c', union_comm]⟩
    · exact hef rfl
  have hpre' : Γ.IsPreRadialDrawing G := by
    refine ⟨?_, ?_, ?_, ?_, ?_, hiv⟩
    · apply subset_antisymm
      · rintro y ⟨hyU, hyG | hyK⟩
        · rw [← h₁]
          exact ⟨hyU, hyG⟩
        · by_cases hym : y ∈ ({c, x} : Set S)
          · rcases hym with rfl | rfl
            · exact (disjoint_left.mp hrU hcr hyU).elim
            · exact hx
          · exact (disjoint_left.mp hrU (hKr ⟨hyK, hym⟩) hyU).elim
      · intro y hy
        rw [← h₁] at hy
        exact ⟨hy.1, Or.inl hy.2⟩
    · rw [hGV]
      exact h₂
    · rw [hGV]
      exact h₃
    · rw [hGV]
      exact h₄
    · intro e he
      rw [hGE] at he
      rw [hGV]
      rcases he with he | rfl
      · exact h₅ e he
      · exact ⟨x, hx, c, ⟨hc, hcnV⟩, by rw [hKcl]; exact hKV⟩
  have hsub : Γ'.IsSubdrawing G := ⟨by rw [hGV], by rw [hGE]; exact subset_union_left⟩
  have hback := hmax G hpre' hsub
  have hmem : K \ {c, x} ∈ Γ'.E := hback.2 (by rw [hGE]; exact Or.inr rfl)
  obtain ⟨y, hy⟩ := (isPathConnected_sdiff_pair hK).nonempty
  exact disjoint_left.mp hKU hy (Γ'.closure_subset_U hmem (subset_closure hy))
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
theorem edge_disjoint (he : e ∈ Γ.E) : Disjoint e Γ'.U := by
  refine disjoint_left.mpr fun x hx hx' => ?_
  have : x ∈ Γ.V := radial_inter hrad ▸ ⟨Γ.closure_subset_U he (subset_closure hx), hx'⟩
  exact edge_notMem_V he hx this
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
theorem exists_edge_at [T2Space S] [ConnectedSpace S] (hS : IsClosedSurface S) (hE : Γ.E.Nonempty)
    {x : S} (hx : x ∈ Γ.V) : ∃ e ∈ Γ.E, x ∈ closure e := by
  classical
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  by_contra hno
  push Not at hno
  let Bad : Set S := (Γ.V \ {x}) ∪ ⋃ e ∈ Γ.E, closure e
  have hBad : IsClosed Bad := (Γ.finite_V.subset sdiff_subset).isClosed.union
    (Γ.finite_edges.isClosed_biUnion fun _ _ => isClosed_closure)
  have hxBad : x ∉ Bad := by
    rintro (h | h)
    · exact h.2 rfl
    · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp h
      exact hno e he hxe
  obtain ⟨D, D', hD, hD', hxD', hD'D, hDO, hbdD⟩ :=
    exists_closedDisc_nbhd hS hBad.isOpen_compl hxBad
  have hbdU : Disjoint (discBd D) Γ.U := by
    refine disjoint_left.mpr fun y hy hyU => ?_
    have hyD : y ∈ D := discBd_subset D hy
    have hyx : y ≠ x := fun h => (hbdD ▸ hy).2 (h ▸ hxD')
    rw [Γ.U_eq] at hyU
    refine hDO hyD ?_
    rcases hyU with hyV | hyE
    · exact Or.inl ⟨hyV, hyx⟩
    · exact Or.inr hyE
  have hF := hD.isOArc_discBd
  have hbdne : (discBd D).Nonempty := by
    obtain ⟨φ⟩ := hF
    exact ⟨_, (φ 1).2⟩
  have hbdconn : IsPreconnected (discBd D) := by
    obtain ⟨φ⟩ := hF
    have : discBd D = range fun z => (φ z).1 := by
      ext y
      exact ⟨fun hy => ⟨φ.symm ⟨y, hy⟩, by simp⟩, by rintro ⟨z, rfl⟩; exact (φ z).2⟩
    rw [this]
    exact isPreconnected_range (by fun_prop)
  obtain ⟨y, hy⟩ := hbdne
  obtain ⟨r, hr, hyr⟩ := exists_region_of_notMem (disjoint_left.mp hbdU hy)
  have hsub : discBd D ⊆ r := subset_region hr hbdconn hbdU hy hyr
  obtain ⟨Δ, hΔr, hΔ, hb⟩ := exists_disc_in_openDisc (hrad.1.2 r hr) hF hsub
  have hxΔ : x ∉ Δ := fun h => region_subset hr (hΔr h) (Γ.V_subset_U hx)
  have hcov := cover_of_discBd_eq hS hD hΔ hb.symm fun h => hxΔ (h ▸ hD'D hxD')
  obtain ⟨e, he⟩ := hE
  obtain ⟨z, hz⟩ := he.1
  have hzU : z ∈ Γ.U := Γ.closure_subset_U he (subset_closure hz)
  rcases (hcov ▸ mem_univ z : z ∈ D ∪ Δ) with h | h
  · exact hDO h (Or.inr (mem_iUnion₂.mpr ⟨e, he, subset_closure hz⟩))
  · exact region_subset hr (hΔr h) hzU
variable [T2Space S]
omit [T2Space S] in
theorem exists_region_of_sub {p : Set S} (hp : p ∈ (radialUnion hrad).R) :
    ∃ r ∈ Γ.R, p ⊆ r := by
  obtain ⟨y, hy⟩ := region_nonempty hp
  have hyU : y ∉ Γ.U := fun h => region_subset hp hy (Or.inl h)
  obtain ⟨r, hr, hyr⟩ := exists_region_of_notMem hyU
  refine ⟨r, hr, subset_region hr (region_isPreconnected hp) ?_ hy hyr⟩
  exact disjoint_left.mpr fun z hz h => region_subset hp hz (Or.inl h)
theorem exists_sub_closure [ConnectedSpace S] (hS : IsClosedSurface S) {r : Set S} (hr : r ∈ Γ.R)
    {x : S} (hx : x ∈ closure r) :
    ∃ p ∈ (radialUnion hrad).R, p ⊆ r ∧ x ∈ closure p := by
  classical
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  have hfin := finite_R hS (radialUnion hrad)
  by_contra hno
  push Not at hno
  let Y : Set S := ⋃ p ∈ {p ∈ (radialUnion hrad).R | p ⊆ r}, closure p
  have hY : IsClosed Y := (hfin.subset fun _ h => h.1).isClosed_biUnion fun _ _ => isClosed_closure
  have hxY : x ∉ Y := by
    intro h
    obtain ⟨p, ⟨hp, hpr⟩, hxp⟩ := mem_iUnion₂.mp h
    exact hno p hp hpr hxp
  obtain ⟨y, hyW, hyr⟩ := mem_closure_iff.mp hx _ hY.isOpen_compl hxY
  obtain ⟨z, ⟨hzW, hzr⟩, hzU⟩ := exists_notMem_U (Γ := radialUnion hrad) hS
    (hY.isOpen_compl.inter (region_isOpen hr)) ⟨y, hyW, hyr⟩
  obtain ⟨p, hp, hzp⟩ := exists_region_of_notMem hzU
  have hpr : p ⊆ r := by
    refine subset_region hr (region_isPreconnected hp) ?_ hzp hzr
    exact disjoint_left.mpr fun w hw h => region_subset hp hw (Or.inl h)
  exact hzW (mem_iUnion₂.mpr ⟨p, ⟨hp, hpr⟩, subset_closure hzp⟩)
omit [T2Space S] in
theorem hub_mem_closure [ConnectedSpace S] (hS : IsClosedSurface S) {r p : Set S} (hr : r ∈ Γ.R)
    (hp : p ∈ (radialUnion hrad).R) (hpr : p ⊆ r) {c : S} (hc : c ∈ r) (hcV : c ∈ Γ'.V) :
    c ∈ closure p := by
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  have hpo : IsOpen p := region_isOpen hp
  have hcH : c ∈ (radialUnion hrad).U := Or.inr (Γ'.V_subset_U hcV)
  have hcp : c ∉ p := fun h => region_subset hp h hcH
  obtain ⟨q, hqr, hqcl, hqp⟩ : ∃ q ∈ r, q ∈ closure p ∧ q ∉ p := by
    by_contra hno
    push Not at hno
    have hclopen : r ⊆ p ∪ (closure p)ᶜ := fun y hy => by
      by_cases h : y ∈ closure p
      · exact Or.inl (hno y hy h)
      · exact Or.inr h
    obtain ⟨y, hy⟩ := region_nonempty hp
    have := (region_isPreconnected hr).subset_left_of_subset_union hpo isClosed_closure.isOpen_compl
      (disjoint_compl_right_iff_subset.mpr subset_closure) hclopen ⟨y, hpr hy, hy⟩
    exact hcp (this hc)
  have hqU : q ∈ (radialUnion hrad).U := by
    by_contra hqn
    obtain ⟨p', hp', hqp'⟩ := exists_region_of_notMem hqn
    obtain ⟨z, hz', hz⟩ := mem_closure_iff.mp hqcl p' (region_isOpen hp') hqp'
    exact hqp (region_eq_of_mem hp' hp hz' hz ▸ hqp')
  rcases hqU with hq | hq
  · exact (region_subset hr hqr hq).elim
  rw [Γ'.U_eq] at hq
  rcases hq with hqV | hqE
  · rw [← hub_unique hrad hr hc hcV hqr hqV]
    exact hqcl
  by_cases hqV : q ∈ Γ'.V
  · rw [← hub_unique hrad hr hc hcV hqr hqV]
    exact hqcl
  obtain ⟨e, he, hqe'⟩ := mem_iUnion₂.mp hqE
  have hqe : q ∈ e := Γ'.closure_diff_V he ▸ ⟨hqe', hqV⟩
  have heH : e ∈ (radialUnion hrad).E := by
    rw [radialUnion_E]
    exact Or.inr he
  have hsub := edge_subset_closure_of_incident hS heH hp ⟨q, hqe, hqcl⟩
  obtain ⟨v, hv, r', hr', w, hwr, hwV, hcap, hsubr⟩ := spoke_ends hrad hS he
  have hr'r : r' = r := region_eq_of_mem hr' hr (hsubr hqe) hqr
  subst hr'r
  have hwe : w ∈ closure e := by
    have : w ∈ closure e ∩ Γ'.V := by rw [hcap]; simp
    exact this.1
  rw [← hub_unique hrad hr hc hcV hwr hwV]
  exact closure_minimal hsub isClosed_closure hwe
theorem parallel_of_line (hmax : RadMax (PaintingOrDrawing.drawing Γ) Γ') [ConnectedSpace S]
    (hS : IsClosedSurface S) {r K : Set S} (hr : r ∈ Γ.R)
    {c x : S} (hc : c ∈ r) (hcV : c ∈ Γ'.V) (hx : x ∈ Γ.V) (hK : IsLineWithEnds K c x) (hcx : c ≠ x)
    (hKr : K \ {c, x} ⊆ r) (hKU : Disjoint (K \ {c, x}) Γ'.U) :
    ∃ h ∈ Γ'.E, closure h ∩ Γ'.V = {x, c} ∧ ∃ Δ : Set S, IsClosedDisc Δ ∧ Δ ⊆ r ∪ {x} ∧
      subBd Δ = closure h ∪ K := by
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  refine exists_parallel_spoke (Γ := PaintingOrDrawing.drawing Γ) hrad.2 hmax hr hc hcV hx hK hcx hKr hKU
    (disjoint_left.mpr fun y hy => region_subset hr hy) ?_
  intro r₁ r₂ h₁ h₂ y hy hy'
  exact region_eq_of_mem h₁ h₂ hy hy'
theorem exists_spoke_at (hmax : RadMax (PaintingOrDrawing.drawing Γ) Γ') [ConnectedSpace S]
    (hS : IsClosedSurface S) (hE : Γ.E.Nonempty) {r : Set S}
    (hr : r ∈ Γ.R) {c x : S} (hc : c ∈ r) (hcV : c ∈ Γ'.V) (hx : x ∈ Γ.V) (hxr : x ∈ closure r) :
    ∃ h ∈ Γ'.E, closure h ∩ Γ'.V = {x, c} := by
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  have hne : Nonempty S := ⟨c⟩
  have hxU : x ∉ r := fun h => region_subset hr h (Γ.V_subset_U hx)
  have hcx : c ≠ x := fun h => hxU (h ▸ hc)
  have hcxU : x ≠ c := hcx.symm
  obtain ⟨e₀, he₀, hxe₀⟩ := exists_edge_at hrad hS hE hx
  obtain ⟨γ, hγ⟩ := exists_edgePar (radialUnion hrad)
  have he₀H : e₀ ∈ (radialUnion hrad).E := by
    rw [radialUnion_E]
    exact Or.inl he₀
  have hxH : x ∈ (radialUnion hrad).V := by
    rw [radialUnion_V]
    exact radial_V hrad hx
  have hcH : c ∈ (radialUnion hrad).V := by
    rw [radialUnion_V]
    exact hcV
  obtain ⟨b, hb⟩ := exists_end_eq hγ he₀H hxH hxe₀
  have hhalf : (halfEdges (radialUnion hrad) γ x).Nonempty := ⟨(e₀, b), he₀H, hb⟩
  have hrpath : IsPathConnected r :=
    isPathConnected_of_isOpen hS (region_isOpen hr) (region_isPreconnected hr) ⟨c, hc⟩
  by_cases hchalf : (halfEdges (radialUnion hrad) γ c).Nonempty
  · obtain ⟨p, hp, hpr, hxp⟩ := exists_sub_closure hrad hS hr hxr
    have hcp := hub_mem_closure hrad hS hr hp hpr hc hcV
    obtain ⟨g₁, hg₁, h₁0, h₁⟩ := exists_access hS _ hγ hxH hhalf hp hxp
    obtain ⟨g₂, hg₂, h₂0, h₂⟩ := exists_access hS _ hγ hcH hchalf hp hcp
    obtain ⟨y, hy⟩ := region_nonempty hp
    have hppath : IsPathConnected p :=
      isPathConnected_of_isOpen hS (region_isOpen hp) (region_isPreconnected hp) ⟨y, hy⟩
    obtain ⟨u, hu, hui, hu0, hu1, hup, -⟩ :=
      exists_chord hppath hcxU (fun h => hxU (hpr h)) hg₁ hg₂ h₁0 h₂0 h₁ h₂
    have hline : IsLineWithEnds (range u) c x := by
      have := isLine_range hu hui
      rw [hu0, hu1] at this
      exact GraphMinor.GM11.IsLineWithEnds.symm this
    have hsubp : range u \ {c, x} ⊆ p := by
      rintro _ ⟨⟨t, rfl⟩, hn⟩
      exact hup t (fun h => hn (Or.inr (by rw [h, hu0]; rfl))) fun h => hn (Or.inl (by rw [h, hu1]))
    obtain ⟨h, hh, hcap, -⟩ := parallel_of_line hrad hmax hS hr hc hcV hx hline hcx (hsubp.trans hpr)
      (disjoint_left.mpr fun z hz hzU => region_subset hp (hsubp hz) (Or.inr hzU))
    exact ⟨h, hh, hcap⟩
  · 
    have hrU : ∀ y ∈ r, y ∈ Γ'.U → y = c := by
      intro y hy hyU
      by_cases hyV : y ∈ Γ'.V
      · exact hub_unique hrad hr hc hcV hy hyV
      rw [Γ'.U_eq] at hyU
      rcases hyU with h | hyE
      · exact (hyV h).elim
      obtain ⟨g, hg, hyg'⟩ := mem_iUnion₂.mp hyE
      have hyg : y ∈ g := Γ'.closure_diff_V hg ▸ ⟨hyg', hyV⟩
      obtain ⟨v, -, r', hr', w, hwr, hwV, hcap, hsubr⟩ := spoke_ends hrad hS hg
      have hr'r : r' = r := region_eq_of_mem hr' hr (hsubr hyg) hy
      subst hr'r
      have hwc : w = c := hub_unique hrad hr hc hcV hwr hwV
      have hcg : c ∈ closure g := by
        have : w ∈ closure g ∩ Γ'.V := by rw [hcap]; simp
        exact hwc ▸ this.1
      have hgH : g ∈ (radialUnion hrad).E := by
        rw [radialUnion_E]
        exact Or.inr hg
      obtain ⟨b', hb'⟩ := exists_end_eq hγ hgH hcH hcg
      exact (hchalf ⟨(g, b'), hgH, hb'⟩).elim
    obtain ⟨γ₀, hγ₀⟩ := exists_edgePar Γ
    obtain ⟨b₀, hb₀⟩ := exists_end_eq hγ₀ he₀ hx hxe₀
    obtain ⟨g₁, hg₁, h₁0, h₁⟩ := exists_access hS Γ hγ₀ hx ⟨(e₀, b₀), he₀, hb₀⟩ hr hxr
    obtain ⟨u, hu, hui, hu0, hu1, hup, -⟩ := exists_chord_to_point hrpath hxU hc hg₁ h₁0 h₁
    have hline : IsLineWithEnds (range u) c x := by
      have := isLine_range hu hui
      rw [hu0, hu1] at this
      exact GraphMinor.GM11.IsLineWithEnds.symm this
    have hsubp : range u \ {c, x} ⊆ r := by
      rintro _ ⟨⟨t, rfl⟩, hn⟩
      exact hup t fun h => hn (Or.inr (by rw [h, hu0]; rfl))
    obtain ⟨h, hh, hcap, -⟩ := parallel_of_line hrad hmax hS hr hc hcV hx hline hcx hsubp
      (disjoint_left.mpr fun z hz hzU => hz.2 (Or.inl (hrU z (hsubp hz) hzU)))
    exact ⟨h, hh, hcap⟩
omit hrad [T2Space S] in
theorem exists_vertex_at_region [ConnectedSpace S] (hS : IsClosedSurface S) (hE : Γ.E.Nonempty)
    {r : Set S} (hr : r ∈ Γ.R) : ∃ x ∈ Γ.V, x ∈ closure r := by
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  have hT2 : T2Space S := hS.2.1
  obtain ⟨e, he⟩ := hE
  obtain ⟨z, hz⟩ := he.1
  have hzU : z ∈ Γ.U := Γ.closure_subset_U he (subset_closure hz)
  have hro := region_isOpen hr
  have hrne := region_nonempty hr
  obtain ⟨q, hq⟩ : (frontier r).Nonempty := by
    by_contra hn
    have hempty := not_nonempty_iff_eq_empty.mp hn
    have hcl : IsClopen r := isClopen_iff_frontier_eq_empty.mpr hempty
    have huniv := hcl.eq_univ hrne
    exact region_subset hr (huniv ▸ mem_univ z) hzU
  have hqcl : q ∈ closure r := frontier_subset_closure hq
  have hqr : q ∉ r := fun h => by
    rw [hro.frontier_eq] at hq
    exact hq.2 h
  have hqU : q ∈ Γ.U := by
    by_contra hqn
    obtain ⟨r', hr', hqr'⟩ := exists_region_of_notMem hqn
    obtain ⟨y, hy', hy⟩ := mem_closure_iff.mp hqcl r' (region_isOpen hr') hqr'
    exact hqr (region_eq_of_mem hr' hr hy' hy ▸ hqr')
  by_cases hqV : q ∈ Γ.V
  · exact ⟨q, hqV, hqcl⟩
  rw [Γ.U_eq] at hqU
  rcases hqU with h | hqE
  · exact (hqV h).elim
  obtain ⟨g, hg, hqg'⟩ := mem_iUnion₂.mp hqE
  have hqg : q ∈ g := Γ.closure_diff_V hg ▸ ⟨hqg', hqV⟩
  have hsub := edge_subset_closure_of_incident hS hg hr ⟨q, hqg, hqcl⟩
  have hne : Nonempty S := ⟨q⟩
  obtain ⟨γ, hγ⟩ := exists_edgePar Γ
  exact ⟨_, end_mem_V hγ hg false, closure_minimal hsub isClosed_closure (end_mem_closure hγ hg false)⟩
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval

variable {S : Type} [TopologicalSpace S]
theorem exists_pos_mem {g : I → S} (hg : Continuous g) {N : Set S} (hN : IsOpen N)
    (h0 : g 0 ∈ N) : ∃ t, 0 < t ∧ g t ∈ N := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hN.preimage hg) 0 h0
  let t : I := ⟨min (δ / 2) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have ht : (0 : ℝ) < t := lt_min (half_pos hδ) one_pos
  refine ⟨t, ht, hball ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
  show |(t : ℝ) - ((0 : I) : ℝ)| < δ
  rw [Icc.coe_zero, sub_zero, abs_of_pos ht]
  have : (t : ℝ) ≤ δ / 2 := min_le_left _ _
  linarith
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
theorem isLine_closure {Γ : Drawing S} {e : Set S} (he : e ∈ Γ.E) {x c : S} (hxc : x ≠ c)
    (hcap : closure e ∩ Γ.V = {x, c}) : IsLineWithEnds (closure e) x c := by
  rcases Γ.edge_cond e he with ⟨u, v, -, hc, hL⟩ | ⟨u, hc, -⟩
  · have hset : ({u, v} : Set S) = {x, c} := hc.symm.trans hcap
    have hx : x ∈ ({u, v} : Set S) := hset ▸ (Or.inl rfl)
    have hc' : c ∈ ({u, v} : Set S) := hset ▸ (Or.inr rfl)
    rcases hx with rfl | hx
    · rcases hc' with rfl | hc'
      · exact (hxc rfl).elim
      · obtain rfl : c = v := hc'
        exact hL
    · obtain rfl : x = v := hx
      rcases hc' with rfl | hc'
      · exact GraphMinor.GM11.IsLineWithEnds.symm hL
      · exact (hxc hc'.symm).elim
  · have hset : ({u} : Set S) = {x, c} := hc.symm.trans hcap
    have hx : x ∈ ({u} : Set S) := hset ▸ (Or.inl rfl)
    have hc' : c ∈ ({u} : Set S) := hset ▸ (Or.inr rfl)
    exact (hxc (hx.trans hc'.symm)).elim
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
theorem isOArc_spokes [T2Space S] {e f : Set S} (he : e ∈ Γ'.E) (hf : f ∈ Γ'.E) (hef : e ≠ f)
    {x c : S} (hxc : x ≠ c) (hce : closure e ∩ Γ'.V = {x, c}) (hcf : closure f ∩ Γ'.V = {x, c}) :
    IsOArc (closure e ∪ closure f) := by
  refine isOArc_union (isLine_closure he hxc hce) (isLine_closure hf hxc hcf) fun y hy => ?_
  rw [← hce]
  exact ⟨hy.1, closure_inter_subset_V he hf hef hy⟩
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
omit [ConnectedSpace S] in
theorem parallel_interior {r K Δ h : Set S} (hr : r ∈ Γ.R) {c x : S} (hc : c ∈ r) (hcV : c ∈ Γ'.V)
    (hx : x ∈ Γ.V) (hh : h ∈ Γ'.E) (hcap : closure h ∩ Γ'.V = {x, c})
    (hKU : Disjoint (K \ {c, x}) Γ'.U) (hΔ : IsClosedDisc Δ) (hsub : Δ ⊆ r ∪ {x})
    (hb : discBd Δ = closure h ∪ K) : Disjoint (Δ \ discBd Δ) (radialUnion hrad).U := by
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  have hxc : x ≠ c := fun h' => region_subset hr (h' ▸ hc) (Γ.V_subset_U hx)
  have hxb : x ∈ discBd Δ := by
    rw [hb]
    have : x ∈ closure h ∩ Γ'.V := by rw [hcap]; simp
    exact Or.inl this.1
  have hcb : c ∈ discBd Δ := by
    rw [hb]
    have : c ∈ closure h ∩ Γ'.V := by rw [hcap]; simp
    exact Or.inl this.1
  have hV : ∀ y ∈ Δ, y ∈ Γ'.V → y = x ∨ y = c := by
    intro y hy hyV
    rcases hsub hy with h' | h'
    · exact Or.inr (hub_unique hrad hr hc hcV h' hyV)
    · exact Or.inl h'
  refine disjoint_left.mpr ?_
  rintro y ⟨hyΔ, hyb⟩ (hyU | hyU)
  · rcases hsub hyΔ with h' | h'
    · exact region_subset hr h' hyU
    · exact hyb (h'.symm ▸ hxb)
  by_cases hyV : y ∈ Γ'.V
  · rcases hV y hyΔ hyV with rfl | rfl
    · exact hyb hxb
    · exact hyb hcb
  rw [Γ'.U_eq] at hyU
  rcases hyU with h' | hyE
  · exact hyV h'
  obtain ⟨g, hg, hyg'⟩ := mem_iUnion₂.mp hyE
  have hyg : y ∈ g := (Γ'.closure_diff_V hg).subset ⟨hyg', hyV⟩
  have hgh : g ≠ h := by
    rintro rfl
    exact hyb (hb ▸ Or.inl hyg')
  have hgb : Disjoint g (discBd Δ) := by
    refine disjoint_left.mpr fun z hz hzb => ?_
    have hzV : z ∉ Γ'.V := edge_notMem_V hg hz
    rw [hb] at hzb
    rcases hzb with hzh | hzK
    · exact hgh (Γ'.edge_eq_of_mem hg hh hz ((Γ'.closure_diff_V hh).subset ⟨hzh, hzV⟩))
    · have hmem : z ∈ K \ {c, x} := ⟨hzK, fun h' => hzV (h'.elim (fun e => e ▸ hcV)
        fun e => e ▸ radial_V hrad hx)⟩
      exact disjoint_left.mp hKU hmem (Γ'.closure_subset_U hg (subset_closure hz))
  have hgconn : IsPreconnected g := hg.2.2.1.isConnected.isPreconnected
  rw [← IsClosedDisc.frontier_eq_discBd hS hΔ] at hgb
  have hgΔ : g ⊆ Δ := by
    rcases subset_or_disjoint_of_frontier hΔ.isClosed hgconn hgb with h' | h'
    · exact h'
    · exact (disjoint_left.mp h' hyg hyΔ).elim
  have hclΔ : closure g ⊆ Δ := closure_minimal hgΔ hΔ.isClosed
  obtain ⟨v, hv, r', hr', w, hwr, hwV, hcg, hgr⟩ := spoke_ends hrad hS hg
  have hvcl : v ∈ closure g ∩ Γ'.V := by rw [hcg]; simp
  have hwcl : w ∈ closure g ∩ Γ'.V := by rw [hcg]; simp
  have hvx : v = x := by
    rcases hV v (hclΔ hvcl.1) hvcl.2 with h' | h'
    · exact h'
    · exact (notMem_V_of_mem_region hr hc (h' ▸ hv)).elim
  have hwc : w = c := by
    rcases hV w (hclΔ hwcl.1) hwcl.2 with h' | h'
    · exact (notMem_V_of_mem_region hr' hwr (h' ▸ hx)).elim
    · exact h'
  subst hvx hwc
  have hJ := isOArc_spokes hg hh hgh hxc hcg hcap
  have hJsub : closure g ∪ closure h ⊆ Δ :=
    union_subset hclΔ (subset_union_left.trans (hb ▸ discBd_subset Δ))
  obtain ⟨Δ₂, ⟨hsubΔ, hd, hb₂, -⟩, -⟩ := disc_oArc Δ _ hΔ hJsub hJ
  exact no_bigon hrad hS hg hh hgh hx hr hc hcV hcg hcap hd (hsubΔ.trans hsub) hb₂
theorem exists_half_at_hub (hmax : RadMax (PaintingOrDrawing.drawing Γ) Γ') (hE : Γ.E.Nonempty) {γ : Set S → I → S}
    (hγ : EdgePar (radialUnion hrad) γ) {r : Set S} (hr : r ∈ Γ.R) {c : S} (hc : c ∈ r)
    (hcV : c ∈ Γ'.V) : (halfEdges (radialUnion hrad) γ c).Nonempty := by
  obtain ⟨x, hx, hxr⟩ := exists_vertex_at_region hS hE hr
  obtain ⟨h, hh, hcap⟩ := exists_spoke_at hrad hmax hS hE hr hc hcV hx hxr
  have hhH : h ∈ (radialUnion hrad).E := by
    rw [radialUnion_E]
    exact Or.inr hh
  have hcl : c ∈ closure h ∩ Γ'.V := by rw [hcap]; simp
  obtain ⟨b, hb⟩ := exists_end_eq hγ hhH (by rw [radialUnion_V]; exact hcV) hcl.1
  exact ⟨(h, b), hhH, hb⟩
theorem corner_has_spoke (hmax : RadMax (PaintingOrDrawing.drawing Γ) Γ') (hE : Γ.E.Nonempty) {γ : Set S → I → S}
    (hγ : EdgePar (radialUnion hrad) γ) {x : S} (hx : x ∈ Γ.V)
    {next : halfEdges (radialUnion hrad) γ x → halfEdges (radialUnion hrad) γ x}
    {ρ P Q : halfEdges (radialUnion hrad) γ x → Set S} {W : Set S}
    {τ : halfEdges (radialUnion hrad) γ x → I}
    (hsec : IsSectors (radialUnion hrad) γ x next ρ P W Q τ) (k : halfEdges (radialUnion hrad) γ x) :
    k.1.1 ∈ Γ'.E ∨ (next k).1.1 ∈ Γ'.E := by
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  have hpR : ρ k ∈ (radialUnion hrad).R := IsCorners.region (IsSectors.corners hsec) k
  obtain ⟨r, hr, hpr⟩ := exists_region_of_sub hrad hpR
  have hxH : x ∈ (radialUnion hrad).V := by
    rw [radialUnion_V]
    exact radial_V hrad hx
  obtain ⟨c, ⟨hc, hcV⟩, -⟩ := hrad.2.2.2.1 r hr
  have hcH : c ∈ (radialUnion hrad).V := by
    rw [radialUnion_V]
    exact hcV
  have hxU : x ∉ r := fun h => region_subset hr h (Γ.V_subset_U hx)
  have hcx : c ≠ x := fun h => hxU (h ▸ hc)
  have hcp := hub_mem_closure hrad hS hr hpR hpr hc hcV
  obtain ⟨g₁, hg₁, -, h₁0, h₁⟩ := exists_path_into_disc (IsSectors.disc hsec k) (IsSectors.bd hsec k)
    (IsSectors.isOpen hsec) (IsSectors.mem hsec)
  have hg₁p : ∀ t, 0 < t → g₁ t ∈ ρ k := fun t ht => by
    obtain ⟨a, b, d⟩ := h₁ t ht
    exact IsSectors.sub hsec k (IsSectors.inside hsec k ⟨⟨a, b⟩, d⟩)
  obtain ⟨g₂, hg₂, h₂0, h₂⟩ := exists_access hS _ hγ hcH (exists_half_at_hub hrad hS hmax hE hγ hr hc hcV)
    hpR hcp
  obtain ⟨y₀, hy₀⟩ := region_nonempty hpR
  have hppath : IsPathConnected (ρ k) :=
    isPathConnected_of_isOpen hS (region_isOpen hpR) (region_isPreconnected hpR) ⟨y₀, hy₀⟩
  obtain ⟨u, hu, hui, hu0, hu1, hup, O, hO, hxO, hOr⟩ :=
    exists_chord hppath hcx.symm (fun h => hxU (hpr h)) hg₁ hg₂ h₁0 h₂0 hg₁p h₂
  have hline : IsLineWithEnds (range u) c x := by
    have := isLine_range hu hui
    rw [hu0, hu1] at this
    exact GraphMinor.GM11.IsLineWithEnds.symm this
  have hsubp : range u \ {c, x} ⊆ ρ k := by
    rintro _ ⟨⟨t, rfl⟩, hn⟩
    exact hup t (fun h => hn (Or.inr (by rw [h, hu0]; rfl))) fun h => hn (Or.inl (by rw [h, hu1]))
  have hKU : Disjoint (range u \ {c, x}) Γ'.U :=
    disjoint_left.mpr fun z hz hzU => region_subset hpR (hsubp hz) (Or.inr hzU)
  obtain ⟨h, hh, hcap, Δ, hΔ, hΔr, hb'⟩ :=
    parallel_of_line hrad hmax hS hr hc hcV hx hline hcx (hsubp.trans hpr) hKU
  have hb : discBd Δ = closure h ∪ range u := by
    rw [← IsClosedDisc.frontier_eq_discBd hS hΔ, ← subBd_eq_frontier, hb']
  have hfree := parallel_interior hrad hS hr hc hcV hx hh hcap hKU hΔ hΔr hb
  have hhH : h ∈ (radialUnion hrad).E := by
    rw [radialUnion_E]
    exact Or.inr hh
  have hxh : x ∈ closure h ∩ Γ'.V := by rw [hcap]; simp
  obtain ⟨b, hbx⟩ := exists_end_eq hγ hhH hxH hxh.1
  let i : halfEdges (radialUnion hrad) γ x := ⟨(h, b), hhH, hbx⟩
  by_cases hik : i = k
  · exact Or.inl (hik ▸ hh)
  by_cases hin : i = next k
  · exact Or.inr (hin ▸ hh)
  exfalso
  have hxb : x ∈ discBd Δ := hb ▸ Or.inl hxh.1
  have hWO : IsOpen (W ∩ O) := (IsSectors.isOpen hsec).inter hO
  obtain ⟨A, W₀, hW₀, hxW₀, hAc, hAΔ, hAb, hAX, hsubA, hclA⟩ :=
    exists_half_nbhd hΔ hWO.isClosed_compl hxb
      (fun h' => h' ⟨IsSectors.mem hsec, hxO⟩)
  have hAW : ∀ y ∈ A, y ∈ W ∩ O := fun y hy => by
    by_contra hn
    exact disjoint_left.mp hAX hy hn
  have hAU : ∀ y ∈ A, y ∉ (radialUnion hrad).U := fun y hy hyU =>
    disjoint_left.mp hfree ⟨hAΔ hy, disjoint_left.mp hAb hy⟩ hyU
  have hQd := IsSectors.disc hsec k
  have hAfr : Disjoint A (frontier (Q k)) := by
    rw [IsClosedDisc.frontier_eq_discBd hS hQd]
    exact disjoint_left.mpr fun y hy hyb =>
      hAU y hy (IsSectors.bdU hsec k ⟨(hAW y hy).1, hyb⟩)
  obtain ⟨t, ht, hutW⟩ := exists_pos_mem hu (hW₀.inter hO) (by rw [hu0]; exact ⟨hxW₀, hxO⟩)
  obtain ⟨s, hs⟩ := hOr t hutW.2
  have hs0 : 0 < s := by
    refine unitInterval.pos_iff_ne_zero.mpr ?_
    rintro rfl
    exact ht.ne' (hui (hs.symm.trans (h₁0.trans hu0.symm)))
  have hzcl : u t ∈ closure A := hclA ⟨hutW.1, hb ▸ Or.inr ⟨t, rfl⟩⟩
  obtain ⟨-, hzQ, hzb⟩ := h₁ s hs0
  rw [hs] at hzQ hzb
  have hzint : u t ∈ interior (Q k) := by
    have hnf : u t ∉ frontier (Q k) := by
      rwa [IsClosedDisc.frontier_eq_discBd hS hQd]
    by_contra hni
    exact hnf ⟨subset_closure hzQ, hni⟩
  have hAQ : A ⊆ Q k := by
    rcases subset_or_disjoint_of_frontier hQd.isClosed hAc hAfr with h' | h'
    · exact h'
    · obtain ⟨y, hyI, hyA⟩ := mem_closure_iff.mp hzcl _ isOpen_interior hzint
      exact (disjoint_left.mp h' hyA (interior_subset hyI)).elim
  have hclQ : closure A ⊆ Q k := closure_minimal hAQ hQd.isClosed
  obtain ⟨s', hs', hsW⟩ := exists_pos_mem (continuous_spoke hγ i.2.1)
    (hW₀.inter (IsSectors.isOpen hsec)) (by
      have e₀ : spoke γ i.1 0 = x := by
        rw [spoke_zero]
        exact hbx
      rw [e₀]
      exact ⟨hxW₀, IsSectors.mem hsec⟩)
  have hmem : spoke γ i.1 s' ∈ closure h := subset_closure (spoke_mem_edge hγ i.2.1 hs')
  exact IsSectors.off hsec k i hik hin s' hs' hsW.2
    (hclQ (hclA ⟨hsW.1, hb ▸ Or.inl hmem⟩))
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
theorem regionFacts_of_free_cell (hS : IsClosedSurface S) [ConnectedSpace S] {Γ : Painting S}
    {Γ' : Drawing S} (hrad : PreRad (PaintingOrDrawing.painting Γ) Γ')
    {e : Set S} (he : e ∈ Γ.E) (hfree : closure e ∩ Γ.V = ∅) :
    RegionFacts (PaintingOrDrawing.painting Γ) Γ' := by
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  have hP : ∀ r ∈ Γ.R, IsOpenDisc r := hrad.1.2
  obtain ⟨hV, hE⟩ := free_cell hS hP he hfree
  have hEΓ' : Γ'.E = ∅ := by
    refine eq_empty_of_forall_notMem fun f hf => ?_
    obtain ⟨v, hv, -⟩ := hrad.2.2.2.2.2.1 f hf
    have hv' : v ∈ Γ.V := hv
    rw [hV] at hv'
    exact hv'
  have hno : ∀ C : Drawing S, C.IsCircuit → C.IsSubdrawing Γ' → False := by
    intro C hC hsub
    obtain ⟨u, W, -, hpos, -, hE'⟩ := hC
    have hne : ∃ f, f ∈ W.edges := by
      cases W with
      | nil => simp at hpos
      | cons h rest => exact ⟨_, List.mem_cons_self⟩
    obtain ⟨f, hf⟩ := hne
    have hfC : f ∈ C.E := hE' ▸ hf
    have := hsub.2 hfC
    rw [hEΓ'] at this
    exact this
  have heU : Disjoint e Γ'.U := by
    refine disjoint_left.mpr fun x hx hx' => ?_
    have h₁ : x ∈ Γ.U ∩ Γ'.U := ⟨(he.2.1 hx).1, hx'⟩
    have h₂ : Γ.U ∩ Γ'.U = Γ.V := hrad.2.1
    exact (he.2.1 hx).2 (h₂ ▸ h₁)
  have hcontain : ∀ s ∈ Γ'.R, e ⊆ s := by
    intro s hs
    obtain ⟨x, hx⟩ := he.1
    obtain ⟨s', hs', hxs'⟩ := exists_region_of_notMem (disjoint_left.mp heU hx)
    obtain rfl := region_eq_of_noCircuit hS hno hs hs'
    exact subset_region hs (he.2.2.1.isConnected.isPreconnected) heU hx hxs'
  refine ⟨fun s hs => ⟨e, he, hcontain s hs⟩, ?_, ?_⟩
  · intro s _ f hf g hg _ _
    have hf' : f ∈ Γ.E := hf
    have hg' : g ∈ Γ.E := hg
    rw [hE] at hf' hg'
    exact hf'.trans hg'.symm
  · intro s _ f _ _ v hv
    have hv' : v ∈ Γ.V := hv
    rw [hV] at hv'
    exact hv'.elim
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
include hDU hDV hv in
theorem radial_of_stars (hmax : RadMax (PaintingOrDrawing.painting Γ) Γ')
    (hDR : D.R = Γ.R ∪ cellInt '' Γ.E) [ConnectedSpace S] :
    (PaintingOrDrawing.drawing D).IsRadialDrawing G := by
  have hpre := star_preRadial hrad hst hS hG hDU hDV hv hDR
  have hoff : ∀ {a x}, a ∈ Γ.R → x ∈ a → x ∉ Γ.U := by
    rintro a x ⟨y, -, rfl⟩ hx
    exact (connectedComponentIn_subset _ _ hx).2
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  refine ⟨boundary_twoCell hS hrad.1.2 hDR, hpre, ?_⟩
  rintro G₁ hp ⟨hVs, hEs⟩
  have hVG : G₁.V ⊆ G.V := by
    intro x hx
    by_cases hxD : x ∈ D.V
    · exact hpre.2.1 hxD
    · obtain ⟨r, hr, hxr⟩ := hp.2.2.2.1 x ⟨hx, hxD⟩
      obtain ⟨w, ⟨hwr, hwG⟩, -⟩ := hpre.2.2.1 r hr
      have : x = w := (hp.2.2.1 r hr).unique ⟨hxr, hx⟩ ⟨hwr, hVs hwG⟩
      exact this ▸ hwG
  have hVeq : G₁.V = G.V := subset_antisymm hVG hVs
  refine ⟨hVG, fun g hg => ?_⟩
  obtain ⟨v, hvD, w, ⟨hwV, hwn⟩, hcap⟩ := hp.2.2.2.2.1 g hg
  obtain ⟨r, hr, hwr⟩ := hp.2.2.2.1 w ⟨hwV, hwn⟩
  have hr' : r ∈ D.R := hr
  have hvΓ : v ∈ Γ.V := hDV ▸ hvD
  have hgD : Disjoint g D.U := by
    refine disjoint_left.mpr fun x hx hxD => ?_
    have h₁ : x ∈ D.U ∩ G₁.U := ⟨hxD, G₁.closure_subset_U hg (subset_closure hx)⟩
    have h₂ : x ∈ D.V := (show D.U ∩ G₁.U = D.V from hp.1) ▸ h₁
    exact edge_notMem_V hg hx (hp.2.1 h₂)
  have hwg : w ∈ closure g := by
    have : w ∈ closure g ∩ G₁.V := by rw [hcap]; simp
    exact this.1
  have hvg : v ∈ closure g := by
    have : v ∈ closure g ∩ G₁.V := by rw [hcap]; simp
    exact this.1
  have hvV : v ∈ G₁.V := by
    have : v ∈ closure g ∩ G₁.V := by rw [hcap]; simp
    exact this.2
  obtain ⟨y, hyr, hyg⟩ := mem_closure_iff.mp hwg r (region_isOpen hr') hwr
  have hgr : g ⊆ r := subset_region hr' hg.2.2.1.isConnected.isPreconnected hgD hyg hyr
  have hgcl : ∀ x ∈ closure g, x = v ∨ x = w ∨ x ∈ g := by
    intro x hx
    by_cases hxV : x ∈ G₁.V
    · have : x ∈ closure g ∩ G₁.V := ⟨hx, hxV⟩
      rw [hcap] at this
      rcases this with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ((G₁.closure_diff_V hg).subset ⟨hx, hxV⟩))
  rw [hDR] at hr'
  rcases hr' with hrΓ | ⟨e, he, rfl⟩
  · 
    have hwΓ' : w ∈ Γ'.V := by
      rcases G_V_cases hG (hVG hwV) with h | ⟨f, hf, rfl⟩
      · exact h
      · exact (hoff hrΓ hwr (cellInt_subset_U hrad hf (hst.hub f hf))).elim
    have hvΓ' : v ∈ Γ'.V := hrad.2.2.1 hvΓ
    have hV'G₁ : Γ'.V ⊆ G₁.V := fun x hx => hVs (by rw [hG.V]; exact Or.inl hx)
    have hE'G₁ : Γ'.E ⊆ G₁.E := fun x hx => hEs (by rw [hG.E]; exact Or.inl hx)
    let G₂ : Drawing S := G₁.span Γ'.V (insert g Γ'.E)
    have hsame : ∀ e ∈ insert g Γ'.E, closure e ∩ G₁.V = closure e ∩ Γ'.V := by
      rintro e (rfl | he)
      · apply subset_antisymm
        · rintro x ⟨hx, hxV⟩
          have : x ∈ closure e ∩ G₁.V := ⟨hx, hxV⟩
          rw [hcap] at this
          refine ⟨hx, ?_⟩
          rcases this with h | h
          · exact h ▸ hvΓ'
          · exact h ▸ hwΓ'
        · exact fun x hx => ⟨hx.1, hV'G₁ hx.2⟩
      · rw [hVeq]
        exact closure_inter_G_V hrad hst hS hG he
    have hG₂V : G₂.V = Γ'.V := by
      apply subset_antisymm
      · rintro x (⟨hx, -⟩ | hx)
        · exact hx
        · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hx
          rw [hsame e he.1] at hxe
          exact hxe.2
      · exact fun x hx => Or.inl ⟨hx, hV'G₁ hx⟩
    have hG₂E : G₂.E = insert g Γ'.E := by
      exact (G₁.span_E _ _).trans (inter_eq_left.mpr (insert_subset hg hE'G₁))
    have hG₂U : G₂.U ⊆ Γ'.U ∪ closure g := by
      rintro x (hx | hx)
      · have hx' : x ∈ G₂.V := hx
        rw [hG₂V] at hx'
        exact Or.inl (Γ'.V_subset_U hx')
      · obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hx
        rcases he.1 with rfl | h
        · exact Or.inr hxe
        · exact Or.inl (Γ'.closure_subset_U h hxe)
    have hUU' : Γ.U ∩ Γ'.U = Γ.V := hrad.2.1
    have hpre₂ : (PaintingOrDrawing.painting Γ).IsPreRadialDrawing G₂ := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · apply subset_antisymm
        · rintro x ⟨hxU, hxG⟩
          rcases hG₂U hxG with h | h
          · exact hUU'.subset ⟨hxU, h⟩
          · rcases hgcl x h with h' | h' | h'
            · exact h' ▸ hvΓ
            · exact (hoff hrΓ (h' ▸ hwr) hxU).elim
            · exact (hoff hrΓ (hgr h') hxU).elim
        · intro x hx
          have hx' : x ∈ Γ'.V := hrad.2.2.1 hx
          exact ⟨Γ.V_subset_U hx, Or.inl (show x ∈ _ from by
            have : x ∈ G₂.V := hG₂V ▸ hx'
            exact this)⟩
      · change Γ.V ⊆ G₂.V
        rw [hG₂V]
        exact hrad.2.2.1
      · change ∀ r ∈ Γ.R, ∃! w, w ∈ r ∧ w ∈ G₂.V
        rw [hG₂V]
        exact hrad.2.2.2.1
      · change ∀ w ∈ G₂.V \ Γ.V, ∃ r ∈ Γ.R, w ∈ r
        rw [hG₂V]
        exact hrad.2.2.2.2.1
      · change ∀ e ∈ G₂.E, ∃ v ∈ Γ.V, ∃ w ∈ G₂.V \ Γ.V, closure e ∩ G₂.V = {v, w}
        rw [hG₂V, hG₂E]
        rintro e (rfl | he)
        · refine ⟨v, hvΓ, w, ⟨hwΓ', fun h => hwn (hDV.symm.subset h)⟩, ?_⟩
          rw [← hsame e (mem_insert _ _), hcap]
        · exact hrad.2.2.2.2.2.1 e he
      · change ∀ e ∈ G₂.E, ∀ f ∈ G₂.E, e ≠ f → ∀ v ∈ Γ.V, ∀ r ∈ Γ.R, ∀ w ∈ r ∩ G₂.V,
          closure e ∩ G₂.V = {v, w} → closure f ∩ G₂.V = {v, w} →
          ¬ ∃ Δ : Set S, IsClosedDisc Δ ∧ Δ ⊆ r ∪ {v} ∧ subBd Δ = closure e ∪ closure f
        rw [hG₂V, hG₂E]
        intro e he f hf hef x hx a ha z hz hez hfz
        have he₁ : e ∈ G₁.E := insert_subset hg hE'G₁ he
        have hf₁ : f ∈ G₁.E := insert_subset hg hE'G₁ hf
        have ha' : a ∈ (PaintingOrDrawing.drawing D).R := by
          change a ∈ D.R
          rw [hDR]
          exact Or.inl ha
        refine hp.2.2.2.2.2 e he₁ f hf₁ hef x (hDV.symm.subset hx) a ha' z ⟨hz.1, hV'G₁ hz.2⟩ ?_ ?_
        · rw [hsame e he, hez]
        · rw [hsame f hf, hfz]
    have hsub := (hmax G₂ hpre₂ ⟨hG₂V.ge, by rw [hG₂E]; exact subset_insert _ _⟩).2
    have hgE : g ∈ Γ'.E := hsub (by rw [hG₂E]; exact mem_insert _ _)
    rw [hG.E]
    exact Or.inl hgE
  · 
    have hwc : w = c e := (hpre.2.2.1 (cellInt e) hr).unique ⟨hwr, hVG hwV⟩
      ⟨hst.hub e he, hub_mem_G hG hv he⟩
    subst hwc
    have hd := Cell.isClosedDisc_closure he
    have hcl : closure (cellInt e) ⊆ closure e :=
      closure_minimal sdiff_subset isClosed_closure
    have hve : v ∈ closure e := hcl (closure_mono hgr hvg)
    have ht : (e, v) ∈ cellPairs Γ := ⟨he, hvΓ, hve⟩
    have hb : v ∈ discBd (closure e) := Cell.closure_inter_V_subset hS he ⟨hve, hvΓ⟩
    let s : Set S := K e v \ {c e, v}
    have hsG : s ∈ G.E := by
      rw [hG.E]
      exact Or.inr ⟨(e, v), ht, rfl⟩
    by_cases hgs : g = s
    · exact hgs ▸ hsG
    exfalso
    have hs₁ : s ∈ G₁.E := hEs hsG
    have hscl : closure s = K e v := star_closure hst hS ht
    have hne : v ≠ c e := fun h => hub_notMem_V hst hS he (h ▸ hvΓ)
    have hcaps : closure s ∩ G₁.V = {v, c e} := by
      rw [hVeq, hscl]
      exact star_inter_V hrad hst hS hG ht
    have hJ := isOArc_spokes hg hs₁ hgs hne hcap hcaps
    have hJsub : closure g ∪ closure s ⊆ cellInt e ∪ {v} := by
      rintro x (hx | hx)
      · rcases hgcl x hx with h | h | h
        · exact Or.inr h
        · exact Or.inl (h ▸ hst.hub e he)
        · exact Or.inl (hgr h)
      · rw [hscl] at hx
        by_cases hxv : x = v
        · exact Or.inr hxv
        · exact Or.inl (hst.sub e he v hb ⟨hx, hxv⟩)
    have hJD : closure g ∪ closure s ⊆ closure e := fun x hx => by
      rcases hJsub hx with h | h
      · exact h.1
      · exact mem_singleton_iff.mp h ▸ hve
    obtain ⟨Δ, ⟨hΔsub, hΔ, hΔbd, -, hΔdis, -⟩, -⟩ := disc_oArc _ _ hd hJD hJ
    refine hp.2.2.2.2.2 g hg s hs₁ hgs v hvD _ hr (c e) ⟨hwr, hwV⟩ hcap hcaps
      ⟨Δ, hΔ, fun x hx => ?_, ?_⟩
    · by_cases hxJ : x ∈ closure g ∪ closure s
      · exact hJsub hxJ
      · exact Or.inl ⟨hΔsub hx, disjoint_left.mp hΔdis ⟨hx, hxJ⟩⟩
    · rw [subBd_eq_frontier, IsClosedDisc.frontier_eq_discBd hS hΔ, hΔbd]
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
omit [ConnectedSpace S] in
theorem corner_regions_ne {γ : Set S → I → S} {r : Set S} (hr : r ∈ Γ.R) {c : S} (hc : c ∈ r) (hcV : c ∈ Γ'.V)
    {next : halfEdges (radialUnion hrad) γ c → halfEdges (radialUnion hrad) γ c}
    {ρ P Q : halfEdges (radialUnion hrad) γ c → Set S} {W : Set S}
    {τ : halfEdges (radialUnion hrad) γ c → I}
    (hsec : IsSectors (radialUnion hrad) γ c next ρ P W Q τ)
    {k k' : halfEdges (radialUnion hrad) γ c} (hkk : k ≠ k') : ρ k ≠ ρ k' := by
  intro hρ
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  have hcor := IsSectors.corners hsec
  have hpR : ρ k ∈ (radialUnion hrad).R := IsCorners.region hcor k
  have hcH : c ∈ (radialUnion hrad).U := Or.inr (Γ'.V_subset_U hcV)
  have hcp : c ∉ ρ k := fun h => region_subset hpR h hcH
  have hdisH : Disjoint (ρ k) Γ.U := disjoint_left.mpr fun y hy h => region_subset hpR hy (Or.inl h)
  obtain ⟨y₀, hy₀r, hy₀⟩ := mem_closure_iff.mp (IsCorners.closure_v hcor k) r (region_isOpen hr) hc
  have hpr : ρ k ⊆ r := subset_region hr (region_isPreconnected hpR) hdisH hy₀ hy₀r
  have hppath : IsPathConnected (ρ k) :=
    isPathConnected_of_isOpen hS (region_isOpen hpR) (region_isPreconnected hpR) ⟨y₀, hy₀⟩
  obtain ⟨g₁, hg₁, hi₁, h₁0, h₁⟩ := exists_path_into_disc (IsSectors.disc hsec k)
    (IsSectors.bd hsec k) (IsSectors.isOpen hsec) (IsSectors.mem hsec)
  obtain ⟨g₂, hg₂, hi₂, h₂0, h₂⟩ := exists_path_into_disc (IsSectors.disc hsec k')
    (IsSectors.bd hsec k') (IsSectors.isOpen hsec) (IsSectors.mem hsec)
  have hg₁p : ∀ t, 0 < t → g₁ t ∈ ρ k := fun t ht => by
    obtain ⟨a, b, d⟩ := h₁ t ht
    exact IsSectors.sub hsec k (IsSectors.inside hsec k ⟨⟨a, b⟩, d⟩)
  have hg₂p : ∀ t, 0 < t → g₂ t ∈ ρ k := fun t ht => by
    obtain ⟨a, b, d⟩ := h₂ t ht
    rw [hρ]
    exact IsSectors.sub hsec k' (IsSectors.inside hsec k' ⟨⟨a, b⟩, d⟩)
  obtain ⟨e, he, hei, he0, he1, hep, O, hO, hcO, hOr⟩ :=
    exists_chord_to_point hppath hcp (hg₂p 1 one_pos) hg₁ h₁0 hg₁p
  have hsame : ∀ t, t ≠ 0 → e t ∈ O → e t ∉ range g₂ := by
    rintro t ht htO ⟨b, hb⟩
    obtain ⟨a, ha⟩ := hOr t htO
    have hne : e t ≠ c := fun h => hcp (h ▸ hep t ht)
    have ha0 : 0 < a := unitInterval.pos_iff_ne_zero.mpr fun h => hne (by rw [← ha, h, h₁0])
    have hb0 : 0 < b := unitInterval.pos_iff_ne_zero.mpr fun h => hne (by rw [← hb, h, h₂0])
    have hmem : e t ∈ Q k ∩ Q k' := ⟨ha ▸ (h₁ a ha0).2.1, hb ▸ (h₂ b hb0).2.1⟩
    exact region_subset hpR (hep t ht) (IsSectors.inter hsec k k' hkk hmem)
  obtain ⟨δ, hδ, hδa, hδO⟩ := exists_pos_le he hO (he0 ▸ hcO) (a := 1) one_pos
  let Z : Set I := Icc δ 1 ∩ e ⁻¹' range g₂
  have hZc : IsCompact Z := isCompact_Icc.inter_right
    ((isCompact_range hg₂).isClosed.preimage he)
  have hZne : Z.Nonempty := ⟨1, ⟨hδa, le_rfl⟩, ⟨1, he1.symm⟩⟩
  obtain ⟨t₀, ⟨ht₀I, s₀, hs₀⟩, ht₀min⟩ := hZc.exists_isLeast hZne
  have ht₀ : 0 < t₀ := hδ.trans_le ht₀I.1
  have hne₀ : e t₀ ≠ c := fun h => ht₀.ne' (hei (h.trans he0.symm))
  have hs₀0 : 0 < s₀ := unitInterval.pos_iff_ne_zero.mpr fun h => hne₀ (by rw [← hs₀, h, h₂0])
  have hl₁ : IsLineWithEnds (e '' Icc 0 t₀) c (e t₀) := he0 ▸ isLine_piece he hei ht₀
  have hl₂ : IsLineWithEnds (g₂ '' Icc 0 s₀) c (e t₀) := by
    have := isLine_piece hg₂ hi₂ hs₀0
    rwa [h₂0, hs₀] at this
  have hmeet : e '' Icc 0 t₀ ∩ g₂ '' Icc 0 s₀ ⊆ {c, e t₀} := by
    rintro y ⟨⟨a, ha, rfl⟩, b, -, hb⟩
    by_cases ha0 : a = 0
    · exact Or.inl (by rw [ha0, he0])
    · refine Or.inr ?_
      have hle : t₀ ≤ a := by
        by_cases hδa' : δ ≤ a
        · exact ht₀min ⟨⟨hδa', unitInterval.le_one _⟩, ⟨b, hb⟩⟩
        · have hal : a ≤ δ := (not_le.mp hδa').le
          exact (hsame a ha0 (hδO a hal) ⟨b, hb⟩).elim
      have : a = t₀ := le_antisymm ha.2 hle
      show e a = e t₀
      rw [this]
  have hJ : IsOArc (e '' Icc 0 t₀ ∪ g₂ '' Icc 0 s₀) := isOArc_union hl₁ hl₂ hmeet
  have hJp : ∀ y ∈ e '' Icc 0 t₀ ∪ g₂ '' Icc 0 s₀, y = c ∨ y ∈ ρ k := by
    rintro _ (⟨a, -, rfl⟩ | ⟨a, -, rfl⟩)
    · by_cases ha : a = 0
      · exact Or.inl (by rw [ha, he0])
      · exact Or.inr (hep a ha)
    · by_cases ha : a = 0
      · exact Or.inl (by rw [ha, h₂0])
      · exact Or.inr (hg₂p a (unitInterval.pos_iff_ne_zero.mpr ha))
  have hJr : e '' Icc 0 t₀ ∪ g₂ '' Icc 0 s₀ ⊆ r := fun y hy => by
    rcases hJp y hy with h | h
    · exact h ▸ hc
    · exact hpr h
  obtain ⟨Δ, hΔr, hΔ, hb⟩ := exists_disc_in_openDisc (hrad.1.2 r hr) hJ hJr
  have hcb : c ∈ discBd Δ := hb ▸ Or.inl ⟨0, ⟨le_rfl, ht₀.le⟩, he0⟩
  have hfree : Disjoint (Δ \ discBd Δ) (radialUnion hrad).U := by
    refine disjoint_left.mpr ?_
    rintro y ⟨hyΔ, hyb⟩ (hyU | hyU)
    · exact region_subset hr (hΔr hyΔ) hyU
    by_cases hyV : y ∈ Γ'.V
    · exact hyb ((hub_unique hrad hr hc hcV (hΔr hyΔ) hyV) ▸ hcb)
    rw [Γ'.U_eq] at hyU
    rcases hyU with h' | hyE
    · exact hyV h'
    obtain ⟨g, hg, hyg'⟩ := mem_iUnion₂.mp hyE
    have hyg : y ∈ g := (Γ'.closure_diff_V hg).subset ⟨hyg', hyV⟩
    have hgb : Disjoint g (frontier Δ) := by
      rw [IsClosedDisc.frontier_eq_discBd hS hΔ, hb]
      refine disjoint_left.mpr fun z hz hzJ => ?_
      rcases hJp z hzJ with h | h
      · exact edge_notMem_V hg hz (h ▸ hcV)
      · exact region_subset hpR h (Or.inr (Γ'.closure_subset_U hg (subset_closure hz)))
    have hgΔ : g ⊆ Δ := by
      rcases subset_or_disjoint_of_frontier hΔ.isClosed hg.2.2.1.isConnected.isPreconnected hgb with
        h' | h'
      · exact h'
      · exact (disjoint_left.mp h' hyg hyΔ).elim
    obtain ⟨v, hv, -, -, w, -, -, hcap, -⟩ := spoke_ends hrad hS hg
    have hvcl : v ∈ closure g ∩ Γ'.V := by rw [hcap]; simp
    exact region_subset hr (hΔr (closure_minimal hgΔ hΔ.isClosed hvcl.1)) (Γ.V_subset_U hv)
  obtain ⟨A, W₀, hW₀, hcW₀, hAc, hAΔ, hAb, hAX, -, hclA⟩ :=
    exists_half_nbhd hΔ (IsSectors.isOpen hsec).isClosed_compl hcb
      (fun h' => h' (IsSectors.mem hsec))
  have hAW : ∀ y ∈ A, y ∈ W := fun y hy => by
    by_contra hn
    exact disjoint_left.mp hAX hy hn
  have hAU : ∀ y ∈ A, y ∉ (radialUnion hrad).U := fun y hy hyU =>
    disjoint_left.mp hfree ⟨hAΔ hy, disjoint_left.mp hAb hy⟩ hyU
  have hinQ : ∀ j, ∀ z, z ∈ closure A → z ∈ Q j → z ∉ discBd (Q j) → A ⊆ Q j := by
    intro j z hzA hzQ hzb
    have hQd := IsSectors.disc hsec j
    have hAfr : Disjoint A (frontier (Q j)) := by
      rw [IsClosedDisc.frontier_eq_discBd hS hQd]
      exact disjoint_left.mpr fun y hy hyb => hAU y hy (IsSectors.bdU hsec j ⟨hAW y hy, hyb⟩)
    have hzint : z ∈ interior (Q j) := by
      have hnf : z ∉ frontier (Q j) := by
        rwa [IsClosedDisc.frontier_eq_discBd hS hQd]
      by_contra hni
      exact hnf ⟨subset_closure hzQ, hni⟩
    rcases subset_or_disjoint_of_frontier hQd.isClosed hAc hAfr with h' | h'
    · exact h'
    · obtain ⟨y, hyI, hyA⟩ := mem_closure_iff.mp hzA _ isOpen_interior hzint
      exact (disjoint_left.mp h' hyA (interior_subset hyI)).elim
  obtain ⟨t, ht, htt₀, htN⟩ := exists_pos_le he (hW₀.inter hO) (by rw [he0]; exact ⟨hcW₀, hcO⟩) ht₀
  obtain ⟨s, hs, hss₀, hsN⟩ := exists_pos_le hg₂ hW₀ (by rw [h₂0]; exact hcW₀) hs₀0
  have hzt : e t ∈ closure A := hclA ⟨(htN t le_rfl).1, hb ▸ Or.inl ⟨t, ⟨ht.le, htt₀⟩, rfl⟩⟩
  have hzs : g₂ s ∈ closure A := hclA ⟨hsN s le_rfl, hb ▸ Or.inr ⟨s, ⟨hs.le, hss₀⟩, rfl⟩⟩
  obtain ⟨a, ha⟩ := hOr t (htN t le_rfl).2
  have ha0 : 0 < a := unitInterval.pos_iff_ne_zero.mpr fun h =>
    ht.ne' (hei ((ha.symm.trans (by rw [h, h₁0])).trans he0.symm))
  have hA₁ : A ⊆ Q k := hinQ k _ hzt (ha ▸ (h₁ a ha0).2.1) (ha ▸ (h₁ a ha0).2.2)
  have hA₂ : A ⊆ Q k' := hinQ k' _ hzs (h₂ s hs).2.1 (h₂ s hs).2.2
  obtain ⟨y, -, hyA⟩ := mem_closure_iff.mp hzs _ isOpen_univ (mem_univ _)
  exact hAU y hyA (IsSectors.inter hsec k k' hkk ⟨hA₁ hyA, hA₂ hyA⟩)
omit [ConnectedSpace S] [T2Space S] hS in
theorem edge_not_both {e : Set S} (he : e ∈ Γ.E) (he' : e ∈ Γ'.E) : False := by
  obtain ⟨y, hy⟩ := he.1
  exact disjoint_left.mp (edge_disjoint hrad he) hy (Γ'.closure_subset_U he' (subset_closure hy))
omit [ConnectedSpace S] [T2Space S] hS in
theorem edge_cases {γ : Set S → I → S} {x : S} (k : halfEdges (radialUnion hrad) γ x) :
    k.1.1 ∈ Γ.E ∨ k.1.1 ∈ Γ'.E := by
  have := k.2.1
  rwa [radialUnion_E] at this
theorem corner_alternates (hmax : RadMax (PaintingOrDrawing.drawing Γ) Γ') (hE : Γ.E.Nonempty) {γ : Set S → I → S}
    (hγ : EdgePar (radialUnion hrad) γ) {x : S} (hx : x ∈ Γ.V)
    {next : halfEdges (radialUnion hrad) γ x → halfEdges (radialUnion hrad) γ x}
    {ρ P Q : halfEdges (radialUnion hrad) γ x → Set S} {W : Set S}
    {τ : halfEdges (radialUnion hrad) γ x → I}
    (hsec : IsSectors (radialUnion hrad) γ x next ρ P W Q τ)
    (k : halfEdges (radialUnion hrad) γ x) :
    (k.1.1 ∈ Γ'.E ∧ (next k).1.1 ∈ Γ.E) ∨ (k.1.1 ∈ Γ.E ∧ (next k).1.1 ∈ Γ'.E) := by
  rcases corner_has_spoke hrad hS hmax hE hγ hx hsec k with h | h
  · refine Or.inl ⟨h, (edge_cases hrad (next k)).resolve_right fun h' => ?_⟩
    exact corner_has_edge hrad hS hγ hx hsec k h h'
  · refine Or.inr ⟨(edge_cases hrad k).resolve_right fun h' => ?_, h⟩
    exact corner_has_edge hrad hS hγ hx hsec k h' h
def IsAdj {H : Drawing S} {γ : Set S → I → S} {x : S} (next : halfEdges H γ x → halfEdges H γ x)
    (ρ : halfEdges H γ x → Set S) (p : Set S) (φ a : halfEdges H γ x) : Prop :=
  (next φ = a ∧ ρ φ = p) ∨ (next a = φ ∧ ρ a = p)
theorem exists_adj (hmax : RadMax (PaintingOrDrawing.drawing Γ) Γ') (hE : Γ.E.Nonempty) {γ : Set S → I → S}
    (hγ : EdgePar (radialUnion hrad) γ) {x : S} (hx : x ∈ Γ.V)
    {next : halfEdges (radialUnion hrad) γ x → halfEdges (radialUnion hrad) γ x}
    {ρ P Q : halfEdges (radialUnion hrad) γ x → Set S} {W : Set S}
    {τ : halfEdges (radialUnion hrad) γ x → I}
    (hsec : IsSectors (radialUnion hrad) γ x next ρ P W Q τ)
    (i : halfEdges (radialUnion hrad) γ x) (hi : i.1.1 ∈ Γ.E) {p : Set S}
    (hp : p ∈ (radialUnion hrad).R) (hip : i.1.1 ⊆ closure p) :
    ∃ φ, φ.1.1 ∈ Γ'.E ∧ φ.1.1 ⊆ closure p ∧ IsAdj next ρ p φ i := by
  have hcor := IsSectors.corners hsec
  have hsurj := next_surjective hcor
  have hsidecl : ∀ k, k.1.1 ⊆ closure (ρ k) := fun k => by
    obtain ⟨j, hj⟩ := hsurj k
    have := IsCorners.right hcor j
    rwa [hj] at this
  obtain ⟨j, hj⟩ := hsurj i
  rcases IsCorners.sides hcor j p hp (hj ▸ hip) with h | h
  · rcases corner_alternates hrad hS hmax hE hγ hx hsec j with ⟨h₁, -⟩ | ⟨-, h₂⟩
    · exact ⟨j, h₁, h ▸ hsidecl j, Or.inl ⟨hj, h.symm⟩⟩
    · exact (edge_not_both hrad hi (hj ▸ h₂)).elim
  · rw [hj] at h
    rcases corner_alternates hrad hS hmax hE hγ hx hsec i with ⟨h₁, -⟩ | ⟨-, h₂⟩
    · exact (edge_not_both hrad hi h₁).elim
    · exact ⟨next i, h₂, h ▸ IsCorners.left hcor i, Or.inr ⟨rfl, h.symm⟩⟩
omit hrad hS [T2Space S] [ConnectedSpace S] in
theorem adj_unique {H : Drawing S} {γ : Set S → I → S} {x : S}
    {next : halfEdges H γ x → halfEdges H γ x} {ρ : halfEdges H γ x → Set S}
    (hcor : IsCorners H γ x next ρ) {φ a₁ a₂ : halfEdges H γ x} {p A₁ A₂ : Set S}
    (hA₁ : A₁ ∈ H.R) (hA₂ : A₂ ∈ H.R) (hne : A₁ ≠ A₂) (h₁ : φ.1.1 ⊆ closure A₁)
    (h₂ : φ.1.1 ⊆ closure A₂) (ha₁ : IsAdj next ρ p φ a₁) (ha₂ : IsAdj next ρ p φ a₂) :
    a₁ = a₂ := by
  have key : ∀ j, next j = φ → ρ j ≠ ρ φ := by
    rintro j rfl h
    rcases IsCorners.sides hcor j A₁ hA₁ h₁ with e₁ | e₁ <;>
      rcases IsCorners.sides hcor j A₂ hA₂ h₂ with e₂ | e₂
    all_goals first
      | exact hne (e₁.trans e₂.symm)
      | exact hne (e₁.trans (h ▸ e₂.symm))
  rcases ha₁ with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;> rcases ha₂ with ⟨h₅, h₆⟩ | ⟨h₅, h₆⟩
  · exact h₃.symm.trans h₅
  · exact (key a₂ h₅ (h₆.trans h₄.symm)).elim
  · exact (key a₁ h₃ (h₄.trans h₆.symm)).elim
  · exact IsCorners.inj hcor (h₃.trans h₅.symm)
omit hrad [ConnectedSpace S] in
theorem region_eq_at_leaf {H : Drawing S} {γ : Set S → I → S} (hγ : EdgePar H γ) {v : S}
    (hv : v ∈ H.V) (k : halfEdges H γ v) (hk : ∀ l : halfEdges H γ v, l = k) {r₁ r₂ : Set S}
    (hr₁ : r₁ ∈ H.R) (hr₂ : r₂ ∈ H.R) (h₁ : v ∈ closure r₁) (h₂ : v ∈ closure r₂) : r₁ = r₂ := by
  classical
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  obtain ⟨⟨e, b⟩, he, hb⟩ := k
  dsimp only at he hb
  have hve : v ∈ closure e := hb ▸ end_mem_closure hγ he b
  have hother : γ e (endOf (!b)) ≠ v := by
    intro h
    have := congrArg (fun x => x.1.2) (hk ⟨(e, !b), he, h⟩)
    simp at this
  have hleaf : ∀ f ∈ H.E, f ≠ e → v ∉ closure f := by
    intro f hf hfe hvf
    obtain ⟨c, hc⟩ := exists_end_eq hγ hf hv hvf
    exact hfe (congrArg (fun x => x.1.1) (hk ⟨(f, c), hf, hc⟩))
  have hu : γ e (endOf (!b)) ∈ closure e := end_mem_closure hγ he _
  have huV := end_mem_V hγ he (!b)
  set u := γ e (endOf (!b)) with hudef
  have hcase : closure e ∩ H.V = {u, v} ∧ IsLineWithEnds (closure e) u v := by
    rcases H.edge_cond e he with ⟨x, y, hxy, hcap, hL⟩ | ⟨x, hcap, -⟩
    · have hu' : u ∈ ({x, y} : Set S) := hcap ▸ ⟨hu, huV⟩
      have hv' : v ∈ ({x, y} : Set S) := hcap ▸ ⟨hve, hv⟩
      rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
      · exact absurd rfl hother
      · exact ⟨hcap, hL⟩
      · exact ⟨by rw [hcap, pair_comm], GraphMinor.GM11.IsLineWithEnds.symm hL⟩
      · exact absurd rfl hother
    · have hu' : u ∈ ({x} : Set S) := hcap ▸ ⟨hu, huV⟩
      have hv' : v ∈ ({x} : Set S) := hcap ▸ ⟨hve, hv⟩
      exact absurd ((mem_singleton_iff.mp hu').trans (mem_singleton_iff.mp hv').symm) hother
  obtain ⟨Z, hZ, hvZ, hsame⟩ :=
    exists_leaf_nbhd hS H he hother hcase.1 hcase.2 hleaf isOpen_univ (mem_univ _)
  obtain ⟨x, hxZ, hx⟩ := mem_closure_iff.mp h₁ Z hZ hvZ
  obtain ⟨y, hyZ, hy⟩ := mem_closure_iff.mp h₂ Z hZ hvZ
  obtain ⟨A, hA, hdis, hxA, hyA⟩ := hsame x hxZ (region_subset hr₁ hx) y hyZ (region_subset hr₂ hy)
  exact region_eq_of_mem hr₁ hr₂ (subset_region hr₁ hA hdis hxA hx hyA.1) hy
omit [T2Space S] [ConnectedSpace S] hS in
theorem hub_half_spoke {γ : Set S → I → S} {r : Set S} (hr : r ∈ Γ.R) {c : S} (hc : c ∈ r)
    (i : halfEdges (radialUnion hrad) γ c) (hγ : EdgePar (radialUnion hrad) γ) : i.1.1 ∈ Γ'.E := by
  refine (edge_cases hrad i).resolve_left fun h => ?_
  have hcl : c ∈ closure i.1.1 := by
    have := end_mem_closure hγ i.2.1 i.1.2
    rwa [i.2.2] at this
  exact region_subset hr hc (Γ.closure_subset_U h hcl)
theorem hub_sides (hmax : RadMax (PaintingOrDrawing.drawing Γ) Γ') (hE : Γ.E.Nonempty) {r p : Set S} (hr : r ∈ Γ.R)
    (hp : p ∈ (radialUnion hrad).R) (hpr : p ⊆ r) :
    ∃ f g : Set S, f ∈ Γ'.E ∧ g ∈ Γ'.E ∧ f ⊆ closure p ∧ g ⊆ closure p ∧
      (∀ s ∈ Γ'.E, s ⊆ closure p → s = f ∨ s = g) ∧
      (f = g ∨ ∀ s, (s = f ∨ s = g) → ∃ A₁ ∈ (radialUnion hrad).R, ∃ A₂ ∈ (radialUnion hrad).R,
        A₁ ≠ A₂ ∧ s ⊆ closure A₁ ∧ s ⊆ closure A₂) := by
  classical
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  obtain ⟨c, ⟨hc, hcV⟩, -⟩ := hrad.2.2.2.1 r hr
  have hne : Nonempty S := ⟨c⟩
  obtain ⟨γ, hγ⟩ := exists_edgePar (radialUnion hrad)
  have hcH : c ∈ (radialUnion hrad).V := by
    rw [radialUnion_V]
    exact hcV
  have hcp := hub_mem_closure hrad hS hr hp hpr hc hcV
  obtain ⟨k₀, hk₀⟩ := exists_half_at_hub hrad hS hmax hE hγ hr hc hcV
  let k : halfEdges (radialUnion hrad) γ c := ⟨k₀, hk₀⟩
  have hspoke : ∀ i : halfEdges (radialUnion hrad) γ c, i.1.1 ∈ Γ'.E := fun i =>
    hub_half_spoke hrad hr hc i hγ
  have hcl : ∀ i : halfEdges (radialUnion hrad) γ c, c ∈ closure i.1.1 := fun i => by
    have := end_mem_closure hγ i.2.1 i.1.2
    rwa [i.2.2] at this
  have hathub : ∀ s ∈ Γ'.E, s ⊆ closure p → ∃ i : halfEdges (radialUnion hrad) γ c, i.1.1 = s := by
    intro s hs hsp
    obtain ⟨v, hv, r', hr', w, hwr, hwV, hcap, hsubr⟩ := spoke_ends hrad hS hs
    obtain ⟨q, hq⟩ := hs.1
    obtain ⟨z, hz', hz⟩ := mem_closure_iff.mp (hsp hq) r' (region_isOpen hr') (hsubr hq)
    obtain rfl : r' = r := region_eq_of_mem hr' hr hz' (hpr hz)
    obtain rfl : w = c := hub_unique hrad hr hc hcV hwr hwV
    have hwcl : w ∈ closure s ∩ Γ'.V := by rw [hcap]; simp
    have hsH : s ∈ (radialUnion hrad).E := by
      rw [radialUnion_E]
      exact Or.inr hs
    obtain ⟨b, hb⟩ := exists_end_eq hγ hsH hcH hwcl.1
    exact ⟨⟨(s, b), hsH, hb⟩, rfl⟩
  by_cases h2 : 2 ≤ Nat.card (halfEdges (radialUnion hrad) γ c)
  · obtain ⟨next, ρ, P, W, Q, τ, hsec⟩ := exists_sectors hS _ hγ hcH h2
    have hcor := IsSectors.corners hsec
    obtain ⟨j, rfl⟩ := IsCorners.all hcor p hp hcp
    have hsurj := next_surjective hcor
    have hinj : ∀ {a b}, a ≠ b → ρ a ≠ ρ b := fun hab =>
      corner_regions_ne hrad hS hr hc hcV hsec hab
    have hsidecl : ∀ i, i.1.1 ⊆ closure (ρ i) := fun i => by
      obtain ⟨l, hl⟩ := hsurj i
      have := IsCorners.right hcor l
      rwa [hl] at this
    obtain ⟨l, hl⟩ := hsurj j
    refine ⟨j.1.1, (next j).1.1, hspoke j, hspoke _, hsidecl j, IsCorners.left hcor j, ?_, Or.inr ?_⟩
    · intro s hs hsp
      obtain ⟨i, rfl⟩ := hathub s hs hsp
      obtain ⟨m, rfl⟩ := hsurj i
      rcases IsCorners.sides hcor m (ρ j) (IsCorners.region hcor j) hsp with h | h
      · by_cases hmj : j = m
        · subst hmj
          exact Or.inr rfl
        · exact (hinj hmj h).elim
      · by_cases hmj : j = next m
        · rw [← hmj]
          exact Or.inl rfl
        · exact (hinj hmj h).elim
    · rintro s (rfl | rfl)
      · refine ⟨ρ l, IsCorners.region hcor l, ρ j, IsCorners.region hcor j, ?_, ?_, hsidecl j⟩
        · refine hinj fun h => IsSectors.next_ne hsec l (hl.trans h.symm)
        · have := IsCorners.left hcor l
          rwa [hl] at this
      · exact ⟨ρ j, IsCorners.region hcor j, ρ (next j), IsCorners.region hcor _,
          hinj (IsSectors.next_ne hsec j).symm, IsCorners.left hcor j, IsCorners.right hcor j⟩
  · have hsingle : ∀ l : halfEdges (radialUnion hrad) γ c, l = k := by
      intro l
      by_contra hl
      apply h2
      have hfin := finite_halfEdges (radialUnion hrad) γ c
      have hne' : l.1 ≠ k.1 := fun h => hl (Subtype.ext h)
      exact (one_lt_ncard hfin).mpr ⟨l.1, l.2, k.1, k.2, hne'⟩
    obtain ⟨A, hA, hkA⟩ := exists_region_incident hS k.2.1
    have hcA : c ∈ closure A := closure_minimal hkA isClosed_closure (hcl k)
    obtain rfl : A = p := region_eq_at_leaf hS hγ hcH k hsingle hA hp hcA hcp
    refine ⟨k.1.1, k.1.1, hspoke k, hspoke k, hkA, hkA, ?_, Or.inl rfl⟩
    intro s hs hsp
    obtain ⟨i, rfl⟩ := hathub s hs hsp
    exact Or.inl (by rw [hsingle i])
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval

variable {S : Type} [TopologicalSpace S] {Γ Γ' : Drawing S} [T2Space S] [ConnectedSpace S]
  (hrad : PreRad (PaintingOrDrawing.drawing Γ) Γ') (hS : IsClosedSurface S)
  (hmax : RadMax (PaintingOrDrawing.drawing Γ) Γ')
include hrad hS
include hmax in
theorem two_half_edges (hE : Γ.E.Nonempty) {γ : Set S → I → S} (hγ : EdgePar (radialUnion hrad) γ)
    {x : S} (hx : x ∈ Γ.V) : 2 ≤ Nat.card (halfEdges (radialUnion hrad) γ x) := by
  obtain ⟨e₀, he₀, hxe₀⟩ := exists_edge_at hrad hS hE hx
  obtain ⟨r, hr, he₀r⟩ := exists_region_incident hS he₀
  obtain ⟨c, ⟨hc, hcV⟩, -⟩ := hrad.2.2.2.1 r hr
  obtain ⟨h, hh, hcap⟩ := exists_spoke_at hrad hmax hS hE hr hc hcV hx
    (closure_minimal he₀r isClosed_closure hxe₀)
  have hxH : x ∈ (radialUnion hrad).V := by
    rw [radialUnion_V]
    exact radial_V hrad hx
  have he₀H : e₀ ∈ (radialUnion hrad).E := by
    rw [radialUnion_E]
    exact Or.inl he₀
  have hhH : h ∈ (radialUnion hrad).E := by
    rw [radialUnion_E]
    exact Or.inr hh
  have hxh : x ∈ closure h ∩ Γ'.V := by rw [hcap]; simp
  obtain ⟨b₁, hb₁⟩ := exists_end_eq hγ he₀H hxH hxe₀
  obtain ⟨b₂, hb₂⟩ := exists_end_eq hγ hhH hxH hxh.1
  have hfin := finite_halfEdges (radialUnion hrad) γ x
  refine (one_lt_ncard hfin).mpr ⟨(e₀, b₁), ⟨he₀H, hb₁⟩, (h, b₂), ⟨hhH, hb₂⟩, fun he => ?_⟩
  have he' : e₀ = h := congrArg Prod.fst he
  exact edge_not_both hrad he₀ (he' ▸ hh)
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
include hmax in
theorem face_edge (hE : Γ.E.Nonempty) {p : Set S} (hp : p ∈ (radialUnion hrad).R) :
    ∃ e ∈ Γ.E, e ⊆ closure p ∧ (∀ e' ∈ Γ.E, e' ⊆ closure p → e' = e) ∧
      ∀ v ∈ Γ.V, v ∈ closure p → v ∈ closure e := by
  classical
  obtain ⟨y₀, -⟩ := region_nonempty hp
  have hne : Nonempty S := ⟨y₀⟩
  obtain ⟨r, hr, hpr⟩ := exists_region_of_sub hrad hp
  obtain ⟨γ, hγ⟩ := exists_edgePar (radialUnion hrad)
  obtain ⟨f, g, hf, hg, hfp, hgp, hall, hsides⟩ := hub_sides hrad hS hmax hE hr hp hpr
  have hsec : ∀ x : Γ.V, ∃ next ρ P W Q τ, IsSectors (radialUnion hrad) γ x.1 next ρ P W Q τ :=
    fun x => exists_sectors hS _ hγ
      (by rw [radialUnion_V]; exact radial_V hrad x.2) (two_half_edges hrad hS hmax hE hγ x.2)
  choose next ρ P W Q τ hs using hsec
  have hcor : ∀ x, IsCorners (radialUnion hrad) γ x.1 (next x) (ρ x) := fun x =>
    IsSectors.corners (hs x)
  have hsurj : ∀ x, Function.Surjective (next x) := fun x => next_surjective (hcor x)
  have hsidecl : ∀ x i, i.1.1 ⊆ closure (ρ x i) := fun x i => by
    obtain ⟨l, hl⟩ := hsurj x i
    have := IsCorners.right (hcor x) l
    rwa [hl] at this
  let Cand : Set S → Set S × Bool → Prop := fun s a =>
    ∃ (x : Γ.V) (φ i : halfEdges (radialUnion hrad) γ x.1), φ.1.1 = s ∧ i.1 = a ∧
      IsAdj (next x) (ρ x) p φ i
  have hcand : ∀ e ∈ Γ.E, e ⊆ closure p → ∀ b, Cand f (e, b) ∨ Cand g (e, b) := by
    intro e he hep b
    have heH : e ∈ (radialUnion hrad).E := by
      rw [radialUnion_E]
      exact Or.inl he
    have hxU : γ e (endOf b) ∈ Γ.U := Γ.closure_subset_U he (end_mem_closure hγ heH b)
    have hxV' : γ e (endOf b) ∈ Γ'.V := by
      have := end_mem_V hγ heH b
      rwa [radialUnion_V] at this
    have hxV : γ e (endOf b) ∈ Γ.V :=
      radial_inter hrad ▸ ⟨hxU, Γ'.V_subset_U hxV'⟩
    let x : Γ.V := ⟨_, hxV⟩
    let i : halfEdges (radialUnion hrad) γ x.1 := ⟨(e, b), heH, rfl⟩
    obtain ⟨φ, hφ, hφp, hadj⟩ := exists_adj hrad hS hmax hE hγ hxV (hs x) i he hp hep
    rcases hall _ hφ hφp with h | h
    · exact Or.inl ⟨x, φ, i, h, rfl, hadj⟩
    · exact Or.inr ⟨x, φ, i, h, rfl, hadj⟩
  have hunique : ∀ s ∈ Γ'.E, s ⊆ closure p → (∃ A₁ ∈ (radialUnion hrad).R,
      ∃ A₂ ∈ (radialUnion hrad).R, A₁ ≠ A₂ ∧ s ⊆ closure A₁ ∧ s ⊆ closure A₂) →
      ∃ b, ∀ a, Cand s a → a = b := by
    rintro s hs' - ⟨A₁, hA₁, A₂, hA₂, hne', h₁, h₂⟩
    by_cases hex : ∃ a, Cand s a
    · obtain ⟨a, x, φ, i, hφ, hia, hadj⟩ := hex
      refine ⟨a, ?_⟩
      rintro a' ⟨x', φ', i', hφ', hia', hadj'⟩
      obtain ⟨x₀, φ₀, -, huniq⟩ := spoke_half_unique hrad hS hs' hγ
      obtain ⟨e₁, e₂⟩ := huniq x φ hφ
      obtain ⟨e₃, e₄⟩ := huniq x' φ' hφ'
      subst e₁
      subst e₃
      have hφφ : φ' = φ := Subtype.ext (e₄.trans e₂.symm)
      subst hφφ
      rw [← hia, ← hia']
      exact congrArg Subtype.val (adj_unique (hcor _) hA₁ hA₂ hne' (hφ ▸ h₁) (hφ ▸ h₂) hadj' hadj)
    · exact ⟨(∅, false), fun a ha => (hex ⟨a, ha⟩).elim⟩
  have htwo : ∀ s ∈ Γ'.E, ∃ b₁ b₂, ∀ a, Cand s a → a = b₁ ∨ a = b₂ := by
    intro s hs'
    obtain ⟨x, φ, hφ, huniq⟩ := spoke_half_unique hrad hS hs' hγ
    refine ⟨(next x φ).1, (Function.surjInv (hsurj x) φ).1, ?_⟩
    rintro a ⟨x', φ', i, hφ', hia, hadj⟩
    obtain ⟨e₁, e₂⟩ := huniq x' φ' hφ'
    subst e₁
    have hφφ : φ' = φ := Subtype.ext e₂
    subst hφφ
    rcases hadj with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl (by rw [← hia, h])
    · refine Or.inr ?_
      rw [← hia]
      have : i = Function.surjInv (hsurj x') φ' :=
        IsCorners.inj (hcor x') (h.trans (Function.surjInv_eq (hsurj x') φ').symm)
      rw [this]
  have hbound : ∃ b₁ b₂ : Set S × Bool, ∀ e ∈ Γ.E, e ⊆ closure p → ∀ b : Bool,
      (e, b) = b₁ ∨ (e, b) = b₂ := by
    rcases hsides with rfl | hsides
    · obtain ⟨b₁, b₂, h⟩ := htwo f hf
      exact ⟨b₁, b₂, fun e he hep b => (hcand e he hep b).elim (h _) (h _)⟩
    · obtain ⟨b₁, h₁⟩ := hunique f hf hfp (hsides f (Or.inl rfl))
      obtain ⟨b₂, h₂⟩ := hunique g hg hgp (hsides g (Or.inr rfl))
      exact ⟨b₁, b₂, fun e he hep b => (hcand e he hep b).elim (fun h => Or.inl (h₁ _ h))
        fun h => Or.inr (h₂ _ h)⟩
  obtain ⟨b₁, b₂, hb⟩ := hbound
  have huniq : ∀ e ∈ Γ.E, e ⊆ closure p → ∀ e' ∈ Γ.E, e' ⊆ closure p → e' = e := by
    intro e he hep e' he' hep'
    rcases hb e he hep false with h₁ | h₁ <;> rcases hb e he hep true with h₂ | h₂ <;>
      rcases hb e' he' hep' false with h₃ | h₃
    all_goals first
      | exact absurd (Prod.ext_iff.mp (h₁.trans h₂.symm)).2 (by simp)
      | exact congrArg Prod.fst (h₃.trans h₁.symm)
      | exact congrArg Prod.fst (h₃.trans h₂.symm)
  obtain ⟨x, φ, hφ, -⟩ := spoke_half_unique hrad hS hf hγ
  have hφΓ' : φ.1.1 ∈ Γ'.E := hφ ▸ hf
  obtain ⟨j, hj⟩ := hsurj x φ
  have hexists : ∃ e ∈ Γ.E, e ⊆ closure p := by
    rcases IsCorners.sides (hcor x) j p hp (by rw [hj, hφ]; exact hfp) with h | h
    · rcases corner_alternates hrad hS hmax hE hγ x.2 (hs x) j with ⟨-, h₂⟩ | ⟨h₁, -⟩
      · exact (edge_not_both hrad (hj ▸ h₂) hφΓ').elim
      · exact ⟨_, h₁, h ▸ hsidecl x j⟩
    · rw [hj] at h
      rcases corner_alternates hrad hS hmax hE hγ x.2 (hs x) φ with ⟨-, h₂⟩ | ⟨h₁, -⟩
      · exact ⟨_, h₂, h ▸ IsCorners.left (hcor x) φ⟩
      · exact (edge_not_both hrad h₁ hφΓ').elim
  obtain ⟨e, he, hep⟩ := hexists
  refine ⟨e, he, hep, fun e' he' hep' => huniq e he hep e' he' hep', ?_⟩
  intro v hv hvp
  let z : Γ.V := ⟨v, hv⟩
  obtain ⟨k, rfl⟩ := IsCorners.all (hcor z) p hp hvp
  have hkcl : ∀ i : halfEdges (radialUnion hrad) γ z.1, v ∈ closure i.1.1 := fun i => by
    have := end_mem_closure hγ i.2.1 i.1.2
    rwa [i.2.2] at this
  rcases corner_alternates hrad hS hmax hE hγ hv (hs z) k with ⟨-, h₂⟩ | ⟨h₁, -⟩
  · have := huniq e he hep _ h₂ (IsCorners.left (hcor z) k)
    exact this ▸ hkcl (next z k)
  · have := huniq e he hep _ h₁ (hsidecl z k)
    exact this ▸ hkcl k
def faceUnion (Γ Γ' : Drawing S) (hrad : PreRad (PaintingOrDrawing.drawing Γ) Γ') (s e : Set S) :
    Set S :=
  e ∪ ⋃ p ∈ {p ∈ (radialUnion hrad).R | p ⊆ s ∧ e ⊆ closure p}, p
omit [T2Space S] [ConnectedSpace S] in
theorem region_sub_of_mem {s p : Set S} (hs : s ∈ Γ'.R) (hp : p ∈ (radialUnion hrad).R) {y : S}
    (hy : y ∈ closure p) (hys : y ∈ s) : p ⊆ s := by
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  obtain ⟨z, hzs, hzp⟩ := mem_closure_iff.mp hy s (region_isOpen hs) hys
  refine subset_region hs (region_isPreconnected hp) ?_ hzp hzs
  exact disjoint_left.mpr fun w hw h => region_subset hp hw (Or.inr h)
omit [T2Space S] [ConnectedSpace S] in
theorem edge_sub_of_closure {s e : Set S} (hs : s ∈ Γ'.R) (he : e ∈ Γ.E) {y : S} (hye : y ∈ e)
    (hys : y ∈ closure s) : e ⊆ s := by
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  have hyU : y ∉ Γ'.U := disjoint_left.mp (edge_disjoint hrad he) hye
  obtain ⟨s', hs', hys'⟩ := exists_region_of_notMem hyU
  obtain ⟨z, hz', hz⟩ := mem_closure_iff.mp hys s' (region_isOpen hs') hys'
  obtain rfl : s' = s := region_eq_of_mem hs' hs hz' hz
  exact subset_region hs' he.2.2.1.isConnected.isPreconnected (edge_disjoint hrad he) hye hys'
omit [ConnectedSpace S] in
theorem isOpen_faceUnion {s e : Set S} (hs : s ∈ Γ'.R) (he : e ∈ Γ.E) (hes : e ⊆ s) :
    IsOpen (faceUnion Γ Γ' hrad s e) := by
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  have heH : e ∈ (radialUnion hrad).E := by
    rw [radialUnion_E]
    exact Or.inl he
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro y (hy | hy)
  · obtain ⟨W, A₁, A₂, hW, hyW, hWU, hsub, hc₁, hc₂, hd₁, hd₂, hcl₁, hcl₂⟩ :=
      exists_edge_sides hS (radialUnion hrad) heH hy
    refine Filter.mem_of_superset (hW.mem_nhds hyW) fun z hz => ?_
    by_cases hzU : z ∈ (radialUnion hrad).U
    · exact Or.inl (hWU ⟨hz, hzU⟩)
    refine Or.inr ?_
    have hside : ∀ A : Set S, IsPreconnected A → Disjoint A (radialUnion hrad).U →
        e ∩ W ⊆ closure A → z ∈ A → z ∈ ⋃ p ∈ {p ∈ (radialUnion hrad).R | p ⊆ s ∧ e ⊆ closure p}, p := by
      intro A hA hd hcl hzA
      obtain ⟨p, hp, hzp⟩ := exists_region_of_notMem hzU
      have hAp : A ⊆ p := subset_region hp hA hd hzA hzp
      have hyp : y ∈ closure p := closure_mono hAp (hcl ⟨hy, hyW⟩)
      have hpe := edge_subset_closure_of_incident hS heH hp ⟨y, hy, hyp⟩
      exact mem_iUnion₂.mpr ⟨p, ⟨hp, region_sub_of_mem hrad hS hs hp hyp (hes hy), hpe⟩, hzp⟩
    rcases hsub ⟨hz, hzU⟩ with h | h
    · exact hside A₁ hc₁ hd₁ hcl₁ h
    · exact hside A₂ hc₂ hd₂ hcl₂ h
  · obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.mp hy
    refine Filter.mem_of_superset ((region_isOpen hp.1).mem_nhds hyp) fun z hz => ?_
    exact Or.inr (mem_iUnion₂.mpr ⟨p, hp, hz⟩)
include hmax in
theorem region_eq_faceUnion (hE : Γ.E.Nonempty) {s e : Set S} (hs : s ∈ Γ'.R) (he : e ∈ Γ.E)
    (hes : e ⊆ s) : s ⊆ faceUnion Γ Γ' hrad s e := by
  classical
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  let Rest : Set S := ⋃ f ∈ {f ∈ Γ.E | f ⊆ s ∧ f ≠ e}, faceUnion Γ Γ' hrad s f
  have hRest : IsOpen Rest := isOpen_biUnion fun f hf => isOpen_faceUnion hrad hS hs hf.1 hf.2.1
  have hcover : s ⊆ faceUnion Γ Γ' hrad s e ∪ Rest := by
    have hedge : ∀ f ∈ Γ.E, f ⊆ s → ∀ y ∈ f, y ∈ faceUnion Γ Γ' hrad s e ∪ Rest := by
      intro f hf hfs y hy
      by_cases hfe : f = e
      · exact Or.inl (Or.inl (hfe ▸ hy))
      · exact Or.inr (mem_iUnion₂.mpr ⟨f, ⟨hf, hfs, hfe⟩, Or.inl hy⟩)
    intro y hy
    have hyU' : y ∉ Γ'.U := region_subset hs hy
    by_cases hyU : y ∈ Γ.U
    · have hyV : y ∉ Γ.V := fun h => hyU' (Γ'.V_subset_U (radial_V hrad h))
      rw [Γ.U_eq] at hyU
      rcases hyU with h | hyE
      · exact (hyV h).elim
      obtain ⟨f, hf, hyf'⟩ := mem_iUnion₂.mp hyE
      have hyf : y ∈ f := (Γ.closure_diff_V hf).subset ⟨hyf', hyV⟩
      exact hedge f hf (edge_sub_of_closure hrad hS hs hf hyf (subset_closure hy)) y hyf
    · have hyH : y ∉ (radialUnion hrad).U := fun h => h.elim hyU hyU'
      obtain ⟨p, hp, hyp⟩ := exists_region_of_notMem hyH
      have hps := region_sub_of_mem hrad hS hs hp (subset_closure hyp) hy
      obtain ⟨f, hf, hfp, -⟩ := face_edge hrad hS hmax hE hp
      obtain ⟨q, hq⟩ := hf.1
      have hfs : f ⊆ s := edge_sub_of_closure hrad hS hs hf hq (closure_mono hps (hfp hq))
      by_cases hfe : f = e
      · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨p, ⟨hp, hps, hfe ▸ hfp⟩, hyp⟩))
      · exact Or.inr (mem_iUnion₂.mpr ⟨f, ⟨hf, hfs, hfe⟩, Or.inr (mem_iUnion₂.mpr
          ⟨p, ⟨hp, hps, hfp⟩, hyp⟩)⟩)
  have hdisj : Disjoint (faceUnion Γ Γ' hrad s e) Rest := by
    refine disjoint_left.mpr ?_
    intro y hy hy'
    obtain ⟨f, ⟨hf, -, hfe⟩, hyf⟩ := mem_iUnion₂.mp hy'
    have heH : e ⊆ (radialUnion hrad).U := fun z hz => Or.inl (Γ.closure_subset_U he (subset_closure hz))
    have hfH : f ⊆ (radialUnion hrad).U := fun z hz => Or.inl (Γ.closure_subset_U hf (subset_closure hz))
    rcases hy with hy | hy <;> rcases hyf with hyf | hyf
    · exact hfe (Γ.edge_eq_of_mem hf he hyf hy)
    · obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.mp hyf
      exact region_subset hp.1 hyp (heH hy)
    · obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.mp hy
      exact region_subset hp.1 hyp (hfH hyf)
    · obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.mp hy
      obtain ⟨p', hp', hyp'⟩ := mem_iUnion₂.mp hyf
      obtain rfl : p = p' := region_eq_of_mem hp.1 hp'.1 hyp hyp'
      obtain ⟨g, -, -, hg, -⟩ := face_edge hrad hS hmax hE hp.1
      exact hfe ((hg f hf hp'.2.2).trans (hg e he hp.2.2).symm)
  obtain ⟨y, hy⟩ := he.1
  exact (region_isPreconnected hs).subset_left_of_subset_union
    (isOpen_faceUnion hrad hS hs he hes) hRest hdisj hcover ⟨y, hes hy, Or.inl hy⟩
include hmax in
theorem regionFacts_of_radial (hE : Γ.E.Nonempty) :
    RegionFacts (PaintingOrDrawing.drawing Γ) Γ' := by
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨y, hyO⟩ := region_nonempty hs
    obtain ⟨z, hzs, hzU⟩ := exists_notMem_U (Γ := radialUnion hrad) hS
      (region_isOpen hs) ⟨y, hyO⟩
    obtain ⟨p, hp, hzp⟩ := exists_region_of_notMem hzU
    have hps := region_sub_of_mem hrad hS hs hp (subset_closure hzp) hzs
    obtain ⟨e, he, hep, -⟩ := face_edge hrad hS hmax hE hp
    obtain ⟨q, hq⟩ := he.1
    exact ⟨e, he, edge_sub_of_closure hrad hS hs he hq (closure_mono hps (hep hq))⟩
  · intro s hs e he f hf hes hfs
    obtain ⟨y, hy⟩ := hf.1
    have hyU : y ∉ (radialUnion hrad).R.sUnion := by
      rintro ⟨p, hp, hyp⟩
      exact region_subset hp hyp (Or.inl (Γ.closure_subset_U hf (subset_closure hy)))
    rcases region_eq_faceUnion hrad hS hmax hE hs he hes (hfs hy) with h | h
    · exact Γ.edge_eq_of_mem he hf h hy
    · obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.mp h
      exact (hyU ⟨p, hp.1, hyp⟩).elim
  · intro s hs e he hes v hv hvs
    have hfin := finite_R hS (radialUnion hrad)
    have hsub : s ⊆ e ∪ ⋃ p ∈ {p ∈ (radialUnion hrad).R | p ⊆ s ∧ e ⊆ closure p}, p :=
      region_eq_faceUnion hrad hS hmax hE hs he hes
    have hcl := closure_mono hsub hvs
    rw [closure_union, ((hfin.subset fun _ h => h.1).closure_biUnion _)] at hcl
    rcases hcl with h | h
    · exact h
    · obtain ⟨p, hp, hvp⟩ := mem_iUnion₂.mp h
      obtain ⟨e', -, -, hu, hv'⟩ := face_edge hrad hS hmax hE hp.1
      rw [hu e he hp.2.2]
      exact hv' v hv hvp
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
variable [T2Space S] [ConnectedSpace S] {Γ : Painting S} {Γ' : Drawing S}
theorem regionFacts_of_painting (hrad : PreRad (PaintingOrDrawing.painting Γ) Γ')
    (hmax : RadMax (PaintingOrDrawing.painting Γ) Γ') (hS : IsClosedSurface S) (hE : (PaintingOrDrawing.painting Γ).E.Nonempty) :
    RegionFacts (PaintingOrDrawing.painting Γ) Γ' := by
  classical
  by_cases hfree : ∃ e ∈ Γ.E, closure e ∩ Γ.V = ∅
  · obtain ⟨e, he, hf⟩ := hfree
    exact regionFacts_of_free_cell hS hrad he hf
  have hv : ∀ e ∈ Γ.E, (closure e ∩ Γ.V).Nonempty := fun e he => by
    by_contra h
    exact hfree ⟨e, he, not_nonempty_iff_eq_empty.mp h⟩
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  obtain ⟨e₀, he₀⟩ := hE
  obtain ⟨y₀, -⟩ := he₀.1
  have hneS : Nonempty S := ⟨y₀⟩
  have hU : IsClosed Γ.U := cell_isClosed_U hrad
  obtain ⟨c, K, hst⟩ := exists_cellStars (Γ := Γ)
  obtain ⟨G, hG⟩ := exists_star_drawing hrad hst hS
  have hbd : ∀ e ∈ Γ.E, Γ.V ∩ closure e ⊆ discBd (closure e) := fun e he x hx =>
    Cell.closure_inter_V_subset hS he ⟨hx.2, hx.1⟩
  obtain ⟨D, hDU, hDV⟩ := exists_boundary_drawing hS hU Γ.finite_V Subset.rfl fun e he => by
    obtain ⟨x, hx, hxV⟩ := hv e he
    exact ⟨x, hxV, hbd e he ⟨hxV, hx⟩⟩
  have hDR : D.R = Γ.R ∪ cellInt '' Γ.E :=
    boundary_R hS hrad.1.2 Subset.rfl Γ.V_subset_U hbd hDU
  have hGrad := radial_of_stars hrad hst hS hG hDU hDV hv hmax hDR
  have hedge : ∀ x ∈ D.U, x ∉ D.V → ∃ a ∈ D.E, x ∈ a := fun x hx hn =>
    exists_mem_arcComponent ⟨hx, hn⟩
  have hDE : D.E.Nonempty := by
    have hinf := infinite_of_isOArc (Cell.isClosedDisc_closure he₀).isOArc_discBd
    obtain ⟨x, hx, hn⟩ := hinf.exists_notMem_finite Γ.finite_V
    have hxD : x ∈ D.U := by
      rw [hDU]
      exact Or.inr (mem_iUnion₂.mpr ⟨e₀, he₀, hx⟩)
    obtain ⟨a, ha, -⟩ := hedge x hxD (hDV ▸ hn)
    exact ⟨a, ha⟩
  obtain ⟨hf₁, hf₂, hf₃⟩ := regionFacts_of_radial ⟨hGrad.1, hGrad.2.1⟩ hS hGrad.2.2 hDE
  have hf₁' : ∀ s ∈ G.R, ∃ a ∈ D.E, a ⊆ s := hf₁
  have hf₂' : ∀ s ∈ G.R, ∀ a ∈ D.E, ∀ b ∈ D.E, a ⊆ s → b ⊆ s → a = b := hf₂
  have hf₃' : ∀ s ∈ G.R, ∀ a ∈ D.E, a ⊆ s → ∀ v ∈ D.V, v ∈ closure s → v ∈ closure a := hf₃
  have hDUsub : D.U ⊆ Γ.U := D_U_subset hrad hDU
  have hUU' : Γ.U ∩ Γ'.U = Γ.V := hrad.2.1
  have hcellV : ∀ e ∈ Γ.E, Disjoint e Γ.V := fun e he =>
    disjoint_left.mpr fun x hx h => (he.2.1 hx).2 h
  have hcell : ∀ a ∈ D.E, ∃ e ∈ Γ.E, a ⊆ e := by
    intro a ha
    have hsub : a ⊆ Γ.U \ Γ.V := fun x hx => by
      have h := ha.2.1 hx
      exact ⟨hDUsub h.1, fun hV => h.2 (hDV.symm.subset hV)⟩
    obtain ⟨x, hx⟩ := ha.1
    obtain ⟨e, he, hxe⟩ := exists_mem_arcComponent (hsub hx)
    refine ⟨e, he, ?_⟩
    have hu : IsPathConnected (e ∪ a) := he.2.2.1.union ha.2.2.1 ⟨x, hxe, hx⟩
    have := he.2.2.2 _ (union_subset he.2.1 hsub) hu subset_union_left
    exact this ▸ subset_union_right
  have hG_U : Γ'.U ⊆ G.U := fun x hx => hG.U ▸ Or.inl hx
  have hVG : Γ.V ⊆ G.U := fun x hx => hG_U (Γ'.V_subset_U (hrad.2.2.1 hx))
  have hadis : ∀ a ∈ D.E, Disjoint a G.U := fun a ha =>
    edge_disjoint ⟨hGrad.1, hGrad.2.1⟩ ha
  have hcellU' : ∀ e ∈ Γ.E, Disjoint e Γ'.U := fun e he =>
    disjoint_left.mpr fun x hx h => disjoint_left.mp (hcellV e he) hx
      (hUU'.subset ⟨(he.2.1 hx).1, h⟩)
  have hcross : ∀ p ∈ G.R, ∀ a ∈ D.E, a ⊆ p → ∀ e ∈ Γ.E, a ⊆ e → ∀ f ∈ Γ.E, f ≠ e →
      Disjoint f p := by
    intro p hp a ha hap e he hae f hf hfe
    refine disjoint_left.mpr fun x hxf hxp => ?_
    obtain ⟨z, hz⟩ := ha.1
    have hd := Cell.isClosedDisc_closure hf
    have hsep : Disjoint a (closure f) := by
      refine disjoint_left.mpr fun y hya hyf => ?_
      have hyV : y ∉ Γ.V := disjoint_left.mp (hcellV e he) (hae hya)
      have hyf' : y ∈ f := Cell.closure_sdiff_V hS hU hf ▸ (⟨hyf, hyV⟩ : y ∈ closure f \ Γ.V)
      exact hfe (arcComponent_eq hf he hyf' (hae hya))
    have hmeet : ∃ y ∈ p, y ∈ discBd (closure f) := by
      by_contra hno
      push Not at hno
      have hxint : x ∈ cellInt f := ⟨subset_closure hxf, hno x hxp⟩
      have hsub : p ⊆ cellInt f ∪ (closure f)ᶜ := fun y hy => by
        by_cases hyf : y ∈ closure f
        · exact Or.inl ⟨hyf, hno y hy⟩
        · exact Or.inr hyf
      have hin := (region_isPreconnected hp).subset_left_of_subset_union
        (isOpenDisc_interior hS hd).1 isClosed_closure.isOpen_compl
        (disjoint_left.mpr fun y hy h => h hy.1) hsub ⟨x, hxp, hxint⟩
      exact disjoint_left.mp hsep hz (hin (hap hz)).1
    obtain ⟨y, hyp, hyb⟩ := hmeet
    have hyU : y ∉ G.U := region_subset hp hyp
    have hyV : y ∉ Γ.V := fun h => hyU (hVG h)
    have hyD : y ∈ D.U := by
      rw [hDU]
      exact Or.inr (mem_iUnion₂.mpr ⟨f, hf, hyb⟩)
    obtain ⟨b, hb, hyb'⟩ := hedge y hyD (hDV ▸ hyV)
    have hbp : b ⊆ p := subset_region hp hb.2.2.1.isConnected.isPreconnected (hadis b hb) hyb' hyp
    obtain rfl : a = b := hf₂' p hp a ha b hb hap hbp
    have hyf : y ∈ f := Cell.closure_sdiff_V hS hU hf ▸
      (⟨discBd_subset _ hyb, hyV⟩ : y ∈ closure f \ Γ.V)
    exact disjoint_left.mp hsep hyb' (subset_closure hyf)
  let Y : Set S → Set S → Set S := fun s e =>
    e ∪ ⋃ p ∈ {p ∈ G.R | p ⊆ s ∧ ∃ a ∈ D.E, a ⊆ p ∧ a ⊆ e}, p
  have hregsub : ∀ s ∈ Γ'.R, ∀ p ∈ G.R, ∀ x ∈ p, x ∈ s → p ⊆ s := fun s hs p hp x hxp hxs =>
    subset_region hs (region_isPreconnected hp)
      (disjoint_left.mpr fun y hy h => region_subset hp hy (hG_U h)) hxp hxs
  have hopen : ∀ s ∈ Γ'.R, ∀ e ∈ Γ.E, e ⊆ s → IsOpen (Y s e) := by
    intro s hs e he hes
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro y (hy | hy)
    · by_cases hyb : y ∈ discBd (closure e)
      · have hyV : y ∉ Γ.V := disjoint_left.mp (hcellV e he) hy
        have hyD : y ∈ D.U := by
          rw [hDU]
          exact Or.inr (mem_iUnion₂.mpr ⟨e, he, hyb⟩)
        obtain ⟨b, hb, hyb'⟩ := hedge y hyD (hDV ▸ hyV)
        obtain ⟨p, hp, hyp⟩ := exists_region_of_notMem (disjoint_left.mp (hadis b hb) hyb')
        have hbp : b ⊆ p :=
          subset_region hp hb.2.2.1.isConnected.isPreconnected (hadis b hb) hyb' hyp
        obtain ⟨e', he', hbe'⟩ := hcell b hb
        obtain rfl : e' = e := arcComponent_eq he' he (hbe' hyb') hy
        refine Filter.mem_of_superset ((region_isOpen hp).mem_nhds hyp) fun z hz => ?_
        exact Or.inr (mem_iUnion₂.mpr ⟨p, ⟨hp, hregsub s hs p hp y hyp (hes hy), b, hb, hbp, hbe'⟩, hz⟩)
      · have hO := (isOpenDisc_interior hS (Cell.isClosedDisc_closure he)).1
        refine Filter.mem_of_superset (hO.mem_nhds ⟨subset_closure hy, hyb⟩) fun z hz => ?_
        have hzV : z ∉ Γ.V := disjoint_left.mp (cellInt_disjoint_V hS he) hz
        exact Or.inl (Cell.closure_sdiff_V hS hU he ▸ (⟨hz.1, hzV⟩ : z ∈ closure e \ Γ.V))
    · obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.mp hy
      exact Filter.mem_of_superset ((region_isOpen hp.1).mem_nhds hyp) fun z hz =>
        Or.inr (mem_iUnion₂.mpr ⟨p, hp, hz⟩)
  have hdisj : ∀ s, ∀ e ∈ Γ.E, ∀ f ∈ Γ.E, f ≠ e → Disjoint (Y s f) (Y s e) := by
    intro s e he f hf hfe
    refine disjoint_left.mpr ?_
    rintro x (hx | hx) (hy | hy)
    · exact hfe (arcComponent_eq hf he hx hy)
    · obtain ⟨p, ⟨hp, -, a, ha, hap, hae⟩, hxp⟩ := mem_iUnion₂.mp hy
      exact disjoint_left.mp (hcross p hp a ha hap e he hae f hf hfe) hx hxp
    · obtain ⟨p, ⟨hp, -, a, ha, hap, haf⟩, hxp⟩ := mem_iUnion₂.mp hx
      exact disjoint_left.mp (hcross p hp a ha hap f hf haf e he hfe.symm) hy hxp
    · obtain ⟨p, ⟨hp, -, a, ha, hap, haf⟩, hxp⟩ := mem_iUnion₂.mp hx
      obtain ⟨q, ⟨hq, -, b, hb, hbq, hbe⟩, hxq⟩ := mem_iUnion₂.mp hy
      obtain rfl : p = q := region_eq_of_mem hp hq hxp hxq
      obtain rfl := hf₂' p hp a ha b hb hap hbq
      obtain ⟨z, hz⟩ := ha.1
      exact hfe (arcComponent_eq hf he (haf hz) (hbe hz))
  have hstarU : G.U ⊆ Γ'.U ∪ Γ.U := by
    rw [hG.U]
    refine union_subset_union_right _ (iUnion₂_subset fun t ht => ?_)
    have hb := Cell.closure_inter_V_subset hS ht.1 ⟨ht.2.2, ht.2.1⟩
    exact (star_subset_closure hst ht.1 hb).trans (closure_subset_cell_U hrad ht.1)
  have hcover : ∀ s ∈ Γ'.R, ∀ x ∈ s, ∃ e ∈ Γ.E, e ⊆ s ∧ x ∈ Y s e := by
    intro s hs x hx
    have hxU' : x ∉ Γ'.U := region_subset hs hx
    by_cases hxU : x ∈ Γ.U
    · rcases Cell.mem_V_or_cell Γ hxU with h | ⟨e, he, hxe⟩
      · exact (hxU' (Γ'.V_subset_U (hrad.2.2.1 h))).elim
      · exact ⟨e, he, subset_region hs he.2.2.1.isConnected.isPreconnected (hcellU' e he) hxe hx,
          Or.inl hxe⟩
    · have hxG : x ∉ G.U := fun h => (hstarU h).elim hxU' hxU
      obtain ⟨p, hp, hxp⟩ := exists_region_of_notMem hxG
      have hps := hregsub s hs p hp x hxp hx
      obtain ⟨a, ha, hap⟩ := hf₁' p hp
      obtain ⟨e, he, hae⟩ := hcell a ha
      obtain ⟨z, hz⟩ := ha.1
      refine ⟨e, he, subset_region hs he.2.2.1.isConnected.isPreconnected (hcellU' e he) (hae hz)
        (hps (hap hz)), Or.inr (mem_iUnion₂.mpr ⟨p, ⟨hp, hps, a, ha, hap, hae⟩, hxp⟩)⟩
  have hfill : ∀ s ∈ Γ'.R, ∀ e ∈ Γ.E, e ⊆ s → s ⊆ Y s e := by
    intro s hs e he hes
    let Rest : Set S := ⋃ f ∈ {f ∈ Γ.E | f ⊆ s ∧ f ≠ e}, Y s f
    have hRest : IsOpen Rest := isOpen_biUnion fun f hf => hopen s hs f hf.1 hf.2.1
    have hcov : s ⊆ Y s e ∪ Rest := by
      intro x hx
      obtain ⟨f, hf, hfs, hxf⟩ := hcover s hs x hx
      by_cases hfe : f = e
      · exact Or.inl (hfe ▸ hxf)
      · exact Or.inr (mem_iUnion₂.mpr ⟨f, ⟨hf, hfs, hfe⟩, hxf⟩)
    have hd : Disjoint (Y s e) Rest := by
      refine disjoint_left.mpr fun x hx hx' => ?_
      obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp hx'
      exact disjoint_left.mp (hdisj s e he f hf.1 hf.2.2) hxf hx
    obtain ⟨y, hy⟩ := he.1
    exact (region_isPreconnected hs).subset_left_of_subset_union (hopen s hs e he hes) hRest hd hcov
      ⟨y, hes hy, Or.inl hy⟩
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨x, hx⟩ := region_nonempty hs
    obtain ⟨e, he, hes, -⟩ := hcover s hs x hx
    exact ⟨e, he, hes⟩
  · intro s hs e he f hf hes hfs
    by_contra hef
    obtain ⟨y, hy⟩ := (show f ∈ Γ.E from hf).1
    exact disjoint_left.mp (hdisj s e he f hf (Ne.symm hef)) (Or.inl hy)
      (hfill s hs e he hes (hfs hy))
  · intro s hs e he hes v hvV hvs
    have hfin := finite_R hS G
    have hcl := closure_mono (hfill s hs e he hes) hvs
    change v ∈ closure (e ∪ ⋃ p ∈ {p ∈ G.R | p ⊆ s ∧ ∃ a ∈ D.E, a ⊆ p ∧ a ⊆ e}, p) at hcl
    rw [closure_union, ((hfin.subset fun _ h => h.1).closure_biUnion _)] at hcl
    rcases hcl with h | h
    · exact h
    · obtain ⟨p, ⟨hp, -, a, ha, hap, hae⟩, hvp⟩ := mem_iUnion₂.mp h
      exact closure_mono hae (hf₃' p hp a ha hap v (hDV.symm.subset hvV) hvp)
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
namespace GraphMinor.Surface
open Set Topology Function

noncomputable def ee (x : ℝ) : Circle := Circle.exp (2 * Real.pi * x)
theorem continuous_ee : Continuous ee := by
  unfold ee
  fun_prop
theorem ee_eq_iff {x y : ℝ} : ee x = ee y ↔ ∃ m : ℤ, x = y + m := by
  have hpi := Real.pi_pos
  unfold ee
  rw [Circle.exp_eq_exp]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have : 2 * Real.pi * x = 2 * Real.pi * (y + m) := by rw [hm]; ring
    exact mul_left_cancel₀ (by positivity) this
  · rintro ⟨m, rfl⟩
    exact ⟨m, by ring⟩
theorem ee_surjective : Surjective ee := fun z => by
  have hpi := Real.pi_pos
  refine ⟨Complex.arg z / (2 * Real.pi), ?_⟩
  unfold ee
  rw [mul_div_cancel₀ _ (by positivity)]
  exact Circle.exp_arg z
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric

section dense
variable {S : Type} [TopologicalSpace S]
theorem mem_closure_compl_bd {x : S} (hx : IsManifoldPoint x) : x ∈ closure (bd S)ᶜ := by
  obtain ⟨U, O, j, k, hU, hO, hxU, hj, hk, hm, hk', hl, hr⟩ := hx.exists_chart
  rw [_root_.mem_closure_iff]
  intro N hN hxN
  have hcw : ContinuousWithinAt k (O ∩ halfPlane) (j x) := hk _ (hm hxU)
  have hA : U ∩ N ∈ 𝓝 (k (j x)) := by
    rw [hl hxU]
    exact (hU.inter hN).mem_nhds ⟨hxU, hxN⟩
  have h1 := hcw hA
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhdsWithin_iff.mp h1
  obtain ⟨ρ', hρ', hball'⟩ := Metric.isOpen_iff.mp hO _ (hm hxU).1
  let r : ℝ := min ρ ρ' / 2
  have hr0 : 0 < r := by positivity
  have hr1 : r < ρ := by
    have := min_le_left ρ ρ'
    simp only [r]
    linarith [lt_min hρ hρ']
  have hr2 : r < ρ' := by
    have := min_le_right ρ ρ'
    simp only [r]
    linarith [lt_min hρ hρ']
  let z : ℂ := j x + (r : ℂ)
  have hzd : dist z (j x) = r := by
    simp [z, dist_eq_norm, abs_of_pos hr0]
  have hzH : z ∈ O ∩ halfPlane := by
    refine ⟨hball' (by simpa [hzd] using hr2), ?_⟩
    have := (hm hxU).2
    have h' : 0 ≤ (j x).re := this
    show 0 ≤ (j x + (r : ℂ)).re
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  have hkz : k z ∈ U ∩ N := hball ⟨by simpa [hzd] using hr1, hzH⟩
  refine ⟨k z, hkz.2, ?_⟩
  have hre : 0 < (j (k z)).re := by
    rw [hr hzH]
    have h' : 0 ≤ (j x).re := (hm hxU).2
    simp only [z, Complex.add_re, Complex.ofReal_re]
    linarith
  exact fun hb => hb (isInteriorPoint_of_chart hU hO hj hk hm hk' hl hr hkz.1 hre)
end dense
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric

variable {S S' : Type} [TopologicalSpace S] [TopologicalSpace S'] [T2Space S'] {ψ : S' → S}
end GraphMinor.Surface
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval Metric

variable {S : Type} [TopologicalSpace S] {Γ Γ' : Drawing S} [T2Space S] [ConnectedSpace S]
  (hrad : PreRad (PaintingOrDrawing.drawing Γ) Γ') (hS : IsClosedSurface S)
  (hmax : RadMax (PaintingOrDrawing.drawing Γ) Γ')
include hrad hS
include hmax in
theorem exists_two_faces (hE : Γ.E.Nonempty) {e : Set S} (he : e ∈ Γ.E) :
    ∃ p ∈ (radialUnion hrad).R, ∃ q ∈ (radialUnion hrad).R, p ≠ q ∧ e ⊆ closure p ∧ e ⊆ closure q ∧
      ∀ p' ∈ (radialUnion hrad).R, e ⊆ closure p' → p' = p ∨ p' = q := by
  classical
  obtain ⟨y₀, hy₀⟩ := he.1
  have hne : Nonempty S := ⟨y₀⟩
  obtain ⟨γ, hγ⟩ := exists_edgePar (radialUnion hrad)
  have hsec : ∀ x : Γ.V, ∃ next ρ P W Q τ, IsSectors (radialUnion hrad) γ x.1 next ρ P W Q τ :=
    fun x => exists_sectors hS _ hγ
      (by rw [radialUnion_V]; exact radial_V hrad x.2) (two_half_edges hrad hS hmax hE hγ x.2)
  choose next ρ P W Q τ hs using hsec
  have hcor : ∀ x, IsCorners (radialUnion hrad) γ x.1 (next x) (ρ x) := fun x =>
    IsSectors.corners (hs x)
  have hsurj : ∀ x, Function.Surjective (next x) := fun x => next_surjective (hcor x)
  have hsidecl : ∀ x i, i.1.1 ⊆ closure (ρ x i) := fun x i => by
    obtain ⟨l, hl⟩ := hsurj x i
    have := IsCorners.right (hcor x) l
    rwa [hl] at this
  have heH : e ∈ (radialUnion hrad).E := by
    rw [radialUnion_E]
    exact Or.inl he
  have hend : ∀ b, γ e (endOf b) ∈ Γ.V := fun b => by
    have hxU : γ e (endOf b) ∈ Γ.U := Γ.closure_subset_U he (end_mem_closure hγ heH b)
    have hxV' : γ e (endOf b) ∈ Γ'.V := by
      have := end_mem_V hγ heH b
      rwa [radialUnion_V] at this
    exact radial_inter hrad ▸ ⟨hxU, Γ'.V_subset_U hxV'⟩
  let x : Γ.V := ⟨_, hend false⟩
  let y : Γ.V := ⟨_, hend true⟩
  let i : halfEdges (radialUnion hrad) γ x.1 := ⟨(e, false), heH, rfl⟩
  let i' : halfEdges (radialUnion hrad) γ y.1 := ⟨(e, true), heH, rfl⟩
  obtain ⟨l, hl⟩ := hsurj x i
  have hli : (next x l).1.1 = e := by rw [hl]
  refine ⟨ρ x i, IsCorners.region (hcor x) i, ρ x l, IsCorners.region (hcor x) l, ?_, hsidecl x i, ?_, ?_⟩
  rotate_left
  · have := IsCorners.left (hcor x) l
    rwa [hli] at this
  · intro p' hp' hep'
    rcases IsCorners.sides (hcor x) l p' hp' (by rw [hli]; exact hep') with h | h
    · exact Or.inr h
    · rw [hl] at h
      exact Or.inl h
  intro hpq
  set p := ρ x l with hp_def
  have hpR : p ∈ (radialUnion hrad).R := IsCorners.region (hcor x) l
  have hip : i.1.1 ⊆ closure p := hpq ▸ hsidecl x i
  have hspoke₁ : (next x i).1.1 ∈ Γ'.E := by
    rcases corner_alternates hrad hS hmax hE hγ x.2 (hs x) i with ⟨h₁, -⟩ | ⟨-, h₂⟩
    · exact (edge_not_both hrad he h₁).elim
    · exact h₂
  have hspoke₂ : l.1.1 ∈ Γ'.E := by
    rcases corner_alternates hrad hS hmax hE hγ x.2 (hs x) l with ⟨h₁, -⟩ | ⟨-, h₂⟩
    · exact h₁
    · exact (edge_not_both hrad he (by rw [← hli]; exact h₂)).elim
  have hcl₁ : (next x i).1.1 ⊆ closure p := by
    have := IsCorners.left (hcor x) i
    rwa [hpq] at this
  have hcl₂ : l.1.1 ⊆ closure p := hsidecl x l
  obtain ⟨r, hr, hpr⟩ := exists_region_of_sub hrad hpR
  obtain ⟨f, g, hf, hg, hfp, hgp, hall, hsides⟩ := hub_sides hrad hS hmax hE hr hpR hpr
  obtain ⟨φ, hφ, hφp, hadj⟩ := exists_adj hrad hS hmax hE hγ y.2 (hs y) i' he hpR hip
  have hadj₁ : IsAdj (next x) (ρ x) p (next x i) i := Or.inr ⟨rfl, hpq⟩
  have hadj₂ : IsAdj (next x) (ρ x) p l i := Or.inl ⟨hl, rfl⟩
  have hsame : ∀ (u : Γ.V) (φ a : halfEdges (radialUnion hrad) γ u.1)
      (m : halfEdges (radialUnion hrad) γ x.1), a.1 = (e, true) → φ.1.1 ∈ Γ'.E → φ.1.1 = m.1.1 →
      IsAdj (next u) (ρ u) p φ a →
      ∃ a' : halfEdges (radialUnion hrad) γ x.1, a'.1 = (e, true) ∧ IsAdj (next x) (ρ x) p m a' := by
    intro u φ a m ha hk hkm hadj
    obtain ⟨x₀, φ₀, -, huniq⟩ := spoke_half_unique hrad hS hk hγ
    obtain ⟨e₁, e₂⟩ := huniq u φ rfl
    obtain ⟨e₃, e₄⟩ := huniq x m hkm.symm
    have hux : u = x := e₁.trans e₃.symm
    subst hux
    have hk' : φ = m := Subtype.ext (e₂.trans e₄.symm)
    subst hk'
    exact ⟨a, ha, hadj⟩
  have hyx : ∀ (a : halfEdges (radialUnion hrad) γ x.1), a.1 = (e, true) → a ≠ i := by
    intro a ha hai
    have := congrArg (fun z : halfEdges (radialUnion hrad) γ x.1 => z.1.2) hai
    simp [ha, i] at this
  by_cases hφeq : next x i = l
  · 
    have hone : ∀ A ∈ (radialUnion hrad).R, l.1.1 ⊆ closure A → A = p := by
      intro A hA hAl
      rcases IsCorners.sides (hcor x) i A hA (by rw [hφeq]; exact hAl) with h | h
      · exact h.trans hpq
      · rw [hφeq] at h
        exact h
    by_cases hφl : φ.1.1 = l.1.1
    · obtain ⟨a, ha, hadj'⟩ := hsame y φ i' l rfl hφ hφl hadj
      rcases hadj' with ⟨h, -⟩ | ⟨h, -⟩
      · exact hyx a ha (h.symm.trans hl)
      · exact hyx a ha (IsCorners.inj (hcor x) (h.trans hφeq.symm))
    · have hfg : f ≠ g := by
        rintro rfl
        have h₁ := hall _ hspoke₂ hcl₂
        have h₂ := hall _ hφ hφp
        simp only [or_self] at h₁ h₂
        exact hφl (h₂.trans h₁.symm)
      have hsd := hsides.resolve_left hfg
      obtain ⟨A₁, hA₁, A₂, hA₂, hA, h₁, h₂⟩ := hsd _ (hall _ hspoke₂ hcl₂)
      exact hA ((hone A₁ hA₁ h₁).trans (hone A₂ hA₂ h₂).symm)
  · have hneq : (next x i).1.1 ≠ l.1.1 := by
      intro h
      obtain ⟨x₀, φ₀, -, huniq⟩ := spoke_half_unique hrad hS hspoke₁ hγ
      exact hφeq (Subtype.ext ((huniq x _ rfl).2.trans (huniq x l h.symm).2.symm))
    have hfg : f ≠ g := by
      rintro rfl
      have h₁ := hall _ hspoke₂ hcl₂
      have h₂ := hall _ hspoke₁ hcl₁
      simp only [or_self] at h₁ h₂
      exact hneq (h₂.trans h₁.symm)
    have hsd := hsides.resolve_left hfg
    have hcover : φ.1.1 = (next x i).1.1 ∨ φ.1.1 = l.1.1 := by
      rcases hall _ hφ hφp with h₀ | h₀ <;> rcases hall _ hspoke₁ hcl₁ with h₁ | h₁ <;>
        rcases hall _ hspoke₂ hcl₂ with h₂ | h₂
      all_goals first
        | exact Or.inl (h₀.trans h₁.symm)
        | exact Or.inr (h₀.trans h₂.symm)
        | exact (hneq (h₁.trans h₂.symm)).elim
    have key : ∀ m : halfEdges (radialUnion hrad) γ x.1, φ.1.1 = m.1.1 → m.1.1 ∈ Γ'.E →
        IsAdj (next x) (ρ x) p m i → False := by
      intro m hm hm' hadjm
      obtain ⟨a, ha, hadj'⟩ := hsame y φ i' m rfl hφ hm hadj
      obtain ⟨A₁, hA₁, A₂, hA₂, hA, h₁, h₂⟩ := hsd m.1.1 (hall _ hm' (hm ▸ hφp))
      exact hyx a ha (adj_unique (hcor x) hA₁ hA₂ hA h₁ h₂ hadj' hadjm)
    rcases hcover with h | h
    · exact key _ h hspoke₁ hadj₁
    · exact key _ h hspoke₂ hadj₂
include hmax in
theorem region_eq_two_faces (hE : Γ.E.Nonempty) {s e : Set S} (hs : s ∈ Γ'.R) (he : e ∈ Γ.E)
    (hes : e ⊆ s) :
    ∃ p ∈ (radialUnion hrad).R, ∃ q ∈ (radialUnion hrad).R, p ≠ q ∧ e ⊆ closure p ∧ e ⊆ closure q ∧
      s = p ∪ q ∪ e := by
  obtain ⟨p, hp, q, hq, hpq, hep, heq, hall⟩ := exists_two_faces hrad hS hmax hE he
  obtain ⟨y, hy⟩ := he.1
  refine ⟨p, hp, q, hq, hpq, hep, heq, subset_antisymm ?_ ?_⟩
  · intro x hx
    rcases region_eq_faceUnion hrad hS hmax hE hs he hes hx with h | h
    · exact Or.inr h
    · obtain ⟨p', ⟨hp', -, hc⟩, hxp'⟩ := mem_iUnion₂.mp h
      rcases hall p' hp' hc with rfl | rfl
      · exact Or.inl (Or.inl hxp')
      · exact Or.inl (Or.inr hxp')
  · refine union_subset (union_subset ?_ ?_) hes
    · exact region_sub_of_mem hrad hS hs hp (hep hy) (hes hy)
    · exact region_sub_of_mem hrad hS hs hq (heq hy) (hes hy)
end GraphMinor.GM11
end
section
namespace GraphMinor.GM14
open Set Topology Graph GraphMinor.Surface GraphMinor.GM10 GraphMinor.GM11
  Hypergraph

def GM11Theorem63Statement : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T1Space S],
    IsClosedSurface S → ConnectedSpace S →
    ∀ (Γ : PaintingOrDrawing S) (Γ' : Drawing S) (θ : ℕ)
      (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
      (ins : Drawing S → Set S),
      Γ.IsTwoCell → Γ.E.Nonempty → IsPretangle Γ.toHypergraph θ T → Γ.IsRespectful θ T →
      Γ.IsRadialDrawing Γ' → IsDerivedSlope Γ Γ' θ T ins →
      (∀ A B : Hypergraph S (Set S), Γ.toHypergraph.IsSeparation A B → separationOrder A B < θ →
        ((A, B) ∈ T ↔
          ∃ (k : ℕ) (C : Fin k → Drawing S),
            (∀ i : Fin k, (C i).IsCircuit ∧ (C i).IsSubdrawing Γ' ∧ (C i).length < 2 * θ ∧
              (C i).V ∩ Γ.V ⊆ (A ∩ B).vertexSet) ∧
            ∀ e ∈ A.edgeSet, ∃ i : Fin k, e ⊆ ins (C i))) ∧
      T = inducedPretangle Γ Γ' θ ins
end GraphMinor.GM14
end
section
namespace GraphMinor.GM11
open GraphMinor.Surface

theorem theorem_6_3_proof : GM14.GM11Theorem63Statement := by
  intro S _ _ hS hc Γ Γ' θ T ins _ hE hT _ hrad hd
  have : T2Space S := hS.2.1
  cases Γ with
  | drawing Γ =>
    exact theorem_6_3_of_regionFacts hS hT hrad.2.1 hd (regionFacts_of_radial ⟨hrad.1, hrad.2.1⟩ hS hrad.2.2 hE)
  | painting Γ =>
    exact theorem_6_3_of_regionFacts hS hT hrad.2.1 hd (regionFacts_of_painting ⟨hrad.1, hrad.2.1⟩ hrad.2.2 hS hE)
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval

variable {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] {Γ : Drawing S}
variable {k K : ℕ} {ins : Drawing S → Set S}
omit [T2Space S] [ConnectedSpace S] in
theorem mem_interSet_E_iff [T2Space S] {T e : Set S} : e ∈ (Γ.interSet T).E ↔ e ∈ Γ.E ∧ e ⊆ T := by
  change e ∈ (Γ.span _ _).E ↔ _
  rw [Γ.span_E]
  exact ⟨fun h => h.1, fun h => ⟨h, h.1⟩⟩
end GraphMinor.GM11
end
section
namespace GraphMinor.GM15
open Set Function Topology
open Graph SimpleGraph GraphMinor.Hypergraph Surface GM10 GM11 GM14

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
end GraphMinor.GM15
end
section
namespace GraphMinor.Surface
open Set Topology

variable {S : Type} [TopologicalSpace S]
theorem IsManifoldPoint.exists_half {x : S} (hx : IsManifoldPoint x) {N : Set S} (hN : IsOpen N) (hxN : x ∈ N) :
    ∃ V P : Set S, IsOpen V ∧ x ∈ V ∧ V ⊆ N ∧ P ⊆ V ∧ IsPreconnected P ∧ (∀ y ∈ P, IsInteriorPoint y) ∧ V ⊆ closure P := by
  obtain ⟨U, O, j, k, hU, hO, hxU, hj, hk, hm, hm', hl, hr⟩ := hx.exists_chart
  have hA : U ∩ N ∈ 𝓝 (k (j x)) := by
    rw [hl hxU]
    exact (hU.inter hN).mem_nhds ⟨hxU, hxN⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hk _ (hm hxU) hA)
  obtain ⟨ρ', hρ', hball'⟩ := Metric.isOpen_iff.mp hO _ (hm hxU).1
  let r : ℝ := min ρ ρ'
  have hr0 : 0 < r := lt_min hρ hρ'
  have sub1 : Metric.ball (j x) r ⊆ Metric.ball (j x) ρ := Metric.ball_subset_ball (min_le_left _ _)
  have sub2 : Metric.ball (j x) r ⊆ O := (Metric.ball_subset_ball (min_le_right _ _)).trans hball'
  let B : Set ℂ := Metric.ball (j x) r ∩ {z | 0 < z.re}
  have hBO : B ⊆ O ∩ halfPlane := fun z hz => ⟨sub2 hz.1, le_of_lt (show (0 : ℝ) < z.re from hz.2)⟩
  have hBc : Convex ℝ B := (convex_ball _ _).inter (convex_halfSpace_gt Complex.reLm.isLinear 0)
  have hV : IsOpen (U ∩ j ⁻¹' Metric.ball (j x) r) := hj.isOpen_inter_preimage hU Metric.isOpen_ball
  have hint : ∀ z ∈ B, IsInteriorPoint (k z) := fun z hz => by
    have h1 : k z ∈ U := hm' (hBO hz)
    refine isInteriorPoint_of_chart hU hO hj hk hm hm' hl hr h1 ?_
    rw [hr (hBO hz)]
    exact hz.2
  refine ⟨_, k '' B, hV, ⟨hxU, Metric.mem_ball_self hr0⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro y ⟨h1, h2⟩
    have h3 := hball ⟨sub1 h2, hm h1⟩
    rw [mem_preimage, hl h1] at h3
    exact h3.2
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨hm' (hBO hz), ?_⟩
    rw [mem_preimage, hr (hBO hz)]
    exact hz.1
  · exact hBc.isPreconnected.image _ (hk.mono hBO)
  · rintro _ ⟨z, hz, rfl⟩
    exact hint z hz
  · rintro y ⟨h1, h2⟩
    have hz : j y ∈ O ∩ halfPlane := hm h1
    have h3 : j y ∈ closure B := by
      have ht : Filter.Tendsto (fun ε : ℝ => j y + (ε : ℂ)) (𝓝[>] 0) (𝓝 (j y)) := by
        have : Continuous fun ε : ℝ => j y + (ε : ℂ) := by fun_prop
        have h4 := this.tendsto 0
        simp only [Complex.ofReal_zero, add_zero] at h4
        exact h4.mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto ht ?_
      have h5 := ht (Metric.isOpen_ball.mem_nhds h2)
      filter_upwards [h5, self_mem_nhdsWithin] with ε h6 h7
      refine ⟨h6, ?_⟩
      have h8 : 0 ≤ (j y).re := hz.2
      have h9 : 0 < ε := h7
      change 0 < (j y + (ε : ℂ)).re
      simp only [Complex.add_re, Complex.ofReal_re]
      linarith
    have h4 := (hk (j y) hz).mono hBO
    have := h4.mem_closure_image h3
    rwa [hl h1] at this
end GraphMinor.Surface
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval GraphMinor.Hypergraph

variable {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] {Γ Γ' : Drawing S}
noncomputable def perimN (Γ' : Drawing S) (s h : Set S) : ℕ :=
  open Classical in if ∃ r' ∈ Γ'.R, r' ≠ s ∧ Γ'.EdgeRegionIncident h r' then 1 else 2
theorem one_le_perimN (s h : Set S) : 1 ≤ perimN Γ' s h := by
  unfold perimN
  split_ifs <;> simp
section Generic
theorem spoke_half_eq (hnl : ∀ h ∈ Γ'.E, ∃ x y, x ≠ y ∧ closure h ∩ Γ'.V = {x, y}) {γ : Set S → I → S}
    (hγ : EdgePar Γ' γ) {h : Set S} (hh : h ∈ Γ'.E) {v : S} {b b' : Bool}
    (h₁ : γ h (endOf b) = v) (h₂ : γ h (endOf b') = v) : b = b' := by
  by_contra hne
  obtain ⟨x, y, hxy, hcap⟩ := hnl h hh
  have hall : ∀ c, γ h (endOf c) = v := fun c => by
    cases b <;> cases b' <;> cases c <;> simp_all
  have hxc : x ∈ closure h ∩ Γ'.V := by rw [hcap]; simp
  have hyc : y ∈ closure h ∩ Γ'.V := by rw [hcap]; simp
  obtain ⟨c₁, hc₁⟩ := exists_end_eq hγ hh hxc.2 hxc.1
  obtain ⟨c₂, hc₂⟩ := exists_end_eq hγ hh hyc.2 hyc.1
  exact hxy (by rw [← hc₁, ← hc₂, hall, hall])
theorem two_le_of_spoke (hS : IsClosedSurface S) (hnl : ∀ h ∈ Γ'.E, ∃ x y, x ≠ y ∧ closure h ∩ Γ'.V = {x, y})
    {s h₀ : Set S} (hs : s ∈ Γ'.R) {v : S} (hv' : v ∈ Γ'.V) (hvs : v ∈ closure s) (hh₀ : h₀ ∈ Γ'.E)
    (hvh₀ : v ∈ closure h₀) :
    ∃ T : Finset (Set S), (∀ h ∈ T, h ∈ Γ'.E ∧ h ⊆ closure s ∧ v ∈ closure h) ∧ 2 ≤ ∑ h ∈ T, perimN Γ' s h := by
  classical
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  obtain ⟨γ, hγ⟩ := exists_edgePar Γ'
  obtain ⟨b, hb⟩ := exists_end_eq hγ hh₀ hv' hvh₀
  have hfin : Finite (halfEdges Γ' γ v) := (finite_halfEdges Γ' γ v).to_subtype
  by_cases h2 : 2 ≤ Nat.card (halfEdges Γ' γ v)
  · obtain ⟨next, ρ, P, W, Q, τ, hsec⟩ := exists_sectors hS Γ' hγ hv' h2
    have hcor := IsSectors.corners hsec
    obtain ⟨k, rfl⟩ := IsCorners.all hcor s hs hvs
    obtain ⟨k', rfl⟩ := next_surjective hcor k
    have hne : next k' ≠ next (next k') := (IsSectors.next_ne hsec _).symm
    have hne' : (next k').1.1 ≠ (next (next k')).1.1 := fun h => by
      have h₁ := (next k').2.2
      have h₂ := (next (next k')).2.2
      rw [← h] at h₂
      have hbb := spoke_half_eq hnl hγ (next k').2.1 h₁ h₂
      exact hne (Subtype.ext (Prod.ext h hbb))
    have hc₁ := IsCorners.right hcor k'
    have hc₂ := IsCorners.left hcor (next k')
    have hv₁ : v ∈ closure (next k').1.1 := by
      have := end_mem_closure hγ (next k').2.1 (next k').1.2
      rwa [(next k').2.2] at this
    have hv₂ : v ∈ closure (next (next k')).1.1 := by
      have := end_mem_closure hγ (next (next k')).2.1 (next (next k')).1.2
      rwa [(next (next k')).2.2] at this
    refine ⟨{(next k').1.1, (next (next k')).1.1}, fun h hh => ?_, ?_⟩
    · rcases Finset.mem_insert.mp hh with rfl | hh
      · exact ⟨(next k').2.1, hc₁, hv₁⟩
      · obtain rfl := Finset.mem_singleton.mp hh
        exact ⟨(next (next k')).2.1, hc₂, hv₂⟩
    · rw [Finset.sum_pair hne']
      have := one_le_perimN (Γ' := Γ') (ρ (next k')) (next k').1.1
      have := one_le_perimN (Γ' := Γ') (ρ (next k')) (next (next k')).1.1
      omega
  · have hk : ∀ l : halfEdges Γ' γ v, l = ⟨(h₀, b), hh₀, hb⟩ := fun l => by
      have h1 : Nat.card (halfEdges Γ' γ v) ≤ 1 := by omega
      exact (Finite.card_le_one_iff_subsingleton.mp h1).elim _ _
    obtain ⟨Z, hZo, hvZ, hZ⟩ := exists_single_nbhd hS hγ _ hk
    have hone : ∀ r' ∈ Γ'.R, v ∈ closure r' → r' = s := fun r' hr' hvr' => by
      obtain ⟨y, hyZ, hyr'⟩ := mem_closure_iff.mp hvr' Z hZo hvZ
      obtain ⟨x, hxZ, hxs⟩ := mem_closure_iff.mp hvs Z hZo hvZ
      obtain ⟨A, hAc, hAd, hxA, hyA, -⟩ := hZ x hxZ (region_subset hs hxs) y hyZ (region_subset hr' hyr')
      exact region_eq_of_mem hr' hs hyr' (subset_region hs hAc hAd hxA hxs hyA)
    obtain ⟨r', hr', hh₀r'⟩ := exists_region_incident hS hh₀
    have hsub : closure h₀ ⊆ closure r' := closure_minimal hh₀r' isClosed_closure
    obtain rfl := hone r' hr' (hsub hvh₀)
    refine ⟨{h₀}, fun h hh => ?_, ?_⟩
    · obtain rfl := Finset.mem_singleton.mp hh
      exact ⟨hh₀, hh₀r', hvh₀⟩
    · rw [Finset.sum_singleton, perimN, if_neg]
      rintro ⟨r₂, hr₂, hne, -, -, hinc⟩
      exact hne (hone r₂ hr₂ ((closure_minimal (edge_subset_closure_of_incident hS hh₀ hr₂ hinc)
        isClosed_closure) hvh₀))
theorem two_mul_ncard_le_perimeter (hS : IsClosedSurface S)
    (hnl : ∀ h ∈ Γ'.E, ∃ x y, x ≠ y ∧ closure h ∩ Γ'.V = {x, y}) {V₀ s : Set S} (hf : V₀.Finite) (hV : V₀ ⊆ Γ'.V)
    (hs : s ∈ Γ'.R) (hu : ∀ h ∈ Γ'.E, ∀ v ∈ V₀, ∀ w ∈ V₀, v ∈ closure h → w ∈ closure h → v = w)
    (hspoke : ∀ v ∈ V₀ ∩ closure s, ∃ h ∈ Γ'.E, v ∈ closure h) :
    2 * (V₀ ∩ closure s).ncard ≤ perimeterLength Γ' s := by
  classical
  have hX : (V₀ ∩ closure s).Finite := hf.subset inter_subset_left
  have hex : ∀ v, v ∈ V₀ ∩ closure s → ∃ T : Finset (Set S), (∀ h ∈ T, h ∈ Γ'.E ∧ h ⊆ closure s ∧ v ∈ closure h) ∧
      2 ≤ ∑ h ∈ T, perimN Γ' s h := fun v hv => by
    obtain ⟨h₀, hh₀, hvh₀⟩ := hspoke v hv
    exact two_le_of_spoke hS hnl hs (hV hv.1) hv.2 hh₀ hvh₀
  choose! T hT hT2 using hex
  have hPf : (perimeter Γ' s).E.Finite := (perimeter Γ' s).finite_edges
  have hdis : ((hX.toFinset : Finset S) : Set S).PairwiseDisjoint T := fun a ha b hb hab => by
    rw [Function.onFun, Finset.disjoint_left]
    intro h h₁ h₂
    have ha' : a ∈ V₀ ∩ closure s := by simpa using ha
    have hb' : b ∈ V₀ ∩ closure s := by simpa using hb
    exact hab (hu h (hT a ha' h h₁).1 a ha'.1 b hb'.1 (hT a ha' h h₁).2.2 (hT b hb' h h₂).2.2)
  have hsub : hX.toFinset.biUnion T ⊆ hPf.toFinset := fun h hh => by
    obtain ⟨v, hv, hhv⟩ := Finset.mem_biUnion.mp hh
    have hv' : v ∈ V₀ ∩ closure s := by simpa using hv
    obtain ⟨h₁, h₂, -⟩ := hT v hv' h hhv
    exact hPf.mem_toFinset.mpr (mem_interSet_E_iff.mpr ⟨h₁, h₂⟩)
  have hlen : perimeterLength Γ' s = ∑ h ∈ hPf.toFinset, perimN Γ' s h := by
    rw [perimeterLength, finsum_mem_eq_finite_toFinset_sum _ hPf]
    rfl
  rw [hlen, ncard_eq_toFinset_card _ hX, Finset.card_eq_sum_ones, Finset.mul_sum]
  calc ∑ v ∈ hX.toFinset, 2 * 1 ≤ ∑ v ∈ hX.toFinset, ∑ h ∈ T v, perimN Γ' s h :=
        Finset.sum_le_sum fun v hv => by simpa using hT2 v (by simpa using hv)
    _ = ∑ h ∈ hX.toFinset.biUnion T, perimN Γ' s h := (Finset.sum_biUnion hdis).symm
    _ ≤ ∑ h ∈ hPf.toFinset, perimN Γ' s h := Finset.sum_le_sum_of_subset hsub
theorem two_ends_of_preRadial {Γ : PaintingOrDrawing S} (hrad : Γ.IsPreRadialDrawing Γ') :
    ∀ h ∈ Γ'.E, ∃ x y, x ≠ y ∧ closure h ∩ Γ'.V = {x, y} := fun h hh => by
  obtain ⟨v, hv, w, hw, hcap⟩ := hrad.2.2.2.2.1 h hh
  exact ⟨v, w, fun e => hw.2 (e ▸ hv), hcap⟩
theorem end_unique_of_preRadial {Γ : PaintingOrDrawing S} (hrad : Γ.IsPreRadialDrawing Γ') :
    ∀ h ∈ Γ'.E, ∀ v ∈ Γ.V, ∀ w ∈ Γ.V, v ∈ closure h → w ∈ closure h → v = w := fun h hh a ha b hb h₁ h₂ => by
  obtain ⟨v, -, w, hw, hcap⟩ := hrad.2.2.2.2.1 h hh
  have key : ∀ z ∈ Γ.V, z ∈ closure h → z = v := fun z hz hzh => by
    have : z ∈ closure h ∩ Γ'.V := ⟨hzh, hrad.2.1 hz⟩
    rw [hcap] at this
    rcases this with h' | h'
    · exact h'
    · exact absurd hz ((mem_singleton_iff.mp h') ▸ hw.2)
  rw [key a ha h₁, key b hb h₂]
end Generic
variable (hrad : PreRad (PaintingOrDrawing.drawing Γ) Γ') (hS : IsClosedSurface S)
  (hmax : RadMax (PaintingOrDrawing.drawing Γ) Γ') (hE : Γ.E.Nonempty)
include hrad hS hmax hE
theorem two_mul_ends_le {s : Set S} (hs : s ∈ Γ'.R) : 2 * (Γ.V ∩ closure s).ncard ≤ perimeterLength Γ' s := by
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  refine two_mul_ncard_le_perimeter hS (two_ends_of_preRadial hrad.2) Γ.finite_V hrad.2.2.1 hs
    (end_unique_of_preRadial hrad.2) fun v hv => ?_
  obtain ⟨e₀, he₀, hve₀⟩ := exists_edge_at hrad hS hE hv.1
  obtain ⟨r, hr, he₀r⟩ := exists_region_incident hS he₀
  obtain ⟨c, ⟨hc, hcV⟩, -⟩ := hrad.2.2.2.1 r hr
  obtain ⟨h₀, hh₀, hcap⟩ := exists_spoke_at hrad hmax hS hE hr hc hcV hv.1
    (closure_minimal he₀r isClosed_closure hve₀)
  have hvh₀ : v ∈ closure h₀ ∩ Γ'.V := by rw [hcap]; simp
  exact ⟨h₀, hh₀, hvh₀.1⟩
theorem perimeterLength_le_four {s : Set S} (hs : s ∈ Γ'.R) : perimeterLength Γ' s ≤ 4 := by
  classical
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  obtain ⟨hex, -, -⟩ := regionFacts_of_radial hrad hS hmax hE
  obtain ⟨e, he, hes⟩ := hex s hs
  obtain ⟨p, hp, q, hq, hpq, hep, heq, hseq⟩ := region_eq_two_faces hrad hS hmax hE hs he hes
  obtain ⟨r₁, hr₁, hpr⟩ := exists_region_of_sub hrad hp
  obtain ⟨r₂, hr₂, hqr⟩ := exists_region_of_sub hrad hq
  obtain ⟨f, g, hf, hg, hfp, hgp, hall, hsides⟩ := hub_sides hrad hS hmax hE hr₁ hp hpr
  obtain ⟨f', g', hf', hg', hfq, hgq, hall', hsides'⟩ := hub_sides hrad hS hmax hE hr₂ hq hqr
  have hPf : (perimeter Γ' s).E.Finite := (perimeter Γ' s).finite_edges
  have hlen : perimeterLength Γ' s = ∑ h ∈ hPf.toFinset, perimN Γ' s h := by
    rw [perimeterLength, finsum_mem_eq_finite_toFinset_sum _ hPf]
    rfl
  have hHE : ∀ {h}, h ∈ Γ'.E → h ∈ (radialUnion hrad).E := fun hh => by
    rw [radialUnion_E]
    exact Or.inr hh
  have hface : ∀ A ∈ (radialUnion hrad).R, (A ∩ s).Nonempty → A = p ∨ A = q := by
    rintro A hA ⟨y, hyA, hys⟩
    rw [hseq] at hys
    rcases hys with (hy | hy) | hy
    · exact Or.inl (region_eq_of_mem hA hp hyA hy)
    · exact Or.inr (region_eq_of_mem hA hq hyA hy)
    · have heE : e ∈ Γ.E := he
      exact absurd (Or.inl (Γ.closure_subset_U heE (subset_closure hy)) : y ∈ Γ.U ∪ Γ'.U) (region_subset hA hyA)
  have hclo : ∀ h ∈ Γ'.E, h ⊆ closure s → h ⊆ closure p ∨ h ⊆ closure q := fun h hh hhs => by
    obtain ⟨y, hy⟩ := hh.1
    have hyU : y ∉ Γ.U := fun hyU => by
      exact disjoint_left.mp (spoke_disjoint hrad hh) hy hyU
    have hy' := hhs hy
    rw [hseq, closure_union, closure_union] at hy'
    rcases hy' with (hy' | hy') | hy'
    · exact Or.inl (edge_subset_closure_of_incident hS (hHE hh) hp ⟨y, hy, hy'⟩)
    · exact Or.inr (edge_subset_closure_of_incident hS (hHE hh) hq ⟨y, hy, hy'⟩)
    · have heE : e ∈ Γ.E := he
      exact absurd (Γ.closure_subset_U heE hy') hyU
  have hsubs : closure p ⊆ closure s ∧ closure q ⊆ closure s := by
    constructor <;> refine closure_mono ?_ <;> rw [hseq]
    · exact fun x hx => Or.inl (Or.inl hx)
    · exact fun x hx => Or.inl (Or.inr hx)
  have hoth : ∀ h ∈ Γ'.E, ∀ A ∈ (radialUnion hrad).R, h ⊆ closure A → A ≠ p → A ≠ q → perimN Γ' s h ≤ 1 := by
    intro h hh A hA hhA hAp hAq
    obtain ⟨y, hy⟩ := region_nonempty hA
    have hyU : y ∉ Γ'.U := fun h' => region_subset hA hy (Or.inr h')
    obtain ⟨s', hs', hys'⟩ := exists_region_of_notMem hyU
    have hAs' : A ⊆ s' := subset_region hs' (region_isPreconnected hA)
      (disjoint_left.mpr fun x hx h' => region_subset hA hx (Or.inr h')) hy hys'
    have hne : s' ≠ s := fun h' => (hface A hA ⟨y, hy, h' ▸ hys'⟩).elim hAp hAq
    obtain ⟨z, hz⟩ := hh.1
    have hif : ∃ r' ∈ Γ'.R, r' ≠ s ∧ Γ'.EdgeRegionIncident h r' :=
      ⟨s', hs', hne, hh, hs', z, hz, closure_mono hAs' (hhA hz)⟩
    rw [perimN, if_pos hif]
  let wp : ℕ := if f = g then 2 else 1
  let wq : ℕ := if f' = g' then 2 else 1
  let w : Set S → ℕ := fun h => (if h ⊆ closure p then wp else 0) + if h ⊆ closure q then wq else 0
  have hwp : 1 ≤ wp := by simp only [wp]; split_ifs <;> omega
  have hwq : 1 ≤ wq := by simp only [wq]; split_ifs <;> omega
  have hn2 : ∀ h, perimN Γ' s h ≤ 2 := fun h => by
    unfold perimN
    split_ifs <;> omega
  have hstep : ∀ {f g : Set S} {p' q' : Set S}, p' ∈ (radialUnion hrad).R →
      (f = g ∨ ∀ s', (s' = f ∨ s' = g) → ∃ A₁ ∈ (radialUnion hrad).R, ∃ A₂ ∈ (radialUnion hrad).R,
        A₁ ≠ A₂ ∧ s' ⊆ closure A₁ ∧ s' ⊆ closure A₂) → (p' = p ∧ q' = q ∨ p' = q ∧ q' = p) →
      ∀ h ∈ Γ'.E, (h = f ∨ h = g) → ¬ h ⊆ closure q' → f ≠ g → perimN Γ' s h ≤ 1 := by
    rintro f₁ g₁ p' q' - hsd hpp h hh hhfg hnq hne
    obtain ⟨A₁, hA₁, A₂, hA₂, hA, h₁, h₂⟩ := (hsd.resolve_left hne) h hhfg
    have hpick : ∃ A ∈ (radialUnion hrad).R, h ⊆ closure A ∧ A ≠ p' := by
      by_cases h' : A₁ = p'
      · exact ⟨A₂, hA₂, h₂, fun e => hA (h'.trans e.symm)⟩
      · exact ⟨A₁, hA₁, h₁, h'⟩
    obtain ⟨A, hAR, hhA, hAp⟩ := hpick
    have hAq : A ≠ q' := fun e => hnq (e ▸ hhA)
    rcases hpp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hoth h hh A hAR hhA hAp hAq
    · exact hoth h hh A hAR hhA hAq hAp
  have hbound : ∀ h ∈ hPf.toFinset, perimN Γ' s h ≤ w h := fun h hh => by
    have hh' : h ∈ Γ'.E ∧ h ⊆ closure s := mem_interSet_E_iff.mp (hPf.mem_toFinset.mp hh)
    by_cases hP : h ⊆ closure p <;> by_cases hQ : h ⊆ closure q
    · have := hn2 h
      simp only [w, if_pos hP, if_pos hQ]
      omega
    · simp only [w, if_pos hP, if_neg hQ, add_zero]
      by_cases hfg : f = g
      · have := hn2 h
        simp only [wp, if_pos hfg]
        omega
      · exact (hstep hp hsides (Or.inl ⟨rfl, rfl⟩) h hh'.1 (hall h hh'.1 hP) hQ hfg).trans hwp
    · simp only [w, if_neg hP, if_pos hQ, zero_add]
      by_cases hfg : f' = g'
      · have := hn2 h
        simp only [wq, if_pos hfg]
        omega
      · exact (hstep hq hsides' (Or.inr ⟨rfl, rfl⟩) h hh'.1 (hall' h hh'.1 hQ) hP hfg).trans hwq
    · exact ((hclo h hh'.1 hh'.2).elim hP hQ).elim
  have hsum : ∀ (f g c : Set S) (c' : ℕ), (∀ h ∈ hPf.toFinset, h ⊆ c → h = f ∨ h = g) →
      c' = (if f = g then 2 else 1) → ∑ h ∈ hPf.toFinset, (if h ⊆ c then c' else 0) ≤ 2 := by
    intro f g c c' hin hc'
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    have hsub : hPf.toFinset.filter (fun h => h ⊆ c) ⊆ {f, g} := fun h hh => by
      obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hh
      simpa using hin h h₁ h₂
    have hcard := Finset.card_le_card hsub
    by_cases hfg : f = g
    · subst hfg
      simp only [hc', if_true, Finset.pair_eq_singleton, Finset.card_singleton] at hcard ⊢
      omega
    · have := Finset.card_pair hfg
      simp only [hc', if_neg hfg]
      omega
  rw [hlen]
  calc ∑ h ∈ hPf.toFinset, perimN Γ' s h ≤ ∑ h ∈ hPf.toFinset, w h := Finset.sum_le_sum hbound
    _ = ∑ h ∈ hPf.toFinset, (if h ⊆ closure p then wp else 0) + ∑ h ∈ hPf.toFinset, (if h ⊆ closure q then wq else 0) :=
        Finset.sum_add_distrib
    _ ≤ 2 + 2 := add_le_add
        (hsum f g _ wp (fun h hh hc => hall h (mem_interSet_E_iff.mp (hPf.mem_toFinset.mp hh)).1 hc) rfl)
        (hsum f' g' _ wq (fun h hh hc => hall' h (mem_interSet_E_iff.mp (hPf.mem_toFinset.mp hh)).1 hc) rfl)
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval GraphMinor.Hypergraph

variable {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] {Γ' : Drawing S} {θ : ℕ}
  {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))} {ins : Drawing S → Set S}
theorem tangle_iff_even {Γ : PaintingOrDrawing S} (hS : IsClosedSurface S) (hE : Γ.E.Nonempty)
    (hT : IsPretangle Γ.toHypergraph θ T) (hresp : Γ.IsRespectful θ T) (hrad : Γ.IsRadialDrawing Γ')
    (hd : IsDerivedSlope Γ Γ' θ T ins) (hF : RegionFacts Γ Γ')
    (hlow : ∀ s ∈ Γ'.R, 2 * (Γ.V ∩ closure s).ncard ≤ perimeterLength Γ' s) :
    (GM10.IsTangle Γ.toHypergraph θ T → IsEvenSlope Γ' (2 * θ) ins) ∧
      ((∀ s ∈ Γ'.R, ∀ e ∈ Γ.E, e ⊆ s → GM10.edgeSize Γ.toHypergraph e < θ → perimeterLength Γ' s < 2 * θ) →
        IsEvenSlope Γ' (2 * θ) ins → GM10.IsTangle Γ.toHypergraph θ T) := by
  classical
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  obtain ⟨hex, -, -⟩ := hF
  have ht := theorem_6_3_proof S hS inferInstance Γ Γ' θ T ins hrad.1 hE hT hresp hrad hd
  constructor
  · intro hTt s hs hlen
    obtain ⟨e, he, hes⟩ := hex s hs
    have heE : e ∈ Γ.toHypergraph.edgeSet := Γ.toHypergraph_edgeSet ▸ he
    have hsize : GM10.edgeSize Γ.toHypergraph e < θ := by
      have h₁ := hlow s hs
      have hsub : Γ.toHypergraph.ends e ⊆ Γ.V ∩ closure s := fun v hv => by
        obtain ⟨-, hv₁, hv₂⟩ := PaintingOrDrawing.toHypergraph_inc.mp hv
        exact ⟨hv₁, closure_mono hes hv₂⟩
      have hfin : Γ.V.Finite := Γ.toHypergraph_vertexSet ▸ Γ.toHypergraph.vertexSet_finite
      have h₂ := ncard_le_ncard hsub (hfin.subset inter_subset_left)
      have : GM10.edgeSize Γ.toHypergraph e = (Γ.toHypergraph.ends e).ncard := rfl
      omega
    have hm := (GM10.theorem_2_7_proof hT.one_le hT.isSeparation hT.order_lt hT.axiom1 hT.axiom2).mp hTt e heE hsize
    have hsep := GM10.isSeparation_edgeHypergraph_deleteEdges (G := Γ.toHypergraph) heE
    have hord : separationOrder (GM10.edgeHypergraph Γ.toHypergraph e) (Γ.toHypergraph.deleteEdges {e}) < θ := by
      rwa [GM10.separationOrder_edgeHypergraph_deleteEdges]
    obtain ⟨k, C, hC, hcov⟩ := (ht.1 _ _ hsep hord).mp hm
    obtain ⟨i, hi⟩ := hcov e rfl
    obtain ⟨hcir, hsub, hl, -⟩ := hC i
    refine ⟨C i, hcir, hsub, hl, ?_⟩
    obtain ⟨d, b, -⟩ := hd (C i) hcir hsub hl
    have hfr : frontier (ins (C i)) ⊆ Γ'.U := by
      rw [← subBd_eq_frontier, b]
      exact hsub.U_subset
    have hc := (IsClosedDisc.isCompact d).isClosed
    obtain ⟨y, hy⟩ := (Γ.edge_props he).2.2.2
    have hsu : s ⊆ interior (ins (C i)) ∪ (ins (C i))ᶜ := fun x hx => by
      by_cases hxi : x ∈ ins (C i)
      · refine Or.inl ?_
        by_contra hn
        exact region_subset hs hx (hfr ⟨subset_closure hxi, hn⟩)
      · exact Or.inr hxi
    have hyi : y ∈ interior (ins (C i)) := (hsu (hes hy)).resolve_right fun h => h (hi hy)
    have := (region_isPreconnected hs).subset_left_of_subset_union isOpen_interior hc.isOpen_compl
      (disjoint_left.mpr fun x h₁ h₂ => h₂ (interior_subset h₁)) hsu ⟨y, hes hy, hyi⟩
    exact this.trans interior_subset
  · intro hup hev
    by_contra hnt
    have hne := mt (GM10.theorem_2_7_proof hT.one_le hT.isSeparation hT.order_lt hT.axiom1 hT.axiom2).mpr hnt
    push Not at hne
    obtain ⟨e, he, hsize, hnm⟩ := hne
    have heE' : e ∈ Γ.E := Γ.toHypergraph_edgeSet ▸ he
    have heE : e ∈ Γ.toHypergraph.edgeSet := he
    have hsep := GM10.isSeparation_edgeHypergraph_deleteEdges (G := Γ.toHypergraph) heE
    have hord : separationOrder (GM10.edgeHypergraph Γ.toHypergraph e) (Γ.toHypergraph.deleteEdges {e}) < θ := by
      rwa [GM10.separationOrder_edgeHypergraph_deleteEdges]
    have hm := (hT.axiom1 hsep hord).resolve_left hnm
    obtain ⟨hpc, hdis, hU, y, hy⟩ := Γ.edge_props heE'
    have hoff : Disjoint e Γ'.U := disjoint_left.mpr fun x hx hxU => by
      have : x ∈ Γ.V := hrad.2.1.1.subset ⟨hU hx, hxU⟩
      exact disjoint_left.mp hdis hx this
    have hyU : y ∉ Γ'.U := disjoint_left.mp hoff hy
    obtain ⟨s, hs, hys⟩ := exists_region_of_notMem hyU
    have hes : e ⊆ s := subset_region hs hpc hoff hy hys
    have hlen : perimeterLength Γ' s < 2 * θ := hup s hs e heE' hes hsize
    obtain ⟨C, hC, hCs, hl, hsub⟩ := hev s hs hlen
    obtain ⟨d, -, hm'⟩ := hd C hC hCs hl
    have heΔ : closure e ⊆ ins C := closure_minimal (hes.trans hsub) (IsClosedDisc.isCompact d).isClosed
    refine hT.axiom2 hm hm' hm ?_
    apply Hypergraph.ext
    · ext x
      constructor
      · rintro ((h | h) | h)
        · exact h
        · exact Γ.toHypergraph_vertexSet ▸ h.1
        · exact h
      · exact fun h => Or.inl (Or.inl h)
    · ext f
      constructor
      · rintro ((h | h) | h)
        · exact h.1
        · exact Γ.toHypergraph_edgeSet ▸ h.1
        · exact h.1
      · intro hf
        by_cases hfe : f = e
        · exact Or.inl (Or.inr ⟨Γ.toHypergraph_edgeSet ▸ hf, hfe ▸ subset_closure.trans heΔ⟩)
        · exact Or.inr ⟨hf, hfe⟩
    · funext f v
      apply propext
      change ((Γ.toHypergraph.Inc f v ∧ f ∉ ({e} : Set (Set S))) ∨
        (Γ.toHypergraph.Inc f v ∧ f ⊆ ins C ∧ v ∈ ins C)) ∨ (Γ.toHypergraph.Inc f v ∧ f ∉ ({e} : Set (Set S))) ↔
          Γ.toHypergraph.Inc f v
      constructor
      · rintro ((h | h) | h)
        · exact h.1
        · exact h.1
        · exact h.1
      · intro h
        by_cases hfe : f = e
        · subst hfe
          exact Or.inl (Or.inr ⟨h, subset_closure.trans heΔ, heΔ (PaintingOrDrawing.toHypergraph_inc.mp h).2.2⟩)
        · exact Or.inr ⟨h, hfe⟩
theorem theorem_6_5_proof {Γ : Drawing S} (hS : IsClosedSurface S) (hE : Γ.E.Nonempty) (hT : IsPretangle Γ.toHypergraph θ T)
    (hresp : (PaintingOrDrawing.drawing Γ).IsRespectful θ T) (hrad : (PaintingOrDrawing.drawing Γ).IsRadialDrawing Γ')
    (hd : IsDerivedSlope (PaintingOrDrawing.drawing Γ) Γ' θ T ins) :
    (GM10.IsTangle Γ.toHypergraph θ T → IsEvenSlope Γ' (2 * θ) ins) ∧
      ((θ ≠ 2 ∨ ∀ e ∈ Γ.E, ∃ x y, x ≠ y ∧ closure e ∩ Γ.V = {x, y}) → IsEvenSlope Γ' (2 * θ) ins →
        GM10.IsTangle Γ.toHypergraph θ T) := by
  have hpre : PreRad (PaintingOrDrawing.drawing Γ) Γ' := ⟨hrad.1, hrad.2.1⟩
  have hmax : RadMax (PaintingOrDrawing.drawing Γ) Γ' := hrad.2.2
  have hF := regionFacts_of_radial hpre hS hmax hE
  have hlow : ∀ s ∈ Γ'.R, 2 * (Γ.V ∩ closure s).ncard ≤ perimeterLength Γ' s := fun s hs =>
    two_mul_ends_le hpre hS hmax hE hs
  have hupE : ∀ (hloop : θ ≠ 2 ∨ ∀ e ∈ Γ.E, ∃ x y, x ≠ y ∧ closure e ∩ Γ.V = {x, y}) (s) (hs : s ∈ Γ'.R), ∀ e ∈ Γ.E,
      e ⊆ s → GM10.edgeSize Γ.toHypergraph e < θ → perimeterLength Γ' s < 2 * θ := by
    intro hloop s hs e heE hes hsize
    have hends : (Γ.toHypergraph.ends e) = closure e ∩ Γ.V := by
      ext v
      exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨heE, h.2, h.1⟩⟩
    have hsz : GM10.edgeSize Γ.toHypergraph e = (closure e ∩ Γ.V).ncard := by
      rw [GM10.edgeSize, hends]
    have hθ : 3 ≤ θ := by
      have hpos : 0 < (closure e ∩ Γ.V).ncard := by
        refine (ncard_pos (Γ.finite_V.subset inter_subset_right)).mpr ?_
        rcases Γ.edge_cond e heE with ⟨u, v, -, hc, -⟩ | ⟨u, hc, -⟩ <;> rw [hc] <;> simp
      by_contra h3
      have h2 : θ = 2 := by omega
      rcases hloop with hne | hl
      · exact hne h2
      · obtain ⟨x, y, hxy, hc⟩ := hl e heE
        rw [hc, ncard_pair hxy] at hsz
        omega
    exact (perimeterLength_le_four hpre hS hmax hE hs).trans_lt (by omega)
  have hmain := tangle_iff_even (Γ := PaintingOrDrawing.drawing Γ) hS hE hT hresp hrad hd hF hlow
  exact ⟨hmain.1, fun hloop => hmain.2 (hupE hloop)⟩
end GraphMinor.GM11
end
section
namespace GraphMinor.GM15
open Set Function Topology
open Graph SimpleGraph GraphMinor.Hypergraph Surface GM10 GM11 GM14

theorem even_length_of_bipartite {α' β' : Type} {G : Graph α' β'} {X : Set α'}
    (hbip : ∀ e x y, G.IsLink e x y → (x ∈ X ↔ y ∉ X)) {u v : α'}
    (W : GraphWalk G u v) :
    (u ∈ X ↔ v ∈ X) ↔ Even W.length := by
  induction W with
  | nil _ => simp
  | @cons a y b e hl r ih =>
    have h₁ := hbip e a y hl
    rw [GraphWalk.length_cons, Nat.even_add_one, ← ih]
    tauto
theorem two_mul_countP_le_of_bipartite {S : Type} [TopologicalSpace S]
    {G : Drawing S} (X : Set S) [DecidablePred (· ∈ X)]
    (hb : ∀ e x y, G.toGraph.IsLink e x y → (x ∈ X ↔ y ∉ X)) {u v : S}
    (W : GraphWalk G.toGraph u v) :
    2 * (W.support.tail.countP (· ∈ X)) + (if u ∈ X then 1 else 0) ≤
      W.length + (if v ∈ X then 1 else 0) := by
  induction W with
  | nil _ => simp [GraphWalk.length, GraphWalk.support]
  | @cons a y b e hl r ih =>
    have h₁ := hb e a y hl
    have hsup : (GraphWalk.cons hl r).support.tail = r.support := rfl
    have hsup₂ : r.support = y :: r.support.tail := r.support_eq_cons
    have hlen : (GraphWalk.cons hl r).length = r.length + 1 := rfl
    rw [hsup, hlen, hsup₂, List.countP_cons]
    by_cases hy : y ∈ X
    · have ha : a ∉ X := fun h => (h₁.mp h) hy
      simp only [hy, ha, ite_true, ite_false, decide_true] at ih ⊢
      omega
    · have ha : a ∈ X := h₁.mpr hy
      simp only [hy, ha, ite_true, ite_false, decide_false, Bool.false_eq_true] at ih ⊢
      omega
theorem circuit_props_of_preRadial {S : Type} [TopologicalSpace S] [T2Space S]
    {H K C : Drawing S} (hrad : (PaintingOrDrawing.drawing H).IsPreRadialDrawing K)
    (hC : C.IsCircuit) (hCs : C.IsSubdrawing K) :
    IsOArc C.U ∧ 2 ≤ C.length ∧ 2 * (C.U ∩ H.V).ncard ≤ C.length := by
  classical
  have hbip := GM11.bipartite_of_preRadial hrad
  have hbC : ∀ e x y, C.toGraph.IsLink e x y → (x ∈ H.V ↔ y ∉ H.V) := by
    intro e x y hl
    refine hbip e x y ⟨hCs.2 hl.1, hCs.1 hl.2.1, hCs.1 hl.2.2.1, ?_⟩
    rw [← hCs.closure_inter_V hl.1]
    exact hl.2.2.2
  obtain ⟨u, W, ⟨hnd, hed⟩, hpos, hCV, hCE⟩ := id hC
  have hlen : C.length = W.length := by
    rw [Drawing.length, hCE]
    have h : {e | e ∈ W.edges} = (W.edges.toFinset : Set (Set S)) := by ext; simp
    rw [h, ncard_coe_finset, List.toFinset_card_of_nodup hed]
    rfl
  have heven : Even W.length := (even_length_of_bipartite hbC W).mp Iff.rfl
  have h2le : 2 ≤ C.length := by
    rcases heven with ⟨k, hk⟩
    omega
  have hc := two_mul_countP_le_of_bipartite H.V hbC W
  have hU_sub : C.U ∩ H.V ⊆ ((W.support.tail.filter (· ∈ H.V)).toFinset : Set S) := by
    rintro x ⟨hxU, hxV⟩
    have hxCV : x ∈ C.V := by
      by_contra hxCV
      obtain ⟨e, he, hxe⟩ := C.exists_edge_of_mem hxU hxCV
      exact ((hCs.2 he).2.1 hxe).2 (hrad.2.1 hxV)
    rw [hCV] at hxCV
    have hxtail : x ∈ W.support.tail := by
      cases W with
      | nil _ => simp at hpos
      | cons hl r =>
        rcases List.mem_cons.mp hxCV with rfl | hx'
        · exact r.end_mem_support
        · exact hx'
    simpa using ⟨hxtail, hxV⟩
  have hcard : (C.U ∩ H.V).ncard ≤ W.support.tail.countP (· ∈ H.V) := by
    have hf : (W.support.tail.filter (· ∈ H.V)).Nodup := hnd.filter _
    have hle := ncard_le_ncard hU_sub (Finset.finite_toSet _)
    rw [ncard_coe_finset, List.toFinset_card_of_nodup hf, ← List.countP_eq_length_filter] at hle
    exact hle
  have hcard2 : 2 * (C.U ∩ H.V).ncard ≤ C.length := by omega
  have hoarc : IsOArc C.U := by
    cases W with
    | nil _ => simp at hpos
    | @cons u v _ e hl r =>
      have huv : u ≠ v := by
        intro hEq
        subst hEq
        by_cases hu : u ∈ H.V
        · exact (hbC e u u hl).mp hu hu
        · exact hu ((hbC e u u hl).mpr hu)
      obtain ⟨P, Q, hP, hQ, hPs, hQs, _, _, hPQV, hdisjE, hsup⟩ :=
        Drawing.IsCircuit.exists_two_paths hC hl.2.1 hl.2.2.1 huv
      have hsupU : (C.sup P Q).U = P.U ∪ Q.U := by
        rw [Drawing.U_eq, Drawing.sup_V hPs hQs, Drawing.sup_E hPs hQs, P.U_eq, Q.U_eq, biUnion_union]
        ext x; simp only [mem_union]; tauto
      rw [← hsup, hsupU]
      refine GM11.isOArc_union (GM11.isLine_of_isPathBetween hP huv)
        (GM11.isLine_of_isPathBetween hQ huv) ?_
      rw [GM11.U_inter_of_disjoint hPs hQs hdisjE, hPQV]
  exact ⟨hoarc, h2le, hcard2⟩
theorem exists_derivedSlope {S : Type} [TopologicalSpace S] [T2Space S]
    {H K : Drawing S} {θ : ℕ} {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    (hResp : IsRespectfulDrawingTangle H θ T)
    (hrad : (PaintingOrDrawing.drawing H).IsPreRadialDrawing K) :
    ∃ ins : Drawing S → Set S, IsDerivedSlope (PaintingOrDrawing.drawing H) K θ T ins := by
  classical
  have hUU : H.U ∩ K.U = H.V := hrad.1
  have hex : ∀ C : Drawing S, C.IsCircuit → C.IsSubdrawing K → C.length < 2 * θ →
      ∃ Δ : Set S, IsClosedDisc Δ ∧ subBd Δ = C.U ∧
        ((PaintingOrDrawing.drawing H).inter Δ, (PaintingOrDrawing.drawing H).interOutside Δ) ∈ T := by
    intro C hC hCs hlen
    obtain ⟨hoarc, _, hcard2⟩ := circuit_props_of_preRadial hrad hC hCs
    have hnorm : (PaintingOrDrawing.drawing H).IsNormal C.U := by
      rintro x ⟨hxC, hxH⟩
      have : x ∈ H.U ∩ K.U := ⟨hxH, hCs.U_subset hxC⟩
      rwa [hUU] at this
    refine hResp.2.2.2 C.U hoarc hnorm ?_
    change (C.U ∩ H.V).ncard < θ
    omega
  refine ⟨fun C => if h : C.IsCircuit ∧ C.IsSubdrawing K ∧ C.length < 2 * θ then
    (hex C h.1 h.2.1 h.2.2).choose else ∅, fun C hC hCs hlen => ?_⟩
  have h : C.IsCircuit ∧ C.IsSubdrawing K ∧ C.length < 2 * θ := ⟨hC, hCs, hlen⟩
  simp only [h]
  exact (hex C hC hCs hlen).choose_spec
theorem ncard_V_le_one_of_E_empty {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
    (hS : IsClosedSurface S) {H₁ : Drawing S} (h2cell : (PaintingOrDrawing.drawing H₁).IsTwoCell)
    (hE : H₁.E = ∅) : H₁.V.ncard ≤ 1 := by
  classical
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  by_contra hgt
  have h1lt : 1 < H₁.V.ncard := Nat.lt_of_not_le hgt
  obtain ⟨x, z, hx, hz, hxz⟩ := (Set.one_lt_ncard_iff H₁.finite_V).mp h1lt
  let Bad : Set S := H₁.V \ {x}
  have hBad : IsClosed Bad := (H₁.finite_V.subset sdiff_subset).isClosed
  have hxBad : x ∉ Bad := fun h => h.2 rfl
  obtain ⟨D, D', hD, hD', hxD', hD'D, hDO, hbdD⟩ :=
    exists_closedDisc_nbhd hS hBad.isOpen_compl hxBad
  have hU_eq : H₁.U = H₁.V := by rw [H₁.U_eq, hE]; simp
  have hbdU : Disjoint (discBd D) H₁.U := by
    refine disjoint_left.mpr fun y hy hyU => ?_
    have hyD : y ∈ D := GM11.discBd_subset D hy
    have hyx : y ≠ x := fun h => (hbdD ▸ hy).2 (h ▸ hxD')
    exact hDO hyD ⟨hU_eq ▸ hyU, hyx⟩
  have hF := hD.isOArc_discBd
  have hbdne : (discBd D).Nonempty := by obtain ⟨φ⟩ := hF; exact ⟨_, (φ 1).2⟩
  have hbdconn : IsPreconnected (discBd D) := by
    obtain ⟨φ⟩ := hF
    have : discBd D = range fun w => (φ w).1 := by
      ext y
      exact ⟨fun hy => ⟨φ.symm ⟨y, hy⟩, by simp⟩, by rintro ⟨w, rfl⟩; exact (φ w).2⟩
    rw [this]
    exact isPreconnected_range (by fun_prop)
  obtain ⟨y, hy⟩ := hbdne
  obtain ⟨r, hr, hyr⟩ := exists_region_of_notMem (disjoint_left.mp hbdU hy)
  have hsub : discBd D ⊆ r := subset_region hr hbdconn hbdU hy hyr
  obtain ⟨Δ, hΔr, hΔ, hb⟩ := GM11.exists_disc_in_openDisc (h2cell.2 r hr) hF hsub
  have hxΔ : x ∉ Δ := fun h => region_subset hr (hΔr h) (H₁.V_subset_U hx)
  have hcov := GM11.cover_of_discBd_eq hS hD hΔ hb.symm fun h => hxΔ (h ▸ hD'D hxD')
  have hzU : z ∈ H₁.U := H₁.V_subset_U hz
  rcases (hcov ▸ mem_univ z : z ∈ D ∪ Δ) with h | h
  · exact hDO h ⟨hz, hxz.symm⟩
  · exact region_subset hr (hΔr h) hzU
theorem edges_nonempty_of_tangle {S : Type} [TopologicalSpace S] [T2Space S]
    (hS : IsClosedSurface S) {H : Drawing S} {θ : ℕ}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    (hT : IsRespectfulDrawingTangle H θ T) (hθ : 2 ≤ θ) : H.E.Nonempty := by
  have : ConnectedSpace S := hT.1.1
  by_contra hE
  have hV := ncard_V_le_one_of_E_empty hS hT.1 (Set.not_nonempty_iff_eq_empty.mp hE)
  have hord : θ ≤ H.V.ncard := hT.2.1.order_le_ncard_vertexSet
  omega
end GraphMinor.GM15
end
section
namespace GraphMinor.GM15
open Set Topology GraphMinor.Surface GraphMinor.GM11 GraphMinor.GM14

variable {S : Type} [TopologicalSpace S]
theorem isPreconnected_circle_compl_singleton (w₀ : Circle) :
    IsPreconnected ((univ : Set Circle) \ {w₀}) := by
  obtain ⟨t₀, rfl⟩ := ee_surjective w₀
  have hEq : (univ : Set Circle) \ {ee t₀} = ee '' Ioo t₀ (t₀ + 1) := by
    ext w
    constructor
    · rintro ⟨-, hw⟩
      obtain ⟨t, rfl⟩ := ee_surjective w
      let u := t₀ + Int.fract (t - t₀)
      have hu_def : u = t₀ + Int.fract (t - t₀) := rfl
      have hu_eq : ee u = ee t := by
        apply ee_eq_iff.mpr
        refine ⟨-⌊t - t₀⌋, ?_⟩
        rw [hu_def, Int.fract]
        push_cast
        ring
      have h0 : 0 < Int.fract (t - t₀) := by
        refine lt_of_le_of_ne (Int.fract_nonneg (t - t₀)) fun h => hw ?_
        apply mem_singleton_iff.mpr
        rw [← hu_eq, hu_def, ← h, add_zero]
      have h1 : Int.fract (t - t₀) < 1 := Int.fract_lt_one (t - t₀)
      exact ⟨u, ⟨by linarith, by linarith⟩, hu_eq⟩
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      refine ⟨mem_univ _, fun h => ?_⟩
      obtain ⟨m, hm⟩ := ee_eq_iff.mp (mem_singleton_iff.mp h)
      have hlt1 : (0 : ℝ) < m := by linarith
      have hlt2 : (m : ℝ) < 1 := by linarith
      have hm1 : (0 : ℤ) < m := by exact_mod_cast hlt1
      have hm2 : m < (1 : ℤ) := by exact_mod_cast hlt2
      omega
  rw [hEq]
  exact isPreconnected_Ioo.image ee continuous_ee.continuousOn
theorem IsOArc.isPreconnected_sdiff_of_ncard_le_one {F A : Set S} (hF : IsOArc F)
    (hfin : (A ∩ F).Finite) (hcard : (A ∩ F).ncard ≤ 1) : IsPreconnected (F \ A) := by
  have hEq : F \ A = F \ (A ∩ F) := by
    ext x
    exact ⟨fun ⟨hxF, hxA⟩ => ⟨hxF, fun h => hxA h.1⟩,
      fun ⟨hxF, h⟩ => ⟨hxF, fun hxA => h ⟨hxA, hxF⟩⟩⟩
  rw [hEq]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · have hemp : A ∩ F = ∅ := (ncard_eq_zero hfin).mp h0
    rw [hemp, sdiff_empty]
    exact hF.isPreconnected
  · obtain ⟨x₀, hx₀⟩ := ncard_eq_one.mp h1
    have hx₀F : x₀ ∈ F := by
      have : x₀ ∈ A ∩ F := hx₀ ▸ mem_singleton x₀
      exact this.2
    rw [hx₀]
    obtain ⟨φ⟩ := id hF
    let w₀ : Circle := φ.symm ⟨x₀, hx₀F⟩
    have himg : F \ {x₀} = (fun w : Circle => (φ w).1) '' ((univ : Set Circle) \ {w₀}) := by
      ext x
      constructor
      · rintro ⟨hxF, hne⟩
        refine ⟨φ.symm ⟨x, hxF⟩, ⟨mem_univ _, fun h => hne ?_⟩, ?_⟩
        · have h' := congrArg (fun z : Circle => (φ z).1) (mem_singleton_iff.mp h)
          simp only [w₀, Homeomorph.apply_symm_apply] at h'
          exact mem_singleton_iff.mpr h'
        · change (φ (φ.symm ⟨x, hxF⟩)).1 = x
          rw [Homeomorph.apply_symm_apply]
      · rintro ⟨w, ⟨-, hw⟩, rfl⟩
        refine ⟨(φ w).2, fun h => hw ?_⟩
        have hw_eq : (φ w).1 = x₀ := mem_singleton_iff.mp h
        apply mem_singleton_iff.mpr
        apply φ.injective
        change φ w = φ (φ.symm ⟨x₀, hx₀F⟩)
        rw [Homeomorph.apply_symm_apply]
        exact Subtype.ext hw_eq
    rw [himg]
    exact (isPreconnected_circle_compl_singleton w₀).image _
      (continuous_subtype_val.comp φ.continuous).continuousOn
theorem closure_disc_of_compl_nonempty [ConnectedSpace S] (hS : IsSurface S)
    {Λ : Set S} (hΛ : IsOpenDisc Λ) (hbd : Disjoint (closure Λ) (bd S))
    (hF : IsOArc (closure Λ \ Λ)) (hcompl : (closure Λ)ᶜ.Nonempty) :
    (∀ x ∈ closure Λ \ Λ, x ∈ closure (closure Λ)ᶜ) ∧
      IsClosedDisc (closure Λ) ∧ discBd (closure Λ) = closure Λ \ Λ := by
  classical
  have ht2 : T2Space S := hS.2.1
  have hΛo : IsOpen Λ := hΛ.1
  obtain ⟨φ₀⟩ := id hF
  have hneΛ : (closure Λ).Nonempty := ⟨(φ₀ 1).1, (φ₀ 1).2.1⟩
  have hfr_ne : (frontier (closure Λ)).Nonempty := by
    by_contra hfr_emp
    have hclop : IsClopen (closure Λ) :=
      isClopen_iff_frontier_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hfr_emp)
    have huniv : closure Λ = univ := hclop.eq_univ hneΛ
    obtain ⟨z, hz⟩ := hcompl
    exact hz (huniv ▸ mem_univ z)
  obtain ⟨x₀, hx₀_cl, hx₀_nint⟩ := hfr_ne
  rw [closure_closure] at hx₀_cl
  have hx₀_out : x₀ ∈ closure (closure Λ)ᶜ := by
    rw [closure_compl]
    exact hx₀_nint
  have hx₀_nΛ : x₀ ∉ Λ := fun hxΛ => hx₀_nint (interior_maximal subset_closure hΛo hxΛ)
  have hx₀_C : x₀ ∈ closure Λ \ Λ := ⟨hx₀_cl, hx₀_nΛ⟩
  set C : Set S := closure Λ \ Λ with hC_def
  have hbC : Disjoint C (bd S) := hbd.mono_left sdiff_subset
  obtain ⟨Y, tY, t2Y, ψ, hY, hψ, hsplit, -⟩ := exists_cut_loop hS hF hbC
  have hcY : CompactSpace Y := hY.1
  have hcl : IsClosedMap ψ := hψ.1.isClosedMap
  have hsurj := hψ.2.1
  have hc := hψ.1
  have hbdC : ψ ⁻¹' C ⊆ bd Y := hψ.2.2.2.2
  set O₁ : Set Y := ψ ⁻¹' Λ with hO₁
  set O₂ : Set Y := ψ ⁻¹' (closure Λ)ᶜ with hO₂
  have hO₁o : IsOpen O₁ := hΛo.preimage hc
  have hO₂o : IsOpen O₂ := isClosed_closure.isOpen_compl.preimage hc
  have hcover : ∀ y : Y, y ∈ O₁ ∨ y ∈ O₂ ∨ y ∈ ψ ⁻¹' C := fun y => by
    by_cases h1 : ψ y ∈ Λ
    · exact Or.inl h1
    · by_cases h2 : ψ y ∈ closure Λ
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
      · exact Or.inr (Or.inl h2)
  have hdis12 : Disjoint O₁ O₂ :=
    disjoint_left.mpr fun y hy1 hy2 => hy2 (subset_closure hy1)
  have key : ∀ y ∈ ψ ⁻¹' C, y ∉ closure O₁ ∨ y ∉ closure O₂ := by
    intro y hy
    obtain ⟨V, P, hV, hyV, -, hPV, hPc, hPi, hVc⟩ :=
      (hY.2.2 y).exists_half isOpen_univ (mem_univ y)
    have hsub : P ⊆ O₁ ∪ O₂ := fun z hz => by
      rcases hcover z with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (hPi z hz) (hbdC h)
    rcases hPc.subset_or_subset hO₁o hO₂o hdis12 hsub with h | h
    · right
      intro hcl2
      obtain ⟨z, ⟨hz1, hz2⟩⟩ :=
        mem_closure_iff_nhds.mp hcl2 _ (hV.mem_nhds hyV) |>.imp fun _ h => h
      obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.mp (hVc hz1) _ hO₂o hz2
      exact disjoint_left.mp hdis12 (h hw2) hw1
    · left
      intro hcl1
      obtain ⟨z, ⟨hz1, hz2⟩⟩ :=
        mem_closure_iff_nhds.mp hcl1 _ (hV.mem_nhds hyV) |>.imp fun _ h => h
      obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.mp (hVc hz1) _ hO₁o hz2
      exact disjoint_left.mp hdis12 hw1 (h hw2)
  set N₁ : Set Y := (closure O₂)ᶜ with hN₁
  set N₂ : Set Y := (closure O₁)ᶜ with hN₂
  have hN₁o : IsOpen N₁ := isClosed_closure.isOpen_compl
  have hN₂o : IsOpen N₂ := isClosed_closure.isOpen_compl
  have hN₁s : ∀ y ∈ N₁, y ∈ O₁ ∨ y ∈ ψ ⁻¹' C := fun y hy => by
    rcases hcover y with h | h | h
    · exact Or.inl h
    · exact absurd (subset_closure h) hy
    · exact Or.inr h
  have hNd : Disjoint N₁ N₂ := by
    refine disjoint_left.mpr fun y h3 h4 => ?_
    have hN : IsOpen (N₁ ∩ N₂) := hN₁o.inter hN₂o
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff.mp (mem_closure_compl_bd (hY.2.2 y)) _ hN ⟨h3, h4⟩
    rcases hN₁s z hz.1 with h | h
    · exact hz.2 (subset_closure h)
    · exact hz' (hbdC h)
  have hkey2 : ψ ⁻¹' C ⊆ N₁ ∪ N₂ := fun y hy => by
    rcases key y hy with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hN₂_cl : N₂ ⊆ closure O₂ := fun y hy => by
    have hbd_compl : (bd Y)ᶜ ⊆ O₁ ∪ O₂ := fun z hz => by
      rcases hcover z with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (hbdC h) hz
    have hcl_u : y ∈ closure O₁ ∪ closure O₂ := by
      rw [← closure_union]
      exact closure_mono hbd_compl (mem_closure_compl_bd (hY.2.2 y))
    exact hcl_u.resolve_left hy
  have hy₀_ex : ∃ y₀ ∈ ψ ⁻¹' C, y₀ ∈ N₂ := by
    have h3 : (closure Λ)ᶜ ⊆ ψ '' closure O₂ := fun z hz => by
      obtain ⟨y, rfl⟩ := hsurj z
      exact ⟨y, subset_closure hz, rfl⟩
    have h4 : x₀ ∈ ψ '' closure O₂ := (hcl _ isClosed_closure).closure_subset_iff.mpr h3 hx₀_out
    obtain ⟨y₀, hy₀_cl, rfl⟩ := h4
    rcases hkey2 hx₀_C with h | h
    · exact absurd hy₀_cl h
    · exact ⟨y₀, hx₀_C, h⟩
  obtain ⟨y₀, hy₀C, hy₀N₂⟩ := hy₀_ex
  have hout : ∀ x ∈ C, x ∈ closure (closure Λ)ᶜ := by
    have himg_cl : ψ '' closure O₂ ⊆ closure (closure Λ)ᶜ := by
      rintro _ ⟨y, hy, rfl⟩
      have hsub : ψ '' O₂ ⊆ (closure Λ)ᶜ := by
        rintro _ ⟨z, hz, rfl⟩
        exact hz
      exact closure_mono hsub (image_closure_subset_closure_image hc ⟨y, hy, rfl⟩)
    intro x hx
    rcases hsplit with ⟨X, X', -, hXX', hXO, hX'O, hbijX, hbijX'⟩ | hO_pre
    · have hy₀XX' : y₀ ∈ X ∪ X' := hXX'.symm ▸ hy₀C
      rcases hy₀XX' with hy₀X | hy₀X'
      · have hX_sub : X ⊆ N₂ :=
          hXO.isPreconnected.subset_right_of_subset_union hN₁o hN₂o hNd
            (subset_union_left.trans (hXX' ▸ hkey2)) ⟨y₀, hy₀X, hy₀N₂⟩
        obtain ⟨y, hyX, rfl⟩ := hbijX.surjOn hx
        exact himg_cl ⟨y, hN₂_cl (hX_sub hyX), rfl⟩
      · have hX'_sub : X' ⊆ N₂ :=
          hX'O.isPreconnected.subset_right_of_subset_union hN₁o hN₂o hNd
            (subset_union_right.trans (hXX' ▸ hkey2)) ⟨y₀, hy₀X', hy₀N₂⟩
        obtain ⟨y, hyX', rfl⟩ := hbijX'.surjOn hx
        exact himg_cl ⟨y, hN₂_cl (hX'_sub hyX'), rfl⟩
    · have hpre_sub : ψ ⁻¹' C ⊆ N₂ :=
        hO_pre.isPreconnected.subset_right_of_subset_union hN₁o hN₂o hNd hkey2 ⟨y₀, hy₀C, hy₀N₂⟩
      obtain ⟨y, rfl⟩ := hsurj x
      exact himg_cl ⟨y, hN₂_cl (hpre_sub hx), rfl⟩
  exact ⟨hout, closure_disc hS hΛ hbd hF hout⟩
theorem compl_closure_nonempty_of_region_tangle [ConnectedSpace S] (hS : IsClosedSurface S)
    {H : Drawing S} {θ : ℕ} {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    (hT : IsRespectfulDrawingTangle H θ T) (hθ : 3 ≤ θ)
    {Λ : Set S} (hΛ : Λ ∈ H.R) (hOArc : IsOArc (subBd Λ)) :
    (closure Λ)ᶜ.Nonempty := by
  classical
  have : T2Space S := hS.2.1
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  by_contra hcompl
  have hcl_univ : closure Λ = univ := compl_empty_iff.mp (not_nonempty_iff_eq_empty.mp hcompl)
  have hΛo : IsOpen Λ := GM11.region_isOpen hΛ
  have hsubBd_eq : subBd Λ = closure Λ \ Λ := by
    rw [subBd_eq_frontier, hΛo.frontier_eq]
  have hHU_eq : H.U = subBd Λ := by
    apply subset_antisymm
    · intro x hx
      rw [hsubBd_eq, hcl_univ]
      exact ⟨mem_univ x, fun hxΛ => GM11.region_subset hΛ hxΛ hx⟩
    · intro x hx
      rw [hsubBd_eq] at hx
      by_contra hxU
      obtain ⟨r, hr, hxr⟩ := GM11.exists_region_of_notMem hxU
      obtain ⟨y, hyr, hyΛ⟩ := mem_closure_iff.mp hx.1 r (GM11.region_isOpen hr) hxr
      have hrΛ := GM11.region_eq_of_mem hr hΛ hyr hyΛ
      exact hx.2 (hrΛ ▸ hxr)
  have hall_R : ∀ r ∈ H.R, r = Λ := fun r hr => by
    obtain ⟨x, hxr⟩ := GM11.region_nonempty hr
    have hxcl : x ∈ closure Λ := hcl_univ ▸ mem_univ x
    obtain ⟨y, hyr, hyΛ⟩ := mem_closure_iff.mp hxcl r (GM11.region_isOpen hr) hxr
    exact GM11.region_eq_of_mem hr hΛ hyr hyΛ
  obtain ⟨K, hK⟩ := GM11.exists_radialDrawing hS hT.1
  have hpre : GM11.PreRad (PaintingOrDrawing.drawing H) K := ⟨hK.1, hK.2.1⟩
  have hmax : GM11.RadMax (PaintingOrDrawing.drawing H) K := hK.2.2
  obtain ⟨ins, hins⟩ := exists_derivedSlope hT hK.2.1
  have hE : H.E.Nonempty := edges_nonempty_of_tangle hS hT (by omega)
  have hpretangle : GM11.IsPretangle H.toHypergraph θ T :=
    ⟨hT.2.1.one_le, hT.2.1.isSeparation, hT.2.1.order_lt, hT.2.1.axiom1, hT.2.1.axiom2⟩
  have heven : IsEvenSlope K (2 * θ) ins :=
    (GM11.theorem_6_5_proof hS hE hpretangle hT.2.2 hK hins).1 hT.2.1
  obtain ⟨c₀, ⟨hc₀Λ, hc₀V⟩, -⟩ := hK.2.1.2.2.1 Λ hΛ
  have hKV_diff : K.V \ H.V ⊆ {c₀} := by
    rintro w ⟨hwV, hwn⟩
    obtain ⟨r, hr, hwr⟩ := hK.2.1.2.2.2.1 w ⟨hwV, hwn⟩
    rw [hall_R r hr] at hwr
    exact mem_singleton_iff.mpr (GM11.hub_unique hpre hΛ hc₀Λ hc₀V hwr hwV)
  obtain ⟨e₀, he₀⟩ := id hE
  obtain ⟨p₀, hp₀⟩ := he₀.1
  have hp₀K : p₀ ∉ K.U :=
    disjoint_left.mp (GM11.edge_disjoint hpre he₀) hp₀
  obtain ⟨s, hs, hp₀s⟩ := exists_region_of_notMem hp₀K
  have he₀s : e₀ ⊆ s :=
    subset_region hs he₀.2.2.1.isConnected.isPreconnected (GM11.edge_disjoint hpre he₀) hp₀ hp₀s
  have hperim : GM11.perimeterLength K s < 2 * θ :=
    (GM11.perimeterLength_le_four hpre hS hmax hE hs).trans_lt (by omega)
  obtain ⟨C_s, hCs_circ, hCs_sub, hCs_len, hs_sub⟩ := heven s hs hperim
  obtain ⟨hΔ_disc, hΔ_bd, hΔ_mem⟩ := hins C_s hCs_circ hCs_sub hCs_len
  have hbip := GM11.bipartite_of_preRadial hK.2.1
  have hbC : ∀ e x y, C_s.toGraph.IsLink e x y → (x ∈ K.V \ H.V ↔ y ∉ K.V \ H.V) := by
    intro e x y hl
    have hlinkK : K.toGraph.IsLink e x y := by
      refine ⟨hCs_sub.2 hl.1, hCs_sub.1 hl.2.1, hCs_sub.1 hl.2.2.1, ?_⟩
      rw [← hCs_sub.closure_inter_V hl.1]
      exact hl.2.2.2
    have hxy := hbip e x y hlinkK
    have hxK : x ∈ K.V := hCs_sub.1 hl.2.1
    have hyK : y ∈ K.V := hCs_sub.1 hl.2.2.1
    simp only [mem_sdiff, hxK, hyK, true_and]
    tauto
  obtain ⟨u₀, W, ⟨hnd, hed⟩, hpos, hCV, hCE⟩ := id hCs_circ
  have hlenW : C_s.length = W.length := by
    rw [Drawing.length, hCE]
    have h : {e | e ∈ W.edges} = (W.edges.toFinset : Set (Set S)) := by ext; simp
    rw [h, ncard_coe_finset, List.toFinset_card_of_nodup hed]
    rfl
  have hcW := GM11.two_mul_count_le (K.V \ H.V) hbC W
  have htail_sub : ((W.support.tail.filter (· ∈ K.V \ H.V)).toFinset : Set S) ⊆ {c₀} := by
    intro x hx
    have hx' : x ∈ W.support.tail ∧ x ∈ K.V \ H.V := by simpa using hx
    exact hKV_diff hx'.2
  have hcount_le : W.support.tail.countP (· ∈ K.V \ H.V) ≤ 1 := by
    have hf : (W.support.tail.filter (· ∈ K.V \ H.V)).Nodup := hnd.filter _
    have hle := ncard_le_ncard htail_sub (finite_singleton c₀)
    rw [ncard_coe_finset, List.toFinset_card_of_nodup hf, ← List.countP_eq_length_filter,
      ncard_singleton] at hle
    exact hle
  obtain ⟨_, _, hcard2⟩ := circuit_props_of_preRadial hK.2.1 hCs_circ hCs_sub
  have hcard_HV : (C_s.U ∩ H.V).ncard ≤ 1 := by omega
  have hinter_eq : C_s.U ∩ subBd Λ = C_s.U ∩ H.V := by
    rw [← hHU_eq]
    ext x
    constructor
    · rintro ⟨hxC, hxH⟩
      have : x ∈ (PaintingOrDrawing.drawing H).U ∩ K.U := ⟨hxH, hCs_sub.U_subset hxC⟩
      rw [hK.2.1.1] at this
      exact ⟨hxC, this⟩
    · rintro ⟨hxC, hxV⟩
      exact ⟨hxC, H.V_subset_U hxV⟩
  have hcard_bd : (C_s.U ∩ subBd Λ).ncard ≤ 1 := by
    rw [hinter_eq]
    exact hcard_HV
  have hfin_bd : (C_s.U ∩ subBd Λ).Finite := by
    rw [hinter_eq]
    exact H.finite_V.subset inter_subset_right
  have hconn_sdiff : IsPreconnected (subBd Λ \ C_s.U) :=
    IsOArc.isPreconnected_sdiff_of_ncard_le_one hOArc hfin_bd hcard_bd
  have hfr_ins : frontier (ins C_s) = C_s.U := by
    rw [← subBd_eq_frontier, hΔ_bd]
  have hdis_fr : Disjoint (subBd Λ \ C_s.U) (frontier (ins C_s)) := by
    rw [hfr_ins]
    exact disjoint_sdiff_left
  have hp₀_sdiff : p₀ ∈ subBd Λ \ C_s.U :=
    ⟨hHU_eq ▸ (he₀.2.1 hp₀).1, fun h => hp₀K (hCs_sub.U_subset h)⟩
  have hp₀_ins : p₀ ∈ ins C_s := hs_sub (he₀s hp₀)
  have hsub_ins : subBd Λ \ C_s.U ⊆ ins C_s :=
    (GM11.subset_or_disjoint_of_frontier hΔ_disc.isCompact.isClosed hconn_sdiff hdis_fr).resolve_right
      fun hd => disjoint_left.mp hd hp₀_sdiff hp₀_ins
  have hHU_sub_ins : H.U ⊆ ins C_s := by
    rw [hHU_eq]
    intro x hx
    by_cases hxC : x ∈ C_s.U
    · rw [← hfr_ins] at hxC
      exact hΔ_disc.isCompact.isClosed.frontier_subset hxC
    · exact hsub_ins ⟨hx, hxC⟩
  refine hT.2.1.axiom2 hΔ_mem hΔ_mem hΔ_mem (Hypergraph.ext ?_ ?_ ?_) |>.elim
  · ext v
    exact ⟨by rintro ((h | h) | h) <;> exact h.1,
      fun hv => Or.inl (Or.inl ⟨hv, hHU_sub_ins (H.V_subset_U hv)⟩)⟩
  · ext e
    exact ⟨by rintro ((h | h) | h) <;> exact h.1,
      fun he => Or.inl (Or.inl ⟨he, fun x hx => hHU_sub_ins ((he.2.1 hx).1)⟩)⟩
  · funext e v
    apply propext
    exact ⟨by rintro ((h | h) | h) <;> exact h.1,
      fun hi => Or.inl (Or.inl ⟨hi,
        fun x hx => hHU_sub_ins ((hi.1.2.1 hx).1),
        hHU_sub_ins (H.V_subset_U hi.2.1)⟩)⟩
theorem isClosedDisc_closure_of_region_tangle [ConnectedSpace S] (hS : IsClosedSurface S)
    {H : Drawing S} {θ : ℕ} {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    (hT : IsRespectfulDrawingTangle H θ T) (hθ : 3 ≤ θ)
    {Λ : Set S} (hΛ : Λ ∈ H.R) (hOArc : IsOArc (subBd Λ)) :
    (∀ x ∈ closure Λ \ Λ, x ∈ closure (closure Λ)ᶜ) ∧
      IsClosedDisc (closure Λ) ∧ discBd (closure Λ) = subBd Λ ∧
      subBd (closure Λ) = subBd Λ ∧ discInt (closure Λ) = Λ := by
  have : T2Space S := hS.2.1
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  have hS_surf : IsSurface S := IsClosedSurface.isSurface hS
  have hbd_empty : bd S = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => hx (hS.2.2 x)
  have hΛ_open : IsOpen Λ := GM11.region_isOpen hΛ
  have hΛ_disc : IsOpenDisc Λ := hT.1.2 Λ hΛ
  have hsubBd_eq : closure Λ \ Λ = subBd Λ := by
    rw [subBd_eq_frontier, hΛ_open.frontier_eq]
  have hbd_disj : Disjoint (closure Λ) (bd S) := by
    rw [hbd_empty]
    exact disjoint_empty _
  have hcompl := compl_closure_nonempty_of_region_tangle hS hT hθ hΛ hOArc
  obtain ⟨hout, hCD, hdiscBd⟩ :=
    closure_disc_of_compl_nonempty hS_surf hΛ_disc hbd_disj (hsubBd_eq ▸ hOArc) hcompl
  rw [hsubBd_eq] at hdiscBd
  have hsubBd_cl : subBd (closure Λ) = subBd Λ := by
    rw [subBd_eq_frontier, GM11.IsClosedDisc.frontier_eq_discBd hS hCD, hdiscBd]
  have hdiscInt : discInt (closure Λ) = Λ := by
    rw [discInt, hdiscBd, ← hsubBd_eq]
    ext x
    simp only [mem_sdiff, not_and, not_not]
    exact ⟨fun ⟨hx, h⟩ => h hx, fun hx => ⟨subset_closure hx, fun _ => hx⟩⟩
  exact ⟨hout, hCD, hdiscBd, hsubBd_cl, hdiscInt⟩
end GraphMinor.GM15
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
open GraphMinor.GM14 GraphMinor.GM15 Graph Function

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

end Maps
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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

open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
section
variable {S : Type} [TopologicalSpace S] [T2Space S]
theorem readSide (H : Drawing S) (n : ℕ) (W : Set (Hypergraph S (Set S) × Hypergraph S (Set S))) :
    (drawingSide S).choose H.U H.V n (pairCode _ _ W) ↔ IsTangle H.toHypergraph n W := by
  rw [(drawingSide S).choose_spec,cellsOn_eq]
  constructor
  · rintro ⟨G,h,k⟩
    have e : G = incidCode _ _ H.toHypergraph := Subtype.ext h
    subst G
    exact (readTangle _ _ _).mp k
  · intro h
    exact ⟨incidCode _ _ H.toHypergraph,rfl,(readTangle _ _ _).mpr h⟩


end
def ClosureLaw : Prop :=
  ∀ {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S], IsClosedSurface S →
    ∀ {H : Drawing S} {n : ℕ} {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))},
    IsRespectfulDrawingTangle H n T → 3 ≤ n → ∀ {L : Set S}, L ∈ H.R → IsOArc (subBd L) →
      (∀ x ∈ closure L \ L, x ∈ closure (closure L)ᶜ) ∧ IsClosedDisc (closure L) ∧
      discBd (closure L) = subBd L ∧ subBd (closure L) = subBd L ∧ discInt (closure L) = L

set_option maxHeartbeats 900000 in
theorem readClose : closureBound.choose ↔ ClosureLaw := by
  rw [closureBound.choose_spec]
  constructor
  · intro h S top t2 hc hs H n T a b L
    exact h S H.U H.V n (pairCode _ _ T) L ((readDrawing _ _).mpr ⟨H,rfl,rfl⟩)
      ((readSealed S).mpr hs) ((readRespect H n T).mpr ⟨a.1,a.2.2⟩)
      ((readSide H n T).mpr a.2.1) b
  · intro h S top t2 hc R P B C U V n T L g hs a b i
    obtain ⟨H,rfl,rfl⟩ := (readDrawing _ _).mp g
    obtain ⟨T,rfl⟩ := (pairCode S (Set S)).surjective T
    have w := (readRespect H n T).mp a
    exact h ((readSealed S).mp hs) (H := H) (T := T) ⟨w.1,(readSide H n T).mp b,w.2⟩ i (L := L)

end

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1.H1 := by
  intro he hs
  letI : SurfaceFacts := readSurface hs
  letI : BoundaryInput := ⟨OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.boundaryDiscs.choose_spec.mp he⟩
  apply readClose.mpr
  intro S top t2 h hs H n T hT hn L
  exact GraphMinor.GM15.isClosedDisc_closure_of_region_tangle hs hT hn (Λ := L)
