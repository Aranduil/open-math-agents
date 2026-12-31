import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
-- Adapted to Lean 4.33.1 from GraphMinor 89c19b2f, M. Hajiaghayi & M. JafariRaviz, Apache-2.0.
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Fin.Basic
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
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.PathConnected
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
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Combinatorics.Graph.Lattice
import Mathlib.Combinatorics.Graph.Maps
import Mathlib.Combinatorics.Graph.Simple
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
import Mathlib.Data.DFinsupp.WellFounded
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Forall2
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
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.FieldTheory.Finiteness
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.GroupTheory.GroupAction.Period
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Countable
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Minimal
import Mathlib.Order.OrderIsoNat
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.WellFoundedSet
import Mathlib.Order.WellQuasiOrder
import Mathlib.Order.WithBot
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Path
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
def IsSimplyConnectedSet {S : Type} [TopologicalSpace S] (Z : Set S) : Prop :=
  IsPathConnected Z ∧
    ∀ φ : C(Circle, S), Set.range φ ⊆ Z → ClosedCurveIsNullHomotopicIn Z φ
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
  open_disc : OpenDiscStatement
  exists_disc_around : ∀ {S : Type} [TopologicalSpace S] [T2Space S] (hman : ∀ x : S, IsManifoldPoint x) {Δ W : Set S}
      (hΔ : IsClosedDisc Δ) (hint : ∀ x ∈ discBd Δ, IsInteriorPoint x) (hW : IsOpen W)
      (hsub : discBd Δ ⊆ W),
      ∃ Δ', IsClosedDisc Δ' ∧ Δ ⊆ Δ' \ discBd Δ' ∧ Δ' ⊆ Δ ∪ W
  exists_bdMatch_closedInner : ∀ {F F' : Set ℂ} (hF : Nonempty (Circle ≃ₜ F))
      (hF' : Nonempty (Circle ≃ₜ F')) {h₀ k₀ : ℂ → ℂ} (m : BdMatch F F' h₀ k₀),
      ∃ ψ χ : ℂ → ℂ, BdMatch (closedInner F) (closedInner F') ψ χ ∧ EqOn ψ h₀ F
  cuff_statement : CuffStatement
  jordan_complex : ∀ {F : Set ℂ} (φ : Circle ≃ₜ F),
      ∃ A B, IsJordanSplit F A B ∧ Bornology.IsBounded A ∧ ¬ Bornology.IsBounded B
  exists_arc_of_path : ∀ {X : Type} [TopologicalSpace X] [T2Space X] {γ : unitInterval → X} (hγ : Continuous γ) (h01 : γ 0 ≠ γ 1),
      ∃ e : unitInterval → X, Continuous e ∧ Function.Injective e ∧ e 0 = γ 0 ∧ e 1 = γ 1 ∧
        range e ⊆ range γ
  oarc_eq : ∀ {T : Type} [TopologicalSpace T] [T2Space T] {C X : Set T} (φ : Circle ≃ₜ C) (hX : IsOArc X) (hs : X ⊆ C),
      X = C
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
  exact ⟨f0,f7,f12,f13,f14,f16,f17,f19,f20⟩
class ArcFacts : Prop where
  disc_union : DiscUnionStatement
  sphere_disc : SphereDiscStatement
  exists_edge_lens : ∀ {T : Type} [TopologicalSpace T] (hT : IsClosedSurface T) {L : Set T} {u v : T} (hL : IsLineWithEnds L u v) (huv : u ≠ v) {Z : Set T} (hZ : IsClosed Z) (hLZ : L ∩ Z ⊆ {u, v}),
    ∃ D A B, IsClosedDisc D ∧ L ⊆ D ∧ D ∩ Z ⊆ {u, v} ∧ u ∈ discBd D ∧ v ∈ discBd D ∧ discBd D ∩ L ⊆ {u, v} ∧
      D = A ∪ B ∪ L ∧ IsPreconnected A ∧ IsPreconnected B ∧ A.Nonempty ∧ B.Nonempty ∧ Disjoint A L ∧ Disjoint B L ∧ L ⊆ closure A ∧ L ⊆ closure B ∧
      (∃ p : Path u v, range p ⊆ D ∧ ∀ t : unitInterval, 0 < t → t < 1 → p t ∈ A) ∧ (∃ p : Path u v, range p ⊆ D ∧ ∀ t : unitInterval, 0 < t → t < 1 → p t ∈ B)

set_option maxHeartbeats 1600000 in
theorem readArcs (h : OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.arcSystems.choose) : ArcFacts := by
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9⟩ := OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.arcSystems.choose_spec.mp h
  exact ⟨f0,f2,f7⟩
class BoundaryInput : Prop where
  epstein : GraphMinor.Surface.EpsteinStatement
end
section
variable [sf : SurfaceFacts] [ep : BoundaryInput] [arc : ArcFacts]
include sf ep arc
open SurfaceFacts BoundaryInput ArcFacts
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
theorem subset_inner (h : IsJordanParts F) {C : Set ℂ} (hC : IsPreconnected C) (hF : Disjoint C F)
    (hne : (C ∩ inner F).Nonempty) : C ⊆ inner F := by
  have hsub : C ⊆ inner F ∪ outer F := by
    rw [h.union_eq]
    exact fun z hz hzF => Set.disjoint_left.mp hF hz hzF
  exact hC.subset_left_of_subset_union h.isOpen_inner h.isOpen_outer h.disjoint hsub hne
end IsJordanParts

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
open Set Topology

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
theorem span_V (V' : Set S) (E' : Set (Set S)) : (Γ.span V' E').V = Γ.spanV V' E' := rfl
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
open Set Topology GraphMinor.Surface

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
theorem subBd_eq_frontier' (X : Set S) : frontier X = subBd X := by
  rw [frontier_eq_closure_inter_closure, subBd, compl_eq_univ_sdiff]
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
open Set Topology GraphMinor.Surface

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

theorem convex_closedUnitDisc : Convex ℝ ClosedUnitDisc :=
  convex_closedBall 0 1
theorem convex_openUnitDisc : Convex ℝ OpenUnitDisc :=
  convex_ball 0 1
theorem zero_mem_closedUnitDisc : (0 : EuclideanPlane) ∈ ClosedUnitDisc :=
  mem_closedBall_self zero_le_one
theorem zero_mem_openUnitDisc : (0 : EuclideanPlane) ∈ OpenUnitDisc :=
  mem_ball_self zero_lt_one
theorem isPathConnected_closedUnitDisc : IsPathConnected ClosedUnitDisc :=
  convex_closedUnitDisc.isPathConnected ⟨0, zero_mem_closedUnitDisc⟩
theorem isPathConnected_openUnitDisc : IsPathConnected OpenUnitDisc :=
  convex_openUnitDisc.isPathConnected ⟨0, zero_mem_openUnitDisc⟩
theorem IsClosedDisc.isPathConnected {S : Type} [TopologicalSpace S] {Δ : Set S}
    (hΔ : IsClosedDisc Δ) : IsPathConnected Δ := by
  rcases hΔ with ⟨h⟩
  have hpc : PathConnectedSpace ClosedUnitDisc :=
    isPathConnected_iff_pathConnectedSpace.mp isPathConnected_closedUnitDisc
  have hpc' : PathConnectedSpace Δ := h.surjective.pathConnectedSpace h.continuous
  exact isPathConnected_iff_pathConnectedSpace.mpr hpc'
theorem IsOpenDisc.isPathConnected {S : Type} [TopologicalSpace S] {Λ : Set S}
    (hΛ : IsOpenDisc Λ) : IsPathConnected Λ := by
  rcases hΛ with ⟨_, ⟨h⟩⟩
  have hpc : PathConnectedSpace OpenUnitDisc :=
    isPathConnected_iff_pathConnectedSpace.mp isPathConnected_openUnitDisc
  have hpc' : PathConnectedSpace Λ := h.surjective.pathConnectedSpace h.continuous
  exact isPathConnected_iff_pathConnectedSpace.mpr hpc'
theorem IsOpenDisc.isSimplyConnectedSet {S : Type} [TopologicalSpace S] {Λ : Set S}
    (hΛ : IsOpenDisc Λ) : IsSimplyConnectedSet Λ := by
  refine ⟨hΛ.isPathConnected, fun φ hφ => ?_⟩
  rcases hΛ with ⟨_, ⟨e⟩⟩
  let c0 : OpenUnitDisc := ⟨0, zero_mem_openUnitDisc⟩
  refine ⟨(e c0).1, (e c0).2, ?_⟩
  let lift : C(Circle, OpenUnitDisc) :=
    ⟨fun x => e.symm ⟨φ x, hφ (mem_range_self x)⟩,
      e.symm.continuous.comp (φ.continuous.subtype_mk _)⟩
  have hmem : ∀ p : Circle × unitInterval,
      (1 - (p.2 : ℝ)) • (lift p.1).1 + (p.2 : ℝ) • (0 : EuclideanPlane) ∈ OpenUnitDisc := by
    intro p
    exact convex_openUnitDisc (lift p.1).2 zero_mem_openUnitDisc
      (sub_nonneg.mpr p.2.2.2) p.2.2.1 (sub_add_cancel 1 (p.2 : ℝ))
  let Ψ : C(Circle × unitInterval, S) :=
    ⟨fun p => (e ⟨(1 - (p.2 : ℝ)) • (lift p.1).1 + (p.2 : ℝ) • 0, hmem p⟩).1,
      continuous_subtype_val.comp (e.continuous.comp
        ((Continuous.add
          (Continuous.smul (continuous_const.sub (continuous_subtype_val.comp continuous_snd))
            (continuous_subtype_val.comp (lift.continuous.comp continuous_fst)))
          (Continuous.smul (continuous_subtype_val.comp continuous_snd) continuous_const)).subtype_mk
          hmem))⟩
  refine ⟨Ψ, fun p => (e ⟨_, hmem p⟩).2, ?_, ?_⟩
  · intro x
    have hx : (⟨(1 - ((x, (0 : unitInterval)).2 : ℝ)) • (lift (x, (0 : unitInterval)).1).1 +
        ((x, (0 : unitInterval)).2 : ℝ) • 0, hmem (x, 0)⟩ : OpenUnitDisc) = lift x := by
      ext; simp
    change (e ⟨_, hmem (x, 0)⟩).1 = φ x
    rw [hx]
    exact congrArg Subtype.val (e.apply_symm_apply _)
  · intro x
    have hx : (⟨(1 - ((x, (1 : unitInterval)).2 : ℝ)) • (lift (x, (1 : unitInterval)).1).1 +
        ((x, (1 : unitInterval)).2 : ℝ) • 0, hmem (x, 1)⟩ : OpenUnitDisc) = c0 := by
      ext; simp [c0]
    change (e ⟨_, hmem (x, 1)⟩).1 = (e c0).1
    rw [hx]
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
namespace GraphMinor.Surface
open Set Topology Metric

variable {X : Type} [TopologicalSpace X]
noncomputable def lerpI (s t r : unitInterval) : unitInterval :=
  ⟨(1 - r.1) * s.1 + r.1 * t.1, by
    have h1 := s.2
    have h2 := t.2
    have h3 := r.2
    constructor
    · have := mul_nonneg (sub_nonneg.mpr h3.2) h1.1
      have := mul_nonneg h3.1 h2.1
      linarith
    · have := mul_le_mul_of_nonneg_left h1.2 (sub_nonneg.mpr h3.2)
      have := mul_le_mul_of_nonneg_left h2.2 h3.1
      linarith⟩
theorem continuous_lerpI (s t : unitInterval) : Continuous (lerpI s t) := by
  refine Continuous.subtype_mk ?_ _
  fun_prop
theorem lerpI_zero (s t : unitInterval) : lerpI s t 0 = s := Subtype.ext (by simp [lerpI])
theorem lerpI_one (s t : unitInterval) : lerpI s t 1 = t := Subtype.ext (by simp [lerpI])
theorem lerpI_injective {s t : unitInterval} (h : s ≠ t) : Function.Injective (lerpI s t) := by
  intro r r' he
  have h1 : (1 - r.1) * s.1 + r.1 * t.1 = (1 - r'.1) * s.1 + r'.1 * t.1 := congrArg Subtype.val he
  have h2 : (r.1 - r'.1) * (t.1 - s.1) = 0 := by linarith
  have h3 : t.1 - s.1 ≠ 0 := fun h0 => h (Subtype.ext (by linarith))
  have h4 : r.1 - r'.1 = 0 := (mul_eq_zero.mp h2).resolve_right h3
  exact Subtype.ext (by linarith)
theorem range_lerpI {s t : unitInterval} (h : s ≤ t) : range (lerpI s t) = Icc s t := by
  ext x
  constructor
  · rintro ⟨r, rfl⟩
    have h1 : s.1 ≤ t.1 := h
    constructor
    · show s.1 ≤ (1 - r.1) * s.1 + r.1 * t.1
      nlinarith [r.2.1]
    · show (1 - r.1) * s.1 + r.1 * t.1 ≤ t.1
      nlinarith [r.2.2]
  · rintro ⟨h1, h2⟩
    have h1' : s.1 ≤ x.1 := h1
    have h2' : x.1 ≤ t.1 := h2
    by_cases hst : s = t
    · refine ⟨0, ?_⟩
      rw [lerpI_zero]
      exact le_antisymm h1 (hst ▸ h2)
    · have hlt : 0 < t.1 - s.1 := by
        have : s.1 ≠ t.1 := fun h0 => hst (Subtype.ext h0)
        have h3 : s.1 ≤ t.1 := h
        exact sub_pos.mpr (lt_of_le_of_ne h3 this)
      refine ⟨⟨(x.1 - s.1) / (t.1 - s.1), div_nonneg (by linarith) hlt.le, ?_⟩, ?_⟩
      · rw [div_le_one hlt]
        linarith
      · apply Subtype.ext
        show (1 - (x.1 - s.1) / (t.1 - s.1)) * s.1 + (x.1 - s.1) / (t.1 - s.1) * t.1 = x.1
        field_simp
        ring
noncomputable def subArc (a : unitInterval → X) (s t : unitInterval) : unitInterval → X := a ∘ lerpI s t
omit [TopologicalSpace X] in
theorem subArc_zero (a : unitInterval → X) (s t : unitInterval) : subArc a s t 0 = a s := by
  simp [subArc, lerpI_zero]
omit [TopologicalSpace X] in
theorem subArc_one (a : unitInterval → X) (s t : unitInterval) : subArc a s t 1 = a t := by
  simp [subArc, lerpI_one]
theorem IsArcMap.sub {a : unitInterval → X} (ha : IsArcMap a) {s t : unitInterval} (h : s ≠ t) :
    IsArcMap (subArc a s t) :=
  ⟨ha.1.comp (continuous_lerpI s t), ha.2.comp (lerpI_injective h)⟩
omit [TopologicalSpace X] in
theorem range_subArc (a : unitInterval → X) {s t : unitInterval} (h : s ≤ t) :
    range (subArc a s t) = a '' Icc s t := by
  rw [subArc, range_comp, range_lerpI h]
end GraphMinor.Surface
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
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric

variable {S : Type} [TopologicalSpace S]
theorem IsArcMap.isLineWithEnds [T2Space S] {a : unitInterval → S} (ha : IsArcMap a) :
    IsLineWithEnds (range a) (a 0) (a 1) := by
  have hemb : IsEmbedding a := (ha.1.isClosedEmbedding ha.2).isEmbedding
  exact ⟨hemb.toHomeomorph, rfl, rfl⟩
theorem IsLineWithEnds.exists_arc {L : Set S} {u v : S} (h : IsLineWithEnds L u v) :
    ∃ a : unitInterval → S, IsArcMap a ∧ range a = L ∧ a 0 = u ∧ a 1 = v := by
  obtain ⟨f, h0, h1⟩ := h
  refine ⟨fun t => (f t).1, ⟨continuous_subtype_val.comp f.continuous,
    fun s t he => f.injective (Subtype.ext he)⟩, ?_, h0, h1⟩
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact (f t).2
  · intro hx
    exact ⟨f.symm ⟨x, hx⟩, by simp⟩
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
def mapDrawingHomeo {S' : Type} [TopologicalSpace S'] (α : S ≃ₜ S') (H : Drawing S) :
    Drawing S' where
  U := α '' H.U
  V := α '' H.V
  V_subset_U := image_mono H.V_subset_U
  isClosed_U := (α.isClosed_image).mpr H.isClosed_U
  finite_V := H.finite_V.image α
  finite_edges := by
    have hdiff : α '' H.U \ α '' H.V = α '' (H.U \ H.V) :=
      (image_sdiff α.injective H.U H.V).symm
    rw [hdiff, arcComponentsIn_image_homeo]
    exact H.finite_edges.image (image α)
  edge_cond := by
    have hdiff : α '' H.U \ α '' H.V = α '' (H.U \ H.V) :=
      (image_sdiff α.injective H.U H.V).symm
    intro e' he'
    rw [hdiff, arcComponentsIn_image_homeo] at he'
    rcases he' with ⟨e, he, rfl⟩
    have hcap : closure (α '' e) ∩ α '' H.V = α '' (closure e ∩ H.V) := by
      rw [← α.image_closure, ← Set.image_inter α.injective]
    rcases H.edge_cond e he with ⟨u, v, huv, hcap_e, hL⟩ | ⟨u, hcap_e, hO⟩
    · left
      refine ⟨α u, α v, fun h => huv (α.injective h), ?_, ?_⟩
      · rw [hcap, hcap_e, image_pair]
      · rw [← α.image_closure]
        rcases hL with ⟨f, hf0, hf1⟩
        refine ⟨f.trans (α.image (closure e)), ?_, ?_⟩
        · change α (f 0).1 = α u
          rw [hf0]
        · change α (f 1).1 = α v
          rw [hf1]
    · right
      refine ⟨α u, ?_, ?_⟩
      · rw [hcap, hcap_e, image_singleton]
      · rw [← α.image_closure]
        rcases hO with ⟨f⟩
        exact ⟨f.trans (α.image (closure e))⟩
end GraphMinor.GM07
end
section
namespace GraphMinor.GM19
open Set Function Topology GraphMinor.Surface GraphMinor.GM11

variable {S : Type} [TopologicalSpace S]
abbrev Drawing (S : Type) [TopologicalSpace S] := Surface.Drawing S
namespace Drawing
structure IsGM19Drawing (G : Drawing S) : Prop where
  no_loops : ∀ e ∈ G.E, (tilde e).ncard = 2 ∧ (tilde e).Finite ∧
    IsLine (closure e) ∧ lineEnds (closure e) = tilde e
  border_or_disjoint : ∀ e ∈ G.E, e ⊆ bd S ∨ Disjoint e (bd S)
def regions (G : Drawing S) : Set (Set S) := componentsIn G.Uᶜ
def IsNormal (G : Drawing S) (X : Set S) : Prop := X ∩ G.U ⊆ G.V
def adj (G : Drawing S) : SimpleGraph S where
  Adj x y := x ≠ y ∧ x ∈ G.V ∧ y ∈ G.V ∧ ∃ e ∈ G.E, x ∈ tilde e ∧ y ∈ tilde e
  symm := ⟨fun _ _ ⟨h, hx, hy, e, he, hxe, hye⟩ ↦ ⟨h.symm, hy, hx, e, he, hye, hxe⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
def IsCircuitOf [T1Space S] (C G : Drawing S) : Prop :=
  C.IsSubdrawing G ∧ C.IsCircuit
end Drawing
namespace Surface.Drawing
end Surface.Drawing
namespace Painting
def regions (Γ : Painting S) : Set (Set S) := componentsIn Γ.Uᶜ
def skU (Γ : Painting S) : Set S :=
  Γ.V ∪ (⋃ e ∈ {e ∈ Γ.E | (tilde e).ncard = 2}, e) ∪
    (⋃ e ∈ {e ∈ Γ.E | (tilde e).ncard = 3}, discBd (closure e))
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
def RespectsFrame (Φ : Frame S) (Γ : Painting S) (σe : Set S → Set S) : Prop :=
  ∀ e ∈ Γ.E, Painting.IsBorder e →
    Painting.IsBorder (σe e) ∧ ∀ s ∈ Φ.sides, e ⊆ s ↔ σe e ⊆ s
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
end RadialDrawing
noncomputable def Painting.rep {Shat : Type} [TopologicalSpace Shat] [T2Space Shat]
    {cap : IsCappedSurface S Shat} {Γ : Painting S} (rad : RadialDrawing cap Γ) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ F : Drawing Shat,
    F.IsCircuitOf rad.G ∧ ¬ IsNullHomotopicOArc F.U ∧ n = (F.E.ncard / 2 : ℕ)}
noncomputable def Drawing.rep (G : Drawing S) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ F : Set S,
    IsOArc F ∧ G.IsNormal F ∧ ¬ IsNullHomotopicOArc F ∧ n = ((F ∩ G.V).ncard : ℕ)}
structure IsEnlargement {S₁ S₂ : Type} [TopologicalSpace S₁] [TopologicalSpace S₂]
    (G : Drawing S₁) (G' : Drawing S₂) (σv : S₁ → Drawing S₂) (σe : Set S₁ → Set S₂) : Prop where
  edge_mem : ∀ e ∈ G.E, σe e ∈ G'.E
  edge_injOn : InjOn σe G.E
  vertex_subdrawing : ∀ v ∈ G.V, (σv v).IsSubdrawing G'
  vertex_nonempty : ∀ v ∈ G.V, ((σv v).V).Nonempty
  vertex_connected : ∀ v ∈ G.V, ((σv v).adj.induce (σv v).V).Preconnected
  vertex_disjoint : ∀ v₁ ∈ G.V, ∀ v₂ ∈ G.V, v₁ ≠ v₂ → Disjoint (σv v₁).V (σv v₂).V
  ends_iff : ∀ e ∈ G.E, ∀ v ∈ G.V, ((σv v).V ∩ tilde (σe e)).Nonempty ↔ v ∈ tilde e
structure Drawing.IsBlock (G : Drawing S) : Prop where
  nonempty_V : G.V.Nonempty
  connected : (G.adj.induce G.V).Preconnected
  biconnected : ∀ v ∈ G.V, (G.adj.induce (G.V \ {v})).Preconnected
namespace Surface.Drawing
end Surface.Drawing
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface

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
open Set Topology GraphMinor.Surface Metric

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
variable [T1Space S] {Γ' : Drawing S} {θ : ℕ}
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
theorem isQuotientMap_arcParam (z : Circle) : IsQuotientMap (arcParam z) :=
  (arcParam z).continuous.isClosedMap.isQuotientMap (arcParam z).continuous
    (arcParam_surjective z)
theorem isQuotientMap_arcParam_prod (z : Circle) :
    IsQuotientMap ((arcParam z).prodMap (ContinuousMap.id I)) := by
  have hc := ((arcParam z).prodMap (ContinuousMap.id I)).continuous
  exact hc.isClosedMap.isQuotientMap hc ((arcParam_surjective z).prodMap Function.surjective_id)
private theorem loop_factors {T : Type} (z : Circle) (f : I → T) (h : f 0 = f 1) :
    Function.FactorsThrough f (arcParam z) := by
  intro a b hab
  rcases arcParam_eq_iff z hab with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact h
  · exact h.symm
private theorem cylinder_factors {T : Type} (z : Circle) (F : I × I → T)
    (h : ∀ v, F (0, v) = F (1, v)) :
    Function.FactorsThrough F ((arcParam z).prodMap (ContinuousMap.id I)) := by
  rintro ⟨a, u⟩ ⟨b, v⟩ hab
  have h₁ : arcParam z a = arcParam z b := (Prod.ext_iff.mp hab).1
  have h₂ : u = v := (Prod.ext_iff.mp hab).2
  subst h₂
  rcases arcParam_eq_iff z h₁ with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact h u
  · exact (h u).symm
noncomputable def loopLift {T : Type} [TopologicalSpace T] (z : Circle) (f : C(I, T))
    (h : f 0 = f 1) : C(Circle, T) :=
  (isQuotientMap_arcParam z).lift f (loop_factors z f h)
@[simp] theorem loopLift_apply {T : Type} [TopologicalSpace T] (z : Circle) (f : C(I, T))
    (h : f 0 = f 1) (t : I) : loopLift z f h (arcParam z t) = f t :=
  DFunLike.congr_fun ((isQuotientMap_arcParam z).lift_comp f (loop_factors z f h)) t
noncomputable def cylinderLift {T : Type} [TopologicalSpace T] (z : Circle) (F : C(I × I, T))
    (h : ∀ v, F (0, v) = F (1, v)) : C(Circle × I, T) :=
  (isQuotientMap_arcParam_prod z).lift F (cylinder_factors z F h)
@[simp] theorem cylinderLift_apply {T : Type} [TopologicalSpace T] (z : Circle) (F : C(I × I, T))
    (h : ∀ v, F (0, v) = F (1, v)) (t v : I) :
    cylinderLift z F h (arcParam z t, v) = F (t, v) :=
  DFunLike.congr_fun ((isQuotientMap_arcParam_prod z).lift_comp F (cylinder_factors z F h))
    (t, v)
section Paths
variable {T : Type} [TopologicalSpace T]
theorem homotopic_of_square {a b c d : T} (F : C(I × I, T)) (pb : Path a b) (pr : Path b d)
    (pl : Path a c) (pt : Path c d) (hb : ∀ s, F (s, 0) = pb s) (hr : ∀ v, F (1, v) = pr v)
    (hl : ∀ v, F (0, v) = pl v) (ht : ∀ s, F (s, 1) = pt s) :
    (pb.trans pr).Homotopic (pl.trans pt) := by
  obtain rfl : F (0, 0) = a := by simpa using hb 0
  obtain rfl : F (1, 0) = b := by simpa using hb 1
  obtain rfl : F (0, 1) = c := by simpa using hl 1
  obtain rfl : F (1, 1) = d := by simpa using hr 1
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  let idp : Path (0 : I) 1 := ⟨ContinuousMap.id I, rfl, rfl⟩
  let bottom : Path ((0, 0) : I × I) (1, 0) := idp.prod (Path.refl 0)
  let right : Path ((1, 0) : I × I) (1, 1) := (Path.refl 1).prod idp
  let left : Path ((0, 0) : I × I) (0, 1) := (Path.refl 0).prod idp
  let top : Path ((0, 1) : I × I) (1, 1) := idp.prod (Path.refl 1)
  have h := (SimplyConnectedSpace.paths_homotopic (bottom.trans right) (left.trans top)).map F
  rw [Path.map_trans, Path.map_trans] at h
  have e₁ : bottom.map F.continuous = pb := Path.ext (funext fun s => hb s)
  have e₂ : right.map F.continuous = pr := Path.ext (funext fun s => hr s)
  have e₃ : left.map F.continuous = pl := Path.ext (funext fun s => hl s)
  have e₄ : top.map F.continuous = pt := Path.ext (funext fun s => ht s)
  rwa [e₁, e₂, e₃, e₄] at h
theorem loop_homotopic_refl {a c : T} (γ : Path a a) (F : C(I × I, T))
    (hb : ∀ s, F (s, 0) = γ s) (hlr : ∀ v, F (0, v) = F (1, v)) (ht : ∀ s, F (s, 1) = c) :
    γ.Homotopic (Path.refl a) := by
  have h0 : F (0, 0) = a := by simpa using hb 0
  have h1 : F (0, 1) = c := ht 0
  let β : Path a c := ⟨⟨fun v => F (0, v), by fun_prop⟩, h0, h1⟩
  have h := homotopic_of_square F γ β β (Path.refl c) hb (fun v => (hlr v).symm) (fun _ => rfl)
    (fun s => by simpa using ht s)
  have e₁ : γ.Homotopic ((γ.trans β).trans β.symm) :=
    (Path.Homotopic.trans_refl γ).symm.trans
      (((Path.Homotopic.refl γ).hcomp (Path.Homotopic.trans_symm β)).symm.trans
        (Path.Homotopic.trans_assoc γ β β.symm).symm)
  exact e₁.trans ((h.hcomp (Path.Homotopic.refl β.symm)).trans
    (((Path.Homotopic.trans_refl β).hcomp (Path.Homotopic.refl β.symm)).trans
      (Path.Homotopic.trans_symm β)))
end Paths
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
theorem exists_parallel_spoke {Γ' : Drawing S}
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

variable {S : Type} [TopologicalSpace S]
variable [T2Space S]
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
end Main
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Function Topology GraphMinor.Surface

variable {S : Type} [TopologicalSpace S] {α : Type}
theorem Painting.length_γ (Γ : Painting S) {e : Set S} (he : e ∈ Γ.E) :
    (Γ.γ e).length = (tilde e).ncard := by
  classical
  rw [← Γ.γ_set e he]
  have : {v | v ∈ Γ.γ e} = ((Γ.γ e).toFinset : Set S) := by
    ext v
    simp
  rw [this, ncard_coe_finset, List.toFinset_card_of_nodup (Γ.γ_nodup e he)]
end GraphMinor.GM19
end
section
namespace GraphMinor.Surface
open Set Topology

variable {X : Type} [TopologicalSpace X]
noncomputable def extI (a : unitInterval → X) (t : ℝ) : X := a (projIcc 0 1 zero_le_one t)
theorem continuous_extI {a : unitInterval → X} (ha : Continuous a) : Continuous (extI a) :=
  ha.comp continuous_projIcc
theorem extI_coe (a : unitInterval → X) (t : unitInterval) : extI a t = a t := by
  unfold extI
  rw [projIcc_val]
theorem extI_of_mem (a : unitInterval → X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : extI a t = a ⟨t, ht⟩ := extI_coe a ⟨t, ht⟩
theorem IsLineWithEnds.union [T2Space X] {L₁ L₂ : Set X} {u x v : X} (h₁ : IsLineWithEnds L₁ u x)
    (h₂ : IsLineWithEnds L₂ x v) (hi : L₁ ∩ L₂ = {x}) : IsLineWithEnds (L₁ ∪ L₂) u v := by
  obtain ⟨a, ha, rfl, rfl, e1⟩ := h₁.exists_arc
  obtain ⟨b, hb, rfl, e2, rfl⟩ := h₂.exists_arc
  let c : ℝ → X := fun t => if t ≤ 1 / 2 then extI a (2 * t) else extI b (2 * t - 1)
  have hc : Continuous c := by
    refine Continuous.if_le ((continuous_extI ha.1).comp (by fun_prop))
      ((continuous_extI hb.1).comp (by fun_prop)) continuous_id continuous_const fun t ht => ?_
    have : t = 1 / 2 := ht
    subst this
    norm_num
    have e3 : extI a 1 = a 1 := extI_coe a 1
    have e4 : extI b 0 = b 0 := extI_coe b 0
    rw [e3, e4, e1, e2]
  have hle : ∀ t : unitInterval, (t : ℝ) ≤ 1 / 2 → 2 * (t : ℝ) ∈ Icc (0 : ℝ) 1 := fun t h =>
    ⟨by linarith [t.2.1], by linarith⟩
  have hge : ∀ t : unitInterval, ¬ (t : ℝ) ≤ 1 / 2 → 2 * (t : ℝ) - 1 ∈ Icc (0 : ℝ) 1 := fun t h => by
    push_neg at h
    exact ⟨by linarith, by linarith [t.2.2]⟩
  let e : unitInterval → X := fun t => c t
  have hval : ∀ {y : X}, y ∈ range a → y ∈ range b → y = a 1 := fun {y} h1 h2 => by
    have : y ∈ range a ∩ range b := ⟨h1, h2⟩
    rw [hi] at this
    exact (mem_singleton_iff.mp this).trans e1.symm
  have hinj : Function.Injective e := by
    intro s t he
    simp only [e, c] at he
    by_cases h1 : (s : ℝ) ≤ 1 / 2 <;> by_cases h2 : (t : ℝ) ≤ 1 / 2
    · rw [if_pos h1, if_pos h2, extI_of_mem a (hle s h1), extI_of_mem a (hle t h2)] at he
      have := congrArg Subtype.val (ha.2 he)
      exact Subtype.ext (by simpa using this)
    · rw [if_pos h1, if_neg h2, extI_of_mem a (hle s h1), extI_of_mem b (hge t h2)] at he
      have e5 := hval ⟨_, rfl⟩ ⟨_, he.symm⟩
      have e6 := ha.2 e5
      have e7 := hb.2 (he.symm.trans (e5.trans (e1.trans e2.symm)))
      have e8 := congrArg Subtype.val e6
      have e9 := congrArg Subtype.val e7
      simp at e8 e9
      push_neg at h2
      linarith
    · rw [if_neg h1, if_pos h2, extI_of_mem b (hge s h1), extI_of_mem a (hle t h2)] at he
      have e5 := hval ⟨_, rfl⟩ ⟨_, he⟩
      have e6 := ha.2 e5
      have e7 := hb.2 (he.trans (e5.trans (e1.trans e2.symm)))
      have e8 := congrArg Subtype.val e6
      have e9 := congrArg Subtype.val e7
      simp at e8 e9
      push_neg at h1
      linarith
    · rw [if_neg h1, if_neg h2, extI_of_mem b (hge s h1), extI_of_mem b (hge t h2)] at he
      have := congrArg Subtype.val (hb.2 he)
      exact Subtype.ext (by simpa using this)
  have he : IsArcMap e := ⟨hc.comp continuous_subtype_val, hinj⟩
  have hr : range e = range a ∪ range b := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      simp only [e, c]
      by_cases h1 : (t : ℝ) ≤ 1 / 2
      · rw [if_pos h1, extI_of_mem a (hle t h1)]
        exact .inl ⟨_, rfl⟩
      · rw [if_neg h1, extI_of_mem b (hge t h1)]
        exact .inr ⟨_, rfl⟩
    · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
      · have hm : (t : ℝ) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
        refine ⟨⟨_, hm⟩, ?_⟩
        have h1 : (t : ℝ) / 2 ≤ 1 / 2 := by linarith [t.2.2]
        simp only [e, c, if_pos h1]
        rw [show 2 * ((t : ℝ) / 2) = t by ring]
        exact extI_coe a t
      · by_cases ht : (t : ℝ) = 0
        · have ht' : t = 0 := Subtype.ext ht
          refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, ?_⟩
          simp only [e, c]
          rw [if_pos le_rfl, ht']
          norm_num
          exact (extI_coe a 1).trans (e1.trans e2.symm)
        · have hm : ((t : ℝ) + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
          refine ⟨⟨_, hm⟩, ?_⟩
          have h1 : ¬ ((t : ℝ) + 1) / 2 ≤ 1 / 2 := by
            have := lt_of_le_of_ne t.2.1 (Ne.symm ht)
            linarith
          simp only [e, c, if_neg h1]
          rw [show 2 * (((t : ℝ) + 1) / 2) - 1 = t by ring]
          exact extI_coe b t
  have hl := he.isLineWithEnds
  rw [hr] at hl
  have h0 : e 0 = a 0 := by
    simp only [e, c]
    rw [if_pos (by norm_num)]
    simpa using extI_coe a 0
  have h1 : e 1 = b 1 := by
    simp only [e, c]
    rw [if_neg (by norm_num)]
    norm_num
    exact extI_coe b 1
  rwa [h0, h1] at hl
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology

variable {X : Type} [TopologicalSpace X]
theorem IsLineWithEnds.left_mem {L : Set X} {u v : X} (h : IsLineWithEnds L u v) : u ∈ L := by
  obtain ⟨f, h0, -⟩ := h
  exact h0 ▸ (f 0).2
theorem IsLineWithEnds.right_mem {L : Set X} {u v : X} (h : IsLineWithEnds L u v) : v ∈ L := by
  obtain ⟨f, -, h1⟩ := h
  exact h1 ▸ (f 1).2
theorem IsTwoArcs.inter {a b : unitInterval → X} (h : IsTwoArcs a b) : range a ∩ range b = {a 0, a 1} := by
  ext y
  constructor
  · rintro ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
    rcases h.meet s t ht.symm with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨⟨0, rfl⟩, ⟨0, h.zero⟩⟩
    · exact ⟨⟨1, rfl⟩, ⟨1, h.one⟩⟩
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
end Homeo
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Topology Metric GraphMinor.Surface
variable {S : Type} [TopologicalSpace S] [T2Space S]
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
end Painting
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
theorem cuffPoint_mem (t : ℝ) : cuffPoint f t ∈ Θ := (f _).2
theorem arcOf_subset (a b : ℝ) : arcOf f a b ⊆ Θ := by
  rintro _ ⟨t, -, rfl⟩
  exact cuffPoint_mem f t
end Arc
section Frame
variable (par : ∀ C : cuffs S, Circle ≃ₜ C.1)
theorem cuff_subset_bd (C : cuffs S) : C.1 ⊆ bd S := by
  obtain ⟨C, x, -, rfl⟩ := C
  exact connectedComponentIn_subset _ _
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
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface unitInterval Metric
section Arcs
variable {T : Type} [TopologicalSpace T] [T2Space T]
theorem line_piece {L : Set T} (f : I ≃ₜ L) {τ : I} (hτ : 0 < τ) :
    IsLineWithEnds ((fun t : I ↦ (f t).1) '' Iic τ) (f 0).1 (f τ).1 := by
  let p : ℝ → T := fun t ↦ (f (projIcc 0 1 zero_le_one t)).1
  have hp : Continuous p := continuous_subtype_val.comp (f.continuous.comp continuous_projIcc)
  have hp' : ∀ t : I, p t = (f t).1 := fun t ↦ by simp [p]
  have hτ0 : (0 : ℝ) < τ := hτ
  have hinj : InjOn p (Icc 0 (τ : ℝ)) := fun a ha b hb hab ↦ by
    have ha' : a ∈ Icc (0 : ℝ) 1 := ⟨ha.1, ha.2.trans τ.2.2⟩
    have hb' : b ∈ Icc (0 : ℝ) 1 := ⟨hb.1, hb.2.trans τ.2.2⟩
    have := f.injective (Subtype.ext hab)
    have h₂ := congrArg Subtype.val this
    rwa [projIcc_of_mem _ ha', projIcc_of_mem _ hb'] at h₂
  have hl := GM11.isLine_of_injOn hp hτ0 hinj
  have hp0 : p 0 = (f 0).1 := by simpa using hp' 0
  have hpτ : p τ = (f τ).1 := hp' τ
  rw [hp0, hpτ] at hl
  have hset : p '' Icc 0 (τ : ℝ) = (fun t : I ↦ (f t).1) '' Iic τ := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans τ.2.2⟩
      refine ⟨⟨t, ht'⟩, ht.2, ?_⟩
      simp only [p]
      rw [projIcc_of_mem _ ht']
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ⟨t.2.1, ht⟩, hp' t⟩
  rwa [hset] at hl
theorem IsLineWithEnds.exists_sub {L : Set T} {u v c : T} (h : IsLineWithEnds L u v) (hc : c ∈ L)
    (hne : c ≠ u) : ∃ L', IsLineWithEnds L' u c ∧ L' ⊆ L := by
  obtain ⟨f, h0, -⟩ := h
  obtain ⟨τ, hτ⟩ := f.surjective ⟨c, hc⟩
  have hτ0 : 0 < τ := by
    refine lt_of_le_of_ne bot_le fun h ↦ hne ?_
    have h₁ : c = (f τ).1 := by rw [hτ]
    rw [h₁, ← h, ← h0]
  have hl := line_piece f hτ0
  rw [h0, hτ] at hl
  refine ⟨_, hl, ?_⟩
  rintro _ ⟨t, -, rfl⟩
  exact (f _).2
theorem IsLineWithEnds.exists_short {L : Set T} {u v : T} (h : IsLineWithEnds L u v) {W : Set T}
    (hW : IsOpen W) (hu : u ∈ W) :
    ∃ L' a, IsLineWithEnds L' u a ∧ L' ⊆ L ∧ L' ⊆ W ∧ a ≠ u := by
  obtain ⟨f, h0, h1⟩ := h
  have hc : Continuous fun t : I ↦ (f t).1 := continuous_subtype_val.comp f.continuous
  have hO : IsOpen ((fun t : I ↦ (f t).1) ⁻¹' W) := hW.preimage hc
  have h0' : (0 : I) ∈ (fun t : I ↦ (f t).1) ⁻¹' W := by
    change (f 0).1 ∈ W
    rwa [h0]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO 0 h0'
  let τ : I := ⟨min (ε / 2) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have hτ0 : (0 : ℝ) < τ := lt_min (half_pos hε) one_pos
  have hτ0' : 0 < τ := hτ0
  have hτne : (f τ).1 ≠ u := by
    rw [← h0]
    intro he
    have := f.injective (Subtype.ext he)
    have h₂ := congrArg Subtype.val this
    simp only [Icc.coe_zero] at h₂
    exact hτ0.ne' h₂
  have hl := line_piece f hτ0'
  rw [h0] at hl
  refine ⟨_, _, hl, ?_, ?_, hτne⟩
  · rintro _ ⟨t, -, rfl⟩
    exact (f _).2
  · rintro _ ⟨t, ht, rfl⟩
    refine hball ?_
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have ht' : (t : ℝ) ≤ τ := ht
    have : (τ : ℝ) ≤ ε / 2 := min_le_left _ _
    simp only [Icc.coe_zero, sub_zero]
    rw [abs_of_nonneg t.2.1]
    linarith
theorem exists_bridge {p : I → T} (hp : Continuous p) {A B : Set T} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : ∀ t, p t ∈ A → p t ∉ B) (h0 : p 0 ∈ A) (h1 : p 1 ∈ B) :
    ∃ s t : I, s < t ∧ p s ∈ A ∧ p t ∈ B ∧ ∀ u, s < u → u < t → p u ∉ A ∧ p u ∉ B := by
  have hcB : IsCompact (p ⁻¹' B) := (hB.preimage hp).isCompact
  obtain ⟨t, ht, htm⟩ := hcB.exists_isLeast ⟨1, h1⟩ |>.imp fun t h ↦ h
  have hcA : IsCompact (p ⁻¹' A ∩ Iic t) := ((hA.preimage hp).inter isClosed_Iic).isCompact
  obtain ⟨s, hs, hsm⟩ := hcA.exists_isGreatest ⟨0, h0, (bot_le : (0 : I) ≤ t)⟩ |>.imp fun t h ↦ h
  have hst : s < t := by
    refine lt_of_le_of_ne hs.2 fun h ↦ hAB s hs.1 (h ▸ ht)
  refine ⟨s, t, hst, hs.1, ht, fun u hsu hut ↦ ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩⟩
  · exact absurd (hsm ⟨hu, hut.le⟩) (not_le.mpr hsu)
  · exact absurd (htm hu) (not_le.mpr hut)
theorem exists_lens {Δ W : Set T} (hΔ : IsClosedDisc Δ) {v : T} (hv : v ∈ discBd Δ) (hW : IsOpen W)
    (hvW : v ∈ W) : ∃ O, IsOpen O ∧ v ∈ O ∧ O ⊆ W ∧ IsPreconnected ((Δ ∩ O) \ {v}) := by
  obtain ⟨h, g, c⟩ := hΔ.exists_isChart
  have hvΔ : v ∈ Δ := discBd_subset _ hv
  have hp : h v ∈ sphere (0 : ℂ) 1 := by
    rw [← c.bd]
    exact mem_image_of_mem _ hv
  have hpB : h v ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hp
  have hgp : g (h v) = v := c.gh hvΔ
  obtain ⟨Y, hY, hYe⟩ := continuousOn_iff'.mp c.gc W hW
  have hpY : h v ∈ Y := by
    have : h v ∈ g ⁻¹' W ∩ closedBall 0 1 := ⟨by change g _ ∈ W; rwa [hgp], hpB⟩
    rw [hYe] at this
    exact this.1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hY _ hpY
  obtain ⟨O', hO', hOe⟩ := continuousOn_iff'.mp c.hc _ (isOpen_ball (x := h v) (ε := ε))
  have hvO' : v ∈ O' := by
    have : v ∈ h ⁻¹' ball (h v) ε ∩ Δ := ⟨mem_ball_self hε, hvΔ⟩
    rw [hOe] at this
    exact this.1
  let A : Set ℂ := (ball (h v) ε ∩ closedBall 0 1) \ {h v}
  have hAc : Convex ℝ A := by
    intro x hx y hy a b ha hb hab
    refine ⟨(convex_ball _ _).inter (convex_closedBall _ _) hx.1 hy.1 ha hb hab, fun he ↦ ?_⟩
    have he' : a • x + b • y = h v := he
    rcases ha.eq_or_lt with rfl | ha'
    · have : b = 1 := by linarith
      subst this
      exact hy.2 (by simpa using he')
    rcases hb.eq_or_lt with rfl | hb'
    · have : a = 1 := by linarith
      subst this
      exact hx.2 (by simpa using he')
    by_cases hxy : x = y
    · subst hxy
      refine hx.2 ?_
      rw [← add_smul, hab, one_smul] at he'
      exact he'
    · have := strictConvex_closedBall ℝ (0 : ℂ) 1 hx.1.2 hy.1.2 hxy ha' hb' hab
      rw [interior_closedBall _ one_ne_zero, he'] at this
      exact (mem_ball.mp this).ne (by simpa using hp)
  have hAg : ContinuousOn g A := c.gc.mono fun _ hx ↦ hx.1.2
  have hset : (Δ ∩ (O' ∩ W)) \ {v} = g '' A := by
    ext x
    constructor
    · rintro ⟨⟨hxΔ, hxO, -⟩, hxv⟩
      have hx' : x ∈ h ⁻¹' ball (h v) ε ∩ Δ := by
        rw [hOe]
        exact ⟨hxO, hxΔ⟩
      refine ⟨h x, ⟨⟨hx'.1, c.hm hxΔ⟩, fun he ↦ hxv ?_⟩, c.gh hxΔ⟩
      have := congrArg g he
      rwa [c.gh hxΔ, hgp] at this
    · rintro ⟨y, hy, rfl⟩
      have hyΔ := c.gm hy.1.2
      have hhy : h (g y) = y := c.hg hy.1.2
      refine ⟨⟨hyΔ, ?_, ?_⟩, fun he ↦ hy.2 ?_⟩
      · have : g y ∈ h ⁻¹' ball (h v) ε ∩ Δ :=
          ⟨show h (g y) ∈ ball (h v) ε by rw [hhy]; exact hy.1.1, hyΔ⟩
        rw [hOe] at this
        exact this.1
      · have : y ∈ g ⁻¹' W ∩ closedBall 0 1 := by
          rw [hYe]
          exact ⟨hball hy.1.1, hy.1.2⟩
        exact this.1
      · have he' : g y = v := he
        change y = h v
        rw [← hhy, he']
  refine ⟨O' ∩ W, hO'.inter hW, ⟨hvO', hvW⟩, inter_subset_right, ?_⟩
  rw [hset]
  exact hAc.isPreconnected.image g hAg
end Arcs
section Corner
open GM11
variable {T : Type} [TopologicalSpace T]
theorem exists_sectors' (hS : IsClosedSurface T) (D : Drawing T) {γ : Set T → I → T}
    (hγ : EdgePar D γ) {v : T} (hv : v ∈ D.V) (h2 : 2 ≤ Nat.card (halfEdges D γ v)) :
    ∃ next ρ P W Q τ, IsSectors D γ v next ρ P W Q τ ∧ (W \ D.U ⊆ ⋃ k, P k) ∧ ∀ k, P k ⊆ Q k := by
  have hB : DiscBoundaryStatement := disc_boundary
  have hI : DiscIArcStatement := disc_iArc
  have : LocallyConnectedSpace T := IsClosedSurface.locallyConnectedSpace hS
  have : T2Space T := hS.2.1
  obtain ⟨next, P, W, Q, hW, hvW, hinj, hne, hreach, hconn, hdis, hcl, hcov, hsid, hQ, hQQ, hoff,
    hbdU, τ, hτ, hτl, hτr⟩ := exists_rotation_sectors hS D hγ hv h2
  have hex : ∀ k, ∃ r ∈ D.R, P k ⊆ r := by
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
  have hin : ∀ {r x}, r ∈ D.R → x ∈ r → ∀ k, x ∈ P k → r = ρ k := fun hr hx k hk ↦
    region_eq_of_mem hr (hρ k) hx (hsub k hk)
  refine ⟨next, ρ, P, W, Q, τ, ⟨⟨hinj, hreach, hρ, fun k ↦ closure_mono (hsub k) (hcl k), ?_, ?_,
    ?_, ?_⟩, hne, hW, hvW, hsub, hcov, fun k ↦ (hQ k).2.2.1, fun k ↦ (hQ k).1, fun k ↦ (hQ k).2.1,
    fun k ↦ (hQ k).2.2.2, hQQ, hoff, hbdU, hτ, hτl, hτr⟩, hcov, fun k ↦ (hQ k).2.2.1⟩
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
theorem exists_line_in_sector [T2Space T] {D : Drawing T} {γ : Set T → I → T} {v : T} {next} {ρ P Q τ}
    {W : Set T} (h : IsSectors D γ v next ρ P W Q τ) (k) :
    ∃ L a, IsLineWithEnds L v a ∧ L ⊆ W ∧ a ≠ v ∧ L \ {v} ⊆ P k ∧ L ⊆ Q k := by
  have hQ := h.disc k
  have hvbd := h.bd k
  obtain ⟨b, hb, hbv⟩ : ∃ b ∈ discBd (Q k), b ≠ v := by
    obtain ⟨F⟩ := hQ.isOArc_discBd
    by_contra hall
    push Not at hall
    have hsing : ∀ x y : Circle, F x = F y := fun x y ↦
      Subtype.ext ((hall _ (F x).2).trans (hall _ (F y).2).symm)
    have := F.injective (hsing 1 (-1))
    have h₂ := congrArg (fun z : Circle ↦ (z : ℂ)) this
    norm_num at h₂
  obtain ⟨L₀, hL₀, hsub, hint⟩ := GM20.exists_chord hQ hvbd hb hbv.symm
  obtain ⟨L, a, hL, hLL, hLW, hav⟩ := IsLineWithEnds.exists_short hL₀
    (h.isOpen.inter (isOpen_compl_singleton (x := b))) ⟨h.mem, hbv.symm⟩
  refine ⟨L, a, hL, fun x hx ↦ (hLW hx).1, hav, fun x hx ↦ ?_, hLL.trans hsub⟩
  have hx₁ := hint ⟨hLL hx.1, fun hc ↦ by
    rcases hc with hc | hc
    · exact hx.2 hc
    · exact (hLW hx.1).2 hc⟩
  exact h.inside k ⟨⟨(hLW hx.1).1, hx₁.1⟩, hx₁.2⟩
theorem corner_unique (hS : IsClosedSurface T) {D : Drawing T} {γ : Set T → I → T} {v : T}
    (hv : v ∈ D.V) {next}
    {ρ P Q τ} {W : Set T} (h : IsSectors D γ v next ρ P W Q τ) (hcov : W \ D.U ⊆ ⋃ k, P k)
    (hPQ : ∀ k, P k ⊆ Q k) {k j} (hkj : ρ k = ρ j)
    (hpinch : ∀ F : Set T, IsOArc F → v ∈ F → v ∈ closure (F \ {v}) → F \ {v} ⊆ ρ k →
      ∃ Δ, IsClosedDisc Δ ∧ discBd Δ = F ∧ Δ ∩ D.U ⊆ {v}) : k = j := by
  classical
  by_contra hne
  have : T2Space T := hS.2.1
  have hlp := IsClosedSurface.locPathConnected hS
  have hrR := h.corners.region k
  obtain ⟨A₀, a, hA₀, hA₀W, hav, hA₀P, hA₀Q⟩ := exists_line_in_sector h k
  obtain ⟨B₀, b, hB₀, hB₀W, hbv, hB₀P, hB₀Q⟩ := exists_line_in_sector h j
  have hPU : ∀ i, Disjoint (P i) D.U := fun i ↦
    (h.sub i).trans (region_subset (h.corners.region i)) |> fun hs ↦
      disjoint_left.mpr fun x hx hxU ↦ hs hx hxU
  have hAB : A₀ ∩ B₀ = {v} := by
    ext x
    constructor
    · rintro ⟨hxA, hxB⟩
      by_contra hxv
      exact disjoint_left.mp (hPU k) (hA₀P ⟨hxA, hxv⟩) (h.inter k j hne ⟨hA₀Q hxA, hB₀Q hxB⟩)
    · rintro rfl
      obtain ⟨f, h0, -⟩ := id hA₀
      obtain ⟨g, g0, -⟩ := id hB₀
      exact ⟨h0 ▸ (f 0).2, g0 ▸ (g 0).2⟩
  have haA : a ∈ A₀ := by
    obtain ⟨f, -, h1⟩ := hA₀
    exact h1 ▸ (f 1).2
  have hbB : b ∈ B₀ := by
    obtain ⟨f, -, h1⟩ := hB₀
    exact h1 ▸ (f 1).2
  have har : a ∈ ρ k := h.sub k (hA₀P ⟨haA, hav⟩)
  have hbr : b ∈ ρ k := hkj ▸ h.sub j (hB₀P ⟨hbB, hbv⟩)
  have hlc : LocallyConnectedSpace T := IsClosedSurface.locallyConnectedSpace hS
  have hrO : IsOpen (ρ k) := region_isOpen hrR
  have hrC : IsConnected (ρ k) := by
    obtain ⟨x₀, hx₀, hr₀⟩ := (mem_R_iff D).mp hrR
    rw [hr₀]
    exact isConnected_connectedComponentIn_iff.mpr ⟨trivial, hx₀⟩
  have hrP : IsPathConnected (ρ k) := hrO.isConnected_iff_isPathConnected.mp hrC
  have hvr : v ∉ ρ k := fun hc ↦ region_subset hrR hc (D.V_subset_U hv)
  obtain ⟨p, hp⟩ := hrP.joinedIn a har b hbr
  have hA₀c : IsClosed A₀ := by
    obtain ⟨f, -, -⟩ := id hA₀
    have : A₀ = range fun t : I ↦ (f t).1 := by
      ext x
      exact ⟨fun hx ↦ ⟨f.symm ⟨x, hx⟩, by simp⟩, by rintro ⟨t, rfl⟩; exact (f t).2⟩
    rw [this]
    exact (isCompact_range (continuous_subtype_val.comp f.continuous)).isClosed
  have hB₀c : IsClosed B₀ := by
    obtain ⟨f, -, -⟩ := id hB₀
    have : B₀ = range fun t : I ↦ (f t).1 := by
      ext x
      exact ⟨fun hx ↦ ⟨f.symm ⟨x, hx⟩, by simp⟩, by rintro ⟨t, rfl⟩; exact (f t).2⟩
    rw [this]
    exact (isCompact_range (continuous_subtype_val.comp f.continuous)).isClosed
  obtain ⟨s, t, hst, hsA, htB, hmid⟩ := exists_bridge p.continuous hA₀c hB₀c
    (fun u hu hu' ↦ by
      have : p u ∈ A₀ ∩ B₀ := ⟨hu, hu'⟩
      rw [hAB] at this
      exact hvr (this ▸ hp u))
    (by rw [p.source]; exact haA) (by rw [p.target]; exact hbB)
  let m : I → I := fun u ↦ ⟨s + u * (t - s), by
    constructor
    · nlinarith [s.2.1, u.2.1, (show (s : ℝ) < t from hst)]
    · nlinarith [t.2.2, u.2.2, (show (s : ℝ) < t from hst)]⟩
  have hmc : Continuous m := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hm0 : m 0 = s := Subtype.ext (by simp [m])
  have hm1 : m 1 = t := Subtype.ext (by simp [m])
  have hstR : (s : ℝ) < t := hst
  have hqc : Continuous (p ∘ m) := p.continuous.comp hmc
  have hq01 : (p ∘ m) 0 ≠ (p ∘ m) 1 := by
    simp only [Function.comp, hm0, hm1]
    intro he
    have : p s ∈ A₀ ∩ B₀ := ⟨hsA, he ▸ htB⟩
    rw [hAB] at this
    exact hvr (this ▸ hp s)
  obtain ⟨e, hec, hei, he0, he1, her⟩ := exists_arc_of_path hqc hq01
  simp only [Function.comp, hm0, hm1] at he0 he1
  have hM : IsLineWithEnds (range e) (p s) (p t) := by
    have hcont : Continuous fun x : ℝ ↦ e (projIcc 0 1 zero_le_one x) := hec.comp continuous_projIcc
    have hl := GM11.isLine_of_injOn hcont (zero_lt_one' ℝ) (fun x hx y hy hxy ↦ by
      have := hei hxy
      have h₂ := congrArg Subtype.val this
      rwa [projIcc_of_mem _ hx, projIcc_of_mem _ hy] at h₂)
    have hset : (fun x : ℝ ↦ e (projIcc 0 1 zero_le_one x)) '' Icc 0 1 = range e := by
      ext x
      constructor
      · rintro ⟨y, -, rfl⟩
        exact mem_range_self _
      · rintro ⟨y, rfl⟩
        exact ⟨y, y.2, by simp⟩
    rw [hset] at hl
    simpa [he0, he1] using hl
  have hMm : ∀ x ∈ range e, x = p s ∨ x = p t ∨ (x ∉ A₀ ∧ x ∉ B₀) := by
    intro x hx
    obtain ⟨u, rfl⟩ := her hx
    simp only [Function.comp]
    rcases u.2.1.eq_or_lt with h0 | h0
    · left
      have : u = 0 := Subtype.ext h0.symm
      rw [this, hm0]
    rcases u.2.2.eq_or_lt with h1 | h1
    · right
      left
      have : u = 1 := Subtype.ext h1
      rw [this, hm1]
    right
    right
    refine hmid _ ?_ ?_
    · change (s : ℝ) < s + u * (t - s)
      nlinarith
    · change (s : ℝ) + u * (t - s) < t
      nlinarith
  have hMr : range e ⊆ ρ k := by
    intro x hx
    obtain ⟨u, rfl⟩ := her hx
    exact hp _
  have hsv : p s ≠ v := fun he ↦ hvr (he ▸ hp s)
  have htv : p t ≠ v := fun he ↦ hvr (he ▸ hp t)
  obtain ⟨A, hA, hAA⟩ := IsLineWithEnds.exists_sub hA₀ hsA hsv
  obtain ⟨B, hB, hBB⟩ := IsLineWithEnds.exists_sub hB₀ htB htv
  have hps : p s ∉ B₀ := fun hc ↦ by
    have : p s ∈ A₀ ∩ B₀ := ⟨hsA, hc⟩
    rw [hAB] at this
    exact hsv this
  have hpt : p t ∉ A₀ := fun hc ↦ by
    have : p t ∈ A₀ ∩ B₀ := ⟨hc, htB⟩
    rw [hAB] at this
    exact htv this
  have hcsA : p s ∈ A := by
    obtain ⟨f, -, h1⟩ := id hA
    exact h1 ▸ (f 1).2
  have hctB : p t ∈ B := by
    obtain ⟨f, -, h1⟩ := id hB
    exact h1 ▸ (f 1).2
  have hsM : p s ∈ range e := ⟨0, he0⟩
  have htM : p t ∈ range e := ⟨1, he1⟩
  have hX : IsLineWithEnds (A ∪ range e) v (p t) := by
    refine GM11.IsLineWithEnds.union (GM11.IsLineWithEnds.symm hA) hM ?_
    ext x
    constructor
    · rintro ⟨hxA, hxM⟩
      rcases hMm x hxM with h | h | h
      · exact h
      · exact absurd (h ▸ hAA hxA) hpt
      · exact absurd (hAA hxA) h.1
    · rintro rfl
      exact ⟨hcsA, hsM⟩
  have hF : IsOArc ((A ∪ range e) ∪ B) := by
    refine GM11.isOArc_union hX hB ?_
    rintro x ⟨hxX | hxM, hxB⟩
    · have : x ∈ A₀ ∩ B₀ := ⟨hAA hxX, hBB hxB⟩
      rw [hAB] at this
      exact Or.inl this
    · rcases hMm x hxM with h | h | h
      · exact absurd (h ▸ hBB hxB) hps
      · exact Or.inr h
      · exact absurd (hBB hxB) h.2
  have hvA : v ∈ A := by
    obtain ⟨f, h0, -⟩ := id hA
    exact h0 ▸ (f 0).2
  have hvB : v ∈ B := by
    obtain ⟨f, h0, -⟩ := id hB
    exact h0 ▸ (f 0).2
  obtain ⟨Δ, hΔ, hΔF, hΔU⟩ := hpinch _ hF (Or.inl (Or.inl hvA))
    (closure_mono (sdiff_subset_sdiff_left (fun x hx ↦ Or.inl (Or.inl hx)))
      (GM11.IsLineWithEnds.mem_closure_sdiff hA)) (by
    rintro x ⟨(hx | hx) | hx, hxv⟩
    · exact h.sub k (hA₀P ⟨hAA hx, hxv⟩)
    · exact hMr hx
    · exact hkj ▸ h.sub j (hB₀P ⟨hBB hx, hxv⟩))
  have hFΔ : (A ∪ range e) ∪ B ⊆ Δ := hΔF ▸ Surface.discBd_subset Δ
  obtain ⟨O, hO, hvO, hOW, hCon⟩ := exists_lens hΔ (by rw [hΔF]; exact Or.inl (Or.inl hvA)) h.isOpen
    h.mem
  obtain ⟨x₁, hx₁O, hx₁⟩ := mem_closure_iff.mp (GM11.IsLineWithEnds.mem_closure_sdiff hA) O hO hvO
  obtain ⟨x₂, hx₂O, hx₂⟩ := mem_closure_iff.mp (GM11.IsLineWithEnds.mem_closure_sdiff hB) O hO hvO
  have hfin : Finite (halfEdges D γ v) := (finite_halfEdges D γ v).to_subtype
  have hCU : ∀ y ∈ (Δ ∩ O) \ {v}, y ∉ D.U := fun y hy hyU ↦ hy.2 (hΔU ⟨hy.1.1, hyU⟩)
  have hcover : (Δ ∩ O) \ {v} ⊆ Q k ∪ ⋃ i : {i // i ≠ k}, Q i.1 := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov ⟨hOW hy.1.2, hCU y hy⟩)
    by_cases hik : i = k
    · exact Or.inl (hik ▸ hPQ i hi)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨i, hik⟩, hPQ i hi⟩)
  have hQ' : IsClosed (⋃ i : {i // i ≠ k}, Q i.1) :=
    isClosed_iUnion_of_finite fun i : {i // i ≠ k} ↦ (h.disc i.1).isClosed
  obtain ⟨y, hy, hyk, hyi⟩ := isPreconnected_closed_iff.mp hCon _ _ (h.disc k).isClosed
    hQ' hcover
    ⟨x₁, ⟨⟨hFΔ (Or.inl (Or.inl hx₁.1)), hx₁O⟩, hx₁.2⟩, hPQ k (hA₀P ⟨hAA hx₁.1, hx₁.2⟩)⟩
    ⟨x₂, ⟨⟨hFΔ (Or.inr hx₂.1), hx₂O⟩, hx₂.2⟩, mem_iUnion.mpr ⟨⟨j, Ne.symm hne⟩,
      hPQ j (hB₀P ⟨hBB hx₂.1, hx₂.2⟩)⟩⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp hyi
  exact hCU y hy (h.inter k i.1 (Ne.symm i.2) ⟨hyk, hi⟩)
end Corner
section Hat
variable {S Shat : Type} [TopologicalSpace S] [T2Space S] [TopologicalSpace Shat]
theorem IsCappedSurface.isClosedSurface (cap : IsCappedSurface S Shat) : IsClosedSurface Shat := by
  have hsurf := cap.isSurface
  refine ⟨hsurf.1, hsurf.2.1, fun x ↦ ?_⟩
  by_contra hx
  have : x ∈ bd Shat := hx
  rw [cap.bd_empty] at this
  exact this
theorem IsCappedSurface.isClosedEmbedding (hS : IsSurface S) (cap : IsCappedSurface S Shat) :
    IsClosedEmbedding cap.emb := by
  have hsurf := cap.isSurface
  have : CompactSpace S := hS.1
  have : T2Space Shat := hsurf.2.1
  exact IsClosedEmbedding.of_continuous_injective_isClosedMap cap.isEmbedding.continuous
    cap.isEmbedding.injective cap.isEmbedding.continuous.isClosedMap
theorem IsCappedSurface.notMem_range (cap : IsCappedSurface S Shat) {Θ : Set S} (hΘ : Θ ∈ cuffs S)
    {x : Shat} (hx : x ∈ cap.cuffDisc Θ) : x ∉ range cap.emb := fun hr ↦ by
  have : x ∈ (range cap.emb)ᶜ := by
    rw [cap.compl_eq]
    exact mem_iUnion₂.2 ⟨Θ, hΘ, hx⟩
  exact this hr
theorem hatRegion_cases (hS : IsSurface S) (cap : IsCappedSurface S Shat) (Γ : Painting S) {r : Set Shat}
    (hr : r ∈ Γ.hatRegions cap) : r ⊆ range cap.emb ∨ ∃ Θ ∈ cuffs S, r = cap.cuffDisc Θ := by
  have hsurf := cap.isSurface
  haveI : T2Space Shat := hsurf.2.1
  have hman : ∀ x : Shat, IsManifoldPoint x := hsurf.2.2
  by_cases hex : ∃ Θ ∈ cuffs S, (r ∩ cap.cuffDisc Θ).Nonempty
  · right
    obtain ⟨Θ, hΘ, x, hxr, hxΘ⟩ := hex
    refine ⟨Θ, hΘ, ?_⟩
    obtain ⟨y, hy, rfl⟩ := hr
    rw [connectedComponentIn_eq hxr]
    have hx : x ∈ (Γ.hatU cap)ᶜ := connectedComponentIn_subset _ _ hxr
    set r := connectedComponentIn (Γ.hatU cap)ᶜ x with hrdef
    have hrpre : IsPreconnected r := isPreconnected_connectedComponentIn
    have hrU : r ⊆ (Γ.hatU cap)ᶜ := connectedComponentIn_subset _ _
    have hcapopen : IsOpen (cap.cuffDisc Θ) := by
      rw [cap.cuffDisc_eq_discInt hS hΘ]
      exact (cap.cuffDisc_closedDisc Θ hΘ).isOpen_discInt hman
    have hcapU : cap.cuffDisc Θ ⊆ (Γ.hatU cap)ᶜ := fun w hw ⟨y, _, hy⟩ ↦
      cap.notMem_range hΘ hw ⟨y, hy⟩
    have hconn : IsPreconnected (cap.cuffDisc Θ) := by
      rw [cap.cuffDisc_eq_discInt hS hΘ]
      exact (cap.cuffDisc_closedDisc Θ hΘ).isPreconnected_discInt
    have h₁ : cap.cuffDisc Θ ⊆ r := hconn.subset_connectedComponentIn hxΘ hcapU
    have h₂ : r ⊆ cap.cuffDisc Θ := by
      refine hrpre.subset_left_of_subset_union hcapopen
        (isClosed_closure (s := cap.cuffDisc Θ)).isOpen_compl ?_ (fun w hw ↦ ?_)
        ⟨x, mem_connectedComponentIn hx, hxΘ⟩
      · exact disjoint_left.2 fun w hw hn ↦ hn (subset_closure hw)
      · by_cases hwc : w ∈ cap.cuffDisc Θ
        · exact Or.inl hwc
        · refine Or.inr fun hcl ↦ ?_
          rw [cap.closure_cuffDisc hS hΘ] at hcl
          rcases hcl with h | ⟨y, hy, rfl⟩
          · exact hwc h
          · have hyb : y ∈ bd S := by
              obtain ⟨z, hz, rfl⟩ := hΘ
              exact connectedComponentIn_subset _ _ hy
            exact hrU hw (mem_image_of_mem _ (Γ.bd_subset hyb))
    exact Subset.antisymm h₂ h₁
  · left
    intro x hxr
    by_contra hn
    have hmem : x ∈ ⋃ Θ ∈ cuffs S, cap.cuffDisc Θ := by
      rw [← cap.compl_eq]
      exact hn
    obtain ⟨Θ, hΘ, hxΘ⟩ := mem_iUnion₂.1 hmem
    exact hex ⟨Θ, hΘ, x, hxr, hxΘ⟩
theorem disc_misses {T : Type} [TopologicalSpace T] [T2Space T] (hman : ∀ x : T, IsManifoldPoint x)
    {D : Drawing T} (hloop : ∀ e ∈ D.E, ∃ u w, u ≠ w ∧ closure e ∩ D.V = {u, w})
    {Δ : Set T} (hΔ : IsClosedDisc Δ) {v : T} (hvV : v ∈ D.V) (hbd : discBd Δ ∩ D.U ⊆ {v})
    (hV : Δ ∩ D.V ⊆ {v}) :
    Δ ∩ D.U ⊆ {v} := by
  rintro y ⟨hyΔ, hyU⟩
  by_cases hyV : y ∈ D.V
  · exact hV ⟨hyΔ, hyV⟩
  by_cases hyF : y ∈ discBd Δ
  · exact hbd ⟨hyF, hyU⟩
  exfalso
  obtain ⟨e, he, hye⟩ := GM19.exists_arcComp_superset (F := D.U \ D.V) (isPathConnected_singleton y)
    (singleton_subset_iff.2 ⟨hyU, hyV⟩)
  have hye' : y ∈ e := hye rfl
  have hint : IsOpen (discInt Δ) := hΔ.isOpen_discInt hman
  have hyint : y ∈ discInt Δ := ⟨hyΔ, hyF⟩
  have hec : e ⊆ D.U \ D.V := he.2.1
  have hsub : e ⊆ discInt Δ := by
    have hdis : ∀ x ∈ e, x ∉ discBd Δ := fun x hx hxF ↦ by
      have hxv : x = v := hbd ⟨hxF, (hec hx).1⟩
      exact (hec hx).2 (hxv ▸ hvV)
    refine he.2.2.1.isConnected.isPreconnected.subset_left_of_subset_union hint
      (hΔ.isClosed.isOpen_compl) ?_ (fun x hx ↦ ?_) ⟨y, hye', hyint⟩
    · exact disjoint_left.2 fun x hx hn ↦ hn hx.1
    · by_cases hxΔ : x ∈ Δ
      · exact Or.inl ⟨hxΔ, hdis x hx⟩
      · exact Or.inr hxΔ
  obtain ⟨u, w, huw, hset⟩ := hloop e he
  have hcl : closure e ⊆ Δ := closure_minimal (hsub.trans fun x hx ↦ hx.1) hΔ.isClosed
  have hu : u ∈ closure e ∩ D.V := by rw [hset]; exact Or.inl rfl
  have hw : w ∈ closure e ∩ D.V := by rw [hset]; exact Or.inr rfl
  have h₁ : u = v := hV ⟨hcl hu.1, hu.2⟩
  have h₂ : w = v := hV ⟨hcl hw.1, hw.2⟩
  exact huw (h₁.trans h₂.symm)
theorem arcComponentsIn_image' {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {ι : X → Y}
    (hι : IsEmbedding ι) {F c : Set X} (hc : c ∈ arcComponentsIn F) :
    ι '' c ∈ arcComponentsIn (ι '' F) := by
  refine ⟨hc.1.image _, image_mono hc.2.1, hc.2.2.1.image hι.continuous, fun D hDF hD hsub ↦ ?_⟩
  have hDr : ι '' (ι ⁻¹' D) = D := image_preimage_eq_of_subset (hDF.trans (image_subset_range _ _))
  have hpc : IsPathConnected (ι ⁻¹' D) := by
    rw [hι.isInducing.isPathConnected_iff, hDr]
    exact hD
  have hsub' : ι ⁻¹' D ⊆ F := fun x hx ↦ by
    obtain ⟨y, hy, hyx⟩ := hDF hx
    exact hι.injective hyx ▸ hy
  have := hc.2.2.2 (ι ⁻¹' D) hsub' hpc (by
    intro x hx
    exact hsub (mem_image_of_mem _ hx))
  rw [← hDr, this]
structure IsSkHat (cap : IsCappedSurface S Shat) (Γ : Painting S) (D : Drawing Shat) : Prop where
  hU : D.U = cap.emb '' Γ.skU
  hV : D.V = cap.emb '' Γ.V
theorem exists_isSkHat (hS : IsSurface S) (cap : IsCappedSurface S Shat) (Γ : Painting S) :
    ∃ D, IsSkHat cap Γ D := by
  obtain ⟨D₀, hD₀U, hD₀V⟩ := Γ.exists_skDrawing
  obtain ⟨D, hDU, hDV⟩ := exists_drawing_image D₀ (cap.isClosedEmbedding hS)
  rw [hD₀U] at hDU
  rw [hD₀V] at hDV
  exact ⟨D, hDU, hDV⟩
theorem IsSkHat.edge_iff (hS : IsSurface S) {cap : IsCappedSurface S Shat} {Γ : Painting S}
    {D : Drawing Shat} (h : IsSkHat cap Γ D) {C : Set Shat} :
    C ∈ D.E ↔ ∃ e ∈ arcComponentsIn (Γ.skU \ Γ.V), cap.emb '' e = C := by
  have hset : D.U \ D.V = cap.emb '' (Γ.skU \ Γ.V) := by
    rw [h.hU, h.hV, image_sdiff cap.isEmbedding.injective]
  constructor
  · intro hC
    have hC' : C ∈ arcComponentsIn (cap.emb '' (Γ.skU \ Γ.V)) := hset ▸ hC
    obtain ⟨c, hc, rfl⟩ := arcComponentsIn_image cap.isEmbedding hC'
    exact ⟨c, hc, rfl⟩
  · rintro ⟨e, he, rfl⟩
    change _ ∈ arcComponentsIn (D.U \ D.V)
    rw [hset]
    exact arcComponentsIn_image' cap.isEmbedding he
theorem IsSkHat.hatRegion_mem_R {cap : IsCappedSurface S Shat} {Γ : Painting S}
    {D : Drawing Shat} (h : IsSkHat cap Γ D) (hS : IsSurface S) {r : Set Shat}
    (hr : r ∈ Γ.hatRegions cap) : r ∈ D.R := by
  have hT := cap.isClosedSurface
  have : T2Space Shat := hT.2.1
  have hman : ∀ x : Shat, IsManifoldPoint x := (Surface.IsClosedSurface.isSurface hT).2.2
  have hsub : D.U ⊆ Γ.hatU cap := by
    rw [h.hU]
    exact image_mono Γ.skU_subset
  obtain ⟨x, hx, rfl⟩ := hr
  have hxD : x ∈ univ \ D.U := ⟨trivial, fun hc ↦ hx (hsub hc)⟩
  refine ⟨x, hxD, Subset.antisymm ?_ ?_⟩
  rotate_left
  · refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx) ?_
    exact (connectedComponentIn_subset _ _).trans fun y hy ↦ ⟨trivial, fun hc ↦ hy (hsub hc)⟩
  · refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hxD) fun y hy ↦ ?_
    have hyD : y ∈ univ \ D.U := connectedComponentIn_subset _ _ hy
    by_contra hyU
    have hyU' : y ∈ Γ.hatU cap := not_not.mp hyU
    obtain ⟨z, hzU, rfl⟩ := hyU'
    have hzsk : z ∉ Γ.skU := fun hc ↦ hyD.2 (by rw [h.hU]; exact mem_image_of_mem _ hc)
    have hzV : z ∉ Γ.V := fun hc ↦ hzsk (Or.inl (Or.inl hc))
    obtain ⟨c, hc, hzc⟩ := exists_arcComp_superset (F := Γ.U \ Γ.V)
      (isPathConnected_singleton z) (singleton_subset_iff.2 ⟨hzU, hzV⟩)
    have hzc' : z ∈ c := hzc rfl
    have h3 : (tilde c).ncard = 3 := by
      rcases Γ.size_cases hc with h2 | h3
      · exact absurd (Or.inl (Or.inr (mem_iUnion₂.2 ⟨c, ⟨hc, h2⟩, hzc'⟩))) hzsk
      · exact h3
    obtain ⟨hdisc, -⟩ := Γ.isDisc_of_three hc h3
    obtain ⟨hC, hCbd⟩ := isClosedDisc_image hdisc cap.isEmbedding
    have hopen := hC.isOpen_discInt hman
    have hbdU : discBd (cap.emb '' closure c) ⊆ D.U := by
      rw [hCbd, h.hU]
      exact image_mono fun w hw ↦ Or.inr (mem_iUnion₂.2 ⟨c, ⟨hc, h3⟩, hw⟩)
    have hyB : cap.emb z ∈ discInt (cap.emb '' closure c) :=
      ⟨mem_image_of_mem _ (subset_closure hzc'), fun hc' ↦ hyD.2 (hbdU hc')⟩
    have hin : connectedComponentIn (univ \ D.U) x ⊆ discInt (cap.emb '' closure c) := by
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hopen
        hC.isClosed.isOpen_compl ?_ (fun w hw ↦ ?_) ⟨_, hy, hyB⟩
      · exact disjoint_left.2 fun w hw hn ↦ hn hw.1
      · by_cases hwC : w ∈ cap.emb '' closure c
        · exact Or.inl ⟨hwC, fun hb ↦ (connectedComponentIn_subset _ _ hw).2 (hbdU hb)⟩
        · exact Or.inr hwC
    obtain ⟨⟨u, hu, hue⟩, -⟩ := hin (mem_connectedComponentIn hxD)
    exact hx ⟨u, Γ.closure_subset_U hc hu, hue⟩
theorem IsSkHat.no_loops (hS : IsSurface S) {cap : IsCappedSurface S Shat} {Γ : Painting S}
    {D : Drawing Shat} (h : IsSkHat cap Γ D) :
    ∀ e ∈ D.E, ∃ u w, u ≠ w ∧ closure e ∩ D.V = {u, w} := by
  intro C hC
  obtain ⟨e, he, rfl⟩ := (h.edge_iff hS).mp hC
  obtain ⟨u, w, huw, ht, htV, -⟩ := Γ.sk_line he
  refine ⟨cap.emb u, cap.emb w, cap.isEmbedding.injective.ne huw, ?_⟩
  have hset : closure e ∩ Γ.V = {u, w} := by
    rw [← ht]
    ext x
    constructor
    · rintro ⟨hx, hxV⟩
      exact ⟨hx, fun hxe ↦ (he.2.1 hxe).2 hxV⟩
    · exact fun hx ↦ ⟨hx.1, htV hx⟩
  rw [(cap.isClosedEmbedding hS).closure_image_eq, h.hV, ← image_inter cap.isEmbedding.injective,
    hset, image_pair]
theorem pinch_of_cell {T : Type} [TopologicalSpace T] (hT : IsClosedSurface T) {D : Drawing T}
    {C F : Set T} (hC : IsClosedDisc C) (hF : IsOArc F) {v : T} (hsub : F ⊆ C)
    (hint : F \ {v} ⊆ discInt C) (hU : C ∩ D.U ⊆ discBd C) :
    ∃ Δ, IsClosedDisc Δ ∧ discBd Δ = F ∧ Δ ∩ D.U ⊆ {v} := by
  have : T2Space T := hT.2.1
  have hman : ∀ x : T, IsManifoldPoint x := (Surface.IsClosedSurface.isSurface hT).2.2
  obtain ⟨Δ, ⟨hΔC, hΔ, hbd, -⟩, -⟩ := disc_oArc C F hC hsub hF
  refine ⟨Δ, hΔ, hbd, ?_⟩
  rintro y ⟨hyΔ, hyU⟩
  by_contra hyv
  have hyb := hU ⟨hΔC hyΔ, hyU⟩
  have hyF : y ∉ F := fun h ↦ (hint ⟨h, hyv⟩).2 hyb
  have hyint : y ∈ discInt Δ := ⟨hyΔ, by rwa [hbd]⟩
  have hin : y ∈ interior C := mem_interior.mpr ⟨discInt Δ, fun x hx ↦ hΔC hx.1,
    hΔ.isOpen_discInt hman, hyint⟩
  rw [← GM11.IsClosedDisc.frontier_eq_discBd hT hC] at hyb
  exact hyb.2 hin
theorem pinch (hS : IsSurface S) {cap : IsCappedSurface S Shat} {Γ : Painting S} {D : Drawing Shat}
    (h : IsSkHat cap Γ D) (h3 : Γ.IsInternallyThreeConnected) {r : Set Shat}
    (hr : r ∈ Γ.hatRegions cap) {v₀ : S} (hv₀ : v₀ ∈ Γ.V) {F : Set Shat} (hF : IsOArc F)
    (hvF : cap.emb v₀ ∈ F) (hcl : cap.emb v₀ ∈ closure (F \ {cap.emb v₀}))
    (hsub : F \ {cap.emb v₀} ⊆ r) :
    ∃ Δ, IsClosedDisc Δ ∧ discBd Δ = F ∧ Δ ∩ D.U ⊆ {cap.emb v₀} := by
  have hT := cap.isClosedSurface
  have : T2Space Shat := hT.2.1
  have hman : ∀ x : Shat, IsManifoldPoint x := (Surface.IsClosedSurface.isSurface hT).2.2
  have hrU : r ⊆ (Γ.hatU cap)ᶜ := by
    obtain ⟨x, hx, rfl⟩ := hr
    exact connectedComponentIn_subset _ _
  rcases hatRegion_cases hS cap Γ hr with hrr | ⟨Θ, hΘ, rfl⟩
  · have hFr : F ⊆ range cap.emb := fun x hx ↦ by
      by_cases hxv : x = cap.emb v₀
      · exact ⟨v₀, hxv.symm⟩
      · exact hrr (hsub ⟨hx, hxv⟩)
    have hFe : cap.emb '' (cap.emb ⁻¹' F) = F := image_preimage_eq_of_subset hFr
    set F₀ := cap.emb ⁻¹' F with hF₀
    have hO : IsOArc F₀ := by
      obtain ⟨φ⟩ := hF
      rw [← hFe] at φ
      exact ⟨φ.trans (cap.isEmbedding.homeomorphImage F₀).symm⟩
    have hF₀U : F₀ ∩ Γ.U ⊆ {v₀} := by
      rintro x ⟨hxF, hxU⟩
      by_contra hxv
      exact hrU (hsub ⟨hxF, fun he ↦ hxv (cap.isEmbedding.injective he)⟩)
        (mem_image_of_mem _ hxU)
    have hbdU : F₀ ∩ bd S ⊆ {v₀} := fun x hx ↦ hF₀U ⟨hx.1, Γ.bd_subset hx.2⟩
    have hVU : F₀ ∩ Γ.V ⊆ {v₀} := fun x hx ↦ hF₀U ⟨hx.1, Γ.V_subset hx.2⟩
    have hc₁ : (F₀ ∩ Γ.V).ncard ≤ 1 := by
      simpa using ncard_le_ncard hVU (finite_singleton v₀)
    have hc₂ : (F₀ ∩ bd S).ncard ≤ 1 := by
      simpa using ncard_le_ncard hbdU (finite_singleton v₀)
    obtain ⟨Δ₀, hΔ₀, hbd, hV⟩ := h3.2 F₀ hO (fun x hx ↦ by
      have := hF₀U hx
      rw [mem_singleton_iff.mp this]
      exact hv₀) ((finite_singleton v₀).subset hbdU) (by omega)
    obtain ⟨hΔ, hbdΔ⟩ := isClosedDisc_image hΔ₀ cap.isEmbedding
    refine ⟨cap.emb '' Δ₀, hΔ, by rw [hbdΔ, hbd, hFe], ?_⟩
    refine disc_misses hman (h.no_loops hS) hΔ (by rw [h.hV]; exact mem_image_of_mem _ hv₀) ?_ ?_
    · rintro _ ⟨hy, hyU⟩
      rw [hbdΔ, hbd] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [h.hU] at hyU
      obtain ⟨z, hz, hzx⟩ := hyU
      obtain rfl := cap.isEmbedding.injective hzx
      exact congrArg _ (hF₀U ⟨hx, Γ.skU_subset hz⟩)
    · rintro _ ⟨⟨x, hx, rfl⟩, hyV⟩
      rw [h.hV] at hyV
      obtain ⟨z, hz, hzx⟩ := hyV
      obtain rfl := cap.isEmbedding.injective hzx
      exact congrArg _ (hVU ⟨hV ⟨hx, hz⟩, hz⟩)
  · have hC := cap.cuffDisc_closedDisc Θ hΘ
    have hint : F \ {cap.emb v₀} ⊆ discInt (closure (cap.cuffDisc Θ)) := by
      rw [← cap.cuffDisc_eq_discInt hS hΘ]
      exact hsub
    refine pinch_of_cell hT hC hF (fun x hx ↦ ?_) hint ?_
    · by_cases hxv : x = cap.emb v₀
      · rw [hxv]
        exact closure_mono hsub hcl
      · exact subset_closure (hsub ⟨hx, hxv⟩)
    · rintro y ⟨hyC, hyU⟩
      rw [cap.cuffDisc_bd Θ hΘ]
      rw [cap.closure_cuffDisc hS hΘ] at hyC
      rcases hyC with hy | hy
      · rw [h.hU] at hyU
        obtain ⟨z, -, rfl⟩ := hyU
        exact absurd (mem_range_self z) (cap.notMem_range hΘ hy)
      · exact hy
end Hat
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface unitInterval
theorem exists_spoke_of_line {T : Type} [TopologicalSpace T] [T2Space T] {U V : Set T} {G : Drawing T}
    (hpre : IsPreRadial U V G)
    (hmax : ∀ G' : Drawing T, IsPreRadial U V G' → G.IsSubdrawing G' → G'.IsSubdrawing G)
    {r : Set T} (hr : r ∈ componentsIn Uᶜ) {c x : T} (hcr : c ∈ r) (hc : c ∈ G.V) (hx : x ∈ V)
    {K : Set T} (hK : IsLineWithEnds K c x) (hcx : c ≠ x) (hKr : K \ {c, x} ⊆ r)
    (hKU : Disjoint (K \ {c, x}) G.U) (hrU : Disjoint r U) (hVU : V ⊆ U) :
    ∃ h ∈ G.E, closure h ∩ G.V = {x, c} := by
  classical
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hpre
  have hxV : x ∈ G.V := h₂ hx
  have hVsub : (GM11.lineDrawing hK hcx).V ⊆ G.V := by
    rintro y (rfl | rfl)
    · exact hc
    · exact hxV
  have hmeet : G.U ∩ (GM11.lineDrawing hK hcx).U ⊆ G.V ∩ (GM11.lineDrawing hK hcx).V := by
    rintro y ⟨hy, hyK⟩
    have : y ∈ ({c, x} : Set T) := by
      by_contra hn
      exact disjoint_left.mp hKU ⟨hyK, hn⟩ hy
    exact ⟨hVsub this, this⟩
  let G₂ : Drawing T := G.glue (GM11.lineDrawing hK hcx) hmeet
  have hGV : G₂.V = G.V := union_eq_left.mpr hVsub
  have hGE : G₂.E = G.E ∪ {K \ {c, x}} := by
    change (G.glue (GM11.lineDrawing hK hcx) hmeet).E = _
    rw [Drawing.glue_E, GM11.lineDrawing_E]
  have hKcl : closure (K \ {c, x}) = K := GM11.closure_sdiff_pair hK
  have hKV : K ∩ G.V = {x, c} := by
    apply subset_antisymm
    · rintro y ⟨hyK, hyV⟩
      by_contra hn
      have hn' : y ∉ ({c, x} : Set T) := fun h ↦ hn (by rw [pair_comm]; exact h)
      exact disjoint_left.mp hKU ⟨hyK, hn'⟩ (G.V_subset_U hyV)
    · have hend : ({c, x} : Set T) ⊆ K := (GM11.lineDrawing hK hcx).V_subset_U
      rintro y (rfl | rfl)
      · exact ⟨hend (Or.inr rfl), hxV⟩
      · exact ⟨hend (Or.inl rfl), hc⟩
  have hcnV : c ∉ V := fun h ↦ disjoint_left.mp hrU hcr (hVU h)
  by_contra hno
  have key : ∀ f ∈ G.E, ∀ v w, K ∩ G.V = {v, w} → closure f ∩ G.V = {v, w} → False :=
    fun f hf v w hKe hfe ↦ hno ⟨f, hf, hfe.trans (hKe.symm.trans hKV)⟩
  have hiv : ∀ e ∈ G₂.E, ∀ f ∈ G₂.E, e ≠ f → ∀ v ∈ V, ∀ r' ∈ componentsIn Uᶜ, ∀ w ∈ r' ∩ G₂.V,
      closure e ∩ G₂.V = {v, w} → closure f ∩ G₂.V = {v, w} →
      ¬ ∃ Δ : Set T, IsClosedDisc Δ ∧ Δ ⊆ r' ∪ {v} ∧ subBd Δ = closure e ∪ closure f := by
    rw [hGE, hGV]
    rintro e (he | rfl) f (hf | rfl) hef v hv r' hr' w hw hee hfe hΔ
    · exact h₆ e he f hf hef v hv r' hr' w hw hee hfe hΔ
    · rw [hKcl] at hfe
      exact key e he v w hfe hee
    · rw [hKcl] at hee
      exact key f hf v w hee hfe
    · exact hef rfl
  have hpre' : IsPreRadial U V G₂ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, hiv⟩
    · apply subset_antisymm
      · rintro y ⟨hyU, hyG | hyK⟩
        · rw [← h₁]
          exact ⟨hyU, hyG⟩
        · by_cases hym : y ∈ ({c, x} : Set T)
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
  have hsub : G.IsSubdrawing G₂ := ⟨by rw [hGV], by rw [hGE]; exact subset_union_left⟩
  have hback := hmax G₂ hpre' hsub
  have hmem : K \ {c, x} ∈ G.E := hback.2 (by rw [hGE]; exact Or.inr rfl)
  obtain ⟨y, hy⟩ := (GM11.isPathConnected_sdiff_pair hK).nonempty
  exact disjoint_left.mp hKU hy (G.closure_subset_U hmem (subset_closure hy))
variable {S Shat : Type} [TopologicalSpace S] [T2Space S] [TopologicalSpace Shat]
theorem IsSkHat.E_nonempty {cap : IsCappedSurface S Shat} {Γ : Painting S} {D : Drawing Shat}
    (hS : IsSurface S) (hD : IsSkHat cap Γ D) (hE : Γ.E.Nonempty) : D.E.Nonempty := by
  obtain ⟨c, hc⟩ := hE
  have hy : ∃ y, y ∈ Γ.skU \ Γ.V := by
    rcases Γ.size_cases hc with h2 | h3
    · obtain ⟨y, hy⟩ := hc.1
      exact ⟨y, Or.inl (Or.inr (mem_iUnion₂.2 ⟨c, ⟨hc, h2⟩, hy⟩)), Γ.disjoint_V hc hy⟩
    · obtain ⟨hdisc, hT, hfin⟩ := Γ.isDisc_of_three hc h3
      have htl : tilde c ⊆ discBd (closure c) := hT
      have hnt : (discBd (closure c)).Nontrivial := by
        obtain ⟨a, b, z, hab, -, -, hset⟩ := Set.ncard_eq_three.mp h3
        exact ⟨a, htl (hset ▸ Or.inl rfl), b, htl (hset ▸ Or.inr (Or.inl rfl)), hab⟩
      have hinf : (discBd (closure c)).Infinite := by
        obtain ⟨φ⟩ := hdisc.isOArc_discBd
        have hconn : IsPreconnected (discBd (closure c)) := by
          have : discBd (closure c) = range fun z ↦ (φ z).1 := by
            ext x
            exact ⟨fun hx ↦ ⟨φ.symm ⟨x, hx⟩, by simp⟩, by rintro ⟨z, rfl⟩; exact (φ z).2⟩
          rw [this]
          exact isPreconnected_range (continuous_subtype_val.comp φ.continuous)
        exact IsPreconnected.infinite_of_nontrivial hconn hnt
      obtain ⟨y, hy, hyn⟩ := hinf.exists_notMem_finite hfin
      refine ⟨y, Or.inr (mem_iUnion₂.2 ⟨c, ⟨hc, h3⟩, hy⟩), fun hyV ↦ hyn ?_⟩
      have := discBd_subset _ hy
      exact ⟨this, fun hyc ↦ Γ.disjoint_V hc hyc hyV⟩
  obtain ⟨y, hy⟩ := hy
  obtain ⟨e, he, -⟩ := exists_arcComp_superset (isPathConnected_singleton y)
    (singleton_subset_iff.2 hy)
  exact ⟨_, (hD.edge_iff hS).mpr ⟨e, he, rfl⟩⟩
theorem closure_edge_subset {T : Type} [TopologicalSpace T] [T2Space T] {G : Drawing T} {e : Set T}
    (he : e ∈ G.E) : closure e ⊆ e ∪ G.V := by
  have hne : Nonempty T := he.1.to_subtype.map Subtype.val
  obtain ⟨γ, hγ⟩ := GM11.exists_edgePar G
  have hcl : closure e ⊆ range (γ e) := by
    refine closure_minimal ?_ (isCompact_range (hγ.cont e he)).isClosed
    intro x hx
    rw [← hγ.image e he] at hx
    obtain ⟨t, -, rfl⟩ := hx
    exact mem_range_self t
  intro x hx
  obtain ⟨t, rfl⟩ := hcl hx
  by_cases h0 : t = 0
  · exact Or.inr (h0 ▸ hγ.zero e he)
  by_cases h1 : t = 1
  · exact Or.inr (h1 ▸ hγ.one e he)
  refine Or.inl ((hγ.image e he).subset ?_)
  exact ⟨t, ⟨unitInterval.pos_iff_ne_zero.mpr h0, unitInterval.lt_one_iff_ne_one.mpr h1⟩, rfl⟩
theorem RadialDrawing.exists_spoke {cap : IsCappedSurface S Shat} {Γ : Painting S}
    (rad : RadialDrawing cap Γ) (hS : IsSurface S) (h2 : ∀ r ∈ Γ.hatRegions cap, IsOpenDisc r)
    (hE : Γ.E.Nonempty) {w : Shat} (hw : w ∈ rad.Rstar) {v : S} (hv : v ∈ Γ.V)
    (hcl : cap.emb v ∈ closure (rad.regionOf w)) :
    ∃ e ∈ rad.G.E, closure e ∩ rad.G.V = {cap.emb v, w} := by
  classical
  have hT := cap.isClosedSurface
  have : T2Space Shat := hT.2.1
  have : ConnectedSpace Shat := cap.connected
  obtain ⟨D, W, hDU, hDV, hD2, -, hG'⟩ := Γ.exists_hubDrawing hS cap h2
  have hD : IsSkHat cap Γ D := ⟨hDU, hDV⟩
  obtain ⟨G', hpre, hU', hV', hE'⟩ := hG' rad.G rad.isPreRadial
  obtain ⟨hG1, hG2, hG3, hG4, hG5, hG6⟩ := id rad.isPreRadial
  have hhat : ∀ x ∈ Γ.hatRegions cap, Disjoint x (Γ.hatU cap) := by
    rintro _ ⟨y, hy, rfl⟩
    exact disjoint_left.mpr fun z hz hzU ↦ connectedComponentIn_subset _ _ hz hzU
  obtain ⟨r₀, hr₀, hwr₀⟩ := hG4 w hw
  have hwU : w ∈ (Γ.hatU cap)ᶜ := fun hc ↦ disjoint_left.mp (hhat r₀ hr₀) hwr₀ hc
  set r := rad.regionOf w with hrdef
  have hrhat : r ∈ Γ.hatRegions cap := ⟨w, hwU, rfl⟩
  have hwr : w ∈ r := mem_connectedComponentIn hwU
  have hrD := hD.hatRegion_mem_R hS hrhat
  have hvhat : cap.emb v ∈ Γ.hatV cap := mem_image_of_mem _ hv
  have hvD : cap.emb v ∈ D.V := by
    rw [hDV]
    exact hvhat
  have hGsub : rad.G.IsSubdrawing G' := ⟨by rw [hV']; exact subset_union_left, by rw [hE']⟩
  let A : Set ℕ := {n | ∃ G₄ : Drawing Shat, (GM11.PaintingOrDrawing.drawing D).IsPreRadialDrawing G₄ ∧
    G'.IsSubdrawing G₄ ∧ G₄.E.ncard = n}
  have hAne : A.Nonempty := ⟨_, G', hpre, ⟨subset_rfl, subset_rfl⟩, rfl⟩
  have hAb : BddAbove A := ⟨D.V.ncard + 2 * D.E.ncard, by
    rintro _ ⟨G₄, h₄, -, rfl⟩
    exact GM11.ncard_spokes_le (Γ := D) (Γ' := G₄) ⟨hD2, h₄⟩ hT⟩
  obtain ⟨G₃, hpre₃, hsub₃, hc₃⟩ := Nat.sSup_mem hAne hAb
  have hrad : GM11.PreRad (GM11.PaintingOrDrawing.drawing D) G₃ := ⟨hD2, hpre₃⟩
  have hmax : GM11.RadMax (GM11.PaintingOrDrawing.drawing D) G₃ := by
    intro G₄ h₄ hs
    refine ⟨fun y hy ↦ ?_, ?_⟩
    · by_cases hyV : y ∈ D.V
      · exact hpre₃.2.1 hyV
      obtain ⟨p, hp, hyp⟩ := h₄.2.2.2.1 y ⟨hy, hyV⟩
      obtain ⟨y', ⟨hy'p, hy'⟩, -⟩ := hpre₃.2.2.1 p hp
      rw [(h₄.2.2.1 p hp).unique ⟨hyp, hy⟩ ⟨hy'p, hs.1 hy'⟩]
      exact hy'
    · have hle : G₄.E.ncard ≤ G₃.E.ncard := by
        rw [hc₃]
        exact le_csSup hAb ⟨G₄, h₄, ⟨hsub₃.1.trans hs.1, hsub₃.2.trans hs.2⟩, rfl⟩
      exact (eq_of_subset_of_ncard_le hs.2 hle G₄.finite_edges).ge
  have hsub : rad.G.IsSubdrawing G₃ := ⟨hGsub.1.trans hsub₃.1, hGsub.2.trans hsub₃.2⟩
  have hw₃ : w ∈ G₃.V := hsub.1 hw.1
  obtain ⟨h, hh, hcap⟩ := GM11.exists_spoke_at hrad hmax hT (hD.E_nonempty hS hE) hrD hwr hw₃ hvD hcl
  have hwv : w ≠ cap.emb v := fun he ↦ hw.2 (he ▸ hvhat)
  have hvG : cap.emb v ∈ rad.G.V := hG2 hvhat
  by_cases hhG : h ∈ rad.G.E
  · refine ⟨h, hhG, Subset.antisymm ?_ ?_⟩
    · rintro y ⟨hy, hyG⟩
      have : y ∈ closure h ∩ G₃.V := ⟨hy, hsub.1 hyG⟩
      rwa [hcap] at this
    · rintro y (rfl | rfl)
      · have : cap.emb v ∈ closure h ∩ G₃.V := by rw [hcap]; exact Or.inl rfl
        exact ⟨this.1, hvG⟩
      · have : y ∈ closure h ∩ G₃.V := by rw [hcap]; exact Or.inr rfl
        exact ⟨this.1, hw.1⟩
  have hK : IsLineWithEnds (closure h) w (cap.emb v) :=
    GM11.isLine_closure hh hwv (by rw [hcap, pair_comm])
  obtain ⟨v', hv', r', hr', w', hw', hw'V, hset, hsubr⟩ := GM11.spoke_ends hrad hT hh
  have hw'D : w' ∉ D.V := fun hc ↦ GM11.region_subset hr' hw' (D.V_subset_U hc)
  have hwD : w ∉ D.V := fun hc ↦ hw.2 (by rw [hDV] at hc; exact hc)
  have hww : w' = w := by
    have h₁ : w' ∈ closure h ∩ G₃.V := by rw [hset]; exact Or.inr rfl
    rw [hcap] at h₁
    rcases h₁ with h₁ | h₁
    · exact absurd (h₁ ▸ hvD) hw'D
    · exact h₁
  subst hww
  have hrr : r' = r := GM11.region_eq_of_mem hr' hrD hw' hwr
  subst hrr
  have hKsd : closure h \ {w', cap.emb v} ⊆ h := by
    rintro y ⟨hy, hyn⟩
    rcases closure_edge_subset hh hy with h₁ | h₁
    · exact h₁
    · have h₂ : y ∈ closure h ∩ G₃.V := ⟨hy, h₁⟩
      rw [hcap] at h₂
      exact absurd (show y ∈ ({w', cap.emb v} : Set Shat) by rw [pair_comm]; exact h₂) hyn
  have hKU : Disjoint (closure h \ {w', cap.emb v}) rad.G.U := by
    refine disjoint_left.mpr fun y hy hyG ↦ ?_
    have hyh := hKsd hy
    have hyV : y ∉ rad.G.V := fun hc ↦ (hh.2.1 hyh).2 (hsub.1 hc)
    obtain ⟨e, he, hye⟩ := exists_arcComp_superset (F := rad.G.U \ rad.G.V)
      (isPathConnected_singleton y) (singleton_subset_iff.2 ⟨hyG, hyV⟩)
    exact hhG (arcComp_eq_of_mem hh (hsub.2 he) hyh (hye rfl) ▸ he)
  exact exists_spoke_of_line rad.isPreRadial rad.maximal hrhat hwr hw.1 hvhat hK hwv
    (hKsd.trans hsubr) hKU (hhat _ hrhat) (image_mono Γ.V_subset)
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface unitInterval
variable {S Shat : Type} [TopologicalSpace S] [T2Space S] [TopologicalSpace Shat]
section Regions
variable {cap : IsCappedSurface S Shat} {Γ : Painting S} {D : Drawing Shat}
theorem IsSkHat.region_cases (h : IsSkHat cap Γ D) (hS : IsSurface S) {r : Set Shat} (hr : r ∈ D.R) :
    r ∈ Γ.hatRegions cap ∨ ∃ c ∈ Γ.E, (tilde c).ncard = 3 ∧ r ⊆ cap.emb '' closure c := by
  have hT := cap.isClosedSurface
  have : T2Space Shat := hT.2.1
  have hman : ∀ x : Shat, IsManifoldPoint x := (Surface.IsClosedSurface.isSurface hT).2.2
  have hsub : D.U ⊆ Γ.hatU cap := by
    rw [h.hU]
    exact image_mono Γ.skU_subset
  obtain ⟨x, hx, rfl⟩ := hr
  by_cases hxU : x ∈ Γ.hatU cap
  · right
    obtain ⟨z, hzU, rfl⟩ := hxU
    have hzsk : z ∉ Γ.skU := fun hc ↦ hx.2 (by rw [h.hU]; exact mem_image_of_mem _ hc)
    have hzV : z ∉ Γ.V := fun hc ↦ hzsk (Or.inl (Or.inl hc))
    obtain ⟨c, hc, hzc⟩ := exists_arcComp_superset (F := Γ.U \ Γ.V)
      (isPathConnected_singleton z) (singleton_subset_iff.2 ⟨hzU, hzV⟩)
    have hzc' : z ∈ c := hzc rfl
    have h3 : (tilde c).ncard = 3 := by
      rcases Γ.size_cases hc with h2 | h3
      · exact absurd (Or.inl (Or.inr (mem_iUnion₂.2 ⟨c, ⟨hc, h2⟩, hzc'⟩))) hzsk
      · exact h3
    obtain ⟨hdisc, -⟩ := Γ.isDisc_of_three hc h3
    obtain ⟨hC, hCbd⟩ := isClosedDisc_image hdisc cap.isEmbedding
    have hopen := hC.isOpen_discInt hman
    have hbdU : discBd (cap.emb '' closure c) ⊆ D.U := by
      rw [hCbd, h.hU]
      exact image_mono fun w hw ↦ Or.inr (mem_iUnion₂.2 ⟨c, ⟨hc, h3⟩, hw⟩)
    have hyB : cap.emb z ∈ discInt (cap.emb '' closure c) :=
      ⟨mem_image_of_mem _ (subset_closure hzc'), fun hc' ↦ hx.2 (hbdU hc')⟩
    refine ⟨c, hc, h3, ?_⟩
    have hin : connectedComponentIn (univ \ D.U) (cap.emb z) ⊆ discInt (cap.emb '' closure c) := by
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hopen
        hC.isClosed.isOpen_compl ?_ (fun w hw ↦ ?_) ⟨_, mem_connectedComponentIn hx, hyB⟩
      · exact disjoint_left.2 fun w hw hn ↦ hn hw.1
      · by_cases hwC : w ∈ cap.emb '' closure c
        · exact Or.inl ⟨hwC, fun hb ↦ (connectedComponentIn_subset _ _ hw).2 (hbdU hb)⟩
        · exact Or.inr hwC
    exact fun w hw ↦ (hin hw).1
  · left
    have hhat : connectedComponentIn (Γ.hatU cap)ᶜ x ∈ Γ.hatRegions cap := ⟨x, hxU, rfl⟩
    have hR := h.hatRegion_mem_R hS hhat
    have hxm : x ∈ connectedComponentIn (Γ.hatU cap)ᶜ x := mem_connectedComponentIn hxU
    have : connectedComponentIn (univ \ D.U) x = connectedComponentIn (Γ.hatU cap)ᶜ x :=
      GM11.region_eq_of_mem ⟨x, hx, rfl⟩ hR (mem_connectedComponentIn hx) hxm
    rw [this]
    exact hhat
end Regions
section Pairs
variable {cap : IsCappedSurface S Shat} {Γ : Painting S}
theorem RadialDrawing.regionOf_mem (rad : RadialDrawing cap Γ) {w : Shat} (hw : w ∈ rad.Rstar) :
    rad.regionOf w ∈ Γ.hatRegions cap ∧ w ∈ rad.regionOf w := by
  obtain ⟨r₀, ⟨y, hy, rfl⟩, hwr₀⟩ := rad.isPreRadial.2.2.2.1 w hw
  have hwU : w ∈ (Γ.hatU cap)ᶜ := connectedComponentIn_subset _ _ hwr₀
  exact ⟨⟨w, hwU, rfl⟩, mem_connectedComponentIn hwU⟩
end Pairs
end GraphMinor.GM19
end
section
namespace GraphMinor.Surface
open Set Topology

variable {X : Type} [TopologicalSpace X]
theorem IsLineWithEnds.diff_eq [T2Space X] {L : Set X} {u v : X} {a : unitInterval → X} (ha : IsArcMap a) (hr : range a = L)
    (h0 : a 0 = u) (h1 : a 1 = v) : L \ {u, v} = extI a '' Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨hx, hne⟩
    obtain ⟨t, rfl⟩ := hr.symm.subset hx
    have ht0 : (t : ℝ) ≠ 0 := fun he => hne (.inl (by rw [← h0]; exact congrArg a (Subtype.ext he)))
    have ht1 : (t : ℝ) ≠ 1 := fun he => hne (.inr (by rw [← h1]; exact congrArg a (Subtype.ext he)))
    exact ⟨t, ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩, extI_coe a t⟩
  · rintro ⟨t, ht, rfl⟩
    have hm : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    rw [extI_of_mem a hm]
    refine ⟨hr ▸ ⟨_, rfl⟩, ?_⟩
    rintro (he | he)
    · have := congrArg Subtype.val (ha.2 (he.trans h0.symm))
      exact ht.1.ne' this
    · have := congrArg Subtype.val (ha.2 (he.trans h1.symm))
      exact ht.2.ne this
theorem IsLineWithEnds.subset_closure_diff [T2Space X] {L : Set X} {u v : X} (h : IsLineWithEnds L u v) :
    L ⊆ closure (L \ {u, v}) := by
  obtain ⟨a, ha, hr, h0, h1⟩ := h.exists_arc
  rw [IsLineWithEnds.diff_eq ha hr h0 h1]
  refine subset_trans ?_ (image_closure_subset_closure_image (continuous_extI ha.1))
  rw [closure_Ioo (zero_ne_one' ℝ), ← hr]
  rintro _ ⟨t, rfl⟩
  exact ⟨t, t.2, extI_coe a t⟩
variable {V : Set X} {E : Set (Set X)}
section
end
section
end
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric

variable {S S' : Type} [TopologicalSpace S] [TopologicalSpace S'] [T2Space S'] {ψ : S' → S}
def LiftPair (ψ : S' → S) (Z : Set S) (u v : S) (X Y : Set S') : Prop :=
  ∃ x0 x1 y0 y1, IsLineWithEnds X x0 x1 ∧ IsLineWithEnds Y y0 y1 ∧ Disjoint X Y ∧ X ∪ Y = ψ ⁻¹' Z ∧ BijOn ψ X Z ∧
    BijOn ψ Y Z ∧ ψ x0 = u ∧ ψ y0 = u ∧ ψ x1 = v ∧ ψ y1 = v
theorem oArc_of_lines {X : Type} [TopologicalSpace X] [T2Space X] {A B : Set X} {u v : X} (hA : IsLineWithEnds A u v)
    (hB : IsLineWithEnds B u v) (hi : A ∩ B = {u, v}) : IsOArc (A ∪ B) := by
  obtain ⟨a, ha, rfl, rfl, rfl⟩ := hA.exists_arc
  obtain ⟨b, hb, rfl, h0, h1⟩ := hB.exists_arc
  refine oArc_of_two_arcs ha hb h0.symm h1.symm fun s t he => ?_
  have hm : a s ∈ range a ∩ range b := ⟨⟨s, rfl⟩, ⟨t, he.symm⟩⟩
  rw [hi] at hm
  rcases hm with hm | hm
  · left
    have e1 : s = 0 := ha.2 hm
    subst e1
    exact ⟨rfl, hb.2 (he.symm.trans h0.symm)⟩
  · right
    have e1 : s = 1 := ha.2 hm
    subst e1
    exact ⟨rfl, hb.2 (he.symm.trans h1.symm)⟩
theorem IsOArc.lines {X : Type} [TopologicalSpace X] [T2Space X] {F : Set X} (hF : IsOArc F) {x y : X} (hx : x ∈ F) (hy : y ∈ F)
    (hxy : x ≠ y) : ∃ A B, IsLineWithEnds A x y ∧ IsLineWithEnds B x y ∧ A ∪ B = F ∧ A ∩ B = {x, y} := by
  obtain ⟨a, b, h1, rfl, rfl, rfl⟩ := hF.exists_arcs hx hy hxy
  refine ⟨range a, range b, h1.arc_left.isLineWithEnds, ?_, rfl, h1.inter⟩
  have := h1.arc_right.isLineWithEnds
  rwa [h1.zero, h1.one] at this
end GraphMinor.Surface
end
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface GraphMinor.GM11
variable {S Shat : Type} [TopologicalSpace S] [T2Space S] [TopologicalSpace Shat]
  {cap : IsCappedSurface S Shat} {Γ : Painting S}
theorem RadialDrawing.exists_full (rad : RadialDrawing cap Γ) (hS : IsSurface S)
    (h2 : ∀ r ∈ Γ.hatRegions cap, IsOpenDisc r) (hE : Γ.E.Nonempty) :
    ∃ D G₃ : Drawing Shat, IsSkHat cap Γ D ∧ PreRad (PaintingOrDrawing.drawing D) G₃ ∧
      RadMax (PaintingOrDrawing.drawing D) G₃ ∧ rad.G.IsSubdrawing G₃ ∧
      ∀ e ∈ G₃.E, ∀ r ∈ Γ.hatRegions cap, e ⊆ r → e ∈ rad.G.E := by
  classical
  have hT := cap.isClosedSurface
  have : T2Space Shat := hT.2.1
  have : ConnectedSpace Shat := cap.connected
  obtain ⟨D, W, hDU, hDV, hD2, -, hG'⟩ := Γ.exists_hubDrawing hS cap h2
  have hD : IsSkHat cap Γ D := ⟨hDU, hDV⟩
  obtain ⟨G', hpre, hU', hV', hE'⟩ := hG' rad.G rad.isPreRadial
  obtain ⟨hG1, hG2, hG3, hG4, hG5, hG6⟩ := id rad.isPreRadial
  have hGsub : rad.G.IsSubdrawing G' := ⟨by rw [hV']; exact subset_union_left, by rw [hE']⟩
  let A : Set ℕ := {n | ∃ G₄ : Drawing Shat, (PaintingOrDrawing.drawing D).IsPreRadialDrawing G₄ ∧
    G'.IsSubdrawing G₄ ∧ G₄.E.ncard = n}
  have hAne : A.Nonempty := ⟨_, G', hpre, ⟨subset_rfl, subset_rfl⟩, rfl⟩
  have hAb : BddAbove A := ⟨D.V.ncard + 2 * D.E.ncard, by
    rintro _ ⟨G₄, h₄, -, rfl⟩
    exact ncard_spokes_le (Γ := D) (Γ' := G₄) ⟨hD2, h₄⟩ hT⟩
  obtain ⟨G₃, hpre₃, hsub₃, hc₃⟩ := Nat.sSup_mem hAne hAb
  have hrad : PreRad (PaintingOrDrawing.drawing D) G₃ := ⟨hD2, hpre₃⟩
  have hmax : RadMax (PaintingOrDrawing.drawing D) G₃ := by
    intro G₄ h₄ hs
    refine ⟨fun y hy ↦ ?_, ?_⟩
    · by_cases hyV : y ∈ D.V
      · exact hpre₃.2.1 hyV
      obtain ⟨p, hp, hyp⟩ := h₄.2.2.2.1 y ⟨hy, hyV⟩
      obtain ⟨y', ⟨hy'p, hy'⟩, -⟩ := hpre₃.2.2.1 p hp
      rw [(h₄.2.2.1 p hp).unique ⟨hyp, hy⟩ ⟨hy'p, hs.1 hy'⟩]
      exact hy'
    · have hle : G₄.E.ncard ≤ G₃.E.ncard := by
        rw [hc₃]
        exact le_csSup hAb ⟨G₄, h₄, ⟨hsub₃.1.trans hs.1, hsub₃.2.trans hs.2⟩, rfl⟩
      exact (eq_of_subset_of_ncard_le hs.2 hle G₄.finite_edges).ge
  have hsub : rad.G.IsSubdrawing G₃ := ⟨hGsub.1.trans hsub₃.1, hGsub.2.trans hsub₃.2⟩
  refine ⟨D, G₃, hD, hrad, hmax, hsub, ?_⟩
  have hhat : ∀ x ∈ Γ.hatRegions cap, Disjoint x (Γ.hatU cap) := by
    rintro _ ⟨y, hy, rfl⟩
    exact disjoint_left.mpr fun z hz hzU ↦ connectedComponentIn_subset _ _ hz hzU
  let E₄ : Set (Set Shat) := {e | e ∈ G₃.E ∧ ∃ r ∈ Γ.hatRegions cap, e ⊆ r}
  let G₄ : Drawing Shat := G₃.span rad.G.V E₄
  have hends : ∀ e ∈ E₄, ∃ v ∈ Γ.hatV cap, ∃ w ∈ rad.G.V \ Γ.hatV cap,
      closure e ∩ G₃.V = {v, w} := by
    rintro e ⟨he, r, hr, her⟩
    obtain ⟨v, hv, r', hr', w, hw, hwV, hset, hsubr⟩ := spoke_ends hrad hT he
    obtain ⟨x, hx⟩ := he.1
    have hrD := hD.hatRegion_mem_R hS hr
    obtain rfl : r' = r := region_eq_of_mem hr' hrD (hsubr hx) (her hx)
    obtain ⟨w₀, ⟨hw₀r, hw₀⟩, -⟩ := hG3 r' hr
    have hww : w = w₀ := (hpre₃.2.2.1 r' hrD).unique ⟨hw, hwV⟩ ⟨hw₀r, hsub.1 hw₀⟩
    subst hww
    refine ⟨v, ?_, w, ⟨hw₀, fun hc ↦ disjoint_left.mp (hhat _ hr) hw (image_mono Γ.V_subset hc)⟩,
      hset⟩
    rw [hD.hV] at hv
    exact hv
  have hG4V : G₄.V = rad.G.V := by
    apply Subset.antisymm
    · rw [Drawing.span_V]
      rintro y (hy | hy)
      · exact hy.1
      · obtain ⟨e, he, hye⟩ := mem_iUnion₂.mp hy
        obtain ⟨v, hv, w, hw, hset⟩ := hends e he.1
        have : y ∈ closure e ∩ G₃.V := hye
        rw [hset] at this
        rcases this with rfl | rfl
        · exact hG2 hv
        · exact hw.1
    · intro y hy
      rw [Drawing.span_V]
      exact Or.inl ⟨hy, hsub.1 hy⟩
  have hG4E : G₄.E = E₄ := by
    rw [Drawing.span_E]
    exact inter_eq_left.mpr fun _ h ↦ h.1
  have hcap : ∀ e ∈ E₄, closure e ∩ G₄.V = closure e ∩ G₃.V := by
    intro e he
    obtain ⟨v, hv, w, hw, hset⟩ := hends e he
    apply Subset.antisymm
    · rintro y ⟨hy, hyV⟩
      exact ⟨hy, hsub.1 (hG4V ▸ hyV)⟩
    · rintro y hy
      refine ⟨hy.1, ?_⟩
      rw [hset] at hy
      rw [hG4V]
      rcases hy with rfl | rfl
      · exact hG2 hv
      · exact hw.1
  have hpre₄ : IsPreRadial (Γ.hatU cap) (Γ.hatV cap) G₄ := by
    refine ⟨?_, hG4V ▸ hG2, hG4V ▸ hG3, hG4V ▸ hG4, ?_, ?_⟩
    · apply Subset.antisymm
      · rintro y ⟨hyU, hyG⟩
        by_cases hyV : y ∈ G₄.V
        · rw [← hG1]
          exact ⟨hyU, rad.G.V_subset_U (hG4V ▸ hyV)⟩
        · obtain ⟨e, he, hye⟩ := G₄.exists_edge_of_mem hyG hyV
          rw [hG4E] at he
          obtain ⟨-, r, hr, her⟩ := he
          exact absurd hyU (disjoint_left.mp (hhat r hr) (her hye))
      · intro y hy
        exact ⟨image_mono Γ.V_subset hy, G₄.V_subset_U (hG4V ▸ hG2 hy)⟩
    · intro e he
      rw [hG4E] at he
      obtain ⟨v, hv, w, hw, hset⟩ := hends e he
      exact ⟨v, hv, w, hG4V ▸ hw, by rw [hcap e he, hset]⟩
    · intro e he f hf hne v hv r hr w hw h₁ h₂
      rw [hG4E] at he hf
      rw [hcap e he] at h₁
      rw [hcap f hf] at h₂
      refine hpre₃.2.2.2.2.2 e he.1 f hf.1 hne v ?_ r (hD.hatRegion_mem_R hS hr) w
        ⟨hw.1, hsub.1 (hG4V ▸ hw.2)⟩ h₁ h₂
      change v ∈ D.V
      rw [hD.hV]
      exact hv
  have hup : rad.G.IsSubdrawing G₄ := by
    refine ⟨hG4V.ge, fun e he ↦ ?_⟩
    rw [hG4E]
    refine ⟨hsub.2 he, ?_⟩
    obtain ⟨x, hx⟩ := he.1
    have hdis : ∀ y ∈ e, y ∉ Γ.hatU cap := by
      intro y hy hyU
      have : y ∈ Γ.hatU cap ∩ rad.G.U := ⟨hyU, (he.2.1 hy).1⟩
      rw [hG1] at this
      exact (he.2.1 hy).2 (hG2 this)
    have hxc : x ∈ (Γ.hatU cap)ᶜ := hdis x hx
    refine ⟨connectedComponentIn (Γ.hatU cap)ᶜ x, ⟨x, hxc, rfl⟩, ?_⟩
    exact he.2.2.1.isConnected.isPreconnected.subset_connectedComponentIn hx hdis
  intro e he r hr her
  have := (rad.maximal G₄ hpre₄ hup).2
  exact this (hG4E ▸ ⟨he, r, hr, her⟩)
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface GraphMinor.GM11
variable {S Shat : Type} [TopologicalSpace S] [T2Space S] [TopologicalSpace Shat] [T2Space Shat]
  {cap : IsCappedSurface S Shat} {Γ : Painting S} {rad : RadialDrawing cap Γ}
theorem RadialDrawing.edge_ends (rad : RadialDrawing cap Γ) {e : Set Shat} (he : e ∈ rad.G.E) :
    ∃ v ∈ Γ.V, ∃ w ∈ rad.Rstar, closure e ∩ rad.G.V = {cap.emb v, w} := by
  obtain ⟨_, ⟨v, hv, rfl⟩, w, hw, h⟩ := rad.isPreRadial.2.2.2.2.1 e he
  exact ⟨v, hv, w, hw, h⟩
theorem RadialDrawing.edge_subset_region (rad : RadialDrawing cap Γ) {e : Set Shat} {x w : Shat}
    (he : e ∈ rad.G.E) (hw : w ∈ rad.Rstar) (hset : closure e ∩ rad.G.V = {x, w}) :
    e ⊆ rad.regionOf w := by
  have hdis : e ⊆ (Γ.hatU cap)ᶜ := fun y hy hyU ↦ by
    have hm : y ∈ Γ.hatU cap ∩ rad.G.U := ⟨hyU, rad.G.closure_subset_U he (subset_closure hy)⟩
    rw [rad.isPreRadial.1] at hm
    exact (he.2.1 hy).2 (rad.isPreRadial.2.1 hm)
  have hwcl : w ∈ closure e := by
    have : w ∈ closure e ∩ rad.G.V := by rw [hset]; exact Or.inr rfl
    exact this.1
  have hwU := (rad.regionOf_mem hw).2
  have hwn : w ∈ (Γ.hatU cap)ᶜ := connectedComponentIn_subset _ _ hwU
  have hconn : IsPreconnected (insert w e) := by
    have : insert w e = e ∪ {w} := by rw [union_singleton]
    rw [this]
    exact he.2.2.1.isConnected.isPreconnected.subset_closure subset_union_left
      (union_subset subset_closure (singleton_subset_iff.mpr hwcl))
  have hsub := hconn.subset_connectedComponentIn (mem_insert w e)
    (insert_subset hwn hdis)
  exact (subset_insert w e).trans hsub
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface
variable {S : Type} [TopologicalSpace S] [T2Space S]
section OneCuff
variable {Θ : Set S} (f : Circle ≃ₜ Θ) {N : Set S}
theorem cuffPoint_shift (a : ℝ) (m : ℤ) : cuffPoint f (a + m * (2 * Real.pi)) = cuffPoint f a := by
  have h : Circle.exp (a + m * (2 * Real.pi)) = Circle.exp a := Circle.exp_eq_exp.mpr ⟨m, rfl⟩
  simp only [cuffPoint, h]
end OneCuff
end GraphMinor.GM19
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

variable {S : Type} [TopologicalSpace S] {Γ Γ' : Drawing S} [T2Space S] [ConnectedSpace S]
  (hrad : PreRad (PaintingOrDrawing.drawing Γ) Γ') (hS : IsClosedSurface S)
  (hmax : RadMax (PaintingOrDrawing.drawing Γ) Γ')
include hrad hS
theorem spoke_at_hub {γ : Set S → I → S} (hγ : EdgePar (radialUnion hrad) γ) {r p s : Set S} (hr : r ∈ Γ.R)
    {c : S} (hc : c ∈ r) (hcV : c ∈ Γ'.V) (hp : p ∈ (radialUnion hrad).R) (hpr : p ⊆ r) (hs : s ∈ Γ'.E)
    (hsp : s ⊆ closure p) : ∃ k : halfEdges (radialUnion hrad) γ c, k.1.1 = s := by
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  obtain ⟨v, hv, r', hr', w, hwr, hwV, hcap, hsub⟩ := spoke_ends hrad hS hs
  obtain ⟨y, hy⟩ := hs.1
  obtain ⟨z, hz, hzp⟩ := mem_closure_iff.mp (hsp hy) r' (region_isOpen hr') (hsub hy)
  obtain rfl : r' = r := region_eq_of_mem hr' hr hz (hpr hzp)
  have hwc : w = c := hub_unique hrad hr hc hcV hwr hwV
  subst hwc
  have hcs : w ∈ closure s := by
    have : w ∈ closure s ∩ Γ'.V := by rw [hcap]; simp
    exact this.1
  have hsH : s ∈ (radialUnion hrad).E := by
    rw [radialUnion_E]
    exact Or.inr hs
  have hcH : w ∈ (radialUnion hrad).V := by
    rw [radialUnion_V]
    exact hcV
  obtain ⟨b, hb⟩ := exists_end_eq hγ hsH hcH hcs
  exact ⟨⟨(s, b), hsH, hb⟩, rfl⟩
theorem spoke_end {r s : Set S} (hr : r ∈ Γ.R) {c : S} (hc : c ∈ r) (hcV : c ∈ Γ'.V) (hs : s ∈ Γ'.E)
    (hcs : c ∈ closure s) : ∃ a ∈ Γ.V, closure s ∩ Γ'.V = {a, c} := by
  obtain ⟨v, hv, r', hr', w, hwr, hwV, hcap, hsub⟩ := spoke_ends hrad hS hs
  have hcv : c ≠ v := fun h => region_subset hr hc (Γ.V_subset_U (h ▸ hv))
  have hmem : c ∈ closure s ∩ Γ'.V := ⟨hcs, hcV⟩
  rw [hcap] at hmem
  rcases hmem with h | h
  · exact (hcv h).elim
  · have h' : c = w := h
    exact ⟨v, hv, by rw [hcap, h']⟩
theorem corner_mem {γ : Set S → I → S} {r : Set S} (hr : r ∈ Γ.R) {c : S} (hc : c ∈ r) (hcV : c ∈ Γ'.V)
    {next : halfEdges (radialUnion hrad) γ c → halfEdges (radialUnion hrad) γ c}
    {ρ P Q : halfEdges (radialUnion hrad) γ c → Set S} {W : Set S}
    {τ : halfEdges (radialUnion hrad) γ c → I}
    (hsec : IsSectors (radialUnion hrad) γ c next ρ P W Q τ)
    {k k' : halfEdges (radialUnion hrad) γ c} (h : k'.1.1 ⊆ closure (ρ k)) : k' = k ∨ k' = next k := by
  have hcor := IsSectors.corners hsec
  obtain ⟨l, rfl⟩ := next_surjective hcor k'
  rcases IsCorners.sides hcor l (ρ k) (IsCorners.region hcor k) h with h₁ | h₁
  · by_contra hn
    push Not at hn
    by_cases hkl : k = l
    · exact hn.2 (hkl ▸ rfl)
    · exact corner_regions_ne hrad hS hr hc hcV hsec hkl h₁
  · by_contra hn
    push Not at hn
    exact corner_regions_ne hrad hS hr hc hcV hsec (Ne.symm hn.1) h₁
include hmax in
theorem corner_data (hE : Γ.E.Nonempty)
    (hloop : ∀ e ∈ Γ.E, ∃ x y, x ≠ y ∧ closure e ∩ Γ.V = {x, y})
    {γ : Set S → I → S} (hγ : EdgePar (radialUnion hrad) γ) {r : Set S} (hr : r ∈ Γ.R) {c : S} (hc : c ∈ r)
    (hcV : c ∈ Γ'.V)
    {next : halfEdges (radialUnion hrad) γ c → halfEdges (radialUnion hrad) γ c}
    {ρ P Q : halfEdges (radialUnion hrad) γ c → Set S} {W : Set S}
    {τ : halfEdges (radialUnion hrad) γ c → I}
    (hsec : IsSectors (radialUnion hrad) γ c next ρ P W Q τ)
    (hρr : ∀ k, ρ k ⊆ r) (k : halfEdges (radialUnion hrad) γ c) :
    ∃ e ∈ Γ.E, ∃ a b, a ≠ b ∧ a ∈ Γ.V ∧ b ∈ Γ.V ∧ closure e ∩ Γ.V = {a, b} ∧ e ⊆ closure (ρ k) ∧
      closure k.1.1 ∩ Γ'.V = {a, c} ∧ closure (next k).1.1 ∩ Γ'.V = {b, c} ∧
      frontier (ρ k) = closure k.1.1 ∪ closure (next k).1.1 ∪ closure e := by
  classical
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  have hcor := IsSectors.corners hsec
  have hp : ρ k ∈ (radialUnion hrad).R := IsCorners.region hcor k
  have hspoke : ∀ i : halfEdges (radialUnion hrad) γ c, i.1.1 ∈ Γ'.E := fun i =>
    hub_half_spoke hrad hr hc i hγ
  have hhalf : ∀ i : halfEdges (radialUnion hrad) γ c, c ∈ closure i.1.1 := fun i => by
    have := end_mem_closure hγ i.2.1 i.1.2
    rwa [i.2.2] at this
  have hsurj := next_surjective hcor
  have hkcl : k.1.1 ⊆ closure (ρ k) := by
    obtain ⟨l, hl⟩ := hsurj k
    have := IsCorners.right hcor l
    rwa [hl] at this
  have hnkcl : (next k).1.1 ⊆ closure (ρ k) := IsCorners.left hcor k
  obtain ⟨a, ha, hcapa⟩ := spoke_end hrad hS hr hc hcV (hspoke k) (hhalf k)
  obtain ⟨b, hb, hcapb⟩ := spoke_end hrad hS hr hc hcV (hspoke (next k)) (hhalf (next k))
  obtain ⟨e, he, hep, hu, hv⟩ := face_edge hrad hS hmax hE hp
  obtain ⟨x, y, hxy, hcap⟩ := hloop e he
  have heH : e ∈ (radialUnion hrad).E := by
    rw [radialUnion_E]
    exact Or.inl he
  have hsec' : ∀ x : Γ.V, ∃ next ρ P W Q τ, IsSectors (radialUnion hrad) γ x.1 next ρ P W Q τ :=
    fun x => exists_sectors hS _ hγ
      (by rw [radialUnion_V]; exact radial_V hrad x.2) (two_half_edges hrad hS hmax hE hγ x.2)
  have hend : ∀ z, z ∈ closure e ∩ Γ.V → z = a ∨ z = b := by
    rintro z ⟨hze, hzV⟩
    have hzH : z ∈ (radialUnion hrad).V := by
      rw [radialUnion_V]
      exact radial_V hrad hzV
    obtain ⟨bb, hbb⟩ := exists_end_eq hγ heH hzH hze
    obtain ⟨_, _, _, _, _, _, hs⟩ := hsec' ⟨z, hzV⟩
    obtain ⟨φ, hφ, hφp, -⟩ := exists_adj hrad hS hmax hE hγ hzV hs ⟨(e, bb), heH, hbb⟩ he hp hep
    obtain ⟨k', hk'⟩ := spoke_at_hub hrad hS hγ hr hc hcV hp (hρr k) hφ hφp
    have hzφ : z ∈ closure φ.1.1 := by
      have := end_mem_closure hγ φ.2.1 φ.1.2
      rwa [φ.2.2] at this
    have hzc : z ≠ c := fun h => region_subset hr hc (Γ.V_subset_U (h ▸ hzV))
    rw [← hk'] at hzφ
    rcases corner_mem hrad hS hr hc hcV hsec (hk' ▸ hφp) with rfl | rfl
    · have : z ∈ closure k'.1.1 ∩ Γ'.V := ⟨hzφ, radial_V hrad hzV⟩
      rw [hcapa] at this
      exact Or.inl (this.resolve_right hzc)
    · have : z ∈ closure (next k).1.1 ∩ Γ'.V := ⟨hzφ, radial_V hrad hzV⟩
      rw [hcapb] at this
      exact Or.inr (this.resolve_right hzc)
  have hxm : x ∈ closure e ∩ Γ.V := by rw [hcap]; simp
  have hym : y ∈ closure e ∩ Γ.V := by rw [hcap]; simp
  have hab : a ≠ b := by
    rintro rfl
    have h₁ := (hend x hxm).elim id id
    have h₂ := (hend y hym).elim id id
    exact hxy (h₁.trans h₂.symm)
  have hcape : closure e ∩ Γ.V = {a, b} := by
    rw [hcap]
    rcases hend x hxm with rfl | rfl <;> rcases hend y hym with rfl | rfl
    · exact (hxy rfl).elim
    · rfl
    · exact pair_comm _ _
    · exact (hxy rfl).elim
  refine ⟨e, he, a, b, hab, ha, hb, hcape, hep, hcapa, hcapb, ?_⟩
  have hclosed : IsClosed (closure k.1.1 ∪ closure (next k).1.1 ∪ closure e) :=
    (isClosed_closure.union isClosed_closure).union isClosed_closure
  rw [(region_isOpen hp).frontier_eq]
  apply subset_antisymm
  · rintro z ⟨hzcl, hzp⟩
    have hzU : z ∈ (radialUnion hrad).U := by
      by_contra hn
      obtain ⟨p', hp', hzp'⟩ := exists_region_of_notMem hn
      obtain ⟨w, hw', hw⟩ := mem_closure_iff.mp hzcl p' (region_isOpen hp') hzp'
      exact hzp (region_eq_of_mem hp' hp hw' hw ▸ hzp')
    by_cases hzV : z ∈ (radialUnion hrad).V
    · rw [radialUnion_V] at hzV
      by_cases hzΓ : z ∈ Γ.V
      · have hmem : z ∈ closure e ∩ Γ.V := ⟨hv z hzΓ hzcl, hzΓ⟩
        exact Or.inr hmem.1
      · obtain ⟨r', hr', hzr'⟩ := hrad.2.2.2.2.1 z ⟨hzV, hzΓ⟩
        obtain ⟨w, hw', hw⟩ := mem_closure_iff.mp hzcl r' (region_isOpen hr') hzr'
        obtain rfl : r' = r := region_eq_of_mem hr' hr hw' (hρr k hw)
        have hzc : z = c := hub_unique hrad hr hc hcV hzr' hzV
        exact Or.inl (Or.inl (hzc ▸ hhalf k))
    · rw [(radialUnion hrad).U_eq] at hzU
      rcases hzU with h | h
      · exact (hzV h).elim
      obtain ⟨g, hg, hzg'⟩ := mem_iUnion₂.mp h
      have hzg : z ∈ g := (radialUnion hrad).closure_diff_V hg ▸ ⟨hzg', hzV⟩
      have hgp : g ⊆ closure (ρ k) :=
        edge_subset_closure_of_incident hS hg hp ⟨z, hzg, hzcl⟩
      rw [radialUnion_E] at hg
      rcases hg with hg | hg
      · have := hu g hg hgp
        subst this
        exact Or.inr hzg'
      · obtain ⟨k', hk'⟩ := spoke_at_hub hrad hS hγ hr hc hcV hp (hρr k) hg hgp
        rcases corner_mem hrad hS hr hc hcV hsec (hk' ▸ hgp) with rfl | rfl
        · exact Or.inl (Or.inl (hk' ▸ hzg'))
        · exact Or.inl (Or.inr (hk' ▸ hzg'))
  · have hdis : ∀ {g : Set S}, g ∈ (radialUnion hrad).E → closure g ⊆ (radialUnion hrad).U :=
      fun hg => (radialUnion hrad).closure_subset_U hg
    have hk₁ : k.1.1 ∈ (radialUnion hrad).E := k.2.1
    have hk₂ : (next k).1.1 ∈ (radialUnion hrad).E := (next k).2.1
    rintro z ((h | h) | h)
    · exact ⟨closure_minimal hkcl isClosed_closure h, fun hz => region_subset hp hz (hdis hk₁ h)⟩
    · exact ⟨closure_minimal hnkcl isClosed_closure h, fun hz => region_subset hp hz (hdis hk₂ h)⟩
    · exact ⟨closure_minimal hep isClosed_closure h, fun hz => region_subset hp hz (hdis heH h)⟩
include hmax in
theorem hub_two_halves (hE : Γ.E.Nonempty)
    (hloop : ∀ e ∈ Γ.E, ∃ x y, x ≠ y ∧ closure e ∩ Γ.V = {x, y})
    {γ : Set S → I → S} (hγ : EdgePar (radialUnion hrad) γ) {r : Set S} (hr : r ∈ Γ.R) {c : S} (hc : c ∈ r)
    (hcV : c ∈ Γ'.V) : 2 ≤ Nat.card (halfEdges (radialUnion hrad) γ c) := by
  classical
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  obtain ⟨z, hzr, hzU⟩ := exists_notMem_U (Γ := radialUnion hrad) hS
    (region_isOpen hr) (region_nonempty hr)
  obtain ⟨p, hp, hzp⟩ := exists_region_of_notMem hzU
  have hpr : p ⊆ r := by
    obtain ⟨r', hr', hpr'⟩ := exists_region_of_sub hrad hp
    obtain rfl := region_eq_of_mem hr' hr (hpr' hzp) hzr
    exact hpr'
  obtain ⟨e, he, hep, -, -⟩ := face_edge hrad hS hmax hE hp
  obtain ⟨x, y, hxy, hcap⟩ := hloop e he
  have heH : e ∈ (radialUnion hrad).E := by
    rw [radialUnion_E]
    exact Or.inl he
  have hsec' : ∀ x : Γ.V, ∃ next ρ P W Q τ, IsSectors (radialUnion hrad) γ x.1 next ρ P W Q τ :=
    fun x => exists_sectors hS _ hγ
      (by rw [radialUnion_V]; exact radial_V hrad x.2) (two_half_edges hrad hS hmax hE hγ x.2)
  have hend : ∀ z, z ∈ closure e ∩ Γ.V → ∃ k : halfEdges (radialUnion hrad) γ c, z ∈ closure k.1.1 := by
    rintro z ⟨hze, hzV⟩
    have hzH : z ∈ (radialUnion hrad).V := by
      rw [radialUnion_V]
      exact radial_V hrad hzV
    obtain ⟨bb, hbb⟩ := exists_end_eq hγ heH hzH hze
    obtain ⟨_, _, _, _, _, _, hs⟩ := hsec' ⟨z, hzV⟩
    obtain ⟨φ, hφ, hφp, -⟩ := exists_adj hrad hS hmax hE hγ hzV hs ⟨(e, bb), heH, hbb⟩ he hp hep
    obtain ⟨k', hk'⟩ := spoke_at_hub hrad hS hγ hr hc hcV hp hpr hφ hφp
    have hzφ : z ∈ closure φ.1.1 := by
      have := end_mem_closure hγ φ.2.1 φ.1.2
      rwa [φ.2.2] at this
    exact ⟨k', hk' ▸ hzφ⟩
  have hxm : x ∈ closure e ∩ Γ.V := by rw [hcap]; simp
  have hym : y ∈ closure e ∩ Γ.V := by rw [hcap]; simp
  obtain ⟨k₁, hk₁⟩ := hend x hxm
  obtain ⟨k₂, hk₂⟩ := hend y hym
  have hne : k₁ ≠ k₂ := by
    rintro rfl
    have hcs : c ∈ closure k₁.1.1 := by
      have := end_mem_closure hγ k₁.2.1 k₁.1.2
      rwa [k₁.2.2] at this
    obtain ⟨a, ha, hcapa⟩ := spoke_end hrad hS hr hc hcV (hub_half_spoke hrad hr hc k₁ hγ) hcs
    have hxc : x ≠ c := fun h => region_subset hr hc (Γ.V_subset_U (h ▸ hxm.2))
    have hyc : y ≠ c := fun h => region_subset hr hc (Γ.V_subset_U (h ▸ hym.2))
    have h₁ : x ∈ closure k₁.1.1 ∩ Γ'.V := ⟨hk₁, radial_V hrad hxm.2⟩
    have h₂ : y ∈ closure k₁.1.1 ∩ Γ'.V := ⟨hk₂, radial_V hrad hym.2⟩
    rw [hcapa] at h₁ h₂
    exact hxy ((h₁.resolve_right hxc).trans (h₂.resolve_right hyc).symm)
  have hfin : Finite (halfEdges (radialUnion hrad) γ c) := (finite_halfEdges _ _ _).to_subtype
  have hnt : Nontrivial (halfEdges (radialUnion hrad) γ c) := ⟨k₁, k₂, hne⟩
  exact Finite.one_lt_card
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface

variable {S : Type} [TopologicalSpace S]
variable {Γ' : Drawing S} {θ : ℕ}
omit [TopologicalSpace S] in
theorem mem_tail_of_closed {α β : Type} {G : Graph α β} {u : α} (W : GraphWalk G u u) (hpos : 0 < W.length) {x : α}
    (hx : x ∈ W.support) : x ∈ W.support.tail := by
  rw [W.support_eq_cons, List.mem_cons] at hx
  rcases hx with rfl | hx
  · cases W with
    | nil _ => simp [GraphWalk.length, GraphWalk.edges] at hpos
    | cons hl r => exact r.end_mem_support
  · exact hx
theorem two_mul_ncard_le_length {G : Drawing S} (X : Set S) (hb : ∀ e x y, G.toGraph.IsLink e x y → (x ∈ X ↔ y ∉ X))
    {C : Drawing S} (hC : C.IsCircuit) (hCs : C.IsSubdrawing G) : 2 * (X ∩ C.V).ncard ≤ C.length := by
  classical
  obtain ⟨u, W, ⟨hnd, hed⟩, hpos, hCV, hCE⟩ := hC
  have hlen : C.length = W.length := by
    rw [Drawing.length, hCE]
    have h : {e | e ∈ W.edges} = (W.edges.toFinset : Set (Set S)) := by
      ext x
      simp
    rw [h, ncard_coe_finset, List.toFinset_card_of_nodup hed]
    rfl
  have hb' : ∀ e x y, C.toGraph.IsLink e x y → (x ∈ Xᶜ ↔ y ∉ Xᶜ) := by
    intro e x y hl
    have h := hb e x y ⟨hCs.2 hl.1, hCs.1 hl.2.1, hCs.1 hl.2.2.1, by
      rw [← hCs.closure_inter_V hl.1]
      exact hl.2.2.2⟩
    simp only [mem_compl_iff, not_not]
    tauto
  have hc := two_mul_count_le Xᶜ hb' W
  have htail : W.support.tail.length = W.length := by
    rw [List.length_tail, length_support]
    rfl
  have hsum : W.support.tail.countP (· ∈ X) + W.support.tail.countP (· ∈ Xᶜ) = W.length := by
    rw [← htail, List.length_eq_countP_add_countP (fun x => decide (x ∈ X))]
    congr 1
    apply congrArg (fun f : S → Bool => W.support.tail.countP f)
    funext a
    simp [Set.mem_compl_iff]
  have hmem : ∀ x ∈ W.support, x ∈ W.support.tail := fun _ hx => mem_tail_of_closed W hpos hx
  have hcard : (X ∩ C.V).ncard ≤ W.support.tail.countP (· ∈ X) := by
    have hsub : X ∩ C.V ⊆ ((W.support.tail.filter (· ∈ X)).toFinset : Set S) := by
      rintro x ⟨hxX, hxV⟩
      rw [hCV] at hxV
      simpa using ⟨hmem x hxV, hxX⟩
    have := ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [ncard_coe_finset, List.toFinset_card_of_nodup (hnd.filter _)] at this
    rwa [List.countP_eq_length_filter]
  omega
end GraphMinor.GM11
end
section
namespace GraphMinor.GM17
open Set Function Topology Metric Classical
open scoped Convex
open GraphMinor.Surface



section DiscsAndLines
variable {S : Type} [TopologicalSpace S]
theorem isLineWithEnds_symm {L : Set S} {u v : S} (h : IsLineWithEnds L u v) :
    IsLineWithEnds L v u := by
  rcases h with ⟨f, hf0, hf1⟩
  let rev : unitInterval ≃ₜ unitInterval :=
    { toFun := unitInterval.symm
      invFun := unitInterval.symm
      left_inv := unitInterval.symm_symm
      right_inv := unitInterval.symm_symm
      continuous_toFun := unitInterval.continuous_symm
      continuous_invFun := unitInterval.continuous_symm }
  refine ⟨rev.trans f, ?_, ?_⟩
  · change (f (unitInterval.symm 0)).1 = v
    rw [unitInterval.symm_zero]
    exact hf1
  · change (f (unitInterval.symm 1)).1 = u
    rw [unitInterval.symm_one]
    exact hf0
theorem ends_subset_of_isLineWithEnds {L : Set S} {u v : S} (h : IsLineWithEnds L u v) :
    {u, v} ⊆ L ∧ {u, v} ⊆ lineEnds L := by
  rcases h with ⟨f, hf0, hf1⟩
  refine ⟨?_, ?_⟩
  · rintro x (rfl | rfl)
    · rw [← hf0]; exact (f 0).2
    · rw [← hf1]; exact (f 1).2
  · rintro x (rfl | rfl)
    · exact ⟨v, f, hf0, hf1⟩
    · exact ⟨u, isLineWithEnds_symm ⟨f, hf0, hf1⟩⟩
end DiscsAndLines
end GraphMinor.GM17
end
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface GraphMinor.GM11
variable {T : Type} [TopologicalSpace T]
theorem null_of_param [T2Space T] {F : Set T} (hnull : IsNullHomotopicOArc F) (γ : C(Circle, T))
    (hr : range γ = F) : ClosedCurveIsNullHomotopicIn univ γ := by
  obtain ⟨φ, x, hx, H, -, h0, h1⟩ := hnull
  have hγF : ∀ z, γ z ∈ F := fun z => hr ▸ mem_range_self z
  let r : C(Circle, Circle) := ⟨fun z => φ.symm ⟨γ z, hγF z⟩, by fun_prop⟩
  have hr' : ∀ z, (φ (r z)).1 = γ z := fun z => by simp [r]
  refine ⟨x, hx, ⟨fun q => H (r q.1, q.2), by fun_prop⟩, fun _ => mem_univ _, fun z => ?_, fun z => ?_⟩
  · exact (h0 (r z)).trans (hr' z)
  · exact h1 (r z)
theorem path_refl_of_null {w : T} (P : Path w w) {γ : C(Circle, T)} (hγ : ∀ t, γ (arcParam 1 t) = P t)
    (h : ClosedCurveIsNullHomotopicIn univ γ) : P.Homotopic (Path.refl w) := by
  obtain ⟨x, -, H, -, h0, h1⟩ := h
  let F : C(unitInterval × unitInterval, T) := ⟨fun q => H (arcParam 1 q.1, q.2), by fun_prop⟩
  refine loop_homotopic_refl P F (c := x) (fun s => ?_) (fun v => ?_) (fun s => ?_)
  · change H (arcParam 1 s, 0) = _
    rw [h0, hγ]
  · simp [F, arcParam_zero, arcParam_one]
  · exact h1 _
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Topology Metric GraphMinor.Surface GraphMinor.GM07 GraphMinor.GM11

variable {S : Type} [TopologicalSpace S] [T1Space S]
theorem tilde_eq_inter_V (G : Drawing S) {e : Set S} (he : e ∈ G.E) :
    tilde e = closure e ∩ G.V := by
  ext x
  constructor
  · intro hx
    refine ⟨hx.1, ?_⟩
    by_contra hV
    exact hx.2 (by rw [← G.closure_diff_V he]; exact ⟨hx.1, hV⟩)
  · intro hx
    exact ⟨hx.1, fun hxe ↦ (he.2.1 hxe).2 hx.2⟩
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface GraphMinor.GM11
variable {S : Type} [TopologicalSpace S]
def LoopFree (D : Drawing S) : Prop :=
  ∀ e ∈ D.E, ∃ u v : S, u ≠ v ∧ tilde e = {u, v} ∧ IsLineWithEnds (closure e) u v
end GraphMinor.GM19
end
section
namespace GraphMinor.GM17
open Set Topology GraphMinor.Surface
variable {S : Type} [TopologicalSpace S]
theorem lineEnds_eq [T2Space S] {L : Set S} {u v : S} (h : IsLineWithEnds L u v) : lineEnds L = {u, v} := by
  apply subset_antisymm _ (ends_subset_of_isLineWithEnds h).2
  rintro x ⟨y, f', h1, -⟩
  obtain ⟨f, rfl, rfl⟩ := h
  let g : unitInterval ≃ₜ unitInterval := f'.trans f.symm
  have hg : ∀ t, (f (g t)).1 = (f' t).1 := fun t => by simp [g]
  rcases g.continuous.strictMono_of_inj g.injective with hm | ha
  · left
    obtain ⟨t, ht⟩ := g.surjective 0
    have : g 0 = 0 := le_antisymm ((hm.monotone unitInterval.nonneg').trans_eq ht) unitInterval.nonneg'
    rw [← h1, ← hg, this]
  · right
    obtain ⟨t, ht⟩ := g.surjective 1
    have : g 0 = 1 := le_antisymm unitInterval.le_one' (ht.symm.le.trans (ha.antitone unitInterval.nonneg'))
    rw [← h1, ← hg, this]
    rfl
end GraphMinor.GM17
end
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface GraphMinor.GM11
variable {S : Type} [TopologicalSpace S]
theorem gm19_of_loopFree [T2Space S] {D : Drawing S} (hb : bd S = ∅) (h : LoopFree D) :
    D.IsGM19Drawing := by
  refine ⟨fun e he => ?_, fun e _ => .inr (by simp [hb])⟩
  obtain ⟨u, v, huv, ht, hl⟩ := h e he
  obtain ⟨f, -⟩ := id hl
  exact ⟨by rw [ht, ncard_pair huv], by rw [ht]; exact (finite_singleton _).insert _, ⟨f⟩,
    by rw [ht, GM17.lineEnds_eq hl]⟩
end GraphMinor.GM19
end
section
namespace GraphMinor.Surface
open Set Topology Metric
variable {X : Type} [TopologicalSpace X]
theorem punctured_unit_ball : IsPreconnected (ball (0 : ℂ) 1 \ {0}) := by
  have hs : IsPreconnected (sphere (0 : ℂ) 1) := isPreconnected_sphere (by
    rw [Complex.rank_real_complex]
    norm_num) 0 1
  have h1 : IsPreconnected (Ioo (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1) := isPreconnected_Ioo.prod hs
  have h2 := h1.image (fun p : ℝ × ℂ => (p.1 : ℂ) * p.2) (by fun_prop)
  convert h2 using 1
  ext x
  constructor
  · rintro ⟨h3, h4⟩
    have h5 : x ≠ 0 := h4
    have h6 : 0 < ‖x‖ := norm_pos_iff.mpr h5
    refine ⟨(‖x‖, x / ‖x‖), ⟨⟨h6, by simpa using h3⟩, ?_⟩, ?_⟩
    · simp [h6.ne']
    · have : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast h6.ne'
      simp only
      field_simp
  · rintro ⟨⟨r, z⟩, ⟨h3, h4⟩, rfl⟩
    have h5 : ‖z‖ = 1 := by simpa using h4
    have h6 : (r : ℂ) ≠ 0 := by exact_mod_cast h3.1.ne'
    have h7 : z ≠ 0 := fun h => by simp [h] at h5
    constructor
    · simp [h5, abs_of_pos h3.1, h3.2]
    · simp [h6, h7]
theorem BallChart.isPreconnected_punctured {U : Set X} {h : X → ℂ} {g : ℂ → X} (c : BallChart 1 U h g) :
    IsPreconnected (U \ {g 0}) := by
  have h1 := punctured_unit_ball.image g (c.gc.mono sdiff_subset)
  convert h1 using 1
  ext x
  constructor
  · rintro ⟨h2, h3⟩
    refine ⟨h x, ⟨c.hm h2, fun h4 => h3 ?_⟩, c.gh h2⟩
    rw [← c.gh h2, show h x = 0 from h4]
    rfl
  · rintro ⟨y, ⟨h2, h3⟩, rfl⟩
    refine ⟨c.gm h2, fun h4 => h3 ?_⟩
    have h5 := c.hg h2
    rw [show g y = g 0 from h4, c.hg (by simp)] at h5
    exact h5.symm
variable [T2Space X]
theorem IsPreconnected.diff_point (hT : IsClosedSurface X) {U : Set X} (hU : IsPreconnected U) (hUo : IsOpen U) (p : X) :
    IsPreconnected (U \ {p}) := by
  by_cases hp : p ∈ U
  swap
  · rwa [sdiff_singleton_eq_self hp]
  obtain ⟨B, h, g, c, hBU, hg0⟩ := (hT.2.2 p).exists_ballChart hUo hp (R := 1) one_pos
  have hpc := c.isPreconnected_punctured
  rw [hg0] at hpc
  have hpB : p ∈ B := hg0 ▸ c.gm (by simp)
  rw [isPreconnected_iff_subset_of_disjoint] at hU ⊢
  intro A A' hA hA' hcov hd
  have hopen : IsOpen (U \ {p}) := hUo.sdiff isClosed_singleton
  have hAo := hA.inter hopen
  have hAo' := hA'.inter hopen
  have hcase : B \ {p} ⊆ A ∨ B \ {p} ⊆ A' := by
    refine isPreconnected_iff_subset_of_disjoint.mp hpc A A' hA hA' ((sdiff_subset_sdiff_left hBU).trans hcov) ?_
    refine Set.eq_empty_iff_forall_notMem.mpr fun y hy => ?_
    have : y ∈ (U \ {p}) ∩ (A ∩ A') := ⟨⟨hBU hy.1.1, hy.1.2⟩, hy.2⟩
    rw [hd] at this
    exact this
  have main : ∀ {A A' : Set X}, IsOpen A → IsOpen A' → U \ {p} ⊆ A ∪ A' → (U \ {p}) ∩ (A ∩ A') = ∅ → B \ {p} ⊆ A →
      U \ {p} ⊆ A ∨ U \ {p} ⊆ A' := by
    intro A A' hA hA' hcov hd hB
    have h1 := hU ((A ∩ (U \ {p})) ∪ B) (A' ∩ (U \ {p})) ((hA.inter hopen).union c.isOpen) (hA'.inter hopen) (fun y hy => by
      by_cases hyp : y = p
      · exact .inl (.inr (hyp ▸ hpB))
      · rcases hcov ⟨hy, hyp⟩ with h2 | h2
        · exact .inl (.inl ⟨h2, hy, hyp⟩)
        · exact .inr ⟨h2, hy, hyp⟩) (by
      refine Set.eq_empty_iff_forall_notMem.mpr ?_
      rintro y ⟨-, h2 | h2, ⟨h3, h4⟩⟩
      · have : y ∈ (U \ {p}) ∩ (A ∩ A') := ⟨h4, h2.1, h3⟩
        rw [hd] at this
        exact this
      · have h5 : y ∈ A := hB ⟨h2, h4.2⟩
        have : y ∈ (U \ {p}) ∩ (A ∩ A') := ⟨h4, h5, h3⟩
        rw [hd] at this
        exact this)
    rcases h1 with h1 | h1
    · left
      intro y hy
      rcases h1 hy.1 with h2 | h2
      · exact h2.1
      · exact hB ⟨h2, hy.2⟩
    · right
      intro y hy
      exact (h1 hy.1).1
  rcases hcase with h1 | h1
  · exact main hA hA' hcov hd h1
  · rcases main hA' hA (by rwa [union_comm]) (by rwa [inter_comm A']) h1 with h2 | h2
    · exact .inr h2
    · exact .inl h2
theorem isPreconnected_compl_finite (hT : IsClosedSurface X) [ConnectedSpace X] {P : Set X} (hP : P.Finite) :
    IsPreconnected Pᶜ := by
  induction P, hP using Set.Finite.induction_on with
  | empty => simpa using isPreconnected_univ
  | @insert a s _ hs ih =>
    have h1 := IsPreconnected.diff_point hT ih hs.isClosed.isOpen_compl a
    convert h1 using 1
    ext y
    simp only [mem_compl_iff, mem_insert_iff, not_or, mem_sdiff, mem_singleton_iff]
    tauto
end GraphMinor.Surface
end
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface
variable {S : Type} [TopologicalSpace S]
def ConnIn (D : Drawing S) (X : Set S) : Prop :=
  ∀ Y ⊆ X, Y.Nonempty → (∀ a ∈ Y, ∀ b ∈ X, D.adj.Adj a b → b ∈ Y) → Y = X
variable [T2Space S]
theorem exists_edge_of_mem (D : Drawing S) {x : S} (hx : x ∈ D.U) (hV : x ∉ D.V) : ∃ e ∈ D.E, x ∈ e := by
  obtain ⟨c, hc, hxc⟩ := exists_arcComp_superset (F := D.U \ D.V) (C := {x}) (isPathConnected_singleton x)
    (singleton_subset_iff.mpr ⟨hx, hV⟩)
  exact ⟨c, hc, hxc rfl⟩
theorem edge_eq_of_mem (D : Drawing S) {e f : Set S} (he : e ∈ D.E) (hf : f ∈ D.E) {x : S} (hxe : x ∈ closure e) (hxf : x ∈ closure f)
    (hV : x ∉ D.V) : e = f := by
  have h1 : x ∈ e := D.closure_diff_V he ▸ ⟨hxe, hV⟩
  have h2 : x ∈ f := D.closure_diff_V hf ▸ ⟨hxf, hV⟩
  exact arcComp_eq_of_mem he hf h1 h2
theorem exists_end (D : Drawing S) (hl : LoopFree D) {e : Set S} (he : e ∈ D.E) :
    ∃ u v, u ≠ v ∧ tilde e = {u, v} ∧ IsLineWithEnds (closure e) u v ∧ closure e ∩ D.V = {u, v} := by
  obtain ⟨u, v, huv, ht, hL⟩ := hl e he
  exact ⟨u, v, huv, ht, hL, by rw [← GraphMinor.GM19.tilde_eq_inter_V D he, ht]⟩
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface GraphMinor.GM11
variable {T : Type} [TopologicalSpace T]
theorem bool_cases {a b : Bool} (h : a ≠ b) {P : Bool → Prop} (ha : P a) (hb : P b) (c : Bool) : P c := by
  by_cases hc : c = a
  · exact hc ▸ ha
  · have : c = b := by
      revert h hc
      cases a <;> cases b <;> cases c <;> simp
    exact this ▸ hb
theorem exists_perimeter [ConnectedSpace T] (hT : IsClosedSurface T) {D G₃ : Drawing T}
    (hrad : PreRad (PaintingOrDrawing.drawing D) G₃)
    (hmax : RadMax (PaintingOrDrawing.drawing D) G₃) (hE : D.E.Nonempty)
    (hloop : ∀ e ∈ D.E, ∃ x y, x ≠ y ∧ closure e ∩ D.V = {x, y}) {r : Set T} (hr : r ∈ D.R)
    (honce : ∀ e₁ ∈ G₃.E, ∀ e₂ ∈ G₃.E, e₁ ⊆ r → e₂ ⊆ r → ∀ v ∈ D.V, ∀ c ∈ r, c ∈ G₃.V →
      closure e₁ ∩ G₃.V = {v, c} → closure e₂ ∩ G₃.V = {v, c} → e₁ = e₂) :
    ∃ (κ : Type) (_ : Finite κ) (next : κ → κ) (A : κ → T), Function.Injective A ∧
      Function.Injective next ∧ range A = D.V ∩ closure r ∧
      (∀ k, ∃ e ∈ D.E, closure e ∩ D.V = {A k, A (next k)}) ∧
      ∀ a b, Relation.ReflTransGen (fun x y => y = next x) a b := by
  classical
  have hlc : LocallyConnectedSpace T := IsClosedSurface.locallyConnectedSpace hT
  have hne : Nonempty T := ⟨(region_nonempty hr).some⟩
  have : T2Space T := hT.2.1
  obtain ⟨γ, hγ⟩ := exists_edgePar (radialUnion hrad)
  obtain ⟨c, ⟨hc, hcV⟩, -⟩ := hrad.2.2.2.1 r hr
  change c ∈ r at hc
  change c ∈ G₃.V at hcV
  have hcH : c ∈ (radialUnion hrad).V := by
    rw [radialUnion_V]
    exact hcV
  obtain ⟨next, ρ, Pc, Wc, Qc, τc, hsec⟩ := exists_sectors hT _ hγ hcH
    (hub_two_halves hrad hT hmax hE hloop hγ hr hc hcV)
  have hcor := IsSectors.corners hsec
  have hR : ∀ k, ρ k ∈ (radialUnion hrad).R := IsCorners.region hcor
  have hρr : ∀ k, ρ k ⊆ r := fun k => by
    obtain ⟨r', hr', hsub⟩ := exists_region_of_sub hrad (hR k)
    obtain ⟨w, hw', hw⟩ := mem_closure_iff.mp (IsCorners.closure_v hcor k) r (region_isOpen hr) hc
    obtain rfl := region_eq_of_mem hr' hr (hsub hw) hw'
    exact hsub
  have hdata := corner_data hrad hT hmax hE hloop hγ hr hc hcV hsec hρr
  choose E' hE' A B hAB hA hB hcap hep hcapa hcapb hfr using hdata
  have hsp : ∀ k : halfEdges (radialUnion hrad) γ c, k.1.1 ∈ G₃.E :=
    fun k => hub_half_spoke hrad hr hc k hγ
  have hBnext : ∀ k, B k = A (next k) := by
    intro k
    have h₁ : B k ∈ closure (next k).1.1 ∩ G₃.V := by rw [hcapb]; simp
    rw [hcapa] at h₁
    rcases h₁ with h | h
    · exact h
    · exact (region_subset hr hc (D.V_subset_U (h ▸ hB k))).elim
  have hAc : ∀ k, A k ≠ c := fun k h => region_subset hr hc (D.V_subset_U (h ▸ hA k))
  have hspr : ∀ k : halfEdges (radialUnion hrad) γ c, k.1.1 ⊆ r := by
    intro k
    obtain ⟨v, hv, r', hr', w, hw, hwV, hset, hsub⟩ := spoke_ends hrad hT (hsp k)
    have hcl : c ∈ closure k.1.1 ∩ G₃.V := by rw [hcapa]; simp
    rw [hset] at hcl
    have hcw : c = w := by
      rcases hcl with h | h
      · exact absurd (h ▸ hv) fun h' => region_subset hr hc (D.V_subset_U h')
      · exact h
    subst hcw
    obtain rfl := region_eq_of_mem hr' hr hw hc
    exact hsub
  have hAinj : Function.Injective A := by
    intro k j hkj
    have h₁ : k.1.1 = j.1.1 := honce _ (hsp k) _ (hsp j) (hspr k) (hspr j) (A k) (hA k) c hc hcV
      (hcapa k) (by rw [hkj]; exact hcapa j)
    have hkH : k.1.1 ∈ (radialUnion hrad).E := k.2.1
    have hb : k.1.2 = j.1.2 := by
      by_contra hne
      have hk₂ : γ k.1.1 (endOf k.1.2) = c := k.2.2
      have hj₂ : γ k.1.1 (endOf j.1.2) = c := by
        rw [h₁]
        exact j.2.2
      have hend : ∀ b : Bool, γ k.1.1 (endOf b) = c := fun b =>
        bool_cases hne (P := fun b => γ k.1.1 (endOf b) = c) hk₂ hj₂ b
      have hm : A k ∈ closure k.1.1 ∩ G₃.V := by rw [hcapa]; exact Or.inl rfl
      obtain ⟨b, hb⟩ := exists_end_eq hγ hkH (by rw [radialUnion_V]; exact hm.2) hm.1
      exact hAc k (by rw [← hb, hend])
    exact Subtype.ext (Prod.ext h₁ hb)
  refine ⟨halfEdges (radialUnion hrad) γ c, (finite_halfEdges _ _ _).to_subtype, next, A, hAinj,
    IsCorners.inj hcor, Subset.antisymm ?_ ?_, fun k => ⟨E' k, hE' k, ?_⟩, IsCorners.reach hcor⟩
  · rintro _ ⟨k, rfl⟩
    have hm : A k ∈ closure k.1.1 ∩ G₃.V := by rw [hcapa]; simp
    exact ⟨hA k, closure_mono (hspr k) hm.1⟩
  · rintro x ⟨hxV, hxr⟩
    obtain ⟨h, hh, hset⟩ := exists_spoke_at hrad hmax hT hE hr hc hcV hxV hxr
    have hhH : h ∈ (radialUnion hrad).E := by
      rw [radialUnion_E]
      exact Or.inr hh
    have hcl : c ∈ closure h ∩ G₃.V := by rw [hset]; simp
    obtain ⟨b, hb⟩ := exists_end_eq hγ hhH hcH hcl.1
    let k : halfEdges (radialUnion hrad) γ c := ⟨(h, b), hhH, hb⟩
    have hx : x ∈ closure k.1.1 ∩ G₃.V := by
      change x ∈ closure h ∩ G₃.V
      rw [hset]
      simp
    rw [hcapa] at hx
    refine ⟨k, ?_⟩
    rcases hx with hx | hx
    · exact hx.symm
    · exact absurd (hx ▸ hxV) fun h' => region_subset hr hc (D.V_subset_U h')
  · rw [hcap, hBnext]
theorem cycle_avoid {κ : Type} {next : κ → κ}
    (hreach : ∀ a b, Relation.ReflTransGen (fun x y => y = next x) a b) (b : κ)
    {Y : Set κ} (hne : Y.Nonempty) (hb : b ∉ Y)
    (hstep : ∀ a ∈ Y, next a ≠ b → next a ∈ Y)
    (hback : ∀ a, next a ∈ Y → a ≠ b → a ∈ Y) : ∀ j, j ≠ b → j ∈ Y := by
  obtain ⟨k, hk⟩ := hne
  by_cases hn : next b ∈ Y
  · intro j hj
    have key : ∀ i, Relation.ReflTransGen (fun x y => y = next x) b i → i ∈ Y ∨ i = b := by
      intro i h
      induction h with
      | refl => exact Or.inr rfl
      | tail _ hs ih =>
        subst hs
        rename_i a _
        rcases ih with h | h
        · by_cases hnb : next a = b
          · exact Or.inr hnb
          · exact Or.inl (hstep _ h hnb)
        · subst h
          exact Or.inl hn
    exact (key j (hreach b j)).resolve_right hj
  · have key : ∀ i, Relation.ReflTransGen (fun x y => y = next x) b i → i ∉ Y := by
      intro i h
      induction h with
      | refl => exact hb
      | tail _ hs ih =>
        subst hs
        rename_i a _
        by_cases hab : a = b
        · subst hab
          exact hn
        · exact fun hc => ih (hback a hc hab)
    exact absurd hk (key k (hreach b k))
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface GraphMinor.GM11
variable {S : Type} [TopologicalSpace S]
theorem preconnected_iff_connIn (D : Drawing S) (X : Set S) : (D.adj.induce X).Preconnected ↔ ConnIn D X := by
  constructor
  · intro h Y hY ⟨a, ha⟩ hc
    refine Subset.antisymm hY fun b hb => ?_
    obtain ⟨w⟩ := h ⟨a, hY ha⟩ ⟨b, hb⟩
    have key : ∀ {p q : X}, (D.adj.induce X).Walk p q → p.1 ∈ Y → q.1 ∈ Y := fun w => by
      induction w with
      | nil => exact id
      | cons hadj _ ih => exact fun hp => ih (hc _ hp _ (Subtype.coe_prop _) hadj)
    exact key w ha
  · intro h a b
    let Y : Set S := {y | ∃ hy : y ∈ X, (D.adj.induce X).Reachable a ⟨y, hy⟩}
    have hY : Y = X := h Y (fun y hy => hy.1) ⟨a.1, a.2, .refl _⟩ (fun p ⟨hpX, hr⟩ q hq hadj =>
      ⟨hq, hr.trans (SimpleGraph.Adj.reachable (G := D.adj.induce X) (u := ⟨p, hpX⟩) (v := ⟨q, hq⟩) hadj)⟩)
    have hb : b.1 ∈ Y := by
      rw [hY]
      exact b.2
    obtain ⟨_, hr⟩ := hb
    exact hr
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface GraphMinor.GM11
variable {T : Type} [TopologicalSpace T]
instance : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
noncomputable def seg (s t : unitInterval) : Path s t where
  toFun x := ⟨(1 - x.1) * s.1 + x.1 * t.1, by
    have h1 := x.2.1
    have h2 := x.2.2
    have h3 := s.2.1
    have h4 := s.2.2
    have h5 := t.2.1
    have h6 := t.2.2
    constructor <;> nlinarith [mul_nonneg h1 h5, mul_nonneg (sub_nonneg.mpr h2) h3, mul_nonneg h1 (sub_nonneg.mpr h6), mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr h4)]⟩
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp
theorem seg_mem {s t : unitInterval} (hst : s ≤ t) (x : unitInterval) : seg s t x ∈ Icc s t := by
  have h1 := x.2.1
  have h2 := x.2.2
  have hst' : s.1 ≤ t.1 := hst
  constructor
  · show s.1 ≤ (1 - x.1) * s.1 + x.1 * t.1
    nlinarith [mul_nonneg h1 (sub_nonneg.mpr hst')]
  · show (1 - x.1) * s.1 + x.1 * t.1 ≤ t.1
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr hst')]
noncomputable def subP (f : C(unitInterval, T)) (s t : unitInterval) : Path (f s) (f t) := (seg s t).map f.continuous
theorem subP_trans (f : C(unitInterval, T)) (s t u : unitInterval) : (subP f s u).Homotopic ((subP f s t).trans (subP f t u)) := by
  have h : (seg s u).Homotopic ((seg s t).trans (seg t u)) := SimplyConnectedSpace.paths_homotopic _ _
  have h2 := h.map f
  rw [Path.map_trans] at h2
  exact h2
theorem subP_mem (f : C(unitInterval, T)) {s t : unitInterval} (hst : s ≤ t) (x : unitInterval) : ∃ y ∈ Icc s t, subP f s t x = f y :=
  ⟨_, seg_mem hst x, rfl⟩
theorem homotopic_of_intervals (f : C(unitInterval, T)) (W : Set T) : ∀ (n : ℕ) (G : Finset (unitInterval × unitInterval)), G.card ≤ n → ∀ s t : unitInterval, s ≤ t → f s ∈ W → f t ∈ W →
    (∀ g ∈ G, s ≤ g.1 ∧ g.1 < g.2 ∧ g.2 ≤ t ∧ f g.1 ∈ W ∧ f g.2 ∈ W ∧ ∃ q : Path (f g.1) (f g.2), range q ⊆ W ∧ (subP f g.1 g.2).Homotopic q) →
    (∀ g ∈ G, ∀ g' ∈ G, g ≠ g' → g.2 ≤ g'.1 ∨ g'.2 ≤ g.1) →
    (∀ x ∈ Icc s t, (∀ g ∈ G, x ∉ Ioo g.1 g.2) → f x ∈ W) →
    ∃ q : Path (f s) (f t), range q ⊆ W ∧ (subP f s t).Homotopic q := by
  classical
  have hbase : ∀ s t : unitInterval, s ≤ t → (∀ x ∈ Icc s t, f x ∈ W) → ∃ q : Path (f s) (f t), range q ⊆ W ∧ (subP f s t).Homotopic q := fun s t hst h =>
    ⟨subP f s t, by
      rintro _ ⟨x, rfl⟩
      obtain ⟨y, hy, he⟩ := subP_mem f hst x
      rw [he]
      exact h y hy, Path.Homotopic.refl _⟩
  intro n
  induction n with
  | zero =>
    intro G hG s t hst _ _ _ _ hmid
    have hG' : G = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hG)
    exact hbase s t hst fun x hx => hmid x hx (by simp [hG'])
  | succ n ih =>
    intro G hG s t hst hs ht hg hdis hmid
    by_cases hne : G.Nonempty
    swap
    · exact hbase s t hst fun x hx => hmid x hx fun g hgG => absurd ⟨g, hgG⟩ hne
    obtain ⟨g, hgG⟩ := hne
    obtain ⟨h1, h2, h3, h4, h5, q, hq, hhq⟩ := hg g hgG
    have hsub₁ : (G.filter fun g' => g'.2 ≤ g.1) ⊂ G := by
      refine Finset.filter_ssubset.mpr ⟨g, hgG, not_le.mpr h2⟩
    have hsub₂ : (G.filter fun g' => g.2 ≤ g'.1) ⊂ G := by
      refine Finset.filter_ssubset.mpr ⟨g, hgG, not_le.mpr h2⟩
    have hc₁ := Finset.card_lt_card hsub₁
    have hc₂ := Finset.card_lt_card hsub₂
    obtain ⟨q₁, hq₁, hh₁⟩ := ih (G.filter fun g' => g'.2 ≤ g.1) (by omega) s g.1 h1 hs h4 (fun g' hg' => by
      obtain ⟨a1, a2, a3, a4⟩ := hg g' (Finset.mem_of_mem_filter _ hg')
      exact ⟨a1, a2, (Finset.mem_filter.mp hg').2, a4⟩) (fun a ha b hb => hdis a (Finset.mem_of_mem_filter _ ha) b (Finset.mem_of_mem_filter _ hb))
      (fun x hx hno => hmid x ⟨hx.1, hx.2.trans (h2.le.trans h3)⟩ fun g' hg' hin => by
        by_cases he : g' = g
        · subst he
          exact not_lt.mpr hx.2 hin.1
        · rcases hdis g' hg' g hgG he with h6 | h6
          · exact hno g' (Finset.mem_filter.mpr ⟨hg', h6⟩) hin
          · exact not_lt.mpr (hx.2.trans (h2.le.trans h6)) hin.1)
    obtain ⟨q₂, hq₂, hh₂⟩ := ih (G.filter fun g' => g.2 ≤ g'.1) (by omega) g.2 t h3 h5 ht (fun g' hg' => by
      obtain ⟨a1, a2, a3, a4⟩ := hg g' (Finset.mem_of_mem_filter _ hg')
      exact ⟨(Finset.mem_filter.mp hg').2, a2, a3, a4⟩) (fun a ha b hb => hdis a (Finset.mem_of_mem_filter _ ha) b (Finset.mem_of_mem_filter _ hb))
      (fun x hx hno => hmid x ⟨h1.trans (h2.le.trans hx.1), hx.2⟩ fun g' hg' hin => by
        by_cases he : g' = g
        · subst he
          exact not_lt.mpr hx.1 hin.2
        · rcases hdis g' hg' g hgG he with h6 | h6
          · exact not_lt.mpr (h6.trans (h2.le.trans hx.1)) hin.2
          · exact hno g' (Finset.mem_filter.mpr ⟨hg', h6⟩) hin)
    refine ⟨q₁.trans (q.trans q₂), ?_, ?_⟩
    · rw [Path.trans_range, Path.trans_range]
      exact union_subset hq₁ (union_subset hq hq₂)
    · exact (subP_trans f s g.1 t).trans ((hh₁.hcomp ((subP_trans f g.1 g.2 t).trans (hhq.hcomp hh₂))))
theorem exists_intervals {U K : Set unitInterval} (hU : IsOpen U) (hKc : IsClosed K) (hKU : K ⊆ U) (h0 : (0 : unitInterval) ∉ U) (h1 : (1 : unitInterval) ∉ U) :
    ∃ G : Finset (unitInterval × unitInterval), (∀ g ∈ G, g.1 < g.2 ∧ g.1 ∉ U ∧ g.2 ∉ U ∧ Ioo g.1 g.2 ⊆ U) ∧ (∀ g ∈ G, ∀ g' ∈ G, g ≠ g' → g.2 ≤ g'.1 ∨ g'.2 ≤ g.1) ∧
      ∀ x ∈ K, ∃ g ∈ G, x ∈ Ioo g.1 g.2 := by
  classical
  have hint : ∀ t ∈ U, ∃ a b : unitInterval, a < t ∧ t < b ∧ a ∉ U ∧ b ∉ U ∧ Ioo a b ⊆ U := fun t ht => by
    have hC : IsClosed (Uᶜ) := hU.isClosed_compl
    have hL : IsClosed (Uᶜ ∩ Iic t) := hC.inter isClosed_Iic
    have hR : IsClosed (Uᶜ ∩ Ici t) := hC.inter isClosed_Ici
    have ha := hL.csSup_mem ⟨0, h0, unitInterval.nonneg'⟩ (OrderTop.bddAbove _)
    have hb := hR.csInf_mem ⟨1, h1, unitInterval.le_one'⟩ (OrderBot.bddBelow _)
    refine ⟨sSup (Uᶜ ∩ Iic t), sInf (Uᶜ ∩ Ici t), lt_of_le_of_ne ha.2 fun h' => ha.1 (by rw [h']; exact ht), lt_of_le_of_ne hb.2 (fun h' => hb.1 (by rw [← h']; exact ht)), ha.1, hb.1, ?_⟩
    rintro x ⟨hx1, hx2⟩
    by_contra hxU
    rcases le_total x t with hxt | hxt
    · exact not_le.mpr hx1 (le_csSup (OrderTop.bddAbove _) ⟨hxU, hxt⟩)
    · exact not_le.mpr hx2 (csInf_le (OrderBot.bddBelow _) ⟨hxU, hxt⟩)
  choose! a b ha hb haU hbU hab using hint
  obtain ⟨S, hS, hf, hcov⟩ := hKc.isCompact.elim_finite_subcover_image (b := K) (c := fun t => Ioo (a t) (b t)) (fun t _ => isOpen_Ioo)
    fun t ht => mem_biUnion ht ⟨ha t (hKU ht), hb t (hKU ht)⟩
  have hmem : ∀ g ∈ hf.toFinset.image (fun t => (a t, b t)), g.1 < g.2 ∧ g.1 ∉ U ∧ g.2 ∉ U ∧ Ioo g.1 g.2 ⊆ U := fun g hg => by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hg
    have htU : t ∈ U := hKU (hS (hf.mem_toFinset.mp ht))
    exact ⟨(ha t htU).trans (hb t htU), haU t htU, hbU t htU, hab t htU⟩
  refine ⟨hf.toFinset.image (fun t => (a t, b t)), hmem, fun g hg g' hg' hne => ?_, fun x hx => ?_⟩
  · obtain ⟨g1, g2, g3, g4⟩ := hmem g hg
    obtain ⟨k1, k2, k3, k4⟩ := hmem g' hg'
    rcases lt_trichotomy g.1 g'.1 with h | h | h
    · left
      by_contra hc
      exact k2 (g4 ⟨h, not_le.mp hc⟩)
    · have h2 : g.2 = g'.2 := by
        rcases lt_trichotomy g.2 g'.2 with h3 | h3 | h3
        · exact absurd (k4 ⟨h ▸ g1, h3⟩) g3
        · exact h3
        · exact absurd (g4 ⟨h.symm ▸ k1, h3⟩) k3
      exact absurd (Prod.ext h h2) hne
    · right
      by_contra hc
      exact g2 (k4 ⟨h, not_le.mp hc⟩)
  · obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp (hcov hx)
    exact ⟨_, Finset.mem_image.mpr ⟨t, hf.mem_toFinset.mpr ht, rfl⟩, hxt⟩
theorem null_of_path_refl [T2Space T] {w : T} (P : Path w w) {γ : C(Circle, T)} (hγ : ∀ t, γ (arcParam 1 t) = P t) (h : P.Homotopic (Path.refl w)) :
    ClosedCurveIsNullHomotopicIn univ γ := by
  obtain ⟨H⟩ := h
  let F : C(unitInterval × unitInterval, T) := ⟨fun z => H (z.2, z.1), by fun_prop⟩
  have hends : ∀ t, F (0, t) = F (1, t) := by intro t; simp [F]
  refine ⟨w, mem_univ _, cylinderLift 1 F hends, fun _ => mem_univ _, ?_, ?_⟩
  · intro z
    obtain ⟨s, rfl⟩ := arcParam_surjective 1 z
    rw [cylinderLift_apply]
    change H (0, s) = γ (arcParam 1 s)
    rw [H.apply_zero, hγ]
    rfl
  · intro z
    obtain ⟨s, rfl⟩ := arcParam_surjective 1 z
    rw [cylinderLift_apply]
    change H (1, s) = w
    simp
theorem paths_homotopic_in_disc {Δ : Set T} (hΔ : IsClosedDisc Δ) {a b : T} (p q : Path a b) (hp : range p ⊆ Δ) (hq : range q ⊆ Δ) : p.Homotopic q := by
  obtain ⟨e⟩ := id hΔ
  have hc : ContractibleSpace ClosedUnitDisc := (convex_closedBall (0 : EuclideanPlane) 1).contractibleSpace ⟨0, by simp⟩
  have hc' : ContractibleSpace Δ := e.symm.contractibleSpace
  have ha : a ∈ Δ := hp ⟨0, by simp⟩
  have hb : b ∈ Δ := hp ⟨1, by simp⟩
  let p' : Path (⟨a, ha⟩ : Δ) ⟨b, hb⟩ := ⟨⟨fun t => ⟨p t, hp ⟨t, rfl⟩⟩, by fun_prop⟩, by simp, by simp⟩
  let q' : Path (⟨a, ha⟩ : Δ) ⟨b, hb⟩ := ⟨⟨fun t => ⟨q t, hq ⟨t, rfl⟩⟩, by fun_prop⟩, by simp, by simp⟩
  have h : p'.Homotopic q' := SimplyConnectedSpace.paths_homotopic _ _
  have h2 := h.map ⟨Subtype.val, continuous_subtype_val⟩
  have e1 : p'.map continuous_subtype_val = p := by
    ext t
    rfl
  have e2 : q'.map continuous_subtype_val = q := by
    ext t
    rfl
  have e3 := h2
  simp only [ContinuousMap.coe_mk] at e3
  rwa [e1, e2] at e3
theorem cast_refl_of_disc {Δ : Set T} (hΔ : IsClosedDisc Δ) {a b : T} (h : a = b) (p q : Path a b) (hq : range q ⊆ Δ) (hp : p.Homotopic q) :
    (p.cast rfl h).Homotopic (Path.refl a) := by
  subst h
  have hrefl : range (Path.refl a) ⊆ Δ := by
    rintro _ ⟨t, rfl⟩
    exact hq ⟨0, by simp⟩
  exact hp.trans (paths_homotopic_in_disc hΔ q (Path.refl a) hq hrefl)
theorem homotopic_of_trans_symm {a b : T} {p q : Path a b} (h : (p.trans q.symm).Homotopic (Path.refl a)) : p.Homotopic q := by
  have h1 : ((p.trans q.symm).trans q).Homotopic ((Path.refl a).trans q) := h.hcomp (Path.Homotopic.refl q)
  have h2 : ((p.trans q.symm).trans q).Homotopic p := by
    refine (Path.Homotopic.trans_assoc p q.symm q).trans ?_
    have h3 := Path.Homotopic.trans_symm q.symm
    rw [Path.symm_symm] at h3
    exact ((Path.Homotopic.refl p).hcomp h3).trans (Path.Homotopic.trans_refl p)
  exact h2.symm.trans (h1.trans (Path.Homotopic.refl_trans q))
theorem seg_injective {s t : unitInterval} (hst : s < t) : Function.Injective (seg s t) := fun x y h => by
  have h1 : (1 - x.1) * s.1 + x.1 * t.1 = (1 - y.1) * s.1 + y.1 * t.1 := congrArg Subtype.val h
  have h2 : (x.1 - y.1) * (t.1 - s.1) = 0 := by linarith
  have h3 : t.1 - s.1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hst)
  exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right h3))
theorem seg_zero_one (t : unitInterval) : seg 0 1 t = t := Subtype.ext (by
  show (1 - t.1) * (0 : ℝ) + t.1 * 1 = t.1
  ring)
variable [T2Space T]
theorem exists_reroute (hT : IsClosedSurface T) {D F : Set T} (hD : IsClosedDisc D) (hF : IsOArc F) (hnn : ¬ IsNullHomotopicOArc F) (hm : (F ∩ D).Nonempty) (P : T → T → Set T)
    (hP : ∀ a ∈ discBd D, ∀ b ∈ discBd D, P a b ⊆ D ∧ (a ≠ b → IsLineWithEnds (P a b) a b) ∧ (a = b → P a b = {a})) :
    ∃ C a b, IsOArc C ∧ ¬ IsNullHomotopicOArc C ∧ a ∈ F ∩ discBd D ∧ b ∈ F ∩ discBd D ∧ P a b ⊆ C ∧ C ⊆ (F \ D) ∪ P a b := by
  classical
  have hman : ∀ x : T, IsManifoldPoint x := fun x => (hT.2.2 x).isManifoldPoint
  by_contra hno
  push Not at hno
  obtain ⟨p₀, hp₀F, hp₀D⟩ := hm
  obtain ⟨φ₀⟩ := id hF
  let φ : Circle ≃ₜ F := (Homeomorph.mulLeft (φ₀.symm ⟨p₀, hp₀F⟩)).trans φ₀
  have hφ1 : (φ 1).1 = p₀ := by
    simp [φ]
  let f : C(unitInterval, T) := ⟨fun x => (φ (arcParam 1 x)).1, by fun_prop⟩
  have hf0 : f 0 = p₀ := by
    show (φ (arcParam 1 0)).1 = p₀
    rw [arcParam_zero, hφ1]
  have hf1 : f 1 = p₀ := by
    show (φ (arcParam 1 1)).1 = p₀
    rw [arcParam_one, hφ1]
  have hfinj : ∀ {s t}, f s = f t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := fun {s t} h =>
    arcParam_eq_iff 1 (φ.injective (Subtype.ext h))
  have hfF : ∀ t, f t ∈ F := fun t => (φ (arcParam 1 t)).2
  have hfr : ∀ x ∈ F, ∃ t, f t = x := fun x hx => by
    obtain ⟨t, ht⟩ := arcParam_surjective 1 (φ.symm ⟨x, hx⟩)
    exact ⟨t, by simp [f, ht]⟩
  have hDc := hD.isClosed
  have hint : ∀ x ∈ discBd D, IsInteriorPoint x := fun x _ => hT.2.2 x
  obtain ⟨Δ, hΔ, hsub, -⟩ := SurfaceFacts.exists_disc_around hman hD hint isOpen_univ (subset_univ _)
  have hI : IsOpen (Δ \ discBd Δ) := hΔ.isOpen_discInt hman
  obtain ⟨G, hG, hdis, hcov⟩ := exists_intervals (U := f ⁻¹' Dᶜ) (K := f ⁻¹' (Δ \ discBd Δ)ᶜ) (hDc.isOpen_compl.preimage f.continuous)
    (hI.isClosed_compl.preimage f.continuous) (fun t ht hD' => ht (hsub hD'))
    (by simpa [hf0] using hp₀D) (by simpa [hf1] using hp₀D)
  have hDint : IsOpen (D \ discBd D) := hD.isOpen_discInt hman
  have hbd : ∀ g ∈ G, f g.1 ∈ discBd D ∧ f g.2 ∈ discBd D := fun g hg => by
    obtain ⟨g1, g2, g3, g4⟩ := hG g hg
    have hcl : Icc g.1 g.2 ⊆ closure (Ioo g.1 g.2) := by rw [closure_Ioo (ne_of_lt g1)]
    have key : ∀ x ∈ Icc g.1 g.2, f x ∈ D → f x ∈ discBd D := fun x hx hxD => by
      by_contra hn
      obtain ⟨y, hy, hyI⟩ := mem_closure_iff.mp (hcl hx) (f ⁻¹' (D \ discBd D)) (hDint.preimage f.continuous) ⟨hxD, hn⟩
      exact g4 hyI hy.1
    exact ⟨key _ ⟨le_rfl, g1.le⟩ (not_not.mp g2), key _ ⟨g1.le, le_rfl⟩ (not_not.mp g3)⟩
  have hgood : ∀ g ∈ G, ∃ q : Path (f g.1) (f g.2), range q ⊆ Δ ∧ (subP f g.1 g.2).Homotopic q := fun g hg => by
    obtain ⟨g1, g2, g3, g4⟩ := hG g hg
    obtain ⟨hb1, hb2⟩ := hbd g hg
    have hg1D := not_not.mp g2
    have hg2D := not_not.mp g3
    obtain ⟨hPs, hPl, hPe⟩ := hP _ hb1 _ hb2
    by_cases hab : f g.1 = f g.2
    · exfalso
      obtain ⟨h1, h2⟩ : g.1 = 0 ∧ g.2 = 1 := by
        rcases hfinj hab with h | h | h
        · exact absurd h (ne_of_lt g1)
        · exact h
        · exact absurd (h.1 ▸ g1 : (1 : unitInterval) < g.2) (not_lt.mpr unitInterval.le_one')
      have hPa := hPe hab
      refine hno F _ _ hF hnn ⟨hfF _, hb1⟩ ⟨hfF _, hb2⟩ ?_ ?_
      · rw [hPa]
        exact singleton_subset_iff.mpr (hfF _)
      · intro x hx
        obtain ⟨t, rfl⟩ := hfr x hx
        by_cases ht : t ∈ Ioo g.1 g.2
        · exact .inl ⟨hfF t, g4 ht⟩
        · right
          rw [hPa]
          have h3 : t = 0 ∨ t = 1 := by
            by_contra hc
            push Not at hc
            exact ht ⟨h1 ▸ lt_of_le_of_ne unitInterval.nonneg' hc.1.symm, h2 ▸ lt_of_le_of_ne unitInterval.le_one' hc.2⟩
          rw [h1]
          rcases h3 with rfl | rfl
          · rfl
          · exact hf1.trans hf0.symm
    · have hL := hPl hab
      obtain ⟨c, hc, hr, c0, c1⟩ := hL.exists_arc
      let q : Path (f g.1) (f g.2) := ⟨⟨c, hc.1⟩, c0, c1⟩
      have hqr : range q = P (f g.1) (f g.2) := hr
      let e := subP f g.1 g.2
      have hei : Function.Injective e := fun x y hxy => by
        have hxy' : f (seg g.1 g.2 x) = f (seg g.1 g.2 y) := hxy
        apply seg_injective g1
        rcases hfinj hxy' with h | h | h
        · exact h
        · exfalso
          have h1 := seg_mem g1.le x
          have h2 := seg_mem g1.le y
          rw [h.1] at h1
          rw [h.2] at h2
          have e1 : g.1 = 0 := le_antisymm h1.1 unitInterval.nonneg'
          have e2 : g.2 = 1 := le_antisymm unitInterval.le_one' h2.2
          exact hab (by rw [e1, e2, hf0, hf1])
        · exfalso
          have h1 := seg_mem g1.le x
          have h2 := seg_mem g1.le y
          rw [h.2] at h2
          rw [h.1] at h1
          have e1 : g.1 = 0 := le_antisymm h2.1 unitInterval.nonneg'
          have e2 : g.2 = 1 := le_antisymm unitInterval.le_one' h1.2
          exact hab (by rw [e1, e2, hf0, hf1])
      have harc : IsArcMap e := ⟨e.continuous, hei⟩
      have hLe : IsLineWithEnds (range e) (f g.1) (f g.2) := by
        have h1 := harc.isLineWithEnds
        have h2 : e 0 = f g.1 := e.source
        have h3 : e 1 = f g.2 := e.target
        rwa [h2, h3] at h1
      have hmemA : ∀ x, ∀ y, e x = y → (y ∉ D ∧ y ∈ F) ∨ y = f g.1 ∨ y = f g.2 := fun x y h => by
        have h1 := seg_mem g1.le x
        have h2 : y = f (seg g.1 g.2 x) := h.symm
        rcases eq_or_lt_of_le h1.1 with h3 | h3
        · right; left
          rw [h2, ← h3]
        rcases eq_or_lt_of_le h1.2 with h4 | h4
        · right; right
          rw [h2, h4]
        · left
          exact h2 ▸ ⟨g4 ⟨h3, h4⟩, hfF _⟩
      have hend : ∀ {L : Set T} {u v : T}, IsLineWithEnds L u v → u ∈ L ∧ v ∈ L := by
        rintro L u v ⟨k, h0, h1⟩
        exact ⟨h0 ▸ (k 0).2, h1 ▸ (k 1).2⟩
      have hinter : range e ∩ P (f g.1) (f g.2) = {f g.1, f g.2} := by
        ext y
        constructor
        · rintro ⟨⟨x, hx⟩, hyP⟩
          rcases hmemA x y hx with h | h | h
          · exact absurd (hPs hyP) h.1
          · exact .inl h
          · exact .inr h
        · rintro (rfl | rfl)
          · exact ⟨(hend hLe).1, (hend hL).1⟩
          · exact ⟨(hend hLe).2, (hend hL).2⟩
      have hO := oArc_of_lines hLe hL hinter
      have hnull : IsNullHomotopicOArc (range e ∪ P (f g.1) (f g.2)) := by_contra fun hn => (hno (range e ∪ P (f g.1) (f g.2)) _ _ hO hn ⟨hfF _, hb1⟩ ⟨hfF _, hb2⟩ subset_union_right (by
        rintro y (⟨x, hx⟩ | hy)
        · rcases hmemA x y hx with h | h | h
          · exact .inl ⟨h.2, h.1⟩
          · exact .inr (h ▸ (hend hL).1)
          · exact .inr (h ▸ (hend hL).2)
        · exact .inr hy))
      let loop := e.trans q.symm
      let γ : C(Circle, T) := loopLift 1 loop.toContinuousMap (by simp)
      have hγ : ∀ t, γ (arcParam 1 t) = loop t := fun t => loopLift_apply 1 _ _ t
      have hrange : range γ = range e ∪ P (f g.1) (f g.2) := by
        have heq : range γ = range loop := by
          ext x
          constructor
          · rintro ⟨z, rfl⟩
            obtain ⟨s, rfl⟩ := arcParam_surjective 1 z
            exact ⟨s, (hγ s).symm⟩
          · rintro ⟨s, rfl⟩
            exact ⟨arcParam 1 s, hγ s⟩
        rw [heq, Path.trans_range, Path.symm_range, hqr]
      refine ⟨q, ?_, homotopic_of_trans_symm (path_refl_of_null loop hγ (null_of_param hnull γ hrange))⟩
      rw [hqr]
      exact fun y hy => (hsub (hPs hy)).1
  obtain ⟨q, hq, hh⟩ := homotopic_of_intervals f Δ G.card G le_rfl 0 1 unitInterval.nonneg' (by rw [hf0]; exact (hsub hp₀D).1)
    (by rw [hf1]; exact (hsub hp₀D).1) (fun g hg => by
      obtain ⟨g1, g2, g3, g4⟩ := hG g hg
      exact ⟨unitInterval.nonneg', g1, unitInterval.le_one', (hsub (not_not.mp g2)).1, (hsub (not_not.mp g3)).1, hgood g hg⟩) hdis
    (fun x _ hno' => by
      by_contra hx
      have hK : x ∈ f ⁻¹' (Δ \ discBd Δ)ᶜ := fun h' => hx h'.1
      obtain ⟨g, hg, hgx⟩ := hcov x hK
      exact hno' g hg hgx)
  have hcast := cast_refl_of_disc hΔ (hf0.trans hf1.symm) (subP f 0 1) q hq hh
  apply hnn
  refine ⟨φ, null_of_path_refl _ (fun t => ?_) hcast⟩
  change f t = f (seg 0 1 t)
  rw [seg_zero_one]
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface GM11
variable {S : Type} [TopologicalSpace S]
theorem region_props [T2Space S] [LocallyConnectedSpace S] (G : Drawing S) {r : Set S} (hr : r ∈ G.regions) :
    IsOpen r ∧ IsPreconnected r ∧ r.Nonempty ∧ Disjoint r G.U ∧ (∀ A : Set S, IsPreconnected A → Disjoint A G.U → (A ∩ r).Nonempty → A ⊆ r) ∧ closure r \ r ⊆ G.U := by
  obtain ⟨x, hx, rfl⟩ := id hr
  have hO : IsOpen G.Uᶜ := G.isClosed_U.isOpen_compl
  have hsub : connectedComponentIn G.Uᶜ x ⊆ G.Uᶜ := connectedComponentIn_subset _ _
  refine ⟨hO.connectedComponentIn, isPreconnected_connectedComponentIn, ⟨x, mem_connectedComponentIn hx⟩, Set.disjoint_left.mpr fun y hy hyU => hsub hy hyU, ?_, ?_⟩
  · rintro A hA hd ⟨y, hyA, hyr⟩
    rw [connectedComponentIn_eq hyr]
    exact hA.subset_connectedComponentIn hyA fun z hz hzU => Set.disjoint_left.mp hd hz hzU
  · rintro z ⟨hz, hzr⟩
    by_contra hzU
    have hopen : IsOpen (connectedComponentIn G.Uᶜ z) := hO.connectedComponentIn
    obtain ⟨w, hw₁, hw₂⟩ := mem_closure_iff.mp hz _ hopen (mem_connectedComponentIn hzU)
    exact hzr ((connectedComponentIn_eq hw₂).trans (connectedComponentIn_eq hw₁).symm ▸ mem_connectedComponentIn hzU)
variable [T2Space S]
theorem exists_nhds_edge (hT : IsClosedSurface S) (G : Drawing S) (hl : LoopFree G) {e r : Set S} (he : e ∈ G.E) (hr : r ∈ G.regions) {x : S} (hxe : x ∈ e) (hxr : x ∈ closure r) :
    ∃ O, IsOpen O ∧ x ∈ O ∧ e ∩ O ⊆ closure r := by
  classical
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hT
  have hman : ∀ x : S, IsManifoldPoint x := fun x => (hT.2.2 x).isManifoldPoint
  obtain ⟨hro, -, -, hrU, hrA, -⟩ := region_props G hr
  obtain ⟨p, q, hpq, hti, hlin⟩ := hl e he
  obtain ⟨a, ha, hrg, ha0, ha1⟩ := hlin.exists_arc
  have hcl : closure e = e ∪ tilde e := by
    rw [tilde]
    exact (union_diff_cancel subset_closure).symm
  have hxcl : x ∈ range a := hrg ▸ subset_closure hxe
  obtain ⟨t, rfl⟩ := hxcl
  have hee : Disjoint e (tilde e) := Set.disjoint_left.mpr fun y hy hy' => hy'.2 hy
  have hedV : Disjoint e G.V := Set.disjoint_left.mpr fun y hy hy' => (he.2.1 hy).2 hy'
  have hmid : ∀ s, a s ∈ e ∨ s = 0 ∨ s = 1 := fun s => by
    have h1 : a s ∈ closure e := hrg ▸ mem_range_self s
    rw [hcl] at h1
    rcases h1 with h1 | h1
    · exact .inl h1
    · rw [hti] at h1
      rcases h1 with h1 | h1
      · exact .inr (.inl (ha.2 (h1.trans ha0.symm)))
      · exact .inr (.inr (ha.2 (h1.trans ha1.symm)))
  have hptilde : p ∈ tilde e ∧ q ∈ tilde e := by rw [hti]; simp
  have h0e : a 0 ∉ e := by rw [ha0]; exact hptilde.1.2
  have h1e : a 1 ∉ e := by rw [ha1]; exact hptilde.2.2
  have ht0 : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun h => h0e (by
    have : t = 0 := Subtype.ext h.symm
    rwa [this] at hxe)
  have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => h1e (by
    have : t = 1 := Subtype.ext h
    rwa [this] at hxe)
  let t₁ : unitInterval := ⟨t / 2, by constructor <;> linarith⟩
  let t₂ : unitInterval := ⟨(1 + t) / 2, by constructor <;> linarith⟩
  have h1t : t₁ < t := by show (t : ℝ) / 2 < t; linarith
  have ht2 : t < t₂ := by show (t : ℝ) < (1 + t) / 2; linarith
  have h12 : t₁ < t₂ := h1t.trans ht2
  have hL : IsLineWithEnds (a '' Icc t₁ t₂) (a t₁) (a t₂) := by
    have h1 := (ha.sub (ne_of_lt h12)).isLineWithEnds
    rwa [range_subArc a h12.le, subArc_zero, subArc_one] at h1
  have hane : a t₁ ≠ a t₂ := fun h => (ne_of_lt h12) (ha.2 h)
  let Z : Set S := (G.V ∪ ⋃ f ∈ G.E \ {e}, closure f) ∪ (a '' Iic t₁ ∪ a '' Ici t₂)
  have hZ : IsClosed Z := by
    refine IsClosed.union (G.finite_V.isClosed.union ?_) ?_
    · exact (G.finite_edges.subset diff_subset).isClosed_biUnion fun _ _ => isClosed_closure
    · exact (isClosed_Iic.isCompact.image ha.1).isClosed.union (isClosed_Ici.isCompact.image ha.1).isClosed
  have hinner : ∀ s, 0 < s → s < 1 → a s ∈ e := fun s h0 h1 => by
    rcases hmid s with h | h | h
    · exact h
    · exact absurd h (ne_of_gt h0)
    · exact absurd h (ne_of_lt h1)
  have hLZ : a '' Icc t₁ t₂ ∩ Z ⊆ {a t₁, a t₂} := by
    rintro _ ⟨⟨s, hs, rfl⟩, hz⟩
    have ht₁ : (t₁ : ℝ) = t / 2 := rfl
    have ht₂ : (t₂ : ℝ) = (1 + t) / 2 := rfl
    have hs1' : (t₁ : ℝ) ≤ s := hs.1
    have hs2' : (s : ℝ) ≤ t₂ := hs.2
    have hs0 : 0 < s := by
      show (0 : ℝ) < s
      linarith
    have hs1 : s < 1 := by
      show (s : ℝ) < 1
      linarith
    have hse := hinner s hs0 hs1
    rcases hz with (hz | hz) | hz | hz
    · exact absurd hz (Set.disjoint_left.mp hedV hse)
    · obtain ⟨f, hf, hsf⟩ := mem_iUnion₂.mp hz
      exact absurd (edge_eq_of_mem G he hf.1 (subset_closure hse) hsf (Set.disjoint_left.mp hedV hse)) (fun h => hf.2 h.symm)
    · obtain ⟨w, hw, hwe⟩ := hz
      have := ha.2 hwe
      subst this
      exact .inl (congrArg a (le_antisymm hw hs.1 : w = t₁))
    · obtain ⟨w, hw, hwe⟩ := hz
      have := ha.2 hwe
      subst this
      exact .inr (congrArg a (le_antisymm hs.2 hw : w = t₂))
  obtain ⟨D, A, B, hD, hLD, hDZ, -, -, hbL, hDe, hAc, hBc, hAn, hBn, hAL, hBL, hLA, hLB, -⟩ := exists_edge_lens hT hL hane hZ hLZ
  have hUZ : G.U ⊆ Z ∪ a '' Icc t₁ t₂ := fun y hy => by
    by_cases hyV : y ∈ G.V
    · exact .inl (.inl (.inl hyV))
    obtain ⟨f, hf, hyf⟩ := exists_edge_of_mem G hy hyV
    by_cases hfe : f = e
    · subst hfe
      obtain ⟨s, rfl⟩ : y ∈ range a := hrg ▸ subset_closure hyf
      rcases le_total s t₁ with h | h
      · exact .inl (.inr (.inl ⟨s, h, rfl⟩))
      rcases le_total t₂ s with h' | h'
      · exact .inl (.inr (.inr ⟨s, h', rfl⟩))
      · exact .inr ⟨s, ⟨h, h'⟩, rfl⟩
    · exact .inl (.inl (.inr (mem_iUnion₂.mpr ⟨f, ⟨hf, hfe⟩, subset_closure hyf⟩)))
  have hsideU : ∀ {C : Set S}, C ⊆ D → Disjoint C (a '' Icc t₁ t₂) → Disjoint C G.U := fun {C} hC hdis => Set.disjoint_left.mpr fun y hy hyU => by
    rcases hUZ hyU with h | h
    · rcases hDZ ⟨hC hy, h⟩ with h' | h' <;> exact Set.disjoint_left.mp hdis hy (h' ▸ ⟨_, by first | exact ⟨le_rfl, h12.le⟩ | exact ⟨h12.le, le_rfl⟩, rfl⟩)
    · exact Set.disjoint_left.mp hdis hy h
  have hAsub : A ⊆ D := by rw [hDe]; exact fun y hy => .inl (.inl hy)
  have hBsub : B ⊆ D := by rw [hDe]; exact fun y hy => .inl (.inr hy)
  have hxL : a t ∈ a '' Icc t₁ t₂ := ⟨t, ⟨h1t.le, ht2.le⟩, rfl⟩
  have hxbd : a t ∉ discBd D := fun h => by
    rcases hbL ⟨h, hxL⟩ with h' | h'
    · exact (ne_of_gt h1t) (ha.2 h')
    · exact (ne_of_lt ht2) (ha.2 h')
  have hOopen : IsOpen (discInt D) := hD.isOpen_discInt hman
  have hLU : a '' Icc t₁ t₂ ⊆ G.U := by
    rintro _ ⟨s, -, rfl⟩
    have : closure e ⊆ G.U := G.closure_subset_U he
    exact this (hrg ▸ mem_range_self s)
  refine ⟨discInt D, hOopen, ⟨hLD hxL, hxbd⟩, ?_⟩
  have hmeet : (r ∩ discInt D).Nonempty := by
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.mp hxr _ hOopen ⟨hLD hxL, hxbd⟩
    exact ⟨y, hy2, hy1⟩
  obtain ⟨y, hyr, hyD⟩ := hmeet
  have hyL : y ∉ a '' Icc t₁ t₂ := fun h => Set.disjoint_left.mp hrU hyr (hLU h)
  have hyD' : y ∈ A ∪ B ∪ a '' Icc t₁ t₂ := hDe ▸ hyD.1
  have hLcl : a '' Icc t₁ t₂ ⊆ closure r := by
    rcases hyD' with (hyA | hyB) | h
    · exact hLA.trans (closure_mono (hrA A hAc (hsideU hAsub hAL) ⟨y, hyA, hyr⟩))
    · exact hLB.trans (closure_mono (hrA B hBc (hsideU hBsub hBL) ⟨y, hyB, hyr⟩))
    · exact absurd h hyL
  rintro w ⟨hwe, hwD⟩
  have hwU : w ∈ G.U := by
    have : closure e ⊆ G.U := G.closure_subset_U he
    exact this (subset_closure hwe)
  rcases hUZ hwU with h | h
  · rcases hDZ ⟨hwD.1, h⟩ with h' | h'
    · exact hLcl ⟨t₁, ⟨le_rfl, h12.le⟩, h'.symm⟩
    · exact hLcl ⟨t₂, ⟨h12.le, le_rfl⟩, h'.symm⟩
  · exact hLcl h
theorem edge_subset_closure (hT : IsClosedSurface S) (G : Drawing S) (hl : LoopFree G) {e r : Set S} (he : e ∈ G.E) (hr : r ∈ G.regions) (hne : (e ∩ closure r).Nonempty) : e ⊆ closure r := by
  classical
  choose! O hO hxO hsub using fun x (hx : x ∈ e ∩ closure r) => exists_nhds_edge hT G hl he hr hx.1 hx.2
  have hc : IsPreconnected e := he.2.2.1.isConnected.isPreconnected
  by_contra hn
  obtain ⟨y, hye, hyr⟩ := not_subset.mp hn
  let u : Set S := ⋃ x ∈ e ∩ closure r, O x
  have hu : IsOpen u := isOpen_biUnion fun x hx => hO x hx
  obtain ⟨x, hxe, hxr⟩ := hne
  obtain ⟨z, hze, hzu, hzr⟩ := hc u (closure r)ᶜ hu isClosed_closure.isOpen_compl
    (fun w hw => by
      by_cases h : w ∈ closure r
      · exact .inl (mem_iUnion₂.mpr ⟨w, ⟨hw, h⟩, hxO w ⟨hw, h⟩⟩)
      · exact .inr h)
    ⟨x, hxe, mem_iUnion₂.mpr ⟨x, ⟨hxe, hxr⟩, hxO x ⟨hxe, hxr⟩⟩⟩ ⟨y, hye, hyr⟩
  obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.mp hzu
  exact hzr (hsub w hw ⟨hze, hzw⟩)
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface GraphMinor.GM11
section Generic
variable {T : Type} [TopologicalSpace T]
theorem spoke_once [ConnectedSpace T] (hT : IsClosedSurface T) {D G₃ : Drawing T}
    (hrad : PreRad (PaintingOrDrawing.drawing D) G₃) {e₁ e₂ r : Set T} (he₁ : e₁ ∈ G₃.E)
    (he₂ : e₂ ∈ G₃.E) (hrD : r ∈ D.R) (h₁r : e₁ ⊆ r) (h₂r : e₂ ⊆ r) {v : T} (hv : v ∈ D.V) {w : T}
    (hw : w ∈ r) (hwG : w ∈ G₃.V) (h₁ : closure e₁ ∩ G₃.V = {v, w})
    (h₂ : closure e₂ ∩ G₃.V = {v, w})
    (hpinch : ∀ F : Set T, IsOArc F → v ∈ F → v ∈ closure (F \ {v}) → F \ {v} ⊆ r →
      ∃ Δ, IsClosedDisc Δ ∧ discBd Δ = F ∧ Δ ∩ D.U ⊆ {v}) : e₁ = e₂ := by
  by_contra hne
  have : T2Space T := hT.2.1
  have hman : ∀ x : T, IsManifoldPoint x := (Surface.IsClosedSurface.isSurface hT).2.2
  have hlc : LocallyConnectedSpace T := IsClosedSurface.locallyConnectedSpace hT
  have hdis : Disjoint r D.U := by
    refine disjoint_left.mpr fun x hx hxU ↦ region_subset hrD hx hxU
  have hvne : v ≠ w := fun h ↦ disjoint_left.mp hdis hw
    (D.V_subset_U (h ▸ hv))
  have hL₁ : IsLineWithEnds (closure e₁) (v) w := isLine_closure he₁ hvne h₁
  have hL₂ : IsLineWithEnds (closure e₂) (v) w := isLine_closure he₂ hvne h₂
  have hcl : ∀ {e}, e ∈ G₃.E → closure e ∩ G₃.V = {v, w} → closure e ⊆ e ∪ {v, w} := by
    intro e he hset x hx
    rcases closure_edge_subset he hx with h | h
    · exact Or.inl h
    · exact Or.inr (hset ▸ ⟨hx, h⟩)
  have hcap : closure e₁ ∩ closure e₂ ⊆ {v, w} := by
    rintro x ⟨hx₁, hx₂⟩
    rcases hcl he₁ h₁ hx₁ with h | h
    · rcases hcl he₂ h₂ hx₂ with h' | h'
      · exact absurd (arcComp_eq_of_mem he₁ he₂ h h') hne
      · exact h'
    · exact h
  have hO := isOArc_union hL₁ hL₂ hcap
  have hsubr : (closure e₁ ∪ closure e₂) \ {v} ⊆ r := by
    have hc : ∀ {e}, e ∈ G₃.E → e ⊆ r → closure e ∩ G₃.V = {v, w} →
        closure e \ {v} ⊆ r := by
      intro e he her hset x hx
      rcases hcl he hset hx.1 with h | h | h
      · exact her h
      · exact absurd h hx.2
      · exact h ▸ hw
    rintro x ⟨hx | hx, hxn⟩
    · exact hc he₁ h₁r h₁ ⟨hx, hxn⟩
    · exact hc he₂ h₂r h₂ ⟨hx, hxn⟩
  have hvm : v ∈ closure e₁ := by
    have : v ∈ closure e₁ ∩ G₃.V := by rw [h₁]; exact Or.inl rfl
    exact this.1
  have hclv : v ∈ closure ((closure e₁ ∪ closure e₂) \ {v}) := by
    have : e₁ ⊆ (closure e₁ ∪ closure e₂) \ {v} := fun x hx ↦
      ⟨Or.inl (subset_closure hx), fun h ↦ hdis.le_bot ⟨h₁r hx, D.V_subset_U (by
        rw [mem_singleton_iff.mp h]
        exact hv)⟩⟩
    exact closure_mono this hvm
  obtain ⟨Δ, hΔ, hbd, hΔU⟩ := hpinch _ hO (Or.inl hvm) hclv hsubr
  have hsubΔ : Δ ⊆ r ∪ {v} := by
    have hopen := hΔ.isOpen_discInt hman
    obtain ⟨x, hx⟩ := he₁.1
    have hxb : x ∈ discBd Δ := by rw [hbd]; exact Or.inl (subset_closure hx)
    have hxΔ : x ∈ closure (discInt Δ) := hΔ.subset_closure_discInt (Surface.discBd_subset _ hxb)
    obtain ⟨y, hyr, hyi⟩ := mem_closure_iff.mp hxΔ r (region_isOpen hrD) (h₁r hx)
    have hdI : Disjoint (discInt Δ) D.U := by
      refine disjoint_left.mpr fun z hz hzU ↦ ?_
      have hzv : z = v := hΔU ⟨hz.1, hzU⟩
      apply hz.2
      rw [hbd, hzv]
      exact Or.inl hvm
    have hIr := subset_region hrD hΔ.isPreconnected_discInt hdI hyi hyr
    intro z hz
    by_cases hzb : z ∈ discBd Δ
    · rw [hbd] at hzb
      by_cases hzv : z = v
      · exact Or.inr hzv
      · exact Or.inl (hsubr ⟨hzb, hzv⟩)
    · exact Or.inl (hIr ⟨hz, hzb⟩)
  refine hrad.2.2.2.2.2.2 e₁ he₁ e₂ he₂ hne (v) ?_ r hrD w ⟨hw, hwG⟩ h₁ h₂
    ⟨Δ, hΔ, hsubΔ, ?_⟩
  · exact hv
  · rw [← hbd, ← subBd_eq_frontier', IsClosedDisc.frontier_eq_discBd hT hΔ]
theorem exists_region_closure (hT : IsClosedSurface T) [ConnectedSpace T] (D : Drawing T) (x : T) :
    ∃ r ∈ D.R, x ∈ closure r := by
  have hlc : LocallyConnectedSpace T := IsClosedSurface.locallyConnectedSpace hT
  have : T2Space T := hT.2.1
  have hx : x ∈ closure (⋃ r ∈ D.R, r) := by
    rw [mem_closure_iff]
    intro O hO hxO
    obtain ⟨y, hyO, hyU⟩ := exists_notMem_U (Γ := D) hT hO ⟨x, hxO⟩
    obtain ⟨r, hr, hyr⟩ := exists_region_of_notMem hyU
    exact ⟨y, hyO, mem_biUnion hr hyr⟩
  rw [(finite_R hT D).closure_biUnion] at hx
  obtain ⟨r, hr, h⟩ := mem_iUnion₂.mp hx
  exact ⟨r, hr, h⟩
theorem regions_eq_R (D : Drawing T) : D.regions = D.R := by
  rw [Drawing.regions, Surface.Drawing.R, compl_eq_univ_sdiff]
theorem conn_of_regions (hT : IsClosedSurface T) [ConnectedSpace T] (D : Drawing T) (hl : LoopFree D)
    {X : Set T} (hX : X.Subsingleton)
    (hreg : ∀ r ∈ D.R, ∀ Y ⊆ D.V \ X, (∀ a ∈ Y, ∀ b ∈ D.V \ X, D.adj.Adj a b → b ∈ Y) →
      ∀ x ∈ Y, x ∈ closure r → ∀ y ∈ D.V \ X, y ∈ closure r → y ∈ Y) : ConnIn D (D.V \ X) := by
  classical
  have hlc : LocallyConnectedSpace T := IsClosedSurface.locallyConnectedSpace hT
  have : T2Space T := hT.2.1
  intro Y hY hne hc
  by_contra hn
  obtain ⟨w, hw, hwY⟩ : ∃ w ∈ D.V \ X, w ∉ Y := by
    by_contra h
    push Not at h
    exact hn (Subset.antisymm hY h)
  obtain ⟨y, hy⟩ := hne
  have hRfin := finite_R hT D
  let 𝓐 : Set (Set T) := {r | r ∈ D.R ∧ (Y ∩ closure r).Nonempty}
  let 𝓑 : Set (Set T) := {r | r ∈ D.R ∧ ¬ (Y ∩ closure r).Nonempty}
  let Z₁ : Set T := ⋃ r ∈ 𝓐, closure r
  let Z₂ : Set T := ⋃ r ∈ 𝓑, closure r
  have hZ₁ : IsClosed Z₁ := (hRfin.subset fun _ h ↦ h.1).isClosed_biUnion fun _ _ ↦ isClosed_closure
  have hZ₂ : IsClosed Z₂ := (hRfin.subset fun _ h ↦ h.1).isClosed_biUnion fun _ _ ↦ isClosed_closure
  have hcov : Xᶜ ⊆ Z₁ ∪ Z₂ := fun x _ ↦ by
    obtain ⟨r, hr, hxr⟩ := exists_region_closure hT D x
    by_cases h : (Y ∩ closure r).Nonempty
    · exact Or.inl (mem_biUnion (x := r) ⟨hr, h⟩ hxr)
    · exact Or.inr (mem_biUnion (x := r) ⟨hr, h⟩ hxr)
  have hne₁ : (Xᶜ ∩ Z₁).Nonempty := by
    obtain ⟨r, hr, hxr⟩ := exists_region_closure hT D y
    exact ⟨y, (hY hy).2, mem_biUnion (x := r) ⟨hr, y, hy, hxr⟩ hxr⟩
  have hne₂ : (Xᶜ ∩ Z₂).Nonempty := by
    obtain ⟨r, hr, hxr⟩ := exists_region_closure hT D w
    refine ⟨w, hw.2, mem_biUnion (x := r) ⟨hr, ?_⟩ hxr⟩
    rintro ⟨z, hzY, hzr⟩
    exact hwY (hreg r hr Y hY hc z hzY hzr w hw hxr)
  have hconn : IsPreconnected Xᶜ := by
    have hfin : X.Finite := hX.finite
    exact Surface.isPreconnected_compl_finite hT hfin
  obtain ⟨z, hzX, hz₁, hz₂⟩ := isPreconnected_closed_iff.mp hconn Z₁ Z₂ hZ₁ hZ₂ hcov hne₁ hne₂
  obtain ⟨r, ⟨hr, v, hvY, hvr⟩, hzr⟩ := mem_iUnion₂.mp hz₁
  obtain ⟨r', ⟨hr', hnr'⟩, hzr'⟩ := mem_iUnion₂.mp hz₂
  have hrg : r ∈ D.regions := by rw [regions_eq_R]; exact hr
  have hrg' : r' ∈ D.regions := by rw [regions_eq_R]; exact hr'
  have hvert : ∀ u ∈ D.V \ X, u ∈ closure r → u ∈ closure r' → False := fun u hu h₁ h₂ ↦
    hnr' ⟨u, hreg r hr Y hY hc v hvY hvr u hu h₁, h₂⟩
  have hneq : r ≠ r' := by
    rintro rfl
    exact hnr' ⟨v, hvY, hvr⟩
  have hzU : z ∈ D.U := by
    by_contra hzU
    obtain ⟨-, -, -, -, -, h₁⟩ := region_props D hrg
    obtain ⟨-, -, -, -, -, h₂⟩ := region_props D hrg'
    have hzr₁ : z ∈ r := by_contra fun h ↦ hzU (h₁ ⟨hzr, h⟩)
    obtain ⟨p, hpo, hpr⟩ := mem_closure_iff.mp hzr' r (region_props D hrg).1 hzr₁
    exact hneq (region_eq_of_mem hr hr' hpo hpr)
  by_cases hzV : z ∈ D.V
  · exact hvert z ⟨hzV, hzX⟩ hzr hzr'
  obtain ⟨e, he, hze⟩ := exists_edge_of_mem D hzU hzV
  have h₁ := edge_subset_closure hT D hl he hrg ⟨z, hze, hzr⟩
  have h₂ := edge_subset_closure hT D hl he hrg' ⟨z, hze, hzr'⟩
  obtain ⟨a, b, hab, -, -, hset⟩ := exists_end D hl he
  have hcl : ∀ {q}, e ⊆ closure q → closure e ⊆ closure q := fun h ↦ closure_minimal h isClosed_closure
  have ha : a ∈ closure e ∩ D.V := by rw [hset]; exact Or.inl rfl
  have hb : b ∈ closure e ∩ D.V := by rw [hset]; exact Or.inr rfl
  by_cases haX : a ∈ X
  · have hbX : b ∉ X := fun h ↦ hab (hX haX h)
    exact hvert b ⟨hb.2, hbX⟩ (hcl h₁ hb.1) (hcl h₂ hb.1)
  · exact hvert a ⟨ha.2, haX⟩ (hcl h₁ ha.1) (hcl h₂ ha.1)
end Generic
section Sk
variable {S Shat : Type} [TopologicalSpace S] [T2Space S] [TopologicalSpace Shat] [T2Space Shat]
  {cap : IsCappedSurface S Shat} {Γ : Painting S} {D G₃ : Drawing Shat}
theorem cell_facts (hS : IsSurface S) (hD : IsSkHat cap Γ D) {r c : Set Shat} {c₀ : Set S}
    (hr : r ∈ D.R) (hc₀ : c₀ ∈ Γ.E) (h3 : (tilde c₀).ncard = 3) (hc : c = cap.emb '' closure c₀)
    (hrs : r ⊆ c) : IsClosedDisc c ∧ r ⊆ discInt c ∧ c ∩ D.U ⊆ discBd c := by
  subst hc
  obtain ⟨hdisc, hT', -⟩ := Γ.isDisc_of_three hc₀ h3
  obtain ⟨hΔ, hbd⟩ := isClosedDisc_image hdisc cap.isEmbedding
  have hbdsk : discBd (closure c₀) ⊆ Γ.skU := fun x hx ↦
    Or.inr (mem_iUnion₂.2 ⟨c₀, ⟨hc₀, h3⟩, hx⟩)
  refine ⟨hΔ, fun x hx ↦ ⟨hrs hx, fun hb ↦ ?_⟩, ?_⟩
  · rw [hbd] at hb
    refine region_subset hr hx ?_
    rw [hD.hU]
    exact image_mono hbdsk hb
  · rintro _ ⟨⟨x, hx, rfl⟩, hxU⟩
    rw [hD.hU] at hxU
    obtain ⟨z, hz, hzx⟩ := hxU
    obtain rfl := cap.isEmbedding.injective hzx
    rw [hbd]
    refine mem_image_of_mem _ ?_
    by_contra hnb
    have hzc : z ∈ c₀ := by
      by_contra hn
      exact hnb (hT' ⟨hx, hn⟩)
    have hzV : z ∉ Γ.V := Γ.disjoint_V hc₀ hzc
    rcases hz with (hz | hz) | hz
    · exact hzV hz
    · obtain ⟨e, ⟨he, h2⟩, hze⟩ := mem_iUnion₂.mp hz
      have := arcComp_eq_of_mem he hc₀ hze hzc
      rw [this, h3] at h2
      omega
    · obtain ⟨e, ⟨he, h2⟩, hze⟩ := mem_iUnion₂.mp hz
      have hze' : z ∈ e := by
        by_contra hn
        exact hzV (Γ.tilde_subset_V he ⟨Surface.discBd_subset _ hze, hn⟩)
      have := arcComp_eq_of_mem he hc₀ hze' hzc
      exact hnb (this ▸ hze)
theorem sk_spoke_once [ConnectedSpace Shat] (hS : IsSurface S) (hD : IsSkHat cap Γ D)
    (h3 : Γ.IsInternallyThreeConnected) (hrad : PreRad (PaintingOrDrawing.drawing D) G₃)
    {r : Set Shat} (hr : r ∈ D.R) : ∀ e₁ ∈ G₃.E, ∀ e₂ ∈ G₃.E, e₁ ⊆ r → e₂ ⊆ r → ∀ v ∈ D.V, ∀ c ∈ r,
      c ∈ G₃.V → closure e₁ ∩ G₃.V = {v, c} → closure e₂ ∩ G₃.V = {v, c} → e₁ = e₂ := by
  intro e₁ he₁ e₂ he₂ h₁r h₂r v hv c hc hcV h₁ h₂
  have hT := cap.isClosedSurface
  refine spoke_once hT hrad he₁ he₂ hr h₁r h₂r hv hc hcV h₁ h₂ fun F hF hvF hcl hsub ↦ ?_
  rcases hD.region_cases hS hr with hh | ⟨c₀, hc₀, h3c, hrs⟩
  · rw [hD.hV] at hv
    obtain ⟨v₀, hv₀, rfl⟩ := hv
    exact pinch hS hD h3 hh hv₀ hF hvF hcl hsub
  · obtain ⟨hΔ, hint, hU⟩ := cell_facts hS hD hr hc₀ h3c rfl hrs
    have hrΔ : closure r ⊆ cap.emb '' closure c₀ := closure_minimal hrs hΔ.isClosed
    refine pinch_of_cell hT hΔ hF (fun x hx ↦ ?_) (fun x hx ↦ hint (hsub hx)) hU
    by_cases hxv : x = v
    · exact hrΔ (closure_mono hsub (hxv ▸ hcl))
    · exact (hint (hsub ⟨hx, hxv⟩)).1
theorem sk_region_part [ConnectedSpace Shat] (hS : IsSurface S) (hD : IsSkHat cap Γ D)
    (h3 : Γ.IsInternallyThreeConnected) (hrad : PreRad (PaintingOrDrawing.drawing D) G₃)
    (hmax : RadMax (PaintingOrDrawing.drawing D) G₃) {X : Set Shat} (hX : X.Subsingleton)
    {r : Set Shat} (hr : r ∈ D.R) {Y : Set Shat} (hY : Y ⊆ D.V \ X)
    (hc : ∀ a ∈ Y, ∀ b ∈ D.V \ X, D.adj.Adj a b → b ∈ Y) {x : Shat} (hx : x ∈ Y)
    (hxr : x ∈ closure r) {y : Shat} (hy : y ∈ D.V \ X) (hyr : y ∈ closure r) : y ∈ Y := by
  have hT := cap.isClosedSurface
  obtain ⟨κ, _, next, A, hA, -, hrange, hedge, hreach⟩ := exists_perimeter hT hrad hmax
    (hD.E_nonempty hS h3.1) (hD.no_loops hS) hr (sk_spoke_once hS hD h3 hrad hr)
  have hAV : ∀ k, A k ∈ D.V := fun k ↦ (hrange.subset ⟨k, rfl⟩).1
  obtain ⟨k, rfl⟩ : x ∈ range A := by
    rw [hrange]
    exact ⟨(hY hx).1, hxr⟩
  obtain ⟨j, rfl⟩ : y ∈ range A := by
    rw [hrange]
    exact ⟨hy.1, hyr⟩
  have hadj : ∀ a, A a ∉ X → A (next a) ∉ X → (A a ∈ Y ↔ A (next a) ∈ Y) := by
    intro a h₁ h₂
    by_cases he : A a = A (next a)
    · rw [← he]
    obtain ⟨e, heE, hset⟩ := hedge a
    have hm : ∀ {z}, z ∈ ({A a, A (next a)} : Set Shat) → z ∈ tilde e := fun {z} hz ↦ by
      rw [tilde_eq_inter_V D heE, hset]
      exact hz
    have hAd : D.adj.Adj (A a) (A (next a)) := ⟨he, hAV a, hAV _, e, heE, hm (Or.inl rfl), hm (Or.inr rfl)⟩
    exact ⟨fun h ↦ hc _ h _ ⟨hAV _, h₂⟩ hAd, fun h ↦ hc _ h _ ⟨hAV _, h₁⟩ hAd.symm⟩
  by_cases hb : ∃ b, A b ∈ X
  · obtain ⟨b, hbX⟩ := hb
    have hnb : ∀ a, a ≠ b → A a ∉ X := fun a hab h ↦ hab (hA (hX h hbX))
    refine cycle_avoid (Y := A ⁻¹' Y) hreach b ⟨k, hx⟩ (fun h ↦ (hY h).2 hbX) ?_ ?_ j ?_
    · intro a ha hn
      exact (hadj a (fun h ↦ (hY ha).2 h) (hnb _ hn)).mp ha
    · intro a ha hn
      exact (hadj a (hnb _ hn) (fun h ↦ (hY ha).2 h)).mpr ha
    · rintro rfl
      exact hy.2 hbX
  · push Not at hb
    have key : ∀ i, Relation.ReflTransGen (fun x y => y = next x) k i → A i ∈ Y := by
      intro i h
      induction h with
      | refl => exact hx
      | tail _ hs ih =>
        subst hs
        exact (hadj _ (hb _) (hb _)).mp ih
    exact key j (hreach k j)
theorem sk_isBlock [ConnectedSpace Shat] (hS : IsSurface S) (hD : IsSkHat cap Γ D)
    (h3 : Γ.IsInternallyThreeConnected) (hl : LoopFree D)
    (hrad : PreRad (PaintingOrDrawing.drawing D) G₃)
    (hmax : RadMax (PaintingOrDrawing.drawing D) G₃) : D.IsBlock := by
  have hT := cap.isClosedSurface
  have hconn : ∀ {X : Set Shat}, X.Subsingleton → ConnIn D (D.V \ X) := fun hX ↦
    conn_of_regions hT D hl hX fun r hr Y hY hc x hx hxr y hy hyr ↦
      sk_region_part hS hD h3 hrad hmax hX hr hY hc hx hxr hy hyr
  obtain ⟨e, he⟩ := hD.E_nonempty hS h3.1
  obtain ⟨a, b, -, -, -, hset⟩ := exists_end D hl he
  refine ⟨⟨a, (show a ∈ closure e ∩ D.V by rw [hset]; exact Or.inl rfl).2⟩, ?_, fun v _ ↦ ?_⟩
  · have := hconn (X := ∅) subsingleton_empty
    rw [diff_empty] at this
    exact (preconnected_iff_connIn D _).mpr this
  · exact (preconnected_iff_connIn D _).mpr (hconn subsingleton_singleton)
end Sk
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface GraphMinor.GM11 Metric
variable {T : Type} [TopologicalSpace T]
theorem exists_sector_nhd {Q W : Set T} (hQ : IsClosedDisc Q) {v : T} (hv : v ∈ discBd Q)
    (hW : IsOpen W) (hvW : v ∈ W) : ∃ O, IsOpen O ∧ v ∈ O ∧ O ⊆ W ∧
      ∀ a ∈ O ∩ discInt Q, ∀ b ∈ O ∩ discInt Q, ∃ p : Path a b, range p ⊆ O ∩ discInt Q := by
  obtain ⟨h, g, c⟩ := hQ.exists_isChart
  have hvQ : v ∈ Q := Surface.discBd_subset _ hv
  have hp : h v ∈ sphere (0 : ℂ) 1 := by
    rw [← c.bd]
    exact mem_image_of_mem _ hv
  have hpB : h v ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hp
  have hgp : g (h v) = v := c.gh hvQ
  obtain ⟨Y, hY, hYe⟩ := continuousOn_iff'.mp c.gc W hW
  have hpY : h v ∈ Y := by
    have : h v ∈ g ⁻¹' W ∩ closedBall 0 1 := ⟨by change g _ ∈ W; rwa [hgp], hpB⟩
    rw [hYe] at this
    exact this.1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hY _ hpY
  obtain ⟨O', hO', hOe⟩ := continuousOn_iff'.mp c.hc _ (isOpen_ball (x := h v) (ε := ε))
  have hvO' : v ∈ O' := by
    have : v ∈ h ⁻¹' ball (h v) ε ∩ Q := ⟨mem_ball_self hε, hvQ⟩
    rw [hOe] at this
    exact this.1
  let A : Set ℂ := ball (h v) ε ∩ ball 0 1
  have hAc : Convex ℝ A := (convex_ball _ _).inter (convex_ball _ _)
  have hAb : A ⊆ closedBall 0 1 := fun _ hx => ball_subset_closedBall hx.2
  have hin : ∀ a ∈ (O' ∩ W) ∩ discInt Q, h a ∈ A := by
    rintro a ⟨⟨haO, -⟩, haQ, hab⟩
    have h₁ : a ∈ h ⁻¹' ball (h v) ε ∩ Q := by
      rw [hOe]
      exact ⟨haO, haQ⟩
    refine ⟨h₁.1, ?_⟩
    have h₂ := c.hm haQ
    rw [mem_closedBall, ← not_lt] at h₂
    rw [mem_ball]
    refine lt_of_le_of_ne (not_lt.mp h₂) fun h₃ => hab ?_
    have h₄ : h a ∈ h '' discBd Q := by
      rw [c.bd]
      exact h₃
    obtain ⟨z, hz, hza⟩ := h₄
    have := congrArg g hza
    rw [c.gh (Surface.discBd_subset _ hz), c.gh haQ] at this
    exact this ▸ hz
  have hout : ∀ y ∈ A, g y ∈ (O' ∩ W) ∩ discInt Q := by
    intro y hy
    have hyb := hAb hy
    have hyQ := c.gm hyb
    have hhy : h (g y) = y := c.hg hyb
    refine ⟨⟨?_, ?_⟩, hyQ, fun hb => ?_⟩
    · have : g y ∈ h ⁻¹' ball (h v) ε ∩ Q := ⟨show h (g y) ∈ ball (h v) ε by rw [hhy]; exact hy.1, hyQ⟩
      rw [hOe] at this
      exact this.1
    · have : y ∈ g ⁻¹' W ∩ closedBall 0 1 := by
        rw [hYe]
        exact ⟨hball hy.1, hyb⟩
      exact this.1
    · have : h (g y) ∈ h '' discBd Q := mem_image_of_mem _ hb
      rw [c.bd, hhy] at this
      have h₁ := hy.2
      rw [mem_ball] at h₁
      rw [mem_sphere] at this
      exact h₁.ne this
  refine ⟨O' ∩ W, hO'.inter hW, ⟨hvO', hvW⟩, inter_subset_right, fun a ha b hb => ?_⟩
  have hja := hin a ha
  have hjb := hin b hb
  have hJ : JoinedIn A (h a) (h b) := (hAc.isPathConnected ⟨_, hja⟩).joinedIn _ hja _ hjb
  have hσ : ∀ t, hJ.somePath t ∈ closedBall (0 : ℂ) 1 := fun t => hAb (hJ.somePath_mem t)
  refine ⟨⟨⟨fun t => g (hJ.somePath t), c.gc.comp_continuous hJ.somePath.continuous hσ⟩, ?_, ?_⟩, ?_⟩
  · simpa using c.gh ha.2.1
  · simpa using c.gh hb.2.1
  · rintro _ ⟨t, rfl⟩
    exact hout _ (hJ.somePath_mem t)
theorem exists_time {f : unitInterval → T} (hf : Continuous f) {O : Set T} (hO : IsOpen O) (h0 : f 0 ∈ O) :
    ∃ t₀ : unitInterval, 0 < t₀ ∧ ∀ s ≤ t₀, f s ∈ O := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (hO.preimage hf) 0 h0
  have hpos : 0 < min 1 (ε / 2) := lt_min one_pos (by positivity)
  refine ⟨⟨min 1 (ε / 2), hpos.le, min_le_left _ _⟩, hpos, fun s hs => hb ?_⟩
  have hs' : s.1 ≤ ε / 2 := le_trans hs (min_le_right _ _)
  rw [mem_ball, Subtype.dist_eq]
  have h₁ := s.2.1
  change dist s.1 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h₁]
  linarith
theorem path_split_aux (f : C(unitInterval, T)) {u v : T} (h0 : f 0 = u) (h1 : f 1 = v) (t : unitInterval) :
    ∃ (g₁ : Path u (f t)) (g₂ : Path (f t) v), (⟨f, h0, h1⟩ : Path u v).Homotopic (g₁.trans g₂) ∧
      (∀ s, ∃ s' ≤ t, g₁ s = f s' ∧ (0 < s → 0 < t → 0 < s')) ∧
      (∀ s, ∃ s', t ≤ s' ∧ g₂ s = f s' ∧ (s < 1 → t < 1 → s' < 1)) := by
  subst h0 h1
  refine ⟨subP f 0 t, subP f t 1, ?_, fun s => ⟨seg 0 t s, ?_, rfl, ?_⟩, fun s => ⟨seg t 1 s, ?_, rfl, ?_⟩⟩
  · have e : (⟨f, rfl, rfl⟩ : Path (f 0) (f 1)) = subP f 0 1 := by
      ext x
      change f x = f (seg 0 1 x)
      congr 1
      ext
      simp [seg]
    rw [e]
    exact subP_trans f 0 t 1
  · change ((1 - s.1) * (0 : unitInterval).1 + s.1 * t.1) ≤ t.1
    have := s.2.2
    have := t.2.1
    simp only [Icc.coe_zero, mul_zero, zero_add]
    nlinarith
  · intro h₁ h₂
    change 0 < ((1 - s.1) * (0 : unitInterval).1 + s.1 * t.1)
    have h₁' : 0 < s.1 := h₁
    have h₂' : 0 < t.1 := h₂
    simp only [Icc.coe_zero, mul_zero, zero_add]
    positivity
  · change t.1 ≤ ((1 - s.1) * t.1 + s.1 * (1 : unitInterval).1)
    have := s.2.1
    have := t.2.2
    simp only [Icc.coe_one, mul_one]
    nlinarith
  · intro h₁ h₂
    change ((1 - s.1) * t.1 + s.1 * (1 : unitInterval).1) < 1
    have h₁' : s.1 < 1 := h₁
    have h₂' : t.1 < 1 := h₂
    simp only [Icc.coe_one, mul_one]
    nlinarith
theorem path_split {u v : T} (g : Path u v) (t : unitInterval) :
    ∃ (g₁ : Path u (g t)) (g₂ : Path (g t) v), g.Homotopic (g₁.trans g₂) ∧
      (∀ s, ∃ s' ≤ t, g₁ s = g s' ∧ (0 < s → 0 < t → 0 < s')) ∧
      (∀ s, ∃ s', t ≤ s' ∧ g₂ s = g s' ∧ (s < 1 → t < 1 → s' < 1)) :=
  path_split_aux g.toContinuousMap g.source g.target t
theorem trans_mem_of_pos {a b c : T} {p : Path a b} {q : Path b c} {ρ : Set T}
    (hp : ∀ t, 0 < t → p t ∈ ρ) (hq : ∀ t, q t ∈ ρ) : ∀ t, 0 < t → p.trans q t ∈ ρ := by
  intro t ht
  rw [Path.trans_apply]
  split_ifs with h
  · refine hp _ ?_
    have ht' : 0 < t.1 := ht
    change 0 < 2 * t.1
    positivity
  · exact hq _
theorem paths_homotopic_in_open {Λ : Set T} (hΛ : IsOpenDisc Λ) {a b : T} (p q : Path a b)
    (hp : range p ⊆ Λ) (hq : range q ⊆ Λ) : p.Homotopic q := by
  obtain ⟨-, ⟨e⟩⟩ := id hΛ
  have hc : ContractibleSpace OpenUnitDisc :=
    (convex_ball (0 : EuclideanPlane) 1).contractibleSpace ⟨0, by simp⟩
  have hc' : ContractibleSpace Λ := e.symm.contractibleSpace
  have ha : a ∈ Λ := hp ⟨0, by simp⟩
  have hb : b ∈ Λ := hp ⟨1, by simp⟩
  let p' : Path (⟨a, ha⟩ : Λ) ⟨b, hb⟩ := ⟨⟨fun t => ⟨p t, hp ⟨t, rfl⟩⟩, by fun_prop⟩, by simp, by simp⟩
  let q' : Path (⟨a, ha⟩ : Λ) ⟨b, hb⟩ := ⟨⟨fun t => ⟨q t, hq ⟨t, rfl⟩⟩, by fun_prop⟩, by simp, by simp⟩
  have h : p'.Homotopic q' := SimplyConnectedSpace.paths_homotopic _ _
  have h2 := h.map ⟨Subtype.val, continuous_subtype_val⟩
  have e1 : p'.map continuous_subtype_val = p := by
    ext t
    rfl
  have e2 : q'.map continuous_subtype_val = q := by
    ext t
    rfl
  have e3 := h2
  simp only [ContinuousMap.coe_mk] at e3
  rwa [e1, e2] at e3
theorem sector_homotopic (hT : IsClosedSurface T) [ConnectedSpace T] (D : Drawing T) {γ : Set T → unitInterval → T}
    (hγ : EdgePar D γ) {v : T} (hv : v ∈ D.V) (h2 : 2 ≤ Nat.card (halfEdges D γ v)) {ρ : Set T}
    (hρ : ρ ∈ D.R) (hρd : IsOpenDisc ρ)
    (hpinch : ∀ F : Set T, IsOArc F → v ∈ F → v ∈ closure (F \ {v}) → F \ {v} ⊆ ρ →
      ∃ Δ, IsClosedDisc Δ ∧ discBd Δ = F ∧ Δ ∩ D.U ⊆ {v}) {x : T} (α β : Path v x)
    (hα : ∀ t, 0 < t → α t ∈ ρ) (hβ : ∀ t, 0 < t → β t ∈ ρ) : α.Homotopic β := by
  classical
  have : T2Space T := hT.2.1
  obtain ⟨next, ρs, P, W, Q, τ, hsec, hcov, hPQ⟩ := exists_sectors' hT D hγ hv h2
  have hvρ : v ∈ closure ρ := by
    rw [_root_.mem_closure_iff]
    intro O hO hvO
    obtain ⟨t, ht, hs⟩ := exists_time α.continuous hO (by simpa using hvO)
    exact ⟨α t, hs t le_rfl, hα t ht⟩
  obtain ⟨k, hk⟩ := hsec.corners.all ρ hρ hvρ
  have huniq : ∀ j, ρs j = ρ → j = k := fun j hj =>
    (corner_unique hT hv hsec hcov hPQ (hk.symm.trans hj.symm) (fun F hF hvF hcl hsub =>
      hpinch F hF hvF hcl (hk ▸ hsub))).symm
  have hρU : Disjoint ρ D.U := disjoint_left.mpr fun y hy => region_subset hρ hy
  have hWρ : W ∩ ρ ⊆ P k := by
    rintro y ⟨hyW, hyρ⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov ⟨hyW, disjoint_left.mp hρU hyρ⟩)
    have hjρ : ρs j = ρ := region_eq_of_mem (hsec.corners.region j) hρ (hsec.sub j hj) hyρ
    rwa [huniq j hjρ] at hj
  obtain ⟨O, hO, hvO, hOW, hOp⟩ := exists_sector_nhd (hsec.disc k) (hsec.bd k) hsec.isOpen hsec.mem
  have hin : ∀ y ∈ O, y ∈ ρ → y ∈ O ∩ discInt (Q k) := fun y hyO hyρ =>
    ⟨hyO, hPQ k (hWρ ⟨hOW hyO, hyρ⟩), fun hb =>
      disjoint_left.mp hρU hyρ (hsec.bdU k ⟨hOW hyO, hb⟩)⟩
  have hsecρ : O ∩ discInt (Q k) ⊆ ρ := by
    rintro y ⟨hyO, hyQ⟩
    have := hsec.sub k (hsec.inside k ⟨⟨hOW hyO, hyQ.1⟩, hyQ.2⟩)
    rwa [← hk] at this
  obtain ⟨t₀, ht₀, hsα⟩ := exists_time α.continuous hO (by simpa using hvO)
  obtain ⟨t₁, ht₁, hsβ⟩ := exists_time β.continuous hO (by simpa using hvO)
  obtain ⟨α₁, α₂, hα₀, hα₁, hα₂⟩ := path_split α t₀
  obtain ⟨β₁, β₂, hβ₀, hβ₁, hβ₂⟩ := path_split β t₁
  obtain ⟨δ, hδ⟩ := hOp _ (hin _ (hsα t₀ le_rfl) (hα _ ht₀)) _ (hin _ (hsβ t₁ le_rfl) (hβ _ ht₁))
  have hvQ : v ∈ Q k := Surface.discBd_subset _ (hsec.bd k)
  have hrng : ∀ {y : unitInterval → T} {t : unitInterval}, y 0 = v → (∀ s ≤ t, y s ∈ O) → (∀ s, 0 < s → y s ∈ ρ) →
      ∀ s ≤ t, y s ∈ Q k := by
    intro y t h0 hO' hρ' s hs
    by_cases h : s = 0
    · rwa [h, h0]
    · exact (hin _ (hO' s hs) (hρ' s (unitInterval.pos_iff_ne_zero.mpr h))).2.1
  have h₁ : (α₁.trans δ).Homotopic β₁ := by
    refine paths_homotopic_in_disc (hsec.disc k) _ _ ?_ ?_
    · rw [Path.trans_range]
      refine union_subset ?_ (fun y hy => (hδ hy).2.1)
      rintro _ ⟨s, rfl⟩
      obtain ⟨s', hs', he, -⟩ := hα₁ s
      rw [he]
      exact hrng α.source hsα hα s' hs'
    · rintro _ ⟨s, rfl⟩
      obtain ⟨s', hs', he, -⟩ := hβ₁ s
      rw [he]
      exact hrng β.source hsβ hβ s' hs'
  have h₂ : α₂.Homotopic (δ.trans β₂) := by
    refine paths_homotopic_in_open hρd _ _ ?_ ?_
    · rintro _ ⟨s, rfl⟩
      obtain ⟨s', hs', he, -⟩ := hα₂ s
      rw [he]
      exact hα _ (lt_of_lt_of_le ht₀ hs')
    · rw [Path.trans_range]
      refine union_subset (fun y hy => hsecρ (hδ hy)) ?_
      rintro _ ⟨s, rfl⟩
      obtain ⟨s', hs', he, -⟩ := hβ₂ s
      rw [he]
      exact hβ _ (lt_of_lt_of_le ht₁ hs')
  exact hα₀.trans (((Path.Homotopic.refl α₁).hcomp h₂).trans
    ((Path.Homotopic.trans_assoc α₁ δ β₂).symm.trans ((h₁.hcomp (Path.Homotopic.refl β₂)).trans hβ₀.symm)))
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface GraphMinor.GM11
variable {T : Type} [TopologicalSpace T]
theorem paths_homotopic_of_contractible {Λ : Set T} (hc : ContractibleSpace Λ) {a b : T} (p q : Path a b)
    (hp : range p ⊆ Λ) (hq : range q ⊆ Λ) : p.Homotopic q := by
  have ha : a ∈ Λ := hp ⟨0, by simp⟩
  have hb : b ∈ Λ := hp ⟨1, by simp⟩
  let p' : Path (⟨a, ha⟩ : Λ) ⟨b, hb⟩ := ⟨⟨fun t => ⟨p t, hp ⟨t, rfl⟩⟩, by fun_prop⟩, by simp, by simp⟩
  let q' : Path (⟨a, ha⟩ : Λ) ⟨b, hb⟩ := ⟨⟨fun t => ⟨q t, hq ⟨t, rfl⟩⟩, by fun_prop⟩, by simp, by simp⟩
  have h : p'.Homotopic q' := SimplyConnectedSpace.paths_homotopic _ _
  have h2 := h.map ⟨Subtype.val, continuous_subtype_val⟩
  have e1 : p'.map continuous_subtype_val = p := by
    ext t
    rfl
  have e2 : q'.map continuous_subtype_val = q := by
    ext t
    rfl
  have e3 := h2
  simp only [ContinuousMap.coe_mk] at e3
  rwa [e1, e2] at e3
theorem paths_homotopic_in_line {L : Set T} {u v : T} (hL : IsLineWithEnds L u v) {a b : T}
    (p q : Path a b) (hp : range p ⊆ L) (hq : range q ⊆ L) : p.Homotopic q := by
  obtain ⟨f, -, -⟩ := hL
  have hc : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  exact paths_homotopic_of_contractible f.symm.contractibleSpace p q hp hq
variable [T2Space T]
theorem exists_walk_step {G : Drawing T} (hl : LoopFree G) {a b : G.V}
    (h : (G.adj.induce G.V).Adj a b) : ∃ e ∈ G.E, ∃ p : Path a.1 b.1, tilde e = {a.1, b.1} ∧
      IsLineWithEnds (closure e) a b ∧ range p = closure e ∧ Function.Injective p := by
  have h' : G.adj.Adj a.1 b.1 := h
  obtain ⟨hne, -, -, e, he, h1, h2⟩ := h'
  obtain ⟨u, v, huv, hti, hL⟩ := hl e he
  have hti' : tilde e = {a.1, b.1} := by
    rw [hti] at h1 h2 ⊢
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1, mem_singleton_iff.mp h2]
    · rw [mem_singleton_iff.mp h1, h2, pair_comm]
    · exact absurd ((mem_singleton_iff.mp h1).trans (mem_singleton_iff.mp h2).symm) hne
  have hLe : IsLineWithEnds (closure e) a b := by
    rw [hti] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1, mem_singleton_iff.mp h2]; exact hL
    · rw [mem_singleton_iff.mp h1, h2]; exact GraphMinor.GM11.IsLineWithEnds.symm hL
    · exact absurd ((mem_singleton_iff.mp h1).trans (mem_singleton_iff.mp h2).symm) hne
  obtain ⟨f, h0, h1'⟩ := id hLe
  refine ⟨e, he, ⟨⟨fun t => (f t).1, by fun_prop⟩, h0, h1'⟩, hti', hLe, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact (f t).2
    · intro hx
      exact ⟨f.symm ⟨x, hx⟩, by simp⟩
  · intro s t hst
    exact f.injective (Subtype.ext hst)
noncomputable def stepE {G : Drawing T} (hl : LoopFree G) {a b : G.V}
    (h : (G.adj.induce G.V).Adj a b) : Set T := (exists_walk_step hl h).choose
noncomputable def stepP {G : Drawing T} (hl : LoopFree G) {a b : G.V}
    (h : (G.adj.induce G.V).Adj a b) : Path a.1 b.1 := (exists_walk_step hl h).choose_spec.2.choose
theorem stepE_mem {G : Drawing T} (hl : LoopFree G) {a b : G.V} (h : (G.adj.induce G.V).Adj a b) :
    stepE hl h ∈ G.E := (exists_walk_step hl h).choose_spec.1
theorem stepE_tilde {G : Drawing T} (hl : LoopFree G) {a b : G.V} (h : (G.adj.induce G.V).Adj a b) :
    tilde (stepE hl h) = {a.1, b.1} := (exists_walk_step hl h).choose_spec.2.choose_spec.1
theorem stepE_line {G : Drawing T} (hl : LoopFree G) {a b : G.V} (h : (G.adj.induce G.V).Adj a b) :
    IsLineWithEnds (closure (stepE hl h)) a b := (exists_walk_step hl h).choose_spec.2.choose_spec.2.1
theorem stepP_range {G : Drawing T} (hl : LoopFree G) {a b : G.V} (h : (G.adj.induce G.V).Adj a b) :
    range (stepP hl h) = closure (stepE hl h) := (exists_walk_step hl h).choose_spec.2.choose_spec.2.2.1
theorem stepP_injective {G : Drawing T} (hl : LoopFree G) {a b : G.V}
    (h : (G.adj.induce G.V).Adj a b) : Function.Injective (stepP hl h) :=
  (exists_walk_step hl h).choose_spec.2.choose_spec.2.2.2
noncomputable def walkP {G : Drawing T} (hl : LoopFree G) :
    ∀ {a b : G.V}, (G.adj.induce G.V).Walk a b → Path a.1 b.1
  | _, _, .nil => Path.refl _
  | _, _, .cons h p => (stepP hl h).trans (walkP hl p)
noncomputable def walkU {G : Drawing T} (hl : LoopFree G) :
    ∀ {a b : G.V}, (G.adj.induce G.V).Walk a b → Set T
  | a, _, .nil => {a.1}
  | _, _, .cons h p => closure (stepE hl h) ∪ walkU hl p
noncomputable def walkE {G : Drawing T} (hl : LoopFree G) :
    ∀ {a b : G.V}, (G.adj.induce G.V).Walk a b → Set (Set T)
  | _, _, .nil => ∅
  | _, _, .cons h p => insert (stepE hl h) (walkE hl p)
variable {G : Drawing T} (hl : LoopFree G)
theorem walkE_ncard {a b : G.V} (p : (G.adj.induce G.V).Walk a b) :
    (walkE hl p).Finite ∧ (walkE hl p).ncard ≤ p.length := by
  induction p with
  | nil => simp [walkE]
  | cons h p ih =>
    refine ⟨ih.1.insert _, ?_⟩
    have := ncard_insert_le (stepE hl h) (walkE hl p)
    simp only [walkE, SimpleGraph.Walk.length_cons]
    omega
theorem walkP_range {a b : G.V} (p : (G.adj.induce G.V).Walk a b) :
    range (walkP hl p) ⊆ walkU hl p := by
  induction p with
  | nil =>
    rintro _ ⟨t, rfl⟩
    rfl
  | cons h p ih =>
    simp only [walkP, walkU]
    rw [Path.trans_range, stepP_range]
    exact union_subset_union_right _ ih
theorem walkU_inter_V {a b : G.V} (p : (G.adj.induce G.V).Walk a b) {x : T} (hx : x ∈ walkU hl p)
    (hxV : x ∈ G.V) : (⟨x, hxV⟩ : G.V) ∈ p.support := by
  induction p with
  | nil =>
    have : x = _ := hx
    subst this
    simp
  | @cons a c b h p ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons]
    rcases hx with hx | hx
    · have hxt : x ∈ tilde (stepE hl h) := by
        rw [tilde_eq_inter_V G (stepE_mem hl h)]
        exact ⟨hx, hxV⟩
      rw [stepE_tilde] at hxt
      rcases hxt with hxt | hxt
      · exact .inl (Subtype.ext hxt)
      · have hc : x = c.1 := hxt
        refine .inr ?_
        have hm : c ∈ p.support := p.start_mem_support
        have : (⟨x, hxV⟩ : G.V) = c := Subtype.ext hc
        rwa [this]
    · exact .inr (ih hx)
theorem walkU_edge {a b : G.V} (p : (G.adj.induce G.V).Walk a b) {x : T} (hx : x ∈ walkU hl p)
    (hxV : x ∉ G.V) : ∃ f ∈ walkE hl p, f ∈ G.E ∧ closure f ⊆ walkU hl p ∧ x ∈ closure f := by
  induction p with
  | nil =>
    have : x = _ := hx
    subst this
    exact absurd (Subtype.property _) hxV
  | @cons a c b h p ih =>
    rcases hx with hx | hx
    · exact ⟨_, .inl rfl, stepE_mem hl h, subset_union_left, hx⟩
    · obtain ⟨f, hf, hfE, hsub, hxf⟩ := ih hx
      exact ⟨f, .inr hf, hfE, hsub.trans subset_union_right, hxf⟩
theorem walkU_subset_U {a b : G.V} (p : (G.adj.induce G.V).Walk a b) : walkU hl p ⊆ G.U := by
  induction p with
  | nil =>
    rintro _ rfl
    exact G.V_subset_U (Subtype.property _)
  | cons h p ih =>
    exact union_subset (G.closure_subset_U (stepE_mem hl h)) ih
theorem walkU_line {a b : G.V} (p : (G.adj.induce G.V).Walk a b) :
    p.IsPath → a ≠ b → IsLineWithEnds (walkU hl p) a b := by
  induction p with
  | nil => exact fun _ h => absurd rfl h
  | @cons a c b h p ih =>
    intro hp hab
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    have hLe := stepE_line hl h
    by_cases hcb : c = b
    · subst hcb
      have hp0 : p = .nil := by
        cases p with
        | nil => rfl
        | cons h' q =>
          have := hp.1
          simp [SimpleGraph.Walk.cons_isPath_iff] at this
      subst hp0
      have hsub : walkU hl (.cons h .nil : (G.adj.induce G.V).Walk a c) = closure (stepE hl h) := by
        apply Subset.antisymm
        · refine union_subset subset_rfl ?_
          rintro _ rfl
          exact hLe.right_mem
        · exact subset_union_left
      rw [hsub]
      exact hLe
    · have hL := ih hp.1 hcb
      have hcap : closure (stepE hl h) ∩ walkU hl p = {c.1} := by
        apply Subset.antisymm
        · rintro x ⟨hxe, hxq⟩
          by_cases hxV : x ∈ G.V
          · have hxt : x ∈ tilde (stepE hl h) := by
              rw [tilde_eq_inter_V G (stepE_mem hl h)]
              exact ⟨hxe, hxV⟩
            rw [stepE_tilde] at hxt
            rcases hxt with hxt | hxt
            · subst hxt
              exact absurd (walkU_inter_V hl p hxq hxV) hp.2
            · exact hxt
          · obtain ⟨f, -, hfE, hsub, hxf⟩ := walkU_edge hl p hxq hxV
            have hef := edge_eq_of_mem G (stepE_mem hl h) hfE hxe hxf hxV
            have ha : a.1 ∈ walkU hl p := hsub (hef ▸ hLe.left_mem)
            exact absurd (walkU_inter_V hl p ha a.2) hp.2
        · rintro _ rfl
          exact ⟨hLe.right_mem, hL.left_mem⟩
      exact IsLineWithEnds.union hLe hL hcap
theorem walkP_append {a b c : G.V} (p : (G.adj.induce G.V).Walk a b)
    (q : (G.adj.induce G.V).Walk b c) :
    (walkP hl (p.append q)).Homotopic ((walkP hl p).trans (walkP hl q)) := by
  induction p with
  | nil =>
    exact (Path.Homotopic.refl_trans _).symm
  | cons h p ih =>
    simp only [SimpleGraph.Walk.cons_append, walkP]
    exact ((Path.Homotopic.refl _).hcomp (ih q)).trans (Path.Homotopic.trans_assoc _ _ _).symm
open Classical in
theorem walkP_bypass {L : ℕ}
    (hnull : ∀ (a : G.V) (w : (G.adj.induce G.V).Walk a a), w.length < L →
      (walkP hl w).Homotopic (Path.refl _)) {a b : G.V} (p : (G.adj.induce G.V).Walk a b)
    (hp : p.length < L) : (walkP hl p).Homotopic (walkP hl p.bypass) := by
  induction p with
  | nil => exact Path.Homotopic.refl _
  | @cons a c b h q ih =>
    have hq : q.length < L := by
      rw [SimpleGraph.Walk.length_cons] at hp
      omega
    have ih' := ih hq
    simp only [SimpleGraph.Walk.bypass]
    split_ifs with hs
    · set r := q.bypass with hr
      have hspec : (r.takeUntil a hs).append (r.dropUntil a hs) = r := r.take_spec hs
      have hlen : (r.takeUntil a hs).length ≤ r.length := r.length_takeUntil_le_length hs
      have hr' : r.length ≤ q.length := SimpleGraph.Walk.length_bypass_le_length q
      have hclosed := hnull a (.cons h (r.takeUntil a hs)) (by
        rw [SimpleGraph.Walk.length_cons]
        rw [SimpleGraph.Walk.length_cons] at hp
        omega)
      simp only [walkP] at hclosed
      have h₁ : (walkP hl r).Homotopic
          ((walkP hl (r.takeUntil a hs)).trans (walkP hl (r.dropUntil a hs))) := by
        have := walkP_append hl (r.takeUntil a hs) (r.dropUntil a hs)
        rwa [hspec] at this
      simp only [walkP]
      refine ((Path.Homotopic.refl _).hcomp (ih'.trans h₁)).trans
        ((Path.Homotopic.trans_assoc _ _ _).symm.trans ?_)
      exact (hclosed.hcomp (Path.Homotopic.refl _)).trans (Path.Homotopic.refl_trans _)
    · simp only [walkP]
      exact (Path.Homotopic.refl _).hcomp ih'
theorem loop_refl_of_null {F : Set T} (hF : IsNullHomotopicOArc F) {w : T} (P : Path w w)
    (hr : range P = F) : P.Homotopic (Path.refl w) := by
  have h : P.toContinuousMap 0 = P.toContinuousMap 1 := by simp
  have hγ : ∀ t, loopLift 1 P.toContinuousMap h (arcParam 1 t) = P t := fun t => by simp
  refine path_refl_of_null P hγ (null_of_param hF _ ?_)
  apply Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    obtain ⟨t, rfl⟩ := arcParam_surjective 1 z
    rw [hγ, ← hr]
    exact mem_range_self t
  · rw [← hr]
    rintro _ ⟨t, rfl⟩
    exact ⟨arcParam 1 t, hγ t⟩
open Classical in
theorem exists_circuit_of_walk [ConnectedSpace T] {n : ℕ} {a : G.V}
    (w : (G.adj.induce G.V).Walk a a) (hlen : w.length ≤ n)
    (hnn : ¬ (walkP hl w).Homotopic (Path.refl _)) :
    ∃ C : Drawing T, C.IsCircuitOf G ∧ ¬ IsNullHomotopicOArc C.U ∧ C.E.ncard ≤ n := by
  have hex : ∃ L, ∃ (a : G.V) (w : (G.adj.induce G.V).Walk a a), w.length = L ∧
      ¬ (walkP hl w).Homotopic (Path.refl _) := ⟨_, a, w, rfl, hnn⟩
  have hLn : Nat.find hex ≤ n := (Nat.find_min' hex ⟨a, w, rfl, hnn⟩).trans hlen
  obtain ⟨a₀, w', hw', hnn'⟩ := Nat.find_spec hex
  set L := Nat.find hex with hLdef
  have hnull : ∀ (b : G.V) (w : (G.adj.induce G.V).Walk b b), w.length < L →
      (walkP hl w).Homotopic (Path.refl _) := by
    intro b w hl'
    by_contra hc
    exact Nat.find_min hex hl' ⟨b, w, rfl, hc⟩
  clear hnn hlen w
  cases w' with
  | nil => exact absurd (Path.Homotopic.refl _) hnn'
  | @cons _ y _ h q =>
    have hqL : q.length < L := by
      rw [← hw', SimpleGraph.Walk.length_cons]
      omega
    have hay : a₀ ≠ y := h.ne
    let r := q.bypass
    have hrp : r.IsPath := q.bypass_isPath
    have hrl : r.length ≤ q.length := SimpleGraph.Walk.length_bypass_le_length q
    have hrq := walkP_bypass hl hnull q hqL
    have hstep : ¬ ((stepP hl h).trans (walkP hl r)).Homotopic (Path.refl _) := fun hc => hnn'
      (((Path.Homotopic.refl _).hcomp hrq).trans hc)
    have hLe := stepE_line hl h
    have hL₂ : IsLineWithEnds (walkU hl r) y a₀ := walkU_line hl r hrp hay.symm
    have heE := stepE_mem hl h
    have hcap : closure (stepE hl h) ∩ walkU hl r ⊆ {a₀.1, y.1} := by
      rintro x ⟨hxe, hxq⟩
      by_cases hxV : x ∈ G.V
      · rw [← stepE_tilde hl h, tilde_eq_inter_V G heE]
        exact ⟨hxe, hxV⟩
      exfalso
      obtain ⟨f, -, hfE, hsub, hxf⟩ := walkU_edge hl r hxq hxV
      have hef := edge_eq_of_mem G heE hfE hxe hxf hxV
      have hsub' : closure (stepE hl h) ⊆ walkU hl r := hef ▸ hsub
      refine hstep (paths_homotopic_in_line hL₂ _ _ ?_ ?_)
      · rw [Path.trans_range, stepP_range]
        exact union_subset hsub' (walkP_range hl r)
      · rintro _ ⟨t, rfl⟩
        exact hL₂.right_mem
    let F : Set T := closure (stepE hl h) ∪ walkU hl r
    have hO : IsOArc F := isOArc_union hLe (GraphMinor.GM11.IsLineWithEnds.symm hL₂) hcap
    have hFU : F ⊆ G.U := union_subset (G.closure_subset_U heE) (walkU_subset_U hl r)
    obtain ⟨f₂, f₀, f₁⟩ := id hL₂
    let q₂ : Path y.1 a₀.1 := ⟨⟨fun t => (f₂ t).1, by fun_prop⟩, f₀, f₁⟩
    have hq₂ : range q₂ = walkU hl r := by
      ext x
      constructor
      · rintro ⟨t, rfl⟩
        exact (f₂ t).2
      · intro hx
        exact ⟨f₂.symm ⟨x, hx⟩, by simp [q₂]⟩
    have hnF : ¬ IsNullHomotopicOArc F := by
      intro hn
      have h₁ := loop_refl_of_null hn ((stepP hl h).trans q₂) (by
        rw [Path.trans_range, stepP_range, hq₂])
      refine hstep (((Path.Homotopic.refl _).hcomp ?_).trans h₁)
      exact paths_homotopic_in_line hL₂ _ _ (walkP_range hl r) hq₂.subset
    obtain ⟨C, hC, hsub, hCU⟩ := exists_circuit_of_oArc hO hFU
    refine ⟨C, ⟨hsub, hC⟩, by rwa [hCU], ?_⟩
    have hEs : C.E ⊆ insert (stepE hl h) (walkE hl r) := by
      intro f hf
      have hfG := hsub.2 hf
      obtain ⟨x, hx⟩ := hfG.1
      have hxC := (hf.2.1 hx).1
      have hxV := (hfG.2.1 hx).2
      rw [hCU] at hxC
      rcases hxC with hxC | hxC
      · exact .inl (edge_eq_of_mem G hfG heE (subset_closure hx) hxC hxV)
      · obtain ⟨f', hf', hfE, -, hxf⟩ := walkU_edge hl r hxC hxV
        rw [edge_eq_of_mem G hfG hfE (subset_closure hx) hxf hxV]
        exact .inr hf'
    obtain ⟨hfin, hcard⟩ := walkE_ncard hl r
    have h₁ := ncard_le_ncard hEs (hfin.insert _)
    have h₂ := ncard_insert_le (stepE hl h) (walkE hl r)
    omega
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface GraphMinor.GM11
variable {S Shat : Type} [TopologicalSpace S] [T2Space S] [TopologicalSpace Shat] [T2Space Shat]
  {cap : IsCappedSurface S Shat} {Γ : Painting S} {D : Drawing Shat}
theorem sk_region_disc [ConnectedSpace Shat] (hS : IsSurface S) (hD : IsSkHat cap Γ D)
    (h3 : Γ.IsInternallyThreeConnected) {r : Set Shat} (hr : r ∈ D.R) : IsOpenDisc r := by
  have hT := cap.isClosedSurface
  have hman : ∀ x : Shat, IsManifoldPoint x := (Surface.IsClosedSurface.isSurface hT).2.2
  rcases hD.region_cases hS hr with hh | ⟨c₀, hc₀, h3c, hrs⟩
  · exact h3.hatRegions_isOpenDisc hS cap r hh
  · obtain ⟨hΔ, hint, hU⟩ := cell_facts hS hD hr hc₀ h3c rfl hrs
    have hdis : Disjoint (discInt (cap.emb '' closure c₀)) D.U :=
      disjoint_left.mpr fun x hx hxU => hx.2 (hU ⟨hx.1, hxU⟩)
    obtain ⟨y, hy⟩ := region_nonempty hr
    have hsub := subset_region hr hΔ.isPreconnected_discInt hdis (hint hy) hy
    rw [Subset.antisymm hint hsub]
    exact isOpenDisc_discInt hman hΔ
theorem sk_pinch (hS : IsSurface S) (hD : IsSkHat cap Γ D) (h3 : Γ.IsInternallyThreeConnected)
    {r : Set Shat} (hr : r ∈ D.R) {v : Shat} (hv : v ∈ D.V) :
    ∀ F : Set Shat, IsOArc F → v ∈ F → v ∈ closure (F \ {v}) → F \ {v} ⊆ r →
      ∃ Δ, IsClosedDisc Δ ∧ discBd Δ = F ∧ Δ ∩ D.U ⊆ {v} := by
  intro F hF hvF hcl hsub
  have hT := cap.isClosedSurface
  rcases hD.region_cases hS hr with hh | ⟨c₀, hc₀, h3c, hrs⟩
  · rw [hD.hV] at hv
    obtain ⟨v₀, hv₀, rfl⟩ := hv
    exact pinch hS hD h3 hh hv₀ hF hvF hcl hsub
  · obtain ⟨hΔ, hint, hU⟩ := cell_facts hS hD hr hc₀ h3c rfl hrs
    have hrΔ : closure r ⊆ cap.emb '' closure c₀ := closure_minimal hrs hΔ.isClosed
    refine pinch_of_cell hT hΔ hF (fun x hx ↦ ?_) (fun x hx ↦ hint (hsub hx)) hU
    by_cases hxv : x = v
    · exact hrΔ (closure_mono hsub (hxv ▸ hcl))
    · exact (hint (hsub ⟨hx, hxv⟩)).1
theorem rad_loopFree (rad : RadialDrawing cap Γ) : LoopFree rad.G := by
  intro e he
  obtain ⟨v, hv, w, hw, hset⟩ := rad.edge_ends he
  have hne : cap.emb v ≠ w := fun h => hw.2 (h ▸ mem_image_of_mem _ hv)
  exact ⟨_, _, hne, by rw [tilde_eq_inter_V rad.G he, hset], isLine_closure he hne hset⟩
theorem cancel_mid {X : Type} [TopologicalSpace X] {x y z w : X} (a : Path x y) (l : Path y z) (b : Path y w) :
    ((a.trans l).trans (b.symm.trans l).symm).Homotopic (a.trans b) := by
  rw [Path.trans_symm, Path.symm_symm]
  have h₁ := Path.Homotopic.trans_assoc a l (l.symm.trans b)
  have h₂ := (Path.Homotopic.trans_assoc l l.symm b).symm
  have h₃ := ((Path.Homotopic.trans_symm l).hcomp (Path.Homotopic.refl b)).trans
    (Path.Homotopic.refl_trans b)
  exact h₁.trans ((Path.Homotopic.refl a).hcomp (h₂.trans h₃))
theorem start_mem_closure {X : Type} [TopologicalSpace X] {u v : X} (g : Path u v) {r : Set X}
    (hg : ∀ t : unitInterval, 0 < t → t < 1 → g t ∈ r) : u ∈ closure r := by
  rw [_root_.mem_closure_iff]
  intro O hO huO
  obtain ⟨t, ht, hs⟩ := exists_time g.continuous hO (by simpa using huO)
  have h₀ : (0 : ℝ) < min t.1 (1 / 2) := lt_min ht (by norm_num)
  let s : unitInterval := ⟨min t.1 (1 / 2), h₀.le, (min_le_right _ _).trans (by norm_num)⟩
  have hs₁ : s ≤ t := (show min t.1 (1 / 2) ≤ t.1 from min_le_left _ _)
  have hs₂ : s < 1 := by
    change min t.1 (1 / 2) < 1
    exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  exact ⟨g s, hs s hs₁, hg s h₀ hs₂⟩
theorem symm_mem {X : Type} [TopologicalSpace X] {u v : X} (g : Path u v) {r : Set X}
    (hg : ∀ t : unitInterval, 0 < t → t < 1 → g t ∈ r) : ∀ t : unitInterval, 0 < t → t < 1 → g.symm t ∈ r := by
  intro t h₀ h₁
  rw [Path.symm_apply]
  refine hg _ ?_ ?_
  · rw [unitInterval.pos_iff_ne_zero, Ne, unitInterval.symm_eq_zero]
    exact h₁.ne
  · rw [unitInterval.lt_one_iff_ne_one, Ne, unitInterval.symm_eq_one]
    exact h₀.ne'
noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
theorem half_pos : 0 < half := by
  change (0 : ℝ) < 1 / 2
  norm_num
theorem half_lt : half < 1 := by
  change (1 / 2 : ℝ) < 1
  norm_num
section Walks
variable (rad : RadialDrawing cap Γ)
theorem step_mem' {a b : rad.G.V} (h : (rad.G.adj.induce rad.G.V).Adj a b) {x c : Shat}
    (hc : c ∈ rad.Rstar) (hset : ({a.1, b.1} : Set Shat) = {x, c}) (t : unitInterval)
    (ht : stepP (rad_loopFree rad) h t ≠ x) : stepP (rad_loopFree rad) h t ∈ rad.regionOf c := by
  have hl := rad_loopFree rad
  have hE := stepE_mem hl h
  have hset' : closure (stepE hl h) ∩ rad.G.V = {x, c} := by
    rw [← tilde_eq_inter_V rad.G hE, stepE_tilde, hset]
  have hsub := rad.edge_subset_region hE hc hset'
  have hy : stepP hl h t ∈ closure (stepE hl h) := by
    rw [← stepP_range]
    exact mem_range_self t
  by_cases hyV : stepP hl h t ∈ rad.G.V
  · have hy' : stepP hl h t ∈ closure (stepE hl h) ∩ rad.G.V := ⟨hy, hyV⟩
    rw [hset'] at hy'
    rcases hy' with hy' | hy'
    · exact absurd hy' ht
    · rw [show stepP hl h t = c from hy']
      exact mem_connectedComponentIn (connectedComponentIn_subset _ _ (rad.regionOf_mem hc).2)
  · exact hsub ((closure_edge_subset hE hy).resolve_right hyV)
theorem step_mem {a b : rad.G.V} (h : (rad.G.adj.induce rad.G.V).Adj a b) (hb : b.1 ∈ rad.Rstar) :
    ∀ t : unitInterval, 0 < t → stepP (rad_loopFree rad) h t ∈ rad.regionOf b.1 := fun t ht =>
  step_mem' rad h hb rfl t fun he =>
    ht.ne' (stepP_injective (rad_loopFree rad) h (he.trans (stepP (rad_loopFree rad) h).source.symm))
theorem step_symm_mem {a b : rad.G.V} (h : (rad.G.adj.induce rad.G.V).Adj a b) (ha : a.1 ∈ rad.Rstar) :
    ∀ t : unitInterval, 0 < t → (stepP (rad_loopFree rad) h).symm t ∈ rad.regionOf a.1 := fun t ht => by
  change stepP (rad_loopFree rad) h (unitInterval.symm t) ∈ _
  refine step_mem' rad h ha (pair_comm _ _) _ fun he => ht.ne' ?_
  have := stepP_injective (rad_loopFree rad) h (he.trans (stepP (rad_loopFree rad) h).target.symm)
  exact unitInterval.symm_eq_one.mp this
theorem exists_hub {r : Set Shat} (hr : r ∈ Γ.hatRegions cap) :
    ∃ c ∈ rad.Rstar, rad.regionOf c = r ∧ c ∈ r := by
  obtain ⟨c, ⟨hcr, hcV⟩, -⟩ := rad.isPreRadial.2.2.1 r hr
  obtain ⟨y, hy, rfl⟩ := hr
  have hc : c ∉ Γ.hatV cap := fun h => (connectedComponentIn_subset _ _ hcr)
    (image_mono Γ.V_subset h)
  exact ⟨c, ⟨hcV, hc⟩, (connectedComponentIn_eq hcr).symm, hcr⟩
variable [ConnectedSpace Shat] (hS : IsSurface S) (hD : IsSkHat cap Γ D)
  (h3 : Γ.IsInternallyThreeConnected) {γ : Set Shat → unitInterval → Shat} (hγ : EdgePar D γ)
  (hval : ∀ v ∈ D.V, 2 ≤ Nat.card (halfEdges D γ v))
include hS hD h3 hγ hval
theorem segment_loop {ρ : Set Shat} (hρ : ρ ∈ D.R) {u : Shat} (hu : u ∈ D.V) (g : Path u u)
    (hg : ∀ t : unitInterval, 0 < t → t < 1 → g t ∈ ρ) : g.Homotopic (Path.refl u) := by
  obtain ⟨g₁, g₂, hg₀, hg₁, hg₂⟩ := path_split g half
  have h₁ : g₁.Homotopic g₂.symm := by
    refine sector_homotopic cap.isClosedSurface D hγ hu (hval u hu) hρ (sk_region_disc hS hD h3 hρ)
      (sk_pinch hS hD h3 hρ hu) g₁ g₂.symm (fun t ht => ?_) (fun t ht => ?_)
    · obtain ⟨s, hs, he, hp⟩ := hg₁ t
      rw [he]
      exact hg s (hp ht half_pos) (lt_of_le_of_lt hs half_lt)
    · obtain ⟨s, hs, he, hp⟩ := hg₂ (unitInterval.symm t)
      change g₂ (unitInterval.symm t) ∈ ρ
      rw [he]
      refine hg s (lt_of_lt_of_le half_pos hs) (hp ?_ half_lt)
      rw [unitInterval.lt_one_iff_ne_one, Ne, unitInterval.symm_eq_one]
      exact ht.ne'
  exact hg₀.trans ((h₁.hcomp (Path.Homotopic.refl g₂)).trans (Path.Homotopic.symm_trans g₂))
theorem segment_hat {r : Set Shat} (hr : r ∈ Γ.hatRegions cap) {u v : Shat} (huV : u ∈ D.V)
    (hvV : v ∈ D.V) (huG : u ∈ rad.G.V) (hvG : v ∈ rad.G.V) (g : Path u v)
    (hg : ∀ t : unitInterval, 0 < t → t < 1 → g t ∈ r) :
    ∃ w : (rad.G.adj.induce rad.G.V).Walk ⟨u, huG⟩ ⟨v, hvG⟩, w.length ≤ 2 ∧
      g.Homotopic (walkP (rad_loopFree rad) w) := by
  have hl := rad_loopFree rad
  have hrD := hD.hatRegion_mem_R hS hr
  have hρd := sk_region_disc hS hD h3 hrD
  have h2 := h3.hatRegions_isOpenDisc hS cap
  obtain ⟨c, hcR, hcr, hc⟩ := exists_hub rad hr
  have huc : ∀ {x : Shat}, x ∈ D.V → x ≠ c := fun hx he =>
    region_subset hrD hc (he ▸ D.V_subset_U hx)
  have hspoke : ∀ {x : Shat} (hx : x ∈ D.V), x ∈ closure r → ∃ e ∈ rad.G.E, closure e ∩ rad.G.V = {x, c} := by
    intro x hx hxr
    rw [hD.hV] at hx
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    exact rad.exists_spoke hS h2 h3.1 hcR hx₀ (by rwa [hcr])
  have hadj : ∀ {x : Shat} (hx : x ∈ D.V) (hxG : x ∈ rad.G.V), x ∈ closure r →
      (rad.G.adj.induce rad.G.V).Adj ⟨x, hxG⟩ ⟨c, hcR.1⟩ := by
    intro x hx hxG hxr
    obtain ⟨e, he, hset⟩ := hspoke hx hxr
    have ht : tilde e = {x, c} := by rw [tilde_eq_inter_V rad.G he, hset]
    exact ⟨huc hx, hxG, hcR.1, e, he, by rw [ht]; exact .inl rfl, by rw [ht]; exact .inr rfl⟩
  have h₁ := hadj huV huG (start_mem_closure g hg)
  have h₂ := (hadj hvV hvG (start_mem_closure g.symm (symm_mem g hg))).symm
  obtain ⟨g₁, g₂, hg₀, hg₁, hg₂⟩ := path_split g half
  have hp : g half ∈ r := hg _ half_pos half_lt
  have hJ : JoinedIn r c (g half) := hρd.isPathConnected.joinedIn _ hc _ hp
  have hlam : ∀ t, hJ.somePath t ∈ r := hJ.somePath_mem
  have hs₁ : ∀ t : unitInterval, 0 < t → stepP hl h₁ t ∈ r := by
    rw [← hcr]
    exact step_mem rad h₁ hcR
  have hs₂ : ∀ t : unitInterval, 0 < t → (stepP hl h₂).symm t ∈ r := by
    rw [← hcr]
    exact step_symm_mem rad h₂ hcR
  have hh₁ : g₁.Homotopic ((stepP hl h₁).trans hJ.somePath) := by
    refine sector_homotopic cap.isClosedSurface D hγ huV (hval u huV) hrD hρd
      (sk_pinch hS hD h3 hrD huV) g₁ _ (fun t ht => ?_) (trans_mem_of_pos hs₁ hlam)
    obtain ⟨s, hs, he, hp⟩ := hg₁ t
    rw [he]
    exact hg s (hp ht half_pos) (lt_of_le_of_lt hs half_lt)
  have hh₂ : g₂.symm.Homotopic ((stepP hl h₂).symm.trans hJ.somePath) := by
    refine sector_homotopic cap.isClosedSurface D hγ hvV (hval v hvV) hrD hρd
      (sk_pinch hS hD h3 hrD hvV) g₂.symm _ (fun t ht => ?_) (trans_mem_of_pos hs₂ hlam)
    obtain ⟨s, hs, he, hp⟩ := hg₂ (unitInterval.symm t)
    change g₂ (unitInterval.symm t) ∈ r
    rw [he]
    refine hg s (lt_of_lt_of_le half_pos hs) (hp ?_ half_lt)
    rw [unitInterval.lt_one_iff_ne_one, Ne, unitInterval.symm_eq_one]
    exact ht.ne'
  refine ⟨.cons h₁ (.cons h₂ .nil), by simp, ?_⟩
  have hh₂' := hh₂.symm₂
  rw [Path.symm_symm] at hh₂'
  simp only [walkP]
  refine hg₀.trans (((hh₁.hcomp hh₂').trans (cancel_mid _ _ _)).trans ?_)
  exact (Path.Homotopic.refl _).hcomp (Path.Homotopic.trans_refl _).symm
omit hγ hval in
theorem segment_cell {ρ : Set Shat} (hρ : ρ ∈ D.R) {c₀ : Set S} (hc₀ : c₀ ∈ Γ.E)
    (h3c : (tilde c₀).ncard = 3) (hrs : ρ ⊆ cap.emb '' closure c₀) {u v : Shat} (huV : u ∈ D.V)
    (hvV : v ∈ D.V) (huv : u ≠ v) (g : Path u v) (hg : ∀ t : unitInterval, 0 < t → t < 1 → g t ∈ ρ) :
    ∃ r ∈ Γ.hatRegions cap, ∃ g' : Path u v, g.Homotopic g' ∧ ∀ t : unitInterval, 0 < t → t < 1 → g' t ∈ r := by
  classical
  have hT := cap.isClosedSurface
  have hman : ∀ x : Shat, IsManifoldPoint x := (Surface.IsClosedSurface.isSurface hT).2.2
  have hinj := cap.isEmbedding.injective
  obtain ⟨hΔ, hint, hU⟩ := cell_facts hS hD hρ hc₀ h3c rfl hrs
  obtain ⟨hdisc, hT', -⟩ := Γ.isDisc_of_three hc₀ h3c
  obtain ⟨hC, hbd⟩ := isClosedDisc_image hdisc cap.isEmbedding
  have hclρ : closure ρ ⊆ cap.emb '' closure c₀ := closure_minimal hrs hΔ.isClosed
  have hu₁ := hclρ (start_mem_closure g hg)
  have hv₁ := hclρ (start_mem_closure g.symm (symm_mem g hg))
  have htil : ∀ {x₀ : S}, x₀ ∈ closure c₀ → x₀ ∈ Γ.V → x₀ ∈ tilde c₀ := fun hx hxV =>
    ⟨hx, fun h => Γ.disjoint_V hc₀ h hxV⟩
  rw [hD.hV] at huV hvV
  obtain ⟨u₀, hu₀, rfl⟩ := huV
  obtain ⟨v₀, hv₀, rfl⟩ := hvV
  have hu₂ : u₀ ∈ closure c₀ := by
    obtain ⟨x, hx, he⟩ := hu₁
    exact hinj he ▸ hx
  have hv₂ : v₀ ∈ closure c₀ := by
    obtain ⟨x, hx, he⟩ := hv₁
    exact hinj he ▸ hx
  have huv₀ : u₀ ≠ v₀ := fun h => huv (congrArg _ h)
  have hut := htil hu₂ hu₀
  have hvt := htil hv₂ hv₀
  obtain ⟨w₀, hw₀, hwu, hwv⟩ : ∃ w₀ ∈ tilde c₀, w₀ ≠ u₀ ∧ w₀ ≠ v₀ := by
    by_contra hn
    push Not at hn
    have hsub : tilde c₀ ⊆ {u₀, v₀} := fun x hx => by
      by_cases hxu : x = u₀
      · exact .inl hxu
      · exact .inr (hn x hx hxu)
    have := ncard_le_ncard hsub (toFinite _)
    have h2 := ncard_pair huv₀
    omega
  have htri : tilde c₀ = {u₀, v₀, w₀} := by
    refine (eq_of_subset_of_ncard_le (s := {u₀, v₀, w₀}) ?_ ?_ (Γ.isDisc_of_three hc₀ h3c).2.2).symm
    · rintro x (rfl | rfl | rfl)
      · exact hut
      · exact hvt
      · exact hw₀
    · rw [h3c, ncard_eq_toFinset_card', Set.toFinset_insert, Set.toFinset_insert]
      simp [Finset.card_insert_of_notMem, huv₀, hwu.symm, hwv.symm]
  obtain ⟨A₁, A₂, hA₁, hA₂, hAU, hAI⟩ := hdisc.isOArc_discBd.lines (hT' hut) (hT' hvt) huv₀
  obtain ⟨A₀, hA₀, hAw, hAB⟩ : ∃ A₀, IsLineWithEnds A₀ u₀ v₀ ∧ w₀ ∉ A₀ ∧ A₀ ⊆ discBd (closure c₀) := by
    by_cases hw₁ : w₀ ∈ A₁
    · refine ⟨A₂, hA₂, fun hw₂ => ?_, hAU ▸ subset_union_right⟩
      have : w₀ ∈ A₁ ∩ A₂ := ⟨hw₁, hw₂⟩
      rw [hAI] at this
      rcases this with h | h
      · exact hwu h
      · exact hwv h
    · exact ⟨A₁, hA₁, hw₁, hAU ▸ subset_union_left⟩
  have hint₀ : ∀ {x}, x ∈ A₀ \ {u₀, v₀} → x ∈ c₀ ∧ x ∈ Γ.skU \ Γ.V := by
    intro x hx
    have hxB := hAB hx.1
    have hxcl : x ∈ closure c₀ := Surface.discBd_subset _ hxB
    have hxV : x ∉ Γ.V := fun h => by
      have h₁ := htil hxcl h
      rw [htri] at h₁
      rcases h₁ with h₁ | h₁ | h₁
      · exact hx.2 (.inl h₁)
      · exact hx.2 (.inr h₁)
      · exact hAw (h₁ ▸ hx.1)
    refine ⟨by_contra fun h => hxV (Γ.tilde_subset_V hc₀ ⟨hxcl, h⟩), ?_, hxV⟩
    exact Or.inr (mem_iUnion₂.2 ⟨c₀, ⟨hc₀, h3c⟩, hxB⟩)
  have hpc := isPathConnected_sdiff_pair hA₀
  obtain ⟨f, hf, hsubf⟩ := exists_arcComp_superset hpc fun x hx => (hint₀ hx).2
  obtain ⟨x₀, hx₀⟩ := hpc.nonempty
  have hx₀f := hsubf hx₀
  obtain ⟨p, q, hpq, ht, htV, hline⟩ := Γ.sk_line hf
  have hclf : A₀ ⊆ closure f := hA₀.subset_closure_diff.trans (closure_mono hsubf)
  have htf : ∀ {y}, y ∈ A₀ → y ∈ Γ.V → y ∈ tilde f := fun hy hyV =>
    ⟨hclf hy, fun h => (hf.2.1 h).2 hyV⟩
  have ht' : tilde f = {u₀, v₀} := by
    refine (eq_of_subset_of_ncard_le (s := {u₀, v₀}) ?_ ?_ (by rw [ht]; exact toFinite _)).symm
    · rintro y (rfl | rfl)
      · exact htf hA₀.left_mem hu₀
      · exact htf hA₀.right_mem hv₀
    · rw [ht, ncard_pair hpq, ncard_pair huv₀]
  have hfc₀ : f ⊆ discBd (closure c₀) ∧ f ⊆ c₀ := by
    rcases Γ.sk_cases hf with ⟨hfE, h2⟩ | ⟨c, hc, -, hfc, hfB⟩
    · have := arcComp_eq_of_mem hfE hc₀ hx₀f (hint₀ hx₀).1
      rw [this, h3c] at h2
      omega
    · obtain rfl := arcComp_eq_of_mem hc hc₀ (hfc hx₀f) (hint₀ hx₀).1
      exact ⟨hfB, hfc⟩
  let e : Set Shat := cap.emb '' f
  have he : e ∈ D.E := (hD.edge_iff hS).mpr ⟨f, hf, rfl⟩
  have hcle : closure e = cap.emb '' closure f := (cap.isClosedEmbedding hS).closure_image_eq f
  have hsetV : closure f ∩ Γ.V = {u₀, v₀} := by
    rw [← ht']
    ext y
    exact ⟨fun h => ⟨h.1, fun hc => (hf.2.1 hc).2 h.2⟩, fun h => ⟨h.1, htV h⟩⟩
  have hset : closure e ∩ D.V = {cap.emb u₀, cap.emb v₀} := by
    rw [hcle, hD.hV, ← image_inter hinj, hsetV, image_pair]
  have hL : IsLineWithEnds (closure e) (cap.emb u₀) (cap.emb v₀) := isLine_closure he huv hset
  have hLC : closure e ⊆ cap.emb '' closure c₀ :=
    closure_minimal (image_mono (hfc₀.2.trans subset_closure)) hΔ.isClosed
  have hLB : closure e ⊆ discBd (cap.emb '' closure c₀) := by
    rw [hbd, hcle]
    exact image_mono (closure_minimal hfc₀.1 (isCompact_of_isOArc hdisc.isOArc_discBd).isClosed)
  let Z : Set Shat := D.V ∪ ⋃ f' ∈ D.E \ {e}, closure f'
  have hZ : IsClosed Z := D.finite_V.isClosed.union
    ((D.finite_edges.subset sdiff_subset).isClosed_biUnion fun _ _ => isClosed_closure)
  have hLZ : closure e ∩ Z ⊆ {cap.emb u₀, cap.emb v₀} := by
    rintro y ⟨hye, hyV | hyf⟩
    · rw [← hset]
      exact ⟨hye, hyV⟩
    · obtain ⟨f', hf', hyf'⟩ := mem_iUnion₂.mp hyf
      by_cases hyV : y ∈ D.V
      · rw [← hset]
        exact ⟨hye, hyV⟩
      · exact absurd (edge_eq_of_mem D hf'.1 he hyf' hye hyV) hf'.2
  have hUZ : D.U ⊆ closure e ∪ Z := fun y hy => by
    by_cases hyV : y ∈ D.V
    · exact .inr (.inl hyV)
    obtain ⟨f', hf', hyf'⟩ := exists_edge_of_mem D hy hyV
    by_cases hfe : f' = e
    · exact .inl (subset_closure (hfe ▸ hyf'))
    · exact .inr (.inr (mem_biUnion (x := f') ⟨hf', hfe⟩ (subset_closure hyf')))
  obtain ⟨D₀, A, B, hD₀, hLD, hDZ, -, -, hbL, hDe, hAc, hBc, hAn, hBn, hAL, hBL, hLA, hLB', hpA, hpB⟩ :=
    exists_edge_lens hT hL huv hZ hLZ
  have hside : ∀ Y : Set Shat, IsPreconnected Y → Y.Nonempty → Y ⊆ D₀ → Disjoint Y (closure e) →
      closure e ⊆ closure Y → (∃ r ∈ Γ.hatRegions cap, Y ⊆ r) ∨ Y ⊆ cap.emb '' closure c₀ := by
    intro Y hYc ⟨y₀, hy₀⟩ hYD hYL hLY
    have hYU : Disjoint Y D.U := disjoint_left.mpr fun y hy hyU => by
      rcases hUZ hyU with h | h
      · exact disjoint_left.mp hYL hy h
      · refine disjoint_left.mp hYL hy ?_
        rcases hDZ ⟨hYD hy, h⟩ with hm | hm
        · exact hm ▸ hL.left_mem
        · exact hm ▸ hL.right_mem
    obtain ⟨a, ha, hy₀a⟩ := exists_region_of_notMem (disjoint_left.mp hYU hy₀)
    have hYa := subset_region ha hYc hYU hy₀ hy₀a
    rcases hD.region_cases hS ha with hh | ⟨c', hc', h3', hac⟩
    · exact .inl ⟨a, hh, hYa⟩
    · refine .inr ?_
      obtain ⟨hΔ', -, -⟩ := cell_facts hS hD ha hc' h3' rfl hac
      have hm : cap.emb x₀ ∈ cap.emb '' closure c' :=
        closure_minimal (hYa.trans hac) hΔ'.isClosed (hLY (subset_closure (mem_image_of_mem _ hx₀f)))
      obtain ⟨z, hz, hze⟩ := hm
      obtain rfl := hinj hze
      have hzV : z ∉ Γ.V := (hint₀ hx₀).2.2
      have hzc' : z ∈ c' := by_contra fun h => hzV (Γ.tilde_subset_V hc' ⟨hz, h⟩)
      obtain rfl := arcComp_eq_of_mem hc' hc₀ hzc' (hint₀ hx₀).1
      exact hYa.trans hac
  have hAD : A ⊆ D₀ := by
    rw [hDe]
    exact subset_union_left.trans subset_union_left
  have hBD : B ⊆ D₀ := by
    rw [hDe]
    exact subset_union_right.trans subset_union_left
  have hboth : ¬ (A ⊆ cap.emb '' closure c₀ ∧ B ⊆ cap.emb '' closure c₀) := by
    rintro ⟨h₁, h₂⟩
    have hxe : cap.emb x₀ ∈ closure e := subset_closure (mem_image_of_mem _ hx₀f)
    have hxV : cap.emb x₀ ∉ D.V := by
      rw [hD.hV]
      rintro ⟨z, hz, hze⟩
      exact (hint₀ hx₀).2.2 (hinj hze ▸ hz)
    have hxb : cap.emb x₀ ∈ discInt D₀ := ⟨hLD hxe, fun hb => by
      have := hbL ⟨hb, hxe⟩
      rw [← hset] at this
      exact hxV this.2⟩
    have hsub : discInt D₀ ⊆ cap.emb '' closure c₀ := fun y hy => by
      have hy₁ := hy.1
      rw [hDe] at hy₁
      rcases hy₁ with (hy₁ | hy₁) | hy₁
      · exact h₁ hy₁
      · exact h₂ hy₁
      · exact hLC hy₁
    have hin : cap.emb x₀ ∈ interior (cap.emb '' closure c₀) :=
      mem_interior.mpr ⟨_, hsub, hD₀.isOpen_discInt hman, hxb⟩
    have hfr := hLB hxe
    rw [← GM11.IsClosedDisc.frontier_eq_discBd hT hC] at hfr
    exact hfr.2 hin
  obtain ⟨f₂, f₀, f₁⟩ := id hL
  let ε : Path (cap.emb u₀) (cap.emb v₀) := ⟨⟨fun t => (f₂ t).1, by fun_prop⟩, f₀, f₁⟩
  have hεr : range ε ⊆ closure e := by
    rintro _ ⟨t, rfl⟩
    exact (f₂ t).2
  have hgC : g.Homotopic ε := by
    refine paths_homotopic_in_disc hC g ε ?_ (hεr.trans hLC)
    rintro _ ⟨t, rfl⟩
    by_cases h0 : t = 0
    · rw [h0, g.source]
      exact hu₁
    by_cases h1 : t = 1
    · rw [h1, g.target]
      exact hv₁
    exact hrs (hg t (unitInterval.pos_iff_ne_zero.mpr h0) (unitInterval.lt_one_iff_ne_one.mpr h1))
  have hfin : ∀ {Y : Set Shat}, (∃ r ∈ Γ.hatRegions cap, Y ⊆ r) →
      (∃ p : Path (cap.emb u₀) (cap.emb v₀), range p ⊆ D₀ ∧ ∀ t : unitInterval, 0 < t → t < 1 → p t ∈ Y) →
      ∃ r ∈ Γ.hatRegions cap, ∃ g' : Path (cap.emb u₀) (cap.emb v₀), g.Homotopic g' ∧
        ∀ t : unitInterval, 0 < t → t < 1 → g' t ∈ r := by
    rintro Y ⟨r, hr, hYr⟩ ⟨p, hpD, hpY⟩
    exact ⟨r, hr, p, hgC.trans (paths_homotopic_in_disc hD₀ ε p (hεr.trans hLD) hpD),
      fun t h0 h1 => hYr (hpY t h0 h1)⟩
  by_cases hAh : A ⊆ cap.emb '' closure c₀
  · have hBh : ¬ B ⊆ cap.emb '' closure c₀ := fun h => hboth ⟨hAh, h⟩
    exact hfin ((hside B hBc hBn hBD hBL hLB').resolve_right hBh) hpB
  · exact hfin ((hside A hAc hAn hAD hAL hLA).resolve_right hAh) hpA
theorem segment_walk {u v : Shat} (huV : u ∈ D.V) (hvV : v ∈ D.V) (huG : u ∈ rad.G.V)
    (hvG : v ∈ rad.G.V) (g : Path u v) (hg : ∀ t : unitInterval, 0 < t → t < 1 → g t ∉ D.U) :
    ∃ w : (rad.G.adj.induce rad.G.V).Walk ⟨u, huG⟩ ⟨v, hvG⟩, w.length ≤ 2 ∧
      g.Homotopic (walkP (rad_loopFree rad) w) := by
  have hlc : LocallyConnectedSpace Shat :=
    IsClosedSurface.locallyConnectedSpace cap.isClosedSurface
  let I : Set Shat := g '' Ioo 0 1
  have hIc : IsPreconnected I := by
    have : IsPreconnected (Ioo (0 : unitInterval) 1) := ordConnected_Ioo.isPreconnected
    exact this.image _ g.continuous.continuousOn
  have hIU : Disjoint I D.U := disjoint_left.mpr fun _ ⟨t, ht, he⟩ => he ▸ hg t ht.1 ht.2
  obtain ⟨ρ, hρ, hhalf⟩ := exists_region_of_notMem (hg half half_pos half_lt)
  have hIρ := subset_region hρ hIc hIU (mem_image_of_mem _ ⟨half_pos, half_lt⟩) hhalf
  have hgρ : ∀ t : unitInterval, 0 < t → t < 1 → g t ∈ ρ := fun t h0 h1 =>
    hIρ (mem_image_of_mem _ ⟨h0, h1⟩)
  by_cases huv : u = v
  · subst huv
    exact ⟨.nil, by simp, segment_loop hS hD h3 hγ hval hρ huV g hgρ⟩
  rcases hD.region_cases hS hρ with hh | ⟨c₀, hc₀, h3c, hrs⟩
  · exact segment_hat rad hS hD h3 hγ hval hh huV hvV huG hvG g hgρ
  · obtain ⟨r, hr, g', hh', hg'⟩ := segment_cell hS hD h3 hρ hc₀ h3c hrs huV hvV huv g hgρ
    obtain ⟨w, hw, hhw⟩ := segment_hat rad hS hD h3 hγ hval hr huV hvV huG hvG g' hg'
    exact ⟨w, hw, hh'.trans hhw⟩
omit hS hD h3 hγ hval in
theorem circuit_of_closed {G : Drawing Shat} (hl : LoopFree G) {n : ℕ} {a b : G.V} (h : a = b)
    (w : (G.adj.induce G.V).Walk a b) (hlen : w.length ≤ n) (q : Path a.1 b.1)
    (hq : q.Homotopic (walkP hl w))
    (hnn : ¬ (q.cast rfl (congrArg Subtype.val h)).Homotopic (Path.refl _)) :
    ∃ C : Drawing Shat, C.IsCircuitOf G ∧ ¬ IsNullHomotopicOArc C.U ∧ C.E.ncard ≤ n := by
  subst h
  have e : q.cast rfl rfl = q := by
    ext
    rfl
  rw [e] at hnn
  exact exists_circuit_of_walk hl w hlen fun hc => hnn (hq.trans hc)
omit hS hD h3 hγ hval [T2Space S] [T2Space Shat] [ConnectedSpace Shat] in
theorem subP_self (f : C(unitInterval, Shat)) (s : unitInterval) : subP f s s = Path.refl (f s) := by
  ext x
  change f (seg s s x) = f s
  congr 1
  ext
  simp only [seg]
  change (1 - x.1) * s.1 + x.1 * s.1 = s.1
  ring
theorem exists_circuit_of_curve {F : Set Shat} (hF : IsOArc F) (hn : D.IsNormal F)
    (hnn : ¬ IsNullHomotopicOArc F) :
    ∃ C : Drawing Shat, C.IsCircuitOf rad.G ∧ ¬ IsNullHomotopicOArc C.U ∧
      C.E.ncard ≤ 2 * (F ∩ D.V).ncard := by
  classical
  have hT := cap.isClosedSurface
  have hlc : LocallyConnectedSpace Shat := IsClosedSurface.locallyConnectedSpace hT
  have hl := rad_loopFree rad
  have hDG : ∀ x ∈ D.V, x ∈ rad.G.V := fun x hx => rad.isPreRadial.2.1 (by
    rw [hD.hV] at hx
    exact hx)
  by_cases hne : (F ∩ D.V).Nonempty
  swap
  · exfalso
    obtain ⟨φ⟩ := id hF
    have hFU : Disjoint F D.U := disjoint_left.mpr fun x hx hxU => hne ⟨x, hx, hn ⟨hx, hxU⟩⟩
    have hFr : F = range fun z : Circle => (φ z).1 := by
      ext x
      constructor
      · intro hx
        exact ⟨φ.symm ⟨x, hx⟩, by simp⟩
      · rintro ⟨z, rfl⟩
        exact (φ z).2
    have hFc : IsPreconnected F := by
      rw [hFr]
      exact (isPreconnected_range (by fun_prop))
    have hy := (φ 1).2
    obtain ⟨ρ, hρ, hyρ⟩ := exists_region_of_notMem (disjoint_left.mp hFU hy)
    have hsub := subset_region hρ hFc hFU hy hyρ
    obtain ⟨x, hx, H, -, h0, h1⟩ := (sk_region_disc hS hD h3 hρ).isSimplyConnectedSet.2
      ⟨fun z => (φ z).1, by fun_prop⟩ (by
        rintro _ ⟨z, rfl⟩
        exact hsub (φ z).2)
    exact hnn ⟨φ, x, mem_univ _, H, fun _ => mem_univ _, h0, h1⟩
  obtain ⟨a, ha, haV⟩ := hne
  obtain ⟨φ₀⟩ := id hF
  obtain ⟨z₀, hz₀⟩ := φ₀.surjective ⟨a, ha⟩
  let φ : Circle ≃ₜ F := (Homeomorph.mulLeft z₀).trans φ₀
  have hφ1 : (φ 1).1 = a := by
    change (φ₀ (z₀ * 1)).1 = a
    rw [mul_one, hz₀]
  let γ : C(Circle, Shat) := ⟨fun z => (φ z).1, by fun_prop⟩
  let f : C(unitInterval, Shat) := γ.comp (arcParam 1)
  have hf0 : f 0 = a := by
    change γ (arcParam 1 0) = a
    rw [arcParam_zero]
    exact hφ1
  have hf1 : f 1 = a := by
    change γ (arcParam 1 1) = a
    rw [arcParam_one]
    exact hφ1
  have hfF : ∀ t, f t ∈ F := fun t => (φ _).2
  have hfeq : ∀ {s t : unitInterval}, f s = f t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := fun {s t} h =>
    arcParam_eq_iff 1 (φ.injective (Subtype.ext h))
  let T₀ : Set unitInterval := {t | 0 < t ∧ f t ∈ D.V}
  have hinj : InjOn f T₀ := by
    intro s hs t ht he
    rcases hfeq he with h | ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · exact absurd h hs.1.ne'
    · exact absurd h ht.1.ne'
  have himg : f '' T₀ ⊆ F ∩ D.V := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨hfF t, ht.2⟩
  have hVfin : (F ∩ D.V).Finite := D.finite_V.subset inter_subset_right
  have hT₀ : T₀.Finite := Set.Finite.of_finite_image (hVfin.subset himg) hinj
  have hcard : T₀.ncard ≤ (F ∩ D.V).ncard := by
    rw [← hinj.ncard_image]
    exact ncard_le_ncard himg hVfin
  have h0V : f 0 ∈ D.V := hf0 ▸ haV
  let a₀ : rad.G.V := ⟨f 0, hDG _ h0V⟩
  have key : ∀ (n : ℕ) (t : unitInterval) (ht : t ∈ T₀), {s ∈ T₀ | s ≤ t}.ncard ≤ n →
      ∃ w : (rad.G.adj.induce rad.G.V).Walk a₀ ⟨f t, hDG _ ht.2⟩, w.length ≤ 2 * n ∧
        (subP f 0 t).Homotopic (walkP hl w) := by
    intro n
    induction n with
    | zero =>
      intro t ht hc
      have hsub : {s ∈ T₀ | s ≤ t}.Finite := hT₀.subset fun _ h => h.1
      have := (ncard_eq_zero hsub).mp (Nat.le_zero.mp hc)
      exact absurd (show t ∈ {s ∈ T₀ | s ≤ t} from ⟨ht, le_rfl⟩) (this ▸ notMem_empty t)
    | succ n ih =>
      intro t ht hc
      have hprev : ∃ s₀ : unitInterval, s₀ < t ∧ (∃ hs₀ : f s₀ ∈ D.V, ∃ w₀ :
          (rad.G.adj.induce rad.G.V).Walk a₀ ⟨f s₀, hDG _ hs₀⟩, w₀.length ≤ 2 * n ∧
            (subP f 0 s₀).Homotopic (walkP hl w₀)) ∧ ∀ s, s₀ < s → s < t → f s ∉ D.V := by
        by_cases hS₀ : {s ∈ T₀ | s < t}.Nonempty
        · obtain ⟨s₀, hs₀, hmax⟩ := Set.exists_max_image _ id (hT₀.subset fun _ h => h.1) hS₀
          have hlt : {s ∈ T₀ | s ≤ s₀}.ncard < {s ∈ T₀ | s ≤ t}.ncard := by
            refine ncard_lt_ncard ⟨fun x hx => ⟨hx.1, hx.2.trans hs₀.2.le⟩, fun hsub => ?_⟩
              (hT₀.subset fun _ h => h.1)
            exact absurd (hsub ⟨ht, le_rfl⟩).2 (not_le.mpr hs₀.2)
          obtain ⟨w₀, hw₀, hh₀⟩ := ih s₀ hs₀.1 (by omega)
          exact ⟨s₀, hs₀.2, ⟨hs₀.1.2, w₀, hw₀, hh₀⟩, fun s h₁ h₂ hV =>
            absurd (hmax s ⟨⟨lt_of_le_of_lt (unitInterval.nonneg s₀) h₁ |>.trans_le le_rfl, hV⟩, h₂⟩)
              (not_le.mpr h₁)⟩
        · refine ⟨0, ht.1, ⟨h0V, .nil, by simp, ?_⟩, fun s h₁ h₂ hV => hS₀ ⟨s, ⟨h₁, hV⟩, h₂⟩⟩
          rw [subP_self]
          exact Path.Homotopic.refl _
      obtain ⟨s₀, hst, ⟨hs₀, w₀, hw₀, hh₀⟩, hnone⟩ := hprev
      have hseg : ∀ x : unitInterval, 0 < x → x < 1 → subP f s₀ t x ∉ D.U := by
        intro x h0 h1 hU
        have hx0 : 0 < x.1 := h0
        have hx1 : x.1 < 1 := h1
        have hst' : s₀.1 < t.1 := hst
        have hlo : s₀ < seg s₀ t x := by
          change s₀.1 < (1 - x.1) * s₀.1 + x.1 * t.1
          nlinarith
        have hhi : seg s₀ t x < t := by
          change (1 - x.1) * s₀.1 + x.1 * t.1 < t.1
          nlinarith
        exact hnone _ hlo hhi (hn ⟨hfF _, hU⟩)
      obtain ⟨w₂, hw₂, hh₂⟩ := segment_walk rad hS hD h3 hγ hval hs₀ ht.2 (hDG _ hs₀) (hDG _ ht.2)
        (subP f s₀ t) hseg
      refine ⟨w₀.append w₂, ?_, ?_⟩
      · rw [SimpleGraph.Walk.length_append]
        omega
      · exact (subP_trans f 0 s₀ t).trans ((hh₀.hcomp hh₂).trans (walkP_append hl w₀ w₂).symm)
  have h1T : (1 : unitInterval) ∈ T₀ := ⟨unitInterval.pos_iff_ne_zero.mpr one_ne_zero, hf1 ▸ haV⟩
  obtain ⟨w, hw, hhw⟩ := key _ 1 h1T le_rfl
  have hle : {s ∈ T₀ | s ≤ (1 : unitInterval)}.ncard ≤ (F ∩ D.V).ncard :=
    (ncard_le_ncard (fun _ h => h.1) hT₀).trans hcard
  have hclosed : a₀ = (⟨f 1, hDG _ h1T.2⟩ : rad.G.V) := Subtype.ext (hf0.trans hf1.symm)
  refine circuit_of_closed hl hclosed w (hw.trans (Nat.mul_le_mul_left 2 hle)) _ hhw fun hc => hnn ?_
  have hv01 : f 0 = f 1 := hf0.trans hf1.symm
  have hγP : ∀ t, γ (arcParam 1 t) = ((subP f 0 1).cast rfl hv01) t := by
    intro t
    change f t = f (seg 0 1 t)
    congr 1
    ext
    change t.1 = (1 - t.1) * (0 : ℝ) + t.1 * 1
    ring
  exact ⟨φ, null_of_path_refl _ hγP hc⟩
theorem rep_le_sk : Painting.rep rad ≤ D.rep := by
  refine le_sInf ?_
  rintro _ ⟨F, hF, hN, hnn, rfl⟩
  obtain ⟨C, hC, hCn, hle⟩ := exists_circuit_of_curve rad hS hD h3 hγ hval hF hN hnn
  have h₁ : Painting.rep rad ≤ ((C.E.ncard / 2 : ℕ) : ℕ∞) := sInf_le ⟨C, hC, hCn, rfl⟩
  refine h₁.trans ?_
  exact_mod_cast Nat.div_le_of_le_mul hle
end Walks
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface GraphMinor.GM11
theorem drawing_eq {T : Type} [TopologicalSpace T] {D D' : Drawing T} (hU : D.U = D'.U)
    (hV : D.V = D'.V) : D = D' := by
  cases D
  cases D'
  simp_all
variable {S Shat : Type} [TopologicalSpace S] [T2Space S] [TopologicalSpace Shat] [T2Space Shat]
  {cap : IsCappedSurface S Shat} {Γ : Painting S} {D : Drawing Shat}
theorem sk_loopFree (hS : IsSurface S) (hD : IsSkHat cap Γ D) : LoopFree D := by
  intro e he
  obtain ⟨u, w, huw, hset⟩ := hD.no_loops hS e he
  exact ⟨u, w, huw, by rw [tilde_eq_inter_V D he, hset], isLine_closure he huw hset⟩
theorem exists_sk_radial (rad : RadialDrawing cap Γ) (hS : IsSurface S) (hD : IsSkHat cap Γ D)
    (h3 : Γ.IsInternallyThreeConnected) : ∃ G₃, PreRad (PaintingOrDrawing.drawing D) G₃ ∧
      RadMax (PaintingOrDrawing.drawing D) G₃ := by
  obtain ⟨D', G₃, hD', hpre, hmax, -, -⟩ := rad.exists_full hS (h3.hatRegions_isOpenDisc hS cap) h3.1
  obtain rfl : D = D' := drawing_eq (hD.hU.trans hD'.hU.symm) (hD.hV.trans hD'.hV.symm)
  exact ⟨G₃, hpre, hmax⟩
variable [ConnectedSpace Shat]
theorem sk_block (rad : RadialDrawing cap Γ) (hS : IsSurface S) (hD : IsSkHat cap Γ D)
    (h3 : Γ.IsInternallyThreeConnected) : D.IsBlock := by
  obtain ⟨G₃, hpre, hmax⟩ := exists_sk_radial rad hS hD h3
  exact sk_isBlock hS hD h3 (sk_loopFree hS hD) hpre hmax
theorem null_of_disjoint (hS : IsSurface S) (hD : IsSkHat cap Γ D)
    (h3 : Γ.IsInternallyThreeConnected) {F : Set Shat} (hF : IsOArc F) (hFU : Disjoint F D.U) :
    IsNullHomotopicOArc F := by
  have hlc : LocallyConnectedSpace Shat := IsClosedSurface.locallyConnectedSpace cap.isClosedSurface
  obtain ⟨φ⟩ := id hF
  have hFr : F = range fun z : Circle => (φ z).1 := by
    ext x
    constructor
    · intro hx
      exact ⟨φ.symm ⟨x, hx⟩, by simp⟩
    · rintro ⟨z, rfl⟩
      exact (φ z).2
  have hFc : IsPreconnected F := by
    rw [hFr]
    exact isPreconnected_range (by fun_prop)
  have hy := (φ 1).2
  obtain ⟨ρ, hρ, hyρ⟩ := exists_region_of_notMem (disjoint_left.mp hFU hy)
  have hsub := subset_region hρ hFc hFU hy hyρ
  obtain ⟨x, hx, H, -, h0, h1⟩ := (sk_region_disc hS hD h3 hρ).isSimplyConnectedSet.2
    ⟨fun z => (φ z).1, by fun_prop⟩ (by
      rintro _ ⟨z, rfl⟩
      exact hsub (φ z).2)
  exact ⟨φ, x, mem_univ _, H, fun _ => mem_univ _, h0, h1⟩
theorem null_of_single_edge (hS : IsSurface S) (hD : IsSkHat cap Γ D)
    (h3 : Γ.IsInternallyThreeConnected) {e : Set Shat} (he : D.U = closure e) (heE : e ∈ D.E)
    {F : Set Shat} (hF : IsOArc F) : IsNullHomotopicOArc F := by
  classical
  have hT := cap.isClosedSurface
  have hman : ∀ x : Shat, IsManifoldPoint x := (Surface.IsClosedSurface.isSurface hT).2.2
  by_contra hnn
  obtain ⟨u, v, huv, -, hL, -⟩ := exists_end D (sk_loopFree hS hD) heE
  obtain ⟨D₀, -, -, hD₀, hLD, -, -, -, -, -⟩ := exists_edge_lens hT hL huv isClosed_empty (by simp)
  obtain ⟨Δ, hΔ, hsub, -⟩ := SurfaceFacts.exists_disc_around hman hD₀ (fun x _ => hT.2.2 x)
    isOpen_univ (subset_univ _)
  have hBU : Disjoint (discBd Δ) D.U := by
    rw [he]
    exact disjoint_left.mpr fun x hx hxL => (hsub (hLD hxL)).2 hx
  have hUΔ : D.U ⊆ Δ := by
    rw [he]
    exact fun x hx => (hsub (hLD hx)).1
  by_cases hm : (F ∩ Δ).Nonempty
  · have hex : ∀ a b : Shat, ∃ P : Set Shat, a ∈ discBd Δ → b ∈ discBd Δ →
        P ⊆ discBd Δ ∧ (a ≠ b → IsLineWithEnds P a b) ∧ (a = b → P = {a}) := by
      intro a b
      by_cases hab : a = b
      · exact ⟨{a}, fun ha _ => ⟨singleton_subset_iff.mpr ha, fun h => absurd hab h, fun _ => rfl⟩⟩
      by_cases h : a ∈ discBd Δ ∧ b ∈ discBd Δ
      · obtain ⟨A, B, hA, -, hU, -⟩ := hΔ.isOArc_discBd.lines h.1 h.2 hab
        exact ⟨A, fun _ _ => ⟨hU ▸ subset_union_left, fun _ => hA, fun h' => absurd h' hab⟩⟩
      · exact ⟨∅, fun ha hb => absurd ⟨ha, hb⟩ h⟩
    choose P hP using hex
    obtain ⟨C, a, b, hC, hCn, ha, hb, -, hCs⟩ := exists_reroute hT hΔ hF hnn hm P fun a ha b hb =>
      ⟨(hP a b ha hb).1.trans (Surface.discBd_subset _), (hP a b ha hb).2⟩
    refine hCn (null_of_disjoint hS hD h3 hC (disjoint_left.mpr fun x hx hxU => ?_))
    rcases hCs hx with h | h
    · exact h.2 (hUΔ hxU)
    · exact disjoint_left.mp hBU ((hP a b ha.2 hb.2).1 h) hxU
  · refine hnn (null_of_disjoint hS hD h3 hF (disjoint_left.mpr fun x hx hxU => ?_))
    exact hm ⟨x, hx, hUΔ hxU⟩
omit [T2Space Shat] [ConnectedSpace Shat] in
theorem two_edges_or_single [T2Space Shat] {G : Drawing Shat} (hl : LoopFree G) (hb : G.IsBlock)
    (hE : G.E.Nonempty) : (∀ v ∈ G.V, ∃ e₁ ∈ G.E, ∃ e₂ ∈ G.E, e₁ ≠ e₂ ∧ v ∈ tilde e₁ ∧ v ∈ tilde e₂) ∨
      ∃ e ∈ G.E, G.U = closure e := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨⟨v, hv, hnot⟩, hsingle⟩ := hno
  have hconn := (preconnected_iff_connIn G _).mp hb.connected
  have hcut : ∀ w ∈ G.V, ConnIn G (G.V \ {w}) := fun w hw =>
    (preconnected_iff_connIn G _).mp (hb.biconnected w hw)
  obtain ⟨e₀, he₀⟩ := hE
  have hend : ∀ e ∈ G.E, tilde e ⊆ G.V := fun e he x hx => by
    rw [tilde_eq_inter_V G he] at hx
    exact hx.2
  obtain ⟨p, q, hpq, htp, -⟩ := hl e₀ he₀
  have hne₂ : ∃ c ∈ G.V, c ≠ v := by
    by_cases hp : p = v
    · exact ⟨q, hend _ he₀ (htp ▸ .inr rfl), fun h => hpq (hp.trans h.symm)⟩
    · exact ⟨p, hend _ he₀ (htp ▸ .inl rfl), hp⟩
  obtain ⟨c, hc, hcv⟩ := hne₂
  obtain ⟨b, hbadj⟩ : ∃ b, G.adj.Adj v b := by
    by_contra hn
    push Not at hn
    have := hconn {v} (singleton_subset_iff.mpr hv) (singleton_nonempty v) fun a ha b _ hab => by
      rw [mem_singleton_iff.mp ha] at hab
      exact absurd hab (hn b)
    have hc' : c ∈ ({v} : Set Shat) := this ▸ hc
    exact hcv hc'
  obtain ⟨hvb, -, hbV, e₁, he₁, hv₁, hb₁⟩ := id hbadj
  obtain ⟨u₁, w₁, huw, ht₁, -⟩ := hl e₁ he₁
  have htv : tilde e₁ = {v, b} := by
    refine (eq_of_subset_of_ncard_le (s := {v, b}) ?_ ?_ (by rw [ht₁]; exact toFinite _)).symm
    · rintro y (rfl | rfl)
      · exact hv₁
      · exact hb₁
    · rw [ht₁, ncard_pair huw, ncard_pair hvb]
  have hall : ∀ e ∈ G.E, v ∈ tilde e → e = e₁ := fun e he hve => by
    by_contra hne
    obtain ⟨e', he', hne', hv'⟩ := hnot e₁ he₁ e he (Ne.symm hne) hv₁ |> fun h => (⟨e, he, hne, hve, h⟩ : ∃ e' ∈ G.E, e' ≠ e₁ ∧ v ∈ tilde e' ∧ v ∉ tilde e)
    exact hv'.2 hve
  have hVsub : G.V ⊆ {v, b} := by
    have hY := (hcut b hbV) {v} (singleton_subset_iff.mpr ⟨hv, hvb⟩) (singleton_nonempty v)
      fun a ha y hy hay => by
        rw [mem_singleton_iff.mp ha] at hay
        obtain ⟨hne, -, -, e₂, he₂, hv₂, hy₂⟩ := hay
        rw [hall e₂ he₂ hv₂, htv] at hy₂
        rcases hy₂ with h | h
        · exact absurd h.symm hne
        · exact absurd h hy.2
    intro y hy
    by_cases hyb : y = b
    · exact .inr hyb
    · have : y ∈ ({v} : Set Shat) := hY ▸ ⟨hy, hyb⟩
      exact .inl this
  refine hsingle e₁ he₁ (Subset.antisymm (fun x hx => ?_) (G.closure_subset_U he₁))
  by_cases hxV : x ∈ G.V
  · have : x ∈ tilde e₁ := by
      rw [htv]
      exact hVsub hxV
    exact this.1
  · obtain ⟨e, he, hxe⟩ := exists_edge_of_mem G hx hxV
    obtain ⟨u₂, w₂, huw₂, ht₂, -⟩ := hl e he
    have h₁ : u₂ ∈ tilde e := ht₂ ▸ .inl rfl
    have h₂ : w₂ ∈ tilde e := ht₂ ▸ .inr rfl
    have hve : v ∈ tilde e := by
      rcases hVsub (hend e he h₁) with h | h
      · exact h ▸ h₁
      · rcases hVsub (hend e he h₂) with h' | h'
        · exact h' ▸ h₂
        · exact absurd (h.trans h'.symm) huw₂
    exact subset_closure (hall e he hve ▸ hxe)
theorem rep_le_sk' (rad : RadialDrawing cap Γ) (hS : IsSurface S) (hD : IsSkHat cap Γ D)
    (h3 : Γ.IsInternallyThreeConnected) : Painting.rep rad ≤ D.rep := by
  classical
  have hl := sk_loopFree hS hD
  obtain ⟨γ, hγ⟩ := exists_edgePar D
  rcases two_edges_or_single hl (sk_block rad hS hD h3) (hD.E_nonempty hS h3.1) with hall | ⟨e, he, hU⟩
  · refine rep_le_sk rad hS hD h3 hγ fun v hv => ?_
    obtain ⟨e₁, he₁, e₂, he₂, hne, hv₁, hv₂⟩ := hall v hv
    have hcl : ∀ {e}, e ∈ D.E → v ∈ tilde e → v ∈ closure e := fun he h => by
      rw [tilde_eq_inter_V D he] at h
      exact h.1
    obtain ⟨b₁, hb₁⟩ := exists_end_eq hγ he₁ hv (hcl he₁ hv₁)
    obtain ⟨b₂, hb₂⟩ := exists_end_eq hγ he₂ hv (hcl he₂ hv₂)
    have hfin : Finite (halfEdges D γ v) := (finite_halfEdges D γ v).to_subtype
    have hnt : Nontrivial (halfEdges D γ v) :=
      ⟨⟨(e₁, b₁), he₁, hb₁⟩, ⟨(e₂, b₂), he₂, hb₂⟩, fun h => hne (congrArg (fun x => x.1.1) h)⟩
    exact Finite.one_lt_card_iff_nontrivial.mpr hnt
  · refine le_sInf ?_
    rintro _ ⟨F, hF, -, hnn, -⟩
    exact absurd (null_of_single_edge hS hD h3 hU he hF) hnn
theorem sk_le_rep (rad : RadialDrawing cap Γ) (hS : IsSurface S) (hD : IsSkHat cap Γ D) :
    D.rep ≤ Painting.rep rad := by
  have hVhat : D.V = Γ.hatV cap := hD.hV
  have hUhat : D.U ⊆ Γ.hatU cap := by
    rw [hD.hU]
    exact image_mono Γ.skU_subset
  have hb : ∀ e x y, rad.G.toGraph.IsLink e x y → (x ∈ D.V ↔ y ∉ D.V) := by
    intro e x y hl
    obtain ⟨v, hv, w, hw, hcap⟩ := rad.edge_ends hl.1
    have heq : ({x, y} : Set Shat) = {cap.emb v, w} := hl.2.2.2.symm.trans hcap
    have hx : x ∈ ({cap.emb v, w} : Set Shat) := heq ▸ mem_insert x _
    have hy : y ∈ ({cap.emb v, w} : Set Shat) := heq ▸ mem_insert_of_mem x rfl
    have hvD : cap.emb v ∈ D.V := by
      rw [hD.hV]
      exact mem_image_of_mem _ hv
    have hwD : w ∉ D.V := fun h => hw.2 (hVhat ▸ h)
    have hw' : w ∈ ({x, y} : Set Shat) := heq ▸ .inr rfl
    have hv' : cap.emb v ∈ ({x, y} : Set Shat) := heq ▸ .inl rfl
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exfalso
      rcases hw' with h | h
      · exact hwD (h.trans hx ▸ hvD)
      · exact hwD (h.trans hy ▸ hvD)
    · rw [hx, hy]
      exact ⟨fun _ => hwD, fun _ => hvD⟩
    · rw [hx, hy]
      exact ⟨fun h => absurd h hwD, fun h => absurd hvD h⟩
    · exfalso
      rcases hv' with h | h
      · exact hwD ((h.trans hx) ▸ hvD)
      · exact hwD ((h.trans hy) ▸ hvD)
  refine le_sInf ?_
  rintro _ ⟨C, ⟨hCs, hC⟩, hnn, rfl⟩
  have hN : D.IsNormal C.U := fun x hx => by
    have : x ∈ Γ.hatU cap ∩ rad.G.U := ⟨hUhat hx.2, hCs.U_subset hx.1⟩
    rw [rad.isPreRadial.1] at this
    exact hVhat ▸ this
  have h₁ : D.rep ≤ ((C.U ∩ D.V).ncard : ℕ∞) :=
    sInf_le ⟨C.U, IsCircuit.isOArc_U hC, hN, hnn, rfl⟩
  refine h₁.trans ?_
  have hsub : C.U ∩ D.V ⊆ D.V ∩ C.V := by
    rintro x ⟨hxC, hxV⟩
    refine ⟨hxV, ?_⟩
    by_contra hn
    obtain ⟨e, he, hxe⟩ := C.exists_edge_of_mem hxC hn
    exact ((hCs.2 he).2.1 hxe).2 (rad.isPreRadial.2.1 (hVhat ▸ hxV))
  have h₂ := two_mul_ncard_le_length D.V hb hC hCs
  have h₃ := ncard_le_ncard hsub (C.finite_V.subset inter_subset_right)
  have h₄ : (C.U ∩ D.V).ncard ≤ C.E.ncard / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have : C.length = C.E.ncard := rfl
    omega
  exact_mod_cast h₄
theorem theorem_6_7_proof (rad : RadialDrawing cap Γ) (hS : IsSurface S) (hD : IsSkHat cap Γ D)
    (h3 : Γ.IsInternallyThreeConnected) : D.IsBlock ∧ D.rep = Painting.rep rad :=
  ⟨sk_block rad hS hD h3, le_antisymm (sk_le_rep rad hS hD) (rep_le_sk' rad hS hD h3)⟩
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface GraphMinor.GM11
variable {S Shat : Type} [TopologicalSpace S] [T2Space S] [TopologicalSpace Shat] [T2Space Shat]
section Ends
variable {Γ Γ' : Painting S} {σv : S → Set S} {σe : Set S → Set S}
theorem infl_ends (h : IsInflation Γ Γ' σv σe) {e : Set S} (he : e ∈ Γ.E) :
    (∀ a ∈ tilde (σe e), ∃ y ∈ tilde e, a ∈ σv y) ∧ (∀ y ∈ tilde e, ∃ a ∈ tilde (σe e), a ∈ σv y) := by
  have hE' := h.edge_mem e he
  have hlen : (Γ.γ e).length = (Γ'.γ (σe e)).length := by
    rw [Γ.length_γ he, Γ'.length_γ hE', h.edge_size e he]
  have hs₁ : ∀ y, y ∈ Γ.γ e ↔ y ∈ tilde e := fun y => by
    rw [← Γ.γ_set e he]
    rfl
  have hs₂ : ∀ y, y ∈ Γ'.γ (σe e) ↔ y ∈ tilde (σe e) := fun y => by
    rw [← Γ'.γ_set _ hE']
    rfl
  constructor
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hs₂ a).mpr ha)
    have hi' : i < (Γ.γ e).length := hlen ▸ hi
    exact ⟨_, (hs₁ _).mp (List.getElem_mem hi'), h.ends e he i hi' hi⟩
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hs₁ y).mpr hy)
    have hi' : i < (Γ'.γ (σe e)).length := hlen ▸ hi
    exact ⟨_, (hs₂ _).mp (List.getElem_mem hi'), h.ends e he i hi hi'⟩
end Ends
section Boundary
variable (Γ : Painting S)
theorem exists_sk_boundary {c₀ : Set S} (hc₀ : c₀ ∈ Γ.E) (h3c : (tilde c₀).ncard = 3) {u₀ v₀ : S}
    (hut : u₀ ∈ tilde c₀) (hvt : v₀ ∈ tilde c₀) (huv₀ : u₀ ≠ v₀) :
    ∃ f ∈ arcComponentsIn (Γ.skU \ Γ.V), f ⊆ discBd (closure c₀) ∧ f ⊆ c₀ ∧ tilde f = {u₀, v₀} := by
  classical
  obtain ⟨hdisc, hT', -⟩ := Γ.isDisc_of_three hc₀ h3c
  have htil : ∀ {x₀ : S}, x₀ ∈ closure c₀ → x₀ ∈ Γ.V → x₀ ∈ tilde c₀ := fun hx hxV =>
    ⟨hx, fun h => Γ.disjoint_V hc₀ h hxV⟩
  have hu₀ : u₀ ∈ Γ.V := Γ.tilde_subset_V hc₀ hut
  have hv₀ : v₀ ∈ Γ.V := Γ.tilde_subset_V hc₀ hvt
  obtain ⟨w₀, hw₀, hwu, hwv⟩ : ∃ w₀ ∈ tilde c₀, w₀ ≠ u₀ ∧ w₀ ≠ v₀ := by
    by_contra hn
    push Not at hn
    have hsub : tilde c₀ ⊆ {u₀, v₀} := fun x hx => by
      by_cases hxu : x = u₀
      · exact .inl hxu
      · exact .inr (hn x hx hxu)
    have := ncard_le_ncard hsub (toFinite _)
    have h2 := ncard_pair huv₀
    omega
  have htri : tilde c₀ = {u₀, v₀, w₀} := by
    refine (eq_of_subset_of_ncard_le (s := {u₀, v₀, w₀}) ?_ ?_ (Γ.isDisc_of_three hc₀ h3c).2.2).symm
    · rintro x (rfl | rfl | rfl)
      · exact hut
      · exact hvt
      · exact hw₀
    · rw [h3c, ncard_eq_toFinset_card', Set.toFinset_insert, Set.toFinset_insert]
      simp [Finset.card_insert_of_notMem, huv₀, hwu.symm, hwv.symm]
  obtain ⟨A₁, A₂, hA₁, hA₂, hAU, hAI⟩ := hdisc.isOArc_discBd.lines (hT' hut) (hT' hvt) huv₀
  obtain ⟨A₀, hA₀, hAw, hAB⟩ : ∃ A₀, IsLineWithEnds A₀ u₀ v₀ ∧ w₀ ∉ A₀ ∧ A₀ ⊆ discBd (closure c₀) := by
    by_cases hw₁ : w₀ ∈ A₁
    · refine ⟨A₂, hA₂, fun hw₂ => ?_, hAU ▸ subset_union_right⟩
      have : w₀ ∈ A₁ ∩ A₂ := ⟨hw₁, hw₂⟩
      rw [hAI] at this
      rcases this with h | h
      · exact hwu h
      · exact hwv h
    · exact ⟨A₁, hA₁, hw₁, hAU ▸ subset_union_left⟩
  have hint₀ : ∀ {x}, x ∈ A₀ \ {u₀, v₀} → x ∈ c₀ ∧ x ∈ Γ.skU \ Γ.V := by
    intro x hx
    have hxB := hAB hx.1
    have hxcl : x ∈ closure c₀ := Surface.discBd_subset _ hxB
    have hxV : x ∉ Γ.V := fun h => by
      have h₁ := htil hxcl h
      rw [htri] at h₁
      rcases h₁ with h₁ | h₁ | h₁
      · exact hx.2 (.inl h₁)
      · exact hx.2 (.inr h₁)
      · exact hAw (h₁ ▸ hx.1)
    refine ⟨by_contra fun h => hxV (Γ.tilde_subset_V hc₀ ⟨hxcl, h⟩), ?_, hxV⟩
    exact Or.inr (mem_iUnion₂.2 ⟨c₀, ⟨hc₀, h3c⟩, hxB⟩)
  have hpc := isPathConnected_sdiff_pair hA₀
  obtain ⟨f, hf, hsubf⟩ := exists_arcComp_superset hpc fun x hx => (hint₀ hx).2
  obtain ⟨x₀, hx₀⟩ := hpc.nonempty
  have hx₀f := hsubf hx₀
  obtain ⟨p, q, hpq, ht, htV, hline⟩ := Γ.sk_line hf
  have hclf : A₀ ⊆ closure f := hA₀.subset_closure_diff.trans (closure_mono hsubf)
  have htf : ∀ {y}, y ∈ A₀ → y ∈ Γ.V → y ∈ tilde f := fun hy hyV =>
    ⟨hclf hy, fun h => (hf.2.1 h).2 hyV⟩
  have ht' : tilde f = {u₀, v₀} := by
    refine (eq_of_subset_of_ncard_le (s := {u₀, v₀}) ?_ ?_ (by rw [ht]; exact toFinite _)).symm
    · rintro y (rfl | rfl)
      · exact htf hA₀.left_mem hu₀
      · exact htf hA₀.right_mem hv₀
    · rw [ht, ncard_pair hpq, ncard_pair huv₀]
  rcases Γ.sk_cases hf with ⟨hfE, h2⟩ | ⟨c, hc, -, hfc, hfB⟩
  · have := arcComp_eq_of_mem hfE hc₀ hx₀f (hint₀ hx₀).1
    rw [this, h3c] at h2
    omega
  · obtain rfl := arcComp_eq_of_mem hc hc₀ (hfc hx₀f) (hint₀ hx₀).1
    exact ⟨f, hf, hfB, hfc, ht'⟩
theorem sk_boundary_unique {c₀ f f' : Set S} (hc₀ : c₀ ∈ Γ.E) (h3c : (tilde c₀).ncard = 3)
    (hf : f ∈ arcComponentsIn (Γ.skU \ Γ.V)) (hf' : f' ∈ arcComponentsIn (Γ.skU \ Γ.V))
    (hB : f ⊆ discBd (closure c₀)) (hB' : f' ⊆ discBd (closure c₀)) (ht : tilde f = tilde f') :
    f = f' := by
  classical
  by_contra hne
  obtain ⟨hdisc, hT', -⟩ := Γ.isDisc_of_three hc₀ h3c
  obtain ⟨u, v, huv, htu, htV, hL⟩ := Γ.sk_line hf
  obtain ⟨u', v', huv', htu', -, hL'⟩ := Γ.sk_line hf'
  have hL₂ : IsLineWithEnds (closure f') u v := by
    have hset : ({u', v'} : Set S) = {u, v} := by rw [← htu', ← ht, htu]
    have hu : u ∈ ({u', v'} : Set S) := hset ▸ .inl rfl
    have hv : v ∈ ({u', v'} : Set S) := hset ▸ .inr rfl
    rcases hu with rfl | hu
    · rcases hv with rfl | hv
      · exact absurd rfl huv
      · rw [mem_singleton_iff.mp hv]
        exact hL'
    · have hu' : u = v' := hu
      subst hu'
      rcases hv with rfl | hv
      · exact GraphMinor.GM11.IsLineWithEnds.symm hL'
      · exact absurd (mem_singleton_iff.mp hv).symm huv
  have hcap : closure f ∩ closure f' ⊆ {u, v} := by
    rintro x ⟨hx, hx'⟩
    by_cases hxf : x ∈ f
    · by_cases hxf' : x ∈ f'
      · exact absurd (arcComp_eq_of_mem hf hf' hxf hxf') hne
      · have hxt : x ∈ tilde f' := ⟨hx', hxf'⟩
        rw [← ht] at hxt
        rw [← htu]
        exact hxt
    · rw [← htu]
      exact ⟨hx, hxf⟩
  have hO := isOArc_union hL hL₂ hcap
  have hBc : IsClosed (discBd (closure c₀)) := (isCompact_of_isOArc hdisc.isOArc_discBd).isClosed
  obtain ⟨φ⟩ := id hdisc.isOArc_discBd
  have heq := oarc_eq φ hO (union_subset (closure_minimal hB hBc) (closure_minimal hB' hBc))
  obtain ⟨w₀, hw₀, hwu, hwv⟩ : ∃ w₀ ∈ tilde c₀, w₀ ≠ u ∧ w₀ ≠ v := by
    by_contra hn
    push Not at hn
    have hsub : tilde c₀ ⊆ {u, v} := fun x hx => by
      by_cases hxu : x = u
      · exact .inl hxu
      · exact .inr (hn x hx hxu)
    have := ncard_le_ncard hsub (toFinite _)
    have h2 := ncard_pair huv
    omega
  have hwV : w₀ ∈ Γ.V := Γ.tilde_subset_V hc₀ hw₀
  have hwt : ∀ {g}, g ∈ arcComponentsIn (Γ.skU \ Γ.V) → tilde g = {u, v} → w₀ ∉ closure g := by
    intro g hg htg hw
    have : w₀ ∈ tilde g := ⟨hw, fun h => (hg.2.1 h).2 hwV⟩
    rw [htg] at this
    rcases this with h | h
    · exact hwu h
    · exact hwv h
  have hwF : w₀ ∈ closure f ∪ closure f' := heq ▸ hT' hw₀
  rcases hwF with h | h
  · exact hwt hf htu h
  · exact hwt hf' (ht ▸ htu) h
end Boundary
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface GraphMinor.GM11
variable {X : Type} [TopologicalSpace X] [T2Space X]
theorem order_helper {I₀ I₁ I₂ : Set unitInterval} (h₀ : I₀.OrdConnected) (h₂ : I₂.OrdConnected) (h0 : 0 ∈ I₀)
    (h01 : Disjoint I₀ I₁) (h12 : Disjoint I₁ I₂) {p₁ p₂ x₂ : unitInterval} (hp₁ : p₁ ∈ I₁) (hp₂ : p₂ ∈ I₂)
    (hlt : p₁ < p₂) (hx₂ : x₂ ∈ I₀) (hcl : x₂ ∈ closure I₂) : False := by
  have hp₁₀ : p₁ ∉ I₀ := fun h => disjoint_left.mp h01 h hp₁
  have hx : x₂ < p₁ := by
    refine lt_of_not_ge fun hle => hp₁₀ (h₀.out h0 hx₂ ⟨?_, hle⟩)
    exact unitInterval.nonneg p₁
  obtain ⟨q, hq, hqI⟩ := mem_closure_iff.mp hcl (Iio p₁) isOpen_Iio hx
  exact disjoint_left.mp h12 hp₁ (h₂.out hqI hp₂ ⟨le_of_lt hq, le_of_lt hlt⟩)
theorem order_three {I₀ I₁ I₂ : Set unitInterval} (h₀ : I₀.OrdConnected) (h₁ : I₁.OrdConnected)
    (h₂ : I₂.OrdConnected) (h0 : 0 ∈ I₀) (h01 : Disjoint I₀ I₁) (h02 : Disjoint I₀ I₂)
    (h12 : Disjoint I₁ I₂) (hn₁ : I₁.Nonempty) (hn₂ : I₂.Nonempty) {x₁ x₂ : unitInterval} (hx₁ : x₁ ∈ I₀)
    (hc₁ : x₁ ∈ closure I₁) (hx₂ : x₂ ∈ I₀) (hc₂ : x₂ ∈ closure I₂) : False := by
  obtain ⟨p₁, hp₁⟩ := hn₁
  obtain ⟨p₂, hp₂⟩ := hn₂
  rcases lt_trichotomy p₁ p₂ with h | h | h
  · exact order_helper h₀ h₂ h0 h01 h12 hp₁ hp₂ h hx₂ hc₂
  · exact disjoint_left.mp h12 hp₁ (h ▸ hp₂)
  · exact order_helper h₀ h₁ h0 h02 h12.symm hp₂ hp₁ h hx₁ hc₁
theorem preimage_ordConnected {φ : unitInterval → X} (hφ : IsEmbedding φ) {A : Set X} (hA : IsPreconnected A)
    (hAr : A ⊆ range φ) : (φ ⁻¹' A).OrdConnected := by
  have h : IsPreconnected (φ ⁻¹' A) := by
    rw [← hφ.isInducing.isPreconnected_image, image_preimage_eq_of_subset hAr]
    exact hA
  exact h.ordConnected
theorem mem_closure_preimage {φ : unitInterval → X} (hφ : IsEmbedding φ) {A : Set X} (hAr : A ⊆ range φ) {t : unitInterval}
    (ht : φ t ∈ closure A) : t ∈ closure (φ ⁻¹' A) := by
  rw [hφ.closure_eq_preimage_closure_image, image_preimage_eq_of_subset hAr]
  exact ht
theorem eq_image_Ioo {φ : unitInterval → X} (hφ : IsEmbedding φ) {e : Set X} (he : IsPreconnected e)
    (hr : e ⊆ range φ) {a b : unitInterval} (hab : a < b) (ht : tilde e = {φ a, φ b}) : e = φ '' Ioo a b := by
  have hI := preimage_ordConnected hφ he hr
  have ha : φ a ∈ tilde e := ht ▸ .inl rfl
  have hb : φ b ∈ tilde e := ht ▸ .inr rfl
  have hca := mem_closure_preimage hφ hr ha.1
  have hcb := mem_closure_preimage hφ hr hb.1
  have hmem : ∀ {x}, a < x → x < b → x ∈ φ ⁻¹' e := by
    intro x hax hxb
    obtain ⟨q, hq, hqI⟩ := mem_closure_iff.mp hca (Iio x) isOpen_Iio hax
    obtain ⟨q', hq', hqI'⟩ := mem_closure_iff.mp hcb (Ioi x) isOpen_Ioi hxb
    exact hI.out hqI hqI' ⟨le_of_lt hq, le_of_lt hq'⟩
  refine Subset.antisymm (fun y hy => ?_) (image_subset_iff.mpr fun x hx => hmem hx.1 hx.2)
  obtain ⟨t, rfl⟩ := hr hy
  refine ⟨t, ⟨?_, ?_⟩, rfl⟩
  · by_contra hn
    have hle : t ≤ a := not_lt.mp hn
    obtain ⟨q, hq, hqI⟩ := mem_closure_iff.mp hcb (Ioi a) isOpen_Ioi hab
    exact ha.2 (hI.out hy hqI ⟨hle, le_of_lt hq⟩)
  · by_contra hn
    have hle : b ≤ t := not_lt.mp hn
    obtain ⟨q, hq, hqI⟩ := mem_closure_iff.mp hca (Iio b) isOpen_Iio hab
    exact hb.2 (hI.out hqI hy ⟨le_of_lt hq, hle⟩)
theorem isClosed_of_cuffLine {L : Set X} {a b : X} (h : IsLineWithEnds L a b) : IsClosed L := by
  obtain ⟨g, -, -⟩ := h
  have : CompactSpace L := g.compactSpace
  exact (isCompact_iff_compactSpace.mpr this).isClosed
theorem exists_line_emb {L : Set X} {a b : X} (h : IsLineWithEnds L a b) :
    ∃ φ : unitInterval → X, IsEmbedding φ ∧ range φ = L ∧ φ 0 = a ∧ φ 1 = b := by
  obtain ⟨g, h0, h1⟩ := h
  refine ⟨fun t => (g t).1, IsEmbedding.subtypeVal.comp g.isEmbedding, ?_, h0, h1⟩
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact (g t).2
  · intro hx
    exact ⟨g.symm ⟨x, hx⟩, by simp⟩
theorem line_filled {L f : Set X} {a b : X} (hL : IsLineWithEnds L a b) (hf : IsPreconnected f)
    (hfL : f ⊆ L) (ha : a ∈ closure f) (hb : b ∈ closure f) {x : X} (hx : x ∈ L) (hxa : x ≠ a)
    (hxb : x ≠ b) : x ∈ f := by
  obtain ⟨φ, hφ, hr, h0, h1⟩ := exists_line_emb hL
  subst h0 h1
  have hfr : f ⊆ range φ := hr ▸ hfL
  have hI := preimage_ordConnected hφ hf hfr
  have hca := mem_closure_preimage hφ hfr ha
  have hcb := mem_closure_preimage hφ hfr hb
  obtain ⟨t, rfl⟩ : x ∈ range φ := hr ▸ hx
  have ht0 : 0 < t := lt_of_le_of_ne (unitInterval.nonneg t) fun h => hxa (h ▸ rfl)
  have ht1 : t < 1 := lt_of_le_of_ne (unitInterval.le_one t) fun h => hxb (h ▸ rfl)
  obtain ⟨q, hq, hqI⟩ := mem_closure_iff.mp hca (Iio t) isOpen_Iio ht0
  obtain ⟨q', hq', hqI'⟩ := mem_closure_iff.mp hcb (Ioi t) isOpen_Ioi ht1
  exact hI.out hqI hqI' ⟨le_of_lt hq, le_of_lt hq'⟩
theorem exists_rest_line {F f : Set X} {a b : X} (hF : IsOArc F) (hab : a ≠ b)
    (hf : IsPreconnected f) (hfF : f ⊆ F) (hcl : closure f ⊆ F) (ht : tilde f = {a, b}) :
    ∃ L, IsLineWithEnds L a b ∧ F \ f ⊆ L ∧ L ⊆ F ∧ Disjoint L f := by
  have ha : a ∈ tilde f := ht ▸ .inl rfl
  have hb : b ∈ tilde f := ht ▸ .inr rfl
  obtain ⟨A₁, A₂, h₁, h₂, hU, hI⟩ := hF.lines (hcl ha.1) (hcl hb.1) hab
  have hnot : ∀ {x}, x ∈ f → x ∉ ({a, b} : Set X) := fun {x} hxf hx => by
    rw [← ht] at hx
    exact hx.2 hxf
  have hmain : ∀ {A₁ A₂ : Set X}, IsLineWithEnds A₁ a b → IsLineWithEnds A₂ a b → F = A₁ ∪ A₂ →
      A₁ ∩ A₂ = {a, b} → f ⊆ A₁ → F \ f ⊆ A₂ ∧ A₂ ⊆ F ∧ Disjoint A₂ f := by
    intro A₁ A₂ h₁ h₂ hU hI hsub
    refine ⟨fun x hx => ?_, hU ▸ subset_union_right, disjoint_left.mpr fun x hx hxf =>
      hnot hxf (hI ▸ ⟨hsub hxf, hx⟩)⟩
    rcases (hU ▸ hx.1 : x ∈ A₁ ∪ A₂) with h | h
    · by_cases hxa : x = a
      · obtain ⟨g, h0, -⟩ := h₂
        exact hxa ▸ h0 ▸ (g 0).2
      by_cases hxb : x = b
      · obtain ⟨g, -, h0⟩ := h₂
        exact hxb ▸ h0 ▸ (g 1).2
      exact absurd (line_filled h₁ hf hsub ha.1 hb.1 h hxa hxb) hx.2
    · exact h
  have hsub : f ⊆ A₁ ∪ A₂ := hU ▸ hfF
  have hcase := (isPreconnected_closed_iff.mp hf) A₁ A₂ (isClosed_of_cuffLine h₁) (isClosed_of_cuffLine h₂) hsub
  by_cases hA : (f ∩ A₁).Nonempty
  · by_cases hB : (f ∩ A₂).Nonempty
    · obtain ⟨x, hxf, hx⟩ := hcase hA hB
      exact absurd (hI ▸ hx) (hnot hxf)
    · refine ⟨A₂, h₂, hmain h₁ h₂ hU.symm hI fun x hx => ?_⟩
      rcases hsub hx with h | h
      · exact h
      · exact absurd ⟨x, hx, h⟩ hB
  · refine ⟨A₁, h₁, hmain h₂ h₁ (by rw [← hU, union_comm]) (by rw [inter_comm, hI]) fun x hx => ?_⟩
    rcases hsub hx with h | h
    · exact absurd ⟨x, hx, h⟩ hA
    · exact h
theorem exists_notMem_closure {F f : Set X} {a b : X} (hF : IsOArc F) (hab : a ≠ b)
    (hf : IsPreconnected f) (hfF : f ⊆ F) (hcl : closure f ⊆ F) (ht : tilde f = {a, b}) :
    ∃ p ∈ F, p ∉ closure f := by
  obtain ⟨L, hL, -, hLF, hd⟩ := exists_rest_line hF hab hf hfF hcl ht
  obtain ⟨φ, hφ, hr, h0, h1⟩ := exists_line_emb hL
  let m : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hm : φ m ∈ L := hr ▸ mem_range_self m
  refine ⟨φ m, hLF hm, fun hc => ?_⟩
  have htl : φ m ∉ tilde f := by
    rw [ht]
    rintro (h | h)
    · have := hφ.injective (h.trans h0.symm)
      have h' := congrArg Subtype.val this
      norm_num [m] at h'
    · have := hφ.injective (h.trans h1.symm)
      have h' := congrArg Subtype.val this
      norm_num [m] at h'
  exact disjoint_left.mp hd hm (by_contra fun h => htl ⟨hc, h⟩)
theorem no_three_arcs_aux {F A f₁ f₂ f₃ : Set X} {a b : X} (hF : IsOArc F) (hab : a ≠ b)
    (hA : IsPreconnected A) (hAF : A ⊆ F) (h₁ : IsPreconnected f₁) (h₂ : IsPreconnected f₂)
    (h₃ : IsPreconnected f₃) (hn₁ : f₁.Nonempty) (hn₂ : f₂.Nonempty)
    (hF₁ : f₁ ⊆ F) (hF₂ : f₂ ⊆ F) (hF₃ : f₃ ⊆ F) (hcl₃ : closure f₃ ⊆ F)
    (hd₁ : Disjoint A f₁) (hd₂ : Disjoint A f₂) (hd₃ : Disjoint A f₃)
    (h12 : Disjoint f₁ f₂) (h13 : Disjoint f₁ f₃) (h23 : Disjoint f₂ f₃)
    (hc₁ : (closure f₁ ∩ A).Nonempty) (hc₂ : (closure f₂ ∩ A).Nonempty)
    (ht : tilde f₃ = {a, b}) (haA : a ∈ A) : False := by
  obtain ⟨L, hL, hrest, -, -⟩ := exists_rest_line hF hab h₃ hF₃ hcl₃ ht
  obtain ⟨φ, hφ, hr, h0, -⟩ := exists_line_emb hL
  have hsub : ∀ {B : Set X}, B ⊆ F → Disjoint B f₃ → B ⊆ range φ := fun hB hd x hx =>
    hr ▸ hrest ⟨hB hx, disjoint_left.mp hd hx⟩
  have hA' := hsub hAF hd₃
  have h₁' := hsub hF₁ h13
  have h₂' := hsub hF₂ h23
  have himg : ∀ {B C : Set X}, Disjoint B C → Disjoint (φ ⁻¹' B) (φ ⁻¹' C) := fun h => h.preimage φ
  have hne : ∀ {B : Set X}, B.Nonempty → B ⊆ range φ → (φ ⁻¹' B).Nonempty := by
    rintro B ⟨x, hx⟩ h
    obtain ⟨t, rfl⟩ := h hx
    exact ⟨t, hx⟩
  obtain ⟨x₁, hx₁, hxA₁⟩ := hc₁
  obtain ⟨x₂, hx₂, hxA₂⟩ := hc₂
  obtain ⟨s₁, rfl⟩ := hA' hxA₁
  obtain ⟨s₂, rfl⟩ := hA' hxA₂
  exact order_three (preimage_ordConnected hφ hA hA') (preimage_ordConnected hφ h₁ h₁')
    (preimage_ordConnected hφ h₂ h₂') (by change φ 0 ∈ A; rw [h0]; exact haA) (himg hd₁) (himg hd₂)
    (himg h12) (hne hn₁ h₁') (hne hn₂ h₂') hxA₁ (mem_closure_preimage hφ h₁' hx₁) hxA₂
    (mem_closure_preimage hφ h₂' hx₂)
theorem no_three_arcs {F A f₁ f₂ f₃ : Set X} {a b : X} (hF : IsOArc F) (hab : a ≠ b)
    (hA : IsPreconnected A) (hAF : A ⊆ F) (h₁ : IsPreconnected f₁) (h₂ : IsPreconnected f₂)
    (h₃ : IsPreconnected f₃) (hn₁ : f₁.Nonempty) (hn₂ : f₂.Nonempty)
    (hF₁ : f₁ ⊆ F) (hF₂ : f₂ ⊆ F) (hF₃ : f₃ ⊆ F) (hcl₃ : closure f₃ ⊆ F)
    (hd₁ : Disjoint A f₁) (hd₂ : Disjoint A f₂) (hd₃ : Disjoint A f₃)
    (h12 : Disjoint f₁ f₂) (h13 : Disjoint f₁ f₃) (h23 : Disjoint f₂ f₃)
    (hc₁ : (closure f₁ ∩ A).Nonempty) (hc₂ : (closure f₂ ∩ A).Nonempty)
    (ht : tilde f₃ = {a, b}) (hend : a ∈ A ∨ b ∈ A) : False := by
  rcases hend with h | h
  · exact no_three_arcs_aux hF hab hA hAF h₁ h₂ h₃ hn₁ hn₂ hF₁ hF₂ hF₃ hcl₃ hd₁ hd₂ hd₃ h12 h13 h23
      hc₁ hc₂ ht h
  · exact no_three_arcs_aux hF hab.symm hA hAF h₁ h₂ h₃ hn₁ hn₂ hF₁ hF₂ hF₃ hcl₃ hd₁ hd₂ hd₃ h12 h13
      h23 hc₁ hc₂ (by rw [ht, pair_comm]) h
section Angle
variable {Θ : Set X} (f : Circle ≃ₜ Θ)
theorem exists_cuff_angle {Y : Type} [TopologicalSpace Y] {g : Y → X} (hg : Continuous g) (hgΘ : ∀ y, g y ∈ Θ)
    {α : ℝ} (hp : ∀ y, g y ≠ cuffPoint f α) :
    ∃ θ : Y → ℝ, Continuous θ ∧ (∀ y, θ y ∈ Ioo α (α + 2 * Real.pi)) ∧ ∀ y, cuffPoint f (θ y) = g y := by
  let c : Y → Circle := fun y => f.symm ⟨g y, hgΘ y⟩
  have hc : Continuous c := f.symm.continuous.comp (hg.subtype_mk hgΘ)
  have hf : ∀ y, ((f (c y)).1 : X) = g y := fun y => by simp [c]
  let u : Y → Circle := fun y => c y * Circle.exp (-(α + Real.pi))
  have hu : Continuous u := hc.mul continuous_const
  have hcu : ∀ y, Circle.exp (α + Real.pi) * u y = c y := fun y => by
    simp only [u, Circle.exp_neg]
    rw [mul_comm, mul_assoc, inv_mul_cancel, mul_one]
  have harg : ∀ y, Complex.arg (u y) ≠ Real.pi := by
    intro y h
    have h1 : Circle.exp (Complex.arg (u y)) = u y := Circle.exp_arg _
    rw [h] at h1
    have h2 : c y = Circle.exp α := by
      rw [← hcu y, ← h1, ← Circle.exp_add]
      exact Circle.exp_eq_exp.mpr ⟨1, by push_cast; ring⟩
    exact hp y (by rw [← hf y, h2]; rfl)
  refine ⟨fun y => α + Real.pi + Complex.arg (u y), ?_, fun y => ⟨?_, ?_⟩, fun y => ?_⟩
  · refine continuous_const.add (continuous_iff_continuousAt.mpr fun y => ?_)
    have hs : (u y : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff_arg.mpr ⟨harg y, Circle.coe_ne_zero _⟩
    exact ContinuousAt.comp (g := Complex.arg) (f := fun y => ((u y : Circle) : ℂ)) (Complex.continuousAt_arg hs)
      (continuous_subtype_val.comp hu).continuousAt
  · linarith [Complex.neg_pi_lt_arg (u y : ℂ)]
  · linarith [lt_of_le_of_ne (Complex.arg_le_pi (u y : ℂ)) (harg y)]
  · change (f (Circle.exp _)).1 = g y
    rw [Circle.exp_add, Circle.exp_arg, hcu y]
    exact hf y
theorem angle_inj {α s t : ℝ} (hs : s ∈ Ioo α (α + 2 * Real.pi)) (ht : t ∈ Ioo α (α + 2 * Real.pi))
    (h : cuffPoint f s = cuffPoint f t) : s = t :=
  cuffPoint_injOn f le_rfl ⟨hs.1.le, hs.2⟩ ⟨ht.1.le, ht.2⟩ h
omit [T2Space X] in
theorem image_Ioo_angle {θ : unitInterval → ℝ} (hc : Continuous θ) (hm : StrictMono θ) {g : unitInterval → X}
    (hg : ∀ t, cuffPoint f (θ t) = g t) {a b : unitInterval} (hab : a ≤ b) :
    g '' Ioo a b = cuffPoint f '' Ioo (θ a) (θ b) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨θ x, ⟨hm hx.1, hm hx.2⟩, hg x⟩
  · rintro ⟨w, hw, rfl⟩
    have hconn : IsPreconnected (Icc a b) := ordConnected_Icc.isPreconnected
    obtain ⟨x, hx, rfl⟩ := hconn.intermediate_value (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
      hc.continuousOn ⟨hw.1.le, hw.2.le⟩
    have h1 : a ≠ x := fun h => hw.1.ne (by rw [h])
    have h2 : x ≠ b := fun h => hw.2.ne (by rw [h])
    exact ⟨x, ⟨lt_of_le_of_ne hx.1 h1, lt_of_le_of_ne hx.2 h2⟩, (hg x).symm⟩
theorem precedes_of_dirAgrees {s e e' : Set X} {γs γe γe' : List X} (hs : closure s ⊆ Θ) {p : X}
    (hpΘ : p ∈ Θ) (hp : p ∉ closure s) (hd : DirAgrees s γs e γe) (hd' : DirAgrees s γs e' γe')
    (he : IsPreconnected e) (he' : IsPreconnected e')
    (ht : ∀ a b, γe.head? = some a → γe.getLast? = some b → tilde e = {a, b})
    (ht' : ∀ a b, γe'.head? = some a → γe'.getLast? = some b → tilde e' = {a, b})
    {n n' : X} (hn : γe.head? = some n) (hn' : γe'.head? = some n')
    (hpre : ImmediatelyPrecedes f n e) : ImmediatelyPrecedes f n' e' := by
  obtain ⟨g, t₁, t₂, ht12, hes, h0, h1, ha, hb⟩ := hd
  obtain ⟨g', t₃, t₄, ht34, hes', h0', h1', ha', hb'⟩ := hd'
  have hpi := Real.pi_pos
  obtain ⟨α, hα⟩ : ∃ α, cuffPoint f α = p := by
    refine ⟨Complex.arg (f.symm ⟨p, hpΘ⟩), ?_⟩
    change (f (Circle.exp _)).1 = p
    rw [Circle.exp_arg]
    simp
  let φ : unitInterval → X := fun t => (g t).1
  let φ' : unitInterval → X := fun t => (g' t).1
  have hφ : IsEmbedding φ := IsEmbedding.subtypeVal.comp g.isEmbedding
  have hφ' : IsEmbedding φ' := IsEmbedding.subtypeVal.comp g'.isEmbedding
  have hrange : ∀ {g₀ : unitInterval ≃ₜ closure s}, s ⊆ range fun t => (g₀ t).1 := by
    intro g₀ x hx
    exact ⟨g₀.symm ⟨x, subset_closure hx⟩, by simp⟩
  obtain ⟨θ, hθc, hθr, hθ⟩ := exists_cuff_angle f hφ.continuous (fun t => hs (g t).2) (α := α)
    fun t h => hp (by rw [← hα, ← h]; exact (g t).2)
  obtain ⟨θ', hθc', hθr', hθ'⟩ := exists_cuff_angle f hφ'.continuous (fun t => hs (g' t).2) (α := α)
    fun t h => hp (by rw [← hα, ← h]; exact (g' t).2)
  have hinj : Function.Injective θ := fun x y h => hφ.injective (by rw [← hθ, ← hθ, h])
  have hinj' : Function.Injective θ' := fun x y h => hφ'.injective (by rw [← hθ', ← hθ', h])
  have he0 : θ 0 = θ' 0 := by
    refine angle_inj f (hθr _) (hθr' _) ?_
    rw [hθ, hθ']
    exact Option.some.inj (h0.symm.trans h0')
  have he1 : θ 1 = θ' 1 := by
    refine angle_inj f (hθr _) (hθr' _) ?_
    rw [hθ, hθ']
    exact Option.some.inj (h1.symm.trans h1')
  have h01 : (0 : unitInterval) < 1 := by
    change ((0 : ℝ)) < 1
    exact one_pos
  have hn₀ : n = φ t₁ := Option.some.inj (hn.symm.trans ha)
  have hn₀' : n' = φ' t₃ := Option.some.inj (hn'.symm.trans ha')
  have heq : e = φ '' Ioo t₁ t₂ := eq_image_Ioo hφ he (hes.trans hrange) ht12 (ht _ _ ha hb)
  have heq' : e' = φ' '' Ioo t₃ t₄ := eq_image_Ioo hφ' he' (hes'.trans hrange) ht34 (ht' _ _ ha' hb')
  have hup : StrictMono θ := by
    refine (Continuous.strictMono_of_inj hθc hinj).resolve_right fun hanti => ?_
    obtain ⟨t₀, t₁', hlt, -, hc, heq₀⟩ := hpre
    have hc' : cuffPoint f t₀ = cuffPoint f (θ t₁) := by rw [hc, hθ, hn₀]
    obtain ⟨m, hm⟩ := cuffPoint_eq f hc'
    have hy := hθr t₁
    set ε := min (t₁' - t₀) (α + 2 * Real.pi - θ t₁) / 2 with hε
    have hm₁ : min (t₁' - t₀) (α + 2 * Real.pi - θ t₁) ≤ t₁' - t₀ := min_le_left _ _
    have hm₂ : min (t₁' - t₀) (α + 2 * Real.pi - θ t₁) ≤ α + 2 * Real.pi - θ t₁ := min_le_right _ _
    have hm₃ : 0 < min (t₁' - t₀) (α + 2 * Real.pi - θ t₁) :=
      lt_min (by linarith) (by linarith [hy.2])
    have hz : cuffPoint f (t₀ + ε) ∈ e := by
      rw [heq₀]
      exact ⟨_, ⟨by linarith, by linarith⟩, rfl⟩
    rw [heq] at hz
    obtain ⟨x, hx, hxe⟩ := hz
    have hshift : t₀ + ε = (θ t₁ + ε) + m * (2 * Real.pi) := by rw [hm]; ring
    have hzz : cuffPoint f (θ x) = cuffPoint f (θ t₁ + ε) := by
      rw [hθ, hxe, hshift, cuffPoint_shift]
    have hle : θ x < θ t₁ := hanti hx.1
    have := angle_inj f (hθr x) ⟨by linarith [hy.1], by linarith⟩ hzz
    linarith
  have hup' : StrictMono θ' := by
    refine (Continuous.strictMono_of_inj hθc' hinj').resolve_right fun hanti => ?_
    have h₁ := hup h01
    have h₂ := hanti h01
    rw [he0, he1] at h₁
    exact lt_asymm h₁ h₂
  refine ⟨θ' t₃, θ' t₄, hup' ht34, ?_, ?_, ?_⟩
  · linarith [(hθr' t₃).1, (hθr' t₄).2]
  · rw [hθ', hn₀']
  · rw [heq']
    exact image_Ioo_angle f hθc' hup' hθ' ht34.le
end Angle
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

end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface GraphMinor.GM11
theorem preconnected_image {α β : Type} {G : SimpleGraph α} {H : SimpleGraph β} {X : Set α} {Y : Set β}
    (φ : α → β) (h : (G.induce X).Preconnected) (hs : Y = φ '' X)
    (hadj : ∀ a ∈ X, ∀ b ∈ X, G.Adj a b → H.Adj (φ a) (φ b)) : (H.induce Y).Preconnected := by
  subst hs
  rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
  let ψ : G.induce X →g H.induce (φ '' X) :=
    { toFun := fun x => ⟨φ x.1, x.1, x.2, rfl⟩
      map_rel' := fun {x y} h => hadj _ x.2 _ y.2 h }
  exact (h ⟨a, ha⟩ ⟨b, hb⟩).map ψ
variable {S Shat : Type} [TopologicalSpace S] [T2Space S] [TopologicalSpace Shat] [T2Space Shat]
  {cap : IsCappedSurface S Shat} {Γ : Painting S} {D : Drawing Shat}
section Induced
variable {T : Type} [TopologicalSpace T] [T2Space T] (G : Drawing T)
noncomputable def indDrawing (X : Set T) : Drawing T := G.span X {e | e ∈ G.E ∧ tilde e ⊆ X}
theorem indDrawing_V {X : Set T} (hX : X ⊆ G.V) : (indDrawing G X).V = X := by
  rw [indDrawing, Drawing.span_V]
  refine Subset.antisymm (union_subset inter_subset_left (iUnion₂_subset ?_)) fun x hx => .inl ⟨hx, hX hx⟩
  rintro e ⟨he, -⟩ x hx
  have h : x ∈ tilde e := tilde_eq_inter_V G he.1 ▸ hx
  exact he.2 h
theorem indDrawing_E (X : Set T) : (indDrawing G X).E = {e | e ∈ G.E ∧ tilde e ⊆ X} := by
  rw [indDrawing, Drawing.span_E]
  exact inter_eq_left.mpr fun e he => he.1
theorem indDrawing_sub {X : Set T} (hX : X ⊆ G.V) : (indDrawing G X).IsSubdrawing G := by
  refine ⟨by rw [indDrawing_V G hX]; exact hX, ?_⟩
  rw [indDrawing_E G]
  exact fun e he => he.1
theorem indDrawing_adj (hl : LoopFree G) {X : Set T} (hX : X ⊆ G.V) {a b : T} (ha : a ∈ X) (hb : b ∈ X)
    (h : G.adj.Adj a b) : (indDrawing G X).adj.Adj a b := by
  obtain ⟨hne, -, -, e, he, hae, hbe⟩ := h
  obtain ⟨u, v, -, ht, -⟩ := hl e he
  refine ⟨hne, by rw [indDrawing_V G hX]; exact ha, by rw [indDrawing_V G hX]; exact hb, e, ?_, hae, hbe⟩
  rw [indDrawing_E G]
  refine ⟨he, ?_⟩
  have hsub : tilde e ⊆ {a, b} := by
    rw [ht] at hae hbe ⊢
    rintro x (rfl | rfl)
    · rcases hae with rfl | h
      · exact .inl rfl
      · rcases hbe with rfl | h'
        · exact .inr rfl
        · exact absurd (h.trans (mem_singleton_iff.mp h').symm) hne
    · rcases hae with h | h
      · rcases hbe with h' | h'
        · exact absurd (h.trans h'.symm) hne
        · exact .inr (mem_singleton_iff.mp h').symm
      · exact .inl (mem_singleton_iff.mp h).symm
  rintro x hx
  rcases hsub hx with rfl | rfl
  · exact ha
  · exact hb
end Induced
section Sk
theorem sk_of_edge (Γ : Painting S) {e : Set S} (he : e ∈ Γ.E) (h2 : (tilde e).ncard = 2) :
    e ∈ arcComponentsIn (Γ.skU \ Γ.V) := by
  have hsub : e ⊆ Γ.skU \ Γ.V := fun x hx =>
    ⟨Or.inl (Or.inr (mem_iUnion₂.2 ⟨e, ⟨he, h2⟩, hx⟩)), (he.2.1 hx).2⟩
  obtain ⟨f, hf, hef⟩ := exists_arcComp_superset he.2.2.1 hsub
  obtain ⟨c, hc, hfc⟩ := exists_arcComp_superset hf.2.2.1
    (hf.2.1.trans (sdiff_subset_sdiff_left Γ.skU_subset))
  obtain ⟨x, hx⟩ := he.2.2.1.nonempty
  obtain rfl := arcComp_eq_of_mem hc he (hfc (hef hx)) hx
  exact (Subset.antisymm hef hfc) ▸ hf
theorem tilde_emb (hS : IsSurface S) (cap : IsCappedSurface S Shat) (e : Set S) :
    tilde (cap.emb '' e) = cap.emb '' tilde e := by
  rw [tilde, tilde, image_sdiff cap.isEmbedding.injective, (cap.isClosedEmbedding hS).closure_image_eq]
theorem sk_adj_of (hS : IsSurface S) (hD : IsSkHat cap Γ D) {a b : S} (h : Γ.skAdj.Adj a b) :
    D.adj.Adj (cap.emb a) (cap.emb b) := by
  obtain ⟨hne, ha, hb, c, hc, hac, hbc⟩ := h
  refine ⟨fun h => hne (cap.isEmbedding.injective h), hD.hV ▸ mem_image_of_mem _ ha,
    hD.hV ▸ mem_image_of_mem _ hb, ?_⟩
  have hend : ∃ f ∈ arcComponentsIn (Γ.skU \ Γ.V), a ∈ tilde f ∧ b ∈ tilde f := by
    rcases Γ.size_cases hc with h2 | h3
    · exact ⟨c, sk_of_edge Γ hc h2, hac, hbc⟩
    · obtain ⟨f, hf, -, -, ht⟩ := exists_sk_boundary Γ hc h3 hac hbc hne
      exact ⟨f, hf, ht ▸ .inl rfl, ht ▸ .inr rfl⟩
  obtain ⟨f, hf, haf, hbf⟩ := hend
  refine ⟨cap.emb '' f, (hD.edge_iff hS).mpr ⟨f, hf, rfl⟩, ?_, ?_⟩
  · rw [tilde_emb hS]
    exact mem_image_of_mem _ haf
  · rw [tilde_emb hS]
    exact mem_image_of_mem _ hbf
theorem adj_sk_of (hS : IsSurface S) (hD : IsSkHat cap Γ D) {a b : S}
    (h : D.adj.Adj (cap.emb a) (cap.emb b)) : Γ.skAdj.Adj a b := by
  obtain ⟨hne, ha, hb, e, he, hae, hbe⟩ := h
  obtain ⟨f, hf, rfl⟩ := (hD.edge_iff hS).mp he
  rw [tilde_emb hS] at hae hbe
  have ha' : a ∈ tilde f := by
    obtain ⟨x, hx, h⟩ := hae
    rwa [← cap.isEmbedding.injective h]
  have hb' : b ∈ tilde f := by
    obtain ⟨x, hx, h⟩ := hbe
    rwa [← cap.isEmbedding.injective h]
  obtain ⟨u, v, -, -, htV, -⟩ := Γ.sk_line hf
  have hneq : a ≠ b := fun h => hne (congrArg _ h)
  rcases Γ.sk_cases hf with ⟨hfE, -⟩ | ⟨c, hc, -, hfc, -⟩
  · exact ⟨hneq, htV ha', htV hb', f, hfE, ha', hb'⟩
  · have htil : ∀ {x}, x ∈ tilde f → x ∈ tilde c := fun {x} hx =>
      ⟨closure_mono hfc hx.1, fun h => Γ.disjoint_V hc h (htV hx)⟩
    exact ⟨hneq, htV ha', htV hb', c, hc, htil ha', htil hb'⟩
end Sk
section Tau
variable {Γ₁ Γ₂ : Painting S} {σv : S → Set S} {σe : Set S → Set S}
theorem exists_tau_edge (h : IsInflation Γ₁ Γ₂ σv σe) {e₀ : Set S}
    (he : e₀ ∈ arcComponentsIn (Γ₁.skU \ Γ₁.V)) :
    ∃ e' ∈ arcComponentsIn (Γ₂.skU \ Γ₂.V), (∀ a ∈ tilde e', ∃ x ∈ tilde e₀, a ∈ σv x) ∧
      (∀ x ∈ tilde e₀, ∃ a ∈ tilde e', a ∈ σv x) ∧
      ((e₀ ∈ Γ₁.E ∧ e' = σe e₀) ∨ ∃ c ∈ Γ₁.E, e₀ ⊆ c ∧ e₀ ⊆ discBd (closure c) ∧ e' ⊆ σe c ∧ (tilde c).ncard = 3) := by
  rcases Γ₁.sk_cases he with ⟨hE, h2⟩ | ⟨c, hc, h3, hsub, hdb⟩
  · obtain ⟨h₁, h₂⟩ := infl_ends h hE
    exact ⟨σe e₀, sk_of_edge Γ₂ (h.edge_mem _ hE) (by rw [h.edge_size _ hE, h2]), h₁, h₂, .inl ⟨hE, rfl⟩⟩
  · obtain ⟨u, v, huv, ht, htV, -⟩ := Γ₁.sk_line he
    have htil : ∀ {x}, x ∈ tilde e₀ → x ∈ tilde c := fun {x} hx =>
      ⟨closure_mono hsub hx.1, fun h' => Γ₁.disjoint_V hc h' (htV hx)⟩
    have hu : u ∈ tilde e₀ := ht ▸ .inl rfl
    have hv : v ∈ tilde e₀ := ht ▸ .inr rfl
    obtain ⟨-, h₂⟩ := infl_ends h hc
    obtain ⟨a, hat, ha⟩ := h₂ u (htil hu)
    obtain ⟨b, hbt, hb⟩ := h₂ v (htil hv)
    have hab : a ≠ b := fun hab =>
      disjoint_left.mp (h.vertex_disjoint u (htV hu) v (htV hv) huv) ha (hab ▸ hb)
    obtain ⟨f, hf, -, hfc, htf⟩ := exists_sk_boundary Γ₂ (h.edge_mem c hc)
      (by rw [h.edge_size _ hc, h3]) hat hbt hab
    refine ⟨f, hf, ?_, ?_, .inr ⟨c, hc, hsub, hdb, hfc, h3⟩⟩
    · rw [htf]
      rintro y (rfl | rfl)
      · exact ⟨u, hu, ha⟩
      · exact ⟨v, hv, hb⟩
    · rw [ht]
      rintro y (rfl | rfl)
      · exact ⟨a, htf ▸ .inl rfl, ha⟩
      · exact ⟨b, htf ▸ .inr rfl, hb⟩
theorem tau_inj (h : IsInflation Γ₁ Γ₂ σv σe) {e₁ e₂ e' : Set S}
    (he₁ : e₁ ∈ arcComponentsIn (Γ₁.skU \ Γ₁.V)) (he₂ : e₂ ∈ arcComponentsIn (Γ₁.skU \ Γ₁.V))
    (hne : e'.Nonempty)
    (h₁ : (∀ a ∈ tilde e', ∃ x ∈ tilde e₁, a ∈ σv x) ∧ (∀ x ∈ tilde e₁, ∃ a ∈ tilde e', a ∈ σv x) ∧
      ((e₁ ∈ Γ₁.E ∧ e' = σe e₁) ∨ ∃ c ∈ Γ₁.E, e₁ ⊆ c ∧ e₁ ⊆ discBd (closure c) ∧ e' ⊆ σe c ∧ (tilde c).ncard = 3))
    (h₂ : (∀ a ∈ tilde e', ∃ x ∈ tilde e₂, a ∈ σv x) ∧ (∀ x ∈ tilde e₂, ∃ a ∈ tilde e', a ∈ σv x) ∧
      ((e₂ ∈ Γ₁.E ∧ e' = σe e₂) ∨ ∃ c ∈ Γ₁.E, e₂ ⊆ c ∧ e₂ ⊆ discBd (closure c) ∧ e' ⊆ σe c ∧ (tilde c).ncard = 3)) :
    e₁ = e₂ := by
  obtain ⟨y, hy⟩ := hne
  have hsize : ∀ {e}, e ∈ arcComponentsIn (Γ₁.skU \ Γ₁.V) → (tilde e).ncard = 2 := fun {e} he => by
    obtain ⟨u, v, huv, ht, -, -⟩ := Γ₁.sk_line he
    rw [ht, ncard_pair huv]
  have hmix : ∀ {e c : Set S}, e ∈ arcComponentsIn (Γ₁.skU \ Γ₁.V) → e ∈ Γ₁.E → c ∈ Γ₁.E →
      y ∈ σe e → y ∈ σe c → (tilde c).ncard = 3 → False := by
    intro e c he hE hc hye hyc h3
    have h1 := arcComp_eq_of_mem (h.edge_mem _ hE) (h.edge_mem _ hc) hye hyc
    obtain rfl := h.edge_injOn hE hc h1
    rw [hsize he] at h3
    omega
  rcases h₁.2.2 with ⟨hE₁, rfl⟩ | ⟨c₁, hc₁, hs₁, hb₁, hy₁, h3₁⟩ <;>
    rcases h₂.2.2 with ⟨hE₂, heq⟩ | ⟨c₂, hc₂, hs₂, hb₂, hy₂, h3₂⟩
  · exact h.edge_injOn hE₁ hE₂ heq
  · exact (hmix he₁ hE₁ hc₂ hy (hy₂ hy) h3₂).elim
  · exact (hmix he₂ hE₂ hc₁ (heq ▸ hy) (hy₁ hy) h3₁).elim
  · have h1 := arcComp_eq_of_mem (h.edge_mem _ hc₁) (h.edge_mem _ hc₂) (hy₁ hy) (hy₂ hy)
    obtain rfl := h.edge_injOn hc₁ hc₂ h1
    have hVs : ∀ {e}, e ∈ arcComponentsIn (Γ₁.skU \ Γ₁.V) → tilde e ⊆ Γ₁.V := fun {e} he => by
      obtain ⟨u, v, -, -, htV, -⟩ := Γ₁.sk_line he
      exact htV
    have hsub : ∀ {e e''}, e ∈ arcComponentsIn (Γ₁.skU \ Γ₁.V) → e'' ∈ arcComponentsIn (Γ₁.skU \ Γ₁.V) →
        (∀ x ∈ tilde e, ∃ a ∈ tilde e', a ∈ σv x) → (∀ a ∈ tilde e', ∃ x ∈ tilde e'', a ∈ σv x) →
        tilde e ⊆ tilde e'' := by
      intro e e'' hee hee'' hA hB x hx
      obtain ⟨a, hat, ha⟩ := hA x hx
      obtain ⟨w, hw, haw⟩ := hB a hat
      by_cases hxw : x = w
      · exact hxw ▸ hw
      · exact absurd haw (disjoint_left.mp (h.vertex_disjoint x (hVs hee hx) w (hVs hee'' hw) hxw) ha)
    have ht : tilde e₁ = tilde e₂ :=
      Subset.antisymm (hsub he₁ he₂ h₁.2.1 h₂.1) (hsub he₂ he₁ h₂.2.1 h₁.1)
    exact sk_boundary_unique Γ₁ hc₁ h3₁ he₁ he₂ hb₁ hb₂ ht
theorem exists_enlargement (hS : IsSurface S) {D₁ D₂ : Drawing Shat} (hD₁ : IsSkHat cap Γ₁ D₁)
    (hD₂ : IsSkHat cap Γ₂ D₂) (hl₂ : LoopFree D₂) (h : IsInflation Γ₁ Γ₂ σv σe) :
    ∃ (τv : Shat → Drawing Shat) (τe : Set Shat → Set Shat), IsEnlargement D₁ D₂ τv τe ∧
      (∀ e ∈ Γ₁.E, (tilde e).ncard = 2 → τe (cap.emb '' e) = cap.emb '' σe e) ∧
      ∀ v ∈ Γ₁.V, (τv (cap.emb v)).V = cap.emb '' σv v := by
  classical
  have hinj := cap.isEmbedding.injective
  have hE := fun e₀ (he : e₀ ∈ arcComponentsIn (Γ₁.skU \ Γ₁.V)) => exists_tau_edge h he
  choose! τ₀ hτ using hE
  let σh : Shat → Set Shat := fun x => {a | ∃ v, cap.emb v = x ∧ a ∈ cap.emb '' σv v}
  have hσh : ∀ v, σh (cap.emb v) = cap.emb '' σv v := by
    intro v
    ext a
    constructor
    · rintro ⟨w, hw, ha⟩
      rwa [← hinj hw]
    · exact fun ha => ⟨v, rfl, ha⟩
  have hsub : ∀ v ∈ Γ₁.V, σh (cap.emb v) ⊆ D₂.V := fun v hv => by
    rw [hσh, hD₂.hV]
    exact image_mono (h.vertex_subset v hv)
  have hVemb : ∀ {x}, x ∈ D₁.V → ∃ v ∈ Γ₁.V, cap.emb v = x := fun {x} hx => by
    rw [hD₁.hV] at hx
    exact hx
  let τe : Set Shat → Set Shat := fun e => cap.emb '' τ₀ (cap.emb ⁻¹' e)
  have hτe : ∀ e, τe (cap.emb '' e) = cap.emb '' τ₀ e := fun e => by
    change cap.emb '' τ₀ (cap.emb ⁻¹' (cap.emb '' e)) = _
    rw [preimage_image_eq _ hinj]
  have hVw : ∀ {e₀}, e₀ ∈ arcComponentsIn (Γ₁.skU \ Γ₁.V) → tilde e₀ ⊆ Γ₁.V := fun {e₀} he => by
    obtain ⟨u, v, -, -, htV, -⟩ := Γ₁.sk_line he
    exact htV
  refine ⟨fun x => indDrawing D₂ (σh x), τe, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro e he
    obtain ⟨e₀, he₀, rfl⟩ := (hD₁.edge_iff hS).mp he
    rw [hτe]
    exact (hD₂.edge_iff hS).mpr ⟨_, (hτ e₀ he₀).1, rfl⟩
  · intro e₁ he₁ e₂ he₂ heq
    obtain ⟨c₁, hc₁, rfl⟩ := (hD₁.edge_iff hS).mp he₁
    obtain ⟨c₂, hc₂, rfl⟩ := (hD₁.edge_iff hS).mp he₂
    change τe _ = τe _ at heq
    rw [hτe, hτe] at heq
    have heq' := hinj.image_injective heq
    have h₂ := (hτ c₂ hc₂).2
    rw [← heq'] at h₂
    rw [tau_inj h hc₁ hc₂ (hτ c₁ hc₁).1.2.2.1.nonempty (hτ c₁ hc₁).2 h₂]
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := hVemb hx
    exact indDrawing_sub D₂ (hsub v hv)
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := hVemb hx
    rw [indDrawing_V D₂ (hsub v hv), hσh]
    exact (h.vertex_nonempty v hv).image _
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := hVemb hx
    change ((indDrawing D₂ (σh (cap.emb v))).adj.induce (indDrawing D₂ (σh (cap.emb v))).V).Preconnected
    rw [indDrawing_V D₂ (hsub v hv)]
    refine preconnected_image cap.emb (h.vertex_connected v hv) (hσh v) fun a ha b hb hab => ?_
    have hmem : ∀ {y}, y ∈ σv v → cap.emb y ∈ σh (cap.emb v) := fun hy => by
      rw [hσh]
      exact mem_image_of_mem _ hy
    exact indDrawing_adj D₂ hl₂ (hsub v hv) (hmem ha) (hmem hb) (sk_adj_of hS hD₂ hab)
  · intro x₁ hx₁ x₂ hx₂ hne
    obtain ⟨v₁, hv₁, rfl⟩ := hVemb hx₁
    obtain ⟨v₂, hv₂, rfl⟩ := hVemb hx₂
    change Disjoint (indDrawing D₂ _).V (indDrawing D₂ _).V
    rw [indDrawing_V D₂ (hsub v₁ hv₁), indDrawing_V D₂ (hsub v₂ hv₂), hσh, hσh]
    exact (disjoint_image_iff hinj).mpr
      (h.vertex_disjoint v₁ hv₁ v₂ hv₂ fun h' => hne (congrArg _ h'))
  · intro e he x hx
    obtain ⟨e₀, he₀, rfl⟩ := (hD₁.edge_iff hS).mp he
    obtain ⟨v, hv, rfl⟩ := hVemb hx
    change ((indDrawing D₂ _).V ∩ tilde (τe _)).Nonempty ↔ _
    rw [indDrawing_V D₂ (hsub v hv), hτe, hσh, tilde_emb hS, tilde_emb hS, ← image_inter hinj,
      image_nonempty, hinj.mem_set_image]
    obtain ⟨-, h₁, h₂, -⟩ := hτ e₀ he₀
    constructor
    · rintro ⟨a, ha, hat⟩
      obtain ⟨y, hy, hay⟩ := h₁ a hat
      by_cases hvy : v = y
      · exact hvy ▸ hy
      · exact absurd hay (disjoint_left.mp (h.vertex_disjoint v hv y (hVw he₀ hy) hvy) ha)
    · intro hvt
      obtain ⟨a, hat, ha⟩ := h₂ v hvt
      exact ⟨a, ha, hat⟩
  · intro e he h2
    rw [hτe]
    have hk := sk_of_edge Γ₁ he h2
    rcases (hτ e hk).2.2.2 with ⟨-, h'⟩ | ⟨c, hc, hsubc, -, -, h3⟩
    · rw [h']
    · obtain ⟨x, hx⟩ := he.2.2.1.nonempty
      obtain rfl := arcComp_eq_of_mem he hc hx (hsubc hx)
      omega
  · intro v hv
    exact (indDrawing_V D₂ (hsub v hv)).trans (hσh v)
end Tau
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface GraphMinor.GM11
variable {S : Type} [TopologicalSpace S] [T2Space S]
theorem sub_cuff {Θ C : Set S} (hΘ : Θ ∈ cuffs S) (hC : IsPreconnected C) (hb : C ⊆ bd S)
    (hm : (C ∩ Θ).Nonempty) : C ⊆ Θ := by
  obtain ⟨x, hxC, hxΘ⟩ := hm
  obtain ⟨z, -, rfl⟩ := hΘ
  rw [connectedComponentIn_eq hxΘ]
  exact hC.subset_connectedComponentIn hxC hb
theorem cuff_sub_bd {Θ : Set S} (hΘ : Θ ∈ cuffs S) : Θ ⊆ bd S := by
  obtain ⟨z, -, rfl⟩ := hΘ
  exact connectedComponentIn_subset _ _
theorem edge_preconnected (Γ : Painting S) {e : Set S} (he : e ∈ Γ.E) : IsPreconnected e :=
  he.2.2.1.isConnected.isPreconnected
theorem edge_sub_cuff (Γ : Painting S) {Θ e : Set S} (hΘ : Θ ∈ cuffs S) (he : e ∈ Γ.E)
    (hm : (e ∩ Θ).Nonempty) : e ⊆ Θ ∧ (tilde e).ncard = 2 := by
  obtain ⟨x, hxe, hxΘ⟩ := hm
  obtain ⟨h2, hb⟩ := Γ.border_edge e he ⟨x, hxe, cuff_sub_bd hΘ hxΘ⟩
  exact ⟨sub_cuff hΘ (edge_preconnected Γ he) hb ⟨x, hxe, hxΘ⟩, h2⟩
theorem exists_first_edge (Γ : Painting S) {Θ L : Set S} (hΘ : Θ ∈ cuffs S) (hLΘ : L ⊆ Θ) {v w : S}
    (hL : IsLineWithEnds L v w) (hvw : v ≠ w) (hv : v ∈ Γ.V) (hw : w ∈ Γ.V) :
    ∃ e ∈ Γ.E, e ⊆ Θ ∧ v ∈ tilde e ∧ (e ∩ L).Nonempty := by
  obtain ⟨φ, hφ, hr, h0, h1⟩ := exists_line_emb hL
  have hT : (φ ⁻¹' Γ.V \ {0}).Finite := (Γ.finite_V.preimage hφ.injective.injOn).subset sdiff_subset
  have h10 : (1 : unitInterval) ≠ 0 := one_ne_zero
  have hone : (1 : unitInterval) ∈ φ ⁻¹' Γ.V \ {0} := ⟨show φ 1 ∈ Γ.V by rw [h1]; exact hw, h10⟩
  obtain ⟨t₀, ht₀, hmin⟩ := Set.exists_min_image _ id hT ⟨1, hone⟩
  have hpos : (0 : ℝ) < t₀ := lt_of_le_of_ne t₀.2.1 fun h => ht₀.2 (Subtype.ext h.symm)
  let ψ : ℝ → S := fun x => φ (projIcc 0 1 zero_le_one x)
  have hψ : Continuous ψ := hφ.continuous.comp continuous_projIcc
  have hval : ∀ {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) t₀), ψ x = φ ⟨x, hx.1.le, hx.2.le.trans t₀.2.2⟩ :=
    fun {x} hx => congrArg φ (projIcc_of_mem _ ⟨hx.1.le, hx.2.le.trans t₀.2.2⟩)
  have hpc : IsPathConnected (ψ '' Ioo (0 : ℝ) t₀) :=
    ((convex_Ioo _ _).isPathConnected (nonempty_Ioo.mpr hpos)).image hψ
  have hinΘ : ψ '' Ioo (0 : ℝ) t₀ ⊆ Θ := by
    rintro _ ⟨x, -, rfl⟩
    exact hLΘ (hr ▸ mem_range_self _)
  have hsub : ψ '' Ioo (0 : ℝ) t₀ ⊆ Γ.U \ Γ.V := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨Γ.bd_subset (cuff_sub_bd hΘ (hinΘ ⟨x, hx, rfl⟩)), fun hV => ?_⟩
    rw [hval hx] at hV
    have hmem : (⟨x, hx.1.le, hx.2.le.trans t₀.2.2⟩ : unitInterval) ∈ φ ⁻¹' Γ.V \ {0} :=
      ⟨hV, fun h => hx.1.ne' (congrArg Subtype.val h)⟩
    exact absurd (hmin _ hmem) (not_le.mpr hx.2)
  obtain ⟨e, he, hsupe⟩ := exists_arcComp_superset hpc hsub
  obtain ⟨y, hy⟩ := nonempty_Ioo.mpr hpos
  have hye : ψ y ∈ e := hsupe ⟨y, hy, rfl⟩
  have hyL : ψ y ∈ L := hr ▸ mem_range_self _
  have hyΘ : ψ y ∈ Θ := hLΘ hyL
  refine ⟨e, he, (edge_sub_cuff Γ hΘ he ⟨_, hye, hyΘ⟩).1, ⟨?_, fun h => Γ.disjoint_V he h hv⟩, _, hye, hyL⟩
  have hcl : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) t₀) := by
    rw [closure_Ioo hpos.ne]
    exact ⟨le_rfl, hpos.le⟩
  have h2 := image_closure_subset_closure_image hψ (mem_image_of_mem ψ hcl)
  have h3 : ψ 0 = v := by
    change φ (projIcc 0 1 zero_le_one 0) = v
    rw [projIcc_left]
    exact h0
  rw [h3] at h2
  exact closure_mono hsupe h2
theorem two_edges_at (hS : IsSurface S) (Γ : Painting S) {Θ : Set S} (hΘ : Θ ∈ cuffs S) {v : S}
    (hv : v ∈ Γ.V) (hvΘ : v ∈ Θ) :
    ∃ e₁ ∈ Γ.E, ∃ e₂ ∈ Γ.E, e₁ ≠ e₂ ∧ e₁ ⊆ Θ ∧ e₂ ⊆ Θ ∧ v ∈ tilde e₁ ∧ v ∈ tilde e₂ := by
  have hO : IsOArc Θ := (cuff_statement S hS).2.2 Θ hΘ
  have hcΘ : IsClosed Θ := hO.isCompact.isClosed
  obtain ⟨f⟩ := id hO
  obtain ⟨e, he, heΘ, -⟩ := exists_edge_on_cuff Γ ⟨Θ, hΘ⟩ f
  obtain ⟨x, hxe⟩ := he.2.2.1.nonempty
  have h2 := (edge_sub_cuff Γ hΘ he ⟨x, hxe, heΘ hxe⟩).2
  obtain ⟨w, hwt, hwv⟩ := exists_ne_of_one_lt_ncard (show 1 < (tilde e).ncard by omega) v
  have hwΘ : w ∈ Θ := closure_minimal heΘ hcΘ hwt.1
  have hwV : w ∈ Γ.V := Γ.tilde_subset_V he hwt
  obtain ⟨A₁, A₂, h₁, h₂, hU, hI⟩ := hO.lines hvΘ hwΘ hwv.symm
  have hA₁ : A₁ ⊆ Θ := hU ▸ subset_union_left
  have hA₂ : A₂ ⊆ Θ := hU ▸ subset_union_right
  obtain ⟨e₁, he₁, hs₁, ht₁, hm₁⟩ := exists_first_edge Γ hΘ hA₁ h₁ hwv.symm hv hwV
  obtain ⟨e₂, he₂, hs₂, ht₂, hm₂⟩ := exists_first_edge Γ hΘ hA₂ h₂ hwv.symm hv hwV
  refine ⟨e₁, he₁, e₂, he₂, ?_, hs₁, hs₂, ht₁, ht₂⟩
  rintro rfl
  obtain ⟨y, hye, hy⟩ := (isPreconnected_closed_iff.mp (edge_preconnected Γ he₁)) A₁ A₂
    (isClosed_of_cuffLine h₁) (isClosed_of_cuffLine h₂) (hU ▸ hs₁) hm₁ hm₂
  rw [hI] at hy
  rcases hy with rfl | rfl
  · exact Γ.disjoint_V he₁ hye hv
  · exact Γ.disjoint_V he₁ hye hwV
def Mixed (Y f : Set S) : Prop := (tilde f ∩ Y).Nonempty ∧ ¬ tilde f ⊆ Y
variable {Γ₁ Γ₂ : Painting S} {ℓ : S → Set S} {σe : Set S → Set S}
theorem mixed_image (h : IsInflation Γ₁ Γ₂ ℓ σe) {e : Set S} (he : e ∈ Γ₁.E) (h2 : (tilde e).ncard = 2)
    {v : S} (hv : v ∈ Γ₁.V) (hvt : v ∈ tilde e) : Mixed (ℓ v) (σe e) := by
  obtain ⟨-, hends⟩ := infl_ends h he
  obtain ⟨a, hat, ha⟩ := hends v hvt
  obtain ⟨y, hyt, hyv⟩ := exists_ne_of_one_lt_ncard (show 1 < (tilde e).ncard by omega) v
  obtain ⟨b, hbt, hb⟩ := hends y hyt
  refine ⟨⟨a, hat, ha⟩, fun hsub => ?_⟩
  exact disjoint_left.mp (h.vertex_disjoint y (Γ₁.tilde_subset_V he hyt) v hv hyv) hb (hsub hbt)
theorem cuff_cover (hS : IsSurface S) (h : IsInflation Γ₁ Γ₂ ℓ σe)
    (hthree : ∀ Θ ∈ cuffs S, ∀ v ∈ Γ₁.V, ∀ f₁ ∈ Γ₂.E, ∀ f₂ ∈ Γ₂.E, ∀ f₃ ∈ Γ₂.E, f₁ ≠ f₂ → f₁ ≠ f₃ →
      f₂ ≠ f₃ → f₁ ⊆ Θ → f₂ ⊆ Θ → f₃ ⊆ Θ → Mixed (ℓ v) f₁ → Mixed (ℓ v) f₂ → Mixed (ℓ v) f₃ → False)
    (hmove : ∀ e ∈ Γ₁.E, ∀ Θ ∈ cuffs S, (e ∩ Θ).Nonempty → σe e ⊆ Θ)
    {Θ f : Set S} (hΘ : Θ ∈ cuffs S) (hf : f ∈ Γ₂.E) (hfΘ : f ⊆ Θ) :
    (∃ v ∈ Γ₁.V, tilde f ⊆ ℓ v) ∨ ∃ e ∈ Γ₁.E, (e ∩ Θ).Nonempty ∧ f = σe e := by
  classical
  have hO : IsOArc Θ := (cuff_statement S hS).2.2 Θ hΘ
  have hcΘ : IsClosed Θ := hO.isCompact.isClosed
  have hclo : ∀ {g : Set S}, g ⊆ Θ → closure g ⊆ Θ := fun hg => closure_minimal hg hcΘ
  have hsize₂ : ∀ {g}, g ∈ Γ₂.E → g ⊆ Θ → (tilde g).ncard = 2 := fun {g} hg hgΘ => by
    obtain ⟨x, hx⟩ := hg.2.2.1.nonempty
    exact (edge_sub_cuff Γ₂ hΘ hg ⟨x, hx, hgΘ hx⟩).2
  have hmeet : ∀ {e : Set S}, e ∈ Γ₁.E → e ⊆ Θ → (e ∩ Θ).Nonempty := fun {e} he heΘ => by
    obtain ⟨x, hx⟩ := he.2.2.1.nonempty
    exact ⟨x, hx, heΘ hx⟩
  have hCY : ∀ v ∈ Γ₁.V, v ∈ Θ → ∀ g ∈ Γ₂.E, g ⊆ Θ → Mixed (ℓ v) g →
      ∃ e ∈ Γ₁.E, e ⊆ Θ ∧ v ∈ tilde e ∧ g = σe e := by
    intro v hv hvΘ g hg hgΘ hmix
    obtain ⟨e₁, he₁, e₂, he₂, hne, hs₁, hs₂, ht₁, ht₂⟩ := two_edges_at hS Γ₁ hΘ hv hvΘ
    by_cases h₁ : g = σe e₁
    · exact ⟨e₁, he₁, hs₁, ht₁, h₁⟩
    by_cases h₂ : g = σe e₂
    · exact ⟨e₂, he₂, hs₂, ht₂, h₂⟩
    have hz₁ := (edge_sub_cuff Γ₁ hΘ he₁ (hmeet he₁ hs₁)).2
    have hz₂ := (edge_sub_cuff Γ₁ hΘ he₂ (hmeet he₂ hs₂)).2
    exact (hthree Θ hΘ v hv _ (h.edge_mem _ he₁) _ (h.edge_mem _ he₂) g hg
      (fun heq => hne (h.edge_injOn he₁ he₂ heq)) (Ne.symm h₁) (Ne.symm h₂)
      (hmove e₁ he₁ Θ hΘ (hmeet he₁ hs₁)) (hmove e₂ he₂ Θ hΘ (hmeet he₂ hs₂)) hgΘ
      (mixed_image h he₁ hz₁ hv ht₁) (mixed_image h he₂ hz₂ hv ht₂) hmix).elim
  let Y : Set S := {a | a ∈ Γ₂.V ∧ a ∈ Θ ∧ ∃ v ∈ Γ₁.V, v ∈ Θ ∧ a ∈ ℓ v}
  have hclosed : ∀ g ∈ Γ₂.E, g ⊆ Θ → ∀ a ∈ tilde g, a ∈ Y → ∀ b ∈ tilde g, b ∈ Y := by
    rintro g hg hgΘ a hat ⟨-, -, v, hv, hvΘ, ha⟩ b hbt
    have hbV := Γ₂.tilde_subset_V hg hbt
    have hbΘ := hclo hgΘ hbt.1
    by_cases hb : b ∈ ℓ v
    · exact ⟨hbV, hbΘ, v, hv, hvΘ, hb⟩
    obtain ⟨e, he, heΘ, -, rfl⟩ := hCY v hv hvΘ g hg hgΘ ⟨⟨a, hat, ha⟩, fun hs => hb (hs hbt)⟩
    obtain ⟨y, hyt, hby⟩ := (infl_ends h he).1 b hbt
    exact ⟨hbV, hbΘ, y, Γ₁.tilde_subset_V he hyt, hclo heΘ hyt.1, hby⟩
  have hYne : Y.Nonempty := by
    obtain ⟨c⟩ := id hO
    obtain ⟨e, he, heΘ, -⟩ := exists_edge_on_cuff Γ₁ ⟨Θ, hΘ⟩ c
    have heΘ' : e ⊆ Θ := heΘ
    have h2 := (edge_sub_cuff Γ₁ hΘ he (hmeet he heΘ')).2
    obtain ⟨v, hvt⟩ : (tilde e).Nonempty := nonempty_of_ncard_ne_zero (by omega)
    have hvV := Γ₁.tilde_subset_V he hvt
    obtain ⟨a, hat, ha⟩ := (infl_ends h he).2 v hvt
    have hE := h.edge_mem e he
    exact ⟨a, Γ₂.tilde_subset_V hE hat, hclo (hmove e he Θ hΘ (hmeet he heΘ')) hat.1, v, hvV,
      hclo heΘ' hvt.1, ha⟩
  have hYsub : Y ⊆ Γ₂.V := fun a ha => ha.1
  have hall : ∀ a ∈ Γ₂.V, a ∈ Θ → a ∈ Y := by
    intro a₀ ha₀ ha₀Θ
    by_contra hnot
    let P : Set S → Prop := fun g => (tilde g ∩ Y).Nonempty
    have hF : {g | g ∈ Γ₂.E ∧ g ⊆ Θ}.Finite := Γ₂.finite_edges.subset fun g hg => hg.1
    let Z₁ : Set S := Y ∪ ⋃ g ∈ {g | g ∈ {g | g ∈ Γ₂.E ∧ g ⊆ Θ} ∧ P g}, closure g
    let Z₂ : Set S := ((Γ₂.V ∩ Θ) \ Y) ∪ ⋃ g ∈ {g | g ∈ {g | g ∈ Γ₂.E ∧ g ⊆ Θ} ∧ ¬ P g}, closure g
    have hc₁ : IsClosed Z₁ := (Γ₂.finite_V.subset hYsub).isClosed.union
      ((hF.subset fun g hg => hg.1).isClosed_biUnion fun _ _ => isClosed_closure)
    have hc₂ : IsClosed Z₂ := (Γ₂.finite_V.subset fun a ha => ha.1.1).isClosed.union
      ((hF.subset fun g hg => hg.1).isClosed_biUnion fun _ _ => isClosed_closure)
    have hcover : Θ ⊆ Z₁ ∪ Z₂ := by
      intro x hxΘ
      by_cases hxV : x ∈ Γ₂.V
      · by_cases hxY : x ∈ Y
        · exact .inl (.inl hxY)
        · exact .inr (.inl ⟨⟨hxV, hxΘ⟩, hxY⟩)
      · have hm : x ∈ Γ₂.U \ Γ₂.V := ⟨Γ₂.bd_subset (cuff_sub_bd hΘ hxΘ), hxV⟩
        obtain ⟨g, hg, hxg⟩ := exists_arcComp_superset (isPathConnected_singleton x)
          (singleton_subset_iff.mpr hm)
        have hgΘ := (edge_sub_cuff Γ₂ hΘ hg ⟨x, hxg rfl, hxΘ⟩).1
        by_cases hPg : P g
        · exact .inl (.inr (mem_iUnion₂.2 ⟨g, ⟨⟨hg, hgΘ⟩, hPg⟩, subset_closure (hxg rfl)⟩))
        · exact .inr (.inr (mem_iUnion₂.2 ⟨g, ⟨⟨hg, hgΘ⟩, hPg⟩, subset_closure (hxg rfl)⟩))
    have hne₁ : (Θ ∩ Z₁).Nonempty := by
      obtain ⟨y, hy⟩ := hYne
      exact ⟨y, hy.2.1, .inl hy⟩
    have hne₂ : (Θ ∩ Z₂).Nonempty := ⟨a₀, ha₀Θ, .inl ⟨⟨ha₀, ha₀Θ⟩, hnot⟩⟩
    have hconn : IsPreconnected Θ := by
      obtain ⟨c⟩ := id hO
      have : ConnectedSpace (Θ : Set S) := c.surjective.connectedSpace c.continuous
      exact isPreconnected_iff_preconnectedSpace.mpr inferInstance
    obtain ⟨z, -, hz₁, hz₂⟩ := (isPreconnected_closed_iff.mp hconn) Z₁ Z₂ hc₁ hc₂ hcover hne₁ hne₂
    have hvert : ∀ {g}, g ∈ Γ₂.E → z ∈ closure g → z ∉ g → z ∈ tilde g := fun _ hc hn => ⟨hc, hn⟩
    rcases hz₁ with hzY | hz₁ <;> rcases hz₂ with hzo | hz₂
    · exact hzo.2 hzY
    · obtain ⟨g, ⟨⟨hgE, -⟩, hPg⟩, hzg⟩ := mem_iUnion₂.1 hz₂
      exact hPg ⟨z, ⟨hzg, fun hin => Γ₂.disjoint_V hgE hin hzY.1⟩, hzY⟩
    · obtain ⟨g, ⟨⟨hgE, hgΘ⟩, a, hat, haY⟩, hzg⟩ := mem_iUnion₂.1 hz₁
      have hzt : z ∈ tilde g := ⟨hzg, fun hin => Γ₂.disjoint_V hgE hin hzo.1.1⟩
      exact hzo.2 (hclosed g hgE hgΘ a hat haY z hzt)
    · obtain ⟨g, ⟨⟨hgE, hgΘ⟩, a, hat, haY⟩, hzg⟩ := mem_iUnion₂.1 hz₁
      obtain ⟨g', ⟨⟨hgE', hgΘ'⟩, hPg'⟩, hzg'⟩ := mem_iUnion₂.1 hz₂
      by_cases hzV : z ∈ Γ₂.V
      · have hzt : z ∈ tilde g := ⟨hzg, fun hin => Γ₂.disjoint_V hgE hin hzV⟩
        have hzt' : z ∈ tilde g' := ⟨hzg', fun hin => Γ₂.disjoint_V hgE' hin hzV⟩
        exact hPg' ⟨z, hzt', hclosed g hgE hgΘ a hat haY z hzt⟩
      · have hin : ∀ {g : Set S}, g ∈ Γ₂.E → z ∈ closure g → z ∈ g := fun {g} hg hc =>
          by_contra fun hn => hzV (Γ₂.tilde_subset_V hg ⟨hc, hn⟩)
        obtain rfl := arcComp_eq_of_mem hgE hgE' (hin hgE hzg) (hin hgE' hzg')
        exact hPg' ⟨a, hat, haY⟩
  have h2 := hsize₂ hf hfΘ
  obtain ⟨a, hat⟩ : (tilde f).Nonempty := nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨-, -, v, hv, hvΘ, ha⟩ := hall a (Γ₂.tilde_subset_V hf hat) (hclo hfΘ hat.1)
  by_cases hsub : tilde f ⊆ ℓ v
  · exact .inl ⟨v, hv, hsub⟩
  · obtain ⟨e, he, heΘ, -, rfl⟩ := hCY v hv hvΘ f hf hfΘ ⟨⟨a, hat, ha⟩, hsub⟩
    exact .inr ⟨e, he, hmeet he heΘ, rfl⟩
end GraphMinor.GM19
end
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface GM11
section
end
def Theorem66Statement : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S], IsSurface S → ConnectedSpace S → bd S = ∅ →
    ∃ k : ℕ, ∀ G G' : Drawing S, G.IsGM19Drawing → G'.IsGM19Drawing → G.IsBlock → G'.IsBlock → (k : ℕ∞) < G.rep →
      ∀ (σv : S → Drawing S) (σe : Set S → Set S), IsEnlargement G G' σv σe →
        ∃ σv' : S → Drawing S, IsEnlargement G G' σv' σe ∧ (∀ v ∈ G.V, (σv v).IsSubdrawing (σv' v)) ∧
          (⋃ v ∈ G.V, (σv' v).V) = G'.V ∧ (∀ v ∈ G.V, ∀ e ∈ G'.E, tilde e ⊆ (σv' v).V → e ∈ (σv' v).E) ∧
          ∀ r ∈ G'.regions, ∀ v ∈ G.V, ((GM19.Drawing.adj ((σv' v).interSet (closure r))).induce ((σv' v).interSet (closure r)).V).Preconnected
end GraphMinor.GM19
end

class GrowthInput : Prop where
  growth : GraphMinor.GM19.Theorem66Statement
variable [gi : GrowthInput]
include gi
section
namespace GraphMinor.GM19
open Set Topology GraphMinor.Surface GraphMinor.GM11

variable {S Shat : Type} [TopologicalSpace S] [T2Space S] [TopologicalSpace Shat] [T2Space Shat]
  {cap : IsCappedSurface S Shat} {Γ : Painting S} {D : Drawing Shat}
theorem cuffDisc_mem_regions (hS : IsSurface S) (hD : IsSkHat cap Γ D) {Θ : Set S} (hΘ : Θ ∈ cuffs S) :
    cap.cuffDisc Θ ∈ D.regions := by
  have hnotR : ∀ {Θ' : Set S} {x : Shat}, Θ' ∈ cuffs S → x ∈ cap.cuffDisc Θ' → x ∉ range cap.emb := by
    intro Θ' x hΘ' hx
    have : x ∈ (range cap.emb)ᶜ := by
      rw [cap.compl_eq]
      exact mem_iUnion₂.2 ⟨Θ', hΘ', hx⟩
    exact this
  obtain ⟨x, hx⟩ : (cap.cuffDisc Θ).Nonempty := by
    obtain ⟨z, hz, hz'⟩ := id hΘ
    have hzΘ : z ∈ Θ := hz' ▸ mem_connectedComponentIn hz
    have hb : cap.emb z ∈ discBd (closure (cap.cuffDisc Θ)) := by
      rw [cap.cuffDisc_bd Θ hΘ]
      exact mem_image_of_mem _ hzΘ
    exact closure_nonempty_iff.mp ⟨_, Surface.discBd_subset _ hb⟩
  have hxU : x ∈ (Γ.hatU cap)ᶜ := by
    rintro ⟨y, -, rfl⟩
    exact hnotR hΘ hx (mem_range_self y)
  have hr : connectedComponentIn (Γ.hatU cap)ᶜ x ∈ Γ.hatRegions cap := ⟨x, hxU, rfl⟩
  have hxr := mem_connectedComponentIn hxU
  rcases hatRegion_cases hS cap Γ hr with h | ⟨Θ', hΘ', h⟩
  · exact absurd (h hxr) (hnotR hΘ hx)
  · have hxΘ' : x ∈ cap.cuffDisc Θ' := h ▸ hxr
    obtain rfl : Θ = Θ' := by
      by_contra hne
      exact disjoint_left.mp (cap.cuffDisc_disjoint Θ hΘ Θ' hΘ' hne) (subset_closure hx)
        (subset_closure hxΘ')
    rw [regions_eq_R]
    exact hD.hatRegion_mem_R hS (h ▸ hr)
theorem drawing_U_preconnected {T : Type} [TopologicalSpace T] [T2Space T] (G : Drawing T)
    (hne : G.V.Nonempty) (hends : ∀ e ∈ G.E, (tilde e).Nonempty)
    (h : (G.adj.induce G.V).Preconnected) : IsPreconnected G.U := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hcl : ∀ e ∈ G.E, IsPreconnected (closure e) := fun e he =>
    he.2.2.1.isConnected.isPreconnected.closure
  have key : ∀ {a b : G.V}, (G.adj.induce G.V).Walk a b →
      ∃ C, C ⊆ G.U ∧ a.1 ∈ C ∧ b.1 ∈ C ∧ IsPreconnected C := by
    intro a b w
    induction w with
    | @nil a =>
      exact ⟨{a.1}, singleton_subset_iff.mpr (G.V_subset_U a.2), rfl, rfl, isPreconnected_singleton⟩
    | @cons a c b hadj _ ih =>
      obtain ⟨C, hC, hc, hb, hpre⟩ := ih
      obtain ⟨-, -, -, e, he, hae, hce⟩ := hadj
      refine ⟨closure e ∪ C, union_subset (G.closure_subset_U he) hC, .inl hae.1, .inr hb, ?_⟩
      exact (hcl e he).union c.1 hce.1 hc hpre
  have hV : ∀ y (hy : y ∈ G.V), ∃ t, t ⊆ G.U ∧ x₀ ∈ t ∧ y ∈ t ∧ IsPreconnected t := fun y hy => by
    obtain ⟨w⟩ := h ⟨x₀, hx₀⟩ ⟨y, hy⟩
    exact key w
  refine isPreconnected_of_forall x₀ fun y hy => ?_
  by_cases hyV : y ∈ G.V
  · exact hV y hyV
  · obtain ⟨e, he, hye⟩ := exists_edge_of_mem G hy hyV
    obtain ⟨u, hu⟩ := hends e he
    have huV : u ∈ G.V := (tilde_eq_inter_V G he ▸ hu).2
    obtain ⟨C, hC, hx, hu', hpre⟩ := hV u huV
    exact ⟨C ∪ closure e, union_subset hC (G.closure_subset_U he), .inl hx, .inr (subset_closure hye),
      hpre.union u hu' hu.1 (hcl e he)⟩
section Three
variable {Γ₂ : Painting S}
theorem three_mixed (hS : IsSurface S) {D₂ : Drawing Shat} (hD₂ : IsSkHat cap Γ₂ D₂) (hl₂ : LoopFree D₂)
    {ρ : Drawing Shat} (hρ : ρ.IsSubdrawing D₂)
    (hconn : ∀ r ∈ D₂.regions,
      ((GM19.Drawing.adj (ρ.interSet (closure r))).induce (ρ.interSet (closure r)).V).Preconnected)
    {Θ : Set S} (hΘ : Θ ∈ cuffs S) {f₁ f₂ f₃ : Set S} (h₁ : f₁ ∈ Γ₂.E) (h₂ : f₂ ∈ Γ₂.E) (h₃ : f₃ ∈ Γ₂.E)
    (h12 : f₁ ≠ f₂) (h13 : f₁ ≠ f₃) (h23 : f₂ ≠ f₃) (hs₁ : f₁ ⊆ Θ) (hs₂ : f₂ ⊆ Θ) (hs₃ : f₃ ⊆ Θ)
    (hm₁ : Mixed (cap.emb ⁻¹' ρ.V) f₁) (hm₂ : Mixed (cap.emb ⁻¹' ρ.V) f₂)
    (hm₃ : Mixed (cap.emb ⁻¹' ρ.V) f₃) : False := by
  have hinj := cap.isEmbedding.injective
  have hClosed := cap.isClosedEmbedding hS
  have hO : IsOArc Θ := (cuff_statement S hS).2.2 Θ hΘ
  have hcΘ : IsClosed Θ := hO.isCompact.isClosed
  have hDisc := cap.cuffDisc_closedDisc Θ hΘ
  have hF : IsOArc (cap.emb '' Θ) := cap.cuffDisc_bd Θ hΘ ▸ hDisc.isOArc_discBd
  set r := cap.cuffDisc Θ with hrdef
  have hr : r ∈ D₂.regions := cuffDisc_mem_regions hS hD₂ hΘ
  set T := ρ.interSet (closure r) with hTdef
  have hclr : closure r = r ∪ cap.emb '' Θ := cap.closure_cuffDisc hS hΘ
  have hrU : ∀ {x}, x ∈ r → x ∉ D₂.U := by
    intro x hx hU
    rw [hD₂.hU] at hU
    obtain ⟨y, -, rfl⟩ := hU
    have : cap.emb y ∈ (range cap.emb)ᶜ := by
      rw [cap.compl_eq]
      exact mem_iUnion₂.2 ⟨Θ, hΘ, hx⟩
    exact this (mem_range_self y)
  have hρU : ρ.V ⊆ D₂.U := hρ.1.trans D₂.V_subset_U
  have hTE : ∀ e ∈ T.E, e ∈ ρ.E ∧ e ⊆ closure r := by
    intro e he
    rw [hTdef, Drawing.interSet, Drawing.span_E] at he
    exact he.1
  have hTV : ∀ x ∈ T.V, x ∈ ρ.V ∧ x ∈ closure r := by
    intro x hx
    rcases hx with hx | hx
    · exact ⟨hx.2, hx.1.2⟩
    · obtain ⟨e, ⟨he, -⟩, hxe⟩ := mem_iUnion₂.1 hx
      exact ⟨hxe.2, closure_minimal he.2 isClosed_closure hxe.1⟩
  have hin : ∀ {x}, x ∈ closure r → x ∈ D₂.U → x ∈ cap.emb '' Θ := by
    intro x hx hU
    rw [hclr] at hx
    exact hx.resolve_left fun h => hrU h hU
  have hTU : T.U ⊆ cap.emb '' Θ := by
    intro x hx
    by_cases hxV : x ∈ T.V
    · exact hin (hTV x hxV).2 (hρU (hTV x hxV).1)
    · obtain ⟨e, he, hxe⟩ := exists_edge_of_mem T hx hxV
      obtain ⟨heρ, hecl⟩ := hTE e he
      exact hin (hecl hxe) (D₂.closure_subset_U (hρ.2 heρ) (subset_closure hxe))
  have hedge : ∀ {f}, f ∈ Γ₂.E → f ⊆ Θ → cap.emb '' f ∈ D₂.E ∧ closure f ⊆ Θ := by
    intro f hf hfΘ
    obtain ⟨x, hx⟩ := hf.2.2.1.nonempty
    have h2 := (edge_sub_cuff Γ₂ hΘ hf ⟨x, hx, hfΘ hx⟩).2
    exact ⟨(hD₂.edge_iff hS).mpr ⟨f, sk_of_edge Γ₂ hf h2, rfl⟩, closure_minimal hfΘ hcΘ⟩
  have hdisj : ∀ {f}, f ∈ Γ₂.E → f ⊆ Θ → Mixed (cap.emb ⁻¹' ρ.V) f → Disjoint T.U (cap.emb '' f) := by
    intro f hf hfΘ hmix
    obtain ⟨hE, -⟩ := hedge hf hfΘ
    refine disjoint_left.mpr fun x hxT hxf => ?_
    have hxV : x ∉ D₂.V := (hE.2.1 hxf).2
    have hxTV : x ∉ T.V := fun h => hxV (hρ.1 (hTV x h).1)
    obtain ⟨e, he, hxe⟩ := exists_edge_of_mem T hxT hxTV
    have heρ := (hTE e he).1
    obtain rfl := arcComp_eq_of_mem (hρ.2 heρ) hE hxe hxf
    refine hmix.2 fun a ha => ?_
    have h' : cap.emb a ∈ tilde (cap.emb '' f) := by
      rw [tilde_emb hS]
      exact mem_image_of_mem _ ha
    rw [tilde_eq_inter_V ρ heρ] at h'
    exact h'.2
  have hend : ∀ {f}, f ∈ Γ₂.E → f ⊆ Θ → ∀ {a}, a ∈ tilde f ∩ cap.emb ⁻¹' ρ.V → cap.emb a ∈ T.V := by
    intro f hf hfΘ a ha
    have hab : cap.emb a ∈ cap.emb '' Θ := mem_image_of_mem _ ((hedge hf hfΘ).2 ha.1.1)
    have hmem : cap.emb a ∈ closure r := by
      rw [hclr]
      exact .inr hab
    exact .inl ⟨⟨ha.2, hmem⟩, ha.2⟩
  have hclose : ∀ {f}, f ∈ Γ₂.E → f ⊆ Θ → Mixed (cap.emb ⁻¹' ρ.V) f →
      (closure (cap.emb '' f) ∩ T.U).Nonempty := by
    intro f hf hfΘ hmix
    obtain ⟨a, ha⟩ := hmix.1
    refine ⟨cap.emb a, ?_, T.V_subset_U (hend hf hfΘ ha)⟩
    rw [hClosed.closure_image_eq]
    exact mem_image_of_mem _ ha.1.1
  have hpre : ∀ {f}, f ∈ Γ₂.E → IsPreconnected (cap.emb '' f) := fun hf =>
    (edge_preconnected Γ₂ hf).image _ cap.isEmbedding.continuous.continuousOn
  have hsubF : ∀ {f : Set S}, f ⊆ Θ → cap.emb '' f ⊆ cap.emb '' Θ := fun h => image_mono h
  have hdd : ∀ {f g}, f ∈ Γ₂.E → g ∈ Γ₂.E → f ≠ g → Disjoint (cap.emb '' f) (cap.emb '' g) := by
    intro f g hf hg hne
    refine (disjoint_image_iff hinj).mpr (disjoint_left.mpr fun x hxf hxg => hne ?_)
    exact arcComp_eq_of_mem hf hg hxf hxg
  obtain ⟨a₃, ha₃⟩ := hm₃.1
  have hTne : T.V.Nonempty := ⟨_, hend h₃ hs₃ ha₃⟩
  have hTconn : IsPreconnected T.U := by
    refine drawing_U_preconnected T hTne (fun e he => ?_) (hconn r hr)
    obtain ⟨u, v, -, ht, -⟩ := hl₂ e (hρ.2 (hTE e he).1)
    exact ht ▸ ⟨u, .inl rfl⟩
  obtain ⟨x, hx⟩ := h₃.2.2.1.nonempty
  have h2₃ := (edge_sub_cuff Γ₂ hΘ h₃ ⟨x, hx, hs₃ hx⟩).2
  obtain ⟨u, v, huv, ht⟩ := ncard_eq_two.mp h2₃
  have htA : tilde (cap.emb '' f₃) = {cap.emb u, cap.emb v} := by
    rw [tilde_emb hS, ht, image_pair]
  have hendA : cap.emb u ∈ T.U ∨ cap.emb v ∈ T.U := by
    have hA := T.V_subset_U (hend h₃ hs₃ ha₃)
    have ha : a₃ ∈ ({u, v} : Set S) := ht ▸ ha₃.1
    rcases ha with rfl | rfl
    · exact .inl hA
    · exact .inr hA
  exact no_three_arcs hF (fun h => huv (hinj h)) hTconn hTU (hpre h₁) (hpre h₂) (hpre h₃)
    (h₁.2.2.1.nonempty.image _) (h₂.2.2.1.nonempty.image _) (hsubF hs₁) (hsubF hs₂) (hsubF hs₃)
    (by rw [hClosed.closure_image_eq]; exact image_mono (hedge h₃ hs₃).2) (hdisj h₁ hs₁ hm₁)
    (hdisj h₂ hs₂ hm₂) (hdisj h₃ hs₃ hm₃) (hdd h₁ h₂ h12) (hdd h₁ h₃ h13) (hdd h₂ h₃ h23)
    (hclose h₁ hs₁ hm₁) (hclose h₂ hs₂ hm₂) htA hendA
end Three
omit [T2Space S] in
theorem tilde_of_march (Γ : Painting S) {e : Set S} (he : e ∈ Γ.E) (h2 : (tilde e).ncard = 2) {a b : S}
    (ha : (Γ.γ e).head? = some a) (hb : (Γ.γ e).getLast? = some b) : tilde e = {a, b} := by
  have hlen : (Γ.γ e).length = 2 := by rw [Γ.length_γ he, h2]
  obtain ⟨x, y, hxy⟩ := List.length_eq_two.mp hlen
  rw [hxy] at ha hb
  simp only [List.head?_cons, Option.some.injEq, List.getLast?_cons_cons, List.getLast?_singleton] at ha hb
  subst ha hb
  rw [← Γ.γ_set e he, hxy]
  ext z
  simp
theorem theorem_6_2_of_6_6  : Theorem62Statement := by
  classical
  intro S Shat _ _ _ _ cap hS
  haveI := cap.connected
  obtain ⟨k, hk⟩ := GrowthInput.growth Shat cap.isSurface cap.connected cap.bd_empty
  refine ⟨k + 1, ?_⟩
  intro Φ Γ₁ Γ₂ rad hf₁ hf₂ hn σv σe hσ hresp
  have hinj := cap.isEmbedding.injective
  have h3₁ := hf₁.internally_three_connected
  have h3₂ := hf₂.internally_three_connected
  obtain ⟨D₁, hD₁⟩ := exists_isSkHat hS cap Γ₁
  obtain ⟨D₂, hD₂⟩ := exists_isSkHat hS cap Γ₂
  have rad₂ := (Painting.exists_radialDrawing hS cap Γ₂ (h3₂.hatRegions_isOpenDisc hS cap)).some
  obtain ⟨hb₁, hrep⟩ := theorem_6_7_proof rad hS hD₁ h3₁
  have hb₂ := sk_block rad₂ hS hD₂ h3₂
  have hl₁ := sk_loopFree hS hD₁
  have hl₂ := sk_loopFree hS hD₂
  obtain ⟨τv, τe, hτ, -, hτv⟩ := exists_enlargement hS hD₁ hD₂ hl₂ hσ
  have hlt : (k : ℕ∞) < D₁.rep := by
    rw [hrep]
    refine lt_of_lt_of_le ?_ hn
    exact_mod_cast Nat.lt_succ_self k
  obtain ⟨ρ, hρ, hsub, -, -, hreg⟩ := hk D₁ D₂ (gm19_of_loopFree cap.bd_empty hl₁)
    (gm19_of_loopFree cap.bd_empty hl₂) hb₁ hb₂ hlt τv τe hτ
  have hmemV : ∀ {v}, v ∈ Γ₁.V → cap.emb v ∈ D₁.V := fun hv => hD₁.hV ▸ mem_image_of_mem _ hv
  let ℓ : S → Set S := fun v => cap.emb ⁻¹' (ρ (cap.emb v)).V
  have hle : ∀ v ∈ Γ₁.V, σv v ⊆ ℓ v := by
    intro v hv a ha
    have h₁ : cap.emb a ∈ (τv (cap.emb v)).V := by
      rw [hτv v hv]
      exact mem_image_of_mem _ ha
    exact (hsub _ (hmemV hv)).1 h₁
  have hρsub : ∀ {v}, v ∈ Γ₁.V → (ρ (cap.emb v)).IsSubdrawing D₂ := fun hv =>
    hρ.vertex_subdrawing _ (hmemV hv)
  have hinfl : IsInflation Γ₁ Γ₂ ℓ σe := by
    refine ⟨hσ.edge_mem, hσ.edge_size, hσ.edge_injOn, fun v hv => (hσ.vertex_nonempty v hv).mono (hle v hv),
      ?_, ?_, ?_, ?_⟩
    · intro v hv a ha
      have h₁ : cap.emb a ∈ D₂.V := (hρsub hv).1 ha
      rw [hD₂.hV] at h₁
      obtain ⟨b, hb, hab⟩ := h₁
      exact hinj hab ▸ hb
    · intro v hv
      haveI : Nonempty S := ⟨v⟩
      have hleft : Function.LeftInverse (Function.invFun cap.emb) cap.emb :=
        Function.leftInverse_invFun hinj
      have hrange : ∀ {x}, x ∈ (ρ (cap.emb v)).V → ∃ a, cap.emb a = x := by
        intro x hx
        have h₁ := (hρsub hv).1 hx
        rw [hD₂.hV] at h₁
        obtain ⟨a, -, rfl⟩ := h₁
        exact ⟨a, rfl⟩
      refine preconnected_image (Function.invFun cap.emb) (hρ.vertex_connected _ (hmemV hv)) ?_ ?_
      · ext a
        constructor
        · intro ha
          exact ⟨cap.emb a, ha, hleft a⟩
        · rintro ⟨x, hx, rfl⟩
          obtain ⟨b, rfl⟩ := hrange hx
          show cap.emb (Function.invFun cap.emb (cap.emb b)) ∈ (ρ (cap.emb v)).V
          rw [hleft b]
          exact hx
      · intro x hx y hy hadj
        obtain ⟨a, rfl⟩ := hrange hx
        obtain ⟨b, rfl⟩ := hrange hy
        rw [hleft a, hleft b]
        obtain ⟨hne, hxV, hyV, e, he, hxe, hye⟩ := hadj
        exact adj_sk_of hS hD₂ ⟨hne, (hρsub hv).1 hxV, (hρsub hv).1 hyV, e, (hρsub hv).2 he, hxe, hye⟩
    · intro v₁ hv₁ v₂ hv₂ hne
      exact (hρ.vertex_disjoint _ (hmemV hv₁) _ (hmemV hv₂) fun h => hne (hinj h)).preimage cap.emb
    · intro e he i hi hi'
      have hmem : (Γ₁.γ e)[i] ∈ tilde e := by
        rw [← Γ₁.γ_set e he]
        exact List.getElem_mem hi
      exact hle _ (Γ₁.tilde_subset_V he hmem) (hσ.ends e he i hi hi')
  have hside : ∀ e ∈ Γ₁.E, ∀ Θ ∈ cuffs S, (e ∩ Θ).Nonempty →
      Painting.IsBorder e ∧ ∃ s ∈ Φ.sides, e ⊆ s ∧ s ⊆ Θ := by
    rintro e he Θ hΘ ⟨x, hxe, hxΘ⟩
    have hb : Painting.IsBorder e := ⟨x, hxe, cuff_sub_bd hΘ hxΘ⟩
    have hebd := (Γ₁.border_edge e he hb).2
    obtain ⟨s, hs, hes⟩ := exists_arcComp_superset he.2.2.1 (F := bd S \ Φ.V)
      fun y hy => ⟨hebd hy, fun hyΦ => Γ₁.disjoint_V he hy (hf₁.V_subset hyΦ)⟩
    refine ⟨hb, s, hs, hes, sub_cuff hΘ hs.2.2.1.isConnected.isPreconnected
      (hs.2.1.trans sdiff_subset) ⟨x, hes hxe, hxΘ⟩⟩
  have hmove : ∀ e ∈ Γ₁.E, ∀ Θ ∈ cuffs S, (e ∩ Θ).Nonempty → σe e ⊆ Θ := by
    intro e he Θ hΘ hm
    obtain ⟨hb, s, hs, hes, hsΘ⟩ := hside e he Θ hΘ hm
    exact ((hresp e he hb).2 s hs).1 hes |>.trans hsΘ
  have hcover : ∀ {Θ f : Set S}, Θ ∈ cuffs S → f ∈ Γ₂.E → f ⊆ Θ →
      (∃ v ∈ Γ₁.V, tilde f ⊆ ℓ v) ∨ ∃ e ∈ Γ₁.E, (e ∩ Θ).Nonempty ∧ f = σe e := by
    intro Θ f hΘ hf hfΘ
    refine cuff_cover hS hinfl ?_ hmove hΘ hf hfΘ
    intro Θ' hΘ' v hv f₁ h₁ f₂ h₂ f₃ h₃ h12 h13 h23 hs₁ hs₂ hs₃ hm₁ hm₂ hm₃
    exact three_mixed hS hD₂ hl₂ (hρsub hv) (fun r hr => hreg r hr _ (hmemV hv)) hΘ' h₁ h₂ h₃ h12 h13 h23
      hs₁ hs₂ hs₃ hm₁ hm₂ hm₃
  refine ⟨ℓ, { hinfl with borders_iff := ?_, border_edge := ?_, orientation := ?_ }, hle⟩
  · intro e he Θ hΘ
    constructor
    · intro hm
      obtain ⟨y, hy⟩ := (hσ.edge_mem e he).2.2.1.nonempty
      exact ⟨y, hy, hmove e he Θ hΘ hm hy⟩
    · rintro ⟨y, hy, hyΘ⟩
      have hE := hσ.edge_mem e he
      obtain ⟨hs, h2⟩ := edge_sub_cuff Γ₂ hΘ hE ⟨y, hy, hyΘ⟩
      rcases hcover hΘ hE hs with ⟨v, hv, hsub'⟩ | ⟨e₀, he₀, hm, heq⟩
      · exfalso
        have h2' : (tilde e).ncard = 2 := by rw [← hσ.edge_size e he, h2]
        obtain ⟨u, w, huw, ht⟩ := ncard_eq_two.mp h2'
        have hsame : ∀ {x}, x ∈ tilde e → x = v := by
          intro x hx
          obtain ⟨a, hat, ha⟩ := (infl_ends hinfl he).2 x hx
          by_contra hne
          exact disjoint_left.mp (hinfl.vertex_disjoint x (Γ₁.tilde_subset_V he hx) v hv hne) ha (hsub' hat)
        exact huw ((hsame (ht ▸ .inl rfl)).trans (hsame (ht ▸ .inr rfl)).symm)
      · rw [hσ.edge_injOn he he₀ heq]
        exact hm
  · rintro e' hE ⟨x, hxe, hxb⟩ hnot
    have hΘ : connectedComponentIn (bd S) x ∈ cuffs S := ⟨x, hxb, rfl⟩
    have hx := mem_connectedComponentIn hxb
    rcases hcover hΘ hE (edge_sub_cuff Γ₂ hΘ hE ⟨x, hxe, hx⟩).1 with ⟨v, hv, hs⟩ | ⟨e, he, -, rfl⟩
    · exact ⟨v, hv, hs⟩
    · exact absurd ⟨e, he, rfl⟩ hnot
  · intro e he Θ hΘ hm f n n' hn₁ hn₂ hpre
    obtain ⟨hb, s, hs, hes, hsΘ⟩ := hside e he Θ hΘ hm
    have hE := hσ.edge_mem e he
    have hes' : σe e ⊆ s := ((hresp e he hb).2 s hs).1 hes
    have hO : IsOArc Θ := (cuff_statement S hS).2.2 Θ hΘ
    have hclS : closure s ⊆ Θ := closure_minimal hsΘ hO.isCompact.isClosed
    obtain ⟨u, w, huw, ht⟩ := ncard_eq_two.mp (Φ.side_shape s hs).1
    have hspre : IsPreconnected s := hs.2.2.1.isConnected.isPreconnected
    obtain ⟨p, hpΘ, hp⟩ := exists_notMem_closure hO huw hspre hsΘ hclS ht
    have h2 := (edge_sub_cuff Γ₁ hΘ he hm).2
    have h2' : (tilde (σe e)).ncard = 2 := by rw [hσ.edge_size e he, h2]
    exact precedes_of_dirAgrees f hclS hpΘ hp (hf₁.border_dir e he hb s hs hes)
      (hf₂.border_dir (σe e) hE (hresp e he hb).1 s hs hes') (edge_preconnected Γ₁ he)
      (edge_preconnected Γ₂ hE) (fun a b ha hb' => tilde_of_march Γ₁ he h2 ha hb')
      (fun a b ha hb' => tilde_of_march Γ₂ hE h2' ha hb') hn₁ hn₂ hpre
theorem theorem_6_2_proof : Theorem62Statement :=
  theorem_6_2_of_6_6
end GraphMinor.GM19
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
    (drawingSets S).choose U V ↔ ∃ H : GraphMinor.Surface.Drawing S, H.U = U ∧ H.V = V := by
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
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
open GraphMinor.GM19
section Growth
variable {S : Type} [TopologicalSpace S]
theorem readRegular (H : GraphMinor.Surface.Drawing S) :
    (regularBlock S).choose H.U H.V ↔ GraphMinor.GM19.Drawing.IsGM19Drawing H ∧ GraphMinor.GM19.Drawing.IsBlock H := by
  rw [(regularBlock S).choose_spec,cellsOn_eq]
  exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨⟨a,b⟩,c,d,e⟩,fun ⟨a,b⟩ =>
    ⟨a.no_loops,a.border_or_disjoint,b.nonempty_V,b.connected,b.biconnected⟩⟩

theorem readExpansion (H K : GraphMinor.Surface.Drawing S) (D : S → GraphMinor.Surface.Drawing S)
    (f : Set S → Set S) :
    (expanded S).choose H.U H.V K.U K.V (fun v => (D v).U) (fun v => (D v).V) f ↔
      IsEnlargement H K D f := by
  rw [(expanded S).choose_spec,cellsOn_eq]
  exact ⟨fun ⟨a,b,c,d,e,g,h⟩ => ⟨a,b,c,d,e,g,h⟩,fun h =>
    ⟨h.edge_mem,h.edge_injOn,h.vertex_subdrawing,h.vertex_nonempty,h.vertex_connected,h.vertex_disjoint,h.ends_iff⟩⟩

theorem readFamily (A B : S → Set S) (h : ∀ v, (drawingSets S).choose (A v) (B v)) :
    ∃ D : S → GraphMinor.Surface.Drawing S, A = (fun v => (D v).U) ∧ B = (fun v => (D v).V) := by
  choose D u v using fun x => (readDrawing _ _).mp (h x)
  exact ⟨D,(funext u).symm,(funext v).symm⟩
end Growth

set_option maxHeartbeats 3000000 in
theorem readGrowth : enlargedBlocks.choose ↔ Theorem66Statement := by
  rw [enlargedBlocks.choose_spec]
  constructor
  · intro h S top t2 hs hc e
    obtain ⟨k,hk⟩ := h S hs hc e
    refine ⟨k,?_⟩
    intro H K a b c d l D f g
    obtain ⟨C,Y,z,i,m,u,w,r⟩ := hk H.U H.V K.U K.V ((readDrawing _ _).mpr ⟨H,rfl,rfl⟩)
      ((readDrawing _ _).mpr ⟨K,rfl,rfl⟩) ((readRegular H).mpr ⟨a,c⟩) ((readRegular K).mpr ⟨b,d⟩) l
      (fun v => (D v).U) (fun v => (D v).V) f (fun v => (readDrawing _ _).mpr ⟨D v,rfl,rfl⟩)
      ((readExpansion _ _ _ _).mpr g)
    obtain ⟨L,rfl,rfl⟩ := readFamily C Y z
    rw [cellsOn_eq] at m w r
    exact ⟨L,(readExpansion H K L f).mp i,m,u,w,r⟩
  · intro h S top t2 P d
    dsimp only
    intro hs hc e
    obtain ⟨k,hk⟩ := h S hs hc e
    refine ⟨k,?_⟩
    intro U V X Y p q a b l A B f m i
    obtain ⟨H,rfl,rfl⟩ := (readDrawing U V).mp p
    obtain ⟨K,rfl,rfl⟩ := (readDrawing X Y).mp q
    obtain ⟨D,rfl,rfl⟩ := readFamily A B m
    obtain ⟨x,y⟩ := (readRegular H).mp a
    obtain ⟨z,t⟩ := (readRegular K).mp b
    obtain ⟨L,g,u,v,w,r⟩ := hk H K x z y t l D f ((readExpansion _ _ _ _).mp i)
    refine ⟨fun v => (L v).U,fun v => (L v).V,fun v => (readDrawing _ _).mpr ⟨L v,rfl,rfl⟩,
      (readExpansion H K L f).mpr g,?_⟩
    rw [cellsOn_eq]
    exact ⟨u,v,w,r⟩
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
section Distances
variable {S : Type} [TopologicalSpace S] [T2Space S]

theorem readWalkData (H : GraphMinor.Surface.Drawing S) (a b : S) (L : List S) (F : List (Set S)) :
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

theorem readCycle (H : GraphMinor.Surface.Drawing S) : (drawnCycles S).choose H.U H.V ↔ H.IsCircuit := by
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

end Signs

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

end
open Set Topology OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1
open Graph Function OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro he hs ha hb
  letI : BoundaryInput := ⟨boundaryDiscs.choose_spec.mp he⟩
  letI : SurfaceFacts := readSurface hs
  letI : ArcFacts := readArcs ha
  letI : GrowthInput := ⟨readGrowth.mp hb⟩
  exact readTurn.mpr GraphMinor.GM19.theorem_6_2_of_6_6
