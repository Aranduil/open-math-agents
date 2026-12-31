import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
-- Adapted to Lean 4.33.1 from GraphMinor 89c19b2f, M. Hajiaghayi & M. JafariRaviz, Apache-2.0.
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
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
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.FieldTheory.Finiteness
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.GroupTheory.GroupAction.Period
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Hom.Basic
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
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Path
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
def IsCuff {S : Type} [TopologicalSpace S] (C : Set S) : Prop :=
  C ∈ componentsIn (bd S)
def cuffs (S : Type) [TopologicalSpace S] : Set (Set S) :=
  componentsIn (bd S)
def IsClosedDisc {S : Type} [TopologicalSpace S] (Δ : Set S) : Prop :=
  Nonempty (ClosedUnitDisc ≃ₜ Δ)
def discBd {S : Type} [TopologicalSpace S] (Δ : Set S) : Set S :=
  Subtype.val '' (bd Δ)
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
def A (Γ : Drawing S) : Set (Set S) :=
  (fun v : S => ({v} : Set S)) '' Γ.V ∪ Γ.E ∪ Γ.R
def IsNormal (Γ : Drawing S) (Z : Set S) : Prop :=
  Z ∩ Γ.U ⊆ Γ.V
def IsProper (Γ : Drawing S) : Prop :=
  Γ.IsNormal (bd S)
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
def IsSimpleClosed {u : α} (W : GraphWalk G u u) : Prop :=
  W.support.tail.Nodup ∧ W.edges.Nodup
end GraphWalk
def IsGraphForest {α : Type} {β : Type} (G : Graph α β) : Prop :=
  ∀ (u : α) (W : GraphWalk G u u), W.IsSimpleClosed → W.length = 0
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
def DiscDifferenceStatement : Prop :=
  ∀ {S : Type} [TopologicalSpace S] [T2Space S] (Δ₁ Δ₂ L : Set S) (s t : S),
    IsClosedDisc Δ₁ → IsClosedDisc Δ₂ → Δ₁ ⊆ Δ₂ → IsLineWithEnds L s t →
    discBd Δ₁ ∩ discBd Δ₂ = L →
    IsClosedDisc (closure (Δ₂ \ Δ₁)) ∧
      discBd (closure (Δ₂ \ Δ₁)) = (discBd Δ₁ ∪ discBd Δ₂) \ (L \ {s, t}) ∧
      closure (Δ₂ \ Δ₁) ∩ Δ₁ = discBd Δ₁ \ (L \ {s, t})
def PasteDiscStatement : Prop :=
  ∀ (S : Type) [TopologicalSpace S] (C : Set S), IsSurface S → IsCuff C →
    ∃ (S' : Type) (_ : TopologicalSpace S') (ι : S → S') (Δ : Set S'),
      IsSurface S' ∧ IsClosedEmbedding ι ∧ IsClosedDisc Δ ∧ range ι ∪ Δ = univ ∧
      range ι ∩ Δ = ι '' C ∧ discBd Δ = ι '' C ∧ bd S' = ι '' (bd S \ C)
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
  exact ⟨f11,f12,f13,f14,f15,f16,f17,f20⟩
class ArcFacts : Prop where
  disc_union : DiscUnionStatement
  disc_difference : DiscDifferenceStatement
  sphere_disc : SphereDiscStatement
  exists_disc_cover : ∀ {S : Type} [TopologicalSpace S] [T2Space S] (hman : ∀ x : S, IsManifoldPoint x) {Y P : Set S}
    (H : ∀ F : Set S, F ⊆ Y → IsOArc F → ∃ Δ : Set S, Δ ⊆ Y ∧ IsClosedDisc Δ ∧ discBd Δ = F)
    (hPY : P ⊆ Y) (hP : IsOArc P) {x y : S} (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y)
    (n : ℕ),
    ∀ (D : Set S) (F : Set (Set S)), D ⊆ Y → IsClosedDisc D → x ∈ D → y ∈ D → F.Finite →
      F.ncard ≤ n → (∀ J ∈ F, IsPreconnected J) → ⋃₀ F = P \ D →
      ∃ D' : Set S, D' ⊆ Y ∧ IsClosedDisc D' ∧ D ⊆ D' ∧ P ⊆ D'
  exists_disc_of_arc : ∀ {T : Type} [TopologicalSpace T] (hT : IsClosedSurface T) {a : unitInterval → T} (ha : IsArcMap a),
    ∃ D, IsClosedDisc D ∧ range a ⊆ discInt D
  exists_edge_lens : ∀ {T : Type} [TopologicalSpace T] (hT : IsClosedSurface T) {L : Set T} {u v : T} (hL : IsLineWithEnds L u v) (huv : u ≠ v) {Z : Set T} (hZ : IsClosed Z) (hLZ : L ∩ Z ⊆ {u, v}),
    ∃ D A B, IsClosedDisc D ∧ L ⊆ D ∧ D ∩ Z ⊆ {u, v} ∧ u ∈ discBd D ∧ v ∈ discBd D ∧ discBd D ∩ L ⊆ {u, v} ∧
      D = A ∪ B ∪ L ∧ IsPreconnected A ∧ IsPreconnected B ∧ A.Nonempty ∧ B.Nonempty ∧ Disjoint A L ∧ Disjoint B L ∧ L ⊆ closure A ∧ L ⊆ closure B ∧
      (∃ p : Path u v, range p ⊆ D ∧ ∀ t : unitInterval, 0 < t → t < 1 → p t ∈ A) ∧ (∃ p : Path u v, range p ⊆ D ∧ ∀ t : unitInterval, 0 < t → t < 1 → p t ∈ B)
  exists_straight : ∀ {a : unitInterval → ℂ} (ha : IsArcMap a),
    ∃ (g : ℂ ≃ₜ ℂ) (θ : unitInterval → ℝ), Continuous θ ∧ StrictMono θ ∧ (∀ t, θ t ∈ Ioo (-Real.pi) Real.pi) ∧
      ∀ t, g (a t) = Complex.exp (θ t * Complex.I)

set_option maxHeartbeats 1600000 in
theorem readArcs (h : OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.arcSystems.choose) : ArcFacts := by
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9⟩ := OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.arcSystems.choose_spec.mp h
  exact ⟨f0,f1,f2,f5,f6,f7,f9⟩
class BoundaryInput : Prop where
  epstein : GraphMinor.Surface.EpsteinStatement
end
section
variable [sf : SurfaceFacts] [ep : BoundaryInput] [arc : ArcFacts]
include sf ep arc
open SurfaceFacts BoundaryInput ArcFacts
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

theorem circle_mem_slitPlane {z : Circle} (hz : (z : ℂ) ≠ -1) : (z : ℂ) ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h3 : normSq (z : ℂ) = 1 := Circle.normSq_coe z
  rw [normSq_apply, h2] at h3
  have h4 : (z : ℂ).re = -1 := by nlinarith
  exact hz (Complex.ext (by simp [h4]) (by simp [h2]))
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
theorem closure_inner (h : IsJordanParts F) : closure (inner F) = inner F ∪ F := by
  rw [closure_eq_self_union_frontier, h.frontier_inner]
theorem isCompact_closure_inner (h : IsJordanParts F) : IsCompact (inner F ∪ F) :=
  h.closure_inner ▸ h.isBounded_inner.isCompact_closure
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
open Set Topology Filter

variable {X : Type} [TopologicalSpace X] [T2Space X]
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
end
end Drawing
end Subdrawing
end GraphMinor.Surface
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface

section Main
variable {S : Type} [TopologicalSpace S] [T1Space S]
def IsGammaNice (Γ : Drawing S) (X : Set S) : Prop :=
  ∃ 𝒜 ⊆ Γ.A, X = ⋃₀ 𝒜
def IsArcConnected (Z : Set S) : Prop :=
  ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → ∃ L : Set S, L ⊆ Z ∧ IsLineWithEnds L a b
def IsLocallyArcConnected (Z : Set S) : Prop :=
  ∀ z ∈ Z, ∀ A : Set S, IsOpen A → z ∈ A →
    ∃ A' : Set S, A' ⊆ A ∧ z ∈ A' ∧ IsOpen A' ∧ IsArcConnected (Z ∩ A')
def IsSolid (Z : Set S) : Prop :=
  IsLocallyArcConnected Z ∧ IsClosed Z
def IsFlat (Z : Set S) : Prop :=
  ∀ φ : C(Circle, S), range φ ⊆ Z → ClosedCurveIsNullHomotopicIn univ φ
def IsPlanar (X : Set S) : Prop :=
  ∃ Δ : Set S, IsClosedDisc Δ ∧ X ⊆ Δ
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
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface

variable {S : Type} [TopologicalSpace S]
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
open Set Topology Metric

variable {X : Type} [TopologicalSpace X]
def FinConn (B : Set X) : Prop :=
  ∃ F : Set (Set X), F.Finite ∧ (∀ J ∈ F, IsPreconnected J) ∧ ⋃₀ F = B
theorem finConn_of_isPreconnected {B : Set X} (h : IsPreconnected B) : FinConn B :=
  ⟨{B}, finite_singleton _, by simpa using h, by simp⟩
theorem FinConn.union {B C : Set X} (hB : FinConn B) (hC : FinConn C) : FinConn (B ∪ C) := by
  obtain ⟨F, h1, h2, rfl⟩ := hB
  obtain ⟨F', h1', h2', rfl⟩ := hC
  refine ⟨F ∪ F', h1.union h1', ?_, sUnion_union F F'⟩
  rintro J (hJ | hJ)
  · exact h2 J hJ
  · exact h2' J hJ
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
omit [TopologicalSpace X] in
theorem range_subArc_subset (a : unitInterval → X) (s t : unitInterval) : range (subArc a s t) ⊆ range a := by
  rintro _ ⟨r, rfl⟩
  exact ⟨_, rfl⟩
theorem IsArcMap.isPreconnected_inter [T2Space X] {a : unitInterval → X} (ha : IsArcMap a) {J : Set X}
    (hJ : IsPreconnected J) (hsub : J ⊆ range a) {I : Set unitInterval} (hI : I.OrdConnected) :
    IsPreconnected (J ∩ a '' I) := by
  have hemb : IsInducing a := (ha.1.isClosedEmbedding ha.2).isInducing
  have h1 : a '' (a ⁻¹' J) = J := image_preimage_eq_of_subset hsub
  have h2 : IsPreconnected (a ⁻¹' J) := by
    rw [← hemb.isPreconnected_image, h1]
    exact hJ
  have h3 : (a ⁻¹' J ∩ I).OrdConnected := h2.ordConnected.inter hI
  have h4 := h3.isPreconnected.image a ha.1.continuousOn
  have h5 : a '' (a ⁻¹' J ∩ I) = J ∩ a '' I := by
    rw [image_inter ha.2, image_preimage_eq_of_subset hsub]
  rwa [h5] at h4
theorem FinConn.inter_arc [T2Space X] {a : unitInterval → X} (ha : IsArcMap a) {B : Set X} (hB : FinConn B)
    (hsub : B ⊆ range a) {I : Set unitInterval} (hI : I.OrdConnected) : FinConn (B ∩ a '' I) := by
  obtain ⟨F, h1, h2, rfl⟩ := hB
  refine ⟨(· ∩ a '' I) '' F, h1.image _, ?_, ?_⟩
  · rintro _ ⟨J, hJ, rfl⟩
    exact ha.isPreconnected_inter (h2 J hJ) ((subset_sUnion_of_mem hJ).trans hsub) hI
  · ext x
    simp only [sUnion_image, mem_iUnion, mem_inter_iff, mem_sUnion, exists_prop]
    constructor
    · rintro ⟨J, hJ, hx, hx'⟩
      exact ⟨⟨J, hJ, hx⟩, hx'⟩
    · rintro ⟨⟨J, hJ, hx⟩, hx'⟩
      exact ⟨J, hJ, hx, hx'⟩
theorem exists_arc_step [T2Space X] {a g : unitInterval → X} (ha : IsArcMap a) (hg : IsArcMap g)
    (h0 : a 0 ∉ range g) (h1 : a 1 ∉ range g) {G₀ : Set X} (hF : FinConn (range a \ G₀)) :
    ∃ a' : unitInterval → X, IsArcMap a' ∧ a' 0 = a 0 ∧ a' 1 = a 1 ∧ range a' ⊆ range a ∪ range g ∧
      FinConn (range a' \ (G₀ ∪ range g)) := by
  have hgc : IsClosed (range g) := (isCompact_range hg.1).isClosed
  have hTc : IsCompact (a ⁻¹' range g) := (hgc.preimage ha.1).isCompact
  by_cases hne : (a ⁻¹' range g).Nonempty
  swap
  · refine ⟨a, ha, rfl, rfl, subset_union_left, ?_⟩
    have : range a \ (G₀ ∪ range g) = range a \ G₀ := by
      ext x
      constructor
      · rintro ⟨h2, h3⟩
        exact ⟨h2, fun h => h3 (.inl h)⟩
      · rintro ⟨⟨r, rfl⟩, h3⟩
        exact ⟨⟨r, rfl⟩, fun h => h.elim h3 fun h' => hne ⟨r, h'⟩⟩
    rwa [this]
  obtain ⟨t₁, ht₁⟩ := hTc.exists_isLeast hne
  obtain ⟨t₂, ht₂⟩ := hTc.exists_isGreatest hne
  have hle : t₁ ≤ t₂ := ht₁.2 ht₂.1
  have hmiss₁ : ∀ r, r < t₁ → a r ∉ range g := fun r hr h => absurd (ht₁.2 h) (not_le.mpr hr)
  have hmiss₂ : ∀ r, t₂ < r → a r ∉ range g := fun r hr h => absurd (ht₂.2 h) (not_le.mpr hr)
  obtain ⟨s₁, hs₁⟩ := ht₁.1
  obtain ⟨s₂, hs₂⟩ := ht₂.1
  have ht₁0 : t₁ ≠ 0 := fun h => h0 (h ▸ ⟨s₁, hs₁⟩)
  have ht₂1 : t₂ ≠ 1 := fun h => h1 (h ▸ ⟨s₂, hs₂⟩)
  have ht₁0' : 0 < t₁ := lt_of_le_of_ne unitInterval.nonneg' ht₁0.symm
  have ht₂1' : t₂ < 1 := lt_of_le_of_ne unitInterval.le_one' ht₂1
  have hFF : FinConn (range a \ G₀ ∩ a '' (Iio t₁) ∪ (range a \ G₀ ∩ a '' (Ioi t₂))) :=
    (hF.inter_arc ha diff_subset ordConnected_Iio).union
      (hF.inter_arc ha diff_subset ordConnected_Ioi)
  have hpart₁ : IsArcMap (subArc a 0 t₁) := ha.sub ht₁0.symm
  have hpart₃ : IsArcMap (subArc a t₂ 1) := ha.sub ht₂1
  by_cases heq : t₁ = t₂
  · subst heq
    refine ⟨a, ha, rfl, rfl, subset_union_left, ?_⟩
    have : range a \ (G₀ ∪ range g) =
        range a \ G₀ ∩ a '' (Iio t₁) ∪ (range a \ G₀ ∩ a '' (Ioi t₁)) := by
      ext x
      constructor
      · rintro ⟨⟨r, rfl⟩, h3⟩
        have h4 : a r ∉ G₀ := fun h => h3 (.inl h)
        rcases lt_trichotomy r t₁ with h | rfl | h
        · exact .inl ⟨⟨⟨r, rfl⟩, h4⟩, r, h, rfl⟩
        · exact absurd (.inr ⟨s₁, hs₁⟩) h3
        · exact .inr ⟨⟨⟨r, rfl⟩, h4⟩, r, h, rfl⟩
      · rintro (⟨⟨h2, h3⟩, r, hr, rfl⟩ | ⟨⟨h2, h3⟩, r, hr, rfl⟩)
        · exact ⟨h2, fun h => h.elim h3 (hmiss₁ r hr)⟩
        · exact ⟨h2, fun h => h.elim h3 (hmiss₂ r hr)⟩
    rwa [this]
  have hlt : t₁ < t₂ := lt_of_le_of_ne hle heq
  have hs : s₁ ≠ s₂ := fun h => heq (ha.2 (by rw [← hs₁, ← hs₂, h]))
  have hpart₂ : IsArcMap (subArc g s₁ s₂) := hg.sub hs
  obtain ⟨c, hc, hcr, hc0, hc1⟩ := exists_arc_join hpart₁ hpart₂
    (by rw [subArc_one, subArc_zero, hs₁]) (by
      intro s t he
      have hrt : subArc a 0 t₁ s ∈ a '' Icc 0 t₁ := by
        rw [← range_subArc a unitInterval.nonneg']
        exact ⟨s, rfl⟩
      obtain ⟨r, hr, hrs⟩ := hrt
      have hrng : a r ∈ range g := by
        rw [hrs, he]
        exact range_subArc_subset g _ _ ⟨t, rfl⟩
      have hr1 : r = t₁ := le_antisymm hr.2 (ht₁.2 hrng)
      subst hr1
      have hs1 : s = 1 := by
        apply hpart₁.2
        rw [subArc_one]
        exact hrs.symm
      subst hs1
      refine ⟨rfl, hpart₂.2 ?_⟩
      rw [← he, subArc_zero, subArc_one, hs₁])
  have hrc : range c = a '' Icc 0 t₁ ∪ range (subArc g s₁ s₂) := by
    rw [hcr, range_subArc a unitInterval.nonneg']
  obtain ⟨c', hc', hcr', hc0', hc1'⟩ := exists_arc_join hc hpart₃
    (by rw [hc1, subArc_one, subArc_zero, hs₂]) (by
      intro s t he
      have hrt : subArc a t₂ 1 t ∈ a '' Icc t₂ 1 := by
        rw [← range_subArc a unitInterval.le_one']
        exact ⟨t, rfl⟩
      obtain ⟨r, hr, hrs⟩ := hrt
      have hcs : c s ∈ a '' Icc 0 t₁ ∪ range (subArc g s₁ s₂) := by
        rw [← hrc]
        exact ⟨s, rfl⟩
      have hrng : a r ∈ range g := by
        rcases hcs with ⟨r', hr', hr's⟩ | hcs
        · have : r' = r := ha.2 (by rw [hr's, he, hrs])
          subst this
          exact absurd (hr'.2.trans_lt hlt) (not_lt.mpr hr.1)
        · rw [hrs, ← he]
          exact range_subArc_subset g _ _ hcs
      have hr2 : r = t₂ := le_antisymm (ht₂.2 hrng) hr.1
      subst hr2
      have ht0 : t = 0 := by
        apply hpart₃.2
        rw [subArc_zero]
        exact hrs.symm
      subst ht0
      refine ⟨hc.2 ?_, rfl⟩
      rw [he, subArc_zero, hc1, subArc_one, hs₂])
  refine ⟨c', hc', ?_, ?_, ?_, ?_⟩
  · rw [hc0', hc0, subArc_zero]
  · rw [hc1', subArc_one]
  · rw [hcr', hrc, range_subArc a unitInterval.le_one']
    rintro x ((⟨r, -, rfl⟩ | hx) | ⟨r, -, rfl⟩)
    · exact .inl ⟨r, rfl⟩
    · exact .inr (range_subArc_subset g _ _ hx)
    · exact .inl ⟨r, rfl⟩
  · have : range c' \ (G₀ ∪ range g) =
        range a \ G₀ ∩ a '' (Iio t₁) ∪ (range a \ G₀ ∩ a '' (Ioi t₂)) := by
      rw [hcr', hrc, range_subArc a unitInterval.le_one']
      ext x
      constructor
      · rintro ⟨(⟨r, hr, rfl⟩ | hx) | ⟨r, hr, rfl⟩, h3⟩
        · have h4 : a r ∉ G₀ := fun h => h3 (.inl h)
          have h5 : r ≠ t₁ := fun h => h3 (.inr (h ▸ ⟨s₁, hs₁⟩))
          exact .inl ⟨⟨⟨r, rfl⟩, h4⟩, r, (lt_of_le_of_ne hr.2 h5 : r < t₁), rfl⟩
        · exact absurd (.inr (range_subArc_subset g _ _ hx)) h3
        · have h4 : a r ∉ G₀ := fun h => h3 (.inl h)
          have h5 : t₂ ≠ r := fun h => h3 (.inr (h ▸ ⟨s₂, hs₂⟩))
          exact .inr ⟨⟨⟨r, rfl⟩, h4⟩, r, (lt_of_le_of_ne hr.1 h5 : t₂ < r), rfl⟩
      · rintro (⟨⟨h2, h3⟩, r, hr, rfl⟩ | ⟨⟨h2, h3⟩, r, hr, rfl⟩)
        · refine ⟨.inl (.inl ⟨r, ⟨unitInterval.nonneg', le_of_lt hr⟩, rfl⟩),
            fun h => h.elim h3 (hmiss₁ r hr)⟩
        · refine ⟨.inr ⟨r, ⟨le_of_lt hr, unitInterval.le_one'⟩, rfl⟩,
            fun h => h.elim h3 (hmiss₂ r hr)⟩
    rwa [this]
theorem exists_erase [T2Space X] (L : List (unitInterval → X)) (hL : ∀ g ∈ L, IsArcMap g) {a : unitInterval → X}
    (ha : IsArcMap a) (h0 : ∀ g ∈ L, a 0 ∉ range g) (h1 : ∀ g ∈ L, a 1 ∉ range g) :
    ∃ a' : unitInterval → X, IsArcMap a' ∧ a' 0 = a 0 ∧ a' 1 = a 1 ∧
      range a' ⊆ range a ∪ ⋃ g ∈ L, range g ∧ FinConn (range a' \ ⋃ g ∈ L, range g) := by
  induction L with
  | nil =>
    refine ⟨a, ha, rfl, rfl, subset_union_left, ?_⟩
    simp only [List.not_mem_nil, iUnion_of_empty, iUnion_empty, diff_empty]
    exact finConn_of_isPreconnected (isPreconnected_range ha.1)
  | cons g L ih =>
    obtain ⟨a₁, ha₁, h10, h11, h12, h13⟩ := ih (fun g' hg' => hL g' (.tail _ hg'))
      (fun g' hg' => h0 g' (.tail _ hg')) (fun g' hg' => h1 g' (.tail _ hg'))
    obtain ⟨a₂, ha₂, h20, h21, h22, h23⟩ := exists_arc_step ha₁ (hL g (.head _))
      (by rw [h10]; exact h0 g (.head _)) (by rw [h11]; exact h1 g (.head _)) h13
    have hU : (⋃ g' ∈ g :: L, range g') = (⋃ g' ∈ L, range g') ∪ range g := by
      ext x
      simp only [List.mem_cons, iUnion_iUnion_eq_or_left, mem_iUnion, mem_union, exists_prop]
      exact or_comm
    refine ⟨a₂, ha₂, h20.trans h10, h21.trans h11, ?_, ?_⟩
    · rw [hU]
      intro x hx
      rcases h22 hx with hx | hx
      · rcases h12 hx with hx | hx
        · exact .inl hx
        · exact .inr (.inl hx)
      · exact .inr (.inr hx)
    · rw [hU]
      exact h23
theorem IsArcMap.exists_small {Y : Type} [PseudoMetricSpace Y] {ℓ : unitInterval → Y} (hℓ : IsArcMap ℓ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : List (unitInterval → Y), (∀ g ∈ L, IsArcMap g) ∧ (⋃ g ∈ L, range g) = range ℓ ∧
      ∀ g ∈ L, ∀ x ∈ range g, ∀ y ∈ range g, dist x y < δ := by
  have hu : UniformContinuous ℓ := CompactSpace.uniformContinuous_of_continuous hℓ.1
  obtain ⟨η, hη, hu'⟩ := Metric.uniformContinuous_iff.mp hu δ hδ
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hη
  let N : ℕ := n + 1
  have hN : (0 : ℝ) < N := by positivity
  let pt : ℕ → unitInterval := fun i => ⟨min (i / N : ℝ) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have hpt : ∀ i ≤ N, (pt i).1 = (i / N : ℝ) := fun i hi => by
    refine min_eq_left ?_
    rw [div_le_one hN]
    exact_mod_cast hi
  have hne : ∀ i < N, pt i ≠ pt (i + 1) := fun i hi h => by
    have h1 := congrArg Subtype.val h
    rw [hpt i hi.le, hpt (i + 1) hi] at h1
    push_cast at h1
    have h2 : (i : ℝ) = i + 1 := by
      field_simp at h1
      linarith
    linarith
  have hle : ∀ i < N, pt i ≤ pt (i + 1) := fun i hi => by
    show (pt i).1 ≤ (pt (i + 1)).1
    rw [hpt i hi.le, hpt (i + 1) hi]
    push_cast
    gcongr
    linarith
  refine ⟨(List.range N).map fun i => subArc ℓ (pt i) (pt (i + 1)), ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    exact hℓ.sub (hne i (List.mem_range.mp hi))
  · refine subset_antisymm (iUnion₂_subset fun g hg => ?_) ?_
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hg
      exact range_subArc_subset _ _ _
    · rintro _ ⟨x, rfl⟩
      have hex : ∃ i, i < N ∧ (i / N : ℝ) ≤ x.1 ∧ x.1 ≤ ((i + 1 : ℕ) / N : ℝ) := by
        by_cases hx1 : x.1 = 1
        · refine ⟨n, by simp [N], ?_, ?_⟩
          · rw [hx1, div_le_one hN]
            simp [N]
          · rw [hx1]
            simp only [N]
            rw [div_self (by positivity)]
        · have hx1' : x.1 < 1 := lt_of_le_of_ne x.2.2 hx1
          refine ⟨⌊x.1 * N⌋₊, ?_, ?_, ?_⟩
          · have : (⌊x.1 * N⌋₊ : ℝ) ≤ x.1 * N := Nat.floor_le (by have := x.2.1; positivity)
            have h3 : (⌊x.1 * N⌋₊ : ℝ) < N := by nlinarith
            exact_mod_cast h3
          · rw [div_le_iff₀ hN]
            exact Nat.floor_le (by have := x.2.1; positivity)
          · rw [le_div_iff₀ hN]
            push_cast
            exact (Nat.lt_floor_add_one _).le
      obtain ⟨i, hi, h1, h2⟩ := hex
      refine mem_iUnion₂.mpr ⟨subArc ℓ (pt i) (pt (i + 1)), List.mem_map.mpr ⟨i, List.mem_range.mpr hi,
        rfl⟩, ?_⟩
      rw [range_subArc ℓ (hle i hi)]
      refine ⟨x, ⟨?_, ?_⟩, rfl⟩
      · show (pt i).1 ≤ x.1
        rwa [hpt i hi.le]
      · show x.1 ≤ (pt (i + 1)).1
        rwa [hpt (i + 1) hi]
  · intro g hg x hx y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
    have hi' := List.mem_range.mp hi
    rw [range_subArc ℓ (hle i hi')] at hx hy
    obtain ⟨r, hr, rfl⟩ := hx
    obtain ⟨r', hr', rfl⟩ := hy
    refine hu' ?_
    have h1 : (pt i).1 = (i / N : ℝ) := hpt i hi'.le
    have h2 : (pt (i + 1)).1 = ((i + 1 : ℕ) / N : ℝ) := hpt (i + 1) hi'
    have h3 : (i / N : ℝ) ≤ r.1 := h1 ▸ hr.1
    have h4 : (i / N : ℝ) ≤ r'.1 := h1 ▸ hr'.1
    have h5 : r.1 ≤ ((i + 1 : ℕ) / N : ℝ) := h2 ▸ hr.2
    have h6 : r'.1 ≤ ((i + 1 : ℕ) / N : ℝ) := h2 ▸ hr'.2
    have h7 : ((i + 1 : ℕ) / N : ℝ) = i / N + 1 / N := by
      push_cast
      ring
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    have h8 : (1 / N : ℝ) = 1 / (n + 1) := by simp [N]
    constructor <;> linarith
theorem exists_tame_pair {Y : Type} [MetricSpace Y] (G : List (unitInterval → Y)) (hG : ∀ g ∈ G, IsArcMap g)
    {a b : unitInterval → Y} (ha : IsArcMap a) (hb : IsArcMap b) (h0 : b 0 = a 0) (h1 : b 1 = a 1)
    (hm : ∀ s t, a s = b t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1))
    (hp : ∀ g ∈ G, a 0 ∉ range g) (hq : ∀ g ∈ G, a 1 ∉ range g) {ε : ℝ} (hε : 0 < ε) :
    ∃ a' b' : unitInterval → Y, IsArcMap a' ∧ IsArcMap b' ∧ a' 0 = a 0 ∧ a' 1 = a 1 ∧ b' 0 = a 0 ∧ b' 1 = a 1 ∧
      (∀ s t, a' s = b' t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) ∧
      range a' ⊆ thickening ε (range a) ∧ range b' ⊆ thickening ε (range b) ∧
      FinConn ((range a' ∪ range b') \ ⋃ g ∈ G, range g) := by
  classical
  set G₀ : Set Y := ⋃ g ∈ G, range g with hG₀
  have hG₀c : IsClosed G₀ := by
    have : IsCompact G₀ := G.finite_toSet.isCompact_biUnion fun g hg =>
      isCompact_range (hG g hg).1
    exact this.isClosed
  have hAc : IsCompact (range a) := isCompact_range ha.1
  have hBc : IsCompact (range b) := isCompact_range hb.1
  have hdisj : Disjoint (range a ∩ G₀) (range b ∩ G₀) := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨s, rfl⟩, hs⟩ ⟨⟨t, ht⟩, -⟩
    obtain ⟨g, hg, hsg⟩ := mem_iUnion₂.mp hs
    rcases hm s t ht.symm with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hp g hg hsg
    · exact hq g hg hsg
  obtain ⟨δ₀, hδ₀, hthick⟩ := hdisj.exists_thickenings (hAc.inter_right hG₀c)
    (hBc.isClosed.inter hG₀c)
  have hfar : ∀ x ∈ range a ∩ G₀, ∀ y ∈ range b ∩ G₀, δ₀ ≤ dist x y := by
    intro x hx y hy
    by_contra hlt
    refine Set.disjoint_left.mp hthick (self_subset_thickening hδ₀ _ hx) ?_
    exact mem_thickening_iff.mpr ⟨y, hy, not_le.mp hlt⟩
  set δ : ℝ := min ε (δ₀ / 3) with hδdef
  have hδ : 0 < δ := lt_min hε (by positivity)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδ3 : δ ≤ δ₀ / 3 := min_le_right _ _
  have hcut : ∃ L : List (unitInterval → Y), (∀ g ∈ L, IsArcMap g) ∧ (⋃ g ∈ L, range g) = G₀ ∧
      ∀ g ∈ L, ∀ x ∈ range g, ∀ y ∈ range g, dist x y < δ := by
    clear_value G₀
    subst hG₀
    clear hG₀c hdisj hthick hfar
    induction G with
    | nil =>
      exact ⟨[], by simp, by simp, by simp⟩
    | cons g G ih =>
      obtain ⟨L₁, h1', h2', h3'⟩ := (hG g (.head _)).exists_small hδ
      obtain ⟨L₂, h1'', h2'', h3''⟩ := ih (fun g' hg' => hG g' (.tail _ hg'))
        (fun g' hg' => hp g' (.tail _ hg')) (fun g' hg' => hq g' (.tail _ hg'))
      refine ⟨L₁ ++ L₂, ?_, ?_, ?_⟩
      · intro g' hg'
        rcases List.mem_append.mp hg' with h | h
        · exact h1' g' h
        · exact h1'' g' h
      · ext x
        simp only [mem_iUnion, List.mem_append, exists_prop, List.mem_cons]
        have e1 := Set.ext_iff.mp h2' x
        have e2 := Set.ext_iff.mp h2'' x
        simp only [mem_iUnion, exists_prop] at e1 e2
        constructor
        · rintro ⟨g', hg' | hg', hx⟩
          · exact ⟨g, .inl rfl, e1.mp ⟨g', hg', hx⟩⟩
          · obtain ⟨g'', h5, h6⟩ := e2.mp ⟨g', hg', hx⟩
            exact ⟨g'', .inr h5, h6⟩
        · rintro ⟨g', rfl | hg', hx⟩
          · obtain ⟨g'', h5, h6⟩ := e1.mpr hx
            exact ⟨g'', .inl h5, h6⟩
          · obtain ⟨g'', h5, h6⟩ := e2.mpr ⟨g', hg', hx⟩
            exact ⟨g'', .inr h5, h6⟩
      · intro g' hg'
        rcases List.mem_append.mp hg' with h | h
        · exact h3' g' h
        · exact h3'' g' h
  obtain ⟨L, hL1, hL2, hL3⟩ := hcut
  have hLG : ∀ g ∈ L, range g ⊆ G₀ := fun g hg => by
    rw [← hL2]
    exact subset_biUnion_of_mem (u := fun g : unitInterval → Y => range g) hg
  let La := L.filter fun g => (range g ∩ range a).Nonempty
  let Lb := L.filter fun g => (range g ∩ range b).Nonempty
  have hLa : ∀ g ∈ La, g ∈ L ∧ (range g ∩ range a).Nonempty := fun g hg => by
    simpa [La] using hg
  have hLb : ∀ g ∈ Lb, g ∈ L ∧ (range g ∩ range b).Nonempty := fun g hg => by
    simpa [Lb] using hg
  have hmissG : ∀ g ∈ L, a 0 ∉ range g ∧ a 1 ∉ range g := fun g hg => by
    constructor
    · intro hx
      obtain ⟨g', h5, h6⟩ := mem_iUnion₂.mp (hLG g hg hx)
      exact hp g' h5 h6
    · intro hx
      obtain ⟨g', h5, h6⟩ := mem_iUnion₂.mp (hLG g hg hx)
      exact hq g' h5 h6
  obtain ⟨a', ha', ha0, ha1, ha2, ha3⟩ := exists_erase La (fun g hg => hL1 g (hLa g hg).1) ha
    (fun g hg => (hmissG g (hLa g hg).1).1) (fun g hg => (hmissG g (hLa g hg).1).2)
  obtain ⟨b', hb', hb0, hb1, hb2, hb3⟩ := exists_erase Lb (fun g hg => hL1 g (hLb g hg).1) hb
    (fun g hg => h0 ▸ (hmissG g (hLb g hg).1).1) (fun g hg => h1 ▸ (hmissG g (hLb g hg).1).2)
  have hnear : ∀ {c : unitInterval → Y} {L' : List (unitInterval → Y)}, (∀ g ∈ L', g ∈ L ∧ (range g ∩ range c).Nonempty) →
      ∀ x ∈ ⋃ g ∈ L', range g, ∃ y ∈ range c ∩ G₀, dist x y < δ := by
    intro c L' hL' x hx
    obtain ⟨g, hg, hxg⟩ := mem_iUnion₂.mp hx
    obtain ⟨y, hyg, hyc⟩ := (hL' g hg).2
    exact ⟨y, ⟨hyc, hLG g (hL' g hg).1 hyg⟩, hL3 g (hL' g hg).1 x hxg y hyg⟩
  have hsep : ∀ x y, x ∈ range a ∪ ⋃ g ∈ La, range g → y ∈ range b ∪ ⋃ g ∈ Lb, range g → x = y →
      x ∈ range a ∧ x ∈ range b := by
    intro x y hx hy hxy
    subst hxy
    have hxG : ∀ {L' : List (unitInterval → Y)}, (∀ g ∈ L', g ∈ L) → x ∈ (⋃ g ∈ L', range g) → x ∈ G₀ := by
      intro L' h1 h2
      obtain ⟨g, hg, hxg⟩ := mem_iUnion₂.mp h2
      exact hLG g (h1 g hg) hxg
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact ⟨hx, hy⟩
    · exfalso
      obtain ⟨w, hw, hd⟩ := hnear hLb x hy
      have h3 := hfar x ⟨hx, hxG (fun g hg => (hLb g hg).1) hy⟩ w hw
      linarith
    · exfalso
      obtain ⟨w, hw, hd⟩ := hnear hLa x hx
      have h3 := hfar w hw x ⟨hy, hxG (fun g hg => (hLa g hg).1) hx⟩
      rw [dist_comm] at h3
      linarith
    · exfalso
      obtain ⟨w, hw, hd⟩ := hnear hLa x hx
      obtain ⟨w', hw', hd'⟩ := hnear hLb x hy
      have h3 := hfar w hw w' hw'
      have h4 := dist_triangle_left w w' x
      linarith
  have hsdiff : ∀ {c : unitInterval → Y} {c' : unitInterval → Y} {L' : List (unitInterval → Y)},
      (∀ g ∈ L, (range g ∩ range c).Nonempty → g ∈ L') → (∀ g ∈ L', g ∈ L) →
      range c' ⊆ range c ∪ ⋃ g ∈ L', range g → range c' \ G₀ = range c' \ ⋃ g ∈ L', range g := by
    intro c c' L' h1 h2 h3
    ext x
    constructor
    · rintro ⟨h4, h5⟩
      refine ⟨h4, fun h6 => h5 ?_⟩
      obtain ⟨g, hg, hxg⟩ := mem_iUnion₂.mp h6
      exact hLG g (h2 g hg) hxg
    · rintro ⟨h4, h5⟩
      refine ⟨h4, fun h6 => ?_⟩
      rw [← hL2] at h6
      obtain ⟨g, hg, hxg⟩ := mem_iUnion₂.mp h6
      rcases h3 h4 with h7 | h7
      · exact h5 (mem_iUnion₂.mpr ⟨g, h1 g hg ⟨x, hxg, h7⟩, hxg⟩)
      · exact h5 h7
  have hthickA : ∀ {c c' : unitInterval → Y} {L' : List (unitInterval → Y)},
      (∀ g ∈ L', g ∈ L ∧ (range g ∩ range c).Nonempty) → range c' ⊆ range c ∪ ⋃ g ∈ L', range g →
      range c' ⊆ thickening ε (range c) := by
    intro c c' L' h1 h2 x hx
    rcases h2 hx with h3 | h3
    · exact self_subset_thickening hε _ h3
    · obtain ⟨y, hy, hd⟩ := hnear h1 x h3
      exact mem_thickening_iff.mpr ⟨y, hy.1, hd.trans_le hδε⟩
  refine ⟨a', b', ha', hb', ha0, ha1, hb0.trans h0, hb1.trans h1, ?_, hthickA hLa ha2,
    hthickA hLb hb2, ?_⟩
  · intro s t he
    obtain ⟨⟨s', hs'⟩, ⟨t', ht'⟩⟩ := hsep _ _ (ha2 ⟨s, rfl⟩) (hb2 ⟨t, rfl⟩) he
    rcases hm s' t' (hs'.trans ht'.symm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left
      have e1 : a' s = a' 0 := by rw [← hs', ha0]
      have e2 : b' t = b' 0 := by rw [← he, ← hs', hb0, h0]
      exact ⟨ha'.2 e1, hb'.2 e2⟩
    · right
      have e1 : a' s = a' 1 := by rw [← hs', ha1]
      have e2 : b' t = b' 1 := by rw [← he, ← hs', hb1, h1]
      exact ⟨ha'.2 e1, hb'.2 e2⟩
  · have e1 := hsdiff (c := a) (c' := a') (L' := La) (fun g hg h => by simp [La, hg, h])
      (fun g hg => (hLa g hg).1) ha2
    have e2 := hsdiff (c := b) (c' := b') (L' := Lb) (fun g hg h => by simp [Lb, hg, h])
      (fun g hg => (hLb g hg).1) hb2
    rw [union_diff_distrib, e1, e2]
    exact ha3.union hb3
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
theorem isInteriorPoint_of_isOpenEmbedding {X : Type} {Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {e : X → Y} (he : IsOpenEmbedding e) {x : X} (h : IsInteriorPoint x) :
    IsInteriorPoint (e x) := by
  obtain ⟨U, hU, hx, ⟨f⟩⟩ := h
  exact ⟨e '' U, he.isOpenMap _ hU, ⟨x, hx, rfl⟩,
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
theorem isInteriorPoint_iff_of_isOpenEmbedding {X : Type} {Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {e : X → Y} (he : IsOpenEmbedding e) {x : X} :
    IsInteriorPoint (e x) ↔ IsInteriorPoint x := by
  refine ⟨fun h => ?_, isInteriorPoint_of_isOpenEmbedding he⟩
  obtain ⟨U, hU, hx, hsub, ⟨f⟩⟩ := h.exists_subset he.isOpen_range ⟨x, rfl⟩
  have hr : e '' (e ⁻¹' U) = U := image_preimage_eq_of_subset hsub
  exact ⟨e ⁻¹' U, hU.preimage he.continuous, hx,
    ⟨(he.isEmbedding.homeomorphImage _).trans ((Homeomorph.setCongr hr).trans f)⟩⟩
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
theorem IsClosedDisc.side [T2Space S] (hman : ∀ x : S, IsManifoldPoint x) {D C : Set S}
    (hD : IsClosedDisc D) (hC : IsPreconnected C) (hbd : Disjoint C (discBd D)) :
    C ⊆ discInt D ∨ Disjoint C D := by
  have hcover : C ⊆ discInt D ∪ Dᶜ := fun x hx => by
    by_cases h : x ∈ D
    · exact .inl ⟨h, Set.disjoint_left.mp hbd hx⟩
    · exact .inr h
  have hdisj : Disjoint (discInt D) Dᶜ := Set.disjoint_left.mpr fun x hx hx' => hx' hx.1
  rcases hC.subset_or_subset (hD.isOpen_discInt hman) hD.isClosed.isOpen_compl hdisj hcover with h | h
  · exact .inl h
  · exact .inr (Set.disjoint_left.mpr fun x hx hx' => h hx hx')
end GraphMinor.Surface
end
@[simp] theorem GraphMinor.circle_norm (z : Circle) : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
section
namespace GraphMinor.Surface
open Set Topology Metric

variable {S : Type} [TopologicalSpace S]
theorem not_injective_circle {j : ℂ → Circle} (hj : Continuous j) : ¬ Function.Injective j := by
  intro hinj
  obtain ⟨g, hg, hfg⟩ := hasLogOn_univ_of_ne_zero (f := fun z => ((j z : Circle) : ℂ))
    (by fun_prop) (fun z => Circle.coe_ne_zero _)
  have hgc : Continuous g := continuousOn_univ.mp hg
  refine not_injective_real (f := fun z => (g z).im) (by fun_prop) fun x y hxy => ?_
  have hre : ∀ z, (g z).re = 0 := by
    intro z
    have h1 : ‖((j z : Circle) : ℂ)‖ = 1 := Circle.norm_coe _
    have h2 : ((j z : Circle) : ℂ) = Complex.exp (g z) := hfg z (mem_univ _)
    rw [h2, Complex.norm_exp] at h1
    simpa using h1
  have hgg : g x = g y := Complex.ext (by rw [hre, hre]) hxy
  refine hinj (Circle.ext ?_)
  have h2 : ((j x : Circle) : ℂ) = Complex.exp (g x) := hfg x (mem_univ _)
  have h3 : ((j y : Circle) : ℂ) = Complex.exp (g y) := hfg y (mem_univ _)
  rw [h2, h3, hgg]
theorem not_image_ball_subset_oArc {G : Set S} (hG : IsOArc G) {w : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    {g : ℂ → S} (hgc : ContinuousOn g (ball w ρ)) (hgi : InjOn g (ball w ρ)) :
    ¬ g '' ball w ρ ⊆ G := by
  intro hsub
  obtain ⟨φ⟩ := hG
  let k : ℂ → ℂ := fun z => w + ((ρ / (1 + ‖z‖) : ℝ) : ℂ) * z
  have hkc : Continuous k := by
    refine continuous_const.add (Continuous.mul ?_ continuous_id)
    refine Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop) fun z => ?_)
    positivity
  have hkm : ∀ z, k z ∈ ball w ρ := fun z => by
    rw [mem_ball, dist_eq_norm]
    simp only [k, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg z]
  have hki : Function.Injective k := by
    intro z z' he
    have h1 : ((ρ / (1 + ‖z‖) : ℝ) : ℂ) * z = ((ρ / (1 + ‖z'‖) : ℝ) : ℂ) * z' :=
      add_left_cancel he
    have h2 := congrArg norm h1
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h2
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), div_mul_eq_mul_div,
      div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)] at h2
    have h3 : ‖z‖ = ‖z'‖ := by
      have h4 : ρ * (‖z‖ - ‖z'‖) = 0 := by linarith
      have := (mul_eq_zero.mp h4).resolve_left hρ.ne'
      linarith
    rw [h3] at h1
    have h5 : ((ρ / (1 + ‖z'‖) : ℝ) : ℂ) ≠ 0 := by
      have : ρ / (1 + ‖z'‖) ≠ 0 := by positivity
      exact_mod_cast this
    exact mul_left_cancel₀ h5 h1
  let j : ℂ → Circle := fun z => φ.symm ⟨g (k z), hsub ⟨_, hkm z, rfl⟩⟩
  refine not_injective_circle (j := j) ?_ ?_
  · refine φ.symm.continuous.comp (Continuous.subtype_mk ?_ _)
    exact hgc.comp_continuous hkc hkm
  · intro z z' he
    have h1 := congrArg Subtype.val (φ.symm.injective he)
    exact hki (hgi (hkm z) (hkm z') h1)
theorem secondCountable_of_manifold [CompactSpace S] (hman : ∀ x : S, IsManifoldPoint x) :
    SecondCountableTopology S := by
  choose U V hU hV hx he using hman
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU fun x _ => mem_iUnion.mpr ⟨x, hx x⟩
  have hsc : ∀ i : t, SecondCountableTopology (U i.1) := fun i => by
    obtain ⟨e⟩ := he i.1
    have : SecondCountableTopology (EuclideanHalfSpace 2) :=
      inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
    exact e.secondCountableTopology
  refine @TopologicalSpace.secondCountableTopology_of_countable_cover S _ t _ (fun i => U i.1) hsc
    (fun i => hU i.1) ?_
  rw [eq_univ_iff_forall]
  intro x
  obtain ⟨i, hi⟩ := mem_iUnion.mp (ht (mem_univ x))
  obtain ⟨hi', hxi⟩ := mem_iUnion.mp hi
  exact mem_iUnion.mpr ⟨⟨i, hi'⟩, hxi⟩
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
theorem isOpen_image (c : BallChart R U h g) {V : Set ℂ} (hV : IsOpen V) (hsub : V ⊆ ball 0 R) :
    IsOpen (g '' V) := by
  have : g '' V = U ∩ h ⁻¹' V := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨c.gm (hsub hz), ?_⟩
      show h (g z) ∈ V
      rwa [c.hg (hsub hz)]
    · rintro ⟨h1, h2⟩
      exact ⟨h x, h2, c.gh h1⟩
  rw [this]
  exact c.hc.isOpen_inter_preimage c.isOpen hV
theorem rotate (c : BallChart R U h g) (u : Circle) :
    BallChart R U (fun x => (u⁻¹ : Circle) * h x) (fun z => g ((u : ℂ) * z)) := by
  have hmem : ∀ z : ℂ, z ∈ ball (0 : ℂ) R → (u : ℂ) * z ∈ ball (0 : ℂ) R := fun z hz => by
    simpa [norm_mul] using hz
  have hmem' : ∀ z : ℂ, z ∈ ball (0 : ℂ) R → ((u⁻¹ : Circle) : ℂ) * z ∈ ball (0 : ℂ) R :=
    fun z hz => by simpa [norm_mul] using hz
  have hcan : ∀ z : ℂ, (u : ℂ) * (((u⁻¹ : Circle) : ℂ) * z) = z := fun z => by
    rw [← mul_assoc, ← Circle.coe_mul]
    simp
  have hcan' : ∀ z : ℂ, ((u⁻¹ : Circle) : ℂ) * ((u : ℂ) * z) = z := fun z => by
    rw [← mul_assoc, ← Circle.coe_mul]
    simp
  refine ⟨c.isOpen, ContinuousOn.mul continuousOn_const c.hc, ?_, ?_, ?_, ?_, ?_⟩
  · exact c.gc.comp (by fun_prop) hmem
  · exact fun x hx => hmem' _ (c.hm hx)
  · exact fun z hz => c.gm (hmem z hz)
  · intro x hx
    show g ((u : ℂ) * (((u⁻¹ : Circle) : ℂ) * h x)) = x
    rw [hcan, c.gh hx]
  · intro z hz
    show ((u⁻¹ : Circle) : ℂ) * h (g ((u : ℂ) * z)) = z
    rw [c.hg (hmem z hz), hcan']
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
theorem not_hasLogOn_of_two_sides {A B : Set ℂ} (hA : IsPreconnected A) (hB : IsPreconnected B)
    (hAs : ∀ z ∈ A, z ∈ Complex.slitPlane) (hBs : ∀ z ∈ B, -z ∈ Complex.slitPlane) {ρ τ : ℝ}
    (hρ : 0 < ρ) (hτ : τ ∈ Ioo 0 Real.pi) {p q : ℂ}
    (hp : p = ρ * Complex.exp (-τ * Complex.I)) (hq : q = ρ * Complex.exp (τ * Complex.I))
    (hpA : p ∈ A) (hqA : q ∈ A) (hpB : p ∈ B) (hqB : q ∈ B) :
    ¬ HasLogOn (A ∪ B) fun z => z := by
  rintro ⟨f, hfc, hf⟩
  have hpi := Real.pi_pos
  have hlogA : ∀ z ∈ A, Complex.exp (f z - Complex.log z) = 1 := fun z hz => by
    rw [Complex.exp_sub, ← hf z (.inl hz), Complex.exp_log (Complex.slitPlane_ne_zero (hAs z hz)),
      div_self (Complex.slitPlane_ne_zero (hAs z hz))]
  have hne : ∀ z ∈ B, z ≠ 0 := fun z hz h0 => by
    have := Complex.slitPlane_ne_zero (hBs z hz)
    simp [h0] at this
  have hlogB : ∀ z ∈ B, Complex.exp (f z - Complex.log (-z)) = -1 := fun z hz => by
    have h1 := hne z hz
    rw [Complex.exp_sub, ← hf z (.inr hz), Complex.exp_log (Complex.slitPlane_ne_zero (hBs z hz))]
    field_simp
  have hcA : ContinuousOn (fun z => f z - Complex.log z) A :=
    (hfc.mono subset_union_left).sub (continuousOn_id.clog hAs)
  have hcB : ContinuousOn (fun z => f z - Complex.log (-z) - Real.pi * Complex.I) B := by
    refine ((hfc.mono subset_union_right).sub ?_).sub continuousOn_const
    exact (continuousOn_id.neg).clog hBs
  have e1 := eq_of_exp_eq_one hA hcA hlogA hpA hqA
  have e2 := eq_of_exp_eq_one hB hcB (fun z hz => by
    rw [Complex.exp_sub, hlogB z hz, Complex.exp_pi_mul_I]
    simp) hpB hqB
  have hl : ∀ θ : ℝ, -Real.pi < θ → θ ≤ Real.pi →
      Complex.log (ρ * Complex.exp (θ * Complex.I)) = Real.log ρ + θ * Complex.I := fun θ h1 h2 => by
    rw [Complex.log_ofReal_mul hρ (Complex.exp_ne_zero _), Complex.log_exp (by simpa) (by simpa)]
  have hminus : ∀ θ : ℝ, -(ρ * Complex.exp (θ * Complex.I)) =
      ρ * Complex.exp (((θ - Real.pi : ℝ) : ℂ) * Complex.I) := fun θ => by
    push_cast
    rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]
    ring
  have hminus' : ∀ θ : ℝ, -(ρ * Complex.exp (θ * Complex.I)) =
      ρ * Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) := fun θ => by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have hp' : p = ρ * Complex.exp (((-τ : ℝ) : ℂ) * Complex.I) := by simpa using hp
  have l1 := hl τ (by linarith [hτ.1]) hτ.2.le
  have l2 := hl (-τ) (by linarith [hτ.2]) (by linarith [hτ.1])
  have l3 := hl (τ - Real.pi) (by linarith [hτ.1]) (by linarith [hτ.2])
  have l4 := hl (-τ + Real.pi) (by linarith [hτ.2]) (by linarith [hτ.1])
  rw [← hq] at l1
  rw [← hp'] at l2
  rw [← hminus, ← hq] at l3
  rw [← hminus', ← hp'] at l4
  rw [l1, l2] at e1
  simp only [l3, l4] at e2
  have h0 : (2 * Real.pi : ℂ) * Complex.I = 0 := by
    push_cast at e1 e2
    linear_combination e1 - e2
  have h1 : (2 * Real.pi : ℂ) * Complex.I ≠ 0 := by
    simp [Real.pi_ne_zero]
  exact h1 h0
theorem closedBall_subset_inner {P : Set ℂ} (hP : Nonempty (Circle ≃ₜ P))
    (h2 : Disjoint P (closedBall 0 2)) (h3 : P ⊆ ball 0 3) (hlog : ¬ HasLogOn P fun z => z) :
    closedBall 0 2 ⊆ inner P ∧ closedInner P ⊆ ball 0 3 := by
  obtain ⟨φ⟩ := id hP
  have J := isJordanParts φ
  obtain ⟨r, hr, hPr⟩ : ∃ r < (3 : ℝ), 0 ≤ r ∧ P ⊆ closedBall 0 r := by
    by_cases hne : P.Nonempty
    · obtain ⟨z, hz, hmax⟩ := J.isCompact.exists_isMaxOn hne continuous_norm.continuousOn
      refine ⟨‖z‖, mem_ball_zero_iff.mp (h3 hz), norm_nonneg _, fun w hw => ?_⟩
      exact mem_closedBall_zero_iff.mpr (hmax hw)
    · exact ⟨0, by norm_num, le_rfl, fun w hw => absurd ⟨w, hw⟩ hne⟩
  obtain ⟨hr0, hPr⟩ := hPr
  have houter : (closedBall (0 : ℂ) r)ᶜ ⊆ outer P := by
    have hconn := isPreconnected_compl_closedBall r hr0
    have hdisj : (closedBall (0 : ℂ) r)ᶜ ⊆ inner P ∪ outer P := by
      rw [J.union_eq]
      exact fun z hz hzP => hz (hPr hzP)
    rcases hconn.subset_or_subset J.isOpen_inner J.isOpen_outer J.disjoint hdisj with h | h
    · exfalso
      obtain ⟨R, hR⟩ := J.isBounded_inner.subset_closedBall 0
      have hmem : ((max R r + 1 : ℝ) : ℂ) ∈ (closedBall (0 : ℂ) r)ᶜ := by
        have : ‖((max R r + 1 : ℝ) : ℂ)‖ = max R r + 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
          have := le_max_right R r
          linarith
        simp only [mem_compl_iff, mem_closedBall_zero_iff, this, not_le]
        linarith [le_max_right R r]
      have := hR (h hmem)
      simp only [mem_closedBall_zero_iff] at this
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
        have := le_max_right R r
        linarith)] at this
      linarith [le_max_left R r]
    · exact h
  have hinner : inner P ⊆ closedBall 0 r := fun z hz => by
    by_contra hcon
    exact Set.disjoint_left.mp J.disjoint hz (houter hcon)
  have h0P : (0 : ℂ) ∉ P := fun h => Set.disjoint_left.mp h2 h (by simp)
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 2, z ∈ inner P ∪ outer P := fun z hz => by
    rw [J.union_eq]
    exact fun h => Set.disjoint_left.mp h2 h hz
  have hball := (convex_closedBall (0 : ℂ) 2).isPreconnected
  have h0mem : (0 : ℂ) ∈ closedBall (0 : ℂ) 2 := by simp
  have hc := hball.subset_or_subset J.isOpen_inner J.isOpen_outer J.disjoint hmem
  have hin : closedBall 0 2 ⊆ inner P := by
    rcases hc with h | h
    · exact h
    exfalso
    have h4 : (4 : ℂ) ∈ outer P := houter (by
      simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le]
      norm_num
      linarith)
    have h0o : (0 : ℂ) ∈ outer P := h h0mem
    have hcomp : (4 : ℂ) ∈ connectedComponentIn Pᶜ 0 := by
      have hsub : outer P ⊆ Pᶜ := fun z hz => hz.1
      exact J.isConnected_outer.isPreconnected.subset_connectedComponentIn h0o hsub h4
    have hl := hasLogOn_div_of_same_component J.isCompact.isClosed h0P hcomp
    have hl2 : HasLogOn P fun z : ℂ => 4 - z := hasLogOn_of_slitPlane (by fun_prop) fun z hz => by
      left
      have h5 : ‖z‖ < 3 := mem_ball_zero_iff.mp (h3 hz)
      have h6 := (abs_le.mp (Complex.abs_re_le_norm z)).2
      simp only [Complex.sub_re]
      norm_num
      linarith
    have hl3 : HasLogOn P fun _ : ℂ => (-1 : ℂ) := hasLogOn_const (by norm_num)
    refine hlog ((((hl.inv).mul hl2).mul hl3).congr fun z hz => ?_)
    have hz0 : z ≠ 0 := fun h => h0P (h ▸ hz)
    have hz4 : z - 4 ≠ 0 := fun h => by
      have h5 : ‖z‖ < 3 := mem_ball_zero_iff.mp (h3 hz)
      rw [sub_eq_zero.mp h] at h5
      norm_num at h5
    simp only [sub_zero]
    field_simp
    ring
  refine ⟨hin, union_subset ?_ h3⟩
  exact hinner.trans (closedBall_subset_ball hr)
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
theorem isOpenEmbedding_inclusion_of_isOpen {Δ V : Set S} (hV : IsOpen V) (hsub : V ⊆ Δ) :
    IsOpenEmbedding (fun v : V => (⟨v.1, hsub v.2⟩ : Δ)) := by
  have he₂ : IsOpenEmbedding (Subtype.val : V → S) := hV.isOpenEmbedding_subtypeVal
  refine .of_continuous_injective_isOpenMap
    (Continuous.subtype_mk continuous_subtype_val _)
    (fun a b h => Subtype.ext (show a.1 = b.1 from congrArg (Subtype.val : Δ → S) h)) fun W hW => ?_
  have h2 : IsOpen ((Subtype.val : V → S) '' W) := he₂.isOpenMap _ hW
  have h3 : (fun v : V => (⟨v.1, hsub v.2⟩ : Δ)) '' W = Subtype.val ⁻¹' ((Subtype.val : V → S) '' W) := by
    ext ⟨z, hz⟩
    constructor
    · rintro ⟨w, hw, he⟩
      exact ⟨w, hw, congrArg Subtype.val he⟩
    · rintro ⟨w, hw, he⟩
      exact ⟨w, hw, Subtype.ext he⟩
  rw [h3]
  exact h2.preimage continuous_subtype_val
theorem subset_discInt_of_isOpen {Δ V : Set S} (hint : ∀ x ∈ V, IsInteriorPoint x)
    (hV : IsOpen V) (hsub : V ⊆ Δ) : V ⊆ discInt Δ := by
  intro x hx
  refine ⟨hsub hx, ?_⟩
  rintro ⟨y, hy, rfl⟩
  apply hy
  have he₂ : IsOpenEmbedding (Subtype.val : V → S) := hV.isOpenEmbedding_subtypeVal
  have h1 : IsInteriorPoint (⟨y.1, hx⟩ : V) :=
    (isInteriorPoint_iff_of_isOpenEmbedding he₂ (x := ⟨y.1, hx⟩)).mp (hint y.1 hx)
  exact isInteriorPoint_of_isOpenEmbedding (isOpenEmbedding_inclusion_of_isOpen hV hsub) h1
theorem isInteriorPoint_of_mem_discInt (hman : ∀ x : S, IsManifoldPoint x) {D : Set S}
    (hD : IsClosedDisc D) {x : S} (hx : x ∈ discInt D) : IsInteriorPoint x := by
  have hV := hD.isOpen_discInt hman
  have hsub : discInt D ⊆ D := discInt_subset D
  have h1 : IsInteriorPoint (⟨x, hx.1⟩ : D) := by
    by_contra hcon
    exact hx.2 ⟨⟨x, hx.1⟩, hcon, rfl⟩
  have h2 : IsInteriorPoint (⟨x, hx⟩ : discInt D) :=
    (isInteriorPoint_iff_of_isOpenEmbedding (isOpenEmbedding_inclusion_of_isOpen hV hsub)
      (x := ⟨x, hx⟩)).mp h1
  exact isInteriorPoint_of_isOpenEmbedding hV.isOpenEmbedding_subtypeVal h2
theorem discInt_mono (hman : ∀ x : S, IsManifoldPoint x) {D E : Set S} (hD : IsClosedDisc D)
    (h : D ⊆ E) : discInt D ⊆ discInt E :=
  subset_discInt_of_isOpen (fun _ hx => isInteriorPoint_of_mem_discInt hman hD hx)
    (hD.isOpen_discInt hman) ((discInt_subset D).trans h)
theorem exists_tame_curve [CompactSpace S] [T2Space S] (hman : ∀ x : S, IsManifoldPoint x)
    {U : Set S} {h : S → ℂ} {g : ℂ → S} (c : BallChart 3 U h g) (G : List (unitInterval → S)) (hG : ∀ γ ∈ G, IsArcMap γ)
    {r ρ : ℝ} (hr2 : 2 < r) (hr3 : r < 3) (hρ : 0 < ρ) (hfree : ∀ z ∈ ball (r : ℂ) ρ, ∀ γ ∈ G, g z ∉ range γ) :
    ∃ P E : Set S, IsOArc P ∧ FinConn (P \ ⋃ γ ∈ G, range γ) ∧ IsClosedDisc E ∧ discBd E = P ∧
      g '' closedBall 0 2 ⊆ E ∧ E ⊆ U ∧ Disjoint P (g '' closedBall 0 2) := by
  classical
  have hsc := secondCountable_of_manifold hman
  letI : MetricSpace S := TopologicalSpace.metrizableSpaceMetric S
  have hpi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  set τ : ℝ := min 1 (ρ / (2 * r)) with hτdef
  have hτ0 : 0 < τ := lt_min one_pos (by positivity)
  have hτ1 : τ ≤ 1 := min_le_left _ _
  have hτ2 : r * τ < ρ := by
    have h3 : τ ≤ ρ / (2 * r) := min_le_right _ _
    have h4 : r * τ ≤ r * (ρ / (2 * r)) := mul_le_mul_of_nonneg_left h3 (by linarith)
    have h5 : r * (ρ / (2 * r)) = ρ / 2 := by
      field_simp
    linarith
  obtain ⟨a₀, b₀, hab, ha₀, hb₀, -⟩ := circle_two_arcs' (Circle.exp (-τ)) (θ := 2 * τ)
    ⟨by positivity, by nlinarith⟩
  have hrpos : (0 : ℝ) < r := by linarith
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hrpos.ne'
  let κ : Circle → ℂ := fun w => (r : ℂ) * w
  have hκc : Continuous κ := by fun_prop
  have hκi : Function.Injective κ := fun w w' he =>
    Circle.ext (mul_left_cancel₀ hrc he)
  have hκn : ∀ w, ‖κ w‖ = r := fun w => by
    simp [κ, abs_of_pos hrpos]
  let Ω₀ : Set ℂ := {z | 2 < ‖z‖ ∧ ‖z‖ < 3}
  have hΩ₀ : IsOpen Ω₀ := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hΩ₀b : Ω₀ ⊆ ball 0 3 := fun z hz => mem_ball_zero_iff.mpr hz.2
  have hκΩ : ∀ w, κ w ∈ Ω₀ := fun w => ⟨by rw [hκn]; exact hr2, by rw [hκn]; exact hr3⟩
  have hκb : ∀ w, κ w ∈ ball (0 : ℂ) 3 := fun w => hΩ₀b (hκΩ w)
  have hslit : ∀ w : Circle, (w : ℂ) ≠ -1 → κ w ∈ Complex.slitPlane := fun w hw => by
    have h1 := circle_mem_slitPlane hw
    rw [Complex.mem_slitPlane_iff] at h1 ⊢
    simp only [κ, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, add_zero]
    rcases h1 with h1 | h1
    · exact .inl (mul_pos hrpos h1)
    · exact .inr (mul_ne_zero hrpos.ne' h1)
  have hslit' : ∀ w : Circle, (w : ℂ) ≠ 1 → -κ w ∈ Complex.slitPlane := fun w hw => by
    have h1 : -κ w = κ (-w) := by
      simp [κ]
    rw [h1]
    refine hslit (-w) fun h => hw ?_
    simpa using h
  have ha₀ne : ∀ s, (a₀ s : ℂ) ≠ -1 := fun s he => by
    have h1 : a₀ s = Circle.exp Real.pi := Circle.ext (by simpa using he)
    rw [ha₀, ← Circle.exp_add] at h1
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h1
    have hs0 := s.2.1
    have hs1 := s.2.2
    have h2 : -τ ≤ -τ + s.1 * (2 * τ) := by nlinarith
    have h3 : -τ + s.1 * (2 * τ) ≤ τ := by nlinarith
    rcases le_or_gt 0 m with h | h
    · have h4 : (0 : ℝ) ≤ m := by exact_mod_cast h
      nlinarith
    · have h4 : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
      nlinarith
  have hb₀ne : ∀ s, (b₀ s : ℂ) ≠ 1 := fun s he => by
    have h1 : b₀ s = Circle.exp 0 := Circle.ext (by simpa using he)
    rw [hb₀, ← Circle.exp_add] at h1
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h1
    have hs0 := s.2.1
    have hs1 := s.2.2
    have hτ3 : 2 * τ ≤ 2 := by linarith
    have hlow : 2 * τ ≤ 2 * Real.pi - s.1 * (2 * Real.pi - 2 * τ) := by nlinarith
    have hup : 2 * Real.pi - s.1 * (2 * Real.pi - 2 * τ) ≤ 2 * Real.pi := by nlinarith
    rcases le_or_gt m 0 with h | h
    · have h4 : (m : ℝ) ≤ 0 := by exact_mod_cast h
      nlinarith
    · have h4 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      nlinarith
  let a : unitInterval → S := fun s => g (κ (a₀ s))
  let b : unitInterval → S := fun s => g (κ (b₀ s))
  have hgκc : Continuous fun w => g (κ w) := c.gc.comp_continuous hκc hκb
  have hgκi : Function.Injective fun w => g (κ w) := fun w w' he =>
    hκi (c.hg.injOn.eq_iff (hκb w) (hκb w') |>.mp he)
  have ha : IsArcMap a := ⟨hgκc.comp hab.1.1, hgκi.comp hab.1.2⟩
  have hb : IsArcMap b := ⟨hgκc.comp hab.2.1, hgκi.comp hab.2.2⟩
  have hp0 : κ (a₀ 0) = (r : ℂ) * Complex.exp (-τ * Complex.I) := by
    simp only [κ, ha₀, Set.Icc.coe_zero, zero_mul, ← Circle.exp_add, Circle.coe_exp]
    congr 2
    push_cast
    ring
  have hq0 : κ (a₀ 1) = (r : ℂ) * Complex.exp (τ * Complex.I) := by
    simp only [κ, ha₀, Set.Icc.coe_one, one_mul, ← Circle.exp_add, Circle.coe_exp]
    congr 2
    push_cast
    ring
  have hnear : ∀ θ : ℝ, |θ| ≤ τ → (r : ℂ) * Complex.exp (θ * Complex.I) ∈ ball (r : ℂ) ρ := by
    intro θ hθ
    rw [mem_ball, dist_eq_norm]
    have h1 : (r : ℂ) * Complex.exp (θ * Complex.I) - r = r * (Complex.exp (θ * Complex.I) - 1) := by
      ring
    rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos]
    have h2 : ‖Complex.exp (θ * Complex.I) - 1‖ ≤ ‖θ‖ := by
      have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
      rwa [mul_comm] at this
    rw [Real.norm_eq_abs] at h2
    calc r * ‖Complex.exp (θ * Complex.I) - 1‖ ≤ r * τ :=
          mul_le_mul_of_nonneg_left (h2.trans hθ) hrpos.le
      _ < ρ := hτ2
  have hpG : ∀ γ ∈ G, g (κ (a₀ 0)) ∉ range γ := fun γ hγ => by
    rw [hp0]
    exact hfree _ (by simpa using hnear (-τ) (by rw [abs_neg, abs_of_pos hτ0])) γ hγ
  have hqG : ∀ γ ∈ G, g (κ (a₀ 1)) ∉ range γ := fun γ hγ => by
    rw [hq0]
    exact hfree _ (hnear τ (by rw [abs_of_pos hτ0])) γ hγ
  let Na : Set ℂ := Ω₀ ∩ Complex.slitPlane
  let Nb : Set ℂ := Ω₀ ∩ (fun z => -z) ⁻¹' Complex.slitPlane
  have hNa : IsOpen Na := hΩ₀.inter Complex.isOpen_slitPlane
  have hNb : IsOpen Nb := hΩ₀.inter (Complex.isOpen_slitPlane.preimage continuous_neg)
  have hNaS : IsOpen (g '' Na) := c.isOpen_image hNa fun z hz => hΩ₀b hz.1
  have hNbS : IsOpen (g '' Nb) := c.isOpen_image hNb fun z hz => hΩ₀b hz.1
  have haN : range a ⊆ g '' Na := by
    rintro _ ⟨s, rfl⟩
    exact ⟨_, ⟨hκΩ _, hslit _ (ha₀ne s)⟩, rfl⟩
  have hbN : range b ⊆ g '' Nb := by
    rintro _ ⟨s, rfl⟩
    exact ⟨_, ⟨hκΩ _, hslit' _ (hb₀ne s)⟩, rfl⟩
  obtain ⟨ε₁, hε₁, hth₁⟩ := (isCompact_range ha.1).exists_thickening_subset_open hNaS haN
  obtain ⟨ε₂, hε₂, hth₂⟩ := (isCompact_range hb.1).exists_thickening_subset_open hNbS hbN
  have hab' : IsTwoArcs a b := ⟨ha, hb, congrArg (fun w => g (κ w)) hab.3,
    congrArg (fun w => g (κ w)) hab.4, fun s t he => hab.5 s t (hgκi he)⟩
  obtain ⟨a', b', ha', hb', ha'0, ha'1, hb'0, hb'1, hm', hra, hrb, htame⟩ :=
    exists_tame_pair G hG ha hb hab'.3 hab'.4 hab'.5 hpG hqG (lt_min hε₁ hε₂)
  have hra' : range a' ⊆ g '' Na :=
    (hra.trans (thickening_mono (min_le_left _ _) _)).trans hth₁
  have hrb' : range b' ⊆ g '' Nb :=
    (hrb.trans (thickening_mono (min_le_right _ _) _)).trans hth₂
  set P : Set S := range a' ∪ range b' with hPdef
  have hPO : IsOArc P := oArc_of_two_arcs ha' hb' (ha'0.trans hb'0.symm) (ha'1.trans hb'1.symm) hm'
  have hPN : P ⊆ g '' Ω₀ := union_subset
    (hra'.trans (image_mono inter_subset_left)) (hrb'.trans (image_mono inter_subset_left))
  have hPU : P ⊆ U := hPN.trans (image_subset_iff.mpr fun z hz => c.gm (hΩ₀b hz))
  have hhP : ∀ x ∈ P, h x ∈ Ω₀ := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := hPN hx
    rwa [c.hg (hΩ₀b hz)]
  have hQ : IsOArc (h '' P) :=
    hPO.image (c.hc.mono hPU) (c.gc.mono fun z hz => by
      obtain ⟨x, hx, rfl⟩ := hz
      exact hΩ₀b (hhP x hx)) (c.gh.mono hPU)
  have hlog : ¬ HasLogOn (h '' P) fun z => z := by
    have hAc : IsPreconnected (h '' range a') := (isPreconnected_range ha'.1).image _
      (c.hc.mono (subset_union_left.trans hPU))
    have hBc : IsPreconnected (h '' range b') := (isPreconnected_range hb'.1).image _
      (c.hc.mono (subset_union_right.trans hPU))
    have hp' : h (a' 0) = (r : ℂ) * Complex.exp (-τ * Complex.I) := by
      rw [ha'0]
      show h (g (κ (a₀ 0))) = _
      rw [c.hg (hκb _), hp0]
    have hq' : h (a' 1) = (r : ℂ) * Complex.exp (τ * Complex.I) := by
      rw [ha'1]
      show h (g (κ (a₀ 1))) = _
      rw [c.hg (hκb _), hq0]
    have := not_hasLogOn_of_two_sides hAc hBc (ρ := r) (τ := τ) ?_ ?_ hrpos ⟨hτ0, by linarith⟩
      hp' hq' ⟨_, ⟨0, rfl⟩, rfl⟩ ⟨_, ⟨1, rfl⟩, rfl⟩ ⟨_, ⟨0, rfl⟩, ?_⟩ ⟨_, ⟨1, rfl⟩, ?_⟩
    · rwa [hPdef, image_union]
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hra' hx
      rw [c.hg (hΩ₀b hz.1)]
      exact hz.2
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hrb' hx
      rw [c.hg (hΩ₀b hz.1)]
      exact hz.2
    · rw [hb'0, ha'0]
    · rw [hb'1, ha'1]
  obtain ⟨hin, hsub3⟩ := closedBall_subset_inner hQ (Set.disjoint_left.mpr fun z hz hz' => by
    obtain ⟨x, hx, rfl⟩ := hz
    have h1 := (hhP x hx).1
    have h2 : ‖h x‖ ≤ 2 := mem_closedBall_zero_iff.mp hz'
    linarith) (fun z hz => by
    obtain ⟨x, hx, rfl⟩ := hz
    exact hΩ₀b (hhP x hx)) hlog
  obtain ⟨hdQ, hdQb⟩ := isClosedDisc_closedInner hQ
  obtain ⟨hE, hEb⟩ := c.image_disc hdQ hsub3
  have hgP : g '' (h '' P) = P := by
    rw [image_image]
    exact (image_congr fun x hx => c.gh (hPU hx)).trans (image_id _)
  rw [hdQb, hgP] at hEb
  set E := g '' closedInner (h '' P) with hEdef
  have hEU : E ⊆ U := image_subset_iff.mpr fun z hz => c.gm (hsub3 hz)
  have hclosedin : g '' closedBall 0 2 ⊆ E := image_mono (hin.trans subset_union_left)
  have hb2 : closedBall (0 : ℂ) 2 ⊆ ball 0 3 := closedBall_subset_ball (by norm_num)
  refine ⟨P, E, hPO, htame, hE, hEb, hclosedin, hEU, Set.disjoint_left.mpr ?_⟩
  rintro x hx ⟨z, hz, rfl⟩
  have h1 := (hhP _ hx).1
  rw [c.hg (hb2 hz)] at h1
  have h2 : ‖z‖ ≤ 2 := mem_closedBall_zero_iff.mp hz
  linarith
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric Filter

theorem isClosedDisc_of_convex {K : Set ℂ} (hc : Convex ℝ K) (hne : (interior K).Nonempty)
    (hb : Bornology.IsBounded K) (hcl : IsClosed K) :
    IsClosedDisc K ∧ discBd K = frontier K := by
  obtain ⟨Ψ, -, h2, h3⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hne hb
  rw [hcl.closure_eq] at h2
  have hK : K = Ψ.symm '' closedBall 0 1 := by
    rw [← h2, image_image]
    simp
  have hF : frontier K = Ψ.symm '' sphere 0 1 := by
    rw [← h3, image_image]
    simp
  obtain ⟨h4, h5⟩ := isClosedDisc_closedBall.1.image (f := Ψ.symm) (f' := Ψ)
    Ψ.symm.continuous.continuousOn Ψ.continuous.continuousOn fun z _ => Ψ.apply_symm_apply z
  rw [isClosedDisc_closedBall.2] at h5
  rw [hK, hF] at *
  exact ⟨h4, h5⟩
variable {S : Type} [TopologicalSpace S]
noncomputable def cis' (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)
theorem norm_cis' (θ : ℝ) : ‖cis' θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric Filter

variable {S : Type} [TopologicalSpace S]
theorem IsChart.rotate {D : Set S} {h : S → ℂ} {g : ℂ → S} (c : IsChart D h g) (ρ : ℝ) :
    IsChart D (fun x => cis' (-ρ) * h x) (fun z => g (cis' ρ * z)) := by
  have hmul : ∀ (θ : ℝ) (z : ℂ), ‖cis' θ * z‖ = ‖z‖ := fun θ z => by rw [norm_mul, norm_cis', one_mul]
  have hcan : ∀ (θ : ℝ) (z : ℂ), cis' θ * (cis' (-θ) * z) = z := fun θ z => by
    rw [← mul_assoc, cis', cis', ← Complex.exp_add]
    simp
  have hcan' : ∀ (θ : ℝ) (z : ℂ), cis' (-θ) * (cis' θ * z) = z := fun θ z => by
    have := hcan (-θ) z
    rwa [neg_neg] at this
  have hball : ∀ θ, MapsTo (fun z => cis' θ * z) (closedBall (0 : ℂ) 1) (closedBall 0 1) := fun θ z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢
    show ‖cis' θ * z‖ ≤ 1
    rwa [hmul]
  refine ⟨continuousOn_const.mul c.hc, c.gc.comp (continuousOn_const.mul continuousOn_id) (hball ρ),
    fun x hx => hball (-ρ) (c.hm hx), fun z hz => c.gm (hball ρ hz), fun x hx => ?_, fun z hz => ?_, ?_⟩
  · show g (cis' ρ * (cis' (-ρ) * h x)) = x
    rw [hcan]
    exact c.gh hx
  · show cis' (-ρ) * h (g (cis' ρ * z)) = z
    rw [c.hg (hball ρ hz), hcan']
  · have h1 : (fun x => cis' (-ρ) * h x) '' discBd D = (fun z => cis' (-ρ) * z) '' (h '' discBd D) := by
      rw [image_image]
    rw [h1, c.bd]
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hw ⊢
      show ‖cis' (-ρ) * w‖ = 1
      rwa [hmul]
    · intro hz
      refine ⟨cis' ρ * z, ?_, hcan' ρ z⟩
      rw [mem_sphere_zero_iff_norm] at hz ⊢
      rwa [hmul]
theorem cis'_mul (a b : ℝ) : cis' a * cis' b = cis' (a + b) := by
  rw [cis', cis', cis', ← Complex.exp_add]
  congr 1
  push_cast
  ring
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
end GraphMinor.Surface
end
section
namespace GraphMinor.GM07
open Set Topology Classical GraphMinor.Surface GraphMinor.GM11

variable {S : Type} [TopologicalSpace S]
theorem pathComponentIn_mem_arcComponentsIn {F : Set S} {x : S} (hx : x ∈ F) :
    pathComponentIn F x ∈ arcComponentsIn F := by
  refine ⟨⟨x, mem_pathComponentIn_self hx⟩, pathComponentIn_subset,
    isPathConnected_pathComponentIn hx, ?_⟩
  intro D hDF hD hxD
  exact Subset.antisymm (hD.subset_pathComponentIn (hxD (mem_pathComponentIn_self hx)) hDF) hxD
def IsSurfaceForest (H : Drawing S) : Prop :=
  H.IsProper ∧ IsGraphForest H.toGraph
def IsSimplyConnectedSubset (Z : Set S) : Prop :=
  IsArcConnected Z ∧
    ∀ F : Set S, IsOArc F → F ⊆ Z → ∃ Δ : Set S, IsClosedDisc Δ ∧ discBd Δ = F ∧ Δ ⊆ Z
end GraphMinor.GM07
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
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval

noncomputable def arcParam (z : Circle) : C(I, Circle) :=
  ⟨fun t => z * Circle.exp (2 * Real.pi * t), by fun_prop⟩
theorem arcParam_apply (z : Circle) (t : I) : arcParam z t = z * Circle.exp (2 * Real.pi * t) := by
  simp [arcParam]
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
theorem isQuotientMap_arcParam_prod (z : Circle) :
    IsQuotientMap ((arcParam z).prodMap (ContinuousMap.id I)) := by
  have hc := ((arcParam z).prodMap (ContinuousMap.id I)).continuous
  exact hc.isClosedMap.isQuotientMap hc ((arcParam_surjective z).prodMap Function.surjective_id)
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
noncomputable def cylinderLift {T : Type} [TopologicalSpace T] (z : Circle) (F : C(I × I, T))
    (h : ∀ v, F (0, v) = F (1, v)) : C(Circle × I, T) :=
  (isQuotientMap_arcParam_prod z).lift F (cylinder_factors z F h)
@[simp] theorem cylinderLift_apply {T : Type} [TopologicalSpace T] (z : Circle) (F : C(I × I, T))
    (h : ∀ v, F (0, v) = F (1, v)) (t v : I) :
    cylinderLift z F h (arcParam z t, v) = F (t, v) :=
  DFunLike.congr_fun ((isQuotientMap_arcParam_prod z).lift_comp F (cylinder_factors z F h))
    (t, v)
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

variable {S : Type} [TopologicalSpace S]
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
end GraphMinor.GM11
end
section
namespace GraphMinor.Surface
open Set Topology Metric Filter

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
open Set Topology

variable {X : Type} [TopologicalSpace X]
noncomputable def extI (a : unitInterval → X) (t : ℝ) : X := a (projIcc 0 1 zero_le_one t)
theorem continuous_extI {a : unitInterval → X} (ha : Continuous a) : Continuous (extI a) :=
  ha.comp continuous_projIcc
theorem extI_coe (a : unitInterval → X) (t : unitInterval) : extI a t = a t := by
  unfold extI
  rw [projIcc_val]
theorem extI_of_mem (a : unitInterval → X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : extI a t = a ⟨t, ht⟩ := extI_coe a ⟨t, ht⟩
noncomputable def pieceA (a : unitInterval → X) (s r : ℝ) (u : unitInterval) : X := extI a (s + u * (r - s))
theorem mix_mem {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ 1) (u : unitInterval) : s + u * (r - s) ∈ Icc (0 : ℝ) 1 := by
  have h0 := u.2.1
  have h1 := u.2.2
  have h2 : (u : ℝ) * (r - s) ≤ 1 * (r - s) := mul_le_mul_of_nonneg_right h1 (by linarith)
  have h3 : 0 ≤ (u : ℝ) * (r - s) := mul_nonneg h0 (by linarith)
  constructor <;> linarith
theorem isArcMap_pieceA {a : unitInterval → X} (ha : IsArcMap a) {s r : ℝ} (hs : 0 ≤ s) (hsr : s < r) (hr : r ≤ 1) :
    IsArcMap (pieceA a s r) := by
  refine ⟨(continuous_extI ha.1).comp (by fun_prop), fun u v he => ?_⟩
  have hu := mix_mem hs hsr.le hr u
  have hv := mix_mem hs hsr.le hr v
  simp only [pieceA, extI_of_mem a hu, extI_of_mem a hv] at he
  have h1 := congrArg Subtype.val (ha.2 he)
  have h2 : (u : ℝ) * (r - s) = v * (r - s) := by simpa using h1
  exact Subtype.ext (mul_right_cancel₀ (sub_pos.mpr hsr).ne' h2)
theorem pieceA_zero (a : unitInterval → X) (s r : ℝ) : pieceA a s r 0 = extI a s := by simp [pieceA]
theorem pieceA_one (a : unitInterval → X) (s r : ℝ) : pieceA a s r 1 = extI a r := by simp [pieceA]
theorem range_pieceA (a : unitInterval → X) {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ 1) :
    range (pieceA a s r) = extI a '' Icc s r := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    have h0 := u.2.1
    have h1 := u.2.2
    have h2 : (u : ℝ) * (r - s) ≤ 1 * (r - s) := mul_le_mul_of_nonneg_right h1 (by linarith)
    have h3 : 0 ≤ (u : ℝ) * (r - s) := mul_nonneg h0 (by linarith)
    exact ⟨_, ⟨by linarith, by linarith⟩, rfl⟩
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    rcases eq_or_lt_of_le hsr with rfl | hlt
    · have : t = s := le_antisymm h2 h1
      exact ⟨0, by simp [pieceA, this]⟩
    · have hd : 0 < r - s := sub_pos.mpr hlt
      refine ⟨⟨(t - s) / (r - s), div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by linarith)⟩, ?_⟩
      simp only [pieceA]
      congr 1
      field_simp
      ring
theorem IsLineWithEnds.symm {L : Set X} {u v : X} (h : IsLineWithEnds L u v) : IsLineWithEnds L v u := by
  obtain ⟨f, h0, h1⟩ := h
  refine ⟨unitInterval.symmHomeomorph.trans f, ?_, ?_⟩ <;> simp [h0, h1]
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
theorem IsLineWithEnds.isCompact {L : Set X} {u v : X} (h : IsLineWithEnds L u v) : IsCompact L := by
  obtain ⟨f, -, -⟩ := h
  have : L = range fun t => (f t).1 := by
    ext x
    constructor
    · intro hx
      exact ⟨f.symm ⟨x, hx⟩, by simp⟩
    · rintro ⟨t, rfl⟩
      exact (f t).2
  rw [this]
  exact isCompact_range (continuous_subtype_val.comp f.continuous)
theorem IsOArc.exists_ne {P : Set X} (hP : IsOArc P) (x : X) : ∃ y ∈ P, y ≠ x := by
  obtain ⟨φ⟩ := id hP
  by_cases h3 : (φ 1).1 = x
  · refine ⟨(φ (Circle.exp Real.pi)).1, (φ _).2, fun h4 => ?_⟩
    have h5 := φ.injective (Subtype.ext (h4.trans h3.symm))
    have h6 := congrArg (fun w : Circle => (w : ℂ)) h5
    simp at h6
    norm_num at h6
  · exact ⟨_, (φ 1).2, h3⟩
end GraphMinor.Surface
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
theorem IsLineWithEnds.isPreconnected_diff [T2Space X] {L : Set X} {u v : X} (h : IsLineWithEnds L u v) :
    IsPreconnected (L \ {u, v}) := by
  obtain ⟨a, ha, hr, h0, h1⟩ := h.exists_arc
  rw [IsLineWithEnds.diff_eq ha hr h0 h1]
  exact isPreconnected_Ioo.image _ (continuous_extI ha.1).continuousOn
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

variable {X : Type} [TopologicalSpace X] [T2Space X] {V : Set X} {E : Set (Set X)}
theorem IsOArc.exists_iota {P : Set X} (hP : IsOArc P) {v : X} (hv : v ∈ P) :
    ∃ ι : ℝ → X, Continuous ι ∧ ι 0 = v ∧ ι 1 = v ∧ InjOn ι (Ico 0 1) ∧ InjOn ι (Ioc 0 1) ∧ ι '' Ico 0 1 = P := by
  obtain ⟨φ⟩ := id hP
  obtain ⟨θ0, hθ0⟩ : ∃ θ : ℝ, Circle.exp θ = φ.symm ⟨v, hv⟩ := ⟨Complex.arg _, Circle.exp_arg _⟩
  let ι : ℝ → X := fun t => (φ (Circle.exp (θ0 + 2 * Real.pi * t))).1
  have hpi := Real.pi_pos
  have hinj : ∀ x y : ℝ, |x - y| < 1 → ι x = ι y → x = y := fun x y hxy he => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (φ.injective (Subtype.ext he))
    have h1 : x - y = m := by
      have h2 : (2 * Real.pi) * (x - y) = (2 * Real.pi) * m := by linarith
      exact mul_left_cancel₀ (by positivity) h2
    rw [h1] at hxy
    have h3 : |m| < 1 := by exact_mod_cast hxy
    have h4 : m = 0 := Int.abs_lt_one_iff.mp h3
    rw [h4] at h1
    simp only [Int.cast_zero] at h1
    linarith
  have h0 : ι 0 = v := by
    simp only [ι, mul_zero, add_zero, hθ0]
    simp
  have h1 : ι 1 = v := by
    have : Circle.exp (θ0 + 2 * Real.pi * 1) = Circle.exp θ0 := by
      rw [mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
    simp only [ι, this, hθ0]
    simp
  refine ⟨ι, ?_, h0, h1, ?_, ?_, ?_⟩
  · exact continuous_subtype_val.comp (φ.continuous.comp (Circle.exp.continuous.comp (by fun_prop)))
  · intro x hx y hy he
    exact hinj x y (abs_lt.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩) he
  · intro x hx y hy he
    exact hinj x y (abs_lt.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩) he
  · ext z
    constructor
    · rintro ⟨t, -, rfl⟩
      exact (φ _).2
    · intro hz
      obtain ⟨t, ht, e⟩ := exists_circle_angle (Circle.exp θ0) (φ.symm ⟨z, hz⟩)
      rw [← Circle.exp_add] at e
      refine ⟨t / (2 * Real.pi), ⟨by have := ht.1; positivity, ?_⟩, ?_⟩
      · rw [div_lt_one (by positivity)]
        exact ht.2
      · simp only [ι]
        rw [show 2 * Real.pi * (t / (2 * Real.pi)) = t by field_simp, ← e]
        simp
end GraphMinor.Surface
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval Metric

def tri : Set ℂ := {z | 0 ≤ z.im ∧ z.im ≤ 1 ∧ z.im / 2 ≤ z.re ∧ z.re ≤ 1 - z.im / 2}
theorem isClosed_tri : IsClosed tri := by
  have h₁ : Continuous fun z : ℂ => z.im := Complex.continuous_im
  have h₂ : Continuous fun z : ℂ => z.re := Complex.continuous_re
  exact (isClosed_le continuous_const h₁).inter ((isClosed_le h₁ continuous_const).inter
    ((isClosed_le (h₁.div_const 2) h₂).inter (isClosed_le h₂ (continuous_const.sub (h₁.div_const 2)))))
theorem convex_tri : Convex ℝ tri := by
  intro x hx y hy a b ha hb hab
  obtain ⟨x₁, x₂, x₃, x₄⟩ := hx
  obtain ⟨y₁, y₂, y₃, y₄⟩ := hy
  have e₁ : (a • x + b • y).im = a * x.im + b * y.im := by simp
  have e₂ : (a • x + b • y).re = a * x.re + b * y.re := by simp
  have hb' : b = 1 - a := by linarith
  subst hb'
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [e₁] <;> try rw [e₂]
  · positivity
  · nlinarith
  · nlinarith
  · nlinarith
theorem tri_subset_ball : tri ⊆ ball (0 : ℂ) 3 := by
  rintro z ⟨h₁, h₂, h₃, h₄⟩
  rw [mem_ball, dist_zero_right]
  have := Complex.norm_le_abs_re_add_abs_im z
  have h₅ : |z.re| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h₆ : |z.im| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith
theorem mem_interior_tri {z : ℂ} (h₁ : 0 < z.im) (h₃ : z.im / 2 < z.re) (h₄ : z.re < 1 - z.im / 2) :
    z ∈ interior tri := by
  have hO : IsOpen {w : ℂ | 0 < w.im ∧ w.im / 2 < w.re ∧ w.re < 1 - w.im / 2} := by
    have c₁ : Continuous fun z : ℂ => z.im := Complex.continuous_im
    have c₂ : Continuous fun z : ℂ => z.re := Complex.continuous_re
    exact (isOpen_lt continuous_const c₁).inter ((isOpen_lt (c₁.div_const 2) c₂).inter
      (isOpen_lt c₂ (continuous_const.sub (c₁.div_const 2))))
  refine mem_interior.mpr ⟨_, ?_, hO, h₁, h₃, h₄⟩
  rintro w ⟨a₁, a₂, a₃⟩
  exact ⟨a₁.le, by linarith, a₂.le, a₃.le⟩
theorem notMem_interior_tri {z : ℂ} (h : z.im = 0 ∨ z.re = z.im / 2 ∨ z.re = 1 - z.im / 2) :
    z ∉ interior tri := by
  intro hz
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  have hin : ∀ w, ‖w‖ = ε / 2 → z + w ∈ tri := fun w hw =>
    interior_subset (hb (by simp [dist_eq_norm, hw]; linarith))
  rcases h with h | h | h
  · have := (hin (⟨0, -(ε / 2)⟩ : ℂ) (by
      rw [Complex.norm_def, Complex.normSq_mk]
      simp only [mul_zero, zero_add, neg_mul_neg]
      rw [Real.sqrt_mul_self (by positivity)])).1
    simp [h] at this
    linarith
  · have := (hin (⟨-(ε / 2), 0⟩ : ℂ) (by
      rw [Complex.norm_def, Complex.normSq_mk]
      simp only [mul_zero, add_zero, neg_mul_neg]
      rw [Real.sqrt_mul_self (by positivity)])).2.2.1
    simp at this
    linarith
  · have := (hin (⟨ε / 2, 0⟩ : ℂ) (by
      rw [Complex.norm_def, Complex.normSq_mk]
      simp only [mul_zero, add_zero]
      rw [Real.sqrt_mul_self (by positivity)])).2.2.2
    simp at this
    linarith
theorem mem_frontier_tri {z : ℂ} : z ∈ frontier tri ↔
    z ∈ tri ∧ (z.im = 0 ∨ z.re = z.im / 2 ∨ z.re = 1 - z.im / 2) := by
  rw [frontier, isClosed_tri.closure_eq]
  constructor
  · rintro ⟨hz, hn⟩
    refine ⟨hz, ?_⟩
    by_contra hc
    push Not at hc
    obtain ⟨h₁, h₂, h₃⟩ := hc
    obtain ⟨a₁, -, a₃, a₄⟩ := hz
    exact hn (mem_interior_tri (lt_of_le_of_ne a₁ h₁.symm) (lt_of_le_of_ne a₃ h₂.symm)
      (lt_of_le_of_ne a₄ h₃))
  · rintro ⟨hz, h⟩
    exact ⟨hz, notMem_interior_tri h⟩
theorem tri_disc : IsClosedDisc tri ∧ discBd tri = frontier tri :=
  isClosedDisc_of_convex convex_tri ⟨⟨1 / 2, 1 / 2⟩, mem_interior_tri (by norm_num) (by norm_num)
    (by norm_num)⟩ (isBounded_ball.subset tri_subset_ball) isClosed_tri
variable {S : Type} [TopologicalSpace S] [T2Space S]
noncomputable def triPoint (u t : I) : ℂ := ⟨t.1 / 2 + (1 - t.1) * u.1, t.1⟩
theorem continuous_triPoint : Continuous fun p : I × I => triPoint p.1 p.2 := by
  have h₁ : Continuous fun p : I × I => (p.1.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  have h₂ : Continuous fun p : I × I => (p.2.1 : ℝ) := continuous_subtype_val.comp continuous_snd
  have : (fun p : I × I => triPoint p.1 p.2) = fun p =>
      Complex.equivRealProdCLM.symm (p.2.1 / 2 + (1 - p.2.1) * p.1.1, p.2.1) := by
    funext p
    apply Complex.ext <;> simp [triPoint]
  rw [this]
  exact Complex.equivRealProdCLM.symm.continuous.comp ((by fun_prop : Continuous fun p : I × I =>
    (p.2.1 / 2 + (1 - p.2.1) * p.1.1 : ℝ)).prodMk h₂)
theorem triPoint_mem (u t : I) : triPoint u t ∈ tri := by
  have ha := u.2.1
  have hb := u.2.2
  have hc := t.2.1
  have hd := t.2.2
  refine ⟨hc, hd, ?_, ?_⟩ <;> simp only [triPoint]
  · nlinarith
  · nlinarith
theorem exists_triPoint {z : ℂ} (hz : z ∈ tri) : ∃ u t, triPoint u t = z := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hz
  let t : I := ⟨z.im, h₁, h₂⟩
  by_cases h1 : z.im = 1
  · refine ⟨0, t, Complex.ext ?_ (by simp [triPoint, t])⟩
    simp only [triPoint, t, h1]
    rw [h1] at h₃ h₄
    norm_num
    linarith
  · have hp : 0 < 1 - z.im := by
      have : z.im < 1 := lt_of_le_of_ne h₂ h1
      linarith
    let u : I := ⟨(z.re - z.im / 2) / (1 - z.im), div_nonneg (by linarith) hp.le, by
      rw [div_le_one hp]
      linarith⟩
    refine ⟨u, t, Complex.ext ?_ (by simp [triPoint, t])⟩
    simp only [triPoint, t, u]
    field_simp
    ring
theorem triPoint_inj {u t u' t' : I} (ht : t.1 < 1) (h : triPoint u t = triPoint u' t') :
    u = u' ∧ t = t' := by
  have h₂ : t.1 = t'.1 := congrArg Complex.im h
  have h₁ : t.1 / 2 + (1 - t.1) * u.1 = t'.1 / 2 + (1 - t'.1) * u'.1 := congrArg Complex.re h
  rw [← h₂] at h₁
  have h₃ : (1 - t.1) * u.1 = (1 - t.1) * u'.1 := by linarith
  have h₄ : u.1 = u'.1 := mul_left_cancel₀ (by linarith) h₃
  exact ⟨Subtype.ext h₄, Subtype.ext h₂⟩
theorem exists_tri_map {D : Set S} (hD : IsClosedDisc D) {D' : Set S} (hD' : IsClosedDisc D')
    (hin : D ⊆ D' \ discBd D') {β : ℂ → S} (hβc : ContinuousOn β (frontier tri))
    (hβi : InjOn β (frontier tri)) (hβs : β '' frontier tri = discBd D) :
    ∃ ψ : ℂ → S, ContinuousOn ψ tri ∧ InjOn ψ tri ∧ ψ '' tri = D ∧ ∀ z ∈ frontier tri, ψ z = β z := by
  classical
  obtain ⟨hT, hTb⟩ := tri_disc
  obtain ⟨p₁⟩ := hT.isOArc_discBd
  have hmem : ∀ w, β (p₁ w).1 ∈ discBd D := fun w =>
    hβs ▸ mem_image_of_mem β (hTb ▸ (p₁ w).2)
  let f : Circle → discBd D := fun w => ⟨β (p₁ w).1, hmem w⟩
  have hfc : Continuous f := by
    refine Continuous.subtype_mk (hβc.comp_continuous ?_ ?_) _
    · exact continuous_subtype_val.comp p₁.continuous
    · exact fun w => hTb ▸ (p₁ w).2
  have hfi : Function.Injective f := by
    intro a b h
    have h₁ := hβi (hTb ▸ (p₁ a).2) (hTb ▸ (p₁ b).2) (congrArg Subtype.val h)
    exact p₁.injective (Subtype.ext h₁)
  have hfs : Function.Surjective f := by
    rintro ⟨x, hx⟩
    rw [← hβs] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    refine ⟨p₁.symm ⟨z, hTb.symm ▸ hz⟩, Subtype.ext ?_⟩
    simp [f]
  let p₂ : Circle ≃ₜ discBd D :=
    (Equiv.ofBijective f ⟨hfi, hfs⟩).toHomeomorphOfContinuousClosed hfc
      (hfc.isClosedMap)
  obtain ⟨c₂, c₂', h₁, -, -, -, h₅, -, h₇, -, h₉⟩ := exists_disc_collar hD hD' hin p₂
  have hbig := isClosedDisc_of_convex (convex_closedBall (0 : ℂ) 3)
    (by rw [interior_closedBall _ (by norm_num)]; exact ⟨0, by simp⟩) isBounded_closedBall
    isClosed_closedBall
  have hbd3 : discBd (closedBall (0 : ℂ) 3) = sphere 0 3 := by
    rw [hbig.2, frontier_closedBall _ (by norm_num)]
  have hTin : tri ⊆ closedBall (0 : ℂ) 3 \ discBd (closedBall (0 : ℂ) 3) := by
    intro z hz
    have := tri_subset_ball hz
    refine ⟨ball_subset_closedBall this, ?_⟩
    rw [hbd3]
    intro h
    rw [mem_ball, dist_zero_right] at this
    rw [mem_sphere, dist_zero_right] at h
    linarith
  obtain ⟨c₁, c₁', g₁, g₂, g₃, g₄, g₅, g₆, g₇, -, g₉⟩ := exists_disc_collar hT hbig.1 hTin p₁
  have hsub12 : closedBall (0 : ℂ) 1 ⊆ closedBall 0 2 := closedBall_subset_closedBall (by norm_num)
  have hin₁ : ∀ z ∈ tri, c₁' z ∈ closedBall (0 : ℂ) 1 ∧ c₁ (c₁' z) = z := by
    intro z hz
    rw [← g₇] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [g₅ (hsub12 hw)]
    exact ⟨hw, rfl⟩
  have hsub3 : tri ⊆ closedBall (0 : ℂ) 3 := fun z hz => (hTin hz).1
  refine ⟨fun z => c₂ (c₁' z), ?_, ?_, ?_, ?_⟩
  · exact (h₁.mono hsub12).comp (g₂.mono hsub3) fun z hz => (hin₁ z hz).1
  · intro z hz z' hz' h
    have h₃ := h₅.injOn (hsub12 (hin₁ z hz).1) (hsub12 (hin₁ z' hz').1) h
    rw [← (hin₁ z hz).2, ← (hin₁ z' hz').2, h₃]
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact h₇ ▸ mem_image_of_mem c₂ (hin₁ z hz).1
    · intro hx
      rw [← h₇] at hx
      obtain ⟨w, hw, rfl⟩ := hx
      refine ⟨c₁ w, g₇ ▸ mem_image_of_mem c₁ hw, ?_⟩
      simp only
      rw [g₅ (hsub12 hw)]
  · intro z hz
    obtain ⟨w, hw⟩ := p₁.surjective ⟨z, hTb.symm ▸ hz⟩
    have hzw : c₁ w = z := by rw [g₉, hw]
    have hwb : (w : ℂ) ∈ closedBall (0 : ℂ) 2 := by simp
    simp only
    rw [← hzw, g₅ hwb, h₉, g₉]
    rfl
noncomputable def clamp (x : ℝ) : I := projIcc 0 1 zero_le_one x
theorem clamp_coe (u : I) : clamp u.1 = u := by
  simp [clamp]
theorem continuous_clamp : Continuous clamp := by
  change Continuous (projIcc (0 : ℝ) 1 zero_le_one)
  exact continuous_projIcc
theorem clamp_of_mem {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) : (clamp x).1 = x := by
  simp [clamp, projIcc_of_mem zero_le_one (show x ∈ Icc (0 : ℝ) 1 from ⟨h₀, h₁⟩)]
theorem exists_square_chart {D : Set S} (hD : IsClosedDisc D) (hman : ∀ x : S, IsInteriorPoint x)
    {ε ℓ₀ ℓ₁ : I → S} (hε : Continuous ε) (h₀ : Continuous ℓ₀) (h₁ : Continuous ℓ₁)
    (iε : Function.Injective ε) (i₀ : Function.Injective ℓ₀) (i₁ : Function.Injective ℓ₁)
    (e00 : ε 0 = ℓ₀ 0) (e10 : ε 1 = ℓ₁ 0) (e11 : ℓ₀ 1 = ℓ₁ 1)
    (m₀ : ∀ s t, ε s = ℓ₀ t → s = 0 ∧ t = 0) (m₁ : ∀ s t, ε s = ℓ₁ t → s = 1 ∧ t = 0)
    (m₂ : ∀ s t, ℓ₀ s = ℓ₁ t → s = 1 ∧ t = 1)
    (hbd : discBd D = range ε ∪ range ℓ₀ ∪ range ℓ₁) :
    ∃ G : I × I → S, Continuous G ∧ (∀ u, G (u, 0) = ε u) ∧ (∀ t, G (0, t) = ℓ₀ t) ∧
      (∀ t, G (1, t) = ℓ₁ t) ∧ (∀ u, G (u, 1) = ℓ₀ 1) ∧ InjOn G {p | p.2 < 1} ∧ range G = D ∧
      (∀ p : I × I, 0 < p.1 → p.1 < 1 → 0 < p.2 → p.2 < 1 → G p ∉ discBd D) := by
  classical
  have hmanP : ∀ x : S, IsManifoldPoint x := fun x => (hman x).isManifoldPoint
  obtain ⟨D', hD', hin, -⟩ := exists_disc_around hmanP hD (fun x _ => hman x) isOpen_univ (subset_univ _)
  let β : ℂ → S := fun z =>
    if z.im = 0 then ε (clamp z.re) else if z.re = z.im / 2 then ℓ₀ (clamp z.im) else ℓ₁ (clamp z.im)
  have hbot : ∀ z : ℂ, z.im = 0 → β z = ε (clamp z.re) := fun z h => by simp [β, h]
  have hzero : clamp 0 = 0 := by
    have := clamp_coe (0 : I)
    simpa using this
  have hone : clamp 1 = 1 := by
    have := clamp_coe (1 : I)
    simpa using this
  have hlft : ∀ z : ℂ, z.re = z.im / 2 → β z = ℓ₀ (clamp z.im) := fun z h => by
    by_cases h0 : z.im = 0
    · have hr : z.re = 0 := by rw [h, h0]; simp
      rw [hbot z h0, hr, h0, hzero, e00]
    · simp [β, h0, h]
  have hrgt : ∀ z : ℂ, z.re = 1 - z.im / 2 → β z = ℓ₁ (clamp z.im) := fun z h => by
    by_cases h0 : z.im = 0
    · have hr : z.re = 1 := by rw [h, h0]; simp
      rw [hbot z h0, hr, h0, hzero, hone, e10]
    · by_cases h2 : z.re = z.im / 2
      · have hi : z.im = 1 := by linarith
        rw [hlft z h2, hi, hone, e11]
      · simp [β, h0, h2]
  let Bot : Set ℂ := {z | z ∈ tri ∧ z.im = 0}
  let Lft : Set ℂ := {z | z ∈ tri ∧ z.re = z.im / 2}
  let Rgt : Set ℂ := {z | z ∈ tri ∧ z.re = 1 - z.im / 2}
  have cre : Continuous fun z : ℂ => z.re := Complex.continuous_re
  have cim : Continuous fun z : ℂ => z.im := Complex.continuous_im
  have cBot : IsClosed Bot := isClosed_tri.inter (isClosed_eq cim continuous_const)
  have cLft : IsClosed Lft := isClosed_tri.inter (isClosed_eq cre (cim.div_const 2))
  have cRgt : IsClosed Rgt := isClosed_tri.inter (isClosed_eq cre (continuous_const.sub (cim.div_const 2)))
  have hfr : frontier tri = Bot ∪ Lft ∪ Rgt := by
    ext z
    rw [mem_frontier_tri]
    constructor
    · rintro ⟨hz, h | h | h⟩
      · exact Or.inl (Or.inl ⟨hz, h⟩)
      · exact Or.inl (Or.inr ⟨hz, h⟩)
      · exact Or.inr ⟨hz, h⟩
    · rintro ((⟨hz, h⟩ | ⟨hz, h⟩) | ⟨hz, h⟩)
      · exact ⟨hz, Or.inl h⟩
      · exact ⟨hz, Or.inr (Or.inl h)⟩
      · exact ⟨hz, Or.inr (Or.inr h)⟩
  have hβc : ContinuousOn β (frontier tri) := by
    rw [hfr]
    refine ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed ?_ ?_ cBot cLft) ?_
      (cBot.union cLft) cRgt
    · exact (hε.comp (continuous_clamp.comp cre)).continuousOn.congr fun z hz => hbot z hz.2
    · exact (h₀.comp (continuous_clamp.comp cim)).continuousOn.congr fun z hz => hlft z hz.2
    · exact (h₁.comp (continuous_clamp.comp cim)).continuousOn.congr fun z hz => hrgt z hz.2
  have hreb : ∀ {z : ℂ}, z ∈ tri → 0 ≤ z.re ∧ z.re ≤ 1 := fun ⟨a, _, c, d⟩ => ⟨by linarith, by linarith⟩
  have ceq : ∀ {x y : ℝ}, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → clamp x = clamp y → x = y := by
    intro x y a b c d h
    have := congrArg Subtype.val h
    rwa [clamp_of_mem a b, clamp_of_mem c d] at this
  have hclamp0 : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 → clamp x = 0 → x = 0 := fun a b h =>
    ceq a b le_rfl zero_le_one (h.trans hzero.symm)
  have hclamp1 : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 → clamp x = 1 → x = 1 := fun a b h =>
    ceq a b zero_le_one le_rfl (h.trans hone.symm)
  have hβi : InjOn β (frontier tri) := by
    rw [hfr]
    rintro z ((⟨hz, a⟩ | ⟨hz, a⟩) | ⟨hz, a⟩) w ((⟨hw, b⟩ | ⟨hw, b⟩) | ⟨hw, b⟩) h
    · rw [hbot z a, hbot w b] at h
      exact Complex.ext (ceq (hreb hz).1 (hreb hz).2 (hreb hw).1 (hreb hw).2 (iε h)) (a.trans b.symm)
    · rw [hbot z a, hlft w b] at h
      obtain ⟨h₃, h₄⟩ := m₀ _ _ h
      have i₄ := hclamp0 hw.1 hw.2.1 h₄
      have r₃ := hclamp0 (hreb hz).1 (hreb hz).2 h₃
      exact Complex.ext (by rw [r₃, b, i₄]; simp) (by rw [a, i₄])
    · rw [hbot z a, hrgt w b] at h
      obtain ⟨h₃, h₄⟩ := m₁ _ _ h
      have i₄ := hclamp0 hw.1 hw.2.1 h₄
      have r₃ := hclamp1 (hreb hz).1 (hreb hz).2 h₃
      exact Complex.ext (by rw [r₃, b, i₄]; simp) (by rw [a, i₄])
    · rw [hlft z a, hbot w b] at h
      obtain ⟨h₃, h₄⟩ := m₀ _ _ h.symm
      have i₄ := hclamp0 hz.1 hz.2.1 h₄
      have r₃ := hclamp0 (hreb hw).1 (hreb hw).2 h₃
      exact Complex.ext (by rw [r₃, a, i₄]; simp) (by rw [b, i₄])
    · rw [hlft z a, hlft w b] at h
      have i₃ := ceq hz.1 hz.2.1 hw.1 hw.2.1 (i₀ h)
      exact Complex.ext (by rw [a, b, i₃]) i₃
    · rw [hlft z a, hrgt w b] at h
      obtain ⟨h₃, h₄⟩ := m₂ _ _ h
      have i₃ := hclamp1 hz.1 hz.2.1 h₃
      have i₄ := hclamp1 hw.1 hw.2.1 h₄
      exact Complex.ext (by rw [a, b, i₃, i₄]; norm_num) (i₃.trans i₄.symm)
    · rw [hrgt z a, hbot w b] at h
      obtain ⟨h₃, h₄⟩ := m₁ _ _ h.symm
      have i₄ := hclamp0 hz.1 hz.2.1 h₄
      have r₃ := hclamp1 (hreb hw).1 (hreb hw).2 h₃
      exact Complex.ext (by rw [r₃, a, i₄]; simp) (by rw [b, i₄])
    · rw [hrgt z a, hlft w b] at h
      obtain ⟨h₃, h₄⟩ := m₂ _ _ h.symm
      have i₃ := hclamp1 hz.1 hz.2.1 h₄
      have i₄ := hclamp1 hw.1 hw.2.1 h₃
      exact Complex.ext (by rw [a, b, i₃, i₄]; norm_num) (i₃.trans i₄.symm)
    · rw [hrgt z a, hrgt w b] at h
      have i₃ := ceq hz.1 hz.2.1 hw.1 hw.2.1 (i₁ h)
      exact Complex.ext (by rw [a, b, i₃]) i₃
  have hmemb : ∀ u : I, ((u.1 : ℂ)) ∈ tri := fun u => by
    refine ⟨by simp, by simp, by simpa using u.2.1, by simpa using u.2.2⟩
  have hmeml : ∀ t : I, triPoint 0 t ∈ tri := fun t => triPoint_mem _ _
  have hmemr : ∀ t : I, triPoint 1 t ∈ tri := fun t => triPoint_mem _ _
  have lre : ∀ t : I, (triPoint 0 t).re = (triPoint 0 t).im / 2 := fun t => by simp [triPoint]
  have rre : ∀ t : I, (triPoint 1 t).re = 1 - (triPoint 1 t).im / 2 := fun t => by
    simp [triPoint]
    ring
  have him : ∀ u t : I, (triPoint u t).im = t.1 := fun _ _ => rfl
  have bim : ∀ t : I, triPoint t 0 = (t.1 : ℂ) := fun t => Complex.ext (by simp [triPoint]) (by simp [triPoint])
  have hβs : β '' frontier tri = discBd D := by
    rw [hbd, hfr]
    apply subset_antisymm
    · rintro _ ⟨z, (⟨hz, a⟩ | ⟨hz, a⟩) | ⟨hz, a⟩, rfl⟩
      · rw [hbot z a]
        exact Or.inl (Or.inl ⟨_, rfl⟩)
      · rw [hlft z a]
        exact Or.inl (Or.inr ⟨_, rfl⟩)
      · rw [hrgt z a]
        exact Or.inr ⟨_, rfl⟩
    · rintro x ((⟨t, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩)
      · refine ⟨t.1, Or.inl (Or.inl ⟨hmemb t, by simp⟩), ?_⟩
        rw [hbot _ (by simp)]
        simp [clamp_coe]
      · refine ⟨triPoint 0 t, Or.inl (Or.inr ⟨hmeml t, lre t⟩), ?_⟩
        rw [hlft _ (lre t), him, clamp_coe]
      · refine ⟨triPoint 1 t, Or.inr ⟨hmemr t, rre t⟩, ?_⟩
        rw [hrgt _ (rre t), him, clamp_coe]
  obtain ⟨ψ, hψc, hψi, hψs, hψb⟩ := exists_tri_map hD hD' hin hβc hβi hβs
  have hfrm : ∀ {z}, z ∈ Bot ∪ Lft ∪ Rgt → z ∈ frontier tri := fun h => hfr ▸ h
  refine ⟨fun p => ψ (triPoint p.1 p.2), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hψc.comp_continuous continuous_triPoint fun p => triPoint_mem _ _
  · intro u
    have hz : (u.1 : ℂ) ∈ Bot := ⟨hmemb u, by simp⟩
    simp only
    rw [bim, hψb _ (hfrm (Or.inl (Or.inl hz))), hbot _ hz.2]
    simp [clamp_coe]
  · intro t
    simp only
    rw [hψb _ (hfrm (Or.inl (Or.inr ⟨hmeml t, lre t⟩))), hlft _ (lre t), him, clamp_coe]
  · intro t
    simp only
    rw [hψb _ (hfrm (Or.inr ⟨hmemr t, rre t⟩)), hrgt _ (rre t), him, clamp_coe]
  · intro u
    have heq : triPoint u 1 = triPoint 0 1 := Complex.ext (by simp [triPoint]) rfl
    simp only
    rw [heq, hψb _ (hfrm (Or.inl (Or.inr ⟨hmeml 1, lre 1⟩))), hlft _ (lre 1), him, clamp_coe]
  · rintro ⟨u, t⟩ ht ⟨u', t'⟩ ht' h
    obtain ⟨a, b⟩ := triPoint_inj ht (hψi (triPoint_mem _ _) (triPoint_mem _ _) h)
    exact Prod.ext a b
  · ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact hψs ▸ mem_image_of_mem ψ (triPoint_mem _ _)
    · intro hx
      rw [← hψs] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      obtain ⟨u, t, rfl⟩ := exists_triPoint hz
      exact ⟨(u, t), rfl⟩
  · rintro ⟨u, t⟩ hu0 hu1 ht0 ht1 hmem
    rw [← hβs] at hmem
    obtain ⟨z, hz, hze⟩ := hmem
    have hzt : z ∈ tri := frontier_subset_closure (s := tri) hz |> fun h => isClosed_tri.closure_eq ▸ h
    rw [← hψb z hz] at hze
    have heq := hψi hzt (triPoint_mem _ _) hze
    have hmem' := mem_frontier_tri.mp hz
    rw [heq] at hmem'
    have u₀ : (0 : ℝ) < u.1 := hu0
    have u₁ : u.1 < 1 := hu1
    have t₀ : (0 : ℝ) < t.1 := ht0
    have t₁ : t.1 < 1 := ht1
    rcases hmem'.2 with h | h | h
    · simp only [triPoint] at h
      linarith
    · simp only [triPoint] at h
      nlinarith
    · simp only [triPoint] at h
      nlinarith
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology unitInterval

variable {S : Type} [TopologicalSpace S]
noncomputable def slabIndex (n : ℕ) (x : I) : ℕ := min ⌊x.1 * n⌋₊ (n - 1)
noncomputable def stack (n : ℕ) (G : ℕ → I × I → S) (p : I × I) : S :=
  G (slabIndex n p.1) (clamp (p.1.1 * n - slabIndex n p.1), p.2)
def slab (n i : ℕ) : Set (I × I) := {p | (i : ℝ) ≤ p.1.1 * n ∧ p.1.1 * n ≤ i + 1}
theorem isClosed_slab (n i : ℕ) : IsClosed (slab n i) := by
  have h : Continuous fun p : I × I => p.1.1 * (n : ℝ) :=
    (continuous_subtype_val.comp continuous_fst).mul continuous_const
  exact (isClosed_le continuous_const h).inter (isClosed_le h continuous_const)
theorem stack_eq {n i : ℕ} {G : ℕ → I × I → S} (hi : i < n)
    (adj : ∀ i t, G i (1, t) = G (i + 1) (0, t)) {p : I × I} (hp : p ∈ slab n i) :
    stack n G p = G i (clamp (p.1.1 * n - i), p.2) := by
  obtain ⟨h₁, h₂⟩ := hp
  have hzero : clamp 0 = 0 := by
    have := clamp_coe (0 : I)
    simpa using this
  have hone : clamp 1 = 1 := by
    have := clamp_coe (1 : I)
    simpa using this
  have hn : (1 : ℕ) ≤ n := by omega
  rcases h₂.lt_or_eq with h₃ | h₃
  · have hf : ⌊p.1.1 * (n : ℝ)⌋₊ = i := by
      rw [Nat.floor_eq_iff (mul_nonneg p.1.2.1 (Nat.cast_nonneg n))]
      exact ⟨h₁, h₃⟩
    have hs : slabIndex n p.1 = i := by
      simp only [slabIndex, hf]
      omega
    simp only [stack, hs]
  · have hf : ⌊p.1.1 * (n : ℝ)⌋₊ = i + 1 := by
      rw [h₃]
      exact_mod_cast Nat.floor_natCast (i + 1)
    have hc : clamp (p.1.1 * n - i) = 1 := by
      rw [h₃, add_sub_cancel_left]
      exact hone
    rw [hc]
    by_cases hi' : i + 1 ≤ n - 1
    · have hs : slabIndex n p.1 = i + 1 := by
        simp only [slabIndex, hf]
        omega
      have hd : p.1.1 * n - ((i + 1 : ℕ) : ℝ) = 0 := by
        rw [h₃]
        push_cast
        ring
      simp only [stack, hs, hd, hzero]
      exact (adj i p.2).symm
    · have hs : slabIndex n p.1 = i := by
        simp only [slabIndex, hf]
        omega
      have hd : p.1.1 * n - (i : ℝ) = 1 := by
        rw [h₃]
        ring
      simp only [stack, hs, hd, hone]
theorem continuous_stack {n : ℕ} (hn : 0 < n) {G : ℕ → I × I → S} (hG : ∀ i, Continuous (G i))
    (adj : ∀ i t, G i (1, t) = G (i + 1) (0, t)) : Continuous (stack n G) := by
  let f : Fin n → Set (I × I) := fun i => slab n i
  have hcov : ⋃ i, f i = univ := by
    refine eq_univ_of_forall fun p => mem_iUnion.mpr ?_
    have hx₀ : 0 ≤ p.1.1 * (n : ℝ) := mul_nonneg p.1.2.1 (by positivity)
    have hx₁ : p.1.1 * (n : ℝ) ≤ n := by
      have : p.1.1 ≤ 1 := p.1.2.2
      have h₂ : (0 : ℝ) ≤ n := by positivity
      nlinarith
    by_cases hlt : ⌊p.1.1 * (n : ℝ)⌋₊ < n
    · exact ⟨⟨_, hlt⟩, Nat.floor_le hx₀, (Nat.lt_floor_add_one _).le⟩
    · have hfl : (n : ℝ) ≤ p.1.1 * n := by
        have := Nat.floor_le hx₀
        have h₂ : (n : ℝ) ≤ ⌊p.1.1 * (n : ℝ)⌋₊ := by exact_mod_cast not_lt.mp hlt
        linarith
      have hn' : ((n - 1 : ℕ) : ℝ) = n - 1 := by
        rw [Nat.cast_sub hn]
        simp
      refine ⟨⟨n - 1, by omega⟩, ?_, ?_⟩ <;> simp only [hn'] <;> linarith
  refine LocallyFinite.continuous (locallyFinite_of_finite f) hcov
    (fun i => isClosed_slab n i) fun i => ?_
  have hc : Continuous fun p : I × I => G i (clamp (p.1.1 * n - i), p.2) := by
    refine (hG i).comp (Continuous.prodMk (continuous_clamp.comp ?_) continuous_snd)
    exact ((continuous_subtype_val.comp continuous_fst).mul continuous_const).sub continuous_const
  exact hc.continuousOn.congr fun p hp => stack_eq i.2 adj hp
theorem exists_cylinder {n : ℕ} (hn : 0 < n) {G : ℕ → I × I → S} (hG : ∀ i, Continuous (G i))
    (adj : ∀ i t, G i (1, t) = G (i + 1) (0, t)) (wrap : ∀ t, G n (0, t) = G 0 (0, t)) :
    ∃ h : C(Circle × I, S), ∀ i, i < n → ∀ u t : I,
      h (Circle.exp (2 * Real.pi * ((i + u.1) / n)), t) = G i (u, t) := by
  have hcn : (0 : ℝ) < n := by exact_mod_cast hn
  let F : C(I × I, S) := ⟨stack n G, continuous_stack hn hG adj⟩
  have hclamp : ∀ {i : ℕ} {u : I} {y : ℝ}, y - i = u.1 → clamp (y - i) = u := fun h => by
    rw [h, clamp_coe]
  have hx : ∀ i, i < n → ∀ u : I, ∃ x : I, x.1 = (i + u.1) / n ∧ ((x, (0 : I)) : I × I) ∈ slab n i := by
    intro i hi u
    have h₁ : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
    have hu₀ := u.2.1
    have hu₁ := u.2.2
    have hx₀ : 0 ≤ ((i : ℝ) + u.1) / n := by positivity
    have hx₁ : ((i : ℝ) + u.1) / n ≤ 1 := by
      rw [div_le_one hcn]
      linarith
    refine ⟨⟨_, hx₀, hx₁⟩, rfl, ?_⟩
    have hm : ((i : ℝ) + u.1) / n * n = i + u.1 := by field_simp
    constructor <;> simp only [hm] <;> linarith
  have hslab : ∀ {x : I} {i : ℕ}, ((x, (0 : I)) : I × I) ∈ slab n i → ∀ t : I, (x, t) ∈ slab n i :=
    fun h _ => h
  have hF : ∀ i, i < n → ∀ (u t : I) (x : I), x.1 = (i + u.1) / n → F (x, t) = G i (u, t) := by
    intro i hi u t x hxe
    have hm : x.1 * n - i = u.1 := by
      rw [hxe]
      field_simp
      ring
    have hmem : (x, t) ∈ slab n i := by
      have hu₀ := u.2.1
      have hu₁ := u.2.2
      constructor <;> simp only <;> linarith
    change stack n G (x, t) = _
    rw [stack_eq hi adj hmem]
    simp only
    rw [hclamp hm]
  have hends : ∀ v, F (0, v) = F (1, v) := by
    intro v
    obtain ⟨hl, hr⟩ : (0 : I).1 = (0 + (0 : I).1) / n ∧ (1 : I).1 = (((n - 1 : ℕ) : ℝ) + (1 : I).1) / n := by
      constructor
      · simp
      · rw [Nat.cast_sub hn]
        simp only [Icc.coe_one, Nat.cast_one, sub_add_cancel]
        field_simp
    have h₁ := hF 0 hn 0 v 0 (by simp)
    have h₂ := hF (n - 1) (by omega) 1 v 1 hr
    rw [h₁, h₂, adj (n - 1) v]
    have : n - 1 + 1 = n := by omega
    rw [this, wrap]
  refine ⟨cylinderLift 1 F hends, ?_⟩
  intro i hi u t
  obtain ⟨x, hxe, -⟩ := hx i hi u
  have h₁ := cylinderLift_apply 1 F hends x t
  have h₂ : arcParam 1 x = Circle.exp (2 * Real.pi * (((i : ℝ) + u.1) / n)) := by
    rw [← hxe]
    rw [arcParam_apply, one_mul]
  rw [← h₂, h₁]
  exact hF i hi u t x hxe
theorem exists_circle_param {n : ℕ} (hn : 0 < n) (z : Circle) :
    ∃ i, i < n ∧ ∃ u : I, u.1 < 1 ∧ z = Circle.exp (2 * Real.pi * ((i + u.1) / n)) := by
  have hcn : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨x, hx⟩ : ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ z = Circle.exp (2 * Real.pi * x) := by
    obtain ⟨t, ht⟩ := arcParam_surjective 1 z
    have hz : z = Circle.exp (2 * Real.pi * t.1) := by
      rw [← ht, arcParam_apply, one_mul]
    by_cases h1 : t.1 = 1
    · refine ⟨0, le_rfl, one_pos, ?_⟩
      rw [hz, h1]
      simp [Circle.exp_two_pi]
    · exact ⟨t.1, t.2.1, lt_of_le_of_ne t.2.2 h1, hz⟩
  obtain ⟨h₀, h₁, hz⟩ := hx
  have hy₀ : 0 ≤ x * (n : ℝ) := by positivity
  have hyn : x * n < n := by nlinarith
  have hfl : ⌊x * (n : ℝ)⌋₊ < n := by
    rw [Nat.floor_lt hy₀]
    exact hyn
  have ha := Nat.floor_le hy₀
  have hb := Nat.lt_floor_add_one (x * (n : ℝ))
  refine ⟨_, hfl, ⟨x * n - ⌊x * (n : ℝ)⌋₊, by linarith, by linarith⟩, by simp only; linarith, ?_⟩
  rw [hz]
  congr 2
  simp only
  field_simp
  ring
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval

variable {S : Type} [TopologicalSpace S]
instance : CompactSpace ClosedUnitDisc :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
noncomputable def planeOf : ℂ ≃ₗᵢ[ℝ] EuclideanPlane := Complex.orthonormalBasisOneI.repr
noncomputable def polarCentre : ClosedUnitDisc := ⟨0, by simp [ClosedUnitDisc]⟩
noncomputable def coneMap (p : Circle × I) : ClosedUnitDisc :=
  ⟨(1 - p.2.1 : ℝ) • planeOf (p.1 : ℂ), by
    have h₀ := p.2.2.1
    have h₁ := p.2.2.2
    simp only [ClosedUnitDisc, Metric.mem_closedBall, dist_zero_right, norm_smul,
      LinearIsometryEquiv.norm_map, Circle.norm_coe, mul_one, Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith)]
    linarith⟩
noncomputable def discScale (c : I) (x : ClosedUnitDisc) : ClosedUnitDisc :=
  ⟨(c.1 : ℝ) • x.1, by
    have h₀ := c.2.1
    have h₁ := c.2.2
    have hx : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
    simp only [ClosedUnitDisc, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
    rw [abs_of_nonneg h₀]
    nlinarith [norm_nonneg x.1]⟩
theorem continuous_coneMap : Continuous coneMap := by
  refine Continuous.subtype_mk ?_ _
  have : Continuous fun z : Circle => planeOf (z : ℂ) :=
    planeOf.continuous.comp continuous_subtype_val
  fun_prop
theorem continuous_discScale : Continuous fun p : I × ClosedUnitDisc => discScale p.1 p.2 := by
  refine Continuous.subtype_mk ?_ _
  fun_prop
theorem discScale_coneMap (c : I) (hc : 0 < c) (p : Circle × I) (hp : p.2 < 1) :
    ∃ t : I, t < 1 ∧ discScale c (coneMap p) = coneMap (p.1, t) := by
  have h₀ := p.2.2.1
  have h₁ := p.2.2.2
  have hc₀ := c.2.1
  have hc₁ := c.2.2
  have hlt : p.2.1 < 1 := hp
  have hcp : 0 < c.1 := hc
  have hmem : (1 - c.1 * (1 - p.2.1) : ℝ) ∈ I := ⟨by nlinarith, by nlinarith⟩
  refine ⟨⟨_, hmem⟩, ?_, Subtype.ext ?_⟩
  · have : (1 - c.1 * (1 - p.2.1) : ℝ) < 1 := by nlinarith
    exact this
  · simp only [discScale, coneMap, smul_smul]
    congr 1
    ring
theorem discScale_zero (x : ClosedUnitDisc) : discScale 0 x = polarCentre :=
  Subtype.ext (by simp [discScale, polarCentre])
theorem discScale_one (x : ClosedUnitDisc) : discScale 1 x = x :=
  Subtype.ext (by simp [discScale])
theorem coneMap_top (z : Circle) : coneMap (z, 1) = polarCentre :=
  Subtype.ext (by simp [coneMap, polarCentre])
theorem coneMap_surjective : Function.Surjective coneMap := by
  rintro ⟨x, hx⟩
  have hn : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
  by_cases h0 : x = 0
  · subst h0
    exact ⟨(1, 1), Subtype.ext (by simp [coneMap])⟩
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr h0
  let w : ℂ := planeOf.symm x
  have hw : ‖w‖ = ‖x‖ := planeOf.symm.norm_map x
  have hne : w ≠ 0 := norm_pos_iff.mp (hw ▸ hpos)
  let z : Circle := ⟨(‖w‖ : ℂ)⁻¹ * w, mem_sphere_zero_iff_norm.2 (by
    rw [norm_mul, norm_inv, Complex.norm_real, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne))⟩
  have hlt : (1 - ‖x‖ : ℝ) ∈ I := ⟨by linarith, by linarith⟩
  refine ⟨(z, ⟨1 - ‖x‖, hlt⟩), Subtype.ext ?_⟩
  have hzc : (z : ℂ) = (‖x‖ : ℂ)⁻¹ * w := by
    rw [← hw]
  have hsmul : (z : ℂ) = (‖x‖⁻¹ : ℝ) • w := by
    rw [hzc, Complex.real_smul]
    push_cast
    ring
  simp only [coneMap, sub_sub_cancel]
  rw [hsmul, map_smul, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  exact planeOf.apply_symm_apply x
private theorem coneMap_norm (p : Circle × I) : ‖(coneMap p).1‖ = 1 - p.2.1 := by
  have h₁ := p.2.2.2
  simp only [coneMap, norm_smul, LinearIsometryEquiv.norm_map, Circle.norm_coe, mul_one,
    Real.norm_eq_abs]
  exact abs_of_nonneg (by linarith)
private theorem coneMap_eq {p q : Circle × I} (h : coneMap p = coneMap q) (hp : p.2 < 1) : p = q := by
  have hn := congrArg (fun x : ClosedUnitDisc => ‖x.1‖) h
  simp only [coneMap_norm] at hn
  have ht : p.2 = q.2 := Subtype.ext (by linarith)
  have hv := congrArg Subtype.val h
  simp only [coneMap] at hv
  rw [← ht] at hv
  have hne : (1 - p.2.1 : ℝ) ≠ 0 := by
    have : p.2.1 < 1 := hp
    linarith
  have := smul_right_injective _ hne hv
  refine Prod.ext ?_ ht
  exact Circle.coe_injective (planeOf.injective this)
private theorem isQuotientMap_coneMap : IsQuotientMap coneMap :=
  continuous_coneMap.isClosedMap.isQuotientMap continuous_coneMap coneMap_surjective
theorem exists_disc_of_cone [T2Space S] {h : C(Circle × I, S)} {v : S} (htop : ∀ z, h (z, 1) = v)
    (hinj : InjOn h {p | p.2 < 1}) (hne : ∀ p : Circle × I, p.2 < 1 → h p ≠ v) :
    ∃ Φ : C(ClosedUnitDisc, S), Function.Injective Φ ∧ ∀ p, Φ (coneMap p) = h p := by
  have htop' : ∀ p : Circle × I, ¬ p.2 < 1 → h p = v := fun p hp => by
    have : p.2 = 1 := le_antisymm (unitInterval.le_one _) (not_lt.mp hp)
    rw [show p = (p.1, 1) from Prod.ext rfl this, htop]
  have hft : Function.FactorsThrough h coneMap := by
    intro p q hpq
    by_cases hp : p.2 < 1
    · rw [coneMap_eq hpq hp]
    · by_cases hq : q.2 < 1
      · rw [coneMap_eq hpq.symm hq]
      · rw [htop' p hp, htop' q hq]
  let cm : C(Circle × I, ClosedUnitDisc) := ⟨coneMap, continuous_coneMap⟩
  have hcm : IsQuotientMap cm := isQuotientMap_coneMap
  let Φ : C(ClosedUnitDisc, S) := hcm.lift h hft
  have hΦ : ∀ p, Φ (coneMap p) = h p := fun p =>
    congrArg (fun f : C(Circle × I, S) => f p) (hcm.lift_comp h hft)
  refine ⟨Φ, ?_, hΦ⟩
  intro x y hxy
  obtain ⟨p, rfl⟩ := coneMap_surjective x
  obtain ⟨q, rfl⟩ := coneMap_surjective y
  rw [hΦ, hΦ] at hxy
  by_cases hp : p.2 < 1
  · by_cases hq : q.2 < 1
    · rw [hinj hp hq hxy]
    · exact (hne p hp (hxy.trans (htop' q hq))).elim
  · by_cases hq : q.2 < 1
    · exact (hne q hq (hxy.symm.trans (htop' p hp))).elim
    · have e₁ : p.2 = 1 := le_antisymm (unitInterval.le_one _) (not_lt.mp hp)
      have e₂ : q.2 = 1 := le_antisymm (unitInterval.le_one _) (not_lt.mp hq)
      rw [show p = (p.1, 1) from Prod.ext rfl e₁, show q = (q.1, 1) from Prod.ext rfl e₂,
        coneMap_top, coneMap_top]
structure IsFan {H : Type} (next : H → H) (v : S) (s : H → I → S) (Q B : H → Set S) (W : Set S)
    (τ : H → I) : Prop where
  inj : Function.Injective next
  reach : ∀ a b, Relation.ReflTransGen (fun x y => y = next x) a b
  next_ne : ∀ k, next k ≠ k
  cont : ∀ k, Continuous (s k)
  sInj : ∀ k, Function.Injective (s k)
  zero : ∀ k, s k 0 = v
  meet : ∀ i j, i ≠ j → ∀ t t' : I, t < 1 → t' < 1 → s i t = s j t' → t = 0
  disc : ∀ k, IsClosedDisc (Q k)
  bd : ∀ k, v ∈ discBd (Q k)
  isOpen : IsOpen W
  mem : v ∈ W
  pos : ∀ k, 0 < τ k
  left : ∀ k t, t ≤ τ k → s k t ∈ discBd (Q k)
  right : ∀ k t, t ≤ τ (next k) → s (next k) t ∈ discBd (Q k)
  inside : ∀ k, (W ∩ Q k) \ discBd (Q k) ⊆ B k
  disj : ∀ k j, k ≠ j → Disjoint (B k) (Q j)
  off : ∀ k i (t : I), t < 1 → s i t ∉ B k
private theorem exists_small [T2Space S] {f : I → S} (hf : Continuous f) {O : Set S} (hO : IsOpen O)
    (h0 : f 0 ∈ O) {τ : I} (hτ : 0 < τ) : ∃ t : I, 0 < t ∧ t < 1 ∧ t ≤ τ ∧ ∀ u, u ≤ t → f u ∈ O := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (hO.preimage hf) 0 h0
  have hτ' : 0 < τ.1 := hτ
  let r : ℝ := min (ε / 2) (min τ.1 (1 / 2))
  have hr : 0 < r := by positivity
  have hr₁ : r ≤ τ.1 := (min_le_right _ _).trans (min_le_left _ _)
  have hr₂ : r ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hr₃ : r ≤ ε / 2 := min_le_left _ _
  refine ⟨⟨r, hr.le, by linarith⟩, hr, ?_, hr₁, fun u hu => ?_⟩
  · change r < 1
    linarith
  · have hu' : u.1 ≤ r := hu
    refine hb ?_
    rw [Metric.mem_ball, Subtype.dist_eq]
    have hu0 := u.2.1
    simp only [Set.Icc.coe_zero, Real.dist_eq, sub_zero]
    rw [abs_of_nonneg hu0]
    linarith
theorem exists_polar_of_fan {H : Type} [Finite H] [Nonempty H] (hS : IsClosedSurface S)
    {next : H → H} {v : S} {s : H → I → S} {Q B : H → Set S} {W : Set S} {τ : H → I}
    (hf : IsFan next v s Q B W τ) :
    ∃ Φ : C(ClosedUnitDisc, S), Function.Injective Φ ∧ Φ polarCentre = v ∧ range Φ ⊆ W ∧
      ∀ x, x ≠ polarCentre → ∀ c : I, 0 < c →
        (∃ k, Φ x ∈ B k ∧ Φ (discScale c x) ∈ B k) ∨
        ∃ k, ∃ t t' : I, 0 < t ∧ t < 1 ∧ 0 < t' ∧ t' < 1 ∧ Φ x = s k t ∧ Φ (discScale c x) = s k t' := by
  classical
  have hT2 : T2Space S := hS.2.1
  have hcapk := fun k => exists_cap hS (hf.disc k) (hf.bd k) hf.isOpen hf.mem
  choose W' hW'o hvW' hW'c using hcapk
  have hW₀o : IsOpen (⋂ k, W' k) := isOpen_iInter_of_finite hW'o
  have hvW₀ : v ∈ ⋂ k, W' k := mem_iInter.mpr hvW'
  have hsmall : ∀ k, ∃ t : I, 0 < t ∧ t < 1 ∧ t ≤ τ k ∧ ∀ u, u ≤ t → s k u ∈ ⋂ k, W' k := fun k =>
    exists_small (hf.cont k) hW₀o (by rw [hf.zero]; exact hvW₀) (hf.pos k)
  choose t ht0 ht1 htτ htW using hsmall
  let par : H → I → I := fun k r => t k * σ r
  have hparc : ∀ k, Continuous (par k) := fun k => by fun_prop
  have hparinj : ∀ k, Function.Injective (par k) := fun k a b h => by
    have h' : (t k).1 * (1 - a.1) = (t k).1 * (1 - b.1) := congrArg Subtype.val h
    have := mul_left_cancel₀ (ne_of_gt (show 0 < (t k).1 from ht0 k)) h'
    exact Subtype.ext (by linarith)
  have hparle : ∀ k r, par k r ≤ t k := fun k r => unitInterval.mul_le_left
  have hparlt : ∀ k r, par k r < 1 := fun k r => (hparle k r).trans_lt (ht1 k)
  have hparpos : ∀ k r, r < 1 → 0 < par k r := fun k r hr => by
    have h₁ : 0 < 1 - r.1 := sub_pos.mpr hr
    exact mul_pos (ht0 k) h₁
  let sp : H → I → S := fun k r => s k (par k r)
  have hspc : ∀ k, Continuous (sp k) := fun k => (hf.cont k).comp (hparc k)
  have hspi : ∀ k, Function.Injective (sp k) := fun k => (hf.sInj k).comp (hparinj k)
  have hsp1 : ∀ k, sp k 1 = v := fun k => by
    simp only [sp, par, unitInterval.symm_one, mul_zero]
    exact hf.zero k
  have hspne : ∀ k r, r < 1 → sp k r ≠ v := fun k r hr h =>
    hr.ne (hspi k (h.trans (hsp1 k).symm))
  have hspeq : ∀ a b r r', r < 1 → r' < 1 → sp a r = sp b r' → a = b ∧ r = r' := by
    intro a b r r' hr hr' h
    by_cases hab : a = b
    · subst hab
      exact ⟨rfl, hspi a h⟩
    · exact ((hparpos a r hr).ne' (hf.meet a b hab _ _ (hparlt a r) (hparlt b r') h)).elim
  have hrange : ∀ k, IsLineWithEnds (range (sp k)) v (sp k 0) := fun k => by
    have := IsArcMap.isLineWithEnds (⟨hspc k, hspi k⟩ : IsArcMap (sp k))
    have h' := IsLineWithEnds.symm this
    rwa [hsp1] at h'
  have hrcap : ∀ k, range (sp k) ∩ range (sp (next k)) = {v} := by
    intro k
    ext x
    constructor
    · rintro ⟨⟨r, rfl⟩, ⟨r', hr'⟩⟩
      by_contra hne
      have hr : r < 1 := unitInterval.lt_one_iff_ne_one.mpr fun h => hne (by rw [h, hsp1]; rfl)
      have hr'' : r' < 1 := unitInterval.lt_one_iff_ne_one.mpr fun h => hne (by
        rw [← hr', h, hsp1]; rfl)
      exact hf.next_ne k (hspeq _ _ _ _ hr'' hr hr').1
    · rintro rfl
      exact ⟨⟨1, hsp1 k⟩, ⟨1, hsp1 _⟩⟩
  have hTline : ∀ k, IsLineWithEnds (range (sp k) ∪ range (sp (next k))) (sp k 0) (sp (next k) 0) :=
    fun k => IsLineWithEnds.union (hrange k) (hrange (next k)) (hrcap k)
  have hTbd : ∀ k, range (sp k) ∪ range (sp (next k)) ⊆ discBd (Q k) := by
    rintro k x (⟨r, rfl⟩ | ⟨r, rfl⟩)
    · exact hf.left k _ ((hparle k r).trans (htτ k))
    · exact hf.right k _ ((hparle _ r).trans (htτ _))
  have hTW : ∀ k, range (sp k) ∪ range (sp (next k)) ⊆ W' k := by
    rintro k x (⟨r, rfl⟩ | ⟨r, rfl⟩)
    · exact mem_iInter.mp (htW k _ (hparle k r)) k
    · exact mem_iInter.mp (htW _ _ (hparle _ r)) k
  have hend₁ : ∀ k, sp k 0 ≠ sp (next k) 0 := fun k h =>
    hf.next_ne k (hspeq _ _ _ _ zero_lt_one zero_lt_one h).1.symm
  have hvT : ∀ k, v ∈ range (sp k) ∪ range (sp (next k)) := fun k => Or.inl ⟨1, hsp1 k⟩
  have hcap := fun k => hW'c k (sp k 0) (sp (next k) 0) _ (hend₁ k) (hTline k) (hTbd k) (hTW k) (hvT k)
    (hspne k 0 zero_lt_one).symm (hspne _ 0 zero_lt_one).symm
  choose C Q₁ hCl hCW hCQ hCdis hQ₁ hQ₁W hQ₁Q hQ₁bd hQ₁cap using hcap
  have hCarc := fun k => IsLineWithEnds.exists_arc (hCl k)
  choose e he her he0 he1 using hCarc
  have hcapoff : ∀ k x, x ∈ C k → x ∈ discBd (Q k) → x = sp k 0 ∨ x = sp (next k) 0 := by
    intro k x hx hb
    by_contra hne
    push Not at hne
    exact disjoint_left.mp (hCdis k) ⟨hx, fun h => (h.elim hne.1 hne.2)⟩ hb
  have hsquare : ∀ k, ∃ G : I × I → S, Continuous G ∧ (∀ u, G (u, 0) = e k u) ∧ (∀ r, G (0, r) = sp k r) ∧
      (∀ r, G (1, r) = sp (next k) r) ∧ (∀ u, G (u, 1) = sp k 1) ∧ InjOn G {p | p.2 < 1} ∧
      range G = Q₁ k ∧
      (∀ p : I × I, 0 < p.1 → p.1 < 1 → 0 < p.2 → p.2 < 1 → G p ∉ discBd (Q₁ k)) := by
    intro k
    have hneq : ∀ {a b : I}, sp k a = sp (next k) b → a = 1 ∧ b = 1 := by
      intro a b h
      have hm : sp k a ∈ range (sp k) ∩ range (sp (next k)) := ⟨⟨a, rfl⟩, ⟨b, h.symm⟩⟩
      rw [hrcap k] at hm
      exact ⟨hspi k (hm.trans (hsp1 k).symm), hspi _ ((h.symm.trans hm).trans (hsp1 _).symm)⟩
    have hmemC : ∀ a, e k a ∈ C k := fun a => her k ▸ mem_range_self a
    refine exists_square_chart (hQ₁ k) hS.2.2 (he k).1 (hspc k) (hspc (next k)) (he k).2 (hspi k)
      (hspi (next k)) (he0 k) (he1 k) ((hsp1 k).trans (hsp1 _).symm) ?_ ?_ ?_ ?_
    · intro a b h
      have hb : e k a ∈ discBd (Q k) := hTbd k (Or.inl ⟨b, h.symm⟩)
      rcases hcapoff k _ (hmemC a) hb with h₁ | h₁
      · exact ⟨(he k).2 (h₁.trans (he0 k).symm), hspi k ((h.symm.trans h₁))⟩
      · have := hneq (a := b) (b := 0) (h.symm.trans h₁)
        exact absurd this.2 zero_ne_one
    · intro a b h
      have hb : e k a ∈ discBd (Q k) := hTbd k (Or.inr ⟨b, h.symm⟩)
      rcases hcapoff k _ (hmemC a) hb with h₁ | h₁
      · have := hneq (a := 0) (b := b) (h₁.symm.trans h)
        exact absurd this.1 zero_ne_one
      · exact ⟨(he k).2 (h₁.trans (he1 k).symm), hspi _ ((h.symm.trans h₁))⟩
    · intro a b h
      exact hneq h
    · rw [hQ₁bd k, her k]
      ext x
      simp only [mem_union]
      tauto
  choose G hGc hGb hGl hGr hGt hGi hGR hGint using hsquare
  have hclass : ∀ k (p : I × I), p.2 < 1 → p.1 < 1 → (0 < p.1 ∧ G k p ∈ B k) ∨ (p.1 = 0 ∧ G k p = sp k p.2) := by
    rintro k ⟨u, r⟩ hr hu
    simp only at hr hu ⊢
    by_cases hu0 : u = 0
    · subst hu0
      exact Or.inr ⟨rfl, hGl k r⟩
    have hupos : 0 < u := unitInterval.pos_iff_ne_zero.mpr hu0
    refine Or.inl ⟨hupos, ?_⟩
    have hmem : G k (u, r) ∈ Q₁ k := hGR k ▸ mem_range_self _
    refine hf.inside k ⟨⟨hQ₁W k hmem, hQ₁Q k hmem⟩, fun hb => ?_⟩
    by_cases hr0 : r = 0
    · subst hr0
      rw [hGb] at hb
      have hmemC : e k u ∈ C k := her k ▸ mem_range_self u
      rcases hcapoff k _ hmemC hb with h₁ | h₁
      · exact hu0 ((he k).2 (h₁.trans (he0 k).symm))
      · exact hu.ne ((he k).2 (h₁.trans (he1 k).symm))
    · have hrpos : 0 < r := unitInterval.pos_iff_ne_zero.mpr hr0
      have hT := hQ₁cap k ⟨hmem, hb⟩
      exact hGint k (u, r) hupos hu hrpos hr ((hQ₁bd k).symm ▸ Or.inl hT)
  obtain ⟨k₀⟩ := ‹Nonempty H›
  have hinj : Function.Injective next := hf.inj
  have hper : k₀ ∈ Function.periodicPts next := hinj.mem_periodicPts k₀
  let n := Function.minimalPeriod next k₀
  have hn : 0 < n := Function.minimalPeriod_pos_of_mem_periodicPts hper
  let κ : ℕ → H := fun i => next^[i] k₀
  have hκs : ∀ i, κ (i + 1) = next (κ i) := fun i => Function.iterate_succ_apply' next i k₀
  have hκn : ∀ i, κ (i + n) = κ i := fun i => by
    change next^[i + n] k₀ = next^[i] k₀
    rw [Function.iterate_add_apply, Function.iterate_minimalPeriod]
  have hκinj : ∀ i j, i < n → j < n → κ i = κ j → i = j := fun i j hi hj h =>
    Function.iterate_injOn_Iio_minimalPeriod hi hj h
  obtain ⟨h, hh⟩ := exists_cylinder hn (G := fun i => G (κ i)) (fun i => hGc _)
    (fun i r => by
      rw [hGr, hGl, hκs])
    (fun r => by
      have := hκn 0
      rw [zero_add] at this
      rw [this])
  have hpar : ∀ z : Circle, ∃ i, i < n ∧ ∃ u : I, u < 1 ∧
      z = Circle.exp (2 * Real.pi * ((i + u.1) / n)) ∧ ∀ r, h (z, r) = G (κ i) (u, r) := by
    intro z
    obtain ⟨i, hi, u, hu, rfl⟩ := exists_circle_param hn z
    exact ⟨i, hi, u, hu, rfl, fun r => hh i hi u r⟩
  have htop : ∀ z, h (z, 1) = v := fun z => by
    obtain ⟨i, -, u, -, -, hz⟩ := hpar z
    rw [hz, hGt, hsp1]
  have hne : ∀ p : Circle × I, p.2 < 1 → h p ≠ v := by
    rintro ⟨z, r⟩ hr
    obtain ⟨i, -, u, hu, -, hz⟩ := hpar z
    rw [hz]
    rcases hclass (κ i) (u, r) hr hu with ⟨-, hb⟩ | ⟨-, hb⟩
    · intro h'
      rw [h'] at hb
      exact hf.off _ (κ i) 0 zero_lt_one (by rw [hf.zero]; exact hb)
    · rw [hb]
      exact hspne _ _ hr
  have hinjh : InjOn h {p | p.2 < 1} := by
    rintro ⟨z, r⟩ hr ⟨z', r'⟩ hr' heq
    simp only [mem_ofPred_eq] at hr hr'
    obtain ⟨i, hi, u, hu, ez, hz⟩ := hpar z
    obtain ⟨i', hi', u', hu', ez', hz'⟩ := hpar z'
    have hsame : i = i' ∧ u = u' ∧ r = r' := by
      rw [hz, hz'] at heq
      have hmem' : G (κ i') (u', r') ∈ Q₁ (κ i') := hGR _ ▸ mem_range_self _
      have hmem : G (κ i) (u, r) ∈ Q₁ (κ i) := hGR _ ▸ mem_range_self _
      rcases hclass (κ i) (u, r) hr hu with ⟨h₀, hb⟩ | ⟨h₀, hb⟩ <;>
        rcases hclass (κ i') (u', r') hr' hu' with ⟨h₀', hb'⟩ | ⟨h₀', hb'⟩
      · have hk : κ i = κ i' := by
          by_contra hk
          exact disjoint_left.mp (hf.disj _ _ hk) hb (hQ₁Q _ (heq ▸ hmem'))
        obtain rfl := hκinj i i' hi hi' hk
        have := hGi (κ i) (show (u, r).2 < 1 from hr) (show (u', r').2 < 1 from hr') heq
        exact ⟨rfl, congrArg Prod.fst this, congrArg Prod.snd this⟩
      · rw [heq, hb'] at hb
        exact (hf.off _ _ _ (hparlt _ _) hb).elim
      · rw [← heq, hb] at hb'
        exact (hf.off _ _ _ (hparlt _ _) hb').elim
      · rw [hb, hb'] at heq
        obtain ⟨e₁, e₂⟩ := hspeq _ _ _ _ hr hr' heq
        exact ⟨hκinj i i' hi hi' e₁, h₀.trans h₀'.symm, e₂⟩
    obtain ⟨rfl, rfl, rfl⟩ := hsame
    rw [ez, ez']
  obtain ⟨Φ, hΦinj, hΦ⟩ := exists_disc_of_cone htop hinjh hne
  refine ⟨Φ, hΦinj, ?_, ?_, ?_⟩
  · rw [← coneMap_top 1, hΦ, htop]
  · rintro _ ⟨x, rfl⟩
    obtain ⟨⟨z, r⟩, rfl⟩ := coneMap_surjective x
    obtain ⟨i, -, u, -, -, hz⟩ := hpar z
    rw [hΦ, hz]
    exact hQ₁W _ (hGR _ ▸ mem_range_self _)
  · intro x hx c hc
    obtain ⟨⟨z, r⟩, rfl⟩ := coneMap_surjective x
    have hr : r < 1 := unitInterval.lt_one_iff_ne_one.mpr fun h' => hx (by rw [h', coneMap_top])
    obtain ⟨r', hr', he'⟩ := discScale_coneMap c hc (z, r) hr
    obtain ⟨i, -, u, hu, -, hz⟩ := hpar z
    simp only at he'
    rw [he', hΦ, hΦ, hz, hz]
    rcases hclass (κ i) (u, r) hr hu with ⟨h₀, hb⟩ | ⟨h₀, hb⟩ <;>
      rcases hclass (κ i) (u, r') hr' hu with ⟨h₀', hb'⟩ | ⟨h₀', hb'⟩
    · exact Or.inl ⟨_, hb, hb'⟩
    · exact absurd h₀' h₀.ne'
    · exact absurd h₀ h₀'.ne'
    · refine Or.inr ⟨κ i, _, _, hparpos _ _ hr, hparlt _ _, hparpos _ _ hr', hparlt _ _, hb, hb'⟩
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface

variable {S : Type} [TopologicalSpace S] [T2Space S] {Γ : Drawing S} {X : Set S}
theorem nice_atom (hX : IsGammaNice Γ X) {a : Set S} (ha : a ∈ Γ.A) (hne : (a ∩ X).Nonempty) : a ⊆ X := by
  obtain ⟨𝒜, h𝒜, rfl⟩ := hX
  obtain ⟨z, hza, hzX⟩ := hne
  obtain ⟨b, hb, hzb⟩ := mem_sUnion.mp hzX
  have hab : a = b := by
    have hdis : ∀ {c d : Set S}, c ∈ Γ.A → d ∈ Γ.A → z ∈ c → z ∈ d → c = d := by
      rintro c d ((⟨v, hv, rfl⟩ | hc) | hc) ((⟨w, hw, rfl⟩ | hd) | hd) hzc hzd
      · have h₁ : z = v := hzc
        have h₂ : z = w := hzd
        subst h₁
        subst h₂
        rfl
      · exact ((hd.2.1 hzd).2 (mem_singleton_iff.mp hzc ▸ hv)).elim
      · exact (region_subset hd hzd (Γ.V_subset_U (mem_singleton_iff.mp hzc ▸ hv))).elim
      · exact ((hc.2.1 hzc).2 (mem_singleton_iff.mp hzd ▸ hw)).elim
      · exact Γ.edge_eq_of_mem hc hd hzc hzd
      · exact (region_subset hd hzd (hc.2.1 hzc).1).elim
      · exact (region_subset hc hzc (Γ.V_subset_U (mem_singleton_iff.mp hzd ▸ hw))).elim
      · exact (region_subset hc hzc (hd.2.1 hzd).1).elim
      · exact region_eq_of_mem hc hd hzc hzd
    exact hdis ha (h𝒜 hb) hza hzb
  subst hab
  exact fun x hx => mem_sUnion.mpr ⟨a, hb, hx⟩
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval Metric OnePoint

variable {S : Type} [TopologicalSpace S]
theorem isClosedDisc_image {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {K : Set X} (hK : IsClosedDisc K) {G : X → Y} (hG : ContinuousOn G K) (hi : InjOn G K) :
    IsClosedDisc (G '' K) ∧ discBd (G '' K) = G '' discBd K := by
  obtain ⟨φ⟩ := id hK
  have hc : CompactSpace K := by
    have : CompactSpace ClosedUnitDisc := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    exact φ.compactSpace
  let j : K → G '' K := fun x => ⟨G x.1, x.1, x.2, rfl⟩
  have hjc : Continuous j := Continuous.subtype_mk hG.domRestrict _
  have hjb : Function.Bijective j := by
    constructor
    · intro x y hxy
      exact Subtype.ext (hi x.2 y.2 (congrArg Subtype.val hxy))
    · rintro ⟨_, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have : T2Space (G '' K) := inferInstance
  let J : K ≃ₜ G '' K := hjc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective j hjb)
  let ψ : ClosedUnitDisc ≃ₜ G '' K := φ.trans J
  refine ⟨⟨ψ⟩, ?_⟩
  rw [disc_boundary _ ψ, disc_boundary _ φ, image_image]
  rfl
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval

variable {S : Type} [TopologicalSpace S]
structure IsPolar (Γ : Drawing S) (z : S) (Φ : C(ClosedUnitDisc, S)) : Prop where
  inj : Function.Injective Φ
  centre : Φ polarCentre = z
  nhd : z ∈ interior (range Φ)
  ray : ∀ x, x ≠ polarCentre → ∀ c : I, 0 < c → ∃ a ∈ Γ.A, Φ x ∈ a ∧ Φ (discScale c x) ∈ a
variable [T2Space S]
theorem IsPolar.star {Γ : Drawing S} {z : S} {Φ : C(ClosedUnitDisc, S)} (hp : IsPolar Γ z Φ) {Z : Set S}
    (hc : IsClosed Z) (hn : IsGammaNice Γ Z) {x : ClosedUnitDisc} (hx : Φ x ∈ Z) (c : I) :
    Φ (discScale c x) ∈ Z := by
  have hpos : ∀ c : I, 0 < c → Φ (discScale c x) ∈ Z := by
    intro c hc₀
    by_cases hxc : x = polarCentre
    · have : discScale c x = x := by
        subst hxc
        exact Subtype.ext (by simp [discScale, polarCentre])
      rwa [this]
    · obtain ⟨a, ha, h₁, h₂⟩ := hp.ray x hxc c hc₀
      exact nice_atom hn ha ⟨_, h₁, hx⟩ h₂
  rcases eq_or_lt_of_le (unitInterval.nonneg c) with h0 | h0
  · have hcf : Continuous fun t : I => Φ (discScale t x) :=
      (Φ.continuous.comp continuous_discScale).comp (Continuous.prodMk continuous_id continuous_const)
    have hcl : IsClosed {t : I | Φ (discScale t x) ∈ Z} := hc.preimage hcf
    have hsub : Ioi (0 : I) ⊆ {t : I | Φ (discScale t x) ∈ Z} := fun t ht => hpos t ht
    have h₁ := closure_minimal hsub hcl
    rw [closure_Ioi' ⟨1, zero_lt_one⟩] at h₁
    have h₂ : c = 0 := Subtype.ext h0.symm
    rw [h₂]
    exact h₁ (mem_Ici.mpr le_rfl)
  · exact hpos c h0
theorem exists_isPolar_of_fan {H : Type} [Finite H] [Nonempty H] (hS : IsClosedSurface S) {Γ : Drawing S}
    {next : H → H} {v : S} {s : H → I → S} {Q B : H → Set S} {W : Set S} {τ : H → I}
    (hf : IsFan next v s Q B W τ) (hB : ∀ k x y, x ∈ B k → y ∈ B k → ∃ a ∈ Γ.A, x ∈ a ∧ y ∈ a)
    (hs : ∀ k (t t' : I), 0 < t → t < 1 → 0 < t' → t' < 1 → ∃ a ∈ Γ.A, s k t ∈ a ∧ s k t' ∈ a) :
    ∃ Φ, IsPolar Γ v Φ := by
  obtain ⟨Φ, hΦ, hc, -, hray⟩ := exists_polar_of_fan hS hf
  refine ⟨Φ, hΦ, hc, ?_, fun x hx c hc₀ => ?_⟩
  · have hemb : IsEmbedding Φ := (Φ.continuous.isClosedEmbedding hΦ).isEmbedding
    let e : ClosedUnitDisc ≃ₜ range Φ := hemb.toHomeomorph
    have hD : IsClosedDisc (range Φ) := ⟨e⟩
    rw [interior_eq_sdiff_discBd hS hD, disc_boundary (range Φ) e]
    refine ⟨⟨_, hc⟩, ?_⟩
    rintro ⟨y, hy, hye⟩
    have hy₀ : y = polarCentre := by
      apply hΦ
      rw [hc]
      exact hye
    have : ‖y.1‖ = 1 := mem_sphere_zero_iff_norm.mp hy
    rw [hy₀] at this
    simp [polarCentre] at this
  · rcases hray x hx c hc₀ with ⟨k, h₁, h₂⟩ | ⟨k, t, t', h₁, h₂, h₃, h₄, e₁, e₂⟩
    · exact hB k _ _ h₁ h₂
    · rw [e₁, e₂]
      exact hs k t t' h₁ h₂ h₃ h₄
theorem exists_isPolar_of_sectors (hS : IsClosedSurface S) {Γ : Drawing S} {γ : Set S → I → S}
    (hγ : EdgePar Γ γ) {v : S} (hv : v ∈ Γ.V) (h2 : 2 ≤ Nat.card (halfEdges Γ γ v)) :
    ∃ Φ, IsPolar Γ v Φ := by
  have hlc : LocallyConnectedSpace S := IsClosedSurface.locallyConnectedSpace hS
  obtain ⟨next, ρ, P, W, Q, τ, hsec⟩ := exists_sectors hS Γ hγ hv h2
  have hcor := IsSectors.corners hsec
  have hfin : Finite (halfEdges Γ γ v) := (finite_halfEdges Γ γ v).to_subtype
  have hne : Nonempty (halfEdges Γ γ v) := (Finite.one_lt_card_iff_nontrivial.mp h2).to_nonempty
  have hR : ∀ k, ρ k ∈ Γ.R := IsCorners.region hcor
  have hPoff : ∀ k x, x ∈ P k → x ∉ Γ.U := fun k x hx => region_subset (hR k) (IsSectors.sub hsec k hx)
  have hspU : ∀ (i : halfEdges Γ γ v) (t : I), spoke γ i.1 t ∈ Γ.U := by
    intro i t
    rcases eq_or_lt_of_le (unitInterval.nonneg t) with h0 | h0
    · have : t = 0 := Subtype.ext h0.symm
      rw [this, spoke_zero, i.2.2]
      exact Γ.V_subset_U hv
    · exact (i.2.1.2.1 (spoke_mem_edge hγ i.2.1 h0)).1
  have hspV : ∀ (i : halfEdges Γ γ v), spoke γ i.1 0 = v := fun i => by
    rw [spoke_zero]
    exact i.2.2
  have hf : IsFan next v (fun i t => spoke γ i.1 t) Q P W τ := by
    refine ⟨IsCorners.inj hcor, IsCorners.reach hcor, IsSectors.next_ne hsec, fun k => continuous_spoke hγ k.2.1,
      fun k => spoke_injective hγ k.2.1, hspV, ?_, IsSectors.disc hsec, IsSectors.bd hsec,
      IsSectors.isOpen hsec, IsSectors.mem hsec, IsSectors.pos hsec, IsSectors.left hsec, IsSectors.right hsec,
      IsSectors.inside hsec, ?_, fun k i t _ h => hPoff k _ h (hspU i t)⟩
    · intro i j hij t t' ht ht' h
      by_contra ht0
      have htp : 0 < t := unitInterval.pos_iff_ne_zero.mpr ht0
      rcases eq_or_lt_of_le (unitInterval.nonneg t') with h0 | h0
      · have ht'0 : t' = 0 := Subtype.ext h0.symm
        rw [ht'0, hspV] at h
        exact (i.2.1.2.1 (spoke_mem_edge hγ i.2.1 htp)).2 (by rw [show spoke γ i.1 t = v from h]; exact hv)
      · have hne' : i.1 ≠ j.1 := fun e => hij (Subtype.ext e)
        exact ht.ne (spoke_eq_of_ne hγ i.2.1 j.2.1 hne' htp h0 h).1
    · intro k j hkj
      refine disjoint_left.mpr fun x hx hxQ => hPoff k x hx ?_
      exact IsSectors.inter hsec k j hkj ⟨IsSectors.subQ hsec k hx, hxQ⟩
  refine exists_isPolar_of_fan hS hf (fun k x y hx hy => ?_) fun k t t' h₁ _ h₃ _ => ?_
  · exact ⟨ρ k, Or.inr (hR k), IsSectors.sub hsec k hx, IsSectors.sub hsec k hy⟩
  · exact ⟨k.1.1, Or.inl (Or.inr k.2.1), spoke_mem_edge hγ k.2.1 h₁, spoke_mem_edge hγ k.2.1 h₃⟩
end GraphMinor.GM11
end
section
namespace GraphMinor.Surface
open Set Topology Metric Filter Complex
variable {T : Type} [TopologicalSpace T]
structure StripChart (O : Set ℂ) (K : ℂ → T) : Prop where
  isOpen : IsOpen O
  hc : ContinuousOn K O
  hi : InjOn K O
  ho : ∀ W, IsOpen W → W ⊆ O → IsOpen (K '' W)
theorem exp_strip_inj {x x' y y' : ℝ} (hx : x ∈ Ioo (-Real.pi) Real.pi) (hx' : x' ∈ Ioo (-Real.pi) Real.pi)
    (hy : 0 < 1 + y) (hy' : 0 < 1 + y')
    (h : ((1 + y : ℝ) : ℂ) * exp (x * I) = ((1 + y' : ℝ) : ℂ) * exp (x' * I)) : x = x' ∧ y = y' := by
  have h1 := congrArg norm h
  rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, norm_exp_ofReal_mul_I, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hy.le, Real.norm_of_nonneg hy'.le, mul_one, mul_one] at h1
  have hyy : y = y' := by linarith
  subst hyy
  have h2 : exp (x * I) = exp (x' * I) := mul_left_cancel₀ (by exact_mod_cast hy.ne') h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h2
  have h3 : x = x' + n * (2 * Real.pi) := by
    have h4 := congrArg Complex.im hn
    simp at h4
    linarith
  have hpi := Real.pi_pos
  have h5 : (n : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith [hx.2, hx'.1]
  have h6 : -(2 * Real.pi) < (n : ℝ) * (2 * Real.pi) := by linarith [hx.1, hx'.2]
  have h7 : (n : ℝ) < 1 := by nlinarith
  have h8 : (-1 : ℝ) < n := by nlinarith
  have h9 : n = 0 := by
    have h10 : n < 1 := by exact_mod_cast h7
    have h11 : -1 < n := by exact_mod_cast h8
    omega
  subst h9
  exact ⟨by simpa using h3, rfl⟩
theorem exists_stripChart (hman : ∀ x : T, IsManifoldPoint x) {R : ℝ} {U : Set T} {h : T → ℂ} {g : ℂ → T}
    (c : BallChart R U h g) {a : unitInterval → T} (ha : IsArcMap a) (hU : range a ⊆ U) :
    ∃ (O : Set ℂ) (K : ℂ → T) (θ : unitInterval → ℝ), StripChart O K ∧ Continuous θ ∧ StrictMono θ ∧
      ∀ t, (θ t : ℂ) ∈ O ∧ K (θ t) = a t := by
  have hac : Continuous fun t => h (a t) :=
    c.hc.comp_continuous ha.1 fun t => hU (mem_range_self t)
  have hai : Function.Injective fun t => h (a t) := fun s t he => ha.2 (by
    have := congrArg g he
    rwa [c.gh (hU (mem_range_self s)), c.gh (hU (mem_range_self t))] at this)
  obtain ⟨G, θ, hθc, hθm, hθr, hGa⟩ := exists_straight (a := fun t => h (a t)) ⟨hac, hai⟩
  let S : ℂ → ℂ := fun z => G.symm (((1 + z.im : ℝ) : ℂ) * exp ((z.re : ℂ) * I))
  have hSc : Continuous S := by
    refine G.symm.continuous.comp ?_
    have h1 : Continuous fun z : ℂ => (z.re : ℂ) := continuous_ofReal.comp continuous_re
    have h2 : Continuous fun z : ℂ => ((1 + z.im : ℝ) : ℂ) := continuous_ofReal.comp (by fun_prop)
    fun_prop
  let O : Set ℂ := {z | z.re ∈ Ioo (-Real.pi) Real.pi ∧ z.im ∈ Ioo (-1 : ℝ) 1 ∧ S z ∈ ball 0 R}
  have hOo : IsOpen O := by
    refine IsOpen.inter (isOpen_Ioo.preimage continuous_re) (IsOpen.inter (isOpen_Ioo.preimage continuous_im) (isOpen_ball.preimage hSc))
  have hK : ContinuousOn (fun z => g (S z)) O :=
    c.gc.comp hSc.continuousOn fun z hz => hz.2.2
  have hKi : InjOn (fun z => g (S z)) O := by
    intro z hz w hw he
    have h1 : S z = S w := by
      have := congrArg h he
      simpa only [c.hg hz.2.2, c.hg hw.2.2] using this
    have h2 := exp_strip_inj hz.1 hw.1 (by linarith [hz.2.1.1]) (by linarith [hw.2.1.1]) (G.symm.injective h1)
    exact Complex.ext h2.1 h2.2
  refine ⟨O, fun z => g (S z), θ, ⟨hOo, hK, hKi, fun W hW hWO => ?_⟩, hθc, hθm, fun t => ?_⟩
  · exact isOpen_image_of_manifold hW (hK.mono hWO) (hKi.mono hWO) fun z _ => hman _
  · have hS : S (θ t) = h (a t) := by
      simp only [S, ofReal_re, ofReal_im, add_zero, ofReal_one, one_mul]
      rw [← hGa, G.symm_apply_apply]
    refine ⟨⟨by simpa using hθr t, by simp, ?_⟩, ?_⟩
    · rw [hS]
      exact c.hm (hU (mem_range_self t))
    · simp only [hS]
      exact c.gh (hU (mem_range_self t))
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric
variable {X : Type} [TopologicalSpace X]
variable [T2Space X]
theorem comps_two {Y X₁ X₂ A₁ A₂ : Set X} (hA : A₁ ≠ A₂) (hc : componentsIn Y = {A₁, A₂}) (hY : Y = X₁ ∪ X₂)
    (hd : Disjoint X₁ X₂) (h₁ : IsPreconnected X₁) (h₂ : IsPreconnected X₂) (n₁ : X₁.Nonempty) (n₂ : X₂.Nonempty) :
    (A₁ = X₁ ∧ A₂ = X₂) ∨ (A₁ = X₂ ∧ A₂ = X₁) := by
  obtain ⟨x₁, hx₁⟩ := n₁
  obtain ⟨x₂, hx₂⟩ := n₂
  have hs₁ : X₁ ⊆ Y := hY ▸ subset_union_left
  have hs₂ : X₂ ⊆ Y := hY ▸ subset_union_right
  have h3 : X₁ ⊆ connectedComponentIn Y x₁ := h₁.subset_connectedComponentIn hx₁ hs₁
  have h4 : X₂ ⊆ connectedComponentIn Y x₂ := h₂.subset_connectedComponentIn hx₂ hs₂
  have hne : connectedComponentIn Y x₁ ≠ connectedComponentIn Y x₂ := fun he => by
    have hall : ∀ y ∈ Y, connectedComponentIn Y y = connectedComponentIn Y x₁ := fun y hy => by
      rcases (hY ▸ hy : y ∈ X₁ ∪ X₂) with h5 | h5
      · exact (connectedComponentIn_eq (h3 h5)).symm
      · rw [he]
        exact (connectedComponentIn_eq (h4 h5)).symm
    have h5 : A₁ ∈ componentsIn Y := hc ▸ .inl rfl
    have h6 : A₂ ∈ componentsIn Y := hc ▸ .inr rfl
    obtain ⟨y, hy, rfl⟩ := h5
    obtain ⟨z, hz, rfl⟩ := h6
    exact hA ((hall y hy).trans (hall z hz).symm)
  have hd' : Disjoint (connectedComponentIn Y x₁) (connectedComponentIn Y x₂) :=
    Set.disjoint_left.mpr fun y hy hy' => hne ((connectedComponentIn_eq hy).trans (connectedComponentIn_eq hy').symm)
  have e₁ : connectedComponentIn Y x₁ = X₁ := Subset.antisymm (fun y hy => by
    rcases (hY ▸ connectedComponentIn_subset Y x₁ hy : y ∈ X₁ ∪ X₂) with h5 | h5
    · exact h5
    · exact absurd (h4 h5) (Set.disjoint_left.mp hd' hy)) h3
  have e₂ : connectedComponentIn Y x₂ = X₂ := Subset.antisymm (fun y hy => by
    rcases (hY ▸ connectedComponentIn_subset Y x₂ hy : y ∈ X₁ ∪ X₂) with h5 | h5
    · exact absurd hy (Set.disjoint_left.mp hd' (h3 h5))
    · exact h5) h4
  have m₁ : X₁ ∈ componentsIn Y := ⟨x₁, hs₁ hx₁, e₁⟩
  have m₂ : X₂ ∈ componentsIn Y := ⟨x₂, hs₂ hx₂, e₂⟩
  rw [hc] at m₁ m₂
  have hX : X₁ ≠ X₂ := fun h => hne (e₁.trans (h.trans e₂.symm))
  rcases m₁ with m₁ | m₁ <;> rcases m₂ with m₂ | m₂
  · exact absurd (m₁.trans m₂.symm) hX
  · exact .inl ⟨m₁.symm, m₂.symm⟩
  · exact .inr ⟨m₂.symm, m₁.symm⟩
  · exact absurd (m₁.trans m₂.symm) hX
end GraphMinor.Surface
end
section
namespace GraphMinor.GM07
open Set Function Topology GraphMinor.Surface GraphMinor.GM11

variable {S : Type} [TopologicalSpace S]
private theorem isClosedSurface_subtype_of_isClopen {T : Type} [TopologicalSpace T]
    (hT : IsClosedSurface T) {C : Set T} (hC : IsClopen C) :
    IsClosedSurface C := by
  have : CompactSpace T := hT.1
  have : T2Space T := hT.2.1
  refine ⟨isCompact_iff_compactSpace.mp hC.1.isCompact, inferInstance, fun x => ?_⟩
  obtain ⟨U, hU, hxU, ⟨e⟩⟩ := hT.2.2 x.1
  let W : Set OpenUnitDisc := (e.symm ⁻¹' {u : U | u.1 ∈ C})
  have hW_open : IsOpen W :=
    (hC.2.preimage continuous_subtype_val).preimage e.symm.continuous
  let hxW : e ⟨x.1, hxU⟩ ∈ W := by
    show (e.symm (e ⟨x.1, hxU⟩)).1 ∈ C
    rw [e.symm_apply_apply]
    exact x.2
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    (Metric.isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap _ hW_open)
    (e ⟨x.1, hxU⟩).1 ⟨e ⟨x.1, hxU⟩, hxW, rfl⟩
  let c : ℂ := complexPlane.symm (e ⟨x.1, hxU⟩).1
  have hball_sub : Metric.ball c ε ⊆ complexPlane.symm '' (Subtype.val '' W) := by
    intro z hz
    have hz' : complexPlane z ∈ Metric.ball (e ⟨x.1, hxU⟩).1 ε := by
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      have : complexPlane z - (e ⟨x.1, hxU⟩).1 = complexPlane (z - c) := by
        simp [c, map_sub]
      rw [this, LinearIsometryEquiv.norm_map]
      exact hz
    have h1 := mem_image_of_mem complexPlane.symm (hball hz')
    rw [LinearIsometryEquiv.symm_apply_apply] at h1
    exact h1
  obtain ⟨b⟩ := exists_homeomorph_ball c hε
  let B_disc : Set OpenUnitDisc :=
    {u : OpenUnitDisc | complexPlane.symm u.1 ∈ Metric.ball c ε}
  have hB_sub_W : B_disc ⊆ W := by
    intro u hu
    obtain ⟨_, ⟨w, hwW, rfl⟩, hweq⟩ := hball_sub hu
    have : u = w := Subtype.ext (complexPlane.symm.injective hweq.symm)
    exact this ▸ hwW
  let U' : Set C := {y : C | ∃ hy : y.1 ∈ U, e ⟨y.1, hy⟩ ∈ B_disc}
  have hU'_eq : U' = Subtype.val ⁻¹' (Subtype.val '' (e ⁻¹' B_disc)) := by
    ext y
    constructor
    · rintro ⟨hy, hB⟩
      exact ⟨⟨y.1, hy⟩, hB, rfl⟩
    · rintro ⟨⟨z, hzU⟩, hB, hzy⟩
      cases hzy
      exact ⟨hzU, hB⟩
  have hB_open : IsOpen B_disc :=
    Metric.isOpen_ball.preimage (complexPlane.symm.continuous.comp continuous_subtype_val)
  have hU'_open : IsOpen U' := by
    rw [hU'_eq]
    exact (hU.isOpenEmbedding_subtypeVal.isOpenMap _ (hB_open.preimage e.continuous)).preimage
      continuous_subtype_val
  have hxU' : x ∈ U' := ⟨hxU, by simp [B_disc, c, hε]⟩
  let toBall : U' → Metric.ball c ε := fun y =>
    ⟨complexPlane.symm (e ⟨y.1.1, y.2.choose⟩).1, y.2.choose_spec⟩
  let fromBall : Metric.ball c ε → U' := fun z =>
    have hz_in : complexPlane z.1 ∈ OpenUnitDisc := by
      obtain ⟨_, ⟨w, _, rfl⟩, hweq⟩ := hball_sub z.2
      have : complexPlane z.1 = w.1 := by
        rw [← hweq, complexPlane.apply_symm_apply]
      exact this ▸ w.2
    let u : OpenUnitDisc := ⟨complexPlane z.1, hz_in⟩
    have huB : u ∈ B_disc := by
      show complexPlane.symm (complexPlane z.1) ∈ Metric.ball c ε
      rw [complexPlane.symm_apply_apply]
      exact z.2
    have huW : u ∈ W := hB_sub_W huB
    ⟨⟨(e.symm u).1, huW⟩, (e.symm u).2, by
      show e (e.symm u) ∈ B_disc
      rw [e.apply_symm_apply]
      exact huB⟩
  have h_left : LeftInverse fromBall toBall := by
    intro y
    ext1
    ext1
    show (e.symm ⟨complexPlane (complexPlane.symm (e ⟨y.1.1, y.2.choose⟩).1), _⟩).1 = y.1.1
    simp only [complexPlane.apply_symm_apply, Subtype.coe_eta, e.symm_apply_apply]
  have h_right : RightInverse fromBall toBall := by
    intro z
    ext1
    show complexPlane.symm (e (e.symm ⟨complexPlane z.1, _⟩)).1 = z.1
    simp only [e.apply_symm_apply, complexPlane.symm_apply_apply]
  have h_to_cont : Continuous toBall := by
    refine Continuous.subtype_mk ?_ _
    refine complexPlane.symm.continuous.comp (continuous_subtype_val.comp (e.continuous.comp ?_))
    exact Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
  have h_from_cont : Continuous fromBall := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    refine continuous_subtype_val.comp (e.symm.continuous.comp ?_)
    exact Continuous.subtype_mk (complexPlane.continuous.comp continuous_subtype_val) _
  let e' : U' ≃ₜ Metric.ball c ε :=
    { toFun := toBall
      invFun := fromBall
      left_inv := h_left
      right_inv := h_right
      continuous_toFun := h_to_cont
      continuous_invFun := h_from_cont }
  exact ⟨U', hU'_open, hxU', ⟨e'.trans b⟩⟩
private theorem isSurface_and_bd_empty_of_isClosedSurface {T : Type} [TopologicalSpace T]
    (hT : IsClosedSurface T) : IsSurface T ∧ bd T = ∅ := by
  refine ⟨⟨hT.1, hT.2.1, fun x => (hT.2.2 x).isManifoldPoint⟩, ?_⟩
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  exact hx (hT.2.2 x)
theorem nullHomotopicOArcIn_bounds_disc
    (hS : IsSurface S) {Z F : Set S} (_hF : IsOArc F) (hFZ : F ⊆ Z)
    (hnull : IsNullHomotopicOArcIn Z F) :
    ∃ Δ : Set S, Δ ⊆ Z ∧ IsClosedDisc Δ ∧ discBd Δ = F := by
  have : CompactSpace S := hS.1
  have : T2Space S := hS.2.1
  obtain ⟨T, _, j, K, hT_closed, hj, _, _, _⟩ := exists_capAll S hS
  have : T2Space T := hT_closed.2.1
  have : LocallyConnectedSpace T := IsClosedSurface.locallyConnectedSpace hT_closed
  obtain ⟨φ, c, hcZ, ψ, hψZ, hψ0, hψ1⟩ := hnull
  let x₀ : S := (φ 1).1
  let C : Set T := connectedComponent (j x₀)
  have hC_clopen : IsClopen C := isClopen_connectedComponent
  have hC_closedSurf : IsClosedSurface C := isClosedSurface_subtype_of_isClopen hT_closed hC_clopen
  obtain ⟨hC_surf, hC_bd⟩ := isSurface_and_bd_empty_of_isClosedSurface hC_closedSurf
  have hC_conn : ConnectedSpace C :=
    isConnected_iff_connectedSpace.mp ⟨⟨j x₀, mem_connectedComponent⟩, isPreconnected_connectedComponent⟩
  have hψ_conn : IsPreconnected (range (j ∘ ψ)) := by
    have : PreconnectedSpace (Circle × unitInterval) := inferInstance
    exact isPreconnected_range (hj.continuous.comp ψ.continuous)
  have hψ0_eq : ∀ w : Circle, ψ (w, 0) = (φ w).1 := hψ0
  have hψ1_eq : ∀ w : Circle, ψ (w, 1) = c := hψ1
  have hψ_sub_C : range (j ∘ ψ) ⊆ C := by
    refine hψ_conn.subset_connectedComponent ⟨(1, 0), ?_⟩
    show j (ψ (1, 0)) = j x₀
    rw [hψ0_eq 1]
  have hF_sub_C : j '' F ⊆ C := by
    rintro _ ⟨y, hyF, rfl⟩
    obtain ⟨w, hw⟩ := φ.surjective ⟨y, hyF⟩
    have hw' : (φ w).1 = y := congrArg Subtype.val hw
    rw [← hw', ← hψ0_eq w]
    exact hψ_sub_C ⟨(w, 0), rfl⟩
  have hc_mem_C : j c ∈ C := by
    rw [← hψ1_eq 1]
    exact hψ_sub_C ⟨(1, 1), rfl⟩
  let Z_C : Set C := Subtype.val ⁻¹' (j '' Z)
  let F_C : Set C := Subtype.val ⁻¹' (j '' F)
  have hFC_sub_ZC : F_C ⊆ Z_C := preimage_mono (image_mono hFZ)
  let toFC : F → F_C := fun y => ⟨⟨j y.1, hF_sub_C (mem_image_of_mem j y.2)⟩, mem_image_of_mem j y.2⟩
  have htoFC_bij : Bijective toFC := by
    constructor
    · intro y₁ y₂ h
      exact Subtype.ext (hj.injective (congrArg (fun u : F_C => u.1.1) h))
    · intro u
      obtain ⟨y, hyF, hyu⟩ := u.2
      refine ⟨⟨y, hyF⟩, ?_⟩
      ext1
      ext1
      exact hyu
  have htoFC_cont : Continuous toFC :=
    Continuous.subtype_mk (Continuous.subtype_mk (hj.continuous.comp continuous_subtype_val) _) _
  have : CompactSpace F := φ.compactSpace
  let eFC : F ≃ₜ F_C := htoFC_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective toFC htoFC_bij)
  let φ_C : Circle ≃ₜ F_C := φ.trans eFC
  have hFC_oarc : IsOArc F_C := ⟨φ_C⟩
  have hFC_null : IsNullHomotopicOArcIn Z_C F_C := by
    refine ⟨φ_C, ⟨j c, hc_mem_C⟩, mem_image_of_mem j hcZ,
      ⟨fun p => ⟨j (ψ p), hψ_sub_C ⟨p, rfl⟩⟩,
        Continuous.subtype_mk (hj.continuous.comp ψ.continuous) _⟩,
      fun p => mem_image_of_mem j (hψZ p), fun x => ?_, fun x => ?_⟩
    · apply Subtype.ext
      show j (ψ (x, 0)) = j (φ x).1
      rw [hψ0_eq x]
    · apply Subtype.ext
      show j (ψ (x, 1)) = j c
      rw [hψ1_eq x]
  have hFC_disj : Disjoint F_C (bd C) := by
    rw [hC_bd]
    exact disjoint_empty F_C
  obtain ⟨Δ_C, hΔC_sub, hΔC_disc, hΔC_bd⟩ :=
    (BoundaryInput.epstein C Z_C F_C hC_surf hC_conn hFC_oarc hFC_sub_ZC hFC_disj).1 hFC_null
  have hΔC_in_range : Subtype.val '' Δ_C ⊆ j '' Z :=
    image_subset_iff.mpr hΔC_sub
  let Δ : Set S := j ⁻¹' (Subtype.val '' Δ_C)
  have hΔ_sub_Z : Δ ⊆ Z := by
    intro x hx
    obtain ⟨y, hyZ, hyx⟩ := hΔC_in_range hx
    exact hj.injective hyx ▸ hyZ
  have : Nonempty S := ⟨x₀⟩
  obtain ⟨j_inv, hj_inv_cont, hj_inv_left⟩ :=
    exists_inv_of_compactOn isCompact_univ hj.continuous.continuousOn hj.injective.injOn
  rw [image_univ] at hj_inv_cont
  have hsub_cont : ContinuousOn (j_inv ∘ (Subtype.val : C → T)) Δ_C := by
    refine (hj_inv_cont.mono ?_).comp continuous_subtype_val.continuousOn (mapsTo_image _ _)
    exact hΔC_in_range.trans (image_subset_range _ _)
  have hsub_inj : InjOn (j_inv ∘ (Subtype.val : C → T)) Δ_C := by
    intro u₁ hu₁ u₂ hu₂ heq
    obtain ⟨x₁, _, hx₁⟩ := hΔC_in_range (mem_image_of_mem Subtype.val hu₁)
    obtain ⟨x₂, _, hx₂⟩ := hΔC_in_range (mem_image_of_mem Subtype.val hu₂)
    have h1 : j_inv u₁.1 = x₁ := by rw [← hx₁, hj_inv_left (mem_univ x₁)]
    have h2 : j_inv u₂.1 = x₂ := by rw [← hx₂, hj_inv_left (mem_univ x₂)]
    have h12 : x₁ = x₂ := h1.symm.trans (heq.trans h2)
    exact Subtype.ext (hx₁.symm.trans (by rw [h12, hx₂]))
  obtain ⟨hΔ_disc', hΔ_bd'⟩ := isClosedDisc_image hΔC_disc hsub_cont hsub_inj
  have himg_eq : (j_inv ∘ (Subtype.val : C → T)) '' Δ_C = Δ := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨y, _, hy⟩ := hΔC_in_range (mem_image_of_mem Subtype.val hu)
      have h1 : j_inv u.1 = y := by rw [← hy, hj_inv_left (mem_univ y)]
      show j (j_inv u.1) ∈ Subtype.val '' Δ_C
      rw [h1, hy]
      exact ⟨u, hu, rfl⟩
    · intro hx
      obtain ⟨u, hu, hux⟩ := hx
      refine ⟨u, hu, ?_⟩
      show j_inv u.1 = x
      rw [hux, hj_inv_left (mem_univ x)]
  rw [himg_eq] at hΔ_disc' hΔ_bd'
  refine ⟨Δ, hΔ_sub_Z, hΔ_disc', ?_⟩
  rw [hΔ_bd', hΔC_bd]
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨y, hyF, hyu⟩ := hu
    have h1 : j_inv u.1 = y := by rw [← hyu, hj_inv_left (mem_univ y)]
    show j_inv u.1 ∈ F
    rw [h1]
    exact hyF
  · intro hxF
    refine ⟨⟨j x, hF_sub_C (mem_image_of_mem j hxF)⟩, mem_image_of_mem j hxF, ?_⟩
    show j_inv (j x) = x
    exact hj_inv_left (mem_univ x)
theorem nullHomotopicOArc_bounds_disc
    (hS : IsSurface S) {F : Set S} (hF : IsOArc F) (hnull : IsNullHomotopicOArc F) :
    ∃ Δ : Set S, IsClosedDisc Δ ∧ discBd Δ = F := by
  obtain ⟨Δ, _, hΔ, hbd⟩ :=
    nullHomotopicOArcIn_bounds_disc hS hF (subset_univ F) hnull
  exact ⟨Δ, hΔ, hbd⟩
end GraphMinor.GM07
end
section
namespace GraphMinor.GM07
open Set Function Topology Metric unitInterval Classical
open GraphMinor.Surface GraphMinor.GM11

variable {S : Type} [TopologicalSpace S]
private theorem convex_halfPlane : Convex ℝ halfPlane := by
  intro x hx y hy a b ha hb _
  show 0 ≤ (a • x + b • y).re
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have hx' : 0 ≤ x.re := hx
  have hy' : 0 ≤ y.re := hy
  positivity
private theorem joinedIn_iff_eq_or_exists_isLineWithEnds' [T2Space S] {Z : Set S} {a b : S}
    (ha : a ∈ Z) (hb : b ∈ Z) :
    JoinedIn Z a b ↔ a = b ∨ ∃ L : Set S, L ⊆ Z ∧ IsLineWithEnds L a b := by
  constructor
  · intro h
    rcases eq_or_ne a b with rfl | hne
    · exact Or.inl rfl
    · obtain ⟨γ, hγ⟩ := h
      obtain ⟨e, he_cont, he_inj, he0, he1, he_sub⟩ :=
        exists_arc_of_path γ.continuous (by simpa [γ.source, γ.target] using hne)
      have he_emb : IsEmbedding e := (he_cont.isClosedEmbedding he_inj).isEmbedding
      refine Or.inr ⟨range e, ?_, he_emb.toHomeomorph, ?_, ?_⟩
      · intro x hx
        obtain ⟨t, rfl⟩ := he_sub hx
        exact hγ t
      · exact he0.trans γ.source
      · exact he1.trans γ.target
  · rintro (rfl | ⟨L, hLZ, f, hf0, hf1⟩)
    · exact JoinedIn.refl ha
    · let p : Path a b :=
        { toContinuousMap := ⟨fun t => (f t).1, continuous_subtype_val.comp f.continuous⟩
          source' := hf0
          target' := hf1 }
      exact ⟨p, fun t => hLZ (f t).2⟩
private theorem isArcConnected_of_isPathConnected [T2Space S] {Z : Set S}
    (hZ : IsPathConnected Z) : IsArcConnected Z := by
  intro a ha b hb hne
  exact ((joinedIn_iff_eq_or_exists_isLineWithEnds' ha hb).mp
    (hZ.joinedIn a ha b hb)).resolve_left hne
theorem exists_path_of_isArcConnected [T2Space S] {Z : Set S} (hZ : IsArcConnected Z)
    {a b : S} (ha : a ∈ Z) (hb : b ∈ Z) :
    ∃ γ : C(unitInterval, S), range γ ⊆ Z ∧ γ 0 = a ∧ γ 1 = b := by
  rcases eq_or_ne a b with rfl | hne
  · refine ⟨ContinuousMap.const unitInterval a, ?_, rfl, rfl⟩
    rintro _ ⟨_, rfl⟩
    exact ha
  · obtain ⟨L, hLZ, f, hf0, hf1⟩ := hZ a ha b hb hne
    refine ⟨⟨fun t => (f t).1, continuous_subtype_val.comp f.continuous⟩, ?_, hf0, hf1⟩
    rintro _ ⟨t, rfl⟩
    exact hLZ (f t).2
def PathsHomotopicRelIn (W : Set S) (γ₀ γ₁ : C(unitInterval, S)) : Prop :=
  ∃ H : C(unitInterval × unitInterval, S),
    (∀ p, H p ∈ W) ∧
    (∀ t, H (t, 0) = γ₀ t) ∧
    (∀ t, H (t, 1) = γ₁ t) ∧
    (∀ s, H (0, s) = γ₀ 0) ∧
    (∀ s, H (1, s) = γ₀ 1)
theorem exists_chart_ball_subset (hS : IsSurface S) (x : S) {A : Set S}
    (hA : IsOpen A) (hxA : x ∈ A) :
    ∃ W : Set S, W ⊆ A ∧ x ∈ W ∧ IsOpen W ∧ IsArcConnected W ∧ IsFlat W ∧
      (∀ γ₀ γ₁ : C(unitInterval, S), range γ₀ ⊆ W → range γ₁ ⊆ W →
        γ₀ 0 = γ₁ 0 → γ₀ 1 = γ₁ 1 → PathsHomotopicRelIn W γ₀ γ₁) := by
  have : T2Space S := hS.2.1
  obtain ⟨U, O, j, k, hU, hO, hxU, hj, hk, hjU, _, hkj, hjk⟩ := (hS.2.2 x).exists_chart
  have hUA_open : IsOpen (U ∩ A) := hU.inter hA
  obtain ⟨O₁, hO₁_open, hO₁_eq⟩ := continuousOn_iff'.mp hk (U ∩ A) hUA_open
  have hjx_mem : j x ∈ O ∩ O₁ := by
    refine ⟨(hjU hxU).1, ?_⟩
    have hmem : j x ∈ k ⁻¹' (U ∩ A) ∩ (O ∩ halfPlane) := by
      refine ⟨?_, hjU hxU⟩
      show k (j x) ∈ U ∩ A
      rw [hkj hxU]
      exact ⟨hxU, hxA⟩
    rw [hO₁_eq] at hmem
    exact hmem.1
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hO.inter hO₁_open) (j x) hjx_mem
  let B : Set ℂ := ball (j x) r ∩ halfPlane
  let W : Set S := (U ∩ A) ∩ j ⁻¹' ball (j x) r
  have hB_sub : B ⊆ O ∩ halfPlane := fun z hz => ⟨(hball hz.1).1, hz.2⟩
  have hW_open : IsOpen W :=
    (hj.mono inter_subset_left).isOpen_inter_preimage hUA_open isOpen_ball
  have hxW : x ∈ W := ⟨⟨hxU, hxA⟩, mem_ball_self hr⟩
  have hWA : W ⊆ A := fun _ hy => hy.1.2
  have hjW : MapsTo j W B := fun y hy => ⟨hy.2, (hjU hy.1.1).2⟩
  have hkB : MapsTo k B W := fun z hz => by
    have hz_pre : z ∈ k ⁻¹' (U ∩ A) ∩ (O ∩ halfPlane) := by
      rw [hO₁_eq]
      exact ⟨(hball hz.1).2, (hball hz.1).1, hz.2⟩
    refine ⟨hz_pre.1, ?_⟩
    show j (k z) ∈ ball (j x) r
    rw [hjk (hB_sub hz)]
    exact hz.1
  have hkjW : LeftInvOn k j W := hkj.mono fun _ hy => hy.1.1
  have hB_conv : Convex ℝ B := (convex_ball (j x) r).inter convex_halfPlane
  have hB_pc : IsPathConnected B := hB_conv.isPathConnected ⟨j x, hjW hxW⟩
  have hkB_cont : ContinuousOn k B := hk.mono hB_sub
  have hjW_cont : ContinuousOn j W := hj.mono fun _ hy => hy.1.1
  have hW_eq : k '' B = W := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hkB hz
    · intro hy
      exact ⟨j y, hjW hy, hkjW hy⟩
  have hW_arc : IsArcConnected W := by
    rw [← hW_eq]
    exact isArcConnected_of_isPathConnected (hB_pc.image' hkB_cont)
  have hW_flat : IsFlat W := by
    intro φ hφW
    let L : Circle × unitInterval → ℂ :=
      fun p => (1 - (p.2 : ℝ)) • j (φ p.1) + (p.2 : ℝ) • j x
    have hL_cont : Continuous L := by
      have hjφ : Continuous (j ∘ φ) :=
        hjW_cont.comp_continuous φ.continuous fun z => hφW (mem_range_self z)
      refine Continuous.add ?_ ?_
      · exact (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
          (hjφ.comp continuous_fst)
      · exact (continuous_subtype_val.comp continuous_snd).smul continuous_const
    have hL_mem : ∀ p, L p ∈ B := fun p =>
      hB_conv (hjW (hφW (mem_range_self p.1))) (hjW hxW)
        (sub_nonneg.mpr p.2.2.2) p.2.2.1 (sub_add_cancel 1 (p.2 : ℝ))
    have hΨ_cont : Continuous (k ∘ L) := hkB_cont.comp_continuous hL_cont hL_mem
    refine ⟨x, mem_univ x, ⟨k ∘ L, hΨ_cont⟩, fun _ => mem_univ _, fun z => ?_, fun z => ?_⟩
    · show k ((1 - (0 : ℝ)) • j (φ z) + (0 : ℝ) • j x) = φ z
      rw [sub_zero, one_smul, zero_smul, add_zero]
      exact hkjW (hφW (mem_range_self z))
    · show k ((1 - (1 : ℝ)) • j (φ z) + (1 : ℝ) • j x) = x
      rw [sub_self, zero_smul, one_smul, zero_add]
      exact hkjW hxW
  refine ⟨W, hWA, hxW, hW_open, hW_arc, hW_flat, ?_⟩
  intro γ₀ γ₁ hγ₀ hγ₁ h0 h1
  let L : unitInterval × unitInterval → ℂ :=
    fun p => (1 - (p.2 : ℝ)) • j (γ₀ p.1) + (p.2 : ℝ) • j (γ₁ p.1)
  have hjγ₀ : Continuous (j ∘ γ₀) :=
    hjW_cont.comp_continuous γ₀.continuous fun t => hγ₀ (mem_range_self t)
  have hjγ₁ : Continuous (j ∘ γ₁) :=
    hjW_cont.comp_continuous γ₁.continuous fun t => hγ₁ (mem_range_self t)
  have hL_cont : Continuous L := by
    refine Continuous.add ?_ ?_
    · exact (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
        (hjγ₀.comp continuous_fst)
    · exact (continuous_subtype_val.comp continuous_snd).smul (hjγ₁.comp continuous_fst)
  have hL_mem : ∀ p, L p ∈ B := fun p =>
    hB_conv (hjW (hγ₀ (mem_range_self p.1))) (hjW (hγ₁ (mem_range_self p.1)))
      (sub_nonneg.mpr p.2.2.2) p.2.2.1 (sub_add_cancel 1 (p.2 : ℝ))
  have hH_cont : Continuous (k ∘ L) := hkB_cont.comp_continuous hL_cont hL_mem
  refine ⟨⟨k ∘ L, hH_cont⟩, fun p => hkB (hL_mem p), fun t => ?_, fun t => ?_, fun s => ?_, fun s => ?_⟩
  · show k ((1 - (0 : ℝ)) • j (γ₀ t) + (0 : ℝ) • j (γ₁ t)) = γ₀ t
    rw [sub_zero, one_smul, zero_smul, add_zero]
    exact hkjW (hγ₀ (mem_range_self t))
  · show k ((1 - (1 : ℝ)) • j (γ₀ t) + (1 : ℝ) • j (γ₁ t)) = γ₁ t
    rw [sub_self, zero_smul, one_smul, zero_add]
    exact hkjW (hγ₁ (mem_range_self t))
  · show k ((1 - (s : ℝ)) • j (γ₀ 0) + (s : ℝ) • j (γ₁ 0)) = γ₀ 0
    rw [← h0, ← add_smul, sub_add_cancel, one_smul]
    exact hkjW (hγ₀ (mem_range_self 0))
  · show k ((1 - (s : ℝ)) • j (γ₀ 1) + (s : ℝ) • j (γ₁ 1)) = γ₀ 1
    rw [← h1, ← add_smul, sub_add_cancel, one_smul]
    exact hkjW (hγ₀ (mem_range_self 1))
theorem exists_chart_ball_interp (hS : IsSurface S) (x : S) {A : Set S}
    (hA : IsOpen A) (hxA : x ∈ A) :
    ∃ (W : Set S) (pt : S → S → unitInterval → S),
      W ⊆ A ∧ x ∈ W ∧ IsOpen W ∧ IsArcConnected W ∧ IsFlat W ∧
      (∀ y₁ ∈ W, ∀ y₂ ∈ W, ∀ s, pt y₁ y₂ s ∈ W) ∧
      (∀ y₁ ∈ W, ∀ y₂ ∈ W, pt y₁ y₂ 0 = y₁) ∧
      (∀ y₁ ∈ W, ∀ y₂ ∈ W, pt y₁ y₂ 1 = y₂) ∧
      (∀ y ∈ W, ∀ s, pt y y s = y) ∧
      (∀ γ₀ γ₁ : C(unitInterval, S), range γ₀ ⊆ W → range γ₁ ⊆ W →
        Continuous (fun p : unitInterval × unitInterval => pt (γ₀ p.1) (γ₁ p.1) p.2)) := by
  have : T2Space S := hS.2.1
  obtain ⟨U, O, j, k, hU, hO, hxU, hj, hk, hjU, _, hkj, hjk⟩ := (hS.2.2 x).exists_chart
  have hUA_open : IsOpen (U ∩ A) := hU.inter hA
  obtain ⟨O₁, hO₁_open, hO₁_eq⟩ := continuousOn_iff'.mp hk (U ∩ A) hUA_open
  have hjx_mem : j x ∈ O ∩ O₁ := by
    refine ⟨(hjU hxU).1, ?_⟩
    have hmem : j x ∈ k ⁻¹' (U ∩ A) ∩ (O ∩ halfPlane) := by
      refine ⟨?_, hjU hxU⟩
      show k (j x) ∈ U ∩ A
      rw [hkj hxU]
      exact ⟨hxU, hxA⟩
    rw [hO₁_eq] at hmem
    exact hmem.1
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hO.inter hO₁_open) (j x) hjx_mem
  let B : Set ℂ := ball (j x) r ∩ halfPlane
  let W : Set S := (U ∩ A) ∩ j ⁻¹' ball (j x) r
  have hB_sub : B ⊆ O ∩ halfPlane := fun z hz => ⟨(hball hz.1).1, hz.2⟩
  have hW_open : IsOpen W :=
    (hj.mono inter_subset_left).isOpen_inter_preimage hUA_open isOpen_ball
  have hxW : x ∈ W := ⟨⟨hxU, hxA⟩, mem_ball_self hr⟩
  have hWA : W ⊆ A := fun _ hy => hy.1.2
  have hjW : MapsTo j W B := fun y hy => ⟨hy.2, (hjU hy.1.1).2⟩
  have hkB : MapsTo k B W := fun z hz => by
    have hz_pre : z ∈ k ⁻¹' (U ∩ A) ∩ (O ∩ halfPlane) := by
      rw [hO₁_eq]
      exact ⟨(hball hz.1).2, (hball hz.1).1, hz.2⟩
    refine ⟨hz_pre.1, ?_⟩
    show j (k z) ∈ ball (j x) r
    rw [hjk (hB_sub hz)]
    exact hz.1
  have hkjW : LeftInvOn k j W := hkj.mono fun _ hy => hy.1.1
  have hB_conv : Convex ℝ B := (convex_ball (j x) r).inter convex_halfPlane
  have hB_pc : IsPathConnected B := hB_conv.isPathConnected ⟨j x, hjW hxW⟩
  have hkB_cont : ContinuousOn k B := hk.mono hB_sub
  have hjW_cont : ContinuousOn j W := hj.mono fun _ hy => hy.1.1
  have hW_eq : k '' B = W := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hkB hz
    · intro hy
      exact ⟨j y, hjW hy, hkjW hy⟩
  have hW_arc : IsArcConnected W := by
    rw [← hW_eq]
    exact isArcConnected_of_isPathConnected (hB_pc.image' hkB_cont)
  have hW_flat : IsFlat W := by
    intro φ hφW
    let L : Circle × unitInterval → ℂ :=
      fun p => (1 - (p.2 : ℝ)) • j (φ p.1) + (p.2 : ℝ) • j x
    have hL_cont : Continuous L := by
      have hjφ : Continuous (j ∘ φ) :=
        hjW_cont.comp_continuous φ.continuous fun z => hφW (mem_range_self z)
      refine Continuous.add ?_ ?_
      · exact (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
          (hjφ.comp continuous_fst)
      · exact (continuous_subtype_val.comp continuous_snd).smul continuous_const
    have hL_mem : ∀ p, L p ∈ B := fun p =>
      hB_conv (hjW (hφW (mem_range_self p.1))) (hjW hxW)
        (sub_nonneg.mpr p.2.2.2) p.2.2.1 (sub_add_cancel 1 (p.2 : ℝ))
    have hΨ_cont : Continuous (k ∘ L) := hkB_cont.comp_continuous hL_cont hL_mem
    refine ⟨x, mem_univ x, ⟨k ∘ L, hΨ_cont⟩, fun _ => mem_univ _, fun z => ?_, fun z => ?_⟩
    · show k ((1 - (0 : ℝ)) • j (φ z) + (0 : ℝ) • j x) = φ z
      rw [sub_zero, one_smul, zero_smul, add_zero]
      exact hkjW (hφW (mem_range_self z))
    · show k ((1 - (1 : ℝ)) • j (φ z) + (1 : ℝ) • j x) = x
      rw [sub_self, zero_smul, one_smul, zero_add]
      exact hkjW hxW
  let pt : S → S → unitInterval → S :=
    fun y₁ y₂ s => k ((1 - (s : ℝ)) • j y₁ + (s : ℝ) • j y₂)
  refine ⟨W, pt, hWA, hxW, hW_open, hW_arc, hW_flat, ?_, ?_, ?_, ?_, ?_⟩
  · intro y₁ hy₁ y₂ hy₂ s
    exact hkB (hB_conv (hjW hy₁) (hjW hy₂) (sub_nonneg.mpr s.2.2) s.2.1 (sub_add_cancel 1 (s : ℝ)))
  · intro y₁ hy₁ _ _
    show k ((1 - (0 : ℝ)) • j y₁ + (0 : ℝ) • j _) = y₁
    rw [sub_zero, one_smul, zero_smul, add_zero]
    exact hkjW hy₁
  · intro _ _ y₂ hy₂
    show k ((1 - (1 : ℝ)) • j _ + (1 : ℝ) • j y₂) = y₂
    rw [sub_self, zero_smul, one_smul, zero_add]
    exact hkjW hy₂
  · intro y hy s
    show k ((1 - (s : ℝ)) • j y + (s : ℝ) • j y) = y
    rw [← add_smul, sub_add_cancel, one_smul]
    exact hkjW hy
  · intro γ₀ γ₁ hγ₀ hγ₁
    let L : unitInterval × unitInterval → ℂ :=
      fun p => (1 - (p.2 : ℝ)) • j (γ₀ p.1) + (p.2 : ℝ) • j (γ₁ p.1)
    have hjγ₀ : Continuous (j ∘ γ₀) :=
      hjW_cont.comp_continuous γ₀.continuous fun t => hγ₀ (mem_range_self t)
    have hjγ₁ : Continuous (j ∘ γ₁) :=
      hjW_cont.comp_continuous γ₁.continuous fun t => hγ₁ (mem_range_self t)
    have hL_cont : Continuous L := by
      refine Continuous.add ?_ ?_
      · exact (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
          (hjγ₀.comp continuous_fst)
      · exact (continuous_subtype_val.comp continuous_snd).smul (hjγ₁.comp continuous_fst)
    have hL_mem : ∀ p, L p ∈ B := fun p =>
      hB_conv (hjW (hγ₀ (mem_range_self p.1))) (hjW (hγ₁ (mem_range_self p.1)))
        (sub_nonneg.mpr p.2.2.2) p.2.2.1 (sub_add_cancel 1 (p.2 : ℝ))
    exact hkB_cont.comp_continuous hL_cont hL_mem
def finNext {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩
def finPrev {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.1 + (n - 1)) % n, Nat.mod_lt _ hn⟩
theorem finNext_finPrev {n : ℕ} (hn : 0 < n) (i : Fin n) :
    finNext hn (finPrev hn i) = i := by
  ext
  simp only [finNext, finPrev]
  rw [Nat.mod_add_mod, show i.1 + (n - 1) + 1 = i.1 + n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
theorem finPrev_finNext {n : ℕ} (hn : 0 < n) (i : Fin n) :
    finPrev hn (finNext hn i) = i := by
  ext
  simp only [finNext, finPrev]
  rw [Nat.mod_add_mod, show i.1 + 1 + (n - 1) = i.1 + n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
def intModFin {n : ℕ} (hn : 0 < n) (k : ℤ) : Fin n :=
  ⟨(k % (n : ℤ)).toNat, by
    have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
    have hnn : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k hnZ.ne'
    have hlt : k % (n : ℤ) < n := Int.emod_lt_of_pos k hnZ
    omega⟩
theorem intModFin_nat {n : ℕ} (hn : 0 < n) (i : Fin n) :
    intModFin hn (i.1 : ℤ) = i := by
  ext
  simp only [intModFin]
  have hi : (i.1 : ℤ) % (n : ℤ) = i.1 := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast i.2)
  rw [hi, Int.toNat_natCast]
theorem intModFin_add_nat {n : ℕ} (hn : 0 < n) (k : ℤ) :
    intModFin hn (k + (n : ℤ)) = intModFin hn k := by
  ext
  simp only [intModFin, Int.add_emod_right]
theorem intModFin_add_one {n : ℕ} (hn : 0 < n) (k : ℤ) :
    intModFin hn (k + 1) = finNext hn (intModFin hn k) := by
  ext
  simp only [intModFin, finNext]
  have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
  have hnn : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k hnZ.ne'
  have hlt : k % (n : ℤ) < n := Int.emod_lt_of_pos k hnZ
  have h1 : (k + 1) % (n : ℤ) = (k % (n : ℤ) + 1) % (n : ℤ) := by
    rw [Int.add_emod (k % (n : ℤ)) 1, Int.emod_emod, ← Int.add_emod]
  rw [h1]
  by_cases hlast : k % (n : ℤ) + 1 = (n : ℤ)
  · rw [hlast, Int.emod_self]
    have h2 : (k % (n : ℤ)).toNat + 1 = n := by omega
    rw [h2, Nat.mod_self]
    rfl
  · have hlt' : k % (n : ℤ) + 1 < (n : ℤ) := by omega
    rw [Int.emod_eq_of_lt (by omega) hlt']
    have h2 : ((k % (n : ℤ)).toNat + 1) % n = (k % (n : ℤ)).toNat + 1 :=
      Nat.mod_eq_of_lt (by omega)
    rw [h2]
    omega
noncomputable def unitFract (x : ℝ) : unitInterval :=
  ⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
theorem unitFract_intCast (k : ℤ) : unitFract (k : ℝ) = 0 := by
  ext
  exact Int.fract_intCast k
noncomputable def chainFun {P : Type} [TopologicalSpace P] {n : ℕ} (hn : 0 < n)
    (γ : Fin n → C(unitInterval × P, S)) (p : ℝ × P) : S :=
  γ (intModFin hn ⌊p.1⌋) (unitFract p.1, p.2)
theorem chainFun_add_nat {P : Type} [TopologicalSpace P] {n : ℕ} (hn : 0 < n)
    (γ : Fin n → C(unitInterval × P, S)) (x : ℝ) (p : P) :
    chainFun hn γ (x + (n : ℝ), p) = chainFun hn γ (x, p) := by
  dsimp [chainFun]
  have hfl : ⌊x + (n : ℤ)⌋ = ⌊x⌋ + (n : ℤ) := Int.floor_add_intCast x n
  have hfr : Int.fract (x + (n : ℤ)) = Int.fract x := Int.fract_add_intCast x n
  have hcast : (x + (n : ℝ)) = x + ((n : ℤ) : ℝ) := by push_cast; rfl
  rw [hcast, hfl, intModFin_add_nat]
  congr 2
  ext
  exact hfr
theorem chainFun_int_add {P : Type} [TopologicalSpace P] {n : ℕ} (hn : 0 < n)
    (γ : Fin n → C(unitInterval × P, S))
    (hmatch : ∀ (i : Fin n) (p : P), γ i (1, p) = γ (finNext hn i) (0, p))
    (k : ℤ) (t : unitInterval) (p : P) :
    chainFun hn γ ((k : ℝ) + (t : ℝ), p) = γ (intModFin hn k) (t, p) := by
  by_cases ht1 : (t : ℝ) = 1
  · have ht_eq : t = 1 := Subtype.ext ht1
    have hsum : (k : ℝ) + (t : ℝ) = ((k + 1 : ℤ) : ℝ) := by
      rw [ht1]
      push_cast
      ring
    dsimp [chainFun]
    rw [hsum, Int.floor_intCast, unitFract_intCast, intModFin_add_one hn k, ht_eq, hmatch]
  · have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht1
    dsimp [chainFun]
    have hfl : ⌊(k : ℝ) + (t : ℝ)⌋ = k := by
      rw [add_comm, Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr ⟨t.2.1, ht_lt⟩, zero_add]
    have hfr : unitFract ((k : ℝ) + (t : ℝ)) = t := by
      ext
      show Int.fract ((k : ℝ) + (t : ℝ)) = (t : ℝ)
      rw [Int.fract, hfl, add_sub_cancel_left]
    rw [hfl, hfr]
theorem continuous_chainFun {P : Type} [TopologicalSpace P] {n : ℕ} (hn : 0 < n)
    (γ : Fin n → C(unitInterval × P, S))
    (hmatch : ∀ (i : Fin n) (p : P), γ i (1, p) = γ (finNext hn i) (0, p)) :
    Continuous (chainFun hn γ) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, p₀⟩
  let k : ℤ := ⌊x₀⌋
  let f₁ : ℝ × P → S := fun q =>
    γ (intModFin hn (k - 1)) (projIcc 0 1 zero_le_one (q.1 - ((k : ℝ) - 1)), q.2)
  let f₂ : ℝ × P → S := fun q =>
    γ (intModFin hn k) (projIcc 0 1 zero_le_one (q.1 - (k : ℝ)), q.2)
  have hf₁ : Continuous f₁ :=
    (γ _).continuous.comp
      ((continuous_projIcc.comp (continuous_fst.sub continuous_const)).prodMk continuous_snd)
  have hf₂ : Continuous f₂ :=
    (γ _).continuous.comp
      ((continuous_projIcc.comp (continuous_fst.sub continuous_const)).prodMk continuous_snd)
  let g : ℝ × P → S := fun q => if q.1 ≤ (k : ℝ) then f₁ q else f₂ q
  have hg : Continuous g := by
    refine Continuous.if_le hf₁ hf₂ continuous_fst continuous_const ?_
    intro q hq
    have h1 : projIcc 0 1 zero_le_one (q.1 - ((k : ℝ) - 1)) = 1 := by
      rw [hq, sub_sub_cancel]
      ext
      simp
    have h0 : projIcc 0 1 zero_le_one (q.1 - (k : ℝ)) = 0 := by
      rw [hq, sub_self]
      ext
      simp
    show γ (intModFin hn (k - 1)) (projIcc 0 1 zero_le_one (q.1 - ((k : ℝ) - 1)), q.2) =
      γ (intModFin hn k) (projIcc 0 1 zero_le_one (q.1 - (k : ℝ)), q.2)
    rw [h1, h0, hmatch, ← intModFin_add_one, sub_add_cancel]
  refine hg.continuousAt.congr_of_eventuallyEq ?_
  have hmem : (x₀, p₀) ∈ Ioo ((k : ℝ) - 1) ((k : ℝ) + 1) ×ˢ (univ : Set P) := by
    refine ⟨⟨?_, Int.lt_floor_add_one x₀⟩, mem_univ p₀⟩
    linarith [Int.floor_le x₀]
  filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds hmem] with q hq
  rcases hq with ⟨⟨hq1, hq2⟩, _⟩
  dsimp [g]
  split_ifs with hle
  · let t : unitInterval := ⟨q.1 - ((k : ℝ) - 1), by linarith, by linarith⟩
    have hq_eq : q.1 = ((k - 1 : ℤ) : ℝ) + (t : ℝ) := by
      simp only [t]
      push_cast
      ring
    have hp_eq : projIcc 0 1 zero_le_one (q.1 - ((k : ℝ) - 1)) = t :=
      projIcc_of_mem zero_le_one t.2
    have hc := chainFun_int_add hn γ hmatch (k - 1) t q.2
    rw [← hq_eq] at hc
    exact hc.trans (by dsimp [f₁]; rw [hp_eq])
  · have hlt : (k : ℝ) < q.1 := not_le.mp hle
    let t : unitInterval := ⟨q.1 - (k : ℝ), by linarith, by linarith⟩
    have hq_eq : q.1 = (k : ℝ) + (t : ℝ) := by
      simp only [t]
      ring
    have hp_eq : projIcc 0 1 zero_le_one (q.1 - (k : ℝ)) = t :=
      projIcc_of_mem zero_le_one t.2
    have hc := chainFun_int_add hn γ hmatch k t q.2
    rw [← hq_eq] at hc
    exact hc.trans (by dsimp [f₂]; rw [hp_eq])
noncomputable def concatLoopParam {P : Type} [TopologicalSpace P] {n : ℕ} (hn : 0 < n)
    (γ : Fin n → C(unitInterval × P, S))
    (hmatch : ∀ (i : Fin n) (p : P), γ i (1, p) = γ (finNext hn i) (0, p)) :
    C(Circle × P, S) := by
  let F : ℝ × P → S := fun q => chainFun hn γ (q.1 * (n : ℝ) / (2 * Real.pi), q.2)
  have hF_cont : Continuous F :=
    (continuous_chainFun hn γ hmatch).comp
      (((continuous_fst.mul continuous_const).div_const (2 * Real.pi)).prodMk continuous_snd)
  have hsurj : Function.Surjective Circle.exp := fun w => ⟨Complex.arg w, Circle.exp_arg w⟩
  let G : Circle × P → S := fun q => F (Function.surjInv hsurj q.1, q.2)
  have hG_exp : ∀ (x : ℝ) (p : P), G (Circle.exp x, p) = F (x, p) := by
    intro x p
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (Function.surjInv_eq hsurj (Circle.exp x))
    dsimp [G, F]
    have h1 : Function.surjInv hsurj (Circle.exp x) * (n : ℝ) / (2 * Real.pi) =
        x * (n : ℝ) / (2 * Real.pi) + (m : ℝ) * (n : ℝ) := by
      rw [hm]
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      field_simp
    rw [h1]
    have hper : Function.Periodic (fun y => chainFun hn γ (y, p)) (n : ℝ) :=
      fun y => chainFun_add_nat hn γ y p
    exact hper.int_mul m (x * (n : ℝ) / (2 * Real.pi))
  have hq : IsQuotientMap (Prod.map Circle.exp (@id P)) :=
    (isLocalHomeomorph_circleExp.isOpenMap.prodMap IsOpenMap.id).isQuotientMap
      (Circle.exp.continuous.prodMap continuous_id) (hsurj.prodMap surjective_id)
  have hG_cont : Continuous G := by
    rw [hq.continuous_iff]
    have : G ∘ Prod.map Circle.exp (@id P) = F := by
      ext ⟨x, p⟩
      exact hG_exp x p
    rw [this]
    exact hF_cont
  exact ⟨G, hG_cont⟩
theorem concatLoopParam_exp {P : Type} [TopologicalSpace P] {n : ℕ} (hn : 0 < n)
    (γ : Fin n → C(unitInterval × P, S))
    (hmatch : ∀ (i : Fin n) (p : P), γ i (1, p) = γ (finNext hn i) (0, p))
    (x : ℝ) (p : P) :
    concatLoopParam hn γ hmatch (Circle.exp (2 * Real.pi * x / (n : ℝ)), p) =
      chainFun hn γ (x, p) := by
  have hsurj : Function.Surjective Circle.exp := fun w => ⟨Complex.arg w, Circle.exp_arg w⟩
  let t : ℝ := 2 * Real.pi * x / (n : ℝ)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (Function.surjInv_eq hsurj (Circle.exp t))
  show chainFun hn γ (Function.surjInv hsurj (Circle.exp t) * (n : ℝ) / (2 * Real.pi), p) =
    chainFun hn γ (x, p)
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : Function.surjInv hsurj (Circle.exp t) * (n : ℝ) / (2 * Real.pi) =
      x + (m : ℝ) * (n : ℝ) := by
    rw [hm]
    dsimp [t]
    field_simp
  rw [h1]
  have hper : Function.Periodic (fun y => chainFun hn γ (y, p)) (n : ℝ) :=
    fun y => chainFun_add_nat hn γ y p
  exact hper.int_mul m x
noncomputable def concatLoop {n : ℕ} (hn : 0 < n) (γ : Fin n → C(unitInterval, S))
    (hmatch : ∀ i : Fin n, γ i 1 = γ (finNext hn i) 0) : C(Circle, S) :=
  (concatLoopParam (P := Unit) hn (fun i => (γ i).comp ⟨Prod.fst, continuous_fst⟩)
    (fun i _ => hmatch i)).comp ⟨fun z => (z, ()), continuous_id.prodMk continuous_const⟩
theorem concatLoop_exp_piece {n : ℕ} (hn : 0 < n) (γ : Fin n → C(unitInterval, S))
    (hmatch : ∀ i : Fin n, γ i 1 = γ (finNext hn i) 0) (i : Fin n) (t : unitInterval) :
    concatLoop hn γ hmatch (Circle.exp (2 * Real.pi * ((i.1 : ℝ) + (t : ℝ)) / (n : ℝ))) =
      γ i t := by
  dsimp [concatLoop]
  have h := concatLoopParam_exp (P := Unit) hn (fun j => (γ j).comp ⟨Prod.fst, continuous_fst⟩)
    (fun j _ => hmatch j) ((i.1 : ℝ) + (t : ℝ)) ()
  rw [h]
  have h2 := chainFun_int_add (P := Unit) hn (fun j => (γ j).comp ⟨Prod.fst, continuous_fst⟩)
    (fun j _ => hmatch j) (i.1 : ℤ) t ()
  simp only [Int.cast_natCast, intModFin_nat hn i] at h2
  exact h2
theorem range_concatLoop {n : ℕ} (hn : 0 < n) (γ : Fin n → C(unitInterval, S))
    (hmatch : ∀ i : Fin n, γ i 1 = γ (finNext hn i) 0) :
    range (concatLoop hn γ hmatch) = ⋃ i : Fin n, range (γ i) := by
  ext y
  constructor
  · rintro ⟨w, rfl⟩
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    let x : ℝ := toIcoMod h2pi 0 (Complex.arg w) * (n : ℝ) / (2 * Real.pi)
    have hexp : Circle.exp (2 * Real.pi * x / (n : ℝ)) = w := by
      have h1 : 2 * Real.pi * x / (n : ℝ) = toIcoMod h2pi 0 (Complex.arg w) := by
        dsimp [x]
        field_simp
      rw [h1]
      have h2 : toIcoMod h2pi 0 (Complex.arg w) =
          Complex.arg w - toIcoDiv h2pi 0 (Complex.arg w) • (2 * Real.pi) := rfl
      have h3 : Circle.exp (toIcoMod h2pi 0 (Complex.arg w)) = Circle.exp (Complex.arg w) := by
        rw [h2, zsmul_eq_mul]
        exact Circle.exp_eq_exp.mpr ⟨-toIcoDiv h2pi 0 (Complex.arg w), by push_cast; ring⟩
      exact h3.trans (Circle.exp_arg w)
    rw [← hexp]
    dsimp [concatLoop]
    rw [concatLoopParam_exp]
    dsimp [chainFun]
    exact mem_iUnion.mpr ⟨intModFin hn ⌊x⌋, unitFract x, rfl⟩
  · rintro ⟨_, ⟨i, rfl⟩, t, rfl⟩
    exact ⟨Circle.exp (2 * Real.pi * ((i.1 : ℝ) + (t : ℝ)) / (n : ℝ)),
      concatLoop_exp_piece hn γ hmatch i t⟩
theorem concatLoop_homotopic {Z : Set S} {n : ℕ} (hn : 0 < n)
    (γ₀ γ₁ : Fin n → C(unitInterval, S))
    (hmatch₀ : ∀ i : Fin n, γ₀ i 1 = γ₀ (finNext hn i) 0)
    (hmatch₁ : ∀ i : Fin n, γ₁ i 1 = γ₁ (finNext hn i) 0)
    (H : Fin n → C(unitInterval × unitInterval, S))
    (hHZ : ∀ i p, H i p ∈ Z)
    (hH0 : ∀ i t, H i (t, 0) = γ₀ i t)
    (hH1 : ∀ i t, H i (t, 1) = γ₁ i t)
    (hHmatch : ∀ i s, H i (1, s) = H (finNext hn i) (0, s)) :
    ClosedCurvesHomotopicIn Z (concatLoop hn γ₀ hmatch₀) (concatLoop hn γ₁ hmatch₁) := by
  let Ψ := concatLoopParam hn H hHmatch
  refine ⟨Ψ, ?_, fun w => ?_, fun w => ?_⟩
  · rintro ⟨w, s⟩
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    let x : ℝ := Complex.arg w * (n : ℝ) / (2 * Real.pi)
    have hexp : Circle.exp (2 * Real.pi * x / (n : ℝ)) = w := by
      have h1 : 2 * Real.pi * x / (n : ℝ) = Complex.arg w := by
        dsimp [x]
        have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        field_simp
      rw [h1, Circle.exp_arg]
    show Ψ (w, s) ∈ Z
    rw [← hexp, concatLoopParam_exp]
    exact hHZ _ _
  · let x : ℝ := Complex.arg w * (n : ℝ) / (2 * Real.pi)
    have hexp : Circle.exp (2 * Real.pi * x / (n : ℝ)) = w := by
      have h1 : 2 * Real.pi * x / (n : ℝ) = Complex.arg w := by
        dsimp [x]
        have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        field_simp
      rw [h1, Circle.exp_arg]
    show Ψ (w, 0) = concatLoop hn γ₀ hmatch₀ w
    rw [← hexp]
    dsimp [Ψ, concatLoop]
    rw [concatLoopParam_exp, concatLoopParam_exp]
    dsimp [chainFun]
    exact hH0 _ _
  · let x : ℝ := Complex.arg w * (n : ℝ) / (2 * Real.pi)
    have hexp : Circle.exp (2 * Real.pi * x / (n : ℝ)) = w := by
      have h1 : 2 * Real.pi * x / (n : ℝ) = Complex.arg w := by
        dsimp [x]
        have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        field_simp
      rw [h1, Circle.exp_arg]
    show Ψ (w, 1) = concatLoop hn γ₁ hmatch₁ w
    rw [← hexp]
    dsimp [Ψ, concatLoop]
    rw [concatLoopParam_exp, concatLoopParam_exp]
    dsimp [chainFun]
    exact hH1 _ _
noncomputable def curvePiece {n : ℕ} (_hn : 0 < n) (φ : C(Circle, S)) (i : Fin n) :
    C(unitInterval, S) :=
  ⟨fun t => φ (Circle.exp (2 * Real.pi * ((i.1 : ℝ) + (t : ℝ)) / (n : ℝ))), by fun_prop⟩
theorem curvePiece_match {n : ℕ} (hn : 0 < n) (φ : C(Circle, S)) (i : Fin n) :
    curvePiece hn φ i 1 = curvePiece hn φ (finNext hn i) 0 := by
  dsimp [curvePiece, finNext]
  by_cases hlast : i.1 + 1 = n
  · have hmod : (i.1 + 1) % n = 0 := by rw [hlast, Nat.mod_self]
    rw [hmod]
    simp only [add_zero, Nat.cast_zero, mul_zero, zero_div, Circle.exp_zero]
    have h1 : (i.1 : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hlast
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [h1, mul_div_cancel_right₀ _ hn', Circle.exp_two_pi]
  · have hlt : i.1 + 1 < n := lt_of_le_of_ne (Nat.succ_le_of_lt i.2) hlast
    rw [Nat.mod_eq_of_lt hlt]
    simp only [add_zero, Nat.cast_add, Nat.cast_one]
theorem concatLoop_curvePiece {n : ℕ} (hn : 0 < n) (φ : C(Circle, S)) :
    concatLoop hn (curvePiece hn φ) (curvePiece_match hn φ) = φ := by
  ext w
  let x : ℝ := Complex.arg w * (n : ℝ) / (2 * Real.pi)
  have hexp : Circle.exp (2 * Real.pi * x / (n : ℝ)) = w := by
    have h1 : 2 * Real.pi * x / (n : ℝ) = Complex.arg w := by
      dsimp [x]
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
    rw [h1, Circle.exp_arg]
  rw [← hexp]
  dsimp [concatLoop]
  rw [concatLoopParam_exp]
  dsimp [chainFun, curvePiece, unitFract]
  congr 1
  have hk : ((intModFin hn ⌊x⌋).1 : ℝ) = ((⌊x⌋ % (n : ℤ) : ℤ) : ℝ) := by
    dsimp [intModFin]
    have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
    have hnn : 0 ≤ ⌊x⌋ % (n : ℤ) := Int.emod_nonneg ⌊x⌋ hnZ.ne'
    exact_mod_cast Int.toNat_of_nonneg hnn
  rw [hk]
  have hdiv : (⌊x⌋ : ℝ) = (n : ℝ) * ((⌊x⌋ / (n : ℤ) : ℤ) : ℝ) + ((⌊x⌋ % (n : ℤ) : ℤ) : ℝ) := by
    have := (Int.mul_ediv_add_emod ⌊x⌋ (n : ℤ)).symm
    exact_mod_cast this
  have hx_eq : ((⌊x⌋ % (n : ℤ) : ℤ) : ℝ) + Int.fract x =
      x - (n : ℝ) * ((⌊x⌋ / (n : ℤ) : ℤ) : ℝ) := by
    have hfr := Int.self_sub_floor x
    linarith [hdiv, hfr]
  rw [hx_eq]
  apply Circle.exp_eq_exp.mpr
  refine ⟨-(⌊x⌋ / (n : ℤ)), ?_⟩
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  field_simp
  ring
theorem exists_subdivision_in_open_cover {ι : Type} {J : Set ι} {U : ι → Set S}
    (hU_open : ∀ i ∈ J, IsOpen (U i)) (φ : C(Circle, S))
    (hcov : range φ ⊆ ⋃ i ∈ J, U i) :
    ∃ (n : ℕ) (hn : 0 < n) (z : Fin n → ι),
      (∀ k : Fin n, z k ∈ J) ∧ ∀ k : Fin n, range (curvePiece hn φ k) ⊆ U (z k) := by
  let g : ℝ → S := fun θ => φ (Circle.exp θ)
  have hg : Continuous g := φ.continuous.comp Circle.exp.continuous
  let V : J → Set ℝ := fun j => g ⁻¹' U j.1
  have hV_open : ∀ j : J, IsOpen (V j) := fun j => (hU_open j.1 j.2).preimage hg
  have hIcc_cov : Icc (0 : ℝ) (2 * Real.pi) ⊆ ⋃ j : J, V j := fun θ _ => by
    obtain ⟨i, hi, hmem⟩ := mem_iUnion₂.mp (hcov (mem_range_self (Circle.exp θ)))
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hmem⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hV_open hIcc_cov
  obtain ⟨n, hn_gt⟩ := exists_nat_gt (2 * Real.pi / δ)
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hn_pos : (0 : ℝ) < n := lt_trans (div_pos h2pi hδ) hn_gt
  have hn : 0 < n := by exact_mod_cast hn_pos
  have hstep : 2 * Real.pi / (n : ℝ) < δ :=
    (div_lt_iff₀ hn_pos).mpr (by linarith [(div_lt_iff₀ hδ).mp hn_gt])
  have hex : ∀ k : Fin n, ∃ i ∈ J, range (curvePiece hn φ k) ⊆ U i := by
    intro k
    let a : ℝ := 2 * Real.pi * (k.1 : ℝ) / (n : ℝ)
    have ha_mem : a ∈ Icc (0 : ℝ) (2 * Real.pi) := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hn_pos]
      have : (k.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast k.2.le
      nlinarith
    obtain ⟨j, hball⟩ := hleb a ha_mem
    refine ⟨j.1, j.2, ?_⟩
    rintro _ ⟨t, rfl⟩
    let θ : ℝ := 2 * Real.pi * ((k.1 : ℝ) + (t : ℝ)) / (n : ℝ)
    have hθ_ball : θ ∈ ball a δ := by
      rw [mem_ball, Real.dist_eq]
      have hdiff : θ - a = (2 * Real.pi / (n : ℝ)) * (t : ℝ) := by
        dsimp [θ, a]
        ring
      have ht_nn : 0 ≤ (t : ℝ) := t.2.1
      rw [hdiff, abs_of_nonneg (by positivity)]
      have ht_le : (t : ℝ) ≤ 1 := t.2.2
      have hle : (2 * Real.pi / (n : ℝ)) * (t : ℝ) ≤ 2 * Real.pi / (n : ℝ) :=
        mul_le_of_le_one_right (by positivity) ht_le
      exact lt_of_le_of_lt hle hstep
    exact hball hθ_ball
  choose z hzJ hzU using hex
  exact ⟨n, hn, z, hzJ, hzU⟩
private theorem closedCurvesHomotopicIn_trans {Z : Set S} {φ₀ φ₁ φ₂ : C(Circle, S)}
    (h₁ : ClosedCurvesHomotopicIn Z φ₀ φ₁) (h₂ : ClosedCurvesHomotopicIn Z φ₁ φ₂) :
    ClosedCurvesHomotopicIn Z φ₀ φ₂ := by
  obtain ⟨ψ₁, hψ₁Z, hψ₁0, hψ₁1⟩ := h₁
  obtain ⟨ψ₂, hψ₂Z, hψ₂0, hψ₂1⟩ := h₂
  let t₁ : Circle × unitInterval → Circle × unitInterval :=
    fun p => (p.1, projIcc 0 1 zero_le_one (2 * (p.2 : ℝ)))
  let t₂ : Circle × unitInterval → Circle × unitInterval :=
    fun p => (p.1, projIcc 0 1 zero_le_one (2 * (p.2 : ℝ) - 1))
  have ht₁_cont : Continuous t₁ :=
    continuous_fst.prodMk (continuous_projIcc.comp (continuous_const.mul
      (continuous_subtype_val.comp continuous_snd)))
  have ht₂_cont : Continuous t₂ :=
    continuous_fst.prodMk (continuous_projIcc.comp
      ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const))
  let f₁ : Circle × unitInterval → S := ψ₁ ∘ t₁
  let f₂ : Circle × unitInterval → S := ψ₂ ∘ t₂
  have hf₁_cont : Continuous f₁ := ψ₁.continuous.comp ht₁_cont
  have hf₂_cont : Continuous f₂ := ψ₂.continuous.comp ht₂_cont
  let Ψ_fun : Circle × unitInterval → S :=
    fun p => if (p.2 : ℝ) ≤ 1 / 2 then f₁ p else f₂ p
  have hΨ_cont : Continuous Ψ_fun := by
    refine Continuous.if_le hf₁_cont hf₂_cont
      (continuous_subtype_val.comp continuous_snd) continuous_const ?_
    intro p hp
    have hp1 : projIcc 0 1 zero_le_one (2 * (p.2 : ℝ)) = 1 := by
      rw [hp]; ext; simp
    have hp0 : projIcc 0 1 zero_le_one (2 * (p.2 : ℝ) - 1) = 0 := by
      rw [hp]; ext; simp
    show ψ₁ (p.1, projIcc 0 1 zero_le_one (2 * (p.2 : ℝ))) =
      ψ₂ (p.1, projIcc 0 1 zero_le_one (2 * (p.2 : ℝ) - 1))
    rw [hp1, hp0, hψ₁1 p.1, hψ₂0 p.1]
  refine ⟨⟨Ψ_fun, hΨ_cont⟩, fun p => ?_, fun z => ?_, fun z => ?_⟩
  · dsimp [Ψ_fun]
    split_ifs
    · exact hψ₁Z (t₁ p)
    · exact hψ₂Z (t₂ p)
  · have hle : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
    have hp0 : projIcc 0 1 zero_le_one (2 * ((0 : unitInterval) : ℝ)) = 0 := by
      ext; change max (0 : ℝ) (min 1 (2 * 0)) = 0; norm_num
    show (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then f₁ (z, 0) else f₂ (z, 0)) = φ₀ z
    simp only [hle, ↓reduceIte]
    show ψ₁ (z, projIcc 0 1 zero_le_one (2 * ((0 : unitInterval) : ℝ))) = φ₀ z
    rw [hp0, hψ₁0 z]
  · have hnot : ¬ (((1 : unitInterval) : ℝ) ≤ 1 / 2) := by norm_num
    have hp1 : projIcc 0 1 zero_le_one (2 * ((1 : unitInterval) : ℝ) - 1) = 1 := by
      ext; change max (0 : ℝ) (min 1 (2 * 1 - 1)) = 1; norm_num
    show (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then f₁ (z, 1) else f₂ (z, 1)) = φ₂ z
    simp only [hnot, ↓reduceIte]
    show ψ₂ (z, projIcc 0 1 zero_le_one (2 * ((1 : unitInterval) : ℝ) - 1)) = φ₂ z
    rw [hp1, hψ₂1 z]
noncomputable def whiskerHomotopy (α₀ γ α₁ : C(unitInterval, S))
    (h0 : α₀ 1 = γ 0) (h1 : α₁ 1 = γ 1) : C(unitInterval × unitInterval, S) := by
  let f₁ : unitInterval × unitInterval → S := fun p =>
    α₀ (projIcc 0 1 zero_le_one (1 - (p.2 : ℝ) + (p.2 : ℝ) * (3 * (p.1 : ℝ))))
  let f₂ : unitInterval × unitInterval → S := fun p =>
    γ (projIcc 0 1 zero_le_one (3 * (p.1 : ℝ) - 1))
  let f₃ : unitInterval × unitInterval → S := fun p =>
    α₁ (projIcc 0 1 zero_le_one (1 - (p.2 : ℝ) * (3 * (p.1 : ℝ) - 2)))
  have hf₁ : Continuous f₁ := by fun_prop
  have hf₂ : Continuous f₂ := by fun_prop
  have hf₃ : Continuous f₃ := by fun_prop
  let f₁₂ : unitInterval × unitInterval → S :=
    fun p => if (p.1 : ℝ) ≤ 1 / 3 then f₁ p else f₂ p
  have hf₁₂ : Continuous f₁₂ := by
    refine Continuous.if_le hf₁ hf₂ (continuous_subtype_val.comp continuous_fst) continuous_const ?_
    intro p hp
    have hp1 : projIcc 0 1 zero_le_one (1 - (p.2 : ℝ) + (p.2 : ℝ) * (3 * (p.1 : ℝ))) = 1 := by
      rw [hp]; ext; change max (0 : ℝ) (min 1 (1 - (p.2 : ℝ) + (p.2 : ℝ) * (3 * (1 / 3)))) = 1
      have : 1 - (p.2 : ℝ) + (p.2 : ℝ) * (3 * (1 / 3)) = 1 := by ring
      rw [this]; norm_num
    have hp0 : projIcc 0 1 zero_le_one (3 * (p.1 : ℝ) - 1) = 0 := by
      rw [hp]; ext; simp
    show α₀ _ = γ _
    rw [hp1, hp0, h0]
  let F : unitInterval × unitInterval → S :=
    fun p => if (p.1 : ℝ) ≤ 2 / 3 then f₁₂ p else f₃ p
  have hF : Continuous F := by
    refine Continuous.if_le hf₁₂ hf₃ (continuous_subtype_val.comp continuous_fst) continuous_const ?_
    intro p hp
    have hnot : ¬ ((p.1 : ℝ) ≤ 1 / 3) := by linarith
    have hp1 : projIcc 0 1 zero_le_one (3 * (p.1 : ℝ) - 1) = 1 := by
      rw [hp]; ext; change max (0 : ℝ) (min 1 (3 * (2 / 3) - 1)) = 1; norm_num
    have hp1' : projIcc 0 1 zero_le_one (1 - (p.2 : ℝ) * (3 * (p.1 : ℝ) - 2)) = 1 := by
      rw [hp]; ext; change max (0 : ℝ) (min 1 (1 - (p.2 : ℝ) * (3 * (2 / 3) - 2))) = 1
      have : 1 - (p.2 : ℝ) * (3 * (2 / 3) - 2) = 1 := by ring
      rw [this]; norm_num
    dsimp [f₁₂]
    simp only [hnot, ↓reduceIte]
    show γ _ = α₁ _
    rw [hp1, hp1', h1]
  exact ⟨F, hF⟩
theorem whiskerHomotopy_mem {U₀ U₁ : Set S} (α₀ γ α₁ : C(unitInterval, S))
    (h0 : α₀ 1 = γ 0) (h1 : α₁ 1 = γ 1)
    (hα₀ : range α₀ ⊆ U₀) (hγ : range γ ⊆ U₁) (hα₁ : range α₁ ⊆ U₁)
    (p : unitInterval × unitInterval) :
    whiskerHomotopy α₀ γ α₁ h0 h1 p ∈ U₀ ∪ U₁ := by
  dsimp [whiskerHomotopy]
  split_ifs
  · exact Or.inl (hα₀ (mem_range_self _))
  · exact Or.inr (hγ (mem_range_self _))
  · exact Or.inr (hα₁ (mem_range_self _))
theorem whiskerHomotopy_left (α₀ γ α₁ : C(unitInterval, S))
    (h0 : α₀ 1 = γ 0) (h1 : α₁ 1 = γ 1) (s : unitInterval) :
    whiskerHomotopy α₀ γ α₁ h0 h1 (0, s) = α₀ (symm s) := by
  dsimp [whiskerHomotopy]
  split_ifs with h1 h2
  · congr 1
    have h_eq : 1 - (s : ℝ) + (s : ℝ) * (3 * (0 : ℝ)) = 1 - (s : ℝ) := by ring
    rw [h_eq]
    exact projIcc_of_mem zero_le_one (symm s).2
  · norm_num at h2
  · norm_num at h1
theorem whiskerHomotopy_right (α₀ γ α₁ : C(unitInterval, S))
    (h0 : α₀ 1 = γ 0) (h1 : α₁ 1 = γ 1) (s : unitInterval) :
    whiskerHomotopy α₀ γ α₁ h0 h1 (1, s) = α₁ (symm s) := by
  dsimp [whiskerHomotopy]
  split_ifs with h1 h2
  · norm_num at h1
  · norm_num at h1
  · congr 1
    have h_eq : 1 - (s : ℝ) * (3 * (1 : ℝ) - 2) = 1 - (s : ℝ) := by ring
    rw [h_eq]
    exact projIcc_of_mem zero_le_one (symm s).2
noncomputable def reparamHomotopy (α₀ γ α₁ : C(unitInterval, S))
    (_h0 : α₀ 1 = γ 0) (_h1 : α₁ 1 = γ 1) : C(unitInterval × unitInterval, S) := by
  let τ : unitInterval × unitInterval → unitInterval := fun p =>
    projIcc 0 1 zero_le_one ((1 - (p.2 : ℝ)) * (p.1 : ℝ) + (p.2 : ℝ) * (3 * (p.1 : ℝ) - 1))
  exact ⟨fun p => γ (τ p), by fun_prop⟩
theorem reparamHomotopy_zero (α₀ γ α₁ : C(unitInterval, S))
    (h0 : α₀ 1 = γ 0) (h1 : α₁ 1 = γ 1) (t : unitInterval) :
    reparamHomotopy α₀ γ α₁ h0 h1 (t, 0) = γ t := by
  dsimp [reparamHomotopy]
  congr 1
  have h_eq : (1 - (0 : ℝ)) * (t : ℝ) + (0 : ℝ) * (3 * (t : ℝ) - 1) = (t : ℝ) := by ring
  rw [h_eq]
  exact projIcc_of_mem zero_le_one t.2
theorem reparamHomotopy_one (α₀ γ α₁ : C(unitInterval, S))
    (h0 : α₀ 1 = γ 0) (h1 : α₁ 1 = γ 1) (t : unitInterval) :
    reparamHomotopy α₀ γ α₁ h0 h1 (t, 1) = whiskerHomotopy α₀ γ α₁ h0 h1 (t, 0) := by
  dsimp [reparamHomotopy, whiskerHomotopy]
  have h_lhs : (1 - (1 : ℝ)) * (t : ℝ) + (1 : ℝ) * (3 * (t : ℝ) - 1) = 3 * (t : ℝ) - 1 := by ring
  rw [h_lhs]
  split_ifs with h23 h13
  · have h_rhs : 1 - (0 : ℝ) + (0 : ℝ) * (3 * (t : ℝ)) = 1 := by ring
    rw [h_rhs]
    have hp1 : projIcc 0 1 zero_le_one (1 : ℝ) = 1 :=
      projIcc_of_mem zero_le_one (right_mem_Icc.mpr zero_le_one)
    have hp0 : projIcc 0 1 zero_le_one (3 * (t : ℝ) - 1) = 0 :=
      projIcc_of_le_left zero_le_one (by linarith)
    rw [hp1, hp0, h0]
  · rfl
  · have hgt : 2 / 3 < (t : ℝ) := not_le.mp h23
    have h_rhs : 1 - (0 : ℝ) * (3 * (t : ℝ) - 2) = 1 := by ring
    rw [h_rhs]
    have hp1 : projIcc 0 1 zero_le_one (1 : ℝ) = 1 :=
      projIcc_of_mem zero_le_one (right_mem_Icc.mpr zero_le_one)
    have hp1' : projIcc 0 1 zero_le_one (3 * (t : ℝ) - 1) = 1 :=
      projIcc_of_right_le zero_le_one (by linarith)
    rw [hp1, hp1', h1]
theorem reparamHomotopy_left (α₀ γ α₁ : C(unitInterval, S))
    (h0 : α₀ 1 = γ 0) (h1 : α₁ 1 = γ 1) (s : unitInterval) :
    reparamHomotopy α₀ γ α₁ h0 h1 (0, s) = γ 0 := by
  dsimp [reparamHomotopy]
  congr 1
  have hle : (1 - (s : ℝ)) * (0 : ℝ) + (s : ℝ) * (3 * (0 : ℝ) - 1) ≤ 0 := by
    linarith [s.2.1]
  exact projIcc_of_le_left zero_le_one hle
theorem reparamHomotopy_right (α₀ γ α₁ : C(unitInterval, S))
    (h0 : α₀ 1 = γ 0) (h1 : α₁ 1 = γ 1) (s : unitInterval) :
    reparamHomotopy α₀ γ α₁ h0 h1 (1, s) = γ 1 := by
  dsimp [reparamHomotopy]
  congr 1
  have hge : 1 ≤ (1 - (s : ℝ)) * (1 : ℝ) + (s : ℝ) * (3 * (1 : ℝ) - 1) := by
    linarith [s.2.1]
  exact projIcc_of_right_le zero_le_one hge
theorem flat_locallyArcConnected_open_superset (hS : IsSurface S) {Z : Set S}
    (hZ_flat : IsFlat Z) (hZ_lac : IsLocallyArcConnected Z) :
    ∃ Y : Set S, Z ⊆ Y ∧ IsOpen Y ∧ IsFlat Y ∧ IsLocallyArcConnected Y ∧
      (IsArcConnected Z → IsArcConnected Y) := by
  have : CompactSpace S := hS.1
  have : T2Space S := hS.2.1
  have : SecondCountableTopology S := secondCountable_of_manifold hS.2.2
  letI : MetricSpace S := TopologicalSpace.metrizableSpaceMetric S
  have hW_ex : ∀ z : S, ∃ W : Set S, z ∈ W ∧ IsOpen W ∧ IsArcConnected W ∧ IsFlat W ∧
      (∀ γ₀ γ₁ : C(unitInterval, S), range γ₀ ⊆ W → range γ₁ ⊆ W →
        γ₀ 0 = γ₁ 0 → γ₀ 1 = γ₁ 1 → PathsHomotopicRelIn W γ₀ γ₁) := by
    intro z
    obtain ⟨W, _, hzW, hW_open, hW_arc, hW_flat, hW_hom⟩ :=
      exists_chart_ball_subset hS z isOpen_univ (mem_univ z)
    exact ⟨W, hzW, hW_open, hW_arc, hW_flat, hW_hom⟩
  choose W hzW hW_open hW_arc hW_flat hW_hom using hW_ex
  have hΔ_ex : ∀ z : S, ∃ Δ : Set S, Δ ⊆ W z ∧ z ∈ Δ ∧ IsOpen Δ ∧
      (z ∈ Z → IsArcConnected (Z ∩ Δ)) := by
    intro z
    by_cases hz : z ∈ Z
    · obtain ⟨Δ, hΔW, hzΔ, hΔ_open, hZΔ_arc⟩ := hZ_lac z hz (W z) (hW_open z) (hzW z)
      exact ⟨Δ, hΔW, hzΔ, hΔ_open, fun _ => hZΔ_arc⟩
    · exact ⟨W z, Subset.rfl, hzW z, hW_open z, fun hz' => absurd hz' hz⟩
  choose Δ hΔW hzΔ hΔ_open hZΔ_arc using hΔ_ex
  have hε_ex : ∀ z : S, ∃ ε : ℝ, 0 < ε ∧ closedBall z ε ⊆ Δ z := by
    intro z
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hΔ_open z) z (hzΔ z)
    refine ⟨r / 2, half_pos hr, fun y hy => hball ?_⟩
    exact lt_of_le_of_lt (mem_closedBall.mp hy) (half_lt_self hr)
  choose ε hε_pos hε_ball using hε_ex
  have hU_ex : ∀ z : S, ∃ U : Set S, U ⊆ ball z (ε z / 3) ∧ z ∈ U ∧ IsOpen U ∧ IsArcConnected U := by
    intro z
    have hpos : 0 < ε z / 3 := by linarith [hε_pos z]
    obtain ⟨U, hU_sub, hzU, hU_open, hU_arc, _, _⟩ :=
      exists_chart_ball_subset hS z isOpen_ball (mem_ball_self hpos)
    exact ⟨U, hU_sub, hzU, hU_open, hU_arc⟩
  choose U hU_ball hzU hU_open hU_arc using hU_ex
  have hU_pair : ∀ z₁ z₂ : S, (U z₁ ∩ U z₂).Nonempty →
      ∃ z ∈ ({z₁, z₂} : Set S), U z₁ ∪ U z₂ ⊆ Δ z := by
    intro z₁ z₂ ⟨u, hu₁, hu₂⟩
    have hu₁' : dist u z₁ < ε z₁ / 3 := mem_ball.mp (hU_ball z₁ hu₁)
    have hu₂' : dist u z₂ < ε z₂ / 3 := mem_ball.mp (hU_ball z₂ hu₂)
    by_cases hle : ε z₁ ≤ ε z₂
    · refine ⟨z₂, Or.inr (mem_singleton z₂), fun y hy => hε_ball z₂ (mem_closedBall.mpr ?_)⟩
      rcases hy with hy₁ | hy₂
      · have hy₁' : dist y z₁ < ε z₁ / 3 := mem_ball.mp (hU_ball z₁ hy₁)
        have htri : dist y z₂ ≤ dist y z₁ + dist z₁ u + dist u z₂ := dist_triangle4 y z₁ u z₂
        rw [dist_comm z₁ u] at htri
        linarith
      · have hy₂' : dist y z₂ < ε z₂ / 3 := mem_ball.mp (hU_ball z₂ hy₂)
        linarith [hε_pos z₂]
    · have hgt : ε z₂ < ε z₁ := not_le.mp hle
      refine ⟨z₁, Or.inl rfl, fun y hy => hε_ball z₁ (mem_closedBall.mpr ?_)⟩
      rcases hy with hy₁ | hy₂
      · have hy₁' : dist y z₁ < ε z₁ / 3 := mem_ball.mp (hU_ball z₁ hy₁)
        linarith [hε_pos z₁]
      · have hy₂' : dist y z₂ < ε z₂ / 3 := mem_ball.mp (hU_ball z₂ hy₂)
        have htri : dist y z₁ ≤ dist y z₂ + dist z₂ u + dist u z₁ := dist_triangle4 y z₂ u z₁
        rw [dist_comm z₂ u] at htri
        linarith
  let Y : Set S := ⋃ z ∈ Z, U z
  have hZY : Z ⊆ Y := fun z hz => mem_iUnion₂.mpr ⟨z, hz, hzU z⟩
  have hY_open : IsOpen Y := isOpen_biUnion fun z _ => hU_open z
  have hY_lac : IsLocallyArcConnected Y := by
    intro y hy A hA_open hyA
    obtain ⟨A', hA'_sub, hyA', hA'_open, hA'_arc, _, _⟩ :=
      exists_chart_ball_subset hS y (hY_open.inter hA_open) ⟨hy, hyA⟩
    refine ⟨A', fun w hw => (hA'_sub hw).2, hyA', hA'_open, ?_⟩
    have hYA' : Y ∩ A' = A' := inter_eq_self_of_subset_right fun w hw => (hA'_sub hw).1
    rw [hYA']
    exact hA'_arc
  have hY_arc_imp : IsArcConnected Z → IsArcConnected Y := by
    intro hZ_arc a ha b hb hne
    obtain ⟨z₁, hz₁Z, ha₁⟩ := mem_iUnion₂.mp ha
    obtain ⟨z₂, hz₂Z, hb₂⟩ := mem_iUnion₂.mp hb
    obtain ⟨γ₁, hγ₁, hγ₁0, hγ₁1⟩ := exists_path_of_isArcConnected (hU_arc z₁) ha₁ (hzU z₁)
    obtain ⟨γ₂, hγ₂, hγ₂0, hγ₂1⟩ := exists_path_of_isArcConnected hZ_arc hz₁Z hz₂Z
    obtain ⟨γ₃, hγ₃, hγ₃0, hγ₃1⟩ := exists_path_of_isArcConnected (hU_arc z₂) (hzU z₂) hb₂
    let p₁ : Path a z₁ := ⟨γ₁, hγ₁0, hγ₁1⟩
    let p₂ : Path z₁ z₂ := ⟨γ₂, hγ₂0, hγ₂1⟩
    let p₃ : Path z₂ b := ⟨γ₃, hγ₃0, hγ₃1⟩
    have hj₁ : JoinedIn Y a z₁ := ⟨p₁, fun t => mem_iUnion₂.mpr ⟨z₁, hz₁Z, hγ₁ (mem_range_self t)⟩⟩
    have hj₂ : JoinedIn Y z₁ z₂ := ⟨p₂, fun t => hZY (hγ₂ (mem_range_self t))⟩
    have hj₃ : JoinedIn Y z₂ b := ⟨p₃, fun t => mem_iUnion₂.mpr ⟨z₂, hz₂Z, hγ₃ (mem_range_self t)⟩⟩
    exact ((joinedIn_iff_eq_or_exists_isLineWithEnds' ha hb).mp
      (hj₁.trans (hj₂.trans hj₃))).resolve_left hne
  refine ⟨Y, hZY, hY_open, ?_, hY_lac, hY_arc_imp⟩
  intro φ hφY
  obtain ⟨n, hn, z, hzZ, hpiece⟩ :=
    exists_subdivision_in_open_cover (fun z _ => hU_open z) φ hφY
  let γ₀ : Fin n → C(unitInterval, S) := curvePiece hn φ
  have hmatch₀ : ∀ i : Fin n, γ₀ i 1 = γ₀ (finNext hn i) 0 := curvePiece_match hn φ
  have hα_ex : ∀ i : Fin n, ∃ α : C(unitInterval, S),
      range α ⊆ U (z i) ∧ α 0 = z i ∧ α 1 = γ₀ i 1 :=
    fun i => exists_path_of_isArcConnected (hU_arc (z i)) (hzU (z i))
      (hpiece i (mem_range_self 1))
  choose α hα_sub hα0 hα1 using hα_ex
  have hα_prev1 : ∀ i : Fin n, α (finPrev hn i) 1 = γ₀ i 0 := by
    intro i
    rw [hα1 (finPrev hn i), hmatch₀ (finPrev hn i), finNext_finPrev hn i]
  let H_reparam : Fin n → C(unitInterval × unitInterval, S) :=
    fun i => reparamHomotopy (α (finPrev hn i)) (γ₀ i) (α i) (hα_prev1 i) (hα1 i)
  let H_whisker : Fin n → C(unitInterval × unitInterval, S) :=
    fun i => whiskerHomotopy (α (finPrev hn i)) (γ₀ i) (α i) (hα_prev1 i) (hα1 i)
  let γ₁ : Fin n → C(unitInterval, S) :=
    fun i => (H_whisker i).comp ⟨fun t => (t, 0), continuous_id.prodMk continuous_const⟩
  let ψ : Fin n → C(unitInterval, S) :=
    fun i => (H_whisker i).comp ⟨fun t => (t, 1), continuous_id.prodMk continuous_const⟩
  have hmatch₁ : ∀ i : Fin n, γ₁ i 1 = γ₁ (finNext hn i) 0 := by
    intro i
    show H_whisker i (1, 0) = H_whisker (finNext hn i) (0, 0)
    rw [whiskerHomotopy_right, whiskerHomotopy_left, finPrev_finNext]
  have hmatch_ψ : ∀ i : Fin n, ψ i 1 = ψ (finNext hn i) 0 := by
    intro i
    show H_whisker i (1, 1) = H_whisker (finNext hn i) (0, 1)
    rw [whiskerHomotopy_right, whiskerHomotopy_left, finPrev_finNext]
  have hhom₁ : ClosedCurvesHomotopicIn univ φ (concatLoop hn γ₁ hmatch₁) := by
    rw [← concatLoop_curvePiece hn φ]
    refine concatLoop_homotopic hn γ₀ γ₁ hmatch₀ hmatch₁ H_reparam (fun _ _ => mem_univ _)
      (fun i t => reparamHomotopy_zero _ _ _ _ _ t)
      (fun i t => reparamHomotopy_one _ _ _ _ _ t) (fun i s => ?_)
    show H_reparam i (1, s) = H_reparam (finNext hn i) (0, s)
    rw [reparamHomotopy_right, reparamHomotopy_left]
    exact hmatch₀ i
  have hhom₂ : ClosedCurvesHomotopicIn univ (concatLoop hn γ₁ hmatch₁) (concatLoop hn ψ hmatch_ψ) := by
    refine concatLoop_homotopic hn γ₁ ψ hmatch₁ hmatch_ψ H_whisker (fun _ _ => mem_univ _)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun i s => ?_)
    show H_whisker i (1, s) = H_whisker (finNext hn i) (0, s)
    rw [whiskerHomotopy_right, whiskerHomotopy_left, finPrev_finNext]
  have hψ_ends : ∀ i : Fin n, ψ i 0 = z (finPrev hn i) ∧ ψ i 1 = z i := by
    intro i
    have hsymm1 : symm (1 : unitInterval) = 0 := by ext; simp
    refine ⟨?_, ?_⟩
    · show H_whisker i (0, 1) = z (finPrev hn i)
      rw [whiskerHomotopy_left, hsymm1, hα0]
    · show H_whisker i (1, 1) = z i
      rw [whiskerHomotopy_right, hsymm1, hα0]
  have hθ_ex : ∀ i : Fin n, ∃ (θ : C(unitInterval, S)) (H : C(unitInterval × unitInterval, S)),
      range θ ⊆ Z ∧ θ 0 = z (finPrev hn i) ∧ θ 1 = z i ∧
      (∀ t, H (t, 0) = ψ i t) ∧ (∀ t, H (t, 1) = θ t) ∧
      (∀ s, H (0, s) = z (finPrev hn i)) ∧ (∀ s, H (1, s) = z i) := by
    intro i
    have hnonempty : (U (z (finPrev hn i)) ∩ U (z i)).Nonempty :=
      ⟨γ₀ i 0, by rw [← hα_prev1 i]; exact hα_sub (finPrev hn i) (mem_range_self 1),
        hpiece i (mem_range_self 0)⟩
    obtain ⟨w, hw_pair, hU_sub_Δ⟩ := hU_pair (z (finPrev hn i)) (z i) hnonempty
    have hwZ : w ∈ Z := by
      rcases hw_pair with rfl | h_eq
      · exact hzZ (finPrev hn i)
      · rw [mem_singleton_iff.mp h_eq]
        exact hzZ i
    have hz_prev_Δ : z (finPrev hn i) ∈ Z ∩ Δ w :=
      ⟨hzZ (finPrev hn i), hU_sub_Δ (Or.inl (hzU (z (finPrev hn i))))⟩
    have hz_curr_Δ : z i ∈ Z ∩ Δ w :=
      ⟨hzZ i, hU_sub_Δ (Or.inr (hzU (z i)))⟩
    obtain ⟨θ, hθ_sub, hθ0, hθ1⟩ :=
      exists_path_of_isArcConnected (hZΔ_arc w hwZ) hz_prev_Δ hz_curr_Δ
    have hψ_W : range (ψ i) ⊆ W w := by
      rintro _ ⟨t, rfl⟩
      exact hΔW w (hU_sub_Δ (whiskerHomotopy_mem (α (finPrev hn i)) (γ₀ i) (α i)
        (hα_prev1 i) (hα1 i) (hα_sub (finPrev hn i)) (hpiece i) (hα_sub i) (t, 1)))
    have hθ_W : range θ ⊆ W w := fun x hx => hΔW w (hθ_sub hx).2
    obtain ⟨H, _, hH0, hH1, hHs0, hHs1⟩ :=
      hW_hom w (ψ i) θ hψ_W hθ_W ((hψ_ends i).1.trans hθ0.symm) ((hψ_ends i).2.trans hθ1.symm)
    refine ⟨θ, H, fun x hx => (hθ_sub hx).1, hθ0, hθ1, hH0, hH1, ?_, ?_⟩
    · intro s; rw [hHs0 s, (hψ_ends i).1]
    · intro s; rw [hHs1 s, (hψ_ends i).2]
  choose θ H_θ hθ_Z hθ0 hθ1 hHθ0 hHθ1 hHθ_left hHθ_right using hθ_ex
  have hmatch_θ : ∀ i : Fin n, θ i 1 = θ (finNext hn i) 0 := by
    intro i
    rw [hθ1 i, hθ0 (finNext hn i), finPrev_finNext]
  have hhom₃ : ClosedCurvesHomotopicIn univ (concatLoop hn ψ hmatch_ψ) (concatLoop hn θ hmatch_θ) := by
    refine concatLoop_homotopic hn ψ θ hmatch_ψ hmatch_θ H_θ (fun _ _ => mem_univ _)
      hHθ0 hHθ1 (fun i s => ?_)
    rw [hHθ_right i s, hHθ_left (finNext hn i) s, finPrev_finNext]
  have hθ_range : range (concatLoop hn θ hmatch_θ) ⊆ Z := by
    rw [range_concatLoop]
    exact iUnion_subset hθ_Z
  obtain ⟨c, hc_univ, hθ_null⟩ := hZ_flat (concatLoop hn θ hmatch_θ) hθ_range
  exact ⟨c, hc_univ, closedCurvesHomotopicIn_trans hhom₁
    (closedCurvesHomotopicIn_trans hhom₂ (closedCurvesHomotopicIn_trans hhom₃ hθ_null))⟩
end GraphMinor.GM07
end
section
namespace GraphMinor.GM07
open Set Function Topology Metric unitInterval Classical
open GraphMinor.Surface GraphMinor.GM11

variable {S : Type} [TopologicalSpace S]
theorem exists_unitInterval_exp (w : Circle) :
    ∃ u : unitInterval, Circle.exp (2 * Real.pi * (u : ℝ)) = w := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  let θ : ℝ := toIcoMod h2pi 0 (Complex.arg w)
  have hθ0 : 0 ≤ θ := (toIcoMod_mem_Ico h2pi 0 (Complex.arg w)).1
  have hθ1 : θ ≤ 2 * Real.pi := by linarith [(toIcoMod_mem_Ico h2pi 0 (Complex.arg w)).2]
  let u : unitInterval := ⟨θ / (2 * Real.pi), div_nonneg hθ0 h2pi.le, (div_le_one h2pi).mpr hθ1⟩
  refine ⟨u, ?_⟩
  have hmul : 2 * Real.pi * (u : ℝ) = θ := mul_div_cancel₀ θ h2pi.ne'
  rw [hmul]
  have h1 : θ = Complex.arg w - toIcoDiv h2pi 0 (Complex.arg w) • (2 * Real.pi) := rfl
  have h2 : Circle.exp θ = Circle.exp (Complex.arg w) := by
    rw [h1, zsmul_eq_mul]
    exact Circle.exp_eq_exp.mpr ⟨-toIcoDiv h2pi 0 (Complex.arg w), by push_cast; ring⟩
  exact h2.trans (Circle.exp_arg w)
theorem closedCurvesHomotopicIn_of_unitInterval {Z : Set S} {φ₀ φ₁ : C(Circle, S)}
    (H : C(unitInterval × unitInterval, S))
    (hHZ : ∀ p, H p ∈ Z)
    (hper : ∀ s : unitInterval, H (1, s) = H (0, s))
    (h0 : ∀ u : unitInterval, H (u, 0) = φ₀ (Circle.exp (2 * Real.pi * (u : ℝ))))
    (h1 : ∀ u : unitInterval, H (u, 1) = φ₁ (Circle.exp (2 * Real.pi * (u : ℝ)))) :
    ClosedCurvesHomotopicIn Z φ₀ φ₁ := by
  let Ψ := concatLoopParam one_pos (fun _ : Fin 1 => H) (fun _ s => hper s)
  have hΨ_exp : ∀ (u : unitInterval) (s : unitInterval),
      Ψ (Circle.exp (2 * Real.pi * (u : ℝ)), s) = H (u, s) := by
    intro u s
    have h := concatLoopParam_exp one_pos (fun _ : Fin 1 => H) (fun _ r => hper r) (u : ℝ) s
    simp only [Nat.cast_one, div_one] at h
    rw [h]
    have h2 := chainFun_int_add one_pos (fun _ : Fin 1 => H) (fun _ r => hper r) 0 u s
    simp only [Int.cast_zero, zero_add] at h2
    exact h2
  refine ⟨Ψ, ?_, fun w => ?_, fun w => ?_⟩
  · rintro ⟨w, s⟩
    obtain ⟨u, rfl⟩ := exists_unitInterval_exp w
    rw [hΨ_exp]
    exact hHZ (u, s)
  · obtain ⟨u, rfl⟩ := exists_unitInterval_exp w
    rw [hΨ_exp, h0]
  · obtain ⟨u, rfl⟩ := exists_unitInterval_exp w
    rw [hΨ_exp, h1]
theorem closedCurvesHomotopicIn_trans' {Z : Set S} {φ₀ φ₁ φ₂ : C(Circle, S)}
    (h₁ : ClosedCurvesHomotopicIn Z φ₀ φ₁) (h₂ : ClosedCurvesHomotopicIn Z φ₁ φ₂) :
    ClosedCurvesHomotopicIn Z φ₀ φ₂ := by
  obtain ⟨ψ₁, hψ₁Z, hψ₁0, hψ₁1⟩ := h₁
  obtain ⟨ψ₂, hψ₂Z, hψ₂0, hψ₂1⟩ := h₂
  let t₁ : Circle × unitInterval → Circle × unitInterval :=
    fun p => (p.1, projIcc 0 1 zero_le_one (2 * (p.2 : ℝ)))
  let t₂ : Circle × unitInterval → Circle × unitInterval :=
    fun p => (p.1, projIcc 0 1 zero_le_one (2 * (p.2 : ℝ) - 1))
  have ht₁_cont : Continuous t₁ :=
    continuous_fst.prodMk (continuous_projIcc.comp (continuous_const.mul
      (continuous_subtype_val.comp continuous_snd)))
  have ht₂_cont : Continuous t₂ :=
    continuous_fst.prodMk (continuous_projIcc.comp
      ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const))
  let f₁ : Circle × unitInterval → S := ψ₁ ∘ t₁
  let f₂ : Circle × unitInterval → S := ψ₂ ∘ t₂
  have hf₁_cont : Continuous f₁ := ψ₁.continuous.comp ht₁_cont
  have hf₂_cont : Continuous f₂ := ψ₂.continuous.comp ht₂_cont
  let Ψ_fun : Circle × unitInterval → S :=
    fun p => if (p.2 : ℝ) ≤ 1 / 2 then f₁ p else f₂ p
  have hΨ_cont : Continuous Ψ_fun := by
    refine Continuous.if_le hf₁_cont hf₂_cont
      (continuous_subtype_val.comp continuous_snd) continuous_const ?_
    intro p hp
    have hp1 : projIcc 0 1 zero_le_one (2 * (p.2 : ℝ)) = 1 := by rw [hp]; ext; simp
    have hp0 : projIcc 0 1 zero_le_one (2 * (p.2 : ℝ) - 1) = 0 := by rw [hp]; ext; simp
    show ψ₁ (p.1, projIcc 0 1 zero_le_one (2 * (p.2 : ℝ))) =
      ψ₂ (p.1, projIcc 0 1 zero_le_one (2 * (p.2 : ℝ) - 1))
    rw [hp1, hp0, hψ₁1 p.1, hψ₂0 p.1]
  refine ⟨⟨Ψ_fun, hΨ_cont⟩, fun p => ?_, fun z => ?_, fun z => ?_⟩
  · dsimp [Ψ_fun]; split_ifs
    · exact hψ₁Z (t₁ p)
    · exact hψ₂Z (t₂ p)
  · have hle : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
    have hp0 : projIcc 0 1 zero_le_one (2 * ((0 : unitInterval) : ℝ)) = 0 := by
      ext; change max (0 : ℝ) (min 1 (2 * 0)) = 0; norm_num
    show (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then f₁ (z, 0) else f₂ (z, 0)) = φ₀ z
    simp only [hle, ↓reduceIte]
    show ψ₁ (z, projIcc 0 1 zero_le_one (2 * ((0 : unitInterval) : ℝ))) = φ₀ z
    rw [hp0, hψ₁0 z]
  · have hnot : ¬ (((1 : unitInterval) : ℝ) ≤ 1 / 2) := by norm_num
    have hp1 : projIcc 0 1 zero_le_one (2 * ((1 : unitInterval) : ℝ) - 1) = 1 := by
      ext; change max (0 : ℝ) (min 1 (2 * 1 - 1)) = 1; norm_num
    show (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then f₁ (z, 1) else f₂ (z, 1)) = φ₂ z
    simp only [hnot, ↓reduceIte]
    show ψ₂ (z, projIcc 0 1 zero_le_one (2 * ((1 : unitInterval) : ℝ) - 1)) = φ₂ z
    rw [hp1, hψ₂1 z]
theorem closedCurveIsNullHomotopicIn_of_homotopic {Z : Set S} {φ₀ φ₁ : C(Circle, S)}
    (hhom : ClosedCurvesHomotopicIn Z φ₀ φ₁) (hnull : ClosedCurveIsNullHomotopicIn Z φ₁) :
    ClosedCurveIsNullHomotopicIn Z φ₀ := by
  obtain ⟨c, hc, hc_hom⟩ := hnull
  exact ⟨c, hc, closedCurvesHomotopicIn_trans' hhom hc_hom⟩
noncomputable def subPathSeg (γ : C(unitInterval, S)) (s t : unitInterval) : C(unitInterval, S) :=
  ⟨fun u => γ ⟨(1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * (t : ℝ),
    by nlinarith [u.2.1, u.2.2, s.2.1, t.2.1],
    by nlinarith [u.2.1, u.2.2, s.2.2, t.2.2]⟩, by fun_prop⟩
@[simp]
theorem subPathSeg_zero (γ : C(unitInterval, S)) (s t : unitInterval) :
    subPathSeg γ s t 0 = γ s := by
  dsimp [subPathSeg]
  congr 1
  ext
  change (1 - (0 : ℝ)) * (s : ℝ) + (0 : ℝ) * (t : ℝ) = (s : ℝ)
  ring
@[simp]
theorem subPathSeg_one (γ : C(unitInterval, S)) (s t : unitInterval) :
    subPathSeg γ s t 1 = γ t := by
  dsimp [subPathSeg]
  congr 1
  ext
  change (1 - (1 : ℝ)) * (s : ℝ) + (1 : ℝ) * (t : ℝ) = (t : ℝ)
  ring
theorem subPathSeg_self (γ : C(unitInterval, S)) (a u : unitInterval) :
    subPathSeg γ a a u = γ a := by
  dsimp [subPathSeg]
  congr 1
  ext
  change (1 - (u : ℝ)) * (a : ℝ) + (u : ℝ) * (a : ℝ) = (a : ℝ)
  ring
theorem range_subPathSeg_subset (γ : C(unitInterval, S)) (s t : unitInterval) :
    range (subPathSeg γ s t) ⊆ range γ := by
  rintro _ ⟨u, rfl⟩
  exact mem_range_self _
theorem injective_subPathSeg {γ : C(unitInterval, S)} (hγ : Injective γ)
    {s t : unitInterval} (hst : (s : ℝ) < (t : ℝ)) :
    Injective (subPathSeg γ s t) := by
  intro u₁ u₂ heq
  have h1 := Subtype.ext_iff.mp (hγ heq)
  dsimp at h1
  ext
  nlinarith
noncomputable def chainReal {n : ℕ} (hn : 0 < n) (γ : Fin n → C(unitInterval, S)) (x : ℝ) : S :=
  chainFun (P := Unit) hn (fun i => (γ i).comp ⟨Prod.fst, continuous_fst⟩) (x, ())
theorem continuous_chainReal {n : ℕ} (hn : 0 < n) (γ : Fin n → C(unitInterval, S))
    (hmatch : ∀ i : Fin n, γ i 1 = γ (finNext hn i) 0) :
    Continuous (chainReal hn γ) :=
  (continuous_chainFun (P := Unit) hn (fun i => (γ i).comp ⟨Prod.fst, continuous_fst⟩)
    (fun i _ => hmatch i)).comp (continuous_id.prodMk continuous_const)
theorem chainReal_add_nat {n : ℕ} (hn : 0 < n) (γ : Fin n → C(unitInterval, S)) (x : ℝ) :
    chainReal hn γ (x + (n : ℝ)) = chainReal hn γ x :=
  chainFun_add_nat (P := Unit) hn (fun i => (γ i).comp ⟨Prod.fst, continuous_fst⟩) x ()
theorem chainReal_int_add {n : ℕ} (hn : 0 < n) (γ : Fin n → C(unitInterval, S))
    (hmatch : ∀ i : Fin n, γ i 1 = γ (finNext hn i) 0) (k : ℤ) (t : unitInterval) :
    chainReal hn γ ((k : ℝ) + (t : ℝ)) = γ (intModFin hn k) t :=
  chainFun_int_add (P := Unit) hn (fun i => (γ i).comp ⟨Prod.fst, continuous_fst⟩)
    (fun i _ => hmatch i) k t ()
theorem chainReal_nat_add {n : ℕ} (hn : 0 < n) (γ : Fin n → C(unitInterval, S))
    (hmatch : ∀ i : Fin n, γ i 1 = γ (finNext hn i) 0) (i : Fin n) (t : unitInterval) :
    chainReal hn γ ((i.1 : ℝ) + (t : ℝ)) = γ i t := by
  have h := chainReal_int_add hn γ hmatch (i.1 : ℤ) t
  simp only [Int.cast_natCast] at h
  rw [intModFin_nat hn i] at h
  exact h
theorem concatLoop_exp_mul {n : ℕ} (hn : 0 < n) (γ : Fin n → C(unitInterval, S))
    (hmatch : ∀ i : Fin n, γ i 1 = γ (finNext hn i) 0) (x : ℝ) :
    concatLoop hn γ hmatch (Circle.exp (2 * Real.pi * x)) = chainReal hn γ (x * (n : ℝ)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : 2 * Real.pi * x = 2 * Real.pi * (x * (n : ℝ)) / (n : ℝ) := by field_simp
  rw [h1]
  exact concatLoopParam_exp (P := Unit) hn (fun i => (γ i).comp ⟨Prod.fst, continuous_fst⟩)
    (fun i _ => hmatch i) (x * (n : ℝ)) ()
def rotateChain {n : ℕ} (hn : 0 < n) (k : ℕ) (γ : Fin n → C(unitInterval, S)) (i : Fin n) :
    C(unitInterval, S) :=
  γ ⟨(i.1 + k) % n, Nat.mod_lt _ hn⟩
theorem rotateChain_match {n : ℕ} (hn : 0 < n) (k : ℕ) (γ : Fin n → C(unitInterval, S))
    (hmatch : ∀ i : Fin n, γ i 1 = γ (finNext hn i) 0) (i : Fin n) :
    rotateChain hn k γ i 1 = rotateChain hn k γ (finNext hn i) 0 := by
  dsimp [rotateChain]
  rw [hmatch]
  have hfin : finNext hn ⟨(i.1 + k) % n, Nat.mod_lt _ hn⟩ =
      ⟨((finNext hn i).1 + k) % n, Nat.mod_lt _ hn⟩ := by
    ext
    dsimp [finNext]
    rw [Nat.mod_add_mod, Nat.mod_add_mod, show i.1 + k + 1 = i.1 + 1 + k by omega]
  rw [hfin]
theorem chainReal_rotateChain {n : ℕ} (hn : 0 < n) (k : ℕ) (γ : Fin n → C(unitInterval, S))
    (x : ℝ) :
    chainReal hn (rotateChain hn k γ) x = chainReal hn γ (x + (k : ℝ)) := by
  dsimp [chainReal, chainFun, rotateChain]
  have hfl : ⌊x + (k : ℤ)⌋ = ⌊x⌋ + (k : ℤ) := Int.floor_add_intCast x k
  have hfr : unitFract (x + (k : ℤ)) = unitFract x := Subtype.ext (Int.fract_add_intCast x k)
  have hcast : x + (k : ℝ) = x + ((k : ℤ) : ℝ) := by push_cast; rfl
  rw [hcast, hfl, hfr]
  have hmod : (⟨((intModFin hn ⌊x⌋).1 + k) % n, Nat.mod_lt _ hn⟩ : Fin n) =
      intModFin hn (⌊x⌋ + (k : ℤ)) := by
    ext
    dsimp [intModFin]
    have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
    have hnn1 : 0 ≤ ⌊x⌋ % (n : ℤ) := Int.emod_nonneg ⌊x⌋ hnZ.ne'
    have h1 : (⌊x⌋ + (k : ℤ)) % (n : ℤ) = (⌊x⌋ % (n : ℤ) + (k : ℤ)) % (n : ℤ) := by
      rw [Int.add_emod (⌊x⌋ % (n : ℤ)) (k : ℤ), Int.emod_emod, ← Int.add_emod]
    have h2 : ⌊x⌋ % (n : ℤ) + (k : ℤ) = (((⌊x⌋ % (n : ℤ)).toNat + k : ℕ) : ℤ) := by omega
    rw [h1, h2, ← Int.natCast_emod, Int.toNat_natCast]
  rw [hmod]
theorem concatLoop_rotateChain_homotopic {n : ℕ} (hn : 0 < n) (k : ℕ)
    (γ : Fin n → C(unitInterval, S))
    (hmatch : ∀ i : Fin n, γ i 1 = γ (finNext hn i) 0) :
    ClosedCurvesHomotopicIn univ (concatLoop hn γ hmatch)
      (concatLoop hn (rotateChain hn k γ) (rotateChain_match hn k γ hmatch)) := by
  let H : C(unitInterval × unitInterval, S) :=
    ⟨fun p => chainReal hn γ ((p.1 : ℝ) * (n : ℝ) + (p.2 : ℝ) * (k : ℝ)),
      (continuous_chainReal hn γ hmatch).comp (by fun_prop)⟩
  refine closedCurvesHomotopicIn_of_unitInterval H (fun _ => mem_univ _)
    (fun s => ?_) (fun u => ?_) (fun u => ?_)
  · show chainReal hn γ (1 * (n : ℝ) + (s : ℝ) * (k : ℝ)) =
      chainReal hn γ (0 * (n : ℝ) + (s : ℝ) * (k : ℝ))
    rw [one_mul, zero_mul, zero_add, add_comm (n : ℝ), chainReal_add_nat]
  · show chainReal hn γ ((u : ℝ) * (n : ℝ) + 0 * (k : ℝ)) = _
    rw [zero_mul, add_zero, concatLoop_exp_mul]
  · show chainReal hn γ ((u : ℝ) * (n : ℝ) + 1 * (k : ℝ)) = _
    rw [one_mul, concatLoop_exp_mul, chainReal_rotateChain]
def dropLastChain {n : ℕ} (γ : Fin n → C(unitInterval, S)) (i : Fin (n - 1)) :
    C(unitInterval, S) :=
  γ ⟨i.1, by omega⟩
theorem dropLastChain_match {n : ℕ} (hn2 : 2 ≤ n)
    (γ : Fin n → C(unitInterval, S))
    (hmatch : ∀ i : Fin n, γ i 1 = γ (finNext (by omega) i) 0)
    (hconst : ∀ t : unitInterval, γ ⟨n - 1, by omega⟩ t = γ ⟨0, by omega⟩ 0)
    (i : Fin (n - 1)) :
    dropLastChain γ i 1 = dropLastChain γ (finNext (by omega : 0 < n - 1) i) 0 := by
  dsimp [dropLastChain, finNext]
  by_cases hlast : i.1 + 1 = n - 1
  · simp only [hlast, Nat.mod_self]
    have hi := hmatch ⟨i.1, by omega⟩
    dsimp [finNext] at hi
    have hmod : (i.1 + 1) % n = n - 1 := by
      rw [hlast]
      exact Nat.mod_eq_of_lt (by omega)
    have hi' : γ ⟨i.1, by omega⟩ 1 = γ ⟨n - 1, by omega⟩ 0 := by
      simpa [hmod] using hi
    exact hi'.trans (hconst 0)
  · have hlt : i.1 + 1 < n - 1 := by omega
    have hmod1 : (i.1 + 1) % (n - 1) = i.1 + 1 := Nat.mod_eq_of_lt hlt
    have hmod2 : (i.1 + 1) % n = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
    have hi := hmatch ⟨i.1, by omega⟩
    dsimp [finNext] at hi
    simpa [hmod1, hmod2] using hi
theorem concatLoop_drop_last_const {n : ℕ} (hn2 : 2 ≤ n)
    (γ : Fin n → C(unitInterval, S))
    (hmatch : ∀ i : Fin n, γ i 1 = γ (finNext (by omega) i) 0)
    (hconst : ∀ t : unitInterval, γ ⟨n - 1, by omega⟩ t = γ ⟨0, by omega⟩ 0) :
    ClosedCurvesHomotopicIn univ (concatLoop (by omega) γ hmatch)
      (concatLoop (by omega : 0 < n - 1) (dropLastChain γ)
        (dropLastChain_match hn2 γ hmatch hconst)) := by
  have hn : 0 < n := by omega
  have hn' : 0 < n - 1 := by omega
  let γ' := dropLastChain γ
  let hmatch' := dropLastChain_match hn2 γ hmatch hconst
  let H : C(unitInterval × unitInterval, S) :=
    ⟨fun p => chainReal hn γ ((p.1 : ℝ) * ((1 - (p.2 : ℝ)) * (n : ℝ) + (p.2 : ℝ) * ((n - 1 : ℕ) : ℝ))),
      (continuous_chainReal hn γ hmatch).comp (by fun_prop)⟩
  refine closedCurvesHomotopicIn_of_unitInterval H (fun _ => mem_univ _)
    (fun s => ?_) (fun u => ?_) (fun u => ?_)
  · show chainReal hn γ (1 * ((1 - (s : ℝ)) * (n : ℝ) + (s : ℝ) * ((n - 1 : ℕ) : ℝ))) =
      chainReal hn γ (0 * ((1 - (s : ℝ)) * (n : ℝ) + (s : ℝ) * ((n - 1 : ℕ) : ℝ)))
    rw [one_mul, zero_mul]
    let t : unitInterval := unitInterval.symm s
    have ht : (t : ℝ) = 1 - (s : ℝ) := rfl
    have h_eq : (1 - (s : ℝ)) * (n : ℝ) + (s : ℝ) * ((n - 1 : ℕ) : ℝ) =
        ((n - 1 : ℕ) : ℝ) + (t : ℝ) := by
      have hn_eq : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm
      rw [hn_eq, ht]
      ring
    have h0 : chainReal hn γ 0 = γ ⟨0, hn⟩ 0 := by
      have := chainReal_nat_add hn γ hmatch ⟨0, hn⟩ 0
      simpa using this
    rw [h_eq, chainReal_nat_add hn γ hmatch ⟨n - 1, by omega⟩ t, h0]
    exact hconst t
  · show chainReal hn γ ((u : ℝ) * ((1 - 0) * (n : ℝ) + 0 * ((n - 1 : ℕ) : ℝ))) = _
    rw [sub_zero, one_mul, zero_mul, add_zero, concatLoop_exp_mul]
  · show chainReal hn γ ((u : ℝ) * ((1 - 1) * (n : ℝ) + 1 * ((n - 1 : ℕ) : ℝ))) = _
    rw [sub_self, zero_mul, one_mul, zero_add, concatLoop_exp_mul]
    by_cases hu1 : (u : ℝ) = 1
    · rw [hu1, one_mul]
      have h1 : chainReal hn γ (((n - 1 : ℕ) : ℝ) + ((0 : unitInterval) : ℝ)) =
          γ ⟨n - 1, by omega⟩ 0 := chainReal_nat_add hn γ hmatch ⟨n - 1, by omega⟩ 0
      simp only [Set.Icc.coe_zero, add_zero] at h1
      have h2 : chainReal hn' γ' ((0 : ℝ) + ((n - 1 : ℕ) : ℝ)) = chainReal hn' γ' 0 :=
        chainReal_add_nat hn' γ' 0
      have h3 : chainReal hn' γ' ((((⟨0, hn'⟩ : Fin (n - 1)).1 : ℝ)) + ((0 : unitInterval) : ℝ)) =
          γ' ⟨0, hn'⟩ 0 :=
        chainReal_nat_add hn' γ' hmatch' ⟨0, hn'⟩ 0
      simp only [Nat.cast_zero, Set.Icc.coe_zero, add_zero, zero_add] at h2 h3
      rw [h1, hconst 0, h2, h3]
      rfl
    · have hu_lt : (u : ℝ) < 1 := lt_of_le_of_ne u.2.2 hu1
      let y : ℝ := (u : ℝ) * ((n - 1 : ℕ) : ℝ)
      have hy0 : 0 ≤ y := mul_nonneg u.2.1 (by positivity)
      have hnm_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hn'
      have hy_lt : y < ((n - 1 : ℕ) : ℝ) := by
        simpa [y] using mul_lt_of_lt_one_left hnm_pos hu_lt
      have hfl_nn : 0 ≤ ⌊y⌋ := Int.floor_nonneg.mpr hy0
      have hfl_lt : ⌊y⌋ < ((n - 1 : ℕ) : ℤ) := by
        rw [Int.floor_lt]
        exact_mod_cast hy_lt
      let k : ℕ := ⌊y⌋.toNat
      have hk_lt : k < n - 1 := by omega
      have hk_eq : (k : ℝ) + (unitFract y : ℝ) = y := by
        have hfl_eq : (k : ℤ) = ⌊y⌋ := Int.toNat_of_nonneg hfl_nn
        show ((k : ℤ) : ℝ) + Int.fract y = y
        rw [hfl_eq, Int.floor_add_fract]
      change chainReal hn γ y = chainReal hn' γ' y
      rw [← hk_eq, chainReal_nat_add hn γ hmatch ⟨k, by omega⟩ (unitFract y),
        chainReal_nat_add hn' γ' hmatch' ⟨k, hk_lt⟩ (unitFract y)]
      rfl
noncomputable def loopToPath (L : C(Circle, S)) : C(unitInterval, S) :=
  curvePiece one_pos L ⟨0, one_pos⟩
@[simp]
theorem loopToPath_zero (L : C(Circle, S)) : loopToPath L 0 = L 1 := by
  dsimp [loopToPath, curvePiece]
  simp
@[simp]
theorem loopToPath_one (L : C(Circle, S)) : loopToPath L 1 = L 1 := by
  dsimp [loopToPath, curvePiece]
  simp [Circle.exp_two_pi]
theorem loopToPath_apply (L : C(Circle, S)) (t : unitInterval) :
    loopToPath L t = L (Circle.exp (2 * Real.pi * (t : ℝ))) := by
  dsimp [loopToPath, curvePiece]
  simp
theorem pathsHomotopicRelIn_const_of_nullHomotopic {L : C(Circle, S)}
    (hnull : ClosedCurveIsNullHomotopicIn univ L) :
    PathsHomotopicRelIn univ (loopToPath L) (ContinuousMap.const unitInterval (L 1)) := by
  obtain ⟨c, _, Ψ, _, hΨ0, hΨ1⟩ := hnull
  let β : C(unitInterval, S) := ⟨fun s => Ψ (1, s), Ψ.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hβ0 : β 0 = L 1 := hΨ0 1
  have hβ1 : β 1 = c := hΨ1 1
  have hL0 : (ContinuousMap.const unitInterval (L 1)) 1 = loopToPath L 0 :=
    (loopToPath_zero L).symm
  have hL1 : (ContinuousMap.const unitInterval (L 1)) 1 = loopToPath L 1 :=
    (loopToPath_one L).symm
  let H₁ : C(unitInterval × unitInterval, S) :=
    reparamHomotopy (ContinuousMap.const unitInterval (L 1)) (loopToPath L)
      (ContinuousMap.const unitInterval (L 1)) hL0 hL1
  let g₁ : unitInterval × unitInterval → S := fun p =>
    β (projIcc 0 1 zero_le_one ((p.2 : ℝ) * (3 * (p.1 : ℝ))))
  let g₂ : unitInterval × unitInterval → S := fun p =>
    Ψ (Circle.exp (2 * Real.pi * (projIcc 0 1 zero_le_one (3 * (p.1 : ℝ) - 1) : ℝ)), p.2)
  let g₃ : unitInterval × unitInterval → S := fun p =>
    β (projIcc 0 1 zero_le_one ((p.2 : ℝ) * (3 * (1 - (p.1 : ℝ)))))
  have hg₁ : Continuous g₁ := by fun_prop
  have hg₂ : Continuous g₂ := by fun_prop
  have hg₃ : Continuous g₃ := by fun_prop
  let g₁₂ : unitInterval × unitInterval → S :=
    fun p => if (p.1 : ℝ) ≤ 1 / 3 then g₁ p else g₂ p
  have hg₁₂ : Continuous g₁₂ := by
    refine Continuous.if_le hg₁ hg₂ (continuous_subtype_val.comp continuous_fst) continuous_const ?_
    intro p hp
    have hp_s : projIcc 0 1 zero_le_one ((p.2 : ℝ) * (3 * (p.1 : ℝ))) = p.2 := by
      rw [hp, show (p.2 : ℝ) * (3 * (1 / 3 : ℝ)) = (p.2 : ℝ) by ring]
      exact projIcc_of_mem zero_le_one p.2.2
    have hp0 : projIcc 0 1 zero_le_one (3 * (p.1 : ℝ) - 1) = 0 := by
      rw [hp]; ext; simp
    show β _ = Ψ _
    rw [hp_s, hp0]
    simp [β]
  let g_all : unitInterval × unitInterval → S :=
    fun p => if (p.1 : ℝ) ≤ 2 / 3 then g₁₂ p else g₃ p
  have hg_all : Continuous g_all := by
    refine Continuous.if_le hg₁₂ hg₃ (continuous_subtype_val.comp continuous_fst) continuous_const ?_
    intro p hp
    have hnot : ¬ ((p.1 : ℝ) ≤ 1 / 3) := by linarith
    have hp1 : projIcc 0 1 zero_le_one (3 * (p.1 : ℝ) - 1) = 1 := by
      rw [hp]; ext; change max (0 : ℝ) (min 1 (3 * (2 / 3) - 1)) = 1; norm_num
    have hp_s : projIcc 0 1 zero_le_one ((p.2 : ℝ) * (3 * (1 - (p.1 : ℝ)))) = p.2 := by
      rw [hp, show (p.2 : ℝ) * (3 * (1 - (2 / 3 : ℝ))) = (p.2 : ℝ) by ring]
      exact projIcc_of_mem zero_le_one p.2.2
    dsimp [g₁₂]
    simp only [hnot, ↓reduceIte]
    show Ψ _ = β _
    rw [hp1, hp_s]
    simp [β, Circle.exp_two_pi]
  let H₂ : C(unitInterval × unitInterval, S) := ⟨g_all, hg_all⟩
  let H₃ : C(unitInterval × unitInterval, S) :=
    ⟨fun p => β (projIcc 0 1 zero_le_one
      ((1 - (p.2 : ℝ)) * min (3 * (p.1 : ℝ)) (3 * (1 - (p.1 : ℝ))))), by fun_prop⟩
  have h12 : ∀ t : unitInterval, H₁ (t, 1) = H₂ (t, 0) := by
    intro t
    dsimp [H₁]
    rw [reparamHomotopy_one]
    simp only [whiskerHomotopy, H₂, g_all, g₁₂, g₁, g₂, g₃,
      ContinuousMap.coe_mk, ContinuousMap.const_apply]
    split_ifs with h23 h13
    · have h0 : projIcc 0 1 zero_le_one (((0 : unitInterval) : ℝ) * (3 * (t : ℝ))) = 0 := by
        rw [Icc.coe_zero, zero_mul]
        exact projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one)
      rw [h0, hβ0]
    · rw [hΨ0, loopToPath_apply]
    · have h0 : projIcc 0 1 zero_le_one (((0 : unitInterval) : ℝ) * (3 * (1 - (t : ℝ)))) = 0 := by
        rw [Icc.coe_zero, zero_mul]
        exact projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one)
      rw [h0, hβ0]
  have h23_match : ∀ t : unitInterval, H₂ (t, 1) = H₃ (t, 0) := by
    intro t
    dsimp [H₂, H₃, g_all, g₁₂, g₁, g₂, g₃]
    simp only [sub_zero, one_mul]
    split_ifs with h23 h13
    · have hmin : min (3 * (t : ℝ)) (3 * (1 - (t : ℝ))) = 3 * (t : ℝ) :=
        min_eq_left (by linarith)
      rw [hmin]
    · have hge1 : 1 ≤ min (3 * (t : ℝ)) (3 * (1 - (t : ℝ))) :=
        le_min (by linarith) (by linarith)
      rw [projIcc_of_right_le zero_le_one hge1, hΨ1]
      exact hβ1.symm
    · have hmin : min (3 * (t : ℝ)) (3 * (1 - (t : ℝ))) = 3 * (1 - (t : ℝ)) :=
        min_eq_right (by linarith)
      rw [hmin]
  let s₁ : unitInterval × unitInterval → unitInterval × unitInterval :=
    fun p => (p.1, projIcc 0 1 zero_le_one (3 * (p.2 : ℝ)))
  let s₂ : unitInterval × unitInterval → unitInterval × unitInterval :=
    fun p => (p.1, projIcc 0 1 zero_le_one (3 * (p.2 : ℝ) - 1))
  let s₃ : unitInterval × unitInterval → unitInterval × unitInterval :=
    fun p => (p.1, projIcc 0 1 zero_le_one (3 * (p.2 : ℝ) - 2))
  let F₁₂ : unitInterval × unitInterval → S :=
    fun p => if (p.2 : ℝ) ≤ 1 / 3 then H₁ (s₁ p) else H₂ (s₂ p)
  have hF₁₂ : Continuous F₁₂ := by
    refine Continuous.if_le (by fun_prop) (by fun_prop)
      (continuous_subtype_val.comp continuous_snd) continuous_const ?_
    intro p hp
    have hp1 : projIcc 0 1 zero_le_one (3 * (p.2 : ℝ)) = 1 := by
      rw [hp]; ext; change max (0 : ℝ) (min 1 (3 * (1 / 3))) = 1; norm_num
    have hp0 : projIcc 0 1 zero_le_one (3 * (p.2 : ℝ) - 1) = 0 := by
      rw [hp]; ext; simp
    show H₁ (p.1, _) = H₂ (p.1, _)
    rw [hp1, hp0, h12]
  let F_all : unitInterval × unitInterval → S :=
    fun p => if (p.2 : ℝ) ≤ 2 / 3 then F₁₂ p else H₃ (s₃ p)
  have hF_all : Continuous F_all := by
    refine Continuous.if_le hF₁₂ (by fun_prop)
      (continuous_subtype_val.comp continuous_snd) continuous_const ?_
    intro p hp
    have hnot : ¬ ((p.2 : ℝ) ≤ 1 / 3) := by linarith
    have hp1 : projIcc 0 1 zero_le_one (3 * (p.2 : ℝ) - 1) = 1 := by
      rw [hp]; ext; change max (0 : ℝ) (min 1 (3 * (2 / 3) - 1)) = 1; norm_num
    have hp0 : projIcc 0 1 zero_le_one (3 * (p.2 : ℝ) - 2) = 0 := by
      rw [hp]; ext; change max (0 : ℝ) (min 1 (3 * (2 / 3) - 2)) = 0; norm_num
    dsimp [F₁₂]
    simp only [hnot, ↓reduceIte]
    show H₂ (p.1, _) = H₃ (p.1, _)
    rw [hp1, hp0, h23_match]
  refine ⟨⟨F_all, hF_all⟩, fun _ => mem_univ _, fun t => ?_, fun t => ?_, fun s => ?_, fun s => ?_⟩
  · dsimp [F_all, F₁₂, s₁, H₁]
    split_ifs with h1 h2
    · have hp0 : projIcc 0 1 zero_le_one (3 * (0 : ℝ)) = 0 := by
        rw [mul_zero]; exact projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one)
      rw [hp0]
      exact reparamHomotopy_zero _ _ _ _ _ t
    · norm_num at h2
    · norm_num at h1
  · dsimp [F_all, s₃]
    split_ifs with h1
    · norm_num at h1
    · have hp1 : projIcc 0 1 zero_le_one (3 * (1 : ℝ) - 2) = 1 := by
        ext; change max (0 : ℝ) (min 1 (3 * 1 - 2)) = 1; norm_num
      rw [hp1]
      dsimp [H₃]
      simp only [sub_self, zero_mul]
      have h0 : projIcc 0 1 zero_le_one (0 : ℝ) = 0 :=
        projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one)
      rw [h0, hβ0]
  · dsimp [F_all, F₁₂, s₁, s₂, s₃, H₁]
    split_ifs with h1 h2
    · exact reparamHomotopy_left _ _ _ _ _ _
    · dsimp [H₂, g_all, g₁₂, g₁]
      split_ifs with h3 h4
      · simp only [mul_zero]
        have h0 : projIcc 0 1 zero_le_one (0 : ℝ) = 0 :=
          projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one)
        rw [h0, hβ0, loopToPath_zero]
      · norm_num at h4
      · norm_num at h3
    · dsimp [H₃]
      have harg : (1 - (projIcc 0 1 zero_le_one (3 * (s : ℝ) - 2) : ℝ)) *
          min (3 * 0) (3 * (1 - 0)) = 0 := by norm_num
      have h0 : projIcc 0 1 zero_le_one (0 : ℝ) = 0 :=
        projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one)
      rw [harg, h0, hβ0, loopToPath_zero]
  · dsimp [F_all, F₁₂, s₁, s₂, s₃, H₁]
    split_ifs with h1 h2
    · exact reparamHomotopy_right _ _ _ _ _ _
    · dsimp [H₂, g_all, g₃]
      split_ifs with h3
      · norm_num at h3
      · simp only [sub_self, mul_zero]
        have h0 : projIcc 0 1 zero_le_one (0 : ℝ) = 0 :=
          projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one)
        rw [h0, hβ0, loopToPath_one]
    · dsimp [H₃]
      have harg : (1 - (projIcc 0 1 zero_le_one (3 * (s : ℝ) - 2) : ℝ)) *
          min (3 * 1) (3 * (1 - 1)) = 0 := by norm_num
      have h0 : projIcc 0 1 zero_le_one (0 : ℝ) = 0 :=
        projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one)
      rw [harg, h0, hβ0, loopToPath_one]
noncomputable def splitChain₁ {n : ℕ} (hn : 0 < n) (γ : Fin n → C(unitInterval, S))
    (j : Fin n) (s t : unitInterval) (k : Fin (j.1 + 1)) : C(unitInterval, S) :=
  if k.1 = 0 then subPathSeg (γ ⟨0, hn⟩) s 1
  else if hkj : k.1 < j.1 then γ ⟨k.1, Nat.lt_trans hkj j.2⟩
  else subPathSeg (γ j) 0 t
noncomputable def splitChain₂ {n : ℕ} (hn : 0 < n) (γ : Fin n → C(unitInterval, S))
    (j : Fin n) (s t : unitInterval) (k : Fin (n - j.1 + 1)) : C(unitInterval, S) :=
  if k.1 = 0 then subPathSeg (γ j) t 1
  else if hkn : k.1 < n - j.1 then γ ⟨j.1 + k.1, by omega⟩
  else subPathSeg (γ ⟨0, hn⟩) 0 s
theorem splitChain₁_match {n : ℕ} (hn : 0 < n) (γ : Fin n → C(unitInterval, S))
    (hmatch : ∀ i : Fin n, γ i 1 = γ (finNext hn i) 0)
    (j : Fin n) (hj1 : 2 ≤ j.1) (s t : unitInterval) (heq : γ ⟨0, hn⟩ s = γ j t)
    (k : Fin (j.1 + 1)) :
    splitChain₁ hn γ j s t k 1 =
      splitChain₁ hn γ j s t (finNext (by omega : 0 < j.1 + 1) k) 0 := by
  have ha : 0 < j.1 + 1 := by omega
  by_cases hk0 : k.1 = 0
  · have hfn : finNext ha k = ⟨1, by omega⟩ := by
      ext; dsimp [finNext]; rw [hk0]; exact Nat.mod_eq_of_lt (by omega)
    rw [hfn]
    dsimp [splitChain₁]
    simp only [hk0, ↓reduceIte, ↓reduceDIte, show 1 < j.1 by omega, subPathSeg_one]
    have h0 := hmatch ⟨0, hn⟩
    have hfn0 : finNext hn ⟨0, hn⟩ = ⟨1, by omega⟩ := by
      ext; dsimp [finNext]; exact Nat.mod_eq_of_lt (by omega)
    rwa [hfn0] at h0
  · by_cases hkj : k.1 < j.1
    · by_cases hk_last : k.1 + 1 = j.1
      · have hfn : finNext ha k = ⟨j.1, by omega⟩ := by
          ext; dsimp [finNext]; rw [hk_last]; exact Nat.mod_eq_of_lt (by omega)
        rw [hfn]
        dsimp [splitChain₁]
        simp only [hk0, hkj, ↓reduceIte, ↓reduceDIte, show j.1 ≠ 0 by omega, lt_irrefl, subPathSeg_zero]
        have hk_m := hmatch ⟨k.1, by omega⟩
        have hfn_n : finNext hn ⟨k.1, by omega⟩ = j := by
          ext; dsimp [finNext]; rw [hk_last]; exact Nat.mod_eq_of_lt j.2
        rwa [hfn_n] at hk_m
      · have hlt' : k.1 + 1 < j.1 := by omega
        have hfn : finNext ha k = ⟨k.1 + 1, by omega⟩ := by
          ext; dsimp [finNext]; exact Nat.mod_eq_of_lt (by omega)
        rw [hfn]
        dsimp [splitChain₁]
        simp only [hk0, hkj, ↓reduceIte, ↓reduceDIte, hlt']
        have hk_m := hmatch ⟨k.1, by omega⟩
        have hfn_n : finNext hn ⟨k.1, by omega⟩ = ⟨k.1 + 1, by omega⟩ := by
          ext; dsimp [finNext]; exact Nat.mod_eq_of_lt (by omega)
        rwa [hfn_n] at hk_m
    · have hk_eq : k.1 = j.1 := by omega
      have hfn : finNext ha k = ⟨0, ha⟩ := by
        ext; dsimp [finNext]; rw [hk_eq, Nat.mod_self]
      rw [hfn]
      dsimp [splitChain₁]
      simp only [hk0, hkj, ↓reduceIte, ↓reduceDIte, subPathSeg_one, subPathSeg_zero]
      exact heq.symm
theorem splitChain₂_match {n : ℕ} (hn : 0 < n) (γ : Fin n → C(unitInterval, S))
    (hmatch : ∀ i : Fin n, γ i 1 = γ (finNext hn i) 0)
    (j : Fin n) (hj2 : j.1 + 2 ≤ n) (s t : unitInterval) (heq : γ ⟨0, hn⟩ s = γ j t)
    (k : Fin (n - j.1 + 1)) :
    splitChain₂ hn γ j s t k 1 =
      splitChain₂ hn γ j s t (finNext (by omega : 0 < n - j.1 + 1) k) 0 := by
  have hb : 0 < n - j.1 + 1 := by omega
  by_cases hk0 : k.1 = 0
  · have hfn : finNext hb k = ⟨1, by omega⟩ := by
      ext; dsimp [finNext]; rw [hk0]; exact Nat.mod_eq_of_lt (by omega)
    rw [hfn]
    dsimp [splitChain₂]
    simp only [hk0, ↓reduceIte, ↓reduceDIte, show 1 < n - j.1 by omega, subPathSeg_one]
    have hj_m := hmatch j
    have hfn_n : finNext hn j = ⟨j.1 + 1, by omega⟩ := by
      ext; dsimp [finNext]; exact Nat.mod_eq_of_lt (by omega)
    rwa [hfn_n] at hj_m
  · by_cases hkn : k.1 < n - j.1
    · by_cases hk_last : k.1 + 1 = n - j.1
      · have hfn : finNext hb k = ⟨n - j.1, by omega⟩ := by
          ext; dsimp [finNext]; rw [hk_last]; exact Nat.mod_eq_of_lt (by omega)
        rw [hfn]
        dsimp [splitChain₂]
        simp only [hk0, hkn, ↓reduceIte, ↓reduceDIte, show n - j.1 ≠ 0 by omega, lt_irrefl, subPathSeg_zero]
        have hk_m := hmatch ⟨j.1 + k.1, by omega⟩
        have hfn_n : finNext hn ⟨j.1 + k.1, by omega⟩ = ⟨0, hn⟩ := by
          ext; dsimp [finNext]; rw [show j.1 + k.1 + 1 = n by omega, Nat.mod_self]
        rwa [hfn_n] at hk_m
      · have hlt' : k.1 + 1 < n - j.1 := by omega
        have hfn : finNext hb k = ⟨k.1 + 1, by omega⟩ := by
          ext; dsimp [finNext]; exact Nat.mod_eq_of_lt (by omega)
        rw [hfn]
        dsimp [splitChain₂]
        simp only [hk0, hkn, ↓reduceIte, ↓reduceDIte, hlt']
        have hk_m := hmatch ⟨j.1 + k.1, by omega⟩
        have hfn_n : finNext hn ⟨j.1 + k.1, by omega⟩ = ⟨j.1 + (k.1 + 1), by omega⟩ := by
          ext; dsimp [finNext]
          rw [show j.1 + k.1 + 1 = j.1 + (k.1 + 1) by omega]
          exact Nat.mod_eq_of_lt (by omega)
        rwa [hfn_n] at hk_m
    · have hk_eq : k.1 = n - j.1 := by omega
      have hfn : finNext hb k = ⟨0, hb⟩ := by
        ext; dsimp [finNext]; rw [hk_eq, Nat.mod_self]
      rw [hfn]
      dsimp [splitChain₂]
      simp only [hk0, hkn, ↓reduceIte, ↓reduceDIte, subPathSeg_one, subPathSeg_zero]
      exact heq
theorem nullHomotopic_of_split_nonadjacent {n : ℕ} (hn : 0 < n)
    (γ : Fin n → C(unitInterval, S))
    (hmatch : ∀ i : Fin n, γ i 1 = γ (finNext hn i) 0)
    (j : Fin n) (hj1 : 2 ≤ j.1) (hj2 : j.1 + 2 ≤ n)
    (s t : unitInterval) (heq : γ ⟨0, hn⟩ s = γ j t)
    (hnull₁ : ClosedCurveIsNullHomotopicIn univ
      (concatLoop (by omega : 0 < j.1 + 1) (splitChain₁ hn γ j s t)
        (splitChain₁_match hn γ hmatch j hj1 s t heq)))
    (hnull₂ : ClosedCurveIsNullHomotopicIn univ
      (concatLoop (by omega : 0 < n - j.1 + 1) (splitChain₂ hn γ j s t)
        (splitChain₂_match hn γ hmatch j hj2 s t heq))) :
    ClosedCurveIsNullHomotopicIn univ (concatLoop hn γ hmatch) := by
  have ha : 0 < j.1 + 1 := by omega
  have hb : 0 < n - j.1 + 1 := by omega
  let γ₁ := splitChain₁ hn γ j s t
  let γ₂ := splitChain₂ hn γ j s t
  let hmatch₁ := splitChain₁_match hn γ hmatch j hj1 s t heq
  let hmatch₂ := splitChain₂_match hn γ hmatch j hj2 s t heq
  let L₁ := concatLoop ha γ₁ hmatch₁
  let L₂ := concatLoop hb γ₂ hmatch₂
  let p₀ : S := γ ⟨0, hn⟩ s
  have hL₁_1 : L₁ 1 = p₀ := by
    have h := concatLoop_exp_piece ha γ₁ hmatch₁ ⟨0, ha⟩ 0
    simp only [Nat.cast_zero, Set.Icc.coe_zero, add_zero, mul_zero, zero_div, Circle.exp_zero] at h
    rw [h]
    dsimp [γ₁, splitChain₁]
    simp [p₀]
  have hL₂_1 : L₂ 1 = p₀ := by
    have h := concatLoop_exp_piece hb γ₂ hmatch₂ ⟨0, hb⟩ 0
    simp only [Nat.cast_zero, Set.Icc.coe_zero, add_zero, mul_zero, zero_div, Circle.exp_zero] at h
    rw [h]
    dsimp [γ₂, splitChain₂]
    simp [p₀, heq]
  have htwo : 0 < 2 := by omega
  let δ : Fin 2 → C(unitInterval, S) := fun i => if i.1 = 0 then loopToPath L₁ else loopToPath L₂
  have hmatch_δ : ∀ i : Fin 2, δ i 1 = δ (finNext htwo i) 0 := by
    intro i
    dsimp [δ, finNext]
    split_ifs <;> simp [hL₁_1, hL₂_1]
  obtain ⟨H₁, _, hH₁0, hH₁1, hH₁s0, hH₁s1⟩ := pathsHomotopicRelIn_const_of_nullHomotopic hnull₁
  obtain ⟨H₂, _, hH₂0, hH₂1, hH₂s0, hH₂s1⟩ := pathsHomotopicRelIn_const_of_nullHomotopic hnull₂
  let δ_const : Fin 2 → C(unitInterval, S) := fun _ => ContinuousMap.const unitInterval p₀
  have hmatch_const : ∀ i : Fin 2, δ_const i 1 = δ_const (finNext htwo i) 0 := fun _ => rfl
  let H_δ : Fin 2 → C(unitInterval × unitInterval, S) := fun i => if i.1 = 0 then H₁ else H₂
  have hhom_const : ClosedCurvesHomotopicIn univ
      (concatLoop htwo δ hmatch_δ) (concatLoop htwo δ_const hmatch_const) := by
    refine concatLoop_homotopic htwo δ δ_const hmatch_δ hmatch_const H_δ
      (fun _ _ => mem_univ _) (fun i r => ?_) (fun i r => ?_) (fun i r => ?_)
    · dsimp [H_δ, δ]; split_ifs
      · exact hH₁0 r
      · exact hH₂0 r
    · dsimp [H_δ, δ_const]; split_ifs
      · rw [hH₁1 r]
        exact hL₁_1
      · rw [hH₂1 r]
        exact hL₂_1
    · by_cases hi0 : i.1 = 0
      · have hfn : finNext htwo i = ⟨1, by omega⟩ := by
          ext; dsimp [finNext]; rw [hi0]
        rw [hfn]
        dsimp [H_δ]
        simp only [hi0, ↓reduceIte]
        rw [hH₁s1 r, hH₂s0 r, loopToPath_one, loopToPath_zero, hL₁_1, hL₂_1]
      · have hi1 : i.1 = 1 := by omega
        have hfn : finNext htwo i = ⟨0, htwo⟩ := by
          ext; dsimp [finNext]; rw [hi1]
        rw [hfn]
        dsimp [H_δ]
        simp only [hi0, ↓reduceIte]
        rw [hH₂s1 r, hH₁s0 r, loopToPath_one, loopToPath_zero, hL₂_1, hL₁_1]
  have hδ_const_eq : concatLoop htwo δ_const hmatch_const = ContinuousMap.const Circle p₀ := by
    ext w
    obtain ⟨u, rfl⟩ := exists_unitInterval_exp w
    rw [concatLoop_exp_mul]
    dsimp [chainReal, chainFun, δ_const]
  have hδ_null : ClosedCurveIsNullHomotopicIn univ (concatLoop htwo δ hmatch_δ) := by
    refine ⟨p₀, mem_univ p₀, ?_⟩
    rwa [← hδ_const_eq]
  let u₁ : ℝ → ℝ := fun y =>
    if y ≤ 1 then (1 - y) * (s : ℝ) + y
    else if y ≤ (j.1 : ℝ) then y
    else (j.1 : ℝ) + (y - (j.1 : ℝ)) * (t : ℝ)
  let u₂ : ℝ → ℝ := fun y =>
    if y ≤ 1 then (j.1 : ℝ) + (1 - y) * (t : ℝ) + y
    else if y ≤ ((n - j.1 : ℕ) : ℝ) then (j.1 : ℝ) + y
    else (n : ℝ) + (y - ((n - j.1 : ℕ) : ℝ)) * (s : ℝ)
  have hu₁_cont : Continuous u₁ := by
    refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const ?_
    · refine Continuous.if_le continuous_id (by fun_prop) continuous_id continuous_const
        (fun y hy => by rw [hy]; ring)
    · intro y hy
      rw [hy]
      have h1j : (1 : ℝ) ≤ (j.1 : ℝ) := by
        have : (2 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hj1
        linarith
      simp only [h1j, ↓reduceIte]
      ring
  have hu₂_cont : Continuous u₂ := by
    refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const ?_
    · refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const (fun y hy => by
        rw [hy]
        have : (j.1 : ℝ) + ((n - j.1 : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast Nat.add_sub_of_le (by omega : j.1 ≤ n)
        nlinarith)
    · intro y hy
      rw [hy]
      have h1n : (1 : ℝ) ≤ ((n - j.1 : ℕ) : ℝ) := by
        have : (2 : ℝ) ≤ ((n - j.1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - j.1)
        linarith
      simp only [h1n, ↓reduceIte]
      ring
  have hu₁_left : ∀ y : ℝ, y ≤ 1 → u₁ y = (1 - y) * (s : ℝ) + y := by
    intro y hy; dsimp [u₁]; split_ifs; rfl
  have hu₁_mid : ∀ y : ℝ, 1 ≤ y → y ≤ (j.1 : ℝ) → u₁ y = y := by
    intro y hy1 hyj; dsimp [u₁]; split_ifs with h1
    · have : y = 1 := le_antisymm h1 hy1
      rw [this]; ring
    · rfl
  have hu₁_right : ∀ y : ℝ, (j.1 : ℝ) ≤ y → u₁ y = (j.1 : ℝ) + (y - (j.1 : ℝ)) * (t : ℝ) := by
    intro y hy
    have hj2_real : (2 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hj1
    have hnot1 : ¬ (y ≤ 1) := by linarith
    dsimp [u₁]
    simp only [hnot1, ↓reduceIte]
    split_ifs with h2
    · have : y = (j.1 : ℝ) := le_antisymm h2 hy
      rw [this]; ring
    · rfl
  have hu₂_left : ∀ y : ℝ, y ≤ 1 → u₂ y = (j.1 : ℝ) + (1 - y) * (t : ℝ) + y := by
    intro y hy; dsimp [u₂]; split_ifs; rfl
  have hu₂_mid : ∀ y : ℝ, 1 ≤ y → y ≤ ((n - j.1 : ℕ) : ℝ) → u₂ y = (j.1 : ℝ) + y := by
    intro y hy1 hyn; dsimp [u₂]; split_ifs with h1
    · have : y = 1 := le_antisymm h1 hy1
      rw [this]; ring
    · rfl
  have hu₂_right : ∀ y : ℝ, ((n - j.1 : ℕ) : ℝ) ≤ y →
      u₂ y = (n : ℝ) + (y - ((n - j.1 : ℕ) : ℝ)) * (s : ℝ) := by
    intro y hy
    have h2 : (2 : ℝ) ≤ ((n - j.1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n - j.1)
    have hnot1 : ¬ (y ≤ 1) := by linarith
    have hsum : (j.1 : ℝ) + ((n - j.1 : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le (by omega : j.1 ≤ n)
    dsimp [u₂]
    simp only [hnot1, ↓reduceIte]
    split_ifs with h_le
    · have : y = ((n - j.1 : ℕ) : ℝ) := le_antisymm h_le hy
      rw [this]; linarith
    · rfl
  have hf_u₁ : ∀ (k : Fin (j.1 + 1)) (r : unitInterval),
      chainReal hn γ (u₁ ((k.1 : ℝ) + (r : ℝ))) = γ₁ k r := by
    intro k r
    dsimp [γ₁, splitChain₁]
    by_cases hk0 : k.1 = 0
    · simp only [hk0, ↓reduceIte, Nat.cast_zero, zero_add]
      rw [hu₁_left (r : ℝ) r.2.2]
      let v : unitInterval := ⟨(1 - (r : ℝ)) * (s : ℝ) + (r : ℝ) * 1,
        by nlinarith [r.2.1, r.2.2, s.2.1], by nlinarith [r.2.1, r.2.2, s.2.2]⟩
      have hv : (1 - (r : ℝ)) * (s : ℝ) + (r : ℝ) = ((0 : ℕ) : ℝ) + (v : ℝ) := by
        dsimp [v]; ring
      rw [hv, chainReal_nat_add hn γ hmatch ⟨0, hn⟩ v]
      rfl
    · by_cases hkj : k.1 < j.1
      · simp only [hk0, hkj, ↓reduceIte, ↓reduceDIte]
        have hk1 : (1 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ k.1)
        have hkj' : (k.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast (by omega : k.1 + 1 ≤ j.1)
        rw [hu₁_mid ((k.1 : ℝ) + (r : ℝ)) (by linarith [r.2.1]) (by linarith [r.2.2]),
          chainReal_nat_add hn γ hmatch ⟨k.1, by omega⟩ r]
      · have hk_eq : k.1 = j.1 := by omega
        simp only [hk0, hkj, ↓reduceIte, ↓reduceDIte]
        rw [hk_eq, hu₁_right ((j.1 : ℝ) + (r : ℝ)) (by linarith [r.2.1])]
        let v : unitInterval := ⟨(1 - (r : ℝ)) * 0 + (r : ℝ) * (t : ℝ),
          by nlinarith [r.2.1, r.2.2, t.2.1], by nlinarith [r.2.1, r.2.2, t.2.2]⟩
        have hv : (j.1 : ℝ) + ((j.1 : ℝ) + (r : ℝ) - (j.1 : ℝ)) * (t : ℝ) =
            (j.1 : ℝ) + (v : ℝ) := by dsimp [v]; ring
        rw [hv, chainReal_nat_add hn γ hmatch j v]
        rfl
  have hf_u₂ : ∀ (k : Fin (n - j.1 + 1)) (r : unitInterval),
      chainReal hn γ (u₂ ((k.1 : ℝ) + (r : ℝ))) = γ₂ k r := by
    intro k r
    dsimp [γ₂, splitChain₂]
    by_cases hk0 : k.1 = 0
    · simp only [hk0, ↓reduceIte, Nat.cast_zero, zero_add]
      rw [hu₂_left (r : ℝ) r.2.2]
      let v : unitInterval := ⟨(1 - (r : ℝ)) * (t : ℝ) + (r : ℝ) * 1,
        by nlinarith [r.2.1, r.2.2, t.2.1], by nlinarith [r.2.1, r.2.2, t.2.2]⟩
      have hv : (j.1 : ℝ) + (1 - (r : ℝ)) * (t : ℝ) + (r : ℝ) = (j.1 : ℝ) + (v : ℝ) := by
        dsimp [v]; ring
      rw [hv, chainReal_nat_add hn γ hmatch j v]
      rfl
    · by_cases hkn : k.1 < n - j.1
      · simp only [hk0, hkn, ↓reduceIte, ↓reduceDIte]
        have hk1 : (1 : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ k.1)
        have hkn' : (k.1 : ℝ) + 1 ≤ ((n - j.1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : k.1 + 1 ≤ n - j.1)
        rw [hu₂_mid ((k.1 : ℝ) + (r : ℝ)) (by linarith [r.2.1]) (by linarith [r.2.2])]
        have hsum : (j.1 : ℝ) + ((k.1 : ℝ) + (r : ℝ)) = (((j.1 + k.1 : ℕ) : ℝ) + (r : ℝ)) := by
          push_cast; ring
        rw [hsum, chainReal_nat_add hn γ hmatch ⟨j.1 + k.1, by omega⟩ r]
      · have hk_eq : k.1 = n - j.1 := by omega
        simp only [hk0, hkn, ↓reduceIte, ↓reduceDIte]
        rw [hk_eq, hu₂_right (((n - j.1 : ℕ) : ℝ) + (r : ℝ)) (by linarith [r.2.1])]
        let v : unitInterval := ⟨(1 - (r : ℝ)) * 0 + (r : ℝ) * (s : ℝ),
          by nlinarith [r.2.1, r.2.2, s.2.1], by nlinarith [r.2.1, r.2.2, s.2.2]⟩
        have hv : (n : ℝ) + (((n - j.1 : ℕ) : ℝ) + (r : ℝ) - ((n - j.1 : ℕ) : ℝ)) * (s : ℝ) =
            (((0 : ℕ) : ℝ) + (v : ℝ)) + (n : ℝ) := by dsimp [v]; ring
        rw [hv, chainReal_add_nat, chainReal_nat_add hn γ hmatch ⟨0, hn⟩ v]
        rfl
  have hf_u₁_all : ∀ τ : unitInterval,
      chainReal hn γ (u₁ ((τ : ℝ) * ((j.1 + 1 : ℕ) : ℝ))) = loopToPath L₁ τ := by
    intro τ
    rw [loopToPath_apply, concatLoop_exp_mul]
    by_cases hτ1 : (τ : ℝ) = 1
    · rw [hτ1, one_mul]
      have h1 : ((j.1 + 1 : ℕ) : ℝ) = (j.1 : ℝ) + ((1 : unitInterval) : ℝ) := by
        simp
      have h2 : chainReal ha γ₁ ((0 : ℝ) + ((j.1 + 1 : ℕ) : ℝ)) = chainReal ha γ₁ 0 :=
        chainReal_add_nat ha γ₁ 0
      have h3 : chainReal ha γ₁ ((((⟨0, ha⟩ : Fin (j.1 + 1)).1 : ℝ)) + ((0 : unitInterval) : ℝ)) =
          γ₁ ⟨0, ha⟩ 0 :=
        chainReal_nat_add ha γ₁ hmatch₁ ⟨0, ha⟩ 0
      simp only [Nat.cast_zero, Set.Icc.coe_zero, add_zero, zero_add] at h2 h3
      have hfn : finNext ha ⟨j.1, by omega⟩ = ⟨0, ha⟩ := by
        ext; dsimp [finNext]; rw [Nat.mod_self]
      rw [h1, hf_u₁ ⟨j.1, by omega⟩ 1, ← h1, h2, h3, hmatch₁ ⟨j.1, by omega⟩, hfn]
    · have hτ_lt : (τ : ℝ) < 1 := lt_of_le_of_ne τ.2.2 hτ1
      let y : ℝ := (τ : ℝ) * ((j.1 + 1 : ℕ) : ℝ)
      have hy0 : 0 ≤ y := mul_nonneg τ.2.1 (by positivity)
      have ha_pos : (0 : ℝ) < ((j.1 + 1 : ℕ) : ℝ) := by exact_mod_cast ha
      have hy_lt : y < ((j.1 + 1 : ℕ) : ℝ) := by
        simpa [y] using mul_lt_of_lt_one_left ha_pos hτ_lt
      have hfl_nn : 0 ≤ ⌊y⌋ := Int.floor_nonneg.mpr hy0
      have hfl_lt : ⌊y⌋ < ((j.1 + 1 : ℕ) : ℤ) := by rw [Int.floor_lt]; exact_mod_cast hy_lt
      let k : ℕ := ⌊y⌋.toNat
      have hk_lt : k < j.1 + 1 := by omega
      have hk_eq : (k : ℝ) + (unitFract y : ℝ) = y := by
        have hfl_eq : (k : ℤ) = ⌊y⌋ := Int.toNat_of_nonneg hfl_nn
        show ((k : ℤ) : ℝ) + Int.fract y = y
        rw [hfl_eq, Int.floor_add_fract]
      change chainReal hn γ (u₁ y) = chainReal ha γ₁ y
      rw [← hk_eq, hf_u₁ ⟨k, hk_lt⟩ (unitFract y),
        chainReal_nat_add ha γ₁ hmatch₁ ⟨k, hk_lt⟩ (unitFract y)]
  have hf_u₂_all : ∀ τ : unitInterval,
      chainReal hn γ (u₂ ((τ : ℝ) * ((n - j.1 + 1 : ℕ) : ℝ))) = loopToPath L₂ τ := by
    intro τ
    rw [loopToPath_apply, concatLoop_exp_mul]
    by_cases hτ1 : (τ : ℝ) = 1
    · rw [hτ1, one_mul]
      have h1 : ((n - j.1 + 1 : ℕ) : ℝ) = ((n - j.1 : ℕ) : ℝ) + ((1 : unitInterval) : ℝ) := by
        simp
      have h2 : chainReal hb γ₂ ((0 : ℝ) + ((n - j.1 + 1 : ℕ) : ℝ)) = chainReal hb γ₂ 0 :=
        chainReal_add_nat hb γ₂ 0
      have h3 : chainReal hb γ₂ ((((⟨0, hb⟩ : Fin (n - j.1 + 1)).1 : ℝ)) + ((0 : unitInterval) : ℝ)) =
          γ₂ ⟨0, hb⟩ 0 :=
        chainReal_nat_add hb γ₂ hmatch₂ ⟨0, hb⟩ 0
      simp only [Nat.cast_zero, Set.Icc.coe_zero, add_zero, zero_add] at h2 h3
      have hfn : finNext hb ⟨n - j.1, by omega⟩ = ⟨0, hb⟩ := by
        ext; dsimp [finNext]; rw [Nat.mod_self]
      rw [h1, hf_u₂ ⟨n - j.1, by omega⟩ 1, ← h1, h2, h3, hmatch₂ ⟨n - j.1, by omega⟩, hfn]
    · have hτ_lt : (τ : ℝ) < 1 := lt_of_le_of_ne τ.2.2 hτ1
      let y : ℝ := (τ : ℝ) * ((n - j.1 + 1 : ℕ) : ℝ)
      have hy0 : 0 ≤ y := mul_nonneg τ.2.1 (by positivity)
      have hb_pos : (0 : ℝ) < ((n - j.1 + 1 : ℕ) : ℝ) := by exact_mod_cast hb
      have hy_lt : y < ((n - j.1 + 1 : ℕ) : ℝ) := by
        simpa [y] using mul_lt_of_lt_one_left hb_pos hτ_lt
      have hfl_nn : 0 ≤ ⌊y⌋ := Int.floor_nonneg.mpr hy0
      have hfl_lt : ⌊y⌋ < ((n - j.1 + 1 : ℕ) : ℤ) := by rw [Int.floor_lt]; exact_mod_cast hy_lt
      let k : ℕ := ⌊y⌋.toNat
      have hk_lt : k < n - j.1 + 1 := by omega
      have hk_eq : (k : ℝ) + (unitFract y : ℝ) = y := by
        have hfl_eq : (k : ℤ) = ⌊y⌋ := Int.toNat_of_nonneg hfl_nn
        show ((k : ℤ) : ℝ) + Int.fract y = y
        rw [hfl_eq, Int.floor_add_fract]
      change chainReal hn γ (u₂ y) = chainReal hb γ₂ y
      rw [← hk_eq, hf_u₂ ⟨k, hk_lt⟩ (unitFract y),
        chainReal_nat_add hb γ₂ hmatch₂ ⟨k, hk_lt⟩ (unitFract y)]
  let β_map : ℝ → ℝ := fun x =>
    if x ≤ 1 / 2 then u₁ (2 * x * ((j.1 + 1 : ℕ) : ℝ))
    else u₂ ((2 * x - 1) * ((n - j.1 + 1 : ℕ) : ℝ))
  have hβ_cont : Continuous β_map := by
    refine Continuous.if_le (hu₁_cont.comp (by fun_prop)) (hu₂_cont.comp (by fun_prop))
      continuous_id continuous_const ?_
    intro x hx
    rw [hx]
    have h1 : (2 : ℝ) * (1 / 2) * ((j.1 + 1 : ℕ) : ℝ) = (j.1 : ℝ) + 1 := by push_cast; ring
    have h2 : ((2 : ℝ) * (1 / 2) - 1) * ((n - j.1 + 1 : ℕ) : ℝ) = 0 := by ring
    rw [h1, h2, hu₁_right ((j.1 : ℝ) + 1) (by linarith), hu₂_left 0 zero_le_one]
    ring
  let H_reparam : C(unitInterval × unitInterval, S) :=
    ⟨fun p => chainReal hn γ ((1 - (p.2 : ℝ)) * ((p.1 : ℝ) * (n : ℝ)) + (p.2 : ℝ) * β_map (p.1 : ℝ)),
      (continuous_chainReal hn γ hmatch).comp (by fun_prop)⟩
  have hhom_reparam : ClosedCurvesHomotopicIn univ
      (concatLoop hn γ hmatch) (concatLoop htwo δ hmatch_δ) := by
    refine closedCurvesHomotopicIn_of_unitInterval H_reparam (fun _ => mem_univ _)
      (fun r => ?_) (fun u => ?_) (fun u => ?_)
    · show chainReal hn γ ((1 - (r : ℝ)) * (1 * (n : ℝ)) + (r : ℝ) * β_map 1) =
        chainReal hn γ ((1 - (r : ℝ)) * (0 * (n : ℝ)) + (r : ℝ) * β_map 0)
      have hβ0 : β_map 0 = (s : ℝ) := by
        dsimp [β_map]
        have h0_le : (0 : ℝ) ≤ 1 / 2 := by norm_num
        simp only [h0_le, ↓reduceIte, mul_zero, zero_mul]
        rw [hu₁_left 0 zero_le_one]
        ring
      have hβ1 : β_map 1 = (n : ℝ) + (s : ℝ) := by
        dsimp [β_map]
        have hnot : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
        simp only [hnot, ↓reduceIte]
        have h1 : (2 * (1 : ℝ) - 1) * ((n - j.1 + 1 : ℕ) : ℝ) = ((n - j.1 : ℕ) : ℝ) + 1 := by
          push_cast; ring
        rw [h1, hu₂_right (((n - j.1 : ℕ) : ℝ) + 1) (by linarith)]
        ring
      rw [hβ0, hβ1,
        show (1 - (r : ℝ)) * (1 * (n : ℝ)) + (r : ℝ) * ((n : ℝ) + (s : ℝ)) =
          ((1 - (r : ℝ)) * (0 * (n : ℝ)) + (r : ℝ) * (s : ℝ)) + (n : ℝ) by ring,
        chainReal_add_nat]
    · show chainReal hn γ ((1 - 0) * ((u : ℝ) * (n : ℝ)) + 0 * β_map (u : ℝ)) = _
      rw [sub_zero, one_mul, zero_mul, add_zero, concatLoop_exp_mul]
    · show chainReal hn γ ((1 - 1) * ((u : ℝ) * (n : ℝ)) + 1 * β_map (u : ℝ)) = _
      rw [sub_self, zero_mul, one_mul, zero_add, concatLoop_exp_mul]
      dsimp [β_map]
      split_ifs with hu
      · let τ : unitInterval := ⟨2 * (u : ℝ), by linarith [u.2.1], by linarith⟩
        have h1 : 2 * (u : ℝ) * ((j.1 + 1 : ℕ) : ℝ) = (τ : ℝ) * ((j.1 + 1 : ℕ) : ℝ) := rfl
        have h2 : (u : ℝ) * (2 : ℝ) = ((0 : ℕ) : ℝ) + (τ : ℝ) := by dsimp [τ]; ring
        rw [h1, hf_u₁_all τ, h2, chainReal_nat_add htwo δ hmatch_δ ⟨0, htwo⟩ τ]
        rfl
      · have hgt : 1 / 2 < (u : ℝ) := not_le.mp hu
        let τ : unitInterval := ⟨2 * (u : ℝ) - 1, by linarith, by linarith [u.2.2]⟩
        have h1 : (2 * (u : ℝ) - 1) * ((n - j.1 + 1 : ℕ) : ℝ) =
            (τ : ℝ) * ((n - j.1 + 1 : ℕ) : ℝ) := rfl
        have h2 : (u : ℝ) * (2 : ℝ) = ((1 : ℕ) : ℝ) + (τ : ℝ) := by dsimp [τ]; ring
        rw [h1, hf_u₂_all τ, h2, chainReal_nat_add htwo δ hmatch_δ ⟨1, by omega⟩ τ]
        rfl
  exact closedCurveIsNullHomotopicIn_of_homotopic hhom_reparam hδ_null
theorem nonNullHomotopicOArc_in_curve (hS : IsSurface S) (φ : C(Circle, S))
    (hφ : ¬ ClosedCurveIsNullHomotopicIn univ φ) :
    ∃ F : Set S, IsOArc F ∧ F ⊆ range φ ∧ ¬ IsNullHomotopicOArc F := by
  have : CompactSpace S := hS.1
  have : T2Space S := hS.2.1
  have : SecondCountableTopology S := secondCountable_of_manifold hS.2.2
  letI : MetricSpace S := TopologicalSpace.metrizableSpaceMetric S
  have hW_ex : ∀ z : S, ∃ (W : Set S) (pt : S → S → unitInterval → S),
      z ∈ W ∧ IsOpen W ∧ IsFlat W ∧
      (∀ y₁ ∈ W, ∀ y₂ ∈ W, ∀ s, pt y₁ y₂ s ∈ W) ∧
      (∀ y₁ ∈ W, ∀ y₂ ∈ W, pt y₁ y₂ 0 = y₁) ∧
      (∀ y₁ ∈ W, ∀ y₂ ∈ W, pt y₁ y₂ 1 = y₂) ∧
      (∀ y ∈ W, ∀ s, pt y y s = y) ∧
      (∀ γ₀ γ₁ : C(unitInterval, S), range γ₀ ⊆ W → range γ₁ ⊆ W →
        Continuous (fun p : unitInterval × unitInterval => pt (γ₀ p.1) (γ₁ p.1) p.2)) := by
    intro z
    obtain ⟨W, pt, _, hzW, hW_open, _, hW_flat, hpt_mem, hpt0, hpt1, hpt_diag, hpt_cont⟩ :=
      exists_chart_ball_interp hS z isOpen_univ (mem_univ z)
    exact ⟨W, pt, hzW, hW_open, hW_flat, hpt_mem, hpt0, hpt1, hpt_diag, hpt_cont⟩
  choose W pt hzW hW_open hW_flat hpt_mem hpt0 hpt1 hpt_diag hpt_cont using hW_ex
  have hε_ex : ∀ z : S, ∃ ε : ℝ, 0 < ε ∧ closedBall z ε ⊆ W z := by
    intro z
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hW_open z) z (hzW z)
    exact ⟨r / 2, half_pos hr, fun y hy => hball (lt_of_le_of_lt (mem_closedBall.mp hy) (half_lt_self hr))⟩
  choose ε hε_pos hε_ball using hε_ex
  have hU_ex : ∀ z : S, ∃ U : Set S, U ⊆ ball z (ε z / 3) ∧ z ∈ U ∧ IsOpen U := by
    intro z
    have hpos : 0 < ε z / 3 := by linarith [hε_pos z]
    exact ⟨ball z (ε z / 3), Subset.rfl, mem_ball_self hpos, isOpen_ball⟩
  choose U hU_ball hzU hU_open using hU_ex
  have hU_sub_W : ∀ z : S, U z ⊆ W z := fun z y hy =>
    hε_ball z (mem_closedBall.mpr (by linarith [mem_ball.mp (hU_ball z hy), hε_pos z]))
  have hU_pair : ∀ z₁ z₂ : S, (U z₁ ∩ U z₂).Nonempty →
      ∃ w ∈ ({z₁, z₂} : Set S), U z₁ ∪ U z₂ ⊆ W w := by
    intro z₁ z₂ ⟨u, hu₁, hu₂⟩
    have hu₁' : dist u z₁ < ε z₁ / 3 := mem_ball.mp (hU_ball z₁ hu₁)
    have hu₂' : dist u z₂ < ε z₂ / 3 := mem_ball.mp (hU_ball z₂ hu₂)
    by_cases hle : ε z₁ ≤ ε z₂
    · refine ⟨z₂, Or.inr (mem_singleton z₂), fun y hy => hε_ball z₂ (mem_closedBall.mpr ?_)⟩
      rcases hy with hy₁ | hy₂
      · have hy₁' : dist y z₁ < ε z₁ / 3 := mem_ball.mp (hU_ball z₁ hy₁)
        have htri : dist y z₂ ≤ dist y z₁ + dist z₁ u + dist u z₂ := dist_triangle4 y z₁ u z₂
        rw [dist_comm z₁ u] at htri; linarith
      · have hy₂' : dist y z₂ < ε z₂ / 3 := mem_ball.mp (hU_ball z₂ hy₂)
        linarith [hε_pos z₂]
    · have hgt : ε z₂ < ε z₁ := not_le.mp hle
      refine ⟨z₁, Or.inl rfl, fun y hy => hε_ball z₁ (mem_closedBall.mpr ?_)⟩
      rcases hy with hy₁ | hy₂
      · have hy₁' : dist y z₁ < ε z₁ / 3 := mem_ball.mp (hU_ball z₁ hy₁)
        linarith [hε_pos z₁]
      · have hy₂' : dist y z₂ < ε z₂ / 3 := mem_ball.mp (hU_ball z₂ hy₂)
        have htri : dist y z₁ ≤ dist y z₂ + dist z₂ u + dist u z₁ := dist_triangle4 y z₂ u z₁
        rw [dist_comm z₂ u] at htri; linarith
  have hU_flat_union : ∀ z₁ z₂ : S, IsFlat (U z₁ ∪ U z₂) := by
    intro z₁ z₂ ψ hψ
    by_cases hne : (U z₁ ∩ U z₂).Nonempty
    · obtain ⟨w, _, hsub⟩ := hU_pair z₁ z₂ hne
      exact hW_flat w ψ (hψ.trans hsub)
    · have hdisj : U z₁ ∩ U z₂ = ∅ := not_nonempty_iff_eq_empty.mp hne
      have hconn : IsPreconnected (range ψ) := isPreconnected_range ψ.continuous
      rcases isPreconnected_iff_subset_of_disjoint.mp hconn (U z₁) (U z₂)
        (hU_open z₁) (hU_open z₂) hψ (by rw [hdisj, inter_empty]) with h₁ | h₂
      · exact hW_flat z₁ ψ (h₁.trans (hU_sub_W z₁))
      · exact hW_flat z₂ ψ (h₂.trans (hU_sub_W z₂))
  let GoodChain (m : ℕ) (hm : 0 < m) (γ : Fin m → C(unitInterval, S))
      (hmatch : ∀ i, γ i 1 = γ (finNext hm i) 0) (z : Fin m → S) : Prop :=
    (∀ i, range (γ i) ⊆ range φ) ∧ (∀ i, range (γ i) ⊆ U (z i)) ∧
      ¬ ClosedCurveIsNullHomotopicIn univ (concatLoop hm γ hmatch)
  let HasGoodChain (m : ℕ) : Prop :=
    ∃ (hm : 0 < m) (γ : Fin m → C(unitInterval, S))
      (hmatch : ∀ i, γ i 1 = γ (finNext hm i) 0) (z : Fin m → S),
      GoodChain m hm γ hmatch z
  have hex_good : ∃ m : ℕ, HasGoodChain m := by
    have hcov : range φ ⊆ ⋃ z ∈ (univ : Set S), U z :=
      fun y _ => mem_iUnion₂.mpr ⟨y, mem_univ y, hzU y⟩
    obtain ⟨m, hm, z, _, hpiece⟩ :=
      exists_subdivision_in_open_cover (fun z _ => hU_open z) φ hcov
    refine ⟨m, hm, curvePiece hm φ, curvePiece_match hm φ, z, ?_, hpiece, ?_⟩
    · intro i
      rintro _ ⟨t, rfl⟩
      exact mem_range_self _
    · rw [concatLoop_curvePiece hm φ]
      exact hφ
  let n : ℕ := Nat.find hex_good
  have hn_good : HasGoodChain n := Nat.find_spec hex_good
  have hn_min : ∀ m < n, ¬ HasGoodChain m := fun m hm => Nat.find_min hex_good hm
  obtain ⟨hn, γ₀, hmatch₀, z₀, hγ₀_good⟩ := hn_good
  have hn3 : 3 ≤ n := by
    by_contra hlt3
    have hle2 : n ≤ 2 := by omega
    have hsub : range (concatLoop hn γ₀ hmatch₀) ⊆
        U (z₀ ⟨0, hn⟩) ∪ U (z₀ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) := by
      rw [range_concatLoop]
      refine iUnion_subset fun i y hy => ?_
      have hi : i.1 = 0 ∨ i.1 = n - 1 := by omega
      rcases hi with h0 | hn1
      · left
        have heq : i = ⟨0, hn⟩ := Fin.ext h0
        exact heq ▸ hγ₀_good.2.1 i hy
      · right
        have heq : i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := Fin.ext hn1
        exact heq ▸ hγ₀_good.2.1 i hy
    exact hγ₀_good.2.2 (hU_flat_union _ _ (concatLoop hn γ₀ hmatch₀) hsub)
  have hGood_rotate : ∀ (k : ℕ) {γ hmatch z}, GoodChain n hn γ hmatch z →
      GoodChain n hn (rotateChain hn k γ) (rotateChain_match hn k γ hmatch)
        (fun i => z ⟨(i.1 + k) % n, Nat.mod_lt _ hn⟩) := by
    intro k γ hmatch z ⟨hφ_sub, hU_sub, hnot_null⟩
    refine ⟨fun i => hφ_sub _, fun i => hU_sub _, fun hnull => hnot_null ?_⟩
    exact closedCurveIsNullHomotopicIn_of_homotopic
      (concatLoop_rotateChain_homotopic hn k γ hmatch) hnull
  have hGood_nonconst : ∀ {γ hmatch z}, GoodChain n hn γ hmatch z →
      ∀ i : Fin n, ¬ (∀ t : unitInterval, γ i t = γ i 0) := by
    intro γ hmatch z hgood i hconst
    have hrot := hGood_rotate (i.1 + 1) hgood
    let γ_r := rotateChain hn (i.1 + 1) γ
    let hmatch_r := rotateChain_match hn (i.1 + 1) γ hmatch
    let z_r : Fin n → S := fun j => z ⟨(j.1 + (i.1 + 1)) % n, Nat.mod_lt _ hn⟩
    have hlast_eq : (⟨(n - 1 + (i.1 + 1)) % n, Nat.mod_lt _ hn⟩ : Fin n) = i := by
      ext
      simp only [show n - 1 + (i.1 + 1) = i.1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    have hconst_r : ∀ t : unitInterval, γ_r ⟨n - 1, by omega⟩ t = γ_r ⟨0, hn⟩ 0 := by
      intro t
      have h1 : γ_r ⟨n - 1, by omega⟩ t = γ i t := by
        dsimp [γ_r, rotateChain]; rw [hlast_eq]
      have h1' : γ_r ⟨n - 1, by omega⟩ 1 = γ i 1 := by
        dsimp [γ_r, rotateChain]; rw [hlast_eq]
      have h3 : γ_r ⟨n - 1, by omega⟩ 1 = γ_r ⟨0, hn⟩ 0 := by
        have hm := hmatch_r ⟨n - 1, by omega⟩
        dsimp [finNext] at hm
        have hmod : (n - 1 + 1) % n = 0 := by rw [show n - 1 + 1 = n by omega, Nat.mod_self]
        simpa [hmod] using hm
      rw [h1, hconst t, ← hconst 1, ← h1', h3]
    have hhom_drop := concatLoop_drop_last_const (by omega : 2 ≤ n) γ_r hmatch_r hconst_r
    have hn' : 0 < n - 1 := by omega
    refine hn_min (n - 1) (by omega) ⟨hn', dropLastChain γ_r,
      dropLastChain_match (by omega) γ_r hmatch_r hconst_r, fun j => z_r ⟨j.1, by omega⟩,
      fun j => hrot.1 ⟨j.1, by omega⟩, fun j => hrot.2.1 ⟨j.1, by omega⟩, fun hnull => hrot.2.2 ?_⟩
    exact closedCurveIsNullHomotopicIn_of_homotopic hhom_drop hnull
  have hGood_ends_ne : ∀ {γ hmatch z}, GoodChain n hn γ hmatch z →
      ∀ i : Fin n, γ i 0 ≠ γ i 1 := by
    intro γ hmatch z hgood i heq
    let c_i : C(unitInterval, S) := ContinuousMap.const unitInterval (γ i 0)
    have hc_i_W : range c_i ⊆ W (z i) := by
      rintro _ ⟨_, rfl⟩; exact hU_sub_W (z i) (hgood.2.1 i (mem_range_self 0))
    let γ' : Fin n → C(unitInterval, S) := fun m => if m = i then c_i else γ m
    have hmatch' : ∀ m : Fin n, γ' m 1 = γ' (finNext hn m) 0 := by
      intro m
      dsimp [γ', c_i]
      by_cases hm : m = i
      · subst hm
        by_cases hnext : finNext hn m = m
        · simp only [↓reduceIte, hnext]; rfl
        · simp only [↓reduceIte, hnext, ContinuousMap.const_apply]
          exact heq.trans (hmatch m)
      · by_cases hnext : finNext hn m = i
        · simp only [hm, hnext, ↓reduceIte, ContinuousMap.const_apply]
          rw [← hnext, ← hmatch m]
        · simp only [hm, hnext, ↓reduceIte, hmatch m]
    let H_i : C(unitInterval × unitInterval, S) :=
      ⟨fun p => pt (z i) (γ i p.1) (c_i p.1) p.2,
        hpt_cont (z i) (γ i) c_i ((hgood.2.1 i).trans (hU_sub_W (z i))) hc_i_W⟩
    let H : Fin n → C(unitInterval × unitInterval, S) := fun m =>
      if m = i then H_i else ⟨fun p => γ m p.1, (γ m).continuous.comp continuous_fst⟩
    have hhom : ClosedCurvesHomotopicIn univ (concatLoop hn γ hmatch) (concatLoop hn γ' hmatch') := by
      refine concatLoop_homotopic hn γ γ' hmatch hmatch' H (fun _ _ => mem_univ _)
        (fun m t => ?_) (fun m t => ?_) (fun m s => ?_)
      · dsimp [H]
        by_cases hm : m = i
        · subst hm
          simp only [↓reduceIte, H_i]
          exact hpt0 (z m) _ (hU_sub_W (z m) (hgood.2.1 m (mem_range_self t))) _
            (hc_i_W (mem_range_self t))
        · simp only [hm, ↓reduceIte]; rfl
      · dsimp [H, γ']
        by_cases hm : m = i
        · subst hm
          simp only [↓reduceIte, H_i]
          exact hpt1 (z m) _ (hU_sub_W (z m) (hgood.2.1 m (mem_range_self t))) _
            (hc_i_W (mem_range_self t))
        · simp only [hm, ↓reduceIte]; rfl
      · dsimp [H]
        have hne_next : finNext hn i ≠ i := by
          intro hnext
          have := congrArg Fin.val hnext
          dsimp [finNext] at this
          by_cases hlast : i.1 + 1 = n
          · rw [hlast, Nat.mod_self] at this; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at this; omega
        by_cases hm : m = i
        · subst hm
          simp only [↓reduceIte, hne_next, H_i, c_i]
          show pt (z m) (γ m 1) (γ m 0) s = γ (finNext hn m) 0
          rw [← heq, hpt_diag (z m) _ (hU_sub_W (z m) (hgood.2.1 m (mem_range_self 0))) s,
            heq, hmatch m]
        · by_cases hnext : finNext hn m = i
          · simp only [hm, hnext, ↓reduceIte, H_i, c_i]
            show γ m 1 = pt (z i) (γ i 0) (γ i 0) s
            rw [hpt_diag (z i) _ (hU_sub_W (z i) (hgood.2.1 i (mem_range_self 0))) s,
              ← hnext, hmatch m]
          · simp only [hm, hnext, ↓reduceIte]; exact hmatch m
    have hgood' : GoodChain n hn γ' hmatch' z := by
      refine ⟨fun m => ?_, fun m => ?_, fun hnull => hgood.2.2
        (closedCurveIsNullHomotopicIn_of_homotopic hhom hnull)⟩
      · dsimp [γ']; split_ifs with hm
        · rintro _ ⟨_, rfl⟩; exact hgood.1 i (mem_range_self 0)
        · exact hgood.1 m
      · dsimp [γ']; split_ifs with hm
        · subst hm; rintro _ ⟨_, rfl⟩; exact hgood.2.1 m (mem_range_self 0)
        · exact hgood.2.1 m
    refine hGood_nonconst hgood' i (fun t => ?_)
    dsimp [γ']; simp only [↓reduceIte, c_i, ContinuousMap.const_apply]
  have hGood_nonadj_disj : ∀ {γ hmatch z}, GoodChain n hn γ hmatch z →
      ∀ (i j : Fin n), j ≠ i → j ≠ finNext hn i → i ≠ finNext hn j →
        ∀ s t : unitInterval, γ i s ≠ γ j t := by
    intro γ hmatch z hgood i j hji hj_next hi_next s t heq
    have hrot := hGood_rotate i.1 hgood
    let γ_r := rotateChain hn i.1 γ
    let hmatch_r := rotateChain_match hn i.1 γ hmatch
    let z_r : Fin n → S := fun k => z ⟨(k.1 + i.1) % n, Nat.mod_lt _ hn⟩
    let d : ℕ := (j.1 + n - i.1) % n
    have hd_lt : d < n := Nat.mod_lt _ hn
    let j' : Fin n := ⟨d, hd_lt⟩
    have hj'_val : (d + i.1) % n = j.1 := by
      dsimp [d]
      rw [Nat.mod_add_mod, show j.1 + n - i.1 + i.1 = j.1 + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
    have hd_ge2 : 2 ≤ d := by
      by_contra hlt2
      have h01 : d = 0 ∨ d = 1 := by omega
      rcases h01 with hd0 | hd1
      · rw [hd0, zero_add, Nat.mod_eq_of_lt i.2] at hj'_val
        exact hji (Fin.ext hj'_val.symm)
      · rw [hd1, add_comm 1 i.1] at hj'_val
        exact hj_next (Fin.ext hj'_val.symm)
    have hd_le : d + 2 ≤ n := by
      by_contra hgt
      have hd_n1 : d = n - 1 := by omega
      have h1 : (j.1 + 1) % n = i.1 := by
        have h2 : (d + 1 + i.1) % n = (j.1 + 1) % n := by
          rw [show d + 1 + i.1 = d + i.1 + 1 by omega, ← Nat.mod_add_mod, hj'_val]
        rw [hd_n1, show n - 1 + 1 + i.1 = i.1 + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt i.2] at h2
        exact h2.symm
      exact hi_next (Fin.ext h1.symm)
    have heq_r : γ_r ⟨0, hn⟩ s = γ_r j' t := by
      dsimp [γ_r, rotateChain, j']
      simp only [zero_add, Nat.mod_eq_of_lt i.2, hj'_val]
      exact heq
    have hnull₁ : ClosedCurveIsNullHomotopicIn univ
        (concatLoop (by omega : 0 < d + 1) (splitChain₁ hn γ_r j' s t)
          (splitChain₁_match hn γ_r hmatch_r j' hd_ge2 s t heq_r)) := by
      by_contra hnot₁
      refine hn_min (d + 1) (by omega) ⟨by omega, splitChain₁ hn γ_r j' s t,
        splitChain₁_match hn γ_r hmatch_r j' hd_ge2 s t heq_r,
        fun k => if k.1 = 0 then z_r ⟨0, hn⟩ else if hkj : k.1 < d then z_r ⟨k.1, by omega⟩ else z_r j',
        fun k => ?_, fun k => ?_, hnot₁⟩
      · dsimp [splitChain₁]; split_ifs with hk0 hkj
        · exact (range_subPathSeg_subset _ _ _).trans (hrot.1 ⟨0, hn⟩)
        · exact hrot.1 ⟨k.1, by omega⟩
        · exact (range_subPathSeg_subset _ _ _).trans (hrot.1 j')
      · dsimp [splitChain₁]; split_ifs with hk0 hkj
        · exact (range_subPathSeg_subset _ _ _).trans (hrot.2.1 ⟨0, hn⟩)
        · exact hrot.2.1 ⟨k.1, by omega⟩
        · exact (range_subPathSeg_subset _ _ _).trans (hrot.2.1 j')
    have hnull₂ : ClosedCurveIsNullHomotopicIn univ
        (concatLoop (by omega : 0 < n - d + 1) (splitChain₂ hn γ_r j' s t)
          (splitChain₂_match hn γ_r hmatch_r j' hd_le s t heq_r)) := by
      by_contra hnot₂
      refine hn_min (n - d + 1) (by omega) ⟨by omega, splitChain₂ hn γ_r j' s t,
        splitChain₂_match hn γ_r hmatch_r j' hd_le s t heq_r,
        fun k => if k.1 = 0 then z_r j' else if hkn : k.1 < n - d then z_r ⟨d + k.1, by omega⟩ else z_r ⟨0, hn⟩,
        fun k => ?_, fun k => ?_, hnot₂⟩
      · dsimp [splitChain₂, j']; split_ifs with hk0 hkn
        · exact (range_subPathSeg_subset _ _ _).trans (hrot.1 j')
        · exact hrot.1 ⟨d + k.1, by omega⟩
        · exact (range_subPathSeg_subset _ _ _).trans (hrot.1 ⟨0, hn⟩)
      · dsimp [splitChain₂, j']; split_ifs with hk0 hkn
        · exact (range_subPathSeg_subset _ _ _).trans (hrot.2.1 j')
        · exact hrot.2.1 ⟨d + k.1, by omega⟩
        · exact (range_subPathSeg_subset _ _ _).trans (hrot.2.1 ⟨0, hn⟩)
    exact hrot.2.2
      (nullHomotopic_of_split_nonadjacent hn γ_r hmatch_r j' hd_ge2 hd_le s t heq_r hnull₁ hnull₂)
  have hinj_ex : ∀ i : Fin n, ∃ e : C(unitInterval, S),
      Injective e ∧ e 0 = γ₀ i 0 ∧ e 1 = γ₀ i 1 ∧ range e ⊆ range (γ₀ i) := by
    intro i
    obtain ⟨e, he_cont, he_inj, he0, he1, he_sub⟩ :=
      exists_arc_of_path (γ₀ i).continuous (hGood_ends_ne hγ₀_good i)
    exact ⟨⟨e, he_cont⟩, he_inj, he0, he1, he_sub⟩
  choose γ₁ hγ₁_inj hγ₁_0 hγ₁_1 hγ₁_sub using hinj_ex
  have hmatch₁ : ∀ i : Fin n, γ₁ i 1 = γ₁ (finNext hn i) 0 := by
    intro i; rw [hγ₁_1, hγ₁_0, hmatch₀]
  have hγ₁_good : GoodChain n hn γ₁ hmatch₁ z₀ := by
    refine ⟨fun i => (hγ₁_sub i).trans (hγ₀_good.1 i),
      fun i => (hγ₁_sub i).trans (hγ₀_good.2.1 i), fun hnull => hγ₀_good.2.2 ?_⟩
    let H : Fin n → C(unitInterval × unitInterval, S) := fun i =>
      ⟨fun p => pt (z₀ i) (γ₀ i p.1) (γ₁ i p.1) p.2,
        hpt_cont (z₀ i) (γ₀ i) (γ₁ i) ((hγ₀_good.2.1 i).trans (hU_sub_W (z₀ i)))
          ((hγ₁_sub i).trans ((hγ₀_good.2.1 i).trans (hU_sub_W (z₀ i))))⟩
    refine closedCurveIsNullHomotopicIn_of_homotopic
      (concatLoop_homotopic hn γ₀ γ₁ hmatch₀ hmatch₁ H (fun _ _ => mem_univ _)
        (fun i t => hpt0 (z₀ i) _ (hU_sub_W (z₀ i) (hγ₀_good.2.1 i (mem_range_self t))) _
          (hU_sub_W (z₀ i) (hγ₀_good.2.1 i (hγ₁_sub i (mem_range_self t)))))
        (fun i t => hpt1 (z₀ i) _ (hU_sub_W (z₀ i) (hγ₀_good.2.1 i (mem_range_self t))) _
          (hU_sub_W (z₀ i) (hγ₀_good.2.1 i (hγ₁_sub i (mem_range_self t)))))
        (fun i s => ?_)) hnull
    show pt (z₀ i) (γ₀ i 1) (γ₁ i 1) s = pt (z₀ (finNext hn i)) (γ₀ (finNext hn i) 0) (γ₁ (finNext hn i) 0) s
    rw [hγ₁_1, hpt_diag (z₀ i) _ (hU_sub_W (z₀ i) (hγ₀_good.2.1 i (mem_range_self 1))) s,
      hγ₁_0, hpt_diag (z₀ (finNext hn i)) _ (hU_sub_W _ (hγ₀_good.2.1 _ (mem_range_self 0))) s, hmatch₀]
  have htrim : ∀ m : ℕ, m ≤ n →
      ∃ (γ : Fin n → C(unitInterval, S)) (hmatch : ∀ i, γ i 1 = γ (finNext hn i) 0),
        GoodChain n hn γ hmatch z₀ ∧
        (∀ i : Fin n, Injective (γ i)) ∧
        (∀ k : Fin n, k.1 < m → ∀ s t : unitInterval, γ k s = γ (finNext hn k) t → s = 1 ∧ t = 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨γ₁, hmatch₁, hγ₁_good, hγ₁_inj, fun k hk => absurd hk (Nat.not_lt_zero k.1)⟩
    | succ m ih =>
      intro hm_le
      obtain ⟨γ, hmatch, hgood, hinj, hadj⟩ := ih (by omega)
      let i : Fin n := ⟨m, hm_le⟩
      let i' : Fin n := finNext hn i
      have hii' : i' ≠ i := by
        intro heq
        have := congrArg Fin.val heq
        dsimp [i, i', finNext] at this
        by_cases hlast : m + 1 = n
        · rw [hlast, Nat.mod_self] at this; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at this; omega
      let Pre : Set unitInterval := (γ i) ⁻¹' range (γ i')
      have hPre_closed : IsClosed Pre :=
        (isCompact_range (γ i').continuous).isClosed.preimage (γ i).continuous
      have h1_mem : (1 : unitInterval) ∈ Pre := ⟨0, (hmatch i).symm⟩
      let s₀ : unitInterval := sInf Pre
      have hs₀_mem : s₀ ∈ Pre := hPre_closed.csInf_mem ⟨1, h1_mem⟩ (OrderBot.bddBelow Pre)
      have hs₀_le : ∀ s ∈ Pre, s₀ ≤ s := fun s hs => csInf_le (OrderBot.bddBelow Pre) hs
      obtain ⟨t₀, ht₀⟩ : ∃ t₀ : unitInterval, γ i' t₀ = γ i s₀ := hs₀_mem
      let γ_i : C(unitInterval, S) := subPathSeg (γ i) 0 s₀
      let γ_i' : C(unitInterval, S) := subPathSeg (γ i') t₀ 1
      let γ' : Fin n → C(unitInterval, S) := fun k =>
        if k = i then γ_i
        else if k = i' then γ_i'
        else γ k
      have hi'_next : finNext hn i' ≠ i := by
        intro heq
        have := congrArg Fin.val heq
        dsimp [i, i', finNext] at this
        rw [Nat.mod_add_mod] at this
        by_cases h1 : m + 1 + 1 < n
        · rw [Nat.mod_eq_of_lt h1] at this; omega
        · have hsub : m + 1 + 1 = m + 2 - n + n := by omega
          have h2 : (m + 1 + 1) % n = m + 2 - n := by
            conv_lhs => rw [hsub, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega : m + 2 - n < n)
          rw [h2] at this; omega
      have hnext_ne_i' : finNext hn i' ≠ i' := by
        intro heq
        have := congrArg Fin.val heq
        dsimp [finNext] at this
        by_cases hlast : i'.1 + 1 = n
        · rw [hlast, Nat.mod_self] at this; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at this; omega
      have hmatch' : ∀ k : Fin n, γ' k 1 = γ' (finNext hn k) 0 := by
        intro k
        dsimp [γ', γ_i, γ_i']
        by_cases hk_i : k = i
        · subst hk_i
          change (if i = i then subPathSeg (γ i) 0 s₀ else if i = i' then subPathSeg (γ i') t₀ 1 else γ i) 1 =
            (if i' = i then subPathSeg (γ i) 0 s₀ else if i' = i' then subPathSeg (γ i') t₀ 1 else γ i') 0
          simp only [↓reduceIte, hii', subPathSeg_one, subPathSeg_zero, ht₀]
        · by_cases hk_i' : k = i'
          · subst hk_i'
            simp only [hk_i, ↓reduceIte, hi'_next, hnext_ne_i', subPathSeg_one, hmatch i']
          · simp only [hk_i, hk_i', ↓reduceIte]
            by_cases hnext_i : finNext hn k = i
            · rw [hnext_i]
              simp only [↓reduceIte, subPathSeg_zero, ← hnext_i, hmatch k]
            · have hnext_k_ne_i' : finNext hn k ≠ i' := fun h =>
                hk_i ((finPrev_finNext hn k).symm.trans (by rw [h]; exact finPrev_finNext hn i))
              simp only [hnext_i, hnext_k_ne_i', ↓reduceIte, hmatch k]
      have hU_nonempty : (U (z₀ i) ∩ U (z₀ i')).Nonempty :=
        ⟨γ i 1, hgood.2.1 i (mem_range_self 1), by rw [hmatch i]; exact hgood.2.1 i' (mem_range_self 0)⟩
      obtain ⟨w, _, hUU_W⟩ := hU_pair (z₀ i) (z₀ i') hU_nonempty
      have hγi_W : range (γ i) ⊆ W w := (hgood.2.1 i).trans (subset_union_left.trans hUU_W)
      have hγi'_W : range (γ i') ⊆ W w := (hgood.2.1 i').trans (subset_union_right.trans hUU_W)
      have hγ_i_W : range γ_i ⊆ W w := (range_subPathSeg_subset _ _ _).trans hγi_W
      have hγ_i'_W : range γ_i' ⊆ W w := (range_subPathSeg_subset _ _ _).trans hγi'_W
      have hγ'_sub : ∀ k : Fin n, range (γ' k) ⊆ range (γ k) := by
        intro k; dsimp [γ', γ_i, γ_i']; split_ifs with h1 h2
        · subst h1; exact range_subPathSeg_subset _ _ _
        · subst h2; exact range_subPathSeg_subset _ _ _
        · exact Subset.rfl
      let H_i : C(unitInterval × unitInterval, S) :=
        ⟨fun p => pt w (γ i p.1) (γ_i p.1) p.2, hpt_cont w (γ i) γ_i hγi_W hγ_i_W⟩
      let H_i' : C(unitInterval × unitInterval, S) :=
        ⟨fun p => pt w (γ i' p.1) (γ_i' p.1) p.2, hpt_cont w (γ i') γ_i' hγi'_W hγ_i'_W⟩
      let H : Fin n → C(unitInterval × unitInterval, S) := fun k =>
        if k = i then H_i
        else if k = i' then H_i'
        else ⟨fun p => γ k p.1, (γ k).continuous.comp continuous_fst⟩
      have hhom : ClosedCurvesHomotopicIn univ (concatLoop hn γ hmatch) (concatLoop hn γ' hmatch') := by
        refine concatLoop_homotopic hn γ γ' hmatch hmatch' H (fun _ _ => mem_univ _)
          (fun k t => ?_) (fun k t => ?_) (fun k s => ?_)
        · dsimp [H]
          by_cases hk_i : k = i
          · subst hk_i; simp only [↓reduceIte, H_i]
            exact hpt0 w _ (hγi_W (mem_range_self t)) _ (hγ_i_W (mem_range_self t))
          · by_cases hk_i' : k = i'
            · subst hk_i'; simp only [hk_i, ↓reduceIte, H_i']
              exact hpt0 w _ (hγi'_W (mem_range_self t)) _ (hγ_i'_W (mem_range_self t))
            · simp only [hk_i, hk_i', ↓reduceIte]; rfl
        · dsimp [H, γ']
          by_cases hk_i : k = i
          · subst hk_i; simp only [↓reduceIte, H_i]
            exact hpt1 w _ (hγi_W (mem_range_self t)) _ (hγ_i_W (mem_range_self t))
          · by_cases hk_i' : k = i'
            · subst hk_i'; simp only [hk_i, ↓reduceIte, H_i']
              exact hpt1 w _ (hγi'_W (mem_range_self t)) _ (hγ_i'_W (mem_range_self t))
            · simp only [hk_i, hk_i', ↓reduceIte]; rfl
        · dsimp [H]
          by_cases hk_i : k = i
          · subst hk_i
            change (if i = i then H_i else if i = i' then H_i' else _) (1, s) =
              (if i' = i then H_i else if i' = i' then H_i' else _) (0, s)
            simp only [↓reduceIte, hii', H_i, H_i']
            show pt w (γ i 1) (γ_i 1) s = pt w (γ i' 0) (γ_i' 0) s
            rw [hmatch i]
            dsimp [γ_i, γ_i']
            rw [subPathSeg_one, subPathSeg_zero, ht₀]
          · by_cases hk_i' : k = i'
            · subst hk_i'
              simp only [hk_i, ↓reduceIte, hi'_next, hnext_ne_i', H_i', γ_i']
              show pt w (γ i' 1) (subPathSeg (γ i') t₀ 1 1) s = γ (finNext hn i') 0
              rw [subPathSeg_one, hpt_diag w _ (hγi'_W (mem_range_self 1)) s, hmatch i']
            · simp only [hk_i, hk_i', ↓reduceIte]
              by_cases hnext_i : finNext hn k = i
              · simp only [hnext_i, ↓reduceIte, H_i, γ_i]
                show γ k 1 = pt w (γ i 0) (subPathSeg (γ i) 0 s₀ 0) s
                rw [subPathSeg_zero, hpt_diag w _ (hγi_W (mem_range_self 0)) s, ← hnext_i, hmatch k]
              · have hnext_k_ne_i' : finNext hn k ≠ i' := fun h =>
                  hk_i ((finPrev_finNext hn k).symm.trans (by rw [h]; exact finPrev_finNext hn i))
                simp only [hnext_i, hnext_k_ne_i', ↓reduceIte]
                exact hmatch k
      have hgood' : GoodChain n hn γ' hmatch' z₀ :=
        ⟨fun k => (hγ'_sub k).trans (hgood.1 k),
         fun k => (hγ'_sub k).trans (hgood.2.1 k),
         fun hnull => hgood.2.2 (closedCurveIsNullHomotopicIn_of_homotopic hhom hnull)⟩
      have hs₀_pos : (0 : ℝ) < (s₀ : ℝ) := by
        refine lt_of_le_of_ne s₀.2.1 fun h0 => ?_
        have hs₀_eq : s₀ = 0 := Subtype.ext h0.symm
        refine hGood_nonconst hgood' i (fun u => ?_)
        dsimp [γ', γ_i]; simp only [↓reduceIte, hs₀_eq, subPathSeg_self]
      have ht₀_lt1 : (t₀ : ℝ) < 1 := by
        refine lt_of_le_of_ne t₀.2.2 fun h1 => ?_
        have ht₀_eq : t₀ = 1 := Subtype.ext h1
        refine hGood_nonconst hgood' i' (fun u => ?_)
        dsimp [γ', γ_i']; simp only [hii', ↓reduceIte, ht₀_eq, subPathSeg_self]
      have hinj' : ∀ k : Fin n, Injective (γ' k) := by
        intro k; dsimp [γ', γ_i, γ_i']; split_ifs with h1 h2
        · subst h1; exact injective_subPathSeg (hinj i) hs₀_pos
        · subst h2; exact injective_subPathSeg (hinj i') ht₀_lt1
        · exact hinj k
      refine ⟨γ', hmatch', hgood', hinj', fun k hk u v huv => ?_⟩
      by_cases hk_eq_m : k.1 = m
      · have hki : k = i := Fin.ext hk_eq_m
        subst hki
        have huv_orig : γ' i u = γ' i' v := huv
        have hγ'i_u : γ' i u = γ i ⟨(1 - (u : ℝ)) * 0 + (u : ℝ) * (s₀ : ℝ),
            by nlinarith [u.2.1, u.2.2, s₀.2.1], by nlinarith [u.2.1, u.2.2, s₀.2.2]⟩ := by
          dsimp [γ', γ_i]; simp only [↓reduceIte]; rfl
        have hγ'i'_v : γ' i' v = γ i' ⟨(1 - (v : ℝ)) * (t₀ : ℝ) + (v : ℝ) * 1,
            by nlinarith [v.2.1, v.2.2, t₀.2.1], by nlinarith [v.2.1, v.2.2, t₀.2.2]⟩ := by
          dsimp [γ', γ_i']; simp only [hii', ↓reduceIte]; rfl
        rw [hγ'i_u, hγ'i'_v] at huv
        have hmem_Pre : (⟨(1 - (u : ℝ)) * 0 + (u : ℝ) * (s₀ : ℝ),
            by nlinarith [u.2.1, u.2.2, s₀.2.1], by nlinarith [u.2.1, u.2.2, s₀.2.2]⟩ : unitInterval) ∈ Pre :=
          ⟨_, huv.symm⟩
        have hle_s₀ : (s₀ : ℝ) ≤ (1 - (u : ℝ)) * 0 + (u : ℝ) * (s₀ : ℝ) := hs₀_le _ hmem_Pre
        have hu1 : u = 1 := by
          ext; change (u : ℝ) = 1
          nlinarith [u.2.2]
        rw [hu1, hmatch' i] at huv_orig
        exact ⟨hu1, hinj' i' huv_orig.symm⟩
      · have hk_lt_m : k.1 < m := by omega
        have hki : k ≠ i := fun h => hk_eq_m (congrArg Fin.val h)
        have hnext_ne_i' : finNext hn k ≠ i' := fun h =>
          hki ((finPrev_finNext hn k).symm.trans (by rw [h]; exact finPrev_finNext hn i))
        let paramMap : Fin n → unitInterval → unitInterval := fun q u =>
          if q = i then
            ⟨(1 - (u : ℝ)) * 0 + (u : ℝ) * (s₀ : ℝ),
              by nlinarith [u.2.1, u.2.2, s₀.2.1], by nlinarith [u.2.1, u.2.2, s₀.2.2]⟩
          else if q = i' then
            ⟨(1 - (u : ℝ)) * (t₀ : ℝ) + (u : ℝ) * 1,
              by nlinarith [u.2.1, u.2.2, t₀.2.1], by nlinarith [u.2.1, u.2.2, t₀.2.2]⟩
          else u
        have hγ'_param : ∀ (q : Fin n) (u : unitInterval), γ' q u = γ q (paramMap q u) := by
          intro q u; dsimp [γ', γ_i, γ_i', paramMap]; split_ifs with h1 h2
          · subst h1; rfl
          · subst h2; rfl
          · rfl
        rw [hγ'_param k u, hγ'_param (finNext hn k) v] at huv
        obtain ⟨hu_p, hv_p⟩ := hadj k hk_lt_m (paramMap k u) (paramMap (finNext hn k) v) huv
        refine ⟨?_, ?_⟩
        · dsimp [paramMap] at hu_p
          by_cases hki' : k = i'
          · simp only [hki', hii', ↓reduceIte] at hu_p
            have hval := congrArg Subtype.val hu_p
            dsimp at hval
            ext; change (u : ℝ) = 1
            nlinarith [ht₀_lt1]
          · simp only [hki, hki', ↓reduceIte] at hu_p
            exact hu_p
        · dsimp [paramMap] at hv_p
          by_cases hni : finNext hn k = i
          · simp only [hni, ↓reduceIte] at hv_p
            have hval := congrArg Subtype.val hv_p
            dsimp at hval
            ext; change (v : ℝ) = 0
            nlinarith [hs₀_pos]
          · simp only [hni, hnext_ne_i', ↓reduceIte] at hv_p
            exact hv_p
  obtain ⟨γ, hmatch, hgood, hinj, hadj⟩ := htrim n le_rfl
  let ψ : C(Circle, S) := concatLoop hn γ hmatch
  have hψ_rep : ∀ z : Circle, ∃ (i : Fin n) (t : unitInterval),
      (t : ℝ) < 1 ∧ z = Circle.exp (2 * Real.pi * ((i.1 : ℝ) + (t : ℝ)) / (n : ℝ)) ∧
      ψ z = γ i t := by
    intro z
    obtain ⟨u₀, rfl⟩ := exists_unitInterval_exp z
    let u : unitInterval := if (u₀ : ℝ) = 1 then 0 else u₀
    have hu_lt1 : (u : ℝ) < 1 := by
      dsimp [u]; split_ifs with h1
      · exact zero_lt_one
      · exact lt_of_le_of_ne u₀.2.2 h1
    have hu_exp : Circle.exp (2 * Real.pi * (u₀ : ℝ)) = Circle.exp (2 * Real.pi * (u : ℝ)) := by
      dsimp [u]; split_ifs with h1
      · rw [h1, mul_one, Set.Icc.coe_zero, mul_zero, Circle.exp_two_pi, Circle.exp_zero]
      · rfl
    let y : ℝ := (u : ℝ) * (n : ℝ)
    have hy0 : 0 ≤ y := mul_nonneg u.2.1 (by positivity)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hy_lt : y < (n : ℝ) := by simpa [y] using mul_lt_of_lt_one_left hn_pos hu_lt1
    have hfl_nn : 0 ≤ ⌊y⌋ := Int.floor_nonneg.mpr hy0
    have hfl_lt : ⌊y⌋ < (n : ℤ) := by rw [Int.floor_lt]; exact_mod_cast hy_lt
    let i : Fin n := ⟨⌊y⌋.toNat, by omega⟩
    let t : unitInterval := unitFract y
    have ht_lt1 : (t : ℝ) < 1 := Int.fract_lt_one y
    have hi_eq : (i.1 : ℝ) + (t : ℝ) = y := by
      have hfl_eq : (i.1 : ℤ) = ⌊y⌋ := Int.toNat_of_nonneg hfl_nn
      show ((i.1 : ℤ) : ℝ) + Int.fract y = y
      rw [hfl_eq, Int.floor_add_fract]
    have hz_eq : Circle.exp (2 * Real.pi * (u₀ : ℝ)) =
        Circle.exp (2 * Real.pi * ((i.1 : ℝ) + (t : ℝ)) / (n : ℝ)) := by
      have hdiv : 2 * Real.pi * y / (n : ℝ) = 2 * Real.pi * (u : ℝ) := by
        dsimp [y]
        rw [← mul_assoc, mul_div_cancel_right₀ _ (ne_of_gt hn_pos)]
      rw [hu_exp, hi_eq, hdiv]
    refine ⟨i, t, ht_lt1, hz_eq, ?_⟩
    rw [hz_eq]
    exact concatLoop_exp_piece hn γ hmatch i t
  have hψ_inj : Injective ψ := by
    intro z₁ z₂ heq
    obtain ⟨i₁, t₁, ht₁_lt, rfl, hψ₁⟩ := hψ_rep z₁
    obtain ⟨i₂, t₂, ht₂_lt, rfl, hψ₂⟩ := hψ_rep z₂
    rw [hψ₁, hψ₂] at heq
    by_cases hi12 : i₂ = i₁
    · subst hi12
      rw [hinj _ heq]
    · by_cases hnext1 : i₂ = finNext hn i₁
      · subst hnext1
        obtain ⟨ht₁_1, _⟩ := hadj i₁ i₁.2 t₁ t₂ heq
        exact absurd (congrArg Subtype.val ht₁_1) (ne_of_lt ht₁_lt)
      · by_cases hnext2 : i₁ = finNext hn i₂
        · subst hnext2
          obtain ⟨ht₂_1, _⟩ := hadj i₂ i₂.2 t₂ t₁ heq.symm
          exact absurd (congrArg Subtype.val ht₂_1) (ne_of_lt ht₂_lt)
        · exact absurd heq (hGood_nonadj_disj hgood i₁ i₂ hi12 hnext1 hnext2 t₁ t₂)
  have hψ_emb : IsEmbedding ψ := (ψ.continuous.isClosedEmbedding hψ_inj).isEmbedding
  let e_ψ : Circle ≃ₜ range ψ := hψ_emb.toHomeomorph
  refine ⟨range ψ, ⟨e_ψ⟩, ?_, ?_⟩
  · rw [range_concatLoop]
    exact iUnion_subset fun i => hgood.1 i
  · rintro ⟨φ_F, c, hc, H, hH_mem, hH0, hH1⟩
    let α : Circle ≃ₜ Circle := e_ψ.trans φ_F.symm
    let H' : C(Circle × unitInterval, S) :=
      H.comp ⟨fun p => (α p.1, p.2), (α.continuous.comp continuous_fst).prodMk continuous_snd⟩
    refine hgood.2.2 ⟨c, hc, H', fun p => hH_mem _, fun z => ?_, fun z => hH1 (α z)⟩
    show H (α z, 0) = ψ z
    rw [hH0 (α z)]
    have hα : φ_F (α z) = e_ψ z := φ_F.apply_symm_apply (e_ψ z)
    exact congrArg Subtype.val hα
end GraphMinor.GM07
end
section
namespace GraphMinor.GM07
open Set Function Topology Metric unitInterval Classical
open GraphMinor.Surface GraphMinor.GM11

variable {S : Type} [TopologicalSpace S]
private theorem isFlat_of_forall_isNullHomotopicOArc' (hS : IsSurface S) {Z : Set S}
    (h : ∀ F : Set S, F ⊆ Z → IsOArc F → IsNullHomotopicOArc F) :
    IsFlat Z := by
  intro φ hφZ
  by_contra hnot
  obtain ⟨F, hF_oarc, hF_range, hF_not_null⟩ := nonNullHomotopicOArc_in_curve hS φ hnot
  exact hF_not_null (h F (hF_range.trans hφZ) hF_oarc)
private theorem isNullHomotopicOArc_of_isFlat' {Y F : Set S} (hY : IsFlat Y) (hFY : F ⊆ Y)
    (hF : IsOArc F) : IsNullHomotopicOArc F := by
  obtain ⟨φ⟩ := hF
  refine ⟨φ, hY ⟨fun x => (φ x).1, continuous_subtype_val.comp φ.continuous⟩ ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hFY (φ x).2
private theorem isArcConnected_iff_joinedIn' [T2Space S] {Z : Set S} :
    IsArcConnected Z ↔ ∀ a ∈ Z, ∀ b ∈ Z, JoinedIn Z a b := by
  constructor
  · intro h a ha b hb
    rcases eq_or_ne a b with rfl | hne
    · exact JoinedIn.refl ha
    · obtain ⟨L, hLZ, f, hf0, hf1⟩ := h a ha b hb hne
      let p : Path a b :=
        { toContinuousMap := ⟨fun t => (f t).1, continuous_subtype_val.comp f.continuous⟩
          source' := hf0
          target' := hf1 }
      exact ⟨p, fun t => hLZ (f t).2⟩
  · intro h a ha b hb hne
    obtain ⟨γ, hγ⟩ := h a ha b hb
    obtain ⟨e, he_cont, he_inj, he0, he1, he_sub⟩ :=
      exists_arc_of_path γ.continuous (by simpa [γ.source, γ.target] using hne)
    have he_emb : IsEmbedding e := (he_cont.isClosedEmbedding he_inj).isEmbedding
    refine ⟨range e, ?_, he_emb.toHomeomorph, he0.trans γ.source, he1.trans γ.target⟩
    intro x hx
    obtain ⟨t, rfl⟩ := he_sub hx
    exact hγ t
private theorem IsPathConnected.isArcConnected' [T2Space S] {Z : Set S} (hZ : IsPathConnected Z) :
    IsArcConnected Z :=
  isArcConnected_iff_joinedIn'.mpr fun _ ha _ hb => hZ.joinedIn _ ha _ hb
private theorem arcComponentsIn_eq_image_pathComponentIn' (Z : Set S) :
    arcComponentsIn Z = (pathComponentIn Z) '' Z := by
  ext C
  constructor
  · rintro ⟨⟨x, hxC⟩, hCZ, hC_pc, hC_max⟩
    have hxZ : x ∈ Z := hCZ hxC
    refine ⟨x, hxZ, ?_⟩
    exact hC_max (pathComponentIn Z x) pathComponentIn_subset (isPathConnected_pathComponentIn hxZ)
      (hC_pc.subset_pathComponentIn hxC hCZ)
  · rintro ⟨x, hxZ, rfl⟩
    exact pathComponentIn_mem_arcComponentsIn hxZ
private theorem arcComponentsIn_finite_of_isSolid' (hS : IsSurface S) {Z : Set S} (hZ : IsSolid Z) :
    (arcComponentsIn Z).Finite := by
  have : CompactSpace S := hS.1
  have : T2Space S := hS.2.1
  have hZ_compact : IsCompact Z := hZ.2.isCompact
  have hex : ∀ z : S, ∃ A : Set S, IsOpen A ∧ z ∈ A ∧ (z ∈ Z → IsArcConnected (Z ∩ A)) := by
    intro z
    by_cases hz : z ∈ Z
    · obtain ⟨A, _, hzA, hA_open, hZA_arc⟩ := hZ.1 z hz univ isOpen_univ (mem_univ z)
      exact ⟨A, hA_open, hzA, fun _ => hZA_arc⟩
    · exact ⟨univ, isOpen_univ, mem_univ z, fun hz' => absurd hz' hz⟩
  choose A hA_open hzA hZA_arc using hex
  have hcov : Z ⊆ ⋃ z ∈ Z, A z := fun z hz => mem_iUnion₂.mpr ⟨z, hz, hzA z⟩
  obtain ⟨t, htZ, ht_fin, ht_cov⟩ :=
    hZ_compact.elim_finite_subcover_image (fun z _ => hA_open z) hcov
  rw [arcComponentsIn_eq_image_pathComponentIn']
  refine (ht_fin.image (pathComponentIn Z)).subset ?_
  rintro _ ⟨y, hyZ, rfl⟩
  obtain ⟨z, hzt, hyAz⟩ := mem_iUnion₂.mp (ht_cov hyZ)
  have hzZ : z ∈ Z := htZ hzt
  have hj : JoinedIn (Z ∩ A z) z y :=
    isArcConnected_iff_joinedIn'.mp (hZA_arc z hzZ) z ⟨hzZ, hzA z⟩ y ⟨hyZ, hyAz⟩
  have hjZ : JoinedIn Z z y := hj.mono inter_subset_left
  exact ⟨z, hzt, (pathComponentIn_congr hjZ).symm⟩
theorem isClosed_pathComponentIn_and_sdiff_of_isSolid (hS : IsSurface S) {Z : Set S}
    (hZ : IsSolid Z) {z₀ : S} :
    IsClosed (pathComponentIn Z z₀) ∧ IsClosed (Z \ pathComponentIn Z z₀) := by
  have : T2Space S := hS.2.1
  set A : Set S := pathComponentIn Z z₀
  set B : Set S := Z \ A
  have hA_sub : A ⊆ Z := pathComponentIn_subset
  have hA_open_in_Z : ∀ x ∈ A, ∃ C : Set S, IsOpen C ∧ x ∈ C ∧ Z ∩ C ⊆ A := by
    intro x hxA
    obtain ⟨C, _, hxC, hC_open, hZC_arc⟩ := hZ.1 x (hA_sub hxA) univ isOpen_univ (mem_univ x)
    refine ⟨C, hC_open, hxC, fun y hy => ?_⟩
    have hj : JoinedIn (Z ∩ C) x y :=
      isArcConnected_iff_joinedIn'.mp hZC_arc x ⟨hA_sub hxA, hxC⟩ y hy
    exact JoinedIn.trans hxA (hj.mono inter_subset_left)
  have hB_open_in_Z : ∀ x ∈ B, ∃ C : Set S, IsOpen C ∧ x ∈ C ∧ Z ∩ C ⊆ B := by
    intro x hxB
    obtain ⟨C, _, hxC, hC_open, hZC_arc⟩ := hZ.1 x hxB.1 univ isOpen_univ (mem_univ x)
    refine ⟨C, hC_open, hxC, fun y hy => ⟨hy.1, fun hyA => hxB.2 ?_⟩⟩
    have hj : JoinedIn (Z ∩ C) y x :=
      isArcConnected_iff_joinedIn'.mp hZC_arc y hy x ⟨hxB.1, hxC⟩
    exact JoinedIn.trans hyA (hj.mono inter_subset_left)
  set U_A : Set S := ⋃ (x : S) (hx : x ∈ A), (hA_open_in_Z x hx).choose
  set U_B : Set S := ⋃ (x : S) (hx : x ∈ B), (hB_open_in_Z x hx).choose
  have hUA_open : IsOpen U_A :=
    isOpen_iUnion fun x => isOpen_iUnion fun hx => (hA_open_in_Z x hx).choose_spec.1
  have hUB_open : IsOpen U_B :=
    isOpen_iUnion fun x => isOpen_iUnion fun hx => (hB_open_in_Z x hx).choose_spec.1
  have hA_eq : A = Z \ U_B := by
    ext y
    constructor
    · intro hyA
      refine ⟨hA_sub hyA, ?_⟩
      rintro hyUB
      obtain ⟨x, hx, hyC⟩ := mem_iUnion₂.mp hyUB
      exact ((hB_open_in_Z x hx).choose_spec.2.2 ⟨hA_sub hyA, hyC⟩).2 hyA
    · rintro ⟨hyZ, hynotUB⟩
      by_contra hynotA
      have hyB : y ∈ B := ⟨hyZ, hynotA⟩
      exact hynotUB (mem_iUnion₂.mpr ⟨y, hyB, (hB_open_in_Z y hyB).choose_spec.2.1⟩)
  have hB_eq : B = Z \ U_A := by
    ext y
    constructor
    · rintro ⟨hyZ, hynotA⟩
      refine ⟨hyZ, ?_⟩
      rintro hyUA
      obtain ⟨x, hx, hyC⟩ := mem_iUnion₂.mp hyUA
      exact hynotA ((hA_open_in_Z x hx).choose_spec.2.2 ⟨hyZ, hyC⟩)
    · rintro ⟨hyZ, hynotUA⟩
      refine ⟨hyZ, fun hyA => ?_⟩
      exact hynotUA (mem_iUnion₂.mpr ⟨y, hyA, (hA_open_in_Z y hyA).choose_spec.2.1⟩)
  exact ⟨hA_eq ▸ hZ.2.sdiff hUB_open, hB_eq ▸ hZ.2.sdiff hUA_open⟩
theorem isArcConnected_univ_of_isSurface (hS : IsSurface S) [ConnectedSpace S] :
    IsArcConnected (univ : Set S) := by
  have : T2Space S := hS.2.1
  have hlac : IsLocallyArcConnected (univ : Set S) := by
    intro x _ A hA hxA
    obtain ⟨W, hWA, hxW, hW_open, hW_arc, _⟩ := exists_chart_ball_subset hS x hA hxA
    exact ⟨W, hWA, hxW, hW_open, by rwa [univ_inter]⟩
  obtain ⟨z₀⟩ := (inferInstance : Nonempty S)
  obtain ⟨hA_closed, hB_closed⟩ :=
    isClosed_pathComponentIn_and_sdiff_of_isSolid hS ⟨hlac, isClosed_univ⟩ (z₀ := z₀)
  set A : Set S := pathComponentIn univ z₀
  set B : Set S := univ \ A
  have hz₀A : z₀ ∈ A := mem_pathComponentIn_self (mem_univ z₀)
  have hA_open : IsOpen A := by
    have : A = Bᶜ := by ext x; simp [B]
    rw [this]
    exact hB_closed.isOpen_compl
  have hA_clopen : IsClopen A := ⟨hA_closed, hA_open⟩
  have hA_univ : A = univ := hA_clopen.eq_univ ⟨z₀, hz₀A⟩
  rw [← hA_univ]
  exact IsPathConnected.isArcConnected' (isPathConnected_pathComponentIn (mem_univ z₀))
theorem isSolid_of_isLineWithEnds (hS : IsSurface S) {T : Set S} {a b : S}
    (hT : IsLineWithEnds T a b) : IsSolid T := by
  have : T2Space S := hS.2.1
  obtain ⟨f, _, _⟩ := hT
  let e : unitInterval → S := fun t => (f t).1
  have he_cont : Continuous e := continuous_subtype_val.comp f.continuous
  have hT_range : T = range e := by
    ext x
    exact ⟨fun hx => ⟨f.symm ⟨x, hx⟩, by simp [e]⟩, by rintro ⟨t, rfl⟩; exact (f t).2⟩
  have hT_closed : IsClosed T := hT_range ▸ (isCompact_range he_cont).isClosed
  refine ⟨?_, hT_closed⟩
  intro z hz A hA_open hzA
  let t₀ : unitInterval := f.symm ⟨z, hz⟩
  have ht₀_mem : t₀ ∈ e ⁻¹' A := by
    show (f (f.symm ⟨z, hz⟩)).1 ∈ A
    simpa using hzA
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (hA_open.preimage he_cont) t₀ ht₀_mem
  have hball_open_T : IsOpen (f '' Metric.ball t₀ r) :=
    f.isOpenMap _ Metric.isOpen_ball
  obtain ⟨W₀, hW₀_open, hW₀_eq⟩ := isOpen_induced_iff.mp hball_open_T
  let A' : Set S := W₀ ∩ A
  have hT_inter : T ∩ A' = e '' Metric.ball t₀ r := by
    ext x
    constructor
    · rintro ⟨hxT, hxW₀, _⟩
      have hx_mem : (⟨x, hxT⟩ : T) ∈ Subtype.val ⁻¹' W₀ := hxW₀
      rw [hW₀_eq] at hx_mem
      obtain ⟨t, ht, hft⟩ := hx_mem
      exact ⟨t, ht, congrArg Subtype.val hft⟩
    · rintro ⟨t, ht, rfl⟩
      have hft_mem : f t ∈ f '' Metric.ball t₀ r := mem_image_of_mem f ht
      rw [← hW₀_eq] at hft_mem
      exact ⟨(f t).2, hft_mem, hr_sub ht⟩
  have hzA' : z ∈ A' := by
    have : z ∈ T ∩ A' := by
      rw [hT_inter]
      refine ⟨t₀, Metric.mem_ball_self hr_pos, ?_⟩
      show (f (f.symm ⟨z, hz⟩)).1 = z
      simp
    exact this.2
  have hball_pc : IsPathConnected (Metric.ball t₀ r) := by
    have hconv : Convex ℝ (Subtype.val '' Metric.ball t₀ r) := by
      have heq : Subtype.val '' Metric.ball t₀ r = Icc (0 : ℝ) 1 ∩ Metric.ball (t₀ : ℝ) r := by
        ext x
        simp only [mem_image, Metric.mem_ball, Subtype.exists, Subtype.dist_eq, mem_inter_iff]
        exact ⟨fun ⟨u, huI, hur, hux⟩ => hux ▸ ⟨huI, hur⟩,
          fun ⟨hxI, hxr⟩ => ⟨x, hxI, hxr, rfl⟩⟩
      rw [heq]
      exact (convex_Icc 0 1).inter (convex_ball (t₀ : ℝ) r)
    rw [IsInducing.subtypeVal.isPathConnected_iff]
    exact hconv.isPathConnected ⟨(t₀ : ℝ), mem_image_of_mem Subtype.val (Metric.mem_ball_self hr_pos)⟩
  have hTA'_arc : IsArcConnected (T ∩ A') := by
    rw [hT_inter]
    exact IsPathConnected.isArcConnected' (hball_pc.image he_cont)
  exact ⟨A', inter_subset_right, hzA', hW₀_open.inter hA_open, hTA'_arc⟩
private theorem exists_ne_of_isOpen_circle {W : Set Circle} (hW : IsOpen W) {z₁ : Circle}
    (hz₁ : z₁ ∈ W) : ∃ z₂ ∈ W, z₂ ≠ z₁ := by
  by_contra! h
  have hW_eq : W = {z₁} := Subset.antisymm h (singleton_subset_iff.mpr hz₁)
  have hW_clopen : IsClopen W := ⟨hW_eq ▸ isClosed_singleton, hW⟩
  have hW_univ : W = univ := hW_clopen.eq_univ ⟨z₁, hz₁⟩
  have hneg : -z₁ ∈ ({z₁} : Set Circle) := by rw [← hW_eq, hW_univ]; exact mem_univ _
  exact Circle.neg_ne_self z₁ (mem_singleton_iff.mp hneg)
private theorem isNullHomotopicOArc_of_subset_line {T F : Set S} {a b : S}
    (hT : IsLineWithEnds T a b) (hFT : F ⊆ T) (hF : IsOArc F) :
    IsNullHomotopicOArc F := by
  obtain ⟨f, _, _⟩ := hT
  obtain ⟨φ⟩ := hF
  let lift : Circle → unitInterval := fun z => f.symm ⟨(φ z).1, hFT (φ z).2⟩
  have hlift_cont : Continuous lift := by
    dsimp [lift]
    fun_prop
  let H : Circle × unitInterval → unitInterval := fun p =>
    ⟨(1 - (p.2 : ℝ)) * (lift p.1 : ℝ),
      mul_nonneg (sub_nonneg.mpr p.2.2.2) (lift p.1).2.1,
      by nlinarith [p.2.2.1, p.2.2.2, (lift p.1).2.1, (lift p.1).2.2]⟩
  have hH_cont : Continuous H := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
      (continuous_subtype_val.comp (hlift_cont.comp continuous_fst))
  refine ⟨φ, (f 0).1, mem_univ _, ⟨⟨fun p => (f (H p)).1,
    continuous_subtype_val.comp (f.continuous.comp hH_cont)⟩, fun _ => mem_univ _, ?_, ?_⟩⟩
  · intro z
    have h0 : H (z, 0) = lift z := by ext; simp [H]
    show (f (H (z, 0))).1 = (φ z).1
    rw [h0]
    show (f (f.symm ⟨(φ z).1, hFT (φ z).2⟩)).1 = (φ z).1
    simp
  · intro z
    have h1 : H (z, 1) = 0 := by ext; simp [H]
    show (f (H (z, 1))).1 = (f 0).1
    rw [h1]
theorem solid_bridge_arc (hS : IsSurface S) [ConnectedSpace S] {Z : Set S}
    (hZ_solid : IsSolid Z) (hZ_flat : IsFlat Z) (h2 : 2 ≤ (arcComponentsIn Z).ncard) :
    ∃ (T : Set S) (a b : S), IsLineWithEnds T a b ∧ T ∩ Z = {a, b} ∧
      IsSolid T ∧ IsFlat (Z ∪ T) ∧ (arcComponentsIn (Z ∪ T)).ncard < (arcComponentsIn Z).ncard := by
  have : T2Space S := hS.2.1
  have hfin : (arcComponentsIn Z).Finite := arcComponentsIn_finite_of_isSolid' hS hZ_solid
  obtain ⟨C₁, C₂, hC₁, hC₂, hC_ne⟩ :=
    (Set.one_lt_ncard_iff hfin).mp (by omega : 1 < (arcComponentsIn Z).ncard)
  rw [arcComponentsIn_eq_image_pathComponentIn'] at hC₁ hC₂
  obtain ⟨z₀, hz₀Z, rfl⟩ := hC₁
  obtain ⟨z₁, hz₁Z, rfl⟩ := hC₂
  set A : Set S := pathComponentIn Z z₀
  set B : Set S := Z \ A
  have hA_sub : A ⊆ Z := pathComponentIn_subset
  have hz₀A : z₀ ∈ A := mem_pathComponentIn_self hz₀Z
  have hz₁B : z₁ ∈ B := by
    refine ⟨hz₁Z, fun hz₁A => hC_ne ?_⟩
    exact (pathComponentIn_congr hz₁A).symm
  obtain ⟨hA_closed, hB_closed⟩ :=
    isClosed_pathComponentIn_and_sdiff_of_isSolid hS hZ_solid (z₀ := z₀)
  obtain ⟨γ₀, _, hγ₀_0, hγ₀_1⟩ :=
    exists_path_of_isArcConnected (isArcConnected_univ_of_isSurface hS) (mem_univ z₀) (mem_univ z₁)
  let PreB : Set unitInterval := γ₀ ⁻¹' B
  have hPreB_closed : IsClosed PreB := hB_closed.preimage γ₀.continuous
  have h1_PreB : (1 : unitInterval) ∈ PreB := by show γ₀ 1 ∈ B; rw [hγ₀_1]; exact hz₁B
  let t₁ : unitInterval := sInf PreB
  have ht₁_mem : γ₀ t₁ ∈ B := hPreB_closed.csInf_mem ⟨1, h1_PreB⟩ (OrderBot.bddBelow PreB)
  have ht₁_le : ∀ t ∈ PreB, t₁ ≤ t := fun t ht => csInf_le (OrderBot.bddBelow PreB) ht
  have ht₁_pos : 0 < (t₁ : ℝ) := by
    refine lt_of_le_of_ne t₁.2.1 ?_
    intro heq
    have ht₁0 : t₁ = 0 := Subtype.ext heq.symm
    rw [ht₁0, hγ₀_0] at ht₁_mem
    exact ht₁_mem.2 hz₀A
  let γ₁ : C(unitInterval, S) := subPathSeg γ₀ 0 t₁
  have hγ₁_0 : γ₁ 0 = z₀ := by rw [subPathSeg_zero, hγ₀_0]
  have hγ₁_1 : γ₁ 1 = γ₀ t₁ := subPathSeg_one γ₀ 0 t₁
  have hγ₁_B : ∀ t : unitInterval, γ₁ t ∈ B → t = 1 := by
    intro t htB
    have hmem : (⟨(1 - (t : ℝ)) * (0 : ℝ) + (t : ℝ) * (t₁ : ℝ), by
        rw [mul_zero, zero_add]
        exact ⟨mul_nonneg t.2.1 t₁.2.1,
          (mul_le_of_le_one_left t₁.2.1 t.2.2).trans t₁.2.2⟩⟩ : unitInterval) ∈ PreB := htB
    have hle := ht₁_le _ hmem
    change (t₁ : ℝ) ≤ (1 - (t : ℝ)) * 0 + (t : ℝ) * (t₁ : ℝ) at hle
    ext
    change (t : ℝ) = 1
    nlinarith [t.2.2, ht₁_pos]
  let PreA : Set unitInterval := γ₁ ⁻¹' A
  have hPreA_closed : IsClosed PreA := hA_closed.preimage γ₁.continuous
  have h0_PreA : (0 : unitInterval) ∈ PreA := by show γ₁ 0 ∈ A; rw [hγ₁_0]; exact hz₀A
  let s₀ : unitInterval := sSup PreA
  have hs₀_mem : γ₁ s₀ ∈ A := hPreA_closed.csSup_mem ⟨0, h0_PreA⟩ (OrderTop.bddAbove PreA)
  have hs₀_ge : ∀ s ∈ PreA, s ≤ s₀ := fun s hs => le_csSup (OrderTop.bddAbove PreA) hs
  have hs₀_lt1 : (s₀ : ℝ) < 1 := by
    refine lt_of_le_of_ne s₀.2.2 ?_
    intro heq
    have hs₀1 : s₀ = 1 := Subtype.ext heq
    rw [hs₀1, hγ₁_1] at hs₀_mem
    exact ht₁_mem.2 hs₀_mem
  let γ₂ : C(unitInterval, S) := subPathSeg γ₁ s₀ 1
  set a : S := γ₂ 0
  set b : S := γ₂ 1
  have ha_A : a ∈ A := by show γ₂ 0 ∈ A; rw [subPathSeg_zero]; exact hs₀_mem
  have hb_B : b ∈ B := by show γ₂ 1 ∈ B; rw [subPathSeg_one, hγ₁_1]; exact ht₁_mem
  have hab_ne : a ≠ b := fun h => hb_B.2 (h ▸ ha_A)
  have hγ₂_A : ∀ t : unitInterval, γ₂ t ∈ A → t = 0 := by
    intro t htA
    let u : unitInterval := ⟨(1 - (t : ℝ)) * (s₀ : ℝ) + (t : ℝ) * 1,
      by nlinarith [t.2.1, t.2.2, s₀.2.1], by nlinarith [t.2.1, t.2.2, s₀.2.2]⟩
    have hle : (u : ℝ) ≤ (s₀ : ℝ) := hs₀_ge u htA
    change (1 - (t : ℝ)) * (s₀ : ℝ) + (t : ℝ) * 1 ≤ (s₀ : ℝ) at hle
    ext
    change (t : ℝ) = 0
    nlinarith [t.2.1, hs₀_lt1]
  have hγ₂_B : ∀ t : unitInterval, γ₂ t ∈ B → t = 1 := by
    intro t htB
    let u : unitInterval := ⟨(1 - (t : ℝ)) * (s₀ : ℝ) + (t : ℝ) * 1,
      by nlinarith [t.2.1, t.2.2, s₀.2.1], by nlinarith [t.2.1, t.2.2, s₀.2.2]⟩
    have hu1 : u = 1 := hγ₁_B u htB
    have hu1' : (1 - (t : ℝ)) * (s₀ : ℝ) + (t : ℝ) * 1 = 1 := congrArg Subtype.val hu1
    ext
    change (t : ℝ) = 1
    nlinarith [t.2.2, hs₀_lt1]
  obtain ⟨e, he_cont, he_inj, he0, he1, he_sub⟩ := exists_arc_of_path γ₂.continuous hab_ne
  let T : Set S := range e
  have he_emb : IsEmbedding e := (he_cont.isClosedEmbedding he_inj).isEmbedding
  have hT_line : IsLineWithEnds T a b := ⟨he_emb.toHomeomorph, he0, he1⟩
  have he_mem_A : ∀ t : unitInterval, e t ∈ A ↔ t = 0 := by
    intro t
    refine ⟨fun h => ?_, fun h => h ▸ he0 ▸ ha_A⟩
    obtain ⟨u, hu⟩ := he_sub (mem_range_self t)
    have hu0 : u = 0 := hγ₂_A u (hu ▸ h)
    have het : e t = e 0 := by rw [← hu, hu0, ← he0]
    exact he_inj het
  have he_mem_B : ∀ t : unitInterval, e t ∈ B ↔ t = 1 := by
    intro t
    refine ⟨fun h => ?_, fun h => h ▸ he1 ▸ hb_B⟩
    obtain ⟨u, hu⟩ := he_sub (mem_range_self t)
    have hu1 : u = 1 := hγ₂_B u (hu ▸ h)
    have het : e t = e 1 := by rw [← hu, hu1, ← he1]
    exact he_inj het
  have hTZ_eq : T ∩ Z = {a, b} := by
    ext x
    constructor
    · rintro ⟨⟨t, rfl⟩, hxZ⟩
      by_cases hxA : e t ∈ A
      · rw [(he_mem_A t).mp hxA, he0]; exact Or.inl rfl
      · have hxB : e t ∈ B := ⟨hxZ, hxA⟩
        rw [(he_mem_B t).mp hxB, he1]; exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨⟨0, he0⟩, hA_sub ha_A⟩
      · exact ⟨⟨1, he1⟩, hb_B.1⟩
  have hT_solid : IsSolid T := isSolid_of_isLineWithEnds hS hT_line
  have hZT_flat : IsFlat (Z ∪ T) := by
    refine isFlat_of_forall_isNullHomotopicOArc' hS fun F hF_sub hF_oarc => ?_
    let K₁ : unitInterval → Set S := fun t => A ∪ e '' Iic t
    let K₂ : unitInterval → Set S := fun t => B ∪ e '' Ici t
    have hK₁_closed : ∀ t, IsClosed (K₁ t) := fun t =>
      hA_closed.union (isClosed_Iic.isCompact.image he_cont).isClosed
    have hK₂_closed : ∀ t, IsClosed (K₂ t) := fun t =>
      hB_closed.union (isClosed_Ici.isCompact.image he_cont).isClosed
    have hK_union : ∀ t, Z ∪ T ⊆ K₁ t ∪ K₂ t := by
      intro t x hx
      rcases hx with hxZ | ⟨s, rfl⟩
      · by_cases hxA : x ∈ A
        · exact Or.inl (Or.inl hxA)
        · exact Or.inr (Or.inl ⟨hxZ, hxA⟩)
      · rcases le_total s t with hst | hts
        · exact Or.inl (Or.inr ⟨s, hst, rfl⟩)
        · exact Or.inr (Or.inr ⟨s, hts, rfl⟩)
    have hK_inter : ∀ t ∈ Ioo (0 : unitInterval) 1, K₁ t ∩ K₂ t = {e t} := by
      intro t ⟨ht0, ht1⟩
      ext x
      constructor
      · rintro (⟨hxA | ⟨s₁, hs₁, rfl⟩, hxB | ⟨s₂, hs₂, heq⟩⟩)
        · exact False.elim (hxB.2 hxA)
        · exfalso
          have hs₂0 : s₂ = 0 := (he_mem_A s₂).mp (heq ▸ hxA)
          exact ht0.not_ge (hs₂0 ▸ hs₂)
        · exfalso
          have hs₁1 : s₁ = 1 := (he_mem_B s₁).mp hxB
          exact ht1.not_ge (hs₁1 ▸ hs₁)
        · have hs_eq : s₁ = s₂ := he_inj heq.symm
          have hst : s₁ = t := le_antisymm hs₁ (hs_eq ▸ hs₂)
          exact mem_singleton_iff.mpr (hst ▸ rfl)
      · rintro rfl
        exact ⟨Or.inr ⟨t, le_refl t, rfl⟩, Or.inr ⟨t, le_refl t, rfl⟩⟩
    have hF_dichotomy : ∀ t ∈ Ioo (0 : unitInterval) 1, e t ∈ F → F ⊆ K₁ t ∨ F ⊆ K₂ t := by
      intro t ht hetF
      obtain ⟨φ⟩ := hF_oarc
      let z_t : Circle := φ.symm ⟨e t, hetF⟩
      have hcompl_pc : IsPathConnected ({z_t}ᶜ : Set Circle) :=
        Circle.isPathConnected_compl_singleton z_t
      have hF_minus_eq : F \ {e t} = (Subtype.val ∘ φ) '' ({z_t}ᶜ : Set Circle) := by
        ext x
        constructor
        · rintro ⟨hxF, hxne⟩
          refine ⟨φ.symm ⟨x, hxF⟩, ?_, by simp⟩
          intro hzeq
          have h1 : (φ (φ.symm ⟨x, hxF⟩)).1 = (φ z_t).1 := congrArg (fun z => (φ z).1) hzeq
          simp only [z_t, Homeomorph.apply_symm_apply] at h1
          exact hxne h1
        · rintro ⟨z, hzne, rfl⟩
          refine ⟨(φ z).2, ?_⟩
          intro hxeq
          apply hzne
          show z = φ.symm ⟨e t, hetF⟩
          have : φ z = ⟨e t, hetF⟩ := Subtype.ext hxeq
          rw [← this, φ.symm_apply_apply]
      have hF_minus_pre : IsPreconnected (F \ {e t}) := by
        rw [hF_minus_eq]
        exact (hcompl_pc.image (continuous_subtype_val.comp φ.continuous)).isConnected.isPreconnected
      let V₁ : Set S := (K₂ t)ᶜ
      let V₂ : Set S := (K₁ t)ᶜ
      have hsub_V : F \ {e t} ⊆ V₁ ∪ V₂ := by
        rintro x ⟨_, hxne⟩
        by_cases hx1 : x ∈ K₁ t
        · by_cases hx2 : x ∈ K₂ t
          · exfalso
            have hx_inter : x ∈ K₁ t ∩ K₂ t := ⟨hx1, hx2⟩
            rw [hK_inter t ht] at hx_inter
            exact hxne hx_inter
          · exact Or.inl hx2
        · exact Or.inr hx1
      have hdisj_V : (F \ {e t}) ∩ (V₁ ∩ V₂) = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        rintro x ⟨⟨hxF, _⟩, hxV₁, hxV₂⟩
        rcases hK_union t (hF_sub hxF) with hx1 | hx2
        · exact hxV₂ hx1
        · exact hxV₁ hx2
      rcases isPreconnected_iff_subset_of_disjoint.mp hF_minus_pre V₁ V₂
        (hK₂_closed t).isOpen_compl (hK₁_closed t).isOpen_compl hsub_V hdisj_V with h₁ | h₂
      · left
        intro x hxF
        by_cases hxt : x = e t
        · rw [hxt]; exact Or.inr ⟨t, le_refl t, rfl⟩
        · have hxV₁ : x ∉ K₂ t := h₁ ⟨hxF, hxt⟩
          exact (hK_union t (hF_sub hxF)).resolve_right hxV₁
      · right
        intro x hxF
        by_cases hxt : x = e t
        · rw [hxt]; exact Or.inr ⟨t, le_refl t, rfl⟩
        · have hxV₂ : x ∉ K₁ t := h₂ ⟨hxF, hxt⟩
          exact (hK_union t (hF_sub hxF)).resolve_left hxV₂
    by_cases hFZ : F ⊆ Z
    · exact isNullHomotopicOArc_of_isFlat' hZ_flat hFZ hF_oarc
    · obtain ⟨x₁, hx₁F, hx₁Z⟩ := not_subset.mp hFZ
      obtain ⟨φ⟩ := id hF_oarc
      let W : Set Circle := {z : Circle | (φ z).1 ∉ Z}
      have hW_open : IsOpen W :=
        hZ_solid.2.isOpen_compl.preimage (continuous_subtype_val.comp φ.continuous)
      let z₁ : Circle := φ.symm ⟨x₁, hx₁F⟩
      have hz₁W : z₁ ∈ W := by show (φ (φ.symm ⟨x₁, hx₁F⟩)).1 ∉ Z; simpa using hx₁Z
      obtain ⟨z₂, hz₂W, hz_ne⟩ := exists_ne_of_isOpen_circle hW_open hz₁W
      let x₂ : S := (φ z₂).1
      have hx₂F : x₂ ∈ F := (φ z₂).2
      have hx₂Z : x₂ ∉ Z := hz₂W
      have hx_ne : x₁ ≠ x₂ := by
        intro heq
        apply hz_ne
        have : φ z₂ = ⟨x₁, hx₁F⟩ := Subtype.ext heq.symm
        dsimp [z₁]
        rw [← this, φ.symm_apply_apply]
      have hx₁T : x₁ ∈ T := (hF_sub hx₁F).resolve_left hx₁Z
      have hx₂T : x₂ ∈ T := (hF_sub hx₂F).resolve_left hx₂Z
      obtain ⟨t₁', ht₁'⟩ := hx₁T
      obtain ⟨t₂', ht₂'⟩ := hx₂T
      have ht₁'_Ioo : t₁' ∈ Ioo (0 : unitInterval) 1 := by
        refine ⟨lt_of_le_of_ne t₁'.2.1 ?_, lt_of_le_of_ne t₁'.2.2 ?_⟩
        · intro h0; exact hx₁Z (ht₁' ▸ h0 ▸ he0 ▸ hA_sub ha_A)
        · intro h1; exact hx₁Z (ht₁' ▸ h1 ▸ he1 ▸ hb_B.1)
      have ht₂'_Ioo : t₂' ∈ Ioo (0 : unitInterval) 1 := by
        refine ⟨lt_of_le_of_ne t₂'.2.1 ?_, lt_of_le_of_ne t₂'.2.2 ?_⟩
        · intro h0; exact hx₂Z (ht₂' ▸ h0 ▸ he0 ▸ hA_sub ha_A)
        · intro h1; exact hx₂Z (ht₂' ▸ h1 ▸ he1 ▸ hb_B.1)
      have ht'_ne : t₁' ≠ t₂' := fun h => hx_ne (ht₁' ▸ ht₂' ▸ congrArg e h)
      have hFT : F ⊆ T := by
        have h_ord : ∀ u₁ u₂ : unitInterval, u₁ ∈ Ioo 0 1 → u₂ ∈ Ioo 0 1 →
            u₁ < u₂ → e u₁ ∈ F → e u₂ ∈ F → F ⊆ T := by
          intro u₁ u₂ hu₁ hu₂ hlt heu₁ heu₂
          have h1 : F ⊆ K₁ u₂ := by
            refine (hF_dichotomy u₂ hu₂ heu₂).resolve_right fun hsub2 => ?_
            rcases hsub2 heu₁ with hB1 | ⟨s, hs, heq⟩
            · exact (lt_irrefl (1 : unitInterval)) ((he_mem_B u₁).mp hB1 ▸ hu₁.2)
            · have : u₁ = s := he_inj heq.symm
              exact hlt.not_ge (this ▸ hs)
          have h2 : F ⊆ K₂ u₁ := by
            refine (hF_dichotomy u₁ hu₁ heu₁).resolve_left fun hsub1 => ?_
            rcases hsub1 heu₂ with hA2 | ⟨s, hs, heq⟩
            · exact (lt_irrefl (0 : unitInterval)) ((he_mem_A u₂).mp hA2 ▸ hu₂.1)
            · have : u₂ = s := he_inj heq.symm
              exact hlt.not_ge (this ▸ hs)
          intro x hxF
          rcases h1 hxF with hxA | ⟨s, _, rfl⟩
          · rcases h2 hxF with hxB | ⟨s, hs, heq⟩
            · exact False.elim (hxB.2 hxA)
            · exact ⟨s, heq⟩
          · exact mem_range_self s
        rcases lt_or_gt_of_ne ht'_ne with hlt | hgt
        · exact h_ord t₁' t₂' ht₁'_Ioo ht₂'_Ioo hlt (ht₁' ▸ hx₁F) (ht₂' ▸ hx₂F)
        · exact h_ord t₂' t₁' ht₂'_Ioo ht₁'_Ioo hgt (ht₂' ▸ hx₂F) (ht₁' ▸ hx₁F)
      exact isNullHomotopicOArc_of_subset_line hT_line hFT hF_oarc
  have hncard_lt : (arcComponentsIn (Z ∪ T)).ncard < (arcComponentsIn Z).ncard := by
    let g : Set S → Set S := fun C => ⋃ x ∈ C, pathComponentIn (Z ∪ T) x
    have hg_eq : ∀ z ∈ Z, g (pathComponentIn Z z) = pathComponentIn (Z ∪ T) z := by
      intro z hz
      ext y
      simp only [g, mem_iUnion₂]
      constructor
      · rintro ⟨x, hx, hy⟩
        exact JoinedIn.trans (hx.mono subset_union_left) hy
      · intro hy
        exact ⟨z, mem_pathComponentIn_self hz, hy⟩
    have haZ : a ∈ Z := hA_sub ha_A
    have hbZ : b ∈ Z := hb_B.1
    let C_a : Set S := pathComponentIn Z a
    let C_b : Set S := pathComponentIn Z b
    have hCa_mem : C_a ∈ arcComponentsIn Z := pathComponentIn_mem_arcComponentsIn haZ
    have hCb_mem : C_b ∈ arcComponentsIn Z := pathComponentIn_mem_arcComponentsIn hbZ
    have hCa_ne_Cb : C_a ≠ C_b := by
      intro heq
      have hCa_eq_A : C_a = A := pathComponentIn_congr ha_A
      have hb_in_A : b ∈ A := by
        rw [← hCa_eq_A, heq]
        exact mem_pathComponentIn_self hbZ
      exact hb_B.2 hb_in_A
    have hI_pc : IsPathConnected (univ : Set unitInterval) := by
      rw [IsInducing.subtypeVal.isPathConnected_iff, image_univ, Subtype.range_coe]
      exact (convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, left_mem_Icc.mpr zero_le_one⟩
    have hT_pc : IsPathConnected T := by
      dsimp [T]
      rw [← image_univ]
      exact hI_pc.image he_cont
    have hj_ab : JoinedIn (Z ∪ T) a b :=
      (hT_pc.joinedIn a ⟨0, he0⟩ b ⟨1, he1⟩).mono subset_union_right
    have hg_ab : g C_a = g C_b := by
      rw [hg_eq a haZ, hg_eq b hbZ]
      exact (pathComponentIn_congr hj_ab).symm
    have hsub_img : arcComponentsIn (Z ∪ T) ⊆ g '' (arcComponentsIn Z \ {C_b}) := by
      rw [arcComponentsIn_eq_image_pathComponentIn']
      rintro _ ⟨y, hyZT, rfl⟩
      have hex_z : ∃ z ∈ Z, pathComponentIn (Z ∪ T) y = pathComponentIn (Z ∪ T) z := by
        rcases hyZT with hyZ | hyT
        · exact ⟨y, hyZ, rfl⟩
        · have hj_ay : JoinedIn (Z ∪ T) a y :=
            (hT_pc.joinedIn a ⟨0, he0⟩ y hyT).mono subset_union_right
          exact ⟨a, haZ, pathComponentIn_congr hj_ay⟩
      obtain ⟨z, hzZ, hzy⟩ := hex_z
      rw [hzy, ← hg_eq z hzZ]
      by_cases hzb : pathComponentIn Z z = C_b
      · rw [hzb, ← hg_ab]
        exact ⟨C_a, ⟨hCa_mem, hCa_ne_Cb⟩, rfl⟩
      · exact ⟨pathComponentIn Z z, ⟨pathComponentIn_mem_arcComponentsIn hzZ, hzb⟩, rfl⟩
    have hfin_diff : (arcComponentsIn Z \ {C_b}).Finite := hfin.sdiff
    have h1 : (arcComponentsIn (Z ∪ T)).ncard ≤ (g '' (arcComponentsIn Z \ {C_b})).ncard :=
      Set.ncard_le_ncard hsub_img (hfin_diff.image g)
    have h2 : (g '' (arcComponentsIn Z \ {C_b})).ncard ≤ (arcComponentsIn Z \ {C_b}).ncard :=
      Set.ncard_image_le hfin_diff
    have h3 : (arcComponentsIn Z \ {C_b}).ncard < (arcComponentsIn Z).ncard :=
      Set.ncard_lt_ncard ⟨sdiff_subset, fun h => (h hCb_mem).2 rfl⟩ hfin
    omega
  exact ⟨T, a, b, hT_line, hTZ_eq, hT_solid, hZT_flat, hncard_lt⟩
end GraphMinor.GM07
end
section
namespace GraphMinor.GM07
open Set Function Topology Metric Filter GraphMinor.Surface GraphMinor.GM11

variable {S : Type} [TopologicalSpace S]
private lemma isPreconnected_of_isArcConnected {Z : Set S} (hZ : IsArcConnected Z) :
    IsPreconnected Z := by
  rcases Z.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact isPreconnected_empty
  · have hpc : IsPathConnected Z := by
      refine ⟨x₀, hx₀, fun {y} hy => ?_⟩
      rcases eq_or_ne x₀ y with rfl | hne
      · exact JoinedIn.refl hx₀
      · obtain ⟨L, hLZ, f, hf0, hf1⟩ := hZ x₀ hx₀ y hy hne
        let p : Path x₀ y :=
          { toContinuousMap := ⟨fun t => (f t).1, continuous_subtype_val.comp f.continuous⟩
            source' := hf0
            target' := hf1 }
        exact ⟨p, fun t => hLZ (f t).2⟩
    exact hpc.isConnected.isPreconnected
private lemma closedCurvesHomotopicIn_const_of_range_subset_disc
    {Δ : Set S} (hΔ : IsClosedDisc Δ) {y₀ : S} (hy₀ : y₀ ∈ Δ)
    (φ : C(Circle, S)) (hφ : range φ ⊆ Δ) :
    ClosedCurvesHomotopicIn univ φ (ContinuousMap.const Circle y₀) := by
  obtain ⟨h, g, c⟩ := hΔ.exists_isChart
  have hφΔ : ∀ z : Circle, φ z ∈ Δ := fun z => hφ (mem_range_self z)
  have hcomb_mem : ∀ p : Circle × unitInterval,
      (1 - (p.2 : ℝ)) • h (φ p.1) + (p.2 : ℝ) • h y₀ ∈ closedBall (0 : ℂ) 1 := by
    intro p
    exact convex_closedBall (0 : ℂ) 1 (c.hm (hφΔ p.1)) (c.hm hy₀)
      (sub_nonneg.mpr p.2.2.2) p.2.2.1 (sub_add_cancel 1 (p.2 : ℝ))
  let L : Circle × unitInterval → ℂ :=
    fun p => (1 - (p.2 : ℝ)) • h (φ p.1) + (p.2 : ℝ) • h y₀
  have hL_cont : Continuous L := by
    have hhφ : Continuous (fun z : Circle => h (φ z)) :=
      c.hc.comp_continuous φ.continuous hφΔ
    have ht : Continuous (fun p : Circle × unitInterval => (p.2 : ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    exact ((continuous_const.sub ht).smul (hhφ.comp continuous_fst)).add
      (ht.smul continuous_const)
  have hΘ_cont : Continuous (fun p : Circle × unitInterval => g (L p)) :=
    c.gc.comp_continuous hL_cont hcomb_mem
  refine ⟨⟨fun p => g (L p), hΘ_cont⟩, fun _ => mem_univ _, fun z => ?_, fun z => ?_⟩
  · show g ((1 - (0 : ℝ)) • h (φ z) + (0 : ℝ) • h y₀) = φ z
    simp [c.gh (hφΔ z)]
  · show g ((1 - (1 : ℝ)) • h (φ z) + (1 : ℝ) • h y₀) = y₀
    simp [c.gh hy₀]
private lemma exists_chart_and_arcBetween
    (hS : IsSurface S) {Δ Y : Set S} (hΔ : IsClosedDisc Δ)
    (hY_arc : IsArcConnected (Y ∩ discBd Δ)) :
    ∃ (h : S → ℂ) (g : ℂ → S) (_c : IsChart Δ h g)
      (arcBetween : Circle → Circle → unitInterval → Circle),
      (∀ w₁ w₂ : Circle, Continuous (arcBetween w₁ w₂)) ∧
      (∀ w₁ w₂ : Circle, arcBetween w₁ w₂ 0 = w₁ ∧ arcBetween w₁ w₂ 1 = w₂) ∧
      (∀ w₁ w₂ : Circle, g (w₁ : ℂ) ∈ Y ∩ discBd Δ → g (w₂ : ℂ) ∈ Y ∩ discBd Δ →
        ∀ τ : unitInterval, g ((arcBetween w₁ w₂ τ : Circle) : ℂ) ∈ Y ∩ discBd Δ) ∧
      (∀ w₀ : Circle, g (w₀ : ℂ) ∈ Y ∩ discBd Δ → ∀ V ∈ 𝓝 w₀,
        ∃ W ∈ 𝓝 w₀, ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ τ : unitInterval, arcBetween w₁ w₂ τ ∈ V) := by
  have : T2Space S := hS.2.1
  by_cases hbd_sub : discBd Δ ⊆ Y
  · obtain ⟨h, g, c⟩ := hΔ.exists_isChart
    let arcBetween : Circle → Circle → unitInterval → Circle :=
      fun w₁ w₂ τ => w₁ * Circle.exp ((τ : ℝ) * Complex.arg ((w₂ * w₁⁻¹ : Circle) : ℂ))
    refine ⟨h, g, c, arcBetween, ?_, ?_, ?_, ?_⟩
    · intro w₁ w₂
      dsimp [arcBetween]
      fun_prop
    · intro w₁ w₂
      constructor
      · show w₁ * Circle.exp ((0 : ℝ) * Complex.arg ((w₂ * w₁⁻¹ : Circle) : ℂ)) = w₁
        simp
      · show w₁ * Circle.exp ((1 : ℝ) * Complex.arg ((w₂ * w₁⁻¹ : Circle) : ℂ)) = w₂
        rw [one_mul, Circle.exp_arg, mul_comm w₁, inv_mul_cancel_right]
    · intro w₁ w₂ _ _ τ
      have hbd_mem : g ((arcBetween w₁ w₂ τ : Circle) : ℂ) ∈ discBd Δ := by
        rw [← c.g_sphere]
        exact mem_image_of_mem g (arcBetween w₁ w₂ τ).2
      exact ⟨hbd_sub hbd_mem, hbd_mem⟩
    · intro w₀ _ V hV
      have hmul_cont : ContinuousAt (fun p : Circle × Circle => p.1 * p.2) (w₀, 1) :=
        continuous_mul.continuousAt
      have hmul_eq : w₀ * (1 : Circle) = w₀ := mul_one w₀
      obtain ⟨U₁, hU₁, U₂, hU₂, hU_sub⟩ :=
        mem_nhds_prod_iff.mp (hmul_cont (hmul_eq.symm ▸ hV))
      have hexp_cont : ContinuousAt Circle.exp (0 : ℝ) := Circle.exp.continuous.continuousAt
      have hexp_zero : Circle.exp 0 = 1 := Circle.exp_zero
      obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
        Metric.mem_nhds_iff.mp (hexp_cont (hexp_zero.symm ▸ hU₂))
      have h1_slit : ((1 : Circle) : ℂ) ∈ Complex.slitPlane := by
        simp [Complex.one_mem_slitPlane]
      have harg_cont : ContinuousAt (fun u : Circle => Complex.arg (u : ℂ)) 1 :=
        (Complex.continuousAt_arg h1_slit).comp continuous_subtype_val.continuousAt
      have harg_one : Complex.arg ((1 : Circle) : ℂ) = 0 := by simp
      have hdiv_cont : ContinuousAt (fun p : Circle × Circle => p.2 * p.1⁻¹) (w₀, w₀) :=
        (continuous_snd.mul (continuous_fst.inv)).continuousAt
      have hdiv_eq : w₀ * w₀⁻¹ = 1 := mul_inv_cancel w₀
      have harg_cont' : ContinuousAt (fun u : Circle => Complex.arg (u : ℂ)) (w₀ * w₀⁻¹) := by
        rw [hdiv_eq]
        exact harg_cont
      have hcomp_cont : ContinuousAt
          ((fun u : Circle => Complex.arg (u : ℂ)) ∘ (fun p : Circle × Circle => p.2 * p.1⁻¹))
          (w₀, w₀) :=
        ContinuousAt.comp harg_cont' hdiv_cont
      have hball_nhds : Metric.ball (0 : ℝ) δ ∈ 𝓝 (Complex.arg ((w₀ * w₀⁻¹ : Circle) : ℂ)) := by
        rw [hdiv_eq, harg_one]
        exact Metric.ball_mem_nhds 0 hδ_pos
      obtain ⟨W₁, hW₁, W₂, hW₂, hW_sub⟩ :=
        mem_nhds_prod_iff.mp (hcomp_cont hball_nhds)
      refine ⟨U₁ ∩ W₁ ∩ W₂, Filter.inter_mem (Filter.inter_mem hU₁ hW₁) hW₂,
        fun w₁ hw₁ w₂ hw₂ τ => ?_⟩
      have hw₁U₁ : w₁ ∈ U₁ := hw₁.1.1
      have hw₁W₁ : w₁ ∈ W₁ := hw₁.1.2
      have hw₂W₂ : w₂ ∈ W₂ := hw₂.2
      have hmem_W : (w₁, w₂) ∈ W₁ ×ˢ W₂ := ⟨hw₁W₁, hw₂W₂⟩
      have harg_lt : |Complex.arg ((w₂ * w₁⁻¹ : Circle) : ℂ)| < δ := by
        simpa [Real.dist_eq] using hW_sub hmem_W
      have hτ_lt : |(τ : ℝ) * Complex.arg ((w₂ * w₁⁻¹ : Circle) : ℂ)| < δ := by
        rw [abs_mul, abs_of_nonneg τ.2.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) τ.2.2).trans_lt harg_lt
      have hexp_mem : Circle.exp ((τ : ℝ) * Complex.arg ((w₂ * w₁⁻¹ : Circle) : ℂ)) ∈ U₂ := by
        apply hδ_sub
        simpa [Real.dist_eq] using hτ_lt
      have hmem_U : (w₁, Circle.exp ((τ : ℝ) * Complex.arg ((w₂ * w₁⁻¹ : Circle) : ℂ))) ∈
          U₁ ×ˢ U₂ := ⟨hw₁U₁, hexp_mem⟩
      exact hU_sub hmem_U
  · obtain ⟨hw, hw_bd, hwY⟩ : ∃ w ∈ discBd Δ, w ∉ Y := not_subset.mp hbd_sub
    obtain ⟨h₀, g₀, c₀⟩ := hΔ.exists_isChart
    have hmemS : ∀ {h : S → ℂ} {g : ℂ → S}, IsChart Δ h g → ∀ {x}, x ∈ discBd Δ → ‖h x‖ = 1 :=
      fun c x hx => mem_sphere_zero_iff_norm.mp (c.bd ▸ mem_image_of_mem _ hx)
    have hcis : ∀ {z : ℂ}, ‖z‖ = 1 → cis' (Complex.arg z) = z := fun {z} hz => by
      have := Complex.norm_mul_exp_arg_mul_I z
      rw [hz] at this
      simpa [cis'] using this
    have hvn : ‖h₀ hw‖ = 1 := hmemS c₀ hw_bd
    let ρ : ℝ := Complex.arg (h₀ hw) + Real.pi
    have c₁ : IsChart Δ (fun x => cis' (-ρ) * h₀ x) (fun z => g₀ (cis' ρ * z)) := c₀.rotate ρ
    let h₁ : S → ℂ := fun x => cis' (-ρ) * h₀ x
    let g₁ : ℂ → S := fun z => g₀ (cis' ρ * z)
    have hw1 : h₁ hw = -1 := by
      show cis' (-ρ) * h₀ hw = -1
      conv_lhs => rw [← hcis hvn]
      rw [cis'_mul]
      have : -ρ + Complex.arg (h₀ hw) = -Real.pi := by ring
      rw [this, cis']
      simp [Complex.exp_neg]
    have hg₁_neg1 : g₁ (-1 : ℂ) = hw := by
      rw [← hw1]
      exact c₁.gh (GraphMinor.Surface.discBd_subset Δ hw_bd)
    let A_Y : Set Circle := {w : Circle | g₁ (w : ℂ) ∈ Y ∩ discBd Δ}
    have hneg1_notMem : (-1 : Circle) ∉ A_Y := by
      intro hmem
      change g₁ ((-1 : Circle) : ℂ) ∈ Y ∩ discBd Δ at hmem
      simp only [Circle.coe_neg, Circle.coe_one, hg₁_neg1] at hmem
      exact hwY hmem.1
    have hslit : ∀ w ∈ A_Y, (w : ℂ) ∈ Complex.slitPlane := by
      intro w hwA
      rw [Complex.mem_slitPlane_iff_arg]
      refine ⟨fun he => hneg1_notMem ?_, Circle.coe_ne_zero w⟩
      have h1 : Circle.exp (Complex.arg (w : ℂ)) = w := Circle.exp_arg w
      have hpi : Circle.exp Real.pi = -1 :=
        Circle.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])
      rw [he, hpi] at h1
      exact h1 ▸ hwA
    have hA_Y_pre : IsPreconnected A_Y := by
      have hpre : IsPreconnected (Y ∩ discBd Δ) := isPreconnected_of_isArcConnected hY_arc
      have hh₁_cont : ContinuousOn h₁ (Y ∩ discBd Δ) :=
        c₁.hc.mono (inter_subset_right.trans (GraphMinor.Surface.discBd_subset Δ))
      have hh₁_pre : IsPreconnected (h₁ '' (Y ∩ discBd Δ)) := hpre.image h₁ hh₁_cont
      have hcoe_eq : Subtype.val '' A_Y = h₁ '' (Y ∩ discBd Δ) := by
        ext z
        constructor
        · rintro ⟨w, hwA, rfl⟩
          exact ⟨g₁ (w : ℂ), hwA, c₁.hg (sphere_subset_closedBall w.2)⟩
        · rintro ⟨x, hxY, rfl⟩
          have hz_sph : h₁ x ∈ sphere (0 : ℂ) 1 := by
            rw [← c₁.bd]
            exact mem_image_of_mem h₁ hxY.2
          let w : Circle := ⟨h₁ x, hz_sph⟩
          refine ⟨w, ?_, rfl⟩
          change g₁ (h₁ x) ∈ Y ∩ discBd Δ
          have hgh : g₁ (h₁ x) = x := c₁.gh (GraphMinor.Surface.discBd_subset Δ hxY.2)
          rw [hgh]
          exact hxY
      exact (IsInducing.subtypeVal.isPreconnected_image).mp (hcoe_eq ▸ hh₁_pre)
    have harg_contOn : ContinuousOn (fun w : Circle => Complex.arg (w : ℂ)) A_Y := by
      intro w hwA
      exact ((Complex.continuousAt_arg (hslit w hwA)).comp
        continuous_subtype_val.continuousAt).continuousWithinAt
    have hJ_ord : OrdConnected ((fun w : Circle => Complex.arg (w : ℂ)) '' A_Y) :=
      (hA_Y_pre.image _ harg_contOn).ordConnected
    let arcBetween : Circle → Circle → unitInterval → Circle :=
      fun w₁ w₂ τ => Circle.exp ((1 - (τ : ℝ)) * Complex.arg (w₁ : ℂ) + (τ : ℝ) * Complex.arg (w₂ : ℂ))
    refine ⟨h₁, g₁, c₁, arcBetween, ?_, ?_, ?_, ?_⟩
    · intro w₁ w₂
      dsimp [arcBetween]
      fun_prop
    · intro w₁ w₂
      constructor
      · show Circle.exp ((1 - (0 : ℝ)) * Complex.arg (w₁ : ℂ) + (0 : ℝ) * Complex.arg (w₂ : ℂ)) = w₁
        simp [Circle.exp_arg]
      · show Circle.exp ((1 - (1 : ℝ)) * Complex.arg (w₁ : ℂ) + (1 : ℝ) * Complex.arg (w₂ : ℂ)) = w₂
        simp [Circle.exp_arg]
    · intro w₁ w₂ hw₁ hw₂ τ
      have hw₁A : w₁ ∈ A_Y := hw₁
      have hw₂A : w₂ ∈ A_Y := hw₂
      have hmem_seg : (1 - (τ : ℝ)) * Complex.arg (w₁ : ℂ) + (τ : ℝ) * Complex.arg (w₂ : ℂ) ∈
          uIcc (Complex.arg (w₁ : ℂ)) (Complex.arg (w₂ : ℂ)) :=
        segment_subset_uIcc (x := Complex.arg (w₁ : ℂ)) (y := Complex.arg (w₂ : ℂ))
          ⟨1 - (τ : ℝ), (τ : ℝ), sub_nonneg.mpr τ.2.2, τ.2.1, sub_add_cancel 1 (τ : ℝ), rfl⟩
      have hmem_J : (1 - (τ : ℝ)) * Complex.arg (w₁ : ℂ) + (τ : ℝ) * Complex.arg (w₂ : ℂ) ∈
          (fun w : Circle => Complex.arg (w : ℂ)) '' A_Y :=
        hJ_ord.uIcc_subset (mem_image_of_mem _ hw₁A) (mem_image_of_mem _ hw₂A) hmem_seg
      obtain ⟨w, hwA, hw_eq⟩ := hmem_J
      have hexp_eq : arcBetween w₁ w₂ τ = w := by
        show Circle.exp ((1 - (τ : ℝ)) * Complex.arg (w₁ : ℂ) + (τ : ℝ) * Complex.arg (w₂ : ℂ)) = w
        rw [← hw_eq, Circle.exp_arg]
      rw [hexp_eq]
      exact hwA
    · intro w₀ hw₀ V hV
      have hexp_cont : ContinuousAt Circle.exp (Complex.arg (w₀ : ℂ)) :=
        Circle.exp.continuous.continuousAt
      have hexp_w₀ : Circle.exp (Complex.arg (w₀ : ℂ)) = w₀ := Circle.exp_arg w₀
      obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
        Metric.mem_nhds_iff.mp (hexp_cont (hexp_w₀.symm ▸ hV))
      have hw₀_slit : (w₀ : ℂ) ∈ Complex.slitPlane := hslit w₀ hw₀
      have harg_cont : ContinuousAt (fun w : Circle => Complex.arg (w : ℂ)) w₀ :=
        (Complex.continuousAt_arg hw₀_slit).comp continuous_subtype_val.continuousAt
      have hball_nhds : Metric.ball (Complex.arg (w₀ : ℂ)) δ ∈ 𝓝 (Complex.arg (w₀ : ℂ)) :=
        Metric.ball_mem_nhds _ hδ_pos
      refine ⟨(fun w : Circle => Complex.arg (w : ℂ)) ⁻¹' Metric.ball (Complex.arg (w₀ : ℂ)) δ,
        harg_cont hball_nhds, fun w₁ hw₁ w₂ hw₂ τ => ?_⟩
      apply hδ_sub
      have hconv : Convex ℝ (Metric.ball (Complex.arg (w₀ : ℂ)) δ) :=
        convex_ball (Complex.arg (w₀ : ℂ)) δ
      exact hconv hw₁ hw₂ (sub_nonneg.mpr τ.2.2) τ.2.1 (sub_add_cancel 1 (τ : ℝ))
private noncomputable def leftEnd (U : Set ℝ) (t : ℝ) : ℝ :=
  sSup (Iic t \ U)
private noncomputable def rightEnd (U : Set ℝ) (t : ℝ) : ℝ :=
  sInf (Ici t \ U)
private lemma leftEnd_props {U : Set ℝ} (hU_open : IsOpen U) (hU_sub : U ⊆ Ioo 0 1)
    {t : ℝ} (ht : t ∈ U) :
    leftEnd U t ∈ Icc 0 1 ∧ leftEnd U t ∉ U ∧ leftEnd U t < t ∧ Ioo (leftEnd U t) t ⊆ U := by
  have ht01 : t ∈ Ioo 0 1 := hU_sub ht
  have h0_notMem : (0 : ℝ) ∉ U := fun h => (hU_sub h).1.ne rfl
  have h0_mem : (0 : ℝ) ∈ Iic t \ U := ⟨ht01.1.le, h0_notMem⟩
  have hne : (Iic t \ U).Nonempty := ⟨0, h0_mem⟩
  have hbdd : BddAbove (Iic t \ U) := ⟨t, fun _ hx => hx.1⟩
  have hcl : IsClosed (Iic t \ U) := isClosed_Iic.sdiff hU_open
  have hmem : leftEnd U t ∈ Iic t \ U := hcl.csSup_mem hne hbdd
  have h0_le : 0 ≤ leftEnd U t := le_csSup hbdd h0_mem
  have hle_t : leftEnd U t ≤ t := hmem.1
  have hnot_U : leftEnd U t ∉ U := hmem.2
  have hlt_t : leftEnd U t < t := lt_of_le_of_ne hle_t fun he => hnot_U (he.symm ▸ ht)
  refine ⟨⟨h0_le, hle_t.trans ht01.2.le⟩, hnot_U, hlt_t, fun s hs => ?_⟩
  by_contra hsU
  have hs_mem : s ∈ Iic t \ U := ⟨hs.2.le, hsU⟩
  exact not_le_of_gt hs.1 (le_csSup hbdd hs_mem)
private lemma rightEnd_props {U : Set ℝ} (hU_open : IsOpen U) (hU_sub : U ⊆ Ioo 0 1)
    {t : ℝ} (ht : t ∈ U) :
    rightEnd U t ∈ Icc 0 1 ∧ rightEnd U t ∉ U ∧ t < rightEnd U t ∧ Ioo t (rightEnd U t) ⊆ U := by
  have ht01 : t ∈ Ioo 0 1 := hU_sub ht
  have h1_notMem : (1 : ℝ) ∉ U := fun h => (hU_sub h).2.ne rfl
  have h1_mem : (1 : ℝ) ∈ Ici t \ U := ⟨ht01.2.le, h1_notMem⟩
  have hne : (Ici t \ U).Nonempty := ⟨1, h1_mem⟩
  have hbdd : BddBelow (Ici t \ U) := ⟨t, fun _ hx => hx.1⟩
  have hcl : IsClosed (Ici t \ U) := isClosed_Ici.sdiff hU_open
  have hmem : rightEnd U t ∈ Ici t \ U := hcl.csInf_mem hne hbdd
  have hle_1 : rightEnd U t ≤ 1 := csInf_le hbdd h1_mem
  have ht_le : t ≤ rightEnd U t := hmem.1
  have hnot_U : rightEnd U t ∉ U := hmem.2
  have ht_lt : t < rightEnd U t := lt_of_le_of_ne ht_le fun he => hnot_U (he ▸ ht)
  refine ⟨⟨ht01.1.le.trans ht_le, hle_1⟩, hnot_U, ht_lt, fun s hs => ?_⟩
  by_contra hsU
  have hs_mem : s ∈ Ici t \ U := ⟨hs.1.le, hsU⟩
  exact not_le_of_gt hs.2 (csInf_le hbdd hs_mem)
private lemma Ioo_leftEnd_rightEnd_subset {U : Set ℝ} (hU_open : IsOpen U) (hU_sub : U ⊆ Ioo 0 1)
    {t : ℝ} (ht : t ∈ U) :
    Ioo (leftEnd U t) (rightEnd U t) ⊆ U := by
  obtain ⟨_, _, _, hleft⟩ := leftEnd_props hU_open hU_sub ht
  obtain ⟨_, _, _, hright⟩ := rightEnd_props hU_open hU_sub ht
  intro s hs
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · exact hleft ⟨hs.1, hlt⟩
  · exact ht
  · exact hright ⟨hgt, hs.2⟩
private lemma le_leftEnd_of_notMem {U : Set ℝ}
    {t s₀ : ℝ} (hs₀_le : s₀ ≤ t) (hs₀_not : s₀ ∉ U) :
    s₀ ≤ leftEnd U t := by
  have hbdd : BddAbove (Iic t \ U) := ⟨t, fun _ hx => hx.1⟩
  exact le_csSup hbdd ⟨hs₀_le, hs₀_not⟩
private lemma rightEnd_le_of_notMem {U : Set ℝ}
    {t s₁ : ℝ} (hs₁_ge : t ≤ s₁) (hs₁_not : s₁ ∉ U) :
    rightEnd U t ≤ s₁ := by
  have hbdd : BddBelow (Ici t \ U) := ⟨t, fun _ hx => hx.1⟩
  exact csInf_le hbdd ⟨hs₁_ge, hs₁_not⟩
private lemma leftEnd_eq_of_mem_Ioo {U : Set ℝ} (hU_open : IsOpen U) (hU_sub : U ⊆ Ioo 0 1)
    {t s : ℝ} (ht : t ∈ U) (hs : s ∈ Ioo (leftEnd U t) (rightEnd U t)) :
    leftEnd U s = leftEnd U t := by
  have hsU : s ∈ U := Ioo_leftEnd_rightEnd_subset hU_open hU_sub ht hs
  obtain ⟨_, hnot_t, _, _⟩ := leftEnd_props hU_open hU_sub ht
  obtain ⟨_, hnot_s, _, _⟩ := leftEnd_props hU_open hU_sub hsU
  refine le_antisymm ?_ (le_leftEnd_of_notMem hs.1.le hnot_t)
  by_contra hgt
  have hlt : leftEnd U t < leftEnd U s := not_le.mp hgt
  obtain ⟨_, _, hls_lt, _⟩ := leftEnd_props hU_open hU_sub hsU
  have hmem_Ioo : leftEnd U s ∈ Ioo (leftEnd U t) (rightEnd U t) :=
    ⟨hlt, hls_lt.trans hs.2⟩
  exact hnot_s (Ioo_leftEnd_rightEnd_subset hU_open hU_sub ht hmem_Ioo)
private lemma rightEnd_eq_of_mem_Ioo {U : Set ℝ} (hU_open : IsOpen U) (hU_sub : U ⊆ Ioo 0 1)
    {t s : ℝ} (ht : t ∈ U) (hs : s ∈ Ioo (leftEnd U t) (rightEnd U t)) :
    rightEnd U s = rightEnd U t := by
  have hsU : s ∈ U := Ioo_leftEnd_rightEnd_subset hU_open hU_sub ht hs
  obtain ⟨_, hnot_t, _, _⟩ := rightEnd_props hU_open hU_sub ht
  obtain ⟨_, hnot_s, _, _⟩ := rightEnd_props hU_open hU_sub hsU
  refine le_antisymm (rightEnd_le_of_notMem hs.2.le hnot_t) ?_
  by_contra hlt
  have hgt : rightEnd U s < rightEnd U t := not_le.mp hlt
  obtain ⟨_, _, hrs_gt, _⟩ := rightEnd_props hU_open hU_sub hsU
  have hmem_Ioo : rightEnd U s ∈ Ioo (leftEnd U t) (rightEnd U t) :=
    ⟨hs.1.trans hrs_gt, hgt⟩
  exact hnot_s (Ioo_leftEnd_rightEnd_subset hU_open hU_sub ht hmem_Ioo)
private lemma leftEnd_mem_closure {U : Set ℝ} (hU_open : IsOpen U) (hU_sub : U ⊆ Ioo 0 1)
    {t : ℝ} (ht : t ∈ U) :
    leftEnd U t ∈ closure U := by
  obtain ⟨_, _, hlt, hsub⟩ := leftEnd_props hU_open hU_sub ht
  have hmem : leftEnd U t ∈ Icc (leftEnd U t) t := left_mem_Icc.mpr hlt.le
  rw [← closure_Ioo hlt.ne] at hmem
  exact closure_mono hsub hmem
private lemma rightEnd_mem_closure {U : Set ℝ} (hU_open : IsOpen U) (hU_sub : U ⊆ Ioo 0 1)
    {t : ℝ} (ht : t ∈ U) :
    rightEnd U t ∈ closure U := by
  obtain ⟨_, _, hlt, hsub⟩ := rightEnd_props hU_open hU_sub ht
  have hmem : rightEnd U t ∈ Icc t (rightEnd U t) := right_mem_Icc.mpr hlt.le
  rw [← closure_Ioo hlt.ne] at hmem
  exact closure_mono hsub hmem
private noncomputable def toCircleOfChart {Δ : Set S} {h : S → ℂ} {g : ℂ → S}
    (c : IsChart Δ h g) (x : S) : Circle := by
  classical
  exact if hx : x ∈ discBd Δ then
    (⟨h x, by
      show h x ∈ sphere (0 : ℂ) 1
      rw [← c.bd]
      exact mem_image_of_mem h hx⟩ : Circle)
  else (1 : Circle)
private lemma coe_toCircleOfChart {Δ : Set S} {h : S → ℂ} {g : ℂ → S}
    (c : IsChart Δ h g) {x : S} (hx : x ∈ discBd Δ) :
    ((toCircleOfChart c x : Circle) : ℂ) = h x := by
  dsimp [toCircleOfChart]
  simp [hx]
private lemma g_toCircleOfChart {Δ : Set S} {h : S → ℂ} {g : ℂ → S}
    (c : IsChart Δ h g) {x : S} (hx : x ∈ discBd Δ) :
    g ((toCircleOfChart c x : Circle) : ℂ) = x := by
  rw [coe_toCircleOfChart c hx]
  exact c.gh (GraphMinor.Surface.discBd_subset Δ hx)
private lemma exists_pushed_real_curve
    {Δ Y : Set S} {h : S → ℂ} {g : ℂ → S} (c : IsChart Δ h g)
    (arcBetween : Circle → Circle → unitInterval → Circle)
    (harc_cont : ∀ w₁ w₂ : Circle, Continuous (arcBetween w₁ w₂))
    (harc_ends : ∀ w₁ w₂ : Circle, arcBetween w₁ w₂ 0 = w₁ ∧ arcBetween w₁ w₂ 1 = w₂)
    (harc_mem : ∀ w₁ w₂ : Circle, g (w₁ : ℂ) ∈ Y ∩ discBd Δ → g (w₂ : ℂ) ∈ Y ∩ discBd Δ →
      ∀ τ : unitInterval, g ((arcBetween w₁ w₂ τ : Circle) : ℂ) ∈ Y ∩ discBd Δ)
    (harc_nhds : ∀ w₀ : Circle, g (w₀ : ℂ) ∈ Y ∩ discBd Δ → ∀ V ∈ 𝓝 w₀,
      ∃ W ∈ 𝓝 w₀, ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ τ : unitInterval, arcBetween w₁ w₂ τ ∈ V)
    {P : ℝ → S} (hP_cont : Continuous P)
    {U : Set ℝ} (hU_open : IsOpen U) (hU_sub : U ⊆ Ioo 0 1)
    (hP_bd : ∀ t ∈ closure U \ U, P t ∈ Y ∩ discBd Δ) :
    ∃ Ψ : ℝ → S, Continuous Ψ ∧
      (∀ t ∉ U, Ψ t = P t) ∧
      (∀ t ∈ U, Ψ t ∈ Y ∩ discBd Δ) := by
  classical
  let segMap (a b t : ℝ) : S :=
    g ((arcBetween (toCircleOfChart c (P a)) (toCircleOfChart c (P b))
      (projIcc 0 1 zero_le_one ((t - a) / (b - a))) : Circle) : ℂ)
  have hseg_cont : ∀ a b : ℝ, Continuous (segMap a b) := by
    intro a b
    have hτ_cont : Continuous (fun t : ℝ => projIcc 0 1 zero_le_one ((t - a) / (b - a))) :=
      continuous_projIcc.comp ((continuous_id.sub continuous_const).div_const _)
    have harc_t : Continuous (fun t : ℝ =>
        ((arcBetween (toCircleOfChart c (P a)) (toCircleOfChart c (P b))
          (projIcc 0 1 zero_le_one ((t - a) / (b - a))) : Circle) : ℂ)) :=
      continuous_subtype_val.comp ((harc_cont _ _).comp hτ_cont)
    exact c.gc.comp_continuous harc_t fun t => sphere_subset_closedBall (arcBetween _ _ _).2
  let Ψ : ℝ → S := fun t => if t ∈ U then segMap (leftEnd U t) (rightEnd U t) t else P t
  have hΨ_notMem : ∀ t ∉ U, Ψ t = P t := fun t ht => by simp [Ψ, ht]
  have hΨ_mem : ∀ t ∈ U, Ψ t ∈ Y ∩ discBd Δ := by
    intro t ht
    simp only [Ψ, ht, ↓reduceIte]
    have ha_cl : leftEnd U t ∈ closure U \ U :=
      ⟨leftEnd_mem_closure hU_open hU_sub ht, (leftEnd_props hU_open hU_sub ht).2.1⟩
    have hb_cl : rightEnd U t ∈ closure U \ U :=
      ⟨rightEnd_mem_closure hU_open hU_sub ht, (rightEnd_props hU_open hU_sub ht).2.1⟩
    have ha_Y : P (leftEnd U t) ∈ Y ∩ discBd Δ := hP_bd _ ha_cl
    have hb_Y : P (rightEnd U t) ∈ Y ∩ discBd Δ := hP_bd _ hb_cl
    have hga : g ((toCircleOfChart c (P (leftEnd U t)) : Circle) : ℂ) ∈ Y ∩ discBd Δ := by
      rw [g_toCircleOfChart c ha_Y.2]
      exact ha_Y
    have hgb : g ((toCircleOfChart c (P (rightEnd U t)) : Circle) : ℂ) ∈ Y ∩ discBd Δ := by
      rw [g_toCircleOfChart c hb_Y.2]
      exact hb_Y
    exact harc_mem _ _ hga hgb _
  refine ⟨Ψ, continuous_iff_continuousAt.mpr fun t₀ => ?_, hΨ_notMem, hΨ_mem⟩
  by_cases ht₀U : t₀ ∈ U
  · obtain ⟨_, _, ha_lt, _⟩ := leftEnd_props hU_open hU_sub ht₀U
    obtain ⟨_, _, hb_gt, _⟩ := rightEnd_props hU_open hU_sub ht₀U
    have hIoo_nhds : Ioo (leftEnd U t₀) (rightEnd U t₀) ∈ 𝓝 t₀ :=
      Ioo_mem_nhds ha_lt hb_gt
    have heq : Ψ =ᶠ[𝓝 t₀] segMap (leftEnd U t₀) (rightEnd U t₀) := by
      filter_upwards [hIoo_nhds] with t ht
      have htU : t ∈ U := Ioo_leftEnd_rightEnd_subset hU_open hU_sub ht₀U ht
      simp only [Ψ, htU, ↓reduceIte, leftEnd_eq_of_mem_Ioo hU_open hU_sub ht₀U ht,
        rightEnd_eq_of_mem_Ioo hU_open hU_sub ht₀U ht]
    exact (hseg_cont _ _).continuousAt.congr heq.symm
  · by_cases ht₀_cl : t₀ ∈ closure U
    · have ht₀_bd : P t₀ ∈ Y ∩ discBd Δ := hP_bd t₀ ⟨ht₀_cl, ht₀U⟩
      let w₀ : Circle := toCircleOfChart c (P t₀)
      have hgw₀ : g (w₀ : ℂ) = P t₀ := g_toCircleOfChart c ht₀_bd.2
      have hΨ_t₀ : Ψ t₀ = P t₀ := by simp [Ψ, ht₀U]
      have hdelta : ∀ N ∈ 𝓝 (P t₀), ∃ δ > 0,
          (∀ s : ℝ, |s - t₀| < δ → P s ∈ N) ∧
          (∀ a b : ℝ, a ∈ closure U \ U → b ∈ closure U \ U →
            |a - t₀| < δ → |b - t₀| < δ → ∀ t : ℝ, segMap a b t ∈ N) := by
        intro N hN
        have hg_circle_cont : Continuous (fun w : Circle => g (w : ℂ)) :=
          c.gc.comp_continuous continuous_subtype_val (fun w => sphere_subset_closedBall w.2)
        have hV : (fun w : Circle => g (w : ℂ)) ⁻¹' N ∈ 𝓝 w₀ :=
          hg_circle_cont.continuousAt (hgw₀.symm ▸ hN)
        obtain ⟨W, hW_nhds, hW_sub⟩ :=
          harc_nhds w₀ (hgw₀.symm ▸ ht₀_bd) _ hV
        obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hW_nhds
        have hcw₀ : (w₀ : ℂ) = h (P t₀) := coe_toCircleOfChart c ht₀_bd.2
        have hh_at : ContinuousWithinAt h Δ (P t₀) :=
          c.hc (P t₀) (GraphMinor.Surface.discBd_subset Δ ht₀_bd.2)
        have hball_nhds : Metric.ball (h (P t₀)) ε ∈ 𝓝 (h (P t₀)) :=
          Metric.ball_mem_nhds _ hε_pos
        obtain ⟨M, hM_nhds, hM_sub⟩ :=
          mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hh_at hball_nhds)
        have hP_pre : P ⁻¹' (N ∩ M) ∈ 𝓝 t₀ :=
          hP_cont.continuousAt (Filter.inter_mem hN hM_nhds)
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hP_pre
        refine ⟨δ, hδ_pos, fun s hs => (hδ_sub (by simpa [Real.dist_eq] using hs)).1,
          fun a b ha hb ha_lt hb_lt t => ?_⟩
        have ha_bd : P a ∈ Y ∩ discBd Δ := hP_bd a ha
        have hb_bd : P b ∈ Y ∩ discBd Δ := hP_bd b hb
        have ha_M : P a ∈ M := (hδ_sub (by simpa [Real.dist_eq] using ha_lt)).2
        have hb_M : P b ∈ M := (hδ_sub (by simpa [Real.dist_eq] using hb_lt)).2
        have ha_ball : h (P a) ∈ Metric.ball (h (P t₀)) ε := hM_sub ⟨ha_M, GraphMinor.Surface.discBd_subset Δ ha_bd.2⟩
        have hb_ball : h (P b) ∈ Metric.ball (h (P t₀)) ε := hM_sub ⟨hb_M, GraphMinor.Surface.discBd_subset Δ hb_bd.2⟩
        have ha_W : toCircleOfChart c (P a) ∈ W := by
          apply hε_sub
          rw [Metric.mem_ball]
          change dist ((toCircleOfChart c (P a) : Circle) : ℂ) (w₀ : ℂ) < ε
          rw [coe_toCircleOfChart c ha_bd.2, hcw₀]
          exact Metric.mem_ball.mp ha_ball
        have hb_W : toCircleOfChart c (P b) ∈ W := by
          apply hε_sub
          rw [Metric.mem_ball]
          change dist ((toCircleOfChart c (P b) : Circle) : ℂ) (w₀ : ℂ) < ε
          rw [coe_toCircleOfChart c hb_bd.2, hcw₀]
          exact Metric.mem_ball.mp hb_ball
        exact hW_sub _ ha_W _ hb_W _
      rw [continuousAt_iff_continuous_left_right]
      constructor
      · 
        by_cases hleft_in : ∃ s₀ < t₀, Ioo s₀ t₀ ⊆ U
        · obtain ⟨s₀, hs₀_lt, hs₀_sub⟩ := hleft_in
          let t_mid : ℝ := (s₀ + t₀) / 2
          have ht_mid_mem : t_mid ∈ Ioo s₀ t₀ := by
            change (s₀ + t₀) / 2 ∈ Ioo s₀ t₀
            exact ⟨by linarith, by linarith⟩
          have ht_mid_U : t_mid ∈ U := hs₀_sub ht_mid_mem
          have hr_eq : rightEnd U t_mid = t₀ := by
            obtain ⟨_, hr_not, htm_lt_r, _⟩ := rightEnd_props hU_open hU_sub ht_mid_U
            refine le_antisymm (rightEnd_le_of_notMem ht_mid_mem.2.le ht₀U) ?_
            by_contra hlt
            have hlt' : rightEnd U t_mid < t₀ := not_le.mp hlt
            exact hr_not (hs₀_sub ⟨ht_mid_mem.1.trans htm_lt_r, hlt'⟩)
          let a₀ : ℝ := leftEnd U t_mid
          obtain ⟨_, _, ha₀_lt_tm, _⟩ := leftEnd_props hU_open hU_sub ht_mid_U
          have ha₀_lt_t₀ : a₀ < t₀ := ha₀_lt_tm.trans ht_mid_mem.2
          have hIoc_nhds : Ioc a₀ t₀ ∈ 𝓝[≤] t₀ := Ioc_mem_nhdsLE ha₀_lt_t₀
          have heq : Ψ =ᶠ[𝓝[≤] t₀] segMap a₀ t₀ := by
            filter_upwards [hIoc_nhds] with t ht
            rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
            · rw [ht_eq]
              dsimp [segMap]
              have hdiv : (t₀ - a₀) / (t₀ - a₀) = 1 := div_self (sub_ne_zero.mpr ha₀_lt_t₀.ne')
              have hproj : projIcc 0 1 zero_le_one ((t₀ - a₀) / (t₀ - a₀)) = 1 := by
                ext
                simp [hdiv]
              rw [hΨ_t₀, hproj, (harc_ends _ _).2, hgw₀]
            · have ht_Ioo : t ∈ Ioo (leftEnd U t_mid) (rightEnd U t_mid) := by
                rw [hr_eq]
                exact ⟨ht.1, ht_lt⟩
              have htU : t ∈ U := Ioo_leftEnd_rightEnd_subset hU_open hU_sub ht_mid_U ht_Ioo
              simp only [Ψ, htU, ↓reduceIte, leftEnd_eq_of_mem_Ioo hU_open hU_sub ht_mid_U ht_Ioo,
                rightEnd_eq_of_mem_Ioo hU_open hU_sub ht_mid_U ht_Ioo, hr_eq]
              rfl
          exact ((hseg_cont a₀ t₀).continuousAt.continuousWithinAt).congr_of_eventuallyEq
            heq (by
              dsimp [segMap]
              have hdiv : (t₀ - a₀) / (t₀ - a₀) = 1 := div_self (sub_ne_zero.mpr ha₀_lt_t₀.ne')
              have hproj : projIcc 0 1 zero_le_one ((t₀ - a₀) / (t₀ - a₀)) = 1 := by
                ext; simp [hdiv]
              rw [hΨ_t₀, hproj, (harc_ends _ _).2, hgw₀])
        · rw [ContinuousWithinAt, Filter.tendsto_def]
          intro N hN
          rw [hΨ_t₀] at hN
          obtain ⟨δ, hδ_pos, hδ_P, hδ_seg⟩ := hdelta N hN
          have hnot_sub : ¬ (Ioo (t₀ - δ) t₀ ⊆ U) := fun h => hleft_in ⟨t₀ - δ, by linarith, h⟩
          obtain ⟨s₀, hs₀_Ioo, hs₀_notU⟩ := not_subset.mp hnot_sub
          have hs₀_nhds : Ioc s₀ t₀ ∈ 𝓝[≤] t₀ := Ioc_mem_nhdsLE hs₀_Ioo.2
          filter_upwards [hs₀_nhds] with t ht
          change Ψ t ∈ N
          by_cases htU : t ∈ U
          · simp only [Ψ, htU, ↓reduceIte]
            have ha_cl : leftEnd U t ∈ closure U \ U :=
              ⟨leftEnd_mem_closure hU_open hU_sub htU, (leftEnd_props hU_open hU_sub htU).2.1⟩
            have hb_cl : rightEnd U t ∈ closure U \ U :=
              ⟨rightEnd_mem_closure hU_open hU_sub htU, (rightEnd_props hU_open hU_sub htU).2.1⟩
            have hs₀_le_a : s₀ ≤ leftEnd U t := le_leftEnd_of_notMem ht.1.le hs₀_notU
            have ha_lt_t : leftEnd U t < t := (leftEnd_props hU_open hU_sub htU).2.2.1
            have ht_lt_b : t < rightEnd U t := (rightEnd_props hU_open hU_sub htU).2.2.1
            have hb_le_t₀ : rightEnd U t ≤ t₀ := rightEnd_le_of_notMem ht.2 ht₀U
            have ha_dist : |leftEnd U t - t₀| < δ := by
              rw [abs_lt]
              exact ⟨by linarith [hs₀_Ioo.1], by linarith⟩
            have hb_dist : |rightEnd U t - t₀| < δ := by
              rw [abs_lt]
              exact ⟨by linarith [hs₀_Ioo.1], by linarith⟩
            exact hδ_seg _ _ ha_cl hb_cl ha_dist hb_dist t
          · simp only [Ψ, htU, ↓reduceIte]
            apply hδ_P
            rw [abs_lt]
            exact ⟨by linarith [hs₀_Ioo.1, ht.1], by linarith [ht.2]⟩
      · 
        by_cases hright_in : ∃ s₁ > t₀, Ioo t₀ s₁ ⊆ U
        · obtain ⟨s₁, hs₁_gt, hs₁_sub⟩ := hright_in
          let t_mid : ℝ := (t₀ + s₁) / 2
          have ht_mid_mem : t_mid ∈ Ioo t₀ s₁ := by
            change (t₀ + s₁) / 2 ∈ Ioo t₀ s₁
            exact ⟨by linarith, by linarith⟩
          have ht_mid_U : t_mid ∈ U := hs₁_sub ht_mid_mem
          have hl_eq : leftEnd U t_mid = t₀ := by
            obtain ⟨_, hl_not, hl_lt_tm, _⟩ := leftEnd_props hU_open hU_sub ht_mid_U
            refine le_antisymm ?_ (le_leftEnd_of_notMem ht_mid_mem.1.le ht₀U)
            by_contra hgt
            have hgt' : t₀ < leftEnd U t_mid := not_le.mp hgt
            exact hl_not (hs₁_sub ⟨hgt', hl_lt_tm.trans ht_mid_mem.2⟩)
          let b₀ : ℝ := rightEnd U t_mid
          obtain ⟨_, _, htm_lt_b₀, _⟩ := rightEnd_props hU_open hU_sub ht_mid_U
          have ht₀_lt_b₀ : t₀ < b₀ := ht_mid_mem.1.trans htm_lt_b₀
          have hIco_nhds : Ico t₀ b₀ ∈ 𝓝[≥] t₀ := Ico_mem_nhdsGE ht₀_lt_b₀
          have heq : Ψ =ᶠ[𝓝[≥] t₀] segMap t₀ b₀ := by
            filter_upwards [hIco_nhds] with t ht
            rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
            · dsimp [segMap]
              have hproj : projIcc 0 1 zero_le_one ((t₀ - t₀) / (b₀ - t₀)) = 0 := by
                ext
                simp
              rw [hΨ_t₀, hproj, (harc_ends _ _).1, hgw₀]
            · have ht_Ioo : t ∈ Ioo (leftEnd U t_mid) (rightEnd U t_mid) := by
                rw [hl_eq]
                exact ⟨ht_gt, ht.2⟩
              have htU : t ∈ U := Ioo_leftEnd_rightEnd_subset hU_open hU_sub ht_mid_U ht_Ioo
              simp only [Ψ, htU, ↓reduceIte, leftEnd_eq_of_mem_Ioo hU_open hU_sub ht_mid_U ht_Ioo,
                rightEnd_eq_of_mem_Ioo hU_open hU_sub ht_mid_U ht_Ioo, hl_eq]
              rfl
          exact ((hseg_cont t₀ b₀).continuousAt.continuousWithinAt).congr_of_eventuallyEq
            heq (by
              dsimp [segMap]
              have hproj : projIcc 0 1 zero_le_one ((t₀ - t₀) / (b₀ - t₀)) = 0 := by
                ext; simp
              rw [hΨ_t₀, hproj, (harc_ends _ _).1, hgw₀])
        · rw [ContinuousWithinAt, Filter.tendsto_def]
          intro N hN
          rw [hΨ_t₀] at hN
          obtain ⟨δ, hδ_pos, hδ_P, hδ_seg⟩ := hdelta N hN
          have hnot_sub : ¬ (Ioo t₀ (t₀ + δ) ⊆ U) := fun h => hright_in ⟨t₀ + δ, by linarith, h⟩
          obtain ⟨s₁, hs₁_Ioo, hs₁_notU⟩ := not_subset.mp hnot_sub
          have hs₁_nhds : Ico t₀ s₁ ∈ 𝓝[≥] t₀ := Ico_mem_nhdsGE hs₁_Ioo.1
          filter_upwards [hs₁_nhds] with t ht
          change Ψ t ∈ N
          by_cases htU : t ∈ U
          · simp only [Ψ, htU, ↓reduceIte]
            have ha_cl : leftEnd U t ∈ closure U \ U :=
              ⟨leftEnd_mem_closure hU_open hU_sub htU, (leftEnd_props hU_open hU_sub htU).2.1⟩
            have hb_cl : rightEnd U t ∈ closure U \ U :=
              ⟨rightEnd_mem_closure hU_open hU_sub htU, (rightEnd_props hU_open hU_sub htU).2.1⟩
            have ht₀_le_a : t₀ ≤ leftEnd U t := le_leftEnd_of_notMem ht.1 ht₀U
            have ha_lt_t : leftEnd U t < t := (leftEnd_props hU_open hU_sub htU).2.2.1
            have ht_lt_b : t < rightEnd U t := (rightEnd_props hU_open hU_sub htU).2.2.1
            have hb_le_s₁ : rightEnd U t ≤ s₁ := rightEnd_le_of_notMem ht.2.le hs₁_notU
            have ha_dist : |leftEnd U t - t₀| < δ := by
              rw [abs_lt]
              exact ⟨by linarith, by linarith [hs₁_Ioo.2]⟩
            have hb_dist : |rightEnd U t - t₀| < δ := by
              rw [abs_lt]
              exact ⟨by linarith, by linarith [hs₁_Ioo.2]⟩
            exact hδ_seg _ _ ha_cl hb_cl ha_dist hb_dist t
          · simp only [Ψ, htU, ↓reduceIte]
            apply hδ_P
            rw [abs_lt]
            exact ⟨by linarith [ht.1], by linarith [hs₁_Ioo.2, ht.2]⟩
    · have hcompl_open : IsOpen (closure U)ᶜ := isClosed_closure.isOpen_compl
      have hcompl_nhds : (closure U)ᶜ ∈ 𝓝 t₀ := hcompl_open.mem_nhds ht₀_cl
      have heq : Ψ =ᶠ[𝓝 t₀] P := by
        filter_upwards [hcompl_nhds] with t ht
        have ht_notU : t ∉ U := fun htU => ht (subset_closure htU)
        simp [Ψ, ht_notU]
      exact hP_cont.continuousAt.congr heq.symm
private lemma disc_interior_curve_homotopy_of_exists_notMem
    (hS : IsSurface S) {Δ Y : Set S} (hΔ : IsClosedDisc Δ)
    (hY_arc : IsArcConnected (Y ∩ discBd Δ))
    (φ : C(Circle, S)) (hφ : range φ ⊆ Y ∪ (Δ \ discBd Δ))
    {z_base : Circle} (hz_base : φ z_base ∉ Δ \ discBd Δ) :
    ∃ ψ : C(Circle, S), range ψ ⊆ Y ∧ range ψ ⊆ range φ ∪ discBd Δ ∧
      ClosedCurvesHomotopicIn univ φ ψ := by
  have : T2Space S := hS.2.1
  obtain ⟨h, g, c, arcBetween, harc_cont, harc_ends, harc_mem, harc_nhds⟩ :=
    exists_chart_and_arcBetween hS hΔ hY_arc
  have hΔ_compact : IsCompact Δ := by
    rw [← c.g_closedBall]
    exact (isCompact_closedBall 0 1).image_of_continuousOn c.gc
  have hΔ_closed : IsClosed Δ := hΔ_compact.isClosed
  have hint_eq : Δ \ discBd Δ = g '' ball 0 1 := by
    have h1 := c.g_closedBall
    have h2 := c.g_sphere
    rw [← h2, ← h1, ← c.g_sdiff Subset.rfl sphere_subset_closedBall]
    congr 1
    ext w
    simp only [Set.mem_sdiff, mem_closedBall_zero_iff, mem_sphere_zero_iff_norm, mem_ball_zero_iff]
    exact ⟨fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2, fun h1 => ⟨h1.le, h1.ne⟩⟩
  have hint_open : IsOpen (Δ \ discBd Δ) := by
    rw [hint_eq]
    exact c.isOpen_image_ball hS.2.2
  let Z : Set Circle := {z : Circle | φ z ∈ Δ \ discBd Δ}
  have hZ_open : IsOpen Z := hint_open.preimage φ.continuous
  have hz_base_notZ : z_base ∉ Z := hz_base
  let E : ℝ → Circle := fun t => z_base * Circle.exp (2 * Real.pi * t)
  have hE_cont : Continuous E := by
    dsimp [E]
    fun_prop
  have hE0 : E 0 = z_base := by simp [E]
  have hE1 : E 1 = z_base := by simp [E, Circle.exp_two_pi]
  let E_Icc : C(unitInterval, Circle) := ⟨fun t => E t.1, hE_cont.comp continuous_subtype_val⟩
  have hE_Icc_surj : Surjective E_Icc := by
    intro z
    have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
    let w : Circle := z_base⁻¹ * z
    let θ : ℝ := toIcoMod h2pi 0 (Complex.arg (w : ℂ))
    have hθ_mem : θ ∈ Ico 0 (2 * Real.pi) := by
      simpa using toIcoMod_mem_Ico h2pi 0 (Complex.arg (w : ℂ))
    have hexp_θ : Circle.exp θ = w := by
      have h1 : θ = Complex.arg (w : ℂ) - toIcoDiv h2pi 0 (Complex.arg (w : ℂ)) • (2 * Real.pi) := rfl
      have h2 : Circle.exp θ = Circle.exp (Complex.arg (w : ℂ)) := by
        rw [h1, zsmul_eq_mul]
        exact Circle.exp_eq_exp.mpr ⟨-toIcoDiv h2pi 0 (Complex.arg (w : ℂ)), by push_cast; ring⟩
      exact h2.trans (Circle.exp_arg w)
    let t : ℝ := θ / (2 * Real.pi)
    have ht_mem : t ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg hθ_mem.1 h2pi.le, (div_le_one h2pi).mpr hθ_mem.2.le⟩
    refine ⟨⟨t, ht_mem⟩, ?_⟩
    show z_base * Circle.exp (2 * Real.pi * (θ / (2 * Real.pi))) = z
    rw [mul_div_cancel₀ θ h2pi.ne', hexp_θ, mul_inv_cancel_left]
  have hE_quot : Topology.IsQuotientMap E_Icc :=
    Topology.IsQuotientMap.of_surjective_continuous hE_Icc_surj E_Icc.continuous
  let P : ℝ → S := φ ∘ E
  have hP_cont : Continuous P := φ.continuous.comp hE_cont
  let U : Set ℝ := Ioo 0 1 ∩ E ⁻¹' Z
  have hU_open : IsOpen U := isOpen_Ioo.inter (hZ_open.preimage hE_cont)
  have hU_sub : U ⊆ Ioo 0 1 := inter_subset_left
  have hU_iff_on_Icc : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ U ↔ E t ∈ Z := by
    intro t ht
    constructor
    · exact fun h => h.2
    · intro hEZ
      refine ⟨⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, hEZ⟩
      · rintro rfl
        exact hz_base_notZ (hE0 ▸ hEZ)
      · rintro rfl
        exact hz_base_notZ (hE1 ▸ hEZ)
  have hP_bd : ∀ t ∈ closure U \ U, P t ∈ Y ∩ discBd Δ := by
    intro t ⟨ht_cl, ht_notU⟩
    have ht_Icc : t ∈ Icc (0 : ℝ) 1 := by
      rw [← closure_Ioo (zero_ne_one' ℝ)]
      exact closure_mono hU_sub ht_cl
    have hEt_notZ : E t ∉ Z := fun hEZ => ht_notU ((hU_iff_on_Icc t ht_Icc).mpr hEZ)
    have hPt_Y : P t ∈ Y := (hφ (mem_range_self (E t))).resolve_right hEt_notZ
    have hU_in_Δ : U ⊆ P ⁻¹' Δ := fun s hs => hs.2.1
    have hPt_Δ : P t ∈ Δ := by
      have hcl_Δ : IsClosed (P ⁻¹' Δ) := hΔ_closed.preimage hP_cont
      exact hcl_Δ.closure_subset_iff.mpr hU_in_Δ ht_cl
    have hPt_bd : P t ∈ discBd Δ := by
      by_contra hnot_bd
      exact hEt_notZ ⟨hPt_Δ, hnot_bd⟩
    exact ⟨hPt_Y, hPt_bd⟩
  obtain ⟨Ψ, hΨ_cont, hΨ_notMem, hΨ_mem⟩ :=
    exists_pushed_real_curve c arcBetween harc_cont harc_ends harc_mem harc_nhds
      hP_cont hU_open hU_sub hP_bd
  let Ψ_Icc : C(unitInterval, S) := ⟨fun t => Ψ t.1, hΨ_cont.comp continuous_subtype_val⟩
  have hΨ_factors : Function.FactorsThrough Ψ_Icc E_Icc := by
    intro s t hst
    have hexp_eq : Circle.exp (2 * Real.pi * (s : ℝ)) = Circle.exp (2 * Real.pi * (t : ℝ)) :=
      mul_left_cancel (show z_base * Circle.exp (2 * Real.pi * (s : ℝ)) =
        z_base * Circle.exp (2 * Real.pi * (t : ℝ)) from hst)
    have hinj : InjOn (fun x : ℝ => Circle.exp (2 * Real.pi * x)) (Ico 0 1) := by
      intro x hx y hy hxy
      have hx' : 2 * Real.pi * x ∈ Ico 0 (2 * Real.pi) :=
        ⟨mul_nonneg Real.two_pi_pos.le hx.1, by nlinarith [hx.2, Real.pi_pos]⟩
      have hy' : 2 * Real.pi * y ∈ Ico 0 (2 * Real.pi) :=
        ⟨mul_nonneg Real.two_pi_pos.le hy.1, by nlinarith [hy.2, Real.pi_pos]⟩
      have hmul := Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by linarith) hx' hy' hxy
      exact mul_left_cancel₀ Real.two_pi_pos.ne' hmul
    have h0_notU : (0 : ℝ) ∉ U := fun h => (hU_sub h).1.ne rfl
    have h1_notU : (1 : ℝ) ∉ U := fun h => (hU_sub h).2.ne rfl
    have hΨ01 : Ψ 0 = Ψ 1 := by
      rw [hΨ_notMem 0 h0_notU, hΨ_notMem 1 h1_notU]
      show φ (E 0) = φ (E 1)
      rw [hE0, hE1]
    rcases eq_or_lt_of_le s.2.2 with hs1 | hs_lt
    · rcases eq_or_lt_of_le t.2.2 with ht1 | ht_lt
      · have : s = t := Subtype.ext (hs1.trans ht1.symm)
        rw [this]
      · have ht0 : (t : ℝ) = 0 := by
          apply hinj ⟨t.2.1, ht_lt⟩ ⟨le_rfl, zero_lt_one⟩
          change Circle.exp (2 * Real.pi * (t : ℝ)) = Circle.exp (2 * Real.pi * 0)
          rw [mul_zero, Circle.exp_zero, ← hexp_eq, hs1, mul_one, Circle.exp_two_pi]
        show Ψ s.1 = Ψ t.1
        rw [hs1, ht0, hΨ01]
    · rcases eq_or_lt_of_le t.2.2 with ht1 | ht_lt
      · have hs0 : (s : ℝ) = 0 := by
          apply hinj ⟨s.2.1, hs_lt⟩ ⟨le_rfl, zero_lt_one⟩
          change Circle.exp (2 * Real.pi * (s : ℝ)) = Circle.exp (2 * Real.pi * 0)
          rw [mul_zero, Circle.exp_zero, hexp_eq, ht1, mul_one, Circle.exp_two_pi]
        show Ψ s.1 = Ψ t.1
        rw [hs0, ht1, hΨ01]
      · have hst_eq : (s : ℝ) = (t : ℝ) := hinj ⟨s.2.1, hs_lt⟩ ⟨t.2.1, ht_lt⟩ hexp_eq
        show Ψ s.1 = Ψ t.1
        rw [hst_eq]
  let ψ : C(Circle, S) := hE_quot.lift Ψ_Icc hΨ_factors
  have hψ_comp : ∀ t : unitInterval, ψ (E_Icc t) = Ψ t.1 := by
    intro t
    exact ContinuousMap.congr_fun (hE_quot.lift_comp Ψ_Icc hΨ_factors) t
  have hψ_outside : ∀ z : Circle, z ∉ Z → ψ z = φ z := by
    intro z hz
    obtain ⟨t, rfl⟩ := hE_Icc_surj z
    rw [hψ_comp t]
    have ht_notU : t.1 ∉ U := fun htU => hz ((hU_iff_on_Icc t.1 t.2).mp htU)
    exact hΨ_notMem t.1 ht_notU
  have hψ_inside : ∀ z : Circle, z ∈ Z → ψ z ∈ Y ∩ discBd Δ := by
    intro z hz
    obtain ⟨t, rfl⟩ := hE_Icc_surj z
    rw [hψ_comp t]
    have htU : t.1 ∈ U := (hU_iff_on_Icc t.1 t.2).mpr hz
    exact hΨ_mem t.1 htU
  refine ⟨ψ, ?_, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    by_cases hz : z ∈ Z
    · exact (hψ_inside z hz).1
    · rw [hψ_outside z hz]
      exact (hφ (mem_range_self z)).resolve_right hz
  · rintro _ ⟨z, rfl⟩
    by_cases hz : z ∈ Z
    · exact Or.inr (hψ_inside z hz).2
    · rw [hψ_outside z hz]
      exact Or.inl (mem_range_self z)
  · 
    have hφ_clZ : ∀ z ∈ closure Z, φ z ∈ Δ := by
      have hZ_in_Δ : Z ⊆ φ ⁻¹' Δ := fun z hz => hz.1
      have hcl_Δ : IsClosed (φ ⁻¹' Δ) := hΔ_closed.preimage φ.continuous
      exact fun z hz => hcl_Δ.closure_subset_iff.mpr hZ_in_Δ hz
    have hψ_clZ : ∀ z ∈ closure Z, ψ z ∈ Δ := by
      intro z hz
      by_cases hzZ : z ∈ Z
      · exact GraphMinor.Surface.discBd_subset Δ (hψ_inside z hzZ).2
      · rw [hψ_outside z hzZ]
        exact hφ_clZ z hz
    let Θ_fun : Circle × unitInterval → S := by
      classical
      exact fun p =>
        if p.1 ∈ closure Z then
          g ((1 - (p.2 : ℝ)) • h (φ p.1) + (p.2 : ℝ) • h (ψ p.1))
        else φ p.1
    have hΘ_eq_outside : ∀ p : Circle × unitInterval, p.1 ∉ Z → Θ_fun p = φ p.1 := by
      intro p hp
      dsimp [Θ_fun]
      split_ifs with hp_cl
      · change g ((1 - (p.2 : ℝ)) • h (φ p.1) + (p.2 : ℝ) • h (ψ p.1)) = φ p.1
        have h1 : (1 - (p.2 : ℝ)) • h (φ p.1) + (p.2 : ℝ) • h (ψ p.1) = h (φ p.1) := by
          rw [hψ_outside p.1 hp, ← add_smul, sub_add_cancel, one_smul]
        rw [h1, c.gh (hφ_clZ p.1 hp_cl)]
      · rfl
    have hΘ_cont : Continuous Θ_fun := by
      have hcl1 : IsClosed (closure Z ×ˢ (univ : Set unitInterval)) :=
        isClosed_closure.prod isClosed_univ
      have hcl2 : IsClosed (Zᶜ ×ˢ (univ : Set unitInterval)) :=
        hZ_open.isClosed_compl.prod isClosed_univ
      have hunion : (closure Z ×ˢ (univ : Set unitInterval)) ∪
          (Zᶜ ×ˢ (univ : Set unitInterval)) = univ := by
        ext p
        simp only [mem_union, mem_prod, mem_univ, and_true, mem_compl_iff, iff_true]
        by_cases hp : p.1 ∈ Z
        · exact Or.inl (subset_closure hp)
        · exact Or.inr hp
      have hcont1 : ContinuousOn Θ_fun (closure Z ×ˢ (univ : Set unitInterval)) := by
        have hcont_g : ContinuousOn
            (fun p : Circle × unitInterval =>
              g ((1 - (p.2 : ℝ)) • h (φ p.1) + (p.2 : ℝ) • h (ψ p.1)))
            (closure Z ×ˢ (univ : Set unitInterval)) := by
          have hhφ : ContinuousOn (fun p : Circle × unitInterval => h (φ p.1))
              (closure Z ×ˢ (univ : Set unitInterval)) :=
            c.hc.comp (φ.continuous.comp continuous_fst).continuousOn
              (fun p hp => hφ_clZ p.1 hp.1)
          have hhψ : ContinuousOn (fun p : Circle × unitInterval => h (ψ p.1))
              (closure Z ×ˢ (univ : Set unitInterval)) :=
            c.hc.comp (ψ.continuous.comp continuous_fst).continuousOn
              (fun p hp => hψ_clZ p.1 hp.1)
          have ht : ContinuousOn (fun p : Circle × unitInterval => (p.2 : ℝ))
              (closure Z ×ˢ (univ : Set unitInterval)) :=
            (continuous_subtype_val.comp continuous_snd).continuousOn
          have hL : ContinuousOn
              (fun p : Circle × unitInterval =>
                (1 - (p.2 : ℝ)) • h (φ p.1) + (p.2 : ℝ) • h (ψ p.1))
              (closure Z ×ˢ (univ : Set unitInterval)) :=
            ((continuousOn_const.sub ht).smul hhφ).add (ht.smul hhψ)
          refine c.gc.comp hL fun p hp => ?_
          exact convex_closedBall (0 : ℂ) 1
            (c.hm (hφ_clZ p.1 hp.1)) (c.hm (hψ_clZ p.1 hp.1))
            (sub_nonneg.mpr p.2.2.2) p.2.2.1 (sub_add_cancel 1 (p.2 : ℝ))
        refine hcont_g.congr fun p hp => ?_
        have hp_cl : p.1 ∈ closure Z := hp.1
        simp [Θ_fun, hp_cl]
      have hcont2 : ContinuousOn Θ_fun (Zᶜ ×ˢ (univ : Set unitInterval)) := by
        refine (φ.continuous.comp continuous_fst).continuousOn.congr fun p hp => ?_
        exact hΘ_eq_outside p hp.1
      rw [← continuousOn_univ, ← hunion]
      exact hcont1.union_of_isClosed hcont2 hcl1 hcl2
    refine ⟨⟨Θ_fun, hΘ_cont⟩, fun _ => mem_univ _, fun z => ?_, fun z => ?_⟩
    · dsimp [Θ_fun]
      split_ifs with hz_cl
      · show g ((1 - (0 : ℝ)) • h (φ z) + (0 : ℝ) • h (ψ z)) = φ z
        simp [c.gh (hφ_clZ z hz_cl)]
      · rfl
    · by_cases hz : z ∈ Z
      · have hz_cl : z ∈ closure Z := subset_closure hz
        show Θ_fun (z, 1) = ψ z
        simp only [Θ_fun, hz_cl, ↓reduceIte]
        show g ((1 - (1 : ℝ)) • h (φ z) + (1 : ℝ) • h (ψ z)) = ψ z
        simp [c.gh (hψ_clZ z hz_cl)]
      · show Θ_fun (z, 1) = ψ z
        rw [hΘ_eq_outside (z, 1) hz, hψ_outside z hz]
theorem disc_interior_curve_homotopy
    (hS : IsSurface S) {Δ Y : Set S} (hΔ : IsClosedDisc Δ)
    (hY_arc : IsArcConnected (Y ∩ discBd Δ))
    (φ : C(Circle, S)) (hφ : range φ ⊆ Y ∪ (Δ \ discBd Δ))
    (hne : (∃ z : Circle, φ z ∉ Δ \ discBd Δ) ∨ (Y ∩ discBd Δ).Nonempty) :
    ∃ ψ : C(Circle, S), range ψ ⊆ Y ∧ range ψ ⊆ range φ ∪ discBd Δ ∧
      ClosedCurvesHomotopicIn univ φ ψ := by
  by_cases hex : ∃ z : Circle, φ z ∉ Δ \ discBd Δ
  · obtain ⟨z_base, hz_base⟩ := hex
    exact disc_interior_curve_homotopy_of_exists_notMem hS hΔ hY_arc φ hφ hz_base
  · obtain ⟨y₀, hy₀Y, hy₀_bd⟩ := hne.resolve_left hex
    push Not at hex
    have hφ_Δ : range φ ⊆ Δ := by
      rintro _ ⟨z, rfl⟩
      exact (hex z).1
    refine ⟨ContinuousMap.const Circle y₀, ?_, ?_,
      closedCurvesHomotopicIn_const_of_range_subset_disc hΔ (GraphMinor.Surface.discBd_subset Δ hy₀_bd) φ hφ_Δ⟩
    · rintro _ ⟨_, rfl⟩
      exact hy₀Y
    · rintro _ ⟨_, rfl⟩
      exact Or.inr hy₀_bd
theorem isFlat_union_disc_diff_discBd
    (hS : IsSurface S) {Δ Y : Set S} (hΔ : IsClosedDisc Δ)
    (hY_arc : IsArcConnected (Y ∩ discBd Δ)) (hY_flat : IsFlat Y) :
    IsFlat (Y ∪ (Δ \ discBd Δ)) := by
  intro φ hφ
  by_cases hex : ∃ z : Circle, φ z ∉ Δ \ discBd Δ
  · obtain ⟨ψ, hψY, _, ⟨Θ₁, _, hΘ₁0, hΘ₁1⟩⟩ :=
      disc_interior_curve_homotopy hS hΔ hY_arc φ hφ (Or.inl hex)
    obtain ⟨c₀, _, ⟨Θ₂, _, hΘ₂0, hΘ₂1⟩⟩ := hY_flat ψ hψY
    let t₁ : Circle × unitInterval → Circle × unitInterval :=
      fun p => (p.1, projIcc 0 1 zero_le_one (2 * (p.2 : ℝ)))
    let t₂ : Circle × unitInterval → Circle × unitInterval :=
      fun p => (p.1, projIcc 0 1 zero_le_one (2 * (p.2 : ℝ) - 1))
    have ht₁_cont : Continuous t₁ :=
      continuous_fst.prodMk (continuous_projIcc.comp (continuous_const.mul
        (continuous_subtype_val.comp continuous_snd)))
    have ht₂_cont : Continuous t₂ :=
      continuous_fst.prodMk (continuous_projIcc.comp
        ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const))
    let f₁ : Circle × unitInterval → S := Θ₁ ∘ t₁
    let f₂ : Circle × unitInterval → S := Θ₂ ∘ t₂
    have hf₁_cont : Continuous f₁ := Θ₁.continuous.comp ht₁_cont
    have hf₂_cont : Continuous f₂ := Θ₂.continuous.comp ht₂_cont
    let Ψ_fun : Circle × unitInterval → S :=
      fun p => if (p.2 : ℝ) ≤ 1 / 2 then f₁ p else f₂ p
    have hΨ_cont : Continuous Ψ_fun := by
      refine Continuous.if_le hf₁_cont hf₂_cont
        (continuous_subtype_val.comp continuous_snd) continuous_const ?_
      intro p hp
      have hp1 : projIcc 0 1 zero_le_one (2 * (p.2 : ℝ)) = 1 := by
        rw [hp]; ext; simp
      have hp0 : projIcc 0 1 zero_le_one (2 * (p.2 : ℝ) - 1) = 0 := by
        rw [hp]; ext; simp
      show Θ₁ (p.1, projIcc 0 1 zero_le_one (2 * (p.2 : ℝ))) =
        Θ₂ (p.1, projIcc 0 1 zero_le_one (2 * (p.2 : ℝ) - 1))
      rw [hp1, hp0, hΘ₁1 p.1, hΘ₂0 p.1]
    refine ⟨c₀, mem_univ c₀, ⟨Ψ_fun, hΨ_cont⟩, fun _ => mem_univ _, fun z => ?_, fun z => ?_⟩
    · have hle : ((0 : unitInterval) : ℝ) ≤ 1 / 2 := by norm_num
      have hp0 : projIcc 0 1 zero_le_one (2 * ((0 : unitInterval) : ℝ)) = 0 := by
        ext; change max (0 : ℝ) (min 1 (2 * 0)) = 0; norm_num
      show (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then f₁ (z, 0) else f₂ (z, 0)) = φ z
      simp only [hle, ↓reduceIte]
      show Θ₁ (z, projIcc 0 1 zero_le_one (2 * ((0 : unitInterval) : ℝ))) = φ z
      rw [hp0, hΘ₁0 z]
    · have hnot : ¬ (((1 : unitInterval) : ℝ) ≤ 1 / 2) := by norm_num
      have hp1 : projIcc 0 1 zero_le_one (2 * ((1 : unitInterval) : ℝ) - 1) = 1 := by
        ext; change max (0 : ℝ) (min 1 (2 * 1 - 1)) = 1; norm_num
      show (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then f₁ (z, 1) else f₂ (z, 1)) = c₀
      simp only [hnot, ↓reduceIte]
      show Θ₂ (z, projIcc 0 1 zero_le_one (2 * ((1 : unitInterval) : ℝ) - 1)) = c₀
      rw [hp1, hΘ₂1 z]
      rfl
  · push Not at hex
    have hφ_Δ : range φ ⊆ Δ := by
      rintro _ ⟨z, rfl⟩
      exact (hex z).1
    have hy₀ : φ 1 ∈ Δ := (hex 1).1
    exact ⟨φ 1, mem_univ _, closedCurvesHomotopicIn_const_of_range_subset_disc hΔ hy₀ φ hφ_Δ⟩
end GraphMinor.GM07
end
section
namespace GraphMinor.GM07
open Set Function Topology Metric Filter OnePoint GraphMinor.Surface GraphMinor.GM11

variable {S : Type} [TopologicalSpace S]
theorem not_isSphere_of_bd_ne_empty (hbd : bd S ≠ ∅) : ¬ IsSphere S := by
  rintro ⟨e⟩
  refine hbd (eq_empty_iff_forall_notMem.mpr fun x hx => hx ?_)
  obtain ⟨q, hq⟩ : ∃ q : OnePoint EuclideanPlane, q ≠ e x := by
    by_cases hp : e x = ∞
    · exact ⟨sph 0, hp ▸ sph_ne_infty 0⟩
    · exact ⟨∞, Ne.symm hp⟩
  obtain ⟨H, hH⟩ := exists_homeomorph_onePoint q
  rcases eq_infty_or_sph (H (e x)) with h | ⟨z, hz⟩
  · exact absurd (H.injective (h.trans hH.symm)) (Ne.symm hq)
  · have hemb : IsOpenEmbedding (fun w : ℂ => e.symm (H.symm (sph w))) :=
      e.symm.isOpenEmbedding.comp (H.symm.isOpenEmbedding.comp isOpenEmbedding_sph)
    have hxz : e.symm (H.symm (sph z)) = x := by
      rw [← hz, H.symm_apply_apply, e.symm_apply_apply]
    rw [← hxz]
    exact isInteriorPoint_of_isOpenEmbedding hemb
      ⟨ball z 1, isOpen_ball, mem_ball_self one_pos, exists_homeomorph_ball z one_pos⟩
theorem isClosed_bd_diff_cuff (hS : IsSurface S) {C : Set S} (hC : IsCuff C) :
    IsClosed (bd S \ C) := by
  have hfin := (cuff_statement S hS).2.1
  have hcov : bd S \ C = ⋃ C' ∈ {C' ∈ cuffs S | C' ≠ C}, C' := by
    ext x
    simp only [Set.mem_sdiff, mem_iUnion, exists_prop, mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hxC⟩
      refine ⟨connectedComponentIn (bd S) x, ⟨⟨x, hx, rfl⟩, fun h => hxC ?_⟩,
        mem_connectedComponentIn hx⟩
      rw [← h]
      exact mem_connectedComponentIn hx
    · rintro ⟨C', ⟨⟨y, hy, rfl⟩, hne⟩, hxC'⟩
      refine ⟨connectedComponentIn_subset (bd S) y hxC', fun hxC => hne ?_⟩
      obtain ⟨z, hz, rfl⟩ := hC
      have h1 := connectedComponentIn_eq hxC'
      have h2 := connectedComponentIn_eq hxC
      exact h1.trans h2.symm
  rw [hcov]
  refine (hfin.subset fun C' hC' => hC'.1).isClosed_biUnion fun C' hC' => ?_
  have : T2Space S := hS.2.1
  exact ((cuff_statement S hS).2.2 C' hC'.1).isCompact.isClosed
theorem exists_isolated_collar (hS : IsSurface S) {C U : Set S} (hC : IsCuff C)
    (φ : Circle ≃ₜ C) (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ b : Circle × unitInterval → S, Continuous b ∧ Function.Injective b ∧ range b ⊆ U ∧
      (∀ w, b (w, 0) = (φ w).1) ∧ IsOpen (range b \ b '' {x | x.2 = 1}) ∧
      (∀ w t, b (w, t) ∈ bd S ↔ t = 0) := by
  have : T2Space S := hS.2.1
  have hU' : IsOpen (U \ (bd S \ C)) := hU.sdiff (isClosed_bd_diff_cuff hS hC)
  have hCU' : C ⊆ U \ (bd S \ C) := fun x hx => ⟨hCU hx, fun h => h.2 hx⟩
  obtain ⟨b, hbc, hbi, hbU', hb0, hopen⟩ := exists_collar hS hC φ hU' hCU'
  have hCb : C ⊆ bd S := by
    obtain ⟨x, hx, rfl⟩ := hC
    exact connectedComponentIn_subset _ _
  refine ⟨b, hbc, hbi, hbU'.trans sdiff_subset, hb0, hopen, fun w t => ?_⟩
  constructor
  · intro hbd
    have hmemU' : b (w, t) ∈ U \ (bd S \ C) := hbU' (mem_range_self _)
    have hmemC : b (w, t) ∈ C := by
      by_contra hnotC
      exact hmemU'.2 ⟨hbd, hnotC⟩
    let w' : Circle := φ.symm ⟨b (w, t), hmemC⟩
    have heq : b (w, t) = b (w', 0) := by
      rw [hb0 w']
      exact (congrArg Subtype.val (φ.apply_symm_apply ⟨b (w, t), hmemC⟩)).symm
    exact (Prod.ext_iff.mp (hbi heq)).2
  · rintro rfl
    rw [hb0]
    exact hCb (φ w).2
theorem isOpen_image_of_collar [CompactSpace S] [T2Space S] {b : Circle × unitInterval → S}
    (hbc : Continuous b) (hbi : Function.Injective b)
    (hopen : IsOpen (range b \ b '' {x | x.2 = 1}))
    {V : Set (Circle × unitInterval)} (hV : IsOpen V) (hV1 : ∀ x ∈ V, x.2 < 1) :
    IsOpen (b '' V) := by
  have hemb : IsClosedEmbedding b := hbc.isClosedEmbedding hbi
  have hsub : b '' V ⊆ range b \ b '' {x | x.2 = 1} := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨mem_range_self x, ?_⟩
    rintro ⟨y, hy, he⟩
    have hxy := hbi he
    subst hxy
    exact (hV1 y hx).ne hy
  obtain ⟨U, hU, hUeq⟩ := hemb.isInducing.isOpen_iff.mp hV
  have h1 : b '' V = (range b \ b '' {x | x.2 = 1}) ∩ U := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := hy
      have hxU : x ∈ b ⁻¹' U := by rwa [hUeq]
      exact ⟨hsub ⟨x, hx, rfl⟩, hxU⟩
    · rintro ⟨⟨⟨x, rfl⟩, _⟩, hxU⟩
      have hxV : x ∈ V := by rwa [← hUeq]
      exact ⟨x, hxV, rfl⟩
  rw [h1]
  exact hopen.inter hU
theorem isPlanar_of_cuff_subset (hS : IsSurface S) [ConnectedSpace S] {Z Y : Set S}
    (_hZY : Z ⊆ Y)
    (H : ∀ F : Set S, F ⊆ Y → IsOArc F → ∃ Δ : Set S, Δ ⊆ Y ∧ IsClosedDisc Δ ∧ discBd Δ = F)
    {C : Set S} (hC : IsCuff C) (hCY : C ⊆ Y) :
    IsPlanar Z := by
  have : CompactSpace S := hS.1
  have : T2Space S := hS.2.1
  have hCO : IsOArc C := (cuff_statement S hS).2.2 C hC
  obtain ⟨Δ, hΔY, hΔ, hΔb⟩ := H C hCY hCO
  obtain ⟨φ⟩ := id hCO
  obtain ⟨b, hbc, hbi, _, hb0, hopen, hbd_iff⟩ :=
    exists_isolated_collar hS hC φ isOpen_univ (subset_univ _)
  let W : Set S := range b \ b '' {x | x.2 = 1}
  have hWC_eq : W \ C = b '' (univ ×ˢ Ioo (0 : unitInterval) 1) := by
    ext y
    constructor
    · rintro ⟨⟨⟨⟨w, t⟩, rfl⟩, hy1⟩, hyC⟩
      have ht1 : t ≠ 1 := fun h => hy1 ⟨(w, t), h, rfl⟩
      have ht0 : t ≠ 0 := by
        intro h
        apply hyC
        rw [h, hb0]
        exact (φ w).2
      refine ⟨(w, t), ⟨trivial, lt_of_le_of_ne t.2.1 ht0.symm, lt_of_le_of_ne t.2.2 ht1⟩, rfl⟩
    · rintro ⟨⟨w, t⟩, ⟨_, ht0, ht1⟩, rfl⟩
      refine ⟨⟨⟨(w, t), rfl⟩, ?_⟩, ?_⟩
      · rintro ⟨⟨w', t'⟩, ht'1, he⟩
        have h := (Prod.ext_iff.mp (hbi he)).2
        exact ht1.ne (h.symm.trans ht'1)
      · intro hyC
        have hCb : C ⊆ bd S := by
          obtain ⟨x, hx, rfl⟩ := hC
          exact connectedComponentIn_subset _ _
        have ht0' := (hbd_iff w t).mp (hCb hyC)
        exact ht0.ne' ht0'
  have hWC_pre : IsPreconnected (W \ C) := by
    rw [hWC_eq]
    have h1 : IsPreconnected (univ : Set Circle) := isPreconnected_univ
    have h2 : IsPreconnected (Ioo (0 : unitInterval) 1) := ordConnected_Ioo.isPreconnected
    exact (h1.prod h2).image b hbc.continuousOn
  have hWC_disj : Disjoint (W \ C) (discBd Δ) := by
    rw [hΔb]
    exact disjoint_sdiff_left
  have hb10_W : b (1, 0) ∈ W := by
    refine ⟨⟨(1, 0), rfl⟩, ?_⟩
    rintro ⟨⟨w, t⟩, ht1, he⟩
    have h := (Prod.ext_iff.mp (hbi he)).2
    exact zero_ne_one (h.symm.trans ht1)
  have hb10_cl : b (1, 0) ∈ closure (discInt Δ) := by
    refine hΔ.subset_closure_discInt (GraphMinor.Surface.discBd_subset Δ ?_)
    rw [hΔb, hb0]
    exact (φ 1).2
  obtain ⟨z, hzW, hzInt⟩ := mem_closure_iff.mp hb10_cl W hopen hb10_W
  have hz_notC : z ∉ C := by
    rw [← hΔb]
    exact hzInt.2
  have hWC_sub : W \ C ⊆ discInt Δ := by
    rcases hΔ.side hS.2.2 hWC_pre hWC_disj with hsub | hdisj
    · exact hsub
    · exact False.elim (Set.disjoint_left.mp hdisj ⟨hzW, hz_notC⟩ hzInt.1)
  have hW_sub : W ⊆ Δ := by
    intro x hx
    by_cases hxC : x ∈ C
    · exact GraphMinor.Surface.discBd_subset Δ (hΔb ▸ hxC)
    · exact discInt_subset Δ (hWC_sub ⟨hx, hxC⟩)
  have hΔ_eq : Δ = discInt Δ ∪ W := by
    apply Subset.antisymm
    · intro x hx
      by_cases hxb : x ∈ discBd Δ
      · right
        rw [hΔb] at hxb
        let w : Circle := φ.symm ⟨x, hxb⟩
        have hbw : b (w, 0) = x := by
          rw [hb0]
          exact congrArg Subtype.val (φ.apply_symm_apply ⟨x, hxb⟩)
        rw [← hbw]
        refine ⟨⟨(w, 0), rfl⟩, ?_⟩
        rintro ⟨⟨w', t'⟩, ht'1, he⟩
        have h := (Prod.ext_iff.mp (hbi he)).2
        exact zero_ne_one (h.symm.trans ht'1)
      · exact Or.inl ⟨hx, hxb⟩
    · exact union_subset (discInt_subset Δ) hW_sub
  have hΔ_open : IsOpen Δ := by
    rw [hΔ_eq]
    exact (hΔ.isOpen_discInt hS.2.2).union hopen
  have hΔ_univ : Δ = univ := IsClopen.eq_univ ⟨hΔ.isClosed, hΔ_open⟩ ⟨b (1, 0), hW_sub hb10_W⟩
  exact ⟨Δ, hΔ, hΔ_univ.symm ▸ subset_univ Z⟩
theorem disc_subset_diff_bd_of_oArc (hS : IsSurface S) {Y : Set S}
    (H : ∀ F : Set S, F ⊆ Y → IsOArc F → ∃ Δ : Set S, Δ ⊆ Y ∧ IsClosedDisc Δ ∧ discBd Δ = F)
    {F : Set S} (hF : F ⊆ Y \ bd S) (hFO : IsOArc F) :
    ∃ Δ : Set S, Δ ⊆ Y \ bd S ∧ IsClosedDisc Δ ∧ discBd Δ = F := by
  have : T2Space S := hS.2.1
  obtain ⟨Δ, hΔY, hΔ, hΔb⟩ := H F (hF.trans sdiff_subset) hFO
  refine ⟨Δ, fun x hx => ⟨hΔY hx, ?_⟩, hΔ, hΔb⟩
  by_cases hxb : x ∈ discBd Δ
  · rw [hΔb] at hxb
    exact (hF hxb).2
  · exact fun hbd => hbd (isInteriorPoint_of_mem_discInt hS.2.2 hΔ ⟨hx, hxb⟩)
theorem isPreconnected_diff_bd (hS : IsSurface S) {Y : Set S} (hYo : IsOpen Y)
    (hYc : IsPreconnected Y) : IsPreconnected (Y \ bd S) := by
  have : CompactSpace S := hS.1
  have : T2Space S := hS.2.1
  intro U V hU hV hcov hU_ne hV_ne
  have hbd_cl : IsClosed (bd S) := (cuff_statement S hS).1
  have hY'o : IsOpen (Y \ bd S) := hYo.sdiff hbd_cl
  let U₀ : Set S := (Y \ bd S) ∩ U
  let V₀ : Set S := (Y \ bd S) ∩ V
  have hU₀ : IsOpen U₀ := hY'o.inter hU
  have hV₀ : IsOpen V₀ := hY'o.inter hV
  by_contra hdisj_UV
  have hdisj : Disjoint U₀ V₀ := by
    rw [Set.disjoint_left]
    intro x hxU hxV
    exact hdisj_UV ⟨x, hxU.1, hxU.2, hxV.2⟩
  have hloc : ∀ y ∈ Y, ∀ W : Set S, IsOpen W → y ∈ W → W ⊆ Y →
      ∃ N : Set S, IsOpen N ∧ y ∈ N ∧ N ⊆ W ∧
        (N \ bd S).Nonempty ∧ IsPreconnected (N \ bd S) := by
    intro y _ W hWo hyW hWY
    by_cases hyb : y ∈ bd S
    · let C := connectedComponentIn (bd S) y
      have hC : IsCuff C := ⟨y, hyb, rfl⟩
      have hCO : IsOArc C := (cuff_statement S hS).2.2 C hC
      obtain ⟨φ⟩ := id hCO
      obtain ⟨b, hbc, hbi, _, hb0, hopen, hbd_iff⟩ :=
        exists_isolated_collar hS hC φ isOpen_univ (subset_univ _)
      have hyC : y ∈ C := mem_connectedComponentIn hyb
      let w₀ : Circle := φ.symm ⟨y, hyC⟩
      have hbw₀ : b (w₀, 0) = y := by
        rw [hb0]
        exact congrArg Subtype.val (φ.apply_symm_apply ⟨y, hyC⟩)
      obtain ⟨θ₀, _, hθ₀⟩ := exists_circle_angle 1 w₀
      rw [one_mul] at hθ₀
      have hpre_open : IsOpen (b ⁻¹' W) := hWo.preimage hbc
      have hw₀_mem : (w₀, (0 : unitInterval)) ∈ b ⁻¹' W := by
        show b (w₀, 0) ∈ W
        rw [hbw₀]
        exact hyW
      obtain ⟨A, B, hAo, hBo, hw₀A, h0B, hAB_sub⟩ :=
        isOpen_prod_iff.mp hpre_open w₀ 0 hw₀_mem
      have hθ₀_pre : θ₀ ∈ Circle.exp ⁻¹' A := by
        show Circle.exp θ₀ ∈ A
        rwa [← hθ₀]
      obtain ⟨δ, hδ, hδ_sub⟩ :=
        Metric.isOpen_iff.mp (hAo.preimage Circle.exp.continuous) θ₀ hθ₀_pre
      obtain ⟨ε₀, hε₀, hε₀_sub⟩ := Metric.isOpen_iff.mp hBo 0 h0B
      let ε : unitInterval := ⟨min (ε₀ / 2) (1 / 2), le_min (by positivity) (by norm_num),
        (min_le_right _ _).trans (by norm_num)⟩
      have hε_pos : (0 : unitInterval) < ε := by
        change (0 : ℝ) < min (ε₀ / 2) (1 / 2)
        exact lt_min (by positivity) (by norm_num)
      have hε_lt1 : ε < (1 : unitInterval) := by
        change min (ε₀ / 2) (1 / 2) < 1
        exact (min_le_right _ _).trans_lt (by norm_num)
      let Vw : Set Circle := Circle.exp '' Ioo (θ₀ - δ) (θ₀ + δ)
      have hVw_open : IsOpen Vw := isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo
      have hw₀_Vw : w₀ ∈ Vw := ⟨θ₀, ⟨by linarith, by linarith⟩, hθ₀.symm⟩
      have hVw_sub : Vw ⊆ A := by
        rintro _ ⟨θ, hθ, rfl⟩
        refine hδ_sub ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      let Vt : Set unitInterval := Iio ε
      have hVt_open : IsOpen Vt := isOpen_Iio
      have hVt_sub : Vt ⊆ B := by
        intro t ht
        refine hε₀_sub ?_
        rw [Metric.mem_ball, Subtype.dist_eq, Icc.coe_zero, Real.dist_eq, sub_zero,
          abs_of_nonneg t.2.1]
        have ht' : t.1 < min (ε₀ / 2) (1 / 2) := ht
        linarith [min_le_left (ε₀ / 2) (1 / 2)]
      let R : Set (Circle × unitInterval) := Vw ×ˢ Vt
      have hR_open : IsOpen R := hVw_open.prod hVt_open
      have hR_lt1 : ∀ x ∈ R, x.2 < 1 := fun x hx => hx.2.trans hε_lt1
      have hN_open : IsOpen (b '' R) := isOpen_image_of_collar hbc hbi hopen hR_open hR_lt1
      have hy_N : y ∈ b '' R := ⟨(w₀, 0), ⟨hw₀_Vw, hε_pos⟩, hbw₀⟩
      have hN_sub : b '' R ⊆ W := by
        rintro _ ⟨x, hx, rfl⟩
        exact hAB_sub ⟨hVw_sub hx.1, hVt_sub hx.2⟩
      have hN_diff : (b '' R) \ bd S = b '' (Vw ×ˢ Ioo (0 : unitInterval) ε) := by
        ext z
        constructor
        · rintro ⟨⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩, hzb⟩
          have ht0 : t ≠ 0 := fun h => hzb ((hbd_iff w t).mpr h)
          exact ⟨(w, t), ⟨hw, lt_of_le_of_ne t.2.1 ht0.symm, ht⟩, rfl⟩
        · rintro ⟨⟨w, t⟩, ⟨hw, ht0, htε⟩, rfl⟩
          exact ⟨⟨(w, t), ⟨hw, htε⟩, rfl⟩, fun hzb => ht0.ne' ((hbd_iff w t).mp hzb)⟩
      let t_mid : unitInterval := ⟨ε.1 / 2, by positivity, by linarith [ε.2.2]⟩
      have ht_mid : t_mid ∈ Ioo (0 : unitInterval) ε := by
        change (0 : ℝ) < ε.1 / 2 ∧ ε.1 / 2 < ε.1
        have hpos : (0 : ℝ) < ε.1 := hε_pos
        exact ⟨by positivity, by linarith⟩
      refine ⟨b '' R, hN_open, hy_N, hN_sub, ?_, ?_⟩
      · rw [hN_diff]
        exact ⟨b (w₀, t_mid), (w₀, t_mid), ⟨hw₀_Vw, ht_mid⟩, rfl⟩
      · rw [hN_diff]
        have hVw_pre : IsPreconnected Vw :=
          isPreconnected_Ioo.image Circle.exp Circle.exp.continuous.continuousOn
        have hIoo_pre : IsPreconnected (Ioo (0 : unitInterval) ε) := ordConnected_Ioo.isPreconnected
        exact (hVw_pre.prod hIoo_pre).image b hbc.continuousOn
    · have hy' : IsInteriorPoint y := by
        by_contra hni
        exact hyb hni
      have hW'o : IsOpen (W \ bd S) := hWo.sdiff hbd_cl
      obtain ⟨U_c, h_c, g_c, c, hUW, hg0⟩ :=
        hy'.exists_ballChart hW'o ⟨hyW, hyb⟩ (R := 3) (by norm_num)
      have hb : ball (0 : ℂ) 1 ⊆ ball 0 3 := ball_subset_ball (by norm_num)
      let N := g_c '' ball 0 1
      have hN_open : IsOpen N := c.isOpen_image isOpen_ball hb
      have hy_N : y ∈ N := ⟨0, by simp, hg0⟩
      have hN_sub : N ⊆ W \ bd S :=
        (image_subset_iff.mpr fun z hz => c.gm (hb hz)).trans hUW
      have hN_diff : N \ bd S = N :=
        sdiff_eq_left.mpr (Set.disjoint_left.mpr fun z hz => (hN_sub hz).2)
      refine ⟨N, hN_open, hy_N, hN_sub.trans sdiff_subset, ?_, ?_⟩
      · rw [hN_diff]
        exact ⟨y, hy_N⟩
      · rw [hN_diff]
        exact (convex_ball (0 : ℂ) 1).isPreconnected.image g_c (c.gc.mono hb)
  let U₁ : Set S := ⋃₀ {N : Set S | IsOpen N ∧ N ⊆ Y ∧ N \ bd S ⊆ U₀}
  let V₁ : Set S := ⋃₀ {N : Set S | IsOpen N ∧ N ⊆ Y ∧ N \ bd S ⊆ V₀}
  have hU₁ : IsOpen U₁ := isOpen_sUnion fun _ h => h.1
  have hV₁ : IsOpen V₁ := isOpen_sUnion fun _ h => h.1
  have hY_cov : Y ⊆ U₁ ∪ V₁ := by
    intro y hy
    obtain ⟨N, hNo, hyN, hNY, _, hN_pre⟩ := hloc y hy Y hYo hy Subset.rfl
    have hz_cov : N \ bd S ⊆ U₀ ∪ V₀ := by
      intro x hx
      rcases hcov ⟨hNY hx.1, hx.2⟩ with hxU | hxV
      · exact Or.inl ⟨⟨hNY hx.1, hx.2⟩, hxU⟩
      · exact Or.inr ⟨⟨hNY hx.1, hx.2⟩, hxV⟩
    rcases hN_pre.subset_or_subset hU₀ hV₀ hdisj hz_cov with hsubU | hsubV
    · exact Or.inl (mem_sUnion.mpr ⟨N, ⟨hNo, hNY, hsubU⟩, hyN⟩)
    · exact Or.inr (mem_sUnion.mpr ⟨N, ⟨hNo, hNY, hsubV⟩, hyN⟩)
  obtain ⟨u₀, hu₀Y, hu₀U⟩ := hU_ne
  obtain ⟨v₀, hv₀Y, hv₀V⟩ := hV_ne
  have hu₀_U₁ : u₀ ∈ Y ∩ U₁ := by
    refine ⟨hu₀Y.1, mem_sUnion.mpr ⟨U₀, ⟨hU₀, inter_subset_left.trans sdiff_subset, ?_⟩,
      ⟨hu₀Y, hu₀U⟩⟩⟩
    exact sdiff_subset
  have hv₀_V₁ : v₀ ∈ Y ∩ V₁ := by
    refine ⟨hv₀Y.1, mem_sUnion.mpr ⟨V₀, ⟨hV₀, inter_subset_left.trans sdiff_subset, ?_⟩,
      ⟨hv₀Y, hv₀V⟩⟩⟩
    exact sdiff_subset
  obtain ⟨w, hwY, ⟨N₁, hN₁, hwN₁⟩, ⟨N₂, hN₂, hwN₂⟩⟩ :=
    hYc U₁ V₁ hU₁ hV₁ hY_cov ⟨u₀, hu₀_U₁⟩ ⟨v₀, hv₀_V₁⟩
  obtain ⟨N_w, _, _, hNw_sub, ⟨x₀, hx₀N, hx₀b⟩, _⟩ :=
    hloc w hwY (N₁ ∩ N₂) (hN₁.1.inter hN₂.1) ⟨hwN₁, hwN₂⟩ (inter_subset_left.trans hN₁.2.1)
  have hx₀12 := hNw_sub hx₀N
  exact Set.disjoint_left.mp hdisj (hN₁.2.2 ⟨hx₀12.1, hx₀b⟩) (hN₂.2.2 ⟨hx₀12.2, hx₀b⟩)
theorem exists_disc_merge_interior_aux (hS : IsSurface S) [ConnectedSpace S]
    (hns : ¬ IsSphere S) {Y' : Set S}
    (H' : ∀ F : Set S, F ⊆ Y' → IsOArc F → ∃ Δ : Set S, Δ ⊆ Y' ∧ IsClosedDisc Δ ∧ discBd Δ = F)
    {D : Set S} (hDY : D ⊆ Y') (hD : IsClosedDisc D)
    {U : Set S} {h : S → ℂ} {g : ℂ → S} (c : BallChart 3 U h g) (hUY : U ⊆ Y')
    (hz : (discInt D ∩ g '' ball 0 1).Nonempty) {r ρ : ℝ} (hr2 : 2 < r) (hr3 : r < 3) (hρ : 0 < ρ)
    (hfree : ∀ z ∈ ball (r : ℂ) ρ, g z ∉ discBd D) :
    ∃ D' : Set S, D' ⊆ Y' ∧ IsClosedDisc D' ∧ D ⊆ D' ∧ g '' closedBall 0 2 ⊆ D' := by
  classical
  have : CompactSpace S := hS.1
  have : T2Space S := hS.2.1
  have hman : ∀ x : S, IsManifoldPoint x := hS.2.2
  have hG := hD.isOArc_discBd
  obtain ⟨φG⟩ := id hG
  have hne : (φG 1).1 ≠ (φG (Circle.exp Real.pi)).1 := fun he => by
    have h1 := φG.injective (Subtype.ext he)
    have h2 := congrArg (fun w : Circle => (w : ℂ)) h1
    simp at h2
    norm_num at h2
  obtain ⟨α, β, hαβ, -, -, hr⟩ := hG.exists_arcs (φG 1).2 (φG _).2 hne
  obtain ⟨P, E, hPO, htame, hE, hEb, hclosedin, hEU, -⟩ := exists_tame_curve hman c [α, β]
    (by simpa using ⟨hαβ.1, hαβ.2⟩) hr2 hr3 hρ fun z hz γ hγ h1 => hfree z hz (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
      rcases hγ with rfl | rfl
      · exact hr ▸ subset_union_left h1
      · exact hr ▸ subset_union_right h1)
  have hPU : P ⊆ U := (hEb ▸ GraphMinor.Surface.discBd_subset E).trans hEU
  have hPY : P ⊆ Y' := hPU.trans hUY
  by_cases h2 : ∃ x y, x ∈ P ∧ y ∈ P ∧ x ∈ D ∧ y ∈ D ∧ x ≠ y
  · obtain ⟨x, y, hxP, hyP, hxD, hyD, hxy⟩ := h2
    have hU2 : (⋃ g' ∈ [α, β], range g') = discBd D := by
      rw [← hr]
      simp
    rw [hU2] at htame
    obtain ⟨F, hFf, hFc, hFu⟩ := htame
    let F₂ : Set (Set S) := {J ∈ F | Disjoint J D}
    have hF₂ : ⋃₀ F₂ = P \ D := by
      ext w
      constructor
      · rintro ⟨J, ⟨hJ, hJD⟩, hw⟩
        have h3 : w ∈ P \ discBd D := hFu ▸ mem_sUnion_of_mem hw hJ
        exact ⟨h3.1, fun h4 => Set.disjoint_left.mp hJD hw h4⟩
      · rintro ⟨hwP, hwD⟩
        have h3 : w ∈ P \ discBd D := ⟨hwP, fun h4 => hwD (GraphMinor.Surface.discBd_subset D h4)⟩
        rw [← hFu] at h3
        obtain ⟨J, hJ, hwJ⟩ := h3
        have hJb : Disjoint J (discBd D) := by
          rw [Set.disjoint_left]
          intro v hv hv'
          have : v ∈ P \ discBd D := hFu ▸ mem_sUnion_of_mem hv hJ
          exact this.2 hv'
        rcases hD.side hman (hFc J hJ) hJb with h4 | h4
        · exact absurd (h4 hwJ).1 hwD
        · exact ⟨J, ⟨hJ, h4⟩, hwJ⟩
    obtain ⟨D', hD'Y, hD', hDD', hPD'⟩ := exists_disc_cover hman H' hPY hPO hxP hyP hxy _ D F₂ hDY hD
      hxD hyD (hFf.subset fun J hJ => hJ.1) le_rfl (fun J hJ => hFc J hJ.1) hF₂
    obtain ⟨Δ, ⟨hΔD, hΔ, hΔb, -⟩, -⟩ := disc_oArc D' P hD' hPD' hPO
    have hEΔ : E = Δ := eq_of_discBd_eq hS hns hE hΔ (hEb.trans hΔb.symm)
    exact ⟨D', hD'Y, hD', hDD', hclosedin.trans (hEΔ ▸ hΔD)⟩
  · push Not at h2
    have hdisj : Disjoint (discInt D) P := by
      rw [Set.disjoint_left]
      intro x hx hxP
      have hopen : IsOpen ({x}ᶜ : Set S) := isOpen_compl_singleton
      have hother : ∃ w ∈ P, w ≠ x := by
        obtain ⟨φP⟩ := id hPO
        by_cases h3 : (φP 1).1 = x
        · refine ⟨(φP (Circle.exp Real.pi)).1, (φP _).2, fun h4 => ?_⟩
          have h5 := φP.injective (Subtype.ext (h4.trans h3.symm))
          have h6 := congrArg (fun w : Circle => (w : ℂ)) h5
          simp at h6
          norm_num at h6
        · exact ⟨_, (φP 1).2, h3⟩
      obtain ⟨w, hwP, hwx⟩ := hother
      obtain ⟨v, hvP, hv1, hv2⟩ := hPO.isPreconnected _ _ (hD.isOpen_discInt hman) hopen
        (fun y _ => by
          by_cases h3 : y = x
          · exact .inl (h3 ▸ hx)
          · exact .inr h3) ⟨x, hxP, hx⟩ ⟨w, hwP, hwx⟩
      exact hv2 (h2 x v hxP hvP hx.1 hv1.1).symm
    obtain ⟨z, hzD, w, hw, rfl⟩ := hz
    have hwin : w ∈ closedBall (0 : ℂ) 2 :=
      closedBall_subset_closedBall (by norm_num) (ball_subset_closedBall hw)
    have hbdE : Disjoint (discInt D) (discBd E) := hEb ▸ hdisj
    rcases hE.side hman hD.isPreconnected_discInt hbdE with h3 | h3
    · refine ⟨E, hEU.trans hUY, hE, ?_, hclosedin⟩
      exact hD.subset_closure_discInt.trans
        (closure_minimal (h3.trans (discInt_subset E)) hE.isClosed)
    · exact absurd (hclosedin ⟨w, hwin, rfl⟩) (Set.disjoint_left.mp h3 hzD)
theorem exists_disc_merge_interior (hS : IsSurface S) [ConnectedSpace S]
    (hns : ¬ IsSphere S) {Y' : Set S}
    (H' : ∀ F : Set S, F ⊆ Y' → IsOArc F → ∃ Δ : Set S, Δ ⊆ Y' ∧ IsClosedDisc Δ ∧ discBd Δ = F)
    {D : Set S} (hDY : D ⊆ Y') (hD : IsClosedDisc D)
    {U : Set S} {h : S → ℂ} {g : ℂ → S} (c : BallChart 3 U h g) (hUY : U ⊆ Y')
    (hz : (discInt D ∩ g '' ball 0 1).Nonempty) :
    ∃ D' : Set S, D' ⊆ Y' ∧ IsClosedDisc D' ∧ D ⊆ D' ∧ g '' closedBall 0 2 ⊆ D' := by
  have : CompactSpace S := hS.1
  have : T2Space S := hS.2.1
  have hG := hD.isOArc_discBd
  let Ω₀ : Set ℂ := {z | 2 < ‖z‖ ∧ ‖z‖ < 3}
  have hΩ₀ : IsOpen Ω₀ := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hΩ₀b : Ω₀ ⊆ ball 0 3 := fun z hz => mem_ball_zero_iff.mpr hz.2
  have hex : ∃ w ∈ Ω₀, g w ∉ discBd D := by
    by_contra hcon
    push Not at hcon
    have hball : ball ((5 / 2 : ℝ) : ℂ) (1 / 4) ⊆ Ω₀ := fun z hz => by
      have h1 : ‖z - ((5 / 2 : ℝ) : ℂ)‖ < 1 / 4 := by rwa [mem_ball, dist_eq_norm] at hz
      have h2 : ‖((5 / 2 : ℝ) : ℂ)‖ = 5 / 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      have h3 := norm_sub_norm_le z ((5 / 2 : ℝ) : ℂ)
      have h4 := norm_sub_norm_le ((5 / 2 : ℝ) : ℂ) z
      rw [norm_sub_rev ((5 / 2 : ℝ) : ℂ) z] at h4
      exact ⟨by linarith, by linarith⟩
    refine not_image_ball_subset_oArc hG (by norm_num) (g := g)
      (c.gc.mono (hball.trans hΩ₀b)) (c.hg.injOn.mono (hball.trans hΩ₀b)) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hcon z (hball hz)
  obtain ⟨w, hwΩ, hwG⟩ := hex
  have hopen : IsOpen (Ω₀ ∩ g ⁻¹' (discBd D)ᶜ) :=
    (c.gc.mono hΩ₀b).isOpen_inter_preimage hΩ₀ hG.isCompact.isClosed.isOpen_compl
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hopen w ⟨hwΩ, hwG⟩
  let u : Circle := Circle.exp (Complex.arg w)
  have huw : (u : ℂ) * (‖w‖ : ℝ) = w := by
    have := Complex.norm_mul_exp_arg_mul_I w
    rw [Circle.coe_exp, mul_comm]
    exact this
  have hcan : ∀ z : ℂ, (u : ℂ) * (((u⁻¹ : Circle) : ℂ) * z) = z := fun z => by
    rw [← mul_assoc, ← Circle.coe_mul]
    simp
  have hmulball : ∀ {t : ℝ} {z : ℂ}, z ∈ ball (0 : ℂ) t →
      ((u⁻¹ : Circle) : ℂ) * z ∈ ball (0 : ℂ) t :=
    fun hz => by simpa [norm_mul] using hz
  have hmulcl : ∀ {t : ℝ} {z : ℂ}, z ∈ closedBall (0 : ℂ) t →
      ((u⁻¹ : Circle) : ℂ) * z ∈ closedBall (0 : ℂ) t :=
    fun hz => by simpa [norm_mul] using hz
  obtain ⟨D', h1, h2, h3, h4⟩ := exists_disc_merge_interior_aux hS hns H' hDY hD (c.rotate u) hUY
    (by
      obtain ⟨x, hx, z, hz, rfl⟩ := hz
      refine ⟨g z, hx, ((u⁻¹ : Circle) : ℂ) * z, hmulball hz, ?_⟩
      show g ((u : ℂ) * (((u⁻¹ : Circle) : ℂ) * z)) = g z
      rw [hcan])
    (r := ‖w‖) (ρ := ρ) hwΩ.1 hwΩ.2 hρ (fun z hz => by
      show g ((u : ℂ) * z) ∉ discBd D
      refine (hball ?_).2
      rw [mem_ball, ← huw, dist_eq_norm, ← mul_sub, norm_mul, Circle.norm_coe, one_mul,
        ← dist_eq_norm]
      exact hz)
  refine ⟨D', h1, h2, h3, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have := h4 ⟨((u⁻¹ : Circle) : ℂ) * z, hmulcl hz, rfl⟩
  simpa only [hcan] using this
theorem exists_disc_of_overlap_interior (hS : IsSurface S) [ConnectedSpace S]
    (hns : ¬ IsSphere S) {Y' : Set S} (hint : ∀ x ∈ Y', IsInteriorPoint x)
    (H' : ∀ F : Set S, F ⊆ Y' → IsOArc F → ∃ Δ : Set S, Δ ⊆ Y' ∧ IsClosedDisc Δ ∧ discBd Δ = F)
    {D : Set S} (hDY : D ⊆ Y') (hD : IsClosedDisc D)
    {U : Set S} {h : S → ℂ} {g : ℂ → S} (c : BallChart 3 U h g) (hUY : U ⊆ Y')
    (hz : (discInt D ∩ g '' ball 0 1).Nonempty) :
    ∃ D' : Set S, D' ⊆ Y' ∧ IsClosedDisc D' ∧ D ⊆ D' ∧ g '' ball 0 1 ⊆ discInt D' := by
  have : CompactSpace S := hS.1
  have : T2Space S := hS.2.1
  obtain ⟨D', h1, h2, h3, h4⟩ := exists_disc_merge_interior hS hns H' hDY hD c hUY hz
  have hb : ball (0 : ℂ) 1 ⊆ ball 0 3 := ball_subset_ball (by norm_num)
  have hsub2 : g '' ball 0 1 ⊆ D' :=
    (image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num)))).trans h4
  refine ⟨D', h1, h2, h3,
    subset_discInt_of_isOpen (fun x hx => hint x (h1 (hsub2 hx)))
      (c.isOpen_image isOpen_ball hb) hsub2⟩
theorem exists_disc_mem_interior (hS : IsSurface S) [ConnectedSpace S]
    (hns : ¬ IsSphere S) {Y' : Set S} (hint : ∀ x ∈ Y', IsInteriorPoint x)
    (hYo : IsOpen Y') (hYc : IsPreconnected Y')
    (H' : ∀ F : Set S, F ⊆ Y' → IsOArc F → ∃ Δ : Set S, Δ ⊆ Y' ∧ IsClosedDisc Δ ∧ discBd Δ = F)
    {D : Set S} (hDY : D ⊆ Y') (hD : IsClosedDisc D) {y : S} (hy : y ∈ Y') :
    ∃ D' : Set S, D' ⊆ Y' ∧ IsClosedDisc D' ∧ D ⊆ D' ∧ y ∈ discInt D' := by
  have : CompactSpace S := hS.1
  have : T2Space S := hS.2.1
  have hman : ∀ x : S, IsManifoldPoint x := hS.2.2
  let A : Set S := {y | ∃ D' : Set S, D' ⊆ Y' ∧ IsClosedDisc D' ∧ D ⊆ D' ∧ y ∈ discInt D'}
  have hAo : IsOpen A := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro x ⟨D', h1, h2, h3, h4⟩
    filter_upwards [(h2.isOpen_discInt hman).mem_nhds h4] with z hz
    exact ⟨D', h1, h2, h3, hz⟩
  have hBo : IsOpen (Y' \ A) := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro x ⟨hxY, hxA⟩
    obtain ⟨U, h, g, c, hUY, hg0⟩ := (hint x hxY).exists_ballChart hYo hxY (R := 3) (by norm_num)
    have hb : ball (0 : ℂ) 1 ⊆ ball 0 3 := ball_subset_ball (by norm_num)
    have hV := c.isOpen_image isOpen_ball hb
    have hx : x ∈ g '' ball 0 1 := ⟨0, by simp, hg0⟩
    filter_upwards [hV.mem_nhds hx] with z hz
    obtain ⟨w, hw, rfl⟩ := id hz
    refine ⟨hUY (c.gm (hb hw)), ?_⟩
    rintro ⟨D', h1, h2, h3, h4⟩
    obtain ⟨E, h5, h6, h7, h8⟩ :=
      exists_disc_of_overlap_interior hS hns hint H' h1 h2 c hUY ⟨_, h4, hz⟩
    exact hxA ⟨E, h5, h6, h3.trans h7, h8 hx⟩
  by_contra hcon
  obtain ⟨z, hz⟩ := hD.nonempty_discInt
  obtain ⟨w, -, hw1, hw2⟩ := hYc A (Y' \ A) hAo hBo
    (fun x hx => by
      by_cases hxA : x ∈ A
      · exact .inl hxA
      · exact .inr ⟨hx, hxA⟩)
    ⟨z, hDY (discInt_subset D hz), D, hDY, hD, Subset.rfl, hz⟩ ⟨y, hy, hy, hcon⟩
  exact hw2.2 hw1
theorem exists_disc_nhds_interior (hS : IsSurface S) [ConnectedSpace S]
    (hns : ¬ IsSphere S) {Y' : Set S} (hint : ∀ x ∈ Y', IsInteriorPoint x)
    (hYo : IsOpen Y') (hYc : IsPreconnected Y')
    (H' : ∀ F : Set S, F ⊆ Y' → IsOArc F → ∃ Δ : Set S, Δ ⊆ Y' ∧ IsClosedDisc Δ ∧ discBd Δ = F)
    {y : S} (hy : y ∈ Y') : ∃ V ∈ 𝓝 y, ∀ D : Set S, D ⊆ Y' → IsClosedDisc D →
    ∃ D' : Set S, D' ⊆ Y' ∧ IsClosedDisc D' ∧ D ⊆ D' ∧ V ⊆ discInt D' := by
  have : CompactSpace S := hS.1
  have : T2Space S := hS.2.1
  obtain ⟨U, h, g, c, hUY, hg0⟩ := (hint y hy).exists_ballChart hYo hy (R := 3) (by norm_num)
  have hb : ball (0 : ℂ) 1 ⊆ ball 0 3 := ball_subset_ball (by norm_num)
  have hy' : y ∈ g '' ball 0 1 := ⟨0, by simp, hg0⟩
  refine ⟨g '' ball 0 1, (c.isOpen_image isOpen_ball hb).mem_nhds hy', fun D hDY hD => ?_⟩
  obtain ⟨D₁, h1, h2, h3, h4⟩ := exists_disc_mem_interior hS hns hint hYo hYc H' hDY hD hy
  obtain ⟨D₂, h5, h6, h7, h8⟩ :=
    exists_disc_of_overlap_interior hS hns hint H' h1 h2 c hUY ⟨y, h4, hy'⟩
  exact ⟨D₂, h5, h6, h3.trans h7, h8⟩
theorem exists_disc_compact_interior (hS : IsSurface S) [ConnectedSpace S]
    (hns : ¬ IsSphere S) {Y' : Set S} (hint : ∀ x ∈ Y', IsInteriorPoint x)
    (hYo : IsOpen Y') (hYc : IsPreconnected Y')
    (H' : ∀ F : Set S, F ⊆ Y' → IsOArc F → ∃ Δ : Set S, Δ ⊆ Y' ∧ IsClosedDisc Δ ∧ discBd Δ = F)
    {K : Set S} (hK : IsCompact K) (hKY : K ⊆ Y') {D : Set S} (hDY : D ⊆ Y')
    (hD : IsClosedDisc D) :
    ∃ D' : Set S, D' ⊆ Y' ∧ IsClosedDisc D' ∧ D ⊆ D' ∧ K ⊆ discInt D' := by
  have : CompactSpace S := hS.1
  have : T2Space S := hS.2.1
  have hman : ∀ x : S, IsManifoldPoint x := hS.2.2
  refine hK.induction_on (p := fun K => ∀ D : Set S, D ⊆ Y' → IsClosedDisc D →
    ∃ D' : Set S, D' ⊆ Y' ∧ IsClosedDisc D' ∧ D ⊆ D' ∧ K ⊆ discInt D') ?_ ?_ ?_ ?_ D hDY hD
  · exact fun D hDY hD => ⟨D, hDY, hD, Subset.rfl, empty_subset _⟩
  · intro s t hst hp D hDY hD
    obtain ⟨D', h1, h2, h3, h4⟩ := hp D hDY hD
    exact ⟨D', h1, h2, h3, hst.trans h4⟩
  · intro s t hs ht D hDY hD
    obtain ⟨D₁, h1, h2, h3, h4⟩ := hs D hDY hD
    obtain ⟨D₂, h5, h6, h7, h8⟩ := ht D₁ h1 h2
    exact ⟨D₂, h5, h6, h3.trans h7,
      union_subset (h4.trans (discInt_mono hman h2 h7)) h8⟩
  · intro x hx
    obtain ⟨V, hV, hp⟩ := exists_disc_nhds_interior hS hns hint hYo hYc H' (hKY hx)
    exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, hp⟩
theorem exists_initial_disc_interior (hS : IsSurface S) {Y : Set S} (hYo : IsOpen Y)
    (hYne : Y.Nonempty) :
    ∃ D₀ : Set S, D₀ ⊆ Y \ bd S ∧ IsClosedDisc D₀ := by
  have : CompactSpace S := hS.1
  have : T2Space S := hS.2.1
  have hbd_cl : IsClosed (bd S) := (cuff_statement S hS).1
  have hY'o : IsOpen (Y \ bd S) := hYo.sdiff hbd_cl
  have hY'_ne : (Y \ bd S).Nonempty := by
    obtain ⟨y, hy⟩ := hYne
    by_cases hyb : y ∈ bd S
    · let C := connectedComponentIn (bd S) y
      have hC : IsCuff C := ⟨y, hyb, rfl⟩
      have hCO : IsOArc C := (cuff_statement S hS).2.2 C hC
      obtain ⟨φ⟩ := id hCO
      obtain ⟨b, hbc, _, _, hb0, _, hbd_iff⟩ :=
        exists_isolated_collar hS hC φ isOpen_univ (subset_univ _)
      have hyC : y ∈ C := mem_connectedComponentIn hyb
      let w₀ : Circle := φ.symm ⟨y, hyC⟩
      have hbw₀ : b (w₀, 0) = y := by
        rw [hb0]
        exact congrArg Subtype.val (φ.apply_symm_apply ⟨y, hyC⟩)
      have hw₀_mem : (w₀, (0 : unitInterval)) ∈ b ⁻¹' Y := by
        show b (w₀, 0) ∈ Y
        rw [hbw₀]
        exact hy
      obtain ⟨A, B, _, hBo, hw₀A, h0B, hAB_sub⟩ :=
        isOpen_prod_iff.mp (hYo.preimage hbc) w₀ 0 hw₀_mem
      obtain ⟨ε₀, hε₀, hε₀_sub⟩ := Metric.isOpen_iff.mp hBo 0 h0B
      let t₀ : unitInterval := ⟨min (ε₀ / 2) (1 / 2), le_min (by positivity) (by norm_num),
        (min_le_right _ _).trans (by norm_num)⟩
      have ht₀_pos : (0 : ℝ) < t₀.1 := lt_min (by positivity) (by norm_num)
      have ht₀_B : t₀ ∈ B := by
        refine hε₀_sub ?_
        rw [Metric.mem_ball, Subtype.dist_eq, Icc.coe_zero, Real.dist_eq, sub_zero,
          abs_of_nonneg t₀.2.1]
        linarith [min_le_left (ε₀ / 2) (1 / 2)]
      refine ⟨b (w₀, t₀), hAB_sub ⟨hw₀A, ht₀_B⟩, fun hzb => ?_⟩
      have ht0 := (hbd_iff w₀ t₀).mp hzb
      exact ht₀_pos.ne' (congrArg Subtype.val ht0)
    · exact ⟨y, hy, hyb⟩
  obtain ⟨x₀, hx₀Y, hx₀b⟩ := hY'_ne
  have hx₀' : IsInteriorPoint x₀ := by
    by_contra hni
    exact hx₀b hni
  obtain ⟨U, h, g, c, hUY, _⟩ := hx₀'.exists_ballChart hY'o ⟨hx₀Y, hx₀b⟩ (R := 3) (by norm_num)
  have hb13 : closedBall (0 : ℂ) 1 ⊆ ball 0 3 := closedBall_subset_ball (by norm_num)
  refine ⟨g '' closedBall 0 1, ?_, ?_⟩
  · exact (image_subset_iff.mpr fun z hz => c.gm (hb13 hz)).trans hUY
  · exact (c.image_disc isClosedDisc_closedBall.1 hb13).1
noncomputable def mergeOne (a b : ℝ) : List (ℝ × ℝ) → (ℝ × ℝ) × List (ℝ × ℝ)
  | [] => ((a, b), [])
  | p :: rest =>
    let q := mergeOne a b rest
    if q.1.2 < p.1 ∨ p.2 < q.1.1 then (q.1, p :: q.2)
    else ((min q.1.1 p.1, max q.1.2 p.2), q.2)
noncomputable def mergeList : List (ℝ × ℝ) → List (ℝ × ℝ)
  | [] => []
  | p :: rest =>
    let q := mergeOne p.1 p.2 (mergeList rest)
    q.1 :: q.2
def unionIoo : List (ℝ × ℝ) → Set ℝ
  | [] => ∅
  | p :: rest => Ioo p.1 p.2 ∪ unionIoo rest
def unionIcc : List (ℝ × ℝ) → Set ℝ
  | [] => ∅
  | p :: rest => Icc p.1 p.2 ∪ unionIcc rest
theorem mem_unionIoo {x : ℝ} {L : List (ℝ × ℝ)} :
    x ∈ unionIoo L ↔ ∃ p ∈ L, x ∈ Ioo p.1 p.2 := by
  induction L with
  | nil => simp [unionIoo]
  | cons p rest ih => simp [unionIoo, ih]
theorem mem_unionIcc {x : ℝ} {L : List (ℝ × ℝ)} :
    x ∈ unionIcc L ↔ ∃ p ∈ L, x ∈ Icc p.1 p.2 := by
  induction L with
  | nil => simp [unionIcc]
  | cons p rest ih => simp [unionIcc, ih]
theorem mergeOne_properties (a b : ℝ) (L : List (ℝ × ℝ))
    (hab : a < b) (hL : ∀ p ∈ L, p.1 < p.2)
    (hpw : L.Pairwise (fun p q => p.2 < q.1 ∨ q.2 < p.1)) :
    let q := mergeOne a b L
    q.1.1 ≤ a ∧ b ≤ q.1.2 ∧ q.1.1 < q.1.2 ∧
    (∀ p ∈ q.2, p ∈ L ∧ p.1 < p.2 ∧ (q.1.2 < p.1 ∨ p.2 < q.1.1)) ∧
    q.2.Pairwise (fun p1 p2 => p1.2 < p2.1 ∨ p2.2 < p1.1) ∧
    (Ioo a b ∪ unionIoo L ⊆ Ioo q.1.1 q.1.2 ∪ unionIoo q.2) ∧
    (Icc q.1.1 q.1.2 ∪ unionIcc q.2 ⊆ Icc a b ∪ unionIcc L) ∧
    (∀ c d : ℝ, c ≤ a → b ≤ d → (∀ p ∈ L, c ≤ p.1 ∧ p.2 ≤ d) →
      c ≤ q.1.1 ∧ q.1.2 ≤ d ∧ ∀ p ∈ q.2, c ≤ p.1 ∧ p.2 ≤ d) := by
  induction L with
  | nil =>
    dsimp [mergeOne, unionIoo, unionIcc]
    refine ⟨le_rfl, le_rfl, hab, by simp, List.Pairwise.nil, Subset.rfl, Subset.rfl, ?_⟩
    intro c d hca hbd _
    exact ⟨hca, hbd, by simp⟩
  | cons p rest ih =>
    have hrest : ∀ r ∈ rest, r.1 < r.2 := fun r hr => hL r (List.mem_cons_of_mem p hr)
    have hp_lt : p.1 < p.2 := hL p List.mem_cons_self
    obtain ⟨hp_rest, hpw_rest⟩ := List.pairwise_cons.mp hpw
    obtain ⟨ih1, ih2, ih3, ih4, ih5, ih6, ih7, ih8⟩ := ih hrest hpw_rest
    set q := mergeOne a b rest
    dsimp only [mergeOne]
    change (if q.1.2 < p.1 ∨ p.2 < q.1.1 then (q.1, p :: q.2)
      else ((min q.1.1 p.1, max q.1.2 p.2), q.2)).1.1 ≤ a ∧ _
    split_ifs with hsep
    · refine ⟨ih1, ih2, ih3, ?_, ?_, ?_, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact ⟨List.mem_cons_self, hp_lt, hsep⟩
        · obtain ⟨h1, h2, h3⟩ := ih4 r hr'
          exact ⟨List.mem_cons_of_mem p h1, h2, h3⟩
      · refine List.pairwise_cons.mpr ⟨fun r hr => ?_, ih5⟩
        exact hp_rest r (ih4 r hr).1
      · intro x hx
        dsimp only [unionIoo] at hx ⊢
        rcases hx with hxab | hxp | hxrest
        · rcases ih6 (Or.inl hxab) with hq1 | hq2
          · exact Or.inl hq1
          · exact Or.inr (Or.inr hq2)
        · exact Or.inr (Or.inl hxp)
        · rcases ih6 (Or.inr hxrest) with hq1 | hq2
          · exact Or.inl hq1
          · exact Or.inr (Or.inr hq2)
      · intro x hx
        dsimp only [unionIcc] at hx ⊢
        rcases hx with hq1 | hxp | hq2
        · rcases ih7 (Or.inl hq1) with hxab | hxrest
          · exact Or.inl hxab
          · exact Or.inr (Or.inr hxrest)
        · exact Or.inr (Or.inl hxp)
        · rcases ih7 (Or.inr hq2) with hxab | hxrest
          · exact Or.inl hxab
          · exact Or.inr (Or.inr hxrest)
      · intro c d hca hbd hcd
        have hcd_p := hcd p List.mem_cons_self
        obtain ⟨hc1, hd1, hcd_q2⟩ := ih8 c d hca hbd fun r hr =>
          hcd r (List.mem_cons_of_mem p hr)
        refine ⟨hc1, hd1, fun r hr => ?_⟩
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact hcd_p
        · exact hcd_q2 r hr'
    · push Not at hsep
      refine ⟨(min_le_left _ _).trans ih1, ih2.trans (le_max_left _ _),
        (min_le_left _ _).trans_lt (ih3.trans_le (le_max_left _ _)), ?_, ih5, ?_, ?_, ?_⟩
      · intro r hr
        obtain ⟨h1, h2, h3⟩ := ih4 r hr
        refine ⟨List.mem_cons_of_mem p h1, h2, ?_⟩
        rcases hp_rest r h1 with hpr | hrp <;> rcases h3 with hqr | hrq
        · exact Or.inl (max_lt hqr hpr)
        · linarith [h2]
        · linarith [h2]
        · exact Or.inr (lt_min hrq hrp)
      · intro x hx
        dsimp only [unionIoo] at hx ⊢
        have hsub_q1 : Ioo q.1.1 q.1.2 ⊆ Ioo (min q.1.1 p.1) (max q.1.2 p.2) :=
          Ioo_subset_Ioo (min_le_left _ _) (le_max_left _ _)
        have hsub_p : Ioo p.1 p.2 ⊆ Ioo (min q.1.1 p.1) (max q.1.2 p.2) :=
          Ioo_subset_Ioo (min_le_right _ _) (le_max_right _ _)
        rcases hx with hxab | hxp | hxrest
        · rcases ih6 (Or.inl hxab) with hq1 | hq2
          · exact Or.inl (hsub_q1 hq1)
          · exact Or.inr hq2
        · exact Or.inl (hsub_p hxp)
        · rcases ih6 (Or.inr hxrest) with hq1 | hq2
          · exact Or.inl (hsub_q1 hq1)
          · exact Or.inr hq2
      · intro x hx
        dsimp only [unionIcc] at hx ⊢
        have hcov : Icc (min q.1.1 p.1) (max q.1.2 p.2) ⊆ Icc q.1.1 q.1.2 ∪ Icc p.1 p.2 := by
          intro y hy
          by_cases hyq : y ∈ Icc q.1.1 q.1.2
          · exact Or.inl hyq
          · right
            rcases le_or_gt q.1.1 y with h1 | h1
            · have hy_gt : q.1.2 < y := not_le.mp fun h2 => hyq ⟨h1, h2⟩
              rcases max_cases q.1.2 p.2 with ⟨hmax, _⟩ | ⟨hmax, _⟩
              · linarith [hy.2]
              · exact ⟨by linarith [hsep.1], by linarith [hy.2]⟩
            · rcases min_cases q.1.1 p.1 with ⟨hmin, _⟩ | ⟨hmin, _⟩
              · linarith [hy.1]
              · exact ⟨by linarith [hy.1], by linarith [hsep.2]⟩
        rcases hx with hqp | hq2
        · rcases hcov hqp with hq1 | hxp
          · rcases ih7 (Or.inl hq1) with hxab | hxrest
            · exact Or.inl hxab
            · exact Or.inr (Or.inr hxrest)
          · exact Or.inr (Or.inl hxp)
        · rcases ih7 (Or.inr hq2) with hxab | hxrest
          · exact Or.inl hxab
          · exact Or.inr (Or.inr hxrest)
      · intro c d hca hbd hcd
        have hcd_p := hcd p List.mem_cons_self
        obtain ⟨hc1, hd1, hcd_q2⟩ := ih8 c d hca hbd fun r hr =>
          hcd r (List.mem_cons_of_mem p hr)
        exact ⟨le_min hc1 hcd_p.1, max_le hd1 hcd_p.2, hcd_q2⟩
theorem mergeList_properties (L : List (ℝ × ℝ)) (hL : ∀ p ∈ L, p.1 < p.2)
    (c d : ℝ) (hcd : ∀ p ∈ L, c ≤ p.1 ∧ p.2 ≤ d) :
    (∀ p ∈ mergeList L, p.1 < p.2 ∧ c ≤ p.1 ∧ p.2 ≤ d) ∧
    (mergeList L).Pairwise (fun p q => p.2 < q.1 ∨ q.2 < p.1) ∧
    (unionIoo L ⊆ unionIoo (mergeList L)) ∧
    (unionIcc (mergeList L) ⊆ unionIcc L) := by
  induction L with
  | nil =>
    simp [mergeList, unionIoo, unionIcc]
  | cons p rest ih =>
    have hrest : ∀ r ∈ rest, r.1 < r.2 := fun r hr => hL r (List.mem_cons_of_mem p hr)
    have hcd_rest : ∀ r ∈ rest, c ≤ r.1 ∧ r.2 ≤ d := fun r hr => hcd r (List.mem_cons_of_mem p hr)
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih hrest hcd_rest
    have hp_lt : p.1 < p.2 := hL p List.mem_cons_self
    have hp_cd : c ≤ p.1 ∧ p.2 ≤ d := hcd p List.mem_cons_self
    have hprops := mergeOne_properties p.1 p.2 (mergeList rest) hp_lt
      (fun r hr => (ih1 r hr).1) ih2
    set q := mergeOne p.1 p.2 (mergeList rest)
    obtain ⟨_, _, hq_lt, hq2, hq_pw, hq_Ioo, hq_Icc, hq_cd⟩ := hprops
    obtain ⟨hc_q1, hd_q1, hcd_q2⟩ := hq_cd c d hp_cd.1 hp_cd.2 fun r hr =>
      ⟨(ih1 r hr).2.1, (ih1 r hr).2.2⟩
    dsimp [mergeList, unionIoo, unionIcc]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact ⟨hq_lt, hc_q1, hd_q1⟩
      · exact ⟨(hq2 r hr').2.1, (hcd_q2 r hr').1, (hcd_q2 r hr').2⟩
    · refine List.pairwise_cons.mpr ⟨fun r hr => (hq2 r hr).2.2, hq_pw⟩
    · intro x hx
      rcases hx with hxp | hxrest
      · exact hq_Ioo (Or.inl hxp)
      · exact hq_Ioo (Or.inr (ih3 hxrest))
    · intro x hx
      rcases hq_Icc hx with hxp | hxrest
      · exact Or.inl hxp
      · exact Or.inr (ih4 hxrest)
theorem exists_head_gap (p : ℝ × ℝ) (L : List (ℝ × ℝ)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hsep : ∀ q ∈ L, p.2 < q.1 ∨ q.2 < p.1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧
      ∀ q ∈ L, p.2 + 2 * δ < q.1 - 2 * δ ∨ q.2 + 2 * δ < p.1 - 2 * δ := by
  induction L with
  | nil => exact ⟨δ₀, hδ₀, le_rfl, by simp⟩
  | cons q rest ih =>
    obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hδ₁_rest⟩ :=
      ih fun r hr => hsep r (List.mem_cons_of_mem q hr)
    rcases hsep q List.mem_cons_self with hpq | hqp
    · let δ₂ := min δ₁ ((q.1 - p.2) / 5)
      have hδ₂_pos : 0 < δ₂ := lt_min hδ₁_pos (by linarith)
      refine ⟨δ₂, hδ₂_pos, (min_le_left _ _).trans hδ₁_le, fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr'
      · left
        have : δ₂ ≤ (r.1 - p.2) / 5 := min_le_right _ _
        linarith
      · have : δ₂ ≤ δ₁ := min_le_left _ _
        rcases hδ₁_rest r hr' with h1 | h1
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
    · let δ₂ := min δ₁ ((p.1 - q.2) / 5)
      have hδ₂_pos : 0 < δ₂ := lt_min hδ₁_pos (by linarith)
      refine ⟨δ₂, hδ₂_pos, (min_le_left _ _).trans hδ₁_le, fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr'
      · right
        have : δ₂ ≤ (p.1 - r.2) / 5 := min_le_right _ _
        linarith
      · have : δ₂ ≤ δ₁ := min_le_left _ _
        rcases hδ₁_rest r hr' with h1 | h1
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
theorem exists_min_gap (L : List (ℝ × ℝ)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hpw : L.Pairwise (fun p q => p.2 < q.1 ∨ q.2 < p.1)) :
    ∃ δ : ℝ, 0 < δ ∧ 2 * δ < δ₀ ∧
      L.Pairwise (fun p q => p.2 + 2 * δ < q.1 - 2 * δ ∨ q.2 + 2 * δ < p.1 - 2 * δ) := by
  induction L with
  | nil =>
    exact ⟨δ₀ / 3, by positivity, by linarith, List.Pairwise.nil⟩
  | cons p rest ih =>
    obtain ⟨hp_rest, hpw_rest⟩ := List.pairwise_cons.mp hpw
    obtain ⟨δ₁, hδ₁_pos, hδ₁_lt, hδ₁_pw⟩ := ih hpw_rest
    obtain ⟨δ₂, hδ₂_pos, hδ₂_le, hδ₂_head⟩ := exists_head_gap p rest hδ₁_pos hp_rest
    refine ⟨δ₂, hδ₂_pos, by linarith, List.pairwise_cons.mpr ⟨hδ₂_head, ?_⟩⟩
    refine hδ₁_pw.imp ?_
    intro q1 q2 hq
    rcases hq with h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
noncomputable def stretchTo (a d δ x : ℝ) : ℝ :=
  (a + d) / 2 + ((d - a) / 2) * max (-1) (min 1 x) + δ * (min 0 (x + 1) + max 0 (x - 1))
noncomputable def unstretchFrom (a d δ y : ℝ) : ℝ :=
  (max a (min d y) - (a + d) / 2) / ((d - a) / 2) + (min 0 (y - a) + max 0 (y - d)) / δ
theorem stretchTo_of_lt_neg_one {a d δ x : ℝ} (hx : x ≤ -1) :
    stretchTo a d δ x = a + δ * (x + 1) := by
  have h1 : min 1 x = x := min_eq_right (by linarith)
  have h2 : max (-1) x = -1 := max_eq_left hx
  have h3 : min 0 (x + 1) = x + 1 := min_eq_right (by linarith)
  have h4 : max 0 (x - 1) = 0 := max_eq_left (by linarith)
  simp only [stretchTo, h1, h2, h3, h4]
  ring
theorem stretchTo_of_mem_Icc {a d δ x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    stretchTo a d δ x = (a + d) / 2 + ((d - a) / 2) * x := by
  have h1 : min 1 x = x := min_eq_right hx.2
  have h2 : max (-1) x = x := max_eq_right hx.1
  have h3 : min 0 (x + 1) = 0 := min_eq_left (by linarith [hx.1])
  have h4 : max 0 (x - 1) = 0 := max_eq_left (by linarith [hx.2])
  simp only [stretchTo, h1, h2, h3, h4]
  ring
theorem stretchTo_of_one_le {a d δ x : ℝ} (hx : 1 ≤ x) :
    stretchTo a d δ x = d + δ * (x - 1) := by
  have h1 : min 1 x = 1 := min_eq_left hx
  have h2 : max (-1 : ℝ) 1 = 1 := max_eq_right (by norm_num)
  have h3 : min 0 (x + 1) = 0 := min_eq_left (by linarith)
  have h4 : max 0 (x - 1) = x - 1 := max_eq_right (by linarith)
  simp only [stretchTo, h1, h2, h3, h4]
  ring
theorem unstretchFrom_of_le {a d δ y : ℝ} (had : a < d) (hy : y ≤ a) :
    unstretchFrom a d δ y = -1 + (y - a) / δ := by
  have h1 : min d y = y := min_eq_right (by linarith)
  have h2 : max a y = a := max_eq_left hy
  have h3 : min 0 (y - a) = y - a := min_eq_right (by linarith)
  have h4 : max 0 (y - d) = 0 := max_eq_left (by linarith)
  have hne : (d - a) / 2 ≠ 0 := by linarith
  simp only [unstretchFrom, h1, h2, h3, h4, add_zero]
  have h5 : (a - (a + d) / 2) / ((d - a) / 2) = -1 := by
    rw [div_eq_iff hne]
    ring
  rw [h5]
theorem unstretchFrom_of_mem_Icc {a d δ y : ℝ} (hy : y ∈ Icc a d) :
    unstretchFrom a d δ y = (y - (a + d) / 2) / ((d - a) / 2) := by
  have h1 : min d y = y := min_eq_right hy.2
  have h2 : max a y = y := max_eq_right hy.1
  have h3 : min 0 (y - a) = 0 := min_eq_left (by linarith [hy.1])
  have h4 : max 0 (y - d) = 0 := max_eq_left (by linarith [hy.2])
  simp [unstretchFrom, h1, h2, h3, h4]
theorem unstretchFrom_of_ge {a d δ y : ℝ} (had : a < d) (hy : d ≤ y) :
    unstretchFrom a d δ y = 1 + (y - d) / δ := by
  have h1 : min d y = d := min_eq_left hy
  have h2 : max a d = d := max_eq_right had.le
  have h3 : min 0 (y - a) = 0 := min_eq_left (by linarith)
  have h4 : max 0 (y - d) = y - d := max_eq_right (by linarith)
  have hne : (d - a) / 2 ≠ 0 := by linarith
  simp only [unstretchFrom, h1, h2, h3, h4, zero_add]
  have h5 : (d - (a + d) / 2) / ((d - a) / 2) = 1 := by
    rw [div_eq_iff hne]
    ring
  rw [h5]
theorem unstretchFrom_stretchTo {a d δ : ℝ} (had : a < d) (hδ : 0 < δ) (x : ℝ) :
    unstretchFrom a d δ (stretchTo a d δ x) = x := by
  have hne : (d - a) / 2 ≠ 0 := by linarith
  have hδne : δ ≠ 0 := hδ.ne'
  rcases le_total x (-1) with hx1 | hx1
  · rw [stretchTo_of_lt_neg_one hx1]
    have hle : a + δ * (x + 1) ≤ a := by nlinarith
    rw [unstretchFrom_of_le had hle]
    field_simp
    ring
  · rcases le_total x 1 with hx2 | hx2
    · rw [stretchTo_of_mem_Icc ⟨hx1, hx2⟩]
      have hmem : (a + d) / 2 + (d - a) / 2 * x ∈ Icc a d := ⟨by nlinarith, by nlinarith⟩
      rw [unstretchFrom_of_mem_Icc hmem, add_sub_cancel_left, mul_div_cancel_left₀ _ hne]
    · rw [stretchTo_of_one_le hx2]
      have hge : d ≤ d + δ * (x - 1) := by nlinarith
      rw [unstretchFrom_of_ge had hge]
      field_simp
      ring
theorem stretchTo_unstretchFrom {a d δ : ℝ} (had : a < d) (hδ : 0 < δ) (y : ℝ) :
    stretchTo a d δ (unstretchFrom a d δ y) = y := by
  have hne : (d - a) / 2 ≠ 0 := by linarith
  have hδne : δ ≠ 0 := hδ.ne'
  rcases le_total y a with hy1 | hy1
  · rw [unstretchFrom_of_le had hy1]
    have hle : -1 + (y - a) / δ ≤ -1 := by
      have : (y - a) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      linarith
    rw [stretchTo_of_lt_neg_one hle]
    field_simp
    ring
  · rcases le_total y d with hy2 | hy2
    · rw [unstretchFrom_of_mem_Icc ⟨hy1, hy2⟩]
      have hmem : (y - (a + d) / 2) / ((d - a) / 2) ∈ Icc (-1 : ℝ) 1 := by
        rw [mem_Icc, le_div_iff₀ (by linarith), div_le_iff₀ (by linarith)]
        exact ⟨by linarith, by linarith⟩
      rw [stretchTo_of_mem_Icc hmem, mul_div_cancel₀ _ hne]
      ring
    · rw [unstretchFrom_of_ge had hy2]
      have hge : 1 ≤ 1 + (y - d) / δ := by
        have : 0 ≤ (y - d) / δ := div_nonneg (by linarith) hδ.le
        linarith
      rw [stretchTo_of_one_le hge]
      field_simp
      ring
theorem stretchTo_strictMono {a d δ : ℝ} (had : a < d) (hδ : 0 < δ) :
    StrictMono (stretchTo a d δ) := by
  intro x₁ x₂ hlt
  rcases le_total x₂ (-1) with hx₂1 | hx₂1
  · rw [stretchTo_of_lt_neg_one (hlt.le.trans hx₂1), stretchTo_of_lt_neg_one hx₂1]
    nlinarith
  · rcases le_total x₁ (-1) with hx₁1 | hx₁1
    · have ha1 : stretchTo a d δ x₁ ≤ a := by
        rw [stretchTo_of_lt_neg_one hx₁1]; nlinarith
      rcases le_total x₂ 1 with hx₂2 | hx₂2
      · have ha2 : a ≤ stretchTo a d δ x₂ := by
          rw [stretchTo_of_mem_Icc ⟨hx₂1, hx₂2⟩]; nlinarith
        rcases eq_or_lt_of_le hx₁1 with rfl | hlt1
        · rw [stretchTo_of_lt_neg_one le_rfl, stretchTo_of_mem_Icc ⟨hx₂1, hx₂2⟩]
          nlinarith
        · have : stretchTo a d δ x₁ < a := by rw [stretchTo_of_lt_neg_one hx₁1]; nlinarith
          linarith
      · have hd2 : d ≤ stretchTo a d δ x₂ := by
          rw [stretchTo_of_one_le hx₂2]; nlinarith
        linarith
    · rcases le_total x₂ 1 with hx₂2 | hx₂2
      · rw [stretchTo_of_mem_Icc ⟨hx₁1, hlt.le.trans hx₂2⟩, stretchTo_of_mem_Icc ⟨hx₂1, hx₂2⟩]
        nlinarith
      · rcases le_total x₁ 1 with hx₁2 | hx₁2
        · have hd1 : stretchTo a d δ x₁ ≤ d := by
            rw [stretchTo_of_mem_Icc ⟨hx₁1, hx₁2⟩]; nlinarith
          rcases eq_or_lt_of_le hx₂2 with rfl | hlt2
          · rw [stretchTo_of_mem_Icc ⟨hx₁1, hx₁2⟩, stretchTo_of_one_le le_rfl]
            nlinarith
          · have : d < stretchTo a d δ x₂ := by rw [stretchTo_of_one_le hx₂2]; nlinarith
            linarith
        · rw [stretchTo_of_one_le hx₁2, stretchTo_of_one_le hx₂2]
          nlinarith
theorem stretchTo_eval_pts (a d δ : ℝ) :
    stretchTo a d δ (-3) = a - 2 * δ ∧
    stretchTo a d δ (-5 / 2) = a - (3 / 2) * δ ∧
    stretchTo a d δ (-1) = a ∧
    stretchTo a d δ 1 = d ∧
    stretchTo a d δ (5 / 2) = d + (3 / 2) * δ ∧
    stretchTo a d δ 3 = d + 2 * δ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [stretchTo_of_lt_neg_one (by norm_num)]; ring
  · rw [stretchTo_of_lt_neg_one (by norm_num)]; ring
  · rw [stretchTo_of_lt_neg_one (by norm_num)]; ring
  · rw [stretchTo_of_one_le (by norm_num)]; ring
  · rw [stretchTo_of_one_le (by norm_num)]; ring
  · rw [stretchTo_of_one_le (by norm_num)]; ring
noncomputable def capH52 (y : ℝ) : ℝ :=
  Real.sqrt (max 0 ((5 / 2) ^ 2 - y ^ 2))
theorem continuous_capH52 : Continuous capH52 := by
  unfold capH52
  fun_prop
theorem capH52_nonneg (y : ℝ) : 0 ≤ capH52 y := Real.sqrt_nonneg _
theorem capH52_le (y : ℝ) : capH52 y ≤ 5 / 2 := by
  unfold capH52
  have h1 : max 0 ((5 / 2) ^ 2 - y ^ 2) ≤ (5 / 2) ^ 2 :=
    max_le (by norm_num) (by nlinarith [sq_nonneg y])
  exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_sq (by norm_num)])
theorem sq_capH52 {y : ℝ} (hy : y ∈ Icc (-5 / 2 : ℝ) (5 / 2)) :
    (capH52 y) ^ 2 = (5 / 2) ^ 2 - y ^ 2 := by
  unfold capH52
  have hnonneg : 0 ≤ (5 / 2) ^ 2 - y ^ 2 := by nlinarith [hy.1, hy.2]
  rw [max_eq_right hnonneg, Real.sq_sqrt hnonneg]
theorem two_le_capH52 {y : ℝ} (hy : y ∈ Icc (-3 / 2 : ℝ) (3 / 2)) :
    2 ≤ capH52 y := by
  unfold capH52
  have h1 : (2 : ℝ) ^ 2 ≤ max 0 ((5 / 2) ^ 2 - y ^ 2) :=
    le_trans (by nlinarith [hy.1, hy.2]) (le_max_right 0 _)
  exact (by rw [Real.sqrt_sq (by norm_num)] : (2 : ℝ) = Real.sqrt (2 ^ 2)).trans_le
    (Real.sqrt_le_sqrt h1)
noncomputable def psiShift : ℂ ≃ₜ ℂ where
  toFun z := ⟨z.re - capH52 z.im, z.im⟩
  invFun w := ⟨w.re + capH52 w.im, w.im⟩
  left_inv z := Complex.ext (by simp) (by simp)
  right_inv w := Complex.ext (by simp) (by simp)
  continuous_toFun := by
    refine Continuous.comp Complex.equivRealProdCLM.symm.continuous (Continuous.prodMk ?_ ?_)
    · exact Complex.continuous_re.sub (continuous_capH52.comp Complex.continuous_im)
    · exact Complex.continuous_im
  continuous_invFun := by
    refine Continuous.comp Complex.equivRealProdCLM.symm.continuous (Continuous.prodMk ?_ ?_)
    · exact Complex.continuous_re.add (continuous_capH52.comp Complex.continuous_im)
    · exact Complex.continuous_im
@[simp] theorem psiShift_re (z : ℂ) : (psiShift z).re = z.re - capH52 z.im := rfl
@[simp] theorem psiShift_im (z : ℂ) : (psiShift z).im = z.im := rfl
@[simp] theorem psiShift_symm_re (w : ℂ) : (psiShift.symm w).re = w.re + capH52 w.im := rfl
@[simp] theorem psiShift_symm_im (w : ℂ) : (psiShift.symm w).im = w.im := rfl
theorem psiShift_symm_mem_closedBall {w : ℂ} (hre : w.re ∈ Icc (-2 : ℝ) 0)
    (him : w.im ∈ Icc (-3 / 2 : ℝ) (3 / 2)) :
    ‖psiShift.symm w‖ ≤ 5 / 2 ∧ 0 ≤ (psiShift.symm w).re := by
  have hcap2 : 2 ≤ capH52 w.im := two_le_capH52 him
  have him52 : w.im ∈ Icc (-5 / 2 : ℝ) (5 / 2) := ⟨by linarith [him.1], by linarith [him.2]⟩
  have hre_pos : 0 ≤ (psiShift.symm w).re := by
    simp only [psiShift_symm_re]
    linarith [hre.1]
  have hre_le : (psiShift.symm w).re ≤ capH52 w.im := by
    simp only [psiShift_symm_re]
    linarith [hre.2]
  refine ⟨?_, hre_pos⟩
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, Complex.normSq_apply]
  have hsq := sq_capH52 him52
  have hsq_re : (psiShift.symm w).re * (psiShift.symm w).re ≤ (capH52 w.im) ^ 2 := by
    nlinarith [hre_pos, hre_le]
  rw [psiShift_symm_im]
  linarith
theorem psiShift_ball3_bounds {z : ℂ} (hz : z ∈ ball (0 : ℂ) 3) (hle : z.re ≤ capH52 z.im) :
    (psiShift z).re ∈ Icc (-6 : ℝ) 0 ∧ (psiShift z).im ∈ Ioo (-3 : ℝ) 3 := by
  have hnorm : ‖z‖ < 3 := mem_ball_zero_iff.mp hz
  have hre_gt : -3 < z.re := by
    have := Complex.abs_re_le_norm z
    linarith [(abs_lt.mp (this.trans_lt hnorm)).1]
  have him_mem : z.im ∈ Ioo (-3 : ℝ) 3 := by
    have := Complex.abs_im_le_norm z
    exact abs_lt.mp (this.trans_lt hnorm)
  have hcap : capH52 z.im ≤ 5 / 2 := capH52_le z.im
  rw [psiShift_re, psiShift_im]
  exact ⟨⟨by linarith, by linarith⟩, him_mem⟩
end GraphMinor.GM07
end
section
namespace GraphMinor.GM07
open Set Function Topology Metric Filter OnePoint GraphMinor.Surface GraphMinor.GM11

variable {S : Type} [TopologicalSpace S]
def bHalf : Set ℂ := {z : ℂ | z ∈ ball 0 3 ∧ z.re ≤ capH52 z.im}
def bInt : Set ℂ := {z : ℂ | z ∈ ball 0 3 ∧ z.re < capH52 z.im}
theorem bInt_subset_bHalf : bInt ⊆ bHalf := fun _ hz => ⟨hz.1, hz.2.le⟩
theorem capH52_of_mem_sphere {z : ℂ} (hz : z ∈ sphere (0 : ℂ) (5 / 2)) :
    capH52 z.im = |z.re| ∧ z ∈ bHalf := by
  have hnorm : ‖z‖ = 5 / 2 := mem_sphere_zero_iff_norm.mp hz
  have hsq : z.re ^ 2 + z.im ^ 2 = (5 / 2) ^ 2 := by
    have h1 : Complex.normSq z = (5 / 2) ^ 2 := by rw [← Complex.sq_norm, hnorm]
    rw [Complex.normSq_apply] at h1
    nlinarith
  have hcap : capH52 z.im = |z.re| := by
    unfold capH52
    have h1 : (5 / 2) ^ 2 - z.im ^ 2 = z.re ^ 2 := by linarith
    rw [h1, max_eq_right (sq_nonneg _), Real.sqrt_sq_eq_abs]
  refine ⟨hcap, mem_ball_zero_iff.mpr (by linarith), ?_⟩
  rw [hcap]
  exact le_abs_self z.re
theorem re_eq_capH52_iff_nonneg {z : ℂ} (hz : z ∈ sphere (0 : ℂ) (5 / 2)) :
    z.re = capH52 z.im ↔ 0 ≤ z.re := by
  rw [(capH52_of_mem_sphere hz).1]
  exact ⟨fun h => h ▸ abs_nonneg z.re, fun h => (abs_of_nonneg h).symm⟩
theorem right_semicircle_subset_arc {τ : ℝ} (hτ : Real.pi / 2 ≤ τ) (hτ_pos : 0 < τ)
    {z : ℂ} (hz : ‖z‖ = 5 / 2) (hre : 0 ≤ z.re) :
    ∃ s : unitInterval, (5 / 2 : ℂ) * ↑(Circle.exp (-τ) * Circle.exp (s.1 * (2 * τ))) = z := by
  obtain ⟨harg_ge, harg_le⟩ := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr hre)
  let s_val : ℝ := (Complex.arg z + τ) / (2 * τ)
  have hs0 : 0 ≤ s_val := div_nonneg (by linarith) (by positivity)
  have hs1 : s_val ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  refine ⟨⟨s_val, hs0, hs1⟩, ?_⟩
  rw [← Circle.exp_add]
  have hangle : -τ + s_val * (2 * τ) = Complex.arg z := by
    dsimp [s_val]
    field_simp
    ring
  rw [hangle, Circle.coe_exp]
  have hmul := Complex.norm_mul_exp_arg_mul_I z
  rw [hz] at hmul
  simpa [mul_comm] using hmul
theorem closedInner_subset_bHalf {Q : Set ℂ} (hQ : IsOArc Q) (hQb : Q ⊆ bHalf)
    (hsub3 : closedInner Q ⊆ ball 0 3) :
    closedInner Q ⊆ bHalf := by
  obtain ⟨φ⟩ := id hQ
  have J := isJordanParts φ
  intro z₀ hz₀
  refine ⟨hsub3 hz₀, ?_⟩
  rcases hz₀ with hz₀_in | hz₀_Q
  · by_contra hgt
    push Not at hgt
    let γ : ℝ → ℂ := fun s => z₀ + (s : ℂ)
    have hγc : Continuous γ := by fun_prop
    have hγ_conn : IsPreconnected (γ '' Icc 0 6) :=
      isPreconnected_Icc.image γ hγc.continuousOn
    have hγ_disj : Disjoint (γ '' Icc 0 6) Q := by
      rw [Set.disjoint_left]
      rintro _ ⟨s, hs, rfl⟩ hmemQ
      have hle := (hQb hmemQ).2
      have hre : (γ s).re = z₀.re + s := by simp [γ]
      have him : (γ s).im = z₀.im := by simp [γ]
      rw [hre, him] at hle
      linarith [hs.1]
    have hcov : γ '' Icc 0 6 ⊆ Surface.inner Q ∪ (closedInner Q)ᶜ := by
      intro w hw
      by_cases hw_in : w ∈ Surface.inner Q
      · exact Or.inl hw_in
      · exact Or.inr fun hcl => hcl.elim hw_in (Set.disjoint_left.mp hγ_disj hw)
    have hdisj_open : Disjoint (Surface.inner Q) (closedInner Q)ᶜ :=
      Set.disjoint_left.mpr fun w hw hnot => hnot (Or.inl hw)
    rcases hγ_conn.subset_or_subset J.isOpen_inner J.isCompact_closure_inner.isClosed.isOpen_compl
      hdisj_open hcov with hsub_in | hsub_out
    · have h6_in : γ 6 ∈ ball (0 : ℂ) 3 :=
        hsub3 (Or.inl (hsub_in ⟨6, ⟨by norm_num, by norm_num⟩, rfl⟩))
      have hz₀_in3 : ‖z₀‖ < 3 := mem_ball_zero_iff.mp (hsub3 (Or.inl hz₀_in))
      have h6_norm : ‖γ 6‖ < 3 := mem_ball_zero_iff.mp h6_in
      have htri := norm_sub_norm_le (6 : ℂ) (-z₀)
      have h6_eq : (6 : ℂ) - (-z₀) = γ 6 := by simp [γ]; ring
      rw [h6_eq, norm_neg] at htri
      have hnorm6 : ‖(6 : ℂ)‖ = 6 := by norm_num
      linarith
    · have h0_out := hsub_out ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
      have hγ0 : γ 0 = z₀ := by simp [γ]
      rw [hγ0] at h0_out
      exact h0_out (Or.inl hz₀_in)
  · exact (hQb hz₀_Q).2
theorem right_halfDisc_subset_closedInner {Q A B : Set ℂ} (hQ : IsOArc Q) (hQ_eq : Q = A ∪ B)
    (hin2 : closedBall (0 : ℂ) 2 ⊆ Surface.inner Q)
    (hA_semi : {z : ℂ | ‖z‖ = 5 / 2 ∧ 0 ≤ z.re} ⊆ A)
    (hA_sph : A ⊆ sphere 0 (5 / 2))
    (hB_neg : ∀ z ∈ B, z.re < 0) :
    {z : ℂ | ‖z‖ ≤ 5 / 2 ∧ 0 ≤ z.re} ⊆ closedInner Q := by
  obtain ⟨φ⟩ := id hQ
  have J := isJordanParts φ
  rintro z₀ ⟨hz₀_norm, hz₀_re⟩
  rcases eq_or_lt_of_le hz₀_norm with heq | hlt
  · exact Or.inr (hQ_eq ▸ Or.inl (hA_semi ⟨heq, hz₀_re⟩))
  · let γ : ℝ → ℂ := fun s => (s : ℂ) * z₀
    have hγc : Continuous γ := by fun_prop
    have hγ_conn : IsPreconnected (γ '' Icc 0 1) :=
      isPreconnected_Icc.image γ hγc.continuousOn
    have hγ_disj : Disjoint (γ '' Icc 0 1) Q := by
      rw [Set.disjoint_left]
      rintro _ ⟨s, hs, rfl⟩ hmemQ
      rw [hQ_eq] at hmemQ
      rcases hmemQ with hmemA | hmemB
      · have hnorm_s : ‖γ s‖ = 5 / 2 := mem_sphere_zero_iff_norm.mp (hA_sph hmemA)
        have hnorm_le : ‖γ s‖ < 5 / 2 := by
          simp only [γ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
          nlinarith [hs.1, hs.2, norm_nonneg z₀]
        exact hnorm_le.ne hnorm_s
      · have hneg := hB_neg (γ s) hmemB
        have hnonneg : 0 ≤ (γ s).re := by
          simp only [γ, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          exact mul_nonneg hs.1 hz₀_re
        linarith
    have hcov : γ '' Icc 0 1 ⊆ Surface.inner Q ∪ (closedInner Q)ᶜ := by
      intro w hw
      by_cases hw_in : w ∈ Surface.inner Q
      · exact Or.inl hw_in
      · exact Or.inr fun hcl => hcl.elim hw_in (Set.disjoint_left.mp hγ_disj hw)
    have hdisj_open : Disjoint (Surface.inner Q) (closedInner Q)ᶜ :=
      Set.disjoint_left.mpr fun w hw hnot => hnot (Or.inl hw)
    rcases hγ_conn.subset_or_subset J.isOpen_inner J.isCompact_closure_inner.isClosed.isOpen_compl
      hdisj_open hcov with hsub_in | hsub_out
    · have h1_in := hsub_in ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩
      have hγ1 : γ 1 = z₀ := by simp [γ]
      rw [hγ1] at h1_in
      exact Or.inl h1_in
    · exfalso
      have h0_out := hsub_out ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
      have hγ0 : γ 0 = 0 := by simp [γ]
      rw [hγ0] at h0_out
      exact h0_out (Or.inl (hin2 (mem_closedBall_zero_iff.mpr (by norm_num))))
theorem exists_tame_single_arc {Y : Type} [MetricSpace Y] (G : List (unitInterval → Y))
    (hG : ∀ g ∈ G, IsArcMap g) {a b : unitInterval → Y} (ha : IsArcMap a) (hb : IsArcMap b)
    (h0 : b 0 = a 0) (h1 : b 1 = a 1)
    (hm : ∀ s t, a s = b t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1))
    (hdisj_a : Disjoint (range a) (⋃ g ∈ G, range g)) {ε : ℝ} (hε : 0 < ε) :
    ∃ b' : unitInterval → Y, IsArcMap b' ∧ b' 0 = a 0 ∧ b' 1 = a 1 ∧
      (∀ s t, a s = b' t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) ∧
      range b' ⊆ thickening ε (range b) ∧
      FinConn ((range a ∪ range b') \ ⋃ g ∈ G, range g) := by
  classical
  set G₀ : Set Y := ⋃ g ∈ G, range g with hG₀
  have hp : ∀ g ∈ G, a 0 ∉ range g := fun g hg hmem =>
    Set.disjoint_left.mp hdisj_a ⟨0, rfl⟩ (mem_iUnion₂.mpr ⟨g, hg, hmem⟩)
  have hq : ∀ g ∈ G, a 1 ∉ range g := fun g hg hmem =>
    Set.disjoint_left.mp hdisj_a ⟨1, rfl⟩ (mem_iUnion₂.mpr ⟨g, hg, hmem⟩)
  have hcut : ∃ L : List (unitInterval → Y), (∀ g ∈ L, IsArcMap g) ∧ (⋃ g ∈ L, range g) = G₀ ∧
      ∀ g ∈ L, ∀ x ∈ range g, ∀ y ∈ range g, dist x y < ε := by
    clear_value G₀
    subst hG₀
    clear hdisj_a hp hq
    induction G with
    | nil =>
      exact ⟨[], by simp, by simp, by simp⟩
    | cons g G ih =>
      obtain ⟨L₁, h1', h2', h3'⟩ := (hG g (.head _)).exists_small hε
      obtain ⟨L₂, h1'', h2'', h3''⟩ := ih (fun g' hg' => hG g' (.tail _ hg'))
      refine ⟨L₁ ++ L₂, ?_, ?_, ?_⟩
      · intro g' hg'
        rcases List.mem_append.mp hg' with h | h
        · exact h1' g' h
        · exact h1'' g' h
      · ext x
        simp only [mem_iUnion, List.mem_append, exists_prop, List.mem_cons]
        have e1 := Set.ext_iff.mp h2' x
        have e2 := Set.ext_iff.mp h2'' x
        simp only [mem_iUnion, exists_prop] at e1 e2
        constructor
        · rintro ⟨g', hg' | hg', hx⟩
          · exact ⟨g, .inl rfl, e1.mp ⟨g', hg', hx⟩⟩
          · obtain ⟨g'', h5, h6⟩ := e2.mp ⟨g', hg', hx⟩
            exact ⟨g'', .inr h5, h6⟩
        · rintro ⟨g', rfl | hg', hx⟩
          · obtain ⟨g'', h5, h6⟩ := e1.mpr hx
            exact ⟨g'', .inl h5, h6⟩
          · obtain ⟨g'', h5, h6⟩ := e2.mpr ⟨g', hg', hx⟩
            exact ⟨g'', .inr h5, h6⟩
      · intro g' hg'
        rcases List.mem_append.mp hg' with h | h
        · exact h3' g' h
        · exact h3'' g' h
  obtain ⟨L, hL1, hL2, hL3⟩ := hcut
  have hLG : ∀ g ∈ L, range g ⊆ G₀ := fun g hg => by
    rw [← hL2]
    exact subset_biUnion_of_mem (u := fun g : unitInterval → Y => range g) hg
  let Lb := L.filter fun g => (range g ∩ range b).Nonempty
  have hLb : ∀ g ∈ Lb, g ∈ L ∧ (range g ∩ range b).Nonempty := fun g hg => by
    simpa [Lb] using hg
  have hmissG : ∀ g ∈ L, a 0 ∉ range g ∧ a 1 ∉ range g := fun g hg => by
    constructor
    · intro hx
      obtain ⟨g', h5, h6⟩ := mem_iUnion₂.mp (hLG g hg hx)
      exact hp g' h5 h6
    · intro hx
      obtain ⟨g', h5, h6⟩ := mem_iUnion₂.mp (hLG g hg hx)
      exact hq g' h5 h6
  obtain ⟨b', hb', hb0, hb1, hb2, hb3⟩ := exists_erase Lb (fun g hg => hL1 g (hLb g hg).1) hb
    (fun g hg => h0 ▸ (hmissG g (hLb g hg).1).1) (fun g hg => h1 ▸ (hmissG g (hLb g hg).1).2)
  refine ⟨b', hb', hb0.trans h0, hb1.trans h1, ?_, ?_, ?_⟩
  · intro s t he
    have hmem : b' t ∈ range b ∪ ⋃ g ∈ Lb, range g := hb2 ⟨t, rfl⟩
    rcases hmem with ⟨t', ht'⟩ | hmemL
    · rcases hm s t' (he.trans ht'.symm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, hb'.2 (by rw [← he, hb0, h0])⟩
      · exact Or.inr ⟨rfl, hb'.2 (by rw [← he, hb1, h1])⟩
    · exfalso
      obtain ⟨g, hg, hxg⟩ := mem_iUnion₂.mp hmemL
      exact Set.disjoint_left.mp hdisj_a ⟨s, he⟩ (hLG g (hLb g hg).1 hxg)
  · intro x hx
    rcases hb2 hx with hxb | hxL
    · exact self_subset_thickening hε _ hxb
    · obtain ⟨g, hg, hxg⟩ := mem_iUnion₂.mp hxL
      obtain ⟨y, hyg, hyb⟩ := (hLb g hg).2
      exact mem_thickening_iff.mpr ⟨y, hyb, hL3 g (hLb g hg).1 x hxg y hyg⟩
  · have ha_sdiff : range a \ G₀ = range a := sdiff_eq_left.mpr hdisj_a
    have hb_sdiff : range b' \ G₀ = range b' \ ⋃ g ∈ Lb, range g := by
      ext x
      constructor
      · rintro ⟨h4, h5⟩
        refine ⟨h4, fun h6 => h5 ?_⟩
        obtain ⟨g, hg, hxg⟩ := mem_iUnion₂.mp h6
        exact hLG g (hLb g hg).1 hxg
      · rintro ⟨h4, h5⟩
        refine ⟨h4, fun h6 => ?_⟩
        rw [← hL2] at h6
        obtain ⟨g, hg, hxg⟩ := mem_iUnion₂.mp h6
        rcases hb2 h4 with h7 | h7
        · have hne : (range g ∩ range b).Nonempty := ⟨x, hxg, h7⟩
          exact h5 (mem_iUnion₂.mpr ⟨g, by simp [Lb, hg, hne], hxg⟩)
        · exact h5 h7
    rw [union_sdiff_distrib, ha_sdiff, hb_sdiff]
    exact (finConn_of_isPreconnected (isPreconnected_range ha.1)).union hb3
structure BoundaryHalfChart (U : Set S) (h : S → ℂ) (g : ℂ → S) : Prop where
  hc : ContinuousOn h U
  gc : Continuous g
  hm : MapsTo h U bHalf
  gm : MapsTo g bHalf U
  gh : LeftInvOn g h U
  hg : LeftInvOn h g bHalf
  bd_iff : ∀ z ∈ bHalf, g z ∈ bd S ↔ z.re = capH52 z.im
namespace BoundaryHalfChart
variable {U : Set S} {h : S → ℂ} {g : ℂ → S}
theorem isOpen_image_bInt (c : BoundaryHalfChart U h g) (hS : IsSurface S) {V : Set ℂ}
    (hV : IsOpen V) (hsub : V ⊆ bInt) : IsOpen (g '' V) :=
  isOpen_image_of_manifold hV c.gc.continuousOn (c.hg.injOn.mono (hsub.trans bInt_subset_bHalf))
    fun _ _ => hS.2.2 _
theorem image_disc (c : BoundaryHalfChart U h g) {Z : Set ℂ} (hZ : IsClosedDisc Z)
    (hsub : Z ⊆ bHalf) :
    IsClosedDisc (g '' Z) ∧ discBd (g '' Z) = g '' discBd Z :=
  hZ.image (c.gc.continuousOn.mono hsub)
    (c.hc.mono (image_subset_iff.mpr fun _ hz => c.gm (hsub hz))) (c.hg.mono hsub)
end BoundaryHalfChart
theorem cos_neg_of_mem_Ioo_pi_div_two_three_pi_div_two {θ : ℝ}
    (h1 : Real.pi / 2 < θ) (h2 : θ < 3 * Real.pi / 2) : Real.cos θ < 0 := by
  have hpi := Real.pi_pos
  rcases le_or_gt θ Real.pi with hle | hgt
  · exact Real.cos_neg_of_pi_div_two_lt_of_lt h1 (by linarith)
  · have hsym : Real.cos (2 * Real.pi - θ) = Real.cos θ := by
      have : 2 * Real.pi - θ = -θ + 2 * Real.pi := by ring
      rw [this, Real.cos_add_two_pi, Real.cos_neg]
    rw [← hsym]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
theorem exists_boundary_tame_curve (hS : IsSurface S)
    {U : Set S} {h : S → ℂ} {g : ℂ → S} (c : BoundaryHalfChart U h g)
    {D : Set S} (hDcl : IsClosed D)
    (hD_disj : Disjoint D (g '' {z ∈ bHalf | z.re = capH52 z.im}))
    (G : List (unitInterval → S)) (hG : ∀ γ ∈ G, IsArcMap γ) (hGD : (⋃ γ ∈ G, range γ) ⊆ D) :
    ∃ P E : Set S, IsOArc P ∧ FinConn (P \ ⋃ γ ∈ G, range γ) ∧
      IsClosedDisc E ∧ discBd E = P ∧
      g '' (closedBall 0 2 ∩ bHalf) ⊆ E ∧
      g '' {z : ℂ | ‖z‖ ≤ 5 / 2 ∧ 0 ≤ z.re} ⊆ E ∧
      E ⊆ g '' bHalf ∧
      P ⊆ g '' bInt ∪ g '' {z : ℂ | ‖z‖ = 5 / 2 ∧ 0 ≤ z.re} := by
  classical
  have : CompactSpace S := hS.1
  have : T2Space S := hS.2.1
  have hsc := secondCountable_of_manifold hS.2.2
  let _ : MetricSpace S := TopologicalSpace.metrizableSpaceMetric S
  have hpi := Real.pi_pos
  have hpi_gt3 : 3 < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  let r : ℝ := 5 / 2
  have hrpos : 0 < r := by norm_num
  have hr2 : 2 < r := by norm_num
  have hr3 : r < 3 := by norm_num
  have hrc : (r : ℂ) ≠ 0 := by norm_num
  let κ : Circle → ℂ := fun w => (r : ℂ) * w
  have hκc : Continuous κ := by fun_prop
  have hκi : Function.Injective κ := fun w w' he => Circle.ext (mul_left_cancel₀ hrc he)
  have hκn : ∀ w, ‖κ w‖ = 5 / 2 := fun w => by simp [κ, r]
  have hκ_sph : ∀ w, κ w ∈ sphere (0 : ℂ) (5 / 2) := fun w => mem_sphere_zero_iff_norm.mpr (hκn w)
  have hκ_bHalf : ∀ w, κ w ∈ bHalf := fun w => (capH52_of_mem_sphere (hκ_sph w)).2
  let f_arc : ℝ → S := fun θ => g (κ (Circle.exp θ))
  have hf_arc : Continuous f_arc := c.gc.comp (hκc.comp Circle.exp.continuous)
  have hIcc_miss : Icc (-(Real.pi / 2)) (Real.pi / 2) ⊆ f_arc ⁻¹' Dᶜ := by
    intro θ hθ hxD
    have hre : 0 ≤ (κ (Circle.exp θ)).re := by
      simp only [κ, Circle.coe_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
      exact mul_nonneg hrpos.le (Real.cos_nonneg_of_mem_Icc hθ)
    have hbd_eq := (re_eq_capH52_iff_nonneg (hκ_sph (Circle.exp θ))).mpr hre
    exact Set.disjoint_left.mp hD_disj hxD ⟨κ (Circle.exp θ), ⟨hκ_bHalf _, hbd_eq⟩, rfl⟩
  obtain ⟨δ₁, hδ₁, hth_δ₁⟩ := isCompact_Icc.exists_thickening_subset_open
    (hDcl.isOpen_compl.preimage hf_arc) hIcc_miss
  set δ_τ : ℝ := min (δ₁ / 2) (1 / 4) with hδ_τ_def
  have hδ_τ_pos : 0 < δ_τ := lt_min (by positivity) (by norm_num)
  have hδ_τ_le1 : δ_τ ≤ δ₁ / 2 := min_le_left _ _
  have hδ_τ_le2 : δ_τ ≤ 1 / 4 := min_le_right _ _
  set τ : ℝ := Real.pi / 2 + δ_τ with hτ_def
  have hτ_gt : Real.pi / 2 < τ := by linarith
  have hτ_lt2 : τ < 2 := by linarith
  have hτ_pos : 0 < τ := by linarith
  obtain ⟨a₀, b₀, hab, ha₀, hb₀, _⟩ := circle_two_arcs' (Circle.exp (-τ)) (θ := 2 * τ)
    ⟨by positivity, by linarith⟩
  let Ω₀ : Set ℂ := {z | 2 < ‖z‖ ∧ ‖z‖ < 3}
  have hΩ₀ : IsOpen Ω₀ := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hκΩ : ∀ w, κ w ∈ Ω₀ := fun w => ⟨by rw [hκn]; norm_num, by rw [hκn]; norm_num⟩
  have hslit : ∀ w : Circle, (w : ℂ) ≠ -1 → κ w ∈ Complex.slitPlane := fun w hw => by
    have h1 := circle_mem_slitPlane hw
    rw [Complex.mem_slitPlane_iff] at h1 ⊢
    simp only [κ, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, add_zero]
    rcases h1 with h1 | h1
    · exact .inl (mul_pos hrpos h1)
    · exact .inr (mul_ne_zero hrpos.ne' h1)
  have ha₀ne : ∀ s, (a₀ s : ℂ) ≠ -1 := fun s he => by
    have h1 : a₀ s = Circle.exp Real.pi := Circle.ext (by simpa using he)
    rw [ha₀, ← Circle.exp_add] at h1
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h1
    have hs0 := s.2.1
    have hs1 := s.2.2
    have h2 : -τ ≤ -τ + s.1 * (2 * τ) := by nlinarith
    have h3 : -τ + s.1 * (2 * τ) ≤ τ := by nlinarith
    rcases le_or_gt 0 m with h | h
    · have h4 : (0 : ℝ) ≤ m := by exact_mod_cast h
      nlinarith
    · have h4 : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
      nlinarith
  have hb₀_neg : ∀ s, (κ (b₀ s)).re < 0 := fun s => by
    rw [hb₀, ← Circle.exp_add]
    set θ := -τ + (2 * Real.pi - s.1 * (2 * Real.pi - 2 * τ))
    have hs0 := s.2.1
    have hs1 := s.2.2
    have hθ1 : Real.pi / 2 < θ := by
      have : τ ≤ θ := by nlinarith
      linarith
    have hθ2 : θ < 3 * Real.pi / 2 := by
      have : θ ≤ 2 * Real.pi - τ := by nlinarith
      linarith
    simp only [κ, Circle.coe_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
    exact mul_neg_of_pos_of_neg hrpos (cos_neg_of_mem_Ioo_pi_div_two_three_pi_div_two hθ1 hθ2)
  let a : unitInterval → S := fun s => g (κ (a₀ s))
  let b : unitInterval → S := fun s => g (κ (b₀ s))
  have hgκc : Continuous fun w => g (κ w) := c.gc.comp hκc
  have hgκi : Function.Injective fun w => g (κ w) := fun w w' he =>
    hκi (c.hg.injOn.eq_iff (hκ_bHalf w) (hκ_bHalf w') |>.mp he)
  have ha : IsArcMap a := ⟨hgκc.comp hab.1.1, hgκi.comp hab.1.2⟩
  have hb : IsArcMap b := ⟨hgκc.comp hab.2.1, hgκi.comp hab.2.2⟩
  have ha_disj_D : Disjoint (range a) D := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, rfl⟩ hxD
    have hθ_mem : -τ + s.1 * (2 * τ) ∈ thickening δ₁ (Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
      rw [mem_thickening_iff]
      have hs0 := s.2.1
      have hs1 := s.2.2
      have h1 : -τ ≤ -τ + s.1 * (2 * τ) := by nlinarith
      have h2 : -τ + s.1 * (2 * τ) ≤ τ := by nlinarith
      rcases lt_or_ge (-τ + s.1 * (2 * τ)) (-(Real.pi / 2)) with hlt | hge
      · refine ⟨-(Real.pi / 2), ⟨le_rfl, by linarith⟩, ?_⟩
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        linarith
      · rcases le_or_gt (-τ + s.1 * (2 * τ)) (Real.pi / 2) with hle | hgt
        · refine ⟨-τ + s.1 * (2 * τ), ⟨hge, hle⟩, ?_⟩
          rw [dist_self]
          exact hδ₁
        · refine ⟨Real.pi / 2, ⟨by linarith, le_rfl⟩, ?_⟩
          rw [Real.dist_eq, abs_of_pos (by linarith)]
          linarith
    have hnotD : f_arc (-τ + s.1 * (2 * τ)) ∈ Dᶜ := hth_δ₁ hθ_mem
    have heq : a s = f_arc (-τ + s.1 * (2 * τ)) := by
      dsimp [a, f_arc]
      rw [ha₀, ← Circle.exp_add]
    exact hnotD (heq ▸ hxD)
  let Nb : Set ℂ := Ω₀ ∩ {z : ℂ | z.re < 0}
  have hNb_open : IsOpen Nb := hΩ₀.inter (isOpen_lt Complex.continuous_re continuous_const)
  have hNb_bInt : Nb ⊆ bInt := fun z hz =>
    ⟨mem_ball_zero_iff.mpr hz.1.2, hz.2.trans_le (capH52_nonneg z.im)⟩
  have hNbS : IsOpen (g '' Nb) := c.isOpen_image_bInt hS hNb_open hNb_bInt
  have hbN : range b ⊆ g '' Nb := by
    rintro _ ⟨s, rfl⟩
    exact ⟨κ (b₀ s), ⟨hκΩ _, hb₀_neg s⟩, rfl⟩
  obtain ⟨ε₂, hε₂, hth₂⟩ := (isCompact_range hb.1).exists_thickening_subset_open hNbS hbN
  obtain ⟨b', hb', hb'0, hb'1, hm', hrb, htame⟩ :=
    exists_tame_single_arc G hG ha hb (congrArg (fun w => g (κ w)) hab.3)
      (congrArg (fun w => g (κ w)) hab.4) (fun s t he => hab.5 s t (hgκi he))
      (ha_disj_D.mono_right hGD) hε₂
  have hrb' : range b' ⊆ g '' Nb := hrb.trans hth₂
  set P : Set S := range a ∪ range b' with hPdef
  have hPO : IsOArc P := oArc_of_two_arcs ha hb' hb'0.symm hb'1.symm hm'
  have ha_bHalf : range a ⊆ g '' (Ω₀ ∩ bHalf) := by
    rintro _ ⟨s, rfl⟩
    exact ⟨κ (a₀ s), ⟨hκΩ _, hκ_bHalf _⟩, rfl⟩
  have hb'_bHalf : range b' ⊆ g '' (Ω₀ ∩ bHalf) :=
    hrb'.trans (image_mono fun z hz => ⟨hz.1, bInt_subset_bHalf (hNb_bInt hz)⟩)
  have hP_bHalf : P ⊆ g '' (Ω₀ ∩ bHalf) := union_subset ha_bHalf hb'_bHalf
  have hPU : P ⊆ U := hP_bHalf.trans (image_subset_iff.mpr fun z hz => c.gm hz.2)
  have hhP : ∀ x ∈ P, h x ∈ Ω₀ ∧ h x ∈ bHalf := fun x hx => by
    obtain ⟨z, hz, rfl⟩ := hP_bHalf hx
    rwa [c.hg hz.2]
  have hQ : IsOArc (h '' P) :=
    hPO.image (c.hc.mono hPU) (c.gc.continuousOn.mono fun z hz => by
      obtain ⟨x, hx, rfl⟩ := hz
      exact (hhP x hx).2) (c.gh.mono hPU)
  have hp0 : κ (a₀ 0) = (r : ℂ) * Complex.exp (-τ * Complex.I) := by
    simp only [κ, ha₀, Set.Icc.coe_zero, zero_mul, ← Circle.exp_add, Circle.coe_exp]
    congr 2; push_cast; ring
  have hq0 : κ (a₀ 1) = (r : ℂ) * Complex.exp (τ * Complex.I) := by
    simp only [κ, ha₀, Set.Icc.coe_one, one_mul, ← Circle.exp_add, Circle.coe_exp]
    congr 2; push_cast; ring
  have hlog : ¬ HasLogOn (h '' P) fun z => z := by
    have hAc : IsPreconnected (h '' range a) := (isPreconnected_range ha.1).image _
      (c.hc.mono (subset_union_left.trans hPU))
    have hBc : IsPreconnected (h '' range b') := (isPreconnected_range hb'.1).image _
      (c.hc.mono (subset_union_right.trans hPU))
    have hp' : h (a 0) = (r : ℂ) * Complex.exp (-τ * Complex.I) := by
      show h (g (κ (a₀ 0))) = _
      rw [c.hg (hκ_bHalf _), hp0]
    have hq' : h (a 1) = (r : ℂ) * Complex.exp (τ * Complex.I) := by
      show h (g (κ (a₀ 1))) = _
      rw [c.hg (hκ_bHalf _), hq0]
    have := not_hasLogOn_of_two_sides hAc hBc (ρ := r) (τ := τ) ?_ ?_ hrpos ⟨hτ_pos, by linarith⟩
      hp' hq' ⟨_, ⟨0, rfl⟩, rfl⟩ ⟨_, ⟨1, rfl⟩, rfl⟩ ⟨_, ⟨0, rfl⟩, ?_⟩ ⟨_, ⟨1, rfl⟩, ?_⟩
    · rwa [hPdef, image_union]
    · rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
      rw [c.hg (hκ_bHalf _)]
      exact hslit _ (ha₀ne s)
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hrb' hx
      rw [c.hg (bInt_subset_bHalf (hNb_bInt hz))]
      exact Or.inl (neg_pos.mpr hz.2)
    · rw [hb'0]
    · rw [hb'1]
  obtain ⟨hin, hsub3⟩ := closedBall_subset_inner hQ (Set.disjoint_left.mpr fun z hz hz' => by
    obtain ⟨x, hx, rfl⟩ := hz
    have h1 := (hhP x hx).1.1
    have h2 : ‖h x‖ ≤ 2 := mem_closedBall_zero_iff.mp hz'
    linarith) (fun z hz => by
    obtain ⟨x, hx, rfl⟩ := hz
    exact mem_ball_zero_iff.mpr (hhP x hx).1.2) hlog
  have hQ_bHalf : h '' P ⊆ bHalf := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hhP x hx).2
  have hcl_bHalf : closedInner (h '' P) ⊆ bHalf := closedInner_subset_bHalf hQ hQ_bHalf hsub3
  have hhalf_sub : {z : ℂ | ‖z‖ ≤ 5 / 2 ∧ 0 ≤ z.re} ⊆ closedInner (h '' P) := by
    refine right_halfDisc_subset_closedInner hQ (A := h '' range a) (B := h '' range b')
      (by rw [hPdef, image_union]) hin ?_ ?_ ?_
    · rintro z ⟨hz_norm, hz_re⟩
      obtain ⟨s, hs⟩ := right_semicircle_subset_arc hτ_gt.le hτ_pos hz_norm hz_re
      refine ⟨a s, ⟨s, rfl⟩, ?_⟩
      show h (g (κ (a₀ s))) = z
      rw [c.hg (hκ_bHalf _)]
      simpa [κ, r, ha₀] using hs
    · rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
      show h (g (κ (a₀ s))) ∈ sphere 0 (5 / 2)
      rw [c.hg (hκ_bHalf _)]
      exact hκ_sph _
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hrb' hx
      rw [c.hg (bInt_subset_bHalf (hNb_bInt hz))]
      exact hz.2
  obtain ⟨hdQ, hdQb⟩ := isClosedDisc_closedInner hQ
  obtain ⟨hE, hEb⟩ := c.image_disc hdQ hcl_bHalf
  have hgP : g '' (h '' P) = P := by
    rw [image_image]
    exact (image_congr fun x hx => c.gh (hPU hx)).trans (image_id _)
  rw [hdQb, hgP] at hEb
  set E := g '' closedInner (h '' P)
  refine ⟨P, E, hPO, htame, hE, hEb, ?_, image_mono hhalf_sub, image_mono hcl_bHalf, ?_⟩
  · refine image_mono fun z hz => Or.inl (hin hz.1)
  · rintro x (⟨s, rfl⟩ | hxb')
    · by_cases hre : 0 ≤ (κ (a₀ s)).re
      · exact Or.inr ⟨κ (a₀ s), ⟨hκn _, hre⟩, rfl⟩
      · push Not at hre
        exact Or.inl ⟨κ (a₀ s), ⟨(hκ_bHalf _).1, hre.trans_le (capH52_nonneg _)⟩, rfl⟩
    · exact Or.inl (hrb'.trans (image_mono hNb_bInt) hxb')
theorem exists_boundary_disc_merge (hS : IsSurface S) [ConnectedSpace S]
    (hns : ¬ IsSphere S) {Y : Set S}
    (H : ∀ F : Set S, F ⊆ Y → IsOArc F → ∃ Δ : Set S, Δ ⊆ Y ∧ IsClosedDisc Δ ∧ discBd Δ = F)
    {D : Set S} (hDY : D ⊆ Y) (hD : IsClosedDisc D)
    {U : Set S} {h : S → ℂ} {g : ℂ → S} (c : BoundaryHalfChart U h g)
    (hgY : g '' bHalf ⊆ Y)
    (hg0 : g 0 ∈ discInt D)
    (hD_disj : Disjoint D (g '' {z ∈ bHalf | z.re = capH52 z.im})) :
    ∃ D' : Set S, D' ⊆ (Y \ bd S) ∪ D ∪ g '' {z : ℂ | ‖z‖ = 5 / 2 ∧ 0 ≤ z.re} ∧
      IsClosedDisc D' ∧ D ⊆ D' ∧ g '' {z : ℂ | ‖z‖ ≤ 5 / 2 ∧ 0 ≤ z.re} ⊆ D' := by
  classical
  have : CompactSpace S := hS.1
  have : T2Space S := hS.2.1
  have hman : ∀ x : S, IsManifoldPoint x := hS.2.2
  let Y_step : Set S := (Y \ bd S) ∪ D ∪ g '' {z : ℂ | ‖z‖ = 5 / 2 ∧ 0 ≤ z.re}
  have hsemi_bHalf : {z : ℂ | ‖z‖ = 5 / 2 ∧ 0 ≤ z.re} ⊆ bHalf := fun z hz =>
    (capH52_of_mem_sphere (mem_sphere_zero_iff_norm.mpr hz.1)).2
  have hY_step_sub : Y_step ⊆ Y :=
    union_subset (union_subset sdiff_subset hDY) ((image_mono hsemi_bHalf).trans hgY)
  have hH_step : ∀ F : Set S, F ⊆ Y_step → IsOArc F →
      ∃ Δ : Set S, Δ ⊆ Y_step ∧ IsClosedDisc Δ ∧ discBd Δ = F := by
    intro F hF hFO
    obtain ⟨Δ, hΔY, hΔ, hΔb⟩ := H F (hF.trans hY_step_sub) hFO
    refine ⟨Δ, fun x hx => ?_, hΔ, hΔb⟩
    by_cases hxb : x ∈ discBd Δ
    · exact hF (hΔb ▸ hxb)
    · exact Or.inl (Or.inl ⟨hΔY hx, fun hbd => hbd (isInteriorPoint_of_mem_discInt hman hΔ ⟨hx, hxb⟩)⟩)
  have hG := hD.isOArc_discBd
  obtain ⟨φG⟩ := id hG
  have hne : (φG 1).1 ≠ (φG (Circle.exp Real.pi)).1 := fun he => by
    have h1 := φG.injective (Subtype.ext he)
    have h2 := congrArg (fun w : Circle => (w : ℂ)) h1
    simp at h2
    norm_num at h2
  obtain ⟨α, β, hαβ, -, -, hr⟩ := hG.exists_arcs (φG 1).2 (φG _).2 hne
  have hU2 : (⋃ g' ∈ [α, β], range g') = discBd D := by rw [← hr]; simp
  obtain ⟨P, E, hPO, htame, hE, hEb, hclosedin, hhalf_E, hE_bHalf, hP_sub⟩ :=
    exists_boundary_tame_curve hS c hD.isClosed hD_disj [α, β]
      (by simpa using ⟨hαβ.1, hαβ.2⟩) (hU2.trans_subset (GraphMinor.Surface.discBd_subset D))
  have hbInt_Y : g '' bInt ⊆ Y \ bd S := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨hgY ⟨z, bInt_subset_bHalf hz, rfl⟩, fun hbd => ?_⟩
    exact hz.2.ne ((c.bd_iff z (bInt_subset_bHalf hz)).mp hbd)
  have hPY_step : P ⊆ Y_step := by
    rintro x hx
    rcases hP_sub hx with hx1 | hx2
    · exact Or.inl (Or.inl (hbInt_Y hx1))
    · exact Or.inr hx2
  have hEY_step : E ⊆ Y_step := by
    intro x hx
    by_cases hxb : x ∈ discBd E
    · exact hPY_step (hEb ▸ hxb)
    · exact Or.inl (Or.inl ⟨hgY (hE_bHalf hx),
        fun hbd => hbd (isInteriorPoint_of_mem_discInt hman hE ⟨hx, hxb⟩)⟩)
  by_cases h2 : ∃ x y, x ∈ P ∧ y ∈ P ∧ x ∈ D ∧ y ∈ D ∧ x ≠ y
  · obtain ⟨x, y, hxP, hyP, hxD, hyD, hxy⟩ := h2
    rw [hU2] at htame
    obtain ⟨F, hFf, hFc, hFu⟩ := htame
    let F₂ : Set (Set S) := {J ∈ F | Disjoint J D}
    have hF₂ : ⋃₀ F₂ = P \ D := by
      ext w
      constructor
      · rintro ⟨J, ⟨hJ, hJD⟩, hw⟩
        have h3 : w ∈ P \ discBd D := hFu ▸ mem_sUnion_of_mem hw hJ
        exact ⟨h3.1, fun h4 => Set.disjoint_left.mp hJD hw h4⟩
      · rintro ⟨hwP, hwD⟩
        have h3 : w ∈ P \ discBd D := ⟨hwP, fun h4 => hwD (GraphMinor.Surface.discBd_subset D h4)⟩
        rw [← hFu] at h3
        obtain ⟨J, hJ, hwJ⟩ := h3
        have hJb : Disjoint J (discBd D) := by
          rw [Set.disjoint_left]
          intro v hv hv'
          have : v ∈ P \ discBd D := hFu ▸ mem_sUnion_of_mem hv hJ
          exact this.2 hv'
        rcases hD.side hman (hFc J hJ) hJb with h4 | h4
        · exact absurd (h4 hwJ).1 hwD
        · exact ⟨J, ⟨hJ, h4⟩, hwJ⟩
    have hDY_step : D ⊆ Y_step := fun w hw => Or.inl (Or.inr hw)
    obtain ⟨D', hD'Y, hD', hDD', hPD'⟩ := exists_disc_cover hman hH_step hPY_step hPO hxP hyP hxy
      _ D F₂ hDY_step hD hxD hyD (hFf.subset fun J hJ => hJ.1) le_rfl (fun J hJ => hFc J hJ.1) hF₂
    obtain ⟨Δ, ⟨hΔD, hΔ, hΔb, -⟩, -⟩ := disc_oArc D' P hD' hPD' hPO
    have hEΔ : E = Δ := eq_of_discBd_eq hS hns hE hΔ (hEb.trans hΔb.symm)
    exact ⟨D', hD'Y, hD', hDD', hhalf_E.trans (hEΔ ▸ hΔD)⟩
  · push Not at h2
    have hdisj : Disjoint (discInt D) P := by
      rw [Set.disjoint_left]
      intro x hx hxP
      have hopen : IsOpen ({x}ᶜ : Set S) := isOpen_compl_singleton
      have hother : ∃ w ∈ P, w ≠ x := by
        obtain ⟨φP⟩ := id hPO
        by_cases h3 : (φP 1).1 = x
        · refine ⟨(φP (Circle.exp Real.pi)).1, (φP _).2, fun h4 => ?_⟩
          have h5 := φP.injective (Subtype.ext (h4.trans h3.symm))
          have h6 := congrArg (fun w : Circle => (w : ℂ)) h5
          simp at h6
          norm_num at h6
        · exact ⟨_, (φP 1).2, h3⟩
      obtain ⟨w, hwP, hwx⟩ := hother
      obtain ⟨v, hvP, hv1, hv2⟩ := hPO.isPreconnected _ _ (hD.isOpen_discInt hman) hopen
        (fun y _ => by
          by_cases h3 : y = x
          · exact .inl (h3 ▸ hx)
          · exact .inr h3) ⟨x, hxP, hx⟩ ⟨w, hwP, hwx⟩
      exact hv2 (h2 x v hxP hvP hx.1 hv1.1).symm
    have h0_in : (0 : ℂ) ∈ closedBall 0 2 ∩ bHalf :=
      ⟨mem_closedBall_zero_iff.mpr (by norm_num), mem_ball_zero_iff.mpr (by norm_num),
        capH52_nonneg 0⟩
    have hbdE : Disjoint (discInt D) (discBd E) := hEb ▸ hdisj
    rcases hE.side hman hD.isPreconnected_discInt hbdE with h3 | h3
    · refine ⟨E, hEY_step, hE, ?_, hhalf_E⟩
      exact hD.subset_closure_discInt.trans
        (closure_minimal (h3.trans (discInt_subset E)) hE.isClosed)
    · exact absurd (hclosedin ⟨0, h0_in, rfl⟩) (Set.disjoint_left.mp h3 hg0)
structure CollarChartData (S : Type) [TopologicalSpace S] where
  U : Set S
  h : S → ℂ
  g : ℂ → S
  W : Set S
  bdArc : Set S
structure IsValidCollarChart (Y : Set S) (d : CollarChartData S) : Prop where
  chart : BoundaryHalfChart d.U d.h d.g
  g_sub_Y : d.g '' bHalf ⊆ Y
  isOpen_W : IsOpen d.W
  W_sub_half : d.W ⊆ d.g '' {z : ℂ | ‖z‖ ≤ 5 / 2 ∧ 0 ≤ z.re}
  bd_sub_arc : d.g '' {z ∈ bHalf | z.re = capH52 z.im} ⊆ d.bdArc
  arc_sub_bd : d.bdArc ⊆ bd S
theorem closedBall_half_subset_bInt : closedBall (0 : ℂ) (1 / 2) ⊆ bInt := by
  intro z hz
  have hnorm : ‖z‖ ≤ 1 / 2 := mem_closedBall_zero_iff.mp hz
  have hre : z.re ≤ 1 / 2 := (le_abs_self _).trans ((Complex.abs_re_le_norm z).trans hnorm)
  have him : z.im ∈ Icc (-3 / 2 : ℝ) (3 / 2) := by
    have h1 := (Complex.abs_im_le_norm z).trans hnorm
    exact ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
  have hcap : 2 ≤ capH52 z.im := two_le_capH52 him
  exact ⟨mem_ball_zero_iff.mpr (by linarith), by linarith⟩
theorem exists_disc_merging_collar_charts (hS : IsSurface S) [ConnectedSpace S]
    (hns : ¬ IsSphere S) {Y : Set S}
    (H : ∀ F : Set S, F ⊆ Y → IsOArc F → ∃ Δ : Set S, Δ ⊆ Y ∧ IsClosedDisc Δ ∧ discBd Δ = F)
    (L : List (CollarChartData S))
    (hvalid : ∀ d ∈ L, IsValidCollarChart Y d)
    (hpw : L.Pairwise (fun d1 d2 => Disjoint d1.bdArc d2.bdArc))
    {D₀ : Set S} (hD₀Y : D₀ ⊆ Y \ bd S) (hD₀ : IsClosedDisc D₀)
    (hballs : ∀ d ∈ L, d.g '' closedBall 0 (1 / 2) ⊆ D₀) :
    ∃ D' : Set S, D' ⊆ (Y \ bd S) ∪ ⋃ d ∈ L, d.bdArc ∧ D' ⊆ Y ∧
      IsClosedDisc D' ∧ D₀ ⊆ D' ∧ ∀ d ∈ L, d.W ⊆ D' := by
  have : CompactSpace S := hS.1
  have : T2Space S := hS.2.1
  induction L with
  | nil =>
    refine ⟨D₀, ?_, hD₀Y.trans sdiff_subset, hD₀, Subset.rfl, by simp⟩
    simp only [List.not_mem_nil, iUnion_of_empty, iUnion_empty, union_empty]
    exact hD₀Y
  | cons d rest ih =>
    obtain ⟨hd_rest, hpw_rest⟩ := List.pairwise_cons.mp hpw
    have hd_val : IsValidCollarChart Y d := hvalid d List.mem_cons_self
    obtain ⟨D₁, hD₁_bd, hD₁Y, hD₁, hD₀D₁, hrest_W⟩ :=
      ih (fun d' hd' => hvalid d' (List.mem_cons_of_mem d hd')) hpw_rest
        (fun d' hd' => hballs d' (List.mem_cons_of_mem d hd'))
    have hb_open : IsOpen (d.g '' ball 0 (1 / 2)) :=
      hd_val.chart.isOpen_image_bInt hS isOpen_ball
        (ball_subset_closedBall.trans closedBall_half_subset_bInt)
    have hb_int : ∀ x ∈ d.g '' ball 0 (1 / 2), IsInteriorPoint x := by
      rintro _ ⟨z, hz, rfl⟩
      have hz_int := closedBall_half_subset_bInt (ball_subset_closedBall hz)
      by_contra hnot
      exact hz_int.2.ne ((hd_val.chart.bd_iff z (bInt_subset_bHalf hz_int)).mp hnot)
    have hb_sub_D₁ : d.g '' ball 0 (1 / 2) ⊆ D₁ :=
      (image_mono ball_subset_closedBall).trans
        ((hballs d List.mem_cons_self).trans hD₀D₁)
    have hb_discInt : d.g '' ball 0 (1 / 2) ⊆ discInt D₁ :=
      subset_discInt_of_isOpen hb_int hb_open hb_sub_D₁
    have hg0_in : d.g 0 ∈ discInt D₁ :=
      hb_discInt ⟨0, mem_ball_zero_iff.mpr (by norm_num), rfl⟩
    have hD₁_disj : Disjoint D₁ (d.g '' {z ∈ bHalf | z.re = capH52 z.im}) := by
      refine Disjoint.mono_right hd_val.bd_sub_arc (Set.disjoint_left.mpr fun x hxD₁ hxd => ?_)
      rcases hD₁_bd hxD₁ with hx_int | hx_rest
      · exact hx_int.2 (hd_val.arc_sub_bd hxd)
      · obtain ⟨d', hd', hxd'⟩ := mem_iUnion₂.mp hx_rest
        exact Set.disjoint_left.mp (hd_rest d' hd') hxd hxd'
    obtain ⟨D', hD'_step, hD', hD₁D', hhalf_D'⟩ :=
      exists_boundary_disc_merge hS hns H hD₁Y hD₁ hd_val.chart hd_val.g_sub_Y hg0_in hD₁_disj
    have hsemi_sub_arc : d.g '' {z : ℂ | ‖z‖ = 5 / 2 ∧ 0 ≤ z.re} ⊆ d.bdArc := by
      refine (image_mono ?_).trans hd_val.bd_sub_arc
      rintro z ⟨hz_norm, hz_re⟩
      have hsph : z ∈ sphere (0 : ℂ) (5 / 2) := mem_sphere_zero_iff_norm.mpr hz_norm
      exact ⟨(capH52_of_mem_sphere hsph).2, (re_eq_capH52_iff_nonneg hsph).mpr hz_re⟩
    have hsemi_sub_Y : d.g '' {z : ℂ | ‖z‖ = 5 / 2 ∧ 0 ≤ z.re} ⊆ Y := by
      refine (image_mono ?_).trans hd_val.g_sub_Y
      rintro z ⟨hz_norm, _⟩
      exact (capH52_of_mem_sphere (mem_sphere_zero_iff_norm.mpr hz_norm)).2
    refine ⟨D', ?_, ?_, hD', hD₀D₁.trans hD₁D', ?_⟩
    · intro x hx
      simp only [List.mem_cons, iUnion_iUnion_eq_or_left]
      rcases hD'_step hx with (hx_int | hxD₁) | hx_semi
      · exact Or.inl hx_int
      · rcases hD₁_bd hxD₁ with hx_int | hx_rest
        · exact Or.inl hx_int
        · exact Or.inr (Or.inr hx_rest)
      · exact Or.inr (Or.inl (hsemi_sub_arc hx_semi))
    · intro x hx
      rcases hD'_step hx with (hx_int | hxD₁) | hx_semi
      · exact hx_int.1
      · exact hD₁Y hxD₁
      · exact hsemi_sub_Y hx_semi
    · intro d' hd'
      rcases List.mem_cons.mp hd' with rfl | hd'_rest
      · exact hd_val.W_sub_half.trans hhalf_D'
      · exact (hrest_W d' hd'_rest).trans hD₁D'
noncomputable def tClamped (ε x : ℝ) : unitInterval :=
  ⟨max 0 (min 1 (-ε * x)), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
@[simp] theorem coe_tClamped (ε x : ℝ) : (tClamped ε x : ℝ) = max 0 (min 1 (-ε * x)) := rfl
theorem continuous_tClamped (ε : ℝ) : Continuous (tClamped ε) := by
  unfold tClamped
  refine Continuous.subtype_mk ?_ _
  fun_prop
theorem tClamped_of_mem_Icc {ε x : ℝ} (hε : 0 < ε) (h6ε : 6 * ε < 1) (hx : x ∈ Icc (-6 : ℝ) 0) :
    (tClamped ε x : ℝ) = -ε * x ∧ (tClamped ε x : ℝ) ∈ Icc 0 (6 * ε) := by
  have h1 : 0 ≤ -ε * x := by nlinarith [hx.2]
  have h2 : -ε * x ≤ 6 * ε := by nlinarith [hx.1]
  have h3 : min 1 (-ε * x) = -ε * x := min_eq_right (by linarith)
  have h4 : max 0 (-ε * x) = -ε * x := max_eq_right h1
  have heq : (tClamped ε x : ℝ) = -ε * x := by rw [coe_tClamped, h3, h4]
  exact ⟨heq, heq ▸ h1, heq ▸ h2⟩
noncomputable def collarG (b : Circle × unitInterval → S) (a d δ ε : ℝ) (z : ℂ) : S :=
  b (Circle.exp (stretchTo a d δ (psiShift z).im), tClamped ε (psiShift z).re)
theorem continuous_collarG {b : Circle × unitInterval → S} (hbc : Continuous b) (a d δ ε : ℝ) :
    Continuous (collarG b a d δ ε) := by
  unfold collarG
  refine hbc.comp (Continuous.prodMk ?_ ?_)
  · refine Circle.exp.continuous.comp ?_
    have hc_stretch : Continuous (stretchTo a d δ) := by unfold stretchTo; fun_prop
    exact hc_stretch.comp (Complex.continuous_im.comp psiShift.continuous)
  · exact (continuous_tClamped ε).comp (Complex.continuous_re.comp psiShift.continuous)
theorem stretchTo_mem_Icc_of_mem_Icc {a d δ x : ℝ} (had : a < d) (hδ : 0 < δ)
    (hx : x ∈ Icc (-3 : ℝ) 3) :
    stretchTo a d δ x ∈ Icc (a - 2 * δ) (d + 2 * δ) := by
  have hmono := (stretchTo_strictMono had hδ).monotone
  have hpts := stretchTo_eval_pts a d δ
  exact ⟨hpts.1 ▸ hmono hx.1, hpts.2.2.2.2.2 ▸ hmono hx.2⟩
noncomputable def mkCollarChart [CompactSpace S] [T2Space S]
    {b : Circle × unitInterval → S} (hbc : Continuous b) (hbi : Function.Injective b)
    {a d δ₀ δ ε : ℝ} (_hδ₀ : 0 < δ₀) (ha : δ₀ ≤ a) (had : a < d) (hd : d ≤ 2 * Real.pi - δ₀)
    (hδ : 0 < δ) (h2δ : 2 * δ < δ₀) (hε : 0 < ε) (h6ε : 6 * ε < 1) :
    CollarChartData S :=
  let g := collarG b a d δ ε
  let K_big : Set ℂ := psiShift.symm '' (Icc (-6 : ℝ) 0 ×ℂ Icc (-3 : ℝ) 3)
  have hK_big : IsCompact K_big :=
    (isCompact_Icc.reProdIm isCompact_Icc).image psiShift.symm.continuous
  have hinj : InjOn g K_big := by
    rintro z₁ ⟨w₁, hw₁, rfl⟩ z₂ ⟨w₂, hw₂, rfl⟩ heq
    have hprod := Prod.ext_iff.mp (hbi heq)
    have h1 := hprod.1
    have h2 := congrArg Subtype.val hprod.2
    simp only [psiShift.apply_symm_apply] at h1 h2
    rw [(tClamped_of_mem_Icc hε h6ε hw₁.1).1, (tClamped_of_mem_Icc hε h6ε hw₂.1).1] at h2
    have hre : w₁.re = w₂.re := by nlinarith
    have hm1 := stretchTo_mem_Icc_of_mem_Icc had hδ hw₁.2
    have hm2 := stretchTo_mem_Icc_of_mem_Icc had hδ hw₂.2
    have hIoc1 : stretchTo a d δ w₁.im ∈ Ioc 0 (2 * Real.pi) :=
      ⟨by linarith [hm1.1], by linarith [hm1.2]⟩
    have hIoc2 : stretchTo a d δ w₂.im ∈ Ioc 0 (2 * Real.pi) :=
      ⟨by linarith [hm2.1], by linarith [hm2.2]⟩
    have hst_eq : stretchTo a d δ w₁.im = stretchTo a d δ w₂.im :=
      Circle.exp_injOn_Ioc (a := 0) (b := 2 * Real.pi) (by linarith) hIoc1 hIoc2 h1
    have him : w₁.im = w₂.im := by
      have := congrArg (unstretchFrom a d δ) hst_eq
      rwa [unstretchFrom_stretchTo had hδ, unstretchFrom_stretchTo had hδ] at this
    rw [Complex.ext hre him]
  let h := Classical.choose (exists_inv_of_compact hK_big (continuous_collarG hbc a d δ ε) hinj)
  { U := g '' bHalf
    h := h
    g := g
    W := b '' ((Circle.exp '' Ioo a d) ×ˢ {t : unitInterval | t.1 < ε})
    bdArc := b '' ((Circle.exp '' Icc (a - 2 * δ) (d + 2 * δ)) ×ˢ {0}) }
theorem mkCollarChart_valid (hS : IsSurface S) {Y C : Set S} (hC_sub_bd : C ⊆ bd S)
    {b : Circle × unitInterval → S} (hbc : Continuous b) (hbi : Function.Injective b)
    (hopen : IsOpen (range b \ b '' {x | x.2 = 1}))
    (hbd_iff : ∀ w t, b (w, t) ∈ bd S ↔ t = 0)
    (hbC : ∀ w, b (w, 0) ∈ C)
    {a d δ₀ δ ε : ℝ} (hδ₀ : 0 < δ₀) (ha : δ₀ ≤ a) (had : a < d) (hd : d ≤ 2 * Real.pi - δ₀)
    (hδ : 0 < δ) (h2δ : 2 * δ < δ₀) (hε : 0 < ε) (h6ε : 6 * ε < 1)
    (hbY : ∀ θ ∈ Icc (a - 2 * δ) (d + 2 * δ), ∀ t : unitInterval, t.1 ≤ 6 * ε → b (Circle.exp θ, t) ∈ Y) :
    let ch := @mkCollarChart _ _ _ S _ hS.1 hS.2.1 b hbc hbi a d δ₀ δ ε hδ₀ ha had hd hδ h2δ hε h6ε
    IsValidCollarChart Y ch ∧
    ch.bdArc = b '' ((Circle.exp '' Icc (a - 2 * δ) (d + 2 * δ)) ×ˢ {0}) ∧
    ch.bdArc ⊆ C ∧
    (∀ θ ∈ Ioo a d, b (Circle.exp θ, 0) ∈ ch.W) := by
  have : CompactSpace S := hS.1
  have : T2Space S := hS.2.1
  set ch := @mkCollarChart _ _ _ S _ hS.1 hS.2.1 b hbc hbi a d δ₀ δ ε hδ₀ ha had hd hδ h2δ hε h6ε
  let g := collarG b a d δ ε
  let K_big : Set ℂ := psiShift.symm '' (Icc (-6 : ℝ) 0 ×ℂ Icc (-3 : ℝ) 3)
  have hK_big : IsCompact K_big :=
    (isCompact_Icc.reProdIm isCompact_Icc).image psiShift.symm.continuous
  have hinj : InjOn g K_big := by
    rintro z₁ ⟨w₁, hw₁, rfl⟩ z₂ ⟨w₂, hw₂, rfl⟩ heq
    have hprod := Prod.ext_iff.mp (hbi heq)
    have h1 := hprod.1
    have h2 := congrArg Subtype.val hprod.2
    simp only [psiShift.apply_symm_apply] at h1 h2
    rw [(tClamped_of_mem_Icc hε h6ε hw₁.1).1, (tClamped_of_mem_Icc hε h6ε hw₂.1).1] at h2
    have hre : w₁.re = w₂.re := by nlinarith
    have hm1 := stretchTo_mem_Icc_of_mem_Icc had hδ hw₁.2
    have hm2 := stretchTo_mem_Icc_of_mem_Icc had hδ hw₂.2
    have hIoc1 : stretchTo a d δ w₁.im ∈ Ioc 0 (2 * Real.pi) :=
      ⟨by linarith [hm1.1], by linarith [hm1.2]⟩
    have hIoc2 : stretchTo a d δ w₂.im ∈ Ioc 0 (2 * Real.pi) :=
      ⟨by linarith [hm2.1], by linarith [hm2.2]⟩
    have hst_eq : stretchTo a d δ w₁.im = stretchTo a d δ w₂.im :=
      Circle.exp_injOn_Ioc (a := 0) (b := 2 * Real.pi) (by linarith) hIoc1 hIoc2 h1
    have him : w₁.im = w₂.im := by
      have := congrArg (unstretchFrom a d δ) hst_eq
      rwa [unstretchFrom_stretchTo had hδ, unstretchFrom_stretchTo had hδ] at this
    rw [Complex.ext hre him]
  have hspec := Classical.choose_spec
    (exists_inv_of_compact hK_big (continuous_collarG hbc a d δ ε) hinj)
  have hbHalf_K : bHalf ⊆ K_big := by
    intro z hz
    obtain ⟨hre, him⟩ := psiShift_ball3_bounds hz.1 hz.2
    exact ⟨psiShift z, ⟨hre, ⟨him.1.le, him.2.le⟩⟩, psiShift.symm_apply_apply z⟩
  have hch_h : ch.h = Classical.choose
      (exists_inv_of_compact hK_big (continuous_collarG hbc a d δ ε) hinj) := rfl
  have hch_g : ch.g = g := rfl
  have hchart : BoundaryHalfChart ch.U ch.h ch.g := by
    refine ⟨hspec.1.mono (image_mono hbHalf_K), continuous_collarG hbc a d δ ε,
      ?_, mapsTo_image g bHalf, ?_, hspec.2.mono hbHalf_K, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      rw [hch_h, hspec.2 (hbHalf_K hz)]
      exact hz
    · rintro _ ⟨z, hz, rfl⟩
      rw [hch_h, hch_g, hspec.2 (hbHalf_K hz)]
    · intro z hz
      obtain ⟨hre, _⟩ := psiShift_ball3_bounds hz.1 hz.2
      rw [show ch.g z = collarG b a d δ ε z from rfl, collarG, hbd_iff, Subtype.ext_iff,
        (tClamped_of_mem_Icc hε h6ε hre).1, Icc.coe_zero]
      constructor
      · intro h0
        have : (psiShift z).re = 0 := by nlinarith
        rw [psiShift_re] at this
        linarith
      · intro h0
        have : (psiShift z).re = 0 := by rw [psiShift_re]; linarith
        rw [this, mul_zero]
  have hgY : ch.g '' bHalf ⊆ Y := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hre, him⟩ := psiShift_ball3_bounds hz.1 hz.2
    exact hbY _ (stretchTo_mem_Icc_of_mem_Icc had hδ ⟨him.1.le, him.2.le⟩)
      _ (tClamped_of_mem_Icc hε h6ε hre).2.2
  have hW_open : IsOpen ch.W := by
    refine isOpen_image_of_collar hbc hbi hopen ?_ ?_
    · exact (isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo).prod
        (isOpen_lt continuous_subtype_val continuous_const)
    · rintro ⟨_, t⟩ ⟨_, ht⟩
      exact Subtype.mk_lt_mk.mpr (ht.trans (by linarith))
  have hW_half : ch.W ⊆ ch.g '' {z : ℂ | ‖z‖ ≤ 5 / 2 ∧ 0 ≤ z.re} := by
    rintro _ ⟨⟨_, t⟩, ⟨⟨θ, hθ, rfl⟩, ht : t.1 < ε⟩, rfl⟩
    let w : ℂ := ⟨-(t.1 / ε), unstretchFrom a d δ θ⟩
    let z : ℂ := psiShift.symm w
    have hw_re : w.re ∈ Icc (-2 : ℝ) 0 := by
      have h1 : t.1 / ε ≤ 1 := (div_le_one hε).mpr ht.le
      have h2 : 0 ≤ t.1 / ε := div_nonneg t.2.1 hε.le
      exact ⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩
    have hw_im : w.im ∈ Icc (-3 / 2 : ℝ) (3 / 2) := by
      dsimp [w]
      rw [unstretchFrom_of_mem_Icc ⟨hθ.1.le, hθ.2.le⟩]
      have hpos : 0 < (d - a) / 2 := by linarith
      have h1 : -1 ≤ (θ - (a + d) / 2) / ((d - a) / 2) := by
        rw [le_div_iff₀ hpos]; linarith [hθ.1]
      have h2 : (θ - (a + d) / 2) / ((d - a) / 2) ≤ 1 := by
        rw [div_le_iff₀ hpos]; linarith [hθ.2]
      exact ⟨by linarith, by linarith⟩
    refine ⟨z, psiShift_symm_mem_closedBall hw_re hw_im, ?_⟩
    show b (Circle.exp (stretchTo a d δ (psiShift z).im), tClamped ε (psiShift z).re) =
      b (Circle.exp θ, t)
    rw [psiShift.apply_symm_apply]
    have hst : stretchTo a d δ w.im = θ := stretchTo_unstretchFrom had hδ θ
    have htc : tClamped ε w.re = t := by
      ext
      dsimp [w]
      have hmul : -ε * -(t.1 / ε) = t.1 := by field_simp
      rw [hmul, min_eq_right t.2.2, max_eq_right t.2.1]
    rw [hst, htc]
  have hbd_arc : ch.g '' {z ∈ bHalf | z.re = capH52 z.im} ⊆ ch.bdArc := by
    rintro _ ⟨z, ⟨hz, hre_eq⟩, rfl⟩
    obtain ⟨_, him⟩ := psiShift_ball3_bounds hz.1 hz.2
    have hre0 : (psiShift z).re = 0 := by rw [psiShift_re, hre_eq, sub_self]
    have htc0 : tClamped ε (psiShift z).re = 0 := by
      rw [hre0]
      ext
      simp [tClamped]
    refine ⟨(Circle.exp (stretchTo a d δ (psiShift z).im), 0), ⟨⟨_, ?_, rfl⟩, rfl⟩, ?_⟩
    · exact stretchTo_mem_Icc_of_mem_Icc had hδ ⟨him.1.le, him.2.le⟩
    · change b (Circle.exp (stretchTo a d δ (psiShift z).im), 0) =
        b (Circle.exp (stretchTo a d δ (psiShift z).im), tClamped ε (psiShift z).re)
      rw [htc0]
  have harc_C : ch.bdArc ⊆ C := by
    rintro _ ⟨⟨w, t⟩, ⟨_, ht : t = 0⟩, rfl⟩
    rw [ht]
    exact hbC w
  refine ⟨⟨hchart, hgY, hW_open, hW_half, hbd_arc, harc_C.trans hC_sub_bd⟩, rfl, harc_C, ?_⟩
  intro θ hθ
  exact ⟨(Circle.exp θ, 0), ⟨⟨θ, hθ, rfl⟩, hε⟩, rfl⟩
theorem isCompact_unionIcc (L : List (ℝ × ℝ)) : IsCompact (unionIcc L) := by
  induction L with
  | nil => exact isCompact_empty
  | cons p rest ih => exact isCompact_Icc.union ih
theorem exists_collar_charts_for_cuff (hS : IsSurface S) {Z Y C : Set S}
    (hZ : IsCompact Z) (hYo : IsOpen Y) (hZY : Z ⊆ Y) (hC : IsCuff C) (hnotCY : ¬ C ⊆ Y) :
    ∃ L : List (CollarChartData S),
      (∀ d ∈ L, IsValidCollarChart Y d ∧ d.bdArc ⊆ C) ∧
      L.Pairwise (fun d1 d2 => Disjoint d1.bdArc d2.bdArc) ∧
      Z ∩ C ⊆ ⋃ d ∈ L, d.W := by
  classical
  have : CompactSpace S := hS.1
  have : T2Space S := hS.2.1
  obtain ⟨y_miss, hy_miss, hy_notY⟩ := Set.not_subset.mp hnotCY
  have hy_notZ : y_miss ∉ Z := fun h => hy_notY (hZY h)
  have hCO : IsOArc C := (cuff_statement S hS).2.2 C hC
  obtain ⟨φ₀⟩ := id hCO
  let u_miss : Circle := φ₀.symm ⟨y_miss, hy_miss⟩
  let φ : Circle ≃ₜ C := (Homeomorph.mulRight u_miss).trans φ₀
  have hφ1 : (φ 1).1 = y_miss := by
    change (φ₀ (1 * u_miss)).1 = y_miss
    rw [one_mul, Homeomorph.apply_symm_apply]
  obtain ⟨b, hbc, hbi, _, hb0, hopen, hbd_iff⟩ :=
    exists_isolated_collar hS hC φ isOpen_univ (subset_univ _)
  have hbC : ∀ w, b (w, 0) ∈ C := fun w => by rw [hb0]; exact (φ w).2
  have hC_sub_bd : C ⊆ bd S := by
    obtain ⟨x, hx, rfl⟩ := hC
    exact connectedComponentIn_subset _ _
  let f₀ : ℝ → S := fun θ => b (Circle.exp θ, 0)
  have hf₀c : Continuous f₀ := hbc.comp (Circle.exp.continuous.prodMk continuous_const)
  have hf₀_0 : f₀ 0 ∉ Z := by
    show b (Circle.exp 0, 0) ∉ Z
    rw [Circle.exp_zero, hb0, hφ1]
    exact hy_notZ
  have hf₀_2pi : f₀ (2 * Real.pi) ∉ Z := by
    show b (Circle.exp (2 * Real.pi), 0) ∉ Z
    rw [Circle.exp_two_pi, hb0, hφ1]
    exact hy_notZ
  have hnotZ_open : IsOpen (f₀ ⁻¹' Zᶜ) := hZ.isClosed.isOpen_compl.preimage hf₀c
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hnotZ_open 0 hf₀_0
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.isOpen_iff.mp hnotZ_open (2 * Real.pi) hf₀_2pi
  let δ₀ : ℝ := min (1 / 2) (min (r₀ / 3) (r₂ / 3))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hδ₀_r₀ : 2 * δ₀ < r₀ := by
    have : δ₀ ≤ r₀ / 3 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hδ₀_r₂ : 2 * δ₀ < r₂ := by
    have : δ₀ ≤ r₂ / 3 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  let K_θ : Set ℝ := Icc (2 * δ₀) (2 * Real.pi - 2 * δ₀) ∩ f₀ ⁻¹' Z
  have hK_θ : IsCompact K_θ := isCompact_Icc.inter_right (hZ.isClosed.preimage hf₀c)
  have hU_θ : IsOpen (f₀ ⁻¹' Y) := hYo.preimage hf₀c
  have hKU : K_θ ⊆ f₀ ⁻¹' Y := fun θ hθ => hZY hθ.2
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := hK_θ.exists_thickening_subset_open hU_θ hKU
  let η : ℝ := min (δ₀ / 2) (r₁ / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_δ₀ : η ≤ δ₀ / 2 := min_le_left _ _
  have hη_r₁ : η < r₁ := (min_le_right _ _).trans_lt (half_lt_self hr₁_pos)
  obtain ⟨s, hs_cov⟩ := hK_θ.elim_finite_subcover
    (fun θ : K_θ => Ioo (θ.1 - η) (θ.1 + η)) (fun _ => isOpen_Ioo)
    (fun θ hθ => mem_iUnion.mpr ⟨⟨θ, hθ⟩, by linarith, by linarith⟩)
  let L_raw : List (ℝ × ℝ) := s.toList.map (fun θ : K_θ => (θ.1 - η, θ.1 + η))
  have hL_lt : ∀ p ∈ L_raw, p.1 < p.2 := by
    rintro p hp
    obtain ⟨θ, _, rfl⟩ := List.mem_map.mp hp
    linarith
  have hL_cd : ∀ p ∈ L_raw, δ₀ ≤ p.1 ∧ p.2 ≤ 2 * Real.pi - δ₀ := by
    rintro p hp
    obtain ⟨θ, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨by linarith [θ.2.1.1], by linarith [θ.2.1.2]⟩
  have hK_cov : K_θ ⊆ unionIoo L_raw := by
    intro x hx
    obtain ⟨θ, hθs, hx_Ioo⟩ := mem_iUnion₂.mp (hs_cov hx)
    refine mem_unionIoo.mpr ⟨(θ.1 - η, θ.1 + η), ?_, hx_Ioo⟩
    exact List.mem_map.mpr ⟨θ, Finset.mem_toList.mpr hθs, rfl⟩
  have hL_Y : unionIcc L_raw ⊆ f₀ ⁻¹' Y := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_unionIcc.mp hx
    obtain ⟨θ, _, rfl⟩ := List.mem_map.mp hp
    refine hr₁_sub (Metric.mem_thickening_iff.mpr ⟨θ.1, θ.2, ?_⟩)
    rw [Real.dist_eq]
    have hx_ge : θ.1 - η ≤ x := hxp.1
    have hx_le : x ≤ θ.1 + η := hxp.2
    exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans_lt hη_r₁
  let L_merged : List (ℝ × ℝ) := mergeList L_raw
  obtain ⟨hm_bounds, hm_pw, hm_Ioo, hm_Icc⟩ :=
    mergeList_properties L_raw hL_lt δ₀ (2 * Real.pi - δ₀) hL_cd
  obtain ⟨δ₁, hδ₁_pos, h2δ₁_lt, hm_gap⟩ := exists_min_gap L_merged hδ₀_pos hm_pw
  let F_collar : ℝ × unitInterval → S := fun x => b (Circle.exp x.1, x.2)
  have hF_cont : Continuous F_collar :=
    hbc.comp ((Circle.exp.continuous.comp continuous_fst).prodMk continuous_snd)
  have hK_box : IsCompact (unionIcc L_merged ×ˢ {(0 : unitInterval)}) :=
    (isCompact_unionIcc L_merged).prod isCompact_singleton
  have hK_box_sub : unionIcc L_merged ×ˢ {(0 : unitInterval)} ⊆ F_collar ⁻¹' Y := by
    rintro ⟨θ, t⟩ ⟨hθ, ht : t = 0⟩
    rw [ht]
    exact hL_Y (hm_Icc hθ)
  obtain ⟨r_box, hr_box_pos, hr_box_sub⟩ :=
    hK_box.exists_thickening_subset_open (hYo.preimage hF_cont) hK_box_sub
  let δ : ℝ := min δ₁ (r_box / 3)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (by positivity)
  have hδ_le_δ₁ : δ ≤ δ₁ := min_le_left _ _
  have h2δ_lt_δ₀ : 2 * δ < δ₀ := by linarith
  have h2δ_lt_r : 2 * δ < r_box := by
    have : δ ≤ r_box / 3 := min_le_right _ _
    linarith
  let ε : ℝ := min (1 / 7) (r_box / 7)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have h6ε_lt_1 : 6 * ε < 1 := by
    have : ε ≤ 1 / 7 := min_le_left _ _
    linarith
  have h6ε_lt_r : 6 * ε < r_box := by
    have : ε ≤ r_box / 7 := min_le_right _ _
    linarith
  have hbY_all : ∀ p ∈ L_merged, ∀ θ ∈ Icc (p.1 - 2 * δ) (p.2 + 2 * δ),
      ∀ t : unitInterval, t.1 ≤ 6 * ε → b (Circle.exp θ, t) ∈ Y := by
    intro p hp θ hθ t ht
    have hp_lt := (hm_bounds p hp).1
    let θ₀ : ℝ := max p.1 (min p.2 θ)
    have hθ₀_Icc : θ₀ ∈ Icc p.1 p.2 :=
      ⟨le_max_left _ _, max_le hp_lt.le (min_le_left _ _)⟩
    have hθ₀_mem : (θ₀, (0 : unitInterval)) ∈ unionIcc L_merged ×ˢ {(0 : unitInterval)} :=
      ⟨mem_unionIcc.mpr ⟨p, hp, hθ₀_Icc⟩, rfl⟩
    have hmem_pre : (θ, t) ∈ F_collar ⁻¹' Y := by
      refine hr_box_sub (Metric.mem_thickening_iff.mpr ⟨(θ₀, 0), hθ₀_mem, ?_⟩)
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · rw [Real.dist_eq]
        refine (abs_le.mpr ?_).trans_lt h2δ_lt_r
        constructor
        · rcases le_total θ p.2 with h1 | h1
          · simp only [θ₀, min_eq_right h1]
            rcases le_total p.1 θ with h2 | h2
            · simp [max_eq_right h2]; linarith
            · simp [max_eq_left h2]; linarith [hθ.1]
          · simp only [θ₀, min_eq_left h1, max_eq_right hp_lt.le]
            linarith [hθ.1, hp_lt]
        · rcases le_total θ p.2 with h1 | h1
          · simp only [θ₀, min_eq_right h1]
            rcases le_total p.1 θ with h2 | h2
            · simp [max_eq_right h2]; linarith
            · simp [max_eq_left h2]; linarith [hθ.1]
          · simp only [θ₀, min_eq_left h1, max_eq_right hp_lt.le]
            linarith [hθ.2]
      · rw [Subtype.dist_eq, Icc.coe_zero, Real.dist_eq, sub_zero, abs_of_nonneg t.2.1]
        exact ht.trans_lt h6ε_lt_r
    exact hmem_pre
  let mkP : {p : ℝ × ℝ // p ∈ L_merged} → CollarChartData S := fun ⟨p, hp⟩ =>
    @mkCollarChart _ _ _ S _ hS.1 hS.2.1 b hbc hbi p.1 p.2 δ₀ δ ε
      hδ₀_pos (hm_bounds p hp).2.1 (hm_bounds p hp).1 (hm_bounds p hp).2.2
      hδ_pos h2δ_lt_δ₀ hε_pos h6ε_lt_1
  let L : List (CollarChartData S) := L_merged.attach.map mkP
  refine ⟨L, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨⟨p, hp⟩, _, rfl⟩ := List.mem_map.mp hd
    have hval := mkCollarChart_valid hS hC_sub_bd hbc hbi hopen hbd_iff hbC
      hδ₀_pos (hm_bounds p hp).2.1 (hm_bounds p hp).1 (hm_bounds p hp).2.2
      hδ_pos h2δ_lt_δ₀ hε_pos h6ε_lt_1 (hbY_all p hp)
    exact ⟨hval.1, hval.2.2.1⟩
  · rw [List.pairwise_map]
    rw [List.pairwise_iff_getElem] at hm_gap ⊢
    intro i j hi hj hij
    simp only [List.length_attach] at hi hj
    simp only [List.getElem_attach]
    set p := L_merged[i]
    set q := L_merged[j]
    have hp : p ∈ L_merged := List.getElem_mem hi
    have hq : q ∈ L_merged := List.getElem_mem hj
    have hgap := hm_gap i j hi hj hij
    have hval_p := mkCollarChart_valid hS hC_sub_bd hbc hbi hopen hbd_iff hbC
      hδ₀_pos (hm_bounds p hp).2.1 (hm_bounds p hp).1 (hm_bounds p hp).2.2
      hδ_pos h2δ_lt_δ₀ hε_pos h6ε_lt_1 (hbY_all p hp)
    have hval_q := mkCollarChart_valid hS hC_sub_bd hbc hbi hopen hbd_iff hbC
      hδ₀_pos (hm_bounds q hq).2.1 (hm_bounds q hq).1 (hm_bounds q hq).2.2
      hδ_pos h2δ_lt_δ₀ hε_pos h6ε_lt_1 (hbY_all q hq)
    rw [Set.disjoint_left]
    intro x hxp hxq
    rw [hval_p.2.1] at hxp
    rw [hval_q.2.1] at hxq
    obtain ⟨⟨_, t₁⟩, ⟨⟨θ₁, hθ₁, rfl⟩, ht₁ : t₁ = 0⟩, rfl⟩ := hxp
    obtain ⟨⟨_, t₂⟩, ⟨⟨θ₂, hθ₂, rfl⟩, ht₂ : t₂ = 0⟩, heq⟩ := hxq
    have hexp : Circle.exp θ₁ = Circle.exp θ₂ := (Prod.ext_iff.mp (hbi heq)).1.symm
    have hbp := hm_bounds p hp
    have hbq := hm_bounds q hq
    have hIoc1 : θ₁ ∈ Ioc 0 (2 * Real.pi) :=
      ⟨by linarith [hθ₁.1, hbp.2.1], by linarith [hθ₁.2, hbp.2.2]⟩
    have hIoc2 : θ₂ ∈ Ioc 0 (2 * Real.pi) :=
      ⟨by linarith [hθ₂.1, hbq.2.1], by linarith [hθ₂.2, hbq.2.2]⟩
    have hθ_eq : θ₁ = θ₂ :=
      Circle.exp_injOn_Ioc (a := 0) (b := 2 * Real.pi) (by linarith) hIoc1 hIoc2 hexp
    rcases hgap with hlt | hlt <;> linarith [hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2]
  · rintro x ⟨hxZ, hxC⟩
    let w : Circle := φ.symm ⟨x, hxC⟩
    have hbw : b (w, 0) = x := by
      rw [hb0]
      exact congrArg Subtype.val (φ.apply_symm_apply ⟨x, hxC⟩)
    obtain ⟨θ, hθ_Ioc, hθ_exp⟩ := exists_circle_angle 1 w
    rw [one_mul] at hθ_exp
    have hf₀_θ : f₀ θ = x := by
      show b (Circle.exp θ, 0) = x
      rw [← hθ_exp, hbw]
    have hθ_ge : 2 * δ₀ ≤ θ := by
      by_contra hlt
      have hmem : θ ∈ Metric.ball 0 r₀ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hθ_Ioc.1]
        linarith
      exact hr₀_sub hmem (by show f₀ θ ∈ Z; rwa [hf₀_θ])
    have hθ_le : θ ≤ 2 * Real.pi - 2 * δ₀ := by
      by_contra hgt
      have hmem : θ ∈ Metric.ball (2 * Real.pi) r₂ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
        exact ⟨by linarith [hθ_Ioc.2], by linarith⟩
      exact hr₂_sub hmem (by show f₀ θ ∈ Z; rwa [hf₀_θ])
    have hθ_K : θ ∈ K_θ := ⟨⟨hθ_ge, hθ_le⟩, by show f₀ θ ∈ Z; rwa [hf₀_θ]⟩
    obtain ⟨p, hp, hθ_p⟩ := mem_unionIoo.mp (hm_Ioo (hK_cov hθ_K))
    have hval_p := mkCollarChart_valid hS hC_sub_bd hbc hbi hopen hbd_iff hbC
      hδ₀_pos (hm_bounds p hp).2.1 (hm_bounds p hp).1 (hm_bounds p hp).2.2
      hδ_pos h2δ_lt_δ₀ hε_pos h6ε_lt_1 (hbY_all p hp)
    refine mem_iUnion₂.mpr ⟨mkP ⟨p, hp⟩, List.mem_map.mpr ⟨⟨p, hp⟩, List.mem_attach _ _, rfl⟩, ?_⟩
    rw [← hf₀_θ]
    exact hval_p.2.2.2 θ hθ_p
theorem exists_combined_collar_charts (hS : IsSurface S) {Z Y : Set S}
    (hZ : IsCompact Z) (hYo : IsOpen Y) (hZY : Z ⊆ Y)
    (cs : List {C : Set S // C ∈ cuffs S}) (hnodup : cs.Nodup)
    (hnotCY : ∀ c ∈ cs, ¬ c.1 ⊆ Y) :
    ∃ L_all : List (CollarChartData S),
      (∀ d ∈ L_all, IsValidCollarChart Y d ∧ ∃ c ∈ cs, d.bdArc ⊆ c.1) ∧
      L_all.Pairwise (fun d1 d2 => Disjoint d1.bdArc d2.bdArc) ∧
      ∀ c ∈ cs, Z ∩ c.1 ⊆ ⋃ d ∈ L_all, d.W := by
  induction cs with
  | nil =>
    exact ⟨[], by simp, List.Pairwise.nil, by simp⟩
  | cons c rest ih =>
    obtain ⟨hc_notMem, hnodup_rest⟩ := List.nodup_cons.mp hnodup
    obtain ⟨L_rest, hrest_val, hrest_pw, hrest_cov⟩ :=
      ih hnodup_rest (fun c' hc' => hnotCY c' (List.mem_cons_of_mem c hc'))
    obtain ⟨L_c, hc_val, hc_pw, hc_cov⟩ :=
      exists_collar_charts_for_cuff hS hZ hYo hZY c.2 (hnotCY c List.mem_cons_self)
    refine ⟨L_c ++ L_rest, ?_, ?_, ?_⟩
    · intro d hd
      rcases List.mem_append.mp hd with hdc | hdr
      · obtain ⟨h1, h2⟩ := hc_val d hdc
        exact ⟨h1, c, List.mem_cons_self, h2⟩
      · obtain ⟨h1, c', hc', h2⟩ := hrest_val d hdr
        exact ⟨h1, c', List.mem_cons_of_mem c hc', h2⟩
    · refine List.pairwise_append.mpr ⟨hc_pw, hrest_pw, ?_⟩
      intro d₁ hd₁ d₂ hd₂
      have hd₁_sub : d₁.bdArc ⊆ c.1 := (hc_val d₁ hd₁).2
      obtain ⟨_, c', hc', hd₂_sub⟩ := hrest_val d₂ hd₂
      refine Disjoint.mono hd₁_sub hd₂_sub (Set.disjoint_left.mpr fun x hxc hxc' => ?_)
      obtain ⟨y₁, _, hEq₁⟩ := c.2
      obtain ⟨y₂, _, hEq₂⟩ := c'.2
      have hx₁ : x ∈ connectedComponentIn (bd S) y₁ := by rwa [hEq₁]
      have hx₂ : x ∈ connectedComponentIn (bd S) y₂ := by rwa [hEq₂]
      have h1 : connectedComponentIn (bd S) x = c.1 :=
        (connectedComponentIn_eq hx₁).symm.trans hEq₁
      have h2 : connectedComponentIn (bd S) x = c'.1 :=
        (connectedComponentIn_eq hx₂).symm.trans hEq₂
      exact hc_notMem (Subtype.ext (h1.symm.trans h2) ▸ hc')
    · intro c' hc'
      rcases List.mem_cons.mp hc' with rfl | hc'_rest
      · refine hc_cov.trans (iUnion₂_mono' fun d hd => ⟨d, List.mem_append_left _ hd, Subset.rfl⟩)
      · refine (hrest_cov c' hc'_rest).trans
          (iUnion₂_mono' fun d hd => ⟨d, List.mem_append_right _ hd, Subset.rfl⟩)
theorem solidFlat_boundarySurface_planar_core (hS : IsSurface S) [ConnectedSpace S]
    (hbd : bd S ≠ ∅) {Z Y : Set S} (hZc : IsClosed Z) (hZY : Z ⊆ Y)
    (hYo : IsOpen Y) (hYp : IsPreconnected Y)
    (H : ∀ F : Set S, F ⊆ Y → IsOArc F → ∃ Δ : Set S, Δ ⊆ Y ∧ IsClosedDisc Δ ∧ discBd Δ = F) :
    IsPlanar Z := by
  classical
  have : CompactSpace S := hS.1
  have : T2Space S := hS.2.1
  rcases Y.eq_empty_or_nonempty with rfl | hYne
  · have hZ_empty : Z = ∅ := subset_eq_empty hZY rfl
    obtain ⟨x₀⟩ := ‹ConnectedSpace S›.toNonempty
    obtain ⟨D₀, _, hD₀⟩ := exists_initial_disc_interior hS isOpen_univ ⟨x₀, mem_univ x₀⟩
    exact ⟨D₀, hD₀, hZ_empty ▸ empty_subset _⟩
  · by_cases hcuff : ∃ C ∈ cuffs S, C ⊆ Y
    · obtain ⟨C, hC, hCY⟩ := hcuff
      exact isPlanar_of_cuff_subset hS hZY H hC hCY
    · push Not at hcuff
      have hns : ¬ IsSphere S := not_isSphere_of_bd_ne_empty hbd
      have hfin : (cuffs S).Finite := (cuff_statement S hS).2.1
      let cs : List {C : Set S // C ∈ cuffs S} :=
        hfin.toFinset.attach.toList.map (fun ⟨C, hC⟩ => ⟨C, hfin.mem_toFinset.mp hC⟩)
      have hcs_nodup : cs.Nodup := by
        refine (Finset.nodup_toList _).map ?_
        rintro ⟨C₁, _⟩ ⟨C₂, _⟩ heq
        exact Subtype.ext (Subtype.mk.inj heq)
      have hcs_mem : ∀ C (hC : C ∈ cuffs S), (⟨C, hC⟩ : {C : Set S // C ∈ cuffs S}) ∈ cs := by
        intro C hC
        refine List.mem_map.mpr ⟨⟨C, hfin.mem_toFinset.mpr hC⟩, ?_, rfl⟩
        exact Finset.mem_toList.mpr (Finset.mem_attach _ _)
      obtain ⟨L_all, hL_val, hL_pw, hL_cov⟩ :=
        exists_combined_collar_charts hS hZc.isCompact hYo hZY cs hcs_nodup
          (fun c _ => hcuff c.1 c.2)
      have hvalid : ∀ d ∈ L_all, IsValidCollarChart Y d := fun d hd => (hL_val d hd).1
      let W_union : Set S := ⋃ d ∈ L_all, d.W
      have hW_open : IsOpen W_union :=
        isOpen_biUnion fun d hd => (hvalid d hd).isOpen_W
      have hZ_bd_cov : Z ∩ bd S ⊆ W_union := by
        rintro x ⟨hxZ, hxb⟩
        let C := connectedComponentIn (bd S) x
        have hC : C ∈ cuffs S := ⟨x, hxb, rfl⟩
        have hxC : x ∈ C := mem_connectedComponentIn hxb
        exact hL_cov ⟨C, hC⟩ (hcs_mem C hC) ⟨hxZ, hxC⟩
      let K₁ : Set S := Z \ W_union
      have hK₁ : IsCompact K₁ := (hZc.sdiff hW_open).isCompact
      have hK₁_sub : K₁ ⊆ Y \ bd S := by
        rintro x ⟨hxZ, hxW⟩
        exact ⟨hZY hxZ, fun hxb => hxW (hZ_bd_cov ⟨hxZ, hxb⟩)⟩
      let K₂ : Set S := ⋃ d ∈ L_all, d.g '' closedBall 0 (1 / 2)
      have hK₂ : IsCompact K₂ := by
        refine L_all.finite_toSet.isCompact_biUnion fun d hd => ?_
        exact (isCompact_closedBall 0 (1 / 2)).image (hvalid d hd).chart.gc
      have hK₂_sub : K₂ ⊆ Y \ bd S := by
        refine iUnion₂_subset fun d hd => ?_
        rintro _ ⟨z, hz, rfl⟩
        have hz_int := closedBall_half_subset_bInt hz
        refine ⟨(hvalid d hd).g_sub_Y ⟨z, bInt_subset_bHalf hz_int, rfl⟩, fun hbd_g => ?_⟩
        exact hz_int.2.ne (((hvalid d hd).chart.bd_iff z (bInt_subset_bHalf hz_int)).mp hbd_g)
      let K₀ : Set S := K₁ ∪ K₂
      have hK₀ : IsCompact K₀ := hK₁.union hK₂
      have hK₀_sub : K₀ ⊆ Y \ bd S := union_subset hK₁_sub hK₂_sub
      obtain ⟨D_init, hD_init_sub, hD_init⟩ := exists_initial_disc_interior hS hYo hYne
      have hint : ∀ x ∈ Y \ bd S, IsInteriorPoint x := fun x hx =>
        Decidable.byContradiction fun hni => hx.2 hni
      have hY'o : IsOpen (Y \ bd S) := hYo.sdiff (cuff_statement S hS).1
      have hY'c : IsPreconnected (Y \ bd S) := isPreconnected_diff_bd hS hYo hYp
      have hH' : ∀ F : Set S, F ⊆ Y \ bd S → IsOArc F →
          ∃ Δ : Set S, Δ ⊆ Y \ bd S ∧ IsClosedDisc Δ ∧ discBd Δ = F :=
        fun F hF hFO => disc_subset_diff_bd_of_oArc hS H hF hFO
      obtain ⟨D₀, hD₀Y, hD₀, _, hK₀_D₀⟩ :=
        exists_disc_compact_interior hS hns hint hY'o hY'c hH' hK₀ hK₀_sub hD_init_sub hD_init
      have hballs : ∀ d ∈ L_all, d.g '' closedBall 0 (1 / 2) ⊆ D₀ := by
        intro d hd x hx
        have hxK₂ : x ∈ K₂ := mem_iUnion₂.mpr ⟨d, hd, hx⟩
        exact discInt_subset D₀ (hK₀_D₀ (Or.inr hxK₂))
      obtain ⟨D', _, _, hD', hD₀D', hW_D'⟩ :=
        exists_disc_merging_collar_charts hS hns H L_all hvalid hL_pw hD₀Y hD₀ hballs
      refine ⟨D', hD', fun x hxZ => ?_⟩
      by_cases hxW : x ∈ W_union
      · obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.mp hxW
        exact hW_D' d hd hxd
      · have hxK₁ : x ∈ K₁ := ⟨hxZ, hxW⟩
        exact hD₀D' (discInt_subset D₀ (hK₀_D₀ (Or.inl hxK₁)))
end GraphMinor.GM07
end
section
namespace GraphMinor.GM07
open Set Function Topology Metric unitInterval OnePoint Classical
open GraphMinor.Surface GraphMinor.GM11

variable {S : Type} [TopologicalSpace S]
theorem joinedIn_iff_eq_or_exists_isLineWithEnds [T2Space S] {Z : Set S} {a b : S}
    (ha : a ∈ Z) (hb : b ∈ Z) :
    JoinedIn Z a b ↔ a = b ∨ ∃ L : Set S, L ⊆ Z ∧ IsLineWithEnds L a b := by
  constructor
  · intro h
    rcases eq_or_ne a b with rfl | hne
    · exact Or.inl rfl
    · obtain ⟨γ, hγ⟩ := h
      obtain ⟨e, he_cont, he_inj, he0, he1, he_sub⟩ :=
        exists_arc_of_path γ.continuous (by simpa [γ.source, γ.target] using hne)
      have he_emb : IsEmbedding e := (he_cont.isClosedEmbedding he_inj).isEmbedding
      refine Or.inr ⟨range e, ?_, he_emb.toHomeomorph, ?_, ?_⟩
      · intro x hx
        obtain ⟨t, rfl⟩ := he_sub hx
        exact hγ t
      · exact he0.trans γ.source
      · exact he1.trans γ.target
  · rintro (rfl | ⟨L, hLZ, f, hf0, hf1⟩)
    · exact JoinedIn.refl ha
    · let p : Path a b :=
        { toContinuousMap := ⟨fun t => (f t).1, continuous_subtype_val.comp f.continuous⟩
          source' := hf0
          target' := hf1 }
      exact ⟨p, fun t => hLZ (f t).2⟩
theorem isArcConnected_iff_joinedIn [T2Space S] {Z : Set S} :
    IsArcConnected Z ↔ ∀ a ∈ Z, ∀ b ∈ Z, JoinedIn Z a b := by
  constructor
  · intro h a ha b hb
    rw [joinedIn_iff_eq_or_exists_isLineWithEnds ha hb]
    rcases eq_or_ne a b with rfl | hne
    · exact Or.inl rfl
    · exact Or.inr (h a ha b hb hne)
  · intro h a ha b hb hne
    have hj := (joinedIn_iff_eq_or_exists_isLineWithEnds ha hb).mp (h a ha b hb)
    exact hj.resolve_left hne
theorem IsPathConnected.isArcConnected [T2Space S] {Z : Set S} (hZ : IsPathConnected Z) :
    IsArcConnected Z :=
  isArcConnected_iff_joinedIn.mpr fun _ ha _ hb => hZ.joinedIn _ ha _ hb
theorem isArcConnected_iff_isPathConnected [T2Space S] {Z : Set S} (hne : Z.Nonempty) :
    IsArcConnected Z ↔ IsPathConnected Z := by
  refine ⟨fun h => ?_, IsPathConnected.isArcConnected⟩
  obtain ⟨x₀, hx₀⟩ := hne
  exact ⟨x₀, hx₀, fun {y} hy => isArcConnected_iff_joinedIn.mp h x₀ hx₀ y hy⟩
theorem IsArcConnected.isPreconnected [T2Space S] {Z : Set S} (hZ : IsArcConnected Z) :
    IsPreconnected Z := by
  rcases Z.eq_empty_or_nonempty with rfl | hne
  · exact isPreconnected_empty
  · exact ((isArcConnected_iff_isPathConnected hne).mp hZ).isConnected.isPreconnected
theorem isArcConnected_pathComponentIn [T2Space S] (Z : Set S) (a : S) :
    IsArcConnected (pathComponentIn Z a) := by
  by_cases ha : a ∈ Z
  · exact IsPathConnected.isArcConnected (isPathConnected_pathComponentIn ha)
  · intro x hx
    exact absurd (pathComponentIn_subset hx) fun _ => ha (by
      obtain ⟨p, hp⟩ := hx
      rw [← p.source]
      exact hp 0)
theorem IsOArc.isArcConnected [T2Space S] {F : Set S} (hF : IsOArc F) :
    IsArcConnected F := by
  obtain ⟨φ⟩ := hF
  have hIcc : IsPathConnected (Icc (0 : ℝ) (2 * Real.pi)) :=
    (convex_Icc (0 : ℝ) (2 * Real.pi)).isPathConnected ⟨0, left_mem_Icc.mpr (by positivity)⟩
  let g : ℝ → S := fun t => (φ (Circle.exp t)).1
  have hg : Continuous g :=
    continuous_subtype_val.comp (φ.continuous.comp Circle.exp.continuous)
  have himg : g '' Icc 0 (2 * Real.pi) = F := by
    ext x
    constructor
    · rintro ⟨t, _, rfl⟩
      exact (φ _).2
    · intro hxF
      have h2pi : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
      let z : Circle := φ.symm ⟨x, hxF⟩
      let t : ℝ := toIcoMod h2pi 0 (Complex.arg z)
      have ht_mem : t ∈ Icc 0 (2 * Real.pi) :=
        ⟨(toIcoMod_mem_Ico h2pi 0 (Complex.arg z)).1,
          by linarith [(toIcoMod_mem_Ico h2pi 0 (Complex.arg z)).2]⟩
      have hexp : Circle.exp t = z := by
        have h1 : t = Complex.arg z - toIcoDiv h2pi 0 (Complex.arg z) • (2 * Real.pi) := rfl
        have h2 : Circle.exp t = Circle.exp (Complex.arg z) := by
          rw [h1, zsmul_eq_mul]
          exact Circle.exp_eq_exp.mpr ⟨-toIcoDiv h2pi 0 (Complex.arg z), by push_cast; ring⟩
        exact h2.trans (Circle.exp_arg z)
      refine ⟨t, ht_mem, ?_⟩
      show (φ (Circle.exp t)).1 = x
      rw [hexp, φ.apply_symm_apply]
  have hF_pc : IsPathConnected F := himg ▸ hIcc.image hg
  exact IsPathConnected.isArcConnected hF_pc
theorem theorem_11_3_proof
    (hS : IsSurface S) {Δ Y : Set S} (hΔ : IsClosedDisc Δ)
    (hY_arc : IsArcConnected (Y ∩ discBd Δ)) :
    (∀ φ : C(Circle, S), range φ ⊆ Y ∪ (Δ \ discBd Δ) →
      ((∃ z : Circle, φ z ∉ Δ \ discBd Δ) ∨ (Y ∩ discBd Δ).Nonempty) →
      ∃ ψ : C(Circle, S), range ψ ⊆ Y ∧ range ψ ⊆ range φ ∪ discBd Δ ∧
        ClosedCurvesHomotopicIn univ φ ψ) ∧
    (IsFlat Y → IsFlat (Y ∪ (Δ \ discBd Δ))) :=
  ⟨fun φ hφ hne => disc_interior_curve_homotopy hS hΔ hY_arc φ hφ hne,
   fun hY_flat => isFlat_union_disc_diff_discBd hS hΔ hY_arc hY_flat⟩
theorem theorem_11_5_proof
    (hS : IsSurface S) {Z : Set S} (hZ_flat : IsFlat Z) (hZ_lac : IsLocallyArcConnected Z) :
    ∃ Y : Set S, Z ⊆ Y ∧ IsOpen Y ∧ IsFlat Y ∧ IsLocallyArcConnected Y ∧
      (IsArcConnected Z → IsArcConnected Y) :=
  flat_locallyArcConnected_open_superset hS hZ_flat hZ_lac
theorem theorem_11_6_proof (hS : IsSurface S) {Z₁ Z₂ : Set S}
    (h₁ : IsSolid Z₁) (h₂ : IsSolid Z₂) :
    IsSolid (Z₁ ∪ Z₂) := by
  have : T2Space S := hS.2.1
  refine ⟨?_, h₁.2.union h₂.2⟩
  intro z hz A hA_open hzA
  set X : Set S := pathComponentIn ((Z₁ ∪ Z₂) ∩ A) z
  have hzX : z ∈ X := mem_pathComponentIn_self ⟨hz, hzA⟩
  have hX_sub : X ⊆ (Z₁ ∪ Z₂) ∩ A := pathComponentIn_subset
  have hex₁ : ∀ x ∈ X, ∃ A₁ : Set S, A₁ ⊆ A ∧ x ∈ A₁ ∧ IsOpen A₁ ∧ Z₁ ∩ A₁ ⊆ X := by
    intro x hxX
    by_cases hx₁ : x ∈ Z₁
    · obtain ⟨A₁, hA₁_sub, hxA₁, hA₁_open, hZ₁A₁_arc⟩ :=
        h₁.1 x hx₁ A hA_open (hX_sub hxX).2
      refine ⟨A₁, hA₁_sub, hxA₁, hA₁_open, fun y hy => ?_⟩
      have hj : JoinedIn (Z₁ ∩ A₁) x y :=
        isArcConnected_iff_joinedIn.mp hZ₁A₁_arc x ⟨hx₁, hxA₁⟩ y hy
      refine JoinedIn.trans hxX (hj.mono fun w hw => ⟨Or.inl hw.1, hA₁_sub hw.2⟩)
    · refine ⟨A \ Z₁, sdiff_subset, ⟨(hX_sub hxX).2, hx₁⟩, hA_open.sdiff h₁.2, ?_⟩
      rintro y ⟨hy₁, _, hynot₁⟩
      exact absurd hy₁ hynot₁
  have hex₂ : ∀ x ∈ X, ∃ A₂ : Set S, A₂ ⊆ A ∧ x ∈ A₂ ∧ IsOpen A₂ ∧ Z₂ ∩ A₂ ⊆ X := by
    intro x hxX
    by_cases hx₂ : x ∈ Z₂
    · obtain ⟨A₂, hA₂_sub, hxA₂, hA₂_open, hZ₂A₂_arc⟩ :=
        h₂.1 x hx₂ A hA_open (hX_sub hxX).2
      refine ⟨A₂, hA₂_sub, hxA₂, hA₂_open, fun y hy => ?_⟩
      have hj : JoinedIn (Z₂ ∩ A₂) x y :=
        isArcConnected_iff_joinedIn.mp hZ₂A₂_arc x ⟨hx₂, hxA₂⟩ y hy
      refine JoinedIn.trans hxX (hj.mono fun w hw => ⟨Or.inr hw.1, hA₂_sub hw.2⟩)
    · refine ⟨A \ Z₂, sdiff_subset, ⟨(hX_sub hxX).2, hx₂⟩, hA_open.sdiff h₂.2, ?_⟩
      rintro y ⟨hy₂, _, hynot₂⟩
      exact absurd hy₂ hynot₂
  set A' : Set S := ⋃ (x : S) (hx : x ∈ X), (hex₁ x hx).choose ∩ (hex₂ x hx).choose
  have hA'_sub : A' ⊆ A :=
    iUnion₂_subset fun x hx => inter_subset_left.trans (hex₁ x hx).choose_spec.1
  have hzA' : z ∈ A' :=
    mem_iUnion₂.mpr ⟨z, hzX, (hex₁ z hzX).choose_spec.2.1, (hex₂ z hzX).choose_spec.2.1⟩
  have hA'_open : IsOpen A' :=
    isOpen_iUnion fun x => isOpen_iUnion fun hx =>
      (hex₁ x hx).choose_spec.2.2.1.inter (hex₂ x hx).choose_spec.2.2.1
  have h_inter_eq : (Z₁ ∪ Z₂) ∩ A' = X := by
    refine Subset.antisymm ?_ (fun x hx => ⟨(hX_sub hx).1,
      mem_iUnion₂.mpr ⟨x, hx, (hex₁ x hx).choose_spec.2.1, (hex₂ x hx).choose_spec.2.1⟩⟩)
    rintro y ⟨hyZ, hyA'⟩
    obtain ⟨x, hx, hy₁, hy₂⟩ := mem_iUnion₂.mp hyA'
    rcases hyZ with hyZ₁ | hyZ₂
    · exact (hex₁ x hx).choose_spec.2.2.2 ⟨hyZ₁, hy₁⟩
    · exact (hex₂ x hx).choose_spec.2.2.2 ⟨hyZ₂, hy₂⟩
  refine ⟨A', hA'_sub, hzA', hA'_open, ?_⟩
  rw [h_inter_eq]
  exact isArcConnected_pathComponentIn ((Z₁ ∪ Z₂) ∩ A) z
theorem arcComponentsIn_eq_image_pathComponentIn (Z : Set S) :
    arcComponentsIn Z = (pathComponentIn Z) '' Z := by
  ext C
  constructor
  · rintro ⟨⟨x, hxC⟩, hCZ, hC_pc, hC_max⟩
    have hxZ : x ∈ Z := hCZ hxC
    refine ⟨x, hxZ, ?_⟩
    exact hC_max (pathComponentIn Z x) pathComponentIn_subset (isPathConnected_pathComponentIn hxZ)
      (hC_pc.subset_pathComponentIn hxC hCZ)
  · rintro ⟨x, hxZ, rfl⟩
    exact pathComponentIn_mem_arcComponentsIn hxZ
theorem arcComponentsIn_finite_of_isSolid (hS : IsSurface S) {Z : Set S} (hZ : IsSolid Z) :
    (arcComponentsIn Z).Finite := by
  have : CompactSpace S := hS.1
  have : T2Space S := hS.2.1
  have hZ_compact : IsCompact Z := hZ.2.isCompact
  have hex : ∀ z : S, ∃ A : Set S, IsOpen A ∧ z ∈ A ∧ (z ∈ Z → IsArcConnected (Z ∩ A)) := by
    intro z
    by_cases hz : z ∈ Z
    · obtain ⟨A, _, hzA, hA_open, hZA_arc⟩ := hZ.1 z hz univ isOpen_univ (mem_univ z)
      exact ⟨A, hA_open, hzA, fun _ => hZA_arc⟩
    · exact ⟨univ, isOpen_univ, mem_univ z, fun hz' => absurd hz' hz⟩
  choose A hA_open hzA hZA_arc using hex
  have hcov : Z ⊆ ⋃ z ∈ Z, A z := fun z hz => mem_iUnion₂.mpr ⟨z, hz, hzA z⟩
  obtain ⟨t, htZ, ht_fin, ht_cov⟩ :=
    hZ_compact.elim_finite_subcover_image (fun z _ => hA_open z) hcov
  rw [arcComponentsIn_eq_image_pathComponentIn]
  refine (ht_fin.image (pathComponentIn Z)).subset ?_
  rintro _ ⟨y, hyZ, rfl⟩
  obtain ⟨z, hzt, hyAz⟩ := mem_iUnion₂.mp (ht_cov hyZ)
  have hzZ : z ∈ Z := htZ hzt
  have hj : JoinedIn (Z ∩ A z) z y :=
    isArcConnected_iff_joinedIn.mp (hZA_arc z hzZ) z ⟨hzZ, hzA z⟩ y ⟨hyZ, hyAz⟩
  have hjZ : JoinedIn Z z y := hj.mono inter_subset_left
  refine ⟨z, hzt, ?_⟩
  exact (pathComponentIn_congr hjZ).symm
theorem isArcConnected_of_arcComponentsIn_ncard_le_one [T2Space S] {Z : Set S}
    (hfin : (arcComponentsIn Z).Finite) (hle : (arcComponentsIn Z).ncard ≤ 1) :
    IsArcConnected Z := by
  rw [isArcConnected_iff_joinedIn]
  intro a ha b hb
  have haC : pathComponentIn Z a ∈ arcComponentsIn Z := pathComponentIn_mem_arcComponentsIn ha
  have hbC : pathComponentIn Z b ∈ arcComponentsIn Z := pathComponentIn_mem_arcComponentsIn hb
  have heq : pathComponentIn Z a = pathComponentIn Z b :=
    (Set.ncard_le_one_iff hfin).mp hle haC hbC
  have hb_mem : b ∈ pathComponentIn Z a := heq ▸ mem_pathComponentIn_self hb
  exact hb_mem
theorem isSolid_singleton [T2Space S] (x : S) : IsSolid ({x} : Set S) := by
  refine ⟨fun z hz A hA_open hzA => ⟨A, Subset.rfl, hzA, hA_open, ?_⟩, isClosed_singleton⟩
  intro a ha b hb hne
  rw [mem_singleton_iff.mp ha.1, mem_singleton_iff.mp hb.1] at hne
  exact absurd rfl hne
theorem isFlat_singleton (x : S) : IsFlat ({x} : Set S) := by
  intro φ hφ
  refine ⟨x, mem_univ x, ⟨ContinuousMap.const (Circle × unitInterval) x, fun _ => mem_univ x, ?_, ?_⟩⟩
  · intro z
    exact (mem_singleton_iff.mp (hφ (mem_range_self z))).symm
  · intro _
    rfl
theorem isArcConnected_singleton (x : S) : IsArcConnected ({x} : Set S) := by
  intro a ha b hb hne
  rw [mem_singleton_iff.mp ha, mem_singleton_iff.mp hb] at hne
  exact absurd rfl hne
theorem theorem_11_7_proof
    (hS : IsSurface S) [ConnectedSpace S] {Z : Set S}
    (hZ_solid : IsSolid Z) (hZ_flat : IsFlat Z) :
    ∃ Y : Set S, Z ⊆ Y ∧ IsSolid Y ∧ IsFlat Y ∧ IsArcConnected Y := by
  have : T2Space S := hS.2.1
  suffices h_ind : ∀ n : ℕ, ∀ W : Set S, IsSolid W → IsFlat W → (arcComponentsIn W).ncard = n →
      ∃ Y : Set S, W ⊆ Y ∧ IsSolid Y ∧ IsFlat Y ∧ IsArcConnected Y by
    exact h_ind (arcComponentsIn Z).ncard Z hZ_solid hZ_flat rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W hW_solid hW_flat hn
    by_cases hle : n ≤ 1
    · refine ⟨W, Subset.rfl, hW_solid, hW_flat, ?_⟩
      exact isArcConnected_of_arcComponentsIn_ncard_le_one
        (arcComponentsIn_finite_of_isSolid hS hW_solid) (hn ▸ hle)
    · have h2 : 2 ≤ (arcComponentsIn W).ncard := by omega
      obtain ⟨T, a, b, _, _, hT_solid, hWT_flat, hWT_lt⟩ :=
        solid_bridge_arc hS hW_solid hW_flat h2
      have hWT_solid : IsSolid (W ∪ T) := theorem_11_6_proof hS hW_solid hT_solid
      rw [hn] at hWT_lt
      obtain ⟨Y, hWTY, hY_solid, hY_flat, hY_arc⟩ :=
        ih (arcComponentsIn (W ∪ T)).ncard hWT_lt (W ∪ T) hWT_solid hWT_flat rfl
      exact ⟨Y, subset_union_left.trans hWTY, hY_solid, hY_flat, hY_arc⟩
theorem exists_maximal_open_flat_arcConnected {Z : Set S}
    (hZ_open : IsOpen Z) (hZ_flat : IsFlat Z) (hZ_arc : IsArcConnected Z) :
    ∃ Y : Set S, Maximal (fun W : Set S => Z ⊆ W ∧ IsOpen W ∧ IsFlat W ∧ IsArcConnected W) Y := by
  let P : Set (Set S) := {W : Set S | Z ⊆ W ∧ IsOpen W ∧ IsFlat W ∧ IsArcConnected W}
  have hZ_mem : Z ∈ P := ⟨Subset.rfl, hZ_open, hZ_flat, hZ_arc⟩
  obtain ⟨Y, _, hY_max⟩ := zorn_subset_nonempty P (fun c hcP hc_chain hc_ne => by
    obtain ⟨W₀, hW₀⟩ := hc_ne
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_, ?_⟩, fun W hW => subset_sUnion_of_mem hW⟩
    · exact (hcP hW₀).1.trans (subset_sUnion_of_mem hW₀)
    · exact isOpen_sUnion fun W hW => (hcP hW).2.1
    · intro φ hφ
      have : Nonempty c := ⟨⟨W₀, hW₀⟩⟩
      have hdU : Directed (· ⊆ ·) (fun i : c => i.1) := by
        intro i j
        rcases hc_chain.total i.2 j.2 with hij | hji
        · exact ⟨j, hij, Subset.rfl⟩
        · exact ⟨i, Subset.rfl, hji⟩
      have hcov : range φ ⊆ ⋃ i : c, i.1 := by
        rwa [← sUnion_eq_iUnion]
      obtain ⟨⟨W, hW⟩, hφW⟩ := (isCompact_range φ.continuous).elim_directed_cover
        (fun i : c => i.1) (fun i => (hcP i.2).2.1) hcov hdU
      exact (hcP hW).2.2.1 φ hφW
    · intro a ha b hb hne
      obtain ⟨W₁, hW₁, ha₁⟩ := mem_sUnion.mp ha
      obtain ⟨W₂, hW₂, hb₂⟩ := mem_sUnion.mp hb
      rcases hc_chain.total hW₁ hW₂ with h12 | h21
      · obtain ⟨L, hLW₂, hL⟩ := (hcP hW₂).2.2.2 a (h12 ha₁) b hb₂ hne
        exact ⟨L, hLW₂.trans (subset_sUnion_of_mem hW₂), hL⟩
      · obtain ⟨L, hLW₁, hL⟩ := (hcP hW₁).2.2.2 a ha₁ b (h21 hb₂) hne
        exact ⟨L, hLW₁.trans (subset_sUnion_of_mem hW₁), hL⟩) Z hZ_mem
  exact ⟨Y, hY_max⟩
theorem isOpen_union_disc_of_discBd_subset (hS : IsSurface S) {Y Δ : Set S}
    (hY : IsOpen Y) (hΔ : IsClosedDisc Δ) (hbd : discBd Δ ⊆ Y) :
    IsOpen (Y ∪ Δ) := by
  obtain ⟨h, g, c⟩ := hΔ.exists_isChart
  obtain ⟨hunion, _⟩ := c.union_ball
  have hopen_ball : IsOpen (g '' ball 0 1) := c.isOpen_image_ball hS.2.2
  have heq : Y ∪ Δ = Y ∪ g '' ball 0 1 := by
    ext x
    rw [← hunion]
    constructor
    · rintro (hxY | hxball | hxbd)
      · exact Or.inl hxY
      · exact Or.inr hxball
      · exact Or.inl (hbd hxbd)
    · rintro (hxY | hxball)
      · exact Or.inl hxY
      · exact Or.inr (Or.inl hxball)
  rw [heq]
  exact hY.union hopen_ball
theorem isArcConnected_union_closedDisc (hS : IsSurface S) {Y Δ : Set S}
    (hY : IsArcConnected Y) (hΔ : IsClosedDisc Δ) (hbd : discBd Δ ⊆ Y) :
    IsArcConnected (Y ∪ Δ) := by
  have : T2Space S := hS.2.1
  obtain ⟨φ⟩ := hΔ.isOArc_discBd
  let x₀ : S := (φ 1).1
  have hx₀_bd : x₀ ∈ discBd Δ := (φ 1).2
  have hx₀_Y : x₀ ∈ Y := hbd hx₀_bd
  have hx₀_Δ : x₀ ∈ Δ := GraphMinor.Surface.discBd_subset Δ hx₀_bd
  have hY_pc : IsPathConnected Y := (isArcConnected_iff_isPathConnected ⟨x₀, hx₀_Y⟩).mp hY
  have hΔ_pc : IsPathConnected Δ := hΔ.isPathConnected
  exact IsPathConnected.isArcConnected (hY_pc.union hΔ_pc ⟨x₀, hx₀_Y, hx₀_Δ⟩)
theorem isNullHomotopicOArc_of_isFlat {Y F : Set S} (hY : IsFlat Y) (hFY : F ⊆ Y)
    (hF : IsOArc F) : IsNullHomotopicOArc F := by
  obtain ⟨φ⟩ := hF
  refine ⟨φ, hY ⟨fun x => (φ x).1, continuous_subtype_val.comp φ.continuous⟩ ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hFY (φ x).2
theorem theorem_11_8_proof
    (hS : IsSurface S) {Z : Set S}
    (hZ_open : IsOpen Z) (hZ_flat : IsFlat Z) (hZ_arc : IsArcConnected Z) :
    ∃ Y : Set S, Z ⊆ Y ∧ IsOpen Y ∧ IsSimplyConnectedSubset Y := by
  have : T2Space S := hS.2.1
  obtain ⟨Y, ⟨hZY, hY_open, hY_flat, hY_arc⟩, hY_max⟩ :=
    exists_maximal_open_flat_arcConnected hZ_open hZ_flat hZ_arc
  refine ⟨Y, hZY, hY_open, hY_arc, fun F hF hFY => ?_⟩
  have hF_null_S : IsNullHomotopicOArc F := isNullHomotopicOArc_of_isFlat hY_flat hFY hF
  obtain ⟨Δ, hΔ, hΔ_bd⟩ := nullHomotopicOArc_bounds_disc hS hF hF_null_S
  have hbd_sub : discBd Δ ⊆ Y := hΔ_bd.symm ▸ hFY
  have hY_inter_bd : Y ∩ discBd Δ = F := by
    rw [inter_eq_self_of_subset_right hbd_sub, hΔ_bd]
  have hY_bd_arc : IsArcConnected (Y ∩ discBd Δ) := by
    rw [hY_inter_bd]
    exact IsOArc.isArcConnected hF
  have hYU_open : IsOpen (Y ∪ Δ) := isOpen_union_disc_of_discBd_subset hS hY_open hΔ hbd_sub
  have hYU_arc : IsArcConnected (Y ∪ Δ) := isArcConnected_union_closedDisc hS hY_arc hΔ hbd_sub
  have hYU_eq : Y ∪ (Δ \ discBd Δ) = Y ∪ Δ := by
    ext x
    constructor
    · exact Or.imp_right fun h => h.1
    · rintro (hx | hx)
      · exact Or.inl hx
      · by_cases hxb : x ∈ discBd Δ
        · exact Or.inl (hbd_sub hxb)
        · exact Or.inr ⟨hx, hxb⟩
  have hYU_flat : IsFlat (Y ∪ Δ) := by
    rw [← hYU_eq]
    exact (theorem_11_3_proof hS hΔ hY_bd_arc).2 hY_flat
  have hΔ_sub : Δ ⊆ Y :=
    subset_union_right.trans
      (hY_max ⟨hZY.trans subset_union_left, hYU_open, hYU_flat, hYU_arc⟩ subset_union_left)
  exact ⟨Δ, hΔ, hΔ_bd, hΔ_sub⟩
theorem theorem_11_9_proof
    (hS : IsSurface S) [ConnectedSpace S] {Z : Set S}
    (hZ_flat : IsFlat Z) (hZ_lac : IsLocallyArcConnected Z)
    (hZ_cl_or_arc : IsClosed Z ∨ IsArcConnected Z) :
    ∃ Y : Set S, Z ⊆ Y ∧ IsOpen Y ∧ IsSimplyConnectedSubset Y ∧ Y.Nonempty := by
  have : T2Space S := hS.2.1
  have h1 : ∃ Z₁ : Set S, Z ⊆ Z₁ ∧ IsFlat Z₁ ∧ IsLocallyArcConnected Z₁ ∧
      IsArcConnected Z₁ ∧ Z₁.Nonempty := by
    rcases Z.eq_empty_or_nonempty with rfl | hZ_ne
    · obtain ⟨x₀⟩ := ( inferInstance : Nonempty S )
      exact ⟨{x₀}, empty_subset _, isFlat_singleton x₀,
        (isSolid_singleton x₀).1, isArcConnected_singleton x₀, singleton_nonempty x₀⟩
    · rcases hZ_cl_or_arc with hZ_cl | hZ_arc
      · obtain ⟨Z₁, hZZ₁, hZ₁_solid, hZ₁_flat, hZ₁_arc⟩ :=
          theorem_11_7_proof hS ⟨hZ_lac, hZ_cl⟩ hZ_flat
        exact ⟨Z₁, hZZ₁, hZ₁_flat, hZ₁_solid.1, hZ₁_arc, hZ_ne.mono hZZ₁⟩
      · exact ⟨Z, Subset.rfl, hZ_flat, hZ_lac, hZ_arc, hZ_ne⟩
  obtain ⟨Z₁, hZZ₁, hZ₁_flat, hZ₁_lac, hZ₁_arc, hZ₁_ne⟩ := h1
  obtain ⟨Z₂, hZ₁Z₂, hZ₂_open, hZ₂_flat, _, hZ₂_arc_imp⟩ :=
    theorem_11_5_proof hS hZ₁_flat hZ₁_lac
  have hZ₂_arc : IsArcConnected Z₂ := hZ₂_arc_imp hZ₁_arc
  obtain ⟨Y, hZ₂Y, hY_open, hY_sc⟩ :=
    theorem_11_8_proof hS hZ₂_open hZ₂_flat hZ₂_arc
  exact ⟨Y, hZZ₁.trans (hZ₁Z₂.trans hZ₂Y), hY_open, hY_sc, hZ₁_ne.mono (hZ₁Z₂.trans hZ₂Y)⟩
end GraphMinor.GM07
end
section
namespace GraphMinor.GM07
open Set Function Topology unitInterval GraphMinor.Surface GraphMinor.GM11

variable {S : Type} [TopologicalSpace S]
theorem isPlanar_of_solid_flat_bd_ne_empty
    (hS : IsSurface S) (hbd : bd S ≠ ∅) [ConnectedSpace S] {X : Set S}
    (hX_solid : IsSolid X) (hX_flat : IsFlat X) :
    IsPlanar X := by
  obtain ⟨Y, hXY, hY_open, hY_sc, _⟩ :=
    theorem_11_9_proof hS hX_flat hX_solid.1 (Or.inl hX_solid.2)
  have : T2Space S := hS.2.1
  refine solidFlat_boundarySurface_planar_core hS hbd hX_solid.2 hXY hY_open
    (IsArcConnected.isPreconnected hY_sc.1) fun F hFY hF => ?_
  obtain ⟨Δ, hΔ, hΔ_bd, hΔY⟩ := hY_sc.2 F hF hFY
  exact ⟨Δ, hΔY, hΔ, hΔ_bd⟩
end GraphMinor.GM07
end
section
namespace GraphMinor.GM06
open Set Function Topology Metric Graph GraphMinor.Surface GraphMinor.GM11

theorem disjoint_edges_of_ne {S : Type} [TopologicalSpace S]
    (G : Drawing S) {e₁ e₂ : Set S} (he₁ : e₁ ∈ G.E) (he₂ : e₂ ∈ G.E) (hne : e₁ ≠ e₂) :
    Disjoint e₁ e₂ := by
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hnon
  have hnon_empty : (e₁ ∩ e₂).Nonempty := nonempty_iff_ne_empty.mpr hnon
  have hpc : IsPathConnected (e₁ ∪ e₂) := he₁.2.2.1.union he₂.2.2.1 hnon_empty
  have hsub : e₁ ∪ e₂ ⊆ G.U \ G.V := union_subset he₁.2.1 he₂.2.1
  have heq₁ : e₁ ∪ e₂ = e₁ := he₁.2.2.2 (e₁ ∪ e₂) hsub hpc subset_union_left
  have heq₂ : e₁ ∪ e₂ = e₂ := he₂.2.2.2 (e₁ ∪ e₂) hsub hpc subset_union_right
  exact hne (heq₁.symm.trans heq₂)
end GraphMinor.GM06
end
section
namespace GraphMinor.GM07
open Set Topology Metric GraphMinor.Surface GraphMinor.GM11 unitInterval
variable {S : Type} [TopologicalSpace S]
theorem exists_stripChart_of_arc (hS : IsClosedSurface S) {a : I → S} (ha : IsArcMap a) :
    ∃ (O : Set ℂ) (K : ℂ → S) (θ : I → ℝ), StripChart O K ∧ Continuous θ ∧ StrictMono θ ∧
      ∀ t, (θ t : ℂ) ∈ O ∧ K (θ t) = a t := by
  have hman : ∀ x : S, IsManifoldPoint x := fun x => (hS.2.2 x).isManifoldPoint
  have : T2Space S := hS.2.1
  obtain ⟨D₀, hD₀, hs⟩ := exists_disc_of_arc hS ha
  obtain ⟨h, g, cc⟩ := hD₀.exists_isChart
  have hbc : BallChart 1 (g '' ball 0 1) h g := by
    refine ⟨cc.isOpen_image_ball hman, cc.hc.mono ?_, cc.gc.mono ball_subset_closedBall, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact cc.gm (ball_subset_closedBall hz)
    · rintro _ ⟨z, hz, rfl⟩
      rwa [cc.hg (ball_subset_closedBall hz)]
    · exact fun z hz => ⟨z, hz, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      rw [cc.hg (ball_subset_closedBall hz)]
    · exact fun z hz => cc.hg (ball_subset_closedBall hz)
  have hU : range a ⊆ g '' ball 0 1 := by
    rw [← cc.discInt_eq]
    exact hs
  exact exists_stripChart hman hbc ha hU
noncomputable def toC (x : ClosedUnitDisc) : ℂ := planeOf.symm x.1
theorem continuous_toC : Continuous toC :=
  planeOf.symm.continuous.comp continuous_subtype_val
theorem norm_toC (x : ClosedUnitDisc) : ‖toC x‖ ≤ 1 := by
  rw [toC, LinearIsometryEquiv.norm_map]
  exact mem_closedBall_zero_iff.mp x.2
theorem toC_injective : Function.Injective toC := fun x y h =>
  Subtype.ext (planeOf.symm.injective h)
theorem toC_discScale (c : I) (x : ClosedUnitDisc) : toC (discScale c x) = (c.1 : ℂ) * toC x := by
  simp [toC, discScale, map_smul]
theorem toC_centre : toC polarCentre = 0 := by simp [toC, polarCentre]
theorem exists_toC_eq {z : ℂ} (hz : ‖z‖ ≤ 1) : ∃ x, toC x = z :=
  ⟨⟨planeOf z, by simpa [ClosedUnitDisc] using hz⟩, by simp [toC]⟩
theorem exists_polar_of_chart (Γ : Drawing S) [T2Space S] {O : Set ℂ} {K : ℂ → S} (hK : StripChart O K) {x₀ : ℝ} {ε : ℝ}
    (hε : 0 < ε) (hO : closedBall (x₀ : ℂ) ε ⊆ O) {a : Set S} (ha : a ∈ Γ.A)
    (hleft : ∀ s : ℝ, -ε ≤ s → s < 0 → K ((x₀ + s : ℝ) : ℂ) ∈ a)
    (hoff : ∀ z ∈ closedBall (x₀ : ℂ) ε, ¬ (z.im = 0 ∧ z.re ≤ x₀) → K z ∉ Γ.U) : ∃ Φ, IsPolar Γ (K x₀) Φ := by
  have hεc : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  let f : ClosedUnitDisc → ℂ := fun x => (x₀ : ℂ) + ε * toC x
  have hf : Continuous f := by
    have := continuous_toC
    fun_prop
  have hfm : ∀ x, f x ∈ closedBall (x₀ : ℂ) ε := fun x => by
    rw [mem_closedBall, dist_eq_norm]
    simp only [f, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
    nlinarith [norm_toC x]
  have hfi : Function.Injective f := fun x y h =>
    toC_injective (mul_left_cancel₀ hεc (add_left_cancel h))
  have hΦc : Continuous fun x => K (f x) := hK.hc.comp_continuous hf fun x => hO (hfm x)
  refine ⟨⟨fun x => K (f x), hΦc⟩, fun x y h => hfi (hK.hi (hO (hfm x)) (hO (hfm y)) h), ?_, ?_, ?_⟩
  · simp [f, toC_centre]
  · have hsub : K '' ball (x₀ : ℂ) ε ⊆ range fun x => K (f x) := by
      rintro _ ⟨z, hz, rfl⟩
      have h1 : ‖(z - x₀) / ε‖ ≤ 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε, div_le_one hε]
        rw [← dist_eq_norm]
        exact (mem_ball.mp hz).le
      obtain ⟨x, hx⟩ := exists_toC_eq h1
      refine ⟨x, ?_⟩
      simp only [f, hx]
      congr 1
      field_simp
      ring
    exact interior_maximal hsub (hK.ho _ isOpen_ball (ball_subset_closedBall.trans hO)) ⟨x₀, mem_ball_self hε, rfl⟩
  · intro x hx c hc
    have hne : toC x ≠ 0 := fun h => hx (toC_injective (h.trans toC_centre.symm))
    have hsc : f (discScale c x) = (x₀ : ℂ) + ε * ((c.1 : ℂ) * toC x) := by simp only [f, toC_discScale]
    show ∃ a ∈ Γ.A, K (f x) ∈ a ∧ K (f (discScale c x)) ∈ a
    by_cases hl : (toC x).im = 0 ∧ (toC x).re < 0
    · 
      have hre : toC x = (((toC x).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hl.1])
      have hn : -1 ≤ (toC x).re := by
        have := (Complex.abs_re_le_norm (toC x)).trans (norm_toC x)
        exact (abs_le.mp this).1
      have hc1 := c.2.2
      have hc0 : (0 : ℝ) < c.1 := hc
      have h1 : f x = ((x₀ + ε * (toC x).re : ℝ) : ℂ) := by
        simp only [f]
        rw [hre]
        push_cast
        simp
      have h2 : f (discScale c x) = ((x₀ + ε * (c.1 * (toC x).re) : ℝ) : ℂ) := by
        rw [hsc, hre]
        push_cast
        simp
      have hcr : (toC x).re ≤ c.1 * (toC x).re := by nlinarith [hl.2]
      have hcn : c.1 * (toC x).re < 0 := mul_neg_of_pos_of_neg hc0 hl.2
      have hn1 : -ε ≤ ε * (toC x).re := by nlinarith
      refine ⟨a, ha, ?_, ?_⟩
      · rw [h1]
        exact hleft _ hn1 (mul_neg_of_pos_of_neg hε hl.2)
      · rw [h2]
        exact hleft _ (by nlinarith) (mul_neg_of_pos_of_neg hε hcn)
    · 
      let seg : ℝ → ℂ := fun u => (x₀ : ℂ) + ε * ((u : ℂ) * toC x)
      have hsc' : Continuous seg := by fun_prop
      have hc0 : (0 : ℝ) < c.1 := hc
      have hsm : ∀ u ∈ Icc c.1 1, seg u ∈ closedBall (x₀ : ℂ) ε := fun u hu => by
        rw [mem_closedBall, dist_eq_norm]
        simp only [seg, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
        have hu0 : 0 ≤ u := hc0.le.trans hu.1
        rw [abs_of_nonneg hu0]
        have := norm_toC x
        have h4 : u * ‖toC x‖ ≤ 1 := by nlinarith [hu.2, norm_nonneg (toC x)]
        nlinarith
      have hsoff : ∀ u ∈ Icc c.1 1, K (seg u) ∉ Γ.U := fun u hu => by
        refine hoff _ (hsm u hu) fun hz => ?_
        have hu0 : 0 < u := hc0.trans_le hu.1
        have him : (seg u).im = ε * (u * (toC x).im) := by simp [seg]
        have hre : (seg u).re = x₀ + ε * (u * (toC x).re) := by simp [seg]
        have h1 : (toC x).im = 0 := by
          have := hz.1
          rw [him] at this
          have h2 := mul_ne_zero hε.ne' hu0.ne'
          by_contra h3
          exact mul_ne_zero h2 h3 (by rw [mul_assoc]; exact this)
        have h2 : (toC x).re ≤ 0 := by
          have := hz.2
          rw [hre] at this
          by_contra h3
          have := mul_pos hε (mul_pos hu0 (not_le.mp h3))
          linarith
        rcases h2.lt_or_eq with h3 | h3
        · exact hl ⟨h1, h3⟩
        · exact hne (Complex.ext (by simpa using h3) (by simpa using h1))
      have hcont : ContinuousOn (fun u => K (seg u)) (Icc c.1 1) :=
        hK.hc.comp hsc'.continuousOn fun u hu => hO (hsm u hu)
      have hpre : IsPreconnected ((fun u => K (seg u)) '' Icc c.1 1) := isPreconnected_Icc.image _ hcont
      have h1m : (1 : ℝ) ∈ Icc c.1 1 := ⟨c.2.2, le_rfl⟩
      have hcm : c.1 ∈ Icc c.1 1 := ⟨le_rfl, c.2.2⟩
      have e1 : K (seg 1) = K (f x) := by simp [seg, f]
      have e2 : K (seg c.1) = K (f (discScale c x)) := by rw [hsc]
      obtain ⟨r, hr, hxr⟩ := exists_region_of_notMem (Γ := Γ) (hsoff 1 h1m)
      have hsub := subset_region hr hpre
        (disjoint_left.mpr fun _ ⟨u, hu, e⟩ => e ▸ hsoff u hu) (mem_image_of_mem _ h1m) hxr
      refine ⟨r, Or.inr hr, ?_, ?_⟩
      · rw [← e1]
        exact hxr
      · rw [← e2]
        exact hsub (mem_image_of_mem _ hcm)
theorem exists_isPolar_of_few (hS : IsClosedSurface S) {Γ : Drawing S} {γ : Set S → I → S} (hγ : EdgePar Γ γ) {v : S}
    (hv : v ∈ Γ.V) (h2 : ¬ 2 ≤ Nat.card (halfEdges Γ γ v)) : ∃ Φ, IsPolar Γ v Φ := by
  classical
  have : T2Space S := hS.2.1
  have hfinH : Finite (halfEdges Γ γ v) := (finite_halfEdges Γ γ v).to_subtype
  have hss : Subsingleton (halfEdges Γ γ v) := Finite.card_le_one_iff_subsingleton.mp (by omega)
  rcases isEmpty_or_nonempty (halfEdges Γ γ v) with h0 | ⟨⟨k⟩⟩
  · 
    have hno : ∀ g ∈ Γ.E, v ∉ closure g := by
      intro g hg hzg
      obtain ⟨b, hb⟩ := exists_end_eq hγ hg hv hzg
      exact h0.false ⟨(g, b), hg, hb⟩
    let P : Set S := (Γ.V \ {v}) ∪ ⋃ g ∈ Γ.E, closure g
    have hP : IsClosed P := (Γ.finite_V.subset sdiff_subset).isClosed.union
      (Γ.finite_edges.isClosed_biUnion fun _ _ => isClosed_closure)
    have hvP : v ∉ P := by
      rintro (h | h)
      · exact h.2 rfl
      · obtain ⟨g, hg, hzg⟩ := mem_iUnion₂.mp h
        exact hno g hg hzg
    have hUP : Γ.U ⊆ P ∪ {v} := by
      intro x hx
      rw [Γ.U_eq] at hx
      rcases hx with h | h
      · by_cases hxv : x = v
        · exact Or.inr hxv
        · exact Or.inl (Or.inl ⟨h, hxv⟩)
      · exact Or.inl (Or.inr h)
    obtain ⟨U, h, g, c, hUsub, hy⟩ := (hS.2.2 v).exists_ballChart hP.isOpen_compl hvP (R := 2) (by norm_num)
    have hK : StripChart (ball 0 2) g := ⟨isOpen_ball, c.gc, fun x hx y hy e => by
      rw [← c.hg hx, ← c.hg hy, e], fun W hW hsub => c.isOpen_image hW hsub⟩
    have hsub : closedBall ((0 : ℝ) : ℂ) 1 ⊆ ball 0 2 := by
      simpa using closedBall_subset_ball (x := (0 : ℂ)) (by norm_num : (1 : ℝ) < 2)
    have hoff : ∀ z ∈ closedBall ((0 : ℝ) : ℂ) 1, z ≠ 0 → g z ∉ Γ.U := fun z hz hz0 hU => by
      rcases hUP hU with h1 | h1
      · exact hUsub (c.gm (hsub hz)) h1
      · have h3 : g z = g 0 := h1.trans hy.symm
        exact hz0 (hK.hi (hsub hz) (by simp) h3)
    have hmem : ∀ s : ℝ, -1 ≤ s → s < 0 → ((((0 : ℝ) + s : ℝ) : ℂ)) ∈ closedBall ((0 : ℝ) : ℂ) 1 ∧
        ((((0 : ℝ) + s : ℝ) : ℂ)) ≠ 0 := fun s h1 h3 => by
      refine ⟨?_, ?_⟩
      · simp [abs_le]
        constructor <;> linarith
      · simpa using h3.ne
    have hcont : ContinuousOn (fun s : ℝ => g (((0 : ℝ) + s : ℝ) : ℂ)) (Ico (-1) 0) :=
      hK.hc.comp (by fun_prop) fun s hs => hsub (hmem s hs.1 hs.2).1
    have hpre : IsPreconnected ((fun s : ℝ => g (((0 : ℝ) + s : ℝ) : ℂ)) '' Ico (-1) 0) :=
      isPreconnected_Ico.image _ hcont
    have hm1 : (-1 : ℝ) ∈ Ico (-1 : ℝ) 0 := ⟨le_rfl, by norm_num⟩
    obtain ⟨r, hr, hxr⟩ := exists_region_of_notMem (Γ := Γ) (hoff _ (hmem (-1) le_rfl (by norm_num)).1 (hmem (-1) le_rfl (by norm_num)).2)
    have hsr := subset_region hr hpre (disjoint_left.mpr fun _ ⟨s, hs, e⟩ =>
      e ▸ hoff _ (hmem s hs.1 hs.2).1 (hmem s hs.1 hs.2).2) (mem_image_of_mem _ hm1) hxr
    obtain ⟨Φ, hΦ⟩ := exists_polar_of_chart Γ hK one_pos hsub (a := r) (Or.inr hr)
      (fun s h1 h3 => hsr (mem_image_of_mem _ ⟨h1, h3⟩)) (fun z hz hn => hoff z hz fun e => hn (by simp [e]))
    refine ⟨Φ, ?_⟩
    have e : g ((0 : ℝ) : ℂ) = v := by simpa using hy
    rwa [e] at hΦ
  · 
    obtain ⟨⟨e, b⟩, he, hb⟩ := k
    have hbe : e ∈ Γ.E := he
    have hother : γ e (endOf (!b)) ≠ v := fun h => by
      have := congrArg (fun k : halfEdges Γ γ v => k.1.2) (hss.elim ⟨(e, !b), hbe, h⟩ ⟨(e, b), hbe, hb⟩)
      cases b <;> simp at this
    let P : Set S := (Γ.V \ {v}) ∪ ⋃ g ∈ Γ.E \ {e}, closure g
    have hP : IsClosed P := (Γ.finite_V.subset sdiff_subset).isClosed.union
      ((Γ.finite_edges.subset sdiff_subset).isClosed_biUnion fun _ _ => isClosed_closure)
    have hvP : v ∉ P := by
      rintro (h | h)
      · exact h.2 rfl
      · obtain ⟨g, hg, hzg⟩ := mem_iUnion₂.mp h
        obtain ⟨b', hb'⟩ := exists_end_eq hγ hg.1 hv hzg
        have := congrArg (fun k : halfEdges Γ γ v => k.1.1) (hss.elim ⟨(g, b'), hg.1, hb'⟩ ⟨(e, b), hbe, hb⟩)
        exact hg.2 this
    let f : I → I := fun t => if b then t else σ t
    have hfc : Continuous f := by
      cases b
      · have e1 : f = σ := by funext t; simp [f]
        rw [e1]
        exact continuous_symm
      · have e1 : f = id := by funext t; simp [f]
        rw [e1]
        exact continuous_id
    have hfi : Function.Injective f := by
      cases b
      · have e1 : f = σ := by funext t; simp [f]
        rw [e1]
        exact symm_bijective.injective
      · have e1 : f = id := by funext t; simp [f]
        rw [e1]
        exact Function.injective_id
    have hf1 : f 1 = endOf b := by cases b <;> simp [f, endOf]
    have hf0 : f 0 = endOf (!b) := by cases b <;> simp [f, endOf]
    have hfI : ∀ t ∈ Ioo (0 : I) 1, f t ∈ Ioo (0 : I) 1 := fun t ht => by
      cases b
      · have e1 : f t = σ t := by simp [f]
        rw [e1]
        have h1 : (t : ℝ) < 1 := ht.2
        have h0 : (0 : ℝ) < t := ht.1
        exact ⟨Subtype.coe_lt_coe.mp (show (0 : ℝ) < 1 - t by linarith), Subtype.coe_lt_coe.mp (show (1 : ℝ) - t < 1 by linarith)⟩
      · simpa [f] using ht
    let a : I → S := fun t => γ e (f t)
    have hac : Continuous a := (hγ.cont e hbe).comp hfc
    have ha1 : a 1 = v := by simp only [a, hf1, hb]
    have ha0 : a 0 ≠ v := by simp only [a, hf0]; exact hother
    have hmid : ∀ t ∈ Ioo (0 : I) 1, a t ∈ e := fun t ht => by
      have := mem_image_of_mem (γ e) (hfI t ht)
      rwa [hγ.image e hbe] at this
    have hendV : ∀ t : I, t = 0 ∨ t = 1 → a t ∈ Γ.V := by
      rintro t (rfl | rfl)
      · simp only [a, hf0]
        cases !b
        · exact hγ.zero e hbe
        · exact hγ.one e hbe
      · rw [ha1]
        exact hv
    have hcases : ∀ t : I, t = 0 ∨ t = 1 ∨ t ∈ Ioo (0 : I) 1 := fun t => by
      by_cases h0 : t = 0
      · exact .inl h0
      by_cases h1 : t = 1
      · exact .inr (.inl h1)
      · exact .inr (.inr ⟨unitInterval.pos_iff_ne_zero.mpr h0, unitInterval.lt_one_iff_ne_one.mpr h1⟩)
    have hnotV : ∀ t ∈ Ioo (0 : I) 1, a t ∉ Γ.V := fun t ht => (he.2.1 (hmid t ht)).2
    have hai : IsArcMap a := by
      refine ⟨hac, fun s t hst => ?_⟩
      rcases hcases s with rfl | rfl | hs <;> rcases hcases t with rfl | rfl | ht
      · rfl
      · rw [ha1] at hst
        exact (ha0 hst).elim
      · exact (hnotV t ht (hst ▸ hendV 0 (.inl rfl))).elim
      · rw [ha1] at hst
        exact (ha0 hst.symm).elim
      · rfl
      · exact (hnotV t ht (hst ▸ hendV 1 (.inr rfl))).elim
      · exact (hnotV s hs (hst.symm ▸ hendV 0 (.inl rfl))).elim
      · exact (hnotV s hs (hst.symm ▸ hendV 1 (.inr rfl))).elim
      · exact hfi ((hγ.inj e hbe) (hfI s hs) (hfI t ht) hst)
    have hUP : Γ.U ⊆ P ∪ range a := by
      have hcl : closure e ⊆ range a := by
        refine closure_minimal (fun x hx => ?_) (isCompact_range hac).isClosed
        rw [← hγ.image e hbe] at hx
        obtain ⟨t, ht, rfl⟩ := hx
        have hft : f (f t) = t := by
          cases b <;> simp [f]
        exact ⟨f t, by simp only [a, hft]⟩
      intro x hx
      rw [Γ.U_eq] at hx
      rcases hx with h | h
      · by_cases hxv : x = v
        · exact Or.inr ⟨1, ha1.trans hxv.symm⟩
        · exact Or.inl (Or.inl ⟨h, hxv⟩)
      · obtain ⟨g, hg, hxg⟩ := mem_iUnion₂.mp h
        by_cases hge : g = e
        · exact Or.inr (hcl (hge ▸ hxg))
        · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨g, ⟨hg, hge⟩, hxg⟩))
    obtain ⟨O, K, θ, hK, hθc, hθm, hθ⟩ := exists_stripChart_of_arc hS hai
    have hN : IsOpen (O ∩ K ⁻¹' Pᶜ) := hK.hc.isOpen_inter_preimage hK.isOpen hP.isOpen_compl
    have hx₀ : ((θ 1 : ℝ) : ℂ) ∈ O ∩ K ⁻¹' Pᶜ := ⟨(hθ 1).1, by
      show K _ ∉ P
      rw [(hθ 1).2, ha1]
      exact hvP⟩
    obtain ⟨ε₀, hε₀, hb₀⟩ := Metric.isOpen_iff.mp hN _ hx₀
    have hlt : θ 0 < θ 1 := hθm (by simp)
    set ε : ℝ := min (ε₀ / 2) ((θ 1 - θ 0) / 2) with hεd
    have hε : 0 < ε := lt_min (by linarith) (by linarith)
    have hε1 : ε ≤ ε₀ / 2 := min_le_left _ _
    have hε2 : ε ≤ (θ 1 - θ 0) / 2 := min_le_right _ _
    have hsub : closedBall ((θ 1 : ℝ) : ℂ) ε ⊆ O ∩ K ⁻¹' Pᶜ :=
      (closedBall_subset_ball (by linarith)).trans hb₀
    obtain ⟨Φ, hΦ⟩ := exists_polar_of_chart Γ hK hε (x₀ := θ 1) (fun z hz => (hsub hz).1) (a := e) (Or.inl (Or.inr hbe))
      (fun s h1 h3 => by
        obtain ⟨t, ht⟩ : θ 1 + s ∈ range θ :=
          mem_range_of_exists_le_of_exists_ge hθc ⟨0, by linarith⟩ ⟨1, by linarith⟩
        rw [← ht, (hθ t).2]
        refine hmid t ⟨?_, ?_⟩
        · exact hθm.lt_iff_lt.mp (by rw [ht]; linarith)
        · exact hθm.lt_iff_lt.mp (by rw [ht]; linarith))
      (fun z hz hn hU => by
        rcases hUP hU with h1 | ⟨t, ht⟩
        · exact (hsub hz).2 h1
        · rw [← (hθ t).2] at ht
          have hzt : z = (θ t : ℂ) := hK.hi (hsub hz).1 (hθ t).1 ht.symm
          refine hn ⟨by simp [hzt], ?_⟩
          rw [hzt, Complex.ofReal_re]
          exact hθm.monotone (le_one t))
    refine ⟨Φ, ?_⟩
    rwa [(hθ 1).2, ha1] at hΦ
theorem exists_isPolar_of_vertex (hS : IsClosedSurface S) (Γ : Drawing S) {v : S} (hv : v ∈ Γ.V) :
    ∃ Φ, IsPolar Γ v Φ := by
  have : T2Space S := hS.2.1
  have hne : Nonempty S := ⟨v⟩
  obtain ⟨γ, hγ⟩ := exists_edgePar Γ
  by_cases h2 : 2 ≤ Nat.card (halfEdges Γ γ v)
  · exact exists_isPolar_of_sectors hS hγ hv h2
  · exact exists_isPolar_of_few hS hγ hv h2
structure IsStarDisc (Γ : Drawing S) (v : S) (R : Set S) : Prop where
  disc : IsClosedDisc R
  mem : v ∈ discInt R
  star : ∀ X, IsClosed X → IsGammaNice Γ X → ∀ y ∈ R ∩ X, ∃ C, IsPreconnected C ∧ C ⊆ X ∧ y ∈ C ∧ v ∈ C ∧
    C \ {y} ⊆ discInt R
theorem exists_starDisc (hS : IsClosedSurface S) (Γ : Drawing S) {v : S} (hv : v ∈ Γ.V) {W : Set S} (hW : IsOpen W)
    (hvW : v ∈ W) : ∃ R, IsStarDisc Γ v R ∧ R ⊆ W := by
  have : T2Space S := hS.2.1
  obtain ⟨Φ, hΦ⟩ := exists_isPolar_of_vertex hS Γ hv
  have hN : IsOpen (Φ ⁻¹' W) := hW.preimage Φ.continuous
  have h0 : polarCentre ∈ Φ ⁻¹' W := by
    show Φ _ ∈ W
    rw [hΦ.centre]
    exact hvW
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hN _ h0
  set r : ℝ := min (ε / 2) (1 / 2) with hrd
  have hr : 0 < r := lt_min (by linarith) (by norm_num)
  have hr1 : r ≤ 1 / 2 := min_le_right _ _
  have hr2 : r ≤ ε / 2 := min_le_left _ _
  let c : I := ⟨r, hr.le, by linarith⟩
  have hc0 : (c.1 : ℝ) ≠ 0 := hr.ne'
  let ψ : ClosedUnitDisc → S := fun x => Φ (discScale c x)
  have hψc : Continuous ψ := Φ.continuous.comp (continuous_discScale.comp (continuous_const.prodMk continuous_id))
  have hψi : Function.Injective ψ := fun x y h => by
    have h1 := hΦ.inj h
    have h2 := congrArg Subtype.val h1
    exact Subtype.ext (smul_right_injective _ hc0 h2)
  have hemb : IsEmbedding ψ := (hψc.isClosedEmbedding hψi).isEmbedding
  let e : ClosedUnitDisc ≃ₜ range ψ := hemb.toHomeomorph
  have hD : IsClosedDisc (range ψ) := ⟨e⟩
  have hbd : discBd (range ψ) = (fun x : ClosedUnitDisc => (e x).1) '' {x | ‖x.1‖ = 1} := by
    have h := disc_boundary (range ψ) e
    rw [h]
    have hu : ∀ x : ClosedUnitDisc, x.1 ∈ UnitCircle ↔ ‖x.1‖ = 1 := fun x => by simp [UnitCircle]
    ext z
    simp only [mem_image, mem_ofPred_eq, hu]
  have hint : ∀ x : ClosedUnitDisc, ‖x.1‖ < 1 → ψ x ∈ discInt (range ψ) := fun x hx => by
    refine ⟨⟨x, rfl⟩, ?_⟩
    rw [hbd]
    rintro ⟨y, hy, hxy⟩
    have : y = x := e.injective (Subtype.ext hxy)
    rw [this] at hy
    exact hx.ne hy
  have hnorm : ∀ (d : I) (x : ClosedUnitDisc), d < 1 → ‖(discScale d x).1‖ < 1 := fun d x hd => by
    have hx : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
    have hd0 := d.2.1
    have hd1 : (d.1 : ℝ) < 1 := hd
    simp only [discScale, norm_smul, Real.norm_eq_abs, abs_of_nonneg hd0]
    nlinarith [norm_nonneg x.1]
  have hmul : ∀ (d : I) (x : ClosedUnitDisc), discScale c (discScale d x) = discScale d (discScale c x) := fun d x =>
    Subtype.ext (smul_comm _ _ _)
  refine ⟨range ψ, ⟨hD, ?_, ?_⟩, ?_⟩
  · have e0 : ψ polarCentre = v := by
      have : discScale c polarCentre = polarCentre := Subtype.ext (by simp [discScale, polarCentre])
      simp only [ψ, this, hΦ.centre]
    rw [← e0]
    exact hint _ (by simp [polarCentre])
  · rintro X hXc hXn y ⟨⟨x, rfl⟩, hyX⟩
    let C : Set S := (fun d : I => ψ (discScale d x)) '' univ
    have hcont : Continuous fun d : I => ψ (discScale d x) :=
      hψc.comp (continuous_discScale.comp (continuous_id.prodMk continuous_const))
    refine ⟨C, isPreconnected_univ.image _ hcont.continuousOn, ?_, ⟨1, mem_univ _, ?_⟩, ⟨0, mem_univ _, ?_⟩, ?_⟩
    · rintro _ ⟨d, -, rfl⟩
      show Φ _ ∈ X
      rw [hmul]
      exact hΦ.star hXc hXn hyX d
    · simp only [discScale_one]
    · simp only [discScale_zero, ψ]
      have : discScale c polarCentre = polarCentre := Subtype.ext (by simp [discScale, polarCentre])
      rw [this, hΦ.centre]
    · rintro _ ⟨⟨d, -, rfl⟩, hne⟩
      refine hint _ (hnorm d x ?_)
      refine lt_of_le_of_ne (le_one d) fun hd => hne ?_
      simp only [hd, discScale_one, mem_singleton_iff]
  · rintro _ ⟨x, rfl⟩
    refine hb ?_
    rw [mem_ball, Subtype.dist_eq, dist_eq_norm]
    have hx : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
    have : ‖((discScale c x).1 - polarCentre.1)‖ = r * ‖x.1‖ := by
      simp [discScale, polarCentre, norm_smul, abs_of_pos hr, c]
    show ‖((discScale c x).1 - polarCentre.1)‖ < ε
    rw [this]
    nlinarith [norm_nonneg x.1]
theorem exists_lt_of_isOpen {O : Set I} (hO : IsOpen O) {t : I} (ht : t ∈ O) (h0 : 0 < t) : ∃ u, u < t ∧ u ∈ O := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hO t ht
  have h0' : (0 : ℝ) < t := h0
  set d : ℝ := min (ε / 2) t with hd
  have hd0 : 0 < d := lt_min (by linarith) h0'
  have hd1 : d ≤ ε / 2 := min_le_left _ _
  have hd2 : d ≤ t := min_le_right _ _
  refine ⟨⟨t - d, by linarith, by linarith [t.2.2]⟩, Subtype.coe_lt_coe.mp (by simpa using hd0), hb ?_⟩
  rw [mem_ball, Subtype.dist_eq, Real.dist_eq]
  simp only [sub_sub_cancel_left, abs_neg, abs_of_pos hd0]
  linarith
theorem split_at [T2Space S] {a : I → S} (ha : IsArcMap a) {t : I} (h0 : 0 < t) (h1 : t < 1) :
    IsLineWithEnds (a '' Iic t) (a 0) (a t) ∧ IsLineWithEnds (a '' Ici t) (a t) (a 1) := by
  have h0' : (0 : ℝ) < t := h0
  have h1' : (t : ℝ) < 1 := h1
  have a1 := isArcMap_pieceA ha le_rfl h0' h1'.le
  have a2 := isArcMap_pieceA ha h0'.le h1' le_rfl
  have e1 : extI a 0 = a 0 := extI_coe a 0
  have e2 : extI a 1 = a 1 := extI_coe a 1
  have e3 : extI a t = a t := extI_coe a t
  have r1 : range (pieceA a 0 t) = a '' Iic t := by
    rw [range_pieceA a le_rfl h0'.le h1'.le]
    ext y
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨⟨r, hr.1, hr.2.trans h1'.le⟩, hr.2, (extI_of_mem a ⟨hr.1, hr.2.trans h1'.le⟩).symm⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨r, ⟨r.2.1, hr⟩, extI_coe a r⟩
  have r2 : range (pieceA a t 1) = a '' Ici t := by
    rw [range_pieceA a h0'.le h1'.le le_rfl]
    ext y
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨⟨r, h0'.le.trans hr.1, hr.2⟩, hr.1, (extI_of_mem a ⟨h0'.le.trans hr.1, hr.2⟩).symm⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨r, ⟨hr, r.2.2⟩, extI_coe a r⟩
  constructor
  · have := a1.isLineWithEnds
    rwa [pieceA_zero, pieceA_one, e1, e3, r1] at this
  · have := a2.isLineWithEnds
    rwa [pieceA_zero, pieceA_one, e2, e3, r2] at this
theorem exists_ray_param (hS : IsClosedSurface S) {Γ : Drawing S} {R : Set S} {b : I → S} (h : IsStarDisc Γ (b 1) R) {X Y : Set S}
    (hb : IsArcMap b) (hw : b 0 ∉ R) (hXc : IsClosed X) (hXn : IsGammaNice Γ X) (hX : X = range b ∪ Y)
    (hY : IsClosed Y) (hLY : range b ∩ Y ⊆ {b 0, b 1}) :
    ∃ τ : I, 0 < τ ∧ τ < 1 ∧ (∀ t, b t ∈ R ↔ τ ≤ t) ∧ b τ ∈ discBd R ∧ ∀ t, τ < t → b t ∈ discInt R := by
  have ht2 : T2Space S := hS.2.1
  have hman : ∀ x : S, IsManifoldPoint x := fun x => (hS.2.2 x).isManifoldPoint
  have hint : IsOpen (discInt R) := h.disc.isOpen_discInt hman
  have hRc : IsClosed R := h.disc.isClosed
  let T : Set I := b ⁻¹' R
  have hTc : IsClosed T := hRc.preimage hb.1
  have h1T : (1 : I) ∈ T := h.mem.1
  have hne : T.Nonempty := ⟨1, h1T⟩
  have hτ : sInf T ∈ T := hTc.csInf_mem hne (OrderBot.bddBelow T)
  set τ : I := sInf T with hτd
  have h0T : (0 : I) ∉ T := hw
  have hτ0 : 0 < τ := unitInterval.pos_iff_ne_zero.mpr fun e => h0T (e ▸ hτ)
  have hafter : ∀ t ∈ T, ∀ u, t < u → b u ∈ discInt R := by
    intro t ht u htu
    by_cases hu1 : u = 1
    · rw [hu1]
      exact h.mem
    have hu1' : u < 1 := unitInterval.lt_one_iff_ne_one.mpr hu1
    have ht0 : 0 < t := unitInterval.pos_iff_ne_zero.mpr fun e => h0T (e ▸ ht)
    have hyX : b t ∈ X := hX ▸ Or.inl ⟨t, rfl⟩
    obtain ⟨C, hC, hCX, hyC, hvC, hCint⟩ := h.star X hXc hXn (b t) ⟨ht, hyX⟩
    have hCR : C ⊆ R := fun z hz => by
      by_cases hzy : z = b t
      · rw [hzy]
        exact ht
      · exact (hCint ⟨hz, hzy⟩).1
    suffices hbu : b u ∈ C from hCint ⟨hbu, fun e => htu.ne (hb.2 e.symm)⟩
    by_contra hbu
    have c1 : IsClosed (b '' Iic u) := (isClosed_Iic.isCompact.image hb.1).isClosed
    have c2 : IsClosed (b '' Ici u ∪ Y) := (isClosed_Ici.isCompact.image hb.1).isClosed.union hY
    have hcov : C ⊆ b '' Iic u ∪ (b '' Ici u ∪ Y) := fun z hz => by
      have hzX := hCX hz
      rw [hX] at hzX
      rcases hzX with ⟨r, rfl⟩ | hzY
      · rcases le_total r u with hr | hr
        · exact .inl ⟨r, hr, rfl⟩
        · exact .inr (.inl ⟨r, hr, rfl⟩)
      · exact .inr (.inr hzY)
    obtain ⟨z, hzC, hz1, hz2⟩ := isPreconnected_closed_iff.mp hC _ _ c1 c2 hcov ⟨_, hyC, ⟨t, htu.le, rfl⟩⟩
      ⟨_, hvC, .inl ⟨1, le_one u, rfl⟩⟩
    obtain ⟨r, hr, rfl⟩ := hz1
    rcases hz2 with ⟨r', hr', e⟩ | hzY
    · have e1 := hb.2 e
      rw [e1] at hr'
      have e2 : r = u := le_antisymm hr hr'
      rw [e2] at hzC
      exact hbu hzC
    · have hmem : b r ∈ ({b 0, b 1} : Set S) := hLY ⟨⟨r, rfl⟩, hzY⟩
      rcases hmem with e | e
      · have := hCR hzC
        rw [e] at this
        exact hw this
      · have e' : r = 1 := hb.2 e
        rw [e'] at hr
        exact absurd (lt_of_le_of_lt hr hu1') (lt_irrefl _)
  have hOo : IsOpen (b ⁻¹' discInt R) := hint.preimage hb.1
  have hτ1 : τ < 1 := by
    obtain ⟨u, hu, huO⟩ := exists_lt_of_isOpen hOo (t := 1) h.mem one_pos
    exact lt_of_le_of_lt (csInf_le (OrderBot.bddBelow T) (show b u ∈ R from huO.1)) hu
  have hT : ∀ t, b t ∈ R ↔ τ ≤ t := fun t => by
    constructor
    · exact fun ht => csInf_le (OrderBot.bddBelow T) ht
    · intro ht
      rcases ht.eq_or_lt with e | e
      · rw [← e]
        exact hτ
      · exact (hafter τ hτ t e).1
  have hp : b τ ∈ discBd R := by
    by_contra hn
    obtain ⟨u, hu, huO⟩ := exists_lt_of_isOpen hOo (t := τ) (show b τ ∈ discInt R from ⟨hτ, hn⟩) hτ0
    exact absurd ((hT u).mp huO.1) (not_le.mpr hu)
  exact ⟨τ, hτ0, hτ1, hT, hp, hafter τ hτ⟩
theorem exists_ray (hS : IsClosedSurface S) {Γ : Drawing S} {v : S} {R : Set S} (h : IsStarDisc Γ v R) {X Y L : Set S} {w : S}
    (hL : IsLineWithEnds L w v) (hw : w ∉ R) (hXc : IsClosed X) (hXn : IsGammaNice Γ X) (hX : X = L ∪ Y)
    (hY : IsClosed Y) (hLY : L ∩ Y ⊆ {w, v}) :
    ∃ p L₁ L₂, IsLineWithEnds L₁ w p ∧ IsLineWithEnds L₂ p v ∧ L₁ ∪ L₂ = L ∧ L₁ ∩ L₂ = {p} ∧ L₂ = L ∩ R ∧
      p ∈ discBd R ∧ L₂ \ {p} ⊆ discInt R ∧ p ≠ w ∧ p ≠ v := by
  have ht2 : T2Space S := hS.2.1
  obtain ⟨b, hb, rfl, rfl, rfl⟩ := hL.exists_arc
  obtain ⟨τ, hτ0, hτ1, hT, hp, hafter⟩ := exists_ray_param hS h hb hw hXc hXn hX hY hLY
  obtain ⟨l1, l2⟩ := split_at hb hτ0 hτ1
  refine ⟨b τ, _, _, l1, l2, ?_, ?_, ?_, hp, ?_, fun e => hτ0.ne (hb.2 e).symm, fun e => hτ1.ne (hb.2 e)⟩
  · ext y
    constructor
    · rintro (⟨r, -, rfl⟩ | ⟨r, -, rfl⟩) <;> exact ⟨r, rfl⟩
    · rintro ⟨r, rfl⟩
      rcases le_total r τ with hr | hr
      · exact .inl ⟨r, hr, rfl⟩
      · exact .inr ⟨r, hr, rfl⟩
  · ext y
    constructor
    · rintro ⟨⟨r, hr, rfl⟩, ⟨r', hr', e⟩⟩
      have e1 := hb.2 e
      rw [e1] at hr'
      have e2 : r = τ := le_antisymm hr hr'
      rw [e2]
      rfl
    · rintro rfl
      exact ⟨⟨τ, le_refl τ, rfl⟩, ⟨τ, le_refl τ, rfl⟩⟩
  · ext y
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨⟨r, rfl⟩, (hT r).mpr hr⟩
    · rintro ⟨⟨r, rfl⟩, hr⟩
      exact ⟨r, (hT r).mp hr, rfl⟩
  · rintro _ ⟨⟨r, hr, rfl⟩, hne⟩
    rcases (show τ ≤ r from hr).eq_or_lt with e | e
    · exact (hne (by rw [e]; rfl)).elim
    · exact hafter r e
theorem exists_chord (hS : IsClosedSurface S) {Γ : Drawing S} {v : S} {R : Set S} (h : IsStarDisc Γ v R) {F A₁ A₂ : Set S} {w : S}
    (h₁ : IsLineWithEnds A₁ w v) (h₂ : IsLineWithEnds A₂ w v) (hF : F = A₁ ∪ A₂) (hm : A₁ ∩ A₂ = {w, v}) (hw : w ∉ R)
    (hFc : IsClosed F) (hFn : IsGammaNice Γ F) :
    ∃ s t ρ₁ ρ₂ B₁ B₂, IsLineWithEnds ρ₁ s v ∧ IsLineWithEnds ρ₂ t v ∧ IsLineWithEnds B₁ w s ∧ IsLineWithEnds B₂ w t ∧
      B₁ ∪ ρ₁ = A₁ ∧ B₂ ∪ ρ₂ = A₂ ∧ IsLineWithEnds (ρ₁ ∪ ρ₂) s t ∧ s ≠ t ∧ ρ₁ ∪ ρ₂ = F ∩ R ∧
      (ρ₁ ∪ ρ₂) ∩ discBd R = {s, t} := by
  have ht2 : T2Space S := hS.2.1
  have hc₁ : IsClosed A₁ := h₁.isCompact.isClosed
  have hc₂ : IsClosed A₂ := h₂.isCompact.isClosed
  obtain ⟨s, B₁, ρ₁, l₁, r₁, u₁, m₁, e₁, hsb, hi₁, hsw, hsv⟩ :=
    exists_ray hS h h₁ hw hFc hFn hF hc₂ (by rw [hm])
  obtain ⟨t, B₂, ρ₂, l₂, r₂, u₂, m₂, e₂, htb, hi₂, htw, htv⟩ :=
    exists_ray hS h h₂ hw hFc hFn (by rw [hF, union_comm]) hc₁ (by rw [inter_comm, hm])
  have hρ : ρ₁ ∩ ρ₂ = {v} := by
    ext y
    constructor
    · rintro ⟨h3, h4⟩
      have h5 : y ∈ A₁ ∩ A₂ := ⟨(e₁ ▸ h3 : y ∈ A₁ ∩ R).1, (e₂ ▸ h4 : y ∈ A₂ ∩ R).1⟩
      rw [hm] at h5
      rcases h5 with e | e
      · exact (hw (by rw [← e]; exact (e₁ ▸ h3 : y ∈ A₁ ∩ R).2)).elim
      · exact e
    · rintro rfl
      exact ⟨r₁.right_mem, r₂.right_mem⟩
  have hst : s ≠ t := fun e => by
    have : s ∈ ρ₁ ∩ ρ₂ := ⟨r₁.left_mem, e ▸ r₂.left_mem⟩
    rw [hρ] at this
    exact hsv this
  refine ⟨s, t, ρ₁, ρ₂, B₁, B₂, r₁, r₂, l₁, l₂, u₁, u₂, IsLineWithEnds.union r₁ r₂.symm hρ, hst, ?_, ?_⟩
  · rw [e₁, e₂, hF, union_inter_distrib_right]
  · ext y
    constructor
    · rintro ⟨h3 | h3, h4⟩
      · by_cases e : y = s
        · exact .inl e
        · exact ((disjoint_left.mp (show Disjoint (discInt R) (discBd R) from disjoint_sdiff_left) (hi₁ ⟨h3, e⟩)) h4).elim
      · by_cases e : y = t
        · exact .inr e
        · exact ((disjoint_left.mp (show Disjoint (discInt R) (discBd R) from disjoint_sdiff_left) (hi₂ ⟨h3, e⟩)) h4).elim
    · rintro (rfl | rfl)
      · exact ⟨.inl r₁.left_mem, hsb⟩
      · exact ⟨.inr r₂.left_mem, htb⟩
theorem disc_split [T2Space S] {D F : Set S} {s t : S} (hD : IsClosedDisc D) (hFD : F ⊆ D) (hst : s ≠ t)
    (hF : IsLineWithEnds F s t) (hb : F ∩ discBd D = {s, t}) :
    ∃ Δ₁ Δ₂ A₁ A₂, IsLineWithEnds A₁ s t ∧ IsLineWithEnds A₂ s t ∧ A₁ ∪ A₂ = discBd D ∧ A₁ ∩ A₂ = {s, t} ∧
      IsClosedDisc Δ₁ ∧ IsClosedDisc Δ₂ ∧ Δ₁ ∪ Δ₂ = D ∧ Δ₁ ∩ Δ₂ = F ∧ discBd Δ₁ = A₁ ∪ F ∧ discBd Δ₂ = A₂ ∪ F ∧
      IsPreconnected (Δ₁ \ F) ∧ IsPreconnected (Δ₂ \ F) := by
  obtain ⟨c₁, c₂, Δ₁, Δ₂, hne, hc, d₁, d₂, hu, hi, b₁, b₂, hcc⟩ := disc_iArc D F s t hD hFD hst hF hb
  have hs : s ∈ discBd D := (hb ▸ (mem_insert s {t}) : s ∈ F ∩ discBd D).2
  have ht : t ∈ discBd D := (hb ▸ (Or.inr rfl : t ∈ ({s, t} : Set S)) : t ∈ F ∩ discBd D).2
  obtain ⟨a, b, hab, ha0, ha1, hr⟩ := hD.isOArc_discBd.exists_arcs hs ht hst
  have la : IsLineWithEnds (range a) s t := ha0 ▸ ha1 ▸ hab.arc_left.isLineWithEnds
  have lb : IsLineWithEnds (range b) s t := by
    have := hab.arc_right.isLineWithEnds
    rwa [hab.zero, hab.one, ha0, ha1] at this
  have hne' : ∀ {c : I → S}, IsArcMap c → c 0 = s → c 1 = t → (range c \ {s, t}).Nonempty := fun {c} hc h0 h1 =>
    ⟨c ⟨1 / 2, by norm_num, by norm_num⟩, ⟨_, rfl⟩, by
      rintro (e | e)
      · have := hc.2 (e.trans h0.symm)
        simpa using congrArg Subtype.val this
      · have := hc.2 (e.trans h1.symm)
        simpa using congrArg Subtype.val this⟩
  have hY : discBd D \ {s, t} = (range a \ {s, t}) ∪ (range b \ {s, t}) := by
    rw [← hr, union_diff_distrib]
  have hdis : Disjoint (range a \ {s, t}) (range b \ {s, t}) := disjoint_left.mpr fun y hy hy' => by
    obtain ⟨⟨r, rfl⟩, hn⟩ := hy
    obtain ⟨⟨r', e⟩, -⟩ := hy'
    rcases hab.meet r r' e.symm with ⟨h0, -⟩ | ⟨h1, -⟩
    · exact hn (.inl (by rw [h0, ha0]))
    · exact hn (.inr (by rw [h1, ha1]; rfl))
  have hPre : ∀ X ∈ componentsIn (D \ F), IsPreconnected X := fun X hX => by
    obtain ⟨x, -, rfl⟩ := hX
    exact isPreconnected_connectedComponentIn
  have hp₁ := hPre (Δ₁ \ F) (hcc ▸ Or.inl rfl)
  have hp₂ := hPre (Δ₂ \ F) (hcc ▸ Or.inr rfl)
  have hsF : s ∈ F := hF.left_mem
  have htF : t ∈ F := hF.right_mem
  have hadd : ∀ {L : Set S}, s ∈ L → t ∈ L → (L \ {s, t}) ∪ F = L ∪ F := fun {L} h1 h2 => by
    ext y
    constructor
    · rintro (⟨h3, -⟩ | h3)
      · exact .inl h3
      · exact .inr h3
    · rintro (h3 | h3)
      · by_cases hy : y ∈ ({s, t} : Set S)
        · rcases hy with rfl | rfl
          · exact .inr hsF
          · exact .inr htF
        · exact .inl ⟨h3, hy⟩
      · exact .inr h3
  have hmeet : range a ∩ range b = {s, t} := by
    ext y
    constructor
    · rintro ⟨⟨r, rfl⟩, ⟨r', e⟩⟩
      rcases hab.meet r r' e.symm with ⟨h0, -⟩ | ⟨h1, -⟩
      · exact .inl (by rw [h0, ha0])
      · exact .inr (by rw [h1, ha1]; rfl)
    · rintro (rfl | rfl)
      · exact ⟨la.left_mem, lb.left_mem⟩
      · exact ⟨la.right_mem, lb.right_mem⟩
  rcases comps_two hne hc hY hdis la.isPreconnected_diff lb.isPreconnected_diff (hne' hab.arc_left ha0 ha1)
    (hne' hab.arc_right (hab.zero.trans ha0) (hab.one.trans ha1)) with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · refine ⟨Δ₁, Δ₂, range a, range b, la, lb, hr, hmeet, d₁, d₂, hu, hi, ?_, ?_, hp₁, hp₂⟩
    · rw [b₁, e1, hadd la.left_mem la.right_mem]
    · rw [b₂, e2, hadd lb.left_mem lb.right_mem]
  · refine ⟨Δ₁, Δ₂, range b, range a, lb, la, by rw [union_comm, hr], by rw [inter_comm, hmeet], d₁, d₂, hu, hi, ?_, ?_, hp₁, hp₂⟩
    · rw [b₁, e1, hadd lb.left_mem lb.right_mem]
    · rw [b₂, e2, hadd la.left_mem la.right_mem]
theorem inside_or_outside {X B : Set S} (hX : IsPreconnected X) (hB : IsClosed B) (hf : Disjoint X (frontier B)) :
    X ⊆ interior B ∨ X ⊆ Bᶜ := by
  have hcov : X ⊆ interior B ∪ Bᶜ := fun x hx => by
    by_cases h1 : x ∈ B
    · refine .inl ?_
      by_contra h2
      exact disjoint_left.mp hf hx ⟨hB.closure_eq.symm ▸ h1, h2⟩
    · exact .inr h1
  have hdj : Disjoint (interior B) Bᶜ := disjoint_left.mpr fun x h1 h2 => h2 (interior_subset h1)
  exact hX.subset_or_subset isOpen_interior hB.isOpen_compl hdj hcov
theorem side_of_frontier (hS : IsClosedSurface S) {D F Δ₁ Δ₂ B : Set S} {p : S} (hD : IsClosedDisc D)
    (hu : Δ₁ ∪ Δ₂ = D) (hi : Δ₁ ∩ Δ₂ = F) (hp₁ : IsPreconnected (Δ₁ \ F)) (hp₂ : IsPreconnected (Δ₂ \ F))
    (hB : IsClosed B) (hf : frontier B ∩ D = F) (hpF : p ∈ F) (hpi : p ∈ discInt D) (hin : p ∈ closure (interior B))
    (hout : p ∈ closure Bᶜ) : (Δ₁ ⊆ B ∧ Disjoint (Δ₂ \ F) B) ∨ (Δ₂ ⊆ B ∧ Disjoint (Δ₁ \ F) B) := by
  have hman : ∀ x : S, IsManifoldPoint x := fun x => (hS.2.2 x).isManifoldPoint
  have hint : IsOpen (discInt D) := hD.isOpen_discInt hman
  have hFf : F ⊆ frontier B := fun x hx => (hf ▸ hx : x ∈ frontier B ∩ D).1
  have hFB : F ⊆ B := hFf.trans hB.frontier_subset
  have hoff : ∀ {X}, X ⊆ D \ F → Disjoint X (frontier B) := fun {X} hX => disjoint_left.mpr fun x hx hxf =>
    (hX hx).2 (hf ▸ ⟨hxf, (hX hx).1⟩)
  have h1 : Δ₁ \ F ⊆ D \ F := fun x hx => ⟨hu ▸ Or.inl hx.1, hx.2⟩
  have h2 : Δ₂ \ F ⊆ D \ F := fun x hx => ⟨hu ▸ Or.inr hx.1, hx.2⟩
  obtain ⟨z, hzD, hzB⟩ := mem_closure_iff.mp hin _ hint hpi
  obtain ⟨z', hz'D, hz'B⟩ := mem_closure_iff.mp hout _ hint hpi
  have hzF : z ∉ F := fun h => (hFf h).2 hzB
  have hz'F : z' ∉ F := fun h => hz'B (hFB h)
  have hclose : ∀ {Δ : Set S}, Δ \ F ⊆ interior B → Δ ⊆ B := fun {Δ} h x hx => by
    by_cases hxF : x ∈ F
    · exact hFB hxF
    · exact interior_subset (h ⟨hx, hxF⟩)
  have hdj : ∀ {Δ : Set S}, Δ \ F ⊆ Bᶜ → Disjoint (Δ \ F) B := fun h => disjoint_left.mpr fun x hx hxB => h hx hxB
  have hzm : z ∈ Δ₁ ∪ Δ₂ := hu ▸ hzD.1
  have hz'm : z' ∈ Δ₁ ∪ Δ₂ := hu ▸ hz'D.1
  rcases inside_or_outside hp₁ hB (hoff h1) with a | a <;> rcases inside_or_outside hp₂ hB (hoff h2) with b | b
  · rcases hz'm with h3 | h3
    · exact (hz'B (interior_subset (a ⟨h3, hz'F⟩))).elim
    · exact (hz'B (interior_subset (b ⟨h3, hz'F⟩))).elim
  · exact .inl ⟨hclose a, hdj b⟩
  · exact .inr ⟨hclose b, hdj a⟩
  · rcases hzm with h3 | h3
    · exact (a ⟨h3, hzF⟩ (interior_subset hzB)).elim
    · exact (b ⟨h3, hzF⟩ (interior_subset hzB)).elim
theorem nice_of_cover [T2Space S] {Γ : Drawing S} {X Y : Set S} (hX : IsClosed X) (hY : IsClosed Y) (hU : Γ.U ⊆ X ∪ Y) (hXU : X ⊆ Γ.U)
    (hV : X ∩ Y ⊆ Γ.V) : IsGammaNice Γ X := by
  refine ⟨(singleton '' (X ∩ Γ.V)) ∪ {e ∈ Γ.E | (e ∩ X).Nonempty}, ?_, ?_⟩
  · rintro a (⟨v, hv, rfl⟩ | ⟨he, -⟩)
    · exact Or.inl (Or.inl ⟨v, hv.2, rfl⟩)
    · exact Or.inl (Or.inr he)
  · ext x
    constructor
    · intro hx
      by_cases hxV : x ∈ Γ.V
      · exact ⟨{x}, .inl ⟨x, ⟨hx, hxV⟩, rfl⟩, rfl⟩
      · obtain ⟨e, he, hxe⟩ := Γ.exists_edge_of_mem (hXU hx) hxV
        exact ⟨e, .inr ⟨he, x, hxe, hx⟩, hxe⟩
    · rintro ⟨a, (⟨v, hv, rfl⟩ | ⟨he, y, hye, hyX⟩), hxa⟩
      · rw [mem_singleton_iff.mp hxa]
        exact hv.1
      · have hpre : IsPreconnected a := he.2.2.1.isConnected.isPreconnected
        have hcov : a ⊆ X ∪ Y := fun z hz => hU (he.2.1 hz).1
        by_contra hxX
        have hxY : x ∈ Y := (hcov hxa).resolve_left hxX
        obtain ⟨z, hza, hz1, hz2⟩ := isPreconnected_closed_iff.mp hpre _ _ hX hY hcov ⟨y, hye, hyX⟩ ⟨x, hxa, hxY⟩
        exact (he.2.1 hza).2 (hV ⟨hz1, hz2⟩)
theorem exists_disc_sides (hS : IsClosedSurface S) {Γ : Drawing S} {v : S} {R A : Set S} (h : IsStarDisc Γ v R) (hA : IsClosedDisc A)
    (hv : v ∈ discBd A) {w : S} (hwA : w ∈ discBd A) (hw : w ∉ R) (hn : IsGammaNice Γ (discBd A)) :
    ∃ ℓ s t Δ E c c', IsLineWithEnds ℓ s t ∧ s ≠ t ∧ ℓ = discBd A ∩ R ∧ IsClosedDisc Δ ∧ IsClosedDisc E ∧ Δ ∪ E = R ∧
      Δ ∩ E = ℓ ∧ IsLineWithEnds c s t ∧ IsLineWithEnds c' s t ∧ c ∪ c' = discBd R ∧ c ∩ c' = {s, t} ∧
      discBd Δ = c ∪ ℓ ∧ discBd E = c' ∪ ℓ ∧ ℓ ∩ discBd R = {s, t} ∧ v ∈ ℓ ∧ Δ ⊆ A ∧ Disjoint (E \ ℓ) A := by
  have ht2 : T2Space S := hS.2.1
  have hne : w ≠ v := fun e => hw (e ▸ h.mem.1)
  have hbc : IsClosed (discBd A) := hA.isOArc_discBd.isCompact.isClosed
  obtain ⟨a, b, hab, ha0, ha1, hr⟩ := hA.isOArc_discBd.exists_arcs hwA hv hne
  have la : IsLineWithEnds (range a) w v := ha0 ▸ ha1 ▸ hab.arc_left.isLineWithEnds
  have lb : IsLineWithEnds (range b) w v := by
    have := hab.arc_right.isLineWithEnds
    rwa [hab.zero, hab.one, ha0, ha1] at this
  have hmeet : range a ∩ range b = {w, v} := by
    ext y
    constructor
    · rintro ⟨⟨r, rfl⟩, ⟨r', e⟩⟩
      rcases hab.meet r r' e.symm with ⟨h0, -⟩ | ⟨h1, -⟩
      · exact .inl (by rw [h0, ha0])
      · exact .inr (by rw [h1, ha1]; rfl)
    · rintro (rfl | rfl)
      · exact ⟨la.left_mem, lb.left_mem⟩
      · exact ⟨la.right_mem, lb.right_mem⟩
  obtain ⟨s, t, ρ₁, ρ₂, -, -, r₁, r₂, -, -, -, -, hl, hst, hF, hbd⟩ := exists_chord hS h la lb hr.symm hmeet hw hbc hn
  have hvℓ : v ∈ ρ₁ ∪ ρ₂ := .inl r₁.right_mem
  have hsub : ρ₁ ∪ ρ₂ ⊆ R := by rw [hF]; exact inter_subset_right
  obtain ⟨Δ₁, Δ₂, c₁, c₂, l₁, l₂, hu, hi, d₁, d₂, hU, hI, b₁, b₂, p₁, p₂⟩ := disc_split h.disc hsub hst hl hbd
  have hfr : frontier A ∩ R = ρ₁ ∪ ρ₂ := by rw [IsClosedDisc.frontier_eq_discBd hS hA, hF]
  have hin : v ∈ closure (interior A) := by
    rw [interior_eq_sdiff_discBd hS hA]
    exact hA.subset_closure_discInt (GM11.discBd_subset A hv)
  have hout : v ∈ closure Aᶜ := by
    rw [closure_compl, interior_eq_sdiff_discBd hS hA]
    exact fun h3 => h3.2 hv
  rcases side_of_frontier hS h.disc hU hI p₁ p₂ hA.isClosed hfr hvℓ h.mem hin hout with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact ⟨_, s, t, Δ₁, Δ₂, c₁, c₂, hl, hst, hF.symm ▸ rfl, d₁, d₂, hU, hI, l₁, l₂, hu, hi, b₁, b₂, hbd, hvℓ, h3, h4⟩
  · exact ⟨_, s, t, Δ₂, Δ₁, c₂, c₁, hl, hst, hF.symm ▸ rfl, d₂, d₁, by rw [union_comm, hU], by rw [inter_comm, hI], l₂, l₁,
      by rw [union_comm, hu], by rw [inter_comm, hi], b₂, b₁, hbd, hvℓ, h3, h4⟩
end GraphMinor.GM07
end
section
namespace GraphMinor.GM07
open Set Topology Metric GraphMinor.Surface GraphMinor.GM11
variable {S : Type} [TopologicalSpace S]
theorem exists_join (hS : IsClosedSurface S) {A B : Set S} (hA : IsClosedDisc A) (hB : IsClosedDisc B) {p : S}
    (hAB : A ∩ B = {p}) (hpA : p ∈ discBd A) (hpB : p ∈ discBd B) {W : Set S} (hW : IsOpen W) (hpW : p ∈ W) :
    ∃ D, IsClosedDisc D ∧ A ∪ B ⊆ D ∧ D ⊆ A ∪ B ∪ W ∧ p ∈ discInt D ∧ (discBd A ∪ discBd B) \ W ⊆ discBd D ∧
      discBd D ⊆ discBd A ∪ discBd B ∪ W := by
  classical
  have ht2 : T2Space S := hS.2.1
  have hbA := hA.isOArc_discBd
  have hbB := hB.isOArc_discBd
  have hcA : IsClosed (discBd A) := hbA.isCompact.isClosed
  have hcB : IsClosed (discBd B) := hbB.isCompact.isClosed
  have hsubA : discBd A ⊆ A := GM11.discBd_subset A
  have hsubB : discBd B ⊆ B := GM11.discBd_subset B
  obtain ⟨ΓA, hAU, hAV⟩ := exists_loop_drawing hbA hpA
  obtain ⟨ΓB, hBU, hBV⟩ := exists_loop_drawing hbB hpB
  have hmeet : ΓA.U ∩ ΓB.U ⊆ ΓA.V ∩ ΓB.V := by
    rw [hAU, hBU, hAV, hBV]
    rintro x ⟨h1, h2⟩
    have : x ∈ A ∩ B := ⟨hsubA h1, hsubB h2⟩
    rw [hAB] at this
    exact ⟨this, this⟩
  let Γ := ΓA.glue ΓB hmeet
  have hΓU : Γ.U = discBd A ∪ discBd B := by
    change ΓA.U ∪ ΓB.U = _
    rw [hAU, hBU]
  have hΓV : p ∈ Γ.V := Or.inl (hAV ▸ rfl)
  have hinV : ∀ x, x ∈ discBd A ∩ discBd B → x ∈ Γ.V := fun x hx => Or.inl (by
    have : x ∈ A ∩ B := ⟨hsubA hx.1, hsubB hx.2⟩
    rw [hAB] at this
    rw [hAV]
    exact this)
  have nA : IsGammaNice Γ (discBd A) := nice_of_cover hcA hcB (by rw [hΓU]) (by rw [hΓU]; exact subset_union_left)
    fun x hx => hinV x hx
  have nB : IsGammaNice Γ (discBd B) := nice_of_cover hcB hcA (by rw [hΓU, union_comm]) (by rw [hΓU]; exact subset_union_right)
    fun x hx => hinV x ⟨hx.2, hx.1⟩
  obtain ⟨wA, hwA, hwAp⟩ := hbA.exists_ne p
  obtain ⟨wB, hwB, hwBp⟩ := hbB.exists_ne p
  have hW' : IsOpen (W \ {wA, wB}) := hW.sdiff (Set.toFinite _).isClosed
  have hpW' : p ∈ W \ {wA, wB} := ⟨hpW, by rintro (e | e); exacts [hwAp e.symm, hwBp e.symm]⟩
  obtain ⟨R, hR, hRW⟩ := exists_starDisc hS Γ hΓV hW' hpW'
  have hRW₁ : R ⊆ W := hRW.trans sdiff_subset
  have hwAR : wA ∉ R := fun h => (hRW h).2 (.inl rfl)
  have hwBR : wB ∉ R := fun h => (hRW h).2 (.inr rfl)
  obtain ⟨ℓA, s, t, ΔA, EA, cA, cA', lA, hst, eA, dA, dEA, uA, iA, lcA, lcA', ucA, icA, bΔA, bEA, hbdA, pA, ΔAA, disA⟩ :=
    exists_disc_sides hS hR hA hpA hwA hwAR nA
  obtain ⟨ℓB, s', t', ΔB, EB, cB, cB', lB, hst', eB, dB, dEB, uB, iB, lcB, lcB', ucB, icB, bΔB, bEB, hbdB, pB, ΔBB, disB⟩ :=
    exists_disc_sides hS hR hB hpB hwB hwBR nB
  have hRc : IsClosed R := hR.disc.isClosed
  have hpi : p ∈ discInt R := hR.mem
  have hpbd : p ∉ discBd R := hpi.2
  have hbR : discBd R ⊆ R := GM11.discBd_subset R
  have hℓAE : ℓA ⊆ EA := fun x hx => ((iA ▸ hx : x ∈ ΔA ∩ EA)).2
  have hℓAb : ℓA ⊆ discBd A := fun x hx => (eA ▸ hx : x ∈ discBd A ∩ R).1
  have hℓBb : ℓB ⊆ discBd B := fun x hx => (eB ▸ hx : x ∈ discBd B ∩ R).1
  have hℓBR : ℓB ⊆ R := fun x hx => (eB ▸ hx : x ∈ discBd B ∩ R).2
  have hAE : A ∩ EA = ℓA := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      by_contra h3
      exact disjoint_left.mp disA ⟨h2, h3⟩ h1
    · exact fun h => ⟨hsubA (hℓAb h), hℓAE h⟩
  have hbEA : ℓA ⊆ discBd EA := fun x hx => bEA ▸ Or.inr hx
  obtain ⟨d1, b1⟩ := disc_union A EA ℓA s t hA dEA lA hAE hℓAb hbEA
  have hBR : ∀ x ∈ B, x ∈ R → x ∈ ΔB := fun x h1 h2 => by
    by_contra h3
    have h4 : x ∈ ΔB ∪ EB := uB ▸ h2
    rcases h4 with h4 | h4
    · exact h3 h4
    · have h5 : x ∉ ℓB := fun h6 => h3 ((iB ▸ h6 : x ∈ ΔB ∩ EB).1)
      exact disjoint_left.mp disB ⟨h4, h5⟩ h1
  have hsubR : ΔB ⊆ R := fun x hx => uB ▸ Or.inl hx
  have hcBR : cB ⊆ discBd R := fun x hx => ucB ▸ Or.inl hx
  have hbm : discBd ΔB ∩ discBd B = ℓB := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      rw [bΔB] at h1
      rcases h1 with h1 | h1
      · rw [eB]
        exact ⟨h2, hbR (hcBR h1)⟩
      · exact h1
    · exact fun h => ⟨bΔB ▸ Or.inr h, hℓBb h⟩
  obtain ⟨d2, b2, m2⟩ := disc_difference ΔB B ℓB s' t' dB hB ΔBB lB hbm
  set B' : Set S := closure (B \ ΔB) with hB'
  have hBc : IsClosed B := hB.isClosed
  have hB'B : B' ⊆ B := closure_minimal sdiff_subset hBc
  have hends : ∀ x, x ∈ ℓB → x ∈ discBd R → x = s' ∨ x = t' := fun x h1 h2 => by
    have : x ∈ ℓB ∩ discBd R := ⟨h1, h2⟩
    rw [hbdB] at this
    exact this
  have hcBm : discBd ΔB \ (ℓB \ {s', t'}) = cB := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      rw [bΔB] at h1
      rcases h1 with h1 | h1
      · exact h1
      · have h3 : x ∈ ({s', t'} : Set S) := by
          by_contra h3
          exact h2 ⟨h1, h3⟩
        rcases h3 with rfl | rfl
        · exact lcB.left_mem
        · exact lcB.right_mem
    · intro h
      refine ⟨bΔB ▸ Or.inl h, fun h1 => h1.2 ?_⟩
      exact hends x h1.1 (hcBR h)
  rw [hcBm] at m2
  have hΔE : ΔB ⊆ EA := fun x hx => by
    have h1 : x ∈ ΔA ∪ EA := uA ▸ hsubR hx
    rcases h1 with h1 | h1
    · have h2 : x ∈ A ∩ B := ⟨ΔAA h1, ΔBB hx⟩
      rw [hAB] at h2
      exact hℓAE (by rw [mem_singleton_iff.mp h2]; exact pA)
    · exact h1
  have hpΔ : p ∈ ΔB := (iB ▸ pB : p ∈ ΔB ∩ EB).1
  have hmid : (A ∪ EA) ∩ B' = cB := by
    ext x
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · have h3 : x ∈ A ∩ B := ⟨h1, hB'B h2⟩
        rw [hAB] at h3
        have h4 : x = p := h3
        rw [h4] at h2
        have h5 : p ∈ cB := m2 ▸ ⟨h2, hpΔ⟩
        exact (hpbd (hcBR h5)).elim
      · have h3 : x ∈ R := uA ▸ Or.inr h1
        exact m2 ▸ ⟨h2, hBR x (hB'B h2) h3⟩
    · intro h
      have h1 : x ∈ B' ∩ ΔB := m2 ▸ h
      exact ⟨.inr (hΔE h1.2), h1.1⟩
  have hcbd : cB ⊆ discBd (A ∪ EA) := fun x hx => by
    rw [b1]
    have h1 : x ∈ cA ∪ cA' := ucA ▸ hcBR hx
    have hxΔ : x ∈ ΔB := (m2 ▸ hx : x ∈ B' ∩ ΔB).2
    have hxp : x ≠ p := fun e => hpbd (e ▸ hcBR hx)
    have hxb : x ∈ discBd EA := by
      rcases h1 with h1 | h1
      · have h2 : x ∈ ΔA := by
          have : x ∈ discBd ΔA := bΔA ▸ Or.inl h1
          exact GM11.discBd_subset _ this
        have h3 : x ∈ A ∩ B := ⟨ΔAA h2, ΔBB hxΔ⟩
        rw [hAB] at h3
        exact (hxp h3).elim
      · exact bEA ▸ Or.inl h1
    refine ⟨.inr hxb, fun h2 => h2.2 ?_⟩
    have h3 : x ∈ ℓA ∩ discBd R := ⟨h2.1, hcBR hx⟩
    rw [hbdA] at h3
    exact h3
  have hcbd' : cB ⊆ discBd B' := fun x hx => by
    rw [b2]
    have h1 : x ∈ discBd ΔB := bΔB ▸ Or.inl hx
    refine ⟨.inl h1, fun h2 => h2.2 ?_⟩
    exact hends x h2.1 (hcBR hx)
  obtain ⟨d3, b3⟩ := disc_union (A ∪ EA) B' cB s' t' d1 d2 lcB hmid hcbd hcbd'
  have hne₁ : p ≠ s ∧ p ≠ t := ⟨fun e => hpbd (by
    have : s ∈ ℓA ∩ discBd R := by rw [hbdA]; exact .inl rfl
    rw [e]
    exact this.2), fun e => hpbd (by
    have : t ∈ ℓA ∩ discBd R := by rw [hbdA]; exact .inr rfl
    rw [e]
    exact this.2)⟩
  have hne₂ : p ≠ s' ∧ p ≠ t' := ⟨fun e => hpbd (by
    have : s' ∈ ℓB ∩ discBd R := by rw [hbdB]; exact .inl rfl
    rw [e]
    exact this.2), fun e => hpbd (by
    have : t' ∈ ℓB ∩ discBd R := by rw [hbdB]; exact .inr rfl
    rw [e]
    exact this.2)⟩
  have hEAR : EA ⊆ R := fun x hx => uA ▸ Or.inr hx
  have hbEsub : discBd EA ⊆ R := GM11.discBd_subset EA |>.trans hEAR
  have hbΔsub : discBd ΔB ⊆ R := (GM11.discBd_subset ΔB).trans hsubR
  have hcBnW : ∀ x, x ∉ W → x ∉ cB := fun x hx h => hx (hRW₁ (hbR (hcBR h)))
  refine ⟨(A ∪ EA) ∪ B', d3, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro x (h | h)
    · exact .inl (.inl h)
    · by_cases h1 : x ∈ ΔB
      · exact .inl (.inr (hΔE h1))
      · exact .inr (subset_closure ⟨h, h1⟩)
  · rintro x ((h | h) | h)
    · exact .inl (.inl h)
    · exact .inr (hRW₁ (hEAR h))
    · exact .inl (.inr (hB'B h))
  · exact .inl (.inl (hsubA hpA))
  · rw [b3]
    rintro ⟨h1 | h1, -⟩
    · rw [b1] at h1
      exact h1.2 ⟨pA, by rintro (e | e); exacts [hne₁.1 e, hne₁.2 e]⟩
    · rw [b2] at h1
      exact h1.2 ⟨pB, by rintro (e | e); exacts [hne₂.1 e, hne₂.2 e]⟩
  · rintro x ⟨h1 | h1, h2⟩
    · rw [b3, b1]
      exact ⟨.inl ⟨.inl h1, fun h3 => h2 (hRW₁ (eA ▸ h3.1 : x ∈ discBd A ∩ R).2)⟩, fun h3 => hcBnW x h2 h3.1⟩
    · rw [b3, b2]
      exact ⟨.inr ⟨.inr h1, fun h3 => h2 (hRW₁ (eB ▸ h3.1 : x ∈ discBd B ∩ R).2)⟩, fun h3 => hcBnW x h2 h3.1⟩
  · intro x hx
    rw [b3] at hx
    rcases hx.1 with h1 | h1
    · rw [b1] at h1
      rcases h1.1 with h2 | h2
      · exact .inl (.inl h2)
      · exact .inr (hRW₁ (hbEsub h2))
    · rw [b2] at h1
      rcases h1.1 with h2 | h2
      · exact .inr (hRW₁ (hbΔsub h2))
      · exact .inl (.inr h2)
theorem exists_merge (hS : IsClosedSurface S) {D₁ D₂ L Z : Set S} {p q : S} (h₁ : IsClosedDisc D₁) (h₂ : IsClosedDisc D₂)
    (hd : Disjoint D₁ D₂) (hL : IsLineWithEnds L p q) (hp : p ∈ discBd D₁) (hq : q ∈ discBd D₂)
    (hLD : L ∩ (D₁ ∪ D₂) ⊆ {p, q}) (hZ : IsClosed Z) (hLZ : Disjoint L Z) :
    ∃ D, IsClosedDisc D ∧ D₁ ∪ D₂ ⊆ D ∧ D ⊆ D₁ ∪ D₂ ∪ Zᶜ ∧ L ⊆ discInt D ∧ discInt D₁ ⊆ discInt D ∧ discInt D₂ ⊆ discInt D ∧
      (discBd D₁ ∪ discBd D₂) ∩ Z ⊆ discBd D ∧ discBd D ⊆ discBd D₁ ∪ discBd D₂ ∪ Zᶜ := by
  have ht2 : T2Space S := hS.2.1
  have hman : ∀ x : S, IsManifoldPoint x := fun x => (hS.2.2 x).isManifoldPoint
  have hpD₁ : p ∈ D₁ := GM11.discBd_subset D₁ hp
  have hqD₂ : q ∈ D₂ := GM11.discBd_subset D₂ hq
  have hpq : p ≠ q := fun e => disjoint_left.mp hd hpD₁ (e ▸ hqD₂)
  have hpZ : p ∉ Z := disjoint_left.mp hLZ hL.left_mem
  have hqZ : q ∉ Z := disjoint_left.mp hLZ hL.right_mem
  have hc₁ := h₁.isClosed
  have hc₂ := h₂.isClosed
  have hZ₁ : IsClosed (D₁ ∪ D₂ ∪ Z) := (hc₁.union hc₂).union hZ
  have hLZ₁ : L ∩ (D₁ ∪ D₂ ∪ Z) ⊆ {p, q} := by
    rintro x ⟨hxL, hx | hx⟩
    · exact hLD ⟨hxL, hx⟩
    · exact (disjoint_left.mp hLZ hxL hx).elim
  obtain ⟨E, -, -, hE, hLE, hEZ, hpE, hqE, hbL, -⟩ := exists_edge_lens hS hL hpq hZ₁ hLZ₁
  have hEm : ∀ z ∈ E, z ∈ D₁ ∪ D₂ ∪ Z → z = p ∨ z = q := fun z h1 h2 => hEZ ⟨h1, h2⟩
  have hED₁ : D₁ ∩ E = {p} := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      rcases hEm z h2 (.inl (.inl h1)) with e | e
      · exact e
      · exact (disjoint_left.mp hd h1 (e ▸ hqD₂)).elim
    · rintro rfl
      exact ⟨hpD₁, hLE hL.left_mem⟩
  have hW₁ : IsOpen (D₂ ∪ Z)ᶜ := (hc₂.union hZ).isOpen_compl
  have hpW₁ : p ∈ (D₂ ∪ Z)ᶜ := by
    rintro (h | h)
    · exact disjoint_left.mp hd hpD₁ h
    · exact hpZ h
  obtain ⟨D', d', hsub', hsup', hpi', hb', hb''⟩ := exists_join hS h₁ hE hED₁ hp hpE hW₁ hpW₁
  have hqbd : q ∈ discBd D' := hb' ⟨.inr hqE, fun h => h (.inl hqD₂)⟩
  have hD'D₂ : D' ∩ D₂ = {q} := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      rcases hsup' h1 with (h3 | h3) | h3
      · exact (disjoint_left.mp hd h3 h2).elim
      · rcases hEm z h3 (.inl (.inr h2)) with e | e
        · exact (disjoint_left.mp hd hpD₁ (e ▸ h2)).elim
        · exact e
      · exact (h3 (.inl h2)).elim
    · rintro rfl
      exact ⟨GM11.discBd_subset D' hqbd, hqD₂⟩
  obtain ⟨D, d, hsub, hsup, hqi, hb, hb₂⟩ := exists_join hS d' h₂ hD'D₂ hqbd hq hZ.isOpen_compl hqZ
  have hD'D : D' ⊆ D := subset_union_left.trans hsub
  have hEoff : ∀ z ∈ E, z ∈ Z → False := fun z h1 h2 => by
    rcases hEm z h1 (.inr h2) with e | e
    · exact hpZ (e ▸ h2)
    · exact hqZ (e ▸ h2)
  refine ⟨D, d, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro z (h | h)
    · exact hD'D (hsub' (.inl h))
    · exact hsub (.inr h)
  · intro z hz
    by_cases hzZ : z ∈ Z
    · rcases hsup hz with (h1 | h1) | h1
      · rcases hsup' h1 with (h2 | h2) | h2
        · exact .inl (.inl h2)
        · exact (hEoff z h2 hzZ).elim
        · exact (h2 (.inr hzZ)).elim
      · exact .inl (.inr h1)
      · exact (h1 hzZ).elim
    · exact .inr hzZ
  · intro z hz
    by_cases h1 : z = p
    · rw [h1]
      exact discInt_mono hman d' hD'D hpi'
    by_cases h2 : z = q
    · rw [h2]
      exact hqi
    have h3 : z ∉ discBd E := fun h => by
      rcases hbL ⟨h, hz⟩ with e | e
      · exact h1 e
      · exact h2 e
    exact discInt_mono hman hE (subset_union_right.trans (hsub'.trans hD'D)) ⟨hLE hz, h3⟩
  · exact discInt_mono hman h₁ (subset_union_left.trans (hsub'.trans hD'D))
  · exact discInt_mono hman h₂ (subset_union_right.trans hsub)
  · rintro z ⟨h | h, hzZ⟩
    · exact hb ⟨.inl (hb' ⟨.inl h, fun h3 => h3 (.inr hzZ)⟩), fun h3 => h3 hzZ⟩
    · exact hb ⟨.inr h, fun h3 => h3 hzZ⟩
  · intro z hz
    by_cases hzZ : z ∈ Z
    · rcases hb₂ hz with (h1 | h1) | h1
      · rcases hb'' h1 with (h2 | h2) | h2
        · exact .inl (.inl h2)
        · exact (hEoff z (GM11.discBd_subset E h2) hzZ).elim
        · exact (h2 (.inr hzZ)).elim
      · exact .inl (.inr h1)
      · exact (h1 hzZ).elim
    · exact .inr hzZ
variable {V ι : Type}
def Reach (a b : ι → V) (E : Set ι) : V → V → Prop :=
  Relation.ReflTransGen fun x y => ∃ i ∈ E, (a i = x ∧ b i = y) ∨ (a i = y ∧ b i = x)
theorem Reach.symm {a b : ι → V} {E : Set ι} {x y : V} (h : Reach a b E x y) : Reach a b E y x := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨i, hi, h1⟩ := hs
    exact Relation.ReflTransGen.head ⟨i, hi, h1.symm⟩ ih
theorem Reach.mono {a b : ι → V} {E E' : Set ι} (hE : E ⊆ E') {x y : V} (h : Reach a b E x y) : Reach a b E' x y := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨i, hi, h1⟩ := hs
    exact ih.tail ⟨i, hE hi, h1⟩
theorem exists_forest_discs [Finite V] [Finite ι] (hS : IsClosedSurface S) {c₀ : V → Set S} {L : ι → Set S} {p q : ι → S} {a b : ι → V}
    {Z : Set S} (hd : ∀ v, IsClosedDisc (c₀ v)) (hdj : ∀ u v, u ≠ v → Disjoint (c₀ u) (c₀ v))
    (hL : ∀ i, IsLineWithEnds (L i) (p i) (q i)) (hp : ∀ i, p i ∈ discBd (c₀ (a i))) (hq : ∀ i, q i ∈ discBd (c₀ (b i)))
    (hLc : ∀ i v, L i ∩ c₀ v ⊆ {p i, q i}) (hLL : ∀ i j, i ≠ j → Disjoint (L i) (L j)) (hZ : IsClosed Z)
    (hLZ : ∀ i, Disjoint (L i) Z) (hfor : ∀ (E : Set ι) (i : ι), i ∉ E → ¬ Reach a b E (a i) (b i)) :
    ∃ c : V → Set S, (∀ v, IsClosedDisc (c v)) ∧ (∀ u v, c u = c v → Reach a b univ u v) ∧
      (∀ u v, c u ≠ c v → Disjoint (c u) (c v)) ∧ (∀ i, L i ⊆ discInt (c (a i)) ∧ c (a i) = c (b i)) ∧
      (∀ v, c₀ v ⊆ c v ∧ discInt (c₀ v) ⊆ discInt (c v)) ∧ (∀ v, c v ∩ Z ⊆ ⋃ w, c₀ w) ∧
      (∀ v, discBd (c₀ v) ∩ Z ⊆ discBd (c v)) ∧ ∀ v, discBd (c v) ∩ Z ⊆ ⋃ w, discBd (c₀ w) := by
  classical
  have ht2 : T2Space S := hS.2.1
  have := Fintype.ofFinite ι
  have hne : ∀ v, (c₀ v).Nonempty := fun v => by
    obtain ⟨e⟩ := hd v
    exact ⟨_, (e ⟨0, by simp [ClosedUnitDisc]⟩).2⟩
  suffices H : ∀ E : Finset ι, ∃ c : V → Set S, (∀ v, IsClosedDisc (c v)) ∧ (∀ u v, c u = c v → Reach a b (E : Set ι) u v) ∧
      (∀ u v, c u ≠ c v → Disjoint (c u) (c v)) ∧ (∀ i, i ∉ E → p i ∈ discBd (c (a i)) ∧ q i ∈ discBd (c (b i))) ∧
      (∀ i, i ∉ E → ∀ v, L i ∩ c v ⊆ {p i, q i}) ∧ (∀ i ∈ E, L i ⊆ discInt (c (a i)) ∧ c (a i) = c (b i)) ∧
      (∀ v, c₀ v ⊆ c v ∧ discInt (c₀ v) ⊆ discInt (c v)) ∧ (∀ v, c v ∩ Z ⊆ ⋃ w, c₀ w) ∧
      (∀ v, discBd (c₀ v) ∩ Z ⊆ discBd (c v)) ∧ ∀ v, discBd (c v) ∩ Z ⊆ ⋃ w, discBd (c₀ w) by
    obtain ⟨c, h1, h2, h3, -, -, h6, h7, h8, h9, h10⟩ := H Finset.univ
    exact ⟨c, h1, fun u v h => (h2 u v h).mono (by simp), h3, fun i => h6 i (Finset.mem_univ i), h7, h8, h9, h10⟩
  intro E
  induction E using Finset.induction_on with
  | empty =>
    refine ⟨c₀, hd, fun u v h => ?_, fun u v h => hdj u v fun e => h (congrArg c₀ e), fun i _ => ⟨hp i, hq i⟩, fun i _ => hLc i,
      by simp, fun v => ⟨subset_rfl, subset_rfl⟩, fun v => ?_, fun v => inter_subset_left, fun v => ?_⟩
    · by_cases e : u = v
      · rw [e]
        exact Relation.ReflTransGen.refl
      · obtain ⟨x, hx⟩ := hne u
        exact (disjoint_left.mp (hdj u v e) hx (h ▸ hx)).elim
    · exact fun x hx => mem_iUnion.mpr ⟨v, hx.1⟩
    · exact fun x hx => mem_iUnion.mpr ⟨v, hx.1⟩
  | insert i E hiE ih =>
    obtain ⟨c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := ih
    set D₁ := c (a i) with hD₁
    set D₂ := c (b i) with hD₂
    have hne12 : D₁ ≠ D₂ := fun e => hfor (E : Set ι) i (by simpa using hiE) (h2 _ _ e)
    let Merged : V → Prop := fun v => c v = D₁ ∨ c v = D₂
    let Z' : Set S := Z ∪ (⋃ j ∈ {j : ι | j ∉ E ∧ j ≠ i}, L j) ∪ ⋃ w ∈ {w : V | ¬ Merged w}, c w
    have hZ' : IsClosed Z' := (hZ.union ((Set.toFinite _).isClosed_biUnion fun j _ => (hL j).isCompact.isClosed)).union
      ((Set.toFinite _).isClosed_biUnion fun w _ => (h1 w).isClosed)
    have hsubL : ∀ j, j ∉ E → j ≠ i → L j ⊆ Z' := fun j h h' x hx => .inl (.inr (mem_iUnion₂.mpr ⟨j, ⟨h, h'⟩, hx⟩))
    have hsubc : ∀ w, ¬ Merged w → c w ⊆ Z' := fun w h x hx => .inr (mem_iUnion₂.mpr ⟨w, h, hx⟩)
    have hsubZ : Z ⊆ Z' := fun x hx => .inl (.inl hx)
    have hdisj : ∀ w, ¬ Merged w → Disjoint (c w) D₁ ∧ Disjoint (c w) D₂ := fun w h =>
      ⟨h3 _ _ fun e => h (.inl e), h3 _ _ fun e => h (.inr e)⟩
    have hLZ' : Disjoint (L i) Z' := by
      refine disjoint_left.mpr fun x hx hxZ => ?_
      rcases hxZ with (h | h) | h
      · exact disjoint_left.mp (hLZ i) hx h
      · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp h
        exact disjoint_left.mp (hLL i j hj.2.symm) hx hxj
      · obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.mp h
        rcases h5 i hiE w ⟨hx, hxw⟩ with e | e
        · exact disjoint_left.mp (hdisj w hw).1 hxw (by rw [e]; exact GM11.discBd_subset _ (h4 i hiE).1)
        · exact disjoint_left.mp (hdisj w hw).2 hxw (by rw [e]; exact GM11.discBd_subset _ (h4 i hiE).2)
    have hLD : L i ∩ (D₁ ∪ D₂) ⊆ {p i, q i} := by
      rintro x ⟨hx, h | h⟩
      · exact h5 i hiE _ ⟨hx, h⟩
      · exact h5 i hiE _ ⟨hx, h⟩
    obtain ⟨D, d, hsub, hsup, hLi, hint₁, hint₂, hbdin, hbdout⟩ := exists_merge hS (h1 (a i)) (h1 (b i)) (h3 _ _ hne12) (hL i)
      (h4 i hiE).1 (h4 i hiE).2 hLD hZ' hLZ'
    have hmsub : ∀ v, Merged v → c v ⊆ D := by
      rintro v (e | e)
      · rw [e]
        exact subset_union_left.trans hsub
      · rw [e]
        exact subset_union_right.trans hsub
    have hmint : ∀ v, Merged v → discInt (c v) ⊆ discInt D := by
      rintro v (e | e)
      · rwa [e]
      · rwa [e]
    have hZoff : ∀ x ∈ D, x ∈ Z' → ∃ v, Merged v ∧ x ∈ c v := fun x hx hxZ => by
      rcases hsup hx with (h | h) | h
      · exact ⟨a i, .inl rfl, h⟩
      · exact ⟨b i, .inr rfl, h⟩
      · exact (h hxZ).elim
    have hbin : ∀ v, Merged v → discBd (c v) ∩ Z' ⊆ discBd D := by
      rintro v (e | e) x hx
      · exact hbdin ⟨.inl (by rw [← hD₁, ← e]; exact hx.1), hx.2⟩
      · exact hbdin ⟨.inr (by rw [← hD₂, ← e]; exact hx.1), hx.2⟩
    let c' : V → Set S := fun v => if Merged v then D else c v
    have hc1 : ∀ {v}, Merged v → c' v = D := fun h => if_pos h
    have hc2 : ∀ {v}, ¬ Merged v → c' v = c v := fun h => if_neg h
    have hmem : ∀ {v}, Merged v ∨ ¬ Merged v := em _
    have hRE : (E : Set ι) ⊆ ((insert i E : Finset ι) : Set ι) := by simp
    have hconn : ∀ w, Merged w → Reach a b ((insert i E : Finset ι) : Set ι) w (a i) := by
      rintro w (e | e)
      · exact (h2 w (a i) e).mono hRE
      · refine ((h2 w (b i) e).mono hRE).tail ?_
        exact ⟨i, by simp, .inr ⟨rfl, rfl⟩⟩
    have hDne : (D₁).Nonempty := by
      obtain ⟨x, hx⟩ := hne (a i)
      exact ⟨x, (h7 (a i)).1 hx⟩
    have hoffD : ∀ w, ¬ Merged w → D ≠ c w := fun w hw e => by
      obtain ⟨x, hx⟩ := hDne
      exact disjoint_left.mp (hdisj w hw).1 (e ▸ (subset_union_left.trans hsub hx)) hx
    have hdisjD : ∀ w, ¬ Merged w → Disjoint D (c w) := fun w hw => disjoint_left.mpr fun x hx hxw => by
      obtain ⟨v, hv, hxv⟩ := hZoff x hx (hsubc w hw hxw)
      rcases hv with e | e
      · exact disjoint_left.mp (hdisj w hw).1 hxw (e ▸ hxv)
      · exact disjoint_left.mp (hdisj w hw).2 hxw (e ▸ hxv)
    refine ⟨c', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v
      by_cases h : Merged v
      · rw [hc1 h]
        exact d
      · rw [hc2 h]
        exact h1 v
    · intro u v e
      by_cases hu : Merged u <;> by_cases hv : Merged v
      · exact (hconn u hu).trans (hconn v hv).symm
      · rw [hc1 hu, hc2 hv] at e
        exact (hoffD v hv e).elim
      · rw [hc2 hu, hc1 hv] at e
        exact (hoffD u hu e.symm).elim
      · rw [hc2 hu, hc2 hv] at e
        exact (h2 u v e).mono hRE
    · intro u v e
      by_cases hu : Merged u <;> by_cases hv : Merged v
      · exact (e (by rw [hc1 hu, hc1 hv])).elim
      · rw [hc1 hu, hc2 hv]
        exact hdisjD v hv
      · rw [hc2 hu, hc1 hv]
        exact (hdisjD u hu).symm
      · rw [hc2 hu, hc2 hv] at e ⊢
        exact h3 u v e
    · intro j hj
      have hj' : j ∉ E := fun h => hj (Finset.mem_insert_of_mem h)
      have hji : j ≠ i := fun h => hj (h ▸ Finset.mem_insert_self _ _)
      obtain ⟨g1, g2⟩ := h4 j hj'
      constructor
      · by_cases hv : Merged (a j)
        · rw [hc1 hv]
          exact hbin _ hv ⟨g1, hsubL j hj' hji (hL j).left_mem⟩
        · rw [hc2 hv]
          exact g1
      · by_cases hv : Merged (b j)
        · rw [hc1 hv]
          exact hbin _ hv ⟨g2, hsubL j hj' hji (hL j).right_mem⟩
        · rw [hc2 hv]
          exact g2
    · intro j hj v x hx
      have hj' : j ∉ E := fun h => hj (Finset.mem_insert_of_mem h)
      have hji : j ≠ i := fun h => hj (h ▸ Finset.mem_insert_self _ _)
      by_cases hv : Merged v
      · have hx2 : x ∈ D := (hc1 hv) ▸ hx.2
        obtain ⟨w, -, hxw⟩ := hZoff x hx2 (hsubL j hj' hji hx.1)
        exact h5 j hj' w ⟨hx.1, hxw⟩
      · exact h5 j hj' v ⟨hx.1, (hc2 hv) ▸ hx.2⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjE
      · rw [hc1 (show Merged (a j) from .inl rfl), hc1 (show Merged (b j) from .inr rfl)]
        exact ⟨hLi, rfl⟩
      · obtain ⟨g1, g2⟩ := h6 j hjE
        by_cases hv : Merged (a j)
        · have hv' : Merged (b j) := by
            show c (b j) = _ ∨ c (b j) = _
            rw [← g2]
            exact hv
          rw [hc1 hv, hc1 hv']
          exact ⟨g1.trans (hmint _ hv), rfl⟩
        · have hv' : ¬ Merged (b j) := by
            show ¬ (c (b j) = _ ∨ c (b j) = _)
            rw [← g2]
            exact hv
          rw [hc2 hv, hc2 hv']
          exact ⟨g1, g2⟩
    · intro v
      by_cases hv : Merged v
      · rw [hc1 hv]
        exact ⟨(h7 v).1.trans (hmsub v hv), (h7 v).2.trans (hmint v hv)⟩
      · rw [hc2 hv]
        exact h7 v
    · intro v x hx
      by_cases hv : Merged v
      · have hx2 : x ∈ D := (hc1 hv) ▸ hx.1
        obtain ⟨w, -, hxw⟩ := hZoff x hx2 (hsubZ hx.2)
        exact h8 w ⟨hxw, hx.2⟩
      · exact h8 v ⟨(hc2 hv) ▸ hx.1, hx.2⟩
    · intro v x hx
      have hxv := h9 v hx
      by_cases hv : Merged v
      · rw [hc1 hv]
        exact hbin v hv ⟨hxv, hsubZ hx.2⟩
      · rw [hc2 hv]
        exact hxv
    · intro v x hx
      by_cases hv : Merged v
      · have hx2 : x ∈ discBd D := (hc1 hv) ▸ hx.1
        rcases hbdout hx2 with (h | h) | h
        · exact h10 _ ⟨h, hx.2⟩
        · exact h10 _ ⟨h, hx.2⟩
        · exact (h (hsubZ hx.2)).elim
      · exact h10 v ⟨(hc2 hv) ▸ hx.1, hx.2⟩
end GraphMinor.GM07
end
section
namespace GraphMinor.GM07
open Set Topology Metric Complex GraphMinor.Surface

theorem closedBall_disc {s : ℝ} (h0 : 0 < s) :
    IsClosedDisc (closedBall (0 : ℂ) s) ∧ discBd (closedBall (0 : ℂ) s) = sphere 0 s := by
  have h := isClosedDisc_of_convex (K := closedBall (0 : ℂ) s) (convex_closedBall 0 s)
    (by rw [interior_closedBall _ h0.ne']; exact ⟨0, by simpa using h0⟩) isBounded_closedBall isClosed_closedBall
  rw [frontier_closedBall _ h0.ne'] at h
  exact h
end GraphMinor.GM07
end
section
namespace GraphMinor.GM12
open Set Topology Surface GM11
theorem isClosedDisc_closure_compl_of_sphere
    {S : Type} [TopologicalSpace S] [T2Space S] (hS : IsClosedSurface S) (hs : IsSphere S)
    {Δ : Set S} (hΔ : IsClosedDisc Δ) :
    IsClosedDisc (closure (univ \ Δ)) ∧ discBd (closure (univ \ Δ)) = discBd Δ := by
  obtain ⟨D, E, _, hD, hE, hbD, hbE, hU, hcap, _, huniq⟩ :=
    sphere_disc S hs (discBd Δ) hΔ.isOArc_discBd
  have hex : ∃ E : Set S, IsClosedDisc E ∧ discBd E = discBd Δ ∧
      Δ ∪ E = univ ∧ Δ ∩ E = discBd Δ := by
    rcases huniq Δ hΔ rfl with h | h
    · exact ⟨E, hE, hbE, h ▸ hU, h ▸ hcap⟩
    · refine ⟨D, hD, hbD, ?_, ?_⟩
      · rw [h, union_comm]
        exact hU
      · exact (congrArg (fun X : Set S => X ∩ D) h).trans
          ((inter_comm E D).trans hcap)
  obtain ⟨E, hE, hbE, hU, hcap⟩ := hex
  have hCE : closure (univ \ Δ) = E := by
    apply Subset.antisymm
    · apply closure_minimal _ hE.isCompact.isClosed
      intro x hx
      have h := hU.symm.subset (mem_univ x)
      exact h.resolve_left hx.2
    · intro x hxE
      by_cases hxΔ : x ∈ Δ
      · have hxB := hcap.subset ⟨hxΔ, hxE⟩
        rw [← IsClosedDisc.frontier_eq_discBd hS hΔ, frontier_eq_closure_inter_closure,
          compl_eq_univ_sdiff] at hxB
        exact hxB.2
      · exact subset_closure ⟨mem_univ _, hxΔ⟩
  rw [hCE]
  exact ⟨hE, hbE⟩
end GraphMinor.GM12
end
section
namespace GraphMinor.GM07
open Set Topology Metric Function GraphMinor.Surface GraphMinor.GM11
theorem continuous_mul_of_bounded {u : ℂ → ℝ} (hu : ContinuousOn u {0}ᶜ) {M : ℝ} (hM : ∀ z, |u z| ≤ M) : Continuous fun z : ℂ => z * (u z : ℂ) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    rw [ContinuousAt, zero_mul]
    have h1 : Filter.Tendsto (fun z : ℂ => ‖z‖ * M) (𝓝 0) (𝓝 0) := by
      have : Continuous fun z : ℂ => ‖z‖ * M := by fun_prop
      simpa using this.tendsto 0
    refine squeeze_zero_norm (fun z => ?_) h1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM z) (norm_nonneg z)
  · have h2 : ContinuousAt u z := hu.continuousAt (isOpen_compl_singleton.mem_nhds hz)
    exact continuousAt_id.mul (Complex.continuous_ofReal.continuousAt.comp h2)
noncomputable def dirOf (z : ℂ) : ℂ := z / (‖z‖ : ℂ)
theorem norm_dirOf {z : ℂ} (hz : z ≠ 0) : ‖dirOf z‖ = 1 := by
  rw [dirOf, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hz)]
theorem continuousOn_dirOf : ContinuousOn dirOf {0}ᶜ := by
  refine ContinuousOn.div continuousOn_id (by fun_prop) fun z hz => ?_
  simpa using hz
theorem eq_mul_dirOf {z : ℂ} (hz : z ≠ 0) : z = (‖z‖ : ℂ) * dirOf z := by
  have : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  rw [dirOf]
  field_simp
theorem dirOf_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : dirOf z = z := by
  simp [dirOf, hz]
theorem dirOf_mul_pos {z : ℂ} {r : ℝ} (hr : 0 < r) (hz : z ≠ 0) : dirOf ((r : ℂ) * z) = dirOf z := by
  have h0 : (r : ℂ) ≠ 0 := by simpa using hr.ne'
  have h1 : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  rw [dirOf, dirOf, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  push_cast
  field_simp
variable {T : Type} [TopologicalSpace T] [T2Space T]
theorem exists_disc_push_off {B E Z : Set T} (hB : IsClosedDisc B) (hE : IsClosedDisc E) (hBE : B ⊆ E \ discBd E) (hZ : IsClosed Z) :
    ∃ D, IsClosedDisc D ∧ B ⊆ D ∧ D ⊆ E \ discBd E ∧ Disjoint (D \ B) Z ∧ discBd D ∩ B ⊆ Z ∧ discBd B ∩ Z ⊆ discBd D ∧ discBd D ∩ Z ⊆ discBd B := by
  classical
  obtain ⟨p⟩ := hB.isOArc_discBd
  obtain ⟨c, c', hc, hc', hm, hm', hl, hr, hin, hs, hcp⟩ := exists_disc_collar hB hE hBE p
  have hEc : IsCompact E := hE.isCompact
  have hZE : IsCompact (Z ∩ E) := hEc.inter_left hZ
  have hZ₀ : IsCompact (c' '' (Z ∩ E)) := hZE.image_of_continuousOn (hc'.mono inter_subset_right)
  set Z₁ : Set ℂ := (c' '' (Z ∩ E) ∩ {z | 1 ≤ ‖z‖}) ∪ sphere 0 2 with hZ₁
  have hZ₁c : IsCompact Z₁ := (hZ₀.inter_right (isClosed_le continuous_const continuous_norm)).union (isCompact_sphere 0 2)
  have hZ₁ne : Z₁.Nonempty := ⟨2, .inr (by simp)⟩
  set u : ℂ → ℝ := fun z => 1 + infDist (dirOf z) Z₁ / 2 with hu
  have hdist : ∀ w : ℂ, ‖w‖ = 1 → infDist w Z₁ ≤ 1 := fun w hw => by
    have hmem : (2 : ℂ) * w ∈ Z₁ := .inr (by simp [hw])
    refine (infDist_le_dist_of_mem hmem).trans (le_of_eq ?_)
    rw [dist_eq_norm, show w - 2 * w = -w by ring, norm_neg, hw]
  have hun : ∀ z, 1 ≤ u z := fun z => by
    have := infDist_nonneg (x := dirOf z) (s := Z₁)
    simp only [hu]
    linarith
  have hub : ∀ z, z ≠ 0 → u z ≤ 3 / 2 := fun z hz => by
    have := hdist _ (norm_dirOf hz)
    simp only [hu]
    linarith
  set v : ℂ → ℝ := fun z => min (u z) (3 / 2) with hv
  have hvz : ∀ z, z ≠ 0 → v z = u z := fun z hz => min_eq_left (hub z hz)
  have hvb : ∀ z, |v z| ≤ 3 / 2 := fun z => by
    have h1 := hun z
    simp only [hv]
    rw [abs_of_nonneg (le_min (by linarith) (by norm_num))]
    exact min_le_right _ _
  have hvc : ContinuousOn v {0}ᶜ := by
    have h1 : ContinuousOn u {0}ᶜ := by
      refine continuousOn_const.add (ContinuousOn.div_const ?_ _)
      exact (continuous_infDist_pt Z₁).comp_continuousOn continuousOn_dirOf
    exact continuous_min.comp_continuousOn (h1.prodMk continuousOn_const)
  set m : ℂ → ℂ := fun z => z * (v z : ℂ) with hmdef
  have hmc : Continuous m := continuous_mul_of_bounded hvc hvb
  have hmz : ∀ z, z ≠ 0 → m z = (‖z‖ * u z : ℝ) * dirOf z := fun z hz => by
    have h1 := eq_mul_dirOf hz
    calc z * (v z : ℂ) = ((‖z‖ : ℂ) * dirOf z) * (u z : ℂ) := by rw [← h1, hvz z hz]
      _ = _ := by push_cast; ring
  have hm0 : m 0 = 0 := by simp [hmdef]
  have hmne : ∀ z, z ≠ 0 → m z ≠ 0 := fun z hz => by
    simp only [hmdef, ne_eq, mul_eq_zero, not_or]
    refine ⟨hz, ?_⟩
    rw [hvz z hz]
    have := hun z
    exact_mod_cast (by linarith : u z ≠ 0)
  have hnorm : ∀ z, z ≠ 0 → ‖m z‖ = ‖z‖ * u z := fun z hz => by
    rw [hmz z hz, norm_mul, norm_dirOf hz, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    have := hun z
    positivity
  have hdir : ∀ z, z ≠ 0 → dirOf (m z) = dirOf z := fun z hz => by
    have h1 : 0 < ‖z‖ * u z := by
      have := hun z
      have := norm_pos_iff.mpr hz
      positivity
    have h5 : dirOf z ≠ 0 := fun h => by simpa [h] using norm_dirOf hz
    rw [hmz z hz, dirOf_mul_pos h1 h5]
    exact dirOf_of_norm_one (norm_dirOf hz)
  have hminj : Injective m := fun a b he => by
    by_cases ha : a = 0
    · subst ha
      by_contra hne
      exact hmne b (Ne.symm hne) (by rw [← he, hm0])
    by_cases hb : b = 0
    · subst hb
      exact absurd (he.trans hm0) (hmne a ha)
    have h1 : dirOf a = dirOf b := by rw [← hdir a ha, he, hdir b hb]
    have h2 : u a = u b := by simp only [hu, h1]
    have h3 : ‖a‖ = ‖b‖ := by
      have := hnorm a ha
      rw [he, hnorm b hb, h2] at this
      have h4 := hun b
      exact (mul_right_cancel₀ (by linarith) this).symm
    rw [eq_mul_dirOf ha, eq_mul_dirOf hb, h1, h3]
  have hmr : ∀ z ∈ closedBall (0 : ℂ) 1, ‖m z‖ ≤ 3 / 2 := fun z hz => by
    by_cases h0 : z = 0
    · rw [h0, hm0]
      norm_num
    · rw [hnorm z h0]
      have h1 := hub z h0
      have h2 : ‖z‖ ≤ 1 := by simpa using hz
      have h3 := hun z
      nlinarith [norm_nonneg z]
  have hball : closedBall (0 : ℂ) (3 / 2) ⊆ closedBall 0 2 := closedBall_subset_closedBall (by norm_num)
  have hmb : MapsTo m (closedBall 0 1) (closedBall 0 2) := fun z hz => hball (by simpa using hmr z hz)
  have hgi : InjOn (c ∘ m) (closedBall 0 1) := fun a ha b hb he => hminj (hl.injOn (hmb ha) (hmb hb) he)
  have hgc : ContinuousOn (c ∘ m) (closedBall 0 1) := hc.comp hmc.continuousOn hmb
  have hdisc := isClosedDisc_image (closedBall_disc (s := 1) one_pos).1 hgc hgi
  rw [(closedBall_disc (s := 1) one_pos).2] at hdisc
  have hcball : ∀ z ∈ closedBall (0 : ℂ) 1, c z ∈ B := fun z hz => hin ▸ mem_image_of_mem c hz
  have hB2 : ∀ {a : ℂ}, a ∈ closedBall (0 : ℂ) 2 → c a ∈ B → ‖a‖ ≤ 1 := fun {a} ha h1 => by
    rw [← hin] at h1
    obtain ⟨b, hb, he⟩ := h1
    have := hl.injOn (closedBall_subset_closedBall (by norm_num) hb) ha he
    simpa [← this] using hb
  have hzero : ∀ z : ℂ, ‖z‖ = 1 → u z = 1 → z ∈ Z₁ := fun z hz h1 => by
    have h2 : infDist z Z₁ = 0 := by
      have h3 : u z = 1 + infDist z Z₁ / 2 := by simp only [hu, dirOf_of_norm_one hz]
      linarith
    exact (hZ₁c.isClosed.mem_iff_infDist_zero hZ₁ne).mpr h2
  have hunit : ∀ z : ℂ, ‖z‖ = 1 → z ∈ Z₁ → u z = 1 := fun z hz h1 => by
    simp only [hu, dirOf_of_norm_one hz, infDist_zero_of_mem h1]
    norm_num
  have hne1 : ∀ z : ℂ, ‖z‖ = 1 → z ≠ 0 := fun z hz h => by simp [h] at hz
  have hZ₁pt : ∀ a : ℂ, ‖a‖ = 1 → a ∈ Z₁ → c a ∈ Z := fun a ha h1 => by
    rcases h1 with ⟨⟨x, hx, rfl⟩, -⟩ | h1
    · rw [hr hx.2]
      exact hx.1
    · simp [ha] at h1
  have hnotB : ∀ z ∈ closedBall (0 : ℂ) 1, m z ∈ Z₁ → ‖m z‖ ≤ 1 := fun z hz h1 => by
    by_contra hgt
    push Not at hgt
    have h0 : z ≠ 0 := fun h => by simp [h, hm0] at hgt; linarith
    have hz1 : ‖z‖ ≤ 1 := by simpa using hz
    have hn := hnorm z h0
    set d := dirOf z with hd
    have hdn : ‖d‖ = 1 := norm_dirOf h0
    have h2 : m z = (‖m z‖ : ℂ) * d := by
      have h7 := eq_mul_dirOf (hmne z h0)
      rw [hdir z h0] at h7
      exact h7
    have h3 : dist d (m z) = ‖m z‖ - 1 := by
      rw [dist_comm, dist_eq_norm]
      conv_lhs => rw [h2]
      rw [show (‖m z‖ : ℂ) * d - d = ((‖m z‖ - 1 : ℝ) : ℂ) * d by push_cast; ring, norm_mul, hdn, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have h4 : infDist d Z₁ ≤ ‖m z‖ - 1 := h3 ▸ infDist_le_dist_of_mem h1
    have h5 : ‖m z‖ ≤ 1 + infDist d Z₁ / 2 := by
      rw [hn]
      have h6 : u z = 1 + infDist d Z₁ / 2 := rfl
      nlinarith [hun z, norm_nonneg z]
    linarith
  have hin1 : ∀ z, ‖z‖ = 1 → c (m z) ∈ B → u z = 1 ∧ m z = z := fun z hz h1 => by
    have h0 := hne1 z hz
    have h2 : ‖m z‖ ≤ 1 := hB2 (hmb (by simp [hz])) h1
    rw [hnorm z h0, hz, one_mul] at h2
    have h3 : u z = 1 := le_antisymm h2 (hun z)
    refine ⟨h3, ?_⟩
    simp only [hmdef, hvz z h0, h3]
    simp
  have hbdD : discBd ((c ∘ m) '' closedBall 0 1) = c '' (m '' sphere 0 1) := by
    rw [hdisc.2, image_comp]
  have hsZ : ∀ z : ℂ, ‖z‖ = 1 → c z ∈ Z → z ∈ Z₁ := fun z hz h1 => by
    have hz2 : z ∈ closedBall (0 : ℂ) 2 := by
      rw [mem_closedBall_zero_iff, hz]
      norm_num
    exact .inl ⟨⟨c z, ⟨h1, hm hz2⟩, hl hz2⟩, hz.ge⟩
  have hDisj : Disjoint ((c ∘ m) '' closedBall 0 1 \ B) Z := by
    rw [disjoint_left]
    rintro _ ⟨⟨z, hz, rfl⟩, hnB⟩ hZm
    have hz2 := hmb hz
    have h1 : m z ∈ Z₁ := by
      by_contra hn
      have h2 : ¬ ‖m z‖ ≤ 1 := fun h3 => hnB (hcball _ (by simpa using h3))
      push Not at h2
      exact hn (.inl ⟨⟨_, ⟨hZm, hm hz2⟩, hl hz2⟩, h2.le⟩)
    exact hnB (hcball _ (by simpa using hnotB z hz h1))
  refine ⟨(c ∘ m) '' closedBall 0 1, hdisc.1, ?_, ?_, hDisj, ?_, ?_, ?_⟩
  · intro x hx
    rw [← hin] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    by_cases h0 : z = 0
    · exact ⟨0, by simp, by simp [h0, hm0]⟩
    · have hz1 : ‖z‖ ≤ 1 := by simpa using hz
      have hp := lt_of_lt_of_le one_pos (hun z)
      have hnz := norm_pos_iff.mpr h0
      set y : ℂ := ((‖z‖ / u z : ℝ) : ℂ) * dirOf z with hy
      have hd0 : dirOf z ≠ 0 := fun h => by simpa [h] using norm_dirOf h0
      have hr0 : 0 < ‖z‖ / u z := by positivity
      have hy0 : y ≠ 0 := mul_ne_zero (by exact_mod_cast hr0.ne') hd0
      have hdy : dirOf y = dirOf z := by
        rw [hy, dirOf_mul_pos hr0 hd0]
        exact dirOf_of_norm_one (norm_dirOf h0)
      have huy : u y = u z := by simp only [hu, hdy]
      have hny : ‖y‖ = ‖z‖ / u z := by
        rw [hy, norm_mul, norm_dirOf h0, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      refine ⟨y, ?_, ?_⟩
      · have : ‖y‖ ≤ 1 := by
          rw [hny, div_le_one hp]
          linarith [hun z]
        simpa using this
      · change c (m y) = c z
        rw [hmz y hy0, huy, hny, hdy, div_mul_cancel₀ _ hp.ne', ← eq_mul_dirOf h0]
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨hm (hmb hz), fun hb => ?_⟩
    rw [← hs] at hb
    obtain ⟨a, ha, he⟩ := hb
    have h1 := hl.injOn (sphere_subset_closedBall ha) (hmb hz) he
    have h2 := hmr z hz
    rw [← h1] at h2
    simp only [mem_sphere_zero_iff_norm] at ha
    linarith
  · rintro x ⟨hxb, hxB⟩
    rw [hbdD] at hxb
    obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hxb
    have hz1 : ‖z‖ = 1 := by simpa using hz
    obtain ⟨h1, h2⟩ := hin1 z hz1 hxB
    rw [h2]
    exact hZ₁pt z hz1 (hzero z hz1 h1)
  · rintro x ⟨hxb, hxZ⟩
    obtain ⟨w, rfl⟩ : ∃ w : Circle, (p w).1 = x := by
      obtain ⟨w, hw⟩ := p.surjective ⟨x, hxb⟩
      exact ⟨w, congrArg Subtype.val hw⟩
    have hw1 : ‖(w : ℂ)‖ = 1 := Circle.norm_coe w
    rw [← hcp w] at hxZ ⊢
    have h1 := hunit _ hw1 (hsZ _ hw1 hxZ)
    rw [hbdD]
    refine ⟨m w, ⟨w, by simp, rfl⟩, ?_⟩
    have h2 : m (w : ℂ) = w := by
      simp only [hmdef, hvz _ (hne1 _ hw1), h1]
      simp
    rw [h2]
  · rintro x ⟨hxb, hxZ⟩
    by_cases hxB : x ∈ B
    · rw [hbdD] at hxb
      obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hxb
      have hz1 : ‖z‖ = 1 := by simpa using hz
      obtain ⟨-, h2⟩ := hin1 z hz1 hxB
      have hw : ∃ w : Circle, (w : ℂ) = z := ⟨Circle.exp (Complex.arg z), by
        rw [Circle.coe_exp]
        have h7 := Complex.norm_mul_exp_arg_mul_I z
        rw [hz1] at h7
        simpa using h7⟩
      obtain ⟨w, rfl⟩ := hw
      rw [h2, hcp w]
      exact (p w).2
    · exact absurd hxZ (disjoint_left.mp hDisj ⟨Surface.discBd_subset _ hxb, hxB⟩)
theorem closure_line_diff_ends {L : Set T} {u v : T} (hL : IsLineWithEnds L u v) : L ⊆ closure (L \ {u, v}) := by
  obtain ⟨f, h0, h1⟩ := hL
  intro x hx
  obtain ⟨z, hz⟩ := f.surjective ⟨x, hx⟩
  have hx' : x = (f z).1 := by rw [hz]
  have hc : Continuous fun t : unitInterval => (f t).1 := continuous_subtype_val.comp f.continuous
  have hd : closure (Ioo (0 : unitInterval) 1) = univ := by
    rw [closure_Ioo zero_ne_one]
    ext t
    exact ⟨fun _ => trivial, fun _ => ⟨unitInterval.nonneg t, unitInterval.le_one t⟩⟩
  have h2 : (fun t : unitInterval => (f t).1) z ∈ closure ((fun t : unitInterval => (f t).1) '' Ioo 0 1) :=
    image_closure_subset_closure_image hc ⟨z, by rw [hd]; trivial, rfl⟩
  rw [hx']
  refine closure_mono ?_ h2
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨(f t).2, ?_⟩
  rintro (he | he)
  · have := f.injective (Subtype.ext (he.trans h0.symm))
    exact ht.1.ne' this
  · have := f.injective (Subtype.ext (he.trans h1.symm))
    exact ht.2.ne this
structure IsOutLine (X Y B L : Set T) (a b : T) : Prop where
  line : IsLineWithEnds L a b
  ne : a ≠ b
  a_notX : a ∉ X
  a_bd : a ∈ discBd B
  b_mem : b ∈ discBd B ∨ b ∈ X ∧ b ∉ B
  inter : L ∩ B ⊆ {a, b}
  interY : L ∩ Y ⊆ X
  mid : Disjoint (L \ {a, b}) X
variable {T : Type} [TopologicalSpace T] [T2Space T]
theorem exists_chord_fill (hS : IsClosedSurface T) (hsph : IsSphere T) {B L Y₀ X : Set T} {a b : T} (hB : IsClosedDisc B) (hL : IsLineWithEnds L a b) (hab : a ≠ b)
    (ha : a ∈ discBd B) (hb : b ∈ discBd B) (hLB : L ∩ B ⊆ {a, b}) (hY₀ : IsPreconnected Y₀) (hYB : Disjoint Y₀ B) (hYL : Disjoint Y₀ L) :
    ∃ A₂ Δ₁ Δ₂, IsClosedDisc (B ∪ Δ₁) ∧ L ⊆ Δ₁ ∧ Disjoint Y₀ (B ∪ Δ₁) ∧ discBd (B ∪ Δ₁) = A₂ ∪ L ∧ A₂ ⊆ discBd B ∧ IsClosed Δ₁ ∧ IsClosed Δ₂ ∧ A₂ ⊆ Δ₂ ∧ Δ₁ ∩ Δ₂ = L ∧
      (B ∪ Δ₁) ∩ Δ₂ = A₂ ∪ L ∧ B ∪ Δ₁ ∪ Δ₂ = univ := by
  obtain ⟨hE, hbE⟩ := GM12.isClosedDisc_closure_compl_of_sphere hS hsph hB
  set E := closure (univ \ B) with hEdef
  have hfr := IsClosedDisc.frontier_eq_discBd hS hB
  have hBc : IsClosed B := hB.isClosed
  have hEB : E ∩ B = discBd B := by
    rw [← hfr, frontier_eq_closure_inter_closure, hBc.closure_eq, compl_eq_univ_sdiff, inter_comm]
  have hcov : B ∪ E = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ B
    · exact .inl hx
    · exact .inr (subset_closure ⟨mem_univ x, hx⟩)
  have hbdB : discBd B ⊆ E := hEB ▸ inter_subset_left
  have hLE : L ⊆ E := fun x hx => by
    by_cases hxB : x ∈ B
    · rcases hLB ⟨hx, hxB⟩ with rfl | rfl
      · exact hbdB ha
      · exact hbdB hb
    · exact subset_closure ⟨mem_univ x, hxB⟩
  have hLbd : L ∩ discBd E = {a, b} := by
    rw [hbE]
    apply Subset.antisymm
    · exact fun x hx => hLB ⟨hx.1, GM11.discBd_subset B hx.2⟩
    · rintro x (rfl | rfl)
      · exact ⟨hL.left_mem, ha⟩
      · exact ⟨hL.right_mem, hb⟩
  obtain ⟨Δ₁, Δ₂, A₁, A₂, l₁, l₂, hun, hin, d₁, d₂, hcup, hcap, b₁, b₂, -, -⟩ := disc_split hE hLE hab hL hLbd
  rw [hbE] at hun
  have hYE : Y₀ ⊆ Δ₁ ∪ Δ₂ := fun x hx => by
    rw [hcup]
    exact (hcov.ge (mem_univ x)).resolve_left (disjoint_left.mp hYB hx)
  wlog hmiss : Disjoint Y₀ Δ₁ generalizing Δ₁ Δ₂ A₁ A₂
  · have hmiss₂ : Disjoint Y₀ Δ₂ := by
      by_contra hn
      obtain ⟨x, hx1, hx2⟩ := not_disjoint_iff.mp hn
      obtain ⟨y, hy1, hy2⟩ := not_disjoint_iff.mp hmiss
      obtain ⟨z, hz, hz1, hz2⟩ := isPreconnected_closed_iff.mp hY₀ _ _ d₁.isClosed d₂.isClosed hYE ⟨y, hy1, hy2⟩ ⟨x, hx1, hx2⟩
      have : z ∈ L := hcap ▸ ⟨hz1, hz2⟩
      exact disjoint_left.mp hYL hz this
    exact this Δ₂ Δ₁ A₂ A₁ l₂ l₁ (by rw [union_comm]; exact hun) (by rw [inter_comm]; exact hin) d₂ d₁ (by rw [union_comm]; exact hcup) (by rw [inter_comm]; exact hcap) b₂ b₁
      (by rw [union_comm]; exact hYE) hmiss₂
  have hA₁Δ : A₁ ⊆ Δ₁ := fun x hx => GM11.discBd_subset Δ₁ (b₁ ▸ .inl hx)
  have hA₂Δ : A₂ ⊆ Δ₂ := fun x hx => GM11.discBd_subset Δ₂ (b₂ ▸ .inl hx)
  have hLΔ₁ : L ⊆ Δ₁ := fun x hx => GM11.discBd_subset Δ₁ (b₁ ▸ .inr hx)
  have hLΔ₂ : L ⊆ Δ₂ := fun x hx => GM11.discBd_subset Δ₂ (b₂ ▸ .inr hx)
  have hBΔ : B ∩ Δ₁ = A₁ := by
    apply Subset.antisymm
    · rintro x ⟨hx, hx1⟩
      have hxE : x ∈ E := hcup ▸ Or.inl hx1
      have hxb : x ∈ discBd B := hEB ▸ ⟨hxE, hx⟩
      rcases hun.ge hxb with h | h
      · exact h
      · have : x ∈ L := hcap ▸ ⟨hx1, hA₂Δ h⟩
        have h3 := hLB ⟨this, hx⟩
        have h4 : x ∈ A₁ ∩ A₂ := by
          rw [hin]; exact h3
        exact h4.1
    · intro x hx
      exact ⟨GM11.discBd_subset B (hun ▸ .inl hx), hA₁Δ hx⟩
  obtain ⟨hdisc, hbd⟩ := disc_union B Δ₁ A₁ a b hB d₁ l₁ hBΔ (hun ▸ subset_union_left) (b₁ ▸ subset_union_left)
  have hLA₁ : ∀ x ∈ L, x ∈ A₁ → x ∈ ({a, b} : Set T) := fun x hx h =>
    hLbd.le ⟨hx, hbE ▸ hun ▸ .inl h⟩
  have hend : ∀ x ∈ ({a, b} : Set T), x ∈ L := by
    rintro x (rfl | rfl)
    · exact hL.left_mem
    · exact hL.right_mem
  have hbdeq : discBd (B ∪ Δ₁) = A₂ ∪ L := by
    rw [hbd, ← hun, b₁]
    apply Subset.antisymm
    · rintro x ⟨h | h, h2⟩
      · rcases h with h | h
        · exact .inr (hend x (by_contra fun hn => h2 ⟨h, hn⟩))
        · exact .inl h
      · rcases h with h | h
        · exact .inr (hend x (by_contra fun hn => h2 ⟨h, hn⟩))
        · exact .inr h
    · rintro x (h | h)
      · exact ⟨.inl (.inr h), fun h3 => h3.2 (hin ▸ ⟨h3.1, h⟩)⟩
      · exact ⟨.inr (.inr h), fun h3 => h3.2 (hLA₁ x h h3.1)⟩
  refine ⟨A₂, Δ₁, Δ₂, hdisc, hLΔ₁, ?_, hbdeq, hun ▸ subset_union_right, d₁.isClosed, d₂.isClosed, hA₂Δ, hcap, ?_, ?_⟩
  · exact disjoint_union_right.mpr ⟨hYB, hmiss⟩
  · apply Subset.antisymm
    · rintro x ⟨h | h, h2⟩
      · have hxE : x ∈ E := hcup ▸ Or.inr h2
        have hxb : x ∈ discBd B := hEB ▸ ⟨hxE, h⟩
        rcases hun.ge hxb with h3 | h3
        · exact .inr (hcap ▸ ⟨hA₁Δ h3, h2⟩)
        · exact .inl h3
      · exact .inr (hcap ▸ ⟨h, h2⟩)
    · exact union_subset (fun x hx => ⟨.inl (GM11.discBd_subset B (hun ▸ .inr hx)), hA₂Δ hx⟩) fun x hx => ⟨.inr (hLΔ₁ hx), hLΔ₂ hx⟩
  · refine eq_univ_of_forall fun x => ?_
    rcases hcov.ge (mem_univ x) with h | h
    · exact .inl (.inl h)
    · rw [← hcup] at h
      rcases h with h | h
      · exact .inl (.inr h)
      · exact .inr h
theorem exists_disc_absorbing (hS : IsClosedSurface T) (hsph : IsSphere T) {ι : Type} (ℓ : ι → Set T) (a b : ι → T) {X Y₀ : Set T} (hY₀ : IsPreconnected Y₀)
    (hY₀n : Y₀.Nonempty) (hXY : Disjoint X Y₀) :
    ∀ (n : ℕ) (s : Finset ι), s.card = n → ∀ B Y : Set T, IsClosedDisc B → IsClosed Y → Y₀ ⊆ Y → Disjoint Y₀ B → discBd B ∩ Y ⊆ X →
      (∀ i ∈ s, IsOutLine X Y B (ℓ i) (a i) (b i)) → (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ℓ i ∩ ℓ j ⊆ X) →
      ∃ B', IsClosedDisc B' ∧ B ⊆ B' ∧ Disjoint Y₀ B' ∧ discBd B' ∩ Y ⊆ X ∧ ∀ i ∈ s, discBd B' ∩ ℓ i ⊆ X := by
  classical
  have ht2 : T2Space T := hS.2.1
  have hman : ∀ x : T, IsManifoldPoint x := fun x => (hS.2.2 x).isManifoldPoint
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs B Y hB hY hY₀Y hY₀B hbY hl hp
  rcases s.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
  · exact ⟨B, hB, Subset.rfl, hY₀B, hbY, by simp⟩
  have hli := hl i hi
  set s' := s.erase i with hs'
  have hmem' : ∀ {j}, j ∈ s' → j ∈ s ∧ i ≠ j := fun {j} hj => by
    rw [hs', Finset.mem_erase] at hj
    exact ⟨hj.2, hj.1.symm⟩
  set Z : Set T := Y ∪ ⋃ j ∈ s', ℓ j with hZ
  have hZc : IsClosed Z := hY.union (s'.finite_toSet.isClosed_biUnion fun j hj => (hl j (hmem' hj).1).line.isCompact.isClosed)
  have hZj : ∀ {j}, j ∈ s' → ℓ j ⊆ Z := fun {j} hj x hx => .inr (mem_iUnion₂.mpr ⟨j, hj, hx⟩)
  have hℓZ : ℓ i ∩ Z ⊆ X := by
    rintro x ⟨h1, h2 | h2⟩
    · exact hli.interY ⟨h1, h2⟩
    · obtain ⟨j, hj, h3⟩ := mem_iUnion₂.mp h2
      exact hp i hi j (hmem' hj).1 (hmem' hj).2 ⟨h1, h3⟩
  have haZ : a i ∉ Z := fun h => hli.a_notX (hℓZ ⟨hli.line.left_mem, h⟩)
  have hstep : ∃ B₁, IsClosedDisc B₁ ∧ B ⊆ B₁ ∧ ℓ i ⊆ B₁ ∧ Disjoint Y₀ B₁ ∧ discBd B₁ ∩ Y ⊆ X ∧ ∀ j ∈ s',
      (ℓ j ∩ B₁ ⊆ {a j, b j} ∧ a j ∈ discBd B₁ ∧ (b j ∈ discBd B₁ ∨ b j ∈ X ∧ b j ∉ B₁)) ∨ discBd B₁ ∩ ℓ j ⊆ X := by
    rcases hli.b_mem with hbi | ⟨hbX, hbB⟩
    · have hYL : Disjoint Y₀ (ℓ i) := disjoint_left.mpr fun x hx hxl =>
        disjoint_left.mp hXY (hli.interY ⟨hxl, hY₀Y hx⟩) hx
      obtain ⟨A₂, Δ₁, Δ₂, hd, hLΔ, hYd, hbd, hA₂, hc₁, hc₂, hA₂Δ, hcap, hcap', hcov⟩ := exists_chord_fill (X := X) hS hsph hB hli.line hli.ne hli.a_bd hbi hli.inter hY₀ hY₀B hYL
      refine ⟨B ∪ Δ₁, hd, subset_union_left, hLΔ.trans subset_union_right, hYd, ?_, fun j hj => ?_⟩
      · rw [hbd]
        rintro x ⟨h | h, hy⟩
        · exact hbY ⟨hA₂ h, hy⟩
        · exact hli.interY ⟨h, hy⟩
      obtain ⟨hjs, hij⟩ := hmem' hj
      have hlj := hl j hjs
      have hOi : ∀ x ∈ ℓ j \ {a j, b j}, x ∉ ℓ i := fun x hx hxi =>
        disjoint_left.mp hlj.mid hx (hp i hi j hjs hij ⟨hxi, hx.1⟩)
      have hOB : ∀ x ∈ ℓ j \ {a j, b j}, x ∉ B := fun x hx hxB => hx.2 (hlj.inter ⟨hx.1, hxB⟩)
      have hO := hlj.line.isPreconnected_diff
      have hcovO : ℓ j \ {a j, b j} ⊆ Δ₁ ∪ Δ₂ := fun x hx => by
        rcases hcov.ge (mem_univ x) with (h | h) | h
        · exact absurd h (hOB x hx)
        · exact .inl h
        · exact .inr h
      have hside : ℓ j \ {a j, b j} ⊆ Δ₁ ∨ ℓ j \ {a j, b j} ⊆ Δ₂ := by
        by_contra hn
        push Not at hn
        obtain ⟨hn1, hn2⟩ := hn
        obtain ⟨x, hx, hx1⟩ := not_subset.mp hn1
        obtain ⟨y, hy, hy2⟩ := not_subset.mp hn2
        obtain ⟨z, hz, hz1, hz2⟩ := isPreconnected_closed_iff.mp hO _ _ hc₁ hc₂ hcovO ⟨y, hy, (hcovO hy).resolve_right hy2⟩ ⟨x, hx, (hcovO hx).resolve_left hx1⟩
        exact hOi z hz (hcap ▸ ⟨hz1, hz2⟩)
      rcases hside with hs₁ | hs₂
      · refine .inr ?_
        have hlΔ : ℓ j ⊆ Δ₁ := (closure_line_diff_ends hlj.line).trans (closure_minimal hs₁ hc₁)
        rw [hbd]
        rintro x ⟨h | h, hx⟩
        · exact hp i hi j hjs hij ⟨hcap ▸ ⟨hlΔ hx, hA₂Δ h⟩, hx⟩
        · exact hp i hi j hjs hij ⟨h, hx⟩
      · refine .inl ?_
        have hlΔ : ℓ j ⊆ Δ₂ := (closure_line_diff_ends hlj.line).trans (closure_minimal hs₂ hc₂)
        have hon : ∀ x, x ∈ ℓ j → x ∈ B → x ∈ discBd (B ∪ Δ₁) := fun x hx hxB => by
          rw [hbd, ← hcap']
          exact ⟨.inl hxB, hlΔ hx⟩
        refine ⟨?_, hon _ hlj.line.left_mem (GM11.discBd_subset B hlj.a_bd), ?_⟩
        · rintro x ⟨hx, h | h⟩
          · exact hlj.inter ⟨hx, h⟩
          · by_contra hn
            exact hOi x ⟨hx, hn⟩ (hcap ▸ ⟨h, hlΔ hx⟩)
        · rcases hlj.b_mem with h | ⟨h1, h2⟩
          · exact .inl (hon _ hlj.line.right_mem (GM11.discBd_subset B h))
          · by_cases h3 : b j ∈ B ∪ Δ₁
            · refine .inl ?_
              rw [hbd, ← hcap']
              exact ⟨h3, hlΔ hlj.line.right_mem⟩
            · exact .inr ⟨h1, h3⟩
    · 
      have hBc : IsClosed B := hB.isClosed
      have hend : ∀ x ∈ ℓ i, x ∈ X → x = a i ∨ x = b i := fun x hx hxX => by
        by_contra hn
        have h1 : x ∉ ({a i, b i} : Set T) := hn
        exact disjoint_left.mp hli.mid ⟨hx, h1⟩ hxX
      have hLZ : ℓ i ∩ (B ∪ Z) ⊆ {a i, b i} := by
        rintro x ⟨hx, h | h⟩
        · exact hli.inter ⟨hx, h⟩
        · exact hend x hx (hℓZ ⟨hx, h⟩)
      obtain ⟨D, -, -, hD, hLD, hDZ, haD, hbD, -, -⟩ := exists_edge_lens hS hli.line hli.ne (hBc.union hZc) hLZ
      have hab : B ∩ D = {a i} := by
        apply Subset.antisymm
        · rintro x ⟨h1, h2⟩
          rcases hDZ ⟨h2, .inl h1⟩ with h | h
          · exact h
          · exact absurd (h ▸ h1) hbB
        · rintro x rfl
          exact ⟨GM11.discBd_subset B hli.a_bd, GM11.discBd_subset D haD⟩
      obtain ⟨D', hD', hsub, hsup, -, hkeep, hbsub⟩ := exists_join hS hB hD hab hli.a_bd haD hZc.isOpen_compl haZ
      have hb'Z : ∀ x ∈ discBd D', x ∈ Z → x ∈ discBd B ∨ x ∈ D := fun x hx hxZ => by
        rcases hbsub hx with (h | h) | h
        · exact .inl h
        · exact .inr (GM11.discBd_subset D h)
        · exact absurd hxZ h
      have hD'Z : ∀ x ∈ D', x ∈ Z → x ∈ B ∨ x ∈ D := fun x hx hxZ => by
        rcases hsup hx with (h | h) | h
        · exact .inl h
        · exact .inr h
        · exact absurd hxZ h
      have hDZ' : ∀ x ∈ D, x ∈ Z → x = b i := fun x hx hxZ => by
        rcases hDZ ⟨hx, .inr hxZ⟩ with rfl | h
        · exact absurd hxZ haZ
        · exact h
      refine ⟨D', hD', subset_union_left.trans hsub, hLD.trans (subset_union_right.trans hsub), ?_, ?_, fun j hj => .inl ?_⟩
      · refine disjoint_left.mpr fun x hx hxD => ?_
        have hxZ : x ∈ Z := .inl (hY₀Y hx)
        rcases hD'Z x hxD hxZ with h | h
        · exact disjoint_left.mp hY₀B hx h
        · exact disjoint_left.mp hXY (hDZ' x h hxZ ▸ hbX) hx
      · rintro x ⟨hx, hy⟩
        rcases hb'Z x hx (.inl hy) with h | h
        · exact hbY ⟨h, hy⟩
        · rw [hDZ' x h (.inl hy)]
          exact hbX
      · obtain ⟨hjs, hij⟩ := hmem' hj
        have hlj := hl j hjs
        have hjZ := hZj hj
        have hkeepZ : ∀ x, x ∈ Z → x ∈ discBd B ∪ discBd D → x ∈ discBd D' := fun x hx h => hkeep ⟨h, not_not.mpr hx⟩
        have hbon : ∀ x, x ∈ Z → x ∈ D' → x ∉ B → x ∈ discBd D' := fun x hx h1 h2 => by
          rcases hD'Z x h1 hx with h | h
          · exact absurd h h2
          · rw [hDZ' x h hx]
            exact hkeepZ _ (hDZ' x h hx ▸ hx) (.inr hbD)
        refine ⟨?_, hkeepZ _ (hjZ hlj.line.left_mem) (.inl hlj.a_bd), ?_⟩
        · rintro x ⟨hx, hxD⟩
          rcases hD'Z x hxD (hjZ hx) with h | h
          · exact hlj.inter ⟨hx, h⟩
          · have h3 := hDZ' x h (hjZ hx)
            have h4 : x ∈ X := hp i hi j hjs hij ⟨h3 ▸ hli.line.right_mem, hx⟩
            by_contra hn
            exact disjoint_left.mp hlj.mid ⟨hx, hn⟩ h4
        · rcases hlj.b_mem with h | ⟨h1, h2⟩
          · exact .inl (hkeepZ _ (hjZ hlj.line.right_mem) (.inl h))
          · by_cases h3 : b j ∈ D'
            · exact .inl (hbon _ (hjZ hlj.line.right_mem) h3 h2)
            · exact .inr ⟨h1, h3⟩
  obtain ⟨B₁, hB₁, hBB₁, hℓB₁, hY₀B₁, hb₁Y, hdich⟩ := hstep
  obtain ⟨w, hw⟩ := hY₀n
  have hwB₁ : w ∉ B₁ := disjoint_left.mp hY₀B₁ hw
  obtain ⟨E, hE, hsubE, -⟩ := SurfaceFacts.exists_disc_around hman hB₁ (fun x _ => hS.2.2 x) (W := {w}ᶜ) isOpen_compl_singleton
    (fun x hx (h : x = w) => hwB₁ (h ▸ GM11.discBd_subset B₁ hx))
  obtain ⟨D, hD, hB₁D, -, hdiff, hbdZ, hkeep, hbdZ'⟩ := exists_disc_push_off hB₁ hE hsubE hZc
  have hDZ : ∀ x ∈ D, x ∈ Z → x ∈ B₁ := fun x hx hxZ => by
    by_contra hn
    exact disjoint_left.mp hdiff ⟨hx, hn⟩ hxZ
  set keep : Set ι := {j | ℓ j ∩ B₁ ⊆ {a j, b j} ∧ a j ∈ discBd B₁ ∧ (b j ∈ discBd B₁ ∨ b j ∈ X ∧ b j ∉ B₁)} with hkeepdef
  set s'' := s'.filter (· ∈ keep) with hs''
  set Y' : Set T := Y ∪ (ℓ i ∪ ⋃ j ∈ s' \ s'', ℓ j) with hY'
  have hsplit : ∀ j ∈ s', j ∈ s'' ∨ j ∈ s' \ s'' := fun j hj => by
    by_cases h : j ∈ s''
    · exact .inl h
    · exact .inr (Finset.mem_sdiff.mpr ⟨hj, h⟩)
  have hgone : ∀ j ∈ s' \ s'', discBd B₁ ∩ ℓ j ⊆ X := fun j hj => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hj
    rcases hdich j h1 with h | h
    · exact absurd (Finset.mem_filter.mpr ⟨h1, h⟩) h2
    · exact h
  have hsub'' : ∀ {j}, j ∈ s'' → j ∈ s' := fun {j} hj => (Finset.mem_filter.mp hj).1
  have hY'c : IsClosed Y' := hY.union (hli.line.isCompact.isClosed.union (((s' \ s'').finite_toSet).isClosed_biUnion fun j hj =>
    (hl j (hmem' (Finset.mem_sdiff.mp hj).1).1).line.isCompact.isClosed))
  have hcard : s''.card < n := by
    have h1 : s''.card ≤ s'.card := Finset.card_filter_le _ _
    have h2 : s'.card = s.card - 1 := Finset.card_erase_of_mem hi
    have h3 := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  have hD_bdY' : discBd D ∩ Y' ⊆ X := by
    rintro x ⟨hx, h | h | h⟩
    · exact hb₁Y ⟨hbdZ' ⟨hx, .inl h⟩, h⟩
    · rcases hbdZ ⟨hx, hℓB₁ h⟩ with h2 | h2
      · exact hli.interY ⟨h, h2⟩
      · obtain ⟨j, hj, h3⟩ := mem_iUnion₂.mp h2
        exact hp i hi j (hmem' hj).1 (hmem' hj).2 ⟨h, h3⟩
    · obtain ⟨j, hj, h3⟩ := mem_iUnion₂.mp h
      have hj' := (Finset.mem_sdiff.mp hj).1
      exact hgone j hj ⟨hbdZ' ⟨hx, hZj hj' h3⟩, h3⟩
  have hlines : ∀ j ∈ s'', IsOutLine X Y' D (ℓ j) (a j) (b j) := fun j hj => by
    have hj' := hsub'' hj
    obtain ⟨hjs, hij⟩ := hmem' hj'
    have hlj := hl j hjs
    obtain ⟨h1, h2, h3⟩ : j ∈ keep := (Finset.mem_filter.mp hj).2
    have hjZ := hZj hj'
    refine ⟨hlj.line, hlj.ne, hlj.a_notX, hkeep ⟨h2, hjZ hlj.line.left_mem⟩, ?_, ?_, ?_, hlj.mid⟩
    · rcases h3 with h | ⟨h4, h5⟩
      · exact .inl (hkeep ⟨h, hjZ hlj.line.right_mem⟩)
      · exact .inr ⟨h4, fun h6 => h5 (hDZ _ h6 (hjZ hlj.line.right_mem))⟩
    · exact fun x hx => h1 ⟨hx.1, hDZ x hx.2 (hjZ hx.1)⟩
    · rintro x ⟨hx, h | h | h⟩
      · exact hlj.interY ⟨hx, h⟩
      · exact hp i hi j hjs hij ⟨h, hx⟩
      · obtain ⟨k, hk, h4⟩ := mem_iUnion₂.mp h
        obtain ⟨hk1, hk2⟩ := Finset.mem_sdiff.mp hk
        have hjk : j ≠ k := fun e => hk2 (e ▸ hj)
        exact hp j hjs k (hmem' hk1).1 hjk ⟨hx, h4⟩
  obtain ⟨B', hB', hDB', hYB', hbY', hbl⟩ := ih s''.card hcard s'' rfl D Y' hD hY'c (hY₀Y.trans subset_union_left)
    (disjoint_left.mpr fun x hx hxD => disjoint_left.mp hY₀B₁ hx (hDZ x hxD (.inl (hY₀Y hx)))) hD_bdY' hlines (fun j hj k hk => hp j (hmem' (hsub'' hj)).1 k (hmem' (hsub'' hk)).1)
  refine ⟨B', hB', hBB₁.trans (hB₁D.trans hDB'), hYB', fun x hx => hbY' ⟨hx.1, .inl hx.2⟩, fun j hj => ?_⟩
  by_cases hji : j = i
  · subst hji
    exact fun x hx => hbY' ⟨hx.1, .inr (.inl hx.2)⟩
  have hj' : j ∈ s' := Finset.mem_erase.mpr ⟨hji, hj⟩
  rcases hsplit j hj' with h | h
  · exact hbl j h
  · exact fun x hx => hbY' ⟨hx.1, .inr (.inr (mem_iUnion₂.mpr ⟨j, h, hx.2⟩))⟩
end GraphMinor.GM07
end
section
namespace GraphMinor.GM07
open Set Topology Function Metric GraphMinor.Surface GraphMinor.GM11

theorem isLineWithEnds_range_of_arc {X : Type} [TopologicalSpace X] [T2Space X] {a : unitInterval → X} (ha : IsArcMap a) : IsLineWithEnds (range a) (a 0) (a 1) :=
  ⟨(ha.1.isClosedEmbedding ha.2).isEmbedding.toHomeomorph, rfl, rfl⟩
end GraphMinor.GM07
end
section
namespace GraphMinor.GM07
open Set Topology Function GraphMinor.Surface GraphMinor.GM11 unitInterval

variable {S : Type} [TopologicalSpace S]
structure EdgeParam (H : Drawing S) (f : Set S) (γ : I → S) : Prop where
  cont : Continuous γ
  mem0 : γ 0 ∈ H.V
  mem1 : γ 1 ∈ H.V
  inj : InjOn γ (Ioo 0 1)
  img : γ '' Ioo 0 1 = f
theorem EdgeParam.rev {H : Drawing S} {f : Set S} {γ : I → S} (h : EdgeParam H f γ) : EdgeParam H f (γ ∘ σ) where
  cont := h.cont.comp continuous_symm
  mem0 := by simpa using h.mem1
  mem1 := by simpa using h.mem0
  inj := by
    intro x hx y hy he
    have hm : ∀ {z : I}, z ∈ Ioo (0 : I) 1 → σ z ∈ Ioo (0 : I) 1 := fun {z} hz => by
      constructor
      · rw [← unitInterval.symm_one, unitInterval.symm_lt_symm]
        exact hz.2
      · rw [← unitInterval.symm_zero, unitInterval.symm_lt_symm]
        exact hz.1
    simpa using h.inj (hm hx) (hm hy) he
  img := by
    rw [← h.img, image_comp]
    congr 1
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      constructor
      · rw [← unitInterval.symm_one, unitInterval.symm_lt_symm]
        exact hy.2
      · rw [← unitInterval.symm_zero, unitInterval.symm_lt_symm]
        exact hy.1
    · intro hz
      refine ⟨σ z, ⟨?_, ?_⟩, by simp⟩
      · rw [← unitInterval.symm_one, unitInterval.symm_lt_symm]
        exact hz.2
      · rw [← unitInterval.symm_zero, unitInterval.symm_lt_symm]
        exact hz.1
variable {H : Drawing S} {f : Set S} {γ : I → S}
theorem EdgeParam.mem_edge (h : EdgeParam H f γ) {y : I} (h0 : 0 < y) (h1 : y < 1) : γ y ∈ f :=
  h.img ▸ mem_image_of_mem γ ⟨h0, h1⟩
theorem EdgeParam.not_V (h : EdgeParam H f γ) (hf : f ∈ H.E) {y : I} (h0 : 0 < y) (h1 : y < 1) : γ y ∉ H.V :=
  (hf.2.1 (h.mem_edge h0 h1)).2
theorem EdgeParam.pos_of_ne (h : EdgeParam H f γ) (hf : f ∈ H.E) {y : I} (hy : γ y ∉ H.V) : 0 < y ∧ y < 1 := by
  constructor
  · rw [unitInterval.pos_iff_ne_zero]
    rintro rfl
    exact hy h.mem0
  · rw [unitInterval.lt_one_iff_ne_one]
    rintro rfl
    exact hy h.mem1
theorem EdgeParam.injOn_Ico (h : EdgeParam H f γ) (hf : f ∈ H.E) {τ : I} (hτ : τ < 1) : InjOn γ (Icc 0 τ) := by
  have hcase : ∀ {y : I}, y ∈ Icc 0 τ → y ≠ 0 → y ∈ Ioo (0 : I) 1 := fun {y} hy h0 =>
    ⟨unitInterval.pos_iff_ne_zero.mpr h0, hy.2.trans_lt hτ⟩
  intro x hx y hy he
  by_cases hx0 : x = 0
  · by_cases hy0 : y = 0
    · rw [hx0, hy0]
    · have := hcase hy hy0
      rw [hx0] at he
      exact absurd h.mem0 (he ▸ h.not_V hf this.1 this.2)
  · by_cases hy0 : y = 0
    · have := hcase hx hx0
      rw [hy0] at he
      exact absurd h.mem0 (he.symm ▸ h.not_V hf this.1 this.2)
    · exact h.inj (hcase hx hx0) (hcase hy hy0) he
theorem EdgeParam.line [T2Space S] (h : EdgeParam H f γ) (hf : f ∈ H.E) {τ : I} (h0 : 0 < τ) (h1 : τ < 1) :
    IsLineWithEnds (γ '' Icc 0 τ) (γ 0) (γ τ) := by
  have ha : IsArcMap (subArc γ 0 τ) := by
    refine ⟨h.cont.comp (continuous_lerpI _ _), ?_⟩
    intro x y he
    have hm : ∀ z, lerpI 0 τ z ∈ Icc 0 τ := fun z => by
      rw [← range_lerpI h0.le]
      exact mem_range_self z
    exact lerpI_injective h0.ne (h.injOn_Ico hf h1 (hm x) (hm y) he)
  have := isLineWithEnds_range_of_arc ha
  rwa [range_subArc _ h0.le, subArc_zero, subArc_one] at this
theorem EdgeParam.isPathConnected_Ioo (h : EdgeParam H f γ) {τ : I} (h0 : 0 < τ) : IsPathConnected (γ '' Ioo 0 τ) := by
  have hc : Continuous fun x : ℝ => γ (projIcc 0 1 zero_le_one x) := h.cont.comp continuous_projIcc
  have hconv : IsPathConnected (Ioo (0 : ℝ) τ.1) := (convex_Ioo _ _).isPathConnected (nonempty_Ioo.mpr h0)
  have himg := hconv.image hc
  convert himg using 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.1, ⟨hy.1, hy.2⟩, ?_⟩
    change γ (projIcc 0 1 zero_le_one y.1) = _
    rw [projIcc_val]
  · rintro ⟨y, hy, rfl⟩
    have hmem : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le.trans τ.2.2⟩
    refine ⟨⟨y, hmem⟩, ⟨hy.1, hy.2⟩, ?_⟩
    change _ = γ (projIcc 0 1 zero_le_one y)
    rw [projIcc_of_mem zero_le_one hmem]
theorem EdgeParam.closure_Ioo [T2Space S] (h : EdgeParam H f γ) {τ : I} (h0 : 0 < τ) : closure (γ '' Ioo 0 τ) = γ '' Icc 0 τ := by
  apply Subset.antisymm
  · exact closure_minimal (image_mono Ioo_subset_Icc_self) (isCompact_Icc.image h.cont).isClosed
  · rw [← _root_.closure_Ioo h0.ne]
    exact image_closure_subset_closure_image h.cont
variable {β : Set S × Bool → I → S} {τ : Set S × Bool → I}
variable [T2Space S]
noncomputable def quarter₂ : I := ⟨1 / 2, by norm_num, by norm_num⟩
end GraphMinor.GM07
end
section
namespace GraphMinor.GM07
open Set Topology Metric Function GraphMinor.Surface GraphMinor.GM11
variable {T : Type} [TopologicalSpace T] [T2Space T] {H : Drawing T} {f : Set T} {γ : unitInterval → T}
theorem EdgeParam.arc_of_preconnected (h : EdgeParam H f γ) (hf : f ∈ H.E) {C : Set T} (hC : IsPreconnected C) (hsub : C ⊆ range γ) (h0 : γ 0 ∈ C) {τ : unitInterval} (hτ0 : 0 < τ)
    (hτ1 : τ < 1) (hy : γ τ ∈ C) : γ '' Icc 0 τ ⊆ C ∨ γ '' Icc τ 1 ⊆ C := by
  by_contra hn
  push Not at hn
  obtain ⟨hn1, hn2⟩ := hn
  obtain ⟨_, ⟨a, ha, rfl⟩, haC⟩ := not_subset.mp hn1
  obtain ⟨_, ⟨b, hb, rfl⟩, hbC⟩ := not_subset.mp hn2
  have hat : a < τ := lt_of_le_of_ne ha.2 fun e => haC (e ▸ hy)
  have htb : τ < b := lt_of_le_of_ne hb.1 fun e => hbC (e ▸ hy)
  have hcl : ∀ u v : unitInterval, IsClosed (γ '' Icc u v) := fun u v => (isCompact_Icc.image h.cont).isClosed
  have hcov : C ⊆ γ '' Icc a b ∪ (γ '' Icc 0 a ∪ γ '' Icc b 1) := fun x hx => by
    obtain ⟨z, rfl⟩ := hsub hx
    by_cases h1 : z ≤ a
    · exact .inr (.inl ⟨z, ⟨unitInterval.nonneg z, h1⟩, rfl⟩)
    by_cases h2 : b ≤ z
    · exact .inr (.inr ⟨z, ⟨h2, unitInterval.le_one z⟩, rfl⟩)
    · exact .inl ⟨z, ⟨le_of_not_ge h1, le_of_not_ge h2⟩, rfl⟩
  obtain ⟨z, hz, ⟨p, hp, rfl⟩, hz2⟩ := isPreconnected_closed_iff.mp hC _ _ (hcl a b) ((hcl 0 a).union (hcl b 1)) hcov
    ⟨_, hy, τ, ⟨hat.le, htb.le⟩, rfl⟩ ⟨_, h0, .inl ⟨0, ⟨le_rfl, unitInterval.nonneg a⟩, rfl⟩⟩
  have hpa : a < p := lt_of_le_of_ne hp.1 fun e => haC (e ▸ hz)
  have hpb : p < b := lt_of_le_of_ne hp.2 fun e => hbC (e ▸ hz)
  have hp0 : 0 < p := lt_of_le_of_lt (unitInterval.nonneg a) hpa
  have hp1 : p < 1 := lt_of_lt_of_le hpb (unitInterval.le_one b)
  have hq : ∃ q, γ q = γ p ∧ (q ≤ a ∨ b ≤ q) := by
    rcases hz2 with ⟨q, hq, he⟩ | ⟨q, hq, he⟩
    · exact ⟨q, he, .inl hq.2⟩
    · exact ⟨q, he, .inr hq.1⟩
  obtain ⟨q, he, hqc⟩ := hq
  have hqV := (h.pos_of_ne hf (y := q) (he ▸ h.not_V hf hp0 hp1))
  have := h.inj ⟨hqV.1, hqV.2⟩ ⟨hp0, hp1⟩ he
  subst this
  rcases hqc with h1 | h1
  · exact absurd h1 (not_le.mpr hpa)
  · exact absurd h1 (not_le.mpr hpb)
theorem exists_first_exit {R : Set T} {γ : unitInterval → T} (hc : Continuous γ) (hR : IsClosedDisc R) (hint : IsOpen (discInt R)) (h0 : γ 0 ∈ discInt R) {z : unitInterval} (hz : γ z ∉ R) :
    ∃ s, 0 < s ∧ s < z ∧ γ s ∈ discBd R ∧ ∀ τ < s, γ τ ∈ discInt R := by
  have hA : IsClosed {τ | γ τ ∉ discInt R} := (hint.preimage hc).isClosed_compl
  have hzA : z ∈ {τ | γ τ ∉ discInt R} := fun h => hz h.1
  obtain ⟨s, hs, hl⟩ := hA.isCompact.exists_isLeast ⟨z, hzA⟩
  have h0s : 0 < s := unitInterval.pos_iff_ne_zero.mpr fun e => hs (e ▸ h0)
  have hpre : ∀ τ < s, γ τ ∈ discInt R := fun τ hτ => by
    by_contra hn
    exact absurd (hl hn) (not_le.mpr hτ)
  have hsR : γ s ∈ R := by
    have h1 : s ∈ closure (Iio s) := by
      have hne : (Iio s).Nonempty := ⟨0, h0s⟩
      rw [closure_Iio' hne]
      exact le_refl s
    have h2 := image_closure_subset_closure_image hc ⟨s, h1, rfl⟩
    refine closure_minimal ?_ hR.isClosed h2
    rintro _ ⟨τ, hτ, rfl⟩
    exact (hpre τ hτ).1
  refine ⟨s, h0s, lt_of_le_of_ne (hl hzA) fun e => hz (e ▸ hsR), ?_, hpre⟩
  by_contra hn
  exact hs ⟨hsR, hn⟩
theorem EdgeParam.no_return (h : EdgeParam H f γ) (hf : f ∈ H.E) {R : Set T} (hstar : ∀ y ∈ R ∩ range γ, ∃ C, IsPreconnected C ∧ C ⊆ range γ ∧ y ∈ C ∧ γ 0 ∈ C ∧ C \ {y} ⊆ discInt R)
    {s t : unitInterval} (hs : 0 < s) (hsb : γ s ∈ discBd R) (hend : γ 1 ∉ R ∨ t < 1 ∧ γ t ∈ discBd R) {τ : unitInterval} (hsτ : s < τ) (hτt : τ < t) : γ τ ∉ R := by
  intro hy
  have hτ0 : 0 < τ := hs.trans hsτ
  have hτ1 : τ < 1 := lt_of_lt_of_le hτt (unitInterval.le_one t)
  have hbad : ∀ q, 0 < q → q < 1 → q ≠ τ → γ q ≠ γ τ := fun q h1 h2 h3 he => h3 (h.inj ⟨h1, h2⟩ ⟨hτ0, hτ1⟩ he)
  have hnotbd : ∀ x, x ∈ discInt R → x ∉ discBd R := fun x h1 => h1.2
  obtain ⟨C, hC, hsub, hyC, h0, hin⟩ := hstar _ ⟨hy, mem_range_self τ⟩
  have hs1 : s < 1 := hsτ.trans hτ1
  rcases h.arc_of_preconnected hf hC hsub h0 hτ0 hτ1 hyC with h1 | h1
  · exact hnotbd _ (hin ⟨h1 ⟨s, ⟨hs.le, hsτ.le⟩, rfl⟩, hbad s hs hs1 hsτ.ne⟩) hsb
  · rcases hend with h2 | ⟨h2, h3⟩
    · have h4 : γ 1 ≠ γ τ := fun e => h.not_V hf hτ0 hτ1 (e ▸ h.mem1)
      exact h2 (hin ⟨h1 ⟨1, ⟨hτ1.le, le_rfl⟩, rfl⟩, h4⟩).1
    · have ht0 := hτ0.trans hτt
      exact hnotbd _ (hin ⟨h1 ⟨t, ⟨hτt.le, unitInterval.le_one t⟩, rfl⟩, hbad t ht0 h2 hτt.ne'⟩) h3
theorem EdgeParam.line_Icc (h : EdgeParam H f γ) (hf : f ∈ H.E) {s t : unitInterval} (hs : 0 < s) (hst : s < t) : IsLineWithEnds (γ '' Icc s t) (γ s) (γ t) := by
  have ha : IsArcMap (subArc γ s t) := by
    refine ⟨h.cont.comp (continuous_lerpI _ _), ?_⟩
    intro x y he
    have hm : ∀ z, lerpI s t z ∈ Icc s t := fun z => by
      rw [← range_lerpI hst.le]
      exact mem_range_self z
    have hin : ∀ q ∈ Icc s t, q < 1 ∨ q = 1 := fun q _ => lt_or_eq_of_le (unitInterval.le_one q)
    refine lerpI_injective hst.ne ?_
    replace he : γ (lerpI s t x) = γ (lerpI s t y) := he
    have hx := hm x
    have hy := hm y
    have hs0 : ∀ q ∈ Icc s t, 0 < q := fun q hq => hs.trans_le hq.1
    rcases hin _ hx with h1 | h1
    · rcases hin _ hy with h2 | h2
      · exact h.inj ⟨hs0 _ hx, h1⟩ ⟨hs0 _ hy, h2⟩ he
      · rw [h2] at he
        exact absurd h.mem1 (he ▸ h.not_V hf (hs0 _ hx) h1)
    · rcases hin _ hy with h2 | h2
      · rw [h1] at he
        exact absurd h.mem1 (he.symm ▸ h.not_V hf (hs0 _ hy) h2)
      · rw [h1, h2]
  have := isLineWithEnds_range_of_arc ha
  rwa [range_subArc _ hst.le, subArc_zero, subArc_one] at this
theorem exists_star_chord {C R : Set T} {v z : T} (hC : IsOArc C) (hv : v ∈ C) (hR : IsClosedDisc R) (hint : IsOpen (discInt R)) (hvR : v ∈ discInt R) (hz : z ∈ C) (hzR : z ∉ R)
    (hstar : ∀ y ∈ R ∩ C, ∃ C', IsPreconnected C' ∧ C' ⊆ C ∧ y ∈ C' ∧ v ∈ C' ∧ C' \ {y} ⊆ discInt R) :
    ∃ F y₁ y₂, IsLineWithEnds F y₁ y₂ ∧ y₁ ≠ y₂ ∧ F ⊆ R ∧ F ∩ discBd R = {y₁, y₂} ∧ R ∩ C = F ∧ v ∈ F := by
  obtain ⟨ι, hιc, h0, h1, hi0, hi1, him⟩ := hC.exists_iota hv
  obtain ⟨D, hDU, hDV⟩ := exists_loop_drawing hC hv
  set γ : unitInterval → T := fun t => ι t with hγdef
  have hvD : v ∈ D.V := hDV ▸ mem_singleton v
  have hIoo : γ '' Ioo 0 1 = C \ {v} := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      have h2 : (0 : ℝ) < t := ht.1
      have h3 : (t : ℝ) < 1 := ht.2
      refine ⟨him ▸ mem_image_of_mem ι ⟨h2.le, h3⟩, fun e => ?_⟩
      have h4 : ι t = ι 0 := by rw [h0]; exact e
      exact h2.ne' (hi0 ⟨h2.le, h3⟩ ⟨le_rfl, one_pos⟩ h4)
    · rintro ⟨hx, hxv⟩
      rw [← him] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      have hr0 : 0 < r := lt_of_le_of_ne hr.1 fun e => hxv (by rw [← e]; exact h0)
      exact ⟨⟨r, hr.1, hr.2.le⟩, ⟨hr0, hr.2⟩, rfl⟩
  have hγ : EdgeParam D (C \ {v}) γ := by
    refine ⟨hιc.comp continuous_subtype_val, ?_, ?_, ?_, hIoo⟩
    · change ι 0 ∈ D.V
      rwa [h0]
    · change ι 1 ∈ D.V
      rwa [h1]
    · intro a ha b hb he
      have ha0 : (0 : ℝ) ≤ a := a.2.1
      have hb0 : (0 : ℝ) ≤ b := b.2.1
      exact Subtype.ext (hi0 ⟨ha0, ha.2⟩ ⟨hb0, hb.2⟩ he)
  have hf : C \ {v} ∈ D.E := by
    have hpc : IsPathConnected (C \ {v}) := by
      rw [← hIoo]
      exact hγ.isPathConnected_Ioo zero_lt_one
    have hE : D.U \ D.V = C \ {v} := by rw [hDU, hDV]
    change C \ {v} ∈ arcComponentsIn (D.U \ D.V)
    rw [hE]
    exact ⟨hpc.nonempty, Subset.rfl, hpc, fun E h1 _ h3 => Subset.antisymm h1 h3⟩
  have hrange : range γ = C := by
    apply Subset.antisymm
    · rintro _ ⟨t, rfl⟩
      by_cases h2 : t = 1
      · subst h2
        change ι 1 ∈ C
        rwa [h1]
      · exact him ▸ mem_image_of_mem ι ⟨t.2.1, lt_of_le_of_ne t.2.2 fun e => h2 (Subtype.ext e)⟩
    · intro x hx
      rw [← him] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      exact ⟨⟨r, hr.1, hr.2.le⟩, rfl⟩
  have hv0 : γ 0 = v := h0
  have hv1 : γ 1 = v := h1
  obtain ⟨m, rfl⟩ : ∃ m, γ m = z := by
    have : z ∈ range γ := hrange ▸ hz
    exact this
  have hmv : γ m ∉ D.V := fun h => by
    rw [hDV] at h
    exact hzR (h ▸ hvR.1)
  obtain ⟨hm0, hm1⟩ := hγ.pos_of_ne hf hmv
  obtain ⟨s, hs0, hsm, hsb, hspre⟩ := exists_first_exit hγ.cont hR hint (hv0.symm ▸ hvR) hzR
  have hγ' := hγ.rev
  have hσ : ∀ x : unitInterval, (γ ∘ unitInterval.symm) (unitInterval.symm x) = γ x := fun x => by simp
  obtain ⟨t', ht0, htm, htb, htpre⟩ := exists_first_exit (z := unitInterval.symm m) hγ'.cont hR hint (by simpa [hv1] using hvR) (by simpa using hzR)
  set t := unitInterval.symm t' with ht
  have hγt : γ t = (γ ∘ unitInterval.symm) t' := rfl
  have hmt : m < t := by
    have := unitInterval.symm_lt_symm.mpr htm
    simpa [ht] using this
  have ht1 : t < 1 := by
    have := unitInterval.symm_lt_symm.mpr ht0
    simpa [ht] using this
  have hs1 : s < 1 := hsm.trans hm1
  have hst : s < t := hsm.trans hmt
  have hL₁ := hγ.line hf hs0 hs1
  have ht'1 : t' < 1 := htm.trans_le (unitInterval.le_one _)
  have hL₂ := hγ'.line hf ht0 ht'1
  rw [hv0] at hL₁
  have hv' : (γ ∘ unitInterval.symm) 0 = v := by simpa using hv1
  rw [hv'] at hL₂
  have hL₂eq : (γ ∘ unitInterval.symm) '' Icc 0 t' = γ '' Icc t 1 := by
    ext x
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨unitInterval.symm r, ⟨?_, unitInterval.le_one _⟩, rfl⟩
      exact unitInterval.symm_le_symm.mpr hr.2
    · rintro ⟨r, hr, rfl⟩
      refine ⟨unitInterval.symm r, ⟨unitInterval.nonneg _, ?_⟩, by simp⟩
      have := unitInterval.symm_le_symm.mpr hr.1
      simpa [ht] using this
  rw [hL₂eq] at hL₂
  have hmeet : γ '' Icc 0 s ∩ γ '' Icc t 1 = {v} := by
    apply Subset.antisymm
    · rintro _ ⟨⟨a, ha, rfl⟩, b, hb, he⟩
      have hat : a < b := lt_of_le_of_lt ha.2 (hst.trans_le hb.1)
      by_cases ha0 : a = 0
      · rw [ha0]; exact hv0
      by_cases hb1 : b = 1
      · have h2 : 0 < a := unitInterval.pos_iff_ne_zero.mpr ha0
        rw [hb1] at he
        exact absurd hγ.mem1 (he ▸ hγ.not_V hf h2 (ha.2.trans_lt hs1))
      · exact absurd (hγ.inj ⟨unitInterval.pos_iff_ne_zero.mpr ha0, ha.2.trans_lt hs1⟩ ⟨lt_of_le_of_lt (unitInterval.nonneg a) hat, unitInterval.lt_one_iff_ne_one.mpr hb1⟩ he.symm) hat.ne
    · rintro x rfl
      exact ⟨⟨0, ⟨le_rfl, hs0.le⟩, hv0⟩, 1, ⟨ht1.le, le_rfl⟩, hv1⟩
  have hsint : ∀ a ∈ Icc 0 s, γ a ∈ R := fun a ha => by
    rcases ha.2.lt_or_eq with h | rfl
    · exact (hspre a h).1
    · exact GM11.discBd_subset R hsb
  have htb' : γ t ∈ discBd R := htb
  have htint : ∀ a ∈ Icc t 1, γ a ∈ R := fun a ha => by
    have h2 : unitInterval.symm a ≤ t' := by
      have := unitInterval.symm_le_symm.mpr ha.1
      simpa [ht] using this
    have h3 : γ a = (γ ∘ unitInterval.symm) (unitInterval.symm a) := by simp
    rcases h2.lt_or_eq with h | h
    · rw [h3]
      exact (htpre _ h).1
    · rw [h3, h]
      exact GM11.discBd_subset R htb
  refine ⟨γ '' Icc 0 s ∪ γ '' Icc t 1, γ s, γ t, GM11.IsLineWithEnds.union hL₁ hL₂ hmeet, fun e => hst.ne (hγ.inj ⟨hs0, hs1⟩ ⟨hs0.trans hst, ht1⟩ e), ?_, ?_, ?_, .inl ⟨0, ⟨le_rfl, hs0.le⟩, hv0⟩⟩
  · exact union_subset (image_subset_iff.mpr hsint) (image_subset_iff.mpr htint)
  · apply Subset.antisymm
    · rintro x ⟨⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩, hb⟩
      · rcases ha.2.lt_or_eq with h | rfl
        · exact absurd hb (hspre a h).2
        · exact .inl rfl
      · rcases ha.1.lt_or_eq with h | rfl
        · have h2 : unitInterval.symm a < t' := by
            have := unitInterval.symm_lt_symm.mpr h
            simpa [ht] using this
          have h3 := htpre _ h2
          simp only [comp_apply, unitInterval.symm_symm] at h3
          exact absurd hb h3.2
        · exact .inr rfl
    · rintro x (rfl | rfl)
      · exact ⟨.inl ⟨s, ⟨hs0.le, le_rfl⟩, rfl⟩, hsb⟩
      · exact ⟨.inr ⟨t, ⟨le_rfl, ht1.le⟩, rfl⟩, htb⟩
  · apply Subset.antisymm
    · rintro x ⟨hx, hxC⟩
      rw [← hrange] at hxC
      obtain ⟨τ, rfl⟩ := hxC
      by_cases h2 : τ ≤ s
      · exact .inl ⟨τ, ⟨unitInterval.nonneg τ, h2⟩, rfl⟩
      by_cases h3 : t ≤ τ
      · exact .inr ⟨τ, ⟨h3, unitInterval.le_one τ⟩, rfl⟩
      · exact absurd hx (hγ.no_return hf (fun y hy => by
          obtain ⟨C', h4, h5, h6, h7, h8⟩ := hstar y ⟨hy.1, hrange ▸ hy.2⟩
          exact ⟨C', h4, hrange.symm ▸ h5, h6, hv0.symm ▸ h7, h8⟩) hs0 hsb (.inr ⟨ht1, htb'⟩) (not_le.mp h2) (not_le.mp h3))
    · rintro x (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · exact ⟨hsint a ha, hrange ▸ mem_range_self a⟩
      · exact ⟨htint a ha, hrange ▸ mem_range_self a⟩
theorem exists_half_union (hS : IsClosedSurface T) {B R F : Set T} {y₁ y₂ v : T} (hB : IsClosedDisc B) (hR : IsClosedDisc R) (hF : IsLineWithEnds F y₁ y₂) (hne : y₁ ≠ y₂) (hFR : F ⊆ R)
    (hb : F ∩ discBd R = {y₁, y₂}) (hRB : R ∩ discBd B = F) (hv : v ∈ F) (hvR : v ∈ discInt R) :
    IsClosedDisc (B ∪ R) ∧ discBd (B ∪ R) ⊆ discBd B ∪ discBd R ∧ Disjoint (discBd (B ∪ R)) (discInt R) ∧ discBd B \ R ⊆ discBd (B ∪ R) ∧ discBd R \ B ⊆ discBd (B ∪ R) := by
  have hman : ∀ x : T, IsManifoldPoint x := fun x => (hS.2.2 x).isManifoldPoint
  have hfr := IsClosedDisc.frontier_eq_discBd hS hB
  have hBc := hB.isClosed
  have hFB : F ⊆ discBd B := hRB ▸ inter_subset_right
  have hvB : v ∈ discBd B := hFB hv
  have hint := hR.isOpen_discInt hman
  have hintB := hB.isOpen_discInt hman
  obtain ⟨Δ₁, Δ₂, A₁, A₂, l₁, l₂, hun, hin, d₁, d₂, hcup, hcap, b₁, b₂, p₁, p₂⟩ := disc_split hR hFR hne hF hb
  obtain ⟨p, hpR, hpB⟩ : ∃ p ∈ discInt R, p ∉ B := by
    have h1 : v ∈ closure Bᶜ := by
      have : v ∈ frontier B := hfr ▸ hvB
      rw [frontier_eq_closure_inter_closure] at this
      exact this.2
    obtain ⟨p, h2, h3⟩ := mem_closure_iff.mp h1 _ hint hvR
    exact ⟨p, h2, h3⟩
  obtain ⟨q, hqR, hqB⟩ : ∃ q ∈ discInt R, q ∈ discInt B := by
    obtain ⟨q, h2, h3⟩ := mem_closure_iff.mp (hB.subset_closure_discInt (GM11.discBd_subset B hvB)) _ hint hvR
    exact ⟨q, h2, h3⟩
  have hqIn : q ∈ interior B := interior_maximal (fun x hx => hx.1) hintB hqB
  have hside : ∀ {E : Set T}, IsPreconnected (E \ F) → E ⊆ R → E \ F ⊆ interior B ∨ E \ F ⊆ Bᶜ := fun {E} h1 h2 => by
    refine inside_or_outside h1 hBc (disjoint_left.mpr fun x hx hxf => ?_)
    rw [hfr] at hxf
    exact hx.2 (hRB ▸ ⟨h2 hx.1, hxf⟩)
  wlog hpΔ : p ∈ Δ₁ generalizing Δ₁ Δ₂ A₁ A₂
  · have hp2 : p ∈ Δ₂ := by
      have : p ∈ Δ₁ ∪ Δ₂ := hcup ▸ hpR.1
      exact this.resolve_left hpΔ
    exact this Δ₂ Δ₁ A₂ A₁ l₂ l₁ (by rw [union_comm]; exact hun) (by rw [inter_comm]; exact hin) d₂ d₁ (by rw [union_comm]; exact hcup) (by rw [inter_comm]; exact hcap) b₂ b₁ p₂ p₁ hp2
  have hsub₁ : Δ₁ ⊆ R := hcup ▸ subset_union_left
  have hsub₂ : Δ₂ ⊆ R := hcup ▸ subset_union_right
  have hqF : q ∉ F := fun h => (hqB.2 (hFB h))
  have hs₁ : Δ₁ \ F ⊆ Bᶜ := by
    rcases hside p₁ hsub₁ with h | h
    · exact absurd (interior_subset (h ⟨hpΔ, fun hf => hpB (GM11.discBd_subset B (hFB hf))⟩)) hpB
    · exact h
  have hqΔ₂ : q ∈ Δ₂ := by
    have : q ∈ Δ₁ ∪ Δ₂ := hcup ▸ hqR.1
    refine this.resolve_left fun h => hs₁ ⟨h, hqF⟩ hqB.1
  have hs₂ : Δ₂ \ F ⊆ interior B := by
    rcases hside p₂ hsub₂ with h | h
    · exact h
    · exact absurd hqB.1 (h ⟨hqΔ₂, hqF⟩)
  have hΔ₂B : Δ₂ ⊆ B := fun x hx => by
    by_cases h : x ∈ F
    · exact GM11.discBd_subset B (hFB h)
    · exact interior_subset (hs₂ ⟨hx, h⟩)
  have hFΔ₁ : F ⊆ discBd Δ₁ := b₁ ▸ subset_union_right
  have hcapB : B ∩ Δ₁ = F := by
    apply Subset.antisymm
    · rintro x ⟨h1, h2⟩
      by_contra hn
      exact hs₁ ⟨h2, hn⟩ h1
    · exact fun x hx => ⟨GM11.discBd_subset B (hFB hx), GM11.discBd_subset Δ₁ (hFΔ₁ hx)⟩
  obtain ⟨hd, hbd⟩ := disc_union B Δ₁ F y₁ y₂ hB d₁ hF hcapB hFB hFΔ₁
  have hBR : B ∪ R = B ∪ Δ₁ := by
    rw [← hcup]
    apply Subset.antisymm
    · exact union_subset subset_union_left (union_subset subset_union_right (hΔ₂B.trans subset_union_left))
    · exact union_subset_union_right _ subset_union_left
  rw [hBR]
  have hA₁ : A₁ ⊆ discBd R := hun ▸ subset_union_left
  have hends : ∀ x ∈ F, x ∉ F \ {y₁, y₂} → x ∈ discBd R := fun x hx h => by
    have h2 : x ∈ ({y₁, y₂} : Set T) := by
      by_contra hn
      exact h ⟨hx, hn⟩
    exact (hb.ge h2).2
  refine ⟨hd, ?_, ?_, ?_, ?_⟩
  · rw [hbd, b₁]
    rintro x ⟨h | h | h, -⟩
    · exact .inl h
    · exact .inr (hA₁ h)
    · exact .inl (hFB h)
  · refine disjoint_left.mpr fun x hx hxR => hxR.2 ?_
    rw [hbd, b₁] at hx
    rcases hx with ⟨h | h | h, h2⟩
    · exact hends x (hRB ▸ ⟨hxR.1, h⟩) h2
    · exact hA₁ h
    · exact hends x h h2
  · rintro x ⟨h1, h2⟩
    rw [hbd]
    exact ⟨.inl h1, fun h => h2 (hFR h.1)⟩
  · rintro x ⟨h1, h2⟩
    rw [hbd, b₁]
    have hxF : x ∉ F := fun h => h2 (GM11.discBd_subset B (hFB h))
    rw [← hun] at h1
    rcases h1 with h | h
    · exact ⟨.inr (.inl h), fun h3 => hxF h3.1⟩
    · exact absurd (hΔ₂B (GM11.discBd_subset Δ₂ (b₂ ▸ .inl h))) h2
theorem exists_blob (hS : IsClosedSurface T) {B₀ : Set T} (hB₀ : IsClosedDisc B₀) {ι : Type} {R F : ι → Set T} {y₁ y₂ v : ι → T} (s : Finset ι)
    (hR : ∀ i ∈ s, IsClosedDisc (R i)) (hF : ∀ i ∈ s, IsLineWithEnds (F i) (y₁ i) (y₂ i)) (hne : ∀ i ∈ s, y₁ i ≠ y₂ i) (hFR : ∀ i ∈ s, F i ⊆ R i)
    (hb : ∀ i ∈ s, F i ∩ discBd (R i) = {y₁ i, y₂ i}) (hRB : ∀ i ∈ s, R i ∩ discBd B₀ = F i) (hv : ∀ i ∈ s, v i ∈ F i) (hvR : ∀ i ∈ s, v i ∈ discInt (R i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (R i) (R j)) :
    ∃ B, IsClosedDisc B ∧ B₀ ⊆ B ∧ (∀ i ∈ s, R i ⊆ B) ∧ B ⊆ B₀ ∪ ⋃ i ∈ s, R i ∧ discBd B ⊆ discBd B₀ ∪ ⋃ i ∈ s, discBd (R i) ∧ (∀ i ∈ s, Disjoint (discBd B) (discInt (R i))) ∧
      (∀ i ∈ s, discBd (R i) \ B₀ ⊆ discBd B) ∧ discBd B₀ \ (⋃ i ∈ s, R i) ⊆ discBd B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨B₀, hB₀, Subset.rfl, by simp, by simp, by simp, by simp, by simp, by simp⟩
  | insert i s his ih =>
  have hm : ∀ {j}, j ∈ s → j ∈ insert i s := fun {j} hj => Finset.mem_insert_of_mem hj
  have hi := Finset.mem_insert_self i s
  obtain ⟨B, hB, h1, h2, h3, h4, h5, h6, h7⟩ := ih (fun j hj => hR j (hm hj)) (fun j hj => hF j (hm hj)) (fun j hj => hne j (hm hj)) (fun j hj => hFR j (hm hj)) (fun j hj => hb j (hm hj))
    (fun j hj => hRB j (hm hj)) (fun j hj => hv j (hm hj)) (fun j hj => hvR j (hm hj)) (fun j hj k hk => hd j (hm hj) k (hm hk))
  have hdi : ∀ j ∈ s, Disjoint (R i) (R j) := fun j hj => hd i hi j (hm hj) fun e => his (e ▸ hj)
  have hoff : ∀ x ∈ R i, x ∉ ⋃ j ∈ s, R j := fun x hx h => by
    obtain ⟨j, hj, h8⟩ := mem_iUnion₂.mp h
    exact disjoint_left.mp (hdi j hj) hx h8
  have hRBi : R i ∩ discBd B = F i := by
    rw [← hRB i hi]
    apply Subset.antisymm
    · rintro x ⟨hx, hxb⟩
      rcases h4 hxb with h | h
      · exact ⟨hx, h⟩
      · obtain ⟨j, hj, h8⟩ := mem_iUnion₂.mp h
        exact absurd (GM11.discBd_subset _ h8) (disjoint_left.mp (hdi j hj) hx)
    · rintro x ⟨hx, hxb⟩
      exact ⟨hx, h7 ⟨hxb, hoff x hx⟩⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := exists_half_union hS hB (hR i hi) (hF i hi) (hne i hi) (hFR i hi) (hb i hi) hRBi (hv i hi) (hvR i hi)
  have hsplit : ∀ {P : ι → Set T} {x : T}, x ∈ ⋃ j ∈ insert i s, P j → x ∈ P i ∨ x ∈ ⋃ j ∈ s, P j := fun {P x} h => by
    obtain ⟨j, hj, h8⟩ := mem_iUnion₂.mp h
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact .inl h8
    · exact .inr (mem_iUnion₂.mpr ⟨j, hj, h8⟩)
  have hincl : ∀ {P : ι → Set T} {x : T}, x ∈ ⋃ j ∈ s, P j → x ∈ ⋃ j ∈ insert i s, P j := fun {P x} h => by
    obtain ⟨j, hj, h8⟩ := mem_iUnion₂.mp h
    exact mem_iUnion₂.mpr ⟨j, hm hj, h8⟩
  refine ⟨B ∪ R i, a1, h1.trans subset_union_left, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact subset_union_right
    · exact (h2 j hj).trans subset_union_left
  · rintro x (hx | hx)
    · rcases h3 hx with h | h
      · exact .inl h
      · exact .inr (hincl h)
    · exact .inr (mem_iUnion₂.mpr ⟨i, hi, hx⟩)
  · intro x hx
    rcases a2 hx with h | h
    · rcases h4 h with h' | h'
      · exact .inl h'
      · exact .inr (hincl h')
    · exact .inr (mem_iUnion₂.mpr ⟨i, hi, h⟩)
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact a3
    · refine disjoint_left.mpr fun x hx hxj => ?_
      rcases a2 hx with h | h
      · exact disjoint_left.mp (h5 j hj) h hxj
      · exact disjoint_left.mp (hdi j hj) (GM11.discBd_subset _ h) hxj.1
  · intro j hj x hx
    rcases Finset.mem_insert.mp hj with rfl | hj
    · refine a5 ⟨hx.1, fun h => ?_⟩
      rcases h3 h with h' | h'
      · exact hx.2 h'
      · exact hoff x (GM11.discBd_subset _ hx.1) h'
    · refine a4 ⟨h6 j hj hx, fun h => ?_⟩
      exact disjoint_left.mp (hdi j hj) h (GM11.discBd_subset _ hx.1)
  · rintro x ⟨hx, hn⟩
    refine a4 ⟨h7 ⟨hx, fun h => hn (hincl h)⟩, fun h => hn (mem_iUnion₂.mpr ⟨i, hi, h⟩)⟩
theorem not_reach_of_rank {N : Type} {par : N → Option N} {ρ : N → ℕ} (hρ : ∀ u v, par u = some v → ρ v < ρ u) (E : Set N) (i : N) (hi : i ∉ E) :
    ¬ Reach (fun u : N => (some u : Option N)) par E (some i) (par i) := by
  let Dsc : N → Prop := Relation.ReflTransGen (fun y z => par z = some y) i
  have hrank : ∀ {u : N}, Dsc u → ρ i ≤ ρ u := fun {u} h => by
    induction h with
    | refl => exact le_rfl
    | tail _ hstep ih => exact ih.trans (hρ _ _ hstep).le
  have hkey : ∀ x, Reach (fun u : N => (some u : Option N)) par E (some i) x → ∃ u, x = some u ∧ Dsc u := fun x h => by
    induction h with
    | refl => exact ⟨i, rfl, .refl⟩
    | tail _ hstep ih =>
      obtain ⟨u, rfl, hu⟩ := ih
      obtain ⟨j, hj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hstep
      · obtain rfl := Option.some.inj h1
        rcases Relation.ReflTransGen.cases_tail hu with h3 | ⟨z, hz, h4⟩
        · exact absurd (h3 ▸ hj) hi
        · exact ⟨z, h2 ▸ h4, hz⟩
      · exact ⟨j, h1.symm, hu.tail h2⟩
  intro h
  rcases hp : par i with _ | v
  · obtain ⟨u, h1, -⟩ := hkey _ h
    rw [hp] at h1
    exact absurd h1 (by simp)
  · obtain ⟨u, h1, h2⟩ := hkey _ h
    rw [hp] at h1
    obtain rfl := Option.some.inj h1
    exact absurd (hρ _ _ hp) (not_lt.mpr (hrank h2))
theorem exists_disc_of_tree (hS : IsClosedSurface T) (hsph : IsSphere T) {N : Type} [Finite N] {c₀ : Option N → Set T} {L : N → Set T} {p q : N → T} {par : N → Option N} {ρ : N → ℕ}
    (hd : ∀ n, IsClosedDisc (c₀ n)) (hdj : ∀ m n, m ≠ n → Disjoint (c₀ m) (c₀ n)) (hρ : ∀ u v, par u = some v → ρ v < ρ u) (hL : ∀ u, IsLineWithEnds (L u) (p u) (q u))
    (hp : ∀ u, p u ∈ discBd (c₀ (some u))) (hq : ∀ u, q u ∈ discBd (c₀ (par u))) (hLc : ∀ u n, L u ∩ c₀ n ⊆ {p u, q u}) (hLL : ∀ u v, u ≠ v → Disjoint (L u) (L v))
    {ι : Type} (s : Finset ι) (ℓ : ι → Set T) (a b : ι → T) {X Y Y₀ : Set T} (hY₀ : IsPreconnected Y₀) (hY₀n : Y₀.Nonempty) (hXY : Disjoint X Y₀) (hYc : IsClosed Y) (hY₀Y : Y₀ ⊆ Y)
    (hLY : ∀ u, Disjoint (L u) Y) (hLℓ : ∀ u, ∀ i ∈ s, Disjoint (L u) (ℓ i)) (hcY₀ : ∀ n, Disjoint Y₀ (c₀ n)) (hbY : ∀ n, discBd (c₀ n) ∩ Y ⊆ X)
    (hline : ∀ i ∈ s, IsLineWithEnds (ℓ i) (a i) (b i)) (hne : ∀ i ∈ s, a i ≠ b i) (haX : ∀ i ∈ s, a i ∉ X) (ha : ∀ i ∈ s, ∃ n, a i ∈ discBd (c₀ n))
    (hb : ∀ i ∈ s, (∃ n, b i ∈ discBd (c₀ n)) ∨ b i ∈ X ∧ ∀ n, b i ∉ c₀ n) (hin : ∀ i ∈ s, ∀ n, ℓ i ∩ c₀ n ⊆ {a i, b i}) (hinY : ∀ i ∈ s, ℓ i ∩ Y ⊆ X)
    (hmid : ∀ i ∈ s, Disjoint (ℓ i \ {a i, b i}) X) (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ℓ i ∩ ℓ j ⊆ X) :
    ∃ B, IsClosedDisc B ∧ (∀ n, c₀ n ⊆ B ∧ discInt (c₀ n) ⊆ discInt B) ∧ (∀ u, L u ⊆ discInt B) ∧ Disjoint Y₀ B ∧ discBd B ∩ Y ⊆ X ∧ ∀ i ∈ s, discBd B ∩ ℓ i ⊆ X := by
  classical
  have ht2 : T2Space T := hS.2.1
  have hman : ∀ x : T, IsManifoldPoint x := fun x => (hS.2.2 x).isManifoldPoint
  set Z : Set T := Y ∪ ⋃ i ∈ s, ℓ i with hZ
  have hZc : IsClosed Z := hYc.union (s.finite_toSet.isClosed_biUnion fun i hi => (hline i hi).isCompact.isClosed)
  have hℓZ : ∀ i ∈ s, ℓ i ⊆ Z := fun i hi x hx => .inr (mem_iUnion₂.mpr ⟨i, hi, hx⟩)
  have hLZ : ∀ u, Disjoint (L u) Z := fun u => disjoint_union_right.mpr ⟨hLY u, by
    refine disjoint_left.mpr fun x hx h => ?_
    obtain ⟨i, hi, h2⟩ := mem_iUnion₂.mp h
    exact disjoint_left.mp (hLℓ u i hi) hx h2⟩
  obtain ⟨c, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_forest_discs (V := Option N) (ι := N) hS (c₀ := c₀) (L := L) (p := p) (q := q) (a := some) (b := par) (Z := Z) hd hdj hL hp hq hLc
    (fun u v huv => hLL u v huv) hZc hLZ (fun E i hi => not_reach_of_rank hρ E i hi)
  have hone : ∀ n, c n = c none := by
    have hrk : ∀ (k : ℕ) (u : N), ρ u = k → c (some u) = c none := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
      intro u hu
      rw [(h4 u).2]
      rcases hp' : par u with _ | v
      · rfl
      · exact ih (ρ v) (hu ▸ hρ u v hp') v rfl
    intro n
    cases n with
    | none => rfl
    | some u => exact hrk _ u rfl
  set B := c none with hB
  have hBd : IsClosedDisc B := h1 none
  have hc₀ : ∀ n, c₀ n ⊆ B ∧ discInt (c₀ n) ⊆ discInt B := fun n => by
    have := h5 n
    rwa [hone n] at this
  have hZB : ∀ x, x ∈ Z → x ∈ B → ∃ n, x ∈ c₀ n := fun x hx hxB => by
    have h9 := h6 none ⟨hxB, hx⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp h9
    exact ⟨n, hn⟩
  have hbB : ∀ n, discBd (c₀ n) ∩ Z ⊆ discBd B := fun n => by
    have := h7 n
    rwa [hone n] at this
  have hbB' : ∀ x, x ∈ discBd B → x ∈ Z → ∃ n, x ∈ discBd (c₀ n) := fun x hx hxZ => by
    have h9 := h8 none ⟨hx, hxZ⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp h9
    exact ⟨n, hn⟩
  have hY₀B : Disjoint Y₀ B := disjoint_left.mpr fun x hx hxB => by
    obtain ⟨n, hn⟩ := hZB x (.inl (hY₀Y hx)) hxB
    exact disjoint_left.mp (hcY₀ n) hx hn
  have hbdY : discBd B ∩ Y ⊆ X := by
    rintro x ⟨hx, hy⟩
    obtain ⟨n, hn⟩ := hbB' x hx (.inl hy)
    exact hbY n ⟨hn, hy⟩
  obtain ⟨B', hB', hBB', hYB', hbY', hbl⟩ := exists_disc_absorbing hS hsph ℓ a b hY₀ hY₀n hXY s.card s rfl B Y hBd hYc hY₀Y hY₀B hbdY (fun i hi => by
    have hl := hline i hi
    refine ⟨hl, hne i hi, haX i hi, ?_, ?_, ?_, fun x hx => hinY i hi hx, hmid i hi⟩
    · obtain ⟨n, hn⟩ := ha i hi
      exact hbB n ⟨hn, hℓZ i hi hl.left_mem⟩
    · rcases hb i hi with ⟨n, hn⟩ | ⟨h9, h10⟩
      · exact .inl (hbB n ⟨hn, hℓZ i hi hl.right_mem⟩)
      · refine .inr ⟨h9, fun h11 => ?_⟩
        obtain ⟨n, hn⟩ := hZB _ (hℓZ i hi hl.right_mem) h11
        exact h10 n hn
    · rintro x ⟨hx, hxB⟩
      obtain ⟨n, hn⟩ := hZB x (hℓZ i hi hx) hxB
      exact hin i hi n ⟨hx, hn⟩) hpair
  refine ⟨B', hB', fun n => ⟨(hc₀ n).1.trans hBB', (hc₀ n).2.trans (discInt_mono hman hBd hBB')⟩, fun u => ?_, hYB', hbY', hbl⟩
  have := (h4 u).1
  rw [hone] at this
  exact this.trans (discInt_mono hman hBd hBB')
theorem EdgeParam.exists_cut (h : EdgeParam H f γ) (hf : f ∈ H.E) {K : Set T} {R : T → Set T} (hR : ∀ v ∈ K, IsClosedDisc (R v) ∧ v ∈ discInt (R v) ∧ IsOpen (discInt (R v)))
    (hstar : ∀ v ∈ K, ∀ y ∈ R v ∩ range γ, ∃ C, IsPreconnected C ∧ C ⊆ range γ ∧ y ∈ C ∧ v ∈ C ∧ C \ {y} ⊆ discInt (R v)) (h0 : γ 0 ∈ K) {m : unitInterval} (hm1 : m < 1) (hm : ∀ v ∈ K, γ m ∉ R v)
    (hoff : γ 1 ∉ K → ∀ v ∈ K, γ 1 ∉ R v) (hends : ∀ v ∈ K, (R v ∩ range γ).Nonempty → v = γ 0 ∨ v = γ 1) (hsep : γ 1 ≠ γ 0 → γ 1 ∈ K → γ 0 ∉ R (γ 1) ∧ γ 1 ∉ R (γ 0)) :
    ∃ s t, 0 < s ∧ s < m ∧ m < t ∧ γ s ∈ discBd (R (γ 0)) ∧ (∀ τ < s, γ τ ∈ discInt (R (γ 0))) ∧
      ((γ 1 ∈ K ∧ t < 1 ∧ γ t ∈ discBd (R (γ 1)) ∧ ∀ τ, t < τ → γ τ ∈ discInt (R (γ 1))) ∨ γ 1 ∉ K ∧ t = 1) ∧ ∀ v ∈ K, ∀ τ, s < τ → τ < t → γ τ ∉ R v := by
  obtain ⟨hd₀, hm₀, ho₀⟩ := hR _ h0
  obtain ⟨s, hs0, hsm, hsb, hspre⟩ := exists_first_exit h.cont hd₀ ho₀ hm₀ (hm _ h0)
  have hrev : ∀ x : unitInterval, (γ ∘ unitInterval.symm) (unitInterval.symm x) = γ x := fun x => by simp
  have hrange : range (γ ∘ unitInterval.symm) = range γ := by
    rw [range_comp, unitInterval.symm_bijective.surjective.range_eq, image_univ]
  have hγ1 : (γ ∘ unitInterval.symm) 0 = γ 1 := by simp
  have hγ0 : (γ ∘ unitInterval.symm) 1 = γ 0 := by simp
  have hex : ∃ t, m < t ∧ ((γ 1 ∈ K ∧ t < 1 ∧ γ t ∈ discBd (R (γ 1)) ∧ ∀ τ, t < τ → γ τ ∈ discInt (R (γ 1))) ∨ γ 1 ∉ K ∧ t = 1) := by
    by_cases h1 : γ 1 ∈ K
    · obtain ⟨hd₁, hm₁, ho₁⟩ := hR _ h1
      obtain ⟨t', ht0, htm, htb, htpre⟩ := exists_first_exit (z := unitInterval.symm m) h.rev.cont hd₁ ho₁ (by rwa [hγ1]) (by rw [hrev]; exact hm _ h1)
      refine ⟨unitInterval.symm t', ?_, .inl ⟨h1, ?_, htb, fun τ hτ => ?_⟩⟩
      · have := unitInterval.symm_lt_symm.mpr htm
        simpa using this
      · have := unitInterval.symm_lt_symm.mpr ht0
        simpa using this
      · have h3 : unitInterval.symm τ < t' := by
          have := unitInterval.symm_lt_symm.mpr hτ
          simpa using this
        have := htpre _ h3
        rwa [hrev] at this
    · exact ⟨1, hm1, .inr ⟨h1, rfl⟩⟩
  obtain ⟨t, hmt, hcase⟩ := hex
  refine ⟨s, t, hs0, hsm, hmt, hsb, hspre, hcase, fun v hv τ hsτ hτt hy => ?_⟩
  have hst : s < t := hsm.trans hmt
  have hrg : ((R v) ∩ range γ).Nonempty := ⟨_, hy, mem_range_self τ⟩
  have hgo : ∀ v ∈ K, ∀ y ∈ R v ∩ range (γ ∘ unitInterval.symm), ∃ C, IsPreconnected C ∧ C ⊆ range (γ ∘ unitInterval.symm) ∧ y ∈ C ∧ v ∈ C ∧ C \ {y} ⊆ discInt (R v) := by
    rw [hrange]
    exact hstar
  have hfirst : v = γ 0 → False := by
    rintro rfl
    refine h.no_return hf (hstar _ h0) hs0 hsb (t := t) ?_ hsτ hτt hy
    rcases hcase with ⟨h1, h2, h3, -⟩ | ⟨h1, -⟩
    · by_cases he : γ 1 = γ 0
      · exact .inr ⟨h2, he ▸ h3⟩
      · exact .inl (hsep he h1).2
    · exact .inl (hoff h1 _ h0)
  rcases hends v hv hrg with hv0 | hv1
  · exact hfirst hv0
  · subst hv1
    by_cases he : γ 1 = γ 0
    · exact hfirst he
    rcases hcase with ⟨h1, h2, h3, -⟩ | ⟨h1, -⟩
    · have h4 : unitInterval.symm t < unitInterval.symm τ := unitInterval.symm_lt_symm.mpr hτt
      have h5 : unitInterval.symm τ < unitInterval.symm s := unitInterval.symm_lt_symm.mpr hsτ
      have h6 : 0 < unitInterval.symm t := by
        have := unitInterval.symm_lt_symm.mpr h2
        simpa using this
      have hg := hgo _ hv
      rw [← hγ1] at hg h3 hy
      refine h.rev.no_return hf hg h6 (by rwa [hrev]) (t := unitInterval.symm s) (.inl ?_) h4 h5 (by rwa [hrev])
      rw [hγ0, hγ1]
      exact (hsep he h1).1
    · exact h1 hv
end GraphMinor.GM07
end
section
namespace GraphMinor.GM07
open Set Topology Metric Function GraphMinor.Surface GraphMinor.GM11
variable {T : Type} [TopologicalSpace T]
theorem exists_star_family (hS : IsClosedSurface T) (Γ : Drawing T) {K : Set T} (hK : K ⊆ Γ.V) {P : T → Set T} (hP : ∀ v ∈ K, IsClosed (P v)) (hvP : ∀ v ∈ K, v ∉ P v) :
    ∃ R : T → Set T, (∀ v ∈ K, IsStarDisc Γ v (R v) ∧ Disjoint (R v) (P v)) ∧ ∀ u ∈ K, ∀ v ∈ K, u ≠ v → Disjoint (R u) (R v) := by
  have ht2 : T2Space T := hS.2.1
  obtain ⟨Uo, hUo, hdU⟩ := (Γ.finite_V.subset hK).t2_separation
  have hex : ∀ v ∈ K, ∃ R, IsStarDisc Γ v R ∧ R ⊆ Uo v ∩ (P v)ᶜ := fun v hv =>
    exists_starDisc hS Γ (hK hv) ((hUo v).2.inter (hP v hv).isOpen_compl) ⟨(hUo v).1, hvP v hv⟩
  choose! R hR hsub using hex
  refine ⟨R, fun v hv => ⟨hR v hv, disjoint_left.mpr fun x hx h => (hsub v hv hx).2 h⟩, fun u hu v hv huv => ?_⟩
  exact (hdU hu hv huv).mono ((hsub u hu).trans inter_subset_left) ((hsub v hv).trans inter_subset_left)
variable [T2Space T] {H : Drawing T} {f : Set T} {γ : unitInterval → T}
theorem EdgeParam.closure_eq (h : EdgeParam H f γ) : closure f = range γ := by
  have h1 := h.closure_Ioo (τ := 1) zero_lt_one
  rw [h.img] at h1
  rw [h1, ← image_univ]
  congr 1
  ext t
  exact ⟨fun _ => trivial, fun _ => ⟨unitInterval.nonneg t, unitInterval.le_one t⟩⟩
theorem EdgeParam.exists_orient (hf : f ∈ H.E) {u : T} (hu : u ∈ closure f) (huV : u ∈ H.V) : ∃ γ, EdgeParam H f γ ∧ γ 0 = u := by
  obtain ⟨γ, h1, h2, h3, h4, h5⟩ := exists_edge_param H hf
  have hγ : EdgeParam H f γ := ⟨h1, h2, h3, h4, h5⟩
  rw [hγ.closure_eq] at hu
  obtain ⟨z, rfl⟩ := hu
  by_cases h0 : z = 0
  · exact ⟨γ, hγ, by rw [h0]⟩
  by_cases h6 : z = 1
  · exact ⟨_, hγ.rev, by simp [h6]⟩
  · exact absurd huV (hγ.not_V hf (unitInterval.pos_iff_ne_zero.mpr h0) (unitInterval.lt_one_iff_ne_one.mpr h6))
theorem isGammaNice_closure {Γ : Drawing T} {H : Drawing T} (hH : H.E ⊆ Γ.E) (hV : H.V ⊆ Γ.V) (hf : f ∈ H.E) (hγ : EdgeParam H f γ) : IsGammaNice Γ (closure f) := by
  refine ⟨insert f ((fun v => ({v} : Set T)) '' (closure f ∩ H.V)), ?_, ?_⟩
  · rintro _ (rfl | ⟨v, hv, rfl⟩)
    · exact .inl (.inr (hH hf))
    · exact .inl (.inl ⟨v, hV hv.2, rfl⟩)
  · apply Subset.antisymm
    · intro x hx
      rw [hγ.closure_eq] at hx
      obtain ⟨z, rfl⟩ := hx
      by_cases hv : γ z ∈ H.V
      · exact ⟨{γ z}, .inr ⟨γ z, ⟨hγ.closure_eq ▸ mem_range_self z, hv⟩, rfl⟩, rfl⟩
      · obtain ⟨h1, h2⟩ := hγ.pos_of_ne hf hv
        exact ⟨f, .inl rfl, hγ.mem_edge h1 h2⟩
    · rintro x ⟨_, (rfl | ⟨v, hv, rfl⟩), hx⟩
      · exact subset_closure hx
      · obtain rfl := hx
        exact hv.1
theorem isGammaNice_of_U {Γ D : Drawing T} (hE : D.E ⊆ Γ.E) (hV : D.V ⊆ Γ.V) : IsGammaNice Γ D.U := by
  refine ⟨D.E ∪ (fun v => ({v} : Set T)) '' D.V, ?_, ?_⟩
  · rintro _ (h | ⟨v, hv, rfl⟩)
    · exact .inl (.inr (hE h))
    · exact .inl (.inl ⟨v, hV hv, rfl⟩)
  · apply Subset.antisymm
    · intro x hx
      by_cases hv : x ∈ D.V
      · exact ⟨{x}, .inr ⟨x, hv, rfl⟩, rfl⟩
      · obtain ⟨e, he, h⟩ := D.exists_edge_of_mem hx hv
        exact ⟨e, .inl he, h⟩
    · rintro x ⟨_, h | ⟨v, hv, rfl⟩, hx⟩
      · exact (h.2.1 hx).1
      · obtain rfl := hx
        exact D.V_subset_U hv
structure IsPiece (Γ : Drawing T) (K X : Set T) (R : T → Set T) (f : Set T) (L : Set T) (a b : T) (u v : T) : Prop where
  edge : f ∈ Γ.E
  line : IsLineWithEnds L a b
  ne : a ≠ b
  sub : L ⊆ closure f
  ends_mem : u ∈ K
  a_bd : a ∈ discBd (R u)
  a_notV : a ∉ Γ.V
  b_mem : (v ∈ K ∧ b ∈ discBd (R v) ∧ b ∉ Γ.V) ∨ v ∉ K ∧ b ∈ X
  vertex : ∀ x ∈ L, x ∈ Γ.V → x = b ∧ b ∈ X
  disc : ∀ w ∈ K, ∀ x ∈ L, x ∈ R w → x = a ∨ x = b
  rest : ∀ x ∈ f, x ∉ L → ∃ w ∈ K, x ∈ discInt (R w)
  onEdge : ∀ x ∈ L, x ∈ f ∨ x ∈ Γ.V
theorem exists_piece {Γ Γ₁ : Drawing T} {K X : Set T} {R : T → Set T} (hman : ∀ x : T, IsManifoldPoint x) (hE : Γ.E ⊆ Γ₁.E) (hV : Γ.V ⊆ Γ₁.V) (hVK : K ⊆ Γ.V) (hR : ∀ v ∈ K, IsStarDisc Γ₁ v (R v))
    (hγ : EdgeParam Γ f γ) (hf : f ∈ Γ.E) (h0 : γ 0 ∈ K) (hm : ∀ v ∈ K, γ quarter₂ ∉ R v) (hoffV : ∀ v ∈ K, ∀ w ∈ Γ.V, w ≠ v → w ∉ R v)
    (hends : ∀ v ∈ K, (R v ∩ closure f).Nonempty → v ∈ closure f) (hK : γ 1 ∈ K ∪ X) (hXK : Disjoint X K) :
    ∃ L a b, IsPiece Γ K X R f L a b (γ 0) (γ 1) := by
  have hR' : ∀ v ∈ K, IsClosedDisc (R v) ∧ v ∈ discInt (R v) ∧ IsOpen (discInt (R v)) := fun v hv =>
    ⟨(hR v hv).disc, (hR v hv).mem, (hR v hv).disc.isOpen_discInt hman⟩
  have hcl := hγ.closure_eq
  have hstar : ∀ v ∈ K, ∀ y ∈ R v ∩ range γ, ∃ C, IsPreconnected C ∧ C ⊆ range γ ∧ y ∈ C ∧ v ∈ C ∧ C \ {y} ⊆ discInt (R v) := fun v hv y hy => by
    rw [← hcl] at hy ⊢
    exact (hR v hv).star _ isClosed_closure (isGammaNice_closure hE hV hf hγ) y hy
  have hvert : ∀ v ∈ K, v ∈ range γ → v = γ 0 ∨ v = γ 1 := fun v hv h => by
    obtain ⟨z, rfl⟩ := h
    by_contra hn
    push Not at hn
    have h1 : 0 < z := unitInterval.pos_iff_ne_zero.mpr fun e => hn.1 (by rw [e])
    have h2 : z < 1 := unitInterval.lt_one_iff_ne_one.mpr fun e => hn.2 (by rw [e])
    exact hγ.not_V hf h1 h2 (hVK hv)
  have hq1 : quarter₂ < (1 : unitInterval) := unitInterval.lt_one_iff_ne_one.mpr fun e => by
    have h1 := congrArg Subtype.val e
    norm_num [quarter₂] at h1
  have hq0 : (0 : unitInterval) < quarter₂ := unitInterval.pos_iff_ne_zero.mpr fun e => by
    have h1 := congrArg Subtype.val e
    norm_num [quarter₂] at h1
  obtain ⟨s, t, hs0, hsm, hmt, hsb, hspre, hcase, hmiss⟩ := hγ.exists_cut hf hR' hstar h0 hq1 hm
    (fun h1 v hv he => hoffV v hv _ hγ.mem1 (fun e => h1 (e ▸ hv)) he)
    (fun v hv ⟨y, h1, h2⟩ => hvert v hv (hcl ▸ hends v hv ⟨y, h1, hcl.symm ▸ h2⟩))
    (fun hne h1 => ⟨hoffV _ h1 _ hγ.mem0 (Ne.symm hne), hoffV _ h0 _ hγ.mem1 hne⟩)
  have hst : s < t := hsm.trans hmt
  have hs1 : s < 1 := lt_of_lt_of_le hst (unitInterval.le_one t)
  have hle : ∀ τ ∈ Icc s t, 0 < τ := fun τ h => hs0.trans_le h.1
  have hsV : γ s ∉ Γ.V := hγ.not_V hf hs0 hs1
  have hbX : γ 1 ∉ K → γ 1 ∈ X := fun h => hK.resolve_left h
  have hcasesplit : t < 1 ∨ t = 1 := lt_or_eq_of_le (unitInterval.le_one t)
  refine ⟨γ '' Icc s t, γ s, γ t, ⟨hf, hγ.line_Icc hf hs0 hst, fun e => ?_, ?_, h0, hsb, hsV, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rcases hcasesplit with h | h
    · exact hst.ne (hγ.inj ⟨hs0, hs1⟩ ⟨hs0.trans hst, h⟩ e)
    · rw [h] at e
      exact hsV (e ▸ hγ.mem1)
  · rintro _ ⟨τ, -, rfl⟩
    exact hcl ▸ mem_range_self τ
  · rcases hcase with ⟨h1, h2, h3, -⟩ | ⟨h1, h2⟩
    · exact .inl ⟨h1, h3, hγ.not_V hf (hs0.trans hst) h2⟩
    · rw [h2]
      exact .inr ⟨h1, hbX h1⟩
  · rintro _ ⟨τ, hτ, rfl⟩ hv
    obtain ⟨-, h2⟩ := by_contra (fun hn : ¬ (0 < τ ∧ ¬ τ < 1) => hn ⟨hle τ hτ, fun h3 => hγ.not_V hf (hle τ hτ) h3 hv⟩)
    have hτ1 : τ = 1 := le_antisymm (unitInterval.le_one τ) (not_lt.mp h2)
    have ht1 : t = 1 := le_antisymm (unitInterval.le_one t) (hτ1 ▸ hτ.2)
    rcases hcase with ⟨-, h3, -⟩ | ⟨h3, -⟩
    · exact absurd ht1 h3.ne
    · rw [hτ1, ht1]
      exact ⟨rfl, hbX h3⟩
  · rintro w hw _ ⟨τ, hτ, rfl⟩ hx
    by_contra hn
    push Not at hn
    have h1 : s < τ := lt_of_le_of_ne hτ.1 fun e => hn.1 (by rw [e])
    have h2 : τ < t := lt_of_le_of_ne hτ.2 fun e => hn.2 (by rw [e])
    exact hmiss w hw τ h1 h2 hx
  · intro x hx hxL
    rw [← hγ.img] at hx
    obtain ⟨τ, hτ, rfl⟩ := hx
    by_cases h1 : τ < s
    · exact ⟨_, h0, hspre τ h1⟩
    by_cases h2 : t < τ
    · rcases hcase with ⟨h3, -, -, h4⟩ | ⟨-, h3⟩
      · exact ⟨_, h3, h4 τ h2⟩
      · exact absurd hτ.2 (not_lt.mpr (h3 ▸ h2.le))
    · exact absurd ⟨τ, ⟨not_lt.mp h1, not_lt.mp h2⟩, rfl⟩ hxL
  · rintro _ ⟨τ, hτ, rfl⟩
    have hcs : τ < 1 ∨ τ = 1 := lt_or_eq_of_le (unitInterval.le_one τ)
    rcases hcs with h | h
    · exact .inl (hγ.mem_edge (hle τ hτ) h)
    · rw [h]
      exact .inr hγ.mem1
theorem exists_disc_of_side (hS : IsClosedSurface T) (hsph : IsSphere T) (Γ : Drawing T) {B₀ E₀ X K : Set T} (hB₀ : IsClosedDisc B₀) (hE₀ : IsClosedDisc E₀) (hd : Disjoint B₀ E₀)
    (hbd : Γ.U ∩ discBd B₀ ⊆ Γ.V) (hint : Disjoint Γ.U (discInt B₀)) (hEU : Γ.U ∩ E₀ ⊆ Γ.V) (hEint : Disjoint Γ.U (discInt E₀)) (hKV : K ⊆ Γ.V) (hXV : X ⊆ Γ.V) (hXK : Disjoint X K)
    (hcuff : Γ.V ∩ discBd B₀ ⊆ K ∪ X) (hKE : Disjoint K E₀) (hedge : ∀ e ∈ Γ.E, ∀ u ∈ K, u ∈ closure e → ∀ w ∈ Γ.V, w ∈ closure e → w ∈ K ∪ X)
    {ρ : T → ℕ} (hreach : ∀ u ∈ K, u ∉ discBd B₀ → ∃ e ∈ Γ.E, ∃ w ∈ K, w ≠ u ∧ u ∈ closure e ∧ w ∈ closure e ∧ (w ∉ discBd B₀ → ρ w < ρ u)) :
    ∃ B, IsClosedDisc B ∧ B₀ ⊆ B ∧ Disjoint (discInt E₀) B ∧ discBd B ∩ Γ.U ⊆ X := by
  classical
  have hman : ∀ x : T, IsManifoldPoint x := fun x => (hS.2.2 x).isManifoldPoint
  by_cases hA : (Γ.V ∩ discBd B₀).Nonempty
  swap
  · refine ⟨B₀, hB₀, Subset.rfl, hd.symm.mono_left fun x hx => hx.1, fun x hx => ?_⟩
    exact absurd ⟨x, hbd ⟨hx.2, hx.1⟩, hx.1⟩ hA
  obtain ⟨D, hDU, hDV⟩ := exists_drawing_on_oArc hB₀.isOArc_discBd (Γ.finite_V.subset inter_subset_left) hA inter_subset_right
  have hmeet : Γ.U ∩ D.U ⊆ Γ.V ∩ D.V := fun x hx => by
    have hx2 : x ∈ discBd B₀ := hDU ▸ hx.2
    have hxV := hbd ⟨hx.1, hx2⟩
    exact ⟨hxV, hDV ▸ ⟨hxV, hx2⟩⟩
  have hE₁ : Γ.E ⊆ (Γ.glue D hmeet).E := by
    rw [Drawing.glue_E]
    exact subset_union_left
  have hD₁ : D.E ⊆ (Γ.glue D hmeet).E := by
    rw [Drawing.glue_E]
    exact subset_union_right
  have hV₁ : Γ.V ⊆ (Γ.glue D hmeet).V := subset_union_left
  have hDV₁ : D.V ⊆ (Γ.glue D hmeet).V := subset_union_right
  have hB₀V : ∀ x ∈ Γ.U, x ∈ B₀ → x ∈ discBd B₀ ∧ x ∈ Γ.V := fun x hx h => by
    have h1 : x ∈ discBd B₀ := by
      by_contra hn
      exact disjoint_left.mp hint hx ⟨h, hn⟩
    exact ⟨h1, hbd ⟨hx, h1⟩⟩
  have hclV : ∀ g ∈ Γ.E, ∀ x ∈ closure g, x ∉ Γ.V → x ∈ g := fun g hg x hx hn => by
    obtain ⟨c, h1, h2, h3, h4, h5⟩ := exists_edge_param Γ hg
    have hc : EdgeParam Γ g c := ⟨h1, h2, h3, h4, h5⟩
    rw [hc.closure_eq] at hx
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨h6, h7⟩ := hc.pos_of_ne hg hn
    exact hc.mem_edge h6 h7
  have hclU : ∀ g ∈ Γ.E, closure g ⊆ Γ.U := fun g hg => closure_minimal (fun x hx => (hg.2.1 hx).1) Γ.isClosed_U
  let 𝓔 : Set (Set T) := {e ∈ Γ.E | ∃ u ∈ K, u ∈ closure e}
  have h𝓔 : 𝓔.Finite := Γ.finite_edges.subset (sep_subset _ _)
  have hor : ∀ e ∈ 𝓔, ∃ c, EdgeParam Γ e c ∧ c 0 ∈ K := fun e he => by
    obtain ⟨u, hu, huc⟩ := he.2
    obtain ⟨c, h1, h2⟩ := EdgeParam.exists_orient he.1 huc (hKV hu)
    exact ⟨c, h1, h2 ▸ hu⟩
  haveI : Nonempty (unitInterval → T) := ⟨fun _ => hA.some⟩
  choose! γ hγ hγK using hor
  have hzex : ∀ v : T, ∃ z ∈ discBd B₀, z ≠ v := fun v => hB₀.isOArc_discBd.exists_ne v
  choose z hz hzv using hzex
  have hq1 : quarter₂ < (1 : unitInterval) := unitInterval.lt_one_iff_ne_one.mpr fun e => by
    have h1 := congrArg Subtype.val e
    norm_num [quarter₂] at h1
  have hq0 : (0 : unitInterval) < quarter₂ := unitInterval.pos_iff_ne_zero.mpr fun e => by
    have h1 := congrArg Subtype.val e
    norm_num [quarter₂] at h1
  let P : T → Set T := fun v => (Γ.V \ {v}) ∪ (⋃ e ∈ {e ∈ Γ.E | v ∉ closure e}, closure e) ∪ ((fun e => γ e quarter₂) '' 𝓔) ∪ E₀ ∪ (if v ∈ discBd B₀ then {z v} else B₀)
  have hPc : ∀ v ∈ K, IsClosed (P v) := fun v _ => by
    refine (((((Γ.finite_V.subset sdiff_subset).isClosed).union ((Γ.finite_edges.subset (sep_subset _ _)).isClosed_biUnion fun e _ => isClosed_closure)).union (h𝓔.image _).isClosed).union hE₀.isClosed).union ?_
    split_ifs
    · exact isClosed_singleton
    · exact hB₀.isClosed
  have hvP : ∀ v ∈ K, v ∉ P v := fun v hv => by
    rintro ((((h | h) | ⟨e, he, h⟩) | h) | h)
    · exact h.2 rfl
    · obtain ⟨e, he, h1⟩ := mem_iUnion₂.mp h
      exact he.2 h1
    · have h' : γ e quarter₂ = v := h
      exact (hγ e he).not_V he.1 hq0 hq1 (h'.symm ▸ hKV hv)
    · exact disjoint_left.mp hKE hv h
    · split_ifs at h with h2
      · exact hzv v h.symm
      · exact h2 (hB₀V v (Γ.V_subset_U (hKV hv)) h).1
  obtain ⟨R, hR, hRd⟩ := exists_star_family hS (Γ.glue D hmeet) (hKV.trans hV₁) hPc hvP
  have hRP : ∀ v ∈ K, ∀ x ∈ R v, x ∉ P v := fun v hv x hx h => disjoint_left.mp (hR v hv).2 hx h
  have hoffV : ∀ v ∈ K, ∀ w ∈ Γ.V, w ≠ v → w ∉ R v := fun v hv w hw hne h => hRP v hv w h (.inl (.inl (.inl (.inl ⟨hw, hne⟩))))
  have hcloff : ∀ v ∈ K, ∀ e ∈ Γ.E, v ∉ closure e → Disjoint (R v) (closure e) := fun v hv e he hn => disjoint_left.mpr fun x hx h =>
    hRP v hv x hx (.inl (.inl (.inl (.inr (mem_iUnion₂.mpr ⟨e, ⟨he, hn⟩, h⟩)))))
  have hRE : ∀ v ∈ K, Disjoint (R v) E₀ := fun v hv => disjoint_left.mpr fun x hx h => hRP v hv x hx (.inl (.inr h))
  have hRB₀ : ∀ v ∈ K, v ∉ discBd B₀ → Disjoint (R v) B₀ := fun v hv hn => disjoint_left.mpr fun x hx h => hRP v hv x hx (.inr (by rwa [if_neg hn]))
  have hpiece : ∀ e ∈ 𝓔, ∃ L a b, IsPiece Γ K X R e L a b (γ e 0) (γ e 1) := fun e he =>
    exists_piece hman hE₁ hV₁ hKV (fun v hv => (hR v hv).1) (hγ e he) he.1 (hγK e he) (fun v hv h => hRP v hv _ h (.inl (.inl (.inr ⟨e, he, rfl⟩))))
      hoffV (fun v hv ⟨y, h1, h2⟩ => by
        by_contra hn
        exact disjoint_left.mp (hcloff v hv e he.1 hn) h1 h2)
      (hedge e he.1 _ (hγK e he) ((hγ e he).closure_eq ▸ mem_range_self _) _ (hγ e he).mem1 ((hγ e he).closure_eq ▸ mem_range_self _)) hXK
  haveI : Nonempty T := ⟨hA.some⟩
  choose! L a b hL using hpiece
  have hLU : ∀ e ∈ 𝓔, L e ⊆ Γ.U := fun e he x hx => hclU e he.1 ((hL e he).sub hx)
  have hLVmem : ∀ e ∈ 𝓔, ∀ x ∈ L e, x ∈ Γ.V → x = b e ∧ b e ∈ X := fun e he x hx hv => (hL e he).vertex x hx hv
  have hmeetV : ∀ e ∈ 𝓔, ∀ f ∈ 𝓔, e ≠ f → ∀ x ∈ L e, x ∈ L f → x ∈ Γ.V := fun e he f hf hef x hx hy => by
    rcases (hL e he).onEdge x hx with h1 | h1
    · rcases (hL f hf).onEdge x hy with h2 | h2
      · exact absurd h2 (disjoint_left.mp (GM06.disjoint_edges_of_ne Γ he.1 hf.1 hef) h1)
      · exact h2
    · exact h1
  have hKfin : K.Finite := Γ.finite_V.subset hKV
  have hchord : ∀ v ∈ K ∩ discBd B₀, ∃ F y₁ y₂, IsLineWithEnds F y₁ y₂ ∧ y₁ ≠ y₂ ∧ F ⊆ R v ∧ F ∩ discBd (R v) = {y₁, y₂} ∧ R v ∩ discBd B₀ = F ∧ v ∈ F := fun v hv => by
    have hst := (hR v hv.1).1
    refine exists_star_chord hB₀.isOArc_discBd hv.2 hst.disc (hst.disc.isOpen_discInt hman) hst.mem (hz v) (fun h => ?_) (fun y hy => ?_)
    · exact hRP v hv.1 _ h (.inr (by rw [if_pos hv.2]; exact rfl))
    · exact hst.star _ hB₀.isOArc_discBd.isCompact.isClosed (hDU ▸ isGammaNice_of_U hD₁ hDV₁) y hy
  choose! F y₁ y₂ hF₁ hF₂ hF₃ hF₄ hF₅ hF₆ using hchord
  have hK₀ : (K ∩ discBd B₀).Finite := hKfin.subset inter_subset_left
  have hmemK₀ : ∀ {v}, v ∈ hK₀.toFinset → v ∈ K ∩ discBd B₀ := fun {v} h => hK₀.mem_toFinset.mp h
  obtain ⟨B₁, hB₁, h1a, h1b, h1c, h1d, h1e, h1f, h1g⟩ := exists_blob (R := R) (F := F) (y₁ := y₁) (y₂ := y₂) (v := id) hS hB₀ hK₀.toFinset (fun v hv => (hR v (hmemK₀ hv).1).1.disc)
    (fun v hv => hF₁ v (hmemK₀ hv)) (fun v hv => hF₂ v (hmemK₀ hv)) (fun v hv => hF₃ v (hmemK₀ hv)) (fun v hv => hF₄ v (hmemK₀ hv)) (fun v hv => hF₅ v (hmemK₀ hv))
    (fun v hv => hF₆ v (hmemK₀ hv)) (fun v hv => (hR v (hmemK₀ hv).1).1.mem) (fun u hu v hv huv => hRd u (hmemK₀ hu).1 v (hmemK₀ hv).1 huv)
  have hB₁cases : ∀ x ∈ B₁, x ∈ B₀ ∨ ∃ v ∈ K, v ∈ discBd B₀ ∧ x ∈ R v := fun x hx => by
    rcases h1c hx with h | h
    · exact .inl h
    · obtain ⟨v, hv, h2⟩ := mem_iUnion₂.mp h
      exact .inr ⟨v, (hmemK₀ hv).1, (hmemK₀ hv).2, h2⟩
  have hbB₁ : ∀ v ∈ K, v ∈ discBd B₀ → ∀ x ∈ discBd (R v), x ∉ Γ.V → x ∈ Γ.U → x ∈ discBd B₁ := fun v hv hvb x hx h2 h3 =>
    h1f v (hK₀.mem_toFinset.mpr ⟨hv, hvb⟩) ⟨hx, fun h => h2 (hB₀V x h3 h).2⟩
  have hintR : ∀ v ∈ K, v ∈ discBd B₀ → discInt (R v) ⊆ discInt B₁ := fun v hv hvb x hx => by
    have hm := hK₀.mem_toFinset.mpr ⟨hv, hvb⟩
    exact ⟨h1b v hm hx.1, fun h => disjoint_left.mp (h1e v hm) h hx⟩
  have hLB₁ : ∀ e ∈ 𝓔, ∀ x ∈ L e, x ∈ B₁ → x = a e ∨ x = b e := fun e he x hx hxB => by
    rcases hB₁cases x hxB with h | ⟨v, hv, -, h⟩
    · exact .inr (hLVmem e he x hx (hB₀V x (hLU e he hx) h).2).1
    · exact (hL e he).disc v hv x hx h
  have hvert : ∀ e ∈ 𝓔, ∀ x ∈ closure e, x ∈ Γ.V → x = γ e 0 ∨ x = γ e 1 := fun e he x hx hv => by
    rw [(hγ e he).closure_eq] at hx
    obtain ⟨y, rfl⟩ := hx
    by_contra hn
    push Not at hn
    have h1 : 0 < y := unitInterval.pos_iff_ne_zero.mpr fun e' => hn.1 (by rw [e'])
    have h2 : y < 1 := unitInterval.lt_one_iff_ne_one.mpr fun e' => hn.2 (by rw [e'])
    exact (hγ e he).not_V he.1 h1 h2 hv
  have hnoV : ∀ e ∈ 𝓔, γ e 1 ∈ K → ∀ x ∈ L e, x ∉ Γ.V := fun e he h1 x hx hv => by
    obtain ⟨-, h2⟩ := hLVmem e he x hx hv
    rcases (hL e he).b_mem with ⟨-, -, h3⟩ | ⟨h3, -⟩
    · exact h3 (hXV h2)
    · exact h3 h1
  have hbK : ∀ e ∈ 𝓔, γ e 1 ∈ K → b e ∈ discBd (R (γ e 1)) ∧ b e ∉ Γ.V := fun e he h1 => by
    rcases (hL e he).b_mem with ⟨-, h3, h4⟩ | ⟨h3, -⟩
    · exact ⟨h3, h4⟩
    · exact absurd h1 h3
  let N : Type := ↥(K \ discBd B₀)
  have htree : ∀ u : N, ∃ e ∈ 𝓔, ∃ w ∈ K, w ≠ u.1 ∧ u.1 ∈ closure e ∧ w ∈ closure e ∧ (w ∉ discBd B₀ → ρ w < ρ u.1) := fun u => by
    obtain ⟨e, he, w, hw, h1, h2, h3, h4⟩ := hreach u.1 u.2.1 u.2.2
    exact ⟨e, ⟨he, u.1, u.2.1, h2⟩, w, hw, h1, h2, h3, h4⟩
  choose eT heT wT hwT hwne huc hwc hrk using htree
  have hTends : ∀ u : N, (γ (eT u) 0 = u.1 ∧ γ (eT u) 1 = wT u) ∨ (γ (eT u) 0 = wT u ∧ γ (eT u) 1 = u.1) := fun u => by
    rcases hvert _ (heT u) _ (huc u) (hKV u.2.1) with h1 | h1 <;> rcases hvert _ (heT u) _ (hwc u) (hKV (hwT u)) with h2 | h2
    · exact absurd (h2.trans h1.symm) (hwne u)
    · exact .inl ⟨h1.symm, h2.symm⟩
    · exact .inr ⟨h2.symm, h1.symm⟩
    · exact absurd (h2.trans h1.symm) (hwne u)
  have hT1 : ∀ u : N, γ (eT u) 1 ∈ K := fun u => by
    rcases hTends u with ⟨-, h⟩ | ⟨-, h⟩
    · exact h ▸ hwT u
    · exact h ▸ u.2.1
  have hpq : ∀ u : N, ∃ p q, IsLineWithEnds (L (eT u)) p q ∧ p ∈ discBd (R u.1) ∧ q ∈ discBd (R (wT u)) ∧ ({p, q} : Set T) = {a (eT u), b (eT u)} := fun u => by
    have hP := hL _ (heT u)
    have hb' := (hbK _ (heT u) (hT1 u)).1
    rcases hTends u with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨a _, b _, hP.line, h1 ▸ hP.a_bd, h2 ▸ hb', rfl⟩
    · exact ⟨b _, a _, hP.line.symm, h2 ▸ hb', h1 ▸ hP.a_bd, pair_comm _ _⟩
  choose p q hpql hpb hqb hpq_ends using hpq
  let par : N → Option N := fun u => if h : wT u ∉ discBd B₀ then some ⟨wT u, hwT u, h⟩ else none
  let c₀ : Option N → Set T := fun n => n.elim B₁ fun u => R u.1
  have hc₀none : c₀ none = B₁ := rfl
  have hc₀some : ∀ u : N, c₀ (some u) = R u.1 := fun u => rfl
  have hRB₁ : ∀ u : N, Disjoint (R u.1) B₁ := fun u => disjoint_left.mpr fun x hx h => by
    rcases hB₁cases x h with h1 | ⟨v, hv, hvb, h1⟩
    · exact disjoint_left.mp (hRB₀ u.1 u.2.1 u.2.2) hx h1
    · exact disjoint_left.mp (hRd u.1 u.2.1 v hv fun e => u.2.2 (e ▸ hvb)) hx h1
  have hd' : ∀ n, IsClosedDisc (c₀ n) := fun n => by
    cases n with
    | none => exact hB₁
    | some u => exact (hR u.1 u.2.1).1.disc
  have hdj' : ∀ m n, m ≠ n → Disjoint (c₀ m) (c₀ n) := fun m n hmn => by
    cases m with
    | none =>
      cases n with
      | none => exact absurd rfl hmn
      | some u => exact (hRB₁ u).symm
    | some u =>
      cases n with
      | none => exact hRB₁ u
      | some v => exact hRd u.1 u.2.1 v.1 v.2.1 fun e => hmn (congrArg some (Subtype.ext e))
  have hρ' : ∀ u v, par u = some v → ρ v.1 < ρ u.1 := fun u v h => by
    by_cases h1 : wT u ∉ discBd B₀
    · have h2 : par u = some ⟨wT u, hwT u, h1⟩ := dif_pos h1
      rw [h2] at h
      obtain rfl := Option.some.inj h
      exact hrk u h1
    · have h2 : par u = none := dif_neg h1
      rw [h2] at h
      exact absurd h (by simp)
  have hq' : ∀ u, q u ∈ discBd (c₀ (par u)) := fun u => by
    have hqU : q u ∈ L (eT u) := (hpql u).right_mem
    by_cases h1 : wT u ∉ discBd B₀
    · have h2 : par u = some ⟨wT u, hwT u, h1⟩ := dif_pos h1
      rw [h2]
      exact hqb u
    · have h2 : par u = none := dif_neg h1
      rw [h2]
      exact hbB₁ _ (hwT u) (not_not.mp h1) _ (hqb u) (hnoV _ (heT u) (hT1 u) _ hqU) (hLU _ (heT u) hqU)
  have hLc' : ∀ u n, L (eT u) ∩ c₀ n ⊆ {p u, q u} := fun u n x hx => by
    rw [hpq_ends u]
    cases n with
    | none => exact hLB₁ _ (heT u) x hx.1 hx.2
    | some v => exact (hL _ (heT u)).disc v.1 v.2.1 x hx.1 hx.2
  have hLL' : ∀ u v, u ≠ v → Disjoint (L (eT u)) (L (eT v)) := fun u v huv => by
    have hne : eT u ≠ eT v := fun he => by
      have hvu : u.1 ≠ v.1 := fun e => huv (Subtype.ext e)
      have h1 := hvert _ (heT u) _ (huc u) (hKV u.2.1)
      have h2 := hvert _ (heT u) _ (hwc u) (hKV (hwT u))
      have h3 := hvert _ (heT u) _ (he ▸ huc v) (hKV v.2.1)
      have h4 := hvert _ (heT u) _ (he ▸ hwc v) (hKV (hwT v))
      have hw1 : wT u = v.1 := by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
        · exact absurd (h2.trans h1.symm) (hwne u)
        · exact absurd (h2.trans h1.symm) (hwne u)
        · exact absurd (h1.trans h3.symm) hvu
        · exact h2.trans h3.symm
        · exact h2.trans h3.symm
        · exact absurd (h1.trans h3.symm) hvu
        · exact absurd (h2.trans h1.symm) (hwne u)
        · exact absurd (h2.trans h1.symm) (hwne u)
      have hw2 : wT v = u.1 := by
        rcases h1 with h1 | h1 <;> rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4
        · exact absurd (h1.trans h3.symm) hvu
        · exact absurd (h1.trans h3.symm) hvu
        · exact h4.trans h1.symm
        · exact absurd (h4.trans h3.symm) (hwne v)
        · exact absurd (h4.trans h3.symm) (hwne v)
        · exact h4.trans h1.symm
        · exact absurd (h1.trans h3.symm) hvu
        · exact absurd (h1.trans h3.symm) hvu
      have h5 := hrk u (hw1 ▸ v.2.2)
      have h6 := hrk v (hw2 ▸ u.2.2)
      rw [hw1] at h5
      rw [hw2] at h6
      omega
    refine disjoint_left.mpr fun x hx hy => ?_
    exact hnoV _ (heT u) (hT1 u) x hx (hmeetV _ (heT u) _ (heT v) hne x hx hy)
  have hfin : (𝓔 \ range eT).Finite := h𝓔.subset sdiff_subset
  set s := hfin.toFinset with hs
  have hmem : ∀ {e}, e ∈ s → e ∈ 𝓔 ∧ ∀ u, eT u ≠ e := fun {e} h => by
    obtain ⟨h1, h2⟩ := hfin.mem_toFinset.mp h
    exact ⟨h1, fun u hu => h2 ⟨u, hu⟩⟩
  have hXfin : X.Finite := Γ.finite_V.subset hXV
  set Y : Set T := X ∪ (Γ.V \ K) ∪ (⋃ f ∈ Γ.E \ 𝓔, closure f) ∪ E₀ with hY
  have hYc : IsClosed Y := ((hXfin.isClosed.union (Γ.finite_V.subset sdiff_subset).isClosed).union ((Γ.finite_edges.subset sdiff_subset).isClosed_biUnion fun e _ => isClosed_closure)).union hE₀.isClosed
  have hclf : ∀ f ∈ Γ.E \ 𝓔, ∀ v ∈ K, v ∉ closure f := fun f hf v hv h => hf.2 ⟨hf.1, v, hv, h⟩
  have hYR : ∀ v ∈ K, ∀ x ∈ R v, x ∉ Y := fun v hv x hx => by
    rintro (((h | h) | h) | h)
    · exact hoffV v hv x (hXV h) (fun e => disjoint_left.mp hXK h (e ▸ hv)) hx
    · exact hoffV v hv x h.1 (fun e => h.2 (e ▸ hv)) hx
    · obtain ⟨f, hf, h1⟩ := mem_iUnion₂.mp h
      exact disjoint_left.mp (hcloff v hv f hf.1 (hclf f hf v hv)) hx h1
    · exact disjoint_left.mp (hRE v hv) hx h
  have hYL : ∀ e ∈ 𝓔, ∀ x ∈ L e, x ∈ Y → x ∈ Γ.V := fun e he x hx => by
    rintro (((h | h) | h) | h)
    · exact hXV h
    · exact h.1
    · obtain ⟨f, hf, h1⟩ := mem_iUnion₂.mp h
      by_contra hn
      have h2 := hclV f hf.1 x h1 hn
      rcases (hL e he).onEdge x hx with h3 | h3
      · have hef : e = f := by
          by_contra hne
          exact disjoint_left.mp (GM06.disjoint_edges_of_ne Γ he.1 hf.1 hne) h3 h2
        exact hf.2 (hef ▸ he)
      · exact hn h3
    · exact hEU ⟨hLU e he hx, h⟩
  have hint' : IsPreconnected (discInt E₀) := hE₀.isPreconnected_discInt
  have hYne : (discInt E₀).Nonempty := hE₀.nonempty_discInt
  have hXY : Disjoint X (discInt E₀) := disjoint_left.mpr fun x hx h => disjoint_left.mp hEint (Γ.V_subset_U (hXV hx)) h
  have hY₀Y : discInt E₀ ⊆ Y := fun x hx => .inr hx.1
  have hLY' : ∀ u, Disjoint (L (eT u)) Y := fun u => disjoint_left.mpr fun x hx h =>
    hnoV _ (heT u) (hT1 u) x hx (hYL _ (heT u) x hx h)
  have hLℓ : ∀ u, ∀ e ∈ s, Disjoint (L (eT u)) (L e) := fun u e he => disjoint_left.mpr fun x hx h =>
    hnoV _ (heT u) (hT1 u) x hx (hmeetV _ (heT u) _ (hmem he).1 ((hmem he).2 u) x hx h)
  have hcY₀ : ∀ n, Disjoint (discInt E₀) (c₀ n) := fun n => by
    cases n with
    | none =>
      refine disjoint_left.mpr fun x hx h => ?_
      rcases hB₁cases x h with h1 | ⟨v, hv, -, h1⟩
      · exact disjoint_left.mp hd h1 hx.1
      · exact disjoint_left.mp (hRE v hv) h1 hx.1
    | some u => exact ((hRE u.1 u.2.1).mono_right fun x hx => hx.1).symm
  have hbY : ∀ n, discBd (c₀ n) ∩ Y ⊆ X := fun n => by
    cases n with
    | none =>
      rintro x ⟨hx, hy⟩
      rcases h1d hx with h | h
      · have hxB := h
        rcases hy with ((h1 | h1) | h1) | h1
        · exact h1
        · rcases h1 with ⟨h2, h3⟩
          exact (hcuff ⟨h2, hxB⟩).resolve_left h3
        · obtain ⟨f, hf, h2⟩ := mem_iUnion₂.mp h1
          have h3 := hbd ⟨hclU f hf.1 h2, hxB⟩
          rcases hcuff ⟨h3, hxB⟩ with h4 | h4
          · exact absurd h2 (hclf f hf x h4)
          · exact h4
        · exact absurd h1 (disjoint_left.mp hd (GM11.discBd_subset _ hxB))
      · obtain ⟨v, hv, h2⟩ := mem_iUnion₂.mp h
        exact absurd hy (hYR v (hmemK₀ hv).1 x (GM11.discBd_subset _ h2))
    | some u =>
      rintro x ⟨hx, hy⟩
      exact absurd hy (hYR u.1 u.2.1 x (GM11.discBd_subset _ hx))
  have hbon : ∀ v ∈ K, ∀ x ∈ discBd (R v), x ∉ Γ.V → x ∈ Γ.U → ∃ n, x ∈ discBd (c₀ n) := fun v hv x hx h2 h3 => by
    by_cases h1 : v ∈ discBd B₀
    · exact ⟨none, hbB₁ v hv h1 x hx h2 h3⟩
    · exact ⟨some ⟨v, hv, h1⟩, hx⟩
  haveI : Finite N := (hKfin.subset sdiff_subset).to_subtype
  obtain ⟨B, hB, hc, hLint, hY₀B, hbdY, hbdL⟩ := exists_disc_of_tree hS hsph (c₀ := c₀) (L := fun u => L (eT u)) (p := p) (q := q) (par := par) (ρ := fun u => ρ u.1) hd' hdj' hρ' hpql hpb hq' hLc' hLL'
    s L a b (X := X) (Y := Y) (Y₀ := discInt E₀) hint' hYne hXY hYc hY₀Y hLY' hLℓ hcY₀ hbY (fun e he => (hL e (hmem he).1).line) (fun e he => (hL e (hmem he).1).ne)
    (fun e he h => (hL e (hmem he).1).a_notV (hXV h)) (fun e he => hbon _ (hγK e (hmem he).1) _ (hL e (hmem he).1).a_bd (hL e (hmem he).1).a_notV (hLU e (hmem he).1 (hL e (hmem he).1).line.left_mem))
    (fun e he => by
      have h𝓔e := (hmem he).1
      rcases (hL e h𝓔e).b_mem with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
      · exact .inl (hbon _ h1 _ h2 h3 (hLU e h𝓔e (hL e h𝓔e).line.right_mem))
      · have hbU := hLU e h𝓔e (hL e h𝓔e).line.right_mem
        have hbR : ∀ v ∈ K, b e ∉ R v := fun v hv h => hYR v hv _ h (.inl (.inl (.inl h2)))
        by_cases h3 : b e ∈ discBd B₀
        · refine .inl ⟨none, h1g ⟨h3, fun h => ?_⟩⟩
          obtain ⟨v, hv, h4⟩ := mem_iUnion₂.mp h
          exact hbR v (hmemK₀ hv).1 h4
        · refine .inr ⟨h2, fun n h => ?_⟩
          cases n with
          | none =>
            rcases hB₁cases _ h with h4 | ⟨v, hv, -, h4⟩
            · exact h3 (hB₀V _ hbU h4).1
            · exact hbR v hv h4
          | some u => exact hbR u.1 u.2.1 h)
    (fun e he n x hx => by
      have h𝓔e := (hmem he).1
      cases n with
      | none => exact hLB₁ e h𝓔e x hx.1 hx.2
      | some v => exact (hL e h𝓔e).disc v.1 v.2.1 x hx.1 hx.2)
    (fun e he x hx => (hLVmem e (hmem he).1 x hx.1 (hYL e (hmem he).1 x hx.1 hx.2)).1 ▸ (hLVmem e (hmem he).1 x hx.1 (hYL e (hmem he).1 x hx.1 hx.2)).2)
    (fun e he => disjoint_left.mpr fun x hx h => hx.2 (.inr (hLVmem e (hmem he).1 x hx.1 (hXV h)).1))
    (fun e he f hf hef x hx => by
      have h2 := hmeetV e (hmem he).1 f (hmem hf).1 hef x hx.1 hx.2
      have h3 := hLVmem e (hmem he).1 x hx.1 h2
      exact h3.1 ▸ h3.2)
  have hRint : ∀ v ∈ K, discInt (R v) ⊆ discInt B := fun v hv x hx => by
    by_cases h1 : v ∈ discBd B₀
    · exact (hc none).2 (hintR v hv h1 hx)
    · exact (hc (some ⟨v, hv, h1⟩)).2 hx
  refine ⟨B, hB, h1a.trans (hc none).1, hY₀B, ?_⟩
  rintro x ⟨hx, hU⟩
  have hnotint : x ∉ discInt B := fun h => h.2 hx
  by_cases hV : x ∈ Γ.V
  · by_cases hK : x ∈ K
    · exact absurd (hRint x hK (hR x hK).1.mem) hnotint
    · exact hbdY ⟨hx, .inl (.inl (.inr ⟨hV, hK⟩))⟩
  obtain ⟨e, he, hxe⟩ := Γ.exists_edge_of_mem hU hV
  by_cases h𝓔e : e ∈ 𝓔
  · by_cases hxL : x ∈ L e
    · by_cases hmemT : e ∈ range eT
      · obtain ⟨u, rfl⟩ := hmemT
        exact absurd (hLint u hxL) hnotint
      · exact hbdL e (hfin.mem_toFinset.mpr ⟨h𝓔e, hmemT⟩) ⟨hx, hxL⟩
    · obtain ⟨w, hw, h1⟩ := (hL e h𝓔e).rest x hxe hxL
      exact absurd (hRint w hw h1) hnotint
  · exact hbdY ⟨hx, .inl (.inr (mem_iUnion₂.mpr ⟨e, ⟨he, h𝓔e⟩, subset_closure hxe⟩))⟩
end GraphMinor.GM07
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
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
end
open Set Topology OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1
open Graph Function OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
open GraphMinor GraphMinor.Surface
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1 OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
set_option maxHeartbeats 1350000 in
theorem OMA.solution : OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro he hs hp ha
  letI : BoundaryInput := ⟨boundaryDiscs.choose_spec.mp he⟩
  letI : SurfaceFacts := readSurface hs
  letI : ArcFacts := readArcs ha

  apply flatSide.choose_spec.mpr
  refine ⟨?_,?_⟩
  · intro S top hs hbd conn X
    exact GraphMinor.GM07.isPlanar_of_solid_flat_bd_ne_empty hs hbd (X := X)
  · intro T top t2 hs ht U V h
    obtain ⟨G,rfl,rfl⟩ := (readDrawing _ _).mp h
    simp only [cellsOn_eq]
    exact GraphMinor.GM07.exists_disc_of_side hs ht G
