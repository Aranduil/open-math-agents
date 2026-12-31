import OMAReductions.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Path
import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Separation.Hausdorff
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
def IsClosedDisc {S : Type} [TopologicalSpace S] (Δ : Set S) : Prop :=
  Nonempty (ClosedUnitDisc ≃ₜ Δ)
def discBd {S : Type} [TopologicalSpace S] (Δ : Set S) : Set S :=
  Subtype.val '' (bd Δ)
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
def EdgeRegionIncident (Γ : Drawing S) (e r : Set S) : Prop :=
  e ∈ Γ.E ∧ r ∈ Γ.R ∧ (e ∩ closure r).Nonempty
def IsNormal (Γ : Drawing S) (Z : Set S) : Prop :=
  Z ∩ Γ.U ⊆ Γ.V
def IsProper (Γ : Drawing S) : Prop :=
  Γ.IsNormal (bd S)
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
def IsJordanSplit {S : Type} [TopologicalSpace S] (F A B : Set S) : Prop :=
  A ≠ B ∧ componentsIn (univ \ F) = {A, B} ∧ frontier A = F ∧ frontier B = F
def DiscIArcStatement : Prop :=
  ∀ {S : Type} [TopologicalSpace S] (D F : Set S) (s t : S), IsClosedDisc D → F ⊆ D →
    s ≠ t → IsLineWithEnds F s t → F ∩ discBd D = {s, t} →
    ∃ A₁ A₂ Δ₁ Δ₂ : Set S, A₁ ≠ A₂ ∧ componentsIn (discBd D \ {s, t}) = {A₁, A₂} ∧
      IsClosedDisc Δ₁ ∧ IsClosedDisc Δ₂ ∧ Δ₁ ∪ Δ₂ = D ∧ Δ₁ ∩ Δ₂ = F ∧
      discBd Δ₁ = A₁ ∪ F ∧ discBd Δ₂ = A₂ ∪ F ∧
      componentsIn (D \ F) = {Δ₁ \ F, Δ₂ \ F}
def PairsCrossOn {S : Type} [TopologicalSpace S] (C : Set S) (a c b d : S) : Prop :=
  a ∈ C ∧ b ∈ C ∧ c ∈ C ∧ d ∈ C ∧
  a ≠ c ∧ b ≠ d ∧ a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d ∧
  connectedComponentIn (C \ {a, c}) b ≠ connectedComponentIn (C \ {a, c}) d
def DiscCrossingStatement : Prop :=
  ∀ {S : Type} [TopologicalSpace S] (D A B : Set S) (a c b d : S),
    IsClosedDisc D → A ⊆ D → B ⊆ D → IsCompact A → IsCompact B →
    IsConnected A → IsConnected B → a ∈ A → c ∈ A → b ∈ B → d ∈ B →
    PairsCrossOn (discBd D) a c b d → (A ∩ B).Nonempty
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
  exists_disc_collar : ∀ {S : Type} [TopologicalSpace S] [T2Space S] {Δ Δ' : Set S} (hΔ : IsClosedDisc Δ) (hΔ' : IsClosedDisc Δ')
      (hin : Δ ⊆ Δ' \ discBd Δ') (p : Circle ≃ₜ discBd Δ),
      ∃ (c : ℂ → S) (c' : S → ℂ), ContinuousOn c (closedBall 0 2) ∧ ContinuousOn c' Δ' ∧
        MapsTo c (closedBall 0 2) Δ' ∧ MapsTo c' Δ' (closedBall 0 2) ∧
        LeftInvOn c' c (closedBall 0 2) ∧ RightInvOn c' c Δ' ∧ c '' closedBall 0 1 = Δ ∧
        c '' sphere 0 2 = discBd Δ' ∧ ∀ w : Circle, c w = (p w).1
  jordan_complex : ∀ {F : Set ℂ} (φ : Circle ≃ₜ F),
      ∃ A B, IsJordanSplit F A B ∧ Bornology.IsBounded A ∧ ¬ Bornology.IsBounded B
  exists_arc_of_path : ∀ {X : Type} [TopologicalSpace X] [T2Space X] {γ : unitInterval → X} (hγ : Continuous γ) (h01 : γ 0 ≠ γ 1),
      ∃ e : unitInterval → X, Continuous e ∧ Function.Injective e ∧ e 0 = γ 0 ∧ e 1 = γ 1 ∧
        range e ⊆ range γ
  disc_crossing : DiscCrossingStatement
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
  exact ⟨f11,f16,f17,f18,f20⟩
class ArcFacts : Prop where

set_option maxHeartbeats 1600000 in
theorem readArcs (h : OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.arcSystems.choose) : ArcFacts := by
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9⟩ := OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.arcSystems.choose_spec.mp h
  exact ⟨⟩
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
theorem discBd_subset (D : Set S) : discBd D ⊆ D := by
  rintro _ ⟨x, -, rfl⟩
  exact x.2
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
def deleteEdge (e : Set S) : Drawing S :=
  Γ.span Γ.V (Γ.E \ {e})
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
theorem edges_append {u v w : α} (W : GraphWalk G u v) (W' : GraphWalk G v w) :
    (W.append W').edges = W.edges ++ W'.edges := by
  induction W with
  | nil h => rfl
  | cons h r ih => simp [append, ih]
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
end GraphMinor.GM11
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface

variable {S : Type} [TopologicalSpace S]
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
end GraphMinor.GM11
end
section
namespace GraphMinor.Surface
open Set Function Complex Real Topology

noncomputable def circleOpenArc (x y : Circle) : Set Circle :=
  Circle.path x y '' Ioo 0 1
theorem disjoint_circleOpenArc {x y : Circle} (h : x ≠ y) :
    Disjoint (circleOpenArc x y) (circleOpenArc y x) := by
  refine (Circle.disjoint_path_image_Ioc h).mono ?_ ?_ <;>
    exact image_mono Ioo_subset_Ioc_self
theorem compl_range_circlePath {x y : Circle} (h : x ≠ y) :
    (range (Circle.path x y))ᶜ = circleOpenArc y x :=
  Circle.compl_range_path h
theorem isOpen_circleOpenArc {x y : Circle} (h : x ≠ y) :
    IsOpen (circleOpenArc x y) := by
  rw [← compl_range_circlePath h.symm, isOpen_compl_iff]
  exact (isCompact_range (Circle.path y x).continuous).isClosed
theorem nonempty_circleOpenArc {x y : Circle} (h : x ≠ y) :
    (circleOpenArc x y).Nonempty := by
  rw [← compl_range_circlePath h.symm, nonempty_compl]
  exact (Circle.range_path_ssubset_univ y x).ne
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
structure CircleCoord (C : Type) where
  angle : C → ℝ
  injective : Injective angle
noncomputable def circleStdCoord : CircleCoord Circle where
  angle z := arg (z : ℂ)
  injective := Circle.injective_arg
def onOpenArc {C : Type} (coord : CircleCoord C) (a c x : C) : Prop :=
  min (coord.angle a) (coord.angle c) < coord.angle x ∧
    coord.angle x < max (coord.angle a) (coord.angle c)
noncomputable instance {C : Type} (coord : CircleCoord C) (a c x : C) :
    Decidable (onOpenArc coord a c x) := by
  unfold onOpenArc
  infer_instance
def circleCrosses {C : Type} (coord : CircleCoord C) (a c b d : C) : Prop :=
  a ≠ c ∧ b ≠ d ∧ a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d ∧
    (onOpenArc coord a c b ↔ ¬ onOpenArc coord a c d)
private lemma onOpenArc_iff_lt {C : Type} (coord : CircleCoord C) {a c x : C} :
    onOpenArc coord a c x ↔
      (coord.angle a < coord.angle x ∧ coord.angle x < coord.angle c) ∨
      (coord.angle c < coord.angle x ∧ coord.angle x < coord.angle a) := by
  unfold onOpenArc
  rcases le_total (coord.angle a) (coord.angle c) with hac | hca
  · rw [min_eq_left hac, max_eq_right hac]
    constructor
    · intro ⟨h1, h2⟩; exact Or.inl ⟨h1, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2⟩
      · exact absurd (h1.trans h2) (not_lt_of_ge hac)
  · rw [min_eq_right hca, max_eq_left hca]
    constructor
    · intro ⟨h1, h2⟩; exact Or.inr ⟨h1, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact absurd (h1.trans h2) (not_lt_of_ge hca)
      · exact ⟨h1, h2⟩
theorem circleCrosses_comm {C : Type} (coord : CircleCoord C) (a c b d : C) :
    circleCrosses coord a c b d ↔ circleCrosses coord b d a c := by
  suffices ∀ a c b d : C, circleCrosses coord a c b d → circleCrosses coord b d a c by
    exact ⟨this a c b d, this b d a c⟩
  intro a c b d ⟨hac, hbd, hab, had, hcb, hcd, hcross⟩
  refine ⟨hbd, hac, hab.symm, hcb.symm, had.symm, hcd.symm, ?_⟩
  have ha_ne_c : coord.angle a ≠ coord.angle c := coord.injective.ne hac
  have hb_ne_d : coord.angle b ≠ coord.angle d := coord.injective.ne hbd
  have ha_ne_b : coord.angle a ≠ coord.angle b := coord.injective.ne hab
  have ha_ne_d : coord.angle a ≠ coord.angle d := coord.injective.ne had
  have hc_ne_b : coord.angle c ≠ coord.angle b := coord.injective.ne hcb
  have hc_ne_d : coord.angle c ≠ coord.angle d := coord.injective.ne hcd
  simp only [onOpenArc_iff_lt] at hcross ⊢
  rcases lt_or_gt_of_ne ha_ne_c with hac' | hca' <;>
  rcases lt_or_gt_of_ne hb_ne_d with hbd' | hdb' <;>
  rcases lt_or_gt_of_ne ha_ne_b with hab' | hba' <;>
  rcases lt_or_gt_of_ne ha_ne_d with had' | hda' <;>
  rcases lt_or_gt_of_ne hc_ne_b with hcb' | hbc' <;>
  rcases lt_or_gt_of_ne hc_ne_d with hcd' | hdc' <;>
  grind
theorem not_circleCrosses_trans {C : Type} (coord : CircleCoord C)
    {v₁ v₂ u₁ u₂ u₃ : C}
    (hv₁u₂ : v₁ ≠ u₂) (hv₂u₂ : v₂ ≠ u₂)
    (h12 : ¬ circleCrosses coord v₁ v₂ u₁ u₂)
    (h23 : ¬ circleCrosses coord v₁ v₂ u₂ u₃) :
    ¬ circleCrosses coord v₁ v₂ u₁ u₃ := by
  intro ⟨hv, hu13, hv1u1, hv1u3, hv2u1, hv2u3, hcross13⟩
  rcases eq_or_ne u₁ u₂ with rfl | hu12
  · exact h23 ⟨hv, hu13, hv1u1, hv1u3, hv2u1, hv2u3, hcross13⟩
  rcases eq_or_ne u₂ u₃ with rfl | hu23
  · exact h12 ⟨hv, hu13, hv1u1, hv1u3, hv2u1, hv2u3, hcross13⟩
  have h12' : ¬ (onOpenArc coord v₁ v₂ u₁ ↔ ¬ onOpenArc coord v₁ v₂ u₂) := fun h =>
    h12 ⟨hv, hu12, hv1u1, hv₁u₂, hv2u1, hv₂u₂, h⟩
  have h23' : ¬ (onOpenArc coord v₁ v₂ u₂ ↔ ¬ onOpenArc coord v₁ v₂ u₃) := fun h =>
    h23 ⟨hv, hu23, hv₁u₂, hv1u3, hv₂u₂, hv2u3, h⟩
  tauto
theorem four_point_circleCrosses {C : Type} (coord : CircleCoord C)
    {u₁ u₂ u₃ u₄ v₁ v₂ : C}
    (hu : circleCrosses coord u₁ u₃ u₂ u₄)
    (hv12 : circleCrosses coord v₁ v₂ u₁ u₂)
    (hv1u3 : v₁ ≠ u₃) (hv2u3 : v₂ ≠ u₃)
    (hv1u4 : v₁ ≠ u₄) (hv2u4 : v₂ ≠ u₄) :
    circleCrosses coord v₁ v₂ u₁ u₃ ∨ circleCrosses coord v₁ v₂ u₂ u₄ := by
  by_contra! h
  rcases h with ⟨h13, h24⟩
  rcases hu with ⟨hu13, hu24, hu12, hu14, hu32, hu34, hucross⟩
  rcases hv12 with ⟨hv, _, hv1u1, hv1u2, hv2u1, hv2u2, hvcross12⟩
  have hnc13 : ¬ (onOpenArc coord v₁ v₂ u₁ ↔ ¬ onOpenArc coord v₁ v₂ u₃) := fun hc =>
    h13 ⟨hv, hu13, hv1u1, hv1u3, hv2u1, hv2u3, hc⟩
  have hnc24 : ¬ (onOpenArc coord v₁ v₂ u₂ ↔ ¬ onOpenArc coord v₁ v₂ u₄) := fun hc =>
    h24 ⟨hv, hu24, hv1u2, hv1u4, hv2u2, hv2u4, hc⟩
  have hsame13 : onOpenArc coord v₁ v₂ u₁ ↔ onOpenArc coord v₁ v₂ u₃ := by tauto
  have hsame24 : onOpenArc coord v₁ v₂ u₂ ↔ onOpenArc coord v₁ v₂ u₄ := by tauto
  simp only [onOpenArc_iff_lt] at hucross hvcross12 hsame13 hsame24
  have hv_ne : coord.angle v₁ ≠ coord.angle v₂ := coord.injective.ne hv
  have hu1_ne_u3 : coord.angle u₁ ≠ coord.angle u₃ := coord.injective.ne hu13
  have hu2_ne_u4 : coord.angle u₂ ≠ coord.angle u₄ := coord.injective.ne hu24
  rcases lt_or_gt_of_ne hv_ne with hv' | hv' <;>
  rcases lt_or_gt_of_ne hu1_ne_u3 with hu13' | hu31' <;>
  rcases lt_or_gt_of_ne hu2_ne_u4 with hu24' | hu42' <;>
  grind
theorem connectedComponentIn_eq_left_of_union_disjoint_open {X : Type} [TopologicalSpace X]
    {A B : Set X} (hA_open : IsOpen A) (hB_open : IsOpen B)
    (hdisj : Disjoint A B) (hA_conn : IsPreconnected A) {z : X} (hz : z ∈ A) :
    connectedComponentIn (A ∪ B) z = A := by
  apply Subset.antisymm
  · have hcc_conn : IsPreconnected (connectedComponentIn (A ∪ B) z) :=
      isPreconnected_connectedComponentIn
    have hcc_sub : connectedComponentIn (A ∪ B) z ⊆ A ∪ B :=
      connectedComponentIn_subset (A ∪ B) z
    have hz_cc : z ∈ connectedComponentIn (A ∪ B) z :=
      mem_connectedComponentIn (Or.inl hz)
    by_contra hnot
    obtain ⟨w, hw_cc, hw_notA⟩ := not_subset.mp hnot
    have hw_B : w ∈ B := (hcc_sub hw_cc).resolve_left hw_notA
    rcases hcc_conn A B hA_open hB_open hcc_sub ⟨z, hz_cc, hz⟩ ⟨w, hw_cc, hw_B⟩ with
      ⟨u, _, huA, huB⟩
    exact hdisj.ne_of_mem huA huB rfl
  · exact hA_conn.subset_connectedComponentIn hz subset_union_left
theorem connectedComponentIn_compl_pair_eq_left {x y z : Circle} (hxy : x ≠ y)
    (hz : z ∈ circleOpenArc x y) :
    connectedComponentIn ({x, y} : Set Circle)ᶜ z = circleOpenArc x y := by
  rw [compl_pair_eq_union_circleOpenArc hxy]
  exact connectedComponentIn_eq_left_of_union_disjoint_open
    (isOpen_circleOpenArc hxy) (isOpen_circleOpenArc hxy.symm)
    (disjoint_circleOpenArc hxy) (isPathConnected_circleOpenArc x y).isConnected.isPreconnected hz
theorem connectedComponentIn_compl_pair_eq_right {x y z : Circle} (hxy : x ≠ y)
    (hz : z ∈ circleOpenArc y x) :
    connectedComponentIn ({x, y} : Set Circle)ᶜ z = circleOpenArc y x := by
  have heq : ({x, y} : Set Circle) = {y, x} := pair_comm x y
  rw [heq]
  exact connectedComponentIn_compl_pair_eq_left hxy.symm hz
noncomputable def circleCoordFrom (c : Circle) : CircleCoord Circle where
  angle z := c.angleDiff z
  injective z₁ z₂ h := by
    have h1 := congrArg (fun θ => Circle.exp θ * c) h
    simpa only [Circle.exp_angleDiff_mul] using h1
@[simp]
theorem circleCoordFrom_self (c : Circle) : (circleCoordFrom c).angle c = 0 := by
  change c.angleDiff c = 0
  simp [Circle.angleDiff]
theorem mem_circleOpenArc_iff_angleDiff {x y z : Circle} (hxy : x ≠ y) :
    z ∈ circleOpenArc x y ↔ 0 < x.angleDiff z ∧ x.angleDiff z < x.angleDiff y := by
  have haux : ∀ {a b w : Circle} (hab : a ≠ b),
      0 < a.angleDiff w → a.angleDiff w < a.angleDiff b → w ∈ circleOpenArc a b := by
    intro a b w hab hpos hlt
    have hab_pos : 0 < a.angleDiff b := Circle.angleDiff_pos hab
    let t_real : ℝ := a.angleDiff w / a.angleDiff b
    have ht0 : 0 < t_real := div_pos hpos hab_pos
    have ht1 : t_real < 1 := (div_lt_one hab_pos).mpr hlt
    let t : unitInterval := ⟨t_real, ht0.le, ht1.le⟩
    refine ⟨t, ⟨unitInterval.coe_pos.mp ht0, unitInterval.coe_lt_one.mp ht1⟩, ?_⟩
    rw [Circle.path_apply]
    have hseg : Path.segment a.val.arg (a.angleDiff b + a.val.arg) t =
        a.angleDiff w + a.val.arg := by
      simp only [Path.segment, Path.coe_mk_mk, AffineMap.lineMap_apply,
        vsub_eq_sub, smul_eq_mul, vadd_eq_add]
      have hmul : (t : ℝ) * a.angleDiff b = a.angleDiff w := div_mul_cancel₀ _ hab_pos.ne'
      linarith
    rw [hseg, Circle.exp_add, Circle.exp_arg, Circle.exp_angleDiff_mul]
  constructor
  · intro hz
    have hzx : x ≠ z := by
      rintro rfl
      have hnot : x ∉ circleOpenArc x y := by
        rw [← compl_range_circlePath hxy.symm, mem_compl_iff, not_not]
        exact (Circle.path y x).target_mem_range
      exact hnot hz
    have hzy : y ≠ z := by
      rintro rfl
      have hnot : y ∉ circleOpenArc x y := by
        rw [← compl_range_circlePath hxy.symm, mem_compl_iff, not_not]
        exact (Circle.path y x).source_mem_range
      exact hnot hz
    refine ⟨Circle.angleDiff_pos hzx, ?_⟩
    by_contra! hle
    have hlt : x.angleDiff y < x.angleDiff z :=
      lt_of_le_of_ne hle ((circleCoordFrom x).injective.ne hzy)
    have hyz_pos : 0 < y.angleDiff z := Circle.angleDiff_pos hzy
    have hyz_lt : y.angleDiff z < y.angleDiff x := by
      grind [Circle.angleDiff, Circle.arg_eq_arg,
        Complex.neg_pi_lt_arg x.val, Complex.arg_le_pi x.val,
        Complex.neg_pi_lt_arg y.val, Complex.arg_le_pi y.val,
        Complex.neg_pi_lt_arg z.val, Complex.arg_le_pi z.val]
    have hz_yx : z ∈ circleOpenArc y x := haux hxy.symm hyz_pos hyz_lt
    exact (disjoint_circleOpenArc hxy).ne_of_mem hz hz_yx rfl
  · rintro ⟨hpos, hlt⟩
    exact haux hxy hpos hlt
theorem onOpenArc_circleStdCoord_iff_angleDiff {a c b : Circle}
    (hab : a ≠ b) (hcb : c ≠ b) :
    onOpenArc circleStdCoord a c b ↔
      (if a.val.arg ≤ c.val.arg then a.angleDiff b < a.angleDiff c
       else a.angleDiff c < a.angleDiff b) := by
  rw [onOpenArc_iff_lt]
  dsimp only [circleStdCoord]
  grind [Circle.angleDiff, Circle.arg_eq_arg,
    Complex.neg_pi_lt_arg a.val, Complex.arg_le_pi a.val,
    Complex.neg_pi_lt_arg c.val, Complex.arg_le_pi c.val,
    Complex.neg_pi_lt_arg b.val, Complex.arg_le_pi b.val]
theorem angleDiff_eq_of_angleDiff {x a b : Circle} :
    a.angleDiff b =
      if x.angleDiff a ≤ x.angleDiff b then x.angleDiff b - x.angleDiff a
      else 2 * Real.pi + x.angleDiff b - x.angleDiff a := by
  grind [Circle.angleDiff, Circle.arg_eq_arg,
    Complex.neg_pi_lt_arg x.val, Complex.arg_le_pi x.val,
    Complex.neg_pi_lt_arg a.val, Complex.arg_le_pi a.val,
    Complex.neg_pi_lt_arg b.val, Complex.arg_le_pi b.val]
theorem onOpenArc_circleCoordFrom_iff_angleDiff {x a c b : Circle}
    (hac : a ≠ c) (hab : a ≠ b) (hcb : c ≠ b) :
    onOpenArc (circleCoordFrom x) a c b ↔
      (if x.angleDiff a ≤ x.angleDiff c then a.angleDiff b < a.angleDiff c
       else a.angleDiff c < a.angleDiff b) := by
  rw [onOpenArc_iff_lt]
  dsimp only [circleCoordFrom]
  have hab_eq := angleDiff_eq_of_angleDiff (x := x) (a := a) (b := b)
  have hac_eq := angleDiff_eq_of_angleDiff (x := x) (a := a) (b := c)
  have hxa_lt := Circle.angleDiff_lt_two_pi x a
  have hxc_lt := Circle.angleDiff_lt_two_pi x c
  have hxb_lt := Circle.angleDiff_lt_two_pi x b
  have hxa_ge := Circle.angleDiff_nonneg x a
  have hxc_ge := Circle.angleDiff_nonneg x c
  have hxb_ge := Circle.angleDiff_nonneg x b
  have hac_ne : x.angleDiff a ≠ x.angleDiff c := (circleCoordFrom x).injective.ne hac
  have hab_ne : x.angleDiff a ≠ x.angleDiff b := (circleCoordFrom x).injective.ne hab
  have hcb_ne : x.angleDiff c ≠ x.angleDiff b := (circleCoordFrom x).injective.ne hcb
  grind [-Circle.angleDiff]
theorem circleCrosses_circleStdCoord_iff_angleDiff {a c b d : Circle} :
    circleCrosses circleStdCoord a c b d ↔
      a ≠ c ∧ b ≠ d ∧ a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d ∧
      (a.angleDiff b < a.angleDiff c ↔ ¬ a.angleDiff d < a.angleDiff c) := by
  simp only [circleCrosses]
  constructor <;> rintro ⟨hac, hbd, hab, had, hcb, hcd, hcross⟩ <;>
    refine ⟨hac, hbd, hab, had, hcb, hcd, ?_⟩
  · rw [onOpenArc_circleStdCoord_iff_angleDiff hab hcb,
      onOpenArc_circleStdCoord_iff_angleDiff had hcd] at hcross
    have hcb_ne : a.angleDiff c ≠ a.angleDiff b := (circleCoordFrom a).injective.ne hcb
    have hcd_ne : a.angleDiff c ≠ a.angleDiff d := (circleCoordFrom a).injective.ne hcd
    grind [-Circle.angleDiff]
  · rw [onOpenArc_circleStdCoord_iff_angleDiff hab hcb,
      onOpenArc_circleStdCoord_iff_angleDiff had hcd]
    have hcb_ne : a.angleDiff c ≠ a.angleDiff b := (circleCoordFrom a).injective.ne hcb
    have hcd_ne : a.angleDiff c ≠ a.angleDiff d := (circleCoordFrom a).injective.ne hcd
    grind [-Circle.angleDiff]
theorem circleCrosses_circleCoordFrom_iff {c a c' b d : Circle} :
    circleCrosses (circleCoordFrom c) a c' b d ↔ circleCrosses circleStdCoord a c' b d := by
  rw [circleCrosses_circleStdCoord_iff_angleDiff]
  simp only [circleCrosses]
  constructor <;> rintro ⟨hac, hbd, hab, had, hcb, hcd, hcross⟩ <;>
    refine ⟨hac, hbd, hab, had, hcb, hcd, ?_⟩
  · rw [onOpenArc_circleCoordFrom_iff_angleDiff (x := c) hac hab hcb,
      onOpenArc_circleCoordFrom_iff_angleDiff (x := c) hac had hcd] at hcross
    have hcb_ne : a.angleDiff c' ≠ a.angleDiff b := (circleCoordFrom a).injective.ne hcb
    have hcd_ne : a.angleDiff c' ≠ a.angleDiff d := (circleCoordFrom a).injective.ne hcd
    grind [-Circle.angleDiff]
  · rw [onOpenArc_circleCoordFrom_iff_angleDiff (x := c) hac hab hcb,
      onOpenArc_circleCoordFrom_iff_angleDiff (x := c) hac had hcd]
    have hcb_ne : a.angleDiff c' ≠ a.angleDiff b := (circleCoordFrom a).injective.ne hcb
    have hcd_ne : a.angleDiff c' ≠ a.angleDiff d := (circleCoordFrom a).injective.ne hcd
    grind [-Circle.angleDiff]
theorem connectedComponentIn_compl_pair_ne_iff_circleCrosses {a c b d : Circle}
    (hac : a ≠ c) (hbd : b ≠ d) (hab : a ≠ b) (had : a ≠ d) (hcb : c ≠ b) (hcd : c ≠ d) :
    connectedComponentIn ({a, c} : Set Circle)ᶜ b ≠
      connectedComponentIn ({a, c} : Set Circle)ᶜ d ↔
      circleCrosses circleStdCoord a c b d := by
  have hb_mem : b ∈ circleOpenArc a c ∪ circleOpenArc c a := by
    rw [← compl_pair_eq_union_circleOpenArc hac]
    simp [hab.symm, hcb.symm]
  have hd_mem : d ∈ circleOpenArc a c ∪ circleOpenArc c a := by
    rw [← compl_pair_eq_union_circleOpenArc hac]
    simp [had.symm, hcd.symm]
  have hne_arcs : circleOpenArc a c ≠ circleOpenArc c a := by
    obtain ⟨z, hz⟩ := nonempty_circleOpenArc hac
    intro heq
    exact (disjoint_circleOpenArc hac).ne_of_mem hz (heq ▸ hz) rfl
  have hcc_iff : (connectedComponentIn ({a, c} : Set Circle)ᶜ b ≠
      connectedComponentIn ({a, c} : Set Circle)ᶜ d) ↔
      (b ∈ circleOpenArc a c ↔ d ∉ circleOpenArc a c) := by
    rcases hb_mem with hb1 | hb2 <;> rcases hd_mem with hd1 | hd2
    · rw [connectedComponentIn_compl_pair_eq_left hac hb1,
        connectedComponentIn_compl_pair_eq_left hac hd1]
      simp [hb1, hd1]
    · rw [connectedComponentIn_compl_pair_eq_left hac hb1,
        connectedComponentIn_compl_pair_eq_right hac hd2]
      have hd1 : d ∉ circleOpenArc a c :=
        fun h => (disjoint_circleOpenArc hac).ne_of_mem h hd2 rfl
      simp [hne_arcs, hb1, hd1]
    · rw [connectedComponentIn_compl_pair_eq_right hac hb2,
        connectedComponentIn_compl_pair_eq_left hac hd1]
      have hb1 : b ∉ circleOpenArc a c :=
        fun h => (disjoint_circleOpenArc hac).ne_of_mem h hb2 rfl
      simp [hne_arcs.symm, hb1, hd1]
    · rw [connectedComponentIn_compl_pair_eq_right hac hb2,
        connectedComponentIn_compl_pair_eq_right hac hd2]
      have hb1 : b ∉ circleOpenArc a c :=
        fun h => (disjoint_circleOpenArc hac).ne_of_mem h hb2 rfl
      have hd1 : d ∉ circleOpenArc a c :=
        fun h => (disjoint_circleOpenArc hac).ne_of_mem h hd2 rfl
      simp [hb1, hd1]
  rw [hcc_iff, mem_circleOpenArc_iff_angleDiff hac, mem_circleOpenArc_iff_angleDiff hac,
    circleCrosses_circleStdCoord_iff_angleDiff]
  have hb_pos := Circle.angleDiff_pos hab
  have hd_pos := Circle.angleDiff_pos had
  grind [-Circle.angleDiff]
theorem isEmbedding_image_connectedComponentIn {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsEmbedding f) {s : Set X} {x : X} (hx : x ∈ s) :
    f '' connectedComponentIn s x = connectedComponentIn (f '' s) (f x) := by
  refine (hf.continuous.continuousOn.image_connectedComponentIn_subset hx).antisymm ?_
  let K := connectedComponentIn (f '' s) (f x)
  have hK_sub : K ⊆ f '' s := connectedComponentIn_subset (f '' s) (f x)
  have hK_range : K ⊆ range f := hK_sub.trans (image_subset_range f s)
  have hK_eq : f '' (f ⁻¹' K) = K := image_preimage_eq_of_subset hK_range
  have hpre_conn : IsPreconnected (f ⁻¹' K) := by
    rw [← hf.isInducing.isPreconnected_image, hK_eq]
    exact isPreconnected_connectedComponentIn
  have hx_pre : x ∈ f ⁻¹' K := mem_connectedComponentIn (mem_image_of_mem f hx)
  have hpre_sub : f ⁻¹' K ⊆ s := by
    rw [← preimage_image_eq s hf.injective]
    exact preimage_mono hK_sub
  change K ⊆ _
  rw [← hK_eq]
  exact image_mono (hpre_conn.subset_connectedComponentIn hx_pre hpre_sub)
def nextSegment (V : Set Circle) (v : Circle) : Set Circle :=
  {z : Circle | z ≠ v ∧ ∀ w ∈ V \ {v}, v.angleDiff z < v.angleDiff w}
def prevSegment (V : Set Circle) (v : Circle) : Set Circle :=
  {z : Circle | z ≠ v ∧ ∀ w ∈ V \ {v}, z.angleDiff v < w.angleDiff v}
theorem nextSegment_subset_compl {V : Set Circle} {v : Circle} :
    nextSegment V v ⊆ Vᶜ := by
  intro z ⟨hzv, hzw⟩ hzV
  have hmem : z ∈ V \ {v} := ⟨hzV, hzv⟩
  exact lt_irrefl _ (hzw z hmem)
theorem prevSegment_subset_compl {V : Set Circle} {v : Circle} :
    prevSegment V v ⊆ Vᶜ := by
  intro z ⟨hzv, hzw⟩ hzV
  have hmem : z ∈ V \ {v} := ⟨hzV, hzv⟩
  exact lt_irrefl _ (hzw z hmem)
theorem nextSegment_singleton (v : Circle) : nextSegment {v} v = {v}ᶜ := by
  ext z
  simp [nextSegment]
theorem prevSegment_singleton (v : Circle) : prevSegment {v} v = {v}ᶜ := by
  ext z
  simp [prevSegment]
theorem exists_min_on_finite {S : Set Circle} (hS : S.Finite) (hne : S.Nonempty)
    (f : Circle → ℝ) : ∃ m ∈ S, ∀ w ∈ S, f m ≤ f w := by
  obtain ⟨m, hm, hmin⟩ := hS.toFinset.exists_min_image f (hS.toFinset_nonempty.mpr hne)
  exact ⟨m, hS.mem_toFinset.mp hm, fun w hw => hmin w (hS.mem_toFinset.mpr hw)⟩
theorem exists_max_on_finite {S : Set Circle} (hS : S.Finite) (hne : S.Nonempty)
    (f : Circle → ℝ) : ∃ m ∈ S, ∀ w ∈ S, f w ≤ f m := by
  obtain ⟨m, hm, hmax⟩ := hS.toFinset.exists_max_image f (hS.toFinset_nonempty.mpr hne)
  exact ⟨m, hS.mem_toFinset.mp hm, fun w hw => hmax w (hS.mem_toFinset.mpr hw)⟩
theorem nextSegment_eq_circleOpenArc_of_min {V : Set Circle} {v v_next : Circle}
    (hv_next : v_next ∈ V \ {v})
    (hmin : ∀ w ∈ V \ {v}, v.angleDiff v_next ≤ v.angleDiff w) :
    nextSegment V v = circleOpenArc v v_next := by
  have hne : v ≠ v_next := Ne.symm hv_next.2
  ext z
  rw [mem_circleOpenArc_iff_angleDiff hne]
  simp only [nextSegment, mem_ofPred_eq]
  constructor
  · rintro ⟨hzv, hzw⟩
    exact ⟨Circle.angleDiff_pos (Ne.symm hzv), hzw v_next hv_next⟩
  · rintro ⟨hpos, hlt⟩
    refine ⟨?_, fun w hw => lt_of_lt_of_le hlt (hmin w hw)⟩
    rintro rfl
    simp [Circle.angleDiff] at hpos
theorem nextSegment_nonempty {V : Set Circle} (hV : V.Finite) {v : Circle} (hv : v ∈ V) :
    (nextSegment V v).Nonempty := by
  rcases (V \ {v}).eq_empty_or_nonempty with hemp | hne
  · have hV_eq : V = {v} := Subset.antisymm (sdiff_eq_empty.mp hemp) (singleton_subset_iff.mpr hv)
    rw [hV_eq, nextSegment_singleton]
    exact ⟨-v, Circle.neg_ne_self v⟩
  · obtain ⟨v_next, hv_next, hmin⟩ := exists_min_on_finite (hV.sdiff) hne (Circle.angleDiff v)
    rw [nextSegment_eq_circleOpenArc_of_min hv_next hmin]
    exact nonempty_circleOpenArc (Ne.symm hv_next.2)
theorem connectedComponentIn_compl_eq_nextSegment {V : Set Circle} (hV : V.Finite)
    {v z : Circle} (hv : v ∈ V) (hz : z ∈ nextSegment V v) :
    connectedComponentIn Vᶜ z = nextSegment V v := by
  rcases (V \ {v}).eq_empty_or_nonempty with hemp | hne
  · have hV_eq : V = {v} := Subset.antisymm (sdiff_eq_empty.mp hemp) (singleton_subset_iff.mpr hv)
    rw [hV_eq, nextSegment_singleton] at hz ⊢
    exact (Circle.isPathConnected_compl_singleton v).isConnected.isPreconnected.connectedComponentIn hz
  · obtain ⟨v_next, hv_next, hmin⟩ := exists_min_on_finite (hV.sdiff) hne (Circle.angleDiff v)
    have hne_v : v ≠ v_next := Ne.symm hv_next.2
    have hseg_eq := nextSegment_eq_circleOpenArc_of_min hv_next hmin
    rw [hseg_eq] at hz ⊢
    have hA_sub : circleOpenArc v v_next ⊆ Vᶜ := hseg_eq ▸ nextSegment_subset_compl
    have hcompl_union : Vᶜ = circleOpenArc v v_next ∪ (Vᶜ ∩ circleOpenArc v_next v) := by
      ext x
      constructor
      · intro hxV
        have hxv : x ≠ v := fun h => hxV (h ▸ hv)
        have hxv' : x ≠ v_next := fun h => hxV (h ▸ hv_next.1)
        have hx_pair : x ∈ ({v, v_next} : Set Circle)ᶜ := by simp [hxv, hxv']
        rw [compl_pair_eq_union_circleOpenArc hne_v] at hx_pair
        rcases hx_pair with hx1 | hx2
        · exact Or.inl hx1
        · exact Or.inr ⟨hxV, hx2⟩
      · rintro (hx1 | ⟨hxV, _⟩)
        · exact hA_sub hx1
        · exact hxV
    rw [hcompl_union]
    exact connectedComponentIn_eq_left_of_union_disjoint_open
      (isOpen_circleOpenArc hne_v)
      (hV.isClosed.isOpen_compl.inter (isOpen_circleOpenArc hne_v.symm))
      ((disjoint_circleOpenArc hne_v).mono_right inter_subset_right)
      (isPathConnected_circleOpenArc v v_next).isConnected.isPreconnected
      hz
theorem exists_unique_nextSegment_of_mem_compl {V : Set Circle} (hV : V.Finite)
    (hne : V.Nonempty) {z : Circle} (hz : z ∈ Vᶜ) :
    ∃! v, v ∈ V ∧ z ∈ nextSegment V v := by
  obtain ⟨v, hv, hmin⟩ := exists_min_on_finite hV hne (fun w => w.angleDiff z)
  have hzv : z ≠ v := fun h => hz (h ▸ hv)
  have hz_mem : z ∈ nextSegment V v := by
    refine ⟨hzv, fun w hw => ?_⟩
    by_contra! hle
    have hwz : w ≠ z := fun h => hz (h ▸ hw.1)
    have hvw_pos : 0 < v.angleDiff w := Circle.angleDiff_pos (Ne.symm hw.2)
    have hmin_w : v.angleDiff z ≤ w.angleDiff z := hmin w hw.1
    have heq := angleDiff_eq_of_angleDiff (x := v) (a := w) (b := z)
    grind [-Circle.angleDiff]
  refine ⟨v, ⟨hv, hz_mem⟩, ?_⟩
  rintro v' ⟨hv', hzv', hzw'⟩
  by_contra hne'
  have h1 : v.angleDiff z < v.angleDiff v' := hz_mem.2 v' ⟨hv', hne'⟩
  have h2 : v'.angleDiff z < v'.angleDiff v := hzw' v ⟨hv, Ne.symm hne'⟩
  have hzv_pos := Circle.angleDiff_pos hzv.symm
  have hsum := Circle.angleDiff_add_angleDiff (Ne.symm hne')
  have heq := angleDiff_eq_of_angleDiff (x := v) (a := v') (b := z)
  grind [-Circle.angleDiff]
theorem mem_prevSegment_iff {V : Set Circle} {v z : Circle} :
    z ∈ prevSegment V v ↔ z ≠ v ∧ ∀ w ∈ V \ {v}, v.angleDiff w < v.angleDiff z := by
  simp only [prevSegment, mem_ofPred_eq]
  refine and_congr_right fun hzv => forall₂_congr fun w hw => ?_
  have h1 := Circle.angleDiff_add_angleDiff hzv
  have h2 := Circle.angleDiff_add_angleDiff hw.2
  constructor <;> intro h <;> linarith
theorem prevSegment_eq_nextSegment_of_max {V : Set Circle} {v v_prev : Circle}
    (hv : v ∈ V) (hv_prev : v_prev ∈ V \ {v})
    (hmax : ∀ w ∈ V \ {v}, v.angleDiff w ≤ v.angleDiff v_prev) :
    prevSegment V v = nextSegment V v_prev := by
  ext z
  rw [mem_prevSegment_iff]
  simp only [nextSegment, mem_ofPred_eq]
  have hvv' : v_prev ≠ v := hv_prev.2
  have hsum_vv' := Circle.angleDiff_add_angleDiff hvv'
  have hvp_pos := Circle.angleDiff_pos hvv'.symm
  constructor
  · rintro ⟨hzv, hzw⟩
    have hlt : v.angleDiff v_prev < v.angleDiff z := hzw v_prev hv_prev
    have hzv_prev : z ≠ v_prev := by
      rintro rfl
      exact lt_irrefl _ hlt
    have hzv_lt := Circle.angleDiff_lt_two_pi v z
    have heq_z := angleDiff_eq_of_angleDiff (x := v) (a := v_prev) (b := z)
    refine ⟨hzv_prev, fun w hw => ?_⟩
    rcases eq_or_ne w v with rfl | hwv
    · grind [-Circle.angleDiff]
    · have hw_mem : w ∈ V \ {v} := ⟨hw.1, hwv⟩
      have hle_w := hmax w hw_mem
      have hw_pos := Circle.angleDiff_pos hwv.symm
      have heq_w := angleDiff_eq_of_angleDiff (x := v) (a := v_prev) (b := w)
      have hlt_w : v.angleDiff w < v.angleDiff v_prev :=
        lt_of_le_of_ne hle_w ((circleCoordFrom v).injective.ne hw.2)
      grind [-Circle.angleDiff]
  · rintro ⟨hzv_prev, hzw⟩
    have hlt_v : v_prev.angleDiff z < v_prev.angleDiff v :=
      hzw v ⟨hv, hvv'.symm⟩
    have hzv : z ≠ v := by
      rintro rfl
      exact lt_irrefl _ hlt_v
    have hzp_pos := Circle.angleDiff_pos hzv_prev.symm
    have hzv_pos := Circle.angleDiff_pos hzv.symm
    have heq_z := angleDiff_eq_of_angleDiff (x := v) (a := v_prev) (b := z)
    have hgt : v.angleDiff v_prev < v.angleDiff z := by grind [-Circle.angleDiff]
    exact ⟨hzv, fun w hw => lt_of_le_of_lt (hmax w hw) hgt⟩
theorem exists_nextSegment_eq_prevSegment {V : Set Circle} (hV : V.Finite)
    {v : Circle} (hv : v ∈ V) :
    ∃ v_prev ∈ V, prevSegment V v = nextSegment V v_prev := by
  rcases (V \ {v}).eq_empty_or_nonempty with hemp | hne
  · have hV_eq : V = {v} := Subset.antisymm (sdiff_eq_empty.mp hemp) (singleton_subset_iff.mpr hv)
    refine ⟨v, hv, ?_⟩
    rw [hV_eq, prevSegment_singleton, nextSegment_singleton]
  · obtain ⟨v_prev, hv_prev, hmax⟩ := exists_max_on_finite (hV.sdiff) hne (Circle.angleDiff v)
    exact ⟨v_prev, hv_prev.1, prevSegment_eq_nextSegment_of_max hv hv_prev hmax⟩
theorem exists_unique_prevSegment_of_mem_compl {V : Set Circle} (hV : V.Finite)
    (hne : V.Nonempty) {z : Circle} (hz : z ∈ Vᶜ) :
    ∃! v, v ∈ V ∧ z ∈ prevSegment V v := by
  obtain ⟨v, hv, hmin⟩ := exists_min_on_finite hV hne (fun w => z.angleDiff w)
  have hzv : z ≠ v := fun h => hz (h ▸ hv)
  have hz_mem : z ∈ prevSegment V v := by
    refine ⟨hzv, fun w hw => ?_⟩
    by_contra! hle
    have hwv : v ≠ w := Ne.symm hw.2
    have hmin_w : z.angleDiff v ≤ z.angleDiff w := hmin w hw.1
    have hzv_ne_zw : z.angleDiff v ≠ z.angleDiff w := (circleCoordFrom z).injective.ne hwv
    have hzv_lt_zw : z.angleDiff v < z.angleDiff w := lt_of_le_of_ne hmin_w hzv_ne_zw
    have hzw_lt := Circle.angleDiff_lt_two_pi z w
    have hsum_zv := Circle.angleDiff_add_angleDiff hzv
    have hsum_wv := Circle.angleDiff_add_angleDiff hw.2
    have heq := angleDiff_eq_of_angleDiff (x := z) (a := w) (b := v)
    grind [-Circle.angleDiff]
  refine ⟨v, ⟨hv, hz_mem⟩, ?_⟩
  rintro v' ⟨hv', hzv', hzw'⟩
  by_contra hne'
  have h1 : z.angleDiff v < v'.angleDiff v := hz_mem.2 v' ⟨hv', hne'⟩
  have h2 : z.angleDiff v' < v.angleDiff v' := hzw' v ⟨hv, Ne.symm hne'⟩
  have hzv_pos := Circle.angleDiff_pos hzv
  have hsum := Circle.angleDiff_add_angleDiff (Ne.symm hne')
  have heq := angleDiff_eq_of_angleDiff (x := z) (a := v) (b := v')
  grind [-Circle.angleDiff]
theorem angleDiff_exp_mul {v : Circle} {θ : ℝ} (h0 : 0 < θ) (h2pi : θ < 2 * Real.pi) :
    v.angleDiff (Circle.exp θ * v) = θ := by
  let z := Circle.exp θ * v
  have hexp : Circle.exp (v.angleDiff z) = Circle.exp θ :=
    mul_right_cancel (Circle.exp_angleDiff_mul (x := v) (y := z))
  have hinj := Circle.exp_injOn_Ioc (a := 0) (b := 2 * Real.pi) (by linarith)
  have hzv : v ≠ z := by
    intro h
    have h1 : Circle.exp θ = Circle.exp (2 * Real.pi) := by
      rw [Circle.exp_two_pi, ← mul_left_inj v, one_mul]
      exact h.symm
    have hθ_mem : θ ∈ Ioc 0 (2 * Real.pi) := ⟨h0, h2pi.le⟩
    have h2pi_mem : 2 * Real.pi ∈ Ioc 0 (2 * Real.pi) := ⟨Real.two_pi_pos, le_rfl⟩
    exact h2pi.ne (hinj hθ_mem h2pi_mem h1)
  have hz_mem : v.angleDiff z ∈ Ioc 0 (2 * Real.pi) :=
    ⟨Circle.angleDiff_pos hzv, (Circle.angleDiff_lt_two_pi v z).le⟩
  have hθ_mem : θ ∈ Ioc 0 (2 * Real.pi) := ⟨h0, h2pi.le⟩
  exact hinj hz_mem hθ_mem hexp
def arcOfLength (v : Circle) (L : ℝ) : Set Circle :=
  {z : Circle | 0 < v.angleDiff z ∧ v.angleDiff z < L}
noncomputable def homeomorphIooArcOfLength (v : Circle) {L : ℝ} (hL0 : 0 < L)
    (hL2pi : L ≤ 2 * Real.pi) : Ioo (0 : ℝ) 1 ≃ₜ arcOfLength v L where
  toFun t := ⟨Circle.exp (L * t.1) * v, by
    have ht0 : 0 < L * t.1 := mul_pos hL0 t.2.1
    have htL : L * t.1 < L := by nlinarith [t.2.2]
    have ht2pi : L * t.1 < 2 * Real.pi := htL.trans_le hL2pi
    simp only [arcOfLength, mem_ofPred_eq, angleDiff_exp_mul ht0 ht2pi]
    exact ⟨ht0, htL⟩⟩
  invFun z := ⟨v.angleDiff z.1 / L,
    div_pos z.2.1 hL0, (div_lt_one hL0).mpr z.2.2⟩
  left_inv t := by
    ext
    have ht0 : 0 < L * t.1 := mul_pos hL0 t.2.1
    have htL : L * t.1 < L := by nlinarith [t.2.2]
    have ht2pi : L * t.1 < 2 * Real.pi := htL.trans_le hL2pi
    dsimp only
    rw [angleDiff_exp_mul ht0 ht2pi, mul_div_cancel_left₀ t.1 hL0.ne']
  right_inv z := by
    ext
    dsimp only
    rw [mul_div_cancel₀ _ hL0.ne', Circle.exp_angleDiff_mul]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)).mul
      continuous_const
  continuous_invFun := by
    rw [continuous_def]
    intro U hU
    let e : Ioo (0 : ℝ) 1 ≃ arcOfLength v L :=
      { toFun := fun t => ⟨Circle.exp (L * t.1) * v, by
          have ht0 : 0 < L * t.1 := mul_pos hL0 t.2.1
          have htL : L * t.1 < L := by nlinarith [t.2.2]
          have ht2pi : L * t.1 < 2 * Real.pi := htL.trans_le hL2pi
          simp only [arcOfLength, mem_ofPred_eq, angleDiff_exp_mul ht0 ht2pi]
          exact ⟨ht0, htL⟩⟩
        invFun := fun z => ⟨v.angleDiff z.1 / L,
          div_pos z.2.1 hL0, (div_lt_one hL0).mpr z.2.2⟩
        left_inv := fun t => by
          ext
          have ht0 : 0 < L * t.1 := mul_pos hL0 t.2.1
          have htL : L * t.1 < L := by nlinarith [t.2.2]
          have ht2pi : L * t.1 < 2 * Real.pi := htL.trans_le hL2pi
          dsimp only
          rw [angleDiff_exp_mul ht0 ht2pi, mul_div_cancel_left₀ t.1 hL0.ne']
        right_inv := fun z => by
          ext
          dsimp only
          rw [mul_div_cancel₀ _ hL0.ne', Circle.exp_angleDiff_mul] }
    change IsOpen (e.symm ⁻¹' U)
    rw [← Equiv.image_eq_preimage_symm]
    have hU_real : IsOpen (Subtype.val '' U) := isOpen_Ioo.isOpenMap_subtype_val U hU
    have hU_mul : IsOpen ((fun t : ℝ => L * t) '' (Subtype.val '' U)) :=
      (Homeomorph.mulLeft₀ L hL0.ne').isOpenMap _ hU_real
    have hU_exp : IsOpen (Circle.exp '' ((fun t : ℝ => L * t) '' (Subtype.val '' U))) :=
      isLocalHomeomorph_circleExp.isOpenMap _ hU_mul
    have hU_rot : IsOpen ((fun z : Circle => z * v) ''
        (Circle.exp '' ((fun t : ℝ => L * t) '' (Subtype.val '' U)))) :=
      (Homeomorph.mulRight v).isOpenMap _ hU_exp
    have heq : e '' U = Subtype.val ⁻¹' ((fun z : Circle => z * v) ''
        (Circle.exp '' ((fun t : ℝ => L * t) '' (Subtype.val '' U)))) := by
      ext z
      simp only [mem_image, Subtype.exists, mem_preimage, exists_and_right, exists_eq_right]
      constructor
      · rintro ⟨t, htIoo, htU, htz⟩
        refine ⟨Circle.exp (L * t), ⟨L * t, ⟨t, ⟨htIoo, htU⟩, rfl⟩, rfl⟩, ?_⟩
        exact congrArg Subtype.val htz
      · rintro ⟨_, ⟨_, ⟨t, ⟨htIoo, htU⟩, rfl⟩, rfl⟩, htz⟩
        refine ⟨t, htIoo, htU, Subtype.ext htz⟩
    rw [heq]
    exact hU_rot.preimage continuous_subtype_val
theorem nonempty_homeomorph_Ioo_nextSegment {V : Set Circle} (hV : V.Finite) {v : Circle}
    (hv : v ∈ V) : Nonempty (Ioo (0 : ℝ) 1 ≃ₜ nextSegment V v) := by
  rcases (V \ {v}).eq_empty_or_nonempty with hemp | hne
  · have hV_eq : V = {v} := Subset.antisymm (sdiff_eq_empty.mp hemp) (singleton_subset_iff.mpr hv)
    have hseg : nextSegment V v = arcOfLength v (2 * Real.pi) := by
      rw [hV_eq, nextSegment_singleton]
      ext z
      simp only [mem_compl_iff, mem_singleton_iff, arcOfLength, mem_ofPred_eq]
      exact ⟨fun h => ⟨Circle.angleDiff_pos (Ne.symm h), Circle.angleDiff_lt_two_pi v z⟩,
        fun ⟨hpos, _⟩ h => by subst h; simp [Circle.angleDiff] at hpos⟩
    rw [hseg]
    exact ⟨homeomorphIooArcOfLength v Real.two_pi_pos le_rfl⟩
  · obtain ⟨v_next, hv_next, hmin⟩ := exists_min_on_finite (hV.sdiff) hne (Circle.angleDiff v)
    have hne_v : v ≠ v_next := Ne.symm hv_next.2
    have hseg : nextSegment V v = arcOfLength v (v.angleDiff v_next) := by
      rw [nextSegment_eq_circleOpenArc_of_min hv_next hmin]
      ext z
      rw [mem_circleOpenArc_iff_angleDiff hne_v]
      rfl
    rw [hseg]
    exact ⟨homeomorphIooArcOfLength v (Circle.angleDiff_pos hne_v)
      (Circle.angleDiff_lt_two_pi v v_next).le⟩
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
end GraphMinor.Surface
end
@[simp] theorem GraphMinor.circle_norm (z : Circle) : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
section
namespace GraphMinor.Surface
open Set Topology Metric Filter

variable {S : Type} [TopologicalSpace S]
noncomputable def cis' (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)
theorem continuous_cis' : Continuous cis' := by
  unfold cis'
  fun_prop
theorem norm_cis' (θ : ℝ) : ‖cis' θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
end GraphMinor.Surface
end
section
namespace GraphMinor.GM06
open Set Function Real Topology unitInterval Graph GraphMinor.Surface

def IsDivision {α : Type} (Δ : Set (Set α)) : Prop :=
  Δ.Finite ∧ (∀ δ ∈ Δ, δ.Nonempty) ∧ Δ.PairwiseDisjoint id
def divisionUnion {α : Type} (Δ : Set (Set α)) : Set α :=
  ⋃₀ Δ
def IsGraphConnected {α : Type} {β : Type} (G : Graph α β) : Prop :=
  V(G).Nonempty ∧ ∀ u ∈ V(G), ∀ v ∈ V(G), Nonempty (GraphWalk G u v)
def IsGraphComponent {α : Type} {β : Type} (C G : Graph α β) : Prop :=
  C ≤ G ∧ IsGraphConnected C ∧
    ∀ C' : Graph α β, C ≤ C' → C' ≤ G → IsGraphConnected C' → C' = C
def graphComponents {α : Type} {β : Type} (G : Graph α β) : Set (Graph α β) :=
  {C : Graph α β | IsGraphComponent C G}
def IsRealization {α : Type} {β : Type} (G : Graph α β) (Δ : Set (Set α))
    (H : Graph α β) : Prop :=
  IsDivision Δ ∧ divisionUnion Δ ⊆ V(G) ∧
  H ≤ G ∧ IsGraphForest H ∧
  ∃ H_comp : Set α → Graph α β,
    InjOn H_comp Δ ∧
    (∀ δ ∈ Δ, IsGraphComponent (H_comp δ) H ∧ δ ⊆ V(H_comp δ)) ∧
    graphComponents H = H_comp '' Δ
def IsFeasible {α : Type} {β : Type} (G : Graph α β) (Δ : Set (Set α)) : Prop :=
  ∃ H : Graph α β, IsRealization G Δ H
def IsSegmentOf {S : Type} [TopologicalSpace S] (C V seg : Set S) : Prop :=
  seg ∈ componentsIn (C \ V) ∧ Nonempty (Ioo (0 : ℝ) 1 ≃ₜ seg)
def segmentsOf {S : Type} [TopologicalSpace S] (C V : Set S) : Set (Set S) :=
  {seg : Set S | IsSegmentOf C V seg}
def IsDualPointSet {S : Type} [TopologicalSpace S] (C V U : Set S) : Prop :=
  (V = ∅ → U = ∅) ∧
  (V.Nonempty → U ⊆ C \ V ∧ ∀ seg ∈ segmentsOf C V, (U ∩ seg).ncard = 1)
def CrossesOn {S : Type} [TopologicalSpace S] (C : Set S) (a c b d : S) : Prop :=
  a ∈ C ∧ b ∈ C ∧ c ∈ C ∧ d ∈ C ∧
  a ≠ c ∧ b ≠ d ∧ a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d ∧
  connectedComponentIn (C \ {a, c}) b ≠ connectedComponentIn (C \ {a, c}) d
def dualEquivRel {S : Type} [TopologicalSpace S] (C : Set S) (Δ : Set (Set S))
    (u u' : S) : Prop :=
  ¬ ∃ δ ∈ Δ, ∃ v ∈ δ, ∃ v' ∈ δ, CrossesOn C v v' u u'
def dualDivision {S : Type} [TopologicalSpace S] (C U : Set S) (Δ : Set (Set S)) :
    Set (Set S) :=
  (fun u : S => {u' ∈ U | dualEquivRel C Δ u u'}) '' U
def doubleDualDivision {S : Type} [TopologicalSpace S] (C U : Set S) (Δ : Set (Set S)) :
    Set (Set S) :=
  dualDivision C (divisionUnion Δ) (dualDivision C U Δ)
def IsCrossFree {S : Type} [TopologicalSpace S] (C : Set S) (Δ : Set (Set S)) : Prop :=
  ¬ ∃ δ ∈ Δ, ∃ δ' ∈ Δ, δ ≠ δ' ∧ ∃ s ∈ δ, ∃ t ∈ δ, ∃ s' ∈ δ', ∃ t' ∈ δ',
    CrossesOn C s t s' t'
noncomputable def divisionCount {S : Type} [TopologicalSpace S] (C : Set S)
    (Δ : Set (Set S)) (x y : S) : ℕ :=
  {δ ∈ Δ | (δ ∩ {x, y}).Nonempty ∨ ∃ u ∈ δ, ∃ v ∈ δ, CrossesOn C u v x y}.ncard
def Statement21 : Prop :=
  ∀ {S : Type} [TopologicalSpace S] (C U : Set S) (Δ : Set (Set S)),
    IsOArc C → IsDivision Δ → divisionUnion Δ ⊆ C →
    IsDualPointSet C (divisionUnion Δ) U →
    IsCrossFree C (dualDivision C U Δ)
def Statement22 : Prop :=
  ∀ {S : Type} [TopologicalSpace S] (C U : Set S) (Δ : Set (Set S)),
    IsOArc C → IsDivision Δ → (divisionUnion Δ).Finite → divisionUnion Δ ⊆ C →
    IsDualPointSet C (divisionUnion Δ) U → IsCrossFree C Δ →
    doubleDualDivision C U Δ = Δ
def Statement23 : Prop :=
  ∀ {S : Type} [TopologicalSpace S] (C U : Set S) (Δ : Set (Set S)),
    IsOArc C → IsDivision Δ → (divisionUnion Δ).Finite → divisionUnion Δ ⊆ C →
    IsDualPointSet C (divisionUnion Δ) U →
    (divisionUnion Δ ∪ U).Nonempty →
    ∃ γ ∈ Δ ∪ dualDivision C U Δ, γ.ncard = 1
def Statement24 : Prop :=
  ∀ {S : Type} [TopologicalSpace S] (C U : Set S) (Δ : Set (Set S)) (x y : S),
    IsOArc C → IsDivision Δ → (divisionUnion Δ).Finite → divisionUnion Δ ⊆ C →
    IsDualPointSet C (divisionUnion Δ) U → IsCrossFree C Δ →
    x ∈ divisionUnion Δ ∪ U → y ∈ divisionUnion Δ ∪ U →
    ((x ∈ divisionUnion Δ ∧ y ∈ divisionUnion Δ →
        (divisionCount C Δ x y : ℤ) - (divisionCount C (dualDivision C U Δ) x y : ℤ) = 1) ∧
     (x ∈ U ∧ y ∈ U →
        (divisionCount C Δ x y : ℤ) - (divisionCount C (dualDivision C U Δ) x y : ℤ) = -1) ∧
     (¬ (x ∈ divisionUnion Δ ∧ y ∈ divisionUnion Δ) → ¬ (x ∈ U ∧ y ∈ U) →
        (divisionCount C Δ x y : ℤ) - (divisionCount C (dualDivision C U Δ) x y : ℤ) = 0))
def IsClosedDiscSpace (S : Type) [TopologicalSpace S] : Prop :=
  Nonempty (ClosedUnitDisc ≃ₜ S)
def IsDiscDualDrawing {S : Type} [TopologicalSpace S] (G G_dual : Drawing S) : Prop :=
  G.IsProper ∧ G_dual.IsProper ∧
  (∀ r ∈ G.R, ∃! w, w ∈ r ∧ w ∈ G_dual.V) ∧
  (∀ w ∈ G_dual.V, ∃ r ∈ G.R, w ∈ r) ∧
  IsDualPointSet (bd S) (G.V ∩ bd S) (G_dual.V ∩ bd S) ∧
  (∀ v₁ ∈ G.V, ∀ v₂ ∈ G.V,
    connectedComponentIn (univ \ G_dual.U) v₁ = connectedComponentIn (univ \ G_dual.U) v₂ →
      v₁ = v₂) ∧
  ∃ edgeEquiv : G.E ≃ G_dual.E,
    ∀ e : G.E,
      ((edgeEquiv e).1 ∩ G.U = (edgeEquiv e).1 ∩ e.1) ∧
      (e.1 ∩ G_dual.U = e.1 ∩ (edgeEquiv e).1) ∧
      ((edgeEquiv e).1 ∩ e.1).ncard = 1 ∧
      (∀ r' ∈ G_dual.R, G_dual.EdgeRegionIncident (edgeEquiv e).1 r' → (r' ∩ e.1).Nonempty) ∧
      (∀ r₁ ∈ G.R, ∀ r₂ ∈ G.R, ∀ w₁ ∈ r₁ ∩ G_dual.V, ∀ w₂ ∈ r₂ ∩ G_dual.V,
        G_dual.toGraph.IsLink (edgeEquiv e).1 w₁ w₂ ↔
          G.EdgeRegionIncident e.1 r₁ ∧ G.EdgeRegionIncident e.1 r₂ ∧
          ∀ r ∈ G.R, G.EdgeRegionIncident e.1 r → r = r₁ ∨ r = r₂)
def IsDiscDualDrawingPair {S : Type} [TopologicalSpace S] (G G_dual : Drawing S) : Prop :=
  G.IsProper ∧ G_dual.IsProper ∧
  G.V ∩ G_dual.V = ∅ ∧
  (∀ r ∈ G.R, ∃! w, w ∈ r ∧ w ∈ G_dual.V) ∧
  (∀ w ∈ G_dual.V, ∃ r ∈ G.R, w ∈ r) ∧
  (∀ r_dual ∈ G_dual.R, ∃! v, v ∈ r_dual ∧ v ∈ G.V) ∧
  (∀ v ∈ G.V, ∃ r_dual ∈ G_dual.R, v ∈ r_dual) ∧
  (∀ v ∈ G.V, ∀ r ∈ G.R, ∀ w ∈ r ∩ G_dual.V, ∀ r_dual ∈ G_dual.R, v ∈ r_dual →
    (v ∈ closure r ↔ w ∈ closure r_dual)) ∧
  IsDualPointSet (bd S) (G.V ∩ bd S) (G_dual.V ∩ bd S) ∧
  IsDualPointSet (bd S) (G_dual.V ∩ bd S) (G.V ∩ bd S) ∧
  ∃ edgeEquiv : G.E ≃ G_dual.E,
    ∀ e : G.E,
      ((edgeEquiv e).1 ∩ G.U = (edgeEquiv e).1 ∩ e.1) ∧
      (e.1 ∩ G_dual.U = e.1 ∩ (edgeEquiv e).1) ∧
      ((edgeEquiv e).1 ∩ e.1).ncard = 1 ∧
      (∀ r₁ ∈ G.R, ∀ r₂ ∈ G.R, ∀ w₁ ∈ r₁ ∩ G_dual.V, ∀ w₂ ∈ r₂ ∩ G_dual.V,
        G_dual.toGraph.IsLink (edgeEquiv e).1 w₁ w₂ ↔
          G.EdgeRegionIncident e.1 r₁ ∧ G.EdgeRegionIncident e.1 r₂ ∧
          ∀ r ∈ G.R, G.EdgeRegionIncident e.1 r → r = r₁ ∨ r = r₂) ∧
      (∀ r₁' ∈ G_dual.R, ∀ r₂' ∈ G_dual.R, ∀ v₁ ∈ r₁' ∩ G.V, ∀ v₂ ∈ r₂' ∩ G.V,
        G.toGraph.IsLink e.1 v₁ v₂ ↔
          G_dual.EdgeRegionIncident (edgeEquiv e).1 r₁' ∧
          G_dual.EdgeRegionIncident (edgeEquiv e).1 r₂' ∧
          ∀ r' ∈ G_dual.R, G_dual.EdgeRegionIncident (edgeEquiv e).1 r' → r' = r₁' ∨ r' = r₂')
abbrev ChainTerm (S : Type) : Type :=
  S ⊕ Set S
namespace ChainTerm
variable {S : Type} [TopologicalSpace S]
def IsValid (G : Drawing S) : ChainTerm S → Prop
  | .inl v => v ∈ G.V
  | .inr r => r ∈ G.R
def IsVertex : ChainTerm S → Prop
  | .inl _ => True
  | .inr _ => False
instance (t : ChainTerm S) : Decidable t.IsVertex :=
  match t with
  | .inl _ => isTrue trivial
  | .inr _ => isFalse not_false
def IsPeripheral (G : Drawing S) : ChainTerm S → Prop
  | .inl v => v ∈ G.V ∧ v ∈ bd S
  | .inr r => r ∈ G.R ∧ ∃ seg ∈ segmentsOf (bd S) (G.V ∩ bd S), seg ⊆ r
def AreIncident (G : Drawing S) : ChainTerm S → ChainTerm S → Prop
  | .inl v, .inr r => v ∈ G.V ∧ r ∈ G.R ∧ v ∈ closure r
  | .inr r, .inl v => v ∈ G.V ∧ r ∈ G.R ∧ v ∈ closure r
  | _, _ => False
def MatchesEnd (z : S) : ChainTerm S → Prop
  | .inl v => v = z
  | .inr r => z ∈ r
end ChainTerm
structure IsXYChain {S : Type} [TopologicalSpace S] (G : Drawing S) (x y : S)
    (A : List (ChainTerm S)) : Prop where
  ne_nil : A ≠ []
  valid : ∀ t ∈ A, t.IsValid G
  isChain : A.IsChain (ChainTerm.AreIncident G)
  head_matches : (A.head ne_nil).MatchesEnd x
  last_matches : (A.getLast ne_nil).MatchesEnd y
  peripheral_iff : ∀ i : Fin A.length,
    (A[i]).IsPeripheral G ↔ (i.1 = 0 ∨ i.1 + 1 = A.length)
def chainLength {S : Type} (A : List (ChainTerm S)) : ℕ :=
  (A.filter (fun t => decide t.IsVertex)).length
noncomputable def chainRedundancy {S : Type} [TopologicalSpace S] (_G : Drawing S)
    (Δ : Set (Set S)) (x y : S) (A : List (ChainTerm S)) : ℤ :=
  (chainLength A : ℤ) - (divisionCount (bd S) Δ x y : ℤ)
def Statement32 : Prop :=
  ∀ {S : Type} [TopologicalSpace S] (G G_dual : Drawing S) (Δ : Set (Set S)),
    IsClosedDiscSpace S → IsGraphConnected G.toGraph →
    IsDivision Δ → divisionUnion Δ = G.V ∩ bd S →
    IsCrossFree (bd S) Δ → IsDiscDualDrawing G G_dual →
    (IsFeasible G.toGraph Δ ↔
      IsFeasible G_dual.toGraph (dualDivision (bd S) (G_dual.V ∩ bd S) Δ))
def Statement33_i : Prop :=
  ∀ {α : Type} {β : Type} (G : Graph α β) (Δ : Set (Set α)) (v : α),
    IsDivision Δ → divisionUnion Δ ⊆ V(G) → {v} ∈ Δ →
    (IsFeasible G Δ ↔ IsFeasible (G.deleteVerts {v}) (Δ \ {{v}}))
def Statement33_iv : Prop :=
  ∀ {S : Type} [TopologicalSpace S] (G : Drawing S) (Δ : Set (Set S))
    (k : ℕ) (G_comp : Fin k → Graph S (Set S)) (Δ_part : Fin k → Set (Set S)),
    2 ≤ k → IsDivision Δ → divisionUnion Δ = G.V ∩ bd S →
    InjOn G_comp Set.univ →
    graphComponents G.toGraph = Set.range G_comp →
    (∀ i : Fin k, Δ_part i = {δ ∈ Δ | δ ⊆ V(G_comp i)}) →
    (∀ δ ∈ Δ, ∃ i : Fin k, δ ⊆ V(G_comp i)) →
    (IsFeasible G.toGraph Δ ↔ ∀ i : Fin k, IsFeasible (G_comp i) (Δ_part i))
def Statement35 : Prop :=
  ∀ {S : Type} [TopologicalSpace S] (G G_dual : Drawing S) (Δ : Set (Set S)) (x y : S)
    (A_dual : List (ChainTerm S)),
    IsClosedDiscSpace S → IsGraphConnected G.toGraph →
    IsDivision Δ → divisionUnion Δ = G.V ∩ bd S →
    IsCrossFree (bd S) Δ → IsDiscDualDrawing G G_dual →
    x ∈ (G_dual.V ∩ bd S) ∪ divisionUnion Δ →
    y ∈ (G_dual.V ∩ bd S) ∪ divisionUnion Δ →
    IsXYChain G_dual x y A_dual →
    ∃ A : List (ChainTerm S),
      IsXYChain G x y A ∧
      chainRedundancy G_dual (dualDivision (bd S) (G_dual.V ∩ bd S) Δ) x y A_dual =
        chainRedundancy G Δ x y A
def Statement36 : Prop :=
  ∀ {S : Type} [TopologicalSpace S] (G : Drawing S) (Δ : Set (Set S)) (U : Set S),
    IsClosedDiscSpace S → G.IsProper →
    IsDivision Δ → divisionUnion Δ = G.V ∩ bd S →
    IsDualPointSet (bd S) (divisionUnion Δ) U →
    (IsFeasible G.toGraph Δ ↔
      IsCrossFree (bd S) Δ ∧
      ∀ x ∈ U ∪ divisionUnion Δ, ∀ y ∈ U ∪ divisionUnion Δ,
        ∀ A : List (ChainTerm S), IsXYChain G x y A →
          0 ≤ chainRedundancy G Δ x y A)
end GraphMinor.GM06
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
theorem exists_region_superset {Γ' : Drawing S} (hsub : Γ'.IsSubdrawing Γ) {r : Set S}
    (hr : r ∈ Γ.R) : ∃ r' ∈ Γ'.R, r ⊆ r' := by
  obtain ⟨x, hxr⟩ := region_nonempty hr
  have hxU : x ∉ Γ'.U := fun h => region_subset hr hxr (hsub.U_subset h)
  obtain ⟨r', hr', hxr'⟩ := exists_region_of_notMem hxU
  exact ⟨r', hr', subset_region hr' (region_isPreconnected hr)
    (disjoint_left.mpr fun y hy h => region_subset hr hy (hsub.U_subset h)) hxr hxr'⟩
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
theorem edge_notMem_V {e : Set S} (he : e ∈ Γ.E) {x : S} (hx : x ∈ e) : x ∉ Γ.V :=
  (he.2.1 hx).2
end Spoke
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
open Set Topology Metric

variable {S S' : Type} [TopologicalSpace S] [TopologicalSpace S'] [T2Space S'] {ψ : S' → S}
def LiftPair (ψ : S' → S) (Z : Set S) (u v : S) (X Y : Set S') : Prop :=
  ∃ x0 x1 y0 y1, IsLineWithEnds X x0 x1 ∧ IsLineWithEnds Y y0 y1 ∧ Disjoint X Y ∧ X ∪ Y = ψ ⁻¹' Z ∧ BijOn ψ X Z ∧
    BijOn ψ Y Z ∧ ψ x0 = u ∧ ψ y0 = u ∧ ψ x1 = v ∧ ψ y1 = v
end GraphMinor.Surface
end
section
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface unitInterval Metric

variable {S : Type} [TopologicalSpace S]
theorem cis'_eq_exp (θ : ℝ) : cis' θ = (Circle.exp θ : ℂ) := by
  rw [Circle.coe_exp]
  rfl
end GraphMinor.GM11
end
section
namespace GraphMinor.GM06
open Set Function Topology GraphMinor.Surface

noncomputable def oArcMap {S : Type} [TopologicalSpace S] {C : Set S} (φ : Circle ≃ₜ C) : Circle → S :=
  Subtype.val ∘ φ
theorem isEmbedding_oArcMap {S : Type} [TopologicalSpace S] {C : Set S} (φ : Circle ≃ₜ C) :
    IsEmbedding (oArcMap φ) :=
  IsEmbedding.subtypeVal.comp φ.isEmbedding
theorem injective_oArcMap {S : Type} [TopologicalSpace S] {C : Set S} (φ : Circle ≃ₜ C) :
    Injective (oArcMap φ) :=
  (isEmbedding_oArcMap φ).injective
@[simp]
theorem oArcMap_mem {S : Type} [TopologicalSpace S] {C : Set S} (φ : Circle ≃ₜ C) (z : Circle) :
    oArcMap φ z ∈ C :=
  (φ z).2
@[simp]
theorem range_oArcMap {S : Type} [TopologicalSpace S] {C : Set S} (φ : Circle ≃ₜ C) :
    range (oArcMap φ) = C := by
  ext x
  simp only [oArcMap, mem_range, comp_apply]
  exact ⟨fun ⟨z, hz⟩ => hz ▸ (φ z).2, fun hx => ⟨φ.symm ⟨x, hx⟩, by simp⟩⟩
theorem diff_image_oArcMap {S : Type} [TopologicalSpace S] {C : Set S} (φ : Circle ≃ₜ C)
    (s : Set Circle) : C \ (oArcMap φ '' s) = oArcMap φ '' sᶜ := by
  have hrange := range_oArcMap φ
  rw [← image_univ] at hrange
  rw [compl_eq_univ_sdiff, image_sdiff (injective_oArcMap φ), hrange]
theorem crossesOn_univ_iff_circleStdCoord {a c b d : Circle} :
    CrossesOn (univ : Set Circle) a c b d ↔ circleCrosses circleStdCoord a c b d := by
  simp only [CrossesOn, mem_univ, true_and, ← compl_eq_univ_sdiff]
  constructor
  · rintro ⟨hac, hbd, hab, had, hcb, hcd, hcc⟩
    exact (connectedComponentIn_compl_pair_ne_iff_circleCrosses hac hbd hab had hcb hcd).mp hcc
  · intro h
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      (connectedComponentIn_compl_pair_ne_iff_circleCrosses
        h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1).mpr h⟩
theorem crossesOn_univ_iff_circleCoordFrom (x : Circle) {a c b d : Circle} :
    CrossesOn (univ : Set Circle) a c b d ↔ circleCrosses (circleCoordFrom x) a c b d := by
  rw [crossesOn_univ_iff_circleStdCoord, circleCrosses_circleCoordFrom_iff]
theorem crossesOn_univ_iff_angleDiff {a c b d : Circle} :
    CrossesOn (univ : Set Circle) a c b d ↔
      a ≠ c ∧ b ≠ d ∧ a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d ∧
      (a.angleDiff b < a.angleDiff c ↔ ¬ a.angleDiff d < a.angleDiff c) := by
  rw [crossesOn_univ_iff_circleStdCoord, circleCrosses_circleStdCoord_iff_angleDiff]
theorem crossesOn_oArcMap_iff {S : Type} [TopologicalSpace S] {C : Set S} (φ : Circle ≃ₜ C)
    {a c b d : Circle} :
    CrossesOn C (oArcMap φ a) (oArcMap φ c) (oArcMap φ b) (oArcMap φ d) ↔
      CrossesOn (univ : Set Circle) a c b d := by
  have hinj := injective_oArcMap φ
  have hemb := isEmbedding_oArcMap φ
  have hpair : C \ {oArcMap φ a, oArcMap φ c} = oArcMap φ '' ({a, c} : Set Circle)ᶜ := by
    rw [← diff_image_oArcMap φ, Set.image_insert_eq, Set.image_singleton]
  simp only [CrossesOn, oArcMap_mem, mem_univ, true_and, hinj.ne_iff, ← compl_eq_univ_sdiff]
  refine and_congr_right fun hac => and_congr_right fun hbd =>
    and_congr_right fun hab => and_congr_right fun had =>
    and_congr_right fun hcb => and_congr_right fun hcd => ?_
  have hb_mem : b ∈ ({a, c} : Set Circle)ᶜ := by simp [hab.symm, hcb.symm]
  have hd_mem : d ∈ ({a, c} : Set Circle)ᶜ := by simp [had.symm, hcd.symm]
  rw [hpair, ← isEmbedding_image_connectedComponentIn hemb hb_mem,
    ← isEmbedding_image_connectedComponentIn hemb hd_mem, ne_eq, ne_eq, image_eq_image hinj]
theorem CrossesOn.symm_right {S : Type} [TopologicalSpace S] {C : Set S} {a c b d : S}
    (h : CrossesOn C a c b d) : CrossesOn C a c d b := by
  rcases h with ⟨ha, hb, hc, hd, hac, hbd, hab, had, hcb, hcd, hcc⟩
  exact ⟨ha, hd, hc, hb, hac, hbd.symm, had, hab, hcd, hcb, hcc.symm⟩
theorem CrossesOn.comm {S : Type} [TopologicalSpace S] {C : Set S} (hC : IsOArc C)
    {a c b d : S} (h : CrossesOn C a c b d) : CrossesOn C b d a c := by
  obtain ⟨φ⟩ := hC
  have ha : a ∈ C := h.1
  have hb : b ∈ C := h.2.1
  have hc : c ∈ C := h.2.2.1
  have hd : d ∈ C := h.2.2.2.1
  let a' := φ.symm ⟨a, ha⟩
  let b' := φ.symm ⟨b, hb⟩
  let c' := φ.symm ⟨c, hc⟩
  let d' := φ.symm ⟨d, hd⟩
  have ha' : oArcMap φ a' = a := by simp [oArcMap, a']
  have hb' : oArcMap φ b' = b := by simp [oArcMap, b']
  have hc' : oArcMap φ c' = c := by simp [oArcMap, c']
  have hd' : oArcMap φ d' = d := by simp [oArcMap, d']
  rw [← ha', ← hb', ← hc', ← hd'] at h ⊢
  rw [crossesOn_oArcMap_iff, crossesOn_univ_iff_circleStdCoord] at h ⊢
  exact (circleCrosses_comm circleStdCoord a' c' b' d').mp h
theorem not_crossesOn_trans {S : Type} [TopologicalSpace S] {C : Set S} (hC : IsOArc C)
    {a c b₁ b₂ b₃ : S} (ha : a ∈ C) (hc : c ∈ C)
    (hb₁ : b₁ ∈ C) (hb₂ : b₂ ∈ C) (hb₃ : b₃ ∈ C)
    (ha₂ : a ≠ b₂) (hc₂ : c ≠ b₂)
    (h12 : ¬ CrossesOn C a c b₁ b₂) (h23 : ¬ CrossesOn C a c b₂ b₃) :
    ¬ CrossesOn C a c b₁ b₃ := by
  obtain ⟨φ⟩ := hC
  let a' := φ.symm ⟨a, ha⟩
  let c' := φ.symm ⟨c, hc⟩
  let b₁' := φ.symm ⟨b₁, hb₁⟩
  let b₂' := φ.symm ⟨b₂, hb₂⟩
  let b₃' := φ.symm ⟨b₃, hb₃⟩
  have ha' : oArcMap φ a' = a := by simp [oArcMap, a']
  have hc' : oArcMap φ c' = c := by simp [oArcMap, c']
  have hb₁' : oArcMap φ b₁' = b₁ := by simp [oArcMap, b₁']
  have hb₂' : oArcMap φ b₂' = b₂ := by simp [oArcMap, b₂']
  have hb₃' : oArcMap φ b₃' = b₃ := by simp [oArcMap, b₃']
  rw [← ha', ← hc', ← hb₁', ← hb₂'] at h12
  rw [← ha', ← hc', ← hb₂', ← hb₃'] at h23
  rw [← ha', ← hc', ← hb₁', ← hb₃']
  rw [crossesOn_oArcMap_iff, crossesOn_univ_iff_circleStdCoord] at h12 h23 ⊢
  exact not_circleCrosses_trans circleStdCoord
    (fun h => ha₂ (ha' ▸ hb₂' ▸ congrArg (oArcMap φ) h))
    (fun h => hc₂ (hc' ▸ hb₂' ▸ congrArg (oArcMap φ) h))
    h12 h23
theorem crossesOn_four_point {S : Type} [TopologicalSpace S] {C : Set S} (hC : IsOArc C)
    {u₁ u₂ u₃ u₄ v₁ v₂ : S} (hv₁ : v₁ ∈ C) (hv₂ : v₂ ∈ C)
    (hv₁u₃ : v₁ ≠ u₃) (hv₂u₃ : v₂ ≠ u₃)
    (hv₁u₄ : v₁ ≠ u₄) (hv₂u₄ : v₂ ≠ u₄)
    (hu : CrossesOn C u₁ u₃ u₂ u₄) (hv : CrossesOn C v₁ v₂ u₁ u₂) :
    CrossesOn C v₁ v₂ u₁ u₃ ∨ CrossesOn C v₁ v₂ u₂ u₄ := by
  obtain ⟨φ⟩ := hC
  have hu₁ : u₁ ∈ C := hu.1
  have hu₂ : u₂ ∈ C := hu.2.1
  have hu₃ : u₃ ∈ C := hu.2.2.1
  have hu₄ : u₄ ∈ C := hu.2.2.2.1
  let u₁' := φ.symm ⟨u₁, hu₁⟩
  let u₂' := φ.symm ⟨u₂, hu₂⟩
  let u₃' := φ.symm ⟨u₃, hu₃⟩
  let u₄' := φ.symm ⟨u₄, hu₄⟩
  let v₁' := φ.symm ⟨v₁, hv₁⟩
  let v₂' := φ.symm ⟨v₂, hv₂⟩
  have hu₁' : oArcMap φ u₁' = u₁ := by simp [oArcMap, u₁']
  have hu₂' : oArcMap φ u₂' = u₂ := by simp [oArcMap, u₂']
  have hu₃' : oArcMap φ u₃' = u₃ := by simp [oArcMap, u₃']
  have hu₄' : oArcMap φ u₄' = u₄ := by simp [oArcMap, u₄']
  have hv₁' : oArcMap φ v₁' = v₁ := by simp [oArcMap, v₁']
  have hv₂' : oArcMap φ v₂' = v₂ := by simp [oArcMap, v₂']
  rw [← hu₁', ← hu₂', ← hu₃', ← hu₄', crossesOn_oArcMap_iff,
    crossesOn_univ_iff_circleStdCoord] at hu
  rw [← hv₁', ← hv₂', ← hu₁', ← hu₂', crossesOn_oArcMap_iff,
    crossesOn_univ_iff_circleStdCoord] at hv
  rw [← hv₁', ← hv₂', ← hu₁', ← hu₃', ← hu₂', ← hu₄',
    crossesOn_oArcMap_iff, crossesOn_oArcMap_iff,
    crossesOn_univ_iff_circleStdCoord, crossesOn_univ_iff_circleStdCoord]
  exact four_point_circleCrosses circleStdCoord hu hv
    (fun h => hv₁u₃ (hv₁' ▸ hu₃' ▸ congrArg (oArcMap φ) h))
    (fun h => hv₂u₃ (hv₂' ▸ hu₃' ▸ congrArg (oArcMap φ) h))
    (fun h => hv₁u₄ (hv₁' ▸ hu₄' ▸ congrArg (oArcMap φ) h))
    (fun h => hv₂u₄ (hv₂' ▸ hu₄' ▸ congrArg (oArcMap φ) h))
theorem dualEquivRel_refl {S : Type} [TopologicalSpace S] (C : Set S) (Δ : Set (Set S))
    (u : S) : dualEquivRel C Δ u u := by
  rintro ⟨δ, _, v, _, v', _, hcross⟩
  exact hcross.2.2.2.2.2.1 rfl
theorem dualEquivRel_symm {S : Type} [TopologicalSpace S] {C : Set S} {Δ : Set (Set S)}
    {u u' : S} (h : dualEquivRel C Δ u u') : dualEquivRel C Δ u' u := by
  rintro ⟨δ, hδ, v, hv, v', hv', hcross⟩
  exact h ⟨δ, hδ, v, hv, v', hv', hcross.symm_right⟩
theorem dualEquivRel_trans {S : Type} [TopologicalSpace S] {C U : Set S} {Δ : Set (Set S)}
    (hC : IsOArc C) (hV_sub : divisionUnion Δ ⊆ C) (hU_sub : U ⊆ C \ divisionUnion Δ)
    {u₁ u₂ u₃ : S} (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) (hu₃ : u₃ ∈ U)
    (h12 : dualEquivRel C Δ u₁ u₂) (h23 : dualEquivRel C Δ u₂ u₃) :
    dualEquivRel C Δ u₁ u₃ := by
  rintro ⟨δ, hδ, v, hv, v', hv', hcross⟩
  have hv_mem : v ∈ divisionUnion Δ := ⟨δ, hδ, hv⟩
  have hv'_mem : v' ∈ divisionUnion Δ := ⟨δ, hδ, hv'⟩
  have h12' : ¬ CrossesOn C v v' u₁ u₂ := fun h => h12 ⟨δ, hδ, v, hv, v', hv', h⟩
  have h23' : ¬ CrossesOn C v v' u₂ u₃ := fun h => h23 ⟨δ, hδ, v, hv, v', hv', h⟩
  exact not_crossesOn_trans hC (hV_sub hv_mem) (hV_sub hv'_mem)
    (hU_sub hu₁).1 (hU_sub hu₂).1 (hU_sub hu₃).1
    (fun h => (hU_sub hu₂).2 (h ▸ hv_mem))
    (fun h => (hU_sub hu₂).2 (h ▸ hv'_mem))
    h12' h23' hcross
theorem isDualPointSet_subset_diff {S : Type} [TopologicalSpace S] {C V U : Set S}
    (hU : IsDualPointSet C V U) : U ⊆ C \ V := by
  rcases V.eq_empty_or_nonempty with rfl | hne
  · rw [hU.1 rfl]
    exact empty_subset _
  · exact (hU.2 hne).1
theorem dualDivision_mem_eq_of_mem {S : Type} [TopologicalSpace S] {C U : Set S}
    {Δ : Set (Set S)} (hC : IsOArc C) (hV_sub : divisionUnion Δ ⊆ C)
    (hU_sub : U ⊆ C \ divisionUnion Δ) {δ_star : Set S} (hδ : δ_star ∈ dualDivision C U Δ)
    {u : S} (hu : u ∈ δ_star) :
    δ_star = {u' ∈ U | dualEquivRel C Δ u u'} := by
  rcases hδ with ⟨u₀, hu₀, rfl⟩
  simp only [mem_ofPred_eq] at hu
  ext u'
  simp only [mem_ofPred_eq]
  refine and_congr_right fun hu' => ⟨?_, ?_⟩
  · intro h₀
    exact dualEquivRel_trans hC hV_sub hU_sub hu.1 hu₀ hu' (dualEquivRel_symm hu.2) h₀
  · intro h₁
    exact dualEquivRel_trans hC hV_sub hU_sub hu₀ hu.1 hu' hu.2 h₁
theorem theorem_2_1_proof : Statement21 := by
  intro S _ C U Δ hC _hΔ hV_sub hU
  have hU_sub : U ⊆ C \ divisionUnion Δ := isDualPointSet_subset_diff hU
  rintro ⟨δ₁, hδ₁, δ₂, hδ₂, hne, u₁, hu₁, u₃, hu₃, u₂, hu₂, u₄, hu₄, hcross⟩
  have hδ₁_eq := dualDivision_mem_eq_of_mem hC hV_sub hU_sub hδ₁ hu₁
  have hδ₂_eq := dualDivision_mem_eq_of_mem hC hV_sub hU_sub hδ₂ hu₂
  have hu₁_U : u₁ ∈ U := by rw [hδ₁_eq] at hu₁; exact hu₁.1
  have hu₃_rel : dualEquivRel C Δ u₁ u₃ := by rw [hδ₁_eq] at hu₃; exact hu₃.2
  have hu₂_U : u₂ ∈ U := by rw [hδ₂_eq] at hu₂; exact hu₂.1
  have hu₄_rel : dualEquivRel C Δ u₂ u₄ := by rw [hδ₂_eq] at hu₄; exact hu₄.2
  have hu₃_U : u₃ ∈ U := by rw [hδ₁_eq] at hu₃; exact hu₃.1
  have hu₄_U : u₄ ∈ U := by rw [hδ₂_eq] at hu₄; exact hu₄.1
  have hnot_rel : ¬ dualEquivRel C Δ u₁ u₂ := by
    intro h12
    have hu₂_in_δ₁ : u₂ ∈ δ₁ := by
      rw [hδ₁_eq]
      exact ⟨hu₂_U, h12⟩
    exact hne ((dualDivision_mem_eq_of_mem hC hV_sub hU_sub hδ₁ hu₂_in_δ₁).trans hδ₂_eq.symm)
  unfold dualEquivRel at hnot_rel
  push Not at hnot_rel
  obtain ⟨δ, hδ, v₁, hv₁, v₂, hv₂, hv_cross⟩ := hnot_rel
  have hv₁_V : v₁ ∈ divisionUnion Δ := ⟨δ, hδ, hv₁⟩
  have hv₂_V : v₂ ∈ divisionUnion Δ := ⟨δ, hδ, hv₂⟩
  rcases crossesOn_four_point (u₁ := u₁) (u₂ := u₂) (u₃ := u₃) (u₄ := u₄) (v₁ := v₁) (v₂ := v₂)
    hC (hV_sub hv₁_V) (hV_sub hv₂_V)
    (fun h => (hU_sub hu₃_U).2 (h ▸ hv₁_V))
    (fun h => (hU_sub hu₃_U).2 (h ▸ hv₂_V))
    (fun h => (hU_sub hu₄_U).2 (h ▸ hv₁_V))
    (fun h => (hU_sub hu₄_U).2 (h ▸ hv₂_V))
    hcross hv_cross with h13 | h24
  · exact hu₃_rel ⟨δ, hδ, v₁, hv₁, v₂, hv₂, h13⟩
  · exact hu₄_rel ⟨δ, hδ, v₁, hv₁, v₂, hv₂, h24⟩
theorem nextSegment_mem_segmentsOf_univ {V : Set Circle} (hV : V.Finite) {v : Circle}
    (hv : v ∈ V) : nextSegment V v ∈ segmentsOf (univ : Set Circle) V := by
  obtain ⟨z, hz⟩ := nextSegment_nonempty hV hv
  have hz_compl : z ∈ (univ : Set Circle) \ V := ⟨trivial, nextSegment_subset_compl hz⟩
  refine ⟨⟨z, hz_compl, ?_⟩, nonempty_homeomorph_Ioo_nextSegment hV hv⟩
  rw [← compl_eq_univ_sdiff]
  exact connectedComponentIn_compl_eq_nextSegment hV hv hz
theorem prevSegment_mem_segmentsOf_univ {V : Set Circle} (hV : V.Finite) {v : Circle}
    (hv : v ∈ V) : prevSegment V v ∈ segmentsOf (univ : Set Circle) V := by
  obtain ⟨v_prev, hv_prev, heq⟩ := exists_nextSegment_eq_prevSegment hV hv
  rw [heq]
  exact nextSegment_mem_segmentsOf_univ hV hv_prev
theorem mem_segmentsOf_univ_iff {V : Set Circle} (hV : V.Finite) (hne : V.Nonempty)
    {seg : Set Circle} :
    seg ∈ segmentsOf (univ : Set Circle) V ↔ ∃ v ∈ V, seg = nextSegment V v := by
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, _⟩
    rw [← compl_eq_univ_sdiff] at hz ⊢
    obtain ⟨v, ⟨hv, hzv⟩, _⟩ := exists_unique_nextSegment_of_mem_compl hV hne hz
    exact ⟨v, hv, connectedComponentIn_compl_eq_nextSegment hV hv hzv⟩
  · rintro ⟨v, hv, rfl⟩
    exact nextSegment_mem_segmentsOf_univ hV hv
theorem exists_unique_mem_nextSegment_of_isDualPointSet {V U : Set Circle} (hV : V.Finite)
    (hU : IsDualPointSet (univ : Set Circle) V U) {v : Circle} (hv : v ∈ V) :
    ∃ u, U ∩ nextSegment V v = {u} := by
  have hne : V.Nonempty := ⟨v, hv⟩
  have hseg := nextSegment_mem_segmentsOf_univ hV hv
  exact ncard_eq_one.mp ((hU.2 hne).2 _ hseg)
theorem exists_unique_mem_prevSegment_of_isDualPointSet {V U : Set Circle} (hV : V.Finite)
    (hU : IsDualPointSet (univ : Set Circle) V U) {v : Circle} (hv : v ∈ V) :
    ∃ u, U ∩ prevSegment V v = {u} := by
  have hne : V.Nonempty := ⟨v, hv⟩
  have hseg := prevSegment_mem_segmentsOf_univ hV hv
  exact ncard_eq_one.mp ((hU.2 hne).2 _ hseg)
theorem finite_of_isDualPointSet_univ {V U : Set Circle} (hV : V.Finite)
    (hU : IsDualPointSet (univ : Set Circle) V U) : U.Finite := by
  rcases V.eq_empty_or_nonempty with rfl | hne
  · rw [hU.1 rfl]
    exact finite_empty
  · have hU_sub : U ⊆ ⋃ v ∈ V, (U ∩ nextSegment V v) := by
      intro u hu
      have hu_compl : u ∈ Vᶜ := ((hU.2 hne).1 hu).2
      obtain ⟨v, ⟨hv, huv⟩, _⟩ := exists_unique_nextSegment_of_mem_compl hV hne hu_compl
      exact mem_biUnion hv ⟨hu, huv⟩
    refine (hV.biUnion fun v hv => ?_).subset hU_sub
    obtain ⟨u, hu⟩ := exists_unique_mem_nextSegment_of_isDualPointSet hV hU hv
    rw [hu]
    exact finite_singleton u
theorem nextSegment_dual_properties {V U : Set Circle}
    (hU : IsDualPointSet (univ : Set Circle) V U) {v u : Circle} (hv : v ∈ V)
    (hu : U ∩ nextSegment V v = {u}) :
    u ∈ U ∧ u ≠ v ∧
    (∀ w ∈ V \ {v}, v.angleDiff u < v.angleDiff w) ∧
    (∀ u' ∈ U \ {u}, ∃ w ∈ V \ {v}, v.angleDiff u < v.angleDiff w ∧ v.angleDiff w < v.angleDiff u') := by
  have hu_mem : u ∈ U ∩ nextSegment V v := by rw [hu]; exact mem_singleton u
  have huU : u ∈ U := hu_mem.1
  have hu_seg : u ∈ nextSegment V v := hu_mem.2
  have hU_compl : U ⊆ Vᶜ := fun x hx => ((hU.2 ⟨v, hv⟩).1 hx).2
  refine ⟨huU, hu_seg.1, hu_seg.2, fun u' hu' => ?_⟩
  have hu'_not : u' ∉ nextSegment V v := by
    intro h
    have hmem : u' ∈ U ∩ nextSegment V v := ⟨hu'.1, h⟩
    rw [hu, mem_singleton_iff] at hmem
    exact hu'.2 hmem
  have hu'_ne_v : u' ≠ v := fun h => hU_compl hu'.1 (h ▸ hv)
  simp only [nextSegment, mem_ofPred_eq, not_and, not_forall, not_lt] at hu'_not
  obtain ⟨w, hw, hle⟩ := hu'_not hu'_ne_v
  have hwu' : w ≠ u' := fun h => hU_compl hu'.1 (h ▸ hw.1)
  have hlt : v.angleDiff w < v.angleDiff u' :=
    lt_of_le_of_ne hle ((circleCoordFrom v).injective.ne hwu')
  exact ⟨w, hw, hu_seg.2 w hw, hlt⟩
theorem prevSegment_dual_properties {V U : Set Circle}
    (hU : IsDualPointSet (univ : Set Circle) V U) {v u : Circle} (hv : v ∈ V)
    (hu : U ∩ prevSegment V v = {u}) :
    u ∈ U ∧ u ≠ v ∧
    (∀ w ∈ V \ {v}, u.angleDiff v < w.angleDiff v) ∧
    (∀ u' ∈ U \ {u}, ∃ w ∈ V \ {v}, u.angleDiff v < w.angleDiff v ∧ w.angleDiff v < u'.angleDiff v) := by
  have hu_mem : u ∈ U ∩ prevSegment V v := by rw [hu]; exact mem_singleton u
  have huU : u ∈ U := hu_mem.1
  have hu_seg : u ∈ prevSegment V v := hu_mem.2
  have hU_compl : U ⊆ Vᶜ := fun x hx => ((hU.2 ⟨v, hv⟩).1 hx).2
  refine ⟨huU, hu_seg.1, hu_seg.2, fun u' hu' => ?_⟩
  have hu'_not : u' ∉ prevSegment V v := by
    intro h
    have hmem : u' ∈ U ∩ prevSegment V v := ⟨hu'.1, h⟩
    rw [hu, mem_singleton_iff] at hmem
    exact hu'.2 hmem
  have hu'_ne_v : u' ≠ v := fun h => hU_compl hu'.1 (h ▸ hv)
  simp only [prevSegment, mem_ofPred_eq, not_and, not_forall, not_lt] at hu'_not
  obtain ⟨w, hw, hle⟩ := hu'_not hu'_ne_v
  have hwu' : w ≠ u' := fun h => hU_compl hu'.1 (h ▸ hw.1)
  have hsum_w := Circle.angleDiff_add_angleDiff hw.2
  have hsum_u' := Circle.angleDiff_add_angleDiff hu'_ne_v
  have hvw_ne : v.angleDiff w ≠ v.angleDiff u' := (circleCoordFrom v).injective.ne hwu'
  have hlt : w.angleDiff v < u'.angleDiff v := by grind [-Circle.angleDiff]
  exact ⟨w, hw, hu_seg.2 w hw, hlt⟩
theorem isDualPointSet_univ_symm {V U : Set Circle} (hV : V.Finite)
    (hU : IsDualPointSet (univ : Set Circle) V U) :
    IsDualPointSet (univ : Set Circle) U V := by
  have hU_fin : U.Finite := finite_of_isDualPointSet_univ hV hU
  refine ⟨?_, ?_⟩
  · intro hU_emp
    by_contra hV_ne
    obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.mpr hV_ne
    obtain ⟨u, hu⟩ := exists_unique_mem_nextSegment_of_isDualPointSet hV hU hv
    rw [hU_emp, empty_inter] at hu
    exact singleton_ne_empty u hu.symm
  · intro hU_ne
    have hV_ne : V.Nonempty := by
      by_contra hV_emp
      rw [not_nonempty_iff_eq_empty] at hV_emp
      exact hU_ne.ne_empty (hU.1 hV_emp)
    have hU_sub : U ⊆ (univ : Set Circle) \ V := (hU.2 hV_ne).1
    have hV_sub : V ⊆ (univ : Set Circle) \ U := fun v hv => ⟨trivial, fun hu => (hU_sub hu).2 hv⟩
    refine ⟨hV_sub, fun seg hseg => ?_⟩
    rw [mem_segmentsOf_univ_iff hU_fin hU_ne] at hseg
    obtain ⟨u, hu, rfl⟩ := hseg
    obtain ⟨v₀, ⟨hv₀, huv₀⟩, _⟩ := exists_unique_nextSegment_of_mem_compl hV hV_ne (hU_sub hu).2
    obtain ⟨u₀, hu₀_eq⟩ := exists_unique_mem_nextSegment_of_isDualPointSet hV hU hv₀
    have hu₀ : u = u₀ := by
      have hmem : u ∈ U ∩ nextSegment V v₀ := ⟨hu, huv₀⟩
      rwa [hu₀_eq, mem_singleton_iff] at hmem
    rw [← hu₀] at hu₀_eq
    obtain ⟨_, huv₀_ne, hvw, hu'w⟩ := nextSegment_dual_properties hU hv₀ hu₀_eq
    obtain ⟨v_next, hv_next, hmin⟩ := exists_min_on_finite hV hV_ne (Circle.angleDiff u)
    have hv_next_in : v_next ∈ V ∩ nextSegment U u := by
      refine ⟨hv_next, fun h => (hV_sub hv_next).2 (h ▸ hu), fun u' hu' => ?_⟩
      obtain ⟨w, hw, hlt1, hlt2⟩ := hu'w u' hu'
      have hmin_w : u.angleDiff v_next ≤ u.angleDiff w := hmin w hw.1
      have hv₀u_pos := Circle.angleDiff_pos huv₀_ne.symm
      have heq_w := angleDiff_eq_of_angleDiff (x := v₀) (a := u) (b := w)
      have heq_u' := angleDiff_eq_of_angleDiff (x := v₀) (a := u) (b := u')
      grind [-Circle.angleDiff]
    rw [ncard_eq_one]
    refine ⟨v_next, Subset.antisymm ?_ (singleton_subset_iff.mpr hv_next_in)⟩
    rintro v'' ⟨hv'', hv''_seg⟩
    rw [mem_singleton_iff]
    by_contra hne''
    have hmin'' : u.angleDiff v_next ≤ u.angleDiff v'' := hmin v'' hv''
    have hlt'' : u.angleDiff v_next < u.angleDiff v'' :=
      lt_of_le_of_ne hmin'' ((circleCoordFrom u).injective.ne (Ne.symm hne''))
    obtain ⟨u'', hu''_eq⟩ := exists_unique_mem_nextSegment_of_isDualPointSet hV hU hv_next
    obtain ⟨hu''U, hu''_ne, hvw'', _⟩ := nextSegment_dual_properties hU hv_next hu''_eq
    have hlt_v'' : v_next.angleDiff u'' < v_next.angleDiff v'' := hvw'' v'' ⟨hv'', hne''⟩
    have huv_pos := Circle.angleDiff_pos (Ne.symm hv_next_in.2.1)
    have hvp_u''_pos := Circle.angleDiff_pos hu''_ne.symm
    have huv''_lt := Circle.angleDiff_lt_two_pi u v''
    have heq_v'' := angleDiff_eq_of_angleDiff (x := u) (a := v_next) (b := v'')
    have heq_u'' := angleDiff_eq_of_angleDiff (x := u) (a := v_next) (b := u'')
    have hu''_ne_u : u'' ≠ u := by
      rintro rfl
      have h0 : u''.angleDiff u'' = 0 := circleCoordFrom_self u''
      split_ifs at heq_v'' heq_u'' <;> linarith
    have hu''_lt_v'' : u.angleDiff u'' < u.angleDiff v'' := by
      split_ifs at heq_v'' heq_u'' <;> linarith
    have hcontra := hv''_seg.2 u'' ⟨hu''U, hu''_ne_u⟩
    linarith
theorem isOArc_univ_circle : IsOArc (univ : Set Circle) :=
  ⟨(Homeomorph.Set.univ Circle).symm⟩
theorem isSegmentOf_oArcMap_iff {S : Type} [TopologicalSpace S] {C : Set S} (φ : Circle ≃ₜ C)
    {V seg : Set Circle} :
    IsSegmentOf C (oArcMap φ '' V) (oArcMap φ '' seg) ↔
      IsSegmentOf (univ : Set Circle) V seg := by
  have hinj := injective_oArcMap φ
  have hemb := isEmbedding_oArcMap φ
  simp only [IsSegmentOf, componentsIn, diff_image_oArcMap, ← compl_eq_univ_sdiff]
  refine and_congr ?_ ?_
  · constructor
    · rintro ⟨x, ⟨z, hz, rfl⟩, heq⟩
      dsimp only at heq
      rw [← isEmbedding_image_connectedComponentIn hemb hz, image_eq_image hinj] at heq
      exact ⟨z, hz, heq⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨oArcMap φ z, mem_image_of_mem _ hz,
        (isEmbedding_image_connectedComponentIn hemb hz).symm⟩
  · constructor
    · rintro ⟨e⟩
      exact ⟨e.trans (hemb.homeomorphImage seg).symm⟩
    · rintro ⟨e⟩
      exact ⟨e.trans (hemb.homeomorphImage seg)⟩
theorem segmentsOf_oArcMap {S : Type} [TopologicalSpace S] {C : Set S} (φ : Circle ≃ₜ C)
    (V : Set Circle) :
    segmentsOf C (oArcMap φ '' V) = (image (oArcMap φ)) '' segmentsOf (univ : Set Circle) V := by
  ext s
  simp only [segmentsOf, mem_ofPred_eq, mem_image]
  constructor
  · intro hs
    obtain ⟨x, hx, rfl⟩ := hs.1
    have hxC : x ∈ C := hx.1
    have hsub : connectedComponentIn (C \ (oArcMap φ '' V)) x ⊆ range (oArcMap φ) := by
      rw [range_oArcMap]
      exact (connectedComponentIn_subset _ _).trans sdiff_subset
    have heq := image_preimage_eq_of_subset hsub
    refine ⟨oArcMap φ ⁻¹' connectedComponentIn (C \ (oArcMap φ '' V)) x, ?_, heq⟩
    rwa [← isSegmentOf_oArcMap_iff φ, heq]
  · rintro ⟨seg, hseg, rfl⟩
    exact (isSegmentOf_oArcMap_iff φ).mpr hseg
theorem isDualPointSet_oArcMap_iff {S : Type} [TopologicalSpace S] {C : Set S} (φ : Circle ≃ₜ C)
    {V U : Set Circle} :
    IsDualPointSet C (oArcMap φ '' V) (oArcMap φ '' U) ↔
      IsDualPointSet (univ : Set Circle) V U := by
  have hinj := injective_oArcMap φ
  simp only [IsDualPointSet, image_eq_empty, image_nonempty, diff_image_oArcMap,
    ← compl_eq_univ_sdiff, image_subset_image_iff hinj, segmentsOf_oArcMap]
  refine and_congr Iff.rfl (imp_congr_right fun _ => and_congr_right fun _ => ?_)
  constructor
  · intro h seg hseg
    have h1 := h (oArcMap φ '' seg) (mem_image_of_mem _ hseg)
    rwa [← image_inter hinj, ncard_image_of_injective _ hinj] at h1
  · rintro h _ ⟨seg, hseg, rfl⟩
    rw [← image_inter hinj, ncard_image_of_injective _ hinj]
    exact h seg hseg
theorem dualEquivRel_oArcMap_iff {S : Type} [TopologicalSpace S] {C : Set S} (φ : Circle ≃ₜ C)
    {Δ : Set (Set Circle)} {u u' : Circle} :
    dualEquivRel C ((image (oArcMap φ)) '' Δ) (oArcMap φ u) (oArcMap φ u') ↔
      dualEquivRel (univ : Set Circle) Δ u u' := by
  simp only [dualEquivRel, mem_image, exists_exists_and_eq_and, crossesOn_oArcMap_iff]
theorem dualDivision_oArcMap {S : Type} [TopologicalSpace S] {C : Set S} (φ : Circle ≃ₜ C)
    (U : Set Circle) (Δ : Set (Set Circle)) :
    dualDivision C (oArcMap φ '' U) ((image (oArcMap φ)) '' Δ) =
      (image (oArcMap φ)) '' dualDivision (univ : Set Circle) U Δ := by
  rw [dualDivision, dualDivision, image_image, image_image]
  congr 1
  ext u x
  simp only [mem_ofPred_eq, mem_image]
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hrel⟩
    exact ⟨z, ⟨hz, (dualEquivRel_oArcMap_iff φ).mp hrel⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hrel⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, (dualEquivRel_oArcMap_iff φ).mpr hrel⟩
theorem divisionUnion_oArcMap {S : Type} [TopologicalSpace S] {C : Set S} (φ : Circle ≃ₜ C)
    (Δ : Set (Set Circle)) :
    divisionUnion ((image (oArcMap φ)) '' Δ) = oArcMap φ '' divisionUnion Δ := by
  ext x
  simp only [divisionUnion, mem_sUnion, mem_image, exists_exists_and_eq_and]
  tauto
theorem doubleDualDivision_oArcMap {S : Type} [TopologicalSpace S] {C : Set S} (φ : Circle ≃ₜ C)
    (U : Set Circle) (Δ : Set (Set Circle)) :
    doubleDualDivision C (oArcMap φ '' U) ((image (oArcMap φ)) '' Δ) =
      (image (oArcMap φ)) '' doubleDualDivision (univ : Set Circle) U Δ := by
  simp only [doubleDualDivision, divisionUnion_oArcMap, dualDivision_oArcMap]
theorem isCrossFree_oArcMap_iff {S : Type} [TopologicalSpace S] {C : Set S} (φ : Circle ≃ₜ C)
    {Δ : Set (Set Circle)} :
    IsCrossFree C ((image (oArcMap φ)) '' Δ) ↔ IsCrossFree (univ : Set Circle) Δ := by
  have hinj := injective_oArcMap φ
  simp only [IsCrossFree, mem_image, exists_exists_and_eq_and, ne_eq, image_eq_image hinj,
    crossesOn_oArcMap_iff]
theorem isDivision_oArcMap_iff {S : Type} [TopologicalSpace S] {C : Set S} (φ : Circle ≃ₜ C)
    {Δ : Set (Set Circle)} :
    IsDivision ((image (oArcMap φ)) '' Δ) ↔ IsDivision Δ := by
  have hinj := injective_oArcMap φ
  constructor
  · rintro ⟨hfin, hne_fin, hdisj⟩
    refine ⟨hfin.of_finite_image (image_injective.mpr hinj).injOn, ?_, ?_⟩
    · intro δ hδ
      exact (hne_fin _ (mem_image_of_mem _ hδ)).of_image
    · intro δ₁ hδ₁ δ₂ hδ₂ hne
      have h := hdisj (mem_image_of_mem _ hδ₁) (mem_image_of_mem _ hδ₂)
        (fun heq => hne ((image_eq_image hinj).mp heq))
      exact (disjoint_image_iff hinj).mp h
  · rintro ⟨hfin, hne_fin, hdisj⟩
    refine ⟨hfin.image _, ?_, ?_⟩
    · rintro _ ⟨δ, hδ, rfl⟩
      exact (hne_fin δ hδ).image _
    · rintro _ ⟨δ₁, hδ₁, rfl⟩ _ ⟨δ₂, hδ₂, rfl⟩ hne
      have h := hdisj hδ₁ hδ₂ (fun heq => hne (congrArg _ heq))
      exact (disjoint_image_iff hinj).mpr h
theorem divisionUnion_dualDivision {S : Type} [TopologicalSpace S] (C U : Set S)
    (Δ : Set (Set S)) : divisionUnion (dualDivision C U Δ) = U := by
  ext x
  simp only [divisionUnion, dualDivision, mem_sUnion, mem_image, exists_exists_and_eq_and,
    mem_ofPred_eq]
  exact ⟨fun ⟨_, _, hx, _⟩ => hx, fun hx => ⟨x, hx, hx, dualEquivRel_refl C Δ x⟩⟩
theorem isDivision_dualDivision_univ {U : Set Circle} {Δ : Set (Set Circle)}
    (hV_fin : (divisionUnion Δ).Finite)
    (hU : IsDualPointSet (univ : Set Circle) (divisionUnion Δ) U) :
    IsDivision (dualDivision (univ : Set Circle) U Δ) := by
  have hU_fin : U.Finite := finite_of_isDualPointSet_univ hV_fin hU
  have hU_sub : U ⊆ (univ : Set Circle) \ divisionUnion Δ := isDualPointSet_subset_diff hU
  refine ⟨hU_fin.image _, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨u, hu, dualEquivRel_refl _ _ u⟩
  · intro δ₁ hδ₁ δ₂ hδ₂ hne
    change Disjoint δ₁ δ₂
    rw [disjoint_left]
    intro u hu₁ hu₂
    have h1 := dualDivision_mem_eq_of_mem isOArc_univ_circle (subset_univ _) hU_sub hδ₁ hu₁
    have h2 := dualDivision_mem_eq_of_mem isOArc_univ_circle (subset_univ _) hU_sub hδ₂ hu₂
    exact hne (h1.trans h2.symm)
theorem theorem_2_2_univ (U : Set Circle) (Δ : Set (Set Circle))
    (hΔ : IsDivision Δ) (hV_fin : (divisionUnion Δ).Finite)
    (hU : IsDualPointSet (univ : Set Circle) (divisionUnion Δ) U)
    (hCF : IsCrossFree (univ : Set Circle) Δ) :
    doubleDualDivision (univ : Set Circle) U Δ = Δ := by
  let V := divisionUnion Δ
  have hU_sub : U ⊆ (univ : Set Circle) \ V := isDualPointSet_subset_diff hU
  let Δ_star := dualDivision (univ : Set Circle) U Δ
  have hrel_iff : ∀ v ∈ V, ∀ v' ∈ V,
      dualEquivRel (univ : Set Circle) Δ_star v v' ↔ ∃ δ ∈ Δ, v ∈ δ ∧ v' ∈ δ := by
    intro v hv v' hv'
    constructor
    · intro hrel
      by_contra! hnot_same
      have ⟨δ, hδ, hvδ⟩ := hv
      have hv'_not_δ : v' ∉ δ := hnot_same δ hδ hvδ
      have hδ_fin : δ.Finite := hV_fin.subset (subset_sUnion_of_mem hδ)
      have hδ_ne : δ.Nonempty := ⟨v, hvδ⟩
      obtain ⟨v₁, hv₁δ, hmax₁⟩ := exists_max_on_finite hδ_fin hδ_ne (Circle.angleDiff v')
      obtain ⟨v₂, hv₂δ, hmin₂⟩ := exists_min_on_finite hδ_fin hδ_ne (Circle.angleDiff v')
      have hv₁V : v₁ ∈ V := ⟨δ, hδ, hv₁δ⟩
      have hv₂V : v₂ ∈ V := ⟨δ, hδ, hv₂δ⟩
      have hv'v₁ : v' ≠ v₁ := fun h => hv'_not_δ (h ▸ hv₁δ)
      have hv'v₂ : v' ≠ v₂ := fun h => hv'_not_δ (h ▸ hv₂δ)
      have hv'v : v' ≠ v := fun h => hv'_not_δ (h ▸ hvδ)
      obtain ⟨u₁, hu₁_eq⟩ := exists_unique_mem_nextSegment_of_isDualPointSet hV_fin hU hv₁V
      obtain ⟨hu₁U, hu₁v₁, hvw₁, _⟩ := nextSegment_dual_properties hU hv₁V hu₁_eq
      obtain ⟨u₂, hu₂_eq⟩ := exists_unique_mem_prevSegment_of_isDualPointSet hV_fin hU hv₂V
      obtain ⟨hu₂U, hu₂v₂, hvw₂, _⟩ := prevSegment_dual_properties hU hv₂V hu₂_eq
      have hv₁u₁_lt_v₁v' : v₁.angleDiff u₁ < v₁.angleDiff v' := hvw₁ v' ⟨hv', hv'v₁⟩
      have hu₂v₂_lt_v'v₂ : u₂.angleDiff v₂ < v'.angleDiff v₂ := hvw₂ v' ⟨hv', hv'v₂⟩
      have hv₁u₁_pos := Circle.angleDiff_pos hu₁v₁.symm
      have hv'v₁_pos := Circle.angleDiff_pos hv'v₁
      have hv'v₂_pos := Circle.angleDiff_pos hv'v₂
      have hu₂v₂_pos := Circle.angleDiff_pos hu₂v₂
      have hv'u₁_ne : v' ≠ u₁ := fun h => (hU_sub hu₁U).2 (h ▸ hv')
      have hv'u₂_ne : v' ≠ u₂ := fun h => (hU_sub hu₂U).2 (h ▸ hv')
      have hv'u₁_pos := Circle.angleDiff_pos hv'u₁_ne
      have hv'u₂_pos := Circle.angleDiff_pos hv'u₂_ne
      have hv'u₁_lt_2pi := Circle.angleDiff_lt_two_pi v' u₁
      have hv'u₂_lt_2pi := Circle.angleDiff_lt_two_pi v' u₂
      have hv'v₁_lt_2pi := Circle.angleDiff_lt_two_pi v' v₁
      have hv'v₂_lt_2pi := Circle.angleDiff_lt_two_pi v' v₂
      have hsum_v'v₁ := Circle.angleDiff_add_angleDiff hv'v₁
      have heq_u₁ := angleDiff_eq_of_angleDiff (x := v') (a := v₁) (b := u₁)
      have hv'v₁_lt_u₁ : v'.angleDiff v₁ < v'.angleDiff u₁ := by grind [-Circle.angleDiff]
      have hsum_u₂v₂ := Circle.angleDiff_add_angleDiff hu₂v₂
      have hsum_v'v₂ := Circle.angleDiff_add_angleDiff hv'v₂
      have heq_u₂ := angleDiff_eq_of_angleDiff (x := v') (a := u₂) (b := v₂)
      have hv'u₂_lt_v₂ : v'.angleDiff u₂ < v'.angleDiff v₂ := by grind [-Circle.angleDiff]
      have hv₂_le_v : v'.angleDiff v₂ ≤ v'.angleDiff v := hmin₂ v hvδ
      have hv_le_v₁ : v'.angleDiff v ≤ v'.angleDiff v₁ := hmax₁ v hvδ
      have hno_V_1 : ∀ w ∈ V, v'.angleDiff w ≤ v'.angleDiff u₁ → v'.angleDiff w ≤ v'.angleDiff v₁ := by
        intro w hw hle
        rcases eq_or_ne w v₁ with rfl | hwv₁
        · exact le_rfl
        · have hlt := hvw₁ w ⟨hw, hwv₁⟩
          have hv'w_lt_2pi := Circle.angleDiff_lt_two_pi v' w
          have hv₁w_pos := Circle.angleDiff_pos hwv₁.symm
          have heq_w := angleDiff_eq_of_angleDiff (x := v') (a := v₁) (b := w)
          grind [-Circle.angleDiff]
      have hno_V_2 : ∀ w ∈ V, v'.angleDiff u₂ ≤ v'.angleDiff w → v'.angleDiff v₂ ≤ v'.angleDiff w := by
        intro w hw hle
        rcases eq_or_ne w v₂ with rfl | hwv₂
        · exact le_rfl
        · have hlt := hvw₂ w ⟨hw, hwv₂⟩
          have hv'w_ne : v' ≠ w := by
            rintro rfl
            have : v'.angleDiff v' = 0 := circleCoordFrom_self v'
            linarith
          have hv'w_pos := Circle.angleDiff_pos hv'w_ne
          have hv'w_lt_2pi := Circle.angleDiff_lt_two_pi v' w
          have hwv₂_pos := Circle.angleDiff_pos hwv₂
          have hsum_wv₂ := Circle.angleDiff_add_angleDiff hwv₂
          have heq_w := angleDiff_eq_of_angleDiff (x := v') (a := w) (b := v₂)
          grind [-Circle.angleDiff]
      have hu₁u₂_rel : dualEquivRel (univ : Set Circle) Δ u₁ u₂ := by
        rintro ⟨δ', hδ', w₁, hw₁, w₂, hw₂, hcross⟩
        have hw₁V : w₁ ∈ V := ⟨δ', hδ', hw₁⟩
        have hw₂V : w₂ ∈ V := ⟨δ', hδ', hw₂⟩
        have hcross' := hcross.comm isOArc_univ_circle
        rw [crossesOn_univ_iff_circleCoordFrom v'] at hcross'
        rcases hcross' with ⟨hu₁u₂_ne, hw₁w₂_ne, _, _, _, _, hiff⟩
        simp only [onOpenArc, circleCoordFrom] at hiff
        have hw₁_in_iff : (min (v'.angleDiff u₁) (v'.angleDiff u₂) < v'.angleDiff w₁ ∧
            v'.angleDiff w₁ < max (v'.angleDiff u₁) (v'.angleDiff u₂)) ↔
            (v'.angleDiff v₂ ≤ v'.angleDiff w₁ ∧ v'.angleDiff w₁ ≤ v'.angleDiff v₁) := by
          have := hno_V_1 w₁ hw₁V
          have := hno_V_2 w₁ hw₁V
          grind [-Circle.angleDiff]
        have hw₂_in_iff : (min (v'.angleDiff u₁) (v'.angleDiff u₂) < v'.angleDiff w₂ ∧
            v'.angleDiff w₂ < max (v'.angleDiff u₁) (v'.angleDiff u₂)) ↔
            (v'.angleDiff v₂ ≤ v'.angleDiff w₂ ∧ v'.angleDiff w₂ ≤ v'.angleDiff v₁) := by
          have := hno_V_1 w₂ hw₂V
          have := hno_V_2 w₂ hw₂V
          grind [-Circle.angleDiff]
        rw [hw₁_in_iff, hw₂_in_iff] at hiff
        have hδ_ne_δ' : δ ≠ δ' := by
          rintro rfl
          have hw₁_b : v'.angleDiff v₂ ≤ v'.angleDiff w₁ ∧ v'.angleDiff w₁ ≤ v'.angleDiff v₁ :=
            ⟨hmin₂ w₁ hw₁, hmax₁ w₁ hw₁⟩
          have hw₂_b : v'.angleDiff v₂ ≤ v'.angleDiff w₂ ∧ v'.angleDiff w₂ ≤ v'.angleDiff v₁ :=
            ⟨hmin₂ w₂ hw₂, hmax₁ w₂ hw₂⟩
          tauto
        have hdisj : Disjoint δ δ' := hΔ.2.2 hδ hδ' hδ_ne_δ'
        have hw₁_ne_v₁ : w₁ ≠ v₁ := fun h => hdisj.ne_of_mem hv₁δ (h ▸ hw₁) rfl
        have hw₁_ne_v₂ : w₁ ≠ v₂ := fun h => hdisj.ne_of_mem hv₂δ (h ▸ hw₁) rfl
        have hw₂_ne_v₁ : w₂ ≠ v₁ := fun h => hdisj.ne_of_mem hv₁δ (h ▸ hw₂) rfl
        have hw₂_ne_v₂ : w₂ ≠ v₂ := fun h => hdisj.ne_of_mem hv₂δ (h ▸ hw₂) rfl
        have hw₁_ne_v₁_ang : v'.angleDiff w₁ ≠ v'.angleDiff v₁ :=
          (circleCoordFrom v').injective.ne hw₁_ne_v₁
        have hw₁_ne_v₂_ang : v'.angleDiff w₁ ≠ v'.angleDiff v₂ :=
          (circleCoordFrom v').injective.ne hw₁_ne_v₂
        have hw₂_ne_v₁_ang : v'.angleDiff w₂ ≠ v'.angleDiff v₁ :=
          (circleCoordFrom v').injective.ne hw₂_ne_v₁
        have hw₂_ne_v₂_ang : v'.angleDiff w₂ ≠ v'.angleDiff v₂ :=
          (circleCoordFrom v').injective.ne hw₂_ne_v₂
        have hv₁_ne_v₂ : v₁ ≠ v₂ := by
          intro h
          subst h
          grind [-Circle.angleDiff]
        have hv_cross : CrossesOn (univ : Set Circle) v₁ v₂ w₁ w₂ := by
          rw [crossesOn_univ_iff_circleCoordFrom v']
          refine ⟨hv₁_ne_v₂, hw₁w₂_ne, hw₁_ne_v₁.symm, hw₂_ne_v₁.symm,
            hw₁_ne_v₂.symm, hw₂_ne_v₂.symm, ?_⟩
          simp only [onOpenArc, circleCoordFrom]
          grind [-Circle.angleDiff]
        exact hCF ⟨δ, hδ, δ', hδ', hδ_ne_δ', v₁, hv₁δ, v₂, hv₂δ, w₁, hw₁, w₂, hw₂, hv_cross⟩
      let δ_star := {u' ∈ U | dualEquivRel (univ : Set Circle) Δ u₁ u'}
      have hδ_star_mem : δ_star ∈ Δ_star := ⟨u₁, hu₁U, rfl⟩
      have hu₁_in : u₁ ∈ δ_star := ⟨hu₁U, dualEquivRel_refl _ _ u₁⟩
      have hu₂_in : u₂ ∈ δ_star := ⟨hu₂U, hu₁u₂_rel⟩
      have hu_cross : CrossesOn (univ : Set Circle) u₁ u₂ v v' := by
        rw [crossesOn_univ_iff_circleCoordFrom v']
        have hu₁u₂_ne : u₁ ≠ u₂ := fun h => by
          have : v'.angleDiff u₁ = v'.angleDiff u₂ := congrArg (Circle.angleDiff v') h
          linarith
        have hu₁v_ne : u₁ ≠ v := fun h => (hU_sub hu₁U).2 (h ▸ hv)
        have hu₂v_ne : u₂ ≠ v := fun h => (hU_sub hu₂U).2 (h ▸ hv)
        refine ⟨hu₁u₂_ne, hv'v.symm, hu₁v_ne, hv'u₁_ne.symm, hu₂v_ne, hv'u₂_ne.symm, ?_⟩
        simp only [onOpenArc, circleCoordFrom]
        have hv'0 : v'.angleDiff v' = 0 := circleCoordFrom_self v'
        grind [-Circle.angleDiff]
      exact hrel ⟨δ_star, hδ_star_mem, u₁, hu₁_in, u₂, hu₂_in, hu_cross⟩
    · rintro ⟨δ, hδ, hvδ, hv'δ⟩ ⟨δ_star, hδ_star, u₁, hu₁, u₂, hu₂, hcross⟩
      have hδ_star_eq := dualDivision_mem_eq_of_mem isOArc_univ_circle (subset_univ _) hU_sub hδ_star hu₁
      rw [hδ_star_eq] at hu₂
      exact hu₂.2 ⟨δ, hδ, v, hvδ, v', hv'δ, hcross.comm isOArc_univ_circle⟩
  ext s
  simp only [doubleDualDivision, dualDivision, mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨δ, hδ, hvδ⟩ := hv
    convert hδ
    ext v'
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨hv', hrel⟩
      obtain ⟨δ', hδ', hvδ', hv'δ'⟩ := (hrel_iff v ⟨δ, hδ, hvδ⟩ v' hv').mp hrel
      have heq : δ = δ' := by
        by_contra hne
        exact (hΔ.2.2 hδ hδ' hne).ne_of_mem hvδ hvδ' rfl
      exact heq ▸ hv'δ'
    · intro hv'δ
      have hv' : v' ∈ V := ⟨δ, hδ, hv'δ⟩
      exact ⟨hv', (hrel_iff v ⟨δ, hδ, hvδ⟩ v' hv').mpr ⟨δ, hδ, hvδ, hv'δ⟩⟩
  · intro hδ
    obtain ⟨v, hvδ⟩ := hΔ.2.1 s hδ
    have hv : v ∈ V := ⟨s, hδ, hvδ⟩
    refine ⟨v, hv, ?_⟩
    ext v'
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨hv', hrel⟩
      obtain ⟨δ', hδ', hvδ', hv'δ'⟩ := (hrel_iff v hv v' hv').mp hrel
      have heq : s = δ' := by
        by_contra hne
        exact (hΔ.2.2 hδ hδ' hne).ne_of_mem hvδ hvδ' rfl
      exact heq ▸ hv'δ'
    · intro hv's
      have hv' : v' ∈ V := ⟨s, hδ, hv's⟩
      exact ⟨hv', (hrel_iff v hv v' hv').mpr ⟨s, hδ, hvδ, hv's⟩⟩
theorem theorem_2_2_proof : Statement22 := by
  intro S _ C U Δ hC hΔ hV_fin hV_sub hU hCF
  obtain ⟨φ⟩ := hC
  have hinj := injective_oArcMap φ
  have hrange := range_oArcMap φ
  let U₀ := oArcMap φ ⁻¹' U
  let Δ₀ := (preimage (oArcMap φ)) '' Δ
  have hU_eq : oArcMap φ '' U₀ = U :=
    image_preimage_eq_of_subset ((isDualPointSet_subset_diff hU).trans (sdiff_subset.trans hrange.symm.subset))
  have hΔ_eq : (image (oArcMap φ)) '' Δ₀ = Δ := by
    ext δ
    simp only [Δ₀, mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨δ', hδ', rfl⟩
      have hsub : δ' ⊆ range (oArcMap φ) := by
        rw [hrange]
        exact (subset_sUnion_of_mem hδ').trans hV_sub
      rwa [image_preimage_eq_of_subset hsub]
    · intro hδ
      have hsub : δ ⊆ range (oArcMap φ) := by
        rw [hrange]
        exact (subset_sUnion_of_mem hδ).trans hV_sub
      exact ⟨δ, hδ, image_preimage_eq_of_subset hsub⟩
  have hΔ₀ : IsDivision Δ₀ := by
    rw [← isDivision_oArcMap_iff φ, hΔ_eq]
    exact hΔ
  have hV₀_fin : (divisionUnion Δ₀).Finite := by
    refine Finite.of_finite_image ?_ hinj.injOn
    rw [← divisionUnion_oArcMap φ, hΔ_eq]
    exact hV_fin
  have hU₀ : IsDualPointSet (univ : Set Circle) (divisionUnion Δ₀) U₀ := by
    rw [← isDualPointSet_oArcMap_iff φ, ← divisionUnion_oArcMap φ, hΔ_eq, hU_eq]
    exact hU
  have hCF₀ : IsCrossFree (univ : Set Circle) Δ₀ := by
    rw [← isCrossFree_oArcMap_iff φ, hΔ_eq]
    exact hCF
  rw [← hU_eq, ← hΔ_eq, doubleDualDivision_oArcMap, theorem_2_2_univ U₀ Δ₀ hΔ₀ hV₀_fin hU₀ hCF₀]
private def spanSet (c : Circle) (W γ : Set Circle) : Set Circle :=
  {w ∈ W | ∃ a ∈ γ, ∃ b ∈ γ, c.angleDiff a < c.angleDiff w ∧ c.angleDiff w ≤ c.angleDiff b}
private lemma spanSet_subset (c : Circle) (W γ : Set Circle) : spanSet c W γ ⊆ W :=
  fun _ hx => hx.1
private lemma spanSet_strict_mono_of_contained {c a b : Circle} {W γ γ' : Set Circle}
    (hW_fin : W.Finite) (haγ : a ∈ γ) (hbγ : b ∈ γ) (hbW : b ∈ W)
    (hab : c.angleDiff a < c.angleDiff b)
    (hγ'_sub : ∀ z ∈ γ', c.angleDiff a < c.angleDiff z ∧ c.angleDiff z < c.angleDiff b) :
    (spanSet c W γ').ncard < (spanSet c W γ).ncard := by
  refine ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩) (hW_fin.subset (spanSet_subset c W γ))
  · rintro w ⟨hwW, z₁, hz₁, z₂, hz₂, hlt₁, hle₂⟩
    have hz₁_b := (hγ'_sub z₁ hz₁).1
    have hz₂_b := (hγ'_sub z₂ hz₂).2
    exact ⟨hwW, a, haγ, b, hbγ, hz₁_b.trans hlt₁, hle₂.trans hz₂_b.le⟩
  · intro heq
    have hb_in : b ∈ spanSet c W γ := ⟨hbW, a, haγ, b, hbγ, hab, le_rfl⟩
    rw [← heq] at hb_in
    rcases hb_in with ⟨_, z₁, _, z₂, hz₂, _, hle₂⟩
    exact (not_lt_of_ge hle₂) (hγ'_sub z₂ hz₂).2
theorem theorem_2_3_univ (U : Set Circle) (Δ : Set (Set Circle))
    (hΔ : IsDivision Δ) (hV_fin : (divisionUnion Δ).Finite)
    (hU : IsDualPointSet (univ : Set Circle) (divisionUnion Δ) U)
    (hW_ne : (divisionUnion Δ ∪ U).Nonempty) :
    ∃ γ ∈ Δ ∪ dualDivision (univ : Set Circle) U Δ, γ.ncard = 1 := by
  let V := divisionUnion Δ
  let W := V ∪ U
  let Δ_star := dualDivision (univ : Set Circle) U Δ
  have hU_fin : U.Finite := finite_of_isDualPointSet_univ hV_fin hU
  have hW_fin : W.Finite := hV_fin.union hU_fin
  have hU_sub : U ⊆ (univ : Set Circle) \ V := isDualPointSet_subset_diff hU
  have hΔ_star_div : IsDivision Δ_star := isDivision_dualDivision_univ hV_fin hU
  have hV_ne : V.Nonempty := by
    rcases V.eq_empty_or_nonempty with hV_emp | hV_ne
    · have hU_emp : U = ∅ := hU.1 hV_emp
      exfalso
      rcases hW_ne with ⟨x, hxV | hxU⟩
      · exact (hV_emp ▸ hxV : x ∈ (∅ : Set Circle)).elim
      · exact (hU_emp ▸ hxU : x ∈ (∅ : Set Circle)).elim
    · exact hV_ne
  obtain ⟨v₀, hv₀⟩ := hV_ne
  obtain ⟨δ₀, hδ₀, _⟩ := hv₀
  have hAll_fin : (Δ ∪ Δ_star).Finite := hΔ.1.union hΔ_star_div.1
  have hAll_ne : (Δ ∪ Δ_star).Nonempty := ⟨δ₀, Or.inl hδ₀⟩
  obtain ⟨x₀, hx₀⟩ := hW_ne
  obtain ⟨c, hc⟩ := nextSegment_nonempty hW_fin hx₀
  have hcW : c ∉ W := nextSegment_subset_compl hc
  obtain ⟨γ, hγ_in, hγ_min_fin⟩ :=
    hAll_fin.toFinset.exists_min_image (fun γ => (spanSet c W γ).ncard)
      (hAll_fin.toFinset_nonempty.mpr hAll_ne)
  have hγ_mem : γ ∈ Δ ∪ Δ_star := hAll_fin.mem_toFinset.mp hγ_in
  have hγ_min : ∀ γ' ∈ Δ ∪ Δ_star, (spanSet c W γ).ncard ≤ (spanSet c W γ').ncard :=
    fun γ' hγ' => hγ_min_fin γ' (hAll_fin.mem_toFinset.mpr hγ')
  refine ⟨γ, hγ_mem, ?_⟩
  have hγ_ne_fin : γ.Nonempty ∧ γ.Finite ∧ γ ⊆ W := by
    rcases hγ_mem with hγΔ | hγΔ_star
    · have hsub : γ ⊆ W := (subset_sUnion_of_mem hγΔ).trans subset_union_left
      exact ⟨hΔ.2.1 γ hγΔ, hW_fin.subset hsub, hsub⟩
    · have hsub : γ ⊆ divisionUnion Δ_star := subset_sUnion_of_mem hγΔ_star
      rw [divisionUnion_dualDivision] at hsub
      have hsubW : γ ⊆ W := hsub.trans subset_union_right
      exact ⟨hΔ_star_div.2.1 γ hγΔ_star, hW_fin.subset hsubW, hsubW⟩
  obtain ⟨a, haγ, hmin_a⟩ := exists_min_on_finite hγ_ne_fin.2.1 hγ_ne_fin.1 (Circle.angleDiff c)
  obtain ⟨b, hbγ, hmax_b⟩ := exists_max_on_finite hγ_ne_fin.2.1 hγ_ne_fin.1 (Circle.angleDiff c)
  rcases eq_or_ne a b with rfl | hab_ne
  · have hγ_eq : γ = {a} := by
      ext z
      simp only [mem_singleton_iff]
      refine ⟨fun hz => ?_, fun h => h.symm ▸ haγ⟩
      have hle1 := hmin_a z hz
      have hle2 := hmax_b z hz
      exact (circleCoordFrom c).injective (le_antisymm hle2 hle1)
    rw [hγ_eq, ncard_singleton]
  · exfalso
    have hab_lt : c.angleDiff a < c.angleDiff b :=
      lt_of_le_of_ne (hmin_a b hbγ) ((circleCoordFrom c).injective.ne hab_ne)
    have haW : a ∈ W := hγ_ne_fin.2.2 haγ
    have hbW : b ∈ W := hγ_ne_fin.2.2 hbγ
    have hca_ne : c ≠ a := fun h => hcW (h ▸ haW)
    have hcb_ne : c ≠ b := fun h => hcW (h ▸ hbW)
    have hca_pos := Circle.angleDiff_pos hca_ne
    have hcb_lt_2pi := Circle.angleDiff_lt_two_pi c b
    have heq_ab := angleDiff_eq_of_angleDiff (x := c) (a := a) (b := b)
    rcases hγ_mem with hγΔ | hγΔ_star
    · have haV : a ∈ V := ⟨γ, hγΔ, haγ⟩
      have hbV : b ∈ V := ⟨γ, hγΔ, hbγ⟩
      obtain ⟨u, hu_eq⟩ := exists_unique_mem_nextSegment_of_isDualPointSet hV_fin hU haV
      obtain ⟨huU, hua_ne, hvw, _⟩ := nextSegment_dual_properties hU haV hu_eq
      have hau_lt_ab : a.angleDiff u < a.angleDiff b := hvw b ⟨hbV, hab_ne.symm⟩
      have hau_pos := Circle.angleDiff_pos hua_ne.symm
      have huW : u ∈ W := Or.inr huU
      have hcu_ne : c ≠ u := fun h => hcW (h ▸ huW)
      have hcu_pos := Circle.angleDiff_pos hcu_ne
      have hcu_lt_2pi := Circle.angleDiff_lt_two_pi c u
      have heq_au := angleDiff_eq_of_angleDiff (x := c) (a := a) (b := u)
      have hcu_in : c.angleDiff a < c.angleDiff u ∧ c.angleDiff u < c.angleDiff b := by
        grind [-Circle.angleDiff]
      let γ' := {u' ∈ U | dualEquivRel (univ : Set Circle) Δ u u'}
      have hγ'_mem : γ' ∈ Δ ∪ Δ_star := Or.inr ⟨u, huU, rfl⟩
      have hγ'_sub : ∀ u' ∈ γ', c.angleDiff a < c.angleDiff u' ∧ c.angleDiff u' < c.angleDiff b := by
        intro u' ⟨hu'U, hrel⟩
        rcases eq_or_ne u' u with rfl | hu'u_ne
        · exact hcu_in
        · by_contra hnot
          have hau_ne : a ≠ u := hua_ne.symm
          have hbu_ne : b ≠ u := fun h => (hU_sub huU).2 (h ▸ hbV)
          have hau'_ne : a ≠ u' := fun h => (hU_sub hu'U).2 (h ▸ haV)
          have hbu'_ne : b ≠ u' := fun h => (hU_sub hu'U).2 (h ▸ hbV)
          have hau'_ang : c.angleDiff a ≠ c.angleDiff u' := (circleCoordFrom c).injective.ne hau'_ne
          have hbu'_ang : c.angleDiff b ≠ c.angleDiff u' := (circleCoordFrom c).injective.ne hbu'_ne
          have hcross : CrossesOn (univ : Set Circle) a b u u' := by
            rw [crossesOn_univ_iff_circleCoordFrom c]
            refine ⟨hab_ne, hu'u_ne.symm, hau_ne, hau'_ne, hbu_ne, hbu'_ne, ?_⟩
            simp only [onOpenArc, circleCoordFrom]
            grind [-Circle.angleDiff]
          exact hrel ⟨γ, hγΔ, a, haγ, b, hbγ, hcross⟩
      have hlt_card := spanSet_strict_mono_of_contained hW_fin haγ hbγ hbW hab_lt hγ'_sub
      exact (not_lt_of_ge (hγ_min γ' hγ'_mem)) hlt_card
    · have hγ_sub_U : γ ⊆ U := by
        have hsub : γ ⊆ divisionUnion Δ_star := subset_sUnion_of_mem hγΔ_star
        rwa [divisionUnion_dualDivision] at hsub
      have haU : a ∈ U := hγ_sub_U haγ
      have hbU : b ∈ U := hγ_sub_U hbγ
      have hU_symm := isDualPointSet_univ_symm hV_fin hU
      obtain ⟨v, hv_eq⟩ := exists_unique_mem_nextSegment_of_isDualPointSet hU_fin hU_symm haU
      obtain ⟨hvV, hva_ne, hvu, _⟩ := nextSegment_dual_properties hU_symm haU hv_eq
      have hav_lt_ab : a.angleDiff v < a.angleDiff b := hvu b ⟨hbU, hab_ne.symm⟩
      have hav_pos := Circle.angleDiff_pos hva_ne.symm
      have hvW : v ∈ W := Or.inl hvV
      have hcv_ne : c ≠ v := fun h => hcW (h ▸ hvW)
      have hcv_pos := Circle.angleDiff_pos hcv_ne
      have hcv_lt_2pi := Circle.angleDiff_lt_two_pi c v
      have heq_av := angleDiff_eq_of_angleDiff (x := c) (a := a) (b := v)
      have hcv_in : c.angleDiff a < c.angleDiff v ∧ c.angleDiff v < c.angleDiff b := by
        grind [-Circle.angleDiff]
      have ⟨γ', hγ'Δ, hvγ'⟩ := hvV
      have hγ'_mem : γ' ∈ Δ ∪ Δ_star := Or.inl hγ'Δ
      have hγ_eq := dualDivision_mem_eq_of_mem isOArc_univ_circle (subset_univ _) hU_sub hγΔ_star haγ
      have hab_rel : dualEquivRel (univ : Set Circle) Δ a b := by
        rw [hγ_eq] at hbγ
        exact hbγ.2
      have hγ'_sub : ∀ v' ∈ γ', c.angleDiff a < c.angleDiff v' ∧ c.angleDiff v' < c.angleDiff b := by
        intro v' hv'γ'
        have hv'V : v' ∈ V := ⟨γ', hγ'Δ, hv'γ'⟩
        rcases eq_or_ne v' v with rfl | hv'v_ne
        · exact hcv_in
        · by_contra hnot
          have hav_ne : a ≠ v := hva_ne.symm
          have hbv_ne : b ≠ v := fun h => (hU_sub hbU).2 (h ▸ hvV)
          have hav'_ne : a ≠ v' := fun h => (hU_sub haU).2 (h ▸ hv'V)
          have hbv'_ne : b ≠ v' := fun h => (hU_sub hbU).2 (h ▸ hv'V)
          have hav'_ang : c.angleDiff a ≠ c.angleDiff v' := (circleCoordFrom c).injective.ne hav'_ne
          have hbv'_ang : c.angleDiff b ≠ c.angleDiff v' := (circleCoordFrom c).injective.ne hbv'_ne
          have hcross : CrossesOn (univ : Set Circle) a b v v' := by
            rw [crossesOn_univ_iff_circleCoordFrom c]
            refine ⟨hab_ne, hv'v_ne.symm, hav_ne, hav'_ne, hbv_ne, hbv'_ne, ?_⟩
            simp only [onOpenArc, circleCoordFrom]
            grind [-Circle.angleDiff]
          exact hab_rel ⟨γ', hγ'Δ, v, hvγ', v', hv'γ', hcross.comm isOArc_univ_circle⟩
      have hlt_card := spanSet_strict_mono_of_contained hW_fin haγ hbγ hbW hab_lt hγ'_sub
      exact (not_lt_of_ge (hγ_min γ' hγ'_mem)) hlt_card
theorem theorem_2_3_proof : Statement23 := by
  intro S _ C U Δ hC hΔ hV_fin hV_sub hU hW_ne
  obtain ⟨φ⟩ := hC
  have hinj := injective_oArcMap φ
  have hrange := range_oArcMap φ
  let U₀ := oArcMap φ ⁻¹' U
  let Δ₀ := (preimage (oArcMap φ)) '' Δ
  have hU_eq : oArcMap φ '' U₀ = U :=
    image_preimage_eq_of_subset ((isDualPointSet_subset_diff hU).trans (sdiff_subset.trans hrange.symm.subset))
  have hΔ_eq : (image (oArcMap φ)) '' Δ₀ = Δ := by
    ext δ
    simp only [Δ₀, mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨δ', hδ', rfl⟩
      have hsub : δ' ⊆ range (oArcMap φ) := by
        rw [hrange]
        exact (subset_sUnion_of_mem hδ').trans hV_sub
      rwa [image_preimage_eq_of_subset hsub]
    · intro hδ
      have hsub : δ ⊆ range (oArcMap φ) := by
        rw [hrange]
        exact (subset_sUnion_of_mem hδ).trans hV_sub
      exact ⟨δ, hδ, image_preimage_eq_of_subset hsub⟩
  have hΔ₀ : IsDivision Δ₀ := by
    rw [← isDivision_oArcMap_iff φ, hΔ_eq]
    exact hΔ
  have hV₀_fin : (divisionUnion Δ₀).Finite := by
    refine Finite.of_finite_image ?_ hinj.injOn
    rw [← divisionUnion_oArcMap φ, hΔ_eq]
    exact hV_fin
  have hU₀ : IsDualPointSet (univ : Set Circle) (divisionUnion Δ₀) U₀ := by
    rw [← isDualPointSet_oArcMap_iff φ, ← divisionUnion_oArcMap φ, hΔ_eq, hU_eq]
    exact hU
  have hW₀_ne : (divisionUnion Δ₀ ∪ U₀).Nonempty := by
    have heq : oArcMap φ '' (divisionUnion Δ₀ ∪ U₀) = divisionUnion Δ ∪ U := by
      rw [image_union, ← divisionUnion_oArcMap φ, hΔ_eq, hU_eq]
    exact (heq ▸ hW_ne).of_image
  obtain ⟨γ₀, hγ₀_mem, hγ₀_card⟩ := theorem_2_3_univ U₀ Δ₀ hΔ₀ hV₀_fin hU₀ hW₀_ne
  refine ⟨oArcMap φ '' γ₀, ?_, ?_⟩
  · rw [← hΔ_eq, ← hU_eq, dualDivision_oArcMap, ← image_union]
    exact mem_image_of_mem _ hγ₀_mem
  · rw [ncard_image_of_injective _ hinj]
    exact hγ₀_card
end GraphMinor.GM06
end
section
namespace GraphMinor.GM06
open Set Function Topology GraphMinor.Surface

theorem not_crossesOn_self_right {S : Type} [TopologicalSpace S] {C : Set S} {a c x : S} :
    ¬ CrossesOn C a c x x :=
  fun h => h.2.2.2.2.2.1 rfl
theorem divisionCount_self_eq_one_of_mem {S : Type} [TopologicalSpace S] {C : Set S}
    {Δ : Set (Set S)} {x : S} (hΔ : IsDivision Δ) (hx : x ∈ divisionUnion Δ) :
    divisionCount C Δ x x = 1 := by
  obtain ⟨δ₀, hδ₀, hxδ₀⟩ := hx
  unfold divisionCount
  have heq : {δ ∈ Δ | (δ ∩ {x, x}).Nonempty ∨ ∃ u ∈ δ, ∃ v ∈ δ, CrossesOn C u v x x} = {δ₀} := by
    ext δ
    simp only [pair_eq_singleton, inter_singleton_nonempty, not_crossesOn_self_right,
      and_false, exists_false, or_false, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hδ, hxδ⟩
      by_contra hne
      exact (hΔ.2.2 hδ hδ₀ hne).ne_of_mem hxδ hxδ₀ rfl
    · rintro rfl
      exact ⟨hδ₀, hxδ₀⟩
  rw [heq, ncard_singleton]
theorem divisionCount_self_eq_zero_of_not_mem {S : Type} [TopologicalSpace S] {C : Set S}
    {Δ : Set (Set S)} {x : S} (hx : x ∉ divisionUnion Δ) :
    divisionCount C Δ x x = 0 := by
  unfold divisionCount
  have heq : {δ ∈ Δ | (δ ∩ {x, x}).Nonempty ∨ ∃ u ∈ δ, ∃ v ∈ δ, CrossesOn C u v x x} = ∅ := by
    ext δ
    simp only [pair_eq_singleton, inter_singleton_nonempty, not_crossesOn_self_right,
      and_false, exists_false, or_false, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hδ hxδ
    exact hx ⟨δ, hδ, hxδ⟩
  rw [heq, ncard_empty]
theorem theorem_2_4_self {S : Type} [TopologicalSpace S] (C U : Set S) (Δ : Set (Set S))
    (x : S) (hV_fin : (divisionUnion Δ).Finite) (hV_sub : divisionUnion Δ ⊆ C)
    (hC : IsOArc C) (hΔ : IsDivision Δ) (hU : IsDualPointSet C (divisionUnion Δ) U)
    (hx : x ∈ divisionUnion Δ ∪ U) :
    ((x ∈ divisionUnion Δ ∧ x ∈ divisionUnion Δ →
        (divisionCount C Δ x x : ℤ) - (divisionCount C (dualDivision C U Δ) x x : ℤ) = 1) ∧
     (x ∈ U ∧ x ∈ U →
        (divisionCount C Δ x x : ℤ) - (divisionCount C (dualDivision C U Δ) x x : ℤ) = -1) ∧
     (¬ (x ∈ divisionUnion Δ ∧ x ∈ divisionUnion Δ) → ¬ (x ∈ U ∧ x ∈ U) →
        (divisionCount C Δ x x : ℤ) - (divisionCount C (dualDivision C U Δ) x x : ℤ) = 0)) := by
  have hU_sub : U ⊆ C \ divisionUnion Δ := isDualPointSet_subset_diff hU
  have hΔ_star_union : divisionUnion (dualDivision C U Δ) = U := divisionUnion_dualDivision C U Δ
  have hΔ_star_div : IsDivision (dualDivision C U Δ) := by
    obtain ⟨φ⟩ := hC
    have hinj := injective_oArcMap φ
    have hrange := range_oArcMap φ
    let U₀ := oArcMap φ ⁻¹' U
    let Δ₀ := (preimage (oArcMap φ)) '' Δ
    have hU_eq : oArcMap φ '' U₀ = U :=
      image_preimage_eq_of_subset (hU_sub.trans (sdiff_subset.trans hrange.symm.subset))
    have hΔ_eq : (image (oArcMap φ)) '' Δ₀ = Δ := by
      ext δ
      simp only [Δ₀, mem_image, exists_exists_and_eq_and]
      constructor
      · rintro ⟨δ', hδ', rfl⟩
        have hsub : δ' ⊆ range (oArcMap φ) := by
          rw [hrange]
          exact (subset_sUnion_of_mem hδ').trans hV_sub
        rwa [image_preimage_eq_of_subset hsub]
      · intro hδ
        have hsub : δ ⊆ range (oArcMap φ) := by
          rw [hrange]
          exact (subset_sUnion_of_mem hδ).trans hV_sub
        exact ⟨δ, hδ, image_preimage_eq_of_subset hsub⟩
    have hV₀_fin : (divisionUnion Δ₀).Finite := by
      refine Finite.of_finite_image ?_ hinj.injOn
      rw [← divisionUnion_oArcMap φ, hΔ_eq]
      exact hV_fin
    have hU₀ : IsDualPointSet (univ : Set Circle) (divisionUnion Δ₀) U₀ := by
      rw [← isDualPointSet_oArcMap_iff φ, ← divisionUnion_oArcMap φ, hΔ_eq, hU_eq]
      exact hU
    rw [← hU_eq, ← hΔ_eq, dualDivision_oArcMap, isDivision_oArcMap_iff]
    exact isDivision_dualDivision_univ hV₀_fin hU₀
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hxV, _⟩
    have hxU : x ∉ divisionUnion (dualDivision C U Δ) := by
      rw [hΔ_star_union]
      exact fun h => (hU_sub h).2 hxV
    rw [divisionCount_self_eq_one_of_mem hΔ hxV, divisionCount_self_eq_zero_of_not_mem hxU]
    norm_num
  · rintro ⟨hxU, _⟩
    have hxV : x ∉ divisionUnion Δ := (hU_sub hxU).2
    have hxU' : x ∈ divisionUnion (dualDivision C U Δ) := by rwa [hΔ_star_union]
    rw [divisionCount_self_eq_zero_of_not_mem hxV, divisionCount_self_eq_one_of_mem hΔ_star_div hxU']
    norm_num
  · intro hnotV hnotU
    rcases hx with hxV | hxU
    · exact (hnotV ⟨hxV, hxV⟩).elim
    · exact (hnotU ⟨hxU, hxU⟩).elim
theorem divisionCount_oArcMap {S : Type} [TopologicalSpace S] {C : Set S} (φ : Circle ≃ₜ C)
    (Δ : Set (Set Circle)) (x y : Circle) :
    divisionCount C ((image (oArcMap φ)) '' Δ) (oArcMap φ x) (oArcMap φ y) =
      divisionCount (univ : Set Circle) Δ x y := by
  have hinj := injective_oArcMap φ
  have himg_inj : Injective (image (oArcMap φ)) := image_injective.mpr hinj
  unfold divisionCount
  have heq : {δ ∈ (image (oArcMap φ)) '' Δ |
      (δ ∩ {oArcMap φ x, oArcMap φ y}).Nonempty ∨
        ∃ u ∈ δ, ∃ v ∈ δ, CrossesOn C u v (oArcMap φ x) (oArcMap φ y)} =
    (image (oArcMap φ)) '' {δ ∈ Δ |
      (δ ∩ {x, y}).Nonempty ∨ ∃ u ∈ δ, ∃ v ∈ δ, CrossesOn (univ : Set Circle) u v x y} := by
    ext s
    simp only [mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨⟨δ, hδ, rfl⟩, hcond⟩
      refine ⟨δ, ⟨hδ, ?_⟩, rfl⟩
      have hpair : ({oArcMap φ x, oArcMap φ y} : Set S) = oArcMap φ '' {x, y} := by rw [Set.image_insert_eq, Set.image_singleton]
      rw [hpair, ← image_inter hinj, image_nonempty] at hcond
      simp only [mem_image, exists_exists_and_eq_and, crossesOn_oArcMap_iff] at hcond
      exact hcond
    · rintro ⟨δ, ⟨hδ, hcond⟩, rfl⟩
      refine ⟨⟨δ, hδ, rfl⟩, ?_⟩
      have hpair : ({oArcMap φ x, oArcMap φ y} : Set S) = oArcMap φ '' {x, y} := by rw [Set.image_insert_eq, Set.image_singleton]
      rw [hpair, ← image_inter hinj, image_nonempty]
      simp only [mem_image, exists_exists_and_eq_and, crossesOn_oArcMap_iff]
      exact hcond
  rw [heq, ncard_image_of_injective _ himg_inj]
private def IsActiveFor (x y : Circle) (δ : Set Circle) : Prop :=
  x ∉ δ ∧
  (∃ v₁ ∈ δ, x.angleDiff v₁ ≤ x.angleDiff y) ∧
  (∃ v₂ ∈ δ, x.angleDiff y ≤ x.angleDiff v₂)
private lemma active_iff_counted_not_mem_x {x y : Circle} (hxy : x ≠ y) {δ : Set Circle} :
    ((δ ∩ {x, y}).Nonempty ∨ ∃ u ∈ δ, ∃ v ∈ δ, CrossesOn (univ : Set Circle) u v x y) ∧ x ∉ δ ↔
      IsActiveFor x y δ := by
  have hxy_pos : 0 < x.angleDiff y := Circle.angleDiff_pos hxy
  constructor
  · rintro ⟨hcount, hxδ⟩
    refine ⟨hxδ, ?_⟩
    rcases hcount with ⟨z, hzδ, hzx | hzy⟩ | ⟨u, huδ, v, hvδ, hcross⟩
    · subst hzx
      exact (hxδ hzδ).elim
    · rw [mem_singleton_iff] at hzy
      subst hzy
      exact ⟨⟨z, hzδ, le_rfl⟩, ⟨z, hzδ, le_rfl⟩⟩
    · have hcross' := hcross.comm isOArc_univ_circle
      rw [crossesOn_univ_iff_angleDiff] at hcross'
      rcases hcross' with ⟨_, _, _, _, hyu, hyv, hiff⟩
      have hyu_ang : x.angleDiff y ≠ x.angleDiff u := (circleCoordFrom x).injective.ne hyu
      have hyv_ang : x.angleDiff y ≠ x.angleDiff v := (circleCoordFrom x).injective.ne hyv
      by_cases hu_lt : x.angleDiff u < x.angleDiff y
      · have hv_ge : x.angleDiff y ≤ x.angleDiff v := not_lt.mp (hiff.mp hu_lt)
        exact ⟨⟨u, huδ, hu_lt.le⟩, ⟨v, hvδ, hv_ge⟩⟩
      · have hv_lt : x.angleDiff v < x.angleDiff y := by tauto
        have hu_ge : x.angleDiff y ≤ x.angleDiff u := not_lt.mp hu_lt
        exact ⟨⟨v, hvδ, hv_lt.le⟩, ⟨u, huδ, hu_ge⟩⟩
  · rintro ⟨hxδ, ⟨v₁, hv₁δ, hle₁⟩, ⟨v₂, hv₂δ, hle₂⟩⟩
    refine ⟨?_, hxδ⟩
    by_cases hyδ : y ∈ δ
    · exact Or.inl ⟨y, hyδ, mem_insert_of_mem x (mem_singleton y)⟩
    · right
      have hv₁x : x ≠ v₁ := fun h => hxδ (h ▸ hv₁δ)
      have hv₂x : x ≠ v₂ := fun h => hxδ (h ▸ hv₂δ)
      have hv₁y : y ≠ v₁ := fun h => hyδ (h ▸ hv₁δ)
      have hv₂y : y ≠ v₂ := fun h => hyδ (h ▸ hv₂δ)
      have hlt₁ : x.angleDiff v₁ < x.angleDiff y :=
        lt_of_le_of_ne hle₁ ((circleCoordFrom x).injective.ne hv₁y.symm)
      have hlt₂ : x.angleDiff y < x.angleDiff v₂ :=
        lt_of_le_of_ne hle₂ ((circleCoordFrom x).injective.ne hv₂y)
      have hv₁v₂ : v₁ ≠ v₂ := fun h => by
        have : x.angleDiff v₁ = x.angleDiff v₂ := congrArg (Circle.angleDiff x) h
        linarith
      refine ⟨v₁, hv₁δ, v₂, hv₂δ, (CrossesOn.comm isOArc_univ_circle ?_)⟩
      rw [crossesOn_univ_iff_angleDiff]
      exact ⟨hxy, hv₁v₂, hv₁x, hv₂x, hv₁y, hv₂y, ⟨fun _ => not_lt_of_ge hlt₂.le, fun _ => hlt₁⟩⟩
private lemma divisionCount_eq_active_add_mem {Δ : Set (Set Circle)} (hΔ : IsDivision Δ)
    {x y : Circle} (hxy : x ≠ y) :
    (divisionCount (univ : Set Circle) Δ x y : ℤ) - ((divisionUnion Δ ∩ {x}).ncard : ℤ) =
      ({δ ∈ Δ | IsActiveFor x y δ}.ncard : ℤ) := by
  let S_all := {δ ∈ Δ | (δ ∩ {x, y}).Nonempty ∨ ∃ u ∈ δ, ∃ v ∈ δ, CrossesOn (univ : Set Circle) u v x y}
  let S_act := {δ ∈ Δ | IsActiveFor x y δ}
  let S_x := {δ ∈ Δ | x ∈ δ}
  have hS_all_fin : S_all.Finite := hΔ.1.subset fun _ h => h.1
  have hS_act_fin : S_act.Finite := hΔ.1.subset fun _ h => h.1
  have hS_x_fin : S_x.Finite := hΔ.1.subset fun _ h => h.1
  have hdisj : Disjoint S_act S_x := by
    rw [disjoint_left]
    intro δ h1 h2
    exact h1.2.1 h2.2
  have hunion : S_all = S_act ∪ S_x := by
    ext δ
    simp only [S_all, S_act, S_x, mem_ofPred_eq, mem_union]
    by_cases hxδ : x ∈ δ
    · have hmem : (δ ∩ {x, y}).Nonempty := ⟨x, hxδ, mem_insert x {y}⟩
      have hnot : ¬ IsActiveFor x y δ := fun h => h.1 hxδ
      exact ⟨fun h => Or.inr ⟨h.1, hxδ⟩, fun h => ⟨h.elim (fun h1 => h1.1) (fun h2 => h2.1), Or.inl hmem⟩⟩
    · have hiff := active_iff_counted_not_mem_x hxy (δ := δ)
      constructor
      · rintro ⟨hδ, hcond⟩
        exact Or.inl ⟨hδ, hiff.mp ⟨hcond, hxδ⟩⟩
      · rintro (⟨hδ, hact⟩ | ⟨_, hxδ'⟩)
        · exact ⟨hδ, (hiff.mpr hact).1⟩
        · exact (hxδ hxδ').elim
  have hcard_union : S_all.ncard = S_act.ncard + S_x.ncard := by
    rw [hunion]
    exact ncard_union_eq hdisj hS_act_fin hS_x_fin
  have hcard_x : S_x.ncard = (divisionUnion Δ ∩ {x}).ncard := by
    by_cases hxV : x ∈ divisionUnion Δ
    · obtain ⟨δ₀, hδ₀, hxδ₀⟩ := hxV
      have h1 : S_x = {δ₀} := by
        ext δ
        simp only [S_x, mem_ofPred_eq, mem_singleton_iff]
        refine ⟨fun ⟨hδ, hxδ⟩ => ?_, fun h => h ▸ ⟨hδ₀, hxδ₀⟩⟩
        by_contra hne
        exact (hΔ.2.2 hδ hδ₀ hne).ne_of_mem hxδ hxδ₀ rfl
      have h2 : divisionUnion Δ ∩ {x} = {x} := by
        ext z
        simp only [mem_inter_iff, mem_singleton_iff, and_iff_right_iff_imp]
        rintro rfl
        exact ⟨δ₀, hδ₀, hxδ₀⟩
      rw [h1, h2, ncard_singleton, ncard_singleton]
    · have h1 : S_x = ∅ := by
        ext δ
        simp only [S_x, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro hδ hxδ
        exact hxV ⟨δ, hδ, hxδ⟩
      have h2 : divisionUnion Δ ∩ {x} = ∅ := by
        ext z
        simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
        rintro h rfl
        exact hxV h
      rw [h1, h2, ncard_empty, ncard_empty]
  change (S_all.ncard : ℤ) - ((divisionUnion Δ ∩ {x}).ncard : ℤ) = (S_act.ncard : ℤ)
  rw [hcard_union, ← hcard_x]
  omega
private lemma angleDiff_cases (x a b : Circle) :
    (x.angleDiff a ≤ x.angleDiff b ∧ a.angleDiff b = x.angleDiff b - x.angleDiff a) ∨
    (x.angleDiff b < x.angleDiff a ∧ a.angleDiff b = 2 * Real.pi + x.angleDiff b - x.angleDiff a) := by
  have h := angleDiff_eq_of_angleDiff (x := x) (a := a) (b := b)
  split_ifs at h with hle
  · exact Or.inl ⟨hle, h⟩
  · exact Or.inr ⟨not_le.mp hle, h⟩
private lemma prevSegment_angleDiff_bounds {V U : Set Circle}
    (hU : IsDualPointSet (univ : Set Circle) V U)
    {x v₁ u₁ : Circle} (hx : x ∈ V ∪ U) (hv₁V : v₁ ∈ V) (hv₁x : x ≠ v₁)
    (hu₁_eq : U ∩ prevSegment V v₁ = {u₁}) :
    u₁ ∈ U ∧ u₁ ≠ v₁ ∧
    x.angleDiff u₁ < x.angleDiff v₁ ∧
    (∀ w ∈ V, x.angleDiff u₁ ≤ x.angleDiff w → x.angleDiff v₁ ≤ x.angleDiff w) ∧
    (∀ u ∈ U, x.angleDiff u₁ < x.angleDiff u → x.angleDiff v₁ < x.angleDiff u) := by
  have hU_sub : U ⊆ (univ : Set Circle) \ V := isDualPointSet_subset_diff hU
  obtain ⟨hu₁U, hu₁v₁, hvw₁, hu'w₁⟩ := prevSegment_dual_properties hU hv₁V hu₁_eq
  have hxv₁_pos := Circle.angleDiff_pos hv₁x
  have hxv₁_lt_2pi := Circle.angleDiff_lt_two_pi x v₁
  have hu₁v₁_pos := Circle.angleDiff_pos hu₁v₁
  have hxu₁_lt_v₁ : x.angleDiff u₁ < x.angleDiff v₁ := by
    rcases eq_or_ne x u₁ with rfl | hxu₁_ne
    · have hx0 : x.angleDiff x = 0 := circleCoordFrom_self x
      linarith
    · have hxu₁_pos := Circle.angleDiff_pos hxu₁_ne
      have hxu₁_lt_2pi := Circle.angleDiff_lt_two_pi x u₁
      have hlt : u₁.angleDiff v₁ < x.angleDiff v₁ := by
        rcases hx with hxV | hxU
        · exact hvw₁ x ⟨hxV, hv₁x⟩
        · obtain ⟨w, _, h1, h2⟩ := hu'w₁ x ⟨hxU, hxu₁_ne⟩
          exact h1.trans h2
      rcases angleDiff_cases x u₁ v₁ with ⟨_, heq⟩ | ⟨_, heq⟩ <;> linarith
  have hno_V_1 : ∀ w ∈ V, x.angleDiff u₁ ≤ x.angleDiff w → x.angleDiff v₁ ≤ x.angleDiff w := by
    intro w hw hle
    rcases eq_or_ne w v₁ with rfl | hwv₁
    · exact le_rfl
    · have hlt := hvw₁ w ⟨hw, hwv₁⟩
      have hxw_ne : x ≠ w := by
        rintro rfl
        have hx0 : x.angleDiff x = 0 := circleCoordFrom_self x
        rcases eq_or_ne x u₁ with rfl | hxu₁
        · exact (hU_sub hu₁U).2 hw
        · have := Circle.angleDiff_pos hxu₁
          linarith
      have hxw_pos := Circle.angleDiff_pos hxw_ne
      have hxw_lt_2pi := Circle.angleDiff_lt_two_pi x w
      have hwv₁_pos := Circle.angleDiff_pos hwv₁
      rcases angleDiff_cases x w v₁ with ⟨_, heq_w⟩ | ⟨_, heq_w⟩ <;>
        rcases angleDiff_cases x u₁ v₁ with ⟨_, heq_u₁⟩ | ⟨_, heq_u₁⟩ <;>
        linarith
  have hno_U_1 : ∀ u ∈ U, x.angleDiff u₁ < x.angleDiff u → x.angleDiff v₁ < x.angleDiff u := by
    intro u huU hu₁_lt_u
    by_contra! hle
    have hu_ne_u₁ : u ≠ u₁ := fun h => by subst h; exact lt_irrefl _ hu₁_lt_u
    obtain ⟨w, _, hlt1, hlt2⟩ := hu'w₁ u ⟨huU, hu_ne_u₁⟩
    have hlt : u₁.angleDiff v₁ < u.angleDiff v₁ := hlt1.trans hlt2
    have hxu_ne : x ≠ u := fun h => by
      subst h
      have hx0 : x.angleDiff x = 0 := circleCoordFrom_self x
      have := Circle.angleDiff_nonneg x u₁
      linarith
    have hxu_pos := Circle.angleDiff_pos hxu_ne
    have hxu_lt_2pi := Circle.angleDiff_lt_two_pi x u
    have huv₁_ne : u ≠ v₁ := fun h => (hU_sub huU).2 (h ▸ hv₁V)
    have huv₁_pos := Circle.angleDiff_pos huv₁_ne
    rcases angleDiff_cases x u v₁ with ⟨_, heq_u⟩ | ⟨_, heq_u⟩ <;>
      rcases angleDiff_cases x u₁ v₁ with ⟨_, heq_u₁⟩ | ⟨_, heq_u₁⟩ <;>
      linarith
  exact ⟨hu₁U, hu₁v₁, hxu₁_lt_v₁, hno_V_1, hno_U_1⟩
private lemma nextSegment_angleDiff_bounds {V U : Set Circle}
    (hU : IsDualPointSet (univ : Set Circle) V U)
    {x v₂ u₂ : Circle} (hx : x ∈ V ∪ U) (hv₂V : v₂ ∈ V) (hv₂x : x ≠ v₂)
    (hx_not_V : x ∉ V) (hu₂_eq : U ∩ nextSegment V v₂ = {u₂}) :
    u₂ ∈ U ∧ u₂ ≠ v₂ ∧
    (x = u₂ ∨ x.angleDiff v₂ < x.angleDiff u₂) ∧
    (∀ w ∈ V, (x = u₂ ∨ x.angleDiff w ≤ x.angleDiff u₂) → x.angleDiff w ≤ x.angleDiff v₂) ∧
    (∀ u ∈ U, (x ≠ u₂ → x.angleDiff u < x.angleDiff u₂) → x.angleDiff u < x.angleDiff v₂) := by
  have hU_sub : U ⊆ (univ : Set Circle) \ V := isDualPointSet_subset_diff hU
  obtain ⟨hu₂U, hu₂v₂, hvw₂, hu'w₂⟩ := nextSegment_dual_properties hU hv₂V hu₂_eq
  have hxv₂_pos := Circle.angleDiff_pos hv₂x
  have hxv₂_lt_2pi := Circle.angleDiff_lt_two_pi x v₂
  have hsum_xv₂ := Circle.angleDiff_add_angleDiff hv₂x
  have hv₂u₂_pos := Circle.angleDiff_pos hu₂v₂.symm
  have hxv₂_lt_u₂ : x = u₂ ∨ x.angleDiff v₂ < x.angleDiff u₂ := by
    rcases eq_or_ne x u₂ with rfl | hxu₂_ne
    · exact Or.inl rfl
    · right
      have hxu₂_pos := Circle.angleDiff_pos hxu₂_ne
      have hxu₂_lt_2pi := Circle.angleDiff_lt_two_pi x u₂
      have hlt : v₂.angleDiff u₂ < v₂.angleDiff x := by
        rcases hx with hxV | hxU
        · exact (hx_not_V hxV).elim
        · obtain ⟨w, _, h1, h2⟩ := hu'w₂ x ⟨hxU, hxu₂_ne⟩
          exact h1.trans h2
      rcases angleDiff_cases x v₂ u₂ with ⟨_, heq⟩ | ⟨_, heq⟩ <;> linarith
  have hno_V_2 : ∀ w ∈ V,
      (x = u₂ ∨ x.angleDiff w ≤ x.angleDiff u₂) → x.angleDiff w ≤ x.angleDiff v₂ := by
    intro w hw hle
    rcases eq_or_ne w v₂ with rfl | hwv₂
    · exact le_rfl
    · have hlt := hvw₂ w ⟨hw, hwv₂⟩
      have hxw_ne : x ≠ w := fun h => hx_not_V (h ▸ hw)
      have hxw_pos := Circle.angleDiff_pos hxw_ne
      have hxw_lt_2pi := Circle.angleDiff_lt_two_pi x w
      have hv₂w_pos := Circle.angleDiff_pos hwv₂.symm
      rcases angleDiff_cases x v₂ w with ⟨_, heq_w⟩ | ⟨_, heq_w⟩
      · rcases hxv₂_lt_u₂ with rfl | hlt_u₂
        · linarith
        · have hle' : x.angleDiff w ≤ x.angleDiff u₂ := hle.resolve_left (fun h => by subst h; linarith)
          have hxu₂_lt_2pi := Circle.angleDiff_lt_two_pi x u₂
          rcases angleDiff_cases x v₂ u₂ with ⟨_, heq_u₂⟩ | ⟨_, heq_u₂⟩ <;>
            linarith
      · linarith
  have hno_U_2 : ∀ u ∈ U,
      (x ≠ u₂ → x.angleDiff u < x.angleDiff u₂) → x.angleDiff u < x.angleDiff v₂ := by
    intro u huU hu_lt_u₂
    by_contra! hge
    have hu_ne_u₂ : u ≠ u₂ := by
      rintro rfl
      rcases eq_or_ne x u with rfl | hxu
      · have hx0 : x.angleDiff x = 0 := circleCoordFrom_self x
        linarith
      · exact lt_irrefl _ (hu_lt_u₂ hxu)
    obtain ⟨w, _, hlt1, hlt2⟩ := hu'w₂ u ⟨huU, hu_ne_u₂⟩
    have hlt : v₂.angleDiff u₂ < v₂.angleDiff u := hlt1.trans hlt2
    have hxu_lt_2pi := Circle.angleDiff_lt_two_pi x u
    have hv₂u_ne : v₂ ≠ u := fun h => (hU_sub huU).2 (h ▸ hv₂V)
    have hv₂u_pos := Circle.angleDiff_pos hv₂u_ne
    rcases angleDiff_cases x v₂ u with ⟨_, heq_u⟩ | ⟨_, heq_u⟩
    · rcases hxv₂_lt_u₂ with rfl | hlt_u₂
      · linarith
      · have hlt' : x.angleDiff u < x.angleDiff u₂ := hu_lt_u₂ (fun h => by subst h; linarith)
        have hxu₂_lt_2pi := Circle.angleDiff_lt_two_pi x u₂
        rcases angleDiff_cases x v₂ u₂ with ⟨_, heq_u₂⟩ | ⟨_, heq_u₂⟩ <;>
          linarith
    · linarith
  exact ⟨hu₂U, hu₂v₂, hxv₂_lt_u₂, hno_V_2, hno_U_2⟩
private lemma dual_active_of_primal_active {U : Set Circle} {Δ : Set (Set Circle)}
    (hΔ : IsDivision Δ) (hV_fin : (divisionUnion Δ).Finite)
    (hU : IsDualPointSet (univ : Set Circle) (divisionUnion Δ) U)
    (hCF : IsCrossFree (univ : Set Circle) Δ)
    {x y : Circle} (hx : x ∈ divisionUnion Δ ∪ U) (hy : y ∈ divisionUnion Δ ∪ U)
    (hxy : x ≠ y) {δ : Set Circle} (hδ : δ ∈ Δ) (hact : IsActiveFor x y δ) :
    ∃ v₁ ∈ δ, ∃ v₂ ∈ δ,
      (∀ v ∈ δ, x.angleDiff v₁ ≤ x.angleDiff v ∧ x.angleDiff v ≤ x.angleDiff v₂) ∧
      x.angleDiff v₁ ≤ x.angleDiff y ∧ x.angleDiff y ≤ x.angleDiff v₂ ∧
      ∃ u₁ u₂ : Circle,
        U ∩ prevSegment (divisionUnion Δ) v₁ = {u₁} ∧
        U ∩ nextSegment (divisionUnion Δ) v₂ = {u₂} ∧
        ∃ δ_star ∈ dualDivision (univ : Set Circle) U Δ,
          u₁ ∈ δ_star ∧ u₂ ∈ δ_star ∧
          IsActiveFor y x δ_star ∧
          (∀ u ∈ δ_star, y.angleDiff u₂ ≤ y.angleDiff u ∧ y.angleDiff u ≤ y.angleDiff u₁) := by
  have hU_sub : U ⊆ (univ : Set Circle) \ divisionUnion Δ := isDualPointSet_subset_diff hU
  have hδ_fin : δ.Finite := hV_fin.subset (subset_sUnion_of_mem hδ)
  have hδ_ne : δ.Nonempty := hΔ.2.1 δ hδ
  obtain ⟨v₁, hv₁δ, hmin₁⟩ := exists_min_on_finite hδ_fin hδ_ne (Circle.angleDiff x)
  obtain ⟨v₂, hv₂δ, hmax₂⟩ := exists_max_on_finite hδ_fin hδ_ne (Circle.angleDiff x)
  rcases hact with ⟨hxδ, ⟨w₁, hw₁δ, hw₁le⟩, ⟨w₂, hw₂δ, hw₂ge⟩⟩
  have hv₁_le_y : x.angleDiff v₁ ≤ x.angleDiff y := (hmin₁ w₁ hw₁δ).trans hw₁le
  have hy_le_v₂ : x.angleDiff y ≤ x.angleDiff v₂ := hw₂ge.trans (hmax₂ w₂ hw₂δ)
  have hv₁V : v₁ ∈ divisionUnion Δ := ⟨δ, hδ, hv₁δ⟩
  have hv₂V : v₂ ∈ divisionUnion Δ := ⟨δ, hδ, hv₂δ⟩
  have hv₁x : x ≠ v₁ := fun h => hxδ (h ▸ hv₁δ)
  have hv₂x : x ≠ v₂ := fun h => hxδ (h ▸ hv₂δ)
  obtain ⟨u₁, hu₁_eq⟩ := exists_unique_mem_prevSegment_of_isDualPointSet hV_fin hU hv₁V
  obtain ⟨hu₁U, hu₁v₁, hxu₁_lt_v₁, hno_V_1, hno_U_1⟩ :=
    prevSegment_angleDiff_bounds hU hx hv₁V hv₁x hu₁_eq
  obtain ⟨u₂, hu₂_eq⟩ := exists_unique_mem_nextSegment_of_isDualPointSet hV_fin hU hv₂V
  have hxv₂_lt_u₂_all :
      u₂ ∈ U ∧ u₂ ≠ v₂ ∧
      (x = u₂ ∨ x.angleDiff v₂ < x.angleDiff u₂) ∧
      (∀ w ∈ divisionUnion Δ, (x = u₂ ∨ x.angleDiff w ≤ x.angleDiff u₂) → x.angleDiff w ≤ x.angleDiff v₂) ∧
      (∀ u ∈ U, (x ≠ u₂ → x.angleDiff u < x.angleDiff u₂) → x.angleDiff u < x.angleDiff v₂) := by
    by_cases hxV : x ∈ divisionUnion Δ
    · obtain ⟨hu₂U, hu₂v₂, hvw₂, hu'w₂⟩ := nextSegment_dual_properties hU hv₂V hu₂_eq
      have hxu₂_ne : x ≠ u₂ := fun h => (hU_sub hu₂U).2 (h ▸ hxV)
      have hxv₂_pos := Circle.angleDiff_pos hv₂x
      have hxv₂_lt_2pi := Circle.angleDiff_lt_two_pi x v₂
      have hsum_xv₂ := Circle.angleDiff_add_angleDiff hv₂x
      have hv₂u₂_pos := Circle.angleDiff_pos hu₂v₂.symm
      have hxu₂_pos := Circle.angleDiff_pos hxu₂_ne
      have hxu₂_lt_2pi := Circle.angleDiff_lt_two_pi x u₂
      have hlt_x := hvw₂ x ⟨hxV, hv₂x⟩
      have hlt_u₂ : x.angleDiff v₂ < x.angleDiff u₂ := by
        rcases angleDiff_cases x v₂ u₂ with ⟨_, heq⟩ | ⟨_, heq⟩ <;> linarith
      refine ⟨hu₂U, hu₂v₂, Or.inr hlt_u₂, ?_, ?_⟩
      · intro w hw hle
        rcases eq_or_ne w v₂ with rfl | hwv₂
        · exact le_rfl
        · have hlt := hvw₂ w ⟨hw, hwv₂⟩
          rcases eq_or_ne x w with rfl | hxw_ne
          · have hx0 : x.angleDiff x = 0 := circleCoordFrom_self x
            linarith
          · have hxw_pos := Circle.angleDiff_pos hxw_ne
            have hxw_lt_2pi := Circle.angleDiff_lt_two_pi x w
            have hv₂w_pos := Circle.angleDiff_pos hwv₂.symm
            have hle' := hle.resolve_left hxu₂_ne
            rcases angleDiff_cases x v₂ w with ⟨_, heq_w⟩ | ⟨_, heq_w⟩ <;>
              rcases angleDiff_cases x v₂ u₂ with ⟨_, heq_u₂⟩ | ⟨_, heq_u₂⟩ <;>
              linarith
      · intro u huU hu_lt_u₂
        by_contra! hge
        have hlt' := hu_lt_u₂ hxu₂_ne
        have hu_ne_u₂ : u ≠ u₂ := fun h => by subst h; linarith
        obtain ⟨w, _, hlt1, hlt2⟩ := hu'w₂ u ⟨huU, hu_ne_u₂⟩
        have hlt := hlt1.trans hlt2
        have hxu_lt_2pi := Circle.angleDiff_lt_two_pi x u
        have hv₂u_ne : v₂ ≠ u := fun h => (hU_sub huU).2 (h ▸ hv₂V)
        have hv₂u_pos := Circle.angleDiff_pos hv₂u_ne
        rcases angleDiff_cases x v₂ u with ⟨_, heq_u⟩ | ⟨_, heq_u⟩ <;>
          rcases angleDiff_cases x v₂ u₂ with ⟨_, heq_u₂⟩ | ⟨_, heq_u₂⟩ <;>
          linarith
    · exact nextSegment_angleDiff_bounds hU hx hv₂V hv₂x hxV hu₂_eq
  obtain ⟨hu₂U, hu₂v₂, hxv₂_lt_u₂, hno_V_2, hno_U_2⟩ := hxv₂_lt_u₂_all
  have hxy_pos := Circle.angleDiff_pos hxy
  have hxy_lt_2pi := Circle.angleDiff_lt_two_pi x y
  have hsum_xy := Circle.angleDiff_add_angleDiff hxy
  have hxv₁_pos := Circle.angleDiff_pos hv₁x
  have hxv₂_pos := Circle.angleDiff_pos hv₂x
  have hxv₁_lt_2pi := Circle.angleDiff_lt_two_pi x v₁
  have hxv₂_lt_2pi := Circle.angleDiff_lt_two_pi x v₂
  have hu₁u₂_rel : dualEquivRel (univ : Set Circle) Δ u₁ u₂ := by
    rcases eq_or_ne u₁ u₂ with rfl | hu₁u₂_ne
    · exact dualEquivRel_refl _ _ u₁
    rintro ⟨δ', hδ', z₁, hz₁, z₂, hz₂, hcross⟩
    have hz₁V : z₁ ∈ divisionUnion Δ := ⟨δ', hδ', hz₁⟩
    have hz₂V : z₂ ∈ divisionUnion Δ := ⟨δ', hδ', hz₂⟩
    have hcross' := hcross.comm isOArc_univ_circle
    rw [crossesOn_univ_iff_circleCoordFrom x] at hcross'
    rcases hcross' with ⟨_, hz₁z₂_ne, hu₁z₁, hu₁z₂, hu₂z₁, hu₂z₂, hiff⟩
    simp only [onOpenArc, circleCoordFrom] at hiff
    have hiff' :
        (x.angleDiff v₁ ≤ x.angleDiff z₁ ∧ x.angleDiff z₁ ≤ x.angleDiff v₂) ↔
        ¬ (x.angleDiff v₁ ≤ x.angleDiff z₂ ∧ x.angleDiff z₂ ≤ x.angleDiff v₂) := by
      rcases hxv₂_lt_u₂ with rfl | hlt_u₂
      · have hx0 : x.angleDiff x = 0 := circleCoordFrom_self x
        have hxu₁_pos : 0 < x.angleDiff u₁ := Circle.angleDiff_pos hu₁u₂_ne.symm
        have hmin_eq : min (x.angleDiff u₁) (x.angleDiff x) = 0 := by
          rw [hx0, min_eq_right hxu₁_pos.le]
        have hmax_eq : max (x.angleDiff u₁) (x.angleDiff x) = x.angleDiff u₁ := by
          rw [hx0, max_eq_left hxu₁_pos.le]
        rw [hmin_eq, hmax_eq] at hiff
        have hz₁_pos : 0 < x.angleDiff z₁ := Circle.angleDiff_pos hu₂z₁
        have hz₂_pos : 0 < x.angleDiff z₂ := Circle.angleDiff_pos hu₂z₂
        have hz₁_ne_u₁ : x.angleDiff z₁ ≠ x.angleDiff u₁ :=
          (circleCoordFrom x).injective.ne hu₁z₁.symm
        have hz₂_ne_u₁ : x.angleDiff z₂ ≠ x.angleDiff u₁ :=
          (circleCoordFrom x).injective.ne hu₁z₂.symm
        have h1_z₁ := hno_V_1 z₁ hz₁V
        have h2_z₁ := hno_V_2 z₁ hz₁V (Or.inl rfl)
        have h1_z₂ := hno_V_1 z₂ hz₂V
        have h2_z₂ := hno_V_2 z₂ hz₂V (Or.inl rfl)
        have hz₁_iff : (0 < x.angleDiff z₁ ∧ x.angleDiff z₁ < x.angleDiff u₁) ↔
            ¬ (x.angleDiff v₁ ≤ x.angleDiff z₁ ∧ x.angleDiff z₁ ≤ x.angleDiff v₂) := by
          constructor
          · rintro ⟨_, hlt⟩ ⟨hge, _⟩; linarith
          · intro hnot
            refine ⟨hz₁_pos, lt_of_le_of_ne ?_ hz₁_ne_u₁⟩
            by_contra! hgt
            exact hnot ⟨h1_z₁ hgt.le, h2_z₁⟩
        have hz₂_iff : (0 < x.angleDiff z₂ ∧ x.angleDiff z₂ < x.angleDiff u₁) ↔
            ¬ (x.angleDiff v₁ ≤ x.angleDiff z₂ ∧ x.angleDiff z₂ ≤ x.angleDiff v₂) := by
          constructor
          · rintro ⟨_, hlt⟩ ⟨hge, _⟩; linarith
          · intro hnot
            refine ⟨hz₂_pos, lt_of_le_of_ne ?_ hz₂_ne_u₁⟩
            by_contra! hgt
            exact hnot ⟨h1_z₂ hgt.le, h2_z₂⟩
        rw [hz₁_iff, hz₂_iff] at hiff
        exact ⟨fun h1 h2 => hiff.mpr (not_not.mpr h2) h1,
               fun hnot => by_contra fun hnotA => hiff.mp hnotA hnot⟩
      · have hlt_u₁_u₂ : x.angleDiff u₁ < x.angleDiff u₂ := by linarith
        have hmin_eq : min (x.angleDiff u₁) (x.angleDiff u₂) = x.angleDiff u₁ :=
          min_eq_left hlt_u₁_u₂.le
        have hmax_eq : max (x.angleDiff u₁) (x.angleDiff u₂) = x.angleDiff u₂ :=
          max_eq_right hlt_u₁_u₂.le
        rw [hmin_eq, hmax_eq] at hiff
        have h1_z₁ := hno_V_1 z₁ hz₁V
        have h2_z₁ := hno_V_2 z₁ hz₁V
        have h1_z₂ := hno_V_1 z₂ hz₂V
        have h2_z₂ := hno_V_2 z₂ hz₂V
        have hz₁_iff : (x.angleDiff u₁ < x.angleDiff z₁ ∧ x.angleDiff z₁ < x.angleDiff u₂) ↔
            (x.angleDiff v₁ ≤ x.angleDiff z₁ ∧ x.angleDiff z₁ ≤ x.angleDiff v₂) := by
          refine ⟨fun ⟨h1, h2⟩ => ⟨h1_z₁ h1.le, h2_z₁ (Or.inr h2.le)⟩, fun ⟨h1, h2⟩ => ⟨?_, ?_⟩⟩ <;> linarith
        have hz₂_iff : (x.angleDiff u₁ < x.angleDiff z₂ ∧ x.angleDiff z₂ < x.angleDiff u₂) ↔
            (x.angleDiff v₁ ≤ x.angleDiff z₂ ∧ x.angleDiff z₂ ≤ x.angleDiff v₂) := by
          refine ⟨fun ⟨h1, h2⟩ => ⟨h1_z₂ h1.le, h2_z₂ (Or.inr h2.le)⟩, fun ⟨h1, h2⟩ => ⟨?_, ?_⟩⟩ <;> linarith
        rwa [hz₁_iff, hz₂_iff] at hiff
    have hδ_ne_δ' : δ ≠ δ' := by
      rintro rfl
      exact hiff'.mp ⟨hmin₁ z₁ hz₁, hmax₂ z₁ hz₁⟩ ⟨hmin₁ z₂ hz₂, hmax₂ z₂ hz₂⟩
    have hdisj : Disjoint δ δ' := hΔ.2.2 hδ hδ' hδ_ne_δ'
    have hz₁_ne_v₁ : z₁ ≠ v₁ := (hdisj.ne_of_mem hv₁δ hz₁).symm
    have hz₁_ne_v₂ : z₁ ≠ v₂ := (hdisj.ne_of_mem hv₂δ hz₁).symm
    have hz₂_ne_v₁ : z₂ ≠ v₁ := (hdisj.ne_of_mem hv₁δ hz₂).symm
    have hz₂_ne_v₂ : z₂ ≠ v₂ := (hdisj.ne_of_mem hv₂δ hz₂).symm
    have hz₁_ne_v₁_ang : x.angleDiff z₁ ≠ x.angleDiff v₁ :=
      (circleCoordFrom x).injective.ne hz₁_ne_v₁
    have hz₁_ne_v₂_ang : x.angleDiff z₁ ≠ x.angleDiff v₂ :=
      (circleCoordFrom x).injective.ne hz₁_ne_v₂
    have hz₂_ne_v₁_ang : x.angleDiff z₂ ≠ x.angleDiff v₁ :=
      (circleCoordFrom x).injective.ne hz₂_ne_v₁
    have hz₂_ne_v₂_ang : x.angleDiff z₂ ≠ x.angleDiff v₂ :=
      (circleCoordFrom x).injective.ne hz₂_ne_v₂
    have hv₁_ne_v₂ : v₁ ≠ v₂ := by
      intro h
      subst h
      by_cases hb₁ : x.angleDiff v₁ ≤ x.angleDiff z₁ ∧ x.angleDiff z₁ ≤ x.angleDiff v₁
      · exact hz₁_ne_v₁_ang (le_antisymm hb₁.2 hb₁.1)
      · have hb₂ : x.angleDiff v₁ ≤ x.angleDiff z₂ ∧ x.angleDiff z₂ ≤ x.angleDiff v₁ :=
          not_not.mp (hiff'.not.mp hb₁)
        exact hz₂_ne_v₁_ang (le_antisymm hb₂.2 hb₂.1)
    have hv_cross : CrossesOn (univ : Set Circle) v₁ v₂ z₁ z₂ := by
      rw [crossesOn_univ_iff_circleCoordFrom x]
      refine ⟨hv₁_ne_v₂, hz₁z₂_ne, hz₁_ne_v₁.symm, hz₂_ne_v₁.symm,
        hz₁_ne_v₂.symm, hz₂_ne_v₂.symm, ?_⟩
      simp only [onOpenArc, circleCoordFrom]
      have hle_v : x.angleDiff v₁ ≤ x.angleDiff v₂ := hv₁_le_y.trans hy_le_v₂
      rw [min_eq_left hle_v, max_eq_right hle_v]
      have hz₁_open : (x.angleDiff v₁ < x.angleDiff z₁ ∧ x.angleDiff z₁ < x.angleDiff v₂) ↔
          (x.angleDiff v₁ ≤ x.angleDiff z₁ ∧ x.angleDiff z₁ ≤ x.angleDiff v₂) :=
        ⟨fun ⟨h1, h2⟩ => ⟨h1.le, h2.le⟩,
         fun ⟨h1, h2⟩ => ⟨lt_of_le_of_ne h1 hz₁_ne_v₁_ang.symm, lt_of_le_of_ne h2 hz₁_ne_v₂_ang⟩⟩
      have hz₂_open : (x.angleDiff v₁ < x.angleDiff z₂ ∧ x.angleDiff z₂ < x.angleDiff v₂) ↔
          (x.angleDiff v₁ ≤ x.angleDiff z₂ ∧ x.angleDiff z₂ ≤ x.angleDiff v₂) :=
        ⟨fun ⟨h1, h2⟩ => ⟨h1.le, h2.le⟩,
         fun ⟨h1, h2⟩ => ⟨lt_of_le_of_ne h1 hz₂_ne_v₁_ang.symm, lt_of_le_of_ne h2 hz₂_ne_v₂_ang⟩⟩
      rwa [hz₁_open, hz₂_open]
    exact hCF ⟨δ, hδ, δ', hδ', hδ_ne_δ', v₁, hv₁δ, v₂, hv₂δ, z₁, hz₁, z₂, hz₂, hv_cross⟩
  let δ_star := {u' ∈ U | dualEquivRel (univ : Set Circle) Δ u₁ u'}
  have hδ_star_mem : δ_star ∈ dualDivision (univ : Set Circle) U Δ := ⟨u₁, hu₁U, rfl⟩
  have hu₁_in : u₁ ∈ δ_star := ⟨hu₁U, dualEquivRel_refl _ _ u₁⟩
  have hu₂_in : u₂ ∈ δ_star := ⟨hu₂U, hu₁u₂_rel⟩
  have hδ_star_outside : ∀ u ∈ δ_star,
      x.angleDiff u ≤ x.angleDiff u₁ ∨ (x ≠ u₂ ∧ x.angleDiff u₂ ≤ x.angleDiff u) := by
    intro u ⟨huU, hrel⟩
    by_contra! hbetween
    rcases hbetween with ⟨hu₁_lt_u, hu_lt_u₂⟩
    have hu_gt_v₁ : x.angleDiff v₁ < x.angleDiff u := hno_U_1 u huU hu₁_lt_u
    have hu_lt_v₂ : x.angleDiff u < x.angleDiff v₂ := hno_U_2 u huU hu_lt_u₂
    have hv₁v₂_ne : v₁ ≠ v₂ := fun h => by subst h; linarith
    have hu₁u_ne : u₁ ≠ u := fun h => by subst h; linarith
    have hv₁u₁_ne : v₁ ≠ u₁ := hu₁v₁.symm
    have hv₁u_ne : v₁ ≠ u := fun h => (hU_sub huU).2 (h ▸ hv₁V)
    have hv₂u₁_ne : v₂ ≠ u₁ := fun h => (hU_sub hu₁U).2 (h ▸ hv₂V)
    have hv₂u_ne : v₂ ≠ u := fun h => (hU_sub huU).2 (h ▸ hv₂V)
    have hcross : CrossesOn (univ : Set Circle) v₁ v₂ u₁ u := by
      rw [crossesOn_univ_iff_circleCoordFrom x]
      refine ⟨hv₁v₂_ne, hu₁u_ne, hv₁u₁_ne, hv₁u_ne, hv₂u₁_ne, hv₂u_ne, ?_⟩
      simp only [onOpenArc, circleCoordFrom]
      have hle_v : x.angleDiff v₁ ≤ x.angleDiff v₂ := hv₁_le_y.trans hy_le_v₂
      rw [min_eq_left hle_v, max_eq_right hle_v]
      exact ⟨fun ⟨h1, _⟩ => (lt_irrefl _ (hxu₁_lt_v₁.trans h1)).elim,
             fun hnot => (hnot ⟨hu_gt_v₁, hu_lt_v₂⟩).elim⟩
    exact hrel ⟨δ, hδ, v₁, hv₁δ, v₂, hv₂δ, hcross⟩
  have hy_not_in : y ∉ δ_star := by
    intro hy_in
    rcases hy with hyV | hyU
    · exact (hU_sub hy_in.1).2 hyV
    · have hyv₁_ne : y ≠ v₁ := fun h => (hU_sub hyU).2 (h ▸ hv₁V)
      have hyv₂_ne : y ≠ v₂ := fun h => (hU_sub hyU).2 (h ▸ hv₂V)
      have hv₁_lt_y : x.angleDiff v₁ < x.angleDiff y :=
        lt_of_le_of_ne hv₁_le_y ((circleCoordFrom x).injective.ne hyv₁_ne.symm)
      have hy_lt_v₂ : x.angleDiff y < x.angleDiff v₂ :=
        lt_of_le_of_ne hy_le_v₂ ((circleCoordFrom x).injective.ne hyv₂_ne)
      rcases hδ_star_outside y hy_in with hle1 | ⟨hxu₂, hge2⟩
      · linarith
      · rcases hxv₂_lt_u₂ with rfl | hlt_u₂
        · exact hxu₂ rfl
        · linarith
  have hx0 : x.angleDiff x = 0 := circleCoordFrom_self x
  have hxu₁_nonneg := Circle.angleDiff_nonneg x u₁
  have hxu₁_lt_2pi := Circle.angleDiff_lt_two_pi x u₁
  have hxu₂_nonneg := Circle.angleDiff_nonneg x u₂
  have hxu₂_lt_2pi := Circle.angleDiff_lt_two_pi x u₂
  have hyu₁_val : y.angleDiff u₁ = x.angleDiff u₁ - x.angleDiff y + 2 * Real.pi := by
    rcases angleDiff_cases x y u₁ with ⟨_, heq⟩ | ⟨_, heq⟩ <;> linarith
  have hyu₂_val : (x = u₂ ∧ y.angleDiff u₂ = 2 * Real.pi - x.angleDiff y) ∨
      (x ≠ u₂ ∧ y.angleDiff u₂ = x.angleDiff u₂ - x.angleDiff y) := by
    rcases hxv₂_lt_u₂ with rfl | hlt_u₂
    · left
      refine ⟨rfl, ?_⟩
      rcases angleDiff_cases x y x with ⟨_, heq⟩ | ⟨_, heq⟩ <;> linarith
    · right
      refine ⟨fun h => by subst h; linarith, ?_⟩
      rcases angleDiff_cases x y u₂ with ⟨_, heq⟩ | ⟨_, heq⟩ <;> linarith
  have hy_bounds : ∀ u ∈ δ_star, y.angleDiff u₂ ≤ y.angleDiff u ∧ y.angleDiff u ≤ y.angleDiff u₁ := by
    intro u hu
    have hxu_nonneg := Circle.angleDiff_nonneg x u
    have hxu_lt_2pi := Circle.angleDiff_lt_two_pi x u
    rcases hδ_star_outside u hu with hle1 | ⟨hxu₂, hge2⟩
    · have hyu_val : y.angleDiff u = x.angleDiff u - x.angleDiff y + 2 * Real.pi := by
        rcases angleDiff_cases x y u with ⟨_, heq⟩ | ⟨_, heq⟩ <;> linarith
      rcases hyu₂_val with ⟨_, heq₂⟩ | ⟨_, heq₂⟩ <;> refine ⟨?_, ?_⟩ <;> linarith
    · rcases hyu₂_val with ⟨rfl, _⟩ | ⟨_, heq₂⟩
      · exact (hxu₂ rfl).elim
      · rcases hxv₂_lt_u₂ with rfl | hlt_u₂
        · exact (hxu₂ rfl).elim
        · have hyu_val : y.angleDiff u = x.angleDiff u - x.angleDiff y := by
            rcases angleDiff_cases x y u with ⟨_, heq⟩ | ⟨_, heq⟩ <;> linarith
          refine ⟨?_, ?_⟩ <;> linarith
  have hyu₂_le_yx : y.angleDiff u₂ ≤ y.angleDiff x := by
    rcases hyu₂_val with ⟨_, heq₂⟩ | ⟨_, heq₂⟩ <;> linarith
  have hyx_le_yu₁ : y.angleDiff x ≤ y.angleDiff u₁ := by
    linarith
  refine ⟨v₁, hv₁δ, v₂, hv₂δ, fun v hv => ⟨hmin₁ v hv, hmax₂ v hv⟩,
    hv₁_le_y, hy_le_v₂, u₁, u₂, hu₁_eq, hu₂_eq,
    δ_star, hδ_star_mem, hu₁_in, hu₂_in,
    ⟨hy_not_in, ⟨u₂, hu₂_in, hyu₂_le_yx⟩, ⟨u₁, hu₁_in, hyx_le_yu₁⟩⟩,
    hy_bounds⟩
private lemma active_ncard_le_dual_active_ncard {U : Set Circle} {Δ : Set (Set Circle)}
    (hΔ : IsDivision Δ) (hV_fin : (divisionUnion Δ).Finite)
    (hU : IsDualPointSet (univ : Set Circle) (divisionUnion Δ) U)
    (hCF : IsCrossFree (univ : Set Circle) Δ)
    {x y : Circle} (hx : x ∈ divisionUnion Δ ∪ U) (hy : y ∈ divisionUnion Δ ∪ U)
    (hxy : x ≠ y) :
    {δ ∈ Δ | IsActiveFor x y δ}.ncard ≤
      {δ_star ∈ dualDivision (univ : Set Circle) U Δ | IsActiveFor y x δ_star}.ncard := by
  let V := divisionUnion Δ
  let Δ_star := dualDivision (univ : Set Circle) U Δ
  have hΔ_star_div : IsDivision Δ_star := isDivision_dualDivision_univ hV_fin hU
  have hS₂_fin : {δ_star ∈ Δ_star | IsActiveFor y x δ_star}.Finite :=
    hΔ_star_div.1.subset fun _ h => h.1
  have hex : ∀ δ : Set Circle,
      ∃ δ_star : Set Circle, δ ∈ {δ ∈ Δ | IsActiveFor x y δ} →
        δ_star ∈ {δ_star ∈ Δ_star | IsActiveFor y x δ_star} ∧
        ∃ v₁ ∈ δ, ∃ u₁ ∈ δ_star,
          U ∩ prevSegment V v₁ = {u₁} ∧
          ∀ u ∈ δ_star, y.angleDiff u ≤ y.angleDiff u₁ := by
    intro δ
    by_cases h : δ ∈ {δ ∈ Δ | IsActiveFor x y δ}
    · obtain ⟨v₁, hv₁δ, _, _, _, _, _, u₁, _, hu₁_eq, _, δ_star, hδ_star, hu₁_in, _, hact_star, hy_b⟩ :=
        dual_active_of_primal_active hΔ hV_fin hU hCF hx hy hxy h.1 h.2
      exact ⟨δ_star, fun _ => ⟨⟨hδ_star, hact_star⟩, v₁, hv₁δ, u₁, hu₁_in, hu₁_eq, fun u hu => (hy_b u hu).2⟩⟩
    · exact ⟨∅, fun h' => (h h').elim⟩
  choose f hf using hex
  refine ncard_le_ncard_of_injOn f
    (fun δ hδ => (hf δ hδ).1) (fun δ₁ hδ₁ δ₂ hδ₂ heq => ?_) hS₂_fin
  obtain ⟨_, v₁, hv₁, u₁, hu₁, hu₁_eq, hmax₁⟩ := hf δ₁ hδ₁
  obtain ⟨_, v₁', hv₁', u₁', hu₁', hu₁'_eq, hmax₁'⟩ := hf δ₂ hδ₂
  rw [heq] at hu₁ hmax₁
  have hu_eq : u₁ = u₁' :=
    (circleCoordFrom y).injective (le_antisymm (hmax₁' u₁ hu₁) (hmax₁ u₁' hu₁'))
  rw [hu_eq] at hu₁_eq
  have hv₁V : v₁ ∈ V := ⟨δ₁, hδ₁.1, hv₁⟩
  have hv₁'V : v₁' ∈ V := ⟨δ₂, hδ₂.1, hv₁'⟩
  have hu₁'_in₁ : u₁' ∈ prevSegment V v₁ := by
    have : u₁' ∈ U ∩ prevSegment V v₁ := by rw [hu₁_eq]; exact mem_singleton u₁'
    exact this.2
  have hu₁'_in₂ : u₁' ∈ prevSegment V v₁' := by
    have : u₁' ∈ U ∩ prevSegment V v₁' := by rw [hu₁'_eq]; exact mem_singleton u₁'
    exact this.2
  have hu₁'_compl : u₁' ∈ Vᶜ := prevSegment_subset_compl hu₁'_in₁
  obtain ⟨_, _, huniq⟩ := exists_unique_prevSegment_of_mem_compl hV_fin ⟨v₁, hv₁V⟩ hu₁'_compl
  have hv_eq : v₁ = v₁' := (huniq v₁ ⟨hv₁V, hu₁'_in₁⟩).trans (huniq v₁' ⟨hv₁'V, hu₁'_in₂⟩).symm
  rw [hv_eq] at hv₁
  by_contra hne
  exact (hΔ.2.2 hδ₁.1 hδ₂.1 hne).ne_of_mem hv₁ hv₁' rfl
theorem theorem_2_4_univ (U : Set Circle) (Δ : Set (Set Circle)) (x y : Circle)
    (hΔ : IsDivision Δ) (hV_fin : (divisionUnion Δ).Finite)
    (hU : IsDualPointSet (univ : Set Circle) (divisionUnion Δ) U)
    (hCF : IsCrossFree (univ : Set Circle) Δ)
    (hx : x ∈ divisionUnion Δ ∪ U) (hy : y ∈ divisionUnion Δ ∪ U) :
    ((x ∈ divisionUnion Δ ∧ y ∈ divisionUnion Δ →
        (divisionCount (univ : Set Circle) Δ x y : ℤ) -
          (divisionCount (univ : Set Circle) (dualDivision (univ : Set Circle) U Δ) x y : ℤ) = 1) ∧
     (x ∈ U ∧ y ∈ U →
        (divisionCount (univ : Set Circle) Δ x y : ℤ) -
          (divisionCount (univ : Set Circle) (dualDivision (univ : Set Circle) U Δ) x y : ℤ) = -1) ∧
     (¬ (x ∈ divisionUnion Δ ∧ y ∈ divisionUnion Δ) → ¬ (x ∈ U ∧ y ∈ U) →
        (divisionCount (univ : Set Circle) Δ x y : ℤ) -
          (divisionCount (univ : Set Circle) (dualDivision (univ : Set Circle) U Δ) x y : ℤ) = 0)) := by
  rcases eq_or_ne x y with rfl | hxy
  · exact theorem_2_4_self (univ : Set Circle) U Δ x hV_fin (subset_univ _) isOArc_univ_circle hΔ hU hx
  let V := divisionUnion Δ
  let Δ_star := dualDivision (univ : Set Circle) U Δ
  have hU_sub : U ⊆ (univ : Set Circle) \ V := isDualPointSet_subset_diff hU
  have hΔ_star_div : IsDivision Δ_star := isDivision_dualDivision_univ hV_fin hU
  have hΔ_star_union : divisionUnion Δ_star = U := divisionUnion_dualDivision _ U Δ
  have hU_fin : U.Finite := finite_of_isDualPointSet_univ hV_fin hU
  have hU_symm : IsDualPointSet (univ : Set Circle) U V := isDualPointSet_univ_symm hV_fin hU
  have hU_symm' : IsDualPointSet (univ : Set Circle) (divisionUnion Δ_star) V := by
    rwa [hΔ_star_union]
  have hCF_star : IsCrossFree (univ : Set Circle) Δ_star :=
    theorem_2_1_proof (univ : Set Circle) U Δ isOArc_univ_circle hΔ (subset_univ _) hU
  have hdd : dualDivision (univ : Set Circle) V Δ_star = Δ :=
    theorem_2_2_univ U Δ hΔ hV_fin hU hCF
  have hle₁ := active_ncard_le_dual_active_ncard hΔ hV_fin hU hCF hx hy hxy
  have hx' : x ∈ divisionUnion Δ_star ∪ V := by
    rw [hΔ_star_union, union_comm]
    exact hx
  have hy' : y ∈ divisionUnion Δ_star ∪ V := by
    rw [hΔ_star_union, union_comm]
    exact hy
  have hle₂ : {δ_star ∈ Δ_star | IsActiveFor y x δ_star}.ncard ≤
      {δ ∈ Δ | IsActiveFor x y δ}.ncard := by
    have h := active_ncard_le_dual_active_ncard hΔ_star_div (hΔ_star_union ▸ hU_fin)
      hU_symm' hCF_star hy' hx' hxy.symm
    rwa [hdd] at h
  have hact_eq : {δ ∈ Δ | IsActiveFor x y δ}.ncard =
      {δ_star ∈ Δ_star | IsActiveFor y x δ_star}.ncard := le_antisymm hle₁ hle₂
  have hcount_symm : divisionCount (univ : Set Circle) Δ_star x y =
      divisionCount (univ : Set Circle) Δ_star y x := by
    unfold divisionCount
    congr 1
    ext δ_star
    simp only [mem_ofPred_eq, pair_comm x y]
    refine and_congr_right fun _ => or_congr_right ?_
    exact exists_congr fun u => and_congr_right fun _ =>
      exists_congr fun v => and_congr_right fun _ =>
      ⟨CrossesOn.symm_right, CrossesOn.symm_right⟩
  have h1 := divisionCount_eq_active_add_mem hΔ hxy
  have h2 := divisionCount_eq_active_add_mem hΔ_star_div hxy.symm
  rw [hΔ_star_union, ← hcount_symm] at h2
  have hmain : (divisionCount (univ : Set Circle) Δ x y : ℤ) - ((divisionUnion Δ ∩ {x}).ncard : ℤ) =
      (divisionCount (univ : Set Circle) (dualDivision (univ : Set Circle) U Δ) x y : ℤ) -
        ((U ∩ {y}).ncard : ℤ) := by
    rw [h1, h2, hact_eq]
  have hxV_card : ∀ (h : x ∈ divisionUnion Δ), (divisionUnion Δ ∩ {x}).ncard = 1 := fun h => by
    have heq : divisionUnion Δ ∩ {x} = {x} := inter_eq_right.mpr (singleton_subset_iff.mpr h)
    rw [heq, ncard_singleton]
  have hxV_not_card : ∀ (h : x ∉ divisionUnion Δ), (divisionUnion Δ ∩ {x}).ncard = 0 := fun h => by
    have heq : divisionUnion Δ ∩ {x} = ∅ := by
      ext z; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
      rintro hz rfl; exact h hz
    rw [heq, ncard_empty]
  have hyU_card : ∀ (h : y ∈ U), (U ∩ {y}).ncard = 1 := fun h => by
    have heq : U ∩ {y} = {y} := inter_eq_right.mpr (singleton_subset_iff.mpr h)
    rw [heq, ncard_singleton]
  have hyU_not_card : ∀ (h : y ∉ U), (U ∩ {y}).ncard = 0 := fun h => by
    have heq : U ∩ {y} = ∅ := by
      ext z; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
      rintro hz rfl; exact h hz
    rw [heq, ncard_empty]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hxV, hyV⟩
    have hyU : y ∉ U := fun h => (hU_sub h).2 hyV
    rw [hxV_card hxV, hyU_not_card hyU] at hmain
    omega
  · rintro ⟨hxU, hyU⟩
    have hxV : x ∉ divisionUnion Δ := (hU_sub hxU).2
    rw [hxV_not_card hxV, hyU_card hyU] at hmain
    omega
  · intro hnotV hnotU
    rcases hx with hxV | hxU <;> rcases hy with hyV | hyU
    · exact (hnotV ⟨hxV, hyV⟩).elim
    · rw [hxV_card hxV, hyU_card hyU] at hmain
      omega
    · have hxV' : x ∉ divisionUnion Δ := (hU_sub hxU).2
      have hyU' : y ∉ U := fun h => (hU_sub h).2 hyV
      rw [hxV_not_card hxV', hyU_not_card hyU'] at hmain
      omega
    · exact (hnotU ⟨hxU, hyU⟩).elim
theorem theorem_2_4_proof : Statement24 := by
  intro S _ C U Δ x y hC hΔ hV_fin hV_sub hU hCF hx hy
  obtain ⟨φ⟩ := hC
  have hinj := injective_oArcMap φ
  have hrange := range_oArcMap φ
  let U₀ := oArcMap φ ⁻¹' U
  let Δ₀ := (preimage (oArcMap φ)) '' Δ
  have hU_sub : U ⊆ C \ divisionUnion Δ := isDualPointSet_subset_diff hU
  have hU_eq : oArcMap φ '' U₀ = U :=
    image_preimage_eq_of_subset (hU_sub.trans (sdiff_subset.trans hrange.symm.subset))
  have hΔ_eq : (image (oArcMap φ)) '' Δ₀ = Δ := by
    ext δ
    simp only [Δ₀, mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨δ', hδ', rfl⟩
      have hsub : δ' ⊆ range (oArcMap φ) := by
        rw [hrange]
        exact (subset_sUnion_of_mem hδ').trans hV_sub
      rwa [image_preimage_eq_of_subset hsub]
    · intro hδ
      have hsub : δ ⊆ range (oArcMap φ) := by
        rw [hrange]
        exact (subset_sUnion_of_mem hδ).trans hV_sub
      exact ⟨δ, hδ, image_preimage_eq_of_subset hsub⟩
  have hΔ₀ : IsDivision Δ₀ := by
    rw [← isDivision_oArcMap_iff φ, hΔ_eq]
    exact hΔ
  have hV₀_fin : (divisionUnion Δ₀).Finite := by
    refine Finite.of_finite_image ?_ hinj.injOn
    rw [← divisionUnion_oArcMap φ, hΔ_eq]
    exact hV_fin
  have hU₀ : IsDualPointSet (univ : Set Circle) (divisionUnion Δ₀) U₀ := by
    rw [← isDualPointSet_oArcMap_iff φ, ← divisionUnion_oArcMap φ, hΔ_eq, hU_eq]
    exact hU
  have hCF₀ : IsCrossFree (univ : Set Circle) Δ₀ := by
    rw [← isCrossFree_oArcMap_iff φ, hΔ_eq]
    exact hCF
  have hW_sub : divisionUnion Δ ∪ U ⊆ C := union_subset hV_sub (hU_sub.trans sdiff_subset)
  let x₀ := φ.symm ⟨x, hW_sub hx⟩
  let y₀ := φ.symm ⟨y, hW_sub hy⟩
  have hx₀_eq : oArcMap φ x₀ = x := by simp [oArcMap, x₀]
  have hy₀_eq : oArcMap φ y₀ = y := by simp [oArcMap, y₀]
  have hx₀_V : x₀ ∈ divisionUnion Δ₀ ↔ x ∈ divisionUnion Δ := by
    rw [← hinj.mem_set_image, ← divisionUnion_oArcMap φ, hΔ_eq, hx₀_eq]
  have hy₀_V : y₀ ∈ divisionUnion Δ₀ ↔ y ∈ divisionUnion Δ := by
    rw [← hinj.mem_set_image, ← divisionUnion_oArcMap φ, hΔ_eq, hy₀_eq]
  have hx₀_U : x₀ ∈ U₀ ↔ x ∈ U := by
    change oArcMap φ x₀ ∈ U ↔ x ∈ U
    rw [hx₀_eq]
  have hy₀_U : y₀ ∈ U₀ ↔ y ∈ U := by
    change oArcMap φ y₀ ∈ U ↔ y ∈ U
    rw [hy₀_eq]
  have hx₀ : x₀ ∈ divisionUnion Δ₀ ∪ U₀ := by
    rw [mem_union, hx₀_V, hx₀_U]
    exact hx
  have hy₀ : y₀ ∈ divisionUnion Δ₀ ∪ U₀ := by
    rw [mem_union, hy₀_V, hy₀_U]
    exact hy
  have hcount₁ : divisionCount C Δ x y = divisionCount (univ : Set Circle) Δ₀ x₀ y₀ := by
    rw [← hΔ_eq, ← hx₀_eq, ← hy₀_eq, divisionCount_oArcMap]
  have hcount₂ : divisionCount C (dualDivision C U Δ) x y =
      divisionCount (univ : Set Circle) (dualDivision (univ : Set Circle) U₀ Δ₀) x₀ y₀ := by
    rw [← hU_eq, ← hΔ_eq, dualDivision_oArcMap, ← hx₀_eq, ← hy₀_eq, divisionCount_oArcMap]
  rw [hcount₁, hcount₂, ← hx₀_V, ← hy₀_V, ← hx₀_U, ← hy₀_U]
  exact theorem_2_4_univ U₀ Δ₀ x₀ y₀ hΔ₀ hV₀_fin hU₀ hCF₀ hx₀ hy₀
end GraphMinor.GM06
end
section
namespace GraphMinor.GM06
open Set Function Topology Metric GraphMinor.Surface unitInterval

instance locallyPathConnectedSpace_closedUnitDisc :
    LocallyPathConnectedSpace ClosedUnitDisc :=
  (convex_closedBall (0 : EuclideanPlane) 1).locallyPathConnectedSpace
theorem locallyPathConnectedSpace_of_isClosedDiscSpace {S : Type} [TopologicalSpace S]
    (hDisc : IsClosedDiscSpace S) : LocallyPathConnectedSpace S := by
  obtain ⟨e⟩ := hDisc
  exact e.isQuotientMap.locallyPathConnectedSpace
theorem t2Space_of_isClosedDiscSpace {S : Type} [TopologicalSpace S]
    (hDisc : IsClosedDiscSpace S) : T2Space S := by
  obtain ⟨e⟩ := hDisc
  exact e.symm.isEmbedding.t2Space
theorem isOpen_region {S : Type} [TopologicalSpace S]
    (hDisc : IsClosedDiscSpace S) (G : Drawing S) {r : Set S} (hr : r ∈ G.R) :
    IsOpen r := by
  have : LocallyPathConnectedSpace S := locallyPathConnectedSpace_of_isClosedDiscSpace hDisc
  rcases hr with ⟨x, _, rfl⟩
  exact (isOpen_univ.sdiff G.isClosed_U).connectedComponentIn
theorem isPathConnected_region {S : Type} [TopologicalSpace S]
    (hDisc : IsClosedDiscSpace S) (G : Drawing S) {r : Set S} (hr : r ∈ G.R) :
    IsPathConnected r := by
  have : LocallyPathConnectedSpace S := locallyPathConnectedSpace_of_isClosedDiscSpace hDisc
  have hopen : IsOpen r := isOpen_region hDisc G hr
  rcases hr with ⟨x, hx, rfl⟩
  exact hopen.isConnected_iff_isPathConnected.mp (isConnected_connectedComponentIn_iff.mpr hx)
theorem region_subset_of_isPreconnected {S : Type} [TopologicalSpace S]
    (G : Drawing S) {r A : Set S} (hr : r ∈ G.R) (hA : IsPreconnected A)
    (hdisj : Disjoint A G.U) (hinter : (A ∩ r).Nonempty) :
    A ⊆ r := by
  rcases hr with ⟨x, _, rfl⟩
  rcases hinter with ⟨z, hzA, hzr⟩
  rw [connectedComponentIn_eq hzr]
  refine hA.subset_connectedComponentIn hzA ?_
  intro w hw
  exact ⟨mem_univ w, disjoint_left.mp hdisj hw⟩
theorem closure_sdiff_bd_eq {S : Type} [TopologicalSpace S]
    (hDisc : IsClosedDiscSpace S) {r : Set S} (hr : IsOpen r) :
    closure (r \ bd S) = closure r := by
  apply Subset.antisymm (closure_mono sdiff_subset)
  obtain ⟨e⟩ := hDisc
  have hbd_img := image_bd_homeomorph e
  rw [bd_closedUnitDisc] at hbd_img
  intro p hp
  rw [_root_.mem_closure_iff] at hp ⊢
  intro V hV hpV
  obtain ⟨q, hqV, hqr⟩ := hp V hV hpV
  have hopen_sub : IsOpen (e ⁻¹' (V ∩ r)) := (hV.inter hr).preimage e.continuous
  rw [isOpen_induced_iff] at hopen_sub
  rcases hopen_sub with ⟨W, hW, hWeq⟩
  have hqW : (e.symm q).1 ∈ W := by
    have hmem : e.symm q ∈ Subtype.val ⁻¹' W := by
      rw [hWeq]
      simp [hqV, hqr]
    exact hmem
  have hcl : (e.symm q).1 ∈ closure (OpenUnitDisc : Set EuclideanPlane) := by
    rw [show closure (OpenUnitDisc : Set EuclideanPlane) = ClosedUnitDisc from
      closure_ball (0 : EuclideanPlane) one_ne_zero]
    exact (e.symm q).2
  obtain ⟨y, hyW, hyO⟩ := _root_.mem_closure_iff.mp hcl W hW hqW
  let y_disc : ClosedUnitDisc := ⟨y, Metric.ball_subset_closedBall hyO⟩
  have hy_pre : y_disc ∈ e ⁻¹' (V ∩ r) := by
    rw [← hWeq]
    exact hyW
  refine ⟨e y_disc, hy_pre.1, hy_pre.2, ?_⟩
  intro hbd
  rw [← hbd_img] at hbd
  rcases hbd with ⟨z, hz, hze⟩
  have hzy : z = y_disc := e.injective hze
  subst hzy
  have h1 : ‖y‖ < 1 := by simpa [OpenUnitDisc] using hyO
  have h2 : ‖y‖ = 1 := by simpa [UnitCircle, y_disc] using hz
  linarith
theorem exists_curve_of_half_nbhd {S : Type} [TopologicalSpace S]
    {Δ W A : Set S} (hΔ : IsClosedDisc Δ) (hW : IsOpen W)
    {p : S} (hp : p ∈ discBd Δ) (hpW : p ∈ W)
    (hsub : (W ∩ Δ) \ discBd Δ ⊆ A) :
    ∃ α : C(I, S), α 0 = p ∧ ∀ t : I, 0 < (t : ℝ) → α t ∈ A := by
  obtain ⟨φ⟩ := hΔ
  have hbd := disc_boundary Δ φ
  rw [hbd] at hp
  rcases hp with ⟨c, hc, rfl⟩
  let f : ClosedUnitDisc → S := fun x => (φ x).1
  have hf : Continuous f := continuous_subtype_val.comp φ.continuous
  have hfinj : Function.Injective f := fun x y h => φ.injective (Subtype.ext h)
  have hopen : IsOpen {x : ClosedUnitDisc | f x ∈ W} := hW.preimage hf
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen c hpW
  let ε : ℝ := min (δ / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  have hε_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hε_half : ε ≤ 1 / 2 := min_le_right _ _
  have hc_norm : ‖(c : EuclideanPlane)‖ = 1 := by simpa [UnitCircle] using hc
  have hg_mem : ∀ t : I, (1 - ε * (t : ℝ)) • (c : EuclideanPlane) ∈ ClosedUnitDisc := by
    intro t
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have h1 : 0 ≤ 1 - ε * (t : ℝ) := by nlinarith
    have h2 : 1 - ε * (t : ℝ) ≤ 1 := by nlinarith
    simp only [ClosedUnitDisc, Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg h1, hc_norm, mul_one]
    exact h2
  let g : I → ClosedUnitDisc := fun t => ⟨(1 - ε * (t : ℝ)) • (c : EuclideanPlane), hg_mem t⟩
  have hg_cont : Continuous g := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  refine ⟨⟨f ∘ g, hf.comp hg_cont⟩, ?_, ?_⟩
  · show f (g 0) = f c
    congr 1
    ext
    simp [g]
  · intro t ht
    refine hsub ⟨⟨?_, (φ (g t)).2⟩, ?_⟩
    · apply hball
      change dist ((1 - ε * (t : ℝ)) • (c : EuclideanPlane)) (c : EuclideanPlane) < δ
      have hdiff : (1 - ε * (t : ℝ)) • (c : EuclideanPlane) - (c : EuclideanPlane) =
          (- (ε * (t : ℝ))) • (c : EuclideanPlane) := by
        rw [sub_smul, one_smul, sub_sub_cancel_left, neg_smul]
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, hc_norm, mul_one]
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hnonneg : 0 ≤ ε * (t : ℝ) := mul_nonneg hε_pos.le ht0
      rw [abs_neg, abs_of_nonneg hnonneg]
      nlinarith
    · rw [hbd]
      rintro ⟨y, hy, hy_eq⟩
      have heq : y = g t := hfinj hy_eq
      have hy_norm : ‖(y : EuclideanPlane)‖ = 1 := by simpa [UnitCircle] using hy
      rw [heq] at hy_norm
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hpos : 0 ≤ 1 - ε * (t : ℝ) := by nlinarith
      have h_gt_norm : ‖(g t : EuclideanPlane)‖ = 1 - ε * (t : ℝ) := by
        simp [g, norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos, hc_norm]
      linarith [mul_pos hε_pos ht]
private theorem exists_round_closedDisc {c : EuclideanPlane} {O : Set EuclideanPlane}
    (hO : IsOpen O) (hc : c ∈ O) :
    ∃ (D D' : Set EuclideanPlane) (ρ : ℝ),
      0 < ρ ∧ D = Metric.closedBall c ρ ∧ D' = Metric.ball c ρ ∧
      IsClosedDisc D ∧ IsOpen D' ∧ c ∈ D' ∧ D' ⊆ D ∧ D ⊆ O ∧ D \ D' = discBd D := by
  obtain ⟨ρ', hρ', hball⟩ := Metric.isOpen_iff.mp hO c hc
  let ρ : ℝ := ρ' / 2
  have hρ : 0 < ρ := half_pos hρ'
  let D : Set EuclideanPlane := Metric.closedBall c ρ
  let D' : Set EuclideanPlane := Metric.ball c ρ
  have hDO : D ⊆ O := (Metric.closedBall_subset_ball (half_lt_self hρ')).trans hball
  let g : EuclideanPlane → EuclideanPlane := fun x => c + ρ • x
  have hg : Continuous g := by fun_prop
  have hgin : ∀ x : EuclideanPlane, g x ∈ D ↔ x ∈ ClosedUnitDisc := by
    intro x
    simp only [g, D, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, ClosedUnitDisc,
      sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    exact ⟨fun h' => le_of_mul_le_mul_left (by simpa using h') hρ, fun h' => by nlinarith⟩
  have hgball : ∀ x : EuclideanPlane, g x ∈ D' ↔ x ∈ OpenUnitDisc := by
    intro x
    simp only [g, D', Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, OpenUnitDisc,
      sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    exact ⟨fun h' => lt_of_mul_lt_mul_left (by simpa using h') hρ.le, fun h' => by nlinarith⟩
  have hginj : Function.Injective g := by
    intro x y hxy
    exact smul_right_injective _ hρ.ne' (add_left_cancel hxy)
  let k : ClosedUnitDisc → D := fun x => ⟨g x.1, (hgin x.1).mpr x.2⟩
  have hk : Continuous k := Continuous.subtype_mk (hg.comp continuous_subtype_val) _
  have hkinj : Function.Injective k := fun x y hxy =>
    Subtype.ext (hginj (congrArg Subtype.val hxy))
  have hksurj : Function.Surjective k := by
    rintro ⟨y, hy⟩
    let x : EuclideanPlane := ρ⁻¹ • (y - c)
    have hgx : g x = y := by
      simp [g, x, smul_smul, mul_inv_cancel₀ hρ.ne']
    have hx : x ∈ ClosedUnitDisc := (hgin x).mp (hgx.symm ▸ hy)
    exact ⟨⟨x, hx⟩, Subtype.ext hgx⟩
  have : CompactSpace ClosedUnitDisc :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : EuclideanPlane) 1)
  let E : ClosedUnitDisc ≃ₜ D :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective k ⟨hkinj, hksurj⟩) hk
  have hbd := disc_boundary D E
  refine ⟨D, D', ρ, hρ, rfl, rfl, ⟨E⟩, Metric.isOpen_ball, Metric.mem_ball_self hρ,
    Metric.ball_subset_closedBall, hDO, ?_⟩
  rw [hbd]
  ext q
  constructor
  · rintro ⟨hqD, hqD'⟩
    obtain ⟨x, hx⟩ := E.surjective ⟨q, hqD⟩
    have hkx : g x.1 = q := congrArg Subtype.val hx
    refine ⟨x, ?_, hkx⟩
    have hle : ‖x.1‖ ≤ 1 := by simpa [ClosedUnitDisc] using x.2
    have hne : ¬ ‖x.1‖ < 1 := fun hlt =>
      hqD' (hkx ▸ (hgball x.1).mpr (by simpa [OpenUnitDisc] using hlt))
    have : ‖x.1‖ = 1 := le_antisymm hle (not_lt.mp hne)
    simpa [UnitCircle] using this
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(E x).2, fun hin => ?_⟩
    have h1 : ‖x.1‖ < 1 := by simpa [OpenUnitDisc] using (hgball x.1).mp hin
    have h2 : ‖x.1‖ = 1 := by simpa [UnitCircle] using hx
    linarith
private theorem exists_spoke_truncation {sp : I → EuclideanPlane}
    (hc : Continuous sp) {D D' : Set EuclideanPlane}
    (hD : IsClosed D) (hD' : IsOpen D') (hsub : D' ⊆ D) (hbd : D \ D' = discBd D)
    (hv : sp 0 ∈ D') (hout : sp 1 ∉ D) :
    ∃ τ : I, 0 < τ ∧ τ < 1 ∧ (∀ t, t < τ → sp t ∈ D') ∧ sp τ ∈ discBd D := by
  have hC : IsCompact {t : I | sp t ∉ D'} := (hD'.isClosed_compl.preimage hc).isCompact
  obtain ⟨τ, hτ, hmin⟩ := hC.exists_isLeast ⟨1, fun h => hout (hsub h)⟩
  have hτ0 : 0 < τ := by
    refine unitInterval.pos_iff_ne_zero.mpr ?_
    rintro rfl
    exact hτ hv
  have hbefore : ∀ t, t < τ → sp t ∈ D' := fun t ht => by
    by_contra hcon
    exact absurd (hmin hcon) (not_le.mpr ht)
  have hτD : sp τ ∈ D := by
    have h1 : τ ∈ closure (Iio τ) := by
      rw [closure_Iio' (a := τ) ⟨0, hτ0⟩]
      exact mem_Iic.mpr le_rfl
    have h2 := map_mem_closure hc h1 (t := D) fun t ht => hsub (hbefore t ht)
    rwa [hD.closure_eq] at h2
  have hτ1 : τ < 1 := by
    refine lt_of_le_of_ne le_top ?_
    rintro rfl
    exact hout hτD
  exact ⟨τ, hτ0, hτ1, hbefore, hbd ▸ ⟨hτD, hτ⟩⟩
private theorem isLineWithEnds_spoke_piece {sp : I → EuclideanPlane}
    (hc : Continuous sp) (hinj : Function.Injective sp) {τ : I} (hτ : 0 < τ) :
    IsLineWithEnds (sp '' Icc 0 τ) (sp 0) (sp τ) := by
  let f : C(I, EuclideanPlane) := ⟨fun t => sp (t * τ), hc.comp (by fun_prop)⟩
  have hfinj : Function.Injective f := by
    intro s t h
    have h1 := hinj h
    have h2 : s.1 * τ.1 = t.1 * τ.1 := congrArg Subtype.val h1
    have hτ' : (τ : ℝ) ≠ 0 := ne_of_gt hτ
    exact Subtype.ext (mul_right_cancel₀ hτ' h2)
  have hr : range f = sp '' Icc 0 τ := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t * τ, ⟨bot_le, unitInterval.mul_le_right⟩, rfl⟩
    · rintro ⟨t, ⟨-, ht⟩, rfl⟩
      have hτ' : (0 : ℝ) < τ := hτ
      have ht' : t.1 ≤ τ.1 := ht
      refine ⟨⟨t.1 / τ.1, div_nonneg t.2.1 hτ'.le, (div_le_one hτ').mpr ht'⟩, ?_⟩
      show sp _ = _
      congr 1
      apply Subtype.ext
      show t.1 / τ.1 * τ.1 = t.1
      field_simp
  have hline := GM11.isLineWithEnds_range f hfinj
  rw [hr] at hline
  have h0 : f 0 = sp 0 := by simp [f]
  have h1 : f 1 = sp τ := by simp [f]
  rwa [h0, h1] at hline
theorem exists_entry_path_of_spokes
    {ι : Type} [Fintype ι] (h2 : 2 ≤ Fintype.card ι)
    {c : EuclideanPlane} {U_full R_open : Set EuclideanPlane}
    (_hR_open : IsOpen R_open) (hR_sub : R_open ⊆ U_fullᶜ) (hc_cl : c ∈ closure R_open)
    (Bad : Set EuclideanPlane) (hBad : IsClosed Bad) (hcBad : c ∉ Bad)
    (sp : ι → I → EuclideanPlane)
    (hsp_cont : ∀ i, Continuous (sp i))
    (hsp_zero : ∀ i, sp i 0 = c)
    (hsp_inj : ∀ i, Function.Injective (sp i))
    (hsp_disj : ∀ i j, i ≠ j → ∀ s t : I, 0 < s → 0 < t → sp i s = sp j t → s = 1 ∧ t = 1)
    (hsp_sub : ∀ i, range (sp i) ⊆ U_full)
    (hU_cover : U_full ⊆ Bad ∪ ⋃ i, range (sp i)) :
    ∃ (P : Set EuclideanPlane) (α : C(I, EuclideanPlane)),
      IsPreconnected P ∧ Disjoint P U_full ∧ (P ∩ R_open).Nonempty ∧
      α 0 = c ∧ ∀ t : I, 0 < (t : ℝ) → α t ∈ P := by
  classical
  have hmid_fin : (range fun i : ι => sp i 1).Finite := finite_range _
  have hcmid : c ∉ range fun i : ι => sp i 1 := by
    rintro ⟨i, hi⟩
    have h01 : (1 : I) = 0 := hsp_inj i (hi.trans (hsp_zero i).symm)
    exact one_ne_zero (congrArg Subtype.val h01)
  have hO : IsOpen (Bad ∪ range fun i : ι => sp i 1)ᶜ :=
    (hBad.union hmid_fin.isClosed).isOpen_compl
  have hcO : c ∈ (Bad ∪ range fun i : ι => sp i 1)ᶜ := by
    rintro (h | h)
    · exact hcBad h
    · exact hcmid h
  obtain ⟨D, D', _, _, _, _, hD, hD', hcD', hD'D, hDO, hbdD⟩ :=
    exists_round_closedDisc hO hcO
  have hDc : IsClosed D := hD.isClosed
  have htrunc : ∀ i : ι, ∃ τ : I, 0 < τ ∧ τ < 1 ∧ (∀ t, t < τ → sp i t ∈ D') ∧
      sp i τ ∈ discBd D := fun i =>
    exists_spoke_truncation (hsp_cont i) hDc hD' hD'D hbdD (by rw [hsp_zero]; exact hcD')
      fun h => hDO h (Or.inr ⟨i, rfl⟩)
  choose τ hτ0 hτ1 hτb hτp using htrunc
  let J : ι → Set EuclideanPlane := fun i => sp i '' Icc 0 (τ i)
  let q : ι → EuclideanPlane := fun i => sp i (τ i)
  have hbdD' : Disjoint D' (discBd D) := by
    rw [← hbdD]
    exact Set.disjoint_left.mpr fun x hx hx' => hx'.2 hx
  have hcJ : ∀ i, c ∈ J i := fun i => ⟨0, ⟨le_rfl, bot_le⟩, hsp_zero i⟩
  have hline : ∀ i, IsLineWithEnds (J i) c (q i) := fun i => by
    have := isLineWithEnds_spoke_piece (hsp_cont i) (hsp_inj i) (hτ0 i)
    rwa [hsp_zero] at this
  have hsub : ∀ i, J i ⊆ D := by
    rintro i _ ⟨t, ht, rfl⟩
    rcases ht.2.eq_or_lt with rfl | hlt
    · exact discBd_subset _ (hτp i)
    · exact hD'D (hτb i t hlt)
  have hbd : ∀ i, J i ∩ discBd D = {q i} := by
    intro i
    ext x
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hx⟩
      rcases ht.2.eq_or_lt with rfl | hlt
      · rfl
      · exact absurd hx (Set.disjoint_left.mp hbdD' (hτb i t hlt))
    · rintro rfl
      exact ⟨⟨τ i, ⟨bot_le, le_rfl⟩, rfl⟩, hτp i⟩
  have hJJ : ∀ i j, i ≠ j → J i ∩ J j = {c} := by
    intro i j hij
    ext x
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, ⟨t, ht, hst⟩⟩
      by_cases hs0 : 0 < s
      · by_cases ht0 : 0 < t
        · have := (hsp_disj i j hij s t hs0 ht0 hst.symm).1
          have hs1 : s < 1 := lt_of_le_of_lt hs.2 (hτ1 i)
          exact absurd this hs1.ne
        · have ht' : t = 0 := le_antisymm (not_lt.mp ht0) bot_le
          rw [← hst, ht', hsp_zero]
          rfl
      · have hs' : s = 0 := le_antisymm (not_lt.mp hs0) bot_le
        rw [hs', hsp_zero]
        rfl
    · rintro rfl
      exact ⟨hcJ i, hcJ j⟩
  have hne : ∀ i, c ≠ q i := by
    intro i h
    have h0 : τ i = 0 := hsp_inj i (h.symm.trans (hsp_zero i).symm)
    exact (hτ0 i).ne' h0
  have hcD : c ∉ discBd D := fun h => Set.disjoint_left.mp hbdD' hcD' h
  obtain ⟨next, Q, hF⟩ := GM11.exists_fanInv hD hline hsub hbd hJJ hne hcD
    (Finset.univ : Finset ι) (by rwa [Finset.card_univ])
  let K : Set EuclideanPlane := Bad ∪ ⋃ i : ι, sp i '' Ici (τ i)
  have hKclosed : IsClosed K :=
    hBad.union (isClosed_iUnion_of_finite fun i =>
      (isClosed_Ici.isCompact.image (hsp_cont i)).isClosed)
  have hcK : c ∉ K := by
    rintro (h | h)
    · exact hcBad h
    · obtain ⟨i, ⟨t, ht, htc⟩⟩ := mem_iUnion.mp h
      have ht0 : t = 0 := hsp_inj i (htc.trans (hsp_zero i).symm)
      subst ht0
      exact not_le.mpr (hτ0 i) ht
  have hUsub : U_full ⊆ K ∪ ⋃ i, J i := by
    intro x hx
    rcases hU_cover hx with hxBad | hxsp
    · exact Or.inl (Or.inl hxBad)
    · obtain ⟨i, ⟨t, rfl⟩⟩ := mem_iUnion.mp hxsp
      rcases le_total t (τ i) with ht | ht
      · exact Or.inr (mem_iUnion.mpr ⟨i, ⟨t, ⟨bot_le, ht⟩, rfl⟩⟩)
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i, ⟨t, ht, rfl⟩⟩))
  have hJU : ∀ i, J i ⊆ U_full := by
    rintro i _ ⟨t, _, rfl⟩
    exact hsp_sub i ⟨t, rfl⟩
  obtain ⟨P, W, hW, hcW, hWD', hP⟩ :=
    GM11.exists_sector_sets hF hD' hcD' hcJ hKclosed hcK
  have hWbd : Disjoint W (discBd D) := hbdD'.mono_left hWD'
  have hWD : W ⊆ D := hWD'.trans hD'D
  obtain ⟨c₁, -⟩ := GM11.sector_sets_props hF hW hWD hWbd
    (fun k hk => (hF.disc k hk).isClosed)
    (fun k hk => ⟨(hP k hk).2.2.2.2.1, (hP k hk).2.2.2.2.2⟩)
  have mem : ∀ k : ι, k ∈ (Finset.univ : Finset ι) := Finset.mem_univ
  have hiU : (⋃ i ∈ (Finset.univ : Finset ι), J i) ⊆ U_full :=
    iUnion₂_subset fun i _ => hJU i
  have hcbd : ∀ k, c ∈ discBd (Q k) := by
    intro k
    obtain ⟨B, -, hb⟩ := hF.bd k (mem k)
    exact hb ▸ Or.inl (Or.inl (hcJ k))
  have hdisjU : ∀ k, Disjoint (P k) U_full := by
    intro k
    obtain ⟨-, hPQ, hPbd, hPK, -, -⟩ := hP k (mem k)
    refine Set.disjoint_left.mpr fun x hx hxU => ?_
    obtain ⟨B, -, hb⟩ := hF.bd k (mem k)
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
          · exact hxbd (Or.inl (Or.inl (h ▸ hcJ k)))
          · have := hF.edge k (mem k) ⟨hPQ hx, h⟩
            rw [hb] at this
            exact hxbd this
  obtain ⟨z, hzW, hzR⟩ := mem_closure_iff.mp hc_cl W hW hcW
  have hzU : z ∉ U_full := hR_sub hzR
  obtain ⟨k, -, hzk⟩ := mem_iUnion₂.mp (c₁ ⟨hzW, fun h => hzU (hiU h)⟩)
  obtain ⟨α, hα0, hαP⟩ := exists_curve_of_half_nbhd (hF.disc k (mem k)) hW (hcbd k) hcW
    (hP k (mem k)).2.2.2.2.1
  exact ⟨P k, α, (hP k (mem k)).1, hdisjU k, ⟨z, hzk, hzR⟩, hα0, hαP⟩
private theorem exists_one_spoke_connector
    {c : EuclideanPlane} {U_full : Set EuclideanPlane}
    (Bad : Set EuclideanPlane) (hBad : IsClosed Bad) (hcBad : c ∉ Bad)
    (sp₀ : I → EuclideanPlane) (hsp_cont : Continuous sp₀) (hsp_zero : sp₀ 0 = c)
    (hsp_inj : Function.Injective sp₀) (hsp_sub : range sp₀ ⊆ U_full)
    (hU_cover : U_full ⊆ Bad ∪ range sp₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : EuclideanPlane,
      x ∈ Metric.ball c δ → x ∉ U_full → y ∈ Metric.ball c δ → y ∉ U_full →
      ∃ C : Set EuclideanPlane, IsPathConnected C ∧ Disjoint C U_full ∧
        x ∈ C ∧ y ∈ C ∧ C ⊆ Metric.ball c ε := by
  have hcmid : c ≠ sp₀ 1 := fun h =>
    one_ne_zero (congrArg Subtype.val (hsp_inj (h.symm.trans hsp_zero.symm)))
  have hO : IsOpen (Bad ∪ {sp₀ 1})ᶜ := (hBad.union isClosed_singleton).isOpen_compl
  have hcO : c ∈ (Bad ∪ {sp₀ 1})ᶜ := by
    rintro (h | h)
    · exact hcBad h
    · exact hcmid (mem_singleton_iff.mp h)
  obtain ⟨ρ', hρ', hball⟩ := Metric.isOpen_iff.mp hO c hcO
  let ρ₀ : ℝ := min (ρ' / 2) ε
  have hρ₀ : 0 < ρ₀ := lt_min (half_pos hρ') hε
  have hCB : Metric.closedBall c ρ₀ ⊆ (Bad ∪ {sp₀ 1})ᶜ :=
    (Metric.closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ'))).trans hball
  let D : Set EuclideanPlane := Metric.closedBall c ρ₀
  let D' : Set EuclideanPlane := Metric.ball c ρ₀
  have hC₁ : IsCompact {t : I | sp₀ t ∉ D'} :=
    (Metric.isOpen_ball.isClosed_compl.preimage hsp_cont).isCompact
  have h1_out : sp₀ 1 ∉ D' := fun h => hCB (Metric.ball_subset_closedBall h) (Or.inr rfl)
  obtain ⟨a, ha, hamin⟩ := hC₁.exists_isLeast ⟨1, h1_out⟩
  have ha0 : 0 < a := by
    refine unitInterval.pos_iff_ne_zero.mpr ?_
    rintro rfl
    exact ha (by rw [hsp_zero]; exact Metric.mem_ball_self hρ₀)
  have hbefore : ∀ t, t < a → sp₀ t ∈ D' := fun t ht => by
    by_contra hcon
    exact absurd (hamin hcon) (not_le.mpr ht)
  have haD : sp₀ a ∈ D := by
    have h1 : a ∈ closure (Iio a) := by
      rw [closure_Iio' (a := a) ⟨0, ha0⟩]
      exact mem_Iic.mpr le_rfl
    have h2 := map_mem_closure hsp_cont h1 (t := D) fun t ht =>
      Metric.ball_subset_closedBall (hbefore t ht)
    rwa [Metric.isClosed_closedBall.closure_eq] at h2
  have ha_sph : sp₀ a ∈ Metric.sphere c ρ₀ := by
    rw [← Metric.closedBall_sdiff_ball]
    exact ⟨haD, ha⟩
  let f : C(I, EuclideanPlane) := ⟨fun s => sp₀ (s * a), hsp_cont.comp (by fun_prop)⟩
  have hfinj : Function.Injective f := by
    intro s t h
    have h1 := hsp_inj h
    have h2 : s.1 * a.1 = t.1 * a.1 := congrArg Subtype.val h1
    have ha' : (a : ℝ) ≠ 0 := ne_of_gt ha0
    exact Subtype.ext (mul_right_cancel₀ ha' h2)
  have hJline : IsLine (range f) :=
    ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective f hfinj)
      f.continuous.rangeFactorization⟩
  have hJ_eq : range f = sp₀ '' Icc 0 a := by
    ext y
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s * a, ⟨bot_le, unitInterval.mul_le_right⟩, rfl⟩
    · rintro ⟨t, ⟨-, ht⟩, rfl⟩
      have ha' : (0 : ℝ) < a := ha0
      have ht' : t.1 ≤ a.1 := ht
      refine ⟨⟨t.1 / a.1, div_nonneg t.2.1 ha'.le, (div_le_one ha').mpr ht'⟩, ?_⟩
      show sp₀ _ = _
      congr 1
      apply Subtype.ext
      show t.1 / a.1 * a.1 = t.1
      field_simp
  let M : Set EuclideanPlane := D ∩ (sp₀ '' Ici a)
  have hMcpt : IsCompact M :=
    ( isCompact_closedBall c ρ₀ ).inter_right (isClosed_Ici.isCompact.image hsp_cont).isClosed
  let K : Set EuclideanPlane := Metric.sphere c ρ₀ ∪ M
  have hKcpt : IsCompact K := (isCompact_sphere c ρ₀).union hMcpt
  have hKJ : K ∩ range f = {sp₀ a} := by
    rw [hJ_eq]
    ext z
    constructor
    · rintro ⟨hzK, t, ht, rfl⟩
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · rfl
      · rcases hzK with hz_sph | ⟨_, s, hs, hst⟩
        · exact absurd hz_sph (ne_of_lt (Metric.mem_ball.mp (hbefore t hlt)))
        · have hts : s = t := hsp_inj hst
          exact absurd (hts ▸ hs) (not_le.mpr hlt)
    · rintro rfl
      exact ⟨Or.inl ha_sph, ⟨a, ⟨bot_le, le_rfl⟩, rfl⟩⟩
  have hKJconn : IsPreconnected (K ∩ range f) := by
    rw [hKJ]
    exact isPreconnected_singleton
  have hcK : c ∉ K := by
    rintro (h_sph | ⟨_, t, ht, htc⟩)
    · have : dist c c = ρ₀ := h_sph
      rw [dist_self] at this
      exact hρ₀.ne this
    · have ht0 : t = 0 := hsp_inj (htc.trans hsp_zero.symm)
      subst ht0
      exact not_le.mpr ha0 ht
  obtain ⟨ρ₂, hρ₂, hballK⟩ := Metric.isOpen_iff.mp hKcpt.isClosed.isOpen_compl c hcK
  let δ : ℝ := min ρ₂ ρ₀
  have hδ : 0 < δ := lt_min hρ₂ hρ₀
  have hsmallK : Metric.ball c δ ⊆ Kᶜ :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hballK
  have hsmall₀ : Metric.ball c δ ⊆ D' :=
    Metric.ball_subset_ball (min_le_right _ _)
  refine ⟨δ, hδ, fun x y hx hxU hy hyU => ?_⟩
  have hoff : ∀ z : EuclideanPlane, z ∉ U_full → z ∉ range f := by
    rintro z hz ⟨s, rfl⟩
    exact hz (hsp_sub ⟨s * a, rfl⟩)
  have hxnot : x ∉ K ∪ range f := fun h => h.elim (hsmallK hx) (hoff x hxU)
  have hynot : y ∉ K ∪ range f := fun h => h.elim (hsmallK hy) (hoff y hyU)
  have hsameK : y ∈ connectedComponentIn Kᶜ x :=
    (convex_ball c δ).isPreconnected.subset_connectedComponentIn hx hsmallK hy
  have hsameJ : y ∈ connectedComponentIn (range f)ᶜ x :=
    (isPreconnected_compl_of_isLine hJline).subset_connectedComponentIn
      (fun h => hxnot (Or.inr h)) subset_rfl (fun h => hynot (Or.inr h))
  have hsame := janiszewski_plane hKcpt (isCompact_range f.continuous) hKJconn
    hxnot hynot hsameK hsameJ
  let Cc : Set EuclideanPlane := connectedComponentIn (K ∪ range f)ᶜ x
  have hCc_open : IsOpen Cc :=
    (hKcpt.union (isCompact_range f.continuous)).isClosed.isOpen_compl.connectedComponentIn
  have hCc_conn : IsConnected Cc := isConnected_connectedComponentIn_iff.mpr hxnot
  have hCc_pc : IsPathConnected Cc := hCc_open.isConnected_iff_isPathConnected.mp hCc_conn
  have hCc_sub : Cc ⊆ (K ∪ range f)ᶜ := connectedComponentIn_subset _ _
  have hxCc : x ∈ Cc := mem_connectedComponentIn hxnot
  have hCc_ball : Cc ⊆ D' := by
    refine hCc_conn.isPreconnected.subset_left_of_subset_union Metric.isOpen_ball
      (show IsOpen Dᶜ from Metric.isClosed_closedBall.isOpen_compl) ?_ ?_ ⟨x, hxCc, hsmall₀ hx⟩
    · exact disjoint_left.mpr fun z hz h' => h' (Metric.ball_subset_closedBall hz)
    · intro z hz
      by_cases hzb : z ∈ D'
      · exact Or.inl hzb
      · refine Or.inr fun hzc => ?_
        have h1 : dist z c = ρ₀ := le_antisymm hzc (not_lt.mp hzb)
        exact hCc_sub hz (Or.inl (Or.inl h1))
  refine ⟨Cc, hCc_pc, ?_, hxCc, hsame, hCc_ball.trans (Metric.ball_subset_ball (min_le_right _ _))⟩
  refine disjoint_left.mpr fun z hz hzU => ?_
  have hzD : z ∈ D := Metric.ball_subset_closedBall (hCc_ball hz)
  rcases hU_cover hzU with hzBad | ⟨t, rfl⟩
  · exact hCB hzD (Or.inl hzBad)
  · rcases le_or_gt t a with hta | hta
    · refine hCc_sub hz (Or.inr ?_)
      rw [hJ_eq]
      exact ⟨t, ⟨bot_le, hta⟩, rfl⟩
    · exact hCc_sub hz (Or.inl (Or.inr ⟨hzD, t, hta.le, rfl⟩))
theorem exists_entry_path_of_one_spoke
    {c : EuclideanPlane} {U_full R_open : Set EuclideanPlane}
    (hR_sub : R_open ⊆ U_fullᶜ) (hc_cl : c ∈ closure R_open)
    (Bad : Set EuclideanPlane) (hBad : IsClosed Bad) (hcBad : c ∉ Bad)
    (sp₀ : I → EuclideanPlane) (hsp_cont : Continuous sp₀) (hsp_zero : sp₀ 0 = c)
    (hsp_inj : Function.Injective sp₀) (hsp_sub : range sp₀ ⊆ U_full)
    (hU_cover : U_full ⊆ Bad ∪ range sp₀) :
    ∃ (P : Set EuclideanPlane) (α : C(I, EuclideanPlane)),
      IsPreconnected P ∧ Disjoint P U_full ∧ (P ∩ R_open).Nonempty ∧
      α 0 = c ∧ ∀ t : I, 0 < (t : ℝ) → α t ∈ P := by
  classical
  have hε : ∀ n : ℕ, (0 : ℝ) < (1 / 2) ^ n := fun _ => by positivity
  choose δ hδ hconn using fun n =>
    exists_one_spoke_connector Bad hBad hcBad sp₀ hsp_cont hsp_zero hsp_inj hsp_sub hU_cover (hε n)
  let η : ℕ → ℝ := fun n => min (δ n / 2) ((1 / 2) ^ n)
  have hη : ∀ n, 0 < η n := fun n => lt_min (half_pos (hδ n)) (hε n)
  let e : ℕ → ℝ := fun n => Nat.casesOn n (η 0) fun k => min (η k) (η (k + 1))
  have he : ∀ n, 0 < e n := by
    intro n; cases n with
    | zero => exact hη 0
    | succ k => exact lt_min (hη k) (hη (k + 1))
  have heη : ∀ n, e n ≤ η n := by
    intro n; cases n with
    | zero => exact le_rfl
    | succ k => exact min_le_right _ _
  have heη' : ∀ n, e (n + 1) ≤ η n := fun n => min_le_left _ _
  choose y hyR hyd using fun n => Metric.mem_closure_iff.mp hc_cl (e n) (he n)
  have hyU : ∀ n, y n ∉ U_full := fun n => hR_sub (hyR n)
  have hy_ball : ∀ n, y n ∈ Metric.ball c (δ n) := by
    intro n
    rw [Metric.mem_ball, dist_comm]
    have h1 := hyd n
    have h2 := heη n
    have h3 : η n ≤ δ n / 2 := min_le_left _ _
    have h4 := hδ n
    linarith
  have hy_ball' : ∀ n, y (n + 1) ∈ Metric.ball c (δ n) := by
    intro n
    rw [Metric.mem_ball, dist_comm]
    have h1 := hyd (n + 1)
    have h2 := heη' n
    have h3 : η n ≤ δ n / 2 := min_le_left _ _
    have h4 := hδ n
    linarith
  have hstep : ∀ n, ∃ q : Path (y n) (y (n + 1)),
      (∀ t, q t ∉ U_full) ∧ ∀ t, dist (q t) c ≤ (1 / 2) ^ n := by
    intro n
    obtain ⟨C, hC_pc, hC_disj, hxC, hyC, hC_ball⟩ :=
      hconn n (y n) (y (n + 1)) (hy_ball n) (hyU n) (hy_ball' n) (hyU (n + 1))
    obtain ⟨q, hq⟩ := hC_pc.joinedIn _ hxC _ hyC
    refine ⟨q, fun t => disjoint_left.mp hC_disj (hq t), fun t => ?_⟩
    exact le_of_lt (Metric.mem_ball.mp (hC_ball (hq t)))
  choose q hqU hqd using hstep
  let f := complexPlane.toHomeomorph.symm
  have hf_isom : ∀ x z : EuclideanPlane, dist (f x) (f z) = dist x z :=
    fun x z => complexPlane.symm.dist_map x z
  let P_seq : ℕ → I → ℂ := fun n t => f (q n t)
  let r_bd : ℕ → ℝ := fun n => (1 / 2) ^ n
  have hr : Filter.Tendsto r_bd Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hPc : ∀ n, Continuous (P_seq n) := fun n => f.continuous.comp (q n).continuous
  have hlink : ∀ n, P_seq n 1 = P_seq (n + 1) 0 := fun n => by
    simp only [P_seq]
    rw [(q n).target, (q (n + 1)).source]
  have hclose : ∀ n t, dist (P_seq n t) (f c) ≤ r_bd n := fun n t => by
    rw [hf_isom]
    exact hqd n t
  obtain ⟨γ₀, hγ₀c, hγ₀0, hγ₀1, hγ₀U⟩ := exists_path_of_tendsto hPc hlink hr hclose
  let β : C(I, EuclideanPlane) :=
    ⟨fun t => complexPlane.toHomeomorph (γ₀ t), complexPlane.toHomeomorph.continuous.comp hγ₀c⟩
  have hβ0 : β 0 = y 0 := by
    show complexPlane.toHomeomorph (γ₀ 0) = y 0
    rw [hγ₀0]
    simp [P_seq, f]
  have hβ1 : β 1 = c := by
    show complexPlane.toHomeomorph (γ₀ 1) = c
    rw [hγ₀1]
    simp [f]
  have hβ_notU : ∀ t : I, t ≠ 1 → β t ∉ U_full := by
    intro t ht
    obtain ⟨n, s, hs⟩ := hγ₀U t ht
    have hbt : β t = q n s := by
      show complexPlane.toHomeomorph (γ₀ t) = q n s
      rw [hs]
      simp [P_seq, f]
    rw [hbt]
    exact hqU n s
  have h_ioo_conn : IsPreconnected {s : I | s ≠ 1} := by
    have h_eq : {s : I | s ≠ 1} = Ico (0 : I) 1 := by
      ext s
      simp only [mem_ofPred_eq, mem_Ico]
      exact ⟨fun h => ⟨bot_le, lt_of_le_of_ne le_top h⟩, fun h => h.2.ne⟩
    rw [h_eq]
    exact isPreconnected_Ico
  let P : Set EuclideanPlane := β '' {s : I | s ≠ 1}
  have hP_conn : IsPreconnected P := h_ioo_conn.image β β.continuous.continuousOn
  have hP_disj : Disjoint P U_full := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨s, hs, rfl⟩
    exact hβ_notU s hs
  have hy0_mem : y 0 ∈ P := ⟨0, zero_ne_one, hβ0⟩
  refine ⟨P, ⟨fun t => β (σ t), β.continuous.comp unitInterval.continuous_symm⟩,
    hP_conn, hP_disj, ⟨y 0, hy0_mem, hyR 0⟩, ?_, ?_⟩
  · show β (σ 0) = c
    simpa using hβ1
  · intro t ht
    refine ⟨σ t, ?_, rfl⟩
    intro h
    have h1 : 1 - (t : ℝ) = 1 := congrArg Subtype.val h
    linarith
theorem exists_entry_path_of_zero_spokes
    {c : EuclideanPlane} {U_full R_open : Set EuclideanPlane}
    (hR_sub : R_open ⊆ U_fullᶜ) (hc_cl : c ∈ closure R_open) (hcU : c ∈ U_full)
    (Bad : Set EuclideanPlane) (hBad : IsClosed Bad) (hcBad : c ∉ Bad)
    (hU_cover : U_full \ {c} ⊆ Bad) :
    ∃ (P : Set EuclideanPlane) (α : C(I, EuclideanPlane)),
      IsPreconnected P ∧ Disjoint P U_full ∧ (P ∩ R_open).Nonempty ∧
      α 0 = c ∧ ∀ t : I, 0 < (t : ℝ) → α t ∈ P := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hBad.isOpen_compl c hcBad
  obtain ⟨z, hz_ball, hzR⟩ :=
    mem_closure_iff.mp hc_cl (Metric.ball c δ) Metric.isOpen_ball (Metric.mem_ball_self hδ)
  have hzc : z ≠ c := fun h => hR_sub hzR (h ▸ hcU)
  let α : C(I, EuclideanPlane) := ⟨fun t => (1 - (t : ℝ)) • c + (t : ℝ) • z, by fun_prop⟩
  let P : Set EuclideanPlane := α '' Ioc (0 : I) 1
  have hP_conn : IsPreconnected P := isPreconnected_Ioc.image α α.continuous.continuousOn
  have hα0 : α 0 = c := by simp [α]
  have hα1 : α 1 = z := by simp [α]
  refine ⟨P, α, hP_conn, ?_, ⟨z, ⟨1, ⟨zero_lt_one, le_rfl⟩, hα1⟩, hzR⟩, hα0, ?_⟩
  · refine disjoint_left.mpr ?_
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩ hxU
    have ht_pos : 0 < (t : ℝ) := ht0
    have h_ne_c : α t ≠ c := by
      intro heq
      have hdiff : (t : ℝ) • (z - c) = 0 := by
        calc (t : ℝ) • (z - c)
          _ = ((1 - (t : ℝ)) • c + (t : ℝ) • z) - c := by
            rw [smul_sub, sub_smul, one_smul]
            abel
          _ = α t - c := rfl
          _ = 0 := sub_eq_zero.mpr heq
      rcases smul_eq_zero.mp hdiff with h0 | h0
      · exact ht_pos.ne' h0
      · exact hzc (sub_eq_zero.mp h0)
    have h_in_ball : α t ∈ Metric.ball c δ := by
      have hconv := convex_ball c δ (Metric.mem_ball_self hδ) hz_ball
        (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))
      exact hconv
    exact hball h_in_ball (hU_cover ⟨hxU, h_ne_c⟩)
  · intro t ht
    exact ⟨t, ⟨ht, le_top⟩, rfl⟩
end GraphMinor.GM06
end
section
namespace GraphMinor.GM06
open Set Function Topology Metric GraphMinor.Surface GraphMinor.GM11

variable {S : Type} [TopologicalSpace S]
theorem isClosed_bd_of_isClosedDiscSpace (hS : IsClosedDiscSpace S) :
    IsClosed (bd S) := by
  have : T2Space S := t2Space_of_isClosedDiscSpace hS
  have : CompactSpace ClosedUnitDisc :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : EuclideanPlane) 1)
  obtain ⟨φ⟩ := hS
  have hbd := image_bd_homeomorph φ
  rw [bd_closedUnitDisc] at hbd
  rw [← hbd]
  have hcl : IsClosed {x : ClosedUnitDisc | x.1 ∈ UnitCircle} :=
    isClosed_sphere.preimage continuous_subtype_val
  exact hcl.isCompact.image φ.continuous |>.isClosed
theorem disc_exists_closedDisc_nbhd (hS : IsClosedDiscSpace S) {O : Set S} (hO : IsOpen O)
    {p : S} (hpO : p ∈ O) (hpbd : p ∉ bd S) :
    ∃ D D' : Set S,
      IsClosedDisc D ∧ IsOpen D' ∧ p ∈ D' ∧ D' ⊆ D ∧ D ⊆ O ∧ D \ D' = discBd D := by
  have : T2Space S := t2Space_of_isClosedDiscSpace hS
  have : CompactSpace ClosedUnitDisc :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : EuclideanPlane) 1)
  have hbd_cl : IsClosed (bd S) := isClosed_bd_of_isClosedDiscSpace hS
  obtain ⟨φ⟩ := hS
  have hbd_img := image_bd_homeomorph φ
  rw [bd_closedUnitDisc] at hbd_img
  let c : ClosedUnitDisc := φ.symm p
  have hc_open : (c : EuclideanPlane) ∈ OpenUnitDisc := by
    have hle : ‖(c : EuclideanPlane)‖ ≤ 1 := mem_closedBall_zero_iff.mp c.2
    have hne : ‖(c : EuclideanPlane)‖ ≠ 1 := by
      intro h1
      apply hpbd
      rw [← hbd_img]
      exact ⟨c, by simpa [UnitCircle] using h1, φ.apply_symm_apply p⟩
    simpa [OpenUnitDisc] using lt_of_le_of_ne hle hne
  let P : Set ClosedUnitDisc := φ ⁻¹' (O \ bd S)
  have hP_open : IsOpen P := (hO.sdiff hbd_cl).preimage φ.continuous
  rw [isOpen_induced_iff] at hP_open
  obtain ⟨W, hW_open, hW_eq⟩ := hP_open
  have hcW : (c : EuclideanPlane) ∈ W ∩ OpenUnitDisc := by
    refine ⟨?_, hc_open⟩
    have hcP : c ∈ P := by
      show φ c ∈ O \ bd S
      rw [φ.apply_symm_apply]
      exact ⟨hpO, hpbd⟩
    rw [← hW_eq] at hcP
    exact hcP
  obtain ⟨ρ', hρ', hball⟩ := Metric.isOpen_iff.mp (hW_open.inter Metric.isOpen_ball) c.1 hcW
  let ρ : ℝ := ρ' / 2
  have hρ : 0 < ρ := half_pos hρ'
  have hclosed : Metric.closedBall (c : EuclideanPlane) ρ ⊆ W ∩ OpenUnitDisc :=
    (Metric.closedBall_subset_ball (half_lt_self hρ')).trans hball
  have hto : Metric.closedBall (c : EuclideanPlane) ρ ⊆ ClosedUnitDisc :=
    fun x hx => Metric.ball_subset_closedBall (hclosed hx).2
  let g : EuclideanPlane → EuclideanPlane := fun x => (c : EuclideanPlane) + ρ • x
  have hg : Continuous g := by fun_prop
  have hgin : ∀ x : EuclideanPlane,
      g x ∈ Metric.closedBall (c : EuclideanPlane) ρ ↔ x ∈ ClosedUnitDisc := by
    intro x
    simp only [g, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, ClosedUnitDisc,
      sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    exact ⟨fun h' => le_of_mul_le_mul_left (by simpa using h') hρ, fun h' => by nlinarith⟩
  have hgball : ∀ x : EuclideanPlane,
      g x ∈ Metric.ball (c : EuclideanPlane) ρ ↔ x ∈ OpenUnitDisc := by
    intro x
    simp only [g, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, OpenUnitDisc,
      sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    exact ⟨fun h' => lt_of_mul_lt_mul_left (by simpa using h') hρ.le, fun h' => by nlinarith⟩
  let k : ClosedUnitDisc → S := fun x => φ ⟨g x.1, hto ((hgin x.1).mpr x.2)⟩
  have hk : Continuous k := φ.continuous.comp (Continuous.subtype_mk (hg.comp continuous_subtype_val) _)
  have hkinj : Function.Injective k := by
    intro x y hxy
    have h₁ : g x.1 = g y.1 := congrArg Subtype.val (φ.injective hxy)
    have h₂ : ρ • x.1 = ρ • y.1 := add_left_cancel h₁
    exact Subtype.ext (smul_right_injective _ hρ.ne' h₂)
  let D : Set S := range k
  let E : ClosedUnitDisc ≃ₜ D :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective k hkinj) hk.rangeFactorization
  have hE_val : ∀ x : ClosedUnitDisc, (E x).1 = k x := fun _ => rfl
  let B_sub : Set ClosedUnitDisc := Subtype.val ⁻¹' Metric.ball (c : EuclideanPlane) ρ
  have hB_open : IsOpen B_sub := Metric.isOpen_ball.preimage continuous_subtype_val
  let D' : Set S := φ '' B_sub
  have hD'open : IsOpen D' := φ.isOpenMap _ hB_open
  have hkD' : ∀ x : ClosedUnitDisc, k x ∈ D' ↔ x.1 ∈ OpenUnitDisc := by
    intro x
    constructor
    · rintro ⟨y, hy, hyk⟩
      have heq : ⟨g x.1, hto ((hgin x.1).mpr x.2)⟩ = y := φ.injective hyk.symm
      have hgy : g x.1 = y.1 := congrArg Subtype.val heq
      rw [← hgball, hgy]
      exact hy
    · intro hx
      refine ⟨⟨g x.1, hto ((hgin x.1).mpr x.2)⟩, ?_, rfl⟩
      exact (hgball x.1).mpr hx
  have hbd := disc_boundary D E
  refine ⟨D, D', ⟨E⟩, hD'open, ⟨c, by simp [B_sub, hρ], φ.apply_symm_apply p⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hy' : (y : EuclideanPlane) ∈ Metric.ball (c : EuclideanPlane) ρ := hy
    let x : EuclideanPlane := ρ⁻¹ • ((y : EuclideanPlane) - c.1)
    have hgx : g x = (y : EuclideanPlane) := by
      simp only [g, x, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, add_sub_cancel]
    have hxm : x ∈ OpenUnitDisc := by
      rw [← hgball, hgx]
      exact hy'
    refine ⟨⟨x, Metric.ball_subset_closedBall hxm⟩, ?_⟩
    show φ ⟨g x, _⟩ = φ y
    congr 1
    exact Subtype.ext hgx
  · rintro _ ⟨x, rfl⟩
    have hxW : g x.1 ∈ W := (hclosed ((hgin x.1).mpr x.2)).1
    have hxP : (⟨g x.1, hto ((hgin x.1).mpr x.2)⟩ : ClosedUnitDisc) ∈ P := by
      rw [← hW_eq]
      exact hxW
    exact hxP.1
  · rw [hbd]
    ext q
    constructor
    · rintro ⟨⟨x, rfl⟩, hq⟩
      refine ⟨x, ?_, hE_val x⟩
      have hle : ‖x.1‖ ≤ 1 := by simpa [ClosedUnitDisc] using x.2
      have hne : ¬ ‖x.1‖ < 1 := fun hlt => hq ((hkD' x).mpr (by simpa [OpenUnitDisc] using hlt))
      have : ‖x.1‖ = 1 := le_antisymm hle (not_lt.mp hne)
      simpa [UnitCircle] using this
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, (hE_val x).symm⟩, fun hin => ?_⟩
      have h₁ : ‖x.1‖ < 1 := by simpa [OpenUnitDisc] using (hkD' x).mp hin
      have h₂ : ‖x.1‖ = 1 := by simpa [UnitCircle] using hx
      linarith
theorem disc_exists_punctured_nbhd (hS : IsClosedDiscSpace S) {O : Set S} (hO : IsOpen O)
    {x : S} (hx : x ∈ O) :
    ∃ Z : Set S, IsOpen Z ∧ x ∈ Z ∧ Z ⊆ O ∧ IsPreconnected (Z \ {x}) ∧ x ∈ closure (Z \ {x}) := by
  obtain ⟨φ⟩ := hS
  let c : ClosedUnitDisc := φ.symm x
  have hφc : φ c = x := φ.apply_symm_apply x
  have hbd_img := image_bd_homeomorph φ
  rw [bd_closedUnitDisc] at hbd_img
  by_cases h_int : (c : EuclideanPlane) ∈ OpenUnitDisc
  · let P : Set ClosedUnitDisc := φ ⁻¹' O
    have hP_open : IsOpen P := hO.preimage φ.continuous
    rw [isOpen_induced_iff] at hP_open
    obtain ⟨W, hW_open, hW_eq⟩ := hP_open
    have hcW : (c : EuclideanPlane) ∈ W ∩ OpenUnitDisc := by
      refine ⟨?_, h_int⟩
      have hcP : c ∈ P := by simp [P, hφc, hx]
      rw [← hW_eq] at hcP
      exact hcP
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hW_open.inter Metric.isOpen_ball) c.1 hcW
    have hsub : Metric.ball (c : EuclideanPlane) δ ⊆ ClosedUnitDisc :=
      fun y hy => Metric.ball_subset_closedBall (hball hy).2
    let B : Set ClosedUnitDisc := Subtype.val ⁻¹' Metric.ball (c : EuclideanPlane) δ
    have hdiff : φ '' B \ {x} =
        φ '' (Subtype.val ⁻¹' (Metric.ball (c : EuclideanPlane) δ \ {(c : EuclideanPlane)})) := by
      ext q
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hne⟩
        refine ⟨y, ⟨hy, fun hyc => hne ?_⟩, rfl⟩
        have : y = c := Subtype.ext hyc
        rw [this, hφc]
        rfl
      · rintro ⟨y, ⟨hy, hne⟩, rfl⟩
        refine ⟨⟨y, hy, rfl⟩, fun hq => hne ?_⟩
        have : y = c := φ.injective (hq.trans hφc.symm)
        rw [this]
        rfl
    refine ⟨φ '' B, φ.isOpenMap _ (Metric.isOpen_ball.preimage continuous_subtype_val),
      ⟨c, by simp [B, hδ], hφc⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      have hyW : (y : EuclideanPlane) ∈ W := (hball hy).1
      have hyP : y ∈ P := by rw [← hW_eq]; exact hyW
      exact hyP
    · rw [hdiff]
      refine IsPreconnected.image ?_ _ φ.continuous.continuousOn
      refine (IsInducing.subtypeVal :
        IsInducing (Subtype.val : ClosedUnitDisc → EuclideanPlane)).isPreconnected_image.mp ?_
      rw [Subtype.image_preimage_coe, inter_eq_right.mpr (sdiff_subset.trans hsub)]
      exact isPreconnected_ball_sdiff _ hδ
    · rw [hdiff, ← hφc]
      refine image_closure_subset_closure_image φ.continuous ⟨c, ?_, rfl⟩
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
      refine ⟨b, ⟨?_, ?_⟩, ?_⟩
      · simpa [hbd] using hlt₁
      · intro hbc
        rw [hbc, dist_self] at hbd
        exact hr.ne hbd
      · rw [dist_comm]
        simpa [hbd] using hlt₂
  · let P : Set ClosedUnitDisc := φ ⁻¹' O
    have hP_open : IsOpen P := hO.preimage φ.continuous
    rw [isOpen_induced_iff] at hP_open
    obtain ⟨W, hW_open, hW_eq⟩ := hP_open
    have hcW : (c : EuclideanPlane) ∈ W := by
      have hcP : c ∈ P := by simp [P, hφc, hx]
      rw [← hW_eq] at hcP
      exact hcP
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW_open c.1 hcW
    let B : Set ClosedUnitDisc := Subtype.val ⁻¹' Metric.ball (c : EuclideanPlane) δ
    let U_open : Set EuclideanPlane := Metric.ball (c : EuclideanPlane) δ ∩ OpenUnitDisc
    have hU_sub : U_open ⊆ ClosedUnitDisc :=
      fun y hy => Metric.ball_subset_closedBall hy.2
    let B_open : Set ClosedUnitDisc := Subtype.val ⁻¹' U_open
    have hB_open_conn : IsPreconnected B_open := by
      refine (IsInducing.subtypeVal :
        IsInducing (Subtype.val : ClosedUnitDisc → EuclideanPlane)).isPreconnected_image.mp ?_
      rw [Subtype.image_preimage_coe, inter_eq_right.mpr hU_sub]
      exact ((convex_ball _ _).inter convex_openUnitDisc).isPreconnected
    have hB_sub_diff : B_open ⊆ B \ {c} := by
      intro y hy
      refine ⟨hy.1, fun hyc => ?_⟩
      rw [mem_singleton_iff] at hyc
      subst hyc
      exact h_int hy.2
    have hB_sub_cl : B ⊆ closure B_open := by
      intro y hy
      rw [closure_subtype, Subtype.image_preimage_coe, inter_eq_right.mpr hU_sub]
      have hcl : (y : EuclideanPlane) ∈ closure (OpenUnitDisc : Set EuclideanPlane) := by
        rw [show closure (OpenUnitDisc : Set EuclideanPlane) = ClosedUnitDisc from
          closure_ball _ one_ne_zero]
        exact y.2
      exact Metric.isOpen_ball.inter_closure ⟨hy, hcl⟩
    have hB_diff_conn : IsPreconnected (B \ {c}) :=
      hB_open_conn.subset_closure hB_sub_diff (sdiff_subset.trans hB_sub_cl)
    have hc_cl : c ∈ closure (B \ {c}) :=
      closure_mono hB_sub_diff (hB_sub_cl (Metric.mem_ball_self hδ))
    have hdiff_eq : φ '' B \ {x} = φ '' (B \ {c}) := by
      ext q
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hne⟩
        refine ⟨y, ⟨hy, fun hyc => hne ?_⟩, rfl⟩
        rw [mem_singleton_iff] at hyc
        rw [hyc, hφc]
        rfl
      · rintro ⟨y, ⟨hy, hne⟩, rfl⟩
        refine ⟨⟨y, hy, rfl⟩, fun hq => hne ?_⟩
        exact φ.injective (hq.trans hφc.symm)
    refine ⟨φ '' B, φ.isOpenMap _ (Metric.isOpen_ball.preimage continuous_subtype_val),
      ⟨c, Metric.mem_ball_self hδ, hφc⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      have hyW : (y : EuclideanPlane) ∈ W := hball hy
      have hyP : y ∈ P := by rw [← hW_eq]; exact hyW
      exact hyP
    · rw [hdiff_eq]
      exact hB_diff_conn.image _ φ.continuous.continuousOn
    · rw [hdiff_eq, ← hφc]
      exact image_closure_subset_closure_image φ.continuous ⟨c, hc_cl, rfl⟩
theorem disc_exists_edge_sides (hS : IsClosedDiscSpace S) (Γ : Drawing S) (hprop : Γ.IsProper)
    {e : Set S} (he : e ∈ Γ.E) {p : S} (hp : p ∈ e) :
    ∃ W A₁ A₂ : Set S, IsOpen W ∧ p ∈ W ∧ W ∩ Γ.U ⊆ e ∧ W \ Γ.U ⊆ A₁ ∪ A₂ ∧
      IsPreconnected A₁ ∧ IsPreconnected A₂ ∧ Disjoint A₁ Γ.U ∧ Disjoint A₂ Γ.U ∧
      e ∩ W ⊆ closure A₁ ∧ e ∩ W ⊆ closure A₂ := by
  have : T2Space S := t2Space_of_isClosedDiscSpace hS
  obtain ⟨γ, hγ, hγ0, hγ1, hinj, hγe⟩ := exists_edge_param Γ he
  have hX₀ := isClosed_U_sdiff_edge Γ he
  have hpX₀ : p ∉ Γ.U \ e := fun h => h.2 hp
  have hpbd : p ∉ bd S := fun hbd => (he.2.1 hp).2 (hprop ⟨hbd, (he.2.1 hp).1⟩)
  obtain ⟨D, D', hD, hD', hpD', hD'D, hDO, hbdD⟩ :=
    disc_exists_closedDisc_nbhd hS hX₀.isOpen_compl hpX₀ hpbd
  have hVout : ∀ x ∈ Γ.V, x ∉ D := fun x hx hxD =>
    hDO hxD ⟨Γ.V_subset_U hx, fun hxe => (he.2.1 hxe).2 hx⟩
  have hDclosed : IsClosed D := hD.isClosed
  obtain ⟨t₀, ⟨ht₀0, ht₀1⟩, rfl⟩ : p ∈ γ '' Ioo 0 1 := by rw [hγe]; exact hp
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
  obtain ⟨A₁, A₂, Δ₁, Δ₂, -, hcomp, hΔ₁, hΔ₂, hunion, -, hbd₁, hbd₂, -⟩ :=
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
  let Y : Set S := D'ᶜ ∪ (Γ.U \ e) ∪ γ '' {t | t ≤ a ∨ b ≤ t}
  have hY : IsClosed Y := by
    refine (hD'.isClosed_compl.union hX₀).union ?_
    exact ((isClosed_Iic.union isClosed_Ici).isCompact.image hγ).isClosed
  have hpY : γ t₀ ∉ Y := by
    rintro ((h | h) | ⟨t, ht, hteq⟩)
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
  have hpF : γ t₀ ∈ F := (hFmem _).mpr ⟨t₀, ⟨hat, htb⟩, rfl⟩
  have hFsub : ∀ x ∈ e, x ∉ Y → x ∈ F := by
    intro x hx hxY
    obtain ⟨t, -, rfl⟩ : x ∈ γ '' Ioo 0 1 := by rw [hγe]; exact hx
    refine (hFmem _).mpr ⟨t, ?_, rfl⟩
    have hn : ¬ (t ≤ a ∨ b ≤ t) := fun h => hxY (Or.inr ⟨t, h, rfl⟩)
    push Not at hn
    exact ⟨hn.1.le, hn.2.le⟩
  have side : ∀ Δ A₀ : Set S, IsClosedDisc Δ → discBd Δ = A₀ ∪ F → A₀ ⊆ discBd D →
      ∃ A W : Set S, IsOpen W ∧ γ t₀ ∈ W ∧ IsPreconnected A ∧ Disjoint A Γ.U ∧
        (∀ x ∈ W, x ∈ D' → x ∈ Δ → x ∉ Γ.U → x ∈ A) ∧
        (∀ x ∈ W, x ∈ e → x ∉ Y → x ∈ closure A) := by
    intro Δ A₀ hΔ hbdΔ hA₀
    have hpbd : γ t₀ ∈ discBd Δ := by rw [hbdΔ]; exact Or.inr hpF
    obtain ⟨A, W, hW, hpW, hconn, -, hAbd, hAY, hin, hcl⟩ :=
      exists_half_nbhd hΔ hY hpbd hpY
    refine ⟨A, W, hW, hpW, hconn, ?_, ?_, ?_⟩
    · refine disjoint_left.mpr fun x hxA hxU => ?_
      have hxY : x ∉ Y := disjoint_left.mp hAY hxA
      have hxe : x ∈ e := by
        by_contra hxe
        exact hxY (Or.inl (Or.inr ⟨hxU, hxe⟩))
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
  obtain ⟨S₁, W₁, hW₁, hpW₁, hconn₁, hdis₁, hin₁, hcl₁⟩ := side Δ₁ A₁ hΔ₁ hbd₁ hA₁
  obtain ⟨S₂, W₂, hW₂, hpW₂, hconn₂, hdis₂, hin₂, hcl₂⟩ := side Δ₂ A₂ hΔ₂ hbd₂ hA₂
  refine ⟨W₁ ∩ W₂ ∩ Yᶜ, S₁, S₂, (hW₁.inter hW₂).inter hY.isOpen_compl, ⟨⟨hpW₁, hpW₂⟩, hpY⟩,
    ?_, ?_, hconn₁, hconn₂, hdis₁, hdis₂, ?_, ?_⟩
  · rintro x ⟨⟨-, hxY⟩, hxU⟩
    by_contra hxe
    exact hxY (Or.inl (Or.inr ⟨hxU, hxe⟩))
  · rintro x ⟨⟨⟨hx₁, hx₂⟩, hxY⟩, hxU⟩
    have hxD' : x ∈ D' := by
      by_contra h
      exact hxY (Or.inl (Or.inl h))
    have hxD : x ∈ Δ₁ ∪ Δ₂ := by rw [hunion]; exact hD'D hxD'
    rcases hxD with h | h
    · exact Or.inl (hin₁ x hx₁ hxD' h hxU)
    · exact Or.inr (hin₂ x hx₂ hxD' h hxU)
  · rintro x ⟨hxe, ⟨hx₁, -⟩, hxY⟩
    exact hcl₁ x hx₁ hxe hxY
  · rintro x ⟨hxe, ⟨-, hx₂⟩, hxY⟩
    exact hcl₂ x hx₂ hxe hxY
theorem disc_edge_subset_closure_of_incident (hS : IsClosedDiscSpace S) {Γ : Drawing S}
    (hprop : Γ.IsProper) {e r : Set S} (he : e ∈ Γ.E) (hr : r ∈ Γ.R)
    (hinc : (e ∩ closure r).Nonempty) : e ⊆ closure r := by
  have hstep : ∀ p ∈ e ∩ closure r, ∃ W : Set S, IsOpen W ∧ p ∈ W ∧ e ∩ W ⊆ closure r := by
    rintro p ⟨hpe, hpr⟩
    obtain ⟨W, A₁, A₂, hW, hpW, -, hsub, h₁, h₂, d₁, d₂, c₁, c₂⟩ :=
      disc_exists_edge_sides hS Γ hprop he hpe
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
theorem disc_region_incident_two (hS : IsClosedDiscSpace S) {Γ : Drawing S}
    (hprop : Γ.IsProper) {e r₁ r₂ r₃ : Set S} (he : e ∈ Γ.E) (h₁ : r₁ ∈ Γ.R) (h₂ : r₂ ∈ Γ.R)
    (h₃ : r₃ ∈ Γ.R) (i₁ : e ⊆ closure r₁) (i₂ : e ⊆ closure r₂) (i₃ : e ⊆ closure r₃) :
    r₁ = r₂ ∨ r₁ = r₃ ∨ r₂ = r₃ := by
  obtain ⟨p, hp⟩ := he.1
  obtain ⟨W, A₁, A₂, hW, hpW, -, hsub, c₁, c₂, d₁, d₂, -, -⟩ :=
    disc_exists_edge_sides hS Γ hprop he hp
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
theorem disc_edge_incident_or_disjoint (hS : IsClosedDiscSpace S) {Γ : Drawing S}
    (hprop : Γ.IsProper) {e r : Set S} (he : e ∈ Γ.E) (hr : r ∈ Γ.R) :
    e ⊆ closure r ∨ Disjoint e (closure r) := by
  by_cases h : (e ∩ closure r).Nonempty
  · exact Or.inl (disc_edge_subset_closure_of_incident hS hprop he hr h)
  · exact Or.inr (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h))
theorem disc_isPreconnected_sdiff_finite (hS : IsClosedDiscSpace S) {G F : Set S} (hG : IsOpen G)
    (hGc : IsPreconnected G) (hF : F.Finite) : IsPreconnected (G \ F) := by
  have : T2Space S := t2Space_of_isClosedDiscSpace hS
  have : LocallyPathConnectedSpace S := locallyPathConnectedSpace_of_isClosedDiscSpace hS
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
      obtain ⟨Z, hZ, hxZ, hZG, hZc, hZcl⟩ := disc_exists_punctured_nbhd hS hG' hx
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
theorem disc_exists_notMem_U (hS : IsClosedDiscSpace S) {Γ : Drawing S} (hprop : Γ.IsProper)
    {O : Set S} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ y ∈ O, y ∉ Γ.U := by
  have : T2Space S := t2Space_of_isClosedDiscSpace hS
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hyO, hyV⟩ : ∃ y ∈ O, y ∉ Γ.V := by
    have hF : IsOpen (O ∩ (Γ.V \ {x})ᶜ) :=
      hO.inter (Γ.finite_V.subset sdiff_subset).isClosed.isOpen_compl
    obtain ⟨Z, -, -, hZsub, -, hZcl⟩ :=
      disc_exists_punctured_nbhd hS hF ⟨hx, fun h => h.2 rfl⟩
    obtain ⟨y, hy⟩ : (Z \ {x}).Nonempty := by
      by_contra hcon
      rw [not_nonempty_iff_eq_empty] at hcon
      rw [hcon, closure_empty] at hZcl
      exact hZcl
    exact ⟨y, (hZsub hy.1).1, fun hyV => (hZsub hy.1).2 ⟨hyV, hy.2⟩⟩
  by_cases hyU : y ∈ Γ.U
  · obtain ⟨e, he, hye⟩ := Γ.exists_edge_of_mem hyU hyV
    obtain ⟨W, A₁, A₂, hW, hyW, -, -, -, -, d₁, -, c₁, -⟩ :=
      disc_exists_edge_sides hS Γ hprop he hye
    obtain ⟨a, ⟨haW, haO⟩, ha⟩ := mem_closure_iff.mp (c₁ ⟨hye, hyW⟩) _ (hW.inter hO) ⟨hyW, hyO⟩
    exact ⟨a, haO, disjoint_left.mp d₁ ha⟩
  · exact ⟨y, hyO, hyU⟩
theorem deleteEdge_isProper {Γ : Drawing S} [T2Space S] (hprop : Γ.IsProper) (e : Set S) :
    (Γ.deleteEdge e).IsProper := by
  have hsub := deleteEdge_isSubdrawing Γ e
  rintro x ⟨hxbd, hxU⟩
  rw [deleteEdge_V]
  exact hprop ⟨hxbd, hsub.U_subset hxU⟩
theorem disc_theorem_5_1 (hS : IsClosedDiscSpace S) {Γ Γ' : Drawing S} (hprop : Γ.IsProper)
    (hsub : Γ'.IsSubdrawing Γ) {Z : Set (Set S)}
    {r' r₁ r₂ : Set S} (hr' : r' ∈ Γ'.R) (h₁ : r₁ ∈ Γ.R) (hz₁ : r₁ ∈ Z) (h₂ : r₂ ∈ Γ.R)
    (hz₂ : r₂ ∉ Z) (hs₁ : r₁ ⊆ r') (hs₂ : r₂ ⊆ r') :
    ∃ e ∈ Γ.E, e ∉ Γ'.E ∧ ∃ a b : Set S, a ∈ Z ∧ b ∉ Z ∧ a ⊆ r' ∧ b ⊆ r' ∧
      Γ.EdgeRegionIncident e a ∧ Γ.EdgeRegionIncident e b := by
  have : T2Space S := t2Space_of_isClosedDiscSpace hS
  have : LocallyPathConnectedSpace S := locallyPathConnectedSpace_of_isClosedDiscSpace hS
  induction hn : (Γ.E \ Γ'.E).ncard using Nat.strong_induction_on generalizing Γ Z r₁ r₂ with
  | _ n ih =>
    by_cases hE : (Γ.E \ Γ'.E).Nonempty
    · obtain ⟨e, heΓ, heΓ'⟩ := hE
      have hdel := deleteEdge_isSubdrawing Γ e
      have hUe := deleteEdge_U Γ heΓ
      have hprop_del : (Γ.deleteEdge e).IsProper := deleteEdge_isProper hprop e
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
          rcases disc_edge_incident_or_disjoint hS hprop heΓ ht with h | h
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
        exact ncard_sdiff_singleton_lt_of_mem ⟨heΓ, heΓ'⟩
          (Γ.finite_edges.subset sdiff_subset)
      obtain ⟨e', he', he'Γ', a, b, haZ, hbZ, has, hbs, hia, hib⟩ :=
        ih _ hlt hprop_del hsub'' hs₁' hs₁Z hs₂' hs₂Z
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
          disc_exists_edge_sides hS Γ hprop he'Γ hpe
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
    · exfalso
      have hEsub : Γ.E ⊆ Γ'.E := by
        intro f hf
        by_contra hf'
        exact hE ⟨f, hf, hf'⟩
      have hconn : IsPreconnected (r' \ Γ.V) :=
        disc_isPreconnected_sdiff_finite hS (region_isOpen hr') (region_isPreconnected hr')
          Γ.finite_V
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
theorem disc_finite_R (hS : IsClosedDiscSpace S) (Γ : Drawing S) (hprop : Γ.IsProper) :
    Γ.R.Finite := by
  have : T2Space S := t2Space_of_isClosedDiscSpace hS
  have : LocallyPathConnectedSpace S := locallyPathConnectedSpace_of_isClosedDiscSpace hS
  obtain ⟨φ⟩ := hS
  have : ConnectedSpace ClosedUnitDisc :=
    Subtype.connectedSpace ((convex_closedBall (0 : EuclideanPlane) 1).isConnected
      ⟨0, by simp⟩)
  have : PreconnectedSpace S := (φ.surjective.connectedSpace φ.continuous).toPreconnectedSpace
  have hS : IsClosedDiscSpace S := ⟨φ⟩
  induction hn : Γ.E.ncard using Nat.strong_induction_on generalizing Γ with
  | _ n ih =>
    by_cases hE : Γ.E.Nonempty
    · obtain ⟨e, he⟩ := hE
      have hlt : (Γ.deleteEdge e).E.ncard < n := by
        rw [deleteEdge_E, ← hn]
        exact ncard_sdiff_singleton_lt_of_mem he Γ.finite_edges
      have h₁ := ih _ hlt (Γ.deleteEdge e) (deleteEdge_isProper hprop e) rfl
      have h₂ : {r ∈ Γ.R | e ⊆ closure r}.Finite := by
        by_contra hinf
        obtain ⟨T, hT, hcard⟩ := (Set.not_finite.mp hinf |> Set.Infinite.exists_subset_ncard_eq) 3
        obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Set.ncard_eq_three.mp hcard.2
        have ha := hT (show a ∈ _ by simp)
        have hb := hT (show b ∈ _ by simp)
        have hc := hT (show c ∈ _ by simp)
        rcases disc_region_incident_two hS hprop he ha.1 hb.1 hc.1 ha.2 hb.2 hc.2 with h | h | h
        · exact hab h
        · exact hac h
        · exact hbc h
      refine (h₁.union h₂).subset fun r hr => ?_
      rcases disc_edge_incident_or_disjoint hS hprop he hr with h | h
      · exact Or.inr ⟨hr, h⟩
      · exact Or.inl (region_deleteEdge_of_not_incident he hr h)
    · have hU : Γ.U = Γ.V := by
        rw [Γ.U_eq, not_nonempty_iff_eq_empty.mp hE]
        simp
      have hc : IsPreconnected (univ \ Γ.U) := by
        rw [hU]
        exact disc_isPreconnected_sdiff_finite hS isOpen_univ isPreconnected_univ Γ.finite_V
      refine Set.Subsingleton.finite fun r₁ h₁ r₂ h₂ => ?_
      obtain ⟨x, hx⟩ := region_nonempty h₁
      obtain ⟨y, hy⟩ := region_nonempty h₂
      refine region_eq_of_mem h₁ h₂ (subset_region h₁ hc ?_ ⟨mem_univ _, region_subset h₁ hx⟩ hx
        ⟨mem_univ _, region_subset h₂ hy⟩) hy
      exact disjoint_left.mpr fun q hq => hq.2
theorem disc_region_ncard_le_of_isSubdrawing (hS : IsClosedDiscSpace S) {Γ Γ' : Drawing S}
    (hprop : Γ.IsProper) (hsub : Γ'.IsSubdrawing Γ) :
    Γ'.R.ncard ≤ Γ.R.ncard := by
  classical
  have : LocallyPathConnectedSpace S := locallyPathConnectedSpace_of_isClosedDiscSpace hS
  have hfin : Γ.R.Finite := disc_finite_R hS Γ hprop
  let f : Set S → Set S := fun r =>
    if hr : r.Nonempty then connectedComponentIn (univ \ Γ'.U) hr.some else ∅
  have hf_surj : Γ'.R ⊆ f '' Γ.R := by
    intro r' hr'
    obtain ⟨z, hz, hzU⟩ := disc_exists_notMem_U hS hprop (region_isOpen hr') (region_nonempty hr')
    obtain ⟨r, hr, hzr⟩ := exists_region_of_notMem hzU
    refine ⟨r, hr, ?_⟩
    have hr_ne : r.Nonempty := ⟨z, hzr⟩
    dsimp only [f]
    simp only [hr_ne, ↓reduceDIte]
    have hsub_r : r ⊆ r' := subset_region hr' (region_isPreconnected hr)
      (disjoint_left.mpr fun y hy h => region_subset hr hy (hsub.U_subset h)) hzr hz
    have hx_r' : hr_ne.some ∈ r' := hsub_r hr_ne.some_mem
    obtain ⟨x₀, -, rfl⟩ := (mem_R_iff Γ').mp hr'
    exact (connectedComponentIn_eq hx_r').symm
  exact (Set.ncard_le_ncard hf_surj (hfin.image f)).trans (Set.ncard_image_le hfin)
theorem IsClosedDiscSpace.isClosedDisc_univ (hS : IsClosedDiscSpace S) :
    IsClosedDisc (univ : Set S) := by
  obtain ⟨φ⟩ := hS
  exact ⟨φ.trans (Homeomorph.Set.univ S).symm⟩
theorem discBd_univ (S : Type) [TopologicalSpace S] :
    discBd (univ : Set S) = bd S :=
  image_bd_homeomorph (Homeomorph.Set.univ S)
theorem IsClosedDiscSpace.isOArc_bd (hS : IsClosedDiscSpace S) : IsOArc (bd S) := by
  rw [← discBd_univ]
  exact hS.isClosedDisc_univ.isOArc_discBd
theorem isDualPointSet_symm {C V U : Set S} (hC : IsOArc C) (hV : V.Finite) (hV_sub : V ⊆ C)
    (hU : IsDualPointSet C V U) : IsDualPointSet C U V := by
  obtain ⟨φ⟩ := hC
  have hU_sub : U ⊆ C := (isDualPointSet_subset_diff hU).trans sdiff_subset
  have hV_eq : oArcMap φ '' (oArcMap φ ⁻¹' V) = V :=
    image_preimage_eq_of_subset (hV_sub.trans (range_oArcMap φ).symm.subset)
  have hU_eq : oArcMap φ '' (oArcMap φ ⁻¹' U) = U :=
    image_preimage_eq_of_subset (hU_sub.trans (range_oArcMap φ).symm.subset)
  have hV₀ : (oArcMap φ ⁻¹' V).Finite :=
    Finite.of_finite_image (by rwa [hV_eq]) (injective_oArcMap φ).injOn
  rw [← hV_eq, ← hU_eq, isDualPointSet_oArcMap_iff] at hU ⊢
  exact isDualPointSet_univ_symm hV₀ hU
theorem exists_edge_param_isLink [T2Space S] (Γ : Drawing S) {e : Set S} (he : e ∈ Γ.E) :
    ∃ γ : unitInterval → S, Continuous γ ∧ γ 0 ∈ Γ.V ∧ γ 1 ∈ Γ.V ∧
      InjOn γ (Ioo 0 1) ∧ γ '' Ioo 0 1 = e ∧ closure e = range γ ∧
      Γ.toGraph.IsLink e (γ 0) (γ 1) := by
  obtain ⟨γ, hγ, h0, h1, hinj, himg⟩ := exists_edge_param Γ he
  have hrange : range γ = e ∪ {γ 0, γ 1} := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      by_cases ht0 : t = 0
      · subst ht0; exact Or.inr (Or.inl rfl)
      · by_cases ht1 : t = 1
        · subst ht1; exact Or.inr (Or.inr rfl)
        · left
          rw [← himg]
          exact ⟨t, ⟨unitInterval.pos_iff_ne_zero.mpr ht0,
            unitInterval.lt_one_iff_ne_one.mpr ht1⟩, rfl⟩
    · rintro (hxe | rfl | rfl)
      · rw [← himg] at hxe
        obtain ⟨t, -, rfl⟩ := hxe
        exact mem_range_self t
      · exact mem_range_self 0
      · exact mem_range_self 1
  have hcl : closure e = range γ := by
    refine Subset.antisymm ?_ ?_
    · refine closure_minimal ?_ (isCompact_range hγ).isClosed
      rw [hrange]
      exact subset_union_left
    · rintro _ ⟨t, rfl⟩
      have ht_cl : t ∈ closure (Ioo (0 : unitInterval) 1) := by
        rw [closure_Ioo (zero_ne_one : (0 : unitInterval) ≠ 1)]
        exact ⟨unitInterval.nonneg t, unitInterval.le_one t⟩
      rw [← himg]
      exact image_closure_subset_closure_image hγ ⟨t, ht_cl, rfl⟩
  refine ⟨γ, hγ, h0, h1, hinj, himg, hcl, he, h0, h1, ?_⟩
  rw [hcl, hrange]
  ext x
  simp only [mem_inter_iff, mem_union, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hxe | rfl | rfl, hxV⟩
    · exact ((he.2.1 hxe).2 hxV).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), h0⟩
    · exact ⟨Or.inr (Or.inr rfl), h1⟩
theorem IsDiscDualDrawing.disjoint_V_dual_U {G G_dual : Drawing S}
    (hDual : IsDiscDualDrawing G G_dual) : Disjoint G.V G_dual.U := by
  refine disjoint_left.mpr fun v hv hvU => ?_
  by_cases hvVd : v ∈ G_dual.V
  · obtain ⟨r, hr, hvr⟩ := hDual.2.2.2.1 v hvVd
    exact region_subset hr hvr (G.V_subset_U hv)
  · obtain ⟨e', he', hve'⟩ := G_dual.exists_edge_of_mem hvU hvVd
    obtain ⟨edgeEquiv, hedge⟩ := hDual.2.2.2.2.2.2
    let e := edgeEquiv.symm ⟨e', he'⟩
    have he_eq : (edgeEquiv e).1 = e' := congrArg Subtype.val (edgeEquiv.apply_symm_apply ⟨e', he'⟩)
    have hmem : v ∈ (edgeEquiv e).1 ∩ G.U := ⟨he_eq ▸ hve', G.V_subset_U hv⟩
    rw [(hedge e).1] at hmem
    exact (e.2.2.1 hmem.2).2 hv
theorem IsDiscDualDrawing.V_inter_dual_V_eq_empty {G G_dual : Drawing S}
    (hDual : IsDiscDualDrawing G G_dual) : G.V ∩ G_dual.V = ∅ := by
  ext v
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro hv hvVd
  exact disjoint_left.mp hDual.disjoint_V_dual_U hv (G_dual.V_subset_U hvVd)
theorem IsDiscDualDrawing.connectedComponentIn_mem_dual_R {G G_dual : Drawing S}
    (hDual : IsDiscDualDrawing G G_dual) {v : S} (hv : v ∈ G.V) :
    connectedComponentIn (univ \ G_dual.U) v ∈ G_dual.R ∧
      v ∈ connectedComponentIn (univ \ G_dual.U) v := by
  have hv_compl : v ∈ univ \ G_dual.U :=
    ⟨mem_univ v, disjoint_left.mp hDual.disjoint_V_dual_U hv⟩
  exact ⟨⟨v, hv_compl, rfl⟩, mem_connectedComponentIn hv_compl⟩
theorem IsDiscDualDrawing.edge_half_regions (hS : IsClosedDiscSpace S) {G G_dual : Drawing S}
    (hDual : IsDiscDualDrawing G G_dual) {e e' : Set S} (he : e ∈ G.E) (he' : e' ∈ G_dual.E)
    (he2 : e ∩ G_dual.U = e ∩ e') (he3 : (e' ∩ e).ncard = 1)
    (he4 : ∀ r' ∈ G_dual.R, G_dual.EdgeRegionIncident e' r' → (r' ∩ e).Nonempty) :
    (∃ u ∈ G.V, ∃ v ∈ G.V,
      G.toGraph.IsLink e u v ∧
      e \ G_dual.U ⊆ connectedComponentIn (univ \ G_dual.U) u ∪
        connectedComponentIn (univ \ G_dual.U) v ∧
      G_dual.EdgeRegionIncident e' (connectedComponentIn (univ \ G_dual.U) u) ∧
      G_dual.EdgeRegionIncident e' (connectedComponentIn (univ \ G_dual.U) v) ∧
      ∀ r' ∈ G_dual.R, G_dual.EdgeRegionIncident e' r' →
        r' = connectedComponentIn (univ \ G_dual.U) u ∨
        r' = connectedComponentIn (univ \ G_dual.U) v) ∧
    (∀ r₁' ∈ G_dual.R, ∀ r₂' ∈ G_dual.R, ∀ v₁ ∈ r₁' ∩ G.V, ∀ v₂ ∈ r₂' ∩ G.V,
      G.toGraph.IsLink e v₁ v₂ ↔
        G_dual.EdgeRegionIncident e' r₁' ∧ G_dual.EdgeRegionIncident e' r₂' ∧
        ∀ r' ∈ G_dual.R, G_dual.EdgeRegionIncident e' r' → r' = r₁' ∨ r' = r₂') := by
  have : T2Space S := t2Space_of_isClosedDiscSpace hS
  have : LocallyPathConnectedSpace S := locallyPathConnectedSpace_of_isClosedDiscSpace hS
  obtain ⟨γ, hγ, h0, h1, hinj, himg, _, hlink⟩ := exists_edge_param_isLink G he
  obtain ⟨p, hp_eq⟩ := ncard_eq_one.mp he3
  have hp_mem : p ∈ e' ∩ e := by rw [hp_eq]; exact mem_singleton p
  have hp_e' : p ∈ e' := hp_mem.1
  have hp_e : p ∈ e := hp_mem.2
  have he_GdU : e ∩ G_dual.U = {p} := by rw [he2, inter_comm, hp_eq]
  rw [← himg] at hp_e
  obtain ⟨t₀, ht₀, rfl⟩ := hp_e
  let u := γ 0
  let v := γ 1
  have hIco_sub : γ '' Ico 0 t₀ ⊆ univ \ G_dual.U := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨mem_univ _, fun htU => ?_⟩
    by_cases ht0 : t = 0
    · subst ht0
      exact disjoint_left.mp hDual.disjoint_V_dual_U h0 htU
    · have ht_Ioo : t ∈ Ioo (0 : unitInterval) 1 :=
        ⟨unitInterval.pos_iff_ne_zero.mpr ht0, ht.2.trans ht₀.2⟩
      have hmem : γ t ∈ e ∩ G_dual.U := ⟨himg ▸ mem_image_of_mem γ ht_Ioo, htU⟩
      rw [he_GdU, mem_singleton_iff] at hmem
      exact ht.2.ne (hinj ht_Ioo ht₀ hmem)
  have hIco_comp : γ '' Ico 0 t₀ ⊆ connectedComponentIn (univ \ G_dual.U) u :=
    (isPreconnected_Ico.image γ hγ.continuousOn).subset_connectedComponentIn
      ⟨0, left_mem_Ico.mpr ht₀.1, rfl⟩ hIco_sub
  have hp_cl_u : γ t₀ ∈ closure (connectedComponentIn (univ \ G_dual.U) u) :=
    closure_mono hIco_comp (image_closure_subset_closure_image hγ
      ⟨t₀, by rw [closure_Ico ht₀.1.ne]; exact ⟨ht₀.1.le, le_rfl⟩, rfl⟩)
  have hinc_u : G_dual.EdgeRegionIncident e' (connectedComponentIn (univ \ G_dual.U) u) :=
    ⟨he', (hDual.connectedComponentIn_mem_dual_R h0).1, γ t₀, hp_e', hp_cl_u⟩
  have hIoc_sub : γ '' Ioc t₀ 1 ⊆ univ \ G_dual.U := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨mem_univ _, fun htU => ?_⟩
    by_cases ht1 : t = 1
    · subst ht1
      exact disjoint_left.mp hDual.disjoint_V_dual_U h1 htU
    · have ht_Ioo : t ∈ Ioo (0 : unitInterval) 1 :=
        ⟨ht₀.1.trans ht.1, unitInterval.lt_one_iff_ne_one.mpr ht1⟩
      have hmem : γ t ∈ e ∩ G_dual.U := ⟨himg ▸ mem_image_of_mem γ ht_Ioo, htU⟩
      rw [he_GdU, mem_singleton_iff] at hmem
      exact ht.1.ne' (hinj ht_Ioo ht₀ hmem)
  have hIoc_comp : γ '' Ioc t₀ 1 ⊆ connectedComponentIn (univ \ G_dual.U) v :=
    (isPreconnected_Ioc.image γ hγ.continuousOn).subset_connectedComponentIn
      ⟨1, right_mem_Ioc.mpr ht₀.2, rfl⟩ hIoc_sub
  have hp_cl_v : γ t₀ ∈ closure (connectedComponentIn (univ \ G_dual.U) v) :=
    closure_mono hIoc_comp (image_closure_subset_closure_image hγ
      ⟨t₀, by rw [closure_Ioc ht₀.2.ne]; exact ⟨le_rfl, ht₀.2.le⟩, rfl⟩)
  have hinc_v : G_dual.EdgeRegionIncident e' (connectedComponentIn (univ \ G_dual.U) v) :=
    ⟨he', (hDual.connectedComponentIn_mem_dual_R h1).1, γ t₀, hp_e', hp_cl_v⟩
  have he_diff_sub : e \ G_dual.U ⊆
      connectedComponentIn (univ \ G_dual.U) u ∪ connectedComponentIn (univ \ G_dual.U) v := by
    rintro x ⟨hxe, hxU⟩
    rw [← himg] at hxe
    obtain ⟨t, ht, rfl⟩ := hxe
    have hne : t ≠ t₀ := fun h => hxU (h ▸ (he'.2.1 hp_e').1)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl (hIco_comp ⟨t, ⟨unitInterval.nonneg t, hlt⟩, rfl⟩)
    · exact Or.inr (hIoc_comp ⟨t, ⟨hgt, unitInterval.le_one t⟩, rfl⟩)
  have hall_r' : ∀ r' ∈ G_dual.R, G_dual.EdgeRegionIncident e' r' →
      r' = connectedComponentIn (univ \ G_dual.U) u ∨
      r' = connectedComponentIn (univ \ G_dual.U) v := by
    intro r' hr' hinc
    obtain ⟨x, hx_r', hx_e⟩ := he4 r' hr' hinc
    have hx_diff : x ∈ e \ G_dual.U := ⟨hx_e, region_subset hr' hx_r'⟩
    rcases he_diff_sub hx_diff with hxu | hxv
    · exact Or.inl (region_eq_of_mem hr' (hDual.connectedComponentIn_mem_dual_R h0).1 hx_r' hxu)
    · exact Or.inr (region_eq_of_mem hr' (hDual.connectedComponentIn_mem_dual_R h1).1 hx_r' hxv)
  refine ⟨⟨u, h0, v, h1, hlink, he_diff_sub, hinc_u, hinc_v, hall_r'⟩, ?_⟩
  intro r₁' hr₁' r₂' hr₂' v₁ hv₁ v₂ hv₂
  have hr₁_eq : r₁' = connectedComponentIn (univ \ G_dual.U) v₁ := by
    obtain ⟨z, -, rfl⟩ := (mem_R_iff G_dual).mp hr₁'
    exact connectedComponentIn_eq hv₁.1
  have hr₂_eq : r₂' = connectedComponentIn (univ \ G_dual.U) v₂ := by
    obtain ⟨z, -, rfl⟩ := (mem_R_iff G_dual).mp hr₂'
    exact connectedComponentIn_eq hv₂.1
  constructor
  · intro hlink'
    have hpair : ({v₁, v₂} : Set S) = {u, v} := hlink'.2.2.2.symm.trans hlink.2.2.2
    have hv₁_mem : v₁ = u ∨ v₁ = v := by
      have : v₁ ∈ ({v₁, v₂} : Set S) := mem_insert v₁ {v₂}
      rwa [hpair, mem_insert_iff, mem_singleton_iff] at this
    have hv₂_mem : v₂ = u ∨ v₂ = v := by
      have : v₂ ∈ ({v₁, v₂} : Set S) := mem_insert_of_mem v₁ (mem_singleton v₂)
      rwa [hpair, mem_insert_iff, mem_singleton_iff] at this
    have hu_mem : u = v₁ ∨ u = v₂ := by
      have : u ∈ ({u, v} : Set S) := mem_insert u {v}
      rwa [← hpair, mem_insert_iff, mem_singleton_iff] at this
    have hv_mem : v = v₁ ∨ v = v₂ := by
      have : v ∈ ({u, v} : Set S) := mem_insert_of_mem u (mem_singleton v)
      rwa [← hpair, mem_insert_iff, mem_singleton_iff] at this
    refine ⟨?_, ?_, fun r' hr' hinc => ?_⟩
    · rw [hr₁_eq]
      rcases hv₁_mem with rfl | rfl <;> assumption
    · rw [hr₂_eq]
      rcases hv₂_mem with rfl | rfl <;> assumption
    · rcases hall_r' r' hr' hinc with rfl | rfl
      · rcases hu_mem with rfl | rfl
        · exact Or.inl hr₁_eq.symm
        · exact Or.inr hr₂_eq.symm
      · rcases hv_mem with rfl | rfl
        · exact Or.inl hr₁_eq.symm
        · exact Or.inr hr₂_eq.symm
  · rintro ⟨hinc1, hinc2, hall⟩
    have hv₁_uv : v₁ = u ∨ v₁ = v := by
      rcases hall_r' r₁' hr₁' hinc1 with heq | heq
      · exact Or.inl (hDual.2.2.2.2.2.1 v₁ hv₁.2 u h0 (hr₁_eq.symm.trans heq))
      · exact Or.inr (hDual.2.2.2.2.2.1 v₁ hv₁.2 v h1 (hr₁_eq.symm.trans heq))
    have hv₂_uv : v₂ = u ∨ v₂ = v := by
      rcases hall_r' r₂' hr₂' hinc2 with heq | heq
      · exact Or.inl (hDual.2.2.2.2.2.1 v₂ hv₂.2 u h0 (hr₂_eq.symm.trans heq))
      · exact Or.inr (hDual.2.2.2.2.2.1 v₂ hv₂.2 v h1 (hr₂_eq.symm.trans heq))
    have hu_12 : u = v₁ ∨ u = v₂ := by
      rcases hall _ (hDual.connectedComponentIn_mem_dual_R h0).1 hinc_u with heq | heq
      · exact Or.inl (hDual.2.2.2.2.2.1 u h0 v₁ hv₁.2 (heq.trans hr₁_eq))
      · exact Or.inr (hDual.2.2.2.2.2.1 u h0 v₂ hv₂.2 (heq.trans hr₂_eq))
    have hv_12 : v = v₁ ∨ v = v₂ := by
      rcases hall _ (hDual.connectedComponentIn_mem_dual_R h1).1 hinc_v with heq | heq
      · exact Or.inl (hDual.2.2.2.2.2.1 v h1 v₁ hv₁.2 (heq.trans hr₁_eq))
      · exact Or.inr (hDual.2.2.2.2.2.1 v h1 v₂ hv₂.2 (heq.trans hr₂_eq))
    refine ⟨he, hv₁.2, hv₂.2, ?_⟩
    rw [hlink.2.2.2]
    ext x
    simp only [mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro (rfl | rfl)
      · exact hu_12
      · exact hv_12
    · rintro (rfl | rfl)
      · exact hv₁_uv
      · exact hv₂_uv
private theorem subset_of_isPreconnected_of_inter_open {A B : Set S}
    (hA : IsPreconnected A) (hB : IsOpen B) (hAB : (A ∩ B).Nonempty)
    (hfront : Disjoint A (closure B \ B)) : A ⊆ B := by
  intro x hx
  by_contra hxB
  by_cases hxcl : x ∈ closure B
  · exact disjoint_left.mp hfront hx ⟨hxcl, hxB⟩
  · obtain ⟨w, hwA, hwB, hwcl⟩ := hA B (closure B)ᶜ hB isClosed_closure.isOpen_compl
      (fun y hy => by
        by_cases hyB : y ∈ B
        · exact Or.inl hyB
        · exact Or.inr fun hycl => disjoint_left.mp hfront hy ⟨hycl, hyB⟩)
      hAB ⟨x, hx, hxcl⟩
    exact hwcl (subset_closure hwB)
private theorem closure_region_sdiff_subset_U [LocallyPathConnectedSpace S]
    {Γ : Drawing S} {r : Set S} (hr : r ∈ Γ.R) :
    closure r \ r ⊆ Γ.U := by
  rintro y ⟨hy_cl, hy_not_r⟩
  by_contra hyU
  obtain ⟨r', hr', hyr'⟩ := exists_region_of_notMem hyU
  obtain ⟨w, hwr', hwr⟩ := mem_closure_iff.mp hy_cl r' (region_isOpen hr') hyr'
  exact hy_not_r (region_eq_of_mem hr' hr hwr' hwr ▸ hyr')
theorem IsDiscDualDrawing.exists_unique_vertex_in_dual_region (hS : IsClosedDiscSpace S)
    {G G_dual : Drawing S} (hConn : IsGraphConnected G.toGraph)
    (hDual : IsDiscDualDrawing G G_dual) {r_dual : Set S} (hr_dual : r_dual ∈ G_dual.R) :
    ∃! v, v ∈ r_dual ∧ v ∈ G.V := by
  have : T2Space S := t2Space_of_isClosedDiscSpace hS
  have : LocallyPathConnectedSpace S := locallyPathConnectedSpace_of_isClosedDiscSpace hS
  obtain ⟨φ⟩ := hS
  have : ConnectedSpace ClosedUnitDisc :=
    Subtype.connectedSpace ((convex_closedBall (0 : EuclideanPlane) 1).isConnected
      ⟨0, by simp⟩)
  have : PreconnectedSpace S := (φ.surjective.connectedSpace φ.continuous).toPreconnectedSpace
  have hS : IsClosedDiscSpace S := ⟨φ⟩
  have huniq : ∀ v₁ v₂, v₁ ∈ r_dual ∧ v₁ ∈ G.V → v₂ ∈ r_dual ∧ v₂ ∈ G.V → v₁ = v₂ := by
    rintro v₁ v₂ ⟨hv₁_r, hv₁_V⟩ ⟨hv₂_r, hv₂_V⟩
    obtain ⟨z, -, rfl⟩ := (mem_R_iff G_dual).mp hr_dual
    have h1 : connectedComponentIn (univ \ G_dual.U) v₁ = connectedComponentIn (univ \ G_dual.U) z :=
      (connectedComponentIn_eq hv₁_r).symm
    have h2 : connectedComponentIn (univ \ G_dual.U) v₂ = connectedComponentIn (univ \ G_dual.U) z :=
      (connectedComponentIn_eq hv₂_r).symm
    exact hDual.2.2.2.2.2.1 v₁ hv₁_V v₂ hv₂_V (h1.trans h2.symm)
  by_cases hex : ∃ e' ∈ G_dual.E, G_dual.EdgeRegionIncident e' r_dual
  · obtain ⟨e', he', hinc⟩ := hex
    obtain ⟨edgeEquiv, hedge⟩ := hDual.2.2.2.2.2.2
    let e := edgeEquiv.symm ⟨e', he'⟩
    have he_eq : (edgeEquiv e).1 = e' := congrArg Subtype.val (edgeEquiv.apply_symm_apply ⟨e', he'⟩)
    obtain ⟨he1, he2, he3, he4, _⟩ := hedge e
    rw [he_eq] at he1 he2 he3 he4
    obtain ⟨⟨u, hu, v, hv, _, _, _, _, hall⟩, _⟩ :=
      hDual.edge_half_regions hS e.2 he' he2 he3 he4
    rcases hall r_dual hr_dual hinc with rfl | rfl
    · exact ⟨u, ⟨(hDual.connectedComponentIn_mem_dual_R hu).2, hu⟩,
        fun y hy => huniq y u hy ⟨(hDual.connectedComponentIn_mem_dual_R hu).2, hu⟩⟩
    · exact ⟨v, ⟨(hDual.connectedComponentIn_mem_dual_R hv).2, hv⟩,
        fun y hy => huniq y v hy ⟨(hDual.connectedComponentIn_mem_dual_R hv).2, hv⟩⟩
  · have hsub_all : univ \ G_dual.V ⊆ r_dual := by
      refine subset_of_isPreconnected_of_inter_open
        (disc_isPreconnected_sdiff_finite hS isOpen_univ isPreconnected_univ G_dual.finite_V)
        (region_isOpen hr_dual) ?_ ?_
      · obtain ⟨x₀, hx₀⟩ := region_nonempty hr_dual
        exact ⟨x₀, ⟨mem_univ x₀, fun hxV => region_subset hr_dual hx₀ (G_dual.V_subset_U hxV)⟩, hx₀⟩
      · refine disjoint_left.mpr fun y hy hfront => ?_
        have hyU : y ∈ G_dual.U := closure_region_sdiff_subset_U hr_dual hfront
        obtain ⟨e', he', hye'⟩ := G_dual.exists_edge_of_mem hyU hy.2
        exact hex ⟨e', he', he', hr_dual, y, hye', hfront.1⟩
    obtain ⟨v₀, hv₀⟩ := hConn.1
    have hv₀_r : v₀ ∈ r_dual := hsub_all ⟨mem_univ v₀,
      fun hvVd => disjoint_left.mp hDual.disjoint_V_dual_U hv₀ (G_dual.V_subset_U hvVd)⟩
    exact ⟨v₀, ⟨hv₀_r, hv₀⟩, fun y hy => huniq y v₀ hy ⟨hv₀_r, hv₀⟩⟩
theorem IsDiscDualDrawing.symm_of_connected (hS : IsClosedDiscSpace S) {G G_dual : Drawing S}
    (hConn : IsGraphConnected G.toGraph) (hDual : IsDiscDualDrawing G G_dual) :
    IsDiscDualDrawing G_dual G := by
  have : T2Space S := t2Space_of_isClosedDiscSpace hS
  have : LocallyPathConnectedSpace S := locallyPathConnectedSpace_of_isClosedDiscSpace hS
  obtain ⟨edgeEquiv, hedge⟩ := hDual.2.2.2.2.2.2
  refine ⟨hDual.2.1, hDual.1,
    fun r_dual hr_dual => hDual.exists_unique_vertex_in_dual_region hS hConn hr_dual,
    fun v hv => ⟨_, (hDual.connectedComponentIn_mem_dual_R hv).1,
      (hDual.connectedComponentIn_mem_dual_R hv).2⟩,
    isDualPointSet_symm hS.isOArc_bd (G.finite_V.subset inter_subset_left)
      inter_subset_right hDual.2.2.2.2.1,
    ?_, edgeEquiv.symm, ?_⟩
  · intro w₁ hw₁ w₂ hw₂ heq
    obtain ⟨r₁, hr₁, hw₁_r⟩ := hDual.2.2.2.1 w₁ hw₁
    obtain ⟨r₂, hr₂, hw₂_r⟩ := hDual.2.2.2.1 w₂ hw₂
    have hr₁_eq : r₁ = connectedComponentIn (univ \ G.U) w₁ := by
      obtain ⟨z, -, rfl⟩ := (mem_R_iff G).mp hr₁
      exact connectedComponentIn_eq hw₁_r
    have hr₂_eq : r₂ = connectedComponentIn (univ \ G.U) w₂ := by
      obtain ⟨z, -, rfl⟩ := (mem_R_iff G).mp hr₂
      exact connectedComponentIn_eq hw₂_r
    have hw₂_r₁ : w₂ ∈ r₁ := by
      rw [hr₁_eq, heq, ← hr₂_eq]
      exact hw₂_r
    exact (hDual.2.2.1 r₁ hr₁).unique ⟨hw₁_r, hw₁⟩ ⟨hw₂_r₁, hw₂⟩
  · intro e'
    let e := edgeEquiv.symm e'
    have he_eq : edgeEquiv e = e' := edgeEquiv.apply_symm_apply e'
    obtain ⟨he1, he2, he3, he4, he5⟩ := hedge e
    rw [he_eq] at he1 he2 he3 he4 he5
    refine ⟨he2, he1, by rw [inter_comm, he3], ?_,
      (hDual.edge_half_regions hS e.2 e'.2 he2 he3 he4).2⟩
    intro r hr hinc
    obtain ⟨γ', hγ', h0', h1', _, _, hcl', hlink'⟩ := exists_edge_param_isLink G_dual e'.2
    obtain ⟨r₁, hr₁, hw₁⟩ := hDual.2.2.2.1 (γ' 0) h0'
    obtain ⟨r₂, hr₂, hw₂⟩ := hDual.2.2.2.1 (γ' 1) h1'
    have hall := ((he5 r₁ hr₁ r₂ hr₂ (γ' 0) ⟨hw₁, h0'⟩ (γ' 1) ⟨hw₂, h1'⟩).mp hlink').2.2
    rcases hall r hr hinc with hr_eq | hr_eq
    · subst hr_eq
      have h0_cl : γ' 0 ∈ closure e'.1 := by rw [hcl']; exact mem_range_self 0
      exact mem_closure_iff.mp h0_cl r (region_isOpen hr) hw₁
    · subst hr_eq
      have h1_cl : γ' 1 ∈ closure e'.1 := by rw [hcl']; exact mem_range_self 1
      exact mem_closure_iff.mp h1_cl r (region_isOpen hr) hw₂
theorem IsDiscDualDrawing.mem_closure_region_of_mem_closure_dual (hS : IsClosedDiscSpace S)
    {G G_dual : Drawing S} (hDual : IsDiscDualDrawing G G_dual)
    {v : S} (hv : v ∈ G.V) {r : Set S} (hr : r ∈ G.R) {w : S} (hw : w ∈ r ∩ G_dual.V)
    {r_dual : Set S} (hr_dual : r_dual ∈ G_dual.R) (hv_rd : v ∈ r_dual)
    (hw_cl : w ∈ closure r_dual) : v ∈ closure r := by
  have : T2Space S := t2Space_of_isClosedDiscSpace hS
  have : LocallyPathConnectedSpace S := locallyPathConnectedSpace_of_isClosedDiscSpace hS
  have h_inter : (r_dual ∩ r).Nonempty := by
    rw [inter_comm]
    exact mem_closure_iff.mp hw_cl r (region_isOpen hr) hw.1
  have h_not_sub : ¬ (r_dual ⊆ r) := fun hsub =>
    region_subset hr (hsub hv_rd) (G.V_subset_U hv)
  have h_not_disj : ¬ Disjoint r_dual (closure r \ r) := fun hdisj =>
    h_not_sub (subset_of_isPreconnected_of_inter_open (region_isPreconnected hr_dual)
      (region_isOpen hr) h_inter hdisj)
  rw [not_disjoint_iff] at h_not_disj
  obtain ⟨z, hz_rd, hz_cl, hz_not_r⟩ := h_not_disj
  have hz_U : z ∈ G.U := closure_region_sdiff_subset_U hr ⟨hz_cl, hz_not_r⟩
  have hrd_eq : r_dual = connectedComponentIn (univ \ G_dual.U) v := by
    obtain ⟨x₀, -, rfl⟩ := (mem_R_iff G_dual).mp hr_dual
    exact connectedComponentIn_eq hv_rd
  by_cases hzV : z ∈ G.V
  · have hzv : z = v := by
      have hz_eq : r_dual = connectedComponentIn (univ \ G_dual.U) z := by
        obtain ⟨x₀, -, rfl⟩ := (mem_R_iff G_dual).mp hr_dual
        exact connectedComponentIn_eq hz_rd
      exact hDual.2.2.2.2.2.1 z hzV v hv (hz_eq.symm.trans hrd_eq)
    exact hzv ▸ hz_cl
  · obtain ⟨e₀, he₀, hze₀⟩ := G.exists_edge_of_mem hz_U hzV
    have he₀_inc : e₀ ⊆ closure r :=
      disc_edge_subset_closure_of_incident hS hDual.1 he₀ hr ⟨z, hze₀, hz_cl⟩
    obtain ⟨edgeEquiv, hedge⟩ := hDual.2.2.2.2.2.2
    let e : G.E := ⟨e₀, he₀⟩
    obtain ⟨_, he2, he3, he4, _⟩ := hedge e
    obtain ⟨⟨u₁, hu₁, u₂, hu₂, hlink, he_diff, _, _, _⟩, _⟩ :=
      hDual.edge_half_regions hS he₀ (edgeEquiv e).2 he2 he3 he4
    have hz_diff : z ∈ e₀ \ G_dual.U := ⟨hze₀, region_subset hr_dual hz_rd⟩
    rcases he_diff hz_diff with hzu₁ | hzu₂
    · have h_eq : r_dual = connectedComponentIn (univ \ G_dual.U) u₁ :=
        region_eq_of_mem hr_dual (hDual.connectedComponentIn_mem_dual_R hu₁).1 hz_rd hzu₁
      have hvu₁ : v = u₁ := hDual.2.2.2.2.2.1 v hv u₁ hu₁ (hrd_eq.symm.trans h_eq)
      have hu₁_cl : u₁ ∈ closure e₀ := by
        have : u₁ ∈ closure e₀ ∩ G.V := by rw [hlink.2.2.2]; exact mem_insert u₁ {u₂}
        exact this.1
      simpa only [closure_closure] using closure_mono he₀_inc (hvu₁ ▸ hu₁_cl)
    · have h_eq : r_dual = connectedComponentIn (univ \ G_dual.U) u₂ :=
        region_eq_of_mem hr_dual (hDual.connectedComponentIn_mem_dual_R hu₂).1 hz_rd hzu₂
      have hvu₂ : v = u₂ := hDual.2.2.2.2.2.1 v hv u₂ hu₂ (hrd_eq.symm.trans h_eq)
      have hu₂_cl : u₂ ∈ closure e₀ := by
        have : u₂ ∈ closure e₀ ∩ G.V := by rw [hlink.2.2.2]; exact mem_insert_of_mem u₁ rfl
        exact this.1
      simpa only [closure_closure] using closure_mono he₀_inc (hvu₂ ▸ hu₂_cl)
theorem IsDiscDualDrawing.to_pair (hS : IsClosedDiscSpace S) {G G_dual : Drawing S}
    (hConn : IsGraphConnected G.toGraph) (hDual : IsDiscDualDrawing G G_dual) :
    IsDiscDualDrawingPair G G_dual := by
  have hSymm := hDual.symm_of_connected hS hConn
  obtain ⟨edgeEquiv, hedge⟩ := hDual.2.2.2.2.2.2
  refine ⟨hDual.1, hDual.2.1, hDual.V_inter_dual_V_eq_empty,
    hDual.2.2.1, hDual.2.2.2.1,
    hSymm.2.2.1, hSymm.2.2.2.1,
    ?_, hDual.2.2.2.2.1, hSymm.2.2.2.2.1, edgeEquiv, ?_⟩
  · intro v hv r hr w hw r_dual hr_dual hv_rd
    exact ⟨fun hv_cl => hSymm.mem_closure_region_of_mem_closure_dual hS hw.2 hr_dual
      ⟨hv_rd, hv⟩ hr hw.1 hv_cl,
      fun hw_cl => hDual.mem_closure_region_of_mem_closure_dual hS hv hr hw hr_dual hv_rd hw_cl⟩
  · intro e
    obtain ⟨he1, he2, he3, he4, he5⟩ := hedge e
    exact ⟨he1, he2, he3, he5, (hDual.edge_half_regions hS e.2 (edgeEquiv e).2 he2 he3 he4).2⟩
theorem IsDiscDualDrawingPair.symm {G G_dual : Drawing S}
    (h : IsDiscDualDrawingPair G G_dual) : IsDiscDualDrawingPair G_dual G := by
  rcases h with ⟨hG_prop, hGd_prop, hV_disj, hR_uniq, hVd_R, hRd_uniq, hV_Rd,
    hinc, hU1, hU2, edgeEquiv, hedge⟩
  refine ⟨hGd_prop, hG_prop, by rw [inter_comm, hV_disj],
    hRd_uniq, hV_Rd, hR_uniq, hVd_R, ?_, hU2, hU1, edgeEquiv.symm, ?_⟩
  · intro w hw r_dual hr_dual v hv r hr hw_r
    exact (hinc v hv.2 r hr w ⟨hw_r, hw⟩ r_dual hr_dual hv.1).symm
  · intro e'
    let e := edgeEquiv.symm e'
    have he' : edgeEquiv e = e' := edgeEquiv.apply_symm_apply e'
    obtain ⟨h1, h2, h3, h4, h5⟩ := hedge e
    rw [he'] at h1 h2 h3 h4 h5
    refine ⟨h2, h1, by rw [inter_comm, h3], h5, h4⟩
end GraphMinor.GM06
end
section
namespace GraphMinor.Surface.GraphWalk
open Set Graph

variable {α : Type} {β : Type} {G H : Graph α β}
def mono {u v : α} (hle : H ≤ G) : GraphWalk H u v → GraphWalk G u v
  | .nil hv => .nil (hle.vertexSet_mono hv)
  | .cons h rest => .cons (h.mono hle) (rest.mono hle)
@[simp]
theorem support_mono {u v : α} (hle : H ≤ G) (W : GraphWalk H u v) :
    (W.mono hle).support = W.support := by
  induction W with
  | nil _ => rfl
  | cons _ _ ih => simp [mono, support, ih]
@[simp]
theorem edges_mono {u v : α} (hle : H ≤ G) (W : GraphWalk H u v) :
    (W.mono hle).edges = W.edges := by
  induction W with
  | nil _ => rfl
  | cons _ _ ih => simp [mono, edges, ih]
@[simp]
theorem length_mono {u v : α} (hle : H ≤ G) (W : GraphWalk H u v) :
    (W.mono hle).length = W.length := by
  simp [length]
theorem isSimpleClosed_mono {u : α} {hle : H ≤ G} {W : GraphWalk H u u}
    (hW : W.IsSimpleClosed) : (W.mono hle).IsSimpleClosed :=
  ⟨by simpa using hW.1, by simpa using hW.2⟩
def toInduce {u v : α} {X : Set α} (W : GraphWalk G u v)
    (hX : ∀ x ∈ W.support, x ∈ X) : GraphWalk (G.induce X) u v :=
  match W with
  | .nil _ => .nil (hX u (by simp [support]))
  | .cons h rest =>
    have hu : u ∈ X := hX u (by simp [support])
    have hv : _ ∈ X := by
      apply hX
      cases rest <;> simp [support]
    .cons ⟨h, hu, hv⟩ (rest.toInduce fun x hx => hX x (by simp [support, hx]))
end GraphMinor.Surface.GraphWalk
namespace GraphMinor.GM06
open Set Function Topology Graph GraphMinor.Surface

theorem isGraphForest_of_le {α : Type} {β : Type} {H G : Graph α β}
    (hle : H ≤ G) (hG : IsGraphForest G) : IsGraphForest H := by
  intro u W hW
  rw [← W.length_mono hle]
  exact hG u (W.mono hle) (W.isSimpleClosed_mono hW)
def reachSet {α : Type} {β : Type} (G : Graph α β) (x : α) : Set α :=
  {y ∈ V(G) | Nonempty (GraphWalk G x y)}
def compOf {α : Type} {β : Type} (G : Graph α β) (x : α) : Graph α β :=
  G.induce (reachSet G x)
theorem reachSet_subset {α : Type} {β : Type} (G : Graph α β) (x : α) :
    reachSet G x ⊆ V(G) :=
  fun _ hy => hy.1
theorem compOf_le {α : Type} {β : Type} (G : Graph α β) (x : α) :
    compOf G x ≤ G :=
  G.induce_le (reachSet_subset G x)
theorem self_mem_reachSet {α : Type} {β : Type} {G : Graph α β} {x : α} (hx : x ∈ V(G)) :
    x ∈ reachSet G x :=
  ⟨hx, ⟨.nil hx⟩⟩
theorem reachSet_step {α : Type} {β : Type} {G : Graph α β} {x u v : α} {e : β}
    (hu : u ∈ reachSet G x) (hlink : G.IsLink e u v) : v ∈ reachSet G x := by
  obtain ⟨_, ⟨W⟩⟩ := hu
  exact ⟨hlink.right_mem, ⟨W.append (.cons hlink (.nil hlink.right_mem))⟩⟩
theorem walk_support_subset_reachSet {α : Type} {β : Type} {G : Graph α β} {x u v : α}
    (hu : u ∈ reachSet G x) (W : GraphWalk G u v) :
    ∀ z ∈ W.support, z ∈ reachSet G x := by
  induction W with
  | nil _ =>
    intro z hz
    simp only [GraphWalk.support, List.mem_singleton] at hz
    exact hz ▸ hu
  | cons h rest ih =>
    intro z hz
    simp only [GraphWalk.support, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hu
    · exact ih (reachSet_step hu h) z hz
theorem isGraphConnected_compOf {α : Type} {β : Type} {G : Graph α β} {x : α}
    (hx : x ∈ V(G)) : IsGraphConnected (compOf G x) := by
  refine ⟨⟨x, self_mem_reachSet hx⟩, fun u hu v hv => ?_⟩
  rcases hu with ⟨huG, ⟨Wxu⟩⟩
  rcases hv with ⟨_, ⟨Wxv⟩⟩
  let Wuv : GraphWalk G u v := Wxu.reverse.append Wxv
  have hu' : u ∈ reachSet G x := ⟨huG, ⟨Wxu⟩⟩
  exact ⟨Wuv.toInduce (walk_support_subset_reachSet hu' Wuv)⟩
theorem le_compOf_of_isGraphConnected {α : Type} {β : Type} {G C : Graph α β} {x : α}
    (hCG : C ≤ G) (hConn : IsGraphConnected C) (hx : x ∈ V(C)) :
    C ≤ compOf G x := by
  have hsub : V(C) ⊆ reachSet G x := by
    intro y hy
    obtain ⟨W⟩ := hConn.2 x hx y hy
    exact ⟨hCG.vertexSet_mono hy, ⟨W.mono hCG⟩⟩
  refine ⟨hsub, fun e u v hlink => ?_⟩
  exact ⟨hlink.mono hCG, hsub hlink.left_mem, hsub hlink.right_mem⟩
theorem isGraphComponent_compOf {α : Type} {β : Type} {G : Graph α β} {x : α}
    (hx : x ∈ V(G)) : IsGraphComponent (compOf G x) G := by
  refine ⟨compOf_le G x, isGraphConnected_compOf hx, fun C' hle hC'G hConn => ?_⟩
  have hxC' : x ∈ V(C') := hle.vertexSet_mono (self_mem_reachSet hx)
  exact le_antisymm (le_compOf_of_isGraphConnected hC'G hConn hxC') hle
theorem IsGraphComponent.eq_compOf_of_mem {α : Type} {β : Type} {G C : Graph α β}
    (hC : IsGraphComponent C G) {x : α} (hx : x ∈ V(C)) :
    C = compOf G x := by
  have hxG : x ∈ V(G) := hC.1.vertexSet_mono hx
  exact (hC.2.2 (compOf G x) (le_compOf_of_isGraphConnected hC.1 hC.2.1 hx)
    (compOf_le G x) (isGraphConnected_compOf hxG)).symm
theorem IsGraphComponent.eq_of_mem_mem {α : Type} {β : Type} {G C₁ C₂ : Graph α β}
    (h₁ : IsGraphComponent C₁ G) (h₂ : IsGraphComponent C₂ G) {x : α}
    (hx₁ : x ∈ V(C₁)) (hx₂ : x ∈ V(C₂)) : C₁ = C₂ := by
  rw [h₁.eq_compOf_of_mem hx₁, h₂.eq_compOf_of_mem hx₂]
theorem IsGraphComponent.disjoint_vertexSet_of_ne {α : Type} {β : Type} {G C₁ C₂ : Graph α β}
    (h₁ : IsGraphComponent C₁ G) (h₂ : IsGraphComponent C₂ G) (hne : C₁ ≠ C₂) :
    Disjoint V(C₁) V(C₂) :=
  disjoint_left.mpr fun _ hx₁ hx₂ => hne (h₁.eq_of_mem_mem h₂ hx₁ hx₂)
theorem IsGraphComponent.disjoint_edgeSet_of_ne {α : Type} {β : Type} {G C₁ C₂ : Graph α β}
    (h₁ : IsGraphComponent C₁ G) (h₂ : IsGraphComponent C₂ G) (hne : C₁ ≠ C₂) :
    Disjoint E(C₁) E(C₂) := by
  refine disjoint_left.mpr fun e he₁ he₂ => ?_
  obtain ⟨u, v, hl₁⟩ := C₁.exists_isLink_of_mem_edgeSet he₁
  obtain ⟨x, y, hl₂⟩ := C₂.exists_isLink_of_mem_edgeSet he₂
  have h1 := hl₁.mono h₁.1
  have h2 := hl₂.mono h₂.1
  rcases h1.left_eq_or_eq h2 with rfl | rfl
  · exact disjoint_left.mp (h₁.disjoint_vertexSet_of_ne h₂ hne) hl₁.left_mem hl₂.left_mem
  · exact disjoint_left.mp (h₁.disjoint_vertexSet_of_ne h₂ hne) hl₁.left_mem hl₂.right_mem
theorem IsGraphComponent.mem_iff_of_isLink {α : Type} {β : Type} {G C : Graph α β}
    (hC : IsGraphComponent C G) {e : β} {u v : α} (hlink : G.IsLink e u v) :
    u ∈ V(C) ↔ v ∈ V(C) := by
  constructor
  · intro hu
    rw [hC.eq_compOf_of_mem hu]
    exact reachSet_step (self_mem_reachSet (hC.1.vertexSet_mono hu)) hlink
  · intro hv
    rw [hC.eq_compOf_of_mem hv]
    exact reachSet_step (self_mem_reachSet (hC.1.vertexSet_mono hv)) hlink.symm
theorem IsGraphComponent.isLink_iff_of_mem {α : Type} {β : Type} {G C : Graph α β}
    (hC : IsGraphComponent C G) {e : β} {u v : α} (hu : u ∈ V(C)) :
    C.IsLink e u v ↔ G.IsLink e u v := by
  constructor
  · exact fun h => h.mono hC.1
  · intro hlink
    have hv : v ∈ V(C) := (hC.mem_iff_of_isLink hlink).mp hu
    have heq := hC.eq_compOf_of_mem hu
    rw [heq] at hu hv ⊢
    exact ⟨hlink, hu, hv⟩
theorem IsGraphComponent.le_of_isGraphConnected {α : Type} {β : Type} {G C K : Graph α β}
    (hC : IsGraphComponent C G) (hKG : K ≤ G) (hK : IsGraphConnected K)
    {x : α} (hxK : x ∈ V(K)) (hxC : x ∈ V(C)) : K ≤ C := by
  rw [hC.eq_compOf_of_mem hxC]
  exact le_compOf_of_isGraphConnected hKG hK hxK
private theorem isGraphComponent_deleteVerts_iff {α : Type} {β : Type}
    {H C K : Graph α β} (hC : IsGraphComponent C H) :
    IsGraphComponent K (H.deleteVerts V(C)) ↔ IsGraphComponent K H ∧ K ≠ C := by
  constructor
  · intro hK
    obtain ⟨x, hxK⟩ := hK.2.1.1
    have hx_del : x ∈ V(H) \ V(C) := by
      rw [← vertexSet_deleteVerts]
      exact hK.1.vertexSet_mono hxK
    have hCH : IsGraphComponent (compOf H x) H := isGraphComponent_compOf hx_del.1
    have hne : compOf H x ≠ C := by
      intro heq
      have hx_in : x ∈ V(compOf H x) := self_mem_reachSet hx_del.1
      rw [heq] at hx_in
      exact hx_del.2 hx_in
    have hdisj : Disjoint V(compOf H x) V(C) := hCH.disjoint_vertexSet_of_ne hC hne
    have hcomp_le : compOf H x ≤ H.deleteVerts V(C) := by
      refine ⟨?_, fun e u v hlink => ?_⟩
      · rw [vertexSet_deleteVerts]
        exact subset_sdiff.mpr ⟨reachSet_subset H x, hdisj⟩
      · rw [deleteVerts_isLink]
        exact ⟨hlink.1, disjoint_left.mp hdisj hlink.2.1, disjoint_left.mp hdisj hlink.2.2⟩
    have hK_le_H : K ≤ H := hK.1.trans deleteVerts_le
    have hK_le_comp : K ≤ compOf H x :=
      le_compOf_of_isGraphConnected hK_le_H hK.2.1 hxK
    have hK_eq : K = compOf H x :=
      (hK.2.2 (compOf H x) hK_le_comp hcomp_le (isGraphConnected_compOf hx_del.1)).symm
    rw [hK_eq]
    exact ⟨hCH, hne⟩
  · rintro ⟨hK, hne⟩
    have hdisj : Disjoint V(K) V(C) := hK.disjoint_vertexSet_of_ne hC hne
    have hK_le : K ≤ H.deleteVerts V(C) := by
      refine ⟨?_, fun e u v hlink => ?_⟩
      · rw [vertexSet_deleteVerts]
        exact subset_sdiff.mpr ⟨hK.1.vertexSet_mono, hdisj⟩
      · rw [deleteVerts_isLink]
        exact ⟨hlink.mono hK.1, disjoint_left.mp hdisj hlink.left_mem,
          disjoint_left.mp hdisj hlink.right_mem⟩
    refine ⟨hK_le, hK.2.1, fun K' hKK' hK'del hK'conn => ?_⟩
    exact hK.2.2 K' hKK' (hK'del.trans deleteVerts_le) hK'conn
private def addIsolatedVertex {α : Type} {β : Type} (H' : Graph α β) (v : α) : Graph α β where
  vertexSet := V(H') ∪ {v}
  edgeSet := E(H')
  IsLink e x y := H'.IsLink e x y
  isLink_symm _ he := H'.isLink_symm he
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := h1.left_eq_or_eq h2
  edge_mem_iff_exists_isLink e := H'.edge_mem_iff_exists_isLink e
  left_mem_of_isLink _ _ _ h := Or.inl h.left_mem
private theorem le_addIsolatedVertex {α : Type} {β : Type} (H' : Graph α β) (v : α) :
    H' ≤ addIsolatedVertex H' v :=
  ⟨subset_union_left, fun _ _ _ h => h⟩
private def walkToSub {α : Type} {β : Type} {H' : Graph α β} {v : α}
    {x y : α} (hx : x ∈ V(H')) :
    GraphWalk (addIsolatedVertex H' v) x y → GraphWalk H' x y
  | .nil _ => .nil hx
  | .cons h rest =>
    have h' : H'.IsLink _ _ _ := h
    .cons h' (walkToSub h'.right_mem rest)
@[simp]
private theorem support_walkToSub {α : Type} {β : Type} {H' : Graph α β} {v : α}
    {x y : α} (hx : x ∈ V(H')) (W : GraphWalk (addIsolatedVertex H' v) x y) :
    (walkToSub hx W).support = W.support := by
  induction W with
  | nil _ => rfl
  | cons h rest ih =>
    have h' : H'.IsLink _ _ _ := h
    simp [walkToSub, GraphWalk.support, ih h'.right_mem]
@[simp]
private theorem edges_walkToSub {α : Type} {β : Type} {H' : Graph α β} {v : α}
    {x y : α} (hx : x ∈ V(H')) (W : GraphWalk (addIsolatedVertex H' v) x y) :
    (walkToSub hx W).edges = W.edges := by
  induction W with
  | nil _ => rfl
  | cons h rest ih =>
    have h' : H'.IsLink _ _ _ := h
    simp [walkToSub, GraphWalk.edges, ih h'.right_mem]
private theorem isGraphForest_addIsolatedVertex {α : Type} {β : Type} {H' : Graph α β} {v : α}
    (hF : IsGraphForest H') : IsGraphForest (addIsolatedVertex H' v) := by
  intro u W hW
  cases W with
  | nil _ => rfl
  | cons h rest =>
    have h' : H'.IsLink _ _ _ := h
    have hu : u ∈ V(H') := h'.left_mem
    let W' : GraphWalk H' u u := walkToSub hu (.cons h rest)
    have hW' : W'.IsSimpleClosed := by
      refine ⟨?_, ?_⟩
      · rw [support_walkToSub]
        exact hW.1
      · rw [edges_walkToSub]
        exact hW.2
    have hlen : (GraphWalk.cons h rest).length = W'.length := by
      simp [GraphWalk.length, W']
    rw [hlen]
    exact hF u W' hW'
private theorem compOf_addIsolatedVertex_self {α : Type} {β : Type} {H' : Graph α β} {v : α}
    (hv : v ∉ V(H')) :
    compOf (addIsolatedVertex H' v) v = Graph.noEdge ({v} : Set α) β := by
  have hreach : reachSet (addIsolatedVertex H' v) v = {v} := by
    ext x
    simp only [reachSet, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨W⟩⟩
      cases W with
      | nil _ => rfl
      | cons h _ =>
        have h' : H'.IsLink _ _ _ := h
        exact absurd h'.left_mem hv
    · rintro rfl
      exact ⟨Or.inr rfl, ⟨.nil (Or.inr rfl)⟩⟩
  refine Graph.ext ?_ fun e x y => ?_
  · simp [compOf, hreach]
  · simp only [compOf, induce_isLink, hreach, mem_singleton_iff, noEdge_isLink, iff_false, not_and]
    intro hlink hx _
    have h' : H'.IsLink _ _ _ := hlink
    exact hv (hx ▸ h'.left_mem)
private theorem isGraphComponent_noEdge_addIsolatedVertex {α : Type} {β : Type}
    {H' : Graph α β} {v : α} (hv : v ∉ V(H')) :
    IsGraphComponent (Graph.noEdge ({v} : Set α) β) (addIsolatedVertex H' v) := by
  rw [← compOf_addIsolatedVertex_self hv]
  exact isGraphComponent_compOf (Or.inr rfl)
private theorem compOf_addIsolatedVertex_of_mem {α : Type} {β : Type}
    {H' : Graph α β} {v x : α} (hx : x ∈ V(H')) :
    compOf (addIsolatedVertex H' v) x = compOf H' x := by
  have hreach : reachSet (addIsolatedVertex H' v) x = reachSet H' x := by
    ext y
    simp only [reachSet, mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨W⟩⟩
      let W' := walkToSub hx W
      exact ⟨W'.mem_vertexSet_of_mem_support W'.end_mem_support, ⟨W'⟩⟩
    · rintro ⟨hy, ⟨W⟩⟩
      exact ⟨Or.inl hy, ⟨W.mono (le_addIsolatedVertex H' v)⟩⟩
  refine Graph.ext ?_ fun e a b => ?_
  · simp [compOf, hreach]
  · rw [compOf, compOf, induce_isLink, induce_isLink, hreach]
    rfl
private theorem isGraphComponent_addIsolatedVertex_iff {α : Type} {β : Type}
    {H' K : Graph α β} {v : α} (hv : v ∉ V(H')) :
    IsGraphComponent K (addIsolatedVertex H' v) ↔
      K = Graph.noEdge ({v} : Set α) β ∨ IsGraphComponent K H' := by
  constructor
  · intro hK
    obtain ⟨x, hxK⟩ := hK.2.1.1
    have hx_mem : x ∈ V(H') ∪ {v} := hK.1.vertexSet_mono hxK
    rcases hx_mem with hxH' | rfl
    · right
      rw [hK.eq_compOf_of_mem hxK, compOf_addIsolatedVertex_of_mem hxH']
      exact isGraphComponent_compOf hxH'
    · left
      rw [hK.eq_compOf_of_mem hxK, compOf_addIsolatedVertex_self hv]
  · rintro (rfl | hK)
    · exact isGraphComponent_noEdge_addIsolatedVertex hv
    · obtain ⟨x, hxK⟩ := hK.2.1.1
      have hxH' : x ∈ V(H') := hK.1.vertexSet_mono hxK
      rw [hK.eq_compOf_of_mem hxK, ← compOf_addIsolatedVertex_of_mem hxH']
      exact isGraphComponent_compOf (Or.inl hxH')
theorem theorem_3_3_i : Statement33_i := by
  classical
  intro α β G Δ v hΔ hΔ_sub hv_mem
  have hv_in_G : v ∈ V(G) := hΔ_sub ⟨{v}, hv_mem, rfl⟩
  have hΔ'_div : IsDivision (Δ \ {{v}}) :=
    ⟨hΔ.1.subset sdiff_subset, fun δ hδ => hΔ.2.1 δ hδ.1, hΔ.2.2.subset sdiff_subset⟩
  have hΔ'_sub : divisionUnion (Δ \ {{v}}) ⊆ V(G.deleteVerts {v}) := by
    rintro x ⟨δ, ⟨hδ, hδ_ne⟩, hxδ⟩
    rw [vertexSet_deleteVerts, mem_sdiff, mem_singleton_iff]
    refine ⟨hΔ_sub ⟨δ, hδ, hxδ⟩, ?_⟩
    rintro rfl
    exact (hΔ.2.2 hδ hv_mem hδ_ne).ne_of_mem hxδ rfl rfl
  constructor
  · rintro ⟨H, _, _, hHG, hF, H_comp, hinj, hcomp, hcomps_eq⟩
    let Cv := H_comp {v}
    have hCv_comp : IsGraphComponent Cv H := (hcomp {v} hv_mem).1
    have hv_in_Cv : v ∈ V(Cv) := (hcomp {v} hv_mem).2 rfl
    let H' := H.deleteVerts V(Cv)
    refine ⟨H', hΔ'_div, hΔ'_sub, ?_, isGraphForest_of_le deleteVerts_le hF, H_comp,
      hinj.mono sdiff_subset, ?_, ?_⟩
    · refine ⟨?_, fun e x y hlink => ?_⟩
      · rw [vertexSet_deleteVerts, vertexSet_deleteVerts]
        exact sdiff_subset_sdiff hHG.vertexSet_mono (singleton_subset_iff.mpr hv_in_Cv)
      · rw [deleteVerts_isLink] at hlink ⊢
        exact ⟨hlink.1.mono hHG, fun hxv => hlink.2.1 (mem_singleton_iff.mp hxv ▸ hv_in_Cv),
          fun hyv => hlink.2.2 (mem_singleton_iff.mp hyv ▸ hv_in_Cv)⟩
    · intro δ hδ
      have hne : H_comp δ ≠ Cv := fun heq => hδ.2 (hinj hδ.1 hv_mem heq)
      exact ⟨(isGraphComponent_deleteVerts_iff hCv_comp).mpr ⟨(hcomp δ hδ.1).1, hne⟩,
        (hcomp δ hδ.1).2⟩
    · ext K
      change IsGraphComponent K (H.deleteVerts V(Cv)) ↔ K ∈ H_comp '' (Δ \ {{v}})
      rw [isGraphComponent_deleteVerts_iff hCv_comp, mem_image]
      constructor
      · rintro ⟨hKH, hne⟩
        have hK_mem : K ∈ graphComponents H := hKH
        rw [hcomps_eq] at hK_mem
        obtain ⟨δ, hδ, rfl⟩ := hK_mem
        exact ⟨δ, ⟨hδ, fun h => hne (congrArg H_comp (mem_singleton_iff.mp h))⟩, rfl⟩
      · rintro ⟨δ, ⟨hδ, hδ_ne⟩, rfl⟩
        exact ⟨(hcomp δ hδ).1, fun heq => hδ_ne (hinj hδ hv_mem heq)⟩
  · rintro ⟨H', _, _, hH'G, hF', H'_comp, hinj', hcomp', hcomps'_eq⟩
    have hv_not_H' : v ∉ V(H') := by
      intro hvH'
      have := hH'G.vertexSet_mono hvH'
      rw [vertexSet_deleteVerts, mem_sdiff, mem_singleton_iff] at this
      exact this.2 rfl
    let H := addIsolatedVertex H' v
    let H_comp : Set α → Graph α β := fun δ =>
      if δ = {v} then Graph.noEdge ({v} : Set α) β else H'_comp δ
    have hnoEdge_not_H' : ∀ δ ∈ Δ \ {{v}}, H'_comp δ ≠ Graph.noEdge ({v} : Set α) β := by
      intro δ hδ heq
      have hsub : V(H'_comp δ) ⊆ V(H') := (hcomp' δ hδ).1.1.vertexSet_mono
      have hv_in : v ∈ V(H'_comp δ) := by rw [heq]; exact rfl
      exact hv_not_H' (hsub hv_in)
    refine ⟨H, hΔ, hΔ_sub, ?_, isGraphForest_addIsolatedVertex hF', H_comp, ?_, ?_, ?_⟩
    · refine ⟨union_subset (hH'G.vertexSet_mono.trans ?_)
        (singleton_subset_iff.mpr hv_in_G), fun e x y hlink => ?_⟩
      · rw [vertexSet_deleteVerts]
        exact sdiff_subset
      · have h' : H'.IsLink e x y := hlink
        exact (h'.mono hH'G).mono deleteVerts_le
    · intro δ₁ hδ₁ δ₂ hδ₂ heq
      dsimp only [H_comp] at heq
      by_cases h1 : δ₁ = {v} <;> by_cases h2 : δ₂ = {v}
      · rw [h1, h2]
      · simp only [h1, h2, ↓reduceIte] at heq
        exact absurd heq.symm (hnoEdge_not_H' δ₂ ⟨hδ₂, h2⟩)
      · simp only [h1, h2, ↓reduceIte] at heq
        exact absurd heq (hnoEdge_not_H' δ₁ ⟨hδ₁, h1⟩)
      · simp only [h1, h2, ↓reduceIte] at heq
        exact hinj' ⟨hδ₁, h1⟩ ⟨hδ₂, h2⟩ heq
    · intro δ hδ
      dsimp only [H_comp]
      by_cases h : δ = {v}
      · subst h
        simp only [↓reduceIte]
        exact ⟨isGraphComponent_noEdge_addIsolatedVertex hv_not_H', subset_rfl⟩
      · simp only [h, ↓reduceIte]
        exact ⟨(isGraphComponent_addIsolatedVertex_iff hv_not_H').mpr
          (Or.inr (hcomp' δ ⟨hδ, h⟩).1), (hcomp' δ ⟨hδ, h⟩).2⟩
    · ext K
      change IsGraphComponent K (addIsolatedVertex H' v) ↔ K ∈ H_comp '' Δ
      rw [isGraphComponent_addIsolatedVertex_iff hv_not_H', mem_image]
      constructor
      · rintro (rfl | hKH')
        · refine ⟨{v}, hv_mem, ?_⟩
          simp [H_comp]
        · have hK_mem : K ∈ graphComponents H' := hKH'
          rw [hcomps'_eq] at hK_mem
          obtain ⟨δ, ⟨hδ, hδ_ne⟩, rfl⟩ := hK_mem
          refine ⟨δ, hδ, ?_⟩
          have hne : δ ≠ {v} := fun h => hδ_ne (mem_singleton_iff.mpr h)
          simp [H_comp, hne]
      · rintro ⟨δ, hδ, rfl⟩
        dsimp only [H_comp]
        by_cases h : δ = {v}
        · simp [h]
        · simp only [h, ↓reduceIte]
          exact Or.inr (hcomp' δ ⟨hδ, h⟩).1
def graphUnionFamily {α : Type} {β : Type} {k : ℕ} (G : Graph α β)
    (H_fam : Fin k → Graph α β) : Graph α β :=
  (G.restrict (⋃ i : Fin k, E(H_fam i))).induce (⋃ i : Fin k, V(H_fam i))
theorem graphUnionFamily_le {α : Type} {β : Type} {k : ℕ} (G : Graph α β)
    (H_fam : Fin k → Graph α β) (hle : ∀ i : Fin k, H_fam i ≤ G) :
    graphUnionFamily G H_fam ≤ G := by
  refine (induce_le ?_).trans restrict_le
  exact iUnion_subset fun i => (hle i).vertexSet_mono
theorem le_graphUnionFamily {α : Type} {β : Type} {k : ℕ} (G : Graph α β)
    (H_fam : Fin k → Graph α β) (hle : ∀ i : Fin k, H_fam i ≤ G) (i : Fin k) :
    H_fam i ≤ graphUnionFamily G H_fam := by
  refine ⟨subset_iUnion (fun j => V(H_fam j)) i, fun e x y hlink => ?_⟩
  simp only [graphUnionFamily, induce_isLink, restrict_isLink, mem_iUnion]
  exact ⟨⟨⟨i, hlink.edge_mem⟩, hlink.mono (hle i)⟩, ⟨i, hlink.left_mem⟩, ⟨i, hlink.right_mem⟩⟩
theorem graphUnionFamily_isLink_iff {α : Type} {β : Type} {k : ℕ} (G : Graph α β)
    (H_fam : Fin k → Graph α β) (hle : ∀ i : Fin k, H_fam i ≤ G)
    (_hE_disj : Pairwise fun i j : Fin k => Disjoint E(H_fam i) E(H_fam j))
    {e : β} {x y : α} :
    (graphUnionFamily G H_fam).IsLink e x y ↔ ∃ i : Fin k, (H_fam i).IsLink e x y := by
  simp only [graphUnionFamily, induce_isLink, restrict_isLink, mem_iUnion]
  constructor
  · rintro ⟨⟨⟨i, hei⟩, hGlink⟩, _, _⟩
    exact ⟨i, ((hle i).isLink_iff hei).mpr hGlink⟩
  · rintro ⟨i, hlink⟩
    exact ⟨⟨⟨i, hlink.edge_mem⟩, hlink.mono (hle i)⟩,
      ⟨i, hlink.left_mem⟩, ⟨i, hlink.right_mem⟩⟩
private def walkUnionToMember {α : Type} {β : Type} {k : ℕ} {G : Graph α β}
    {H_fam : Fin k → Graph α β} (hle : ∀ i : Fin k, H_fam i ≤ G)
    (hV_disj : Pairwise fun i j : Fin k => Disjoint V(H_fam i) V(H_fam j))
    (hE_disj : Pairwise fun i j : Fin k => Disjoint E(H_fam i) E(H_fam j))
    {i : Fin k} {x y : α} (hx : x ∈ V(H_fam i)) :
    GraphWalk (graphUnionFamily G H_fam) x y → GraphWalk (H_fam i) x y
  | .nil _ => .nil hx
  | .cons h rest =>
    have hlink_i : (H_fam i).IsLink _ x _ := by
      obtain ⟨j, hj⟩ := (graphUnionFamily_isLink_iff G H_fam hle hE_disj).mp h
      rcases eq_or_ne i j with rfl | hne
      · exact hj
      · exact absurd hj.left_mem (disjoint_left.mp (hV_disj hne) hx)
    .cons hlink_i (walkUnionToMember hle hV_disj hE_disj hlink_i.right_mem rest)
@[simp]
private theorem support_walkUnionToMember {α : Type} {β : Type} {k : ℕ} {G : Graph α β}
    {H_fam : Fin k → Graph α β} (hle : ∀ i : Fin k, H_fam i ≤ G)
    (hV_disj : Pairwise fun i j : Fin k => Disjoint V(H_fam i) V(H_fam j))
    (hE_disj : Pairwise fun i j : Fin k => Disjoint E(H_fam i) E(H_fam j))
    {i : Fin k} {x y : α} (hx : x ∈ V(H_fam i))
    (W : GraphWalk (graphUnionFamily G H_fam) x y) :
    (walkUnionToMember hle hV_disj hE_disj hx W).support = W.support := by
  induction W with
  | nil _ => rfl
  | cons h rest ih =>
    simp [walkUnionToMember, GraphWalk.support, ih]
@[simp]
private theorem edges_walkUnionToMember {α : Type} {β : Type} {k : ℕ} {G : Graph α β}
    {H_fam : Fin k → Graph α β} (hle : ∀ i : Fin k, H_fam i ≤ G)
    (hV_disj : Pairwise fun i j : Fin k => Disjoint V(H_fam i) V(H_fam j))
    (hE_disj : Pairwise fun i j : Fin k => Disjoint E(H_fam i) E(H_fam j))
    {i : Fin k} {x y : α} (hx : x ∈ V(H_fam i))
    (W : GraphWalk (graphUnionFamily G H_fam) x y) :
    (walkUnionToMember hle hV_disj hE_disj hx W).edges = W.edges := by
  induction W with
  | nil _ => rfl
  | cons h rest ih =>
    simp [walkUnionToMember, GraphWalk.edges, ih]
theorem isGraphForest_graphUnionFamily {α : Type} {β : Type} {k : ℕ} {G : Graph α β}
    {H_fam : Fin k → Graph α β} (hle : ∀ i : Fin k, H_fam i ≤ G)
    (hV_disj : Pairwise fun i j : Fin k => Disjoint V(H_fam i) V(H_fam j))
    (hE_disj : Pairwise fun i j : Fin k => Disjoint E(H_fam i) E(H_fam j))
    (hF : ∀ i : Fin k, IsGraphForest (H_fam i)) :
    IsGraphForest (graphUnionFamily G H_fam) := by
  intro u W hW
  cases W with
  | nil _ => rfl
  | cons h rest =>
    obtain ⟨i, hi⟩ := (graphUnionFamily_isLink_iff G H_fam hle hE_disj).mp h
    let W' := walkUnionToMember hle hV_disj hE_disj hi.left_mem (.cons h rest)
    have hW' : W'.IsSimpleClosed := by
      refine ⟨?_, ?_⟩
      · rw [support_walkUnionToMember]
        exact hW.1
      · rw [edges_walkUnionToMember]
        exact hW.2
    have hlen : (GraphWalk.cons h rest).length = W'.length := by
      simp [GraphWalk.length, W']
    rw [hlen]
    exact hF i u W' hW'
theorem compOf_graphUnionFamily_of_mem {α : Type} {β : Type} {k : ℕ} {G : Graph α β}
    {H_fam : Fin k → Graph α β} (hle : ∀ i : Fin k, H_fam i ≤ G)
    (hV_disj : Pairwise fun i j : Fin k => Disjoint V(H_fam i) V(H_fam j))
    (hE_disj : Pairwise fun i j : Fin k => Disjoint E(H_fam i) E(H_fam j))
    {i : Fin k} {x : α} (hx : x ∈ V(H_fam i)) :
    compOf (graphUnionFamily G H_fam) x = compOf (H_fam i) x := by
  have hreach : reachSet (graphUnionFamily G H_fam) x = reachSet (H_fam i) x := by
    ext y
    simp only [reachSet, mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨W⟩⟩
      let W' := walkUnionToMember hle hV_disj hE_disj hx W
      exact ⟨W'.mem_vertexSet_of_mem_support W'.end_mem_support, ⟨W'⟩⟩
    · rintro ⟨hy, ⟨W⟩⟩
      exact ⟨mem_iUnion.mpr ⟨i, hy⟩, ⟨W.mono (le_graphUnionFamily G H_fam hle i)⟩⟩
  refine Graph.ext ?_ fun e a b => ?_
  · simp [compOf, hreach]
  · rw [compOf, compOf, induce_isLink, induce_isLink, hreach,
      graphUnionFamily_isLink_iff G H_fam hle hE_disj]
    constructor
    · rintro ⟨⟨j, hj⟩, ha, hb⟩
      rcases eq_or_ne i j with rfl | hne
      · exact ⟨hj, ha, hb⟩
      · exact absurd hj.left_mem (disjoint_left.mp (hV_disj hne) ha.1)
    · rintro ⟨hi, ha, hb⟩
      exact ⟨⟨i, hi⟩, ha, hb⟩
theorem isGraphComponent_graphUnionFamily_iff {α : Type} {β : Type} {k : ℕ}
    {G : Graph α β} {H_fam : Fin k → Graph α β} (hle : ∀ i : Fin k, H_fam i ≤ G)
    (hV_disj : Pairwise fun i j : Fin k => Disjoint V(H_fam i) V(H_fam j))
    (hE_disj : Pairwise fun i j : Fin k => Disjoint E(H_fam i) E(H_fam j))
    {K : Graph α β} :
    IsGraphComponent K (graphUnionFamily G H_fam) ↔
      ∃ i : Fin k, IsGraphComponent K (H_fam i) := by
  constructor
  · intro hK
    obtain ⟨x, hxK⟩ := hK.2.1.1
    have hxU : x ∈ ⋃ i : Fin k, V(H_fam i) := hK.1.vertexSet_mono hxK
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hxU
    refine ⟨i, ?_⟩
    rw [hK.eq_compOf_of_mem hxK, compOf_graphUnionFamily_of_mem hle hV_disj hE_disj hxi]
    exact isGraphComponent_compOf hxi
  · rintro ⟨i, hK⟩
    obtain ⟨x, hxK⟩ := hK.2.1.1
    have hxi : x ∈ V(H_fam i) := hK.1.vertexSet_mono hxK
    rw [hK.eq_compOf_of_mem hxK, ← compOf_graphUnionFamily_of_mem hle hV_disj hE_disj hxi]
    exact isGraphComponent_compOf (mem_iUnion.mpr ⟨i, hxi⟩)
theorem theorem_3_3_iv : Statement33_iv := by
  classical
  intro S _ G Δ k G_comp Δ_part _hk hΔ hΔ_union hinj_G hG_comps hΔ_part hΔ_cov
  have hG_comp : ∀ i : Fin k, IsGraphComponent (G_comp i) G.toGraph := by
    intro i
    have hmem : G_comp i ∈ graphComponents G.toGraph := by
      rw [hG_comps]
      exact mem_range_self i
    exact hmem
  have hG_V_disj : Pairwise fun i j : Fin k => Disjoint V(G_comp i) V(G_comp j) :=
    fun _ _ hne => (hG_comp _).disjoint_vertexSet_of_ne (hG_comp _)
      (fun heq => hne (hinj_G trivial trivial heq))
  have hG_E_disj : Pairwise fun i j : Fin k => Disjoint E(G_comp i) E(G_comp j) :=
    fun _ _ hne => (hG_comp _).disjoint_edgeSet_of_ne (hG_comp _)
      (fun heq => hne (hinj_G trivial trivial heq))
  have hsub_part : ∀ i : Fin k, Δ_part i ⊆ Δ := by
    intro i δ hδ
    rw [hΔ_part i] at hδ
    exact hδ.1
  have hΔ_part_div : ∀ i : Fin k, IsDivision (Δ_part i) := by
    intro i
    exact ⟨hΔ.1.subset (hsub_part i), fun δ hδ => hΔ.2.1 δ (hsub_part i hδ),
      hΔ.2.2.subset (hsub_part i)⟩
  have hΔ_part_sub : ∀ i : Fin k, divisionUnion (Δ_part i) ⊆ V(G_comp i) := by
    intro i x ⟨δ, hδ, hxδ⟩
    rw [hΔ_part i] at hδ
    exact hδ.2 hxδ
  have hΔ_uniq_i : ∀ δ ∈ Δ, ∀ i j : Fin k, δ ⊆ V(G_comp i) → δ ⊆ V(G_comp j) → i = j := by
    intro δ hδ i j hi hj
    obtain ⟨x, hxδ⟩ := hΔ.2.1 δ hδ
    by_contra hne
    exact disjoint_left.mp (hG_V_disj hne) (hi hxδ) (hj hxδ)
  constructor
  · rintro ⟨H, _, _, hHG, hF, H_comp, hinj_H, hcomp_H, hcomps_H⟩ i
    have hH_comp_in_Gi : ∀ δ ∈ Δ, ∀ j : Fin k, δ ⊆ V(G_comp j) → H_comp δ ≤ G_comp j := by
      intro δ hδ j hsub
      obtain ⟨y, hyδ⟩ := hΔ.2.1 δ hδ
      exact (hG_comp j).le_of_isGraphConnected ((hcomp_H δ hδ).1.1.trans hHG)
        (hcomp_H δ hδ).1.2.1 ((hcomp_H δ hδ).2 hyδ) (hsub hyδ)
    let H_i := H.induce (V(H) ∩ V(G_comp i))
    have hHi_le_H : H_i ≤ H := H.induce_le inter_subset_left
    have hHi_le_Gi : H_i ≤ G_comp i := by
      refine ⟨inter_subset_right, fun e x y hlink => ?_⟩
      exact ((hG_comp i).isLink_iff_of_mem hlink.2.1.2).mpr (hlink.1.mono hHG)
    have hcomp_in_Hi : ∀ K : Graph S (Set S),
        IsGraphComponent K H_i ↔ ∃ δ ∈ Δ_part i, K = H_comp δ := by
      intro K
      constructor
      · intro hK
        obtain ⟨x, hxK⟩ := hK.2.1.1
        have hx_mem : x ∈ V(H) ∩ V(G_comp i) := hK.1.vertexSet_mono hxK
        have hcomp_x : compOf H x ∈ graphComponents H := isGraphComponent_compOf hx_mem.1
        rw [hcomps_H] at hcomp_x
        obtain ⟨δ, hδ, hcomp_eq⟩ := hcomp_x
        obtain ⟨j, hj⟩ := hΔ_cov δ hδ
        have hle_j : H_comp δ ≤ G_comp j := hH_comp_in_Gi δ hδ j hj
        have hx_in_δ : x ∈ V(H_comp δ) := by
          rw [hcomp_eq]
          exact self_mem_reachSet hx_mem.1
        have hij : i = j := by
          by_contra hne
          exact disjoint_left.mp (hG_V_disj hne) hx_mem.2 (hle_j.vertexSet_mono hx_in_δ)
        subst hij
        have hδ_in_part : δ ∈ Δ_part i := by
          rw [hΔ_part i]
          exact ⟨hδ, hj⟩
        have hδ_le_Hi : H_comp δ ≤ H_i := by
          refine ⟨subset_inter (hcomp_H δ hδ).1.1.vertexSet_mono hle_j.vertexSet_mono,
            fun e u v hlink => ?_⟩
          exact ⟨hlink.mono (hcomp_H δ hδ).1.1,
            ⟨(hcomp_H δ hδ).1.1.vertexSet_mono hlink.left_mem,
              hle_j.vertexSet_mono hlink.left_mem⟩,
            ⟨(hcomp_H δ hδ).1.1.vertexSet_mono hlink.right_mem,
              hle_j.vertexSet_mono hlink.right_mem⟩⟩
        have hK_le_δ : K ≤ H_comp δ :=
          (hcomp_H δ hδ).1.le_of_isGraphConnected (hK.1.trans hHi_le_H) hK.2.1 hxK hx_in_δ
        exact ⟨δ, hδ_in_part, (hK.2.2 (H_comp δ) hK_le_δ hδ_le_Hi (hcomp_H δ hδ).1.2.1).symm⟩
      · rintro ⟨δ, hδ_part, rfl⟩
        have hδ_part' := hδ_part
        rw [hΔ_part i] at hδ_part'
        have hle_i : H_comp δ ≤ G_comp i := hH_comp_in_Gi δ hδ_part'.1 i hδ_part'.2
        have hδ_le_Hi : H_comp δ ≤ H_i := by
          refine ⟨subset_inter (hcomp_H δ hδ_part'.1).1.1.vertexSet_mono hle_i.vertexSet_mono,
            fun e u v hlink => ?_⟩
          exact ⟨hlink.mono (hcomp_H δ hδ_part'.1).1.1,
            ⟨(hcomp_H δ hδ_part'.1).1.1.vertexSet_mono hlink.left_mem,
              hle_i.vertexSet_mono hlink.left_mem⟩,
            ⟨(hcomp_H δ hδ_part'.1).1.1.vertexSet_mono hlink.right_mem,
              hle_i.vertexSet_mono hlink.right_mem⟩⟩
        refine ⟨hδ_le_Hi, (hcomp_H δ hδ_part'.1).1.2.1, fun K' hle hK'Hi hK'conn => ?_⟩
        exact (hcomp_H δ hδ_part'.1).1.2.2 K' hle (hK'Hi.trans hHi_le_H) hK'conn
    refine ⟨H_i, hΔ_part_div i, hΔ_part_sub i, hHi_le_Gi, isGraphForest_of_le hHi_le_H hF,
      H_comp, hinj_H.mono (hsub_part i), ?_, ?_⟩
    · intro δ hδ
      exact ⟨(hcomp_in_Hi (H_comp δ)).mpr ⟨δ, hδ, rfl⟩, (hcomp_H δ (hsub_part i hδ)).2⟩
    · ext K
      change IsGraphComponent K H_i ↔ K ∈ H_comp '' Δ_part i
      rw [hcomp_in_Hi, mem_image]
      exact ⟨fun ⟨δ, hδ, heq⟩ => ⟨δ, hδ, heq.symm⟩, fun ⟨δ, hδ, heq⟩ => ⟨δ, hδ, heq.symm⟩⟩
  · intro hFeas
    choose H_fam hReal using hFeas
    have hle_G : ∀ i : Fin k, H_fam i ≤ G.toGraph :=
      fun i => (hReal i).2.2.1.trans (hG_comp i).1
    have hV_disj : Pairwise fun i j : Fin k => Disjoint V(H_fam i) V(H_fam j) :=
      fun i j hne => (hG_V_disj hne).mono (hReal i).2.2.1.vertexSet_mono
        (hReal j).2.2.1.vertexSet_mono
    have hE_disj : Pairwise fun i j : Fin k => Disjoint E(H_fam i) E(H_fam j) :=
      fun i j hne => (hG_E_disj hne).mono (hReal i).2.2.1.edgeSet_mono
        (hReal j).2.2.1.edgeSet_mono
    choose H_comp_fam hinj_fam hcomp_fam hcomps_fam using fun i => (hReal i).2.2.2.2
    have hΔ_cov_all : ∀ δ : Set S, ∃ i : Fin k, δ ∈ Δ → δ ⊆ V(G_comp i) := by
      intro δ
      by_cases hδ : δ ∈ Δ
      · obtain ⟨i, hi⟩ := hΔ_cov δ hδ
        exact ⟨i, fun _ => hi⟩
      · exact ⟨⟨0, by omega⟩, fun h => False.elim (hδ h)⟩
    choose idxOf hidxOf_sub using hΔ_cov_all
    have hidxOf_spec : ∀ δ ∈ Δ, δ ∈ Δ_part (idxOf δ) := by
      intro δ hδ
      rw [hΔ_part (idxOf δ)]
      exact ⟨hδ, hidxOf_sub δ hδ⟩
    have hidxOf_eq : ∀ δ ∈ Δ, ∀ i : Fin k, δ ∈ Δ_part i → idxOf δ = i := by
      intro δ hδ i hi
      rw [hΔ_part i] at hi
      exact hΔ_uniq_i δ hδ (idxOf δ) i (hidxOf_sub δ hδ) hi.2
    let H := graphUnionFamily G.toGraph H_fam
    let H_comp : Set S → Graph S (Set S) := fun δ => H_comp_fam (idxOf δ) δ
    have hΔ_sub_G : divisionUnion Δ ⊆ V(G.toGraph) := by
      rw [hΔ_union]
      exact inter_subset_left
    refine ⟨H, hΔ, hΔ_sub_G,
      graphUnionFamily_le G.toGraph H_fam hle_G,
      isGraphForest_graphUnionFamily hle_G hV_disj hE_disj (fun i => (hReal i).2.2.2.1),
      H_comp, ?_, ?_, ?_⟩
    · intro δ₁ hδ₁ δ₂ hδ₂ heq
      have h1 := hidxOf_spec δ₁ hδ₁
      have h2 := hidxOf_spec δ₂ hδ₂
      obtain ⟨x, hx⟩ := (hcomp_fam (idxOf δ₁) δ₁ h1).1.2.1.1
      have hx1 : x ∈ V(H_fam (idxOf δ₁)) :=
        (hcomp_fam (idxOf δ₁) δ₁ h1).1.1.vertexSet_mono hx
      have hx2 : x ∈ V(H_fam (idxOf δ₂)) := by
        have hx' : x ∈ V(H_comp δ₂) := heq ▸ hx
        exact (hcomp_fam (idxOf δ₂) δ₂ h2).1.1.vertexSet_mono hx'
      have hij : idxOf δ₁ = idxOf δ₂ := by
        by_contra hne
        exact disjoint_left.mp (hV_disj hne) hx1 hx2
      dsimp only [H_comp] at heq
      rw [← hij] at heq h2
      exact hinj_fam (idxOf δ₁) h1 h2 heq
    · intro δ hδ
      have h_part := hidxOf_spec δ hδ
      exact ⟨(isGraphComponent_graphUnionFamily_iff hle_G hV_disj hE_disj).mpr
        ⟨idxOf δ, (hcomp_fam (idxOf δ) δ h_part).1⟩,
        (hcomp_fam (idxOf δ) δ h_part).2⟩
    · ext K
      change IsGraphComponent K (graphUnionFamily G.toGraph H_fam) ↔ K ∈ H_comp '' Δ
      rw [isGraphComponent_graphUnionFamily_iff hle_G hV_disj hE_disj, mem_image]
      constructor
      · rintro ⟨i, hKi⟩
        have hK_mem : K ∈ graphComponents (H_fam i) := hKi
        rw [hcomps_fam i] at hK_mem
        obtain ⟨δ, hδ_i, rfl⟩ := hK_mem
        have hδ : δ ∈ Δ := by rw [hΔ_part i] at hδ_i; exact hδ_i.1
        refine ⟨δ, hδ, ?_⟩
        dsimp only [H_comp]
        rw [hidxOf_eq δ hδ i hδ_i]
      · rintro ⟨δ, hδ, rfl⟩
        exact ⟨idxOf δ, (hcomp_fam (idxOf δ) δ (hidxOf_spec δ hδ)).1⟩
private theorem not_compactSpace_Ioo : ¬ CompactSpace (Ioo (0 : ℝ) 1) := by
  intro h
  have hcomp : IsCompact (Ioo (0 : ℝ) 1) := isCompact_iff_compactSpace.mpr h
  have hcl : IsClosed (Ioo (0 : ℝ) 1) := hcomp.isClosed
  have hmem : (0 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    rw [← hcl.closure_eq, closure_Ioo zero_ne_one]
    exact left_mem_Icc.mpr zero_le_one
  exact lt_irrefl 0 hmem.1
theorem nonempty_of_mem_segmentsOf {S : Type} [TopologicalSpace S] {C V seg : Set S}
    (hC : IsOArc C) (hseg : seg ∈ segmentsOf C V) : V.Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  subst hne
  obtain ⟨φ⟩ := hC
  have hEmpty : oArcMap φ '' (∅ : Set Circle) = ∅ := image_empty _
  rw [← hEmpty, segmentsOf_oArcMap] at hseg
  obtain ⟨seg₀, ⟨⟨z, _, rfl⟩, ⟨e⟩⟩, _⟩ := hseg
  have hseg₀_univ : connectedComponentIn ((univ : Set Circle) \ ∅) z = univ := by
    rw [sdiff_empty, connectedComponentIn_univ]
    exact PreconnectedSpace.connectedComponent_eq_univ z
  rw [hseg₀_univ] at e
  have hcomp : CompactSpace (Ioo (0 : ℝ) 1) :=
    (e.trans (Homeomorph.Set.univ Circle)).symm.compactSpace
  exact not_compactSpace_Ioo hcomp
theorem connectedComponentIn_mem_segmentsOf {S : Type} [TopologicalSpace S]
    {C V : Set S} (hC : IsOArc C) (hV_fin : V.Finite) (hV_sub : V ⊆ C) (hV_ne : V.Nonempty)
    {w : S} (hw : w ∈ C \ V) :
    connectedComponentIn (C \ V) w ∈ segmentsOf C V := by
  obtain ⟨φ⟩ := hC
  have hinj := injective_oArcMap φ
  have hemb := isEmbedding_oArcMap φ
  let V₀ := oArcMap φ ⁻¹' V
  have hV_eq : oArcMap φ '' V₀ = V :=
    image_preimage_eq_of_subset (hV_sub.trans (range_oArcMap φ).symm.subset)
  have hV₀_fin : V₀.Finite := by
    refine Finite.of_finite_image ?_ hinj.injOn
    rwa [hV_eq]
  have hV₀_ne : V₀.Nonempty := by
    obtain ⟨v, hv⟩ := hV_ne
    rw [← hV_eq] at hv
    obtain ⟨v₀, hv₀, _⟩ := hv
    exact ⟨v₀, hv₀⟩
  let w₀ := φ.symm ⟨w, hw.1⟩
  have hw₀_map : oArcMap φ w₀ = w := by simp [oArcMap, w₀]
  have hw₀_compl : w₀ ∈ V₀ᶜ := by
    intro h
    apply hw.2
    rw [← hV_eq, ← hw₀_map]
    exact mem_image_of_mem (oArcMap φ) h
  rw [← hV_eq, segmentsOf_oArcMap, diff_image_oArcMap]
  refine ⟨connectedComponentIn V₀ᶜ w₀, ?_, ?_⟩
  · obtain ⟨v₀, ⟨hv₀, hw₀v₀⟩, _⟩ := exists_unique_nextSegment_of_mem_compl hV₀_fin hV₀_ne hw₀_compl
    rw [connectedComponentIn_compl_eq_nextSegment hV₀_fin hv₀ hw₀v₀]
    exact nextSegment_mem_segmentsOf_univ hV₀_fin hv₀
  · rw [← hw₀_map, isEmbedding_image_connectedComponentIn hemb hw₀_compl]
private theorem dual_vertex_mem_bd_iff_peripheral {S : Type} [TopologicalSpace S]
    {G G_dual : Drawing S} (hC : IsOArc (bd S)) (hDual : IsDiscDualDrawingPair G G_dual)
    {r : Set S} (hr : r ∈ G.R) {w : S} (hw : w ∈ r ∧ w ∈ G_dual.V) :
    w ∈ bd S ↔ ∃ seg ∈ segmentsOf (bd S) (G.V ∩ bd S), seg ⊆ r := by
  have hG_prop : G.IsProper := hDual.1
  have hV_disj : G.V ∩ G_dual.V = ∅ := hDual.2.2.1
  have hR_uniq := hDual.2.2.2.1
  have hU1 : IsDualPointSet (bd S) (G.V ∩ bd S) (G_dual.V ∩ bd S) :=
    hDual.2.2.2.2.2.2.2.2.1
  have hbd_sub_compl : bd S \ (G.V ∩ bd S) ⊆ univ \ G.U := by
    rintro z ⟨hz_bd, hz_not⟩
    refine ⟨trivial, fun hzU => hz_not ⟨hG_prop ⟨hz_bd, hzU⟩, hz_bd⟩⟩
  have hr_eq : r = connectedComponentIn (univ \ G.U) w := by
    obtain ⟨z, hz, rfl⟩ := hr
    exact connectedComponentIn_eq hw.1
  constructor
  · intro hw_bd
    have hw_not_V : w ∉ G.V := fun hwV => by
      have : w ∈ G.V ∩ G_dual.V := ⟨hwV, hw.2⟩
      rw [hV_disj] at this
      exact this
    have hw_diff : w ∈ bd S \ (G.V ∩ bd S) := ⟨hw_bd, fun h => hw_not_V h.1⟩
    have hV_ne : (G.V ∩ bd S).Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      have hEmpty := hU1.1 hne
      have hw_in : w ∈ G_dual.V ∩ bd S := ⟨hw.2, hw_bd⟩
      rw [hEmpty] at hw_in
      exact hw_in
    have hV_fin : (G.V ∩ bd S).Finite := G.finite_V.subset inter_subset_left
    refine ⟨connectedComponentIn (bd S \ (G.V ∩ bd S)) w,
      connectedComponentIn_mem_segmentsOf hC hV_fin inter_subset_right hV_ne hw_diff, ?_⟩
    rw [hr_eq]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hw_diff)
      ((connectedComponentIn_subset _ _).trans hbd_sub_compl)
  · rintro ⟨seg, hseg, hseg_sub⟩
    have hV_ne : (G.V ∩ bd S).Nonempty := nonempty_of_mem_segmentsOf hC hseg
    have hcard := (hU1.2 hV_ne).2 seg hseg
    obtain ⟨w', hw'_mem⟩ := nonempty_of_ncard_ne_zero (by omega : ((G_dual.V ∩ bd S) ∩ seg).ncard ≠ 0)
    have hw'_eq : w' = w :=
      (hR_uniq r hr).unique ⟨hseg_sub hw'_mem.2, hw'_mem.1.1⟩ hw
    exact hw'_eq ▸ hw'_mem.1.2
open Classical in
private noncomputable def dualChainTerm {S : Type} [TopologicalSpace S] (G : Drawing S) :
    ChainTerm S → ChainTerm S
  | .inl w => .inr (connectedComponentIn (univ \ G.U) w)
  | .inr r_dual =>
    if h : ∃ v, v ∈ r_dual ∧ v ∈ G.V then .inl (Classical.choose h) else .inr r_dual
private theorem dualChainTerm_inr_eq {S : Type} [TopologicalSpace S]
    {G G_dual : Drawing S} (hDual : IsDiscDualDrawingPair G G_dual)
    {r_dual : Set S} (hr : r_dual ∈ G_dual.R) {v : S} (hv : v ∈ r_dual ∧ v ∈ G.V) :
    dualChainTerm G (.inr r_dual) = .inl v := by
  have hex : ∃ v', v' ∈ r_dual ∧ v' ∈ G.V := ⟨v, hv⟩
  dsimp only [dualChainTerm]
  simp only [hex, ↓reduceDIte]
  congr 1
  exact (hDual.2.2.2.2.2.1 r_dual hr).unique (Classical.choose_spec hex) hv
private theorem dualChainTerm_valid {S : Type} [TopologicalSpace S]
    {G G_dual : Drawing S} (hDual : IsDiscDualDrawingPair G G_dual)
    {t : ChainTerm S} (ht : t.IsValid G_dual) :
    (dualChainTerm G t).IsValid G := by
  cases t with
  | inl w =>
    obtain ⟨r, hr, hwr⟩ := hDual.2.2.2.2.1 w ht
    obtain ⟨z, hz, rfl⟩ := hr
    have heq : connectedComponentIn (univ \ G.U) w = connectedComponentIn (univ \ G.U) z :=
      (connectedComponentIn_eq hwr).symm
    dsimp only [dualChainTerm, ChainTerm.IsValid]
    rw [heq]
    exact ⟨z, hz, rfl⟩
  | inr r_dual =>
    obtain ⟨v, hv, _⟩ := hDual.2.2.2.2.2.1 r_dual ht
    rw [dualChainTerm_inr_eq hDual ht hv]
    exact hv.2
private theorem dualChainTerm_isVertex_iff {S : Type} [TopologicalSpace S]
    {G G_dual : Drawing S} (hDual : IsDiscDualDrawingPair G G_dual)
    {t : ChainTerm S} (ht : t.IsValid G_dual) :
    (dualChainTerm G t).IsVertex ↔ ¬ t.IsVertex := by
  cases t with
  | inl w =>
    simp [dualChainTerm, ChainTerm.IsVertex]
  | inr r_dual =>
    obtain ⟨v, hv, _⟩ := hDual.2.2.2.2.2.1 r_dual ht
    rw [dualChainTerm_inr_eq hDual ht hv]
    simp [ChainTerm.IsVertex]
private theorem dualChainTerm_areIncident {S : Type} [TopologicalSpace S]
    {G G_dual : Drawing S} (hDual : IsDiscDualDrawingPair G G_dual)
    {t₁ t₂ : ChainTerm S} (hinc : ChainTerm.AreIncident G_dual t₁ t₂) :
    ChainTerm.AreIncident G (dualChainTerm G t₁) (dualChainTerm G t₂) := by
  cases t₁ with
  | inl w =>
    cases t₂ with
    | inl _ => exact False.elim hinc
    | inr r_dual =>
      rcases hinc with ⟨hw, hr_dual, hw_cl⟩
      obtain ⟨r, hr, hwr⟩ := hDual.2.2.2.2.1 w hw
      have hr_eq : connectedComponentIn (univ \ G.U) w = r := by
        obtain ⟨z, hz, rfl⟩ := hr
        exact (connectedComponentIn_eq hwr).symm
      obtain ⟨v, hv, _⟩ := hDual.2.2.2.2.2.1 r_dual hr_dual
      rw [dualChainTerm_inr_eq hDual hr_dual hv]
      dsimp only [dualChainTerm, ChainTerm.AreIncident]
      rw [hr_eq]
      exact ⟨hv.2, hr, (hDual.2.2.2.2.2.2.2.1 v hv.2 r hr w ⟨hwr, hw⟩ r_dual hr_dual hv.1).mpr hw_cl⟩
  | inr r_dual =>
    cases t₂ with
    | inl w =>
      rcases hinc with ⟨hw, hr_dual, hw_cl⟩
      obtain ⟨r, hr, hwr⟩ := hDual.2.2.2.2.1 w hw
      have hr_eq : connectedComponentIn (univ \ G.U) w = r := by
        obtain ⟨z, hz, rfl⟩ := hr
        exact (connectedComponentIn_eq hwr).symm
      obtain ⟨v, hv, _⟩ := hDual.2.2.2.2.2.1 r_dual hr_dual
      rw [dualChainTerm_inr_eq hDual hr_dual hv]
      dsimp only [dualChainTerm, ChainTerm.AreIncident]
      rw [hr_eq]
      exact ⟨hv.2, hr, (hDual.2.2.2.2.2.2.2.1 v hv.2 r hr w ⟨hwr, hw⟩ r_dual hr_dual hv.1).mpr hw_cl⟩
    | inr _ => exact False.elim hinc
private theorem dualChainTerm_isPeripheral_iff {S : Type} [TopologicalSpace S]
    {G G_dual : Drawing S} (hC : IsOArc (bd S)) (hDual : IsDiscDualDrawingPair G G_dual)
    {t : ChainTerm S} (ht : t.IsValid G_dual) :
    (dualChainTerm G t).IsPeripheral G ↔ t.IsPeripheral G_dual := by
  cases t with
  | inl w =>
    obtain ⟨r, hr, hwr⟩ := hDual.2.2.2.2.1 w ht
    have hr_eq : connectedComponentIn (univ \ G.U) w = r := by
      obtain ⟨z, hz, rfl⟩ := hr
      exact (connectedComponentIn_eq hwr).symm
    dsimp only [dualChainTerm, ChainTerm.IsPeripheral]
    rw [hr_eq]
    exact ⟨fun ⟨_, hseg⟩ => ⟨ht, (dual_vertex_mem_bd_iff_peripheral hC hDual hr ⟨hwr, ht⟩).mpr hseg⟩,
      fun ⟨_, hw_bd⟩ => ⟨hr, (dual_vertex_mem_bd_iff_peripheral hC hDual hr ⟨hwr, ht⟩).mp hw_bd⟩⟩
  | inr r_dual =>
    obtain ⟨v, hv, _⟩ := hDual.2.2.2.2.2.1 r_dual ht
    rw [dualChainTerm_inr_eq hDual ht hv]
    dsimp only [ChainTerm.IsPeripheral]
    have hiff := dual_vertex_mem_bd_iff_peripheral hC hDual.symm ht hv
    exact ⟨fun ⟨_, hv_bd⟩ => ⟨ht, hiff.mp hv_bd⟩, fun ⟨_, hseg⟩ => ⟨hv.2, hiff.mpr hseg⟩⟩
private theorem dualChainTerm_matchesEnd {S : Type} [TopologicalSpace S]
    {G G_dual : Drawing S} (hDual : IsDiscDualDrawingPair G G_dual)
    {z : S} (hz : z ∈ G_dual.V ∪ G.V) {t : ChainTerm S} (ht : t.IsValid G_dual)
    (hm : t.MatchesEnd z) :
    (dualChainTerm G t).MatchesEnd z ∧ (z ∈ G_dual.V ↔ t.IsVertex) ∧ (z ∈ G.V ↔ ¬ t.IsVertex) := by
  have hV_disj : G.V ∩ G_dual.V = ∅ := hDual.2.2.1
  cases t with
  | inl w =>
    dsimp only [ChainTerm.MatchesEnd] at hm
    subst hm
    obtain ⟨r, hr, hwr⟩ := hDual.2.2.2.2.1 w ht
    have hw_compl : w ∈ univ \ G.U := by
      obtain ⟨x₀, _, rfl⟩ := hr
      exact connectedComponentIn_subset _ _ hwr
    have hw_not_GV : w ∉ G.V := fun hwG => by
      have : w ∈ G.V ∩ G_dual.V := ⟨hwG, ht⟩
      rw [hV_disj] at this
      exact this
    dsimp only [dualChainTerm, ChainTerm.MatchesEnd, ChainTerm.IsVertex]
    exact ⟨mem_connectedComponentIn hw_compl,
      ⟨fun _ => trivial, fun _ => ht⟩,
      ⟨fun h => False.elim (hw_not_GV h), fun h => False.elim (h trivial)⟩⟩
  | inr r_dual =>
    dsimp only [ChainTerm.MatchesEnd] at hm
    obtain ⟨v, hv, huniq⟩ := hDual.2.2.2.2.2.1 r_dual ht
    rw [dualChainTerm_inr_eq hDual ht hv]
    have hz_compl : z ∈ univ \ G_dual.U := by
      obtain ⟨x₀, _, rfl⟩ := ht
      exact connectedComponentIn_subset _ _ hm
    have hz_not_GdV : z ∉ G_dual.V := fun hzGd => hz_compl.2 (G_dual.V_subset_U hzGd)
    have hz_GV : z ∈ G.V := by
      rcases hz with hzGd | hzG
      · exact False.elim (hz_not_GdV hzGd)
      · exact hzG
    have hvz : v = z := (huniq z ⟨hm, hz_GV⟩).symm
    dsimp only [ChainTerm.MatchesEnd, ChainTerm.IsVertex]
    exact ⟨hvz,
      ⟨fun h => False.elim (hz_not_GdV h), fun h => False.elim h⟩,
      ⟨fun _ => not_false, fun _ => hz_GV⟩⟩
private def chainNonVertexLength {S : Type} (A : List (ChainTerm S)) : ℕ :=
  (A.filter (fun t => !decide t.IsVertex)).length
private theorem chainLength_map_dualChainTerm {S : Type} [TopologicalSpace S]
    {G G_dual : Drawing S} (hDual : IsDiscDualDrawingPair G G_dual)
    {A_dual : List (ChainTerm S)} (hvalid : ∀ t ∈ A_dual, t.IsValid G_dual) :
    chainLength (A_dual.map (dualChainTerm G)) = chainNonVertexLength A_dual := by
  unfold chainLength chainNonVertexLength
  induction A_dual with
  | nil => rfl
  | cons a rest ih =>
    have ha : a.IsValid G_dual := hvalid a List.mem_cons_self
    have hrest : ∀ t ∈ rest, t.IsValid G_dual :=
      fun t ht => hvalid t (List.mem_cons_of_mem a ht)
    have hiff : decide (dualChainTerm G a).IsVertex = !decide a.IsVertex := by
      rw [← decide_not]
      exact decide_eq_decide.mpr (dualChainTerm_isVertex_iff hDual ha)
    simp only [List.map_cons, List.filter_cons, hiff]
    cases (!decide a.IsVertex) <;> simp [ih hrest]
private theorem isChain_map_of_imp {α β : Type} {R₁ : α → α → Prop} {R₂ : β → β → Prop}
    (f : α → β) (himp : ∀ a b, R₁ a b → R₂ (f a) (f b)) :
    ∀ L : List α, L.IsChain R₁ → (L.map f).IsChain R₂
  | [], _ => List.isChain_nil
  | [_], _ => List.isChain_singleton _
  | a :: b :: rest, h => by
    obtain ⟨hab, hrest⟩ := List.isChain_cons_cons.mp h
    exact List.isChain_cons_cons.mpr ⟨himp a b hab, isChain_map_of_imp f himp (b :: rest) hrest⟩
private theorem alternating_chainLength_diff {S : Type} :
    ∀ (L : List (ChainTerm S)) (hL : L ≠ []),
      L.IsChain (fun a b => (a.IsVertex ↔ ¬ b.IsVertex)) →
      (((L.head hL).IsVertex ∧ (L.getLast hL).IsVertex →
          (chainLength L : ℤ) - (chainNonVertexLength L : ℤ) = 1) ∧
       (¬ (L.head hL).IsVertex ∧ ¬ (L.getLast hL).IsVertex →
          (chainLength L : ℤ) - (chainNonVertexLength L : ℤ) = -1) ∧
       (¬ ((L.head hL).IsVertex ∧ (L.getLast hL).IsVertex) →
        ¬ (¬ (L.head hL).IsVertex ∧ ¬ (L.getLast hL).IsVertex) →
          (chainLength L : ℤ) - (chainNonVertexLength L : ℤ) = 0))
  | [], hL, _ => False.elim (hL rfl)
  | [a], _, _ => by
    by_cases ha : a.IsVertex <;>
      simp [chainLength, chainNonVertexLength, ha]
  | a :: b :: rest, _, hChain => by
    obtain ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hChain
    have hne : b :: rest ≠ [] := List.cons_ne_nil b rest
    have ih := alternating_chainLength_diff (b :: rest) hne hrest
    have hlast : (a :: b :: rest).getLast (List.cons_ne_nil a _) = (b :: rest).getLast hne :=
      List.getLast_cons hne
    have hhead_b : (b :: rest).head hne = b := rfl
    rw [hhead_b] at ih
    by_cases ha : a.IsVertex
    · have hb : ¬ b.IsVertex := hab.mp ha
      have hlen_v : chainLength (a :: b :: rest) = chainLength (b :: rest) + 1 := by
        simp [chainLength, ha]
      have hlen_r : chainNonVertexLength (a :: b :: rest) = chainNonVertexLength (b :: rest) := by
        simp [chainNonVertexLength, ha]
      by_cases hl : ((b :: rest).getLast hne).IsVertex
      · have ih0 := ih.2.2 (fun h => hb h.1) (fun h => h.2 hl)
        refine ⟨fun _ => by omega, fun h => False.elim (h.1 ha), fun h1 _ => ?_⟩
        exact False.elim (h1 ⟨ha, by rwa [hlast]⟩)
      · have ih1 := ih.2.1 ⟨hb, hl⟩
        refine ⟨fun h => False.elim (hl (hlast ▸ h.2)), fun h => False.elim (h.1 ha),
          fun _ _ => by omega⟩
    · have hb : b.IsVertex := by
        by_contra hnb
        exact ha (hab.mpr hnb)
      have hlen_v : chainLength (a :: b :: rest) = chainLength (b :: rest) := by
        simp [chainLength, ha]
      have hlen_r : chainNonVertexLength (a :: b :: rest) =
          chainNonVertexLength (b :: rest) + 1 := by
        simp [chainNonVertexLength, ha]
      by_cases hl : ((b :: rest).getLast hne).IsVertex
      · have ih1 := ih.1 ⟨hb, hl⟩
        refine ⟨fun h => False.elim (ha h.1), fun h => False.elim (h.2 (hlast ▸ hl)),
          fun _ _ => by omega⟩
      · have ih0 := ih.2.2 (fun h => hl h.2) (fun h => h.1 hb)
        refine ⟨fun h => False.elim (ha h.1), fun _ => by omega, fun _ h2 => ?_⟩
        exact False.elim (h2 ⟨ha, by rwa [hlast]⟩)
theorem theorem_3_5_proof : Statement35 := by
  intro S _ G G_dual Δ x y A_dual hS hConn hΔ hΔ_union hCF hDual₀ hx hy hChain
  have hDual : IsDiscDualDrawingPair G G_dual := hDual₀.to_pair hS hConn
  have hC : IsOArc (bd S) := hS.isOArc_bd
  have hV_fin : (divisionUnion Δ).Finite := by
    rw [hΔ_union]
    exact G.finite_V.subset inter_subset_left
  have hV_sub : divisionUnion Δ ⊆ bd S := by
    rw [hΔ_union]
    exact inter_subset_right
  have hU1 : IsDualPointSet (bd S) (divisionUnion Δ) (G_dual.V ∩ bd S) := by
    rw [hΔ_union]
    exact hDual.2.2.2.2.2.2.2.2.1
  let A := A_dual.map (dualChainTerm G)
  have hA_ne : A ≠ [] := by
    simp [A, hChain.ne_nil]
  have hx_V : x ∈ G_dual.V ∪ G.V := by
    rw [hΔ_union] at hx
    rcases hx with hx | hx
    · exact Or.inl hx.1
    · exact Or.inr hx.1
  have hy_V : y ∈ G_dual.V ∪ G.V := by
    rw [hΔ_union] at hy
    rcases hy with hy | hy
    · exact Or.inl hy.1
    · exact Or.inr hy.1
  have hhead_valid : (A_dual.head hChain.ne_nil).IsValid G_dual :=
    hChain.valid _ (List.head_mem hChain.ne_nil)
  have hlast_valid : (A_dual.getLast hChain.ne_nil).IsValid G_dual :=
    hChain.valid _ (List.getLast_mem hChain.ne_nil)
  have hhead_match := dualChainTerm_matchesEnd hDual hx_V hhead_valid hChain.head_matches
  have hlast_match := dualChainTerm_matchesEnd hDual hy_V hlast_valid hChain.last_matches
  refine ⟨A, ?_, ?_⟩
  · refine ⟨hA_ne, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
      exact dualChainTerm_valid hDual (hChain.valid t₀ ht₀)
    · exact isChain_map_of_imp (dualChainTerm G)
        (fun a b hab => dualChainTerm_areIncident hDual hab) A_dual hChain.isChain
    · rw [List.head_map]
      exact hhead_match.1
    · rw [List.getLast_map]
      exact hlast_match.1
    · intro i
      have hi_lt : i.1 < A_dual.length := by
        have := i.2
        simpa [A] using this
      let i₀ : Fin A_dual.length := ⟨i.1, hi_lt⟩
      have hget : A[i] = dualChainTerm G A_dual[i₀] := by simp [A, i₀]
      have hlen_iff : (i.1 = 0 ∨ i.1 + 1 = A.length) ↔ (i₀.1 = 0 ∨ i₀.1 + 1 = A_dual.length) := by
        simp [A, i₀]
      have hvalid_i₀ : A_dual[i₀].IsValid G_dual :=
        hChain.valid _ (List.getElem_mem i₀.2)
      rw [hget, hlen_iff, dualChainTerm_isPeripheral_iff hC hDual hvalid_i₀]
      exact hChain.peripheral_iff i₀
  · have hlen_A : chainLength A = chainNonVertexLength A_dual :=
      chainLength_map_dualChainTerm hDual hChain.valid
    have halt : A_dual.IsChain (fun a b => (a.IsVertex ↔ ¬ b.IsVertex)) := by
      refine hChain.isChain.imp fun a b hab => ?_
      cases a <;> cases b <;> simp [ChainTerm.AreIncident, ChainTerm.IsVertex] at hab ⊢
    have hdiff_L := alternating_chainLength_diff A_dual hChain.ne_nil halt
    have hx_W : x ∈ divisionUnion Δ ∪ (G_dual.V ∩ bd S) := hx.symm
    have hy_W : y ∈ divisionUnion Δ ∪ (G_dual.V ∩ bd S) := hy.symm
    have hdiff_Δ := theorem_2_4_proof (bd S) (G_dual.V ∩ bd S) Δ x y
      hC hΔ hV_fin hV_sub hU1 hCF hx_W hy_W
    have hx_bd : x ∈ bd S := by
      rw [hΔ_union] at hx
      rcases hx with hx | hx <;> exact hx.2
    have hy_bd : y ∈ bd S := by
      rw [hΔ_union] at hy
      rcases hy with hy | hy <;> exact hy.2
    have hx_U_iff : x ∈ G_dual.V ∩ bd S ↔ (A_dual.head hChain.ne_nil).IsVertex :=
      ⟨fun h => hhead_match.2.1.mp h.1, fun h => ⟨hhead_match.2.1.mpr h, hx_bd⟩⟩
    have hy_U_iff : y ∈ G_dual.V ∩ bd S ↔ (A_dual.getLast hChain.ne_nil).IsVertex :=
      ⟨fun h => hlast_match.2.1.mp h.1, fun h => ⟨hlast_match.2.1.mpr h, hy_bd⟩⟩
    have hx_V_iff : x ∈ divisionUnion Δ ↔ ¬ (A_dual.head hChain.ne_nil).IsVertex := by
      rw [hΔ_union]
      exact ⟨fun h => hhead_match.2.2.mp h.1, fun h => ⟨hhead_match.2.2.mpr h, hx_bd⟩⟩
    have hy_V_iff : y ∈ divisionUnion Δ ↔ ¬ (A_dual.getLast hChain.ne_nil).IsVertex := by
      rw [hΔ_union]
      exact ⟨fun h => hlast_match.2.2.mp h.1, fun h => ⟨hlast_match.2.2.mpr h, hy_bd⟩⟩
    unfold chainRedundancy
    rw [hlen_A]
    by_cases h1 : (A_dual.head hChain.ne_nil).IsVertex ∧ (A_dual.getLast hChain.ne_nil).IsVertex
    · have hL := hdiff_L.1 h1
      have hD := hdiff_Δ.2.1 ⟨hx_U_iff.mpr h1.1, hy_U_iff.mpr h1.2⟩
      omega
    · by_cases h2 : ¬ (A_dual.head hChain.ne_nil).IsVertex ∧ ¬ (A_dual.getLast hChain.ne_nil).IsVertex
      · have hL := hdiff_L.2.1 h2
        have hD := hdiff_Δ.1 ⟨hx_V_iff.mpr h2.1, hy_V_iff.mpr h2.2⟩
        omega
      · have hL := hdiff_L.2.2 h1 h2
        have hD := hdiff_Δ.2.2
          (fun h => h2 ⟨hx_V_iff.mp h.1, hy_V_iff.mp h.2⟩)
          (fun h => h1 ⟨hx_U_iff.mp h.1, hy_U_iff.mp h.2⟩)
        omega
end GraphMinor.GM06
end
section
namespace GraphMinor.GM06
open Set Function Topology Metric Graph GraphMinor.Surface GraphMinor.GM11

theorem isClosedDisc_univ_of_isClosedDiscSpace {S : Type} [TopologicalSpace S]
    (hDisc : IsClosedDiscSpace S) : IsClosedDisc (univ : Set S) := by
  rcases hDisc with ⟨e⟩
  exact ⟨e.trans (Homeomorph.Set.univ S).symm⟩
theorem discBd_univ_eq_bd {S : Type} [TopologicalSpace S] :
    discBd (univ : Set S) = bd S := by
  have h := image_bd_homeomorph (Homeomorph.Set.univ S)
  simpa [discBd, Homeomorph.Set.univ] using h
theorem crossesOn_iff_pairsCrossOn_discBd_univ {S : Type} [TopologicalSpace S]
    (a c b d : S) :
    CrossesOn (bd S) a c b d ↔ PairsCrossOn (discBd (univ : Set S)) a c b d := by
  rw [discBd_univ_eq_bd]
  rfl
theorem discCrossing_of_isClosedDiscSpace
    {S : Type} [TopologicalSpace S] (hDisc : IsClosedDiscSpace S)
    {A B : Set S} {a c b d : S}
    (hA_comp : IsCompact A) (hB_comp : IsCompact B)
    (hA_conn : IsConnected A) (hB_conn : IsConnected B)
    (ha : a ∈ A) (hc : c ∈ A) (hb : b ∈ B) (hd : d ∈ B)
    (hcross : CrossesOn (bd S) a c b d) :
    (A ∩ B).Nonempty := by
  exact disc_crossing (univ : Set S) A B a c b d
    (isClosedDisc_univ_of_isClosedDiscSpace hDisc)
    (subset_univ A) (subset_univ B)
    hA_comp hB_comp hA_conn hB_conn ha hc hb hd
    ((crossesOn_iff_pairsCrossOn_discBd_univ a c b d).mp hcross)
theorem isCompact_closure_edge {S : Type} [TopologicalSpace S]
    (G : Drawing S) {e : Set S} (he : e ∈ G.E) :
    IsCompact (closure e) := by
  rcases G.edge_cond e he with ⟨u, v, _, _, f, _, _⟩ | ⟨u, _, ⟨f⟩⟩
  · have : CompactSpace (closure e) := f.compactSpace
    exact isCompact_iff_compactSpace.mpr this
  · have : CompactSpace (closure e) := f.compactSpace
    exact isCompact_iff_compactSpace.mpr this
theorem isConnected_closure_edge {S : Type} [TopologicalSpace S]
    (G : Drawing S) {e : Set S} (he : e ∈ G.E) :
    IsConnected (closure e) := by
  rcases G.edge_cond e he with ⟨u, v, _, _, f, _, _⟩ | ⟨u, _, ⟨f⟩⟩
  · have : ConnectedSpace (closure e) := f.surjective.connectedSpace f.continuous
    exact isConnected_iff_connectedSpace.mpr this
  · have : ConnectedSpace (closure e) := f.surjective.connectedSpace f.continuous
    exact isConnected_iff_connectedSpace.mpr this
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
theorem closure_edge_eq_union_ends {S : Type} [TopologicalSpace S]
    (G : Drawing S) {e : Set S} {u v : S}
    (hlink : G.toGraph.IsLink e u v) (hne : u ≠ v) :
    closure e = e ∪ {u, v} := by
  rcases hlink with ⟨he, huV, hvV, hcap⟩
  rcases G.edge_cond e he with ⟨u', v', _, hcap', f, hf0, hf1⟩ | ⟨u', hcap', _⟩
  · have hpair : ({u', v'} : Set S) = {u, v} := hcap'.symm.trans hcap
    have h_ioo_pc : IsPathConnected {t : unitInterval | (t : ℝ) ∈ Ioo (0 : ℝ) 1} := by
      have hconv : Convex ℝ (Ioo (0 : ℝ) 1) := convex_Ioo 0 1
      have hpc0 : IsPathConnected (Ioo (0 : ℝ) 1) :=
        hconv.isPathConnected ⟨1 / 2, by constructor <;> linarith⟩
      let clamp : ℝ → unitInterval := fun x =>
        ⟨max 0 (min 1 x), le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩
      have hclamp_cont : Continuous clamp :=
        (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
      have himg : clamp '' Ioo (0 : ℝ) 1 = {t : unitInterval | (t : ℝ) ∈ Ioo (0 : ℝ) 1} := by
        ext t
        constructor
        · rintro ⟨x, hx, rfl⟩
          simp only [clamp, mem_ofPred_eq]
          have hmin : min 1 x = x := min_eq_right (le_of_lt hx.2)
          have hmax : max 0 (min 1 x) = x := by rw [hmin]; exact max_eq_right (le_of_lt hx.1)
          rw [hmax]
          exact hx
        · intro ht
          refine ⟨(t : ℝ), ht, Subtype.ext ?_⟩
          simp only [clamp]
          have hmin : min 1 (t : ℝ) = (t : ℝ) := min_eq_right (le_of_lt ht.2)
          rw [hmin]
          exact max_eq_right (le_of_lt ht.1)
      rw [← himg]
      exact hpc0.image hclamp_cont
    let phi : unitInterval → S := fun t => (f t).1
    have hphi_cont : Continuous phi := continuous_subtype_val.comp f.continuous
    have himg_eq : phi '' {t : unitInterval | (t : ℝ) ∈ Ioo (0 : ℝ) 1} = closure e \ G.V := by
      ext z
      constructor
      · rintro ⟨t, ht, rfl⟩
        refine ⟨(f t).2, ?_⟩
        intro hzV
        have hz_mem : phi t ∈ closure e ∩ G.V := ⟨(f t).2, hzV⟩
        rw [hcap'] at hz_mem
        rcases hz_mem with hzu | hzv
        · have ht0 : t = 0 := f.injective (Subtype.ext (hzu.trans hf0.symm))
          subst ht0
          exact lt_irrefl (0 : ℝ) ht.1
        · have ht1 : t = 1 := f.injective (Subtype.ext (hzv.trans hf1.symm))
          subst ht1
          exact lt_irrefl (1 : ℝ) ht.2
      · rintro ⟨hz_cl, hz_notV⟩
        let t : unitInterval := f.symm ⟨z, hz_cl⟩
        have hft : phi t = z := congrArg Subtype.val (f.apply_symm_apply ⟨z, hz_cl⟩)
        refine ⟨t, ?_, hft⟩
        have ht0 : (t : ℝ) ≠ 0 := by
          intro h0
          have ht_eq : t = 0 := Subtype.ext h0
          have hz_eq : z = u' := by rw [← hft, ht_eq]; exact hf0
          have hu'V : u' ∈ G.V := by
            have : u' ∈ closure e ∩ G.V := by rw [hcap']; exact mem_insert u' {v'}
            exact this.2
          exact hz_notV (hz_eq ▸ hu'V)
        have ht1 : (t : ℝ) ≠ 1 := by
          intro h1
          have ht_eq : t = 1 := Subtype.ext h1
          have hz_eq : z = v' := by rw [← hft, ht_eq]; exact hf1
          have hv'V : v' ∈ G.V := by
            have : v' ∈ closure e ∩ G.V := by rw [hcap']; exact mem_insert_of_mem u' rfl
            exact this.2
          exact hz_notV (hz_eq ▸ hv'V)
        exact ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩
    have hpc_diff : IsPathConnected (closure e \ G.V) := by
      rw [← himg_eq]
      exact h_ioo_pc.image hphi_cont
    have hsub_diff : closure e \ G.V ⊆ G.U \ G.V := by
      have hclU : closure e ⊆ G.U := G.isClosed_U.closure_subset_iff.mpr (he.2.1.trans sdiff_subset)
      exact sdiff_subset_sdiff_left hclU
    have he_sub_diff : e ⊆ closure e \ G.V :=
      subset_sdiff.mpr ⟨subset_closure, disjoint_left.mpr fun _ hxe hxV => (he.2.1 hxe).2 hxV⟩
    have hdiff_eq : closure e \ G.V = e :=
      he.2.2.2 (closure e \ G.V) hsub_diff hpc_diff he_sub_diff
    calc closure e
      _ = (closure e \ G.V) ∪ (closure e ∩ G.V) := (sdiff_union_inter (closure e) G.V).symm
      _ = e ∪ {u, v} := by rw [hdiff_eq, hcap]
  · exfalso
    have hpair : ({u, v} : Set S) = {u'} := hcap.symm.trans hcap'
    have hu_eq : u = u' := by
      have : u ∈ ({u, v} : Set S) := mem_insert u {v}
      rw [hpair] at this
      exact mem_singleton_iff.mp this
    have hv_eq : v = u' := by
      have : v ∈ ({u, v} : Set S) := mem_insert_of_mem u rfl
      rw [hpair] at this
      exact mem_singleton_iff.mp this
    exact hne (hu_eq.trans hv_eq.symm)
theorem exists_compact_connected_of_walk {S : Type} [TopologicalSpace S]
    (G : Drawing S) {C : Graph S (Set S)} (hCG : C ≤ G.toGraph)
    {u v : S} (W : GraphWalk C u v) :
    ∃ K : Set S, IsCompact K ∧ IsConnected K ∧ u ∈ K ∧ v ∈ K ∧
      K ⊆ V(C) ∪ ⋃ e ∈ E(C), e ∧
      K ⊆ G.U ∧ K ∩ G.V ⊆ V(C) := by
  induction W with
  | @nil u hu =>
    refine ⟨{u}, isCompact_singleton, isConnected_singleton,
      mem_singleton u, mem_singleton u, ?_, ?_, ?_⟩
    · intro x hx
      left
      exact (mem_singleton_iff.mp hx) ▸ hu
    · intro x hx
      rw [mem_singleton_iff.mp hx]
      exact G.V_subset_U (hCG.vertexSet_mono hu)
    · intro x hx
      exact (mem_singleton_iff.mp hx.1) ▸ hu
  | @cons u w v e hlink _ ih =>
    rcases ih with ⟨K', hK'_comp, hK'_conn, hwK', hvK', hK'_sub, hK'_U, hK'_V⟩
    rcases eq_or_ne u w with rfl | hne
    · exact ⟨K', hK'_comp, hK'_conn, hwK', hvK', hK'_sub, hK'_U, hK'_V⟩
    · have hlinkG : G.toGraph.IsLink e u w := hlink.mono hCG
      have hcl_eq : closure e = e ∪ {u, w} := closure_edge_eq_union_ends G hlinkG hne
      have hu_cl : u ∈ closure e := by
        rw [hcl_eq]; exact Or.inr (mem_insert u {w})
      have hw_cl : w ∈ closure e := by
        rw [hcl_eq]; exact Or.inr (mem_insert_of_mem u rfl)
      refine ⟨closure e ∪ K',
        (isCompact_closure_edge G hlinkG.1).union hK'_comp,
        IsConnected.union ⟨w, hw_cl, hwK'⟩ (isConnected_closure_edge G hlinkG.1) hK'_conn,
        Or.inl hu_cl, Or.inr hvK', ?_, ?_, ?_⟩
      · intro x hx
        rcases hx with hx_cl | hxK'
        · rw [hcl_eq] at hx_cl
          rcases hx_cl with hxe | (rfl | rfl)
          · right
            exact mem_iUnion₂.mpr ⟨e, hlink.edge_mem, hxe⟩
          · left; exact hlink.left_mem
          · left; exact hlink.right_mem
        · exact hK'_sub hxK'
      · have hcl_U : closure e ⊆ G.U :=
          G.isClosed_U.closure_subset_iff.mpr (hlinkG.1.2.1.trans sdiff_subset)
        exact union_subset hcl_U hK'_U
      · intro x hx
        rcases hx with ⟨hx_cl | hxK', hxV⟩
        · have hx_cap : x ∈ closure e ∩ G.V := ⟨hx_cl, hxV⟩
          rw [hlinkG.2.2.2] at hx_cap
          rcases hx_cap with rfl | rfl
          · exact hlink.left_mem
          · exact hlink.right_mem
        · exact hK'_V ⟨hxK', hxV⟩
theorem disc_janiszewski_disjoint {S : Type} [TopologicalSpace S] (hS : IsClosedDiscSpace S)
    {K₁ K₂ : Set S} (hK₁ : IsClosed K₁) (hK₂ : IsClosed K₂) (hdisj : Disjoint K₁ K₂)
    {a b : S} (ha : a ∉ K₁ ∪ K₂) (hb : b ∉ K₁ ∪ K₂)
    (hab₁ : b ∈ connectedComponentIn (univ \ K₁) a)
    (hab₂ : b ∈ connectedComponentIn (univ \ K₂) a) :
    b ∈ connectedComponentIn (univ \ (K₁ ∪ K₂)) a := by
  obtain ⟨φ⟩ := hS
  let a₀ : EuclideanPlane := (φ.symm a).1
  have ha₀ : a₀ ∈ ClosedUnitDisc := (φ.symm a).2
  let ρ : EuclideanPlane → EuclideanPlane := fun x => (max (1 : ℝ) ‖x‖)⁻¹ • x
  have hρ_cont : Continuous ρ := by
    refine (Continuous.inv₀ (continuous_const.max continuous_norm) ?_).smul continuous_id
    intro x
    positivity
  have hρ_mem : ∀ x : EuclideanPlane, ρ x ∈ ClosedUnitDisc := by
    intro x
    rw [ClosedUnitDisc, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv]
    have hpos : 0 < max (1 : ℝ) ‖x‖ := by positivity
    rw [abs_of_pos hpos, inv_mul_le_iff₀ hpos, mul_one]
    exact le_max_right 1 ‖x‖
  have hρ_id : ∀ x : ClosedUnitDisc, ρ x.1 = x.1 := by
    intro x
    have hx1 : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
    simp [ρ, max_eq_left hx1]
  let t : EuclideanPlane → ℝ := fun x => min 1 (max 0 (‖x‖ - 1))
  have ht_cont : Continuous t :=
    continuous_const.min (continuous_const.max (continuous_norm.sub continuous_const))
  have ht0 : ∀ x, 0 ≤ t x := fun x => le_min zero_le_one (le_max_left 0 _)
  have ht1 : ∀ x, t x ≤ 1 := fun x => min_le_left 1 _
  let τ : EuclideanPlane → EuclideanPlane := fun x => (1 - t x) • ρ x + t x • a₀
  have hτ_cont : Continuous τ :=
    ((continuous_const.sub ht_cont).smul hρ_cont).add (ht_cont.smul continuous_const)
  have hτ_mem : ∀ x : EuclideanPlane, τ x ∈ ClosedUnitDisc := by
    intro x
    exact convex_closedBall (0 : EuclideanPlane) 1 (hρ_mem x) ha₀
      (sub_nonneg.mpr (ht1 x)) (ht0 x) (sub_add_cancel 1 (t x))
  have hτ_id : ∀ x : ClosedUnitDisc, τ x.1 = x.1 := by
    intro x
    have hx1 : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
    have htx : t x.1 = 0 := by
      dsimp [t]
      rw [max_eq_left (by linarith), min_eq_right zero_le_one]
    simp [τ, htx, hρ_id x]
  have hτ_far : ∀ x : EuclideanPlane, 2 ≤ ‖x‖ → τ x = a₀ := by
    intro x hx2
    have htx : t x = 1 := by
      dsimp [t]
      rw [max_eq_right (by linarith), min_eq_left (by linarith)]
    simp [τ, htx]
  let F : ℂ → S := fun z => φ ⟨τ (complexPlane z), hτ_mem (complexPlane z)⟩
  have hF_cont : Continuous F :=
    φ.continuous.comp ((hτ_cont.comp complexPlane.continuous).subtype_mk _)
  let emb : S → ℂ := fun s => complexPlane.symm (φ.symm s).1
  have hemb_cont : Continuous emb :=
    complexPlane.symm.continuous.comp (continuous_subtype_val.comp φ.symm.continuous)
  have hF_emb : ∀ s : S, F (emb s) = s := by
    intro s
    dsimp [F, emb]
    have h_eq : (⟨τ (complexPlane (complexPlane.symm (φ.symm s).1)),
        hτ_mem (complexPlane (complexPlane.symm (φ.symm s).1))⟩ : ClosedUnitDisc) = φ.symm s := by
      ext
      simp [hτ_id (φ.symm s)]
    rw [h_eq, φ.apply_symm_apply]
  have hF_far : ∀ z : ℂ, 2 ≤ ‖z‖ → F z = a := by
    intro z hz2
    dsimp [F]
    have hnorm : 2 ≤ ‖complexPlane z‖ := by rwa [LinearIsometryEquiv.norm_map]
    have h_eq : (⟨τ (complexPlane z), hτ_mem (complexPlane z)⟩ : ClosedUnitDisc) = φ.symm a :=
      Subtype.ext (hτ_far (complexPlane z) hnorm)
    rw [h_eq, φ.apply_symm_apply]
  let L₁ : Set ℂ := F ⁻¹' K₁
  let L₂ : Set ℂ := F ⁻¹' K₂
  have hL₁_comp : IsCompact L₁ := by
    refine (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset (hK₁.preimage hF_cont) ?_
    intro z hz
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    have hz_a : F z = a := hF_far z (le_of_not_ge hlt)
    exact ha (Or.inl (hz_a ▸ hz))
  have hL₂_comp : IsCompact L₂ := by
    refine (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset (hK₂.preimage hF_cont) ?_
    intro z hz
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    have hz_a : F z = a := hF_far z (le_of_not_ge hlt)
    exact ha (Or.inr (hz_a ▸ hz))
  have hL_inter : L₁ ∩ L₂ = ∅ := by
    ext z
    simp only [L₁, L₂, mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
    exact fun h1 h2 => disjoint_left.mp hdisj h1 h2
  have hemb_a : emb a ∉ L₁ ∪ L₂ := by
    simp only [L₁, L₂, mem_union, mem_preimage, hF_emb]
    exact ha
  have hemb_b : emb b ∉ L₁ ∪ L₂ := by
    simp only [L₁, L₂, mem_union, mem_preimage, hF_emb]
    exact hb
  have hemb_ab₁ : emb b ∈ connectedComponentIn L₁ᶜ (emb a) := by
    refine (isPreconnected_connectedComponentIn.image emb
      hemb_cont.continuousOn).subset_connectedComponentIn ?_ ?_ (mem_image_of_mem emb hab₁)
    · exact mem_image_of_mem emb (mem_connectedComponentIn ⟨mem_univ a, fun h => ha (Or.inl h)⟩)
    · rintro _ ⟨s, hs, rfl⟩
      change F (emb s) ∉ K₁
      rw [hF_emb]
      exact (connectedComponentIn_subset _ _ hs).2
  have hemb_ab₂ : emb b ∈ connectedComponentIn L₂ᶜ (emb a) := by
    refine (isPreconnected_connectedComponentIn.image emb
      hemb_cont.continuousOn).subset_connectedComponentIn ?_ ?_ (mem_image_of_mem emb hab₂)
    · exact mem_image_of_mem emb (mem_connectedComponentIn ⟨mem_univ a, fun h => ha (Or.inr h)⟩)
    · rintro _ ⟨s, hs, rfl⟩
      change F (emb s) ∉ K₂
      rw [hF_emb]
      exact (connectedComponentIn_subset _ _ hs).2
  have h_jan := janiszewski hL₁_comp hL₂_comp (by rw [hL_inter]; exact isPreconnected_empty)
    hemb_a hemb_b hemb_ab₁ hemb_ab₂
  refine (isPreconnected_connectedComponentIn.image F
    hF_cont.continuousOn).subset_connectedComponentIn ?_ ?_ ⟨emb b, h_jan, hF_emb b⟩
  · exact ⟨emb a, mem_connectedComponentIn hemb_a, hF_emb a⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨mem_univ _, connectedComponentIn_subset _ _ hz⟩
def compPointSet {S : Type} (C : Graph S (Set S)) : Set S :=
  V(C) ∪ ⋃ e ∈ E(C), e
theorem compPointSet_eq_closure_union {S : Type} [TopologicalSpace S] [T2Space S]
    (Γ : Drawing S) {C : Graph S (Set S)} (hC : IsGraphComponent C Γ.toGraph) :
    compPointSet C = V(C) ∪ ⋃ e ∈ E(C), closure e := by
  ext x
  simp only [compPointSet, mem_union, mem_iUnion, exists_prop]
  constructor
  · rintro (hxV | ⟨e, heC, hxe⟩)
    · exact Or.inl hxV
    · exact Or.inr ⟨e, heC, subset_closure hxe⟩
  · rintro (hxV | ⟨e, heC, hxcl⟩)
    · exact Or.inl hxV
    · obtain ⟨u, v, hlinkC⟩ := C.exists_isLink_of_mem_edgeSet heC
      have hlinkG : Γ.toGraph.IsLink e u v := hlinkC.mono hC.1
      obtain ⟨γ, hγ, _, _, _, himg, hcl, hlinkγ⟩ := exists_edge_param_isLink Γ hlinkG.1
      have hpair : ({γ 0, γ 1} : Set S) = {u, v} := hlinkγ.2.2.2.symm.trans hlinkG.2.2.2
      rw [hcl] at hxcl
      obtain ⟨t, rfl⟩ := hxcl
      by_cases ht0 : t = 0
      · subst ht0
        have : γ 0 ∈ ({u, v} : Set S) := hpair ▸ mem_insert (γ 0) {γ 1}
        rcases this with h1 | h2
        · exact Or.inl (h1 ▸ hlinkC.left_mem)
        · exact Or.inl (mem_singleton_iff.mp h2 ▸ hlinkC.right_mem)
      · by_cases ht1 : t = 1
        · subst ht1
          have : γ 1 ∈ ({u, v} : Set S) := hpair ▸ mem_insert_of_mem (γ 0) rfl
          rcases this with h1 | h2
          · exact Or.inl (h1 ▸ hlinkC.left_mem)
          · exact Or.inl (mem_singleton_iff.mp h2 ▸ hlinkC.right_mem)
        · right
          refine ⟨e, heC, ?_⟩
          rw [← himg]
          exact ⟨t, ⟨unitInterval.pos_iff_ne_zero.mpr ht0,
            unitInterval.lt_one_iff_ne_one.mpr ht1⟩, rfl⟩
theorem isClosed_compPointSet {S : Type} [TopologicalSpace S] [T2Space S]
    (Γ : Drawing S) {C : Graph S (Set S)} (hC : IsGraphComponent C Γ.toGraph) :
    IsClosed (compPointSet C) := by
  rw [compPointSet_eq_closure_union Γ hC]
  have hV_fin : V(C).Finite := Γ.finite_V.subset hC.1.vertexSet_mono
  have hE_fin : E(C).Finite := Γ.finite_edges.subset hC.1.edgeSet_mono
  exact hV_fin.isClosed.union (hE_fin.isClosed_biUnion fun e _ => isClosed_closure)
theorem disjoint_compPointSet_of_ne {S : Type} [TopologicalSpace S]
    (Γ : Drawing S) {C₁ C₂ : Graph S (Set S)}
    (h₁ : IsGraphComponent C₁ Γ.toGraph) (h₂ : IsGraphComponent C₂ Γ.toGraph) (hne : C₁ ≠ C₂) :
    Disjoint (compPointSet C₁) (compPointSet C₂) := by
  have hV_disj : Disjoint V(C₁) V(C₂) := h₁.disjoint_vertexSet_of_ne h₂ hne
  have hE_disj : Disjoint E(C₁) E(C₂) := h₁.disjoint_edgeSet_of_ne h₂ hne
  refine disjoint_left.mpr fun z hz1 hz2 => ?_
  rcases hz1 with hzV1 | hzE1 <;> rcases hz2 with hzV2 | hzE2
  · exact disjoint_left.mp hV_disj hzV1 hzV2
  · simp only [mem_iUnion, exists_prop] at hzE2
    rcases hzE2 with ⟨e₂, he₂C, hze₂⟩
    have he₂G : e₂ ∈ Γ.E := h₂.1.edgeSet_mono he₂C
    exact (he₂G.2.1 hze₂).2 (h₁.1.vertexSet_mono hzV1)
  · simp only [mem_iUnion, exists_prop] at hzE1
    rcases hzE1 with ⟨e₁, he₁C, hze₁⟩
    have he₁G : e₁ ∈ Γ.E := h₁.1.edgeSet_mono he₁C
    exact (he₁G.2.1 hze₁).2 (h₂.1.vertexSet_mono hzV2)
  · simp only [mem_iUnion, exists_prop] at hzE1 hzE2
    rcases hzE1 with ⟨e₁, he₁C, hze₁⟩
    rcases hzE2 with ⟨e₂, he₂C, hze₂⟩
    have he_ne : e₁ ≠ e₂ := fun h => disjoint_left.mp hE_disj he₁C (h ▸ he₂C)
    exact disjoint_left.mp
      (disjoint_edges_of_ne Γ (h₁.1.edgeSet_mono he₁C) (h₂.1.edgeSet_mono he₂C) he_ne) hze₁ hze₂
theorem finite_graphComponents {S : Type} [TopologicalSpace S] (Γ : Drawing S) :
    (graphComponents Γ.toGraph).Finite := by
  refine (Γ.finite_V.image (compOf Γ.toGraph)).subset fun C hC => ?_
  obtain ⟨v, hv⟩ := hC.2.1.1
  exact ⟨v, hC.1.vertexSet_mono hv, (hC.eq_compOf_of_mem hv).symm⟩
theorem biUnion_compPointSet_eq_U {S : Type} [TopologicalSpace S] [T2Space S]
    (Γ : Drawing S) :
    (⋃ C ∈ graphComponents Γ.toGraph, compPointSet C) = Γ.U := by
  ext x
  simp only [mem_iUnion, exists_prop, compPointSet, mem_union]
  constructor
  · rintro ⟨C, hC, hxV | ⟨e, heC, hxe⟩⟩
    · exact Γ.V_subset_U (hC.1.vertexSet_mono hxV)
    · exact ((hC.1.edgeSet_mono heC).2.1 hxe).1
  · intro hxU
    by_cases hxV : x ∈ Γ.V
    · exact ⟨compOf Γ.toGraph x, isGraphComponent_compOf hxV, Or.inl (self_mem_reachSet hxV)⟩
    · obtain ⟨e, he, hxe⟩ := Γ.exists_edge_of_mem hxU hxV
      obtain ⟨γ, _, h0, _, _, _, _, hlink⟩ := exists_edge_param_isLink Γ he
      have hC : IsGraphComponent (compOf Γ.toGraph (γ 0)) Γ.toGraph := isGraphComponent_compOf h0
      have heC : e ∈ E(compOf Γ.toGraph (γ 0)) :=
        ((hC.isLink_iff_of_mem (self_mem_reachSet h0)).mpr hlink).edge_mem
      exact ⟨compOf Γ.toGraph (γ 0), hC, Or.inr ⟨e, heC, hxe⟩⟩
theorem compPointSet_inter_bd_eq {S : Type} [TopologicalSpace S]
    (Γ : Drawing S) (hProper : Γ.IsProper) {C : Graph S (Set S)}
    (hC : IsGraphComponent C Γ.toGraph) :
    compPointSet C ∩ bd S = V(C) ∩ bd S := by
  ext x
  simp only [compPointSet, mem_inter_iff, mem_union, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hxV | ⟨e, heC, hxe⟩, hxbd⟩
    · exact ⟨hxV, hxbd⟩
    · have heG : e ∈ Γ.E := hC.1.edgeSet_mono heC
      have hxV : x ∈ Γ.V := hProper ⟨hxbd, (heG.2.1 hxe).1⟩
      exact ((heG.2.1 hxe).2 hxV).elim
  · rintro ⟨hxV, hxbd⟩
    exact ⟨Or.inl hxV, hxbd⟩
theorem same_region_of_no_component_crosses {S : Type} [TopologicalSpace S]
    (hS : IsClosedDiscSpace S) (Γ : Drawing S) (hProper : Γ.IsProper)
    {u₁ u₂ : S} (hu₁_bd : u₁ ∈ bd S) (hu₂_bd : u₂ ∈ bd S)
    (hu₁_U : u₁ ∉ Γ.U) (hu₂_U : u₂ ∉ Γ.U)
    (hno_cross : ∀ C ∈ graphComponents Γ.toGraph,
      ∀ v₁ ∈ V(C) ∩ bd S, ∀ v₂ ∈ V(C) ∩ bd S, ¬ CrossesOn (bd S) v₁ v₂ u₁ u₂) :
    connectedComponentIn (univ \ Γ.U) u₁ = connectedComponentIn (univ \ Γ.U) u₂ := by
  classical
  have : T2Space S := t2Space_of_isClosedDiscSpace hS
  rcases eq_or_ne u₁ u₂ with rfl | hne
  · rfl
  obtain ⟨φ⟩ := hS.isOArc_bd
  have hinj := injective_oArcMap φ
  let x : Circle := φ.symm ⟨u₁, hu₁_bd⟩
  let y : Circle := φ.symm ⟨u₂, hu₂_bd⟩
  have hx_map : oArcMap φ x = u₁ := by simp [oArcMap, x]
  have hy_map : oArcMap φ y = u₂ := by simp [oArcMap, y]
  have hxy : x ≠ y := fun h => hne (hx_map ▸ hy_map ▸ congrArg (oArcMap φ) h)
  let B₁ : Set S := oArcMap φ '' range (Circle.path x y)
  let B₂ : Set S := oArcMap φ '' range (Circle.path y x)
  have hB₁_conn : IsPreconnected B₁ :=
    (isConnected_range (Circle.path x y).continuous).isPreconnected.image _
      (isEmbedding_oArcMap φ).continuous.continuousOn
  have hB₂_conn : IsPreconnected B₂ :=
    (isConnected_range (Circle.path y x).continuous).isPreconnected.image _
      (isEmbedding_oArcMap φ).continuous.continuousOn
  have hu₁_B₁ : u₁ ∈ B₁ := ⟨x, ⟨0, (Circle.path x y).source⟩, hx_map⟩
  have hu₂_B₁ : u₂ ∈ B₁ := ⟨y, ⟨1, (Circle.path x y).target⟩, hy_map⟩
  have hu₁_B₂ : u₁ ∈ B₂ := ⟨x, ⟨1, (Circle.path y x).target⟩, hx_map⟩
  have hu₂_B₂ : u₂ ∈ B₂ := ⟨y, ⟨0, (Circle.path y x).source⟩, hy_map⟩
  let C₁_set := {C ∈ graphComponents Γ.toGraph | V(C) ∩ bd S ⊆ B₂}
  let C₂_set := {C ∈ graphComponents Γ.toGraph | ¬ (V(C) ∩ bd S ⊆ B₂)}
  let K₁ : Set S := ⋃ C ∈ C₁_set, compPointSet C
  let K₂ : Set S := ⋃ C ∈ C₂_set, compPointSet C
  have hC₁_fin : C₁_set.Finite := (finite_graphComponents Γ).subset fun _ h => h.1
  have hC₂_fin : C₂_set.Finite := (finite_graphComponents Γ).subset fun _ h => h.1
  have hK₁_closed : IsClosed K₁ :=
    hC₁_fin.isClosed_biUnion fun C hC => isClosed_compPointSet Γ hC.1
  have hK₂_closed : IsClosed K₂ :=
    hC₂_fin.isClosed_biUnion fun C hC => isClosed_compPointSet Γ hC.1
  have hK_union : K₁ ∪ K₂ = Γ.U := by
    rw [← biUnion_compPointSet_eq_U Γ]
    ext z
    simp only [K₁, K₂, C₁_set, C₂_set, mem_union, mem_iUnion, exists_prop]
    constructor
    · rintro (⟨C, ⟨hC, _⟩, hz⟩ | ⟨C, ⟨hC, _⟩, hz⟩) <;> exact ⟨C, hC, hz⟩
    · rintro ⟨C, hC, hz⟩
      by_cases hsub : V(C) ∩ bd S ⊆ B₂
      · exact Or.inl ⟨C, ⟨hC, hsub⟩, hz⟩
      · exact Or.inr ⟨C, ⟨hC, hsub⟩, hz⟩
  have hK_disj : Disjoint K₁ K₂ := by
    refine disjoint_left.mpr ?_
    rintro z hz1 hz2
    simp only [K₁, K₂, mem_iUnion, exists_prop] at hz1 hz2
    rcases hz1 with ⟨C₁, hC₁, hzC₁⟩
    rcases hz2 with ⟨C₂, hC₂, hzC₂⟩
    have hne_C : C₁ ≠ C₂ := fun h => hC₂.2 (h ▸ hC₁.2)
    exact disjoint_left.mp (disjoint_compPointSet_of_ne Γ hC₁.1 hC₂.1 hne_C) hzC₁ hzC₂
  have hB₁_inter_B₂ : B₁ ∩ B₂ = {u₁, u₂} := by
    dsimp only [B₁, B₂]
    rw [← image_inter hinj, Circle.range_path_inter_range_path hxy, image_pair, hx_map, hy_map]
  have hB₁_sub : B₁ ⊆ univ \ K₁ := by
    rintro z ⟨w, hw, rfl⟩
    refine ⟨mem_univ _, ?_⟩
    simp only [K₁, mem_iUnion, exists_prop, not_exists, not_and]
    intro C hC hzC
    have hz_bd : oArcMap φ w ∈ bd S := oArcMap_mem φ w
    have hz_V : oArcMap φ w ∈ V(C) ∩ bd S := by
      rw [← compPointSet_inter_bd_eq Γ hProper hC.1]
      exact ⟨hzC, hz_bd⟩
    have hz_B₂ : oArcMap φ w ∈ B₂ := hC.2 hz_V
    have hz_pair : oArcMap φ w ∈ ({u₁, u₂} : Set S) :=
      hB₁_inter_B₂ ▸ ⟨⟨w, hw, rfl⟩, hz_B₂⟩
    have hz_U : oArcMap φ w ∈ Γ.U := by
      rw [← hK_union]
      exact Or.inl (mem_iUnion₂.mpr ⟨C, hC, hzC⟩)
    rcases hz_pair with h1 | h2
    · exact hu₁_U (h1 ▸ hz_U)
    · exact hu₂_U (mem_singleton_iff.mp h2 ▸ hz_U)
  have hB₂_sub : B₂ ⊆ univ \ K₂ := by
    rintro z ⟨w₂, hw₂, rfl⟩
    refine ⟨mem_univ _, ?_⟩
    simp only [K₂, mem_iUnion, exists_prop, not_exists, not_and]
    intro C hC hzC
    have hv₂_bd : oArcMap φ w₂ ∈ bd S := oArcMap_mem φ w₂
    have hv₂_V : oArcMap φ w₂ ∈ V(C) ∩ bd S := by
      rw [← compPointSet_inter_bd_eq Γ hProper hC.1]
      exact ⟨hzC, hv₂_bd⟩
    obtain ⟨v₁, hv₁_V, hv₁_notB₂⟩ := not_subset.mp hC.2
    let w₁ : Circle := φ.symm ⟨v₁, hv₁_V.2⟩
    have hw₁_map : oArcMap φ w₁ = v₁ := by simp [oArcMap, w₁]
    have hw₁_arc : w₁ ∈ circleOpenArc x y := by
      rw [← compl_range_circlePath hxy.symm]
      intro hw₁_in
      exact hv₁_notB₂ ⟨w₁, hw₁_in, hw₁_map⟩
    have hw₂_notB₁ : oArcMap φ w₂ ∉ B₁ := by
      intro hz_B₁
      have hz_pair : oArcMap φ w₂ ∈ ({u₁, u₂} : Set S) :=
        hB₁_inter_B₂ ▸ ⟨hz_B₁, ⟨w₂, hw₂, rfl⟩⟩
      have hz_U : oArcMap φ w₂ ∈ Γ.U := by
        rw [← hK_union]
        exact Or.inr (mem_iUnion₂.mpr ⟨C, hC, hzC⟩)
      rcases hz_pair with h1 | h2
      · exact hu₁_U (h1 ▸ hz_U)
      · exact hu₂_U (mem_singleton_iff.mp h2 ▸ hz_U)
    have hw₂_arc : w₂ ∈ circleOpenArc y x := by
      rw [← compl_range_circlePath hxy]
      intro hw₂_in
      exact hw₂_notB₁ ⟨w₂, hw₂_in, rfl⟩
    have hcross_circle : CrossesOn (univ : Set Circle) x y w₁ w₂ := by
      have hw₁_not : w₁ ∉ ({x, y} : Set Circle) := by
        change w₁ ∈ ({x, y} : Set Circle)ᶜ
        rw [compl_pair_eq_union_circleOpenArc hxy]
        exact Or.inl hw₁_arc
      have hw₂_not : w₂ ∉ ({x, y} : Set Circle) := by
        change w₂ ∈ ({x, y} : Set Circle)ᶜ
        rw [compl_pair_eq_union_circleOpenArc hxy]
        exact Or.inr hw₂_arc
      have hw₁w₂ : w₁ ≠ w₂ := fun h =>
        (disjoint_circleOpenArc hxy).ne_of_mem hw₁_arc hw₂_arc h
      refine ⟨trivial, trivial, trivial, trivial, hxy, hw₁w₂,
        fun h => hw₁_not (Or.inl h.symm), fun h => hw₂_not (Or.inl h.symm),
        fun h => hw₁_not (Or.inr h.symm), fun h => hw₂_not (Or.inr h.symm), ?_⟩
      rw [← compl_eq_univ_sdiff,
        connectedComponentIn_compl_pair_eq_left hxy hw₁_arc,
        connectedComponentIn_compl_pair_eq_right hxy hw₂_arc]
      intro heq
      obtain ⟨z₀, hz₀⟩ := nonempty_circleOpenArc hxy
      exact (disjoint_circleOpenArc hxy).ne_of_mem hz₀ (heq ▸ hz₀) rfl
    have hcross_bd : CrossesOn (bd S) v₁ (oArcMap φ w₂) u₁ u₂ := by
      rw [← hw₁_map, ← hx_map, ← hy_map, crossesOn_oArcMap_iff]
      exact hcross_circle.comm isOArc_univ_circle
    exact hno_cross C hC.1 v₁ hv₁_V (oArcMap φ w₂) hv₂_V hcross_bd
  have hu₁_notK : u₁ ∉ K₁ ∪ K₂ := hK_union.symm ▸ hu₁_U
  have hu₂_notK : u₂ ∉ K₁ ∪ K₂ := hK_union.symm ▸ hu₂_U
  have hab₁ : u₂ ∈ connectedComponentIn (univ \ K₁) u₁ :=
    hB₁_conn.subset_connectedComponentIn hu₁_B₁ hB₁_sub hu₂_B₁
  have hab₂ : u₂ ∈ connectedComponentIn (univ \ K₂) u₁ :=
    hB₂_conn.subset_connectedComponentIn hu₁_B₂ hB₂_sub hu₂_B₂
  have h_jan := disc_janiszewski_disjoint hS hK₁_closed hK₂_closed hK_disj
    hu₁_notK hu₂_notK hab₁ hab₂
  rw [hK_union] at h_jan
  exact connectedComponentIn_eq h_jan
private def walkToRestrictDiff {α : Type} {β : Type} {C : Graph α β} {e₀ : β}
    {x y : α} (W : GraphWalk C x y)
    (hedges : ∀ e ∈ W.edges, e ≠ e₀) : GraphWalk (C.restrict (E(C) \ {e₀})) x y :=
  match W with
  | .nil hx => .nil hx
  | @GraphWalk.cons _ _ _ x v y e h rest =>
    have hne : e ≠ e₀ := hedges e (by simp [GraphWalk.edges])
    have hlink' : (C.restrict (E(C) \ {e₀})).IsLink e x v := by
      rw [restrict_isLink]
      exact ⟨⟨h.edge_mem, hne⟩, h⟩
    .cons hlink'
      (walkToRestrictDiff rest fun e' he' => hedges e' (by simp [GraphWalk.edges, he']))
private theorem walkAvoidEdge {α : Type} {β : Type} {C : Graph α β} {e₀ : β} {u₀ w₀ : α}
    (hlink₀ : C.IsLink e₀ u₀ w₀)
    (P : GraphWalk (C.restrict (E(C) \ {e₀})) w₀ u₀)
    {x y : α} (W : GraphWalk C x y) :
    Nonempty (GraphWalk (C.restrict (E(C) \ {e₀})) x y) := by
  classical
  induction W with
  | nil hx => exact ⟨.nil hx⟩
  | @cons a b y e h rest ih =>
    obtain ⟨W_rest⟩ := ih
    rcases eq_or_ne a b with rfl | hab
    · exact ⟨W_rest⟩
    · rcases eq_or_ne e e₀ with rfl | hne
      · rcases h.left_eq_or_eq hlink₀ with rfl | rfl
        · rcases h.symm.left_eq_or_eq hlink₀ with rfl | rfl
          · exact (hab rfl).elim
          · exact ⟨P.reverse.append W_rest⟩
        · rcases h.symm.left_eq_or_eq hlink₀.symm with rfl | rfl
          · exact (hab rfl).elim
          · exact ⟨P.append W_rest⟩
      · have hlink' : (C.restrict (E(C) \ {e₀})).IsLink e a b := by
          rw [restrict_isLink]
          exact ⟨⟨h.edge_mem, hne⟩, h⟩
        exact ⟨.cons hlink' W_rest⟩
theorem exists_spanning_tree {α : Type} {β : Type} {C : Graph α β}
    (hE_fin : E(C).Finite) (hConn : IsGraphConnected C) :
    ∃ T : Graph α β, T ≤ C ∧ V(T) = V(C) ∧ IsGraphConnected T ∧ IsGraphForest T := by
  classical
  induction hn : E(C).ncard using Nat.strong_induction_on generalizing C with
  | _ n ih =>
    by_cases hF : IsGraphForest C
    · exact ⟨C, le_rfl, rfl, hConn, hF⟩
    · unfold IsGraphForest at hF
      push Not at hF
      obtain ⟨u₀, W, hW_sc, hW_len⟩ := hF
      cases W with
      | nil _ => exact (hW_len rfl).elim
      | @cons _ w₀ _ e₀ hlink₀ rest =>
        have hnodup : (e₀ :: rest.edges).Nodup := hW_sc.2
        have he₀_not_rest : e₀ ∉ rest.edges := (List.nodup_cons.mp hnodup).1
        let C' := C.restrict (E(C) \ {e₀})
        have hE_C' : E(C') = E(C) \ {e₀} := by
          ext e
          simp only [C', edgeSet_restrict, mem_inter_iff, mem_sdiff, mem_singleton_iff]
          tauto
        let P : GraphWalk C' w₀ u₀ :=
          walkToRestrictDiff rest (fun e he h => he₀_not_rest (h ▸ he))
        have hConn' : IsGraphConnected C' := by
          refine ⟨hConn.1, fun x hx y hy => ?_⟩
          obtain ⟨W_xy⟩ := hConn.2 x hx y hy
          exact walkAvoidEdge hlink₀ P W_xy
        have hE'_fin : E(C').Finite := hE_fin.subset (hE_C' ▸ sdiff_subset)
        have hlt : E(C').ncard < n := by
          rw [hE_C', ← hn]
          exact ncard_sdiff_singleton_lt_of_mem hlink₀.edge_mem hE_fin
        obtain ⟨T, hTC', hVT, hConnT, hFT⟩ := ih _ hlt hE'_fin hConn' rfl
        exact ⟨T, hTC'.trans restrict_le, hVT, hConnT, hFT⟩
theorem isDivision_dualDivision {S : Type} [TopologicalSpace S]
    {C U : Set S} {Δ : Set (Set S)}
    (hC : IsOArc C) (hV_fin : (divisionUnion Δ).Finite) (hV_sub : divisionUnion Δ ⊆ C)
    (hU : IsDualPointSet C (divisionUnion Δ) U) :
    IsDivision (dualDivision C U Δ) := by
  have hU_sub : U ⊆ C \ divisionUnion Δ := isDualPointSet_subset_diff hU
  obtain ⟨φ⟩ := hC
  have hinj := injective_oArcMap φ
  have hrange := range_oArcMap φ
  let U₀ := oArcMap φ ⁻¹' U
  let Δ₀ := (preimage (oArcMap φ)) '' Δ
  have hU_eq : oArcMap φ '' U₀ = U :=
    image_preimage_eq_of_subset (hU_sub.trans (sdiff_subset.trans hrange.symm.subset))
  have hΔ_eq : (image (oArcMap φ)) '' Δ₀ = Δ := by
    ext δ
    simp only [Δ₀, mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨δ', hδ', rfl⟩
      have hsub : δ' ⊆ range (oArcMap φ) := by
        rw [hrange]
        exact (subset_sUnion_of_mem hδ').trans hV_sub
      rwa [image_preimage_eq_of_subset hsub]
    · intro hδ
      have hsub : δ ⊆ range (oArcMap φ) := by
        rw [hrange]
        exact (subset_sUnion_of_mem hδ).trans hV_sub
      exact ⟨δ, hδ, image_preimage_eq_of_subset hsub⟩
  have hV₀_fin : (divisionUnion Δ₀).Finite := by
    refine Finite.of_finite_image ?_ hinj.injOn
    rw [← divisionUnion_oArcMap φ, hΔ_eq]
    exact hV_fin
  have hU₀ : IsDualPointSet (univ : Set Circle) (divisionUnion Δ₀) U₀ := by
    rw [← isDualPointSet_oArcMap_iff φ, ← divisionUnion_oArcMap φ, hΔ_eq, hU_eq]
    exact hU
  rw [← hU_eq, ← hΔ_eq, dualDivision_oArcMap, isDivision_oArcMap_iff]
  exact isDivision_dualDivision_univ hV₀_fin hU₀
theorem isFeasible_empty {α β : Type} (G : Graph α β) :
    IsFeasible G (∅ : Set (Set α)) := by
  refine ⟨⊥, ⟨finite_empty, fun _ h => False.elim h, fun _ h => False.elim h⟩, ?_, bot_le, ?_,
    fun _ => ⊥, injOn_empty _, fun _ h => False.elim h, ?_⟩
  · simp [divisionUnion]
  · intro u W _
    cases W with
    | nil hu => exact False.elim hu
    | cons h _ => exact False.elim h.left_mem
  · ext C
    simp only [graphComponents, mem_ofPred_eq, image_empty, mem_empty_iff_false, iff_false]
    intro hC
    rcases hC.2.1.1 with ⟨v, hv⟩
    exact hC.1.vertexSet_mono hv
private theorem span_V_eq_self {S : Type} [TopologicalSpace S] [T2Space S]
    (G : Drawing S) (E' : Set (Set S)) :
    (G.span G.V E').V = G.V := by
  refine Subset.antisymm (G.spanV_subset G.V E') ?_
  intro v hv
  exact Or.inl ⟨hv, hv⟩
private def walkSpanToSubgraph {S : Type} [TopologicalSpace S] [T2Space S]
    {G : Drawing S} {H : Graph S (Set S)} (hHG : H ≤ G.toGraph)
    {x y : S} (hx : x ∈ V(H)) :
    GraphWalk (G.span G.V E(H)).toGraph x y → GraphWalk H x y
  | .nil _ => .nil hx
  | @GraphWalk.cons _ _ _ x v y e h rest =>
    have heH : e ∈ E(H) := by
      have he_span : e ∈ (G.span G.V E(H)).E := h.1
      rw [G.span_E G.V E(H)] at he_span
      exact he_span.1
    have hV_eq : (G.span G.V E(H)).V = G.V := span_V_eq_self G E(H)
    have hG : G.toGraph.IsLink e x v := by
      refine ⟨hHG.edgeSet_mono heH, ?_, ?_, ?_⟩
      · have := h.2.1; rwa [hV_eq] at this
      · have := h.2.2.1; rwa [hV_eq] at this
      · have := h.2.2.2; rwa [hV_eq] at this
    have hH : H.IsLink e x v := (hHG.isLink_iff heH).mpr hG
    .cons hH (walkSpanToSubgraph hHG hH.right_mem rest)
theorem isFeasible_dualDivision_of_isFeasible {S : Type} [TopologicalSpace S]
    (hS : IsClosedDiscSpace S) {G G_dual : Drawing S} {Δ : Set (Set S)}
    (hDual : IsDiscDualDrawing G G_dual) (_hΔ : IsDivision Δ)
    (hΔ_union : divisionUnion Δ = G.V ∩ bd S)
    (hFeas : IsFeasible G.toGraph Δ) :
    IsFeasible G_dual.toGraph (dualDivision (bd S) (G_dual.V ∩ bd S) Δ) := by
  classical
  have : T2Space S := t2Space_of_isClosedDiscSpace hS
  have : LocallyPathConnectedSpace S := locallyPathConnectedSpace_of_isClosedDiscSpace hS
  let U := G_dual.V ∩ bd S
  let Δ_star := dualDivision (bd S) U Δ
  have hC : IsOArc (bd S) := hS.isOArc_bd
  have hV_fin : (divisionUnion Δ).Finite := by
    rw [hΔ_union]
    exact G.finite_V.subset inter_subset_left
  have hV_sub : divisionUnion Δ ⊆ bd S := by
    rw [hΔ_union]
    exact inter_subset_right
  have hU : IsDualPointSet (bd S) (divisionUnion Δ) U := by
    rw [hΔ_union]
    exact hDual.2.2.2.2.1
  have hU_sub : U ⊆ bd S \ divisionUnion Δ := isDualPointSet_subset_diff hU
  have hΔ_star_div : IsDivision Δ_star := isDivision_dualDivision hC hV_fin hV_sub hU
  have hΔ_star_union : divisionUnion Δ_star = U := divisionUnion_dualDivision (bd S) U Δ
  obtain ⟨H, _, _, hHG, _, H_comp, hinj_H, hcomp_H, _⟩ := hFeas
  obtain ⟨edgeEquiv, hedge⟩ := hDual.2.2.2.2.2.2
  let Γ' : Drawing S := G.span G.V E(H)
  have hsub_Γ' : Γ'.IsSubdrawing G := Drawing.span_isSubdrawing G G.V E(H)
  have hΓ'_V : Γ'.V = G.V := span_V_eq_self G E(H)
  have hprop_Γ' : Γ'.IsProper := by
    rintro x ⟨hxbd, hxU⟩
    rw [hΓ'_V]
    exact hDual.1 ⟨hxbd, hsub_Γ'.U_subset hxU⟩
  let E_star : Set (Set S) :=
    {e' ∈ G_dual.E | ∃ e : G.E, (edgeEquiv e).1 = e' ∧ e.1 ∉ E(H)}
  let K_star : Graph S (Set S) := G_dual.toGraph.restrict E_star
  have hK_le : K_star ≤ G_dual.toGraph := restrict_le
  have h_walk_imp_equiv : ∀ u₁ ∈ U, ∀ u₂ ∈ U,
      Nonempty (GraphWalk K_star u₁ u₂) → dualEquivRel (bd S) Δ u₁ u₂ := by
    rintro u₁ _ u₂ _ ⟨W⟩ ⟨δ, hδ, v₁, hv₁, v₂, hv₂, hcross⟩
    have hCδ : IsGraphComponent (H_comp δ) H := (hcomp_H δ hδ).1
    have hv₁C : v₁ ∈ V(H_comp δ) := (hcomp_H δ hδ).2 hv₁
    have hv₂C : v₂ ∈ V(H_comp δ) := (hcomp_H δ hδ).2 hv₂
    obtain ⟨W_H⟩ := hCδ.2.1.2 v₁ hv₁C v₂ hv₂C
    obtain ⟨K_H, hKH_comp, hKH_conn, hv₁_KH, hv₂_KH, hKH_sub, hKH_U, _⟩ :=
      exists_compact_connected_of_walk G (hCδ.1.trans hHG) W_H
    obtain ⟨K_W, hKW_comp, hKW_conn, hu₁_KW, hu₂_KW, hKW_sub, hKW_U, _⟩ :=
      exists_compact_connected_of_walk G_dual hK_le W
    obtain ⟨z, hzH, hzW⟩ := discCrossing_of_isClosedDiscSpace hS
      hKH_comp hKW_comp hKH_conn hKW_conn hv₁_KH hv₂_KH hu₁_KW hu₂_KW hcross
    rcases hKH_sub hzH with hzVH | hzEH
    · exact disjoint_left.mp hDual.disjoint_V_dual_U
        ((hCδ.1.trans hHG).vertexSet_mono hzVH) (hKW_U hzW)
    · rcases hKW_sub hzW with hzVW | hzEW
      · obtain ⟨r, hr, hzr⟩ := hDual.2.2.2.1 z hzVW
        exact region_subset hr hzr (hKH_U hzH)
      · simp only [mem_iUnion, exists_prop] at hzEH hzEW
        obtain ⟨e₁, he₁C, hze₁⟩ := hzEH
        obtain ⟨e', he'K, hze'⟩ := hzEW
        have he₁H : e₁ ∈ E(H) := hCδ.1.edgeSet_mono he₁C
        have he₁G : e₁ ∈ G.E := hHG.edgeSet_mono he₁H
        have he'E : e' ∈ E_star := he'K.2
        obtain ⟨_, e₀, rfl, he₀_notH⟩ := he'E
        have hz_cap : z ∈ (edgeEquiv e₀).1 ∩ G.U := ⟨hze', hKH_U hzH⟩
        rw [(hedge e₀).1] at hz_cap
        have heq_e : e₁ = e₀.1 := by
          by_contra hne
          exact disjoint_left.mp (disjoint_edges_of_ne G he₁G e₀.2 hne) hze₁ hz_cap.2
        exact he₀_notH (heq_e ▸ he₁H)
  have h_equiv_imp_walk : ∀ u₁ ∈ U, ∀ u₂ ∈ U,
      dualEquivRel (bd S) Δ u₁ u₂ → Nonempty (GraphWalk K_star u₁ u₂) := by
    intro u₁ hu₁ u₂ hu₂ hequiv
    have hu₁_not_GU : u₁ ∉ G.U := by
      obtain ⟨r, hr, hur⟩ := hDual.2.2.2.1 u₁ hu₁.1
      exact region_subset hr hur
    have hu₂_not_GU : u₂ ∉ G.U := by
      obtain ⟨r, hr, hur⟩ := hDual.2.2.2.1 u₂ hu₂.1
      exact region_subset hr hur
    have hu₁_not_Γ'U : u₁ ∉ Γ'.U := fun h => hu₁_not_GU (hsub_Γ'.U_subset h)
    have hu₂_not_Γ'U : u₂ ∉ Γ'.U := fun h => hu₂_not_GU (hsub_Γ'.U_subset h)
    have hno_cross : ∀ C ∈ graphComponents Γ'.toGraph,
        ∀ v₁ ∈ V(C) ∩ bd S, ∀ v₂ ∈ V(C) ∩ bd S, ¬ CrossesOn (bd S) v₁ v₂ u₁ u₂ := by
      intro C hC v₁ hv₁ v₂ hv₂ hcross
      have hv₁_div : v₁ ∈ divisionUnion Δ := by
        rw [hΔ_union]
        have hv₁_Γ' : v₁ ∈ Γ'.V := hC.1.vertexSet_mono hv₁.1
        rw [hΓ'_V] at hv₁_Γ'
        exact ⟨hv₁_Γ', hv₁.2⟩
      have hv₂_div : v₂ ∈ divisionUnion Δ := by
        rw [hΔ_union]
        have hv₂_Γ' : v₂ ∈ Γ'.V := hC.1.vertexSet_mono hv₂.1
        rw [hΓ'_V] at hv₂_Γ'
        exact ⟨hv₂_Γ', hv₂.2⟩
      obtain ⟨δ₁, hδ₁, hv₁_δ₁⟩ := hv₁_div
      obtain ⟨δ₂, hδ₂, hv₂_δ₂⟩ := hv₂_div
      have hv₁_H : v₁ ∈ V(H) :=
        (hcomp_H δ₁ hδ₁).1.1.vertexSet_mono ((hcomp_H δ₁ hδ₁).2 hv₁_δ₁)
      obtain ⟨W_C⟩ := hC.2.1.2 v₁ hv₁.1 v₂ hv₂.1
      let W_H : GraphWalk H v₁ v₂ := walkSpanToSubgraph hHG hv₁_H (W_C.mono hC.1)
      have hv₂_in_comp1 : v₂ ∈ V(H_comp δ₁) := by
        rw [(hcomp_H δ₁ hδ₁).1.eq_compOf_of_mem ((hcomp_H δ₁ hδ₁).2 hv₁_δ₁)]
        exact ⟨W_H.mem_vertexSet_of_mem_support W_H.end_mem_support, ⟨W_H⟩⟩
      have hv₂_in_comp2 : v₂ ∈ V(H_comp δ₂) := (hcomp_H δ₂ hδ₂).2 hv₂_δ₂
      have hδ_eq : δ₁ = δ₂ := hinj_H hδ₁ hδ₂
        ((hcomp_H δ₁ hδ₁).1.eq_of_mem_mem (hcomp_H δ₂ hδ₂).1 hv₂_in_comp1 hv₂_in_comp2)
      subst hδ_eq
      exact hequiv ⟨δ₁, hδ₁, v₁, hv₁_δ₁, v₂, hv₂_δ₂, hcross⟩
    have hsame_reg := same_region_of_no_component_crosses hS Γ' hprop_Γ'
      hu₁.2 hu₂.2 hu₁_not_Γ'U hu₂_not_Γ'U hno_cross
    let r' := connectedComponentIn (univ \ Γ'.U) u₁
    have hr' : r' ∈ Γ'.R := ⟨u₁, ⟨mem_univ u₁, hu₁_not_Γ'U⟩, rfl⟩
    obtain ⟨r₁, hr₁, hu₁_r₁⟩ := hDual.2.2.2.1 u₁ hu₁.1
    obtain ⟨r₂, hr₂, hu₂_r₂⟩ := hDual.2.2.2.1 u₂ hu₂.1
    have hs₁ : r₁ ⊆ r' := subset_region hr' (region_isPreconnected hr₁)
      (disjoint_left.mpr fun y hy h => region_subset hr₁ hy (hsub_Γ'.U_subset h))
      hu₁_r₁ (mem_connectedComponentIn ⟨mem_univ u₁, hu₁_not_Γ'U⟩)
    have hs₂ : r₂ ⊆ r' := subset_region hr' (region_isPreconnected hr₂)
      (disjoint_left.mpr fun y hy h => region_subset hr₂ hy (hsub_Γ'.U_subset h))
      hu₂_r₂ (by dsimp [r']; rw [hsame_reg]; exact mem_connectedComponentIn ⟨mem_univ u₂, hu₂_not_Γ'U⟩)
    let Z : Set (Set S) := {r ∈ G.R | ∃ w ∈ r ∩ G_dual.V, w ∈ reachSet K_star u₁}
    have hz₁ : r₁ ∈ Z := ⟨hr₁, u₁, ⟨hu₁_r₁, hu₁.1⟩, self_mem_reachSet hu₁.1⟩
    by_contra hnot_walk
    have hz₂ : r₂ ∉ Z := by
      rintro ⟨_, w, ⟨hw_r₂, hw_V⟩, hw_reach⟩
      have hwu₂ : w = u₂ := (hDual.2.2.1 r₂ hr₂).unique ⟨hw_r₂, hw_V⟩ ⟨hu₂_r₂, hu₂.1⟩
      exact hnot_walk (hwu₂ ▸ hw_reach).2
    obtain ⟨e₀, he₀G, he₀_not, a, b, haZ, hbZ, _, _, hia, hib⟩ :=
      disc_theorem_5_1 hS hDual.1 hsub_Γ' hr' hr₁ hz₁ hr₂ hz₂ hs₁ hs₂
    have haR : a ∈ G.R := hia.2.1
    have hbR : b ∈ G.R := hib.2.1
    have hab_ne : a ≠ b := fun h => hbZ (h ▸ haZ)
    have ha_inc : e₀ ⊆ closure a := disc_edge_subset_closure_of_incident hS hDual.1 he₀G haR hia.2.2
    have hb_inc : e₀ ⊆ closure b := disc_edge_subset_closure_of_incident hS hDual.1 he₀G hbR hib.2.2
    have hall_inc : ∀ r ∈ G.R, G.EdgeRegionIncident e₀ r → r = a ∨ r = b := by
      intro r hr hinc
      have hr_inc : e₀ ⊆ closure r := disc_edge_subset_closure_of_incident hS hDual.1 he₀G hr hinc.2.2
      rcases disc_region_incident_two hS hDual.1 he₀G haR hbR hr ha_inc hb_inc hr_inc with
        hab | har | hbr
      · exact (hab_ne hab).elim
      · exact Or.inl har.symm
      · exact Or.inr hbr.symm
    obtain ⟨_, w_a, hwa_mem, hwa_reach⟩ := haZ
    obtain ⟨w_b, hwb_mem, _⟩ := hDual.2.2.1 b hbR
    let e_sub : G.E := ⟨e₀, he₀G⟩
    have hlink_dual : G_dual.toGraph.IsLink (edgeEquiv e_sub).1 w_a w_b :=
      ((hedge e_sub).2.2.2.2 a haR b hbR w_a hwa_mem w_b hwb_mem).mpr ⟨hia, hib, hall_inc⟩
    have he'_star : (edgeEquiv e_sub).1 ∈ E_star := by
      refine ⟨(edgeEquiv e_sub).2, e_sub, rfl, ?_⟩
      intro he₀H
      apply he₀_not
      rw [G.span_E G.V E(H)]
      exact ⟨he₀H, he₀G⟩
    have hlink_K : K_star.IsLink (edgeEquiv e_sub).1 w_a w_b := by
      rw [restrict_isLink]
      exact ⟨he'_star, hlink_dual⟩
    exact hbZ ⟨hbR, w_b, hwb_mem, reachSet_step hwa_reach hlink_K⟩
  change IsFeasible G_dual.toGraph Δ_star
  by_cases hΔ_star_empty : Δ_star = ∅
  · rw [hΔ_star_empty]
    exact isFeasible_empty G_dual.toGraph
  have : Finite Δ_star := hΔ_star_div.1
  obtain ⟨k, ⟨enum₀⟩⟩ := Finite.exists_equiv_fin Δ_star
  let enum : Fin k ≃ Δ_star := enum₀.symm
  have hrep : ∀ i : Fin k, (enum i).1.Nonempty := fun i => hΔ_star_div.2.1 (enum i).1 (enum i).2
  let u₀ : Fin k → S := fun i => (hrep i).some
  have hu₀_mem : ∀ i : Fin k, u₀ i ∈ (enum i).1 := fun i => (hrep i).some_mem
  have hu₀_U : ∀ i : Fin k, u₀ i ∈ U := fun i =>
    hΔ_star_union ▸ ⟨(enum i).1, (enum i).2, hu₀_mem i⟩
  have hu₀_V : ∀ i : Fin k, u₀ i ∈ V(K_star) := fun i => (hu₀_U i).1
  let C_fam : Fin k → Graph S (Set S) := fun i => compOf K_star (u₀ i)
  have hC_comp : ∀ i : Fin k, IsGraphComponent (C_fam i) K_star :=
    fun i => isGraphComponent_compOf (hu₀_V i)
  have hδ_sub_C : ∀ i : Fin k, (enum i).1 ⊆ V(C_fam i) := by
    intro i u hu
    have hu_U : u ∈ U := hΔ_star_union ▸ ⟨(enum i).1, (enum i).2, hu⟩
    have hδ_eq := dualDivision_mem_eq_of_mem hC hV_sub hU_sub (enum i).2 (hu₀_mem i)
    have hequiv : dualEquivRel (bd S) Δ (u₀ i) u := by
      rw [hδ_eq] at hu
      exact hu.2
    exact ⟨hu_U.1, h_equiv_imp_walk (u₀ i) (hu₀_U i) u hu_U hequiv⟩
  have hC_ne : ∀ {i j : Fin k}, i ≠ j → C_fam i ≠ C_fam j := by
    intro i j hne heq
    have hu_in : u₀ j ∈ V(C_fam i) := heq ▸ self_mem_reachSet (hu₀_V j)
    have hequiv : dualEquivRel (bd S) Δ (u₀ i) (u₀ j) :=
      h_walk_imp_equiv (u₀ i) (hu₀_U i) (u₀ j) (hu₀_U j) hu_in.2
    have hδ_eq := dualDivision_mem_eq_of_mem hC hV_sub hU_sub (enum i).2 (hu₀_mem i)
    have hu₀j_in_i : u₀ j ∈ (enum i).1 := by
      rw [hδ_eq]
      exact ⟨hu₀_U j, hequiv⟩
    have hne_δ : (enum i).1 ≠ (enum j).1 := fun h => hne (enum.injective (Subtype.ext h))
    exact (hΔ_star_div.2.2 (enum i).2 (enum j).2 hne_δ).ne_of_mem hu₀j_in_i (hu₀_mem j) rfl
  have hT_exists : ∀ i : Fin k, ∃ T : Graph S (Set S),
      T ≤ C_fam i ∧ V(T) = V(C_fam i) ∧ IsGraphConnected T ∧ IsGraphForest T := by
    intro i
    have hE_fin : E(C_fam i).Finite :=
      G_dual.finite_edges.subset ((hC_comp i).1.trans hK_le).edgeSet_mono
    exact exists_spanning_tree hE_fin (hC_comp i).2.1
  choose T_fam hT_le hT_V hT_conn hT_forest using hT_exists
  have hT_le_Gd : ∀ i : Fin k, T_fam i ≤ G_dual.toGraph :=
    fun i => (hT_le i).trans ((hC_comp i).1.trans hK_le)
  have hT_V_disj : Pairwise fun i j : Fin k => Disjoint V(T_fam i) V(T_fam j) := by
    intro i j hne
    rw [hT_V i, hT_V j]
    exact (hC_comp i).disjoint_vertexSet_of_ne (hC_comp j) (hC_ne hne)
  have hT_E_disj : Pairwise fun i j : Fin k => Disjoint E(T_fam i) E(T_fam j) := by
    intro i j hne
    exact ((hC_comp i).disjoint_edgeSet_of_ne (hC_comp j) (hC_ne hne)).mono
      (hT_le i).edgeSet_mono (hT_le j).edgeSet_mono
  have hT_is_comp_self : ∀ i : Fin k, IsGraphComponent (T_fam i) (T_fam i) :=
    fun i => ⟨le_rfl, hT_conn i, fun C' hle hle' _ => le_antisymm hle' hle⟩
  have hcomp_in_Ti : ∀ (i : Fin k) (K : Graph S (Set S)),
      IsGraphComponent K (T_fam i) ↔ K = T_fam i := by
    intro i K
    refine ⟨fun hK => (hK.2.2 (T_fam i) hK.1 le_rfl (hT_conn i)).symm, ?_⟩
    rintro rfl
    exact hT_is_comp_self i
  let H_star := graphUnionFamily G_dual.toGraph T_fam
  let H_star_comp : Set S → Graph S (Set S) := fun δ =>
    if hδ : δ ∈ Δ_star then T_fam (enum.symm ⟨δ, hδ⟩) else ⊥
  have hΔ_star_sub_Gd : divisionUnion Δ_star ⊆ V(G_dual.toGraph) := by
    rw [hΔ_star_union]
    exact inter_subset_left
  refine ⟨H_star, hΔ_star_div, hΔ_star_sub_Gd,
    graphUnionFamily_le G_dual.toGraph T_fam hT_le_Gd,
    isGraphForest_graphUnionFamily hT_le_Gd hT_V_disj hT_E_disj hT_forest,
    H_star_comp, ?_, ?_, ?_⟩
  · intro δ₁ hδ₁ δ₂ hδ₂ heq
    dsimp only [H_star_comp] at heq
    simp only [hδ₁, hδ₂, ↓reduceDIte] at heq
    let i₁ := enum.symm ⟨δ₁, hδ₁⟩
    let i₂ := enum.symm ⟨δ₂, hδ₂⟩
    have hi_eq : i₁ = i₂ := by
      by_contra hne
      have h_v : u₀ i₁ ∈ V(T_fam i₁) := by rw [hT_V i₁]; exact self_mem_reachSet (hu₀_V i₁)
      have h_v2 : u₀ i₁ ∈ V(T_fam i₂) := heq ▸ h_v
      exact disjoint_left.mp (hT_V_disj hne) h_v h_v2
    exact congrArg Subtype.val (enum.symm.injective hi_eq)
  · intro δ hδ
    dsimp only [H_star_comp]
    simp only [hδ, ↓reduceDIte]
    let i := enum.symm ⟨δ, hδ⟩
    have hi_val : (enum i).1 = δ := congrArg Subtype.val (enum.apply_symm_apply ⟨δ, hδ⟩)
    refine ⟨(isGraphComponent_graphUnionFamily_iff hT_le_Gd hT_V_disj hT_E_disj).mpr
      ⟨i, hT_is_comp_self i⟩, ?_⟩
    rw [hT_V i, ← hi_val]
    exact hδ_sub_C i
  · ext K
    change IsGraphComponent K H_star ↔ K ∈ H_star_comp '' Δ_star
    rw [isGraphComponent_graphUnionFamily_iff hT_le_Gd hT_V_disj hT_E_disj, mem_image]
    constructor
    · rintro ⟨i, hKi⟩
      rw [hcomp_in_Ti i K] at hKi
      subst hKi
      refine ⟨(enum i).1, (enum i).2, ?_⟩
      dsimp only [H_star_comp]
      simp [(enum i).2]
    · rintro ⟨δ, hδ, rfl⟩
      dsimp only [H_star_comp]
      simp only [hδ, ↓reduceDIte]
      exact ⟨enum.symm ⟨δ, hδ⟩, hT_is_comp_self _⟩
theorem theorem_3_2_proof : Statement32 := by
  intro S _ G G_dual Δ hS hConn hΔ hΔ_union hCF hDual
  constructor
  · exact isFeasible_dualDivision_of_isFeasible hS hDual hΔ hΔ_union
  · intro hFeas_dual
    have hDual_symm : IsDiscDualDrawing G_dual G := hDual.symm_of_connected hS hConn
    let U := G_dual.V ∩ bd S
    let Δ_star := dualDivision (bd S) U Δ
    have hC : IsOArc (bd S) := hS.isOArc_bd
    have hV_fin : (divisionUnion Δ).Finite := by
      rw [hΔ_union]
      exact G.finite_V.subset inter_subset_left
    have hV_sub : divisionUnion Δ ⊆ bd S := by
      rw [hΔ_union]
      exact inter_subset_right
    have hU : IsDualPointSet (bd S) (divisionUnion Δ) U := by
      rw [hΔ_union]
      exact hDual.2.2.2.2.1
    have hΔ_star_div : IsDivision Δ_star := isDivision_dualDivision hC hV_fin hV_sub hU
    have hΔ_star_union : divisionUnion Δ_star = G_dual.V ∩ bd S :=
      divisionUnion_dualDivision (bd S) U Δ
    have hFeas_double :=
      isFeasible_dualDivision_of_isFeasible hS hDual_symm hΔ_star_div hΔ_star_union hFeas_dual
    have h_double : dualDivision (bd S) (G.V ∩ bd S) Δ_star = Δ := by
      rw [← hΔ_union]
      exact theorem_2_2_proof (bd S) U Δ hC hΔ hV_fin hV_sub hU hCF
    rwa [h_double] at hFeas_double
end GraphMinor.GM06
end
section
namespace GraphMinor.GM06
open Set Function Topology Metric unitInterval Complex GraphMinor.Surface GraphMinor.GM11

variable {S : Type} [TopologicalSpace S]
theorem compactSpace_of_isClosedDiscSpace (hS : IsClosedDiscSpace S) : CompactSpace S := by
  have : CompactSpace ClosedUnitDisc :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : EuclideanPlane) 1)
  obtain ⟨φ⟩ := hS
  exact φ.compactSpace
theorem exists_disc_complex_chart (hS : IsClosedDiscSpace S) :
    ∃ (h : S → ℂ) (g : ℂ → S),
      Continuous h ∧ Function.Injective h ∧ ContinuousOn g (closedBall 0 1) ∧
      (∀ x : S, h x ∈ closedBall (0 : ℂ) 1) ∧
      (∀ x : S, g (h x) = x) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, h (g z) = z) ∧
      h '' bd S = sphere (0 : ℂ) 1 ∧
      (∀ x : S, x ∈ bd S ↔ ‖h x‖ = 1) ∧
      (∀ x : S, x ∉ bd S ↔ h x ∈ ball (0 : ℂ) 1) := by
  obtain ⟨h, g, hh, hg, hmaps, _, hleft, hright, hbd⟩ := hS.isClosedDisc_univ.exists_chart
  rw [discBd_univ] at hbd
  have hcont : Continuous h := continuousOn_univ.mp hh
  have hgl : ∀ x : S, g (h x) = x := fun x => hleft (mem_univ x)
  have hinj : Function.Injective h := fun x y hxy => by
    rw [← hgl x, ← hgl y, hxy]
  have hmem : ∀ x : S, h x ∈ closedBall (0 : ℂ) 1 := fun x => hmaps (mem_univ x)
  have hbd_iff : ∀ x : S, x ∈ bd S ↔ ‖h x‖ = 1 := by
    intro x
    rw [← mem_sphere_zero_iff_norm, ← hbd, hinj.mem_set_image]
  have hball_iff : ∀ x : S, x ∉ bd S ↔ h x ∈ ball (0 : ℂ) 1 := by
    intro x
    rw [hbd_iff, mem_ball_zero_iff]
    have hle : ‖h x‖ ≤ 1 := mem_closedBall_zero_iff.mp (hmem x)
    exact ⟨fun hne => lt_of_le_of_ne hle hne, fun hlt => hlt.ne⟩
  exact ⟨h, g, hcont, hinj, hg, hmem, hgl, fun z hz => hright hz, hbd, hbd_iff, hball_iff⟩
theorem isOpen_image_ball_of_disc (hS : IsClosedDiscSpace S) {G : ℂ → S}
    (hGc : ContinuousOn G (closedBall (0 : ℂ) 1)) (hGi : InjOn G (closedBall (0 : ℂ) 1))
    {ρ : ℝ} (hρ1 : ρ ≤ 1) :
    IsOpen (G '' ball (0 : ℂ) ρ) := by
  obtain ⟨h, _, hh, hinj, _, _, _, _, _, _, _⟩ := exists_disc_complex_chart hS
  have hsub : ball (0 : ℂ) ρ ⊆ closedBall (0 : ℂ) 1 :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall hρ1)
  have hcomp_c : ContinuousOn (h ∘ G) (ball (0 : ℂ) ρ) :=
    hh.comp_continuousOn (hGc.mono hsub)
  have hcomp_i : InjOn (h ∘ G) (ball (0 : ℂ) ρ) :=
    hinj.comp_injOn (hGi.mono hsub)
  have hopen_C : IsOpen ((h ∘ G) '' ball (0 : ℂ) ρ) :=
    isOpen_image_of_injOn isOpen_ball hcomp_c hcomp_i
  rw [image_comp] at hopen_C
  have hpre : h ⁻¹' (h '' (G '' ball (0 : ℂ) ρ)) = G '' ball (0 : ℂ) ρ :=
    preimage_image_eq _ hinj
  rw [← hpre]
  exact hopen_C.preimage hh
theorem disc_exists_edge_chart (hS : IsClosedDiscSpace S) (H : Drawing S) (hprop : H.IsProper)
    {e : Set S} (he : e ∈ H.E) {γ : I → S} (hγ : Continuous γ) (hγ0 : γ 0 ∈ H.V)
    (hγ1 : γ 1 ∈ H.V) (hinj : InjOn γ (Ioo 0 1)) (hγe : γ '' Ioo 0 1 = e)
    {s t₀ u : I} (ht₀ : t₀ ∈ Ioo (0 : I) 1) (hs : s < t₀) (hu : t₀ < u)
    {O : Set S} (hO : IsOpen O) (hpO : γ t₀ ∈ O) :
    ∃ (G : ℂ → S) (a b : I), ContinuousOn G (closedBall 0 1) ∧ InjOn G (closedBall 0 1) ∧
      s < a ∧ a < t₀ ∧ t₀ < b ∧ b < u ∧ G 0 = γ t₀ ∧
      G '' closedBall (0 : ℂ) 1 ⊆ O \ bd S ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, G z ∈ H.U ↔ z.im = 0) ∧
      G '' {z | z ∈ ball (0 : ℂ) 1 ∧ z.im = 0} = γ '' Ioo a b ∧
      G '' {z | z ∈ closedBall (0 : ℂ) 1 ∧ z.im = 0} = γ '' Icc a b ∧
      ((G (-1) = γ a ∧ G 1 = γ b) ∨ (G (-1) = γ b ∧ G 1 = γ a)) := by
  classical
  have hT2 : T2Space S := t2Space_of_isClosedDiscSpace hS
  have hbd_cl : IsClosed (bd S) := isClosed_bd_of_isClosedDiscSpace hS
  have hpe : γ t₀ ∈ e := hγe ▸ mem_image_of_mem γ ht₀
  have hpbd₀ : γ t₀ ∉ bd S := fun hbd => (he.2.1 hpe).2 (hprop ⟨hbd, (he.2.1 hpe).1⟩)
  have hX₀ := isClosed_U_sdiff_edge H he
  have hmemIoo : ∀ {t : I}, γ t ∈ e → γ t ∉ H.V := fun h => (he.2.1 h).2
  have hend : ∀ {t : I}, t ∉ Ioo (0 : I) 1 → γ t ∈ H.V := by
    intro t ht
    have : t = 0 ∨ t = 1 := by
      by_contra hc
      push Not at hc
      exact ht ⟨unitInterval.pos_iff_ne_zero.mpr hc.1, unitInterval.lt_one_iff_ne_one.mpr hc.2⟩
    rcases this with rfl | rfl
    · exact hγ0
    · exact hγ1
  have hpiece : ∀ {t : I}, γ t = γ t₀ → t = t₀ := by
    intro t ht
    by_cases hti : t ∈ Ioo (0 : I) 1
    · exact hinj hti ht₀ ht
    · exact absurd (ht ▸ hend hti) (hmemIoo hpe)
  let Y₀ : Set S := (H.U \ e) ∪ γ '' {t | t ≤ s ∨ u ≤ t}
  have hY₀ : IsClosed Y₀ :=
    hX₀.union ((isClosed_Iic.union isClosed_Ici).isCompact.image hγ).isClosed
  have hpY₀ : γ t₀ ∉ Y₀ := by
    rintro (h | ⟨t, ht, hte⟩)
    · exact h.2 hpe
    · have := hpiece hte
      subst this
      rcases ht with h | h
      · exact absurd h (not_le.mpr hs)
      · exact absurd h (not_le.mpr hu)
  let O' : Set S := (O \ bd S) ∩ Y₀ᶜ
  have hO' : IsOpen O' := (hO.sdiff hbd_cl).inter hY₀.isOpen_compl
  have hpO' : γ t₀ ∈ O' := ⟨⟨hpO, hpbd₀⟩, hpY₀⟩
  obtain ⟨D, D', hD, hD', hpD', hD'D, hDO', hbdD⟩ :=
    disc_exists_closedDisc_nbhd hS hO' hpO' hpbd₀
  have hDO : ∀ {x}, x ∈ D → x ∉ Y₀ := fun hx => (hDO' hx).2
  have hD_sub_Obd : D ⊆ O \ bd S := fun x hx => (hDO' hx).1
  have hVout : ∀ x ∈ H.V, x ∉ D := fun x hx hxD =>
    hDO hxD (Or.inl ⟨H.V_subset_U hx, fun hxe => (he.2.1 hxe).2 hx⟩)
  have hDclosed : IsClosed D := hD.isClosed
  have hC₁ : IsCompact {t : I | t ≤ t₀ ∧ γ t ∉ D'} :=
    (isClosed_Iic.inter (hD'.isClosed_compl.preimage hγ)).isCompact
  have hC₂ : IsCompact {t : I | t₀ ≤ t ∧ γ t ∉ D'} :=
    (isClosed_Ici.inter (hD'.isClosed_compl.preimage hγ)).isCompact
  obtain ⟨a₀, ⟨hat, hagamma⟩, hamax⟩ := hC₁.exists_isGreatest
    ⟨0, unitInterval.nonneg _, fun h => hVout _ hγ0 (hD'D h)⟩
  obtain ⟨b₀, ⟨htb, hbgamma⟩, hbmin⟩ := hC₂.exists_isLeast
    ⟨1, unitInterval.le_one _, fun h => hVout _ hγ1 (hD'D h)⟩
  have ha₀ : a₀ < t₀ := lt_of_le_of_ne hat fun h => hagamma (h ▸ hpD')
  have hb₀ : t₀ < b₀ := lt_of_le_of_ne htb fun h => hbgamma (h ▸ hpD')
  have hIoo : ∀ t, a₀ < t → t < b₀ → γ t ∈ D' := by
    intro t h₁ h₂
    by_contra hcon
    rcases le_total t t₀ with h | h
    · exact absurd (hamax ⟨h, hcon⟩) (not_le.mpr h₁)
    · exact absurd (hbmin ⟨h, hcon⟩) (not_le.mpr h₂)
  have hab : a₀ < b₀ := ha₀.trans hb₀
  have hclosure : ∀ t ∈ closure (Ioo a₀ b₀), γ t ∈ D := by
    intro t ht
    have h₁ : γ t ∈ closure (γ '' Ioo a₀ b₀) := image_closure_subset_closure_image hγ ⟨t, ht, rfl⟩
    have h₂ : γ '' Ioo a₀ b₀ ⊆ D := by
      rintro _ ⟨v, hv, rfl⟩
      exact hD'D (hIoo v hv.1 hv.2)
    exact hDclosed.closure_subset_iff.mpr h₂ h₁
  have hamem : γ a₀ ∈ D := hclosure a₀ (by rw [closure_Ioo hab.ne]; exact ⟨le_rfl, hab.le⟩)
  have hbmem : γ b₀ ∈ D := hclosure b₀ (by rw [closure_Ioo hab.ne]; exact ⟨hab.le, le_rfl⟩)
  have ha0 : 0 < a₀ := unitInterval.pos_iff_ne_zero.mpr fun h => hVout _ hγ0 (h ▸ hamem)
  have hb1 : b₀ < 1 := unitInterval.lt_one_iff_ne_one.mpr fun h => hVout _ hγ1 (h ▸ hbmem)
  have hIcc : Icc a₀ b₀ ⊆ Ioo 0 1 := fun t ht => ⟨ha0.trans_le ht.1, ht.2.trans_lt hb1⟩
  have habR : (a₀ : ℝ) < b₀ := hab
  have hρmem : ∀ v : I, (a₀ : ℝ) + v.1 * (b₀ - a₀) ∈ Set.Icc (0 : ℝ) 1 := by
    intro v
    have hv₀ := v.2.1
    have hv₁ := v.2.2
    have ha' := a₀.2.1
    have hb' := b₀.2.2
    constructor
    · have : 0 ≤ v.1 * ((b₀ : ℝ) - a₀) := mul_nonneg hv₀ (by linarith)
      linarith
    · have : v.1 * ((b₀ : ℝ) - a₀) ≤ 1 * ((b₀ : ℝ) - a₀) :=
        mul_le_mul_of_nonneg_right hv₁ (by linarith)
      linarith
  let ρ : I → I := fun v => ⟨(a₀ : ℝ) + v.1 * (b₀ - a₀), hρmem v⟩
  have hρ : Continuous ρ := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hρIcc : ∀ v, ρ v ∈ Icc a₀ b₀ := by
    intro v
    have hv₀ := v.2.1
    have hv₁ := v.2.2
    constructor
    · have : 0 ≤ v.1 * ((b₀ : ℝ) - a₀) := mul_nonneg hv₀ (by linarith)
      exact Subtype.mk_le_mk.mpr (by linarith)
    · have : v.1 * ((b₀ : ℝ) - a₀) ≤ 1 * ((b₀ : ℝ) - a₀) :=
        mul_le_mul_of_nonneg_right hv₁ (by linarith)
      exact Subtype.mk_le_mk.mpr (by linarith)
  have hρsurj : ∀ t ∈ Icc a₀ b₀, ∃ v, ρ v = t := by
    intro t ht
    have ht₁ : (a₀ : ℝ) ≤ t := ht.1
    have ht₂ : (t : ℝ) ≤ b₀ := ht.2
    have hd : (0 : ℝ) < b₀ - a₀ := by linarith
    have hv : ((t : ℝ) - a₀) / (b₀ - a₀) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by linarith)⟩
    refine ⟨⟨_, hv⟩, Subtype.ext ?_⟩
    change (a₀ : ℝ) + ((t : ℝ) - a₀) / (b₀ - a₀) * (b₀ - a₀) = t
    field_simp
    ring
  have hρ0 : ρ 0 = a₀ := Subtype.ext (by simp [ρ])
  have hρ1 : ρ 1 = b₀ := Subtype.ext (by simp [ρ])
  have hρinj : Function.Injective ρ := by
    intro v w h
    have h₁ : (a₀ : ℝ) + v.1 * (b₀ - a₀) = a₀ + w.1 * (b₀ - a₀) := congrArg Subtype.val h
    have hd : ((b₀ : ℝ) - a₀) ≠ 0 := by linarith
    exact Subtype.ext (mul_right_cancel₀ hd (add_left_cancel h₁))
  let k : I → S := fun v => γ (ρ v)
  have hk : Continuous k := hγ.comp hρ
  have hkinj : Function.Injective k := fun v w h =>
    hρinj (hinj (hIcc (hρIcc v)) (hIcc (hρIcc w)) h)
  set F : Set S := γ '' Icc a₀ b₀ with hF
  have hFk : F = range k := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨v, rfl⟩ := hρsurj t ht
      exact ⟨v, rfl⟩
    · rintro ⟨v, rfl⟩
      exact ⟨ρ v, hρIcc v, rfl⟩
  have hFline : IsLineWithEnds F (γ a₀) (γ b₀) := by
    rw [hFk]
    refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective k hkinj)
      hk.rangeFactorization, ?_, ?_⟩
    · change k 0 = γ a₀
      simp [k, hρ0]
    · change k 1 = γ b₀
      simp [k, hρ1]
  have hFD : F ⊆ D := by
    rintro _ ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht.1 with rfl | h₁
    · exact hamem
    rcases eq_or_lt_of_le ht.2 with rfl | h₂
    · exact hbmem
    exact hD'D (hIoo t h₁ h₂)
  have hst : γ a₀ ≠ γ b₀ :=
    fun h => hab.ne (hinj (hIcc ⟨le_rfl, hab.le⟩) (hIcc ⟨hab.le, le_rfl⟩) h)
  have hFcap : F ∩ discBd D = {γ a₀, γ b₀} := by
    rw [← hbdD]
    ext x
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, -, hxD'⟩
      rcases eq_or_lt_of_le ht.1 with rfl | h₁
      · exact Or.inl rfl
      rcases eq_or_lt_of_le ht.2 with rfl | h₂
      · exact Or.inr rfl
      exact absurd (hIoo t h₁ h₂) hxD'
    · rintro (rfl | hx)
      · exact ⟨⟨a₀, ⟨le_rfl, hab.le⟩, rfl⟩, hamem, hagamma⟩
      · rw [mem_singleton_iff.mp hx]
        exact ⟨⟨b₀, ⟨hab.le, le_rfl⟩, rfl⟩, hbmem, hbgamma⟩
  obtain ⟨A₁, A₂, Δ₁, Δ₂, -, hcomp, hΔ₁, -, hunion, -, hbd₁, -, -⟩ :=
    disc_iArc D F (γ a₀) (γ b₀) hD hFD hst hFline hFcap
  have hA₁ : A₁ ⊆ discBd D := by
    have hmem : A₁ ∈ componentsIn (discBd D \ {γ a₀, γ b₀}) := by rw [hcomp]; simp
    obtain ⟨x, -, rfl⟩ := hmem
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hA₁D' : Disjoint A₁ D' := by
    refine disjoint_left.mpr fun x hx hx' => ?_
    have := hA₁ hx
    rw [← hbdD] at this
    exact this.2 hx'
  have hFU : F ⊆ H.U := by
    rintro _ ⟨t, ht, rfl⟩
    exact (he.2.1 (hγe ▸ mem_image_of_mem γ (hIcc ht))).1
  let Y₁ : Set S := (H.U \ e) ∪ γ '' {t | t ≤ a₀ ∨ b₀ ≤ t}
  have hY₁ : IsClosed Y₁ :=
    hX₀.union ((isClosed_Iic.union isClosed_Ici).isCompact.image hγ).isClosed
  have hpY₁ : γ t₀ ∉ Y₁ := by
    rintro (h | ⟨t, ht, hte⟩)
    · exact h.2 hpe
    · have := hpiece hte
      subst this
      rcases ht with h | h
      · exact absurd h (not_le.mpr ha₀)
      · exact absurd h (not_le.mpr hb₀)
  let W : Set S := D' ∩ Y₁ᶜ
  have hW : IsOpen W := hD'.inter hY₁.isOpen_compl
  have hpW : γ t₀ ∈ W := ⟨hpD', hpY₁⟩
  have hWO : ∀ {x}, x ∈ W → x ∉ Y₀ := fun hx => hDO (hD'D hx.1)
  have hW_Obd : W ⊆ O \ bd S := fun x hx => hD_sub_Obd (hD'D hx.1)
  have hpbd : γ t₀ ∈ discBd Δ₁ := by
    rw [hbd₁]
    exact Or.inr (mem_image_of_mem γ ⟨ha₀.le, hb₀.le⟩)
  obtain ⟨p⟩ := hΔ₁.isOArc_discBd
  have hin_univ : Δ₁ ⊆ univ \ discBd (univ : Set S) := by
    rw [discBd_univ]
    intro x hx
    exact ⟨mem_univ x, (hD_sub_Obd (hunion ▸ Or.inl hx)).2⟩
  obtain ⟨c, c', hc, -, -, -, hl, -, -, -, hcp⟩ :=
    exists_disc_collar hΔ₁ hS.isClosedDisc_univ hin_univ p
  have hcinj : InjOn c (closedBall 0 2) := hl.injOn
  let w₀ : Circle := p.symm ⟨γ t₀, hpbd⟩
  have hcw₀ : c w₀ = γ t₀ := by
    rw [hcp]
    simp [w₀]
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : ℝ, Circle.exp θ₀ = w₀ :=
    ⟨Complex.arg (w₀ : ℂ), Circle.exp_arg w₀⟩
  have hw₀c : cis' θ₀ = w₀ := by rw [cis'_eq_exp, hθ₀]
  have hopen : IsOpen (ball (0 : ℂ) 2 ∩ c ⁻¹' W) :=
    (hc.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball hW
  have hmemw : (w₀ : ℂ) ∈ ball (0 : ℂ) 2 ∩ c ⁻¹' W := by
    refine ⟨by simp, ?_⟩
    change c w₀ ∈ W
    rw [hcw₀]
    exact hpW
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen _ hmemw
  obtain ⟨δ₁, hδ₁, hd⟩ := Metric.continuous_iff.mp continuous_cis' θ₀ (r / 2) (by positivity)
  obtain ⟨ε, hε, hεr, hε1⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ r / 2 ∧ ε ≤ 1 / 2 :=
    ⟨min (r / 2) (1 / 2), by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨δ, hδ, hδ₂, hδ1⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < δ₁ ∧ δ ≤ 1 :=
    ⟨min (δ₁ / 2) 1, by positivity, (min_le_left _ _).trans_lt (by linarith), min_le_right _ _⟩
  let m : ℂ → ℂ := fun z => ((1 + ε * z.im : ℝ) : ℂ) * cis' (θ₀ + δ * z.re)
  have hmc : Continuous m := by
    refine Continuous.mul (Complex.continuous_ofReal.comp ?_) (continuous_cis'.comp ?_)
    · exact continuous_const.add (continuous_const.mul Complex.continuous_im)
    · exact continuous_const.add (continuous_const.mul Complex.continuous_re)
  have hbound : ∀ z ∈ closedBall (0 : ℂ) 1, |z.re| ≤ 1 ∧ |z.im| ≤ 1 := fun z hz => by
    have hn : ‖z‖ ≤ 1 := by simpa using hz
    exact ⟨(Complex.abs_re_le_norm z).trans hn, (Complex.abs_im_le_norm z).trans hn⟩
  have hpos : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < 1 + ε * z.im := fun z hz => by
    have h₁ := abs_le.mp (hbound z hz).2
    nlinarith [h₁.1, h₁.2]
  have hmn : ∀ z ∈ closedBall (0 : ℂ) 1, ‖m z‖ = 1 + ε * z.im := fun z hz => by
    simp only [m, norm_mul, norm_cis', mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_pos (hpos z hz)
  have hmball : ∀ z ∈ closedBall (0 : ℂ) 1, m z ∈ ball (w₀ : ℂ) r := by
    intro z hz
    obtain ⟨h₁, h₂⟩ := hbound z hz
    have h₃ : dist (θ₀ + δ * z.re) θ₀ < δ₁ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hδ]
      nlinarith [abs_nonneg z.re]
    have h₄ : ‖cis' (θ₀ + δ * z.re) - w₀‖ < r / 2 := by
      have := hd _ h₃
      rwa [dist_eq_norm, hw₀c] at this
    have h₅ : m z - w₀ = ((ε * z.im : ℝ) : ℂ) * cis' (θ₀ + δ * z.re) + (cis' (θ₀ + δ * z.re) - w₀) := by
      simp only [m]
      push_cast
      ring
    have h₆ : ‖((ε * z.im : ℝ) : ℂ) * cis' (θ₀ + δ * z.re)‖ ≤ r / 2 := by
      rw [norm_mul, norm_cis', mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hε]
      nlinarith [abs_nonneg z.im]
    rw [mem_ball, dist_eq_norm, h₅]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hmW : ∀ z ∈ closedBall (0 : ℂ) 1, m z ∈ ball (0 : ℂ) 2 ∧ c (m z) ∈ W := fun z hz =>
    hball (hmball z hz)
  have hmball2 : ∀ z ∈ closedBall (0 : ℂ) 1, m z ∈ closedBall (0 : ℂ) 2 := fun z hz =>
    ball_subset_closedBall (hmW z hz).1
  let G : ℂ → S := fun z => c (m z)
  have hGc : ContinuousOn G (closedBall 0 1) :=
    hc.comp hmc.continuousOn hmball2
  have hG_Obd : G '' closedBall (0 : ℂ) 1 ⊆ O \ bd S := by
    rintro _ ⟨z, hz, rfl⟩
    exact hW_Obd (hmW z hz).2
  have hGi : InjOn G (closedBall 0 1) := by
    intro y hy z hz hyz
    have h₁ : m y = m z := hcinj (hmball2 y hy) (hmball2 z hz) hyz
    have h₂ : y.im = z.im := by
      have := congrArg norm h₁
      rw [hmn y hy, hmn z hz] at this
      exact mul_left_cancel₀ hε.ne' (add_left_cancel this)
    have h₃ : cis' (θ₀ + δ * y.re) = cis' (θ₀ + δ * z.re) := by
      have hne : ((1 + ε * y.im : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (hpos y hy).ne'
      simp only [m, h₂] at h₁
      rw [h₂] at hne
      exact mul_left_cancel₀ hne h₁
    have h₄ : Circle.exp (θ₀ + δ * y.re) = Circle.exp (θ₀ + δ * z.re) := by
      apply Circle.ext
      rw [← cis'_eq_exp, ← cis'_eq_exp, h₃]
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp h₄
    have h₅ : δ * (y.re - z.re) = k * (2 * Real.pi) := by linarith
    have h₆ : |y.re - z.re| ≤ 2 := by
      have a₁ := abs_le.mp (hbound y hy).1
      have a₂ := abs_le.mp (hbound z hz).1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have h₇ : |(k : ℝ) * (2 * Real.pi)| ≤ 2 := by
      rw [← h₅, abs_mul, abs_of_pos hδ]
      nlinarith [abs_nonneg (y.re - z.re)]
    have hπ := Real.pi_gt_three
    have hk0 : k = 0 := by
      by_contra hk0
      have h₈ : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h₇
      nlinarith
    have h₉ : δ * (y.re - z.re) = 0 := by rw [h₅, hk0]; simp
    have h₁₀ : y.re = z.re := by
      have := (mul_eq_zero.mp h₉).resolve_left hδ.ne'
      linarith
    exact Complex.ext h₁₀ h₂
  have hG0 : G 0 = γ t₀ := by
    change c (m 0) = _
    have : m 0 = w₀ := by simp [m, hw₀c]
    rw [this, hcw₀]
  have hreal : ∀ z ∈ closedBall (0 : ℂ) 1, z.im = 0 → G z ∈ γ '' Ioo a₀ b₀ := by
    intro z hz him
    have hmz : m z = (Circle.exp (θ₀ + δ * z.re) : ℂ) := by
      simp only [m, him, mul_zero, add_zero, Complex.ofReal_one, one_mul]
      exact cis'_eq_exp _
    have hW' := (hmW z hz).2
    have hb : G z ∈ discBd Δ₁ := by
      change c (m z) ∈ _
      rw [hmz, hcp]
      exact (p _).2
    rw [hbd₁] at hb
    rcases hb with hb | ⟨t, ht, hte⟩
    · exact absurd hW'.1 (disjoint_left.mp hA₁D' hb)
    · refine ⟨t, ?_, hte⟩
      refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
      · rintro rfl
        exact hW'.2 (Or.inr ⟨_, Or.inl le_rfl, hte⟩)
      · rintro rfl
        exact hW'.2 (Or.inr ⟨_, Or.inr le_rfl, hte⟩)
  have hUiff : ∀ z ∈ closedBall (0 : ℂ) 1, G z ∈ H.U ↔ z.im = 0 := by
    intro z hz
    constructor
    · intro hzU
      have hW' := (hmW z hz).2
      have hze : G z ∈ e := by
        by_contra hn
        exact hW'.2 (Or.inl ⟨hzU, hn⟩)
      obtain ⟨t, ht, hte⟩ : G z ∈ γ '' Ioo 0 1 := hγe ▸ hze
      have htab : t ∈ Icc a₀ b₀ := by
        by_contra hn
        have : t ≤ a₀ ∨ b₀ ≤ t := by
          by_contra hc'
          push Not at hc'
          exact hn ⟨hc'.1.le, hc'.2.le⟩
        exact hW'.2 (Or.inr ⟨t, this, hte⟩)
      have hb : G z ∈ discBd Δ₁ := by
        rw [hbd₁]
        exact Or.inr ⟨t, htab, hte⟩
      obtain ⟨w, hw⟩ := (show ∃ w : discBd Δ₁, w.1 = G z from ⟨⟨_, hb⟩, rfl⟩)
      have hcw : c (p.symm w) = G z := by
        rw [hcp]
        simpa using hw
      have hwn : ((p.symm w : Circle) : ℂ) ∈ closedBall (0 : ℂ) 2 := by simp
      have heq := hcinj hwn (hmball2 z hz) hcw
      have hn₁ := hmn z hz
      rw [← heq] at hn₁
      simp only [Circle.norm_coe] at hn₁
      have : ε * z.im = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hε.ne'
    · intro him
      obtain ⟨t, ht, hte⟩ := hreal z hz him
      exact hte ▸ hFU ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
  let zv : I → ℂ := fun v => ((2 * v.1 - 1 : ℝ) : ℂ)
  have hzvc : Continuous zv := Complex.continuous_ofReal.comp (by fun_prop)
  have hzvi : Function.Injective zv := fun v w h => by
    have h₁ : 2 * v.1 - 1 = 2 * w.1 - 1 := Complex.ofReal_injective h
    exact Subtype.ext (by linarith)
  have hzvb : ∀ v, zv v ∈ closedBall (0 : ℂ) 1 := fun v => by
    rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have := v.2.1
    have := v.2.2
    constructor <;> linarith
  have hzvim : ∀ v, (zv v).im = 0 := fun v => Complex.ofReal_im _
  have hzvex : ∀ z ∈ closedBall (0 : ℂ) 1, z.im = 0 → ∃ v, z = zv v := by
    intro z hz him
    have h := abs_le.mp (hbound z hz).1
    refine ⟨⟨(z.re + 1) / 2, by linarith [h.1], by linarith [h.2]⟩, Complex.ext ?_ ?_⟩
    · simp [zv]
      ring
    · simp [zv, him]
  have hzvball : ∀ v, v ∈ Ioo (0 : I) 1 ↔ zv v ∈ ball (0 : ℂ) 1 := by
    intro v
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor
    · rintro ⟨h₁, h₂⟩
      have h₁' : (0 : ℝ) < v.1 := h₁
      have h₂' : v.1 < 1 := h₂
      constructor <;> linarith
    · rintro ⟨h₁, h₂⟩
      exact ⟨show (0 : ℝ) < v.1 by linarith, show v.1 < 1 by linarith⟩
  have hIccF : ∀ v, G (zv v) ∈ F := fun v => by
    obtain ⟨t, ht, hte⟩ := hreal _ (hzvb v) (hzvim v)
    exact ⟨t, ⟨ht.1.le, ht.2.le⟩, hte⟩
  have hc₁ : CompactSpace (Icc a₀ b₀) := isCompact_iff_compactSpace.mp isCompact_Icc
  let j : Icc a₀ b₀ → F := fun t => ⟨γ t.1, mem_image_of_mem γ t.2⟩
  have hjc : Continuous j := Continuous.subtype_mk (hγ.comp continuous_subtype_val) _
  have hjb : Function.Bijective j := by
    constructor
    · intro x y hxy
      exact Subtype.ext (hinj (hIcc x.2) (hIcc y.2) (congrArg Subtype.val hxy))
    · rintro ⟨_, t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
  let q : Icc a₀ b₀ ≃ₜ F := hjc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective j hjb)
  let ψ : I → I := fun v => (q.symm ⟨G (zv v), hIccF v⟩).1
  have hψγ : ∀ v, γ (ψ v) = G (zv v) := fun v =>
    congrArg Subtype.val (q.apply_symm_apply ⟨G (zv v), hIccF v⟩)
  have hψc : Continuous ψ := by
    refine continuous_subtype_val.comp (q.symm.continuous.comp (Continuous.subtype_mk ?_ _))
    exact hGc.comp_continuous hzvc hzvb
  have hψi : Function.Injective ψ := fun v w h => by
    have h₁ : G (zv v) = G (zv w) := by rw [← hψγ, ← hψγ, h]
    exact hzvi (hGi (hzvb v) (hzvb w) h₁)
  have hmid : ψ ⟨1 / 2, by norm_num, by norm_num⟩ = t₀ := by
    apply hpiece
    rw [hψγ]
    have : zv ⟨1 / 2, by norm_num, by norm_num⟩ = 0 := by simp [zv]
    rw [this, hG0]
  have hW' : ∀ v, G (zv v) ∉ Y₀ := fun v => hWO (hmW _ (hzvb v)).2
  have hboth : ∀ v, s < ψ v ∧ ψ v < u := by
    intro v
    constructor
    · by_contra hc'
      exact hW' v (Or.inr ⟨ψ v, Or.inl (not_lt.mp hc'), hψγ v⟩)
    · by_contra hc'
      exact hW' v (Or.inr ⟨ψ v, Or.inr (not_lt.mp hc'), hψγ v⟩)
  have hz0 : zv 0 = -1 := by simp [zv]
  have hz1 : zv 1 = 1 := by
    simp only [zv]
    norm_num
  have hmid₀ : (0 : I) < ⟨1 / 2, by norm_num, by norm_num⟩ :=
    show (0 : ℝ) < 1 / 2 by norm_num
  have hmid₁ : (⟨1 / 2, by norm_num, by norm_num⟩ : I) < 1 :=
    show (1 / 2 : ℝ) < 1 by norm_num
  have hrange : ∀ {a b : I}, a ∈ range ψ → b ∈ range ψ → Icc a b ⊆ range ψ := fun ha hb =>
    isPreconnected_range hψc |>.Icc_subset ha hb
  have hseg₁ : ∀ X : Set I, G '' (zv '' X) = γ '' (ψ '' X) := by
    intro X
    rw [image_image, image_image]
    exact image_congr fun v _ => (hψγ v).symm
  have hball' : {z | z ∈ ball (0 : ℂ) 1 ∧ z.im = 0} = zv '' Ioo 0 1 := by
    ext z
    constructor
    · rintro ⟨hz, him⟩
      obtain ⟨v, rfl⟩ := hzvex z (ball_subset_closedBall hz) him
      exact ⟨v, (hzvball v).mpr hz, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨(hzvball v).mp hv, hzvim v⟩
  have hclosed' : {z | z ∈ closedBall (0 : ℂ) 1 ∧ z.im = 0} = zv '' univ := by
    ext z
    constructor
    · rintro ⟨hz, him⟩
      obtain ⟨v, rfl⟩ := hzvex z hz him
      exact ⟨v, mem_univ _, rfl⟩
    · rintro ⟨v, -, rfl⟩
      exact ⟨hzvb v, hzvim v⟩
  rcases Continuous.strictMono_of_inj hψc hψi with hmono | hanti
  · refine ⟨G, ψ 0, ψ 1, hGc, hGi, (hboth 0).1, ?_, ?_, (hboth 1).2, hG0, hG_Obd, hUiff,
      ?_, ?_, Or.inl ?_⟩
    · rw [← hmid]
      exact hmono hmid₀
    · rw [← hmid]
      exact hmono hmid₁
    · rw [hball', hseg₁]
      congr 1
      apply subset_antisymm
      · rintro _ ⟨v, hv, rfl⟩
        exact ⟨hmono hv.1, hmono hv.2⟩
      · rintro t ⟨h₁, h₂⟩
        obtain ⟨v, rfl⟩ := hrange ⟨0, rfl⟩ ⟨1, rfl⟩ (⟨h₁.le, h₂.le⟩ : t ∈ Icc (ψ 0) (ψ 1))
        exact ⟨v, ⟨hmono.lt_iff_lt.mp h₁, hmono.lt_iff_lt.mp h₂⟩, rfl⟩
    · rw [hclosed', hseg₁]
      congr 1
      apply subset_antisymm
      · rintro _ ⟨v, -, rfl⟩
        exact ⟨hmono.monotone v.2.1, hmono.monotone v.2.2⟩
      · rintro t ht
        obtain ⟨v, rfl⟩ := hrange ⟨0, rfl⟩ ⟨1, rfl⟩ ht
        exact ⟨v, mem_univ _, rfl⟩
    · exact ⟨by rw [← hz0, hψγ], by rw [hψγ 1, hz1]⟩
  · refine ⟨G, ψ 1, ψ 0, hGc, hGi, (hboth 1).1, ?_, ?_, (hboth 0).2, hG0, hG_Obd, hUiff,
      ?_, ?_, Or.inr ?_⟩
    · rw [← hmid]
      exact hanti hmid₁
    · rw [← hmid]
      exact hanti hmid₀
    · rw [hball', hseg₁]
      congr 1
      apply subset_antisymm
      · rintro _ ⟨v, hv, rfl⟩
        exact ⟨hanti hv.2, hanti hv.1⟩
      · rintro t ⟨h₁, h₂⟩
        obtain ⟨v, rfl⟩ := hrange ⟨1, rfl⟩ ⟨0, rfl⟩ (⟨h₁.le, h₂.le⟩ : t ∈ Icc (ψ 1) (ψ 0))
        exact ⟨v, ⟨hanti.lt_iff_gt.mp h₂, hanti.lt_iff_gt.mp h₁⟩, rfl⟩
    · rw [hclosed', hseg₁]
      congr 1
      apply subset_antisymm
      · rintro _ ⟨v, -, rfl⟩
        exact ⟨hanti.antitone v.2.2, hanti.antitone v.2.1⟩
      · rintro t ht
        obtain ⟨v, rfl⟩ := hrange ⟨1, rfl⟩ ⟨0, rfl⟩ ht
        exact ⟨v, mem_univ _, rfl⟩
    · exact ⟨by rw [← hz0, hψγ], by rw [hψγ 1, hz1]⟩
theorem disc_sdiff_arc_connectedComponentIn (hS : IsClosedDiscSpace S) {K J : Set S} {v : S}
    (hK : IsClosed K) (hJ : IsLine J) (hJK : J ∩ K ⊆ {v}) (hJbd : J ∩ bd S ⊆ {v})
    {a b : S} (ha : a ∈ (univ \ bd S) \ (K ∪ J)) (hb : b ∈ (univ \ bd S) \ (K ∪ J))
    (hab : b ∈ connectedComponentIn ((univ \ bd S) \ K) a) :
    b ∈ connectedComponentIn ((univ \ bd S) \ (K ∪ J)) a := by
  have : T2Space S := t2Space_of_isClosedDiscSpace hS
  have : CompactSpace S := compactSpace_of_isClosedDiscSpace hS
  have hbd_cl : IsClosed (bd S) := isClosed_bd_of_isClosedDiscSpace hS
  obtain ⟨h, g, hh, hinj, hg, hmem, hgl, hgr, hbd_img, _, hball_iff⟩ := exists_disc_complex_chart hS
  obtain ⟨φ⟩ := hJ
  have : CompactSpace J := φ.compactSpace
  let fJ : J → h '' J := fun x => ⟨h x.1, x.1, x.2, rfl⟩
  have hfJ_c : Continuous fJ := Continuous.subtype_mk (hh.comp continuous_subtype_val) _
  have hfJ_b : Function.Bijective fJ := by
    refine ⟨fun x y hxy => Subtype.ext (hinj (congrArg Subtype.val hxy)), ?_⟩
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  let ψJ : I ≃ₜ h '' J := φ.trans (hfJ_c.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fJ hfJ_b))
  let L₁ : Set ℂ := h '' J
  let L₂ : Set ℂ := h '' (K ∪ bd S)
  have hL₁_comp : IsCompact L₁ := isCompact_iff_compactSpace.mpr ψJ.compactSpace
  have hL₂_comp : IsCompact L₂ := ((hK.union hbd_cl).isCompact.image hh)
  have h_inter : L₁ ∩ L₂ ⊆ {h v} := by
    rw [← image_inter hinj]
    rintro _ ⟨x, ⟨hxJ, hxK | hxbd⟩, rfl⟩
    · rw [mem_singleton_iff.mp (hJK ⟨hxJ, hxK⟩)]
      exact rfl
    · rw [mem_singleton_iff.mp (hJbd ⟨hxJ, hxbd⟩)]
      exact rfl
  have h_inter_pre : IsPreconnected (L₁ ∩ L₂) :=
    (subsingleton_singleton.anti h_inter).isPreconnected
  have ha_L₁ : h a ∉ L₁ := by
    rw [hinj.mem_set_image]
    exact fun hJ' => ha.2 (Or.inr hJ')
  have hb_L₁ : h b ∉ L₁ := by
    rw [hinj.mem_set_image]
    exact fun hJ' => hb.2 (Or.inr hJ')
  have ha_L₂ : h a ∉ L₂ := by
    rw [hinj.mem_set_image]
    rintro (hK' | hbd')
    · exact ha.2 (Or.inl hK')
    · exact ha.1.2 hbd'
  have hb_L₂ : h b ∉ L₂ := by
    rw [hinj.mem_set_image]
    rintro (hK' | hbd')
    · exact hb.2 (Or.inl hK')
    · exact hb.1.2 hbd'
  have hab₁ : h b ∈ connectedComponentIn L₁ᶜ (h a) := by
    rw [component_eq_of_arc ψJ ha_L₁ hb_L₁]
    exact mem_connectedComponentIn hb_L₁
  have hab₂ : h b ∈ connectedComponentIn L₂ᶜ (h a) := by
    let C₀ := connectedComponentIn ((univ \ bd S) \ K) a
    have hC₀_pre : IsPreconnected (h '' C₀) :=
      isPreconnected_connectedComponentIn.image _ hh.continuousOn
    have hC₀_sub : h '' C₀ ⊆ L₂ᶜ := by
      rintro _ ⟨x, hx, rfl⟩
      have hx' := connectedComponentIn_subset _ _ hx
      rw [mem_compl_iff, hinj.mem_set_image]
      rintro (hxK | hxbd)
      · exact hx'.2 hxK
      · exact hx'.1.2 hxbd
    have ha_C₀ : h a ∈ h '' C₀ := ⟨a, mem_connectedComponentIn ⟨ha.1, fun hK' => ha.2 (Or.inl hK')⟩, rfl⟩
    have hb_C₀ : h b ∈ h '' C₀ := ⟨b, hab, rfl⟩
    exact hC₀_pre.subset_connectedComponentIn ha_C₀ hC₀_sub hb_C₀
  have hab₁₂ : h b ∈ connectedComponentIn (L₁ ∪ L₂)ᶜ (h a) :=
    janiszewski hL₁_comp hL₂_comp h_inter_pre
      (fun h' => h'.elim ha_L₁ ha_L₂) (fun h' => h'.elim hb_L₁ hb_L₂) hab₁ hab₂
  let C := connectedComponentIn (L₁ ∪ L₂)ᶜ (h a)
  have hC_pre : IsPreconnected C := isPreconnected_connectedComponentIn
  have hC_sub_compl : C ⊆ (L₁ ∪ L₂)ᶜ := connectedComponentIn_subset _ _
  have hC_ball : C ⊆ ball (0 : ℂ) 1 := by
    refine hC_pre.subset_left_of_subset_union isOpen_ball isClosed_closedBall.isOpen_compl
      (disjoint_left.mpr fun z hz₁ hz₂ => hz₂ (ball_subset_closedBall hz₁)) ?_
      ⟨h a, mem_connectedComponentIn (fun h' => h'.elim ha_L₁ ha_L₂), (hball_iff a).mp ha.1.2⟩
    intro z hz
    by_cases hlt : ‖z‖ < 1
    · exact Or.inl (mem_ball_zero_iff.mpr hlt)
    · refine Or.inr ?_
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
      refine lt_of_le_of_ne (not_lt.mp hlt) fun heq => ?_
      have hsph : z ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr heq.symm
      rw [← hbd_img] at hsph
      obtain ⟨x, hxbd, rfl⟩ := hsph
      exact hC_sub_compl hz (Or.inr ⟨x, Or.inr hxbd, rfl⟩)
  have hC_cb : C ⊆ closedBall (0 : ℂ) 1 := hC_ball.trans ball_subset_closedBall
  have hgC_pre : IsPreconnected (g '' C) :=
    hC_pre.image g (hg.mono hC_cb)
  have hgC_sub : g '' C ⊆ (univ \ bd S) \ (K ∪ J) := by
    rintro _ ⟨z, hz, rfl⟩
    have hgz : h (g z) = z := hgr z (hC_cb hz)
    have hz_compl := hC_sub_compl hz
    refine ⟨⟨mem_univ _, fun hbd' => hz_compl (Or.inr ⟨g z, Or.inr hbd', hgz⟩)⟩, ?_⟩
    rintro (hK' | hJ')
    · exact hz_compl (Or.inr ⟨g z, Or.inl hK', hgz⟩)
    · exact hz_compl (Or.inl ⟨g z, hJ', hgz⟩)
  have ha_gC : a ∈ g '' C :=
    ⟨h a, mem_connectedComponentIn (fun h' => h'.elim ha_L₁ ha_L₂), hgl a⟩
  have hb_gC : b ∈ g '' C := ⟨h b, hab₁₂, hgl b⟩
  exact hgC_pre.subset_connectedComponentIn ha_gC hgC_sub hb_gC
end GraphMinor.GM06
end
section
namespace GraphMinor.GM06
open Set Function Topology Metric GraphMinor.Surface unitInterval

private theorem subset_openUnitDisc_of_isPreconnected
    {P : Set EuclideanPlane} (hP : IsPreconnected P)
    (hdisj : Disjoint P UnitCircle) (hinter : (P ∩ OpenUnitDisc).Nonempty) :
    P ⊆ OpenUnitDisc := by
  refine hP.subset_left_of_subset_union Metric.isOpen_ball
    (show IsOpen ClosedUnitDiscᶜ from Metric.isClosed_closedBall.isOpen_compl) ?_ ?_ hinter
  · exact disjoint_left.mpr fun z hz h => h (Metric.ball_subset_closedBall hz)
  · intro z hz
    by_cases hzb : z ∈ OpenUnitDisc
    · exact Or.inl hzb
    · refine Or.inr fun hzc => ?_
      have hle : ‖z‖ ≤ 1 := by simpa [ClosedUnitDisc] using hzc
      have hge : 1 ≤ ‖z‖ := not_lt.mp (by simpa [OpenUnitDisc] using hzb)
      have heq : ‖z‖ = 1 := le_antisymm hle hge
      exact disjoint_left.mp hdisj hz (by simpa [UnitCircle] using heq)
private theorem entry_path_of_plane {S : Type} [TopologicalSpace S]
    (e : ClosedUnitDisc ≃ₜ S) (G : Drawing S) {r : Set S} (hr : r ∈ G.R) {p : S}
    {P : Set EuclideanPlane} {α : C(I, EuclideanPlane)}
    (hP_conn : IsPreconnected P)
    (hP_disj : Disjoint P (UnitCircle ∪ (fun x => (e.symm x).1) '' G.U))
    (hP_inter : (P ∩ (fun x => (e.symm x).1) '' (r \ bd S)).Nonempty)
    (hα0 : α 0 = (e.symm p).1)
    (hαP : ∀ t : I, 0 < (t : ℝ) → α t ∈ P) :
    ∃ α_S : C(I, S), α_S 0 = p ∧ ∀ t : I, 0 < (t : ℝ) → α_S t ∈ r \ bd S := by
  have hbd_img := image_bd_homeomorph e
  rw [bd_closedUnitDisc] at hbd_img
  have hR_sub_open : (fun x => (e.symm x).1) '' (r \ bd S) ⊆ OpenUnitDisc := by
    rintro _ ⟨x, ⟨_, hxbd⟩, rfl⟩
    have hle : ‖(e.symm x).1‖ ≤ 1 := mem_closedBall_zero_iff.mp (e.symm x).2
    have hne : ‖(e.symm x).1‖ ≠ 1 := by
      intro h1
      apply hxbd
      rw [← hbd_img]
      exact ⟨e.symm x, by simpa [UnitCircle] using h1, e.apply_symm_apply x⟩
    simpa [OpenUnitDisc] using lt_of_le_of_ne hle hne
  have hP_open : P ⊆ OpenUnitDisc :=
    subset_openUnitDisc_of_isPreconnected hP_conn
      (hP_disj.mono_right subset_union_left)
      (hP_inter.mono (inter_subset_inter_right P hR_sub_open))
  have hP_disc : P ⊆ ClosedUnitDisc := fun z hz => Metric.ball_subset_closedBall (hP_open hz)
  have hα_disc : ∀ t : I, α t ∈ ClosedUnitDisc := by
    intro t
    rcases eq_or_lt_of_le (t.2.1 : (0 : ℝ) ≤ t) with ht0 | ht
    · have ht_eq : t = 0 := Subtype.ext ht0.symm
      rw [ht_eq, hα0]
      exact (e.symm p).2
    · exact hP_disc (hαP t ht)
  let g : I → ClosedUnitDisc := fun t => ⟨α t, hα_disc t⟩
  have hg_cont : Continuous g := Continuous.subtype_mk α.continuous _
  let A : Set S := e '' (Subtype.val ⁻¹' P)
  have hP'_conn : IsPreconnected (Subtype.val ⁻¹' P : Set ClosedUnitDisc) := by
    refine (IsInducing.subtypeVal :
      IsInducing (Subtype.val : ClosedUnitDisc → EuclideanPlane)).isPreconnected_image.mp ?_
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr hP_disc]
    exact hP_conn
  have hA_conn : IsPreconnected A := hP'_conn.image e e.continuous.continuousOn
  have hA_disj : Disjoint A G.U := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, hxP, rfl⟩ hxU
    exact disjoint_left.mp hP_disj hxP (Or.inr ⟨e x, hxU, by simp⟩)
  have hA_inter : (A ∩ r).Nonempty := by
    rcases hP_inter with ⟨_, hzP, x, ⟨hxr, _⟩, rfl⟩
    exact ⟨x, ⟨e.symm x, hzP, e.apply_symm_apply x⟩, hxr⟩
  have hA_sub : A ⊆ r := region_subset_of_isPreconnected G hr hA_conn hA_disj hA_inter
  refine ⟨⟨e ∘ g, e.continuous.comp hg_cont⟩, ?_, ?_⟩
  · show e (g 0) = p
    have hg0 : g 0 = e.symm p := Subtype.ext hα0
    rw [hg0, e.apply_symm_apply]
  · intro t ht
    refine ⟨hA_sub ⟨g t, hαP t ht, rfl⟩, fun hb => ?_⟩
    rw [← hbd_img] at hb
    obtain ⟨y, hy, hye⟩ := hb
    have hyg : y = g t := e.injective hye
    have hcirc : α t ∈ UnitCircle := by
      have : (y : EuclideanPlane) ∈ UnitCircle := by simpa [UnitCircle] using hy
      rw [hyg] at this
      exact this
    exact disjoint_left.mp hP_disj (hαP t ht) (Or.inl hcirc)
private noncomputable def bdAngle (b : Bool) (t : I) : ℝ :=
  if b then -(Real.pi * (t : ℝ)) else Real.pi * (t : ℝ)
private noncomputable def bdSpoke (c : EuclideanPlane) (b : Bool) (t : I) : EuclideanPlane :=
  complexPlane (complexPlane.symm c * (Circle.exp (bdAngle b t) : ℂ))
private theorem continuous_bdSpoke (c : EuclideanPlane) (b : Bool) :
    Continuous (bdSpoke c b) := by
  unfold bdSpoke bdAngle
  refine complexPlane.continuous.comp
    (continuous_const.mul (continuous_subtype_val.comp (Circle.exp.continuous.comp ?_)))
  cases b <;> dsimp <;> fun_prop
private theorem bdSpoke_zero (c : EuclideanPlane) (b : Bool) :
    bdSpoke c b 0 = c := by
  simp [bdSpoke, bdAngle]
private theorem bdSpoke_mem_unitCircle {c : EuclideanPlane} (hc : c ∈ UnitCircle)
    (b : Bool) (t : I) : bdSpoke c b t ∈ UnitCircle := by
  have hc_norm : ‖complexPlane.symm c‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map]
    simpa [UnitCircle] using hc
  simp only [bdSpoke, UnitCircle, Metric.mem_sphere, dist_zero_right,
    LinearIsometryEquiv.norm_map, norm_mul, hc_norm, one_mul, Circle.norm_coe]
private theorem bdSpoke_injective {c : EuclideanPlane} (hc : c ∈ UnitCircle) (b : Bool) :
    Function.Injective (bdSpoke c b) := by
  have hc_ne : complexPlane.symm c ≠ 0 := by
    intro h0
    have hnorm : ‖complexPlane.symm c‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map]; simpa [UnitCircle] using hc
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  intro s t h
  have h1 := complexPlane.injective h
  have h2 := mul_left_cancel₀ hc_ne h1
  have h3 : Circle.exp (bdAngle b s) = Circle.exp (bdAngle b t) := Subtype.ext h2
  rw [Circle.exp_eq_exp] at h3
  rcases h3 with ⟨m, hm⟩
  have hpi := Real.pi_pos
  have hs0 : 0 ≤ (s : ℝ) := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hm0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm_le : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      cases b <;> dsimp [bdAngle] at hm <;> nlinarith
    · have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast Int.add_one_le_of_lt hgt
      cases b <;> dsimp [bdAngle] at hm <;> nlinarith
  subst hm0
  simp only [Int.cast_zero, zero_mul, add_zero] at hm
  have h_eq : (s : ℝ) = (t : ℝ) := by
    cases b <;> dsimp [bdAngle] at hm <;> nlinarith
  exact Subtype.ext h_eq
private theorem bdSpoke_eq_of_ne {c : EuclideanPlane} (hc : c ∈ UnitCircle)
    {b₁ b₂ : Bool} (hb : b₁ ≠ b₂) {s t : I} (hs : 0 < s) (ht : 0 < t)
    (heq : bdSpoke c b₁ s = bdSpoke c b₂ t) : s = 1 ∧ t = 1 := by
  have hc_ne : complexPlane.symm c ≠ 0 := by
    intro h0
    have hnorm : ‖complexPlane.symm c‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map]; simpa [UnitCircle] using hc
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have h1 := mul_left_cancel₀ hc_ne (complexPlane.injective heq)
  have h2 : Circle.exp (bdAngle b₁ s) = Circle.exp (bdAngle b₂ t) := Subtype.ext h1
  rw [Circle.exp_eq_exp] at h2
  rcases h2 with ⟨m, hm⟩
  have hpi := Real.pi_pos
  have hs0 : 0 < (s : ℝ) := hs
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  have ht0 : 0 < (t : ℝ) := ht
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  cases b₁ <;> cases b₂
  · exact absurd rfl hb
  · dsimp [bdAngle] at hm
    have hm1 : m = 1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hm_le : (m : ℝ) ≤ 0 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith
      · have hm_ge : (2 : ℝ) ≤ m := by exact_mod_cast Int.add_one_le_of_lt hgt
        nlinarith
    subst hm1
    simp only [Int.cast_one, one_mul] at hm
    exact ⟨Subtype.ext (show (s : ℝ) = 1 by nlinarith), Subtype.ext (show (t : ℝ) = 1 by nlinarith)⟩
  · dsimp [bdAngle] at hm
    have hm1 : m = -1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hm_le : (m : ℝ) ≤ -2 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith
      · have hm_ge : (0 : ℝ) ≤ m := by exact_mod_cast Int.add_one_le_of_lt hgt
        nlinarith
    subst hm1
    simp only [Int.cast_neg, Int.cast_one] at hm
    exact ⟨Subtype.ext (show (s : ℝ) = 1 by nlinarith), Subtype.ext (show (t : ℝ) = 1 by nlinarith)⟩
  · exact absurd rfl hb
private theorem unitCircle_subset_range_bdSpoke {c : EuclideanPlane} (hc : c ∈ UnitCircle) :
    UnitCircle ⊆ range (bdSpoke c false) ∪ range (bdSpoke c true) := by
  intro w hw
  have hc_norm : ‖complexPlane.symm c‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map]; simpa [UnitCircle] using hc
  have hw_norm : ‖complexPlane.symm w‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map]; simpa [UnitCircle] using hw
  let zc : Circle := ⟨complexPlane.symm c, mem_sphere_zero_iff_norm.mpr hc_norm⟩
  let zw : Circle := ⟨complexPlane.symm w, mem_sphere_zero_iff_norm.mpr hw_norm⟩
  let q : Circle := zc⁻¹ * zw
  have hq : complexPlane.symm c * (q : ℂ) = complexPlane.symm w :=
    congrArg Subtype.val (mul_inv_cancel_left zc zw)
  have hexp : Circle.exp (Complex.arg (q : ℂ)) = q := Circle.exp_arg q
  have h_le_pi : Complex.arg (q : ℂ) ≤ Real.pi := Complex.arg_le_pi (q : ℂ)
  have h_gt_neg_pi : -Real.pi < Complex.arg (q : ℂ) := Complex.neg_pi_lt_arg (q : ℂ)
  have hpi := Real.pi_pos
  rcases le_or_gt 0 (Complex.arg (q : ℂ)) with hnonneg | hneg
  · left
    let t : I := ⟨Complex.arg (q : ℂ) / Real.pi,
      div_nonneg hnonneg hpi.le, (div_le_one hpi).mpr h_le_pi⟩
    refine ⟨t, ?_⟩
    unfold bdSpoke
    have hmul : bdAngle false t = Complex.arg (q : ℂ) := by
      dsimp [bdAngle, t]; field_simp
    rw [hmul, hexp, hq, LinearIsometryEquiv.apply_symm_apply]
  · right
    let t : I := ⟨(-Complex.arg (q : ℂ)) / Real.pi,
      div_nonneg (by linarith) hpi.le, (div_le_one hpi).mpr (by linarith)⟩
    refine ⟨t, ?_⟩
    unfold bdSpoke
    have hmul : bdAngle true t = Complex.arg (q : ℂ) := by
      dsimp [bdAngle, t]; field_simp
    rw [hmul, hexp, hq, LinearIsometryEquiv.apply_symm_apply]
private theorem endOf_eq (b : Bool) : GM11.endOf b = if b then 1 else 0 := by
  ext
  rw [← GM11.halfPar_zero, GM11.halfPar_coe]
  cases b <;> simp
private def localHalfEdges {S : Type} [TopologicalSpace S]
    (G : Drawing S) (γ : Set S → I → S) (p : S) : Set (Set S × Bool) :=
  {x | x.1 ∈ G.E ∧ γ x.1 (GM11.endOf x.2) = p}
private theorem finite_localHalfEdges {S : Type} [TopologicalSpace S]
    (G : Drawing S) (γ : Set S → I → S) (p : S) :
    (localHalfEdges G γ p).Finite :=
  (G.finite_edges.prod (finite_univ (α := Bool))).subset fun _ hx => ⟨hx.1, mem_univ _⟩
private noncomputable def localSpoke {S : Type} (γ : Set S → I → S)
    (x : Set S × Bool) (t : I) : S :=
  γ x.1 (GM11.halfPar x.2 t)
private theorem localSpoke_zero {S : Type} (γ : Set S → I → S) (x : Set S × Bool) :
    localSpoke γ x 0 = γ x.1 (GM11.endOf x.2) := by
  simp [localSpoke]
private theorem continuous_localSpoke {S : Type} [TopologicalSpace S]
    {G : Drawing S} {γ : Set S → I → S} (hγ : GM11.EdgePar G γ)
    {x : Set S × Bool} (hx : x.1 ∈ G.E) :
    Continuous (localSpoke γ x) :=
  (hγ.cont _ hx).comp (GM11.continuous_halfPar x.2)
private theorem localSpoke_mem_edge {S : Type} [TopologicalSpace S]
    {G : Drawing S} {γ : Set S → I → S} (hγ : GM11.EdgePar G γ)
    {x : Set S × Bool} (hx : x.1 ∈ G.E) {t : I} (ht : 0 < t) :
    localSpoke γ x t ∈ x.1 := by
  have := mem_image_of_mem (γ x.1) (GM11.halfPar_mem_Ioo x.2 ht)
  rwa [hγ.image _ hx] at this
private theorem localSpoke_injective {S : Type} [TopologicalSpace S]
    {G : Drawing S} {γ : Set S → I → S} (hγ : GM11.EdgePar G γ)
    {x : Set S × Bool} (hx : x.1 ∈ G.E) :
    Function.Injective (localSpoke γ x) := by
  intro s t h
  by_cases hs : 0 < s
  · by_cases ht : 0 < t
    · exact GM11.halfPar_injective _
        (hγ.inj _ hx (GM11.halfPar_mem_Ioo _ hs) (GM11.halfPar_mem_Ioo _ ht) h)
    · have ht0 : t = 0 := le_antisymm (not_lt.mp ht) bot_le
      subst ht0
      rw [localSpoke_zero] at h
      have hmem := localSpoke_mem_edge hγ hx hs
      rw [h] at hmem
      have hV : γ x.1 (GM11.endOf x.2) ∈ G.V := by
        rw [endOf_eq]
        cases x.2
        · exact hγ.zero _ hx
        · exact hγ.one _ hx
      exact absurd hV (GM11.edge_notMem_V hx hmem)
  · have hs0 : s = 0 := le_antisymm (not_lt.mp hs) bot_le
    subst hs0
    by_cases ht : 0 < t
    · rw [localSpoke_zero] at h
      have hmem := localSpoke_mem_edge hγ hx ht
      rw [← h] at hmem
      have hV : γ x.1 (GM11.endOf x.2) ∈ G.V := by
        rw [endOf_eq]
        cases x.2
        · exact hγ.zero _ hx
        · exact hγ.one _ hx
      exact absurd hV (GM11.edge_notMem_V hx hmem)
    · exact (le_antisymm (not_lt.mp ht) bot_le).symm
private theorem localSpoke_eq_of_ne {S : Type} [TopologicalSpace S]
    {G : Drawing S} {γ : Set S → I → S} (hγ : GM11.EdgePar G γ)
    {x y : Set S × Bool} (hx : x.1 ∈ G.E) (hy : y.1 ∈ G.E)
    (hxy : x ≠ y) {s t : I} (hs : 0 < s) (ht : 0 < t)
    (h : localSpoke γ x s = localSpoke γ y t) :
    s = 1 ∧ t = 1 := by
  obtain ⟨e, b⟩ := x
  obtain ⟨e', b'⟩ := y
  have h1 := localSpoke_mem_edge hγ hx hs
  have h2 := localSpoke_mem_edge hγ hy ht
  rw [h] at h1
  have he : e = e' := G.edge_eq_of_mem hx hy h1 h2
  subst he
  have hb : b ≠ b' := fun hb => hxy (by rw [hb])
  exact GM11.halfPar_eq_of_ne hb
    (hγ.inj _ hx (GM11.halfPar_mem_Ioo b hs) (GM11.halfPar_mem_Ioo b' ht) h)
private theorem closure_edge_subset_spoke_union {S : Type} [TopologicalSpace S] [T2Space S]
    {G : Drawing S} {γ : Set S → I → S} (hγ : GM11.EdgePar G γ)
    {e : Set S} (he : e ∈ G.E) :
    closure e ⊆ range (localSpoke γ (e, false)) ∪ range (localSpoke γ (e, true)) := by
  have hcl : closure e ⊆ range (γ e) := by
    refine closure_minimal ?_ (isCompact_range (hγ.cont e he)).isClosed
    intro x hx
    rw [← hγ.image e he] at hx
    rcases hx with ⟨t, _, rfl⟩
    exact ⟨t, rfl⟩
  rintro x hx
  obtain ⟨t, rfl⟩ := hcl hx
  rcases le_or_gt (t : ℝ) (1 / 2) with ht | ht
  · left
    let s : I := ⟨2 * (t : ℝ), by linarith [t.2.1], by linarith⟩
    refine ⟨s, ?_⟩
    unfold localSpoke
    congr 1
    ext
    rw [GM11.halfPar_coe]
    simp only [Bool.false_eq_true, ite_false, s]
    ring
  · right
    let s : I := ⟨2 * (1 - (t : ℝ)), by linarith [t.2.2], by linarith⟩
    refine ⟨s, ?_⟩
    unfold localSpoke
    congr 1
    ext
    rw [GM11.halfPar_coe]
    simp only [ite_true, s]
    ring
private noncomputable def vertexBad {S : Type} [TopologicalSpace S]
    (G : Drawing S) (γ : Set S → I → S) (p : S) : Set S :=
  (G.V \ {p}) ∪ ⋃ x ∈ {x : Set S × Bool | x.1 ∈ G.E ∧ x ∉ localHalfEdges G γ p},
    range (localSpoke γ x)
private theorem isClosed_vertexBad {S : Type} [TopologicalSpace S] [T2Space S]
    (G : Drawing S) {γ : Set S → I → S} (hγ : GM11.EdgePar G γ) (p : S) :
    IsClosed (vertexBad G γ p) := by
  have hfin : {x : Set S × Bool | x.1 ∈ G.E ∧ x ∉ localHalfEdges G γ p}.Finite :=
    (G.finite_edges.prod (finite_univ (α := Bool))).subset fun _ hx => ⟨hx.1, mem_univ _⟩
  refine (G.finite_V.subset sdiff_subset).isClosed.union ?_
  exact hfin.isClosed_biUnion fun x hx =>
    (isCompact_range (continuous_localSpoke hγ hx.1)).isClosed
private theorem notMem_vertexBad {S : Type} [TopologicalSpace S]
    (G : Drawing S) {γ : Set S → I → S} (hγ : GM11.EdgePar G γ) {p : S} (hp : p ∈ G.V) :
    p ∉ vertexBad G γ p := by
  rintro (⟨_, hp_ne⟩ | h)
  · exact hp_ne rfl
  · obtain ⟨x, ⟨hxE, hxH⟩, s, hsp⟩ := mem_iUnion₂.mp h
    by_cases hs0 : 0 < s
    · have hmem := localSpoke_mem_edge hγ hxE hs0
      rw [hsp] at hmem
      exact GM11.edge_notMem_V hxE hmem hp
    · have hs_eq : s = 0 := le_antisymm (not_lt.mp hs0) bot_le
      rw [hs_eq, localSpoke_zero] at hsp
      exact hxH ⟨hxE, hsp⟩
private theorem U_sdiff_subset_vertexBad_union_spokes {S : Type} [TopologicalSpace S] [T2Space S]
    (G : Drawing S) {γ : Set S → I → S} (hγ : GM11.EdgePar G γ) (p : S) :
    G.U \ {p} ⊆ vertexBad G γ p ∪
      ⋃ x : localHalfEdges G γ p, range (localSpoke γ x.1) := by
  rintro z ⟨hzU, hzp⟩
  rw [G.U_eq] at hzU
  rcases hzU with hzV | hzE
  · exact Or.inl (Or.inl ⟨hzV, hzp⟩)
  · obtain ⟨e, he, hze⟩ := mem_iUnion₂.mp hzE
    rcases closure_edge_subset_spoke_union hγ he hze with h1 | h1
    · by_cases hm : (e, false) ∈ localHalfEdges G γ p
      · exact Or.inr (mem_iUnion.mpr ⟨⟨(e, false), hm⟩, h1⟩)
      · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨(e, false), ⟨he, hm⟩, h1⟩))
    · by_cases hm : (e, true) ∈ localHalfEdges G γ p
      · exact Or.inr (mem_iUnion.mpr ⟨⟨(e, true), hm⟩, h1⟩)
      · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨(e, true), ⟨he, hm⟩, h1⟩))
theorem exists_region_entry_path_of_mem_U
    {S : Type} [TopologicalSpace S] (G : Drawing S)
    (hDisc : IsClosedDiscSpace S) (hProper : G.IsProper)
    (r : Set S) (hr : r ∈ G.R)
    (p : S) (hp : p ∈ closure r) (hpU : p ∈ G.U) :
    ∃ α : C(I, S), α 0 = p ∧ ∀ t : I, 0 < (t : ℝ) → α t ∈ r \ bd S := by
  classical
  have : T2Space S := t2Space_of_isClosedDiscSpace hDisc
  obtain ⟨e⟩ := hDisc
  have hDisc : IsClosedDiscSpace S := ⟨e⟩
  have : Nonempty S := ⟨e ⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩
  let ι : S → EuclideanPlane := fun x => (e.symm x).1
  have hι_cont : Continuous ι := continuous_subtype_val.comp e.symm.continuous
  have hι_inj : Function.Injective ι := fun x y h => e.symm.injective (Subtype.ext h)
  have hι_closed : IsClosedMap ι :=
    Metric.isClosed_closedBall.isClosedEmbedding_subtypeVal.isClosedMap.comp e.symm.isClosedMap
  have hbd_img := image_bd_homeomorph e
  rw [bd_closedUnitDisc] at hbd_img
  have hbd_closed : IsClosed (bd S) := by
    rw [← hbd_img]
    exact e.isClosedMap _ (Metric.isClosed_sphere.preimage continuous_subtype_val)
  have hι_bd : ∀ x : S, ι x ∈ UnitCircle ↔ x ∈ bd S := by
    intro x
    rw [← hbd_img]
    constructor
    · intro hx
      exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      simpa [ι] using hy
  let U_full : Set EuclideanPlane := UnitCircle ∪ ι '' G.U
  let R_open : Set EuclideanPlane := ι '' (r \ bd S)
  have hr_open : IsOpen r := isOpen_region hDisc G hr
  have hR_open : IsOpen R_open := by
    have h1 : IsOpen (e ⁻¹' (r \ bd S)) :=
      (hr_open.sdiff hbd_closed).preimage e.continuous
    have h2 : Subtype.val '' (e ⁻¹' (r \ bd S)) = R_open := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨e x, hx, by simp [ι]⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨e.symm y, by simpa using hy, rfl⟩
    have hsub : Subtype.val '' (e ⁻¹' (r \ bd S)) ⊆ OpenUnitDisc := by
      rw [h2]
      rintro _ ⟨x, ⟨_, hxbd⟩, rfl⟩
      have hle : ‖ι x‖ ≤ 1 := mem_closedBall_zero_iff.mp (e.symm x).2
      have hne : ‖ι x‖ ≠ 1 := by
        intro hnorm
        exact hxbd ((hι_bd x).mp (by simpa [UnitCircle] using hnorm))
      simpa [OpenUnitDisc] using lt_of_le_of_ne hle hne
    rw [← h2]
    obtain ⟨W, hW, hWeq⟩ := isOpen_induced_iff.mp h1
    have h_eq : Subtype.val '' (e ⁻¹' (r \ bd S)) = W ∩ OpenUnitDisc := by
      ext z
      constructor
      · intro hz
        have hzO := hsub hz
        rcases hz with ⟨x, hx, rfl⟩
        rw [← hWeq] at hx
        exact ⟨hx, hzO⟩
      · rintro ⟨hzW, hzO⟩
        let x : ClosedUnitDisc := ⟨z, Metric.ball_subset_closedBall hzO⟩
        have hx : x ∈ e ⁻¹' (r \ bd S) := by rw [← hWeq]; exact hzW
        exact ⟨x, hx, rfl⟩
    rw [h_eq]
    exact hW.inter Metric.isOpen_ball
  have hR_sub : R_open ⊆ U_fullᶜ := by
    rintro _ ⟨x, ⟨hxr, hxbd⟩, rfl⟩ (h_unit | ⟨y, hyU, hyx⟩)
    · exact hxbd ((hι_bd x).mp h_unit)
    · have hyx' : y = x := hι_inj hyx
      subst hyx'
      rcases hr with ⟨z₀, _, rfl⟩
      exact (connectedComponentIn_subset (univ \ G.U) z₀ hxr).2 hyU
  have hc_cl : ι p ∈ closure R_open := by
    have hp_cl' : p ∈ closure (r \ bd S) := by
      rw [closure_sdiff_bd_eq hDisc hr_open]
      exact hp
    exact image_closure_subset_closure_image hι_cont ⟨p, hp_cl', rfl⟩
  by_cases hpV : p ∈ G.V
  · obtain ⟨γ, hγ⟩ := GM11.exists_edgePar G
    let H := localHalfEdges G γ p
    have : Fintype H := (finite_localHalfEdges G γ p).fintype
    have hBad_closed : IsClosed (vertexBad G γ p) := isClosed_vertexBad G hγ p
    have hp_not_Bad : p ∉ vertexBad G γ p := notMem_vertexBad G hγ hpV
    have hU_sdiff := U_sdiff_subset_vertexBad_union_spokes G hγ p
    have hspoke_sub : ∀ x : H, range (fun t => ι (localSpoke γ x.1 t)) ⊆ U_full := by
      rintro x _ ⟨t, rfl⟩
      right
      refine ⟨localSpoke γ x.1 t, ?_, rfl⟩
      by_cases ht0 : 0 < t
      · exact G.closure_subset_U x.2.1 (subset_closure (localSpoke_mem_edge hγ x.2.1 ht0))
      · have ht_eq : t = 0 := le_antisymm (not_lt.mp ht0) bot_le
        rw [ht_eq, localSpoke_zero, x.2.2]
        exact G.V_subset_U hpV
    by_cases hp_bd : p ∈ bd S
    · 
      have hc_unit : ι p ∈ UnitCircle := (hι_bd p).mpr hp_bd
      let sp : H ⊕ Bool → I → EuclideanPlane := fun i t =>
        match i with
        | .inl x => ι (localSpoke γ x.1 t)
        | .inr b => bdSpoke (ι p) b t
      have h2 : 2 ≤ Fintype.card (H ⊕ Bool) := by
        rw [Fintype.card_sum, Fintype.card_bool]
        omega
      let Bad : Set EuclideanPlane := ι '' vertexBad G γ p
      have hBad : IsClosed Bad := hι_closed _ hBad_closed
      have hcBad : ι p ∉ Bad := by
        rintro ⟨x, hx, hxp⟩
        exact hp_not_Bad (hι_inj hxp ▸ hx)
      have hsp_cont : ∀ i, Continuous (sp i) := by
        rintro (x | b)
        · exact hι_cont.comp (continuous_localSpoke hγ x.2.1)
        · exact continuous_bdSpoke (ι p) b
      have hsp_zero : ∀ i, sp i 0 = ι p := by
        rintro (x | b)
        · simp [sp, localSpoke_zero, x.2.2]
        · exact bdSpoke_zero (ι p) b
      have hsp_inj : ∀ i, Function.Injective (sp i) := by
        rintro (x | b)
        · exact hι_inj.comp (localSpoke_injective hγ x.2.1)
        · exact bdSpoke_injective hc_unit b
      have hsp_disj : ∀ i j, i ≠ j → ∀ s t : I, 0 < s → 0 < t →
          sp i s = sp j t → s = 1 ∧ t = 1 := by
        rintro (x | b₁) (y | b₂) hij s t hs ht heq
        · have hxy : x.1 ≠ y.1 := fun h => hij (congrArg Sum.inl (Subtype.ext h))
          exact localSpoke_eq_of_ne hγ x.2.1 y.2.1 hxy hs ht (hι_inj heq)
        · exfalso
          have hmem_e : localSpoke γ x.1 s ∈ x.1.1 := localSpoke_mem_edge hγ x.2.1 hs
          have hmem_U : localSpoke γ x.1 s ∈ G.U := (x.2.1.2.1 hmem_e).1
          have hnot_V : localSpoke γ x.1 s ∉ G.V := (x.2.1.2.1 hmem_e).2
          have hmem_bd : localSpoke γ x.1 s ∈ bd S := by
            rw [← hι_bd]
            change sp (.inl x) s ∈ UnitCircle
            rw [heq]
            exact bdSpoke_mem_unitCircle hc_unit b₂ t
          exact hnot_V (hProper ⟨hmem_bd, hmem_U⟩)
        · exfalso
          have hmem_e : localSpoke γ y.1 t ∈ y.1.1 := localSpoke_mem_edge hγ y.2.1 ht
          have hmem_U : localSpoke γ y.1 t ∈ G.U := (y.2.1.2.1 hmem_e).1
          have hnot_V : localSpoke γ y.1 t ∉ G.V := (y.2.1.2.1 hmem_e).2
          have hmem_bd : localSpoke γ y.1 t ∈ bd S := by
            rw [← hι_bd]
            change sp (.inl y) t ∈ UnitCircle
            rw [← heq]
            exact bdSpoke_mem_unitCircle hc_unit b₁ s
          exact hnot_V (hProper ⟨hmem_bd, hmem_U⟩)
        · have hb : b₁ ≠ b₂ := fun h => hij (congrArg Sum.inr h)
          exact bdSpoke_eq_of_ne hc_unit hb hs ht heq
      have hsp_sub : ∀ i, range (sp i) ⊆ U_full := by
        rintro (x | b)
        · exact hspoke_sub x
        · rintro _ ⟨t, rfl⟩
          exact Or.inl (bdSpoke_mem_unitCircle hc_unit b t)
      have hU_cover : U_full ⊆ Bad ∪ ⋃ i, range (sp i) := by
        rintro z (hz_unit | ⟨x, hxU, rfl⟩)
        · rcases unitCircle_subset_range_bdSpoke hc_unit hz_unit with h1 | h1
          · exact Or.inr (mem_iUnion.mpr ⟨.inr false, h1⟩)
          · exact Or.inr (mem_iUnion.mpr ⟨.inr true, h1⟩)
        · by_cases hxp : x = p
          · subst hxp
            exact Or.inr (mem_iUnion.mpr ⟨.inr false, ⟨0, bdSpoke_zero (ι x) false⟩⟩)
          · rcases hU_sdiff ⟨hxU, hxp⟩ with hxBad | hxH
            · exact Or.inl ⟨x, hxBad, rfl⟩
            · obtain ⟨y, ⟨t, rfl⟩⟩ := mem_iUnion.mp hxH
              exact Or.inr (mem_iUnion.mpr ⟨.inl y, ⟨t, rfl⟩⟩)
      obtain ⟨P, α, hP_conn, hP_disj, hP_inter, hα0, hαP⟩ :=
        exists_entry_path_of_spokes h2 hR_open hR_sub hc_cl Bad hBad hcBad sp
          hsp_cont hsp_zero hsp_inj hsp_disj hsp_sub hU_cover
      exact entry_path_of_plane e G hr hP_conn hP_disj hP_inter hα0 hαP
    · 
      let Bad : Set EuclideanPlane := UnitCircle ∪ ι '' vertexBad G γ p
      have hBad : IsClosed Bad := Metric.isClosed_sphere.union (hι_closed _ hBad_closed)
      have hcBad : ι p ∉ Bad := by
        rintro (h_unit | ⟨x, hx, hxp⟩)
        · exact hp_bd ((hι_bd p).mp h_unit)
        · exact hp_not_Bad (hι_inj hxp ▸ hx)
      by_cases h2 : 2 ≤ Fintype.card H
      · let sp : H → I → EuclideanPlane := fun x t => ι (localSpoke γ x.1 t)
        have hsp_cont : ∀ x, Continuous (sp x) :=
          fun x => hι_cont.comp (continuous_localSpoke hγ x.2.1)
        have hsp_zero : ∀ x, sp x 0 = ι p := by
          intro x; simp [sp, localSpoke_zero, x.2.2]
        have hsp_inj : ∀ x, Function.Injective (sp x) :=
          fun x => hι_inj.comp (localSpoke_injective hγ x.2.1)
        have hsp_disj : ∀ x y, x ≠ y → ∀ s t : I, 0 < s → 0 < t →
            sp x s = sp y t → s = 1 ∧ t = 1 := by
          intro x y hxy s t hs ht heq
          have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
          exact localSpoke_eq_of_ne hγ x.2.1 y.2.1 hne hs ht (hι_inj heq)
        have hU_cover : U_full ⊆ Bad ∪ ⋃ x, range (sp x) := by
          rintro z (hz_unit | ⟨x, hxU, rfl⟩)
          · exact Or.inl (Or.inl hz_unit)
          · by_cases hxp : x = p
            · subst hxp
              obtain ⟨x₀⟩ : Nonempty H :=
                Fintype.card_pos_iff.mp (lt_of_lt_of_le zero_lt_two h2)
              exact Or.inr (mem_iUnion.mpr ⟨x₀, ⟨0, hsp_zero x₀⟩⟩)
            · rcases hU_sdiff ⟨hxU, hxp⟩ with hxBad | hxH
              · exact Or.inl (Or.inr ⟨x, hxBad, rfl⟩)
              · obtain ⟨y, ⟨t, rfl⟩⟩ := mem_iUnion.mp hxH
                exact Or.inr (mem_iUnion.mpr ⟨y, ⟨t, rfl⟩⟩)
        obtain ⟨P, α, hP_conn, hP_disj, hP_inter, hα0, hαP⟩ :=
          exists_entry_path_of_spokes h2 hR_open hR_sub hc_cl Bad hBad hcBad sp
            hsp_cont hsp_zero hsp_inj hsp_disj hspoke_sub hU_cover
        exact entry_path_of_plane e G hr hP_conn hP_disj hP_inter hα0 hαP
      · by_cases h1 : Fintype.card H = 1
        · obtain ⟨x₀, hx₀⟩ := Fintype.card_eq_one_iff.mp h1
          let sp₀ : I → EuclideanPlane := fun t => ι (localSpoke γ x₀.1 t)
          have hsp_cont : Continuous sp₀ := hι_cont.comp (continuous_localSpoke hγ x₀.2.1)
          have hsp_zero : sp₀ 0 = ι p := by simp [sp₀, localSpoke_zero, x₀.2.2]
          have hsp_inj : Function.Injective sp₀ := hι_inj.comp (localSpoke_injective hγ x₀.2.1)
          have hU_cover : U_full ⊆ Bad ∪ range sp₀ := by
            rintro z (hz_unit | ⟨x, hxU, rfl⟩)
            · exact Or.inl (Or.inl hz_unit)
            · by_cases hxp : x = p
              · subst hxp
                exact Or.inr ⟨0, hsp_zero⟩
              · rcases hU_sdiff ⟨hxU, hxp⟩ with hxBad | hxH
                · exact Or.inl (Or.inr ⟨x, hxBad, rfl⟩)
                · obtain ⟨y, ⟨t, rfl⟩⟩ := mem_iUnion.mp hxH
                  rw [hx₀ y]
                  exact Or.inr ⟨t, rfl⟩
          obtain ⟨P, α, hP_conn, hP_disj, hP_inter, hα0, hαP⟩ :=
            exists_entry_path_of_one_spoke hR_sub hc_cl Bad hBad hcBad sp₀
              hsp_cont hsp_zero hsp_inj (hspoke_sub x₀) hU_cover
          exact entry_path_of_plane e G hr hP_conn hP_disj hP_inter hα0 hαP
        · have h0 : Fintype.card H = 0 := by omega
          have hH_empty : IsEmpty H := Fintype.card_eq_zero_iff.mp h0
          have hU_cover : U_full \ {ι p} ⊆ Bad := by
            rintro z ⟨hz_unit | ⟨x, hxU, rfl⟩, hzp⟩
            · exact Or.inl hz_unit
            · have hxp : x ≠ p := fun h => hzp (congrArg ι h)
              rcases hU_sdiff ⟨hxU, hxp⟩ with hxBad | hxH
              · exact Or.inr ⟨x, hxBad, rfl⟩
              · obtain ⟨y, _⟩ := mem_iUnion.mp hxH
                exact False.elim (hH_empty.false y)
          obtain ⟨P, α, hP_conn, hP_disj, hP_inter, hα0, hαP⟩ :=
            exists_entry_path_of_zero_spokes hR_sub hc_cl (Or.inr ⟨p, hpU, rfl⟩)
              Bad hBad hcBad hU_cover
          exact entry_path_of_plane e G hr hP_conn hP_disj hP_inter hα0 hαP
  · 
    have hp_not_bd : p ∉ bd S := fun hbd => hpV (hProper ⟨hbd, hpU⟩)
    have hpE_mem : ∃ e_edge ∈ G.E, p ∈ e_edge := by
      rw [G.U_eq] at hpU
      rcases hpU with hpV' | hpE
      · exact False.elim (hpV hpV')
      · obtain ⟨e_edge, he_edge, hpe⟩ := mem_iUnion₂.mp hpE
        refine ⟨e_edge, he_edge, ?_⟩
        rw [← G.closure_diff_V he_edge]
        exact ⟨hpe, hpV⟩
    rcases hpE_mem with ⟨e_edge, he_edge, hpe⟩
    obtain ⟨γ_e, hγ_cont, hγ0, hγ1, hγ_inj, hγ_img⟩ := GM11.exists_edge_param G he_edge
    obtain ⟨t₀, ⟨ht₀0, ht₀1⟩, rfl⟩ : p ∈ γ_e '' Ioo 0 1 := by
      rw [hγ_img]; exact hpe
    have ht₀0_R : 0 < (t₀ : ℝ) := ht₀0
    have ht₀1_R : (t₀ : ℝ) < 1 := ht₀1
    have h_left_mem : ∀ s : I, (1 - (s : ℝ) / 2) * (t₀ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      intro s
      have hs0 := s.2.1
      have hs1 := s.2.2
      constructor <;> nlinarith
    have h_right_mem : ∀ s : I, (t₀ : ℝ) + ((s : ℝ) / 2) * (1 - (t₀ : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
      intro s
      have hs0 := s.2.1
      have hs1 := s.2.2
      constructor <;> nlinarith
    let par : Bool → I → I := fun b s =>
      if b then ⟨(t₀ : ℝ) + ((s : ℝ) / 2) * (1 - (t₀ : ℝ)), h_right_mem s⟩
      else ⟨(1 - (s : ℝ) / 2) * (t₀ : ℝ), h_left_mem s⟩
    have hpar_cont : ∀ b, Continuous (par b) := by
      intro b
      cases b <;> refine Continuous.subtype_mk ?_ _ <;> fun_prop
    have hpar_zero : ∀ b, par b 0 = t₀ := by
      intro b
      cases b <;> ext <;> simp [par]
    have hpar_ioo : ∀ b s, par b s ∈ Ioo (0 : I) 1 := by
      intro b s
      have hs0 := s.2.1
      have hs1 := s.2.2
      cases b
      · constructor
        · show (0 : ℝ) < (1 - (s : ℝ) / 2) * (t₀ : ℝ); nlinarith
        · show (1 - (s : ℝ) / 2) * (t₀ : ℝ) < 1; nlinarith
      · constructor
        · show (0 : ℝ) < (t₀ : ℝ) + ((s : ℝ) / 2) * (1 - (t₀ : ℝ)); nlinarith
        · show (t₀ : ℝ) + ((s : ℝ) / 2) * (1 - (t₀ : ℝ)) < 1; nlinarith
    let sp : Bool → I → EuclideanPlane := fun b s => ι (γ_e (par b s))
    have hsp_cont : ∀ b, Continuous (sp b) :=
      fun b => hι_cont.comp (hγ_cont.comp (hpar_cont b))
    have hsp_zero : ∀ b, sp b 0 = ι (γ_e t₀) := by
      intro b; simp [sp, hpar_zero]
    have hsp_inj : ∀ b, Function.Injective (sp b) := by
      intro b s₁ s₂ heq
      have h1 := hγ_inj (hpar_ioo b s₁) (hpar_ioo b s₂) (hι_inj heq)
      have h2 := congrArg Subtype.val h1
      cases b <;> simp only [par, Bool.false_eq_true, ite_false, ite_true] at h2 <;>
        exact Subtype.ext (by nlinarith)
    have hsp_disj : ∀ b₁ b₂, b₁ ≠ b₂ → ∀ s t : I, 0 < s → 0 < t →
        sp b₁ s = sp b₂ t → s = 1 ∧ t = 1 := by
      intro b₁ b₂ hb s t hs ht heq
      exfalso
      have h1 := hγ_inj (hpar_ioo b₁ s) (hpar_ioo b₂ t) (hι_inj heq)
      have h2 := congrArg Subtype.val h1
      have hs_pos : (0 : ℝ) < s := hs
      have ht_pos : (0 : ℝ) < t := ht
      cases b₁ <;> cases b₂
      · exact hb rfl
      · simp only [par, Bool.false_eq_true, ite_false, ite_true] at h2
        nlinarith
      · simp only [par, Bool.false_eq_true, ite_true, ite_false] at h2
        nlinarith
      · exact hb rfl
    have hsp_sub : ∀ b, range (sp b) ⊆ U_full := by
      rintro b _ ⟨s, rfl⟩
      right
      refine ⟨γ_e (par b s), ?_, rfl⟩
      have hmem_e : γ_e (par b s) ∈ e_edge := by
        rw [← hγ_img]
        exact ⟨par b s, hpar_ioo b s, rfl⟩
      exact (he_edge.2.1 hmem_e).1
    let Far : Set I := {t : I | (t : ℝ) ≤ (t₀ : ℝ) / 2 ∨ (t₀ : ℝ) + (1 - (t₀ : ℝ)) / 2 ≤ (t : ℝ)}
    have hFar_closed : IsClosed Far :=
      (isClosed_le continuous_subtype_val continuous_const).union
        (isClosed_le continuous_const continuous_subtype_val)
    let Bad : Set EuclideanPlane :=
      UnitCircle ∪ ι '' ((G.U \ e_edge) ∪ γ_e '' Far)
    have hBad : IsClosed Bad := by
      refine Metric.isClosed_sphere.union (hι_closed _ ?_)
      exact (GM11.isClosed_U_sdiff_edge G he_edge).union
        (hFar_closed.isCompact.image hγ_cont).isClosed
    have hcBad : ι (γ_e t₀) ∉ Bad := by
      rintro (h_unit | ⟨x, hx, hxe⟩)
      · exact hp_not_bd ((hι_bd (γ_e t₀)).mp h_unit)
      · have hxp : x = γ_e t₀ := hι_inj hxe
        subst hxp
        rcases hx with ⟨_, hnot_e⟩ | ⟨t, htFar, hteq⟩
        · exact hnot_e hpe
        · have ht_ioo : t ∈ Ioo (0 : I) 1 := by
            refine ⟨unitInterval.pos_iff_ne_zero.mpr ?_, unitInterval.lt_one_iff_ne_one.mpr ?_⟩
            · rintro rfl; exact hpV (hteq ▸ hγ0)
            · rintro rfl; exact hpV (hteq ▸ hγ1)
          have h_eq := hγ_inj ht_ioo ⟨ht₀0, ht₀1⟩ hteq
          subst h_eq
          rcases htFar with hle | hge <;> linarith
    have hU_cover : U_full ⊆ Bad ∪ ⋃ b, range (sp b) := by
      rintro z (hz_unit | ⟨x, hxU, rfl⟩)
      · exact Or.inl (Or.inl hz_unit)
      · by_cases hxe : x ∈ e_edge
        · rw [← hγ_img] at hxe
          rcases hxe with ⟨t, _, rfl⟩
          by_cases htFar : t ∈ Far
          · exact Or.inl (Or.inr ⟨γ_e t, Or.inr ⟨t, htFar, rfl⟩, rfl⟩)
          · simp only [Far, mem_ofPred_eq, not_or, not_le] at htFar
            rcases le_or_gt (t : ℝ) (t₀ : ℝ) with hle | hgt
            · right
              refine mem_iUnion.mpr ⟨false, ?_⟩
              let s : I := ⟨2 * (1 - (t : ℝ) / (t₀ : ℝ)),
                by have : (t : ℝ) / (t₀ : ℝ) ≤ 1 := (div_le_one ht₀0_R).mpr hle; linarith,
                by
                  have : (1 / 2 : ℝ) < (t : ℝ) / (t₀ : ℝ) := by
                    rw [div_lt_div_iff₀ zero_lt_two ht₀0_R]; linarith [htFar.1]
                  linarith⟩
              refine ⟨s, ?_⟩
              show ι (γ_e (par false s)) = ι (γ_e t)
              congr 2
              ext
              change (1 - (2 * (1 - (t : ℝ) / (t₀ : ℝ))) / 2) * (t₀ : ℝ) = (t : ℝ)
              field_simp
              ring
            · right
              refine mem_iUnion.mpr ⟨true, ?_⟩
              have h_one_sub : 0 < 1 - (t₀ : ℝ) := by linarith
              let s : I := ⟨2 * ((t : ℝ) - (t₀ : ℝ)) / (1 - (t₀ : ℝ)),
                div_nonneg (by linarith) h_one_sub.le,
                (div_le_one h_one_sub).mpr (by linarith [htFar.2])⟩
              refine ⟨s, ?_⟩
              show ι (γ_e (par true s)) = ι (γ_e t)
              congr 2
              ext
              change (t₀ : ℝ) + ((2 * ((t : ℝ) - (t₀ : ℝ)) / (1 - (t₀ : ℝ))) / 2) *
                (1 - (t₀ : ℝ)) = (t : ℝ)
              field_simp
              ring
        · exact Or.inl (Or.inr ⟨x, Or.inl ⟨hxU, hxe⟩, rfl⟩)
    have h2_bool : 2 ≤ Fintype.card Bool := by simp
    obtain ⟨P, α, hP_conn, hP_disj, hP_inter, hα0, hαP⟩ :=
      exists_entry_path_of_spokes h2_bool hR_open hR_sub hc_cl Bad hBad hcBad sp
        hsp_cont hsp_zero hsp_inj hsp_disj hsp_sub hU_cover
    exact entry_path_of_plane e G hr hP_conn hP_disj hP_inter hα0 hαP
theorem exists_region_entry_path
    {S : Type} [TopologicalSpace S] (G : Drawing S)
    (hDisc : IsClosedDiscSpace S) (hProper : G.IsProper)
    (r : Set S) (hr : r ∈ G.R)
    (p : S) (hp : p ∈ closure r) :
    ∃ α : C(I, S), α 0 = p ∧ ∀ t : I, 0 < (t : ℝ) → α t ∈ r := by
  classical
  have : T2Space S := t2Space_of_isClosedDiscSpace hDisc
  by_cases hpU : p ∈ G.U
  · obtain ⟨α, h0, h1⟩ := exists_region_entry_path_of_mem_U G hDisc hProper r hr p hp hpU
    exact ⟨α, h0, fun t ht => (h1 t ht).1⟩
  · 
    have hpr : p ∈ r := by
      have hp_compl : p ∈ univ \ G.U := ⟨mem_univ p, hpU⟩
      let r' := connectedComponentIn (univ \ G.U) p
      have hr'_mem : r' ∈ G.R := ⟨p, hp_compl, rfl⟩
      have hr'_open : IsOpen r' := isOpen_region hDisc G hr'_mem
      have hp_r' : p ∈ r' := mem_connectedComponentIn hp_compl
      obtain ⟨z, hzr', hzr⟩ := _root_.mem_closure_iff.mp hp r' hr'_open hp_r'
      rcases hr with ⟨z₀, _, rfl⟩
      have h_eq : connectedComponentIn (univ \ G.U) p = connectedComponentIn (univ \ G.U) z₀ :=
        (connectedComponentIn_eq hzr').trans (connectedComponentIn_eq hzr).symm
      rw [← h_eq]
      exact hp_r'
    exact ⟨ContinuousMap.const I p, rfl, fun _ _ => hpr⟩
theorem exists_region_curve
    {S : Type} [TopologicalSpace S] (G : Drawing S)
    (hDisc : IsClosedDiscSpace S) (hProper : G.IsProper)
    (r : Set S) (hr : r ∈ G.R)
    (p : S) (hp : p ∈ closure r)
    (q : S) (hq : q ∈ closure r) :
    ∃ γ : C(I, S), γ 0 = p ∧ γ 1 = q ∧
      ∀ t : I, (t : ℝ) ∈ Set.Ioo (0 : ℝ) 1 → γ t ∈ r := by
  obtain ⟨α_p, hα_p0, hα_pr⟩ := exists_region_entry_path G hDisc hProper r hr p hp
  obtain ⟨α_q, hα_q0, hα_qr⟩ := exists_region_entry_path G hDisc hProper r hr q hq
  have hp1_r : α_p 1 ∈ r := hα_pr 1 zero_lt_one
  have hq1_r : α_q 1 ∈ r := hα_qr 1 zero_lt_one
  have hr_pc : IsPathConnected r := isPathConnected_region hDisc G hr
  obtain ⟨β, hβ_r⟩ := hr_pc.joinedIn (α_p 1) hp1_r (α_q 1) hq1_r
  let P_p : Path p (α_p 1) := ⟨α_p, hα_p0, rfl⟩
  let P_q : Path q (α_q 1) := ⟨α_q, hα_q0, rfl⟩
  let P : Path p q := P_p.trans (β.trans P_q.symm)
  refine ⟨P.toContinuousMap, P.source, P.target, ?_⟩
  intro t ⟨ht0, ht1⟩
  change (P_p.trans (β.trans P_q.symm)) t ∈ r
  rw [Path.trans_apply]
  split_ifs with h1
  · apply hα_pr
    show 0 < 2 * (t : ℝ)
    linarith
  · rw [Path.trans_apply]
    split_ifs with h2
    · exact hβ_r _
    · change α_q (σ ⟨2 * (2 * (t : ℝ) - 1) - 1, _⟩) ∈ r
      apply hα_qr
      show 0 < 1 - (2 * (2 * (t : ℝ) - 1) - 1)
      linarith
end GraphMinor.GM06
end
section
namespace GraphMinor.GM06
open Set Function Topology Metric Graph GraphMinor.Surface GraphMinor.GM11

variable {S : Type} [TopologicalSpace S]
def induceDrawing [T1Space S] (G : Drawing S) (V' : Set S) : Drawing S :=
  G.span V' {e ∈ G.E | closure e ∩ G.V ⊆ V'}
theorem induceDrawing_V [T1Space S] (G : Drawing S) {V' : Set S} (hV' : V' ⊆ G.V) :
    (induceDrawing G V').V = V' := by
  rw [induceDrawing, Drawing.span_V, Drawing.spanV, inter_eq_left.mpr hV']
  refine subset_antisymm (union_subset subset_rfl ?_) subset_union_left
  rintro x hx
  obtain ⟨e, ⟨⟨_, hsub⟩, _⟩, hx_cap⟩ := mem_iUnion₂.mp hx
  exact hsub hx_cap
theorem induceDrawing_E [T1Space S] (G : Drawing S) (V' : Set S) :
    (induceDrawing G V').E = {e ∈ G.E | closure e ∩ G.V ⊆ V'} := by
  rw [induceDrawing, Drawing.span_E]
  ext e
  simp only [mem_inter_iff, mem_ofPred_eq]
  tauto
theorem induceDrawing_U [T1Space S] (G : Drawing S) {V' : Set S} (hV' : V' ⊆ G.V) :
    (induceDrawing G V').U = V' ∪ ⋃ e ∈ (induceDrawing G V').E, e := by
  have h1 : (induceDrawing G V').U =
      (induceDrawing G V').V ∪ ⋃ e ∈ {e ∈ G.E | closure e ∩ G.V ⊆ V'} ∩ G.E, closure e := rfl
  rw [h1, induceDrawing_V G hV', induceDrawing_E]
  ext x
  simp only [mem_union, mem_inter_iff, mem_ofPred_eq, mem_iUnion, exists_prop]
  constructor
  · rintro (hxV' | ⟨e, ⟨⟨heG, hsub⟩, _⟩, hxcl⟩)
    · exact Or.inl hxV'
    · by_cases hxV : x ∈ G.V
      · exact Or.inl (hsub ⟨hxcl, hxV⟩)
      · right
        refine ⟨e, ⟨heG, hsub⟩, ?_⟩
        rw [← G.closure_diff_V heG]
        exact ⟨hxcl, hxV⟩
  · rintro (hxV' | ⟨e, ⟨heG, hsub⟩, hxe⟩)
    · exact Or.inl hxV'
    · exact Or.inr ⟨e, ⟨⟨heG, hsub⟩, heG⟩, subset_closure hxe⟩
theorem induceDrawing_U_inter_V [T1Space S] (G : Drawing S) {V' : Set S} (hV' : V' ⊆ G.V) :
    (induceDrawing G V').U ∩ G.V = V' := by
  rw [induceDrawing_U G hV']
  ext x
  simp only [mem_inter_iff, mem_union, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hxV' | ⟨e, heE, hxe⟩, hxV⟩
    · exact hxV'
    · rw [induceDrawing_E] at heE
      have heG : e ∈ G.E := heE.1
      exact ((heG.2.1 hxe).2 hxV).elim
  · intro hxV'
    exact ⟨Or.inl hxV', hV' hxV'⟩
theorem induceDrawing_isSubdrawing [T1Space S] (G : Drawing S) {V' : Set S} (hV' : V' ⊆ G.V) :
    (induceDrawing G V').IsSubdrawing G := by
  refine ⟨?_, ?_⟩
  · rw [induceDrawing_V G hV']
    exact hV'
  · rw [induceDrawing_E]
    exact fun _ he => he.1
theorem induceDrawing_isProper [T1Space S] (G : Drawing S) (hProper : G.IsProper)
    {V' : Set S} (hV' : V' ⊆ G.V) :
    (induceDrawing G V').IsProper := by
  rintro x ⟨hxbd, hxU'⟩
  have hsub := (induceDrawing_isSubdrawing G hV').U_subset
  have hxV : x ∈ G.V := hProper ⟨hxbd, hsub hxU'⟩
  rw [induceDrawing_V G hV', ← induceDrawing_U_inter_V G hV']
  exact ⟨hxU', hxV⟩
theorem induceDrawing_toGraph_eq_induce [T1Space S] (G : Drawing S) {V' : Set S}
    (hV' : V' ⊆ G.V) :
    (induceDrawing G V').toGraph = G.toGraph.induce V' := by
  refine Graph.ext ?_ fun e x y => ?_
  · change (induceDrawing G V').V = V'
    exact induceDrawing_V G hV'
  · change (e ∈ (induceDrawing G V').E ∧ x ∈ (induceDrawing G V').V ∧
        y ∈ (induceDrawing G V').V ∧ closure e ∩ (induceDrawing G V').V = {x, y}) ↔
      (G.toGraph.induce V').IsLink e x y
    rw [induce_isLink, induceDrawing_V G hV', induceDrawing_E]
    constructor
    · rintro ⟨⟨heG, hsub⟩, hxV', hyV', hcap⟩
      have hcap_G : closure e ∩ G.V = {x, y} := by
        rw [← hcap]
        ext z
        simp only [mem_inter_iff]
        exact ⟨fun ⟨hzcl, hzV⟩ => ⟨hzcl, hsub ⟨hzcl, hzV⟩⟩,
          fun ⟨hzcl, hzV'⟩ => ⟨hzcl, hV' hzV'⟩⟩
      exact ⟨⟨heG, hV' hxV', hV' hyV', hcap_G⟩, hxV', hyV'⟩
    · rintro ⟨⟨heG, _, _, hcap_G⟩, hxV', hyV'⟩
      have hsub : closure e ∩ G.V ⊆ V' := by
        rw [hcap_G]
        rintro z (rfl | hzy)
        · exact hxV'
        · rw [mem_singleton_iff.mp hzy]
          exact hyV'
      have hcap : closure e ∩ V' = {x, y} := by
        rw [← hcap_G]
        ext z
        simp only [mem_inter_iff]
        exact ⟨fun ⟨hzcl, hzV'⟩ => ⟨hzcl, hV' hzV'⟩,
          fun ⟨hzcl, hzV⟩ => ⟨hzcl, hsub ⟨hzcl, hzV⟩⟩⟩
      exact ⟨⟨heG, hsub⟩, hxV', hyV', hcap⟩
theorem induceDrawing_toGraph_deleteVerts [T1Space S] (G : Drawing S) (X : Set S) :
    (induceDrawing G (G.V \ X)).toGraph = G.toGraph.deleteVerts X := by
  rw [induceDrawing_toGraph_eq_induce G sdiff_subset]
  refine Graph.ext ?_ fun e x y => ?_
  · rw [vertexSet_deleteVerts]
    rfl
  · rw [induce_isLink, deleteVerts_isLink]
    exact ⟨fun ⟨hl, hx, hy⟩ => ⟨hl, hx.2, hy.2⟩,
      fun ⟨hl, hx, hy⟩ => ⟨hl, ⟨hl.left_mem, hx⟩, ⟨hl.right_mem, hy⟩⟩⟩
theorem induceDrawing_toGraph_of_component [T1Space S] (G : Drawing S)
    {C : Graph S (Set S)} (hC : IsGraphComponent C G.toGraph) :
    (induceDrawing G V(C)).toGraph = C := by
  obtain ⟨x, hx⟩ := hC.2.1.1
  rw [induceDrawing_toGraph_eq_induce G hC.1.vertexSet_mono]
  have heq := hC.eq_compOf_of_mem hx
  rw [heq]
  rfl
theorem induceDrawing_E_of_component [T2Space S] (G : Drawing S)
    {C : Graph S (Set S)} (hC : IsGraphComponent C G.toGraph) :
    (induceDrawing G V(C)).E = E(C) := by
  rw [induceDrawing_E]
  ext e
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨heG, hsub⟩
    obtain ⟨γ, _, h0, _, _, _, _, hlink⟩ := exists_edge_param_isLink G heG
    have h0_cl : γ 0 ∈ closure e ∩ G.V := by
      rw [hlink.2.2.2]; exact mem_insert (γ 0) {γ 1}
    exact ((hC.isLink_iff_of_mem (hsub h0_cl)).mpr hlink).edge_mem
  · intro heC
    obtain ⟨u, v, hlinkC⟩ := C.exists_isLink_of_mem_edgeSet heC
    have hlinkG := hlinkC.mono hC.1
    refine ⟨hlinkG.1, ?_⟩
    rw [hlinkG.2.2.2]
    rintro z (rfl | hzv)
    · exact hlinkC.left_mem
    · rw [mem_singleton_iff.mp hzv]
      exact hlinkC.right_mem
theorem induceDrawing_U_of_component [T2Space S] (G : Drawing S)
    {C : Graph S (Set S)} (hC : IsGraphComponent C G.toGraph) :
    (induceDrawing G V(C)).U = compPointSet C := by
  rw [induceDrawing_U G hC.1.vertexSet_mono, induceDrawing_E_of_component G hC, compPointSet]
theorem isConnected_compPointSet [T2Space S] (G : Drawing S)
    {C : Graph S (Set S)} (hC : IsGraphComponent C G.toGraph) :
    IsConnected (compPointSet C) := by
  obtain ⟨x₀, hx₀⟩ := hC.2.1.1
  have h_join : ∀ z ∈ compPointSet C,
      ∃ K ⊆ compPointSet C, IsConnected K ∧ x₀ ∈ K ∧ z ∈ K := by
    intro z hz
    rcases hz with hzV | hzE
    · obtain ⟨W⟩ := hC.2.1.2 x₀ hx₀ z hzV
      obtain ⟨K, _, hK_conn, hx₀K, hzK, hK_sub, _, _⟩ :=
        exists_compact_connected_of_walk G hC.1 W
      exact ⟨K, hK_sub, hK_conn, hx₀K, hzK⟩
    · simp only [mem_iUnion, exists_prop] at hzE
      rcases hzE with ⟨e, heC, hze⟩
      obtain ⟨u, v, hlinkC⟩ := C.exists_isLink_of_mem_edgeSet heC
      obtain ⟨W⟩ := hC.2.1.2 x₀ hx₀ u hlinkC.left_mem
      obtain ⟨KW, _, hKW_conn, hx₀W, huW, hKW_sub, _, _⟩ :=
        exists_compact_connected_of_walk G hC.1 W
      have hlinkG : G.toGraph.IsLink e u v := hlinkC.mono hC.1
      have hu_cl : u ∈ closure e := by
        have : u ∈ closure e ∩ G.V := by rw [hlinkG.2.2.2]; exact mem_insert u {v}
        exact this.1
      have hcl_sub : closure e ⊆ compPointSet C := by
        rw [compPointSet_eq_closure_union G hC]
        intro y hy
        exact Or.inr (mem_iUnion₂.mpr ⟨e, heC, hy⟩)
      refine ⟨KW ∪ closure e, union_subset hKW_sub hcl_sub,
        hKW_conn.union ⟨u, huW, hu_cl⟩ (isConnected_closure_edge G hlinkG.1),
        Or.inl hx₀W, Or.inr (subset_closure hze)⟩
  choose! K hK_sub hK_conn hx₀K hzK using h_join
  have h_eq : compPointSet C = ⋃₀ (K '' compPointSet C) := by
    ext z
    simp only [mem_sUnion, mem_image, exists_exists_and_eq_and]
    exact ⟨fun hz => ⟨z, hz, hzK z hz⟩, fun ⟨w, hw, hzw⟩ => hK_sub w hw hzw⟩
  refine ⟨⟨x₀, Or.inl hx₀⟩, ?_⟩
  rw [h_eq]
  refine isPreconnected_sUnion x₀ (K '' compPointSet C) ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact hx₀K z hz
  · rintro _ ⟨z, hz, rfl⟩
    exact (hK_conn z hz).isPreconnected
theorem induceDrawing_U_biUnion_components [T2Space S] (G : Drawing S)
    {S_comp : Set (Graph S (Set S))} (hS_comp : S_comp ⊆ graphComponents G.toGraph) :
    let V' := ⋃ C ∈ S_comp, V(C)
    (induceDrawing G V').U = (⋃ C ∈ S_comp, compPointSet C) ∧
      G.U \ (induceDrawing G V').U =
        (⋃ C ∈ graphComponents G.toGraph \ S_comp, compPointSet C) := by
  intro V'
  have hV' : V' ⊆ G.V := iUnion₂_subset fun C hC => (hS_comp hC).1.vertexSet_mono
  have hE_iff : ∀ e, e ∈ (induceDrawing G V').E ↔ ∃ C ∈ S_comp, e ∈ E(C) := by
    intro e
    rw [induceDrawing_E]
    constructor
    · rintro ⟨heG, hsub⟩
      obtain ⟨γ, _, h0, _, _, _, _, hlink⟩ := exists_edge_param_isLink G heG
      have h0_cl : γ 0 ∈ closure e ∩ G.V := by
        rw [hlink.2.2.2]; exact mem_insert (γ 0) {γ 1}
      have h0_V' : γ 0 ∈ V' := hsub h0_cl
      obtain ⟨C, hC_S, h0_C⟩ := mem_iUnion₂.mp h0_V'
      have hC := hS_comp hC_S
      exact ⟨C, hC_S, ((hC.isLink_iff_of_mem h0_C).mpr hlink).edge_mem⟩
    · rintro ⟨C, hC_S, heC⟩
      have hC := hS_comp hC_S
      obtain ⟨u, v, hlinkC⟩ := C.exists_isLink_of_mem_edgeSet heC
      have hlinkG := hlinkC.mono hC.1
      refine ⟨hlinkG.1, ?_⟩
      rw [hlinkG.2.2.2]
      rintro z (rfl | hzv)
      · exact mem_iUnion₂.mpr ⟨C, hC_S, hlinkC.left_mem⟩
      · rw [mem_singleton_iff.mp hzv]
        exact mem_iUnion₂.mpr ⟨C, hC_S, hlinkC.right_mem⟩
  have hU_eq : (induceDrawing G V').U = ⋃ C ∈ S_comp, compPointSet C := by
    rw [induceDrawing_U G hV']
    ext x
    simp only [V', compPointSet, mem_union, mem_iUnion, exists_prop, hE_iff]
    constructor
    · rintro (⟨C, hC_S, hxV⟩ | ⟨e, ⟨C, hC_S, heC⟩, hxe⟩)
      · exact ⟨C, hC_S, Or.inl hxV⟩
      · exact ⟨C, hC_S, Or.inr ⟨e, heC, hxe⟩⟩
    · rintro ⟨C, hC_S, hxV | ⟨e, heC, hxe⟩⟩
      · exact Or.inl ⟨C, hC_S, hxV⟩
      · exact Or.inr ⟨e, ⟨C, hC_S, heC⟩, hxe⟩
  refine ⟨hU_eq, ?_⟩
  rw [hU_eq, ← biUnion_compPointSet_eq_U G]
  ext x
  simp only [mem_sdiff, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨⟨C, hC, hxC⟩, hnot⟩
    refine ⟨C, ⟨hC, fun hC_S => hnot ⟨C, hC_S, hxC⟩⟩, hxC⟩
  · rintro ⟨C, ⟨hC, hnot_S⟩, hxC⟩
    refine ⟨⟨C, hC, hxC⟩, ?_⟩
    rintro ⟨C', hC'_S, hxC'⟩
    have hne : C ≠ C' := fun heq => hnot_S (heq ▸ hC'_S)
    exact disjoint_left.mp (disjoint_compPointSet_of_ne G hC (hS_comp hC'_S) hne) hxC hxC'
theorem exists_subregion_at_point (hS : IsClosedDiscSpace S) {G G₁ : Drawing S}
    (hProper₁ : G₁.IsProper) (hSub : G₁.IsSubdrawing G) (hK₂_closed : IsClosed (G.U \ G₁.U))
    {r' : Set S} (hr' : r' ∈ G₁.R) {a : S} (ha_cl : a ∈ closure r')
    (ha_not : a ∉ G.U \ G₁.U) :
    ∃ r ∈ G.R, r ⊆ r' ∧ a ∈ closure r ∧ (a ∈ r' → a ∈ r) ∧
      ∃ p ∈ r, p ∈ connectedComponentIn (univ \ (G.U \ G₁.U)) a := by
  let K₂ := G.U \ G₁.U
  have h_r'_diff : r' \ K₂ ⊆ univ \ G.U := by
    intro z hz
    exact ⟨mem_univ z, fun hzU => hz.2 ⟨hzU, region_subset hr' hz.1⟩⟩
  by_cases ha_in : a ∈ r'
  · have ha_not_G : a ∉ G.U := fun hzU => ha_not ⟨hzU, region_subset hr' ha_in⟩
    let r := connectedComponentIn (univ \ G.U) a
    have hrG : r ∈ G.R := ⟨a, ⟨mem_univ a, ha_not_G⟩, rfl⟩
    have ha_r : a ∈ r := mem_connectedComponentIn ⟨mem_univ a, ha_not_G⟩
    have hr_sub : r ⊆ r' := by
      rcases hr' with ⟨z₀, _, rfl⟩
      rw [connectedComponentIn_eq ha_in]
      exact connectedComponentIn_mono a (sdiff_subset_sdiff_right hSub.U_subset)
    exact ⟨r, hrG, hr_sub, subset_closure ha_r, fun _ => ha_r,
      a, ha_r, mem_connectedComponentIn ⟨mem_univ a, ha_not⟩⟩
  · obtain ⟨γ, hγ0, hγ_pos⟩ := exists_region_entry_path G₁ hS hProper₁ r' hr' a ha_cl
    have h0_open : (0 : unitInterval) ∈ γ ⁻¹' (univ \ K₂) := by
      change γ 0 ∈ univ \ K₂
      rw [hγ0]
      exact ⟨mem_univ a, ha_not⟩
    have h_open : IsOpen (γ ⁻¹' (univ \ K₂)) :=
      (isOpen_univ.sdiff hK₂_closed).preimage γ.continuous
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp h_open 0 h0_open
    let δ : ℝ := min (1 / 2) (ε / 2)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hε_pos)
    have hδ_le_one : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
    let t₀ : unitInterval := ⟨δ, le_of_lt hδ_pos, hδ_le_one⟩
    have ht₀_pos : (0 : unitInterval) < t₀ := hδ_pos
    have hIcc_sub : γ '' Icc 0 t₀ ⊆ univ \ K₂ := by
      rintro _ ⟨t, ht, rfl⟩
      apply hball
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      change |t.1 - 0| < ε
      rw [sub_zero, abs_of_nonneg t.2.1]
      exact lt_of_le_of_lt ht.2 (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε_pos))
    have hIoc_sub : γ '' Ioc 0 t₀ ⊆ univ \ G.U := by
      rintro _ ⟨t, ht, rfl⟩
      exact h_r'_diff ⟨hγ_pos t ht.1, (hIcc_sub ⟨t, ⟨le_of_lt ht.1, ht.2⟩, rfl⟩).2⟩
    let p := γ t₀
    have hp_not_G : p ∉ G.U := (hIoc_sub ⟨t₀, ⟨ht₀_pos, le_rfl⟩, rfl⟩).2
    let r := connectedComponentIn (univ \ G.U) p
    have hrG : r ∈ G.R := ⟨p, ⟨mem_univ p, hp_not_G⟩, rfl⟩
    have hp_r : p ∈ r := mem_connectedComponentIn ⟨mem_univ p, hp_not_G⟩
    have hr_sub : r ⊆ r' := by
      rcases hr' with ⟨z₀, _, rfl⟩
      rw [connectedComponentIn_eq (hγ_pos t₀ ht₀_pos)]
      exact connectedComponentIn_mono p (sdiff_subset_sdiff_right hSub.U_subset)
    have hIoc_conn : IsPreconnected (γ '' Ioc 0 t₀) := by
      have h_real : IsPreconnected (Ioc (0 : ℝ) δ) := convex_Ioc 0 δ |>.isPreconnected
      let emb : ℝ → unitInterval := fun x => projIcc 0 1 zero_le_one x
      have hemb_eq : emb '' Ioc 0 δ = Ioc (0 : unitInterval) t₀ := by
        ext t
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt hx.1, hx.2.trans hδ_le_one⟩
          change projIcc 0 1 zero_le_one x ∈ Ioc (0 : unitInterval) t₀
          rw [projIcc_of_mem zero_le_one hx_mem]
          exact hx
        · intro ht
          exact ⟨t.1, ht, projIcc_val zero_le_one t⟩
      rw [← hemb_eq, ← image_comp]
      exact h_real.image _ (γ.continuous.comp continuous_projIcc).continuousOn
    have hIoc_in_r : γ '' Ioc 0 t₀ ⊆ r :=
      hIoc_conn.subset_connectedComponentIn ⟨t₀, ⟨ht₀_pos, le_rfl⟩, rfl⟩ hIoc_sub
    have ha_cl_r : a ∈ closure r := by
      have h0_cl : (0 : unitInterval) ∈ closure (Ioc 0 t₀) := by
        rw [Metric.mem_closure_iff]
        intro η hη
        let s : ℝ := min δ (η / 2)
        have hs_pos : 0 < s := lt_min hδ_pos (half_pos hη)
        have hs_le : s ≤ δ := min_le_left _ _
        have hs_mem : s ∈ unitInterval := ⟨le_of_lt hs_pos, hs_le.trans hδ_le_one⟩
        refine ⟨⟨s, hs_mem⟩, ⟨hs_pos, hs_le⟩, ?_⟩
        rw [dist_comm, Subtype.dist_eq, Real.dist_eq]
        change |s - 0| < η
        rw [sub_zero, abs_of_nonneg (le_of_lt hs_pos)]
        exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη)
      have ha_img : a ∈ closure (γ '' Ioc 0 t₀) := by
        rw [← hγ0]
        exact image_closure_subset_closure_image γ.continuous ⟨0, h0_cl, rfl⟩
      exact closure_mono hIoc_in_r ha_img
    have hIcc_conn : IsPreconnected (γ '' Icc 0 t₀) := by
      have h_real : IsPreconnected (Icc (0 : ℝ) δ) := convex_Icc 0 δ |>.isPreconnected
      let emb : ℝ → unitInterval := fun x => projIcc 0 1 zero_le_one x
      have hemb_eq : emb '' Icc 0 δ = Icc (0 : unitInterval) t₀ := by
        ext t
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hδ_le_one⟩
          change projIcc 0 1 zero_le_one x ∈ Icc (0 : unitInterval) t₀
          rw [projIcc_of_mem zero_le_one hx_mem]
          exact hx
        · intro ht
          exact ⟨t.1, ht, projIcc_val zero_le_one t⟩
      rw [← hemb_eq, ← image_comp]
      exact h_real.image _ (γ.continuous.comp continuous_projIcc).continuousOn
    have hp_comp : p ∈ connectedComponentIn (univ \ K₂) a := by
      refine hIcc_conn.subset_connectedComponentIn ?_ hIcc_sub ⟨t₀, ⟨t₀.2.1, le_rfl⟩, rfl⟩
      exact ⟨0, ⟨le_rfl, t₀.2.1⟩, hγ0⟩
    exact ⟨r, hrG, hr_sub, ha_cl_r, fun h => (ha_in h).elim, p, hp_r, hp_comp⟩
theorem exists_region_of_same_component_compl (hS : IsClosedDiscSpace S) {G G₁ : Drawing S}
    (hProper₁ : G₁.IsProper) (hSub : G₁.IsSubdrawing G) (hK₂_closed : IsClosed (G.U \ G₁.U))
    {r' : Set S} (hr' : r' ∈ G₁.R) {a b : S}
    (ha_cl : a ∈ closure r') (hb_cl : b ∈ closure r')
    (ha_not : a ∉ G.U \ G₁.U) (hb_not : b ∉ G.U \ G₁.U)
    (h_same : b ∈ connectedComponentIn (univ \ (G.U \ G₁.U)) a) :
    ∃ r ∈ G.R, r ⊆ r' ∧ a ∈ closure r ∧ b ∈ closure r ∧
      (a ∈ r' → a ∈ r) ∧ (b ∈ r' → b ∈ r) := by
  let K₁ := G₁.U
  let K₂ := G.U \ G₁.U
  obtain ⟨r_a, hr_a, hr_a_sub, ha_cl_r, ha_in_r, p_a, hp_a_r, hp_a_comp⟩ :=
    exists_subregion_at_point hS hProper₁ hSub hK₂_closed hr' ha_cl ha_not
  obtain ⟨r_b, hr_b, hr_b_sub, hb_cl_r, hb_in_r, p_b, hp_b_r, hp_b_comp⟩ :=
    exists_subregion_at_point hS hProper₁ hSub hK₂_closed hr' hb_cl hb_not
  have hK_union : K₁ ∪ K₂ = G.U := union_sdiff_cancel hSub.U_subset
  have hK_disj : Disjoint K₁ K₂ := disjoint_sdiff_self_right
  have hp_a_not : p_a ∉ K₁ ∪ K₂ := by
    rw [hK_union]
    exact region_subset hr_a hp_a_r
  have hp_b_not : p_b ∉ K₁ ∪ K₂ := by
    rw [hK_union]
    exact region_subset hr_b hp_b_r
  have hp_ab₁ : p_b ∈ connectedComponentIn (univ \ K₁) p_a := by
    have hp_a_r' : p_a ∈ r' := hr_a_sub hp_a_r
    have hp_b_r' : p_b ∈ r' := hr_b_sub hp_b_r
    rcases hr' with ⟨z₀, _, h_r'_eq⟩
    have hp_a_c : p_a ∈ connectedComponentIn (univ \ G₁.U) z₀ := h_r'_eq ▸ hp_a_r'
    have hp_b_c : p_b ∈ connectedComponentIn (univ \ G₁.U) z₀ := h_r'_eq ▸ hp_b_r'
    change p_b ∈ connectedComponentIn (univ \ G₁.U) p_a
    rw [← connectedComponentIn_eq hp_a_c]
    exact hp_b_c
  have hp_ab₂ : p_b ∈ connectedComponentIn (univ \ K₂) p_a := by
    rw [← connectedComponentIn_eq hp_a_comp, connectedComponentIn_eq h_same]
    exact hp_b_comp
  have hp_ab := disc_janiszewski_disjoint hS G₁.isClosed_U hK₂_closed hK_disj
    hp_a_not hp_b_not hp_ab₁ hp_ab₂
  rw [hK_union] at hp_ab
  have hr_eq : r_a = r_b := by
    have h1 : r_a = connectedComponentIn (univ \ G.U) p_a := by
      rcases hr_a with ⟨z₀, _, rfl⟩
      exact connectedComponentIn_eq hp_a_r
    have h2 : r_b = connectedComponentIn (univ \ G.U) p_b := by
      rcases hr_b with ⟨z₀, _, rfl⟩
      exact connectedComponentIn_eq hp_b_r
    rw [h1, h2, connectedComponentIn_eq hp_ab]
  rw [← hr_eq] at hb_cl_r hb_in_r
  exact ⟨r_a, hr_a, hr_a_sub, ha_cl_r, hb_cl_r, ha_in_r, hb_in_r⟩
theorem isPeripheral_inr_iff_inter_bd_nonempty (hS : IsClosedDiscSpace S) {Γ : Drawing S}
    (hProper : Γ.IsProper) (hV_ne : (Γ.V ∩ bd S).Nonempty) {r : Set S} (hr : r ∈ Γ.R) :
    ChainTerm.IsPeripheral Γ (.inr r) ↔ (r ∩ bd S).Nonempty := by
  simp only [ChainTerm.IsPeripheral]
  constructor
  · rintro ⟨_, seg, ⟨⟨z, hz, rfl⟩, _⟩, hseg_sub⟩
    exact ⟨z, hseg_sub (mem_connectedComponentIn hz), hz.1⟩
  · rintro ⟨z, hzr, hzbd⟩
    refine ⟨hr, ?_⟩
    have hz_not_U : z ∉ Γ.U := region_subset hr hzr
    have hz_diff : z ∈ bd S \ (Γ.V ∩ bd S) :=
      ⟨hzbd, fun h => hz_not_U (Γ.V_subset_U h.1)⟩
    have hseg : connectedComponentIn (bd S \ (Γ.V ∩ bd S)) z ∈ segmentsOf (bd S) (Γ.V ∩ bd S) :=
      connectedComponentIn_mem_segmentsOf hS.isOArc_bd
        (Γ.finite_V.subset inter_subset_left) inter_subset_right hV_ne hz_diff
    refine ⟨connectedComponentIn (bd S \ (Γ.V ∩ bd S)) z, hseg, ?_⟩
    have h_diff_sub : bd S \ (Γ.V ∩ bd S) ⊆ univ \ Γ.U := by
      rintro w ⟨hw_bd, hw_not⟩
      exact ⟨mem_univ w, fun hwU => hw_not ⟨hProper ⟨hw_bd, hwU⟩, hw_bd⟩⟩
    rcases hr with ⟨z₀, _, rfl⟩
    rw [connectedComponentIn_eq hzr]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hz_diff)
      ((connectedComponentIn_subset _ _).trans h_diff_sub)
theorem divisionCount_le_of_subset {C : Set S} {Δ' Δ : Set (Set S)}
    (hΔ : IsDivision Δ) (hsub : Δ' ⊆ Δ) (x y : S) :
    divisionCount C Δ' x y ≤ divisionCount C Δ x y := by
  unfold divisionCount
  refine ncard_le_ncard (fun δ hδ => ⟨hsub hδ.1, hδ.2⟩) ?_
  exact hΔ.1.subset fun _ h => h.1
omit [TopologicalSpace S] in
private theorem decide_isVertex_match (t : ChainTerm S) (f : Set S → Set S) :
    decide (match t with | .inl v => .inl v | .inr r' => .inr (f r') : ChainTerm S).IsVertex =
      decide t.IsVertex := by
  cases t <;> rfl
theorem liftChain_of_subdrawing (hS : IsClosedDiscSpace S) {G G₁ : Drawing S}
    (hProper : G.IsProper) (hProper₁ : G₁.IsProper)
    (hSub : G₁.IsSubdrawing G) (hK₂_closed : IsClosed (G.U \ G₁.U))
    (hV₁_ne : (G₁.V ∩ bd S).Nonempty) {U₁ : Set S} (hU₁ : U₁ ⊆ bd S \ G.U)
    (h_same_comp : ∀ a ∈ G₁.U ∪ U₁, ∀ b ∈ G₁.U ∪ U₁,
      b ∈ connectedComponentIn (univ \ (G.U \ G₁.U)) a)
    {x y : S} (hx : x ∈ U₁ ∪ (G₁.V ∩ bd S)) (hy : y ∈ U₁ ∪ (G₁.V ∩ bd S))
    {A : List (ChainTerm S)} (hChain : IsXYChain G₁ x y A) :
    ∃ A_G : List (ChainTerm S), IsXYChain G x y A_G ∧ chainLength A_G = chainLength A := by
  have hm : 0 < A.length := List.length_pos_of_ne_nil hChain.ne_nil
  have hVG_ne : (G.V ∩ bd S).Nonempty :=
    hV₁_ne.mono (inter_subset_inter_left _ hSub.1)
  have hx_mem : x ∈ G₁.U ∪ U₁ := by
    rcases hx with hxU₁ | hxV₁
    · exact Or.inr hxU₁
    · exact Or.inl (G₁.V_subset_U hxV₁.1)
  have hy_mem : y ∈ G₁.U ∪ U₁ := by
    rcases hy with hyU₁ | hyV₁
    · exact Or.inr hyU₁
    · exact Or.inl (G₁.V_subset_U hyV₁.1)
  have h_not_K₂ : ∀ z ∈ G₁.U ∪ U₁, z ∉ G.U \ G₁.U := by
    rintro z (hzG₁ | hzU₁) hzK₂
    · exact hzK₂.2 hzG₁
    · exact (hU₁ hzU₁).2 hzK₂.1
  let leftPt : Fin A.length → S := fun i =>
    match A[i.1]'i.2 with
    | .inl v => v
    | .inr _ =>
      if hi0 : i.1 = 0 then x
      else
        match A[i.1 - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2) with
        | .inl v => v
        | .inr _ => x
  let rightPt : Fin A.length → S := fun i =>
    match A[i.1]'i.2 with
    | .inl v => v
    | .inr _ =>
      if hi1 : i.1 + 1 = A.length then y
      else
        match A[i.1 + 1]'(Nat.lt_of_le_of_ne (Nat.succ_le_of_lt i.2) hi1) with
        | .inl v => v
        | .inr _ => y
  have h_chain_rel : ∀ (j : ℕ) (hj : j + 1 < A.length),
      ChainTerm.AreIncident G₁ A[j] A[j + 1] :=
    fun j hj => List.isChain_iff_getElem.mp hChain.isChain j hj
  have h_left_props : ∀ (i : Fin A.length) (r' : Set S),
      A[i.1]'i.2 = .inr r' → leftPt i ∈ closure r' ∧ leftPt i ∈ G₁.U ∪ U₁ := by
    intro i r' hir
    by_cases hi0 : i.1 = 0
    · have hhead : A.head hChain.ne_nil = A[i.1]'i.2 := by
        rw [List.head_eq_getElem_zero]; congr 1; omega
      have hmatch := hChain.head_matches
      rw [hhead, hir] at hmatch
      have hleft : leftPt i = x := by
        dsimp only [leftPt]; rw [hir]; simp only [hi0, ↓reduceDIte]
      rw [hleft]
      exact ⟨subset_closure hmatch, hx_mem⟩
    · have hprev_lt : i.1 - 1 < A.length := Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2
      have hstep : (i.1 - 1) + 1 < A.length := by omega
      have hinc := h_chain_rel (i.1 - 1) hstep
      have h_idx_eq : A[(i.1 - 1) + 1]'hstep = A[i.1]'i.2 := by congr 1; omega
      rw [h_idx_eq, hir] at hinc
      rcases h_prev : A[i.1 - 1]'hprev_lt with v | r''
      · rw [h_prev] at hinc
        have hleft : leftPt i = v := by
          dsimp only [leftPt]; rw [hir]; simp only [hi0, ↓reduceDIte, h_prev]
        rw [hleft]
        exact ⟨hinc.2.2, Or.inl (G₁.V_subset_U hinc.1)⟩
      · rw [h_prev] at hinc; exact False.elim hinc
  have h_right_props : ∀ (i : Fin A.length) (r' : Set S),
      A[i.1]'i.2 = .inr r' → rightPt i ∈ closure r' ∧ rightPt i ∈ G₁.U ∪ U₁ := by
    intro i r' hir
    by_cases hi1 : i.1 + 1 = A.length
    · have hlast : A.getLast hChain.ne_nil = A[i.1]'i.2 := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      have hmatch := hChain.last_matches
      rw [hlast, hir] at hmatch
      have hright : rightPt i = y := by
        dsimp only [rightPt]; rw [hir]; simp only [hi1, ↓reduceDIte]
      rw [hright]
      exact ⟨subset_closure hmatch, hy_mem⟩
    · have hnext_lt : i.1 + 1 < A.length := Nat.lt_of_le_of_ne (Nat.succ_le_of_lt i.2) hi1
      have hinc := h_chain_rel i.1 hnext_lt
      rw [hir] at hinc
      rcases h_next : A[i.1 + 1]'hnext_lt with v | r''
      · rw [h_next] at hinc
        have hright : rightPt i = v := by
          dsimp only [rightPt]; rw [hir]; simp only [hi1, ↓reduceDIte, h_next]
        rw [hright]
        exact ⟨hinc.2.2, Or.inl (G₁.V_subset_U hinc.1)⟩
      · rw [h_next] at hinc; exact False.elim hinc
  have h_lift_reg : ∀ (i : Fin A.length) (r' : Set S), A[i.1]'i.2 = .inr r' →
      ∃ r ∈ G.R, r ⊆ r' ∧ leftPt i ∈ closure r ∧ rightPt i ∈ closure r ∧
        (leftPt i ∈ r' → leftPt i ∈ r) ∧ (rightPt i ∈ r' → rightPt i ∈ r) := by
    intro i r' hir
    have hr' : r' ∈ G₁.R := by
      have hv := hChain.valid (A[i.1]'i.2) (List.getElem_mem i.2)
      simpa [hir, ChainTerm.IsValid] using hv
    obtain ⟨hl_cl, hl_mem⟩ := h_left_props i r' hir
    obtain ⟨hr_cl, hr_mem⟩ := h_right_props i r' hir
    exact exists_region_of_same_component_compl hS hProper₁ hSub hK₂_closed hr'
      hl_cl hr_cl (h_not_K₂ _ hl_mem) (h_not_K₂ _ hr_mem)
      (h_same_comp _ hl_mem _ hr_mem)
  choose! r_lift hr_lift_R hr_lift_sub hr_lift_left_cl hr_lift_right_cl
    hr_lift_left_in hr_lift_right_in using h_lift_reg
  let termG : Fin A.length → ChainTerm S := fun i =>
    match A[i.1]'i.2 with
    | .inl v => .inl v
    | .inr r' => .inr (r_lift i r')
  let A_G : List (ChainTerm S) := List.ofFn termG
  have hlen_eq : A_G.length = A.length := List.length_ofFn
  have hne_nil : A_G ≠ [] := List.ne_nil_of_length_pos (hlen_eq.symm ▸ hm)
  have hget : ∀ (j : ℕ) (hj : j < A_G.length),
      A_G[j]'hj = termG ⟨j, hlen_eq ▸ hj⟩ := fun j hj => by simp [A_G]
  refine ⟨A_G, ⟨hne_nil, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    rw [hget j hj]
    let i : Fin A.length := ⟨j, hlen_eq ▸ hj⟩
    change (termG i).IsValid G
    dsimp only [termG]
    rcases hir : A[i.1]'i.2 with v | r'
    · have hv : v ∈ G₁.V := by
        have hval := hChain.valid (A[i.1]'i.2) (List.getElem_mem i.2)
        simpa [hir, ChainTerm.IsValid] using hval
      exact hSub.1 hv
    · exact hr_lift_R i r' hir
  · rw [List.isChain_iff_getElem]
    intro j hj
    have hj_lt : j < A_G.length := Nat.lt_of_succ_lt hj
    rw [hget j hj_lt, hget (j + 1) hj]
    have hjA : j + 1 < A.length := hlen_eq ▸ hj
    let i : Fin A.length := ⟨j, Nat.lt_of_succ_lt hjA⟩
    let i1 : Fin A.length := ⟨j + 1, hjA⟩
    have hinc := h_chain_rel j hjA
    change ChainTerm.AreIncident G (termG i) (termG i1)
    dsimp only [termG]
    rcases hir : A[i.1]'i.2 with v | r'
    · rw [hir] at hinc
      rcases hir1 : A[i1.1]'i1.2 with v' | r''
      · rw [hir1] at hinc; exact False.elim hinc
      · rw [hir1] at hinc
        have hleft : leftPt i1 = v := by
          dsimp only [leftPt, i1]; rw [hir1]; simp only [Nat.succ_ne_zero, ↓reduceDIte]
          have h_idx : A[(j + 1) - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) hjA) = A[i.1]'i.2 := rfl
          rw [h_idx, hir]
        refine ⟨hSub.1 hinc.1, hr_lift_R i1 r'' hir1, ?_⟩
        rw [← hleft]
        exact hr_lift_left_cl i1 r'' hir1
    · rw [hir] at hinc
      rcases hir1 : A[i1.1]'i1.2 with v' | r''
      · rw [hir1] at hinc
        have hne_last : i.1 + 1 ≠ A.length := ne_of_lt hjA
        have hright : rightPt i = v' := by
          dsimp only [rightPt]; rw [hir]; simp only [hne_last, ↓reduceDIte]
          have h_idx : A[i.1 + 1]'hjA = A[i1.1]'i1.2 := rfl
          rw [h_idx, hir1]
        refine ⟨hSub.1 hinc.1, hr_lift_R i r' hir, ?_⟩
        rw [← hright]
        exact hr_lift_right_cl i r' hir
      · rw [hir1] at hinc; exact False.elim hinc
  · have hhead_G : A_G.head hne_nil = termG ⟨0, hm⟩ := by
      rw [List.head_eq_getElem_zero, hget]
    have hhead_A : A.head hChain.ne_nil = A[0]'hm := List.head_eq_getElem_zero _
    have hmatch := hChain.head_matches
    rw [hhead_A] at hmatch
    rw [hhead_G]
    dsimp only [termG]
    rcases hir0 : A[0]'hm with v | r'
    · rw [hir0] at hmatch; exact hmatch
    · rw [hir0] at hmatch
      change x ∈ r_lift ⟨0, hm⟩ r'
      have hleft : leftPt ⟨0, hm⟩ = x := by
        dsimp only [leftPt]; rw [hir0]; simp only [↓reduceDIte]
      rw [← hleft]
      exact hr_lift_left_in ⟨0, hm⟩ r' hir0 (hleft.symm ▸ hmatch)
  · let i_last : Fin A.length := ⟨A.length - 1, Nat.sub_lt hm zero_lt_one⟩
    have hlast_G : A_G.getLast hne_nil = termG i_last := by
      rw [List.getLast_eq_getElem, hget]
      congr 1; ext; dsimp [i_last]; omega
    have hlast_A : A.getLast hChain.ne_nil = A[i_last.1]'i_last.2 :=
      List.getLast_eq_getElem _
    have hmatch := hChain.last_matches
    rw [hlast_A] at hmatch
    rw [hlast_G]
    dsimp only [termG]
    rcases hir_last : A[i_last.1]'i_last.2 with v | r'
    · rw [hir_last] at hmatch; exact hmatch
    · rw [hir_last] at hmatch
      change y ∈ r_lift i_last r'
      have hi1 : i_last.1 + 1 = A.length := by dsimp [i_last]; omega
      have hright : rightPt i_last = y := by
        dsimp only [rightPt]; rw [hir_last]; simp only [hi1, ↓reduceDIte]
      rw [← hright]
      exact hr_lift_right_in i_last r' hir_last (hright.symm ▸ hmatch)
  · intro iG
    let i : Fin A.length := ⟨iG.1, hlen_eq ▸ iG.2⟩
    have hper_A := hChain.peripheral_iff i
    change (A_G[iG.1]'iG.2).IsPeripheral G ↔ (iG.1 = 0 ∨ iG.1 + 1 = A_G.length)
    rw [hget iG.1 iG.2]
    change (termG i).IsPeripheral G ↔ (i.1 = 0 ∨ i.1 + 1 = A_G.length)
    rw [hlen_eq]
    suffices h_iff : (termG i).IsPeripheral G ↔ (A[i.1]'i.2).IsPeripheral G₁ by
      exact h_iff.trans hper_A
    dsimp only [termG]
    rcases hir : A[i.1]'i.2 with v | r'
    · have hv : v ∈ G₁.V := by
        have hval := hChain.valid (A[i.1]'i.2) (List.getElem_mem i.2)
        simpa [hir, ChainTerm.IsValid] using hval
      simp only [ChainTerm.IsPeripheral]
      exact ⟨fun h => ⟨hv, h.2⟩, fun h => ⟨hSub.1 hv, h.2⟩⟩
    · have hr' : r' ∈ G₁.R := by
        have hval := hChain.valid (A[i.1]'i.2) (List.getElem_mem i.2)
        simpa [hir, ChainTerm.IsValid] using hval
      have hr : r_lift i r' ∈ G.R := hr_lift_R i r' hir
      have hr_sub : r_lift i r' ⊆ r' := hr_lift_sub i r' hir
      rw [isPeripheral_inr_iff_inter_bd_nonempty hS hProper hVG_ne hr,
        isPeripheral_inr_iff_inter_bd_nonempty hS hProper₁ hV₁_ne hr']
      constructor
      · exact fun h => h.mono (inter_subset_inter_left _ hr_sub)
      · intro h_non
        have h_ends : i.1 = 0 ∨ i.1 + 1 = A.length := by
          rw [← hper_A]
          change (A[i.1]'i.2).IsPeripheral G₁
          rw [hir, isPeripheral_inr_iff_inter_bd_nonempty hS hProper₁ hV₁_ne hr']
          exact h_non
        rcases h_ends with hi0 | hi1
        · have hhead_A : A.head hChain.ne_nil = A[i.1]'i.2 := by
            rw [List.head_eq_getElem_zero]; congr 1; omega
          have hmatch := hChain.head_matches
          rw [hhead_A, hir] at hmatch
          change x ∈ r' at hmatch
          have hleft : leftPt i = x := by
            dsimp only [leftPt]; rw [hir]; simp only [hi0, ↓reduceDIte]
          have hx_r : x ∈ r_lift i r' := by
            rw [← hleft]
            exact hr_lift_left_in i r' hir (hleft.symm ▸ hmatch)
          have hx_bd : x ∈ bd S := by
            rcases hx with hxU₁ | hxV₁
            · exact (hU₁ hxU₁).1
            · exact hxV₁.2
          exact ⟨x, hx_r, hx_bd⟩
        · have hlast_A : A.getLast hChain.ne_nil = A[i.1]'i.2 := by
            rw [List.getLast_eq_getElem]; congr 1; omega
          have hmatch := hChain.last_matches
          rw [hlast_A, hir] at hmatch
          change y ∈ r' at hmatch
          have hright : rightPt i = y := by
            dsimp only [rightPt]; rw [hir]; simp only [hi1, ↓reduceDIte]
          have hy_r : y ∈ r_lift i r' := by
            rw [← hright]
            exact hr_lift_right_in i r' hir (hright.symm ▸ hmatch)
          have hy_bd : y ∈ bd S := by
            rcases hy with hyU₁ | hyV₁
            · exact (hU₁ hyU₁).1
            · exact hyV₁.2
          exact ⟨y, hy_r, hy_bd⟩
  · unfold chainLength
    have h_map : A_G.map (fun t => decide t.IsVertex) = A.map (fun t => decide t.IsVertex) := by
      refine List.ext_getElem (by simp [hlen_eq]) fun j hj₁ hj₂ => ?_
      simp only [List.getElem_map]
      have hjG : j < A_G.length := by simpa using hj₁
      rw [hget j hjG]
      let i : Fin A.length := ⟨j, hlen_eq ▸ hjG⟩
      exact decide_isVertex_match (A[i.1]'i.2) (r_lift i)
    have h_count : ∀ L : List (ChainTerm S),
        (L.filter (fun t => decide t.IsVertex)).length =
          (L.map (fun t => decide t.IsVertex)).count true := by
      intro L
      induction L with
      | nil => rfl
      | cons hd tl ih =>
        by_cases h : decide hd.IsVertex
        · simp [List.filter, h, ih]
        · simp [List.filter, h, ih]
    rw [h_count, h_count, h_map]
omit [TopologicalSpace S] in
theorem nextSegment_subset_of_subset {V' V : Set Circle} (hsub : V' ⊆ V) (v : Circle) :
    nextSegment V v ⊆ nextSegment V' v :=
  fun _ hz => ⟨hz.1, fun w hw => hz.2 w ⟨hsub hw.1, hw.2⟩⟩
omit [TopologicalSpace S] in
theorem range_circlePath_subset_insert_nextSegment {V : Set Circle} {v u : Circle}
    (hu : u ∈ nextSegment V v) :
    range (Circle.path v u) ⊆ insert v (nextSegment V v) := by
  have hvu : v ≠ u := hu.1.symm
  intro z hz
  rcases eq_or_ne z v with rfl | hzv
  · exact mem_insert z _
  · right
    rcases eq_or_ne z u with rfl | hzu
    · exact hu
    · have hz_compl : z ∈ ({v, u} : Set Circle)ᶜ := by simp [hzv, hzu]
      rw [compl_pair_eq_union_circleOpenArc hvu] at hz_compl
      have hz_not_uv : z ∉ circleOpenArc u v := by
        rw [← compl_range_circlePath hvu, mem_compl_iff, not_not]
        exact hz
      have hz_arc : z ∈ circleOpenArc v u := hz_compl.resolve_right hz_not_uv
      rw [mem_circleOpenArc_iff_angleDiff hvu] at hz_arc
      exact ⟨hzv, fun w hw => lt_trans hz_arc.2 (hu.2 w hw)⟩
omit [TopologicalSpace S] in
theorem exists_dualPointSet_subset_of_subset_univ {V V' U : Set Circle}
    (hV_fin : V.Finite) (hU : IsDualPointSet (univ : Set Circle) V U) (hV' : V' ⊆ V) :
    ∃ U' ⊆ U, IsDualPointSet (univ : Set Circle) V' U' ∧
      ∀ u' ∈ U', ∃ v' ∈ V', u' ∈ nextSegment V v' ∧
        ∃ K ⊆ insert v' (nextSegment V v'), IsConnected K ∧ v' ∈ K ∧ u' ∈ K := by
  let U' : Set Circle := ⋃ v' ∈ V', (U ∩ nextSegment V v')
  have hU'_sub : U' ⊆ U := iUnion₂_subset fun _ _ => inter_subset_left
  refine ⟨U', hU'_sub, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro hV'_emp
      simp [U', hV'_emp]
    · intro hV'_ne
      have hV_ne : V.Nonempty := hV'_ne.mono hV'
      have hU_compl : U ⊆ (univ : Set Circle) \ V := (hU.2 hV_ne).1
      have hU'_compl : U' ⊆ (univ : Set Circle) \ V' :=
        hU'_sub.trans (hU_compl.trans (sdiff_subset_sdiff subset_rfl hV'))
      refine ⟨hU'_compl, fun seg hseg => ?_⟩
      have hV'_fin : V'.Finite := hV_fin.subset hV'
      rw [mem_segmentsOf_univ_iff hV'_fin hV'_ne] at hseg
      obtain ⟨v', hv', rfl⟩ := hseg
      obtain ⟨u', hu'_eq⟩ := exists_unique_mem_nextSegment_of_isDualPointSet hV_fin hU (hV' hv')
      have hu'_mem : u' ∈ U ∩ nextSegment V v' := by
        rw [hu'_eq]; exact mem_singleton u'
      have h_inter_eq : U' ∩ nextSegment V' v' = {u'} := by
        apply Subset.antisymm
        · rintro z ⟨hzU', hz_seg'⟩
          obtain ⟨v'', hv'', hzU, hz_seg⟩ := mem_iUnion₂.mp hzU'
          have hz_seg'' : z ∈ nextSegment V' v'' :=
            nextSegment_subset_of_subset hV' v'' hz_seg
          have hz_compl : z ∈ V'ᶜ := nextSegment_subset_compl hz_seg'
          have h_uniq :=
            (exists_unique_nextSegment_of_mem_compl hV'_fin hV'_ne hz_compl).unique
              ⟨hv'', hz_seg''⟩ ⟨hv', hz_seg'⟩
          subst h_uniq
          have hz_in : z ∈ U ∩ nextSegment V v'' := ⟨hzU, hz_seg⟩
          rwa [hu'_eq] at hz_in
        · rw [singleton_subset_iff]
          exact ⟨mem_biUnion hv' hu'_mem, nextSegment_subset_of_subset hV' v' hu'_mem.2⟩
      rw [h_inter_eq, ncard_singleton]
  · intro u' hu'
    obtain ⟨v', hv', _, hu'_seg⟩ := mem_iUnion₂.mp hu'
    refine ⟨v', hv', hu'_seg, range (Circle.path v' u'),
      range_circlePath_subset_insert_nextSegment hu'_seg,
      isConnected_range (Circle.path v' u').continuous,
      ⟨0, (Circle.path v' u').source⟩, ⟨1, (Circle.path v' u').target⟩⟩
theorem exists_dualPointSet_subset_of_subset {C V V' U : Set S}
    (hC : IsOArc C) (hV_sub : V ⊆ C) (hV_fin : V.Finite)
    (hU : IsDualPointSet C V U) (hV' : V' ⊆ V) :
    ∃ U' ⊆ U, IsDualPointSet C V' U' ∧
      ∀ u' ∈ U', ∃ v' ∈ V', ∃ seg₀ ∈ segmentsOf C V,
        u' ∈ seg₀ ∧ ∃ K ⊆ insert v' seg₀, IsConnected K ∧ v' ∈ K ∧ u' ∈ K := by
  obtain ⟨φ⟩ := hC
  have hinj := injective_oArcMap φ
  have hrange := range_oArcMap φ
  let V_c : Set Circle := oArcMap φ ⁻¹' V
  let V'_c : Set Circle := oArcMap φ ⁻¹' V'
  let U_c : Set Circle := oArcMap φ ⁻¹' U
  have hV_eq : oArcMap φ '' V_c = V :=
    image_preimage_eq_of_subset (hV_sub.trans hrange.symm.subset)
  have hV'_eq : oArcMap φ '' V'_c = V' :=
    image_preimage_eq_of_subset ((hV'.trans hV_sub).trans hrange.symm.subset)
  have hU_sub_C : U ⊆ C := (isDualPointSet_subset_diff hU).trans sdiff_subset
  have hU_eq : oArcMap φ '' U_c = U :=
    image_preimage_eq_of_subset (hU_sub_C.trans hrange.symm.subset)
  have hVc_fin : V_c.Finite := by
    refine Finite.of_finite_image ?_ hinj.injOn
    rwa [hV_eq]
  have hUc : IsDualPointSet (univ : Set Circle) V_c U_c := by
    rwa [← isDualPointSet_oArcMap_iff φ, hV_eq, hU_eq]
  have hV'c : V'_c ⊆ V_c := preimage_mono hV'
  obtain ⟨U'_c, hU'c_sub, hU'c_dual, hU'c_conn⟩ :=
    exists_dualPointSet_subset_of_subset_univ hVc_fin hUc hV'c
  refine ⟨oArcMap φ '' U'_c, ?_, ?_, ?_⟩
  · rw [← hU_eq]
    exact image_mono hU'c_sub
  · rw [← hV'_eq, isDualPointSet_oArcMap_iff φ]
    exact hU'c_dual
  · rintro _ ⟨u'_c, hu'_c, rfl⟩
    obtain ⟨v'_c, hv'_c, hu'_seg, K_c, hKc_sub, hKc_conn, hv'_Kc, hu'_Kc⟩ :=
      hU'c_conn u'_c hu'_c
    have hv'_V' : oArcMap φ v'_c ∈ V' := by
      rw [← hV'_eq]; exact mem_image_of_mem _ hv'_c
    have hseg_mem : oArcMap φ '' nextSegment V_c v'_c ∈ segmentsOf C V := by
      rw [← hV_eq, segmentsOf_oArcMap φ]
      exact mem_image_of_mem _ (nextSegment_mem_segmentsOf_univ hVc_fin (hV'c hv'_c))
    refine ⟨oArcMap φ v'_c, hv'_V', oArcMap φ '' nextSegment V_c v'_c, hseg_mem,
      mem_image_of_mem _ hu'_seg, oArcMap φ '' K_c, ?_,
      hKc_conn.image _ (isEmbedding_oArcMap φ).continuous.continuousOn,
      mem_image_of_mem _ hv'_Kc, mem_image_of_mem _ hu'_Kc⟩
    rw [← image_insert_eq]
    exact image_mono hKc_sub
theorem isConnected_of_isOArc {C : Set S} (hC : IsOArc C) : IsConnected C := by
  obtain ⟨φ⟩ := hC
  rw [← range_oArcMap φ]
  exact isConnected_range (isEmbedding_oArcMap φ).continuous
theorem isCompact_compPointSet [T2Space S] (G : Drawing S) {C : Graph S (Set S)}
    (hC : IsGraphComponent C G.toGraph) : IsCompact (compPointSet C) := by
  rw [compPointSet_eq_closure_union G hC]
  have hV_fin : V(C).Finite := G.finite_V.subset hC.1.vertexSet_mono
  have hE_fin : E(C).Finite := G.finite_edges.subset hC.1.edgeSet_mono
  exact hV_fin.isCompact.union (hE_fin.isCompact_biUnion fun e he =>
    isCompact_closure_edge G (hC.1.edgeSet_mono he))
theorem IsFeasible.mono {α : Type} {β : Type} {G₁ G₂ : Graph α β} {Δ : Set (Set α)}
    (hle : G₁ ≤ G₂) (hF : IsFeasible G₁ Δ) : IsFeasible G₂ Δ := by
  rcases hF with ⟨H, hΔ, hΔ_sub, hHG₁, hFor, H_comp, hinj, hcomp, hcomps_eq⟩
  exact ⟨H, hΔ, hΔ_sub.trans hle.vertexSet_mono, hHG₁.trans hle, hFor,
    H_comp, hinj, hcomp, hcomps_eq⟩
theorem exists_reduction_of_internal_component (hS : IsClosedDiscSpace S)
    {G : Drawing S} (hProper : G.IsProper) (hVG_ne : (G.V ∩ bd S).Nonempty)
    {C₀ : Graph S (Set S)} (hC₀ : C₀ ∈ graphComponents G.toGraph)
    (hC₀_disj : V(C₀) ∩ bd S = ∅)
    {Δ : Set (Set S)} {U : Set S}
    (hU : IsDualPointSet (bd S) (G.V ∩ bd S) U)
    (hRed : ∀ x ∈ U ∪ (G.V ∩ bd S), ∀ y ∈ U ∪ (G.V ∩ bd S),
      ∀ A : List (ChainTerm S), IsXYChain G x y A → 0 ≤ chainRedundancy G Δ x y A) :
    ∃ G' : Drawing S, G'.IsProper ∧ G'.IsSubdrawing G ∧
      G'.V.ncard + G'.R.ncard < G.V.ncard + G.R.ncard ∧
      G'.V ∩ bd S = G.V ∩ bd S ∧
      (∀ x ∈ U ∪ (G'.V ∩ bd S), ∀ y ∈ U ∪ (G'.V ∩ bd S),
        ∀ A : List (ChainTerm S), IsXYChain G' x y A → 0 ≤ chainRedundancy G' Δ x y A) ∧
      (IsFeasible G'.toGraph Δ → IsFeasible G.toGraph Δ) := by
  have : T2Space S := t2Space_of_isClosedDiscSpace hS
  let S_bd : Set (Graph S (Set S)) := {C ∈ graphComponents G.toGraph | (V(C) ∩ bd S).Nonempty}
  have hS_bd_sub : S_bd ⊆ graphComponents G.toGraph := fun _ h => h.1
  let V_bd : Set S := ⋃ C ∈ S_bd, V(C)
  have hV_bd_sub : V_bd ⊆ G.V := iUnion₂_subset fun C hC => hC.1.1.vertexSet_mono
  let G' : Drawing S := induceDrawing G V_bd
  have hProper' : G'.IsProper := induceDrawing_isProper G hProper hV_bd_sub
  have hSub' : G'.IsSubdrawing G := induceDrawing_isSubdrawing G hV_bd_sub
  have hG'_V : G'.V = V_bd := induceDrawing_V G hV_bd_sub
  have hV'_bd_eq : G'.V ∩ bd S = G.V ∩ bd S := by
    rw [hG'_V]
    apply Subset.antisymm (inter_subset_inter_left _ hV_bd_sub)
    rintro v ⟨hvV, hv_bd⟩
    refine ⟨mem_iUnion₂.mpr ⟨compOf G.toGraph v, ?_, self_mem_reachSet hvV⟩, hv_bd⟩
    exact ⟨isGraphComponent_compOf hvV, ⟨v, self_mem_reachSet hvV, hv_bd⟩⟩
  obtain ⟨v₀, hv₀C₀⟩ := hC₀.2.1.1
  have hv₀G : v₀ ∈ G.V := hC₀.1.vertexSet_mono hv₀C₀
  have hv₀_not : v₀ ∉ G'.V := by
    rw [hG'_V]
    intro hv₀_in
    obtain ⟨C, ⟨hC_comp, hC_ne⟩, hv₀C⟩ := mem_iUnion₂.mp hv₀_in
    have heq : C₀ = C := hC₀.eq_of_mem_mem hC_comp hv₀C₀ hv₀C
    rw [← heq, hC₀_disj] at hC_ne
    exact not_nonempty_empty hC_ne
  have hV_lt : G'.V.ncard < G.V.ncard :=
    ncard_lt_ncard ⟨hSub'.1, fun h => hv₀_not (h hv₀G)⟩ G.finite_V
  have hR_le : G'.R.ncard ≤ G.R.ncard :=
    disc_region_ncard_le_of_isSubdrawing hS hProper hSub'
  obtain ⟨hU'_eq, hK₂_eq⟩ := induceDrawing_U_biUnion_components G hS_bd_sub
  have hK₂_fin : (graphComponents G.toGraph \ S_bd).Finite :=
    (finite_graphComponents G).subset sdiff_subset
  have hK₂_closed : IsClosed (G.U \ G'.U) := by
    rw [hK₂_eq]
    exact hK₂_fin.isClosed_biUnion fun C hC => isClosed_compPointSet G hC.1
  have h_bd_disj_K₂ : Disjoint (bd S) (G.U \ G'.U) := by
    rw [hK₂_eq]
    refine disjoint_left.mpr fun x hx_bd hx_union => ?_
    obtain ⟨C, ⟨hC_comp, hC_not⟩, hxC⟩ := mem_iUnion₂.mp hx_union
    have hx_inter : x ∈ compPointSet C ∩ bd S := ⟨hxC, hx_bd⟩
    rw [compPointSet_inter_bd_eq G hProper hC_comp] at hx_inter
    exact hC_not ⟨hC_comp, ⟨x, hx_inter⟩⟩
  have h_U'_bd_conn : IsConnected (G'.U ∪ bd S) := by
    obtain ⟨b₀, _, hb₀_bd⟩ := hVG_ne
    have h_fam_conn : ∀ C ∈ S_bd, IsConnected (compPointSet C ∪ bd S) := by
      intro C hC
      refine IsConnected.union ?_ (isConnected_compPointSet G hC.1)
        (isConnected_of_isOArc hS.isOArc_bd)
      rw [compPointSet_inter_bd_eq G hProper hC.1]
      exact hC.2
    have h_union_eq : G'.U ∪ bd S =
        ⋃₀ (insert (bd S) ((fun C => compPointSet C ∪ bd S) '' S_bd)) := by
      change (induceDrawing G V_bd).U ∪ bd S = _
      rw [hU'_eq]
      ext x
      simp only [mem_union, mem_iUnion, exists_prop, sUnion_insert, mem_sUnion, mem_image,
        exists_exists_and_eq_and]
      constructor
      · rintro (⟨C, hC, hxC⟩ | hx_bd)
        · exact Or.inr ⟨C, hC, Or.inl hxC⟩
        · exact Or.inl hx_bd
      · rintro (hx_bd | ⟨C, hC, hxC | hx_bd⟩)
        · exact Or.inr hx_bd
        · exact Or.inl ⟨C, hC, hxC⟩
        · exact Or.inr hx_bd
    refine ⟨⟨b₀, Or.inr hb₀_bd⟩, ?_⟩
    rw [h_union_eq]
    refine isPreconnected_sUnion b₀ _ ?_ ?_
    · rintro _ (rfl | ⟨C, _, rfl⟩)
      · exact hb₀_bd
      · exact Or.inr hb₀_bd
    · rintro _ (rfl | ⟨C, hC, rfl⟩)
      · exact (isConnected_of_isOArc hS.isOArc_bd).isPreconnected
      · exact (h_fam_conn C hC).isPreconnected
  have h_U'_bd_sub : G'.U ∪ bd S ⊆ univ \ (G.U \ G'.U) := by
    rintro x (hxU' | hx_bd)
    · exact ⟨mem_univ x, fun h => h.2 hxU'⟩
    · exact ⟨mem_univ x, disjoint_left.mp h_bd_disj_K₂ hx_bd⟩
  have hU_sub : U ⊆ bd S \ G.U := by
    have h1 := isDualPointSet_subset_diff hU
    intro u hu
    obtain ⟨hu_bd, hu_not_V⟩ := h1 hu
    exact ⟨hu_bd, fun huU => hu_not_V ⟨hProper ⟨hu_bd, huU⟩, hu_bd⟩⟩
  have h_same_comp : ∀ a ∈ G'.U ∪ U, ∀ b ∈ G'.U ∪ U,
      b ∈ connectedComponentIn (univ \ (G.U \ G'.U)) a := by
    intro a ha b hb
    have ha' : a ∈ G'.U ∪ bd S := ha.imp_right fun h => (hU_sub h).1
    have hb' : b ∈ G'.U ∪ bd S := hb.imp_right fun h => (hU_sub h).1
    exact h_U'_bd_conn.isPreconnected.subset_connectedComponentIn ha' h_U'_bd_sub hb'
  have h_toGraph_le : G'.toGraph ≤ G.toGraph := by
    change (induceDrawing G V_bd).toGraph ≤ G.toGraph
    rw [induceDrawing_toGraph_eq_induce G hV_bd_sub]
    exact induce_le hV_bd_sub
  refine ⟨G', hProper', hSub', by omega, hV'_bd_eq, ?_, IsFeasible.mono h_toGraph_le⟩
  intro x hx y hy A hChain'
  have hxG : x ∈ U ∪ (G.V ∩ bd S) := by rwa [← hV'_bd_eq]
  have hyG : y ∈ U ∪ (G.V ∩ bd S) := by rwa [← hV'_bd_eq]
  obtain ⟨A_G, hChainG, hlen_eq⟩ := liftChain_of_subdrawing hS hProper hProper' hSub'
    hK₂_closed (hV'_bd_eq.symm ▸ hVG_ne) hU_sub h_same_comp hx hy hChain'
  have hredG := hRed x hxG y hyG A_G hChainG
  unfold chainRedundancy at hredG ⊢
  rw [← hlen_eq]
  exact hredG
theorem not_component_split_of_chainRedundancy_nonneg (hS : IsClosedDiscSpace S)
    {G : Drawing S} (hProper : G.IsProper)
    {Δ : Set (Set S)} (hΔ : IsDivision Δ) (hΔ_sub : divisionUnion Δ ⊆ G.V ∩ bd S)
    {U : Set S} (hU : IsDualPointSet (bd S) (G.V ∩ bd S) U)
    (hRed : ∀ x ∈ U ∪ (G.V ∩ bd S), ∀ y ∈ U ∪ (G.V ∩ bd S),
      ∀ A : List (ChainTerm S), IsXYChain G x y A → 0 ≤ chainRedundancy G Δ x y A)
    {δ₀ : Set S} (hδ₀ : δ₀ ∈ Δ)
    {C₁ C₂ : Graph S (Set S)} (hC₁ : C₁ ∈ graphComponents G.toGraph)
    (hC₂ : C₂ ∈ graphComponents G.toGraph) (hne : C₁ ≠ C₂)
    (h₁ : (δ₀ ∩ V(C₁)).Nonempty) (h₂ : (δ₀ ∩ V(C₂)).Nonempty) : False := by
  have : T2Space S := t2Space_of_isClosedDiscSpace hS
  obtain ⟨a, haδ₀, haC₁⟩ := h₁
  obtain ⟨b, hbδ₀, hbC₂⟩ := h₂
  have ha_bd : a ∈ G.V ∩ bd S := hΔ_sub ⟨δ₀, hδ₀, haδ₀⟩
  have hb_bd : b ∈ G.V ∩ bd S := hΔ_sub ⟨δ₀, hδ₀, hbδ₀⟩
  have hVG_ne : (G.V ∩ bd S).Nonempty := ⟨a, ha_bd⟩
  let S_bd : Set (Graph S (Set S)) := {C ∈ graphComponents G.toGraph | (V(C) ∩ bd S).Nonempty}
  let Δ_G : Set (Set S) := (fun C => V(C) ∩ bd S) '' S_bd
  have hΔG_div : IsDivision Δ_G := by
    refine ⟨((finite_graphComponents G).subset fun _ h => h.1).image _, ?_, ?_⟩
    · rintro _ ⟨C, hC, rfl⟩
      exact hC.2
    · rintro _ ⟨C, hC, rfl⟩ _ ⟨C', hC', rfl⟩ hne_set
      refine disjoint_left.mpr fun x hx hx' => hne_set ?_
      rw [hC.1.eq_of_mem_mem hC'.1 hx.1 hx'.1]
  have hΔG_union : divisionUnion Δ_G = G.V ∩ bd S := by
    ext x
    simp only [divisionUnion, Δ_G, mem_sUnion, mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨C, hC, hxC, hx_bd⟩
      exact ⟨hC.1.1.vertexSet_mono hxC, hx_bd⟩
    · rintro ⟨hxV, hx_bd⟩
      exact ⟨compOf G.toGraph x, ⟨isGraphComponent_compOf hxV, ⟨x, self_mem_reachSet hxV, hx_bd⟩⟩,
        self_mem_reachSet hxV, hx_bd⟩
  have hΔG_cf : IsCrossFree (bd S) Δ_G := by
    rintro ⟨_, ⟨C, hC, rfl⟩, _, ⟨C', hC', rfl⟩, hne_set, u₁, hu₁, u₃, hu₃, u₂, hu₂, u₄, hu₄, hcr⟩
    have hne_C : C ≠ C' := fun heq => hne_set (congrArg (fun K => V(K) ∩ bd S) heq)
    have h_inter := discCrossing_of_isClosedDiscSpace hS
      (A := compPointSet C) (B := compPointSet C')
      (isCompact_compPointSet G hC.1) (isCompact_compPointSet G hC'.1)
      (isConnected_compPointSet G hC.1) (isConnected_compPointSet G hC'.1)
      (Or.inl hu₁.1) (Or.inl hu₃.1)
      (Or.inl hu₂.1) (Or.inl hu₄.1) hcr
    obtain ⟨z, hzC, hzC'⟩ := h_inter
    exact disjoint_left.mp (disjoint_compPointSet_of_ne G hC.1 hC'.1 hne_C) hzC hzC'
  have hU_ΔG : IsDualPointSet (bd S) (divisionUnion Δ_G) U := by
    rwa [hΔG_union]
  have h_dd := theorem_2_2_proof (bd S) U Δ_G hS.isOArc_bd hΔG_div
    (hΔG_union ▸ G.finite_V.inter_of_left _)
    (hΔG_union ▸ inter_subset_right) hU_ΔG hΔG_cf
  have h_not_equiv : ¬ dualEquivRel (bd S) (dualDivision (bd S) U Δ_G) a b := by
    intro h_equiv
    have ha_div : a ∈ divisionUnion Δ_G := by rw [hΔG_union]; exact ha_bd
    have hb_div : b ∈ divisionUnion Δ_G := by rw [hΔG_union]; exact hb_bd
    let δ_a : Set S := {v' ∈ divisionUnion Δ_G |
      dualEquivRel (bd S) (dualDivision (bd S) U Δ_G) a v'}
    have hδ_a_mem : δ_a ∈ doubleDualDivision (bd S) U Δ_G := ⟨a, ha_div, rfl⟩
    rw [h_dd] at hδ_a_mem
    obtain ⟨C, hC, hC_eq⟩ := hδ_a_mem
    dsimp only at hC_eq
    have ha_in : a ∈ V(C) ∩ bd S := by
      rw [hC_eq]; exact ⟨ha_div, dualEquivRel_refl _ _ a⟩
    have hb_in : b ∈ V(C) ∩ bd S := by
      rw [hC_eq]; exact ⟨hb_div, h_equiv⟩
    have hC₁_eq : C₁ = C := hC₁.eq_of_mem_mem hC.1 haC₁ ha_in.1
    have hC₂_eq : C₂ = C := hC₂.eq_of_mem_mem hC.1 hbC₂ hb_in.1
    exact hne (hC₁_eq.trans hC₂_eq.symm)
  unfold dualEquivRel at h_not_equiv
  push Not at h_not_equiv
  obtain ⟨δ_star, hδ_star, u₁, hu₁, u₂, hu₂, hcross_u_ab⟩ := h_not_equiv
  have hU_sub_diff : U ⊆ bd S \ divisionUnion Δ_G := isDualPointSet_subset_diff hU_ΔG
  have hδ_star_eq := dualDivision_mem_eq_of_mem hS.isOArc_bd
    (hΔG_union ▸ inter_subset_right) hU_sub_diff hδ_star hu₁
  have hu₁_U : u₁ ∈ U := by rw [hδ_star_eq] at hu₁; exact hu₁.1
  have hu₂_U : u₂ ∈ U := by rw [hδ_star_eq] at hu₂; exact hu₂.1
  have hu₁₂_rel : dualEquivRel (bd S) Δ_G u₁ u₂ := by rw [hδ_star_eq] at hu₂; exact hu₂.2
  have hU_sub_bd : U ⊆ bd S \ G.U := by
    rw [hΔG_union] at hU_sub_diff
    intro u hu
    obtain ⟨hu_bd, hu_not_V⟩ := hU_sub_diff hu
    exact ⟨hu_bd, fun huU => hu_not_V ⟨hProper ⟨hu_bd, huU⟩, hu_bd⟩⟩
  have h_no_comp_cross : ∀ C ∈ graphComponents G.toGraph,
      ∀ v₁ ∈ V(C) ∩ bd S, ∀ v₂ ∈ V(C) ∩ bd S, ¬ CrossesOn (bd S) v₁ v₂ u₁ u₂ := by
    intro C hC v₁ hv₁ v₂ hv₂ hcr
    have hC_bd : C ∈ S_bd := ⟨hC, ⟨v₁, hv₁⟩⟩
    exact hu₁₂_rel ⟨V(C) ∩ bd S, ⟨C, hC_bd, rfl⟩, v₁, hv₁, v₂, hv₂, hcr⟩
  have h_same_reg := same_region_of_no_component_crosses hS G hProper
    (hU_sub_bd hu₁_U).1 (hU_sub_bd hu₂_U).1
    (hU_sub_bd hu₁_U).2 (hU_sub_bd hu₂_U).2 h_no_comp_cross
  let r : Set S := connectedComponentIn (univ \ G.U) u₁
  have hr_R : r ∈ G.R := ⟨u₁, ⟨mem_univ u₁, (hU_sub_bd hu₁_U).2⟩, rfl⟩
  have hu₁_r : u₁ ∈ r := mem_connectedComponentIn ⟨mem_univ u₁, (hU_sub_bd hu₁_U).2⟩
  have hu₂_r : u₂ ∈ r := by
    change u₂ ∈ connectedComponentIn (univ \ G.U) u₁
    rw [h_same_reg]
    exact mem_connectedComponentIn ⟨mem_univ u₂, (hU_sub_bd hu₂_U).2⟩
  have hr_per : ChainTerm.IsPeripheral G (.inr r) := by
    rw [isPeripheral_inr_iff_inter_bd_nonempty hS hProper hVG_ne hr_R]
    exact ⟨u₁, hu₁_r, (hU_sub_bd hu₁_U).1⟩
  have hChain_r : IsXYChain G u₁ u₂ [.inr r] := by
    refine ⟨List.cons_ne_nil _ _, ?_, List.isChain_singleton _, hu₁_r, hu₂_r, ?_⟩
    · intro t ht
      rw [List.mem_singleton.mp ht]
      exact hr_R
    · intro ⟨i, hi⟩
      have hi0 : i = 0 := Nat.lt_one_iff.mp hi
      subst hi0
      simpa using hr_per
  have hred := hRed u₁ (Or.inl hu₁_U) u₂ (Or.inl hu₂_U) [.inr r] hChain_r
  have hlen0 : chainLength ([.inr r] : List (ChainTerm S)) = 0 := by
    simp [chainLength, ChainTerm.IsVertex]
    exact decide_eq_false_iff_not.mpr id
  have hcount_pos : 1 ≤ divisionCount (bd S) Δ u₁ u₂ := by
    unfold divisionCount
    have hδ₀_in : δ₀ ∈ {δ ∈ Δ | (δ ∩ {u₁, u₂}).Nonempty ∨
        ∃ u ∈ δ, ∃ v ∈ δ, CrossesOn (bd S) u v u₁ u₂} := by
      refine ⟨hδ₀, Or.inr ⟨a, haδ₀, b, hbδ₀, ?_⟩⟩
      exact hcross_u_ab.comm hS.isOArc_bd
    have h_fin : {δ ∈ Δ | (δ ∩ {u₁, u₂}).Nonempty ∨
        ∃ u ∈ δ, ∃ v ∈ δ, CrossesOn (bd S) u v u₁ u₂}.Finite :=
      hΔ.1.subset fun _ h => h.1
    exact ncard_pos h_fin |>.mpr ⟨δ₀, hδ₀_in⟩
  unfold chainRedundancy at hred
  omega
theorem exists_dualPointSet_and_chainRedundancy_of_component [T1Space S] (hS : IsClosedDiscSpace S)
    {G : Drawing S} (hProper : G.IsProper)
    {C_i : Graph S (Set S)} (hC_i : C_i ∈ graphComponents G.toGraph)
    (hCi_bd : (V(C_i) ∩ bd S).Nonempty)
    {Δ Δ_i : Set (Set S)} (hΔ : IsDivision Δ) (hΔ_i_sub : Δ_i ⊆ Δ)
    {U : Set S} (hU : IsDualPointSet (bd S) (G.V ∩ bd S) U)
    (hRed : ∀ x ∈ U ∪ (G.V ∩ bd S), ∀ y ∈ U ∪ (G.V ∩ bd S),
      ∀ A : List (ChainTerm S), IsXYChain G x y A → 0 ≤ chainRedundancy G Δ x y A) :
    let G_i := induceDrawing G V(C_i)
    ∃ U_i ⊆ U, IsDualPointSet (bd S) (G_i.V ∩ bd S) U_i ∧
      (∀ x ∈ U_i ∪ (G_i.V ∩ bd S), ∀ y ∈ U_i ∪ (G_i.V ∩ bd S),
        ∀ A : List (ChainTerm S), IsXYChain G_i x y A → 0 ≤ chainRedundancy G_i Δ_i x y A) := by
  have : T2Space S := t2Space_of_isClosedDiscSpace hS
  let G_i := induceDrawing G V(C_i)
  change ∃ U_i ⊆ U, IsDualPointSet (bd S) (G_i.V ∩ bd S) U_i ∧
    (∀ x ∈ U_i ∪ (G_i.V ∩ bd S), ∀ y ∈ U_i ∪ (G_i.V ∩ bd S),
      ∀ A : List (ChainTerm S), IsXYChain G_i x y A → 0 ≤ chainRedundancy G_i Δ_i x y A)
  have hVi_sub : V(C_i) ⊆ G.V := hC_i.1.vertexSet_mono
  have hProper_i : G_i.IsProper := induceDrawing_isProper G hProper hVi_sub
  have hSub_i : G_i.IsSubdrawing G := induceDrawing_isSubdrawing G hVi_sub
  have hGi_V : G_i.V = V(C_i) := induceDrawing_V G hVi_sub
  have hGi_U : G_i.U = compPointSet C_i := induceDrawing_U_of_component G hC_i
  have hVi_bd_sub : G_i.V ∩ bd S ⊆ G.V ∩ bd S := inter_subset_inter_left _ hSub_i.1
  obtain ⟨U_i, hUi_sub, hUi_dual, hUi_conn⟩ := exists_dualPointSet_subset_of_subset
    hS.isOArc_bd inter_subset_right (G.finite_V.inter_of_left _) hU hVi_bd_sub
  have hS_i_sub : ({C_i} : Set (Graph S (Set S))) ⊆ graphComponents G.toGraph :=
    singleton_subset_iff.mpr hC_i
  obtain ⟨_, hK₂_eq⟩ := induceDrawing_U_biUnion_components G hS_i_sub
  have h_V_sUnion : (⋃ C ∈ ({C_i} : Set (Graph S (Set S))), V(C)) = V(C_i) := by simp
  have hK₂_eq' : G.U \ G_i.U = ⋃ C ∈ graphComponents G.toGraph \ {C_i}, compPointSet C := by
    change G.U \ (induceDrawing G V(C_i)).U = _
    rwa [← h_V_sUnion]
  have hK₂_fin : (graphComponents G.toGraph \ {C_i}).Finite :=
    (finite_graphComponents G).subset sdiff_subset
  have hK₂_closed : IsClosed (G.U \ G_i.U) := by
    rw [hK₂_eq']
    exact hK₂_fin.isClosed_biUnion fun C hC => isClosed_compPointSet G hC.1
  have hU_sub_bd : U ⊆ bd S \ G.U := by
    have h1 := isDualPointSet_subset_diff hU
    intro u hu
    obtain ⟨hu_bd, hu_not_V⟩ := h1 hu
    exact ⟨hu_bd, fun huU => hu_not_V ⟨hProper ⟨hu_bd, huU⟩, hu_bd⟩⟩
  have hUi_sub_bd : U_i ⊆ bd S \ G.U := hUi_sub.trans hU_sub_bd
  have hGi_bd_ne : (G_i.V ∩ bd S).Nonempty := hGi_V.symm ▸ hCi_bd
  obtain ⟨v₀, hv₀⟩ := hCi_bd
  have hv₀_Gi : v₀ ∈ G_i.U := G_i.V_subset_U (hGi_V.symm ▸ hv₀.1)
  have hGi_sub_compl : G_i.U ⊆ univ \ (G.U \ G_i.U) := fun z hz => ⟨mem_univ z, fun h => h.2 hz⟩
  have hGi_conn : IsConnected G_i.U := hGi_U ▸ isConnected_compPointSet G hC_i
  have h_in_cc_v₀ : ∀ z ∈ G_i.U ∪ U_i, z ∈ connectedComponentIn (univ \ (G.U \ G_i.U)) v₀ := by
    rintro z (hz_Gi | hz_Ui)
    · exact hGi_conn.isPreconnected.subset_connectedComponentIn hv₀_Gi hGi_sub_compl hz_Gi
    · obtain ⟨v', hv', seg₀, hseg₀, _, K, hK_sub, hK_conn, hv'_K, hz_K⟩ := hUi_conn z hz_Ui
      have hv'_Gi : v' ∈ G_i.U := G_i.V_subset_U hv'.1
      have hv'_cc : v' ∈ connectedComponentIn (univ \ (G.U \ G_i.U)) v₀ :=
        hGi_conn.isPreconnected.subset_connectedComponentIn hv₀_Gi hGi_sub_compl hv'_Gi
      have hseg_sub : seg₀ ⊆ bd S \ G.U := by
        rcases hseg₀.1 with ⟨w, hw, rfl⟩
        refine (connectedComponentIn_subset _ _).trans fun x hx =>
          ⟨hx.1, fun hxU => hx.2 ⟨hProper ⟨hx.1, hxU⟩, hx.1⟩⟩
      have hK_compl : K ⊆ univ \ (G.U \ G_i.U) := by
        refine hK_sub.trans ?_
        rintro x (rfl | hx_seg)
        · exact hGi_sub_compl hv'_Gi
        · exact ⟨mem_univ x, fun h => (hseg_sub hx_seg).2 h.1⟩
      rw [connectedComponentIn_eq hv'_cc]
      exact hK_conn.isPreconnected.subset_connectedComponentIn hv'_K hK_compl hz_K
  have h_same_comp : ∀ a ∈ G_i.U ∪ U_i, ∀ b ∈ G_i.U ∪ U_i,
      b ∈ connectedComponentIn (univ \ (G.U \ G_i.U)) a := by
    intro a ha b hb
    rw [← connectedComponentIn_eq (h_in_cc_v₀ a ha)]
    exact h_in_cc_v₀ b hb
  refine ⟨U_i, hUi_sub, hUi_dual, fun x hx y hy A hChain_i => ?_⟩
  have hxG : x ∈ U ∪ (G.V ∩ bd S) := hx.imp (fun h => hUi_sub h) (fun h => hVi_bd_sub h)
  have hyG : y ∈ U ∪ (G.V ∩ bd S) := hy.imp (fun h => hUi_sub h) (fun h => hVi_bd_sub h)
  obtain ⟨A_G, hChainG, hlen_eq⟩ := liftChain_of_subdrawing hS hProper hProper_i hSub_i
    hK₂_closed hGi_bd_ne hUi_sub_bd h_same_comp hx hy hChain_i
  have hredG := hRed x hxG y hyG A_G hChainG
  have hdiv_le : divisionCount (bd S) Δ_i x y ≤ divisionCount (bd S) Δ x y :=
    divisionCount_le_of_subset hΔ hΔ_i_sub x y
  unfold chainRedundancy at hredG ⊢
  omega
end GraphMinor.GM06
end
section
namespace GraphMinor.GM06
open Set Function Topology Graph GraphMinor.Surface GraphMinor.GM11

variable {S : Type} [TopologicalSpace S]
theorem divisionCount_le_add_of_not_mem {C : Set S} (hC : IsOArc C)
    {Δ : Set (Set S)} (hΔ : IsDivision Δ) (hV_sub : divisionUnion Δ ⊆ C)
    {x y z : S} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) (hy_not : y ∉ divisionUnion Δ) :
    divisionCount C Δ x z ≤ divisionCount C Δ x y + divisionCount C Δ y z := by
  let S_xz := {δ ∈ Δ | (δ ∩ {x, z}).Nonempty ∨ ∃ u ∈ δ, ∃ v ∈ δ, CrossesOn C u v x z}
  let S_xy := {δ ∈ Δ | (δ ∩ {x, y}).Nonempty ∨ ∃ u ∈ δ, ∃ v ∈ δ, CrossesOn C u v x y}
  let S_yz := {δ ∈ Δ | (δ ∩ {y, z}).Nonempty ∨ ∃ u ∈ δ, ∃ v ∈ δ, CrossesOn C u v y z}
  have h_sub : S_xz ⊆ S_xy ∪ S_yz := by
    rintro δ ⟨hδ, hcond⟩
    rcases hcond with ⟨w, hwδ, hwxz⟩ | ⟨u, huδ, v, hvδ, hcr⟩
    · rcases hwxz with rfl | hwz
      · exact Or.inl ⟨hδ, Or.inl ⟨w, hwδ, mem_insert w {y}⟩⟩
      · rw [mem_singleton_iff] at hwz
        subst hwz
        exact Or.inr ⟨hδ, Or.inl ⟨w, hwδ, mem_insert_of_mem y (mem_singleton w)⟩⟩
    · have hu_div : u ∈ divisionUnion Δ := ⟨δ, hδ, huδ⟩
      have hv_div : v ∈ divisionUnion Δ := ⟨δ, hδ, hvδ⟩
      have huy : u ≠ y := fun h => hy_not (h ▸ hu_div)
      have hvy : v ≠ y := fun h => hy_not (h ▸ hv_div)
      by_cases hcr_xy : CrossesOn C u v x y
      · exact Or.inl ⟨hδ, Or.inr ⟨u, huδ, v, hvδ, hcr_xy⟩⟩
      · have hcr_yz : CrossesOn C u v y z := by
          by_contra hcr_yz
          exact not_crossesOn_trans hC (hV_sub hu_div) (hV_sub hv_div)
            hx hy hz huy hvy hcr_xy hcr_yz hcr
        exact Or.inr ⟨hδ, Or.inr ⟨u, huδ, v, hvδ, hcr_yz⟩⟩
  have hxy_fin : S_xy.Finite := hΔ.1.subset fun _ h => h.1
  have hyz_fin : S_yz.Finite := hΔ.1.subset fun _ h => h.1
  unfold divisionCount
  exact (ncard_le_ncard h_sub (hxy_fin.union hyz_fin)).trans (ncard_union_le S_xy S_yz)
theorem divisionCount_le_of_left_eq_zero {C : Set S} (hC : IsOArc C)
    {Δ : Set (Set S)} (hΔ : IsDivision Δ) (hV_sub : divisionUnion Δ ⊆ C)
    {x y z : S} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) (hy_not : y ∉ divisionUnion Δ)
    (h0 : divisionCount C Δ x y = 0) :
    divisionCount C Δ x z ≤ divisionCount C Δ y z := by
  have h := divisionCount_le_add_of_not_mem hC hΔ hV_sub hx hy hz hy_not
  omega
theorem divisionCount_le_of_right_eq_zero {C : Set S} (hC : IsOArc C)
    {Δ : Set (Set S)} (hΔ : IsDivision Δ) (hV_sub : divisionUnion Δ ⊆ C)
    {x y z : S} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) (hy_not : y ∉ divisionUnion Δ)
    (h0 : divisionCount C Δ y z = 0) :
    divisionCount C Δ x z ≤ divisionCount C Δ x y := by
  have h := divisionCount_le_add_of_not_mem hC hΔ hV_sub hx hy hz hy_not
  omega
theorem divisionCount_sdiff_singleton_right (C : Set S) {Δ : Set (Set S)} (hΔ : IsDivision Δ)
    {v : S} (hv : {v} ∈ Δ) (x : S) :
    divisionCount C Δ x v = divisionCount C (Δ \ {{v}}) x v + 1 := by
  let S_full := {δ ∈ Δ | (δ ∩ {x, v}).Nonempty ∨ ∃ a ∈ δ, ∃ b ∈ δ, CrossesOn C a b x v}
  let S_del := {δ ∈ Δ \ {{v}} | (δ ∩ {x, v}).Nonempty ∨ ∃ a ∈ δ, ∃ b ∈ δ, CrossesOn C a b x v}
  have h_eq : S_full = insert {v} S_del := by
    ext δ
    simp only [S_full, S_del, mem_ofPred_eq, mem_sdiff, mem_singleton_iff, mem_insert_iff]
    constructor
    · rintro ⟨hδ, hcond⟩
      rcases eq_or_ne δ {v} with rfl | hne
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hδ, hne⟩, hcond⟩
    · rintro (rfl | ⟨⟨hδ, _⟩, hcond⟩)
      · refine ⟨hv, Or.inl ⟨v, rfl, mem_insert_of_mem x (mem_singleton v)⟩⟩
      · exact ⟨hδ, hcond⟩
  have h_not_mem : {v} ∉ S_del := fun h => h.1.2 rfl
  have h_fin : S_del.Finite := hΔ.1.subset fun _ h => h.1.1
  unfold divisionCount
  change S_full.ncard = S_del.ncard + 1
  rw [h_eq, ncard_insert_of_notMem h_not_mem h_fin]
theorem divisionCount_sdiff_singleton_left (C : Set S) {Δ : Set (Set S)} (hΔ : IsDivision Δ)
    {v : S} (hv : {v} ∈ Δ) (y : S) :
    divisionCount C Δ v y = divisionCount C (Δ \ {{v}}) v y + 1 := by
  let S_full := {δ ∈ Δ | (δ ∩ {v, y}).Nonempty ∨ ∃ a ∈ δ, ∃ b ∈ δ, CrossesOn C a b v y}
  let S_del := {δ ∈ Δ \ {{v}} | (δ ∩ {v, y}).Nonempty ∨ ∃ a ∈ δ, ∃ b ∈ δ, CrossesOn C a b v y}
  have h_eq : S_full = insert {v} S_del := by
    ext δ
    simp only [S_full, S_del, mem_ofPred_eq, mem_sdiff, mem_singleton_iff, mem_insert_iff]
    constructor
    · rintro ⟨hδ, hcond⟩
      rcases eq_or_ne δ {v} with rfl | hne
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨hδ, hne⟩, hcond⟩
    · rintro (rfl | ⟨⟨hδ, _⟩, hcond⟩)
      · refine ⟨hv, Or.inl ⟨v, rfl, mem_insert v {y}⟩⟩
      · exact ⟨hδ, hcond⟩
  have h_not_mem : {v} ∉ S_del := fun h => h.1.2 rfl
  have h_fin : S_del.Finite := hΔ.1.subset fun _ h => h.1.1
  unfold divisionCount
  change S_full.ncard = S_del.ncard + 1
  rw [h_eq, ncard_insert_of_notMem h_not_mem h_fin]
theorem exists_mem_U_of_region_inter_bd_nonempty (hS : IsClosedDiscSpace S)
    {G : Drawing S} (hProper : G.IsProper) (hVG_ne : (G.V ∩ bd S).Nonempty)
    {U : Set S} (hU : IsDualPointSet (bd S) (G.V ∩ bd S) U)
    {r : Set S} (hr : r ∈ G.R) (hr_bd : (r ∩ bd S).Nonempty) :
    ∃ u ∈ U, u ∈ r := by
  have hr_per : ChainTerm.IsPeripheral G (.inr r) :=
    (isPeripheral_inr_iff_inter_bd_nonempty hS hProper hVG_ne hr).mpr hr_bd
  obtain ⟨_, seg, hseg, hseg_sub⟩ := hr_per
  have h_card : (U ∩ seg).ncard = 1 := (hU.2 hVG_ne).2 seg hseg
  obtain ⟨u, hu_eq⟩ := ncard_eq_one.mp h_card
  have hu_mem : u ∈ U ∩ seg := by rw [hu_eq]; exact mem_singleton u
  exact ⟨u, hu_mem.1, hseg_sub hu_mem.2⟩
theorem divisionCount_eq_zero_of_mem_region (hS : IsClosedDiscSpace S)
    {G : Drawing S} (hProper : G.IsProper) (hVG_ne : (G.V ∩ bd S).Nonempty)
    {Δ : Set (Set S)} {U : Set S} (hU : IsDualPointSet (bd S) (G.V ∩ bd S) U)
    (hRed : ∀ a ∈ U ∪ (G.V ∩ bd S), ∀ b ∈ U ∪ (G.V ∩ bd S),
      ∀ A : List (ChainTerm S), IsXYChain G a b A → 0 ≤ chainRedundancy G Δ a b A)
    {r : Set S} (hr : r ∈ G.R) {x y : S}
    (hx : x ∈ U ∪ (G.V ∩ bd S)) (hy : y ∈ U ∪ (G.V ∩ bd S))
    (hxr : x ∈ r) (hyr : y ∈ r) :
    divisionCount (bd S) Δ x y = 0 := by
  have hx_bd : x ∈ bd S := by
    rcases hx with hxU | hxV
    · exact (isDualPointSet_subset_diff hU hxU).1
    · exact hxV.2
  have hr_per : ChainTerm.IsPeripheral G (.inr r) := by
    rw [isPeripheral_inr_iff_inter_bd_nonempty hS hProper hVG_ne hr]
    exact ⟨x, hxr, hx_bd⟩
  have hChain : IsXYChain G x y [.inr r] := by
    refine ⟨List.cons_ne_nil _ _, ?_, List.isChain_singleton _, hxr, hyr, ?_⟩
    · intro t ht
      rw [List.mem_singleton.mp ht]
      exact hr
    · intro ⟨i, hi⟩
      have hi0 : i = 0 := Nat.lt_one_iff.mp hi
      subst hi0
      simpa using hr_per
  have hred := hRed x hx y hy [.inr r] hChain
  have hlen : chainLength ([.inr r] : List (ChainTerm S)) = 0 := by
    simp [chainLength, ChainTerm.IsVertex] <;> exact decide_eq_false_iff_not.mpr id
  unfold chainRedundancy at hred
  omega
theorem divisionCount_sdiff_eq_zero_of_region_incident_v (hS : IsClosedDiscSpace S)
    {G : Drawing S} (hProper : G.IsProper)
    {Δ : Set (Set S)} (hΔ : IsDivision Δ) (hΔ_sub : divisionUnion Δ ⊆ G.V ∩ bd S)
    {v : S} (hv : {v} ∈ Δ)
    {U : Set S} (hU : IsDualPointSet (bd S) (G.V ∩ bd S) U)
    (hRed : ∀ a ∈ U ∪ (G.V ∩ bd S), ∀ b ∈ U ∪ (G.V ∩ bd S),
      ∀ A : List (ChainTerm S), IsXYChain G a b A → 0 ≤ chainRedundancy G Δ a b A)
    {r : Set S} (hr : r ∈ G.R) {u : S} (hu : u ∈ U ∪ (G.V ∩ bd S))
    (hur : u ∈ r) (hvr : v ∈ closure r) :
    divisionCount (bd S) (Δ \ {{v}}) u v = 0 ∧
      divisionCount (bd S) (Δ \ {{v}}) v u = 0 := by
  have hv_bd : v ∈ G.V ∩ bd S := hΔ_sub ⟨{v}, hv, rfl⟩
  have hVG_ne : (G.V ∩ bd S).Nonempty := ⟨v, hv_bd⟩
  have hu_bd : u ∈ bd S := by
    rcases hu with huU | huV
    · exact (isDualPointSet_subset_diff hU huU).1
    · exact huV.2
  have hr_per : ChainTerm.IsPeripheral G (.inr r) := by
    rw [isPeripheral_inr_iff_inter_bd_nonempty hS hProper hVG_ne hr]
    exact ⟨u, hur, hu_bd⟩
  have hv_per : ChainTerm.IsPeripheral G (.inl v) := hv_bd
  have hChain1 : IsXYChain G u v [.inr r, .inl v] := by
    refine ⟨List.cons_ne_nil _ _, ?_, ?_, hur, rfl, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact hr
      · rw [List.mem_singleton.mp ht']
        exact hv_bd.1
    · rw [List.isChain_cons_cons]
      exact ⟨⟨hv_bd.1, hr, hvr⟩, List.isChain_singleton _⟩
    · intro ⟨i, hi⟩
      have hi_cases : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
      rcases hi_cases with rfl | rfl
      · simpa using hr_per
      · simpa using hv_per
  have hChain2 : IsXYChain G v u [.inl v, .inr r] := by
    refine ⟨List.cons_ne_nil _ _, ?_, ?_, rfl, hur, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact hv_bd.1
      · rw [List.mem_singleton.mp ht']
        exact hr
    · rw [List.isChain_cons_cons]
      exact ⟨⟨hv_bd.1, hr, hvr⟩, List.isChain_singleton _⟩
    · intro ⟨i, hi⟩
      have hi_cases : i = 0 ∨ i = 1 := by change i < 2 at hi; omega
      rcases hi_cases with rfl | rfl
      · simpa using hv_per
      · simpa using hr_per
  have hlen1 : chainLength ([.inr r, .inl v] : List (ChainTerm S)) = 1 := rfl
  have hlen2 : chainLength ([.inl v, .inr r] : List (ChainTerm S)) = 1 := rfl
  have hred1 := hRed u hu v (Or.inr hv_bd) [.inr r, .inl v] hChain1
  have hred2 := hRed v (Or.inr hv_bd) u hu [.inl v, .inr r] hChain2
  have hdiv1 := divisionCount_sdiff_singleton_right (bd S) hΔ hv u
  have hdiv2 := divisionCount_sdiff_singleton_left (bd S) hΔ hv u
  unfold chainRedundancy at hred1 hred2
  omega
theorem exists_subregion_closure_of_mem_closure (hS : IsClosedDiscSpace S)
    {G G' : Drawing S} (hProper : G.IsProper) (hSub : G'.IsSubdrawing G)
    {r' : Set S} (hr' : r' ∈ G'.R) {a : S} (ha : a ∈ closure r')
    (ha_not_U : a ∈ r' → a ∉ G.U) :
    ∃ r ∈ G.R, r ⊆ r' ∧ a ∈ closure r ∧ (a ∈ r' → a ∈ r) := by
  have : LocallyPathConnectedSpace S := locallyPathConnectedSpace_of_isClosedDiscSpace hS
  by_cases ha_in : a ∈ r'
  · have haU : a ∉ G.U := ha_not_U ha_in
    obtain ⟨r, hr, har⟩ := exists_region_of_notMem haU
    have hr_sub : r ⊆ r' := subset_region hr' (region_isPreconnected hr)
      (disjoint_left.mpr fun y hy h => region_subset hr hy (hSub.U_subset h)) har ha_in
    exact ⟨r, hr, hr_sub, subset_closure har, fun _ => har⟩
  · let S_sub : Set (Set S) := {r ∈ G.R | r ⊆ r'}
    have hS_fin : S_sub.Finite := (disc_finite_R hS G hProper).subset fun _ h => h.1
    have hr'_sub_cl : r' ⊆ closure (⋃ r ∈ S_sub, r) := by
      intro x hxr'
      rw [mem_closure_iff]
      intro O hO hxO
      obtain ⟨y, ⟨hyO, hyr'⟩, hyU⟩ :=
        disc_exists_notMem_U hS hProper (hO.inter (region_isOpen hr')) ⟨x, hxO, hxr'⟩
      obtain ⟨r, hr, hyr⟩ := exists_region_of_notMem hyU
      have hr_sub : r ⊆ r' := subset_region hr' (region_isPreconnected hr)
        (disjoint_left.mpr fun z hz h => region_subset hr hz (hSub.U_subset h)) hyr hyr'
      exact ⟨y, hyO, mem_iUnion₂.mpr ⟨r, ⟨hr, hr_sub⟩, hyr⟩⟩
    have hcl_sub : closure r' ⊆ ⋃ r ∈ S_sub, closure r := by
      rw [← hS_fin.closure_biUnion]
      exact closure_minimal hr'_sub_cl isClosed_closure
    obtain ⟨r, ⟨hr, hr_sub⟩, ha_cl⟩ := mem_iUnion₂.mp (hcl_sub ha)
    exact ⟨r, hr, hr_sub, ha_cl, fun h => (ha_in h).elim⟩
theorem subregion_eq_or_mem_closure_of_delete_vertex [T1Space S] (hS : IsClosedDiscSpace S)
    {G : Drawing S} (hProper : G.IsProper) (v : S)
    {r' r₁ r₂ : Set S} (hr' : r' ∈ (induceDrawing G (G.V \ {v})).R)
    (hr₁ : r₁ ∈ G.R) (hr₂ : r₂ ∈ G.R) (hs₁ : r₁ ⊆ r') (hs₂ : r₂ ⊆ r') :
    r₁ = r₂ ∨ (v ∈ closure r₁ ∧ v ∈ closure r₂) := by
  have : T2Space S := t2Space_of_isClosedDiscSpace hS
  rcases eq_or_ne r₁ r₂ with rfl | hne
  · exact Or.inl rfl
  · right
    have hSub : (induceDrawing G (G.V \ {v})).IsSubdrawing G :=
      induceDrawing_isSubdrawing G sdiff_subset
    have h_aux : ∀ {c d : Set S}, c ∈ G.R → d ∈ G.R → c ⊆ r' → d ⊆ r' → c ≠ d →
        v ∈ closure c := by
      intro c d hc hd hcs hds hcd
      obtain ⟨e, heG, he_not, a, b, ha_mem, _, _, _, hia, _⟩ :=
        disc_theorem_5_1 hS hProper hSub (Z := {c}) hr' hc (mem_singleton c) hd
          (fun h => hcd (mem_singleton_iff.mp h).symm) hcs hds
      rw [mem_singleton_iff] at ha_mem
      subst ha_mem
      have he_cl : e ⊆ closure a :=
        disc_edge_subset_closure_of_incident hS hProper hia.1 hia.2.1 hia.2.2
      have hcl_sub : closure e ⊆ closure a := closure_minimal he_cl isClosed_closure
      rw [induceDrawing_E] at he_not
      have h_not_sub : ¬ (closure e ∩ G.V ⊆ G.V \ {v}) := fun h => he_not ⟨heG, h⟩
      obtain ⟨z, ⟨hz_cl, hzV⟩, hz_not⟩ := not_subset.mp h_not_sub
      have hzv : z = v := by
        by_contra hzv
        exact hz_not ⟨hzV, hzv⟩
      subst hzv
      exact hcl_sub hz_cl
    exact ⟨h_aux hr₁ hr₂ hs₁ hs₂ hne, h_aux hr₂ hr₁ hs₂ hs₁ hne.symm⟩
private lemma divisionCount_sdiff_eq_zero_of_subregions [T1Space S] (hS : IsClosedDiscSpace S)
    {G : Drawing S} (hProper : G.IsProper)
    {Δ : Set (Set S)} (hΔ : IsDivision Δ) (hΔ_sub : divisionUnion Δ ⊆ G.V ∩ bd S)
    {v : S} (hv : {v} ∈ Δ)
    {U : Set S} (hU : IsDualPointSet (bd S) (G.V ∩ bd S) U)
    (hRed : ∀ a ∈ U ∪ (G.V ∩ bd S), ∀ b ∈ U ∪ (G.V ∩ bd S),
      ∀ A : List (ChainTerm S), IsXYChain G a b A → 0 ≤ chainRedundancy G Δ a b A)
    {r' r₁ r₂ : Set S} (hr' : r' ∈ (induceDrawing G (G.V \ {v})).R)
    (hr₁ : r₁ ∈ G.R) (hr₂ : r₂ ∈ G.R) (hr₁_sub : r₁ ⊆ r') (hr₂_sub : r₂ ⊆ r')
    {a b : S} (ha : a ∈ U ∪ (G.V ∩ bd S)) (hb : b ∈ U ∪ (G.V ∩ bd S))
    (har₁ : a ∈ r₁) (hbr₂ : b ∈ r₂) :
    divisionCount (bd S) (Δ \ {{v}}) a b = 0 := by
  have : T2Space S := t2Space_of_isClosedDiscSpace hS
  have hVG_ne : (G.V ∩ bd S).Nonempty := ⟨v, hΔ_sub ⟨{v}, hv, rfl⟩⟩
  have hU_sub_bd : U ⊆ bd S \ G.U := by
    have h1 := isDualPointSet_subset_diff hU
    intro u hu
    exact ⟨(h1 hu).1, fun huU => (h1 hu).2 ⟨hProper ⟨(h1 hu).1, huU⟩, (h1 hu).1⟩⟩
  rcases subregion_eq_or_mem_closure_of_delete_vertex hS hProper v hr'
      hr₁ hr₂ hr₁_sub hr₂_sub with rfl | ⟨hva, hvb⟩
  · have h0 := divisionCount_eq_zero_of_mem_region hS hProper hVG_ne hU hRed
      hr₁ ha hb har₁ hbr₂
    have hle := divisionCount_le_of_subset (C := bd S) hΔ (sdiff_subset : Δ \ {{v}} ⊆ Δ) a b
    omega
  · have h1 := (divisionCount_sdiff_eq_zero_of_region_incident_v hS hProper hΔ hΔ_sub
      hv hU hRed hr₁ ha har₁ hva).1
    have h2 := (divisionCount_sdiff_eq_zero_of_region_incident_v hS hProper hΔ hΔ_sub
      hv hU hRed hr₂ hb hbr₂ hvb).2
    have hΔ'_div : IsDivision (Δ \ {{v}}) :=
      ⟨hΔ.1.subset sdiff_subset, fun δ hδ => hΔ.2.1 δ hδ.1, hΔ.2.2.subset sdiff_subset⟩
    have hΔ'_sub_bd : divisionUnion (Δ \ {{v}}) ⊆ bd S :=
      (sUnion_mono sdiff_subset).trans (hΔ_sub.trans inter_subset_right)
    have hv_not_Δ' : v ∉ divisionUnion (Δ \ {{v}}) := by
      rintro ⟨δ, ⟨hδ, hne⟩, hvδ⟩
      exact (hΔ.2.2 hδ hv hne).ne_of_mem hvδ rfl rfl
    have ha_bd : a ∈ bd S := ha.elim (fun h => (hU_sub_bd h).1) (fun h => h.2)
    have hb_bd : b ∈ bd S := hb.elim (fun h => (hU_sub_bd h).1) (fun h => h.2)
    have hv_bd : v ∈ bd S := (hΔ_sub ⟨{v}, hv, rfl⟩).2
    have htri := divisionCount_le_add_of_not_mem hS.isOArc_bd hΔ'_div hΔ'_sub_bd
      ha_bd hv_bd hb_bd hv_not_Δ'
    omega
theorem chainRedundancy_nonneg_of_length_one [T1Space S] (hS : IsClosedDiscSpace S)
    {G : Drawing S} (hProper : G.IsProper)
    {Δ : Set (Set S)} (hΔ : IsDivision Δ) (hΔ_sub : divisionUnion Δ ⊆ G.V ∩ bd S)
    {v : S} (hv : {v} ∈ Δ)
    {U U' : Set S} (hU : IsDualPointSet (bd S) (G.V ∩ bd S) U) (hU'_sub : U' ⊆ U)
    (hRed : ∀ a ∈ U ∪ (G.V ∩ bd S), ∀ b ∈ U ∪ (G.V ∩ bd S),
      ∀ A : List (ChainTerm S), IsXYChain G a b A → 0 ≤ chainRedundancy G Δ a b A)
    {x y : S} (hx : x ∈ U' ∪ ((induceDrawing G (G.V \ {v})).V ∩ bd S))
    (hy : y ∈ U' ∪ ((induceDrawing G (G.V \ {v})).V ∩ bd S))
    {A' : List (ChainTerm S)} (hChain : IsXYChain (induceDrawing G (G.V \ {v})) x y A')
    (hlen1 : A'.length = 1) :
    0 ≤ chainRedundancy (induceDrawing G (G.V \ {v})) (Δ \ {{v}}) x y A' := by
  have : T2Space S := t2Space_of_isClosedDiscSpace hS
  let G' := induceDrawing G (G.V \ {v})
  let Δ' := Δ \ {{v}}
  have hSub : G'.IsSubdrawing G := induceDrawing_isSubdrawing G sdiff_subset
  have hxG : x ∈ U ∪ (G.V ∩ bd S) :=
    hx.imp (fun h => hU'_sub h) (fun h => ⟨hSub.1 h.1, h.2⟩)
  have hyG : y ∈ U ∪ (G.V ∩ bd S) :=
    hy.imp (fun h => hU'_sub h) (fun h => ⟨hSub.1 h.1, h.2⟩)
  obtain ⟨t₀, rfl⟩ := List.length_eq_one_iff.mp hlen1
  have ht₀_val := hChain.valid t₀ (List.mem_singleton_self t₀)
  have hhead : ([t₀] : List (ChainTerm S)).head hChain.ne_nil = t₀ := rfl
  have hlast : ([t₀] : List (ChainTerm S)).getLast hChain.ne_nil = t₀ := rfl
  have hmatch_x := hChain.head_matches
  have hmatch_y := hChain.last_matches
  rw [hhead] at hmatch_x
  rw [hlast] at hmatch_y
  rcases t₀ with w | r'
  · change w ∈ G'.V at ht₀_val
    change w = x at hmatch_x
    change w = y at hmatch_y
    subst hmatch_x hmatch_y
    have hw_per : ChainTerm.IsPeripheral G (.inl w) := by
      have hper' := (hChain.peripheral_iff ⟨0, Nat.zero_lt_one⟩).mpr (Or.inl rfl)
      exact ⟨hSub.1 hper'.1, hper'.2⟩
    have hChainG : IsXYChain G w w [.inl w] := by
      refine ⟨List.cons_ne_nil _ _, ?_, List.isChain_singleton _, rfl, rfl, ?_⟩
      · intro t ht; rw [List.mem_singleton.mp ht]; exact hSub.1 ht₀_val
      · intro ⟨i, hi⟩
        have hi0 : i = 0 := Nat.lt_one_iff.mp hi
        subst hi0
        simpa using hw_per
    have hredG := hRed w hxG w hxG [.inl w] hChainG
    have hdiv_le := divisionCount_le_of_subset (C := bd S) hΔ (sdiff_subset : Δ' ⊆ Δ) w w
    unfold chainRedundancy at hredG ⊢
    omega
  · change r' ∈ G'.R at ht₀_val
    change x ∈ r' at hmatch_x
    change y ∈ r' at hmatch_y
    have hU_sub_bd : U ⊆ bd S \ G.U := by
      have h1 := isDualPointSet_subset_diff hU
      intro u hu
      exact ⟨(h1 hu).1, fun huU => (h1 hu).2 ⟨hProper ⟨(h1 hu).1, huU⟩, (h1 hu).1⟩⟩
    have hx_not_U : x ∉ G.U := by
      rcases hx with hxU' | hxV'
      · exact (hU_sub_bd (hU'_sub hxU')).2
      · exact fun _ => region_subset ht₀_val hmatch_x (G'.V_subset_U hxV'.1)
    have hy_not_U : y ∉ G.U := by
      rcases hy with hyU' | hyV'
      · exact (hU_sub_bd (hU'_sub hyU')).2
      · exact fun _ => region_subset ht₀_val hmatch_y (G'.V_subset_U hyV'.1)
    obtain ⟨r_x, hr_x, hr_x_sub, _, hxr_x_in⟩ :=
      exists_subregion_closure_of_mem_closure hS hProper hSub ht₀_val
        (subset_closure hmatch_x) (fun _ => hx_not_U)
    obtain ⟨r_y, hr_y, hr_y_sub, _, hyr_y_in⟩ :=
      exists_subregion_closure_of_mem_closure hS hProper hSub ht₀_val
        (subset_closure hmatch_y) (fun _ => hy_not_U)
    have hxr_x : x ∈ r_x := hxr_x_in hmatch_x
    have hyr_y : y ∈ r_y := hyr_y_in hmatch_y
    have hdiv0 := divisionCount_sdiff_eq_zero_of_subregions hS hProper hΔ hΔ_sub hv hU hRed
      ht₀_val hr_x hr_y hr_x_sub hr_y_sub hxG hyG hxr_x hyr_y
    have hlen0 : chainLength ([.inr r'] : List (ChainTerm S)) = 0 := rfl
    unfold chainRedundancy
    omega
private lemma isXYChain_of_getElem (G : Drawing S) (a b : S) (L : List (ChainTerm S))
    (hlen : 2 ≤ L.length)
    (hvalid : ∀ i : Fin L.length, ChainTerm.IsValid G L[i])
    (hadj : ∀ (i : ℕ) (hi : i + 1 < L.length),
      ChainTerm.AreIncident G (L[i]'(Nat.lt_of_succ_lt hi)) (L[i + 1]'hi))
    (hhead : ChainTerm.MatchesEnd a (L[0]'(by omega)))
    (hlast : ChainTerm.MatchesEnd b (L[L.length - 1]'(by omega)))
    (hper_zero : ChainTerm.IsPeripheral G (L[0]'(by omega)))
    (hper_last : ChainTerm.IsPeripheral G (L[L.length - 1]'(by omega)))
    (hper_mid : ∀ (i : ℕ) (hi : i < L.length), 0 < i → i + 1 < L.length →
      ¬ ChainTerm.IsPeripheral G (L[i]'hi)) :
    IsXYChain G a b L := by
  have hne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
  refine ⟨hne, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
    exact hvalid ⟨i, hi⟩
  · rw [List.isChain_iff_getElem]
    intro i hi
    exact hadj i hi
  · rw [List.head_eq_getElem_zero]
    exact hhead
  · rw [List.getLast_eq_getElem]
    exact hlast
  · intro ⟨i, hi⟩
    change ChainTerm.IsPeripheral G (L[i]'hi) ↔ i = 0 ∨ i + 1 = L.length
    constructor
    · intro hper
      by_contra hnot
      have h1 : i ≠ 0 := fun h0 => hnot (Or.inl h0)
      have h2 : i + 1 ≠ L.length := fun hl => hnot (Or.inr hl)
      exact hper_mid i hi (Nat.pos_of_ne_zero h1) (by omega) hper
    · rintro (rfl | hl)
      · exact hper_zero
      · have hi_eq : i = L.length - 1 := by omega
        subst hi_eq
        exact hper_last
omit [TopologicalSpace S] in
private lemma chainLength_append (L₁ L₂ : List (ChainTerm S)) :
    chainLength (L₁ ++ L₂) = chainLength L₁ + chainLength L₂ := by
  simp [chainLength, List.filter_append]
omit [TopologicalSpace S] in
private lemma chainLength_cons (t : ChainTerm S) (L : List (ChainTerm S)) :
    chainLength (t :: L) = (if t.IsVertex then 1 else 0) + chainLength L := by
  by_cases h : t.IsVertex <;> simp [chainLength, h, Nat.add_comm]
omit [TopologicalSpace S] in
private lemma chainLength_eq_of_isVertex_eq {L₁ L₂ : List (ChainTerm S)}
    (hlen : L₁.length = L₂.length)
    (hisV : ∀ (i : ℕ) (hi : i < L₁.length),
      ChainTerm.IsVertex (L₁[i]'hi) ↔ ChainTerm.IsVertex (L₂[i]'(hlen ▸ hi))) :
    chainLength L₁ = chainLength L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a L₁ ih =>
    cases L₂ with
    | nil => simp at hlen
    | cons b L₂ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have h0 : a.IsVertex ↔ b.IsVertex := hisV 0 (Nat.zero_lt_succ _)
      have hite : (if a.IsVertex then 1 else 0) = (if b.IsVertex then 1 else 0) := by
        by_cases ha : a.IsVertex
        · have hb : b.IsVertex := h0.mp ha
          simp [ha, hb]
        · have hb : ¬ b.IsVertex := fun hb => ha (h0.mpr hb)
          simp [ha, hb]
      have htail : chainLength L₁ = chainLength L₂ :=
        ih hlen (fun i hi => hisV (i + 1) (Nat.succ_lt_succ hi))
      rw [chainLength_cons, chainLength_cons, hite, htail]
omit [TopologicalSpace S] in
private lemma chainLength_drop_antitone (L : List (ChainTerm S)) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    chainLength (L.drop k₂) ≤ chainLength (L.drop k₁) := by
  have hd : (L.drop k₁).take (k₂ - k₁) ++ L.drop k₂ = L.drop k₁ := by
    have h1 := List.take_append_drop (k₂ - k₁) (L.drop k₁)
    rwa [List.drop_drop, Nat.add_sub_of_le h] at h1
  have hc := congrArg chainLength hd
  rw [chainLength_append] at hc
  omega
omit [TopologicalSpace S] in
private lemma chainLength_take_add_drop_le (A : List (ChainTerm S))
    {j₁ j₂ : ℕ} (hj₁ : j₁ < A.length) (hle : j₁ ≤ j₂)
    (hnotV : ¬ ChainTerm.IsVertex (A[j₁]'hj₁)) :
    chainLength (A.take (j₁ + 1)) + chainLength (A.drop j₂) ≤ chainLength A := by
  have hsplit : chainLength (A.take (j₁ + 1)) + chainLength (A.drop (j₁ + 1)) = chainLength A := by
    rw [← chainLength_append, List.take_append_drop]
  have hcons : A.drop j₁ = A[j₁] :: A.drop (j₁ + 1) := List.drop_eq_getElem_cons hj₁
  have hite0 : (if (A[j₁]'hj₁).IsVertex then 1 else 0) = 0 := by
    simp [hnotV]
  have hdrop_eq : chainLength (A.drop j₁) = chainLength (A.drop (j₁ + 1)) := by
    rw [hcons, chainLength_cons, hite0, zero_add]
  have hmono := chainLength_drop_antitone A hle
  omega
private lemma exists_left_raw_term [T1Space S] (hS : IsClosedDiscSpace S)
    {G : Drawing S} (hProper : G.IsProper) (v : S)
    {U U' : Set S} (hU : IsDualPointSet (bd S) (G.V ∩ bd S) U) (hU'_sub : U' ⊆ U)
    (hVG_ne : (G.V ∩ bd S).Nonempty)
    {x y : S} (hx : x ∈ U' ∪ ((induceDrawing G (G.V \ {v})).V ∩ bd S))
    {A' : List (ChainTerm S)} (hChain : IsXYChain (induceDrawing G (G.V \ {v})) x y A')
    (i : Fin A'.length) :
    ∃ t : ChainTerm S,
      t.IsValid G ∧
      (t.IsVertex ↔ (A'[i]).IsVertex) ∧
      (∀ w, A'[i] = .inl w ↔ t = .inl w) ∧
      (∀ r', A'[i] = .inr r' → ∃ r ∈ G.R, t = .inr r ∧ r ⊆ r') ∧
      (i.1 = 0 → t.MatchesEnd x ∧ t.IsPeripheral G) ∧
      (∀ (h0 : 0 < i.1) (w : S),
        A'[i.1 - 1]'(by omega) = .inl w → ChainTerm.AreIncident G (.inl w) t) := by
  let G' := induceDrawing G (G.V \ {v})
  have hSub : G'.IsSubdrawing G := induceDrawing_isSubdrawing G sdiff_subset
  have hval' : (A'[i]).IsValid G' := hChain.valid A'[i] (List.getElem_mem _)
  rcases hAi : A'[i] with w | r'
  · rw [hAi] at hval'
    change w ∈ G'.V at hval'
    refine ⟨.inl w, hSub.1 hval', Iff.rfl, fun _ => Iff.rfl, ?_, ?_, ?_⟩
    · intro _ h; cases h
    · intro hi0
      have hhead : A'.head hChain.ne_nil = A'[i] := by
        rw [List.head_eq_getElem_zero]
        congr 1
        exact hi0.symm
      have hm := hChain.head_matches
      rw [hhead, hAi] at hm
      have hper' := (hChain.peripheral_iff i).mpr (Or.inl hi0)
      rw [hAi] at hper'
      exact ⟨hm, hSub.1 hper'.1, hper'.2⟩
    · intro h0 w' hw'
      have hadj' := List.isChain_iff_getElem.mp hChain.isChain (i.1 - 1) (by omega)
      have hidx : i.1 - 1 + 1 = i.1 := Nat.sub_add_cancel h0
      change ChainTerm.AreIncident G' (A'[i.1 - 1]'(by omega)) (A'[i.1 - 1 + 1]'(by omega)) at hadj'
      simp only [hidx] at hadj'
      have hAi' : A'[i.1] = .inl w := hAi
      rw [hw', hAi'] at hadj'
      exact False.elim hadj'
  · rw [hAi] at hval'
    change r' ∈ G'.R at hval'
    by_cases hi0 : i.1 = 0
    · have hhead : A'.head hChain.ne_nil = A'[i] := by
        rw [List.head_eq_getElem_zero]
        congr 1
        exact hi0.symm
      have hmx : x ∈ r' := by
        have hm := hChain.head_matches
        rw [hhead, hAi] at hm
        exact hm
      have hU_sub_bd : U ⊆ bd S \ G.U := by
        have h1 := isDualPointSet_subset_diff hU
        intro u hu
        exact ⟨(h1 hu).1, fun huU => (h1 hu).2 ⟨hProper ⟨(h1 hu).1, huU⟩, (h1 hu).1⟩⟩
      have hx_not_U : x ∉ G.U := by
        rcases hx with hxU' | hxV'
        · exact (hU_sub_bd (hU'_sub hxU')).2
        · exact fun _ => region_subset hval' hmx (G'.V_subset_U hxV'.1)
      have hx_bd : x ∈ bd S := by
        rcases hx with hxU' | hxV'
        · exact (hU_sub_bd (hU'_sub hxU')).1
        · exact hxV'.2
      obtain ⟨r, hr, hr_sub, _, hxr_in⟩ :=
        exists_subregion_closure_of_mem_closure hS hProper hSub hval'
          (subset_closure hmx) (fun _ => hx_not_U)
      have hxr : x ∈ r := hxr_in hmx
      have hper_r : ChainTerm.IsPeripheral G (.inr r) :=
        (isPeripheral_inr_iff_inter_bd_nonempty hS hProper hVG_ne hr).mpr ⟨x, hxr, hx_bd⟩
      refine ⟨.inr r, hr, Iff.rfl, ?_, ?_, fun _ => ⟨hxr, hper_r⟩, fun h0 => by omega⟩
      · intro w; constructor <;> intro h <;> cases h
      · intro r'' hr''
        cases hr''
        exact ⟨r, hr, rfl, hr_sub⟩
    · have h0 : 0 < i.1 := Nat.pos_of_ne_zero hi0
      have hadj' := List.isChain_iff_getElem.mp hChain.isChain (i.1 - 1) (by omega)
      have hidx : i.1 - 1 + 1 = i.1 := Nat.sub_add_cancel h0
      change ChainTerm.AreIncident G' (A'[i.1 - 1]'(by omega)) (A'[i.1 - 1 + 1]'(by omega)) at hadj'
      simp only [hidx] at hadj'
      have hAi' : A'[i.1] = .inr r' := hAi
      rw [hAi'] at hadj'
      rcases hprev : A'[i.1 - 1]'(by omega) with w₀ | r₀
      · rw [hprev] at hadj'
        rcases hadj' with ⟨hw₀_V', _, hw₀_cl⟩
        have hw₀_not_r' : w₀ ∉ r' := fun h => region_subset hval' h (G'.V_subset_U hw₀_V')
        obtain ⟨r, hr, hr_sub, hw₀_clr, _⟩ :=
          exists_subregion_closure_of_mem_closure hS hProper hSub hval'
            hw₀_cl (fun h => absurd h hw₀_not_r')
        refine ⟨.inr r, hr, Iff.rfl, ?_, ?_, fun h => absurd h hi0, ?_⟩
        · intro w; constructor <;> intro h <;> cases h
        · intro r'' hr''
          cases hr''
          exact ⟨r, hr, rfl, hr_sub⟩
        · intro _ w hw
          rw [hprev] at hw
          cases hw
          exact ⟨hSub.1 hw₀_V', hr, hw₀_clr⟩
      · rw [hprev] at hadj'
        exact False.elim hadj'
private lemma exists_right_raw_term [T1Space S] (hS : IsClosedDiscSpace S)
    {G : Drawing S} (hProper : G.IsProper) (v : S)
    {U U' : Set S} (hU : IsDualPointSet (bd S) (G.V ∩ bd S) U) (hU'_sub : U' ⊆ U)
    (hVG_ne : (G.V ∩ bd S).Nonempty)
    {x y : S} (hy : y ∈ U' ∪ ((induceDrawing G (G.V \ {v})).V ∩ bd S))
    {A' : List (ChainTerm S)} (hChain : IsXYChain (induceDrawing G (G.V \ {v})) x y A')
    (i : Fin A'.length) :
    ∃ t : ChainTerm S,
      t.IsValid G ∧
      (t.IsVertex ↔ (A'[i]).IsVertex) ∧
      (∀ w, A'[i] = .inl w ↔ t = .inl w) ∧
      (∀ r', A'[i] = .inr r' → ∃ r ∈ G.R, t = .inr r ∧ r ⊆ r') ∧
      (i.1 + 1 = A'.length → t.MatchesEnd y ∧ t.IsPeripheral G) ∧
      (∀ (h1 : i.1 + 1 < A'.length) (w : S),
        A'[i.1 + 1]'h1 = .inl w → ChainTerm.AreIncident G t (.inl w)) := by
  let G' := induceDrawing G (G.V \ {v})
  have hSub : G'.IsSubdrawing G := induceDrawing_isSubdrawing G sdiff_subset
  have hval' : (A'[i]).IsValid G' := hChain.valid A'[i] (List.getElem_mem _)
  rcases hAi : A'[i] with w | r'
  · rw [hAi] at hval'
    change w ∈ G'.V at hval'
    refine ⟨.inl w, hSub.1 hval', Iff.rfl, fun _ => Iff.rfl, ?_, ?_, ?_⟩
    · intro _ h; cases h
    · intro hilast
      have hlast : A'.getLast hChain.ne_nil = A'[i] := by
        rw [List.getLast_eq_getElem]
        congr 1
        omega
      have hm := hChain.last_matches
      rw [hlast, hAi] at hm
      have hper' := (hChain.peripheral_iff i).mpr (Or.inr hilast)
      rw [hAi] at hper'
      exact ⟨hm, hSub.1 hper'.1, hper'.2⟩
    · intro h1 w' hw'
      have hadj' := List.isChain_iff_getElem.mp hChain.isChain i.1 h1
      change ChainTerm.AreIncident G' (A'[i]) (A'[i.1 + 1]'h1) at hadj'
      rw [hAi, hw'] at hadj'
      exact False.elim hadj'
  · rw [hAi] at hval'
    change r' ∈ G'.R at hval'
    by_cases hilast : i.1 + 1 = A'.length
    · have hlast : A'.getLast hChain.ne_nil = A'[i] := by
        rw [List.getLast_eq_getElem]
        congr 1
        omega
      have hmy : y ∈ r' := by
        have hm := hChain.last_matches
        rw [hlast, hAi] at hm
        exact hm
      have hU_sub_bd : U ⊆ bd S \ G.U := by
        have h1 := isDualPointSet_subset_diff hU
        intro u hu
        exact ⟨(h1 hu).1, fun huU => (h1 hu).2 ⟨hProper ⟨(h1 hu).1, huU⟩, (h1 hu).1⟩⟩
      have hy_not_U : y ∉ G.U := by
        rcases hy with hyU' | hyV'
        · exact (hU_sub_bd (hU'_sub hyU')).2
        · exact fun _ => region_subset hval' hmy (G'.V_subset_U hyV'.1)
      have hy_bd : y ∈ bd S := by
        rcases hy with hyU' | hyV'
        · exact (hU_sub_bd (hU'_sub hyU')).1
        · exact hyV'.2
      obtain ⟨r, hr, hr_sub, _, hyr_in⟩ :=
        exists_subregion_closure_of_mem_closure hS hProper hSub hval'
          (subset_closure hmy) (fun _ => hy_not_U)
      have hyr : y ∈ r := hyr_in hmy
      have hper_r : ChainTerm.IsPeripheral G (.inr r) :=
        (isPeripheral_inr_iff_inter_bd_nonempty hS hProper hVG_ne hr).mpr ⟨y, hyr, hy_bd⟩
      refine ⟨.inr r, hr, Iff.rfl, ?_, ?_, fun _ => ⟨hyr, hper_r⟩, fun h1 => by omega⟩
      · intro w; constructor <;> intro h <;> cases h
      · intro r'' hr''
        cases hr''
        exact ⟨r, hr, rfl, hr_sub⟩
    · have h1 : i.1 + 1 < A'.length := by omega
      have hadj' := List.isChain_iff_getElem.mp hChain.isChain i.1 h1
      change ChainTerm.AreIncident G' (A'[i]) (A'[i.1 + 1]'h1) at hadj'
      rw [hAi] at hadj'
      rcases hnext : A'[i.1 + 1]'h1 with w₀ | r₀
      · rw [hnext] at hadj'
        rcases hadj' with ⟨hw₀_V', _, hw₀_cl⟩
        have hw₀_not_r' : w₀ ∉ r' := fun h => region_subset hval' h (G'.V_subset_U hw₀_V')
        obtain ⟨r, hr, hr_sub, hw₀_clr, _⟩ :=
          exists_subregion_closure_of_mem_closure hS hProper hSub hval'
            hw₀_cl (fun h => absurd h hw₀_not_r')
        refine ⟨.inr r, hr, Iff.rfl, ?_, ?_, fun h => absurd h hilast, ?_⟩
        · intro w; constructor <;> intro h <;> cases h
        · intro r'' hr''
          cases hr''
          exact ⟨r, hr, rfl, hr_sub⟩
        · intro _ w hw
          rw [hnext] at hw
          cases hw
          exact ⟨hSub.1 hw₀_V', hr, hw₀_clr⟩
      · rw [hnext] at hadj'
        exact False.elim hadj'
private lemma not_isPeripheral_of_sub_internal [T1Space S] (hS : IsClosedDiscSpace S)
    {G : Drawing S} (hProper : G.IsProper) (v : S) (hVG_ne : (G.V ∩ bd S).Nonempty)
    (hVG'_ne : ((induceDrawing G (G.V \ {v})).V ∩ bd S).Nonempty)
    {x y : S} {A' : List (ChainTerm S)}
    (hChain : IsXYChain (induceDrawing G (G.V \ {v})) x y A')
    (i : Fin A'.length) (h0 : 0 < i.1) (h1 : i.1 + 1 < A'.length)
    {t : ChainTerm S}
    (hinl : ∀ w, A'[i] = .inl w ↔ t = .inl w)
    (hinr : ∀ r', A'[i] = .inr r' → ∃ r ∈ G.R, t = .inr r ∧ r ⊆ r') :
    ¬ t.IsPeripheral G := by
  let G' := induceDrawing G (G.V \ {v})
  have hProper' : G'.IsProper := induceDrawing_isProper G hProper sdiff_subset
  have hnot_per' : ¬ (A'[i]).IsPeripheral G' := by
    rw [hChain.peripheral_iff i]
    omega
  have hval' : (A'[i]).IsValid G' := hChain.valid A'[i] (List.getElem_mem _)
  rcases hAi : A'[i] with w | r'
  · have ht : t = .inl w := (hinl w).mp hAi
    rw [ht]
    rw [hAi] at hnot_per' hval'
    intro hper
    exact hnot_per' ⟨hval', hper.2⟩
  · obtain ⟨r, hr, rfl, hr_sub⟩ := hinr r' hAi
    rw [hAi] at hnot_per' hval'
    change r' ∈ G'.R at hval'
    intro hper
    obtain ⟨z, hzr, hz_bd⟩ :=
      (isPeripheral_inr_iff_inter_bd_nonempty hS hProper hVG_ne hr).mp hper
    exact hnot_per' ((isPeripheral_inr_iff_inter_bd_nonempty hS hProper' hVG'_ne hval').mpr
      ⟨z, hr_sub hzr, hz_bd⟩)
private lemma incident_v_of_sub_ne [T1Space S] (hS : IsClosedDiscSpace S)
    {G : Drawing S} (hProper : G.IsProper) {v : S} (hv_V : v ∈ G.V)
    {x y : S} {A' : List (ChainTerm S)}
    (hChain : IsXYChain (induceDrawing G (G.V \ {v})) x y A')
    (i : Fin A'.length) {t₁ t₂ : ChainTerm S}
    (hinl₁ : ∀ w, A'[i] = .inl w ↔ t₁ = .inl w)
    (hinr₁ : ∀ r', A'[i] = .inr r' → ∃ r ∈ G.R, t₁ = .inr r ∧ r ⊆ r')
    (hinl₂ : ∀ w, A'[i] = .inl w ↔ t₂ = .inl w)
    (hinr₂ : ∀ r', A'[i] = .inr r' → ∃ r ∈ G.R, t₂ = .inr r ∧ r ⊆ r')
    (hne : t₁ ≠ t₂) :
    ¬ (A'[i]).IsVertex ∧ ChainTerm.AreIncident G t₁ (.inl v) ∧
      ChainTerm.AreIncident G (.inl v) t₂ := by
  have hval' : (A'[i]).IsValid (induceDrawing G (G.V \ {v})) :=
    hChain.valid A'[i] (List.getElem_mem _)
  rcases hAi : A'[i] with w | r'
  · exfalso
    exact hne (((hinl₁ w).mp hAi).trans ((hinl₂ w).mp hAi).symm)
  · rw [hAi] at hval'
    obtain ⟨r₁, hr₁, rfl, hr₁_sub⟩ := hinr₁ r' hAi
    obtain ⟨r₂, hr₂, rfl, hr₂_sub⟩ := hinr₂ r' hAi
    have hr_ne : r₁ ≠ r₂ := fun h => hne (congrArg Sum.inr h)
    rcases subregion_eq_or_mem_closure_of_delete_vertex hS hProper v hval'
        hr₁ hr₂ hr₁_sub hr₂_sub with heq | ⟨hv₁, hv₂⟩
    · exact absurd heq hr_ne
    · exact ⟨not_false, ⟨hv_V, hr₁, hv₁⟩, ⟨hv_V, hr₂, hv₂⟩⟩
private lemma exists_left_endpoint_adjustment [T1Space S] (hS : IsClosedDiscSpace S)
    {G : Drawing S} (hProper : G.IsProper)
    {Δ : Set (Set S)} (hΔ : IsDivision Δ) (hΔ_sub : divisionUnion Δ ⊆ G.V ∩ bd S)
    {v : S} (hv : {v} ∈ Δ)
    {U : Set S} (hU : IsDualPointSet (bd S) (G.V ∩ bd S) U)
    (hRed : ∀ a ∈ U ∪ (G.V ∩ bd S), ∀ b ∈ U ∪ (G.V ∩ bd S),
      ∀ A : List (ChainTerm S), IsXYChain G a b A → 0 ≤ chainRedundancy G Δ a b A)
    {x y : S} (hxG : x ∈ U ∪ (G.V ∩ bd S)) (hyG : y ∈ U ∪ (G.V ∩ bd S))
    {A' : List (ChainTerm S)} (hChain : IsXYChain (induceDrawing G (G.V \ {v})) x y A')
    (hlen2 : 2 ≤ A'.length)
    {t_L₀ t_R₀ : ChainTerm S}
    (hinl_L : ∀ w, A'[0]'(by omega) = .inl w ↔ t_L₀ = .inl w)
    (hinr_L : ∀ r', A'[0]'(by omega) = .inr r' → ∃ r ∈ G.R, t_L₀ = .inr r ∧ r ⊆ r')
    (h0_L : t_L₀.MatchesEnd x ∧ t_L₀.IsPeripheral G)
    (hinl_R : ∀ w, A'[0]'(by omega) = .inl w ↔ t_R₀ = .inl w)
    (hinr_R : ∀ r', A'[0]'(by omega) = .inr r' → ∃ r ∈ G.R, t_R₀ = .inr r ∧ r ⊆ r') :
    ∃ (x_eff : S) (t_L₀' : ChainTerm S),
      x_eff ∈ U ∪ (G.V ∩ bd S) ∧
      divisionCount (bd S) (Δ \ {{v}}) x y ≤ divisionCount (bd S) (Δ \ {{v}}) x_eff y ∧
      (t_L₀' = t_L₀ ∨ t_L₀' = t_R₀) ∧
      t_L₀'.MatchesEnd x_eff ∧ t_L₀'.IsPeripheral G ∧
      (t_L₀' ≠ t_R₀ → ¬ t_R₀.IsPeripheral G) := by
  have : T2Space S := t2Space_of_isClosedDiscSpace hS
  have hVG_ne : (G.V ∩ bd S).Nonempty := ⟨v, hΔ_sub ⟨{v}, hv, rfl⟩⟩
  by_cases hcase : t_R₀.IsPeripheral G ∧ t_L₀ ≠ t_R₀
  · rcases hcase with ⟨hper_R, hne⟩
    have hval' : (A'[0]'(by omega)).IsValid (induceDrawing G (G.V \ {v})) :=
      hChain.valid (A'[0]'(by omega)) (List.getElem_mem _)
    rcases hA0 : A'[0]'(by omega) with w | r'
    · exfalso
      exact hne (((hinl_L w).mp hA0).trans ((hinl_R w).mp hA0).symm)
    · rw [hA0] at hval'
      obtain ⟨r₁, hr₁, ht_L₀, hr₁_sub⟩ := hinr_L r' hA0
      obtain ⟨r₂, hr₂, ht_R₀, hr₂_sub⟩ := hinr_R r' hA0
      have hxr₁ : x ∈ r₁ := by
        have hm := h0_L.1
        rw [ht_L₀] at hm
        exact hm
      have hper_r₂ : ChainTerm.IsPeripheral G (.inr r₂) := ht_R₀ ▸ hper_R
      have hr₂_bd : (r₂ ∩ bd S).Nonempty :=
        (isPeripheral_inr_iff_inter_bd_nonempty hS hProper hVG_ne hr₂).mp hper_r₂
      obtain ⟨x₀, hx₀U, hx₀r₂⟩ :=
        exists_mem_U_of_region_inter_bd_nonempty hS hProper hVG_ne hU hr₂ hr₂_bd
      have hx₀G : x₀ ∈ U ∪ (G.V ∩ bd S) := Or.inl hx₀U
      have hdiv0 := divisionCount_sdiff_eq_zero_of_subregions hS hProper hΔ hΔ_sub hv hU hRed
        hval' hr₁ hr₂ hr₁_sub hr₂_sub hxG hx₀G hxr₁ hx₀r₂
      have hU_sub_bd : U ⊆ bd S \ G.U := by
        have h1 := isDualPointSet_subset_diff hU
        intro u hu
        exact ⟨(h1 hu).1, fun huU => (h1 hu).2 ⟨hProper ⟨(h1 hu).1, huU⟩, (h1 hu).1⟩⟩
      have hx_bd : x ∈ bd S := hxG.elim (fun h => (hU_sub_bd h).1) (fun h => h.2)
      have hx₀_bd : x₀ ∈ bd S := (hU_sub_bd hx₀U).1
      have hy_bd : y ∈ bd S := hyG.elim (fun h => (hU_sub_bd h).1) (fun h => h.2)
      have hx₀_not : x₀ ∉ divisionUnion (Δ \ {{v}}) := fun h =>
        (hU_sub_bd hx₀U).2 (G.V_subset_U (hΔ_sub ((sUnion_mono sdiff_subset) h)).1)
      have hΔ'_div : IsDivision (Δ \ {{v}}) :=
        ⟨hΔ.1.subset sdiff_subset, fun δ hδ => hΔ.2.1 δ hδ.1, hΔ.2.2.subset sdiff_subset⟩
      have hΔ'_sub_bd : divisionUnion (Δ \ {{v}}) ⊆ bd S :=
        (sUnion_mono sdiff_subset).trans (hΔ_sub.trans inter_subset_right)
      have hle := divisionCount_le_of_left_eq_zero hS.isOArc_bd hΔ'_div hΔ'_sub_bd
        hx_bd hx₀_bd hy_bd hx₀_not hdiv0
      have hm₀ : t_R₀.MatchesEnd x₀ := by
        rw [ht_R₀]
        exact hx₀r₂
      exact ⟨x₀, t_R₀, hx₀G, hle, Or.inr rfl, hm₀, hper_R, fun h => absurd rfl h⟩
  · refine ⟨x, t_L₀, hxG, le_rfl, Or.inl rfl, h0_L.1, h0_L.2, ?_⟩
    intro hne hper_R
    exact hcase ⟨hper_R, hne⟩
private lemma exists_right_endpoint_adjustment [T1Space S] (hS : IsClosedDiscSpace S)
    {G : Drawing S} (hProper : G.IsProper)
    {Δ : Set (Set S)} (hΔ : IsDivision Δ) (hΔ_sub : divisionUnion Δ ⊆ G.V ∩ bd S)
    {v : S} (hv : {v} ∈ Δ)
    {U : Set S} (hU : IsDualPointSet (bd S) (G.V ∩ bd S) U)
    (hRed : ∀ a ∈ U ∪ (G.V ∩ bd S), ∀ b ∈ U ∪ (G.V ∩ bd S),
      ∀ A : List (ChainTerm S), IsXYChain G a b A → 0 ≤ chainRedundancy G Δ a b A)
    {x_eff y : S} (hx_effG : x_eff ∈ U ∪ (G.V ∩ bd S)) (hyG : y ∈ U ∪ (G.V ∩ bd S))
    {x : S} {A' : List (ChainTerm S)} (hChain : IsXYChain (induceDrawing G (G.V \ {v})) x y A')
    (hlen2 : 2 ≤ A'.length)
    {t_Ll t_Rl : ChainTerm S}
    (hinl_L : ∀ w, A'[A'.length - 1]'(by omega) = .inl w ↔ t_Ll = .inl w)
    (hinr_L : ∀ r', A'[A'.length - 1]'(by omega) = .inr r' → ∃ r ∈ G.R, t_Ll = .inr r ∧ r ⊆ r')
    (hinl_R : ∀ w, A'[A'.length - 1]'(by omega) = .inl w ↔ t_Rl = .inl w)
    (hinr_R : ∀ r', A'[A'.length - 1]'(by omega) = .inr r' → ∃ r ∈ G.R, t_Rl = .inr r ∧ r ⊆ r')
    (hl_R : t_Rl.MatchesEnd y ∧ t_Rl.IsPeripheral G) :
    ∃ (y_eff : S) (t_Rl' : ChainTerm S),
      y_eff ∈ U ∪ (G.V ∩ bd S) ∧
      divisionCount (bd S) (Δ \ {{v}}) x_eff y ≤ divisionCount (bd S) (Δ \ {{v}}) x_eff y_eff ∧
      (t_Rl' = t_Rl ∨ t_Rl' = t_Ll) ∧
      t_Rl'.MatchesEnd y_eff ∧ t_Rl'.IsPeripheral G ∧
      (t_Ll ≠ t_Rl' → ¬ t_Ll.IsPeripheral G) := by
  have : T2Space S := t2Space_of_isClosedDiscSpace hS
  have hVG_ne : (G.V ∩ bd S).Nonempty := ⟨v, hΔ_sub ⟨{v}, hv, rfl⟩⟩
  by_cases hcase : t_Ll.IsPeripheral G ∧ t_Ll ≠ t_Rl
  · rcases hcase with ⟨hper_L, hne⟩
    have hval' : (A'[A'.length - 1]'(by omega)).IsValid (induceDrawing G (G.V \ {v})) :=
      hChain.valid (A'[A'.length - 1]'(by omega)) (List.getElem_mem _)
    rcases hAl : A'[A'.length - 1]'(by omega) with w | r'
    · exfalso
      exact hne (((hinl_L w).mp hAl).trans ((hinl_R w).mp hAl).symm)
    · rw [hAl] at hval'
      obtain ⟨r₁, hr₁, ht_Ll, hr₁_sub⟩ := hinr_L r' hAl
      obtain ⟨r₂, hr₂, ht_Rl, hr₂_sub⟩ := hinr_R r' hAl
      have hyr₂ : y ∈ r₂ := by
        have hm := hl_R.1
        rw [ht_Rl] at hm
        exact hm
      have hper_r₁ : ChainTerm.IsPeripheral G (.inr r₁) := ht_Ll ▸ hper_L
      have hr₁_bd : (r₁ ∩ bd S).Nonempty :=
        (isPeripheral_inr_iff_inter_bd_nonempty hS hProper hVG_ne hr₁).mp hper_r₁
      obtain ⟨y₀, hy₀U, hy₀r₁⟩ :=
        exists_mem_U_of_region_inter_bd_nonempty hS hProper hVG_ne hU hr₁ hr₁_bd
      have hy₀G : y₀ ∈ U ∪ (G.V ∩ bd S) := Or.inl hy₀U
      have hdiv0 := divisionCount_sdiff_eq_zero_of_subregions hS hProper hΔ hΔ_sub hv hU hRed
        hval' hr₁ hr₂ hr₁_sub hr₂_sub hy₀G hyG hy₀r₁ hyr₂
      have hU_sub_bd : U ⊆ bd S \ G.U := by
        have h1 := isDualPointSet_subset_diff hU
        intro u hu
        exact ⟨(h1 hu).1, fun huU => (h1 hu).2 ⟨hProper ⟨(h1 hu).1, huU⟩, (h1 hu).1⟩⟩
      have hx_eff_bd : x_eff ∈ bd S := hx_effG.elim (fun h => (hU_sub_bd h).1) (fun h => h.2)
      have hy₀_bd : y₀ ∈ bd S := (hU_sub_bd hy₀U).1
      have hy_bd : y ∈ bd S := hyG.elim (fun h => (hU_sub_bd h).1) (fun h => h.2)
      have hy₀_not : y₀ ∉ divisionUnion (Δ \ {{v}}) := fun h =>
        (hU_sub_bd hy₀U).2 (G.V_subset_U (hΔ_sub ((sUnion_mono sdiff_subset) h)).1)
      have hΔ'_div : IsDivision (Δ \ {{v}}) :=
        ⟨hΔ.1.subset sdiff_subset, fun δ hδ => hΔ.2.1 δ hδ.1, hΔ.2.2.subset sdiff_subset⟩
      have hΔ'_sub_bd : divisionUnion (Δ \ {{v}}) ⊆ bd S :=
        (sUnion_mono sdiff_subset).trans (hΔ_sub.trans inter_subset_right)
      have hle := divisionCount_le_of_right_eq_zero hS.isOArc_bd hΔ'_div hΔ'_sub_bd
        hx_eff_bd hy₀_bd hy_bd hy₀_not hdiv0
      have hm₀ : t_Ll.MatchesEnd y₀ := by
        rw [ht_Ll]
        exact hy₀r₁
      exact ⟨y₀, t_Ll, hy₀G, hle, Or.inr rfl, hm₀, hper_L, fun h => absurd rfl h⟩
  · refine ⟨y, t_Rl, hyG, le_rfl, Or.inl rfl, hl_R.1, hl_R.2, ?_⟩
    intro hne hper_L
    exact hcase ⟨hper_L, hne⟩
private lemma exists_chain_lift_data [T1Space S] (hS : IsClosedDiscSpace S)
    {G : Drawing S} (hProper : G.IsProper)
    {Δ : Set (Set S)} (hΔ : IsDivision Δ) (hΔ_sub : divisionUnion Δ ⊆ G.V ∩ bd S)
    {v : S} (hv : {v} ∈ Δ)
    {U U' : Set S} (hU : IsDualPointSet (bd S) (G.V ∩ bd S) U) (hU'_sub : U' ⊆ U)
    (hVG'_ne : ((induceDrawing G (G.V \ {v})).V ∩ bd S).Nonempty)
    (hRed : ∀ a ∈ U ∪ (G.V ∩ bd S), ∀ b ∈ U ∪ (G.V ∩ bd S),
      ∀ A : List (ChainTerm S), IsXYChain G a b A → 0 ≤ chainRedundancy G Δ a b A)
    {x y : S} (hx : x ∈ U' ∪ ((induceDrawing G (G.V \ {v})).V ∩ bd S))
    (hy : y ∈ U' ∪ ((induceDrawing G (G.V \ {v})).V ∩ bd S))
    {A' : List (ChainTerm S)} (hChain : IsXYChain (induceDrawing G (G.V \ {v})) x y A')
    (hlen2 : 2 ≤ A'.length) :
    ∃ (x_eff y_eff : S) (t_L t_R : Fin A'.length → ChainTerm S),
      x_eff ∈ U ∪ (G.V ∩ bd S) ∧
      y_eff ∈ U ∪ (G.V ∩ bd S) ∧
      divisionCount (bd S) (Δ \ {{v}}) x y ≤ divisionCount (bd S) (Δ \ {{v}}) x_eff y_eff ∧
      (∀ i : Fin A'.length, (t_L i).IsValid G ∧ (t_R i).IsValid G) ∧
      (∀ i : Fin A'.length,
        ((t_L i).IsVertex ↔ (A'[i]).IsVertex) ∧ ((t_R i).IsVertex ↔ (A'[i]).IsVertex)) ∧
      (t_L ⟨0, by omega⟩).MatchesEnd x_eff ∧ (t_L ⟨0, by omega⟩).IsPeripheral G ∧
      (t_R ⟨A'.length - 1, by omega⟩).MatchesEnd y_eff ∧
      (t_R ⟨A'.length - 1, by omega⟩).IsPeripheral G ∧
      (∀ (i : ℕ) (hi : i + 1 < A'.length),
        ChainTerm.AreIncident G (t_R ⟨i, Nat.lt_of_succ_lt hi⟩) (t_L ⟨i + 1, hi⟩)) ∧
      (∀ i : Fin A'.length, 0 < i.1 → (i.1 + 1 < A'.length ∨ t_L i ≠ t_R i) →
        ¬ (t_L i).IsPeripheral G) ∧
      (∀ i : Fin A'.length, i.1 + 1 < A'.length → (0 < i.1 ∨ t_L i ≠ t_R i) →
        ¬ (t_R i).IsPeripheral G) ∧
      (∀ i : Fin A'.length, t_L i ≠ t_R i →
        ¬ (A'[i]).IsVertex ∧ ChainTerm.AreIncident G (t_L i) (.inl v) ∧
          ChainTerm.AreIncident G (.inl v) (t_R i)) := by
  let G' := induceDrawing G (G.V \ {v})
  have hSub : G'.IsSubdrawing G := induceDrawing_isSubdrawing G sdiff_subset
  have hv_bd : v ∈ G.V ∩ bd S := hΔ_sub ⟨{v}, hv, rfl⟩
  have hVG_ne : (G.V ∩ bd S).Nonempty := ⟨v, hv_bd⟩
  have hxG : x ∈ U ∪ (G.V ∩ bd S) :=
    hx.imp (fun h => hU'_sub h) (fun h => ⟨hSub.1 h.1, h.2⟩)
  have hyG : y ∈ U ∪ (G.V ∩ bd S) :=
    hy.imp (fun h => hU'_sub h) (fun h => ⟨hSub.1 h.1, h.2⟩)
  choose t_L_raw hL_val hL_isV hL_inl hL_inr hL_0 hL_inc using
    exists_left_raw_term hS hProper v hU hU'_sub hVG_ne hx hChain
  choose t_R_raw hR_val hR_isV hR_inl hR_inr hR_last hR_inc using
    exists_right_raw_term hS hProper v hU hU'_sub hVG_ne hy hChain
  let i₀ : Fin A'.length := ⟨0, by omega⟩
  let il : Fin A'.length := ⟨A'.length - 1, by omega⟩
  have hil_add : il.1 + 1 = A'.length := Nat.sub_add_cancel (by omega)
  obtain ⟨x_eff, t_L₀', hx_effG, hdiv_x, hL₀_eq, hm_x, hper_x, hnot_per_R₀⟩ :=
    exists_left_endpoint_adjustment hS hProper hΔ hΔ_sub hv hU hRed hxG hyG hChain hlen2
      (hL_inl i₀) (hL_inr i₀) (hL_0 i₀ rfl) (hR_inl i₀) (hR_inr i₀)
  obtain ⟨y_eff, t_Rl', hy_effG, hdiv_y, hRl_eq, hm_y, hper_y, hnot_per_Ll⟩ :=
    exists_right_endpoint_adjustment hS hProper hΔ hΔ_sub hv hU hRed hx_effG hyG hChain hlen2
      (hL_inl il) (hL_inr il) (hR_inl il) (hR_inr il) (hR_last il hil_add)
  let t_L : Fin A'.length → ChainTerm S := fun i => if i = i₀ then t_L₀' else t_L_raw i
  let t_R : Fin A'.length → ChainTerm S := fun i => if i = il then t_Rl' else t_R_raw i
  have ht_L_cases : ∀ i, t_L i = t_L_raw i ∨ t_L i = t_R_raw i := by
    intro i
    dsimp [t_L]
    split_ifs with h
    · subst h; exact hL₀_eq
    · exact Or.inl rfl
  have ht_R_cases : ∀ i, t_R i = t_R_raw i ∨ t_R i = t_L_raw i := by
    intro i
    dsimp [t_R]
    split_ifs with h
    · subst h; exact hRl_eq
    · exact Or.inl rfl
  have ht_L_inl : ∀ i w, A'[i] = .inl w ↔ t_L i = .inl w := by
    intro i w
    rcases ht_L_cases i with h | h <;> rw [h]
    · exact hL_inl i w
    · exact hR_inl i w
  have ht_R_inl : ∀ i w, A'[i] = .inl w ↔ t_R i = .inl w := by
    intro i w
    rcases ht_R_cases i with h | h <;> rw [h]
    · exact hR_inl i w
    · exact hL_inl i w
  have ht_L_inr : ∀ i r', A'[i] = .inr r' → ∃ r ∈ G.R, t_L i = .inr r ∧ r ⊆ r' := by
    intro i r' hr'
    rcases ht_L_cases i with h | h <;> rw [h]
    · exact hL_inr i r' hr'
    · exact hR_inr i r' hr'
  have ht_R_inr : ∀ i r', A'[i] = .inr r' → ∃ r ∈ G.R, t_R i = .inr r ∧ r ⊆ r' := by
    intro i r' hr'
    rcases ht_R_cases i with h | h <;> rw [h]
    · exact hR_inr i r' hr'
    · exact hL_inr i r' hr'
  refine ⟨x_eff, y_eff, t_L, t_R, hx_effG, hy_effG, hdiv_x.trans hdiv_y, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro i
    constructor
    · rcases ht_L_cases i with h | h <;> rw [h]
      · exact hL_val i
      · exact hR_val i
    · rcases ht_R_cases i with h | h <;> rw [h]
      · exact hR_val i
      · exact hL_val i
  · intro i
    constructor
    · rcases ht_L_cases i with h | h <;> rw [h]
      · exact hL_isV i
      · exact hR_isV i
    · rcases ht_R_cases i with h | h <;> rw [h]
      · exact hR_isV i
      · exact hL_isV i
  · simp [t_L, i₀, hm_x]
  · simp [t_L, i₀, hper_x]
  · simp [t_R, il, hm_y]
  · simp [t_R, il, hper_y]
  · intro i hi
    have hne_il : (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin A'.length) ≠ il := by
      intro h
      have := congrArg Fin.val h
      dsimp [il] at this
      omega
    have hne_i₀ : (⟨i + 1, hi⟩ : Fin A'.length) ≠ i₀ := by
      intro h
      have := congrArg Fin.val h
      dsimp [i₀] at this
      omega
    have hR_eq : t_R ⟨i, Nat.lt_of_succ_lt hi⟩ = t_R_raw ⟨i, Nat.lt_of_succ_lt hi⟩ := by
      simp [t_R, hne_il]
    have hL_eq : t_L ⟨i + 1, hi⟩ = t_L_raw ⟨i + 1, hi⟩ := by
      simp [t_L, hne_i₀]
    rw [hR_eq, hL_eq]
    have hadj' := List.isChain_iff_getElem.mp hChain.isChain i hi
    rcases hAi : A'[i]'(Nat.lt_of_succ_lt hi) with w | r'
    · have hR_w : t_R_raw ⟨i, Nat.lt_of_succ_lt hi⟩ = .inl w :=
        (hR_inl ⟨i, Nat.lt_of_succ_lt hi⟩ w).mp hAi
      rw [hR_w]
      exact hL_inc ⟨i + 1, hi⟩ (Nat.zero_lt_succ i) w hAi
    · rcases hAi1 : A'[i + 1]'hi with w₁ | r₁'
      · have hL_w₁ : t_L_raw ⟨i + 1, hi⟩ = .inl w₁ :=
          (hL_inl ⟨i + 1, hi⟩ w₁).mp hAi1
        rw [hL_w₁]
        exact hR_inc ⟨i, Nat.lt_of_succ_lt hi⟩ hi w₁ hAi1
      · rw [hAi, hAi1] at hadj'
        exact False.elim hadj'
  · intro i h0 hcond
    have hne_i₀ : i ≠ i₀ := by
      intro h
      have := congrArg Fin.val h
      dsimp [i₀] at this
      omega
    have hL_eq : t_L i = t_L_raw i := by simp [t_L, hne_i₀]
    rcases hcond with h1 | hne
    · exact not_isPeripheral_of_sub_internal hS hProper v hVG_ne hVG'_ne hChain i h0 h1
        (ht_L_inl i) (ht_L_inr i)
    · by_cases h1 : i.1 + 1 < A'.length
      · exact not_isPeripheral_of_sub_internal hS hProper v hVG_ne hVG'_ne hChain i h0 h1
          (ht_L_inl i) (ht_L_inr i)
      · have hil_eq : i = il := Fin.ext (by dsimp [il]; omega)
        subst hil_eq
        rw [hL_eq] at hne ⊢
        have hR_il : t_R il = t_Rl' := by simp [t_R]
        rw [hR_il] at hne
        exact hnot_per_Ll hne
  · intro i h1 hcond
    have hne_il : i ≠ il := by
      intro h
      have := congrArg Fin.val h
      dsimp [il] at this
      omega
    have hR_eq : t_R i = t_R_raw i := by simp [t_R, hne_il]
    rcases hcond with h0 | hne
    · exact not_isPeripheral_of_sub_internal hS hProper v hVG_ne hVG'_ne hChain i h0 h1
        (ht_R_inl i) (ht_R_inr i)
    · by_cases h0 : 0 < i.1
      · exact not_isPeripheral_of_sub_internal hS hProper v hVG_ne hVG'_ne hChain i h0 h1
          (ht_R_inl i) (ht_R_inr i)
      · have hi₀_eq : i = i₀ := Fin.ext (by dsimp [i₀]; omega)
        subst hi₀_eq
        rw [hR_eq] at hne ⊢
        have hL_i₀ : t_L i₀ = t_L₀' := by simp [t_L]
        rw [hL_i₀] at hne
        exact hnot_per_R₀ hne
  · intro i hne
    exact incident_v_of_sub_ne hS hProper hv_bd.1 hChain i
      (ht_L_inl i) (ht_L_inr i) (ht_R_inl i) (ht_R_inr i) hne
theorem chainRedundancy_nonneg_of_length_ge_two [T1Space S] (hS : IsClosedDiscSpace S)
    {G : Drawing S} (hProper : G.IsProper)
    {Δ : Set (Set S)} (hΔ : IsDivision Δ) (hΔ_sub : divisionUnion Δ ⊆ G.V ∩ bd S)
    {v : S} (hv : {v} ∈ Δ)
    {U U' : Set S} (hU : IsDualPointSet (bd S) (G.V ∩ bd S) U) (hU'_sub : U' ⊆ U)
    (hVG'_ne : ((induceDrawing G (G.V \ {v})).V ∩ bd S).Nonempty)
    (hRed : ∀ a ∈ U ∪ (G.V ∩ bd S), ∀ b ∈ U ∪ (G.V ∩ bd S),
      ∀ A : List (ChainTerm S), IsXYChain G a b A → 0 ≤ chainRedundancy G Δ a b A)
    {x y : S} (hx : x ∈ U' ∪ ((induceDrawing G (G.V \ {v})).V ∩ bd S))
    (hy : y ∈ U' ∪ ((induceDrawing G (G.V \ {v})).V ∩ bd S))
    {A' : List (ChainTerm S)} (hChain : IsXYChain (induceDrawing G (G.V \ {v})) x y A')
    (hlen2 : 2 ≤ A'.length) :
    0 ≤ chainRedundancy (induceDrawing G (G.V \ {v})) (Δ \ {{v}}) x y A' := by
  classical
  have : T2Space S := t2Space_of_isClosedDiscSpace hS
  have hv_bd : v ∈ G.V ∩ bd S := hΔ_sub ⟨{v}, hv, rfl⟩
  obtain ⟨x_eff, y_eff, t_L, t_R, hx_effG, hy_effG, hdiv_xy, hval, hisV,
      hm_x, hper_x, hm_y, hper_y, hadj, hnot_per_L, hnot_per_R, hmis⟩ :=
    exists_chain_lift_data hS hProper hΔ hΔ_sub hv hU hU'_sub hVG'_ne hRed hx hy hChain hlen2
  by_cases h_all_eq : ∀ i : Fin A'.length, t_L i = t_R i
  · let L := List.ofFn t_L
    have hL_len : L.length = A'.length := List.length_ofFn
    have hChainL : IsXYChain G x_eff y_eff L := by
      refine isXYChain_of_getElem G x_eff y_eff L (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro ⟨i, hi⟩
        change ChainTerm.IsValid G (L[i]'hi)
        simp only [L, List.getElem_ofFn]
        exact (hval ⟨i, hL_len ▸ hi⟩).1
      · intro i hi
        simp only [L, List.getElem_ofFn]
        have hi' : i + 1 < A'.length := hL_len ▸ hi
        rw [h_all_eq ⟨i, Nat.lt_of_succ_lt hi'⟩]
        exact hadj i hi'
      · simp only [L, List.getElem_ofFn]; exact hm_x
      · simp only [L, List.getElem_ofFn, hL_len]
        rw [h_all_eq ⟨A'.length - 1, by omega⟩]
        exact hm_y
      · simp only [L, List.getElem_ofFn]; exact hper_x
      · simp only [L, List.getElem_ofFn, hL_len]
        rw [h_all_eq ⟨A'.length - 1, by omega⟩]
        exact hper_y
      · intro i hi h0 h1
        simp only [L, List.getElem_ofFn]
        exact hnot_per_L ⟨i, hL_len ▸ hi⟩ h0 (Or.inl (by dsimp; omega))
    have hlen_eq : chainLength L = chainLength A' := by
      refine chainLength_eq_of_isVertex_eq hL_len fun i hi => ?_
      simp only [L, List.getElem_ofFn]
      exact (hisV ⟨i, hL_len ▸ hi⟩).1
    have hredL := hRed x_eff hx_effG y_eff hy_effG L hChainL
    have hdiv_sub := divisionCount_le_of_subset (C := bd S) hΔ
      (sdiff_subset : Δ \ {{v}} ⊆ Δ) x_eff y_eff
    unfold chainRedundancy at hredL ⊢
    omega
  · have h_ex_ne : ∃ i : Fin A'.length, t_L i ≠ t_R i := by
      by_contra h
      exact h_all_eq fun i => not_not.mp fun hi => h ⟨i, hi⟩
    let S_mis : Finset (Fin A'.length) := Finset.univ.filter (fun i => t_L i ≠ t_R i)
    have hS_ne : S_mis.Nonempty := by
      obtain ⟨i, hi⟩ := h_ex_ne
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let j₁ : Fin A'.length := S_mis.min' hS_ne
    let j₂ : Fin A'.length := S_mis.max' hS_ne
    have hj₁_lt : j₁.1 < A'.length := j₁.2
    have hj₂_lt : j₂.1 < A'.length := j₂.2
    have hj₁_ne : t_L j₁ ≠ t_R j₁ := (Finset.mem_filter.mp (Finset.min'_mem S_mis hS_ne)).2
    have hj₂_ne : t_L j₂ ≠ t_R j₂ := (Finset.mem_filter.mp (Finset.max'_mem S_mis hS_ne)).2
    have hj_le : j₁.1 ≤ j₂.1 := Finset.min'_le S_mis j₂ (Finset.max'_mem S_mis hS_ne)
    have hj₁_min : ∀ i : Fin A'.length, i.1 < j₁.1 → t_L i = t_R i := by
      intro i hi
      by_contra hne
      have hmem : i ∈ S_mis := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      have hle : j₁.1 ≤ i.1 := Finset.min'_le S_mis i hmem
      omega
    have hj₂_max : ∀ i : Fin A'.length, j₂.1 < i.1 → t_L i = t_R i := by
      intro i hi
      by_contra hne
      have hmem : i ∈ S_mis := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      have hle : i.1 ≤ j₂.1 := Finset.le_max' S_mis i hmem
      omega
    let L_list := List.ofFn t_L
    let R_list := List.ofFn t_R
    let P := L_list.take (j₁.1 + 1) ++ [.inl v]
    let Q := (.inl v) :: R_list.drop j₂.1
    have hL_take_len : (L_list.take (j₁.1 + 1)).length = j₁.1 + 1 := by
      simp [L_list]
    have hP_len : P.length = j₁.1 + 2 := by
      simp [P, hL_take_len]
    have hP_get_lt : ∀ (k : ℕ) (hk : k < j₁.1 + 1),
        P[k]'(by omega) = t_L ⟨k, by omega⟩ := by
      intro k hk
      have hk' : k < (L_list.take (j₁.1 + 1)).length := by omega
      rw [List.getElem_append_left hk', List.getElem_take, List.getElem_ofFn]
    have hP_get_last : P[j₁.1 + 1]'(by omega) = .inl v := by
      have hk' : (L_list.take (j₁.1 + 1)).length ≤ j₁.1 + 1 := by omega
      rw [List.getElem_append_right hk']
      simp [hL_take_len]
    have hR_drop_len : (R_list.drop j₂.1).length = A'.length - j₂.1 := by
      simp [R_list]
    have hQ_len : Q.length = A'.length - j₂.1 + 1 := by
      simp [Q, hR_drop_len]
    have hQ_get_zero : Q[0]'(by omega) = .inl v := rfl
    have hQ_get_succ : ∀ (k : ℕ) (hk0 : 0 < k) (hk : k < Q.length),
        Q[k]'hk = t_R ⟨j₂.1 + (k - 1), by omega⟩ := by
      intro k hk0 hk
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk0) with ⟨m, rfl⟩
      simp [Q, R_list]
    have hChainP : IsXYChain G x_eff v P := by
      refine isXYChain_of_getElem G x_eff v P (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro ⟨k, hk⟩
        by_cases hk_lt : k < j₁.1 + 1
        · change ChainTerm.IsValid G (P[k]'hk)
          rw [hP_get_lt k hk_lt]
          exact (hval ⟨k, by omega⟩).1
        · have hk_eq : k = j₁.1 + 1 := by omega
          subst hk_eq
          change ChainTerm.IsValid G (P[j₁.1 + 1]'hk)
          rw [hP_get_last]
          exact hv_bd.1
      · intro k hk
        by_cases hk_lt : k < j₁.1
        · rw [hP_get_lt k (by omega), hP_get_lt (k + 1) (by omega)]
          have heq := hj₁_min ⟨k, by omega⟩ hk_lt
          rw [heq]
          exact hadj k (by omega)
        · have hk_eq : k = j₁.1 := by omega
          subst hk_eq
          rw [hP_get_lt j₁.1 (by omega), hP_get_last]
          exact (hmis j₁ hj₁_ne).2.1
      · rw [hP_get_lt 0 (by omega)]; exact hm_x
      · have hlast_idx : P.length - 1 = j₁.1 + 1 := by omega
        simp only [hlast_idx, hP_get_last]
        rfl
      · rw [hP_get_lt 0 (by omega)]; exact hper_x
      · have hlast_idx : P.length - 1 = j₁.1 + 1 := by omega
        simp only [hlast_idx, hP_get_last]
        exact hv_bd
      · intro k hk hk0 hk1
        have hk_lt : k < j₁.1 + 1 := by omega
        rw [hP_get_lt k hk_lt]
        by_cases hk_eq : k = j₁.1
        · subst hk_eq
          exact hnot_per_L j₁ hk0 (Or.inr hj₁_ne)
        · exact hnot_per_L ⟨k, by omega⟩ hk0 (Or.inl (by dsimp; omega))
    have hChainQ : IsXYChain G v y_eff Q := by
      refine isXYChain_of_getElem G v y_eff Q (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro ⟨k, hk⟩
        by_cases hk0 : k = 0
        · subst hk0
          change ChainTerm.IsValid G (Q[0]'hk)
          rw [hQ_get_zero]
          exact hv_bd.1
        · change ChainTerm.IsValid G (Q[k]'hk)
          rw [hQ_get_succ k (Nat.pos_of_ne_zero hk0) hk]
          exact (hval ⟨j₂.1 + (k - 1), by omega⟩).2
      · intro k hk
        by_cases hk0 : k = 0
        · subst hk0
          rw [hQ_get_zero, hQ_get_succ 1 Nat.zero_lt_one hk]
          simpa using (hmis j₂ hj₂_ne).2.2
        · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
          rw [hQ_get_succ k hk_pos (Nat.lt_of_succ_lt hk),
            hQ_get_succ (k + 1) (Nat.zero_lt_succ k) hk]
          have hidx_next : j₂.1 + (k + 1 - 1) = j₂.1 + (k - 1) + 1 := by omega
          have hgt : j₂.1 < j₂.1 + (k - 1) + 1 := by omega
          have heq := hj₂_max ⟨j₂.1 + (k - 1) + 1, by omega⟩ hgt
          have hfin_eq : (⟨j₂.1 + (k + 1 - 1), by omega⟩ : Fin A'.length) =
              ⟨j₂.1 + (k - 1) + 1, by omega⟩ := Fin.ext hidx_next
          rw [hfin_eq, ← heq]
          exact hadj (j₂.1 + (k - 1)) (by omega)
      · rw [hQ_get_zero]; rfl
      · rw [hQ_get_succ (Q.length - 1) (by omega) (by omega)]
        have hfin_eq : (⟨j₂.1 + (Q.length - 1 - 1), by omega⟩ : Fin A'.length) =
            ⟨A'.length - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin_eq]
        exact hm_y
      · rw [hQ_get_zero]; exact hv_bd
      · rw [hQ_get_succ (Q.length - 1) (by omega) (by omega)]
        have hfin_eq : (⟨j₂.1 + (Q.length - 1 - 1), by omega⟩ : Fin A'.length) =
            ⟨A'.length - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin_eq]
        exact hper_y
      · intro k hk hk0 hk1
        rw [hQ_get_succ k hk0 hk]
        by_cases hk1_eq : k = 1
        · subst hk1_eq
          have hfin_eq : (⟨j₂.1 + (1 - 1), by omega⟩ : Fin A'.length) = j₂ :=
            Fin.ext (by dsimp)
          rw [hfin_eq]
          exact hnot_per_R j₂ (by omega) (Or.inr hj₂_ne)
        · exact hnot_per_R ⟨j₂.1 + (k - 1), by omega⟩ (by dsimp; omega) (Or.inl (by dsimp; omega))
    have hP_chainLen : chainLength P = chainLength (A'.take (j₁.1 + 1)) + 1 := by
      have h1 : chainLength P = chainLength (L_list.take (j₁.1 + 1)) + 1 := by
        rw [chainLength_append]
        rfl
      have h2 : chainLength (L_list.take (j₁.1 + 1)) = chainLength (A'.take (j₁.1 + 1)) := by
        have hlen_eq : (L_list.take (j₁.1 + 1)).length = (A'.take (j₁.1 + 1)).length := by
          simp [L_list]
        refine chainLength_eq_of_isVertex_eq hlen_eq fun k hk => ?_
        rw [List.getElem_take, List.getElem_take, List.getElem_ofFn]
        exact (hisV ⟨k, by omega⟩).1
      omega
    have hQ_chainLen : chainLength Q = 1 + chainLength (A'.drop j₂.1) := by
      have h1 : chainLength Q = 1 + chainLength (R_list.drop j₂.1) := by
        rw [chainLength_cons]
        rfl
      have h2 : chainLength (R_list.drop j₂.1) = chainLength (A'.drop j₂.1) := by
        have hlen_eq : (R_list.drop j₂.1).length = (A'.drop j₂.1).length := by
          simp [R_list]
        refine chainLength_eq_of_isVertex_eq hlen_eq fun k hk => ?_
        rw [List.getElem_drop, List.getElem_drop, List.getElem_ofFn]
        exact (hisV ⟨j₂.1 + k, by omega⟩).2
      omega
    have hsum_le : chainLength P + chainLength Q ≤ chainLength A' + 2 := by
      have htake_drop := chainLength_take_add_drop_le A' j₁.2 hj_le (hmis j₁ hj₁_ne).1
      omega
    have hredP := hRed x_eff hx_effG v (Or.inr hv_bd) P hChainP
    have hredQ := hRed v (Or.inr hv_bd) y_eff hy_effG Q hChainQ
    have hU_sub_bd : U ⊆ bd S \ G.U := by
      have h1 := isDualPointSet_subset_diff hU
      intro u hu
      exact ⟨(h1 hu).1, fun huU => (h1 hu).2 ⟨hProper ⟨(h1 hu).1, huU⟩, (h1 hu).1⟩⟩
    have hx_eff_bd : x_eff ∈ bd S := hx_effG.elim (fun h => (hU_sub_bd h).1) (fun h => h.2)
    have hy_eff_bd : y_eff ∈ bd S := hy_effG.elim (fun h => (hU_sub_bd h).1) (fun h => h.2)
    have hΔ'_div : IsDivision (Δ \ {{v}}) :=
      ⟨hΔ.1.subset sdiff_subset, fun δ hδ => hΔ.2.1 δ hδ.1, hΔ.2.2.subset sdiff_subset⟩
    have hΔ'_sub_bd : divisionUnion (Δ \ {{v}}) ⊆ bd S :=
      (sUnion_mono sdiff_subset).trans (hΔ_sub.trans inter_subset_right)
    have hv_not_Δ' : v ∉ divisionUnion (Δ \ {{v}}) := by
      rintro ⟨δ, ⟨hδ, hne⟩, hvδ⟩
      exact (hΔ.2.2 hδ hv hne).ne_of_mem hvδ rfl rfl
    have htri := divisionCount_le_add_of_not_mem hS.isOArc_bd hΔ'_div hΔ'_sub_bd
      hx_eff_bd hv_bd.2 hy_eff_bd hv_not_Δ'
    have hsdiff_L := divisionCount_sdiff_singleton_right (bd S) hΔ hv x_eff
    have hsdiff_R := divisionCount_sdiff_singleton_left (bd S) hΔ hv y_eff
    unfold chainRedundancy at hredP hredQ ⊢
    omega
theorem chainRedundancy_nonneg_of_delete_singleton [T1Space S] (hS : IsClosedDiscSpace S)
    {G : Drawing S} (hProper : G.IsProper)
    {Δ : Set (Set S)} (hΔ : IsDivision Δ) (hΔ_sub : divisionUnion Δ ⊆ G.V ∩ bd S)
    {v : S} (hv : {v} ∈ Δ)
    {U U' : Set S} (hU : IsDualPointSet (bd S) (G.V ∩ bd S) U) (hU'_sub : U' ⊆ U)
    (hU'_dual : IsDualPointSet (bd S) ((induceDrawing G (G.V \ {v})).V ∩ bd S) U')
    (hRed : ∀ a ∈ U ∪ (G.V ∩ bd S), ∀ b ∈ U ∪ (G.V ∩ bd S),
      ∀ A : List (ChainTerm S), IsXYChain G a b A → 0 ≤ chainRedundancy G Δ a b A)
    {x y : S} (hx : x ∈ U' ∪ ((induceDrawing G (G.V \ {v})).V ∩ bd S))
    (hy : y ∈ U' ∪ ((induceDrawing G (G.V \ {v})).V ∩ bd S))
    {A' : List (ChainTerm S)} (hChain : IsXYChain (induceDrawing G (G.V \ {v})) x y A') :
    0 ≤ chainRedundancy (induceDrawing G (G.V \ {v})) (Δ \ {{v}}) x y A' := by
  have hVG'_ne : ((induceDrawing G (G.V \ {v})).V ∩ bd S).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hU'_emp : U' = ∅ := hU'_dual.1 hemp
    rw [hU'_emp, hemp, union_empty] at hx
    exact hx
  have hpos : 0 < A'.length := List.length_pos_of_ne_nil hChain.ne_nil
  by_cases hlen1 : A'.length = 1
  · exact chainRedundancy_nonneg_of_length_one hS hProper hΔ hΔ_sub hv hU hU'_sub hRed
      hx hy hChain hlen1
  · exact chainRedundancy_nonneg_of_length_ge_two hS hProper hΔ hΔ_sub hv hU hU'_sub hVG'_ne hRed
      hx hy hChain (by omega)
theorem exists_reduction_of_singleton_mem [T1Space S] (hS : IsClosedDiscSpace S)
    {G : Drawing S} (hProper : G.IsProper)
    {Δ : Set (Set S)} (hΔ : IsDivision Δ) (hΔ_eq : divisionUnion Δ = G.V ∩ bd S)
    {v : S} (hv : {v} ∈ Δ)
    {U : Set S} (hU : IsDualPointSet (bd S) (G.V ∩ bd S) U)
    (hRed : ∀ a ∈ U ∪ (G.V ∩ bd S), ∀ b ∈ U ∪ (G.V ∩ bd S),
      ∀ A : List (ChainTerm S), IsXYChain G a b A → 0 ≤ chainRedundancy G Δ a b A) :
    let G' := induceDrawing G (G.V \ {v})
    let Δ' := Δ \ {{v}}
    G'.IsProper ∧ G'.IsSubdrawing G ∧
    G'.V.ncard + G'.R.ncard < G.V.ncard + G.R.ncard ∧
    IsDivision Δ' ∧ divisionUnion Δ' = G'.V ∩ bd S ∧
    (∃ U' ⊆ U, IsDualPointSet (bd S) (G'.V ∩ bd S) U' ∧
      ∀ x ∈ U' ∪ (G'.V ∩ bd S), ∀ y ∈ U' ∪ (G'.V ∩ bd S),
        ∀ A' : List (ChainTerm S), IsXYChain G' x y A' → 0 ≤ chainRedundancy G' Δ' x y A') ∧
    (IsFeasible G'.toGraph Δ' → IsFeasible G.toGraph Δ) := by
  have : T2Space S := t2Space_of_isClosedDiscSpace hS
  let G' := induceDrawing G (G.V \ {v})
  let Δ' := Δ \ {{v}}
  change G'.IsProper ∧ G'.IsSubdrawing G ∧
    G'.V.ncard + G'.R.ncard < G.V.ncard + G.R.ncard ∧
    IsDivision Δ' ∧ divisionUnion Δ' = G'.V ∩ bd S ∧
    (∃ U' ⊆ U, IsDualPointSet (bd S) (G'.V ∩ bd S) U' ∧
      ∀ x ∈ U' ∪ (G'.V ∩ bd S), ∀ y ∈ U' ∪ (G'.V ∩ bd S),
        ∀ A' : List (ChainTerm S), IsXYChain G' x y A' → 0 ≤ chainRedundancy G' Δ' x y A') ∧
    (IsFeasible G'.toGraph Δ' → IsFeasible G.toGraph Δ)
  have hProper' : G'.IsProper := induceDrawing_isProper G hProper sdiff_subset
  have hSub' : G'.IsSubdrawing G := induceDrawing_isSubdrawing G sdiff_subset
  have hG'_V : G'.V = G.V \ {v} := induceDrawing_V G sdiff_subset
  have hΔ_sub : divisionUnion Δ ⊆ G.V ∩ bd S := hΔ_eq.subset
  have hv_bd : v ∈ G.V ∩ bd S := hΔ_sub ⟨{v}, hv, rfl⟩
  have hV_lt : G'.V.ncard < G.V.ncard := by
    rw [hG'_V]
    exact ncard_lt_ncard ⟨sdiff_subset, fun h => (h hv_bd.1).2 rfl⟩ G.finite_V
  have hR_le : G'.R.ncard ≤ G.R.ncard :=
    disc_region_ncard_le_of_isSubdrawing hS hProper hSub'
  have hΔ'_div : IsDivision Δ' :=
    ⟨hΔ.1.subset sdiff_subset, fun δ hδ => hΔ.2.1 δ hδ.1, hΔ.2.2.subset sdiff_subset⟩
  have hΔ'_eq : divisionUnion Δ' = G'.V ∩ bd S := by
    rw [hG'_V]
    ext x
    simp only [divisionUnion, mem_sUnion, mem_inter_iff, mem_sdiff, mem_singleton_iff]
    constructor
    · rintro ⟨δ, ⟨hδ, hne⟩, hxδ⟩
      have hx_bd : x ∈ G.V ∩ bd S := hΔ_sub ⟨δ, hδ, hxδ⟩
      refine ⟨⟨hx_bd.1, ?_⟩, hx_bd.2⟩
      rintro rfl
      exact (hΔ.2.2 hδ hv hne).ne_of_mem hxδ rfl rfl
    · rintro ⟨⟨hxV, hxv⟩, hx_bd⟩
      have hx_union : x ∈ divisionUnion Δ := hΔ_eq.symm ▸ ⟨hxV, hx_bd⟩
      obtain ⟨δ, hδ, hxδ⟩ := hx_union
      refine ⟨δ, ⟨hδ, ?_⟩, hxδ⟩
      rintro rfl
      exact hxv hxδ
  have hV'_bd_sub : G'.V ∩ bd S ⊆ G.V ∩ bd S := inter_subset_inter_left _ hSub'.1
  obtain ⟨U', hU'_sub, hU'_dual, _⟩ := exists_dualPointSet_subset_of_subset
    hS.isOArc_bd inter_subset_right (G.finite_V.inter_of_left _) hU hV'_bd_sub
  refine ⟨hProper', hSub', by omega, hΔ'_div, hΔ'_eq,
    ⟨U', hU'_sub, hU'_dual, fun x hx y hy A' hChain =>
      chainRedundancy_nonneg_of_delete_singleton hS hProper hΔ hΔ_sub hv hU hU'_sub hU'_dual hRed
        hx hy hChain⟩, ?_⟩
  intro hFeas'
  have htoGraph : G'.toGraph = G.toGraph.deleteVerts {v} :=
    induceDrawing_toGraph_deleteVerts G {v}
  rw [htoGraph] at hFeas'
  exact (theorem_3_3_i G.toGraph Δ v hΔ (hΔ_sub.trans inter_subset_left) hv).mpr hFeas'
end GraphMinor.GM06
end
section
namespace GraphMinor.GM06
open Set Function Topology Graph GraphMinor.Surface GraphMinor.GM11

private theorem isConnected_biUnion_fin {S : Type} [TopologicalSpace S]
    (m : ℕ) (hm : 0 < m) (K : Fin m → Set S)
    (hconn : ∀ i : Fin m, IsConnected (K i))
    (hinter : ∀ i : Fin m, ∀ h : i.1 + 1 < m, (K i ∩ K ⟨i.1 + 1, h⟩).Nonempty) :
    IsConnected (⋃ i : Fin m, K i) := by
  induction m with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h_eq : (⋃ i : Fin 1, K i) = K ⟨0, zero_lt_one⟩ := by
        ext z
        simp only [mem_iUnion]
        constructor
        · rintro ⟨i, hi⟩
          have : i = ⟨0, zero_lt_one⟩ := Fin.ext (by omega)
          rwa [← this]
        · intro hz
          exact ⟨⟨0, zero_lt_one⟩, hz⟩
      rw [h_eq]
      exact hconn ⟨0, zero_lt_one⟩
    · let K' : Fin n → Set S := fun j => K ⟨j.1, Nat.lt_succ_of_lt j.2⟩
      have hconn' : ∀ j : Fin n, IsConnected (K' j) := fun j => hconn _
      have hinter' : ∀ j : Fin n, ∀ h : j.1 + 1 < n, (K' j ∩ K' ⟨j.1 + 1, h⟩).Nonempty := by
        intro j h
        exact hinter ⟨j.1, Nat.lt_succ_of_lt j.2⟩ (Nat.lt_succ_of_lt h)
      have ih_res := ih hn K' hconn' hinter'
      have hunion : (⋃ i : Fin (n + 1), K i) = (⋃ j : Fin n, K' j) ∪ K ⟨n, Nat.lt_succ_self n⟩ := by
        ext z
        simp only [mem_iUnion, mem_union, K']
        constructor
        · rintro ⟨i, hi⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.2) with hlt | heq
          · exact Or.inl ⟨⟨i.1, hlt⟩, hi⟩
          · right
            have : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext heq
            rwa [← this]
        · rintro (⟨j, hj⟩ | hn_mem)
          · exact ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, hj⟩
          · exact ⟨⟨n, Nat.lt_succ_self n⟩, hn_mem⟩
      rw [hunion]
      refine IsConnected.union ?_ ih_res (hconn ⟨n, Nat.lt_succ_self n⟩)
      let j_last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
      have h_step : j_last.1 + 1 < n + 1 := by
        dsimp [j_last]; omega
      have h_non := hinter ⟨j_last.1, Nat.lt_succ_of_lt j_last.2⟩ h_step
      rcases h_non with ⟨z, hz1, hz2⟩
      refine ⟨z, mem_iUnion.mpr ⟨j_last, hz1⟩, ?_⟩
      have h_idx : (⟨j_last.1 + 1, h_step⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := by
        ext; dsimp [j_last]; omega
      rwa [← h_idx]
private theorem not_mem_U_of_mem_region {S : Type} [TopologicalSpace S]
    (G : Drawing S) {r : Set S} (hr : r ∈ G.R) {z : S} (hz : z ∈ r) : z ∉ G.U := by
  rcases hr with ⟨z₀, _, rfl⟩
  exact (connectedComponentIn_subset (univ \ G.U) z₀ hz).2
theorem exists_separatingSet_of_isXYChain
    {S : Type} [TopologicalSpace S] {G : Drawing S} {x y : S} {A : List (ChainTerm S)}
    (hDisc : IsClosedDiscSpace S) (hProper : G.IsProper)
    (hChain : IsXYChain G x y A) :
    ∃ F : Set S, IsCompact F ∧ IsConnected F ∧ x ∈ F ∧ y ∈ F ∧
      F ∩ G.U ⊆ {v ∈ G.V | Sum.inl v ∈ A} := by
  have hm : 0 < A.length := List.length_pos_of_ne_nil hChain.ne_nil
  let leftPt : Fin A.length → S := fun i =>
    match A[i.1]'i.2 with
    | .inl v => v
    | .inr _ =>
      if hi0 : i.1 = 0 then x
      else
        match A[i.1 - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2) with
        | .inl v => v
        | .inr _ => x
  let rightPt : Fin A.length → S := fun i =>
    match A[i.1]'i.2 with
    | .inl v => v
    | .inr _ =>
      if hi1 : i.1 + 1 = A.length then y
      else
        match A[i.1 + 1]'(Nat.lt_of_le_of_ne (Nat.succ_le_of_lt i.2) hi1) with
        | .inl v => v
        | .inr _ => y
  have h_chain_rel : ∀ (j : ℕ) (hj : j + 1 < A.length),
      ChainTerm.AreIncident G A[j] A[j + 1] :=
    fun j hj => List.isChain_iff_getElem.mp hChain.isChain j hj
  have h_left_closure : ∀ (i : Fin A.length) (r : Set S),
      A[i.1]'i.2 = .inr r → leftPt i ∈ closure r ∧
        (leftPt i ∈ G.U → leftPt i ∈ G.V ∧ Sum.inl (leftPt i) ∈ A) := by
    intro i r hir
    have hrR : r ∈ G.R := by
      have hv := hChain.valid (A[i.1]'i.2) (List.getElem_mem i.2)
      simpa [hir, ChainTerm.IsValid] using hv
    by_cases hi0 : i.1 = 0
    · have hhead : A.head hChain.ne_nil = A[i.1]'i.2 := by
        rw [List.head_eq_getElem_zero]
        congr 1; omega
      have hmatch := hChain.head_matches
      rw [hhead, hir] at hmatch
      change x ∈ r at hmatch
      have hleft : leftPt i = x := by
        dsimp [leftPt]
        rw [hir]
        simp [hi0]
      rw [hleft]
      refine ⟨subset_closure hmatch, fun hxU => ?_⟩
      exfalso
      exact not_mem_U_of_mem_region G hrR hmatch hxU
    · have hprev_lt : i.1 - 1 < A.length := Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2
      have hstep : (i.1 - 1) + 1 < A.length := by omega
      have hinc := h_chain_rel (i.1 - 1) hstep
      have h_idx_eq : A[(i.1 - 1) + 1]'hstep = A[i.1]'i.2 := by congr 1; omega
      rw [h_idx_eq, hir] at hinc
      rcases h_prev : A[i.1 - 1]'hprev_lt with v | r'
      · rw [h_prev] at hinc
        rcases hinc with ⟨hvV, _, hv_cl⟩
        have hleft : leftPt i = v := by simp [leftPt, hir, hi0, h_prev]
        rw [hleft]
        refine ⟨hv_cl, fun _ => ⟨hvV, ?_⟩⟩
        rw [← h_prev]
        exact List.getElem_mem hprev_lt
      · rw [h_prev] at hinc
        exact False.elim hinc
  have h_right_closure : ∀ (i : Fin A.length) (r : Set S),
      A[i.1]'i.2 = .inr r → rightPt i ∈ closure r ∧
        (rightPt i ∈ G.U → rightPt i ∈ G.V ∧ Sum.inl (rightPt i) ∈ A) := by
    intro i r hir
    have hrR : r ∈ G.R := by
      have hv := hChain.valid (A[i.1]'i.2) (List.getElem_mem i.2)
      simpa [hir, ChainTerm.IsValid] using hv
    by_cases hi1 : i.1 + 1 = A.length
    · have hlast : A.getLast hChain.ne_nil = A[i.1]'i.2 := by
        rw [List.getLast_eq_getElem]
        congr 1; omega
      have hmatch := hChain.last_matches
      rw [hlast, hir] at hmatch
      change y ∈ r at hmatch
      have hright : rightPt i = y := by simp [rightPt, hir, hi1]
      rw [hright]
      refine ⟨subset_closure hmatch, fun hyU => ?_⟩
      exfalso
      exact not_mem_U_of_mem_region G hrR hmatch hyU
    · have hnext_lt : i.1 + 1 < A.length := Nat.lt_of_le_of_ne (Nat.succ_le_of_lt i.2) hi1
      have hinc := h_chain_rel i.1 hnext_lt
      rw [hir] at hinc
      rcases h_next : A[i.1 + 1]'hnext_lt with v | r'
      · rw [h_next] at hinc
        rcases hinc with ⟨hvV, _, hv_cl⟩
        have hright : rightPt i = v := by simp [rightPt, hir, hi1, h_next]
        rw [hright]
        refine ⟨hv_cl, fun _ => ⟨hvV, ?_⟩⟩
        rw [← h_next]
        exact List.getElem_mem hnext_lt
      · rw [h_next] at hinc
        exact False.elim hinc
  have hK_exists : ∀ i : Fin A.length,
      ∃ K : Set S, IsCompact K ∧ IsConnected K ∧ leftPt i ∈ K ∧ rightPt i ∈ K ∧
        K ∩ G.U ⊆ {v ∈ G.V | Sum.inl v ∈ A} := by
    intro i
    rcases hir : A[i.1]'i.2 with v | r
    · refine ⟨{v}, isCompact_singleton, isConnected_singleton, ?_, ?_, ?_⟩
      · simp [leftPt, hir]
      · simp [rightPt, hir]
      · intro z hz
        have hzv : z = v := mem_singleton_iff.mp hz.1
        subst hzv
        have hvV : z ∈ G.V := by
          have hv := hChain.valid (A[i.1]'i.2) (List.getElem_mem i.2)
          simpa [hir, ChainTerm.IsValid] using hv
        refine ⟨hvV, ?_⟩
        have hmem : A[i.1]'i.2 ∈ A := List.getElem_mem i.2
        rwa [hir] at hmem
    · have hrR : r ∈ G.R := by
        have hv := hChain.valid (A[i.1]'i.2) (List.getElem_mem i.2)
        simpa [hir, ChainTerm.IsValid] using hv
      obtain ⟨hl_cl, hl_U⟩ := h_left_closure i r hir
      obtain ⟨hr_cl, hr_U⟩ := h_right_closure i r hir
      obtain ⟨γ, hγ0, hγ1, hγ_int⟩ :=
        exists_region_curve G hDisc hProper r hrR (leftPt i) hl_cl (rightPt i) hr_cl
      refine ⟨range γ, isCompact_range γ.continuous, isConnected_range γ.continuous,
        ⟨0, hγ0⟩, ⟨1, hγ1⟩, ?_⟩
      rintro z ⟨⟨t, rfl⟩, htU⟩
      by_cases ht0 : (t : ℝ) = 0
      · have hteq : t = 0 := Subtype.ext ht0
        rw [hteq, hγ0] at htU ⊢
        exact hl_U htU
      · by_cases ht1 : (t : ℝ) = 1
        · have hteq : t = 1 := Subtype.ext ht1
          rw [hteq, hγ1] at htU ⊢
          exact hr_U htU
        · have h_ioo : (t : ℝ) ∈ Ioo (0 : ℝ) 1 :=
            ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩
          have h_in_r : γ t ∈ r := hγ_int t h_ioo
          exfalso
          exact not_mem_U_of_mem_region G hrR h_in_r htU
  choose K hK_comp hK_conn hK_left hK_right hK_sub using hK_exists
  refine ⟨⋃ i : Fin A.length, K i, isCompact_iUnion hK_comp, ?_, ?_, ?_, ?_⟩
  · refine isConnected_biUnion_fin A.length hm K hK_conn ?_
    intro i hi
    have hinc := h_chain_rel i.1 hi
    rcases hir : A[i.1]'i.2 with v | r
    · rw [hir] at hinc
      rcases hir1 : A[i.1 + 1]'hi with v' | r'
      · rw [hir1] at hinc; exact False.elim hinc
      · refine ⟨v, ?_, ?_⟩
        · have hright : rightPt i = v := by simp [rightPt, hir]
          rw [← hright]; exact hK_right i
        · have hleft : leftPt ⟨i.1 + 1, hi⟩ = v := by
            simp [leftPt, hir1, hir]
          rw [← hleft]; exact hK_left ⟨i.1 + 1, hi⟩
    · rw [hir] at hinc
      rcases hir1 : A[i.1 + 1]'hi with v' | r'
      · refine ⟨v', ?_, ?_⟩
        · have hne_last : i.1 + 1 ≠ A.length := ne_of_lt hi
          have hright : rightPt i = v' := by simp [rightPt, hir, hne_last, hir1]
          rw [← hright]; exact hK_right i
        · have hleft : leftPt ⟨i.1 + 1, hi⟩ = v' := by simp [leftPt, hir1]
          rw [← hleft]; exact hK_left ⟨i.1 + 1, hi⟩
      · rw [hir1] at hinc; exact False.elim hinc
  · refine mem_iUnion.mpr ⟨⟨0, hm⟩, ?_⟩
    have hhead : A.head hChain.ne_nil = A[0]'hm := List.head_eq_getElem_zero _
    have hmatch := hChain.head_matches
    rw [hhead] at hmatch
    rcases hir0 : A[0]'hm with v | r
    · rw [hir0] at hmatch
      change v = x at hmatch
      have hleft : leftPt ⟨0, hm⟩ = x := by simp [leftPt, hir0, hmatch]
      rw [← hleft]; exact hK_left ⟨0, hm⟩
    · have hleft : leftPt ⟨0, hm⟩ = x := by simp [leftPt, hir0]
      rw [← hleft]; exact hK_left ⟨0, hm⟩
  · let i_last : Fin A.length := ⟨A.length - 1, Nat.sub_lt hm zero_lt_one⟩
    refine mem_iUnion.mpr ⟨i_last, ?_⟩
    have hlast : A.getLast hChain.ne_nil = A[i_last.1]'i_last.2 := by
      rw [List.getLast_eq_getElem]
    have hmatch := hChain.last_matches
    rw [hlast] at hmatch
    rcases hir_last : A[i_last.1]'i_last.2 with v | r
    · rw [hir_last] at hmatch
      change v = y at hmatch
      have hright : rightPt i_last = y := by simp [rightPt, hir_last, hmatch]
      rw [← hright]; exact hK_right i_last
    · have hi1 : i_last.1 + 1 = A.length := by dsimp [i_last]; omega
      have hright : rightPt i_last = y := by simp [rightPt, hir_last, hi1]
      rw [← hright]; exact hK_right i_last
  · rintro z ⟨hz_u, hzU⟩
    rcases mem_iUnion.mp hz_u with ⟨i, hzi⟩
    exact hK_sub i ⟨hzi, hzU⟩
theorem isCrossFree_of_isFeasible
    {S : Type} [TopologicalSpace S] {G : Drawing S} {Δ : Set (Set S)}
    (hDisc : IsClosedDiscSpace S) (hFeas : IsFeasible G.toGraph Δ) :
    IsCrossFree (bd S) Δ := by
  rcases hFeas with ⟨H, _, _, hHG, _, H_comp, hInj, hComp, _⟩
  rintro ⟨δ₁, hδ₁, δ₂, hδ₂, hne, a, ha, c, hc, b, hb, d, hd, hcross⟩
  let C₁ := H_comp δ₁
  let C₂ := H_comp δ₂
  have hC_ne : C₁ ≠ C₂ := fun heq => hne (hInj hδ₁ hδ₂ heq)
  have hC₁ : IsGraphComponent C₁ H := (hComp δ₁ hδ₁).1
  have hC₂ : IsGraphComponent C₂ H := (hComp δ₂ hδ₂).1
  have haC₁ : a ∈ V(C₁) := (hComp δ₁ hδ₁).2 ha
  have hcC₁ : c ∈ V(C₁) := (hComp δ₁ hδ₁).2 hc
  have hbC₂ : b ∈ V(C₂) := (hComp δ₂ hδ₂).2 hb
  have hdC₂ : d ∈ V(C₂) := (hComp δ₂ hδ₂).2 hd
  obtain ⟨W₁⟩ := hC₁.2.1.2 a haC₁ c hcC₁
  obtain ⟨W₂⟩ := hC₂.2.1.2 b hbC₂ d hdC₂
  obtain ⟨K₁, hK₁_comp, hK₁_conn, haK₁, hcK₁, hK₁_sub, _, _⟩ :=
    exists_compact_connected_of_walk G (hC₁.1.trans hHG) W₁
  obtain ⟨K₂, hK₂_comp, hK₂_conn, hbK₂, hdK₂, hK₂_sub, _, _⟩ :=
    exists_compact_connected_of_walk G (hC₂.1.trans hHG) W₂
  have hmeet := discCrossing_of_isClosedDiscSpace hDisc
    hK₁_comp hK₂_comp hK₁_conn hK₂_conn haK₁ hcK₁ hbK₂ hdK₂ hcross
  rcases hmeet with ⟨z, hz1, hz2⟩
  have hV_disj : Disjoint V(C₁) V(C₂) :=
    hC₁.disjoint_vertexSet_of_ne hC₂ hC_ne
  have hE_disj : Disjoint E(C₁) E(C₂) :=
    hC₁.disjoint_edgeSet_of_ne hC₂ hC_ne
  have hz1_in : z ∈ V(C₁) ∪ ⋃ e ∈ E(C₁), e := hK₁_sub hz1
  have hz2_in : z ∈ V(C₂) ∪ ⋃ e ∈ E(C₂), e := hK₂_sub hz2
  rcases hz1_in with hzV1 | hzE1 <;> rcases hz2_in with hzV2 | hzE2
  · exact disjoint_left.mp hV_disj hzV1 hzV2
  · simp only [mem_iUnion, exists_prop] at hzE2
    rcases hzE2 with ⟨e₂, he₂C, hze₂⟩
    have he₂G : e₂ ∈ G.E := (hC₂.1.trans hHG).edgeSet_mono he₂C
    have hzV : z ∈ G.V := (hC₁.1.trans hHG).vertexSet_mono hzV1
    exact (he₂G.2.1 hze₂).2 hzV
  · simp only [mem_iUnion, exists_prop] at hzE1
    rcases hzE1 with ⟨e₁, he₁C, hze₁⟩
    have he₁G : e₁ ∈ G.E := (hC₁.1.trans hHG).edgeSet_mono he₁C
    have hzV : z ∈ G.V := (hC₂.1.trans hHG).vertexSet_mono hzV2
    exact (he₁G.2.1 hze₁).2 hzV
  · simp only [mem_iUnion, exists_prop] at hzE1 hzE2
    rcases hzE1 with ⟨e₁, he₁C, hze₁⟩
    rcases hzE2 with ⟨e₂, he₂C, hze₂⟩
    have he₁G : e₁ ∈ G.E := (hC₁.1.trans hHG).edgeSet_mono he₁C
    have he₂G : e₂ ∈ G.E := (hC₂.1.trans hHG).edgeSet_mono he₂C
    have he_ne : e₁ ≠ e₂ := by
      intro heq
      subst heq
      exact disjoint_left.mp hE_disj he₁C he₂C
    exact disjoint_left.mp (disjoint_edges_of_ne G he₁G he₂G he_ne) hze₁ hze₂
theorem ncard_inl_mem_le_chainLength {S : Type} (A : List (ChainTerm S)) :
    {v : S | Sum.inl v ∈ A}.ncard ≤ chainLength A := by
  induction A with
  | nil => simp [chainLength]
  | cons hd tl ih =>
    rcases hd with v | r
    · have h_eq : {w : S | Sum.inl w ∈ (Sum.inl v : ChainTerm S) :: tl} =
          insert v {w : S | Sum.inl w ∈ tl} := by
        ext w; simp
      have h_len : chainLength ((Sum.inl v : ChainTerm S) :: tl) = chainLength tl + 1 := rfl
      rw [h_eq, h_len]
      exact (ncard_insert_le v _).trans (Nat.add_le_add_right ih 1)
    · have h_eq : {w : S | Sum.inl w ∈ (Sum.inr r : ChainTerm S) :: tl} =
          {w : S | Sum.inl w ∈ tl} := by
        ext w; simp
      have h_len : chainLength ((Sum.inr r : ChainTerm S) :: tl) = chainLength tl := rfl
      rw [h_eq, h_len]
      exact ih
theorem finite_inl_mem {S : Type} (A : List (ChainTerm S)) :
    {v : S | Sum.inl v ∈ A}.Finite := by
  induction A with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with v | r
    · have h_eq : {w : S | Sum.inl w ∈ (Sum.inl v : ChainTerm S) :: tl} =
          insert v {w : S | Sum.inl w ∈ tl} := by
        ext w; simp
      rw [h_eq]
      exact ih.insert v
    · have h_eq : {w : S | Sum.inl w ∈ (Sum.inr r : ChainTerm S) :: tl} =
          {w : S | Sum.inl w ∈ tl} := by
        ext w; simp
      rw [h_eq]
      exact ih
open Classical in
theorem chainRedundancy_nonneg_of_isFeasible
    {S : Type} [TopologicalSpace S] {G : Drawing S} {Δ : Set (Set S)} {x y : S}
    {A : List (ChainTerm S)}
    (hDisc : IsClosedDiscSpace S) (hProper : G.IsProper)
    (hUnion : divisionUnion Δ = G.V ∩ bd S)
    (hFeas : IsFeasible G.toGraph Δ)
    (hChain : IsXYChain G x y A) :
    0 ≤ chainRedundancy G Δ x y A := by
  unfold chainRedundancy
  suffices hle : divisionCount (bd S) Δ x y ≤ chainLength A by omega
  rcases hFeas with ⟨H, _, _, hHG, _, H_comp, hInj, hComp, _⟩
  obtain ⟨F, hF_comp, hF_conn, hxF, hyF, hF_sub⟩ :=
    exists_separatingSet_of_isXYChain hDisc hProper hChain
  let S_cnt : Set (Set S) :=
    {δ ∈ Δ | (δ ∩ {x, y}).Nonempty ∨ ∃ u ∈ δ, ∃ v ∈ δ, CrossesOn (bd S) u v x y}
  have h_hit : ∀ δ ∈ S_cnt, ∃ w : S, w ∈ V(H_comp δ) ∧ Sum.inl w ∈ A := by
    rintro δ ⟨hδΔ, hδ_cond⟩
    let C := H_comp δ
    have hC : IsGraphComponent C H := (hComp δ hδΔ).1
    have hδ_sub : δ ⊆ V(C) := (hComp δ hδΔ).2
    rcases hδ_cond with ⟨z, hzδ, hzxy⟩ | ⟨u, huδ, v, hvδ, hcross⟩
    · have hzC : z ∈ V(C) := hδ_sub hzδ
      have hzV : z ∈ G.V := by
        have : z ∈ divisionUnion Δ := mem_sUnion_of_mem hzδ hδΔ
        rw [hUnion] at this
        exact this.1
      refine ⟨z, hzC, ?_⟩
      rcases hzxy with rfl | rfl
      · have hmatch := hChain.head_matches
        rcases hhead : A.head hChain.ne_nil with w | r
        · rw [hhead] at hmatch
          change w = z at hmatch
          subst hmatch
          rw [← hhead]
          exact List.head_mem hChain.ne_nil
        · rw [hhead] at hmatch
          change z ∈ r at hmatch
          have hrR : r ∈ G.R := by
            have hv := hChain.valid (A.head hChain.ne_nil) (List.head_mem hChain.ne_nil)
            simpa [hhead, ChainTerm.IsValid] using hv
          exfalso
          exact not_mem_U_of_mem_region G hrR hmatch (G.V_subset_U hzV)
      · have hmatch := hChain.last_matches
        rcases hlast : A.getLast hChain.ne_nil with w | r
        · rw [hlast] at hmatch
          change w = z at hmatch
          subst hmatch
          rw [← hlast]
          exact List.getLast_mem hChain.ne_nil
        · rw [hlast] at hmatch
          change z ∈ r at hmatch
          have hrR : r ∈ G.R := by
            have hv := hChain.valid (A.getLast hChain.ne_nil) (List.getLast_mem hChain.ne_nil)
            simpa [hlast, ChainTerm.IsValid] using hv
          exfalso
          exact not_mem_U_of_mem_region G hrR hmatch (G.V_subset_U hzV)
    · have huC : u ∈ V(C) := hδ_sub huδ
      have hvC : v ∈ V(C) := hδ_sub hvδ
      obtain ⟨W⟩ := hC.2.1.2 u huC v hvC
      obtain ⟨KW, hKW_comp, hKW_conn, huKW, hvKW, _, hKW_U, hKW_V⟩ :=
        exists_compact_connected_of_walk G (hC.1.trans hHG) W
      have hmeet := discCrossing_of_isClosedDiscSpace hDisc
        hKW_comp hF_comp hKW_conn hF_conn huKW hvKW hxF hyF hcross
      rcases hmeet with ⟨w, hw_walk, hw_F⟩
      have hw_U : w ∈ G.U := hKW_U hw_walk
      have hw_in : w ∈ {v ∈ G.V | Sum.inl v ∈ A} := hF_sub ⟨hw_F, hw_U⟩
      have hwC : w ∈ V(C) := hKW_V ⟨hw_walk, hw_in.1⟩
      exact ⟨w, hwC, hw_in.2⟩
  choose f hf_comp hf_mem using h_hit
  have h_le1 : S_cnt.ncard ≤ {w : S | Sum.inl w ∈ A}.ncard := by
    have h_inj' : InjOn (fun δ : Set S => if h : δ ∈ S_cnt then f δ h else x) S_cnt := by
      intro δ₁ hδ₁ δ₂ hδ₂ heq
      simp only [hδ₁, hδ₂, ↓reduceDIte] at heq
      have hwC₁ : f δ₁ hδ₁ ∈ V(H_comp δ₁) := hf_comp δ₁ hδ₁
      have hwC₂ : f δ₂ hδ₂ ∈ V(H_comp δ₂) := hf_comp δ₂ hδ₂
      rw [heq] at hwC₁
      have hC₁ : IsGraphComponent (H_comp δ₁) H := (hComp δ₁ hδ₁.1).1
      have hC₂ : IsGraphComponent (H_comp δ₂) H := (hComp δ₂ hδ₂.1).1
      have hC_eq : H_comp δ₁ = H_comp δ₂ := hC₁.eq_of_mem_mem hC₂ hwC₁ hwC₂
      exact hInj hδ₁.1 hδ₂.1 hC_eq
    have h_maps' : MapsTo (fun δ : Set S => if h : δ ∈ S_cnt then f δ h else x)
        S_cnt {w : S | Sum.inl w ∈ A} := by
      intro δ hδ
      simp only [hδ, ↓reduceDIte]
      exact hf_mem δ hδ
    exact ncard_le_ncard_of_injOn _ h_maps' h_inj' (finite_inl_mem A)
  exact h_le1.trans (ncard_inl_mem_le_chainLength A)
private lemma divisionCount_eq_zero_of_same_segment {S : Type} [TopologicalSpace S]
    {C : Set S} {Δ : Set (Set S)} {s : Set S} (hs : s ∈ segmentsOf C (divisionUnion Δ))
    {a b : S} (ha : a ∈ s) (hb : b ∈ s) :
    divisionCount C Δ a b = 0 := by
  rcases hs.1 with ⟨z₀, _, rfl⟩
  have hs_sub : connectedComponentIn (C \ divisionUnion Δ) z₀ ⊆ C \ divisionUnion Δ :=
    connectedComponentIn_subset _ _
  have ha_not : a ∉ divisionUnion Δ := (hs_sub ha).2
  have hb_not : b ∉ divisionUnion Δ := (hs_sub hb).2
  unfold divisionCount
  have h_emp : {δ ∈ Δ | (δ ∩ {a, b}).Nonempty ∨ ∃ u ∈ δ, ∃ v ∈ δ, CrossesOn C u v a b} = ∅ := by
    refine eq_empty_of_forall_notMem fun δ ⟨hδ, hcond⟩ => ?_
    rcases hcond with ⟨w, hwδ, rfl | rfl⟩ | ⟨u, huδ, v, hvδ, hcr⟩
    · exact ha_not ⟨δ, hδ, hwδ⟩
    · exact hb_not ⟨δ, hδ, hwδ⟩
    · have hs_uv : connectedComponentIn (C \ divisionUnion Δ) z₀ ⊆ C \ {u, v} := by
        refine hs_sub.trans (sdiff_subset_sdiff subset_rfl ?_)
        rintro w (rfl | rfl)
        · exact ⟨δ, hδ, huδ⟩
        · exact ⟨δ, hδ, hvδ⟩
      have hb_cc : b ∈ connectedComponentIn (C \ {u, v}) a :=
        isPreconnected_connectedComponentIn.subset_connectedComponentIn ha hs_uv hb
      exact hcr.2.2.2.2.2.2.2.2.2.2 (connectedComponentIn_eq hb_cc)
  rw [h_emp, ncard_empty]
private lemma divisionCount_eq_of_same_segment {S : Type} [TopologicalSpace S]
    {C : Set S} (hC : IsOArc C) {Δ : Set (Set S)} (hΔ : IsDivision Δ)
    (hV_sub : divisionUnion Δ ⊆ C) {x x' y y' : S}
    (hx : x ∈ C) (hx' : x' ∈ C) (hy : y ∈ C) (hy' : y' ∈ C)
    (hxx' : x' = x ∨ ∃ s ∈ segmentsOf C (divisionUnion Δ), x ∈ s ∧ x' ∈ s)
    (hyy' : y' = y ∨ ∃ s ∈ segmentsOf C (divisionUnion Δ), y ∈ s ∧ y' ∈ s) :
    divisionCount C Δ x' y' = divisionCount C Δ x y := by
  have h1 : divisionCount C Δ x' y' = divisionCount C Δ x y' := by
    rcases hxx' with rfl | ⟨s, hs, hxs, hx's⟩
    · rfl
    · have hs_sub : s ⊆ C \ divisionUnion Δ := by
        rcases hs.1 with ⟨z₀, _, rfl⟩
        exact connectedComponentIn_subset _ _
      have hx_not : x ∉ divisionUnion Δ := (hs_sub hxs).2
      have hx'_not : x' ∉ divisionUnion Δ := (hs_sub hx's).2
      have h0_xx' := divisionCount_eq_zero_of_same_segment hs hxs hx's
      have h0_x'x := divisionCount_eq_zero_of_same_segment hs hx's hxs
      exact le_antisymm
        (divisionCount_le_of_left_eq_zero hC hΔ hV_sub hx' hx hy' hx_not h0_x'x)
        (divisionCount_le_of_left_eq_zero hC hΔ hV_sub hx hx' hy' hx'_not h0_xx')
  have h2 : divisionCount C Δ x y' = divisionCount C Δ x y := by
    rcases hyy' with rfl | ⟨s, hs, hys, hy's⟩
    · rfl
    · have hs_sub : s ⊆ C \ divisionUnion Δ := by
        rcases hs.1 with ⟨z₀, _, rfl⟩
        exact connectedComponentIn_subset _ _
      have hy_not : y ∉ divisionUnion Δ := (hs_sub hys).2
      have hy'_not : y' ∉ divisionUnion Δ := (hs_sub hy's).2
      have h0_yy' := divisionCount_eq_zero_of_same_segment hs hys hy's
      have h0_y'y := divisionCount_eq_zero_of_same_segment hs hy's hys
      exact le_antisymm
        (divisionCount_le_of_right_eq_zero hC hΔ hV_sub hx hy hy' hy_not h0_yy')
        (divisionCount_le_of_right_eq_zero hC hΔ hV_sub hx hy' hy hy'_not h0_y'y)
  exact h1.trans h2
theorem chainRedundancy_nonneg_of_isDualPointSet {S : Type} [TopologicalSpace S]
    (hS : IsClosedDiscSpace S) {G : Drawing S} (hProper : G.IsProper)
    {Δ : Set (Set S)} (hΔ : IsDivision Δ) (hΔ_eq : divisionUnion Δ = G.V ∩ bd S)
    {U U' : Set S} (hU : IsDualPointSet (bd S) (divisionUnion Δ) U)
    (hU' : IsDualPointSet (bd S) (divisionUnion Δ) U')
    (hRed : ∀ x ∈ U ∪ divisionUnion Δ, ∀ y ∈ U ∪ divisionUnion Δ,
      ∀ A : List (ChainTerm S), IsXYChain G x y A → 0 ≤ chainRedundancy G Δ x y A) :
    ∀ x' ∈ U' ∪ divisionUnion Δ, ∀ y' ∈ U' ∪ divisionUnion Δ,
      ∀ A : List (ChainTerm S), IsXYChain G x' y' A → 0 ≤ chainRedundancy G Δ x' y' A := by
  have hV_sub : divisionUnion Δ ⊆ bd S := hΔ_eq ▸ inter_subset_right
  have hV_fin : (divisionUnion Δ).Finite := hΔ_eq ▸ G.finite_V.inter_of_left _
  have hU_sub : U ⊆ bd S \ divisionUnion Δ := isDualPointSet_subset_diff hU
  have hU'_sub : U' ⊆ bd S \ divisionUnion Δ := isDualPointSet_subset_diff hU'
  have h_corr : ∀ z' ∈ U' ∪ divisionUnion Δ,
      ∃ z ∈ U ∪ divisionUnion Δ, z ∈ bd S ∧ z' ∈ bd S ∧
        (z' = z ∨ ∃ s ∈ segmentsOf (bd S) (divisionUnion Δ), z ∈ s ∧ z' ∈ s) ∧
        (∀ t : ChainTerm S, t.IsValid G → (t.MatchesEnd z' ↔ t.MatchesEnd z)) := by
    rintro z' (hz'U' | hz'V)
    · have hz'_diff : z' ∈ bd S \ divisionUnion Δ := hU'_sub hz'U'
      have hV_ne : (divisionUnion Δ).Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        have hU'_emp : U' = ∅ := hU'.1 hemp
        rw [hU'_emp] at hz'U'
        exact hz'U'
      let s := connectedComponentIn (bd S \ divisionUnion Δ) z'
      have hs_mem : s ∈ segmentsOf (bd S) (divisionUnion Δ) :=
        connectedComponentIn_mem_segmentsOf hS.isOArc_bd hV_fin hV_sub hV_ne hz'_diff
      have hz'_s : z' ∈ s := mem_connectedComponentIn hz'_diff
      obtain ⟨z, hz_eq⟩ := ncard_eq_one.mp ((hU.2 hV_ne).2 s hs_mem)
      have hz_mem : z ∈ U ∩ s := by rw [hz_eq]; exact mem_singleton z
      have hs_compl : s ⊆ univ \ G.U := by
        refine (connectedComponentIn_subset _ _).trans fun w hw => ⟨mem_univ w, fun hwU => ?_⟩
        apply hw.2
        rw [hΔ_eq]
        exact ⟨hProper ⟨hw.1, hwU⟩, hw.1⟩
      refine ⟨z, Or.inl hz_mem.1, (hU_sub hz_mem.1).1, hz'_diff.1,
        Or.inr ⟨s, hs_mem, hz_mem.2, hz'_s⟩, ?_⟩
      rintro (v | r) hval
      · change (v = z' ↔ v = z)
        have hvV : v ∈ G.V := hval
        have hz'_not_V : z' ∉ G.V := fun h => (hs_compl hz'_s).2 (G.V_subset_U h)
        have hz_not_V : z ∉ G.V := fun h => (hs_compl hz_mem.2).2 (G.V_subset_U h)
        exact ⟨fun h => (hz'_not_V (h ▸ hvV)).elim, fun h => (hz_not_V (h ▸ hvV)).elim⟩
      · change (z' ∈ r ↔ z ∈ r)
        have hrR : r ∈ G.R := hval
        rcases (mem_R_iff G).mp hrR with ⟨w₀, _, rfl⟩
        have hz_cc : z ∈ connectedComponentIn (univ \ G.U) z' :=
          isPreconnected_connectedComponentIn.subset_connectedComponentIn hz'_s hs_compl hz_mem.2
        constructor
        · intro hz'_r
          rw [connectedComponentIn_eq hz'_r]
          exact hz_cc
        · intro hz_r
          rw [connectedComponentIn_eq hz_r, ← connectedComponentIn_eq hz_cc]
          exact mem_connectedComponentIn (hs_compl hz'_s)
    · exact ⟨z', Or.inr hz'V, hV_sub hz'V, hV_sub hz'V, Or.inl rfl, fun _ _ => Iff.rfl⟩
  intro x' hx' y' hy' A hChain'
  obtain ⟨x, hx, hx_bd, hx'_bd, hxx', hm_x⟩ := h_corr x' hx'
  obtain ⟨y, hy, hy_bd, hy'_bd, hyy', hm_y⟩ := h_corr y' hy'
  have hChain : IsXYChain G x y A :=
    ⟨hChain'.ne_nil, hChain'.valid, hChain'.isChain,
      (hm_x _ (hChain'.valid _ (List.head_mem hChain'.ne_nil))).mp hChain'.head_matches,
      (hm_y _ (hChain'.valid _ (List.getLast_mem hChain'.ne_nil))).mp hChain'.last_matches,
      hChain'.peripheral_iff⟩
  have hdiv_eq := divisionCount_eq_of_same_segment hS.isOArc_bd hΔ hV_sub
    hx_bd hx'_bd hy_bd hy'_bd hxx' hyy'
  have hred := hRed x hx y hy A hChain
  unfold chainRedundancy at hred ⊢
  rw [hdiv_eq]
  exact hred
theorem IsDiscDualDrawing.ncard_dual_V_eq_ncard_R {S : Type} [TopologicalSpace S]
    (hS : IsClosedDiscSpace S) {G G_dual : Drawing S} (hDual : IsDiscDualDrawing G G_dual) :
    G_dual.V.ncard = G.R.ncard := by
  have : LocallyPathConnectedSpace S := locallyPathConnectedSpace_of_isClosedDiscSpace hS
  let f : S → Set S := fun w => connectedComponentIn (univ \ G.U) w
  have hf_img : f '' G_dual.V = G.R := by
    ext r
    simp only [mem_image, f]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨r₀, hr₀, hwr₀⟩ := hDual.2.2.2.1 w hw
      have heq : r₀ = connectedComponentIn (univ \ G.U) w := by
        obtain ⟨z₀, _, rfl⟩ := (mem_R_iff G).mp hr₀
        exact connectedComponentIn_eq hwr₀
      exact heq ▸ hr₀
    · intro hr
      obtain ⟨w, ⟨hwr, hwV⟩, _⟩ := hDual.2.2.1 r hr
      refine ⟨w, hwV, ?_⟩
      obtain ⟨z₀, _, rfl⟩ := (mem_R_iff G).mp hr
      exact (connectedComponentIn_eq hwr).symm
  have hf_inj : InjOn f G_dual.V := by
    intro w₁ hw₁ w₂ hw₂ heq
    dsimp only [f] at heq
    obtain ⟨r₁, hr₁, hw₁_r⟩ := hDual.2.2.2.1 w₁ hw₁
    have hr₁_eq : r₁ = connectedComponentIn (univ \ G.U) w₁ := by
      obtain ⟨z₀, _, rfl⟩ := (mem_R_iff G).mp hr₁
      exact connectedComponentIn_eq hw₁_r
    have hw₂_r₁ : w₂ ∈ r₁ := by
      rw [hr₁_eq, heq]
      obtain ⟨r₂, hr₂, hw₂_r⟩ := hDual.2.2.2.1 w₂ hw₂
      exact mem_connectedComponentIn ⟨mem_univ w₂, region_subset hr₂ hw₂_r⟩
    exact (hDual.2.2.1 r₁ hr₁).unique ⟨hw₁_r, hw₁⟩ ⟨hw₂_r₁, hw₂⟩
  rw [← hf_img, hf_inj.ncard_image]
theorem IsDiscDualDrawing.ncard_V_add_ncard_R_eq {S : Type} [TopologicalSpace S]
    (hS : IsClosedDiscSpace S) {G G_dual : Drawing S} (hConn : IsGraphConnected G.toGraph)
    (hDual : IsDiscDualDrawing G G_dual) :
    G_dual.V.ncard + G_dual.R.ncard = G.V.ncard + G.R.ncard := by
  have h1 := hDual.ncard_dual_V_eq_ncard_R hS
  have h2 := (hDual.symm_of_connected hS hConn).ncard_dual_V_eq_ncard_R hS
  omega
private lemma two_le_ncard_graphComponents_of_not_connected {S : Type} [TopologicalSpace S]
    (G : Drawing S) (hV_ne : G.V.Nonempty) (hNotConn : ¬ IsGraphConnected G.toGraph) :
    2 ≤ (graphComponents G.toGraph).ncard := by
  obtain ⟨v₀, hv₀⟩ := hV_ne
  have h_ex : ∃ v₁ ∈ G.V, compOf G.toGraph v₀ ≠ compOf G.toGraph v₁ := by
    by_contra h_all
    push Not at h_all
    apply hNotConn
    refine ⟨⟨v₀, hv₀⟩, fun u hu v hv => ?_⟩
    have hu_in : u ∈ reachSet G.toGraph v₀ := by
      have : u ∈ V(compOf G.toGraph u) := self_mem_reachSet hu
      rwa [← h_all u hu] at this
    have hv_in : v ∈ reachSet G.toGraph v₀ := by
      have : v ∈ V(compOf G.toGraph v) := self_mem_reachSet hv
      rwa [← h_all v hv] at this
    obtain ⟨_, ⟨Wu⟩⟩ := hu_in
    obtain ⟨_, ⟨Wv⟩⟩ := hv_in
    exact ⟨Wu.reverse.append Wv⟩
  obtain ⟨v₁, hv₁, hne⟩ := h_ex
  have h_pair_sub : ({compOf G.toGraph v₀, compOf G.toGraph v₁} : Set (Graph S (Set S))) ⊆
      graphComponents G.toGraph := by
    rintro C (rfl | rfl)
    · exact isGraphComponent_compOf hv₀
    · exact isGraphComponent_compOf hv₁
  have h_card_pair : ({compOf G.toGraph v₀, compOf G.toGraph v₁} : Set (Graph S (Set S))).ncard = 2 :=
    ncard_pair hne
  rw [← h_card_pair]
  exact ncard_le_ncard h_pair_sub (finite_graphComponents G)
theorem isFeasible_of_isCrossFree_of_chainRedundancy_nonneg {S : Type} [TopologicalSpace S]
    (hS : IsClosedDiscSpace S)
    (hDualExists : ∀ (G : Drawing S), G.IsProper → IsGraphConnected G.toGraph →
      ∃ G_dual : Drawing S, IsDiscDualDrawing G G_dual)
    {G : Drawing S} (hProper : G.IsProper)
    {Δ : Set (Set S)} (hΔ : IsDivision Δ) (hΔ_eq : divisionUnion Δ = G.V ∩ bd S)
    {U : Set S} (hU : IsDualPointSet (bd S) (divisionUnion Δ) U)
    (hCF : IsCrossFree (bd S) Δ)
    (hRed : ∀ x ∈ U ∪ divisionUnion Δ, ∀ y ∈ U ∪ divisionUnion Δ,
      ∀ A : List (ChainTerm S), IsXYChain G x y A → 0 ≤ chainRedundancy G Δ x y A) :
    IsFeasible G.toGraph Δ := by
  classical
  have : T2Space S := t2Space_of_isClosedDiscSpace hS
  induction hn : G.V.ncard + G.R.ncard using Nat.strong_induction_on generalizing G Δ U with
  | h n ih =>
    by_cases hΔ_emp : Δ = ∅
    · subst hΔ_emp
      exact isFeasible_empty G.toGraph
    have hΔ_ne : Δ.Nonempty := nonempty_iff_ne_empty.mpr hΔ_emp
    obtain ⟨δ₀, hδ₀⟩ := hΔ_ne
    obtain ⟨v₀, hv₀⟩ := hΔ.2.1 δ₀ hδ₀
    have hv₀_bd : v₀ ∈ G.V ∩ bd S := hΔ_eq ▸ ⟨δ₀, hδ₀, hv₀⟩
    have hVG_ne : (G.V ∩ bd S).Nonempty := ⟨v₀, hv₀_bd⟩
    have hU_G : IsDualPointSet (bd S) (G.V ∩ bd S) U := hΔ_eq ▸ hU
    have hRed_G : ∀ a ∈ U ∪ (G.V ∩ bd S), ∀ b ∈ U ∪ (G.V ∩ bd S),
        ∀ A : List (ChainTerm S), IsXYChain G a b A → 0 ≤ chainRedundancy G Δ a b A := by
      simpa [hΔ_eq] using hRed
    by_cases h_sing : ∃ v : S, {v} ∈ Δ
    · obtain ⟨v, hv⟩ := h_sing
      obtain ⟨hProper', _, hlt, hΔ', hΔ'_eq, ⟨U', _, hU'_dual, hRed'⟩, hFeas_imp⟩ :=
        exists_reduction_of_singleton_mem hS hProper hΔ hΔ_eq hv hU_G hRed_G
      let G' := induceDrawing G (G.V \ {v})
      let Δ' := Δ \ {{v}}
      have hCF' : IsCrossFree (bd S) Δ' :=
        fun ⟨δ₁, hδ₁, δ₂, hδ₂, rest⟩ => hCF ⟨δ₁, hδ₁.1, δ₂, hδ₂.1, rest⟩
      exact hFeas_imp (ih (G'.V.ncard + G'.R.ncard) (hn ▸ hlt) hProper' hΔ' hΔ'_eq
        (hΔ'_eq.symm ▸ hU'_dual) hCF' (by simpa [hΔ'_eq] using hRed') rfl)
    by_cases h_int : ∃ C₀ ∈ graphComponents G.toGraph, V(C₀) ∩ bd S = ∅
    · obtain ⟨C₀, hC₀, hC₀_disj⟩ := h_int
      obtain ⟨G', hProper', _, hlt, hV'_bd_eq, hRed', hFeas_imp⟩ :=
        exists_reduction_of_internal_component hS hProper hVG_ne hC₀ hC₀_disj hU_G hRed_G
      have hΔ_eq' : divisionUnion Δ = G'.V ∩ bd S := hΔ_eq.trans hV'_bd_eq.symm
      exact hFeas_imp (ih (G'.V.ncard + G'.R.ncard) (hn ▸ hlt) hProper' hΔ hΔ_eq'
        hU hCF (by simpa [hΔ_eq'] using hRed') rfl)
    by_cases hConn : IsGraphConnected G.toGraph
    · 
      obtain ⟨G_dual, hDual⟩ := hDualExists G hProper hConn
      let U_dual := G_dual.V ∩ bd S
      let Δ_dual := dualDivision (bd S) U_dual Δ
      have hC : IsOArc (bd S) := hS.isOArc_bd
      have hV_fin : (divisionUnion Δ).Finite := hΔ_eq ▸ G.finite_V.inter_of_left _
      have hV_sub : divisionUnion Δ ⊆ bd S := hΔ_eq ▸ inter_subset_right
      have hU_dual : IsDualPointSet (bd S) (divisionUnion Δ) U_dual := hΔ_eq ▸ hDual.2.2.2.2.1
      have hRed_dual := chainRedundancy_nonneg_of_isDualPointSet hS hProper hΔ hΔ_eq hU hU_dual hRed
      have hΔ_dual_div : IsDivision Δ_dual := isDivision_dualDivision hC hV_fin hV_sub hU_dual
      have hΔ_dual_eq : divisionUnion Δ_dual = G_dual.V ∩ bd S :=
        divisionUnion_dualDivision (bd S) U_dual Δ
      have hCF_dual : IsCrossFree (bd S) Δ_dual :=
        theorem_2_1_proof (bd S) U_dual Δ hC hΔ hV_sub hU_dual
      have hW_ne : (divisionUnion Δ ∪ U_dual).Nonempty := ⟨v₀, Or.inl (hΔ_eq.symm ▸ hv₀_bd)⟩
      obtain ⟨γ, hγ_mem, hγ_card⟩ := theorem_2_3_proof (bd S) U_dual Δ hC hΔ hV_fin hV_sub hU_dual hW_ne
      obtain ⟨u, rfl⟩ := ncard_eq_one.mp hγ_card
      have hu_dual : {u} ∈ Δ_dual := hγ_mem.resolve_left fun huΔ => h_sing ⟨u, huΔ⟩
      have hSymm := hDual.symm_of_connected hS hConn
      have hU_symm : IsDualPointSet (bd S) (G_dual.V ∩ bd S) (G.V ∩ bd S) := hSymm.2.2.2.2.1
      have hRed_G_dual : ∀ a ∈ (G.V ∩ bd S) ∪ (G_dual.V ∩ bd S),
          ∀ b ∈ (G.V ∩ bd S) ∪ (G_dual.V ∩ bd S),
          ∀ A_dual : List (ChainTerm S), IsXYChain G_dual a b A_dual →
            0 ≤ chainRedundancy G_dual Δ_dual a b A_dual := by
        intro a ha b hb A_dual hChain_dual
        have ha' : a ∈ U_dual ∪ divisionUnion Δ := by
          rw [hΔ_eq]; exact ha.symm
        have hb' : b ∈ U_dual ∪ divisionUnion Δ := by
          rw [hΔ_eq]; exact hb.symm
        obtain ⟨A, hChainA, hred_eq⟩ :=
          theorem_3_5_proof G G_dual Δ a b A_dual hS hConn hΔ hΔ_eq hCF hDual ha' hb' hChain_dual
        rw [hred_eq]
        exact hRed_dual a ha' b hb' A hChainA
      obtain ⟨hProper_d', _, hlt_d, hΔ_d', hΔ_d'_eq, ⟨U_d', _, hU_d'_dual, hRed_d'⟩, hFeas_d_imp⟩ :=
        exists_reduction_of_singleton_mem hS hDual.2.1 hΔ_dual_div hΔ_dual_eq hu_dual hU_symm hRed_G_dual
      let G_dual' := induceDrawing G_dual (G_dual.V \ {u})
      let Δ_dual' := Δ_dual \ {{u}}
      have hcard_eq := hDual.ncard_V_add_ncard_R_eq hS hConn
      have hlt_n : G_dual'.V.ncard + G_dual'.R.ncard < n := by
        dsimp only [G_dual']
        omega
      have hCF_d' : IsCrossFree (bd S) Δ_dual' :=
        fun ⟨δ₁, hδ₁, δ₂, hδ₂, rest⟩ => hCF_dual ⟨δ₁, hδ₁.1, δ₂, hδ₂.1, rest⟩
      have hFeas_d' := ih (G_dual'.V.ncard + G_dual'.R.ncard) hlt_n hProper_d' hΔ_d' hΔ_d'_eq
        (hΔ_d'_eq.symm ▸ hU_d'_dual) hCF_d' (by simpa [hΔ_d'_eq] using hRed_d') rfl
      have hFeas_dual : IsFeasible G_dual.toGraph Δ_dual := hFeas_d_imp hFeas_d'
      exact (theorem_3_2_proof G G_dual Δ hS hConn hΔ hΔ_eq hCF hDual).mpr hFeas_dual
    · 
      have h2_le : 2 ≤ (graphComponents G.toGraph).ncard :=
        two_le_ncard_graphComponents_of_not_connected G ⟨v₀, hv₀_bd.1⟩ hConn
      have h_comps_fin : (graphComponents G.toGraph).Finite := finite_graphComponents G
      let k := (graphComponents G.toGraph).ncard
      have hk : 2 ≤ k := h2_le
      have h_card_coe : Nat.card (graphComponents G.toGraph) = k :=
        Nat.card_coe_set_eq (graphComponents G.toGraph)
      have : Finite (graphComponents G.toGraph) := h_comps_fin.to_subtype
      let enum : Fin k ≃ graphComponents G.toGraph :=
        (Finite.equivFinOfCardEq h_card_coe).symm
      let G_comp : Fin k → Graph S (Set S) := fun i => (enum i).1
      let Δ_part : Fin k → Set (Set S) := fun i => {δ ∈ Δ | δ ⊆ V(G_comp i)}
      have hinj_G : InjOn G_comp univ := by
        intro i _ j _ heq
        exact enum.injective (Subtype.ext heq)
      have hG_comps : graphComponents G.toGraph = range G_comp := by
        ext C
        simp only [mem_range, G_comp]
        exact ⟨fun hC => ⟨enum.symm ⟨C, hC⟩, congrArg Subtype.val (enum.apply_symm_apply ⟨C, hC⟩)⟩,
          by rintro ⟨i, rfl⟩; exact (enum i).2⟩
      have hΔ_cov : ∀ δ ∈ Δ, ∃ i : Fin k, δ ⊆ V(G_comp i) := by
        intro δ hδ
        obtain ⟨a, haδ⟩ := hΔ.2.1 δ hδ
        have ha_bd : a ∈ G.V ∩ bd S := hΔ_eq ▸ ⟨δ, hδ, haδ⟩
        let C_a := compOf G.toGraph a
        have hCa_mem : C_a ∈ graphComponents G.toGraph := isGraphComponent_compOf ha_bd.1
        let i := enum.symm ⟨C_a, hCa_mem⟩
        have hGi_eq : G_comp i = C_a := congrArg Subtype.val (enum.apply_symm_apply ⟨C_a, hCa_mem⟩)
        refine ⟨i, fun b hbδ => ?_⟩
        by_contra hb_not
        have hb_bd : b ∈ G.V ∩ bd S := hΔ_eq ▸ ⟨δ, hδ, hbδ⟩
        let C_b := compOf G.toGraph b
        have hCb_mem : C_b ∈ graphComponents G.toGraph := isGraphComponent_compOf hb_bd.1
        have hCa_ne_Cb : C_a ≠ C_b := by
          intro heq
          apply hb_not
          rw [hGi_eq, heq]
          exact self_mem_reachSet hb_bd.1
        exact not_component_split_of_chainRedundancy_nonneg hS hProper hΔ hΔ_eq.subset hU_G hRed_G
          hδ hCa_mem hCb_mem hCa_ne_Cb
          ⟨a, haδ, self_mem_reachSet ha_bd.1⟩ ⟨b, hbδ, self_mem_reachSet hb_bd.1⟩
      refine (theorem_3_3_iv G Δ k G_comp Δ_part hk hΔ hΔ_eq hinj_G hG_comps
        (fun _ => rfl) hΔ_cov).mpr fun i => ?_
      have hCi_mem : G_comp i ∈ graphComponents G.toGraph := (enum i).2
      have hCi_bd : (V(G_comp i) ∩ bd S).Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        exact h_int ⟨G_comp i, hCi_mem, hemp⟩
      let G_i := induceDrawing G V(G_comp i)
      have hGi_toGraph : G_i.toGraph = G_comp i :=
        induceDrawing_toGraph_of_component G hCi_mem
      have hProper_i : G_i.IsProper :=
        induceDrawing_isProper G hProper hCi_mem.1.vertexSet_mono
      have hSub_i : G_i.IsSubdrawing G :=
        induceDrawing_isSubdrawing G hCi_mem.1.vertexSet_mono
      have hGi_V : G_i.V = V(G_comp i) :=
        induceDrawing_V G hCi_mem.1.vertexSet_mono
      have hlt_i : G_i.V.ncard + G_i.R.ncard < n := by
        let j : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
        have hij : i ≠ j := by
          intro heq
          have hval : i.1 = (i.1 + 1) % k := congrArg Fin.val heq
          have hi_lt : i.1 < k := i.2
          by_cases h_last : i.1 + 1 = k
          · rw [h_last, Nat.mod_self] at hval; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
        have hCj_mem : G_comp j ∈ graphComponents G.toGraph := (enum j).2
        obtain ⟨w_j, hw_j⟩ := hCj_mem.2.1.1
        have hw_j_G : w_j ∈ G.V := hCj_mem.1.vertexSet_mono hw_j
        have hw_j_not : w_j ∉ G_i.V := by
          rw [hGi_V]
          intro hw_i
          have heq := hCi_mem.eq_of_mem_mem hCj_mem hw_i hw_j
          exact hij (hinj_G trivial trivial heq)
        have hV_lt : G_i.V.ncard < G.V.ncard :=
          ncard_lt_ncard ⟨hSub_i.1, fun h => hw_j_not (h hw_j_G)⟩ G.finite_V
        have hR_le : G_i.R.ncard ≤ G.R.ncard :=
          disc_region_ncard_le_of_isSubdrawing hS hProper hSub_i
        omega
      have hΔi_sub : Δ_part i ⊆ Δ := fun _ h => h.1
      have hΔi_div : IsDivision (Δ_part i) :=
        ⟨hΔ.1.subset hΔi_sub, fun δ hδ => hΔ.2.1 δ hδ.1, hΔ.2.2.subset hΔi_sub⟩
      have hΔi_eq : divisionUnion (Δ_part i) = G_i.V ∩ bd S := by
        rw [hGi_V]
        ext x
        simp only [divisionUnion, Δ_part, mem_sUnion, mem_ofPred_eq, mem_inter_iff]
        constructor
        · rintro ⟨δ, ⟨hδ, hδ_sub⟩, hxδ⟩
          have hx_bd : x ∈ G.V ∩ bd S := hΔ_eq ▸ ⟨δ, hδ, hxδ⟩
          exact ⟨hδ_sub hxδ, hx_bd.2⟩
        · rintro ⟨hx_Ci, hx_bd⟩
          have hx_union : x ∈ divisionUnion Δ := hΔ_eq.symm ▸ ⟨hCi_mem.1.vertexSet_mono hx_Ci, hx_bd⟩
          obtain ⟨δ, hδ, hxδ⟩ := hx_union
          obtain ⟨j, hj⟩ := hΔ_cov δ hδ
          have heq_ij : G_comp i = G_comp j :=
            hCi_mem.eq_of_mem_mem (enum j).2 hx_Ci (hj hxδ)
          exact ⟨δ, ⟨hδ, heq_ij ▸ hj⟩, hxδ⟩
      have hCF_i : IsCrossFree (bd S) (Δ_part i) :=
        fun ⟨δ₁, hδ₁, δ₂, hδ₂, rest⟩ => hCF ⟨δ₁, hδ₁.1, δ₂, hδ₂.1, rest⟩
      obtain ⟨U_i, _, hUi_dual, hRed_i⟩ :=
        exists_dualPointSet_and_chainRedundancy_of_component hS hProper hCi_mem hCi_bd
          hΔ hΔi_sub hU_G hRed_G
      rw [← hGi_toGraph]
      exact ih (G_i.V.ncard + G_i.R.ncard) hlt_i hProper_i hΔi_div hΔi_eq
        (hΔi_eq.symm ▸ hUi_dual) hCF_i (by simpa [hΔi_eq] using hRed_i) rfl
theorem segment_nonempty {S : Type} [TopologicalSpace S] {C V s : Set S}
    (hs : s ∈ segmentsOf C V) : s.Nonempty := by
  obtain ⟨⟨x, hx, rfl⟩, _⟩ := hs
  exact ⟨x, mem_connectedComponentIn hx⟩
theorem disjoint_of_mem_segmentsOf_ne {S : Type} [TopologicalSpace S] {C V s₁ s₂ : Set S}
    (hs₁ : s₁ ∈ segmentsOf C V) (hs₂ : s₂ ∈ segmentsOf C V) (hne : s₁ ≠ s₂) :
    Disjoint s₁ s₂ := by
  obtain ⟨⟨x₁, _, rfl⟩, _⟩ := hs₁
  obtain ⟨⟨x₂, _, rfl⟩, _⟩ := hs₂
  refine disjoint_left.mpr fun z hz₁ hz₂ => hne ?_
  exact (connectedComponentIn_eq hz₁).trans (connectedComponentIn_eq hz₂).symm
theorem exists_crossesOn_univ_of_mem_segmentsOf_ne {V s₁ s₂ : Set Circle}
    (hV_fin : V.Finite) (hs₁ : s₁ ∈ segmentsOf (univ : Set Circle) V)
    (hs₂ : s₂ ∈ segmentsOf (univ : Set Circle) V) (hne : s₁ ≠ s₂)
    {u₁ u₂ : Circle} (hu₁ : u₁ ∈ s₁) (hu₂ : u₂ ∈ s₂) :
    ∃ v₁ ∈ V, ∃ v₂ ∈ V, CrossesOn (univ : Set Circle) v₁ v₂ u₁ u₂ := by
  have hV_ne : V.Nonempty := nonempty_of_mem_segmentsOf isOArc_univ_circle hs₁
  have hu₁_compl : u₁ ∈ Vᶜ := by
    obtain ⟨⟨x₁, _, rfl⟩, _⟩ := hs₁
    exact (connectedComponentIn_subset _ _ hu₁).2
  have hu₂_compl : u₂ ∈ Vᶜ := by
    obtain ⟨⟨x₂, _, rfl⟩, _⟩ := hs₂
    exact (connectedComponentIn_subset _ _ hu₂).2
  have hu₂_not_s₁ : u₂ ∉ s₁ :=
    disjoint_left.mp (disjoint_of_mem_segmentsOf_ne hs₂ hs₁ hne.symm) hu₂
  obtain ⟨v₁, hv₁, rfl⟩ := (mem_segmentsOf_univ_iff hV_fin hV_ne).mp hs₁
  have hu₂_ne_v₁ : u₂ ≠ v₁ := fun h => hu₂_compl (h ▸ hv₁)
  simp only [nextSegment, mem_ofPred_eq, not_and, not_forall, not_lt] at hu₂_not_s₁
  obtain ⟨v₂, hv₂, hle⟩ := hu₂_not_s₁ hu₂_ne_v₁
  have hv₁_ne_v₂ : v₁ ≠ v₂ := Ne.symm hv₂.2
  have hu₁_ne_u₂ : u₁ ≠ u₂ := fun h =>
    disjoint_left.mp (disjoint_of_mem_segmentsOf_ne hs₁ hs₂ hne) hu₁ (h ▸ hu₂)
  have hv₁_ne_u₁ : v₁ ≠ u₁ := Ne.symm hu₁.1
  have hv₁_ne_u₂ : v₁ ≠ u₂ := Ne.symm hu₂_ne_v₁
  have hv₂_ne_u₁ : v₂ ≠ u₁ := fun h => hu₁_compl (h ▸ hv₂.1)
  have hv₂_ne_u₂ : v₂ ≠ u₂ := fun h => hu₂_compl (h ▸ hv₂.1)
  have hlt₁ : v₁.angleDiff u₁ < v₁.angleDiff v₂ := hu₁.2 v₂ hv₂
  refine ⟨v₁, hv₁, v₂, hv₂.1, crossesOn_univ_iff_angleDiff.mpr
    ⟨hv₁_ne_v₂, hu₁_ne_u₂, hv₁_ne_u₁, hv₁_ne_u₂, hv₂_ne_u₁, hv₂_ne_u₂, ?_⟩⟩
  exact ⟨fun _ => not_lt.mpr hle, fun _ => hlt₁⟩
theorem exists_crossesOn_of_mem_segmentsOf_ne {S : Type} [TopologicalSpace S]
    {C V s₁ s₂ : Set S} (hC : IsOArc C) (hV_fin : V.Finite) (hV_sub : V ⊆ C)
    (hs₁ : s₁ ∈ segmentsOf C V) (hs₂ : s₂ ∈ segmentsOf C V) (hne : s₁ ≠ s₂)
    {u₁ u₂ : S} (hu₁ : u₁ ∈ s₁) (hu₂ : u₂ ∈ s₂) :
    ∃ v₁ ∈ V, ∃ v₂ ∈ V, CrossesOn C v₁ v₂ u₁ u₂ := by
  obtain ⟨φ⟩ := hC
  have hinj := injective_oArcMap φ
  let V₀ := oArcMap φ ⁻¹' V
  have hV_eq : oArcMap φ '' V₀ = V :=
    image_preimage_eq_of_subset (hV_sub.trans (range_oArcMap φ).symm.subset)
  have hV₀_fin : V₀.Finite := by
    refine Finite.of_finite_image ?_ hinj.injOn
    rwa [hV_eq]
  rw [← hV_eq, segmentsOf_oArcMap φ] at hs₁ hs₂
  obtain ⟨s₁₀, hs₁₀, rfl⟩ := hs₁
  obtain ⟨s₂₀, hs₂₀, rfl⟩ := hs₂
  have hne₀ : s₁₀ ≠ s₂₀ := fun h => hne (congrArg _ h)
  obtain ⟨u₁₀, hu₁₀, rfl⟩ := hu₁
  obtain ⟨u₂₀, hu₂₀, rfl⟩ := hu₂
  obtain ⟨v₁₀, hv₁₀, v₂₀, hv₂₀, hcr₀⟩ :=
    exists_crossesOn_univ_of_mem_segmentsOf_ne hV₀_fin hs₁₀ hs₂₀ hne₀ hu₁₀ hu₂₀
  refine ⟨oArcMap φ v₁₀, ?_, oArcMap φ v₂₀, ?_, (crossesOn_oArcMap_iff φ).mpr hcr₀⟩
  · rw [← hV_eq]; exact mem_image_of_mem _ hv₁₀
  · rw [← hV_eq]; exact mem_image_of_mem _ hv₂₀
theorem region_inter_segmentsOf_subsingleton {S : Type} [TopologicalSpace S]
    (hS : IsClosedDiscSpace S) {G : Drawing S} (hProper : G.IsProper)
    (hConn : IsGraphConnected G.toGraph) {r s₁ s₂ : Set S} (hr : r ∈ G.R)
    (hs₁ : s₁ ∈ segmentsOf (bd S) (G.V ∩ bd S))
    (hs₂ : s₂ ∈ segmentsOf (bd S) (G.V ∩ bd S))
    (h₁ : (r ∩ s₁).Nonempty) (h₂ : (r ∩ s₂).Nonempty) : s₁ = s₂ := by
  have : T2Space S := t2Space_of_isClosedDiscSpace hS
  by_contra hne
  obtain ⟨u₁, hu₁r, hu₁s⟩ := h₁
  obtain ⟨u₂, hu₂r, hu₂s⟩ := h₂
  obtain ⟨v₁, hv₁, v₂, hv₂, hcr⟩ :=
    exists_crossesOn_of_mem_segmentsOf_ne hS.isOArc_bd
      (G.finite_V.subset inter_subset_left) inter_subset_right hs₁ hs₂ hne hu₁s hu₂s
  obtain ⟨W⟩ := hConn.2 v₁ hv₁.1 v₂ hv₂.1
  obtain ⟨K_G, hKG_comp, hKG_conn, hv₁_KG, hv₂_KG, _, hKG_U, _⟩ :=
    exists_compact_connected_of_walk G le_rfl W
  obtain ⟨γ, hγ0, hγ1, hγ_int⟩ :=
    exists_region_curve G hS hProper r hr u₁ (subset_closure hu₁r) u₂ (subset_closure hu₂r)
  have hγ_sub_r : range γ ⊆ r := by
    rintro z ⟨t, rfl⟩
    by_cases ht0 : (t : ℝ) = 0
    · have hteq : t = 0 := Subtype.ext ht0
      rwa [hteq, hγ0]
    · by_cases ht1 : (t : ℝ) = 1
      · have hteq : t = 1 := Subtype.ext ht1
        rwa [hteq, hγ1]
      · exact hγ_int t ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩
  obtain ⟨z, hzG, hzγ⟩ := discCrossing_of_isClosedDiscSpace hS
    hKG_comp (isCompact_range γ.continuous) hKG_conn (isConnected_range γ.continuous)
    hv₁_KG hv₂_KG ⟨0, hγ0⟩ ⟨1, hγ1⟩ hcr
  exact not_mem_U_of_mem_region G hr (hγ_sub_r hzγ) (hKG_U hzG)
theorem exists_isDiscDualDrawing_of_edges_empty {S : Type} [TopologicalSpace S]
    (hS : IsClosedDiscSpace S) {G : Drawing S} (hProper : G.IsProper)
    (hConn : IsGraphConnected G.toGraph) (hE : G.E = ∅) :
    ∃ G_dual : Drawing S, IsDiscDualDrawing G G_dual := by
  have : T2Space S := t2Space_of_isClosedDiscSpace hS
  have : LocallyPathConnectedSpace S := locallyPathConnectedSpace_of_isClosedDiscSpace hS
  obtain ⟨φ_disc⟩ := hS
  have : ConnectedSpace ClosedUnitDisc :=
    Subtype.connectedSpace ((convex_closedBall (0 : EuclideanPlane) 1).isConnected ⟨0, by simp⟩)
  have : PreconnectedSpace S := (φ_disc.surjective.connectedSpace φ_disc.continuous).toPreconnectedSpace
  have hS : IsClosedDiscSpace S := ⟨φ_disc⟩
  obtain ⟨v₀, hv₀⟩ := hConn.1
  have hv₀_V : v₀ ∈ G.V := hv₀
  have hV_eq : G.V = {v₀} := by
    ext v
    simp only [mem_singleton_iff]
    constructor
    · intro hv
      obtain ⟨W⟩ := hConn.2 v hv v₀ hv₀
      cases W with
      | nil => rfl
      | cons hlink _ =>
        have he : _ ∈ G.E := hlink.edge_mem
        rw [hE] at he
        exact False.elim he
    · rintro rfl
      exact hv₀_V
  have hU_eq : G.U = {v₀} := by
    rw [G.U_eq, hE, hV_eq]
    simp
  have hcompl_conn : IsPreconnected (univ \ G.U) := by
    rw [hU_eq]
    exact disc_isPreconnected_sdiff_finite hS isOpen_univ isPreconnected_univ (finite_singleton v₀)
  have hw₀_exists : ∃ w₀ : S, w₀ ∈ univ \ G.U ∧
      IsDualPointSet (bd S) (G.V ∩ bd S) ({w₀} ∩ bd S) := by
    by_cases hv₀_bd : v₀ ∈ bd S
    · have hV_bd : G.V ∩ bd S = {v₀} := by
        rw [hV_eq, inter_eq_left.mpr (singleton_subset_iff.mpr hv₀_bd)]
      obtain ⟨φ⟩ := hS.isOArc_bd
      have hinj := injective_oArcMap φ
      let z₀ := φ.symm ⟨v₀, hv₀_bd⟩
      have hz₀_map : oArcMap φ '' {z₀} = {v₀} := by
        rw [image_singleton]
        simp [oArcMap, z₀]
      have hnext_eq : nextSegment ({z₀} : Set Circle) z₀ = ({z₀} : Set Circle)ᶜ := by
        ext z
        simp [nextSegment, compl_eq_univ_sdiff]
      have hseg_univ : segmentsOf (univ : Set Circle) {z₀} = {({z₀} : Set Circle)ᶜ} := by
        ext seg
        rw [mem_segmentsOf_univ_iff (finite_singleton z₀) (singleton_nonempty z₀)]
        simp [hnext_eq]
      have hseg_bd : segmentsOf (bd S) (G.V ∩ bd S) = {bd S \ {v₀}} := by
        rw [hV_bd, ← hz₀_map, segmentsOf_oArcMap φ, hseg_univ, image_singleton,
          ← diff_image_oArcMap φ, hz₀_map]
      have hmem_seg : bd S \ {v₀} ∈ segmentsOf (bd S) (G.V ∩ bd S) := by
        rw [hseg_bd]; exact mem_singleton _
      obtain ⟨w₀, hw₀_bd, hw₀_ne⟩ := segment_nonempty hmem_seg
      have hw₀_compl : w₀ ∈ univ \ G.U := by
        rw [hU_eq]; exact ⟨trivial, hw₀_ne⟩
      have hw₀_inter : ({w₀} : Set S) ∩ bd S = {w₀} :=
        inter_eq_left.mpr (singleton_subset_iff.mpr hw₀_bd)
      refine ⟨w₀, hw₀_compl, ?_⟩
      refine ⟨?_, ?_⟩
      · intro hemp
        rw [hV_bd] at hemp
        exact absurd hemp (singleton_ne_empty v₀)
      · intro _
        have hw₀_sub : ({w₀} : Set S) ⊆ bd S \ {v₀} :=
          singleton_subset_iff.mpr ⟨hw₀_bd, hw₀_ne⟩
        rw [hw₀_inter, hseg_bd, hV_bd]
        refine ⟨hw₀_sub, fun seg hseg => ?_⟩
        rw [mem_singleton_iff.mp hseg, inter_eq_left.mpr hw₀_sub]
        exact ncard_singleton w₀
    · have hV_bd : G.V ∩ bd S = ∅ := by
        rw [hV_eq, singleton_inter_eq_empty]
        exact hv₀_bd
      obtain ⟨D, D', hD, _, hv₀_D', _, hD_sub, hD_bd⟩ :=
        disc_exists_closedDisc_nbhd hS (isOpen_univ.sdiff (isClosed_bd_of_isClosedDiscSpace hS))
          ⟨mem_univ v₀, hv₀_bd⟩ hv₀_bd
      obtain ⟨ψ⟩ := IsClosedDisc.isOArc_discBd hD
      let w₀ : S := (ψ 1).1
      have hw₀_discBd : w₀ ∈ discBd D := (ψ 1).2
      have hw₀_diff : w₀ ∈ D \ D' := hD_bd.symm ▸ hw₀_discBd
      have hw₀_ne_v₀ : w₀ ≠ v₀ := fun h => hw₀_diff.2 (h ▸ hv₀_D')
      have hw₀_not_bd : w₀ ∉ bd S := (hD_sub hw₀_diff.1).2
      have hw₀_compl : w₀ ∈ univ \ G.U := by
        rw [hU_eq]; exact ⟨trivial, mem_singleton_iff.not.mpr hw₀_ne_v₀⟩
      have hw₀_inter : ({w₀} : Set S) ∩ bd S = ∅ :=
        singleton_inter_eq_empty.mpr hw₀_not_bd
      refine ⟨w₀, hw₀_compl, ?_⟩
      rw [hV_bd, hw₀_inter]
      exact ⟨fun _ => rfl, fun h => False.elim (not_nonempty_empty h)⟩
  obtain ⟨w₀, hw₀_compl, hDualPt⟩ := hw₀_exists
  have hR_eq : G.R = {univ \ G.U} := by
    ext r
    simp only [Drawing.R, componentsIn, mem_singleton_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact Subset.antisymm (connectedComponentIn_subset _ _)
        (hcompl_conn.subset_connectedComponentIn hz subset_rfl)
    · rintro rfl
      exact ⟨w₀, hw₀_compl, Subset.antisymm (connectedComponentIn_subset _ _)
        (hcompl_conn.subset_connectedComponentIn hw₀_compl subset_rfl)⟩
  let G_dual : Drawing S := {
    U := {w₀}
    V := {w₀}
    V_subset_U := Subset.rfl
    isClosed_U := isClosed_singleton
    finite_V := finite_singleton w₀
    finite_edges := by
      refine finite_empty.subset ?_
      rintro C ⟨⟨x, hx⟩, hsub, -⟩
      exact False.elim ((hsub hx).2 (hsub hx).1)
    edge_cond := by
      rintro C ⟨⟨x, hx⟩, hsub, -⟩
      exact False.elim ((hsub hx).2 (hsub hx).1)
  }
  have hGd_V : G_dual.V = {w₀} := rfl
  have hGd_U : G_dual.U = {w₀} := rfl
  have hGd_E : G_dual.E = ∅ := by
    ext C
    simp only [mem_empty_iff_false, iff_false]
    rintro ⟨⟨x, hx⟩, hsub, -⟩
    exact (hsub hx).2 (hsub hx).1
  refine ⟨G_dual, hProper, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨_, hxU⟩
    rwa [hGd_U] at hxU
  · intro r hr
    rw [hR_eq, mem_singleton_iff] at hr
    subst hr
    refine ⟨w₀, ⟨hw₀_compl, rfl⟩, fun w hw => mem_singleton_iff.mp hw.2⟩
  · intro w hw
    rw [hGd_V, mem_singleton_iff] at hw
    subst hw
    exact ⟨univ \ G.U, by rw [hR_eq]; exact mem_singleton _, hw₀_compl⟩
  · rwa [hGd_V]
  · intro v₁ hv₁ v₂ hv₂ _
    rw [hV_eq, mem_singleton_iff] at hv₁ hv₂
    exact hv₁.trans hv₂.symm
  · have : IsEmpty G.E := hE ▸ isEmpty_coe_sort.mpr rfl
    have : IsEmpty G_dual.E := hGd_E ▸ isEmpty_coe_sort.mpr rfl
    exact ⟨Equiv.equivOfIsEmpty G.E G_dual.E, fun e => isEmptyElim e⟩
theorem open_sdiff_bd_nonempty {S : Type} [TopologicalSpace S] (hS : IsClosedDiscSpace S)
    {O : Set S} (hO : IsOpen O) (hne : O.Nonempty) : (O \ bd S).Nonempty := by
  obtain ⟨z, hz⟩ := hne
  by_cases hz_bd : z ∈ bd S
  · obtain ⟨φ⟩ := hS
    have hbd_img := image_bd_homeomorph φ
    rw [bd_closedUnitDisc] at hbd_img
    let c : ClosedUnitDisc := φ.symm z
    have hc_in : c ∈ φ ⁻¹' O := by
      show φ c ∈ O
      rw [φ.apply_symm_apply]
      exact hz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hO.preimage φ.continuous) c hc_in
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hc_norm : ‖(c : EuclideanPlane)‖ ≤ 1 := mem_closedBall_zero_iff.mp c.2
    let t : ℝ := 1 - δ
    have ht_nonneg : 0 ≤ t := by linarith
    have ht_lt_one : t < 1 := by dsimp [t]; linarith
    have hy_mem : t • (c : EuclideanPlane) ∈ ClosedUnitDisc := by
      show t • (c : EuclideanPlane) ∈ Metric.closedBall 0 1
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg ht_nonneg]
      nlinarith
    let y : ClosedUnitDisc := ⟨t • (c : EuclideanPlane), hy_mem⟩
    have hy_in_O : φ y ∈ O := by
      apply hball
      rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
      have hdiff : y.1 - c.1 = (-δ) • c.1 := by
        dsimp [y, t]
        rw [sub_smul, one_smul, sub_sub_cancel_left, neg_smul]
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos]
      nlinarith
    have hy_not_bd : φ y ∉ bd S := by
      rw [← hbd_img]
      rintro ⟨c', hc', hφc'⟩
      have heq : c' = y := φ.injective hφc'
      subst heq
      have h1 : ‖y.1‖ = 1 := by simpa [UnitCircle] using hc'
      have hlt : ‖y.1‖ < 1 := by
        dsimp [y]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nonneg]
        nlinarith
      linarith
    exact ⟨φ y, hy_in_O, hy_not_bd⟩
  · exact ⟨z, hz, hz_bd⟩
theorem exists_dual_vertices_of_connected {S : Type} [TopologicalSpace S]
    (hS : IsClosedDiscSpace S) {G : Drawing S} (hProper : G.IsProper)
    (hConn : IsGraphConnected G.toGraph) :
    ∃ W : Set S, W.Finite ∧
      (∀ r ∈ G.R, ∃! w, w ∈ r ∧ w ∈ W) ∧
      (∀ w ∈ W, ∃ r ∈ G.R, w ∈ r) ∧
      IsDualPointSet (bd S) (G.V ∩ bd S) (W ∩ bd S) := by
  classical
  have : T2Space S := t2Space_of_isClosedDiscSpace hS
  have : LocallyPathConnectedSpace S := locallyPathConnectedSpace_of_isClosedDiscSpace hS
  have hseg_sub_compl : ∀ s ∈ segmentsOf (bd S) (G.V ∩ bd S), s ⊆ univ \ G.U := by
    intro s hs z hz
    obtain ⟨⟨x, _, rfl⟩, _⟩ := hs
    have hz_diff : z ∈ bd S \ (G.V ∩ bd S) := connectedComponentIn_subset _ _ hz
    exact ⟨trivial, fun hzU => hz_diff.2 ⟨hProper ⟨hz_diff.1, hzU⟩, hz_diff.1⟩⟩
  have hseg_sub_region : ∀ r ∈ G.R, ∀ s ∈ segmentsOf (bd S) (G.V ∩ bd S),
      (r ∩ s).Nonempty → s ⊆ r := by
    rintro r hr s hs ⟨u, hur, hus⟩ z hz
    have hs' := hs
    obtain ⟨⟨x, _, rfl⟩, _⟩ := hs'
    exact subset_region hr isPreconnected_connectedComponentIn
      (disjoint_left.mpr fun q hq => (hseg_sub_compl _ hs hq).2) hus hur hz
  have hw_exists : ∀ r : G.R, ∃ w : S, w ∈ r.1 ∧
      ((∃ s ∈ segmentsOf (bd S) (G.V ∩ bd S), (r.1 ∩ s).Nonempty) →
        ∃ s ∈ segmentsOf (bd S) (G.V ∩ bd S), w ∈ s) ∧
      (¬ (∃ s ∈ segmentsOf (bd S) (G.V ∩ bd S), (r.1 ∩ s).Nonempty) → w ∉ bd S) := by
    intro r
    by_cases h_seg : ∃ s ∈ segmentsOf (bd S) (G.V ∩ bd S), (r.1 ∩ s).Nonempty
    · have h_seg' := h_seg
      obtain ⟨s, hs, hrs⟩ := h_seg'
      obtain ⟨w, hws⟩ := segment_nonempty hs
      exact ⟨w, hseg_sub_region r.1 r.2 s hs hrs hws, fun _ => ⟨s, hs, hws⟩,
        fun hnot => False.elim (hnot h_seg)⟩
    · obtain ⟨w, hwr, hw_not_bd⟩ :=
        open_sdiff_bd_nonempty hS (region_isOpen r.2) (region_nonempty r.2)
      exact ⟨w, hwr, fun h => False.elim (h_seg h), fun _ => hw_not_bd⟩
  choose w_of hw_in hw_seg hw_not_bd using hw_exists
  let W : Set S := range w_of
  have hR_fin : G.R.Finite := disc_finite_R hS G hProper
  have : Finite G.R := hR_fin.to_subtype
  refine ⟨W, finite_range w_of, ?_, ?_, ?_⟩
  · intro r hr
    let r_sub : G.R := ⟨r, hr⟩
    refine ⟨w_of r_sub, ⟨hw_in r_sub, mem_range_self r_sub⟩, ?_⟩
    rintro w ⟨hwr, ⟨r', rfl⟩⟩
    have heq : r' = r_sub := Subtype.ext (region_eq_of_mem r'.2 hr (hw_in r') hwr)
    rw [heq]
  · rintro _ ⟨r, rfl⟩
    exact ⟨r.1, r.2, hw_in r⟩
  · refine ⟨?_, ?_⟩
    · intro hV_emp
      ext x
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      rintro ⟨r, rfl⟩ hx_bd
      have h_no_seg : ¬ ∃ s ∈ segmentsOf (bd S) (G.V ∩ bd S), (r.1 ∩ s).Nonempty := by
        rintro ⟨s, hs, _⟩
        have hne := nonempty_of_mem_segmentsOf hS.isOArc_bd hs
        rw [hV_emp] at hne
        exact not_nonempty_empty hne
      exact hw_not_bd r h_no_seg hx_bd
    · intro _
      refine ⟨?_, fun seg hseg => ?_⟩
      · rintro x ⟨⟨r, rfl⟩, hx_bd⟩
        exact ⟨hx_bd, fun hxV => region_subset r.2 (hw_in r) (G.V_subset_U hxV.1)⟩
      · obtain ⟨u, hus⟩ := segment_nonempty hseg
        obtain ⟨r, hr, hur⟩ := exists_region_of_notMem (hseg_sub_compl seg hseg hus).2
        let r_sub : G.R := ⟨r, hr⟩
        have h_non : (r ∩ seg).Nonempty := ⟨u, hur, hus⟩
        obtain ⟨s', hs', hws'⟩ := hw_seg r_sub ⟨seg, hseg, h_non⟩
        have hs'_eq : s' = seg :=
          region_inter_segmentsOf_subsingleton hS hProper hConn hr hs' hseg
            ⟨w_of r_sub, hw_in r_sub, hws'⟩ h_non
        rw [hs'_eq] at hws'
        have hw_bd : w_of r_sub ∈ bd S := by
          obtain ⟨⟨x, _, rfl⟩, _⟩ := hseg
          exact (connectedComponentIn_subset _ _ hws').1
        have hw_mem_inter : w_of r_sub ∈ (W ∩ bd S) ∩ seg :=
          ⟨⟨mem_range_self r_sub, hw_bd⟩, hws'⟩
        rw [ncard_eq_one]
        refine ⟨w_of r_sub, Subset.antisymm ?_ (singleton_subset_iff.mpr hw_mem_inter)⟩
        rintro x ⟨⟨⟨r', rfl⟩, _⟩, hx_seg⟩
        rw [mem_singleton_iff]
        have hx_in_r : w_of r' ∈ r := hseg_sub_region r hr seg hseg h_non hx_seg
        have hr'_eq : r' = r_sub := Subtype.ext (region_eq_of_mem r'.2 hr (hw_in r') hx_in_r)
        rw [hr'_eq]
theorem isFeasible_iff_of_exists_isDiscDualDrawing {S : Type} [TopologicalSpace S]
    (hS : IsClosedDiscSpace S)
    (hDualExists : ∀ (G : Drawing S), G.IsProper → IsGraphConnected G.toGraph →
      ∃ G_dual : Drawing S, IsDiscDualDrawing G G_dual)
    (G : Drawing S) (Δ : Set (Set S)) {U : Set S}
    (hProper : G.IsProper) (hΔ : IsDivision Δ) (hΔ_eq : divisionUnion Δ = G.V ∩ bd S)
    (hU : IsDualPointSet (bd S) (divisionUnion Δ) U) :
    IsFeasible G.toGraph Δ ↔
      IsCrossFree (bd S) Δ ∧
      ∀ x ∈ U ∪ divisionUnion Δ, ∀ y ∈ U ∪ divisionUnion Δ,
        ∀ A : List (ChainTerm S), IsXYChain G x y A → 0 ≤ chainRedundancy G Δ x y A :=
  ⟨fun hFeas =>
    ⟨isCrossFree_of_isFeasible hS hFeas,
     fun _ _ _ _ _ hChain =>
       chainRedundancy_nonneg_of_isFeasible hS hProper hΔ_eq hFeas hChain⟩,
   fun ⟨hCF, hRed⟩ =>
     isFeasible_of_isCrossFree_of_chainRedundancy_nonneg hS hDualExists hProper hΔ hΔ_eq hU hCF hRed⟩
end GraphMinor.GM06
end
section
namespace GraphMinor.GM06
open Set Function Topology Metric unitInterval Complex GraphMinor.Surface GraphMinor.GM11

variable {S : Type} [TopologicalSpace S] [T2Space S]
theorem region_of_deleteEdge_sdiff (hS : IsClosedDiscSpace S) {Γ : Drawing S}
    (_hprop : Γ.IsProper) {e : Set S} (he : e ∈ Γ.E) {p : S} (hp : p ∈ e) :
    let r₀' := connectedComponentIn (univ \ (Γ.deleteEdge e).U) p
    r₀' ∈ (Γ.deleteEdge e).R ∧ e ⊆ r₀' ∧
    ∀ r' ∈ (Γ.deleteEdge e).R, r' ≠ r₀' → r' ∈ Γ.R ∧ Disjoint e (closure r') := by
  have : LocallyPathConnectedSpace S := locallyPathConnectedSpace_of_isClosedDiscSpace hS
  dsimp only
  set Γ' := Γ.deleteEdge e
  set r₀' := connectedComponentIn (univ \ Γ'.U) p
  have hUe : Γ'.U = Γ.U \ e := deleteEdge_U Γ he
  have hp_compl : p ∈ univ \ Γ'.U := by
    rw [hUe]
    exact ⟨mem_univ p, fun h => h.2 hp⟩
  have hr₀' : r₀' ∈ Γ'.R := ⟨p, hp_compl, rfl⟩
  have he_conn : IsPreconnected e := he.2.2.1.isConnected.isPreconnected
  have he_sub_compl : e ⊆ univ \ Γ'.U := by
    rw [hUe]
    exact fun x hx => ⟨mem_univ x, fun h => h.2 hx⟩
  have he_r₀' : e ⊆ r₀' :=
    he_conn.subset_connectedComponentIn hp he_sub_compl
  refine ⟨hr₀', he_r₀', fun r' hr' hne => ?_⟩
  have hdisj_r₀' : Disjoint r' r₀' := by
    refine disjoint_left.mpr fun x hxr' hxr₀' => hne ?_
    exact region_eq_of_mem hr' hr₀' hxr' hxr₀'
  have hdisj_e : Disjoint r' e := hdisj_r₀'.mono_right he_r₀'
  have hdisj_cl : Disjoint e (closure r') := by
    refine disjoint_left.mpr fun x hxe hxcl => ?_
    obtain ⟨y, hyr₀', hyr'⟩ :=
      mem_closure_iff.mp hxcl r₀' (region_isOpen hr₀') (he_r₀' hxe)
    exact disjoint_left.mp hdisj_r₀' hyr' hyr₀'
  have hr'_sub : r' ⊆ univ \ Γ.U := by
    intro x hx
    have hx' : x ∉ Γ'.U := region_subset hr' hx
    rw [hUe] at hx'
    exact ⟨mem_univ x, fun hxU => hx' ⟨hxU, disjoint_left.mp hdisj_e hx⟩⟩
  obtain ⟨x₀, hx₀⟩ := region_nonempty hr'
  have hr'_mem : r' ∈ Γ.R := by
    refine (mem_R_iff Γ).mpr ⟨x₀, (hr'_sub hx₀).2, subset_antisymm ?_ ?_⟩
    · exact (region_isPreconnected hr').subset_connectedComponentIn hx₀ hr'_sub
    · have hsub := deleteEdge_isSubdrawing Γ e
      have h_sub_r' : connectedComponentIn (univ \ Γ.U) x₀ ⊆
          connectedComponentIn (univ \ Γ'.U) x₀ :=
        isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn (hr'_sub hx₀))
          (fun y hy => ⟨mem_univ y, fun hyU' =>
            (connectedComponentIn_subset _ _ hy).2 (hsub.U_subset hyU')⟩)
      obtain ⟨z, -, rfl⟩ := (mem_R_iff Γ').mp hr'
      rwa [connectedComponentIn_eq hx₀]
  exact ⟨hr'_mem, hdisj_cl⟩
theorem exists_deleteEdge_R_sdiff_eq (hS : IsClosedDiscSpace S) {Γ : Drawing S}
    (hprop : Γ.IsProper) {e : Set S} (he : e ∈ Γ.E) :
    ∃ r₀' ∈ (Γ.deleteEdge e).R, ∃ r₁ ∈ Γ.R, ∃ r₂ ∈ Γ.R,
      e ⊆ r₀' ∧ e ⊆ closure r₁ ∧ e ⊆ closure r₂ ∧
      (∀ r ∈ Γ.R, e ⊆ closure r → r = r₁ ∨ r = r₂) ∧
      (Γ.deleteEdge e).R \ {r₀'} = Γ.R \ {r₁, r₂} := by
  have : LocallyPathConnectedSpace S := locallyPathConnectedSpace_of_isClosedDiscSpace hS
  obtain ⟨p, hp⟩ := he.1
  obtain ⟨hr₀', he_r₀', hother⟩ := region_of_deleteEdge_sdiff hS hprop he hp
  set Γ' := Γ.deleteEdge e
  set r₀' := connectedComponentIn (univ \ Γ'.U) p
  obtain ⟨W, A₁, A₂, hW, hpW, -, hsub, c₁, c₂, d₁, d₂, cl₁, cl₂⟩ :=
    disc_exists_edge_sides hS Γ hprop he hp
  have hA₁_ne : A₁.Nonempty := by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    have := cl₁ ⟨hp, hpW⟩
    rw [hcon, closure_empty] at this
    exact this
  have hA₂_ne : A₂.Nonempty := by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    have := cl₂ ⟨hp, hpW⟩
    rw [hcon, closure_empty] at this
    exact this
  obtain ⟨x₁, hx₁⟩ := hA₁_ne
  obtain ⟨x₂, hx₂⟩ := hA₂_ne
  obtain ⟨r₁, hr₁, hxr₁⟩ := exists_region_of_notMem (disjoint_left.mp d₁ hx₁)
  obtain ⟨r₂, hr₂, hxr₂⟩ := exists_region_of_notMem (disjoint_left.mp d₂ hx₂)
  have hA₁_r₁ : A₁ ⊆ r₁ := subset_region hr₁ c₁ d₁ hx₁ hxr₁
  have hA₂_r₂ : A₂ ⊆ r₂ := subset_region hr₂ c₂ d₂ hx₂ hxr₂
  have hi₁ : e ⊆ closure r₁ :=
    disc_edge_subset_closure_of_incident hS hprop he hr₁
      ⟨p, hp, closure_mono hA₁_r₁ (cl₁ ⟨hp, hpW⟩)⟩
  have hi₂ : e ⊆ closure r₂ :=
    disc_edge_subset_closure_of_incident hS hprop he hr₂
      ⟨p, hp, closure_mono hA₂_r₂ (cl₂ ⟨hp, hpW⟩)⟩
  have hall_inc : ∀ r ∈ Γ.R, e ⊆ closure r → r = r₁ ∨ r = r₂ := by
    intro r hr hi
    obtain ⟨x, hxW, hxr⟩ := mem_closure_iff.mp (hi hp) W hW hpW
    rcases hsub ⟨hxW, region_subset hr hxr⟩ with hx | hx
    · exact Or.inl (region_eq_of_mem hr hr₁ hxr (hA₁_r₁ hx))
    · exact Or.inr (region_eq_of_mem hr hr₂ hxr (hA₂_r₂ hx))
  refine ⟨r₀', hr₀', r₁, hr₁, r₂, hr₂, he_r₀', hi₁, hi₂, hall_inc, ?_⟩
  ext r
  simp only [mem_sdiff, mem_singleton_iff, mem_insert_iff, not_or]
  constructor
  · rintro ⟨hr', hne⟩
    obtain ⟨hr, hdisj⟩ := hother r hr' hne
    refine ⟨hr, ?_, ?_⟩
    · rintro rfl
      exact disjoint_left.mp hdisj hp (hi₁ hp)
    · rintro rfl
      exact disjoint_left.mp hdisj hp (hi₂ hp)
  · rintro ⟨hr, hne₁, hne₂⟩
    rcases disc_edge_incident_or_disjoint hS hprop he hr with hinc | hdisj
    · rcases hall_inc r hr hinc with rfl | rfl
      · exact (hne₁ rfl).elim
      · exact (hne₂ rfl).elim
    · refine ⟨region_deleteEdge_of_not_incident he hr hdisj, ?_⟩
      rintro rfl
      exact region_subset hr (he_r₀' hp) (he.2.1 hp).1
theorem deleteEdge_R_ncard_le (hS : IsClosedDiscSpace S) {Γ : Drawing S}
    (hprop : Γ.IsProper) {e : Set S} (he : e ∈ Γ.E) :
    Γ.R.ncard ≤ (Γ.deleteEdge e).R.ncard + 1 := by
  obtain ⟨r₀', hr₀', r₁, hr₁, r₂, hr₂, -, -, -, -, hdiff⟩ :=
    exists_deleteEdge_R_sdiff_eq hS hprop he
  have hfin : Γ.R.Finite := disc_finite_R hS Γ hprop
  have hfin' : (Γ.deleteEdge e).R.Finite :=
    disc_finite_R hS (Γ.deleteEdge e) (deleteEdge_isProper hprop e)
  have h₁ : ((Γ.deleteEdge e).R \ {r₀'}).ncard + 1 = (Γ.deleteEdge e).R.ncard :=
    ncard_sdiff_singleton_add_one hr₀' hfin'
  have hsub : Γ.R ⊆ insert r₁ (insert r₂ (Γ.R \ {r₁, r₂})) := by
    intro r hr
    by_cases h1 : r = r₁
    · exact Or.inl h1
    · by_cases h2 : r = r₂
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr ⟨hr, fun h => h.elim h1 h2⟩)
  have h₂ : Γ.R.ncard ≤ (insert r₁ (insert r₂ (Γ.R \ {r₁, r₂}))).ncard :=
    ncard_le_ncard hsub (((hfin.subset sdiff_subset).insert r₂).insert r₁)
  have h₃ : (insert r₁ (insert r₂ (Γ.R \ {r₁, r₂}))).ncard ≤
      (insert r₂ (Γ.R \ {r₁, r₂})).ncard + 1 := ncard_insert_le _ _
  have h₄ : (insert r₂ (Γ.R \ {r₁, r₂})).ncard ≤ (Γ.R \ {r₁, r₂}).ncard + 1 :=
    ncard_insert_le _ _
  have h₅ : (Γ.R \ {r₁, r₂}).ncard = ((Γ.deleteEdge e).R \ {r₀'}).ncard :=
    congrArg Set.ncard hdiff.symm
  omega
theorem deleteEdge_R_ncard_eq_add_one_of_two_regions (hS : IsClosedDiscSpace S) {Γ : Drawing S}
    (hprop : Γ.IsProper) {e ra rb : Set S} (he : e ∈ Γ.E)
    (hra : ra ∈ Γ.R) (hrb : rb ∈ Γ.R) (hne : ra ≠ rb)
    (hia : e ⊆ closure ra) (hib : e ⊆ closure rb) :
    Γ.R.ncard = (Γ.deleteEdge e).R.ncard + 1 := by
  obtain ⟨r₀', hr₀', r₁, hr₁, r₂, hr₂, -, _, _, hall, hdiff⟩ :=
    exists_deleteEdge_R_sdiff_eq hS hprop he
  have hfin : Γ.R.Finite := disc_finite_R hS Γ hprop
  have hfin' : (Γ.deleteEdge e).R.Finite :=
    disc_finite_R hS (Γ.deleteEdge e) (deleteEdge_isProper hprop e)
  have h₁ : ((Γ.deleteEdge e).R \ {r₀'}).ncard + 1 = (Γ.deleteEdge e).R.ncard :=
    ncard_sdiff_singleton_add_one hr₀' hfin'
  have hr₁₂_ne : r₁ ≠ r₂ := by
    intro heq
    subst heq
    have ha1 : ra = r₁ := (hall ra hra hia).elim id id
    have hb1 : rb = r₁ := (hall rb hrb hib).elim id id
    exact hne (ha1.trans hb1.symm)
  have h₂ : (Γ.R \ {r₁, r₂}).ncard + 2 = Γ.R.ncard := by
    have h_eq : Γ.R \ {r₁, r₂} = (Γ.R \ {r₂}) \ {r₁} := by
      ext r
      simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]
      tauto
    have hr₁_mem : r₁ ∈ Γ.R \ {r₂} := ⟨hr₁, hr₁₂_ne⟩
    have ha := ncard_sdiff_singleton_add_one hr₁_mem (hfin.subset sdiff_subset)
    have hb := ncard_sdiff_singleton_add_one hr₂ hfin
    rw [h_eq]
    omega
  rw [hdiff] at h₁
  omega
omit [T2Space S] in
theorem isPreconnected_sdiff_bd_of_isOpen (hS : IsClosedDiscSpace S) {O : Set S}
    (hO : IsOpen O) (hOc : IsPreconnected O) : IsPreconnected (O \ bd S) := by
  intro U V hU hV hcov ⟨a, haO, haU⟩ ⟨b, hbO, hbV⟩
  by_contra hdisj
  rw [not_nonempty_iff_eq_empty] at hdisj
  have hlocal : ∀ x ∈ O, ∃ Z : Set S, IsOpen Z ∧ x ∈ Z ∧ Z ⊆ O ∧ IsPreconnected (Z \ bd S) := by
    intro x hx
    obtain ⟨φ⟩ := hS
    have hbd_img := image_bd_homeomorph φ
    rw [bd_closedUnitDisc] at hbd_img
    let c : ClosedUnitDisc := φ.symm x
    have hc_in : c ∈ φ ⁻¹' O := by
      show φ c ∈ O
      rw [φ.apply_symm_apply]
      exact hx
    have hP_open : IsOpen (φ ⁻¹' O) := hO.preimage φ.continuous
    rw [isOpen_induced_iff] at hP_open
    obtain ⟨W, hW_open, hW_eq⟩ := hP_open
    have hcW : c.1 ∈ W := by
      have : c ∈ Subtype.val ⁻¹' W := by rwa [hW_eq]
      exact this
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW_open c.1 hcW
    let B : Set ClosedUnitDisc := Subtype.val ⁻¹' Metric.ball c.1 δ
    have hB_open : IsOpen B := Metric.isOpen_ball.preimage continuous_subtype_val
    let U_open : Set EuclideanPlane := Metric.ball c.1 δ ∩ OpenUnitDisc
    have hU_sub : U_open ⊆ ClosedUnitDisc :=
      fun y hy => Metric.ball_subset_closedBall hy.2
    let B_int : Set ClosedUnitDisc := Subtype.val ⁻¹' U_open
    have hB_int_conn : IsPreconnected B_int := by
      refine (IsInducing.subtypeVal :
        IsInducing (Subtype.val : ClosedUnitDisc → EuclideanPlane)).isPreconnected_image.mp ?_
      rw [Subtype.image_preimage_coe, inter_eq_right.mpr hU_sub]
      exact ((convex_ball _ _).inter convex_openUnitDisc).isPreconnected
    have hZ_diff : (φ '' B) \ bd S = φ '' B_int := by
      ext q
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hq_bd⟩
        refine ⟨y, ⟨hy, ?_⟩, rfl⟩
        have hle : ‖y.1‖ ≤ 1 := mem_closedBall_zero_iff.mp y.2
        have hne : ‖y.1‖ ≠ 1 := by
          intro h1
          apply hq_bd
          rw [← hbd_img]
          exact ⟨y, by simpa [UnitCircle] using h1, rfl⟩
        simpa [OpenUnitDisc] using lt_of_le_of_ne hle hne
      · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
        refine ⟨⟨y, hy1, rfl⟩, ?_⟩
        rw [← hbd_img]
        rintro ⟨z, hz, hφz⟩
        have hzy : z = y := φ.injective hφz
        subst hzy
        have h1 : ‖z.1‖ < 1 := by simpa [OpenUnitDisc] using hy2
        have h2 : ‖z.1‖ = 1 := by simpa [UnitCircle] using hz
        linarith
    refine ⟨φ '' B, φ.isOpenMap _ hB_open, ⟨c, Metric.mem_ball_self hδ, φ.apply_symm_apply x⟩,
      ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      have hyW : y.1 ∈ W := hball hy
      have hyP : y ∈ φ ⁻¹' O := by rw [← hW_eq]; exact hyW
      exact hyP
    · rw [hZ_diff]
      exact hB_int_conn.image _ φ.continuous.continuousOn
  let U' : Set S := {x ∈ O | ∃ Z, IsOpen Z ∧ x ∈ Z ∧ Z ⊆ O ∧ Z \ bd S ⊆ U}
  let V' : Set S := {x ∈ O | ∃ Z, IsOpen Z ∧ x ∈ Z ∧ Z ⊆ O ∧ Z \ bd S ⊆ V}
  have hU'_open : IsOpen U' := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨_, Z, hZ, hxZ, hZO, hZU⟩
    filter_upwards [hZ.mem_nhds hxZ] with y hy
    exact ⟨hZO hy, Z, hZ, hy, hZO, hZU⟩
  have hV'_open : IsOpen V' := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨_, Z, hZ, hxZ, hZO, hZV⟩
    filter_upwards [hZ.mem_nhds hxZ] with y hy
    exact ⟨hZO hy, Z, hZ, hy, hZO, hZV⟩
  have hO_cov : O ⊆ U' ∪ V' := by
    intro x hx
    obtain ⟨Z, hZ, hxZ, hZO, hZ_conn⟩ := hlocal x hx
    have hZ_sub : Z \ bd S ⊆ U ∪ V := fun y hy => hcov ⟨hZO hy.1, hy.2⟩
    by_cases hZU : Z \ bd S ⊆ U
    · exact Or.inl ⟨hx, Z, hZ, hxZ, hZO, hZU⟩
    · refine Or.inr ⟨hx, Z, hZ, hxZ, hZO, fun y hy => ?_⟩
      rcases hZ_sub hy with hyU | hyV
      · obtain ⟨z, hzZ, hzU⟩ := not_subset.mp hZU
        have hzV : z ∈ V := (hZ_sub hzZ).resolve_left hzU
        obtain ⟨w, hwZ, hwUV⟩ := hZ_conn U V hU hV hZ_sub ⟨y, hy, hyU⟩ ⟨z, hzZ, hzV⟩
        have hw_in : w ∈ (O \ bd S) ∩ (U ∩ V) := ⟨⟨hZO hwZ.1, hwZ.2⟩, hwUV⟩
        rw [hdisj] at hw_in
        exact hw_in.elim
      · exact hyV
  have hbd_cl : IsClosed (bd S) := isClosed_bd_of_isClosedDiscSpace hS
  have ha_U' : a ∈ O ∩ U' := by
    refine ⟨haO.1, haO.1, (O \ bd S) ∩ U, (hO.sdiff hbd_cl).inter hU, ⟨haO, haU⟩,
      fun y hy => hy.1.1, fun y hy => hy.1.2⟩
  have hb_V' : b ∈ O ∩ V' := by
    refine ⟨hbO.1, hbO.1, (O \ bd S) ∩ V, (hO.sdiff hbd_cl).inter hV, ⟨hbO, hbV⟩,
      fun y hy => hy.1.1, fun y hy => hy.1.2⟩
  obtain ⟨x, hxO, ⟨_, Z₁, hZ₁, hxZ₁, hZ₁O, hZ₁U⟩, ⟨_, Z₂, hZ₂, hxZ₂, _, hZ₂V⟩⟩ :=
    hOc U' V' hU'_open hV'_open hO_cov ⟨a, ha_U'⟩ ⟨b, hb_V'⟩
  obtain ⟨y, ⟨hy1, hy2⟩, hy_bd⟩ :=
    open_sdiff_bd_nonempty hS (hZ₁.inter hZ₂) ⟨x, hxZ₁, hxZ₂⟩
  have hy_in : y ∈ (O \ bd S) ∩ (U ∩ V) :=
    ⟨⟨hZ₁O hy1, hy_bd⟩, hZ₁U ⟨hy1, hy_bd⟩, hZ₂V ⟨hy2, hy_bd⟩⟩
  rw [hdisj] at hy_in
  exact hy_in
omit [T2Space S] in
theorem mem_connectedComponentIn_sdiff_bd_of_region (hS : IsClosedDiscSpace S) {Γ : Drawing S}
    {r : Set S} (hr : r ∈ Γ.R) {a b : S} (ha : a ∈ r \ bd S) (hb : b ∈ r \ bd S) :
    b ∈ connectedComponentIn ((univ \ bd S) \ Γ.U) a := by
  have : LocallyPathConnectedSpace S := locallyPathConnectedSpace_of_isClosedDiscSpace hS
  have hconn : IsPreconnected (r \ bd S) :=
    isPreconnected_sdiff_bd_of_isOpen hS (region_isOpen hr) (region_isPreconnected hr)
  refine hconn.subset_connectedComponentIn ha ?_ hb
  intro x hx
  exact ⟨⟨mem_univ x, hx.2⟩, region_subset hr hx.1⟩
theorem not_mem_connectedComponentIn_of_chart_loop {φ : ℂ → ℂ} {K_out : Set ℂ}
    (hφc : ContinuousOn φ (closedBall (0 : ℂ) 1)) (hφi : InjOn φ (closedBall (0 : ℂ) 1))
    (hK_comp : IsCompact K_out) (hK_pre : IsPreconnected K_out)
    (hK_disj : Disjoint K_out (φ '' ball (0 : ℂ) 1))
    (hm1 : φ (-1) ∈ K_out) (hp1 : φ 1 ∈ K_out) :
    let K_in := φ '' {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ z.im = 0}
    φ (-Complex.I / 2) ∉ connectedComponentIn (K_in ∪ K_out)ᶜ (φ (Complex.I / 2)) := by
  intro K_in hab
  let p_pos : ℂ := φ (Complex.I / 2)
  let p_neg : ℂ := φ (-Complex.I / 2)
  have hI2_ball : (Complex.I / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, norm_I, RCLike.norm_ofNat]
    norm_num
  have hmI2_ball : (-Complex.I / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, norm_neg, norm_I, RCLike.norm_ofNat]
    norm_num
  have hI2_cb : (Complex.I / 2 : ℂ) ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hI2_ball
  have hmI2_cb : (-Complex.I / 2 : ℂ) ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hmI2_ball
  have h1_cb : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hm1_cb : (-1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hp_not_Kin : p_pos ∉ K_in := by
    rintro ⟨z, ⟨hz, hzim⟩, hz_eq⟩
    have := hφi hz hI2_cb hz_eq
    subst this
    simp at hzim
  have hm_not_Kin : p_neg ∉ K_in := by
    rintro ⟨z, ⟨hz, hzim⟩, hz_eq⟩
    have := hφi hz hmI2_cb hz_eq
    subst this
    simp at hzim
  have hp_not_Kout : p_pos ∉ K_out :=
    fun h => disjoint_left.mp hK_disj h ⟨Complex.I / 2, hI2_ball, rfl⟩
  have hm_not_Kout : p_neg ∉ K_out :=
    fun h => disjoint_left.mp hK_disj h ⟨-Complex.I / 2, hmI2_ball, rfl⟩
  have hKin_comp : IsCompact K_in := by
    have hcl : IsClosed {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ z.im = 0} :=
      isClosed_closedBall.inter (isClosed_eq Complex.continuous_im continuous_const)
    exact ( (isCompact_closedBall (0 : ℂ) 1).inter_right
      (isClosed_eq Complex.continuous_im continuous_const) ).image_of_continuousOn
      (hφc.mono fun _ h => h.1)
  have hlog₁ : HasLogOn (K_in ∪ K_out) (fun z => (z - p_neg) / (z - p_pos)) :=
    hasLogOn_div_of_same_component (hKin_comp.union hK_comp).isClosed
      (fun h => h.elim hp_not_Kin hp_not_Kout) hab
  let R₀ : Set ℂ := {z : ℂ | z ∈ sphere (0 : ℂ) 1 ∧ 0 ≤ z.im}
  let R_pos : Set ℂ := φ '' R₀
  have hR₀_sub : R₀ ⊆ closedBall (0 : ℂ) 1 := fun z hz => sphere_subset_closedBall hz.1
  have hR₀_comp : IsCompact R₀ :=
    (isCompact_sphere (0 : ℂ) 1).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hR_comp : IsCompact R_pos := hR₀_comp.image_of_continuousOn (hφc.mono hR₀_sub)
  have hR_disj : Disjoint R_pos (φ '' ball (0 : ℂ) 1) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    have heq := hφi (hR₀_sub hz) (ball_subset_closedBall hw) hwz.symm
    subst heq
    have h1 : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz.1
    have h2 : ‖z‖ < 1 := mem_ball_zero_iff.mp hw
    linarith
  have hp_not_R : p_pos ∉ R_pos :=
    fun h => disjoint_left.mp hR_disj h ⟨Complex.I / 2, hI2_ball, rfl⟩
  have hm_not_R : p_neg ∉ R_pos :=
    fun h => disjoint_left.mp hR_disj h ⟨-Complex.I / 2, hmI2_ball, rfl⟩
  have hab_R : p_neg ∈ connectedComponentIn (K_out ∪ R_pos)ᶜ p_pos := by
    let seg : Set ℂ := segment ℝ (Complex.I / 2 : ℂ) (-Complex.I / 2)
    have hseg_ball : seg ⊆ ball (0 : ℂ) 1 :=
      (convex_ball (0 : ℂ) 1).segment_subset hI2_ball hmI2_ball
    have hseg_pre : IsPreconnected (φ '' seg) :=
      (convex_segment (Complex.I / 2 : ℂ) (-Complex.I / 2)).isPreconnected.image φ
        (hφc.mono (hseg_ball.trans ball_subset_closedBall))
    have hseg_sub : φ '' seg ⊆ (K_out ∪ R_pos)ᶜ := by
      rintro _ ⟨z, hz, rfl⟩
      rintro (hK | hR)
      · exact disjoint_left.mp hK_disj hK ⟨z, hseg_ball hz, rfl⟩
      · exact disjoint_left.mp hR_disj hR ⟨z, hseg_ball hz, rfl⟩
    exact hseg_pre.subset_connectedComponentIn
      ⟨Complex.I / 2, left_mem_segment ℝ _ _, rfl⟩ hseg_sub ⟨-Complex.I / 2, right_mem_segment ℝ _ _, rfl⟩
  have hlog₂ : HasLogOn (K_out ∪ R_pos) (fun z => (z - p_neg) / (z - p_pos)) :=
    hasLogOn_div_of_same_component (hK_comp.union hR_comp).isClosed
      (fun h => h.elim hp_not_Kout hp_not_R) hab_R
  obtain ⟨g₁, hg₁c, hg₁⟩ := hlog₁
  obtain ⟨g₂, hg₂c, hg₂⟩ := hlog₂
  dsimp only at hg₁ hg₂
  have hnz : ∀ x ∈ K_out, (x - p_neg) / (x - p_pos) ≠ 0 := by
    intro x hx
    rw [hg₂ x (Or.inl hx)]
    exact exp_ne_zero _
  have hexp : ∀ x ∈ K_out, exp (g₁ x - g₂ x) = 1 := by
    intro x hx
    rw [exp_sub, ← hg₁ x (Or.inr hx), ← hg₂ x (Or.inl hx)]
    exact div_self (hnz x hx)
  have hconstant : ∀ x ∈ K_out, g₁ x - g₂ x = g₁ (φ (-1)) - g₂ (φ (-1)) := fun x hx =>
    eq_of_exp_eq_one hK_pre
      ((hg₁c.mono subset_union_right).sub (hg₂c.mono subset_union_left)) hexp hx hm1
  set c := g₁ (φ (-1)) - g₂ (φ (-1))
  have hc_exp : exp c = 1 := hexp (φ (-1)) hm1
  have hKin_R_inter : K_in ∩ R_pos ⊆ K_out := by
    rintro _ ⟨⟨z, ⟨hz, hzim⟩, rfl⟩, ⟨w, ⟨hw, _⟩, hwz⟩⟩
    have heq := hφi hz (sphere_subset_closedBall hw) hwz.symm
    subst heq
    have hnorm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hw
    have hre_sq : z.re ^ 2 = 1 := by
      have hsq := Complex.sq_norm z
      rw [hnorm, one_pow, Complex.normSq_apply, hzim] at hsq
      linarith
    rcases sq_eq_one_iff.mp hre_sq with hre | hre
    · have hz1 : z = 1 := Complex.ext (by simpa using hre) (by simpa using hzim)
      rw [hz1]
      exact hp1
    · have hzm1 : z = -1 := Complex.ext (by simpa using hre) (by simpa using hzim)
      rw [hzm1]
      exact hm1
  have hlogF : HasLogOn (K_in ∪ R_pos) (fun z => (z - p_neg) / (z - p_pos)) := by
    refine hasLogOn_union (gA := g₁) (gB := fun z => g₂ z + c)
      hKin_comp.isClosed hR_comp.isClosed
      (hg₁c.mono subset_union_left) ((hg₂c.mono subset_union_right).add continuousOn_const)
      (fun z hz => hg₁ z (Or.inl hz))
      (fun z hz => by rw [exp_add, hc_exp, mul_one]; exact hg₂ z (Or.inr hz))
      fun z hz => ?_
    have := hconstant z (hKin_R_inter hz)
    dsimp [c]
    linear_combination this
  let U₀ : Set ℂ := {z : ℂ | z ∈ ball (0 : ℂ) 1 ∧ 0 < z.im}
  have hU₀_open : IsOpen U₀ :=
    isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hU₀_sub : U₀ ⊆ closedBall (0 : ℂ) 1 := fun z hz => ball_subset_closedBall hz.1
  let U : Set ℂ := φ '' U₀
  have hU_open : IsOpen U :=
    isOpen_image_of_injOn hU₀_open (hφc.mono hU₀_sub) (hφi.mono hU₀_sub)
  let D₀ : Set ℂ := {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ 0 ≤ z.im}
  have hD₀_comp : IsCompact D₀ :=
    (isCompact_closedBall (0 : ℂ) 1).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hD_comp : IsCompact (φ '' D₀) :=
    hD₀_comp.image_of_continuousOn (hφc.mono fun _ h => h.1)
  have hU_bdd : Bornology.IsBounded U :=
    hD_comp.isBounded.subset (image_mono fun z hz => ⟨ball_subset_closedBall hz.1, hz.2.le⟩)
  have hp_in_U : p_pos ∈ U := ⟨Complex.I / 2, ⟨hI2_ball, by simp⟩, rfl⟩
  have hcl_U_sub : closure U ⊆ φ '' D₀ :=
    hD_comp.isClosed.closure_subset_iff.mpr
      (image_mono fun z hz => ⟨ball_subset_closedBall hz.1, hz.2.le⟩)
  have hm_not_clU : p_neg ∉ closure U := by
    intro hcl
    obtain ⟨z, hz, hzeq⟩ := hcl_U_sub hcl
    have heq := hφi hz.1 hmI2_cb hzeq
    subst heq
    have : (0 : ℝ) ≤ (-Complex.I / 2 : ℂ).im := hz.2
    simp at this
    linarith
  have hfront_sub : frontier U ⊆ K_in ∪ R_pos := by
    rw [hU_open.frontier_eq]
    rintro w ⟨hw_cl, hw_not_U⟩
    obtain ⟨z, ⟨hz_cb, hz_im⟩, rfl⟩ := hcl_U_sub hw_cl
    rcases eq_or_lt_of_le hz_im with hzim0 | hzim_pos
    · exact Or.inl ⟨z, ⟨hz_cb, hzim0.symm⟩, rfl⟩
    · have hznorm : ‖z‖ = 1 := by
        have hle : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz_cb
        refine le_antisymm hle (not_lt.mp fun hlt => hw_not_U ?_)
        exact ⟨z, ⟨mem_ball_zero_iff.mpr hlt, hzim_pos⟩, rfl⟩
      exact Or.inr ⟨z, ⟨mem_sphere_zero_iff_norm.mpr hznorm, hz_im⟩, rfl⟩
  have hlog_inv : HasLogOn (frontier U) (fun z => (z - p_pos) ^ (1 : ℤ) / (z - p_neg)) := by
    refine ((hlogF.mono hfront_sub).inv).congr fun z _ => ?_
    simp [inv_div]
  have hne_clU : ∀ z ∈ closure U, z - p_neg ≠ 0 :=
    fun z hz h => hm_not_clU (sub_eq_zero.mp h ▸ hz)
  exact one_ne_zero (eq_zero_of_hasLogOn_frontier hU_open hU_bdd hp_in_U
    (continuousOn_id.sub continuousOn_const) hne_clU hlog_inv)
theorem deleteEdge_R_ncard_eq_add_one_of_ends_connected (hS : IsClosedDiscSpace S)
    {Γ : Drawing S} (hΓ : Γ.IsProper) {e : Set S} (he : e ∈ Γ.E) {u v : S}
    (hlink : Γ.toGraph.IsLink e u v) {C₀ : Set S}
    (hC₀_comp : IsCompact C₀) (hC₀_pre : IsPreconnected C₀)
    (hC₀_sub : C₀ ⊆ (Γ.deleteEdge e).U ∪ bd S) (hu : u ∈ C₀) (hv : v ∈ C₀) :
    Γ.R.ncard = (Γ.deleteEdge e).R.ncard + 1 := by
  obtain ⟨γ, hγc, hγ0, hγ1, hγi, hγ_open, hγ_cl, hlink_γ⟩ := exists_edge_param_isLink Γ he
  have hpair : ({γ 0, γ 1} : Set S) = {u, v} := hlink_γ.2.2.2.symm.trans hlink.2.2.2
  have hγ0_C₀ : γ 0 ∈ C₀ := by
    have : γ 0 ∈ ({u, v} : Set S) := hpair ▸ mem_insert (γ 0) {γ 1}
    rcases this with rfl | rfl <;> assumption
  have hγ1_C₀ : γ 1 ∈ C₀ := by
    have : γ 1 ∈ ({u, v} : Set S) := hpair ▸ mem_insert_of_mem (γ 0) rfl
    rcases this with rfl | rfl <;> assumption
  let t₀ : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have ht₀ : t₀ ∈ Ioo (0 : I) 1 :=
    ⟨Subtype.mk_lt_mk.mpr (by norm_num), Subtype.mk_lt_mk.mpr (by norm_num)⟩
  obtain ⟨G, a, b, hGc, hGi, ha, hab, hb1, hb, hG0, hG_sub, hG_inter, _, hG_arc, hG_ends⟩ :=
    disc_exists_edge_chart hS Γ hΓ he hγc hγ0 hγ1 hγi hγ_open ht₀ ht₀.1 ht₀.2
      isOpen_univ (mem_univ _)
  let C_left : Set S := γ '' Icc 0 a
  let C_right : Set S := γ '' Icc b 1
  have hC_left_comp : IsCompact C_left := isCompact_Icc.image hγc
  have hC_right_comp : IsCompact C_right := isCompact_Icc.image hγc
  have hC_left_pre : IsPreconnected C_left := isPreconnected_Icc.image γ hγc.continuousOn
  have hC_right_pre : IsPreconnected C_right := isPreconnected_Icc.image γ hγc.continuousOn
  have hu_left : γ 0 ∈ C_left := ⟨0, ⟨le_rfl, unitInterval.nonneg a⟩, rfl⟩
  have hv_right : γ 1 ∈ C_right := ⟨1, ⟨unitInterval.le_one b, le_rfl⟩, rfl⟩
  have hγa_left : γ a ∈ C_left := ⟨a, ⟨unitInterval.nonneg a, le_rfl⟩, rfl⟩
  have hγb_right : γ b ∈ C_right := ⟨b, ⟨le_rfl, unitInterval.le_one b⟩, rfl⟩
  let C_loop : Set S := (C_left ∪ C₀) ∪ C_right
  have hCloop_comp : IsCompact C_loop := (hC_left_comp.union hC₀_comp).union hC_right_comp
  have hCloop_pre : IsPreconnected C_loop :=
    (hC_left_pre.union (γ 0) hu_left hγ0_C₀ hC₀_pre).union (γ 1)
      (Or.inr hγ1_C₀) hv_right hC_right_pre
  have hcl_sub_U : closure e ⊆ Γ.U :=
    Γ.isClosed_U.closure_subset_iff.mpr (he.2.1.trans sdiff_subset)
  have hCloop_sub : C_loop ⊆ Γ.U ∪ bd S := by
    have hleft_sub : C_left ⊆ Γ.U ∪ bd S :=
      (image_subset_range γ _).trans (hγ_cl.symm.subset.trans (hcl_sub_U.trans subset_union_left))
    have hright_sub : C_right ⊆ Γ.U ∪ bd S :=
      (image_subset_range γ _).trans (hγ_cl.symm.subset.trans (hcl_sub_U.trans subset_union_left))
    have hC₀_sub' : C₀ ⊆ Γ.U ∪ bd S :=
      hC₀_sub.trans (union_subset_union_left _ (deleteEdge_isSubdrawing Γ e).U_subset)
    exact union_subset (union_subset hleft_sub hC₀_sub') hright_sub
  have hm1_in : G (-1) ∈ C_loop := by
    rcases hG_ends with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]; exact Or.inl (Or.inl hγa_left)
    · rw [h1]; exact Or.inr hγb_right
  have hp1_in : G 1 ∈ C_loop := by
    rcases hG_ends with ⟨_, h2⟩ | ⟨_, h2⟩
    · rw [h2]; exact Or.inr hγb_right
    · rw [h2]; exact Or.inl (Or.inl hγa_left)
  have hdisj_e_delU : Disjoint e (Γ.deleteEdge e).U := by
    rw [deleteEdge_U Γ he]
    exact disjoint_sdiff_self_right
  have hCloop_disj : Disjoint C_loop (G '' ball (0 : ℂ) 1) := by
    refine disjoint_left.mpr ?_
    rintro x hx ⟨z, hz_ball, rfl⟩
    have hz_cb : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz_ball
    have hGz_not_bd : G z ∉ bd S := (hG_sub ⟨z, hz_cb, rfl⟩).2
    have hGz_U : G z ∈ Γ.U := (hCloop_sub hx).resolve_right hGz_not_bd
    have hzim : z.im = 0 := (hG_inter z hz_cb).mp hGz_U
    have hGz_ab : G z ∈ γ '' Icc a b := hG_arc ▸ ⟨z, ⟨hz_cb, hzim⟩, rfl⟩
    obtain ⟨t₂, ht₂, hgt₂⟩ := hGz_ab
    have ht₂_ioo : t₂ ∈ Ioo (0 : I) 1 := ⟨ha.trans_le ht₂.1, ht₂.2.trans_lt hb⟩
    have hGz_e : G z ∈ e := hγ_open ▸ ⟨t₂, ht₂_ioo, hgt₂⟩
    have hGz_not_C₀ : G z ∉ C₀ := fun h => by
      rcases hC₀_sub h with hdel | hbd
      · exact disjoint_left.mp hdisj_e_delU hGz_e hdel
      · exact hGz_not_bd hbd
    have hGz_ends : G z ∈ C_left ∪ C_right := by
      rcases hx with (hx_left | hx_C₀) | hx_right
      · exact Or.inl hx_left
      · exact (hGz_not_C₀ hx_C₀).elim
      · exact Or.inr hx_right
    have hGz_a_or_b : G z = γ a ∨ G z = γ b := by
      rcases hGz_ends with ⟨t₁, ht₁, hgt₁⟩ | ⟨t₁, ht₁, hgt₁⟩
      · have ht₁_ne0 : t₁ ≠ 0 := fun h0 => (he.2.1 hGz_e).2 (hgt₁ ▸ h0 ▸ hγ0)
        have ht₁_ioo : t₁ ∈ Ioo (0 : I) 1 :=
          ⟨unitInterval.pos_iff_ne_zero.mpr ht₁_ne0, ht₁.2.trans_lt (hab.trans ht₀.2)⟩
        have heq := hγi ht₁_ioo ht₂_ioo (hgt₁.trans hgt₂.symm)
        have : t₁ = a := le_antisymm ht₁.2 (heq ▸ ht₂.1)
        exact Or.inl (hgt₁.symm.trans (congrArg γ this))
      · have ht₁_ne1 : t₁ ≠ 1 := fun h1 => (he.2.1 hGz_e).2 (hgt₁ ▸ h1 ▸ hγ1)
        have ht₁_ioo : t₁ ∈ Ioo (0 : I) 1 :=
          ⟨(ht₀.1.trans hb1).trans_le ht₁.1, unitInterval.lt_one_iff_ne_one.mpr ht₁_ne1⟩
        have heq := hγi ht₁_ioo ht₂_ioo (hgt₁.trans hgt₂.symm)
        have : t₁ = b := le_antisymm (heq ▸ ht₂.2) ht₁.1
        exact Or.inr (hgt₁.symm.trans (congrArg γ this))
    have hGz_pm1 : G z = G (-1) ∨ G z = G 1 := by
      rcases hG_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hGz_a_or_b with h | h
      · exact Or.inl (h.trans h1.symm)
      · exact Or.inr (h.trans h2.symm)
      · exact Or.inr (h.trans h2.symm)
      · exact Or.inl (h.trans h1.symm)
    have h1_cb : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    have hm1_cb : (-1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    rcases hGz_pm1 with h | h
    · have := hGi hz_cb hm1_cb h
      subst this
      simp at hz_ball
    · have := hGi hz_cb h1_cb h
      subst this
      simp at hz_ball
  obtain ⟨h, g, hhc, hhi, hh_univ, _, _, _, _, _⟩ := exists_disc_complex_chart hS
  let φ : ℂ → ℂ := h ∘ G
  have hφc : ContinuousOn φ (closedBall (0 : ℂ) 1) := hhc.comp_continuousOn hGc
  have hφi : InjOn φ (closedBall (0 : ℂ) 1) :=
    fun z₁ hz₁ z₂ hz₂ heq => hGi hz₁ hz₂ (hhi heq)
  let K_out : Set ℂ := h '' C_loop
  have hK_comp : IsCompact K_out := hCloop_comp.image hhc
  have hK_pre : IsPreconnected K_out := hCloop_pre.image h hhc.continuousOn
  have hK_disj : Disjoint K_out (φ '' ball (0 : ℂ) 1) := by
    rw [image_comp]
    exact Disjoint.image hCloop_disj hhi.injOn (subset_univ _) (subset_univ _)
  have hm1_K : φ (-1) ∈ K_out := ⟨G (-1), hm1_in, rfl⟩
  have hp1_K : φ 1 ∈ K_out := ⟨G 1, hp1_in, rfl⟩
  have hnot_same :=
    not_mem_connectedComponentIn_of_chart_loop hφc hφi hK_comp hK_pre hK_disj hm1_K hp1_K
  have hI2_ball : (Complex.I / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, norm_I, RCLike.norm_ofNat]
    norm_num
  have hmI2_ball : (-Complex.I / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_div, norm_neg, norm_I, RCLike.norm_ofNat]
    norm_num
  have hG_off_real : ∀ z ∈ closedBall (0 : ℂ) 1, z.im ≠ 0 → G z ∈ (univ \ bd S) \ Γ.U := by
    intro z hz hzim
    exact ⟨hG_sub ⟨z, hz, rfl⟩, fun hxU => hzim ((hG_inter z hz).mp hxU)⟩
  let x_pos : S := G (Complex.I / 2)
  let x_neg : S := G (-Complex.I / 2)
  have hx_pos : x_pos ∈ (univ \ bd S) \ Γ.U :=
    hG_off_real (Complex.I / 2) (ball_subset_closedBall hI2_ball) (by simp)
  have hx_neg : x_neg ∈ (univ \ bd S) \ Γ.U :=
    hG_off_real (-Complex.I / 2) (ball_subset_closedBall hmI2_ball) (by simp)
  let r_pos : Set S := connectedComponentIn (univ \ Γ.U) x_pos
  let r_neg : Set S := connectedComponentIn (univ \ Γ.U) x_neg
  have hr_pos_R : r_pos ∈ Γ.R := ⟨x_pos, ⟨mem_univ _, hx_pos.2⟩, rfl⟩
  have hr_neg_R : r_neg ∈ Γ.R := ⟨x_neg, ⟨mem_univ _, hx_neg.2⟩, rfl⟩
  have hmid_e : γ t₀ ∈ e := hγ_open ▸ ⟨t₀, ht₀, rfl⟩
  have hinc_of_im_ne_zero : ∀ w ∈ ball (0 : ℂ) 1, w.im ≠ 0 →
      (e ∩ closure (connectedComponentIn (univ \ Γ.U) (G w))).Nonempty := by
    intro w hw hwim
    have hw_cb : w ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hw
    refine ⟨G 0, hG0 ▸ hmid_e, ?_⟩
    rw [mem_closure_iff_nhds]
    intro V hV
    have h0_cb : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    have hpre : G ⁻¹' V ∈ 𝓝[closedBall (0 : ℂ) 1] 0 := hGc.continuousWithinAt h0_cb hV
    rw [mem_nhdsWithin_iff] at hpre
    obtain ⟨δ, hδ_pos, hδ⟩ := hpre
    let t : ℝ := min (1 / 2) (δ / 2)
    have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hδ_pos)
    have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have htw_cb : (t : ℂ) * w ∈ closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      have h1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw_cb
      nlinarith
    have htw_ball : (t : ℂ) * w ∈ ball (0 : ℂ) δ := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      have h1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      have h2 : t ≤ δ / 2 := min_le_right _ _
      nlinarith
    have hGtw_V : G ((t : ℂ) * w) ∈ V := hδ ⟨htw_ball, htw_cb⟩
    have hseg_sub : (fun s : ℝ => G ((s : ℂ) * w)) '' Icc t 1 ⊆ univ \ Γ.U := by
      rintro _ ⟨s, ⟨hs1, hs2⟩, rfl⟩
      have hs_pos : 0 < s := lt_of_lt_of_le ht_pos hs1
      have hsw_cb : (s : ℂ) * w ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
        have h1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw_cb
        nlinarith
      have hsw_im : ((s : ℂ) * w).im ≠ 0 := by
        simp [hs_pos.ne', hwim]
      exact ⟨mem_univ _, (hG_off_real _ hsw_cb hsw_im).2⟩
    have hseg_cont : ContinuousOn (fun s : ℝ => G ((s : ℂ) * w)) (Icc t 1) := by
      refine hGc.comp ((Complex.continuous_ofReal.mul continuous_const).continuousOn) ?_
      intro s ⟨hs1, hs2⟩
      have hs_pos : 0 < s := lt_of_lt_of_le ht_pos hs1
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
      have h1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.mp hw_cb
      nlinarith
    have hseg_pre : IsPreconnected ((fun s : ℝ => G ((s : ℂ) * w)) '' Icc t 1) :=
      isPreconnected_Icc.image _ hseg_cont
    have hw_in : G w ∈ (fun s : ℝ => G ((s : ℂ) * w)) '' Icc t 1 :=
      ⟨1, ⟨ht_le1, le_rfl⟩, by simp⟩
    have htw_in : G ((t : ℂ) * w) ∈ (fun s : ℝ => G ((s : ℂ) * w)) '' Icc t 1 :=
      ⟨t, ⟨le_rfl, ht_le1⟩, rfl⟩
    exact ⟨G ((t : ℂ) * w), hGtw_V, hseg_pre.subset_connectedComponentIn hw_in hseg_sub htw_in⟩
  have hinc_pos : e ⊆ closure r_pos :=
    disc_edge_subset_closure_of_incident hS hΓ he hr_pos_R
      (hinc_of_im_ne_zero (Complex.I / 2) hI2_ball (by simp))
  have hinc_neg : e ⊆ closure r_neg :=
    disc_edge_subset_closure_of_incident hS hΓ he hr_neg_R
      (hinc_of_im_ne_zero (-Complex.I / 2) hmI2_ball (by simp))
  have hr_ne : r_pos ≠ r_neg := by
    intro heq
    have hx_pos_r : x_pos ∈ r_pos \ bd S :=
      ⟨mem_connectedComponentIn ⟨mem_univ _, hx_pos.2⟩, hx_pos.1.2⟩
    have hx_neg_r : x_neg ∈ r_pos \ bd S := by
      rw [heq]
      exact ⟨mem_connectedComponentIn ⟨mem_univ _, hx_neg.2⟩, hx_neg.1.2⟩
    have hsame_S : x_neg ∈ connectedComponentIn ((univ \ bd S) \ Γ.U) x_pos :=
      mem_connectedComponentIn_sdiff_bd_of_region hS hr_pos_R hx_pos_r hx_neg_r
    let Comp := connectedComponentIn ((univ \ bd S) \ Γ.U) x_pos
    have hComp_pre : IsPreconnected (h '' Comp) :=
      isPreconnected_connectedComponentIn.image h hhc.continuousOn
    have hComp_sub : h '' Comp ⊆
        (φ '' {z : ℂ | z ∈ closedBall (0 : ℂ) 1 ∧ z.im = 0} ∪ K_out)ᶜ := by
      rintro _ ⟨y, hyComp, rfl⟩
      have hy : y ∈ (univ \ bd S) \ Γ.U := connectedComponentIn_subset _ _ hyComp
      rintro (⟨z, hz, hzy⟩ | ⟨w, hw, hwy⟩)
      · have hGz_y : G z = y := hhi hzy
        have hGz_U : G z ∈ Γ.U := (hG_inter z hz.1).mpr hz.2
        rw [hGz_y] at hGz_U
        exact hy.2 hGz_U
      · have hw_y : w = y := hhi hwy
        subst hw_y
        rcases hCloop_sub hw with hwU | hw_bd
        · exact hy.2 hwU
        · exact hy.1.2 hw_bd
    have hφ_pos_in : φ (Complex.I / 2) ∈ h '' Comp :=
      ⟨x_pos, mem_connectedComponentIn hx_pos, rfl⟩
    have hφ_neg_in : φ (-Complex.I / 2) ∈ h '' Comp :=
      ⟨x_neg, hsame_S, rfl⟩
    exact hnot_same (hComp_pre.subset_connectedComponentIn hφ_pos_in hComp_sub hφ_neg_in)
  exact deleteEdge_R_ncard_eq_add_one_of_two_regions hS hΓ he hr_pos_R hr_neg_R hr_ne hinc_pos hinc_neg
theorem deleteEdge_R_ncard_eq_add_one_of_redundant (hS : IsClosedDiscSpace S)
    {Γ : Drawing S} (hΓ : Γ.IsProper) {e : Set S} (he : e ∈ Γ.E) {u v : S}
    (hlink : Γ.toGraph.IsLink e u v)
    (hred : Nonempty (GraphWalk (Γ.deleteEdge e).toGraph u v) ∨
      ((∃ b₁ ∈ Γ.V ∩ bd S, Nonempty (GraphWalk (Γ.deleteEdge e).toGraph u b₁)) ∧
       (∃ b₂ ∈ Γ.V ∩ bd S, Nonempty (GraphWalk (Γ.deleteEdge e).toGraph v b₂)))) :
    Γ.R.ncard = (Γ.deleteEdge e).R.ncard + 1 := by
  have : CompactSpace S := compactSpace_of_isClosedDiscSpace hS
  rcases hred with ⟨⟨W⟩⟩ | ⟨⟨b₁, hb₁, ⟨W₁⟩⟩, ⟨b₂, hb₂, ⟨W₂⟩⟩⟩
  · obtain ⟨K, hK_comp, hK_conn, huK, hvK, _, hK_U, _⟩ :=
      exists_compact_connected_of_walk (Γ.deleteEdge e) le_rfl W
    exact deleteEdge_R_ncard_eq_add_one_of_ends_connected hS hΓ he hlink
      hK_comp hK_conn.isPreconnected (hK_U.trans subset_union_left) huK hvK
  · obtain ⟨K₁, hK₁_comp, hK₁_conn, huK₁, hb₁K₁, _, hK₁_U, _⟩ :=
      exists_compact_connected_of_walk (Γ.deleteEdge e) le_rfl W₁
    obtain ⟨K₂, hK₂_comp, hK₂_conn, hvK₂, hb₂K₂, _, hK₂_U, _⟩ :=
      exists_compact_connected_of_walk (Γ.deleteEdge e) le_rfl W₂
    have hbd_comp : IsCompact (bd S) := (isClosed_bd_of_isClosedDiscSpace hS).isCompact
    obtain ⟨φ_bd⟩ := hS.isOArc_bd
    have hbd_pre : IsPreconnected (bd S) := by
      rw [← range_oArcMap φ_bd, ← image_univ]
      exact isPreconnected_univ.image _ (isEmbedding_oArcMap φ_bd).continuous.continuousOn
    let C₀ : Set S := (K₁ ∪ bd S) ∪ K₂
    have hC₀_comp : IsCompact C₀ := (hK₁_comp.union hbd_comp).union hK₂_comp
    have hC₀_pre : IsPreconnected C₀ :=
      (hK₁_conn.isPreconnected.union b₁ hb₁K₁ hb₁.2 hbd_pre).union b₂
        (Or.inr hb₂.2) hb₂K₂ hK₂_conn.isPreconnected
    have hC₀_sub : C₀ ⊆ (Γ.deleteEdge e).U ∪ bd S :=
      union_subset (union_subset (hK₁_U.trans subset_union_left) subset_union_right)
        (hK₂_U.trans subset_union_left)
    exact deleteEdge_R_ncard_eq_add_one_of_ends_connected hS hΓ he hlink
      hC₀_comp hC₀_pre hC₀_sub (Or.inl (Or.inl huK₁)) (Or.inr hvK₂)
theorem deleteLeaf_props {Γ : Drawing S} (hΓ : Γ.IsProper) {e : Set S} (he : e ∈ Γ.E)
    {w u : S} (hlink : Γ.toGraph.IsLink e w u) (hw_ne : w ≠ u) (hw_bd : w ∉ bd S)
    (hleaf : ∀ f ∈ Γ.E, f ≠ e → w ∉ closure f) :
    let Γ' := Γ.span (Γ.V \ {w}) (Γ.E \ {e})
    Γ'.V = Γ.V \ {w} ∧ Γ'.E = Γ.E \ {e} ∧ Γ'.IsSubdrawing Γ ∧ Γ'.IsProper ∧
    IsLine (closure e) ∧ Γ'.U ∪ closure e = Γ.U ∧
    closure e ∩ Γ'.U ⊆ {u} ∧ closure e ∩ bd S ⊆ {u} := by
  intro Γ'
  have hE' : Γ'.E = Γ.E \ {e} := by
    rw [Γ.span_E, inter_eq_left.mpr sdiff_subset]
  have hV' : Γ'.V = Γ.V \ {w} := by
    rw [Γ.span_V]
    unfold Drawing.spanV
    rw [inter_eq_left.mpr sdiff_subset, inter_eq_left.mpr sdiff_subset]
    refine Subset.antisymm (union_subset le_rfl ?_) subset_union_left
    rintro x hx
    obtain ⟨f, ⟨hfE, hfe⟩, hxf, hxV⟩ := mem_iUnion₂.mp hx
    exact ⟨hxV, fun hxw => hleaf f hfE hfe (hxw ▸ hxf)⟩
  have hsub : Γ'.IsSubdrawing Γ :=
    ⟨Γ.spanV_subset _ _, by rw [hE']; exact sdiff_subset⟩
  have hprop' : Γ'.IsProper := fun x hx => by
    have hxV : x ∈ Γ.V := hΓ ⟨hx.1, hsub.U_subset hx.2⟩
    rw [hV']
    exact ⟨hxV, fun hxw => hw_bd (hxw ▸ hx.1)⟩
  have hcl_e : closure e = e ∪ {w, u} := closure_edge_eq_union_ends Γ hlink hw_ne
  have hline : IsLine (closure e) := by
    rcases Γ.edge_cond e he with ⟨u', v', _, _, f, _, _⟩ | ⟨u', hcap', _⟩
    · exact ⟨f⟩
    · exfalso
      have hpair : ({w, u} : Set S) = {u'} := hlink.2.2.2.symm.trans hcap'
      have hw_u' : w = u' := mem_singleton_iff.mp (hpair ▸ mem_insert w {u})
      have hu_u' : u = u' := mem_singleton_iff.mp (hpair ▸ mem_insert_of_mem w rfl)
      exact hw_ne (hw_u'.trans hu_u'.symm)
  have hU_union : Γ'.U ∪ closure e = Γ.U := by
    refine Subset.antisymm (union_subset hsub.U_subset (Γ.closure_subset_U he)) ?_
    intro x hxU
    by_cases hxe : x ∈ closure e
    · exact Or.inr hxe
    · left
      rw [Γ'.U_eq, hV', hE']
      rw [Γ.U_eq] at hxU
      rcases hxU with hxV | hx_edges
      · refine Or.inl ⟨hxV, fun hxw => hxe ?_⟩
        rw [hcl_e, hxw]
        exact Or.inr (mem_insert w {u})
      · obtain ⟨f, hfE, hxf⟩ := mem_iUnion₂.mp hx_edges
        have hfe : f ≠ e := fun h => hxe (h ▸ hxf)
        exact Or.inr (mem_iUnion₂.mpr ⟨f, ⟨hfE, hfe⟩, hxf⟩)
  have hinter_U : closure e ∩ Γ'.U ⊆ {u} := by
    rintro x ⟨hxcl, hxU'⟩
    rw [hcl_e] at hxcl
    rw [Γ'.U_eq, hV', hE'] at hxU'
    rcases hxcl with hxe | (rfl | hxu)
    · exfalso
      rcases hxU' with ⟨hxV, _⟩ | hx_edges
      · exact (he.2.1 hxe).2 hxV
      · obtain ⟨f, ⟨hfE, hfe⟩, hxf⟩ := mem_iUnion₂.mp hx_edges
        have hxf_open : x ∈ f := by
          rw [← Γ.closure_diff_V hfE]
          exact ⟨hxf, (he.2.1 hxe).2⟩
        exact hfe (Γ.edge_eq_of_mem hfE he hxf_open hxe)
    · exfalso
      rcases hxU' with ⟨_, hnw⟩ | hx_edges
      · exact hnw rfl
      · obtain ⟨f, ⟨hfE, hfe⟩, hwf⟩ := mem_iUnion₂.mp hx_edges
        exact hleaf f hfE hfe hwf
    · exact hxu
  have hinter_bd : closure e ∩ bd S ⊆ {u} := by
    rintro x ⟨hxcl, hxbd⟩
    rw [hcl_e] at hxcl
    rcases hxcl with hxe | (rfl | hxu)
    · exact ((he.2.1 hxe).2 (hΓ ⟨hxbd, (he.2.1 hxe).1⟩)).elim
    · exact (hw_bd hxbd).elim
    · exact hxu
  exact ⟨hV', hE', hsub, hprop', hline, hU_union, hinter_U, hinter_bd⟩
theorem deleteLeaf_R_ncard_eq (hS : IsClosedDiscSpace S) {Γ : Drawing S} (hΓ : Γ.IsProper)
    {e : Set S} (he : e ∈ Γ.E) {w u : S} (hlink : Γ.toGraph.IsLink e w u)
    (hw_ne : w ≠ u) (hw_bd : w ∉ bd S) (hleaf : ∀ f ∈ Γ.E, f ≠ e → w ∉ closure f) :
    Γ.R.ncard = (Γ.span (Γ.V \ {w}) (Γ.E \ {e})).R.ncard := by
  classical
  have : LocallyPathConnectedSpace S := locallyPathConnectedSpace_of_isClosedDiscSpace hS
  set Γ' := Γ.span (Γ.V \ {w}) (Γ.E \ {e})
  obtain ⟨_, _, hsub, hprop', hline, hU_union, hinter_U, hinter_bd⟩ :=
    deleteLeaf_props hΓ he hlink hw_ne hw_bd hleaf
  refine le_antisymm ?_ (disc_region_ncard_le_of_isSubdrawing hS hΓ hsub)
  have hfin' : Γ'.R.Finite := disc_finite_R hS Γ' hprop'
  let φ : Set S → Set S := fun r =>
    if hr : r ∈ Γ.R then
      connectedComponentIn (univ \ Γ'.U) (Classical.choose (region_nonempty hr))
    else ∅
  have hφ_eq : ∀ {r : Set S} (hr : r ∈ Γ.R),
      φ r = connectedComponentIn (univ \ Γ'.U) (Classical.choose (region_nonempty hr)) :=
    fun hr => dif_pos (hr)
  have hφ_maps : MapsTo φ Γ.R Γ'.R := by
    intro r hr
    rw [hφ_eq hr]
    have hx := Classical.choose_spec (region_nonempty hr)
    have hxU : Classical.choose (region_nonempty hr) ∉ Γ'.U :=
      fun h => region_subset hr hx (hsub.U_subset h)
    exact ⟨_, ⟨mem_univ _, hxU⟩, rfl⟩
  have hφ_inj : InjOn φ Γ.R := by
    intro r₁ hr₁ r₂ hr₂ heq
    rw [hφ_eq hr₁, hφ_eq hr₂] at heq
    set x₁ := Classical.choose (region_nonempty hr₁)
    set x₂ := Classical.choose (region_nonempty hr₂)
    have hx₁ : x₁ ∈ r₁ := Classical.choose_spec (region_nonempty hr₁)
    have hx₂ : x₂ ∈ r₂ := Classical.choose_spec (region_nonempty hr₂)
    let r' := connectedComponentIn (univ \ Γ'.U) x₁
    have hr'_R : r' ∈ Γ'.R := by
      have hx₁U : x₁ ∉ Γ'.U := fun h => region_subset hr₁ hx₁ (hsub.U_subset h)
      exact ⟨x₁, ⟨mem_univ _, hx₁U⟩, rfl⟩
    have hr₁_sub : r₁ ⊆ r' :=
      (region_isPreconnected hr₁).subset_connectedComponentIn hx₁
        fun y hy => ⟨mem_univ _, fun hyU => region_subset hr₁ hy (hsub.U_subset hyU)⟩
    have hr₂_sub : r₂ ⊆ r' := by
      change r₂ ⊆ connectedComponentIn (univ \ Γ'.U) x₁
      rw [heq]
      exact (region_isPreconnected hr₂).subset_connectedComponentIn hx₂
        fun y hy => ⟨mem_univ _, fun hyU => region_subset hr₂ hy (hsub.U_subset hyU)⟩
    obtain ⟨a, ha₁, habd⟩ := open_sdiff_bd_nonempty hS (region_isOpen hr₁) ⟨x₁, hx₁⟩
    obtain ⟨b, hb₂, hbbd⟩ := open_sdiff_bd_nonempty hS (region_isOpen hr₂) ⟨x₂, hx₂⟩
    have ha_r' : a ∈ r' \ bd S := ⟨hr₁_sub ha₁, habd⟩
    have hb_r' : b ∈ r' \ bd S := ⟨hr₂_sub hb₂, hbbd⟩
    have hab' : b ∈ connectedComponentIn ((univ \ bd S) \ Γ'.U) a :=
      mem_connectedComponentIn_sdiff_bd_of_region hS hr'_R ha_r' hb_r'
    have ha_compl : a ∈ (univ \ bd S) \ (Γ'.U ∪ closure e) := by
      rw [hU_union]
      exact ⟨⟨mem_univ _, habd⟩, region_subset hr₁ ha₁⟩
    have hb_compl : b ∈ (univ \ bd S) \ (Γ'.U ∪ closure e) := by
      rw [hU_union]
      exact ⟨⟨mem_univ _, hbbd⟩, region_subset hr₂ hb₂⟩
    have hab : b ∈ connectedComponentIn ((univ \ bd S) \ (Γ'.U ∪ closure e)) a :=
      disc_sdiff_arc_connectedComponentIn hS Γ'.isClosed_U hline hinter_U hinter_bd
        ha_compl hb_compl hab'
    rw [hU_union] at hab
    have hb_r₁ : b ∈ r₁ := by
      have hr₁_eq : r₁ = connectedComponentIn (univ \ Γ.U) a :=
        region_eq_of_mem hr₁ ⟨a, ⟨mem_univ _, region_subset hr₁ ha₁⟩, rfl⟩ ha₁
          (mem_connectedComponentIn ⟨mem_univ _, region_subset hr₁ ha₁⟩)
      rw [hr₁_eq]
      exact connectedComponentIn_mono a (sdiff_subset_sdiff sdiff_subset subset_rfl) hab
    exact region_eq_of_mem hr₁ hr₂ hb_r₁ hb₂
  exact ncard_le_ncard_of_injOn φ hφ_maps hφ_inj hfin'
theorem deleteEdge_V (Γ : Drawing S) (e : Set S) : (Γ.deleteEdge e).V = Γ.V := by
  refine Subset.antisymm (deleteEdge_isSubdrawing Γ e).1 ?_
  intro x hx
  exact Or.inl ⟨hx, hx⟩
theorem exists_internal_leaf_of_no_redundant_edge {Γ : Drawing S} (hE : Γ.E.Nonempty)
    (hno : ∀ e ∈ Γ.E, ∀ u v, Γ.toGraph.IsLink e u v →
      ¬ Nonempty (GraphWalk (Γ.deleteEdge e).toGraph u v) ∧
      ¬ ((∃ b₁ ∈ Γ.V ∩ bd S, Nonempty (GraphWalk (Γ.deleteEdge e).toGraph u b₁)) ∧
         (∃ b₂ ∈ Γ.V ∩ bd S, Nonempty (GraphWalk (Γ.deleteEdge e).toGraph v b₂)))) :
    ∃ e ∈ Γ.E, ∃ w u : S, w ≠ u ∧ w ∈ Γ.V \ bd S ∧ Γ.toGraph.IsLink e w u ∧
      ∀ f ∈ Γ.E, f ≠ e → w ∉ closure f := by
  classical
  have hne_ends : ∀ f ∈ Γ.E, ∀ u v, Γ.toGraph.IsLink f u v → u ≠ v := by
    intro f hf u v hl heq
    subst heq
    have hu' : u ∈ (Γ.deleteEdge f).V := by rw [deleteEdge_V]; exact hl.left_mem
    exact (hno f hf u u hl).1 ⟨.nil hu'⟩
  have hlink : ∀ f ∈ Γ.E, ∀ x ∈ Γ.V, x ∈ closure f → ∃ y, x ≠ y ∧ Γ.toGraph.IsLink f x y := by
    intro f hf x hxV hxf
    obtain ⟨γ, _, h0, h1, _, _, _, hl⟩ := exists_edge_param_isLink Γ hf
    have hne := hne_ends f hf (γ 0) (γ 1) hl
    have hx : x ∈ closure f ∩ Γ.V := ⟨hxf, hxV⟩
    rw [hl.2.2.2] at hx
    rcases hx with rfl | hx
    · exact ⟨γ 1, hne, hl⟩
    · rw [mem_singleton_iff.mp hx]
      exact ⟨γ 0, hne.symm, hl.symm⟩
  obtain ⟨e₀, he₀⟩ := hE
  obtain ⟨γ₀, _, _, _, _, _, _, hlink₀_raw⟩ := exists_edge_param_isLink Γ he₀
  have hnot_both := (hno e₀ he₀ (γ₀ 0) (γ₀ 1) hlink₀_raw).2
  have hex_end : ∃ x₁ x₀ : S, Γ.toGraph.IsLink e₀ x₁ x₀ ∧
      ∀ b ∈ Γ.V ∩ bd S, ¬ Nonempty (GraphWalk (Γ.deleteEdge e₀).toGraph x₁ b) := by
    by_cases h1 : ∃ b₁ ∈ Γ.V ∩ bd S, Nonempty (GraphWalk (Γ.deleteEdge e₀).toGraph (γ₀ 0) b₁)
    · refine ⟨γ₀ 1, γ₀ 0, hlink₀_raw.symm, fun b hb h2 => hnot_both ⟨h1, b, hb, h2⟩⟩
    · refine ⟨γ₀ 0, γ₀ 1, hlink₀_raw, fun b hb h2 => h1 ⟨b, hb, h2⟩⟩
  obtain ⟨x₁, x₀, hlink₀, hx₁_no_bd⟩ := hex_end
  have hx₁_ne_x₀ : x₁ ≠ x₀ := hne_ends e₀ he₀ x₁ x₀ hlink₀
  set Γ₀ := Γ.deleteEdge e₀
  have hsub₀ : Γ₀.IsSubdrawing Γ := deleteEdge_isSubdrawing Γ e₀
  have hV₀ : Γ₀.V = Γ.V := deleteEdge_V Γ e₀
  have hE₀ : Γ₀.E = Γ.E \ {e₀} := deleteEdge_E Γ e₀
  let P : ℕ → Prop := fun n =>
    ∃ (a : S) (W : GraphWalk Γ₀.toGraph a x₁), W.IsSimple ∧ W.length = n
  have hbound : ∀ n, P n → n ≤ Γ₀.finite_V.toFinset.card := by
    rintro n ⟨a, W, hW, rfl⟩
    have hsub : W.support.toFinset ⊆ Γ₀.finite_V.toFinset := by
      intro x hx
      simp only [List.mem_toFinset] at hx
      have : x ∈ Γ₀.V := W.mem_vertexSet_of_mem_support hx
      simpa using this
    have h₁ := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hW, length_support] at h₁
    omega
  have hx₁_V₀ : x₁ ∈ Γ₀.V := by rw [hV₀]; exact hlink₀.left_mem
  have hP0 : P 0 := ⟨x₁, .nil hx₁_V₀, List.nodup_singleton x₁, rfl⟩
  let N := Nat.findGreatest P Γ₀.finite_V.toFinset.card
  have hmax : ∀ n, P n → n ≤ N := fun n hn => Nat.le_findGreatest (hbound n hn) hn
  have hN : P N := Nat.findGreatest_spec (Nat.zero_le _) hP0
  obtain ⟨a, W, hW, hlen⟩ := hN
  have ha_V : a ∈ Γ.V := by
    rw [← hV₀]
    exact W.mem_vertexSet_of_mem_support W.start_mem_support
  have ha_not_bd : a ∉ bd S := fun habd =>
    hx₁_no_bd a ⟨ha_V, habd⟩ ⟨W.reverse⟩
  cases W with
  | nil _ =>
    simp only [GraphWalk.length_nil] at hlen
    refine ⟨e₀, he₀, x₁, x₀, hx₁_ne_x₀, ⟨ha_V, ha_not_bd⟩, hlink₀, fun f hf hfe hxf => ?_⟩
    obtain ⟨y, hxy, hl_f⟩ := hlink f hf x₁ ha_V hxf
    have hf₀ : f ∈ Γ₀.E := by rw [hE₀]; exact ⟨hf, hfe⟩
    have hl_f₀ : Γ₀.toGraph.IsLink f x₁ y := (hsub₀.isLink_iff hf₀).mpr hl_f
    have hP1 : P 1 := by
      refine ⟨y, .cons hl_f₀.symm (.nil hl_f₀.left_mem), ?_, rfl⟩
      exact List.nodup_cons.mpr ⟨by simpa using hxy.symm, List.nodup_singleton _⟩
    have := hmax 1 hP1
    omega
  | @cons _ u _ e h r =>
    have he_Γ : e ∈ Γ.E := hsub₀.2 h.1
    have hl_e : Γ.toGraph.IsLink e a u := (hsub₀.isLink_iff h.1).mp h
    have hau : a ≠ u := hne_ends e he_Γ a u hl_e
    have hnd := List.nodup_cons.mp hW
    refine ⟨e, he_Γ, a, u, hau, ⟨ha_V, ha_not_bd⟩, hl_e, fun f hf hfe haf => ?_⟩
    by_cases hfe₀ : f = e₀
    · subst f
      have ha_pair : a ∈ ({x₁, x₀} : Set S) := hlink₀.2.2.2 ▸ ⟨haf, ha_V⟩
      rcases ha_pair with rfl | ha_x₀
      · exact hnd.1 r.end_mem_support
      · rw [mem_singleton_iff.mp ha_x₀] at h
        exact (hno e₀ he₀ x₁ x₀ hlink₀).1 ⟨(GraphWalk.cons h r).reverse⟩
    · obtain ⟨y, hay, hl_f⟩ := hlink f hf a ha_V haf
      have hf₀ : f ∈ Γ₀.E := by rw [hE₀]; exact ⟨hf, hfe₀⟩
      have hl_f₀ : Γ₀.toGraph.IsLink f a y := (hsub₀.isLink_iff hf₀).mpr hl_f
      by_cases hy : y ∈ (GraphWalk.cons h r).support
      · obtain ⟨W₁, W₂, hsplit⟩ := (GraphWalk.cons h r).exists_append_of_mem hy
        have hfW₁ : f ∉ W₁.edges := by
          intro hfW₁
          have h₁ : f ∈ (GraphWalk.cons h r).edges := by
            rw [hsplit, GraphWalk.edges_append]
            exact List.mem_append_left _ hfW₁
          rcases List.mem_cons.mp h₁ with h₂ | h₂
          · exact hfe h₂
          · exact hnd.1 (r.left_mem_support_of_mem_edges h₂ hl_f₀)
        obtain ⟨W₁', hsupp₁, hed₁⟩ := hsub₀.exists_walk_up W₁
        obtain ⟨W₁'', -, -⟩ := (deleteEdge_isSubdrawing Γ f).exists_walk_down W₁'
          (fun x hx => by
            rw [deleteEdge_V]
            exact W₁'.mem_vertexSet_of_mem_support hx)
          (fun g hg => by
            rw [deleteEdge_E]
            refine ⟨mem_E_of_mem_edges W₁' hg, ?_⟩
            intro hgf
            exact hfW₁ (mem_singleton_iff.mp hgf ▸ hed₁ ▸ hg))
        exact (hno f hf a y hl_f).1 ⟨W₁''⟩
      · have hPN1 : P (N + 1) :=
          ⟨y, .cons hl_f₀.symm (.cons h r), List.nodup_cons.mpr ⟨hy, hW⟩, by
            simp only [GraphWalk.length_cons] at hlen ⊢
            omega⟩
        have := hmax (N + 1) hPN1
        omega
omit [T2Space S] in
theorem R_ncard_eq_one_of_E_empty (hS : IsClosedDiscSpace S) {Γ : Drawing S}
    (hΓ : Γ.IsProper) (hE : Γ.E = ∅) : Γ.R.ncard = 1 := by
  have : LocallyPathConnectedSpace S := locallyPathConnectedSpace_of_isClosedDiscSpace hS
  obtain ⟨φ_disc⟩ := hS
  have : ConnectedSpace ClosedUnitDisc :=
    Subtype.connectedSpace ((convex_closedBall (0 : EuclideanPlane) 1).isConnected ⟨0, by simp⟩)
  have : PreconnectedSpace S := (φ_disc.surjective.connectedSpace φ_disc.continuous).toPreconnectedSpace
  have hS : IsClosedDiscSpace S := ⟨φ_disc⟩
  obtain ⟨p, -, hp⟩ :=
    disc_exists_notMem_U hS hΓ isOpen_univ ⟨φ_disc ⟨0, by simp [ClosedUnitDisc]⟩, mem_univ _⟩
  have hr₀ : connectedComponentIn (univ \ Γ.U) p ∈ Γ.R := ⟨p, ⟨mem_univ p, hp⟩, rfl⟩
  have hU : Γ.U = Γ.V := by
    rw [Γ.U_eq, hE]
    simp
  have hc : IsPreconnected (univ \ Γ.U) := by
    rw [hU]
    exact disc_isPreconnected_sdiff_finite hS isOpen_univ isPreconnected_univ Γ.finite_V
  have hsub : Γ.R.Subsingleton := fun r₁ h₁ r₂ h₂ => by
    obtain ⟨x, hx⟩ := region_nonempty h₁
    obtain ⟨y, hy⟩ := region_nonempty h₂
    refine region_eq_of_mem h₁ h₂ (subset_region h₁ hc ?_ ⟨mem_univ _, region_subset h₁ hx⟩ hx
      ⟨mem_univ _, region_subset h₂ hy⟩) hy
    exact disjoint_left.mpr fun q hq => hq.2
  have hR_eq : Γ.R = {connectedComponentIn (univ \ Γ.U) p} :=
    Subset.antisymm (fun r hr => mem_singleton_iff.mpr (hsub hr hr₀))
      (singleton_subset_iff.mpr hr₀)
  rw [hR_eq, ncard_singleton]
theorem euler_lower_bound (hS : IsClosedDiscSpace S) {Γ : Drawing S} (hΓ : Γ.IsProper) :
    Γ.E.ncard + (Γ.V ∩ bd S).ncard + 1 ≤ Γ.V.ncard + Γ.R.ncard ∧
    (Γ.V.Nonempty → Γ.E.ncard + 2 ≤ Γ.V.ncard + Γ.R.ncard) := by
  classical
  induction hn : Γ.E.ncard using Nat.strong_induction_on generalizing Γ with
  | _ n ih =>
    rcases Γ.E.eq_empty_or_nonempty with hE_emp | hE_ne
    · have hE0 : Γ.E.ncard = 0 := by rw [hE_emp, ncard_empty]
      have hR1 : Γ.R.ncard = 1 := R_ncard_eq_one_of_E_empty hS hΓ hE_emp
      have hVbd : (Γ.V ∩ bd S).ncard ≤ Γ.V.ncard :=
        ncard_le_ncard inter_subset_left Γ.finite_V
      refine ⟨by omega, fun hV => ?_⟩
      have hV1 : 1 ≤ Γ.V.ncard := (ncard_pos Γ.finite_V).mpr hV
      omega
    · by_cases hred : ∃ e ∈ Γ.E, ∃ u v, Γ.toGraph.IsLink e u v ∧
        (Nonempty (GraphWalk (Γ.deleteEdge e).toGraph u v) ∨
         ((∃ b₁ ∈ Γ.V ∩ bd S, Nonempty (GraphWalk (Γ.deleteEdge e).toGraph u b₁)) ∧
          (∃ b₂ ∈ Γ.V ∩ bd S, Nonempty (GraphWalk (Γ.deleteEdge e).toGraph v b₂))))
      · obtain ⟨e, he, u, v, hlink, hred_e⟩ := hred
        let Γ' := Γ.deleteEdge e
        have hΓ' : Γ'.IsProper := deleteEdge_isProper hΓ e
        have hV' : Γ'.V = Γ.V := deleteEdge_V Γ e
        have hE' : Γ'.E = Γ.E \ {e} := deleteEdge_E Γ e
        have hE_card : Γ'.E.ncard + 1 = Γ.E.ncard := by
          rw [hE']
          exact ncard_sdiff_singleton_add_one he Γ.finite_edges
        have hlt : Γ'.E.ncard < n := by omega
        have hR_eq : Γ.R.ncard = Γ'.R.ncard + 1 :=
          deleteEdge_R_ncard_eq_add_one_of_redundant hS hΓ he hlink hred_e
        obtain ⟨ih1, ih2⟩ := ih Γ'.E.ncard hlt (Γ := Γ') hΓ' rfl
        rw [hV'] at ih1 ih2
        refine ⟨by omega, fun hV => ?_⟩
        have := ih2 hV
        omega
      · have hno : ∀ e ∈ Γ.E, ∀ u v, Γ.toGraph.IsLink e u v →
            ¬ Nonempty (GraphWalk (Γ.deleteEdge e).toGraph u v) ∧
            ¬ ((∃ b₁ ∈ Γ.V ∩ bd S, Nonempty (GraphWalk (Γ.deleteEdge e).toGraph u b₁)) ∧
               (∃ b₂ ∈ Γ.V ∩ bd S, Nonempty (GraphWalk (Γ.deleteEdge e).toGraph v b₂))) := by
          intro e he u v hl
          exact ⟨fun h1 => hred ⟨e, he, u, v, hl, Or.inl h1⟩,
            fun h2 => hred ⟨e, he, u, v, hl, Or.inr h2⟩⟩
        obtain ⟨e, he, w, u, hw_ne, ⟨hw_V, hw_bd⟩, hlink, hleaf⟩ :=
          exists_internal_leaf_of_no_redundant_edge hE_ne hno
        let Γ' := Γ.span (Γ.V \ {w}) (Γ.E \ {e})
        obtain ⟨hV', hE', _, hΓ', _, _, _, _⟩ :=
          deleteLeaf_props hΓ he hlink hw_ne hw_bd hleaf
        have hV_card : Γ'.V.ncard + 1 = Γ.V.ncard := by
          rw [hV']
          exact ncard_sdiff_singleton_add_one hw_V Γ.finite_V
        have hE_card : Γ'.E.ncard + 1 = Γ.E.ncard := by
          rw [hE']
          exact ncard_sdiff_singleton_add_one he Γ.finite_edges
        have hVbd_eq : Γ'.V ∩ bd S = Γ.V ∩ bd S := by
          rw [hV']
          ext x
          simp only [mem_inter_iff, mem_sdiff, mem_singleton_iff]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hxw => hw_bd (hxw ▸ h.2)⟩, h.2⟩⟩
        have hR_eq : Γ.R.ncard = Γ'.R.ncard :=
          deleteLeaf_R_ncard_eq hS hΓ he hlink hw_ne hw_bd hleaf
        have hlt : Γ'.E.ncard < n := by omega
        obtain ⟨ih1, ih2⟩ := ih Γ'.E.ncard hlt (Γ := Γ') hΓ' rfl
        have hu_V' : u ∈ Γ'.V := by
          rw [hV']
          exact ⟨hlink.right_mem, hw_ne.symm⟩
        have ih2' := ih2 ⟨u, hu_V'⟩
        rw [hVbd_eq] at ih1
        omega
theorem deleteLeaf_walk {Γ : Drawing S} (hΓ : Γ.IsProper) {e : Set S} (he : e ∈ Γ.E)
    {w u : S} (hlink : Γ.toGraph.IsLink e w u) (hw_ne : w ≠ u) (hw_bd : w ∉ bd S)
    (hleaf : ∀ f ∈ Γ.E, f ≠ e → w ∉ closure f) {x y : S}
    (hx : x ∈ Γ.V \ {w}) (hy : y ∈ Γ.V \ {w})
    (W : GraphWalk Γ.toGraph x y) :
    Nonempty (GraphWalk (Γ.span (Γ.V \ {w}) (Γ.E \ {e})).toGraph x y) := by
  classical
  let Γ' := Γ.span (Γ.V \ {w}) (Γ.E \ {e})
  obtain ⟨hV', hE', hsub, _, _, _, _, _⟩ :=
    deleteLeaf_props hΓ he hlink hw_ne hw_bd hleaf
  let proj : S → S := fun z => if z = w then u else z
  have hu_V' : u ∈ Γ'.V := by rw [hV']; exact ⟨hlink.right_mem, hw_ne.symm⟩
  have hproj_mem : ∀ z ∈ Γ.V, proj z ∈ Γ'.V := by
    intro z hz
    dsimp [proj]
    split_ifs with hzw
    · exact hu_V'
    · rw [hV']; exact ⟨hz, hzw⟩
  have hwalk : ∀ {a b : S}, GraphWalk Γ.toGraph a b →
      Nonempty (GraphWalk Γ'.toGraph (proj a) (proj b)) := by
    intro a b W₀
    induction W₀ with
    | @nil z hz =>
      exact ⟨.nil (hproj_mem z hz)⟩
    | @cons a z b f hl rest ih =>
      obtain ⟨W_rest⟩ := ih
      by_cases hfe : f = e
      · subst f
        have hpair : ({a, z} : Set S) = {w, u} := hl.2.2.2.symm.trans hlink.2.2.2
        have ha_wu : a = w ∨ a = u := by
          have : a ∈ ({w, u} : Set S) := hpair ▸ mem_insert a {z}
          simpa using this
        have hz_wu : z = w ∨ z = u := by
          have : z ∈ ({w, u} : Set S) := hpair ▸ mem_insert_of_mem a rfl
          simpa using this
        have hpa : proj a = u := by rcases ha_wu with rfl | rfl <;> simp [proj]
        have hpz : proj z = u := by rcases hz_wu with rfl | rfl <;> simp [proj]
        rw [hpa, ← hpz]
        exact ⟨W_rest⟩
      · have haw : a ≠ w := fun h => hleaf f hl.1 hfe (h ▸ (hl.2.2.2 ▸ mem_insert a {z}).1)
        have hzw : z ≠ w := fun h =>
          hleaf f hl.1 hfe (h ▸ (hl.2.2.2 ▸ mem_insert_of_mem a (mem_singleton z)).1)
        have hpa : proj a = a := by simp [proj, haw]
        have hpz : proj z = z := by simp [proj, hzw]
        have hf' : f ∈ Γ'.E := by rw [hE']; exact ⟨hl.1, hfe⟩
        have hl' : Γ'.toGraph.IsLink f a z := (hsub.isLink_iff hf').mpr hl
        rw [hpa]
        rw [hpz] at W_rest
        exact ⟨.cons hl' W_rest⟩
  have hpx : proj x = x := by simp [proj, mem_singleton_iff.not.mp hx.2]
  have hpy : proj y = y := by simp [proj, mem_singleton_iff.not.mp hy.2]
  obtain ⟨W'⟩ := hwalk W
  rw [hpx, hpy] at W'
  exact ⟨W'⟩
theorem deleteEdge_walk_of_ends_reachable {Γ : Drawing S} {e : Set S} {u v : S}
    (hlink : Γ.toGraph.IsLink e u v)
    (huv : Nonempty (GraphWalk (Γ.deleteEdge e).toGraph u v))
    {x y : S} (W : GraphWalk Γ.toGraph x y) :
    Nonempty (GraphWalk (Γ.deleteEdge e).toGraph x y) := by
  obtain ⟨P⟩ := huv
  let Γ' := Γ.deleteEdge e
  have hsub : Γ'.IsSubdrawing Γ := deleteEdge_isSubdrawing Γ e
  have hV' : Γ'.V = Γ.V := deleteEdge_V Γ e
  have hE' : Γ'.E = Γ.E \ {e} := deleteEdge_E Γ e
  induction W with
  | @nil z hz =>
    have hz' : z ∈ Γ'.toGraph.vertexSet := by change z ∈ Γ'.V; rw [hV']; exact hz
    exact ⟨.nil hz'⟩
  | @cons a z b f hl rest ih =>
    obtain ⟨W_rest⟩ := ih
    by_cases hfe : f = e
    · subst f
      have hpair : ({a, z} : Set S) = {u, v} := hl.2.2.2.symm.trans hlink.2.2.2
      have ha_uv : a = u ∨ a = v := by
        have : a ∈ ({u, v} : Set S) := hpair ▸ mem_insert a {z}
        simpa using this
      have hz_uv : z = u ∨ z = v := by
        have : z ∈ ({u, v} : Set S) := hpair ▸ mem_insert_of_mem a rfl
        simpa using this
      rcases ha_uv with rfl | rfl <;> rcases hz_uv with rfl | rfl
      · exact ⟨W_rest⟩
      · exact ⟨P.append W_rest⟩
      · exact ⟨P.reverse.append W_rest⟩
      · exact ⟨W_rest⟩
    · have hf' : f ∈ Γ'.E := by rw [hE']; exact ⟨hl.1, hfe⟩
      have hl' : Γ'.toGraph.IsLink f a z := (hsub.isLink_iff hf').mpr hl
      exact ⟨.cons hl' W_rest⟩
theorem euler_upper_bound_of_bd_empty (hS : IsClosedDiscSpace S) {Γ : Drawing S}
    (hΓ : Γ.IsProper) (hConn : IsGraphConnected Γ.toGraph) (hbd : Γ.V ∩ bd S = ∅) :
    Γ.V.ncard + Γ.R.ncard ≤ Γ.E.ncard + 2 := by
  classical
  induction hn : Γ.E.ncard using Nat.strong_induction_on generalizing Γ with
  | _ n ih =>
    rcases Γ.E.eq_empty_or_nonempty with hE_emp | hE_ne
    · have hE0 : Γ.E.ncard = 0 := by rw [hE_emp, ncard_empty]
      have hR1 : Γ.R.ncard = 1 := R_ncard_eq_one_of_E_empty hS hΓ hE_emp
      obtain ⟨v₀, hv₀⟩ := hConn.1
      have hV_sub : Γ.V ⊆ {v₀} := by
        intro v hv
        obtain ⟨W⟩ := hConn.2 v hv v₀ hv₀
        cases W with
        | nil _ => rfl
        | cons hl _ =>
          have he : _ ∈ Γ.E := hl.1
          rw [hE_emp] at he
          exact he.elim
      have hV1 : Γ.V.ncard ≤ 1 := (ncard_le_ncard hV_sub (finite_singleton v₀)).trans
        (by rw [ncard_singleton])
      omega
    · by_cases hred : ∃ e ∈ Γ.E, ∃ u v, Γ.toGraph.IsLink e u v ∧
        (Nonempty (GraphWalk (Γ.deleteEdge e).toGraph u v) ∨
         ((∃ b₁ ∈ Γ.V ∩ bd S, Nonempty (GraphWalk (Γ.deleteEdge e).toGraph u b₁)) ∧
          (∃ b₂ ∈ Γ.V ∩ bd S, Nonempty (GraphWalk (Γ.deleteEdge e).toGraph v b₂))))
      · obtain ⟨e, he, u, v, hlink, hred_e⟩ := hred
        have huv : Nonempty (GraphWalk (Γ.deleteEdge e).toGraph u v) := by
          rcases hred_e with h1 | ⟨⟨b₁, hb₁, _⟩, _⟩
          · exact h1
          · rw [hbd] at hb₁; exact hb₁.elim
        let Γ' := Γ.deleteEdge e
        have hΓ' : Γ'.IsProper := deleteEdge_isProper hΓ e
        have hV' : Γ'.V = Γ.V := deleteEdge_V Γ e
        have hE' : Γ'.E = Γ.E \ {e} := deleteEdge_E Γ e
        have hE_card : Γ'.E.ncard + 1 = Γ.E.ncard := by
          rw [hE']
          exact ncard_sdiff_singleton_add_one he Γ.finite_edges
        have hConn' : IsGraphConnected Γ'.toGraph := by
          refine ⟨by change Γ'.V.Nonempty; rw [hV']; exact hConn.1, fun x hx y hy => ?_⟩
          rw [show Γ'.toGraph.vertexSet = Γ.V from hV'] at hx hy
          obtain ⟨W⟩ := hConn.2 x hx y hy
          exact deleteEdge_walk_of_ends_reachable hlink huv W
        have hbd' : Γ'.V ∩ bd S = ∅ := by rw [hV']; exact hbd
        have hR_le : Γ.R.ncard ≤ Γ'.R.ncard + 1 := deleteEdge_R_ncard_le hS hΓ he
        have hlt : Γ'.E.ncard < n := by omega
        have ih' := ih Γ'.E.ncard hlt (Γ := Γ') hΓ' hConn' hbd' rfl
        rw [hV'] at ih'
        omega
      · have hno : ∀ e ∈ Γ.E, ∀ u v, Γ.toGraph.IsLink e u v →
            ¬ Nonempty (GraphWalk (Γ.deleteEdge e).toGraph u v) ∧
            ¬ ((∃ b₁ ∈ Γ.V ∩ bd S, Nonempty (GraphWalk (Γ.deleteEdge e).toGraph u b₁)) ∧
               (∃ b₂ ∈ Γ.V ∩ bd S, Nonempty (GraphWalk (Γ.deleteEdge e).toGraph v b₂))) := by
          intro e he u v hl
          exact ⟨fun h1 => hred ⟨e, he, u, v, hl, Or.inl h1⟩,
            fun h2 => hred ⟨e, he, u, v, hl, Or.inr h2⟩⟩
        obtain ⟨e, he, w, u, hw_ne, ⟨hw_V, hw_bd⟩, hlink, hleaf⟩ :=
          exists_internal_leaf_of_no_redundant_edge hE_ne hno
        let Γ' := Γ.span (Γ.V \ {w}) (Γ.E \ {e})
        obtain ⟨hV', hE', _, hΓ', _, _, _, _⟩ :=
          deleteLeaf_props hΓ he hlink hw_ne hw_bd hleaf
        have hV_card : Γ'.V.ncard + 1 = Γ.V.ncard := by
          rw [hV']
          exact ncard_sdiff_singleton_add_one hw_V Γ.finite_V
        have hE_card : Γ'.E.ncard + 1 = Γ.E.ncard := by
          rw [hE']
          exact ncard_sdiff_singleton_add_one he Γ.finite_edges
        have hu_V' : u ∈ Γ'.V := by rw [hV']; exact ⟨hlink.right_mem, hw_ne.symm⟩
        have hConn' : IsGraphConnected Γ'.toGraph := by
          refine ⟨⟨u, hu_V'⟩, fun x hx y hy => ?_⟩
          change x ∈ Γ'.V at hx
          change y ∈ Γ'.V at hy
          rw [hV'] at hx hy
          obtain ⟨W⟩ := hConn.2 x hx.1 y hy.1
          exact deleteLeaf_walk hΓ he hlink hw_ne hw_bd hleaf hx hy W
        have hbd' : Γ'.V ∩ bd S = ∅ :=
          subset_empty_iff.mp ((inter_subset_inter_left _ (hV' ▸ sdiff_subset)).trans
            (subset_empty_iff.mpr hbd))
        have hR_eq : Γ.R.ncard = Γ'.R.ncard :=
          deleteLeaf_R_ncard_eq hS hΓ he hlink hw_ne hw_bd hleaf
        have hlt : Γ'.E.ncard < n := by omega
        have ih' := ih Γ'.E.ncard hlt (Γ := Γ') hΓ' hConn' hbd' rfl
        omega
theorem euler_upper_bound_of_reach_bd (hS : IsClosedDiscSpace S) {Γ : Drawing S}
    (hΓ : Γ.IsProper)
    (hreach : ∀ v ∈ Γ.V, ∃ b ∈ Γ.V ∩ bd S, Nonempty (GraphWalk Γ.toGraph v b)) :
    Γ.V.ncard + Γ.R.ncard ≤ Γ.E.ncard + (Γ.V ∩ bd S).ncard + 1 := by
  classical
  induction hn : Γ.E.ncard using Nat.strong_induction_on generalizing Γ with
  | _ n ih =>
    rcases Γ.E.eq_empty_or_nonempty with hE_emp | hE_ne
    · have hE0 : Γ.E.ncard = 0 := by rw [hE_emp, ncard_empty]
      have hR1 : Γ.R.ncard = 1 := R_ncard_eq_one_of_E_empty hS hΓ hE_emp
      have hV_sub : Γ.V ⊆ Γ.V ∩ bd S := by
        intro v hv
        obtain ⟨b, hb, ⟨W⟩⟩ := hreach v hv
        cases W with
        | nil _ => exact hb
        | cons hl _ =>
          have he : _ ∈ Γ.E := hl.1
          rw [hE_emp] at he
          exact he.elim
      have hV_le : Γ.V.ncard ≤ (Γ.V ∩ bd S).ncard :=
        ncard_le_ncard hV_sub (Γ.finite_V.subset inter_subset_left)
      omega
    · by_cases hred : ∃ e ∈ Γ.E, ∃ u v, Γ.toGraph.IsLink e u v ∧
        (Nonempty (GraphWalk (Γ.deleteEdge e).toGraph u v) ∨
         ((∃ b₁ ∈ Γ.V ∩ bd S, Nonempty (GraphWalk (Γ.deleteEdge e).toGraph u b₁)) ∧
          (∃ b₂ ∈ Γ.V ∩ bd S, Nonempty (GraphWalk (Γ.deleteEdge e).toGraph v b₂))))
      · obtain ⟨e, he, u, v, hlink, hred_e⟩ := hred
        let Γ' := Γ.deleteEdge e
        have hsub : Γ'.IsSubdrawing Γ := deleteEdge_isSubdrawing Γ e
        have hΓ' : Γ'.IsProper := deleteEdge_isProper hΓ e
        have hV' : Γ'.V = Γ.V := deleteEdge_V Γ e
        have hE' : Γ'.E = Γ.E \ {e} := deleteEdge_E Γ e
        have hE_card : Γ'.E.ncard + 1 = Γ.E.ncard := by
          rw [hE']
          exact ncard_sdiff_singleton_add_one he Γ.finite_edges
        have hreach' : ∀ x ∈ Γ'.V, ∃ b ∈ Γ'.V ∩ bd S, Nonempty (GraphWalk Γ'.toGraph x b) := by
          rw [hV']
          rcases hred_e with huv | ⟨hu_bd, hv_bd⟩
          · intro x hx
            obtain ⟨b, hb, ⟨W⟩⟩ := hreach x hx
            exact ⟨b, hb, deleteEdge_walk_of_ends_reachable hlink huv W⟩
          · have hwalk_bd : ∀ {a c : S}, GraphWalk Γ.toGraph a c →
                (∃ b ∈ Γ.V ∩ bd S, Nonempty (GraphWalk Γ'.toGraph c b)) →
                ∃ b ∈ Γ.V ∩ bd S, Nonempty (GraphWalk Γ'.toGraph a b) := by
              intro a c W₀ hc
              induction W₀ with
              | nil _ => exact hc
              | @cons a z c f hl rest ih_w =>
                have hz := ih_w hc
                by_cases hfe : f = e
                · subst f
                  have hpair : ({a, z} : Set S) = {u, v} := hl.2.2.2.symm.trans hlink.2.2.2
                  have ha_uv : a = u ∨ a = v := by
                    have : a ∈ ({u, v} : Set S) := hpair ▸ mem_insert a {z}
                    simpa using this
                  rcases ha_uv with rfl | rfl
                  · exact hu_bd
                  · exact hv_bd
                · obtain ⟨b, hb, ⟨W_zb⟩⟩ := hz
                  have hf' : f ∈ Γ'.E := by rw [hE']; exact ⟨hl.1, hfe⟩
                  have hl' : Γ'.toGraph.IsLink f a z := (hsub.isLink_iff hf').mpr hl
                  exact ⟨b, hb, ⟨.cons hl' W_zb⟩⟩
            intro x hx
            obtain ⟨b, hb, ⟨W⟩⟩ := hreach x hx
            have hb_V' : b ∈ Γ'.toGraph.vertexSet := by change b ∈ Γ'.V; rw [hV']; exact hb.1
            exact hwalk_bd W ⟨b, hb, ⟨.nil hb_V'⟩⟩
        have hR_le : Γ.R.ncard ≤ Γ'.R.ncard + 1 := deleteEdge_R_ncard_le hS hΓ he
        have hlt : Γ'.E.ncard < n := by omega
        have ih' := ih Γ'.E.ncard hlt (Γ := Γ') hΓ' hreach' rfl
        rw [hV'] at ih'
        omega
      · have hno : ∀ e ∈ Γ.E, ∀ u v, Γ.toGraph.IsLink e u v →
            ¬ Nonempty (GraphWalk (Γ.deleteEdge e).toGraph u v) ∧
            ¬ ((∃ b₁ ∈ Γ.V ∩ bd S, Nonempty (GraphWalk (Γ.deleteEdge e).toGraph u b₁)) ∧
               (∃ b₂ ∈ Γ.V ∩ bd S, Nonempty (GraphWalk (Γ.deleteEdge e).toGraph v b₂))) := by
          intro e he u v hl
          exact ⟨fun h1 => hred ⟨e, he, u, v, hl, Or.inl h1⟩,
            fun h2 => hred ⟨e, he, u, v, hl, Or.inr h2⟩⟩
        obtain ⟨e, he, w, u, hw_ne, ⟨hw_V, hw_bd⟩, hlink, hleaf⟩ :=
          exists_internal_leaf_of_no_redundant_edge hE_ne hno
        let Γ' := Γ.span (Γ.V \ {w}) (Γ.E \ {e})
        obtain ⟨hV', hE', _, hΓ', _, _, _, _⟩ :=
          deleteLeaf_props hΓ he hlink hw_ne hw_bd hleaf
        have hV_card : Γ'.V.ncard + 1 = Γ.V.ncard := by
          rw [hV']
          exact ncard_sdiff_singleton_add_one hw_V Γ.finite_V
        have hE_card : Γ'.E.ncard + 1 = Γ.E.ncard := by
          rw [hE']
          exact ncard_sdiff_singleton_add_one he Γ.finite_edges
        have hVbd_eq : Γ'.V ∩ bd S = Γ.V ∩ bd S := by
          rw [hV']
          ext x
          simp only [mem_inter_iff, mem_sdiff, mem_singleton_iff]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hxw => hw_bd (hxw ▸ h.2)⟩, h.2⟩⟩
        have hreach' : ∀ x ∈ Γ'.V, ∃ b ∈ Γ'.V ∩ bd S, Nonempty (GraphWalk Γ'.toGraph x b) := by
          intro x hx
          rw [hV'] at hx
          obtain ⟨b, hb, ⟨W⟩⟩ := hreach x hx.1
          have hb' : b ∈ Γ'.V ∩ bd S := by rwa [hVbd_eq]
          have hb_diff : b ∈ Γ.V \ {w} := by rw [← hV']; exact hb'.1
          exact ⟨b, hb', deleteLeaf_walk hΓ he hlink hw_ne hw_bd hleaf hx hb_diff W⟩
        have hR_eq : Γ.R.ncard = Γ'.R.ncard :=
          deleteLeaf_R_ncard_eq hS hΓ he hlink hw_ne hw_bd hleaf
        have hlt : Γ'.E.ncard < n := by omega
        have ih' := ih Γ'.E.ncard hlt (Γ := Γ') hΓ' hreach' rfl
        rw [hVbd_eq] at ih'
        omega
omit [T2Space S] in
theorem ncard_eq_of_isDualPointSet {C V U : Set S} (hC : IsOArc C) (hV_sub : V ⊆ C)
    (hV_fin : V.Finite) (hU : IsDualPointSet C V U) : U.ncard = V.ncard := by
  classical
  have hle_univ : ∀ {V₀ U₀ : Set Circle}, V₀.Finite →
      IsDualPointSet (univ : Set Circle) V₀ U₀ → V₀.ncard ≤ U₀.ncard := by
    intro V₀ U₀ hV₀ hU₀
    have hU₀_fin : U₀.Finite := finite_of_isDualPointSet_univ hV₀ hU₀
    rcases V₀.eq_empty_or_nonempty with rfl | hne
    · rw [ncard_empty]
      exact Nat.zero_le _
    · have hex : ∀ v : Circle, ∃ u : Circle, v ∈ V₀ → U₀ ∩ nextSegment V₀ v = {u} := by
        intro v
        by_cases hv : v ∈ V₀
        · obtain ⟨u, hu⟩ := exists_unique_mem_nextSegment_of_isDualPointSet hV₀ hU₀ hv
          exact ⟨u, fun _ => hu⟩
        · exact ⟨v, fun h => (hv h).elim⟩
      choose f hf using hex
      have hf_maps : MapsTo f V₀ U₀ := by
        intro v hv
        have : f v ∈ U₀ ∩ nextSegment V₀ v := by rw [hf v hv]; exact mem_singleton _
        exact this.1
      have hf_inj : InjOn f V₀ := by
        intro v₁ hv₁ v₂ hv₂ heq
        have h1 : f v₁ ∈ U₀ ∩ nextSegment V₀ v₁ := by rw [hf v₁ hv₁]; exact mem_singleton _
        have h2 : f v₁ ∈ U₀ ∩ nextSegment V₀ v₂ := by rw [heq, hf v₂ hv₂]; exact mem_singleton _
        have hu_compl : f v₁ ∈ V₀ᶜ := ((hU₀.2 hne).1 h1.1).2
        obtain ⟨v, _, huniq⟩ := exists_unique_nextSegment_of_mem_compl hV₀ hne hu_compl
        exact (huniq v₁ ⟨hv₁, h1.2⟩).trans (huniq v₂ ⟨hv₂, h2.2⟩).symm
      exact ncard_le_ncard_of_injOn f hf_maps hf_inj hU₀_fin
  have hU_sub : U ⊆ C := (isDualPointSet_subset_diff hU).trans sdiff_subset
  obtain ⟨φ⟩ := hC
  have hinj := injective_oArcMap φ
  let V₀ := oArcMap φ ⁻¹' V
  let U₀ := oArcMap φ ⁻¹' U
  have hV_eq : oArcMap φ '' V₀ = V :=
    image_preimage_eq_of_subset (hV_sub.trans (range_oArcMap φ).symm.subset)
  have hU_eq : oArcMap φ '' U₀ = U :=
    image_preimage_eq_of_subset (hU_sub.trans (range_oArcMap φ).symm.subset)
  have hV₀_fin : V₀.Finite := Finite.of_finite_image (by rwa [hV_eq]) hinj.injOn
  have hU₀ : IsDualPointSet (univ : Set Circle) V₀ U₀ := by
    rwa [← isDualPointSet_oArcMap_iff φ, hV_eq, hU_eq]
  have hU₀_fin : U₀.Finite := finite_of_isDualPointSet_univ hV₀_fin hU₀
  have hU₀_symm : IsDualPointSet (univ : Set Circle) U₀ V₀ :=
    isDualPointSet_univ_symm hV₀_fin hU₀
  have hcard_eq : U₀.ncard = V₀.ncard :=
    le_antisymm (hle_univ hU₀_fin hU₀_symm) (hle_univ hV₀_fin hU₀)
  rw [← hU_eq, ← hV_eq, hinj.injOn.ncard_image, hinj.injOn.ncard_image, hcard_eq]
theorem dual_region_injective_on_V (hS : IsClosedDiscSpace S) {G G_dual : Drawing S}
    (hG : G.IsProper) (hConn : IsGraphConnected G.toGraph)
    (hDual_prop : G_dual.IsProper)
    (hDual_V_unique : ∀ r ∈ G.R, ∃! w, w ∈ r ∧ w ∈ G_dual.V)
    (hDual_V_in_R : ∀ w ∈ G_dual.V, ∃ r ∈ G.R, w ∈ r)
    (hDual_bd : IsDualPointSet (bd S) (G.V ∩ bd S) (G_dual.V ∩ bd S))
    (edgeEquiv : G.E ≃ G_dual.E)
    (hedge : ∀ e : G.E,
      ((edgeEquiv e).1 ∩ G.U = (edgeEquiv e).1 ∩ e.1) ∧
      (e.1 ∩ G_dual.U = e.1 ∩ (edgeEquiv e).1) ∧
      ((edgeEquiv e).1 ∩ e.1).ncard = 1 ∧
      (∀ r' ∈ G_dual.R, G_dual.EdgeRegionIncident (edgeEquiv e).1 r' → (r' ∩ e.1).Nonempty)) :
    ∀ v₁ ∈ G.V, ∀ v₂ ∈ G.V,
      connectedComponentIn (univ \ G_dual.U) v₁ = connectedComponentIn (univ \ G_dual.U) v₂ →
        v₁ = v₂ := by
  classical
  have : LocallyPathConnectedSpace S := locallyPathConnectedSpace_of_isClosedDiscSpace hS
  obtain ⟨φ_disc⟩ := hS
  have : ConnectedSpace ClosedUnitDisc :=
    Subtype.connectedSpace ((convex_closedBall (0 : EuclideanPlane) 1).isConnected ⟨0, by simp⟩)
  have : PreconnectedSpace S := (φ_disc.surjective.connectedSpace φ_disc.continuous).toPreconnectedSpace
  have hS : IsClosedDiscSpace S := ⟨φ_disc⟩
  have hdisj_V_U : Disjoint G.V G_dual.U := by
    refine disjoint_left.mpr fun v hv hvU => ?_
    by_cases hvVd : v ∈ G_dual.V
    · obtain ⟨r, hr, hvr⟩ := hDual_V_in_R v hvVd
      exact region_subset hr hvr (G.V_subset_U hv)
    · obtain ⟨e', he', hve'⟩ := G_dual.exists_edge_of_mem hvU hvVd
      let e := edgeEquiv.symm ⟨e', he'⟩
      have he_eq : (edgeEquiv e).1 = e' :=
        congrArg Subtype.val (edgeEquiv.apply_symm_apply ⟨e', he'⟩)
      have hmem : v ∈ (edgeEquiv e).1 ∩ G.U := ⟨he_eq ▸ hve', G.V_subset_U hv⟩
      rw [(hedge e).1] at hmem
      exact (e.2.2.1 hmem.2).2 hv
  let compV : S → Set S := fun v => connectedComponentIn (univ \ G_dual.U) v
  have hcompV_mem : ∀ {v : S}, v ∈ G.V → compV v ∈ G_dual.R ∧ v ∈ compV v := by
    intro v hv
    have hv_compl : v ∈ univ \ G_dual.U := ⟨mem_univ v, disjoint_left.mp hdisj_V_U hv⟩
    exact ⟨⟨v, hv_compl, rfl⟩, mem_connectedComponentIn hv_compl⟩
  have hsurj_R : G_dual.R ⊆ compV '' G.V := by
    intro r_dual hr_dual
    by_cases hex : ∃ e' ∈ G_dual.E, G_dual.EdgeRegionIncident e' r_dual
    · obtain ⟨e', he', hinc⟩ := hex
      let e := edgeEquiv.symm ⟨e', he'⟩
      have he_eq : (edgeEquiv e).1 = e' :=
        congrArg Subtype.val (edgeEquiv.apply_symm_apply ⟨e', he'⟩)
      obtain ⟨_, he2, he3, he4⟩ := hedge e
      rw [he_eq] at he2 he3 he4
      obtain ⟨γ, hγ, h0, h1, hinj, himg, _, _⟩ := exists_edge_param_isLink G e.2
      obtain ⟨p, hp_eq⟩ := ncard_eq_one.mp he3
      have hp_mem : p ∈ e' ∩ e.1 := by rw [hp_eq]; exact mem_singleton p
      have hp_e' : p ∈ e' := hp_mem.1
      have hp_e : p ∈ e.1 := hp_mem.2
      have he_GdU : e.1 ∩ G_dual.U = {p} := by rw [he2, inter_comm, hp_eq]
      rw [← himg] at hp_e
      obtain ⟨t₀, ht₀, rfl⟩ := hp_e
      have hIco_sub : γ '' Ico 0 t₀ ⊆ univ \ G_dual.U := by
        rintro _ ⟨t, ht, rfl⟩
        refine ⟨mem_univ _, fun htU => ?_⟩
        by_cases ht0 : t = 0
        · subst ht0; exact disjoint_left.mp hdisj_V_U h0 htU
        · have ht_Ioo : t ∈ Ioo (0 : unitInterval) 1 :=
            ⟨unitInterval.pos_iff_ne_zero.mpr ht0, ht.2.trans ht₀.2⟩
          have hmem : γ t ∈ e.1 ∩ G_dual.U := ⟨himg ▸ mem_image_of_mem γ ht_Ioo, htU⟩
          rw [he_GdU, mem_singleton_iff] at hmem
          exact ht.2.ne (hinj ht_Ioo ht₀ hmem)
      have hIco_comp : γ '' Ico 0 t₀ ⊆ compV (γ 0) :=
        (isPreconnected_Ico.image γ hγ.continuousOn).subset_connectedComponentIn
          ⟨0, left_mem_Ico.mpr ht₀.1, rfl⟩ hIco_sub
      have hIoc_sub : γ '' Ioc t₀ 1 ⊆ univ \ G_dual.U := by
        rintro _ ⟨t, ht, rfl⟩
        refine ⟨mem_univ _, fun htU => ?_⟩
        by_cases ht1 : t = 1
        · subst ht1; exact disjoint_left.mp hdisj_V_U h1 htU
        · have ht_Ioo : t ∈ Ioo (0 : unitInterval) 1 :=
            ⟨ht₀.1.trans ht.1, unitInterval.lt_one_iff_ne_one.mpr ht1⟩
          have hmem : γ t ∈ e.1 ∩ G_dual.U := ⟨himg ▸ mem_image_of_mem γ ht_Ioo, htU⟩
          rw [he_GdU, mem_singleton_iff] at hmem
          exact ht.1.ne' (hinj ht_Ioo ht₀ hmem)
      have hIoc_comp : γ '' Ioc t₀ 1 ⊆ compV (γ 1) :=
        (isPreconnected_Ioc.image γ hγ.continuousOn).subset_connectedComponentIn
          ⟨1, right_mem_Ioc.mpr ht₀.2, rfl⟩ hIoc_sub
      obtain ⟨x, hx_r', hx_e⟩ := he4 r_dual hr_dual hinc
      have hxU : x ∉ G_dual.U := region_subset hr_dual hx_r'
      rw [← himg] at hx_e
      obtain ⟨t, ht, rfl⟩ := hx_e
      have hne : t ≠ t₀ := fun h => hxU (h ▸ (he'.2.1 hp_e').1)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hxu := hIco_comp ⟨t, ⟨unitInterval.nonneg t, hlt⟩, rfl⟩
        exact ⟨γ 0, h0, (region_eq_of_mem hr_dual (hcompV_mem h0).1 hx_r' hxu).symm⟩
      · have hxv := hIoc_comp ⟨t, ⟨hgt, unitInterval.le_one t⟩, rfl⟩
        exact ⟨γ 1, h1, (region_eq_of_mem hr_dual (hcompV_mem h1).1 hx_r' hxv).symm⟩
    · have hfront : closure r_dual \ r_dual ⊆ G_dual.U := by
        rintro y ⟨hy_cl, hy_not_r⟩
        by_contra hyU
        obtain ⟨r', hr', hyr'⟩ := exists_region_of_notMem hyU
        obtain ⟨w, hwr', hwr⟩ := mem_closure_iff.mp hy_cl r' (region_isOpen hr') hyr'
        exact hy_not_r (region_eq_of_mem hr' hr_dual hwr' hwr ▸ hyr')
      have hAll_conn : IsPreconnected (univ \ G_dual.V) :=
        disc_isPreconnected_sdiff_finite hS isOpen_univ isPreconnected_univ G_dual.finite_V
      obtain ⟨x₀, hx₀⟩ := region_nonempty hr_dual
      have hx₀_in : x₀ ∈ (univ \ G_dual.V) ∩ r_dual :=
        ⟨⟨mem_univ x₀, fun hxV => region_subset hr_dual hx₀ (G_dual.V_subset_U hxV)⟩, hx₀⟩
      have hsub_all : univ \ G_dual.V ⊆ r_dual := by
        intro x hx
        by_contra hxr
        by_cases hxcl : x ∈ closure r_dual
        · have hxU : x ∈ G_dual.U := hfront ⟨hxcl, hxr⟩
          obtain ⟨e', he', hxe'⟩ := G_dual.exists_edge_of_mem hxU hx.2
          exact hex ⟨e', he', he', hr_dual, x, hxe', hxcl⟩
        · obtain ⟨w, -, hwr, hwcl⟩ :=
            hAll_conn r_dual (closure r_dual)ᶜ (region_isOpen hr_dual) isClosed_closure.isOpen_compl
              (fun y hy => by
                by_cases hyr : y ∈ r_dual
                · exact Or.inl hyr
                · exact Or.inr fun hycl => by
                    have hyU : y ∈ G_dual.U := hfront ⟨hycl, hyr⟩
                    obtain ⟨e', he', hye'⟩ := G_dual.exists_edge_of_mem hyU hy.2
                    exact hex ⟨e', he', he', hr_dual, y, hye', hycl⟩)
              ⟨x₀, hx₀_in⟩ ⟨x, hx, hxcl⟩
          exact hwcl (subset_closure hwr)
      obtain ⟨v₀, hv₀⟩ := hConn.1
      have hv₀_r : v₀ ∈ r_dual :=
        hsub_all ⟨mem_univ v₀, fun hvVd => disjoint_left.mp hdisj_V_U hv₀ (G_dual.V_subset_U hvVd)⟩
      exact ⟨v₀, hv₀,
        (region_eq_of_mem hr_dual (hcompV_mem hv₀).1 hv₀_r (hcompV_mem hv₀).2).symm⟩
  have himg_eq : compV '' G.V = G_dual.R := by
    refine Subset.antisymm ?_ hsurj_R
    rintro _ ⟨v, hv, rfl⟩
    exact (hcompV_mem hv).1
  let ρ : S → Set S := fun w => connectedComponentIn (univ \ G.U) w
  have hρ_inj : InjOn ρ G_dual.V := by
    intro w₁ hw₁ w₂ hw₂ heq
    obtain ⟨r₁, hr₁, hw₁r⟩ := hDual_V_in_R w₁ hw₁
    obtain ⟨r₂, hr₂, hw₂r⟩ := hDual_V_in_R w₂ hw₂
    have hρ1 : ρ w₁ = r₁ :=
      region_eq_of_mem ⟨w₁, ⟨mem_univ _, region_subset hr₁ hw₁r⟩, rfl⟩ hr₁
        (mem_connectedComponentIn ⟨mem_univ _, region_subset hr₁ hw₁r⟩) hw₁r
    have hρ2 : ρ w₂ = r₂ :=
      region_eq_of_mem ⟨w₂, ⟨mem_univ _, region_subset hr₂ hw₂r⟩, rfl⟩ hr₂
        (mem_connectedComponentIn ⟨mem_univ _, region_subset hr₂ hw₂r⟩) hw₂r
    have hr_eq : r₁ = r₂ := hρ1.symm.trans (heq.trans hρ2)
    subst hr_eq
    obtain ⟨w, _, hw_uniq⟩ := hDual_V_unique r₁ hr₁
    exact (hw_uniq w₁ ⟨hw₁r, hw₁⟩).trans (hw_uniq w₂ ⟨hw₂r, hw₂⟩).symm
  have hρ_img : ρ '' G_dual.V = G.R := by
    ext r
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨r', hr', hwr'⟩ := hDual_V_in_R w hw
      have hρw : ρ w = r' :=
        region_eq_of_mem ⟨w, ⟨mem_univ _, region_subset hr' hwr'⟩, rfl⟩ hr'
          (mem_connectedComponentIn ⟨mem_univ _, region_subset hr' hwr'⟩) hwr'
      exact hρw ▸ hr'
    · intro hr
      obtain ⟨w, ⟨hwr, hwV⟩, _⟩ := hDual_V_unique r hr
      refine ⟨w, hwV, ?_⟩
      exact region_eq_of_mem ⟨w, ⟨mem_univ _, region_subset hr hwr⟩, rfl⟩ hr
        (mem_connectedComponentIn ⟨mem_univ _, region_subset hr hwr⟩) hwr
  have hV_dual_card : G_dual.V.ncard = G.R.ncard := by
    rw [← hρ_img, hρ_inj.ncard_image]
  have hE_dual_card : G_dual.E.ncard = G.E.ncard := by
    have henc : G.E.encard = G_dual.E.encard := encard_congr edgeEquiv
    exact (congrArg ENat.toNat henc).symm
  have hbd_card : (G_dual.V ∩ bd S).ncard = (G.V ∩ bd S).ncard :=
    ncard_eq_of_isDualPointSet hS.isOArc_bd inter_subset_right
      (G.finite_V.subset inter_subset_left) hDual_bd
  obtain ⟨p₀, -, hp₀⟩ :=
    disc_exists_notMem_U hS hG isOpen_univ ⟨φ_disc ⟨0, by simp [ClosedUnitDisc]⟩, mem_univ _⟩
  have hr₀ : connectedComponentIn (univ \ G.U) p₀ ∈ G.R := ⟨p₀, ⟨mem_univ p₀, hp₀⟩, rfl⟩
  obtain ⟨w₀, ⟨_, hw₀_V⟩, _⟩ := hDual_V_unique _ hr₀
  have hDual_V_ne : G_dual.V.Nonempty := ⟨w₀, hw₀_V⟩
  have hV_le_R : G.V.ncard ≤ G_dual.R.ncard := by
    rcases (G.V ∩ bd S).eq_empty_or_nonempty with hbd_emp | ⟨b₀, hb₀⟩
    · have hup := euler_upper_bound_of_bd_empty hS hG hConn hbd_emp
      have hlow := (euler_lower_bound hS hDual_prop).2 hDual_V_ne
      omega
    · have hreach : ∀ v ∈ G.V, ∃ b ∈ G.V ∩ bd S, Nonempty (GraphWalk G.toGraph v b) :=
        fun v hv => ⟨b₀, hb₀, hConn.2 v hv b₀ hb₀.1⟩
      have hup := euler_upper_bound_of_reach_bd hS hG hreach
      have hlow := (euler_lower_bound hS hDual_prop).1
      omega
  have hR_le_V : G_dual.R.ncard ≤ G.V.ncard := by
    rw [← himg_eq]
    exact ncard_image_le G.finite_V
  have hcard_eq : (compV '' G.V).ncard = G.V.ncard := by
    rw [himg_eq]
    omega
  have hinj : InjOn compV G.V := injOn_of_ncard_image_eq hcard_eq G.finite_V
  exact fun v₁ hv₁ v₂ hv₂ heq => hinj hv₁ hv₂ heq
end GraphMinor.GM06
end
section
namespace GraphMinor.GM06
open Set Function Topology Metric unitInterval Complex GraphMinor.Surface GraphMinor.GM11

variable {S : Type} [TopologicalSpace S]
private theorem isClosed_of_isLine [T2Space S] {L : Set S} (h : IsLine L) : IsClosed L := by
  obtain ⟨φ⟩ := h
  exact (isCompact_iff_compactSpace.mpr φ.compactSpace).isClosed
private theorem IsLineWithEnds.left_mem {L : Set S} {a b : S} (h : IsLineWithEnds L a b) :
    a ∈ L := by
  obtain ⟨f, h0, _⟩ := h
  exact h0 ▸ (f 0).2
private theorem IsLineWithEnds.right_mem {L : Set S} {a b : S} (h : IsLineWithEnds L a b) :
    b ∈ L := by
  obtain ⟨f, _, h1⟩ := h
  exact h1 ▸ (f 1).2
private theorem IsLineWithEnds.isLine {L : Set S} {a b : S} (h : IsLineWithEnds L a b) :
    IsLine L := by
  obtain ⟨f, _, _⟩ := h
  exact ⟨f⟩
def discBall (h : S → ℂ) (w : S) (δ : ℝ) : Set S :=
  {x : S | dist (h x) (h w) ≤ δ}
def discOpenBall (h : S → ℂ) (w : S) (δ : ℝ) : Set S :=
  {x : S | dist (h x) (h w) < δ}
def discSphere (h : S → ℂ) (w : S) (δ : ℝ) : Set S :=
  {x : S | dist (h x) (h w) = δ} \ bd S
theorem isClosed_discBall {h : S → ℂ} (hh : Continuous h) (w : S) (δ : ℝ) :
    IsClosed (discBall h w δ) :=
  isClosed_le (hh.dist continuous_const) continuous_const
theorem isOpen_discOpenBall {h : S → ℂ} (hh : Continuous h) (w : S) (δ : ℝ) :
    IsOpen (discOpenBall h w δ) :=
  isOpen_lt (hh.dist continuous_const) continuous_const
omit [TopologicalSpace S] in
theorem discOpenBall_subset_discBall (h : S → ℂ) (w : S) (δ : ℝ) :
    discOpenBall h w δ ⊆ discBall h w δ :=
  fun _ hx => le_of_lt (show dist _ _ < δ from hx)
theorem discSphere_subset_discBall (h : S → ℂ) (w : S) (δ : ℝ) :
    discSphere h w δ ⊆ discBall h w δ :=
  fun _ hx => le_of_eq (show dist _ _ = δ from hx.1)
omit [TopologicalSpace S] in
theorem mem_discOpenBall_self (h : S → ℂ) (w : S) {δ : ℝ} (hδ : 0 < δ) :
    w ∈ discOpenBall h w δ := by
  simp [discOpenBall, hδ]
theorem exists_discBall_subset_of_isOpen [CompactSpace S] {h : S → ℂ}
    (hh : Continuous h) (hinj : Function.Injective h) {U : Set S} (hU : IsOpen U)
    {w : S} (hw : w ∈ U) :
    ∃ δ > 0, discBall h w δ ⊆ U := by
  have hK : IsCompact (h '' Uᶜ) := (hU.isClosed_compl.isCompact).image hh
  have hw_not : h w ∉ h '' Uᶜ := by
    rintro ⟨x, hx, hxw⟩
    exact hx (hinj hxw ▸ hw)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl (h w) hw_not
  refine ⟨ε / 2, half_pos hε, fun x hx => ?_⟩
  by_contra hxU
  have hx_mem : h x ∈ ball (h w) ε :=
    mem_ball.mpr (lt_of_le_of_lt hx (half_lt_self hε))
  exact hball hx_mem ⟨x, hxU, rfl⟩
theorem exists_uniform_discBall_radius (hS : IsClosedDiscSpace S) {G : Drawing S}
    (hProper : G.IsProper) {h : S → ℂ} (hh : Continuous h) (hinj : Function.Injective h)
    (w_of : G.R → S) (hw_in : ∀ r : G.R, w_of r ∈ r.1) :
    ∃ δ > 0, δ < 1 / 2 ∧ ∀ r : G.R, discBall h (w_of r) δ ⊆ r.1 := by
  classical
  have : CompactSpace S := compactSpace_of_isClosedDiscSpace hS
  have : LocallyPathConnectedSpace S := locallyPathConnectedSpace_of_isClosedDiscSpace hS
  have hR_fin : G.R.Finite := disc_finite_R hS G hProper
  have : Finite G.R := hR_fin.to_subtype
  have hex : ∀ r : G.R, ∃ δ > 0, discBall h (w_of r) δ ⊆ r.1 :=
    fun r => exists_discBall_subset_of_isOpen hh hinj (region_isOpen r.2) (hw_in r)
  choose δ_of hδ_pos hδ_sub using hex
  have h_all : ∀ F : Finset G.R, ∃ δ > 0, δ < 1 / 2 ∧
      ∀ r ∈ F, discBall h (w_of r) δ ⊆ r.1 := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      exact ⟨1 / 4, by norm_num, by norm_num, fun _ hr => False.elim (Finset.notMem_empty _ hr)⟩
    | insert r₀ F _ ih =>
      obtain ⟨δ₁, hδ₁_pos, hδ₁_lt, hδ₁_sub⟩ := ih
      refine ⟨min δ₁ (δ_of r₀), lt_min hδ₁_pos (hδ_pos r₀),
        lt_of_le_of_lt (min_le_left _ _) hδ₁_lt, ?_⟩
      intro r' hr'
      rcases Finset.mem_insert.mp hr' with rfl | hr'
      · exact fun x hx => hδ_sub r' (le_trans (show dist _ _ ≤ _ from hx) (min_le_right _ _))
      · exact fun x hx => hδ₁_sub r' hr' (le_trans (show dist _ _ ≤ _ from hx) (min_le_left _ _))
  let _ : Fintype G.R := Fintype.ofFinite G.R
  obtain ⟨δ, hδ_pos, hδ_lt, hδ_sub⟩ := h_all Finset.univ
  exact ⟨δ, hδ_pos, hδ_lt, fun r => hδ_sub r (Finset.mem_univ r)⟩
noncomputable def radMap (h : S → ℂ) (g : ℂ → S) (w y : S) (t : I) : S :=
  g ((1 - (t : ℝ)) • h w + (t : ℝ) • h y)
omit [TopologicalSpace S] in
theorem radMap_arg_mem_closedBall {h : S → ℂ}
    (hmem : ∀ x : S, h x ∈ closedBall (0 : ℂ) 1) (w y : S) (t : I) :
    (1 - (t : ℝ)) • h w + (t : ℝ) • h y ∈ closedBall (0 : ℂ) 1 :=
  convex_closedBall (0 : ℂ) 1 (hmem w) (hmem y)
    (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))
omit [TopologicalSpace S] in
theorem h_radMap {h : S → ℂ} {g : ℂ → S}
    (hmem : ∀ x : S, h x ∈ closedBall (0 : ℂ) 1)
    (hgr : ∀ z ∈ closedBall (0 : ℂ) 1, h (g z) = z) (w y : S) (t : I) :
    h (radMap h g w y t) = (1 - (t : ℝ)) • h w + (t : ℝ) • h y :=
  hgr _ (radMap_arg_mem_closedBall hmem w y t)
omit [TopologicalSpace S] in
theorem radMap_zero {h : S → ℂ} {g : ℂ → S} (hgl : ∀ x : S, g (h x) = x) (w y : S) :
    radMap h g w y 0 = w := by
  simp [radMap, hgl]
omit [TopologicalSpace S] in
theorem radMap_one {h : S → ℂ} {g : ℂ → S} (hgl : ∀ x : S, g (h x) = x) (w y : S) :
    radMap h g w y 1 = y := by
  simp [radMap, hgl]
omit [TopologicalSpace S] in
theorem dist_h_radMap {h : S → ℂ} {g : ℂ → S}
    (hmem : ∀ x : S, h x ∈ closedBall (0 : ℂ) 1)
    (hgr : ∀ z ∈ closedBall (0 : ℂ) 1, h (g z) = z) (w y : S) (t : I) :
    dist (h (radMap h g w y t)) (h w) = (t : ℝ) * dist (h y) (h w) := by
  rw [h_radMap hmem hgr, dist_eq_norm, dist_eq_norm]
  have heq : (1 - (t : ℝ)) • h w + (t : ℝ) • h y - h w = (t : ℝ) • (h y - h w) := by
    module
  rw [heq, norm_smul, Real.norm_of_nonneg t.2.1]
theorem radMap_notMem_bd {h : S → ℂ} {g : ℂ → S}
    (hmem : ∀ x : S, h x ∈ closedBall (0 : ℂ) 1)
    (hgr : ∀ z ∈ closedBall (0 : ℂ) 1, h (g z) = z)
    (hball_iff : ∀ x : S, x ∉ bd S ↔ h x ∈ ball (0 : ℂ) 1)
    (w : S) {y : S} (hy : y ∉ bd S) {t : I} (ht : (0 : I) < t) :
    radMap h g w y t ∉ bd S := by
  rw [hball_iff, h_radMap hmem hgr, mem_ball_zero_iff]
  have hw_norm : ‖h w‖ ≤ 1 := mem_closedBall_zero_iff.mp (hmem w)
  have hy_norm : ‖h y‖ < 1 := mem_ball_zero_iff.mp ((hball_iff y).mp hy)
  have ht_pos : (0 : ℝ) < t := ht
  have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  calc
    ‖(1 - (t : ℝ)) • h w + (t : ℝ) • h y‖
      ≤ ‖(1 - (t : ℝ)) • h w‖ + ‖(t : ℝ) • h y‖ := norm_add_le _ _
    _ = (1 - (t : ℝ)) * ‖h w‖ + (t : ℝ) * ‖h y‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ht1, Real.norm_of_nonneg t.2.1]
    _ < (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 := by
      nlinarith
    _ = 1 := by ring
theorem isArcMap_radMap {h : S → ℂ} {g : ℂ → S}
    (hinj : Function.Injective h)
    (hg : ContinuousOn g (closedBall (0 : ℂ) 1))
    (hmem : ∀ x : S, h x ∈ closedBall (0 : ℂ) 1)
    (hgr : ∀ z ∈ closedBall (0 : ℂ) 1, h (g z) = z)
    {w y : S} (hyw : y ≠ w) :
    IsArcMap (radMap h g w y) := by
  refine ⟨hg.comp_continuous (by fun_prop) (radMap_arg_mem_closedBall hmem w y), ?_⟩
  intro s t hst
  have h1 : h (radMap h g w y s) = h (radMap h g w y t) := congrArg h hst
  rw [h_radMap hmem hgr, h_radMap hmem hgr] at h1
  have h2 : ((s : ℝ) - (t : ℝ)) • (h y - h w) = 0 := by
    calc
      ((s : ℝ) - (t : ℝ)) • (h y - h w)
        = ((1 - (s : ℝ)) • h w + (s : ℝ) • h y) - ((1 - (t : ℝ)) • h w + (t : ℝ) • h y) := by
          module
      _ = 0 := sub_eq_zero.mpr h1
  have hne : h y - h w ≠ 0 := sub_ne_zero.mpr (hinj.ne hyw)
  have h3 : (s : ℝ) - (t : ℝ) = 0 := (smul_eq_zero.mp h2).resolve_right hne
  exact Subtype.ext (sub_eq_zero.mp h3)
theorem isLineWithEnds_range_radMap [T2Space S] {h : S → ℂ} {g : ℂ → S}
    (hinj : Function.Injective h)
    (hg : ContinuousOn g (closedBall (0 : ℂ) 1))
    (hmem : ∀ x : S, h x ∈ closedBall (0 : ℂ) 1)
    (hgl : ∀ x : S, g (h x) = x)
    (hgr : ∀ z ∈ closedBall (0 : ℂ) 1, h (g z) = z)
    {w y : S} (hyw : y ≠ w) :
    IsLineWithEnds (range (radMap h g w y)) y w := by
  have harc := isArcMap_radMap hinj hg hmem hgr hyw
  have hL := IsArcMap.isLineWithEnds harc
  rw [radMap_zero hgl, radMap_one hgl] at hL
  exact Surface.IsLineWithEnds.symm hL
theorem range_radMap_subset_discBall {h : S → ℂ} {g : ℂ → S}
    (hmem : ∀ x : S, h x ∈ closedBall (0 : ℂ) 1)
    (hgr : ∀ z ∈ closedBall (0 : ℂ) 1, h (g z) = z)
    {w y : S} {δ : ℝ} (hy : y ∈ discSphere h w δ) :
    range (radMap h g w y) ⊆ discBall h w δ := by
  rintro _ ⟨t, rfl⟩
  show dist (h (radMap h g w y t)) (h w) ≤ δ
  rw [dist_h_radMap hmem hgr, hy.1]
  have hδ : 0 ≤ δ := by rw [← hy.1]; exact dist_nonneg
  nlinarith [t.2.1, t.2.2]
theorem range_radMap_inter_discSphere {h : S → ℂ} {g : ℂ → S}
    (hmem : ∀ x : S, h x ∈ closedBall (0 : ℂ) 1)
    (hgl : ∀ x : S, g (h x) = x)
    (hgr : ∀ z ∈ closedBall (0 : ℂ) 1, h (g z) = z)
    {w y : S} {δ : ℝ} (hδ : 0 < δ) (hy : y ∈ discSphere h w δ) :
    range (radMap h g w y) ∩ discSphere h w δ = {y} := by
  ext x
  simp only [mem_inter_iff, mem_range, mem_singleton_iff]
  constructor
  · rintro ⟨⟨t, rfl⟩, hx_sph, -⟩
    change dist (h (radMap h g w y t)) (h w) = δ at hx_sph
    rw [dist_h_radMap hmem hgr, hy.1] at hx_sph
    have ht1 : (t : ℝ) = 1 := by nlinarith
    have ht : t = 1 := Subtype.ext ht1
    rw [ht, radMap_one hgl]
  · rintro rfl
    exact ⟨⟨1, radMap_one hgl w x⟩, hy⟩
omit [TopologicalSpace S] in
theorem range_radMap_inter_eq_singleton {h : S → ℂ} {g : ℂ → S}
    (hinj : Function.Injective h)
    (hmem : ∀ x : S, h x ∈ closedBall (0 : ℂ) 1)
    (hgl : ∀ x : S, g (h x) = x)
    (hgr : ∀ z ∈ closedBall (0 : ℂ) 1, h (g z) = z)
    {w y₁ y₂ : S} {δ : ℝ} (hδ : 0 < δ)
    (hy₁ : dist (h y₁) (h w) = δ) (hy₂ : dist (h y₂) (h w) = δ) (hne : y₁ ≠ y₂) :
    range (radMap h g w y₁) ∩ range (radMap h g w y₂) = {w} := by
  ext x
  simp only [mem_inter_iff, mem_range, mem_singleton_iff]
  constructor
  · rintro ⟨⟨s, rfl⟩, ⟨t, hst⟩⟩
    have hd : dist (h (radMap h g w y₁ s)) (h w) = dist (h (radMap h g w y₂ t)) (h w) := by
      rw [hst]
    rw [dist_h_radMap hmem hgr, dist_h_radMap hmem hgr, hy₁, hy₂] at hd
    have hst_eq : (s : ℝ) = (t : ℝ) := mul_right_cancel₀ hδ.ne' hd
    by_cases hs0 : (s : ℝ) = 0
    · have hs : s = 0 := Subtype.ext hs0
      rw [hs, radMap_zero hgl]
    · have h1 : h (radMap h g w y₂ t) = h (radMap h g w y₁ s) := congrArg h hst
      rw [h_radMap hmem hgr, h_radMap hmem hgr, ← hst_eq] at h1
      have h2 : (s : ℝ) • (h y₂ - h y₁) = 0 := by
        calc
          (s : ℝ) • (h y₂ - h y₁)
            = ((1 - (s : ℝ)) • h w + (s : ℝ) • h y₂) - ((1 - (s : ℝ)) • h w + (s : ℝ) • h y₁) := by
              module
          _ = 0 := sub_eq_zero.mpr h1
      have h3 : h y₂ - h y₁ = 0 := (smul_eq_zero.mp h2).resolve_left hs0
      exact False.elim (hne (hinj (sub_eq_zero.mp h3).symm))
  · rintro rfl
    exact ⟨⟨0, radMap_zero hgl x y₁⟩, ⟨0, radMap_zero hgl x y₂⟩⟩
noncomputable def zStub (sgn : Bool) (t : I) : ℂ :=
  (t : ℝ) • (if sgn then Complex.I / 2 else -Complex.I / 2)
theorem zStub_zero (sgn : Bool) : zStub sgn 0 = 0 := by
  simp [zStub]
theorem norm_zStub (sgn : Bool) (t : I) : ‖zStub sgn t‖ = (t : ℝ) / 2 := by
  simp only [zStub, norm_smul, Real.norm_of_nonneg t.2.1]
  cases sgn <;> simp <;> ring
theorem zStub_mem_ball_one (sgn : Bool) (t : I) :
    zStub sgn t ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_zStub]
  linarith [t.2.2]
theorem zStub_mem_closedBall_one (sgn : Bool) (t : I) :
    zStub sgn t ∈ closedBall (0 : ℂ) 1 :=
  ball_subset_closedBall (zStub_mem_ball_one sgn t)
theorem zStub_re (sgn : Bool) (t : I) : (zStub sgn t).re = 0 := by
  cases sgn <;> simp [zStub]
theorem zStub_im (sgn : Bool) (t : I) :
    (zStub sgn t).im = if sgn then (t : ℝ) / 2 else -(t : ℝ) / 2 := by
  cases sgn <;> simp [zStub] <;> ring
theorem zStub_im_eq_zero_iff (sgn : Bool) (t : I) :
    (zStub sgn t).im = 0 ↔ t = 0 := by
  rw [zStub_im, Subtype.ext_iff]
  cases sgn <;> simp
theorem zStub_injective (sgn : Bool) : Function.Injective (zStub sgn) := by
  intro s t h
  have him := congrArg Complex.im h
  rw [zStub_im, zStub_im] at him
  cases sgn <;> simp only [ite_true, Bool.false_eq_true, ite_false] at him <;>
    exact Subtype.ext (by linarith)
theorem continuous_zStub (sgn : Bool) : Continuous (zStub sgn) := by
  unfold zStub
  fun_prop
theorem isArcMap_stub {φ : ℂ → S} (hφc : ContinuousOn φ (closedBall (0 : ℂ) 1))
    (hφi : InjOn φ (closedBall (0 : ℂ) 1)) (sgn : Bool) :
    IsArcMap (fun t : I => φ (zStub sgn t)) := by
  refine ⟨hφc.comp_continuous (continuous_zStub sgn) (zStub_mem_closedBall_one sgn), ?_⟩
  intro s t hst
  exact zStub_injective sgn
    (hφi (zStub_mem_closedBall_one sgn s) (zStub_mem_closedBall_one sgn t) hst)
omit [TopologicalSpace S] in
theorem stub_inter_stub_opposite {φ : ℂ → S} (hφi : InjOn φ (closedBall (0 : ℂ) 1)) :
    range (fun t : I => φ (zStub true t)) ∩ range (fun t : I => φ (zStub false t)) = {φ 0} := by
  ext x
  simp only [mem_inter_iff, mem_range, mem_singleton_iff]
  constructor
  · rintro ⟨⟨s, rfl⟩, ⟨t, hst⟩⟩
    have hz := hφi (zStub_mem_closedBall_one false t) (zStub_mem_closedBall_one true s) hst
    have him := congrArg Complex.im hz
    rw [zStub_im, zStub_im] at him
    simp only [Bool.false_eq_true, ↓reduceIte] at him
    have hs0 : (s : ℝ) = 0 := by linarith [s.2.1, t.2.1]
    have hs : s = 0 := Subtype.ext hs0
    rw [hs, zStub_zero]
  · rintro rfl
    exact ⟨⟨0, by simp [zStub_zero]⟩, ⟨0, by simp [zStub_zero]⟩⟩
theorem connectedComponentIn_sdiff_biUnion_arcs (hS : IsClosedDiscSpace S) {G : Drawing S}
    {α : Type} [DecidableEq α] (F : Finset α)
    (J : α → Set S) (v : α → S)
    (hJ_line : ∀ a ∈ F, IsLine (J a))
    (hJ_U : ∀ a ∈ F, J a ∩ G.U ⊆ {v a})
    (hJ_bd : ∀ a ∈ F, J a ∩ bd S ⊆ {v a})
    (hJ_inter : ∀ a ∈ F, ∀ b ∈ F, b ≠ a → J a ∩ J b ⊆ {v a})
    {r : Set S} (hr : r ∈ G.R)
    {x y : S} (hx : x ∈ (r \ bd S) \ ⋃ a ∈ F, J a) (hy : y ∈ (r \ bd S) \ ⋃ a ∈ F, J a) :
    y ∈ connectedComponentIn ((r \ bd S) \ ⋃ a ∈ F, J a) x := by
  have : T2Space S := t2Space_of_isClosedDiscSpace hS
  have hmain : y ∈ connectedComponentIn ((univ \ bd S) \ (G.U ∪ ⋃ a ∈ F, J a)) x := by
    induction F using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty]
      exact mem_connectedComponentIn_sdiff_bd_of_region hS hr hx.1 hy.1
    | insert a₀ F ha₀ ih =>
      have hJ_line' : ∀ a ∈ F, IsLine (J a) := fun a ha => hJ_line a (Finset.mem_insert_of_mem ha)
      have hJ_U' : ∀ a ∈ F, J a ∩ G.U ⊆ {v a} := fun a ha => hJ_U a (Finset.mem_insert_of_mem ha)
      have hJ_bd' : ∀ a ∈ F, J a ∩ bd S ⊆ {v a} := fun a ha => hJ_bd a (Finset.mem_insert_of_mem ha)
      have hJ_inter' : ∀ a ∈ F, ∀ b ∈ F, b ≠ a → J a ∩ J b ⊆ {v a} :=
        fun a ha b hb hne => hJ_inter a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hne
      have hx' : x ∈ (r \ bd S) \ ⋃ a ∈ F, J a :=
        ⟨hx.1, fun h => hx.2 (by rw [Finset.set_biUnion_insert]; exact Or.inr h)⟩
      have hy' : y ∈ (r \ bd S) \ ⋃ a ∈ F, J a :=
        ⟨hy.1, fun h => hy.2 (by rw [Finset.set_biUnion_insert]; exact Or.inr h)⟩
      have h_ih := ih hJ_line' hJ_U' hJ_bd' hJ_inter' hx' hy'
      let K : Set S := G.U ∪ ⋃ a ∈ F, J a
      have hK_cl : IsClosed K :=
        G.isClosed_U.union (F.finite_toSet.isClosed_biUnion fun a ha => isClosed_of_isLine (hJ_line' a ha))
      have ha₀_mem : a₀ ∈ insert a₀ F := Finset.mem_insert_self a₀ F
      have hJK : J a₀ ∩ K ⊆ {v a₀} := by
        rintro z ⟨hzJ, hzU | hzF⟩
        · exact hJ_U a₀ ha₀_mem ⟨hzJ, hzU⟩
        · obtain ⟨b, hbF, hzb⟩ := mem_iUnion₂.mp hzF
          have hba : b ≠ a₀ := fun h => ha₀ (h ▸ hbF)
          exact hJ_inter a₀ ha₀_mem b (Finset.mem_insert_of_mem hbF) hba ⟨hzJ, hzb⟩
      have hx_in : x ∈ (univ \ bd S) \ (K ∪ J a₀) := by
        refine ⟨⟨mem_univ x, hx.1.2⟩, ?_⟩
        rintro ((hxU | hxF) | hxJ₀)
        · exact region_subset hr hx.1.1 hxU
        · exact hx'.2 hxF
        · exact hx.2 (by rw [Finset.set_biUnion_insert]; exact Or.inl hxJ₀)
      have hy_in : y ∈ (univ \ bd S) \ (K ∪ J a₀) := by
        refine ⟨⟨mem_univ y, hy.1.2⟩, ?_⟩
        rintro ((hyU | hyF) | hyJ₀)
        · exact region_subset hr hy.1.1 hyU
        · exact hy'.2 hyF
        · exact hy.2 (by rw [Finset.set_biUnion_insert]; exact Or.inl hyJ₀)
      have h_step :=
        disc_sdiff_arc_connectedComponentIn hS hK_cl (hJ_line a₀ ha₀_mem) hJK
          (hJ_bd a₀ ha₀_mem) hx_in hy_in h_ih
      have heq : K ∪ J a₀ = G.U ∪ ⋃ a ∈ insert a₀ F, J a := by
        dsimp [K]
        rw [Finset.set_biUnion_insert, union_assoc, union_comm (⋃ a ∈ F, J a) (J a₀)]
      rwa [heq] at h_step
  let C := connectedComponentIn ((univ \ bd S) \ (G.U ∪ ⋃ a ∈ F, J a)) x
  have hC_sub : C ⊆ (univ \ bd S) \ (G.U ∪ ⋃ a ∈ F, J a) := connectedComponentIn_subset _ _
  have hx_C : x ∈ C := mem_connectedComponentIn
    ⟨⟨mem_univ x, hx.1.2⟩, fun h => h.elim (region_subset hr hx.1.1) hx.2⟩
  have hC_disj_U : Disjoint C G.U :=
    disjoint_left.mpr fun z hz hzU => (hC_sub hz).2 (Or.inl hzU)
  have hC_r : C ⊆ r :=
    subset_region hr isPreconnected_connectedComponentIn hC_disj_U hx_C hx.1.1
  have hC_target : C ⊆ (r \ bd S) \ ⋃ a ∈ F, J a :=
    fun z hz => ⟨⟨hC_r hz, (hC_sub hz).1.2⟩, fun hzF => (hC_sub hz).2 (Or.inr hzF)⟩
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hx_C hC_target hmain
theorem exists_truncated_spoke_of_connected (hS : IsClosedDiscSpace S)
    {h : S → ℂ} (hh : Continuous h) {w : S} {δ : ℝ}
    {Ω : Set S} (hΩ_open : IsOpen Ω) (hΩ_bd : Disjoint Ω (bd S))
    {stub : I → S} (hstub_arc : IsArcMap stub)
    (hstub_0_not_Ω : stub 0 ∉ Ω)
    (hstub_Ω : range stub \ {stub 0} ⊆ Ω)
    (hstub_ball : Disjoint (range stub) (discBall h w δ))
    {c : S} (hc_ball : c ∈ discOpenBall h w δ)
    (hconn : c ∈ connectedComponentIn Ω (stub 1)) :
    ∃ (T A_far : Set S) (y : S) (u₀ : I),
      IsLineWithEnds T (stub 0) y ∧
      y ∈ discSphere h w δ ∧
      T \ {stub 0} ⊆ Ω ∧
      T ∩ discBall h w δ = {y} ∧
      (0 : I) < u₀ ∧
      IsClosed A_far ∧
      stub 0 ∉ A_far ∧
      T = stub '' Icc 0 u₀ ∪ A_far := by
  have : T2Space S := t2Space_of_isClosedDiscSpace hS
  have : LocallyPathConnectedSpace S := locallyPathConnectedSpace_of_isClosedDiscSpace hS
  have h1_ne_0 : stub 1 ≠ stub 0 := fun heq => by
    exact zero_ne_one (hstub_arc.2 heq.symm)
  have h1_Ω : stub 1 ∈ Ω := hstub_Ω ⟨⟨1, rfl⟩, h1_ne_0⟩
  have hcomp_open : IsOpen (connectedComponentIn Ω (stub 1)) := hΩ_open.connectedComponentIn
  have hcomp_pc : IsPathConnected (connectedComponentIn Ω (stub 1)) :=
    hcomp_open.isConnected_iff_isPathConnected.mp
      ⟨⟨stub 1, mem_connectedComponentIn h1_Ω⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨P, hP⟩ := hcomp_pc.joinedIn (stub 1) (mem_connectedComponentIn h1_Ω) c hconn
  have h1_ne_c : stub 1 ≠ c := fun heq =>
    disjoint_left.mp hstub_ball ⟨1, rfl⟩ (heq ▸ discOpenBall_subset_discBall h w δ hc_ball)
  obtain ⟨α, hα_cont, hα_inj, hα0, hα1, hα_sub⟩ :=
    exists_arc_of_path P.continuous (by simpa using h1_ne_c)
  have hα0' : α 0 = stub 1 := by simpa using hα0
  have hα1' : α 1 = c := by simpa using hα1
  have hα_arc : IsArcMap α := ⟨hα_cont, hα_inj⟩
  have hα_Ω : range α ⊆ Ω := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨s, hs⟩ := hα_sub ⟨t, rfl⟩
    rw [← hs]
    exact connectedComponentIn_subset _ _ (hP s)
  let S_hit : Set I := α ⁻¹' discBall h w δ
  have hS_hit_cl : IsClosed S_hit := (isClosed_discBall hh w δ).preimage hα_cont
  have h1_hit : (1 : I) ∈ S_hit := by
    show α 1 ∈ discBall h w δ
    rw [hα1']
    exact discOpenBall_subset_discBall h w δ hc_ball
  obtain ⟨τ, hτ_mem, hτ_min⟩ := hS_hit_cl.isCompact.exists_isLeast ⟨1, h1_hit⟩
  have h0_not_hit : (0 : I) ∉ S_hit := by
    show α 0 ∉ discBall h w δ
    rw [hα0']
    exact disjoint_left.mp hstub_ball ⟨1, rfl⟩
  have hτ_pos : (0 : I) < τ :=
    lt_of_le_of_ne (unitInterval.nonneg τ) (fun heq => h0_not_hit (heq ▸ hτ_mem))
  have hτ_pos' : (0 : ℝ) < τ := hτ_pos
  have hbefore_τ : ∀ t : I, t < τ → α t ∉ discBall h w δ :=
    fun t hlt ht => not_le.mpr hlt (hτ_min ht)
  let y : S := α τ
  have hy_Ω : y ∈ Ω := hα_Ω ⟨τ, rfl⟩
  have hy_sph : y ∈ discSphere h w δ := by
    refine ⟨le_antisymm hτ_mem ?_, disjoint_left.mp hΩ_bd hy_Ω⟩
    by_contra hlt
    push Not at hlt
    have hopen_pre : IsOpen (α ⁻¹' discOpenBall h w δ) :=
      (isOpen_discOpenBall hh w δ).preimage hα_cont
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen_pre τ hlt
    let t' : ℝ := max 0 ((τ : ℝ) - ε / 2)
    have ht'_mem : t' ∈ Icc (0 : ℝ) 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (by linarith [τ.2.2])⟩
    let t_sub : I := ⟨t', ht'_mem⟩
    have ht_lt : t_sub < τ := by
      show max 0 ((τ : ℝ) - ε / 2) < (τ : ℝ)
      exact max_lt hτ_pos' (by linarith)
    have ht_in_ball : t_sub ∈ ball τ ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have h1 : (τ : ℝ) - ε / 2 ≤ t' := le_max_right _ _
      have h2 : t' < (τ : ℝ) := ht_lt
      rw [abs_of_neg (by linarith)]
      linarith
    exact hbefore_τ t_sub ht_lt (discOpenBall_subset_discBall h w δ (hball ht_in_ball))
  let α₁ : I → S := pieceA α 0 τ
  have hα₁_arc : IsArcMap α₁ := isArcMap_pieceA hα_arc le_rfl hτ_pos' τ.2.2
  have hα₁_0 : α₁ 0 = stub 1 := by
    dsimp [α₁]
    rw [pieceA_zero]
    exact (extI_coe α 0).trans hα0'
  have hα₁_1 : α₁ 1 = y := by dsimp [α₁]; rw [pieceA_one, extI_coe]
  have hα₁_range : range α₁ = α '' Icc 0 τ := by
    dsimp [α₁]
    rw [range_pieceA α le_rfl hτ_pos'.le τ.2.2]
    ext z
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans τ.2.2⟩
      exact ⟨⟨r, hrI⟩, hr, (extI_of_mem α hrI).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t.1, ht, extI_coe α t⟩
  have hα₁_Ω : range α₁ ⊆ Ω := by
    rw [hα₁_range]
    exact (image_subset_range α _).trans hα_Ω
  have hα₁_ball : ∀ s : I, α₁ s ∈ discBall h w δ ↔ s = 1 := by
    intro s
    constructor
    · intro hs
      have hs_mem : α₁ s ∈ range α₁ := mem_range_self s
      rw [hα₁_range] at hs_mem
      obtain ⟨t, ht, hts⟩ := hs_mem
      have ht_in : t ∈ S_hit := by
        show α t ∈ discBall h w δ
        rw [hts]
        exact hs
      have ht_ge : τ ≤ t := hτ_min ht_in
      have ht_eq : t = τ := le_antisymm ht.2 ht_ge
      subst ht_eq
      exact hα₁_arc.2 (hts.symm.trans hα₁_1.symm)
    · rintro rfl
      rw [hα₁_1]
      exact discSphere_subset_discBall h w δ hy_sph
  let S_stub : Set I := α₁ ⁻¹' range stub
  have hstub_cl : IsClosed (range stub) := (isCompact_range hstub_arc.1).isClosed
  have hS_stub_cl : IsClosed S_stub := hstub_cl.preimage hα₁_arc.1
  have h0_stub : (0 : I) ∈ S_stub := by
    show α₁ 0 ∈ range stub
    rw [hα₁_0]
    exact ⟨1, rfl⟩
  obtain ⟨s₀, hs₀_mem, hs₀_max⟩ := hS_stub_cl.isCompact.exists_isGreatest ⟨0, h0_stub⟩
  have h1_not_stub : (1 : I) ∉ S_stub := by
    show α₁ 1 ∉ range stub
    rw [hα₁_1]
    exact fun hy_stub => disjoint_left.mp hstub_ball hy_stub (discSphere_subset_discBall h w δ hy_sph)
  have hs₀_lt : s₀ < (1 : I) :=
    lt_of_le_of_ne (unitInterval.le_one s₀) (fun heq => h1_not_stub (heq ▸ hs₀_mem))
  have hs₀_lt' : (s₀ : ℝ) < 1 := hs₀_lt
  have hafter_s₀ : ∀ s : I, s₀ < s → α₁ s ∉ range stub :=
    fun s hgt hs => not_le.mpr hgt (hs₀_max hs)
  obtain ⟨u₀, hu₀_eq⟩ : α₁ s₀ ∈ range stub := hs₀_mem
  have hu₀_pos : (0 : I) < u₀ := by
    refine lt_of_le_of_ne (unitInterval.nonneg u₀) fun heq => ?_
    have h_in_Ω : α₁ s₀ ∈ Ω := hα₁_Ω ⟨s₀, rfl⟩
    rw [← hu₀_eq, ← heq] at h_in_Ω
    exact hstub_0_not_Ω h_in_Ω
  have hu₀_pos' : (0 : ℝ) < u₀ := hu₀_pos
  let β₀ : I → S := pieceA stub 0 u₀
  let α₂ : I → S := pieceA α₁ s₀ 1
  have hβ₀_arc : IsArcMap β₀ := isArcMap_pieceA hstub_arc le_rfl hu₀_pos' u₀.2.2
  have hα₂_arc : IsArcMap α₂ := isArcMap_pieceA hα₁_arc s₀.2.1 hs₀_lt' le_rfl
  have hβ₀_0 : β₀ 0 = stub 0 := by
    dsimp [β₀]
    rw [pieceA_zero]
    exact extI_coe stub 0
  have hβ₀_1 : β₀ 1 = stub u₀ := by dsimp [β₀]; rw [pieceA_one, extI_coe]
  have hα₂_0 : α₂ 0 = stub u₀ := by dsimp [α₂]; rw [pieceA_zero, extI_coe, hu₀_eq]
  have hα₂_1 : α₂ 1 = y := by
    dsimp [α₂]
    rw [pieceA_one]
    exact (extI_coe α₁ 1).trans hα₁_1
  have hβ₀_range : range β₀ = stub '' Icc 0 u₀ := by
    dsimp [β₀]
    rw [range_pieceA stub le_rfl hu₀_pos'.le u₀.2.2]
    ext z
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans u₀.2.2⟩
      exact ⟨⟨r, hrI⟩, hr, (extI_of_mem stub hrI).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t.1, ht, extI_coe stub t⟩
  have hα₂_range : range α₂ = α₁ '' Icc s₀ 1 := by
    dsimp [α₂]
    rw [range_pieceA α₁ s₀.2.1 hs₀_lt'.le le_rfl]
    ext z
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hrI : r ∈ Icc (0 : ℝ) 1 := ⟨s₀.2.1.trans hr.1, hr.2⟩
      exact ⟨⟨r, hrI⟩, hr, (extI_of_mem α₁ hrI).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t.1, ht, extI_coe α₁ t⟩
  have hβ₀_L : IsLineWithEnds (range β₀) (stub 0) (stub u₀) := by
    have hL := IsArcMap.isLineWithEnds hβ₀_arc
    rwa [hβ₀_0, hβ₀_1] at hL
  have hα₂_L : IsLineWithEnds (range α₂) (stub u₀) y := by
    have hL := IsArcMap.isLineWithEnds hα₂_arc
    rwa [hα₂_0, hα₂_1] at hL
  have hinter : range β₀ ∩ range α₂ = {stub u₀} := by
    rw [hβ₀_range, hα₂_range]
    ext z
    simp only [mem_inter_iff, mem_image, mem_Icc, mem_singleton_iff]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, ⟨s, hs, hsu⟩⟩
      have hs_eq : s = s₀ := by
        refine le_antisymm ?_ hs.1
        by_contra hlt
        push Not at hlt
        exact hafter_s₀ s hlt ⟨u, hsu.symm⟩
      subst hs_eq
      rw [← hsu, hu₀_eq]
    · rintro rfl
      exact ⟨⟨u₀, ⟨unitInterval.nonneg u₀, le_rfl⟩, rfl⟩,
        ⟨s₀, ⟨le_rfl, unitInterval.le_one s₀⟩, hu₀_eq.symm⟩⟩
  have hT_line : IsLineWithEnds (range β₀ ∪ range α₂) (stub 0) y :=
    Surface.IsLineWithEnds.union hβ₀_L hα₂_L hinter
  refine ⟨range β₀ ∪ range α₂, range α₂, y, u₀, hT_line, hy_sph, ?_, ?_, hu₀_pos,
    (isCompact_range hα₂_arc.1).isClosed, ?_, by rw [hβ₀_range]⟩
  · rintro z ⟨hz_mem | hz_mem, hz_ne⟩
    · rw [hβ₀_range] at hz_mem
      obtain ⟨u, _, rfl⟩ := hz_mem
      exact hstub_Ω ⟨⟨u, rfl⟩, hz_ne⟩
    · rw [hα₂_range] at hz_mem
      obtain ⟨s, _, rfl⟩ := hz_mem
      exact hα₁_Ω ⟨s, rfl⟩
  · ext z
    simp only [mem_inter_iff, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨hz_β | hz_α, hz_ball⟩
      · rw [hβ₀_range] at hz_β
        obtain ⟨u, _, rfl⟩ := hz_β
        exact False.elim (disjoint_left.mp hstub_ball ⟨u, rfl⟩ hz_ball)
      · rw [hα₂_range] at hz_α
        obtain ⟨s, _, rfl⟩ := hz_α
        have hs1 : s = 1 := (hα₁_ball s).mp hz_ball
        rw [hs1, hα₁_1]
    · rintro rfl
      exact ⟨Or.inr ⟨1, hα₂_1⟩, discSphere_subset_discBall h w δ hy_sph⟩
  · intro h0_in
    rw [hα₂_range] at h0_in
    obtain ⟨s, _, hs0⟩ := h0_in
    exact hstub_0_not_Ω (hs0 ▸ hα₁_Ω ⟨s, rfl⟩)
theorem isPathConnected_sdiff_right_and_closure [T2Space S] {L : Set S} {u v : S}
    (hL : IsLineWithEnds L u v) :
    u ∈ L \ {v} ∧ IsPathConnected (L \ {v}) ∧ closure (L \ {v}) = L := by
  obtain ⟨f, h0, h1⟩ := hL
  have huv : u ≠ v := fun he => by
    have : f 0 = f 1 := Subtype.ext (by rw [h0, h1, he])
    exact zero_ne_one (f.injective this)
  let g : I → S := fun t => (f t).1
  have hgc : Continuous g := continuous_subtype_val.comp f.continuous
  have hgi : Function.Injective g := fun s t h => f.injective (Subtype.ext h)
  have hg0 : g 0 = u := h0
  have hg1 : g 1 = v := h1
  have hrange : range g = L := by
    ext x
    exact ⟨by rintro ⟨t, rfl⟩; exact (f t).2, fun hx => ⟨f.symm ⟨x, hx⟩, by simp [g]⟩⟩
  have hsdiff : L \ {v} = g '' Ico (0 : I) 1 := by
    ext x
    simp only [mem_sdiff, mem_singleton_iff, mem_image, mem_Ico]
    constructor
    · rintro ⟨hxL, hxv⟩
      rw [← hrange] at hxL
      obtain ⟨t, rfl⟩ := hxL
      refine ⟨t, ⟨unitInterval.nonneg t, lt_of_le_of_ne (unitInterval.le_one t) ?_⟩, rfl⟩
      intro ht1
      exact hxv (ht1 ▸ hg1)
    · rintro ⟨t, ⟨_, ht1⟩, rfl⟩
      refine ⟨hrange ▸ mem_range_self t, fun hgv => ?_⟩
      exact ht1.ne (hgi (hgv.trans hg1.symm))
  have hIco_eq : Ico (0 : I) 1 = projIcc 0 1 zero_le_one '' Ico (0 : ℝ) 1 := by
    ext t
    constructor
    · intro ht
      exact ⟨t.1, ⟨ht.1, ht.2⟩, projIcc_val zero_le_one t⟩
    · rintro ⟨r, hr, rfl⟩
      rw [mem_Ico, ← Subtype.coe_le_coe, ← Subtype.coe_lt_coe,
        projIcc_of_mem zero_le_one (Ico_subset_Icc_self hr)]
      exact hr
  have hIco_pc : IsPathConnected (Ico (0 : I) 1) := by
    rw [hIco_eq]
    exact ((convex_Ico (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩).image continuous_projIcc
  have hL_cl : IsClosed L := hrange ▸ (isCompact_range hgc).isClosed
  refine ⟨⟨hrange ▸ ⟨0, hg0⟩, huv⟩, hsdiff ▸ hIco_pc.image hgc, ?_⟩
  refine Subset.antisymm (closure_minimal sdiff_subset hL_cl) ?_
  rw [hsdiff, ← hrange]
  rintro _ ⟨t, rfl⟩
  have ht_cl : t ∈ closure (Ico (0 : I) 1) := by
    have hsub : Ioo (0 : I) 1 ⊆ Ico (0 : I) 1 := Ioo_subset_Ico_self
    have hcl_Ioo : closure (Ioo (0 : I) 1) = Icc (0 : I) 1 := closure_Ioo zero_ne_one
    exact closure_mono hsub (hcl_Ioo ▸ ⟨unitInterval.nonneg t, unitInterval.le_one t⟩)
  exact map_mem_closure hgc ht_cl fun s hs => ⟨s, hs, rfl⟩
theorem exists_dual_drawing_of_spokes [T2Space S] {G : Drawing S}
    {W : Set S} (hW_fin : W.Finite)
    (m : G.E → S) (w_end : G.E → Bool → S) (H : G.E → Bool → Set S)
    (hm_not_W : ∀ e : G.E, m e ∉ W)
    (hw_mem : ∀ e sgn, w_end e sgn ∈ W)
    (hH_line : ∀ e sgn, IsLineWithEnds (H e sgn) (m e) (w_end e sgn))
    (hH_W : ∀ e sgn, H e sgn ∩ W = {w_end e sgn})
    (hH_opp : ∀ e, H e true ∩ H e false ⊆ {m e, w_end e true})
    (hH_opp_ne : ∀ e, w_end e true ≠ w_end e false → H e true ∩ H e false = {m e})
    (hH_disj : ∀ e₁ e₂ sgn₁ sgn₂, e₁ ≠ e₂ → H e₁ sgn₁ ∩ H e₂ sgn₂ ⊆ W) :
    ∃ (G_dual : Drawing S) (edgeEquiv : G.E ≃ G_dual.E),
      G_dual.V = W ∧
      G_dual.U = W ∪ (⋃ e : G.E, (H e true ∪ H e false)) ∧
      (∀ e : G.E, (edgeEquiv e).1 = (H e true ∪ H e false) \ W) ∧
      (∀ e : G.E, G_dual.toGraph.IsLink (edgeEquiv e).1 (w_end e true) (w_end e false)) := by
  classical
  have : Finite G.E := G.finite_edges.to_subtype
  let _ : Fintype G.E := Fintype.ofFinite G.E
  let K : G.E → Set S := fun e => H e true ∪ H e false
  let eStar : G.E → Set S := fun e => K e \ W
  have hK_cl : ∀ e : G.E, IsClosed (K e) :=
    fun e => (isClosed_of_isLine (IsLineWithEnds.isLine (hH_line e true))).union
      (isClosed_of_isLine (IsLineWithEnds.isLine (hH_line e false)))
  have hK_W : ∀ e : G.E, K e ∩ W = {w_end e true, w_end e false} := by
    intro e
    dsimp [K]
    rw [union_inter_distrib_right, hH_W e true, hH_W e false, pair_comm (w_end e true),
      insert_eq, union_comm]
  have heStar_eq : ∀ e : G.E,
      eStar e = (H e true \ {w_end e true}) ∪ (H e false \ {w_end e false}) := by
    intro e
    ext x
    simp only [eStar, K, mem_sdiff, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨hx | hx, hxW⟩
      · exact Or.inl ⟨hx, fun heq => hxW (heq ▸ hw_mem e true)⟩
      · exact Or.inr ⟨hx, fun heq => hxW (heq ▸ hw_mem e false)⟩
    · rintro (⟨hx, hne⟩ | ⟨hx, hne⟩)
      · refine ⟨Or.inl hx, fun hxW => hne ?_⟩
        have : x ∈ H e true ∩ W := ⟨hx, hxW⟩
        rwa [hH_W e true, mem_singleton_iff] at this
      · refine ⟨Or.inr hx, fun hxW => hne ?_⟩
        have : x ∈ H e false ∩ W := ⟨hx, hxW⟩
        rwa [hH_W e false, mem_singleton_iff] at this
  have hm_eStar : ∀ e : G.E, m e ∈ eStar e := by
    intro e
    rw [heStar_eq]
    exact Or.inl (isPathConnected_sdiff_right_and_closure (hH_line e true)).1
  have heStar_pc : ∀ e : G.E, IsPathConnected (eStar e) := by
    intro e
    rw [heStar_eq]
    obtain ⟨hm1, hpc1, _⟩ := isPathConnected_sdiff_right_and_closure (hH_line e true)
    obtain ⟨hm2, hpc2, _⟩ := isPathConnected_sdiff_right_and_closure (hH_line e false)
    exact hpc1.union hpc2 ⟨m e, hm1, hm2⟩
  have heStar_cl : ∀ e : G.E, closure (eStar e) = K e := by
    intro e
    rw [heStar_eq, closure_union,
      (isPathConnected_sdiff_right_and_closure (hH_line e true)).2.2,
      (isPathConnected_sdiff_right_and_closure (hH_line e false)).2.2]
  have hK_disj : ∀ e₁ e₂ : G.E, e₁ ≠ e₂ → K e₁ ∩ K e₂ ⊆ W := by
    rintro e₁ e₂ hne x ⟨hx1 | hx1, hx2 | hx2⟩
    · exact hH_disj e₁ e₂ true true hne ⟨hx1, hx2⟩
    · exact hH_disj e₁ e₂ true false hne ⟨hx1, hx2⟩
    · exact hH_disj e₁ e₂ false true hne ⟨hx1, hx2⟩
    · exact hH_disj e₁ e₂ false false hne ⟨hx1, hx2⟩
  let U_dual : Set S := W ∪ ⋃ e : G.E, K e
  have hU_sdiff_W : U_dual \ W = ⋃ e : G.E, eStar e := by
    ext x
    simp only [U_dual, eStar, mem_sdiff, mem_union, mem_iUnion]
    constructor
    · rintro ⟨hxW | ⟨e, hxe⟩, hnotW⟩
      · exact False.elim (hnotW hxW)
      · exact ⟨e, hxe, hnotW⟩
    · rintro ⟨e, hxe, hnotW⟩
      exact ⟨Or.inr ⟨e, hxe⟩, hnotW⟩
  have hsub_eStar : ∀ {D : Set S} (e : G.E),
      D ⊆ U_dual \ W → IsPathConnected D → (D ∩ eStar e).Nonempty → D ⊆ eStar e := by
    intro D e hD_sub hD_pc ⟨x₀, hx₀D, hx₀e⟩
    let X : Set S := K e
    let Y : Set S := ⋃ e' ∈ Finset.univ.erase e, K e'
    have hX : IsClosed X := hK_cl e
    have hY : IsClosed Y := (Finset.univ.erase e).finite_toSet.isClosed_biUnion fun e' _ => hK_cl e'
    have hD_XY : D ⊆ X ∪ Y := by
      intro x hx
      have hx_u := hD_sub hx
      rw [hU_sdiff_W, mem_iUnion] at hx_u
      obtain ⟨e', hxe'⟩ := hx_u
      by_cases he' : e' = e
      · subst he'; exact Or.inl hxe'.1
      · exact Or.inr (mem_iUnion₂.mpr ⟨e', Finset.mem_erase.mpr ⟨he', Finset.mem_univ e'⟩, hxe'.1⟩)
    have hdis : ∀ x ∈ D, x ∈ X → x ∉ Y := by
      intro x hx hxX hxY
      obtain ⟨e', he', hxK'⟩ := mem_iUnion₂.mp hxY
      have hne : e ≠ e' := (Finset.mem_erase.mp he').1.symm
      exact (hD_sub hx).2 (hK_disj e e' hne ⟨hxX, hxK'⟩)
    rcases subset_or_subset_of_closed hD_pc.isConnected.isPreconnected hX hY hD_XY hdis with hDX | hDY
    · exact fun x hx => ⟨hDX hx, (hD_sub hx).2⟩
    · exact False.elim (hdis x₀ hx₀D hx₀e.1 (hDY hx₀D))
  have harc_eq : arcComponentsIn (U_dual \ W) = range eStar := by
    ext C
    simp only [mem_range]
    constructor
    · rintro ⟨⟨x₀, hx₀C⟩, hC_sub, hC_pc, hC_max⟩
      have hx₀_u := hC_sub hx₀C
      rw [hU_sdiff_W, mem_iUnion] at hx₀_u
      obtain ⟨e, hx₀e⟩ := hx₀_u
      have hC_sub_e : C ⊆ eStar e := hsub_eStar e hC_sub hC_pc ⟨x₀, hx₀C, hx₀e⟩
      have he_sub_u : eStar e ⊆ U_dual \ W := by
        rw [hU_sdiff_W]; exact subset_iUnion eStar e
      exact ⟨e, hC_max (eStar e) he_sub_u (heStar_pc e) hC_sub_e⟩
    · rintro ⟨e, rfl⟩
      have he_sub_u : eStar e ⊆ U_dual \ W := by
        rw [hU_sdiff_W]; exact subset_iUnion eStar e
      refine ⟨⟨m e, hm_eStar e⟩, he_sub_u, heStar_pc e, fun D hD hD_pc hsub => ?_⟩
      exact Subset.antisymm (hsub_eStar e hD hD_pc ⟨m e, hsub (hm_eStar e), hm_eStar e⟩) hsub
  let G_dual : Drawing S := {
    U := U_dual
    V := W
    V_subset_U := subset_union_left
    isClosed_U := hW_fin.isClosed.union (isClosed_iUnion_of_finite hK_cl)
    finite_V := hW_fin
    finite_edges := by
      rw [harc_eq]
      exact finite_range eStar
    edge_cond := by
      intro C hC
      change C ∈ arcComponentsIn (U_dual \ W) at hC
      rw [harc_eq] at hC
      obtain ⟨e, rfl⟩ := hC
      rw [heStar_cl e, hK_W e]
      by_cases hne : w_end e true ≠ w_end e false
      · left
        refine ⟨w_end e true, w_end e false, hne, rfl, ?_⟩
        exact Surface.IsLineWithEnds.union
          (Surface.IsLineWithEnds.symm (hH_line e true)) (hH_line e false)
          (hH_opp_ne e hne)
      · right
        push Not at hne
        rw [hne, pair_eq_singleton]
        refine ⟨w_end e false, rfl, ?_⟩
        have hL1 : IsLineWithEnds (H e true) (m e) (w_end e false) := hne ▸ hH_line e true
        have hcap : H e true ∩ H e false ⊆ {m e, w_end e false} := hne ▸ hH_opp e
        exact isOArc_union hL1 (hH_line e false) hcap
  }
  have hGd_E : G_dual.E = range eStar := harc_eq
  have heStar_inj : Function.Injective eStar := by
    intro e₁ e₂ heq
    have hm1 : m e₁ ∈ eStar e₂ := heq ▸ hm_eStar e₁
    by_contra hne
    exact hm_not_W e₁ (hK_disj e₁ e₂ hne ⟨(hm_eStar e₁).1, hm1.1⟩)
  let f_equiv : G.E → G_dual.E := fun e => ⟨eStar e, hGd_E ▸ mem_range_self e⟩
  have hf_bij : Function.Bijective f_equiv := by
    refine ⟨fun e₁ e₂ h => heStar_inj (congrArg Subtype.val h), ?_⟩
    rintro ⟨C, hC⟩
    rw [hGd_E] at hC
    obtain ⟨e, rfl⟩ := hC
    exact ⟨e, rfl⟩
  let edgeEquiv : G.E ≃ G_dual.E := Equiv.ofBijective f_equiv hf_bij
  refine ⟨G_dual, edgeEquiv, rfl, rfl, fun e => rfl, fun e => ?_⟩
  refine ⟨(edgeEquiv e).2, hw_mem e true, hw_mem e false, ?_⟩
  change closure (eStar e) ∩ W = {w_end e true, w_end e false}
  rw [heStar_cl e, hK_W e]
theorem exists_isDiscDualDrawing (hS : IsClosedDiscSpace S) {G : Drawing S}
    (hProper : G.IsProper) (hConn : IsGraphConnected G.toGraph) :
    ∃ G_dual : Drawing S, IsDiscDualDrawing G G_dual := by
  classical
  by_cases hE_emp : G.E = ∅
  · exact exists_isDiscDualDrawing_of_edges_empty hS hProper hConn hE_emp
  have hT2 : T2Space S := t2Space_of_isClosedDiscSpace hS
  have : CompactSpace S := compactSpace_of_isClosedDiscSpace hS
  have : LocallyPathConnectedSpace S := locallyPathConnectedSpace_of_isClosedDiscSpace hS
  have hbd_cl : IsClosed (bd S) := isClosed_bd_of_isClosedDiscSpace hS
  obtain ⟨h, g, hh, hinj, hg, hmem, hgl, hgr, _, _, hball_iff⟩ := exists_disc_complex_chart hS
  obtain ⟨W, hW_fin, hW_uniq, hW_in_R, hW_bd⟩ :=
    exists_dual_vertices_of_connected hS hProper hConn
  have hR_fin : G.R.Finite := disc_finite_R hS G hProper
  have : Finite G.R := hR_fin.to_subtype
  have : Finite G.E := G.finite_edges.to_subtype
  let _ : Fintype G.R := Fintype.ofFinite G.R
  let _ : Fintype G.E := Fintype.ofFinite G.E
  choose w_of hw_of_mem hw_of_uniq using fun r : G.R => hW_uniq r.1 r.2
  have hw_in : ∀ r : G.R, w_of r ∈ r.1 := fun r => (hw_of_mem r).1
  have hw_W : ∀ r : G.R, w_of r ∈ W := fun r => (hw_of_mem r).2
  have hW_disj_U : Disjoint W G.U := by
    refine disjoint_left.mpr fun w hw hwU => ?_
    obtain ⟨r, hr, hwr⟩ := hW_in_R w hw
    exact region_subset hr hwr hwU
  obtain ⟨δ, hδ_pos, _, hδ_sub⟩ :=
    exists_uniform_discBall_radius hS hProper hh hinj w_of hw_in
  have hc_exists : ∀ r : G.R, ∃ c : S, c ∈ discOpenBall h (w_of r) δ \ bd S := by
    intro r
    exact open_sdiff_bd_nonempty hS (isOpen_discOpenBall hh (w_of r) δ)
      ⟨w_of r, mem_discOpenBall_self h (w_of r) hδ_pos⟩
  choose c_of hc_of using hc_exists
  choose γ_e hγ_cont hγ_0 hγ_1 hγ_inj hγ_img _ _ using
    fun e : G.E => exists_edge_param_isLink G e.2
  let tLeft : I := ⟨1 / 4, by norm_num, by norm_num⟩
  let tMid : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let tRight : I := ⟨3 / 4, by norm_num, by norm_num⟩
  have htMid_Ioo : tMid ∈ Ioo (0 : I) 1 := ⟨by show (0 : ℝ) < 1 / 2; norm_num, by show (1 / 2 : ℝ) < 1; norm_num⟩
  have htLeft_lt : tLeft < tMid := by show (1 / 4 : ℝ) < 1 / 2; norm_num
  have htMid_lt : tMid < tRight := by show (1 / 2 : ℝ) < 3 / 4; norm_num
  let m_of : G.E → S := fun e => γ_e e tMid
  have hm_mem_e : ∀ e : G.E, m_of e ∈ e.1 :=
    fun e => hγ_img e ▸ mem_image_of_mem (γ_e e) htMid_Ioo
  have hm_mem_U : ∀ e : G.E, m_of e ∈ G.U :=
    fun e => (e.2.2.1 (hm_mem_e e)).1
  have hm_not_bd : ∀ e : G.E, m_of e ∉ bd S :=
    fun e hbd => (e.2.2.1 (hm_mem_e e)).2 (hProper ⟨hbd, hm_mem_U e⟩)
  have hm_not_W : ∀ e : G.E, m_of e ∉ W :=
    fun e hmW => disjoint_left.mp hW_disj_U hmW (hm_mem_U e)
  have hm_inj : Function.Injective m_of := by
    intro e₁ e₂ heq
    by_contra hne
    have hdisj := disjoint_edges_of_ne G e₁.2 e₂.2 (Subtype.coe_ne_coe.mpr hne)
    exact disjoint_left.mp hdisj (hm_mem_e e₁) (heq ▸ hm_mem_e e₂)
  let Voro : G.E → Set S := fun e =>
    ⋂ e' ∈ Finset.univ.erase e, {x : S | dist (h x) (h (m_of e)) < dist (h x) (h (m_of e'))}
  have hVoro_open : ∀ e : G.E, IsOpen (Voro e) := by
    intro e
    exact isOpen_biInter_finset fun e' _ =>
      isOpen_lt (hh.dist continuous_const) (hh.dist continuous_const)
  have hm_Voro : ∀ e : G.E, m_of e ∈ Voro e := by
    intro e
    simp only [Voro, mem_iInter, Finset.mem_erase, Finset.mem_univ, and_true]
    intro e' hne
    show dist (h (m_of e)) (h (m_of e)) < dist (h (m_of e)) (h (m_of e'))
    rw [dist_self, dist_pos]
    exact hinj.ne (hm_inj.ne hne.symm)
  have hVoro_disj : ∀ e₁ e₂ : G.E, e₁ ≠ e₂ → Disjoint (Voro e₁) (Voro e₂) := by
    intro e₁ e₂ hne
    refine disjoint_left.mpr fun x hx1 hx2 => ?_
    have h1 : dist (h x) (h (m_of e₁)) < dist (h x) (h (m_of e₂)) := by
      have := mem_iInter₂.mp hx1 e₂ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ e₂⟩)
      exact this
    have h2 : dist (h x) (h (m_of e₂)) < dist (h x) (h (m_of e₁)) := by
      have := mem_iInter₂.mp hx2 e₁ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ e₁⟩)
      exact this
    exact lt_irrefl _ (h1.trans h2)
  let D_union : Set S := ⋃ r : G.R, discBall h (w_of r) δ
  have hD_union_cl : IsClosed D_union :=
    isClosed_iUnion_of_finite fun r => isClosed_discBall hh (w_of r) δ
  have hD_union_disj_U : Disjoint D_union G.U := by
    refine disjoint_left.mpr ?_
    rintro x ⟨_, ⟨r, rfl⟩, hxr⟩ hxU
    exact region_subset r.2 (hδ_sub r hxr) hxU
  let O_of : G.E → Set S := fun e =>
    Voro e ∩ (G.V ∪ (G.U \ e.1) ∪ D_union ∪ bd S)ᶜ
  have hO_open : ∀ e : G.E, IsOpen (O_of e) := by
    intro e
    refine (hVoro_open e).inter ?_
    exact (((G.finite_V.isClosed.union (isClosed_U_sdiff_edge G e.2)).union hD_union_cl).union
      hbd_cl).isOpen_compl
  have hm_O : ∀ e : G.E, m_of e ∈ O_of e := by
    intro e
    refine ⟨hm_Voro e, ?_⟩
    rintro (((hmV | hm_sdiff) | hmD) | hmbd)
    · exact (e.2.2.1 (hm_mem_e e)).2 hmV
    · exact hm_sdiff.2 (hm_mem_e e)
    · exact disjoint_left.mp hD_union_disj_U hmD (hm_mem_U e)
    · exact hm_not_bd e hmbd
  have hchart_exists : ∀ e : G.E,
      ∃ (φ : ℂ → S) (a b : I), ContinuousOn φ (closedBall 0 1) ∧ InjOn φ (closedBall 0 1) ∧
        tLeft < a ∧ a < tMid ∧ tMid < b ∧ b < tRight ∧ φ 0 = m_of e ∧
        φ '' closedBall (0 : ℂ) 1 ⊆ O_of e \ bd S ∧
        (∀ z ∈ closedBall (0 : ℂ) 1, φ z ∈ G.U ↔ z.im = 0) ∧
        φ '' {z | z ∈ ball (0 : ℂ) 1 ∧ z.im = 0} = γ_e e '' Ioo a b := by
    intro e
    obtain ⟨φ, a, b, hφc, hφi, ha1, ha2, hb1, hb2, hφ0, hφ_sub, hφU, hφ_real, _, _⟩ :=
      disc_exists_edge_chart hS G hProper e.2 (hγ_cont e) (hγ_0 e) (hγ_1 e) (hγ_inj e)
        (hγ_img e) htMid_Ioo htLeft_lt htMid_lt (hO_open e) (hm_O e)
    exact ⟨φ, a, b, hφc, hφi, ha1, ha2, hb1, hb2, hφ0, hφ_sub, hφU, hφ_real⟩
  choose φ_e a_e b_e hφc hφi ha1 ha2 hb1 hb2 hφ0 hφ_sub hφU hφ_real using hchart_exists
  let Half := G.E × Bool
  let stub : Half → I → S := fun a t => φ_e a.1 (zStub a.2 t)
  let Stub : Half → Set S := fun a => range (stub a)
  have hstub_arc : ∀ a : Half, IsArcMap (stub a) :=
    fun a => isArcMap_stub (hφc a.1) (hφi a.1) a.2
  have hstub_0 : ∀ a : Half, stub a 0 = m_of a.1 := by
    intro a; simp [stub, zStub_zero, hφ0]
  have hstub_mem_O : ∀ a : Half, ∀ t : I, stub a t ∈ O_of a.1 \ bd S :=
    fun a t => hφ_sub a.1 ⟨zStub a.2 t, zStub_mem_closedBall_one a.2 t, rfl⟩
  have hstub_U_iff : ∀ a : Half, ∀ t : I, stub a t ∈ G.U ↔ t = 0 := by
    intro a t
    rw [hφU a.1 (zStub a.2 t) (zStub_mem_closedBall_one a.2 t), zStub_im_eq_zero_iff]
  have hStub_U : ∀ a : Half, Stub a ∩ G.U = {m_of a.1} := by
    intro a
    ext x
    simp only [Stub, mem_inter_iff, mem_range, mem_singleton_iff]
    constructor
    · rintro ⟨⟨t, rfl⟩, hxU⟩
      rw [(hstub_U_iff a t).mp hxU, hstub_0]
    · rintro rfl
      exact ⟨⟨0, hstub_0 a⟩, hm_mem_U a.1⟩
  have hStub_bd : ∀ a : Half, Stub a ∩ bd S = ∅ := by
    intro a
    rw [eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨t, rfl⟩, hbd⟩
    exact (hstub_mem_O a t).2 hbd
  have hStub_D : ∀ (a : Half) (r : G.R), Disjoint (Stub a) (discBall h (w_of r) δ) := by
    intro a r
    refine disjoint_left.mpr ?_
    rintro _ ⟨t, rfl⟩ hball
    have hO := (hstub_mem_O a t).1
    exact hO.2 (Or.inl (Or.inr ⟨_, ⟨r, rfl⟩, hball⟩))
  have hStub_inter : ∀ a b : Half, b ≠ a → Stub a ∩ Stub b = if a.1 = b.1 then {m_of a.1} else ∅ := by
    intro a b hne
    by_cases he : a.1 = b.1
    · rw [if_pos he]
      rcases a with ⟨e, sgn₁⟩
      rcases b with ⟨e₂, sgn₂⟩
      dsimp at he
      subst e₂
      have hsgn : sgn₁ ≠ sgn₂ := fun h => hne (Prod.ext rfl h.symm)
      cases sgn₁ <;> cases sgn₂
      · exact False.elim (hsgn rfl)
      · rw [inter_comm, stub_inter_stub_opposite (hφi e), hφ0]
      · rw [stub_inter_stub_opposite (hφi e), hφ0]
      · exact False.elim (hsgn rfl)
    · rw [if_neg he, eq_empty_iff_forall_notMem]
      rintro x ⟨⟨s, rfl⟩, ⟨t, hst⟩⟩
      have hx1 : stub a s ∈ Voro a.1 := (hstub_mem_O a s).1.1
      have hx2 : stub a s ∈ Voro b.1 := hst ▸ (hstub_mem_O b t).1.1
      exact disjoint_left.mp (hVoro_disj a.1 b.1 he) hx1 hx2
  have hr_exists : ∀ a : Half, ∃ r : G.R, ∀ t : I, (0 : I) < t → stub a t ∈ r.1 \ bd S := by
    intro a
    have h1_not_U : stub a 1 ∉ G.U := by
      rw [hstub_U_iff]; exact one_ne_zero
    obtain ⟨r, hr, h1_r⟩ := exists_region_of_notMem h1_not_U
    refine ⟨⟨r, hr⟩, fun t ht => ⟨?_, (hstub_mem_O a t).2⟩⟩
    have hIoc_sub : stub a '' Ioc 0 1 ⊆ univ \ G.U := by
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨mem_univ _, fun hsU => hs.1.ne' ((hstub_U_iff a s).mp hsU)⟩
    have hIoc_conn : IsPreconnected (stub a '' Ioc 0 1) :=
      isPreconnected_Ioc.image (stub a) (hstub_arc a).1.continuousOn
    have hIoc_r : stub a '' Ioc 0 1 ⊆ r :=
      subset_region hr hIoc_conn (disjoint_left.mpr fun z hz => (hIoc_sub hz).2)
        ⟨1, right_mem_Ioc.mpr zero_lt_one, rfl⟩ h1_r
    exact hIoc_r ⟨t, ⟨ht, unitInterval.le_one t⟩, rfl⟩
  choose r_of hr_of using hr_exists
  have h_ind : ∀ F : Finset Half,
      ∃ (T A_far : Half → Set S) (y : Half → S) (u₀ : Half → I),
        (∀ a ∉ F, T a = Stub a) ∧
        (∀ a ∈ F,
          IsLineWithEnds (T a) (m_of a.1) (y a) ∧
          y a ∈ discSphere h (w_of (r_of a)) δ ∧
          T a ∩ discBall h (w_of (r_of a)) δ = {y a} ∧
          (0 : I) < u₀ a ∧
          IsClosed (A_far a) ∧
          m_of a.1 ∉ A_far a ∧
          T a = stub a '' Icc 0 (u₀ a) ∪ A_far a) ∧
        (∀ a : Half,
          IsLine (T a) ∧
          T a \ {m_of a.1} ⊆ (r_of a).1 \ bd S ∧
          T a ∩ G.U = {m_of a.1} ∧
          T a ∩ bd S = ∅ ∧
          (∀ r : G.R, r ≠ r_of a → Disjoint (T a) (discBall h (w_of r) δ)) ∧
          (∀ r : G.R, Disjoint (T a) (discOpenBall h (w_of r) δ)) ∧
          (∀ b : Half, b ≠ a → T a ∩ T b = if a.1 = b.1 then {m_of a.1} else ∅)) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      refine ⟨Stub, fun _ => ∅, fun a => stub a 1, fun _ => 1,
        fun _ _ => rfl, fun _ ha => False.elim (Finset.notMem_empty _ ha), fun a => ?_⟩
      refine ⟨IsLineWithEnds.isLine (IsArcMap.isLineWithEnds (hstub_arc a)), ?_, hStub_U a,
        hStub_bd a, fun r _ => hStub_D a r,
        fun r => (hStub_D a r).mono_right (discOpenBall_subset_discBall h (w_of r) δ),
        fun b hne => hStub_inter a b hne⟩
      rintro _ ⟨⟨t, rfl⟩, hne⟩
      have ht_pos : (0 : I) < t :=
        lt_of_le_of_ne (unitInterval.nonneg t) (fun heq => hne (heq ▸ hstub_0 a))
      exact hr_of a t ht_pos
    | insert a₀ F ha₀_not_F ih =>
      obtain ⟨T, A_far, y, u₀, hT_out, hT_in, hT_all⟩ := ih
      have hT_a₀ : T a₀ = Stub a₀ := hT_out a₀ ha₀_not_F
      let E₀ : Finset Half := Finset.univ.erase a₀
      let r₀ : G.R := r_of a₀
      let Ω : Set S := (r₀.1 \ bd S) \ ⋃ b ∈ E₀, T b
      have hΩ_open : IsOpen Ω := by
        refine ((region_isOpen r₀.2).sdiff hbd_cl).sdiff ?_
        exact E₀.finite_toSet.isClosed_biUnion fun b _ => isClosed_of_isLine (hT_all b).1
      have hΩ_bd : Disjoint Ω (bd S) := disjoint_left.mpr fun _ hx => hx.1.2
      have h0_not_Ω : stub a₀ 0 ∉ Ω := by
        rw [hstub_0]
        intro hm
        exact region_subset r₀.2 hm.1.1 (hm_mem_U a₀.1)
      have hstub_Ω : range (stub a₀) \ {stub a₀ 0} ⊆ Ω := by
        rw [hstub_0]
        rintro x ⟨hx_stub, hx_ne⟩
        have hx_T : x ∈ T a₀ \ {m_of a₀.1} := ⟨hT_a₀.symm ▸ hx_stub, hx_ne⟩
        refine ⟨(hT_all a₀).2.1 hx_T, ?_⟩
        intro hx_union
        obtain ⟨b, hbE₀, hxb⟩ := mem_iUnion₂.mp hx_union
        have hba : b ≠ a₀ := (Finset.mem_erase.mp hbE₀).1
        have hinter : x ∈ T a₀ ∩ T b := ⟨hx_T.1, hxb⟩
        rw [(hT_all a₀).2.2.2.2.2.2 b hba] at hinter
        split_ifs at hinter with heq
        · exact hx_ne hinter
        · exact hinter
      have hc₀_Ω : c_of r₀ ∈ Ω := by
        have hc_in : c_of r₀ ∈ discOpenBall h (w_of r₀) δ \ bd S := hc_of r₀
        refine ⟨⟨hδ_sub r₀ (discOpenBall_subset_discBall h (w_of r₀) δ hc_in.1), hc_in.2⟩, ?_⟩
        intro hx_union
        obtain ⟨b, _, hxb⟩ := mem_iUnion₂.mp hx_union
        exact disjoint_left.mp ((hT_all b).2.2.2.2.2.1 r₀) hxb hc_in.1
      have h1_Ω : stub a₀ 1 ∈ Ω := by
        apply hstub_Ω
        refine ⟨⟨1, rfl⟩, fun heq => ?_⟩
        exact one_ne_zero ((hstub_arc a₀).2 heq)
      have hconn_Ω : c_of r₀ ∈ connectedComponentIn Ω (stub a₀ 1) := by
        refine connectedComponentIn_sdiff_biUnion_arcs hS E₀ T (fun b => m_of b.1)
          (fun b _ => (hT_all b).1)
          (fun b _ => by rw [(hT_all b).2.2.1])
          (fun b _ => by rw [(hT_all b).2.2.2.1]; exact empty_subset _)
          (fun b _ c _ hne => by
            rw [(hT_all b).2.2.2.2.2.2 c hne]
            split_ifs <;> simp)
          r₀.2 h1_Ω hc₀_Ω
      obtain ⟨T_new, A_new, y_new, u_new, hTn_line, hyn_sph, hTn_Ω, hTn_ball,
          hun_pos, hAn_cl, hm_not_An, hTn_eq⟩ :=
        exists_truncated_spoke_of_connected hS hh hΩ_open hΩ_bd (hstub_arc a₀)
          h0_not_Ω hstub_Ω (hStub_D a₀ r₀) (hc_of r₀).1 hconn_Ω
      rw [hstub_0] at hTn_line hTn_Ω hm_not_An
      let T' : Half → Set S := fun a => if a = a₀ then T_new else T a
      let A' : Half → Set S := fun a => if a = a₀ then A_new else A_far a
      let y' : Half → S := fun a => if a = a₀ then y_new else y a
      let u' : Half → I := fun a => if a = a₀ then u_new else u₀ a
      have hTn_0 : m_of a₀.1 ∈ T_new := IsLineWithEnds.left_mem hTn_line
      have hTn_U : T_new ∩ G.U = {m_of a₀.1} := by
        ext x
        simp only [mem_inter_iff, mem_singleton_iff]
        constructor
        · rintro ⟨hxT, hxU⟩
          by_contra hne
          exact region_subset r₀.2 (hTn_Ω ⟨hxT, hne⟩).1.1 hxU
        · rintro rfl
          exact ⟨hTn_0, hm_mem_U a₀.1⟩
      have hTn_bd : T_new ∩ bd S = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        rintro x ⟨hxT, hxbd⟩
        by_cases hxm : x = m_of a₀.1
        · exact hm_not_bd a₀.1 (hxm ▸ hxbd)
        · exact (hTn_Ω ⟨hxT, hxm⟩).1.2 hxbd
      have hTn_D_other : ∀ r : G.R, r ≠ r₀ → Disjoint T_new (discBall h (w_of r) δ) := by
        intro r hne
        refine disjoint_left.mpr fun x hxT hxD => ?_
        by_cases hxm : x = m_of a₀.1
        · exact region_subset r.2 (hδ_sub r hxD) (hxm ▸ hm_mem_U a₀.1)
        · have hx_r₀ : x ∈ r₀.1 := (hTn_Ω ⟨hxT, hxm⟩).1.1
          have hx_r : x ∈ r.1 := hδ_sub r hxD
          exact hne (Subtype.ext (region_eq_of_mem r.2 r₀.2 hx_r hx_r₀))
      have hTn_openBall : ∀ r : G.R, Disjoint T_new (discOpenBall h (w_of r) δ) := by
        intro r
        by_cases hr : r = r₀
        · subst r
          refine disjoint_left.mpr fun x hxT hxB => ?_
          have hx_mem : x ∈ T_new ∩ discBall h (w_of r₀) δ :=
            ⟨hxT, discOpenBall_subset_discBall h (w_of r₀) δ hxB⟩
          rw [hTn_ball, mem_singleton_iff] at hx_mem
          subst hx_mem
          exact ne_of_lt (show dist _ _ < δ from hxB) hyn_sph.1
        · exact (hTn_D_other r hr).mono_right (discOpenBall_subset_discBall h (w_of r) δ)
      have hTn_inter : ∀ b : Half, b ≠ a₀ →
          T_new ∩ T b = if a₀.1 = b.1 then {m_of a₀.1} else ∅ := by
        intro b hba
        have hbE₀ : b ∈ E₀ := Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩
        ext x
        simp only [mem_inter_iff]
        constructor
        · rintro ⟨hxTn, hxTb⟩
          have hxm : x = m_of a₀.1 := by
            by_contra hne
            exact (hTn_Ω ⟨hxTn, hne⟩).2 (mem_iUnion₂.mpr ⟨b, hbE₀, hxTb⟩)
          subst hxm
          have hm_in_b : m_of a₀.1 ∈ T b ∩ G.U := ⟨hxTb, hm_mem_U a₀.1⟩
          rw [(hT_all b).2.2.1, mem_singleton_iff] at hm_in_b
          have heq := hm_inj hm_in_b
          rw [if_pos heq, mem_singleton_iff]
        · intro hx
          split_ifs at hx with heq
          · rw [mem_singleton_iff] at hx
            subst hx
            have hm_b : m_of b.1 ∈ T b := by
              have : m_of b.1 ∈ T b ∩ G.U := by rw [(hT_all b).2.2.1]; rfl
              exact this.1
            exact ⟨hTn_0, heq ▸ hm_b⟩
          · exact False.elim hx
      refine ⟨T', A', y', u', ?_, ?_, ?_⟩
      · intro a ha
        have ha_ne : a ≠ a₀ := fun h => ha (h ▸ Finset.mem_insert_self a₀ F)
        have ha_not_F : a ∉ F := fun h => ha (Finset.mem_insert_of_mem h)
        dsimp [T']
        rw [if_neg ha_ne, hT_out a ha_not_F]
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | haF
        · simp only [T', A', y', u', ↓reduceIte]
          exact ⟨hTn_line, hyn_sph, hTn_ball, hun_pos, hAn_cl, hm_not_An, hTn_eq⟩
        · have ha_ne : a ≠ a₀ := fun h => ha₀_not_F (h ▸ haF)
          simp only [T', A', y', u', ha_ne, ↓reduceIte]
          exact hT_in a haF
      · intro a
        by_cases ha : a = a₀
        · subst a
          have hT'_a₀ : T' a₀ = T_new := by simp [T']
          rw [hT'_a₀]
          refine ⟨IsLineWithEnds.isLine hTn_line,
            fun z hz => (hTn_Ω hz).1,
            hTn_U,
            hTn_bd,
            fun r hr => hTn_D_other r hr,
            fun r => hTn_openBall r,
            fun b hba => ?_⟩
          have hT'_b : T' b = T b := by simp [T', hba]
          rw [hT'_b]
          exact hTn_inter b hba
        · have hT'_a : T' a = T a := by simp [T', ha]
          rw [hT'_a]
          refine ⟨(hT_all a).1, (hT_all a).2.1, (hT_all a).2.2.1, (hT_all a).2.2.2.1,
            (hT_all a).2.2.2.2.1, (hT_all a).2.2.2.2.2.1, fun b hba => ?_⟩
          by_cases hb : b = a₀
          · subst b
            have hT'_a₀ : T' a₀ = T_new := by simp [T']
            rw [hT'_a₀, inter_comm, hTn_inter a (show a ≠ a₀ from ha)]
            by_cases heq : a₀.1 = a.1
            · simp [heq]
            · have heq' : a.1 ≠ a₀.1 := Ne.symm heq
              simp [heq, heq']
          · have hT'_b : T' b = T b := by simp [T', hb]
            rw [hT'_b]
            exact (hT_all a).2.2.2.2.2.2 b hba
  obtain ⟨T, A_far, y, u₀, _, hT_in, hT_all⟩ := h_ind Finset.univ
  have hT_props : ∀ a : Half,
      IsLineWithEnds (T a) (m_of a.1) (y a) ∧
      y a ∈ discSphere h (w_of (r_of a)) δ ∧
      T a ∩ discBall h (w_of (r_of a)) δ = {y a} ∧
      (0 : I) < u₀ a ∧
      IsClosed (A_far a) ∧
      m_of a.1 ∉ A_far a ∧
      T a = stub a '' Icc 0 (u₀ a) ∪ A_far a :=
    fun a => hT_in a (Finset.mem_univ a)
  have hy_inj : Function.Injective y := by
    intro a b hab
    by_contra hne
    have hya : y a ∈ T a \ {m_of a.1} := by
      refine ⟨IsLineWithEnds.right_mem (hT_props a).1, fun heq => ?_⟩
      exact disjoint_left.mp hD_union_disj_U
        ⟨_, ⟨r_of a, rfl⟩, discSphere_subset_discBall h (w_of (r_of a)) δ (hT_props a).2.1⟩
        (heq ▸ hm_mem_U a.1)
    have hyb : y a ∈ T b := hab ▸ IsLineWithEnds.right_mem (hT_props b).1
    have hinter : y a ∈ T a ∩ T b := ⟨hya.1, hyb⟩
    rw [(hT_all a).2.2.2.2.2.2 b (Ne.symm hne)] at hinter
    split_ifs at hinter with heq
    · exact hya.2 hinter
    · exact hinter
  let R_seg : Half → Set S := fun a => range (radMap h g (w_of (r_of a)) (y a))
  let H : G.E → Bool → Set S := fun e sgn => T (e, sgn) ∪ R_seg (e, sgn)
  let w_end : G.E → Bool → S := fun e sgn => w_of (r_of (e, sgn))
  have hy_ne_w : ∀ a : Half, y a ≠ w_of (r_of a) := by
    intro a heq
    have h1 := (hT_props a).2.1.1
    change dist (h (y a)) (h (w_of (r_of a))) = δ at h1
    rw [heq, dist_self] at h1
    exact hδ_pos.ne h1
  have hR_line : ∀ a : Half, IsLineWithEnds (R_seg a) (y a) (w_of (r_of a)) :=
    fun a => isLineWithEnds_range_radMap hinj hg hmem hgl hgr (hy_ne_w a)
  have hR_sub_D : ∀ a : Half, R_seg a ⊆ discBall h (w_of (r_of a)) δ :=
    fun a => range_radMap_subset_discBall hmem hgr (hT_props a).2.1
  have hTR_inter : ∀ a : Half, T a ∩ R_seg a = {y a} := by
    intro a
    refine Subset.antisymm ?_ ?_
    · intro x ⟨hxT, hxR⟩
      have hxD : x ∈ T a ∩ discBall h (w_of (r_of a)) δ := ⟨hxT, hR_sub_D a hxR⟩
      rwa [(hT_props a).2.2.1] at hxD
    · rintro x rfl
      exact ⟨IsLineWithEnds.right_mem (hT_props a).1, IsLineWithEnds.left_mem (hR_line a)⟩
  have hH_line : ∀ e sgn, IsLineWithEnds (H e sgn) (m_of e) (w_end e sgn) :=
    fun e sgn => Surface.IsLineWithEnds.union
      (hT_props (e, sgn)).1 (hR_line (e, sgn)) (hTR_inter (e, sgn))
  have hH_sub_r : ∀ a : Half, H a.1 a.2 \ {m_of a.1} ⊆ (r_of a).1 := by
    rintro a x ⟨hxT | hxR, hne⟩
    · exact ((hT_all a).2.1 ⟨hxT, hne⟩).1
    · exact hδ_sub (r_of a) (hR_sub_D a hxR)
  have hH_U : ∀ e sgn, H e sgn ∩ G.U = {m_of e} := by
    intro e sgn
    ext x
    simp only [mem_inter_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hxH, hxU⟩
      by_contra hne
      exact region_subset (r_of (e, sgn)).2 (hH_sub_r (e, sgn) ⟨hxH, hne⟩) hxU
    · rintro rfl
      exact ⟨Or.inl (IsLineWithEnds.left_mem (hT_props (e, sgn)).1), hm_mem_U e⟩
  have hH_bd : ∀ e sgn, H e sgn ∩ bd S ⊆ {w_end e sgn} := by
    rintro e sgn x ⟨hxT | hxR, hxbd⟩
    · have : x ∈ T (e, sgn) ∩ bd S := ⟨hxT, hxbd⟩
      rw [(hT_all (e, sgn)).2.2.2.1] at this
      exact False.elim this
    · obtain ⟨t, rfl⟩ := hxR
      by_cases ht0 : t = 0
      · subst ht0
        rw [radMap_zero hgl]
        rfl
      · have ht_pos : (0 : I) < t := unitInterval.pos_iff_ne_zero.mpr ht0
        exact False.elim
          (radMap_notMem_bd hmem hgr hball_iff _ (hT_props (e, sgn)).2.1.2 ht_pos hxbd)
  have hH_W : ∀ e sgn, H e sgn ∩ W = {w_end e sgn} := by
    intro e sgn
    ext x
    simp only [mem_inter_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hxH, hxW⟩
      have hne : x ≠ m_of e := fun h => hm_not_W e (h ▸ hxW)
      have hxr : x ∈ (r_of (e, sgn)).1 := hH_sub_r (e, sgn) ⟨hxH, hne⟩
      exact hw_of_uniq (r_of (e, sgn)) x ⟨hxr, hxW⟩
    · rintro rfl
      exact ⟨Or.inr (IsLineWithEnds.right_mem (hR_line (e, sgn))), hw_W (r_of (e, sgn))⟩
  have hTR_disj_other : ∀ a b : Half, a ≠ b → Disjoint (T a) (R_seg b) := by
    intro a b hne
    by_cases hr : r_of a = r_of b
    · refine disjoint_left.mpr fun x hxT hxR => ?_
      have hxD : x ∈ T a ∩ discBall h (w_of (r_of a)) δ :=
        ⟨hxT, hr ▸ hR_sub_D b hxR⟩
      rw [(hT_props a).2.2.1, mem_singleton_iff] at hxD
      subst hxD
      have hy_in : y a ∈ R_seg b ∩ discSphere h (w_of (r_of b)) δ :=
        ⟨hxR, hr ▸ (hT_props a).2.1⟩
      rw [range_radMap_inter_discSphere hmem hgl hgr hδ_pos (hT_props b).2.1,
        mem_singleton_iff] at hy_in
      exact hne (hy_inj hy_in)
    · exact ((hT_all a).2.2.2.2.1 (r_of b) (Ne.symm hr)).mono_right (hR_sub_D b)
  have hRR_inter_other : ∀ a b : Half, a ≠ b →
      R_seg a ∩ R_seg b = if r_of a = r_of b then {w_of (r_of a)} else ∅ := by
    intro a b hne
    by_cases hr : r_of a = r_of b
    · rw [if_pos hr]
      dsimp [R_seg]
      have hyb : dist (h (y b)) (h (w_of (r_of a))) = δ := hr ▸ (hT_props b).2.1.1
      rw [← hr]
      exact range_radMap_inter_eq_singleton hinj hmem hgl hgr hδ_pos
        (hT_props a).2.1.1 hyb (hy_inj.ne hne)
    · rw [if_neg hr, eq_empty_iff_forall_notMem]
      rintro x ⟨hxa, hxb⟩
      have hx_ra : x ∈ (r_of a).1 := hδ_sub (r_of a) (hR_sub_D a hxa)
      have hx_rb : x ∈ (r_of b).1 := hδ_sub (r_of b) (hR_sub_D b hxb)
      exact hr (Subtype.ext (region_eq_of_mem (r_of a).2 (r_of b).2 hx_ra hx_rb))
  have hne_ft : ∀ e : G.E, (e, false) ≠ (e, true) :=
    fun _ h => Bool.false_ne_true (congrArg Prod.snd h)
  have hne_tf : ∀ e : G.E, (e, true) ≠ (e, false) :=
    fun _ h => Bool.false_ne_true (congrArg Prod.snd h).symm
  have hH_opp : ∀ e : G.E, H e true ∩ H e false ⊆ {m_of e, w_end e true} := by
    rintro e x ⟨hx1 | hx1, hx2 | hx2⟩
    · have hinter : x ∈ T (e, true) ∩ T (e, false) := ⟨hx1, hx2⟩
      rw [(hT_all (e, true)).2.2.2.2.2.2 (e, false) (hne_ft e)] at hinter
      simp only [↓reduceIte, mem_singleton_iff] at hinter
      exact Or.inl hinter
    · exact False.elim (disjoint_left.mp (hTR_disj_other (e, true) (e, false) (hne_tf e)) hx1 hx2)
    · exact False.elim (disjoint_left.mp (hTR_disj_other (e, false) (e, true) (hne_ft e)) hx2 hx1)
    · have hinter : x ∈ R_seg (e, true) ∩ R_seg (e, false) := ⟨hx1, hx2⟩
      rw [hRR_inter_other (e, true) (e, false) (hne_tf e)] at hinter
      split_ifs at hinter with hr
      · exact Or.inr hinter
      · exact False.elim hinter
  have hH_opp_ne : ∀ e : G.E, w_end e true ≠ w_end e false → H e true ∩ H e false = {m_of e} := by
    intro e hne
    have hr : r_of (e, true) ≠ r_of (e, false) := fun h => hne (congrArg w_of h)
    ext x
    simp only [mem_inter_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hx1 | hx1, hx2 | hx2⟩
      · have hinter : x ∈ T (e, true) ∩ T (e, false) := ⟨hx1, hx2⟩
        rw [(hT_all (e, true)).2.2.2.2.2.2 (e, false) (hne_ft e)] at hinter
        simpa using hinter
      · exact False.elim (disjoint_left.mp (hTR_disj_other (e, true) (e, false) (hne_tf e)) hx1 hx2)
      · exact False.elim (disjoint_left.mp (hTR_disj_other (e, false) (e, true) (hne_ft e)) hx2 hx1)
      · have hinter : x ∈ R_seg (e, true) ∩ R_seg (e, false) := ⟨hx1, hx2⟩
        rw [hRR_inter_other (e, true) (e, false) (hne_tf e), if_neg hr] at hinter
        exact False.elim hinter
    · rintro rfl
      exact ⟨Or.inl (IsLineWithEnds.left_mem (hT_props (e, true)).1),
        Or.inl (IsLineWithEnds.left_mem (hT_props (e, false)).1)⟩
  have hH_disj : ∀ e₁ e₂ sgn₁ sgn₂, e₁ ≠ e₂ → H e₁ sgn₁ ∩ H e₂ sgn₂ ⊆ W := by
    rintro e₁ e₂ sgn₁ sgn₂ hne x ⟨hx1 | hx1, hx2 | hx2⟩
    · have hinter : x ∈ T (e₁, sgn₁) ∩ T (e₂, sgn₂) := ⟨hx1, hx2⟩
      have hne_pair : (e₂, sgn₂) ≠ (e₁, sgn₁) := fun h => hne (congrArg Prod.fst h).symm
      rw [(hT_all (e₁, sgn₁)).2.2.2.2.2.2 (e₂, sgn₂) hne_pair,
        if_neg hne] at hinter
      exact False.elim hinter
    · have hne_pair : (e₁, sgn₁) ≠ (e₂, sgn₂) := fun h => hne (congrArg Prod.fst h)
      exact False.elim
        (disjoint_left.mp (hTR_disj_other (e₁, sgn₁) (e₂, sgn₂) hne_pair) hx1 hx2)
    · have hne_pair : (e₂, sgn₂) ≠ (e₁, sgn₁) := fun h => hne (congrArg Prod.fst h).symm
      exact False.elim
        (disjoint_left.mp (hTR_disj_other (e₂, sgn₂) (e₁, sgn₁) hne_pair) hx2 hx1)
    · have hinter : x ∈ R_seg (e₁, sgn₁) ∩ R_seg (e₂, sgn₂) := ⟨hx1, hx2⟩
      have hne_pair : (e₁, sgn₁) ≠ (e₂, sgn₂) := fun h => hne (congrArg Prod.fst h)
      rw [hRR_inter_other (e₁, sgn₁) (e₂, sgn₂) hne_pair] at hinter
      split_ifs at hinter with hr
      · rw [mem_singleton_iff] at hinter
        exact hinter ▸ hw_W (r_of (e₁, sgn₁))
      · exact False.elim hinter
  obtain ⟨G_dual, edgeEquiv, hGd_V, hGd_U, hedge_eq, hedge_link⟩ :=
    exists_dual_drawing_of_spokes hW_fin m_of w_end H hm_not_W
      (fun e sgn => hw_W (r_of (e, sgn))) hH_line hH_W hH_opp hH_opp_ne hH_disj
  have hGd_prop : G_dual.IsProper := by
    rintro x ⟨hxbd, hxU⟩
    rw [hGd_V]
    rw [hGd_U] at hxU
    rcases hxU with hxW | ⟨_, ⟨e, rfl⟩, hxH | hxH⟩
    · exact hxW
    · have : x ∈ H e true ∩ bd S := ⟨hxH, hxbd⟩
      rw [mem_singleton_iff.mp (hH_bd e true this)]
      exact hw_W (r_of (e, true))
    · have : x ∈ H e false ∩ bd S := ⟨hxH, hxbd⟩
      rw [mem_singleton_iff.mp (hH_bd e false this)]
      exact hw_W (r_of (e, false))
  have hK_U : ∀ e : G.E, (H e true ∪ H e false) ∩ G.U = {m_of e} := by
    intro e
    rw [union_inter_distrib_right, hH_U e true, hH_U e false, union_self]
  have hedge_inter_U : ∀ e : G.E, (edgeEquiv e).1 ∩ G.U = {m_of e} := by
    intro e
    rw [hedge_eq e]
    ext x
    simp only [mem_inter_iff, mem_sdiff, mem_singleton_iff]
    constructor
    · rintro ⟨⟨hxK, _⟩, hxU⟩
      have : x ∈ (H e true ∪ H e false) ∩ G.U := ⟨hxK, hxU⟩
      rwa [hK_U e, mem_singleton_iff] at this
    · rintro rfl
      exact ⟨⟨Or.inl (IsLineWithEnds.left_mem (hH_line e true)), hm_not_W e⟩, hm_mem_U e⟩
  have hedge_inter_e : ∀ e : G.E, (edgeEquiv e).1 ∩ e.1 = {m_of e} := by
    intro e
    ext x
    simp only [mem_inter_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hxe', hxe⟩
      have : x ∈ (edgeEquiv e).1 ∩ G.U := ⟨hxe', (e.2.2.1 hxe).1⟩
      rwa [hedge_inter_U e, mem_singleton_iff] at this
    · rintro rfl
      have : m_of e ∈ (edgeEquiv e).1 ∩ G.U := by rw [hedge_inter_U e]; rfl
      exact ⟨this.1, hm_mem_e e⟩
  have he_inter_GdU : ∀ e : G.E, e.1 ∩ G_dual.U = {m_of e} := by
    intro e
    ext x
    simp only [mem_inter_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hxe, hxU⟩
      have hxGU : x ∈ G.U := (e.2.2.1 hxe).1
      rw [hGd_U] at hxU
      rcases hxU with hxW | ⟨_, ⟨e', rfl⟩, hxK⟩
      · exact False.elim (disjoint_left.mp hW_disj_U hxW hxGU)
      · have : x ∈ (H e' true ∪ H e' false) ∩ G.U := ⟨hxK, hxGU⟩
        rw [hK_U e', mem_singleton_iff] at this
        subst this
        have he'_eq : e' = e := by
          by_contra hne
          exact disjoint_left.mp (disjoint_edges_of_ne G e'.2 e.2 (Subtype.coe_ne_coe.mpr hne))
            (hm_mem_e e') hxe
        rw [he'_eq]
    · rintro rfl
      have : m_of e ∈ (edgeEquiv e).1 ∩ e.1 := by rw [hedge_inter_e e]; rfl
      exact ⟨this.2, (edgeEquiv e).2.2.1 this.1 |>.1⟩
  have hedge_clause2 : ∀ e : G.E, ∀ r' ∈ G_dual.R,
      G_dual.EdgeRegionIncident (edgeEquiv e).1 r' → (r' ∩ e.1).Nonempty := by
    intro e r' hr' hinc
    have he'_sub : (edgeEquiv e).1 ⊆ closure r' :=
      disc_edge_subset_closure_of_incident hS hGd_prop (edgeEquiv e).2 hr' hinc.2.2
    have hm_in_e' : m_of e ∈ (edgeEquiv e).1 := by
      have : m_of e ∈ (edgeEquiv e).1 ∩ e.1 := by rw [hedge_inter_e e]; rfl
      exact this.1
    have hm_cl : m_of e ∈ closure r' := he'_sub hm_in_e'
    let B_bad : Set S :=
      A_far (e, true) ∪ A_far (e, false) ∪ D_union ∪ W ∪
        ⋃ e' ∈ Finset.univ.erase e, (H e' true ∪ H e' false)
    have hB_bad_cl : IsClosed B_bad := by
      refine (((( (hT_props (e, true)).2.2.2.2.1.union (hT_props (e, false)).2.2.2.2.1 ).union
        hD_union_cl).union hW_fin.isClosed).union ?_)
      exact (Finset.univ.erase e).finite_toSet.isClosed_biUnion fun e' _ =>
        (isClosed_of_isLine (IsLineWithEnds.isLine (hH_line e' true))).union
          (isClosed_of_isLine (IsLineWithEnds.isLine (hH_line e' false)))
    have hm_not_bad : m_of e ∉ B_bad := by
      rintro ((((hmA1 | hmA2) | hmD) | hmW) | hm_other)
      · exact (hT_props (e, true)).2.2.2.2.2.1 hmA1
      · exact (hT_props (e, false)).2.2.2.2.2.1 hmA2
      · exact disjoint_left.mp hD_union_disj_U hmD (hm_mem_U e)
      · exact hm_not_W e hmW
      · obtain ⟨e', he', hmK'⟩ := mem_iUnion₂.mp hm_other
        have hne : e' ≠ e := (Finset.mem_erase.mp he').1
        have : m_of e ∈ (H e' true ∪ H e' false) ∩ G.U := ⟨hmK', hm_mem_U e⟩
        rw [hK_U e', mem_singleton_iff] at this
        exact hne (hm_inj this).symm
    let ρ : ℝ := min ((u₀ (e, true) : ℝ) / 2) ((u₀ (e, false) : ℝ) / 2)
    have hρ_pos : 0 < ρ := by
      have h1 : (0 : ℝ) < u₀ (e, true) := (hT_props (e, true)).2.2.2.1
      have h2 : (0 : ℝ) < u₀ (e, false) := (hT_props (e, false)).2.2.2.1
      exact lt_min (half_pos h1) (half_pos h2)
    have hρ_le_one : ρ ≤ 1 := by
      have h1 : (u₀ (e, true) : ℝ) ≤ 1 := (u₀ (e, true)).2.2
      exact le_trans (min_le_left _ _) (by linarith)
    have hpre_open : IsOpen (ball (0 : ℂ) 1 ∩ φ_e e ⁻¹' B_badᶜ) :=
      ((hφc e).mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball hB_bad_cl.isOpen_compl
    have h0_pre : (0 : ℂ) ∈ ball (0 : ℂ) 1 ∩ φ_e e ⁻¹' B_badᶜ :=
      ⟨mem_ball_self zero_lt_one, by show φ_e e 0 ∉ B_bad; rwa [hφ0 e]⟩
    obtain ⟨δ_e, hδ_e_pos, hδ_e_ball⟩ := Metric.isOpen_iff.mp hpre_open 0 h0_pre
    let ε_e : ℝ := min ρ (δ_e / 2)
    have hε_pos : 0 < ε_e := lt_min hρ_pos (half_pos hδ_e_pos)
    have hε_le_ρ : ε_e ≤ ρ := min_le_left _ _
    have hε_le_one : ε_e ≤ 1 := le_trans hε_le_ρ hρ_le_one
    have hε_not_bad : ∀ w ∈ ball (0 : ℂ) ε_e, φ_e e w ∉ B_bad := by
      intro w hw
      have hw_δ : w ∈ ball (0 : ℂ) δ_e :=
        ball_subset_ball (le_trans (min_le_right _ _) (half_lt_self hδ_e_pos).le) hw
      exact (hδ_e_ball hw_δ).2
    have hGdU_iff_re_zero : ∀ w ∈ ball (0 : ℂ) ε_e, φ_e e w ∈ G_dual.U ↔ w.re = 0 := by
      intro w hw_ball
      have hw_cl1 : w ∈ closedBall (0 : ℂ) 1 :=
        ball_subset_closedBall (ball_subset_ball hε_le_one hw_ball)
      have hw_not_bad : φ_e e w ∉ B_bad := hε_not_bad w hw_ball
      constructor
      · intro hw_GdU
        rw [hGd_U] at hw_GdU
        rcases hw_GdU with hwW | ⟨_, ⟨e', rfl⟩, hwK⟩
        · exact False.elim (hw_not_bad (Or.inl (Or.inr hwW)))
        · by_cases he' : e' = e
          · subst e'
            rcases hwK with (hwT | hwR) | (hwT | hwR)
            · rw [(hT_props (e, true)).2.2.2.2.2.2] at hwT
              rcases hwT with ⟨t, _, htw⟩ | hwA
              · have hzw := hφi e (zStub_mem_closedBall_one true t) hw_cl1 htw
                rw [← hzw, zStub_re]
              · exact False.elim (hw_not_bad (Or.inl (Or.inl (Or.inl (Or.inl hwA)))))
            · exact False.elim (hw_not_bad (Or.inl (Or.inl (Or.inr
                ⟨_, ⟨r_of (e, true), rfl⟩, hR_sub_D (e, true) hwR⟩))))
            · rw [(hT_props (e, false)).2.2.2.2.2.2] at hwT
              rcases hwT with ⟨t, _, htw⟩ | hwA
              · have hzw := hφi e (zStub_mem_closedBall_one false t) hw_cl1 htw
                rw [← hzw, zStub_re]
              · exact False.elim (hw_not_bad (Or.inl (Or.inl (Or.inl (Or.inr hwA)))))
            · exact False.elim (hw_not_bad (Or.inl (Or.inl (Or.inr
                ⟨_, ⟨r_of (e, false), rfl⟩, hR_sub_D (e, false) hwR⟩))))
          · exact False.elim (hw_not_bad (Or.inr (mem_iUnion₂.mpr
              ⟨e', Finset.mem_erase.mpr ⟨he', Finset.mem_univ e'⟩, hwK⟩)))
      · intro hw_re
        have hw_norm : ‖w‖ < ε_e := mem_ball_zero_iff.mp hw_ball
        have him_abs : |w.im| < ε_e := (abs_im_le_norm w).trans_lt hw_norm
        rw [hGd_U]
        right
        refine ⟨_, ⟨e, rfl⟩, ?_⟩
        rcases le_or_gt 0 w.im with him_nonneg | him_neg
        · left
          left
          rw [(hT_props (e, true)).2.2.2.2.2.2]
          left
          have ht_le_u : 2 * w.im ≤ (u₀ (e, true) : ℝ) := by
            have h1 : w.im < (u₀ (e, true) : ℝ) / 2 :=
              lt_of_lt_of_le (by rwa [abs_of_nonneg him_nonneg] at him_abs)
                (le_trans hε_le_ρ (min_le_left _ _))
            linarith
          let t : I := ⟨2 * w.im, by linarith, le_trans ht_le_u (u₀ (e, true)).2.2⟩
          refine ⟨t, ⟨unitInterval.nonneg t, ht_le_u⟩, ?_⟩
          dsimp [stub]
          congr 1
          apply Complex.ext
          · rw [zStub_re, hw_re]
          · simp [zStub_im, t]
        · right
          left
          rw [(hT_props (e, false)).2.2.2.2.2.2]
          left
          have ht_le_u : -2 * w.im ≤ (u₀ (e, false) : ℝ) := by
            have h1 : -w.im < (u₀ (e, false) : ℝ) / 2 :=
              lt_of_lt_of_le (by rwa [abs_of_neg him_neg] at him_abs)
                (le_trans hε_le_ρ (min_le_right _ _))
            linarith
          let t : I := ⟨-2 * w.im, by linarith, le_trans ht_le_u (u₀ (e, false)).2.2⟩
          refine ⟨t, ⟨unitInterval.nonneg t, ht_le_u⟩, ?_⟩
          dsimp [stub]
          congr 1
          apply Complex.ext
          · rw [zStub_re, hw_re]
          · simp [zStub_im, t]
    have hO_ball_open : IsOpen (φ_e e '' ball (0 : ℂ) ε_e) :=
      isOpen_image_ball_of_disc hS (hφc e) (hφi e) hε_le_one
    obtain ⟨x, ⟨z, hz_ball, rfl⟩, hxr'⟩ :=
      _root_.mem_closure_iff.mp hm_cl (φ_e e '' ball (0 : ℂ) ε_e) hO_ball_open
        ⟨0, mem_ball_self hε_pos, hφ0 e⟩
    have hx_not_GdU : φ_e e z ∉ G_dual.U := region_subset hr' hxr'
    have hz_re_ne : z.re ≠ 0 := fun h => hx_not_GdU ((hGdU_iff_re_zero z hz_ball).mpr h)
    let q_real : ℝ := if 0 < z.re then ε_e / 2 else -ε_e / 2
    let q : ℂ := (q_real : ℂ)
    have hq_ball : q ∈ ball (0 : ℂ) ε_e := by
      rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs]
      dsimp [q_real]
      split_ifs
      · rw [abs_of_pos (half_pos hε_pos)]
        linarith
      · have hneg_div : -ε_e / 2 = -(ε_e / 2) := neg_div _ _
        rw [hneg_div, abs_neg, abs_of_pos (half_pos hε_pos)]
        linarith
    have hq_ball1 : q ∈ ball (0 : ℂ) 1 := ball_subset_ball hε_le_one hq_ball
    have hq_im : q.im = 0 := ofReal_im q_real
    have hq_mem_e : φ_e e q ∈ e.1 := by
      have hmem_real : φ_e e q ∈ φ_e e '' {w | w ∈ ball (0 : ℂ) 1 ∧ w.im = 0} :=
        ⟨q, ⟨hq_ball1, hq_im⟩, rfl⟩
      rw [hφ_real e] at hmem_real
      obtain ⟨t, ht, hqt⟩ := hmem_real
      have ht_Ioo : t ∈ Ioo (0 : I) 1 :=
        ⟨lt_trans (by show (0 : ℝ) < 1 / 4; norm_num) (lt_trans (ha1 e) ht.1),
         lt_trans ht.2 (lt_trans (hb2 e) (by show (3 / 4 : ℝ) < 1; norm_num))⟩
      rw [← hqt, ← hγ_img e]
      exact mem_image_of_mem (γ_e e) ht_Ioo
    let seg : I → S := fun t => φ_e e ((1 - (t : ℝ)) • z + (t : ℝ) • q)
    have hseg_ball : ∀ t : I, (1 - (t : ℝ)) • z + (t : ℝ) • q ∈ ball (0 : ℂ) ε_e :=
      fun t => convex_ball (0 : ℂ) ε_e hz_ball hq_ball
        (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))
    have hseg_cl1 : ∀ t : I, (1 - (t : ℝ)) • z + (t : ℝ) • q ∈ closedBall (0 : ℂ) 1 :=
      fun t => ball_subset_closedBall (ball_subset_ball hε_le_one (hseg_ball t))
    have hseg_cont : Continuous seg := (hφc e).comp_continuous (by fun_prop) hseg_cl1
    have hseg_disj : Disjoint (range seg) G_dual.U := by
      refine disjoint_left.mpr ?_
      rintro _ ⟨t, rfl⟩ hU
      have hre0 : ((1 - (t : ℝ)) • z + (t : ℝ) • q).re = 0 :=
        (hGdU_iff_re_zero _ (hseg_ball t)).mp hU
      simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, q] at hre0
      have ht0 := t.2.1
      have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
      rcases lt_or_gt_of_ne hz_re_ne with hneg | hpos
      · have hq_neg : q_real = -ε_e / 2 := if_neg (not_lt.mpr hneg.le)
        rw [hq_neg] at hre0
        have h1 : (1 - (t : ℝ)) * z.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht1 hneg.le
        have h2 : (t : ℝ) * (-ε_e / 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 (by linarith)
        have h3 : (t : ℝ) * (-ε_e / 2) = 0 := by linarith
        have ht_zero : (t : ℝ) = 0 := (mul_eq_zero.mp h3).resolve_right (by linarith)
        rw [ht_zero] at hre0
        linarith
      · have hq_pos : q_real = ε_e / 2 := if_pos hpos
        rw [hq_pos] at hre0
        have h1 : 0 ≤ (1 - (t : ℝ)) * z.re := mul_nonneg ht1 hpos.le
        have h2 : 0 ≤ (t : ℝ) * (ε_e / 2) := mul_nonneg ht0 (by linarith)
        have h3 : (t : ℝ) * (ε_e / 2) = 0 := by linarith
        have ht_zero : (t : ℝ) = 0 := (mul_eq_zero.mp h3).resolve_right (by linarith)
        rw [ht_zero] at hre0
        linarith
    have hseg_sub : range seg ⊆ r' :=
      subset_region hr' (isPreconnected_range hseg_cont) hseg_disj ⟨0, by simp [seg]⟩ hxr'
    exact ⟨φ_e e q, hseg_sub ⟨1, by simp [seg]⟩, hq_mem_e⟩
  have hw_of_inj : Function.Injective w_of := by
    intro r₁ r₂ heq
    have hwr₁ : w_of r₁ ∈ r₁.1 := hw_in r₁
    have hwr₂ : w_of r₁ ∈ r₂.1 := heq ▸ hw_in r₂
    exact Subtype.ext (region_eq_of_mem r₁.2 r₂.2 hwr₁ hwr₂)
  have hm_cl_r : ∀ a : Half, m_of a.1 ∈ closure (r_of a).1 := by
    intro a
    have h0_mem : stub a 0 ∈ stub a '' closure (Ioc (0 : I) 1) :=
      ⟨0, by rw [closure_Ioc zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩, rfl⟩
    have hsub_r : stub a '' Ioc (0 : I) 1 ⊆ (r_of a).1 := by
      rintro _ ⟨t, ht, rfl⟩
      exact (hr_of a t ht.1).1
    rw [← hstub_0 a]
    exact closure_mono hsub_r (image_closure_subset_closure_image (hstub_arc a).1 h0_mem)
  have hinc_r_of : ∀ a : Half, G.EdgeRegionIncident a.1.1 (r_of a).1 :=
    fun a => ⟨a.1.2, (r_of a).2, m_of a.1, hm_mem_e a.1, hm_cl_r a⟩
  have hall_inc_r : ∀ (e : G.E) (r : Set S), r ∈ G.R →
      G.EdgeRegionIncident e.1 r → r = (r_of (e, true)).1 ∨ r = (r_of (e, false)).1 := by
    intro e r hr hinc
    have he_sub : e.1 ⊆ closure r :=
      disc_edge_subset_closure_of_incident hS hProper e.2 hr hinc.2.2
    have hm_cl : m_of e ∈ closure r := he_sub (hm_mem_e e)
    have hO_open1 : IsOpen (φ_e e '' ball (0 : ℂ) 1) :=
      isOpen_image_ball_of_disc hS (hφc e) (hφi e) le_rfl
    obtain ⟨x, ⟨z, hz_ball, rfl⟩, hxr⟩ :=
      _root_.mem_closure_iff.mp hm_cl (φ_e e '' ball (0 : ℂ) 1) hO_open1
        ⟨0, mem_ball_self zero_lt_one, hφ0 e⟩
    have hz_cl1 : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz_ball
    have hx_not_U : φ_e e z ∉ G.U := region_subset hr hxr
    have hz_im_ne : z.im ≠ 0 := fun h => hx_not_U ((hφU e z hz_cl1).mpr h)
    let sgn : Bool := decide (0 < z.im)
    let p : ℂ := zStub sgn 1
    have hp_ball : p ∈ ball (0 : ℂ) 1 := zStub_mem_ball_one sgn 1
    let seg_r : I → S := fun t => φ_e e ((1 - (t : ℝ)) • z + (t : ℝ) • p)
    have hseg_r_ball : ∀ t : I, (1 - (t : ℝ)) • z + (t : ℝ) • p ∈ ball (0 : ℂ) 1 :=
      fun t => convex_ball (0 : ℂ) 1 hz_ball hp_ball
        (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))
    have hseg_r_cl1 : ∀ t : I, (1 - (t : ℝ)) • z + (t : ℝ) • p ∈ closedBall (0 : ℂ) 1 :=
      fun t => ball_subset_closedBall (hseg_r_ball t)
    have hseg_r_cont : Continuous seg_r := (hφc e).comp_continuous (by fun_prop) hseg_r_cl1
    have hseg_r_disj : Disjoint (range seg_r) G.U := by
      refine disjoint_left.mpr ?_
      rintro _ ⟨t, rfl⟩ hU
      have him0 : ((1 - (t : ℝ)) • z + (t : ℝ) • p).im = 0 :=
        (hφU e _ (hseg_r_cl1 t)).mp hU
      simp only [add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero] at him0
      have ht0 := t.2.1
      have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
      rcases lt_or_gt_of_ne hz_im_ne with hneg | hpos
      · have hsgn_f : sgn = false := decide_eq_false (not_lt.mpr hneg.le)
        have hp_im : p.im = -1 / 2 := by
          dsimp [p]
          rw [zStub_im, hsgn_f]
          simp
        rw [hp_im] at him0
        have h1 : (1 - (t : ℝ)) * z.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht1 hneg.le
        have h2 : (t : ℝ) * (-1 / 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 (by norm_num)
        have h3 : (t : ℝ) * (-1 / 2) = 0 := by linarith
        have ht_zero : (t : ℝ) = 0 := (mul_eq_zero.mp h3).resolve_right (by norm_num)
        rw [ht_zero] at him0
        linarith
      · have hsgn_t : sgn = true := decide_eq_true hpos
        have hp_im : p.im = 1 / 2 := by
          dsimp [p]
          rw [zStub_im, hsgn_t]
          simp
        rw [hp_im] at him0
        have h1 : 0 ≤ (1 - (t : ℝ)) * z.im := mul_nonneg ht1 hpos.le
        have h2 : 0 ≤ (t : ℝ) * (1 / 2) := mul_nonneg ht0 (by norm_num)
        have h3 : (t : ℝ) * (1 / 2) = 0 := by linarith
        have ht_zero : (t : ℝ) = 0 := (mul_eq_zero.mp h3).resolve_right (by norm_num)
        rw [ht_zero] at him0
        linarith
    have hseg_r_sub : range seg_r ⊆ r :=
      subset_region hr (isPreconnected_range hseg_r_cont) hseg_r_disj ⟨0, by simp [seg_r]⟩ hxr
    have h1_in_r : stub (e, sgn) 1 ∈ r := hseg_r_sub ⟨1, by simp [seg_r, stub, p]⟩
    have h1_in_rof : stub (e, sgn) 1 ∈ (r_of (e, sgn)).1 := (hr_of (e, sgn) 1 zero_lt_one).1
    have hr_eq : r = (r_of (e, sgn)).1 := region_eq_of_mem hr (r_of (e, sgn)).2 h1_in_r h1_in_rof
    rcases Bool.dichotomy sgn with hsgn | hsgn
    · rw [hsgn] at hr_eq
      exact Or.inr hr_eq
    · rw [hsgn] at hr_eq
      exact Or.inl hr_eq
  have hedge_link_iff : ∀ (e : G.E) (r₁ : Set S), r₁ ∈ G.R → ∀ (r₂ : Set S), r₂ ∈ G.R →
      ∀ w₁ ∈ r₁ ∩ G_dual.V, ∀ w₂ ∈ r₂ ∩ G_dual.V,
        G_dual.toGraph.IsLink (edgeEquiv e).1 w₁ w₂ ↔
          G.EdgeRegionIncident e.1 r₁ ∧ G.EdgeRegionIncident e.1 r₂ ∧
          ∀ r ∈ G.R, G.EdgeRegionIncident e.1 r → r = r₁ ∨ r = r₂ := by
    intro e r₁ hr₁ r₂ hr₂ w₁ hw₁ w₂ hw₂
    have hw₁_eq : w₁ = w_of ⟨r₁, hr₁⟩ :=
      hw_of_uniq ⟨r₁, hr₁⟩ w₁ ⟨hw₁.1, hGd_V ▸ hw₁.2⟩
    have hw₂_eq : w₂ = w_of ⟨r₂, hr₂⟩ :=
      hw_of_uniq ⟨r₂, hr₂⟩ w₂ ⟨hw₂.1, hGd_V ▸ hw₂.2⟩
    have hlink_e := hedge_link e
    let rt := r_of (e, true)
    let rf := r_of (e, false)
    constructor
    · intro hlink'
      have hpair : ({w₁, w₂} : Set S) = {w_of rt, w_of rf} :=
        hlink'.2.2.2.symm.trans hlink_e.2.2.2
      have hw₁_mem : w₁ = w_of rt ∨ w₁ = w_of rf := by
        have : w₁ ∈ ({w₁, w₂} : Set S) := mem_insert w₁ {w₂}
        rwa [hpair, mem_insert_iff, mem_singleton_iff] at this
      have hw₂_mem : w₂ = w_of rt ∨ w₂ = w_of rf := by
        have : w₂ ∈ ({w₁, w₂} : Set S) := mem_insert_of_mem w₁ (mem_singleton w₂)
        rwa [hpair, mem_insert_iff, mem_singleton_iff] at this
      have hrt_mem : w_of rt = w₁ ∨ w_of rt = w₂ := by
        have : w_of rt ∈ ({w_of rt, w_of rf} : Set S) := mem_insert (w_of rt) {w_of rf}
        rwa [← hpair, mem_insert_iff, mem_singleton_iff] at this
      have hrf_mem : w_of rf = w₁ ∨ w_of rf = w₂ := by
        have : w_of rf ∈ ({w_of rt, w_of rf} : Set S) :=
          mem_insert_of_mem (w_of rt) (mem_singleton (w_of rf))
        rwa [← hpair, mem_insert_iff, mem_singleton_iff] at this
      have hr₁_mem : r₁ = rt.1 ∨ r₁ = rf.1 := by
        rcases hw₁_mem with h1 | h1
        · exact Or.inl (congrArg Subtype.val (hw_of_inj (hw₁_eq.symm.trans h1)))
        · exact Or.inr (congrArg Subtype.val (hw_of_inj (hw₁_eq.symm.trans h1)))
      have hr₂_mem : r₂ = rt.1 ∨ r₂ = rf.1 := by
        rcases hw₂_mem with h2 | h2
        · exact Or.inl (congrArg Subtype.val (hw_of_inj (hw₂_eq.symm.trans h2)))
        · exact Or.inr (congrArg Subtype.val (hw_of_inj (hw₂_eq.symm.trans h2)))
      have hrt_12 : rt.1 = r₁ ∨ rt.1 = r₂ := by
        rcases hrt_mem with ht | ht
        · exact Or.inl (congrArg Subtype.val (hw_of_inj (ht.trans hw₁_eq)))
        · exact Or.inr (congrArg Subtype.val (hw_of_inj (ht.trans hw₂_eq)))
      have hrf_12 : rf.1 = r₁ ∨ rf.1 = r₂ := by
        rcases hrf_mem with hf | hf
        · exact Or.inl (congrArg Subtype.val (hw_of_inj (hf.trans hw₁_eq)))
        · exact Or.inr (congrArg Subtype.val (hw_of_inj (hf.trans hw₂_eq)))
      refine ⟨?_, ?_, fun r hr hinc => ?_⟩
      · rcases hr₁_mem with rfl | rfl
        · exact hinc_r_of (e, true)
        · exact hinc_r_of (e, false)
      · rcases hr₂_mem with rfl | rfl
        · exact hinc_r_of (e, true)
        · exact hinc_r_of (e, false)
      · rcases hall_inc_r e r hr hinc with rfl | rfl
        · exact hrt_12
        · exact hrf_12
    · rintro ⟨hinc1, hinc2, hall⟩
      have hw₁_tf : w₁ = w_of rt ∨ w₁ = w_of rf := by
        rcases hall_inc_r e r₁ hr₁ hinc1 with heq | heq
        · exact Or.inl (hw₁_eq.trans (congrArg w_of (Subtype.ext heq)))
        · exact Or.inr (hw₁_eq.trans (congrArg w_of (Subtype.ext heq)))
      have hw₂_tf : w₂ = w_of rt ∨ w₂ = w_of rf := by
        rcases hall_inc_r e r₂ hr₂ hinc2 with heq | heq
        · exact Or.inl (hw₂_eq.trans (congrArg w_of (Subtype.ext heq)))
        · exact Or.inr (hw₂_eq.trans (congrArg w_of (Subtype.ext heq)))
      have hrt_12 : w_of rt = w₁ ∨ w_of rt = w₂ := by
        rcases hall rt.1 rt.2 (hinc_r_of (e, true)) with heq | heq
        · exact Or.inl ((congrArg w_of (Subtype.ext heq)).trans hw₁_eq.symm)
        · exact Or.inr ((congrArg w_of (Subtype.ext heq)).trans hw₂_eq.symm)
      have hrf_12 : w_of rf = w₁ ∨ w_of rf = w₂ := by
        rcases hall rf.1 rf.2 (hinc_r_of (e, false)) with heq | heq
        · exact Or.inl ((congrArg w_of (Subtype.ext heq)).trans hw₁_eq.symm)
        · exact Or.inr ((congrArg w_of (Subtype.ext heq)).trans hw₂_eq.symm)
      refine ⟨(edgeEquiv e).2, hw₁.2, hw₂.2, ?_⟩
      rw [hlink_e.2.2.2]
      ext x
      simp only [mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro (rfl | rfl)
        · exact hrt_12
        · exact hrf_12
      · rintro (rfl | rfl)
        · exact hw₁_tf
        · exact hw₂_tf
  have hedge_4 : ∀ e : G.E,
      ((edgeEquiv e).1 ∩ G.U = (edgeEquiv e).1 ∩ e.1) ∧
      (e.1 ∩ G_dual.U = e.1 ∩ (edgeEquiv e).1) ∧
      ((edgeEquiv e).1 ∩ e.1).ncard = 1 ∧
      (∀ r' ∈ G_dual.R, G_dual.EdgeRegionIncident (edgeEquiv e).1 r' → (r' ∩ e.1).Nonempty) := by
    intro e
    refine ⟨?_, ?_, ?_, hedge_clause2 e⟩
    · rw [hedge_inter_U e, hedge_inter_e e]
    · rw [he_inter_GdU e, inter_comm e.1, hedge_inter_e e]
    · rw [hedge_inter_e e, ncard_singleton]
  have hDual_V_uniq : ∀ r ∈ G.R, ∃! w, w ∈ r ∧ w ∈ G_dual.V := by
    rwa [hGd_V]
  have hDual_V_in_R : ∀ w ∈ G_dual.V, ∃ r ∈ G.R, w ∈ r := by
    rwa [hGd_V]
  have hDual_bd : IsDualPointSet (bd S) (G.V ∩ bd S) (G_dual.V ∩ bd S) := by
    rwa [hGd_V]
  have hV_inj : ∀ v₁ ∈ G.V, ∀ v₂ ∈ G.V,
      connectedComponentIn (univ \ G_dual.U) v₁ = connectedComponentIn (univ \ G_dual.U) v₂ →
        v₁ = v₂ :=
    dual_region_injective_on_V hS hProper hConn hGd_prop hDual_V_uniq hDual_V_in_R
      hDual_bd edgeEquiv hedge_4
  refine ⟨G_dual, hProper, hGd_prop, hDual_V_uniq, hDual_V_in_R, hDual_bd, hV_inj,
    ⟨edgeEquiv, fun e => ?_⟩⟩
  obtain ⟨h1, h2, h3, h4⟩ := hedge_4 e
  exact ⟨h1, h2, h3, h4, hedge_link_iff e⟩
theorem theorem_3_6_proof : Statement36 := by
  intro S _ G Δ U hS hProper hΔ hΔ_eq hU
  exact isFeasible_iff_of_exists_isDiscDualDrawing hS
    (fun _ hP' hC' => exists_isDiscDualDrawing hS hP' hC')
    G Δ hProper hΔ hΔ_eq hU
end GraphMinor.GM06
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
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
open OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
open GraphMinor.GM06
section Network
variable {S : Type}

theorem readGraphLists (P : Graph S (Set S)) (x y : S) (l : List S) (f : List (Set S)) :
    (graphLists S).choose P x y l f ↔ ∃ w : GraphWalk P x y, w.support = l ∧ w.edges = f := by
  rw [(graphLists S).choose_spec]
  constructor
  · intro h
    exact h (fun a b l f => ∃ w : GraphWalk P a b, w.support = l ∧ w.edges = f)
      (fun _ hu => ⟨.nil hu,rfl,rfl⟩)
      (fun u v w e l f he hh => by obtain ⟨p,rfl,rfl⟩ := hh; exact ⟨.cons he p,rfl,rfl⟩)
  · rintro ⟨w,rfl,rfl⟩ r n c
    induction w with
    | nil h => exact n _ h
    | cons h w ih => exact c _ _ _ _ _ _ h ih

theorem readForestDiv (G : Graph S (Set S)) (Δ : Set (Set S)) :
    (divisionForest S).choose G Δ ↔ IsFeasible G Δ := by
  rw [(divisionForest S).choose_spec]
  have a (H : Graph S (Set S)) (u v : S) :
      (∃ L F, (graphLists S).choose H u v L F) ↔ Nonempty (GraphWalk H u v) := by
    constructor
    · rintro ⟨L,F,h⟩
      exact ⟨((readGraphLists _ _ _ _ _).mp h).choose⟩
    · rintro ⟨w⟩
      exact ⟨_,_,(readGraphLists _ _ _ _ _).mpr ⟨w,rfl,rfl⟩⟩
  have b (H : Graph S (Set S)) :
      (∀ u L F, (graphLists S).choose H u u L F → L.tail.Nodup ∧ F.Nodup → F.length = 0) ↔
        IsGraphForest H := by
    constructor
    · exact fun h u w => h u _ _ ((readGraphLists _ _ _ _ _).mpr ⟨w,rfl,rfl⟩)
    · intro h u L F e
      obtain ⟨w,rfl,rfl⟩ := (readGraphLists _ _ _ _ _).mp e
      exact h u w
  simp only [a,b]
  rfl

variable [TopologicalSpace S]
set_option maxHeartbeats 1600000 in
theorem readChainTest (G : Drawing S) (Δ : Set (Set S)) (U : Set S) :
    (chainTest S).choose G.U G.V Δ U ↔ IsCrossFree (bd S) Δ ∧
      ∀ x ∈ U ∪ divisionUnion Δ, ∀ y ∈ U ∪ divisionUnion Δ,
        ∀ A : List (ChainTerm S), IsXYChain G x y A → 0 ≤ chainRedundancy G Δ x y A := by
  rw [(chainTest S).choose_spec]
  let C := bd S
  let R := G.R
  let V := G.V
  let seg := segmentsOf C (V ∩ C)
  let adj := fun v r => v ∈ V ∧ r ∈ R ∧ v ∈ closure r
  have m (z : S) : (fun t : S ⊕ Set S => Sum.elim (fun x => x = z) (fun r => z ∈ r) t) =
      ChainTerm.MatchesEnd z := by funext t; cases t <;> rfl
  have v : (fun t : S ⊕ Set S => Sum.elim (fun _ => true) (fun _ => false) t) =
      (fun t : ChainTerm S => decide t.IsVertex) := by funext t; cases t <;> rfl
  have d : (fun t : S ⊕ Set S => Sum.elim (fun v => v ∈ V) (fun r => r ∈ R) t) =
      ChainTerm.IsValid G := by funext t; cases t <;> rfl
  have o : (fun t : S ⊕ Set S => Sum.elim (fun v => v ∈ V ∧ v ∈ C)
      (fun r => r ∈ R ∧ ∃ e ∈ seg, e ⊆ r) t) = ChainTerm.IsPeripheral G := by funext t; cases t <;> rfl
  have k : (fun a b : S ⊕ Set S =>
        Sum.elim (fun v => Sum.elim (fun _ => False) (adj v) b)
          (fun r => Sum.elim (fun v => adj v r) (fun _ => False) b) a) =
      ChainTerm.AreIncident G := by funext a b; cases a <;> cases b <;> rfl
  dsimp only
  simp only [v]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨a,?_⟩
    intro x h y j A p
    exact b x h y j A ⟨p.ne_nil,fun t ht => by have l := p.valid t ht; rw [← d] at l; exact l,
      by have l := p.isChain; rw [← k] at l; exact l,
      by simpa only [← m] using p.head_matches,by simpa only [← m] using p.last_matches,
      fun i => by have l := p.peripheral_iff i; rw [← o] at l; exact l⟩
  · rintro ⟨a,b⟩
    refine ⟨a,?_⟩
    rintro x h y j A ⟨n,f,g,r,s,t⟩
    exact b x h y j A ⟨n,fun u hu => by rw [← d]; exact f u hu,by rw [← k]; exact g,by rw [← m]; exact r,
      by rw [← m]; exact s,fun i => by rw [← o]; exact t i⟩
end Network

theorem readNetwork : networkCriterion.choose ↔ GraphMinor.GM06.Statement36 := by
  rw [networkCriterion.choose_spec]
  simp only [cellsOn_eq]
  constructor
  · intro h S t G Δ U
    have e := h S G.U G.V G.toGraph Δ U ((readDrawing _ _).mpr ⟨G,rfl,rfl⟩) rfl rfl (fun _ _ _ => Iff.rfl)
    rw [readForestDiv,readChainTest] at e
    exact e
  · intro h S t X V G Δ U d a b l
    obtain ⟨H,rfl,rfl⟩ := (readDrawing X V).mp d
    have z : G = H.toGraph := by
      exact Graph.ext a l
    subst G
    rw [readForestDiv,readChainTest]
    exact h H Δ U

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

theorem OMA.solution : OMA.R_arxiv_2406_16647_R2_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro he hs ha 
  letI : BoundaryInput := ⟨boundaryDiscs.choose_spec.mp he⟩
  letI : SurfaceFacts := readSurface hs
  letI : ArcFacts := readArcs ha
  exact readNetwork.mpr GraphMinor.GM06.theorem_3_6_proof
