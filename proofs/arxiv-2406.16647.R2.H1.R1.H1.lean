import OMAReductions.R_arxiv_2406_16647_R2_H1_R1
-- Adapted to Lean 4.33.1 from GraphMinor 89c19b2f, M. Hajiaghayi & M. JafariRaviz, Apache-2.0.
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Combinatorics.Graph.Maps
import Mathlib.Combinatorics.Graph.Simple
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
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Multiset.DershowitzManna
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Denumerable
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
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
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Subpath
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UnitInterval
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
def IsInteriorPoint {S : Type u} [TopologicalSpace S] (x : S) : Prop :=
  ∃ U : Set S, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ OpenUnitDisc)
def IsManifoldPoint {S : Type u} [TopologicalSpace S] (x : S) : Prop :=
  ∃ (U : Set S) (V : Set (EuclideanHalfSpace 2)),
    IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ Nonempty (U ≃ₜ V)
def bd (S : Type u) [TopologicalSpace S] : Set S :=
  {x : S | ¬ IsInteriorPoint x}
def IsSurface (S : Type u) [TopologicalSpace S] : Prop :=
  CompactSpace S ∧ T2Space S ∧ ∀ x : S, IsManifoldPoint x
def IsClosedSurface (S : Type u) [TopologicalSpace S] : Prop :=
  CompactSpace S ∧ T2Space S ∧ ∀ x : S, IsInteriorPoint x
def IsCuff {S : Type u} [TopologicalSpace S] (C : Set S) : Prop :=
  C ∈ componentsIn (bd S)
def cuffs (S : Type u) [TopologicalSpace S] : Set (Set S) :=
  componentsIn (bd S)
def IsClosedDisc {S : Type u} [TopologicalSpace S] (Δ : Set S) : Prop :=
  Nonempty (ClosedUnitDisc ≃ₜ Δ)
def discBd {S : Type u} [TopologicalSpace S] (Δ : Set S) : Set S :=
  Subtype.val '' (bd Δ)
def IsLineWithEnds {S : Type u} [TopologicalSpace S] (L : Set S) (u v : S) : Prop :=
  ∃ f : unitInterval ≃ₜ L, (f 0).1 = u ∧ (f 1).1 = v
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
namespace GraphMinor.Surface
open Set Topology
universe u
def DiscBoundaryStatement : Prop :=
  ∀ {S : Type u} [TopologicalSpace S] (Δ : Set S) (φ : ClosedUnitDisc ≃ₜ Δ),
    discBd Δ = (fun x => (φ x).1) '' {x | x.1 ∈ UnitCircle}
def CuffStatement : Prop :=
  ∀ (S : Type u) [TopologicalSpace S], IsSurface S →
    IsClosed (bd S) ∧ (cuffs S).Finite ∧ ∀ C ∈ cuffs S, IsOArc C
def IsJordanSplit {S : Type u} [TopologicalSpace S] (F A B : Set S) : Prop :=
  A ≠ B ∧ componentsIn (univ \ F) = {A, B} ∧ frontier A = F ∧ frontier B = F
def DiscIArcStatement : Prop :=
  ∀ {S : Type u} [TopologicalSpace S] (D F : Set S) (s t : S), IsClosedDisc D → F ⊆ D →
    s ≠ t → IsLineWithEnds F s t → F ∩ discBd D = {s, t} →
    ∃ A₁ A₂ Δ₁ Δ₂ : Set S, A₁ ≠ A₂ ∧ componentsIn (discBd D \ {s, t}) = {A₁, A₂} ∧
      IsClosedDisc Δ₁ ∧ IsClosedDisc Δ₂ ∧ Δ₁ ∪ Δ₂ = D ∧ Δ₁ ∩ Δ₂ = F ∧
      discBd Δ₁ = A₁ ∪ F ∧ discBd Δ₂ = A₂ ∪ F ∧
      componentsIn (D \ F) = {Δ₁ \ F, Δ₂ \ F}
def DiscUnionStatement : Prop :=
  ∀ {S : Type u} [TopologicalSpace S] [T2Space S] (Δ₁ Δ₂ L : Set S) (s t : S),
    IsClosedDisc Δ₁ → IsClosedDisc Δ₂ → IsLineWithEnds L s t → Δ₁ ∩ Δ₂ = L →
    L ⊆ discBd Δ₁ → L ⊆ discBd Δ₂ →
    IsClosedDisc (Δ₁ ∪ Δ₂) ∧ discBd (Δ₁ ∪ Δ₂) = (discBd Δ₁ ∪ discBd Δ₂) \ (L \ {s, t})
def PasteDiscStatement : Prop :=
  ∀ (S : Type u) [TopologicalSpace S] (C : Set S), IsSurface S → IsCuff C →
    ∃ (S' : Type u) (_ : TopologicalSpace S') (ι : S → S') (Δ : Set S'),
      IsSurface S' ∧ IsClosedEmbedding ι ∧ IsClosedDisc Δ ∧ range ι ∪ Δ = univ ∧
      range ι ∩ Δ = ι '' C ∧ discBd Δ = ι '' C ∧ bd S' = ι '' (bd S \ C)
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
theorem disc_boundary : DiscBoundaryStatement.{u} := by
  intro S _ Δ φ
  have h := image_bd_homeomorph φ
  rw [bd_closedUnitDisc] at h
  rw [discBd, ← h, image_image]
theorem IsClosedDisc.isOArc_discBd {S : Type u} [TopologicalSpace S] {Δ : Set S}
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
universe u
theorem HasLogOn.union_of_isPreconnected {T : Type u} [TopologicalSpace T] {A B : Set T}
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
theorem IsClosedDisc.exists_chart {S : Type u} [TopologicalSpace S] {D : Set S}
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
open Set Topology
variable {X : Type*} [TopologicalSpace X]
def IsAdmissible (γ : unitInterval → X) (T : Set unitInterval) : Prop :=
  IsClosed T ∧ (0 : unitInterval) ∈ T ∧ (1 : unitInterval) ∈ T ∧
    ∀ a ∈ T, ∀ b ∈ T, a < b → Ioo a b ∩ T = ∅ → γ a = γ b
private theorem isAdmissible_sInter [T2Space X] {γ : unitInterval → X} (hγ : Continuous γ) {c : Set (Set unitInterval)}
    (hc : ∀ T ∈ c, IsAdmissible γ T) (hchain : IsChain (· ⊆ ·) c) (hne : c.Nonempty) :
    IsAdmissible γ (⋂₀ c) := by
  refine ⟨isClosed_sInter fun T hT => (hc T hT).1, fun T hT => (hc T hT).2.1,
    fun T hT => (hc T hT).2.2.1, fun a ha b hb hab hgap => ?_⟩
  by_contra hne'
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := t2_separation hne'
  have hUn : γ ⁻¹' U ∈ 𝓝[>] a := mem_nhdsWithin_of_mem_nhds (hγ.continuousAt.preimage_mem_nhds
    (hU.mem_nhds haU))
  have hVn : γ ⁻¹' V ∈ 𝓝[<] b := mem_nhdsWithin_of_mem_nhds (hγ.continuousAt.preimage_mem_nhds
    (hV.mem_nhds hbV))
  obtain ⟨a', ha', hUsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hab).mp hUn
  obtain ⟨b', hb', hVsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hab).mp hVn
  have ha'' : a < a' := ha'
  have hb'' : b' < b := hb'
  obtain ⟨p, hp⟩ := exists_between (lt_min ha'' hab)
  have hpa' : p < a' := lt_of_lt_of_le hp.2 (min_le_left _ _)
  have hpb : p < b := lt_of_lt_of_le hp.2 (min_le_right _ _)
  obtain ⟨q, hq⟩ := exists_between (max_lt hb'' hpb)
  have hqb' : b' < q := lt_of_le_of_lt (le_max_left _ _) hq.1
  have hpq : p < q := lt_of_le_of_lt (le_max_right _ _) hq.1
  have hmiss : ∃ T ∈ c, Icc p q ∩ T = ∅ := by
    by_contra hall
    push Not at hall
    have hcomp : IsCompact (Icc p q) := isCompact_Icc
    have hnon := hcomp.inter_iInter_nonempty (fun T : c => T.1) (fun T => (hc T.1 T.2).1) ?_
    · obtain ⟨z, hz1, hz2⟩ := hnon
      have hz : z ∈ ⋂₀ c := mem_sInter.mpr fun T hT => mem_iInter.mp hz2 ⟨T, hT⟩
      have hzgap : z ∈ Ioo a b := ⟨lt_of_lt_of_le hp.1 hz1.1, lt_of_le_of_lt hz1.2 hq.2⟩
      have : z ∈ Ioo a b ∩ ⋂₀ c := ⟨hzgap, hz⟩
      rw [hgap] at this
      exact this
    · intro s
      induction s using Finset.induction_on with
      | empty =>
        obtain ⟨T, hT⟩ := hne
        obtain ⟨z, hz⟩ := hall T hT
        exact ⟨z, hz.1, by simp⟩
      | insert T s hTs ih =>
        obtain ⟨z, hz1, hz2⟩ := ih
        by_cases hs : s = ∅
        · subst hs
          obtain ⟨z', hz'⟩ := hall T.1 T.2
          exact ⟨z', hz'.1, by simpa using hz'.2⟩
        · 
          have hmin : ∃ T' ∈ c, (T' ⊆ T.1) ∧ ∀ W ∈ s, T' ⊆ W.1 := by
            have : ∀ s : Finset c, ∃ T' ∈ c, (T' ⊆ T.1) ∧ ∀ W ∈ s, T' ⊆ W.1 := by
              intro s
              induction s using Finset.induction_on with
              | empty => exact ⟨T.1, T.2, Subset.rfl, by simp⟩
              | insert W s _ ih =>
                obtain ⟨T', hT', h1, h2⟩ := ih
                rcases hchain.total hT' W.2 with h | h
                · refine ⟨T', hT', h1, ?_⟩
                  intro W' hW'
                  rcases Finset.mem_insert.mp hW' with rfl | hW'
                  · exact h
                  · exact h2 W' hW'
                · refine ⟨W.1, W.2, h.trans h1, ?_⟩
                  intro W' hW'
                  rcases Finset.mem_insert.mp hW' with rfl | hW'
                  · exact Subset.rfl
                  · exact h.trans (h2 W' hW')
            exact this s
          obtain ⟨T', hT', h1, h2⟩ := hmin
          obtain ⟨z', hz'⟩ := hall T' hT'
          refine ⟨z', hz'.1, ?_⟩
          simp only [Finset.set_biInter_insert]
          refine ⟨h1 hz'.2, ?_⟩
          simp only [mem_iInter]
          exact fun W hW => h2 W hW hz'.2
  obtain ⟨T, hT, hmissT⟩ := hmiss
  have haT : a ∈ T := mem_sInter.mp ha T hT
  have hbT : b ∈ T := mem_sInter.mp hb T hT
  have hTc : IsClosed T := (hc T hT).1
  have hL : IsCompact (T ∩ Iic p) := hTc.isCompact.inter_right isClosed_Iic
  have hR : IsCompact (T ∩ Ici q) := hTc.isCompact.inter_right isClosed_Ici
  obtain ⟨l, hl, hlmax⟩ := hL.exists_isGreatest ⟨a, haT, hp.1.le⟩
  obtain ⟨r, hr, hrmin⟩ := hR.exists_isLeast ⟨b, hbT, hq.2.le⟩
  have hal : a ≤ l := hlmax ⟨haT, hp.1.le⟩
  have hrb : r ≤ b := hrmin ⟨hbT, hq.2.le⟩
  have hlr : l < r := lt_of_le_of_lt hl.2 (lt_of_lt_of_le hpq hr.2)
  have hgapT : Ioo l r ∩ T = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro z ⟨hz1, hzT⟩
    rcases le_total z p with h | h
    · exact absurd (hlmax ⟨hzT, h⟩) (not_le.mpr hz1.1)
    · rcases le_total z q with h' | h'
      · have : z ∈ Icc p q ∩ T := ⟨⟨h, h'⟩, hzT⟩
        rw [hmissT] at this
        exact this
      · exact absurd (hrmin ⟨hzT, h'⟩) (not_le.mpr hz1.2)
  have heq := (hc T hT).2.2.2 l hl.1 r hr.1 hlr hgapT
  have hlU : γ l ∈ U := by
    rcases eq_or_lt_of_le hal with h | h
    · rw [← h]; exact haU
    · exact hUsub ⟨h, lt_of_le_of_lt hl.2 hpa'⟩
  have hrV : γ r ∈ V := by
    rcases eq_or_lt_of_le hrb with h | h
    · rw [h]; exact hbV
    · exact hVsub ⟨lt_of_lt_of_le hqb' hr.2, h⟩
  exact Set.disjoint_left.mp hUV hlU (heq ▸ hrV)
theorem exists_minimal_admissible [T2Space X] {γ : unitInterval → X} (hγ : Continuous γ) :
    ∃ T, Minimal (IsAdmissible γ) T := by
  have hS : IsAdmissible γ (univ : Set unitInterval) :=
    ⟨isClosed_univ, mem_univ _, mem_univ _, fun a _ b _ hab h => by
      obtain ⟨z, hz⟩ := exists_between hab
      have : z ∈ Ioo a b ∩ univ := ⟨hz, mem_univ _⟩
      rw [h] at this
      exact absurd this (notMem_empty z)⟩
  obtain ⟨T, -, hT⟩ := zorn_superset_nonempty {T | IsAdmissible γ T}
    (fun c hc hchain hne => ⟨⋂₀ c, isAdmissible_sInter hγ hc hchain hne,
      fun T hT => sInter_subset_of_mem hT⟩) univ hS
  exact ⟨T, hT⟩
private theorem exists_collapse (Z : Set unitInterval) (hne : Z.Nonempty)
    (hdense : ∀ y ∈ Z, ∀ y' ∈ Z, y < y' → ∃ z ∈ Z, y < z ∧ z < y')
    (hmax : ∀ y ∈ Z, ∃ z ∈ Z, y < z) (hmin : ∀ y ∈ Z, ∃ z ∈ Z, z < y) :
    ∃ c : unitInterval → unitInterval, Monotone c ∧ Continuous c ∧ Dense (c '' Z) ∧ c 0 = 0 ∧ c 1 = 1 ∧
      (∀ y ∈ Z, ∀ y' ∈ Z, y < y' → c y < c y') ∧
      (∀ s t : unitInterval, s < t → Ioc s t ∩ Z = ∅ → c s = c t) := by
  obtain ⟨S, hScount, hSdense⟩ := TopologicalSpace.exists_countable_dense Z
  have hbetween : ∀ y y' : Z, y < y' → ∃ d ∈ S, y < d ∧ d < y' := by
    intro y y' hyy
    obtain ⟨z, hz, h1, h2⟩ := hdense y.1 y.2 y'.1 y'.2 hyy
    have hopen : IsOpen {w : Z | y < w ∧ w < y'} :=
      isOpen_Ioo.preimage continuous_subtype_val
    obtain ⟨d, hd1, hd2⟩ := hSdense.inter_open_nonempty _ hopen ⟨⟨z, hz⟩, h1, h2⟩
    exact ⟨d, hd2, hd1.1, hd1.2⟩
  let D := S
  have : Countable D := hScount.to_subtype
  have hDne : Nonempty D := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨z, hz, hyz⟩ := hmax y hy
    obtain ⟨d, hd, -⟩ := hbetween ⟨y, hy⟩ ⟨z, hz⟩ hyz
    exact ⟨⟨d, hd⟩⟩
  have : DenselyOrdered D := ⟨fun a b hab => by
    obtain ⟨d, hd, h1, h2⟩ := hbetween a.1 b.1 hab
    exact ⟨⟨d, hd⟩, h1, h2⟩⟩
  have : NoMaxOrder D := ⟨fun a => by
    obtain ⟨z, hz, h⟩ := hmax a.1.1 a.1.2
    obtain ⟨d, hd, h1, -⟩ := hbetween a.1 ⟨z, hz⟩ h
    exact ⟨⟨d, hd⟩, h1⟩⟩
  have : NoMinOrder D := ⟨fun a => by
    obtain ⟨z, hz, h⟩ := hmin a.1.1 a.1.2
    obtain ⟨d, hd, -, h2⟩ := hbetween ⟨z, hz⟩ a.1 h
    exact ⟨⟨d, hd⟩, h2⟩⟩
  let E := Ioo (0 : ℚ) 1
  have : Countable E := Subtype.countable
  have hEne : Nonempty E := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  have : DenselyOrdered E := ⟨fun a b hab => by
    obtain ⟨q, h1, h2⟩ := exists_between (show (a : ℚ) < b from hab)
    exact ⟨⟨q, a.2.1.trans h1, h2.trans b.2.2⟩, h1, h2⟩⟩
  have : NoMaxOrder E := ⟨fun a => by
    obtain ⟨q, h1, h2⟩ := exists_between a.2.2
    exact ⟨⟨q, a.2.1.trans h1, h2⟩, h1⟩⟩
  have : NoMinOrder E := ⟨fun a => by
    obtain ⟨q, h1, h2⟩ := exists_between a.2.1
    exact ⟨⟨q, h1, h2.trans a.2.2⟩, h2⟩⟩
  obtain ⟨e⟩ : Nonempty (D ≃o E) := Order.iso_of_countable_dense D E
  let v : D → ℝ := fun d => ((e d : ℚ) : ℝ)
  have hv0 : ∀ d, 0 ≤ v d := fun d => by
    have := (e d).2.1
    simp only [v]
    exact_mod_cast this.le
  have hv1 : ∀ d, v d ≤ 1 := fun d => by
    have := (e d).2.2
    simp only [v]
    exact_mod_cast this.le
  have hvmono : ∀ {a b : D}, a ≤ b → v a ≤ v b := fun {a b} h => by
    have : (e a : ℚ) ≤ e b := e.monotone h
    simp only [v]
    exact_mod_cast this
  have hvstrict : ∀ {a b : D}, a < b → v a < v b := fun {a b} h => by
    have : (e a : ℚ) < e b := e.strictMono h
    simp only [v]
    exact_mod_cast this
  let W : unitInterval → Set ℝ := fun t => insert 0 (v '' {d : D | ((d : Z) : unitInterval) ≤ t})
  have hWbdd : ∀ t, BddAbove (W t) := fun t => ⟨1, by
    rintro x (rfl | ⟨d, -, rfl⟩)
    · exact zero_le_one
    · exact hv1 d⟩
  have hWne : ∀ t, (W t).Nonempty := fun t => ⟨0, mem_insert _ _⟩
  let r : unitInterval → ℝ := fun t => sSup (W t)
  have hr0 : ∀ t, 0 ≤ r t := fun t => le_csSup (hWbdd t) (mem_insert _ _)
  have hr1 : ∀ t, r t ≤ 1 := fun t => csSup_le (hWne t) (by
    rintro x (rfl | ⟨d, -, rfl⟩)
    · exact zero_le_one
    · exact hv1 d)
  let c : unitInterval → unitInterval := fun t => ⟨r t, hr0 t, hr1 t⟩
  have hcmono : Monotone c := by
    intro s t hst
    refine csSup_le_csSup (hWbdd t) (hWne s) ?_
    rintro x (rfl | ⟨d, hd, rfl⟩)
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ ⟨d, le_trans hd hst, rfl⟩
  have hcD : ∀ d : D, r ((d : Z) : unitInterval) = v d := by
    intro d
    refine le_antisymm (csSup_le (hWne _) ?_) (le_csSup (hWbdd _) (mem_insert_of_mem _ ⟨d, le_refl ((d : Z) : unitInterval), rfl⟩))
    rintro x (rfl | ⟨d', hd', rfl⟩)
    · exact hv0 d
    · exact hvmono hd'
  have hdenseimg : Dense (c '' Z) := by
    refine dense_of_exists_between fun a b hab => ?_
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show (a : ℝ) < b from hab)
    have hq0 : (0 : ℝ) < q := lt_of_le_of_lt a.2.1 h1
    have hq1 : (q : ℝ) < 1 := lt_of_lt_of_le h2 b.2.2
    have hq0' : (0 : ℚ) < q := by exact_mod_cast hq0
    have hq1' : q < (1 : ℚ) := by exact_mod_cast hq1
    let d : D := e.symm ⟨q, hq0', hq1'⟩
    have hdv : v d = q := by simp [v, d]
    refine ⟨c ((d : Z) : unitInterval), ⟨_, (d : Z).2, rfl⟩, ?_, ?_⟩
    · show (a : ℝ) < r _
      rw [hcD, hdv]
      exact h1
    · show r _ < (b : ℝ)
      rw [hcD, hdv]
      exact h2
  have hcc : Continuous c := hcmono.continuous_of_denseRange
    (hdenseimg.mono (image_subset_range c Z))
  have hsurj : Function.Surjective c := by
    have hcl : IsClosed (range c) := (isCompact_range hcc).isClosed
    have : range c = univ :=
      (hdenseimg.mono (image_subset_range c Z)).closure_eq ▸ hcl.closure_eq.symm
    exact range_eq_univ.mp this
  refine ⟨c, hcmono, hcc, hdenseimg, ?_, ?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hsurj 0
    have h := hcmono (unitInterval.nonneg' (t := t))
    rw [ht] at h
    exact le_antisymm h unitInterval.nonneg'
  · obtain ⟨t, ht⟩ := hsurj 1
    have h := hcmono (unitInterval.le_one' (t := t))
    rw [ht] at h
    exact le_antisymm unitInterval.le_one' h
  · intro y hy y' hy' hyy
    obtain ⟨d₁, hd₁, h1, h2⟩ := hbetween ⟨y, hy⟩ ⟨y', hy'⟩ hyy
    obtain ⟨d₂, hd₂, h3, h4⟩ := hbetween d₁ ⟨y', hy'⟩ h2
    have h5 : c y ≤ c (d₁ : unitInterval) := hcmono (le_of_lt h1)
    have h6 : c (d₂ : unitInterval) ≤ c y' := hcmono (le_of_lt h4)
    have h7 : c (d₁ : unitInterval) < c (d₂ : unitInterval) := by
      show r _ < r _
      rw [hcD ⟨d₁, hd₁⟩, hcD ⟨d₂, hd₂⟩]
      exact hvstrict h3
    exact lt_of_le_of_lt h5 (lt_of_lt_of_le h7 h6)
  · intro s t hst hgap
    refine Subtype.ext ?_
    show sSup (W s) = sSup (W t)
    have : W s = W t := by
      refine congrArg (insert 0) (congrArg _ ?_)
      ext d
      constructor
      · exact fun h => le_trans h hst.le
      · intro h
        by_contra hd
        have hm : ((d : Z) : unitInterval) ∈ Ioc s t ∩ Z := ⟨⟨not_le.mp hd, h⟩, (d : Z).2⟩
        rw [hgap] at hm
        exact hm
    rw [this]
section Minimal
variable [T2Space X] {γ : unitInterval → X} {T : Set unitInterval}
omit [TopologicalSpace X] [T2Space X] in
private theorem Ioo_inter_eq_empty (hT : Minimal (IsAdmissible γ) T) {s t : unitInterval} (hs : s ∈ T)
    (ht : t ∈ T) (_hst : s < t) (heq : γ s = γ t) : Ioo s t ∩ T = ∅ := by
  have hadm : IsAdmissible γ (T \ Ioo s t) := by
    refine ⟨hT.1.1.sdiff isOpen_Ioo, ⟨hT.1.2.1, fun h => absurd h.1 (unitInterval.nonneg' (t := s)).not_gt⟩,
      ⟨hT.1.2.2.1, fun h => absurd h.2 (unitInterval.le_one' (t := t)).not_gt⟩, ?_⟩
    rintro a ⟨haT, ha⟩ b ⟨hbT, hb⟩ hab hgap
    by_cases hempty : Ioo a b ∩ T = ∅
    · exact hT.1.2.2.2 a haT b hbT hab hempty
    obtain ⟨z, hz, hzT⟩ := nonempty_iff_ne_empty.mpr hempty
    have hzin : z ∈ Ioo s t := by
      by_contra hn
      have : z ∈ Ioo a b ∩ (T \ Ioo s t) := ⟨hz, hzT, hn⟩
      rw [hgap] at this
      exact this
    have has : a ≤ s := by
      by_contra hc
      exact ha ⟨not_le.mp hc, hz.1.trans hzin.2⟩
    have htb : t ≤ b := by
      by_contra hc
      exact hb ⟨hzin.1.trans hz.2, not_le.mp hc⟩
    have hab' : a = s := by
      by_contra hne
      have : s ∈ Ioo a b ∩ (T \ Ioo s t) :=
        ⟨⟨lt_of_le_of_ne has hne, hzin.1.trans hz.2⟩, hs, fun h => lt_irrefl _ h.1⟩
      rw [hgap] at this
      exact this
    have hbb : b = t := by
      by_contra hne
      have : t ∈ Ioo a b ∩ (T \ Ioo s t) :=
        ⟨⟨hz.1.trans hzin.2, lt_of_le_of_ne htb (Ne.symm hne)⟩, ht, fun h => lt_irrefl _ h.2⟩
      rw [hgap] at this
      exact this
    rw [hab', hbb]
    exact heq
  have hsub : T ⊆ T \ Ioo s t := hT.2 hadm sdiff_subset
  rw [eq_empty_iff_forall_notMem]
  rintro z ⟨hz, hzT⟩
  exact (hsub hzT).2 hz
private def IsRightEnd (T : Set unitInterval) (t : unitInterval) : Prop := ∃ a ∈ T, a < t ∧ Ioo a t ∩ T = ∅
private theorem exists_between_of_ne (hγ : Continuous γ) (hT : Minimal (IsAdmissible γ) T)
    {s t : unitInterval} (hs : s ∈ T) (ht : t ∈ T) (hst : s < t) (hne : γ s ≠ γ t) :
    ∃ z ∈ T, s < z ∧ z < t ∧ ¬ IsRightEnd T z ∧ γ z ≠ γ s ∧ γ z ≠ γ t := by
  have hTc := hT.1.1
  have hA : IsCompact (T ∩ Icc s t ∩ γ ⁻¹' {γ s}) :=
    (hTc.inter isClosed_Icc).isCompact.inter_right (isClosed_singleton.preimage hγ)
  obtain ⟨a, ha, hamax⟩ := hA.exists_isGreatest ⟨s, ⟨hs, le_rfl, hst.le⟩, rfl⟩
  have hB : IsCompact (T ∩ Icc a t ∩ γ ⁻¹' {γ t}) :=
    (hTc.inter isClosed_Icc).isCompact.inter_right (isClosed_singleton.preimage hγ)
  obtain ⟨b, hb, hbmin⟩ := hB.exists_isLeast ⟨t, ⟨ht, ha.1.2.2, le_rfl⟩, rfl⟩
  have hγa : γ a = γ s := ha.2
  have hγb : γ b = γ t := hb.2
  have hab : a < b := lt_of_le_of_ne hb.1.2.1 fun h => hne (by rw [← hγa, h, hγb])
  have hgapne : Ioo a b ∩ T ≠ ∅ := fun h => hne (by rw [← hγa, ← hγb]; exact hT.1.2.2.2 a ha.1.1 b hb.1.1 hab h)
  obtain ⟨p, hp, hpT⟩ := nonempty_iff_ne_empty.mpr hgapne
  have hsa : s ≤ a := ha.1.2.1
  have hbt : b ≤ t := hb.1.2.2
  have hps : γ p ≠ γ s := fun h =>
    absurd (hamax ⟨⟨hpT, hsa.trans hp.1.le, hp.2.le.trans hbt⟩, h⟩) (not_le.mpr hp.1)
  have hpt : γ p ≠ γ t := fun h =>
    absurd (hbmin ⟨⟨hpT, hp.1.le, hp.2.le.trans hbt⟩, h⟩) (not_le.mpr hp.2)
  by_cases hre : IsRightEnd T p
  · obtain ⟨q, hqT, hqp, hgap⟩ := hre
    have hγq : γ q = γ p := hT.1.2.2.2 q hqT p hpT hqp hgap
    have haq : a ≤ q := by
      by_contra hc
      have : a ∈ Ioo q p ∩ T := ⟨⟨not_le.mp hc, hp.1⟩, ha.1.1⟩
      rw [hgap] at this
      exact this
    have haq' : a < q := lt_of_le_of_ne haq fun h => hps (by rw [← hγq, ← h, hγa])
    refine ⟨q, hqT, lt_of_le_of_lt hsa haq', hqp.trans (hp.2.trans_le hbt), ?_, hγq ▸ hps, hγq ▸ hpt⟩
    rintro ⟨q', hq'T, hq'q, hgap'⟩
    have hγq' : γ q' = γ q := hT.1.2.2.2 q' hq'T q hqT hq'q hgap'
    have := Ioo_inter_eq_empty hT hq'T hpT (hq'q.trans hqp) (hγq'.trans hγq)
    have hm : q ∈ Ioo q' p ∩ T := ⟨⟨hq'q, hqp⟩, hqT⟩
    rw [this] at hm
    exact hm
  · exact ⟨p, hpT, lt_of_le_of_lt hsa hp.1, hp.2.trans_le hbt, hre, hps, hpt⟩
private def coreSet (T : Set unitInterval) (γ : unitInterval → X) : Set unitInterval :=
  {t | t ∈ T ∧ ¬ IsRightEnd T t ∧ γ t ≠ γ 0 ∧ γ t ≠ γ 1}
private theorem exists_core_between (hγ : Continuous γ) (hT : Minimal (IsAdmissible γ) T)
    (h01 : γ 0 ≠ γ 1) {s t : unitInterval} (hs : s ∈ T) (ht : t ∈ T) (hst : s < t) (hne : γ s ≠ γ t) :
    ∃ z ∈ coreSet T γ, s < z ∧ z < t ∧ γ z ≠ γ s := by
  have hTc := hT.1.1
  have h0T := hT.1.2.1
  have h1T := hT.1.2.2.1
  have hA : IsCompact (T ∩ γ ⁻¹' {γ 0}) := hTc.isCompact.inter_right (isClosed_singleton.preimage hγ)
  have hB : IsCompact (T ∩ γ ⁻¹' {γ 1}) := hTc.isCompact.inter_right (isClosed_singleton.preimage hγ)
  obtain ⟨a, ha, hamax⟩ := hA.exists_isGreatest ⟨0, h0T, rfl⟩
  obtain ⟨b, hb, hbmin⟩ := hB.exists_isLeast ⟨1, h1T, rfl⟩
  have hγa : γ a = γ 0 := ha.2
  have hγb : γ b = γ 1 := hb.2
  have h01lt : (0 : unitInterval) < 1 := zero_lt_one
  have hend0 : ∀ z ∈ T, z < a → z = 0 := by
    intro z hz hza
    by_contra h0
    have hzpos : 0 < z := lt_of_le_of_ne unitInterval.nonneg' (Ne.symm h0)
    have := Ioo_inter_eq_empty hT h0T ha.1 (hzpos.trans hza) hγa.symm
    have hm : z ∈ Ioo 0 a ∩ T := ⟨⟨hzpos, hza⟩, hz⟩
    rw [this] at hm
    exact hm
  have hend1 : ∀ z ∈ T, b < z → z = 1 := by
    intro z hz hbz
    by_contra h1
    have hzlt : z < 1 := lt_of_le_of_ne unitInterval.le_one' h1
    have := Ioo_inter_eq_empty hT hb.1 h1T (hbz.trans hzlt) hγb
    have hm : z ∈ Ioo b 1 ∩ T := ⟨⟨hbz, hzlt⟩, hz⟩
    rw [this] at hm
    exact hm
  have hab : a < b := by
    rcases lt_trichotomy a b with h | h | h
    · exact h
    · exact absurd (by rw [← hγa, h, hγb]) h01
    · exact absurd (by rw [← hγb, hend0 b hb.1 h]) h01.symm
  have hsb : s < b := by
    by_contra hc
    rw [not_lt] at hc
    have ht1 : t = 1 := hend1 t ht (lt_of_le_of_lt hc hst)
    rcases eq_or_lt_of_le hc with h | h
    · exact hne (by rw [← h, hγb, ht1])
    · have hs1 := hend1 s hs h
      rw [hs1, ht1] at hst
      exact lt_irrefl _ hst
  have hat : a < t := by
    by_contra hc
    rw [not_lt] at hc
    have hs0 : s = 0 := hend0 s hs (lt_of_lt_of_le hst hc)
    rcases eq_or_lt_of_le hc with h | h
    · exact hne (by rw [h, hγa, hs0])
    · have ht0 := hend0 t ht h
      rw [ht0, hs0] at hst
      exact lt_irrefl _ hst
  set s₁ := max s a with hs₁
  set t₁ := min t b with ht₁
  have hs₁T : s₁ ∈ T := by
    rcases max_choice s a with h | h <;> rw [hs₁, h]
    · exact hs
    · exact ha.1
  have ht₁T : t₁ ∈ T := by
    rcases min_choice t b with h | h <;> rw [ht₁, h]
    · exact ht
    · exact hb.1
  have hst₁ : s₁ < t₁ := max_lt (lt_min hst hsb) (lt_min hat hab)
  have hne₁ : γ s₁ ≠ γ t₁ := by
    intro h
    rcases max_choice s a with h1 | h1 <;> rcases min_choice t b with h2 | h2 <;>
      rw [hs₁, ht₁, h1, h2] at h
    · exact hne h
    · exact absurd (hbmin ⟨hs, h.trans hγb⟩) (not_le.mpr hsb)
    · exact absurd (hamax ⟨ht, (h.symm.trans hγa)⟩) (not_le.mpr hat)
    · exact h01 (by rw [← hγa, h, hγb])
  obtain ⟨z, hzT, h1, h2, hre, h3, h4⟩ := exists_between_of_ne hγ hT hs₁T ht₁T hst₁ hne₁
  have hza : a < z := lt_of_le_of_lt (le_max_right _ _) h1
  have hzb : z < b := lt_of_lt_of_le h2 (min_le_right _ _)
  have hz0 : γ z ≠ γ 0 := fun h => absurd (hamax ⟨hzT, h⟩) (not_le.mpr hza)
  have hz1 : γ z ≠ γ 1 := fun h => absurd (hbmin ⟨hzT, h⟩) (not_le.mpr hzb)
  refine ⟨z, ⟨hzT, hre, hz0, hz1⟩, lt_of_le_of_lt (le_max_left _ _) h1,
    lt_of_lt_of_le h2 (min_le_left _ _), ?_⟩
  intro h
  rcases max_choice s a with h' | h'
  · rw [hs₁, h'] at h3
    exact h3 h
  · 
    rw [hs₁, h'] at h3
    have hsa : s ≤ a := max_eq_right_iff.mp h'
    rcases eq_or_lt_of_le hsa with he | hl
    · exact h3 (by rw [h, he])
    · have := Ioo_inter_eq_empty hT hs hzT (hl.trans hza) h.symm
      have hm : a ∈ Ioo s z ∩ T := ⟨⟨hl, hza⟩, ha.1⟩
      rw [this] at hm
      exact hm
end Minimal
theorem exists_arc_of_path [T2Space X] {γ : unitInterval → X} (hγ : Continuous γ) (h01 : γ 0 ≠ γ 1) :
    ∃ e : unitInterval → X, Continuous e ∧ Function.Injective e ∧ e 0 = γ 0 ∧ e 1 = γ 1 ∧
      range e ⊆ range γ := by
  classical
  obtain ⟨T, hT⟩ := exists_minimal_admissible hγ
  have h0T := hT.1.2.1
  have h1T := hT.1.2.2.1
  have h01lt : (0 : unitInterval) < 1 := zero_lt_one
  have hZsub : coreSet T γ ⊆ T := fun _ h => h.1
  have hcore := fun {s t : unitInterval} => @exists_core_between X _ _ γ T hγ hT h01 s t
  have hdist : ∀ y ∈ coreSet T γ, ∀ y' ∈ coreSet T γ, y < y' → γ y ≠ γ y' := by
    intro y hy y' hy' hyy heq
    exact hy'.2.1 ⟨y, hy.1, hyy, Ioo_inter_eq_empty hT hy.1 hy'.1 hyy heq⟩
  obtain ⟨c, hcm, hcc, hcd, hc0, hc1, hcs, hcgap⟩ := exists_collapse (coreSet T γ)
    (by
      obtain ⟨z, hz, -⟩ := hcore h0T h1T h01lt h01
      exact ⟨z, hz⟩)
    (fun y hy y' hy' hyy => by
      obtain ⟨z, hz, h1, h2, -⟩ := hcore hy.1 hy'.1 hyy (hdist y hy y' hy' hyy)
      exact ⟨z, hz, h1, h2⟩)
    (fun y hy => by
      have hy1 : y < 1 := lt_of_le_of_ne unitInterval.le_one' fun h => hy.2.2.2 (by rw [h])
      obtain ⟨z, hz, h1, -⟩ := hcore hy.1 h1T hy1 hy.2.2.2
      exact ⟨z, hz, h1⟩)
    (fun y hy => by
      have hy0 : 0 < y := lt_of_le_of_ne unitInterval.nonneg' fun h => hy.2.2.1 (by rw [← h])
      obtain ⟨z, hz, -, h2, -⟩ := hcore h0T hy.1 hy0 (Ne.symm hy.2.2.1)
      exact ⟨z, hz, h2⟩)
  have hTcl : IsClosed T := hT.1.1
  have hcT : c '' T = univ := by
    have h1 : IsClosed (c '' T) := (hTcl.isCompact.image hcc).isClosed
    have h2 : closure (c '' coreSet T γ) ⊆ c '' T :=
      h1.closure_subset_iff.mpr (image_mono hZsub)
    rw [hcd.closure_eq] at h2
    exact univ_subset_iff.mp h2
  have hlt : ∀ s ∈ T, ∀ t ∈ T, s < t → γ s ≠ γ t → c s < c t := by
    intro s hs t ht hst hne
    obtain ⟨z, hz, h1, h2, h3⟩ := hcore hs ht hst hne
    obtain ⟨z', hz', h4, h5, -⟩ := hcore hs hz.1 h1 (Ne.symm h3)
    exact lt_of_le_of_lt (hcm h4.le) (lt_of_lt_of_le (hcs z' hz' z hz h5) (hcm h2.le))
  have hfib : ∀ s ∈ T, ∀ t ∈ T, c s = c t → γ s = γ t := by
    intro s hs t ht h
    rcases lt_trichotomy s t with hst | rfl | hst
    · by_contra hne
      exact absurd h (hlt s hs t ht hst hne).ne
    · rfl
    · by_contra hne
      exact absurd h (hlt t ht s hs hst (Ne.symm hne)).ne'
  let cT : T → unitInterval := fun t => c t
  have hcTc : Continuous cT := hcc.comp continuous_subtype_val
  have hcTs : Function.Surjective cT := fun r => by
    have : r ∈ c '' T := hcT ▸ mem_univ r
    obtain ⟨t, ht, rfl⟩ := this
    exact ⟨⟨t, ht⟩, rfl⟩
  have : CompactSpace T := isCompact_iff_compactSpace.mp hTcl.isCompact
  have hq : IsQuotientMap cT := hcTc.isClosedMap.isQuotientMap hcTc hcTs
  let e : unitInterval → X := fun r => γ (Classical.choose (hcTs r)).1
  have hee : ∀ t : T, e (cT t) = γ t := fun t =>
    hfib _ (Classical.choose (hcTs (cT t))).2 _ t.2 (Classical.choose_spec (hcTs (cT t)))
  have hecont : Continuous e := by
    rw [hq.continuous_iff]
    have : e ∘ cT = fun t : T => γ t := funext hee
    rw [this]
    exact hγ.comp continuous_subtype_val
  refine ⟨e, hecont, ?_, ?_, ?_, ?_⟩
  · intro r r' h
    obtain ⟨s, rfl⟩ := hcTs r
    obtain ⟨t, rfl⟩ := hcTs r'
    rw [hee, hee] at h
    have key : ∀ s t : unitInterval, s ∈ T → t ∈ T → s < t → γ s = γ t → c s = c t := by
      intro s t hs ht hst heq
      refine hcgap s t hst ?_
      have hgap := Ioo_inter_eq_empty hT hs ht hst heq
      rw [eq_empty_iff_forall_notMem]
      rintro z ⟨hz1, hz2⟩
      rcases eq_or_lt_of_le hz1.2 with he | hl
      · exact (he ▸ hz2).2.1 ⟨s, hs, hst, hgap⟩
      · have : z ∈ Ioo s t ∩ T := ⟨⟨hz1.1, hl⟩, hz2.1⟩
        rw [hgap] at this
        exact this
    rcases lt_trichotomy s.1 t.1 with hst | hst | hst
    · exact key _ _ s.2 t.2 hst h
    · exact congrArg cT (Subtype.ext hst)
    · exact (key _ _ t.2 s.2 hst h.symm).symm
  · have := hee ⟨0, h0T⟩
    simpa [cT, hc0] using this
  · have := hee ⟨1, h1T⟩
    simpa [cT, hc1] using this
  · rintro _ ⟨r, rfl⟩
    exact ⟨_, rfl⟩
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
def inner (F : Set ℂ) : Set ℂ := {z | z ∉ F ∧ Bornology.IsBounded (connectedComponentIn Fᶜ z)}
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
def closedInner (F : Set ℂ) : Set ℂ := inner F ∪ F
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
def BdMatch (F F' : Set ℂ) (h k : ℂ → ℂ) : Prop :=
  MapsTo h F F' ∧ MapsTo k F' F ∧ LeftInvOn k h F ∧ RightInvOn k h F' ∧
    ContinuousOn h F ∧ ContinuousOn k F'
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
theorem IsClosedDisc.image {S : Type u} {T : Type v} [TopologicalSpace S] [TopologicalSpace T]
    {Δ : Set S} (hΔ : IsClosedDisc Δ) {f : S → T} {f' : T → S} (hf : ContinuousOn f Δ)
    (hf' : ContinuousOn f' (f '' Δ)) (hl : LeftInvOn f' f Δ) :
    IsClosedDisc (f '' Δ) ∧ discBd (f '' Δ) = f '' discBd Δ := by
  obtain ⟨e, he⟩ := exists_homeomorph_image hf hf' hl
  obtain ⟨φ⟩ := hΔ
  refine ⟨⟨φ.trans e⟩, ?_⟩
  rw [disc_boundary.{v} (f '' Δ) (φ.trans e), disc_boundary.{u} Δ φ, image_image]
  exact image_congr fun x _ => he (φ x)
theorem image_connectedComponentIn {S : Type u} {T : Type v} [TopologicalSpace S]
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
theorem componentsIn_image {S : Type u} {T : Type v} [TopologicalSpace S]
    [TopologicalSpace T] {X : Set S} {f : S → T} {f' : T → S} (hf : ContinuousOn f X)
    (hf' : ContinuousOn f' (f '' X)) (hl : LeftInvOn f' f X) :
    componentsIn (f '' X) = (fun C => f '' C) '' componentsIn X := by
  ext C
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, image_connectedComponentIn hf hf' hl hx⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, mem_image_of_mem f hx, (image_connectedComponentIn hf hf' hl hx).symm⟩
theorem IsPreconnected.subset_or_of_separated {T : Type u} [TopologicalSpace T] {A B C : Set T}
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
theorem componentsIn_union_eq_pair {T : Type u} [TopologicalSpace T] {A B : Set T} (hA : IsPreconnected A)
    (hB : IsPreconnected B) (hA' : A.Nonempty) (hB' : B.Nonempty) (h1 : Disjoint (closure A) B)
    (h2 : Disjoint A (closure B)) : componentsIn (A ∪ B) = {A, B} := by
  have hdisj : Disjoint A B := h1.mono_left subset_closure
  have key : ∀ {A' B' : Set T}, IsPreconnected A' → Disjoint (closure A') B' →
      Disjoint A' (closure B') → A' ∪ B' = A ∪ B → ∀ x ∈ A',
      connectedComponentIn (A ∪ B) x = A' := by
    intro A' B' hA1 h3 h4 hu x hx
    have hxm : x ∈ A ∪ B := hu ▸ Or.inl hx
    refine Subset.antisymm ?_ (hA1.subset_connectedComponentIn hx (hu ▸ subset_union_left))
    have hC := isPreconnected_connectedComponentIn (F := A ∪ B) (x := x)
    have hs : connectedComponentIn (A ∪ B) x ⊆ A' ∪ B' := hu ▸ connectedComponentIn_subset _ _
    rcases IsPreconnected.subset_or_of_separated hC hs h3 h4 with h | h
    · exact h
    · exact absurd (h (mem_connectedComponentIn hxm))
        (Set.disjoint_left.mp (h3.mono_left subset_closure) hx)
  have hA2 := key hA h1 h2 rfl
  have hB2 := key hB (by rw [disjoint_comm]; exact h2) (by rw [disjoint_comm]; exact h1)
    (union_comm _ _)
  ext C
  constructor
  · rintro ⟨x, hx | hx, rfl⟩
    · exact Or.inl (hA2 x hx)
    · exact Or.inr (hB2 x hx)
  · rintro (rfl | rfl)
    · obtain ⟨x, hx⟩ := hA'
      exact ⟨x, Or.inl hx, hA2 x hx⟩
    · obtain ⟨x, hx⟩ := hB'
      exact ⟨x, Or.inr hx, hB2 x hx⟩
theorem exists_bdMatch_closedInner {F F' : Set ℂ} (hF : Nonempty (Circle ≃ₜ F))
    (hF' : Nonempty (Circle ≃ₜ F')) {h₀ k₀ : ℂ → ℂ} (m : BdMatch F F' h₀ k₀) :
    ∃ ψ χ : ℂ → ℂ, BdMatch (closedInner F) (closedInner F') ψ χ ∧ EqOn ψ h₀ F := by
  obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_closedInner hF hF' m
  obtain ⟨ψ, χ, m', hv⟩ := exists_bdMatch Ψ
  have hsub : F ⊆ closedInner F := subset_union_right
  refine ⟨ψ, χ, m', fun z hz => ?_⟩
  rw [hv ⟨z, hsub hz⟩]
  exact hΨ ⟨z, hsub hz⟩ hz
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
theorem subset_of_side {T : Type u} [TopologicalSpace T] {C W G : Set T} (hC : IsPreconnected C) (hW : IsOpen W)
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
theorem exists_mid : ∃ t : unitInterval, 0 < t ∧ t < 1 := by
  refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, ?_, ?_⟩
  · exact Subtype.mk_lt_mk.mpr (by norm_num)
  · exact Subtype.mk_lt_mk.mpr (by norm_num)
theorem mem_Ioo_iff_ne {t : unitInterval} : t ∈ Ioo (0 : unitInterval) 1 ↔ t ≠ 0 ∧ t ≠ 1 := by
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨h0.ne', h1.ne⟩
  · rintro ⟨h0, h1⟩
    exact ⟨bot_lt_iff_ne_bot.mpr h0, lt_top_iff_ne_top.mpr h1⟩
theorem IsArcMap.range_sdiff {a : unitInterval → ℂ} (ha : IsArcMap a) :
    range a \ {a 0, a 1} = a '' Ioo 0 1 := by
  ext z
  constructor
  · rintro ⟨⟨t, rfl⟩, hz⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hz
    exact ⟨t, mem_Ioo_iff_ne.mpr ⟨fun h => hz.1 (by rw [h]), fun h => hz.2 (by rw [h])⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨h0, h1⟩ := mem_Ioo_iff_ne.mp ht
    refine ⟨⟨t, rfl⟩, ?_⟩
    simp only [mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨fun h => h0 (ha.2 h), fun h => h1 (ha.2 h)⟩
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
theorem IsCut.components {F : Set ℂ} {a b e : unitInterval → ℂ} (c : IsCut F a b e) (J : IsJordanParts F) :
    closedInner F \ range e =
        (closedInner (side a e) \ range e) ∪ (closedInner (side b e) \ range e) ∧
      componentsIn (closedInner F \ range e) =
        {closedInner (side a e) \ range e, closedInner (side b e) \ range e} ∧
      F \ {e 0, e 1} = (range a \ {e 0, e 1}) ∪ (range b \ {e 0, e 1}) ∧
      componentsIn (F \ {e 0, e 1}) = {range a \ {e 0, e 1}, range b \ {e 0, e 1}} ∧
      range a \ {e 0, e 1} ≠ range b \ {e 0, e 1} := by
  obtain ⟨f1, -, -, f4, -, -⟩ := c.closedInner_facts J
  have hu1 : closedInner F \ range e =
      (closedInner (side a e) \ range e) ∪ (closedInner (side b e) \ range e) := by
    rw [← f1, union_sdiff_distrib]
  have hu2 : F \ {e 0, e 1} = (range a \ {e 0, e 1}) ∪ (range b \ {e 0, e 1}) := by
    rw [← c.union, union_sdiff_distrib]
  have hpart : ∀ {d : unitInterval → ℂ}, Nonempty (Circle ≃ₜ side d e) →
      IsPreconnected (closedInner (side d e) \ range e) ∧
      (closedInner (side d e) \ range e).Nonempty ∧ IsClosed (closedInner (side d e)) := by
    rintro d ⟨φ⟩
    have J₁ := isJordanParts φ
    have hsub : inner (side d e) ⊆ closedInner (side d e) \ range e := fun z hz =>
      ⟨Or.inl hz, fun h => J₁.inner_subset_compl hz (Or.inr h)⟩
    refine ⟨J₁.isConnected_inner.isPreconnected.subset_closure hsub ?_,
      J₁.isConnected_inner.nonempty.mono hsub, J₁.isCompact_closure_inner.isClosed⟩
    rw [J₁.closure_inner]
    exact sdiff_subset
  obtain ⟨p1, n1, c1⟩ := hpart (d := a) c.oArc_side
  obtain ⟨p2, n2, c2⟩ := hpart (d := b) c.symm.oArc_side
  have hab : Disjoint (closure (closedInner (side a e) \ range e))
      (closedInner (side b e) \ range e) := by
    refine Set.disjoint_left.mpr fun z hz hz' => hz'.2 (f4 ⟨?_, hz'.1⟩)
    exact closure_minimal sdiff_subset c1 hz
  have hba : Disjoint (closedInner (side a e) \ range e)
      (closure (closedInner (side b e) \ range e)) := by
    refine Set.disjoint_left.mpr fun z hz hz' => hz.2 (f4 ⟨hz.1, ?_⟩)
    exact closure_minimal sdiff_subset c2 hz'
  have ea : range a \ {e 0, e 1} = a '' Ioo 0 1 := by
    rw [← c.a_zero, ← c.a_one, c.arc_a.range_sdiff]
  have eb : range b \ {e 0, e 1} = b '' Ioo 0 1 := by
    rw [← c.b_zero, ← c.b_one, c.arc_b.range_sdiff]
  obtain ⟨t₀, ht₀, ht₁⟩ := exists_mid
  have hA : (a '' Ioo 0 1).Nonempty := ⟨_, t₀, ⟨ht₀, ht₁⟩, rfl⟩
  have hB : (b '' Ioo 0 1).Nonempty := ⟨_, t₀, ⟨ht₀, ht₁⟩, rfl⟩
  have hd1 := disjoint_closure_open_arc c.arc_a c.meet
  have hd2 := disjoint_closure_open_arc c.arc_b (swap_meet c.meet)
  refine ⟨hu1, ?_, hu2, ?_, ?_⟩
  · rw [hu1]
    exact componentsIn_union_eq_pair p1 p2 n1 n2 hab hba
  · rw [hu2, ea, eb]
    exact componentsIn_union_eq_pair (isPreconnected_Ioo.image a c.arc_a.1.continuousOn)
      (isPreconnected_Ioo.image b c.arc_b.1.continuousOn) hA hB hd1
      (by rw [disjoint_comm]; exact hd2)
  · rw [ea, eb]
    intro h
    obtain ⟨z, hz⟩ := hA
    exact Set.disjoint_left.mp hd1 (subset_closure hz) (h ▸ hz)
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric
universe u
variable {S : Type u} [TopologicalSpace S]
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
theorem h_g (c : IsChart D h g) {Z : Set ℂ} (hZ : Z ⊆ closedBall 0 1) : h '' (g '' Z) = Z :=
  (c.hg.mono hZ).image_image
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
theorem components_g (c : IsChart D h g) {Z : Set ℂ} (hZ : Z ⊆ closedBall 0 1) :
    componentsIn (g '' Z) = (fun C => g '' C) '' componentsIn Z :=
  componentsIn_image (c.gc.mono hZ) (c.hc.mono (c.g_subset hZ)) (c.hg.mono hZ)
end IsChart
theorem disc_iArc : DiscIArcStatement.{u} := by
  intro S _ D F s t hD hFD hst hL hmeet
  obtain ⟨h, g, c⟩ := hD.exists_isChart
  obtain ⟨f, hf0, hf1⟩ := hL
  have hinjh : InjOn h D := c.gh.injOn
  have hsF : s ∈ F ∩ discBd D := hmeet ▸ Or.inl rfl
  have htF : t ∈ F ∩ discBd D := hmeet ▸ Or.inr rfl
  let e : unitInterval → ℂ := fun u => h (f u).1
  have he : IsArcMap e := by
    refine ⟨c.hc.comp_continuous (continuous_subtype_val.comp f.continuous) fun u => hFD (f u).2,
      fun u v huv => f.injective (Subtype.ext (hinjh (hFD (f u).2) (hFD (f v).2) huv))⟩
  have he0 : e 0 = h s := by
    simp only [e, hf0]
  have he1 : e 1 = h t := by
    simp only [e, hf1]
  have hne : e 0 ≠ e 1 := fun heq => zero_ne_one (he.2 heq)
  have hs0 : e 0 ∈ sphere (0 : ℂ) 1 := by
    rw [he0, ← c.bd]
    exact mem_image_of_mem h hsF.2
  have hs1 : e 1 ∈ sphere (0 : ℂ) 1 := by
    rw [he1, ← c.bd]
    exact mem_image_of_mem h htF.2
  have hin : ∀ u : unitInterval, u ≠ 0 → u ≠ 1 → e u ∈ inner (sphere (0 : ℂ) 1) := by
    intro u h0 h1
    rw [inner_sphere, mem_ball_zero_iff]
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp (c.hm (hFD (f u).2))) fun hn => ?_
    have hz : e u ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr hn
    rw [← c.bd] at hz
    obtain ⟨x, hx, hxe⟩ := hz
    have hxu : x = (f u).1 := hinjh (discBd_subset D hx) (hFD (f u).2) hxe
    have hmem : (f u).1 ∈ F ∩ discBd D := ⟨(f u).2, hxu ▸ hx⟩
    rw [hmeet] at hmem
    rcases hmem with h' | h'
    · exact h0 (f.injective (Subtype.ext (h'.trans hf0.symm)))
    · exact h1 (f.injective (Subtype.ext (h'.trans hf1.symm)))
  obtain ⟨φ₀⟩ := oArc_sphere
  have J₀ := isJordanParts φ₀
  obtain ⟨a, b, cut⟩ := exists_isCut φ₀ he hne hs0 hs1 hin
  have hFe : h '' F = range e := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨f.symm ⟨x, hx⟩, by simp [e]⟩
    · rintro ⟨u, rfl⟩
      exact ⟨(f u).1, (f u).2, rfl⟩
  have hFg : g '' range e = F := by
    rw [← hFe]
    exact c.g_h hFD
  have hends : g '' {e 0, e 1} = {s, t} := by
    rw [image_pair, he0, he1, c.gh (hFD hsF.1), c.gh (hFD htF.1)]
  obtain ⟨-, f2, f3, f4, -, -⟩ := cut.closedInner_facts J₀
  obtain ⟨u1, u2, u3, u4, u5⟩ := cut.components J₀
  rw [closedInner_sphere] at f2 f3 u1 u2
  have hA : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  have hrsub : range e ⊆ closedBall 0 1 := by
    rw [← hFe]
    exact c.image_subset hFD
  have hae : range a ⊆ closedBall 0 1 := fun z hz => hA (cut.union ▸ Or.inl hz)
  have hbe : range b ⊆ closedBall 0 1 := fun z hz => hA (cut.union ▸ Or.inr hz)
  have hpair : ({e 0, e 1} : Set ℂ) ⊆ closedBall 0 1 := by
    rintro z (rfl | rfl)
    · exact hA hs0
    · exact hA hs1
  obtain ⟨d1, d2⟩ := isClosedDisc_closedInner cut.oArc_side
  obtain ⟨d3, d4⟩ := isClosedDisc_closedInner cut.symm.oArc_side
  obtain ⟨g1, g2⟩ := c.disc_g f2 d1
  obtain ⟨g3, g4⟩ := c.disc_g f3 d3
  rw [d2] at g2
  rw [d4] at g4
  have hside : ∀ {d : unitInterval → ℂ}, d 0 = e 0 → d 1 = e 1 →
      side d e = (range d \ {e 0, e 1}) ∪ range e := by
    intro d h0 h1
    ext z
    constructor
    · rintro (hz | hz)
      · by_cases hend : z ∈ ({e 0, e 1} : Set ℂ)
        · rcases hend with rfl | rfl
          · exact Or.inr ⟨0, rfl⟩
          · exact Or.inr ⟨1, rfl⟩
        · exact Or.inl ⟨hz, hend⟩
      · exact Or.inr hz
    · rintro (hz | hz)
      · exact Or.inl hz.1
      · exact Or.inr hz
  have hsid₁ := hside cut.a_zero cut.a_one
  have hsid₂ := hside cut.b_zero cut.b_one
  have hinter : closedInner (side a e) ∩ closedInner (side b e) = range e := by
    refine Subset.antisymm f4 fun z hz => ⟨Or.inr (Or.inr hz), Or.inr (Or.inr hz)⟩
  refine ⟨g '' (range a \ {e 0, e 1}), g '' (range b \ {e 0, e 1}), _, _, ?_, ?_, g1, g3, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro hEq
    have := congrArg (fun X => h '' X) hEq
    rw [c.h_g (sdiff_subset.trans hae), c.h_g (sdiff_subset.trans hbe)] at this
    exact u5 this
  · rw [← c.g_sphere, ← hends, ← c.g_sdiff hA hpair, c.components_g (sdiff_subset.trans hA), u4,
      image_pair]
  · rw [← image_union, (cut.closedInner_facts J₀).1, closedInner_sphere, c.g_closedBall]
  · rw [← c.g_inter f2 f3, hinter, hFg]
  · rw [g2, hsid₁, image_union, hFg]
  · rw [g4, hsid₂, image_union, hFg]
  · have e3 : D \ F = g '' (closedBall 0 1 \ range e) := by
      rw [c.g_sdiff Subset.rfl hrsub, c.g_closedBall, hFg]
    rw [e3, c.components_g (sdiff_subset.trans Subset.rfl), u2, image_pair,
      c.g_sdiff f2 hrsub, c.g_sdiff f3 hrsub, hFg]
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric
universe u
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
variable {S : Type u} [TopologicalSpace S]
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
theorem disc_union : DiscUnionStatement.{u} := by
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
universe u v
theorem exists_inv_of_isEmbedding {X : Type u} {Y : Type v} [TopologicalSpace X]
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
namespace GraphMinor.GM11
open Set Topology GraphMinor.Surface
universe u
variable {S : Type u} [TopologicalSpace S]
theorem _root_.GraphMinor.Surface.IsClosedDisc.isClosed [T2Space S] {Δ : Set S}
    (h : IsClosedDisc Δ) : IsClosed Δ :=
  h.isCompact.isClosed
variable [T2Space S]
end GraphMinor.GM11
end
section
namespace GraphMinor.Surface
open Set Topology Metric OnePoint
universe u
variable {S : Type u} [TopologicalSpace S]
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
universe u v
theorem t2Space_quotient_of_isClosed {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (r : Setoid X) (hr : IsClosed {p : X × X | r p.1 p.2}) : T2Space (Quotient r) := by
  let q : X → Quotient r := Quotient.mk r
  have hqc : Continuous q := continuous_quotient_mk'
  have hsat : ∀ A : Set X, IsClosed A → IsClosed (q ⁻¹' (q '' A)) := by
    intro A hA
    have hK : IsCompact ({p : X × X | r p.1 p.2} ∩ (A ×ˢ univ)) :=
      (hr.inter (hA.prod isClosed_univ)).isCompact
    have : q ⁻¹' (q '' A) = Prod.snd '' ({p : X × X | r p.1 p.2} ∩ (A ×ˢ univ)) := by
      ext y
      constructor
      · rintro ⟨a, ha, he⟩
        exact ⟨(a, y), ⟨Quotient.exact he, ha, mem_univ _⟩, rfl⟩
      · rintro ⟨⟨a, y'⟩, ⟨h1, h2, -⟩, rfl⟩
        exact ⟨a, h2, Quotient.sound h1⟩
    rw [this]
    exact (hK.image continuous_snd).isClosed
  have hcl : IsClosedMap q := fun A hA => by
    have h := hsat A hA
    exact (isQuotientMap_quotient_mk').isClosed_preimage.mp h
  refine ⟨fun y y' hne => ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep y
  obtain ⟨x', rfl⟩ := Quotient.exists_rep y'
  have hF : IsClosed (q ⁻¹' {Quotient.mk r x}) := by
    have := hsat {x} isClosed_singleton
    rwa [image_singleton] at this
  have hF' : IsClosed (q ⁻¹' {Quotient.mk r x'}) := by
    have := hsat {x'} isClosed_singleton
    rwa [image_singleton] at this
  have hdisj : Disjoint (q ⁻¹' {Quotient.mk r x}) (q ⁻¹' {Quotient.mk r x'}) := by
    rw [Set.disjoint_left]
    intro a ha ha'
    exact hne (ha.symm.trans ha')
  obtain ⟨U, U', hU, hU', hsub, hsub', hd⟩ := normal_separation hF hF' hdisj
  have hV : IsOpen (q '' Uᶜ)ᶜ := (hcl _ hU.isClosed_compl).isOpen_compl
  have hV' : IsOpen (q '' U'ᶜ)ᶜ := (hcl _ hU'.isClosed_compl).isOpen_compl
  refine ⟨_, _, hV, hV', ?_, ?_, ?_⟩
  · rintro ⟨a, ha, he⟩
    exact ha (hsub he)
  · rintro ⟨a, ha, he⟩
    exact ha (hsub' he)
  · rw [Set.disjoint_left]
    intro y hy hy'
    obtain ⟨a, rfl⟩ := Quotient.exists_rep y
    have h1 : a ∈ U := by
      by_contra h
      exact hy ⟨a, h, rfl⟩
    have h2 : a ∈ U' := by
      by_contra h
      exact hy' ⟨a, h, rfl⟩
    exact Set.disjoint_left.mp hd h1 h2
theorem IsInteriorPoint.isManifoldPoint {X : Type u} [TopologicalSpace X] {x : X}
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
theorem isInteriorPoint_of_isOpenEmbedding {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] {e : X → Y} (he : IsOpenEmbedding e) {x : X} (h : IsInteriorPoint x) :
    IsInteriorPoint (e x) := by
  obtain ⟨U, hU, hx, ⟨f⟩⟩ := h
  exact ⟨e '' U, he.isOpenMap _ hU, ⟨x, hx, rfl⟩,
    ⟨(he.isEmbedding.homeomorphImage U).symm.trans f⟩⟩
theorem isManifoldPoint_of_isOpenEmbedding {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] {e : X → Y} (he : IsOpenEmbedding e) {x : X} (h : IsManifoldPoint x) :
    IsManifoldPoint (e x) := by
  obtain ⟨U, V, hU, hV, hx, ⟨f⟩⟩ := h
  exact ⟨e '' U, V, he.isOpenMap _ hU, hV, ⟨x, hx, rfl⟩,
    ⟨(he.isEmbedding.homeomorphImage U).symm.trans f⟩⟩
theorem isManifoldPoint_iff_of_isOpenEmbedding {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] {e : X → Y} (he : IsOpenEmbedding e) {x : X} :
    IsManifoldPoint (e x) ↔ IsManifoldPoint x := by
  refine ⟨fun h => ?_, isManifoldPoint_of_isOpenEmbedding he⟩
  obtain ⟨U, V, hU, hV, hx, ⟨f⟩⟩ := h
  let m : e ⁻¹' U → EuclideanHalfSpace 2 := fun y => (f ⟨e y.1, y.2⟩).1
  have hm : IsOpenEmbedding m :=
    (hV.isOpenEmbedding_subtypeVal.comp f.isOpenEmbedding).comp (he.restrictPreimage U)
  exact ⟨e ⁻¹' U, range m, hU.preimage he.continuous, hm.isOpen_range, hx,
    ⟨hm.isEmbedding.toHomeomorph⟩⟩
theorem IsInteriorPoint.exists_subset {Y : Type u} [TopologicalSpace Y] {y : Y}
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
theorem isInteriorPoint_iff_of_isOpenEmbedding {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] {e : X → Y} (he : IsOpenEmbedding e) {x : X} :
    IsInteriorPoint (e x) ↔ IsInteriorPoint x := by
  refine ⟨fun h => ?_, isInteriorPoint_of_isOpenEmbedding he⟩
  obtain ⟨U, hU, hx, hsub, ⟨f⟩⟩ := h.exists_subset he.isOpen_range ⟨x, rfl⟩
  have hr : e '' (e ⁻¹' U) = U := image_preimage_eq_of_subset hsub
  exact ⟨e ⁻¹' U, hU.preimage he.continuous, hx,
    ⟨(he.isEmbedding.homeomorphImage _).trans ((Homeomorph.setCongr hr).trans f)⟩⟩
theorem exists_inv_of_compactOn {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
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
theorem isInteriorPoint_of_injOn {Y : Type v} [TopologicalSpace Y] [T2Space Y] {K V : Set ℂ}
    (hK : IsCompact K) {Ψ : ℂ → Y} (hΨ : ContinuousOn Ψ K) (hi : InjOn Ψ K) (hVK : V ⊆ K)
    (hV : IsOpen V) (hopen : IsOpen (Ψ '' V)) {c : ℂ} (hc : c ∈ V) : IsInteriorPoint (Ψ c) := by
  obtain ⟨f', hf', hl⟩ := exists_inv_of_compactOn hK hΨ hi
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp hV c hc
  have hf'V : ContinuousOn f' (Ψ '' V) := hf'.mono (image_mono hVK)
  have himg : Ψ '' ball c ρ = Ψ '' V ∩ f' ⁻¹' ball c ρ := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨z, hsub hz, rfl⟩, ?_⟩
      show f' (Ψ z) ∈ ball c ρ
      rwa [hl (hVK (hsub hz))]
    · rintro ⟨⟨z, hz, rfl⟩, h⟩
      have h' : f' (Ψ z) ∈ ball c ρ := h
      rw [hl (hVK hz)] at h'
      exact ⟨z, h', rfl⟩
  have hUo : IsOpen (Ψ '' V ∩ f' ⁻¹' ball c ρ) := hf'V.isOpen_inter_preimage hopen isOpen_ball
  have hmc : ContinuousOn Ψ (ball c ρ) := hΨ.mono fun z hz => hVK (hsub hz)
  obtain ⟨E, -⟩ := exists_homeomorph_image (f := Ψ) (f' := f') (Δ := ball c ρ) hmc
    (hf'.mono (image_mono fun z hz => hVK (hsub hz))) (hl.mono fun z hz => hVK (hsub hz))
  obtain ⟨b⟩ := exists_homeomorph_ball c hρ
  have hUo' : IsOpen (Ψ '' ball c ρ) := himg ▸ hUo
  exact ⟨_, hUo', ⟨c, mem_ball_self hρ, rfl⟩, ⟨E.symm.trans b⟩⟩
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric
universe u
variable {S : Type u} [TopologicalSpace S]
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
structure IsTwoArcs {X : Type*} [TopologicalSpace X] (a b : unitInterval → X) : Prop where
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
def discInt (D : Set S) : Set S := D \ discBd D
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
theorem IsClosedDisc.nonempty_discInt {D : Set S} (hD : IsClosedDisc D) : (discInt D).Nonempty := by
  obtain ⟨h, g, c⟩ := hD.exists_isChart
  rw [c.discInt_eq]
  exact ⟨g 0, 0, by simp, rfl⟩
theorem discInt_subset (D : Set S) : discInt D ⊆ D := diff_subset
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric
universe u
variable {S : Type u} [TopologicalSpace S]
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
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric Filter
universe u
variable {S : Type u} [TopologicalSpace S]
theorem image_closedBall_of_homeomorph (G : ℂ ≃ₜ ℂ) {F : Set ℂ} (hF : Nonempty (Circle ≃ₜ F))
    (h : G '' sphere 0 1 = F) : G '' closedBall 0 1 = closedInner F := by
  obtain ⟨h1, h2⟩ := isClosedDisc_closedBall.1.image (f := G) (f' := G.symm)
    G.continuous.continuousOn G.symm.continuous.continuousOn fun z _ => G.symm_apply_apply z
  rw [isClosedDisc_closedBall.2, h] at h2
  exact eq_closedInner_of_discBd hF h1 h2
theorem BdMatch.trans {A B C : Set ℂ} {f f' k k' : ℂ → ℂ} (m : BdMatch A B f f')
    (m' : BdMatch B C k k') : BdMatch A C (fun z => k (f z)) (fun z => f' (k' z)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m
  obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := m'
  refine ⟨h1'.comp h1, h2.comp h2', ?_, ?_, h5'.comp h5 h1, h6.comp h6' h2'⟩
  · intro z hz
    show f' (k' (k (f z))) = z
    rw [h3' (h1 hz), h3 hz]
  · intro z hz
    show k (f (f' (k' z))) = z
    rw [h4 (h2' hz), h4' hz]
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric Filter
universe u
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
theorem isClosedDisc_rect {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    IsClosedDisc (Icc a b ×ℂ Icc c d) ∧ discBd (Icc a b ×ℂ Icc c d) = frontier (Icc a b ×ℂ Icc c d) := by
  have hconv : Convex ℝ (Icc a b ×ℂ Icc c d) :=
    ((convex_Icc a b).is_linear_preimage (f := Complex.reLm) Complex.reLm.isLinear).inter
      ((convex_Icc c d).is_linear_preimage (f := Complex.imLm) Complex.imLm.isLinear)
  refine isClosedDisc_of_convex hconv ?_ (isCompact_Icc.reProdIm isCompact_Icc).isBounded
    (isCompact_Icc.reProdIm isCompact_Icc).isClosed
  have hopen : IsOpen (Ioo a b ×ℂ Ioo c d) :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
  refine ⟨⟨(a + b) / 2, (c + d) / 2⟩, mem_interior.mpr ⟨Ioo a b ×ℂ Ioo c d, ?_, hopen, ?_⟩⟩
  · intro z hz
    obtain ⟨h1, h2⟩ := Complex.mem_reProdIm.mp hz
    exact Complex.mem_reProdIm.mpr ⟨Ioo_subset_Icc_self h1, Ioo_subset_Icc_self h2⟩
  · exact Complex.mem_reProdIm.mpr ⟨⟨by simp only; linarith, by simp only; linarith⟩,
      ⟨by simp only; linarith, by simp only; linarith⟩⟩
theorem top_subset_frontier_rect {a b c d : ℝ} {z : ℂ} (hz : z.re ∈ Icc a b) (hd : z.im = d)
    (hcd : c ≤ d) : z ∈ frontier (Icc a b ×ℂ Icc c d) := by
  have hcl : IsClosed (Icc a b ×ℂ Icc c d) := (isCompact_Icc.reProdIm isCompact_Icc).isClosed
  rw [hcl.frontier_eq]
  refine ⟨Complex.mem_reProdIm.mpr ⟨hz, by rw [hd]; exact ⟨hcd, le_rfl⟩⟩, fun hi => ?_⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hi
  have h1 : z + ((ρ / 2 : ℝ) : ℂ) * Complex.I ∈ ball z ρ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have h2 := (Complex.mem_reProdIm.mp (interior_subset (hball h1))).2.2
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
    Complex.I_re, mul_one, zero_mul, add_zero] at h2
  linarith
theorem bot_subset_frontier_rect {a b c d : ℝ} {z : ℂ} (hz : z.re ∈ Icc a b) (hc : z.im = c)
    (hcd : c ≤ d) : z ∈ frontier (Icc a b ×ℂ Icc c d) := by
  have hcl : IsClosed (Icc a b ×ℂ Icc c d) := (isCompact_Icc.reProdIm isCompact_Icc).isClosed
  rw [hcl.frontier_eq]
  refine ⟨Complex.mem_reProdIm.mpr ⟨hz, by rw [hc]; exact ⟨le_rfl, hcd⟩⟩, fun hi => ?_⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hi
  have h1 : z + ((-(ρ / 2) : ℝ) : ℂ) * Complex.I ∈ ball z ρ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    linarith
  have h2 := (Complex.mem_reProdIm.mp (interior_subset (hball h1))).2.1
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
    Complex.I_re, mul_one, zero_mul, add_zero] at h2
  linarith
theorem exists_plane_homeomorph {F₀ F : Set ℂ} (hF₀ : Nonempty (Circle ≃ₜ F₀))
    (hF : Nonempty (Circle ≃ₜ F)) {f f' : ℂ → ℂ} (m : BdMatch F₀ F f f') :
    ∃ Ψ : ℂ ≃ₜ ℂ, EqOn Ψ f F₀ ∧ Ψ '' closedInner F₀ = closedInner F := by
  obtain ⟨φ⟩ := id hF₀
  obtain ⟨o⟩ := oArc_sphere
  obtain ⟨h₁, k₁, m₁, -⟩ := exists_bdMatch (o.symm.trans φ)
  obtain ⟨G₁, hG₁⟩ := exists_homeomorph_of_bdMatch hF₀ m₁
  have hm₂ := m₁.trans m
  obtain ⟨G₂, hG₂⟩ := exists_homeomorph_of_bdMatch hF hm₂
  have hG₁im : G₁ '' sphere 0 1 = F₀ := by
    rw [image_congr hG₁]
    exact m₁.image_eq
  have hG₂im : G₂ '' sphere 0 1 = F := by
    rw [image_congr hG₂]
    exact hm₂.image_eq
  refine ⟨G₁.symm.trans G₂, fun z hz => ?_, ?_⟩
  · have h1 := m₁.2.1 hz
    have h2 : G₁ (k₁ z) = z := by
      rw [hG₁ h1]
      exact m₁.2.2.2.1 hz
    show G₂ (G₁.symm z) = f z
    rw [← h2, G₁.symm_apply_apply, hG₂ h1]
    have h3 : h₁ (k₁ z) = z := m₁.2.2.2.1 hz
    show f (h₁ (k₁ z)) = f (G₁ (k₁ z))
    rw [h3, h2]
  · rw [← image_closedBall_of_homeomorph G₁ hF₀ hG₁im, ← image_closedBall_of_homeomorph G₂ hF hG₂im,
      image_image]
    exact image_congr fun z _ => by simp
theorem bdMatch_of_leftInvOn {A : Set ℂ} {f f' : ℂ → ℂ} (hf : ContinuousOn f A)
    (hf' : ContinuousOn f' (f '' A)) (hl : LeftInvOn f' f A) : BdMatch A (f '' A) f f' := by
  refine ⟨mapsTo_image f A, ?_, hl, ?_, hf, hf'⟩
  · rintro _ ⟨z, hz, rfl⟩
    rwa [hl hz]
  · rintro _ ⟨z, hz, rfl⟩
    show f (f' (f z)) = f z
    rw [hl hz]
variable {S : Type u} [TopologicalSpace S]
noncomputable def cis' (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)
theorem continuous_cis' : Continuous cis' := by
  unfold cis'
  fun_prop
theorem norm_cis' (θ : ℝ) : ‖cis' θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
theorem cis'_mem_closedBall (θ : ℝ) : cis' θ ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_cis']
theorem cis'_mem_sphere (θ : ℝ) : cis' θ ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_cis']
theorem cis'_injOn : InjOn cis' (Ioo (-Real.pi) Real.pi) := by
  intro x hx y hy he
  have h1 := congrArg Complex.log he
  simp only [cis'] at h1
  have hmem : ∀ t : ℝ, t ∈ Ioo (-Real.pi) Real.pi → Complex.log (Complex.exp (t * Complex.I)) = t * Complex.I :=
    fun t ht => Complex.log_exp (by simpa using ht.1) (by simpa using ht.2.le)
  rw [hmem x hx, hmem y hy] at h1
  have h2 := congrArg Complex.im h1
  simpa using h2
def angleArc (g : ℂ → S) (α β : ℝ) : Set S := (fun θ => g (cis' θ)) '' Icc α β
theorem IsChart.isLine_angleArc [T2Space S] {D : Set S} {h : S → ℂ} {g : ℂ → S} (c : IsChart D h g)
    {α β : ℝ} (hα : -Real.pi < α) (hαβ : α < β) (hβ : β < Real.pi) :
    IsLineWithEnds (angleArc g α β) (g (cis' α)) (g (cis' β)) := by
  let a : unitInterval → S := fun t => g (cis' (α + t.1 * (β - α)))
  have hsub : ∀ t : unitInterval, α + t.1 * (β - α) ∈ Icc α β := fun t => by
    have h1 := t.2.1
    have h2 := t.2.2
    constructor <;> nlinarith
  have ha : IsArcMap a := by
    refine ⟨c.gc.comp_continuous (continuous_cis'.comp (by fun_prop)) fun t => cis'_mem_closedBall _,
      fun s t he => ?_⟩
    have h1 := c.injOn (cis'_mem_closedBall _) (cis'_mem_closedBall _) he
    have h2 := cis'_injOn ⟨hα.trans_le (hsub s).1, (hsub s).2.trans_lt hβ⟩
      ⟨hα.trans_le (hsub t).1, (hsub t).2.trans_lt hβ⟩ h1
    have h3 : s.1 * (β - α) = t.1 * (β - α) := by linarith
    exact Subtype.ext (mul_right_cancel₀ (sub_pos.mpr hαβ).ne' h3)
  have hr : range a = angleArc g α β := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, hsub t, rfl⟩
    · rintro ⟨θ, hθ, rfl⟩
      have hpos := sub_pos.mpr hαβ
      refine ⟨⟨(θ - α) / (β - α), div_nonneg (by linarith [hθ.1]) hpos.le,
        (div_le_one hpos).mpr (by linarith [hθ.2])⟩, ?_⟩
      show g (cis' (α + (θ - α) / (β - α) * (β - α))) = _
      rw [div_mul_cancel₀ _ hpos.ne']
      congr 2
      ring
  have := ha.isLineWithEnds
  rw [hr] at this
  have h0 : a 0 = g (cis' α) := by simp [a]
  have h1 : a 1 = g (cis' β) := by simp [a]
  rwa [h0, h1] at this
theorem IsChart.angleArc_subset {D : Set S} {h : S → ℂ} {g : ℂ → S} (c : IsChart D h g) (α β : ℝ) :
    angleArc g α β ⊆ discBd D := by
  rw [← c.g_sphere]
  rintro _ ⟨θ, -, rfl⟩
  exact ⟨_, cis'_mem_sphere θ, rfl⟩
theorem IsChart.exists_margin {D : Set S} {h : S → ℂ} {g : ℂ → S} (c : IsChart D h g) {W : Set S}
    (hW : IsOpen W) {α β : ℝ} (hα : -Real.pi < α) (hαβ : α ≤ β) (hβ : β < Real.pi)
    (hsub : angleArc g α β ⊆ W) :
    ∃ η > 0, -Real.pi < α - η ∧ β + η < Real.pi ∧ ∃ O : Set ℂ, IsOpen O ∧
      (∀ θ ∈ Icc (α - η) (β + η), cis' θ ∈ O) ∧ ∀ z ∈ O, ‖z‖ ≤ 1 → g z ∈ W := by
  obtain ⟨O, hO, hOe⟩ := continuousOn_iff'.mp c.gc W hW
  have hK : IsCompact (cis' '' Icc α β) := isCompact_Icc.image continuous_cis'
  have hKO : cis' '' Icc α β ⊆ O := by
    rintro _ ⟨θ, hθ, rfl⟩
    have h1 : cis' θ ∈ g ⁻¹' W ∩ closedBall 0 1 := ⟨hsub ⟨θ, hθ, rfl⟩, cis'_mem_closedBall θ⟩
    rw [hOe] at h1
    exact h1.1
  have hpre : IsOpen (cis' ⁻¹' O ∩ Ioo (-Real.pi) Real.pi) :=
    (hO.preimage continuous_cis').inter isOpen_Ioo
  have hsubI : Icc α β ⊆ cis' ⁻¹' O ∩ Ioo (-Real.pi) Real.pi := fun θ hθ =>
    ⟨hKO ⟨θ, hθ, rfl⟩, hα.trans_le hθ.1, hθ.2.trans_lt hβ⟩
  obtain ⟨δ, hδ, hth⟩ := isCompact_Icc.exists_thickening_subset_open hpre hsubI
  have hthick : ∀ θ ∈ Icc (α - δ / 2) (β + δ / 2), θ ∈ thickening δ (Icc α β) := by
    intro θ hθ
    rw [mem_thickening_iff]
    have hmem : max α (min θ β) ∈ Icc α β := ⟨le_max_left _ _, max_le hαβ (min_le_right _ _)⟩
    refine ⟨_, hmem, ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor
    · rcases le_total θ β with h1 | h1
      · rw [min_eq_left h1]
        have := le_max_right α θ
        have h2 := hθ.2
        rcases le_total α θ with h3 | h3
        · rw [max_eq_right h3]
          linarith
        · rw [max_eq_left h3]
          linarith [hθ.1]
      · rw [min_eq_right h1, max_eq_right hαβ]
        linarith [hθ.2]
    · rcases le_total θ β with h1 | h1
      · rw [min_eq_left h1]
        rcases le_total α θ with h3 | h3
        · rw [max_eq_right h3]
          linarith
        · rw [max_eq_left h3]
          linarith [hθ.1]
      · rw [min_eq_right h1, max_eq_right hαβ]
        linarith [hθ.2]
  refine ⟨δ / 2, by positivity, ?_, ?_, O, hO, ?_, ?_⟩
  · have h1 := (hth (hthick (α - δ / 2) ⟨le_rfl, by linarith⟩)).2.1
    exact h1
  · have h1 := (hth (hthick (β + δ / 2) ⟨by linarith, le_rfl⟩)).2.2
    exact h1
  · exact fun θ hθ => (hth (hthick θ hθ)).1
  · intro z hz hn
    have h1 : z ∈ O ∩ closedBall 0 1 := ⟨hz, mem_closedBall_zero_iff.mpr hn⟩
    rw [← hOe] at h1
    exact h1.1
theorem exists_cap_angle [T2Space S] {D : Set S} {h : S → ℂ} {g : ℂ → S} (cD : IsChart D h g)
    {R : ℝ} {U : Set S} {k : S → ℂ} {l : ℂ → S} (c : BallChart R U k l) {N : Set S} (hN : IsOpen N)
    {α β : ℝ} (hα : -Real.pi < α) (hαβ : α < β) (hβ : β < Real.pi)
    (hsub : angleArc g α β ⊆ U ∩ N) :
    ∃ T : Set S, IsClosedDisc T ∧ T ⊆ N ∧ T ∩ D = angleArc g α β ∧ angleArc g α β ⊆ discBd T := by
  classical
  obtain ⟨η, hη, hα₁, hβ₁, O, hO, hOθ, hOg⟩ := cD.exists_margin (c.isOpen.inter hN) hα hαβ.le hβ hsub
  have hcK : IsCompact (cis' '' Icc (α - η) (β + η)) := isCompact_Icc.image continuous_cis'
  obtain ⟨δ, hδ, hth⟩ := hcK.exists_thickening_subset_open hO (by
    rintro _ ⟨θ, hθ, rfl⟩
    exact hOθ θ hθ)
  set ε := δ / 2 with hε
  have hε0 : 0 < ε := by positivity
  set m := (α + β) / 2 with hm
  set w := (β - α) / 2 + η with hw
  have hw0 : 0 < w := by rw [hw]; linarith
  let R₀ : Set ℂ := Icc (-1) 1 ×ℂ Icc (-1) 0
  let κ : ℂ → ℂ := fun z => Complex.exp (((ε * z.im : ℝ) : ℂ) + ((m + w * z.re : ℝ) : ℂ) * Complex.I)
  have hκc : Continuous κ := by
    show Continuous fun z : ℂ => Complex.exp (((ε * z.im : ℝ) : ℂ) + ((m + w * z.re : ℝ) : ℂ) * Complex.I)
    have h1 : Continuous fun z : ℂ => ((ε * z.im : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_const.mul Complex.continuous_im)
    have h2 : Continuous fun z : ℂ => ((m + w * z.re : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul Complex.continuous_re))
    exact Complex.continuous_exp.comp (h1.add (h2.mul continuous_const))
  have hθR : ∀ z ∈ R₀, m + w * z.re ∈ Icc (α - η) (β + η) := fun z hz => by
    obtain ⟨⟨h1, h2⟩, -⟩ := Complex.mem_reProdIm.mp hz
    have hmw : m - w = α - η := by rw [hm, hw]; ring
    have hmw' : m + w = β + η := by rw [hm, hw]; ring
    constructor
    · nlinarith
    · nlinarith
  have hκform : ∀ z, κ z = ((Real.exp (ε * z.im) : ℝ) : ℂ) * cis' (m + w * z.re) := fun z => by
    show Complex.exp _ = _
    rw [Complex.exp_add, Complex.ofReal_exp, cis']
  have hnorm : ∀ z, ‖κ z‖ = Real.exp (ε * z.im) := fun z => by
    rw [hκform, norm_mul, norm_cis', mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  have hκball : ∀ z ∈ R₀, κ z ∈ closedBall (0 : ℂ) 1 := fun z hz => by
    obtain ⟨-, -, h2⟩ := Complex.mem_reProdIm.mp hz
    rw [mem_closedBall_zero_iff, hnorm]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hε0.le h2)
  have hκO : ∀ z ∈ R₀, κ z ∈ O := fun z hz => by
    obtain ⟨-, h1, h2⟩ := Complex.mem_reProdIm.mp hz
    refine hth (mem_thickening_iff.mpr ⟨_, ⟨_, hθR z hz, rfl⟩, ?_⟩)
    rw [dist_eq_norm, hκform]
    have h3 : ((Real.exp (ε * z.im) : ℝ) : ℂ) * cis' (m + w * z.re) - cis' (m + w * z.re) =
        ((Real.exp (ε * z.im) - 1 : ℝ) : ℂ) * cis' (m + w * z.re) := by
      push_cast
      ring
    rw [h3, norm_mul, norm_cis', mul_one, Complex.norm_real, Real.norm_eq_abs]
    have h4 : Real.exp (ε * z.im) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hε0.le h2)
    have h5 := Real.add_one_le_exp (ε * z.im)
    rw [abs_of_nonpos (by linarith)]
    nlinarith
  have hgκ : ∀ z ∈ R₀, g (κ z) ∈ U ∩ N := fun z hz => hOg _ (hκO z hz)
    (mem_closedBall_zero_iff.mp (hκball z hz))
  have hlogκ : ∀ z ∈ R₀, Complex.log (κ z) = ((ε * z.im : ℝ) : ℂ) + ((m + w * z.re : ℝ) : ℂ) * Complex.I :=
    fun z hz => by
      have h1 := hθR z hz
      refine Complex.log_exp ?_ ?_
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
          Complex.I_re, mul_one, mul_zero, zero_add, add_zero]
        linarith [h1.1]
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
          Complex.I_re, mul_one, mul_zero, zero_add, add_zero]
        linarith [h1.2]
  have hslit : ∀ z ∈ R₀, κ z ∈ Complex.slitPlane := fun z hz => by
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨fun he => ?_, Complex.exp_ne_zero _⟩
    have h1 : (Complex.log (κ z)).im = Complex.arg (κ z) := Complex.log_im _
    rw [hlogκ z hz, he] at h1
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.I_re, mul_one, mul_zero, zero_add, add_zero] at h1
    linarith [(hθR z hz).2]
  let lam : ℂ → ℂ := fun u => ⟨((Complex.log u).im - m) / w, (Complex.log u).re / ε⟩
  have hlamκ : ∀ z ∈ R₀, lam (κ z) = z := fun z hz => by
    apply Complex.ext
    · show ((Complex.log (κ z)).im - m) / w = z.re
      rw [hlogκ z hz]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        Complex.I_re, mul_one, mul_zero, zero_add, add_zero]
      field_simp
      ring
    · show (Complex.log (κ z)).re / ε = z.im
      rw [hlogκ z hz]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
        Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      field_simp
  have hlamc : ContinuousOn lam Complex.slitPlane := by
    have hlog : ContinuousOn Complex.log Complex.slitPlane :=
      fun u hu => (continuousAt_clog hu).continuousWithinAt
    have h1 : ContinuousOn (fun u => ((Complex.log u).im - m) / w) Complex.slitPlane :=
      ((Complex.continuous_im.comp_continuousOn hlog).sub continuousOn_const).div_const _
    have h2 : ContinuousOn (fun u => (Complex.log u).re / ε) Complex.slitPlane :=
      (Complex.continuous_re.comp_continuousOn hlog).div_const _
    have h3 : Continuous fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) := Complex.equivRealProdCLM.symm.continuous
    exact h3.comp_continuousOn (h1.prodMk h2)
  let ν : ℂ → ℂ := fun z => k (g (κ z))
  let ν' : ℂ → ℂ := fun u => lam (h (l u))
  have hgκc : ContinuousOn (fun z => g (κ z)) R₀ := cD.gc.comp hκc.continuousOn hκball
  have hνc : ContinuousOn ν R₀ := c.hc.comp hgκc fun z hz => (hgκ z hz).1
  have hνb : ∀ z ∈ R₀, ν z ∈ ball (0 : ℂ) R := fun z hz => c.hm (hgκ z hz).1
  have hlν : ∀ z ∈ R₀, l (ν z) = g (κ z) := fun z hz => c.gh (hgκ z hz).1
  have hνl : LeftInvOn ν' ν R₀ := fun z hz => by
    show lam (h (l (ν z))) = z
    rw [hlν z hz, cD.hg (hκball z hz), hlamκ z hz]
  have hνc' : ContinuousOn ν' (ν '' R₀) := by
    have h1 : ContinuousOn l (ν '' R₀) := c.gc.mono (image_subset_iff.mpr hνb)
    have h2 : MapsTo l (ν '' R₀) D := by
      rintro _ ⟨z, hz, rfl⟩
      rw [hlν z hz]
      exact cD.gm (hκball z hz)
    have h3 : ContinuousOn (fun u => h (l u)) (ν '' R₀) := cD.hc.comp h1 h2
    refine hlamc.comp h3 ?_
    rintro _ ⟨z, hz, rfl⟩
    show h (l (ν z)) ∈ _
    rw [hlν z hz, cD.hg (hκball z hz)]
    exact hslit z hz
  obtain ⟨hR₀, hR₀b⟩ := isClosedDisc_rect (a := -1) (b := 1) (c := -1) (d := 0) (by norm_num)
    (by norm_num)
  obtain ⟨hE, hEb⟩ := hR₀.image hνc hνc' hνl
  rw [hR₀b] at hEb
  have hF₀ : Nonempty (Circle ≃ₜ frontier R₀) := by
    have := hR₀.isOArc_discBd
    rwa [hR₀b] at this
  have hF : Nonempty (Circle ≃ₜ ν '' frontier R₀) := by
    have := hE.isOArc_discBd
    rwa [hEb] at this
  have hfrR : frontier R₀ ⊆ R₀ :=
    (isCompact_Icc.reProdIm isCompact_Icc).isClosed.frontier_subset
  have hmatch : BdMatch (frontier R₀) (ν '' frontier R₀) ν ν' :=
    bdMatch_of_leftInvOn (hνc.mono hfrR) (hνc'.mono (image_mono hfrR)) (hνl.mono hfrR)
  obtain ⟨Ψ, hΨ, hΨi⟩ := exists_plane_homeomorph hF₀ hF hmatch
  rw [← eq_closedInner_of_discBd hF₀ hR₀ hR₀b, ← eq_closedInner_of_discBd hF hE hEb] at hΨi
  let Vo : Set ℂ := (Complex.slitPlane ∩ Complex.arg ⁻¹' Ioo (α - η) (β + η)) ∩
    {u | Real.exp (-ε) < ‖u‖}
  have hargc : ContinuousOn Complex.arg Complex.slitPlane :=
    fun u hu => (Complex.continuousAt_arg hu).continuousWithinAt
  have hVo : IsOpen Vo := (hargc.isOpen_inter_preimage Complex.isOpen_slitPlane isOpen_Ioo).inter
    (isOpen_lt continuous_const continuous_norm)
  let D₁ : Set S := g '' (closedBall 0 1 \ Vo)
  have hD₁ : IsCompact D₁ := ((isCompact_closedBall 0 1).diff hVo).image_of_continuousOn
    (cD.gc.mono diff_subset)
  have hcisV : ∀ θ ∈ Icc α β, cis' θ ∈ Vo := fun θ hθ => by
    have harg : Complex.arg (cis' θ) = θ := by
      rw [cis', ← Complex.log_im, Complex.log_exp]
      · simp
      · simpa using hα.trans_le hθ.1
      · simpa using (hθ.2.trans_lt hβ).le
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Complex.mem_slitPlane_iff_arg]
      refine ⟨fun he => ?_, Complex.exp_ne_zero _⟩
      rw [harg] at he
      linarith [hθ.2]
    · show Complex.arg (cis' θ) ∈ Ioo (α - η) (β + η)
      rw [harg]
      exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    · show _ < ‖cis' θ‖
      rw [norm_cis']
      exact Real.exp_lt_one_iff.mpr (by linarith)
  have harcD₁ : ∀ θ ∈ Icc α β, g (cis' θ) ∉ D₁ := by
    rintro θ hθ ⟨u, hu, he⟩
    have h1 := cD.injOn hu.1 (cis'_mem_closedBall θ) he
    exact hu.2 (h1 ▸ hcisV θ hθ)
  let a := (α - m) / w
  let b := (β - m) / w
  have hab : a < b := div_lt_div_of_pos_right (by linarith) hw0
  have hma : m + w * a = α := by
    simp only [a]
    field_simp
    ring
  have hmb : m + w * b = β := by
    simp only [b]
    field_simp
    ring
  have hθseg : ∀ x ∈ Icc a b, m + w * x ∈ Icc α β := fun x hx => by
    constructor
    · rw [← hma]
      have := mul_le_mul_of_nonneg_left hx.1 hw0.le
      linarith
    · rw [← hmb]
      have := mul_le_mul_of_nonneg_left hx.2 hw0.le
      linarith
  have hsegR : ∀ x ∈ Icc a b, (x : ℂ) ∈ frontier R₀ := fun x hx => by
    have h1 : -1 ≤ a := by
      simp only [a]
      rw [le_div_iff₀ hw0, hm, hw]
      linarith
    have h2 : b ≤ 1 := by
      simp only [b]
      rw [div_le_iff₀ hw0, hm, hw]
      linarith
    exact top_subset_frontier_rect (by simpa using ⟨h1.trans hx.1, hx.2.trans h2⟩) (by simp)
      (by norm_num)
  have hνseg : ∀ x ∈ Icc a b, l (Ψ x) = g (cis' (m + w * x)) := fun x hx => by
    have h1 := hfrR (hsegR x hx)
    rw [hΨ (hsegR x hx), hlν _ h1, hκform]
    simp
  let O' : Set ℂ := Ψ ⁻¹' (ball 0 R ∩ l ⁻¹' (N \ D₁))
  have hO' : IsOpen O' :=
    (c.gc.isOpen_inter_preimage isOpen_ball (hN.sdiff hD₁.isClosed)).preimage Ψ.continuous
  let Sg : Set ℂ := (fun x : ℝ => (x : ℂ)) '' Icc a b
  have hSg : IsCompact Sg := isCompact_Icc.image Complex.continuous_ofReal
  have hSgO : Sg ⊆ O' := by
    rintro _ ⟨x, hx, rfl⟩
    have h1 := hfrR (hsegR x hx)
    refine ⟨?_, ?_⟩
    · show Ψ x ∈ _
      rw [hΨ (hsegR x hx)]
      exact hνb _ h1
    · show l (Ψ x) ∈ N \ D₁
      rw [hνseg x hx]
      exact ⟨(hsub ⟨_, hθseg x hx, rfl⟩).2, harcD₁ _ (hθseg x hx)⟩
  obtain ⟨ρ₀, hρ₀, hρth⟩ := hSg.exists_thickening_subset_open hO' hSgO
  set ρ := ρ₀ / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  let T' : Set ℂ := Icc a b ×ℂ Icc 0 ρ
  have hT'O : T' ⊆ O' := fun z hz => by
    obtain ⟨h1, h2⟩ := Complex.mem_reProdIm.mp hz
    refine hρth (mem_thickening_iff.mpr ⟨_, ⟨z.re, h1, rfl⟩, ?_⟩)
    rw [dist_eq_norm]
    have h3 : z - (z.re : ℂ) = (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [h3, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h2.1]
    linarith [h2.2]
  obtain ⟨hT'd, hT'b⟩ := isClosedDisc_rect hab hρ0
  let f : ℂ → S := fun z => l (Ψ z)
  let f' : S → ℂ := fun x => Ψ.symm (k x)
  have hfc : ContinuousOn f T' :=
    c.gc.comp Ψ.continuous.continuousOn fun z hz => (hT'O hz).1
  have hfU : ∀ z ∈ T', f z ∈ U := fun z hz => c.gm (hT'O hz).1
  have hfl : LeftInvOn f' f T' := fun z hz => by
    show Ψ.symm (k (l (Ψ z))) = z
    rw [c.hg (hT'O hz).1, Ψ.symm_apply_apply]
  have hfc' : ContinuousOn f' (f '' T') := by
    refine Ψ.symm.continuous.comp_continuousOn (c.hc.mono ?_)
    rintro _ ⟨z, hz, rfl⟩
    exact hfU z hz
  obtain ⟨hTd, hTb⟩ := hT'd.image hfc hfc' hfl
  rw [hT'b] at hTb
  have harcT : ∀ x ∈ Icc a b, g (cis' (m + w * x)) ∈ f '' frontier T' := fun x hx =>
    ⟨x, bot_subset_frontier_rect (by simpa using hx) (by simp) hρ0.le, hνseg x hx⟩
  have hparam : ∀ θ ∈ Icc α β, ∃ x ∈ Icc a b, m + w * x = θ := fun θ hθ => by
    refine ⟨(θ - m) / w, ⟨?_, ?_⟩, ?_⟩
    · exact div_le_div_of_nonneg_right (by linarith [hθ.1]) hw0.le
    · exact div_le_div_of_nonneg_right (by linarith [hθ.2]) hw0.le
    · field_simp
      ring
  have hfrT : frontier T' ⊆ T' := (isCompact_Icc.reProdIm isCompact_Icc).isClosed.frontier_subset
  refine ⟨f '' T', hTd, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hT'O hz).2.1
  · apply Subset.antisymm
    · rintro x ⟨⟨z, hz, rfl⟩, hxD⟩
      have hzO := hT'O hz
      have hxD₁ : f z ∉ D₁ := hzO.2.2
      have hu : h (f z) ∈ closedBall (0 : ℂ) 1 := cD.hm hxD
      have huV : h (f z) ∈ Vo := by
        by_contra hcon
        exact hxD₁ ⟨_, ⟨hu, hcon⟩, cD.gh hxD⟩
      set u := h (f z) with hudef
      have hu0 : u ≠ 0 := Complex.slitPlane_ne_zero huV.1.1
      have huO : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
      have hlogre : (Complex.log u).re = Real.log ‖u‖ := Complex.log_re u
      have hlogim : (Complex.log u).im = Complex.arg u := Complex.log_im u
      have hz₁ : lam u ∈ R₀ := by
        refine Complex.mem_reProdIm.mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · show -1 ≤ ((Complex.log u).im - m) / w
          rw [le_div_iff₀ hw0, hlogim]
          have := huV.1.2.1
          rw [hm, hw]
          linarith
        · show ((Complex.log u).im - m) / w ≤ 1
          rw [div_le_iff₀ hw0, hlogim]
          have := huV.1.2.2
          rw [hm, hw]
          linarith
        · show -1 ≤ (Complex.log u).re / ε
          rw [le_div_iff₀ hε0, hlogre]
          have h1 := huV.2
          have h2 : -ε ≤ Real.log ‖u‖ :=
            (Real.le_log_iff_exp_le (norm_pos_iff.mpr hu0)).mpr h1.le
          linarith
        · show (Complex.log u).re / ε ≤ 0
          rw [hlogre]
          exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (norm_nonneg _) huO) hε0.le
      have hκu : κ (lam u) = u := by
        show Complex.exp (((ε * ((Complex.log u).re / ε) : ℝ) : ℂ) +
          ((m + w * (((Complex.log u).im - m) / w) : ℝ) : ℂ) * Complex.I) = u
        have h1 : ε * ((Complex.log u).re / ε) = (Complex.log u).re := by
          field_simp
        have h2 : m + w * (((Complex.log u).im - m) / w) = (Complex.log u).im := by
          field_simp
          ring
        rw [h1, h2, Complex.re_add_im, Complex.exp_log hu0]
      have hΨz : Ψ z = ν (lam u) := by
        show Ψ z = k (g (κ (lam u)))
        rw [hκu, hudef, cD.gh hxD]
        show Ψ z = k (l (Ψ z))
        rw [c.hg hzO.1]
      have hz' : Ψ z ∈ Ψ '' R₀ := by
        rw [hΨi, hΨz]
        exact ⟨_, hz₁, rfl⟩
      obtain ⟨z', hz'R, he⟩ := hz'
      have hzz := Ψ.injective he
      subst hzz
      have him : z'.im = 0 := le_antisymm (Complex.mem_reProdIm.mp hz'R).2.2
        (Complex.mem_reProdIm.mp hz).2.1
      have hre := (Complex.mem_reProdIm.mp hz).1
      have hz'e : z' = (z'.re : ℂ) := by
        apply Complex.ext <;> simp [him]
      refine ⟨m + w * z'.re, hθseg _ hre, ?_⟩
      show g (cis' (m + w * z'.re)) = f z'
      rw [← hνseg _ hre, ← hz'e]
    · rintro _ ⟨θ, hθ, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hparam θ hθ
      obtain ⟨y, hy, he⟩ := harcT x hx
      exact ⟨⟨y, hfrT hy, he⟩, discBd_subset D (cD.angleArc_subset α β ⟨_, hθ, rfl⟩)⟩
  · rw [hTb]
    rintro _ ⟨θ, hθ, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hparam θ hθ
    exact harcT x hx
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric Filter
universe u
theorem exists_bdMatch_of_family {ι : Type*} [Finite ι] {a a' : ι → unitInterval → ℂ}
    (ha : ∀ i, IsArcMap (a i)) (ha' : ∀ i, IsArcMap (a' i))
    (h1 : ∀ i j s t, a i s = a j t → a' i s = a' j t)
    (h2 : ∀ i j s t, a' i s = a' j t → a i s = a j t) :
    ∃ h k : ℂ → ℂ, BdMatch (⋃ i, range (a i)) (⋃ i, range (a' i)) h k ∧
      ∀ i s, h (a i s) = a' i s := by
  classical
  have key : ∀ {a a' : ι → unitInterval → ℂ}, (∀ i, IsArcMap (a i)) → (∀ i, IsArcMap (a' i)) →
      (∀ i j s t, a i s = a j t → a' i s = a' j t) →
      ∃ h : ℂ → ℂ, ContinuousOn h (⋃ i, range (a i)) ∧ ∀ i s, h (a i s) = a' i s := by
    intro a a' ha ha' h1
    let h : ℂ → ℂ := fun z => if hz : ∃ p : ι × unitInterval, a p.1 p.2 = z then a' hz.choose.1 hz.choose.2 else 0
    have hv : ∀ i s, h (a i s) = a' i s := fun i s => by
      have hz : ∃ p : ι × unitInterval, a p.1 p.2 = a i s := ⟨(i, s), rfl⟩
      simp only [h, dif_pos hz]
      exact h1 _ _ _ _ hz.choose_spec
    refine ⟨h, ?_, hv⟩
    refine (locallyFinite_of_finite _).continuousOn_iUnion
      (fun i => (isCompact_range (ha i).1).isClosed) fun i => ?_
    obtain ⟨f, hl, hf⟩ := (ha i).exists_inv
    refine ((ha' i).1.comp_continuousOn hf).congr ?_
    rintro _ ⟨s, rfl⟩
    show h (a i s) = a' i (f (a i s))
    rw [hl, hv]
  obtain ⟨h, hc, hv⟩ := key ha ha' h1
  obtain ⟨k, kc, kv⟩ := key ha' ha h2
  refine ⟨h, k, ⟨?_, ?_, ?_, ?_, hc, kc⟩, hv⟩
  · rintro _ hz
    obtain ⟨i, s, rfl⟩ := mem_iUnion.mp hz
    rw [hv]
    exact mem_iUnion.mpr ⟨i, s, rfl⟩
  · rintro _ hz
    obtain ⟨i, s, rfl⟩ := mem_iUnion.mp hz
    rw [kv]
    exact mem_iUnion.mpr ⟨i, s, rfl⟩
  · rintro _ hz
    obtain ⟨i, s, rfl⟩ := mem_iUnion.mp hz
    rw [hv, kv]
  · rintro _ hz
    obtain ⟨i, s, rfl⟩ := mem_iUnion.mp hz
    show h (k (a' i s)) = _
    rw [kv, hv]
theorem paste_cut {F F' : Set ℂ} {a b e a' b' e' : unitInterval → ℂ} (c : IsCut F a b e) (c' : IsCut F' a' b' e')
    (J : IsJordanParts F) (J' : IsJordanParts F') {Θ₁ Θ₁' Θ₂ Θ₂' : ℂ → ℂ}
    (m₁ : BdMatch (closedInner (side a e)) (closedInner (side a' e')) Θ₁ Θ₁')
    (m₂ : BdMatch (closedInner (side b e)) (closedInner (side b' e')) Θ₂ Θ₂')
    (h₁ : EqOn Θ₁ Θ₂ (range e)) (he : Θ₁ '' range e = range e') :
    ∃ Θ Θ' : ℂ → ℂ, BdMatch (closedInner F) (closedInner F') Θ Θ' ∧
      EqOn Θ Θ₁ (closedInner (side a e)) ∧ EqOn Θ Θ₂ (closedInner (side b e)) := by
  classical
  obtain ⟨hu, -, -, hm, -, -⟩ := c.closedInner_facts J
  obtain ⟨hu', -, -, hm', -, -⟩ := c'.closedInner_facts J'
  obtain ⟨φ₁⟩ := c.oArc_side
  obtain ⟨φ₂⟩ := c.symm.oArc_side
  obtain ⟨φ₁'⟩ := c'.oArc_side
  obtain ⟨φ₂'⟩ := c'.symm.oArc_side
  have hcl : ∀ {G : Set ℂ}, Nonempty (Circle ≃ₜ G) → IsClosed (closedInner G) := fun hG => by
    obtain ⟨φ⟩ := hG
    exact (isJordanParts φ).isCompact_closure_inner.isClosed
  have hA := hcl ⟨φ₁⟩
  have hB := hcl ⟨φ₂⟩
  have hA' := hcl ⟨φ₁'⟩
  have hB' := hcl ⟨φ₂'⟩
  set A := closedInner (side a e)
  set B := closedInner (side b e)
  set A' := closedInner (side a' e')
  set B' := closedInner (side b' e')
  have heA : range e ⊆ A := fun z hz => subset_union_right (Or.inr hz : z ∈ side a e)
  have heB : range e ⊆ B := fun z hz => subset_union_right (Or.inr hz : z ∈ side b e)
  have heA' : range e' ⊆ A' := fun z hz => subset_union_right (Or.inr hz : z ∈ side a' e')
  have h₂e : Θ₂ '' range e = range e' := by
    rw [← he]
    exact (image_congr h₁).symm
  have hinv : EqOn Θ₁' Θ₂' (range e') := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := he.symm ▸ hz
    rw [m₁.leftInvOn (heA hw), h₁ hw, m₂.leftInvOn (heB hw)]
  let Θ : ℂ → ℂ := fun z => if z ∈ A then Θ₁ z else Θ₂ z
  let Θ' : ℂ → ℂ := fun z => if z ∈ A' then Θ₁' z else Θ₂' z
  have hΘA : EqOn Θ Θ₁ A := fun z hz => if_pos hz
  have hΘB : EqOn Θ Θ₂ B := fun z hz => by
    by_cases h : z ∈ A
    · have : Θ z = Θ₁ z := if_pos h
      rw [this]
      exact h₁ (hm ⟨h, hz⟩)
    · exact if_neg h
  have hΘA' : EqOn Θ' Θ₁' A' := fun z hz => if_pos hz
  have hΘB' : EqOn Θ' Θ₂' B' := fun z hz => by
    by_cases h : z ∈ A'
    · have : Θ' z = Θ₁' z := if_pos h
      rw [this]
      exact hinv (hm' ⟨h, hz⟩)
    · exact if_neg h
  have hc : ContinuousOn Θ (closedInner F) := by
    rw [← hu]
    exact ContinuousOn.union_of_isClosed ((m₁.2.2.2.2.1).congr hΘA) ((m₂.2.2.2.2.1).congr hΘB) hA hB
  have hc' : ContinuousOn Θ' (closedInner F') := by
    rw [← hu']
    exact ContinuousOn.union_of_isClosed ((m₁.2.2.2.2.2).congr hΘA') ((m₂.2.2.2.2.2).congr hΘB') hA' hB'
  refine ⟨Θ, Θ', ⟨?_, ?_, ?_, ?_, hc, hc'⟩, hΘA, hΘB⟩
  · rw [← hu, ← hu']
    rintro z (hz | hz)
    · rw [hΘA hz]
      exact .inl (m₁.1 hz)
    · rw [hΘB hz]
      exact .inr (m₂.1 hz)
  · rw [← hu, ← hu']
    rintro z (hz | hz)
    · rw [hΘA' hz]
      exact .inl (m₁.2.1 hz)
    · rw [hΘB' hz]
      exact .inr (m₂.2.1 hz)
  · rw [← hu]
    rintro z (hz | hz)
    · rw [hΘA hz, hΘA' (m₁.1 hz)]
      exact m₁.2.2.1 hz
    · rw [hΘB hz, hΘB' (m₂.1 hz)]
      exact m₂.2.2.1 hz
  · rw [← hu']
    rintro z (hz | hz)
    · show Θ (Θ' z) = z
      rw [hΘA' hz, hΘA (m₁.2.1 hz)]
      exact m₁.2.2.2.1 hz
    · show Θ (Θ' z) = z
      rw [hΘB' hz, hΘB (m₂.2.1 hz)]
      exact m₂.2.2.2.1 hz
structure IsQuad (u p m x : unitInterval → ℂ) : Prop where
  arc_u : IsArcMap u
  arc_p : IsArcMap p
  arc_m : IsArcMap m
  arc_x : IsArcMap x
  up0 : u 0 = p 0
  um0 : u 1 = m 0
  px0 : p 1 = x 0
  mx1 : m 1 = x 1
  up : ∀ s t, u s = p t → s = 0 ∧ t = 0
  um : ∀ s t, u s = m t → s = 1 ∧ t = 0
  pm : ∀ s t, p s ≠ m t
  px : ∀ s t, p s = x t → s = 1 ∧ t = 0
  mx : ∀ s t, m s = x t → s = 1 ∧ t = 1
  ux : ∀ s t, u s ≠ x t
def quadSet (u p m x : unitInterval → ℂ) : Set ℂ := range u ∪ range p ∪ range m ∪ range x
theorem exists_bdMatch_of_quads {u p m x u' p' m' x' : unitInterval → ℂ} (Q : IsQuad u p m x)
    (Q' : IsQuad u' p' m' x') :
    ∃ h k : ℂ → ℂ, BdMatch (quadSet u p m x) (quadSet u' p' m' x') h k ∧ (∀ s, h (u s) = u' s) ∧
      (∀ s, h (p s) = p' s) ∧ (∀ s, h (m s) = m' s) ∧ ∀ s, h (x s) = x' s := by
  have key : ∀ {u p m x u' p' m' x' : unitInterval → ℂ}, IsQuad u p m x → IsQuad u' p' m' x' →
      ∀ i j s t, ![u, p, m, x] i s = ![u, p, m, x] j t →
        ![u', p', m', x'] i s = ![u', p', m', x'] j t := by
    intro u p m x u' p' m' x' Q Q' i j s t he
    fin_cases i <;> fin_cases j <;> simp at he ⊢
    · rw [Q.arc_u.2 he]
    · obtain ⟨rfl, rfl⟩ := Q.up s t he
      exact Q'.up0
    · obtain ⟨rfl, rfl⟩ := Q.um s t he
      exact Q'.um0
    · exact absurd he (Q.ux s t)
    · obtain ⟨rfl, rfl⟩ := Q.up t s he.symm
      exact Q'.up0.symm
    · rw [Q.arc_p.2 he]
    · exact absurd he (Q.pm s t)
    · obtain ⟨rfl, rfl⟩ := Q.px s t he
      exact Q'.px0
    · obtain ⟨rfl, rfl⟩ := Q.um t s he.symm
      exact Q'.um0.symm
    · exact absurd he.symm (Q.pm t s)
    · rw [Q.arc_m.2 he]
    · obtain ⟨rfl, rfl⟩ := Q.mx s t he
      exact Q'.mx1
    · exact absurd he.symm (Q.ux t s)
    · obtain ⟨rfl, rfl⟩ := Q.px t s he.symm
      exact Q'.px0.symm
    · obtain ⟨rfl, rfl⟩ := Q.mx t s he.symm
      exact Q'.mx1.symm
    · rw [Q.arc_x.2 he]
  have harc : ∀ {u p m x : unitInterval → ℂ}, IsQuad u p m x → ∀ i, IsArcMap (![u, p, m, x] i) := by
    intro u p m x Q i
    fin_cases i
    · exact Q.arc_u
    · exact Q.arc_p
    · exact Q.arc_m
    · exact Q.arc_x
  have hset : ∀ {u p m x : unitInterval → ℂ}, (⋃ i, range (![u, p, m, x] i)) = quadSet u p m x := by
    intro u p m x
    ext z
    simp only [mem_iUnion, quadSet, mem_union]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact .inl (.inl (.inl hi))
      · exact .inl (.inl (.inr hi))
      · exact .inl (.inr hi)
      · exact .inr hi
    · rintro (((h | h) | h) | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
  obtain ⟨h, k, hm, hv⟩ := exists_bdMatch_of_family (harc Q) (harc Q') (key Q Q') (key Q' Q)
  rw [hset, hset] at hm
  exact ⟨h, k, hm, hv 0, hv 1, hv 2, hv 3⟩
theorem exists_first_hit {F : Set ℂ} (J : IsJordanParts F) (hFc : IsCompact F)
    (hsub : closedBall (0 : ℂ) 1 ⊆ inner F) {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ t : ℝ, 1 < t ∧ (t : ℂ) * u ∈ F ∧ ∀ s ∈ Ico 1 t, (s : ℂ) * u ∈ inner F := by
  let r : ℝ → ℂ := fun t => (t : ℂ) * u
  have hr : Continuous r := Complex.continuous_ofReal.mul continuous_const
  have hnorm : ∀ t : ℝ, 0 ≤ t → ‖r t‖ = t := fun t ht => by
    simp only [r, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  have h1 : r 1 ∈ inner F := hsub (by simp [r, hu])
  have h1F : r 1 ∉ F := J.inner_subset_compl h1
  let A : Set ℝ := Ici 1 ∩ r ⁻¹' F
  have hAc : IsClosed A := isClosed_Ici.inter (hFc.isClosed.preimage hr)
  have hAne : A.Nonempty := by
    by_contra hcon
    have hdis : Disjoint (r '' Ici 1) F := Set.disjoint_left.mpr fun z hz hzF => by
      obtain ⟨t, ht, rfl⟩ := hz
      exact hcon ⟨t, ht, hzF⟩
    have hin := J.subset_inner (isPreconnected_Ici.image r hr.continuousOn) hdis
      ⟨r 1, ⟨1, self_mem_Ici, rfl⟩, h1⟩
    obtain ⟨M, hM⟩ := J.isCompact_closure_inner.isBounded.subset_closedBall (0 : ℂ)
    have h2 := hM (Or.inl (hin ⟨max 1 M + 1, by
      have := le_max_left 1 M
      show (1 : ℝ) ≤ _
      linarith, rfl⟩) : r (max 1 M + 1) ∈ inner F ∪ F)
    rw [mem_closedBall_zero_iff, hnorm _ (by have := le_max_left 1 M; linarith)] at h2
    have := le_max_right 1 M
    linarith
  have hbdd : BddBelow A := ⟨1, fun x hx => hx.1⟩
  have hmem := hAc.csInf_mem hAne hbdd
  set t := sInf A with ht
  have h1t : 1 < t := lt_of_le_of_ne hmem.1 fun he => h1F (he ▸ hmem.2)
  refine ⟨t, h1t, hmem.2, fun s hs => ?_⟩
  have hdis : Disjoint (r '' Ico 1 t) F := Set.disjoint_left.mpr fun z hz hzF => by
    obtain ⟨x, hx, rfl⟩ := hz
    have := csInf_le hbdd (⟨hx.1, hzF⟩ : x ∈ A)
    linarith [hx.2]
  exact J.subset_inner (isPreconnected_Ico.image r hr.continuousOn) hdis
    ⟨r 1, ⟨1, ⟨le_rfl, h1t⟩, rfl⟩, h1⟩ ⟨s, hs, rfl⟩
noncomputable def upArc (s : unitInterval) : ℂ := cis' (Real.pi * s.1)
noncomputable def loArc (s : unitInterval) : ℂ := cis' (-(Real.pi * s.1))
noncomputable def rayP (t : ℝ) (s : unitInterval) : ℂ := ((1 + s.1 * (t - 1) : ℝ) : ℂ)
noncomputable def rayM (t : ℝ) (s : unitInterval) : ℂ := -((1 + s.1 * (t - 1) : ℝ) : ℂ)
theorem cis'_re (θ : ℝ) : (cis' θ).re = Real.cos θ := Complex.exp_ofReal_mul_I_re θ
theorem cis'_im (θ : ℝ) : (cis' θ).im = Real.sin θ := Complex.exp_ofReal_mul_I_im θ
theorem upArc_inj : Function.Injective upArc := fun s t he => by
  have h1 := congrArg Complex.re he
  simp only [upArc, cis'_re] at h1
  have hpi := Real.pi_pos
  have hs : Real.pi * s.1 ∈ Icc 0 Real.pi :=
    ⟨mul_nonneg hpi.le s.2.1, by nlinarith [s.2.2]⟩
  have ht : Real.pi * t.1 ∈ Icc 0 Real.pi :=
    ⟨mul_nonneg hpi.le t.2.1, by nlinarith [t.2.2]⟩
  have h2 := Real.injOn_cos hs ht h1
  exact Subtype.ext (mul_left_cancel₀ hpi.ne' h2)
theorem loArc_inj : Function.Injective loArc := fun s t he => by
  apply upArc_inj
  have h1 := congrArg Complex.re he
  have h2 := congrArg Complex.im he
  simp only [loArc, cis'_re, cis'_im, Real.cos_neg, Real.sin_neg] at h1 h2
  apply Complex.ext
  · simpa only [upArc, cis'_re] using h1
  · simpa only [upArc, cis'_im] using neg_injective h2
theorem isArcMap_upArc : IsArcMap upArc :=
  ⟨continuous_cis'.comp (continuous_const.mul continuous_subtype_val), upArc_inj⟩
theorem isArcMap_loArc : IsArcMap loArc :=
  ⟨continuous_cis'.comp (continuous_const.mul continuous_subtype_val).neg, loArc_inj⟩
theorem isArcMap_rayP {t : ℝ} (ht : 1 < t) : IsArcMap (rayP t) := by
  refine ⟨Complex.continuous_ofReal.comp (by fun_prop), fun s s' he => ?_⟩
  have h1 : 1 + s.1 * (t - 1) = 1 + s'.1 * (t - 1) := Complex.ofReal_injective he
  have h2 : s.1 * (t - 1) = s'.1 * (t - 1) := by linarith
  exact Subtype.ext (mul_right_cancel₀ (by linarith : t - 1 ≠ 0) h2)
theorem isArcMap_rayM {t : ℝ} (ht : 1 < t) : IsArcMap (rayM t) := by
  obtain ⟨h1, h2⟩ := isArcMap_rayP ht
  exact ⟨h1.neg, fun s s' he => h2 (neg_injective he)⟩
theorem norm_upArc (s : unitInterval) : ‖upArc s‖ = 1 := norm_cis' _
theorem norm_loArc (s : unitInterval) : ‖loArc s‖ = 1 := norm_cis' _
theorem norm_rayP {t : ℝ} (ht : 1 < t) (s : unitInterval) : ‖rayP t s‖ = 1 + s.1 * (t - 1) := by
  have : 0 ≤ s.1 * (t - 1) := mul_nonneg s.2.1 (by linarith)
  rw [rayP, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
theorem norm_rayM {t : ℝ} (ht : 1 < t) (s : unitInterval) : ‖rayM t s‖ = 1 + s.1 * (t - 1) := by
  rw [rayM, norm_neg]
  exact norm_rayP ht s
theorem eq_zero_of_norm_eq {t : ℝ} (ht : 1 < t) {s : unitInterval} (h : 1 + s.1 * (t - 1) = 1) : s = 0 := by
  have h1 : s.1 * (t - 1) = 0 := by linarith
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact Subtype.ext h2
  · linarith
@[simp] theorem upArc_zero : upArc 0 = 1 := by simp [upArc, cis']
@[simp] theorem loArc_zero : loArc 0 = 1 := by simp [loArc, cis']
@[simp] theorem upArc_one : upArc 1 = -1 := by simp [upArc, cis']
@[simp] theorem loArc_one : loArc 1 = -1 := by
  simp [loArc, cis', Complex.exp_neg]
@[simp] theorem rayP_zero (t : ℝ) : rayP t 0 = 1 := by simp [rayP]
@[simp] theorem rayM_zero (t : ℝ) : rayM t 0 = -1 := by simp [rayM]
@[simp] theorem rayP_one (t : ℝ) : rayP t 1 = t := by simp [rayP]
@[simp] theorem rayM_one (t : ℝ) : rayM t 1 = -(t : ℂ) := by simp [rayM]
theorem isQuad_of_halfCircle {u x : unitInterval → ℂ} {tp tm : ℝ} (hu : IsArcMap u) (hx : IsArcMap x)
    (hn : ∀ s, ‖u s‖ = 1) (hu0 : u 0 = 1) (hu1 : u 1 = -1) (htp : 1 < tp) (htm : 1 < tm)
    (hx0 : x 0 = tp) (hx1 : x 1 = -(tm : ℂ)) (hxn : ∀ t, ‖x t‖ ≠ 1)
    (hp : ∀ s t, rayP tp s = x t → s = 1) (hm : ∀ s t, rayM tm s = x t → s = 1) :
    IsQuad u (rayP tp) (rayM tm) x := by
  refine ⟨hu, isArcMap_rayP htp, isArcMap_rayM htm, hx, by simp [hu0], by simp [hu1], by simp [hx0],
    by simp [hx1], fun s t he => ?_, fun s t he => ?_, fun s t he => ?_, fun s t he => ?_,
    fun s t he => ?_, fun s t he => ?_⟩
  · have h1 : 1 + t.1 * (tp - 1) = 1 := by
      rw [← norm_rayP htp, ← he, hn]
    have h2 := eq_zero_of_norm_eq htp h1
    subst h2
    rw [rayP_zero, ← hu0] at he
    exact ⟨hu.2 he, rfl⟩
  · have h1 : 1 + t.1 * (tm - 1) = 1 := by
      rw [← norm_rayM htm, ← he, hn]
    have h2 := eq_zero_of_norm_eq htm h1
    subst h2
    rw [rayM_zero, ← hu1] at he
    exact ⟨hu.2 he, rfl⟩
  · have h1 := congrArg Complex.re he
    simp only [rayP, rayM, Complex.ofReal_re, Complex.neg_re] at h1
    have h2 : 0 ≤ s.1 * (tp - 1) := mul_nonneg s.2.1 (by linarith)
    have h3 : 0 ≤ t.1 * (tm - 1) := mul_nonneg t.2.1 (by linarith)
    linarith
  · obtain rfl := hp s t he
    rw [rayP_one, ← hx0] at he
    exact ⟨rfl, hx.2 he.symm ▸ rfl⟩
  · obtain rfl := hm s t he
    rw [rayM_one, ← hx1] at he
    exact ⟨rfl, hx.2 he.symm ▸ rfl⟩
  · exact hxn t (he ▸ hn s)
structure AnnCut (F : Set ℂ) (p m a b e b₂ : unitInterval → ℂ) : Prop where
  qa : IsQuad upArc p m a
  qb : IsQuad loArc p m b
  cut : IsCut F a b e
  range_e : range e = range p ∪ range upArc ∪ range m
  cut₂ : IsCut (side b e) upArc b₂ loArc
  range_b : range b₂ = range p ∪ range b ∪ range m
theorem range_upArc_union : range upArc ∪ range loArc = sphere 0 1 := by
  ext z
  constructor
  · rintro (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · exact mem_sphere_zero_iff_norm.mpr (norm_upArc s)
    · exact mem_sphere_zero_iff_norm.mpr (norm_loArc s)
  · intro hz
    have hn : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have hpi := Real.pi_pos
    have harg := Complex.norm_mul_exp_arg_mul_I z
    rw [hn] at harg
    simp only [Complex.ofReal_one, one_mul] at harg
    have h1 := Complex.neg_pi_lt_arg z
    have h2 := Complex.arg_le_pi z
    rcases le_total 0 (Complex.arg z) with h | h
    · left
      refine ⟨⟨Complex.arg z / Real.pi, div_nonneg h hpi.le, (div_le_one hpi).mpr h2⟩, ?_⟩
      show cis' (Real.pi * (Complex.arg z / Real.pi)) = z
      rw [mul_div_cancel₀ _ hpi.ne', cis', harg]
    · right
      refine ⟨⟨-Complex.arg z / Real.pi, div_nonneg (by linarith) hpi.le,
        (div_le_one hpi).mpr (by linarith)⟩, ?_⟩
      show cis' (-(Real.pi * (-Complex.arg z / Real.pi))) = z
      rw [mul_div_cancel₀ _ hpi.ne', neg_neg, cis', harg]
theorem exists_annCut {F : Set ℂ} (φ : Circle ≃ₜ F) (hsub : closedBall (0 : ℂ) 1 ⊆ inner F) :
    ∃ p m a b e b₂, AnnCut F p m a b e b₂ := by
  have J := isJordanParts φ
  have hFc : IsCompact F := isCompact_of_oArc φ
  obtain ⟨tp, htp, htpF, htpi⟩ := exists_first_hit J hFc hsub (u := 1) (by simp)
  obtain ⟨tm, htm, htmF, htmi⟩ := exists_first_hit J hFc hsub (u := -1) (by simp)
  simp only [mul_one, mul_neg] at htpF htpi htmF htmi
  have hpin : ∀ s : unitInterval, s ≠ 1 → rayP tp s ∈ inner F := fun s hs => by
    refine htpi _ ⟨?_, ?_⟩
    · have := mul_nonneg s.2.1 (by linarith : 0 ≤ tp - 1)
      linarith
    · have h1 : s.1 < 1 := lt_of_le_of_ne s.2.2 fun h => hs (Subtype.ext h)
      nlinarith
  have hmin : ∀ s : unitInterval, s ≠ 1 → rayM tm s ∈ inner F := fun s hs => by
    refine htmi _ ⟨?_, ?_⟩
    · have := mul_nonneg s.2.1 (by linarith : 0 ≤ tm - 1)
      linarith
    · have h1 : s.1 < 1 := lt_of_le_of_ne s.2.2 fun h => hs (Subtype.ext h)
      nlinarith
  have hup : ∀ s, upArc s ∈ inner F := fun s =>
    hsub (mem_closedBall_zero_iff.mpr (norm_upArc s).le)
  have hlo : ∀ s, loArc s ∈ inner F := fun s =>
    hsub (mem_closedBall_zero_iff.mpr (norm_loArc s).le)
  have hnF : ∀ {z : ℂ}, z ∈ F → ‖z‖ ≠ 1 := fun hz hn =>
    J.inner_subset_compl (hsub (mem_closedBall_zero_iff.mpr hn.le)) hz
  have hpF : ∀ s (z : ℂ), z ∈ F → rayP tp s = z → s = 1 := fun s z hz he => by
    by_contra hs
    exact J.inner_subset_compl (hpin s hs) (he ▸ hz)
  have hmF : ∀ s (z : ℂ), z ∈ F → rayM tm s = z → s = 1 := fun s z hz he => by
    by_contra hs
    exact J.inner_subset_compl (hmin s hs) (he ▸ hz)
  let r : unitInterval → ℂ := fun s => rayP tp (unitInterval.symm s)
  have hr : IsArcMap r := ⟨(isArcMap_rayP htp).1.comp unitInterval.continuous_symm,
    (isArcMap_rayP htp).2.comp unitInterval.symm_bijective.injective⟩
  have hrup : ∀ s t, r s = upArc t → s = 1 ∧ t = 0 := fun s t he => by
    have h1 : 1 + (unitInterval.symm s).1 * (tp - 1) = 1 := by
      rw [← norm_rayP htp, show rayP tp _ = r s from rfl, he, norm_upArc]
    have h2 := eq_zero_of_norm_eq htp h1
    have h3 : s = 1 := by
      have := congrArg unitInterval.symm h2
      simpa using this
    subst h3
    have h4 : r 1 = 1 := by simp [r]
    rw [h4] at he
    exact ⟨rfl, upArc_inj (he.symm.trans upArc_zero.symm)⟩
  obtain ⟨c₁, hc₁, hc₁r, hc₁0, hc₁1⟩ := exists_arc_join hr isArcMap_upArc (by simp [r]) hrup
  have hc₁m : ∀ s t, c₁ s = rayM tm t → s = 1 ∧ t = 0 := fun s t he => by
    have h1 : c₁ s ∈ range r ∪ range upArc := hc₁r ▸ ⟨s, rfl⟩
    rcases h1 with ⟨x, hx⟩ | ⟨x, hx⟩
    · exfalso
      have h2 := congrArg Complex.re (hx.trans he)
      simp only [r, rayP, rayM, Complex.ofReal_re, Complex.neg_re] at h2
      have h3 := mul_nonneg (unitInterval.symm x).2.1 (by linarith : 0 ≤ tp - 1)
      have h4 := mul_nonneg t.2.1 (by linarith : 0 ≤ tm - 1)
      linarith
    · have h1' : 1 + t.1 * (tm - 1) = 1 := by
        rw [← norm_rayM htm, ← he, ← hx, norm_upArc]
      have h2 := eq_zero_of_norm_eq htm h1'
      subst h2
      refine ⟨hc₁.2 ?_, rfl⟩
      rw [he, hc₁1]
      simp
  obtain ⟨e, he, her, he0, he1⟩ := exists_arc_join hc₁ (isArcMap_rayM htm) (by simp [hc₁1]) hc₁m
  have hrr : range r = range (rayP tp) := by
    ext z
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨unitInterval.symm s, by simp [r]⟩
  have hrange_e : range e = range (rayP tp) ∪ range upArc ∪ range (rayM tm) := by
    rw [her, hc₁r, hrr]
  have he0' : e 0 = tp := by simp [he0, hc₁0, r]
  have he1' : e 1 = -(tm : ℂ) := by simp [he1]
  have hne : e 0 ≠ e 1 := by
    rw [he0', he1']
    intro h
    have h1 := congrArg Complex.re h
    simp at h1
    linarith
  have hin : ∀ t, t ≠ 0 → t ≠ 1 → e t ∈ inner F := by
    intro t h0 h1
    have hmem : e t ∈ range (rayP tp) ∪ range upArc ∪ range (rayM tm) := hrange_e ▸ ⟨t, rfl⟩
    rcases hmem with (⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩
    · rw [← hs]
      refine hpin s fun h => h0 (he.2 ?_)
      rw [← hs, h, rayP_one, he0']
    · rw [← hs]
      exact hup s
    · rw [← hs]
      refine hmin s fun h => h1 (he.2 ?_)
      rw [← hs, h, rayM_one, he1']
  obtain ⟨a, b, c⟩ := exists_isCut φ he hne (he0' ▸ htpF) (he1' ▸ htmF) hin
  let Lo : Set ℂ := (fun r : ℝ => cis' (-(Real.pi * r))) '' Ioo 0 1
  have hLoc : IsPreconnected Lo :=
    isPreconnected_Ioo.image _ (continuous_cis'.comp (by fun_prop)).continuousOn
  have hLolo : ∀ s : unitInterval, s ≠ 0 → s ≠ 1 → loArc s ∈ Lo := fun s h0 h1 =>
    ⟨s.1, ⟨lt_of_le_of_ne s.2.1 fun h => h0 (Subtype.ext h.symm),
      lt_of_le_of_ne s.2.2 fun h => h1 (Subtype.ext h)⟩, rfl⟩
  have hsinpos : ∀ r ∈ Ioo (0 : ℝ) 1, 0 < Real.sin (Real.pi * r) := fun r hr =>
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hr.1) (by nlinarith [Real.pi_pos, hr.2])
  have hLoe : Disjoint Lo (range e) := Set.disjoint_left.mpr fun z hz hze => by
    obtain ⟨x, hx, rfl⟩ := hz
    have hs := hsinpos x hx
    have him : (cis' (-(Real.pi * x))).im < 0 := by
      rw [cis'_im, Real.sin_neg]
      linarith
    rw [hrange_e] at hze
    rcases hze with (⟨s, hs'⟩ | ⟨s, hs'⟩) | ⟨s, hs'⟩
    · replace hs' : rayP tp s = cis' (-(Real.pi * x)) := hs'
      rw [← hs'] at him
      simp [rayP] at him
    · replace hs' : upArc s = cis' (-(Real.pi * x)) := hs'
      rw [← hs', upArc, cis'_im] at him
      have := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le s.2.1)
        (by nlinarith [s.2.2, Real.pi_pos] : Real.pi * s.1 ≤ Real.pi)
      linarith
    · replace hs' : rayM tm s = cis' (-(Real.pi * x)) := hs'
      rw [← hs'] at him
      simp [rayM] at him
  have hLoin : Lo ⊆ inner F \ range e := fun z hz => by
    refine ⟨?_, Set.disjoint_left.mp hLoe hz⟩
    obtain ⟨x, -, rfl⟩ := hz
    exact hsub (mem_closedBall_zero_iff.mpr (norm_cis' _).le)
  have T := c.isTheta J
  have hLosub : Lo ⊆ inner (side a e) ∪ inner (side b e) := by
    rw [← T.inner_sdiff]
    exact hLoin
  have hLone : Lo.Nonempty := ⟨_, 1 / 2, by norm_num, rfl⟩
  have hside : ∀ {a b : unitInterval → ℂ}, IsCut F a b e → Lo ⊆ inner (side b e) →
      ∃ p m a b e b₂, AnnCut F p m a b e b₂ := by
    intro a b c hLo
    have hb₀ : b 0 = tp := by rw [c.b_zero, he0']
    have hb₁ : b 1 = -(tm : ℂ) := by rw [c.b_one, he1']
    have ha₀ : a 0 = tp := by rw [c.a_zero, he0']
    have ha₁ : a 1 = -(tm : ℂ) := by rw [c.a_one, he1']
    have qa : IsQuad upArc (rayP tp) (rayM tm) a := isQuad_of_halfCircle isArcMap_upArc c.arc_a
      norm_upArc upArc_zero upArc_one htp htm ha₀ ha₁ (fun t => hnF (c.a_mem t))
      (fun s t h => hpF s _ (c.a_mem t) h) fun s t h => hmF s _ (c.a_mem t) h
    have qb : IsQuad loArc (rayP tp) (rayM tm) b := isQuad_of_halfCircle isArcMap_loArc c.arc_b
      norm_loArc loArc_zero loArc_one htp htm hb₀ hb₁ (fun t => hnF (c.b_mem t))
      (fun s t h => hpF s _ (c.b_mem t) h) fun s t h => hmF s _ (c.b_mem t) h
    obtain ⟨j, hj, hjr, hj0, hj1⟩ := exists_arc_join (isArcMap_rayP htp) c.arc_b (by simp [hb₀]) qb.px
    let q : unitInterval → ℂ := fun s => rayM tm (unitInterval.symm s)
    have hq : IsArcMap q := ⟨(isArcMap_rayM htm).1.comp unitInterval.continuous_symm,
      (isArcMap_rayM htm).2.comp unitInterval.symm_bijective.injective⟩
    have hqr : range q = range (rayM tm) := by
      ext z
      constructor
      · rintro ⟨s, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨s, rfl⟩
        exact ⟨unitInterval.symm s, by simp [q]⟩
    have hjq : ∀ s t, j s = q t → s = 1 ∧ t = 0 := fun s t hh => by
      have h1 : j s ∈ range (rayP tp) ∪ range b := hjr ▸ ⟨s, rfl⟩
      rcases h1 with ⟨x, hx⟩ | ⟨x, hx⟩
      · exact absurd (hx.trans hh) (qb.pm x _)
      · have h2 := qb.mx (unitInterval.symm t) x (hh.symm.trans hx.symm)
        obtain ⟨h3, rfl⟩ := h2
        have h4 : t = 0 := by
          have := congrArg unitInterval.symm h3
          simpa using this
        refine ⟨hj.2 ?_, h4⟩
        rw [← hx, hj1]
    obtain ⟨b₂, hb₂, hb₂r, hb₂0, hb₂1⟩ := exists_arc_join hj hq (by simp [hj1, q, hb₁]) hjq
    have hb₂rr : range b₂ = range (rayP tp) ∪ range b ∪ range (rayM tm) := by
      rw [hb₂r, hjr, hqr]
    have hb₂0' : b₂ 0 = 1 := by simp [hb₂0, hj0]
    have hb₂1' : b₂ 1 = -1 := by simp [hb₂1, q]
    have hcut₂ : IsCut (side b e) upArc b₂ loArc := by
      refine ⟨isArcMap_upArc, hb₂, isArcMap_loArc, by simp, by simp, by simp [hb₂0'],
        by simp [hb₂1'], by simp; norm_num, ?_, ?_, ?_⟩
      · rw [side, hb₂rr, hrange_e]
        ext z
        simp only [mem_union]
        tauto
      · intro s t hh
        have h1 : b₂ t ∈ range (rayP tp) ∪ range b ∪ range (rayM tm) := hb₂rr ▸ ⟨t, rfl⟩
        rcases h1 with (⟨x, hx⟩ | ⟨x, hx⟩) | ⟨x, hx⟩
        · obtain ⟨h2, rfl⟩ := qa.up s x (hh.trans hx.symm)
          refine .inl ⟨h2, hb₂.2 ?_⟩
          rw [← hx, hb₂0']
          simp
        · exact absurd (by rw [hx, ← hh, norm_upArc]) (hnF (c.b_mem x))
        · obtain ⟨h2, rfl⟩ := qa.um s x (hh.trans hx.symm)
          refine .inr ⟨h2, hb₂.2 ?_⟩
          rw [← hx, hb₂1']
          simp
      · intro t h0 h1
        exact hLo (hLolo t h0 h1)
    exact ⟨_, _, a, b, e, b₂, qa, qb, c, hrange_e, hcut₂, hb₂rr⟩
  rcases hLoc.subset_or_subset T.parts₁.isOpen_inner T.parts₂.isOpen_inner T.disjoint_inner hLosub
    with h | h
  · exact hside c.symm h
  · exact hside c h
theorem closedInner_sphere_two :
    Nonempty (Circle ≃ₜ sphere (0 : ℂ) 2) ∧ closedInner (sphere (0 : ℂ) 2) = closedBall 0 2 := by
  have hd := isClosedDisc_of_convex (K := closedBall (0 : ℂ) 2) (convex_closedBall 0 2)
    (by rw [interior_closedBall _ (by norm_num)]; exact ⟨0, by simp⟩) isBounded_closedBall
    isClosed_closedBall
  rw [frontier_closedBall _ (by norm_num)] at hd
  have h1 : Nonempty (Circle ≃ₜ sphere (0 : ℂ) 2) := by
    have := hd.1.isOArc_discBd
    rwa [hd.2] at this
  exact ⟨h1, (eq_closedInner_of_discBd h1 hd.1 hd.2).symm⟩
theorem exists_annulus {F : Set ℂ} (φ : Circle ≃ₜ F) (hsub : closedBall (0 : ℂ) 1 ⊆ inner F) :
    ∃ Θ Θ' : ℂ → ℂ, BdMatch (closedBall 0 2) (closedInner F) Θ Θ' ∧
      EqOn Θ id (closedBall 0 1) ∧ Θ '' sphere 0 2 = F := by
  obtain ⟨hF₀, hcl₀⟩ := closedInner_sphere_two
  obtain ⟨φ₀⟩ := id hF₀
  have hsub₀ : closedBall (0 : ℂ) 1 ⊆ inner (sphere 0 2) := by
    have h1 : inner (sphere (0 : ℂ) 2) = closedInner (sphere (0 : ℂ) 2) \ sphere 0 2 := by
      have := (isJordanParts φ₀).inner_subset_compl
      ext z
      constructor
      · exact fun hz => ⟨.inl hz, this hz⟩
      · rintro ⟨hz | hz, h2⟩
        · exact hz
        · exact absurd hz h2
    rw [h1, hcl₀]
    intro z hz
    have h2 := mem_closedBall_zero_iff.mp hz
    refine ⟨closedBall_subset_closedBall (by norm_num) hz, fun h3 => ?_⟩
    rw [mem_sphere_zero_iff_norm] at h3
    linarith
  obtain ⟨p, m, a, b, e, b₂, A⟩ := exists_annCut φ hsub
  obtain ⟨p₀, m₀, a₀, b₀, e₀, b₂₀, A₀⟩ := exists_annCut φ₀ hsub₀
  have J := isJordanParts φ
  have J₀ := isJordanParts φ₀
  have hsa : side a e = quadSet upArc p m a := by
    rw [side, A.range_e, quadSet]
    ext z
    simp only [mem_union]
    tauto
  have hsa₀ : side a₀ e₀ = quadSet upArc p₀ m₀ a₀ := by
    rw [side, A₀.range_e, quadSet]
    ext z
    simp only [mem_union]
    tauto
  have hsb : side b₂ loArc = quadSet loArc p m b := by
    rw [side, A.range_b, quadSet]
    ext z
    simp only [mem_union]
    tauto
  have hsb₀ : side b₂₀ loArc = quadSet loArc p₀ m₀ b₀ := by
    rw [side, A₀.range_b, quadSet]
    ext z
    simp only [mem_union]
    tauto
  have hsu : side upArc loArc = sphere 0 1 := range_upArc_union
  obtain ⟨h₂, k₂, m₂, hu₂, hp₂, hm₂, hx₂⟩ := exists_bdMatch_of_quads A₀.qb A.qb
  have ho₂₀ : Nonempty (Circle ≃ₜ quadSet loArc p₀ m₀ b₀) := hsb₀ ▸ A₀.cut₂.symm.oArc_side
  have ho₂ : Nonempty (Circle ≃ₜ quadSet loArc p m b) := hsb ▸ A.cut₂.symm.oArc_side
  obtain ⟨ψ₂, χ₂, n₂, he₂⟩ := exists_bdMatch_closedInner ho₂₀ ho₂ m₂
  obtain ⟨h₁, k₁, m₁, hu₁, hp₁, hm₁, hx₁⟩ := exists_bdMatch_of_quads A₀.qa A.qa
  have ho₁₀ : Nonempty (Circle ≃ₜ quadSet upArc p₀ m₀ a₀) := hsa₀ ▸ A₀.cut.oArc_side
  have ho₁ : Nonempty (Circle ≃ₜ quadSet upArc p m a) := hsa ▸ A.cut.oArc_side
  obtain ⟨ψ₁, χ₁, n₁, he₁⟩ := exists_bdMatch_closedInner ho₁₀ ho₁ m₁
  have hJ₂ : IsJordanParts (side b e) := by
    obtain ⟨φ'⟩ := A.cut.symm.oArc_side
    exact isJordanParts φ'
  have hJ₂₀ : IsJordanParts (side b₀ e₀) := by
    obtain ⟨φ'⟩ := A₀.cut.symm.oArc_side
    exact isJordanParts φ'
  have hbm : BdMatch (closedBall 0 1) (closedBall 0 1) id id :=
    ⟨mapsTo_id _, mapsTo_id _, fun _ _ => rfl, fun _ _ => rfl, continuousOn_id, continuousOn_id⟩
  have hid : BdMatch (closedInner (side upArc loArc)) (closedInner (side upArc loArc)) id id := by
    rw [hsu, closedInner_sphere]
    exact hbm
  have hlo₂ : ∀ s, loArc s ∈ quadSet loArc p₀ m₀ b₀ := fun s => .inl (.inl (.inl ⟨s, rfl⟩))
  have hψ₂lo : ∀ s, ψ₂ (loArc s) = loArc s := fun s => by rw [he₂ (hlo₂ s), hu₂]
  obtain ⟨Θ₃, Θ₃', n₃, hΘ₃a, hΘ₃b⟩ := paste_cut A₀.cut₂ A.cut₂ hJ₂₀ hJ₂ hid
    (by rw [hsb₀, hsb]; exact n₂)
    (by
      rintro _ ⟨s, rfl⟩
      exact (hψ₂lo s).symm)
    (by simp)
  have hsubin : ∀ {G : Set ℂ}, G ⊆ closedInner G := fun h => Or.inr h
  have hz₁ : ∀ z ∈ closedBall (0 : ℂ) 1, Θ₃ z = z := fun z hz => by
    have : z ∈ closedInner (side upArc loArc) := by
      rw [hsu, closedInner_sphere]
      exact hz
    exact hΘ₃a this
  have hp₃ : ∀ s, Θ₃ (p₀ s) = p s := fun s => by
    have h1 : p₀ s ∈ quadSet loArc p₀ m₀ b₀ := .inl (.inl (.inr ⟨s, rfl⟩))
    have h2 : p₀ s ∈ closedInner (side b₂₀ loArc) := by
      rw [hsb₀]
      exact hsubin h1
    rw [hΘ₃b h2, he₂ h1, hp₂]
  have hm₃ : ∀ s, Θ₃ (m₀ s) = m s := fun s => by
    have h1 : m₀ s ∈ quadSet loArc p₀ m₀ b₀ := .inl (.inr ⟨s, rfl⟩)
    have h2 : m₀ s ∈ closedInner (side b₂₀ loArc) := by
      rw [hsb₀]
      exact hsubin h1
    rw [hΘ₃b h2, he₂ h1, hm₂]
  have hb₃ : ∀ s, Θ₃ (b₀ s) = b s := fun s => by
    have h1 : b₀ s ∈ quadSet loArc p₀ m₀ b₀ := .inr ⟨s, rfl⟩
    have h2 : b₀ s ∈ closedInner (side b₂₀ loArc) := by
      rw [hsb₀]
      exact hsubin h1
    rw [hΘ₃b h2, he₂ h1, hx₂]
  have hq₁ : ∀ {z}, z ∈ range e₀ → z ∈ quadSet upArc p₀ m₀ a₀ := fun hz => by
    rw [← hsa₀]
    exact .inr hz
  obtain ⟨Θ, Θ', n, hΘa, hΘb⟩ := paste_cut A₀.cut A.cut J₀ J
    (by rw [hsa₀, hsa]; exact n₁) n₃
    (by
      intro z hz
      rw [A₀.range_e] at hz
      rw [he₁ (hq₁ (A₀.range_e ▸ hz))]
      rcases hz with (⟨s, rfl⟩ | ⟨s, rfl⟩) | ⟨s, rfl⟩
      · rw [hp₁, hp₃]
      · rw [hu₁, hz₁ _ (mem_closedBall_zero_iff.mpr (norm_upArc s).le)]
      · rw [hm₁, hm₃])
    (by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [he₁ (hq₁ hz), A.range_e]
        rw [A₀.range_e] at hz
        rcases hz with (⟨s, rfl⟩ | ⟨s, rfl⟩) | ⟨s, rfl⟩
        · rw [hp₁]
          exact .inl (.inl ⟨s, rfl⟩)
        · rw [hu₁]
          exact .inl (.inr ⟨s, rfl⟩)
        · rw [hm₁]
          exact .inr ⟨s, rfl⟩
      · intro hw
        rw [A.range_e] at hw
        rcases hw with (⟨s, rfl⟩ | ⟨s, rfl⟩) | ⟨s, rfl⟩
        · have h1 : p₀ s ∈ range e₀ := by
            rw [A₀.range_e]
            exact .inl (.inl ⟨s, rfl⟩)
          exact ⟨_, h1, by rw [he₁ (hq₁ h1), hp₁]⟩
        · have h1 : upArc s ∈ range e₀ := by
            rw [A₀.range_e]
            exact .inl (.inr ⟨s, rfl⟩)
          exact ⟨_, h1, by rw [he₁ (hq₁ h1), hu₁]⟩
        · have h1 : m₀ s ∈ range e₀ := by
            rw [A₀.range_e]
            exact .inr ⟨s, rfl⟩
          exact ⟨_, h1, by rw [he₁ (hq₁ h1), hm₁]⟩)
  rw [hcl₀] at n
  have hbin : ∀ z ∈ closedInner (side b₂₀ loArc) ∪ closedInner (side upArc loArc),
      z ∈ closedInner (side b₀ e₀) := fun z hz => by
    have := (A₀.cut₂.closedInner_facts hJ₂₀).1
    rw [← this, union_comm]
    exact hz
  refine ⟨Θ, Θ', n, fun z hz => ?_, ?_⟩
  · have h1 : z ∈ closedInner (side upArc loArc) := by
      rw [hsu, closedInner_sphere]
      exact hz
    rw [hΘb (hbin z (.inr h1)), hz₁ z hz]
    rfl
  · have ha₀ : ∀ s, Θ (a₀ s) = a s := fun s => by
      have h1 : a₀ s ∈ quadSet upArc p₀ m₀ a₀ := .inr ⟨s, rfl⟩
      have h2 : a₀ s ∈ closedInner (side a₀ e₀) := by
        rw [hsa₀]
        exact hsubin h1
      rw [hΘa h2, he₁ h1, hx₁]
    have hb₀ : ∀ s, Θ (b₀ s) = b s := fun s => by
      have h2 : b₀ s ∈ closedInner (side b₀ e₀) := hsubin (Or.inl ⟨s, rfl⟩)
      rw [hΘb h2, hb₃]
    rw [← A₀.cut.union, ← A.cut.union, image_union]
    congr 1
    · ext w
      constructor
      · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
        exact ⟨s, (ha₀ s).symm⟩
      · rintro ⟨s, rfl⟩
        exact ⟨_, ⟨s, rfl⟩, ha₀ s⟩
    · ext w
      constructor
      · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
        exact ⟨s, (hb₀ s).symm⟩
      · rintro ⟨s, rfl⟩
        exact ⟨_, ⟨s, rfl⟩, hb₀ s⟩
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric Filter
universe u
variable {S : Type u} [TopologicalSpace S]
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
theorem exists_angle_chart [T2Space S] {D Q : Set S} {s t : S} (hD : IsClosedDisc D)
    (hQ : IsLineWithEnds Q s t) (hsub : Q ⊆ discBd D) :
    ∃ h g α β, IsChart D h g ∧ -Real.pi < α ∧ α < β ∧ β < Real.pi ∧ angleArc g α β = Q := by
  classical
  obtain ⟨a, ha, har, ha0, ha1⟩ := hQ.exists_arc
  have hst : s ≠ t := fun he => by
    have : (0 : unitInterval) = 1 := ha.2 (by rw [ha0, ha1, he])
    exact zero_ne_one this
  have hQc : IsCompact Q := har ▸ isCompact_range ha.1
  have hQp : IsPreconnected Q := har ▸ isPreconnected_range ha.1
  obtain ⟨hw, hwQ⟩ : ∃ w, w ∈ discBd D ∧ w ∉ Q := by
    by_contra hcon
    push Not at hcon
    obtain ⟨φ⟩ := hD.isOArc_discBd
    obtain ⟨f, -, -⟩ := id hQ
    refine not_injective_circle_real
      (f := fun w => ((f.symm ⟨(φ w).1, hcon _ (φ w).2⟩ : unitInterval) : ℝ))
      (continuous_subtype_val.comp (f.symm.continuous.comp
        (Continuous.subtype_mk (continuous_subtype_val.comp φ.continuous) _))) fun w w' he => ?_
    have h1 := f.symm.injective (Subtype.ext he)
    exact φ.injective (Subtype.ext (congrArg (Subtype.val : Q → S) h1))
  obtain ⟨h₀, g₀, c₀⟩ := hD.exists_isChart
  have hmemS : ∀ {h : S → ℂ} {g : ℂ → S}, IsChart D h g → ∀ {x}, x ∈ discBd D → ‖h x‖ = 1 :=
    fun c x hx => mem_sphere_zero_iff_norm.mp (c.bd ▸ mem_image_of_mem _ hx)
  have hcis : ∀ {z : ℂ}, ‖z‖ = 1 → cis' (Complex.arg z) = z := fun {z} hz => by
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hz] at this
    simpa [cis'] using this
  have hvn : ‖h₀ hw‖ = 1 := hmemS c₀ hwQ.1
  set ρ := Complex.arg (h₀ hw) + Real.pi with hρ
  have c₁ := c₀.rotate ρ
  set h₁ : S → ℂ := fun x => cis' (-ρ) * h₀ x with hh₁
  set g₁ : ℂ → S := fun z => g₀ (cis' ρ * z) with hg₁
  have hw1 : h₁ hw = -1 := by
    show cis' (-ρ) * h₀ hw = -1
    conv_lhs => rw [← hcis hvn]
    rw [cis'_mul]
    have : -ρ + Complex.arg (h₀ hw) = -Real.pi := by
      rw [hρ]
      ring
    rw [this, cis']
    simp [Complex.exp_neg]
  have hDQ : Q ⊆ D := hsub.trans (discBd_subset D)
  have hnorm : ∀ x ∈ Q, ‖h₁ x‖ = 1 := fun x hx => hmemS c₁ (hsub hx)
  have hne1 : ∀ x ∈ Q, h₁ x ≠ -1 := fun x hx he => by
    apply hwQ.2
    have h1 : hw = x := by
      rw [← c₁.gh (discBd_subset D hwQ.1), ← c₁.gh (hDQ hx)]
      show g₁ (h₁ hw) = g₁ (h₁ x)
      rw [hw1, he]
    exact h1 ▸ hx
  have hslit : ∀ x ∈ Q, h₁ x ∈ Complex.slitPlane := fun x hx => by
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨fun he => hne1 x hx ?_, fun h0 => ?_⟩
    · rw [← hcis (hnorm x hx), he, cis']
      simp
    · have := hnorm x hx
      rw [h0] at this
      simp at this
  have hargc : ContinuousOn Complex.arg Complex.slitPlane :=
    fun u hu => (Complex.continuousAt_arg hu).continuousWithinAt
  have hfc : ContinuousOn (fun x => Complex.arg (h₁ x)) Q := hargc.comp (c₁.hc.mono hDQ) hslit
  let A : Set ℝ := (fun x => Complex.arg (h₁ x)) '' Q
  have hAc : IsCompact A := hQc.image_of_continuousOn hfc
  have hsQ : s ∈ Q := by
    rw [← har, ← ha0]
    exact ⟨0, rfl⟩
  have htQ : t ∈ Q := by
    rw [← har, ← ha1]
    exact ⟨1, rfl⟩
  have hAconn : IsConnected A := ⟨⟨_, s, hsQ, rfl⟩, hQp.image _ hfc⟩
  have hAeq := eq_Icc_of_connected_compact hAconn hAc
  have hαm : sInf A ∈ A := hAc.sInf_mem hAconn.nonempty
  have hβm : sSup A ∈ A := hAc.sSup_mem hAconn.nonempty
  have hle : sInf A ≤ sSup A := csInf_le_csSup hAconn.nonempty hAc.bddBelow hAc.bddAbove
  have hbd : ∀ a ∈ A, -Real.pi < a ∧ a < Real.pi := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) ?_⟩
    exact ((Complex.mem_slitPlane_iff_arg.mp (hslit x hx)).1)
  refine ⟨h₁, g₁, sInf A, sSup A, c₁, (hbd _ hαm).1, ?_, (hbd _ hβm).2, ?_⟩
  · refine lt_of_le_of_ne hle fun he => hst ?_
    have h1 : ∀ x ∈ A, x = sInf A := fun x hx => by
      have h2 := hAeq ▸ hx
      exact le_antisymm (h2.2.trans he.symm.le) h2.1
    have hs := h1 _ ⟨s, hsQ, rfl⟩
    have ht := h1 _ ⟨t, htQ, rfl⟩
    have h2 : h₁ s = h₁ t := by
      rw [← hcis (hnorm s hsQ), ← hcis (hnorm t htQ)]
      show cis' (Complex.arg (h₁ s)) = cis' (Complex.arg (h₁ t))
      have hs' : Complex.arg (h₁ s) = sInf A := hs
      have ht' : Complex.arg (h₁ t) = sInf A := ht
      rw [hs', ht']
    calc s = g₁ (h₁ s) := (c₁.gh (hDQ hsQ)).symm
      _ = g₁ (h₁ t) := by rw [h2]
      _ = t := c₁.gh (hDQ htQ)
  · ext z
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      have h1 : θ ∈ A := hAeq ▸ hθ
      obtain ⟨x, hx, he⟩ := h1
      have he' : Complex.arg (h₁ x) = θ := he
      show g₁ (cis' θ) ∈ Q
      rw [← he', hcis (hnorm x hx)]
      have : g₁ (h₁ x) = x := c₁.gh (hDQ hx)
      rwa [this]
    · intro hz
      have h1 : Complex.arg (h₁ z) ∈ Icc (sInf A) (sSup A) := hAeq ▸ ⟨z, hz, rfl⟩
      refine ⟨_, h1, ?_⟩
      show g₁ (cis' (Complex.arg (h₁ z))) = z
      rw [hcis (hnorm z hz)]
      exact c₁.gh (hDQ hz)
theorem exists_disc_add [T2Space S] {D Q : Set S} {s t : S} (hD : IsClosedDisc D)
    (hQ : IsLineWithEnds Q s t) (hsub : Q ⊆ discBd D) {R : ℝ} {U : Set S} {k : S → ℂ} {l : ℂ → S}
    (c : BallChart R U k l) {N : Set S} (hN : IsOpen N) (hQN : Q ⊆ U ∩ N) :
    ∃ D', IsClosedDisc D' ∧ D ⊆ D' ∧ D' ⊆ D ∪ N ∧ discBd D \ (Q \ {s, t}) ⊆ discBd D' ∧
      Q \ {s, t} ⊆ D' \ discBd D' := by
  obtain ⟨h, g, α, β, cD, hα, hαβ, hβ, rfl⟩ := exists_angle_chart hD hQ hsub
  obtain ⟨T, hT, hTN, hTD, hTb⟩ := exists_cap_angle cD c hN hα hαβ hβ hQN
  obtain ⟨h1, h2⟩ := disc_union D T (angleArc g α β) s t hD hT hQ (by rw [inter_comm]; exact hTD)
    hsub hTb
  refine ⟨D ∪ T, h1, subset_union_left, union_subset_union_right _ hTN, ?_, ?_⟩
  · rw [h2]
    exact fun z hz => ⟨.inl hz.1, hz.2⟩
  · rw [h2]
    intro z hz
    exact ⟨.inl (discBd_subset D (hsub hz.1)), fun h3 => h3.2 hz⟩
theorem exists_disc_add_wide [T2Space S] {D Q : Set S} {s t : S} (hD : IsClosedDisc D)
    (hQ : IsLineWithEnds Q s t) (hsub : Q ⊆ discBd D) {R : ℝ} {U : Set S} {k : S → ℂ} {l : ℂ → S}
    (c : BallChart R U k l) {N : Set S} (hN : IsOpen N) (hQN : Q ⊆ U ∩ N) :
    ∃ D', IsClosedDisc D' ∧ D ⊆ D' ∧ D' ⊆ D ∪ N ∧ discBd D \ N ⊆ discBd D' ∧ Q ⊆ D' \ discBd D' := by
  obtain ⟨h, g, α, β, cD, hα, hαβ, hβ, rfl⟩ := exists_angle_chart hD hQ hsub
  obtain ⟨η, hη, hα₁, hβ₁, O, hO, hOθ, hOg⟩ :=
    cD.exists_margin (c.isOpen.inter hN) hα hαβ.le hβ hQN
  have hL := cD.isLine_angleArc hα₁ (by linarith) hβ₁
  have hLU : angleArc g (α - η) (β + η) ⊆ U ∩ N := by
    rintro _ ⟨θ, hθ, rfl⟩
    exact hOg _ (hOθ θ hθ) (norm_cis' θ).le
  obtain ⟨D', h1, h2, h3, h4, h5⟩ := exists_disc_add hD hL (cD.angleArc_subset _ _) c hN hLU
  refine ⟨D', h1, h2, h3, ?_, ?_⟩
  · rintro z ⟨hz, hzN⟩
    exact h4 ⟨hz, fun h6 => hzN (hLU h6.1).2⟩
  · rintro _ ⟨θ, hθ, rfl⟩
    have hmem : ∀ x ∈ Icc (α - η) (β + η), x ∈ Ioo (-Real.pi) Real.pi :=
      fun x hx => ⟨hα₁.trans_le hx.1, hx.2.trans_lt hβ₁⟩
    have hθ' : θ ∈ Icc (α - η) (β + η) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hne : ∀ x ∈ Icc (α - η) (β + η), x ≠ θ → g (cis' x) ≠ g (cis' θ) := fun x hx hxθ he => by
      have h6 := cD.injOn (cis'_mem_closedBall x) (cis'_mem_closedBall θ) he
      exact hxθ (cis'_injOn (hmem x hx) (hmem θ hθ') h6)
    refine h5 ⟨⟨θ, hθ', rfl⟩, ?_⟩
    rintro (h6 | h6)
    · exact hne (α - η) ⟨le_rfl, by linarith⟩ (by linarith [hθ.1]) h6.symm
    · exact hne (β + η) ⟨by linarith, le_rfl⟩ (by linarith [hθ.2]) h6.symm
theorem IsChart.isLine_angleArc' [T2Space S] {D : Set S} {h : S → ℂ} {g : ℂ → S} (c : IsChart D h g)
    {a b : ℝ} (hab : a < b) (hb : b < a + 2 * Real.pi) :
    IsLineWithEnds (angleArc g a b) (g (cis' a)) (g (cis' b)) := by
  set m := (a + b) / 2 with hm
  have c' := c.rotate m
  have hL := c'.isLine_angleArc (α := a - m) (β := b - m) (by rw [hm]; linarith) (by linarith)
    (by rw [hm]; linarith)
  have hrot : ∀ θ, g (cis' m * cis' (θ - m)) = g (cis' θ) := fun θ => by
    rw [cis'_mul, add_sub_cancel]
  have heq : angleArc (fun z => g (cis' m * z)) (a - m) (b - m) = angleArc g a b := by
    ext x
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      refine ⟨θ + m, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ?_⟩
      show g (cis' (θ + m)) = g (cis' m * cis' θ)
      rw [cis'_mul, add_comm]
    · rintro ⟨θ, hθ, rfl⟩
      exact ⟨θ - m, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, hrot θ⟩
  rw [heq, hrot a, hrot b] at hL
  exact hL
theorem cis'_period (θ : ℝ) : cis' (θ + 2 * Real.pi) = cis' θ := by
  rw [cis', cis']
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
theorem cis'_ne_of_lt {θ θ' : ℝ} (h1 : θ < θ') (h2 : θ' < θ + 2 * Real.pi) : cis' θ ≠ cis' θ' := by
  intro he
  set m := (θ + θ') / 2 with hm
  have h3 : cis' (θ - m) = cis' (θ' - m) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, ← cis'_mul, ← cis'_mul, he]
  have := cis'_injOn (x₁ := θ - m) (x₂ := θ' - m) ⟨by rw [hm]; linarith, by rw [hm]; linarith⟩
    ⟨by rw [hm]; linarith, by rw [hm]; linarith⟩ h3
  linarith
theorem exists_disc_around [T2Space S] (hman : ∀ x : S, IsManifoldPoint x) {Δ W : Set S}
    (hΔ : IsClosedDisc Δ) (hint : ∀ x ∈ discBd Δ, IsInteriorPoint x) (hW : IsOpen W)
    (hsub : discBd Δ ⊆ W) :
    ∃ Δ', IsClosedDisc Δ' ∧ Δ ⊆ Δ' \ discBd Δ' ∧ Δ' ⊆ Δ ∪ W := by
  classical
  obtain ⟨h, g, c⟩ := hΔ.exists_isChart
  let P : ℝ → S := fun θ => g (cis' θ)
  have hPc : Continuous P := c.gc.comp_continuous continuous_cis' fun θ => cis'_mem_closedBall θ
  have hPb : ∀ θ, P θ ∈ discBd Δ := fun θ => c.angleArc_subset θ θ ⟨θ, by simp, rfl⟩
  have hch : ∀ θ, ∃ U k l, BallChart 1 U k l ∧ U ⊆ W ∧ l 0 = P θ := fun θ =>
    (hint _ (hPb θ)).exists_ballChart hW (hsub (hPb θ)) one_pos
  choose U k l hc hUW hl0 using hch
  have hmemU : ∀ θ, P θ ∈ U θ := fun θ => by
    rw [← hl0 θ]
    exact (hc θ).gm (by simp)
  have hpi := Real.pi_pos
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := (0 : ℝ))
    (b := 2 * Real.pi)) (c := fun θ => P ⁻¹' U θ) (fun θ => (hc θ).isOpen.preimage hPc)
    fun θ _ => mem_iUnion.mpr ⟨θ, hmemU θ⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.pi / δ + 1)
  have hnpos : (0 : ℝ) < n := by
    have : 0 < Real.pi / δ := by positivity
    linarith
  set τ := Real.pi / n with hτ
  have hτ0 : 0 < τ := by positivity
  have hnτ : (n : ℝ) * τ = Real.pi := by
    rw [hτ]
    field_simp
  have hn1 : (1 : ℝ) ≤ n := by
    have : 0 < Real.pi / δ := by positivity
    linarith
  have hτπ : τ ≤ Real.pi := by nlinarith
  have hτδ : τ < δ := by
    rw [hτ, div_lt_iff₀ hnpos]
    have h1 : Real.pi / δ < n := by linarith
    rw [div_lt_iff₀ hδ] at h1
    linarith
  let E : ℕ → Set ℝ := fun j => Icc ((j : ℝ) * τ) (((j : ℝ) + 1) * τ)
  let A : ℕ → Set S := fun j => angleArc g ((j : ℝ) * τ) (((j : ℝ) + 1) * τ)
  have hAP : ∀ j, A j = P '' E j := fun _ => rfl
  let e₀ : ℕ → S := fun j => P ((j : ℝ) * τ)
  let e₁ : ℕ → S := fun j => P (((j : ℝ) + 1) * τ)
  let Ao : ℕ → Set S := fun j => A j \ {e₀ j, e₁ j}
  have hline : ∀ j, IsLineWithEnds (A j) (e₀ j) (e₁ j) := fun j =>
    c.isLine_angleArc' (by nlinarith) (by nlinarith)
  have hAb : ∀ j, A j ⊆ discBd Δ := fun j => c.angleArc_subset _ _
  have hAU : ∀ j : ℕ, j < 2 * n → ∃ θ, A j ⊆ U θ := fun j hj => by
    have hj' : (j : ℝ) + 1 ≤ 2 * n := by exact_mod_cast hj
    have hm : (j : ℝ) * τ ∈ Icc 0 (2 * Real.pi) :=
      ⟨by positivity, by nlinarith⟩
    obtain ⟨θ, hθ⟩ := hleb _ hm
    refine ⟨θ, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    refine hθ ?_
    rw [mem_ball, Real.dist_eq, abs_lt]
    constructor
    · linarith [hx.1]
    · linarith [hx.2]
  have hord : ∀ a b : ℕ, a ≤ b → (a : ℝ) * τ ≤ (b : ℝ) * τ := fun a b hab =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hτ0.le
  have htwo : (2 * (n : ℝ)) * τ = 2 * Real.pi := by rw [mul_assoc, hnτ]
  have hPne : ∀ {θ θ' : ℝ}, θ < θ' → θ' < θ + 2 * Real.pi → P θ ≠ P θ' := fun h1 h2 he =>
    cis'_ne_of_lt h1 h2 (c.injOn (cis'_mem_closedBall _) (cis'_mem_closedBall _) he)
  have hEb : ∀ j : ℕ, j < 2 * n → ∀ θ ∈ E j, 0 ≤ θ ∧ θ ≤ 2 * Real.pi := fun j hj θ hθ => by
    have h1 := hord (j + 1) (2 * n) hj
    push_cast at h1
    have h2 := hθ.2
    have h3 := hθ.1
    constructor
    · have : (0 : ℝ) ≤ (j : ℝ) * τ := by positivity
      linarith
    · linarith
  have hAo : ∀ j z, z ∈ Ao j → ∃ θ, (j : ℝ) * τ < θ ∧ θ < ((j : ℝ) + 1) * τ ∧ P θ = z := by
    rintro j _ ⟨⟨θ, hθ, rfl⟩, hne⟩
    refine ⟨θ, lt_of_le_of_ne hθ.1 fun he => hne (.inl ?_), lt_of_le_of_ne hθ.2 fun he => hne (.inr ?_),
      rfl⟩
    · show P θ = P _
      rw [he]
    · show P θ = P _
      rw [he]
  have hsep : ∀ j j' : ℕ, j < 2 * n → j' < 2 * n → j ≠ j' → Disjoint (A j) (Ao j') := by
    intro j j' hj hj' hne
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨θ, hθ, rfl⟩ hz
    obtain ⟨θ', h1, h2, h3⟩ := hAo j' _ hz
    obtain ⟨h4, h5⟩ := hEb j hj θ hθ
    have h6 := (hEb j' hj') θ' ⟨h1.le, h2.le⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h7 := hord (j + 1) j' hlt
      push_cast at h7
      have h8 := hθ.2
      have h9 := hord (j' + 1) (2 * n) hj'
      push_cast at h9
      exact hPne (by linarith) (by linarith) h3.symm
    · have h7 := hord (j' + 1) j hlt
      push_cast at h7
      have h8 := hθ.1
      refine hPne (θ := θ') (θ' := θ) (by linarith) ?_ h3
      have h9 : (0 : ℝ) ≤ (j' : ℝ) * τ := by positivity
      linarith
  have hsep2 : ∀ i i' : ℕ, i < n → i' < n → i ≠ i' → Disjoint (A (2 * i + 1)) (A (2 * i' + 1)) := by
    have key : ∀ i i' : ℕ, i < n → i < i' → i' < n → Disjoint (A (2 * i + 1)) (A (2 * i' + 1)) := by
      intro i i' hi hii hi'
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨θ, hθ, rfl⟩ ⟨θ', hθ', he⟩
      have h1 := hord (2 * i + 1 + 1 + 1) (2 * i' + 1) (by omega)
      have h2 := hord (2 * i' + 1 + 1) (2 * n) (by omega)
      have h3 := hord 0 (2 * i + 1) (by omega)
      have h4 := hθ.1
      have h5 := hθ.2
      have h6 := hθ'.1
      have h7 := hθ'.2
      push_cast at h1 h2 h3 h4 h5 h6 h7
      exact hPne (θ := θ) (θ' := θ') (by nlinarith) (by nlinarith) he.symm
    intro i i' hi hi' hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact key i i' hi h hi'
    · exact (key i' i hi' h hi).symm
  have pass1 : ∀ k : ℕ, k ≤ n → ∃ D, IsClosedDisc D ∧ Δ ⊆ D ∧ D ⊆ Δ ∪ W ∧
      (∀ i < k, Ao (2 * i) ⊆ D \ discBd D) ∧ ∀ z ∈ discBd Δ, (∀ i < k, z ∉ Ao (2 * i)) → z ∈ discBd D := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Δ, hΔ, Subset.rfl, subset_union_left, fun i hi => absurd hi (by omega), fun z hz _ => hz⟩
    | succ k ih =>
      intro hk
      obtain ⟨D, h1, h2, h3, h4, h5⟩ := ih (by omega)
      have hj : 2 * k < 2 * n := by omega
      obtain ⟨θ, hθ⟩ := hAU _ hj
      have hQ : A (2 * k) ⊆ discBd D := fun z hz => h5 z (hAb _ hz) fun i hi hz' =>
        Set.disjoint_left.mp (hsep (2 * k) (2 * i) hj (by omega) (by omega)) hz hz'
      obtain ⟨D', h6, h7, h8, h9, h10⟩ := exists_disc_add h1 (hline (2 * k)) hQ (hc θ) hW
        fun z hz => ⟨hθ hz, hsub (hAb _ hz)⟩
      refine ⟨D', h6, h2.trans h7, h8.trans (union_subset h3 subset_union_right), ?_, ?_⟩
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
        · exact (h4 i hi').trans (discInt_mono hman h1 h7)
        · exact h10
      · intro z hz hall
        exact h9 ⟨h5 z hz fun i hi => hall i (by omega), hall k (by omega)⟩
  obtain ⟨D₁, h1, h2, h3, h4, h5⟩ := pass1 n le_rfl
  have hodd : ∀ i < n, A (2 * i + 1) ⊆ discBd D₁ := fun i hi z hz => h5 z (hAb _ hz) fun i' hi' hz' =>
    Set.disjoint_left.mp (hsep (2 * i + 1) (2 * i') (by omega) (by omega) (by omega)) hz hz'
  have pass2 : ∀ k : ℕ, k ≤ n → ∃ D, IsClosedDisc D ∧ D₁ ⊆ D ∧ D ⊆ D₁ ∪ W ∧
      (∀ i < k, A (2 * i + 1) ⊆ D \ discBd D) ∧ ∀ i, k ≤ i → i < n → A (2 * i + 1) ⊆ discBd D := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨D₁, h1, Subset.rfl, subset_union_left, fun i hi => absurd hi (by omega),
        fun i _ hi => hodd i hi⟩
    | succ k ih =>
      intro hk
      obtain ⟨D, g1, g2, g3, g4, g5⟩ := ih (by omega)
      have hj : 2 * k + 1 < 2 * n := by omega
      obtain ⟨θ, hθ⟩ := hAU _ hj
      let M : Set S := ⋃ i ∈ {i | i < n ∧ i ≠ k}, A (2 * i + 1)
      have hMc : IsClosed M := by
        refine Set.Finite.isClosed_biUnion ((finite_lt_nat n).subset fun i hi => hi.1) fun i _ => ?_
        exact (isCompact_Icc.image hPc).isClosed
      have hN : IsOpen (W \ M) := hW.sdiff hMc
      obtain ⟨D', g6, g7, g8, g9, g10⟩ := exists_disc_add_wide g1 (hline (2 * k + 1))
        (g5 k le_rfl (by omega)) (hc θ) hN fun z hz => ⟨hθ hz, hsub (hAb _ hz), fun hzM => by
          obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hzM
          exact Set.disjoint_left.mp (hsep2 k i (by omega) hi.1 hi.2.symm) hz hzi⟩
      refine ⟨D', g6, g2.trans g7, g8.trans (union_subset g3 ?_), ?_, ?_⟩
      · exact (diff_subset).trans subset_union_right
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
        · exact (g4 i hi').trans (discInt_mono hman g1 g7)
        · exact g10
      · intro i hi hin z hz
        refine g9 ⟨g5 i (by omega) hin hz, fun hzN => hzN.2 ?_⟩
        exact mem_iUnion₂.mpr ⟨i, ⟨hin, by omega⟩, hz⟩
  obtain ⟨D₂, f1, f2, f3, f4, -⟩ := pass2 n le_rfl
  refine ⟨D₂, f1, ?_, f3.trans (union_subset h3 subset_union_right)⟩
  have hD₁D₂ : D₁ \ discBd D₁ ⊆ D₂ \ discBd D₂ := discInt_mono hman h1 f2
  intro x hx
  by_cases hxb : x ∈ discBd Δ
  · 
    have hxn : ‖h x‖ = 1 := mem_sphere_zero_iff_norm.mp (c.bd ▸ mem_image_of_mem h hxb)
    have hang : ∃ θ, 0 ≤ θ ∧ θ < 2 * Real.pi ∧ P θ = x := by
      have hcis : cis' (Complex.arg (h x)) = h x := by
        have := Complex.norm_mul_exp_arg_mul_I (h x)
        rw [hxn] at this
        simpa [cis'] using this
      have hgx : g (h x) = x := c.gh hx
      rcases le_or_gt 0 (Complex.arg (h x)) with h0 | h0
      · refine ⟨_, h0, ?_, by show g (cis' _) = x; rw [hcis, hgx]⟩
        linarith [Complex.arg_le_pi (h x)]
      · refine ⟨Complex.arg (h x) + 2 * Real.pi, by linarith [Complex.neg_pi_lt_arg (h x)], by
          linarith, ?_⟩
        show g (cis' _) = x
        rw [cis'_period, hcis, hgx]
    obtain ⟨θ, hθ0, hθ2, hPx⟩ := hang
    subst hPx
    have hdiv : 0 ≤ θ / τ := by positivity
    set j := ⌊θ / τ⌋₊ with hjdef
    have hj1 : (j : ℝ) * τ ≤ θ := by
      have := Nat.floor_le hdiv
      rwa [le_div_iff₀ hτ0] at this
    have hj2 : θ < ((j : ℝ) + 1) * τ := by
      have := Nat.lt_floor_add_one (θ / τ)
      rwa [div_lt_iff₀ hτ0] at this
    have hj3 : j < 2 * n := by
      have h7 : (j : ℝ) * τ < (2 * (n : ℝ)) * τ := by rw [htwo]; linarith
      have h8 : (j : ℝ) < 2 * (n : ℝ) := lt_of_mul_lt_mul_right h7 hτ0.le
      exact_mod_cast h8
    obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' j
    · by_cases he : (j : ℝ) * τ = θ
      · rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · have hn0 : 0 < n := by omega
          have hθz : θ = 0 := by
            rw [← he, hk]
            simp
          subst hθz
          have h7 : P 0 ∈ A (2 * (n - 1) + 1) := by
            refine ⟨2 * Real.pi, ⟨?_, ?_⟩, ?_⟩
            · calc ((2 * (n - 1) + 1 : ℕ) : ℝ) * τ ≤ ((2 * n : ℕ) : ℝ) * τ := hord _ _ (by omega)
                _ = 2 * Real.pi := by
                  push_cast
                  exact htwo
            · have h8 : ((2 * (n - 1) + 1 : ℕ) : ℝ) + 1 = 2 * (n : ℝ) := by
                have : 2 * (n - 1) + 1 + 1 = 2 * n := by omega
                exact_mod_cast this
              rw [h8, htwo]
            · show g (cis' _) = g (cis' 0)
              have := cis'_period 0
              rw [zero_add] at this
              rw [this]
          exact f4 (n - 1) (by omega) h7
        · have h7 : P θ ∈ A (2 * (k - 1) + 1) := by
            refine ⟨θ, ⟨?_, ?_⟩, rfl⟩
            · have := hord (2 * (k - 1) + 1) j (by omega)
              linarith
            · have h8 : ((2 * (k - 1) + 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by
                have : 2 * (k - 1) + 1 + 1 = j := by omega
                exact_mod_cast this
              rw [h8]
              exact he.symm.le
          exact f4 (k - 1) (by omega) h7
      · have hlt : (j : ℝ) * τ < θ := lt_of_le_of_ne hj1 he
        have h7 : P θ ∈ Ao (2 * k) := by
          rw [← hk]
          refine ⟨⟨θ, ⟨hj1, hj2.le⟩, rfl⟩, ?_⟩
          rintro (h8 | h8)
          · exact hPne (θ := (j : ℝ) * τ) (θ' := θ) hlt (by nlinarith) h8.symm
          · exact hPne (θ := θ) (θ' := ((j : ℝ) + 1) * τ) hj2 (by nlinarith) h8
        exact hD₁D₂ (h4 k (by omega) h7)
    · exact f4 k (by omega) (hk ▸ ⟨θ, ⟨hj1, hj2.le⟩, rfl⟩)
  · have h6 : x ∈ Δ \ discBd Δ := ⟨hx, hxb⟩
    exact hD₁D₂ (discInt_mono hman hΔ h2 h6)
theorem exists_circle_sphere : ∃ o : Circle ≃ₜ sphere (0 : ℂ) 1, ∀ w : Circle, (o w).1 = w := by
  have hemb : IsEmbedding fun w : Circle => (w : ℂ) := IsEmbedding.subtypeVal
  have hr : range (fun w : Circle => (w : ℂ)) = sphere 0 1 := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      exact mem_sphere_zero_iff_norm.mpr (Circle.norm_coe w)
    · intro hz
      exact ⟨⟨z, by simpa [Submonoid.unitSphere] using hz⟩, rfl⟩
  refine ⟨hemb.toHomeomorph.trans (Homeomorph.setCongr hr), fun w => rfl⟩
theorem exists_disc_collar [T2Space S] {Δ Δ' : Set S} (hΔ : IsClosedDisc Δ) (hΔ' : IsClosedDisc Δ')
    (hin : Δ ⊆ Δ' \ discBd Δ') (p : Circle ≃ₜ discBd Δ) :
    ∃ (c : ℂ → S) (c' : S → ℂ), ContinuousOn c (closedBall 0 2) ∧ ContinuousOn c' Δ' ∧
      MapsTo c (closedBall 0 2) Δ' ∧ MapsTo c' Δ' (closedBall 0 2) ∧
      LeftInvOn c' c (closedBall 0 2) ∧ RightInvOn c' c Δ' ∧ c '' closedBall 0 1 = Δ ∧
      c '' sphere 0 2 = discBd Δ' ∧ ∀ w : Circle, c w = (p w).1 := by
  classical
  obtain ⟨h', g', cD⟩ := hΔ'.exists_isChart
  have hsubD : Δ ⊆ Δ' := fun x hx => (hin hx).1
  have hbdΔ : discBd Δ ⊆ Δ := discBd_subset Δ
  have hg'h : LeftInvOn g' h' Δ := cD.gh.mono hsubD
  have hcont₁ : ContinuousOn g' (h' '' Δ) := cD.gc.mono (cD.image_subset hsubD)
  obtain ⟨hE, hEb⟩ := hΔ.image (cD.hc.mono hsubD) hcont₁ hg'h
  have hFo : Nonempty (Circle ≃ₜ h' '' discBd Δ) := hEb ▸ hE.isOArc_discBd
  have hEeq : h' '' Δ = closedInner (h' '' discBd Δ) := eq_closedInner_of_discBd hFo hE hEb
  obtain ⟨r, hr⟩ := exists_homeomorph_image (cD.hc.mono (hbdΔ.trans hsubD))
    (cD.gc.mono (cD.image_subset (hbdΔ.trans hsubD))) (hg'h.mono hbdΔ)
  obtain ⟨o, ho⟩ := exists_circle_sphere
  obtain ⟨h₀, k₀, m₀, hv₀⟩ := exists_bdMatch ((o.symm.trans p).trans r)
  have hoS : Nonempty (Circle ≃ₜ sphere (0 : ℂ) 1) := ⟨o⟩
  obtain ⟨Ψ, hΨ, hΨi⟩ := exists_plane_homeomorph hoS hFo m₀
  rw [closedInner_sphere, ← hEeq] at hΨi
  have hh₀ : ∀ w : Circle, h₀ w = h' (p w).1 := fun w => by
    have h1 := hv₀ (o w)
    rw [ho w] at h1
    rw [h1]
    simp [hr]
  obtain ⟨hd₂, hd₂b⟩ := isClosedDisc_closedBall.1.image (f := Ψ.symm) (f' := Ψ)
    Ψ.symm.continuous.continuousOn Ψ.continuous.continuousOn fun z _ => Ψ.apply_symm_apply z
  rw [isClosedDisc_closedBall.2] at hd₂b
  have hF₂ : Nonempty (Circle ≃ₜ Ψ.symm '' sphere (0 : ℂ) 1) := hd₂b ▸ hd₂.isOArc_discBd
  have hcl₂ := image_closedBall_of_homeomorph Ψ.symm hF₂ rfl
  have hin₂ : closedBall (0 : ℂ) 1 ⊆ inner (Ψ.symm '' sphere (0 : ℂ) 1) := fun z hz => by
    have h1 : Ψ z ∈ h' '' Δ := hΨi ▸ mem_image_of_mem Ψ hz
    obtain ⟨x, hx, hxe⟩ := h1
    have h2 : x ∈ discInt Δ' := hin hx
    rw [cD.discInt_eq] at h2
    obtain ⟨u, hu, rfl⟩ := h2
    rw [cD.hg (ball_subset_closedBall hu)] at hxe
    have h3 : ‖Ψ z‖ < 1 := by
      rw [← hxe]
      exact mem_ball_zero_iff.mp hu
    have h4 : z ∈ closedInner (Ψ.symm '' sphere (0 : ℂ) 1) := by
      rw [← hcl₂]
      exact ⟨Ψ z, mem_ball_zero_iff.mpr h3 |> ball_subset_closedBall, Ψ.symm_apply_apply z⟩
    rcases h4 with h4 | ⟨w, hw, rfl⟩
    · exact h4
    · rw [Ψ.apply_symm_apply] at h3
      rw [mem_sphere_zero_iff_norm] at hw
      linarith
  obtain ⟨φ₂⟩ := id hF₂
  obtain ⟨Θ, Θ', m, hid, hsph⟩ := exists_annulus φ₂ hin₂
  rw [← hcl₂] at m
  have hΘb : ∀ z ∈ closedBall (0 : ℂ) 2, Ψ (Θ z) ∈ closedBall (0 : ℂ) 1 := fun z hz => by
    obtain ⟨y, hy, he⟩ := m.1 hz
    rw [← he, Ψ.apply_symm_apply]
    exact hy
  have hb₁₂ : closedBall (0 : ℂ) 1 ⊆ closedBall 0 2 := closedBall_subset_closedBall (by norm_num)
  have hc₁ : ContinuousOn (fun z => Ψ (Θ z)) (closedBall 0 2) :=
    Ψ.continuous.comp_continuousOn m.2.2.2.2.1
  refine ⟨fun z => g' (Ψ (Θ z)), fun x => Θ' (Ψ.symm (h' x)), cD.gc.comp hc₁ hΘb, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · refine m.2.2.2.2.2.comp (Ψ.symm.continuous.comp_continuousOn cD.hc) ?_
    exact fun x hx => mem_image_of_mem _ (cD.hm hx)
  · exact fun z hz => cD.gm (hΘb z hz)
  · exact fun x hx => m.2.1 (mem_image_of_mem _ (cD.hm hx))
  · intro z hz
    show Θ' (Ψ.symm (h' (g' (Ψ (Θ z))))) = z
    rw [cD.hg (hΘb z hz), Ψ.symm_apply_apply]
    exact m.2.2.1 hz
  · intro x hx
    show g' (Ψ (Θ (Θ' (Ψ.symm (h' x))))) = x
    have h1 : Ψ.symm (h' x) ∈ Ψ.symm '' closedBall 0 1 := mem_image_of_mem _ (cD.hm hx)
    have h2 : Θ (Θ' (Ψ.symm (h' x))) = Ψ.symm (h' x) := m.2.2.2.1 h1
    rw [h2, Ψ.apply_symm_apply]
    exact cD.gh hx
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      have h1 : Θ z = z := hid hz
      show g' (Ψ (Θ z)) ∈ Δ
      rw [h1]
      obtain ⟨y, hy, he⟩ : Ψ z ∈ h' '' Δ := hΨi ▸ mem_image_of_mem Ψ hz
      rw [← he, hg'h hy]
      exact hy
    · intro hx
      obtain ⟨z, hz, he⟩ : h' x ∈ Ψ '' closedBall 0 1 := hΨi ▸ mem_image_of_mem h' hx
      refine ⟨z, hz, ?_⟩
      show g' (Ψ (Θ z)) = x
      rw [hid hz]
      show g' (Ψ z) = x
      rw [he]
      exact hg'h hx
  · rw [← cD.g_sphere]
    have h1 : (fun z => Ψ (Θ z)) '' sphere 0 2 = sphere 0 1 := by
      have : (fun z => Ψ (Θ z)) '' sphere 0 2 = Ψ '' (Θ '' sphere 0 2) := by
        rw [image_image]
      rw [this, hsph, image_image]
      simp
    rw [← h1, image_image]
  · intro w
    have hw : (w : ℂ) ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.mpr (Circle.norm_coe w)
    have hw' : (w : ℂ) ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hw
    show g' (Ψ (Θ w)) = _
    rw [hid hw']
    show g' (Ψ w) = _
    rw [hΨ hw, hh₀, cD.gh (hsubD (hbdΔ (p w).2))]
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric
universe u
variable {S : Type u} [TopologicalSpace S]
abbrev DiscType : Type := closedBall (0 : ℂ) 1
def pasteRel (b : ℂ → S) (a a' : S ⊕ DiscType) : Prop :=
  a = a' ∨ (∃ z : DiscType, z.1 ∈ sphere (0 : ℂ) 1 ∧ a = .inl (b z) ∧ a' = .inr z) ∨
    (∃ z : DiscType, z.1 ∈ sphere (0 : ℂ) 1 ∧ a = .inr z ∧ a' = .inl (b z))
def pasteSetoid {b : ℂ → S} (hb : InjOn b (sphere (0 : ℂ) 1)) : Setoid (S ⊕ DiscType) where
  r := pasteRel b
  iseqv :=
    { refl := fun _ => .inl rfl
      symm := by
        rintro a a' (rfl | ⟨z, hz, rfl, rfl⟩ | ⟨z, hz, rfl, rfl⟩)
        · exact .inl rfl
        · exact .inr (.inr ⟨z, hz, rfl, rfl⟩)
        · exact .inr (.inl ⟨z, hz, rfl, rfl⟩)
      trans := by
        rintro a a' a'' (rfl | ⟨z, hz, rfl, rfl⟩ | ⟨z, hz, rfl, rfl⟩) h'
        · exact h'
        · obtain rfl | ⟨w, hw, h1, rfl⟩ | ⟨w, hw, h1, rfl⟩ := h'
          · exact .inr (.inl ⟨z, hz, rfl, rfl⟩)
          · exact absurd h1 (by simp)
          · have : z = w := Sum.inr.inj h1
            subst this
            exact .inl rfl
        · obtain rfl | ⟨w, hw, h1, rfl⟩ | ⟨w, hw, h1, rfl⟩ := h'
          · exact .inr (.inr ⟨z, hz, rfl, rfl⟩)
          · have : z = w := Subtype.ext (hb hz hw (Sum.inl.inj h1))
            subst this
            exact .inl rfl
          · exact absurd h1 (by simp) }
def Pasted {b : ℂ → S} (hb : InjOn b (sphere (0 : ℂ) 1)) : Type u := Quotient (pasteSetoid hb)
instance {b : ℂ → S} (hb : InjOn b (sphere (0 : ℂ) 1)) : TopologicalSpace (Pasted hb) :=
  inferInstanceAs (TopologicalSpace (Quotient (pasteSetoid hb)))
variable {b : ℂ → S} (hb : InjOn b (sphere (0 : ℂ) 1))
def Pasted.ι : S → Pasted hb := fun s => Quotient.mk (pasteSetoid hb) (.inl s)
def Pasted.δ : DiscType → Pasted hb := fun z => Quotient.mk (pasteSetoid hb) (.inr z)
omit [TopologicalSpace S] in
theorem Pasted.ι_eq_ι {s s' : S} : Pasted.ι hb s = Pasted.ι hb s' ↔ s = s' := by
  constructor
  · intro h
    obtain h | ⟨z, -, -, h⟩ | ⟨z, -, h, -⟩ := Quotient.exact h
    · exact Sum.inl.inj h
    · exact absurd h (by simp)
    · exact absurd h (by simp)
  · rintro rfl
    rfl
omit [TopologicalSpace S] in
theorem Pasted.δ_eq_δ {z z' : DiscType} : Pasted.δ hb z = Pasted.δ hb z' ↔ z = z' := by
  constructor
  · intro h
    obtain h | ⟨w, -, h, -⟩ | ⟨w, -, -, h⟩ := Quotient.exact h
    · exact Sum.inr.inj h
    · exact absurd h (by simp)
    · exact absurd h (by simp)
  · rintro rfl
    rfl
omit [TopologicalSpace S] in
theorem Pasted.ι_eq_δ {s : S} {z : DiscType} :
    Pasted.ι hb s = Pasted.δ hb z ↔ z.1 ∈ sphere (0 : ℂ) 1 ∧ s = b z := by
  constructor
  · intro h
    obtain h | ⟨w, hw, h1, h2⟩ | ⟨w, -, h, -⟩ := Quotient.exact h
    · exact absurd h (by simp)
    · have h3 : w = z := (Sum.inr.inj h2).symm
      subst h3
      exact ⟨hw, Sum.inl.inj h1⟩
    · exact absurd h (by simp)
  · rintro ⟨hz, rfl⟩
    exact Quotient.sound (.inr (.inl ⟨z, hz, rfl, rfl⟩))
omit [TopologicalSpace S] in
theorem Pasted.surj (p : Pasted hb) : (∃ s, p = Pasted.ι hb s) ∨ ∃ z, p = Pasted.δ hb z := by
  obtain ⟨a | a, rfl⟩ := Quotient.exists_rep p
  · exact .inl ⟨a, rfl⟩
  · exact .inr ⟨a, rfl⟩
theorem Pasted.continuous_ι : Continuous (Pasted.ι hb) :=
  continuous_quotient_mk'.comp continuous_inl
theorem Pasted.continuous_δ : Continuous (Pasted.δ hb) :=
  continuous_quotient_mk'.comp continuous_inr
theorem Pasted.isOpen_iff {W : Set (Pasted hb)} :
    IsOpen W ↔ IsOpen (Pasted.ι hb ⁻¹' W) ∧ IsOpen (Pasted.δ hb ⁻¹' W) := by
  refine (isQuotientMap_quotient_mk' (s := pasteSetoid hb)).isOpen_preimage.symm.trans ?_
  rw [isOpen_sum_iff]
  rfl
instance [CompactSpace S] : CompactSpace (Pasted hb) :=
  inferInstanceAs (CompactSpace (Quotient (pasteSetoid hb)))
theorem Pasted.t2Space [CompactSpace S] [T2Space S] (hbc : ContinuousOn b (sphere (0 : ℂ) 1)) :
    T2Space (Pasted hb) := by
  have : CompactSpace DiscType := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  refine t2Space_quotient_of_isClosed (pasteSetoid hb) ?_
  let T : Set DiscType := Subtype.val ⁻¹' sphere (0 : ℂ) 1
  have hT : IsCompact T :=
    (isClosed_sphere.preimage continuous_subtype_val).isCompact
  have hbT : ContinuousOn (fun z : DiscType => (Sum.inl (b z) : S ⊕ DiscType)) T :=
    continuous_inl.comp_continuousOn (hbc.comp continuous_subtype_val.continuousOn fun _ h => h)
  have hG : IsCompact ((fun z : DiscType => ((Sum.inl (b z) : S ⊕ DiscType),
      (Sum.inr z : S ⊕ DiscType))) '' T) :=
    hT.image_of_continuousOn (hbT.prodMk continuous_inr.continuousOn)
  have hG' := hG.image continuous_swap
  have hrel : {p : (S ⊕ DiscType) × (S ⊕ DiscType) | (pasteSetoid hb) p.1 p.2} =
      diagonal _ ∪ ((fun z : DiscType => ((Sum.inl (b z) : S ⊕ DiscType),
      (Sum.inr z : S ⊕ DiscType))) '' T ∪
      Prod.swap '' ((fun z : DiscType => ((Sum.inl (b z) : S ⊕ DiscType),
      (Sum.inr z : S ⊕ DiscType))) '' T)) := by
    ext ⟨a, a'⟩
    constructor
    · rintro (h | ⟨z, hz, h1, h2⟩ | ⟨z, hz, h1, h2⟩)
      · exact .inl h
      · exact .inr (.inl ⟨z, hz, Prod.ext h1.symm h2.symm⟩)
      · exact .inr (.inr ⟨_, ⟨z, hz, rfl⟩, Prod.ext h1.symm h2.symm⟩)
    · rintro (h | ⟨z, hz, he⟩ | ⟨_, ⟨z, hz, rfl⟩, he⟩)
      · exact .inl h
      · simp only [Prod.mk.injEq] at he
        exact .inr (.inl ⟨z, hz, he.1.symm, he.2.symm⟩)
      · simp only [Prod.swap_prod_mk, Prod.mk.injEq] at he
        exact .inr (.inr ⟨z, hz, he.1.symm, he.2.symm⟩)
  rw [hrel]
  exact isClosed_diagonal.union (hG.isClosed.union hG'.isClosed)
noncomputable def Pasted.δ' (s₀ : S) : ℂ → Pasted hb := fun z =>
  open Classical in if h : z ∈ closedBall (0 : ℂ) 1 then Pasted.δ hb ⟨z, h⟩ else Pasted.ι hb s₀
omit [TopologicalSpace S] in
theorem Pasted.δ'_of_mem (s₀ : S) {z : ℂ} (h : z ∈ closedBall (0 : ℂ) 1) :
    Pasted.δ' hb s₀ z = Pasted.δ hb ⟨z, h⟩ := by
  simp [Pasted.δ', h]
theorem Pasted.continuousOn_δ' (s₀ : S) : ContinuousOn (Pasted.δ' hb s₀) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : (closedBall (0 : ℂ) 1).domRestrict (Pasted.δ' hb s₀) = Pasted.δ hb :=
    funext fun z => Pasted.δ'_of_mem hb s₀ z.2
  rw [this]
  exact Pasted.continuous_δ hb
omit [TopologicalSpace S] in
theorem Pasted.injOn_δ' (s₀ : S) : InjOn (Pasted.δ' hb s₀) (closedBall 0 1) := by
  intro z hz w hw he
  rw [Pasted.δ'_of_mem hb s₀ hz, Pasted.δ'_of_mem hb s₀ hw, Pasted.δ_eq_δ] at he
  exact congrArg Subtype.val he
theorem Pasted.isInteriorPoint_δ [CompactSpace S] [T2Space S]
    (hbc : ContinuousOn b (sphere (0 : ℂ) 1)) (s₀ : S) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    IsInteriorPoint (Pasted.δ' hb s₀ z) := by
  have := Pasted.t2Space hb hbc
  refine isInteriorPoint_of_injOn (isCompact_closedBall 0 1) (Pasted.continuousOn_δ' hb s₀)
    (Pasted.injOn_δ' hb s₀) ball_subset_closedBall isOpen_ball ?_ hz
  rw [Pasted.isOpen_iff]
  constructor
  · convert isOpen_empty
    rw [eq_empty_iff_forall_notMem]
    rintro s ⟨w, hw, he⟩
    rw [Pasted.δ'_of_mem hb s₀ (ball_subset_closedBall hw), eq_comm, Pasted.ι_eq_δ] at he
    have h1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp he.1
    have h2 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    linarith
  · have : Pasted.δ hb ⁻¹' (Pasted.δ' hb s₀ '' ball 0 1) = Subtype.val ⁻¹' ball (0 : ℂ) 1 := by
      ext w
      constructor
      · rintro ⟨v, hv, he⟩
        rw [Pasted.δ'_of_mem hb s₀ (ball_subset_closedBall hv), Pasted.δ_eq_δ] at he
        show w.1 ∈ ball (0 : ℂ) 1
        rw [← he]
        exact hv
      · intro hw
        exact ⟨w.1, hw, by rw [Pasted.δ'_of_mem hb s₀ w.2]⟩
    rw [this]
    exact isOpen_ball.preimage continuous_subtype_val
theorem Pasted.isOpenEmbedding_compl [CompactSpace S] [T2Space S]
    (hbc : ContinuousOn b (sphere (0 : ℂ) 1)) :
    IsOpenEmbedding (fun s : ((b '' sphere (0 : ℂ) 1)ᶜ : Set S) => Pasted.ι hb s.1) := by
  have := Pasted.t2Space hb hbc
  have hCc : IsClosed (b '' sphere (0 : ℂ) 1) :=
    ((isCompact_sphere _ _).image_of_continuousOn hbc).isClosed
  have hemb : IsEmbedding (Pasted.ι hb) :=
    ((Pasted.continuous_ι hb).isClosedEmbedding
      fun _ _ h => (Pasted.ι_eq_ι hb).mp h).isEmbedding
  refine ⟨hemb.comp IsEmbedding.subtypeVal, ?_⟩
  have hsub : range (fun s : ((b '' sphere (0 : ℂ) 1)ᶜ : Set S) => Pasted.ι hb s.1) =
      Pasted.ι hb '' (b '' sphere (0 : ℂ) 1)ᶜ := by
    ext p
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s.1, s.2, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨s, hs⟩, rfl⟩
  rw [hsub, Pasted.isOpen_iff]
  constructor
  · rw [preimage_image_eq _ fun _ _ h => (Pasted.ι_eq_ι hb).mp h]
    exact hCc.isOpen_compl
  · convert isOpen_empty
    rw [eq_empty_iff_forall_notMem]
    rintro z ⟨s, hs, he⟩
    obtain ⟨hz, rfl⟩ := (Pasted.ι_eq_δ hb).mp he
    exact hs ⟨z.1, hz, rfl⟩
theorem Pasted.isInteriorPoint_ι [CompactSpace S] [T2Space S]
    (hbc : ContinuousOn b (sphere (0 : ℂ) 1)) {b' : S → ℂ}
    (hb'c : ContinuousOn b' (b '' sphere (0 : ℂ) 1))
    (hb'l : LeftInvOn b' b (sphere (0 : ℂ) 1))
    (hC : b '' sphere (0 : ℂ) 1 ∈ componentsIn (bd S)) (hman : ∀ x : S, IsManifoldPoint x)
    {s : S} (hs : s ∈ b '' sphere (0 : ℂ) 1) : IsInteriorPoint (Pasted.ι hb s) := by
  have := Pasted.t2Space hb hbc
  set C := b '' sphere (0 : ℂ) 1 with hCdef
  have hCbd : C ⊆ bd S := by
    obtain ⟨c, hc, hce⟩ := hC
    rw [← hce]
    exact connectedComponentIn_subset _ _
  have hCcomp : C = connectedComponentIn (bd S) s := by
    obtain ⟨c, hc, hce⟩ := hC
    rw [← hce] at hs ⊢
    exact connectedComponentIn_eq hs
  obtain ⟨U, O, j, k, hU, hO, hsU, hj, hk, hm, hk', hl, hr⟩ := (hman s).exists_chart
  have hre0 : ∀ y ∈ U, y ∈ bd S → (j y).re = 0 := fun y hy hyb =>
    le_antisymm (not_lt.mp fun h => hyb (isInteriorPoint_of_chart hU hO hj hk hm hk' hl hr hy h))
      (hm hy).2
  have hjs : j s = ((j s).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hre0 s hsU (hCbd hs)]
  set y₀ := (j s).im with hy₀
  obtain ⟨ρ', hρ', hball⟩ := Metric.isOpen_iff.mp hO _ (hm hsU).1
  obtain ⟨ρ, hρ, hρρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ 2 * ρ < ρ' := ⟨ρ' / 3, by positivity, by linarith⟩
  let Rq : Set ℂ := Icc 0 ρ ×ℂ Icc (y₀ - ρ) (y₀ + ρ)
  have hRq : Rq ⊆ O ∩ halfPlane := by
    rintro z ⟨h1, h2⟩
    refine ⟨hball ?_, h1.1⟩
    rw [mem_ball, dist_eq_norm]
    have h3 : (z - j s).re = z.re := by simp [hre0 s hsU (hCbd hs)]
    have h4 : (z - j s).im = z.im - y₀ := by simp [hy₀]
    calc ‖z - j s‖ ≤ |(z - j s).re| + |(z - j s).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ ρ + ρ := by
        rw [h3, h4, abs_of_nonneg h1.1]
        exact add_le_add h1.2 (abs_le.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩)
      _ < ρ' := by linarith
  let line : ℝ → ℂ := fun y => (y : ℂ) * Complex.I
  have hline : ∀ y ∈ Icc (y₀ - ρ) (y₀ + ρ), line y ∈ Rq := fun y hy => by
    refine ⟨?_, ?_⟩ <;> simp [line, hρ.le, hy.1, hy.2]
  have hside : k '' (line '' Icc (y₀ - ρ) (y₀ + ρ)) ⊆ C := by
    rw [hCcomp]
    have hpre : IsPreconnected (k '' (line '' Icc (y₀ - ρ) (y₀ + ρ))) := by
      refine (isPreconnected_Icc.image line (by fun_prop)).image k ?_
      refine hk.mono ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hRq (hline y hy)
    refine hpre.subset_connectedComponentIn ⟨line y₀, ⟨y₀, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩ ?_
    · have : line y₀ = j s := hjs.symm
      rw [this, hl hsU]
    · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ hint
      refine not_isInteriorPoint_of_chart (O := O) hU hj hm hl.injOn (hk' (hRq (hline y hy))) ?_ hint
      rw [hr (hRq (hline y hy))]
      simp [line]
  let I₀ : Set ℝ := Icc (y₀ - ρ) (y₀ + ρ)
  let u : ℝ → ℂ := fun y => b' (k (line y))
  have hkC : ∀ y ∈ I₀, k (line y) ∈ C := fun y hy => hside ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  have hu : ∀ y ∈ I₀, u y ∈ sphere (0 : ℂ) 1 ∧ b (u y) = k (line y) := fun y hy => by
    obtain ⟨z, hz, he⟩ := hkC y hy
    have : u y = z := by
      show b' (k (line y)) = z
      rw [← he, hb'l hz]
    rw [this]
    exact ⟨hz, he⟩
  have hkl : ContinuousOn (fun y => k (line y)) I₀ :=
    hk.comp (by fun_prop) fun y hy => hRq (hline y hy)
  have huc : ContinuousOn u I₀ := hb'c.comp hkl hkC
  have hunorm : ∀ y ∈ I₀, ‖u y‖ = 1 := fun y hy => mem_sphere_zero_iff_norm.mp (hu y hy).1
  let P : ℂ → ℂ := fun z => ((ρ * z.re : ℝ) : ℂ) + (z.im : ℂ) * Complex.I
  have hPre : ∀ z, (P z).re = ρ * z.re := fun z => by simp [P]
  have hPim : ∀ z, (P z).im = z.im := fun z => by simp [P]
  have hPc : Continuous P := by fun_prop
  let A : ℂ → Pasted hb := fun z => Pasted.ι hb (k (P z))
  let E : ℂ → ℂ := fun z => (((1 + z.re / 2 : ℝ) : ℂ)) * u z.im
  let B : ℂ → Pasted hb := fun z => Pasted.δ' hb s (E z)
  let Ψ : ℂ → Pasted hb := fun z => if 0 ≤ z.re then A z else B z
  let Rp : Set ℂ := Icc 0 1 ×ℂ I₀
  let Rn : Set ℂ := Icc (-1) 0 ×ℂ I₀
  let R : Set ℂ := Icc (-1) 1 ×ℂ I₀
  have hRcover : R = Rp ∪ Rn := by
    ext z
    simp only [R, Rp, Rn, mem_union, Complex.mem_reProdIm, mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases le_total 0 z.re with h | h
      · exact .inl ⟨⟨h, h2⟩, h3⟩
      · exact .inr ⟨⟨h1, h⟩, h3⟩
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨⟨by linarith, h2⟩, h3⟩
      · exact ⟨⟨h1, by linarith⟩, h3⟩
  have hPR : ∀ z ∈ Rp, P z ∈ Rq := fun z hz => by
    obtain ⟨h1, h2⟩ := hz
    refine Complex.mem_reProdIm.mpr ⟨?_, ?_⟩
    · rw [hPre]
      exact ⟨mul_nonneg hρ.le h1.1, by nlinarith [h1.2]⟩
    · rw [hPim]
      exact h2
  have hEnorm : ∀ z, z.im ∈ I₀ → z.re ∈ Icc (-1 : ℝ) 1 → ‖E z‖ = 1 + z.re / 2 := fun z h1 h2 => by
    simp only [E, norm_mul, Complex.norm_real, hunorm _ h1, mul_one, Real.norm_eq_abs]
    exact abs_of_nonneg (by linarith [h2.1])
  have hEball : ∀ z ∈ Rn, E z ∈ closedBall (0 : ℂ) 1 := fun z hz => by
    obtain ⟨h1, h2⟩ := hz
    rw [mem_closedBall_zero_iff, hEnorm z h2 ⟨h1.1, by linarith [h1.2]⟩]
    linarith [h1.2]
  have hAB : ∀ z ∈ Rn, z.re = 0 → A z = B z := fun z hz h0 => by
    have hP : P z = line z.im := by simp [P, h0, line]
    have hE : E z = u z.im := by simp [E, h0]
    show Pasted.ι hb (k (P z)) = Pasted.δ' hb s (E z)
    rw [Pasted.δ'_of_mem hb s (hEball z hz), Pasted.ι_eq_δ, hP]
    have h2 := hu z.im hz.2
    refine ⟨?_, ?_⟩
    · show E z ∈ _
      rw [hE]
      exact h2.1
    · show k (line z.im) = b (E z)
      rw [hE, h2.2]
  have hΨp : EqOn Ψ A Rp := fun z hz => if_pos hz.1.1
  have hΨn : EqOn Ψ B Rn := fun z hz => by
    show (if 0 ≤ z.re then A z else B z) = B z
    split_ifs with h
    · exact hAB z hz (le_antisymm hz.1.2 h)
    · rfl
  have hAc : ContinuousOn A Rp :=
    (Pasted.continuous_ι hb).comp_continuousOn
      (hk.comp hPc.continuousOn fun z hz => hRq (hPR z hz))
  have hEc : ContinuousOn E Rn := by
    refine ContinuousOn.mul (by fun_prop) ?_
    exact huc.comp (by fun_prop) fun z hz => hz.2
  have hBc : ContinuousOn B Rn := (Pasted.continuousOn_δ' hb s).comp hEc hEball
  have hclosedp : IsClosed Rp :=
    (isClosed_Icc.preimage Complex.continuous_re).inter (isClosed_Icc.preimage Complex.continuous_im)
  have hclosedn : IsClosed Rn :=
    (isClosed_Icc.preimage Complex.continuous_re).inter (isClosed_Icc.preimage Complex.continuous_im)
  have hΨc : ContinuousOn Ψ R := by
    rw [hRcover]
    exact (hAc.congr hΨp).union_of_isClosed (hBc.congr hΨn) hclosedp hclosedn
  have hRcomp : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  have hmemR : ∀ z ∈ R, 0 ≤ z.re → z ∈ Rp := fun z hz h => ⟨⟨h, hz.1.2⟩, hz.2⟩
  have hmemR' : ∀ z ∈ R, z.re < 0 → z ∈ Rn := fun z hz h => ⟨⟨hz.1.1, h.le⟩, hz.2⟩
  have hPeq : ∀ z w, P z = P w → z = w := fun z w h => by
    apply Complex.ext
    · have := congrArg Complex.re h
      rw [hPre, hPre] at this
      exact mul_left_cancel₀ hρ.ne' this
    · have := congrArg Complex.im h
      rwa [hPim, hPim] at this
  have hk_inj : ∀ z ∈ Rq, ∀ w ∈ Rq, k z = k w → z = w := fun z hz w hw h => by
    rw [← hr (hRq hz), h, hr (hRq hw)]
  have hne : ∀ z ∈ R, z.re < 0 → ∀ t, Pasted.ι hb t ≠ B z := fun z hz h t he => by
    show False
    have hm := hEball z (hmemR' z hz h)
    have he' : Pasted.ι hb t = Pasted.δ' hb s (E z) := he
    rw [Pasted.δ'_of_mem hb s hm, Pasted.ι_eq_δ] at he'
    have h1 : ‖E z‖ = 1 := mem_sphere_zero_iff_norm.mp he'.1
    rw [hEnorm z hz.2 ⟨hz.1.1, hz.1.2⟩] at h1
    linarith
  have hinj : InjOn Ψ R := by
    intro z hz w hw he
    by_cases h1 : 0 ≤ z.re <;> by_cases h2 : 0 ≤ w.re
    · rw [hΨp (hmemR z hz h1), hΨp (hmemR w hw h2)] at he
      exact hPeq z w (hk_inj _ (hPR _ (hmemR z hz h1)) _ (hPR _ (hmemR w hw h2))
        ((Pasted.ι_eq_ι hb).mp he))
    · rw [hΨp (hmemR z hz h1), hΨn (hmemR' w hw (not_le.mp h2))] at he
      exact absurd he (hne w hw (not_le.mp h2) _)
    · rw [hΨn (hmemR' z hz (not_le.mp h1)), hΨp (hmemR w hw h2)] at he
      exact absurd he.symm (hne z hz (not_le.mp h1) _)
    · have hz' := hmemR' z hz (not_le.mp h1)
      have hw' := hmemR' w hw (not_le.mp h2)
      rw [hΨn hz', hΨn hw'] at he
      have hEE : E z = E w := Pasted.injOn_δ' hb s (hEball z hz') (hEball w hw') he
      have hn := congrArg norm hEE
      rw [hEnorm z hz.2 hz.1, hEnorm w hw.2 hw.1] at hn
      have hre : z.re = w.re := by linarith
      have huu : u z.im = u w.im := by
        have h3 : ((1 + z.re / 2 : ℝ) : ℂ) ≠ 0 := by
          have : (1 + z.re / 2 : ℝ) ≠ 0 := by linarith [hz.1.1]
          exact_mod_cast this
        have h4 : ((1 + z.re / 2 : ℝ) : ℂ) * u z.im = ((1 + z.re / 2 : ℝ) : ℂ) * u w.im := by
          have : E w = ((1 + z.re / 2 : ℝ) : ℂ) * u w.im := by simp only [E, hre]
          rw [← this]
          exact hEE
        exact mul_left_cancel₀ h3 h4
      have hk2 : k (line z.im) = k (line w.im) := by
        rw [← (hu _ hz.2).2, ← (hu _ hw.2).2, huu]
      have := hk_inj _ (hline _ hz.2) _ (hline _ hw.2) hk2
      have him : z.im = w.im := by
        have h5 := congrArg Complex.im this
        simpa [line] using h5
      exact Complex.ext hre him
  let V : Set ℂ := Ioo (-1) 1 ×ℂ Ioo (y₀ - ρ) (y₀ + ρ)
  have hVo : IsOpen V :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
  have hVR : V ⊆ R := fun z hz => ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  let T : Set ℂ := Ioo (-ρ) ρ ×ℂ Ioo (y₀ - ρ) (y₀ + ρ)
  have hTo : IsOpen T :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
  let Ω : Set S := U ∩ j ⁻¹' T
  have hΩ : IsOpen Ω := hj.isOpen_inter_preimage hU hTo
  have hPT : ∀ z ∈ V, 0 ≤ z.re → P z ∈ T := fun z hz h => by
    refine Complex.mem_reProdIm.mpr ⟨?_, ?_⟩
    · rw [hPre]
      exact ⟨by nlinarith, by nlinarith [hz.1.2]⟩
    · rw [hPim]
      exact hz.2
  have hopenι : Pasted.ι hb ⁻¹' (Ψ '' V) = Ω := by
    ext t
    constructor
    · rintro ⟨z, hz, he⟩
      by_cases h : 0 ≤ z.re
      · rw [hΨp (hmemR z (hVR hz) h)] at he
        have h1 : k (P z) = t := (Pasted.ι_eq_ι hb).mp he
        have h2 := hPR z (hmemR z (hVR hz) h)
        rw [← h1]
        refine ⟨hk' (hRq h2), ?_⟩
        show j (k (P z)) ∈ T
        rw [hr (hRq h2)]
        exact hPT z hz h
      · have h1 := hmemR' z (hVR hz) (not_le.mp h)
        rw [hΨn h1] at he
        exact absurd he.symm (hne z (hVR hz) (not_le.mp h) _)
    · rintro ⟨h1, h2⟩
      have h3 : j t ∈ T := h2
      let z : ℂ := (((j t).re / ρ : ℝ) : ℂ) + ((j t).im : ℂ) * Complex.I
      have hzre : z.re = (j t).re / ρ := by simp [z]
      have hzim : z.im = (j t).im := by simp [z]
      have hre0' : 0 ≤ z.re := by
        rw [hzre]
        exact div_nonneg (hm h1).2 hρ.le
      have hzV : z ∈ V := by
        refine Complex.mem_reProdIm.mpr ⟨⟨by linarith, ?_⟩, ?_⟩
        · rw [hzre, div_lt_one hρ]
          exact h3.1.2
        · rw [hzim]
          exact h3.2
      refine ⟨z, hzV, ?_⟩
      rw [hΨp (hmemR z (hVR hzV) hre0')]
      have hPz : P z = j t := by
        apply Complex.ext
        · rw [hPre, hzre]
          field_simp
        · rw [hPim, hzim]
      show Pasted.ι hb (k (P z)) = _
      rw [hPz, hl h1]
  let W₀ : Set ℂ := {w | 1 / 2 < ‖w‖}
  have hW₀ : IsOpen W₀ := isOpen_lt continuous_const continuous_norm
  let dir : ℂ → ℂ := fun w => ((‖w‖⁻¹ : ℝ) : ℂ) * w
  have hdir : ∀ w ∈ W₀, dir w ∈ sphere (0 : ℂ) 1 := fun w hw => by
    have h0 : ‖w‖ ≠ 0 := by
      have : (1 / 2 : ℝ) < ‖w‖ := hw
      linarith
    rw [mem_sphere_zero_iff_norm]
    simp only [dir, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_nonneg, abs_of_nonneg,
      inv_nonneg]
    field_simp
  have hdirc : ContinuousOn dir W₀ := by
    refine ContinuousOn.mul ?_ continuousOn_id
    refine Complex.continuous_ofReal.comp_continuousOn (ContinuousOn.inv₀ (by fun_prop) ?_)
    intro w hw
    have : (1 / 2 : ℝ) < ‖w‖ := hw
    linarith
  have hgc : ContinuousOn (b ∘ dir) W₀ := hbc.comp hdirc hdir
  have hopenδ : Pasted.δ hb ⁻¹' (Ψ '' V) = Subtype.val ⁻¹' (W₀ ∩ (b ∘ dir) ⁻¹' Ω) := by
    ext w
    constructor
    · rintro ⟨z, hz, he⟩
      by_cases h : 0 ≤ z.re
      · rw [hΨp (hmemR z (hVR hz) h)] at he
        obtain ⟨hw, hw2⟩ := (Pasted.ι_eq_δ hb).mp he
        have hn : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp hw
        have hd : dir w.1 = w.1 := by simp [dir, hn]
        have hw0 : w.1 ∈ W₀ := by
          show (1 / 2 : ℝ) < ‖w.1‖
          rw [hn]
          norm_num
        refine ⟨hw0, ?_⟩
        show b (dir w.1) ∈ Ω
        rw [hd, ← hw2]
        have h2 := hPR z (hmemR z (hVR hz) h)
        refine ⟨hk' (hRq h2), ?_⟩
        show j (k (P z)) ∈ T
        rw [hr (hRq h2)]
        exact hPT z hz h
      · have h1 := hmemR' z (hVR hz) (not_le.mp h)
        rw [hΨn h1] at he
        have he' : Pasted.δ' hb s (E z) = Pasted.δ hb w := he
        rw [Pasted.δ'_of_mem hb s (hEball z h1), Pasted.δ_eq_δ] at he'
        have hEw : E z = w.1 := congrArg Subtype.val he'
        have hn : ‖w.1‖ = 1 + z.re / 2 := by
          rw [← hEw]
          exact hEnorm z h1.2 (hVR hz).1
        have hd : dir w.1 = u z.im := by
          have h3 : (1 + z.re / 2 : ℝ) ≠ 0 := by linarith [(hVR hz).1.1]
          show ((‖w.1‖⁻¹ : ℝ) : ℂ) * w.1 = u z.im
          rw [hn, ← hEw]
          simp only [E]
          rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ h3]
          simp
        have hw0 : w.1 ∈ W₀ := by
          show (1 / 2 : ℝ) < ‖w.1‖
          rw [hn]
          linarith [hz.1.1]
        refine ⟨hw0, ?_⟩
        show b (dir w.1) ∈ Ω
        rw [hd, (hu _ h1.2).2]
        refine ⟨hk' (hRq (hline _ h1.2)), ?_⟩
        show j (k (line z.im)) ∈ T
        rw [hr (hRq (hline _ h1.2))]
        refine Complex.mem_reProdIm.mpr ⟨?_, ?_⟩
        · simp [line, hρ]
        · simpa [line] using hz.2
    · rintro ⟨hw0, hw1, hw2⟩
      have hw0' : (1 / 2 : ℝ) < ‖w.1‖ := hw0
      have hw1' : b (dir w.1) ∈ U := hw1
      have hbd : b (dir w.1) ∈ bd S := hCbd ⟨_, hdir _ hw0, rfl⟩
      have hre := hre0 _ hw1' hbd
      have hT' : j (b (dir w.1)) ∈ T := hw2
      set y := (j (b (dir w.1))).im with hy
      have hyI : y ∈ Ioo (y₀ - ρ) (y₀ + ρ) := hT'.2
      have hyI' : y ∈ I₀ := Ioo_subset_Icc_self hyI
      have hline' : line y = j (b (dir w.1)) := by
        apply Complex.ext <;> simp [line, hre, hy]
      have hkb : k (line y) = b (dir w.1) := by
        rw [hline', hl hw1']
      have huy : u y = dir w.1 := by
        show b' (k (line y)) = _
        rw [hkb, hb'l (hdir _ hw0)]
      have hnle : ‖w.1‖ ≤ 1 := mem_closedBall_zero_iff.mp w.2
      let z : ℂ := ((2 * (‖w.1‖ - 1) : ℝ) : ℂ) + (y : ℂ) * Complex.I
      have hzre : z.re = 2 * (‖w.1‖ - 1) := by simp [z]
      have hzim : z.im = y := by simp [z]
      have hzV : z ∈ V := by
        refine Complex.mem_reProdIm.mpr ⟨?_, ?_⟩
        · rw [hzre]
          exact ⟨by linarith, by linarith⟩
        · rw [hzim]
          exact hyI
      refine ⟨z, hzV, ?_⟩
      have hEz : E z = w.1 := by
        have h6 : (1 + z.re / 2 : ℝ) = ‖w.1‖ := by
          rw [hzre]
          ring
        have h7 : (‖w.1‖ : ℝ) ≠ 0 := by linarith
        simp only [E, h6, hzim, huy, dir]
        rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ h7]
        simp
      by_cases h : 0 ≤ z.re
      · have h8 : z ∈ Rn := ⟨⟨by linarith [hVR hzV |>.1.1], by rw [hzre]; linarith⟩, (hVR hzV).2⟩
        rw [hΨn h8]
        show Pasted.δ' hb s (E z) = _
        rw [Pasted.δ'_of_mem hb s (hEball z h8)]
        congr 1
        exact Subtype.ext hEz
      · have h8 := hmemR' z (hVR hzV) (not_le.mp h)
        rw [hΨn h8]
        show Pasted.δ' hb s (E z) = _
        rw [Pasted.δ'_of_mem hb s (hEball z h8)]
        congr 1
        exact Subtype.ext hEz
  have hopen : IsOpen (Ψ '' V) := by
    rw [Pasted.isOpen_iff, hopenι, hopenδ]
    refine ⟨hΩ, IsOpen.preimage continuous_subtype_val ?_⟩
    exact hgc.isOpen_inter_preimage hW₀ hΩ
  have hcV : line y₀ ∈ V := by
    refine Complex.mem_reProdIm.mpr ⟨?_, ?_⟩ <;> simp [line, hρ]
  have hval : Ψ (line y₀) = Pasted.ι hb s := by
    have h0 : ∀ z : ℂ, z = line y₀ → 0 ≤ z.re := fun z hz => by simp [hz, line]
    rw [hΨp (hmemR _ (hVR hcV) (h0 _ rfl))]
    show Pasted.ι hb (k (P (line y₀))) = _
    have : P (line y₀) = j s := by
      rw [hjs]
      simp [P, line]
    rw [this, hl hsU]
  rw [← hval]
  exact isInteriorPoint_of_injOn hRcomp hΨc hinj hVR hVo hopen hcV
theorem paste_disc : PasteDiscStatement.{u} := by
  intro S _ C hS hC
  obtain ⟨hcomp, ht2, hman⟩ := hS
  obtain ⟨-, -, hOarc⟩ := cuff_statement.{u} S ⟨hcomp, ht2, hman⟩
  obtain ⟨φ⟩ := hOarc C hC
  obtain ⟨o⟩ := oArc_sphere
  have : Nonempty S := by
    obtain ⟨c, hc, -⟩ := hC
    exact ⟨c⟩
  obtain ⟨b, b', hbc, hb'c, hbm, hb'm, hbl, hbr⟩ := exists_functions_of_homeomorph (o.symm.trans φ)
  have hbi : InjOn b (sphere (0 : ℂ) 1) := hbl.injOn
  have hCeq : b '' sphere (0 : ℂ) 1 = C := by
    refine subset_antisymm (image_subset_iff.mpr hbm) fun c hc => ⟨b' c, hb'm hc, hbr hc⟩
  subst hCeq
  have ht2' := Pasted.t2Space hbi hbc
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have hemb : IsClosedEmbedding (Pasted.ι hbi) :=
    (Pasted.continuous_ι hbi).isClosedEmbedding fun _ _ h => (Pasted.ι_eq_ι hbi).mp h
  obtain ⟨d', hd'c, hd'l⟩ := exists_inv_of_compactOn (isCompact_closedBall (0 : ℂ) 1)
    (Pasted.continuousOn_δ' hbi s₀) (Pasted.injOn_δ' hbi s₀)
  obtain ⟨hdisc, hbdΔ⟩ := isClosedDisc_closedBall.1.image (Pasted.continuousOn_δ' hbi s₀) hd'c hd'l
  have hsph : Pasted.δ' hbi s₀ '' sphere (0 : ℂ) 1 = Pasted.ι hbi '' (b '' sphere (0 : ℂ) 1) := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨b z, ⟨z, hz, rfl⟩, ?_⟩
      rw [Pasted.δ'_of_mem hbi s₀ (sphere_subset_closedBall hz)]
      exact (Pasted.ι_eq_δ hbi).mpr ⟨hz, rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨z, hz, ?_⟩
      rw [Pasted.δ'_of_mem hbi s₀ (sphere_subset_closedBall hz)]
      exact ((Pasted.ι_eq_δ hbi).mpr ⟨hz, rfl⟩).symm
  rw [isClosedDisc_closedBall.2, hsph] at hbdΔ
  have hint : ∀ s ∈ b '' sphere (0 : ℂ) 1, IsInteriorPoint (Pasted.ι hbi s) := fun s hs =>
    Pasted.isInteriorPoint_ι hbi hbc hb'c hbl hC hman hs
  have hopen := Pasted.isOpenEmbedding_compl hbi hbc
  have hCo : IsOpen (b '' sphere (0 : ℂ) 1)ᶜ :=
    ((isCompact_sphere _ _).image_of_continuousOn hbc).isClosed.isOpen_compl
  have hcover : ∀ p : Pasted hbi, (∃ s, p = Pasted.ι hbi s) ∨ ∃ z ∈ ball (0 : ℂ) 1,
      p = Pasted.δ' hbi s₀ z := fun p => by
    obtain ⟨s, rfl⟩ | ⟨z, rfl⟩ := Pasted.surj hbi p
    · exact .inl ⟨s, rfl⟩
    · by_cases hz : z.1 ∈ sphere (0 : ℂ) 1
      · exact .inl ⟨b z, (Pasted.ι_eq_δ hbi).mpr ⟨hz, rfl⟩ |>.symm⟩
      · refine .inr ⟨z.1, ?_, (Pasted.δ'_of_mem hbi s₀ z.2).symm⟩
        have h1 : ‖z.1‖ ≤ 1 := mem_closedBall_zero_iff.mp z.2
        have h2 : ‖z.1‖ ≠ 1 := fun h => hz (mem_sphere_zero_iff_norm.mpr h)
        exact mem_ball_zero_iff.mpr (lt_of_le_of_ne h1 h2)
  refine ⟨Pasted hbi, inferInstance, Pasted.ι hbi, Pasted.δ' hbi s₀ '' closedBall 0 1, ?_, hemb,
    hdisc, ?_, ?_, hbdΔ, ?_⟩
  · refine ⟨inferInstance, ht2', fun p => ?_⟩
    obtain ⟨s, rfl⟩ | ⟨z, hz, rfl⟩ := hcover p
    · by_cases hs : s ∈ b '' sphere (0 : ℂ) 1
      · exact (hint s hs).isManifoldPoint
      · exact (isManifoldPoint_of_isOpenEmbedding hopen (x := ⟨s, hs⟩)
          ((isManifoldPoint_iff_of_isOpenEmbedding hCo.isOpenEmbedding_subtypeVal).mp (hman s)))
    · exact (Pasted.isInteriorPoint_δ hbi hbc s₀ hz).isManifoldPoint
  · rw [eq_univ_iff_forall]
    intro p
    obtain ⟨s, rfl⟩ | ⟨z, hz, rfl⟩ := hcover p
    · exact .inl ⟨s, rfl⟩
    · exact .inr ⟨z, ball_subset_closedBall hz, rfl⟩
  · ext p
    constructor
    · rintro ⟨⟨s, rfl⟩, z, hz, he⟩
      rw [Pasted.δ'_of_mem hbi s₀ hz, eq_comm, Pasted.ι_eq_δ] at he
      exact ⟨s, ⟨z, he.1, he.2.symm⟩, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      refine ⟨⟨s, rfl⟩, ?_⟩
      have hm : Pasted.ι hbi s ∈ Pasted.δ' hbi s₀ '' sphere (0 : ℂ) 1 := by
        rw [hsph]
        exact mem_image_of_mem _ hs
      obtain ⟨z, hz, he⟩ := hm
      exact ⟨z, sphere_subset_closedBall hz, he⟩
  · ext p
    constructor
    · intro hp
      obtain ⟨s, rfl⟩ | ⟨z, hz, rfl⟩ := hcover p
      · refine ⟨s, ⟨fun hs => ?_, fun hs => hp (hint s hs)⟩, rfl⟩
        have hsC : s ∉ b '' sphere (0 : ℂ) 1 := fun h => hp (hint s h)
        exact hp (isInteriorPoint_of_isOpenEmbedding hopen (x := ⟨s, hsC⟩)
          ((isInteriorPoint_iff_of_isOpenEmbedding hCo.isOpenEmbedding_subtypeVal).mp
            hs))
      · exact absurd (Pasted.isInteriorPoint_δ hbi hbc s₀ hz) hp
    · rintro ⟨s, ⟨hs, hsC⟩, rfl⟩ hint'
      refine hs ?_
      have h1 := (isInteriorPoint_iff_of_isOpenEmbedding hopen (x := ⟨s, hsC⟩)).mp hint'
      exact isInteriorPoint_of_isOpenEmbedding hCo.isOpenEmbedding_subtypeVal h1
end GraphMinor.Surface
end
section
namespace GraphMinor.Surface
open Set Topology Metric Filter
universe u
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
variable {T : Type u} [TopologicalSpace T] [T2Space T]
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
variable {T : Type u} [TopologicalSpace T] [CompactSpace T] [T2Space T]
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
theorem exists_arcs_of_line {X : Type u} [TopologicalSpace X] [T2Space X] {F L : Set X} {a b : X}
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
variable {T : Type u} [TopologicalSpace T] [CompactSpace T] [T2Space T]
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
theorem exists_capAll_aux (n : ℕ) : ∀ (S : Type u) [TopologicalSpace S] (l : List (Set S)),
    l.length = n → IsSurface S → (∀ F ∈ l, IsPreconnected F ∧ F ⊆ bd S) → bd S ⊆ ⋃ F ∈ l, F →
    ∃ (T : Type u) (_ : TopologicalSpace T) (j : S → T) (K : Set T), IsClosedSurface T ∧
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
    obtain ⟨S', _, ι, Δ, hS', hι, hΔ, hcov', hmeet, -, hbdS⟩ := paste_disc.{u} S C hS hC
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
theorem exists_capAll_discs (S : Type u) [TopologicalSpace S] (hS : IsSurface S) :
    ∃ (T : Type u) (_ : TopologicalSpace T) (j : S → T) (K : Set T), IsClosedSurface T ∧
      IsClosedEmbedding j ∧ IsClosed K ∧ range j ∪ K = univ ∧ range j ∩ K = j '' bd S ∧
      (ConnectedSpace S → ConnectedSpace T) ∧
      ∃ 𝓓 : Set (Set T), 𝓓.Finite ∧ ⋃₀ 𝓓 = K ∧ (∀ D ∈ 𝓓, IsClosedDisc D ∧ IsPreconnected (D ∩ range j) ∧ (D ∩ range j).Nonempty) ∧
        ∀ D ∈ 𝓓, ∀ D' ∈ 𝓓, D ≠ D' → Disjoint D D' := by
  classical
  have hf := (cuff_statement.{u} S hS).2.1
  refine exists_capAll_aux _ S hf.toFinset.toList rfl hS (fun F hF => ?_) fun x hx => ?_
  · have hF' : F ∈ cuffs S := by simpa using hF
    obtain ⟨x, hx, rfl⟩ := hF'
    exact ⟨isPreconnected_connectedComponentIn, connectedComponentIn_subset _ _⟩
  · have hm : connectedComponentIn (bd S) x ∈ hf.toFinset.toList := by
      rw [Finset.mem_toList, Set.Finite.mem_toFinset]
      exact ⟨x, hx, rfl⟩
    exact mem_biUnion hm (mem_connectedComponentIn hx)
theorem exists_capAll (S : Type u) [TopologicalSpace S] (hS : IsSurface S) :
    ∃ (T : Type u) (_ : TopologicalSpace T) (j : S → T) (K : Set T), IsClosedSurface T ∧
      IsClosedEmbedding j ∧ IsClosed K ∧ range j ∪ K = univ ∧ range j ∩ K = j '' bd S ∧
      (ConnectedSpace S → ConnectedSpace T) := by
  obtain ⟨T, t, j, K, h1, h2, h3, h4, h5, h6, -⟩ := exists_capAll_discs S hS
  exact ⟨T, t, j, K, h1, h2, h3, h4, h5, h6⟩
theorem push_off : PushOffStatement := by
  classical
  intro S _ hS ι _ N Z D L hN hZ hD hL hDD hDZ F hF hFZ hFL
  obtain ⟨hcpt, ht2, hman⟩ := id hS
  obtain ⟨T, _, j, K, hT, hj, hK, hu, hi, -⟩ := exists_capAll S hS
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
      obtain ⟨a, b, hLi, hDN, ha, hb, hLD, hcase⟩ := hL i
      have haL : a ∈ L i := by
        obtain ⟨f, h4, -⟩ := hLi
        exact h4 ▸ (f 0).2
      have hbL : b ∈ L i := by
        obtain ⟨f, -, h4⟩ := hLi
        exact h4 ▸ (f 1).2
      have haN : a ∈ D i ∩ N := hDN ▸ Or.inl rfl
      have hbN : b ∈ D i ∩ N := hDN ▸ Or.inr rfl
      let Y : Set T := Z' ∪ ⋃ k ∈ {k | k ≠ i}, j '' D k
      have hY : IsClosed Y := hZ'.union ((Set.toFinite _).isClosed_biUnion fun k _ =>
        hj.isClosedMap _ (hD k).isClosed)
      obtain ⟨d1, d2⟩ := hdisc (hD i)
      have hYN : ∀ x ∈ Y, ∀ y ∈ D i, x = j y → y ∈ N ∨ y ∈ bd S := by
        rintro x (hx | hx) y hy rfl
        · rcases hx with hx | ⟨w, hw, he⟩ | ⟨w, hw, he⟩
          · obtain ⟨w, hw, he⟩ : j y ∈ j '' bd S := hi ▸ ⟨⟨y, rfl⟩, hx⟩
            exact .inr (hji he ▸ hw)
          · exact .inl (hji he ▸ hw)
          · exact .inl (hDZ i ⟨hy, hji he ▸ hw⟩)
        · obtain ⟨k, hk, w, hw, he⟩ := mem_iUnion₂.mp hx
          exact .inl (hDD i k hk.symm ⟨hy, hji he ▸ hw⟩)
      have hline : IsLineWithEnds (j '' L i) (j a) (j b) := by
        obtain ⟨f, h4, h5⟩ := hLi
        refine ⟨f.trans (hj.isEmbedding.homeomorphImage (L i)), ?_, ?_⟩
        · exact congrArg j h4
        · exact congrArg j h5
      have hC : IsClosed (h '' (j '' F)) := h.isClosed_image.mpr hFc
      obtain ⟨h₂, g1, g2⟩ := push_disc (T := T) hTi (D := j '' D i) (L := j '' L i) (Y := Y)
        (C := h '' (j '' F)) d1 hline (image_mono hLD)
        (by
          rcases hcase with ⟨c1, c2⟩ | c1
          · right
            refine ⟨?_, ?_⟩
            · rintro _ ⟨⟨y, hy, rfl⟩, hne⟩
              have hy' : y ∉ ({a, b} : Set S) := fun hm => hne (by
                rcases hm with rfl | rfl
                · exact .inl rfl
                · exact .inr rfl)
              obtain ⟨c3, c4⟩ := c1 ⟨hy, hy'⟩
              refine ⟨mem_image_of_mem j c3, ?_⟩
              rw [d2]
              rintro ⟨w, hw, he⟩
              exact c4 (hji he ▸ hw)
            · rintro x ⟨hx, y, hy, rfl⟩
              have h4 : y ∈ D i ∩ N := by
                rcases hYN _ hx y hy rfl with h4 | h4
                · exact ⟨hy, h4⟩
                · exact ⟨hy, c2 ⟨hy, h4⟩⟩
              rw [hDN] at h4
              rcases h4 with rfl | rfl
              · exact .inl rfl
              · exact .inr rfl
          · left
            refine ⟨?_, ?_⟩
            · rintro _ ⟨y, hy, rfl⟩
              rw [c1] at hy
              rw [d2]
              refine mem_image_of_mem j ?_
              by_contra hcon
              exact hy.2 (isInteriorPoint_of_mem_discInt hman (hD i) ⟨hy.1, hcon⟩)
            · rintro x ⟨hx, y, hy, rfl⟩
              refine mem_image_of_mem j ?_
              rcases hYN _ hx y hy rfl with h4 | h4
              · have h5 : y ∈ D i ∩ N := ⟨hy, h4⟩
                rw [hDN] at h5
                rcases h5 with rfl | rfl
                · exact haL
                · exact hbL
              · rw [c1]
                exact ⟨hy, h4⟩)
        (by rw [d2]; exact mem_image_of_mem j ha) (by rw [d2]; exact mem_image_of_mem j hb)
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
end GraphMinor.Surface
end

theorem OMA.solution : OMA.R_arxiv_2406_16647_R2_H1_R1.H1 := GraphMinor.Surface.push_off
