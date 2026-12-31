import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H1_R1
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Polynomial.Order
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Sign.Basic
import Mathlib.Data.Sign.Defs
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.Filter.Finite
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Gluing
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.TietzeExtension

-- Credit: @drdedge
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/401249
-- Source: https://github.com/drdedge/open-math-agents/commit/9ffbf92e21de14c1767b77ee7ea9e5752c634524
-- Builds on @William7743's reduction and the cap-duality construction.
-- The final sections derive pure representatives by phase invariance.
/-!
# Ordinary rational cap duality in all even degrees

The complementary form is obtained by undoing the quarter-turn on
a harmonic representative before applying the Lefschetz dual.
Evaluation in degree zero controls the rank in top degree. This permits
a prescribed nonbounding top cycle. Rational linear separation then
gives a rational cocycle valid against all closed probes simultaneously.

The support and projection helpers below come from reductions R2 and
R2.H3.R2. The latter and the smooth and harmonic foundations are by
@William7743. Further source credits are preserved inline.
-/
namespace PDCycle.Core
open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators
theorem chainIn_add {j : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E} {b e : Chain j E}
    (hb : ChainIn X b) (he : ChainIn X e) : ChainIn X (b + e) := by
  intro s hs t
  by_cases h : b s = 0
  · have h' : e s ≠ 0 := by
      intro h'
      apply hs
      rw [Finsupp.add_apply, h, h', add_zero]
    exact he s h' t
  · exact hb s h t

theorem chainIn_mono {j : ℕ} {E : Type*} [TopologicalSpace E] {X Z : Set E} {b : Chain j E}
    (h : X ⊆ Z) (hb : ChainIn X b) : ChainIn Z b := fun s hs t => h (hb s hs t)

section Basic
variable {E : Type*} [TopologicalSpace E]

theorem chainIn_zero' {k : ℕ} (X : Set E) : ChainIn X (0 : Chain k E) := by
  intro s hs
  exact absurd rfl hs

end Basic
theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

end PDCycle.Core
namespace PDCycle.Push
open OMA.S_wp_hodge_conjecture PDCycle.Core
lemma scale_in {n r : ℕ} {X : Set (HSpace n)} {a : Chain r (HSpace n)}
    (q : ℚ) (ha : ChainIn X a) : ChainIn X (q • a) := by
  intro s hs
  apply ha
  intro h
  exact hs (by rw [Finsupp.smul_apply, h, smul_zero])

lemma push_boundary {m n r : ℕ} (F : C(HSpace m, HSpace n)) (b : Chain (r+1) (HSpace m)) :
    boundary r (Finsupp.mapDomain (fun s : Simplex (r+1) (HSpace m) => F.comp s) b) =
      Finsupp.mapDomain (fun s : Simplex r (HSpace m) => F.comp s) (boundary r b) := by
  induction b using Finsupp.induction with
  | zero => simp only [Finsupp.mapDomain_zero, map_zero]
  | single_add s q b _ _ ih =>
    rw [Finsupp.mapDomain_add, map_add, ih, map_add, Finsupp.mapDomain_add]
    congr 1
    rw [Finsupp.mapDomain_single, boundary, Finsupp.linearCombination_single,
      boundary, Finsupp.linearCombination_single, Finsupp.mapDomain_smul, Finsupp.mapDomain_finsetSum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Finsupp.mapDomain_single]
    rfl

lemma push_in {m n r : ℕ} {Z : Set (HSpace m)} (F : C(HSpace m, HSpace n))
    {a : Chain r (HSpace m)} (ha : ChainIn Z a) :
    ChainIn (F '' Z) (Finsupp.mapDomain (fun s : Simplex r (HSpace m) => F.comp s) a) := by
  classical
  intro s hs t
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hs))
  exact ⟨u t,ha u (Finsupp.mem_support_iff.mp hu) t,rfl⟩

lemma push_cycle {m n r : ℕ} (F : C(HSpace m, HSpace n))
    {a : Chain r (HSpace m)} (ha : IsCycle a) :
    IsCycle (Finsupp.mapDomain (fun s : Simplex r (HSpace m) => F.comp s) a) := by
  cases r with
  | zero => trivial
  | succ r =>
    change boundary r a = 0 at ha
    change boundary r _ = 0
    rw [push_boundary, ha, Finsupp.mapDomain_zero]

end PDCycle.Push
/-!
# Rational diagonal period detection in every degree

This local library file deduces a smooth detecting Hodge cycle from
a closed diagonal form with rational periods on smooth cycles.
It does not assume a cocycle on all continuous chains.

This file includes the projective and period helpers of @William7743
from the reduction R2.H3.R2.H2.R1, lines 124–627 and 683–725.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cc48768f58972b57ecf8f7d6bcd35b05deaa3ae7/reductions/wp-hodge-conjecture.R2.H3.R2.H2.R1.lean

The foundational lemmas through anti_annihilate are by @William7743.
Six simp continuations use <;> for compatibility across Mathlib versions.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402502
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2b48bd66fdb78db01828dd4b6fc1aa917deaef63/proofs/wp-hodge-conjecture.R2.H3.R2.H2.R1.H2.lean

-/
section
open OMA.S_wp_hodge_conjecture PDCycle.Core
open PDCycle.Push Set Filter MeasureTheory
open scoped BigOperators Topology ContDiff
noncomputable section
namespace FreeProjective
/-- Projectors, column representatives, compactness and local gluing.
Adapted from @tharunekam, with projector identities as in R2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e096ab827687dff226d1204b8c3923a6eaf1fa3/proofs/wp-hodge-conjecture.R2.H2.lean#L3740-L3779 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e096ab827687dff226d1204b8c3923a6eaf1fa3/proofs/wp-hodge-conjecture.R2.H2.lean#L4444-L4457 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e096ab827687dff226d1204b8c3923a6eaf1fa3/proofs/wp-hodge-conjecture.R2.H2.lean#L4494-L4553 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9e096ab827687dff226d1204b8c3923a6eaf1fa3/proofs/wp-hodge-conjecture.R2.H2.lean#L5199-L5235 (via LTS Wiki)
-/
theorem contDiffAt_projPt {n : ℕ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0) (r : ℕ∞ω) :
    ContDiffAt ℝ r (projPt (n := n)) z := by
  apply contDiffAt_pi.mpr
  intro ij
  change ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ =>
    w ij.1 * star (w ij.2) / (∑ i, w i * star (w i))) z
  have coord (i : Fin (n+1)) : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => w i) z := by
    fun_prop
  have conj (i : Fin (n+1)) : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => star (w i)) z :=
    Complex.conjCLE.contDiff.contDiffAt.comp z (coord i)
  have den : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => ∑ i, w i * star (w i)) z :=
    ContDiffAt.sum fun i _ => (coord i).mul (conj i)
  simpa only [div_eq_mul_inv] using
    ((coord ij.1).mul (conj ij.2)).mul (den.fun_inv (normSum_ne_zero' hz))

section
open scoped Manifold
variable {A E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem extend_closed {C : Set A} (closed : IsClosed C) (f : C → E)
    (loc : ∀ x : C, ∃ U ∈ 𝓝 (x : A), ∃ g : A → E,
      ContDiffOn ℝ ∞ g U ∧ ∀ y : C, (y : A) ∈ U → g y = f y) :
    ∃ g : A → E, ContDiff ℝ ∞ g ∧ ∀ x : C, g x = f x := by
  classical
  let T (x : A) : Set E := if h : x ∈ C then {f ⟨x, h⟩} else univ
  have convex (x : A) : Convex ℝ (T x) := by
    by_cases hx : x ∈ C
    · simpa only [T, dif_pos hx] using convex_singleton (f ⟨x, hx⟩)
    · simpa only [T, dif_neg hx] using (convex_univ : Convex ℝ (univ : Set E))
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    𝓘(ℝ, A) (n := ⊤) convex (by
      intro x
      by_cases hx : x ∈ C
      · obtain ⟨U, hU, h, hd, he⟩ := loc ⟨x, hx⟩
        refine ⟨U, hU, h, hd.contMDiffOn, ?_⟩
        intro y hy
        by_cases hC : y ∈ C
        · simpa only [T, dif_pos hC, mem_singleton_iff] using he ⟨y, hC⟩ hy
        · simp only [T, dif_neg hC, mem_univ]
      · refine ⟨Cᶜ, closed.isOpen_compl.mem_nhds hx, fun _ => (0 : E), contMDiffOn_const, ?_⟩
        intro y hy
        simp only [T, dif_neg (show y ∉ C from hy), mem_univ])
  refine ⟨g, g.contMDiff.contDiff, fun x => ?_⟩
  simpa only [T, dif_pos x.property, mem_singleton_iff] using hg x.val

end

-- Scaling computation taken from @tharunekam as in our R2.H3.R2.H1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean (via LTS Wiki)
theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring
section
open Metric
variable {m n h : ℕ} {Z : Set (HSpace m)} {F : C(HSpace m,HSpace n)}

lemma polynomial (P : MvPolynomial (Fin (m+1)) ℂ) :
    ContDiff ℂ ∞ (fun z : Fin (m+1) → ℂ => MvPolynomial.eval z P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact hp.mul (contDiff_apply ℂ ℂ i)

lemma tuple (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ) :
    ContDiff ℂ ∞ (fun z : Fin (m+1) → ℂ => fun i => MvPolynomial.eval z (P i)) :=
  contDiff_pi.mpr fun i => polynomial (P i)

lemma closed_projective (hz : ProjAlg m Z) : IsClosed Z := by
  obtain ⟨S,hom,desc⟩ := hz
  let K := ⋂ p : S, {z : Fin (m+1) → ℂ | MvPolynomial.eval z p.val = 0}
  have ck : IsClosed K := isClosed_iInter fun p => isClosed_eq p.val.continuous_eval continuous_const
  have image : projPt '' (sphere (0 : Fin (m+1) → ℂ) 1 ∩ K) = Z := by
    ext x
    constructor
    · rintro ⟨z,⟨hs,h⟩,rfl⟩
      have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hs
      exact (desc _).mpr ⟨z,fun he => by simp [he] at norm_one,rfl,
        fun p hp => mem_iInter.mp h ⟨p,hp⟩⟩
    · intro hx
      obtain ⟨z,nz,ex,zero⟩ := (desc _).mp hx
      let a : ℂ := (‖z‖ : ℂ)⁻¹
      have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr nz
      have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast hn)
      refine ⟨a • z,⟨?_,?_⟩,(projPt_smul z ha).trans ex⟩
      · rw [mem_sphere,dist_zero_right,norm_smul]
        simp only [a,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg z),
          inv_mul_cancel₀ hn]
      · apply mem_iInter.mpr
        intro p
        obtain ⟨e,he⟩ := hom p p.property
        change MvPolynomial.eval (a • z) p.val = 0
        rw [eval_smul he,zero _ p.property,mul_zero]
  rw [← image]
  apply IsCompact.isClosed
  apply ((isCompact_sphere (0 : Fin (m+1) → ℂ) 1).inter_right ck).image_of_continuousOn
  intro z hz
  have hn : ‖z‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hz.1
  have nz : z ≠ 0 := fun he => by simp [he] at hn
  exact (contDiffAt_projPt nz 1).continuousAt.continuousWithinAt

lemma column {x : HSpace m} (hz : ProjAlg m Z) (hx : x ∈ Z)
    (i : Fin (m+1)) (hi : x (i,i) ≠ 0) :
    projPt (fun j => x (j,i)) = x := by
  obtain ⟨_,_,e⟩ := hz
  obtain ⟨z,nz,rfl,_⟩ := (e x).mp hx
  have ni : z i ≠ 0 := by
    intro h
    exact hi (by simp [projPt,h])
  let a := star (z i) / (∑ t, z t * star (z t))
  have na : a ≠ 0 := div_ne_zero (star_ne_zero.mpr ni) (normSum_ne_zero' nz)
  have eq : (fun j => projPt z (j,i)) = a • z := by
    funext j
    simp only [a,Pi.smul_apply,smul_eq_mul,projPt,div_eq_mul_inv]
    ring
  rw [eq,projPt_smul z na]

lemma ambient (hz : SmoothProj m h Z) (regular : (∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ Z →
      ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
        (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
        ∀ w : Fin (m+1) → ℂ, w ≠ 0 → projPt w ∈ Z →
          (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
          projPt (fun i => MvPolynomial.eval w (P i)) = F (projPt w))) :
    ∃ G : C(HSpace m,HSpace n), ContDiff ℝ ∞ G ∧ EqOn G F Z := by
  have loc (x : Z) : ∃ U ∈ 𝓝 (x : HSpace m), ∃ g : HSpace m → HSpace n,
      ContDiffOn ℝ ∞ g U ∧ ∀ y : Z, (y : HSpace m) ∈ U → g y = F y := by
    obtain ⟨_,_,desc⟩ := hz.1
    obtain ⟨z,nz,ez,_⟩ := (desc x).mp x.property
    obtain ⟨i,ni⟩ : ∃ i, z i ≠ 0 := by
      by_contra! bad
      exact nz (funext bad)
    have hi : x.val (i,i) ≠ 0 := by
      rw [← ez]
      exact div_ne_zero (mul_ne_zero ni (star_ne_zero.mpr ni)) (normSum_ne_zero' nz)
    let c (u : HSpace m) := fun j => u (j,i)
    have dc : ContDiff ℝ ∞ c := contDiff_pi.mpr fun j => contDiff_apply ℝ ℂ (j,i)
    have eqx : projPt (c x) = x := column hz.1 x.property i hi
    obtain ⟨_,P,_,hx,hP⟩ := regular (c x) (fun e => hi (congrFun e i))
      (by rw [eqx]; exact x.property)
    let v (u : HSpace m) := fun j => MvPolynomial.eval (c u) (P j)
    have dv : ContDiff ℝ ∞ v := ((tuple P).restrict_scalars ℝ).comp dc
    let U := {u : HSpace m | u (i,i) ≠ 0 ∧ v u ≠ 0}
    have nbr : U ∈ 𝓝 (x : HSpace m) :=
      inter_mem ((continuous_apply (i,i)).continuousAt.eventually_ne hi)
        (dv.continuous.continuousAt.eventually_ne hx)
    refine ⟨U,nbr,fun u => projPt (v u),?_,?_⟩
    · intro u hu
      exact ((contDiffAt_projPt hu.2 ∞).comp u dv.contDiffAt).contDiffWithinAt
    · intro y hy
      have eq : projPt (c y) = y := column hz.1 y.property i hy.1
      exact (hP (c y) (fun e => hy.1 (congrFun e i)) (eq.symm ▸ y.property) hy.2).trans (congrArg F eq)
  obtain ⟨g,dg,eg⟩ := extend_closed (closed_projective hz.1) (fun x : Z => F x) loc
  exact ⟨⟨g,dg.continuous⟩,dg,fun y hy => eg ⟨y,hy⟩⟩

end

section
variable {n d : ℕ} {i : Fin (n+1)} {z w : Fin (n+1) → ℂ}

lemma normalize_nonzero (hi : z i ≠ 0) : (fun v : Fin (n+1) → ℂ => (v i)⁻¹ • v) z ≠ 0 :=
  smul_ne_zero (inv_ne_zero hi) (fun e => hi (congrFun e i))

lemma normalized_proj (hi : z i ≠ 0) : projPt ((fun v : Fin (n+1) → ℂ => (v i)⁻¹ • v) z) = projPt z :=
  projPt_smul z (inv_ne_zero hi)

lemma diagonal_ne (hi : z i ≠ 0) : projPt z (i,i) ≠ 0 :=
  div_ne_zero (mul_ne_zero hi (star_ne_zero.mpr hi))
    (normSum_ne_zero' (fun e => hi (congrFun e i)))

lemma same_coord (hi : z i ≠ 0) (e : projPt z = projPt w) : w i ≠ 0 := by
  intro h
  have u := diagonal_ne hi
  rw [e] at u
  exact u (by simp [projPt,h])

lemma normalized_val (hi : z i ≠ 0) (j : Fin (n+1)) :
    (fun v : Fin (n+1) → ℂ => (v i)⁻¹ • v) z j = projPt z (j,i) / projPt z (i,i) := by
  have n := normSum_ne_zero' (show z ≠ 0 from fun e => hi (congrFun e i))
  have h := star_ne_zero.mpr hi
  simp only [Pi.smul_apply,smul_eq_mul,projPt]
  field_simp

lemma normalized_eq (hi : z i ≠ 0) (e : projPt z = projPt w) :
    (fun v : Fin (n+1) → ℂ => (v i)⁻¹ • v) z = (fun v : Fin (n+1) → ℂ => (v i)⁻¹ • v) w := by
  funext j
  rw [normalized_val hi, normalized_val (same_coord hi e),e]

lemma proj_diff (nz : z ≠ 0) : DifferentiableAt ℝ projPt z :=
  (contDiffAt_projPt nz 1).differentiableAt (by simp)

variable {g : HChartSpace d → Fin (n+1) → ℂ} {p : HChartSpace d}

lemma norm_diff (dg : DifferentiableAt ℂ g p) (hi : g p i ≠ 0) :
    DifferentiableAt ℂ ((fun v : Fin (n+1) → ℂ => (v i)⁻¹ • v) ∘ g) p :=
  ((differentiableAt_pi.mp dg i).inv hi).smul dg

lemma norm_immersion (dg : DifferentiableAt ℂ g p) (hi : g p i ≠ 0)
    (inj : Function.Injective (fderiv ℝ (projPt ∘ g) p)) :
    Function.Injective (fderiv ℂ ((fun v : Fin (n+1) → ℂ => (v i)⁻¹ • v) ∘ g) p) := by
  have df := norm_diff dg hi
  have near : projPt ∘ g =ᶠ[𝓝 p] projPt ∘ ((fun v : Fin (n+1) → ℂ => (v i)⁻¹ • v) ∘ g) := by
    filter_upwards [(differentiableAt_pi.mp dg i).continuousAt.eventually_ne hi] with y hy
    exact (normalized_proj hy).symm
  have eq := (((proj_diff (normalize_nonzero hi)).hasFDerivAt.comp p
    (df.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq near).fderiv
  rw [eq] at inj
  intro x y h
  exact inj (congrArg (fderiv ℝ projPt ((fun v : Fin (n+1) → ℂ => (v i)⁻¹ • v) (g p))) h)

lemma diff_lift {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {A : HChartSpace d → Fin (n+1) → ℂ} {B : D → Fin (n+1) → ℂ}
    {f : D → HChartSpace d} {x : D} (cf : ContinuousAt f x)
    (da : DifferentiableAt ℂ A (f x)) (db : DifferentiableAt ℂ B x)
    (inj : Function.Injective (fderiv ℂ A (f x))) (eq : A ∘ f =ᶠ[𝓝 x] B) :
    DifferentiableAt ℂ f x := by
  let L := fderiv ℂ A (f x)
  obtain ⟨s,e⟩ := L.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have l : Function.LeftInverse s.toContinuousLinearMap L := fun u =>
    congrArg (fun T : HChartSpace d →ₗ[ℂ] HChartSpace d => T u) e
  exact (HasFDerivAt.of_comp_of_leftInverse cf da.hasFDerivAt db.hasFDerivAt eq l).differentiableAt
end

section
variable {m n d h r : ℕ} {X : Set (HSpace n)} {Z : Set (HSpace m)}
  {F : C(HSpace m,HSpace n)}

/-- Normalize a local homogeneous tuple and compare it with the
normalized lift of the target chart. The latter is immersive, so its
continuous transition map is complex differentiable. -/
lemma tangent (hx : SmoothProj n d X) (maps : MapsTo F Z X)
    (regular : (∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ Z →
      ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
        (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
        ∀ w : Fin (m+1) → ℂ, w ≠ 0 → projPt w ∈ Z →
          (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
          projPt (fun i => MvPolynomial.eval w (P i)) = F (projPt w))) (df : ContDiff ℝ ∞ F) :
    (∀ (V : Set (HChartSpace h)) g, HolLiftInto Z V g → ∀ y ∈ V,
      ∃ (W : Set (HChartSpace d)), ∃ p u, HolLiftInto X W p ∧ u ∈ W ∧ F (projPt (g y)) = projPt (p u) ∧
        ∀ v : HChartSpace h, ∃ w : HChartSpace d, ∀ z : ℂ,
          fderiv ℝ F (projPt (g y)) (fderiv ℝ (fun t => projPt (g t)) y (z • v)) =
            fderiv ℝ (fun t => projPt (p t)) u (z • w)) := by
  intro V g hg y hy
  let a : HChartSpace h → HSpace m := projPt ∘ g
  let b : HChartSpace h → HSpace n := F ∘ a
  have zy := hg.2.2 y hy
  have dg := (hg.2.1 y hy).differentiableAt (hg.1.mem_nhds hy)
  have da : DifferentiableAt ℝ a y :=
    (proj_diff zy.1).comp y (dg.restrictScalars ℝ)
  have db : DifferentiableAt ℝ b y :=
    (df.differentiable (by simp) _).comp y da
  obtain ⟨_,P,_,nP,hP⟩ := regular (g y) zy.1 zy.2
  let B := (fun z : Fin (m+1) → ℂ => fun i => MvPolynomial.eval z (P i)) ∘ g
  have dB : DifferentiableAt ℂ B y := ((tuple P).differentiable (by simp) _).comp y dg
  obtain ⟨W,D,p,l,hp,od,bd,im,cl,r,iw⟩ := hx.2.2 (b y) (maps zy.2)
  have pair (x : HSpace n) (hx : x ∈ X ∩ D) : l x ∈ W ∧ projPt (p (l x)) = x := by
    rw [← im] at hx
    obtain ⟨a,ha,rfl⟩ := hx
    rw [r a ha]
    exact ⟨ha,rfl⟩
  have hw : b y ∈ X ∩ D := ⟨maps zy.2,bd⟩
  let u := l ∘ b
  have nbh : ∀ᶠ t in 𝓝 y, b t ∈ X ∩ D ∧ projPt (B t) = b t := by
    filter_upwards [hg.1.mem_nhds hy, db.continuousAt.preimage_mem_nhds (od.mem_nhds bd),
      dB.continuousAt.eventually_ne nP] with t ht ht' hn
    have e := hg.2.2 t ht
    exact ⟨⟨maps e.2,ht'⟩,hP _ e.1 e.2 hn⟩
  have cu : ContinuousAt u y := by
    have tend : Tendsto b (𝓝 y) (𝓝[X ∩ D] (b y)) :=
      tendsto_nhdsWithin_iff.mpr ⟨db.continuousAt.tendsto,nbh.mono fun _ h => h.1⟩
    exact Tendsto.comp (cl _ hw) tend
  have hu : u y ∈ W := (pair _ hw).1
  have e : b =ᶠ[𝓝 y] (projPt ∘ p) ∘ u := by
    filter_upwards [nbh] with t ht
    exact (pair _ ht.1).2.symm
  obtain ⟨i,hi⟩ : ∃ i, B y i ≠ 0 := by
    by_contra! he
    exact nP (funext he)
  have hj := same_coord hi (nbh.self_of_nhds.2.trans e.self_of_nhds)
  have dp := (hp.2.1 _ hu).differentiableAt (hp.1.mem_nhds hu)
  have inj := iw _ hu
  have du : DifferentiableAt ℂ u y := by
    refine diff_lift cu (norm_diff dp hj) (norm_diff dB hi) (norm_immersion dp hj inj) ?_
    filter_upwards [nbh,e,(differentiableAt_pi.mp dB i).continuousAt.eventually_ne hi]
      with t ht et it
    exact (normalized_eq it (ht.2.trans et)).symm
  refine ⟨W,p,u y,hp,hu,e.self_of_nhds,?_⟩
  intro v
  refine ⟨fderiv ℂ u y v,fun z => ?_⟩
  have left := ((df.differentiable (by simp) (a y)).hasFDerivAt.comp y da.hasFDerivAt)
  have right := ((proj_diff (hp.2.2 _ hu).1).comp (u y) (dp.restrictScalars ℝ)).hasFDerivAt
  have eq := left.unique ((right.comp y (du.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq e)
  change _ = fderiv ℝ (projPt ∘ p) (u y) (z • fderiv ℂ u y v)
  rw [← map_smul]
  exact DFunLike.congr_fun eq (z • v)


lemma change_model {G : C(HSpace m,HSpace n)} (equal : EqOn G F Z)
    (regular : (∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ Z →
      ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
        (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
        ∀ w : Fin (m+1) → ℂ, w ≠ 0 → projPt w ∈ Z →
          (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
          projPt (fun i => MvPolynomial.eval w (P i)) = F (projPt w))) : (∀ z : Fin (m+1) → ℂ, z ≠ 0 → projPt z ∈ Z →
      ∃ (e : ℕ) (P : Fin (n+1) → MvPolynomial (Fin (m+1)) ℂ),
        (∀ i, (P i).IsHomogeneous e) ∧ (fun i => MvPolynomial.eval z (P i)) ≠ 0 ∧
        ∀ w : Fin (m+1) → ℂ, w ≠ 0 → projPt w ∈ Z →
          (fun i => MvPolynomial.eval w (P i)) ≠ 0 →
          projPt (fun i => MvPolynomial.eval w (P i)) = G (projPt w)) := by
  intro z nz hz
  obtain ⟨e,P,hom,v,eq⟩ := regular z nz hz
  exact ⟨e,P,hom,v,fun t a b c => (eq t a b c).trans (equal b).symm⟩

lemma push_equal {G : C(HSpace m,HSpace n)} (equal : EqOn G F Z)
    {u : Chain r (HSpace m)} (hu : ChainIn Z u) :
    Finsupp.mapDomain (fun s : Simplex r (HSpace m) => G.comp s) u =
    Finsupp.mapDomain (fun s : Simplex r (HSpace m) => F.comp s) u := by
  apply Finsupp.mapDomain_congr
  intro s hs
  exact ContinuousMap.ext fun t => equal (hu _ (Finsupp.mem_support_iff.mp hs) t)

end

section

variable {q : ℕ}
variable {E D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

lemma eval_smooth {n : ℕ} {U E : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : WithTop ℕ∞}
    {η : U → E [⋀^Fin n]→L[ℝ] ℂ} {v : U → Fin n → E}
    (hη : ContDiff ℝ r η) (hv : ∀ i, ContDiff ℝ r (fun x => v x i)) :
    ContDiff ℝ r (fun x => η x (v x)) := by
  induction n with
  | zero =>
    have eq : (fun x => η x (v x)) = fun x => η x 0 := by
      funext x
      rw [Subsingleton.elim (v x) 0]
    rw [eq]
    exact (ContinuousAlternatingMap.apply ℝ E ℂ (0 : Fin 0 → E)).contDiff.comp hη
  | succ n ih =>
    let l := (ContinuousAlternatingMap.curryLeftLI
      (𝕜 := ℝ) (E := E) (F := ℂ) (n := n)).toContinuousLinearMap
    have h := ih (v := fun x => Fin.tail (v x))
      ((l.contDiff.comp hη).clm_apply (hv 0)) (fun i => hv i.succ)
    have eq : (fun x => η x (v x)) =
        fun x => (l (η x) (v x 0)) (Fin.tail (v x)) := by
      funext x
      change η x (v x) = η x (Fin.cons (v x 0) (Fin.tail (v x)))
      rw [Fin.cons_self_tail]
    rw [eq]
    exact h

theorem from_evaluations [FiniteDimensional ℝ E] {r : ℕ∞ω} {a : D → E [⋀^Fin q]→L[ℝ] ℂ}
    (s : ∀ v, ContDiff ℝ r (fun x => a x v)) : ContDiff ℝ r a := by
  let I := Fin (Module.finrank ℝ E)
  let b : Module.Basis I ℝ E := Module.finBasis ℝ E
  let L : (E [⋀^Fin q]→L[ℝ] ℂ) →ₗ[ℝ] ((Fin q → I) → ℂ) :=
    LinearMap.pi (fun v => (ContinuousAlternatingMap.apply ℝ E ℂ (fun i => b (v i))).toLinearMap)
  have inj : Function.Injective L := by
    intro u v he
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    apply b.ext_alternating
    intro w _
    exact congrFun he w
  obtain ⟨G,hG⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have cd : ContDiff ℝ r (fun x => L (a x)) :=
    contDiff_pi.mpr (fun w => s (fun i => b (w i)))
  have eq : a = G.toContinuousLinearMap ∘ (fun x => L (a x)) := by
    funext x
    exact (DFunLike.congr_fun hG (a x)).symm
  rw [eq]
  exact G.toContinuousLinearMap.contDiff.comp cd

theorem back_smooth [FiniteDimensional ℝ E] {f : E → D} (df : ContDiff ℝ ∞ f)
    {a : AmbientForm D q} (h : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (fun x => (a (f x)).compContinuousLinearMap (fderiv ℝ f x)) := by
  apply from_evaluations
  intro v
  have d : ContDiff ℝ ∞ (fderiv ℝ f) := df.fderiv_right (by simp)
  exact eval_smooth (v := fun x i => fderiv ℝ f x (v i)) (h.comp df)
    (fun i => d.clm_apply contDiff_const)


end

section

theorem closed_domain (n : ℕ) : IsClosed (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  have h : OMA.S_wp_hodge_conjecture.stdSimplex n = (⋂ j : Fin n, {u : Param n | 0 ≤ u j}) ∩
      {u : Param n | ∑ j, u j ≤ 1} := by
    ext u
    simp [OMA.S_wp_hodge_conjecture.stdSimplex]
  rw [h]
  exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
    (isClosed_le (continuous_finsetSum Finset.univ fun j _ => continuous_apply j) continuous_const)

theorem compact_domain (n : ℕ) : IsCompact (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  apply (show IsCompact (Icc (0 : Param n) 1) from isCompact_Icc).of_isClosed_subset (closed_domain n)
  intro u hu
  refine ⟨hu.1, fun j => ?_⟩
  exact (Finset.single_le_sum (fun i _ => hu.1 i) (Finset.mem_univ j)).trans hu.2


variable {n : ℕ}

lemma convex_domain : Convex ℝ (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  intro x hx y hy a b ha hb hab
  constructor
  · exact fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
      (mul_le_mul_of_nonneg_left hy.2 hb)).trans (by simpa using hab.le)

lemma inside_ae : ∀ᵐ x ∂volume.restrict (OMA.S_wp_hodge_conjecture.stdSimplex n), x ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  rw [ae_restrict_iff' (closed_domain _).measurableSet]
  have hf : ∀ᵐ x : Param n, x ∉ frontier (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
    rw [ae_iff]
    simpa using (convex_domain (n := n)).addHaar_frontier volume
  exact hf.mono fun x h hx => by
    by_contra hn
    exact h ⟨subset_closure hx,hn⟩


lemma period_formula {N : ℕ} (η : AmbientForm (HSpace N) n) (s : Simplex n (HSpace N))
    (g : Param n → HSpace N) (hg : ContDiff ℝ ∞ g)
    (he : ∀ t : BarySimplex n, g (fun i => t.val i.succ) = s t) :
    simplexPeriod η s = ∫ x in OMA.S_wp_hodge_conjecture.stdSimplex n,
      η (g x) (fun i => fderiv ℝ g x (Pi.single i (1:ℝ))) := by
  have hs : IsSmoothSimplex s := ⟨g,contDiff_infty.mp hg,he⟩
  have same : EqOn (simplexExtension s) g (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
    intro u hu
    let t : BarySimplex n :=
      ⟨Fin.cons (1 - ∑ i, u i) u, fun i => Fin.cases (sub_nonneg.mpr hu.2)
        (fun i => hu.1 i) i, by
          simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
          exact sub_add_cancel _ _⟩
    have e : (fun i => t.val i.succ) = u := by
      funext i
      exact Fin.cons_succ (α := fun _ : Fin (n+1) => ℝ) (1 - ∑ b, u b) u i
    rw [simplexExtension, dif_pos hs]
    simpa only [e] using (hs.choose_spec.2 t).trans (he t).symm
  apply integral_congr_ae
  filter_upwards [inside_ae (n := n)] with x hx
  have germ : simplexExtension s =ᶠ[𝓝 x] g :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hx) fun _ h => same (interior_subset h)
  simp only [germ.eq_of_nhds,germ.fderiv_eq]

end

section
variable {n N q : ℕ} {c : Chain q (HSpace n)}

lemma smooth_push {F : C(HSpace n,HSpace N)} (d : ContDiff ℝ ∞ F)
    (hs : IsSmoothChain c) :
    IsSmoothChain (Finsupp.mapDomain (fun s : Simplex q (HSpace n) => F.comp s) c) := by
  classical
  intro s h
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr h))
  obtain ⟨g,dg,e⟩ := hs u (Finsupp.mem_support_iff.mp hu)
  exact ⟨F ∘ g,contDiff_infty.mp (d.comp (contDiff_infty.mpr dg)),fun t => congrArg F (e t)⟩

theorem simplex_push {F : C(HSpace n,HSpace N)} (d : ContDiff ℝ ∞ F)
    {s : Simplex q (HSpace n)} (hs : IsSmoothSimplex s) (a : AmbientForm (HSpace N) q) :
    simplexPeriod a (F.comp s) = simplexPeriod (fun x => (a (F x)).compContinuousLinearMap (fderiv ℝ F x)) s := by
  obtain ⟨g,h,e⟩ := hs
  have dg := contDiff_infty.mpr h
  rw [period_formula a (F.comp s) (F ∘ g) (d.comp dg) (fun t => congrArg F (e t)),
    period_formula _ _ _ dg e]
  apply integral_congr_ae
  filter_upwards with t
  rw [fderiv_comp _ (d.differentiable (by simp) _) (dg.differentiable (by simp) _)]
  rfl

theorem period_push {F : C(HSpace n,HSpace N)} (d : ContDiff ℝ ∞ F)
    (hs : IsSmoothChain c) (a : AmbientForm (HSpace N) q) :
    period a (Finsupp.mapDomain (fun s : Simplex q (HSpace n) => F.comp s) c) =
      period (fun x => (a (F x)).compContinuousLinearMap (fderiv ℝ F x)) c := by
  unfold period
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_mul])]
  unfold Finsupp.sum
  apply Finset.sum_congr rfl
  intro s m
  dsimp only
  rw [simplex_push d (hs s (Finsupp.mem_support_iff.mp m))]

end

section
variable {n q : ℕ}

lemma integrable_simplex {α : AmbientForm (HSpace n) q}
    (d : ContDiff ℝ ∞ α) (s : Simplex q (HSpace n)) :
    IntegrableOn (fun x => α (simplexExtension s x)
      (fun i => fderiv ℝ (simplexExtension s) x (Pi.single i (1:ℝ))))
      (OMA.S_wp_hodge_conjecture.stdSimplex q) := by
  have dg : ContDiff ℝ ∞ (simplexExtension s) := by
    unfold simplexExtension
    split_ifs with hs
    · exact contDiff_infty.mpr hs.choose_spec.1
    · exact contDiff_const
  have h := back_smooth dg d
  exact ((ContinuousAlternatingMap.apply ℝ (Param q) ℂ
    (fun i => Pi.single i (1:ℝ))).continuous.comp h.continuous).continuousOn.integrableOn_compact
      (compact_domain q)

lemma period_add {α β : AmbientForm (HSpace n) q}
    (a : ContDiff ℝ ∞ α) (b : ContDiff ℝ ∞ β) (c : Chain q (HSpace n)) :
    period (α + β) c = period α c + period β c := by
  have eq (s : Simplex q (HSpace n)) :
      simplexPeriod (α + β) s = simplexPeriod α s + simplexPeriod β s := by
    exact integral_add (integrable_simplex a s) (integrable_simplex b s)
  simp only [period,Finsupp.sum,eq,mul_add,Finset.sum_add_distrib]

lemma period_scale (r : ℚ) (α : AmbientForm (HSpace n) q) (c : Chain q (HSpace n)) :
    period ((r:ℝ) • α) c = (r:ℂ) * period α c := by
  have eq (s : Simplex q (HSpace n)) :
      simplexPeriod ((r:ℝ) • α) s = (r:ℂ) * simplexPeriod α s := by
    unfold simplexPeriod
    simp only [Pi.smul_apply,ContinuousAlternatingMap.smul_apply,Complex.real_smul,Complex.ofReal_ratCast]
    exact integral_const_mul _ _
  simp only [period,Finsupp.sum,eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  exact mul_left_comm _ _ _

lemma period_zero (c : Chain q (HSpace n)) :
    period (0 : AmbientForm (HSpace n) q) c = 0 := by
  simp [period,Finsupp.sum,simplexPeriod]

end

end FreeProjective
end
end

-- Retraction
section
/-!
# Smooth retractions and the natural homotopy formula

The following sections are reused from the merged proof for
wp-hodge-conjecture.R3.H2.R1.H1 by @William7743, Git blob
3cd76b4de30d8018b21e6487025217abea78a19d. The W863 sections are
adapted from @tharunekam's R2.H2. Projector lemmas credit
@AnilAlapati and @matthewalbert-tech. These sources are available
under Apache 2.0 at commit e60c83cdb21abe8325079aff306d774a0a2c48eb.
Here we omit Rips rounding and the subdivision sections. We use
Bernstein approximation on the original simplices.
-/

namespace FiniteCycleTemplates
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean (via LTS Wiki)
namespace PairCompact
open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators
private theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

private theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

private theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L4501-L4546 (via LTS Wiki)
-- Adapted to local definitions with a direct continuity proof.
open Metric in
private lemma projective_compact {n : ℕ} {X : Set (HSpace n)} (h : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨S, hom, describes⟩ := h
  let Z : Set (Fin (n+1) → ℂ) := {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}
  have closed : IsClosed Z := by
    have e : Z = ⋂ p : S, {z | MvPolynomial.eval z p.val = 0} := by
      ext z
      simp [Z]
    rw [e]
    exact isClosed_iInter fun p => isClosed_eq p.val.continuous_eval continuous_const
  have image : projPt '' (sphere 0 1 ∩ Z) = X := by
    ext x
    constructor
    · rintro ⟨z, ⟨hs, hz⟩, rfl⟩
      have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hs
      exact (describes _).mpr ⟨z, fun he => by simp [he] at norm_one, rfl, hz⟩
    · intro hx
      obtain ⟨z, hz, hproj, hzero⟩ := (describes x).mp hx
      let a : ℂ := (‖z‖ : ℂ)⁻¹
      have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast hz')
      have normalized : ‖a • z‖ = 1 := by
        rw [norm_smul]
        simp only [a, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          inv_mul_cancel₀ hz']
      refine ⟨a • z, ⟨?_, ?_⟩, ?_⟩
      · simpa only [mem_sphere, dist_zero_right] using normalized
      · intro p hp
        obtain ⟨d, hd⟩ := hom p hp
        rw [eval_smul hd, hzero p hp, mul_zero]
      · exact (projPt_smul z ha).trans hproj
  rw [← image]
  apply ((isCompact_sphere (0 : Fin (n+1) → ℂ) 1).inter_right closed).image_of_continuousOn
  intro z hz
  have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.1
  have nz : z ≠ 0 := fun he => by simp [he] at norm_one
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)

end PairCompact

-- W863CompactRetraction
/- Globalizing local smooth retractions of a compact subset of a vector space. -/
namespace W863CompactRetraction

open Set Filter Metric
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extend a local retraction to a smooth ambient map. It fixes all of X and
sends a neighborhood of the chosen center into X. -/
private theorem cutoff_patch [FiniteDimensional ℝ E] {X V : Set E} {p : E} (hV : IsOpen V)
    (hp : p ∈ V) (r : E → E) (hr : ContDiffOn ℝ ∞ r V) (into : MapsTo r V X)
    (fixes : ∀ y ∈ V, y ∈ X → r y = y) :
    ∃ F : E → E, ContDiff ℝ ∞ F ∧ (∀ y ∈ X, F y = y) ∧
      ∀ᶠ y in 𝓝 p, F y ∈ X := by
  obtain ⟨a, ha, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hp)
  let χ : ContDiffBump p := ⟨a / 2, a, half_pos ha, half_lt_self ha⟩
  let F : E → E := fun y => y + χ y • (r y - y)
  have off (y : E) (hy : y ∉ closedBall p a) : F y = y := by
    have hz : χ y = 0 := χ.zero_of_le_dist (le_of_lt (lt_of_not_ge hy))
    simp only [F, hz, zero_smul, add_zero]
  refine ⟨F, contDiff_iff_contDiffAt.mpr ?_, ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ V
    · exact contDiffAt_id.add (χ.contDiff.contDiffAt.smul
        ((hr.contDiffAt (hV.mem_nhds hy)).sub contDiffAt_id))
    · have hclosed : y ∉ closedBall p a := fun h => hy (hball h)
      apply contDiffAt_id.congr_of_eventuallyEq
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hclosed] with z hz
      exact off z hz
  · intro y hy
    by_cases hv : y ∈ V
    · simp only [F, fixes y hv hy, sub_self, smul_zero, add_zero]
    · exact off y (fun h => hv (hball h))
  · filter_upwards [χ.eventuallyEq_one, hV.mem_nhds hp] with y hχ hy
    change χ y = 1 at hχ
    have hv : F y = r y := by
      simp only [F, hχ, one_smul]
      abel
    rw [hv]
    exact into hy

/-- For finitely many smooth maps fixing X, compose them in any order.
Near x, a patch that reaches X still reaches it after all earlier and later maps. -/
private theorem finite_patches {I : Type*} (X : Set E) (F : I → E → E)
    (smooth : ∀ i, ContDiff ℝ ∞ (F i)) (fixes : ∀ i, ∀ y ∈ X, F i y = y) (s : Finset I) :
    ∃ R : E → E, ContDiff ℝ ∞ R ∧ (∀ y ∈ X, R y = y) ∧
      ∀ i ∈ s, ∀ x ∈ X, (∀ᶠ y in 𝓝 x, F i y ∈ X) → ∀ᶠ y in 𝓝 x, R y ∈ X := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, contDiff_id, fun _ _ => rfl, by simp⟩
  | @insert i s _hi ih =>
    obtain ⟨R, hr, hfix, hits⟩ := ih
    refine ⟨F i ∘ R, (smooth i).comp hr, ?_, ?_⟩
    · intro y hy
      exact (congrArg (F i) (hfix y hy)).trans (fixes i y hy)
    · intro j hj x hx reach
      rcases Finset.mem_insert.mp hj with hji | hj
      · rw [hji] at reach
        have hnear : ∀ᶠ y in 𝓝 (R x), F i y ∈ X := by rwa [hfix x hx]
        exact hr.continuous.continuousAt hnear
      · filter_upwards [hits j hj x hx reach] with y hy
        change F i (R y) ∈ X
        rwa [fixes i (R y) hy]

/-- Compactness globalizes pointwise local ambient retractions. The resulting
map is smooth on the entire ambient space and retracts an open neighborhood. -/
private theorem of_local [FiniteDimensional ℝ E] {X : Set E} (compact : IsCompact X)
    (loc : ∀ p : X, ∃ V : Set E, IsOpen V ∧ p.val ∈ V ∧ ∃ r : E → E,
      ContDiffOn ℝ ∞ r V ∧ MapsTo r V X ∧ ∀ y ∈ V, y ∈ X → r y = y) :
    ∃ R : E → E, ContDiff ℝ ∞ R ∧ (∀ y ∈ X, R y = y) ∧
      ∃ U : Set E, IsOpen U ∧ X ⊆ U ∧ MapsTo R U X := by
  classical
  have patches (p : X) : ∃ F : E → E, ContDiff ℝ ∞ F ∧
      (∀ y ∈ X, F y = y) ∧ ∀ᶠ y in 𝓝 p.val, F y ∈ X := by
    obtain ⟨V,ho,hp,r,hr,hm,hf⟩ := loc p
    exact cutoff_patch ho hp r hr hm hf
  choose F smooth fixes reaches using patches
  let O (i : X) := interior (F i ⁻¹' X)
  have cover : X ⊆ ⋃ i : X, O i := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩, mem_interior_iff_mem_nhds.mpr (reaches ⟨x,hx⟩)⟩
  obtain ⟨s,hs⟩ := compact.elim_finite_subcover O (fun _ => isOpen_interior) cover
  obtain ⟨R,hr,hfix,hits⟩ := finite_patches X F smooth fixes s
  refine ⟨R,hr,hfix,interior (R ⁻¹' X),isOpen_interior,?_,fun _ hy => (interior_subset (s := R ⁻¹' X)) hy⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨his,hi⟩ := mem_iUnion.mp hi
  exact mem_interior_iff_mem_nhds.mpr (hits i his x hx (mem_interior_iff_mem_nhds.mp hi))

end W863CompactRetraction

-- W863SmoothChartLift
/- Higher regularity of a continuous lift through an immersion. The projected
chart is locally invertible by the ordinary inverse function theorem on the
chart parameter space. The intrinsic coordinate map of a registered chart is
only assumed continuous. -/

namespace W863SmoothChartLift

open OMA.S_wp_hodge_conjecture
open Filter Set
open scoped Topology ContDiff BigOperators

section Lift

variable {A P E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive-order local lift theorem. Only continuity at the base point is
needed to enter the domain of the inverse. A complete chart parameter space
suffices even when the ambient normed space is not complete. -/
private theorem contDiffAt_lift {r : ℕ∞ω} (hr : r ≠ 0)
    {f : P → E} {g : A → E} {v : A → P} {x : A}
    (hf : ContDiffAt ℝ r f (v x)) (hg : ContDiffAt ℝ r g x)
    (hv : ContinuousAt v x) (he : f ∘ v =ᶠ[𝓝 x] g)
    (L : E →L[ℝ] P) (left : Function.LeftInverse L (fderiv ℝ f (v x))) :
    ContDiffAt ℝ r v x := by
  let q : P → P := fun u => L (f u)
  have hq : ContDiffAt ℝ r q (v x) := L.contDiff.contDiffAt.comp (v x) hf
  have hid : L.comp (fderiv ℝ f (v x)) =
      (ContinuousLinearEquiv.refl ℝ P : P →L[ℝ] P) := by
    ext a
    exact left a
  have dq : HasFDerivAt q (ContinuousLinearEquiv.refl ℝ P : P →L[ℝ] P) (v x) := by
    rw [← hid]
    exact L.hasFDerivAt.comp (v x) (hf.differentiableAt hr).hasFDerivAt
  let inv := hq.localInverse dq hr
  have section_eq : ∀ᶠ y in 𝓝 (v x), inv (q y) = y :=
    (hq.hasStrictFDerivAt' dq hr).eventually_left_inverse
  have point : f (v x) = g x := he.self_of_nhds
  have hi : ContDiffAt ℝ r inv (L (g x)) := by
    rw [← point]
    exact hq.to_localInverse dq hr
  have local_eq : v =ᶠ[𝓝 x] fun y => inv (L (g y)) := by
    filter_upwards [hv section_eq, he] with y hy hey
    change f (v y) = g y at hey
    rw [← hey]
    exact hy.symm
  exact (hi.comp x (L.contDiff.contDiffAt.comp x hg)).congr_of_eventuallyEq local_eq

/-- All orders, including zero. In this formulation the local lift is
continuous on a neighborhood, precisely the zero-order regularity predicate. -/
private theorem contDiffAt_lift_all {r : ℕ∞ω} {f : P → E} {g : A → E} {v : A → P} {x : A}
    (hf : ContDiffAt ℝ r f (v x)) (hg : ContDiffAt ℝ r g x)
    (hv : ContDiffAt ℝ 0 v x) (he : f ∘ v =ᶠ[𝓝 x] g)
    (L : E →L[ℝ] P) (left : Function.LeftInverse L (fderiv ℝ f (v x))) :
    ContDiffAt ℝ r v x := by
  rcases eq_or_ne r 0 with rfl | hr
  · exact hv
  · exact contDiffAt_lift hr hf hg hv.continuousAt he L left

private theorem contDiffAt_lift_of_injective [FiniteDimensional ℝ E] {r : ℕ∞ω} (hr : r ≠ 0)
    {f : P → E} {g : A → E} {v : A → P} {x : A}
    (hf : ContDiffAt ℝ r f (v x)) (hg : ContDiffAt ℝ r g x)
    (hv : ContinuousAt v x) (he : f ∘ v =ᶠ[𝓝 x] g)
    (inj : Function.Injective (fderiv ℝ f (v x))) : ContDiffAt ℝ r v x := by
  obtain ⟨L, left⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional inj
  exact contDiffAt_lift hr hf hg hv he L left

end Lift

/-- The registered homogeneous-coordinate projector is real smooth at every
nonzero vector. This coordinate formula holds in all ambient dimensions. -/
private theorem contDiffAt_projPt {n : ℕ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0) (r : ℕ∞ω) :
    ContDiffAt ℝ r (projPt (n := n)) z := by
  apply contDiffAt_pi.mpr
  intro ij
  change ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ =>
    w ij.1 * star (w ij.2) / (∑ i, w i * star (w i))) z
  have coord (i : Fin (n+1)) : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => w i) z := by
    fun_prop
  have conj (i : Fin (n+1)) : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => star (w i)) z :=
    Complex.conjCLE.contDiff.contDiffAt.comp z (coord i)
  have den : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => ∑ i, w i * star (w i)) z :=
    ContDiffAt.sum fun i _ => (coord i).mul (conj i)
  simpa only [div_eq_mul_inv] using
    ((coord ij.1).mul (conj ij.2)).mul (den.fun_inv (PairCompact.normSum_ne_zero' hz))

private theorem projected_chart {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
    {z : HChartSpace d → Fin (n+1) → ℂ} (hl : HolLiftInto X U z)
    {p : HChartSpace d} (hp : p ∈ U) {r : ℕ∞ω} (hz : ContDiffAt ℝ r z p) :
    ContDiffAt ℝ r (fun t => projPt (z t)) p :=
  (contDiffAt_projPt (hl.2.2 p hp).1 r).comp p hz

end W863SmoothChartLift

namespace W863ProjectiveCompact
open OMA.S_wp_hodge_conjecture
private theorem smoothProj_compact {n d : ℕ} {X : Set (HSpace n)}
    (h : SmoothProj n d X) : IsCompact X :=
  PairCompact.projective_compact h.1
end W863ProjectiveCompact

-- W863CoordinateCauchy
/- A single Cauchy circle computes all coordinate derivatives at all nearby
centers. The integrals take values in a complete complex normed space. -/

namespace W863CoordinateCauchy

open Set Metric Complex
open scoped Real

variable {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

private theorem line_derivative (y v : A) (t : ℂ) :
    HasDerivAt (fun w : ℂ => y + w • v) v t := by
  have linear : HasDerivAt (fun w : ℂ => w • v) v t := by
    have asFun : (⇑(ContinuousLinearMap.toSpanSingleton ℂ v) : ℂ → A) =
        (fun w : ℂ => w • v) := by
      funext w
      exact ContinuousLinearMap.toSpanSingleton_apply ℂ v w
    have deriv : HasDerivAt (ContinuousLinearMap.toSpanSingleton ℂ v) v t := by
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        (ContinuousLinearMap.toSpanSingleton ℂ v).hasDerivAt (x := t)
    rw [asFun] at deriv
    exact deriv
  exact linear.const_add y

/-- One-variable Cauchy applied to a complex line in an open domain. -/
private theorem directional {U : Set A} (ho : IsOpen U) {f : A → F}
    (hf : DifferentiableOn ℂ f U) (y v : A) {R : ℝ} (hR : 0 < R)
    (inside : ∀ t ∈ closedBall (0 : ℂ) R, y + t • v ∈ U) :
    (∮ t in C(0, R), (1 / t^2) • f (y + t • v)) =
      (2 * π * I) • fderiv ℂ f y v := by
  have hy : y ∈ U := by simpa using inside 0 (mem_closedBall_self hR.le)
  have slice : DifferentiableOn ℂ (fun t : ℂ => f (y + t • v)) (closedBall 0 R) :=
    hf.comp (fun t _ => (line_derivative y v t).differentiableAt.differentiableWithinAt) inside
  have hfy : HasFDerivAt f (fderiv ℂ f y) (y + (0 : ℂ) • v) := by
    simpa using (hf.differentiableAt (ho.mem_nhds hy)).hasFDerivAt
  have derivative : HasDerivAt (fun t : ℂ => f (y + t • v)) (fderiv ℂ f y v) 0 :=
    hfy.comp_hasDerivAt 0 (line_derivative y v 0)
  simpa only [sub_zero, derivative.deriv] using
    (DifferentiableOn.deriv_eq_smul_circleIntegral hR slice)

/-- The same radius works uniformly over all nearby centers and all vectors
in the closed unit ball, in any complex normed source. -/
private theorem uniform_ball {U : Set A} (ho : IsOpen U) {f : A → F}
    (hf : DifferentiableOn ℂ f U) {x : A} (hx : x ∈ U) :
    ∃ R : ℝ, 0 < R ∧ ∀ y ∈ ball x R, ∀ v : A, ‖v‖ ≤ 1 →
      (∀ t ∈ closedBall (0 : ℂ) R, y + t • v ∈ U) ∧
      (∮ t in C(0, R), (1 / t^2) • f (y + t • v)) =
        (2 * π * I) • fderiv ℂ f y v := by
  obtain ⟨b, hb, hball⟩ := Metric.isOpen_iff.mp ho x hx
  refine ⟨b/2, half_pos hb, ?_⟩
  intro y hy v hv
  have inside (t : ℂ) (ht : t ∈ closedBall (0 : ℂ) (b/2)) : y + t • v ∈ U := by
    have ht' : ‖t‖ ≤ b/2 := by simpa only [mem_closedBall, dist_zero_right] using ht
    have hy' : ‖y-x‖ < b/2 := by simpa only [mem_ball, dist_eq_norm] using hy
    have htv : ‖t • v‖ ≤ b/2 := calc
      ‖t • v‖ ≤ ‖t‖ * ‖v‖ := norm_smul_le _ _
      _ ≤ ‖t‖ * 1 := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
      _ ≤ b/2 := by rwa [mul_one]
    apply hball
    rw [mem_ball, dist_eq_norm, show y + t • v - x = (y-x) + t • v by abel]
    exact (norm_add_le _ _).trans_lt (by linarith)
  exact ⟨inside, directional ho hf y v (half_pos hb) inside⟩

/-- In a finite product the coordinate vectors have norm one for the actual
Pi supremum norm. Both the center and index may vary with a single radius. -/
private theorem coordinates {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) {x : Fin d → ℂ} (hx : x ∈ U) :
    ∃ R : ℝ, 0 < R ∧ ∀ y ∈ ball x R, ∀ i : Fin d,
      (∀ t ∈ closedBall (0 : ℂ) R, y + t • Pi.single i (1 : ℂ) ∈ U) ∧
      (∮ t in C(0, R), (1 / t^2) • f (y + t • Pi.single i (1 : ℂ))) =
        (2 * π * I) • fderiv ℂ f y (Pi.single i (1 : ℂ)) := by
  obtain ⟨R, hR, h⟩ := uniform_ball ho hf hx
  exact ⟨R, hR, fun y hy i => h y hy _ (by simp [Pi.norm_single])⟩

/-- Normalization used when differentiating the circle expression in the
center. The circle never passes through zero. -/
private theorem normalized {U : Set A} (ho : IsOpen U) {f : A → F}
    (hf : DifferentiableOn ℂ f U) (y v : A) {R : ℝ} (hR : 0 < R)
    (inside : ∀ t ∈ closedBall (0 : ℂ) R, y + t • v ∈ U) :
    fderiv ℂ f y v = (2 * π * I)⁻¹ •
      (∮ t in C(0, R), (1 / t^2) • f (y + t • v)) := by
  rw [directional ho hf y v hR inside, smul_smul, inv_mul_cancel₀ two_pi_I_ne_zero, one_smul]

end W863CoordinateCauchy

-- W863HolomorphicC1
/- Local continuity of the first complex derivatives without a prior C¹
hypothesis. On a fixed circle the angular integrand is jointly continuous in
the center and the angle. The fixed-interval parameter integral is continuous. -/

namespace W863HolomorphicC1

open Set Metric Complex MeasureTheory
open scoped Real ContDiff Topology BigOperators

variable {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- Joint continuity under the angular integral for the actual Cauchy kernel. -/
private theorem continuous_circle {U B : Set A} {f : A → F} (hf : ContinuousOn f U)
    (v : A) {R : ℝ} (hR : 0 < R)
    (inside : ∀ y ∈ B, ∀ t ∈ closedBall (0 : ℂ) R, y + t • v ∈ U) :
    ContinuousOn (fun y => ∮ t in C(0, R), (1 / t^2) • f (y + t • v)) B := by
  let z : B × ℝ → ℂ := fun p => circleMap 0 R p.2
  let S : B × ℝ → A := fun p => p.1.val + z p • v
  have cz : Continuous z := (continuous_circleMap 0 R).comp continuous_snd
  have cs : Continuous S := (continuous_subtype_val.comp continuous_fst).add
    (cz.smul continuous_const)
  have image (p : B × ℝ) : S p ∈ U := inside p.1 p.1.property _
    (sphere_subset_closedBall (circleMap_mem_sphere 0 hR.le p.2))
  have cf : Continuous (fun p : B × ℝ => f (S p)) := hf.comp_continuous cs image
  have cn (p : B × ℝ) : z p ≠ 0 := circleMap_ne_center hR.ne'
  have ck : Continuous (fun p : B × ℝ => (1 : ℂ) / (z p)^2) :=
    continuous_const.div (cz.pow 2) (fun p => pow_ne_zero _ (cn p))
  let I₀ := fun (y : B) (t : ℝ) =>
    (z (y,t) * I) • (((1 : ℂ) / (z (y,t))^2) • f (S (y,t)))
  have ci : Continuous I₀.uncurry :=
    (cz.mul continuous_const).smul (ck.smul cf)
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun y : B => ∫ t : ℝ in 0..2*π,
    deriv (circleMap 0 R) t • ((1 / (circleMap 0 R t)^2) • f (y.val + circleMap 0 R t • v)))
  simp only [deriv_circleMap]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ci 0 (2*π)

/-- Each fixed direction of norm at most one has a continuous directional
derivative on the entire open domain. -/
private theorem continuousAt_direction {U : Set A} (ho : IsOpen U) {f : A → F}
    (hf : DifferentiableOn ℂ f U) {x : A} (hx : x ∈ U) (v : A) (hv : ‖v‖ ≤ 1) :
    ContinuousAt (fun y => fderiv ℂ f y v) x := by
  obtain ⟨R, hR, h⟩ := W863CoordinateCauchy.uniform_ball ho hf hx
  have disks (y : A) (hy : y ∈ ball x R) := (h y hy v hv).1
  have circ := continuous_circle hf.continuousOn v hR disks
  have hcont : ContinuousOn (fun y => fderiv ℂ f y v) (ball x R) :=
    (continuousOn_const.smul circ).congr fun y hy =>
      W863CoordinateCauchy.normalized ho hf y v hR (disks y hy)
  exact hcont.continuousAt (ball_mem_nhds _ hR)

omit [CompleteSpace F] in
/-- Expand an arbitrary direction in the standard basis of the finite product. -/
private theorem expand {d : ℕ} (T : (Fin d → ℂ) →L[ℂ] F) (v : Fin d → ℂ) :
    T v = ∑ i, v i • T (Pi.single i (1 : ℂ)) := by
  have hv : v = ∑ i, v i • Pi.single i (1 : ℂ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    T v = T (∑ i, v i • Pi.single i (1 : ℂ)) := congrArg T hv
    _ = _ := by simp

private theorem continuousOn_direction {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) (v : Fin d → ℂ) :
    ContinuousOn (fun y => fderiv ℂ f y v) U := by
  apply continuousOn_of_forall_continuousAt
  intro x hx
  have hc (i : Fin d) : ContinuousAt (fun y => fderiv ℂ f y (Pi.single i (1 : ℂ))) x :=
    continuousAt_direction ho hf hx _ (by simp [Pi.norm_single])
  have sum : ContinuousAt (fun y => ∑ i : Fin d, v i • fderiv ℂ f y (Pi.single i (1 : ℂ))) x :=
    tendsto_finsetSum _ fun i _ => continuousAt_const.smul (hc i)
  exact sum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => expand (fderiv ℂ f y) v)

/-- Complex differentiability on the open domain implies C¹ in arbitrary finite
complex dimension. No smoothness of the derivative was assumed. -/
private theorem contDiffOn_one {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) : ContDiffOn ℂ 1 f U := by
  change ContDiffOn ℂ ((0 : ℕ∞ω) + 1) f U
  apply contDiffOn_succ_of_fderiv_apply hf (by simp)
  intro v
  rw [contDiffOn_zero]
  exact (continuousOn_direction ho hf v).congr fun x hx => by
    rw [fderivWithin_of_isOpen ho hx]

end W863HolomorphicC1

-- W863HolomorphicDerivative
/- Holomorphicity of the first coordinate derivative. Differentiate one fixed
Cauchy circle with respect to its complex center. A compact product of a
smaller closed center ball and the closed angular interval bounds all of
the operator-valued derivatives by one integrable constant. -/

namespace W863HolomorphicDerivative

open Set Metric Complex MeasureTheory Filter
open scoped Real Interval ContDiff Topology BigOperators

variable {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [ProperSpace A]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
private theorem differentiableAt_circle {U : Set A} (ho : IsOpen U) {f : A → F}
    (hf : DifferentiableOn ℂ f U) (hD : ContinuousOn (fderiv ℂ f) U)
    (x v : A) {R : ℝ} (hR : 0 < R)
    (inside : ∀ y ∈ ball x R, ∀ t ∈ closedBall (0 : ℂ) R, y + t • v ∈ U) :
    DifferentiableAt ℂ (fun y => ∮ t in C(0, R), (1 / t^2) • f (y + t • v)) x := by
  let z := circleMap 0 R
  let k : ℝ → ℂ := fun t => (z t * I) * (1 / (z t)^2)
  let F₀ : A → ℝ → F := fun y t => k t • f (y + z t • v)
  let F₁ : A → ℝ → A →L[ℂ] F := fun y t => k t • fderiv ℂ f (y + z t • v)
  have cz : Continuous z := continuous_circleMap 0 R
  have nz (t : ℝ) : z t ≠ 0 := circleMap_ne_center hR.ne'
  have ck : Continuous k := (cz.mul continuous_const).mul
    (continuous_const.div (cz.pow 2) (fun t => pow_ne_zero _ (nz t)))
  have inz (y : A) (hy : y ∈ ball x R) (t : ℝ) : y + z t • v ∈ U :=
    inside y hy _ (sphere_subset_closedBall (circleMap_mem_sphere 0 hR.le t))
  have c₀ (y : A) (hy : y ∈ ball x R) : Continuous (F₀ y) :=
    ck.smul (hf.continuousOn.comp_continuous
      (continuous_const.add (cz.smul continuous_const)) (inz y hy))
  have c₁ (y : A) (hy : y ∈ ball x R) : Continuous (F₁ y) :=
    ck.smul (hD.comp_continuous (continuous_const.add (cz.smul continuous_const)) (inz y hy))
  let K : Set (A × ℝ) := closedBall x (R/2) ×ˢ uIcc 0 (2*π)
  have compact : IsCompact K := (isCompact_closedBall x (R/2)).prod isCompact_uIcc
  have image : MapsTo (fun p : A × ℝ => p.1 + z p.2 • v) K U := by
    intro p hp
    exact inz p.1 ((mem_closedBall.mp hp.1).trans_lt (half_lt_self hR)) p.2
  have cprod : ContinuousOn (fun p : A × ℝ => F₁ p.1 p.2) K :=
    (ck.comp continuous_snd).continuousOn.smul (hD.comp
      (continuous_fst.add ((cz.comp continuous_snd).smul continuous_const)).continuousOn image)
  obtain ⟨M, hM⟩ := compact.exists_bound_of_continuousOn cprod
  have deriv_center (y : A) (hy : y ∈ ball x R) (t : ℝ) :
      HasFDerivAt (fun w => F₀ w t) (F₁ y t) y := by
    have trans : HasFDerivAt (fun w : A => w + z t • v) (ContinuousLinearMap.id ℂ A) y :=
      (hasFDerivAt_id y).add_const _
    have df := (hf.differentiableAt (ho.mem_nhds (inz y hy t))).hasFDerivAt
    simpa [F₀, F₁, Function.comp_def, Pi.smul_def] using (df.comp y trans).const_smul (k t)
  have smaller : ball x (R/2) ⊆ ball x R :=
    ball_subset_ball (half_le_self hR.le)
  have H : HasFDerivAt (fun y => ∫ t : ℝ in 0..2*π, F₀ y t)
      (∫ t : ℝ in 0..2*π, F₁ x t) x := by
    apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := F₀) (F' := F₁) (μ := volume) (bound := fun _ => M) (ball_mem_nhds x (half_pos hR))
    · filter_upwards [ball_mem_nhds x (half_pos hR)] with y hy
      exact (c₀ y (smaller hy)).aestronglyMeasurable
    · exact (c₀ x (mem_ball_self hR)).intervalIntegrable _ _
    · exact (c₁ x (mem_ball_self hR)).aestronglyMeasurable
    · exact Eventually.of_forall fun t ht y hy =>
        hM (y,t) ⟨ball_subset_closedBall hy, uIoc_subset_uIcc ht⟩
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun t _ y hy => deriv_center y (smaller hy) t
  change DifferentiableAt ℂ (fun y => ∫ t : ℝ in 0..2*π,
    deriv (circleMap 0 R) t •
      ((1 / (circleMap 0 R t)^2) • f (y + circleMap 0 R t • v))) x
  simp only [deriv_circleMap, smul_smul]
  exact H.differentiableAt

/-- The class of holomorphic maps on any open finite complex product is closed
under taking a first coordinate derivative. -/
private theorem coordinate {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) (i : Fin d) :
    DifferentiableOn ℂ (fun y => fderiv ℂ f y (Pi.single i (1 : ℂ))) U := by
  have hD := (W863HolomorphicC1.contDiffOn_one ho hf).continuousOn_fderiv_of_isOpen ho le_rfl
  intro x hx
  obtain ⟨R, hR, h⟩ := W863CoordinateCauchy.coordinates ho hf hx
  let v : Fin d → ℂ := Pi.single i 1
  have disks (y : Fin d → ℂ) (hy : y ∈ ball x R) := (h y hy i).1
  have dc := differentiableAt_circle ho hf hD x v hR disks
  have H := dc.const_smul ((2 * π * I)⁻¹)
  apply DifferentiableAt.differentiableWithinAt
  apply H.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds x hR] with y hy
  exact W863CoordinateCauchy.normalized ho hf y v hR (disks y hy)

end W863HolomorphicDerivative

-- W863HolomorphicCharts
/- All finite regularities for holomorphic maps on finite products of complex
lines. The only analytic induction step is closedness under a first coordinate
derivative. In particular the actual registered chart parametrizations are
smooth as real maps in every complex dimension. -/

namespace W863HolomorphicCharts

open OMA.S_wp_hodge_conjecture Set Filter
open scoped ContDiff Topology BigOperators

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

private theorem finite_order {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) (r : ℕ) :
    ContDiffOn ℂ r f U := by
  induction r generalizing f with
  | zero => exact contDiffOn_zero.mpr hf.continuousOn
  | succ r ih =>
    rw [Nat.cast_succ]
    apply contDiffOn_succ_of_fderiv_apply hf (by simp)
    intro v
    have each (i : Fin d) :
        ContDiffOn ℂ r (fun x => fderiv ℂ f x (Pi.single i (1 : ℂ))) U :=
      ih (f := fun x => fderiv ℂ f x (Pi.single i (1 : ℂ)))
        (W863HolomorphicDerivative.coordinate ho hf i)
    have total : ContDiffOn ℂ r
        (fun x => ∑ i : Fin d, v i • fderiv ℂ f x (Pi.single i (1 : ℂ))) U :=
      ContDiffOn.sum fun i _ => contDiffOn_const.smul (each i)
    exact total.congr fun x hx => by
      rw [fderivWithin_of_isOpen ho hx]
      exact W863HolomorphicC1.expand (fderiv ℂ f x) v

private theorem complex_smooth {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) : ContDiffOn ℂ ∞ f U :=
  contDiffOn_infty.mpr fun r => finite_order ho hf r

/-- Every registered holomorphic chart, including its real-projector
normalization, is smooth on its full open chart domain. -/
private theorem projected {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
    {z : HChartSpace d → Fin (n+1) → ℂ} (hl : HolLiftInto X U z) :
    ContDiffOn ℝ ∞ (fun p => projPt (z p)) U := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  apply W863SmoothChartLift.projected_chart hl hp
  exact (((complex_smooth hl.1 hl.2.1).restrict_scalars ℝ) p hp).contDiffAt (hl.1.mem_nhds hp)

/-- A smooth ambient map with a continuous local lift to a registered
immersed chart automatically has smooth chart coordinates. -/
private theorem lifted {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
    {z : HChartSpace d → Fin (n+1) → ℂ} (hl : HolLiftInto X U z)
    {G : A → HSpace n} {v : A → HChartSpace d} {x : A} (hp : v x ∈ U)
    (hG : ContDiffAt ℝ ∞ G x) (hv : ContinuousAt v x)
    (he : (fun p => projPt (z p)) ∘ v =ᶠ[𝓝 x] G)
    (inj : Function.Injective (fderiv ℝ (fun p => projPt (z p)) (v x))) :
    ContDiffAt ℝ ∞ v x :=
  W863SmoothChartLift.contDiffAt_lift_of_injective (by simp)
    ((projected hl _ hp).contDiffAt (hl.1.mem_nhds hp)) hG hv he inj

end W863HolomorphicCharts

-- W863ProjectiveAtlas
/- The actual underlying real smooth atlas on a registered smooth projective
set. It uses the subtype topology on X. The projectors and changes of chart
are real smooth; the model space has real dimension twice the chart dimension. -/

namespace W863ProjectiveAtlas

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology Manifold ContDiff

/-- Raw charts in the exact registered direction, together with a base point
that only totalizes the inverse outside the open parameter domain. -/
private structure Data {n : ℕ} (d : ℕ) (X : Set (HSpace n)) where
  base : X
  U : Set (HChartSpace d)
  V : Set (HSpace n)
  z : HChartSpace d → Fin (n+1) → ℂ
  coord : HSpace n → HChartSpace d
  lift : HolLiftInto X U z
  openV : IsOpen V
  base_mem : base.val ∈ V
  image : (fun t => projPt (z t)) '' U = X ∩ V
  continuousCoord : ContinuousOn coord (X ∩ V)
  left : ∀ p ∈ U, coord (projPt (z p)) = p
  injective : ∀ p ∈ U, Function.Injective (fderiv ℝ (fun t => projPt (z t)) p)

variable {n d : ℕ} {X : Set (HSpace n)}

namespace Data

private noncomputable def geom (c : Data d X) : HChartSpace d → HSpace n := fun t => projPt (c.z t)

private theorem section_on (c : Data d X) {x : HSpace n} (hx : x ∈ X ∩ c.V) :
    c.coord x ∈ c.U ∧ c.geom (c.coord x) = x := by
  rw [← c.image] at hx
  obtain ⟨p,hp,rfl⟩ := hx
  rw [c.left p hp]
  exact ⟨hp,rfl⟩

private theorem geom_mem (c : Data d X) {p : HChartSpace d} (hp : p ∈ c.U) :
    c.geom p ∈ X ∩ c.V := by
  rw [← c.image]
  exact ⟨p,hp,rfl⟩

end Data

private theorem exists_center (hX : SmoothProj n d X) (x : X) : ∃ c : Data d X, c.base = x := by
  obtain ⟨U,V,z,h,hl,ho,hx,hi,hc,hleft,hinj⟩ := hX.2.2 x.val x.property
  exact ⟨⟨x,U,V,z,h,hl,ho,hx,hi,hc,hleft,hinj⟩,rfl⟩

end W863ProjectiveAtlas

-- W863SimplexInterior
/- The affine coordinates used in simplexPeriod determine the original barycentric
point. Two extensions agreeing with the simplex consequently have the same germ
and the same derivative at each interior point of the affine simplex.

AscentSB, findings/hodge/Audit.lean at commit 1e79be8f4a9373432247a69fae3748a59f9046b6,
lines 176–219, previously proved barycentric existence and independence of the
integral from a smooth extension. Here the inverse in both directions and
the pointwise interior germ are exposed for use with the face maps. -/

namespace W863SimplexInterior

open OMA.S_wp_hodge_conjecture
open Filter
open scoped Topology BigOperators

private abbrev affine {j : ℕ} (t : BarySimplex j) : Param j := fun i => t.val i.succ

private theorem affine_mem {j : ℕ} (t : BarySimplex j) :
    affine t ∈ OMA.S_wp_hodge_conjecture.stdSimplex j := by
  refine ⟨fun i => t.property.1 i.succ, ?_⟩
  have total := t.property.2
  rw [Fin.sum_univ_succ] at total
  change (∑ i : Fin j, t.val i.succ) ≤ 1
  linarith [t.property.1 0]

/-- Restore the omitted zeroth barycentric coordinate as one minus the other
coordinates' sum. This also applies to the zero-dimensional simplex. -/
private noncomputable def bary {j : ℕ} (u : Param j)
    (hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex j) : BarySimplex j :=
  ⟨Fin.cons (1 - ∑ i, u i) u, fun i => Fin.cases (sub_nonneg.mpr hu.2)
    (fun i => hu.1 i) i, by
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      exact sub_add_cancel _ _⟩

private theorem affine_bary {j : ℕ} (u : Param j) (hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex j) :
    affine (bary u hu) = u := by
  funext i
  change Fin.cons (α := fun _ : Fin (j+1) => ℝ) (1 - ∑ b, u b) u i.succ = u i
  exact Fin.cons_succ (α := fun _ : Fin (j+1) => ℝ) (1 - ∑ b, u b) u i

private theorem bary_affine {j : ℕ} (t : BarySimplex j) : bary (affine t) (affine_mem t) = t := by
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun b => ?_) i
  · change 1 - (∑ b : Fin j, t.val b.succ) = t.val 0
    have total := t.property.2
    rw [Fin.sum_univ_succ] at total
    linarith
  · exact congrFun (affine_bary (affine t) (affine_mem t)) b

end W863SimplexInterior

-- W863ChartInverse
/- An inverse of an embedded smooth chart has a smooth ambient extension near
each point of its image. In particular, changing to chart coordinates preserves
the registration's global-extension notion of a smooth simplex, even on corners. -/

namespace W863ChartInverse

open Set Filter
open scoped Topology ContDiff
open OMA.S_wp_hodge_conjecture W863SimplexInterior

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Local inverse to an immersion, defined and smooth on an actual ambient
neighborhood. The C¹ inverse is C¹ throughout a neighborhood; there its
differential gives a left inverse pointwise, upgrading it to C∞ at every
point. Thus the smooth neighborhood does not shrink with the derivative order. -/
private theorem ambient_left_inverse {U : Set P} {f : P → E} (ho : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {p : P} (hp : p ∈ U)
    (inj : Function.Injective (fderiv ℝ f p)) :
    ∃ H : E → P, ∃ O ∈ 𝓝 (f p), ContDiffOn ℝ ∞ H O ∧
      ∀ᶠ a in 𝓝 p, H (f a) = a := by
  obtain ⟨L, left⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional inj
  let q : P → P := fun a => L (f a)
  have hq : ContDiffOn ℝ ∞ q U := L.contDiff.comp_contDiffOn hf
  have hf₁ := ((contDiffOn_infty.mp hf) 1).contDiffAt (ho.mem_nhds hp)
  have hq₁ := ((contDiffOn_infty.mp hq) 1).contDiffAt (ho.mem_nhds hp)
  have hid : L.comp (fderiv ℝ f p) = (ContinuousLinearEquiv.refl ℝ P : P →L[ℝ] P) := by
    ext a
    exact left a
  have dq : HasFDerivAt q (ContinuousLinearEquiv.refl ℝ P : P →L[ℝ] P) p := by
    rw [← hid]
    exact L.hasFDerivAt.comp p (hf₁.differentiableAt one_ne_zero).hasFDerivAt
  let e := hq₁.toOpenPartialHomeomorph q dq one_ne_zero
  have ps : p ∈ e.source := hq₁.mem_toOpenPartialHomeomorph_source dq one_ne_zero
  have pt : q p ∈ e.target := hq₁.image_mem_toOpenPartialHomeomorph_target dq one_ne_zero
  have inv₁ : ContDiffAt ℝ 1 (e.symm : P → P) (q p) := hq₁.to_localInverse dq one_ne_zero
  have intoU : ∀ᶠ y in 𝓝 (q p), e.symm y ∈ U := by
    apply e.continuousAt_symm pt
    have hbase : e.symm (q p) = p := e.left_inv ps
    rw [hbase]
    exact ho.mem_nhds hp
  have smooth : ∀ᶠ y in 𝓝 (q p), ContDiffAt ℝ ∞ (e.symm : P → P) y := by
    filter_upwards [e.open_target.mem_nhds pt, intoU, inv₁.eventually (by norm_num)] with y hy hU h₁
    have back : q (e.symm y) = y := e.right_inv hy
    have hqa := hq.contDiffAt (ho.mem_nhds hU)
    have hqa₁ := ((contDiffOn_infty.mp hq) 1).contDiffAt (ho.mem_nhds hU)
    have invD : HasFDerivAt (e.symm : P → P) (fderiv ℝ (e.symm : P → P) y) (q (e.symm y)) := by
      rw [back]
      exact (h₁.differentiableAt one_ne_zero).hasFDerivAt
    have leftGerm : (e.symm : P → P) ∘ q =ᶠ[𝓝 (e.symm y)] id := e.eventually_left_inverse' hy
    have compD := invD.comp (e.symm y) (hqa₁.differentiableAt one_ne_zero).hasFDerivAt
    have eqD := (compD.congr_of_eventuallyEq leftGerm.symm).fderiv
    rw [fderiv_id] at eqD
    have invL : Function.LeftInverse (fderiv ℝ (e.symm : P → P) y) (fderiv ℝ q (e.symm y)) :=
      fun a => congrArg (fun T : P →L[ℝ] P => T a) eqD.symm
    exact W863SmoothChartLift.contDiffAt_lift_all hqa contDiffAt_id
      (h₁.of_le (by norm_num)) (e.eventually_right_inverse hy) _ invL
  let H : E → P := (e.symm : P → P) ∘ L
  have pulled : ∀ᶠ x in 𝓝 (f p), ContDiffAt ℝ ∞ (e.symm : P → P) (L x) :=
    L.continuous.continuousAt smooth
  have good : ∀ᶠ x in 𝓝 (f p), ContDiffAt ℝ ∞ H x :=
    pulled.mono fun x hx => hx.comp x L.contDiff.contDiffAt
  exact ⟨H, {x | ContDiffAt ℝ ∞ H x}, good, fun x hx => (show ContDiffAt ℝ ∞ H x from hx).contDiffWithinAt,
    e.eventually_left_inverse ps⟩

/-- The ambient extension agrees with the given continuous chart inverse on a
relative neighborhood in the chart image. -/
private theorem relative_inverse {U : Set P} {f : P → E} {h : E → P} (ho : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {p : P} (hp : p ∈ U)
    (inj : Function.Injective (fderiv ℝ f p)) (hh : ContinuousOn h (f '' U))
    (left : ∀ a ∈ U, h (f a) = a) :
    ∃ H : E → P, ∃ O ∈ 𝓝 (f p), ContDiffOn ℝ ∞ H O ∧ H =ᶠ[𝓝[f '' U] (f p)] h := by
  obtain ⟨H, O, hO, hd, hloc⟩ := ambient_left_inverse ho hf hp inj
  refine ⟨H, O, hO, hd, ?_⟩
  have hm : f p ∈ f '' U := ⟨p, hp, rfl⟩
  have atH : ∀ᶠ a in 𝓝 (h (f p)), H (f a) = a := by rwa [left p hp]
  filter_upwards [(hh (f p) hm).tendsto atH, self_mem_nhdsWithin] with y hy hY
  obtain ⟨a, ha, rfl⟩ := hY
  change H (f (h (f a))) = h (f a) at hy
  simpa only [left a ha] using hy

end W863ChartInverse

-- W863ProjectiveRetraction
/- A smooth ambient map retracting a whole neighborhood of each registered
smooth projective set. The retraction is produced from the registered charts. -/
namespace W863ProjectiveRetraction

open Set Filter
open scoped Topology ContDiff
open OMA.S_wp_hodge_conjecture

variable {n d : ℕ} {X : Set (HSpace n)}

/-- Local chart coordinates extend off X near the chart center. After shrinking,
postcomposing them with the chart gives a local ambient retraction. -/
private theorem chart_retraction (c : W863ProjectiveAtlas.Data d X) :
    ∃ V : Set (HSpace n), IsOpen V ∧ c.base.val ∈ V ∧ ∃ r : HSpace n → HSpace n,
      ContDiffOn ℝ ∞ r V ∧ MapsTo r V X ∧ ∀ y ∈ V, y ∈ X → r y = y := by
  let x := c.base.val
  have hx : x ∈ X ∩ c.V := ⟨c.base.property,c.base_mem⟩
  obtain ⟨hp,hbase⟩ := c.section_on hx
  have image : c.geom '' c.U = X ∩ c.V := c.image
  have sm : ContDiffOn ℝ ∞ c.geom c.U := W863HolomorphicCharts.projected c.lift
  have cc : ContinuousOn c.coord (c.geom '' c.U) := by
    rw [image]
    exact c.continuousCoord
  obtain ⟨H,O,hO,hd,eqn⟩ := W863ChartInverse.relative_inverse
    c.lift.1 sm hp (c.injective _ hp) cc c.left
  rw [hbase] at hO eqn
  have hximg : x ∈ c.geom '' c.U := by
    rw [image]
    exact hx
  have agrees : ∀ᶠ y in 𝓝 x, y ∈ c.geom '' c.U → H y = c.coord y :=
    eventually_nhdsWithin_iff.mp eqn
  have hcenter : H x = c.coord x := agrees.self_of_nhds hximg
  have intoU : ∀ᶠ y in 𝓝 x, H y ∈ c.U := by
    apply (hd.contDiffAt hO).continuousAt
    rw [hcenter]
    exact c.lift.1.mem_nhds hp
  let S := {y : HSpace n | y ∈ O ∧ H y ∈ c.U ∧ y ∈ c.V ∧
    (y ∈ c.geom '' c.U → H y = c.coord y)}
  have hs : S ∈ 𝓝 x := by
    filter_upwards [hO, intoU, c.openV.mem_nhds hx.2, agrees] with y hy hU hV he
    exact ⟨hy,hU,hV,he⟩
  obtain ⟨V,sub,ho,hpV⟩ := mem_nhds_iff.mp hs
  refine ⟨V,ho,hpV,c.geom ∘ H,sm.comp (hd.mono (fun y hy => (sub hy).1))
    (fun y hy => (sub hy).2.1),fun y hy => (c.geom_mem (sub hy).2.1).1,?_⟩
  intro y hy hX
  have hXV : y ∈ X ∩ c.V := ⟨hX,(sub hy).2.2.1⟩
  have hIm : y ∈ c.geom '' c.U := by
    rw [image]
    exact hXV
  change c.geom (H y) = y
  rw [(sub hy).2.2.2 hIm]
  exact (c.section_on hXV).2

/-- The requested ambient retraction with one smooth map on all coordinates.
This works with the registered real finite-dimensional projector space. -/
private theorem exists_retraction (hX : SmoothProj n d X) :
    ∃ R : HSpace n → HSpace n, ContDiff ℝ ∞ R ∧ (∀ y ∈ X, R y = y) ∧
      ∃ U : Set (HSpace n), IsOpen U ∧ X ⊆ U ∧ MapsTo R U X := by
  apply W863CompactRetraction.of_local (W863ProjectiveCompact.smoothProj_compact hX)
  intro p
  obtain ⟨c,hc⟩ := W863ProjectiveAtlas.exists_center hX p
  simpa only [hc] using chart_retraction c

end W863ProjectiveRetraction

-- W863SingularSimplex
/- Compare the registered rational singular chains with Mathlib's singular simplicial set.
The face comparison uses the actual order-preserving injections in the simplex category.
It identifies the two alternating boundaries on every finite chain. The final theorem also
identifies these face generators with the differential in Mathlib's categorical chain complex. -/

namespace W863SingularSimplex

open CategoryTheory CategoryTheory.Limits Simplicial
open scoped BigOperators
open OMA.S_wp_hodge_conjecture

universe u v w

private noncomputable abbrev singularSet (E : Type u) [TopologicalSpace E] : SSet.{u} :=
  TopCat.toSSet.obj (TopCat.of E)

private abbrev SingularSimplex (n : ℕ) (E : Type u) [TopologicalSpace E] :=
  (singularSet E).obj (Opposite.op ⦋n⦌)

private noncomputable def simplexEquiv (n : ℕ) (E : Type u) [TopologicalSpace E] :
    SingularSimplex n E ≃ Simplex n E :=
  TopCat.toSSetObjEquiv (TopCat.of E) (Opposite.op ⦋n⦌)

variable {E : Type u} [TopologicalSpace E]

/-- The identification respects precomposition by every simplex-category map. -/
private theorem simplexEquiv_map {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (s : SingularSimplex n E) :
    simplexEquiv m E ((singularSet E).map θ.op s) =
      (simplexEquiv n E s).comp ⟨_root_.stdSimplex.map θ, _root_.stdSimplex.continuous_map θ⟩ := by
  apply ContinuousMap.ext
  intro z
  exact TopCat.toSSetObjEquiv_naturality_apply (X := TopCat.of E) θ s z

private theorem simplexEquiv_face {n : ℕ} (s : SingularSimplex (n + 1) E) (i : Fin (n + 2)) :
    simplexEquiv n E ((singularSet E).δ i s) =
      simplexFace (simplexEquiv (n + 1) E s) i := by
  apply ContinuousMap.ext
  intro z
  exact TopCat.toSSetObjEquiv_δ_apply (X := TopCat.of E) s i z

/-- Degreewise linear identification on rational linear combinations of generators. -/
private noncomputable def chainEquiv (n : ℕ) (E : Type u) [TopologicalSpace E] :
    (SingularSimplex n E →₀ ℚ) ≃ₗ[ℚ] Chain n E :=
  Finsupp.domLCongr (simplexEquiv n E)

private theorem chainEquiv_single {n : ℕ} (s : SingularSimplex n E) (q : ℚ) :
    chainEquiv n E (Finsupp.single s q) = Finsupp.single (simplexEquiv n E s) q :=
  Finsupp.domLCongr_single (simplexEquiv n E) s q

end W863SingularSimplex

-- W863SingularChains
/- A degreewise isomorphism from Mathlib's rational singular chain complex to the
registered chain groups. Both coproducts are identified by their proven universal
properties. On each generator the isomorphism is the simplex comparison, with no
choice of representatives, and it intertwines the differentials on all chains.

The ambient space is a small type, which includes every registered ambient `HSpace n`.
This keeps the rational coefficient object in the same universe as its coproduct. -/

namespace W863SingularChains

open CategoryTheory CategoryTheory.Limits Simplicial
open scoped BigOperators
open OMA.S_wp_hodge_conjecture W863SingularSimplex

private abbrev coefficients : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ

/-- The chain complex of the actual singular simplicial set, with rational coefficients. -/
private noncomputable abbrev rationalComplex (E : Type) [TopologicalSpace E] :
    ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  (singularSet E).chainComplex coefficients

/-- Compare two independently constructed coproducts indexed by the same Mathlib simplices. -/
private noncomputable def coproductIso (n : ℕ) (E : Type) [TopologicalSpace E] :
    (rationalComplex E).X n ≅ ModuleCat.of ℚ (SingularSimplex n E →₀ ℚ) :=
  ((singularSet E).isColimitChainComplexXCofan coefficients n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit ℚ ℚ (SingularSimplex n E))

variable {E : Type} [TopologicalSpace E]

private theorem ι_coproductIso {n : ℕ} (s : SingularSimplex n E) :
    (singularSet E).ιChainComplex (R := coefficients) s ≫ (coproductIso n E).hom =
      ModuleCat.ofHom (Finsupp.lsingle (R := ℚ) (M := ℚ) s) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    ((singularSet E).isColimitChainComplexXCofan coefficients n)
    (ModuleCat.finsuppCoconeIsColimit ℚ ℚ (SingularSimplex n E)) (Discrete.mk s)

/-- The categorical chain object is isomorphic to the registered rational chains. -/
private noncomputable def degreeIso (n : ℕ) (E : Type) [TopologicalSpace E] :
    (rationalComplex E).X n ≅ ModuleCat.of ℚ (Chain n E) :=
  coproductIso n E ≪≫ (chainEquiv n E).toModuleIso

private noncomputable def registeredι {n : ℕ} (s : Simplex n E) :
    coefficients ⟶ ModuleCat.of ℚ (Chain n E) :=
  ModuleCat.ofHom (Finsupp.lsingle (R := ℚ) (M := ℚ) s)

private theorem ι_degreeIso {n : ℕ} (s : SingularSimplex n E) :
    (singularSet E).ιChainComplex (R := coefficients) s ≫ (degreeIso n E).hom =
      registeredι (simplexEquiv n E s) := by
  rw [degreeIso, Iso.trans_hom, ← Category.assoc, ι_coproductIso]
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun q => chainEquiv_single s q

/-- Evaluation on one rational unit reconciles the categorical ℤ-sign with the ℚ coefficient. -/
private theorem registeredι_boundary {n : ℕ} (s : Simplex (n + 1) E) :
    registeredι s ≫ ModuleCat.ofHom (boundary n) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • registeredι (simplexFace s i) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  simp [registeredι, boundary, LinearMap.sum_apply, Finsupp.smul_single, zsmul_eq_mul]

/-- Every boundary square commutes. Equality on the entire categorical coproduct follows
from its generator inclusions, not from an assumed isomorphism of chain complexes. -/
private theorem differential_commutes (n : ℕ) :
    (rationalComplex E).d (n + 1) n ≫ (degreeIso n E).hom =
      (degreeIso (n + 1) E).hom ≫ ModuleCat.ofHom (boundary n) := by
  apply SSet.chainComplex_hom_ext (X := singularSet E) (R := coefficients)
  intro s
  rw [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, ι_degreeIso, simplexEquiv_face]
  rw [← Category.assoc, ι_degreeIso, registeredι_boundary]

end W863SingularChains

-- W863SingularHomology
/- The registered rational boundary defines a chain complex. The boundary squares
to zero by transport from Mathlib's genuine singular complex. The degreewise
coproduct comparisons then assemble into a chain isomorphism, so they induce
isomorphisms on rational singular homology in every degree. -/

namespace W863SingularHomology

open CategoryTheory CategoryTheory.Limits
open OMA.S_wp_hodge_conjecture W863SingularChains

variable {E : Type} [TopologicalSpace E]

private noncomputable abbrev registeredD (n : ℕ) (E : Type) [TopologicalSpace E] :
    ModuleCat.of ℚ (Chain (n + 1) E) ⟶ ModuleCat.of ℚ (Chain n E) :=
  ModuleCat.ofHom (boundary n)

/-- The square of the registered rational boundary is zero as a module morphism. -/
private theorem boundary_square (n : ℕ) :
    registeredD (n + 1) E ≫ registeredD n E = 0 := by
  apply (cancel_epi (degreeIso (n + 2) E).hom).mp
  rw [comp_zero, ← Category.assoc, ← differential_commutes (E := E) (n + 1),
    Category.assoc, ← differential_commutes (E := E) n, ← Category.assoc,
    HomologicalComplex.d_comp_d, zero_comp]

private theorem boundary_boundary (n : ℕ) (c : Chain (n + 2) E) :
    boundary n (boundary (n + 1) c) = 0 := by
  have h := congrArg (fun f : ModuleCat.of ℚ (Chain (n + 2) E) ⟶
      ModuleCat.of ℚ (Chain n E) => f.hom c) (boundary_square (E := E) n)
  simpa only [ModuleCat.hom_comp, registeredD, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    ModuleCat.hom_zero, LinearMap.zero_apply] using h

private theorem isCycle_boundary (n : ℕ) (c : Chain (n + 1) E) : IsCycle (boundary n c) := by
  cases n with
  | zero => trivial
  | succ n => exact boundary_boundary n c

/-- The objects and consecutive differentials are the original definitions. -/
private noncomputable abbrev registeredComplex (E : Type) [TopologicalSpace E] :
    ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of ℚ (Chain n E)) (fun n => registeredD n E)
    (fun n => boundary_square (E := E) n)

private theorem registeredComplex_d (n : ℕ) :
    (registeredComplex E).d (n + 1) n = registeredD n E :=
  ChainComplex.of_d (fun j => ModuleCat.of ℚ (Chain j E)) (fun j => registeredD j E) n

/-- A genuine isomorphism of chain complexes, not only a family of object isomorphisms. -/
private noncomputable def chainIso (E : Type) [TopologicalSpace E] :
    rationalComplex E ≅ registeredComplex E :=
  HomologicalComplex.Hom.isoOfComponents (fun n => degreeIso n E) (by
    intro i j h
    change j + 1 = i at h
    subst i
    rw [registeredComplex_d]
    exact (differential_commutes (E := E) j).symm)

end W863SingularHomology

-- W863PrismTransport
/- Transfer the simplicial prism, with its signed generators, to the literal
rational chain and boundary operators of the registered conjecture. -/
namespace W863PrismTransport

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open OMA.S_wp_hodge_conjecture W863SingularSimplex W863SingularChains W863SingularHomology
open scoped BigOperators

variable {E : Type} [TopologicalSpace E]
variable {f g : singularSet E ⟶ singularSet E}

private noncomputable def endpointMap (f : singularSet E ⟶ singularSet E) :
    registeredComplex E ⟶ registeredComplex E :=
  ((chainIso E).inv ≫ SSet.chainComplexMap f coefficients) ≫ (chainIso E).hom

private noncomputable def endpoint (f : singularSet E ⟶ singularSet E) (j : ℕ) :
    Chain j E →ₗ[ℚ] Chain j E := ((endpointMap f).f j).hom

private noncomputable def transported (H : SSet.Homotopy f g) :
    _root_.Homotopy (endpointMap f) (endpointMap g) :=
  ((H.chainComplexMap coefficients).compLeft (chainIso E).inv).compRight (chainIso E).hom

private noncomputable def prism (H : SSet.Homotopy f g) (j : ℕ) :
    Chain j E →ₗ[ℚ] Chain (j+1) E := ((transported H).hom j (j+1)).hom

private noncomputable def piece (H : SSet.Homotopy f g) {j : ℕ} (i : Fin (j+1))
    (s : Simplex j E) : Simplex (j+1) E :=
  simplexEquiv (j+1) E (H.toSimplicialObjectHomotopy.h i ((simplexEquiv j E).symm s))

private theorem incl_inv {j : ℕ} (s : SingularSimplex j E) :
    registeredι (simplexEquiv j E s) ≫ (degreeIso j E).inv =
      (singularSet E).ιChainComplex (R := coefficients) s := by
  rw [← ι_degreeIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem incl_index {p q : ℕ} (u : SingularSimplex p E ⟶ SingularSimplex q E)
    (s : SingularSimplex p E) :
    (singularSet E).ιChainComplex (R := coefficients) s ≫ (sigmaConst.obj coefficients).map u =
      (singularSet E).ιChainComplex (R := coefficients) (u s) := by
  change Sigma.ι (fun _ : SingularSimplex p E => coefficients) s ≫
    Sigma.map' (f := fun _ : SingularSimplex p E => coefficients)
      (g := fun _ : SingularSimplex q E => coefficients) u (fun _ => 𝟙 coefficients) =
    Sigma.ι (fun _ : SingularSimplex q E => coefficients) (u s)
  rw [Sigma.ι_comp_map', Category.id_comp]

private theorem endpoint_single (f : singularSet E ⟶ singularSet E) {j : ℕ} (s : Simplex j E) (a : ℚ) :
    endpoint f j (Finsupp.single s a) =
      Finsupp.single (simplexEquiv j E (f.app _ ((simplexEquiv j E).symm s))) a := by
  obtain ⟨t,rfl⟩ := (simplexEquiv j E).surjective s
  have h : registeredι (simplexEquiv j E t) ≫ (endpointMap f).f j =
      registeredι (simplexEquiv j E (f.app _ t)) := by
    change _ ≫ (((degreeIso j E).inv ≫ (SSet.chainComplexMap f coefficients).f j) ≫
      (degreeIso j E).hom) = _
    rw [← Category.assoc, ← Category.assoc, incl_inv, SSet.ι_chainComplexMap_f, ι_degreeIso]
  rw [Equiv.symm_apply_apply]
  have value := congrArg (fun u : coefficients ⟶ ModuleCat.of ℚ (Chain j E) => u.hom a) h
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, registeredι, ModuleCat.hom_ofHom,
    Finsupp.lsingle_apply, endpoint] using value

private theorem signed_comp {A B C D : ModuleCat.{0} ℚ} {I : Type} [Fintype I]
    (l : A ⟶ B) (m : I → (B ⟶ C)) (r : C ⟶ D) (w : I → ℤ) :
    (l ≫ (-∑ i, w i • m i)) ≫ r = -∑ i, w i • ((l ≫ m i) ≫ r) := by
  rw [Preadditive.comp_neg, Preadditive.neg_comp, Preadditive.comp_sum, Preadditive.sum_comp]
  simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp]

private theorem signed_apply {A B : ModuleCat.{0} ℚ} {I : Type} [Fintype I]
    (m : I → (A ⟶ B)) (w : I → ℤ) (a : A) :
    (-∑ i, w i • m i).hom a = -∑ i, w i • (m i).hom a := by
  simp only [ModuleCat.hom_neg, LinearMap.neg_apply, ModuleCat.hom_sum, LinearMap.sum_apply,
    ModuleCat.hom_zsmul, LinearMap.smul_apply]

private theorem prism_single (H : SSet.Homotopy f g) {j : ℕ} (s : Simplex j E) (a : ℚ) :
    prism H j (Finsupp.single s a) =
      -∑ i : Fin (j+1), (-1 : ℤ)^i.val • Finsupp.single (piece H i s) a := by
  obtain ⟨t,rfl⟩ := (simplexEquiv j E).surjective s
  let h := H.toSimplicialObjectHomotopy
  have signed : (H.chainComplexMap coefficients).hom j (j+1) =
      -∑ i : Fin (j+1), (-1 : ℤ)^i.val • (sigmaConst.obj coefficients).map (h.h i) :=
    SimplicialObject.Homotopy.ToChainHomotopy.hom_eq (h.whiskerRight (sigmaConst.obj coefficients)) j
  have eqn : registeredι (simplexEquiv j E t) ≫ (transported H).hom j (j+1) =
      -∑ i : Fin (j+1), (-1 : ℤ)^i.val • registeredι (simplexEquiv (j+1) E (h.h i t)) := by
    change _ ≫ (((degreeIso j E).inv ≫ (H.chainComplexMap coefficients).hom j (j+1)) ≫
      (degreeIso (j+1) E).hom) = _
    rw [← Category.assoc, ← Category.assoc, incl_inv, signed]
    have dist := signed_comp (A := coefficients)
      (B := (sigmaConst.obj coefficients).obj (SingularSimplex j E))
      (C := (sigmaConst.obj coefficients).obj (SingularSimplex (j+1) E))
      ((singularSet E).ιChainComplex (R := coefficients) t)
      (fun i : Fin (j+1) => (sigmaConst.obj coefficients).map (h.h i))
      (degreeIso (j+1) E).hom (fun i => (-1 : ℤ)^i.val)
    calc
      _ = -∑ i : Fin (j+1), (-1 : ℤ)^i.val •
          (((singularSet E).ιChainComplex (R := coefficients) t ≫
            (sigmaConst.obj coefficients).map (h.h i)) ≫ (degreeIso (j+1) E).hom) := dist
      _ = _ := by
        exact congrArg (fun q : coefficients ⟶ ModuleCat.of ℚ (Chain (j+1) E) => -q)
          (Finset.sum_congr rfl fun i _ =>
            congrArg (fun q : coefficients ⟶ ModuleCat.of ℚ (Chain (j+1) E) =>
              (-1 : ℤ)^i.val • q)
              ((congrArg (fun q : coefficients ⟶
                  (sigmaConst.obj coefficients).obj (SingularSimplex (j+1) E) =>
                    q ≫ (degreeIso (j+1) E).hom)
                (incl_index (h.h i) t)).trans (ι_degreeIso (h.h i t))))
  change (registeredι (simplexEquiv j E t) ≫ (transported H).hom j (j+1)).hom a = _
  rw [eqn, signed_apply]
  simp only [piece, h, Equiv.symm_apply_apply, registeredι, ModuleCat.hom_ofHom,
    Finsupp.lsingle_apply]

private theorem boundary_zero (H : SSet.Homotopy f g) (c : Chain 0 E) :
    boundary 0 (prism H 0 c) = endpoint f 0 c - endpoint g 0 c := by
  have comm := (transported H).comm 0
  rw [Homotopy.dNext_zero_chainComplex, zero_add, Homotopy.prevD_chainComplex,
    registeredComplex_d] at comm
  have eqn : endpoint f 0 c = boundary 0 (prism H 0 c) + endpoint g 0 c := by
    have val := congrArg (fun u : (registeredComplex E).X 0 ⟶ (registeredComplex E).X 0 =>
        u.hom c) comm
    simpa only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp,
        LinearMap.comp_apply, registeredD, ModuleCat.hom_ofHom, endpoint, prism] using val
  rw [eqn]
  abel

private theorem boundary_succ (H : SSet.Homotopy f g) (j : ℕ) (c : Chain (j+1) E) :
    boundary (j+1) (prism H (j+1) c) =
      endpoint f (j+1) c - endpoint g (j+1) c - prism H j (boundary j c) := by
  have comm := (transported H).comm (j+1)
  rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex,
    registeredComplex_d, registeredComplex_d] at comm
  have eqn : endpoint f (j+1) c =
      prism H j (boundary j c) + boundary (j+1) (prism H (j+1) c) + endpoint g (j+1) c := by
    have val := congrArg (fun u : (registeredComplex E).X (j+1) ⟶
          (registeredComplex E).X (j+1) => u.hom c) comm
    simpa only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp,
        LinearMap.comp_apply, registeredD, ModuleCat.hom_ofHom, endpoint, prism] using val
  rw [eqn]
  abel

end W863PrismTransport

-- W863SimplexFaces
/- Affine coordinate formulae for the registered simplexFace. The affine-barycentric
inverse used here builds on the earlier extension analysis by AscentSB in
findings/hodge/Audit.lean, commit 1e79be8f4a9373432247a69fae3748a59f9046b6. -/

namespace W863SimplexFaces

open OMA.S_wp_hodge_conjecture W863SimplexInterior
open scoped BigOperators

private theorem at_omitted {j : ℕ} (i : Fin (j+2)) (t : BarySimplex j) :
    (_root_.stdSimplex.map i.succAbove t).val i = 0 := by
  classical
  change FunOnFinite.linearMap ℝ ℝ i.succAbove t.val i = 0
  rw [FunOnFinite.linearMap_apply_apply]
  have empty : Finset.univ.filter (fun a : Fin (j+1) => i.succAbove a = i) = ∅ := by
    ext a
    simp [Fin.succAbove_ne]
  rw [empty, Finset.sum_empty]

private theorem at_retained {j : ℕ} (i : Fin (j+2)) (t : BarySimplex j) (a : Fin (j+1)) :
    (_root_.stdSimplex.map i.succAbove t).val (i.succAbove a) = t.val a := by
  classical
  change FunOnFinite.linearMap ℝ ℝ i.succAbove t.val (i.succAbove a) = _
  rw [FunOnFinite.linearMap_apply_apply]
  have one : Finset.univ.filter (fun b : Fin (j+1) => i.succAbove b = i.succAbove a) = {a} := by
    ext b
    simp
  rw [one, Finset.sum_singleton]

/-- Face zero restores the skipped coordinate as the first affine coordinate.
Face i+1 inserts zero at the affine coordinate i. -/
private noncomputable def faceAffine {j : ℕ} (i : Fin (j+2)) (u : Param j) : Param (j+1) :=
  Fin.cases (Fin.cons (1 - ∑ a, u a) u) (fun b => b.insertNth 0 u) i

private theorem affine_face_zero {j : ℕ} (t : BarySimplex j) :
    affine (_root_.stdSimplex.map (0 : Fin (j+2)).succAbove t) =
      Fin.cons (1 - ∑ a, affine t a) (affine t) := by
  calc
    _ = t.val := funext fun a => at_retained (0 : Fin (j+2)) t a
    _ = _ := (congrArg Subtype.val (bary_affine t)).symm

private theorem affine_face_succ {j : ℕ} (i : Fin (j+1)) (t : BarySimplex j) :
    affine (_root_.stdSimplex.map i.succ.succAbove t) = i.insertNth 0 (affine t) := by
  apply Fin.eq_insertNth_iff.mpr
  refine ⟨at_omitted i.succ t, ?_⟩
  funext a
  change (_root_.stdSimplex.map i.succ.succAbove t).val (i.succAbove a).succ = t.val a.succ
  rw [← Fin.succ_succAbove_succ]
  exact at_retained i.succ t a.succ

private theorem affine_face {j : ℕ} (i : Fin (j+2)) (t : BarySimplex j) :
    affine (_root_.stdSimplex.map i.succAbove t) = faceAffine i (affine t) :=
  Fin.cases (affine_face_zero t) (fun b => affine_face_succ b t) i

private theorem extension_on_face {j : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex (j+1) E)
    (g : Param (j+1) → E) (hg : ∀ t, g (affine t) = s t)
    (i : Fin (j+2)) (t : BarySimplex j) :
    g (faceAffine i (affine t)) = simplexFace s i t := by
  rw [← affine_face]
  exact hg (_root_.stdSimplex.map i.succAbove t)

end W863SimplexFaces

-- W863Bernstein
/- Ordered-word Bernstein approximation on the registered barycentric simplex.
Using words rather than multiplicities removes multinomial coefficients from the
proof that faces commute at the very same approximation degree. -/

namespace W863Bernstein

open OMA.S_wp_hodge_conjecture W863SimplexInterior W863SimplexFaces
open scoped BigOperators ContDiff

private noncomputable def weight {j m : ℕ} (x : BarySimplex j) (w : Fin m → Fin (j+1)) : ℝ :=
  ∏ r, x.val (w r)

private theorem weight_nonneg {j m : ℕ} (x : BarySimplex j) (w : Fin m → Fin (j+1)) :
    0 ≤ weight x w := Finset.prod_nonneg fun r _ => x.property.1 (w r)

private theorem sum_weight {j m : ℕ} (x : BarySimplex j) :
    (∑ w : Fin m → Fin (j+1), weight x w) = 1 := by
  change (∑ w : Fin m → Fin (j+1), ∏ r, x.val (w r)) = 1
  rw [← Fintype.prod_sum (fun (_ : Fin m) (i : Fin (j+1)) => x.val i)]
  simp only [x.property.2, Finset.prod_const_one]

/-- Push the uniform measure on positions through the word. Degree zero has
no canonical empirical frequency and is deliberately excluded. -/
private noncomputable def node {j m : ℕ} (hm : 0 < m) (w : Fin m → Fin (j+1)) : BarySimplex j := by
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact _root_.stdSimplex.map w (_root_.stdSimplex.barycenter : _root_.stdSimplex ℝ (Fin m))

private theorem node_coord {j m : ℕ} (hm : 0 < m) (w : Fin m → Fin (j+1)) (i : Fin (j+1)) :
    (node hm w).val i = (∑ r : Fin m, if w r = i then (1 : ℝ) else 0) / (m : ℝ) := by
  classical
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  change FunOnFinite.linearMap ℝ ℝ w (_root_.stdSimplex.barycenter : _root_.stdSimplex ℝ (Fin m)).val i = _
  rw [FunOnFinite.linearMap_apply_apply, div_eq_mul_inv, Finset.sum_mul]
  simp only [_root_.stdSimplex.barycenter_apply, Fintype.card_fin, Finset.sum_filter,
    ite_mul, one_mul, zero_mul]

private theorem node_map {j l m : ℕ} (hm : 0 < m) (u : Fin (j+1) → Fin (l+1)) (w : Fin m → Fin (j+1)) :
    _root_.stdSimplex.map u (node hm w) = node hm (u ∘ w) := by
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact _root_.stdSimplex.map_comp_apply w u (_root_.stdSimplex.barycenter : _root_.stdSimplex ℝ (Fin m))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def value {j m : ℕ} (hm : 0 < m) (f : BarySimplex j → E) (x : BarySimplex j) : E :=
  ∑ w : Fin m → Fin (j+1), weight x w • f (node hm w)

/-- The affine barycentric coordinate functions on the entire parameter space. -/
private noncomputable def coord {j : ℕ} (i : Fin (j+1)) (u : Param j) : ℝ :=
  Fin.cons (α := fun _ : Fin (j+1) => ℝ) (1 - ∑ a, u a) u i

private theorem coord_affine {j : ℕ} (i : Fin (j+1)) (x : BarySimplex j) :
    coord i (affine x) = x.val i :=
  congrFun (congrArg (fun y : BarySimplex j => y.val) (bary_affine x)) i

private theorem smooth_coord {j : ℕ} (i : Fin (j+1)) (r : ℕ) : ContDiff ℝ r (coord i) := by
  refine Fin.cases ?_ (fun a => ?_) i
  · change ContDiff ℝ r (fun u : Param j => 1 - ∑ a, u a)
    exact contDiff_const.sub (ContDiff.sum fun a _ => by fun_prop)
  · change ContDiff ℝ r (fun u : Param j => u a)
    fun_prop

/-- A finite vector-valued polynomial expression, globally defined on the
registered affine parameter space, even when the input is only a function. -/
private noncomputable def extension {j m : ℕ} (hm : 0 < m) (f : BarySimplex j → E) (u : Param j) : E :=
  ∑ w : Fin m → Fin (j+1), (∏ r, coord (w r) u) • f (node hm w)

private theorem extension_affine {j m : ℕ} (hm : 0 < m) (f : BarySimplex j → E) (x : BarySimplex j) :
    extension hm f (affine x) = value hm f x := by
  simp only [extension, value, weight, coord_affine]

private theorem smooth_extension {j m : ℕ} (hm : 0 < m) (f : BarySimplex j → E) (r : ℕ) :
    ContDiff ℝ r (extension hm f) := by
  apply ContDiff.sum
  intro w _
  exact (contDiff_prod (fun a _ => smooth_coord (w a) r)).smul contDiff_const

private noncomputable def approxSimplex {j m : ℕ} (hm : 0 < m) (s : Simplex j E) : Simplex j E :=
  ⟨value hm s, by
    have ha : Continuous (affine : BarySimplex j → Param j) :=
      continuous_pi fun a : Fin j => (continuous_apply a.succ).comp continuous_subtype_val
    have he : (fun x => extension hm (fun t => s t) (affine x)) = value hm s :=
      funext (extension_affine hm s)
    exact he ▸ (smooth_extension hm (fun t => s t) 1).continuous.comp ha⟩

private theorem approxSimplex_smooth {j m : ℕ} (hm : 0 < m) (s : Simplex j E) :
    IsSmoothSimplex (approxSimplex hm s) :=
  ⟨extension hm s, smooth_extension hm s, extension_affine hm s⟩

end W863Bernstein

-- W863PrismCoordinates
/- Affine coordinates and support estimates for every simplex of a prism.
Both vertex maps are arbitrary. In particular these formulas apply to the
standard degree-raising simplices in the product with the simplicial interval. -/

namespace W863PrismCoordinates

open OMA.S_wp_hodge_conjecture W863SimplexInterior
open Set Metric
open scoped ContDiff

/-- Extend the pushforward of barycentric weights to all affine parameters. -/
private noncomputable def fullPush {p q : ℕ} (v : Fin (q+1) → Fin (p+1)) (u : Param q) :
    Fin (p+1) → ℝ :=
  FunOnFinite.linearMap ℝ ℝ v (fun i => W863Bernstein.coord i u)

private theorem fullPush_affine {p q : ℕ} (v : Fin (q+1) → Fin (p+1)) (t : BarySimplex q) :
    fullPush v (affine t) = (_root_.stdSimplex.map v t).val := by
  change FunOnFinite.linearMap ℝ ℝ v (fun i => W863Bernstein.coord i (affine t)) =
    FunOnFinite.linearMap ℝ ℝ v t.val
  exact congrArg (FunOnFinite.linearMap ℝ ℝ v) (funext fun i => W863Bernstein.coord_affine i t)

private theorem smooth_fullPush {p q : ℕ} (v : Fin (q+1) → Fin (p+1)) (r : ℕ) :
    ContDiff ℝ r (fullPush v) := by
  let L : (Fin (q+1) → ℝ) →L[ℝ] (Fin (p+1) → ℝ) :=
    ⟨FunOnFinite.linearMap ℝ ℝ v, FunOnFinite.continuous_linearMap ℝ ℝ v⟩
  exact L.contDiff.comp (contDiff_pi.mpr fun i => W863Bernstein.smooth_coord i r)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The straight segment from x to y at t, followed elsewhere by retraction. -/
private def blend (t : ℝ) (x y : E) : E := x + t • (y - x)

private theorem blend_zero (x y : E) : blend 0 x y = x := by simp [blend]
private theorem blend_one (x y : E) : blend 1 x y = y := by simp [blend, add_comm x]

private theorem dist_blend {t : ℝ} (ht : t ∈ Icc 0 1) (x y : E) :
    dist (blend t x y) x ≤ dist y x := by
  rw [dist_eq_norm, dist_eq_norm]
  have eqn : blend t x y - x = t • (y-x) := by
    unfold blend
    abel
  rw [eqn, norm_smul, Real.norm_of_nonneg ht.1]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 (norm_nonneg (y-x))

/-- Evaluate the retracted linear homotopy on a barycentric simplex of the
product. The second vertex map supplies the time at every barycentric point. -/
private noncomputable def simplex {p q : ℕ} (R : E → E) (hR : Continuous R) (s b : Simplex p E)
    (v : Fin (q+1) → Fin (p+1)) (time : Fin (q+1) → Fin 2) : Simplex q E :=
  ⟨fun t => R (blend ((_root_.stdSimplex.map time t).val 1)
    (s (_root_.stdSimplex.map v t)) (b (_root_.stdSimplex.map v t))), by
    have cv := _root_.stdSimplex.continuous_map (S := ℝ) v
    have ct : Continuous (fun t : BarySimplex q => (_root_.stdSimplex.map time t).val 1) :=
      (continuous_apply (1 : Fin 2)).comp
        (continuous_subtype_val.comp (_root_.stdSimplex.continuous_map (S := ℝ) time))
    exact hR.comp ((s.continuous.comp cv).add
      (ct.smul ((b.continuous.comp cv).sub (s.continuous.comp cv))))⟩

private theorem smooth_simplex {p q : ℕ} (R : E → E) (hR : ContDiff ℝ ∞ R) (s b : Simplex p E)
    (hs : IsSmoothSimplex s) (hb : IsSmoothSimplex b)
    (v : Fin (q+1) → Fin (p+1)) (time : Fin (q+1) → Fin 2) :
    IsSmoothSimplex (simplex R hR.continuous s b v time) := by
  obtain ⟨g, hg, eg⟩ := hs
  obtain ⟨h, hh, eh⟩ := hb
  let pv := fun u : Param q => fun i : Fin p => fullPush v u i.succ
  let τ := fun u : Param q => fullPush (p := 1) time u 1
  have sv (r : ℕ) : ContDiff ℝ r pv := contDiff_pi.mpr fun i =>
    (contDiff_apply ℝ ℝ i.succ).comp (smooth_fullPush v r)
  have st (r : ℕ) : ContDiff ℝ r τ :=
    (contDiff_apply ℝ ℝ (1 : Fin 2)).comp (smooth_fullPush time r)
  have ev (t : BarySimplex q) : pv (affine t) = affine (_root_.stdSimplex.map v t) :=
    funext fun i => congrFun (fullPush_affine v t) i.succ
  have et (t : BarySimplex q) : τ (affine t) = (_root_.stdSimplex.map time t).val 1 :=
    congrFun (fullPush_affine time t) 1
  refine ⟨fun u => R (blend (τ u) (g (pv u)) (h (pv u))), ?_, ?_⟩
  · intro r
    exact ((contDiff_infty.mp hR) r).comp (((hg r).comp (sv r)).add
      ((st r).smul (((hh r).comp (sv r)).sub ((hg r).comp (sv r)))))
  · intro t
    change R (blend (τ (affine t)) (g (pv (affine t))) (h (pv (affine t)))) =
      R (blend ((_root_.stdSimplex.map time t).val 1)
        (s (_root_.stdSimplex.map v t)) (b (_root_.stdSimplex.map v t)))
    rw [ev, et, eg, eh]

/-- A single radius protects every interpolating prism at every dimension. -/
private theorem uniform_tube {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    ∃ R : HSpace n → HSpace n, ContDiff ℝ ∞ R ∧ (∀ x ∈ X, R x = x) ∧
      ∃ δ > (0 : ℝ), ∀ x ∈ X, ∀ y : HSpace n, dist y x < δ →
        ∀ t ∈ Icc (0:ℝ) 1, R (blend t x y) ∈ X := by
  obtain ⟨R, hs, fix, U, ho, hx, into⟩ := W863ProjectiveRetraction.exists_retraction hX
  obtain ⟨δ, hp, ht⟩ := (W863ProjectiveCompact.smoothProj_compact hX).exists_thickening_subset_open ho hx
  exact ⟨R, hs, fix, δ, hp, fun x hx y hy t tmem => into (ht (Metric.mem_thickening_iff.mpr
    ⟨x, hx, (dist_blend tmem x y).trans_lt hy⟩))⟩

private theorem stays_in {p q : ℕ} {X : Set E} {δ : ℝ} (R : E → E) (hR : Continuous R)
    (tube : ∀ x ∈ X, ∀ y : E, dist y x < δ → ∀ t ∈ Icc (0:ℝ) 1, R (blend t x y) ∈ X)
    (s b : Simplex p E) (inside : ∀ t, s t ∈ X) (close : ∀ t, dist (b t) (s t) < δ)
    (v : Fin (q+1) → Fin (p+1)) (time : Fin (q+1) → Fin 2) :
    ∀ t, simplex R hR s b v time t ∈ X := by
  intro t
  let z := _root_.stdSimplex.map v t
  let a := _root_.stdSimplex.map time t
  exact tube (s z) (inside z) (b z) (close z) (a.val 1) ⟨a.property.1 1, _root_.stdSimplex.le_one a 1⟩

end W863PrismCoordinates

-- W863BernsteinNatural
/- Naturality of the ordered-word Bernstein operator for every map of
vertices, including non-injective degeneracies. A coarse word has weight
equal to the sum of the weights of all its lifts. -/

namespace W863BernsteinNatural

open W863Bernstein

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

private theorem map_coord {j l : ℕ} (u : Fin (j+1) → Fin (l+1)) (x : BarySimplex j)
    (y : Fin (l+1)) :
    (_root_.stdSimplex.map u x).val y =
      ∑ a : Fin (j+1), if u a = y then x.val a else 0 := by
  classical
  change FunOnFinite.linearMap ℝ ℝ u x.val y = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]

/-- Independence of the m draws commutes with pushing each draw forward
through an arbitrary vertex map. This also handles empty fibers of u. -/
private theorem weight_map {j l m : ℕ} (u : Fin (j+1) → Fin (l+1)) (x : BarySimplex j)
    (v : Fin m → Fin (l+1)) :
    weight (_root_.stdSimplex.map u x) v =
      ∑ w : Fin m → Fin (j+1), if u ∘ w = v then weight x w else 0 := by
  classical
  change (∏ r, (_root_.stdSimplex.map u x).val (v r)) = _
  simp only [map_coord]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases ok : u ∘ w = v
  · rw [if_pos ok]
    exact Finset.prod_congr rfl fun r _ => if_pos (congrFun ok r)
  · rw [if_neg ok]
    have miss : ∃ r, u (w r) ≠ v r := by
      by_contra! all
      exact ok (funext all)
    obtain ⟨r, hr⟩ := miss
    exact Finset.prod_eq_zero (Finset.mem_univ r) (if_neg hr)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The same degree works on every vertex map, not just a coface injection. -/
private theorem value_map {j l m : ℕ} (hm : 0 < m) (u : Fin (j+1) → Fin (l+1))
    (f : BarySimplex l → E) (x : BarySimplex j) :
    value hm f (_root_.stdSimplex.map u x) =
      value hm (fun t => f (_root_.stdSimplex.map u t)) x := by
  classical
  calc
    _ = ∑ v : Fin m → Fin (l+1),
        (∑ w : Fin m → Fin (j+1), if u ∘ w = v then weight x w else 0) • f (node hm v) :=
      Finset.sum_congr rfl fun v _ =>
        congrArg (fun a : ℝ => a • f (node hm v)) (weight_map u x v)
    _ = ∑ v : Fin m → Fin (l+1), ∑ w : Fin m → Fin (j+1),
        if u ∘ w = v then weight x w • f (node hm v) else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h : u ∘ w = v
      · simp only [if_pos h]
      · simp only [if_neg h, zero_smul]
    _ = ∑ w : Fin m → Fin (j+1), weight x w • f (node hm (u ∘ w)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp
    _ = _ := Finset.sum_congr rfl fun w _ =>
      congrArg (fun y => weight x w • f y) (node_map hm u w).symm

/-- The actual bundled affine vertex map of the barycentric domains. -/
private noncomputable def vertexMap {j l : ℕ} (u : Fin (j+1) → Fin (l+1)) :
    C(BarySimplex j, BarySimplex l) :=
  ⟨_root_.stdSimplex.map u, _root_.stdSimplex.continuous_map u⟩

private theorem approxSimplex_map {j l m : ℕ} (hm : 0 < m) (u : Fin (j+1) → Fin (l+1))
    (s : Simplex l E) :
    (approxSimplex hm s).comp (vertexMap u) = approxSimplex hm (s.comp (vertexMap u)) :=
  ContinuousMap.ext fun x => value_map hm u s x

end W863BernsteinNatural

-- W863NaturalCylinder
/- A natural family of simplex replacements gives a retracted simplicial cylinder,
also on degenerate singular simplices. Its standard prisms have explicit affine
coordinates, so smoothness and support can be checked separately. -/
namespace W863NaturalCylinder

open CategoryTheory MonoidalCategory Simplicial Opposite
open OMA.S_wp_hodge_conjecture W863SingularSimplex
open W863BernsteinNatural W863PrismCoordinates

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A replacement commutes with affine pushforward along every map of vertices. -/
private structure Transform (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  obj {p : ℕ} : Simplex p E → Simplex p E
  map_obj {q p : ℕ} (v : Fin (q+1) → Fin (p+1)) (s : Simplex p E) :
    (obj s).comp (vertexMap v) = obj (s.comp (vertexMap v))

private noncomputable def evaluate (A : Transform E) (R : E → E) (hR : Continuous R)
    {p : ℕ} (s : Simplex p E) (time : Fin (p+1) → Fin 2) : Simplex p E :=
  simplex R hR s (A.obj s) id time

private theorem evaluate_apply (A : Transform E) (R : E → E) (hR : Continuous R)
    {p : ℕ} (s : Simplex p E) (time : Fin (p+1) → Fin 2) (y : BarySimplex p) :
    evaluate A R hR s time y = R (blend ((_root_.stdSimplex.map time y).val 1)
      (s y) (A.obj s y)) := by
  change R (blend _ (s (_root_.stdSimplex.map id y)) _) = _
  rw [_root_.stdSimplex.map_id_apply]

private theorem evaluate_pulled (A : Transform E) (R : E → E) (hR : Continuous R) {q p : ℕ}
    (s : Simplex p E) (v : Fin (q+1) → Fin (p+1)) (time : Fin (q+1) → Fin 2) :
    evaluate A R hR (s.comp (vertexMap v)) time =
      simplex R hR s (A.obj s) v time := by
  apply ContinuousMap.ext
  intro y
  calc
    _ = R (blend ((_root_.stdSimplex.map time y).val 1) ((s.comp (vertexMap v)) y)
        (A.obj (s.comp (vertexMap v)) y)) := evaluate_apply ..
    _ = _ := congrArg (fun b : Simplex q E => R (blend ((_root_.stdSimplex.map time y).val 1)
      ((s.comp (vertexMap v)) y) (b y))) (A.map_obj v s).symm

private theorem evaluate_map (A : Transform E) (R : E → E) (hR : Continuous R) {q p : ℕ}
    (s : Simplex p E) (v : Fin (q+1) → Fin (p+1)) (time : Fin (p+1) → Fin 2) :
    evaluate A R hR (s.comp (vertexMap v)) (time ∘ v) =
      (evaluate A R hR s time).comp (vertexMap v) := by
  apply ContinuousMap.ext
  intro y
  change evaluate A R hR (s.comp (vertexMap v)) (time ∘ v) y =
    evaluate A R hR s time (_root_.stdSimplex.map v y)
  rw [evaluate_apply, evaluate_apply, ← A.map_obj, _root_.stdSimplex.map_comp_apply]
  rfl

/-- The time coordinate of the cylinder comes from the second simplicial factor. -/
private noncomputable def cylinder (A : Transform E) (R : E → E) (hR : Continuous R) :
    singularSet E ⊗ Δ[1] ⟶ singularSet E where
  app q := ↾fun st => (simplexEquiv q.unop.len E).symm
    (evaluate A R hR (simplexEquiv _ E st.1) (fun k => (SSet.stdSimplex.objEquiv st.2).toOrderHom k))
  naturality U V θ := by
    apply ConcreteCategory.hom_ext
    intro st
    apply (simplexEquiv V.unop.len E).injective
    change simplexEquiv _ E ((simplexEquiv _ E).symm (evaluate A R hR
      (simplexEquiv _ E ((singularSet E).map θ st.1)) (fun k => (SSet.stdSimplex.objEquiv st.2).toOrderHom (θ.unop.toOrderHom k)))) =
      simplexEquiv _ E ((singularSet E).map θ ((simplexEquiv _ E).symm
        (evaluate A R hR (simplexEquiv _ E st.1) (fun k => (SSet.stdSimplex.objEquiv st.2).toOrderHom k))))
    rw [Equiv.apply_symm_apply]
    have leftMap := simplexEquiv_map (E := E) θ.unop st.1
    have rightMap := simplexEquiv_map (E := E) θ.unop
      ((simplexEquiv U.unop.len E).symm
        (evaluate A R hR (simplexEquiv U.unop.len E st.1)
          (fun k => (SSet.stdSimplex.objEquiv st.2).toOrderHom k)))
    let s : Simplex U.unop.len E := simplexEquiv U.unop.len E st.1
    let v : Fin (V.unop.len+1) → Fin (U.unop.len+1) := θ.unop.toOrderHom
    let τ : Fin (U.unop.len+1) → Fin 2 := (SSet.stdSimplex.objEquiv st.2).toOrderHom
    have l : evaluate A R hR (simplexEquiv V.unop.len E ((singularSet E).map θ st.1))
        (τ ∘ v) = evaluate A R hR (s.comp (vertexMap v)) (τ ∘ v) :=
      congrArg (fun b : Simplex V.unop.len E => evaluate A R hR b (τ ∘ v)) leftMap
    have r : simplexEquiv V.unop.len E ((singularSet E).map θ
        ((simplexEquiv U.unop.len E).symm (evaluate A R hR s τ))) =
        (evaluate A R hR s τ).comp (vertexMap v) :=
      rightMap.trans (congrArg (fun b : Simplex U.unop.len E => b.comp (vertexMap v))
        ((simplexEquiv U.unop.len E).apply_symm_apply (evaluate A R hR s τ)))
    exact l.trans ((evaluate_map A R hR s v τ).trans r.symm)

private theorem cylinder_apply (A : Transform E) (R : E → E) (hR : Continuous R)
    {p : ℕ} (x : SingularSimplex p E) (τ : Δ[1] _⦋p⦌) :
    simplexEquiv p E ((cylinder A R hR).app (op ⦋p⦌) (x, τ)) =
      evaluate A R hR (simplexEquiv p E x) (fun k => τ k) :=
  (simplexEquiv p E).apply_symm_apply _

private noncomputable def homotopy (A : Transform E) (R : E → E) (hR : Continuous R) :
    SSet.Homotopy (SSet.ι₀ ≫ cylinder A R hR) (SSet.ι₁ ≫ cylinder A R hR) where
  h := cylinder A R hR
  h₀ := rfl
  h₁ := rfl
  rel := by
    apply NatTrans.ext
    funext q
    apply ConcreteCategory.hom_ext
    intro x
    exact False.elim x.1.2

private noncomputable def spatial {p : ℕ} (i : Fin (p+1)) : Fin (p+2) → Fin (p+1) :=
  fun k => (SSet.prodStdSimplex.nonDegenerateEquiv₁.{0} i).val.1 k

private noncomputable def temporal {p : ℕ} (i : Fin (p+1)) : Fin (p+2) → Fin 2 :=
  fun k => (SSet.prodStdSimplex.nonDegenerateEquiv₁.{0} i).val.2 k

/-- The signed sum uses exactly these standard affine simplices. -/
private theorem piece_eq (A : Transform E) (R : E → E) (hR : Continuous R)
    {p : ℕ} (i : Fin (p+1)) (s : Simplex p E) :
    W863PrismTransport.piece (homotopy A R hR) i s =
      simplex R hR s (A.obj s) (spatial i) (temporal i) := by
  let α := (SSet.prodStdSimplex.nonDegenerateEquiv₁.{0} i).val.1
  let τ := (SSet.prodStdSimplex.nonDegenerateEquiv₁.{0} i).val.2
  change simplexEquiv (p+1) E ((cylinder A R hR).app _
    ((SSet.yonedaEquiv.symm ((simplexEquiv p E).symm s)).app _ α, τ)) = _
  rw [cylinder_apply, ← SSet.stdSimplex.map_objEquiv_op_apply, simplexEquiv_map,
    Equiv.apply_symm_apply]
  exact evaluate_pulled A R hR s (spatial i) (temporal i)

private theorem constant_mass {q : ℕ} (a : Fin 2) (y : BarySimplex q) :
    (_root_.stdSimplex.map (fun _ : Fin (q+1) => a) y).val 1 = if a = 1 then 1 else 0 := by
  change (FunOnFinite.linearMap ℝ ℝ (fun _ : Fin (q+1) => a) y.val) 1 = _
  rw [FunOnFinite.linearMap_apply_apply]
  by_cases h : a = 1 <;> simp [h, y.property.2]

private theorem zero_simplex (A : Transform E) (R : C(E,E)) {p : ℕ} (s : Simplex p E) :
    simplexEquiv _ E ((SSet.ι₀ ≫ cylinder A R R.continuous).app _
      ((simplexEquiv p E).symm s)) = R.comp s := by
  let x := (simplexEquiv p E).symm s
  let st := (SSet.ι₀ (X := singularSet E)).app (op ⦋p⦌) x
  change simplexEquiv p E ((cylinder A R R.continuous).app _ (st.1, st.2)) = _
  have fst : st.1 = x := SSet.ι₀_app_fst x
  have timeEq : (fun k : Fin (p+1) => st.2 k) = fun _ => (0 : Fin 2) :=
    funext (SSet.ι₀_app_snd_apply x)
  rw [cylinder_apply, fst, timeEq]
  change evaluate A R R.continuous (simplexEquiv p E ((simplexEquiv p E).symm s))
    (fun _ => (0 : Fin 2)) = _
  rw [Equiv.apply_symm_apply]
  apply ContinuousMap.ext
  intro t
  rw [evaluate_apply, constant_mass]
  have hn : (0 : Fin 2) ≠ 1 := by decide
  simp only [hn, if_false, blend_zero, ContinuousMap.comp_apply]

private theorem one_simplex (A : Transform E) (R : C(E,E)) {p : ℕ} (s : Simplex p E) :
    simplexEquiv _ E ((SSet.ι₁ ≫ cylinder A R R.continuous).app _
      ((simplexEquiv p E).symm s)) = R.comp (A.obj s) := by
  let x := (simplexEquiv p E).symm s
  let st := (SSet.ι₁ (X := singularSet E)).app (op ⦋p⦌) x
  change simplexEquiv p E ((cylinder A R R.continuous).app _ (st.1, st.2)) = _
  have fst : st.1 = x := SSet.ι₁_app_fst x
  have timeEq : (fun k : Fin (p+1) => st.2 k) = fun _ => (1 : Fin 2) :=
    funext (SSet.ι₁_app_snd_apply x)
  rw [cylinder_apply, fst, timeEq]
  change evaluate A R R.continuous (simplexEquiv p E ((simplexEquiv p E).symm s))
    (fun _ => (1 : Fin 2)) = _
  rw [Equiv.apply_symm_apply]
  apply ContinuousMap.ext
  intro t
  rw [evaluate_apply, constant_mass]
  change R (blend 1 (s t) (A.obj s t)) = R (A.obj s t)
  exact congrArg R (blend_one (s t) (A.obj s t))

end W863NaturalCylinder
-- W863SupportClasses
/- Supported representatives for the chain model in the registered Hodge statement. -/

namespace W863SupportClasses

open OMA.S_wp_hodge_conjecture

variable {E : Type*} [TopologicalSpace E]

/-- Rational chains whose nonzero simplices have image in the specified set. -/
private noncomputable def supportedChains (j : ℕ) (X : Set E) : Submodule ℚ (Chain j E) :=
  Finsupp.supported ℚ ℚ {s : Simplex j E | ∀ t, s t ∈ X}

private theorem mem_supportedChains {j : ℕ} (X : Set E) (c : Chain j E) :
    c ∈ supportedChains j X ↔ ChainIn X c := by
  change ((↑c.support : Set (Simplex j E)) ⊆ {s | ∀ t, s t ∈ X}) ↔ _
  constructor
  · intro h s hs
    exact h (Finsupp.mem_support_iff.mpr hs)
  · intro h s hs
    exact h s (Finsupp.mem_support_iff.mp hs)

/-- The cycle submodule in each degree, including degree zero. -/
private noncomputable def cycles (F : Type*) [TopologicalSpace F] :
    (j : ℕ) → Submodule ℚ (Chain j F)
  | 0 => ⊤
  | j + 1 => (boundary j (E := F)).ker

private theorem mem_cycles {j : ℕ} (c : Chain j E) : c ∈ cycles E j ↔ IsCycle c := by
  cases j with
  | zero => exact ⟨fun _ => trivial, fun _ => Submodule.mem_top⟩
  | succ j => exact LinearMap.mem_ker

end W863SupportClasses

-- W863OrdinaryPrismSupport
/- Support and boundary of the simplicial prism on ordinary rational chains. -/

namespace W863PrismSupport

open OMA.S_wp_hodge_conjecture W863SingularSimplex W863PrismTransport
open W863SupportClasses
open CategoryTheory
open scoped BigOperators

section Linear
variable {E V : Type*} [TopologicalSpace E] [AddCommGroup V] [Module ℚ V]

private theorem sum_on_support {j : ℕ} (L : Chain j E →ₗ[ℚ] V) (c : Chain j E) :
    L c = ∑ s ∈ c.support, L (Finsupp.single s (c s)) := by
  classical
  rw [← map_sum]
  exact congrArg L (Finsupp.sum_single c).symm

private theorem agree_on_support {j : ℕ} (L M : Chain j E →ₗ[ℚ] V) (c : Chain j E)
    (agree : ∀ s ∈ c.support, L (Finsupp.single s (c s)) = M (Finsupp.single s (c s))) :
    L c = M c := by
  rw [sum_on_support L c, sum_on_support M c]
  exact Finset.sum_congr rfl agree

end Linear

variable {E : Type} [TopologicalSpace E] {f g : singularSet E ⟶ singularSet E}

private theorem prism_mem (H : SSet.Homotopy f g) {j : ℕ} (V : Submodule ℚ (Chain (j+1) E))
    (c : Chain j E)
    (h : ∀ s ∈ c.support, ∀ i : Fin (j+1), Finsupp.single (piece H i s) (c s) ∈ V) :
    prism H j c ∈ V := by
  classical
  rw [sum_on_support (prism H j) c]
  apply V.sum_mem
  intro s hs
  rw [prism_single]
  exact V.neg_mem (V.sum_mem fun i _ => V.toAddSubgroup.zsmul_mem (h s hs i) _)

private theorem inside_prism (H : SSet.Homotopy f g) {j : ℕ} (X : Set E) (c : Chain j E)
    (inside : ∀ s ∈ c.support, ∀ i : Fin (j+1), ∀ t, piece H i s t ∈ X) :
    ChainIn X (prism H j c) := by
  apply (mem_supportedChains X _).mp
  exact prism_mem H _ c (fun s hs i => Finsupp.single_mem_supported ℚ _ (inside s hs i))

private theorem boundary_on_cycle (H : SSet.Homotopy f g) {j : ℕ} (c : Chain j E) (hc : IsCycle c) :
    boundary j (prism H j c) = endpoint f j c - endpoint g j c := by
  cases j with
  | zero => exact boundary_zero H c
  | succ j =>
    change boundary j c = 0 at hc
    rw [boundary_succ, hc, map_zero, sub_zero]

end W863PrismSupport

end FiniteCycleTemplates
end

-- Variance
section
noncomputable section
namespace Review06.Smoothing
open OMA.S_wp_hodge_conjecture
open FiniteCycleTemplates FiniteCycleTemplates.W863Bernstein
open Set Filter
open scoped BigOperators Classical ContDiff Topology

variable {q m : ℕ}

private def contrast (x : BarySimplex q) (i l : Fin (q+1)) : ℝ :=
  (if l = i then 1 else 0) - x.val i

private lemma mean_zero (x : BarySimplex q) (i : Fin (q+1)) :
    ∑ l, x.val l * contrast x i l = 0 := by
  simp only [contrast,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,x.property.2]
  simp

private lemma contrast_le (x : BarySimplex q) (i l : Fin (q+1)) :
    contrast x i l * contrast x i l ≤ 1 := by
  have hl := x.property.1 i
  have hu : x.val i ≤ 1 :=
    (Finset.single_le_sum (f := x.val) (fun a _ => x.property.1 a) (Finset.mem_univ i)).trans_eq
      x.property.2
  unfold contrast
  split_ifs <;> nlinarith

private lemma mixed_zero (x : BarySimplex q) (i : Fin (q+1)) {r s : Fin m} (ne : r ≠ s) :
    ∑ w : Fin m → Fin (q+1), weight x w * (contrast x i (w r) * contrast x i (w s)) = 0 := by
  let f (p : Fin m) (l : Fin (q+1)) := x.val l *
    ((if p = r then contrast x i l else 1) * (if p = s then contrast x i l else 1))
  have zero : (∏ p : Fin m, ∑ l, f p l) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ r) ?_
    simpa only [f,if_pos rfl,if_true,if_neg ne,mul_one] using mean_zero x i
  rw [Fintype.prod_sum] at zero
  refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) zero
  simp only [f,weight,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,if_true]

private lemma moment (x : BarySimplex q) (i : Fin (q+1)) (r s : Fin m) :
    ∑ w : Fin m → Fin (q+1), weight x w * (contrast x i (w r) * contrast x i (w s))
      ≤ if r = s then 1 else 0 := by
  split_ifs with h
  · subst s
    refine le_trans (Finset.sum_le_sum (fun w _ =>
      mul_le_of_le_one_right (weight_nonneg x w) (contrast_le x i (w r)))) ?_
    exact (sum_weight x).le
  exact (mixed_zero x i h).le

private lemma contrast_node (hm : 0 < m) (x : BarySimplex q) (i : Fin (q+1))
    (w : Fin m → Fin (q+1)) :
    (m : ℝ) * ((node hm w).val i - x.val i) = ∑ r, contrast x i (w r) := by
  have pos : (m : ℝ) ≠ 0 := by positivity
  rw [node_coord,mul_sub,mul_div_cancel₀ _ pos]
  simp only [contrast,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]

private theorem coordinate_variance (hm : 0 < m) (x : BarySimplex q) (i : Fin (q+1)) :
    ∑ w : Fin m → Fin (q+1), weight x w * ((node hm w).val i - x.val i)^2 ≤ 1 / (m : ℝ) := by
  have pos : 0 < (m : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ (pow_pos pos 2)
  rw [Finset.mul_sum]
  calc
    _ = ∑ w : Fin m → Fin (q+1), ∑ r, ∑ s,
        weight x w * (contrast x i (w r) * contrast x i (w s)) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [mul_left_comm,← mul_pow,contrast_node hm,pow_two,Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = ∑ r, ∑ s, ∑ w : Fin m → Fin (q+1),
        weight x w * (contrast x i (w r) * contrast x i (w s)) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ ∑ r : Fin m, ∑ s : Fin m, if r = s then (1:ℝ) else 0 :=
      Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => moment x i r s
    _ = (m : ℝ)^2 * (1 / (m : ℝ)) := by simp;field_simp

private def sq (x y : BarySimplex q) := ∑ i, (x.val i - y.val i)^2

private lemma metric_nonneg (x y : BarySimplex q) : 0 ≤ sq x y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma total_variance (hm : 0 < m) (x : BarySimplex q) :
    ∑ w : Fin m → Fin (q+1), weight x w * sq (node hm w) x ≤ (q+1:ℝ) / m := by
  simp only [sq,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun i _ => coordinate_variance hm x i)).trans_eq ?_
  simp [div_eq_mul_inv]

end Review06.Smoothing

end
end

-- Uniform
section
noncomputable section
namespace Review06.Smoothing
open OMA.S_wp_hodge_conjecture
open FiniteCycleTemplates FiniteCycleTemplates.W863Bernstein
open Set Filter
open scoped BigOperators Classical ContDiff Topology

variable {q m : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma gap {x y : BarySimplex q} {δ : ℝ} (hp : 0 < δ) (far : ¬ dist x y < δ) :
    δ^2 ≤ sq x y := by
  change ¬ dist x.val y.val < δ at far
  rw [dist_pi_lt_iff hp] at far
  push Not at far
  obtain ⟨i,hi⟩ := far
  rw [Real.dist_eq] at hi
  refine (pow_le_pow_left₀ hp.le hi 2).trans ?_
  rw [sq_abs]
  exact Finset.single_le_sum (f := fun i => (x.val i - y.val i)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

omit [NormedSpace ℝ E] in
private lemma modulus (s : Simplex q E) {ε : ℝ} (ep : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, dist (s x) (s y) ≤ ε + C * sq x y := by
  obtain ⟨δ,hδ,u⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous s.continuous) ε ep
  obtain ⟨B,b⟩ := Metric.isBounded_iff.mp (isCompact_range s.continuous).isBounded
  refine ⟨max 0 B / δ^2,by positivity,fun x y => ?_⟩
  by_cases h : dist x y < δ
  · exact (u h).le.trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (metric_nonneg x y)))
  have z := gap hδ h
  refine (b (mem_range_self x) (mem_range_self y)).trans ?_
  apply le_add_of_nonneg_of_le ep.le
  exact (le_max_right 0 B).trans ((div_mul_cancel₀ _ (by positivity : δ^2 ≠ 0)).symm.le.trans
    (mul_le_mul_of_nonneg_left z (by positivity)))

private lemma approx_bound (s : Simplex q E) (hm : 0 < m) {ε C : ℝ} (pos : 0 ≤ C)
    (bound : ∀ x y, dist (s x) (s y) ≤ ε + C * sq x y) (x : BarySimplex q) :
    dist (approxSimplex hm s x) (s x) ≤ ε + C * ((q+1:ℝ)/m) := by
  have diff : approxSimplex hm s x - s x =
      ∑ w : Fin m → Fin (q+1), weight x w • (s (node hm w) - s x) := by
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,sum_weight,one_smul]
    rfl
  rw [dist_eq_norm,diff]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ w : Fin m → Fin (q+1), weight x w * (ε + C * sq (node hm w) x) := by
      refine Finset.sum_le_sum fun w _ => ?_
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (weight_nonneg x w),← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (bound _ _) (weight_nonneg _ _)
    _ = ε + C * ∑ w : Fin m → Fin (q+1), weight x w * sq (node hm w) x := by
      simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,sum_weight,one_mul]
      rw [Finset.mul_sum]
      exact congrArg (ε + ·) (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (total_variance hm x) pos)

private theorem eventually_close (s : Simplex q E) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ hm : 0 < m, ∀ x, dist (approxSimplex hm s x) (s x) < ε := by
  obtain ⟨C,pos,bound⟩ := modulus s (half_pos ep)
  have lim : Tendsto (fun m : ℕ => C * ((q+1:ℝ)/m)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := C)).mul
        ((tendsto_const_nhds (x := (q+1:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [lim.eventually (gt_mem_nhds (half_pos ep))] with m small hm x
  exact (approx_bound s hm pos bound x).trans_lt
    ((add_lt_add_right small (ε/2)).trans_eq (add_halves ε))

private theorem common_degree (c : Chain q E) {ε : ℝ} (ep : 0 < ε) :
    ∃ m : ℕ, ∃ hm : 0 < m, ∀ s ∈ c.support, ∀ x,
      dist (approxSimplex hm s x) (s x) < ε := by
  have all : ∀ᶠ m : ℕ in atTop, ∀ s ∈ c.support, ∀ hm : 0 < m, ∀ x,
      dist (approxSimplex hm s x) (s x) < ε :=
    (eventually_all_finset _).mpr fun s _ => eventually_close s ep
  obtain ⟨m,hm,ev⟩ := ((eventually_gt_atTop (0:ℕ)).and all).exists
  exact ⟨m,hm,fun s hs => ev s hs hm⟩

end Review06.Smoothing

end
end

-- SmoothCore
section
noncomputable section
namespace Review06.Smoothing
open OMA.S_wp_hodge_conjecture
open FiniteCycleTemplates FiniteCycleTemplates.W863Bernstein
open Set Filter
open scoped BigOperators Classical ContDiff Topology

open CategoryTheory
open FiniteCycleTemplates.W863SingularHomology
open FiniteCycleTemplates.W863PrismTransport
open FiniteCycleTemplates.W863PrismSupport
open FiniteCycleTemplates.W863PrismCoordinates
open FiniteCycleTemplates.W863NaturalCylinder
open FiniteCycleTemplates.W863SupportClasses
open FiniteCycleTemplates.W863BernsteinNatural

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q m : ℕ} {X : Set E}

private def smoothSpace (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (q : ℕ) :
    Submodule ℚ (Chain q E) :=
  Finsupp.supported ℚ ℚ {s : Simplex q E | IsSmoothSimplex s}

private lemma smooth_mem {c : Chain q E} : c ∈ smoothSpace E q ↔ IsSmoothChain c := by
  change ((↑c.support : Set (Simplex q E)) ⊆ {s | IsSmoothSimplex s}) ↔ _
  exact ⟨fun z s hs => z (Finsupp.mem_support_iff.mpr hs),
    fun z s hs => z s (Finsupp.mem_support_iff.mp hs)⟩

private def approx (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (hm : 0 < m) : Transform E where
  obj s := approxSimplex hm s
  map_obj v s := approxSimplex_map hm v s

private lemma smooth_output (R : C(E,E)) (hR : ContDiff ℝ ∞ R) (hm : 0 < m) (c : Chain q E) :
    endpoint (SSet.ι₁ ≫ cylinder (approx E hm) R R.continuous) q c ∈ smoothSpace E q := by
  rw [sum_on_support]
  apply Submodule.sum_mem
  intro s _
  rw [endpoint_single,one_simplex]
  apply Finsupp.single_mem_supported
  obtain ⟨g,hg,eg⟩ := approxSimplex_smooth hm s
  exact ⟨R ∘ g,fun k => ((contDiff_infty.mp hR) k).comp (hg k),
    fun x => congrArg R (eg x)⟩

private lemma smooth_prism (R : C(E,E)) (hR : ContDiff ℝ ∞ R) (hm : 0 < m) {c : Chain q E}
    (sc : IsSmoothChain c) :
    prism (homotopy (approx E hm) R R.continuous) q c ∈ smoothSpace E (q+1) := by
  apply prism_mem
  intro s hs i
  rw [piece_eq]
  apply Finsupp.single_mem_supported
  exact smooth_simplex R hR s (approxSimplex hm s) (sc s (Finsupp.mem_support_iff.mp hs))
    (approxSimplex_smooth hm s) _ _

omit [NormedSpace ℝ E] in
private lemma supported_bd {c : Chain (q+1) E} (hc : ChainIn X c) :
    ChainIn X (boundary q c) := by
  apply (mem_supportedChains X _).mp
  rw [sum_on_support]
  apply Submodule.sum_mem
  intro s hs
  rw [boundary,Finsupp.linearCombination_single]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  apply Finsupp.single_mem_supported
  exact fun x => hc s (Finsupp.mem_support_iff.mp hs) _

private def regularBoundary : {q : ℕ} → Chain q E → Prop
  | 0,_ => True
  | k+1,c => IsSmoothChain (boundary k c)

private lemma smooth_correction (R : C(E,E)) (hR : ContDiff ℝ ∞ R) (hm : 0 < m)
    (fix : ∀ x ∈ X, R x = x) {c : Chain q E} (ic : ChainIn X c) (sc : regularBoundary c) :
    IsSmoothChain (c - boundary q (prism (homotopy (approx E hm) R R.continuous) q c)) := by
  have same : endpoint (SSet.ι₀ ≫ cylinder (approx E hm) R R.continuous) q c = c := by
    apply agree_on_support _ (LinearMap.id : Chain q E →ₗ[ℚ] Chain q E) c
    intro s hs
    have he : R.comp s = s := ContinuousMap.ext fun x => fix _ (ic s (Finsupp.mem_support_iff.mp hs) x)
    rw [endpoint_single,zero_simplex,he,LinearMap.id_apply]
  apply smooth_mem.mp
  cases q with
  | zero =>
    rw [boundary_zero,same,sub_sub_cancel]
    exact smooth_output R hR hm c
  | succ q =>
    rw [boundary_succ,same,sub_sub,sub_sub_cancel]
    exact Submodule.add_mem _ (smooth_output R hR hm c) (smooth_prism R hR hm sc)

end Review06.Smoothing

end
end

-- Relative
section
noncomputable section
namespace Review06.Smoothing
open OMA.S_wp_hodge_conjecture
open FiniteCycleTemplates FiniteCycleTemplates.W863Bernstein
open Set Filter
open scoped BigOperators Classical ContDiff Topology

open CategoryTheory
open FiniteCycleTemplates.W863SingularHomology
open FiniteCycleTemplates.W863PrismTransport
open FiniteCycleTemplates.W863PrismSupport
open FiniteCycleTemplates.W863PrismCoordinates
open FiniteCycleTemplates.W863NaturalCylinder
open FiniteCycleTemplates.W863SupportClasses
open FiniteCycleTemplates.W863BernsteinNatural

variable {n d k q : ℕ} {X : Set (HSpace n)}

/-- Smooth a continuous chain with smooth boundary. This keeps the chain in
X and returns an actual filling. Subtracting the boundary of the filling
does not change the original boundary. -/
private theorem relative_smoothing (hx : SmoothProj n d X) {a : Chain q (HSpace n)}
    (ia : ChainIn X a) (ha : regularBoundary a) :
    ∃ u : Chain q (HSpace n), ChainIn X u ∧ IsSmoothChain u ∧
      ∃ b : Chain (q+1) (HSpace n), ChainIn X b ∧ boundary q b = a - u := by
  obtain ⟨r,dr,fix,δ,hδ,tube⟩ := uniform_tube hx
  let R : C(HSpace n,HSpace n) := ⟨r,dr.continuous⟩
  obtain ⟨m,hm,close⟩ := common_degree a hδ
  let b := prism (homotopy (approx (HSpace n) hm) R R.continuous) q a
  have ib : ChainIn X b := by
    apply inside_prism
    intro s hs i
    rw [piece_eq]
    exact stays_in R R.continuous tube s (approxSimplex hm s)
      (ia s (Finsupp.mem_support_iff.mp hs)) (close s hs) _ _
  have inside : ChainIn X (a - boundary q b) :=
    (mem_supportedChains X _).mp ((supportedChains q X).sub_mem
      ((mem_supportedChains X _).mpr ia) ((mem_supportedChains X _).mpr (supported_bd ib)))
  exact ⟨a - boundary q b,inside,smooth_correction R dr hm fix ia ha,b,ib,
    (sub_sub_cancel a (boundary q b)).symm⟩

private theorem smooth_cycle (hx : SmoothProj n d X) {a : Chain q (HSpace n)}
    (ia : ChainIn X a) (za : IsCycle a) :
    ∃ u : Chain q (HSpace n), ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u ∧
      ∃ b : Chain (q+1) (HSpace n), ChainIn X b ∧ boundary q b = a - u := by
  have reg : regularBoundary a := by
    cases q with
    | zero => trivial
    | succ q =>
      change boundary q a = 0 at za
      change IsSmoothChain (boundary q a)
      rw [za]
      exact smooth_mem.mp (Submodule.zero_mem _)
  obtain ⟨u,iu,su,b,ib,hb⟩ := relative_smoothing hx ia reg
  have cy := (mem_cycles (boundary q b)).mpr (isCycle_boundary q b)
  have sub := (cycles (HSpace n) q).sub_mem ((mem_cycles a).mpr za) cy
  rw [hb,sub_sub_cancel] at sub
  exact ⟨u,iu,su,(mem_cycles _).mp sub,b,ib,hb⟩

end Review06.Smoothing

end
end



-- FiniteTemplates
section
/-!
The remaining finite-template calculation, from @William7743's
wp-hodge-conjecture.R3.H2.R1.H1, blob 3cd76b4de30d8018b21e6487025217abea78a19d.
These sections adapt @tharunekam's W863 retraction and subdivision
methods, under the same Apache 2.0 terms as Retraction.
-/

namespace FiniteCycleTemplates
namespace W863RipsRealization

open scoped BigOperators
open Set OMA.S_wp_hodge_conjecture W863PrismCoordinates

variable {ι : Type*} [Fintype ι]

private theorem positive_coordinate (t : ↥(_root_.stdSimplex ℝ ι)) : ∃ i, 0 < t.val i := by
  by_contra! nonpos
  have zero : (∑ i, t.val i) = 0 :=
    Finset.sum_eq_zero fun i _ => (nonpos i).antisymm (t.property.1 i)
  rw [t.property.2] at zero
  exact one_ne_zero zero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def barycenter (c : ι → E) (t : ↥(_root_.stdSimplex ℝ ι)) : E := ∑ i, t.val i • c i

private theorem continuous_barycenter (c : ι → E) : Continuous (barycenter c) := by
  unfold barycenter
  exact continuous_finsetSum (Finset.univ : Finset ι) fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const

/-- Only positive coordinates constrain the centers. At least one coordinate
is positive, which makes the distance estimate strict. -/
private theorem dist_barycenter_lt (c : ι → E) (t : ↥(_root_.stdSimplex ℝ ι)) (x : E) {δ : ℝ}
    (near : ∀ i, 0 < t.val i → dist (c i) x < δ) :
    dist (barycenter c t) x < δ := by
  have diff : (∑ i, t.val i • (c i - x)) = barycenter c t - x := by
    simp only [barycenter, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      t.property.2, one_smul]
  have leterm (i : ι) : t.val i * dist (c i) x ≤ t.val i * δ := by
    by_cases hi : 0 < t.val i
    · exact mul_le_mul_of_nonneg_left (near i hi).le hi.le
    · rw [(le_of_not_gt hi).antisymm (t.property.1 i), zero_mul, zero_mul]
  obtain ⟨j, hj⟩ := positive_coordinate t
  calc
    dist (barycenter c t) x = ‖∑ i, t.val i • (c i - x)‖ := by rw [dist_eq_norm, diff]
    _ ≤ ∑ i, ‖t.val i • (c i - x)‖ := norm_sum_le _ _
    _ = ∑ i, t.val i * dist (c i) x := Finset.sum_congr rfl fun i _ => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (t.property.1 i), dist_eq_norm]
    _ < ∑ i, t.val i * δ := Finset.sum_lt_sum (fun i _ => leterm i)
      ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left (near j hj) hj⟩
    _ = δ := by rw [← Finset.sum_mul, t.property.2, one_mul]

end W863RipsRealization

-- W863VertexRounding
/- Rounding the vertices of a sufficiently small simplex produces one of a
finite list of affine simplices. The selection of a center at a vertex may be
discontinuous; interpolation has continuous barycentric coefficients. -/

namespace W863VertexRounding

open OMA.S_wp_hodge_conjecture W863BernsteinNatural W863RipsRealization
open scoped BigOperators

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type}

private noncomputable def affineSimplex {j : ℕ} (a : Fin (j+1) → E) : Simplex j E :=
  ⟨barycenter a, continuous_barycenter a⟩

private theorem affine_map {p q : ℕ} (a : Fin (p+1) → E) (v : Fin (q+1) → Fin (p+1)) :
    (affineSimplex a).comp (vertexMap v) = affineSimplex (a ∘ v) := by
  classical
  apply ContinuousMap.ext
  intro x
  change (∑ i, ((_root_.stdSimplex.map v x).val i) • a i) = ∑ k, x.val k • a (v k)
  simp only [map_coord, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp

private noncomputable def labels {j : ℕ} (Q : E → ι) (s : Simplex j E) (i : Fin (j+1)) : ι :=
  Q (s (_root_.stdSimplex.vertex i))

omit [NormedSpace ℝ E] in
private theorem labels_map {p q : ℕ} (Q : E → ι) (v : Fin (q+1) → Fin (p+1)) (s : Simplex p E) :
    labels Q (s.comp (vertexMap v)) = labels Q s ∘ v := by
  funext i
  change Q (s (_root_.stdSimplex.map v (_root_.stdSimplex.vertex i))) = Q (s (_root_.stdSimplex.vertex (v i)))
  rw [_root_.stdSimplex.map_vertex]

private noncomputable def transform (c : ι → E) (Q : E → ι) : W863NaturalCylinder.Transform E where
  obj s := affineSimplex (c ∘ labels Q s)
  map_obj v s := by
    rw [affine_map, labels_map, Function.comp_assoc]

private theorem close {j : ℕ} (c : ι → E) (Q : E → ι) {X : Set E} {δ : ℝ}
    (near : ∀ x ∈ X, dist (c (Q x)) x < δ / 2)
    (s : Simplex j E) (inside : ∀ x, s x ∈ X)
    (small : ∀ x y, dist (s x) (s y) < δ / 2) (x : BarySimplex j) :
    dist ((transform c Q).obj s x) (s x) < δ := by
  change dist (barycenter (c ∘ labels Q s) x) (s x) < δ
  refine dist_barycenter_lt (c ∘ labels Q s) x (s x) ?_
  intro i _
  let v : BarySimplex j := _root_.stdSimplex.vertex i
  calc
    dist (c (Q (s v))) (s x) ≤ dist (c (Q (s v))) (s v) + dist (s v) (s x) := dist_triangle _ _ _
    _ < δ / 2 + δ / 2 := add_lt_add (near _ (inside v)) (small v x)
    _ = δ := add_halves _

variable [Fintype ι]

/-- The family is fixed in degree j and independent of the input chain. -/
private noncomputable def templates (j : ℕ) (c : ι → E) (R : C(E,E)) : Finset (Simplex j E) := by
  classical
  exact (Finset.univ : Finset (Fin (j+1) → ι)).image (fun v => R.comp (affineSimplex (c ∘ v)))

private theorem mem_templates {j : ℕ} (c : ι → E) (Q : E → ι) (R : C(E,E)) (s : Simplex j E) :
    R.comp ((transform c Q).obj s) ∈ templates j c R := by
  classical
  exact Finset.mem_image.mpr ⟨labels Q s, Finset.mem_univ _, rfl⟩

end W863VertexRounding
-- W863OrdinaryRounding
/- Vertex rounding and its explicit supported filling for ordinary rational chains. -/

namespace W863SmallRepresentatives

open CategoryTheory OMA.S_wp_hodge_conjecture
open W863SingularHomology W863PrismTransport W863PrismSupport W863PrismCoordinates
open W863NaturalCylinder W863VertexRounding

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E} {j : ℕ}

omit [NormedSpace ℝ E] in
private theorem cycle_of_boundary_sub {c a : Chain j E} (hz : IsCycle c) (P : Chain (j+1) E)
    (hp : boundary j P = c - a) : IsCycle a := by
  have origin := (W863SupportClasses.mem_cycles c).mpr hz
  have boundary_mem := (W863SupportClasses.mem_cycles (boundary j P)).mpr (isCycle_boundary j P)
  apply (W863SupportClasses.mem_cycles a).mp
  have h := (W863SupportClasses.cycles E j).sub_mem origin boundary_mem
  have back : c - (c - a) = a := by abel
  rwa [hp, back] at h

private noncomputable def rounded {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E)) (j : ℕ) :
    Chain j E →ₗ[ℚ] Chain j E :=
  Finsupp.lmapDomain ℚ ℚ (fun s : Simplex j E => R.comp ((transform c Q).obj s))

private theorem rounded_single {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E))
    (s : Simplex j E) (v : ℚ) : rounded c Q R j (Finsupp.single s v) =
      Finsupp.single (R.comp ((transform c Q).obj s)) v := Finsupp.mapDomain_single

private theorem rounded_preimage {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E))
    (a : Chain j E) (s : Simplex j E) (hs : s ∈ (rounded c Q R j a).support) :
    ∃ t ∈ a.support, R.comp ((transform c Q).obj t) = s := by
  classical
  exact Finset.mem_image.mp
    (Finsupp.mapDomain_support (f := fun t : Simplex j E => R.comp ((transform c Q).obj t))
      (s := a) hs)

/-- The explicit vertex-rounded chain comes with a filling in X. Tracking
the rounded chain identifies the actual words surviving cancellation. -/
private theorem rounded_filling {ι : Type} (c : ι → E) (Q : E → ι) (R : C(E,E))
    (fixed : ∀ x ∈ X, R x = x) {δ : ℝ}
    (near : ∀ x ∈ X, dist (c (Q x)) x < δ / 2)
    (tube : ∀ x ∈ X, ∀ y : E, dist y x < δ → ∀ t ∈ Set.Icc (0:ℝ) 1, R (blend t x y) ∈ X)
    (a : Chain j E) (hx : ChainIn X a) (hz : IsCycle a)
    (small : ∀ s ∈ a.support, ∀ x y, dist (s x) (s y) < δ / 2) :
    ChainIn X (rounded c Q R j a) ∧ IsCycle (rounded c Q R j a) ∧
      ∃ b : Chain (j+1) E, ChainIn X b ∧ boundary j b = a - rounded c Q R j a := by
  classical
  let A := transform c Q
  let H := homotopy A R R.continuous
  let z := rounded c Q R j a
  have approximates (s : Simplex j E) (hs : s ∈ a.support) :
      ∀ x, dist (A.obj s x) (s x) < δ :=
    close c Q near s (hx s (Finsupp.mem_support_iff.mp hs)) (small s hs)
  have inside : ChainIn X z := by
    intro t ht x
    obtain ⟨s, hs, rfl⟩ := rounded_preimage c Q R a t (Finsupp.mem_support_iff.mpr ht)
    simpa only [ContinuousMap.comp_apply, blend_one] using tube (s x)
      (hx s (Finsupp.mem_support_iff.mp hs) x) (A.obj s x) (approximates s hs x) 1 ⟨zero_le_one, le_rfl⟩
  have zero_end : endpoint (SSet.ι₀ ≫ cylinder A R R.continuous) j a = a := by
    apply agree_on_support _ (LinearMap.id : Chain j E →ₗ[ℚ] Chain j E) a
    intro s hs
    have he : R.comp s = s := ContinuousMap.ext fun x => fixed _ (hx s (Finsupp.mem_support_iff.mp hs) x)
    rw [endpoint_single, zero_simplex, he, LinearMap.id_apply]
  have one_end : endpoint (SSet.ι₁ ≫ cylinder A R R.continuous) j a = z := by
    apply agree_on_support _ (rounded c Q R j) a
    intro s _
    rw [endpoint_single, one_simplex, rounded_single]
  have boundary_eq : boundary j (prism H j a) = a - z :=
    (boundary_on_cycle H a hz).trans (congrArg₂ (fun u v : Chain j E => u-v) zero_end one_end)
  have in_prism : ChainIn X (prism H j a) := by
    apply inside_prism
    intro s hs i
    rw [show piece H i s = _ from piece_eq A R R.continuous i s]
    exact stays_in R R.continuous tube s (A.obj s) (hx s (Finsupp.mem_support_iff.mp hs))
      (approximates s hs) (spatial i) (temporal i)
  have cy := cycle_of_boundary_sub hz _ boundary_eq
  exact ⟨inside, cy, prism H j a, in_prism, boundary_eq⟩

end W863SmallRepresentatives

-- W863SubdivisionMesh
/- Mesh loss for a simplex of barycenters of nested faces. All sets index
vertex positions; the vertex map itself need not be injective. -/

namespace W863SubdivisionMesh

open Set Metric
open scoped BigOperators

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def mean (v : ι → E) (S : Finset ι) : E :=
  (S.card : ℝ)⁻¹ • ∑ i ∈ S, v i

private theorem mean_mem_convex (v : ι → E) (S : Finset ι) (hS : S.Nonempty)
    {C : Set E} (hc : Convex ℝ C) (hv : ∀ i ∈ S, v i ∈ C) : mean v S ∈ C := by
  have pos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have total : 0 < ∑ _i ∈ S, (1 : ℝ) := by simpa using pos
  have mem : S.centerMass (fun _ => (1 : ℝ)) v ∈ C :=
    hc.centerMass_mem (fun _ _ => zero_le_one) total hv
  simpa [mean, Finset.centerMass] using mem

private theorem card_smul_centered (v : ι → E) (S : Finset ι) (hS : S.Nonempty) (x : E) :
    (S.card : ℝ) • (mean v S - x) = ∑ i ∈ S, (v i - x) := by
  have pos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  rw [smul_sub, mean, smul_smul, mul_inv_cancel₀ pos.ne', one_smul,
    Finset.sum_sub_distrib, Finset.sum_const, Nat.cast_smul_eq_nsmul]

/-- Exact size-dependent diameter bound. The centered sum on S cancels
identically, leaving at most one contribution of size D for each vertex of
T outside S. -/
private theorem nested_ratio [DecidableEq ι] (v : ι → E) {S T : Finset ι}
    (hS : S.Nonempty) (sub : S ⊆ T) {D : ℝ}
    (diam : ∀ i ∈ T, ∀ j ∈ T, dist (v i) (v j) ≤ D) :
    dist (mean v T) (mean v S) ≤ ((T \ S).card : ℝ) / T.card * D := by
  have hT : T.Nonempty := hS.mono sub
  have pos : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have centered : (∑ i ∈ S, (v i - mean v S)) = 0 := by
    rw [← card_smul_centered v S hS, sub_self, smul_zero]
  have keep : (∑ i ∈ T \ S, (v i - mean v S)) = ∑ i ∈ T, (v i - mean v S) := by
    have h : (∑ i ∈ T \ S, (v i - mean v S)) + (∑ i ∈ S, (v i - mean v S)) =
        ∑ i ∈ T, (v i - mean v S) := Finset.sum_sdiff sub
    simpa only [centered, add_zero] using h
  have near (i : ι) (hi : i ∈ T) : ‖v i - mean v S‖ ≤ D := by
    have inside : mean v S ∈ closedBall (v i) D :=
      mean_mem_convex v S hS (convex_closedBall _ _) fun j hj => diam j (sub hj) i hi
    rw [mem_closedBall, dist_comm, dist_eq_norm] at inside
    exact inside
  have bound : (T.card : ℝ) * dist (mean v T) (mean v S) ≤ ((T \ S).card : ℝ) * D := calc
    _ = ‖(T.card : ℝ) • (mean v T - mean v S)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg pos.le, dist_eq_norm]
    _ = ‖∑ i ∈ T \ S, (v i - mean v S)‖ := by rw [card_smul_centered v T hT, keep]
    _ ≤ ∑ i ∈ T \ S, ‖v i - mean v S‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ T \ S, D := Finset.sum_le_sum fun i hi => near i (Finset.mem_sdiff.mp hi).1
    _ = _ := by simp
  calc
    _ ≤ (((T \ S).card : ℝ) * D) / T.card :=
      (le_div_iff₀ pos).mpr (by simpa only [mul_comm (dist (mean v T) (mean v S))] using bound)
    _ = _ := by ring

/-- The standard mesh contraction m/(m+1); it also covers m=0 and S=T. -/
private theorem nested [DecidableEq ι] (v : ι → E) {S T : Finset ι} (hS : S.Nonempty)
    (sub : S ⊆ T) {m : ℕ} (size : T.card ≤ m+1) {D : ℝ} (hD : 0 ≤ D)
    (diam : ∀ i ∈ T, ∀ j ∈ T, dist (v i) (v j) ≤ D) :
    dist (mean v T) (mean v S) ≤ ((m : ℝ) / (m+1)) * D := by
  have tp : (0 : ℝ) < T.card := by exact_mod_cast (hS.mono sub).card_pos
  have sn : 1 ≤ S.card := hS.card_pos
  have sp : (1 : ℝ) ≤ S.card := by exact_mod_cast sn
  have cap : (T.card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast size
  have nonneg : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  have below : (T.card : ℝ) ≤ (S.card : ℝ) * ((m : ℝ) + 1) :=
    cap.trans (le_mul_of_one_le_left nonneg sp)
  have count : ((T \ S).card : ℝ) + S.card = T.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card sub
  have frac : ((T \ S).card : ℝ) / T.card ≤ (m : ℝ) / (m+1) := by
    apply (div_le_div_iff₀ tp (by positivity)).mpr
    rw [show ((T \ S).card : ℝ) = (T.card : ℝ) - S.card by linarith only [count]]
    nlinarith only [below]
  exact (nested_ratio v hS sub diam).trans (mul_le_mul_of_nonneg_right frac hD)

/-- Every pair of points in the convex hull inherits the vertex diameter bound. -/
private theorem hull_diameter (v : ι → E) (S : Finset ι) {D : ℝ}
    (diam : ∀ i ∈ S, ∀ j ∈ S, dist (v i) (v j) ≤ D) {x y : E}
    (hx : x ∈ convexHull ℝ (v '' (S : Set ι))) (hy : y ∈ convexHull ℝ (v '' (S : Set ι))) :
    dist x y ≤ D := by
  have first (i : ι) (hi : i ∈ S) : y ∈ closedBall (v i) D := by
    apply convexHull_min _ (convex_closedBall _ _) hy
    rintro _ ⟨j, hj, rfl⟩
    exact diam j hj i hi
  apply convexHull_min (t := closedBall y D) _ (convex_closedBall _ _) hx
  rintro _ ⟨i, hi, rfl⟩
  simpa only [mem_closedBall, dist_comm (v i) y] using first i hi

end W863SubdivisionMesh

-- W863AffineWords
/- Affine words in the literal barycentric domains of registered singular
simplices. Both source and target reindexing of a word commute with evaluation. -/
namespace W863AffineWords

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

private noncomputable def mix {j n : ℕ} (v : Fin (j+1) → BarySimplex n) (u : BarySimplex j) :
    BarySimplex n := by
  let y := ∑ a, u.val a • (v a).val
  have at_i (i : Fin (n+1)) : y i = ∑ a, u.val a * (v a).val i := by
    simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨y, fun i => ?_, ?_⟩
  · rw [at_i]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (u.property.1 a) ((v a).property.1 i)
  · calc
      _ = ∑ i, ∑ a, u.val a * (v a).val i := Finset.sum_congr rfl fun i _ => at_i i
      _ = ∑ a, ∑ i, u.val a * (v a).val i := Finset.sum_comm
      _ = ∑ a, u.val a := Finset.sum_congr rfl fun a _ => by
        rw [← Finset.mul_sum, (v a).property.2, mul_one]
      _ = 1 := u.property.2

private theorem mix_val_apply {j n : ℕ} (v : Fin (j+1) → BarySimplex n) (u : BarySimplex j)
    (i : Fin (n+1)) : (mix v u).val i = ∑ a, u.val a * (v a).val i := by
  change (∑ a, u.val a • (v a).val) i = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private theorem continuous_mix {j n : ℕ} (v : Fin (j+1) → BarySimplex n) : Continuous (mix v) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  change Continuous (fun u : BarySimplex j => (mix v u).val i)
  simp only [mix_val_apply]
  exact continuous_finsetSum (Finset.univ : Finset (Fin (j+1))) fun a _ =>
    ((continuous_apply a).comp continuous_subtype_val).mul continuous_const

/-- Reindexing the source replaces the vertex list by its precomposition. -/
private theorem mix_pre {j l n : ℕ} (v : Fin (l+1) → BarySimplex n)
    (f : Fin (j+1) → Fin (l+1)) (u : BarySimplex j) :
    mix v (_root_.stdSimplex.map f u) = mix (v ∘ f) u := by
  classical
  apply Subtype.ext
  funext i
  rw [mix_val_apply, mix_val_apply]
  change (∑ b, FunOnFinite.linearMap ℝ ℝ f u.val b * (v b).val i) =
    ∑ a, u.val a * (v (f a)).val i
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_mul]
  calc
    _ = ∑ b, ∑ a ∈ Finset.univ.filter (fun a => f a = b), u.val a * (v (f a)).val i := by
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a ha => ?_
      rw [(Finset.mem_filter.mp ha).2]
    _ = _ := Finset.sum_fiberwise Finset.univ f _

private theorem mix_vertices {j : ℕ} (u : BarySimplex j) :
    mix (fun i => _root_.stdSimplex.vertex (S := ℝ) i) u = u := by
  classical
  apply Subtype.ext
  funext i
  rw [mix_val_apply]
  change (∑ a, u.val a * (Pi.single a 1 : Fin (j+1) → ℝ) i) = u.val i
  simp [Pi.single_apply, mul_ite]

private noncomputable def mean {j n : ℕ} (v : Fin (j+1) → BarySimplex n) : BarySimplex n :=
  mix v _root_.stdSimplex.barycenter

variable {E : Type*} [TopologicalSpace E]

private noncomputable def evaluate {j n : ℕ} (s : Simplex n E) (v : Fin (j+1) → BarySimplex n) :
    Simplex j E :=
  s.comp ⟨mix v, continuous_mix v⟩

private theorem evaluate_face {j n : ℕ} (s : Simplex n E) (v : Fin (j+2) → BarySimplex n)
    (i : Fin (j+2)) :
    simplexFace (evaluate s v) i = evaluate s (v ∘ i.succAbove) :=
  ContinuousMap.ext fun u => congrArg s (mix_pre v i.succAbove u)

private noncomputable def realize {n : ℕ} (s : Simplex n E) (j : ℕ) :
    ((Fin (j+1) → BarySimplex n) →₀ ℚ) →ₗ[ℚ] Chain j E :=
  Finsupp.lmapDomain ℚ ℚ (evaluate s)

private theorem realize_single {j n : ℕ} (s : Simplex n E) (v : Fin (j+1) → BarySimplex n) (a : ℚ) :
    realize s j (Finsupp.single v a) = Finsupp.single (evaluate s v) a :=
  Finsupp.mapDomain_single

end W863AffineWords

-- W863SubdivisionCenters
/- Barycenters of indexed faces of a word in the barycentric domain.
Full-word centers are the literal affine-word averages used in realization. -/

namespace W863SubdivisionCenters

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

private noncomputable def faceCenter {j p : ℕ} (v : Fin (j+1) → BarySimplex p)
    (S : Finset (Fin (j+1))) (hS : S.Nonempty) : BarySimplex p :=
  ⟨W863SubdivisionMesh.mean (fun i => (v i).val) S,
    W863SubdivisionMesh.mean_mem_convex _ S hS
      (convex_stdSimplex ℝ (Fin (p+1))) fun i _ => (v i).property⟩

/-- This spelling is definitionally the center used by the affine evaluation
map, including when a word repeats some vertices. -/
private noncomputable def center {p : ℕ} (j : ℕ) (v : Fin (j+1) → BarySimplex p) : BarySimplex p :=
  W863AffineWords.mean v

private theorem center_eq_full {j p : ℕ} (v : Fin (j+1) → BarySimplex p) :
    center j v = faceCenter v Finset.univ Finset.univ_nonempty := by
  apply Subtype.ext
  funext k
  change (W863AffineWords.mix v _root_.stdSimplex.barycenter).val k =
    (W863SubdivisionMesh.mean (fun i => (v i).val) Finset.univ) k
  rw [W863AffineWords.mix_val_apply]
  simp only [_root_.stdSimplex.barycenter_apply, W863SubdivisionMesh.mean, Finset.card_univ,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]

private theorem faceCenter_singleton {j p : ℕ} (v : Fin (j+1) → BarySimplex p) (i : Fin (j+1)) :
    faceCenter v {i} (Finset.singleton_nonempty i) = v i := by
  apply Subtype.ext
  change W863SubdivisionMesh.mean (fun a => (v a).val) {i} = (v i).val
  simp [W863SubdivisionMesh.mean]

private theorem faceCenter_image {a b p : ℕ} (v : Fin (b+1) → BarySimplex p)
    (f : Fin (a+1) ↪ Fin (b+1)) (S : Finset (Fin (a+1))) (hS : S.Nonempty) :
    faceCenter (fun i => v (f i)) S hS = faceCenter v (S.image f) (hS.image f) := by
  apply Subtype.ext
  change W863SubdivisionMesh.mean (fun i => (v (f i)).val) S =
    W863SubdivisionMesh.mean (fun i => (v i).val) (S.image f)
  simp only [W863SubdivisionMesh.mean, Finset.card_image_of_injective _ f.injective,
    Finset.sum_image (fun _ _ _ _ h => f.injective h)]

private theorem nested_distance {j p : ℕ} (v : Fin (j+1) → BarySimplex p)
    {S T : Finset (Fin (j+1))} (hS : S.Nonempty) (sub : S ⊆ T) {D : ℝ} (hD : 0 ≤ D)
    (diam : ∀ a ∈ T, ∀ b ∈ T, dist (v a) (v b) ≤ D) :
    dist (faceCenter v T (hS.mono sub)) (faceCenter v S hS) ≤ (j : ℝ) / (j+1) * D := by
  exact W863SubdivisionMesh.nested (fun i => (v i).val) hS sub
    (by simpa using Finset.card_le_univ T) hD diam

end W863SubdivisionCenters

-- W863SubdivisionFlags
/- An affine word in the barycentric subdivision consists of centers of a flag
of nonempty faces of the original indexed word. The flag may be constructed
one coning step at a time. -/

namespace W863SubdivisionFlags

open OMA.S_wp_hodge_conjecture W863SubdivisionCenters
open Filter Set
open scoped Topology

/-- Comparability by inclusion suffices; no independent ordering convention for
the prism or alternating boundary is imposed. -/
private def Flag {j p : ℕ} (v w : Fin (j+1) → BarySimplex p) : Prop :=
  ∃ (F : Fin (j+1) → Finset (Fin (j+1))) (hn : ∀ i, (F i).Nonempty),
    (∀ i k, F i ⊆ F k ∨ F k ⊆ F i) ∧ ∀ i, w i = faceCenter v (F i) (hn i)

private theorem zero {p : ℕ} (v : Fin 1 → BarySimplex p) : Flag v v := by
  refine ⟨fun i => {i}, fun i => Finset.singleton_nonempty i, ?_, ?_⟩
  · intro i k
    obtain rfl : i = k := Fin.ext (by
      have hi := i.isLt
      have hk := k.isLt
      omega)
    exact Or.inl (fun _ h => h)
  · intro i
    exact (faceCenter_singleton v i).symm

/-- Deleting position i embeds every face of the child as an indexed face of
the parent. The last vertex added by coning is the center of all positions. -/
private theorem cons {j p : ℕ} (v : Fin (j+2) → BarySimplex p) (i : Fin (j+2))
    (w : Fin (j+1) → BarySimplex p) (flag : Flag (fun k => v (i.succAbove k)) w) :
    Flag v (Fin.cons (center (j+1) v) w) := by
  obtain ⟨F, hn, cmp, eqn⟩ := flag
  let e : Fin (j+1) ↪ Fin (j+2) := ⟨i.succAbove, fun _ _ h => Fin.succAbove_right_inj.mp h⟩
  let G : Fin (j+2) → Finset (Fin (j+2)) := Fin.cons Finset.univ (fun a => (F a).image e)
  have ng (k : Fin (j+2)) : (G k).Nonempty :=
    Fin.cases Finset.univ_nonempty (fun a => (hn a).image e) k
  refine ⟨G, ng, ?_, ?_⟩
  · intro a b
    refine Fin.cases ?_ (fun a' => ?_) a
    · exact Or.inr (Finset.subset_univ _)
    · refine Fin.cases ?_ (fun b' => ?_) b
      · exact Or.inl (Finset.subset_univ _)
      · change (F a').image e ⊆ (F b').image e ∨ (F b').image e ⊆ (F a').image e
        exact (cmp a' b').imp (fun h => Finset.image_mono e h) (fun h => Finset.image_mono e h)
  · intro a
    refine Fin.cases ?_ (fun b => ?_) a
    · exact center_eq_full v
    · exact (eqn b).trans (faceCenter_image v e _ (hn b))

private theorem mesh {j p : ℕ} {v w : Fin (j+1) → BarySimplex p} (flag : Flag v w)
    {D : ℝ} (hD : 0 ≤ D) (diam : ∀ a b, dist (v a) (v b) ≤ D) :
    ∀ a b, dist (w a) (w b) ≤ ((j : ℝ) / (j+1)) * D := by
  obtain ⟨F, hn, comparable, eqn⟩ := flag
  intro a b
  rw [eqn a, eqn b]
  rcases comparable a b with ab | ba
  · rw [dist_comm]
    exact nested_distance v (hn a) ab hD (fun i _ k _ => diam i k)
  · exact nested_distance v (hn b) ba hD (fun i _ k _ => diam i k)

/-- The common quantitative bound goes to zero at every fixed dimension,
including the zero-dimensional case. -/
private theorem eventually_small (j : ℕ) (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ N ≥ K, ((j : ℝ) / (j+1))^N * D < ε := by
  have nonneg : (0 : ℝ) ≤ (j : ℝ) / (j+1) := by positivity
  have below : (j : ℝ) / (j+1) < 1 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have tend : Tendsto (fun N : ℕ => ((j : ℝ) / (j+1))^N * D) atTop (𝓝 ((0 : ℝ)*D)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one nonneg below).mul tendsto_const_nhds
  rw [zero_mul] at tend
  exact Filter.eventually_atTop.mp (tend.eventually (Iio_mem_nhds hε))

end W863SubdivisionFlags

-- W863WordSubdivision
/- Rational chains on ordered lists of vertices, with deletion boundary and prefix cone. -/

namespace W863WordSubdivision

open CategoryTheory Simplicial
open scoped BigOperators

private abbrev Word (j : ℕ) (V : Type*) := Fin (j + 1) → V
private abbrev Words (j : ℕ) (V : Type*) := Word j V →₀ ℚ

private def drop {j : ℕ} {V : Type*} (v : Word (j + 1) V) (i : Fin (j + 2)) : Word j V :=
  v ∘ i.succAbove

private def prepend {j : ℕ} {V : Type*} (a : V) (v : Word j V) : Word (j + 1) V :=
  Fin.cons a v

private theorem drop_zero {j : ℕ} {V : Type*} (a : V) (v : Word j V) :
    drop (prepend a v) 0 = v := by
  funext i
  change Fin.cons (α := fun _ : Fin (j+2) => V) a v ((0 : Fin (j + 2)).succAbove i) = v i
  rw [Fin.succAbove_zero, Fin.cons_succ]

private theorem drop_succ {j : ℕ} {V : Type*} (a : V) (v : Word (j + 1) V) (i : Fin (j + 2)) :
    drop (prepend a v) i.succ = prepend a (drop v i) :=
  Fin.cons_comp_succ_succAbove a v i

private noncomputable def mapVertices {V W : Type*} (f : V → W) (j : ℕ) :
    Words j V →ₗ[ℚ] Words j W :=
  Finsupp.lmapDomain ℚ ℚ (fun v => f ∘ v)

private theorem mapVertices_single {V W : Type*} (f : V → W) {j : ℕ} (v : Word j V) (a : ℚ) :
    mapVertices f j (Finsupp.single v a) = Finsupp.single (f ∘ v) a :=
  Finsupp.mapDomain_single

private noncomputable def cone {V : Type*} (a : V) (j : ℕ) : Words j V →ₗ[ℚ] Words (j + 1) V :=
  Finsupp.lmapDomain ℚ ℚ (prepend a)

private theorem cone_single {V : Type*} (a : V) {j : ℕ} (v : Word j V) (q : ℚ) :
    cone a j (Finsupp.single v q) = Finsupp.single (prepend a v) q :=
  Finsupp.mapDomain_single

private theorem ext_single_one {j : ℕ} {V M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f g : Words j V →ₗ[ℚ] M) (h : ∀ v, f (Finsupp.single v 1) = g (Finsupp.single v 1)) :
    f = g := by
  apply Finsupp.lhom_ext
  intro v a
  have split : Finsupp.single v a = a • Finsupp.single v (1 : ℚ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [split, map_smul, map_smul, h]

/-- Pulling a word back along a simplex-category arrow includes all faces and degeneracies. -/
private noncomputable def wordObject (V : Type*) : SimplicialObject (ModuleCat ℚ) where
  obj q := ModuleCat.of ℚ (Words q.unop.len V)
  map θ := ModuleCat.ofHom (Finsupp.lmapDomain ℚ ℚ (fun v => v ∘ θ.unop.toOrderHom))
  map_id q := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro v a
    exact Finsupp.mapDomain_single
  map_comp θ φ := by
    apply ModuleCat.hom_ext
    apply Finsupp.lhom_ext
    intro v a
    change Finsupp.mapDomain _ (Finsupp.single v a) =
      Finsupp.mapDomain _ (Finsupp.mapDomain _ (Finsupp.single v a))
    simp only [Finsupp.mapDomain_single]
    exact congrArg (fun w : Word _ V => Finsupp.single w a) (funext fun _ => rfl)

private noncomputable def boundary {V : Type*} (j : ℕ) : Words (j + 1) V →ₗ[ℚ] Words j V :=
  (AlgebraicTopology.AlternatingFaceMapComplex.objD (wordObject V) j).hom

private theorem boundary_boundary {V : Type*} (j : ℕ) (c : Words (j + 2) V) :
    boundary j (boundary (j + 1) c) = 0 :=
  ConcreteCategory.congr_hom
    (AlgebraicTopology.AlternatingFaceMapComplex.d_squared (wordObject V) j) c

private theorem delta_single {V : Type*} {j : ℕ} (i : Fin (j + 2)) (v : Word (j + 1) V)
    (a : ℚ) : ((wordObject V).δ i).hom (Finsupp.single v a) = Finsupp.single (drop v i) a :=
  Finsupp.mapDomain_single

private theorem boundary_single {V : Type*} {j : ℕ} (v : Word (j + 1) V) (a : ℚ) :
    boundary j (Finsupp.single v a) =
      ∑ i : Fin (j + 2), (-1 : ℤ) ^ i.val • Finsupp.single (drop v i) a := by
  let ev : ((wordObject V) _⦋j + 1⦌ ⟶ (wordObject V) _⦋j⦌) →+ Words j V :=
    { toFun := fun g => g.hom (Finsupp.single v a)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change ev (AlgebraicTopology.AlternatingFaceMapComplex.objD (wordObject V) j) = _
  rw [AlgebraicTopology.AlternatingFaceMapComplex.objD, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  exact congrArg (fun c : Words j V => (-1 : ℤ) ^ i.val • c) (delta_single i v a)

private noncomputable def augmentation {V : Type*} : Words 0 V →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))

private theorem augmentation_single {V : Type*} (v : Word 0 V) (a : ℚ) :
    augmentation (Finsupp.single v a) = a := by
  rw [augmentation, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

private theorem augmentation_boundary {V : Type*} (c : Words 1 V) :
    augmentation (boundary 0 c) = 0 := by
  have h : augmentation.comp (boundary (V := V) 0) = 0 := by
    apply ext_single_one
    intro v
    change augmentation (boundary 0 (Finsupp.single v 1)) = 0
    rw [boundary_single, Fin.sum_univ_two, map_add, map_zsmul, map_zsmul,
      augmentation_single, augmentation_single]
    norm_num
  exact DFunLike.congr_fun h c

private theorem boundary_cone_zero {V : Type*} (a : V) (c : Words 0 V) :
    boundary 0 (cone a 0 c) = c - Finsupp.single (fun _ => a) (augmentation c) := by
  have h : (boundary 0).comp (cone a 0) =
      LinearMap.id - (Finsupp.lsingle (fun _ : Fin 1 => a)).comp augmentation := by
    apply ext_single_one
    intro v
    have last : drop (prepend a v) (1 : Fin 2) = (fun _ => a) := by
      funext i
      have hi : i = 0 := Fin.ext (by have upper := i.isLt; omega)
      subst i
      rfl
    change boundary 0 (cone a 0 (Finsupp.single v 1)) =
      Finsupp.single v 1 - Finsupp.single (fun _ => a) (augmentation (Finsupp.single v 1))
    rw [cone_single, boundary_single, Fin.sum_univ_two, drop_zero, last, augmentation_single]
    simp [sub_eq_add_neg]
  exact DFunLike.congr_fun h c

private theorem boundary_cone {V : Type*} (a : V) (j : ℕ) (c : Words (j + 1) V) :
    boundary (j + 1) (cone a (j + 1) c) = c - cone a j (boundary j c) := by
  have h : (boundary (j + 1)).comp (cone a (j + 1)) =
      LinearMap.id - (cone a j).comp (boundary j) := by
    apply ext_single_one
    intro v
    change boundary (j + 1) (cone a (j + 1) (Finsupp.single v 1)) =
      Finsupp.single v 1 - cone a j (boundary j (Finsupp.single v 1))
    rw [cone_single, boundary_single, Fin.sum_univ_succ, drop_zero, Fin.val_zero, pow_zero,
      one_smul, boundary_single, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [drop_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, map_zsmul, cone_single]
  exact DFunLike.congr_fun h c

private theorem map_cone {V W : Type*} (f : V → W) (a : V) (j : ℕ) (c : Words j V) :
    mapVertices f (j + 1) (cone a j c) = cone (f a) j (mapVertices f j c) := by
  have h : (mapVertices f (j + 1)).comp (cone a j) =
      (cone (f a) j).comp (mapVertices f j) := by
    apply ext_single_one
    intro v
    change mapVertices f _ (cone a _ (Finsupp.single v 1)) =
      cone (f a) _ (mapVertices f _ (Finsupp.single v 1))
    rw [cone_single, mapVertices_single, mapVertices_single, cone_single]
    apply congrArg (fun t : Word (j+1) W => Finsupp.single t (1:ℚ))
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact DFunLike.congr_fun h c

private theorem map_boundary {V W : Type*} (f : V → W) (j : ℕ) (c : Words (j + 1) V) :
    mapVertices f j (boundary j c) = boundary j (mapVertices f (j + 1) c) := by
  have h : (mapVertices f j).comp (boundary j) = (boundary j).comp (mapVertices f (j+1)) := by
    apply ext_single_one
    intro v
    change mapVertices f _ (boundary j (Finsupp.single v 1)) =
      boundary j (mapVertices f _ (Finsupp.single v 1))
    rw [boundary_single, map_sum, mapVertices_single, boundary_single]
    apply Finset.sum_congr rfl
    intro i _
    have faces : f ∘ drop v i = drop (f ∘ v) i := funext fun _ => rfl
    rw [map_zsmul, mapVertices_single, faces]
  exact DFunLike.congr_fun h c

end W863WordSubdivision

-- W863SubdivisionOperator
/- Subdivide a positive-dimensional word by coning its subdivided oriented boundary
at its center. Centers need no symmetry for the boundary identity. Vertex maps
that carry the chosen centers to centers commute with the resulting operator. -/

namespace W863WordSubdivision

open scoped BigOperators

private noncomputable def subdivide {V : Type*} (center : (j : ℕ) → Word j V → V) :
    (j : ℕ) → Words j V →ₗ[ℚ] Words j V
  | 0 => LinearMap.id
  | j + 1 => Finsupp.linearCombination ℚ (fun v : Word (j + 1) V =>
      cone (center (j + 1) v) j (subdivide center j (boundary j (Finsupp.single v 1))))

private theorem subdivide_zero {V : Type*} (center : (j : ℕ) → Word j V → V) (c : Words 0 V) :
    subdivide center 0 c = c := rfl

private theorem subdivide_single_succ {V : Type*} (center : (j : ℕ) → Word j V → V) {j : ℕ}
    (v : Word (j + 1) V) :
    subdivide center (j + 1) (Finsupp.single v 1) =
      cone (center (j + 1) v) j (subdivide center j (boundary j (Finsupp.single v 1))) := by
  rw [subdivide, Finsupp.linearCombination_single, one_smul]

private theorem boundary_subdivide {V : Type*} (center : (j : ℕ) → Word j V → V) (j : ℕ) (c : Words (j + 1) V) :
    boundary j (subdivide center (j + 1) c) = subdivide center j (boundary j c) := by
  induction j with
  | zero =>
    have h : (boundary 0).comp (subdivide center 1) = (subdivide center 0).comp (boundary 0) := by
      apply ext_single_one
      intro v
      change boundary 0 (subdivide center 1 (Finsupp.single v 1)) =
        subdivide center 0 (boundary 0 (Finsupp.single v 1))
      rw [subdivide_single_succ]
      simp only [subdivide_zero, boundary_cone_zero, augmentation_boundary, Finsupp.single_zero,
        sub_zero]
    exact DFunLike.congr_fun h c
  | succ j ih =>
    have h : (boundary (j+1)).comp (subdivide center (j+2)) =
        (subdivide center (j+1)).comp (boundary (j+1)) := by
      apply ext_single_one
      intro v
      change boundary (j+1) (subdivide center (j+2) (Finsupp.single v 1)) =
        subdivide center (j+1) (boundary (j+1) (Finsupp.single v 1))
      rw [subdivide_single_succ, boundary_cone, ih, boundary_boundary, map_zero, map_zero,
        sub_zero]
    exact DFunLike.congr_fun h c

private theorem map_subdivide {V W : Type*} (f : V → W) (centerV : (j : ℕ) → Word j V → V) (centerW : (j : ℕ) → Word j W → W)
    (hcenter : ∀ j (v : Word j V), f (centerV j v) = centerW j (f ∘ v))
    (j : ℕ) (c : Words j V) :
    mapVertices f j (subdivide centerV j c) = subdivide centerW j (mapVertices f j c) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : (mapVertices f (j+1)).comp (subdivide centerV (j+1)) =
        (subdivide centerW (j+1)).comp (mapVertices f (j+1)) := by
      apply ext_single_one
      intro v
      change mapVertices f (j+1) (subdivide centerV (j+1) (Finsupp.single v 1)) =
        subdivide centerW (j+1) (mapVertices f (j+1) (Finsupp.single v 1))
      rw [subdivide_single_succ, map_cone, ih, map_boundary]
      simp only [mapVertices_single, subdivide_single_succ, hcenter]
    exact DFunLike.congr_fun h c

private theorem cone_support {V : Type*} (a : V) {j : ℕ} (c : Words j V) (t : Word (j+1) V)
    (ht : t ∈ (cone a j c).support) : ∃ w ∈ c.support, t = prepend a w := by
  classical
  let f : Word j V ↪ Word (j+1) V := ⟨prepend a, fun v w eq => by
    simpa only [drop_zero] using congrArg (fun s => drop s 0) eq⟩
  change t ∈ (Finsupp.mapDomain f c).support at ht
  rw [Finsupp.support_mapDomain_embedding] at ht
  obtain ⟨w, hw, heq⟩ := Finset.mem_map.mp ht
  exact ⟨w, hw, heq.symm⟩

/-- Every surviving top word is the full-word center followed by a word from
one of the subdivided facets. Cancellations can only remove possibilities. -/
private theorem mem_subdivide_single_succ {V : Type*} (center : (j : ℕ) → Word j V → V) {j : ℕ}
    (v : Word (j+1) V) (t : Word (j+1) V)
    (ht : t ∈ (subdivide center (j+1) (Finsupp.single v 1)).support) :
    ∃ i : Fin (j+2), ∃ w ∈ (subdivide center j (Finsupp.single (drop v i) 1)).support,
      t = prepend (center (j+1) v) w := by
  classical
  rw [subdivide_single_succ] at ht
  obtain ⟨w, hw, rfl⟩ := cone_support _ _ _ ht
  rw [boundary_single, map_sum] at hw
  obtain ⟨i, _, hi⟩ := Finsupp.mem_support_finsetSum w hw
  refine ⟨i, w, ?_, rfl⟩
  rw [map_zsmul, Finsupp.mem_support_iff] at hi
  apply Finsupp.mem_support_iff.mpr
  intro hz
  exact hi (by rw [Finsupp.smul_apply, hz, smul_zero])

end W863WordSubdivision

-- W863WordMesh
/- Certified mesh of the surviving words of the signed, iterated subdivision
operator. Support is read after rational coefficients of identical words have
been combined. -/

namespace W863WordMesh

open OMA.S_wp_hodge_conjecture W863SubdivisionCenters W863SubdivisionFlags
open W863WordSubdivision
open scoped Function BigOperators

private theorem surviving_flag {p j : ℕ} (v w : Word j (BarySimplex p))
    (hw : w ∈ (subdivide center j (Finsupp.single v 1)).support) : Flag v w := by
  classical
  induction j with
  | zero =>
    have e : w = v := by simpa [subdivide_zero] using hw
    subst w
    exact W863SubdivisionFlags.zero v
  | succ k ih =>
    obtain ⟨i, u, hu, rfl⟩ := mem_subdivide_single_succ center v w hw
    exact W863SubdivisionFlags.cons v i u (ih (drop v i) u hu)

private def Diameter {p j : ℕ} (D : ℝ) (w : Word j (BarySimplex p)) : Prop :=
  ∀ a b, dist (w a) (w b) ≤ D

private noncomputable def bounded (j p : ℕ) (D : ℝ) : Submodule ℚ (Words j (BarySimplex p)) :=
  Finsupp.supported ℚ ℚ {w | Diameter D w}

private theorem mem_bounded {j p : ℕ} (D : ℝ) (c : Words j (BarySimplex p)) :
    c ∈ bounded j p D ↔ ∀ w ∈ c.support, Diameter D w := by
  change ((↑c.support : Set (Word j (BarySimplex p))) ⊆ {w | Diameter D w}) ↔ _
  exact ⟨fun h _ hw => h hw, fun h w hw => h w hw⟩

private theorem one_step {j p : ℕ} (D : ℝ) (hD : 0 ≤ D) :
    bounded j p D ≤ (bounded j p (((j : ℝ) / (j+1)) * D)).comap (subdivide center j) := by
  classical
  rw [bounded, Finsupp.supported_eq_span_single ℚ _, Submodule.span_le]
  rintro _ ⟨v, hv, rfl⟩
  change subdivide center j (Finsupp.single v 1) ∈ bounded j p _
  apply (mem_bounded _ _).mpr
  intro w hw
  exact W863SubdivisionFlags.mesh (surviving_flag v w hw) hD hv

private theorem iterated {j p : ℕ} (D : ℝ) (hD : 0 ≤ D) (c : Words j (BarySimplex p))
    (hc : c ∈ bounded j p D) (N : ℕ) :
    ((subdivide center j)^[N]) c ∈ bounded j p (((j : ℝ) / (j+1))^N * D) := by
  induction N with
  | zero => simpa using hc
  | succ N ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact one_step _ (mul_nonneg (pow_nonneg (by positivity) _) hD) ih

private theorem mix_mem_hull {p j : ℕ} (w : Word j (BarySimplex p)) (u : BarySimplex j) :
    (W863AffineWords.mix w u).val ∈
      convexHull ℝ ((fun i => (w i).val) '' ((Finset.univ : Finset (Fin (j+1))) : Set _)) := by
  change (∑ i, u.val i • (w i).val) ∈ _
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => u.property.1 i) u.property.2
    (fun i _ => subset_convexHull ℝ _ ⟨i, Finset.mem_univ _, rfl⟩)

private theorem mix_diameter {p j : ℕ} (w : Word j (BarySimplex p)) {D : ℝ} (hw : Diameter D w)
    (u v : BarySimplex j) : dist (W863AffineWords.mix w u) (W863AffineWords.mix w v) ≤ D :=
  W863SubdivisionMesh.hull_diameter (fun i => (w i).val) Finset.univ
    (fun a _ b _ => hw a b) (mix_mem_hull w u) (mix_mem_hull w v)

/-- The degree j is fixed and there is a single depth after which all outputs,
including the entire affine image of each surviving word, are small. -/
private theorem eventually_small {j p : ℕ} (c : Words j (BarySimplex p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ w ∈ (((subdivide center j)^[N]) c).support,
      ∀ u v : BarySimplex j, dist (W863AffineWords.mix w u) (W863AffineWords.mix w v) < ε := by
  let D := Metric.diam (Set.univ : Set (BarySimplex p))
  have hD : 0 ≤ D := Metric.diam_nonneg
  have hc : c ∈ bounded j p D := (mem_bounded D c).mpr fun w _ a b =>
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ (w a)) (Set.mem_univ (w b))
  obtain ⟨K, hK⟩ := W863SubdivisionFlags.eventually_small j D hε
  refine ⟨K, fun N hN w hw u v => ?_⟩
  exact (mix_diameter w ((mem_bounded _ _).mp (iterated D hD c hc N) w hw) u v).trans_lt (hK N hN)

end W863WordMesh

-- W863WordRealization
/- Evaluation on a singular simplex transports both the alternating
boundary and any operation natural under affine evaluation of vertex lists. -/
namespace W863WordRealization

open OMA.S_wp_hodge_conjecture W863AffineWords
open W863WordSubdivision hiding boundary
open scoped BigOperators

private theorem mix_assoc {a b p : ℕ} (v : Word b (BarySimplex p)) (w : Word a (BarySimplex b))
    (u : BarySimplex a) : mix v (mix w u) = mix (mix v ∘ w) u := by
  apply Subtype.ext
  funext i
  simp only [mix_val_apply, Function.comp_apply, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ q, ∑ r, u.val r * (w r).val q * (v q).val i := rfl
    _ = ∑ r, ∑ q, u.val r * (w r).val q * (v q).val i := Finset.sum_comm
    _ = _ := by simp only [mul_assoc]

private theorem mix_vertex {j n : ℕ} (v : Word j (BarySimplex n)) (a : Fin (j+1)) :
    mix v (_root_.stdSimplex.vertex (S := ℝ) a) = v a := by
  classical
  apply Subtype.ext
  funext i
  rw [mix_val_apply]
  change (∑ b, (Pi.single a 1 : Fin (j+1) → ℝ) b * (v b).val i) = (v a).val i
  simp [Pi.single_apply, ite_mul]

private noncomputable def original (j : ℕ) : Words j (BarySimplex j) :=
  Finsupp.single (fun i => _root_.stdSimplex.vertex (S := ℝ) i) 1

private theorem map_original {j n : ℕ} (v : Word j (BarySimplex n)) :
    mapVertices (mix v) j (original j) = Finsupp.single v 1 := by
  unfold original
  rw [mapVertices_single]
  exact congrArg (fun w : Word j (BarySimplex n) => Finsupp.single w (1 : ℚ))
    (funext (mix_vertex v))

variable {E : Type*} [TopologicalSpace E]

private theorem realize_original {j : ℕ} (s : Simplex j E) :
    realize s j (original j) = Finsupp.single s 1 := by
  unfold original
  rw [realize_single]
  exact congrArg (fun t : Simplex j E => Finsupp.single t (1 : ℚ))
    (ContinuousMap.ext fun u => congrArg s (mix_vertices u))

private theorem realize_under {j n p : ℕ} (s : Simplex p E) (v : Word n (BarySimplex p))
    (c : Words j (BarySimplex n)) :
    realize (evaluate s v) j c = realize s j (mapVertices (mix v) j c) := by
  have h : realize (evaluate s v) j = (realize s j).comp (mapVertices (mix v) j) := by
    apply ext_single_one
    intro w
    rw [LinearMap.comp_apply, mapVertices_single, realize_single, realize_single]
    exact congrArg (fun t : Simplex j E => Finsupp.single t (1 : ℚ))
      (ContinuousMap.ext fun u => congrArg s (mix_assoc v w u))
  exact DFunLike.congr_fun h c

private theorem boundary_unit {j : ℕ} (s : Simplex (j+1) E) :
    boundary j (Finsupp.single s 1) =
      ∑ i : Fin (j+2), (-1 : ℤ)^i.val • Finsupp.single (simplexFace s i) (1 : ℚ) := by
  unfold boundary
  rw [Finsupp.linearCombination_single, one_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finsupp.smul_single, zsmul_eq_mul]
  simp

private theorem realize_boundary {n : ℕ} (s : Simplex n E) (j : ℕ) (c : Words (j+1) (BarySimplex n)) :
    boundary j (realize s (j+1) c) = realize s j (W863WordSubdivision.boundary j c) := by
  have h : (boundary j).comp (realize s (j+1)) =
      (realize s j).comp (W863WordSubdivision.boundary j) := by
    apply ext_single_one
    intro v
    change boundary j (realize s (j+1) (Finsupp.single v 1)) =
      realize s j (W863WordSubdivision.boundary j (Finsupp.single v 1))
    rw [realize_single, boundary_unit, boundary_single, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul, realize_single, evaluate_face, W863WordSubdivision.drop]
  exact DFunLike.congr_fun h c

/-- Use the same chain in the model simplex on every singular generator. -/
private noncomputable def lift (j l : ℕ) (T : Words l (BarySimplex j)) : Chain j E →ₗ[ℚ] Chain l E :=
  Finsupp.linearCombination ℚ fun s => realize s l T

private theorem lift_single (j l : ℕ) (T : Words l (BarySimplex j)) (s : Simplex j E) (q : ℚ) :
    lift j l T (Finsupp.single s q) = q • realize s l T := by
  unfold lift
  rw [Finsupp.linearCombination_single]

private theorem lift_realize {j l n : ℕ} (F : (p : ℕ) → Words j (BarySimplex p) →ₗ[ℚ] Words l (BarySimplex p))
    (natural : ∀ (p : ℕ) (v : Word j (BarySimplex p)) (w : Words j (BarySimplex j)),
      mapVertices (mix v) l (F j w) = F p (mapVertices (mix v) j w))
    (s : Simplex n E) (c : Words j (BarySimplex n)) :
    lift j l (F j (original j)) (realize s j c) = realize s l (F n c) := by
  have h : (lift j l (F j (original j))).comp (realize s j) = (realize s l).comp (F n) := by
    apply ext_single_one
    intro v
    simp only [LinearMap.comp_apply, realize_single, lift_single, one_smul]
    rw [realize_under, natural, map_original]
  exact DFunLike.congr_fun h c

/-- Every nonzero output simplex maps into the image of a single nonzero input
simplex. This remains true even when multiple words have the same realization. -/
private theorem lift_ranges (j l : ℕ) (T : Words l (BarySimplex j)) (c : Chain j E)
    (t : Simplex l E) (ht : lift j l T c t ≠ 0) :
    ∃ s ∈ c.support, Set.range t ⊆ Set.range s := by
  classical
  let S := {t : Simplex l E | ∃ s ∈ c.support, Set.range t ⊆ Set.range s}
  let V := Finsupp.supported ℚ ℚ S
  have good (s : Simplex j E) (hs : s ∈ c.support) : realize s l T ∈ V := by
    change ↑(realize s l T).support ⊆ S
    intro z hz
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp
      (Finsupp.mapDomain_support (f := evaluate s) (s := T) hz)
    exact ⟨s, hs, by rintro _ ⟨u, rfl⟩; exact ⟨mix v u, rfl⟩⟩
  have total : lift j l T c ∈ V := by
    change (∑ s ∈ c.support, c s • realize s l T) ∈ V
    exact V.sum_mem fun s hs => V.smul_mem _ (good s hs)
  have hsub : ↑(lift j l T c).support ⊆ S := total
  exact hsub (Finsupp.mem_support_iff.mpr ht)

end W863WordRealization

-- W863WordHomotopy
/- A natural chain homotopy from subdivision to the identity on vertex
words. Cone each generator's discrepancy to its first vertex after removing
the correction already constructed on the boundary. -/

namespace W863WordHomotopy

open W863WordSubdivision

variable {V W : Type*}

private noncomputable def homotopy (center : (j : ℕ) → Word j V → V) :
    (j : ℕ) → Words j V →ₗ[ℚ] Words (j+1) V
  | 0 => 0
  | j+1 => Finsupp.linearCombination ℚ fun v =>
      cone (v 0) (j+1)
        (Finsupp.single v 1 - subdivide center (j+1) (Finsupp.single v 1) -
          homotopy center j (boundary j (Finsupp.single v 1)))

private noncomputable def residual (center : (j : ℕ) → Word j V → V) (j : ℕ) :
    Words (j+1) V →ₗ[ℚ] Words (j+1) V :=
  (LinearMap.id - subdivide center (j+1)) - (homotopy center j).comp (boundary j)

private theorem residual_apply (center : (j : ℕ) → Word j V → V) (j : ℕ) (c : Words (j+1) V) :
    residual center j c = c - subdivide center (j+1) c - homotopy center j (boundary j c) := rfl

private theorem homotopy_unit (center : (j : ℕ) → Word j V → V) (j : ℕ) (v : Word (j+1) V) :
    homotopy center (j+1) (Finsupp.single v 1) =
      cone (v 0) (j+1) (residual center j (Finsupp.single v 1)) := by
  rw [residual_apply]
  change Finsupp.linearCombination ℚ _ (Finsupp.single v 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

private theorem step (center : (j : ℕ) → Word j V → V) (j : ℕ)
    (closed : ∀ c, boundary j (residual center j c) = 0) :
    (boundary (j+1)).comp (homotopy center (j+1)) = residual center j := by
  apply ext_single_one
  intro v
  rw [LinearMap.comp_apply, homotopy_unit, boundary_cone, closed, map_zero, sub_zero]

private theorem identityMaps (center : (j : ℕ) → Word j V → V) (j : ℕ) :
    (boundary (j+1)).comp (homotopy center (j+1)) = residual center j := by
  induction j with
  | zero =>
    apply step
    intro c
    rw [residual_apply, map_sub, map_sub, boundary_subdivide]
    simp only [homotopy, subdivide_zero, LinearMap.zero_apply, map_zero, sub_self]
  | succ j ih =>
    apply step
    intro c
    have prev := DFunLike.congr_fun ih (boundary (j+1) c)
    change boundary (j+1) (homotopy center (j+1) (boundary (j+1) c)) = _ at prev
    rw [residual_apply, map_sub, map_sub, boundary_subdivide, prev, residual_apply,
      boundary_boundary, map_zero, sub_zero, sub_self]

private theorem boundary_homotopy_zero (center : (j : ℕ) → Word j V → V) (c : Words 0 V) :
    boundary 0 (homotopy center 0 c) = c - subdivide center 0 c := by
  simp only [homotopy, subdivide_zero, LinearMap.zero_apply, map_zero, sub_self]

private theorem boundary_homotopy_succ (center : (j : ℕ) → Word j V → V) (j : ℕ) (c : Words (j+1) V) :
    boundary (j+1) (homotopy center (j+1) c) =
      c - subdivide center (j+1) c - homotopy center j (boundary j c) :=
  DFunLike.congr_fun (identityMaps center j) c

private theorem map_homotopy (f : V → W) (vCenter : (j : ℕ) → Word j V → V)
    (wCenter : (j : ℕ) → Word j W → W)
    (centers : ∀ j v, f (vCenter j v) = wCenter j (f ∘ v)) (j : ℕ) (c : Words j V) :
    mapVertices f (j+1) (homotopy vCenter j c) = homotopy wCenter j (mapVertices f j c) := by
  have natural (j : ℕ) : (mapVertices f (j+1)).comp (homotopy vCenter j) =
      (homotopy wCenter j).comp (mapVertices f j) := by
    induction j with
    | zero =>
      apply LinearMap.ext
      intro a
      simp only [LinearMap.comp_apply, homotopy, LinearMap.zero_apply, map_zero]
    | succ j ih =>
      apply ext_single_one
      intro v
      simp only [LinearMap.comp_apply, mapVertices_single, homotopy_unit, map_cone,
        residual_apply, map_sub, map_subdivide f vCenter wCenter centers]
      have prev := DFunLike.congr_fun ih (boundary j (Finsupp.single v 1))
      change mapVertices f (j+1) (homotopy vCenter j _) = homotopy wCenter j _ at prev
      rw [prev, map_boundary, mapVertices_single]
      simp only [Function.comp_apply]
  exact DFunLike.congr_fun (natural j) c

end W863WordHomotopy

-- W863RegisteredSubdivision
/- Signed barycentric subdivision and its support-preserving chain
homotopy on the literal rational singular chains of the registered problem. -/
namespace W863RegisteredSubdivision

open OMA.S_wp_hodge_conjecture W863AffineWords W863WordRealization W863SubdivisionCenters
open W863WordSubdivision hiding boundary
open scoped BigOperators

variable {E : Type*} [TopologicalSpace E]

private noncomputable def subdivision (j : ℕ) : Chain j E →ₗ[ℚ] Chain j E :=
  lift j j (subdivide center j (original j))

private noncomputable def correction (j : ℕ) : Chain j E →ₗ[ℚ] Chain (j+1) E :=
  lift j (j+1) (W863WordHomotopy.homotopy center j (original j))

private theorem affine_center {a b p : ℕ} (v : Word b (BarySimplex p))
    (w : Word a (BarySimplex b)) : mix v (center a w) = center a (mix v ∘ w) :=
  mix_assoc v w _root_.stdSimplex.barycenter

private theorem subdivision_realize {n : ℕ} (s : Simplex n E) (j : ℕ) (c : Words j (BarySimplex n)) :
    subdivision j (realize s j c) = realize s j (subdivide center j c) :=
  lift_realize (fun p => subdivide (center (p := p)) j)
    (fun _ v w => map_subdivide (mix v) _ _ (fun _ u => affine_center v u) j w) s c

private theorem correction_realize {n : ℕ} (s : Simplex n E) (j : ℕ) (c : Words j (BarySimplex n)) :
    correction j (realize s j c) = realize s (j+1) (W863WordHomotopy.homotopy center j c) :=
  lift_realize (fun p => W863WordHomotopy.homotopy (center (p := p)) j)
    (fun _ v w => W863WordHomotopy.map_homotopy (mix v) _ _ (fun _ u => affine_center v u) j w) s c

private theorem ext_chain {j : ℕ} {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f g : Chain j E →ₗ[ℚ] M) (he : ∀ s, f (Finsupp.single s 1) = g (Finsupp.single s 1)) :
    f = g := by
  apply Finsupp.lhom_ext
  intro s q
  have split : Finsupp.single s q = q • Finsupp.single s (1 : ℚ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [split, map_smul, map_smul, he]

private theorem boundary_subdivision (j : ℕ) (c : Chain (j+1) E) :
    boundary j (subdivision (j+1) c) = subdivision j (boundary j c) := by
  have h : (boundary j).comp (subdivision (E := E) (j+1)) = (subdivision j).comp (boundary j) := by
    apply ext_chain
    intro s
    change boundary j (subdivision (j+1) (Finsupp.single s 1)) =
      subdivision j (boundary j (Finsupp.single s 1))
    rw [← realize_original s]
    simp only [subdivision_realize, realize_boundary, boundary_subdivide]
  exact DFunLike.congr_fun h c

private theorem boundary_correction_zero (c : Chain 0 E) :
    boundary 0 (correction 0 c) = c - subdivision 0 c := by
  have h : (boundary 0).comp (correction (E := E) 0) = LinearMap.id - subdivision 0 := by
    apply ext_chain
    intro s
    change boundary 0 (correction 0 (Finsupp.single s 1)) =
      Finsupp.single s 1 - subdivision 0 (Finsupp.single s 1)
    rw [← realize_original s]
    simp only [correction_realize, subdivision_realize, realize_boundary,
      W863WordHomotopy.boundary_homotopy_zero, map_sub]
  exact DFunLike.congr_fun h c

private theorem boundary_correction_succ (j : ℕ) (c : Chain (j+1) E) :
    boundary (j+1) (correction (j+1) c) =
      c - subdivision (j+1) c - correction j (boundary j c) := by
  have h : (boundary (j+1)).comp (correction (E := E) (j+1)) =
      (LinearMap.id - subdivision (j+1)) - (correction j).comp (boundary j) := by
    apply ext_chain
    intro s
    change boundary (j+1) (correction (j+1) (Finsupp.single s 1)) =
      Finsupp.single s 1 - subdivision (j+1) (Finsupp.single s 1) -
        correction j (boundary j (Finsupp.single s 1))
    rw [← realize_original s]
    simp only [correction_realize, subdivision_realize, realize_boundary,
      W863WordHomotopy.boundary_homotopy_succ, map_sub]
  exact DFunLike.congr_fun h c

private theorem boundary_correction_cycle {j : ℕ} (c : Chain j E) (hc : IsCycle c) :
    boundary j (correction j c) = c - subdivision j c := by
  cases j with
  | zero => exact boundary_correction_zero c
  | succ j =>
    change boundary j c = 0 at hc
    rw [boundary_correction_succ, hc, map_zero, sub_zero]

private theorem subdivision_ranges {j : ℕ} (c : Chain j E) (t : Simplex j E) (ht : subdivision j c t ≠ 0) :
    ∃ s ∈ c.support, Set.range t ⊆ Set.range s :=
  lift_ranges j j _ c t ht

private theorem correction_ranges {j : ℕ} (c : Chain j E) (t : Simplex (j+1) E) (ht : correction j c t ≠ 0) :
    ∃ s ∈ c.support, Set.range t ⊆ Set.range s :=
  lift_ranges j (j+1) _ c t ht

private theorem iterate_realize {n : ℕ} (s : Simplex n E) (j N : ℕ) (c : Words j (BarySimplex n)) :
    ((subdivision j)^[N]) (realize s j c) = realize s j (((subdivide center j)^[N]) c) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, subdivision_realize, Function.iterate_succ_apply']

private theorem iterate_single {j : ℕ} (s : Simplex j E) (N : ℕ) :
    ((subdivision j)^[N]) (Finsupp.single s 1) =
      realize s j (((subdivide center j)^[N]) (original j)) := by
  rw [← realize_original s, iterate_realize]

private theorem iterate_decomp {j : ℕ} (N : ℕ) (c : Chain j E) :
    ((subdivision j)^[N]) c =
      ∑ s ∈ c.support, c s • ((subdivision j)^[N]) (Finsupp.single s 1) := by
  classical
  induction N with
  | zero =>
    change c = ∑ s ∈ c.support, c s • Finsupp.single s 1
    simpa only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum] using (Finsupp.sum_single c).symm
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_smul, Function.iterate_succ_apply']

/-- The same iterate works on a finite chain and on each of its generators.
Any output with nonzero coefficient survives on at least one original generator. -/
private theorem iterate_preimage {j : ℕ} (c : Chain j E) (N : ℕ) (t : Simplex j E)
    (ht : ((subdivision j)^[N]) c t ≠ 0) :
    ∃ s ∈ c.support, t ∈ (((subdivision j)^[N]) (Finsupp.single s 1)).support := by
  classical
  let A := {u : Simplex j E | ∃ s ∈ c.support,
    u ∈ (((subdivision j)^[N]) (Finsupp.single s 1)).support}
  let V := Finsupp.supported ℚ ℚ A
  have total : ((subdivision j)^[N]) c ∈ V := by
    rw [iterate_decomp N c]
    exact V.sum_mem fun s hs => V.smul_mem _ (show ((subdivision j)^[N]) (Finsupp.single s 1) ∈ V from
      fun _ hu => ⟨s, hs, hu⟩)
  have contained : ↑(((subdivision j)^[N]) c).support ⊆ A := total
  exact contained (Finsupp.mem_support_iff.mpr ht)

end W863RegisteredSubdivision

-- W863SmallChains
/- Lebesgue subdivision in the literal registered rational singular chains.
For an open family it is enough that its union covers the input chain's
actual simplices. A single depth works for every term and every later depth. -/

namespace W863SmallChains

open OMA.S_wp_hodge_conjecture W863AffineWords W863WordRealization
open W863SubdivisionCenters W863RegisteredSubdivision
open scoped Function
open Set

variable {E I : Type*} [TopologicalSpace E]

private noncomputable def small (j : ℕ) (U : I → Set E) : Submodule ℚ (Chain j E) :=
  Finsupp.supported ℚ ℚ {s : Simplex j E | ∃ i, ∀ x, s x ∈ U i}

private theorem mem_small {j : ℕ} (U : I → Set E) (c : Chain j E) :
    c ∈ small j U ↔ ∀ s ∈ c.support, ∃ i, ∀ x, s x ∈ U i := by
  change ((↑c.support : Set _) ⊆ {s : Simplex j E | ∃ i, ∀ x, s x ∈ U i}) ↔ _
  exact ⟨fun h _ hs => h hs, fun h s hs => h s hs⟩

private theorem eventually_single {j : ℕ} (s : Simplex j E) (U : I → Set E)
    (opened : ∀ i, IsOpen (U i)) (cover : ∀ x, ∃ i, s x ∈ U i) :
    ∃ K : ℕ, ∀ N ≥ K, ((subdivision j)^[N]) (Finsupp.single s (1:ℚ)) ∈ small j U := by
  classical
  have covered : (Set.univ : Set (BarySimplex j)) ⊆ ⋃ i, s ⁻¹' U i := by
    intro x _
    obtain ⟨i, hi⟩ := cover x
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨δ, hδ, ball⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun i => (opened i).preimage s.continuous) covered
  obtain ⟨K, mesh⟩ := W863WordMesh.eventually_small (original j) hδ
  refine ⟨K, fun N hN => ?_⟩
  rw [iterate_single]
  apply (mem_small U _).mpr
  intro t ht
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
    (f := evaluate s) (s := ((W863WordSubdivision.subdivide center j)^[N]) (original j)) ht)
  let z : BarySimplex j := _root_.stdSimplex.barycenter
  obtain ⟨i, hi⟩ := ball (mix w z) (Set.mem_univ _)
  exact ⟨i, fun x => hi (mesh N hN w hw x z)⟩

/-- Finite support permits one depth, even with duplicate or cancelling
simplices. No global Lebesgue number on the target space is necessary. -/
private theorem eventually_subordinate {j : ℕ} (c : Chain j E) (U : I → Set E)
    (opened : ∀ i, IsOpen (U i)) (cover : ∀ s ∈ c.support, ∀ x, ∃ i, s x ∈ U i) :
    ∃ K : ℕ, ∀ N ≥ K, ((subdivision j)^[N]) c ∈ small j U := by
  classical
  have good (s : ↥c.support) := eventually_single s.val U opened (cover s.val s.property)
  let threshold (s : ↥c.support) := Classical.choose (good s)
  refine ⟨Finset.univ.sup threshold, fun N hN => ?_⟩
  apply (mem_small U _).mpr
  intro w hw
  obtain ⟨s, hs, sw⟩ := iterate_preimage c N w (Finsupp.mem_support_iff.mp hw)
  let t : ↥c.support := ⟨s, hs⟩
  have low : threshold t ≤ Finset.univ.sup threshold := Finset.le_sup (Finset.mem_univ t)
  exact (mem_small U _).mp (Classical.choose_spec (good t) N (low.trans hN)) w sw

/-- The diameter bound is strict and is uniform over all simplices that
survive at every depth beyond the selected input-chain threshold. -/
private theorem eventually_diameter {A : Type*} [PseudoMetricSpace A] {j : ℕ} (c : Chain j A)
    {r : ℝ} (hr : 0 < r) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ s ∈ (((subdivision j)^[N]) c).support,
      ∀ x y, dist (s x) (s y) < r := by
  let U : A → Set A := fun a => Metric.ball a (r/2)
  have cov (s : Simplex j A) (_ : s ∈ c.support) (x : BarySimplex j) : ∃ a, s x ∈ U a :=
    ⟨s x, Metric.mem_ball_self (half_pos hr)⟩
  obtain ⟨K, hK⟩ := eventually_subordinate c U (fun _ => Metric.isOpen_ball) cov
  refine ⟨K, fun N hN s hs x y => ?_⟩
  obtain ⟨a, ha⟩ := (mem_small U _).mp (hK N hN) s hs
  have hx : dist (s x) a < r/2 := ha x
  have hy : dist (s y) a < r/2 := ha y
  calc
    _ ≤ dist (s x) a + dist a (s y) := dist_triangle _ _ _
    _ < r/2 + r/2 := add_lt_add hx (by rwa [dist_comm])
    _ = r := add_halves r

end W863SmallChains

-- W863SubdivisionInvariance
/- Every finite subdivision iterate of a supported cycle is homologous to
that cycle through a chain in the same subset. -/
namespace W863RegisteredSubdivision

open OMA.S_wp_hodge_conjecture W863SupportClasses

variable {E : Type*} [TopologicalSpace E]

private theorem inside_of_ranges {j l : ℕ} {X : Set E} {c : Chain j E} {a : Chain l E}
    (inside : ChainIn X c)
    (ranges : ∀ t, a t ≠ 0 → ∃ s ∈ c.support, Set.range t ⊆ Set.range s) : ChainIn X a := by
  intro t ht u
  obtain ⟨s, hs, sub⟩ := ranges t ht
  obtain ⟨v, he⟩ := sub (Set.mem_range_self u)
  rw [← he]
  exact inside s (Finsupp.mem_support_iff.mp hs) v

private theorem iterate_inside {j : ℕ} {X : Set E} (N : ℕ) (c : Chain j E) (hx : ChainIn X c) :
    ChainIn X (((subdivision j)^[N]) c) := by
  induction N with
  | zero => exact hx
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    exact inside_of_ranges ih (subdivision_ranges _)

private theorem correction_inside {j : ℕ} {X : Set E} (c : Chain j E) (hx : ChainIn X c) :
    ChainIn X (correction j c) := inside_of_ranges hx (correction_ranges c)

private theorem subdivision_cycle {j : ℕ} (c : Chain j E) (hc : IsCycle c) :
    IsCycle (subdivision j c) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j c = 0 at hc
    change boundary j (subdivision (j+1) c) = 0
    rw [boundary_subdivision, hc, map_zero]

private theorem iterate_cycle {j : ℕ} (N : ℕ) (c : Chain j E) (hc : IsCycle c) :
    IsCycle (((subdivision j)^[N]) c) := by
  induction N with
  | zero => exact hc
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    exact subdivision_cycle _ ih

/-- Telescoping the individual supported corrections gives the original
cycle minus its iterate, with the registered boundary sign. -/
private theorem iterate_filling {j : ℕ} {X : Set E} (N : ℕ) (c : Chain j E)
    (hx : ChainIn X c) (hc : IsCycle c) :
    ∃ b : Chain (j+1) E, ChainIn X b ∧ boundary j b = c - ((subdivision j)^[N]) c := by
  induction N with
  | zero =>
    exact ⟨0, (mem_supportedChains X _).mp (Submodule.zero_mem _), by simp⟩
  | succ N ih =>
    obtain ⟨b, hb, hbc⟩ := ih
    let d := ((subdivision j)^[N]) c
    have hdx : ChainIn X d := iterate_inside N c hx
    have hdc : IsCycle d := iterate_cycle N c hc
    refine ⟨b + correction j d, (mem_supportedChains X _).mp
      ((supportedChains (j+1) X).add_mem ((mem_supportedChains X _).mpr hb)
        ((mem_supportedChains X _).mpr (correction_inside d hdx))), ?_⟩
    rw [map_add, hbc, boundary_correction_cycle d hdc, Function.iterate_succ_apply']
    change c - d + (d - subdivision j d) = c - subdivision j d
    abel

private theorem iterate_representative {j : ℕ} {X : Set E} (N : ℕ) (c : Chain j E)
    (hx : ChainIn X c) (hc : IsCycle c) :
    ChainIn X (((subdivision j)^[N]) c) ∧ IsCycle (((subdivision j)^[N]) c) ∧
      ∃ b : Chain (j+1) E, ChainIn X b ∧ boundary j b = c - ((subdivision j)^[N]) c :=
  ⟨iterate_inside N c hx, iterate_cycle N c hc, iterate_filling N c hx hc⟩

end W863RegisteredSubdivision

open OMA.S_wp_hodge_conjecture Set
open W863SupportClasses W863RegisteredSubdivision W863SmallChains
open W863PrismCoordinates W863SmallRepresentatives W863VertexRounding

private theorem net {A : Type} [MetricSpace A] {Y : Set A} (hc : IsCompact Y)
    (hn : Y.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (S : Set A), S.Finite ∧ ∃ Q : A → S, ∀ x ∈ Y, dist (Q x).val x < δ / 2 := by
  classical
  obtain ⟨S,_,fin,cov⟩ := hc.finite_cover_balls (half_pos hδ)
  have near (x : A) (hx : x ∈ Y) : ∃ y : S, dist y.val x < δ / 2 := by
    obtain ⟨y,hy,h⟩ := mem_iUnion₂.mp (cov hx)
    exact ⟨⟨y,hy⟩,by rw [dist_comm]; exact h⟩
  obtain ⟨x,hx⟩ := hn
  refine ⟨S,fin,fun t => if h : t ∈ Y then (near t h).choose else (near x hx).choose,?_⟩
  intro t ht
  simp only [dif_pos ht]
  exact (near t ht).choose_spec

variable {n d j : ℕ} {X : Set (HSpace n)}

/-- The finite family is chosen once, before the cycle. Only the number of
subdivisions and the filling are allowed to depend on the particular input. -/
private theorem fixed_templates (hX : SmoothProj n d X) (j : ℕ) :
    ∃ T : Finset (Simplex j (HSpace n)), ∀ a : Chain j (HSpace n), ChainIn X a →
    IsCycle a → ∃ q : Chain j (HSpace n), q.support ⊆ T ∧ ChainIn X q ∧ IsCycle q ∧
      ∃ b : Chain (j+1) (HSpace n), ChainIn X b ∧ boundary j b = a - q := by
  classical
  obtain ⟨r,hr,fixed,δ,hδ,tube⟩ := uniform_tube hX
  let R : C(HSpace n,HSpace n) := ⟨r,hr.continuous⟩
  obtain ⟨S,hs,Q,near⟩ := net (W863ProjectiveCompact.smoothProj_compact hX) hX.2.1.1 hδ
  let := hs.fintype
  let c : S → HSpace n := Subtype.val
  refine ⟨templates j c R,?_⟩
  intro a hx hz
  obtain ⟨m,hm⟩ := eventually_diameter a (half_pos hδ)
  let u := ((subdivision j)^[m]) a
  obtain ⟨hu,hz',b,hb,eb⟩ := iterate_representative m a hx hz
  obtain ⟨hq,hqz,p,hp,ep⟩ := rounded_filling c Q R fixed near tube u hu hz' (hm m le_rfl)
  refine ⟨rounded c Q R j u,?_,hq,hqz,b+p,?_,?_⟩
  · intro t ht
    obtain ⟨s,_,rfl⟩ := rounded_preimage c Q R u t ht
    exact mem_templates c Q R s
  · exact (mem_supportedChains X _).mp ((supportedChains (j+1) X).add_mem
      ((mem_supportedChains X _).mpr hb) ((mem_supportedChains X _).mpr hp))
  · rw [map_add,eb,ep]
    change a - u + (u - rounded c Q R j u) = a - rounded c Q R j u
    abel

/-- A linear map on chains only needs to be checked on the unit atoms
in the support, even if the support is empty. -/
private theorem on_atoms {V : Type} [AddCommGroup V] [Module ℚ V]
    (L : Chain j (HSpace n) →ₗ[ℚ] V) (D : Submodule ℚ V) (a : Chain j (HSpace n))
    (ha : ∀ s ∈ a.support, L (Finsupp.single s 1) ∈ D) : L a ∈ D := by
  classical
  rw [W863PrismSupport.sum_on_support L a]
  apply D.sum_mem
  intro s hs
  simpa only [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one] using
    D.smul_mem (a s) (ha s hs)

/-- This holds in any degree, without smoothness of the generators
or any small-support assumption on the relations. -/
private theorem finite_image (hX : SmoothProj n d X)
    (A : Set (Chain j (HSpace n))) (B : Submodule ℚ (Chain j (HSpace n)))
    (cycles : ∀ a ∈ A, ChainIn X a ∧ IsCycle a)
    (kill : ∀ s : Simplex (j+1) (HSpace n), (∀ t, s t ∈ X) →
      boundary j (Finsupp.single s 1) ∈ B) :
    Module.Finite ℚ (LinearMap.range (B.mkQ.comp (Submodule.span ℚ A).subtype)) := by
  classical
  obtain ⟨T,fixed⟩ := fixed_templates hX j
  let atom := fun s : ↥T => B.mkQ (Finsupp.single s.val 1)
  let D := Submodule.span ℚ (Set.range atom)
  let : Module.Finite ℚ D := Module.Finite.span_of_finite ℚ (Set.finite_range atom)
  have contained : Submodule.span ℚ A ≤ D.comap B.mkQ := by
    apply Submodule.span_le.mpr
    intro a ha
    obtain ⟨hx,hz⟩ := cycles a ha
    obtain ⟨q,hq,_,_,b,hb,eb⟩ := fixed a hx hz
    have diff : a - q ∈ B := by
      rw [← eb]
      exact on_atoms (boundary j) B b fun s hs => kill s (hb s (Finsupp.mem_support_iff.mp hs))
    have same : B.mkQ a = B.mkQ q := (Submodule.Quotient.eq B).mpr diff
    change B.mkQ a ∈ D
    rw [same]
    exact on_atoms B.mkQ D q fun s hs =>
      Submodule.subset_span (s := Set.range atom) ⟨⟨s,hq hs⟩,rfl⟩
  have le : LinearMap.range (B.mkQ.comp (Submodule.span ℚ A).subtype) ≤ D := by
    rintro _ ⟨x,rfl⟩
    exact contained x.property
  exact Module.Finite.of_injective (Submodule.inclusion le) (Submodule.inclusion_injective le)

end FiniteCycleTemplates
end



-- SmoothComplex
noncomputable section
namespace Review06.Hyper
open OMA.S_wp_hodge_conjecture
open PDCycle.Core (chainIn_add chainIn_zero' chainIn_mono)
open PDCycle.Push (scale_in push_boundary push_in)
open FreeProjective (ambient smooth_push push_equal)
open FiniteCycleTemplates.W863PrismSupport (sum_on_support)
open FiniteCycleTemplates.W863SupportClasses (supportedChains mem_supportedChains)
open Set
open scoped BigOperators Classical ContDiff

section Basic
variable {n m t k h d : ℕ} {X : Set (HSpace n)}

private abbrev Chains (n t : ℕ) := Chain t (HSpace n)
private abbrev Cochain (n t : ℕ) := Module.Dual ℚ (Chains n t)

private def ClosedOn (X : Set (HSpace n)) {A : Type} [AddCommGroup A] [Module ℚ A]
    (L : Chains n t →ₗ[ℚ] A) : Prop :=
  ∀ b, ChainIn X b → L (boundary t b) = 0


private def push (F : C(HSpace m,HSpace n)) (t : ℕ) : Chains m t →ₗ[ℚ] Chains n t :=
  Finsupp.lmapDomain ℚ ℚ (fun s : Simplex t (HSpace m) => F.comp s)


end Basic

section Smooth
variable {t n m j : ℕ} {X : Set (HSpace n)} {Y : Set (HSpace m)}

private def augment (x : Param t) : Param (t+1) := Fin.cons (1 - ∑ i, x i) x

private lemma augment_smooth (r : ℕ) : ContDiff ℝ r (@augment t) := by
  apply contDiff_pi.mpr
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [augment,Fin.cons_zero]
    exact contDiff_const.sub (ContDiff.sum fun i _ => contDiff_apply ℝ ℝ i)
  | succ i =>
    simp only [augment,Fin.cons_succ]
    exact contDiff_apply ℝ ℝ i

private lemma augment_recovers (x : BarySimplex t) :
    augment (fun i => x.val i.succ) = x.val := by
  ext i
  cases i using Fin.cases with
  | zero =>
    have h := x.property.2
    rw [Fin.sum_univ_succ] at h
    simp only [augment,Fin.cons_zero]
    exact sub_eq_iff_eq_add.mpr h.symm
  | succ i => simp only [augment,Fin.cons_succ]

private lemma smooth_post_simplex {σ : Simplex (j+1) (HSpace n)} (s : IsSmoothSimplex σ)
    (f : Fin (t+1) → Fin (j+2)) :
    IsSmoothSimplex (σ.comp ⟨_root_.stdSimplex.map f,_root_.stdSimplex.continuous_map f⟩) := by
  obtain ⟨g,hg,eq⟩ := s
  let A := (FunOnFinite.linearMap ℝ ℝ f).toContinuousLinearMap
  let u : Param t → Param (j+1) := fun x i => A (augment x) i.succ
  refine ⟨g ∘ u,fun r => (hg r).comp ?_,?_⟩
  · exact contDiff_pi.mpr fun i => (contDiff_apply ℝ ℝ i.succ).comp
      (A.contDiff.comp (augment_smooth r))
  · intro x
    simp only [Function.comp_apply,u,augment_recovers]
    exact eq (_root_.stdSimplex.map f x)

private lemma smooth_face {σ : Simplex (t+1) (HSpace n)} (s : IsSmoothSimplex σ)
    (i : Fin (t+2)) : IsSmoothSimplex (simplexFace σ i) := smooth_post_simplex s i.succAbove

private def smoothChains (X : Set (HSpace n)) (t : ℕ) : Submodule ℚ (Chains n t) where
  carrier := {c | ChainIn X c ∧ IsSmoothChain c}
  zero_mem' := ⟨chainIn_zero' X,fun _ h => (h rfl).elim⟩
  add_mem' := by
    rintro a b ⟨ia,sa⟩ ⟨ib,sb⟩
    refine ⟨chainIn_add ia ib,?_⟩
    intro s hs
    by_cases h : a s = 0
    · apply sb s
      simpa only [Finsupp.add_apply,h,zero_add] using hs
    exact sa _ h
  smul_mem' := by
    rintro r a ⟨ia,sa⟩
    exact ⟨scale_in _ ia,fun s hs => sa s fun z => hs (by rw [Finsupp.smul_apply,z,smul_zero])⟩

private abbrev Sm (X : Set (HSpace n)) (t : ℕ) := ↥(smoothChains X t)

private lemma single_sm {s : Simplex t (HSpace n)} (ins : ∀ x, s x ∈ X)
    (hs : IsSmoothSimplex s) (q : ℚ) : Finsupp.single s q ∈ smoothChains X t := by
  refine ⟨(mem_supportedChains X _).mp (Finsupp.single_mem_supported ℚ _ ins),?_⟩
  intro s' h
  have : s' = s := by_contra fun e => h (Finsupp.single_eq_of_ne e)
  exact this.symm ▸ hs


private lemma boundary_sm (c : Sm X (t+1)) : boundary t c.val ∈ smoothChains X t := by
  have hc : ChainIn X c.val ∧ IsSmoothChain c.val := c.property
  rw [sum_on_support]
  apply Submodule.sum_mem
  intro s hs
  have nz := Finsupp.mem_support_iff.mp hs
  rw [boundary,Finsupp.linearCombination_single]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  apply single_sm _ (smooth_face (hc.2 _ nz) _)
  exact fun _ => hc.1 _ nz _

private def bd (X : Set (HSpace n)) (t : ℕ) : Sm X (t+1) →ₗ[ℚ] Sm X t :=
  ((boundary t).comp (smoothChains X (t+1)).subtype).codRestrict (smoothChains X t) boundary_sm

private lemma bd_val (c : Sm X (t+1)) : (bd X t c).val = boundary t c.val := rfl

private lemma bd_sq (c : Sm X (t+2)) : bd X t (bd X (t+1) c) = 0 := by
  apply Subtype.ext
  exact FiniteCycleTemplates.W863SingularHomology.boundary_boundary t c.val
end Smooth


section Geometry
variable {n m q : ℕ}

private structure Variety where
  N : ℕ
  d : ℕ
  X : Set (HSpace N)
  smooth : SmoothProj N d X

private abbrev Cq (A : Variety) (q : ℕ) := Sm A.X q
private abbrev Test (A : Variety) (q : ℕ) := Cq A q →ₗ[ℚ] ℂ

variable {A B : Variety}

private def testD (a : Test A q) : Test A (q+1) := a.comp (bd A.X q)

end Geometry
end Review06.Hyper
end


-- ChainShapes
section
/- Basic chain lemmas and double-face cancellation adapted from
@William7743, PR 391541, commit 32f513d967da86004baf9840e37b85b983732f7d.
We use W863RegisteredSubdivision and the natural prism directly. -/
noncomputable section
namespace Review06.Cover
open OMA.S_wp_hodge_conjecture
open scoped Classical BigOperators

private def pushChain {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) : Chain k A →ₗ[ℚ] Chain k B :=
  Finsupp.linearCombination ℚ (fun s : Simplex k A => Finsupp.single (f.comp s) (1 : ℚ))

private lemma pushChain_single {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (s : Simplex k A) (q : ℚ) :
    pushChain f (Finsupp.single s q) = Finsupp.single (f.comp s) q := by
  simp [pushChain]

private lemma boundary_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex (k + 1) E) (q : ℚ) :
    boundary k (Finsupp.single s q) =
      q • ∑ i : Fin (k + 2), Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val) := by
  simp [boundary]

private lemma chainIn_zero {k : ℕ} {E : Type*} [TopologicalSpace E] (X : Set E) :
    ChainIn X (0 : Chain k E) := by
  intro s hs; exact absurd rfl hs

private lemma chainIn_add {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {c₁ c₂ : Chain k E} (h₁ : ChainIn X c₁) (h₂ : ChainIn X c₂) :
    ChainIn X (c₁ + c₂) := by
  intro s hs t
  have : c₁ s ≠ 0 ∨ c₂ s ≠ 0 := by
    by_contra h
    push Not at h
    exact hs (by simp [h.1, h.2])
  rcases this with h | h
  · exact h₁ s h t
  · exact h₂ s h t
private lemma chainIn_single {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    (s : Simplex k E) (q : ℚ) (hs : ∀ t, s t ∈ X) :
    ChainIn X (Finsupp.single s q) := by
  intro σ hσ t
  by_cases hEq : σ = s
  · subst hEq; exact hs t
  · exact absurd (Finsupp.single_eq_of_ne hEq) hσ

private def stdVert (m : ℕ) (j : Fin (m + 1)) : BarySimplex m :=
  ⟨fun r => if r = j then (1 : ℝ) else 0, by
    refine ⟨fun r => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp⟩

private lemma succAbove_comp_swap {k : ℕ} {i : Fin (k + 3)} {r : Fin (k + 2)}
    (hir : i.val ≤ r.val) :
    r.succ.succAbove ∘ (⟨i.val, by omega⟩ : Fin (k + 2)).succAbove =
      i.succAbove ∘ r.succAbove := by
  funext x
  simp only [Function.comp_apply, Fin.succAbove]
  ext
  split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> simp_all [Fin.lt_def, Fin.castSucc] <;> omega

private lemma double_face_cancel {k : ℕ} {α : Type*} {M : Type*} [AddCommGroup M] [Module ℚ M]
    (g : (Fin (k + 1) → α) → M) (v : Fin (k + 3) → α) :
    (∑ i : Fin (k + 3), ((-1 : ℚ) ^ i.val) •
      ∑ r : Fin (k + 2), ((-1 : ℚ) ^ r.val) • g (v ∘ i.succAbove ∘ r.succAbove)) = 0 := by
  classical
  have hprod : (∑ i : Fin (k + 3), ((-1 : ℚ) ^ i.val) •
      ∑ r : Fin (k + 2), ((-1 : ℚ) ^ r.val) • g (v ∘ i.succAbove ∘ r.succAbove)) =
      ∑ p : Fin (k + 3) × Fin (k + 2),
        ((-1 : ℚ) ^ (p.1.val + p.2.val)) • g (v ∘ p.1.succAbove ∘ p.2.succAbove) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_smul, ← pow_add]
  rw [hprod]
  let P := Finset.univ.filter (fun p : Fin (k + 3) × Fin (k + 2) => p.1.val ≤ p.2.val)
  let Q_ := Finset.univ.filter (fun p : Fin (k + 3) × Fin (k + 2) => ¬ p.1.val ≤ p.2.val)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin (k + 3) × Fin (k + 2) => p.1.val ≤ p.2.val)]
  change (∑ p ∈ P, _) + (∑ p ∈ Q_, _) = 0
  suffices hneg : (∑ p ∈ Q_, ((-1 : ℚ) ^ (p.1.val + p.2.val)) • g (v ∘ p.1.succAbove ∘ p.2.succAbove)) =
      -(∑ p ∈ P, ((-1 : ℚ) ^ (p.1.val + p.2.val)) • g (v ∘ p.1.succAbove ∘ p.2.succAbove)) by
    rw [hneg, add_neg_cancel]
  rw [← Finset.sum_neg_distrib]
  symm
  refine Finset.sum_bij (fun p hp => (p.2.succ, (⟨p.1.val, by
    have hle := (Finset.mem_filter.mp hp).2; omega⟩ : Fin (k + 2)))) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [P, Q_, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    dsimp; omega
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg (fun x => x.2.val) heq
    dsimp at h1 h2
    exact Prod.ext (Fin.ext h2) (Fin.succ_inj.mp h1)
  · intro q hq
    simp only [Q_, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hgt : q.2.val < q.1.val := not_le.mp hq
    let p : Fin (k + 3) × Fin (k + 2) :=
      (⟨q.2.val, by omega⟩, ⟨q.1.val - 1, by omega⟩)
    refine ⟨p, ?_, ?_⟩
    · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, p]; omega
    · apply Prod.ext
      · apply Fin.ext; dsimp [p]; omega
      · apply Fin.ext; dsimp [p]
  · intro p hp
    have hle : p.1.val ≤ p.2.val := (Finset.mem_filter.mp hp).2
    have hcomp : p.2.succ.succAbove ∘ (⟨p.1.val, by omega⟩ : Fin (k + 2)).succAbove =
        p.1.succAbove ∘ p.2.succAbove := succAbove_comp_swap hle
    have hfun : v ∘ p.2.succ.succAbove ∘ (⟨p.1.val, by omega⟩ : Fin (k + 2)).succAbove =
        v ∘ p.1.succAbove ∘ p.2.succAbove := by
      funext x; exact congrArg v (congrFun hcomp x)
    rw [hfun]
    have hpow : (-1 : ℚ) ^ (p.2.succ.val + p.1.val) = -((-1 : ℚ) ^ (p.1.val + p.2.val)) := by
      rw [Fin.val_succ, show p.2.val + 1 + p.1.val = (p.1.val + p.2.val) + 1 by omega,
        pow_succ, mul_neg_one]
    change -((-1 : ℚ) ^ (p.1.val + p.2.val) • g (v ∘ p.1.succAbove ∘ p.2.succAbove)) =
      ((-1 : ℚ) ^ (p.2.succ.val + p.1.val)) • g (v ∘ p.1.succAbove ∘ p.2.succAbove)
    rw [hpow, neg_smul]

private def HasRetraction {E : Type} [TopologicalSpace E] (X : Set E) : Prop :=
  ∃ U : Set E, ∃ R : C(E,E), IsOpen U ∧ X ⊆ U ∧ (∀ z ∈ X, R z = z) ∧ Set.MapsTo R U X

private lemma smooth_retracts {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    HasRetraction X := by
  obtain ⟨r,hr,fix,U,op,sub,retr⟩ :=
    FiniteCycleTemplates.W863ProjectiveRetraction.exists_retraction hX
  exact ⟨U,⟨r,hr.continuous⟩,op,sub,fix,retr⟩
end Review06.Cover

namespace Review06.Descent
private structure Gr where
  M : Type
  [ag : AddCommGroup M]
  [module : Module ℚ M]

private instance grAdd (G : Gr) : AddCommGroup G.M := G.ag
private instance grMod (G : Gr) : Module ℚ G.M := G.module

private def Gr.of (M : Type) [AddCommGroup M] [Module ℚ M] : Gr := ⟨M⟩
end Review06.Descent

end
end

-- TagBase
section
noncomputable section
namespace Review06.Tagged
open OMA.S_wp_hodge_conjecture Review06.Cover
open Set Filter
open scoped Classical BigOperators Topology

open Review06.Descent (Gr)

/-- A nonnegatively graded augmented complex. Degree zero has an
augmentation e. Reduced cycles have zero mass in degree zero. -/
private structure Coeff where
  V : ℕ → Gr
  d : ∀ q, (V (q+1)).M →ₗ[ℚ] (V q).M
  e : (V 0).M →ₗ[ℚ] ℚ
  sq : ∀ q a, d q (d (q+1) a) = 0
  zero : ∀ a, e (d 0 a) = 0

private abbrev Coeff.C (A : Coeff) (q : ℕ) := (A.V q).M

private def Reduced (A : Coeff) : ∀ {q}, A.C q → Prop
  | 0, a => A.e a = 0
  | q+1, a => A.d q a = 0

private structure Map (A B : Coeff) where
  f : ∀ q, A.C q →ₗ[ℚ] B.C q
  bd : ∀ q a, B.d q (f (q+1) a) = f q (A.d q a)
  mass : ∀ a, B.e (f 0 a) = A.e a

private def Map.id (A : Coeff) : Map A A where
  f _ := LinearMap.id
  bd _ _ := rfl
  mass _ := rfl

private structure Diagram where
  L : ℕ → Coeff
  face : ∀ p, Fin (p+2) → Map (L (p+1)) (L p)
  compat : ∀ p (i i' : Fin (p+3)) (j j' : Fin (p+2)),
    i.succAbove ∘ j.succAbove = i'.succAbove ∘ j'.succAbove →
    ∀ q x, (face p j).f q ((face (p+1) i).f q x) =
      (face p j').f q ((face (p+1) i').f q x)

private abbrev flat (A : Coeff) : Diagram where
  L _ := A
  face _ _ := Map.id A
  compat _ _ _ _ _ _ _ _ := rfl

private structure Aug (T : Diagram) (B : Coeff) where
  proj : ∀ p, Map (T.L p) B
  natural : ∀ p i q x, (proj p).f q ((T.face p i).f q x) = (proj (p+1)).f q x

variable {Ω : Type} [TopologicalSpace Ω] {T : Diagram} {A B : Coeff} {p q : ℕ}

private abbrev Fiber (Ω : Type) [TopologicalSpace Ω] (p : ℕ) (A : Coeff) (q : ℕ) :=
  Simplex p Ω →₀ A.C q

private abbrev Diag (Ω : Type) [TopologicalSpace Ω] (T : Diagram) (p q : ℕ) :=
  Fiber Ω p (T.L p) q

private def v (q : ℕ) : Fiber Ω p A (q+1) →ₗ[ℚ] Fiber Ω p A q :=
  Finsupp.mapRange.linearMap (A.d q)

private def mass : Fiber Ω p A 0 →ₗ[ℚ] Chain p Ω :=
  Finsupp.mapRange.linearMap A.e

private def act (f : Map A B) (q : ℕ) : Fiber Ω p A q →ₗ[ℚ] Fiber Ω p B q :=
  Finsupp.mapRange.linearMap (f.f q)

private def along (T : Diagram) (p q : ℕ) (i : Fin (p+2)) :
    Diag Ω T (p+1) q →ₗ[ℚ] Diag Ω T p q :=
  Finsupp.lsum ℚ fun s =>
    (Finsupp.lsingle (simplexFace s i)).comp ((T.face p i).f q)

private def h (T : Diagram) (p q : ℕ) : Diag Ω T (p+1) q →ₗ[ℚ] Diag Ω T p q :=
  ∑ i, (-1:ℚ)^i.val • along T p q i

private def forget : Fiber Ω p A q →ₗ[ℚ] A.C q :=
  Finsupp.lsum ℚ fun _ => LinearMap.id

private def horizontal (T : Diagram) (p q : ℕ) :
    (T.L (p+1)).C q →ₗ[ℚ] (T.L p).C q :=
  ∑ i, (-1:ℚ)^i.val • (T.face p i).f q

private lemma v_at (x : Fiber Ω p A (q+1)) (s : Simplex p Ω) :
    v q x s = A.d q (x s) := rfl
private lemma mass_at (x : Fiber Ω p A 0) (s : Simplex p Ω) :
    mass x s = A.e (x s) := rfl
private lemma act_at (f : Map A B) (x : Fiber Ω p A q) (s : Simplex p Ω) :
    act f q x s = f.f q (x s) := rfl

private lemma v_atom (s : Simplex p Ω) (a : A.C (q+1)) :
    v (A:=A) q (Finsupp.single s a) = Finsupp.single s (A.d q a) := by
  ext t
  rw [v_at,Finsupp.single_apply,Finsupp.single_apply]
  split <;> simp

private lemma mass_atom (s : Simplex p Ω) (a : A.C 0) :
    mass (A:=A) (Finsupp.single s a) = Finsupp.single s (A.e a) := by
  ext t
  rw [mass_at,Finsupp.single_apply,Finsupp.single_apply]
  split <;> simp

private lemma act_atom (f : Map A B) (s : Simplex p Ω) (a : A.C q) :
    act f q (Finsupp.single s a) = Finsupp.single s (f.f q a) := by
  ext t
  rw [act_at,Finsupp.single_apply,Finsupp.single_apply]
  split <;> simp

private lemma along_atom (i : Fin (p+2)) (s : Simplex (p+1) Ω) (a : (T.L (p+1)).C q) :
    along T p q i (Finsupp.single s a) =
      Finsupp.single (simplexFace s i) ((T.face p i).f q a) := by
  rw [along,Finsupp.lsum_single]
  rfl

private lemma h_atom (s : Simplex (p+1) Ω) (a : (T.L (p+1)).C q) :
    h T p q (Finsupp.single s a) =
      ∑ i, (-1:ℚ)^i.val • Finsupp.single (simplexFace s i) ((T.face p i).f q a) := by
  simp only [h,LinearMap.sum_apply,LinearMap.smul_apply,along_atom]

private lemma forget_atom (s : Simplex p Ω) (a : A.C q) :
    forget (A:=A) (q:=q) (Finsupp.single s a) = a := by
  rw [forget,Finsupp.lsum_single]
  rfl

end Review06.Tagged

end
end

-- TagLaws
section
noncomputable section
namespace Review06.Tagged
open OMA.S_wp_hodge_conjecture Review06.Cover
open Set Filter
open scoped Classical BigOperators Topology

variable {Ω : Type} [TopologicalSpace Ω] {T : Diagram} {A B : Coeff} {p q : ℕ}

private lemma reduced_iff {x : Fiber Ω p A (q+1)} :
    (∀ s, Reduced A (x s)) ↔ v q x = 0 := by
  constructor
  · intro e
    exact Finsupp.ext fun s => e s
  intro e s
  exact congrArg (fun y : Fiber Ω p A q => y s) e

private lemma mass_iff {x : Fiber Ω p A 0} :
    (∀ s, Reduced A (x s)) ↔ mass x = 0 := by
  constructor
  · intro e
    exact Finsupp.ext fun s => e s
  intro e s
  exact congrArg (fun y : Chain p Ω => y s) e

private lemma act_v (f : Map A B) (x : Fiber Ω p A (q+1)) :
    v q (act f (q+1) x) = act f q (v q x) :=
  Finsupp.ext fun s => f.bd q (x s)

private lemma mass_act (f : Map A B) (x : Fiber Ω p A 0) :
    mass (act f 0 x) = mass x :=
  Finsupp.ext fun s => f.mass (x s)

private lemma v_h (x : Diag Ω T (p+1) (q+1)) :
    v q (h T p (q+1) x) = h T p q (v q x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single s c =>
    simp only [h_atom,map_sum,map_smul,v_atom,Map.bd]

private lemma mass_h (x : Diag Ω T (p+1) 0) :
    mass (h T p 0 x) = boundary p (mass x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single s c =>
    simp only [h_atom,map_sum,map_smul,mass_atom,Map.mass,boundary_single,
      Finset.smul_sum,Finsupp.smul_single,smul_eq_mul,mul_comm]

private lemma proj_h (M : Aug T B) (x : Diag Ω T (p+1) q) :
    act (M.proj p) q (h T p q x) =
      h (flat B) p q (act (M.proj (p+1)) q x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single s c =>
    simp only [h_atom,act_atom,map_sum,map_smul,M.natural]
    exact (h_atom (T:=flat B) (q:=q) s ((M.proj (p+1)).f q c)).symm

private lemma forget_v (x : Fiber Ω p A (q+1)) : forget (v q x) = A.d q (forget x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single s c => rw [v_atom,forget_atom,forget_atom]

private lemma forget_act (f : Map A B) (x : Fiber Ω p A q) :
    forget (act f q x) = f.f q (forget x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single s c => rw [act_atom,forget_atom,forget_atom]

private lemma forget_h (x : Diag Ω T (p+1) q) :
    forget (h T p q x) = horizontal T p q (forget x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single s c =>
    simp only [h_atom,map_sum,map_smul,forget_atom,horizontal,
      LinearMap.sum_apply,LinearMap.smul_apply]

private lemma forget_h_zero (x : Fiber Ω 1 B q) :
    forget (h (flat B) 0 q x) = 0 := by
  rw [forget_h]
  simp [horizontal,Fin.sum_univ_succ,flat,Map.id]

private lemma faces_eq {i i' : Fin (p+3)} {j j' : Fin (p+2)}
    (e : i.succAbove ∘ j.succAbove = i'.succAbove ∘ j'.succAbove)
    (s : Simplex (p+2) Ω) :
    simplexFace (simplexFace s i) j = simplexFace (simplexFace s i') j' := by
  apply ContinuousMap.ext
  intro x
  change s (_root_.stdSimplex.map i.succAbove (_root_.stdSimplex.map j.succAbove x)) =
    s (_root_.stdSimplex.map i'.succAbove (_root_.stdSimplex.map j'.succAbove x))
  rw [_root_.stdSimplex.map_comp_apply,_root_.stdSimplex.map_comp_apply,e]

private lemma h_square (x : Diag Ω T (p+2) q) : h T p q (h T (p+1) q x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb,add_zero]
  | single s a =>
    let term (i : Fin (p+3)) (j : Fin (p+2)) : Diag Ω T p q :=
      Finsupp.single (simplexFace (simplexFace s i) j)
        ((T.face p j).f q ((T.face (p+1) i).f q a))
    have ex (z : Fin (p+1) → Fin (p+3)) : ∃ u, ∀ i : Fin (p+3), ∀ j : Fin (p+2),
        z = i.succAbove ∘ j.succAbove → term i j = u := by
      by_cases hit : ∃ i : Fin (p+3), ∃ j : Fin (p+2), z = i.succAbove ∘ j.succAbove
      · obtain ⟨i,j,rfl⟩ := hit
        refine ⟨term i j,?_⟩
        intro r t e
        unfold term
        rw [faces_eq e.symm,T.compat p r i t j e.symm]
      exact ⟨0,fun i j e => (hit ⟨i,j,e⟩).elim⟩
    choose g hg using ex
    have eq (i : Fin (p+3)) (j : Fin (p+2)) :
        term i j = g (i.succAbove ∘ j.succAbove) := hg _ i j rfl
    have hz := double_face_cancel g id
    simp only [Function.id_comp] at hz
    simp only [h_atom,map_sum,map_smul]
    exact (show (∑ i, (-1:ℚ)^i.val • ∑ j, (-1:ℚ)^j.val • term i j) = 0 by
      simp only [eq]
      exact hz)

end Review06.Tagged

end
end



-- Alexander
section
noncomputable section
namespace Review06.Tagged
open OMA.S_wp_hodge_conjecture Review06.Cover
open Set Filter
open scoped Classical BigOperators Topology

open Review06.Descent (Gr)

variable {Ω : Type} [TopologicalSpace Ω] {p q n m : ℕ}

private def weight (Ω : Type) [TopologicalSpace Ω] : Chain 0 Ω →ₗ[ℚ] ℚ :=
  Finsupp.lsum ℚ fun _ => LinearMap.id

private lemma weight_single (s : Simplex 0 Ω) (c : ℚ) : weight Ω (Finsupp.single s c) = c := by
  rw [weight,Finsupp.lsum_single]
  rfl

private lemma weight_d (a : Chain 1 Ω) : weight Ω (boundary 0 a) = 0 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | single s c => simp [boundary_single,weight_single,Fin.sum_univ_succ]

private abbrev ordinary (Ω : Type) [TopologicalSpace Ω] : Coeff where
  V q := Gr.of (Chain q Ω)
  d q := boundary q
  e := weight Ω
  sq _ a := FiniteCycleTemplates.W863SingularHomology.boundary_boundary _ a
  zero := weight_d

private abbrev Words (Ω : Type) [TopologicalSpace Ω] (p q : ℕ) :=
  Fiber Ω p (ordinary Ω) q

private def sub (s : Simplex n Ω) (u : Fin (m+1) → Fin (n+1)) : Simplex m Ω :=
  s.comp ⟨_root_.stdSimplex.map u,_root_.stdSimplex.continuous_map u⟩

private lemma sub_sub (s : Simplex n Ω) (u : Fin (m+1) → Fin (n+1))
    (w : Fin (p+1) → Fin (m+1)) : sub (sub s u) w = sub s (u ∘ w) :=
  ContinuousMap.ext fun x => congrArg s (_root_.stdSimplex.map_comp_apply w u x)

private lemma face_sub (s : Simplex (n+1) Ω) (i : Fin (n+2)) :
    simplexFace s i = sub s i.succAbove := rfl

private lemma sub_id (s : Simplex n Ω) : sub s id = s := by
  apply ContinuousMap.ext
  intro x
  change s (_root_.stdSimplex.map id x) = s x
  simp

private def first (p q n : ℕ) (e : q+p = n) (i : Fin (q+1)) : Fin (n+1) := ⟨i.val,by omega⟩
private def last (p q n : ℕ) (e : q+p = n) (i : Fin (p+1)) : Fin (n+1) := ⟨q+i.val,by omega⟩

private def front (p q : ℕ) (e : q+p = n) (s : Simplex n Ω) : Simplex q Ω := sub s (first p q n e)
private def back (p q : ℕ) (e : q+p = n) (s : Simplex n Ω) : Simplex p Ω := sub s (last p q n e)

private lemma front_full (s : Simplex n Ω) : front 0 n (by omega) s = s := sub_id s
private lemma back_full (s : Simplex n Ω) : back n 0 (by omega) s = s := by
  have h : last n 0 n (by omega) = id := by funext i;exact Fin.ext (Nat.zero_add _)
  rw [back,h,sub_id]

private def aw (p q : ℕ) (e : q+p = n) : Chain n Ω →ₗ[ℚ] Words Ω p q :=
  Finsupp.lsum ℚ fun s => (Finsupp.lsingle (back p q e s)).comp (Finsupp.lsingle (front p q e s))

private lemma aw_single (e : q+p = n) (s : Simplex n Ω) (c : ℚ) :
    aw p q e (Finsupp.single s c) =
      Finsupp.single (back p q e s) (Finsupp.single (front p q e s) c) := by
  rw [aw,Finsupp.lsum_single]
  rfl

private lemma aw_finish (a : Chain n Ω) : forget (aw 0 n (by omega) a) = a := by
  induction a using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero];rfl
  | add a b ha hb => rw [map_add,map_add,ha,hb];rfl
  | single s c =>
    rw [aw_single]
    exact (forget_atom (A:=ordinary Ω) (q:=n) _ _).trans (by rw [front_full])

private lemma aw_begin (a : Chain n Ω) : mass (aw n 0 (by omega) a) = a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single s c =>
    rw [aw_single]
    refine (mass_atom (A:=ordinary Ω) _ _).trans ?_
    change Finsupp.single (back n 0 _ s) (weight Ω (Finsupp.single _ c)) = _
    rw [back_full,weight_single]

end Review06.Tagged

end
end

-- AWIndex
section
noncomputable section
namespace Review06.Tagged
open OMA.S_wp_hodge_conjecture Review06.Cover
open Set Filter
open scoped Classical BigOperators Topology

variable {Ω : Type} [TopologicalSpace Ω] {p q n : ℕ}

private def lo (e : q+p = n) (i : Fin (q+1)) : Fin (n+2) := ⟨i.val,by omega⟩
private def hi (e : q+p = n) (j : Fin (p+1)) : Fin (n+2) := ⟨q+1+j.val,by omega⟩

private lemma split_sum {M : Type} [AddCommMonoid M] (e : q+p = n) (f : Fin (n+2) → M) :
    ∑ i, f i = ∑ i : Fin (q+1), f (lo e i) + ∑ j : Fin (p+1), f (hi e j) := by
  let u : Fin (q+1+(p+1)) ≃ Fin (n+2) := finCongr (by omega)
  rw [← u.sum_comp f,Fin.sum_univ_add]
  rfl

variable (e : q+p = n) (s : Simplex (n+1) Ω)

include e in
private lemma front_lo (i : Fin (q+1)) :
    front p q e (simplexFace s (lo e i)) = simplexFace (front p (q+1) (by omega) s) i.castSucc := by
  simp only [face_sub,front,sub_sub]
  apply congrArg (sub s)
  funext t
  apply Fin.ext
  simp only [Function.comp_apply,Fin.succAbove]
  split_ifs <;> simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ,first,lo] at * <;> omega

include e in
private lemma back_lo (i : Fin (q+1)) :
    back p q e (simplexFace s (lo e i)) = back p (q+1) (by omega) s := by
  simp only [face_sub,back,sub_sub]
  apply congrArg (sub s)
  funext t
  apply Fin.ext
  simp only [Function.comp_apply,Fin.succAbove]
  split_ifs <;> simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ,last,lo] at * <;> omega

include e in
private lemma front_hi (j : Fin (p+1)) :
    front p q e (simplexFace s (hi e j)) = front (p+1) q (by omega) s := by
  simp only [face_sub,front,sub_sub]
  apply congrArg (sub s)
  funext t
  apply Fin.ext
  simp only [Function.comp_apply,Fin.succAbove]
  split_ifs <;> simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ,first,hi] at *
  omega

include e in
private lemma back_hi (j : Fin (p+1)) :
    back p q e (simplexFace s (hi e j)) = simplexFace (back (p+1) q (by omega) s) j.succ := by
  simp only [face_sub,back,sub_sub]
  apply congrArg (sub s)
  funext t
  apply Fin.ext
  simp only [Function.comp_apply,Fin.succAbove]
  split_ifs <;> simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ,last,hi] at * <;> omega

include e in
private lemma front_pivot  :
    simplexFace (front p (q+1) (by omega) s) (Fin.last (q+1)) = front (p+1) q (by omega) s := by
  simp only [face_sub,front,sub_sub]
  apply congrArg (sub s)
  funext t
  apply Fin.ext
  simp only [Function.comp_apply,Fin.succAbove]
  split_ifs <;> simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ,Fin.val_last,first] at *
  omega

include e in
private lemma back_pivot  :
    simplexFace (back (p+1) q (by omega) s) 0 = back p (q+1) (by omega) s := by
  simp only [face_sub,back,sub_sub]
  apply congrArg (sub s)
  funext t
  apply Fin.ext
  simp only [Function.comp_apply,Fin.succAbove]
  split_ifs <;> simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ,Fin.val_zero,last] at * <;> omega

end Review06.Tagged

end
end

-- AWFormula
section
noncomputable section
namespace Review06.Tagged
open OMA.S_wp_hodge_conjecture Review06.Cover
open Set Filter
open scoped Classical BigOperators Topology

variable {Ω : Type} [TopologicalSpace Ω] {p q n : ℕ}

private def tile (x : Simplex p Ω) (y : Simplex q Ω) : Words Ω p q :=
  Finsupp.single x (Finsupp.single y (1 : ℚ))

private lemma v_tile (x : Simplex p Ω) (y : Simplex (q+1) Ω) :
    v q (tile x y) = ∑ i, (-1:ℚ)^i.val • tile x (simplexFace y i) := by
  let f : Chain q Ω →ₗ[ℚ] Words Ω p q := Finsupp.lsingle x
  have e : v q (tile x y) = f (boundary q (Finsupp.single y 1)) :=
    v_atom (A:=ordinary Ω) (q:=q) x _
  rw [e,boundary_single,one_smul,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have a : Finsupp.single (simplexFace y i) ((-1:ℚ)^i.val) =
      ((-1:ℚ)^i.val) • Finsupp.single (simplexFace y i) (1:ℚ) := by simp
  rw [a,map_smul]
  rfl

private lemma h_tile (x : Simplex (p+1) Ω) (y : Simplex q Ω) :
    h (flat (ordinary Ω)) p q (tile x y) =
      ∑ i, (-1:ℚ)^i.val • tile (simplexFace x i) y :=
  h_atom (T:=flat (ordinary Ω)) (p:=p) (q:=q) x (Finsupp.single y 1)

private lemma aw_unit (e : q+p = n) (s : Simplex n Ω) :
    aw p q e (Finsupp.single s 1) = tile (back p q e s) (front p q e s) :=
  aw_single _ _ _

private lemma aw_bd_atom (e : q+p = n) (s : Simplex (n+1) Ω) :
    aw p q e (boundary n (Finsupp.single s 1)) =
      ∑ i, (-1:ℚ)^i.val • tile (back p q e (simplexFace s i))
        (front p q e (simplexFace s i)) := by
  rw [boundary_single,one_smul,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have a : Finsupp.single (simplexFace s i) ((-1:ℚ)^i.val) =
      ((-1:ℚ)^i.val) • Finsupp.single (simplexFace s i) (1:ℚ) := by simp
  rw [a,map_smul,aw_unit]

private lemma aw_formula (e : q+p = n) (s : Simplex (n+1) Ω) :
    aw p q e (boundary n (Finsupp.single s 1)) =
      v q (aw p (q+1) (by omega) (Finsupp.single s 1)) +
      (-1:ℚ)^q • h (flat (ordinary Ω)) p q
        (aw (p+1) q (by omega) (Finsupp.single s 1)) := by
  rw [aw_bd_atom,split_sum e,aw_unit,aw_unit,v_tile,h_tile]
  conv => rhs;lhs;rw [Fin.sum_univ_castSucc]
  conv => rhs;rhs;rhs;rw [Fin.sum_univ_succ]
  simp only [front_lo,back_lo,front_hi,back_hi,front_pivot e s,back_pivot e s]
  simp only [Fin.val_castSucc,Fin.val_last,Fin.val_zero,pow_zero,one_smul,smul_add,
    Finset.smul_sum,smul_smul,← pow_add,Fin.val_succ,lo,hi]
  simp only [show ∀ j : ℕ, q+1+j=q+(j+1) by omega,pow_succ _ q,
    mul_neg_one,neg_smul]
  abel

end Review06.Tagged

end
end



-- Constant
section
noncomputable section
namespace Review06.Tagged
open OMA.S_wp_hodge_conjecture Review06.Cover
open Set Filter
open scoped Classical BigOperators Topology

variable {E : Type} [TopologicalSpace E] {q : ℕ}

private def fixSimplex (q : ℕ) (x : E) : Simplex q E := ContinuousMap.const _ x

private def constantCone (x : E) (q : ℕ) : Chain q E →ₗ[ℚ] Chain (q+1) E :=
  Finsupp.linearCombination ℚ fun _ => Finsupp.single (fixSimplex (q+1) x) (1:ℚ)

private lemma cone_atom (x : E) (s : Simplex q E) (c : ℚ) :
    constantCone x q (Finsupp.single s c) =
      Finsupp.single (fixSimplex (q+1) x) c := by simp [constantCone]

private lemma face_const (x : E) (i : Fin (q+2)) :
    simplexFace (fixSimplex (q+1) x) i = fixSimplex q x := rfl

private lemma constantCone_bd (x : E) (c : Chain (q+1) E) :
    boundary (q+1) (constantCone x (q+1) c) + constantCone x q (boundary q c) =
      pushChain (ContinuousMap.const E x) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add,← ha,← hb]
    abel
  | single s c =>
    rw [cone_atom,boundary_single,boundary_single,map_smul,map_sum,pushChain_single]
    simp only [face_const,cone_atom]
    rw [Fin.sum_univ_succ]
    have e : (ContinuousMap.const E x).comp s = fixSimplex (q+1) x := rfl
    simp only [Fin.val_succ,pow_succ,mul_neg_one,Fin.val_zero,pow_zero,
      Finsupp.single_neg,Finset.sum_neg_distrib,smul_add,smul_neg,e,
      Finsupp.smul_single,smul_eq_mul,mul_one]
    abel

private lemma constantCone_inside (x : E) (c : Chain q E) {V : Set E} (ix : x ∈ V) :
    ChainIn V (constantCone x q c) := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero];exact chainIn_zero _
  | add a b ha hb => rw [map_add];exact chainIn_add ha hb
  | single s r => rw [cone_atom];exact chainIn_single _ _ (fun _ => ix)

private lemma constant_zero_push (x : E) (c : Chain 0 E) :
    pushChain (ContinuousMap.const E x) c =
      Finsupp.single (fixSimplex 0 x) (weight E c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,Finsupp.single_add,ha,hb]
  | single s r => rw [pushChain_single,weight_single];rfl

private lemma cone_reduced (x : E) {c : Chain q E} (rc : Reduced (ordinary E) c) :
    ∃ b, ChainIn {x} b ∧ boundary q b = pushChain (ContinuousMap.const E x) c := by
  cases q with
  | zero =>
    change weight E c = 0 at rc
    exact ⟨0,chainIn_zero _,by rw [constant_zero_push,rc,Finsupp.single_zero,map_zero]⟩
  | succ q =>
    change boundary q c = 0 at rc
    have eq := constantCone_bd x c
    rw [rc,map_zero,add_zero] at eq
    exact ⟨_,constantCone_inside _ _ rfl,eq⟩

end Review06.Tagged

end
end



-- FormCore
noncomputable section
namespace Review06.Forms
open OMA.S_wp_hodge_conjecture Review06.Hyper Set
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n m d q : ℕ} {A B : Variety}

private abbrev Form (A : Variety) (q : ℕ) := AmbientForm (HSpace A.N) q
private abbrev Smooth (a : AmbientForm (HSpace n) q) := ContDiff ℝ ∞ a

private def EvalAt (A : Variety) {q : ℕ} (a : Form A q) (g : HChartSpace A.d → Fin (A.N+1) → ℂ)
    (x : HChartSpace A.d) (v : Fin q → HChartSpace A.d) :=
  a (projPt (g x)) (fun i => fderiv ℝ (fun u => projPt (g u)) x (v i))

private def Agree (A : Variety) {q : ℕ} (a b : Form A q) : Prop :=
  ∀ V g, HolLiftInto (d:=A.d) A.X V g → ∀ x ∈ V, ∀ v, EvalAt A a g x v = EvalAt A b g x v

private def Vanish (A : Variety) {q : ℕ} (a : Form A q) : Prop :=
  ∀ V g, HolLiftInto (d:=A.d) A.X V g → ∀ x ∈ V, ∀ v, EvalAt A a g x v = 0

/-- Pullback by i on the real tangent spaces. For a form of degree q,
this rotates all q arguments. -/
private def Rotate (A : Variety) {q : ℕ} (a b : Form A q) : Prop :=
  ∀ V g, HolLiftInto (d:=A.d) A.X V g → ∀ x ∈ V, ∀ v,
    EvalAt A b g x v = EvalAt A a g x (fun i => Complex.I • v i)

private def Closed (A : Variety) {q : ℕ} (a : Form A q) := Vanish A (extDeriv a)
private def Der (A : Variety) {q : ℕ} (a : Form A q) (b : Form A (q+1)) := Agree A b (extDeriv a)

private def Exact (A : Variety) : (q : ℕ) → Form A q → Prop
  | 0, a => a = 0
  | q+1, a => ∃ b : Form A q, Smooth b ∧ Der A b a

private def integrate (A : Variety) {q : ℕ} (a : Form A q) : Test A q :=
  (Finsupp.linearCombination ℚ (simplexPeriod a)).comp (smoothChains A.X q).subtype

private lemma integrate_apply (a : Form A q) (c : Cq A q) : integrate A a c = period a c.val := by
  rw [integrate,LinearMap.comp_apply,Finsupp.linearCombination_apply]
  simp only [Submodule.subtype_apply, Rat.smul_def,period]

private lemma integrate_zero (A : Variety) (q : ℕ) : integrate A (0 : Form A q) = 0 := by
  exact LinearMap.ext fun c => (integrate_apply _ c).trans (period_zero _)

private lemma integrate_add {a b : Form A q} (ha : Smooth a) (hb : Smooth b) :
    integrate A (a+b) = integrate A a + integrate A b := by
  ext c
  rw [LinearMap.add_apply,integrate_apply,integrate_apply,integrate_apply,period_add ha hb]

private lemma integrate_scale (r : ℚ) (a : Form A q) :
    integrate A ((r:ℝ) • a) = r • integrate A a := by
  ext c
  rw [LinearMap.smul_apply,integrate_apply,integrate_apply,period_scale]
  exact (Rat.smul_def r (period a c.val)).symm

private lemma rotate_add {a b u v : Form A q} (ab : Rotate A a b) (uv : Rotate A u v) :
    Rotate A (a+u) (b+v) := by
  intro V g hg x hx w
  exact congrArg₂ (· + ·) (ab V g hg x hx w) (uv V g hg x hx w)

private lemma rotate_scale {a b : Form A q} (ab : Rotate A a b) (s : ℝ) :
    Rotate A (s • a) (s • b) := by
  intro V g hg x hx w
  exact congrArg (s • ·) (ab V g hg x hx w)

end Review06.Forms
end


-- FormRestriction
noncomputable section
namespace Review06.Forms
open OMA.S_wp_hodge_conjecture Review06.Hyper Set
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n m d q : ℕ} {A B : Variety}

open FiniteCycleTemplates.W863ProjectiveAtlas (exists_center)
open FiniteCycleTemplates.W863HolomorphicCharts (projected lifted)
open MeasureTheory

private lemma agree_on_map {a b : Form A q} (eq : Agree A a b)
    {G : Param q → HSpace A.N} {x : Param q} (dG : ContDiffAt ℝ ∞ G x)
    (near : ∀ᶠ y in 𝓝 x, G y ∈ A.X) (v : Fin q → Param q) :
    a (G x) (fun i => fderiv ℝ G x (v i)) = b (G x) (fun i => fderiv ℝ G x (v i)) := by
  obtain ⟨c,base⟩ := exists_center A.smooth ⟨G x,near.self_of_nhds⟩
  have ix : G x ∈ c.V := by
    have h := c.base_mem
    rwa [base] at h
  have both : ∀ᶠ y in 𝓝 x, G y ∈ A.X ∩ c.V :=
    near.and (dG.continuousAt.preimage_mem_nhds (c.openV.mem_nhds ix))
  have sec := c.section_on both.self_of_nhds
  let u := c.coord ∘ G
  have cont : ContinuousAt u x :=
    (c.continuousCoord _ both.self_of_nhds).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨dG.continuousAt,both⟩)
  have same : c.geom ∘ u =ᶠ[𝓝 x] G :=
    both.mono fun _ h => (c.section_on h).2
  have du := lifted (v:=u) c.lift sec.1 dG cont same (c.injective _ sec.1)
  have dg := (projected c.lift).differentiableOn (by simp) |>.differentiableAt
    (x:=u x) (c.lift.1.mem_nhds sec.1)
  have e := same.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp (f:=u) (g:=c.geom) x dg (du.differentiableAt (by simp))] at e
  have val := eq c.U c.z c.lift (u x) sec.1 (fun i => fderiv ℝ u x (v i))
  rw [← e,← same.eq_of_nhds]
  exact val

private lemma on_simplex {a b : Form A q} (eq : Agree A a b)
    {s : Simplex q (HSpace A.N)} (hs : IsSmoothSimplex s)
    (inside : ∀ t, s t ∈ A.X) : simplexPeriod a s = simplexPeriod b s := by
  obtain ⟨g,dg,e⟩ := hs
  rw [period_formula a s g (contDiff_infty.mpr dg) e,
    period_formula b s g (contDiff_infty.mpr dg) e]
  apply integral_congr_ae
  filter_upwards [inside_ae] with x hx
  apply agree_on_map eq (contDiff_infty.mpr dg).contDiffAt
  filter_upwards [mem_interior_iff_mem_nhds.mp hx] with u hu
  let t : BarySimplex q :=
    ⟨Fin.cons (1 - ∑ i, u i) u, fun i => Fin.cases (sub_nonneg.mpr hu.2)
      (fun i => hu.1 i) i, by
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        exact sub_add_cancel _ _⟩
  have he : (fun i => t.val i.succ) = u := by
    funext i
    exact Fin.cons_succ (α := fun _ : Fin (q+1) => ℝ) (1 - ∑ b, u b) u i
  have ht := inside t
  rwa [← e,he] at ht

private lemma agree_integrate {a b : Form A q} (eq : Agree A a b) :
    integrate A a = integrate A b := by
  apply LinearMap.ext
  intro c
  rw [integrate_apply,integrate_apply]
  unfold period Finsupp.sum
  apply Finset.sum_congr rfl
  intro s hs
  have ne := Finsupp.mem_support_iff.mp hs
  have ic : ChainIn A.X c.val ∧ IsSmoothChain c.val := c.property
  dsimp only
  rw [on_simplex eq (ic.2 s ne) (ic.1 s ne)]


end Review06.Forms
end


-- FormScale
noncomputable section
namespace Review06.Forms
open OMA.S_wp_hodge_conjecture Review06.Hyper Set
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n m d q : ℕ} {A B : Variety}

open MeasureTheory Filter
open scoped ENNReal
private abbrev delta (q : ℕ) := OMA.S_wp_hodge_conjecture.stdSimplex q

private lemma delta_measure (q : ℕ) : volume.real (delta q) ≠ 0 := by
  let W := (⋂ i : Fin q, {x : Param q | 0 < x i}) ∩
    {x : Param q | ∑ i, x i < 1}
  have op : IsOpen W :=
    (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (by fun_prop) continuous_const)
  have nw : W.Nonempty := by
    refine ⟨fun _ => 1 / ((q:ℝ)+1),mem_iInter.mpr fun _ => (by dsimp;positivity),?_⟩
    change ∑ _ : Fin q, (1:ℝ) / (q+1) < 1
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_div_assoc]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have sub : W ⊆ delta q := fun _ h => ⟨fun i => le_of_lt (mem_iInter.mp h.1 i),le_of_lt h.2⟩
  have pos := lt_of_lt_of_le (op.measure_pos volume nw) (measure_mono sub)
  exact ENNReal.toReal_ne_zero.mpr ⟨pos.ne',((compact_domain q).measure_lt_top (μ:=volume)).ne⟩

private lemma delta_small {x : Param q} (h : x ∈ delta q) : ‖x‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [Real.norm_of_nonneg (h.1 i)]
  exact (Finset.single_le_sum (f:=x) (fun j _ => h.1 j) (Finset.mem_univ i)).trans h.2

private lemma delta_shrinks {P : Param q → Prop} (near : ∀ᶠ x in 𝓝 0, P x) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ t ∈ delta q, P (r • t) := by
  obtain ⟨ε,pos,sub⟩ := Metric.mem_nhds_iff.mp near
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) pos] with r hr t ht
  apply sub
  rw [Metric.mem_ball,dist_zero_right,norm_smul]
  rw [Metric.mem_ball,dist_zero_right] at hr
  exact (mul_le_of_le_one_right (norm_nonneg _) (delta_small ht)).trans_lt hr

private lemma integral_shrinks (f : Param q → ℂ) (df : Continuous f)
    (small : ∀ᶠ r : ℝ in 𝓝[≠] 0, (∫ t in delta q, f (r • t)) = 0) : f 0 = 0 := by
  let I := fun r : ℝ => ∫ t in delta q, f (r • t)
  have d : Continuous I := continuous_parametric_integral_of_continuous
    (f:=fun (r : ℝ) t => f (r • t)) (by unfold Function.uncurry; fun_prop) (compact_domain q)
  have e : I 0 = 0 := tendsto_nhds_unique
    ((d.tendsto 0).mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (small.mono fun _ h => h.symm))
  simp only [I,zero_smul,setIntegral_const] at e
  exact (smul_eq_zero.mp e).resolve_left (delta_measure q)

private lemma smooth_d {a : Form A q} (da : Smooth a) : Smooth (extDeriv a) :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (HSpace A.N) ℂ
    (n:=q)).contDiff.comp (da.fderiv_right (by simp))

end Review06.Forms
end


-- PointTest
noncomputable section
namespace Review06.Forms
open OMA.S_wp_hodge_conjecture Review06.Hyper Set
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n m d q : ℕ} {A B : Variety}

open MeasureTheory Filter

private def integrand (a : AmbientForm (HSpace n) q) (G : Param q → HSpace n) (t : Param q) :=
  a (G t) (fun i => fderiv ℝ G t (Pi.single i (1:ℝ)))

private lemma integrand_cont {a : AmbientForm (HSpace n) q} (da : Smooth a)
    {G : Param q → HSpace n} (dG : ContDiff ℝ ∞ G) : Continuous (integrand a G) :=
  (ContinuousAlternatingMap.apply ℝ (Param q) ℂ (fun i => Pi.single i (1:ℝ))).continuous.comp
    (back_smooth dG da).continuous

private lemma integrand_scale (a : AmbientForm (HSpace n) q)
    {G : Param q → HSpace n} (dG : ContDiff ℝ ∞ G) (r : ℝ) (x : Param q) :
    integrand a (fun y => G (r • y)) x = r^q • integrand a G (r • x) := by
  let R := r • ContinuousLinearMap.id ℝ (Param q)
  change a (G (r • x)) (fun i => fderiv ℝ (G ∘ R) x (Pi.single i (1:ℝ))) = _
  rw [fderiv_comp x (dG.differentiable (by simp) _) R.differentiableAt,R.fderiv]
  change a (G (r • x))
    (fun i => fderiv ℝ G (r • x) (r • Pi.single i (1:ℝ))) = _
  simp only [map_smul]
  have h := (a (G (r • x))).map_smul_univ (fun _ => r)
    (fun i => fderiv ℝ G (r • x) (Pi.single i (1:ℝ)))
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  exact h

private lemma zero_integral {a : Form A q}
    (test : ∀ c : Cq A q, integrate A a c = 0) {G : Param q → HSpace A.N}
    (dG : ContDiff ℝ ∞ G) (inside : ∀ t ∈ delta q, G t ∈ A.X) :
    (∫ t in delta q, integrand a G t) = 0 := by
  let s : Simplex q (HSpace A.N) := ⟨fun u => G (fun i => u.val i.succ),
    dG.continuous.comp (continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val)⟩
  have hs : IsSmoothSimplex s := ⟨G,contDiff_infty.mp dG,fun _ => rfl⟩
  have ins (u) : s u ∈ A.X := by
    apply inside
    refine ⟨fun i => u.property.1 _,?_⟩
    have total := u.property.2
    rw [Fin.sum_univ_succ] at total
    exact le_of_le_of_eq (le_add_of_nonneg_left (u.property.1 0)) total
  have z := test ⟨_,single_sm ins hs 1⟩
  rw [integrate_apply] at z
  have zz : simplexPeriod a s = 0 := by simpa [period] using z
  exact (period_formula _ _ _ dG (fun _ => rfl)).symm.trans zz

private theorem point_test {a : Form A q} (da : Smooth a)
    (test : ∀ c : Cq A q, integrate A a c = 0) {G : Param q → HSpace A.N}
    (dG : ContDiff ℝ ∞ G) (near : ∀ᶠ y in 𝓝 0, G y ∈ A.X) :
    integrand a G 0 = 0 := by
  apply integral_shrinks _ (integrand_cont da dG)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (delta_shrinks near)] with r nr ir
  have nz : r ≠ 0 := nr
  have d : ContDiff ℝ ∞ (fun t => G (r • t)) := dG.comp (r • ContinuousLinearMap.id ℝ (Param q)).contDiff
  have z := zero_integral test d ir
  simp_rw [integrand_scale a dG] at z
  rw [integral_smul] at z
  exact (smul_eq_zero.mp z).resolve_left (pow_ne_zero _ nz)

end Review06.Forms
end


-- FormDetect
noncomputable section
namespace Review06.Forms
open OMA.S_wp_hodge_conjecture Review06.Hyper Set
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n m d q : ℕ} {A B : Variety}

open FiniteCycleTemplates.W863HolomorphicCharts (projected)
open Filter

private def affineTangent (v : Fin q → HChartSpace d) : Param q →L[ℝ] HChartSpace d :=
  ((Pi.basisFun ℝ (Fin q)).constr ℝ v).toContinuousLinearMap

private lemma affineTangent_apply (v : Fin q → HChartSpace d) (i : Fin q) :
    affineTangent v (Pi.single i (1:ℝ)) = v i := by
  rw [← Pi.basisFun_apply]
  exact (Pi.basisFun ℝ (Fin q)).constr_basis ℝ v i

private lemma global_chart {U : Set (HChartSpace A.d)} {g : HChartSpace A.d → Fin (A.N+1) → ℂ}
    (hg : HolLiftInto A.X U g) {y : HChartSpace A.d} (hy : y ∈ U) :
    ∃ G : HChartSpace A.d → HSpace A.N, ContDiff ℝ ∞ G ∧
      G =ᶠ[𝓝 y] (fun z => projPt (g z)) := by
  obtain ⟨r,pos,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hg.1.mem_nhds hy)
  let f : Metric.closedBall y r → HSpace A.N := fun z => projPt (g z)
  obtain ⟨G,dG,e⟩ := extend_closed Metric.isClosed_closedBall f
    (fun z => ⟨U,hg.1.mem_nhds (sub z.property),_,projected hg,fun _ _ => rfl⟩)
  exact ⟨G,dG,Filter.mem_of_superset (Metric.closedBall_mem_nhds y pos) fun z iz => e ⟨z,iz⟩⟩

/-- Testing on smooth singular simplices detects intrinsic forms.
The proof uses an arbitrary real tuple in one holomorphic chart. -/
private theorem vanish_of_zero {a : Form A q} (da : Smooth a)
    (test : ∀ c : Cq A q, integrate A a c = 0) : Vanish A a := by
  intro V g hg y hy v
  obtain ⟨G,dG,e⟩ := global_chart (A:=A) hg hy
  let L := affineTangent v
  let f := fun t => y + L t
  have f0 : f 0 = y := by simp [f]
  have df : ContDiff ℝ ∞ f := contDiff_const.add L.contDiff
  have eq : fderiv ℝ f 0 = L := by
    unfold f
    rw [fderiv_const_add,L.fderiv]
  have near : ∀ᶠ t in 𝓝 0, (G ∘ f) t ∈ A.X := by
    have toY := df.continuous.tendsto 0
    rw [f0] at toY
    filter_upwards [toY.eventually e,toY.eventually (hg.1.mem_nhds hy)] with t h₁ h₂
    rw [Function.comp_apply,h₁]
    exact (hg.2.2 _ h₂).2
  have z := point_test da test (dG.comp df) near
  unfold integrand at z
  rw [fderiv_comp _ (dG.differentiable (by simp) _) (df.differentiable (by simp) _),
    eq,Function.comp_apply,f0,e.eq_of_nhds,e.fderiv_eq] at z
  simp only [ContinuousLinearMap.comp_apply,L,affineTangent_apply] at z
  exact z

end Review06.Forms
end


-- FormInputs
noncomputable section
namespace Review06.Forms
open OMA.S_wp_hodge_conjecture Review06.Hyper Set
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n m d q : ℕ} {A B : Variety}

/-- Stokes on an ordinary smooth chain in the vector space. -/
private def Stokes : Prop :=
  ∀ (n q : ℕ) (a : AmbientForm (HSpace n) q), ContDiff ℝ ∞ a →
    ∀ c : Chain (q+1) (HSpace n), IsSmoothChain c →
      period (extDeriv a) c = period a (boundary q c)

/-- Precisely the two de Rham comparison assertions used below. -/
private def Comparison : Prop :=
  ∀ (A : Variety) (q : ℕ),
    (∀ L : Cochain A.N q, ClosedOn A.X L →
      ∃ a : Form A q, Smooth a ∧ Closed A a ∧
        ∀ c : Cq A q, IsCycle c.val → period a c.val = (L c.val : ℂ)) ∧
    (∀ a : Form A (q+1), Smooth a → Closed A a →
      (∀ c : Cq A (q+1), IsCycle c.val → period a c.val = 0) → Exact A (q+1) a)

/-- Representatives killed by d and dᶜ, and the mixed exactness
assertion used in *both* directions in the descent argument. -/
private def Mixed : Prop :=
  ∀ (A : Variety) (q : ℕ),
    (∀ a : Form A q, Smooth a → Closed A a →
      ∃ u v : Form A q, Smooth u ∧ Smooth v ∧ Rotate A u v ∧ Closed A v ∧ Exact A q (a-u)) ∧
    (∀ a b : Form A (q+1), Smooth a → Smooth b → Rotate A a b →
      ((Exact A (q+1) a ∧ Closed A b) ∨ (Closed A a ∧ Exact A (q+1) b)) →
      ∃ u v : Form A q, Smooth u ∧ Smooth v ∧ Rotate A u v ∧ Der A u a ∧ Exact A q v)

private lemma apply_stokes (st : Stokes) {a : Form A q} (da : Smooth a)
    (c : Cq A (q+1)) : integrate A (extDeriv a) c = integrate A a (bd A.X q c) := by
  rw [integrate_apply,integrate_apply,bd_val]
  exact st A.N q a da _ c.property.2

private lemma form_closed (st : Stokes) {a : Form A q} (da : Smooth a)
    (z : ∀ c : Cq A (q+1), integrate A a (bd A.X q c) = 0) : Closed A a :=
  vanish_of_zero (smooth_d da) (fun c => (apply_stokes st da c).trans (z c))

private lemma form_exact (st : Stokes) (dr : Comparison) {a : Form A (q+1)}
    (da : Smooth a) (z : ∀ c : Cq A (q+1), IsCycle c.val → integrate A a c = 0) :
    Exact A (q+1) a := by
  apply (dr A q).2 a da
  · exact form_closed st da fun c => z _ (congrArg Subtype.val (bd_sq c))
  exact fun c hc => (integrate_apply a c).symm.trans (z c hc)

private lemma der_integrate (st : Stokes) {a : Form A q} {b : Form A (q+1)}
    (da : Smooth a) (d : Der A a b) : integrate A b = testD (integrate A a) :=
  (agree_integrate d).trans (LinearMap.ext (apply_stokes st da))

private lemma zero_cycles (st : Stokes) {a : Form A q} (ex : Exact A q a)
    (c : Cq A q) (hc : IsCycle c.val) : integrate A a c = 0 := by
  cases q with
  | zero =>
    have e : a = 0 := ex
    rw [e,integrate_zero]
    rfl
  | succ q =>
    obtain ⟨b,db,d⟩ := ex
    have z : bd A.X q c = 0 := Subtype.ext hc
    rw [der_integrate st db d,testD,LinearMap.comp_apply,z,map_zero]

end Review06.Forms
end


-- EncodeForms
noncomputable section
namespace Review06.Forms
open OMA.S_wp_hodge_conjecture Review06.Hyper Set
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n m d q : ℕ} {A B : Variety}

private def ClassicalComparison : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → ∀ q : ℕ,
    let F := AmbientForm (HSpace n)
    let D (r : ℕ) (a : F r) :=
      ∀ V g, HolLiftInto (d:=d) X V g → ∀ x ∈ V, ∀ v : Fin (r+1) → HChartSpace d,
        extDeriv a (projPt (g x)) (fun i => fderiv ℝ (fun y => projPt (g y)) x (v i)) = 0
    (∀ L : Chain q (HSpace n) →ₗ[ℚ] ℚ, (∀ b, ChainIn X b → L (boundary q b) = 0) →
      ∃ a : F q, ContDiff ℝ ∞ a ∧ D q a ∧
        ∀ c, ChainIn X c → IsSmoothChain c → IsCycle c → period a c = (L c : ℂ)) ∧
    (∀ a : F (q+1), ContDiff ℝ ∞ a → D (q+1) a →
      (∀ c, ChainIn X c → IsSmoothChain c → IsCycle c → period a c = 0) →
        ∃ b : F q, ContDiff ℝ ∞ b ∧
          ∀ V g, HolLiftInto (d:=d) X V g → ∀ x ∈ V, ∀ v : Fin (q+1) → HChartSpace d,
            let f := fun y => projPt (g y)
            a (f x) (fun i => fderiv ℝ f x (v i)) =
              extDeriv b (f x) (fun i => fderiv ℝ f x (v i)))

private def ClassicalMixed : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → ∀ q : ℕ,
    let F := AmbientForm (HSpace n)
    let S (r) (a : F r) := ContDiff ℝ ∞ a
    let T (r) (a : F r) (g : HChartSpace d → Fin (n+1) → ℂ) (x : HChartSpace d)
        (v : Fin r → HChartSpace d) :=
      a (projPt (g x)) (fun i => fderiv ℝ (fun y => projPt (g y)) x (v i))
    let C (r) (a : F r) := ∀ V g, HolLiftInto X V g → ∀ x ∈ V, ∀ v,
      T (r+1) (extDeriv a) g x v = 0
    let D (r) (a : F r) (b : F (r+1)) := ∀ V g, HolLiftInto X V g → ∀ x ∈ V, ∀ v,
      T (r+1) b g x v = T (r+1) (extDeriv a) g x v
    let J (r) (a b : F r) := ∀ V g, HolLiftInto X V g → ∀ x ∈ V, ∀ v,
      T r b g x v = T r a g x (fun i => Complex.I • v i)
    let E : (r : ℕ) → F r → Prop := fun
      | 0, a => a = 0
      | r+1, a => ∃ b : F r, S r b ∧ D r b a
    (∀ a : F q, S q a → C q a →
      ∃ u v : F q, S q u ∧ S q v ∧ J q u v ∧ C q v ∧ E q (a-u)) ∧
    (∀ a b : F (q+1), S (q+1) a → S (q+1) b → J (q+1) a b →
      ((E (q+1) a ∧ C (q+1) b) ∨ (C (q+1) a ∧ E (q+1) b)) →
      ∃ u v : F q, S q u ∧ S q v ∧ J q u v ∧ D q u a ∧ E q v)

private lemma comparison_of_classical (c : ClassicalComparison) : Comparison := by
  intro A q
  obtain ⟨rep,ex⟩ := c A.N A.d A.X A.smooth q
  constructor
  · intro L h
    obtain ⟨a,da,ca,e⟩ := rep L h
    exact ⟨a,da,ca,fun z => e _ z.property.1 z.property.2⟩
  intro a da ca z
  obtain ⟨b,db,e⟩ := ex a da ca (fun w iw hw => z ⟨w,iw,hw⟩)
  exact ⟨b,db,e⟩

private lemma mixed_of_classical (c : ClassicalMixed) : Mixed := by
  intro A q
  cases q with
  | zero => exact c A.N A.d A.X A.smooth 0
  | succ i => exact c A.N A.d A.X A.smooth (i+1)

end Review06.Forms
end


-- Slice
noncomputable section
namespace Review06.SimplexStokes
open OMA.S_wp_hodge_conjecture Review06.Hyper Review06.Forms Set
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
open MeasureTheory
variable {n m q : ℕ}

private def put (i : Fin (q+1)) (s : ℝ) (x : Param q) : Param (q+1) :=
  Fin.insertNth (α:=fun _ => ℝ) i s x

private lemma at_row (i : Fin (q+1)) (s : ℝ) (x : Param q) : put i s x i = s :=
  Fin.insertNth_apply_same (α:=fun _ => ℝ) i s x

private lemma off_row (i : Fin (q+1)) (s : ℝ) (x : Param q) (j : Fin q) :
    put i s x (i.succAbove j) = x j :=
  Fin.insertNth_apply_succAbove (α:=fun _ => ℝ) i s x j

private lemma cont_put (i : Fin (q+1)) :
    Continuous (fun p : ℝ × Param q => put i p.1 p.2) := by
  apply continuous_pi
  intro j
  by_cases e : j = i
  · subst j
    simp only [at_row]
    exact continuous_fst
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq e
  simp only [off_row]
  fun_prop

private def slack (x : Param q) : ℝ := 1 - ∑ i, x i
private def topSide (i : Fin (q+1)) (x : Param q) := put i (slack x) x
private def lowSide (i : Fin (q+1)) (x : Param q) := put i 0 x

private lemma top_cont (i : Fin (q+1)) : Continuous (topSide i) :=
  (cont_put i).comp (show Continuous (fun x : Param q => (slack x,x)) by unfold slack;fun_prop)

private lemma low_cont (i : Fin (q+1)) : Continuous (lowSide i) :=
  (cont_put i).comp (show Continuous (fun x : Param q => ((0:ℝ),x)) by fun_prop)

private lemma slack_pos {x : Param q} (h : x ∈ delta q) : 0 ≤ slack x := sub_nonneg.mpr h.2

private lemma sum_put (i : Fin (q+1)) (s : ℝ) (x : Param q) :
    ∑ j, put i s x j = s + ∑ j, x j := by
  rw [Fin.sum_univ_succAbove _ i,at_row]
  simp only [off_row]

private lemma put_iff (i : Fin (q+1)) (s : ℝ) (x : Param q) :
    put i s x ∈ delta (q+1) ↔ x ∈ delta q ∧ s ∈ Icc 0 (slack x) := by
  constructor
  · rintro ⟨h,g⟩
    rw [sum_put] at g
    have hs : 0 ≤ s := by simpa only [at_row] using h i
    have hx : ∀ j, 0 ≤ x j := fun j => off_row i s x j ▸ h (i.succAbove j)
    exact ⟨⟨hx,by linarith⟩,hs,le_sub_iff_add_le.mpr g⟩
  rintro ⟨⟨h,_⟩,hs,ht⟩
  refine ⟨fun j => ?_,?_⟩
  · by_cases e : j = i
    · subst j
      rwa [at_row]
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq e
    rw [off_row]
    exact h k
  rw [sum_put]
  exact le_sub_iff_add_le.mp ht

/-- Fubini on the standard affine simplex, in any coordinate order. -/
private theorem slice (i : Fin (q+1)) {f : Param (q+1) → ℂ} (hf : Continuous f) :
    (∫ x in delta (q+1), f x) = ∫ t in delta q, ∫ u in (0:ℝ)..slack t, f (put i u t) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q+1) => ℝ) i
  have mp : MeasurePreserving e.symm :=
    MeasurePreserving.symm e (volume_preserving_piFinSuccAbove _ i)
  let H := (delta (q+1)).indicator f
  have hi : Integrable H volume := (integrable_indicator_iff
    (closed_domain _).measurableSet).mpr (hf.continuousOn.integrableOn_compact (compact_domain _))
  have int : Integrable (H ∘ e.symm) (volume.prod volume) :=
    (mp.integrable_comp hi.aestronglyMeasurable).mpr hi
  rw [← integral_indicator (closed_domain _).measurableSet,← mp.integral_comp' H]
  change (∫ p, (H ∘ e.symm) p) = _
  rw [Measure.volume_eq_prod ℝ (Param q),integral_prod_symm _ int,
    ← integral_indicator (closed_domain _).measurableSet]
  apply integral_congr_ae
  filter_upwards with x
  change (∫ u : ℝ, H (put i u x)) = _
  by_cases hx : x ∈ delta q
  · rw [indicator_of_mem hx,intervalIntegral.integral_of_le (slack_pos hx),
      ← integral_Icc_eq_integral_Ioc,← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with u
    simp only [H,Set.indicator,put_iff,hx,true_and]
  rw [indicator_of_notMem hx]
  have zero : (fun u : ℝ => H (put i u x)) = 0 := by
    funext u
    exact indicator_of_notMem (fun h => hx ((put_iff _ _ _).mp h).1) _
  rw [zero]
  exact integral_zero _ _

end Review06.SimplexStokes
end


-- Reflection
noncomputable section
namespace Review06.SimplexStokes
open OMA.S_wp_hodge_conjecture Review06.Hyper Review06.Forms Set
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
open MeasureTheory
variable {n m q : ℕ}

private lemma adjacent_put {r : ℕ} (i : Fin (r+1)) (s t : ℝ) (x : Param r) :
    put i.succ t (put i s x) = put i.castSucc s (put i t x) := by
  funext j
  by_cases e : j = i.succ
  · subst j
    rw [at_row]
    have a := off_row i.castSucc s (put i t x) i
    rwa [Fin.succAbove_castSucc_self,at_row,eq_comm] at a
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq e
  rw [off_row]
  by_cases h : k = i
  · subst k
    rw [Fin.succAbove_succ_self,at_row,at_row]
  have c : i.succ.succAbove k = i.castSucc.succAbove k := by
    rcases lt_or_gt_of_ne h with l|l
    · rw [Fin.succAbove_succ_of_le _ _ l.le,Fin.succAbove_castSucc_of_lt _ _ l]
    rw [Fin.succAbove_succ_of_lt _ _ l,Fin.succAbove_castSucc_of_le _ _ l.le]
  rw [c,off_row]
  obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq h
  rw [off_row,off_row]

private lemma slack_put (i : Fin (q+1)) (u : ℝ) (x : Param q) :
    slack (put i u x) = slack x - u := by
  unfold slack
  rw [sum_put]
  ring

private lemma adjacent_top {r : ℕ} (i : Fin (r+1)) (u : ℝ) (x : Param r) :
    topSide i.succ (put i u x) = topSide i.castSucc (put i (slack x-u) x) := by
  unfold topSide
  rw [slack_put,slack_put,sub_sub_cancel,adjacent_put]

private lemma adjacent_integral {r : ℕ} (i : Fin (r+1)) {f : Param (r+2) → ℂ}
    (hf : Continuous f) :
    (∫ t in delta (r+1), f (topSide i.succ t)) =
      ∫ t in delta (r+1), f (topSide i.castSucc t) := by
  change (∫ t in delta (r+1), (f ∘ topSide i.succ) t) =
    ∫ t in delta (r+1), (f ∘ topSide i.castSucc) t
  rw [slice i (hf.comp (top_cont _)),slice i (hf.comp (top_cont _))]
  apply integral_congr_ae
  filter_upwards with x
  simp_rw [Function.comp_apply,adjacent_top]
  simpa only [sub_self,sub_zero] using intervalIntegral.integral_comp_sub_left
    (a:=0) (b:=slack x) (fun u => f (topSide i.castSucc (put i u x))) (slack x)

private theorem top_integral (i : Fin (q+1)) {f : Param (q+1) → ℂ} (hf : Continuous f) :
    (∫ t in delta q, f (topSide i t)) = ∫ t in delta q, f (topSide 0 t) := by
  cases q with
  | zero =>
    rw [show i = 0 by omega]
  | succ q =>
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (adjacent_integral i hf).trans ih

end Review06.SimplexStokes
end


-- FaceFTC
noncomputable section
namespace Review06.SimplexStokes
open OMA.S_wp_hodge_conjecture Review06.Hyper Review06.Forms Set
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
open MeasureTheory
variable {n m q : ℕ}

private def axis (i : Fin q) : Param q := Pi.single i 1

private lemma put_deriv (i : Fin (q+1)) (x : Param q) (s : ℝ) :
    HasDerivAt (fun u => put i u x) (axis i) s := by
  apply hasDerivAt_pi.mpr
  intro j
  by_cases h : j = i
  · subst j
    simp only [at_row,axis,Pi.single_eq_same]
    exact hasDerivAt_id' _
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
  simp only [off_row,axis,Pi.single_eq_of_ne h]
  exact hasDerivAt_const _ _

private lemma side_integral (i : Fin (q+1)) {f : Param (q+1) → ℂ} (df : ContDiff ℝ ∞ f) :
    (∫ z in delta (q+1), fderiv ℝ f z (axis i)) =
      (∫ x in delta q, f (topSide 0 x)) - ∫ x in delta q, f (lowSide i x) := by
  have C : Continuous (fun z => fderiv ℝ f z (axis i)) :=
    (df.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [slice i C,← top_integral i df.continuous]
  have a := (df.continuous.comp (top_cont i)).continuousOn.integrableOn_compact
    (μ:=volume) (compact_domain q)
  have b := (df.continuous.comp (low_cont i)).continuousOn.integrableOn_compact
    (μ:=volume) (compact_domain q)
  change _ = (∫ x in delta q, (f ∘ topSide i) x) - ∫ x in delta q, (f ∘ lowSide i) x
  rw [← integral_sub a b]
  apply integral_congr_ae
  filter_upwards with x
  have ct : Continuous (fun u => put i u x) := (cont_put i).comp
    (show Continuous (fun u : ℝ => (u,x)) by fun_prop)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun u => f (put i u x))
    (f':=fun u => fderiv ℝ f (put i u x) (axis i))
    (fun u _ => (df.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u (put_deriv i x u))
    ((C.comp ct).intervalIntegrable _ _)

end Review06.SimplexStokes
end


-- FaceSign
noncomputable section
namespace Review06.SimplexStokes
open OMA.S_wp_hodge_conjecture Review06.Hyper Review06.Forms Set
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
open MeasureTheory
variable {n m q : ℕ}

private def adapted (S : Finset (Fin q)) : Fin (q+1) → Param (q+1) :=
  Fin.cons (axis 0) (fun i => if i ∈ S then axis i.succ - axis 0 else axis i.succ)

private lemma adapted_zero (S : Finset (Fin q)) : adapted S 0 = axis 0 :=
  Fin.cons_zero (α:=fun _ => Param (q+1)) _ _

private lemma adapted_succ (S : Finset (Fin q)) (i : Fin q) :
    adapted S i.succ = if i ∈ S then axis i.succ - axis 0 else axis i.succ :=
  Fin.cons_succ (α:=fun _ => Param (q+1)) _ _ _

private lemma adapted_step (S : Finset (Fin q)) {i : Fin q} (h : i ∉ S) :
    adapted (insert i S) = Function.update (adapted S) i.succ (adapted S i.succ - adapted S 0) := by
  funext j
  refine Fin.cases ?_ (fun l => ?_) j
  · rw [Function.update_of_ne (Ne.symm i.succ_ne_zero),adapted_zero,adapted_zero]
  by_cases e : l = i
  · subst l
    rw [Function.update_self,adapted_succ,adapted_succ,adapted_zero,if_pos (Finset.mem_insert_self _ _),
      if_neg h]
  rw [Function.update_of_ne (by simpa using e : l.succ ≠ i.succ),adapted_succ,adapted_succ]
  simp [e]

/-- Subtracting the first column from any of the others leaves an
alternating evaluation unchanged. -/
private lemma adapted_same (w : Param (q+1) [⋀^Fin (q+1)]→L[ℝ] ℂ) (S : Finset (Fin q)) :
    w (adapted S) = w axis := by
  induction S using Finset.induction_on with
  | empty =>
    congr 1
    funext j
    refine Fin.cases (adapted_zero _) (fun i => ?_) j
    rw [adapted_succ,if_neg (Finset.notMem_empty _)]
  | @insert i S hi ih =>
    have z : w (Function.update (adapted S) i.succ (adapted S 0)) = 0 :=
      w.toAlternatingMap.map_update_self _ i.succ_ne_zero
    rw [adapted_step S hi,w.map_update_sub,Function.update_eq_self,z,sub_zero,ih]

private def weight (q : ℕ) : Param q →L[ℝ] ℝ := ∑ i, ContinuousLinearMap.proj i

private lemma weight_axis (i : Fin q) : weight q (axis i) = 1 := by
  simp [weight,axis,Pi.single_apply]

private def edge (i : Fin q) : Param (q+1) := axis i.succ - axis 0

private lemma adapted_off (i : Fin q) : adapted Finset.univ i.succ = edge i := by
  rw [adapted_succ,if_pos (Finset.mem_univ _)]
  rfl

/-- The top face has its barycentric order. The signs come from
alternating the sum-of-coordinates functional with the form. -/
private lemma oriented (w : Param (q+1) [⋀^Fin q]→L[ℝ] ℂ) :
    ∑ i : Fin (q+1), (-1:ℤ)^i.val • w (i.removeNth axis) = w edge := by
  let f := (weight (q+1)).smulRight w
  let W := ContinuousAlternatingMap.alternatizeUncurryFin f
  have h := adapted_same W Finset.univ
  unfold W at h
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply] at h
  have fe (i : Fin (q+1)) : f (axis i) = w := by
    rw [ContinuousLinearMap.smulRight_apply,weight_axis,one_smul]
  simp_rw [fe] at h
  rw [← h,Fin.sum_univ_succ]
  have ze (i : Fin q) : f (adapted Finset.univ i.succ) = 0 := by
    rw [adapted_off,ContinuousLinearMap.smulRight_apply,edge,map_sub,
      weight_axis,weight_axis,sub_self,zero_smul]
  have tail : (0 : Fin (q+1)).removeNth (adapted Finset.univ) = edge := by
    funext i
    rw [Fin.removeNth_apply,Fin.succAbove_zero,adapted_off]
  simp only [adapted_zero,fe,tail,Fin.val_zero,pow_zero,one_smul,ze]
  simp

end Review06.SimplexStokes
end


-- StdStokes
noncomputable section
namespace Review06.SimplexStokes
open OMA.S_wp_hodge_conjecture Review06.Hyper Review06.Forms Set
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
open MeasureTheory
variable {n m q : ℕ}

private abbrev sign (i : Fin q) : ℤ := (-1)^i.val

private lemma signed_integral (f : Fin n → Param m → ℂ) (c : ∀ i, Continuous (f i)) :
    (∫ x in delta m, ∑ i, sign i • f i x) = ∑ i, sign i • ∫ x in delta m, f i x := by
  simp only [zsmul_eq_mul]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  intro i _
  exact (continuous_const.mul (c i)).continuousOn.integrableOn_compact (compact_domain _)

private abbrev VecForm (q : ℕ) := AmbientForm (Param (q+1)) q

private def component (a : VecForm q) (i : Fin (q+1)) (z : Param (q+1)) :=
  a z (i.removeNth axis)

private lemma comp_diff {a : VecForm q} (da : ContDiff ℝ ∞ a) (i : Fin (q+1)) :
    ContDiff ℝ ∞ (component a i) :=
  (ContinuousAlternatingMap.apply ℝ (Param (q+1)) ℂ (i.removeNth axis)).contDiff.comp da

private theorem std_stokes {a : VecForm q} (da : ContDiff ℝ ∞ a) :
    (∫ z in delta (q+1), extDeriv a z axis) =
      (∫ x in delta q, a (topSide 0 x) edge) -
      ∑ i, sign i • ∫ x in delta q, a (lowSide i x) (i.removeNth axis) := by
  let f := component a
  let D := fun i z => fderiv ℝ (f i) z (axis i)
  have c (i) : Continuous (D i) :=
    ((comp_diff da i).continuous_fderiv (by simp)).clm_apply continuous_const
  have e (z) : extDeriv a z axis = ∑ i, sign i • D i z :=
    extDeriv_apply (da.differentiable (by simp) z) axis
  simp_rw [e]
  rw [signed_integral D c]
  have terms (i) : sign i • (∫ z in delta (q+1), D i z) =
      sign i • (∫ x in delta q, f i (topSide 0 x)) -
        sign i • (∫ x in delta q, f i (lowSide i x)) := by
    exact (congrArg (sign i • ·) (side_integral i (comp_diff da i))).trans (smul_sub _ _ _)
  simp_rw [terms]
  rw [Finset.sum_sub_distrib]
  have top : ∑ i, sign i • (∫ x in delta q, f i (topSide 0 x)) =
      (∫ x in delta q, a (topSide 0 x) edge) := by
    rw [← signed_integral (fun i x => f i (topSide 0 x))
      (fun i => (comp_diff da i).continuous.comp (top_cont _))]
    apply integral_congr_ae
    filter_upwards with x
    exact oriented _
  rw [top]
  rfl

end Review06.SimplexStokes
end


-- FaceParam
noncomputable section
namespace Review06.SimplexStokes
open OMA.S_wp_hodge_conjecture Review06.Hyper Review06.Forms Set
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
open MeasureTheory
variable {n m q : ℕ}

private def includeAt (i : Fin (q+1)) : Param q →L[ℝ] Param (q+1) :=
  LinearMap.toContinuousLinearMap (𝕜:=ℝ) {
    toFun := lowSide i
    map_add' := by
      intro x y
      funext j
      by_cases h : j = i
      · subst j
        simp only [lowSide,Pi.add_apply,at_row,add_zero]
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
      simp only [lowSide,Pi.add_apply,off_row]
    map_smul' := by
      intro c x
      funext j
      by_cases h : j = i
      · subst j
        simp only [lowSide,Pi.smul_apply,at_row,smul_zero]
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
      simp only [lowSide,Pi.smul_apply,off_row,RingHom.id_apply] }

private lemma include_axis (i : Fin (q+1)) (j : Fin q) :
    includeAt i (axis j) = axis (i.succAbove j) := by
  change put i 0 (axis j) = _
  funext k
  by_cases h : k = i
  · subst k
    rw [at_row,axis,Pi.single_eq_of_ne (i.ne_succAbove j)]
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h
  rw [off_row]
  simp only [axis,Pi.single_apply,Fin.succAbove_right_inj]

private def tangents (q : ℕ) := includeAt (0 : Fin (q+1)) - (weight q).smulRight (axis 0)

private lemma tangents_apply (j : Fin q) : tangents q (axis j) = edge j := by
  simp only [tangents,sub_apply,ContinuousLinearMap.smulRight_apply,include_axis,
    Fin.succAbove_zero,weight_axis,one_smul,edge]

private lemma top_param : (topSide (0 : Fin (q+1))) = fun x => axis 0 + tangents q x := by
  funext x j
  change put 0 (slack x) x j = _
  simp only [tangents,sub_apply,ContinuousLinearMap.smulRight_apply,Pi.add_apply,
    Pi.sub_apply,Pi.smul_apply]
  change _ = axis 0 j + (put 0 0 x j - (weight q x) • axis 0 j)
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [at_row,at_row,axis,Pi.single_eq_same,smul_eq_mul,mul_one,zero_sub,← sub_eq_add_neg]
    simp [slack,weight]
  have hk := off_row 0 0 x k
  have hs := off_row 0 (slack x) x k
  rw [Fin.succAbove_zero] at hk hs
  rw [hk,hs,axis,Pi.single_eq_of_ne k.succ_ne_zero,smul_zero,sub_zero,zero_add]

private lemma top_smooth (q : ℕ) : ContDiff ℝ ∞ (topSide (0 : Fin (q+1))) := by
  rw [top_param]
  exact contDiff_const.add (tangents q).contDiff

private lemma top_deriv (x : Param q) : fderiv ℝ (topSide (0 : Fin (q+1))) x = tangents q := by
  rw [top_param,fderiv_const_add,(tangents q).fderiv]

private lemma low_smooth (i : Fin (q+1)) : ContDiff ℝ ∞ (lowSide i) := (includeAt i).contDiff

private lemma low_deriv (i : Fin (q+1)) (x : Param q) : fderiv ℝ (lowSide i) x = includeAt i :=
  (includeAt i).fderiv

end Review06.SimplexStokes
end


-- SingularStokes
noncomputable section
namespace Review06.SimplexStokes
open OMA.S_wp_hodge_conjecture Review06.Hyper Review06.Forms Set
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
open MeasureTheory
variable {n m q : ℕ}

open FiniteCycleTemplates.W863SimplexFaces (extension_on_face)
variable {s : Simplex (q+1) (HSpace n)} {g : Param (q+1) → HSpace n}

private def back (g : Param (q+1) → HSpace n) (a : AmbientForm (HSpace n) q) : VecForm q :=
  fun x => (a (g x)).compContinuousLinearMap (fderiv ℝ g x)

private theorem top_period (a : AmbientForm (HSpace n) q) (dg : ContDiff ℝ ∞ g)
    (e : ∀ t : BarySimplex (q+1), g (fun i => t.val i.succ) = s t) :
    simplexPeriod a (simplexFace s 0) = ∫ x in delta q, back g a (topSide 0 x) edge := by
  have he (t : BarySimplex q) : (g ∘ topSide (0:Fin (q+1))) (fun i => t.val i.succ) =
      simplexFace s 0 t := by
    unfold topSide put
    rw [Function.comp_apply,Fin.insertNth_zero']
    exact extension_on_face s g e 0 t
  rw [period_formula _ _ _ (dg.comp (top_smooth _)) he]
  apply integral_congr_ae
  filter_upwards with x
  rw [fderiv_comp _ (dg.differentiable (by simp) _) ((top_smooth _).differentiable (by simp) _),
    top_deriv]
  change a (g (topSide 0 x)) (fun i => fderiv ℝ g (topSide 0 x) (tangents q (axis i))) = _
  simp only [tangents_apply]
  rfl

private theorem low_period (a : AmbientForm (HSpace n) q) (dg : ContDiff ℝ ∞ g)
    (e : ∀ t : BarySimplex (q+1), g (fun i => t.val i.succ) = s t) (i : Fin (q+1)) :
    simplexPeriod a (simplexFace s i.succ) =
      ∫ x in delta q, back g a (lowSide i x) (i.removeNth axis) := by
  have he (t : BarySimplex q) : (g ∘ lowSide i) (fun j => t.val j.succ) = simplexFace s i.succ t :=
    extension_on_face s g e i.succ t
  rw [period_formula _ _ _ (dg.comp (low_smooth _)) he]
  apply integral_congr_ae
  filter_upwards with x
  rw [fderiv_comp _ (dg.differentiable (by simp) _) ((low_smooth _).differentiable (by simp) _),
    low_deriv]
  change a (g (lowSide i x)) (fun j => fderiv ℝ g (lowSide i x) (includeAt i (axis j))) = _
  simp only [include_axis]
  rfl

private theorem singular_stokes {a : AmbientForm (HSpace n) q} (da : ContDiff ℝ ∞ a)
    (hs : IsSmoothSimplex s) :
    simplexPeriod (extDeriv a) s = ∑ i, sign i • simplexPeriod a (simplexFace s i) := by
  obtain ⟨g,dg,e⟩ := hs
  have d := contDiff_infty.mpr dg
  have ds : ContDiff ℝ ∞ (back g a) := back_smooth d da
  have main : simplexPeriod (extDeriv a) s =
      ∫ z in delta (q+1), extDeriv (back g a) z axis := by
    rw [period_formula _ _ _ d e]
    apply integral_congr_ae
    filter_upwards with z
    unfold back
    rw [extDeriv_pullback (da.differentiable (by simp) _) d.contDiffAt (by simp <;> decide)]
    rfl
  rw [Fin.sum_univ_succ,main,std_stokes ds,top_period a d e]
  simp_rw [low_period a d e]
  simp only [sign,Fin.val_zero,pow_zero,one_smul,Fin.val_succ,pow_succ,
    mul_neg_one,neg_smul,Finset.sum_neg_distrib,sub_eq_add_neg]

end Review06.SimplexStokes
end


-- ChainStokes
noncomputable section
namespace Review06.SimplexStokes
open OMA.S_wp_hodge_conjecture Review06.Hyper Review06.Forms Set
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
open MeasureTheory
variable {n m q : ℕ}

private def ρ (a : AmbientForm (HSpace n) q) : Chain q (HSpace n) →ₗ[ℚ] ℂ :=
  Finsupp.linearCombination ℚ (simplexPeriod a)

private lemma rho_val (a : AmbientForm (HSpace n) q) (c : Chain q (HSpace n)) :
    ρ a c = period a c := by
  rw [ρ,Finsupp.linearCombination_apply]
  simp only [Rat.smul_def,period]

private lemma rho_boundary {a : AmbientForm (HSpace n) q} (da : ContDiff ℝ ∞ a)
    {s : Simplex (q+1) (HSpace n)} (hs : IsSmoothSimplex s) :
    ρ a (∑ i : Fin (q+2), Finsupp.single (simplexFace s i) ((-1:ℚ)^i.val)) =
      simplexPeriod (extDeriv a) s := by
  rw [map_sum,singular_stokes da hs]
  apply Finset.sum_congr rfl
  intro i _
  rw [ρ,Finsupp.linearCombination_single]
  simp only [sign,Rat.smul_def,Rat.cast_pow,Rat.cast_neg,Rat.cast_one,zsmul_eq_mul,Int.cast_pow,
    Int.cast_neg,Int.cast_one]

private theorem stokes : Review06.Forms.Stokes := by
  intro n q a da c hc
  rw [← rho_val a,boundary,Finsupp.linearCombination_apply,Finsupp.sum,map_sum]
  unfold period Finsupp.sum
  apply Finset.sum_congr rfl
  intro s hs
  dsimp only
  rw [map_smul,rho_boundary da (hc s (Finsupp.mem_support_iff.mp hs)),Rat.smul_def]

end Review06.SimplexStokes
end


-- ParamAverage
noncomputable section
namespace Review06.Rham
open OMA.S_wp_hodge_conjecture Review06.Hyper Review06.Forms Review06.SimplexStokes Set
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
open Filter MeasureTheory
variable {n m d q : ℕ}

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private def spaceDer (f : ℝ × E → F) (p : ℝ × E) : E →L[ℝ] F :=
  (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ ℝ E)

private lemma smooth_spaceDer {f : ℝ × E → F} (df : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (spaceDer f) :=
  (contDiff_infty_iff_fderiv.mp df).2.clm_comp contDiff_const

private lemma has_spaceDer {f : ℝ × E → F} (df : ContDiff ℝ ∞ f) (t : ℝ) (x : E) :
    HasFDerivAt (fun y => f (t,y)) (spaceDer f (t,x)) x := by
  exact ((df.differentiable (by simp)) (t,x)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right t x)

variable [FiniteDimensional ℝ E]

private def average (f : ℝ × E → F) (x : E) := ∫ t in (0:ℝ)..1, f (t,x)

private lemma has_average {f : ℝ × E → F} (df : ContDiff ℝ ∞ f) (x : E) :
    HasFDerivAt (average f) (average (spaceDer f) x) x := by
  have ds := (smooth_spaceDer df).continuous
  have cf (y : E) : Continuous (fun t => f (t,y)) :=
    df.continuous.comp (continuous_id.prodMk continuous_const)
  have cs : Continuous (fun t => spaceDer f (t,x)) :=
    ds.comp (continuous_id.prodMk continuous_const)
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod (isCompact_closedBall x 1)).exists_bound_of_continuousOn
    (s := Icc (0:ℝ) 1 ×ˢ Metric.closedBall x 1) ds.continuousOn
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F:=fun y t => f (t,y)) (F':=fun y t => spaceDer f (t,y)) (bound:=fun _ => B)
    (Metric.closedBall_mem_nhds x zero_lt_one)
    (.of_forall fun y => (cf y).aestronglyMeasurable)
    ((cf x).intervalIntegrable 0 1) cs.aestronglyMeasurable
    (.of_forall fun t ht y hy => hB (t,y) ⟨?_,hy⟩)
    intervalIntegrable_const (.of_forall fun t _ y _ => has_spaceDer df t y)
  rw [uIoc_of_le zero_le_one] at ht
  exact ⟨ht.1.le,ht.2⟩

private lemma smooth_average_nat (k : ℕ) {f : ℝ × E → F} (df : ContDiff ℝ ∞ f) :
    ContDiff ℝ k (average f) := by
  induction k generalizing F with
  | zero =>
    simpa using (show Continuous (average f) from
      (show Differentiable ℝ (average f) from fun x => (has_average df x).differentiableAt).continuous)
  | succ k ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (has_average df x).differentiableAt,by simp,?_⟩
    have e : fderiv ℝ (average f) = average (spaceDer f) :=
      funext fun x => (has_average df x).fderiv
    rw [e]
    exact ih (smooth_spaceDer df)

private lemma smooth_average {f : ℝ × E → F} (df : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (average f) :=
  contDiff_infty.mpr fun k => smooth_average_nat k df

end Review06.Rham
end


-- TimeSlice
noncomputable section
namespace Review06.Rham
open OMA.S_wp_hodge_conjecture Review06.Hyper Review06.Forms Review06.SimplexStokes Set
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
open Filter MeasureTheory
variable {n m d q : ℕ}

open ContinuousAlternatingMap
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def tangential (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (q : ℕ) :
    ((ℝ × E) [⋀^Fin q]→L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin q]→L[ℝ] ℂ) :=
  compContinuousLinearMapCLM (ContinuousLinearMap.inr ℝ ℝ E)

private def contracted (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (q : ℕ) :
    ((ℝ × E) [⋀^Fin (q+1)]→L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin q]→L[ℝ] ℂ) := by
  let I : ((ℝ × E) [⋀^Fin (q+1)]→L[ℝ] ℂ) →L[ℝ]
      ((ℝ × E) →L[ℝ] (ℝ × E) [⋀^Fin q]→L[ℝ] ℂ) :=
    curryLeftLI.toContinuousLinearMap
  exact (tangential E q).comp
    ((ContinuousLinearMap.apply ℝ ((ℝ × E) [⋀^Fin q]→L[ℝ] ℂ) (1,0)).comp I)

private def timeTuple (v : Fin q → E) : Fin (q+1) → (ℝ × E) :=
  Matrix.vecCons (1,0) (fun i => (0,v i))

private lemma time_lift (a : (ℝ × E) [⋀^Fin (q+1)]→L[ℝ] ℂ) (v : Fin q → E) :
    contracted E q a v = a (timeTuple v) := rfl

omit [NormedSpace ℝ E] in
private lemma time_remove_zero (v : Fin q → E) :
    (0 : Fin (q+1)).removeNth (timeTuple v) = (fun i => (0,v i)) := by
  funext i
  simp [Fin.removeNth,timeTuple]

omit [NormedSpace ℝ E] in
private lemma time_remove_succ (v : Fin (q+1) → E) (i : Fin (q+1)) :
    i.succ.removeNth (timeTuple v) = timeTuple (i.removeNth v) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [Fin.removeNth,timeTuple]
  · simp [Fin.removeNth,timeTuple]

private lemma alternating_time (D : (ℝ × E) →L[ℝ] (ℝ × E) [⋀^Fin (q+1)]→L[ℝ] ℂ)
    (cl : alternatizeUncurryFin D = 0) :
    tangential E (q+1) (D (1,0)) =
      alternatizeUncurryFin ((contracted E q).comp (D.comp (ContinuousLinearMap.inr ℝ ℝ E))) := by
  ext v
  have z := congrArg (fun a : (ℝ × E) [⋀^Fin (q+1+1)]→L[ℝ] ℂ => a (timeTuple v)) cl
  rw [alternatizeUncurryFin_apply,Fin.sum_univ_succ,time_remove_zero] at z
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_succ,pow_succ,mul_neg,mul_one,neg_smul,
    Finset.sum_neg_distrib,time_remove_succ] at z
  rw [alternatizeUncurryFin_apply]
  apply eq_neg_of_add_eq_zero_left at z
  simp only [neg_neg] at z
  exact z

end Review06.Rham
end


-- Cartan
noncomputable section
namespace Review06.Rham
open OMA.S_wp_hodge_conjecture Review06.Hyper Review06.Forms Review06.SimplexStokes Set
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
open Filter MeasureTheory
variable {n m d q : ℕ}

open ContinuousAlternatingMap
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def timePart (b : AmbientForm (ℝ × E) (q+1)) (p : ℝ × E) :=
  contracted E q (b p)

private lemma smooth_timePart {b : AmbientForm (ℝ × E) (q+1)} (db : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (timePart b) := (contracted E q).contDiff.comp db

private lemma time_d (b : AmbientForm (ℝ × E) (q+1)) (db : ContDiff ℝ ∞ b) (p : ℝ × E)
    (cl : extDeriv b p = 0) :
    tangential E (q+1) (fderiv ℝ b p (1,0)) =
      alternatizeUncurryFin (spaceDer (timePart b) p) := by
  have g := (contracted E q).hasFDerivAt.comp p ((db.differentiable (by simp)) p).hasFDerivAt
  have eq : fderiv ℝ (timePart b) p = (contracted E q).comp (fderiv ℝ b p) := g.fderiv
  rw [spaceDer,eq]
  exact alternating_time _ cl

variable [FiniteDimensional ℝ E]

/-- The homotopy formula on a cylinder. Only closedness on one vertical
segment is needed at the indicated point. -/
private theorem cylinder (b : AmbientForm (ℝ × E) (q+1)) (db : ContDiff ℝ ∞ b) (x : E)
    (cl : ∀ t ∈ Icc (0:ℝ) 1, extDeriv b (t,x) = 0) :
    extDeriv (average (timePart b)) x =
      tangential E (q+1) (b (1,x)) - tangential E (q+1) (b (0,x)) := by
  let D := alternatizeUncurryFinCLM ℝ E ℂ (n:=q)
  let V := tangential E (q+1)
  let p := timePart b
  have dp := smooth_timePart db
  have c : Continuous (fun t : ℝ => spaceDer p (t,x)) :=
    (smooth_spaceDer dp).continuous.comp (continuous_id.prodMk continuous_const)
  rw [extDeriv,(has_average dp x).fderiv]
  change D (∫ t in (0:ℝ)..1, spaceDer p (t,x)) = _
  rw [← D.intervalIntegral_comp_comm (c.intervalIntegrable 0 1)]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun t => V (b (t,x))) _
    ((D.continuous.comp c).intervalIntegrable 0 1)
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  change HasDerivAt _ (alternatizeUncurryFin (spaceDer (timePart b) (t,x))) _
  rw [← time_d b db _ (cl t ht)]
  have k := ((db.differentiable (by simp)) (t,x)).hasFDerivAt.comp t
    (hasFDerivAt_prodMk_left (𝕜:=ℝ) t x)
  exact (V.hasFDerivAt.comp t k).hasDerivAt

end Review06.Rham
end


-- RadialLemma
noncomputable section
namespace Review06.Rham
open OMA.S_wp_hodge_conjecture Review06.Hyper Review06.Forms Review06.SimplexStokes Set
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
open Filter MeasureTheory
variable {n m d q : ℕ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def radial (z : E) (p : ℝ × E) := (1-p.1) • z + p.1 • p.2

private lemma smooth_radial (z : E) : ContDiff ℝ ∞ (radial z) := by
  unfold radial
  fun_prop

private def pulled {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (H : B → E) (a : AmbientForm E q) : AmbientForm B q :=
  fun p => (a (H p)).compContinuousLinearMap (fderiv ℝ H p)

private lemma slice_pulled (H : ℝ × E → E) (d : ContDiff ℝ ∞ H) (a : AmbientForm E q)
    (t : ℝ) (x : E) :
    tangential E q (pulled H a (t,x)) = pulled (fun y => H (t,y)) a x := by
  have e := ((d.differentiable (by simp)) (t,x)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right (𝕜:=ℝ) t x)
  have h : fderiv ℝ (fun y => H (t,y)) x =
      (fderiv ℝ H (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ E) := e.fderiv
  rw [pulled,pulled,h]
  rfl

variable [FiniteDimensional ℝ E]

/-- A primitive is defined globally on the ambient vector space. The
homotopy identity is local to the convex set of closedness. -/
private theorem radial_primitive {U : Set E} (cv : Convex ℝ U) {z : E} (iz : z ∈ U)
    {a : AmbientForm E (q+1)} (da : ContDiff ℝ ∞ a) (cl : ∀ x ∈ U, extDeriv a x = 0) :
    ∃ w : AmbientForm E q, ContDiff ℝ ∞ w ∧ ∀ x ∈ U, extDeriv w x = a x := by
  let H := radial z
  have dh := smooth_radial z
  let b := pulled H a
  have db : ContDiff ℝ ∞ b := back_smooth dh da
  refine ⟨average (timePart b),smooth_average (smooth_timePart db),?_⟩
  intro x ix
  have c (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : extDeriv b (t,x) = 0 := by
    have im : H (t,x) ∈ U := cv iz ix (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
    unfold b pulled
    rw [extDeriv_pullback (da.differentiable (by simp) _) dh.contDiffAt (by simp <;> decide),
      cl _ im]
    rfl
  rw [cylinder b db x c]
  unfold b
  rw [slice_pulled H dh,slice_pulled H dh]
  have h₁ : (fun y => H (1,y)) = id := by ext y; simp [H,radial]
  have h₀ : (fun y => H (0,y)) = fun _ => z := by ext y; simp [H,radial]
  rw [h₁,h₀]
  ext v
  simp only [pulled,fderiv_id,id_eq,fderiv_const_apply,ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,Function.comp_def,
    ContinuousLinearMap.id_apply]
  change a x v - a z (fun _ => 0) = a x v
  rw [(a z).map_coord_zero (m:=fun _ => 0) 0 rfl,sub_zero]

end Review06.Rham
end


-- LocalTest
noncomputable section
namespace Review06.Rham
open OMA.S_wp_hodge_conjecture Review06.Hyper Review06.Forms Review06.SimplexStokes Set
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
open Filter MeasureTheory
variable {n m d q : ℕ}

variable {U V : Set (HSpace n)}

private lemma local_sub {c : Chain q (HSpace n)} (s : U ⊆ V) (hc : c ∈ smoothChains U q) :
    c ∈ smoothChains V q := by
  obtain ⟨i,d⟩ := (show ChainIn U c ∧ IsSmoothChain c from hc)
  exact ⟨fun t ht u => s (i t ht u),d⟩

private lemma local_bound {c : Chain (q+1) (HSpace n)} (hc : c ∈ smoothChains U (q+1)) :
    boundary q c ∈ smoothChains U q := boundary_sm ⟨_,hc⟩

private lemma local_stokes {a : AmbientForm (HSpace n) q} (da : Smooth a)
    {c : Chain (q+1) (HSpace n)} (hc : c ∈ smoothChains U (q+1)) :
    ρ (extDeriv a) c = ρ a (boundary q c) := by
  rw [rho_val,rho_val]
  exact stokes n q a da c (show ChainIn U c ∧ IsSmoothChain c from hc).2

private lemma rho_add {a b : AmbientForm (HSpace n) q} (da : Smooth a) (db : Smooth b)
    (c : Chain q (HSpace n)) : ρ (a+b) c = ρ a c + ρ b c := by
  simp only [rho_val,period_add da db]

private lemma rho_sub {a b : AmbientForm (HSpace n) q} (da : Smooth a) (db : Smooth b)
    (c : Chain q (HSpace n)) : ρ (a-b) c = ρ a c - ρ b c := by
  have e : ρ (-b) c = -ρ b c := by
    have h := rho_add (a:=-b) db.neg db c
    rw [neg_add_cancel,rho_val,period_zero] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  rw [sub_eq_add_neg,rho_add (b:=-b) da db.neg,e,sub_eq_add_neg]

private lemma vanish_integral {a : AmbientForm (HSpace n) q}
    (test : ∀ c ∈ smoothChains U q, ρ a c = 0) {G : Param q → HSpace n}
    (dG : ContDiff ℝ ∞ G) (inside : ∀ t ∈ delta q, G t ∈ U) :
    (∫ t in delta q, integrand a G t) = 0 := by
  let s : Simplex q (HSpace n) := ⟨fun u => G (fun i => u.val i.succ),
    dG.continuous.comp (continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val)⟩
  have hs : IsSmoothSimplex s := ⟨G,contDiff_infty.mp dG,fun _ => rfl⟩
  have ins (u) : s u ∈ U := by
    apply inside
    refine ⟨fun i => u.property.1 _,?_⟩
    have total := u.property.2
    rw [Fin.sum_univ_succ] at total
    exact le_of_le_of_eq (le_add_of_nonneg_left (u.property.1 0)) total
  have z := test _ (single_sm ins hs 1)
  rw [rho_val] at z
  have zz : simplexPeriod a s = 0 := by simpa [period] using z
  exact (period_formula _ _ _ dG (fun _ => rfl)).symm.trans zz

private theorem test_origin {a : AmbientForm (HSpace n) q} (da : Smooth a)
    (test : ∀ c ∈ smoothChains U q, ρ a c = 0) {G : Param q → HSpace n}
    (dG : ContDiff ℝ ∞ G) (near : ∀ᶠ y in 𝓝 0, G y ∈ U) :
    integrand a G 0 = 0 := by
  apply integral_shrinks _ (integrand_cont da dG)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (delta_shrinks near)] with r nr ir
  have nz : r ≠ 0 := nr
  have d : ContDiff ℝ ∞ (fun t => G (r • t)) := dG.comp (r • ContinuousLinearMap.id ℝ (Param q)).contDiff
  have z := vanish_integral test d ir
  simp_rw [integrand_scale a dG] at z
  rw [integral_smul] at z
  exact (smul_eq_zero.mp z).resolve_left (pow_ne_zero _ nz)

private theorem from_local_tests {a : AmbientForm (HSpace n) q} (da : Smooth a) (op : IsOpen U)
    (test : ∀ c ∈ smoothChains U q, ρ a c = 0) :
    ∀ x ∈ U, a x = 0 := by
  intro x ix
  ext v
  let L := ((Pi.basisFun ℝ (Fin q)).constr ℝ v).toContinuousLinearMap
  let G := fun t => x + L t
  have e : G 0 = x := by simp [G]
  have dg : ContDiff ℝ ∞ G := contDiff_const.add L.contDiff
  have near := dg.continuous.continuousAt (x:=0) |>.preimage_mem_nhds
    (op.mem_nhds (e.symm ▸ ix : G 0 ∈ U))
  have h := test_origin da test dg near
  have on_axis (i : Fin q) : L (Pi.single i (1:ℝ)) = v i := by
    rw [← Pi.basisFun_apply]
    exact (Pi.basisFun ℝ (Fin q)).constr_basis ℝ v i
  have d : fderiv ℝ G 0 = L := by rw [show G = (fun t => x + L t) from rfl,
    fderiv_const_add,L.fderiv]
  unfold integrand at h
  rw [e,d] at h
  simp only [on_axis] at h
  exact h

end Review06.Rham
end


-- LocalComparison
noncomputable section
namespace Review06.Rham
open OMA.S_wp_hodge_conjecture Review06.Hyper Review06.Forms Review06.SimplexStokes Set
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
open Filter MeasureTheory
variable {n m d q : ℕ}

open FiniteCycleTemplates.W863SingularHomology (isCycle_boundary boundary_boundary)
variable {U V : Set (HSpace n)}

private lemma diff_d {a : AmbientForm (HSpace n) q} (da : Smooth a) : Smooth (extDeriv a) :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (HSpace n) ℂ
    (n:=q)).contDiff.comp (da.fderiv_right (by simp))

private lemma local_detect {a b : AmbientForm (HSpace n) q} (da : Smooth a) (db : Smooth b)
    (op : IsOpen U) (eq : ∀ c ∈ smoothChains U q, ρ a c = ρ b c) : EqOn a b U := by
  have z : ∀ c ∈ smoothChains U q, ρ (a-b) c = 0 := by
    intro c hc
    rw [rho_sub da db,eq _ hc,sub_self]
  intro x ix
  exact sub_eq_zero.mp (from_local_tests (a:=a-b) (da.sub db) op z x ix)

private lemma rho_eq {a b : AmbientForm (HSpace n) q} (eq : EqOn a b U)
    {c : Chain q (HSpace n)} (hc : c ∈ smoothChains U q) : ρ a c = ρ b c := by
  rw [rho_val,rho_val]
  unfold period Finsupp.sum
  apply Finset.sum_congr rfl
  intro s hs
  have ne := Finsupp.mem_support_iff.mp hs
  have h : ChainIn U c ∧ IsSmoothChain c := hc
  obtain ⟨g,dg,e⟩ := h.2 s ne
  dsimp only
  congr 1
  rw [period_formula a s g (contDiff_infty.mpr dg) e,
    period_formula b s g (contDiff_infty.mpr dg) e]
  apply integral_congr_ae
  filter_upwards [inside_ae] with u hu
  have iu := interior_subset hu
  let t : BarySimplex q :=
    ⟨Fin.cons (1 - ∑ i, u i) u, fun i => Fin.cases (sub_nonneg.mpr iu.2)
      (fun i => iu.1 i) i, by
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        exact sub_add_cancel _ _⟩
  have he : (fun i => t.val i.succ) = u := by
    funext i
    exact Fin.cons_succ (α := fun _ : Fin (q+1) => ℝ) (1 - ∑ b, u b) u i
  have ht := h.1 s ne t
  rw [← e,he] at ht
  rw [eq ht]

private abbrev Probe (n q : ℕ) := Chain q (HSpace n) →ₗ[ℚ] ℂ

private def BoundaryTest (U : Set (HSpace n)) (a : AmbientForm (HSpace n) (q+1))
    (B : Probe n q) : Prop :=
  ∀ c ∈ smoothChains U (q+1), ρ a c = B (boundary q c)

private def Realizes (U : Set (HSpace n)) (B : Probe n q) (w : AmbientForm (HSpace n) q) : Prop :=
  ∀ c ∈ smoothChains U q, IsCycle c → B c = ρ w c

variable {a : AmbientForm (HSpace n) (q+1)} {B : Probe n q} {w : AmbientForm (HSpace n) q}

private lemma BoundaryTest.subset (h : BoundaryTest U a B) (s : V ⊆ U) : BoundaryTest V a B :=
  fun _ hc => h _ (local_sub s hc)

private lemma Realizes.subset (h : Realizes U B w) (s : V ⊆ U) : Realizes V B w :=
  fun _ hc z => h _ (local_sub s hc) z

private lemma BoundaryTest.closed (h : BoundaryTest U a B) (op : IsOpen U) (da : Smooth a) :
    ∀ x ∈ U, extDeriv a x = 0 := by
  apply from_local_tests (a:=extDeriv a) (diff_d da) op
  intro c hc
  rw [local_stokes da hc,h _ (local_bound hc),boundary_boundary,map_zero]

private lemma Realizes.deriv (r : Realizes U B w) (h : BoundaryTest U a B)
    (op : IsOpen U) (da : Smooth a) (dw : Smooth w) :
    EqOn (extDeriv w) a U := by
  apply local_detect (diff_d dw) da op
  intro c hc
  rw [local_stokes dw hc,h _ hc,r _ (local_bound hc) (isCycle_boundary _ _)]

end Review06.Rham
end


-- LocalLinear
noncomputable section
namespace Review06.Rham
open OMA.S_wp_hodge_conjecture Review06.Hyper Review06.Forms Review06.SimplexStokes Set
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
open Filter MeasureTheory
variable {n m d q : ℕ}

variable {U V : Set (HSpace n)}

private lemma factor_probe {D E : Type} [AddCommGroup D] [Module ℚ D] [AddCommGroup E] [Module ℚ E]
    (f : D →ₗ[ℚ] E) (g : D →ₗ[ℚ] ℂ) (h : ∀ x, f x = 0 → g x = 0) :
    ∃ l : E →ₗ[ℚ] ℂ, ∀ x, g x = l (f x) := by
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨l,hl⟩ := (g.comp s).exists_extend
  refine ⟨l,fun x => ?_⟩
  have e : f (s (f.rangeRestrict x)) = f x :=
    congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict x))
  have k := h (x - s (f.rangeRestrict x)) (by rw [map_sub,e,sub_self])
  rw [map_sub] at k
  exact (sub_eq_zero.mp k).trans (LinearMap.congr_fun hl (f.rangeRestrict x)).symm

private lemma exact_probe (B : Probe n (q+1)) (h : ∀ c ∈ smoothChains U (q+1), IsCycle c → B c = 0) :
    ∃ C : Probe n q, ∀ c ∈ smoothChains U (q+1), B c = C (boundary q c) := by
  let S := smoothChains U (q+1)
  obtain ⟨C,hC⟩ := factor_probe ((boundary q).comp S.subtype) (B.comp S.subtype)
    (fun x e => h x.val x.property e)
  exact ⟨C,fun c hc => hC ⟨c,hc⟩⟩

private lemma Realizes.primitive {B : Probe n (q+1)} {w : AmbientForm (HSpace n) (q+1)}
    (r : Realizes U B w) : ∃ C : Probe n q, ∀ c ∈ smoothChains U (q+1),
      B c - ρ w c = C (boundary q c) :=
  exact_probe (B-ρ w) (fun c hc z => sub_eq_zero.mpr (r c hc z))

/-- A neighborhood solution. The form itself is global so that its
exterior derivative and its periods keep their original meaning. -/
private def Found (U K : Set (HSpace n)) (B : Probe n q) : Prop :=
  ∃ (V : Set (HSpace n)) (w : AmbientForm (HSpace n) q),
    IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ Smooth w ∧ Realizes V B w

private def CompactComparison (n q : ℕ) : Prop :=
  ∀ (U K : Set (HSpace n)), IsOpen U → IsCompact K → K ⊆ U →
    ∀ (a : AmbientForm (HSpace n) (q+1)) (B : Probe n q), Smooth a →
    BoundaryTest U a B → Found U K B

end Review06.Rham
end


-- ConvexPrism
noncomputable section
namespace Review06.Rham
open OMA.S_wp_hodge_conjecture Review06.Hyper Review06.Forms Review06.SimplexStokes Set
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
open Filter MeasureTheory
variable {n m d q : ℕ}

open CategoryTheory
open FiniteCycleTemplates.W863PrismCoordinates
open FiniteCycleTemplates.W863NaturalCylinder
open FiniteCycleTemplates.W863PrismTransport
open FiniteCycleTemplates.W863PrismSupport
open Review06.Tagged Review06.Cover
variable {U : Set (HSpace n)}

private def collapse (z : HSpace n) : Transform (HSpace n) where
  obj _ := ContinuousMap.const _ z
  map_obj _ _ := rfl

private lemma constant_smooth (q : ℕ) (z : HSpace n) : IsSmoothSimplex (fixSimplex q z) :=
  ⟨fun _ => z,fun _ => contDiff_const,fun _ => rfl⟩

private lemma blend_mem (cv : Convex ℝ U) {x y : HSpace n} (ix : x ∈ U) (iy : y ∈ U)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : blend t x y ∈ U := by
  have e : blend t x y = (1-t) • x + t • y := by
    rw [blend,sub_smul,one_smul,smul_sub]
    abel
  rw [e]
  exact cv ix iy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

private theorem contract_cycle (cv : Convex ℝ U) {z : HSpace n} (iz : z ∈ U)
    {c : Chain q (HSpace n)} (ic : c ∈ smoothChains U q) (zc : IsCycle c) :
    ∃ b ∈ smoothChains U (q+1), boundary q b = c - pushChain (ContinuousMap.const _ z) c := by
  let R : C(HSpace n,HSpace n) := ContinuousMap.id _
  let A := collapse z
  let H := homotopy A R R.continuous
  have cc : ChainIn U c ∧ IsSmoothChain c := ic
  refine ⟨prism H q c,?_,?_⟩
  · apply prism_mem
    intro s hs i
    have nz := Finsupp.mem_support_iff.mp hs
    unfold H
    rw [piece_eq]
    apply single_sm
    · intro u
      let t := _root_.stdSimplex.map (temporal i) u
      exact blend_mem cv (cc.1 s nz (_root_.stdSimplex.map (spatial i) u)) iz
        (t:=t.val 1) ⟨t.property.1 1,_root_.stdSimplex.le_one t 1⟩
    · exact smooth_simplex R contDiff_id s (A.obj s) (cc.2 s nz) (constant_smooth _ z) _ _
  rw [boundary_on_cycle H c zc]
  congr 1
  · change endpoint _ q c = (LinearMap.id (R:=ℚ)) c
    apply agree_on_support
    intro s _
    rw [endpoint_single,zero_simplex A R]
    rfl
  · apply agree_on_support
    intro s _
    rw [endpoint_single,one_simplex A R,pushChain_single]
    rfl

private theorem convex_bounds (cv : Convex ℝ U) {z : HSpace n} (iz : z ∈ U)
    {c : Chain (q+1) (HSpace n)} (ic : c ∈ smoothChains U (q+1)) (zc : IsCycle c) :
    ∃ b ∈ smoothChains U (q+1+1), boundary (q+1) b = c := by
  obtain ⟨b,ib,e⟩ := contract_cycle cv iz ic zc
  have ik : constantCone z (q+1) c ∈ smoothChains U (q+1+1) := by
    rw [sum_on_support]
    apply Submodule.sum_mem
    intro s _
    rw [cone_atom]
    exact single_sm (fun _ => iz) (constant_smooth _ z) _
  refine ⟨_,(smoothChains U _).add_mem ib ik,?_⟩
  have h := constantCone_bd z c
  change boundary q c = 0 at zc
  rw [zc,map_zero,add_zero] at h
  rw [map_add,e,h,sub_add_cancel]

end Review06.Rham
end


-- AtPoint
noncomputable section
namespace Review06.Rham
open OMA.S_wp_hodge_conjecture Review06.Hyper Review06.Forms Review06.SimplexStokes Set
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
open Filter MeasureTheory
variable {n m d q : ℕ}

open Review06.Tagged Review06.Cover
variable {U : Set (HSpace n)}

private def pointValue (n : ℕ) (w : ℂ) : AmbientForm (HSpace n) 0 :=
  fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ (HSpace n) (Fin 0)
    ((volume.real (delta 0))⁻¹ • w)

private lemma period_pointValue (w : ℂ) (s : Simplex 0 (HSpace n)) :
    simplexPeriod (pointValue n w) s = w := by
  change (∫ _ in delta 0, (volume.real (delta 0))⁻¹ • w) = w
  rw [setIntegral_const,smul_smul,mul_inv_cancel₀ (delta_measure 0),one_smul]

private lemma constant_difference (B : Probe n 0) (z : HSpace n) :
    ∃ a : AmbientForm (HSpace n) 0, Smooth a ∧ ∀ c,
      ρ a c = B (pushChain (ContinuousMap.const _ z) c) := by
  let w := B (Finsupp.single (fixSimplex 0 z) 1)
  refine ⟨pointValue n w,contDiff_const,fun c => ?_⟩
  change ρ _ c = (B.comp (pushChain (ContinuousMap.const _ z))) c
  apply FiniteCycleTemplates.W863PrismSupport.agree_on_support
  intro s _
  rw [LinearMap.comp_apply,pushChain_single,ρ,Finsupp.linearCombination_single,period_pointValue]
  change (c s) • B (Finsupp.single (fixSimplex 0 z) 1) =
    B (Finsupp.single (fixSimplex 0 z) (c s))
  rw [← map_smul,Finsupp.smul_single,smul_eq_mul,mul_one]

private lemma zero_representation (cv : Convex ℝ U) {z : HSpace n} (iz : z ∈ U)
    {a : AmbientForm (HSpace n) 1} {B : Probe n 0} (h : BoundaryTest U a B)
    {u : AmbientForm (HSpace n) 0} (du : Smooth u) (e : EqOn (extDeriv u) a U) :
    ∃ w : AmbientForm (HSpace n) 0, Smooth w ∧ Realizes U B w := by
  obtain ⟨v,dv,hv⟩ := constant_difference (B-ρ u) z
  refine ⟨u+v,du.add dv,?_⟩
  intro c ic zc
  obtain ⟨b,ib,eb⟩ := contract_cycle cv iz ic zc
  have t := rho_eq e ib
  rw [local_stokes du ib,h _ ib,eb,map_sub,map_sub] at t
  rw [rho_add du dv,hv,LinearMap.sub_apply]
  linear_combination -t

end Review06.Rham
end


-- OnConvex
noncomputable section
namespace Review06.Rham
open OMA.S_wp_hodge_conjecture Review06.Hyper Review06.Forms Review06.SimplexStokes Set
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
open Filter MeasureTheory
variable {n m d q : ℕ}

variable {U : Set (HSpace n)}

private theorem on_convex (op : IsOpen U) (cv : Convex ℝ U) {z : HSpace n} (iz : z ∈ U)
    {a : AmbientForm (HSpace n) (q+1)} {B : Probe n q} (da : Smooth a) (h : BoundaryTest U a B) :
    ∃ w : AmbientForm (HSpace n) q, Smooth w ∧ Realizes U B w := by
  obtain ⟨u,du,e⟩ := radial_primitive cv iz (a:=a) da (h.closed op da)
  have eq : EqOn (extDeriv u) a U := fun _ ix => e _ ix
  cases q with
  | zero => exact zero_representation cv iz h du eq
  | succ q =>
    refine ⟨u,du,?_⟩
    intro c ic zc
    obtain ⟨b,ib,rfl⟩ := convex_bounds cv iz ic zc
    rw [← h _ ib,← local_stokes du ib,rho_eq eq ib]

private lemma found_ball {x : HSpace n} {r : ℝ} (pos : 0 < r) (inside : Metric.ball x r ⊆ U)
    {K : Set (HSpace n)} (cover : K ⊆ Metric.ball x r)
    {a : AmbientForm (HSpace n) (q+1)} {B : Probe n q} (da : Smooth a) (h : BoundaryTest U a B) :
    Found U K B := by
  obtain ⟨w,dw,e⟩ := on_convex Metric.isOpen_ball (convex_ball x r) (Metric.mem_ball_self pos)
    da (h.subset inside)
  exact ⟨_,w,Metric.isOpen_ball,cover,inside,dw,e⟩

end Review06.Rham
end


-- GlueForms
noncomputable section
namespace Review06.Rham
open OMA.S_wp_hodge_conjecture Review06.Hyper Review06.Forms Review06.SimplexStokes Set
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
open Filter MeasureTheory
variable {n m d q : ℕ}

open scoped Manifold
variable {U V W K L : Set (HSpace n)}

private lemma split_closed {P Q : Set (HSpace n)} (cp : IsCompact P) (cq : IsCompact Q)
    (d : Disjoint P Q) :
    ∃ (A B : Set (HSpace n)) (f : HSpace n → ℝ),
      IsOpen A ∧ IsOpen B ∧ P ⊆ A ∧ Q ⊆ B ∧ Disjoint A B ∧
      ContDiff ℝ ∞ f ∧ EqOn f 1 A ∧ EqOn f 0 B := by
  obtain ⟨A,oa,pa,aq⟩ := cp.exists_isOpen_closure_subset
    (cq.isClosed.isOpen_compl.mem_nhdsSet.mpr d.subset_compl_right)
  have s : Q ⊆ (closure A)ᶜ := fun _ y z => aq z y
  obtain ⟨B,ob,qb,ba⟩ := cq.exists_isOpen_closure_subset
    (isClosed_closure.isOpen_compl.mem_nhdsSet.mpr s)
  have dis : Disjoint (closure B) (closure A) := disjoint_left.mpr (fun _ h => ba h)
  obtain ⟨f,df,_,hf,hf'⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed
    (n:=⊤) 𝓘(ℝ,HSpace n) isClosed_closure isClosed_closure dis
  exact ⟨A,B,f,oa,ob,pa,qb,dis.symm.mono subset_closure subset_closure,
    contMDiff_iff_contDiff.mp df,fun x h => (hf' x).mp (subset_closure h),
    fun x h => (hf x).mp (subset_closure h)⟩

private theorem glue_forms (ck : IsCompact K) (cl : IsCompact L)
    (ou : IsOpen U) (ov : IsOpen V) (ku : K ⊆ U) (lv : L ⊆ V)
    (ow : IsOpen W) (kl : K ∩ L ⊆ W)
    {u v : AmbientForm (HSpace n) q} (du : Smooth u) (dv : Smooth v)
    (e : EqOn u v W) :
    ∃ (A B : Set (HSpace n)) (w : AmbientForm (HSpace n) q),
      IsOpen A ∧ IsOpen B ∧ K ⊆ A ∧ L ⊆ B ∧ A ⊆ U ∧ B ⊆ V ∧ A ∩ B ⊆ W ∧
      Smooth w ∧ EqOn w u A ∧ EqOn w v B := by
  have d : Disjoint (K \ W) (L \ W) :=
    disjoint_left.mpr fun _ a b => a.2 (kl ⟨a.1,b.1⟩)
  obtain ⟨A,B,f,oa,ob,ka,lb,dis,df,one,zero⟩ := split_closed (ck.diff ow) (cl.diff ow) d
  let w := fun x => f x • (u x - v x) + v x
  refine ⟨U ∩ (A ∪ W),V ∩ (B ∪ W),w,ou.inter (oa.union ow),ov.inter (ob.union ow),
    ?_,?_,inter_subset_left,inter_subset_left,?_,(df.smul (du.sub dv)).add dv,?_,?_⟩
  · intro x ix
    exact ⟨ku ix,or_iff_not_imp_right.mpr (fun h => ka ⟨ix,h⟩)⟩
  · intro x ix
    exact ⟨lv ix,or_iff_not_imp_right.mpr (fun h => lb ⟨ix,h⟩)⟩
  · rintro x ⟨⟨_,a|h⟩,⟨_,b|k⟩⟩
    · exact (disjoint_left.mp dis a b).elim
    all_goals assumption
  · rintro x ⟨_,a|h⟩
    · simp [w,one a]
    · simp [w,e h]
  · rintro x ⟨_,b|h⟩
    · have hx : f x = 0 := zero b
      ext t
      simp only [w,ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,
        hx,zero_smul,zero_add]
    · simp [w,e h]

end Review06.Rham
end


-- SmoothSubdiv
noncomputable section
namespace Review06.Rham
open OMA.S_wp_hodge_conjecture Review06.Hyper Review06.Forms Review06.SimplexStokes Set
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
open Filter MeasureTheory
variable {n m d q : ℕ}

open FiniteCycleTemplates.W863AffineWords
open FiniteCycleTemplates.W863WordRealization
open FiniteCycleTemplates.W863RegisteredSubdivision
open FiniteCycleTemplates.W863SmallChains
open FiniteCycleTemplates.W863PrismSupport (sum_on_support)
open scoped Function
variable {U V : Set (HSpace n)} {j : ℕ}

private lemma smooth_word {s : Simplex q (HSpace n)} (hs : IsSmoothSimplex s)
    (v : Fin (j+1) → BarySimplex q) : IsSmoothSimplex (evaluate s v) := by
  obtain ⟨g,hg,e⟩ := hs
  let F := fun t : Param j => fun i : Fin q =>
    ∑ a : Fin (j+1), augment t a * (v a).val i.succ
  refine ⟨g ∘ F,fun r => (hg r).comp ?_,fun t => ?_⟩
  · exact contDiff_pi.mpr fun i => ContDiff.sum fun a _ =>
      ((contDiff_apply ℝ ℝ a).comp (augment_smooth r)).mul contDiff_const
  · have k : F (fun i => t.val i.succ) = fun i => (mix v t).val i.succ := by
      funext i
      simp only [F,augment_recovers,mix_val_apply]
    rw [Function.comp_apply,k,e]
    rfl

private lemma word_lift {c : Chain q (HSpace n)} (hc : c ∈ smoothChains U q)
    (T : (Fin (j+1) → BarySimplex q) →₀ ℚ) :
    lift q j T c ∈ smoothChains U j := by
  have h : ChainIn U c ∧ IsSmoothChain c := hc
  rw [sum_on_support]
  apply Submodule.sum_mem
  intro s hs
  have nz := Finsupp.mem_support_iff.mp hs
  rw [lift_single]
  apply Submodule.smul_mem
  rw [← Finsupp.sum_single T]
  rw [Finsupp.sum,map_sum]
  apply Submodule.sum_mem
  intro v _
  rw [realize_single]
  exact single_sm (s:=evaluate s v) (fun t => h.1 s nz (mix v t)) (smooth_word (h.2 s nz) v) _

private theorem smooth_iterate {c : Chain q (HSpace n)} (hc : c ∈ smoothChains U q)
    (zc : IsCycle c) (N : ℕ) :
    (subdivision q)^[N] c ∈ smoothChains U q ∧
    ∃ b ∈ smoothChains U (q+1), boundary q b = c - (subdivision q)^[N] c := by
  induction N with
  | zero => exact ⟨hc,0,Submodule.zero_mem _,by simp⟩
  | succ N ih =>
    obtain ⟨id,b,ib,e⟩ := ih
    let d := (subdivision q)^[N] c
    have ic : correction q d ∈ smoothChains U (q+1) := word_lift id _
    have is : subdivision q d ∈ smoothChains U q := word_lift id _
    rw [Function.iterate_succ_apply']
    refine ⟨is,b + correction q d,Submodule.add_mem _ ib ic,?_⟩
    rw [map_add,e,boundary_correction_cycle d (iterate_cycle N c zc)]
    change c-d + (d-subdivision q d) = c-subdivision q d
    abel

end Review06.Rham
end


-- SplitCycle
noncomputable section
namespace Review06.Rham
open OMA.S_wp_hodge_conjecture Review06.Hyper Review06.Forms Review06.SimplexStokes Set
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
open Filter MeasureTheory
variable {n m d q : ℕ}

open FiniteCycleTemplates.W863RegisteredSubdivision
open FiniteCycleTemplates.W863SmallChains
open scoped Function
variable {U V : Set (HSpace n)}

/-- Barycentric subdivision is realized by affine words. Both the
small cycle and the homology between the two cycles are smooth. -/
private theorem split_cycle (ou : IsOpen U) (ov : IsOpen V)
    {c : Chain q (HSpace n)} (ic : c ∈ smoothChains (U ∪ V) q) (zc : IsCycle c) :
    ∃ a ∈ smoothChains U q, ∃ b ∈ smoothChains V q, IsCycle (a+b) ∧
      ∃ r ∈ smoothChains (U ∪ V) (q+1), boundary q r = c - (a+b) := by
  let F : Bool → Set (HSpace n) := fun i => if i then U else V
  have op : ∀ i, IsOpen (F i) := by rintro (_|_);exact ov;exact ou
  have inc : ChainIn (U ∪ V) c ∧ IsSmoothChain c := ic
  have cover : ∀ s ∈ c.support, ∀ x, ∃ i, s x ∈ F i := by
    intro s hs x
    rcases inc.1 s (Finsupp.mem_support_iff.mp hs) x with h|h
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩
  obtain ⟨N,tiny⟩ := eventually_subordinate c F op cover
  let d := (subdivision q)^[N] c
  obtain ⟨hd,r,ir,e⟩ := smooth_iterate ic zc N
  have h : ChainIn (U ∪ V) d ∧ IsSmoothChain d := hd
  have sm := (mem_small F d).mp (tiny N le_rfl)
  have sum : d ∈ smoothChains U q ⊔ smoothChains V q := by
    rw [← Finsupp.sum_single d]
    apply Submodule.sum_mem
    intro s hs
    have ds := h.2 s (Finsupp.mem_support_iff.mp hs)
    rcases sm s hs with ⟨_|_,i⟩
    · exact Submodule.mem_sup_right (single_sm i ds _)
    · exact Submodule.mem_sup_left (single_sm i ds _)
  obtain ⟨a,ia,b,ib,eab⟩ := Submodule.mem_sup.mp sum
  refine ⟨a,ia,b,ib,?_,r,ir,?_⟩
  · rw [eab]
    exact iterate_cycle N c zc
  · rw [eab]
    exact e

private theorem by_halves (ou : IsOpen U) (ov : IsOpen V)
    {a : AmbientForm (HSpace n) (q+1)} {w : AmbientForm (HSpace n) q} {B : Probe n q}
    (da : Smooth a) (dw : Smooth w) (h : BoundaryTest (U ∪ V) a B)
    (local_eq : ∀ u ∈ smoothChains U q, ∀ v ∈ smoothChains V q, IsCycle (u+v) →
      B (u+v) = ρ w (u+v)) : Realizes (U ∪ V) B w := by
  have ru : Realizes U B w := by
    intro u hu zu
    simpa using local_eq u hu 0 (Submodule.zero_mem _) (by rwa [add_zero])
  have rv : Realizes V B w := by
    intro v hv zv
    simpa using local_eq 0 (Submodule.zero_mem _) v hv (by rwa [zero_add])
  have e : EqOn (extDeriv w) a (U ∪ V) :=
    (ru.deriv (h.subset subset_union_left) ou da dw).union
      (rv.deriv (h.subset subset_union_right) ov da dw)
  intro c ic zc
  obtain ⟨u,iu,v,iv,z,b,ib,eb⟩ := split_cycle ou ov ic zc
  have t := rho_eq e ib
  rw [local_stokes dw ib,h _ ib,eb,map_sub,map_sub,local_eq _ iu _ iv z] at t
  exact (sub_left_inj.mp t).symm

end Review06.Rham
end


-- GlueZero
noncomputable section
namespace Review06.Rham
open OMA.S_wp_hodge_conjecture Review06.Hyper Review06.Forms Review06.SimplexStokes Set
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
open Filter MeasureTheory
variable {n m d q : ℕ}

variable {T K L : Set (HSpace n)}

private theorem found_union_zero (ck : IsCompact K) (cl : IsCompact L)
    {a : AmbientForm (HSpace n) 1} {B : Probe n 0} (da : Smooth a) (h : BoundaryTest T a B)
    (f : Found T K B) (g : Found T L B) : Found T (K ∪ L) B := by
  obtain ⟨U,u,ou,ku,ut,du,ru⟩ := f
  obtain ⟨V,v,ov,lv,vt,dv,rv⟩ := g
  have e : EqOn u v (U ∩ V) := by
    apply local_detect du dv (ou.inter ov)
    intro c hc
    rw [← ru c (local_sub inter_subset_left hc) (by trivial),
      ← rv c (local_sub inter_subset_right hc) (by trivial)]
  obtain ⟨P,Q,w,op,oq,kp,lq,pu,qv,_,dw,wu,wv⟩ :=
    glue_forms ck cl ou ov ku lv (ou.inter ov) (inter_subset_inter ku lv) du dv e
  have s := union_subset (pu.trans ut) (qv.trans vt)
  refine ⟨P ∪ Q,w,op.union oq,union_subset_union kp lq,s,dw,
    by_halves op oq da dw (h.subset s) ?_⟩
  intro c ic d id _
  rw [map_add,map_add,rho_eq wu ic,rho_eq wv id,ru c (local_sub pu ic) (by trivial),
    rv d (local_sub qv id) (by trivial)]

private theorem overlap_cycle {P Q W : Set (HSpace n)} (pq : P ∩ Q ⊆ W)
    {c d : Chain (q+1) (HSpace n)} (ic : c ∈ smoothChains P (q+1))
    (id : d ∈ smoothChains Q (q+1)) (z : IsCycle (c+d)) :
    boundary q c ∈ smoothChains W q ∧ boundary q d = -boundary q c := by
  change boundary q (c+d) = 0 at z
  rw [map_add] at z
  have e := eq_neg_of_add_eq_zero_right z
  refine ⟨local_sub pq ?_,e⟩
  have h : boundary q c ∈ smoothChains Q q := by
    rw [eq_neg_of_add_eq_zero_left z]
    exact Submodule.neg_mem _ (local_bound id)
  have hp : ChainIn P (boundary q c) ∧ IsSmoothChain (boundary q c) := local_bound ic
  have hq : ChainIn Q (boundary q c) ∧ IsSmoothChain (boundary q c) := h
  exact ⟨fun s hs t => ⟨hp.1 s hs t,hq.1 s hs t⟩,hp.2⟩

end Review06.Rham
end


-- GluePositive
noncomputable section
namespace Review06.Rham
open OMA.S_wp_hodge_conjecture Review06.Hyper Review06.Forms Review06.SimplexStokes Set
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
open Filter MeasureTheory
variable {n m d q : ℕ}

open FiniteCycleTemplates.W863SingularHomology (isCycle_boundary)
variable {T K L : Set (HSpace n)}

/-- The overlap primitive corrects one of the two forms. The cochain
identities are only needed on cycles in the overlap, because the two
parts of a subdivided cycle have opposite boundaries there. -/
private theorem found_union_succ (ih : CompactComparison n q) (ck : IsCompact K) (cl : IsCompact L)
    {a : AmbientForm (HSpace n) (q+1+1)} {B : Probe n (q+1)}
    (da : Smooth a) (h : BoundaryTest T a B)
    (f : Found T K B) (g : Found T L B) : Found T (K ∪ L) B := by
  obtain ⟨U,u,ou,ku,ut,du,ru⟩ := f
  obtain ⟨V,v,ov,lv,vt,dv,rv⟩ := g
  obtain ⟨C,hC⟩ := ru.primitive
  obtain ⟨D,hD⟩ := rv.primitive
  have test : BoundaryTest (U ∩ V) (u-v) (D-C) := by
    intro c ic
    rw [rho_sub du dv,LinearMap.sub_apply,← hD c (local_sub inter_subset_right ic),
      ← hC c (local_sub inter_subset_left ic)]
    abel
  obtain ⟨W,b,ow,kl,sub,db,rb⟩ := ih (U ∩ V) (K ∩ L) (ou.inter ov)
    (ck.inter cl) (inter_subset_inter ku lv) (u-v) (D-C) (du.sub dv) test
  have correction : EqOn (u - extDeriv b) v W := by
    intro x ix
    have e := rb.deriv (test.subset sub) ow (du.sub dv) db ix
    change extDeriv b x = u x - v x at e
    rw [Pi.sub_apply,e,sub_sub_cancel]
  obtain ⟨P,Q,w,op,oq,kp,lq,pu,qv,pq,dw,wu,wv⟩ :=
    glue_forms (u:=u-extDeriv b) ck cl ou ov ku lv ow kl (du.sub (diff_d db)) dv correction
  have s := union_subset (pu.trans ut) (qv.trans vt)
  refine ⟨P ∪ Q,w,op.union oq,union_subset_union kp lq,s,dw,
    by_halves op oq da dw (h.subset s) ?_⟩
  intro c ic d id z
  obtain ⟨iw,e⟩ := overlap_cycle pq ic id z
  have x := rb _ iw (isCycle_boundary _ _)
  rw [LinearMap.sub_apply] at x
  have y := hD d (local_sub qv id)
  rw [e,map_neg] at y
  rw [map_add,map_add,rho_eq wu ic,rho_eq wv id,rho_sub du (diff_d db),local_stokes db ic]
  linear_combination hC c (local_sub pu ic) + y - x

end Review06.Rham
end


-- CompactComparison
noncomputable section
namespace Review06.Rham
open OMA.S_wp_hodge_conjecture Review06.Hyper Review06.Forms Review06.SimplexStokes Set
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
open Filter MeasureTheory
variable {n m d q : ℕ}

variable {U K : Set (HSpace n)} {B : Probe n q}

private lemma Found.empty (U : Set (HSpace n)) (B : Probe n q) : Found U ∅ B := by
  refine ⟨∅,0,isOpen_empty,Subset.rfl,empty_subset _,contDiff_const,?_⟩
  intro c ic _
  have h : ChainIn ∅ c ∧ IsSmoothChain c := ic
  have e : c = 0 := by
    ext s
    by_contra hn
    exact h.1 s hn (Classical.arbitrary _)
  rw [e,map_zero,map_zero]

private lemma Found.smaller {T : Set (HSpace n)} (s : K ⊆ T) (f : Found U T B) :
    Found U K B := by
  obtain ⟨V,w,ov,tv,vu,dw,r⟩ := f
  exact ⟨V,w,ov,s.trans tv,vu,dw,r⟩

private theorem compact_glue (glue : ∀ K L, IsCompact K → IsCompact L →
      Found U K B → Found U L B → Found U (K ∪ L) B)
    (op : IsOpen U) (ck : IsCompact K) (ku : K ⊆ U)
    {a : AmbientForm (HSpace n) (q+1)} (da : Smooth a) (h : BoundaryTest U a B) :
    Found U K B := by
  let p := fun T : Set (HSpace n) =>
    ∃ W : Set (HSpace n), IsCompact W ∧ T ⊆ W ∧ Found U W B
  have done : p K := by
    apply ck.induction_on (p:=p)
    · exact ⟨∅,isCompact_empty,Subset.rfl,Found.empty _ _⟩
    · rintro T V tv ⟨W,cw,vw,f⟩
      exact ⟨W,cw,tv.trans vw,f⟩
    · rintro T V ⟨A,ca,ta,fa⟩ ⟨D,cd,vd,fd⟩
      exact ⟨A ∪ D,ca.union cd,union_subset_union ta vd,glue _ _ ca cd fa fd⟩
    · intro x hx
      obtain ⟨r,rp,rr⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds (ku hx))
      have v := half_pos rp
      exact ⟨Metric.closedBall x (r/2),
        mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x v),
        _,isCompact_closedBall x (r/2),Subset.rfl,
        found_ball rp rr (Metric.closedBall_subset_ball (half_lt_self rp)) da h⟩
  obtain ⟨_,_,s,f⟩ := done
  exact f.smaller s

private theorem compact_comparison (n q : ℕ) : CompactComparison n q := by
  induction q with
  | zero =>
    intro U K op ck ku a B da h
    exact compact_glue (fun _ _ cf cg => found_union_zero cf cg da h) op ck ku da h
  | succ q ih =>
    intro U K op ck ku a B da h
    exact compact_glue (fun _ _ cf cg => found_union_succ ih cf cg da h) op ck ku da h

end Review06.Rham
end


-- RetractProbe
noncomputable section
namespace Review06.Rham
open OMA.S_wp_hodge_conjecture Review06.Hyper Review06.Forms Review06.SimplexStokes Set
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
open Filter MeasureTheory
variable {n m d q : ℕ}

open FiniteCycleTemplates.PairCompact (projective_compact)
open PDCycle.Push (push_boundary push_in push_cycle)
variable {X U : Set (HSpace n)} {R : C(HSpace n,HSpace n)}

private lemma mapped_inside (h : MapsTo R U X) {c : Chain q (HSpace n)} (ic : ChainIn U c) :
    ChainIn X (push R q c) := by
  intro s hs u
  exact h.image_subset (push_in R ic s hs u)

private lemma mapped_fixed (fixes : ∀ x ∈ X, R x = x) {c : Chain q (HSpace n)} (ic : ChainIn X c) :
    push R q c = c := by
  have e : EqOn R (ContinuousMap.id _) X := fun _ hx => fixes _ hx
  change Finsupp.mapDomain (fun s : Simplex q (HSpace n) => R.comp s) c = c
  rw [push_equal e ic]
  exact Finsupp.mapDomain_id

private lemma derivative_fixed (dR : ContDiff ℝ ∞ R) (fixes : ∀ x ∈ X, R x = x)
    {V : Set (HChartSpace d)} {F : HChartSpace d → HSpace n} (op : IsOpen V)
    (fv : MapsTo F V X) {x : HChartSpace d} (ix : x ∈ V) (v : HChartSpace d) :
    fderiv ℝ R (F x) (fderiv ℝ F x v) = fderiv ℝ F x v := by
  by_cases df : DifferentiableAt ℝ F x
  · have same : R ∘ F =ᶠ[𝓝 x] F :=
      Filter.mem_of_superset (op.mem_nhds ix) fun y iy => fixes _ (fv iy)
    have e := same.fderiv_eq (𝕜:=ℝ)
    rw [fderiv_comp x (dR.differentiable (by simp) _) df] at e
    exact DFunLike.congr_fun e v
  rw [fderiv_zero_of_not_differentiableAt df]
  simp

private lemma retract_represents (cx : IsCompact X) (op : IsOpen U) (sub : X ⊆ U)
    (h : MapsTo R U X) (fixes : ∀ x ∈ X, R x = x)
    (L : Chain q (HSpace n) →ₗ[ℚ] ℚ) (cl : ∀ b, ChainIn X b → L (boundary q b) = 0) :
    ∃ a : AmbientForm (HSpace n) q, Smooth a ∧ (∀ x ∈ X, extDeriv a x = 0) ∧
      ∀ c, ChainIn X c → IsSmoothChain c → IsCycle c → period a c = (L c : ℂ) := by
  let B : Probe n q := (Algebra.linearMap ℚ ℂ).comp (L.comp (push R q))
  have test : BoundaryTest U 0 B := by
    intro b ib
    have hc : ChainIn U b ∧ IsSmoothChain b := ib
    have e := cl _ (mapped_inside h hc.1)
    change L (boundary q (Finsupp.mapDomain (fun s : Simplex (q+1) (HSpace n) => R.comp s) b)) = 0 at e
    rw [push_boundary] at e
    rw [rho_val,period_zero]
    change 0 = (L (Finsupp.mapDomain (fun s : Simplex q (HSpace n) => R.comp s) (boundary q b)) : ℂ)
    rw [e,Rat.cast_zero]
  obtain ⟨V,a,ov,xv,vu,da,r⟩ := compact_comparison n q U X op cx sub 0 B contDiff_const test
  have eq := r.deriv (test.subset vu) ov contDiff_const da
  refine ⟨a,da,fun _ ix => eq (xv ix),?_⟩
  intro c ic sc zc
  have e := r c (local_sub xv (show c ∈ smoothChains X q from ⟨ic,sc⟩)) zc
  rw [← rho_val,← e]
  change (L (push R q c) : ℂ) = _
  rw [mapped_fixed fixes ic]

end Review06.Rham
end


-- InjectPeriods
noncomputable section
namespace Review06.Rham
open OMA.S_wp_hodge_conjecture Review06.Hyper Review06.Forms Review06.SimplexStokes Set
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
open Filter MeasureTheory
variable {n m d q : ℕ}

open FiniteCycleTemplates.PairCompact (projective_compact)
open FiniteCycleTemplates.W863ProjectiveRetraction (exists_retraction)
open PDCycle.Push (push_cycle)
variable {X U : Set (HSpace n)} {R : C(HSpace n,HSpace n)}

private lemma retract_primitive (cx : IsCompact X) (op : IsOpen U) (sub : X ⊆ U)
    (h : MapsTo R U X) (dR : ContDiff ℝ ∞ R)
    {a : AmbientForm (HSpace n) (q+1)} (da : Smooth a)
    (zero : ∀ c, ChainIn X c → IsSmoothChain c → IsCycle c → period a c = 0) :
    ∃ b : AmbientForm (HSpace n) q, Smooth b ∧ EqOn (extDeriv b) (pulled R a) X := by
  have d : Smooth (pulled R a) := back_smooth dR da
  have z : ∀ c ∈ smoothChains U (q+1), IsCycle c → ρ (pulled R a) c = 0 := by
    intro c ic zc
    have hc : ChainIn U c ∧ IsSmoothChain c := ic
    rw [rho_val]
    exact (period_push dR hc.2 a).symm.trans
      (zero _ (mapped_inside h hc.1) (smooth_push dR hc.2) (push_cycle R zc))
  obtain ⟨B,k⟩ := exact_probe _ z
  obtain ⟨V,b,ov,xv,vu,db,rb⟩ := compact_comparison n q U X op cx sub _ B d k
  have test : BoundaryTest U (pulled R a) B := k
  exact ⟨b,db,(rb.deriv (test.subset vu) ov d db).mono xv⟩

/-- Comparison for the explicit ambient forms and the registered rational
singular complex. The second implication uses only vanishing on cycles. -/
private theorem rham : ClassicalComparison := by
  intro n d X hx q
  obtain ⟨r,dr,fixes,U,op,sub,h⟩ := exists_retraction hx
  let R : C(HSpace n,HSpace n) := ⟨r,dr.continuous⟩
  have cx := projective_compact hx.1
  constructor
  · intro L cl
    obtain ⟨a,da,z,p⟩ := retract_represents (R:=R) cx op sub h fixes L cl
    refine ⟨a,da,?_,p⟩
    intro V g hg x ix v
    rw [z _ (hg.2.2 x ix).2]
    rfl
  · intro a da _ zero
    obtain ⟨b,db,e⟩ := retract_primitive (R:=R) cx op sub h dr (a:=a) da zero
    refine ⟨b,db,?_⟩
    intro V g hg x ix v
    let F := fun y => projPt (g y)
    have im : MapsTo F V X := fun y hy => (hg.2.2 y hy).2
    change a (F x) (fun i => fderiv ℝ F x (v i)) =
      extDeriv b (F x) (fun i => fderiv ℝ F x (v i))
    rw [e (im ix)]
    change _ = a (R (F x)) (fun i => fderiv ℝ R (F x) (fderiv ℝ F x (v i)))
    have fx : R (F x) = F x := fixes _ (im ix)
    rw [fx]
    simp only [derivative_fixed (R:=R) dr fixes hg.1 im ix]

end Review06.Rham
end


-- KahlerMatrix
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

private abbrev CVector (n : ℕ) := Fin (n+1) → ℂ

private def pairing (u v : CVector n) := ∑ i, u i * star (v i)
private def outer (u v : CVector n) : HSpace n := fun p => u p.1 * star (v p.2)
private def matrixProd (x y : HSpace n) : HSpace n := fun p => ∑ i, x (p.1,i) * y (i,p.2)

private lemma matrix_outer (x y z w : CVector n) :
    matrixProd (outer x y) (outer z w) = pairing z y • outer x w := by
  ext p
  simp only [matrixProd,outer,pairing,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private lemma projector_outer (x : CVector n) : projPt x = (pairing x x)⁻¹ • outer x x := by
  ext p
  simp only [projPt,pairing,outer,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]

private lemma matrix_left_add (x y z : HSpace n) :
    matrixProd (x+y) z = matrixProd x z + matrixProd y z := by
  ext p
  simp only [matrixProd,Pi.add_apply,add_mul,Finset.sum_add_distrib]

private lemma matrix_right_add (x y z : HSpace n) :
    matrixProd x (y+z) = matrixProd x y + matrixProd x z := by
  ext p
  simp only [matrixProd,Pi.add_apply,mul_add,Finset.sum_add_distrib]

private lemma matrix_left_smul (a : ℂ) (x y : HSpace n) :
    matrixProd (a • x) y = a • matrixProd x y := by
  ext p
  simp only [matrixProd,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

private lemma matrix_right_smul (a : ℂ) (x y : HSpace n) :
    matrixProd x (a • y) = a • matrixProd x y := by
  ext p
  simp only [matrixProd,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The complex structure on tangent vectors in projector coordinates. -/
private def turn (x : HSpace n) : HSpace n →L[ℂ] HSpace n := LinearMap.toContinuousLinearMap {
  toFun := fun v => Complex.I • (matrixProd v x - matrixProd x v)
  map_add' := by
    intro u v
    rw [matrix_left_add,matrix_right_add,add_sub_add_comm,smul_add]
  map_smul' := by
    intro a v
    rw [matrix_left_smul,matrix_right_smul,← smul_sub,smul_comm]
    rfl }

private lemma turn_val (x v : HSpace n) :
    turn x v = Complex.I • (matrixProd v x - matrixProd x v) := rfl

private def turnFamily (n : ℕ) : HSpace n →L[ℂ] (HSpace n →L[ℂ] HSpace n) :=
  LinearMap.toContinuousLinearMap {
    toFun := turn
    map_add' := by
      intro x y
      apply ContinuousLinearMap.ext
      intro v
      change turn (x+y) v = turn x v + turn y v
      rw [turn_val,matrix_left_add,matrix_right_add,
        add_sub_add_comm,smul_add,turn_val,turn_val]
    map_smul' := by
      intro a x
      apply ContinuousLinearMap.ext
      intro v
      rw [turn_val,matrix_left_smul,matrix_right_smul,← smul_sub,smul_comm]
      rfl }

private lemma turn_self (x : HSpace n) : turn x x = 0 := by rw [turn_val,sub_self,smul_zero]

end Review06.Kahler
end


-- KahlerTurn
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open FiniteCycleTemplates.PairCompact (normSum_ne_zero')

private lemma pairing_nonzero {x : CVector n} (h : x ≠ 0) : pairing x x ≠ 0 := normSum_ne_zero' h

private lemma turn_outer_left {x : CVector n} (h : x ≠ 0) (v : CVector n) :
    turn (projPt x) (outer v x) = Complex.I • (outer v x - pairing v x • projPt x) := by
  have nz := pairing_nonzero h
  rw [turn_val,projector_outer,matrix_right_smul,matrix_left_smul,matrix_outer,matrix_outer,
    smul_smul,inv_mul_cancel₀ nz,one_smul,smul_comm (pairing x x)⁻¹]

private lemma turn_outer_right {x : CVector n} (h : x ≠ 0) (v : CVector n) :
    turn (projPt x) (outer x v) = Complex.I • (pairing x v • projPt x - outer x v) := by
  have nz := pairing_nonzero h
  rw [turn_val,projector_outer,matrix_right_smul,matrix_left_smul,matrix_outer,matrix_outer,
    smul_smul (pairing x x)⁻¹ (pairing x x),inv_mul_cancel₀ nz,one_smul,
    smul_comm (pairing x x)⁻¹]

private lemma outer_i_left (x v : CVector n) :
    outer (Complex.I • v) x = Complex.I • outer v x := by
  ext p
  simp [outer,mul_assoc]

private lemma outer_i_right (x v : CVector n) :
    outer x (Complex.I • v) = (-Complex.I) • outer x v := by
  ext p
  simp [outer,mul_left_comm]

private lemma pairing_i_left (x v : CVector n) :
    pairing (Complex.I • v) x = Complex.I * pairing v x := by
  simp [pairing,Finset.mul_sum,mul_assoc]

private lemma pairing_i_right (x v : CVector n) :
    pairing x (Complex.I • v) = -Complex.I * pairing x v := by
  simp [pairing,Finset.mul_sum,mul_left_comm]

private def changeNumerator (x v : CVector n) :=
  (outer v x + outer x v) - (pairing v x + pairing x v) • projPt x

private lemma turn_change {x : CVector n} (h : x ≠ 0) (v : CVector n) :
    turn (projPt x) (changeNumerator x v) = changeNumerator x (Complex.I • v) := by
  unfold changeNumerator
  rw [map_sub,map_add,map_smul,turn_self,smul_zero,sub_zero,turn_outer_left h,turn_outer_right h,
    outer_i_left,outer_i_right,pairing_i_left,pairing_i_right]
  simp only [smul_sub,smul_smul,neg_smul,neg_mul,add_smul]
  abel

end Review06.Kahler
end


-- ProjectorMotion
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

private lemma starred (x : CVector n) (j : Fin (n+1)) :
    HasFDerivAt (fun y : CVector n => star (y j))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj j)) x :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x
    (ContinuousLinearMap.proj j : CVector n →L[ℝ] ℂ).hasFDerivAt

private lemma cell_diff (x : CVector n) (i j : Fin (n+1)) :
    DifferentiableAt ℝ (fun y : CVector n => y i * star (y j)) x :=
  (differentiableAt_apply _ _).mul (starred x j).differentiableAt

private lemma cell_velocity (x v : CVector n) (i j : Fin (n+1)) :
    fderiv ℝ (fun y : CVector n => y i * star (y j)) x v =
      v i * star (x j) + x i * star (v j) := by
  have k (r : Fin (n+1)) : DifferentiableAt ℝ (fun y : CVector n => y r) x :=
    differentiableAt_apply r x
  rw [fderiv_fun_mul (k i) (starred x j).differentiableAt,(starred x j).fderiv]
  have ea (r : Fin (n+1)) : fderiv ℝ (fun y : CVector n => y r) x v = v r := by
    exact DFunLike.congr_fun
      (ContinuousLinearMap.proj r : CVector n →L[ℝ] ℂ).hasFDerivAt.fderiv v
  change x i * star (v j) +
    star (x j) * fderiv ℝ (fun y : CVector n => y i) x v = _
  rw [ea]
  ring

private lemma pairing_diff (x : CVector n) :
    DifferentiableAt ℝ (fun y => pairing y y) x :=
  DifferentiableAt.fun_sum fun i _ => cell_diff x i i

private lemma pairing_velocity (x v : CVector n) :
    fderiv ℝ (fun y => pairing y y) x v = pairing v x + pairing x v := by
  unfold pairing
  rw [fderiv_fun_sum (fun i _ => cell_diff x i i),sum_apply]
  simp only [cell_velocity,Finset.sum_add_distrib]

private lemma project_velocity {x : CVector n} (h : x ≠ 0) (v : CVector n) :
    pairing x x • fderiv ℝ projPt x v = changeNumerator x v := by
  have dp := ((contDiffAt_projPt h 1).differentiableAt one_ne_zero)
  funext p
  have d : DifferentiableAt ℝ (fun y => projPt y p) x :=
    DifferentiableAt.comp (g:=fun y : HSpace n => y p) x (differentiableAt_apply p _) dp
  have he : (fun y : CVector n => pairing y y * projPt y p) =ᶠ[𝓝 x]
      (fun y => y p.1 * star (y p.2)) := by
    filter_upwards [eventually_ne_nhds h] with y hy
    rw [projector_outer,Pi.smul_apply,smul_eq_mul,← mul_assoc,
      mul_inv_cancel₀ (pairing_nonzero hy),one_mul]
    rfl
  have k := DFunLike.congr_fun (he.fderiv_eq (𝕜:=ℝ)) v
  rw [fderiv_fun_mul (pairing_diff x) d,cell_velocity,fderiv_apply dp] at k
  change pairing x x * fderiv ℝ projPt x v p +
    projPt x p * fderiv ℝ (fun y => pairing y y) x v = _ at k
  rw [pairing_velocity,mul_comm (projPt x p)] at k
  exact eq_sub_of_add_eq k

private theorem projection_turn {x : CVector n} (h : x ≠ 0) (v : CVector n) :
    turn (projPt x) (fderiv ℝ projPt x v) = fderiv ℝ projPt x (Complex.I • v) := by
  apply smul_right_injective _ (pairing_nonzero h)
  dsimp only
  rw [← map_smul,project_velocity h,project_velocity h,turn_change h]

end Review06.Kahler
end


-- AmbientTurn
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Forms Review06.Hyper
variable {A : Variety}

private def J (a : AmbientForm (HSpace n) q) : AmbientForm (HSpace n) q :=
  fun x => (a x).compContinuousLinearMap ((turn x).restrictScalars ℝ)

private lemma turn_other (x v : HSpace n) : turn x v = -(turn v x) := by
  rw [turn_val,turn_val,← smul_neg,neg_sub]

private lemma smooth_J {a : AmbientForm (HSpace n) q} (ha : Smooth a) : Smooth (J a) := by
  apply from_evaluations
  intro v
  refine eval_smooth (v:=fun x i => turn x (v i)) ha ?_
  intro i
  rw [show (fun x => turn x (v i)) = (fun x => -turn (v i) x) from funext fun x => turn_other x _]
  exact ((turn (v i)).restrictScalars ℝ).contDiff.neg

private lemma lift_turn {X : Set (HSpace n)} {U : Set (HChartSpace d)} {g : HChartSpace d → CVector n}
    (hg : HolLiftInto X U g) {x} (hx : x ∈ U) (v : HChartSpace d) :
    turn (projPt (g x)) (fderiv ℝ (fun y => projPt (g y)) x v) =
    fderiv ℝ (fun y => projPt (g y)) x (Complex.I • v) := by
  have dg := hg.2.1.differentiableAt (hg.1.mem_nhds hx)
  have nz := (hg.2.2 x hx).1
  have dp := (contDiffAt_projPt nz 1).differentiableAt one_ne_zero
  rw [show (fun y => projPt (g y)) = projPt ∘ g from rfl,
      fderiv_comp x dp (dg.restrictScalars ℝ), dg.fderiv_restrictScalars ℝ]
  change turn _ (fderiv ℝ projPt _ (fderiv ℂ g _ v)) =
    fderiv ℝ projPt _ (fderiv ℂ g _ (Complex.I • v))
  rw [map_smul,projection_turn nz]

private theorem J_rotates (a : Form A q) : Rotate A a (J a) := by
  intro U g hg x hx v
  unfold EvalAt
  apply congrArg (a (projPt (g x)))
  funext i
  exact lift_turn hg hx (v i)

end Review06.Kahler
end


-- Twist
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open ContinuousAlternatingMap
private abbrev LocalForm (d q : ℕ) := AmbientForm (HChartSpace d) q
variable {x : HChartSpace d} {a b : LocalForm d q}

private def scale (d : ℕ) (z : ℂ) : HChartSpace d →L[ℝ] HChartSpace d :=
  z • ContinuousLinearMap.id ℝ (HChartSpace d)

private def act (z : ℂ) (a : LocalForm d q) : LocalForm d q :=
  fun x => (a x).compContinuousLinearMap (scale d z)

private lemma act_val (z : ℂ) (a : LocalForm d q) (x : HChartSpace d) (v : Fin q → HChartSpace d) :
    act z a x v = a x (fun i => z • v i) := rfl

private lemma act_cancel {w z : ℂ} (h : w*z = 1) (a : LocalForm d q) :
    act z (act w a) = a := by
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [act_val,smul_smul,h,one_smul]

private lemma act_diff (z : ℂ) (h : DifferentiableAt ℝ a x) :
    DifferentiableAt ℝ (act z a) x :=
  (compContinuousLinearMapCLM (F:=ℂ) (ι:=Fin q) (scale d z)).differentiableAt.comp x h

private lemma act_smooth (z : ℂ) (h : ContDiffAt ℝ ∞ a x) :
    ContDiffAt ℝ ∞ (act z a) x :=
  (compContinuousLinearMapCLM (F:=ℂ) (ι:=Fin q) (scale d z)).contDiff.contDiffAt.comp x h

private lemma der_smooth (h : ContDiffAt ℝ ∞ a x) : ContDiffAt ℝ ∞ (extDeriv a) x :=
  (alternatizeUncurryFinCLM ℝ (HChartSpace d) ℂ (n:=q)).contDiff.contDiffAt.comp x
    (h.fderiv_right (by simp))

private def twist (z : ℂ) (a : LocalForm d q) : LocalForm d (q+1) :=
  act z (extDeriv (act z⁻¹ a))

private lemma twist_smooth (z : ℂ) (h : ContDiffAt ℝ ∞ a x) :
    ContDiffAt ℝ ∞ (twist z a) x := act_smooth z (der_smooth (act_smooth _ h))

private lemma twist_sq {z : ℂ} (hz : z ≠ 0) (h : ContDiffAt ℝ ∞ a x) :
    twist z (twist z a) x = 0 := by
  unfold twist
  rw [act_cancel (mul_inv_cancel₀ hz)]
  apply ContinuousAlternatingMap.ext
  intro v
  rw [act_val,extDeriv_extDeriv_apply (act_smooth _ h) (by
    simp <;> exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))]
  rfl

end Review06.Kahler
end


-- TwistAdd
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open ContinuousAlternatingMap
variable {x : HChartSpace d} {a b : LocalForm d q} {z : ℂ}

private lemma twisted_test (hz : z ≠ 0) (a : LocalForm d q) (i : Fin (q+1)) (v : Fin (q+1) → HChartSpace d) :
    (fun y => act z⁻¹ a y (i.removeNth (fun j => z • v j))) = fun y => a y (i.removeNth v) := by
  funext y
  rw [act_val]
  apply congrArg (a y)
  funext k
  change z⁻¹ • (z • v (i.succAbove k)) = _
  rw [inv_smul_smul₀ hz]
  rfl

private lemma twist_plus (hz : z ≠ 0) (h1 : 1+z ≠ 0) (h : DifferentiableAt ℝ a x) :
    twist (1+z) a x = extDeriv a x + twist z a x := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [twist,act_val,extDeriv_apply (act_diff _ h),ContinuousAlternatingMap.add_apply,extDeriv_apply h,
      twist,act_val,extDeriv_apply (act_diff _ h),← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [twisted_test hz,twisted_test h1,add_smul,one_smul,map_add,smul_add]

private lemma twist_add (z : ℂ) (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    twist z (a+b) x = twist z a x + twist z b x := by
  have e : act z⁻¹ (a+b) = act z⁻¹ a + act z⁻¹ b := rfl
  apply ContinuousAlternatingMap.ext
  intro v
  rw [twist,e,act_val,extDeriv_add (act_diff _ ha) (act_diff _ hb)]
  rfl

private lemma twist_congr (z : ℂ) (he : a =ᶠ[𝓝 x] b) : twist z a x = twist z b x := by
  have e : act z⁻¹ a =ᶠ[𝓝 x] act z⁻¹ b := by
    filter_upwards [he] with y hy
    simp only [act,hy]
  unfold twist
  rw [act,e.extDeriv_eq]
  rfl

end Review06.Kahler
end


-- Anticommuting
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

variable {x : HChartSpace d} {a : LocalForm d q} {z : ℂ}

private lemma anticommute (hz : z ≠ 0) (h1 : 1+z ≠ 0) (h : ContDiffAt ℝ ∞ a x)
    (h' : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ a y) :
    extDeriv (twist z a) x + twist z (extDeriv a) x = 0 := by
  have hz' : twist (1+z) a =ᶠ[𝓝 x] extDeriv a + twist z a :=
    h'.mono fun _ hy => twist_plus hz h1 hy
  have dt := (twist_smooth z h).differentiableAt (by simp)
  have da := (der_smooth h).differentiableAt (by simp)
  have dd : extDeriv (extDeriv a) x = 0 := by
    apply extDeriv_extDeriv_apply h
    simp <;> exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  have e := twist_sq h1 h
  rw [twist_congr _ hz',twist_plus hz h1 (da.add dt),extDeriv_add da dt,
      twist_add z da dt,dd,twist_sq hz h,zero_add,add_zero] at e
  exact e

private lemma ddc_local (h : ContDiffAt ℝ ∞ a x) (h' : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ a y) :
    extDeriv (twist Complex.I a) x + twist Complex.I (extDeriv a) x = 0 := by
  have ne : 1 + Complex.I ≠ 0 := by
    intro e
    have := congrArg Complex.re e
    simp at this
  exact anticommute Complex.I_ne_zero ne h h'

end Review06.Kahler
end


-- LiftTurn
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Forms Review06.Hyper
variable {A : Variety}
variable {X : Set (HSpace n)} {U : Set (HChartSpace d)} {g : HChartSpace d → CVector n}
variable {x : HChartSpace d} {a : AmbientForm (HSpace n) q}

private def observe (g : HChartSpace d → CVector n) (a : AmbientForm (HSpace n) q) : LocalForm d q :=
  fun y => (a (projPt (g y))).compContinuousLinearMap (fderiv ℝ (fun z => projPt (g z)) y)

private lemma observed_smooth (hg : HolLiftInto X U g) (hx : x ∈ U) (ha : Smooth a) :
    ContDiffAt ℝ ∞ (observe g a) x := by
  let P := HSpace n × (HChartSpace d →L[ℝ] HSpace n)
  let f := fun z => projPt (g z)
  have df : ContDiffAt ℝ ∞ f x :=
    (FiniteCycleTemplates.W863HolomorphicCharts.projected hg x hx).contDiffAt (hg.1.mem_nhds hx)
  have dd : ContDiffAt ℝ ∞ (fderiv ℝ f) x := df.fderiv_right (by simp)
  have de : ContDiff ℝ ∞ (fun p : P => (a p.1).compContinuousLinearMap p.2) := by
    apply from_evaluations
    intro v
    exact eval_smooth (v:=fun p : P => fun i => p.2 (v i)) (ha.comp contDiff_fst)
      (fun i => contDiff_snd.clm_apply contDiff_const)
  exact de.contDiffAt.comp x (df.prodMk dd)

private lemma observe_d (hg : HolLiftInto X U g) (hx : x ∈ U) (ha : Smooth a) :
    observe g (extDeriv a) x = extDeriv (observe g a) x := by
  have df := (FiniteCycleTemplates.W863HolomorphicCharts.projected hg x hx).contDiffAt
    (hg.1.mem_nhds hx)
  exact (extDeriv_pullback (ha.differentiable (by simp) _) df (by simp <;> decide)).symm

private lemma observe_J (hg : HolLiftInto X U g) (hx : x ∈ U) :
    observe g (J a) x = act Complex.I (observe g a) x := by
  apply ContinuousAlternatingMap.ext
  intro v
  apply congrArg (a (projPt (g x)))
  funext i
  exact lift_turn hg hx (v i)

end Review06.Kahler
end


-- Conjugate
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Forms Review06.Hyper
variable {A : Variety}
variable {X : Set (HSpace n)} {U : Set (HChartSpace d)} {g : HChartSpace d → CVector n}
variable {x : HChartSpace d} {a : AmbientForm (HSpace n) q}

private def K (a : AmbientForm (HSpace n) q) : AmbientForm (HSpace n) q :=
  fun y => (a y).compContinuousLinearMap (-((turn y).restrictScalars ℝ))

private lemma K_sign (a : AmbientForm (HSpace n) q) : K a = (-1:ℝ)^q • J a := by
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  have h := (a y).map_smul_univ (fun _ => (-1:ℝ)) (fun i => turn y (v i))
  simp only [neg_one_smul,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  exact h

private lemma smooth_K (ha : Smooth a) : Smooth (K a) := by
  rw [K_sign]
  exact contDiff_const.smul (smooth_J ha)

private def Dc (a : AmbientForm (HSpace n) q) : AmbientForm (HSpace n) (q+1) :=
  J (extDeriv (K a))

private lemma smooth_der (ha : Smooth a) : Smooth (extDeriv a) :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (HSpace n) ℂ
    (n:=q)).contDiff.comp (ha.fderiv_right (by simp))

private lemma smooth_Dc (ha : Smooth a) : Smooth (Dc a) := smooth_J (smooth_der (smooth_K ha))

private lemma observe_K (hg : HolLiftInto X U g) (hx : x ∈ U) :
    observe g (K a) x = act Complex.I⁻¹ (observe g a) x := by
  apply ContinuousAlternatingMap.ext
  intro v
  apply congrArg (a (projPt (g x)))
  funext i
  change -turn (projPt (g x)) (fderiv ℝ (fun y => projPt (g y)) x (v i)) =
    fderiv ℝ (fun y => projPt (g y)) x (Complex.I⁻¹ • v i)
  rw [Complex.inv_I,neg_smul,map_neg,lift_turn hg hx]

private lemma observe_Dc (hg : HolLiftInto X U g) (hx : x ∈ U) (ha : Smooth a) :
    observe g (Dc a) x = twist Complex.I (observe g a) x := by
  have hk : observe g (K a) =ᶠ[𝓝 x] act Complex.I⁻¹ (observe g a) :=
    (eventually_mem_set.mpr (hg.1.mem_nhds hx)).mono fun _ hy => observe_K hg hy
  apply ContinuousAlternatingMap.ext
  intro v
  rw [Dc,observe_J hg hx,act_val,observe_d hg hx (smooth_K ha),hk.extDeriv_eq]
  rfl

end Review06.Kahler
end


-- TangentDD
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Forms Review06.Hyper
variable {A : Variety} {a b : Form A q}

private lemma agree_iff : Agree A a b ↔
    ∀ U g, HolLiftInto (d:=A.d) A.X U g → ∀ x ∈ U, observe g a x = observe g b x := by
  constructor
  · intro h U g hg x hx
    exact ContinuousAlternatingMap.ext (h U g hg x hx)
  · intro h U g hg x hx v
    exact DFunLike.congr_fun (h U g hg x hx) v

private lemma derivative_agree (ha : Smooth a) (hb : Smooth b) (he : Agree A a b) :
    Agree A (extDeriv a) (extDeriv b) := by
  apply agree_iff.mpr
  intro U g hg x hx
  have h : observe g a =ᶠ[𝓝 x] observe g b :=
    (eventually_mem_set.mpr (hg.1.mem_nhds hx)).mono fun y hy => agree_iff.mp he U g hg y hy
  rw [observe_d hg hx ha,observe_d hg hx hb,h.extDeriv_eq]

private lemma J_K_inverse (a : Form A q) : Agree A (J (K a)) a := by
  apply agree_iff.mpr
  intro U g hg x hx
  have e := act_cancel (inv_mul_cancel₀ Complex.I_ne_zero) (observe g a)
  apply ContinuousAlternatingMap.ext
  intro v
  rw [observe_J hg hx,act_val,observe_K hg hx]
  exact DFunLike.congr_fun (congrFun e x) v

private lemma K_J_inverse (a : Form A q) : Agree A (K (J a)) a := by
  apply agree_iff.mpr
  intro U g hg x hx
  have e := act_cancel (mul_inv_cancel₀ Complex.I_ne_zero) (observe g a)
  apply ContinuousAlternatingMap.ext
  intro v
  rw [observe_K hg hx,act_val,observe_J hg hx]
  exact DFunLike.congr_fun (congrFun e x) v

private theorem ddc_tangent (ha : Smooth a) :
    Agree A (extDeriv (Dc a)) (-Dc (extDeriv a)) := by
  apply agree_iff.mpr
  intro U g hg x hx
  have h : observe g (Dc a) =ᶠ[𝓝 x] twist Complex.I (observe g a) :=
    (eventually_mem_set.mpr (hg.1.mem_nhds hx)).mono fun _ hy => observe_Dc hg hy ha
  have e : observe g (extDeriv a) =ᶠ[𝓝 x] extDeriv (observe g a) :=
    (eventually_mem_set.mpr (hg.1.mem_nhds hx)).mono fun _ hy => observe_d hg hy ha
  change observe g (extDeriv (Dc a)) x = - observe g (Dc (extDeriv a)) x
  rw [observe_d hg hx (smooth_Dc ha),h.extDeriv_eq,observe_Dc hg hx (smooth_der ha),
    twist_congr _ e]
  exact eq_neg_of_add_eq_zero_left (ddc_local (observed_smooth hg hx ha)
    ((eventually_mem_set.mpr (hg.1.mem_nhds hx)).mono fun _ hy =>
      (observed_smooth hg hy ha).differentiableAt (by simp)))

end Review06.Kahler
end


-- FormClasses
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Forms Review06.Hyper
variable {A : Variety} {a b : Form A q} {r : ℕ}

private structure TestPoint (A : Variety) (q : ℕ) where
  U : Set (HChartSpace A.d)
  g : HChartSpace A.d → CVector A.N
  hg : HolLiftInto A.X U g
  x : HChartSpace A.d
  hx : x ∈ U
  v : Fin q → HChartSpace A.d

private def probe (A : Variety) (a : Form A q) (p : TestPoint A q) := EvalAt A a p.g p.x p.v

private def seen (A : Variety) (q : ℕ) : Submodule ℝ (TestPoint A q → ℂ) where
  carrier := {f | ∃ a : Form A q, Smooth a ∧ probe A a = f}
  zero_mem' := ⟨0, by exact contDiff_const,rfl⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact ⟨a+b,ha.add hb,rfl⟩
  smul_mem' := by
    rintro t _ ⟨a,ha,rfl⟩
    exact ⟨t • a,contDiff_const.smul ha,rfl⟩

private abbrev Ω (A : Variety) (q : ℕ) := ↥(seen A q)
private def mark (A : Variety) {a : Form A q} (ha : Smooth a) : Ω A q := ⟨probe A a,a,ha,rfl⟩

private lemma mark_eq (ha : Smooth a) (hb : Smooth b) :
    mark A ha = mark A hb ↔ Agree A a b := by
  constructor
  · intro h U g hg x hx v
    exact congrArg (fun t : Ω A q => t.val ⟨U,g,hg,x,hx,v⟩) h
  · intro h
    exact Subtype.ext (funext fun p => h p.U p.g p.hg p.x p.hx p.v)

private lemma mark_zero (ha : Smooth a) : mark A ha = 0 ↔ Vanish A a := by
  constructor
  · intro h U g hg x hx v
    exact congrArg (fun t : Ω A q => t.val ⟨U,g,hg,x,hx,v⟩) h
  · intro h
    exact Subtype.ext (funext fun p => h p.U p.g p.hg p.x p.hx p.v)

private lemma exists_mark (u : Ω A q) : ∃ a : Form A q, ∃ ha : Smooth a, mark A ha = u := by
  obtain ⟨a,ha,e⟩ := u.property
  exact ⟨a,ha,Subtype.ext e⟩

private lemma mark_add (ha : Smooth a) (hb : Smooth b) :
    mark A (a:=a+b) (ha.add hb) = mark A ha + mark A hb := rfl

private lemma mark_sub (ha : Smooth a) (hb : Smooth b) :
    mark A (a:=a-b) (ha.sub hb) = mark A ha - mark A hb := rfl

private lemma mark_scale (t : ℝ) (ha : Smooth a) :
    mark A (a:=t • a) (contDiff_const.smul ha) = t • mark A ha := rfl

private structure Operation (A : Variety) (q r : ℕ) where
  op : Form A q → Form A r
  smooth : ∀ {a}, Smooth a → Smooth (op a)
  add : ∀ {a b}, Smooth a → Smooth b → op (a+b) = op a + op b
  smul : ∀ (c : ℝ) {a}, Smooth a → op (c • a) = c • op a
  congr : ∀ {a b}, Smooth a → Smooth b → Agree A a b → Agree A (op a) (op b)

private def actOn (F : Operation A q r) (u : Ω A q) : Ω A r :=
  mark A (F.smooth (exists_mark u).choose_spec.choose)

private lemma actOn_mark (F : Operation A q r) (ha : Smooth a) :
    actOn F (mark A ha) = mark A (F.smooth ha) := by
  apply (mark_eq _ _).mpr
  have hx := (exists_mark (mark A ha)).choose_spec.choose
  exact F.congr hx ha ((mark_eq hx ha).mp (exists_mark (mark A ha)).choose_spec.choose_spec)

private def descend (F : Operation A q r) : Ω A q →ₗ[ℝ] Ω A r where
  toFun := actOn F
  map_add' := by
    intro u v
    obtain ⟨a,ha,rfl⟩ := exists_mark u
    obtain ⟨b,hb,rfl⟩ := exists_mark v
    rw [← mark_add,actOn_mark,actOn_mark,actOn_mark,← mark_add,mark_eq,F.add ha hb]
    intro U g hg x hx w
    rfl
  map_smul' := by
    intro c u
    obtain ⟨a,ha,rfl⟩ := exists_mark u
    change actOn F (c • mark A ha) = c • actOn F (mark A ha)
    rw [← mark_scale,actOn_mark,actOn_mark,← mark_scale,mark_eq,F.smul c ha]
    intro U g hg x hx w
    rfl

end Review06.Kahler
end


-- ClassOps
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Forms Review06.Hyper
variable {A : Variety} {a b : Form A q}

private def exteriorOp (A : Variety) (q : ℕ) : Operation A q (q+1) where
  op := extDeriv
  smooth := smooth_der
  add := fun ha hb => funext fun x => extDeriv_add (ha.differentiable (by simp) x)
      (hb.differentiable (by simp) x)
  smul := fun c {a} _ => funext fun x => extDeriv_smul (x:=x) c a
  congr := derivative_agree

private def rotationOp (A : Variety) (q : ℕ) : Operation A q q where
  op := J
  smooth := smooth_J
  add := fun _ _ => rfl
  smul := fun _ {_} _ => rfl
  congr := by
    intro a b ha hb h U g hg x hx v
    exact (J_rotates (A:=A) a U g hg x hx v).trans
      ((h _ _ hg _ hx _).trans (J_rotates (A:=A) b U g hg x hx v).symm)

private def inverseOp (A : Variety) (q : ℕ) : Operation A q q where
  op := K
  smooth := smooth_K
  add := fun _ _ => rfl
  smul := fun _ {_} _ => rfl
  congr := by
    intro a b ha hb h U g hg x hx v
    rw [K_sign,K_sign]
    exact congrArg (((-1:ℝ)^q) • ·) ((rotationOp A q).congr ha hb h U g hg x hx v)

private def exterior (A : Variety) (q : ℕ) := descend (exteriorOp A q)
private def rot (A : Variety) (q : ℕ) := descend (rotationOp A q)
private def invRot (A : Variety) (q : ℕ) := descend (inverseOp A q)

private def conjugate (A : Variety) (q : ℕ) : Ω A q →ₗ[ℝ] Ω A (q+1) :=
  (rot A (q+1)).comp ((exterior A q).comp (invRot A q))

private lemma exterior_mark (ha : Smooth a) :
    exterior A q (mark A ha) = mark A (smooth_der ha) := actOn_mark (exteriorOp A q) ha

private lemma rot_mark (ha : Smooth a) :
    rot A q (mark A ha) = mark A (smooth_J ha) := actOn_mark (rotationOp A q) ha

private lemma invRot_mark (ha : Smooth a) :
    invRot A q (mark A ha) = mark A (smooth_K ha) := actOn_mark (inverseOp A q) ha

private lemma conjugate_mark (ha : Smooth a) :
    conjugate A q (mark A ha) = mark A (smooth_Dc ha) := by
  rw [conjugate,LinearMap.comp_apply,LinearMap.comp_apply,invRot_mark,exterior_mark,rot_mark]
  rfl

private lemma invRot_rot (u : Ω A q) : invRot A q (rot A q u) = u := by
  obtain ⟨a,ha,rfl⟩ := exists_mark u
  rw [rot_mark,invRot_mark,mark_eq]
  exact K_J_inverse a

private lemma rot_invRot (u : Ω A q) : rot A q (invRot A q u) = u := by
  obtain ⟨a,ha,rfl⟩ := exists_mark u
  rw [invRot_mark,rot_mark,mark_eq]
  exact J_K_inverse a

private lemma invRot_scale (u : Ω A q) : invRot A q u = (-1:ℝ)^q • rot A q u := by
  obtain ⟨a,ha,rfl⟩ := exists_mark u
  rw [invRot_mark,rot_mark,← mark_scale,mark_eq,K_sign]
  intro U g hg x hx v
  rfl

end Review06.Kahler
end


-- DifferentialRules
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Forms Review06.Hyper
variable {A : Variety} {a b : Form A q}

private def e {A : Variety} {q : ℕ} : Ω A q →ₗ[ℝ] Ω A (q+1) := exterior A q
private def c {A : Variety} {q : ℕ} : Ω A q →ₗ[ℝ] Ω A (q+1) := conjugate A q
private def j {A : Variety} {q : ℕ} : Ω A q →ₗ[ℝ] Ω A q := rot A q
private def k {A : Variety} {q : ℕ} : Ω A q →ₗ[ℝ] Ω A q := invRot A q

private lemma e_mark (ha : Smooth a) : e (mark A ha) = mark A (smooth_der ha) := exterior_mark ha
private lemma j_mark (ha : Smooth a) : j (mark A ha) = mark A (smooth_J ha) := rot_mark ha
private lemma k_mark (ha : Smooth a) : k (mark A ha) = mark A (smooth_K ha) := invRot_mark ha
private lemma c_mark (ha : Smooth a) : c (mark A ha) = mark A (smooth_Dc ha) := conjugate_mark ha

private lemma kj (u : Ω A q) : k (j u) = u := invRot_rot u
private lemma jk (u : Ω A q) : j (k u) = u := rot_invRot u
private lemma k_sign (u : Ω A q) : k u = (-1:ℝ)^q • j u := invRot_scale u
private lemma describe (u : Ω A q) : c u = j (e (k u)) := rfl

private lemma ee (u : Ω A q) : e (e u) = 0 := by
  obtain ⟨a,ha,rfl⟩ := exists_mark u
  rw [e_mark,e_mark,mark_zero,extDeriv_extDeriv ha (by simp <;> decide)]
  intro U g hg x hx v
  rfl

private lemma cc (u : Ω A q) : c (c u) = 0 := by
  rw [describe,describe,kj,ee,map_zero]

private lemma ec (u : Ω A q) : e (c u) = -c (e u) := by
  obtain ⟨a,ha,rfl⟩ := exists_mark u
  rw [c_mark,e_mark,e_mark,c_mark]
  have h : mark A (a:= -Dc (extDeriv a)) (smooth_Dc (smooth_der ha)).neg =
      -mark A (smooth_Dc (smooth_der ha)) := rfl
  rw [← h,mark_eq]
  exact ddc_tangent ha

private lemma ce (u : Ω A q) : c (e u) = -e (c u) := by rw [ec,neg_neg]

private lemma kc (u : Ω A q) : k (c u) = e (k u) := by rw [describe,kj]
private lemma cj (u : Ω A q) : c (j u) = j (e u) := by rw [describe,kj]

private lemma jc (u : Ω A q) : j (c u) = -e (j u) := by
  have h := kc u
  rw [k_sign,k_sign,map_smul,pow_succ,mul_smul,neg_one_smul] at h
  exact neg_eq_iff_eq_neg.mp (smul_right_injective _ (pow_ne_zero q (neg_ne_zero.mpr
    (one_ne_zero : (1:ℝ) ≠ 0))) h)

private lemma ck (u : Ω A q) : c (k u) = -k (e u) := by
  rw [k_sign,k_sign,map_smul,cj,pow_succ,mul_smul,neg_one_smul,smul_neg,neg_neg]

end Review06.Kahler
end


-- PoissonExact
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Forms Review06.Hyper
variable {A : Variety}

private abbrev Lowering (A : Variety) := ∀ q : ℕ, Ω A (q+2) →ₗ[ℝ] Ω A q

private def codiff (L : Lowering A) : ∀ q, Ω A (q+1) →ₗ[ℝ] Ω A q
  | 0 => (L 0).comp c
  | q+1 => (L (q+1)).comp c - c.comp (L q)

private def lap (L : Lowering A) (q : ℕ) : Ω A (q+1) →ₗ[ℝ] Ω A (q+1) :=
  e.comp (codiff L q)

private def Ex (A : Variety) : ∀ q : ℕ, Ω A q → Prop
  | 0, u => u = 0
  | q+1, u => ∃ v : Ω A q, e v = u

private lemma codiff_conj (L : Lowering A) (u : Ω A (q+1)) :
    codiff L (q+1) (c u) = - c (codiff L q u) := by
  cases q <;> simp only [codiff,LinearMap.sub_apply,LinearMap.comp_apply,cc,map_zero,
    map_sub,sub_zero,zero_sub]

private lemma lap_conj (L : Lowering A) (u : Ω A (q+1)) :
    lap L (q+1) (c u) = c (lap L q u) := by
  change e (codiff L (q+1) (c u)) = c (e (codiff L q u))
  rw [codiff_conj,map_neg,ce]

private lemma exact_conj {u : Ω A (q+1)} (h : Ex A (q+1) u) : Ex A (q+2) (c u) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨-c v,by rw [map_neg,ce]⟩

private lemma co_closed (L : Lowering A) {u : Ω A (q+1)} (h : c u = 0) :
    Ex A q (j (codiff L q u)) := by
  cases q with
  | zero =>
    change j (L 0 (c u)) = 0
    rw [h,map_zero,map_zero]
  | succ r =>
    refine ⟨j (L r u),?_⟩
    change e (j (L r u)) = j (L (r+1) (c u) - c (L r u))
    rw [h,map_zero,zero_sub,map_neg,jc,neg_neg]

private def Poisson (L : Lowering A) : Prop :=
  ∀ q : ℕ, ∀ a : Ω A (q+1), Ex A (q+1) a →
     (∃ b, Ex A (q+1) b ∧ lap L q b = a) ∧ (lap L q a = 0 → a = 0)

private theorem primitive_of_poisson {L : Lowering A} (G : Poisson L) {a : Ω A (q+1)}
    (ha : Ex A (q+1) a) (ca : c a = 0) :
    ∃ u : Ω A q, e u = a ∧ Ex A q (j u) := by
  obtain ⟨b,hb,sol⟩ := (G q a ha).1
  have cb := (G (q+1) (c b) (exact_conj hb)).2 (by rw [lap_conj,sol,ca])
  exact ⟨codiff L q b,sol,co_closed L cb⟩

end Review06.Kahler
end


-- MixedPrimitive
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Forms Review06.Hyper
variable {A : Variety} {L : Lowering A}

private lemma inv_exact {u : Ω A q} (h : Ex A q (j u)) : Ex A q (k u) := by
  rw [k_sign]
  cases q with
  | zero =>
    change j u = 0 at h
    change (-1:ℝ)^0 • j u = 0
    rw [h,smul_zero]
  | succ r =>
    obtain ⟨v,hv⟩ := h
    exact ⟨(-1:ℝ)^(r+1) • v,by rw [map_smul,hv]⟩

private lemma rotated_prim {u : Ω A q} (h : Ex A q (j u)) :
    ∃ w : Ω A q, e w = k (e u) ∧ Ex A q (j w) := by
  have hk := inv_exact h
  cases q with
  | zero =>
    change k u = 0 at hk
    refine ⟨0,?_,?_⟩
    · rw [← neg_neg (k (e u)),← ck,hk,map_zero,map_zero,neg_zero]
    · exact map_zero j
  | succ r =>
    obtain ⟨v,hv⟩ := hk
    refine ⟨c v,?_, -j v,?_⟩
    · rw [ec,hv,ck,neg_neg]
    · rw [jc,map_neg]

private lemma mixed_primitive (G : Poisson L) {a : Ω A (q+1)}
    (h : (Ex A (q+1) a ∧ e (j a) = 0) ∨ (e a = 0 ∧ Ex A (q+1) (j a))) :
    ∃ u : Ω A q, e u = a ∧ Ex A q (j u) := by
  rcases h with ⟨ex,cl⟩ | ⟨cl,ex⟩
  · apply primitive_of_poisson G ex
    rw [describe,k_sign,map_smul,cl,smul_zero,map_zero]
  · obtain ⟨u,hu,hv⟩ := primitive_of_poisson G ex (by rw [cj,cl,map_zero])
    obtain ⟨w,hw,ev⟩ := rotated_prim hv
    rw [hu,kj] at hw
    exact ⟨w,hw,ev⟩

private lemma mixed_rep (G : Poisson L) {a : Ω A q} (ha : e a = 0) :
    ∃ u : Ω A q, e (j u) = 0 ∧ Ex A q (a-u) := by
  have ex : Ex A (q+1) (e (j a)) := ⟨j a,rfl⟩
  obtain ⟨v,hv,ev⟩ := primitive_of_poisson G ex (by rw [ce,cj,ha,map_zero,map_zero,neg_zero])
  refine ⟨a - k v,?_,?_⟩
  · rw [map_sub,jk,map_sub,hv,sub_self]
  · rw [sub_sub_cancel]
    exact inv_exact ev

end Review06.Kahler
end


-- MarkedForms
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Forms Review06.Hyper
variable {A : Variety} {a b : Form A q}

private lemma mark_rotate (ha : Smooth a) (hb : Smooth b) :
    j (mark A ha) = mark A hb ↔ Rotate A a b := by
  rw [j_mark,mark_eq]
  constructor
  · intro h U g hg x hx v
    exact (h _ _ hg _ hx v).symm.trans (J_rotates a _ _ hg _ hx v)
  · intro h U g hg x hx v
    exact (J_rotates a _ _ hg _ hx v).trans (h _ _ hg _ hx v).symm

private lemma mark_der {u : Form A (q+1)} (ha : Smooth a) (hu : Smooth u) :
    e (mark A ha) = mark A hu ↔ Der A a u := by
  rw [e_mark,eq_comm,mark_eq]
  rfl

private lemma mark_closed (ha : Smooth a) : e (mark A ha) = 0 ↔ Closed A a := by
  rw [e_mark,mark_zero]
  rfl

private lemma mark_exact {u : Form A (q+1)} (hu : Smooth u) :
    Ex A (q+1) (mark A hu) ↔ Exact A (q+1) u := by
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨a,ha,rfl⟩ := exists_mark v
    exact ⟨a,ha,(mark_der ha hu).mp hv⟩
  · rintro ⟨a,ha,e⟩
    exact ⟨mark A ha,(mark_der ha hu).mpr e⟩

private lemma from_exact {v : Ω A q} (h : Ex A q v) :
    ∃ b : Form A q, ∃ hb : Smooth b, mark A hb = v ∧ Exact A q b := by
  cases q with
  | zero =>
    change v = 0 at h
    exact ⟨0,contDiff_const,h.symm,rfl⟩
  | succ r =>
    obtain ⟨a,ha,rfl⟩ := exists_mark v
    exact ⟨a,ha,rfl,(mark_exact ha).mp h⟩

private lemma from_difference (ha : Smooth a) {u : Ω A q} (h : Ex A q (mark A ha - u)) :
    ∃ b : Form A q, ∃ hb : Smooth b, mark A hb = u ∧ Exact A q (a-b) := by
  obtain ⟨w,hw,ew,ex⟩ := from_exact h
  refine ⟨a-w,ha.sub hw,?_,?_⟩
  · rw [mark_sub ha hw,ew,sub_sub_cancel]
  · rw [sub_sub_cancel]
    exact ex

end Review06.Kahler
end


-- LaplaceToMixed
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Forms Review06.Hyper

private theorem mixed_from_laplace (h : ∀ A : Variety, ∃ L : Lowering A, Poisson L) : Mixed := by
  intro A q
  obtain ⟨L,G⟩ := h A
  constructor
  · intro a ha ca
    obtain ⟨t,ct,et⟩ := mixed_rep G ((mark_closed ha).mpr ca)
    obtain ⟨u,hu,rfl,ex⟩ := from_difference ha et
    rw [j_mark,mark_closed] at ct
    exact ⟨u,J u,hu,smooth_J hu,J_rotates u,ct,ex⟩
  · intro a b ha hb r ab
    have hrot := (mark_rotate ha hb).mpr r
    have aux : (Ex A (q+1) (mark A ha) ∧ e (j (mark A ha)) = 0) ∨
        (e (mark A ha) = 0 ∧ Ex A (q+1) (j (mark A ha))) := by
      rwa [hrot,mark_closed,mark_closed,mark_exact,mark_exact]
    obtain ⟨t,dt,et⟩ := mixed_primitive G aux
    obtain ⟨u,hu,rfl⟩ := exists_mark t
    obtain ⟨v,hv,hj,ev⟩ := from_exact et
    exact ⟨u,v,hu,hv,(mark_rotate hu hv).mp hj.symm,(mark_der hu ha).mp dt,ev⟩

private theorem classical_from_laplace (h : ∀ A : Variety, ∃ L : Lowering A, Poisson L) :
    Review06.Forms.ClassicalMixed := by
  intro n d X hx q
  cases q with
  | zero => exact mixed_from_laplace h ⟨n,d,X,hx⟩ 0
  | succ r => exact mixed_from_laplace h ⟨n,d,X,hx⟩ (r+1)

end Review06.Kahler
end


-- ProjectGram
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open scoped RealInnerProductSpace InnerProduct
open ContinuousLinearMap
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def gram (Q : E →L[ℝ] E) : E →L[ℝ] E :=
  (Q.comp (adjoint Q)) + (adjoint (1-Q)).comp (1-Q)

private lemma gram_energy (Q : E →L[ℝ] E) (v : E) :
    ⟪v, gram Q v⟫ = ⟪(adjoint Q) v,(adjoint Q) v⟫ + ⟪(1-Q) v,(1-Q) v⟫ := by
  rw [gram,_root_.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,inner_add_right,adjoint_inner_right,← adjoint_inner_left]

private lemma gram_ne (Q : E →L[ℝ] E) {v : E} (h : gram Q v = 0) : v = 0 := by
  have g := gram_energy Q v
  rw [h,inner_zero_right] at g
  have ht : (adjoint Q) v = 0 := by
    rw [← inner_self_eq_zero (𝕜:=ℝ)]
    exact le_antisymm (by linarith only [g,real_inner_self_nonneg (x:=(1-Q) v)])
      real_inner_self_nonneg
  have hw : (1-Q) v = 0 := by
    rw [ht,inner_zero_left,zero_add] at g
    exact inner_self_eq_zero.mp g.symm
  have he : v = Q v := sub_eq_zero.mp hw
  have k := adjoint_inner_left Q v v
  rw [ht,inner_zero_left,← he] at k
  exact inner_self_eq_zero.mp k.symm

private lemma gram_bij (Q : E →L[ℝ] E) : Function.Bijective (gram Q).toLinearMap := by
  have inj : Function.Injective (gram Q).toLinearMap := by
    intro x y he
    exact sub_eq_zero.mp (gram_ne Q (v:=x-y) (by rw [map_sub]; exact sub_eq_zero.mpr he))
  exact ⟨inj,(LinearMap.injective_iff_surjective).mp inj⟩

private lemma gram_inv (Q : E →L[ℝ] E) : (gram Q).IsInvertible :=
  ⟨(LinearEquiv.ofBijective _ (gram_bij Q)).toContinuousLinearEquiv,rfl⟩

private def orth (Q : E →L[ℝ] E) : E →L[ℝ] E := Q.comp ((adjoint Q).comp (gram Q).inverse)

private lemma orth_val (Q : E →L[ℝ] E) (v : E) :
    orth Q v = Q ((adjoint Q) ((gram Q).inverse v)) := rfl

private lemma orth_pair (Q : E →L[ℝ] E) (v w : E) (hw : Q w = w) :
    ⟪w,orth Q v⟫ = ⟪w,v⟫ := by
  have hv : v = gram Q ((gram Q).inverse v) := (gram_inv Q).inverse_apply_eq.mp rfl
  have fw : (1-Q) w = 0 := sub_eq_zero.mpr hw.symm
  conv => rhs; rw [hv]
  rw [gram,_root_.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,inner_add_right,adjoint_inner_right,fw,inner_zero_left,add_zero]
  rfl

end Review06.Kahler
end


-- SmoothGram
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open scoped RealInnerProductSpace
open ContinuousLinearMap
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

private lemma adjoint_smooth {Q : B → E →L[ℝ] E} (hQ : ContDiff ℝ ∞ Q) :
    ContDiff ℝ ∞ (fun x => adjoint (Q x)) := by
  let t : (E →L[ℝ] E) →ₗ[ℝ] (E →L[ℝ] E) :=
    { toFun := adjoint
      map_add' := fun v w => map_add adjoint v w
      map_smul' := by
        intro s v
        simp }
  exact t.toContinuousLinearMap.contDiff.comp hQ

private lemma gram_smooth {Q : B → E →L[ℝ] E} (hQ : ContDiff ℝ ∞ Q) :
    ContDiff ℝ ∞ (fun x => gram (Q x)) := by
  have hc : ContDiff ℝ ∞ (fun x => (1 : E →L[ℝ] E) - Q x) := contDiff_const.sub hQ
  exact (hQ.clm_comp (adjoint_smooth hQ)).add ((adjoint_smooth hc).clm_comp hc)

private lemma gram_inverse_smooth {Q : B → E →L[ℝ] E} (hQ : ContDiff ℝ ∞ Q) :
    ContDiff ℝ ∞ (fun x => (gram (Q x)).inverse) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (gram_inv (Q x)).contDiffAt_map_inverse.comp x (gram_smooth hQ).contDiffAt

private lemma orth_smooth {Q : B → E →L[ℝ] E} (hQ : ContDiff ℝ ∞ Q) :
    ContDiff ℝ ∞ (fun x => orth (Q x)) :=
  hQ.clm_comp ((adjoint_smooth hQ).clm_comp (gram_inverse_smooth hQ))

end Review06.Kahler
end


-- MetricField
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper
open scoped RealInnerProductSpace
open ContinuousLinearMap

private abbrev Hilb (n : ℕ) := EuclideanSpace ℂ (Fin (n+1) × Fin (n+1))
private abbrev Index (n : ℕ) := Fin (Module.finrank ℝ (Hilb n))

private def flat (n : ℕ) : Hilb n ≃L[ℝ] HSpace n :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ => ℂ)

private def standard (n : ℕ) : OrthonormalBasis (Index n) ℝ (Hilb n) :=
  stdOrthonormalBasis ℝ (Hilb n)

private structure Ret (A : Variety) where
  f : HSpace A.N → HSpace A.N
  sm : ContDiff ℝ ∞ f
  fixed : ∀ x ∈ A.X, f x = x
  into : ∀ x ∈ A.X, ∀ᶠ y in 𝓝 x, f y ∈ A.X

variable {A : Variety}
variable (R : Ret A)

private def Q (x : HSpace A.N) : Hilb A.N →L[ℝ] Hilb A.N :=
  (flat A.N).symm.toContinuousLinearMap.comp
    ((fderiv ℝ R.f x).comp (flat A.N).toContinuousLinearMap)

private lemma Q_smooth : ContDiff ℝ ∞ (Q R) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ R.f) := R.sm.fderiv_right (by simp)
  exact (contDiff_const (c:=(flat A.N).symm.toContinuousLinearMap)).clm_comp
    (hd.clm_comp contDiff_const)

private def field (i : Index A.N) (x : HSpace A.N) : HSpace A.N :=
  flat A.N (orth (Q R x) (standard A.N i))

private lemma field_smooth (i : Index A.N) : ContDiff ℝ ∞ (field R i) :=
  (flat A.N).contDiff.comp ((orth_smooth (Q_smooth R)).clm_apply contDiff_const)

private lemma field_range (i : Index A.N) (x : HSpace A.N) :
    ∃ v, fderiv ℝ R.f x v = field R i x := by
  unfold field
  rw [orth_val]
  refine ⟨flat A.N ((adjoint (Q R x)) ((gram (Q R x)).inverse (standard A.N i))),?_⟩
  simp only [Q,comp_apply,ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply]

end Review06.Kahler
end


-- RetractionTangent
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open FiniteCycleTemplates.W863ProjectiveAtlas (exists_center)
open FiniteCycleTemplates.W863HolomorphicCharts (projected lifted)
variable {A : Variety} (R : Ret A)

private def Tan (x v : HSpace A.N) : Prop := fderiv ℝ R.f x v = v

private lemma lift_tan {U : Set (HChartSpace A.d)} {g : HChartSpace A.d → CVector A.N}
    (hg : HolLiftInto A.X U g) {p} (hp : p ∈ U) (v : HChartSpace A.d) :
    Tan R (projPt (g p)) (fderiv ℝ (fun y => projPt (g y)) p v) := by
    let f := fun y => projPt (g y)
    have he : R.f ∘ f =ᶠ[𝓝 p] f :=
      Filter.mem_of_superset (hg.1.mem_nhds hp) fun y hy => R.fixed _ (hg.2.2 y hy).2
    have df : DifferentiableAt ℝ f p :=
      ((projected hg p hp).contDiffAt (hg.1.mem_nhds hp)).differentiableAt (by simp)
    have e := he.fderiv_eq (𝕜:=ℝ)
    rw [fderiv_comp p (R.sm.differentiable (by simp) _) df] at e
    exact DFunLike.congr_fun e v

private lemma tangent_chart {x} (hx : x ∈ A.X) :
    ∃ U g, HolLiftInto (d:=A.d) A.X U g ∧ ∃ p ∈ U, projPt (g p) = x ∧
      ∀ v, ∃ w, fderiv ℝ (fun y => projPt (g y)) p w = fderiv ℝ R.f x v := by
  obtain ⟨b,base⟩ := exists_center A.smooth ⟨x,hx⟩
  have ix : R.f x ∈ b.V := by
    rw [R.fixed _ hx]
    have h := b.base_mem
    rwa [base] at h
  have both : ∀ᶠ y in 𝓝 x, R.f y ∈ A.X ∩ b.V :=
    (R.into x hx).and (R.sm.continuous.continuousAt.preimage_mem_nhds (b.openV.mem_nhds ix))
  have sec := b.section_on both.self_of_nhds
  let u := b.coord ∘ R.f
  have cont : ContinuousAt u x :=
    (b.continuousCoord _ both.self_of_nhds).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨R.sm.continuous.continuousAt,both⟩)
  have same : b.geom ∘ u =ᶠ[𝓝 x] R.f :=
    both.mono fun _ h => (b.section_on h).2
  have du := lifted (v:=u) b.lift sec.1 R.sm.contDiffAt cont same (b.injective _ sec.1)
  have dg := (projected b.lift).differentiableOn (by simp) |>.differentiableAt
    (x:=u x) (b.lift.1.mem_nhds sec.1)
  have he := same.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp (f:=u) (g:=b.geom) x dg (du.differentiableAt (by simp))] at he
  refine ⟨b.U,b.z,b.lift,u x,sec.1,sec.2.trans (R.fixed x hx),?_⟩
  exact fun v => ⟨fderiv ℝ u x v,DFunLike.congr_fun he v⟩

private lemma image_tan {x} (hx : x ∈ A.X) (v : HSpace A.N) :
    Tan R x (fderiv ℝ R.f x v) := by
  obtain ⟨U,g,hg,p,hp,rfl,f⟩ := tangent_chart R hx
  obtain ⟨w,hw⟩ := f v
  rw [← hw]
  exact lift_tan R hg hp w

end Review06.Kahler
end


-- AlignedField
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} (R : Ret A)
variable {x v : HSpace A.N}

private lemma field_tangent (hx : x ∈ A.X) (i : Index A.N) : Tan R x (field R i x) := by
  obtain ⟨w,hw⟩ := field_range R i x
  rw [← hw]
  exact image_tan R hx w

private lemma turn_tangent (hx : x ∈ A.X) (hv : Tan R x v) : Tan R x (turn x v) := by
  obtain ⟨U,g,hg,p,hp,rfl,all⟩ := tangent_chart R hx
  obtain ⟨w,hw⟩ := all v
  rw [← hw.trans hv,lift_turn hg hp]
  exact lift_tan R hg hp _

private lemma exchange (S : Ret A) (hx : x ∈ A.X) (hv : Tan R x v) : Tan S x v := by
  obtain ⟨U,g,hg,p,hp,rfl,all⟩ := tangent_chart R hx
  obtain ⟨w,hw⟩ := all v
  rw [← hw.trans hv]
  exact lift_tan S hg hp _

private lemma agree_on_tangents {a b : Form A q} (he : Agree A a b) (hx : x ∈ A.X)
    (w : Fin q → HSpace A.N) (hw : ∀ i, Tan R x (w i)) : a x w = b x w := by
  obtain ⟨U,g,hg,p,hp,rfl,all⟩ := tangent_chart R hx
  choose f hf using fun i => all (w i)
  have e : (fun i => fderiv ℝ (fun y => projPt (g y)) p (f i)) = w :=
    funext fun i => (hf i).trans (hw i)
  have t := he _ _ hg p hp f
  unfold EvalAt at t
  rwa [e] at t

private def metric (v w : HSpace n) : ℝ := ⟪(flat n).symm v,(flat n).symm w⟫

private lemma metric_field (hv : Tan R x v) (i : Index A.N) :
    metric v (field R i x) = ⟪(flat A.N).symm v,standard A.N i⟫ := by
  have h : Q R x ((flat A.N).symm v) = (flat A.N).symm v := by
    unfold Tan at hv
    simp only [Q,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply,hv]
  rw [metric,field,ContinuousLinearEquiv.symm_apply_apply]
  exact orth_pair _ _ _ h

private lemma field_unique (S : Ret A) (hx : x ∈ A.X) (i : Index A.N) :
    field R i x = field S i x := by
  let w := field R i x - field S i x
  have h : Tan R x w := by
    unfold Tan w
    rw [map_sub,show fderiv ℝ R.f x (field R i x) = _ from field_tangent R hx i,
      show fderiv ℝ R.f x (field S i x) = _ from exchange S R hx (field_tangent S hx i)]
  have es := (metric_field R h i).trans (metric_field S (exchange R S hx h) i).symm
  have hz : ⟪(flat A.N).symm w,(flat A.N).symm w⟫ = 0 := by
    conv => lhs; rhs; rw [show w = field R i x - field S i x from rfl,map_sub]
    rw [inner_sub_right,sub_eq_zero]
    exact es
  exact sub_eq_zero.mp ((map_eq_zero_iff _ (flat A.N).symm.injective).mp (inner_self_eq_zero.mp hz))

end Review06.Kahler
end


-- TightFrame
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} (R : Ret A)
variable {x v : HSpace A.N}

private def projectedVector (x v : HSpace A.N) : HSpace A.N :=
  flat A.N (orth (Q R x) ((flat A.N).symm v))

private lemma projected_range (x v : HSpace A.N) :
    ∃ w, fderiv ℝ R.f x w = projectedVector R x v := by
  unfold projectedVector
  rw [orth_val]
  refine ⟨flat A.N ((ContinuousLinearMap.adjoint (Q R x))
    ((gram (Q R x)).inverse ((flat A.N).symm v))),?_⟩
  simp only [Q,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]

private lemma projected_fixed (hx : x ∈ A.X) (hv : Tan R x v) : projectedVector R x v = v := by
  obtain ⟨u,hu⟩ := projected_range R x v
  let w := projectedVector R x v - v
  have h : Tan R x w := by
    unfold Tan w
    rw [map_sub,← hu,show fderiv ℝ R.f x (fderiv ℝ R.f x u) = _ from image_tan R hx u,
      show fderiv ℝ R.f x v = v from hv]
  have hw : Q R x ((flat A.N).symm w) = (flat A.N).symm w := by
    unfold Tan at h
    simp only [Q,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply,h]
  have hz : ⟪(flat A.N).symm w,(flat A.N).symm w⟫ = 0 := by
    conv => lhs; rhs; rw [show w = projectedVector R x v - v from rfl,map_sub]
    rw [inner_sub_right,sub_eq_zero,projectedVector,ContinuousLinearEquiv.symm_apply_apply]
    exact orth_pair _ _ _ hw
  exact sub_eq_zero.mp ((map_eq_zero_iff _ (flat A.N).symm.injective).mp (inner_self_eq_zero.mp hz))

private theorem frame_sum (hx : x ∈ A.X) (hv : Tan R x v) :
    ∑ i, metric v (field R i x) • field R i x = v := by
  calc
    _ = flat A.N (orth (Q R x) (∑ i, ((standard A.N).repr ((flat A.N).symm v)) i •
        standard A.N i)) := by
      simp only [map_sum,map_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [metric_field R hv i,OrthonormalBasis.repr_apply_apply,real_inner_comm]
      rfl
    _ = v := by
      rw [OrthonormalBasis.sum_repr]
      exact projected_fixed R hx hv

end Review06.Kahler
end


-- Insertion
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open ContinuousAlternatingMap
variable {A : Variety}

private def insertField (f : HSpace n → HSpace n) (a : AmbientForm (HSpace n) (q+1)) :
    AmbientForm (HSpace n) q :=
  fun x => (a x).curryLeft (f x)

private lemma insert_eval (f : HSpace n → HSpace n) (a : AmbientForm (HSpace n) (q+1)) (x : HSpace n)
    (v : Fin q → HSpace n) : insertField f a x v = a x (Fin.cons (f x) v) := rfl

private lemma insert_smooth {f : HSpace n → HSpace n} {a : AmbientForm (HSpace n) (q+1)}
    (hf : ContDiff ℝ ∞ f) (ha : Smooth a) : Smooth (insertField f a) :=
  by
    let l := (ContinuousAlternatingMap.curryLeftLI
      (𝕜:=ℝ) (E:=HSpace n) (F:=ℂ) (n:=q)).toContinuousLinearMap
    exact (l.contDiff.comp ha).clm_apply hf

private lemma insert_congr (R : Ret A) {f : HSpace A.N → HSpace A.N} {a b : Form A (q+1)}
    (hf : ∀ x ∈ A.X, Tan R x (f x)) (he : Agree A a b) :
    Agree A (insertField f a) (insertField f b) := by
  intro U g hg p hp v
  unfold EvalAt
  rw [insert_eval,insert_eval]
  have ix := (hg.2.2 p hp).2
  apply agree_on_tangents R he ix
  intro i
  cases i using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using hf _ ix
  | succ j => simpa only [Fin.cons_succ] using lift_tan R hg hp (v j)

private def insertion (R : Ret A) (q : ℕ) (f : HSpace A.N → HSpace A.N) (df : ContDiff ℝ ∞ f)
    (hf : ∀ x ∈ A.X, Tan R x (f x)) : Operation A (q+1) q where
  op := insertField f
  smooth := insert_smooth df
  add := fun _ _ => rfl
  smul := fun _ {_} _ => rfl
  congr := fun _ _ => insert_congr R hf

private lemma inserted_mark (R : Ret A) (f : HSpace A.N → HSpace A.N) (df : ContDiff ℝ ∞ f)
    (hf : ∀ x ∈ A.X, Tan R x (f x)) {a : Form A (q+1)} (ha : Smooth a) :
    descend (insertion R q f df hf) (mark A ha) = mark A (insert_smooth df ha) :=
  actOn_mark (insertion R q f df hf) ha

end Review06.Kahler
end


-- LefschetzContraction
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} (R : Ret A)

private lemma spin_smooth {f : HSpace n → HSpace n} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => turn x (f x)) := by
  let t : HSpace n →ₗ[ℝ] (HSpace n →L[ℝ] HSpace n) :=
    { toFun := fun x => (turn x).restrictScalars ℝ
      map_add' := by
        intro x y
        apply ContinuousLinearMap.ext
        intro v
        exact DFunLike.congr_fun (map_add (turnFamily n) x y) v
      map_smul' := by
        intro r x
        apply ContinuousLinearMap.ext
        intro v
        exact DFunLike.congr_fun (map_smul ((turnFamily n).restrictScalars ℝ) r x) v }
  exact t.toContinuousLinearMap.contDiff.clm_apply h

private def inward (q : ℕ) (i : Index A.N) : Ω A (q+1) →ₗ[ℝ] Ω A q :=
  descend (insertion R q (field R i) (field_smooth R i) (fun _ hx => field_tangent R hx i))

private def inwardJ (q : ℕ) (i : Index A.N) : Ω A (q+1) →ₗ[ℝ] Ω A q :=
  descend (insertion R q (fun x => turn x (field R i x)) (spin_smooth (field_smooth R i))
    (fun _ hx => turn_tangent R hx (field_tangent R hx i)))

private def lower : Lowering A :=
  fun q => (2:ℝ)⁻¹ • ∑ i : Index A.N, (inwardJ R q i).comp (inward R (q+1) i)

private lemma inward_eval (i : Index A.N) {a : Form A (q+1)} (ha : Smooth a)
    (p : TestPoint A q) :
    (inward R q i (mark A ha)).val p =
      let x := projPt (p.g p.x)
      let v := fun l => fderiv ℝ (fun y => projPt (p.g y)) p.x (p.v l)
      a x (Fin.cons (field R i x) v) := by
  rw [inward,inserted_mark]
  rfl

private lemma inwardJ_eval (i : Index A.N) {a : Form A (q+1)} (ha : Smooth a)
    (p : TestPoint A q) :
    (inwardJ R q i (mark A ha)).val p =
      let x := projPt (p.g p.x)
      let v := fun l => fderiv ℝ (fun y => projPt (p.g y)) p.x (p.v l)
      a x (Fin.cons (turn x (field R i x)) v) := by
  rw [inwardJ,inserted_mark]
  rfl

private lemma inward_independent (S : Ret A) (q : ℕ) (i : Index A.N) :
    inward R q i = inward S q i := by
  apply LinearMap.ext
  intro u
  obtain ⟨a,ha,rfl⟩ := exists_mark u
  apply Subtype.ext
  funext p
  rw [inward_eval,inward_eval]
  dsimp only
  rw [field_unique R S (p.hg.2.2 p.x p.hx).2 i]

private lemma inwardJ_independent (S : Ret A) (q : ℕ) (i : Index A.N) :
    inwardJ R q i = inwardJ S q i := by
  apply LinearMap.ext
  intro u
  obtain ⟨a,ha,rfl⟩ := exists_mark u
  apply Subtype.ext
  funext p
  rw [inwardJ_eval,inwardJ_eval]
  dsimp only
  rw [field_unique R S (p.hg.2.2 p.x p.hx).2 i]

private theorem lower_independent (S : Ret A) : lower R = lower S := by
  funext q
  unfold lower
  simp only [inward_independent R S,inwardJ_independent R S]

end Review06.Kahler
end


-- RawLaplace
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} (R : Ret A)

private def pairInsert (i : Index A.N) (a : Form A (q+2)) : Form A q :=
  insertField (fun x => turn x (field R i x)) (insertField (field R i) a)

private lemma pair_smooth (i : Index A.N) {a : Form A (q+2)} (ha : Smooth a) :
    Smooth (pairInsert R i a) :=
  insert_smooth (spin_smooth (field_smooth R i)) (insert_smooth (field_smooth R i) ha)

private lemma pair_mark (i : Index A.N) {a : Form A (q+2)} (ha : Smooth a) :
    ((inwardJ R q i).comp (inward R (q+1) i)) (mark A ha) = mark A (pair_smooth R i ha) := by
  rw [LinearMap.comp_apply,inwardJ,inward,inserted_mark,inserted_mark]
  rfl

private def rawLower (a : Form A (q+2)) : Form A q :=
  (2:ℝ)⁻¹ • ∑ i : Index A.N, pairInsert R i a

private lemma combine_sum {ι : Type} {f : ι → Form A q} (hf : ∀ i, Smooth (f i))
    (t : Finset ι) : ∃ h : Smooth (∑ i ∈ t, f i), mark A h = ∑ i ∈ t, mark A (hf i) := by
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    exact ⟨contDiff_const,rfl⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    obtain ⟨h,e⟩ := ih
    exact ⟨(hf i).add h,by rw [mark_add (hf i) h,e]⟩

private lemma raw_smooth {a : Form A (q+2)} (ha : Smooth a) : Smooth (rawLower R a) := by
  obtain ⟨h,_⟩ := combine_sum (A:=A) (fun i => pair_smooth R i ha) Finset.univ
  exact contDiff_const.smul h

private lemma lower_mark {a : Form A (q+2)} (ha : Smooth a) :
    lower R q (mark A ha) = mark A (raw_smooth R ha) := by
  obtain ⟨h,he⟩ := combine_sum (A:=A) (fun i => pair_smooth R i ha) Finset.univ
  rw [lower,LinearMap.smul_apply,LinearMap.sum_apply]
  simp only [pair_mark]
  rw [← he]
  exact (mark_scale (2:ℝ)⁻¹ h).symm

private def rawDelta : ∀ q, Form A (q+1) → Form A (q+1)
  | 0, a => extDeriv (rawLower R (Dc a))
  | _q+1, a => extDeriv (rawLower R (Dc a) - Dc (rawLower R a))

private lemma delta_smooth {a : Form A (q+1)} (ha : Smooth a) : Smooth (rawDelta R q a) := by
  cases q with
  | zero => exact smooth_der (raw_smooth R (smooth_Dc ha))
  | succ r =>
    exact smooth_der ((raw_smooth R (smooth_Dc ha)).sub (smooth_Dc (raw_smooth R ha)))

private lemma delta_mark {a : Form A (q+1)} (ha : Smooth a) :
    lap (lower R) q (mark A ha) = mark A (delta_smooth R ha) := by
  cases q with
  | zero =>
    rw [lap,LinearMap.comp_apply,codiff,LinearMap.comp_apply,c_mark,lower_mark,e_mark]
    rfl
  | succ r =>
    rw [lap,LinearMap.comp_apply,codiff,LinearMap.sub_apply,LinearMap.comp_apply,
      LinearMap.comp_apply,c_mark,lower_mark,lower_mark,c_mark,← mark_sub,e_mark]
    rfl

end Review06.Kahler
end


-- LaplaceCriterion
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms

private def ExactPDE (A : Variety) (R : Ret A) : Prop :=
  ∀ q : ℕ, ∀ a : Form A q, Smooth a →
    (∃ b : Form A q, Smooth b ∧
      Agree A (rawDelta R q (extDeriv b)) (extDeriv a)) ∧
    (Vanish A (rawDelta R q (extDeriv a)) → Vanish A (extDeriv a))

private lemma poisson_of_pde {A : Variety} (R : Ret A) (H : ExactPDE A R) : Poisson (lower R) := by
  intro q x ex
  obtain ⟨y,rfl⟩ := ex
  obtain ⟨a,ha,rfl⟩ := exists_mark y
  obtain ⟨⟨b,hb,h⟩,uniq⟩ := H q a ha
  constructor
  · refine ⟨e (mark A hb),⟨mark A hb,rfl⟩,?_⟩
    rw [e_mark,e_mark,delta_mark,mark_eq]
    exact h
  · rw [e_mark,delta_mark,mark_zero,mark_zero]
    exact uniq

private theorem mixed_from_pde (h : ∀ A : Variety, ∃ R : Ret A, ExactPDE A R) : Review06.Forms.ClassicalMixed := by
  apply classical_from_laplace
  intro A
  obtain ⟨R,H⟩ := h A
  exact ⟨lower R,poisson_of_pde R H⟩

end Review06.Kahler
end


-- PoissonPublic
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace

private def toRotation (n : ℕ) : HSpace n →L[ℝ] (HSpace n →L[ℝ] HSpace n) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => (turn x).restrictScalars ℝ
    map_add' := by
      intro x y
      apply ContinuousLinearMap.ext
      intro v
      exact DFunLike.congr_fun (map_add (turnFamily n) x y) v
    map_smul' := by
      intro r x
      apply ContinuousLinearMap.ext
      intro v
      exact DFunLike.congr_fun (map_smul ((turnFamily n).restrictScalars ℝ) r x) v }

end Review06.Kahler
end


-- FrobeniusMetric
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open scoped RealInnerProductSpace
private abbrev Ix (n : ℕ) := Fin (n+1)

private def frob (u v : HSpace n) := ∑ i, ∑ j, star (u (i,j)) * v (i,j)

private lemma metric_formula (u v : HSpace n) : metric u v = (frob u v).re := by
  rw [metric,PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [frob,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change inner ℝ (u (i,j)) (v (i,j)) = _
  rw [mul_comm]
  rfl

private lemma frob_smul_l (u v : HSpace n) (a : ℂ) :
    frob (a • u) v = star a * frob u v := by
  simp only [frob,Pi.smul_apply,smul_eq_mul,star_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma frob_smul_r (u v : HSpace n) (a : ℂ) : frob u (a • v) = a * frob u v := by
  simp only [frob,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm]

private lemma frob_sub_l (u v w : HSpace n) : frob (u-v) w = frob u w - frob v w := by
  simp only [frob,Pi.sub_apply,star_sub,sub_mul,Finset.sum_sub_distrib]

private lemma frob_sub_r (u v w : HSpace n) : frob u (v-w) = frob u v - frob u w := by
  simp only [frob,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

private def Herm (p : HSpace n) := ∀ i j, star (p (i,j)) = p (j,i)

private lemma proj_herm (z : CVector n) : Herm (projPt z) := by
  have hs : star (pairing z z) = pairing z z := by
    simp only [pairing,star_sum,star_mul,star_star]
  intro i j
  rw [projector_outer]
  simp only [outer,Pi.smul_apply,smul_eq_mul,star_mul,star_star,star_inv₀,hs]
  ring

private lemma frob_right (u v : HSpace n) {p : HSpace n} (h : Herm p) :
    frob (matrixProd u p) v = frob u (matrixProd v p) := by
  unfold Herm at h
  simp only [frob,matrixProd,star_sum,star_mul,h,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma frob_left (u v : HSpace n) {p : HSpace n} (h : Herm p) :
    frob (matrixProd p u) v = frob u (matrixProd p v) := by
  unfold Herm at h
  simp only [frob,matrixProd,star_sum,star_mul,h,Finset.sum_mul,Finset.mul_sum]
  conv => lhs; arg 2; ext; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma metric_skew {p : HSpace n} (hp : Herm p) (u v : HSpace n) :
    metric (turn p u) v = -metric u (turn p v) := by
  rw [metric_formula,metric_formula,turn_val,turn_val,frob_smul_l,frob_smul_r,frob_sub_l,
    frob_sub_r,frob_left _ _ hp,frob_right _ _ hp,Complex.star_def,Complex.conj_I,neg_mul,
    Complex.neg_re]

end Review06.Kahler
end


-- OffDiagonalMatrix
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Forms Review06.Hyper
variable {A : Variety}
private lemma mult_assoc (x y z : HSpace n) :
    matrixProd (matrixProd x y) z = matrixProd x (matrixProd y z) := by
  funext p
  simp only [matrixProd,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

private lemma mult_sub_r (x y z : HSpace n) :
    matrixProd x (y-z) = matrixProd x y - matrixProd x z := by
  funext p
  simp only [matrixProd,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

private lemma mult_sub_l (x y z : HSpace n) :
    matrixProd (x-y) z = matrixProd x z - matrixProd y z := by
  funext p
  simp only [matrixProd,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

private lemma idempotent {z : CVector n} (hz : z ≠ 0) :
    matrixProd (projPt z) (projPt z) = projPt z := by
  rw [projector_outer,matrix_left_smul,matrix_right_smul,matrix_outer,
    smul_smul (pairing z z)⁻¹ (pairing z z),inv_mul_cancel₀ (pairing_nonzero hz),one_smul]

private def Off (p v : HSpace n) : Prop := matrixProd p v + matrixProd v p = v

private lemma off_turn {p : HSpace n} (h : matrixProd p p = p) (v : HSpace n) :
    Off p (turn p v) := by
  rw [Off,turn_val,matrix_left_smul,matrix_right_smul,mult_sub_l,mult_sub_r,
      ← mult_assoc p p v,h,mult_assoc p v p,mult_assoc v p p,h,← smul_add]
  congr 1
  abel

private lemma off_commute {p u v : HSpace n} (hu : Off p u) (hv : Off p v) :
    matrixProd p (matrixProd u v) = matrixProd (matrixProd u v) p := by
  have a := eq_sub_of_add_eq hu
  have b := eq_sub_of_add_eq hv
  rw [← mult_assoc,a,mult_sub_l,mult_assoc u p v,b,mult_sub_r,sub_sub_cancel,mult_assoc]

private lemma double_turn_commute {p u v : HSpace n} (hu : Off p u) (hv : Off p v) :
    turn p (turn u v) = 0 := by
  rw [turn_val,turn_val,matrix_left_smul,matrix_right_smul,mult_sub_l,mult_sub_r,
    off_commute hu hv,off_commute hv hu,sub_self,smul_zero]

end Review06.Kahler
end


-- ParallelComplex
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Forms Review06.Hyper
variable {A : Variety} (R : Ret A)
variable {x v w : HSpace A.N}

private lemma tan_double (hx : x ∈ A.X) (hv : Tan R x v) : turn x (turn x v) = -v := by
  obtain ⟨U,g,hg,p,hp,rfl,all⟩ := tangent_chart R hx
  obtain ⟨u,hu⟩ := all v
  rw [← hu.trans hv,lift_turn hg hp,lift_turn hg hp,smul_smul,Complex.I_mul_I,neg_one_smul,map_neg]

include R in
private lemma Xherm (hx : x ∈ A.X) : Herm x := by
  obtain ⟨U,g,hg,p,hp,rfl,_⟩ := tangent_chart R hx
  exact proj_herm _

include R in
private lemma Xid (hx : x ∈ A.X) : matrixProd x x = x := by
  obtain ⟨U,g,hg,p,hp,rfl,_⟩ := tangent_chart R hx
  exact idempotent (hg.2.2 p hp).1

private lemma tan_off (hx : x ∈ A.X) (hv : Tan R x v) : Off x v := by
  have e : turn x (-turn x v) = v := by rw [map_neg,tan_double R hx hv,neg_neg]
  exact e ▸ off_turn (Xid R hx) (-turn x v)

private lemma covariant_complex (hx : x ∈ A.X) (hv : Tan R x v) (hw : Tan R x w)
    {u} (hu : Tan R x u) : metric (turn v w) u = 0 := by
  have hn := double_turn_commute (tan_off R hx hv) (tan_off R hx hw)
  have h := metric_skew (Xherm R hx) (turn v w) (turn x u)
  rw [hn,tan_double R hx hu] at h
  unfold metric at h ⊢
  simp only [map_zero,inner_zero_left,map_neg,inner_neg_right,neg_neg] at h
  exact h.symm

private lemma metric_turn (hx : x ∈ A.X) (hv : Tan R x v) (u : HSpace A.N) :
    metric (turn x u) (turn x v) = metric u v := by
  rw [metric_skew (Xherm R hx),tan_double R hx hv]
  simp only [metric,map_neg,inner_neg_right,neg_neg]

end Review06.Kahler
end


-- TangentProjection
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} (R : Ret A)

private def P (x : HSpace A.N) : HSpace A.N →L[ℝ] HSpace A.N :=
  (flat A.N).toContinuousLinearMap.comp
    ((orth (Q R x)).comp (flat A.N).symm.toContinuousLinearMap)

private lemma P_val (x v : HSpace A.N) : P R x v = projectedVector R x v := rfl

private lemma P_smooth : ContDiff ℝ ∞ (P R) :=
  (contDiff_const (c:=(flat A.N).toContinuousLinearMap)).clm_comp
    ((orth_smooth (Q_smooth R)).clm_comp contDiff_const)

variable {x : HSpace A.N} {v w : HSpace A.N}

private lemma P_tan (hx : x ∈ A.X) (v : HSpace A.N) : Tan R x (P R x v) := by
  obtain ⟨u,hu⟩ := projected_range R x v
  rw [P_val,← hu]
  exact image_tan R hx u

private lemma P_fixed (hx : x ∈ A.X) (hv : Tan R x v) : P R x v = v :=
  projected_fixed R hx hv

private lemma P_sq (hx : x ∈ A.X) (v : HSpace A.N) : P R x (P R x v) = P R x v :=
  P_fixed R hx (P_tan R hx v)

private lemma P_pair (hv : Tan R x v) (w : HSpace A.N) : metric v (P R x w) = metric v w := by
  have h : Q R x ((flat A.N).symm v) = (flat A.N).symm v := by
    unfold Tan at hv
    simp only [Q,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply,hv]
  rw [metric,metric,P_val,projectedVector,ContinuousLinearEquiv.symm_apply_apply]
  exact orth_pair _ _ _ h

private lemma metric_comm (v w : HSpace n) : metric v w = metric w v := real_inner_comm _ _

private lemma P_selfadjoint (hx : x ∈ A.X) (v w : HSpace A.N) :
    metric v (P R x w) = metric (P R x v) w := by
  rw [metric_comm,← P_pair R (P_tan R hx w) v,metric_comm,P_pair R (P_tan R hx v)]

private lemma P_zero (hx : x ∈ A.X) (h : ∀ u, Tan R x u → metric u v = 0) : P R x v = 0 := by
  have hz := (P_pair R (P_tan R hx v) v).trans (h _ (P_tan R hx v))
  exact (map_eq_zero_iff _ (flat A.N).symm.injective).mp (inner_self_eq_zero.mp hz)

private lemma P_turn_normal (hx : x ∈ A.X) (h : P R x v = 0) : P R x (turn x v) = 0 := by
  apply P_zero R hx
  intro u hu
  rw [← neg_neg (metric _ _),← metric_skew (Xherm R hx),← P_pair R (turn_tangent R hx hu),
    h,metric,map_zero,inner_zero_right,neg_zero]

private lemma P_turn_tan (hx : x ∈ A.X) (hv : Tan R x v) (hw : Tan R x w) :
    P R x (turn v w) = 0 := by
  apply P_zero R hx
  intro u hu
  rw [metric_comm]
  exact covariant_complex R hx hv hw hu

private lemma P_turn (hx : x ∈ A.X) (v : HSpace A.N) :
    P R x (turn x v) = turn x (P R x v) := by
  have hz := P_turn_normal R hx (v:=v-P R x v) (by rw [map_sub,P_sq R hx,sub_self])
  rw [map_sub,map_sub,P_fixed R hx (turn_tangent R hx (P_tan R hx v))] at hz
  exact sub_eq_zero.mp hz

end Review06.Kahler
end


-- ProjectionDerivative
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} (R : Ret A) {x v w : HSpace A.N}
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

private lemma tan_der_eq {f g : HSpace A.N → B} (hx : x ∈ A.X) (hv : Tan R x v)
    (df : DifferentiableAt ℝ f x) (dg : DifferentiableAt ℝ g x)
    (h : EqOn f g A.X) : fderiv ℝ f x v = fderiv ℝ g x v := by
  have same : f ∘ R.f =ᶠ[𝓝 x] g ∘ R.f := (R.into x hx).mono fun _ hy => h hy
  have he := same.fderiv_eq (𝕜:=ℝ)
  have dR := R.sm.differentiable (by simp) x
  rw [fderiv_comp x (by rwa [R.fixed x hx]) dR,
      fderiv_comp x (by rwa [R.fixed x hx]) dR,R.fixed x hx] at he
  have e := DFunLike.congr_fun he v
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    show fderiv ℝ R.f x v = v from hv] at e
  exact e

private def dP (x v : HSpace A.N) := fderiv ℝ (P R) x v

private lemma P_const_der (x v w : HSpace A.N) :
    fderiv ℝ (fun z => P R z w) x v = dP R x v w := by
  rw [fderiv_clm_apply ((P_smooth R).differentiable (by simp) x)
    (differentiableAt_const (c:=w)),fderiv_fun_const]
  simp [dP]

private lemma dP_tan (hx : x ∈ A.X) (hv : Tan R x v) (hw : Tan R x w) :
    P R x (dP R x v w) = 0 := by
  have dp := (P_smooth R).differentiable (by simp) x
  have dpw : DifferentiableAt ℝ (fun z => P R z w) x := dp.clm_apply (differentiableAt_const w)
  have e := tan_der_eq R hx hv (dp.clm_apply dpw) dpw (fun y hy => P_sq R hy w)
  rw [fderiv_clm_apply dp dpw,_root_.add_apply,ContinuousLinearMap.comp_apply,
    P_const_der,ContinuousLinearMap.flip_apply,P_fixed R hx hw] at e
  exact add_right_cancel (e.trans (zero_add _).symm)

private lemma P_spin_der {f : HSpace A.N → HSpace A.N} (df : DifferentiableAt ℝ f x)
    (v : HSpace A.N) :
    fderiv ℝ (fun y => turn y (f y)) x v =
      turn x (fderiv ℝ f x v) + turn v (f x) := by
  change fderiv ℝ (fun y => toRotation A.N y (f y)) x v = _
  rw [fderiv_clm_apply (toRotation A.N).differentiableAt df,
    (toRotation A.N).hasFDerivAt.fderiv]
  rfl

end Review06.Kahler
end


-- HorizontalForm
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open ContinuousAlternatingMap
variable {A : Variety} (R : Ret A) {a : Form A q}

private def plane (a : Form A q) : Form A q := fun x => (a x).compContinuousLinearMap (P R x)

private lemma plane_smooth (ha : Smooth a) : Smooth (plane R a) := by
  apply from_evaluations
  intro v
  exact eval_smooth (v:=fun x i => P R x (v i)) ha
    (fun i => (P_smooth R).clm_apply contDiff_const)

private lemma plane_agree (a : Form A q) : Agree A (plane R a) a := by
  intro U g hg p hp v
  apply congrArg (a (projPt (g p)))
  funext i
  exact P_fixed R (hg.2.2 p hp).2 (lift_tan R hg hp (v i))

private def Horizontal (a : Form A q) : Prop :=
  ∀ x ∈ A.X, ∀ w : Fin q → HSpace A.N, ∀ i : Fin q, P R x (w i) = 0 → a x w = 0

private lemma plane_horizontal (a : Form A q) : Horizontal R (plane R a) := by
  intro x hx w i hi
  exact (a x).map_coord_zero i hi

private lemma eval_der {f : Fin q → HSpace A.N → HSpace A.N} {x v : HSpace A.N}
    (ha : Smooth a) (hor : Horizontal R a) (hx : x ∈ A.X)
    (hf : ∀ i, DifferentiableAt ℝ (f i) x)
    (df : ∀ i, P R x (fderiv ℝ (f i) x v) = 0) :
    fderiv ℝ (fun y => a y (fun i => f i y)) x v =
      (fderiv ℝ a x v) (fun i => f i x) := by
  rw [fderiv_continuousAlternatingMap_apply_apply (ha.differentiable (by simp) x) hf,
    Finset.sum_eq_zero,add_zero]
  intro i _
  apply hor x hx _ i
  rw [Function.update_self,df]

private lemma eval_const {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : AmbientForm E q} (df : ContDiff ℝ ∞ f) (x v : E) (w : Fin q → E) :
    fderiv ℝ (fun y => f y w) x v = (fderiv ℝ f x v) w := by
  rw [fderiv_continuousAlternatingMap_apply_const_apply (df.differentiable (by simp) x)]

end Review06.Kahler
end


-- DirectionalDC
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} (R : Ret A) {a : Form A q} {x : HSpace A.N}

private lemma K_diff (ha : Smooth a) (hor : Horizontal R a) (hx : x ∈ A.X)
    {v : HSpace A.N} (hv : Tan R x v) (w : Fin q → HSpace A.N)
    (hw : ∀ i, Tan R x (w i)) :
    fderiv ℝ (fun y => K a y (fun i => turn x (w i))) x v =
      fderiv ℝ a x v w := by
  let f := fun i (y : HSpace A.N) => -turn y (turn x (w i))
  have e (i) : f i = fun y => turn (turn x (w i)) y := by
    funext y
    rw [turn_other (turn x (w i))]
  have hf (i) : DifferentiableAt ℝ (f i) x := by
    rw [e]
    exact ((turn (turn x (w i))).restrictScalars ℝ).differentiableAt
  have df (i) : P R x (fderiv ℝ (f i) x v) = 0 := by
    rw [e]
    change P R x (fderiv ℝ ((turn (turn x (w i))).restrictScalars ℝ) x v) = 0
    rw [((turn (turn x (w i))).restrictScalars ℝ).hasFDerivAt.fderiv]
    exact P_turn_tan R hx (turn_tangent R hx (hw i)) hv
  have ef : (fun i => f i x) = w := by
    funext i
    simp only [f,tan_double R hx (hw i),neg_neg]
  have he := eval_der R (x:=x) (v:=v) ha hor hx hf df
  rw [ef] at he
  exact he

private lemma val_Dc (ha : Smooth a) (hor : Horizontal R a) (hx : x ∈ A.X)
    (w : Fin (q+1) → HSpace A.N) (hw : ∀ i, Tan R x (w i)) :
    Dc a x w = ∑ i : Fin (q+1), (-1) ^ i.val •
      fderiv ℝ a x (turn x (w i)) (i.removeNth w) := by
  change extDeriv (K a) x (fun i => turn x (w i)) = _
  rw [extDeriv_apply ((smooth_K ha).differentiable (by simp) x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg ((-1) ^ i.val • ·) (K_diff R ha hor hx (turn_tangent R hx (hw i))
    (i.removeNth w) (fun j => hw (i.succAbove j)))

private lemma val_d (ha : Smooth a) (x : HSpace A.N) (w : Fin (q+1) → HSpace A.N) :
    extDeriv a x w = ∑ i : Fin (q+1), (-1) ^ i.val •
      fderiv ℝ a x (w i) (i.removeNth w) := by
  rw [extDeriv_apply (ha.differentiable (by simp) x)]
  simp only [eval_const ha]

end Review06.Kahler
end


-- FrameTrace
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} (R : Ret A) {x : HSpace A.N}

private def unitVector (n : ℕ) (i : Index n) := flat n (standard n i)

private lemma field_value (i : Index A.N) (x : HSpace A.N) :
    P R x (unitVector A.N i) = field R i x := by
  simp only [P,unitVector,field,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

private lemma unit_sum (v : HSpace n) :
    ∑ i, metric (unitVector n i) v • unitVector n i = v := by
  have h := congrArg (flat n) ((standard n).sum_repr ((flat n).symm v))
  simp only [map_sum,map_smul,OrthonormalBasis.repr_apply_apply,
    ContinuousLinearEquiv.apply_symm_apply] at h
  simp only [metric,unitVector,ContinuousLinearEquiv.symm_apply_apply]
  exact h

private lemma field_symm (hx : x ∈ A.X) (i j : Index A.N) :
    metric (unitVector A.N i) (field R j x) = metric (unitVector A.N j) (field R i x) := by
  rw [← field_value,← field_value,P_selfadjoint R hx,metric_comm]

private lemma frame_transfer (hx : x ∈ A.X) (B : HSpace A.N →L[ℝ] HSpace A.N →L[ℝ] ℂ)
    (f g : HSpace A.N →L[ℝ] HSpace A.N) :
    ∑ i, B (f (field R i x)) (g (unitVector A.N i)) =
    ∑ i, B (f (unitVector A.N i)) (g (field R i x)) := by
  let z := unitVector A.N
  let m := fun i j => metric (z j) (field R i x)
  have h (i) : field R i x = ∑ j, m i j • z j := (unit_sum _).symm
  calc
    _ = ∑ i, ∑ j, m i j • B (f (z j)) (g (z i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      conv => lhs; rw [h i]
      simp only [map_sum,map_smul,sum_apply,_root_.smul_apply]
      rfl
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv => rhs; rw [h i]
      simp only [map_sum,map_smul]
      exact Finset.sum_congr rfl fun j _ => by rw [show m j i = m i j from field_symm R hx i j]

private def twoSlots (a : HSpace n [⋀^Fin (q+2)]→L[ℝ] ℂ) (w : Fin q → HSpace n) :
    HSpace n →L[ℝ] HSpace n →L[ℝ] ℂ :=
  (ContinuousLinearMap.compL ℝ (HSpace n) _ _
    (ContinuousAlternatingMap.apply ℝ (HSpace n) ℂ w)).comp
    ((ContinuousAlternatingMap.curryLeftLI (𝕜:=ℝ) (E:=HSpace n) (F:=ℂ) (n:=q)).toContinuousLinearMap.comp
      a.curryLeft)

private lemma twoSlots_val (a : HSpace n [⋀^Fin (q+2)]→L[ℝ] ℂ) (w : Fin q → HSpace n)
    (v u : HSpace n) : twoSlots a w v u = a (Fin.cons v (Fin.cons u w)) := rfl

end Review06.Kahler
end


-- ProjectionTraceZeros
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} (R : Ret A)
variable {a : Form A (q+2)} {x v : HSpace A.N}

private lemma off_slot₁ (h : Horizontal R a) (hx : x ∈ A.X) (w : Fin q → HSpace A.N)
    {v : HSpace A.N} (hv : P R x v = 0) (u : HSpace A.N) :
    twoSlots (a x) w v u = 0 := by
  rw [twoSlots_val]
  apply h x hx _ 0
  simpa only [Fin.cons_zero] using hv

private lemma off_slot₂ (h : Horizontal R a) (hx : x ∈ A.X) (w : Fin q → HSpace A.N)
    {u : HSpace A.N} (hu : P R x u = 0) (v : HSpace A.N) :
    twoSlots (a x) w v u = 0 := by
  rw [twoSlots_val]
  apply h x hx _ (Fin.succ 0)
  simpa only [Fin.cons_succ,Fin.cons_zero] using hu

private lemma first_zero (h : Horizontal R a) (hx : x ∈ A.X) (hv : Tan R x v)
    (w : Fin q → HSpace A.N) :
    ∑ i, twoSlots (a x) w (dP R x v (unitVector A.N i)) (turn x (field R i x)) = 0 := by
  refine (frame_transfer R hx (twoSlots (a x) w) (dP R x v) ((turn x).restrictScalars ℝ)).symm.trans ?_
  exact Finset.sum_eq_zero fun i _ => off_slot₁ R h hx w
    (dP_tan R hx hv (field_tangent R hx i)) _

private lemma second_zero (h : Horizontal R a) (hx : x ∈ A.X) (hv : Tan R x v)
    (w : Fin q → HSpace A.N) :
    ∑ i, twoSlots (a x) w (field R i x) (turn x (dP R x v (unitVector A.N i))) = 0 := by
  refine (frame_transfer R hx (twoSlots (a x) w) (ContinuousLinearMap.id ℝ _)
    (((turn x).restrictScalars ℝ).comp (dP R x v))).trans ?_
  exact Finset.sum_eq_zero fun i _ => off_slot₂ R h hx w
    (P_turn_normal R hx (dP_tan R hx hv (field_tangent R hx i))) _

private lemma third_zero (h : Horizontal R a) (hx : x ∈ A.X) (hv : Tan R x v)
    (w : Fin q → HSpace A.N) :
    ∑ i, twoSlots (a x) w (field R i x) (turn v (field R i x)) = 0 := by
  exact Finset.sum_eq_zero fun i _ => off_slot₂ R h hx w
    (P_turn_tan R hx hv (field_tangent R hx i)) _

end Review06.Kahler
end


-- SlotDerivative
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} (R : Ret A)

private lemma insert_diff {a : AmbientForm (HSpace n) (q+1)} {f : HSpace n → HSpace n}
    (ha : Smooth a) (hf : ContDiff ℝ ∞ f) (x v : HSpace n) :
    fderiv ℝ (insertField f a) x v =
      (fderiv ℝ a x v).curryLeft (f x) + (a x).curryLeft (fderiv ℝ f x v) := by
  let l := (ContinuousAlternatingMap.curryLeftLI (𝕜:=ℝ) (E:=HSpace n) (F:=ℂ)
    (n:=q)).toContinuousLinearMap
  have da := ha.differentiable (by simp) x
  change fderiv ℝ (fun y => (l ∘ a) y (f y)) x v = _
  rw [fderiv_clm_apply (l.differentiableAt.comp x da) (hf.differentiable (by simp) x),
    fderiv_comp x l.differentiableAt da,l.hasFDerivAt.fderiv,_root_.add_apply]
  exact add_comm _ _

private lemma field_der (i : Index A.N) (x v : HSpace A.N) :
    fderiv ℝ (field R i) x v = dP R x v (unitVector A.N i) := by
  rw [← P_const_der,show (fun z => P R z (unitVector A.N i)) = field R i from
    funext fun y => field_value R i y]

private lemma pair_diff {a : Form A (q+2)} (ha : Smooth a) (x v : HSpace A.N)
    (w : Fin q → HSpace A.N) (i : Index A.N) :
    fderiv ℝ (pairInsert R i a) x v w =
      twoSlots (fderiv ℝ a x v) w (field R i x) (turn x (field R i x)) +
      twoSlots (a x) w (dP R x v (unitVector A.N i)) (turn x (field R i x)) +
      twoSlots (a x) w (field R i x) (turn x (dP R x v (unitVector A.N i))) +
      twoSlots (a x) w (field R i x) (turn v (field R i x)) := by
  unfold pairInsert
  rw [insert_diff (insert_smooth (field_smooth R i) ha) (spin_smooth (field_smooth R i)),
    insert_diff ha (field_smooth R i),P_spin_der ((field_smooth R i).differentiable (by simp) x),
    field_der]
  rw [add_assoc _ (twoSlots (a x) w (field R i x) _) _,← map_add]
  rfl

end Review06.Kahler
end


-- LowerDerivative
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} (R : Ret A) {a : Form A (q+2)} {x v : HSpace A.N}

private lemma eval_rawLower (a : Form A (q+2)) (x : HSpace A.N) (w : Fin q → HSpace A.N) :
    rawLower R a x w = (2:ℝ)⁻¹ • ∑ i, twoSlots (a x) w (field R i x) (turn x (field R i x)) := by
  rw [rawLower,Pi.smul_apply,Finset.sum_apply,ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sum_apply]
  rfl

private lemma raw_der (ha : Smooth a) (ho : Horizontal R a) (hx : x ∈ A.X) (hv : Tan R x v)
    (w : Fin q → HSpace A.N) :
    fderiv ℝ (rawLower R a) x v w =
      (2:ℝ)⁻¹ • ∑ i, twoSlots (fderiv ℝ a x v) w (field R i x) (turn x (field R i x)) := by
  have diff (i : Index A.N) : DifferentiableAt ℝ (pairInsert R i a) x :=
    (pair_smooth R i ha).differentiable (by simp) x
  have dh : DifferentiableAt ℝ (∑ i, pairInsert R i a) x :=
    DifferentiableAt.sum fun i _ => diff i
  rw [rawLower,fderiv_const_smul dh,fderiv_sum (fun i _ => diff i),_root_.smul_apply,
    sum_apply,ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.sum_apply]
  simp only [pair_diff R ha,Finset.sum_add_distrib,first_zero R ho hx hv,second_zero R ho hx hv,
    third_zero R ho hx hv,add_zero]

private lemma raw_horizontal (ho : Horizontal R a) : Horizontal R (rawLower R a) := by
  intro x hx w i hi
  rw [eval_rawLower,Finset.sum_eq_zero,smul_zero]
  intro j _
  rw [twoSlots_val]
  apply ho x hx _ i.succ.succ
  simpa only [Fin.cons_succ] using hi

end Review06.Kahler
end


-- DeleteSlots
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} (R : Ret A)

private lemma remove_cons {E : Type} (i : Fin (q+1)) (u : E) (w : Fin (q+1) → E) :
    i.succ.removeNth (Fin.cons u w : Fin (q+2) → E) = Fin.cons u (i.removeNth w) := by
  funext j
  cases j using Fin.cases with
  | zero => simp only [Fin.removeNth,Fin.succ_succAbove_zero,Fin.cons_zero]
  | succ j => simp only [Fin.removeNth,Fin.succ_succAbove_succ,Fin.cons_succ]

private def restDc (a : AmbientForm (HSpace n) (q+1)) (x u : HSpace n) (w : Fin q → HSpace n) :=
  ∑ i : Fin q, (-1) ^ i.val • fderiv ℝ a x (turn x (w i))
    (i.succ.succ.removeNth (Fin.cons u (Fin.cons (turn x u) w) : Fin (q+2) → HSpace n))

private lemma val_pair_Dc {a : Form A (q+1)} (ha : Smooth a) (hor : Horizontal R a)
    {x u : HSpace A.N} (hx : x ∈ A.X) (hu : Tan R x u)
    (w : Fin q → HSpace A.N) (hw : ∀ i, Tan R x (w i)) :
    twoSlots (Dc a x) w u (turn x u) =
      fderiv ℝ a x (turn x u) (Fin.cons (turn x u) w) +
      fderiv ℝ a x u (Fin.cons u w) + restDc a x u w := by
  have all : ∀ i, Tan R x ((Fin.cons u (Fin.cons (turn x u) w) : Fin (q+2) → HSpace A.N) i) := by
    intro i
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using hu
    | succ i =>
      cases i using Fin.cases with
      | zero => simpa only [Fin.cons_succ,Fin.cons_zero] using turn_tangent R hx hu
      | succ i => simpa only [Fin.cons_succ] using hw i
  rw [twoSlots_val,val_Dc R ha hor hx _ all,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ,Fin.removeNth_zero,
    Fin.tail_cons,remove_cons (0 : Fin (q+1)),pow_succ,pow_zero,one_smul,
    tan_double R hx hu,map_neg,neg_one_smul,ContinuousAlternatingMap.neg_apply,neg_neg,
    mul_neg,mul_one,restDc]
  simp only [add_assoc]

end Review06.Kahler
end


-- SpinTrace
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} (R : Ret A) {x : HSpace A.N}

private lemma rotate_coeff (hx : x ∈ A.X) (i j : Index A.N) :
    metric (turn x (field R i x)) (field R j x) =
      -metric (turn x (field R j x)) (field R i x) := by
  rw [metric_skew (Xherm R hx),metric_comm]

private lemma rotate_pair_sum (hx : x ∈ A.X) (j : Index A.N) :
    ∑ i, metric (turn x (field R i x)) (field R j x) • turn x (field R i x) = field R j x := by
  have h := congrArg ((turn x).restrictScalars ℝ)
    (frame_sum R hx (turn_tangent R hx (field_tangent R hx j)))
  rw [map_sum] at h
  calc
    _ = -((turn x).restrictScalars ℝ (turn x (field R j x))) := by
      rw [← h,← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [rotate_coeff R hx i j,neg_smul,map_smul]
      rfl
    _ = _ := by
      change -turn x (turn x (field R j x)) = _
      rw [tan_double R hx (field_tangent R hx j),neg_neg]

private lemma rotate_trace (hx : x ∈ A.X) (B : HSpace A.N →L[ℝ] HSpace A.N →L[ℝ] ℂ) :
    ∑ i, B (turn x (field R i x)) (turn x (field R i x)) =
    ∑ i, B (field R i x) (field R i x) := by
  let f := fun i => field R i x
  let g := fun i => turn x (field R i x)
  calc
    _ = ∑ i, ∑ j, metric (g i) (f j) • B (f j) (g i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := frame_sum R hx (turn_tangent R hx (field_tangent R hx i))
      conv => lhs; arg 1; rw [← hi]
      simp only [map_sum,map_smul,sum_apply,_root_.smul_apply]
      rfl
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := rotate_pair_sum R hx j
      conv => rhs; arg 2; rw [← hj]
      simp only [map_sum,map_smul]
      rfl

end Review06.Kahler
end


-- CodifferentialTrace
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} (R : Ret A)

private def theta (a : AmbientForm (HSpace n) (q+1)) (x : HSpace n) (w : Fin q → HSpace n) :
    HSpace n →L[ℝ] HSpace n →L[ℝ] ℂ :=
  (ContinuousLinearMap.compL ℝ (HSpace n) _ _
    (ContinuousAlternatingMap.apply ℝ (HSpace n) ℂ w)).comp
    ((ContinuousAlternatingMap.curryLeftLI (𝕜:=ℝ) (E:=HSpace n) (F:=ℂ) (n:=q)).toContinuousLinearMap.comp
      (fderiv ℝ a x))

private lemma theta_val (a : AmbientForm (HSpace n) (q+1)) (x : HSpace n) (w : Fin q → HSpace n)
    (u v : HSpace n) : theta a x w u v = fderiv ℝ a x u (Fin.cons v w) := rfl

private def tr (a : Form A (q+1)) (x : HSpace A.N) (w : Fin q → HSpace A.N) :=
  ∑ i, theta a x w (field R i x) (field R i x)

private lemma lower_C_split {a : Form A (q+1)} (ha : Smooth a) (ho : Horizontal R a)
    {x} (hx : x ∈ A.X) (w : Fin q → HSpace A.N) (hw : ∀ i, Tan R x (w i)) :
    rawLower R (Dc a) x w =
      tr R a x w + (2:ℝ)⁻¹ • ∑ i, restDc a x (field R i x) w := by
  have h (i) : twoSlots (Dc a x) w (field R i x) (turn x (field R i x)) =
      theta a x w (turn x (field R i x)) (turn x (field R i x)) +
        theta a x w (field R i x) (field R i x) + restDc a x (field R i x) w :=
    val_pair_Dc R ha ho hx (field_tangent R hx i) w hw
  rw [eval_rawLower]
  simp only [h,Finset.sum_add_distrib,rotate_trace R hx]
  unfold tr
  rw [smul_add,← two_smul ℝ,inv_smul_smul₀ two_ne_zero]

private lemma lower_C_rest {a : Form A (q+2)} (ha : Smooth a) (ho : Horizontal R a)
    {x} (hx : x ∈ A.X) (w : Fin (q+1) → HSpace A.N) (hw : ∀ i, Tan R x (w i)) :
    (2:ℝ)⁻¹ • ∑ i, restDc a x (field R i x) w = Dc (rawLower R a) x w := by
  rw [val_Dc R (raw_smooth R ha) (raw_horizontal R ho) hx w hw]
  unfold restDc
  rw [Finset.sum_comm,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [raw_der R ha ho hx (turn_tangent R hx (hw i)),smul_comm,
    Finset.smul_sum]
  simp only [twoSlots_val,remove_cons,Finset.smul_sum]

private def rawCo : ∀ q, Form A (q+1) → Form A q
  | 0, a => rawLower R (Dc a)
  | _q+1, a => rawLower R (Dc a) - Dc (rawLower R a)

private theorem co_trace {a : Form A (q+1)} (ha : Smooth a) (ho : Horizontal R a)
    {x} (hx : x ∈ A.X) (w : Fin q → HSpace A.N) (hw : ∀ i, Tan R x (w i)) :
    rawCo R q a x w = tr R a x w := by
  cases q with
  | zero =>
    rw [rawCo,lower_C_split R ha ho hx w hw]
    simp only [restDc,Finset.univ_eq_empty,Finset.sum_empty,Finset.sum_const_zero,smul_zero,add_zero]
  | succ r =>
    rw [rawCo,Pi.sub_apply,ContinuousAlternatingMap.sub_apply,
      lower_C_split R ha ho hx w hw,lower_C_rest R ha ho hx w hw,add_sub_cancel_right]

end Review06.Kahler
end


-- RealPairing
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} (R : Ret A) {x : HSpace A.N}

private lemma frame_bilinear (hx : x ∈ A.X) (B : HSpace A.N →L[ℝ] HSpace A.N →L[ℝ] ℝ)
    (f g : HSpace A.N →L[ℝ] HSpace A.N) :
    ∑ i, B (f (field R i x)) (g (unitVector A.N i)) =
    ∑ i, B (f (unitVector A.N i)) (g (field R i x)) := by
  let z := unitVector A.N
  let m := fun i j => metric (z j) (field R i x)
  have h (i) : field R i x = ∑ j, m i j • z j := (unit_sum _).symm
  calc
    _ = ∑ i, ∑ j, m i j • B (f (z j)) (g (z i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      conv => lhs; rw [h i]
      simp only [map_sum,map_smul,sum_apply,_root_.smul_apply]
      rfl
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv => rhs; rw [h i]
      simp only [map_sum,map_smul]
      exact Finset.sum_congr rfl fun j _ => by rw [show m j i = m i j from field_symm R hx i j]


private abbrev AtForm (n q : ℕ) := HSpace n [⋀^Fin q]→L[ℝ] ℂ

private def realProduct (f g : HSpace n →L[ℝ] ℂ) : HSpace n →L[ℝ] HSpace n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u => (innerSL ℝ (f u)).comp g
    map_add' := by
      intro u v
      apply ContinuousLinearMap.ext
      intro w
      change ⟪f (u+v),g w⟫ = ⟪f u,g w⟫ + ⟪f v,g w⟫
      rw [map_add,inner_add_left]
    map_smul' := by
      intro r u
      apply ContinuousLinearMap.ext
      intro w
      change ⟪f (r • u),g w⟫ = r * ⟪f u,g w⟫
      rw [map_smul,real_inner_smul_left] }

private lemma field_shift (hx : x ∈ A.X) (f g : HSpace A.N →L[ℝ] ℂ) :
    ∑ i, ⟪f (field R i x),g (unitVector A.N i)⟫ =
    ∑ i, ⟪f (unitVector A.N i),g (field R i x)⟫ :=
  frame_bilinear R hx (realProduct f g) (ContinuousLinearMap.id ℝ _)
    (ContinuousLinearMap.id ℝ _)

private def lead (a : AtForm n (q+1)) (w : Fin q → HSpace n) : HSpace n →L[ℝ] ℂ :=
  (ContinuousAlternatingMap.apply ℝ (HSpace n) ℂ w).comp a.curryLeft

private lemma lead_val (a : AtForm n (q+1)) (w : Fin q → HSpace n) (v : HSpace n) :
    lead a w v = a (Fin.cons v w) := rfl

private lemma tuple_cons {ι : Type} [Fintype ι] {B : Type} [AddCommMonoid B]
    (f : (Fin (q+1) → ι) → B) :
    ∑ x, f x = ∑ i : ι, ∑ w : Fin q → ι, f (Fin.cons i w) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (q+1) => ι)) f,Fintype.sum_prod_type]
  rfl

private lemma map_cons {ι E : Type} (f : ι → E) (v : ι) (w : Fin q → ι) :
    (fun i => f ((Fin.cons v w : Fin (q+1) → ι) i)) = Fin.cons (f v) (fun i => f (w i)) := by
  funext i
  cases i using Fin.cases <;> simp

end Review06.Kahler
end


-- TensorPairing
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} (R : Ret A) {x : HSpace A.N}

private def evaluate2 (f g : AtForm n q) (b c : Index n → HSpace n) :=
  ∑ w : Fin q → Index n, ⟪f (fun i => b (w i)),g (fun i => c (w i))⟫

private lemma eval2_succ (f g : AtForm n (q+1)) (b c : Index n → HSpace n) :
    evaluate2 f g b c =
      ∑ i, evaluate2 (f.curryLeft (b i)) (g.curryLeft (c i)) b c := by
  unfold evaluate2
  rw [tuple_cons]
  simp only [map_cons]
  rfl

private def basisAt (R : Ret A) (x : HSpace A.N) (i : Index A.N) := field R i x

private lemma tuple_shift (hx : x ∈ A.X) (f g : AtForm A.N q) :
    evaluate2 f g (basisAt R x) (unitVector A.N) =
      evaluate2 f g (unitVector A.N) (basisAt R x) := by
  induction q with
  | zero =>
    unfold evaluate2
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Subsingleton.elim (fun i => basisAt R x (w i)) (fun i => unitVector A.N (w i))]
  | succ r ih =>
    rw [eval2_succ,eval2_succ]
    conv => lhs; arg 2; ext i; rw [ih]
    unfold evaluate2
    rw [Finset.sum_comm]
    conv => rhs; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    exact field_shift R hx (lead f (fun i => unitVector A.N (w i)))
      (lead g (fun i => field R (w i) x))

private def rawDot (a b : AtForm n q) := evaluate2 a b (unitVector n) (unitVector n)

private lemma dot_comm (a b : AtForm n q) : rawDot a b = rawDot b a :=
  Finset.sum_congr rfl fun _ _ => real_inner_comm _ _

private lemma dot_plane (hx : x ∈ A.X) (a b : Form A q) :
    rawDot (plane R a x) (b x) = rawDot (a x) (plane R b x) := by
  have h (a : Form A q) (w : Fin q → Index A.N) :
      plane R a x (fun i => unitVector A.N (w i)) = a x (fun i => field R (w i) x) := by
    apply congrArg (a x)
    funext i
    exact field_value R (w i) x
  simp only [rawDot,evaluate2,h]
  exact tuple_shift R hx (a x) (b x)

private lemma plane_double (hx : x ∈ A.X) (a : Form A q) :
    plane R (plane R a) x = plane R a x := by
  apply ContinuousAlternatingMap.ext
  intro w
  apply congrArg (a x)
  funext i
  exact P_sq R hx (w i)

private lemma plane_value (hx : x ∈ A.X) {a b : Form A q} (e : Agree A a b) :
    plane R a x = plane R b x := by
  apply ContinuousAlternatingMap.ext
  intro w
  exact agree_on_tangents R e hx (fun i => P R x (w i)) (fun i => P_tan R hx _)

end Review06.Kahler
end


-- PositiveForm
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} (R : Ret A)

private lemma unit_test (a : AtForm n q) (h : ∀ w : Fin q → Index n, a (fun i => unitVector n (w i)) = 0) :
    a = 0 := by
  induction q with
  | zero =>
    apply ContinuousAlternatingMap.ext
    intro w
    rw [Subsingleton.elim w (fun i => unitVector n (Fin.elim0 i))]
    exact h Fin.elim0
  | succ r ih =>
    have t (i) : a.curryLeft (unitVector n i) = 0 := by
      apply ih
      intro w
      have e := h (Fin.cons i w)
      rw [map_cons] at e
      exact e
    apply ContinuousAlternatingMap.ext
    intro v
    rw [← Fin.cons_self_tail v]
    change lead a (Fin.tail (Fin.cons (v 0) (Fin.tail v))) (v 0) = 0
    rw [Fin.tail_cons,← unit_sum (v 0),map_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [map_smul,lead,ContinuousLinearMap.comp_apply,t]
      simp

private lemma dot_nonneg (a : AtForm n q) : 0 ≤ rawDot a a :=
  Finset.sum_nonneg fun _ _ => real_inner_self_nonneg

private lemma dot_pos (a : AtForm n q) (h : rawDot a a = 0) : a = 0 := by
  unfold rawDot evaluate2 at h
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => real_inner_self_nonneg)).mp h
  exact unit_test a fun w => inner_self_eq_zero.mp (z w (Finset.mem_univ w))

private lemma dot_zero_l (a : AtForm n q) : rawDot 0 a = 0 := by
  exact Finset.sum_eq_zero fun w _ => inner_zero_left (𝕜:=ℝ) (a (fun i => unitVector n (w i)))

private lemma dot_zero_r (a : AtForm n q) : rawDot a 0 = 0 := by rw [dot_comm,dot_zero_l]

private lemma plane_zero {a : Form A q} (h : ∀ x ∈ A.X, plane R a x = 0) : Vanish A a := by
  intro U g hg p hp w
  rw [← plane_agree R a _ _ hg p hp w,EvalAt,h _ (hg.2.2 p hp).2]
  rfl

end Review06.Kahler
end


-- AlternatingSum
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace

private def unitTuple (n : ℕ) (w : Fin q → Index n) : Fin q → HSpace n :=
  fun i => unitVector n (w i)

private lemma unit_insert (p : Fin (q+1)) (j : Index n) (w : Fin q → Index n) :
    unitTuple n (p.insertNth j w) = p.insertNth (unitVector n j) (unitTuple n w) := by
  funext l
  cases l using Fin.succAboveCases p <;>
    simp only [unitTuple,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]

private lemma inner_sign (i : ℕ) (z w : ℂ) : ⟪(-1)^i • z,w⟫ = ⟪z,(-1)^i • w⟫ := by
  induction i with
  | zero => simp
  | succ i ih => simp only [pow_succ,mul_neg,mul_one,neg_smul,inner_neg_left,inner_neg_right,ih]

private def rowSum (a : HSpace n →L[ℝ] AtForm n q) (b : AtForm n (q+1)) :=
  ∑ j : Index n, ∑ w : Fin q → Index n,
    ⟪a (unitVector n j) (unitTuple n w),b (Fin.cons (unitVector n j) (unitTuple n w))⟫

private lemma sign_extract (a : HSpace n →L[ℝ] AtForm n q) (b : AtForm n (q+1)) (p : Fin (q+1)) :
    ∑ w : Fin (q+1) → Index n, ⟪(-1)^p.val • a (unitTuple n w p) (p.removeNth (unitTuple n w)),
      b (unitTuple n w)⟫ = rowSum a b := by
  let f := fun w : Fin (q+1) → Index n =>
    ⟪(-1)^p.val • a (unitTuple n w p) (p.removeNth (unitTuple n w)),b (unitTuple n w)⟫
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ : Fin (q+1) => Index n) p) f,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => ?_
  change f (p.insertNth i w) = _
  simp only [f,unit_insert,Fin.insertNth_apply_same,Fin.removeNth_insertNth]
  rw [inner_sign]
  have he : (-1)^p.val • b (p.insertNth (unitVector n i) (unitTuple n w)) =
      b (Fin.cons (unitVector n i) (unitTuple n w)) :=
    b.toAlternatingMap.neg_one_pow_smul_map_insertNth _ _ _
  rw [he]

private lemma dot_exterior {a : AmbientForm (HSpace n) q} (ha : Smooth a)
    (x : HSpace n) (b : AtForm n (q+1)) :
    rawDot (extDeriv a x) b = ((q+1:ℕ) : ℝ) * rowSum (fderiv ℝ a x) b := by
  change ∑ w : Fin (q+1) → Index n, ⟪extDeriv a x (unitTuple n w),b (unitTuple n w)⟫ = _
  simp only [extDeriv_apply (ha.differentiable (by simp) x),eval_const ha,sum_inner]
  rw [Finset.sum_comm]
  simp only [sign_extract,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end Review06.Kahler
end


-- IntrinsicDivergence
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} (R : Ret A)

private def metricL (v : HSpace n) : HSpace n →L[ℝ] ℝ :=
  (innerSL ℝ ((flat n).symm v)).comp (flat n).symm.toContinuousLinearMap

private lemma metricL_val (v w : HSpace n) : metricL v w = metric v w := rfl

private lemma metric_ext {v w : HSpace n} (h : ∀ u, metric u v = metric u w) : v = w := by
  apply (flat n).symm.injective
  apply ext_inner_left ℝ
  intro x
  have e := h (flat n x)
  simpa only [metric,ContinuousLinearEquiv.symm_apply_apply] using e

private def dual (L : HSpace n →L[ℝ] ℝ) : HSpace n :=
  ∑ i, L (unitVector n i) • unitVector n i

private lemma dual_spec (L : HSpace n →L[ℝ] ℝ) (v : HSpace n) : metric v (dual L) = L v := by
  change metricL v (dual L) = L v
  conv => rhs; rw [← unit_sum v]
  simp only [dual,map_sum,map_smul,smul_eq_mul,metricL_val]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm,metric_comm]

private lemma dual_tan {x : HSpace A.N} (hx : x ∈ A.X) (L : HSpace A.N →L[ℝ] ℝ)
    (h : ∀ v, L (P R x v) = L v) : Tan R x (dual L) := by
  have ht : P R x (dual L) = dual L := by
    apply metric_ext
    intro u
    rw [P_selfadjoint R hx,dual_spec,dual_spec,h]
  exact ht ▸ P_tan R hx (dual L)

private def divergence (V : HSpace A.N → HSpace A.N) (x : HSpace A.N) :=
  ∑ i : Index A.N, metric (unitVector A.N i) (fderiv ℝ V x (field R i x))

private lemma div_components {V : HSpace A.N → HSpace A.N} (dV : ContDiff ℝ ∞ V) (x : HSpace A.N) :
    divergence R V x =
      ∑ i : Index A.N, fderiv ℝ (fun y => metric (unitVector A.N i) (V y)) x (field R i x) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = fderiv ℝ (metricL (unitVector A.N i) ∘ V) x (field R i x)
  rw [fderiv_comp x (metricL _).differentiableAt (dV.differentiable (by simp) x),
    (metricL _).hasFDerivAt.fderiv]
  rfl

private def NoFlux (R : Ret A) : Prop :=
  ∀ V : HSpace A.N → HSpace A.N, ContDiff ℝ ∞ V →
    (∀ x ∈ A.X, Tan R x (V x)) →
    (∀ x ∈ A.X, 0 ≤ divergence R V x) → ∀ x ∈ A.X, divergence R V x = 0

end Review06.Kahler
end


-- Flux
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} (R : Ret A)

private def vectorSlot (a : AtForm n q) (b : AtForm n (q+1)) : HSpace n →L[ℝ] ℝ :=
  ∑ w : Fin q → Index n,
    (innerSL ℝ (a (unitTuple n w))).comp (lead b (unitTuple n w))

private lemma slot_val (a : AtForm n q) (b : AtForm n (q+1)) (v : HSpace n) :
    vectorSlot a b v =
      ∑ w : Fin q → Index n, ⟪a (unitTuple n w),b (Fin.cons v (unitTuple n w))⟫ := by
  rw [vectorSlot,sum_apply]
  rfl

private def flux (a : AmbientForm (HSpace n) q) (b : AmbientForm (HSpace n) (q+1)) (x : HSpace n) :=
  dual (vectorSlot (a x) (b x))

private lemma slot_projection (a : Form A q) (b : Form A (q+1)) {x} (hx : x ∈ A.X) (v : HSpace A.N) :
    vectorSlot (a x) (plane R b x) (P R x v) = vectorSlot (a x) (plane R b x) v
      := by
  rw [slot_val,slot_val]
  refine Finset.sum_congr rfl fun w _ => congrArg (fun z => ⟪a x (unitTuple A.N w),z⟫) ?_
  apply congrArg (b x)
  funext i
  cases i using Fin.cases with
  | zero => exact P_sq R hx v
  | succ j => rfl

private lemma flux_tangent (a : Form A q) (b : Form A (q+1)) {x} (hx : x ∈ A.X) :
    Tan R x (flux a (plane R b) x) :=
  dual_tan R hx _ (slot_projection R a b hx)

private lemma smooth_eval {a : AmbientForm (HSpace n) q} (ha : Smooth a) (w : Fin q → HSpace n) :
    ContDiff ℝ ∞ (fun y => a y w) :=
  (ContinuousAlternatingMap.apply ℝ _ ℂ w).contDiff.comp ha

private lemma slot_smooth {a : AmbientForm (HSpace n) q} {b : AmbientForm (HSpace n) (q+1)}
    (ha : Smooth a) (hb : Smooth b) (u : HSpace n) :
    ContDiff ℝ ∞ (fun x => vectorSlot (a x) (b x) u) := by
  simp only [slot_val]
  apply ContDiff.sum
  intro i _
  exact (smooth_eval ha _).inner ℝ (smooth_eval hb _)

private lemma flux_smooth {a : AmbientForm (HSpace n) q} {b : AmbientForm (HSpace n) (q+1)}
    (ha : Smooth a) (hb : Smooth b) : ContDiff ℝ ∞ (flux a b) := by
  unfold flux dual
  exact ContDiff.sum fun i _ => (slot_smooth ha hb _).smul contDiff_const

end Review06.Kahler
end


-- ComponentTrace
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} (R : Ret A) {x : HSpace A.N}

private def coordTrace (b : Form A (q+1)) : Form A q :=
  fun y => ∑ i, (fderiv ℝ b y (field R i y)).curryLeft (unitVector A.N i)

private lemma coord_eq (b : Form A (q+1)) (hx : x ∈ A.X) (w : Fin q → HSpace A.N) :
    coordTrace R b x w = tr R b x w := by
  have t := frame_transfer R hx (theta b x w) (P R x) (ContinuousLinearMap.id ℝ _)
  simp only [P_fixed R hx (field_tangent R hx _),field_value,ContinuousLinearMap.id_apply] at t
  rw [coordTrace,ContinuousAlternatingMap.sum_apply]
  exact t

private lemma standard_pair (b : Form A (q+1)) (hx : x ∈ A.X) (w : Fin q → HSpace A.N)
    (i : Index A.N) :
    lead (plane R b x) w (field R i x) = lead (plane R b x) w (unitVector A.N i) := by
  rw [lead_val,lead_val]
  apply congrArg (b x)
  funext j
  cases j using Fin.cases with
  | zero => exact (P_fixed R hx (field_tangent R hx i)).trans (field_value R i x).symm
  | succ k => rfl

private lemma row_shift (a : Form A q) (b : Form A (q+1)) (hx : x ∈ A.X) :
    ∑ i, ∑ w : Fin q → Index A.N, ⟪fderiv ℝ a x (field R i x) (unitTuple A.N w),
      plane R b x (Fin.cons (unitVector A.N i) (unitTuple A.N w))⟫ =
      rowSum (fderiv ℝ a x) (plane R b x) := by
  unfold rowSum
  rw [Finset.sum_comm]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h := field_shift R hx
    ((ContinuousAlternatingMap.apply ℝ _ ℂ (unitTuple A.N w)).comp (fderiv ℝ a x))
    (lead (plane R b x) (unitTuple A.N w))
  simp only [standard_pair R b hx] at h
  exact h

private lemma col_shift (a : Form A q) (b : Form A (q+1)) (x : HSpace A.N) :
    ∑ i, ∑ w : Fin q → Index A.N, ⟪a x (unitTuple A.N w),
      fderiv ℝ b x (field R i x) (Fin.cons (unitVector A.N i) (unitTuple A.N w))⟫ =
      rawDot (a x) (coordTrace R b x) := by
  rw [Finset.sum_comm]
  simp only [rawDot,evaluate2,coordTrace,ContinuousAlternatingMap.sum_apply,inner_sum]
  rfl

end Review06.Kahler
end


-- FluxDerivative
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} (R : Ret A) {x : HSpace A.N}

private lemma slot_diff {a : AmbientForm (HSpace n) q} {b : AmbientForm (HSpace n) (q+1)}
    (ha : Smooth a) (hb : Smooth b) (x u v : HSpace n) :
    fderiv ℝ (fun y => vectorSlot (a y) (b y) u) x v =
      (∑ w : Fin q → Index n, ⟪a x (unitTuple n w),
        fderiv ℝ b x v (Fin.cons u (unitTuple n w))⟫) +
      (∑ w : Fin q → Index n, ⟪fderiv ℝ a x v (unitTuple n w),
        b x (Fin.cons u (unitTuple n w))⟫) := by
  have da (w) := (smooth_eval ha w).differentiable (by simp) x
  have db (w) := (smooth_eval hb w).differentiable (by simp) x
  simp only [slot_val]
  rw [fderiv_fun_sum (fun w _ => (da (unitTuple n w)).inner ℝ
    (db (Fin.cons u (unitTuple n w)))),sum_apply,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [fderiv_inner_apply ℝ (da _) (db _),eval_const ha,eval_const hb]

private lemma trace_agree {b : Form A (q+1)} (hb : Smooth b) (ho : Horizontal R b) :
    Agree A (coordTrace R b) (rawCo R q b) := by
  intro U g hg p hp v
  have hx := (hg.2.2 p hp).2
  exact (coord_eq R b hx _).trans (co_trace R hb ho hx _ (fun i => lift_tan R hg hp (v i))).symm

private lemma div_flux {a : Form A q} {b : Form A (q+1)}
    (ha : Smooth a) (hb : Smooth b) (hx : x ∈ A.X) :
    divergence R (flux a (plane R b)) x = rawDot (a x) (coordTrace R (plane R b) x) +
      rowSum (fderiv ℝ a x) (plane R b x) := by
  rw [div_components R (flux_smooth ha (plane_smooth R hb))]
  simp only [flux,dual_spec,slot_diff ha (plane_smooth R hb),Finset.sum_add_distrib,
    row_shift R a b hx,col_shift]

private lemma codiff_smooth {b : Form A (q+1)} (hb : Smooth b) : Smooth (rawCo R q b) := by
  cases q with
  | zero => exact raw_smooth R (smooth_Dc hb)
  | succ r => exact (raw_smooth R (smooth_Dc hb)).sub (smooth_Dc (raw_smooth R hb))

private lemma codiff_mark {b : Form A (q+1)} (hb : Smooth b) :
    codiff (lower R) q (mark A hb) = mark A (codiff_smooth R hb) := by
  cases q with
  | zero =>
    rw [codiff,LinearMap.comp_apply,c_mark,lower_mark]
    rfl
  | succ r =>
    rw [codiff,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,c_mark,
      lower_mark,lower_mark,c_mark,← mark_sub]
    rfl

end Review06.Kahler
end


-- PointwiseGreen
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} (R : Ret A) {x : HSpace A.N}

private lemma dot_right (hx : x ∈ A.X) {a b : Form A q} (h : Agree A a b) (u : Form A q) :
    rawDot (plane R u x) (a x) = rawDot (plane R u x) (plane R b x) := by
  rw [dot_plane R hx u a,dot_plane R hx u (plane R b),plane_double R hx,plane_value R hx h]

private lemma dot_left (hx : x ∈ A.X) {a b : Form A q} (h : Agree A a b) (u : Form A q) :
    rawDot (a x) (plane R u x) = rawDot (plane R b x) (plane R u x) := by
  rw [dot_comm (a x),dot_right R hx h u,dot_comm (plane R u x)]

private lemma codiff_agree {b : Form A (q+1)} (hb : Smooth b) :
    Agree A (coordTrace R (plane R b)) (rawCo R q b) := by
  have e := (mark_eq (plane_smooth R hb) hb).mpr (plane_agree R b)
  have k := congrArg (codiff (lower R) q) e
  rw [codiff_mark,codiff_mark,mark_eq] at k
  intro U g hg p hp v
  exact (trace_agree R (plane_smooth R hb) (plane_horizontal R b) U g hg p hp v).trans
    (k U g hg p hp v)

private theorem pointwise_green {a : Form A q} {b : Form A (q+1)} (ha : Smooth a) (hb : Smooth b)
    (hx : x ∈ A.X) :
    ((q+1:ℕ) : ℝ) * divergence R (flux (plane R a) (plane R b)) x =
      ((q+1:ℕ) : ℝ) * rawDot (plane R a x) (plane R (rawCo R q b) x) +
      rawDot (plane R (extDeriv a) x) (plane R b x) := by
  rw [div_flux R (plane_smooth R ha) hb hx,mul_add,← dot_exterior (plane_smooth R ha)]
  rw [dot_right R hx (codiff_agree R hb) a,
    dot_left R hx (derivative_agree (plane_smooth R ha) ha (plane_agree R a)) b]

end Review06.Kahler
end


-- Uniqueness
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} (R : Ret A)

private lemma vanishing_plane {a : Form A q} (h : Vanish A a) {x} (hx : x ∈ A.X) :
    plane R a x = 0 :=
  plane_value R hx (b:=0) h

private lemma no_positive_pair (H : NoFlux R)
    {a : Form A q} {b : Form A (q+1)} (ha : Smooth a) (hb : Smooth b)
    (pos : ∀ x ∈ A.X, 0 ≤
      ((q+1:ℕ) : ℝ) * rawDot (plane R a x) (plane R (rawCo R q b) x) +
      rawDot (plane R (extDeriv a) x) (plane R b x)) :
    ∀ x ∈ A.X, ((q+1:ℕ) : ℝ) * rawDot (plane R a x) (plane R (rawCo R q b) x) +
      rawDot (plane R (extDeriv a) x) (plane R b x) = 0 := by
  have hd : ∀ x ∈ A.X, 0 ≤ divergence R (flux (plane R a) (plane R b)) x := by
    intro x hx
    have h := pos x hx
    rw [← pointwise_green R ha hb hx] at h
    exact nonneg_of_mul_nonneg_right h (by positivity)
  intro x hx
  have hz := H _ (flux_smooth (plane_smooth R ha) (plane_smooth R hb))
    (fun _ hy => flux_tangent R (plane R a) b hy) hd x hx
  rw [← pointwise_green R ha hb hx,hz,mul_zero]

private lemma codiff_harmonic (H : NoFlux R) {b : Form A (q+1)} (hb : Smooth b)
    (h : Vanish A (extDeriv (rawCo R q b))) : Vanish A (rawCo R q b) := by
  apply plane_zero R
  intro x hx
  have e := no_positive_pair R H (codiff_smooth R hb) hb (by
    intro y hy
    rw [vanishing_plane R h hy,dot_zero_l,add_zero]
    exact mul_nonneg (by positivity) (dot_nonneg _)) x hx
  rw [vanishing_plane R h hx,dot_zero_l,add_zero] at e
  exact dot_pos _ ((mul_eq_zero.mp e).resolve_left (by positivity))

private theorem unique_of_divergence (H : NoFlux R) {a : Form A q} (ha : Smooth a)
    (h : Vanish A (rawDelta R q (extDeriv a))) : Vanish A (extDeriv a) := by
  have eq : rawDelta R q (extDeriv a) = extDeriv (rawCo R q (extDeriv a)) := by
    cases q <;> rfl
  rw [eq] at h
  have d := codiff_harmonic R H (smooth_der ha) h
  apply plane_zero R
  intro x hx
  have e := no_positive_pair R H ha (smooth_der ha) (by
    intro y hy
    rw [vanishing_plane R d hy,dot_zero_r,mul_zero,zero_add]
    exact dot_nonneg _) x hx
  rw [vanishing_plane R d hx,dot_zero_r,mul_zero,zero_add] at e
  exact dot_pos _ e

end Review06.Kahler
end


-- NearestPoint
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
open FiniteCycleTemplates.PairCompact (projective_compact)
variable {A : Variety}

private def sq (v : HSpace n) := metric v v

private lemma sq_nonneg (v : HSpace n) : 0 ≤ sq v := real_inner_self_nonneg

private lemma sq_eq (v : HSpace n) : sq v = ‖(flat n).symm v‖ ^ 2 := real_inner_self_eq_norm_sq _

private lemma sq_zero (v : HSpace n) : sq v = 0 ↔ v = 0 := by
  rw [sq_eq,sq_eq_zero_iff,norm_eq_zero,map_eq_zero_iff _ (flat n).symm.injective]

private lemma sq_smooth (n : ℕ) : ContDiff ℝ ∞ (sq (n:=n)) :=
  (flat n).symm.contDiff.inner ℝ (flat n).symm.contDiff

private lemma sq_der (v w : HSpace n) : fderiv ℝ sq v w = 2 * metric v w := by
  unfold sq metric
  rw [fderiv_inner_apply ℝ (flat n).symm.differentiableAt
    (flat n).symm.differentiableAt,(flat n).symm.hasFDerivAt.fderiv,two_mul]
  exact congrArg (⟪(flat n).symm v,(flat n).symm w⟫ + ·) (real_inner_comm _ _)

private lemma compact_X (A : Variety) : IsCompact A.X := projective_compact A.smooth.1

private lemma has_near (A : Variety) (x : HSpace A.N) :
    ∃ y ∈ A.X, IsMinOn (fun y => sq (y-x)) A.X y :=
  (compact_X A).exists_isMinOn A.smooth.2.1.nonempty
    ((sq_smooth A.N).continuous.comp (continuous_id.sub continuous_const)).continuousOn

private def nearPt (A : Variety) (x : HSpace A.N) := (has_near A x).choose
private lemma near_in (A : Variety) (x : HSpace A.N) : nearPt A x ∈ A.X :=
  (has_near A x).choose_spec.1

private lemma near_le {x : HSpace A.N} (hx : x ∈ A.X) (y : HSpace A.N) :
    sq (nearPt A y - y) ≤ sq (x-y) := (has_near A y).choose_spec.2 hx

private lemma near_fix {x : HSpace A.N} (hx : x ∈ A.X) : nearPt A x = x := by
  have h := near_le hx x
  rw [sub_self,(sq_zero _).mpr rfl] at h
  exact sub_eq_zero.mp ((sq_zero _).mp (le_antisymm h (sq_nonneg _)))

private lemma near_cont {x : HSpace A.N} (hx : x ∈ A.X) : ContinuousAt (nearPt A) x := by
  let e := (flat A.N).symm
  have bound (z : HSpace A.N) : ‖e (nearPt A z - z)‖ ≤ ‖e (x-z)‖ := by
    have h := near_le hx z
    rw [sq_eq,sq_eq] at h
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  have lim : Tendsto (fun z => e (x-z)) (𝓝 x) (𝓝 0) := by
    rw [show (0 : Hilb A.N) = e (x-x) from by rw [sub_self,map_zero]]
    exact (e.continuous.comp ((continuous_const (y:=x)).sub continuous_id)).tendsto x
  have close : Tendsto (fun z => e (nearPt A z - z)) (𝓝 x) (𝓝 0) :=
    squeeze_zero_norm bound (by simpa using lim.norm)
  have again := ((flat A.N).continuous.tendsto 0).comp close
  have sub : Tendsto (fun z => nearPt A z - z) (𝓝 x) (𝓝 0) := by
    simpa only [Function.comp_def,e,ContinuousLinearEquiv.apply_symm_apply,map_zero] using again
  unfold ContinuousAt
  rw [near_fix hx]
  simpa only [sub_add_cancel,zero_add] using sub.add (show Tendsto (fun v => v) (𝓝 x) (𝓝 x) from tendsto_id)

end Review06.Kahler
end


-- StationaryPoint
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} (R : Ret A)

private lemma near_perp (z : HSpace A.N) {w} (hw : Tan R (nearPt A z) w) :
    metric (nearPt A z - z) w = 0 := by
  let s := nearPt A z
  have hs : s ∈ A.X := near_in A z
  let g := fun t => R.f t - z
  have min : IsLocalMin (sq ∘ g) s := by
    filter_upwards [R.into s hs] with t ht
    change sq (R.f s - z) ≤ sq (R.f t - z)
    rw [R.fixed s hs]
    exact near_le ht z
  have dR := R.sm.differentiable (by simp) s
  have h := DFunLike.congr_fun min.fderiv_eq_zero w
  rw [fderiv_comp (f:=g) s ((sq_smooth _).differentiable (by simp) _) (dR.sub (differentiableAt_const z)),
    ContinuousLinearMap.comp_apply,sq_der] at h
  unfold g at h
  rw [fderiv_fun_sub dR (differentiableAt_const z),fderiv_fun_const,Pi.zero_apply,sub_zero,
    show fderiv ℝ R.f s w = w from hw,R.fixed s hs] at h
  exact (mul_eq_zero.mp h).resolve_left two_ne_zero

private lemma near_normal (z : HSpace A.N) : P R (nearPt A z) (nearPt A z-z) = 0 := by
  apply P_zero R (near_in A z)
  intro u hu
  rw [metric_comm]
  exact near_perp R _ hu

private abbrev Double (n : ℕ) := HSpace n × HSpace n

private def stationary (p : Double A.N) : Double A.N :=
  (p.1,p.2-R.f p.2 + P R (R.f p.2) (R.f p.2-p.1))

private lemma stationary_smooth : ContDiff ℝ ∞ (stationary R) := by
  have dr : ContDiff ℝ ∞ (fun p : Double A.N => R.f p.2) := R.sm.comp contDiff_snd
  exact contDiff_fst.prodMk
    ((contDiff_snd.sub dr).add (((P_smooth R).comp dr).clm_apply (dr.sub contDiff_fst)))

private lemma stationary_at (z : HSpace A.N) :
    stationary R (z,nearPt A z) = (z,0) := by
  simp only [stationary,R.fixed _ (near_in A z),sub_self,near_normal R,zero_add]

end Review06.Kahler
end


-- NormalInverse
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} (R : Ret A)

private lemma stationary_der {x} (hx : x ∈ A.X) (u : Double A.N) :
    fderiv ℝ (stationary R) (x,x) u = (u.1,u.2 - P R x u.1) := by
  let p : Double A.N := (x,x)
  let a : Double A.N →L[ℝ] HSpace A.N := ContinuousLinearMap.fst ℝ _ _
  let b : Double A.N →L[ℝ] HSpace A.N := ContinuousLinearMap.snd ℝ _ _
  have da := a.hasFDerivAt (x:=p)
  have db := b.hasFDerivAt (x:=p)
  have dr := (R.sm.differentiable (by simp) x).hasFDerivAt.comp p db
  have dp := ((P_smooth R).differentiable (by simp) (R.f x)).hasFDerivAt.comp p dr
  have dh := da.prodMk ((db.sub dr).add (dp.clm_apply (dr.sub da)))
  rw [show fderiv ℝ (stationary R) (x,x) = _ from dh.fderiv]
  apply Prod.ext
  · rfl
  · change u.2 - fderiv ℝ R.f x u.2 +
      (P R (R.f x) (fderiv ℝ R.f x u.2 - u.1) +
        fderiv ℝ (P R) (R.f x) (fderiv ℝ R.f x u.2) (R.f x-x)) = _
    rw [R.fixed _ hx,sub_self,map_zero,add_zero,map_sub,
      P_fixed R hx (image_tan R hx _),sub_add_sub_cancel]

private lemma stationary_inj {x} (hx : x ∈ A.X) :
    Function.Injective (fderiv ℝ (stationary R) (x,x)) := by
  intro u v he
  rw [stationary_der R hx,stationary_der R hx,Prod.mk.injEq] at he
  have h2 := he.2
  rw [he.1] at h2
  exact Prod.ext he.1 (by simpa only [sub_left_inj] using h2)

private lemma injective_near {x} (hx : x ∈ A.X) :
    ∃ W ∈ 𝓝 (x,x), InjOn (stationary R) W := by
  let L := fderiv ℝ (stationary R) (x,x)
  have hi : Function.Injective L.toLinearMap := stationary_inj R hx
  let E := (LinearEquiv.ofBijective L.toLinearMap
    ⟨hi,(LinearMap.injective_iff_surjective).mp hi⟩).toContinuousLinearEquiv
  have hs : HasStrictFDerivAt (stationary R) (E : Double A.N →L[ℝ] Double A.N) (x,x) :=
    (stationary_smooth R).contDiffAt.hasStrictFDerivAt (by simp)
  let g := HasStrictFDerivAt.localInverse _ _ _ hs
  refine ⟨{z | g (stationary R z) = z},hs.eventually_left_inverse,?_⟩
  intro u hu v hv e
  exact Eq.trans (Eq.symm hu) ((congrArg g e).trans hv)

end Review06.Kahler
end


-- NearestSmooth
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open FiniteCycleTemplates.W863SmoothChartLift (contDiffAt_lift_of_injective)
variable {A : Variety} (R : Ret A)
variable {x : HSpace A.N}

include R in
private lemma near_smooth (hx : x ∈ A.X) : ContDiffAt ℝ 1 (nearPt A) x := by
  let v := fun t => (t,nearPt A t)
  have hv : ContDiffAt ℝ 1 v x := by
    apply contDiffAt_lift_of_injective (f:=stationary R) (g:=fun t => (t,0)) one_ne_zero
    · exact (stationary_smooth R).contDiffAt.of_le (by simp)
    · exact contDiffAt_id.prodMk contDiffAt_const
    · exact continuousAt_id.prodMk_nhds (near_cont hx)
    · exact Eventually.of_forall (stationary_at R)
    · dsimp only [v]
      rw [near_fix hx]
      exact stationary_inj R hx
  exact hv.snd

private lemma near_derivative (hx : x ∈ A.X) :
    fderiv ℝ (nearPt A) x = P R x := by
  let v := fun t => (t,nearPt A t)
  have dv := (hasFDerivAt_id (𝕜:=ℝ) x).prodMk ((near_smooth R hx).differentiableAt
    one_ne_zero).hasFDerivAt
  have dF := (stationary_smooth R).differentiable (by simp) (v x)
  have dS : HasFDerivAt (fun t => (t, (0 : HSpace A.N)))
      ((fderiv ℝ (stationary R) (v x)).comp
        ((ContinuousLinearMap.id ℝ (HSpace A.N)).prod (fderiv ℝ (nearPt A) x))) x := by
    rw [show (fun t => (t,(0 : HSpace A.N))) = (stationary R) ∘ v from
      (funext (stationary_at R)).symm]
    exact dF.hasFDerivAt.comp x dv
  have e := dS.unique ((hasFDerivAt_id (𝕜:=ℝ) x).prodMk (hasFDerivAt_const _ _))
  apply ContinuousLinearMap.ext
  intro w
  have hw := DFunLike.congr_fun e w
  rw [ContinuousLinearMap.comp_apply,show v x = (x,x) from by simp [v,near_fix hx],
    stationary_der R hx] at hw
  exact sub_eq_zero.mp (congrArg Prod.snd hw)

private lemma near_tangent (x v : HSpace A.N) (dx : DifferentiableAt ℝ (nearPt A) x) :
    Tan R (nearPt A x) (fderiv ℝ (nearPt A) x v) := by
  have h : R.f ∘ nearPt A =ᶠ[𝓝 x] nearPt A :=
    Eventually.of_forall fun y => R.fixed _ (near_in A y)
  have e := h.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp x (R.sm.differentiable (by simp) _) dx] at e
  exact DFunLike.congr_fun e v

end Review06.Kahler
end


-- EuclideanIntegral
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open MeasureTheory

private def ambientDiv (V : HSpace n → HSpace n) (x : HSpace n) :=
  ∑ i, metric (unitVector n i) (fderiv ℝ V x (unitVector n i))

private lemma continuous_div_at {V : HSpace n → HSpace n} {x : HSpace n}
    (h : ContDiffAt ℝ 1 V x) : ContinuousAt (ambientDiv V) x := by
  unfold ContinuousAt ambientDiv
  refine tendsto_finsetSum _ fun i _ => ?_
  exact (metricL (unitVector n i)).continuous.continuousAt.tendsto.comp
    ((h.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).tendsto

private lemma int_der_zero {g : HSpace n → ℝ} (hg : ContDiff ℝ 1 g) (cg : HasCompactSupport g)
    (u : HSpace n) :
    ∫ x, fderiv ℝ g x u = 0 := by
  have c : Continuous (fun x => fderiv ℝ g x u) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have i1 : Integrable (fun x => fderiv ℝ g x u) volume :=
    c.integrable_of_hasCompactSupport (cg.fderiv_apply ℝ u)
  have i2 : Integrable g volume := hg.continuous.integrable_of_hasCompactSupport cg
  have e := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ:=volume) (g:=g) (v:=u)
    (f:=fun _ => (1:ℝ)) (by simp) (by simpa using i1) (by simpa using i2)
    (fun _ _ => differentiableAt_const 1) (fun x _ => hg.differentiable one_ne_zero x)
  simpa using e

private lemma compact_linear {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : HSpace n → E} (h : HasCompactSupport g) (L : E →L[ℝ] F) :
    HasCompactSupport (fun x => L (g x)) := by
  apply HasCompactSupport.intro (K:=tsupport g) h
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport hx,map_zero]

private lemma int_ambient_zero {V : HSpace n → HSpace n} (h : ContDiff ℝ 1 V) (c : HasCompactSupport V) :
    ∫ x, ambientDiv V x = 0 := by
  unfold ambientDiv
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro i _
    have t := int_der_zero ((metricL (unitVector n i)).contDiff.comp h)
      (compact_linear c _) (unitVector n i)
    have he (x) : fderiv ℝ (metricL (unitVector n i) ∘ V) x (unitVector n i) =
        metric (unitVector n i) (fderiv ℝ V x (unitVector n i)) := by
      rw [fderiv_comp x (metricL _).differentiableAt (h.differentiable one_ne_zero x),
        (metricL _).hasFDerivAt.fderiv]
      rfl
    simp only [he] at t
    exact t
  · intro i _
    exact ((metricL (unitVector n i)).continuous.comp
      ((h.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
        (compact_linear (c.fderiv_apply ℝ _) _)

end Review06.Kahler
end


-- DivergenceProduct
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open MeasureTheory Review06.Hyper Review06.Forms

private lemma ambient_vanish {V : HSpace n → HSpace n} (h : ContDiff ℝ 1 V)
    (c : HasCompactSupport V) (hn : ∀ x, 0 ≤ ambientDiv V x) (x) : ambientDiv V x = 0 := by
  by_contra ne
  have C : Continuous (ambientDiv V) :=
    continuous_iff_continuousAt.mpr fun _ => continuous_div_at h.contDiffAt
  have K : HasCompactSupport (ambientDiv V) := by
    apply HasCompactSupport.intro (K:=tsupport V) c
    intro y hy
    simp [ambientDiv,fderiv_of_notMem_tsupport ℝ hy,← metricL_val]
  have ht := C.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ:=volume) K hn ne
  exact lt_irrefl _ (ht.trans_eq (int_ambient_zero h c))

private lemma div_product {V : HSpace n → HSpace n} {g : HSpace n → ℝ} {x : HSpace n}
    (S : Index n → HSpace n) (dg : DifferentiableAt ℝ g x)
    (dV : DifferentiableAt ℝ V x) (hS : ∑ i, metric (unitVector n i) (V x) • S i = V x) :
    ∑ i, metric (unitVector n i) (fderiv ℝ (fun y => g y • V y) x (S i)) =
    g x * ∑ i, metric (unitVector n i) (fderiv ℝ V x (S i)) + fderiv ℝ g x (V x) := by
  have h := congrArg (fderiv ℝ g x) hS
  simp only [map_sum,map_smul,smul_eq_mul] at h
  rw [fderiv_fun_smul dg dV]
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,← metricL_val,map_add,map_smul,smul_eq_mul,
    Finset.sum_add_distrib,← Finset.mul_sum]
  congr 1
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

variable {A : Variety} (R : Ret A)

private lemma divergence_product {V : HSpace A.N → HSpace A.N} {g : HSpace A.N → ℝ} {x : HSpace A.N}
    (hx : x ∈ A.X) (dg : DifferentiableAt ℝ g x) (dV : DifferentiableAt ℝ V x)
    (tv : Tan R x (V x)) :
    divergence R (fun y => g y • V y) x =
      g x * divergence R V x + fderiv ℝ g x (V x) := by
  refine div_product _ dg dV ?_
  have h := congrArg (P R x) (unit_sum (V x))
  simpa only [map_sum,map_smul,field_value,P_fixed R hx tv] using h

private lemma divergence_cont {V : HSpace A.N → HSpace A.N} (dV : ContDiff ℝ ∞ V) :
    Continuous (divergence R V) := by
  apply continuous_finsetSum
  intro i _
  exact (metricL _).continuous.comp
    ((dV.continuous_fderiv (by simp)).clm_apply (field_smooth R i).continuous)

end Review06.Kahler
end


-- TubularRegion
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} (R : Ret A)

private lemma small_sq (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ v : HSpace n, sq v ≤ r → ‖v‖ < δ := by
  obtain ⟨t,ht,ht'⟩ := Metric.continuousAt_iff.mp ((flat n).continuous.continuousAt
    (x:=0)) δ hδ
  refine ⟨t^2 / 2,by positivity,fun v hv => ?_⟩
  rw [sq_eq] at hv
  have b : dist ((flat n).symm v) 0 < t := by
    rw [dist_zero_right,← sq_lt_sq₀ (norm_nonneg _) ht.le]
    nlinarith
  simpa only [ContinuousLinearEquiv.apply_symm_apply,map_zero,dist_zero_right] using ht' b

private lemma near_div {x} (hx : x ∈ A.X) {V : HSpace A.N → HSpace A.N}
    (dV : ContDiff ℝ ∞ V) :
    ambientDiv (V ∘ nearPt A) x = divergence R V x := by
  unfold ambientDiv divergence
  rw [fderiv_comp x (dV.differentiable (by simp) _)
    ((near_smooth R hx).differentiableAt one_ne_zero),near_derivative R hx,near_fix hx]
  simp only [ContinuousLinearMap.comp_apply,field_value]

include R in
private lemma has_tube {V : HSpace A.N → HSpace A.N} (dV : ContDiff ℝ ∞ V)
    (hp : ∀ x ∈ A.X, 0 < divergence R V x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Metric.cthickening δ A.X,
      ContDiffAt ℝ 1 (nearPt A) x ∧ 0 < ambientDiv (V ∘ nearPt A) x := by
  let S := {x | ContDiffAt ℝ 1 (nearPt A) x ∧ 0 < ambientDiv (V ∘ nearPt A) x}
  have hs : A.X ⊆ interior S := by
    intro x hx
    have sn := near_smooth R hx
    have hv : ContDiffAt ℝ 1 (V ∘ nearPt A) x :=
      (dV.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffAt.comp x sn
    apply mem_interior_iff_mem_nhds.mpr
    have pos : 0 < ambientDiv (V ∘ nearPt A) x := (near_div R hx dV).symm ▸ hp x hx
    exact (sn.eventually (by simp)).and ((continuous_div_at hv).eventually (Ioi_mem_nhds pos))
  obtain ⟨δ,hδ,hd⟩ := (compact_X A).exists_cthickening_subset_open isOpen_interior hs
  exact ⟨δ,hδ,fun x h => show x ∈ S from interior_subset (hd h)⟩

end Review06.Kahler
end


-- TubeWeight
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} (R : Ret A) {V : HSpace A.N → HSpace A.N}

private def tubeWeight (A : Variety) (r : ℝ) (z : HSpace A.N) :=
  Real.smoothTransition (r - sq (nearPt A z - z))

private lemma tubeWeight_smooth (r : ℝ) {z} (hz : ContDiffAt ℝ 1 (nearPt A) z) :
    ContDiffAt ℝ 1 (tubeWeight A r) z := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact (h.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffAt.comp z
    (contDiffAt_const.sub (((sq_smooth _).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffAt.comp z
      (hz.sub contDiffAt_id)))

private lemma tubeWeight_zero {δ r : ℝ} (hr : ∀ v : HSpace A.N, sq v ≤ r → ‖v‖ < δ)
    {z} (hz : z ∉ Metric.cthickening δ A.X) : tubeWeight A r z = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  apply sub_nonpos.mpr
  contrapose! hz
  apply Metric.mem_cthickening_of_dist_le _ _ _ _ (near_in A z)
  rw [dist_comm,dist_eq_norm]
  exact (hr _ hz.le).le

include R in
private lemma tubeWeight_der (r : ℝ) {z} (hz : ContDiffAt ℝ 1 (nearPt A) z)
    (hV : ∀ x ∈ A.X, Tan R x (V x)) :
    fderiv ℝ (tubeWeight A r) z ((V ∘ nearPt A) z) = 0 := by
  let f := fun z => nearPt A z - id z
  let g := fun z => r - (sq ∘ f) z
  let v := (V ∘ nearPt A) z
  have dS := hz.differentiableAt one_ne_zero
  have dF : DifferentiableAt ℝ f z := dS.sub differentiableAt_id
  have dH := (sq_smooth A.N).differentiable (by simp) (f z)
  have dG : DifferentiableAt ℝ g z := (differentiableAt_const r).sub (dH.comp z dF)
  have hg : fderiv ℝ g z v = 0 := by
    have hn : Tan R (nearPt A z) (fderiv ℝ (nearPt A) z v - v) := by
      unfold Tan
      rw [map_sub,show fderiv ℝ R.f _ _ = _ from near_tangent R z v dS,
        show fderiv ℝ R.f (nearPt A z) v = v from hV _ (near_in A z)]
    unfold g
    rw [fderiv_fun_sub (differentiableAt_const r) (dH.comp z dF),fderiv_fun_const,
      fderiv_comp z dH dF,sub_apply,Pi.zero_apply,ContinuousLinearMap.comp_apply,sq_der]
    unfold f
    rw [fderiv_fun_sub dS differentiableAt_id,fderiv_id,sub_apply,
      ContinuousLinearMap.id_apply,id_eq,near_perp R z hn,mul_zero,sub_zero]
    rfl
  have t : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  change fderiv ℝ (Real.smoothTransition ∘ g) z v = 0
  rw [fderiv_comp z (t.differentiable (by simp) _) dG,ContinuousLinearMap.comp_apply,hg,map_zero]

end Review06.Kahler
end


-- StrictDivergence
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} (R : Ret A)

private lemma no_strict_div {V : HSpace A.N → HSpace A.N} (dV : ContDiff ℝ ∞ V)
    (hV : ∀ x ∈ A.X, Tan R x (V x)) (hp : ∀ x ∈ A.X, 0 < divergence R V x) : False := by
  obtain ⟨δ,hδ,hd⟩ := has_tube R dV hp
  obtain ⟨r,hr,hr'⟩ := small_sq A.N hδ
  let K := Metric.cthickening δ A.X
  have k : IsCompact K := (compact_X A).cthickening
  let W := V ∘ nearPt A
  let F := fun z => tubeWeight A r z • W z
  have dw (z) (hz : z ∈ K) : ContDiffAt ℝ 1 W z :=
    (dV.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffAt.comp z (hd z hz).1
  have outside (z) (hz : z ∉ K) : F z = 0 := by
    unfold F
    rw [tubeWeight_zero hr' hz,zero_smul]
  have ez (z) (hz : z ∉ K) : F =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [k.isClosed.isOpen_compl.mem_nhds hz] with u hu
    exact outside u hu
  have sf : ContDiff ℝ 1 F := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ K
    · exact (tubeWeight_smooth r (hd z hz).1).smul (dw z hz)
    · exact contDiffAt_const.congr_of_eventuallyEq (ez z hz)
  have df (z) (hz : z ∈ K) : ambientDiv F z = tubeWeight A r z * ambientDiv W z := by
    unfold F ambientDiv
    rw [div_product _ ((tubeWeight_smooth _ (hd z hz).1).differentiableAt one_ne_zero)
      ((dw z hz).differentiableAt one_ne_zero) (unit_sum _),
      tubeWeight_der R r (hd z hz).1 hV,add_zero]
  have nn (z) : 0 ≤ ambientDiv F z := by
    by_cases hz : z ∈ K
    · rw [df z hz]
      exact mul_nonneg (Real.smoothTransition.nonneg _) (hd z hz).2.le
    · simp [ambientDiv,(ez z hz).fderiv_eq,← metricL_val]
  obtain ⟨x,hx⟩ := A.smooth.2.1.nonempty
  have hK : x ∈ K := Metric.mem_cthickening_of_dist_le _ x _ _ hx (by simpa using hδ.le)
  have hpos : 0 < tubeWeight A r x := by
    apply Real.smoothTransition.pos_of_pos
    rw [near_fix hx,sub_self,(sq_zero _).mpr rfl,sub_zero]
    exact hr
  have zero := ambient_vanish sf (HasCompactSupport.intro k outside) nn x
  rw [df x hK] at zero
  exact (mul_pos hpos (hd x hK).2).ne' zero

end Review06.Kahler
end


-- RadialCut
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms

private def radCut (M r t : ℝ) := Real.smoothTransition (r-t) * Real.exp (-M*t)

private lemma radCut_smooth (M r : ℝ) : ContDiff ℝ ∞ (radCut M r) := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  exact (h.comp (contDiff_const.sub contDiff_id)).mul (contDiff_const.mul contDiff_id).exp

private lemma radCut_der (M r t : ℝ) : deriv (radCut M r) t ≤ -M * radCut M r t := by
  let g (s : ℝ) := Real.smoothTransition (r-s)
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hg : ContDiff ℝ ∞ g := h.comp (contDiff_const.sub contDiff_id)
  have mono : Antitone g :=
    fun _ _ hxy => Real.smoothTransition.monotone (sub_le_sub_left hxy _)
  have e : HasDerivAt (fun s : ℝ => Real.exp (-M*s)) (Real.exp (-M*t)*(-M)) t := by
    simpa using ((hasDerivAt_id' t).const_mul (-M)).exp
  change deriv (fun s => g s * Real.exp (-M*s)) t ≤ -M * (g t * Real.exp (-M*t))
  rw [deriv_fun_mul (hg.differentiable (by simp) _) e.differentiableAt,e.deriv]
  have : deriv g t * Real.exp (-M*t) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg mono.deriv_nonpos (Real.exp_pos _).le
  linarith

private lemma radCut_nonneg (M r t : ℝ) : 0 ≤ radCut M r t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.exp_pos _).le

private lemma radCut_le {M t : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t) (r : ℝ) : radCut M r t ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hM) ht))

private lemma radCut_pos {t r : ℝ} (h : t < r) (M : ℝ) : 0 < radCut M r t :=
  mul_pos (Real.smoothTransition.pos_of_pos (sub_pos.mpr h)) (Real.exp_pos _)

private lemma radCut_zero {t r : ℝ} (h : r ≤ t) (M : ℝ) : radCut M r t = 0 := by
  rw [radCut,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h),zero_mul]

end Review06.Kahler
end


-- RadialField
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} (R : Ret A)

private def radDist (p z : HSpace n) := sq (z-p)

private lemma radDist_smooth (p : HSpace n) : ContDiff ℝ ∞ (radDist p) :=
  (sq_smooth _).comp (contDiff_id.sub contDiff_const)

private def radial (p z : HSpace A.N) := P R z (z-p)

private lemma radial_smooth (p : HSpace A.N) : ContDiff ℝ ∞ (radial R p) :=
  (P_smooth R).clm_apply (contDiff_id.sub contDiff_const)

private lemma radial_tan (p : HSpace A.N) {z} (hz : z ∈ A.X) : Tan R z (radial R p z) :=
  P_tan R hz _

private lemma radial_eval (p : HSpace A.N) {z} (hz : z ∈ A.X) :
    fderiv ℝ (radDist p) z (radial R p z) = 2 * sq (radial R p z) := by
  let g := fun v => id v - p
  have d := differentiableAt_id (𝕜:=ℝ) (x:=z)
  change fderiv ℝ (sq ∘ g) z _ = _
  rw [fderiv_comp z ((sq_smooth _).differentiable (by simp) _) (show DifferentiableAt ℝ g z from d.sub (differentiableAt_const p)),
    ContinuousLinearMap.comp_apply,sq_der]
  unfold g radial
  rw [fderiv_fun_sub d (differentiableAt_const p),fderiv_id,fderiv_fun_const,Pi.zero_apply,sub_zero,
    ContinuousLinearMap.id_apply,id_eq,P_selfadjoint R hz]
  rw [sq,P_pair R (P_tan R hz _)]

private lemma radial_unique {y} (hy : y ∈ A.X) :
    ∃ δ > (0 : ℝ), ∀ p ∈ A.X, dist p y < δ → ∀ z ∈ A.X, dist z y < δ →
      radial R p z = 0 → z = p := by
  obtain ⟨W,hW,hi⟩ := injective_near R hy
  obtain ⟨δ,hδ,hw⟩ := Metric.mem_nhds_iff.mp hW
  refine ⟨δ,hδ,?_⟩
  intro p hp dp z hz dz h
  have hpz : (p,z) ∈ W := hw (Metric.mem_ball.mpr (by rw [Prod.dist_eq];exact max_lt dp dz))
  have hpp : (p,p) ∈ W := hw (Metric.mem_ball.mpr (by rw [Prod.dist_eq];exact max_lt dp dp))
  have e : stationary R (p,z) = stationary R (p,p) := by
    unfold radial at h
    simp only [stationary,R.fixed _ hz,R.fixed _ hp,sub_self,zero_add,h,map_zero]
  exact congrArg Prod.snd (hi hpz hpp e)

private lemma radial_center {B : Set (HSpace A.N)} (hB : B ⊆ A.X) {y}
    (hy : y ∈ A.X) (hb : y ∈ closure B) :
    ∃ p ∈ B, ∃ r : ℝ, radDist p y < r ∧
      ∀ z ∈ A.X, radDist p z ≤ r → radial R p z = 0 → z = p := by
  obtain ⟨δ,hδ,hd⟩ := radial_unique R hy
  obtain ⟨r,hr,hs⟩ := small_sq A.N (half_pos hδ)
  have small : ∀ᶠ p in 𝓝 y, sq (y-p) < r := by
    have hc : Continuous (fun p => sq (y-p)) :=
      (sq_smooth _).continuous.comp (continuous_const.sub continuous_id)
    exact (hc.tendsto y).eventually (Iio_mem_nhds (by
      rw [sub_self,(sq_zero _).mpr rfl]
      exact hr))
  obtain ⟨p,hp,hb'⟩ := mem_closure_iff_nhds.mp hb _ small
  refine ⟨p,hb',r,hp,?_⟩
  have dp : dist p y < δ/2 := by rw [dist_comm,dist_eq_norm];exact hs _ (le_of_lt hp)
  intro z hz dz
  have dpz : dist z p < δ/2 := by rw [dist_eq_norm];exact hs _ dz
  exact hd p (hB hb') (dp.trans (half_lt_self hδ)) z hz
    ((dist_triangle z p y).trans_lt (by linarith))

end Review06.Kahler
end


-- RadialDivergence
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} (R : Ret A)

private def damp (p : HSpace A.N) (M r : ℝ) (z : HSpace A.N) :=
  radCut M r (radDist p z) • radial R p z

private lemma damp_smooth (p : HSpace A.N) (M r : ℝ) : ContDiff ℝ ∞ (damp R p M r) :=
  ((radCut_smooth M r).comp (radDist_smooth p)).smul (radial_smooth R p)

private lemma damp_tan (p : HSpace A.N) (M r : ℝ) {z} (hz : z ∈ A.X) :
    Tan R z (damp R p M r z) := by
  unfold Tan damp
  rw [map_smul,show fderiv ℝ R.f z _ = _ from radial_tan R p hz]

private lemma damp_div (p : HSpace A.N) (M r : ℝ) {z} (hz : z ∈ A.X) :
    divergence R (damp R p M r) z ≤
      radCut M r (radDist p z) * (divergence R (radial R p) z - M * (2 * sq (radial R p z))) := by
  have df := (radDist_smooth p).differentiable (by simp) z
  have dg := (radCut_smooth M r).differentiable (by simp) (radDist p z)
  have e := dg.hasDerivAt.comp_hasFDerivAt z df.hasFDerivAt
  change divergence R (fun x => (radCut M r ∘ radDist p) x • radial R p x) z ≤ _
  rw [divergence_product R hz e.differentiableAt
    ((radial_smooth R p).differentiable (by simp) z) (radial_tan R p hz),
    e.fderiv,smul_apply,smul_eq_mul,radial_eval R p hz,Function.comp_apply]
  have h := mul_le_mul_of_nonneg_right (radCut_der M r (radDist p z))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg (radial R p z)))
  linarith

private lemma div_scaled_difference (M : ℝ) {V W : HSpace A.N → HSpace A.N}
    (dV : ContDiff ℝ ∞ V) (dW : ContDiff ℝ ∞ W) (z : HSpace A.N) :
    divergence R (fun y => M • V y - W y) z = M * divergence R V z - divergence R W z := by
  have d1 := dV.differentiable (by simp) z
  have d2 : DifferentiableAt ℝ (fun y => M • V y) z := d1.const_smul M
  unfold divergence
  rw [fderiv_fun_sub d2 (dW.differentiable (by simp) _),fderiv_fun_const_smul d1]
  simp only [sub_apply,smul_apply,← metricL_val,map_sub,map_smul,smul_eq_mul,
    Finset.sum_sub_distrib,Finset.mul_sum]

end Review06.Kahler
end


-- RadialConstant
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} (R : Ret A)

private structure Admissible (V : HSpace A.N → HSpace A.N) : Prop where
  sm : ContDiff ℝ ∞ V
  tan : ∀ x ∈ A.X, Tan R x (V x)
  nn : ∀ x ∈ A.X, 0 ≤ divergence R V x

private def good : Set (HSpace A.N) :=
  {x | ∃ V : HSpace A.N → HSpace A.N, Admissible R V ∧ 0 < divergence R V x}

private lemma good_open : IsOpen (good R) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨V,hV,hp⟩
  filter_upwards [(divergence_cont R hV.sm).continuousAt.eventually (Ioi_mem_nhds hp)] with z hz
  exact ⟨V,hV,hz⟩

private lemma radial_constant {p : HSpace A.N} {V : HSpace A.N → HSpace A.N} {r : ℝ}
    (hp : p ∈ A.X) (hr : 0 < r) (hV : Admissible R V) (dv : 0 < divergence R V p)
    (iso : ∀ z ∈ A.X, radDist p z ≤ r → radial R p z = 0 → z = p) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ A.X, radDist p z ≤ r →
      divergence R (radial R p) z < M * (divergence R V z + 2 * sq (radial R p z)) := by
  let D := fun z => divergence R V z + 2 * sq (radial R p z)
  let K := A.X ∩ {z | radDist p z ≤ r}
  have cK : IsCompact K := (compact_X A).inter_right
    (isClosed_le (radDist_smooth p).continuous continuous_const)
  have dp : ∀ z ∈ K, 0 < D z := by
    rintro z ⟨hz,hs⟩
    by_cases hz' : radial R p z = 0
    · have e := iso z hz hs hz'
      exact add_pos_of_pos_of_nonneg (e.symm ▸ dv) (mul_nonneg (by norm_num) (sq_nonneg _))
    · have hsq := (sq_nonneg (radial R p z)).lt_of_ne (fun he => hz' ((sq_zero _).mp he.symm))
      exact add_pos_of_nonneg_of_pos (hV.nn z hz) (mul_pos (by norm_num) hsq)
  have hc : Continuous D := (divergence_cont R hV.sm).add
    (continuous_const.mul ((sq_smooth _).continuous.comp (radial_smooth R p).continuous))
  have hK : p ∈ K := ⟨hp,by
    change radDist p p ≤ r
    rw [radDist,sub_self,(sq_zero _).mpr rfl]
    exact hr.le⟩
  let f := fun z => divergence R (radial R p) z / D z
  have df : ContinuousOn f K :=
    (divergence_cont R (radial_smooth R p)).continuousOn.div hc.continuousOn
      (fun z hz => (dp z hz).ne')
  obtain ⟨a,ha,hf⟩ := cK.exists_isMaxOn ⟨p,hK⟩ df
  obtain ⟨M,hm⟩ := exists_gt (max (f a) 0)
  refine ⟨M,(max_lt_iff.mp hm).2,?_⟩
  intro z hz hs
  exact (div_lt_iff₀ (dp z ⟨hz,hs⟩)).mp ((hf (show z ∈ K from ⟨hz,hs⟩)).trans_lt
    (max_lt_iff.mp hm).1)

end Review06.Kahler
end


-- GoodNeighborhood
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} (R : Ret A)

private lemma good_propagate {y} (hy : y ∈ A.X) (hc : y ∈ closure (A.X ∩ good R)) :
    y ∈ good R := by
  obtain ⟨p,⟨hp,V,hV,dv⟩,r,hy',iso⟩ := radial_center R inter_subset_left hy hc
  have hr : 0 < r := lt_of_le_of_lt (sq_nonneg _) hy'
  obtain ⟨M,hm,hM⟩ := radial_constant R hp hr hV dv iso
  let F := fun z => M • V z - damp R p M r z
  have estimate (z) (hz : z ∈ A.X) :
      radCut M r (radDist p z) *
        (M * (divergence R V z + 2 * sq (radial R p z)) - divergence R (radial R p) z)
        ≤ divergence R F z := by
    unfold F
    rw [div_scaled_difference R M hV.sm (damp_smooth R _ _ _)]
    have hh := damp_div R p M r hz
    have h1 := mul_le_mul_of_nonneg_right (radCut_le hm.le
      (show 0 ≤ radDist p z from sq_nonneg _) r) (mul_nonneg hm.le (hV.nn z hz))
    linarith
  refine ⟨F,⟨((contDiff_const (c:=M)).smul hV.sm).sub (damp_smooth R p M r),?_,?_⟩,?_⟩
  · intro z hz
    unfold Tan F
    rw [map_sub,map_smul,show fderiv ℝ R.f z _ = _ from hV.tan z hz,
      show fderiv ℝ R.f z _ = _ from damp_tan R p M r hz]
  · intro z hz
    apply le_trans _ (estimate z hz)
    rcases le_total (radDist p z) r with hs|hs
    · exact mul_nonneg (radCut_nonneg _ _ _) (sub_nonneg.mpr (hM z hz hs).le)
    · rw [radCut_zero hs,zero_mul]
  · exact lt_of_lt_of_le (mul_pos (radCut_pos hy' M) (sub_pos.mpr (hM y hy hy'.le)))
      (estimate y hy)

private lemma good_everywhere (hn : (A.X ∩ good R).Nonempty) : A.X ⊆ good R := by
  let W := (closure (A.X ∩ good R))ᶜ
  have cov : A.X ⊆ good R ∪ W := by
    intro z hz
    by_cases h : z ∈ closure (A.X ∩ good R)
    · exact Or.inl (good_propagate R hz h)
    · exact Or.inr h
  intro z hz
  by_contra h
  have hw : z ∈ W := Or.resolve_left (cov hz) h
  obtain ⟨a,ha,hg,hc⟩ := A.smooth.2.1.isPreconnected _ _ (good_open R)
    isClosed_closure.isOpen_compl cov hn ⟨z,hz,hw⟩
  exact hc (subset_closure ⟨ha,hg⟩)

end Review06.Kahler
end


-- GlobalDivergence
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} (R : Ret A)

private lemma divergence_sum {ι : Type} (S : Finset ι) (V : ι → HSpace A.N → HSpace A.N)
    (dV : ∀ i, ContDiff ℝ ∞ (V i)) (x) :
    divergence R (fun y => ∑ i ∈ S, V i y) x = ∑ i ∈ S, divergence R (V i) x := by
  unfold divergence
  rw [fderiv_fun_sum (A:=V) (fun i _ => (dV i).differentiable (by simp) x)]
  simp only [sum_apply,← metricL_val,map_sum]
  rw [Finset.sum_comm]

private theorem no_flux : NoFlux R := by
  intro W hW tW nW x hx
  by_contra hn
  have ne : (A.X ∩ good R).Nonempty :=
    ⟨x,hx,W,⟨hW,tW,nW⟩,lt_of_le_of_ne (nW x hx) (Ne.symm hn)⟩
  have h : ∀ p : A.X, ∃ V, Admissible R V ∧ 0 < divergence R V p :=
    fun p => good_everywhere R ne p.property
  choose V hv hp using h
  let U := fun p : A.X => {z | 0 < divergence R (V p) z}
  have op : ∀ p, IsOpen (U p) :=
    fun p => isOpen_lt continuous_const (divergence_cont R (hv p).sm)
  have cv : A.X ⊆ ⋃ p, U p := fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,hp _⟩
  obtain ⟨S,hS⟩ := (compact_X A).elim_finite_subcover U op cv
  apply no_strict_div R (V:=fun z => ∑ i ∈ S, V i z)
  · exact ContDiff.sum fun i _ => (hv i).sm
  · intro z hz
    unfold Tan
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (hv i).tan z hz
  · intro z hz
    rw [divergence_sum R S V (fun i => (hv i).sm)]
    obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp (hS hz)
    exact Finset.sum_pos' (fun j _ => (hv j).nn z hz) ⟨i,hi,hi'⟩

private theorem unique_exact {a : Form A q} (ha : Smooth a)
    (h : Vanish A (rawDelta R q (extDeriv a))) : Vanish A (extDeriv a) :=
  unique_of_divergence R (no_flux R) ha h

end Review06.Kahler
end


-- PositiveMean
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

section PositiveMean

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

private def negCone (X : Type) [TopologicalSpace X] : Set C(X,ℝ) := {f | ∀ x, f x < 0}

omit [T2Space X] in
private lemma negCone_open : IsOpen (negCone X) := by
  have h : IsClosed {p : C(X,ℝ) × X | 0 ≤ p.1 p.2} :=
    isClosed_le continuous_const continuous_eval
  have e : negCone X = (Prod.fst '' {p : C(X,ℝ) × X | 0 ≤ p.1 p.2})ᶜ := by
    ext f
    simp only [negCone,mem_ofPred_eq,mem_compl_iff,mem_image,Prod.exists]
    simp
  rw [e]
  exact (isClosedMap_fst_of_compactSpace _ h).isOpen_compl

omit [CompactSpace X] [T2Space X] in
private lemma negCone_convex : Convex ℝ (negCone X) := by
  intro a ha b hb u v hu hv he x
  change u * a x + v * b x < 0
  rcases eq_or_lt_of_le hu with h|h
  · have e : v = 1 := by linarith
    simpa [← h,e] using hb x
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h (ha x))
      (mul_nonpos_of_nonneg_of_nonpos hv (hb x).le)

private lemma positive_mean (D : Submodule ℝ C(X,ℝ)) (hD : Disjoint (negCone X) (D : Set C(X,ℝ))) :
    ∃ I : C(X,ℝ) →L[ℝ] ℝ, I 1 = 1 ∧ (∀ f ∈ D, I f = 0) ∧
      (∀ f : C(X,ℝ), (∀ x, 0 < f x) → 0 < I f) ∧ (∀ f : C(X,ℝ), (∀ x, 0 ≤ f x) → 0 ≤ I f) := by
  obtain ⟨L,u,hs,ht⟩ := geometric_hahn_banach_open negCone_convex negCone_open D.convex hD
  have hu : u ≤ 0 := by simpa using ht 0 D.zero_mem
  have hl (f : C(X,ℝ)) (hf : ∀ x, 0 < f x) : 0 < L f := by
    have h : -f ∈ negCone X := fun x => neg_neg_of_pos (hf x)
    have e := (hs _ h).trans_le hu
    simpa using e
  have h1 := hl 1 (fun _ => one_pos)
  have nz := h1.ne'
  let I := (L 1)⁻¹ • L
  have e1 : I 1 = 1 := inv_mul_cancel₀ nz
  have ip (f : C(X,ℝ)) (hf : ∀ x, 0 < f x) : 0 < I f :=
    mul_pos (inv_pos.mpr h1) (hl f hf)
  refine ⟨I,e1,?_,ip,?_⟩
  · intro f hf
    have e : L f = 0 := by
      by_contra hh
      have hu' := ht _ (D.smul_mem ((u-1)/(L f)) hf)
      rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hh] at hu'
      linarith
    change (L 1)⁻¹ * L f = 0
    rw [e,mul_zero]
  · intro f hf
    by_contra! hn
    have hpos : ∀ x, 0 < (f + (-I f) • (1 : C(X,ℝ))) x := by
      intro x
      change 0 < f x + -I f * 1
      rw [mul_one]
      exact add_pos_of_nonneg_of_pos (hf x) (neg_pos.mpr hn)
    have ht' := ip _ hpos
    rw [map_add,map_smul,e1,smul_eq_mul,mul_one,add_neg_cancel] at ht'
    exact lt_irrefl _ ht'

end PositiveMean
end Review06.Kahler
end


-- DivergenceSpace
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} (R : Ret A)

instance compact_carrier (A : Variety) : CompactSpace A.X :=
  isCompact_iff_compactSpace.mp (compact_X A)

private lemma divergence_add {V W : HSpace A.N → HSpace A.N}
    (dV : ContDiff ℝ ∞ V) (dW : ContDiff ℝ ∞ W) (z) :
    divergence R (fun y => V y + W y) z = divergence R V z + divergence R W z := by
  unfold divergence
  rw [fderiv_fun_add (dV.differentiable (by simp) _) (dW.differentiable (by simp) _)]
  simp only [add_apply,← metricL_val,map_add,Finset.sum_add_distrib]

private lemma divergence_smul (M : ℝ) {V : HSpace A.N → HSpace A.N}
    (dV : ContDiff ℝ ∞ V) (z) :
    divergence R (fun y => M • V y) z = M * divergence R V z := by
  unfold divergence
  rw [fderiv_fun_const_smul (dV.differentiable (by simp) _)]
  simp only [smul_apply,← metricL_val,map_smul,smul_eq_mul,Finset.mul_sum]

private def divSpace : Submodule ℝ C(A.X,ℝ) where
  carrier := {f | ∃ V : HSpace A.N → HSpace A.N, ContDiff ℝ ∞ V ∧
    (∀ x ∈ A.X, Tan R x (V x)) ∧ ∀ x : A.X, f x = divergence R V x}
  zero_mem' := by
    refine ⟨fun _ => 0,contDiff_const,fun x _ => map_zero _,?_⟩
    intro x
    simp [divergence,← metricL_val]
  add_mem' := by
    rintro f g ⟨V,dV,tV,hV⟩ ⟨W,dW,tW,hW⟩
    refine ⟨fun y => V y + W y,dV.add dW,?_,?_⟩
    · intro x hx
      unfold Tan
      rw [map_add,show fderiv ℝ R.f x _ = _ from tV x hx,show fderiv ℝ R.f x _ = _ from tW x hx]
    · intro x
      rw [ContinuousMap.add_apply,hV,hW,divergence_add R dV dW]
  smul_mem' := by
    rintro t f ⟨V,dV,tV,hV⟩
    refine ⟨fun y => t • V y,(contDiff_const (c:=t)).smul dV,?_,?_⟩
    · intro x hx
      unfold Tan
      rw [map_smul,show fderiv ℝ R.f x _ = _ from tV x hx]
    · intro x
      rw [ContinuousMap.smul_apply,smul_eq_mul,hV,divergence_smul R t dV]

private lemma disjoint_div : Disjoint (negCone A.X) (divSpace R : Set C(A.X,ℝ)) := by
  apply Set.disjoint_left.mpr
  intro f hf h
  obtain ⟨V,dV,tV,hV⟩ := (divSpace R).neg_mem h
  apply no_strict_div R dV tV
  intro z hz
  change 0 < divergence R V (⟨z,hz⟩ : A.X)
  rw [← hV,ContinuousMap.neg_apply]
  exact neg_pos.mpr (hf _)

end Review06.Kahler
end


-- InvariantMean
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} (R : Ret A)

private structure Mean where
  L : C(A.X,ℝ) →L[ℝ] ℝ
  one : L 1 = 1
  van : ∀ f ∈ divSpace R, L f = 0
  pos : ∀ f : C(A.X,ℝ), (∀ x, 0 < f x) → 0 < L f
  nn : ∀ f : C(A.X,ℝ), (∀ x, 0 ≤ f x) → 0 ≤ L f

private lemma has_mean : Nonempty (Mean R) := by
  obtain ⟨L,one,van,pos,nn⟩ := positive_mean _ (disjoint_div R)
  exact ⟨⟨L,one,van,pos,nn⟩⟩

private def restrictX {f : HSpace A.N → ℝ} (h : Continuous f) : C(A.X,ℝ) :=
  ⟨fun x => f x, h.comp continuous_subtype_val⟩

namespace Mean
variable {R} (I : Mean R)

private lemma of_div {V : HSpace A.N → HSpace A.N} (h : ContDiff ℝ ∞ V)
    (t : ∀ x ∈ A.X, Tan R x (V x)) :
    I.L (restrictX (A:=A) (divergence_cont R h)) = 0 :=
  I.van _ ⟨V,h,t,fun _ => rfl⟩

private def nullOpen : Set (HSpace A.N) := {x | ∃ (f : HSpace A.N → ℝ) (h : Continuous f),
    (∀ y ∈ A.X, 0 ≤ f y) ∧ I.L (restrictX (A:=A) h) = 0 ∧ 0 < f x}

private lemma open_null : IsOpen I.nullOpen := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨f,hf,hz,hI,hp⟩
  filter_upwards [hf.continuousAt.eventually (Ioi_mem_nhds hp)] with z hz'
  exact ⟨f,hf,hz,hI,hz'⟩

end Mean
end Review06.Kahler
end


-- NullPropagation
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} (R : Ret A)

private lemma norm_constant {p : HSpace A.N} {f : HSpace A.N → ℝ} {r : ℝ}
    (hp : p ∈ A.X) (hr : 0 < r) (hf : Continuous f) (hn : ∀ z ∈ A.X, 0 ≤ f z) (dv : 0 < f p)
    (iso : ∀ z ∈ A.X, radDist p z ≤ r → radial R p z = 0 → z = p) :
    ∃ M : ℝ, 0 < M ∧ ∀ z ∈ A.X, radDist p z ≤ r →
      divergence R (radial R p) z < M * (f z + 2 * sq (radial R p z)) := by
  let D := fun z => f z + 2 * sq (radial R p z)
  let K := A.X ∩ {z | radDist p z ≤ r}
  have cK : IsCompact K := (compact_X A).inter_right
    (isClosed_le (radDist_smooth p).continuous continuous_const)
  have dp : ∀ z ∈ K, 0 < D z := by
    rintro z ⟨hz,hs⟩
    by_cases hz' : radial R p z = 0
    · have e := iso z hz hs hz'
      exact add_pos_of_pos_of_nonneg (e.symm ▸ dv) (mul_nonneg (by norm_num) (sq_nonneg _))
    · have hsq := (sq_nonneg (radial R p z)).lt_of_ne (fun he => hz' ((sq_zero _).mp he.symm))
      exact add_pos_of_nonneg_of_pos (hn z hz) (mul_pos (by norm_num) hsq)
  have hc : Continuous D := hf.add
    (continuous_const.mul ((sq_smooth _).continuous.comp (radial_smooth R p).continuous))
  have hK : p ∈ K := ⟨hp,by
    change radDist p p ≤ r
    rw [radDist,sub_self,(sq_zero _).mpr rfl]
    exact hr.le⟩
  let f := fun z => divergence R (radial R p) z / D z
  have df : ContinuousOn f K :=
    (divergence_cont R (radial_smooth R p)).continuousOn.div hc.continuousOn
      (fun z hz => (dp z hz).ne')
  obtain ⟨a,ha,hf⟩ := cK.exists_isMaxOn ⟨p,hK⟩ df
  obtain ⟨M,hm⟩ := exists_gt (max (f a) 0)
  refine ⟨M,(max_lt_iff.mp hm).2,?_⟩
  intro z hz hs
  exact (div_lt_iff₀ (dp z ⟨hz,hs⟩)).mp ((hf (show z ∈ K from ⟨hz,hs⟩)).trans_lt
    (max_lt_iff.mp hm).1)

namespace Mean
variable {R} (I : Mean R)

private lemma null_propagate {y} (hy : y ∈ A.X) (hc : y ∈ closure (A.X ∩ I.nullOpen)) :
    y ∈ I.nullOpen := by
  obtain ⟨p,⟨hp,f,hf,hn,hI,dv⟩,r,hy',iso⟩ := radial_center R inter_subset_left hy hc
  have hr : 0 < r := lt_of_le_of_lt (sq_nonneg _) hy'
  obtain ⟨M,hm,hM⟩ := norm_constant R hp hr hf hn dv iso
  let F := fun z => M * f z - divergence R (damp R p M r) z
  have estimate (z) (hz : z ∈ A.X) :
      radCut M r (radDist p z) *
        (M * (f z + 2 * sq (radial R p z)) - divergence R (radial R p) z)
        ≤ F z := by
    unfold F
    have hh := damp_div R p M r hz
    have h1 := mul_le_mul_of_nonneg_right (radCut_le hm.le
      (show 0 ≤ radDist p z from sq_nonneg _) r) (mul_nonneg hm.le (hn z hz))
    linarith
  have dF : Continuous F := (continuous_const.mul hf).sub (divergence_cont R (damp_smooth R p M r))
  refine ⟨F,dF,?_,?_,?_⟩
  · intro z hz
    apply le_trans _ (estimate z hz)
    rcases le_total (radDist p z) r with hs|hs
    · exact mul_nonneg (radCut_nonneg _ _ _) (sub_nonneg.mpr (hM z hz hs).le)
    · rw [radCut_zero hs,zero_mul]
  · change I.L (M • restrictX (A:=A) hf -
        restrictX (A:=A) (divergence_cont R (damp_smooth R p M r))) = 0
    rw [map_sub,map_smul,hI,smul_zero,I.of_div (damp_smooth R p M r)
      (fun _ hz => damp_tan R p M r hz),sub_zero]
  · exact lt_of_lt_of_le (mul_pos (radCut_pos hy' M) (sub_pos.mpr (hM y hy hy'.le)))
      (estimate y hy)

private lemma null_everywhere (hn : (A.X ∩ I.nullOpen).Nonempty) : A.X ⊆ I.nullOpen := by
  let W := (closure (A.X ∩ I.nullOpen))ᶜ
  have cov : A.X ⊆ I.nullOpen ∪ W := by
    intro z hz
    by_cases h : z ∈ closure (A.X ∩ I.nullOpen)
    · exact Or.inl (I.null_propagate hz h)
    · exact Or.inr h
  intro z hz
  by_contra h
  have hw : z ∈ W := Or.resolve_left (cov hz) h
  obtain ⟨a,ha,hg,hc⟩ := A.smooth.2.1.isPreconnected _ _ (I.open_null)
    isClosed_closure.isOpen_compl cov hn ⟨z,hz,hw⟩
  exact hc (subset_closure ⟨ha,hg⟩)

end Mean
end Review06.Kahler
end


-- FaithfulMean
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} {R : Ret A}
namespace Mean
variable (I : Mean R)

private lemma null_empty (x) (hx : x ∈ A.X) : x ∉ I.nullOpen := by
  intro hm
  have he := I.null_everywhere ⟨x,hx,hm⟩
  have h : ∀ y : A.X, ∃ f : C(A.X,ℝ), (∀ z, 0 ≤ f z) ∧ I.L f = 0 ∧ 0 < f y := by
    intro y
    obtain ⟨f,hf,nn,van,pos⟩ := he y.property
    exact ⟨restrictX (A:=A) hf,fun z => nn z z.property,van,pos⟩
  choose f nn van pos using h
  let U := fun p : A.X => {z | 0 < f p z}
  have op : ∀ p, IsOpen (U p) := fun p => isOpen_lt continuous_const (f p).continuous
  have cv : Set.univ ⊆ ⋃ p, U p := fun z _ => mem_iUnion.mpr ⟨z,pos z⟩
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover U op cv
  have hp : 0 < I.L (∑ p ∈ S, f p) := by
    apply I.pos
    intro z
    obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp (hS (Set.mem_univ z))
    rw [ContinuousMap.sum_apply]
    exact Finset.sum_pos' (fun j _ => nn j z) ⟨i,hi,hi'⟩
  rw [map_sum,Finset.sum_eq_zero (fun p _ => van p)] at hp
  exact lt_irrefl _ hp

private lemma strict {f : HSpace A.N → ℝ} (df : Continuous f) (nn : ∀ z ∈ A.X, 0 ≤ f z)
    (eq : I.L (restrictX (A:=A) df) = 0) (z) (hz : z ∈ A.X) : f z = 0 := by
  exact le_antisymm (not_lt.mp fun hp => I.null_empty z hz ⟨f,df,nn,eq,hp⟩) (nn z hz)

end Mean
end Review06.Kahler
end


-- FormMetric
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A}

private def fiberDot (R : Ret A) (a b : Form A q) (x : HSpace A.N) :=
  rawDot (plane R a x) (plane R b x)

private lemma fiber_cont (R : Ret A) {a b : Form A q} (ha : Smooth a) (hb : Smooth b) :
    Continuous (fiberDot R a b) := by
  unfold fiberDot rawDot evaluate2
  apply continuous_finsetSum
  intro w _
  let v := fun _ : HSpace A.N => fun i => unitVector A.N (w i)
  exact (eval_smooth (v:=v) (plane_smooth R ha) (fun _ => contDiff_const)).continuous.inner
    (eval_smooth (v:=v) (plane_smooth R hb) (fun _ => contDiff_const)).continuous

namespace Mean
variable (I : Mean R) {a b c : Form A q}

private def weight (q : ℕ) : ℝ := ((q.factorial : ℝ))⁻¹

private lemma weight_pos (q : ℕ) : 0 < weight q := by
  exact inv_pos.mpr (by exact_mod_cast q.factorial_pos)

private def pairRep (ha : Smooth a) (hb : Smooth b) : ℝ :=
  weight q * I.L (restrictX (A:=A) (fiber_cont R ha hb))

private lemma pairRep_comm (ha : Smooth a) (hb : Smooth b) : I.pairRep ha hb = I.pairRep hb ha := by
  unfold pairRep
  congr 2
  ext x
  exact dot_comm _ _

private lemma pairRep_add (ha : Smooth a) (hb : Smooth b) (hc : Smooth c) :
    I.pairRep (ha.add hb : Smooth (a+b)) hc = I.pairRep ha hc + I.pairRep hb hc := by
  have h : restrictX (A:=A) (fiber_cont R (ha.add hb : Smooth (a+b)) hc) =
      restrictX (A:=A) (fiber_cont R ha hc) + restrictX (A:=A) (fiber_cont R hb hc) := by
    ext x
    change fiberDot R (a+b) c x = fiberDot R a c x + fiberDot R b c x
    simp only [fiberDot,plane,Pi.add_apply,rawDot,evaluate2,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.add_apply,inner_add_left,Finset.sum_add_distrib]
  unfold pairRep
  rw [h,map_add,mul_add]

private lemma pairRep_scale (t : ℝ) (ha : Smooth a) (hb : Smooth b) :
    I.pairRep (contDiff_const.smul ha : Smooth (t • a)) hb = t * I.pairRep ha hb := by
  have h : restrictX (A:=A) (fiber_cont R (contDiff_const.smul ha : Smooth (t • a)) hb) =
      t • restrictX (A:=A) (fiber_cont R ha hb) := by
    ext x
    change fiberDot R (t • a) b x = t * fiberDot R a b x
    simp only [fiberDot,plane,Pi.smul_apply,rawDot,evaluate2,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.smul_apply,real_inner_smul_left,Finset.mul_sum]
  unfold pairRep
  rw [h,map_smul,smul_eq_mul,mul_left_comm]

private lemma pairRep_self (ha : Smooth a) : 0 ≤ I.pairRep ha ha :=
  mul_nonneg (weight_pos _).le (I.nn _ fun _ => dot_nonneg _)

private lemma pairRep_definite (ha : Smooth a) (h : I.pairRep ha ha = 0) : Vanish A a := by
  have z := (mul_eq_zero.mp h).resolve_left (weight_pos q).ne'
  apply plane_zero R
  intro x hx
  exact dot_pos _ (I.strict (fiber_cont R ha ha) (fun _ _ => dot_nonneg _) z x hx)

end Mean
end Review06.Kahler
end


-- PreHilbertForms
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} {R : Ret A}
namespace Mean
variable (I : Mean R)

private def rep (u : Ω A q) : Form A q := (exists_mark u).choose
private lemma rep_ok (u : Ω A q) : Smooth (rep u) := (exists_mark u).choose_spec.choose
private lemma rep_mark (u : Ω A q) : mark A (rep_ok u) = u := (exists_mark u).choose_spec.choose_spec

private def ip (u v : Ω A q) : ℝ := I.pairRep (rep_ok u) (rep_ok v)

private lemma ip_mark {a b : Form A q} (ha : Smooth a) (hb : Smooth b) :
    I.ip (mark A ha) (mark A hb) = I.pairRep ha hb := by
  unfold ip pairRep
  congr 2
  ext x
  change fiberDot R (rep (mark A ha)) (rep (mark A hb)) x = fiberDot R a b x
  unfold fiberDot
  rw [plane_value R x.property ((mark_eq _ _).mp (rep_mark (mark A ha))),
      plane_value R x.property ((mark_eq _ _).mp (rep_mark (mark A hb)))]

private lemma ip_symm (u v : Ω A q) : I.ip u v = I.ip v u := I.pairRep_comm _ _
private lemma ip_nn (u : Ω A q) : 0 ≤ I.ip u u := I.pairRep_self _
private lemma ip_zero (u : Ω A q) (h : I.ip u u = 0) : u = 0 := by
  exact (rep_mark u).symm.trans ((mark_zero _).mpr (I.pairRep_definite _ h))

private lemma ip_add (u v w : Ω A q) : I.ip (u+v) w = I.ip u w + I.ip v w := by
  obtain ⟨a,ha,rfl⟩ := exists_mark u
  obtain ⟨b,hb,rfl⟩ := exists_mark v
  obtain ⟨c,hc,rfl⟩ := exists_mark w
  rw [← mark_add,I.ip_mark,I.ip_mark,I.ip_mark]
  exact I.pairRep_add ha hb hc

private lemma ip_smul (u v : Ω A q) (t : ℝ) : I.ip (t • u) v = t * I.ip u v := by
  obtain ⟨a,ha,rfl⟩ := exists_mark u
  obtain ⟨b,hb,rfl⟩ := exists_mark v
  rw [← mark_scale,I.ip_mark,I.ip_mark]
  exact I.pairRep_scale t ha hb

private abbrev structureL2 (q : ℕ) : InnerProductSpace.Core ℝ (Ω A q) where
  inner := I.ip
  conj_inner_symm := fun u v => I.ip_symm v u
  re_inner_nonneg := I.ip_nn
  add_left := I.ip_add
  smul_left := I.ip_smul
  definite := I.ip_zero

end Mean
end Review06.Kahler
end


-- IntegratedGreen
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} {R : Ret A}
namespace Mean
variable (I : Mean R)

private lemma weight_succ (q : ℕ) : weight (q+1) * ((q+1:ℕ) : ℝ) = weight q := by
  rw [weight,weight,Nat.factorial_succ,Nat.cast_mul,mul_inv_rev,mul_assoc,
    inv_mul_cancel₀ (by positivity),mul_one]

private lemma rep_green {a : Form A q} {b : Form A (q+1)} (ha : Smooth a) (hb : Smooth b) :
    I.pairRep (smooth_der ha) hb = - I.pairRep ha (codiff_smooth R hb) := by
  have hs := flux_smooth (plane_smooth R ha) (plane_smooth R hb)
  have e : ((q+1:ℕ) : ℝ) • restrictX (A:=A) (divergence_cont R hs) =
      ((q+1:ℕ) : ℝ) • restrictX (A:=A) (fiber_cont R ha (codiff_smooth R hb)) +
      restrictX (A:=A) (fiber_cont R (smooth_der ha) hb) := by
    ext x
    exact pointwise_green R ha hb x.property
  have h := congrArg I.L e
  rw [map_smul,I.of_div hs (fun _ hy => flux_tangent R (plane R a) b hy),smul_zero,
    map_add,map_smul,smul_eq_mul] at h
  have d := eq_neg_of_add_eq_zero_right h.symm
  unfold pairRep
  rw [d,mul_neg,← mul_assoc,weight_succ]

private lemma green (u : Ω A q) (v : Ω A (q+1)) :
    I.ip (e u) v = - I.ip u (codiff (lower R) q v) := by
  obtain ⟨a,ha,rfl⟩ := exists_mark u
  obtain ⟨b,hb,rfl⟩ := exists_mark v
  rw [e_mark,codiff_mark,I.ip_mark,I.ip_mark]
  exact I.rep_green ha hb

private lemma green_rev (u : Ω A (q+1)) (v : Ω A q) :
    I.ip (codiff (lower R) q u) v = - I.ip u (e v) := by
  rw [I.ip_symm u (e v),I.green,neg_neg,I.ip_symm]

end Mean
end Review06.Kahler
end


-- HodgeOperator
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} (R : Ret A)

private def fullLap : ∀ q, Ω A q →ₗ[ℝ] Ω A q
  | 0 => (codiff (lower R) 0).comp e
  | q+1 => (codiff (lower R) (q+1)).comp e + lap (lower R) q

private lemma full_d (u : Ω A q) : e (fullLap R q u) = lap (lower R) q (e u) := by
  cases q with
  | zero => rfl
  | succ q =>
    rw [fullLap,LinearMap.add_apply,map_add,lap,LinearMap.comp_apply,LinearMap.comp_apply,
      ee,add_zero]
    rfl

namespace Mean
variable {R} (I : Mean R)

private lemma ip_add_right (u v w : Ω A q) : I.ip u (v+w) = I.ip u v + I.ip u w := by
  rw [I.ip_symm,I.ip_add,I.ip_symm v,I.ip_symm w]

private lemma ip_zero_left (v : Ω A q) : I.ip 0 v = 0 := by
  have h := I.ip_add 0 0 v
  rw [zero_add] at h
  exact (add_left_cancel (show I.ip 0 v + I.ip 0 v = I.ip 0 v + 0 from
    by rw [add_zero];exact h.symm))

private lemma lap_pair (u v : Ω A (q+1)) :
    I.ip (fullLap R (q+1) u) v =
      -I.ip (e u) (e v) + -I.ip (codiff (lower R) q u) (codiff (lower R) q v) := by
  rw [fullLap,LinearMap.add_apply,I.ip_add,lap,LinearMap.comp_apply,LinearMap.comp_apply,
    I.green_rev (e u) v,I.green (codiff (lower R) q u) v]

private lemma lap_symmetric (u v : Ω A q) : I.ip (fullLap R q u) v = I.ip u (fullLap R q v) := by
  rw [I.ip_symm u (fullLap R q v)]
  cases q with
  | zero => rw [fullLap,LinearMap.comp_apply,LinearMap.comp_apply,I.green_rev (e u) v,
      I.green_rev (e v) u,I.ip_symm (e u)]
  | succ q => rw [I.lap_pair,I.lap_pair,I.ip_symm (e v),I.ip_symm (codiff (lower R) q v)]

include I in
private lemma harmonic_closed (u : Ω A q) (h : fullLap R q u = 0) : e u = 0 := by
  have ht := congrArg (fun v => I.ip v u) h
  change I.ip (fullLap R q u) u = I.ip 0 u at ht
  rw [I.ip_zero_left] at ht
  apply I.ip_zero
  cases q with
  | zero =>
    rw [fullLap,LinearMap.comp_apply,I.green_rev] at ht
    exact neg_eq_zero.mp ht
  | succ q =>
    rw [I.lap_pair] at ht
    linarith [I.ip_nn (e u),I.ip_nn (codiff (lower R) q u)]

end Mean
end Review06.Kahler
end


-- GraphLimit
noncomputable section
namespace Review06.Operator
open Set Filter
open scoped RealInnerProductSpace Topology
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def CompactGraph (L : E →ₗ[ℝ] E) : Prop :=
  ∀ s : ℕ → E, (∀ i, ‖s i‖ ≤ 1) → (∀ i, ‖L (s i)‖ ≤ 1) →
    ∃ f : ℕ → ℕ, StrictMono f ∧ CauchySeq (s ∘ f)

private def Regular (L : E →ₗ[ℝ] E) : Prop :=
  ∀ (F : E →L[ℝ] ℝ) (a : E), (∀ v, F (L v) = ⟪a,v⟫) →
    ∃ b, ∀ v, F v = ⟪b,v⟫

variable {L : E →ₗ[ℝ] E}

private lemma closed_solution (hL : L.IsSymmetric) (hR : Regular L) {s : ℕ → E}
    (cs : CauchySeq s) {a : E} (hs : Tendsto (L ∘ s) atTop (𝓝 a)) :
    ∃ b, L b = a ∧ Tendsto s atTop (𝓝 b) := by
  let J := InnerProductSpace.toDualMap ℝ E
  obtain ⟨F,hF⟩ := cauchySeq_tendsto_of_complete (J.isometry.uniformContinuous.comp_cauchySeq cs)
  have weak (v) : F (L v) = ⟪a,v⟫ := by
    apply tendsto_nhds_unique ((ContinuousLinearMap.apply ℝ ℝ (L v)).continuous.tendsto F |>.comp hF)
    change Tendsto (fun i => ⟪s i,L v⟫) atTop (𝓝 ⟪a,v⟫)
    simp_rw [← hL _ v]
    exact hs.inner tendsto_const_nhds
  obtain ⟨b,hb⟩ := hR F a weak
  have eq : F = J b := ContinuousLinearMap.ext hb
  refine ⟨b,?_,?_⟩
  · apply ext_inner_right ℝ
    intro v
    rw [hL b v,← hb,weak]
  · rw [eq] at hF
    exact J.isometry.tendsto_nhds_iff.mpr hF

end Review06.Operator
end


-- UniformGap
noncomputable section
namespace Review06.Operator
open Set Filter
open scoped RealInnerProductSpace Topology
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {L : E →ₗ[ℝ] E}

private lemma ker_complete (hL : L.IsSymmetric) (hR : Regular L) :
    CompleteSpace (LinearMap.ker L) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro s hs
  have e : L ∘ (Subtype.val ∘ s) = fun _ => 0 := funext fun i => (s i).property
  obtain ⟨b,hb,lim⟩ := closed_solution hL hR
    (uniformContinuous_subtype_val.comp_cauchySeq hs)
    (show Tendsto (L ∘ (Subtype.val ∘ s)) atTop (𝓝 0) from e.symm ▸ tendsto_const_nhds)
  exact ⟨⟨b,hb⟩,tendsto_subtype_rng.mpr lim⟩

private lemma unit_gap (hL : L.IsSymmetric) (hR : Regular L) (hC : CompactGraph L) :
    ∃ δ > (0 : ℝ), ∀ s ∈ (LinearMap.ker L)ᗮ, ‖s‖ = 1 → δ ≤ ‖L s‖ := by
  by_contra! h
  choose s mem unit small using fun i : ℕ => h ((i:ℝ)+1)⁻¹ (by positivity)
  have bound (i) : ‖L (s i)‖ ≤ 1 :=
    (small i).le.trans (inv_le_one_of_one_le₀ (by simp))
  obtain ⟨f,hf,cf⟩ := hC s (fun i => (unit i).le) bound
  have zero : Tendsto (L ∘ s) atTop (𝓝 0) :=
    squeeze_zero_norm (fun i => (small i).le) (by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  obtain ⟨b,hb,lim⟩ := closed_solution hL hR cf (zero.comp hf.tendsto_atTop)
  have n : ‖b‖ = 1 := tendsto_nhds_unique lim.norm
    (by simp only [Function.comp_def,unit];exact tendsto_const_nhds)
  have ort (i : ℕ) : ⟪b,s (f i)⟫ = 0 := ((LinearMap.ker L).mem_orthogonal _).mp (mem _) b hb
  have o : ⟪b,b⟫ = 0 := tendsto_nhds_unique (tendsto_const_nhds.inner lim)
    (by simp only [Function.comp_def,ort];exact tendsto_const_nhds)
  rw [inner_self_eq_zero.mp o,norm_zero] at n
  exact zero_ne_one n

end Review06.Operator
end


-- AbstractSolvability
noncomputable section
namespace Review06.Operator
open Set Filter
open scoped RealInnerProductSpace Topology
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {L : E →ₗ[ℝ] E}

private lemma gap (hL : L.IsSymmetric) (hR : Regular L) (hC : CompactGraph L) :
    ∃ M : ℝ, ∀ s ∈ (LinearMap.ker L)ᗮ, ‖s‖ ≤ M * ‖L s‖ := by
  obtain ⟨δ,hδ,hs⟩ := unit_gap hL hR hC
  refine ⟨δ⁻¹,?_⟩
  intro s hv
  by_cases h : s = 0
  · simp [h]
  have p := norm_pos_iff.mpr h
  have n : ‖‖s‖⁻¹ • s‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr p).le,inv_mul_cancel₀ p.ne']
  have he := hs _ (Submodule.smul_mem _ _ hv) n
  rw [map_smul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr p).le] at he
  rw [le_inv_mul_iff₀ hδ,mul_comm]
  exact (le_inv_mul_iff₀ p).mp he

private lemma factor_inner (hL : L.IsSymmetric) (hR : Regular L) (hC : CompactGraph L) {a : E}
    (ha : a ∈ (LinearMap.ker L)ᗮ) :
    ∃ F : E →L[ℝ] ℝ, ∀ v, F (L v) = ⟪a,v⟫ := by
  let _ := ker_complete hL hR
  obtain ⟨M,hM⟩ := gap hL hR hC
  have bound (v : E) : ‖⟪a,v⟫‖ ≤ (‖a‖ * M) * ‖L v‖ := by
    obtain ⟨w,hw,hw'⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K:=LinearMap.ker L) v
    have he : ⟪a,v-w⟫ = ⟪a,v⟫ := by
      rw [inner_sub_right,Submodule.inner_left_of_mem_orthogonal hw ha,sub_zero]
    have est := hM _ hw'
    rw [map_sub,show L w = 0 from hw,sub_zero] at est
    rw [← he,mul_assoc]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left est (norm_nonneg _))
  obtain ⟨g,hg⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  have e (y) : L (g y) = (y : E) := congrArg Subtype.val (LinearMap.congr_fun hg y)
  let B := ((innerSL ℝ a).toLinearMap.comp g).mkContinuous (‖a‖*M) (by
    intro y
    change ‖⟪a,g y⟫‖ ≤ _
    have b := bound (g y)
    rw [e] at b
    exact b)
  obtain ⟨F,hF,-⟩ := exists_extension_norm_eq (LinearMap.range L) B
  refine ⟨F,fun v => ?_⟩
  have hv : g (L.rangeRestrict v) - v ∈ LinearMap.ker L := by
    rw [LinearMap.mem_ker,map_sub,e]
    exact sub_self _
  have zero := Submodule.inner_left_of_mem_orthogonal hv ha
  rw [inner_sub_right] at zero
  exact (hF (L.rangeRestrict v)).trans (sub_eq_zero.mp zero)

private theorem poisson_mod_kernel (hL : L.IsSymmetric) (hR : Regular L) (hC : CompactGraph L) (a : E) :
    ∃ b, L (a - L b) = 0 := by
  let _ := ker_complete hL hR
  obtain ⟨w,hw,hw'⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K:=LinearMap.ker L) a
  obtain ⟨F,hF⟩ := factor_inner hL hR hC hw'
  obtain ⟨b,hb⟩ := hR F (a-w) hF
  have eq : L b = a-w := by
    apply ext_inner_right ℝ
    intro v
    rw [hL b v,← hb,hF]
  refine ⟨b,?_⟩
  rw [eq,sub_sub_cancel]
  exact hw

end Review06.Operator
end


-- SolveTransfer
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms Review06.Operator
private lemma regular_of_linear {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : E →ₗ[ℝ] E)
    (hr : ∀ (F : E →ₗ[ℝ] ℝ), (∃ C : ℝ, ∀ u, ‖F u‖ ≤ C * ‖u‖) →
      ∀ a, (∀ v, F (L v) = inner ℝ a v) → ∃ b, ∀ v, F v = inner ℝ b v) : Regular L := by
  intro F a g
  exact hr F.toLinearMap ⟨‖F‖,F.le_opNorm⟩ a g

variable {A : Variety} {R : Ret A}
namespace Mean
variable (I : Mean R)

private def l2 (u : Ω A q) := Real.sqrt (I.ip u u)


end Mean
end Review06.Kahler
end


-- PowerEquation
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms Review06.Operator
variable {A : Variety} {R : Ret A}
namespace Mean
variable (I : Mean R)

private lemma power_symm (p : ℕ) (u v : Ω A q) :
    I.ip ((fullLap R q ^ p) u) v = I.ip u ((fullLap R q ^ p) v) := by
  induction p generalizing v with
  | zero => rfl
  | succ p ih =>
    conv => lhs; rw [pow_succ',Module.End.mul_apply,I.lap_symmetric,ih]
    rw [pow_succ,Module.End.mul_apply]

include I in
private lemma power_null (p : ℕ) (u : Ω A q) (h : (fullLap R q ^ (p+1)) u = 0) :
    fullLap R q u = 0 := by
  induction p with
  | zero => simpa using h
  | succ p ih =>
    apply ih
    apply I.ip_zero
    have he : (fullLap R q ^ (p+1)) u = fullLap R q ((fullLap R q ^ p) u) := by
      rw [pow_succ',Module.End.mul_apply]
    conv => rhs; rw [← I.ip_zero_left ((fullLap R q ^ p) u),← h,pow_succ' _ (p+1),
      Module.End.mul_apply,I.lap_symmetric,← he]

private def PowerCompact (q p : ℕ) : Prop :=
  ∀ s : ℕ → Ω A q, (∀ i, I.l2 (s i) ≤ 1) → (∀ i, I.l2 ((fullLap R q ^ p) (s i)) ≤ 1) →
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ ε > (0 : ℝ), ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      I.l2 (s (f i) - s (f j)) < ε

private def PowerRegular (q p : ℕ) : Prop :=
  ∀ (F : Ω A q →ₗ[ℝ] ℝ), (∃ C : ℝ, ∀ u, ‖F u‖ ≤ C * I.l2 u) →
    ∀ a, (∀ v, F ((fullLap R q ^ p) v) = I.ip a v) → ∃ b, ∀ v, F v = I.ip b v

private lemma solve_power {p : ℕ} (hc : I.PowerCompact q (p+1)) (hr : I.PowerRegular q (p+1))
    (u : Ω A q) : ∃ b, lap (lower R) q (e b) = e u := by
  let h := I.structureL2 q
  let _ : NormedAddCommGroup (Ω A q) := h.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (Ω A q) := InnerProductSpace.ofCore h.toCore
  let T := fullLap R q ^ (p+1)
  have sym : T.IsSymmetric := I.power_symm _
  have comp : CompactGraph T := by
    intro s hs hd
    obtain ⟨f,hf,h⟩ := hc s hs hd
    refine ⟨f,hf,Metric.cauchySeq_iff.mpr ?_⟩
    intro ε hε
    obtain ⟨N,hn⟩ := h ε hε
    refine ⟨N,fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    exact hn i hi j hj
  have reg : Regular T := regular_of_linear _ hr
  obtain ⟨b,hb⟩ := poisson_mod_kernel sym reg comp u
  have hh := I.harmonic_closed _ (I.power_null p _ hb)
  unfold T at hh
  rw [pow_succ',Module.End.mul_apply,map_sub,full_d] at hh
  exact ⟨(fullLap R q ^ p) b,(sub_eq_zero.mp hh).symm⟩

end Mean
end Review06.Kahler
end


-- WaveDifferential
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open ContinuousAlternatingMap
variable {A : Variety} {ν : HSpace n} {t : ℝ}

private def product (g : HSpace n → ℂ) (a : AmbientForm (HSpace n) q) :=
  fun x => g x • a x

private lemma product_smooth {g : HSpace n → ℂ} (hg : ContDiff ℝ ∞ g)
    {a : AmbientForm (HSpace n) q} (ha : Smooth a) : Smooth (product g a) := hg.smul ha

private structure Wave (ν : HSpace n) (t : ℝ) (g : HSpace n → ℂ) : Prop where
  sm : ContDiff ℝ ∞ g
  norm : ∀ x, ‖g x‖ = 1
  derivative : ∀ x u, fderiv ℝ g x u = metric ν u • (g x * (t • Complex.I))

private def raiseI (ν : HSpace n) (a : AmbientForm (HSpace n) q) : AmbientForm (HSpace n) (q+1) :=
  fun x => Complex.I • alternatizeUncurryFin ((metricL ν).smulRight (a x))

private lemma raise_val (a : AmbientForm (HSpace n) q) (x : HSpace n)
    (v : Fin (q+1) → HSpace n) :
    raiseI ν a x v = Complex.I •
      ∑ i, (-1)^i.val • (metric ν (v i) • a x (i.removeNth v)) := by
  simp only [raiseI,ContinuousAlternatingMap.smul_apply,alternatizeUncurryFin_apply,
    ContinuousLinearMap.smulRight_apply,metricL_val]

private lemma raise_smooth (ν : HSpace n) {a : AmbientForm (HSpace n) q} (ha : Smooth a) :
    Smooth (raiseI ν a) := by
  apply from_evaluations
  intro v
  simp only [raise_val]
  apply ContDiff.smul (contDiff_const (c:=Complex.I))
  apply ContDiff.sum
  intro i _
  have d := eval_smooth (v:=fun _ : HSpace n => i.removeNth v) ha (fun _ => contDiff_const)
  exact (d.const_smul (metric ν (v i))).const_smul ((-1:ℤ)^i.val)

private lemma wave_d {g : HSpace n → ℂ} (hg : Wave ν t g) {a : AmbientForm (HSpace n) q}
    (ha : Smooth a) : extDeriv (product g a) = product g (extDeriv a + t • raiseI ν a) := by
  funext x
  have eq : (fderiv ℝ g x).smulRight (a x) =
      g x • (t • (Complex.I • (metricL ν).smulRight (a x))) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.smulRight_apply,hg.derivative]
    simp only [_root_.smul_apply,ContinuousLinearMap.smulRight_apply,metricL_val,
      smul_assoc,mul_smul]
    rw [smul_comm (metric ν v),smul_comm (metric ν v),smul_comm (metric ν v)]
  unfold extDeriv product
  rw [fderiv_fun_smul (hg.sm.differentiable (by simp) _) (ha.differentiable (by simp) _),eq,
    alternatizeUncurryFin_add]
  simp only [alternatizeUncurryFin_smul,Pi.add_apply,Pi.smul_apply,raiseI,smul_add]

end Review06.Kahler
end


-- WaveContraction
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open ContinuousAlternatingMap
variable {A : Variety} (R : Ret A) (ν : HSpace A.N)

private def lowerI (a : Form A (q+1)) : Form A q :=
  fun x => Complex.I • (a x).curryLeft (P R x ν)

private lemma lowerI_smooth {a : Form A (q+1)} (ha : Smooth a) : Smooth (lowerI R ν a) :=
  (insert_smooth ((P_smooth R).clm_apply (contDiff_const (c:=ν))) ha).const_smul Complex.I

private lemma lowerI_val (a : Form A (q+1)) (x : HSpace A.N) (w : Fin q → HSpace A.N) :
    lowerI R ν a x w = Complex.I • a x (Fin.cons (P R x ν) w) := rfl

private def speed (x : HSpace A.N) := metric ν (P R x ν)

private lemma speed_smooth : ContDiff ℝ ∞ (speed R ν) :=
  (metricL ν).contDiff.comp ((P_smooth R).clm_apply contDiff_const)

private lemma speed_val {x} (hx : x ∈ A.X) : speed R ν x = sq (P R x ν) := by
  rw [speed,P_selfadjoint R hx,sq,P_pair R (P_tan R hx _)]

private lemma i_sq_smul (z : ℂ) : Complex.I • (Complex.I • z) = -z := by
  rw [smul_smul,Complex.I_mul_I,neg_one_smul]

private lemma lower_raise_zero (a : Form A 0) :
    lowerI R ν (raiseI ν a) = -(speed R ν • a) := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro w
  rw [lowerI_val,raise_val,i_sq_smul]
  simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.val_zero,pow_zero,one_smul,
    Fin.removeNth_zero,Fin.tail_cons,Finset.univ_eq_empty,Finset.sum_empty,add_zero,
    Pi.neg_apply,Pi.smul_apply',ContinuousAlternatingMap.neg_apply,ContinuousAlternatingMap.smul_apply,speed]

private lemma lower_raise_succ (a : Form A (q+1)) :
    lowerI R ν (raiseI ν a) + raiseI ν (lowerI R ν a) = -(speed R ν • a) := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro w
  rw [Pi.add_apply,ContinuousAlternatingMap.add_apply,lowerI_val,raise_val,i_sq_smul,
    raise_val]
  simp only [Fin.sum_univ_succ (n:=q+1),Fin.cons_zero,Fin.val_zero,pow_zero,one_smul,
    Fin.removeNth_zero,Fin.tail_cons,Fin.cons_succ,remove_cons,Fin.val_succ,pow_succ,mul_neg,mul_one,
    neg_smul,Finset.sum_neg_distrib,Pi.neg_apply,Pi.smul_apply',ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.smul_apply,speed,lowerI_val]
  rw [Finset.smul_sum]
  have h (i : Fin (q+1)) :
      Complex.I • ((-1)^i.val • (metric ν (w i) •
        Complex.I • a x (Fin.cons (P R x ν) (i.removeNth w)))) =
      -((-1)^i.val • (metric ν (w i) • a x (Fin.cons (P R x ν) (i.removeNth w)))) := by
    rw [smul_comm Complex.I,smul_comm Complex.I,i_sq_smul,smul_neg,smul_neg]
  simp only [h,Finset.sum_neg_distrib]
  abel

end Review06.Kahler
end


-- WaveTrace
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} (R : Ret A) {ν : HSpace A.N} {t : ℝ} {g : HSpace A.N → ℂ}

private lemma lead_sum (a : Form A (q+1)) {x} (hx : x ∈ A.X) (w : Fin q → HSpace A.N) :
    ∑ i, metric ν (field R i x) • a x (Fin.cons (unitVector A.N i) w) =
      a x (Fin.cons (P R x ν) w) := by
  have e := congrArg (lead (a x) w) (unit_sum (P R x ν))
  simp only [map_sum,map_smul,lead_val] at e
  rw [← e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [metric_comm (unitVector A.N i),← P_selfadjoint R hx,field_value]

private lemma wave_trace (hg : Wave ν t g) {a : Form A (q+1)} (ha : Smooth a)
    {x} (hx : x ∈ A.X) (w : Fin q → HSpace A.N) :
    coordTrace R (product g a) x w =
      product g (coordTrace R a + t • lowerI R ν a) x w := by
  have term (i : Index A.N) :
      (fderiv ℝ g x (field R i x) • a x) (Fin.cons (unitVector A.N i) w) =
      g x • (t • (Complex.I • (metric ν (field R i x) • a x (Fin.cons (unitVector A.N i) w)))) := by
    rw [ContinuousAlternatingMap.smul_apply,hg.derivative,smul_assoc,mul_smul,smul_assoc,
      smul_comm (metric ν (field R i x)),smul_comm (metric ν (field R i x)),
      smul_comm (metric ν (field R i x))]
  have cl (b : AtForm A.N (q+1)) (v : HSpace A.N) : b.curryLeft v w = b (Fin.cons v w) := rfl
  unfold coordTrace product
  rw [fderiv_fun_smul (hg.sm.differentiable (by simp) _) (ha.differentiable (by simp) _)]
  simp only [Pi.add_apply,Pi.smul_apply,ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,
    cl,add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply,lowerI_val,smul_add,Finset.sum_add_distrib]
  rw [← lead_sum R a hx w,Finset.smul_sum,Finset.smul_sum,Finset.smul_sum,Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => term i

end Review06.Kahler
end


-- WaveCodifferential
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} (R : Ret A) {ν : HSpace A.N} {t : ℝ} {g : HSpace A.N → ℂ}

private lemma lower_agree {a b : Form A (q+1)} (he : Agree A a b) :
    Agree A (lowerI R ν a) (lowerI R ν b) := by
  intro U f hf x hx v
  exact congrArg (Complex.I • ·)
    (insert_congr R (f:=fun y => P R y ν) (fun _ hy => P_tan R hy ν) he U f hf x hx v)

private lemma wave_co (hg : Wave ν t g) {a : Form A (q+1)} (ha : Smooth a) :
    Agree A (rawCo R q (product g a))
      (product g (rawCo R q a + t • lowerI R ν a)) := by
  intro U f hf x hx v
  refine ((codiff_agree R (product_smooth hg.sm ha) U f hf x hx v).symm).trans ?_
  have et := wave_trace R hg (plane_smooth R ha) (hf.2.2 x hx).2
    (fun i => fderiv ℝ (fun y => projPt (f y)) x (v i))
  refine et.trans ?_
  exact congrArg (g (projPt (f x)) • ·) (congrArg₂ (· + ·)
    (codiff_agree R ha U f hf x hx v) (congrArg (t • ·)
      (lower_agree R (ν:=ν) (plane_agree R a) U f hf x hx v)))

end Review06.Kahler
end


-- WaveOperations
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} (R : Ret A)

private def prodOp (A : Variety) (g : HSpace A.N → ℂ) (dg : ContDiff ℝ ∞ g) (q : ℕ) : Operation A q q where
  op := product g
  smooth := product_smooth dg
  add := by
    intro a b _ _
    funext x
    exact smul_add (g x) (a x) (b x)
  smul := by
    intro c a _
    funext x
    exact smul_comm (g x) c (a x)
  congr := by
    intro a b _ _ h U f hf x hx v
    exact congrArg (g (projPt (f x)) • ·) (h U f hf x hx v)

private def upOp (A : Variety) (ν : HSpace A.N) (q : ℕ) : Operation A q (q+1) where
  op := raiseI ν
  smooth := raise_smooth ν
  add := by
    intro a b _ _
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [Pi.add_apply,ContinuousAlternatingMap.add_apply,raise_val,smul_add,
      Finset.sum_add_distrib]
  smul := by
    intro c a _
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [Pi.smul_apply,ContinuousAlternatingMap.smul_apply,raise_val]
    rw [smul_comm c Complex.I]
    apply congrArg (Complex.I • ·)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm c ((-1:ℤ)^i.val),smul_comm c (metric ν (v i))]
  congr := by
    intro a b _ _ h U f hf x hx w
    unfold EvalAt
    rw [raise_val,raise_val]
    apply congrArg (Complex.I • ·)
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (((-1:ℤ)^i.val) • ·) (congrArg (metric ν _ • ·)
      (h U f hf x hx (i.removeNth w)))

private def downOp (ν : HSpace A.N) (q : ℕ) : Operation A (q+1) q where
  op := lowerI R ν
  smooth := lowerI_smooth R ν
  add := by
    intro a b _ _
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [Pi.add_apply,ContinuousAlternatingMap.add_apply,lowerI_val,smul_add]
  smul := by
    intro c a _
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [Pi.smul_apply,ContinuousAlternatingMap.smul_apply,lowerI_val]
    rw [smul_comm]
  congr := fun _ _ h => lower_agree R h

end Review06.Kahler
end


-- WaveMarked
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} (R : Ret A)
variable {ν : HSpace A.N} {t : ℝ} {g : HSpace A.N → ℂ}

private def mulForm (A : Variety) {g : HSpace A.N → ℂ} (dg : ContDiff ℝ ∞ g) {q : ℕ} :
    Ω A q →ₗ[ℝ] Ω A q := descend (prodOp A g dg q)
private def upForm (A : Variety) (ν : HSpace A.N) {q : ℕ} : Ω A q →ₗ[ℝ] Ω A (q+1) :=
  descend (upOp A ν q)
private def downForm (ν : HSpace A.N) {q : ℕ} : Ω A (q+1) →ₗ[ℝ] Ω A q := descend (downOp R ν q)

private lemma mul_mark (dg : ContDiff ℝ ∞ g) {a : Form A q} (ha : Smooth a) :
    mulForm A dg (mark A ha) = mark A (product_smooth dg ha) :=
  actOn_mark (prodOp A g dg q) ha

private lemma up_mark (ν : HSpace A.N) {a : Form A q} (ha : Smooth a) :
    upForm A ν (mark A ha) = mark A (raise_smooth ν ha) := actOn_mark (upOp A ν q) ha

private lemma down_mark (ν : HSpace A.N) {a : Form A (q+1)} (ha : Smooth a) :
    downForm R ν (mark A ha) = mark A (lowerI_smooth R ν ha) := actOn_mark (downOp R ν q) ha

private lemma wave_e (hg : Wave ν t g) (u : Ω A q) :
    e (mulForm A hg.sm u) = mulForm A hg.sm (e u + t • upForm A ν u) := by
  obtain ⟨a,ha,rfl⟩ := exists_mark u
  rw [mul_mark,e_mark,e_mark,up_mark,← mark_scale,← mark_add,mul_mark,mark_eq,wave_d hg ha]
  intro _ _ _ _ _ _
  rfl

private lemma wave_coder (hg : Wave ν t g) (u : Ω A (q+1)) :
    codiff (lower R) q (mulForm A hg.sm u) =
      mulForm A hg.sm (codiff (lower R) q u + t • downForm R ν u) := by
  obtain ⟨a,ha,rfl⟩ := exists_mark u
  rw [mul_mark,codiff_mark,codiff_mark,down_mark,← mark_scale,← mark_add,mul_mark,mark_eq]
  exact wave_co R hg ha

private def mainSymbol (ν : HSpace A.N) : ∀ q, Ω A q →ₗ[ℝ] Ω A q
  | 0 => (downForm R ν).comp (upForm A ν)
  | _q+1 => (downForm R ν).comp (upForm A ν) + (upForm A ν).comp (downForm R ν)

private lemma main_mark (ν : HSpace A.N) {a : Form A q} (ha : Smooth a) :
    mainSymbol R ν q (mark A ha) =
      mark A (a:=-(speed R ν • a)) (((speed_smooth R ν).smul ha).neg) := by
  cases q with
  | zero =>
    rw [mainSymbol,LinearMap.comp_apply,up_mark,down_mark,mark_eq,lower_raise_zero]
    intro _ _ _ _ _ _
    rfl
  | succ q =>
    rw [mainSymbol,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,up_mark,
      down_mark,down_mark,up_mark,← mark_add,mark_eq,lower_raise_succ]
    intro _ _ _ _ _ _
    rfl

end Review06.Kahler
end


-- WaveLaplacian
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} (R : Ret A)
variable {ν : HSpace A.N} {t : ℝ} {g : HSpace A.N → ℂ}

private def firstD (ν : HSpace A.N) : ∀ q, Ω A q →ₗ[ℝ] Ω A q
  | 0 => (codiff (lower R) 0).comp (upForm A ν) + (downForm R ν).comp e
  | q+1 =>
      ((codiff (lower R) (q+1)).comp (upForm A ν) + (downForm R ν).comp e) +
      (e.comp (downForm R ν) + (upForm A ν).comp (codiff (lower R) q))

private lemma wave_lap (hg : Wave ν t g) (u : Ω A q) :
    fullLap R q (mulForm A hg.sm u) =
      mulForm A hg.sm (fullLap R q u + t • firstD R ν q u + t^2 • mainSymbol R ν q u) := by
  cases q with
  | zero =>
    rw [fullLap,LinearMap.comp_apply,wave_e hg,wave_coder R hg]
    apply congrArg (mulForm A hg.sm)
    simp only [firstD,mainSymbol,LinearMap.comp_apply,LinearMap.add_apply,map_add,map_smul,smul_add,
      pow_two,← smul_smul]
    abel
  | succ q =>
    rw [fullLap,LinearMap.add_apply,lap,LinearMap.comp_apply,LinearMap.comp_apply,wave_e hg,
      wave_coder R hg,wave_coder R hg,wave_e hg,← map_add]
    apply congrArg (mulForm A hg.sm)
    simp only [firstD,mainSymbol,LinearMap.comp_apply,LinearMap.add_apply,map_add,map_smul,smul_add,
      pow_two,← smul_smul]
    abel

private def deformed (ν : HSpace A.N) (s : ℝ) (q : ℕ) : Ω A q →ₗ[ℝ] Ω A q :=
  mainSymbol R ν q + s • (firstD R ν q + s • fullLap R q)

private lemma deformed_wave (hg : Wave ν t g) (ht : t ≠ 0) (u : Ω A q) :
    mulForm A hg.sm (deformed R ν t⁻¹ q u) = (t⁻¹ ^ 2) • fullLap R q (mulForm A hg.sm u) := by
  rw [wave_lap R hg,← map_smul]
  apply congrArg (mulForm A hg.sm)
  rw [deformed,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.smul_apply,
    smul_add,smul_add,smul_add,smul_smul,smul_smul,smul_smul,← pow_two,← mul_pow,
    inv_mul_cancel₀ ht,one_pow,one_smul]
  rw [show t⁻¹ ^ 2 * t = t⁻¹ by rw [pow_two,mul_assoc,inv_mul_cancel₀ ht,mul_one]]
  abel

end Review06.Kahler
end


-- WavePower
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} (R : Ret A)
variable {ν : HSpace A.N} {t : ℝ} {g : HSpace A.N → ℂ}

private lemma deformed_power (hg : Wave ν t g) (ht : t ≠ 0) (u : Ω A q) (p : ℕ) :
    mulForm A hg.sm ((deformed R ν t⁻¹ q ^ p) u) =
      ((t⁻¹ ^ 2) ^ p) • (fullLap R q ^ p) (mulForm A hg.sm u) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ',Module.End.mul_apply,deformed_wave R hg ht,ih,map_smul,
      pow_succ' _ p,pow_succ' _ p,Module.End.mul_apply,smul_smul]

private def remWave (ν : HSpace A.N) (s : ℝ) (q : ℕ) : ℕ → Ω A q →ₗ[ℝ] Ω A q
  | 0 => 0
  | p+1 => (deformed R ν s q).comp (remWave ν s q p) +
    (firstD R ν q + s • fullLap R q).comp (mainSymbol R ν q ^ p)

private lemma power_leading (ν : HSpace A.N) (s : ℝ) (u : Ω A q) (p : ℕ) :
    (deformed R ν s q ^ p) u =
      (mainSymbol R ν q ^ p) u + s • remWave R ν s q p u := by
  induction p with
  | zero => simp [remWave]
  | succ p ih =>
    rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih,map_add,map_smul,
      remWave,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,smul_add]
    conv => lhs; arg 1; rw [deformed,LinearMap.add_apply,LinearMap.smul_apply]
    abel

private lemma main_power (ν : HSpace A.N) (p : ℕ) {a : Form A q} (ha : Smooth a) :
    (mainSymbol R ν q ^ p) (mark A ha) =
      mark A (a:=(fun x => (-speed R ν x)^p) • a)
        (((speed_smooth R ν).neg.pow p).smul ha) := by
  induction p generalizing a with
  | zero =>
    rw [pow_zero,Module.End.one_apply,mark_eq]
    intro U f hf x hx w
    simp [EvalAt]
  | succ p ih =>
    rw [pow_succ',Module.End.mul_apply,ih,main_mark,mark_eq]
    intro U f hf x hx w
    unfold EvalAt
    simp only [Pi.neg_apply,Pi.smul_apply',pow_succ',mul_smul,ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.neg_apply,neg_smul]

end Review06.Kahler
end


-- SmoothParameters
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety}

private abbrev Param (n : ℕ) := HSpace n × ℝ
private abbrev Joint (n : ℕ) := Param n × HSpace n

private def JointSmooth (a : Param n → AmbientForm (HSpace n) q) :=
  ContDiff ℝ ∞ (fun z : Joint n => a z.1 z.2)

private lemma JointSmooth.slice {a : Param n → AmbientForm (HSpace n) q} (h : JointSmooth a)
    (p : Param n) : Smooth (a p) := by
  exact (show ContDiff ℝ ∞ (fun z : Joint n => a z.1 z.2) from h).comp
    ((contDiff_const (c:=p)).prodMk contDiff_id)

private def Family (A : Variety) (K : Set (HSpace A.N)) (u : Param A.N → Ω A q) : Prop :=
  ∃ (a : Param A.N → Form A q) (h : JointSmooth a),
    (∀ p, ∀ x ∉ K, a p x = 0) ∧ ∀ p, mark A (h.slice p) = u p

private lemma fixed_family {a : Form A q} (ha : Smooth a) {K : Set (HSpace A.N)}
    (hs : ∀ x ∉ K, a x = 0) : Family A K (fun _ => mark A ha) :=
  ⟨fun _ => a,ha.comp contDiff_snd,fun _ => hs,fun _ => rfl⟩

namespace Family
variable {K : Set (HSpace A.N)} {u v : Param A.N → Ω A q}

private lemma add (hu : Family A K u) (hv : Family A K v) :
    Family A K (fun p => u p + v p) := by
  obtain ⟨a,ha,sa,ea⟩ := hu
  obtain ⟨b,hb,sb,eb⟩ := hv
  unfold JointSmooth at ha hb
  refine ⟨fun p => a p + b p,ha.add hb,?_,?_⟩
  · intro p x hx
    dsimp only
    rw [Pi.add_apply,sa p x hx,sb p x hx,add_zero]
  · intro p
    dsimp only
    rw [← ea p,← eb p]
    rfl

private lemma smul (hu : Family A K u) {f : Param A.N → ℝ} (df : ContDiff ℝ ∞ f) :
    Family A K (fun p => f p • u p) := by
  obtain ⟨a,ha,sa,ea⟩ := hu
  unfold JointSmooth at ha
  refine ⟨fun p => f p • a p,(df.comp contDiff_fst).smul ha,?_,?_⟩
  · intro p x hx
    dsimp only
    rw [Pi.smul_apply,sa p x hx]
    apply ContinuousAlternatingMap.ext
    intro w
    change f p • (0:ℂ) = 0
    rw [smul_zero]
  · intro p
    dsimp only
    rw [← ea p]
    rfl

private lemma zero (A : Variety) (K : Set (HSpace A.N)) (q : ℕ) :
    Family A K (fun _ => (0 : Ω A q)) :=
  ⟨fun _ => 0,contDiff_const,fun _ _ _ => rfl,fun _ => rfl⟩

end Family
end Review06.Kahler
end


-- JointCalculus
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} (R : Ret A)
variable {a : Param A.N → Form A q}

private lemma jointDerivative {b : Param n → AmbientForm (HSpace n) q} (h : JointSmooth b) :
    ContDiff ℝ ∞ (fun z : Joint n => fderiv ℝ (b z.1) z.2) := by
  apply ContDiff.fderiv (m:=∞) (f:=fun z : Joint n => b z.1) _ contDiff_snd (by simp)
  unfold JointSmooth at h
  exact h.comp ((contDiff_fst.fst).prodMk contDiff_snd)

private lemma jointPlane (h : JointSmooth a) : JointSmooth (fun p => plane R (a p)) := by
  unfold JointSmooth at *
  apply from_evaluations
  intro v
  exact eval_smooth (v:=fun z : Joint A.N => fun i => P R z.2 (v i)) h
    (fun i => ((P_smooth R).comp contDiff_snd).clm_apply contDiff_const)

private lemma jointD {b : Param n → AmbientForm (HSpace n) q} (h : JointSmooth b) :
    JointSmooth (fun p => extDeriv (b p)) := by
  unfold JointSmooth
  have h1 := jointDerivative h
  have d := (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (HSpace n) ℂ (n:=q )).contDiff.comp h1
  exact d

private lemma jointTrace {b : Param A.N → Form A (q+1)} (h : JointSmooth b) :
    JointSmooth (fun p => coordTrace R (b p)) := by
  unfold JointSmooth coordTrace
  apply ContDiff.sum
  intro i _
  let l := (ContinuousAlternatingMap.curryLeftLI
    (𝕜:=ℝ) (E:=HSpace A.N) (F:=ℂ) (n:=q)).toContinuousLinearMap
  exact (l.contDiff.comp ((jointDerivative h).clm_apply
    ((field_smooth R i).comp contDiff_snd))).clm_apply contDiff_const

private lemma dzero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set (HSpace n)}
    (hk : IsClosed K) {f : HSpace n → E} (hf : ∀ x ∉ K, f x = 0) {x} (hx : x ∉ K) :
    fderiv ℝ f x = 0 := by
  have e : f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hk.isOpen_compl.mem_nhds hx] with y hy
    exact hf y hy
  rw [e.fderiv_eq,fderiv_fun_const]
  rfl

namespace Family
variable {K : Set (HSpace A.N)}

private lemma exterior {u : Param A.N → Ω A q} (h : Family A K u) (hk : IsClosed K) :
    Family A K (fun p => e (u p)) := by
  obtain ⟨b,hb,sb,eb⟩ := h
  refine ⟨fun p => extDeriv (b p),jointD hb,?_,?_⟩
  · intro p x hx
    change extDeriv (b p) x = 0
    rw [extDeriv,dzero hk (sb p) hx]
    exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (HSpace A.N) ℂ (n:=q))
  · intro p
    dsimp only
    rw [← eb p,e_mark]

private lemma adjoint {u : Param A.N → Ω A (q+1)} (h : Family A K u) (hk : IsClosed K) :
    Family A K (fun p => codiff (lower R) q (u p)) := by
  obtain ⟨b,hb,sb,eb⟩ := h
  refine ⟨fun p => coordTrace R (plane R (b p)),jointTrace R (jointPlane R hb),?_,?_⟩
  · intro p x hx
    have hs (y) (hy : y ∉ K) : plane R (b p) y = 0 := by
      apply ContinuousAlternatingMap.ext
      intro w
      simp [plane,sb p y hy]
    dsimp only [coordTrace]
    rw [dzero hk hs hx]
    apply Finset.sum_eq_zero
    intro i _
    apply ContinuousAlternatingMap.ext
    intro w
    rfl
  · intro p
    dsimp only
    rw [← eb p,codiff_mark,mark_eq]
    exact codiff_agree R (hb.slice p)

end Family
end Review06.Kahler
end


-- JointSymbol
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} (R : Ret A)

private lemma jointSpeed : ContDiff ℝ ∞ (fun z : Joint A.N => speed R z.1.1 z.2) := by
  have h : ContDiff ℝ ∞ (fun z : Joint A.N => P R z.2 z.1.1) :=
    ((P_smooth R).comp contDiff_snd).clm_apply contDiff_fst.fst
  exact (((flat A.N).symm.contDiff.comp contDiff_fst.fst).inner ℝ
    ((flat A.N).symm.contDiff.comp h))

private lemma jointDown {b : Param A.N → Form A (q+1)} (h : JointSmooth b) :
    JointSmooth (fun p => lowerI R p.1 (b p)) := by
  let l := (ContinuousAlternatingMap.curryLeftLI
    (𝕜:=ℝ) (E:=HSpace A.N) (F:=ℂ) (n:=q)).toContinuousLinearMap
  unfold JointSmooth at *
  have v : ContDiff ℝ ∞ (fun z : Joint A.N => P R z.2 z.1.1) :=
    ((P_smooth R).comp contDiff_snd).clm_apply contDiff_fst.fst
  have h1 := (l.contDiff.comp h).clm_apply v
  exact h1.const_smul Complex.I

private lemma jointUp {a : Param n → AmbientForm (HSpace n) q} (h : JointSmooth a) :
    JointSmooth (fun p => raiseI p.1 (a p)) := by
  unfold JointSmooth at *
  apply from_evaluations
  intro v
  simp only [raise_val]
  apply ContDiff.smul (contDiff_const (c:=Complex.I))
  apply ContDiff.sum
  intro i _
  have d := eval_smooth (v:=fun _ : Joint n => i.removeNth v) h (fun _ => contDiff_const)
  have m : ContDiff ℝ ∞ (fun z : Joint n => metric z.1.1 (v i)) :=
    ((flat n).symm.contDiff.comp contDiff_fst.fst).inner ℝ contDiff_const
  exact (m.smul d).const_smul ((-1:ℤ)^i.val)

namespace Family
variable {K : Set (HSpace A.N)}

private lemma up {u : Param A.N → Ω A q} (h : Family A K u) :
    Family A K (fun p => upForm A p.1 (u p)) := by
  obtain ⟨b,hb,sb,eb⟩ := h
  refine ⟨fun p => raiseI p.1 (b p),jointUp hb,?_,?_⟩
  · intro p x hx
    apply ContinuousAlternatingMap.ext
    intro w
    dsimp only
    rw [raise_val]
    simp [sb p x hx]
  · intro p
    dsimp only
    rw [← eb p,up_mark]

private lemma down {u : Param A.N → Ω A (q+1)} (h : Family A K u) :
    Family A K (fun p => downForm R p.1 (u p)) := by
  obtain ⟨b,hb,sb,eb⟩ := h
  refine ⟨fun p => lowerI R p.1 (b p),jointDown R hb,?_,?_⟩
  · intro p x hx
    apply ContinuousAlternatingMap.ext
    intro w
    dsimp only
    rw [lowerI_val]
    simp [sb p x hx]
  · intro p
    dsimp only
    rw [← eb p,down_mark]

end Family
end Review06.Kahler
end


-- SafeInverse
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} (R : Ret A)

private def safeInv (t : ℝ) := -t * (t^2 + Real.smoothTransition (1/2-t))⁻¹

private lemma safeInv_smooth : ContDiff ℝ ∞ safeInv := by
  have s : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  apply contDiff_id.neg.mul
  apply ContDiff.inv
  · exact (contDiff_id.pow 2).add (s.comp (contDiff_const.sub contDiff_id))
  · intro t
    by_cases h : t = 0
    · subst t
      have hp := Real.smoothTransition.pos_of_pos (show (0:ℝ) < 1/2-0 by norm_num)
      exact (add_pos_of_nonneg_of_pos (_root_.sq_nonneg _) hp).ne'
    · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (Real.smoothTransition.nonneg _)).ne'

private lemma safeInv_mul {s : ℝ} (h : 1/2 ≤ s) : -s * safeInv s = 1 := by
  rw [safeInv,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h),add_zero,
    ← mul_assoc,neg_mul_neg,← pow_two,mul_inv_cancel₀]
  exact pow_ne_zero _ (by linarith)

private def ConeOn (K D : Set (HSpace A.N)) : Prop :=
  ∀ ν ∈ D, ∀ x ∈ A.X, x ∈ K → 1/2 ≤ speed R ν x

end Review06.Kahler
end


-- JointOperators
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} (R : Ret A)
namespace Family
variable {K : Set (HSpace A.N)} {u : Param A.N → Ω A q}

private lemma second (h : Family A K u) (hk : IsClosed K) :
    Family A K (fun p => fullLap R q (u p)) := by
  cases q with
  | zero => exact (h.exterior hk).adjoint R hk
  | succ q => exact ((h.exterior hk).adjoint R hk).add ((h.adjoint R hk).exterior hk)

private lemma first (h : Family A K u) (hk : IsClosed K) :
    Family A K (fun p => firstD R p.1 q (u p)) := by
  cases q with
  | zero => exact (h.up.adjoint R hk).add ((h.exterior hk).down R)
  | succ q =>
    exact ((h.up.adjoint R hk).add ((h.exterior hk).down R)).add
      (((h.down R).exterior hk).add (h.adjoint R hk).up)

private lemma main (h : Family A K u) : Family A K (fun p => mainSymbol R p.1 q (u p)) := by
  cases q with
  | zero => exact h.up.down R
  | succ q => exact (h.up.down R).add (h.down R).up

private lemma perturbed (h : Family A K u) (hk : IsClosed K) :
    Family A K (fun p => deformed R p.1 p.2 q (u p)) :=
  (h.main R).add (((h.first R hk).add ((h.second R hk).smul contDiff_snd)).smul contDiff_snd)

private lemma principal (h : Family A K u) (m : ℕ) :
    Family A K (fun p => (mainSymbol R p.1 q ^ m) (u p)) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    simp only [pow_succ',Module.End.mul_apply]
    exact ih.main R

private lemma rest (h : Family A K u) (hk : IsClosed K) (m : ℕ) :
    Family A K (fun p => remWave R p.1 p.2 q m (u p)) := by
  induction m with
  | zero => exact zero _ _ _
  | succ m ih =>
    have hm := h.principal R m
    exact (ih.perturbed R hk).add <| (hm.first R hk).add ((hm.second R hk).smul contDiff_snd)

end Family
end Review06.Kahler
end


-- LocalInversePDE
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} (R : Ret A)
namespace Family
variable {K D : Set (HSpace A.N)} {u : Param A.N → Ω A q}

private lemma invert (h : Family A K u) (hd : ConeOn R K D) (m : ℕ) :
    ∃ v, Family A K v ∧ ∀ p : Param A.N, p.1 ∈ D →
      (mainSymbol R p.1 q ^ m) (v p) = u p := by
  obtain ⟨a,ha,sa,ea⟩ := h
  let b := fun p : Param A.N => (fun x => (safeInv (speed R p.1 x))^m) • a p
  have db : JointSmooth b := by
    unfold JointSmooth at *
    exact ((safeInv_smooth.comp (jointSpeed R)).pow m).smul ha
  refine ⟨fun p => mark A (db.slice p),⟨b,db,?_,fun _ => rfl⟩,?_⟩
  · intro p x hx
    apply ContinuousAlternatingMap.ext
    intro w
    change (safeInv (speed R p.1 x))^m • a p x w = (0:ℂ)
    rw [sa p x hx]
    exact smul_zero _
  · intro p hp
    dsimp only
    rw [main_power,← ea p,mark_eq]
    intro U g hg x hx w
    let z := projPt (g x)
    let v := fun i => fderiv ℝ (fun y => projPt (g y)) x (w i)
    change (-speed R p.1 z)^m • ((safeInv (speed R p.1 z))^m • a p z v) = a p z v
    by_cases hz : z ∈ K
    · rw [smul_smul,← mul_pow,safeInv_mul (hd _ hp z (hg.2.2 x hx).2 hz),
        one_pow,one_smul]
    · rw [sa p z hz]
      change _ • (_ • (0:ℂ)) = 0
      rw [smul_zero,smul_zero]

private lemma parametrix (h : Family A K u) (hk : IsClosed K) (hd : ConeOn R K D) (m : ℕ) :
    ∃ v w, Family A K v ∧ Family A K w ∧
    ∀ (ν : HSpace A.N), ν ∈ D → ∀ (t : ℝ), t ≠ 0 → ∀ (g : HSpace A.N → ℂ)
    (hg : Wave ν t g), mulForm A hg.sm (u (ν,t⁻¹)) =
      (t⁻¹ ^ 2) ^ m • (fullLap R q ^ m) (mulForm A hg.sm (v (ν,t⁻¹))) -
        t⁻¹ • mulForm A hg.sm (w (ν,t⁻¹)) := by
  obtain ⟨v,hv,ev⟩ := h.invert R hd m
  refine ⟨v,fun p => remWave R p.1 p.2 q m (v p),hv,hv.rest R hk m,?_⟩
  intro ν hν t ht g hg
  dsimp only
  rw [← deformed_power R hg ht,power_leading,map_add,map_smul,add_sub_cancel_right]
  exact congrArg (mulForm A hg.sm) (ev (ν,t⁻¹) hν).symm

end Family
end Review06.Kahler
end


-- OscillatoryNorm
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A}

private lemma fiber_wave {ν : HSpace A.N} {t : ℝ} {g : HSpace A.N → ℂ} (hg : Wave ν t g)
    (a : Form A q) (x : HSpace A.N) :
    fiberDot R (product g a) (product g a) x = fiberDot R a a x := by
  unfold fiberDot rawDot evaluate2
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  let v := fun i => unitVector A.N (w i)
  change ‖g x • plane R a x v‖ ^ 2 = ‖plane R a x v‖ ^ 2
  rw [norm_smul,hg.norm,one_mul]

namespace Mean
variable (I : Mean R)

private lemma l2_wave {ν : HSpace A.N} {t : ℝ} {g : HSpace A.N → ℂ} (hg : Wave ν t g)
    (u : Ω A q) : I.l2 (mulForm A hg.sm u) = I.l2 u := by
  obtain ⟨a,ha,rfl⟩ := exists_mark u
  unfold l2
  rw [mul_mark,I.ip_mark,I.ip_mark]
  unfold pairRep
  apply congrArg Real.sqrt
  congr 2
  ext x
  exact fiber_wave hg a x

private lemma l2_nonneg (u : Ω A q) : 0 ≤ I.l2 u := Real.sqrt_nonneg _

private lemma l2_cs (u v : Ω A q) : ‖I.ip u v‖ ≤ I.l2 u * I.l2 v := by
  let h := I.structureL2 q
  let _ : NormedAddCommGroup (Ω A q) := h.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (Ω A q) := InnerProductSpace.ofCore h.toCore
  rw [Real.norm_eq_abs]
  exact abs_real_inner_le_norm u v

private lemma l2_bound {a : Form A q} (ha : Smooth a)
    {C : ℝ} (b : ∀ x ∈ A.X, fiberDot R a a x ≤ C) :
    I.l2 (mark A ha) ≤ Real.sqrt (weight q * C) := by
  apply Real.sqrt_le_sqrt
  rw [I.ip_mark,pairRep]
  apply mul_le_mul_of_nonneg_left _ (weight_pos _).le
  let f := restrictX (A:=A) (fiber_cont R ha ha)
  have hh : ∀ x, 0 ≤ (C • (1 : C(A.X,ℝ)) - f) x := by
    intro x
    change 0 ≤ C * 1 - fiberDot R a a x
    rw [mul_one]
    exact sub_nonneg.mpr (b x x.property)
  have ht := I.nn _ hh
  rw [map_sub,map_smul,I.one,smul_eq_mul,mul_one] at ht
  exact sub_nonneg.mp ht

end Mean
end Review06.Kahler
end


-- CompactAmplitude
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A}

private lemma joint_fiber {a : Param A.N → Form A q} (h : JointSmooth a) :
    Continuous (fun z : Joint A.N => fiberDot R (a z.1) (a z.1) z.2) := by
  have hp := jointPlane R h
  unfold JointSmooth at hp
  unfold fiberDot rawDot evaluate2
  apply continuous_finsetSum
  intro w _
  let v := fun _ : Joint A.N => fun i => unitVector A.N (w i)
  have d := (eval_smooth (v:=v) hp (fun _ => contDiff_const)).continuous
  exact d.inner d

private lemma Family.bound (I : Mean R) {K D : Set (HSpace A.N)} {u : Param A.N → Ω A q}
    (h : Family A K u) (hd : IsCompact D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Param A.N, p.1 ∈ D → p.2 ∈ Icc (0:ℝ) 1 → I.l2 (u p) ≤ C := by
  obtain ⟨a,ha,sa,ea⟩ := h
  have hc := (hd.prod (isCompact_Icc (a:=(0:ℝ)) (b:=1))).prod (compact_X A)
  obtain ⟨m,hm⟩ := hc.bddAbove_image (joint_fiber (R:=R) ha).continuousOn
  refine ⟨Real.sqrt (Mean.weight q * m),Real.sqrt_nonneg _,?_⟩
  intro p hp hx
  rw [← ea p]
  apply I.l2_bound
  intro y hy
  exact hm ⟨(p,y),⟨⟨hp,hx⟩,hy⟩,rfl⟩

end Review06.Kahler
end


-- FrequencyGain
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} {R : Ret A} {ι : Type}

private def UniformFunctional (I : Mean R) (F : ι → Ω A q →ₗ[ℝ] ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ i u, ‖F i u‖ ≤ M * I.l2 u

private def Decay (A : Variety) (K D : Set (HSpace A.N)) (k : ℕ)
    (F : ι → Ω A q →ₗ[ℝ] ℝ) : Prop :=
  ∀ u : Param A.N → Ω A q, Family A K u →
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : ι) (ν : HSpace A.N), ν ∈ D →
    ∀ t : ℝ, 1 ≤ t → ∀ (g : HSpace A.N → ℂ) (hg : Wave ν t g),
      ‖F i (mulForm A hg.sm (u (ν,t⁻¹)))‖ ≤ C * (t⁻¹)^k

variable {K D : Set (HSpace A.N)} {F G : ι → Ω A q →ₗ[ℝ] ℝ}

private lemma decay_zero {I : Mean R} (hd : IsCompact D) (b : UniformFunctional I F) :
    Decay A K D 0 F := by
  obtain ⟨M,hm,hM⟩ := b
  intro u hu
  obtain ⟨C,hc,hC⟩ := hu.bound I hd
  refine ⟨M*C,mul_nonneg hm hc,?_⟩
  intro i ν hν t ht g hg
  rw [pow_zero,mul_one]
  refine le_trans (hM i _) ?_
  rw [I.l2_wave hg]
  exact mul_le_mul_of_nonneg_left (hC (ν,t⁻¹) hν
    ⟨inv_nonneg.mpr (zero_le_one.trans ht),inv_le_one_of_one_le₀ ht⟩) hm

private lemma decay_step {p k l r : ℕ} (hk : IsClosed K) (cone : ConeOn R K D)
    (hEq : ∀ i v, F i ((fullLap R q ^ p) v) = G i v) (hF : Decay A K D k F)
    (hG : Decay A K D l G) (h1 : r ≤ k+1) (h2 : r ≤ 2*p+l) :
    Decay A K D r F := by
  intro u hu
  obtain ⟨v,w,hv,hw,he⟩ := hu.parametrix R hk cone p
  obtain ⟨B,hb,hB⟩ := hG _ hv
  obtain ⟨C,hc,hC⟩ := hF _ hw
  refine ⟨B+C,add_nonneg hb hc,?_⟩
  intro i ν hν t ht g hg
  have hi : 0 ≤ t⁻¹ := inv_nonneg.mpr (zero_le_one.trans ht)
  have hi' := inv_le_one_of_one_le₀ ht
  rw [he ν hν t (by linarith) g hg,map_sub,map_smul,map_smul,hEq,add_mul]
  apply le_trans (norm_sub_le _ _)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hi,Real.norm_of_nonneg
    (pow_nonneg (_root_.sq_nonneg t⁻¹) p)]
  apply add_le_add
  · refine (mul_le_mul_of_nonneg_left (hB i ν hν t ht g hg) (by positivity : 0 ≤ (t⁻¹^2)^p)).trans ?_
    rw [mul_left_comm,← pow_mul,← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hi hi' h2) hb
  · refine (mul_le_mul_of_nonneg_left (hC i ν hν t ht g hg) hi).trans ?_
    rw [mul_left_comm,← pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hi hi' h1) hc

end Review06.Kahler
end


-- FrequencyDecay
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
variable {A : Variety} {R : Ret A} {ι : Type}
variable {K D : Set (HSpace A.N)}

namespace Mean
variable (I : Mean R)

private def dualForm (u : Ω A q) : Ω A q →ₗ[ℝ] ℝ where
  toFun := I.ip u
  map_add' := I.ip_add_right u
  map_smul' := by
    intro r v
    change I.ip u (r • v) = r * I.ip u v
    rw [I.ip_symm,I.ip_smul,I.ip_symm v]

private lemma one_bounded (a : Ω A q) : UniformFunctional I (fun _ : Unit => I.dualForm a) :=
  ⟨I.l2 a,I.l2_nonneg _,fun _ => I.l2_cs a⟩

private lemma family_bounded (s : ι → Ω A q) (hs : ∀ i, I.l2 (s i) ≤ 1) :
    UniformFunctional I (fun i => I.dualForm (s i)) :=
  ⟨1,zero_le_one,fun i u => (I.l2_cs _ _).trans (mul_le_mul_of_nonneg_right (hs i)
    (I.l2_nonneg u))⟩

private lemma graph_decay (hk : IsClosed K) (hd : IsCompact D) (cone : ConeOn R K D)
    {s : ι → Ω A q} {p : ℕ} (hs : ∀ i, I.l2 (s i) ≤ 1)
    (hl : ∀ i, I.l2 ((fullLap R q ^ p) (s i)) ≤ 1) (k : ℕ) (h : k ≤ 2*p) :
    Decay A K D k (fun i => I.dualForm (s i)) := by
  induction k with
  | zero => exact decay_zero hd (I.family_bounded _ hs)
  | succ k ih =>
    exact decay_step (p:=p) (G:=fun i => I.dualForm ((fullLap R q ^ p) (s i))) hk cone (fun i v => (I.power_symm p (s i) v).symm)
      (ih (by omega)) (decay_zero hd (I.family_bounded _ hl)) le_rfl (by omega)

private lemma weak_decay (hk : IsClosed K) (hd : IsCompact D) (cone : ConeOn R K D)
    {p : ℕ} (hp : 0 < p) (k : ℕ) {F : Ω A q →ₗ[ℝ] ℝ}
    (b : UniformFunctional I (fun _ : Unit => F))
    {a : Ω A q} (hF : ∀ v, F ((fullLap R q ^ p) v) = I.ip a v) :
    Decay A K D k (fun _ : Unit => F) := by
  induction k generalizing F a with
  | zero => exact decay_zero hd b
  | succ k ih =>
    have d := ih (I.one_bounded a) (a:=(fullLap R q ^ p) a)
      (fun v => (I.power_symm p a v).symm)
    exact decay_step (p:=p) hk cone (fun _ v => hF v) (ih b hF) d le_rfl (by omega)

end Mean
end Review06.Kahler
end


-- FrequencyFrame
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A} {x : HSpace A.N}

private structure TFrame (R : Ret A) (x : HSpace A.N) where
  m : ℕ
  b : Fin m → HSpace A.N
  tang : ∀ i, Tan R x (b i)
  orth : ∀ i j, metric (b i) (b j) = if i = j then 1 else 0
  total : ∀ v, Tan R x v → ∑ i, metric (b i) v • b i = v
  dim : m ≤ Module.finrank ℝ (Hilb A.N)

private lemma has_tFrame (R : Ret A) (x : HSpace A.N) : Nonempty (TFrame R x) := by
  let E := LinearMap.ker ((Q R x).toLinearMap - LinearMap.id)
  have hE (u : Hilb A.N) : u ∈ E ↔ Tan R x (flat A.N u) := by
    rw [show u ∈ E ↔ Q R x u - u = 0 from Iff.rfl, sub_eq_zero]
    unfold Tan
    rw [← (flat A.N).symm.injective.eq_iff,ContinuousLinearEquiv.symm_apply_apply]
    rfl
  let B := stdOrthonormalBasis ℝ E
  refine ⟨⟨Module.finrank ℝ E, fun i => flat A.N (B i), fun i => (hE _).mp (B i).property,
    ?_, ?_, E.finrank_le⟩⟩
  · intro i j
    simp only [metric,ContinuousLinearEquiv.symm_apply_apply]
    exact (orthonormal_iff_ite.mp B.orthonormal) i j
  · intro v hv
    let u : E := ⟨(flat A.N).symm v, (hE _).mpr (by simpa using hv)⟩
    have h := congrArg ((flat A.N).toLinearMap.comp E.subtype) (B.sum_repr u)
    simp only [map_sum,map_smul,OrthonormalBasis.repr_apply_apply,LinearMap.comp_apply,
      Submodule.subtype_apply] at h
    simp only [metric,ContinuousLinearEquiv.symm_apply_apply]
    exact h.trans ((flat A.N).apply_symm_apply v)

namespace TFrame
variable (B : TFrame R x)

private lemma coord_ext (hx : x ∈ A.X) {y z : HSpace A.N}
    (h : ∀ i, metric (B.b i) y = metric (B.b i) z) : P R x y = P R x z := by
  rw [← B.total _ (P_tan R hx y),← B.total _ (P_tan R hx z)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [P_pair R (B.tang i),P_pair R (B.tang i),h i]

private def freq (k : Fin B.m → ℤ) := ∑ i, (k i : ℝ) • B.b i

private lemma freq_tan (k : Fin B.m → ℤ) : Tan R x (B.freq k) := by
  unfold Tan freq
  simp only [map_sum,map_smul,show ∀ i, fderiv ℝ R.f x (B.b i) = B.b i from B.tang]

private lemma freq_dot (k : Fin B.m → ℤ) (i : Fin B.m) : metric (B.b i) (B.freq k) = k i := by
  rw [← metricL_val,freq,map_sum]
  simp [metricL_val, B.orth]

end TFrame
end Review06.Kahler
end


-- FrequencyDirection
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A} {x : HSpace A.N}

private def directions (R : Ret A) (x : HSpace A.N) :=
  {v | ‖(flat A.N).symm v‖ = 1 ∧ Tan R x v}

private lemma directions_compact (R : Ret A) (x : HSpace A.N) : IsCompact (directions R x) := by
  have e : directions R x = flat A.N '' Metric.sphere 0 1 ∩
      {v : HSpace A.N | fderiv ℝ R.f x v = v} := by
    ext v
    simp only [directions,mem_ofPred_eq,mem_inter_iff,Tan]
    rw [ContinuousLinearEquiv.image_eq_preimage_symm,mem_preimage,Metric.mem_sphere,dist_zero_right]
  rw [e]
  exact ((isCompact_sphere _ _).image (flat A.N).continuous).inter_right
    (isClosed_eq (fderiv ℝ R.f x).continuous continuous_id)

namespace TFrame
variable (B : TFrame R x)

private def len (k : Fin B.m → ℤ) := ‖(flat A.N).symm (B.freq k)‖

private lemma coord_bound (k : Fin B.m → ℤ) (i : Fin B.m) : |(k i : ℝ)| ≤ B.len k := by
  have e : ‖(flat A.N).symm (B.b i)‖ = 1 := by
    have h := sq_eq (B.b i)
    rw [sq, B.orth,if_pos rfl] at h
    nlinarith [norm_nonneg ((flat A.N).symm (B.b i))]
  rw [← B.freq_dot k i,metric,len]
  exact (abs_real_inner_le_norm _ _).trans (by rw [e,one_mul])

private lemma len_pos {k : Fin B.m → ℤ} (hk : k ≠ 0) : 1 ≤ B.len k := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hk
  change k i ≠ 0 at hi
  exact le_trans (by exact_mod_cast show (1 : ℤ) ≤ |k i| by have ht := abs_pos.mpr hi; omega) (B.coord_bound k i)

private def dir (k : Fin B.m → ℤ) := (B.len k)⁻¹ • B.freq k

private lemma dir_mem {k : Fin B.m → ℤ} (hk : k ≠ 0) : B.dir k ∈ directions R x := by
  have h : 0 < B.len k := lt_of_lt_of_le zero_lt_one (B.len_pos hk)
  constructor
  · rw [dir,map_smul,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ h.ne'
  · unfold Tan dir
    rw [map_smul,show fderiv ℝ R.f x (B.freq k) = _ from B.freq_tan k]

private lemma dir_spec {k : Fin B.m → ℤ} (hk : k ≠ 0) (v : HSpace A.N) :
    B.len k * metric (B.dir k) v = metric (B.freq k) v := by
  have h : 0 < B.len k := lt_of_lt_of_le zero_lt_one (B.len_pos hk)
  rw [metric_comm,← metricL_val,dir,map_smul,smul_eq_mul,mul_inv_cancel_left₀ h.ne',
    metricL_val,metric_comm]

end TFrame
end Review06.Kahler
end


-- FrequencyCone
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A} {x : HSpace A.N}

private lemma compact_gt_tube {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {a : E} {D : Set F} (hd : IsCompact D) {f : E × F → ℝ} (hc : Continuous f)
    {r : ℝ} (h : ∀ v ∈ D, r < f (a,v)) :
    ∀ᶠ y in 𝓝 a, ∀ v ∈ D, r < f (y,v) := by
  let : CompactSpace D := isCompact_iff_compactSpace.mp hd
  let W := {p : E × D | f (p.1,p.2.val) ≤ r}
  have hW : IsClosed W := isClosed_le
    (hc.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
    continuous_const
  have hn : a ∈ (Prod.fst '' W)ᶜ := by
    rintro ⟨⟨y,ν⟩,hy,rfl⟩
    exact (h _ ν.property).not_ge hy
  filter_upwards [((isClosedMap_fst_of_compactSpace _ hW).isOpen_compl.mem_nhds hn)]
    with y hy ν hν
  exact lt_of_not_ge fun h => hy ⟨(y,⟨ν,hν⟩),h,rfl⟩

private lemma near_cone (hx : x ∈ A.X) :
    ∀ᶠ y in 𝓝 x, ∀ ν ∈ directions R x, 1/2 < speed R ν y := by
  apply compact_gt_tube (f:=fun z => speed R z.2 z.1) (directions_compact R x)
  · have h : Continuous (fun z : HSpace A.N × HSpace A.N => P R z.1 z.2) :=
      ((P_smooth R).continuous.comp continuous_fst).clm_apply continuous_snd
    exact ((flat A.N).symm.continuous.comp continuous_snd).inner
      ((flat A.N).symm.continuous.comp h)
  intro ν hν
  change 1/2 < speed R ν x
  rw [speed_val R _ hx, P_fixed R hx hν.2,sq_eq,hν.1]
  norm_num

private lemma near_coord_inj (hx : x ∈ A.X) :
    ∃ W ∈ 𝓝 x, InjOn (P R x) (A.X ∩ W) := by
  let f := fun y => y - R.f y + P R x (R.f y)
  have hs : ContDiff ℝ ∞ f :=
    (contDiff_id.sub R.sm).add ((P R x).contDiff.comp R.sm)
  have e : fderiv ℝ f x = ContinuousLinearMap.id ℝ (HSpace A.N) := by
    have dr := (R.sm.differentiable (by simp) x).hasFDerivAt
    have h := ((hasFDerivAt_id (𝕜:=ℝ) x).sub dr).add
      ((P R x).hasFDerivAt.comp x dr)
    rw [show fderiv ℝ f x = _ from h.fderiv]
    ext1 u
    change u - fderiv ℝ R.f x u + P R x (fderiv ℝ R.f x u) = u
    rw [P_fixed R hx (image_tan R hx _),sub_add_cancel]
  have hf : HasStrictFDerivAt f
      ((ContinuousLinearEquiv.refl ℝ (HSpace A.N)) : HSpace A.N →L[ℝ] HSpace A.N) x := by
    change HasStrictFDerivAt f (ContinuousLinearMap.id ℝ (HSpace A.N)) x
    rw [← e]
    exact hs.contDiffAt.hasStrictFDerivAt (by simp)
  let g := HasStrictFDerivAt.localInverse _ _ _ hf
  have hfX (y) (hy : y ∈ A.X) : f y = P R x y := by simp [f,R.fixed y hy]
  refine ⟨{z | g (f z) = z},hf.eventually_left_inverse,?_⟩
  intro u hu v hv huv
  rw [← hfX u hu.1,← hfX v hv.1] at huv
  exact Eq.trans (Eq.symm hu.2) ((congrArg g huv).trans hv.2)

end Review06.Kahler
end


-- FrequencyCharacter
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A} {x : HSpace A.N}

open scoped ComplexConjugate
namespace TFrame
variable (B : TFrame R x)

private def phase (k : Fin B.m → ℤ) := (metricL (B.freq k)).smulRight Complex.I
private def chi (k : Fin B.m → ℤ) (y : HSpace A.N) := Complex.exp (B.phase k y)

private lemma phase_val (k : Fin B.m → ℤ) (y : HSpace A.N) :
    B.phase k y = (metric (B.freq k) y : ℂ) * Complex.I := by
  rw [phase,ContinuousLinearMap.smulRight_apply,metricL_val,Complex.real_smul]

private lemma chi_smooth (k : Fin B.m → ℤ) : ContDiff ℝ ∞ (B.chi k) :=
  (B.phase k).contDiff.cexp

private lemma chi_der (k : Fin B.m → ℤ) (y : HSpace A.N) :
    HasFDerivAt (B.chi k) (B.chi k y • B.phase k) y := (B.phase k).hasFDerivAt.cexp

private lemma chi_norm (k : Fin B.m → ℤ) (y : HSpace A.N) : ‖B.chi k y‖ = 1 := by
  rw [chi,phase_val,Complex.norm_exp_ofReal_mul_I]

private lemma chi_wave {k : Fin B.m → ℤ} (hk : k ≠ 0) : Wave (B.dir k) (B.len k) (B.chi k) := by
  refine ⟨B.chi_smooth k,B.chi_norm k,?_⟩
  intro y u
  rw [(B.chi_der k y).fderiv,smul_apply,smul_eq_mul,phase_val,
    ← B.dir_spec hk,Complex.ofReal_mul,Complex.real_smul,Complex.real_smul]
  ring

private lemma chi_zero (y : HSpace A.N) : B.chi 0 y = 1 := by
  rw [chi,phase_val,metric_comm,← metricL_val]
  simp [freq]

private lemma chi_add (k l : Fin B.m → ℤ) (y : HSpace A.N) :
    B.chi (k+l) y = B.chi k y * B.chi l y := by
  have h : B.freq (k+l) = B.freq k + B.freq l := by
    simp [freq,add_smul,Finset.sum_add_distrib]
  simp only [chi,phase_val,h,metric_comm _ y,← metricL_val,map_add,Complex.ofReal_add,
    add_mul,Complex.exp_add]

private lemma chi_neg (k : Fin B.m → ℤ) (y : HSpace A.N) :
    B.chi (-k) y = conj (B.chi k y) := by
  have h : B.freq (-k) = -B.freq k := by simp [freq,Finset.sum_neg_distrib]
  simp only [chi,phase_val,h,metric_comm _ y,← metricL_val,map_neg,Complex.ofReal_neg,
    ← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,neg_mul,mul_neg]

end TFrame
end Review06.Kahler
end


-- FrequencySeparation
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A} {x : HSpace A.N}

private lemma exp_metric_inj {u v c : ℝ} (hu : |u-c| < Real.pi) (hv : |v-c| < Real.pi)
    (he : Complex.exp (u * Complex.I) = Complex.exp (v * Complex.I)) : u = v := by
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have h : u = v + (n:ℝ) * (2 * Real.pi) := by
    apply Complex.ofReal_inj.mp
    apply mul_right_cancel₀ Complex.I_ne_zero
    push_cast
    rw [hn]
    ring
  obtain ⟨hl,hr⟩ := abs_lt.mp hu
  obtain ⟨hl',hr'⟩ := abs_lt.mp hv
  rcases lt_trichotomy n 0 with hlt|heq|hgt
  · have hh : (n : ℝ) ≤ -1 := by exact_mod_cast show n ≤ -1 by omega
    nlinarith [Real.pi_pos]
  · simpa [heq] using h
  · have hh : 1 ≤ (n : ℝ) := by exact_mod_cast show 1 ≤ n by omega
    nlinarith [Real.pi_pos]

namespace TFrame
variable (B : TFrame R x)

private lemma freq_unit (i : Fin B.m) :
    B.freq (fun j => if j = i then 1 else 0) = B.b i := by simp [freq,ite_smul]

private lemma near_chi : ∀ᶠ y in 𝓝 x, ∀ i, |metric (B.b i) y - metric (B.b i) x| < Real.pi := by
  rw [eventually_all]
  intro i
  have f := ((metricL (B.b i)).continuous.sub (continuous_const (y:=metric (B.b i) x))).abs
  exact f.continuousAt.eventually (gt_mem_nhds (by
    simpa only [Pi.sub_apply,metricL_val, sub_self,abs_zero] using Real.pi_pos))

private def Separates (K : Set (HSpace A.N)) :=
  ∀ y ∈ A.X ∩ K, ∀ z ∈ A.X ∩ K, (∀ k, B.chi k y = B.chi k z) → y = z

private lemma near_sep (hx : x ∈ A.X) :
    ∃ W ∈ 𝓝 x, B.Separates W ∧ ConeOn R W (directions R x) := by
  obtain ⟨U,hU,hi⟩ := near_coord_inj (R:=R) hx
  let V := {y | ∀ i, |metric (B.b i) y - metric (B.b i) x| < Real.pi}
  let D := {y | ∀ ν ∈ directions R x, 1/2 < speed R ν y}
  refine ⟨U ∩ V ∩ D, inter_mem (inter_mem hU B.near_chi) (near_cone hx),?_,
    fun ν hν y _ hy => (hy.2 ν hν).le⟩
  intro y hy z hz he
  apply hi ⟨hy.1,hy.2.1.1⟩ ⟨hz.1,hz.2.1.1⟩
  apply B.coord_ext hx
  intro i
  apply exp_metric_inj (hy.2.1.2 i) (hz.2.1.2 i)
  simpa only [chi,phase_val,B.freq_unit i] using he (fun j => if j = i then 1 else 0)

end TFrame
end Review06.Kahler
end


-- FrequencyWeight
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}


private def weight {m : ℕ} (k : Fin m → ℤ) : ℝ := ∏ i, ((1 + |(k i : ℝ)|)⁻¹)^2

private lemma weight_nonneg {m} (k : Fin m → ℤ) : 0 ≤ weight k :=
  Finset.prod_nonneg fun _ _ => _root_.sq_nonneg _

private lemma weight_zero {m} : weight (0 : Fin m → ℤ) = 1 := by simp [weight]

private lemma weight_sum (m : ℕ) : Summable (weight (m:=m)) := by
  have hh : Summable (fun n : ℕ => ((1+(n:ℝ))⁻¹)^2) := by
    simpa only [one_div,Real.rpow_two,inv_pow,show ∀ n : ℕ, |(n:ℝ)+1| = n+1 from fun n => abs_of_nonneg (by positivity),add_comm] using
      (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
  let w := fun z : ℤ => ((1 + |(z : ℝ)|)⁻¹)^2
  have hw : Summable w := by
    apply Summable.of_nat_of_neg
    · simpa [w] using hh
    · simpa [w] using hh
  induction m with
  | zero => exact (hasSum_fintype _).summable
  | succ m ih =>
    rw [← (Fin.consEquiv (n:=m) (fun _ => ℤ)).summable_iff]
    refine (hw.mul_of_nonneg ih (fun z => _root_.sq_nonneg _) (fun k => weight_nonneg k)).congr ?_
    intro z
    simp [weight,Fin.prod_univ_succ,w,mul_comm]
end Review06.Kahler
end


-- FrequencyDerivative
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A} {x : HSpace A.N}

private lemma smoothOrder (j : ℕ) : (j : ℕ∞ω) ≤ ∞ := by
  change ((j : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
  exact WithTop.coe_le_coe.mpr le_top

namespace TFrame
variable (B : TFrame R x)

private lemma phase_bound (k : Fin B.m → ℤ) :
    ‖B.phase k‖ ≤ B.len k * ‖(flat A.N).symm.toContinuousLinearMap‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
  intro y
  rw [phase_val,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    ((flat A.N).symm.toContinuousLinearMap.le_opNorm y) (norm_nonneg _))

private lemma phase_neg (k : Fin B.m → ℤ) : B.phase (-k) = -B.phase k := by
  have hh : B.freq (-k) = -B.freq k := by simp [freq,Finset.sum_neg_distrib]
  ext1 v
  simp only [neg_apply,phase_val,hh,metric_comm _ v,← metricL_val,
    map_neg,Complex.ofReal_neg,neg_mul]

private lemma chi_higher (k : Fin B.m → ℤ) (j : ℕ) (y : HSpace A.N) :
    ‖iteratedFDeriv ℝ j (B.chi k) y‖ ≤ ‖B.phase k‖^j := by
  induction j with
  | zero => rw [norm_iteratedFDeriv_zero,B.chi_norm,pow_zero]
  | succ j ih =>
    let L : ℂ →L[ℝ] (HSpace A.N →L[ℝ] ℂ) :=
      ((ContinuousLinearMap.id ℂ ℂ).smulRight (B.phase k)).restrictScalars ℝ
    have hL : ‖L‖ ≤ ‖B.phase k‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro z
      change ‖z • B.phase k‖ ≤ _
      rw [norm_smul,mul_comm]
    have hd : fderiv ℝ (B.chi k) = L ∘ B.chi k :=
      funext fun z => (B.chi_der k z).fderiv
    rw [← norm_iteratedFDeriv_fderiv,hd,pow_succ']
    exact (L.norm_iteratedFDeriv_comp_left (B.chi_smooth k).contDiffAt (smoothOrder j)).trans
      (mul_le_mul hL ih (norm_nonneg _) (norm_nonneg _))

private lemma chi_term_bound (k : Fin B.m → ℤ) (c : ℂ) (j : ℕ) (y : HSpace A.N) :
    ‖iteratedFDeriv ℝ j (fun z => c * B.chi (-k) z) y‖ ≤ ‖c‖ * ‖B.phase k‖^j := by
  change ‖iteratedFDeriv ℝ j (fun z => c • B.chi (-k) z) y‖ ≤ _
  have h : ContDiffAt ℝ j (B.chi (-k)) y := ((B.chi_smooth _).of_le (smoothOrder j)).contDiffAt
  rw [iteratedFDeriv_const_smul_apply' h,norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [phase_neg,norm_neg] using B.chi_higher (-k) j y

end TFrame
end Review06.Kahler
end


-- FrequencyBounds
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A} {x : HSpace A.N}

namespace TFrame
variable (B : TFrame R x)

private lemma len_weight {k : Fin B.m → ℤ} (hk : k ≠ 0) :
    ((B.len k)⁻¹) ^ (2 * B.m) ≤ 4^B.m * weight k := by
  have ht := B.len_pos hk
  have hp : 0 < B.len k := by linarith
  calc
    _ = ∏ _i : Fin B.m, ((B.len k)⁻¹)^2 := by rw [pow_mul]; simp
    _ ≤ ∏ i : Fin B.m, 4 * ((1 + |(k i:ℝ)|)⁻¹)^2 := by
      refine Finset.prod_le_prod (fun _ _ => _root_.sq_nonneg _) ?_
      intro i _
      have h : (B.len k)⁻¹ ≤ 2 * (1 + |(k i:ℝ)|)⁻¹ := by
        rw [← div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ hp (by positivity)]
        linarith [B.coord_bound k i]
      nlinarith [sq_le_sq₀ (by positivity) (by positivity) |>.mpr h]
    _ = _ := by simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,weight]

private lemma derivative_weight (j : ℕ) {k : Fin B.m → ℤ} (hk : k ≠ 0) :
    ((B.len k)⁻¹) ^ (2 * B.m + j) * ‖B.phase k‖ ^ j ≤
      4^B.m * weight k * ‖(flat A.N).symm.toContinuousLinearMap‖^j := by
  have hp : 0 < B.len k := zero_lt_one.trans_le (B.len_pos hk)
  rw [pow_add,mul_assoc,← mul_pow]
  refine mul_le_mul (B.len_weight hk) (pow_le_pow_left₀ (by positivity) ?_ j)
    (by positivity) (mul_nonneg (by positivity) (weight_nonneg k))
  rw [inv_mul_le_iff₀ hp]
  exact B.phase_bound k

private def CoeffBound {ι : Type} (f : ι → (Fin B.m → ℤ) → ℂ) (l : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i k, k ≠ 0 → ‖f i k‖ ≤ C * ((B.len k)⁻¹)^l

private def Rapid (f : (Fin B.m → ℤ) → ℂ) : Prop :=
  ∀ j : ℕ, Summable (fun k => ‖f k‖ * ‖B.phase k‖^j)

end TFrame
end Review06.Kahler
end


-- FrequencySums
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A} {x : HSpace A.N}

namespace TFrame
variable {B : TFrame R x} {ι : Type}

private def Majorized {m : ℕ} (f : ι → (Fin m → ℤ) → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i k, ‖f i k‖ ≤ C * weight k

private lemma majorized_of_bound {f : ι → (Fin B.m → ℤ) → ℂ}
    (h : B.CoeffBound f (2*B.m)) (hz : ∃ M : ℝ, 0 ≤ M ∧ ∀ i, ‖f i 0‖ ≤ M) :
    Majorized f := by
  obtain ⟨M,hm,hM⟩ := hz
  obtain ⟨C,hc,hC⟩ := h
  refine ⟨M+C*4^B.m,by positivity,?_⟩
  intro i k
  by_cases hk : k = 0
  · rw [hk,weight_zero,mul_one]
    exact (hM i).trans (le_add_of_nonneg_right (by positivity))
  refine (hC i k hk).trans ?_
  rw [add_mul,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (B.len_weight hk) hc).trans
    (le_add_of_nonneg_left (mul_nonneg hm (weight_nonneg k)))

private lemma Majorized.summable {m : ℕ} {f : ι → (Fin m → ℤ) → ℂ} (h : Majorized f) (i : ι) :
    Summable (f i) := by
  obtain ⟨C,hc,hC⟩ := h
  exact ((weight_sum m).mul_left C).of_norm_bounded (hC i)

private lemma rapid_of_bound {f : (Fin B.m → ℤ) → ℂ}
    (h : ∀ l, B.CoeffBound (fun _ : Unit => f) l) : B.Rapid f := by
  intro j
  obtain ⟨C,hc,hC⟩ := h (2*B.m+j)
  refine (((weight_sum B.m).mul_left ((4:ℝ)^B.m)).mul_right
    (‖(flat A.N).symm.toContinuousLinearMap‖^j) |>.mul_left C).of_norm_bounded_eventually ?_
  filter_upwards [le_cofinite_iff_eventually_ne.mp (le_refl cofinite) 0] with k hk
  rw [Real.norm_of_nonneg (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_right (hC () k hk) (by positivity)) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (B.derivative_weight j hk) hc

private lemma Rapid.summable {f : (Fin B.m → ℤ) → ℂ} (hf : B.Rapid f) : Summable f := by
  apply Summable.of_norm
  simpa only [pow_zero,mul_one] using hf 0

variable (B)
private def synthesis (f : (Fin B.m → ℤ) → ℂ) (y : HSpace A.N) :=
  ∑' k, f k * B.chi (-k) y

private lemma synth_smooth {f : (Fin B.m → ℤ) → ℂ} (hf : B.Rapid f) :
    ContDiff ℝ ∞ (B.synthesis f) := by
  refine contDiff_tsum (𝕜:=ℝ) (N:=⊤) (f:=fun k y => f k * B.chi (-k) y)
    (v:=fun j k => ‖f k‖ * ‖B.phase k‖^j)
    (fun k => contDiff_const.mul (B.chi_smooth _)) (fun j _ => hf j)
    (fun j k y _ => B.chi_term_bound k (f k) j y)

private lemma synth_cont {f : (Fin B.m → ℤ) → ℂ} (hf : Summable f) :
    Continuous (B.synthesis f) := by
  apply continuous_tsum (u:=fun k => ‖f k‖)
    (fun k => continuous_const.mul (B.chi_smooth _).continuous) hf.norm
  intro k y
  rw [Pi.mul_apply,norm_mul,B.chi_norm,mul_one]

end TFrame
end Review06.Kahler
end


-- TrigDensity
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

variable {X Γ : Type} [TopologicalSpace X] [CompactSpace X] [AddCommGroup Γ]
open scoped Pointwise ComplexConjugate

private structure Trig (X Γ : Type) [TopologicalSpace X] [AddCommGroup Γ] where
  term : Γ → C(X,ℂ)
  unit : term 0 = 1
  add : ∀ k l, term (k+l) = term k * term l
  neg : ∀ k, term (-k) = star (term k)
  sep : ∀ x y : X, (∀ k, term k x = term k y) → x = y
  norm : ∀ k x, ‖term k x‖ = 1

namespace Trig
variable (E : Trig X Γ)

private def poly : StarSubalgebra ℂ C(X,ℂ) where
  carrier := ↑(Submodule.span ℂ (Set.range E.term))
  add_mem' := (Submodule.span ℂ _).add_mem
  zero_mem' := (Submodule.span ℂ _).zero_mem
  one_mem' := Submodule.subset_span ⟨0,E.unit⟩
  mul_mem' := by
    have h : Submodule.span ℂ (range E.term) * Submodule.span ℂ (range E.term)
        ≤ Submodule.span ℂ (range E.term) := by
      rw [Submodule.span_mul_span]
      apply Submodule.span_mono
      rintro _ ⟨_,⟨k,rfl⟩,_,⟨l,rfl⟩,rfl⟩
      exact ⟨k+l,E.add k l⟩
    exact fun {u v} hu hv => Submodule.mul_le.mp h u hu v hv
  algebraMap_mem' := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Submodule.span ℂ _).smul_mem _ (Submodule.subset_span ⟨0,E.unit⟩)
  star_mem' := by
    intro f hf
    change star f ∈ Submodule.span ℂ (Set.range E.term)
    change f ∈ Submodule.span ℂ (Set.range E.term) at hf
    induction hf using Submodule.span_induction with
    | mem f h =>
      obtain ⟨k,rfl⟩ := h
      exact Submodule.subset_span ⟨-k,E.neg k⟩
    | zero => rw [star_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [star_add]; exact Submodule.add_mem _ ha hb
    | smul c f _ h => rw [star_smul]; exact Submodule.smul_mem _ _ h

private lemma poly_sep : E.poly.SeparatesPoints := by
  intro x y hne
  obtain ⟨k,hk⟩ := not_forall.mp (fun h => hne (E.sep x y h))
  have h : E.term k ∈ E.poly := Submodule.subset_span (mem_range_self k)
  exact ⟨E.term k,⟨E.term k,h,rfl⟩,hk⟩

private lemma ext_func {L M : C(X,ℂ) →L[ℂ] ℂ} (h : ∀ k, L (E.term k) = M (E.term k))
    (g : C(X,ℂ)) : L g = M g := by
  have hg : g ∈ closure (E.poly : Set C(X,ℂ)) := by
    change g ∈ E.poly.topologicalClosure
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _ E.poly_sep]
    exact trivial
  refine closure_minimal (t:={f | L f = M f}) ?_ (isClosed_eq L.continuous M.continuous) hg
  intro f hf
  change f ∈ Submodule.span ℂ (range E.term) at hf
  change L f = M f
  induction hf using Submodule.span_induction with
  | mem f h' => obtain ⟨k,rfl⟩ := h'; exact h k
  | zero => rw [map_zero,map_zero]
  | add a b _ _ ha hb => rw [map_add,map_add,ha,hb]
  | smul c f _ h' => rw [map_smul,map_smul,h']

end Trig
end Review06.Kahler
end


-- TrigCross
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

variable {X Γ : Type} [TopologicalSpace X] [CompactSpace X] [AddCommGroup Γ]
open scoped Pointwise ComplexConjugate

namespace Trig
variable (E : Trig X Γ)

private def synth (a : Γ → ℂ) : C(X,ℂ) := ∑' k, a k • E.term (-k)

private lemma terms_sum {a : Γ → ℂ} (ha : Summable a) :
    Summable (fun k => a k • E.term (-k)) := by
  refine ha.norm.of_norm_bounded ?_
  intro k
  rw [norm_smul]
  have h : ‖E.term (-k)‖ ≤ 1 :=
    (ContinuousMap.norm_le _ zero_le_one).mpr (fun x => (E.norm _ x).le)
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans (mul_one _).le

private lemma synth_val {a : Γ → ℂ} (ha : Summable a) (x : X) :
    E.synth a x = ∑' k, a k * E.term (-k) x := by
  rw [synth,← ContinuousMap.tsum_apply (E.terms_sum ha)]
  rfl

private lemma cross_coeff (L : C(X,ℂ) →L[ℂ] ℂ) {a : Γ → ℂ} (ha : Summable a) (l : Γ) :
    L (E.term l * E.synth a) = ∑' k, a k * L (E.term (l-k)) := by
  let M := L.comp (ContinuousLinearMap.mul ℂ C(X,ℂ) (E.term l))
  change M (∑' k, a k • E.term (-k)) = _
  rw [M.map_tsum (E.terms_sum ha)]
  apply tsum_congr
  intro k
  rw [map_smul,smul_eq_mul,sub_eq_add_neg,E.add]
  rfl

private lemma cross (L M : C(X,ℂ) →L[ℂ] ℂ) (hL : Summable (L ∘ E.term))
    (hM : Summable (M ∘ E.term)) (h : C(X,ℂ)) :
    L (h * E.synth (M ∘ E.term)) = M (h * E.synth (L ∘ E.term)) := by
  let T := fun u : C(X,ℂ) => ContinuousLinearMap.mul ℂ C(X,ℂ) u
  rw [mul_comm h,mul_comm h]
  refine E.ext_func (L:=L.comp (T (E.synth (M ∘ E.term))))
    (M:=M.comp (T (E.synth (L ∘ E.term)))) ?_ h
  intro l
  change L (E.synth _ * E.term l) = M (E.synth _ * E.term l)
  rw [mul_comm _ (E.term l),mul_comm _ (E.term l),E.cross_coeff L hM,E.cross_coeff M hL]
  rw [← (Equiv.subLeft l).tsum_eq (fun k => (L ∘ E.term) k * M (E.term (l-k)))]
  apply tsum_congr
  intro k
  simp [mul_comm]

end Trig
end Review06.Kahler
end


-- TrigLocal
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A} {x : HSpace A.N}

variable {K : Set (HSpace A.N)}
private abbrev baseK (A : Variety) (K : Set (HSpace A.N)) := A.X ∩ K

private lemma base_compact (A : Variety) {K : Set (HSpace A.N)} (hk : IsClosed K) :
    CompactSpace (baseK A K) := isCompact_iff_compactSpace.mp ((compact_X A).inter_right hk)

private def cutK (K : Set (HSpace A.N)) {g : HSpace A.N → ℂ} (hg : Continuous g) :
    C(baseK A K,ℂ) := ⟨fun y => g y,hg.comp continuous_subtype_val⟩

namespace TFrame
variable (B : TFrame R x)

private def trig (h : B.Separates K) : Trig (baseK A K) (Fin B.m → ℤ) where
  term k := cutK (A:=A) K (B.chi_smooth k).continuous
  unit := ContinuousMap.ext fun _ => B.chi_zero _
  add k l := ContinuousMap.ext fun _ => B.chi_add k l _
  neg k := ContinuousMap.ext fun _ => B.chi_neg k _
  sep y z e := Subtype.ext (h y y.property z z.property e)
  norm k y := B.chi_norm k y

private lemma trig_cross [CompactSpace (baseK A K)] (h : B.Separates K)
    (L M : C(baseK A K,ℂ) →L[ℂ] ℂ)
    {a b : (Fin B.m → ℤ) → ℂ} (ha : Summable a) (hb : Summable b)
    (ea : ∀ k, L (cutK (A:=A) K (B.chi_smooth k).continuous) = a k)
    (eb : ∀ k, M (cutK (A:=A) K (B.chi_smooth k).continuous) = b k)
    {g : HSpace A.N → ℂ} (hg : Continuous g) :
    L (cutK (A:=A) K (hg.mul (B.synth_cont hb))) =
      M (cutK (A:=A) K (hg.mul (B.synth_cont ha))) := by
  let E := B.trig h
  have eL : L ∘ E.term = a := funext ea
  have eM : M ∘ E.term = b := funext eb
  have e (c) (hc : Summable c) :
      cutK (A:=A) K (hg.mul (B.synth_cont hc)) = cutK (A:=A) K hg * E.synth c := by
    apply ContinuousMap.ext
    intro y
    rw [ContinuousMap.mul_apply,E.synth_val hc]
    rfl
  rw [e b hb,e a ha,← eM,← eL]
  exact E.cross L M (eL.symm ▸ ha) (eM.symm ▸ hb) _

end TFrame
end Review06.Kahler
end


-- TrigExtension
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}


private lemma extend_restricted {V W : Type} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W] [IsScalarTower ℝ ℂ W]
    (f : V →ₗ[ℝ] ℝ) (r : V →ₗ[ℝ] W) (M : ℝ)
    (bound : ∀ v, ‖f v‖ ≤ M * ‖r v‖) :
    ∃ L : W →L[ℂ] ℂ, ∀ v, (L (r v)).re = f v := by
  obtain ⟨g,hg⟩ := r.rangeRestrict.exists_rightInverse_of_surjective r.range_rangeRestrict
  have e (y) : r (g y) = (y : W) := congrArg Subtype.val (LinearMap.congr_fun hg y)
  let B := (f.comp g).mkContinuous M (by
    intro y
    change ‖f (g y)‖ ≤ _
    have b := bound (g y)
    rw [e] at b
    exact b)
  obtain ⟨F,hF,-⟩ := exists_extension_norm_eq (LinearMap.range r) B
  refine ⟨F.extendRCLike,fun v => ?_⟩
  have hv := bound (g (r.rangeRestrict v) - v)
  rw [map_sub,map_sub,e,show (r.rangeRestrict v : W) = r v from rfl,
    sub_self,norm_zero,mul_zero] at hv
  have hv' := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hv (norm_nonneg _)))
  have he : F (r v) = f v := (hF (r.rangeRestrict v)).trans hv'
  change RCLike.re ((F.extendRCLike (𝕜:=ℂ)) (r v)) = _
  rw [StrongDual.re_extendRCLike_apply]
  exact he

private def testSpace {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : (E → ℂ) → Prop) (z : P 0) (a : ∀ f g, P f → P g → P (f+g))
    (s : ∀ (c : ℝ) f, P f → P (c • f)) : Submodule ℝ (E → ℂ) where
  carrier := {f | P f}
  zero_mem' := z
  add_mem' := a _ _
  smul_mem' c := s c _

private def smoothTests (n : ℕ) : Submodule ℝ (HSpace n → ℂ) :=
  testSpace (ContDiff ℝ ∞) contDiff_const (fun _ _ => ContDiff.add)
    (fun c _ h => h.const_smul c)
private def contTests (n : ℕ) : Submodule ℝ (HSpace n → ℂ) :=
  testSpace Continuous continuous_const (fun _ _ => Continuous.add)
    (fun c _ h => h.const_smul c)

end Review06.Kahler
end


-- LocalTests
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A} {x : HSpace A.N}

variable {K : Set (HSpace A.N)}

private lemma cut_extension [CompactSpace (baseK A K)] (T : Submodule ℝ (HSpace A.N → ℂ))
    (ct : ∀ g ∈ T, Continuous g) (f : T →ₗ[ℝ] ℝ)
    (M : ℝ) (b : ∀ g : T, ∀ r : ℝ, 0 ≤ r → (∀ y ∈ baseK A K, ‖g.val y‖ ≤ r) →
      ‖f g‖ ≤ M * r) :
    ∃ L : C(baseK A K,ℂ) →L[ℂ] ℂ, ∀ g : T, (L (cutK (A:=A) K (ct g g.property))).re = f g := by
  let r : T →ₗ[ℝ] C(baseK A K,ℂ) := {
    toFun g := cutK (A:=A) K (ct g g.property)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  exact extend_restricted f r M fun g => b g _ (norm_nonneg _)
    fun y hy => (r g).norm_coe_le_norm ⟨y,hy⟩

private def restrictC (A : Variety) {f : HSpace A.N → ℂ} (h : Continuous f) : C(A.X,ℂ) :=
  ⟨fun y => f y,h.comp continuous_subtype_val⟩

namespace Mean
variable (I : Mean R)

private def cx {f : HSpace A.N → ℂ} (hf : Continuous f) : ℂ :=
  ⟨I.L (restrictX (A:=A) (Complex.continuous_re.comp hf)),I.L (restrictX (A:=A) (Complex.continuous_im.comp hf))⟩

private lemma cx_re {f : HSpace A.N → ℂ} (hf : Continuous f) :
    (I.cx hf).re = I.L (restrictX (A:=A) (Complex.continuous_re.comp hf)) := rfl
private lemma cx_im {f : HSpace A.N → ℂ} (hf : Continuous f) :
    (I.cx hf).im = I.L (restrictX (A:=A) (Complex.continuous_im.comp hf)) := rfl

private lemma cx_congr {f g : HSpace A.N → ℂ} {hf : Continuous f} {hg : Continuous g}
    (e : ∀ y ∈ A.X, f y = g y) : I.cx hf = I.cx hg := by
  apply Complex.ext
  · rw [cx_re,cx_re]
    exact congrArg I.L (ContinuousMap.ext fun y => congrArg Complex.re (e y y.property))
  · rw [cx_im,cx_im]
    exact congrArg I.L (ContinuousMap.ext fun y => congrArg Complex.im (e y y.property))

private lemma cx_zero {f : HSpace A.N → ℂ} (hf : Continuous f) (h : ∀ y ∈ A.X, f y = 0) :
    I.cx hf = 0 := by
  have e : I.cx hf = I.cx (continuous_const (y:=(0:ℂ))) := I.cx_congr h
  rw [e]
  exact Complex.ext (map_zero I.L) (map_zero I.L)

private lemma cx_add {f g : HSpace A.N → ℂ} (hf : Continuous f) (hg : Continuous g) :
    I.cx (hf.add hg) = I.cx hf + I.cx hg := by
  exact Complex.ext (map_add I.L (restrictX (A:=A) (Complex.continuous_re.comp hf)) (restrictX (A:=A) (Complex.continuous_re.comp hg)))
    (map_add I.L (restrictX (A:=A) (Complex.continuous_im.comp hf)) (restrictX (A:=A) (Complex.continuous_im.comp hg)))

end Mean
end Review06.Kahler
end


-- LocalizedMean
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A} {x : HSpace A.N}

variable {K : Set (HSpace A.N)}

private def OnK {E : Type} [Zero E] (K : Set (HSpace n)) (f : HSpace n → E) : Prop :=
  ∀ y, y ∉ K → f y = 0

private lemma re_smul_I (z : ℂ) : (Complex.I • z).re = -z.im := by
  simp [smul_eq_mul]

namespace Mean
variable (I : Mean R)

private def weightedRe {w : HSpace A.N → ℂ} (hw : Continuous w) :
    contTests A.N →ₗ[ℝ] ℝ where
  toFun g := (I.cx (hw.mul (show Continuous g.val from g.property))).re
  map_add' g h := by
    have dg : Continuous g.val := g.property
    have dh : Continuous h.val := h.property
    rw [← Complex.add_re,← I.cx_add (hw.mul dg) (hw.mul dh)]
    apply congrArg Complex.re
    apply I.cx_congr
    intro z _
    exact mul_add _ _ _
  map_smul' c g := by
    have dg : Continuous g.val := g.property
    rw [I.cx_re,I.cx_re,RingHom.id_apply,← map_smul]
    apply congrArg I.L
    apply ContinuousMap.ext
    intro y
    change (w y * (c • g.val y)).re = c • (w y * g.val y).re
    rw [mul_smul_comm]
    simp [Complex.real_smul]

private lemma mean_cut [CompactSpace (baseK A K)] {w : HSpace A.N → ℂ}
    (hw : Continuous w) (sw : OnK K w) :
    ∃ L : C(baseK A K,ℂ) →L[ℂ] ℂ, ∀ {g : HSpace A.N → ℂ} (hg : Continuous g),
      L (cutK (A:=A) K hg) = I.cx (hw.mul hg) := by
  let M := ‖I.L‖ * ‖restrictC A hw‖
  have b : ∀ g : contTests A.N, ∀ r : ℝ, 0 ≤ r →
      (∀ y ∈ baseK A K, ‖g.val y‖ ≤ r) → ‖I.weightedRe hw g‖ ≤ M * r := by
    intro g r hr h
    let p := restrictX (A:=A) (Complex.continuous_re.comp
      (hw.mul (show Continuous g.val from g.property)))
    have hv : ‖p‖ ≤ ‖restrictC A hw‖ * r := by
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro y
      change ‖(w y * g.val y).re‖ ≤ _
      rw [Real.norm_eq_abs]
      refine (Complex.abs_re_le_norm _).trans ?_
      by_cases hy : y.val ∈ K
      · rw [norm_mul]
        exact mul_le_mul ((restrictC A hw).norm_coe_le_norm y)
          (h y ⟨y.property,hy⟩) (norm_nonneg _) (norm_nonneg _)
      · rw [sw y hy,zero_mul,norm_zero]
        positivity
    exact (I.L.le_opNorm p).trans
      ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
  obtain ⟨L,hL⟩ := cut_extension (A:=A) (K:=K) (contTests A.N) (fun _ h => h) _ M b
  refine ⟨L,?_⟩
  intro g hg
  apply Complex.ext
  · exact hL ⟨g,hg⟩
  have H := hL ⟨Complex.I • g,hg.const_smul Complex.I⟩
  change (L (Complex.I • cutK (A:=A) K hg)).re =
    I.L (restrictX (A:=A) (Complex.continuous_re.comp (hw.mul (hg.const_smul Complex.I)))) at H
  rw [map_smul,re_smul_I] at H
  apply neg_injective
  rw [H,cx_im,← map_neg]
  apply congrArg I.L
  apply ContinuousMap.ext
  intro y
  change (w y * (Complex.I • g y)).re = -(w y * g y).im
  rw [mul_smul_comm,re_smul_I]

end Mean
end Review06.Kahler
end


-- LocalizedProduct
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A} {x : HSpace A.N}

variable {K : Set (HSpace A.N)} {a : Form A q}

private lemma mark_ext {u v : Form A q} {hu : Smooth u} {hv : Smooth v} (e : u = v) :
    mark A hu = mark A hv := by subst v; rfl

private lemma fiber_prod (R : Ret A) (g : HSpace A.N → ℂ) (a : Form A q) (y : HSpace A.N) :
    fiberDot R (product g a) (product g a) y = ‖g y‖^2 * fiberDot R a a y := by
  unfold fiberDot rawDot evaluate2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  let v := fun i => unitVector A.N (w i)
  change ‖g y • plane R a y v‖ ^ 2 = ‖g y‖^2 * ‖plane R a y v‖ ^ 2
  rw [norm_smul,mul_pow]

namespace Mean
variable (I : Mean R)

private lemma l2_product {g : HSpace A.N → ℂ} (dg : ContDiff ℝ ∞ g)
    (ha : Smooth a) (sa : OnK K a)
    {r : ℝ} (hr : 0 ≤ r) (b : ∀ y ∈ baseK A K, ‖g y‖ ≤ r) :
    I.l2 (mark A (product_smooth dg ha)) ≤ r * I.l2 (mark A ha) := by
  let t := restrictX (A:=A) (fiber_cont R ha ha)
  let u := restrictX (A:=A) (fiber_cont R (product_smooth dg ha) (product_smooth dg ha))
  have h : ∀ y : A.X, 0 ≤ (r^2 • t - u) y := by
    intro y
    change 0 ≤ r^2 * fiberDot R a a y - fiberDot R (product g a) (product g a) y
    rw [fiber_prod,sub_nonneg]
    by_cases hy : y.val ∈ K
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (b y ⟨y.property,hy⟩) 2)
        (dot_nonneg _)
    · have hz : fiberDot R a a y = 0 := by
        simp [fiberDot,plane,rawDot,evaluate2,sa y hy]
      rw [hz,mul_zero,mul_zero]
  have e := I.nn _ h
  rw [map_sub,map_smul,smul_eq_mul,sub_nonneg] at e
  unfold l2
  rw [I.ip_mark,I.ip_mark,pairRep,pairRep]
  change Real.sqrt (weight q * I.L u) ≤ r * Real.sqrt (weight q * I.L t)
  rw [← Real.sqrt_sq hr,← Real.sqrt_mul (_root_.sq_nonneg _),mul_left_comm]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left e (weight_pos _).le)

end Mean

private def formTest (F : Ω A q →ₗ[ℝ] ℝ) (ha : Smooth a) : smoothTests A.N →ₗ[ℝ] ℝ where
  toFun g := F (mark A (product_smooth (show ContDiff ℝ ∞ g.val from g.property) ha))
  map_add' g h := by
    have dg : ContDiff ℝ ∞ g.val := g.property
    have dh : ContDiff ℝ ∞ h.val := h.property
    rw [← map_add,← mark_add]
    apply congrArg F
    apply mark_ext
    exact funext fun y => add_smul (g.val y) (h.val y) (a y)
  map_smul' c g := by
    rw [RingHom.id_apply,← map_smul,← mark_scale]
    apply congrArg F
    apply mark_ext
    exact funext fun y => smul_assoc c (g.val y) (a y)

end Review06.Kahler
end


-- LocalizedFunctional
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A} {x : HSpace A.N}

variable {K : Set (HSpace A.N)} {a : Form A q}

private def testValue (F : Ω A q →ₗ[ℝ] ℝ) (ha : Smooth a)
    {g : HSpace A.N → ℂ} (dg : ContDiff ℝ ∞ g) : ℂ :=
  ⟨F (mark A (product_smooth dg ha)),
    -F (mark A (product_smooth dg (ha.const_smul Complex.I : Smooth (Complex.I • a))))⟩

private lemma testValue_re (F : Ω A q →ₗ[ℝ] ℝ) (ha : Smooth a)
    {g : HSpace A.N → ℂ} (dg : ContDiff ℝ ∞ g) :
    (testValue F ha dg).re = F (mark A (product_smooth dg ha)) := rfl

private lemma form_cut [CompactSpace (baseK A K)] {F : Ω A q →ₗ[ℝ] ℝ} {I : Mean R}
    (b : UniformFunctional I (fun _ : Unit => F)) (ha : Smooth a) (sa : OnK K a) :
    ∃ L : C(baseK A K,ℂ) →L[ℂ] ℂ, ∀ {g : HSpace A.N → ℂ} (dg : ContDiff ℝ ∞ g),
      L (cutK (A:=A) K dg.continuous) = testValue F ha dg := by
  obtain ⟨M,hM,bd⟩ := b
  have B : ∀ g : smoothTests A.N, ∀ r : ℝ, 0 ≤ r →
      (∀ y ∈ baseK A K, ‖g.val y‖ ≤ r) → ‖formTest F ha g‖ ≤ M*I.l2 (mark A ha)*r := by
    intro g r hr h
    have dg : ContDiff ℝ ∞ g.val := g.property
    refine (bd () (mark A (product_smooth dg ha))).trans ?_
    rw [mul_assoc,mul_comm (I.l2 _)]
    exact mul_le_mul_of_nonneg_left (I.l2_product dg ha sa hr h) hM
  obtain ⟨L,hL⟩ := cut_extension (A:=A) (K:=K) (smoothTests A.N)
    (fun _ h => (show ContDiff ℝ ∞ _ from h).continuous) _ _ B
  refine ⟨L,?_⟩
  intro g dg
  apply Complex.ext
  · exact hL ⟨g,dg⟩
  have h := hL ⟨Complex.I • g,dg.const_smul Complex.I⟩
  change (L (Complex.I • cutK (A:=A) K dg.continuous)).re = _ at h
  rw [map_smul,re_smul_I] at h
  apply neg_injective
  change _ = - -F (mark A (product_smooth dg (ha.const_smul Complex.I : Smooth (Complex.I • a))))
  rw [neg_neg,h]
  apply congrArg F
  apply mark_ext
  exact funext fun y => by
    change (Complex.I • g y) • a y = g y • Complex.I • a y
    rw [smul_assoc,smul_comm]

namespace TFrame
variable (B : TFrame R x)

private def coeff (F : Ω A q →ₗ[ℝ] ℝ) (ha : Smooth a) (k : Fin B.m → ℤ) :=
  testValue F ha (B.chi_smooth k)

private lemma norm_coeff (F : Ω A q →ₗ[ℝ] ℝ) (ha : Smooth a) (k : Fin B.m → ℤ) :
    ‖B.coeff F ha k‖ ≤ ‖F (mulForm A (B.chi_smooth k) (mark A ha))‖ +
      ‖F (mulForm A (B.chi_smooth k) (mark A (ha.const_smul Complex.I :
        Smooth (Complex.I • a))))‖ := by
  rw [mul_mark,mul_mark,Real.norm_eq_abs,Real.norm_eq_abs]
  have hh := Complex.norm_le_abs_re_add_abs_im (B.coeff F ha k)
  unfold coeff testValue at *
  simpa only [abs_neg] using hh

end TFrame
end Review06.Kahler
end


-- SpectralPatch
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A} {x : HSpace A.N}

private structure Patch (R : Ret A) (x : HSpace A.N) where
  B : TFrame R x
  K : Set (HSpace A.N)
  mem : K ∈ 𝓝 x
  closed : IsClosed K
  cone : ConeOn R K (directions R x)
  sep : B.Separates K

private lemma patch_at (R : Ret A) (hx : x ∈ A.X) : Nonempty (Patch R x) := by
  obtain ⟨B⟩ := has_tFrame R x
  obtain ⟨W,hw,hs,hc⟩ := B.near_sep hx
  obtain ⟨K,hk,ck,sk⟩ := exists_mem_nhds_isClosed_subset hw
  exact ⟨⟨B,K,hk,ck,fun ν hν y hy h => hc ν hν y hy (sk h),
    fun y hy z hz => hs y ⟨hy.1,sk hy.2⟩ z ⟨hz.1,sk hz.2⟩⟩⟩

namespace Patch
variable (U : Patch R x) {ι : Type} {F : ι → Ω A q →ₗ[ℝ] ℝ} {a : Form A q}

private lemma coeffBound {l : ℕ} (h : Decay A U.K (directions R x) l F)
    (ha : Smooth a) (sa : OnK U.K a) :
    U.B.CoeffBound (fun i => U.B.coeff (F i) ha) l := by
  obtain ⟨C,hc,hC⟩ := h _ (fixed_family (A:=A) ha sa)
  have sb : OnK U.K (Complex.I • a) := by
    intro y hy
    rw [Pi.smul_apply,sa y hy]
    apply ContinuousAlternatingMap.ext
    intro w
    exact smul_zero Complex.I
  obtain ⟨D,hd,hD⟩ := h _ (fixed_family (A:=A) (ha.const_smul Complex.I) sb)
  refine ⟨C+D,add_nonneg hc hd,?_⟩
  intro i k hk
  rw [add_mul]
  exact (U.B.norm_coeff (F i) ha k).trans (add_le_add
    (hC i _ (U.B.dir_mem hk) _ (U.B.len_pos hk) _ (U.B.chi_wave hk))
    (hD i _ (U.B.dir_mem hk) _ (U.B.len_pos hk) _ (U.B.chi_wave hk)))

private lemma graph_coeff (I : Mean R) {s : ι → Ω A q} {p : ℕ}
    (hp : U.B.m ≤ p) (hs : ∀ i, I.l2 (s i) ≤ 1)
    (hl : ∀ i, I.l2 ((fullLap R q ^ p) (s i)) ≤ 1)
    (ha : Smooth a) (sa : OnK U.K a) :
    TFrame.Majorized (fun i => U.B.coeff (I.dualForm (s i)) ha) := by
  have h := I.graph_decay U.closed (directions_compact R x) U.cone hs hl (2*U.B.m) (by omega)
  apply TFrame.majorized_of_bound (U.coeffBound h ha sa)
  obtain ⟨M,hm,hM⟩ := I.family_bounded _ hs
  let u := mulForm A (U.B.chi_smooth 0) (mark A ha)
  let v := mulForm A (U.B.chi_smooth 0)
    (mark A (ha.const_smul Complex.I : Smooth (Complex.I • a)))
  exact ⟨M*I.l2 u + M*I.l2 v,add_nonneg (mul_nonneg hm (I.l2_nonneg u))
    (mul_nonneg hm (I.l2_nonneg v)),fun i =>
    (U.B.norm_coeff _ ha 0).trans (add_le_add (hM i u) (hM i v))⟩

private lemma weak_coeff (I : Mean R) {p : ℕ} (hp : 0 < p)
    {L : Ω A q →ₗ[ℝ] ℝ} (b : UniformFunctional I (fun _ : Unit => L))
    {u : Ω A q} (hL : ∀ v, L ((fullLap R q ^ p) v) = I.ip u v)
    (ha : Smooth a) (sa : OnK U.K a) :
    U.B.Rapid (U.B.coeff L ha) := by
  apply TFrame.rapid_of_bound
  exact fun l => U.coeffBound
    (I.weak_decay U.closed (directions_compact R x) U.cone hp l b hL) ha sa

private lemma smooth_coeff (I : Mean R) (u : Ω A q) (ha : Smooth a) (sa : OnK U.K a) :
    U.B.Rapid (U.B.coeff (I.dualForm u) ha) := by
  apply U.weak_coeff I (p:=1) (by decide) (I.one_bounded u)
    (u:=((fullLap R q)^1) u) _ ha sa
  exact fun v => (I.power_symm 1 u v).symm

end Patch
end Review06.Kahler
end


-- ScalarDensity
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A} {x : HSpace A.N}

private def unitScalar (A : Variety) : Form A 0 :=
  fun _ => ContinuousAlternatingMap.constOfIsEmpty ℝ (HSpace A.N) (Fin 0) 1

private lemma sm_unitScalar (A : Variety) : Smooth (unitScalar A) := contDiff_const

private lemma scalar_dot (R : Ret A) (b : Form A 0) (y : HSpace A.N) :
    fiberDot R (unitScalar A) b y = (b y 0).re := by
  unfold fiberDot rawDot evaluate2
  rw [Fintype.sum_unique]
  let w : Fin 0 → HSpace A.N := fun i => unitVector A.N
    ((default : Fin 0 → Index A.N) i)
  change ⟪(1:ℂ), b y (fun i => P R y (w i))⟫ = _
  rw [Subsingleton.elim (fun i => P R y (w i)) (0 : Fin 0 → HSpace A.N)]
  simp [Complex.inner]

namespace Mean
variable (I : Mean R)

private lemma scalar_ip {b : Form A 0} (hb : Smooth b)
    {h : HSpace A.N → ℂ} (dh : Continuous h) (e : ∀ y, (b y 0).re = (h y).re) :
    I.ip (mark A (sm_unitScalar A)) (mark A hb) = (I.cx dh).re := by
  rw [I.ip_mark,pairRep,weight,Nat.factorial_zero,Nat.cast_one,inv_one,one_mul,cx_re]
  apply congrArg I.L
  apply ContinuousMap.ext
  intro y
  exact (scalar_dot R b y).trans (e y)

private def density (B : TFrame R x) {w : HSpace A.N → ℂ} (hw : Continuous w)
    (k : Fin B.m → ℤ) :=
  I.cx (hw.mul (B.chi_smooth k).continuous)

private lemma density_eq (B : TFrame R x) {w : HSpace A.N → ℂ} (dw : ContDiff ℝ ∞ w) :
    I.density B dw.continuous = B.coeff (I.dualForm (mark A (sm_unitScalar A)))
      (product_smooth dw (sm_unitScalar A)) := by
  funext k
  let g := B.chi k
  have dg := B.chi_smooth k
  let b := product w (unitScalar A)
  have db : Smooth b := product_smooth dw (sm_unitScalar A)
  apply Complex.ext
  · exact (I.scalar_ip (product_smooth dg db) (dw.continuous.mul dg.continuous)
      (fun y => by
        change (g y • w y • (1:ℂ)).re = (w y * g y).re
        simp only [smul_eq_mul,mul_one,mul_comm])).symm
  · let e := product g (Complex.I • b)
    have de : Smooth e := product_smooth dg (db.const_smul Complex.I)
    change I.L (restrictX (A:=A) (Complex.continuous_im.comp
      (dw.continuous.mul dg.continuous))) = -I.ip (mark A (sm_unitScalar A)) (mark A de)
    rw [I.ip_mark,pairRep,weight,Nat.factorial_zero,Nat.cast_one,inv_one,one_mul,← map_neg]
    apply congrArg I.L
    apply ContinuousMap.ext
    intro y
    change (w y * g y).im = -fiberDot R (unitScalar A) e y
    rw [scalar_dot]
    change (w y * g y).im = -(g y • Complex.I • w y • (1:ℂ)).re
    rw [smul_comm (g y) Complex.I,re_smul_I,neg_neg]
    simp [smul_eq_mul,mul_comm]

private lemma rapid_density (U : Patch R x) {w : HSpace A.N → ℂ} (dw : ContDiff ℝ ∞ w)
    (sw : OnK U.K w) : U.B.Rapid (I.density U.B dw.continuous) := by
  rw [I.density_eq U.B dw]
  apply U.smooth_coeff I
  intro y hy
  apply ContinuousAlternatingMap.ext
  intro v
  change w y • (1:ℂ) = 0
  rw [sw y hy,zero_smul]

end Mean
end Review06.Kahler
end


-- DensityCross
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A} {x : HSpace A.N}

open scoped ComplexConjugate
namespace Mean
variable (I : Mean R)
variable {v w : HSpace A.N → ℂ}

private lemma weighted_ext (hv : Continuous v) (hw : Continuous w)
    (h : ∀ {g : HSpace A.N → ℂ} (hg : Continuous g),
      I.cx (hv.mul hg) = I.cx (hw.mul hg)) :
    ∀ y ∈ A.X, v y = w y := by
  let g := fun y => conj (v y - w y)
  have dg : Continuous g := continuous_star.comp (hv.sub hw)
  have he := congrArg Complex.re (h dg)
  rw [cx_re,cx_re,← sub_eq_zero,← map_sub] at he
  have d : Continuous (fun y => ‖v y - w y‖^2) := (hv.sub hw).norm.pow 2
  have eq : I.L (restrictX (A:=A) d) = 0 := by
    refine Eq.trans (congrArg I.L ?_) he
    apply ContinuousMap.ext
    intro z
    change ‖v z - w z‖^2 = (v z * g z).re - (w z * g z).re
    rw [← Complex.sub_re,← sub_mul]
    unfold g
    rw [Complex.mul_conj, Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  intro y hy
  have e := I.strict d (fun _ _ => _root_.sq_nonneg _) eq y hy
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp e))

private def W (B : TFrame R x) (hw : Continuous w) :=
  B.synthesis (I.density B hw)

private lemma W_smooth (U : Patch R x) (dw : ContDiff ℝ ∞ w) (sw : OnK U.K w) :
    ContDiff ℝ ∞ (I.W U.B dw.continuous) :=
  U.B.synth_smooth (I.rapid_density U dw sw)

private lemma W_cross (U : Patch R x) (dv : ContDiff ℝ ∞ v) (sv : OnK U.K v)
    (dw : ContDiff ℝ ∞ w) (sw : OnK U.K w) (y) (hy : y ∈ A.X) :
    v y * I.W U.B dw.continuous y = w y * I.W U.B dv.continuous y := by
  let : CompactSpace (baseK A U.K) := base_compact A U.closed
  obtain ⟨L,hL⟩ := I.mean_cut dv.continuous sv
  obtain ⟨M,hM⟩ := I.mean_cut dw.continuous sw
  have hv := (I.rapid_density U dv sv).summable
  have hw := (I.rapid_density U dw sw).summable
  refine I.weighted_ext (dv.continuous.mul (U.B.synth_cont hw))
    (dw.continuous.mul (U.B.synth_cont hv)) ?_ y hy
  intro g hg
  have H := U.B.trig_cross U.sep L M hv hw
    (fun k => hL _) (fun k => hM _) hg
  rw [hL,hM] at H
  refine Eq.trans (I.cx_congr ?_) (H.trans (I.cx_congr ?_))
  · intro z _
    simp only [Pi.mul_apply]
    ring
  · intro z _
    simp only [Pi.mul_apply]
    ring

end Mean
end Review06.Kahler
end


-- TangentChartLift
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A} {x : HSpace A.N}

private def chartEnd (R : Ret A) (x y : HSpace A.N) :=
  (P R x).comp (P R y) + (1 - P R x)

private lemma chartEnd_sm (R : Ret A) (x : HSpace A.N) : ContDiff ℝ ∞ (chartEnd R x) :=
  (contDiff_const.clm_comp (P_smooth R)).add contDiff_const

private lemma chartEnd_id (R : Ret A) (hx : x ∈ A.X) : chartEnd R x x = 1 := by
  ext1 v
  change P R x (P R x v) + (v - P R x v) = v
  rw [P_sq R hx,add_sub_cancel]

private lemma chartEnd_inv (R : Ret A) (hx : x ∈ A.X) :
    ∀ᶠ y in 𝓝 x, (chartEnd R x y).IsInvertible := by
  have h : IsUnit (chartEnd R x x) := (chartEnd_id R hx).symm ▸ isUnit_one
  filter_upwards [(chartEnd_sm R x).continuous.continuousAt.eventually
    (Units.isOpen.mem_nhds h)] with y hy
  obtain ⟨u,hu⟩ := hy
  rw [← hu]
  exact ContinuousLinearMap.IsInvertible.of_inverse (g:=↑(u⁻¹))
    u.val_inv u.inv_val

private def chartLift (R : Ret A) (x b y : HSpace A.N) :=
  P R y ((chartEnd R x y).inverse b)

private lemma chartLift_smooth {y : HSpace A.N} (hy : (chartEnd R x y).IsInvertible)
    (b : HSpace A.N) : ContDiffAt ℝ ∞ (chartLift R x b) y :=
  (P_smooth R).contDiffAt.clm_apply
    ((hy.contDiffAt_map_inverse.comp y (chartEnd_sm R x).contDiffAt).clm_apply contDiffAt_const)

private lemma chartLift_pair {y : HSpace A.N} (hy : (chartEnd R x y).IsInvertible)
    {u : HSpace A.N} (hu : Tan R x u) (b : HSpace A.N) :
    metric u (chartLift R x b y) = metric u b := by
  have e : b = chartEnd R x y ((chartEnd R x y).inverse b) := hy.inverse_apply_eq.mp rfl
  let v := (chartEnd R x y).inverse b
  have he : metric u b = metric u (P R x (P R y v) + (v - P R x v)) :=
    congrArg (metric u) e
  rw [← metricL_val u (_+_),map_add,map_sub,metricL_val,metricL_val,metricL_val,
    P_pair R hu,P_pair R hu,sub_self, add_zero] at he
  exact he.symm

private lemma smooth_localizer {x : HSpace n} {S : Set (HSpace n)} (hs : S ∈ 𝓝 x) :
    ∃ β : HSpace n → ℝ, ContDiff ℝ ∞ β ∧ tsupport β ⊆ S ∧
      (∀ y, 0 ≤ β y) ∧ (∀ᶠ y in 𝓝 x, β y = 1) := by
  obtain ⟨f,hf,_,df,_,fx⟩ := exists_contDiff_tsupport_subset (n:=⊤) hs
  refine ⟨fun y => Real.smoothTransition (2*f y),
    Real.smoothTransition.contDiff.comp (contDiff_const.mul df),?_,
    fun y => Real.smoothTransition.nonneg _,?_⟩
  · refine Subset.trans (closure_mono ?_) hf
    intro y hy
    by_contra hn
    have hh : f y = 0 := not_ne_iff.mp hn
    exact hy (Real.smoothTransition.zero_of_nonpos (by simp [hh]))
  · filter_upwards [df.continuous.continuousAt.eventually
      (lt_mem_nhds (show 1/2 < f x by rw [fx];norm_num))] with y hy
    exact Real.smoothTransition.one_of_one_le (by linarith)

end Review06.Kahler
end


-- SynthesisDerivative
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A} {x : HSpace A.N}

namespace TFrame
variable (B : TFrame R x)

private lemma synth_der {f : (Fin B.m → ℤ) → ℂ} (hf : B.Rapid f)
    (y v : HSpace A.N) :
    fderiv ℝ (B.synthesis f) y v = ∑' k, (f k * B.phase (-k) v) * B.chi (-k) y := by
  let D := fun k z => f k • (B.chi (-k) z • B.phase (-k))
  have hs := hf 1
  simp only [pow_one] at hs
  have bd (k z) : ‖D k z‖ ≤ ‖f k‖ * ‖B.phase k‖ := by
    unfold D
    rw [norm_smul,norm_smul,B.chi_norm,one_mul,B.phase_neg,norm_neg]
  have h0 : Summable (fun k => f k * B.chi (-k) y) := by
    refine hf.summable.norm.of_norm_bounded ?_
    intro k
    rw [norm_mul,B.chi_norm,mul_one]
  have hd := hasFDerivAt_tsum hs
    (f:=fun k z => f k * B.chi (-k) z) (f':=D)
    (fun k z => (B.chi_der (-k) z).const_mul _) bd h0 y
  rw [show fderiv ℝ (B.synthesis f) y = _ from hd.fderiv]
  have s : Summable (fun k => D k y) := hs.of_norm_bounded (fun k => bd k y)
  let e := ContinuousLinearMap.apply ℝ ℂ v
  rw [show (∑' k, D k y) v = e (∑' k, D k y) from rfl,e.map_tsum s]
  apply tsum_congr
  intro k
  change f k * (B.chi (-k) y * B.phase (-k) v) = _
  ring

private lemma synth_project {f : (Fin B.m → ℤ) → ℂ} (hf : B.Rapid f)
    (y v : HSpace A.N) : fderiv ℝ (B.synthesis f) y (P R x v) =
    fderiv ℝ (B.synthesis f) y v := by
  rw [B.synth_der hf,B.synth_der hf]
  apply tsum_congr
  intro k
  rw [B.phase_val,P_pair R (B.freq_tan _) v,B.phase_val]

private lemma synth_split {f : (Fin B.m → ℤ) → ℂ} (hf : B.Rapid f)
    (hx : x ∈ A.X) (y v : HSpace A.N) :
    fderiv ℝ (B.synthesis f) y v =
      ∑ i, metric (B.b i) v • fderiv ℝ (B.synthesis f) y (B.b i) := by
  rw [← B.synth_project hf,← B.total _ (P_tan R hx v),map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,P_pair R (B.tang i)]

end TFrame
end Review06.Kahler
end


-- LiftedField
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A} {x : HSpace A.N}

private structure Localizer (U : Patch R x) where
  β : HSpace A.N → ℝ
  sm : ContDiff ℝ ∞ β
  inK : tsupport β ⊆ U.K
  inv : ∀ y ∈ tsupport β, (chartEnd R x y).IsInvertible
  nn : ∀ y, 0 ≤ β y
  one : ∀ᶠ y in 𝓝 x, β y = 1

private lemma patch_cut (U : Patch R x) (hx : x ∈ A.X) : Nonempty (Localizer U) := by
  obtain ⟨β,dβ,sβ,nβ,oβ⟩ := smooth_localizer
    (inter_mem U.mem (show {y | (chartEnd R x y).IsInvertible} ∈ 𝓝 x from chartEnd_inv R hx))
  exact ⟨⟨β,dβ,fun _ h => (sβ h).1,fun _ h => (sβ h).2,nβ,oβ⟩⟩

private lemma div_smooth (R : Ret A) {V : HSpace A.N → HSpace A.N} (dV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (divergence R V) := by
  have d : ContDiff ℝ ∞ (fderiv ℝ V) := dV.fderiv_right (by simp)
  exact ContDiff.sum fun i _ => (metricL (unitVector A.N i)).contDiff.comp
    (d.clm_apply (field_smooth R i))

private lemma cReal_smooth {f : HSpace n → ℝ} (df : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun y => (f y : ℂ)) := Complex.ofRealCLM.contDiff.comp df

namespace Localizer
variable {U : Patch R x} (D : Localizer U)

private def w (y : HSpace A.N) := (D.β y : ℂ)

private lemma dw : ContDiff ℝ ∞ D.w := cReal_smooth D.sm

private lemma sw : OnK U.K D.w := by
  intro y hy
  simp [w, image_eq_zero_of_notMem_tsupport (mt (@D.inK y) hy)]

private def V (b : HSpace A.N) (y : HSpace A.N) := D.β y • chartLift R x b y

private lemma v_zero {y} (hy : y ∉ tsupport D.β) (b : HSpace A.N) : D.V b y = 0 := by
  rw [V,image_eq_zero_of_notMem_tsupport hy,zero_smul]

private lemma v_smooth (b : HSpace A.N) : ContDiff ℝ ∞ (D.V b) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases h : y ∈ tsupport D.β
  · exact D.sm.contDiffAt.smul (chartLift_smooth (D.inv y h) b)
  apply (contDiffAt_const (c:=(0 : HSpace A.N))).congr_of_eventuallyEq
  filter_upwards [(isClosed_tsupport D.β).isOpen_compl.mem_nhds h] with z hz
  exact D.v_zero hz b

private lemma v_tan (b : HSpace A.N) (y) (hy : y ∈ A.X) : Tan R y (D.V b y) := by
  unfold Tan V chartLift
  rw [map_smul,show fderiv ℝ R.f y (P R y _) = _ from P_tan R hy _]

private lemma v_pair {u : HSpace A.N} (hu : Tan R x u) (b y : HSpace A.N) :
    metric u (D.V b y) = D.β y * metric u b := by
  rw [V,← metricL_val,map_smul,smul_eq_mul,metricL_val]
  by_cases h : y ∈ tsupport D.β
  · rw [chartLift_pair (D.inv y h) hu]
  rw [image_eq_zero_of_notMem_tsupport h,zero_mul,zero_mul]

private def src (b y : HSpace A.N) := (divergence R (D.V b) y : ℂ)

private lemma dd (b : HSpace A.N) : ContDiff ℝ ∞ (D.src b) := cReal_smooth (div_smooth R (D.v_smooth b))

private lemma sd (b : HSpace A.N) : OnK U.K (D.src b) := by
  have s : tsupport (D.V b) ⊆ tsupport D.β :=
    closure_minimal (fun y hy => Classical.byContradiction fun h => hy (D.v_zero h b)) (isClosed_tsupport _)
  intro y hy
  have he : y ∉ tsupport (D.V b) := mt (fun h => D.inK (s h)) hy
  simp [src,divergence,fderiv_of_notMem_tsupport ℝ he,← metricL_val]

end Localizer
end Review06.Kahler
end


-- ComplexParts
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A} {x : HSpace A.N}

namespace Mean
variable (I : Mean R)

private lemma cx_scale {f g : HSpace A.N → ℂ} {hf : Continuous f} {hg : Continuous g}
    (c : ℂ) (h : ∀ y ∈ A.X, f y = c * g y) : I.cx hf = c * I.cx hg := by
  apply Complex.ext
  · rw [cx_re,Complex.mul_re,cx_re,cx_im,← smul_eq_mul,← smul_eq_mul,← map_smul,
      ← map_smul,← map_sub]
    apply congrArg I.L
    apply ContinuousMap.ext
    intro y
    change (f y).re = c.re * (g y).re - c.im * (g y).im
    rw [h y y.property,Complex.mul_re]
  · rw [cx_im,Complex.mul_im,cx_re,cx_im,← smul_eq_mul,← smul_eq_mul,← map_smul,
      ← map_smul,← map_add]
    apply congrArg I.L
    apply ContinuousMap.ext
    intro y
    change (f y).im = c.re * (g y).im + c.im * (g y).re
    rw [h y y.property,Complex.mul_im]

private lemma real_parts {V : HSpace A.N → HSpace A.N} (dV : ContDiff ℝ ∞ V)
    (tV : ∀ y ∈ A.X, Tan R y (V y)) {g : HSpace A.N → ℝ} (dg : ContDiff ℝ ∞ g)
    {f : HSpace A.N → ℝ} {hf : Continuous f}
    (h : ∀ y ∈ A.X, f y = g y * divergence R V y + fderiv ℝ g y (V y)) :
    I.L (restrictX (A:=A) hf) = 0 := by
  have t : ∀ y ∈ A.X, Tan R y (g y • V y) := by
    intro y hy
    unfold Tan
    rw [map_smul,show fderiv ℝ R.f y (V y) = V y from tV y hy]
  refine Eq.trans (congrArg I.L ?_) (I.of_div (dg.smul dV) t)
  apply ContinuousMap.ext
  intro y
  exact (h y y.property).trans
    (divergence_product R y.property (dg.differentiable (by simp) _)
      (dV.differentiable (by simp) _) (tV y y.property)).symm

private lemma complex_parts {V : HSpace A.N → HSpace A.N} (dV : ContDiff ℝ ∞ V)
    (tV : ∀ y ∈ A.X, Tan R y (V y)) {g : HSpace A.N → ℂ} (dg : ContDiff ℝ ∞ g)
    {f : HSpace A.N → ℂ} {hf : Continuous f}
    (h : ∀ y ∈ A.X, f y = g y * (divergence R V y : ℂ) + fderiv ℝ g y (V y)) :
    I.cx hf = 0 := by
  have e (L : ℂ →L[ℝ] ℝ) (y) (hy : y ∈ A.X) :
      L (f y) = L (g y) * divergence R V y + fderiv ℝ (L ∘ g) y (V y) := by
    rw [h y hy,mul_comm (g y),← Complex.real_smul,map_add,map_smul,smul_eq_mul,
      mul_comm (divergence R V y),
      fderiv_comp y L.differentiableAt (dg.differentiable (by simp) _),L.fderiv]
    rfl
  exact Complex.ext
    (I.real_parts dV tV (Complex.reCLM.contDiff.comp dg) (hf:=Complex.continuous_re.comp hf)
      (e Complex.reCLM))
    (I.real_parts dV tV (Complex.imCLM.contDiff.comp dg) (hf:=Complex.continuous_im.comp hf)
      (e Complex.imCLM))

end Mean
end Review06.Kahler
end


-- DensityDerivative
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A} {x : HSpace A.N}

namespace Localizer
variable {U : Patch R x} (D : Localizer U) (I : Mean R)

private lemma phase_lift (b y : HSpace A.N) (k : Fin U.B.m → ℤ) :
    U.B.phase k (D.V b y) = D.w y * U.B.phase k b := by
  rw [U.B.phase_val,D.v_pair (U.B.freq_tan k),Complex.ofReal_mul,U.B.phase_val,mul_assoc]
  rfl

private lemma spectral_div (b : HSpace A.N) (k : Fin U.B.m → ℤ) :
    I.density U.B (D.dd b).continuous k =
      I.density U.B D.dw.continuous k * U.B.phase (-k) b := by
  let a := (D.dd b).continuous.mul (U.B.chi_smooth k).continuous
  let c := D.dw.continuous.mul (U.B.chi_smooth k).continuous
  let s := U.B.phase k b
  have he : I.cx a + s * I.cx c = 0 := by
    have t := (continuous_const (y:=s)).mul c
    have h : I.cx t = s * I.cx c := I.cx_scale s (fun _ _ => rfl)
    rw [← h,← I.cx_add a t]
    apply I.complex_parts (D.v_smooth b) (D.v_tan b) (U.B.chi_smooth k)
    intro y _
    change D.src b y * U.B.chi k y + s * (D.w y * U.B.chi k y) = _
    rw [(U.B.chi_der k y).fderiv,smul_apply,smul_eq_mul,D.phase_lift]
    unfold s src
    ring
  change I.cx a = I.cx c * U.B.phase (-k) b
  rw [U.B.phase_neg,neg_apply,mul_neg,mul_comm (I.cx c)]
  exact eq_neg_of_add_eq_zero_left he

private def mass (y : HSpace A.N) := I.W U.B D.dw.continuous y

private lemma mass_sm : ContDiff ℝ ∞ (D.mass I) := I.W_smooth U D.dw D.sw

private lemma mass_der (b y : HSpace A.N) :
    fderiv ℝ (D.mass I) y b = I.W U.B (D.dd b).continuous y := by
  change fderiv ℝ (U.B.synthesis (I.density U.B D.dw.continuous)) y b = _
  rw [U.B.synth_der (I.rapid_density U D.dw D.sw)]
  unfold Mean.W TFrame.synthesis
  apply tsum_congr
  intro k
  rw [D.spectral_div]

private lemma mass_eqn (b : HSpace A.N) {y} (hy : y ∈ A.X) (ho : D.β y = 1) :
    fderiv ℝ (D.mass I) y b = D.src b y * D.mass I y := by
  rw [D.mass_der]
  have h := I.W_cross U D.dw D.sw (D.dd b) (D.sd b) y hy
  rw [show D.w y = 1 by simp [w,ho],one_mul] at h
  exact h

end Localizer
end Review06.Kahler
end


-- DensityMaximum
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}


private lemma zero_around {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {z : E} {f : E → ℂ} (df : ContDiff ℝ ∞ f) (hz : f z = 0)
    {M : ℝ} (hm : 0 < M) (b : ∀ᶠ y in 𝓝 z, ‖fderiv ℝ f y‖ ≤ M*‖f y‖) :
    ∀ᶠ y in 𝓝 z, f y = 0 := by
  have he : ∀ᶠ y in 𝓝 z, M * ‖y-z‖ < 1 := by
    have h : Continuous (fun y => M * ‖y-z‖) :=
      continuous_const.mul (continuous_id.sub continuous_const).norm
    exact h.continuousAt.eventually (gt_mem_nhds (by simp))
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (show {y | ‖fderiv ℝ f y‖ ≤ M * ‖f y‖ ∧ M * ‖y-z‖ < 1} ∈ 𝓝 z from b.and he)
  have hz' : z ∈ Metric.closedBall z r := Metric.mem_closedBall_self hr.le
  obtain ⟨p,hp,hmax⟩ := (isCompact_closedBall z r).exists_isMaxOn ⟨z,hz'⟩
    df.continuous.norm.continuousOn
  have H := (convex_closedBall z r).norm_image_sub_le_of_norm_fderiv_le
    (𝕜:=ℝ) (f:=f) (C:=M*‖f p‖)
    (fun y _ => df.differentiable (by simp) y)
    (fun y hy => (hb hy).1.trans (mul_le_mul_of_nonneg_left (hmax hy) hm.le)) hz' hp
  rw [hz,sub_zero,mul_right_comm] at H
  have he : ‖f p‖ = 0 := by
    by_contra hn
    exact not_lt.mpr H (mul_lt_of_lt_one_left (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn))
      (hb hp).2)
  filter_upwards [Metric.closedBall_mem_nhds z hr] with y hy
  exact norm_eq_zero.mp (le_antisymm ((hmax hy).trans_eq he) (norm_nonneg _))

end Review06.Kahler
end


-- DensityPropagation
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A} {x : HSpace A.N}

namespace Localizer
variable {U : Patch R x} (D : Localizer U) (I : Mean R)

private def gamma (y : HSpace A.N) : HSpace A.N →L[ℝ] ℂ :=
  ∑ i, (metricL (unitVector A.N i)).smulRight (D.src (unitVector A.N i) y)

private lemma gamma_cont : Continuous D.gamma := by
  apply continuous_finsetSum
  intro i _
  exact (ContinuousLinearMap.smulRightL ℝ (HSpace A.N) ℂ
    (metricL (unitVector A.N i))).continuous.comp (D.dd _).continuous

private lemma mass_system {y} (hy : y ∈ A.X) (ho : D.β y = 1) :
    fderiv ℝ (D.mass I) y = D.mass I y • D.gamma y := by
  ext1 v
  conv => lhs; rw [← unit_sum v]
  rw [map_sum,smul_apply,gamma,sum_apply,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,D.mass_eqn I _ hy ho,ContinuousLinearMap.smulRight_apply,metricL_val,
    smul_comm (D.mass I y),smul_eq_mul,mul_comm]

private lemma propagate (hx : x ∈ A.X) (h : D.mass I x = 0) :
    ∀ᶠ y in 𝓝 x, y ∈ A.X → D.mass I y = 0 := by
  let f := D.mass I ∘ R.f
  let C := fun y => ‖D.gamma (R.f y)‖ * ‖fderiv ℝ R.f y‖
  have dr : ContDiff ℝ ∞ (fderiv ℝ R.f) := R.sm.fderiv_right (by simp)
  have dc : Continuous C :=
    (D.gamma_cont.comp R.sm.continuous).norm.mul
      dr.continuous.norm
  have hp : 0 < C x + 1 := add_pos_of_nonneg_of_pos
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) one_pos
  have hr : Tendsto R.f (𝓝 x) (𝓝 x) := by
    simpa only [R.fixed x hx] using (R.sm.continuous.tendsto x)
  have hb : ∀ᶠ y in 𝓝 x, ‖fderiv ℝ f y‖ ≤ (C x + 1) * ‖f y‖ := by
    filter_upwards [R.into x hx,hr.eventually D.one,dc.continuousAt.eventually
      (gt_mem_nhds (show C x < C x + 1 by linarith))] with y hy ho hc
    rw [show fderiv ℝ f y =
        (fderiv ℝ (D.mass I) (R.f y)).comp (fderiv ℝ R.f y) from
      fderiv_comp y ((D.mass_sm I).differentiable (by simp) _)
        (R.sm.differentiable (by simp) _),D.mass_system I hy ho]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [norm_smul,mul_assoc,mul_comm ‖D.mass I (R.f y)‖]
    exact mul_le_mul_of_nonneg_right hc.le (norm_nonneg _)
  have hf : f x = 0 := by rw [show f x = D.mass I (R.f x) from rfl,R.fixed x hx,h]
  filter_upwards [zero_around ((D.mass_sm I).comp R.sm) hf hp hb] with y hy
  intro hy'
  simpa only [Function.comp_apply,R.fixed _ hy'] using hy

end Localizer
end Review06.Kahler
end


-- TrigPositive
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

variable {X Γ : Type} [TopologicalSpace X] [CompactSpace X] [AddCommGroup Γ]
open scoped Pointwise ComplexConjugate

namespace Trig
variable (E : Trig X Γ)

private lemma positive_pair (L : C(X,ℂ) →L[ℂ] ℂ) {a : Γ → ℂ} (ha : Summable a)
    (e : ∀ k, L (E.term k) = a k) (h : ∀ k, a (-k) = conj (a k)) (ho : a 0 ≠ 0) :
    0 < (L (E.synth a)).re := by
  let t := fun k => a k • E.term (-k)
  let M := Complex.reCLM.comp (L.restrictScalars ℝ)
  have he (k) : M (t k) = ‖a k‖^2 := by
    change (L (a k • E.term (-k))).re = _
    rw [map_smul,smul_eq_mul,e,h,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have hs : Summable (fun k => M (t k)) := (E.terms_sum ha).mapL M
  change 0 < M (∑' k, t k)
  rw [M.map_tsum (E.terms_sum ha)]
  exact hs.tsum_pos (fun k => (he k).symm ▸ _root_.sq_nonneg _) 0
    (by rw [he]; exact pow_pos (norm_pos_iff.mpr ho) _)

end Trig
end Review06.Kahler
end


-- RealDensity
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A} {x : HSpace A.N}

open scoped ComplexConjugate
namespace Mean
variable (I : Mean R)

private lemma cx_conj {f g : HSpace A.N → ℂ} {hf : Continuous f} {hg : Continuous g}
    (h : ∀ y ∈ A.X, f y = conj (g y)) : I.cx hf = conj (I.cx hg) := by
  apply Complex.ext
  · rw [cx_re,Complex.conj_re,cx_re]
    apply congrArg I.L
    apply ContinuousMap.ext
    intro y
    change (f y).re = (g y).re
    rw [h y y.property,Complex.conj_re]
  · rw [cx_im,Complex.conj_im,cx_im,← map_neg]
    apply congrArg I.L
    apply ContinuousMap.ext
    intro y
    change (f y).im = -(g y).im
    rw [h y y.property,Complex.conj_im]

private lemma density_conj (B : TFrame R x) {β : HSpace A.N → ℝ} (dβ : ContDiff ℝ ∞ β)
    (k : Fin B.m → ℤ) :
    I.density B (cReal_smooth dβ).continuous (-k) =
      conj (I.density B (cReal_smooth dβ).continuous k) := by
  apply I.cx_conj
  intro y _
  simp only [Pi.mul_apply,B.chi_neg,map_mul,Complex.conj_ofReal]

private lemma density_nonzero (B : TFrame R x) {β : HSpace A.N → ℝ} (dβ : ContDiff ℝ ∞ β)
    (nn : ∀ y, 0 ≤ β y) (hx : x ∈ A.X) (ho : β x = 1) :
    I.density B (cReal_smooth dβ).continuous 0 ≠ 0 := by
  intro hz
  have h : I.L (restrictX (A:=A) dβ.continuous) = 0 := by
    refine Eq.trans (congrArg I.L ?_) (congrArg Complex.re hz)
    apply ContinuousMap.ext
    intro y
    change β y = ((β y : ℂ) * B.chi 0 y).re
    rw [B.chi_zero,mul_one,Complex.ofReal_re]
  exact zero_ne_one ((I.strict dβ.continuous (fun y _ => nn y) h x hx).symm.trans ho)

end Mean
end Review06.Kahler
end


-- DensityNonzero
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A} {x : HSpace A.N}

namespace Mean
variable (I : Mean R)

private lemma density_nonlocal (U : Patch R x) {β : HSpace A.N → ℝ} (dβ : ContDiff ℝ ∞ β)
    (nn : ∀ y, 0 ≤ β y) (hx : x ∈ A.X) (ho : β x = 1) (s : tsupport β ⊆ U.K) :
    ∃ y ∈ A.X, β y ≠ 0 ∧ I.W U.B (cReal_smooth dβ).continuous y ≠ 0 := by
  let : CompactSpace (baseK A U.K) := base_compact A U.closed
  let w := fun z => (β z : ℂ)
  have dw : ContDiff ℝ ∞ w := cReal_smooth dβ
  have sw : OnK U.K w := by
    intro z hz
    simp [w,image_eq_zero_of_notMem_tsupport (mt (@s z) hz)]
  obtain ⟨L,hL⟩ := I.mean_cut dw.continuous sw
  let E := U.B.trig U.sep
  let a := I.density U.B dw.continuous
  have ha : Summable a := (I.rapid_density U dw sw).summable
  have hp := E.positive_pair L ha (fun k => hL (U.B.chi_smooth k).continuous) (I.density_conj U.B dβ)
    (I.density_nonzero U.B dβ nn hx ho)
  by_contra! h
  have hh : E.synth a = cutK (A:=A) U.K (U.B.synth_cont ha) := by
    apply ContinuousMap.ext
    intro y
    rw [E.synth_val ha]
    rfl
  rw [hh,hL] at hp
  have he : I.cx (dw.continuous.mul (U.B.synth_cont ha)) = 0 := by
    apply I.cx_zero
    intro y hy
    change (β y : ℂ) * I.W U.B (cReal_smooth dβ).continuous y = 0
    by_cases hn : β y = 0
    · simp [hn]
    rw [h y hy hn,mul_zero]
  rw [he,Complex.zero_re] at hp
  exact lt_irrefl _ hp

end Mean

namespace Localizer
variable {U : Patch R x} (D : Localizer U) (I : Mean R)

private lemma mass_nonzero (hx : x ∈ A.X) : D.mass I x ≠ 0 := by
  intro e
  have s : {y | y ∈ A.X → D.mass I y = 0} ∈ 𝓝 x := D.propagate I hx e
  have t : {y | D.β y = 1} ∈ 𝓝 x := D.one
  obtain ⟨g,dg,sg,ng,og⟩ := smooth_localizer (inter_mem (inter_mem U.mem s) t)
  have sw : OnK U.K (fun y => (g y : ℂ)) := by
    intro y hy
    have hs : y ∉ tsupport g := fun h => hy (sg h).1.1
    simp [image_eq_zero_of_notMem_tsupport hs]
  obtain ⟨y,hy,hn,hw⟩ := I.density_nonlocal U dg ng hx og.self_of_nhds (fun _ h => (sg h).1.1)
  have hm := sg (subset_tsupport g hn)
  have h := I.W_cross U D.dw D.sw (cReal_smooth dg) sw y hy
  have hw' : D.w y = 1 := by simp [w,show D.β y = 1 from hm.2]
  rw [hw',one_mul,show I.W U.B D.dw.continuous y = 0 from hm.1.2 hy,mul_zero] at h
  exact hw h

end Localizer
end Review06.Kahler
end


-- LocalPairing
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A} {x : HSpace A.N}

open scoped ComplexConjugate
namespace Localizer
variable {U : Patch R x} (D : Localizer U) (I : Mean R)
variable {a : Form A q} {F : Ω A q →ₗ[ℝ] ℝ}

private def localized (ha : Smooth a) (F : Ω A q →ₗ[ℝ] ℝ) :=
  U.B.coeff F (product_smooth D.dw ha)

private def extendVal (ha : Smooth a) (F : Ω A q →ₗ[ℝ] ℝ) :=
  U.B.synthesis (D.localized ha F)

private lemma sw_product (a : Form A q) : OnK U.K (product D.w a) := by
  intro y hy
  apply ContinuousAlternatingMap.ext
  intro v
  change D.w y • a y v = 0
  rw [D.sw y hy,zero_smul]

private lemma local_formula (ha : Smooth a) (b : UniformFunctional I (fun _ : Unit => F))
    (hf : Summable (D.localized ha F))
    {g : HSpace A.N → ℂ} (dg : ContDiff ℝ ∞ g) :
    testValue F (product_smooth D.dw ha) (dg.mul (D.mass_sm I)) =
      I.cx (D.dw.continuous.mul (dg.continuous.mul (U.B.synth_cont hf))) := by
  let : CompactSpace (baseK A U.K) := base_compact A U.closed
  obtain ⟨L,hL⟩ := form_cut b (product_smooth D.dw ha) (D.sw_product a)
  obtain ⟨M,hM⟩ := I.mean_cut D.dw.continuous D.sw
  have hs := (I.rapid_density U D.dw D.sw).summable
  have H := U.B.trig_cross U.sep L M hf hs
    (fun k => hL (U.B.chi_smooth k)) (fun k => hM (U.B.chi_smooth k).continuous) dg.continuous
  rw [← hL,← hM]
  exact H

private def amp (y : HSpace A.N) := D.β y * Complex.normSq (D.mass I y)

private lemma amp_sm : ContDiff ℝ ∞ (D.amp I) := by
  have h := D.mass_sm I
  have hc : ContDiff ℝ ∞ (fun y => conj (D.mass I y)) := Complex.conjCLE.contDiff.comp h
  have hr : ContDiff ℝ ∞ (fun y => Complex.normSq (D.mass I y)) := by
    have e : (fun y => Complex.normSq (D.mass I y)) =
        fun y => (D.mass I y * conj (D.mass I y)).re := by
      funext y
      rw [Complex.mul_conj,Complex.ofReal_re]
    rw [e]
    exact Complex.reCLM.contDiff.comp (h.mul hc)
  exact D.sm.mul hr

private lemma amp_nn (y : HSpace A.N) : 0 ≤ D.amp I y :=
  mul_nonneg (D.nn _) (Complex.normSq_nonneg _)

private lemma amp_pos (hx : x ∈ A.X) : 0 < D.amp I x := by
  rw [amp,D.one.self_of_nhds,one_mul,Complex.normSq_eq_norm_sq]
  exact pow_pos (norm_pos_iff.mpr (D.mass_nonzero I hx)) _

private def scalarRep (ha : Smooth a) (F : Ω A q →ₗ[ℝ] ℝ) (y : HSpace A.N) :=
  D.β y * (conj (D.mass I y) * D.extendVal ha F y).re

private lemma rep_sm (ha : Smooth a) (h : U.B.Rapid (D.localized ha F)) :
    ContDiff ℝ ∞ (D.scalarRep I ha F) := by
  have hc : ContDiff ℝ ∞ (fun y => conj (D.mass I y)) :=
    Complex.conjCLE.contDiff.comp (D.mass_sm I)
  exact D.sm.mul (Complex.reCLM.contDiff.comp (hc.mul (U.B.synth_smooth h)))

end Localizer
end Review06.Kahler
end


-- RealPairingFormula
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A} {x : HSpace A.N}

open scoped ComplexConjugate
namespace Localizer
variable {U : Patch R x} (D : Localizer U) (I : Mean R)
variable {a : Form A q} {F : Ω A q →ₗ[ℝ] ℝ}

private lemma pair_left (c z : ℂ) (r s : ℝ) :
    (((r:ℂ) * conj z * z) * ((s:ℂ) * c)) =
      (r * (s * Complex.normSq z)) • c := by
  rw [mul_assoc (r:ℂ),show conj z * z = (Complex.normSq z : ℂ) by
    rw [mul_comm,Complex.mul_conj],Complex.real_smul]
  push_cast
  ring

private lemma pair_right (c z : ℂ) (r s : ℝ) :
    ((s:ℂ) * (((r:ℂ) * conj z) * c)).re = r * (s * (conj z * c).re) := by
  rw [mul_assoc (r:ℂ),Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

private lemma scalarFormula (ha : Smooth a) (b : UniformFunctional I (fun _ : Unit => F))
    (hf : U.B.Rapid (D.localized ha F))
    {r : HSpace A.N → ℝ} (dr : ContDiff ℝ ∞ r) :
    F (mark A ((dr.mul (D.amp_sm I)).smul ha : Smooth ((r * D.amp I) • a))) =
      I.L (restrictX (A:=A) (dr.mul (D.rep_sm I ha hf)).continuous) := by
  have dc : ContDiff ℝ ∞ (fun y => conj (D.mass I y)) :=
    Complex.conjCLE.contDiff.comp (D.mass_sm I)
  have H := congrArg Complex.re (D.local_formula I ha b hf.summable ((cReal_smooth dr).mul dc))
  rw [testValue_re,Mean.cx_re] at H
  refine Eq.trans (congrArg F ?_) (H.trans (congrArg I.L ?_))
  · apply mark_ext
    funext y
    apply ContinuousAlternatingMap.ext
    intro v
    exact (pair_left (a y v) (D.mass I y) (r y) (D.β y)).symm
  · apply ContinuousMap.ext
    intro y
    exact pair_right (D.extendVal ha F y) (D.mass I y) (r y) (D.β y)

end Localizer
end Review06.Kahler
end


-- AggregateForms
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A} {x : HSpace A.N}

private lemma mark_sum_eq {ι : Type} (S : Finset ι) {a : ι → Form A q} (da : ∀ i, Smooth (a i))
    {b : Form A q} (db : Smooth b) (h : ∀ y ∈ A.X, b y = ∑ i ∈ S, a i y) :
    mark A db = ∑ i ∈ S, mark A (da i) := by
  induction S using Finset.induction_on generalizing b with
  | empty =>
    rw [Finset.sum_empty,mark_zero]
    intro U g hg p hp w
    rw [EvalAt,h _ (hg.2.2 p hp).2,Finset.sum_empty]
    rfl
  | @insert i T hi ih =>
    let c := fun y => ∑ j ∈ T, a j y
    have dc : Smooth c := ContDiff.sum fun j _ => da j
    rw [Finset.sum_insert hi,← ih dc (fun _ _ => rfl),← mark_add,mark_eq]
    intro U g hg p hp w
    rw [EvalAt,EvalAt,h _ (hg.2.2 p hp).2,Finset.sum_insert hi]
    rfl

private lemma restrict_sum_eq {ι : Type} (S : Finset ι) {a : ι → HSpace A.N → ℝ}
    (da : ∀ i, Continuous (a i)) {b : HSpace A.N → ℝ} (db : Continuous b)
    (h : ∀ y ∈ A.X, b y = ∑ i ∈ S, a i y) :
    restrictX (A:=A) db = ∑ i ∈ S, restrictX (A:=A) (da i) := by
  apply ContinuousMap.ext
  intro y
  rw [ContinuousMap.sum_apply]
  exact h y y.property

private lemma invert_pos (A : Variety) {w : HSpace A.N → ℝ} (dw : ContDiff ℝ ∞ w)
    (h : ∀ y ∈ A.X, 0 < w y) :
    ∃ t : HSpace A.N → ℝ, ContDiff ℝ ∞ t ∧ ∀ y ∈ A.X, t y * w y = 1 := by
  obtain ⟨z,hz,hm⟩ := (compact_X A).exists_isMinOn A.smooth.2.1.nonempty dw.continuous.continuousOn
  have hp := h z hz
  refine ⟨fun y => -(w z)⁻¹ * safeInv ((w z)⁻¹ * w y),
    contDiff_const.mul (safeInv_smooth.comp (contDiff_const.mul dw)),?_⟩
  intro y hy
  have h1 : 1/2 ≤ (w z)⁻¹ * w y := by
    rw [le_inv_mul_iff₀ hp]
    exact (by linarith : w z * (1/2) ≤ w z).trans (hm hy)
  rw [mul_right_comm,neg_mul,safeInv_mul h1]

end Review06.Kahler
end


-- DensityAtlas
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A} {x : HSpace A.N}

private structure DensityAtlas (I : Mean R) where
  U : ∀ p : A.X, Patch R p.val
  D : ∀ p, Localizer (U p)
  S : Finset A.X
  η : HSpace A.N → ℝ
  smooth : ContDiff ℝ ∞ η
  total : ∀ y ∈ A.X, η y * ∑ p ∈ S, (D p).amp I y = 1

private lemma density_atlas (I : Mean R) : Nonempty (DensityAtlas I) := by
  let U := fun p : A.X => Classical.choice (patch_at R p.property)
  let D := fun p : A.X => Classical.choice (patch_cut (U p) p.property)
  let V := fun p : A.X => {y | 0 < (D p).amp I y}
  have hv : ∀ p, IsOpen (V p) := fun p => isOpen_lt continuous_const ((D p).amp_sm I).continuous
  have hc : A.X ⊆ ⋃ p, V p :=
    fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,(D ⟨y,hy⟩).amp_pos I hy⟩
  obtain ⟨S,hS⟩ := (compact_X A).elim_finite_subcover V hv hc
  let f := fun y => ∑ p ∈ S, (D p).amp I y
  have df : ContDiff ℝ ∞ f := ContDiff.sum fun p _ => (D p).amp_sm I
  have hf : ∀ y ∈ A.X, 0 < f y := by
    intro y hy
    obtain ⟨p,hp,he⟩ := mem_iUnion₂.mp (hS hy)
    exact Finset.sum_pos' (fun p _ => (D p).amp_nn I y) ⟨p,hp,he⟩
  obtain ⟨t,dt,ht⟩ := invert_pos A df hf
  exact ⟨⟨U,D,S,t,dt,ht⟩⟩

namespace DensityAtlas
variable {I : Mean R} (T : DensityAtlas I) {F : Ω A q →ₗ[ℝ] ℝ} {a : Form A q}

private def SmoothCoeffs (F : Ω A q →ₗ[ℝ] ℝ) : Prop :=
  ∀ (p : A.X) {a : Form A q} (ha : Smooth a), (T.U p).B.Rapid ((T.D p).localized ha F)

private lemma weakSmooth {p : ℕ} (hp : 0 < p) (b : UniformFunctional I (fun _ : Unit => F))
    {u : Ω A q} (hF : ∀ v, F ((fullLap R q ^ p) v) = I.ip u v) :
    T.SmoothCoeffs F :=
  fun z _ ha => (T.U z).weak_coeff I hp b hF (product_smooth (T.D z).dw ha)
    ((T.D z).sw_product _)

private lemma formSmooth (u : Ω A q) : T.SmoothCoeffs (I.dualForm u) :=
  fun z _ ha => (T.U z).smooth_coeff I u (product_smooth (T.D z).dw ha) ((T.D z).sw_product _)

private def repFn (ha : Smooth a) (F : Ω A q →ₗ[ℝ] ℝ) (y : HSpace A.N) :=
  T.η y * ∑ p ∈ T.S, (T.D p).scalarRep I ha F y

private lemma rep_sm (ha : Smooth a) (h : T.SmoothCoeffs F) :
    ContDiff ℝ ∞ (T.repFn ha F) :=
  T.smooth.mul (ContDiff.sum fun p _ => (T.D p).rep_sm I ha (h p ha))

end DensityAtlas
end Review06.Kahler
end


-- GlobalPairing
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A} {x : HSpace A.N}

namespace DensityAtlas
variable {I : Mean R} (T : DensityAtlas I) {F : Ω A q →ₗ[ℝ] ℝ} {a : Form A q}

private lemma rep_formula (ha : Smooth a) (b : UniformFunctional I (fun _ : Unit => F))
    (h : T.SmoothCoeffs F) {r : HSpace A.N → ℝ} (dr : ContDiff ℝ ∞ r) :
    F (mark A (dr.smul ha : Smooth (r • a))) =
      I.L (restrictX (A:=A) (dr.mul (T.rep_sm ha h)).continuous) := by
  let g := r * T.η
  have dg : ContDiff ℝ ∞ g := dr.mul T.smooth
  let t := fun p => (g * (T.D p).amp I) • a
  have dt : ∀ p, Smooth (t p) := fun p => (dg.mul ((T.D p).amp_sm I)).smul ha
  let f := fun p => g * (T.D p).scalarRep I ha F
  have df : ∀ p, Continuous (f p) := fun p =>
    (dg.mul ((T.D p).rep_sm I ha (h p ha))).continuous
  have hl (y) (hy : y ∈ A.X) : (r • a) y = ∑ p ∈ T.S, t p y := by
    change r y • a y = ∑ p ∈ T.S, ((r y * T.η y) * (T.D p).amp I y) • a y
    rw [← Finset.sum_smul,← Finset.mul_sum,mul_assoc,T.total y hy,mul_one]
  have hr (y) (_ : y ∈ A.X) : (r * T.repFn ha F) y = ∑ p ∈ T.S, f p y := by
    simp only [f,g,repFn,Pi.mul_apply,← Finset.mul_sum,mul_assoc]
  rw [mark_sum_eq T.S dt _ hl,map_sum,restrict_sum_eq T.S df _ hr,map_sum]
  exact Finset.sum_congr rfl fun p _ => (T.D p).scalarFormula I ha b (h p ha) dg

end DensityAtlas
end Review06.Kahler
end


-- TensorBasis
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A} {x : HSpace A.N}

private abbrev WordHilb (n q : ℕ) := EuclideanSpace ℂ (Fin q → Index n)

private def tensorCoords (n q : ℕ) : AtForm n q →ₗ[ℝ] WordHilb n q where
  toFun a := WithLp.toLp 2 (fun w => a (fun i => unitVector n (w i)))
  map_add' a b := by rfl
  map_smul' t a := by rfl

private lemma tensor_inj (n q : ℕ) : Function.Injective (tensorCoords n q) := by
  intro a b h
  apply sub_eq_zero.mp
  apply unit_test
  intro w
  change tensorCoords n q (a-b) w = 0
  rw [map_sub,h,sub_self]
  rfl

private lemma tensor_inner (a b : AtForm n q) :
    ⟪tensorCoords n q a,tensorCoords n q b⟫ = rawDot a b := by
  rw [PiLp.inner_apply]
  rfl

private lemma tensor_basis (n q : ℕ) :
    ∃ (m : ℕ) (c : Fin m → AtForm n q), ∀ v : AtForm n q, ∑ i, rawDot (c i) v • c i = v := by
  let T := LinearEquiv.ofInjective (tensorCoords n q) (tensor_inj n q)
  let B := stdOrthonormalBasis ℝ (LinearMap.range (tensorCoords n q))
  refine ⟨_, fun i => T.symm (B i),?_⟩
  intro v
  apply T.injective
  rw [map_sum]
  refine Eq.trans ?_ (B.sum_repr (T v))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,LinearEquiv.apply_symm_apply,OrthonormalBasis.repr_apply_apply,← tensor_inner]
  change ⟪T (T.symm (B i)),T v⟫ • B i = _
  rw [LinearEquiv.apply_symm_apply]

private def frozen (A : Variety) (c : AtForm A.N q) : Form A q := fun _ => c

private lemma frozen_sm (A : Variety) (c : AtForm A.N q) : Smooth (frozen A c) := contDiff_const

private def tensorPart (R : Ret A) (c : AtForm A.N q) (a : Form A q) (y : HSpace A.N) :=
  rawDot c (plane R a y)

private lemma tensorPart_sm (R : Ret A) (c : AtForm A.N q) {a : Form A q} (da : Smooth a) :
    ContDiff ℝ ∞ (tensorPart R c a) := by
  unfold tensorPart rawDot evaluate2
  apply ContDiff.sum
  intro w _
  let v := fun _ : HSpace A.N => fun i => unitVector A.N (w i)
  exact (contDiff_const.inner ℝ (eval_smooth (v:=v) (plane_smooth R da) (fun _ => contDiff_const)))

end Review06.Kahler
end


-- ReconstructForms
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A} {x : HSpace A.N}

private def compForm (A : Variety) (c : AtForm A.N q) {f : HSpace A.N → ℝ} (df : ContDiff ℝ ∞ f) :=
  mark A (df.smul (frozen_sm A c) : Smooth (f • frozen A c))

private lemma comp_expansion (R : Ret A) {m : ℕ} {c : Fin m → AtForm A.N q}
    (hc : ∀ v, ∑ i, rawDot (c i) v • c i = v) {a : Form A q} (ha : Smooth a) :
    mark A ha = ∑ i, compForm A (c i) (tensorPart_sm R (c i) ha) := by
  have he := (mark_eq (plane_smooth R ha) ha).mpr (plane_agree R a)
  rw [← he]
  apply mark_sum_eq Finset.univ
    (a:=fun i => tensorPart R (c i) a • frozen A (c i))
    (fun i => (tensorPart_sm R (c i) ha).smul (frozen_sm A (c i)))
  exact fun y _ => (hc (plane R a y)).symm

namespace Mean
variable (I : Mean R)

private lemma tensor_ip (c : AtForm A.N q) {f : HSpace A.N → ℝ} (df : ContDiff ℝ ∞ f)
    {a : Form A q} (ha : Smooth a) :
    I.ip ((weight q)⁻¹ • compForm A c df) (mark A ha) =
      I.L (restrictX (A:=A) ((tensorPart_sm R c ha).mul df).continuous) := by
  rw [I.ip_smul,compForm,I.ip_mark,pairRep,inv_mul_cancel_left₀ (weight_pos q).ne']
  apply congrArg I.L
  apply ContinuousMap.ext
  intro y
  change rawDot (plane R (f • frozen A c) y) (plane R a y) = rawDot c (plane R a y) * f y
  rw [dot_plane R y.property,plane_double R y.property,mul_comm]
  change rawDot (f y • c) (plane R a y) = _
  unfold rawDot evaluate2
  simp only [ContinuousAlternatingMap.smul_apply,real_inner_smul_left,Finset.mul_sum]

private lemma ip_sum {ι : Type} (S : Finset ι) (v : ι → Ω A q) (u : Ω A q) :
    I.ip (∑ i ∈ S, v i) u = ∑ i ∈ S, I.ip (v i) u := by
  rw [I.ip_symm]
  exact (map_sum (I.dualForm u) v S).trans (Finset.sum_congr rfl fun i _ => I.ip_symm u _)

end Mean

namespace DensityAtlas
variable {I : Mean R} (T : DensityAtlas I) {F : Ω A q →ₗ[ℝ] ℝ}

private def reconstructed {m : ℕ} (c : Fin m → AtForm A.N q) (h : T.SmoothCoeffs F) : Ω A q :=
  ∑ i, (Mean.weight q)⁻¹ • compForm A (c i) (T.rep_sm (frozen_sm A (c i)) h)

private lemma reconstructed_spec {m : ℕ} {c : Fin m → AtForm A.N q}
    (hc : ∀ v, ∑ i, rawDot (c i) v • c i = v)
    (b : UniformFunctional I (fun _ : Unit => F)) (h : T.SmoothCoeffs F) (u : Ω A q) :
    F u = I.ip (T.reconstructed c h) u := by
  obtain ⟨a,ha,rfl⟩ := exists_mark u
  conv => lhs; rw [comp_expansion R hc ha,map_sum]
  rw [reconstructed,I.ip_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [I.tensor_ip]
  exact T.rep_formula (frozen_sm A (c i)) b h (tensorPart_sm R (c i) ha)

end DensityAtlas
end Review06.Kahler
end


-- PowerRegularity
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A} {x : HSpace A.N}

namespace Mean
variable (I : Mean R)

private lemma power_regular (q : ℕ) {p : ℕ} (hp : 0 < p) : I.PowerRegular q p := by
  intro F bd u hF
  obtain ⟨M,hm⟩ := bd
  have b : UniformFunctional I (fun _ : Unit => F) :=
    ⟨|M|,abs_nonneg _,fun _ v => (hm v).trans
      (mul_le_mul_of_nonneg_right (le_abs_self M) (I.l2_nonneg v))⟩
  obtain ⟨T⟩ := density_atlas I
  obtain ⟨m,c,hc⟩ := tensor_basis A.N q
  have h := T.weakSmooth hp b hF
  exact ⟨T.reconstructed c h,T.reconstructed_spec hc b h⟩

private lemma ip_ext {u v : Ω A q} (h : ∀ w, I.ip u w = I.ip v w) : u = v := by
  apply sub_eq_zero.mp
  apply I.ip_zero
  have t := h (u-v)
  rw [I.ip_symm, I.ip_symm v] at t
  exact (map_sub (I.dualForm (u-v)) u v).trans (sub_eq_zero.mpr t)

end Mean

namespace DensityAtlas
variable {I : Mean R} (T : DensityAtlas I)
private lemma reconstructed_dual {m : ℕ} {c : Fin m → AtForm A.N q}
    (hc : ∀ v, ∑ i, rawDot (c i) v • c i = v) (u : Ω A q) :
    u = T.reconstructed c (T.formSmooth u) :=
  I.ip_ext (T.reconstructed_spec hc (I.one_bounded u) (T.formSmooth u))
end DensityAtlas
end Review06.Kahler
end


-- CompactSeries
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}


private def Confined {ι E : Type} [TopologicalSpace E] (f : ι → E) : Prop :=
  ∃ K : Set E, IsCompact K ∧ ∀ i, f i ∈ K

namespace Confined
variable {ι E F : Type} [TopologicalSpace E] [TopologicalSpace F]
variable {f : ι → E} {g : ι → F}

private lemma map (h : Confined f) {u : E → F} (hu : Continuous u) :
    Confined (fun i => u (f i)) := by
  obtain ⟨K,hk,h⟩ := h
  exact ⟨u '' K,hk.image hu,fun i => ⟨f i,h i,rfl⟩⟩

private lemma congr (h : Confined f) {v : ι → E} (e : ∀ i, f i = v i) : Confined v := by
  rwa [← funext e]

private lemma pi {J : Type} {V : J → Type} [∀ j, TopologicalSpace (V j)]
    {v : ι → ∀ j, V j} (h : ∀ j, Confined (fun i => v i j)) : Confined v := by
  choose K hK hv using h
  exact ⟨Set.pi Set.univ K,isCompact_univ_pi hK,fun i j _ => hv j i⟩

private lemma finite_sum {J : Type} [AddCommMonoid E] [ContinuousAdd E] (s : Finset J)
    {v : ι → J → E} (h : ∀ j, Confined (fun i => v i j)) :
    Confined (fun i => ∑ j ∈ s, v i j) :=
  (Confined.pi (v:=v) h).map
    (u:=fun w : J → E => ∑ j ∈ s, w j) (continuous_finsetSum _ fun j _ => continuous_apply j)

private lemma series {J G : Type} [NormedAddCommGroup G] [CompleteSpace G] [NormedSpace ℂ G]
    {a : ι → J → ℂ} {u : J → ℝ} (hu : Summable u) (ha : ∀ i j, ‖a i j‖ ≤ u j)
    (v : J → G) (hv : ∀ j, ‖v j‖ ≤ 1) :
    Confined (fun i => ∑' j, a i j • v j) := by
  let K := Set.pi (Set.univ : Set J) fun j => Metric.closedBall (0:ℂ) (u j)
  have hk : IsCompact K := isCompact_univ_pi fun j => isCompact_closedBall _ _
  let L := fun x : K => ∑' j, x.val j • v j
  have hL : Continuous L := by
    apply continuous_tsum (u:=u) (f:=fun j (x : K) => x.val j • v j)
      (fun j => ((continuous_apply j).comp continuous_subtype_val).smul continuous_const) hu
    intro j x
    have hj := x.property j (Set.mem_univ _)
    rw [Metric.mem_closedBall,dist_zero_right] at hj
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hv j)).trans hj
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have hK (i) : a i ∈ K := by
    intro j _
    rw [Metric.mem_closedBall,dist_zero_right]
    exact ha i j
  exact ⟨Set.range L,isCompact_range hL,fun i => ⟨⟨a i,hK i⟩,rfl⟩⟩

end Confined
end Review06.Kahler
end


-- CompactRepresentation
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A} {x : HSpace A.N}

variable {ι : Type}
namespace TFrame
variable (B : TFrame R x)

private lemma confined_synth {a : ι → (Fin B.m → ℤ) → ℂ} (ha : Majorized a) :
    Confined (fun i => restrictC A (B.synth_cont (ha.summable i))) := by
  let v := fun k => restrictC A (B.chi_smooth (-k)).continuous
  have hv : ∀ k, ‖v k‖ ≤ 1 :=
    fun k => (ContinuousMap.norm_le _ zero_le_one).mpr (fun y => (B.chi_norm _ _).le)
  obtain ⟨C,hC,b⟩ := ha
  have hu := (weight_sum B.m).mul_left C
  refine (Confined.series hu b v hv).congr ?_
  intro i
  have hs : Summable (fun k => a i k • v k) := by
    apply hu.of_norm_bounded
    intro k
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hv k)).trans (b i k)
  apply ContinuousMap.ext
  intro y
  rw [← ContinuousMap.tsum_apply hs]
  rfl

end TFrame

namespace Localizer
variable {U : Patch R x} (D : Localizer U) (I : Mean R)
variable {s : ι → Ω A q} {a : Form A q} {p : ℕ}

private lemma confined_scalar (hp : Module.finrank ℝ (Hilb A.N) ≤ p)
    (hs : ∀ i, I.l2 (s i) ≤ 1) (hl : ∀ i, I.l2 ((fullLap R q ^ p) (s i)) ≤ 1)
    (ha : Smooth a) (hr : ∀ i, U.B.Rapid (D.localized ha (I.dualForm (s i)))) :
    Confined (fun i => restrictX (A:=A) (D.rep_sm I ha (hr i)).continuous) := by
  have hm : TFrame.Majorized (fun i => D.localized ha (I.dualForm (s i))) :=
    U.graph_coeff I (U.B.dim.trans hp) hs hl (product_smooth D.dw ha) (D.sw_product a)
  let c := star (restrictC A (D.mass_sm I).continuous)
  let r : C(ℂ,ℝ) := ⟨Complex.re,Complex.continuous_re⟩
  let g := restrictX (A:=A) D.sm.continuous
  have h : Continuous (fun f : C(A.X,ℂ) => g * r.comp (c * f)) :=
    continuous_const.mul ((ContinuousMap.continuous_postcomp r).comp (continuous_const.mul continuous_id))
  exact (U.B.confined_synth hm).map h

end Localizer

namespace DensityAtlas
variable {I : Mean R} (T : DensityAtlas I)
variable {s : ι → Ω A q} {a : Form A q} {p : ℕ}

private lemma confined_rep (hp : Module.finrank ℝ (Hilb A.N) ≤ p)
    (hs : ∀ i, I.l2 (s i) ≤ 1) (hl : ∀ i, I.l2 ((fullLap R q ^ p) (s i)) ≤ 1)
    (ha : Smooth a) :
    Confined (fun i => restrictX (A:=A) (T.rep_sm ha (T.formSmooth (s i))).continuous) := by
  let u := fun i z => restrictX (A:=A)
    ((T.D z).rep_sm I ha (T.formSmooth (s i) z ha)).continuous
  have hu : ∀ z, Confined (fun i => u i z) :=
    fun z => (T.D z).confined_scalar I hp hs hl ha (fun i => T.formSmooth (s i) z ha)
  have h : Continuous (fun f : C(A.X,ℝ) => restrictX (A:=A) T.smooth.continuous * f) :=
    continuous_const.mul continuous_id
  refine ((Confined.finite_sum T.S (v:=u) hu).map h).congr ?_
  intro i
  apply ContinuousMap.ext
  intro y
  rw [ContinuousMap.mul_apply,ContinuousMap.sum_apply]
  rfl

end DensityAtlas
end Review06.Kahler
end


-- RepresentationNorm
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A} {x : HSpace A.N}

namespace Mean
variable (I : Mean R)

private lemma l2_fsum {m : ℕ} (u : Fin m → Ω A q) :
    I.l2 (∑ i, u i) ≤ ∑ i, I.l2 (u i) := by
  let h := I.structureL2 q
  let _ : NormedAddCommGroup (Ω A q) := h.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (Ω A q) := InnerProductSpace.ofCore h.toCore
  exact norm_sum_le Finset.univ u

private lemma l2_smul (c : ℝ) (u : Ω A q) :
    I.l2 (c • u) = ‖c‖ * I.l2 u := by
  let h := I.structureL2 q
  let _ : NormedAddCommGroup (Ω A q) := h.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ (Ω A q) := InnerProductSpace.ofCore h.toCore
  exact norm_smul c u

private lemma l2_comp (c : AtForm A.N q) {f g : HSpace A.N → ℝ} (df : ContDiff ℝ ∞ f)
    (dg : ContDiff ℝ ∞ g) {r : ℝ} (hr : 0 ≤ r) (h : ∀ y ∈ A.X, ‖f y - g y‖ ≤ r) :
    I.l2 (compForm A c df - compForm A c dg) ≤ r * I.l2 (mark A (frozen_sm A c)) := by
  have he : compForm A c df - compForm A c dg =
      mark A (product_smooth (cReal_smooth (df.sub dg)) (frozen_sm A c)) := by
    unfold compForm
    rw [← mark_sub]
    apply mark_ext
    funext y
    apply ContinuousAlternatingMap.ext
    intro w
    change f y • c w - g y • c w = ((f y-g y:ℝ) : ℂ) • c w
    rw [← sub_smul,Complex.real_smul,smul_eq_mul]
  rw [he]
  apply I.l2_product (cReal_smooth (df.sub dg)) (frozen_sm A c) (K:=Set.univ) (fun y hy => False.elim (hy trivial)) hr
  intro y hy
  simpa only [Complex.norm_real,Pi.sub_apply] using h y hy.1

end Mean

namespace DensityAtlas
variable {I : Mean R} (T : DensityAtlas I)
variable {m : ℕ} (c : Fin m → AtForm A.N q)

private def imageFn (u : Ω A q) (i : Fin m) :=
  restrictX (A:=A) (T.rep_sm (frozen_sm A (c i)) (T.formSmooth u)).continuous

private def scale (I : Mean R) (c : Fin m → AtForm A.N q) :=
  ∑ i, ‖(Mean.weight q)⁻¹‖ * I.l2 (mark A (frozen_sm A (c i)))

private lemma reconstruction_lip (hc : ∀ v, ∑ i, rawDot (c i) v • c i = v) (u v : Ω A q) :
    I.l2 (u-v) ≤ scale I c * ‖T.imageFn c u - T.imageFn c v‖ := by
  conv => lhs; rw [T.reconstructed_dual hc u,T.reconstructed_dual hc v]
  rw [reconstructed,reconstructed,← Finset.sum_sub_distrib,scale,Finset.sum_mul]
  refine (I.l2_fsum _).trans (Finset.sum_le_sum ?_)
  intro i _
  have sm (t : ℝ) (a b : Ω A q) : t • a - t • b = t • (a-b) := (smul_sub t a b).symm
  rw [sm,I.l2_smul,mul_assoc,mul_comm (I.l2 _)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply I.l2_comp _ _ _ (norm_nonneg _)
  intro y hy
  let s := T.imageFn c u - T.imageFn c v
  exact ((s i).norm_coe_le_norm ⟨y,hy⟩).trans (norm_le_pi_norm s i)

end DensityAtlas
end Review06.Kahler
end


-- PowerCompactness
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A} {x : HSpace A.N}

namespace Mean
variable (I : Mean R)

private lemma power_compact (q : ℕ) {p : ℕ} (hp : Module.finrank ℝ (Hilb A.N) ≤ p) :
    I.PowerCompact q p := by
  intro s hs hl
  obtain ⟨T⟩ := density_atlas I
  obtain ⟨m,c,hc⟩ := tensor_basis A.N q
  let v := fun i => T.imageFn c (s i)
  have hv : Confined v :=
    Confined.pi fun j => T.confined_rep hp hs hl (frozen_sm A (c j))
  obtain ⟨K,hK,hvK⟩ := hv
  obtain ⟨a,_,φ,hφ,ht⟩ := hK.tendsto_subseq hvK
  refine ⟨φ,hφ,?_⟩
  intro ε hε
  let M := |DensityAtlas.scale I c| + 1
  have hm : 0 < M := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
  have he : DensityAtlas.scale I c ≤ M :=
    (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq (ε/M) (div_pos hε hm)
  refine ⟨N,fun i hi j hj => ?_⟩
  have e := hN i hi j hj
  rw [dist_eq_norm,lt_div_iff₀ hm,mul_comm _ M] at e
  exact lt_of_le_of_lt ((T.reconstruction_lip c hc _ _).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg _))) e

include I in
private lemma solve_exact (u : Ω A q) : ∃ b, lap (lower R) q (e b) = e u := by
  let p := Module.finrank ℝ (Hilb A.N)
  exact I.solve_power (p:=p) (I.power_compact q (Nat.le_succ p))
    (I.power_regular q (Nat.succ_pos p)) u

end Mean
end Review06.Kahler
end


-- MixedComplete
noncomputable section
namespace Review06.Kahler
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open scoped Classical BigOperators ContDiff Topology
variable {n d q : ℕ}

open Review06.Hyper Review06.Forms
open scoped RealInnerProductSpace
variable {A : Variety} {R : Ret A} {x : HSpace A.N}

private lemma exactPDE_unconditional (R : Ret A) : ExactPDE A R := by
  obtain ⟨I⟩ := has_mean R
  intro q a ha
  refine ⟨?_,unique_exact R ha⟩
  obtain ⟨v,hv⟩ := I.solve_exact (mark A ha)
  obtain ⟨b,hb,rfl⟩ := exists_mark v
  rw [e_mark,e_mark,delta_mark,mark_eq] at hv
  exact ⟨b,hb,hv⟩

end Review06.Kahler

end


-- CreationOperator
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

open ContinuousAlternatingMap

private def cr (l : HSpace n →L[ℝ] ℝ) (a : AtForm n p) : AtForm n (p+1) :=
  alternatizeUncurryFin (l.smulRight a)

private lemma cr_val (l : HSpace n →L[ℝ] ℝ) (a : AtForm n p) (v : Fin (p+1) → HSpace n) :
    cr l a v = ∑ i, (-1)^i.val • (l (v i) • a (i.removeNth v)) := by
  simp only [cr,alternatizeUncurryFin_apply,ContinuousLinearMap.smulRight_apply,ContinuousAlternatingMap.smul_apply]

private def crL (l : HSpace n →L[ℝ] ℝ) (p : ℕ) : AtForm n p →ₗ[ℝ] AtForm n (p+1) where
  toFun := cr l
  map_add' a b := by
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [cr_val,ContinuousAlternatingMap.add_apply,smul_add,Finset.sum_add_distrib]
  map_smul' t a := by
    apply ContinuousAlternatingMap.ext
    intro v
    rw [cr_val,RingHom.id_apply,ContinuousAlternatingMap.smul_apply,cr_val,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [ContinuousAlternatingMap.smul_apply,smul_comm (l _),smul_comm _ t]

private lemma cr_add (l : HSpace n →L[ℝ] ℝ) (a b : AtForm n p) :
    cr l (a+b) = cr l a + cr l b := (crL l p).map_add a b

private lemma cr_scale (l : HSpace n →L[ℝ] ℝ) (a : AtForm n p) (t : ℝ) :
    cr l (t • a) = t • cr l a := (crL l p).map_smul t a

private lemma cr_cscale (l : HSpace n →L[ℝ] ℝ) (a : AtForm n p) (t : ℂ) :
    cr l (t • a) = t • cr l a := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [cr_val,ContinuousAlternatingMap.smul_apply,cr_val,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [ContinuousAlternatingMap.smul_apply,smul_comm (l _),smul_comm _ t]

private lemma cr_lower_zero (l : HSpace n →L[ℝ] ℝ) (a : AtForm n 0) (v : HSpace n) :
    (cr l a).curryLeft v = l v • a := by
  apply ContinuousAlternatingMap.ext
  intro w
  change cr l a (Fin.cons v w) = _
  simp [cr_val]

private lemma cr_lower (l : HSpace n →L[ℝ] ℝ) (a : AtForm n (p+1)) (v : HSpace n) :
    (cr l a).curryLeft v = l v • a - cr l (a.curryLeft v) := by
  apply ContinuousAlternatingMap.ext
  intro w
  change cr l a (Fin.cons v w) = _
  simp only [cr_val,Fin.sum_univ_succ (n:=p+1),Fin.cons_zero,Fin.val_zero,pow_zero,one_smul,
    Fin.removeNth_zero,Fin.tail_cons,Fin.cons_succ,remove_cons,Fin.val_succ,pow_succ,mul_neg,mul_one,
    neg_smul,Finset.sum_neg_distrib,
    ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.smul_apply,sub_eq_add_neg]
  rfl

end Review06.Polar
end


-- CreationAnticommutator
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

open ContinuousAlternatingMap

private lemma curry_ext {a b : AtForm n (p+1)} (h : ∀ v, a.curryLeft v = b.curryLeft v) : a = b := by
  apply ContinuousAlternatingMap.ext
  intro w
  rw [← Fin.cons_self_tail w]
  exact congrArg (fun c => c (Fin.tail w)) (h (w 0))

private lemma cr_sub (l : HSpace n →L[ℝ] ℝ) (a b : AtForm n p) :
    cr l (a-b) = cr l a - cr l b := (crL l p).map_sub a b

private lemma cr_swap (l k : HSpace n →L[ℝ] ℝ) (a : AtForm n p) :
    cr l (cr k a) = - cr k (cr l a) := by
  induction p with
  | zero =>
    apply curry_ext
    intro v
    rw [cr_lower,cr_lower_zero,cr_scale]
    change _ = -((cr k (cr l a)).curryLeft v)
    rw [cr_lower,cr_lower_zero,cr_scale,neg_sub]
  | succ j ih =>
    apply curry_ext
    intro v
    change _ = -((cr k (cr l a)).curryLeft v)
    rw [cr_lower,cr_lower,cr_lower,cr_lower,cr_sub,cr_sub,cr_scale,cr_scale,
      ih (a.curryLeft v)]
    abel

private lemma cr_expand (a : AtForm n (p+1)) :
    ∑ j : Index n, cr (metricL (unitVector n j)) (a.curryLeft (unitVector n j)) =
      ((p+1:ℕ) : ℝ) • a := by
  apply ContinuousAlternatingMap.ext
  intro w
  rw [ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smul_apply]
  simp only [cr_val]
  rw [Finset.sum_comm]
  have h (i : Fin (p+1)) : ∑ j : Index n,
      (-1)^i.val • (metricL (unitVector n j) (w i) •
        (a.curryLeft (unitVector n j)) (i.removeNth w)) = a w := by
    rw [← Finset.smul_sum]
    let L := lead a (i.removeNth w)
    have e : ∑ j : Index n, metric (unitVector n j) (w i) • L (unitVector n j) = L (w i) := by
      rw [← show L (∑ j, metric (unitVector n j) (w i) • unitVector n j) = L (w i)
        from congrArg L (unit_sum _),_root_.map_sum]
      simp only [map_smul]
    change (-1)^i.val • (∑ j, metric (unitVector n j) (w i) • L (unitVector n j)) = a w
    rw [e]
    have hi : (-1)^i.val • a w = L (w i) := by
      have z := a.toAlternatingMap.neg_one_pow_smul_map_insertNth i (w i) (i.removeNth w)
      simpa [L,lead_val] using! z
    rw [← hi,smul_smul,← mul_pow]
    simp
  rw [Finset.sum_congr rfl (fun i _ => h i),Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Nat.cast_smul_eq_nsmul]

end Review06.Polar
end


-- WedgeDefinition
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}


private def insL (v : HSpace n) (p : ℕ) : AtForm n (p+1) →ₗ[ℝ] AtForm n p where
  toFun a := a.curryLeft v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def wed (b : AtForm n q) : ∀ p, AtForm n p →ₗ[ℝ] AtForm n (q+p)
  | 0 =>
    { toFun := fun a => a 0 • b
      map_add' := fun a a' => add_smul (a 0) (a' 0) b
      map_smul' := fun c a => smul_assoc c (a 0) b }
  | p+1 => ((p+1:ℕ) : ℝ)⁻¹ •
      ∑ j : Index n, (crL (metricL (unitVector n j)) (q+p)).comp
        ((wed b p).comp (insL (unitVector n j) p))

private def extProd (a : AtForm n p) (b : AtForm n q) := wed b p a

private lemma wed_zero (a : AtForm n 0) (b : AtForm n q) : wed b 0 a = a 0 • b := rfl

private lemma wed_succ (a : AtForm n (p+1)) (b : AtForm n q) :
    ((p+1:ℕ) : ℝ) • wed b (p+1) a = ∑ j : Index n,
      cr (metricL (unitVector n j)) (wed b p (a.curryLeft (unitVector n j))) := by
  rw [wed,LinearMap.smul_apply,smul_inv_smul₀ (by positivity : ((p+1:ℕ) : ℝ) ≠ 0),
    LinearMap.sum_apply]
  rfl

private lemma cr_basis (l : HSpace n →L[ℝ] ℝ) (a : AtForm n p) :
    ∑ j : Index n, cr (metricL (unitVector n j)) (l (unitVector n j) • a) =
      cr l a := by
  apply ContinuousAlternatingMap.ext
  intro w
  rw [ContinuousAlternatingMap.sum_apply,cr_val]
  simp only [cr_val,ContinuousAlternatingMap.smul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have e : ∑ j, metric (unitVector n j) (w i) • l (unitVector n j) = l (w i) := by
    have h := congrArg l (unit_sum (w i))
    simpa only [map_sum,map_smul] using h
  rw [← Finset.smul_sum]
  simp only [metricL_val,← smul_assoc,← Finset.sum_smul,e]

private lemma cr_sum (l : HSpace n →L[ℝ] ℝ) {ι : Type} (S : Finset ι) (a : ι → AtForm n p) :
    cr l (∑ i ∈ S, a i) = ∑ i ∈ S, cr l (a i) := map_sum (crL l p) a S

end Review06.Polar
end


-- WedgeCreation
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}


private lemma wed_cr (a : AtForm n p) (b : AtForm n q) (l : HSpace n →L[ℝ] ℝ) :
    wed b (p+1) (cr l a) = cr l (wed b p a) := by
  induction p with
  | zero =>
    have h := wed_succ (cr l a) b
    simp only [Nat.zero_add,Nat.cast_one,one_smul,cr_lower_zero,map_smul,cr_basis] at h
    exact h
  | succ r ih =>
    apply smul_right_injective (AtForm n _) (by positivity : ((r+1+1:ℕ) : ℝ) ≠ 0)
    dsimp only
    rw [wed_succ]
    simp only [cr_lower,map_sub,map_smul,ih,cr_sub,Finset.sum_sub_distrib,cr_basis]
    have hh : ∑ j : Index n, cr (metricL (unitVector n j))
        (cr l (wed b r (a.curryLeft (unitVector n j)))) =
        -cr l (((r+1:ℕ) : ℝ) • wed b (r+1) a) := by
      rw [wed_succ,cr_sum,← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => cr_swap _ _ _
    rw [hh,sub_neg_eq_add,cr_scale,Nat.cast_succ (r+1),add_smul,one_smul]
    exact add_comm _ _

private lemma wed_ca (a : AtForm n p) (b : AtForm n q) (z : ℂ) :
    wed b p (z • a) = z • wed b p a := by
  induction p with
  | zero =>
    rw [wed_zero,wed_zero,ContinuousAlternatingMap.smul_apply,smul_assoc]
  | succ r ih =>
    apply smul_right_injective (AtForm n _) (by positivity : ((r+1:ℕ) : ℝ) ≠ 0)
    dsimp only
    rw [wed_succ,smul_comm _ z,wed_succ,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (z • a).curryLeft (unitVector n i) =
      z • a.curryLeft (unitVector n i) from rfl,ih,cr_cscale]

private lemma wed_cb (a : AtForm n p) (b : AtForm n q) (z : ℂ) :
    wed (z • b) p a = z • wed b p a := by
  induction p with
  | zero =>
    rw [wed_zero,wed_zero,smul_comm _ z]
  | succ r ih =>
    apply smul_right_injective (AtForm n _) (by positivity : ((r+1:ℕ) : ℝ) ≠ 0)
    dsimp only
    rw [wed_succ,smul_comm _ z,wed_succ,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih,cr_cscale]

end Review06.Polar
end


-- WedgeBilinear
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}


private lemma wed_add_b (a : AtForm n p) (b c : AtForm n q) :
    wed (b+c) p a = wed b p a + wed c p a := by
  induction p with
  | zero => rw [wed_zero,wed_zero,wed_zero,smul_add]
  | succ r ih =>
    apply smul_right_injective (AtForm n _) (by positivity : ((r+1:ℕ) : ℝ) ≠ 0)
    dsimp only
    rw [smul_add,wed_succ,wed_succ,wed_succ,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [ih,cr_add]

private lemma wed_scale_b (a : AtForm n p) (b : AtForm n q) (t : ℝ) :
    wed (t • b) p a = t • wed b p a := by
  induction p with
  | zero =>
    rw [wed_zero,wed_zero,smul_comm _ t]
  | succ r ih =>
    apply smul_right_injective (AtForm n _) (by positivity : ((r+1:ℕ) : ℝ) ≠ 0)
    dsimp only
    rw [wed_succ,smul_comm _ t,wed_succ,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [ih,cr_scale]

private def wedB (q p : ℕ) :
    AtForm n q →ₗ[ℝ] AtForm n p →ₗ[ℝ] AtForm n (q+p) where
  toFun b := wed b p
  map_add' b c := LinearMap.ext fun a => wed_add_b a b c
  map_smul' t b := LinearMap.ext fun a => wed_scale_b a b t

private lemma finiteAt (n : ℕ) (p : ℕ) : FiniteDimensional ℝ (AtForm n p) := by
  induction p with
  | zero =>
    let L : AtForm n 0 →ₗ[ℝ] ℂ := {
      toFun := fun a => a 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    refine FiniteDimensional.of_injective L (fun a b e => ?_)
    apply ContinuousAlternatingMap.ext
    intro w
    rw [show w = 0 from Subsingleton.elim _ _]
    exact e
  | succ r ih =>
    let L := LinearMap.pi fun i : Index n => insL (unitVector n i) r
    refine FiniteDimensional.of_injective L (fun a b e => ?_)
    apply smul_right_injective (AtForm n _) (by positivity : ((r+1:ℕ) : ℝ) ≠ 0)
    dsimp only
    rw [← cr_expand,← cr_expand]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (cr (metricL (unitVector n i))) (congrFun e i)



private def bilinearC {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (B : E →ₗ[ℝ] F →ₗ[ℝ] G) : E →L[ℝ] F →L[ℝ] G := by
  let L : E →ₗ[ℝ] F →L[ℝ] G :=
    (LinearMap.toContinuousLinearMap : (F →ₗ[ℝ] G) ≃ₗ[ℝ] (F →L[ℝ] G)).toLinearMap.comp B
  exact {toLinearMap := L, cont := L.continuous_of_finiteDimensional}

private def wedC (q p : ℕ) :
    AtForm n q →L[ℝ] AtForm n p →L[ℝ] AtForm n (q+p) :=
  by
    letI := finiteAt n p
    letI := finiteAt n q
    exact bilinearC (wedB (n:=n) q p)

private lemma wedC_val (a : AtForm n p) (b : AtForm n q) :
    wedC q p b a = wed b p a := rfl

end Review06.Polar
end


-- WedgePull
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}


private def pullL (M : HSpace m →L[ℝ] HSpace n) (p : ℕ) :
    AtForm n p →ₗ[ℝ] AtForm m p where
  toFun a := a.compContinuousLinearMap M
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma pull_cr (M : HSpace m →L[ℝ] HSpace n)
    (a : AtForm n p) (l : HSpace n →L[ℝ] ℝ) :
    pullL M (p+1) (cr l a) = cr (l.comp M) (pullL M p a) := by
  apply ContinuousAlternatingMap.ext
  intro w
  change cr l a (M ∘ w) = _
  rw [cr_val,cr_val]
  refine Finset.sum_congr rfl fun i _ => ?_
  rfl

private lemma pull_wed (M : HSpace m →L[ℝ] HSpace n)
    (a : AtForm n p) (b : AtForm n q) :
    pullL M (q+p) (wed b p a) = wed (pullL M q b) p (pullL M p a) := by
  induction p with
  | zero =>
    rw [wed_zero,wed_zero]
    have h : (pullL M 0 a) 0 = a 0 := by
      change a (M ∘ (0 : Fin 0 → HSpace m)) = _
      exact congrArg a (Subsingleton.elim _ _)
    rw [h]
    rfl
  | succ r ih =>
    apply smul_right_injective (AtForm m _) (by positivity : ((r+1:ℕ) : ℝ) ≠ 0)
    dsimp only
    rw [← map_smul,wed_succ,← map_smul,← map_smul,← cr_expand,map_sum,map_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change pullL M (q+r+1) _ = _
    rw [pull_cr,ih,pull_cr,wed_cr]

end Review06.Polar
end


-- WedgeClosed
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}


private lemma wed_closed_right (a : AtForm n p) (g : Index n → AtForm n q)
    (h : ∑ j : Index n, cr (metricL (unitVector n j)) (g j) = 0) :
    ∑ j : Index n, cr (metricL (unitVector n j)) (wed (g j) p a) = 0 := by
  induction p with
  | zero =>
    simp only [wed_zero,cr_cscale,← Finset.smul_sum,h,smul_zero]
  | succ r ih =>
    apply smul_right_injective (AtForm n _) (by positivity : ((r+1:ℕ) : ℝ) ≠ 0)
    dsimp only
    rw [Finset.smul_sum,smul_zero]
    simp only [← cr_scale,wed_succ,cr_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    let w := a.curryLeft (unitVector n i)
    have e := congrArg (crL (metricL (unitVector n i)) (q+r+1)) (ih w)
    rw [map_sum,map_zero] at e
    change ∑ j, cr (metricL (unitVector n i))
      (cr (metricL (unitVector n j)) (wed (g j) r w)) = 0 at e
    rw [← neg_zero,← e,← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => cr_swap _ _ _

private lemma d_basis (a : AmbientForm (HSpace n) q) (x : HSpace n) :
    extDeriv a x = ∑ j : Index n,
      cr (metricL (unitVector n j)) (fderiv ℝ a x (unitVector n j)) := by
  apply ContinuousAlternatingMap.ext
  intro w
  rw [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousAlternatingMap.sum_apply]
  simp only [cr_val]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.smul_sum]
  have z := congrArg (fderiv ℝ a x) (unit_sum (w i))
  simp only [map_sum,map_smul] at z
  rw [← z,ContinuousAlternatingMap.sum_apply]
  simp only [ContinuousAlternatingMap.smul_apply,metricL_val]

end Review06.Polar
end


-- WedgeDerivative
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}


private def cup (a : AmbientForm (HSpace n) p) (b : AmbientForm (HSpace n) q) :
    AmbientForm (HSpace n) (q+p) := fun x => wed (b x) p (a x)

variable {a : AmbientForm (HSpace n) p} {b : AmbientForm (HSpace n) q}

section
variable {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {f : E → F} {g : E → G}

private lemma bil_smooth (L : G →L[ℝ] F →L[ℝ] H) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => L (g x) (f x)) := (L.contDiff.comp hg).clm_apply hf

private lemma bil_deriv (L : G →L[ℝ] F →L[ℝ] H) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x v : E) :
    fderiv ℝ (fun y => L (g y) (f y)) x v =
      L (g x) (fderiv ℝ f x v) + L (fderiv ℝ g x v) (f x) := by
  have db := hg.differentiable (by simp) x
  change fderiv ℝ (fun y => (L ∘ g) y (f y)) x v = _
  rw [fderiv_clm_apply (L.differentiableAt.comp x db) (hf.differentiable (by simp) x),
    fderiv_comp x L.differentiableAt db,L.hasFDerivAt.fderiv,_root_.add_apply]
  rfl

end

private lemma cup_smooth (ha : Smooth a) (hb : Smooth b) : Smooth (cup a b) :=
  bil_smooth (G:=AtForm n q) (F:=AtForm n p) (H:=AtForm n (q+p)) (wedC q p) ha hb

private lemma cup_deriv (ha : Smooth a) (hb : Smooth b) (x v : HSpace n) :
    fderiv ℝ (cup a b) x v = wed (b x) p (fderiv ℝ a x v) +
      wed (fderiv ℝ b x v) p (a x) :=
  bil_deriv (G:=AtForm n q) (F:=AtForm n p) (H:=AtForm n (q+p)) (wedC q p) ha hb x v

private lemma d_cup (ha : Smooth a) (hb : Smooth b) {x : HSpace n} (hc : extDeriv b x = 0) :
    extDeriv (cup a b) x = cup (extDeriv a) b x := by
  rw [d_basis] at hc
  have h := wed_closed_right (a x) (fun i => fderiv ℝ b x (unitVector n i)) hc
  rw [d_basis]
  simp only [cup_deriv ha hb,cr_add,Finset.sum_add_distrib,h,add_zero]
  rw [cup,d_basis,map_sum]
  exact Finset.sum_congr rfl fun i _ => (wed_cr _ _ _).symm

end Review06.Polar
end


-- PairedAW
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}


open Review06.Tagged Review06.Cover

variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {S : Type} [TopologicalSpace S]

private def pt (s : Simplex p S) : Chain p S := Finsupp.single s 1

private def evalPair (B : Chain q S →ₗ[ℚ] V) (C : Chain p S →ₗ[ℚ] V →ₗ[ℚ] W) :
    Words S p q →ₗ[ℚ] W :=
  (Finsupp.lsum ℚ (fun s : Simplex p S => (C (pt s)).comp B) :
    (Simplex p S →₀ Chain q S) →ₗ[ℚ] W)

private lemma eval_tile (B : Chain q S →ₗ[ℚ] V) (C : Chain p S →ₗ[ℚ] V →ₗ[ℚ] W)
    (s : Simplex p S) (t : Simplex q S) :
    evalPair B C (tile s t) = C (pt s) (B (pt t)) := by
  have h := Finsupp.lsum_single ℚ (fun s : Simplex p S => (C (pt s)).comp B) s (pt t)
  exact h

private def paired (B : Chain q S →ₗ[ℚ] V) (C : Chain p S →ₗ[ℚ] V →ₗ[ℚ] W)
    (e : q+p = r) : Chain r S →ₗ[ℚ] W :=
  (evalPair B C).comp (aw p q e)

private lemma paired_pt (B : Chain q S →ₗ[ℚ] V) (C : Chain p S →ₗ[ℚ] V →ₗ[ℚ] W)
    (e : q+p = r) (s : Simplex r S) :
    paired B C e (pt s) = C (pt (back p q e s)) (B (pt (front p q e s))) := by
  rw [paired,LinearMap.comp_apply,pt,aw_unit,eval_tile]

private lemma bound_pt (s : Simplex (p+1) S) :
    boundary p (pt s) = ∑ i, (-1:ℚ)^i.val • pt (simplexFace s i) := by
  rw [pt,boundary_single,one_smul]
  simp only [pt,Finsupp.smul_single,smul_eq_mul,mul_one]

private lemma paired_boundary_pt (B : Chain q S →ₗ[ℚ] V) (C : Chain p S →ₗ[ℚ] V →ₗ[ℚ] W)
    (e : q+p = r) (s : Simplex (r+1) S) :
    paired B C e (boundary r (pt s)) =
      paired (B.comp (boundary q)) C (by omega) (pt s) +
      (-1:ℚ)^q • paired B (C.comp (boundary p)) (by omega) (pt s) := by
  rw [paired_pt,paired_pt,LinearMap.comp_apply,LinearMap.comp_apply,
    paired,LinearMap.comp_apply,show pt s = Finsupp.single s 1 from rfl,aw_formula,
    aw_unit,aw_unit,v_tile,h_tile,bound_pt,bound_pt]
  simp only [map_add,map_smul,map_sum,eval_tile,LinearMap.sum_apply,LinearMap.smul_apply]

private lemma paired_boundary (B : Chain q S →ₗ[ℚ] V) (C : Chain p S →ₗ[ℚ] V →ₗ[ℚ] W)
    (e : q+p = r) (x : Chain (r+1) S) :
    paired B C e (boundary r x) =
      paired (B.comp (boundary q)) C (by omega) x +
      (-1:ℚ)^q • paired B (C.comp (boundary p)) (by omega) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add,hu,hv,smul_add]; abel
  | single s c =>
    rw [show Finsupp.single s c = c • pt s by simp [pt],map_smul,map_smul,
      paired_boundary_pt,map_smul,map_smul,smul_add,smul_comm c ((-1:ℚ)^q)]

end Review06.Polar
end


-- FittingSimplex
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}


open Review06.Tagged
open FiniteCycleTemplates.W863PrismSupport (sum_on_support)

variable {X Y : Set (HSpace n)}

private structure Fits (X : Set (HSpace n)) (s : Simplex q (HSpace n)) : Prop where
  inside : ∀ x, s x ∈ X
  smooth : IsSmoothSimplex s

private lemma Fits.chain {s : Simplex q (HSpace n)} (h : Fits X s) :
    pt s ∈ smoothChains X q := single_sm h.inside h.smooth 1

private lemma Fits.mono {s : Simplex q (HSpace n)} (h : Fits X s) (i : X ⊆ Y) :
    Fits Y s := ⟨fun x => i (h.inside x),h.smooth⟩

private lemma Fits.sub {s : Simplex q (HSpace n)} (h : Fits X s) (f : Fin (p+1) → Fin (q+1)) :
    Fits X (Tagged.sub s f) := by
  refine ⟨fun x => h.inside (_root_.stdSimplex.map f x),?_⟩
  obtain ⟨g,hg,eq⟩ := h.smooth
  let A := (FunOnFinite.linearMap ℝ ℝ f).toContinuousLinearMap
  let u : OMA.S_wp_hodge_conjecture.Param p → OMA.S_wp_hodge_conjecture.Param q := fun x i => A (augment x) i.succ
  refine ⟨g ∘ u,fun r => (hg r).comp ?_,?_⟩
  · exact contDiff_pi.mpr fun i => (contDiff_apply ℝ ℝ i.succ).comp
      (A.contDiff.comp (augment_smooth r))
  · intro x
    simp only [Function.comp_apply,u,augment_recovers]
    exact eq (_root_.stdSimplex.map f x)

private lemma Fits.face {s : Simplex (q+1) (HSpace n)} (h : Fits X s)
    (i : Fin (q+2)) : Fits X (simplexFace s i) := h.sub i.succAbove

private lemma fits_on {c : Chain q (HSpace n)} (h : c ∈ smoothChains X q)
    {s : Simplex q (HSpace n)} (hs : s ∈ c.support) : Fits X s := by
  have e : ChainIn X c ∧ IsSmoothChain c := h
  exact ⟨e.1 _ (Finsupp.mem_support_iff.mp hs),e.2 _ (Finsupp.mem_support_iff.mp hs)⟩

private lemma fits_extend {V : Type} [AddCommGroup V] [Module ℚ V]
    (L M : Chain q (HSpace n) →ₗ[ℚ] V)
    (h : ∀ s, Fits X s → L (pt s) = M (pt s)) {c} (hc : c ∈ smoothChains X q) :
    L c = M c := by
  rw [sum_on_support L,sum_on_support M]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [show Finsupp.single s (c s) = c s • pt s by simp [pt],map_smul,map_smul,h s (fits_on hc hs)]

end Review06.Polar
end


-- RationalCap
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}


open Review06.Tagged
open FiniteCycleTemplates.W863PrismSupport (sum_on_support)
variable {S : Type} [TopologicalSpace S] {X : Set (HSpace n)}

private abbrev QProbe (S : Type) [TopologicalSpace S] (q : ℕ) := Chain q S →ₗ[ℚ] ℚ

private def action (p : ℕ) : Chain p S →ₗ[ℚ] ℚ →ₗ[ℚ] Chain p S :=
  (LinearMap.lsmul ℚ (Chain p S)).flip

private def capQ (B : QProbe S q) (e : q+p = r) : Chain r S →ₗ[ℚ] Chain p S :=
  paired B (action p) e

private lemma cap_pt (B : QProbe S q) (e : q+p = r) (s : Simplex r S) :
    capQ B e (pt s) = B (pt (front p q e s)) • pt (back p q e s) :=
  paired_pt B (action p) e s

private lemma cap_sm (B : QProbe (HSpace n) q) (e : q+p = r) {c}
    (hc : c ∈ smoothChains X r) : capQ B e c ∈ smoothChains X p := by
  rw [sum_on_support]
  apply Submodule.sum_mem
  intro s hs
  rw [show Finsupp.single s (c s) = c s • pt s by simp [pt],map_smul,cap_pt]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    ((fits_on hc hs).sub (Tagged.last p q r e)).chain)

private lemma cap_cycle (B : QProbe (HSpace n) q)
    (hcoc : ∀ c ∈ smoothChains X (q+1), B (boundary q c) = 0)
    {p : ℕ} {c} (hc : c ∈ smoothChains X (q+p)) (zc : IsCycle c) :
    IsCycle (capQ B (p:=p) rfl c) := by
  cases p with
  | zero => exact True.intro
  | succ p =>
    change boundary p (capQ B (p:=p+1) rfl c) = 0
    change boundary (q+p) c = 0 at zc
    have z := paired_boundary B (action p) rfl c
    have hz : paired (B.comp (boundary q)) (action p) (by omega : q+1+p=q+(p+1)) c = 0 := by
      apply fits_extend _ 0 _ hc
      intro s hs
      rw [paired_pt,LinearMap.comp_apply,front,hcoc _ (hs.sub
        (Tagged.first p (q+1) _ (by omega))).chain,map_zero,LinearMap.zero_apply]
    rw [zc,map_zero,hz,zero_add,eq_comm,smul_eq_zero] at z
    have z' := z.resolve_left (by simp)
    have e : boundary p (capQ B (p:=p+1) rfl c) =
      paired B ((action p).comp (boundary p)) (by rfl) c := by
      apply fits_extend ((boundary p).comp (capQ B rfl)) _ _ hc
      intro s _
      rw [LinearMap.comp_apply,cap_pt,map_smul,paired_pt,LinearMap.comp_apply]
      rfl
    exact e.trans z'

end Review06.Polar
end


-- ComplexPaired
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}


open Review06.Rham Review06.Tagged Review06.SimplexStokes
variable {X : Set (HSpace n)}

private def multC (C : Probe n p) : Chain p (HSpace n) →ₗ[ℚ] ℂ →ₗ[ℚ] ℂ :=
  (LinearMap.mul ℚ ℂ).comp C

private def starP (B : Probe n q) (C : Probe n p) (e : q+p = r) : Probe n r :=
  paired B (multC C) e

private lemma starP_pt (B : Probe n q) (C : Probe n p) (e : q+p = r) (s : Simplex r (HSpace n)) :
    starP B C e (pt s) = C (pt (back p q e s)) * B (pt (front p q e s)) :=
  paired_pt B (multC C) e s

private lemma starP_boundary (B : Probe n q) (C : Probe n p) (e : q+p = r) (c) :
    starP B C e (boundary r c) =
      starP (B.comp (boundary q)) C (by omega) c +
      (-1:ℚ)^q • starP B (C.comp (boundary p)) (by omega) c :=
  paired_boundary B (multC C) e c

private def Cocycle (X : Set (HSpace n)) (B : Probe n q) : Prop :=
  ∀ c ∈ smoothChains X (q+1), B (boundary q c) = 0

private lemma starP_change (C : Probe n p) (hC : Cocycle X C) (B B' : Probe n q)
    (hB : ∀ c ∈ smoothChains X q, IsCycle c → B c = B' c)
    {c : Chain (q+p) (HSpace n)} (sc : c ∈ smoothChains X (q+p)) (zc : IsCycle c) :
    starP B C rfl c = starP B' C rfl c := by
  cases q with
  | zero =>
    apply fits_extend _ _ _ sc
    intro s hs
    rw [starP_pt,starP_pt,front,hB _ (hs.sub (Tagged.first p 0 _ rfl)).chain True.intro]
  | succ q =>
    obtain ⟨D,hd⟩ := exact_probe (U:=X) (B-B') (fun c hc z => sub_eq_zero.mpr (hB c hc z))
    have hc : starP D (C.comp (boundary p)) (by omega : q+(p+1)=q+1+p) c = 0 := by
      apply fits_extend _ 0 _ sc
      intro s hs
      rw [starP_pt,LinearMap.comp_apply,Tagged.back,hC _ (hs.sub
        (Tagged.last (p+1) q _ (by omega))).chain,zero_mul,LinearMap.zero_apply]
    have hb : (starP B C rfl - starP B' C rfl) c =
        starP (D.comp (boundary q)) C rfl c := by
      apply fits_extend _ _ _ sc
      intro s hs
      have h := hd _ (hs.sub (Tagged.first p (q+1) _ rfl)).chain
      rw [LinearMap.sub_apply] at h
      rw [LinearMap.sub_apply,starP_pt,starP_pt,starP_pt,LinearMap.comp_apply,front,← h,mul_sub]
    rw [LinearMap.sub_apply] at hb
    have h : ∀ r (e : q+p=r) (a : Chain (r+1) (HSpace n)) (z : IsCycle a),
        starP (D.comp (boundary q)) C (by omega) a +
        (-1:ℚ)^q • starP D (C.comp (boundary p)) (by omega) a = 0 := by
      intro r e a z
      change boundary r a = 0 at z
      rw [← starP_boundary D C e,z,map_zero]
    have h' : ∀ r (e : q+1+p=r) (a : Chain r (HSpace n)) (z : IsCycle a),
        starP (D.comp (boundary q)) C e a +
        (-1:ℚ)^q • starP D (C.comp (boundary p)) (by omega) a = 0 := by
      intro r e a z
      obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
      exact h l (by omega) a z
    have hz := h' _ rfl c zc
    rw [hc,smul_zero,add_zero] at hz
    exact sub_eq_zero.mp (hb.trans hz)

end Review06.Polar
end


-- RationalSlice
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}


open Review06.Rham Review06.Tagged Review06.SimplexStokes
variable {X : Set (HSpace n)}

private def inclusion : ℚ →ₗ[ℚ] ℂ := Algebra.linearMap ℚ ℂ

private lemma incl_rat (r : ℚ) : inclusion r = (r:ℂ) := by
  simp only [inclusion,Algebra.linearMap_apply,eq_ratCast]

private lemma realProjection : ∃ π : ℂ →ₗ[ℚ] ℚ, ∀ r : ℚ, π (r:ℂ) = r := by
  have inj : Function.Injective inclusion := by
    intro r t h
    rw [incl_rat,incl_rat] at h
    exact_mod_cast h
  obtain ⟨π,hπ⟩ := inclusion.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  refine ⟨π,fun r => ?_⟩
  rw [← incl_rat]
  exact LinearMap.congr_fun hπ r

private def RatPeriods (X : Set (HSpace n)) (B : Probe n q) : Prop :=
  ∀ c ∈ smoothChains X q, IsCycle c → ∃ r : ℚ, B c = (r:ℂ)

private lemma cap_value (B : QProbe (HSpace n) q) (C : Probe n p)
    {c} (hc : c ∈ smoothChains X (q+p)) :
    C (capQ B rfl c) = starP (inclusion.comp B) C rfl c := by
  apply fits_extend (C.comp (capQ B rfl)) _ _ hc
  intro s _
  rw [LinearMap.comp_apply,cap_pt,map_smul,starP_pt,LinearMap.comp_apply,
    incl_rat,Rat.smul_def,mul_comm]

private lemma rational_slice {B : Probe n q} (hB : Cocycle X B) (rB : RatPeriods X B)
    {c : Chain (q+p) (HSpace n)} (hc : c ∈ smoothChains X (q+p)) (zc : IsCycle c) :
    ∃ u ∈ smoothChains X p, IsCycle u ∧
      ∀ C : Probe n p, Cocycle X C → C u = starP B C rfl c := by
  obtain ⟨π,hπ⟩ := realProjection
  let D := π.comp B
  have hd : ∀ c ∈ smoothChains X (q+1), D (boundary q c) = 0 := by
    intro a ha
    rw [show D = π.comp B from rfl,LinearMap.comp_apply,hB a ha,map_zero]
  refine ⟨capQ D rfl c,cap_sm D rfl hc,cap_cycle D hd hc zc,fun C hC => ?_⟩
  rw [cap_value D C hc]
  apply starP_change C hC _ _ _ hc zc
  intro a ha za
  obtain ⟨r,hr⟩ := rB a ha za
  simp only [D,LinearMap.comp_apply,hr,hπ,incl_rat]

end Review06.Polar
end


-- SmoothAmbient
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}


open Review06.Rham Review06.SimplexStokes

private def globalForms (n p : ℕ) : Submodule ℝ (AmbientForm (HSpace n) p) where
  carrier := {a | Smooth a}
  zero_mem' := by
    change Smooth (0 : AmbientForm (HSpace n) p)
    exact contDiff_const
  add_mem' := by
    intro a b ha hb
    change Smooth a at ha
    change Smooth b at hb
    exact ha.add hb
  smul_mem' := by
    intro t a ha
    change Smooth a at ha
    change Smooth (t • a)
    exact contDiff_const.smul ha

private abbrev SF (n p : ℕ) := ↥(globalForms n p)
private lemma SF.sm (a : SF n p) : Smooth a.val := a.property

private def dSF (n p : ℕ) : SF n p →ₗ[ℝ] SF n (p+1) where
  toFun a := ⟨extDeriv a.val,diff_d a.sm⟩
  map_add' a b := Subtype.ext (funext fun x =>
    extDeriv_add (a.sm.differentiable (by simp) x) (b.sm.differentiable (by simp) x))
  map_smul' c a := Subtype.ext (funext fun x => extDeriv_smul (x:=x) c a.val)

private def cupSF (b : SF n q) (p : ℕ) : SF n p →ₗ[ℝ] SF n (q+p) where
  toFun a := ⟨cup a.val b.val,cup_smooth a.sm b.sm⟩
  map_add' a a' := Subtype.ext (funext fun x => (wed (b.val x) p).map_add (a.val x) (a'.val x))
  map_smul' c a := Subtype.ext (funext fun x => (wed (b.val x) p).map_smul c (a.val x))

private def per (n p : ℕ) : SF n p →ₗ[ℚ] Probe n p where
  toFun a := ρ a.val
  map_add' a b := LinearMap.ext fun c => rho_add a.sm b.sm c
  map_smul' t a := by
    apply LinearMap.ext
    intro c
    change ρ (t • a.val) c = t • ρ a.val c
    rw [← Rat.cast_smul_eq_qsmul ℝ,rho_val,period_scale,rho_val,Rat.smul_def]

private lemma per_val (a : SF n p) (c : Chain p (HSpace n)) :
    per n p a c = ρ a.val c := rfl

private lemma per_loc {X : Set (HSpace n)} {a b : SF n p} (h : EqOn a.val b.val X)
    {c} (hc : c ∈ smoothChains X p) : per n p a c = per n p b c := rho_eq h hc

open MeasureTheory
private lemma delta0_one : volume.real (delta 0) = 1 := by
  have e : delta 0 = univ := by
    apply eq_univ_of_forall
    intro x
    exact ⟨fun i => Fin.elim0 i,by simp⟩
  rw [e,Measure.real]
  change (Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) univ).toReal = 1
  simp

end Review06.Polar
end


-- WedgeDefect
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}


open Review06.Rham Review06.SimplexStokes Review06.Tagged
variable {X : Set (HSpace n)}

private lemma chain_ext {V : Type} [AddCommGroup V] [Module ℚ V]
    {L M : Chain p (HSpace n) →ₗ[ℚ] V} (h : ∀ s, L (pt s) = M (pt s)) :
    L = M := by
  apply LinearMap.ext
  intro c
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single s t =>
    rw [show Finsupp.single s t = t • pt s by simp [pt],map_smul,map_smul,h]

private def starRight (B : Probe n q) (p : ℕ) : Probe n p →ₗ[ℚ] Probe n (q+p) where
  toFun C := starP B C rfl
  map_add' C D := by
    apply chain_ext
    intro s
    simp only [starP_pt,LinearMap.add_apply,add_mul]
  map_smul' t C := by
    apply chain_ext
    intro s
    simp only [starP_pt,RingHom.id_apply,LinearMap.smul_apply,smul_mul_assoc]

private def defect (b : SF n q) (p : ℕ) : SF n p →ₗ[ℚ] Probe n (q+p) :=
  (per n (q+p)).comp ((cupSF b p).restrictScalars ℚ) -
    (starRight (per n q b) p).comp (per n p)

private lemma defect_val (a : SF n p) (b : SF n q) (c : Chain (q+p) (HSpace n)) :
    defect b p a c = ρ (cup a.val b.val) c - starP (ρ b.val) (ρ a.val) rfl c := rfl

private lemma defect_eq {a a' : SF n p} (b : SF n q) (e : EqOn a.val a'.val X)
    {s : Simplex (q+p) (HSpace n)} (hs : Fits X s) :
    defect b p a (pt s) = defect b p a' (pt s) := by
  have e' : EqOn (cup a.val b.val) (cup a'.val b.val) X := by
    intro x hx
    rw [cup,cup,e hx]
  have t := rho_eq e (hs.sub (Tagged.last p q _ rfl)).chain
  rw [defect_val,defect_val,rho_eq e' hs.chain,starP_pt,starP_pt,Tagged.back,t]

private lemma rho_d_zero {a : SF n p} (h : ∀ x ∈ X, extDeriv a.val x = 0) :
    Cocycle X (ρ a.val) := by
  intro c hc
  have e : EqOn (extDeriv a.val) 0 X := fun _ hx => h _ hx
  rw [← local_stokes a.sm hc,rho_eq e hc,rho_val,period_zero]

end Review06.Polar
end


-- WedgeDegreeZero
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}


open Review06.Rham Review06.SimplexStokes Review06.Tagged
open MeasureTheory ContinuousAlternatingMap

private lemma fderiv_zero_form {a : SF n 0} {x : HSpace n} (h : extDeriv a.val x = 0) :
    fderiv ℝ a.val x = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousAlternatingMap.ext
  intro w
  have e := congrArg (fun l : AtForm n 1 => l (Fin.cons v w)) h
  simp only [extDeriv,alternatizeUncurryFin_apply,Fin.sum_univ_succ,
    Fin.cons_zero,Fin.val_zero,pow_zero,one_smul,Fin.removeNth_zero,Fin.tail_cons,
    Finset.univ_eq_empty,Finset.sum_empty,add_zero] at e
  exact e

private lemma norm_zero_map {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (h : L = 0) :
    ‖L‖ ≤ 0 := by simp [h]

private lemma const_form {a : SF n 0} {X : Set (HSpace n)} (h : Convex ℝ X)
    (d : ∀ x ∈ X, extDeriv a.val x = 0) {x y} (hx : x ∈ X) (hy : y ∈ X) :
    a.val x = a.val y := by
  have h' := h.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => a.sm.differentiable (by simp) z)
    (fun z hz => (show ‖fderiv ℝ a.val z‖ ≤ 0 from norm_zero_map _ (fderiv_zero_form (d z hz)))) hy hx
  simpa only [zero_mul,norm_le_zero_iff,sub_eq_zero] using h'

private lemma rho_pt (a : AmbientForm (HSpace n) p) (s : Simplex p (HSpace n)) :
    ρ a (pt s) = simplexPeriod a s := by
  rw [ρ,pt,Finsupp.linearCombination_single,one_smul]

private lemma const_period (l : AtForm n 0) (s : Simplex 0 (HSpace n)) :
    ρ (fun _ => l) (pt s) = l 0 := by
  rw [rho_pt]
  unfold simplexPeriod
  simp only [show ∀ z : Fin 0 → HSpace n, l z = l 0 from
    fun z => congrArg l (Subsingleton.elim _ _)]
  change (∫ _ in delta 0, l 0) = l 0
  rw [setIntegral_const,delta0_one,one_smul]

private lemma cup_const_period (l : AtForm n 0) (b : SF n q) (s : Simplex q (HSpace n)) :
    ρ (cup (fun _ => l) b.val) (pt s) = l 0 * ρ b.val (pt s) := by
  rw [rho_pt,rho_pt]
  simp only [simplexPeriod,cup,wed_zero,ContinuousAlternatingMap.smul_apply,smul_eq_mul,
    integral_const_mul]
  rfl

private lemma defect_zero {X : Set (HSpace n)} (cv : Convex ℝ X) (a : SF n 0) (b : SF n q)
    (d : ∀ x ∈ X, extDeriv a.val x = 0) {s : Simplex q (HSpace n)} (hs : Fits X s) :
    defect b 0 a (pt s) = 0 := by
  let x := s (_root_.stdSimplex.vertex (0 : Fin (q+1)))
  let a' : SF n 0 := ⟨fun _ => a.val x,show Smooth (fun _ => a.val x) from contDiff_const⟩
  have e : EqOn a.val a'.val X := fun _ hy => const_form cv d hy (hs.inside _)
  rw [defect_eq b e hs,defect_val,starP_pt]
  erw [front_full s]
  change ρ (cup (fun _ => a.val x) b.val) (pt s) -
    ρ (fun _ => a.val x) (pt _) * ρ b.val (pt s) = 0
  rw [const_period,cup_const_period,sub_self]

end Review06.Polar
end


-- LocalDefect
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}


open Review06.Rham Review06.SimplexStokes Review06.Tagged

variable {X : Set (HSpace n)}

private lemma defect_bound (a : SF n p) (b : SF n q) (even : (-1:ℚ)^q = 1)
    (db : ∀ x ∈ X, extDeriv b.val x = 0)
    {s : Simplex (q+p+1) (HSpace n)} (hs : Fits X s) :
    defect b (p+1) (dSF n p a) (pt s) = defect b p a (boundary (q+p) (pt s)) := by
  have e : EqOn (extDeriv (cup a.val b.val)) (cup (p:=p+1) (q:=q) (extDeriv a.val) b.val) X :=
    fun x hx => d_cup a.sm b.sm (db _ hx)
  have f := rho_d_zero (a:=b) db _
    (hs.sub (Tagged.first p (q+1) (q+p+1) (by omega))).chain
  have t := local_stokes a.sm (hs.sub (Tagged.last (p+1) q (q+p+1) rfl)).chain
  rw [defect_val,defect_val,← local_stokes (cup_smooth a.sm b.sm) hs.chain,rho_eq e hs.chain,
    starP_boundary,even,one_smul,starP_pt,starP_pt]
  rw [starP_pt,LinearMap.comp_apply,LinearMap.comp_apply,front,Tagged.back]
  simp only [front,Tagged.back,f,mul_zero,zero_add]
  erw [← t]
  rfl

private def hull (s : Simplex p (HSpace n)) : Set (HSpace n) := convexHull ℝ (range s)

private lemma hull_convex (s : Simplex p (HSpace n)) : Convex ℝ (hull s) :=
  convex_convexHull ℝ _

private lemma hull_in (s : Simplex p (HSpace n)) (x) : s x ∈ hull s :=
  subset_convexHull ℝ _ (mem_range_self x)

private lemma hull_face (s : Simplex (p+1) (HSpace n)) (i : Fin (p+2)) :
    hull (simplexFace s i) ⊆ hull s := by
  apply convexHull_mono
  rintro _ ⟨x,rfl⟩
  exact ⟨_root_.stdSimplex.map i.succAbove x,rfl⟩

private structure SmallCell (X : Set (HSpace n)) (s : Simplex p (HSpace n)) : Prop where
  smooth : IsSmoothSimplex s
  small : hull s ⊆ X

private lemma SmallCell.fitsHull {s : Simplex p (HSpace n)} (h : SmallCell X s) :
    Fits (hull s) s := ⟨hull_in s,h.smooth⟩

private lemma SmallCell.fits {s : Simplex p (HSpace n)} (h : SmallCell X s) :
    Fits X s := h.fitsHull.mono h.small

private lemma SmallCell.face {s : Simplex (p+1) (HSpace n)} (h : SmallCell X s)
    (i : Fin (p+2)) : SmallCell X (simplexFace s i) :=
  ⟨smooth_face h.smooth i,(hull_face s i).trans h.small⟩

end Review06.Polar
end


-- HomotopyCell
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}


open Review06.Rham Review06.SimplexStokes

variable {X : Set (HSpace n)} {b : SF n q}

private structure Correction (X : Set (HSpace n)) (b : SF n q) (p : ℕ) where
  D : SF n p →ₗ[ℚ] Probe n (q+p)
  kills : ∀ a c, IsCycle c → D a c = 0
  exact : ∀ (a : SF n p) (s : Simplex (q+p) (HSpace n)), SmallCell X s →
    (∀ x ∈ hull s, extDeriv a.val x = 0) → D a (pt s) = defect b p a (pt s)

private def correctionZero (X : Set (HSpace n)) (b : SF n q) : Correction X b 0 where
  D := 0
  kills := fun _ _ _ => rfl
  exact := fun a s hs d => (defect_zero (hull_convex s) a b d hs.fitsHull).symm

private def derivOn (K : Set (HSpace n)) (p : ℕ) :
    SF n p →ₗ[ℚ] (↥K → AtForm n (p+1)) :=
  (({ toFun := fun a => fun x : ↥K => a.val x.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } : SF n (p+1) →ₗ[ℝ] (↥K → AtForm n (p+1))).comp
        (dSF n p)).restrictScalars ℚ

private def residual (T : Correction X b p) (s : Simplex (q+p) (HSpace n)) :
    SF n p →ₗ[ℚ] ℂ where
  toFun a := (defect b p - T.D) a (pt s)
  map_add' a c := by rw [map_add,LinearMap.add_apply]
  map_smul' t a := by rw [map_smul,LinearMap.smul_apply,RingHom.id_apply]

private lemma residue_factors (T : Correction X b p) (s : Simplex (q+p) (HSpace n)) :
    ∃ L : (↥(hull s) → AtForm n (p+1)) →ₗ[ℚ] ℂ, SmallCell X s →
      ∀ a : SF n p, residual T s a = L (derivOn (hull s) p a) := by
  by_cases h : SmallCell X s
  · obtain ⟨L,hL⟩ := factor_probe (D:=SF n p) (E:=↥(hull s) → AtForm n (p+1))
      (derivOn (hull s) p) (residual (p:=p) (n:=n) (q:=q) T s) (by
      intro a e
      change defect b p a (pt s) - T.D a (pt s) = 0
      exact sub_eq_zero.mpr (T.exact a s h (fun x hx => congrFun e ⟨x,hx⟩)).symm)
    exact ⟨L,fun _ => hL⟩
  · exact ⟨0,fun hs => (h hs).elim⟩

private def Kloc (T : Correction X b p) (s : Simplex (q+p) (HSpace n)) :=
  (residue_factors T s).choose

private def homCell (T : Correction X b p) (s : Simplex (q+p) (HSpace n)) :
    SF n (p+1) →ₗ[ℚ] ℂ where
  toFun a := Kloc T s (fun x => a.val x.val)
  map_add' a c := (Kloc T s).map_add (fun x => a.val x.val) (fun x => c.val x.val)
  map_smul' t a := (Kloc T s).map_smul t (fun x => a.val x.val)

private lemma homCell_diff (T : Correction X b p) (a : SF n p) {s : Simplex (q+p) (HSpace n)}
    (h : SmallCell X s) :
    homCell T s (dSF n p a) = defect b p a (pt s) - T.D a (pt s) :=
  ((residue_factors T s).choose_spec h a).symm

private lemma homCell_local (T : Correction X b p) {a a' : SF n (p+1)}
    {s : Simplex (q+p) (HSpace n)} (e : EqOn a.val a'.val (hull s)) :
    homCell T s a = homCell T s a' :=
  congrArg (Kloc T s) (funext fun x : ↥(hull s) => e x.property)

end Review06.Polar
end


-- HomotopyStep
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}


open Review06.Rham Review06.SimplexStokes
open FiniteCycleTemplates.W863SingularHomology (isCycle_boundary)
variable {X : Set (HSpace n)} {b : SF n q}

private def homExt (T : Correction X b p) : SF n (p+1) →ₗ[ℚ] Probe n (q+p) :=
  (Finsupp.linearCombination ℚ (homCell T)).flip

private lemma homExt_val (T : Correction X b p) (a : SF n (p+1)) (s : Simplex (q+p) (HSpace n)) :
    homExt T a (pt s) = homCell T s a := by
  change (Finsupp.linearCombination ℚ (homCell T) (Finsupp.single s 1)) a = _
  rw [Finsupp.linearCombination_single,one_smul]

private def nextD (T : Correction X b p) : SF n (p+1) →ₗ[ℚ] Probe n (q+(p+1)) where
  toFun a := (homExt T a).comp (boundary (q+p))
  map_add' a c := by rw [map_add]; rfl
  map_smul' t a := by rw [map_smul]; rfl

private lemma nextD_diff (T : Correction X b p) (a : SF n p) {s : Simplex (q+p+1) (HSpace n)}
    (h : SmallCell X s) :
    nextD T (dSF n p a) (pt s) = defect b p a (boundary (q+p) (pt s)) := by
  change homExt T (dSF n p a) (boundary (q+p) (pt s)) = _
  have z := T.kills a _ (isCycle_boundary (q+p) (pt s))
  rw [← sub_zero (defect b p a _),← z,bound_pt,map_sum,map_sum,map_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul,map_smul,map_smul,homExt_val,homCell_diff T a (h.face i),smul_sub]

private lemma nextD_local (T : Correction X b p) {a a' : SF n (p+1)}
    {s : Simplex (q+p+1) (HSpace n)} (e : EqOn a.val a'.val (hull s)) :
    nextD T a (pt s) = nextD T a' (pt s) := by
  change homExt T a (boundary (q+p) (pt s)) = homExt T a' (boundary (q+p) (pt s))
  rw [bound_pt,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_smul,map_smul,homExt_val,homExt_val,homCell_local T (e.mono (hull_face s i))]

private def stepCorrection (T : Correction X b p) (even : (-1:ℚ)^q = 1)
    (db : ∀ x ∈ X, extDeriv b.val x = 0) : Correction X b (p+1) where
  D := nextD T
  kills := by
    intro a c z
    change boundary (q+p) c = 0 at z
    change homExt T a (boundary (q+p) c) = 0
    rw [z,map_zero]
  exact := by
    intro a s h d
    obtain ⟨w,dw,hw⟩ := radial_primitive (hull_convex s)
      (hull_in s (_root_.stdSimplex.vertex (0 : Fin (q+(p+1)+1)))) a.sm d
    let v : SF n p := ⟨w,dw⟩
    have e : EqOn (dSF n p v).val a.val (hull s) := hw
    exact (nextD_local T e.symm).trans ((nextD_diff T v h).trans
      ((defect_bound v b even db h.fits).symm.trans (defect_eq b e h.fitsHull)))

private def correction (X : Set (HSpace n)) (b : SF n q) (even : (-1:ℚ)^q = 1)
    (db : ∀ x ∈ X, extDeriv b.val x = 0) : ∀ p, Correction X b p
  | 0 => correctionZero X b
  | p+1 => stepCorrection (correction X b even db p) even db

end Review06.Polar
end


-- ProductSubdivision
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}


open Review06.Rham Review06.SimplexStokes
open FiniteCycleTemplates.W863PrismSupport (sum_on_support)
open FiniteCycleTemplates.W863RegisteredSubdivision
open FiniteCycleTemplates.W863SmallChains
open scoped Function

variable {X U : Set (HSpace n)}

private lemma small_subdivide (op : IsOpen U) (sub : X ⊆ U)
    {c : Chain p (HSpace n)} (hc : c ∈ smoothChains X p) (zc : IsCycle c) :
    ∃ d ∈ smoothChains X p, IsCycle d ∧ (∀ s ∈ d.support, SmallCell U s) ∧
      ∃ w ∈ smoothChains X (p+1), boundary p w = c-d := by
  choose r hr hb using (fun x : ↥X => Metric.isOpen_iff.mp op x.val (sub x.property))
  let F : ↥X → Set (HSpace n) := fun x => Metric.ball x.val (r x)
  have cover : ∀ s ∈ c.support, ∀ x, ∃ i, s x ∈ F i := by
    intro s hs y
    let x : ↥X := ⟨s y,(fits_on hc hs).inside y⟩
    exact ⟨x,Metric.mem_ball_self (hr x)⟩
  obtain ⟨N,tiny⟩ := eventually_subordinate c F (fun _ => Metric.isOpen_ball) cover
  let d := (subdivision p)^[N] c
  obtain ⟨hd,w,hw,e⟩ := smooth_iterate hc zc N
  refine ⟨d,hd,iterate_cycle N c zc,?_,w,hw,e⟩
  intro s hs
  obtain ⟨x,hx⟩ := (mem_small F d).mp (tiny N le_rfl) s hs
  refine ⟨(fits_on hd hs).smooth,?_⟩
  exact (convexHull_min (range_subset_iff.mpr hx) (convex_ball x.val (r x))).trans (hb x)

private lemma defect_cocycle {a : SF n p} {b : SF n q} (even : (-1:ℚ)^q = 1)
    (da : ∀ x ∈ X, extDeriv a.val x = 0) (db : ∀ x ∈ X, extDeriv b.val x = 0) :
    Cocycle X (defect b p a) := by
  intro c hc
  apply fits_extend ((defect b p a).comp (boundary (q+p))) 0 _ hc
  intro s hs
  have e : EqOn (dSF n p a).val (0 : SF n (p+1)).val X := fun _ hx => da _ hx
  rw [LinearMap.comp_apply,← defect_bound a b even db hs,defect_eq b e hs,map_zero]

end Review06.Polar
end


-- ProductOnOpen
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}


open Review06.Rham Review06.SimplexStokes
open FiniteCycleTemplates.W863PrismSupport (sum_on_support)

variable {X U : Set (HSpace n)}

private lemma correction_kills {a : SF n p} {b : SF n q} (T : Correction U b p)
    (da : ∀ x ∈ U, extDeriv a.val x = 0)
    {d : Chain (q+p) (HSpace n)} (small : ∀ s ∈ d.support, SmallCell U s) (z : IsCycle d) :
    defect b p a d = 0 := by
  rw [← T.kills a d z,sum_on_support,sum_on_support (T.D a)]
  apply Finset.sum_congr rfl
  intro s hs
  have H := small s hs
  rw [show Finsupp.single s (d s) = d s • pt s by simp [pt],map_smul,map_smul,
    T.exact a s H (fun x hx => da x (H.small hx))]

private theorem product_open {a : SF n p} {b : SF n q} (even : (-1:ℚ)^q = 1)
    (op : IsOpen U) (sub : X ⊆ U) (da : ∀ x ∈ U, extDeriv a.val x = 0)
    (db : ∀ x ∈ U, extDeriv b.val x = 0)
    {c : Chain (q+p) (HSpace n)} (hc : c ∈ smoothChains X (q+p)) (zc : IsCycle c) :
    ρ (cup a.val b.val) c = starP (ρ b.val) (ρ a.val) rfl c := by
  obtain ⟨d,_,zd,small,w,hw,bd⟩ := small_subdivide op sub hc zc
  have ec := defect_cocycle (a:=a) (b:=b) even da db w (local_sub sub hw)
  have ed := correction_kills (a:=a) (correction U b even db p) da small zd
  rw [bd,map_sub,ed,sub_zero,defect_val] at ec
  exact sub_eq_zero.mp ec

private lemma starP_loc {B D : Probe n q} {C E : Probe n p}
    (h : ∀ d ∈ smoothChains X q, B d = D d) (k : ∀ d ∈ smoothChains X p, C d = E d)
    {c} (hc : c ∈ smoothChains X (q+p)) :
    starP B C rfl c = starP D E rfl c := by
  apply fits_extend _ _ _ hc
  intro s hs
  rw [starP_pt,starP_pt,Tagged.front,Tagged.back,
    h _ (hs.sub (Tagged.first p q _ rfl)).chain,k _ (hs.sub (Tagged.last p q _ rfl)).chain]

end Review06.Polar
end


-- ProductOnVariety
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}


open Review06.Rham Review06.SimplexStokes
open PDCycle.Push (push_boundary)
open FiniteCycleTemplates.W863ProjectiveRetraction (exists_retraction)

variable {X U : Set (HSpace n)} {R : C(HSpace n,HSpace n)}

private def pullSF (dR : ContDiff ℝ ∞ R) (a : SF n p) : SF n p :=
  ⟨pulled R a.val,back_smooth dR a.sm⟩

private lemma pulled_cup (dR : ContDiff ℝ ∞ R) (a : SF n p) (b : SF n q) :
    pulled R (cup a.val b.val) = cup (pullSF dR a).val (pullSF dR b).val :=
  funext fun x => pull_wed (fderiv ℝ R x) (a.val (R x)) (b.val (R x))

private lemma pulled_rho (dR : ContDiff ℝ ∞ R) (a : AmbientForm (HSpace n) p)
    {c} (hc : c ∈ smoothChains U p) :
    ρ (pulled R a) c = ρ a (push R p c) := by
  have h : ChainIn U c ∧ IsSmoothChain c := hc
  rw [rho_val,rho_val]
  exact (period_push dR h.2 a).symm

private lemma pulled_fixed (dR : ContDiff ℝ ∞ R) (fixes : ∀ x ∈ X, R x = x)
    (a : AmbientForm (HSpace n) p) {c} (hc : c ∈ smoothChains X p) :
    ρ (pulled R a) c = ρ a c := by
  have h : ChainIn X c ∧ IsSmoothChain c := hc
  rw [pulled_rho dR a hc,mapped_fixed fixes h.1]

private lemma pulled_closed (op : IsOpen U) (dR : ContDiff ℝ ∞ R) (im : MapsTo R U X)
    (a : SF n p) (ha : Cocycle X (ρ a.val)) :
    ∀ x ∈ U, extDeriv (pullSF dR a).val x = 0 := by
  suffices h : EqOn (extDeriv (pullSF dR a).val) 0 U from fun x hx => h hx
  apply local_detect (diff_d (pullSF dR a).sm) (by exact contDiff_const) op
  intro c hc
  have h : ChainIn U c ∧ IsSmoothChain c := hc
  have hm : push R (p+1) c ∈ smoothChains X (p+1) :=
    ⟨mapped_inside im h.1,smooth_push dR h.2⟩
  have e := ha _ hm
  have t : boundary p (push R (p+1) c) = push R p (boundary p c) := push_boundary R c
  rw [t] at e
  rw [local_stokes (pullSF dR a).sm hc,rho_val (0 : AmbientForm (HSpace n) (p+1)),period_zero]
  exact (pulled_rho dR a.val (local_bound hc)).trans e

private theorem product_X (hx : SmoothProj n d X) (a : SF n p) (b : SF n q)
    (even : (-1:ℚ)^q = 1) (ha : Cocycle X (ρ a.val)) (hb : Cocycle X (ρ b.val))
    {c} (hc : c ∈ smoothChains X (q+p)) (zc : IsCycle c) :
    ρ (cup a.val b.val) c = starP (ρ b.val) (ρ a.val) rfl c := by
  obtain ⟨r,dr,fixes,U,op,sub,h⟩ := exists_retraction hx
  let R : C(HSpace n,HSpace n) := ⟨r,dr.continuous⟩
  have dR : ContDiff ℝ ∞ R := dr
  have z := product_open (a:=pullSF dR a) (b:=pullSF dR b) even op sub
    (pulled_closed op dR h a ha) (pulled_closed op dR h b hb) hc zc
  rw [← pulled_cup,pulled_fixed dR fixes _ hc] at z
  exact z.trans (starP_loc (fun _ h => pulled_fixed dR fixes b.val h)
    (fun _ h => pulled_fixed dR fixes a.val h) hc)

end Review06.Polar
end


-- SliceAndProjection
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}


open Review06.Rham Review06.SimplexStokes
variable {X : Set (HSpace n)}

private theorem slice_X (hx : SmoothProj n d X) (b : SF n q)
    (even : (-1:ℚ)^q = 1) (hb : Cocycle X (ρ b.val)) (rb : RatPeriods X (ρ b.val))
    {c : Chain (q+p) (HSpace n)} (hc : c ∈ smoothChains X (q+p)) (zc : IsCycle c) :
    ∃ u ∈ smoothChains X p, IsCycle u ∧ ∀ a : SF n p, Cocycle X (ρ a.val) →
      ρ a.val u = ρ (cup a.val b.val) c := by
  obtain ⟨u,hu,zu,eu⟩ := rational_slice hb rb hc zc
  exact ⟨u,hu,zu,fun a ha => (eu _ ha).trans (product_X hx a b even ha hb hc zc).symm⟩

private lemma starP_right {B : Probe n q} (hB : Cocycle X B) {C C' : Probe n p}
    (hC : ∀ c ∈ smoothChains X p, IsCycle c → C c = C' c)
    {c : Chain (q+p) (HSpace n)} (sc : c ∈ smoothChains X (q+p)) (zc : IsCycle c) :
    starP B C rfl c = starP B C' rfl c := by
  cases p with
  | zero =>
    apply fits_extend _ _ _ sc
    intro s hs
    rw [starP_pt,starP_pt,Tagged.back,hC _ (hs.sub (Tagged.last 0 q (q+0) rfl)).chain True.intro]
  | succ p =>
    obtain ⟨D,hd⟩ := exact_probe (U:=X) (C-C') (fun c hc z => sub_eq_zero.mpr (hC c hc z))
    have hb : starP (B.comp (boundary q)) D (by omega : q+1+p=q+(p+1)) c = 0 := by
      apply fits_extend _ 0 _ sc
      intro s hs
      rw [starP_pt,LinearMap.comp_apply,Tagged.front,hB _ (hs.sub
        (Tagged.first p (q+1) _ (by omega))).chain,mul_zero,LinearMap.zero_apply]
    have hc : (starP B C rfl - starP B C' rfl) c =
        starP B (D.comp (boundary p)) rfl c := by
      apply fits_extend _ _ _ sc
      intro s hs
      have h := hd _ (hs.sub (Tagged.last (p+1) q _ rfl)).chain
      rw [LinearMap.sub_apply] at h
      rw [LinearMap.sub_apply,starP_pt,starP_pt,starP_pt,LinearMap.comp_apply,Tagged.back,← h,sub_mul]
    rw [LinearMap.sub_apply] at hc
    have z := starP_boundary B D rfl c
    change boundary (q+p) c = 0 at zc
    rw [zc,map_zero,hb,zero_add,eq_comm,smul_eq_zero] at z
    exact sub_eq_zero.mp (hc.trans (z.resolve_left (by simp)))

private lemma cocycle_post {B : Probe n q} (hB : Cocycle X B) (f : ℂ →ₗ[ℚ] ℂ) :
    Cocycle X (f.comp B) := by
  intro c hc
  rw [LinearMap.comp_apply,hB c hc,map_zero]

private lemma rational_mul_right {B : Probe n q} (hB : Cocycle X B) {C : Probe n p}
    (hC : RatPeriods X C) (f : ℂ →ₗ[ℚ] ℂ) {c : Chain (q+p) (HSpace n)}
    (sc : c ∈ smoothChains X (q+p)) (zc : IsCycle c) :
    starP (f.comp B) C rfl c = f (starP B C rfl c) := by
  obtain ⟨π,hπ⟩ := realProjection
  let D := inclusion.comp (π.comp C)
  have hD : ∀ c ∈ smoothChains X p, IsCycle c → C c = D c := by
    intro a ha za
    obtain ⟨r,hr⟩ := hC a ha za
    simp only [D,LinearMap.comp_apply,hr,hπ,incl_rat]
  rw [starP_right (cocycle_post hB f) hD sc zc,starP_right hB hD sc zc]
  apply fits_extend _ (f.comp (starP B D rfl)) _ sc
  intro s _
  rw [LinearMap.comp_apply,starP_pt,starP_pt,LinearMap.comp_apply]
  simp only [LinearMap.comp_apply,incl_rat,← Rat.smul_def,map_smul]

end Review06.Polar
end


-- OmegaEvaluation
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}


open ContinuousAlternatingMap
private def oneAt (n : ℕ) : AtForm n 0 :=
  ContinuousAlternatingMap.constOfIsEmpty ℝ (HSpace n) (Fin 0) 1

private def eps (v : HSpace n) (a : AtForm n p) := cr (metricL v) a

private lemma eps_one_val (v : HSpace n) (w : Fin 1 → HSpace n) :
    eps v (oneAt n) w = (metric v (w 0) : ℂ) := by
  rw [eps,cr_val]
  simp [oneAt,metricL_val,Complex.real_smul]

private lemma eps2_val (v u : HSpace n) (w : Fin 2 → HSpace n) :
    eps v (eps u (oneAt n)) w =
      ((metric v (w 0) * metric u (w 1) - metric v (w 1) * metric u (w 0) : ℝ) : ℂ) := by
  rw [eps,cr_val,Fin.sum_univ_two,eps_one_val,eps_one_val]
  simp [metricL_val,Complex.real_smul,Fin.removeNth,sub_eq_add_neg]

private def omegaRaw (x : HSpace n) : AtForm n 2 :=
  (2:ℝ)⁻¹ • ∑ j : Index n, eps (unitVector n j) (eps (turn x (unitVector n j)) (oneAt n))

private lemma frame_turn_sum (x v w : HSpace n) :
    ∑ j, metric (unitVector n j) v * metric (turn x (unitVector n j)) w = metric (turn x v) w := by
  let l := (metricL w).comp ((turn x).restrictScalars ℝ)
  have e := congrArg l (unit_sum v)
  simp only [_root_.map_sum,map_smul] at e
  simp only [l,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars',metricL_val,smul_eq_mul] at e
  simpa only [metric_comm w] using e

private lemma omegaRaw_val (x : HSpace n) (w : Fin 2 → HSpace n) :
    omegaRaw x w = (((2:ℝ)⁻¹ * (metric (turn x (w 0)) (w 1) -
      metric (turn x (w 1)) (w 0)) : ℝ) : ℂ) := by
  rw [omegaRaw,ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.sum_apply]
  simp only [eps2_val,← Complex.ofReal_sum,Finset.sum_sub_distrib,frame_turn_sum,
    Complex.real_smul,Complex.ofReal_mul]

private lemma omegaRaw_herm {x : HSpace n} (hx : Herm x) (w : Fin 2 → HSpace n) :
    omegaRaw x w = (metric (turn x (w 0)) (w 1) : ℂ) := by
  rw [omegaRaw_val,metric_skew hx (w 1),metric_comm (w 1)]
  congr 1
  ring

end Review06.Polar
end


-- OmegaClosed
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}


private def spinPair (u w : HSpace n) : HSpace n →L[ℝ] ℝ :=
  (metricL w).comp (((ContinuousLinearMap.apply ℂ (HSpace n) u).comp
    (turnFamily n)).restrictScalars ℝ)

private lemma spinPair_val (u w x : HSpace n) : spinPair u w x = metric (turn x u) w :=
  metric_comm _ _

private def omegaMap (n : ℕ) : HSpace n →L[ℝ] AtForm n 2 :=
  LinearMap.toContinuousLinearMap {
    toFun := omegaRaw
    map_add' := by
      intro x y
      apply ContinuousAlternatingMap.ext
      intro w
      simp only [ContinuousAlternatingMap.add_apply,omegaRaw_val,← spinPair_val,map_add,
        Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_add]
      ring
    map_smul' := by
      intro r x
      apply ContinuousAlternatingMap.ext
      intro w
      simp only [RingHom.id_apply,ContinuousAlternatingMap.smul_apply,omegaRaw_val,← spinPair_val,
        map_smul,smul_eq_mul,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_sub]
      ring }

private def omegaSF (n : ℕ) : SF n 2 := ⟨omegaRaw,show Smooth (omegaRaw (n:=n)) from (omegaMap n).contDiff⟩

variable {A : Variety} (R : Ret A) {x : HSpace A.N}

private lemma omega_horizontal (hx : x ∈ A.X) (u : HSpace A.N) (hu : Tan R x u)
    (w : Fin 2 → HSpace A.N) (hw : ∀ i, Tan R x (w i)) :
    omegaRaw u w = 0 := by
  rw [omegaRaw_val,covariant_complex R hx hu (hw _) (hw _),
    covariant_complex R hx hu (hw _) (hw _)]
  simp

private lemma omega_tangent_closed (hx : x ∈ A.X) (v : Fin 3 → HSpace A.N) (hv : ∀ i, Tan R x (v i)) :
    extDeriv omegaRaw x v = 0 := by
  change extDeriv (omegaMap A.N) x v = _
  rw [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply,(omegaMap A.N).hasFDerivAt.fderiv]
  apply Finset.sum_eq_zero
  intro i _
  rw [show omegaMap A.N (v i) (i.removeNth v) = 0 from
    omega_horizontal R hx _ (hv i) _ (fun j => hv (i.succAbove j)),smul_zero]

include R in
private lemma omega_closed : Closed A omegaRaw := by
  intro U g hg p hp v
  exact omega_tangent_closed R (hg.2.2 _ hp).2 _ (fun i => lift_tan R hg hp (v i))

end Review06.Polar
end


-- ProjectiveTrace
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}


private def trM (x : HSpace n) := ∑ i, x (i,i)

private lemma trM_comm (x y : HSpace n) : trM (matrixProd x y) = trM (matrixProd y x) := by
  simp only [trM,matrixProd]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma trM_sub (x y : HSpace n) : trM (x-y) = trM x - trM y := by
  simp only [trM,Pi.sub_apply,Finset.sum_sub_distrib]

private lemma trM_scale (t : ℂ) (x : HSpace n) : trM (t • x) = t * trM x := by
  simp only [trM,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]

private lemma trM_herm {v w : HSpace n} (hv : Herm v) (hw : Herm w) :
    (metric v w : ℂ) = trM (matrixProd v w) := by
  unfold Herm at hv hw
  have f : frob v w = trM (matrixProd v w) := by
    simp only [frob,trM,matrixProd,hv]
    rw [Finset.sum_comm]
  have g : star (frob v w) = frob v w := by
    simp only [frob,star_sum,star_mul,hv,hw]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [metric_formula,← f]
  rw [Complex.star_def] at g
  exact Complex.conj_eq_iff_re.mp g

variable {A : Variety} (R : Ret A) {x v w : HSpace A.N}

private lemma tan_herm (hx : x ∈ A.X) (hv : Tan R x v) : Herm v := by
  intro i j
  let l : HSpace A.N →L[ℝ] ℂ :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj (i,j))
  let k : HSpace A.N →L[ℝ] ℂ := ContinuousLinearMap.proj (j,i)
  have t : l ∘ R.f =ᶠ[𝓝 x] k ∘ R.f :=
    (R.into x hx).mono fun _ hy => Xherm R hy i j
  have d := R.sm.differentiable (by simp) x
  have z := t.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp x l.differentiableAt d,fderiv_comp x k.differentiableAt d,
    l.hasFDerivAt.fderiv,k.hasFDerivAt.fderiv] at z
  have h := DFunLike.congr_fun z v
  change l (fderiv ℝ R.f x v) = k (fderiv ℝ R.f x v) at h
  rw [show fderiv ℝ R.f x v = v from hv] at h
  exact h

private lemma symplectic_trace (hx : x ∈ A.X) (hv : Tan R x v) (hw : Tan R x w) :
    Complex.I * (metric (turn x v) w : ℂ) =
      trM (matrixProd x (matrixProd v w)) - trM (matrixProd x (matrixProd w v)) := by
  rw [trM_herm (tan_herm R hx (turn_tangent R hx hv)) (tan_herm R hx hw),turn_val,
    matrix_left_smul,mult_sub_l,trM_scale,trM_sub,mult_assoc,mult_assoc,
    trM_comm v (matrixProd x w),mult_assoc,← mul_assoc,Complex.I_mul_I]
  ring

end Review06.Polar
end


-- RankOneEntry
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}


variable {A : Variety} (R : Ret A) {x v w : HSpace A.N}
private abbrev Coord (n : ℕ) := Fin (n+1)

include R in
private lemma cross (hx : x ∈ A.X) (i j k l : Coord A.N) :
    x (i,j) * x (k,l) = x (i,l) * x (k,j) := by
  obtain ⟨U,g,hg,p,hp,rfl,_⟩ := tangent_chart R hx
  simp only [projPt,div_eq_mul_inv]
  ring

include R in
private lemma trM_X (hx : x ∈ A.X) : trM x = 1 := by
  obtain ⟨U,g,hg,p,hp,rfl,_⟩ := tangent_chart R hx
  simp only [trM,projPt,← Finset.sum_div]
  exact div_self (pairing_nonzero (hg.2.2 p hp).1)

include R in
private lemma sandwich (hx : x ∈ A.X) (y : HSpace A.N) :
    matrixProd x (matrixProd y x) = trM (matrixProd x y) • x := by
  funext ij
  obtain ⟨i,j⟩ := ij
  simp only [matrixProd,trM,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  linear_combination y (k,l) * cross R hx i k l j

include R in
private lemma crossed_entry (hx : x ∈ A.X) (v w : HSpace A.N) (i : Coord A.N) :
    matrixProd v (matrixProd x w) (i,i) * x (i,i) =
      matrixProd v x (i,i) * matrixProd x w (i,i) := by
  simp only [matrixProd,Finset.sum_mul,Finset.mul_sum]
  conv => rhs; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  linear_combination v (i,j) * w (k,i) * cross R hx j k i i

private lemma product_off (hx : x ∈ A.X) (hv : Tan R x v) (hw : Tan R x w) :
    matrixProd v w = trM (matrixProd x (matrixProd v w)) • x + matrixProd v (matrixProd x w) := by
  have h := off_commute (tan_off R hx hv) (tan_off R hx hw)
  have t : trM (matrixProd x (matrixProd v w)) • x = matrixProd x (matrixProd v w) := by
    rw [← sandwich R hx,← h,← mult_assoc,Xid R hx]
  rw [t,← mult_assoc,← mult_assoc,← matrix_left_add,
    show matrixProd x v + matrixProd v x = v from tan_off R hx hv]

private lemma entry_curvature (hx : x ∈ A.X) (hv : Tan R x v) (hw : Tan R x w) (i : Coord A.N) :
    (matrixProd v w (i,i) - matrixProd w v (i,i)) * x (i,i) -
        (v (i,i) * matrixProd x w (i,i) - w (i,i) * matrixProd x v (i,i)) =
      (Complex.I * (metric (turn x v) w : ℂ)) * x (i,i)^2 := by
  have f := congrFun (show matrixProd x v + matrixProd v x = v from tan_off R hx hv) (i,i)
  have g := congrFun (show matrixProd x w + matrixProd w x = w from tan_off R hx hw) (i,i)
  simp only [Pi.add_apply] at f g
  rw [symplectic_trace R hx hv hw]
  have m := congrFun (product_off R hx hv hw) (i,i)
  have n := congrFun (product_off R hx hw hv) (i,i)
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at m n
  rw [m,n]
  linear_combination crossed_entry R hx v w i - crossed_entry R hx w v i +
    matrixProd x w (i,i) * f - matrixProd x v (i,i) * g

end Review06.Polar
end


-- RegularLog
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}


open Complex
private def rightHalf (z : ℂ) : ℂ :=
  z + (1-z) * (Real.smoothTransition (2-4*z.re) : ℂ)

private lemma half_eq {z : ℂ} (h : 1/2 ≤ z.re) : rightHalf z = z := by
  have k : 2 - 4*z.re ≤ 0 := by linarith
  simp [rightHalf,Real.smoothTransition.zero_of_nonpos k]

private lemma half_pos_re (z : ℂ) : 0 < (rightHalf z).re := by
  by_cases h : 1/2 ≤ z.re
  · rw [half_eq h]; linarith
  by_cases h' : z.re ≤ 0
  · have k : 1 ≤ 2-4*z.re := by linarith
    simp [rightHalf,Real.smoothTransition.one_of_one_le k]
  simp only [rightHalf,add_re,mul_re,sub_re,one_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  exact add_pos_of_pos_of_nonneg (lt_of_not_ge h')
    (mul_nonneg (by linarith) (Real.smoothTransition.nonneg _))

private lemma half_ne (z : ℂ) : rightHalf z ≠ 0 := by
  intro e
  have p := half_pos_re z
  rw [e,zero_re] at p
  exact (lt_irrefl _ p)

private lemma half_smooth : ContDiff ℝ ∞ rightHalf := by
  have s : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have h : ContDiff ℝ ∞ (fun z : ℂ => (Real.smoothTransition (2-4*z.re) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (s.comp
      (contDiff_const.sub (contDiff_const.mul Complex.reCLM.contDiff)))
  exact contDiff_id.add ((contDiff_const.sub contDiff_id).mul h)

private lemma half_log : ContDiff ℝ ∞ (fun z : ℂ => log (rightHalf z)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  have hz : rightHalf z ∈ slitPlane := Or.inl (half_pos_re z)
  exact ((Complex.contDiffAt_log (n:=∞) hz).restrict_scalars ℝ).comp z half_smooth.contDiffAt

private def logNear (c z : ℂ) := log (rightHalf (z/c)) + log c

private lemma logNear_sm (c : ℂ) : ContDiff ℝ ∞ (logNear c) :=
  (half_log.comp (contDiff_id.div_const c)).add contDiff_const

private lemma exp_logNear {c z : ℂ} (hc : c ≠ 0) (h : 1/2 < (z/c).re) :
    exp (logNear c z) = z := by
  rw [logNear,exp_add,exp_log (half_ne _),exp_log hc,half_eq h.le,div_mul_cancel₀ z hc]

private lemma logNear_deriv {c z : ℂ} (hc : c ≠ 0) (h : 1/2 < (z/c).re) (v : ℂ) :
    fderiv ℝ (logNear c) z v = v/z := by
  have hn : z ≠ 0 := by
    intro e
    subst z
    norm_num at h
  have e : (fun t => exp (logNear c t)) =ᶠ[𝓝 z] id := by
    filter_upwards [(isOpen_lt (continuous_const (y:=(1:ℝ)/2))
      (Complex.continuous_re.comp (continuous_id.div_const c))).mem_nhds h] with t ht
    exact exp_logNear hc ht
  have d := (logNear_sm c).differentiable (by simp) z
  have a := DFunLike.congr_fun (e.fderiv_eq (𝕜:=ℝ)) v
  rw [d.hasFDerivAt.cexp.fderiv,fderiv_id,ContinuousLinearMap.id_apply,
    _root_.smul_apply,exp_logNear hc h,smul_eq_mul] at a
  exact (eq_div_iff hn).mpr ((mul_comm _ _).trans a)

end Review06.Polar
end


-- ActivePatches
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}


open Complex
private def dia (x : HSpace n) (i : Coord n) := ((n+1:ℕ) : ℂ) * x (i,i)
private def Active (x : HSpace n) (i : Coord n) := 1/2 < (dia x i).re

private lemma dia_cont (i : Coord n) : Continuous (fun x : HSpace n => (dia x i).re) :=
  Complex.continuous_re.comp (continuous_const.mul (continuous_apply (i,i)))

private lemma active_open (i : Coord n) : IsOpen {x : HSpace n | Active x i} :=
  isOpen_lt continuous_const (dia_cont i)

private lemma active_ne {x : HSpace n} {i : Coord n} (h : Active x i) : x (i,i) ≠ 0 := by
  intro e
  norm_num [Active,dia,e] at h

private lemma inactive_zero {x : HSpace n} {i : Coord n} (e : x (i,i) = 0) :
    ∀ᶠ z in 𝓝 x, ¬ Active z i := by
  have hx : (dia x i).re < 1/2 := by simp [dia,e]
  filter_upwards [(isOpen_lt (dia_cont i) continuous_const).mem_nhds hx] with z hz
  exact not_lt.mpr (le_of_lt hz)

private def recip (x : HSpace n) (i : Coord n) :=
  ((n+1:ℕ) : ℂ) * (rightHalf (dia x i))⁻¹

private lemma recip_sm (i : Coord n) : ContDiff ℝ ∞ (fun x : HSpace n => recip x i) :=
  contDiff_const.mul ((half_smooth.comp
    (contDiff_const.mul (contDiff_apply ℝ ℂ (i,i)))).inv fun _ => half_ne _)

private lemma recip_eq {x : HSpace n} {i : Coord n} (h : Active x i) : recip x i = (x (i,i))⁻¹ := by
  rw [recip,half_eq h.le,dia,mul_inv,← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n : ((n+1:ℕ):ℂ) ≠ 0),one_mul]

private def Aligned (c z : ℂ) : Prop := c ≠ 0 ∧ 1/2 < (z/c).re

private lemma align_near {x : HSpace n} {i j : Coord n} (h : x (i,j) ≠ 0) :
    ∀ᶠ z in 𝓝 x, Aligned (x (i,j)) (z (i,j)) := by
  have hx : 1/2 < (x (i,j)/x (i,j)).re := by rw [div_self h]; norm_num
  have ct : Continuous (fun z : HSpace n => z (i,j)) := continuous_apply _
  have op : IsOpen {z : HSpace n | 1/2 < (z (i,j)/x (i,j)).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp
      (ct.div_const (x (i,j))))
  filter_upwards [op.mem_nhds hx] with z hz
  exact ⟨h,hz⟩

private def GoodAt (y x : HSpace n) : Prop :=
  ∀ i j : Coord n, Active x i → Active x j → Aligned (y (i,j)) (x (i,j))

private def patch (y : HSpace n) (i : Coord n) :=
  interior {x : HSpace n | Active x i ∧ GoodAt y x}

variable {A : Variety} (R : Ret A) {x : HSpace A.N}
include R in
private lemma cross_nonzero (hx : x ∈ A.X) {i j : Coord A.N} (hi : x (i,i) ≠ 0)
    (hj : x (j,j) ≠ 0) : x (i,j) ≠ 0 := by
  have t := mul_ne_zero hi hj
  rw [cross R hx] at t
  exact left_ne_zero_of_mul t

include R in
private lemma exists_active (hx : x ∈ A.X) : ∃ i, Active x i := by
  by_contra! h
  have z : ∑ i, (dia x i).re = ((A.N+1:ℕ) : ℝ) := by
    rw [← Complex.re_sum]
    simp only [dia,← Finset.mul_sum,show ∑ i, x (i,i) = 1 from trM_X R hx,mul_one,Complex.natCast_re]
  have t := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => (show (dia x i).re ≤ 1/2 from le_of_not_gt (h i)))
  rw [z,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at t
  push_cast at t
  linarith [Nat.cast_nonneg (α:=ℝ) A.N]

include R in
private lemma good_at (hx : x ∈ A.X) : ∀ᶠ z in 𝓝 x, GoodAt x z := by
  unfold GoodAt
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hi : x (i,i) = 0
  · exact (inactive_zero hi).mono fun _ h a _ => (h a).elim
  by_cases hj : x (j,j) = 0
  · exact (inactive_zero hj).mono fun _ h _ a => (h a).elim
  exact (align_near (cross_nonzero R hx hi hj)).mono fun _ h _ _ => h

include R in
private lemma self_patch (hx : x ∈ A.X) {i} (hi : Active x i) : x ∈ patch x i :=
  mem_interior_iff_mem_nhds.mpr (Filter.inter_mem ((active_open i).mem_nhds hi) (good_at R hx))

end Review06.Polar
end


-- LocalConnection
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}


private def rowL (i : Coord n) (x : HSpace n) : HSpace n →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => matrixProd x v (i,i)
    map_add' := fun v w => congrFun (matrix_right_add x v w) (i,i)
    map_smul' := fun t v => congrFun (matrix_right_smul t x v) (i,i) }

private def columnL (i : Coord n) (v : HSpace n) : HSpace n →L[ℝ] ℂ :=
  (LinearMap.toContinuousLinearMap ({
    toFun := fun x => matrixProd x v (i,i)
    map_add' := fun x y => congrFun (matrix_left_add x y v) (i,i)
    map_smul' := fun t x => congrFun (matrix_left_smul t x v) (i,i) } :
    HSpace n →ₗ[ℂ] ℂ)).restrictScalars ℝ

private def conn (i : Coord n) : AmbientForm (HSpace n) 1 :=
  fun x => recip x i •
    ContinuousAlternatingMap.ofSubsingleton ℝ (HSpace n) ℂ (0:Fin 1) ((rowL i x).restrictScalars ℝ)

private lemma conn_val (i : Coord n) (x : HSpace n) (v : Fin 1 → HSpace n) :
    conn i x v = recip x i * matrixProd x (v 0) (i,i) := rfl

private lemma conn_smooth (i : Coord n) : Smooth (conn i) := by
  apply from_evaluations
  intro v
  exact (recip_sm i).mul (columnL i (v 0)).contDiff

private lemma conn_ok {x : HSpace n} {i : Coord n} (h : Active x i) (v : Fin 1 → HSpace n) :
    conn i x v = matrixProd x (v 0) (i,i) / x (i,i) := by
  rw [conn_val,recip_eq h,div_eq_mul_inv,mul_comm]

private lemma conn_deriv {x : HSpace n} {i : Coord n} (h : Active x i)
    (v : HSpace n) (w : Fin 1 → HSpace n) :
    (fderiv ℝ (conn i) x v) w =
      (matrixProd v (w 0) (i,i) * x (i,i) - v (i,i) * matrixProd x (w 0) (i,i)) /
      x (i,i)^2 := by
  let f : HSpace n → ℂ := fun y => conn i y w
  let k : HSpace n →L[ℝ] ℂ := ContinuousLinearMap.proj (i,i)
  have d : DifferentiableAt ℝ f x :=
    ((recip_sm i).mul (columnL i (w 0)).contDiff).differentiable (by simp) _
  have e : (fun y => k y * f y) =ᶠ[𝓝 x] (columnL i (w 0)) := by
    filter_upwards [(active_open i).mem_nhds h] with y hy
    change y (i,i) * conn i y w = matrixProd y (w 0) (i,i)
    rw [conn_ok hy,mul_div_cancel₀ _ (active_ne hy)]
  have a := DFunLike.congr_fun (e.fderiv_eq (𝕜:=ℝ)) v
  rw [fderiv_fun_mul k.differentiableAt d,k.hasFDerivAt.fderiv,(columnL _ _).hasFDerivAt.fderiv] at a
  change x (i,i) * fderiv ℝ (fun y => conn i y w) x v + conn i x w * v (i,i) =
    matrixProd v (w 0) (i,i) at a
  rw [eval_const (conn_smooth i),conn_ok h] at a
  have nz := active_ne h
  field_simp at a ⊢
  linear_combination a

end Review06.Polar
end


-- GaugeTransition
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}


variable {A : Variety} (R : Ret A) {x v : HSpace A.N}
include R in
private lemma off_entry_right (hx : x ∈ A.X) (v : HSpace A.N) (i j : Coord A.N) :
    matrixProd v x (i,j) * x (i,i) = matrixProd v x (i,i) * x (i,j) := by
  simp only [matrixProd,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc,cross R hx k j i i,← mul_assoc]

include R in
private lemma off_entry_left (hx : x ∈ A.X) (v : HSpace A.N) (i j : Coord A.N) :
    matrixProd x v (i,j) * x (j,j) = matrixProd x v (j,j) * x (i,j) := by
  simp only [matrixProd,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  linear_combination v (k,j) * cross R hx i k j j

private lemma gauge_derivative (hx : x ∈ A.X) (hv : Tan R x v) {i j : Coord A.N}
    (hi : x (i,i) ≠ 0) (hj : x (j,j) ≠ 0) (hij : x (i,j) ≠ 0) :
    v (i,j) / x (i,j) - v (i,i) / x (i,i) =
      matrixProd x v (j,j) / x (j,j) - matrixProd x v (i,i) / x (i,i) := by
  have t := congrFun (show matrixProd x v + matrixProd v x = v from tan_off R hx hv) (i,j)
  have u := congrFun (show matrixProd x v + matrixProd v x = v from tan_off R hx hv) (i,i)
  simp only [Pi.add_apply] at t u
  rw [← t,← u]
  field_simp
  linear_combination x (i,i) * off_entry_left R hx v i j + x (j,j) * off_entry_right R hx v i j

private def ratio (x : HSpace n) (i j : Coord n) := x (i,j) / x (i,i)

include R in
private lemma ratio_mul (hx : x ∈ A.X) {i j k : Coord A.N}
    (hi : x (i,i) ≠ 0) (hj : x (j,j) ≠ 0) :
    ratio x i j * ratio x j k = ratio x i k := by
  unfold ratio
  field_simp
  exact (cross R hx i j j k).trans (mul_comm _ _)

end Review06.Polar
end


-- ChartLogarithm
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}


open Complex Review06.Rham Review06.SimplexStokes

private def zform (f : HSpace n → ℂ) : AmbientForm (HSpace n) 0 :=
  fun x => f x • oneAt n

private lemma zform_smooth {f : HSpace n → ℂ} (h : ContDiff ℝ ∞ f) : Smooth (zform f) :=
  h.smul contDiff_const

private lemma zform_val (f : HSpace n → ℂ) (x : HSpace n) (v : Fin 0 → HSpace n) :
    zform f x v = f x := by
  change f x * 1 = _
  rw [mul_one]

private lemma zform_deriv {f : HSpace n → ℂ} (h : ContDiff ℝ ∞ f) (x : HSpace n) (v : Fin 1 → HSpace n) :
    extDeriv (zform f) x v = fderiv ℝ f x (v 0) := by
  rw [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_one,
    Fin.val_zero,pow_zero,one_smul,← eval_const (zform_smooth h)]
  simp only [zform_val]

private def vertex (s : Simplex 0 (HSpace n)) := s (_root_.stdSimplex.vertex (0 : Fin 1))

private lemma zform_period (f : HSpace n → ℂ) {s : Simplex 0 (HSpace n)} (h : IsSmoothSimplex s) :
    ρ (zform f) (pt s) = f (vertex s) := by
  have t : ∀ x : BarySimplex 0, s x = vertex s := by
    intro x
    apply congrArg s
    apply Subtype.ext
    funext i
    have h1 := x.property.2
    have h2 := (_root_.stdSimplex.vertex (0:Fin 1) : BarySimplex 0).property.2
    rw [Fin.sum_univ_one] at h1 h2
    rw [show i = 0 from Fin.ext (by omega)]
    exact h1.trans h2.symm
  have e : EqOn (zform f) (fun _ => zform f (vertex s)) (range s) := by
    rintro _ ⟨x,rfl⟩
    exact congrArg _ (t x)
  have hs : Fits (range s) s := ⟨fun x => mem_range_self x,h⟩
  rw [rho_eq e hs.chain,const_period,zform_val]

private def logSlot (y : HSpace n) (i j : Coord n) (x : HSpace n) := logNear (y (i,j)) (x (i,j))

private lemma logSlot_sm (y : HSpace n) (i j : Coord n) : ContDiff ℝ ∞ (logSlot y i j) :=
  (logNear_sm _).comp (contDiff_apply ℝ ℂ (i,j))

private lemma logSlot_der {x y : HSpace n} {i j : Coord n} (h : Aligned (y (i,j)) (x (i,j)))
    (v : HSpace n) : fderiv ℝ (logSlot y i j) x v = v (i,j) / x (i,j) := by
  let P : HSpace n →L[ℝ] ℂ := ContinuousLinearMap.proj (i,j)
  change fderiv ℝ (logNear (y (i,j)) ∘ P) x v = _
  rw [fderiv_comp x ((logNear_sm _).differentiable (by simp) _) P.differentiableAt,
    P.hasFDerivAt.fderiv,ContinuousLinearMap.comp_apply]
  exact logNear_deriv h.1 h.2 _

private def logRatio (y : HSpace n) (i j : Coord n) := logSlot y i j - logSlot y i i

private lemma logRatio_sm (y : HSpace n) (i j : Coord n) : ContDiff ℝ ∞ (logRatio y i j) :=
  (logSlot_sm _ _ _).sub (logSlot_sm _ _ _)

private lemma exp_logRatio {y x : HSpace n} (h : GoodAt y x) {i j}
    (hi : Active x i) (hj : Active x j) : exp (logRatio y i j x) = ratio x i j := by
  have a := h i j hi hj
  have b := h i i hi hi
  rw [logRatio,Pi.sub_apply,exp_sub,logSlot,logSlot,exp_logNear a.1 a.2,exp_logNear b.1 b.2]
  rfl

end Review06.Polar
end


-- CurvaturePeriod
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}


open Review06.Rham Review06.SimplexStokes
open Complex

private lemma scale_rho (t : ℂ) (a : AmbientForm (HSpace n) p) :
    ρ (t • a) = t • ρ a := by
  apply chain_ext
  intro s
  rw [LinearMap.smul_apply,rho_pt,rho_pt]
  simp only [simplexPeriod,Pi.smul_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul,
    MeasureTheory.integral_const_mul]

variable {A : Variety} (R : Ret A) {x : HSpace A.N}

private lemma rho_tangent {a b : Form A p} {s : Simplex p (HSpace A.N)} (hs : Fits A.X s)
    (h : ∀ t, ∀ v : Fin p → HSpace A.N, (∀ i, Tan R (s t) (v i)) →
      a (s t) v = b (s t) v) :
    ρ a (pt s) = ρ b (pt s) := by
  let F : C(HSpace A.N,HSpace A.N) := ⟨R.f,R.sm.continuous⟩
  have dF : ContDiff ℝ ∞ F := R.sm
  rw [← pulled_fixed dF R.fixed a hs.chain,← pulled_fixed dF R.fixed b hs.chain]
  apply rho_eq (U:=range s) _ (single_sm (fun t => mem_range_self t) hs.smooth 1)
  rintro y ⟨t,rfl⟩
  apply ContinuousAlternatingMap.ext
  intro v
  change a (R.f (s t)) (fun j => fderiv ℝ R.f (s t) (v j)) =
    b (R.f (s t)) (fun j => fderiv ℝ R.f (s t) (v j))
  rw [R.fixed _ (hs.inside t)]
  exact h t _ (fun j => image_tan R (hs.inside t) (v j))

private lemma curvature (hx : x ∈ A.X) {i} (h : Active x i) (v : Fin 2 → HSpace A.N)
    (hv : ∀ j, Tan R x (v j)) :
    extDeriv (conn i) x v = I * omegaRaw x v := by
  rw [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_two,
    conn_deriv h,conn_deriv h,omegaRaw_herm (Xherm R hx)]
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_one,pow_one,neg_one_smul,
    Fin.removeNth,show (0:Fin 2).succAbove 0 = 1 from rfl,
    show (1:Fin 2).succAbove 0 = 0 from rfl]
  have e := entry_curvature R hx (hv 0) (hv 1) i
  have nz := active_ne h
  field_simp
  linear_combination e

include R in
private lemma curvature_period {i : Coord A.N} {s : Simplex 2 (HSpace A.N)} (hs : Fits A.X s)
    (h : ∀ t, Active (s t) i) :
    ρ (conn i) (boundary 1 (pt s)) = I * ρ omegaRaw (pt s) := by
  have e : ρ (extDeriv (conn i)) (pt s) = ρ (I • omegaRaw) (pt s) :=
    rho_tangent R hs (fun t v hv => curvature R (hs.inside t) (h t) v hv)
  rw [← local_stokes (conn_smooth i) hs.chain,e,scale_rho,LinearMap.smul_apply,smul_eq_mul]

end Review06.Polar
end


-- GaugeExact
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}


open Complex Review06.Rham Review06.SimplexStokes
variable {A : Variety} (R : Ret A) {x y : HSpace A.N} {i j : Coord A.N}

private lemma exact_gauge (hx : x ∈ A.X) (g : GoodAt y x) (hi : Active x i) (hj : Active x j)
    (v : Fin 1 → HSpace A.N) (hv : ∀ k, Tan R x (v k)) :
    extDeriv (zform (logRatio y i j)) x v = (conn j - conn i) x v := by
  rw [zform_deriv (logRatio_sm _ _ _),logRatio,
    fderiv_sub ((logSlot_sm _ _ _).differentiable (by simp) x)
      ((logSlot_sm _ _ _).differentiable (by simp) x),_root_.sub_apply,
    logSlot_der (g i j hi hj),logSlot_der (g i i hi hi),
    Pi.sub_apply,ContinuousAlternatingMap.sub_apply,conn_ok hj,conn_ok hi]
  exact gauge_derivative R hx (hv 0) (active_ne hi) (active_ne hj)
    (cross_nonzero R hx (active_ne hi) (active_ne hj))

include R in
private lemma gauge_period {s : Simplex 1 (HSpace A.N)} (hs : Fits A.X s)
    (g : ∀ t, GoodAt y (s t)) (hi : ∀ t, Active (s t) i) (hj : ∀ t, Active (s t) j) :
    ρ (zform (logRatio y i j)) (boundary 0 (pt s)) =
      ρ (conn j) (pt s) - ρ (conn i) (pt s) := by
  have h := rho_tangent (a:=extDeriv (zform (logRatio y i j))) (b:=conn j - conn i) R hs
    (fun t => exact_gauge R (hs.inside t) (g t) (hi t) (hj t))
  rw [← local_stokes (zform_smooth (logRatio_sm _ _ _)) hs.chain,h,
    rho_sub (conn_smooth j) (conn_smooth i)]

end Review06.Polar
end


-- IntegerTurns
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}


open Review06.Rham Review06.SimplexStokes Complex
open FiniteCycleTemplates.W863PrismSupport (sum_on_support)

private def tau : ℂ := 2 * (Real.pi : ℂ) * I
private def Multiple (z : ℂ) := ∃ a : ℚ, z = (a:ℂ) * tau

private lemma multiple_exp {z w : ℂ} (h : exp z = exp w) : Multiple (z-w) := by
  obtain ⟨l,e⟩ := exp_eq_one_iff.mp (exp_eq_exp_iff_exp_sub_eq_one.mp h)
  exact ⟨l,by rw [e,Rat.cast_intCast]; rfl⟩

private lemma multiple_sum {ι : Type} (S : Finset ι) (z : ι → ℂ)
    (h : ∀ i ∈ S, Multiple (z i)) : Multiple (∑ i ∈ S, z i) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨r,hr⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨t,ht⟩ := ih fun j hj => h _ (Finset.mem_insert_of_mem hj)
    exact ⟨r+t,by rw [Finset.sum_insert hi,hr,ht,Rat.cast_add,add_mul]⟩

private lemma multiple_scale {z : ℂ} (h : Multiple z) (r : ℚ) : Multiple (r • z) := by
  obtain ⟨t,e⟩ := h
  exact ⟨r*t,by rw [e,Rat.smul_def,Rat.cast_mul,mul_assoc]⟩

private lemma multiple_chain (B : Probe n p) (c : Chain p (HSpace n))
    (h : ∀ s ∈ c.support, Multiple (B (pt s))) : Multiple (B c) := by
  rw [sum_on_support]
  apply multiple_sum
  intro s hs
  rw [show Finsupp.single s (c s) = c s • pt s by simp [pt],map_smul]
  exact multiple_scale (h _ hs) _

private lemma multiple_face (B : Probe n p) (s : Simplex (p+1) (HSpace n))
    (h : ∀ i, Multiple (B (pt (simplexFace s i)))) :
    Multiple (B (boundary p (pt s))) := by
  rw [bound_pt,map_sum]
  apply multiple_sum
  intro i _
  rw [map_smul]
  exact multiple_scale (h i) _

private def anchor (x : HSpace n) : Coord n :=
  if h : ∃ i, Active x i then h.choose else 0

private def chartOn (s : Simplex 1 (HSpace n)) : Coord n :=
  if h : ∃ i, ∀ t, Active (s t) i then h.choose else 0

private lemma chartOn_good {s : Simplex 1 (HSpace n)} {i} (h : ∀ t, Active (s t) i) :
    ∀ t, Active (s t) (chartOn s) := by
  have e : ∃ j, ∀ t, Active (s t) j := ⟨i,h⟩
  rw [chartOn,dif_pos e]
  exact e.choose_spec

private def phase (i : Coord n) : Probe n 0 :=
  Finsupp.linearCombination ℚ fun s => log (ratio (vertex s) (anchor (vertex s)) i)

private lemma phase_pt (i : Coord n) (s : Simplex 0 (HSpace n)) :
    phase i (pt s) = log (ratio (vertex s) (anchor (vertex s)) i) := by
  rw [phase,pt,Finsupp.linearCombination_single,one_smul]

private def edge : Probe n 1 :=
  Finsupp.linearCombination ℚ fun s => ρ (conn (chartOn s)) (pt s) -
    phase (chartOn s) (boundary 0 (pt s))

private lemma edge_pt (s : Simplex 1 (HSpace n)) :
    edge (pt s) = ρ (conn (chartOn s)) (pt s) - phase (chartOn s) (boundary 0 (pt s)) := by
  rw [edge,pt,Finsupp.linearCombination_single,one_smul]
  rfl

end Review06.Polar
end


-- CurvatureTurns
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}


open Review06.Rham Review06.SimplexStokes Complex
open FiniteCycleTemplates.W863SingularHomology (boundary_boundary)
variable {A : Variety} (R : Ret A) {x y : HSpace A.N} {i j : Coord A.N}

include R in
private lemma anchor_ok (hx : x ∈ A.X) : Active x (anchor x) := by
  have e := exists_active R hx
  rw [anchor,dif_pos e]
  exact e.choose_spec

include R in
private lemma ratio_ne (hx : x ∈ A.X) (hi : Active x i) (hj : Active x j) : ratio x i j ≠ 0 :=
  div_ne_zero (cross_nonzero R hx (active_ne hi) (active_ne hj)) (active_ne hi)

include R in
private lemma log_error (hx : x ∈ A.X) (hi : Active x i) (hj : Active x j) (g : GoodAt y x) :
    Multiple ((log (ratio x (anchor x) j) - log (ratio x (anchor x) i)) -
      logRatio y i j x) := by
  apply multiple_exp
  have k := anchor_ok R hx
  rw [exp_sub,exp_log (ratio_ne R hx k hj),exp_log (ratio_ne R hx k hi),
    exp_logRatio g hi hj,div_eq_iff (ratio_ne R hx k hi),mul_comm]
  exact (ratio_mul R hx (active_ne k) (active_ne hi)).symm

include R in
private lemma edge_error {s : Simplex 1 (HSpace A.N)} (hs : Fits A.X s)
    (hi : ∀ t, Active (s t) i) (g : ∀ t, GoodAt y (s t)) :
    Multiple (ρ (conn i) (pt s) - edge (pt s) - phase i (boundary 0 (pt s))) := by
  let j := chartOn s
  have hj : ∀ t, Active (s t) j := chartOn_good hi
  have t : Multiple ((phase j - phase i - ρ (zform (logRatio y i j))) (boundary 0 (pt s))) := by
    apply multiple_face
    intro k
    rw [LinearMap.sub_apply,LinearMap.sub_apply,phase_pt,phase_pt,
      zform_period _ (hs.face k).smooth]
    let u := _root_.stdSimplex.map k.succAbove (_root_.stdSimplex.vertex (0:Fin 1) : BarySimplex 0)
    exact log_error R (hs.inside u) (hi u) (hj u) (g u)
  rw [LinearMap.sub_apply,LinearMap.sub_apply,gauge_period R hs g hi hj] at t
  rw [edge_pt]
  convert t using 1
  dsimp only [j]
  ring

include R in
private lemma local_turn {s : Simplex 2 (HSpace A.N)} (hs : Fits A.X s)
    (h : ∀ t, s t ∈ patch y i) :
    Multiple (I * ρ omegaRaw (pt s) - edge (boundary 1 (pt s))) := by
  have a (t) : Active (s t) i ∧ GoodAt y (s t) := interior_subset (s:={x | Active x i ∧ GoodAt y x}) (h t)
  have m : Multiple ((ρ (conn i) - edge - (phase i).comp (boundary 0) : Probe A.N 1)
      (boundary 1 (pt s))) := by
    apply multiple_face
    intro k
    exact edge_error (i:=i) (y:=y) R (hs.face k)
      (fun t => (a (_root_.stdSimplex.map k.succAbove t)).1)
      (fun t => (a (_root_.stdSimplex.map k.succAbove t)).2)
  rw [LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.comp_apply,boundary_boundary,map_zero,
    sub_zero,curvature_period R hs (fun t => (a t).1)] at m
  exact m

end Review06.Polar
end


-- OmegaRational
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}


open Review06.Rham Review06.SimplexStokes Complex
open FiniteCycleTemplates.W863RegisteredSubdivision
open FiniteCycleTemplates.W863SmallChains
open scoped Function

variable {A : Variety}

private lemma agree_rho {a b : Form A p} (h : Agree A a b) {c} (hc : c ∈ smoothChains A.X p) :
    ρ a c = ρ b c := by
  have e := LinearMap.congr_fun (agree_integrate h) (⟨c,hc⟩ : Cq A p)
  rw [integrate_apply,integrate_apply] at e
  exact (rho_val _ _).trans (e.trans (rho_val _ _).symm)

private lemma closed_cocycle {a : Form A p} (ha : Smooth a) (h : Closed A a) :
    Cocycle A.X (ρ a) := by
  intro c hc
  have e : Agree A (extDeriv a) 0 := h
  rw [← local_stokes ha hc,agree_rho e hc,rho_val,period_zero]

variable (R : Ret A)
include R in
private lemma omega_cocycle : Cocycle A.X (ρ omegaRaw) :=
  closed_cocycle (omegaSF _).sm (omega_closed R)

include R in
private theorem omega_turn {c} (hc : c ∈ smoothChains A.X 2) (zc : IsCycle c) :
    Multiple (I * ρ omegaRaw c) := by
  let F : ↥A.X → Set (HSpace A.N) := fun y => patch y.val (anchor y.val)
  have op : ∀ i, IsOpen (F i) := fun _ => isOpen_interior
  have cover : ∀ s ∈ c.support, ∀ x, ∃ i, s x ∈ F i := by
    intro s hs y
    have h := (fits_on hc hs).inside y
    exact ⟨⟨s y,h⟩,self_patch R h (anchor_ok R h)⟩
  obtain ⟨N,tiny⟩ := eventually_subordinate c F op cover
  let d := (subdivision 2)^[N] c
  obtain ⟨hd,w,hw,e⟩ := smooth_iterate hc zc N
  have z : boundary 1 d = 0 := iterate_cycle N c zc
  have t := omega_cocycle R _ hw
  rw [e,map_sub,sub_eq_zero] at t
  have h : Multiple ((I • ρ (omegaRaw (n:=A.N)) - edge.comp (boundary 1) : Probe A.N 2) d) := by
    apply multiple_chain
    intro s hs
    obtain ⟨x,hx⟩ := (mem_small F d).mp (tiny N le_rfl) s hs
    exact local_turn (i:=anchor x.val) (y:=x.val) R (fits_on hd hs) hx
  rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.comp_apply,z,map_zero,
    sub_zero] at h
  exact t.symm ▸ h

private def normalization : ℝ := 2 * Real.pi
private lemma normalization_pos : 0 < normalization := by unfold normalization; positivity
private lemma normalization_ne : normalization ≠ 0 := normalization_pos.ne'

private def omegaQ (n : ℕ) : SF n 2 := normalization⁻¹ • omegaSF n

include R in
private theorem omega_periods : RatPeriods A.X (ρ (omegaQ A.N).val) := by
  intro c hc zc
  obtain ⟨r,hr⟩ := omega_turn R hc zc
  have e : ρ (omegaQ A.N).val c = ((normalization:ℂ))⁻¹ * ρ omegaRaw c := by
    have s : (omegaQ A.N).val = ((normalization : ℂ))⁻¹ • (omegaRaw (n:=A.N)) := by
      rw [← Complex.ofReal_inv]
      exact (Complex.coe_smul (normalization⁻¹) (omegaRaw (n:=A.N))).symm
    rw [s,scale_rho,LinearMap.smul_apply,smul_eq_mul]
  refine ⟨r,e.trans ?_⟩
  have nz : (normalization:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr normalization_ne
  rw [mul_comm,← div_eq_mul_inv,div_eq_iff nz]
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [hr,tau,normalization,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

end Review06.Polar
end


-- CocycleRealization
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}


open Review06.Rham Review06.SimplexStokes
open PDCycle.Push (push_boundary)
open FiniteCycleTemplates.W863ProjectiveRetraction (exists_retraction)
open FiniteCycleTemplates.PairCompact (projective_compact)

variable {X U : Set (HSpace n)} {R : C(HSpace n,HSpace n)}

private lemma represents_on (cx : IsCompact X) (op : IsOpen U) (sub : X ⊆ U)
    (h : MapsTo R U X) (fixes : ∀ x ∈ X, R x = x) (dR : ContDiff ℝ ∞ R)
    (L : Probe n q) (cl : Cocycle X L) :
    ∃ a : SF n q, Cocycle X (ρ a.val) ∧
      ∀ c ∈ smoothChains X q, IsCycle c → ρ a.val c = L c := by
  let B : Probe n q := L.comp (push R q)
  have test : BoundaryTest U 0 B := by
    intro b ib
    have hc : ChainIn U b ∧ IsSmoothChain b := ib
    have e := cl (push R (q+1) b) ⟨mapped_inside h hc.1,smooth_push dR hc.2⟩
    have s : boundary q (push R (q+1) b) = push R q (boundary q b) := push_boundary R b
    rw [s] at e
    rw [rho_val,period_zero]
    exact e.symm
  obtain ⟨V,a,ov,xv,vu,da,r⟩ := compact_comparison n q U X op cx sub 0 B contDiff_const test
  have eq := r.deriv (test.subset vu) ov contDiff_const da
  let b : SF n q := ⟨a,da⟩
  have z : ∀ x ∈ X, extDeriv b.val x = 0 := fun _ ix => eq (xv ix)
  refine ⟨b,rho_d_zero (a:=b) z,?_⟩
  intro c ic zc
  have e := r c (local_sub xv ic) zc
  have hc : ChainIn X c ∧ IsSmoothChain c := ic
  exact e.symm.trans (congrArg L (mapped_fixed fixes hc.1))

private theorem represents (hx : SmoothProj n d X) (L : Probe n q) (cl : Cocycle X L) :
    ∃ a : SF n q, Cocycle X (ρ a.val) ∧
      ∀ c ∈ smoothChains X q, IsCycle c → ρ a.val c = L c := by
  obtain ⟨r,dr,fixes,U,op,sub,h⟩ := exists_retraction hx
  let R : C(HSpace n,HSpace n) := ⟨r,dr.continuous⟩
  exact represents_on (R:=R) (projective_compact hx.1) op sub h fixes dr L cl

private lemma cocycle_closed (a : SF A.N q) (h : Cocycle A.X (ρ a.val)) : Closed A a.val := by
  refine form_closed stokes a.sm (fun c => ?_)
  rw [integrate_apply,bd_val,← rho_val]
  exact h _ c.property

private lemma rho_zero_restrict (a : SF A.N q)
    (h : ∀ c ∈ smoothChains A.X q, ρ a.val c = 0) : Vanish A a.val := by
  apply vanish_of_zero a.sm
  intro c
  rw [integrate_apply,← rho_val]
  exact h _ c.property

end Review06.Polar
end


-- CyclePeriods
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

open Review06.Rham Review06.SimplexStokes Review06.Kahler.Mean

private structure ClosedChain (A : Variety) (q : ℕ) where
  val : Chain q (HSpace A.N)
  sm : val ∈ smoothChains A.X q
  cyc : IsCycle val

private def periodsAt (u : Ω A q) (t : ClosedChain A q) := ρ (rep u) t.val

private lemma periodsAt_mark {a : Form A q} (ha : Smooth a) (t : ClosedChain A q) :
    periodsAt (mark A ha) t = ρ a t.val :=
  agree_rho ((mark_eq _ _).mp (rep_mark (mark A ha))) t.sm

private def readPeriod (t : ClosedChain A q) : Ω A q →ₗ[ℝ] ℂ where
  toFun u := periodsAt u t
  map_add' u v := by
    obtain ⟨a,ha,rfl⟩ := exists_mark u
    obtain ⟨b,hb,rfl⟩ := exists_mark v
    rw [← mark_add,periodsAt_mark,periodsAt_mark,periodsAt_mark,rho_add ha hb]
  map_smul' r u := by
    obtain ⟨a,ha,rfl⟩ := exists_mark u
    rw [← mark_scale,periodsAt_mark,periodsAt_mark,← Complex.coe_smul r a,scale_rho,
      LinearMap.smul_apply,Complex.coe_smul]
    rfl

private lemma read_mark {a : Form A q} (ha : Smooth a) (t : ClosedChain A q) :
    readPeriod t (mark A ha) = ρ a t.val := periodsAt_mark ha t

private lemma read_der (t : ClosedChain A (q+1)) (u : Ω A q) : readPeriod t (e u) = 0 := by
  obtain ⟨a,ha,rfl⟩ := exists_mark u
  have z : boundary q t.val = 0 := t.cyc
  rw [e_mark,read_mark,local_stokes ha t.sm,z,map_zero]

private lemma zero_periods_exact (u : Ω A (q+1)) (cl : e u = 0)
    (h : ∀ t, readPeriod t u = 0) : ∃ v : Ω A q, u = e v := by
  obtain ⟨a,ha,rfl⟩ := exists_mark u
  rw [e_mark,mark_zero] at cl
  obtain ⟨b,hb,h⟩ := (rham A.N A.d A.X A.smooth q).2 a ha cl
    (fun c hc sc zc => by
      have f := h ⟨c,⟨hc,sc⟩,zc⟩
      rw [read_mark,rho_val] at f
      exact f)
  refine ⟨mark A hb,?_⟩
  rw [e_mark,mark_eq]
  exact h

private lemma zero_periods_const (u : Ω A 0) (h : ∀ t, readPeriod t u = 0) : u = 0 := by
  obtain ⟨a,ha,rfl⟩ := exists_mark u
  apply (mark_zero _).mpr
  apply rho_zero_restrict (A:=A) ⟨a,ha⟩
  intro c hc
  have f := h ⟨c,hc,trivial⟩
  rw [read_mark] at f
  exact f

end Review06.Polar
end


-- HarmonicPeriods
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

open Review06.Rham Review06.SimplexStokes Review06.Kahler.Mean

variable {R : Ret A}

private def Harm (R : Ret A) (q : ℕ) := LinearMap.ker (fullLap R q)
private abbrev Harmonic (R : Ret A) (q : ℕ) := ↥(Harm R q)

private lemma harm_lap (u : Harmonic R q) : fullLap R q u.val = 0 := u.property

private lemma harm_d (u : Harmonic R q) : e u.val = 0 := by
  obtain ⟨I⟩ := has_mean R
  exact I.harmonic_closed _ (harm_lap u)

private lemma harm_delta (u : Harmonic R (q+1)) : codiff (lower R) q u.val = 0 := by
  obtain ⟨I⟩ := has_mean R
  have h := I.lap_pair u.val u.val
  rw [harm_lap u,I.ip_zero_left,harm_d u,I.ip_zero_left,neg_zero,zero_add] at h
  exact I.ip_zero _ (neg_eq_zero.mp h.symm)

private lemma harm_exact (u : Harmonic R (q+1)) (v : Ω A q) (h : u.val = e v) : u.val = 0 := by
  obtain ⟨I⟩ := has_mean R
  apply I.ip_zero
  calc I.ip u.val u.val = I.ip u.val (e v) := congrArg _ h
       _ = -I.ip (codiff (lower R) q u.val) v := by
         rw [I.ip_symm,I.green,I.ip_symm v]
       _ = 0 := by rw [harm_delta,I.ip_zero_left,neg_zero]

private lemma harm_inj {u v : Harmonic R q}
    (h : ∀ t, readPeriod t u.val = readPeriod t v.val) : u = v := by
  have z : ∀ t, readPeriod t (u-v).val = 0 := by
    intro t
    change readPeriod t (u.val - v.val) = 0
    rw [map_sub,h,sub_self]
  apply sub_eq_zero.mp
  apply Subtype.ext
  cases q with
  | zero => exact zero_periods_const (u-v).val z
  | succ q =>
    obtain ⟨w,hw⟩ := zero_periods_exact (u-v).val (harm_d _) z
    exact harm_exact (u-v) w hw

private lemma harm_of_closed (R : Ret A) (u : Ω A q) (cl : e u = 0) :
    ∃ v : Harmonic R q, ∀ t, readPeriod t v.val = readPeriod t u := by
  cases q with
  | zero =>
    have hz : fullLap R 0 u = 0 := by rw [fullLap,LinearMap.comp_apply,cl,map_zero]
    exact ⟨⟨u,hz⟩,fun _ => rfl⟩
  | succ q =>
    obtain ⟨I⟩ := has_mean R
    obtain ⟨w,hw⟩ := I.solve_exact (codiff (lower R) q u)
    have hz : fullLap R (q+1) (u - e w) = 0 := by
      rw [fullLap,LinearMap.add_apply,LinearMap.comp_apply,map_sub,cl,ee,sub_zero,map_zero,
        zero_add,map_sub,hw,sub_eq_zero]
      rfl
    refine ⟨⟨u - e w,hz⟩,fun t => ?_⟩
    change readPeriod t (u - e w) = _
    rw [map_sub,read_der,sub_zero]

private lemma closed_rep {u : Ω A q} (h : e u = 0) : Closed A (rep u) := by
  apply (mark_zero (smooth_der (rep_ok _))).mp
  rw [← e_mark (rep_ok u),rep_mark,h]

private lemma harm_represents (R : Ret A) (B : Probe A.N q) (cl : Cocycle A.X B) :
    ∃ v : Harmonic R q, ∀ t, readPeriod t v.val = B t.val := by
  obtain ⟨a,ca,pa⟩ := represents A.smooth B cl
  have e : e (mark A a.sm) = 0 := by
    rw [e_mark,mark_zero]
    exact cocycle_closed a ca
  obtain ⟨v,ev⟩ := harm_of_closed R _ e
  refine ⟨v,fun t => ?_⟩
  rw [ev,read_mark,pa _ t.sm t.cyc]

end Review06.Polar
end


-- PeriodProjection
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

open Review06.Rham Review06.SimplexStokes Review06.Kahler.Mean

variable {R : Ret A}

private def represented (u : Ω A q) : SF A.N q := ⟨rep u,rep_ok u⟩

private lemma period_rep (u : Ω A q) (t : ClosedChain A q) :
    ρ (represented u).val t.val = readPeriod t u := rfl

private lemma closed_harmonic (u : Harmonic R q) : Cocycle A.X (ρ (rep u.val)) :=
  closed_cocycle (rep_ok u.val) (closed_rep (harm_d u))

private lemma recode_exists (f : ℂ →ₗ[ℚ] ℂ) (u : Harmonic R q) :
    ∃ v : Harmonic R q, ∀ t, readPeriod t v.val = f (readPeriod t u.val) :=
  harm_represents R _ (cocycle_post (closed_harmonic u) f)

private def recodeFn (f : ℂ →ₗ[ℚ] ℂ) (u : Harmonic R q) : Harmonic R q :=
  (recode_exists f u).choose

private lemma recodeFn_apply (f : ℂ →ₗ[ℚ] ℂ) (u : Harmonic R q) (t : ClosedChain A q) :
    readPeriod t (recodeFn f u).val = f (readPeriod t u.val) :=
  (recode_exists f u).choose_spec _

private def recode (R : Ret A) (q : ℕ) (f : ℂ →ₗ[ℚ] ℂ) : Module.End ℚ (Harmonic R q) where
  toFun := recodeFn f
  map_add' u v := by
    apply harm_inj
    intro t
    change readPeriod t (recodeFn f (u+v)).val =
      readPeriod t ((recodeFn f u).val + (recodeFn f v).val)
    rw [recodeFn_apply,map_add,recodeFn_apply,recodeFn_apply]
    change f (readPeriod t (u.val+v.val)) = _
    rw [map_add,map_add]
  map_smul' r u := by
    apply harm_inj
    intro t
    change readPeriod t (recodeFn f (r • u)).val = readPeriod t (r • (recodeFn f u).val)
    have s : ∀ a : Ω A q, readPeriod t (r • a) = r • readPeriod t a :=
      fun a => map_smul ((readPeriod t).restrictScalars ℚ) r a
    rw [recodeFn_apply,s,recodeFn_apply]
    change f (readPeriod t (r • u.val)) = _
    rw [s,map_smul]

private lemma recode_apply (f : ℂ →ₗ[ℚ] ℂ) (u : Harmonic R q) (t : ClosedChain A q) :
    readPeriod t (recode R q f u).val = f (readPeriod t u.val) :=
  recodeFn_apply f u t

private def select (q : ℕ) : ℂ →ₗ[ℚ] ℂ :=
  if (-1:ℚ)^q = 1 then inclusion.comp realProjection.choose else 0

private lemma select_step (q : ℕ) : select (q+2) = select q := by
  simp [select,pow_add]

private lemma select_image (q : ℕ) (x : ℂ) : ∃ r : ℚ, select q x = (r:ℂ) := by
  unfold select
  split
  · exact ⟨_,incl_rat _⟩
  · exact ⟨0,by simp⟩

private lemma select_rat (ev : (-1:ℚ)^q = 1) (r : ℚ) : select q (r:ℂ) = (r:ℂ) := by
  rw [select,if_pos ev,LinearMap.comp_apply,realProjection.choose_spec,incl_rat]

private def rationalPart (R : Ret A) (q : ℕ) : Module.End ℚ (Harmonic R q) := recode R q (select q)

private lemma part_apply (u : Harmonic R q) (t : ClosedChain A q) :
    readPeriod t (rationalPart R q u).val = select q (readPeriod t u.val) :=
  recode_apply _ u t

private lemma part_fixed {u : Harmonic R q} (ev : (-1:ℚ)^q = 1)
    (h : RatPeriods A.X (ρ (rep u.val))) : rationalPart R q u = u := by
  apply harm_inj
  intro t
  obtain ⟨r,hr⟩ := h _ t.sm t.cyc
  change readPeriod t u.val = (r:ℂ) at hr
  rw [part_apply,hr,select_rat ev]

private lemma fixed_rat {u : Harmonic R q} (h : rationalPart R q u = u) :
    RatPeriods A.X (ρ (rep u.val)) := by
  intro c hc zc
  let t : ClosedChain A q := ⟨c,hc,zc⟩
  change ∃ r : ℚ, readPeriod t u.val = (r:ℂ)
  rw [← h,part_apply]
  exact select_image q _

end Review06.Polar
end


-- TangentSamples
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

open Review06.Kahler.Mean Review06.Rham Review06.SimplexStokes

variable (R : Ret A) (x : ↥A.X)

private def sampleFn (u : Ω A q) := plane R (rep u) x.val

private lemma sampleFn_mark {a : Form A q} (ha : Smooth a) :
    sampleFn R x (mark A ha) = plane R a x.val :=
  plane_value R x.property ((mark_eq _ _).mp (rep_mark (mark A ha)))

private def sample (q : ℕ) : Ω A q →ₗ[ℝ] AtForm A.N q where
  toFun := sampleFn R x
  map_add' u v := by
    obtain ⟨a,ha,rfl⟩ := exists_mark u
    obtain ⟨b,hb,rfl⟩ := exists_mark v
    rw [← mark_add,sampleFn_mark,sampleFn_mark,sampleFn_mark]
    rfl
  map_smul' t u := by
    obtain ⟨a,ha,rfl⟩ := exists_mark u
    rw [← mark_scale,sampleFn_mark,sampleFn_mark]
    rfl

private lemma sample_mark {a : Form A q} (ha : Smooth a) :
    sample R x q (mark A ha) = plane R a x.val := sampleFn_mark R x ha

private lemma sample_flat (u : Ω A q) :
    pullL (P R x.val) q (sample R x q u) = sample R x q u :=
  plane_double R x.property (rep u)

private lemma sample_zero {u : Ω A q} (h : ∀ x, sample R x q u = 0) : u = 0 := by
  obtain ⟨a,ha,rfl⟩ := exists_mark u
  rw [mark_zero]
  apply plane_zero R
  intro y hy
  exact (sample_mark R ⟨y,hy⟩ ha).symm.trans (h _)

private lemma sample_ext {u v : Ω A q}
    (h : ∀ x, sample R x q u = sample R x q v) : u = v :=
  sub_eq_zero.mp (sample_zero R (fun x => by rw [map_sub,h x,sub_self]))

private def mulClass (a : Ω A p) (b : Ω A q) : Ω A (q+p) :=
  mark A (cup_smooth (rep_ok a) (rep_ok b))

private lemma sample_mul (a : Ω A p) (b : Ω A q) :
    sample R x (q+p) (mulClass a b) = wed (sample R x q b) p (sample R x p a) := by
  rw [mulClass,sample_mark]
  exact pull_wed (P R x.val) (rep a x.val) (rep b x.val)

private lemma mulClass_mark {a : Form A p} {b : Form A q} (ha : Smooth a) (hb : Smooth b) :
    mulClass (mark A ha) (mark A hb) = mark A (cup_smooth ha hb) := by
  obtain ⟨S,dS,f,U,op,xu,m⟩ :=
    FiniteCycleTemplates.W863ProjectiveRetraction.exists_retraction A.smooth
  let R : Ret A := ⟨S,dS,f,fun x hx => Filter.mem_of_superset (op.mem_nhds (xu hx))
      (fun _ hy => m hy)⟩
  apply sample_ext R
  intro y
  rw [sample_mul,sample_mark,sample_mark,sample_mark]
  exact (pull_wed (P R y.val) (a y.val) (b y.val)).symm

private lemma period_mul (a : Ω A p) (b : Ω A q) (ev : (-1:ℚ)^q = 1)
    (ca : e a = 0) (cb : e b = 0) (t : ClosedChain A (q+p)) :
    readPeriod t (mulClass a b) = starP (ρ (rep b)) (ρ (rep a)) rfl t.val := by
  rw [mulClass,read_mark]
  exact product_X A.smooth (represented a) (represented b) ev
    (closed_cocycle (rep_ok a) (closed_rep ca)) (closed_cocycle (rep_ok b) (closed_rep cb))
    t.sm t.cyc

end Review06.Polar
end


-- RationalLefschetz
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

open Review06.Kahler.Mean Review06.Rham Review06.SimplexStokes

private lemma has_ret (A : Variety) : Nonempty (Ret A) := by
  obtain ⟨S,dS,f,U,op,xu,m⟩ :=
    FiniteCycleTemplates.W863ProjectiveRetraction.exists_retraction A.smooth
  exact ⟨⟨S,dS,f,fun x hx => Filter.mem_of_superset (op.mem_nhds (xu hx))
      (fun _ hy => m hy)⟩⟩

private def byForm (a : Ω A p) (q : ℕ) : Ω A q →ₗ[ℝ] Ω A (q+p) where
  toFun := mulClass a
  map_add' b c := by
    obtain ⟨R⟩ := has_ret A
    apply sample_ext R
    intro x
    rw [sample_mul,map_add,map_add,sample_mul,sample_mul,wed_add_b]
  map_smul' t b := by
    obtain ⟨R⟩ := has_ret A
    apply sample_ext R
    intro x
    rw [sample_mul,map_smul,map_smul,sample_mul,wed_scale_b]
    rfl

private def KForm (A : Variety) := mark A (omegaSF A.N).sm
private def KNorm (A : Variety) := mark A (omegaQ A.N).sm

private lemma KNorm_eq (A : Variety) : KNorm A = normalization⁻¹ • KForm A := rfl

private lemma kClosed (A : Variety) : e (KForm A) = 0 := by
  obtain ⟨R⟩ := has_ret A
  rw [KForm,e_mark,mark_zero]
  exact omega_closed R

private lemma knClosed (A : Variety) : e (KNorm A) = 0 := by
  rw [KNorm_eq,map_smul,kClosed,smul_zero]

private lemma kRat (A : Variety) : RatPeriods A.X (ρ (rep (KNorm A))) := by
  obtain ⟨R⟩ := has_ret A
  intro u hu zu
  change ∃ r : ℚ, readPeriod (⟨u,hu,zu⟩ : ClosedChain A 2) (KNorm A) = (r:ℂ)
  rw [KNorm,read_mark]
  exact omega_periods R _ hu zu

private def upK (A : Variety) (q : ℕ) := byForm (KForm A) q
private def upQ (A : Variety) (q : ℕ) := byForm (KNorm A) q

private lemma upQ_scale (a : Ω A q) : upQ A q a = normalization⁻¹ • upK A q a := by
  obtain ⟨R⟩ := has_ret A
  apply sample_ext R
  intro x
  change sample R x _ (mulClass (KNorm A) a) =
    sample R x _ (normalization⁻¹ • mulClass (KForm A) a)
  rw [KNorm_eq,map_smul,sample_mul,sample_mul,map_smul,map_smul]

private lemma up_mark {a : Form A q} (ha : Smooth a) :
    upK A q (mark A ha) = mark A (cup_smooth (omegaSF A.N).sm ha) :=
  mulClass_mark (omegaSF A.N).sm ha

private lemma rational_up {R : Ret A} (u : Harmonic R q) (t : ClosedChain A (q+2)) :
    readPeriod t (upQ A q (rationalPart R q u).val) =
      select (q+2) (readPeriod t (upQ A q u.val)) := by
  rw [select_step]
  by_cases ev : (-1:ℚ)^q = 1
  · let B := ρ (rep (KNorm A))
    have hB : Cocycle A.X B := closed_cocycle (rep_ok _) (closed_rep (knClosed A))
    let v := rationalPart R q u
    change readPeriod t (mulClass (KNorm A) v.val) =
      select q (readPeriod t (mulClass (KNorm A) u.val))
    rw [period_mul _ _ ev (knClosed A) (harm_d v),period_mul _ _ ev (knClosed A) (harm_d u)]
    apply Eq.trans _ (rational_mul_right (closed_harmonic u) (kRat A) (select q) t.sm t.cyc)
    apply starP_change B hB _ _ _ t.sm t.cyc
    intro c hc zc
    exact part_apply u ⟨c,hc,zc⟩
  · have hz : rationalPart R q u = 0 := by
      apply harm_inj
      intro s
      rw [part_apply,select,if_neg ev]
      exact (map_zero (readPeriod s)).symm
    rw [hz,select,if_neg ev,Submodule.coe_zero,map_zero,map_zero]
    rfl

end Review06.Polar
end


-- LefschetzDerivative
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

open Review06.Kahler.Mean Review06.Rham Review06.SimplexStokes

private lemma wedge_double (l k : HSpace n →L[ℝ] ℝ) (a : AtForm n p) :
    wed a 2 (cr l (cr k (oneAt n))) = cr l (cr k a) := by
  rw [wed_cr,wed_cr,wed_zero]
  change cr l (cr k ((1:ℂ) • a)) = _
  rw [one_smul]

private lemma wedge_omega (x : HSpace n) (a : AtForm n p) :
    wed a 2 (omegaRaw x) = (2:ℝ)⁻¹ •
      ∑ j : Index n, eps (unitVector n j) (eps (turn x (unitVector n j)) a) := by
  simp only [omegaRaw,map_smul,map_sum,eps,wedge_double]

private lemma cr_negate (l : HSpace n →L[ℝ] ℝ) (a : AtForm n p) : cr l (-a) = -cr l a :=
  map_neg (crL l p) a

private lemma cr_omega (x : HSpace n) (l : HSpace n →L[ℝ] ℝ) (a : AtForm n p) :
    cr l (wed a 2 (omegaRaw x)) = wed (cr l a) 2 (omegaRaw x) := by
  rw [wedge_omega,wedge_omega,cr_scale,cr_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold eps
  rw [cr_swap l,cr_swap l,cr_negate,neg_neg]

private lemma d_omega_cup {a : AmbientForm (HSpace n) q} (ha : Smooth a) :
    extDeriv (cup omegaRaw a) = cup (extDeriv omegaRaw) a + cup omegaRaw (extDeriv a) := by
  funext x
  have h : Smooth (omegaRaw (n:=n)) := (omegaSF _).sm
  rw [d_basis]
  simp only [cup_deriv h ha,cr_add,Finset.sum_add_distrib,Pi.add_apply]
  congr 1
  · rw [cup,d_basis,map_sum]
    exact Finset.sum_congr rfl fun i _ => (wed_cr _ _ _).symm
  · simp only [cr_omega]
    rw [cup,d_basis,wedge_omega,Finset.smul_sum]
    simp only [wedge_omega,eps,cr_sum,Finset.smul_sum]
    exact Finset.sum_comm

private lemma d_up (a : Ω A q) : e (upK A q a) = upK A (q+1) (e a) := by
  obtain ⟨b,hb,rfl⟩ := exists_mark a
  have ho : Smooth (omegaRaw (n:=A.N)) := (omegaSF _).sm
  have h : mark A (cup_smooth (smooth_der ho) hb) = 0 := by
    rw [← mulClass_mark (smooth_der ho) hb,← e_mark ho]
    change mulClass (e (KForm A)) (mark A hb) = 0
    obtain ⟨R⟩ := has_ret A
    apply sample_zero R
    intro x
    rw [sample_mul,kClosed,map_zero,map_zero]
  rw [up_mark,e_mark,e_mark,up_mark]
  change mark A (smooth_der (cup_smooth ho hb)) = mark A (cup_smooth ho (smooth_der hb))
  let u := cup_smooth (smooth_der ho) hb
  let v := cup_smooth ho (smooth_der hb)
  calc
    _ = mark A (u.add v) := by
      apply (mark_eq _ _).mpr
      intro U g hg y hy w
      exact congrArg (fun f : Form A (q+3) => EvalAt A f g y w) (d_omega_cup hb)
    _ = mark A u + mark A v := rfl
    _ = _ := (congrArg (fun t => t + mark A v) h).trans (zero_add _)

end Review06.Polar
end


-- GradedOperators
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

section
variable {V U : ℕ → Type}
variable [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
variable [∀ i, AddCommGroup (U i)] [∀ i, Module ℝ (U i)]

private abbrev Pack (V : ℕ → Type) := ∀ i, V i

private def along (f : ∀ i, V i →ₗ[ℝ] U i) : Pack V →ₗ[ℝ] Pack U where
  toFun a i := f i (a i)
  map_add' a b := funext fun i => map_add (f i) (a i) (b i)
  map_smul' t a := funext fun i => map_smul (f i) t (a i)

private def rise (f : ∀ i, V i →ₗ[ℝ] V (i+1)) : Module.End ℝ (Pack V) where
  toFun a
    | 0 => 0
    | i+1 => f i (a i)
  map_add' a b := by
    funext i
    cases i with
    | zero => exact (zero_add _).symm
    | succ i => exact map_add (f i) (a i) (b i)
  map_smul' t a := by
    funext i
    cases i with
    | zero => exact (smul_zero t).symm
    | succ i => exact map_smul (f i) t (a i)

private def dualRise (f : ∀ i, V i →ₗ[ℝ] V (i+2)) : Module.End ℝ (Pack V) where
  toFun a
    | 0 => 0
    | 1 => 0
    | i+2 => f i (a i)
  map_add' a b := by
    funext i
    match i with
    | 0 => exact (zero_add _).symm
    | 1 => exact (zero_add _).symm
    | i+2 => exact map_add (f i) (a i) (b i)
  map_smul' t a := by
    funext i
    match i with
    | 0 => exact (smul_zero t).symm
    | 1 => exact (smul_zero t).symm
    | i+2 => exact map_smul (f i) t (a i)

private def fall (f : ∀ i, V (i+1) →ₗ[ℝ] V i) : Module.End ℝ (Pack V) where
  toFun a i := f i (a (i+1))
  map_add' a b := funext fun i => map_add (f i) (a _) (b _)
  map_smul' t a := funext fun i => map_smul (f i) t (a _)

private def dualFall (f : ∀ i, V (i+2) →ₗ[ℝ] V i) : Module.End ℝ (Pack V) where
  toFun a i := f i (a (i+2))
  map_add' a b := funext fun i => map_add (f i) (a _) (b _)
  map_smul' t a := funext fun i => map_smul (f i) t (a _)

private def atDegree (q : ℕ) : V q →ₗ[ℝ] Pack V where
  toFun a := Pi.single q a
  map_add' := Pi.single_add _
  map_smul' t a := Pi.single_smul (f:=V) q t a

private lemma at_same (a : V q) : atDegree (V:=V) q a q = a := by
  change (Pi.single q a : Pack V) q = _
  simp

private lemma at_other (a : V q) (h : p ≠ q) : atDegree (V:=V) q a p = 0 := by
  change (Pi.single q a : Pack V) p = _
  simp [h]

end

private abbrev Whole (A : Variety) := Pack (Ω A)
private abbrev Fiber (n : ℕ) := Pack (AtForm n)

private def raise (A : Variety) := dualRise (V:=Ω A) (upK A)
private def reduceK (R : Ret A) := dualFall (V:=Ω A) (lower R)
private def sampleAll (R : Ret A) (x : ↥A.X) := along (V:=Ω A) (U:=AtForm A.N) (sample R x)

private def createAt (v : HSpace n) : Module.End ℝ (Fiber n) :=
  rise (V:=AtForm n) (crL (metricL v))
private def insertAt (v : HSpace n) : Module.End ℝ (Fiber n) :=
  fall (V:=AtForm n) (insL v)

private lemma create_zero (v : HSpace n) (a : Fiber n) : createAt v a 0 = 0 := rfl
private lemma create_succ (v : HSpace n) (a : Fiber n) (q : ℕ) :
    createAt v a (q+1) = eps v (a q) := rfl
private lemma insert_apply (v : HSpace n) (a : Fiber n) (q : ℕ) :
    insertAt v a q = (a (q+1)).curryLeft v := rfl

end Review06.Polar
end


-- FiberCAR
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}



private def insertV (n : ℕ) : HSpace n →ₗ[ℝ] Module.End ℝ (Fiber n) where
  toFun := insertAt
  map_add' v w := by
    apply LinearMap.ext
    intro a
    funext q
    exact (a (q+1)).curryLeft.map_add v w
  map_smul' t v := by
    apply LinearMap.ext
    intro a
    funext q
    exact (a (q+1)).curryLeft.map_smul t v

private def createV (n : ℕ) : HSpace n →ₗ[ℝ] Module.End ℝ (Fiber n) where
  toFun := createAt
  map_add' v w := by
    apply LinearMap.ext
    intro a
    funext q
    change createAt (v+w) a q = createAt v a q + createAt w a q
    cases q with
    | zero => rw [create_zero,create_zero,create_zero,zero_add]
    | succ q =>
      apply ContinuousAlternatingMap.ext
      intro vs
      simp only [create_succ,eps,cr_val,metricL_val,metric,map_add,inner_add_left,add_smul,
        smul_add,Finset.sum_add_distrib,ContinuousAlternatingMap.add_apply]
  map_smul' t v := by
    apply LinearMap.ext
    intro a
    funext q
    change createAt (t • v) a q = t • createAt v a q
    cases q with
    | zero =>
      apply ContinuousAlternatingMap.ext
      intro vs
      change (0:ℂ) = t • (0:ℂ)
      rw [Complex.real_smul,mul_zero]
    | succ q =>
      apply ContinuousAlternatingMap.ext
      intro vs
      simp only [create_succ,eps,cr_val,metricL_val,metric,map_smul,real_inner_smul_left,
        mul_smul,ContinuousAlternatingMap.smul_apply,Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

private lemma insert_sq (v : HSpace n) (a : Fiber n) : insertAt v (insertAt v a) = 0 := by
  funext q
  apply ContinuousAlternatingMap.ext
  intro vs
  change a (q+2) (Fin.cons v (Fin.cons v vs)) = 0
  exact (a (q+2)).toAlternatingMap.map_eq_zero_of_eq _
    (i:=0) (j:=(0:Fin (q+1)).succ) (by simp) (by simp)

private lemma insert_swap (v w : HSpace n) (a : Fiber n) :
    insertAt v (insertAt w a) = -insertAt w (insertAt v a) := by
  have hz : insertV n (v+w) (insertV n (v+w) a) = 0 := insert_sq _ _
  rw [map_add,LinearMap.add_apply,LinearMap.add_apply,map_add,map_add] at hz
  change insertAt v (insertAt v a) + insertAt v (insertAt w a) +
    (insertAt w (insertAt v a) + insertAt w (insertAt w a)) = 0 at hz
  rw [insert_sq,insert_sq,zero_add,add_zero] at hz
  exact eq_neg_of_add_eq_zero_left hz

private lemma create_swap (v w : HSpace n) (a : Fiber n) :
    createAt v (createAt w a) = -createAt w (createAt v a) := by
  funext q
  match q with
  | 0 => exact neg_zero.symm
  | 1 =>
    change crL (metricL v) 0 0 = -crL (metricL w) 0 0
    rw [map_zero,map_zero,neg_zero]
  | q+2 => exact cr_swap _ _ _

private lemma insert_create (v w : HSpace n) (a : Fiber n) :
    insertAt v (createAt w a) = metric w v • a - createAt w (insertAt v a) := by
  funext q
  cases q with
  | zero =>
    change (cr (metricL w) (a 0)).curryLeft v = metric w v • a 0 - 0
    rw [cr_lower_zero,sub_zero]
    rfl
  | succ q => exact cr_lower _ _ _

private lemma create_insert (v w : HSpace n) (a : Fiber n) :
    createAt v (insertAt w a) = metric v w • a - insertAt w (createAt v a) := by
  rw [insert_create,sub_sub_cancel]

end Review06.Polar
end


-- FrameResolution
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

variable (R : Ret A) (x : ↥A.X)

private def Evec (i : Index A.N) := field R i x.val
private def Fvec (i : Index A.N) := turn x.val (Evec R x i)
private def spinP (v : HSpace A.N) := turn x.val (P R x.val v)

private lemma tanE (i : Index A.N) : Tan R x.val (Evec R x i) :=
  field_tangent R x.property i

private lemma tanF (i : Index A.N) : Tan R x.val (Fvec R x i) :=
  turn_tangent R x.property (tanE R x i)

private lemma spin_square (v : HSpace A.N) : spinP R x (spinP R x v) = -P R x.val v := by
  rw [spinP,spinP,P_fixed R x.property (turn_tangent R x.property (P_tan R x.property v)),
    tan_double R x.property (P_tan R x.property v)]

private lemma spinE (i : Index A.N) : spinP R x (Evec R x i) = Fvec R x i := by
  rw [spinP,P_fixed R x.property (tanE R x i)]
  rfl

private lemma spinF (i : Index A.N) : spinP R x (Fvec R x i) = -Evec R x i := by
  rw [spinP,P_fixed R x.property (tanF R x i),Fvec,tan_double R x.property (tanE R x i)]

private lemma spin_skew (v w : HSpace A.N) : metric (spinP R x v) w = -metric v (spinP R x w) := by
  rw [spinP,spinP,metric_skew (Xherm R x.property),← P_selfadjoint R x.property,
    P_turn R x.property]

private lemma frameE (v : HSpace A.N) :
    ∑ i, metric (Evec R x i) v • Evec R x i = P R x.val v := by
  have h := congrArg (P R x.val) (unit_sum (P R x.val v))
  simp only [map_sum,map_smul,field_value,P_sq R x.property] at h
  simp only [P_selfadjoint R x.property,field_value] at h
  exact h

private lemma frameEF (v : HSpace A.N) :
    ∑ i, metric (Evec R x i) v • Fvec R x i = spinP R x v := by
  have h := congrArg ((turn x.val).restrictScalars ℝ) (frameE R x v)
  simp only [map_sum,map_smul] at h
  exact h

private lemma frameFE (v : HSpace A.N) :
    ∑ i, metric (Fvec R x i) v • Evec R x i = -spinP R x v := by
  have h := frameE R x (spinP R x v)
  have tv : Tan R x.val (spinP R x v) := turn_tangent R x.property (P_tan R x.property v)
  rw [P_fixed R x.property tv] at h
  simp only [← spinE,spin_skew,neg_smul,Finset.sum_neg_distrib,h]

private lemma frameF (v : HSpace A.N) :
    ∑ i, metric (Fvec R x i) v • Fvec R x i = P R x.val v := by
  have h := frameEF R x (spinP R x v)
  rw [spin_square] at h
  have hf (i) : metric (Fvec R x i) v = -metric (Evec R x i) (spinP R x v) := by
    rw [← spinE,spin_skew]
  simp only [hf,neg_smul,Finset.sum_neg_distrib,h,neg_neg]

end Review06.Polar
end


-- TangentDimension
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

open Module LinearMap

variable (R : Ret A)

private lemma chart_fin (d : ℕ) : finrank ℝ (HChartSpace d) = 2*d := by
  unfold HChartSpace
  rw [Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex,mul_comm]

private lemma tangent_rank {x : HSpace A.N} (hx : x ∈ A.X) :
    finrank ℝ (LinearMap.range (P R x).toLinearMap) = 2 * A.d := by
  rw [← chart_fin]
  apply le_antisymm
  · obtain ⟨U,g,hg,p,hp,rfl,h⟩ := tangent_chart R hx
    let D := (fderiv ℝ (fun y => projPt (g y)) p).toLinearMap
    apply le_trans _ D.finrank_range_le
    apply Submodule.finrank_mono
    rintro _ ⟨v,rfl⟩
    obtain ⟨w,hw⟩ := h (P R (projPt (g p)) v)
    exact ⟨w,hw.trans (P_tan R hx v)⟩
  · obtain ⟨U,V,g,_,hg,_,ix,eq,_,_,inj⟩ := A.smooth.2.2 _ hx
    have im : x ∈ (fun y => projPt (g y)) '' U := by rw [eq]; exact ⟨hx,ix⟩
    obtain ⟨p,hp,rfl⟩ := im
    let D := (fderiv ℝ (fun y => projPt (g y)) p).toLinearMap
    have hi : Function.Injective D := inj p hp
    rw [← LinearMap.finrank_range_of_inj hi]
    apply Submodule.finrank_mono
    rintro _ ⟨v,rfl⟩
    exact ⟨D v,P_fixed R hx (lift_tan R hg hp v)⟩

variable (x : ↥A.X)

private lemma traceE : ∑ i, metric (Evec R x i) (Evec R x i) = 2 * (A.d:ℝ) := by
  let T := (P R x.val).toLinearMap
  let b := (flat A.N).symm.toLinearEquiv
  have hi : IsIdempotentElem T := LinearMap.ext (fun v => P_sq R x.property v)
  have ht : LinearMap.trace ℝ (Hilb A.N) (b.conj T) = 2 * (A.d:ℝ) := by
    rw [LinearMap.trace_conj',hi.isProj_range.trace]
    unfold T
    rw [tangent_rank R x.property,Nat.cast_mul,Nat.cast_ofNat]
  rw [LinearMap.trace_eq_sum_inner _ (standard A.N)] at ht
  refine Eq.trans (Finset.sum_congr rfl ?_) ht
  intro i _
  rw [← show P R x.val (unitVector A.N i) = Evec R x i from field_value R i x.val,
    P_selfadjoint R x.property,P_sq R x.property,metric_comm]
  simp only [metric,unitVector,ContinuousLinearEquiv.symm_apply_apply]
  rfl

private lemma traceF : ∑ i, metric (Fvec R x i) (Fvec R x i) = 2 * (A.d:ℝ) := by
  rw [← traceE R x]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← spinE R x i,spin_skew,spinE,spinF]
  simp [metric]

end Review06.Polar
end


-- FiberLefschetz
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

variable (R : Ret A) (x : ↥A.X)

private def fiberL : Module.End ℝ (Fiber A.N) := (2:ℝ)⁻¹ •
  ∑ i, createAt (Evec R x i) * createAt (Fvec R x i)
private def fiberB : Module.End ℝ (Fiber A.N) := (2:ℝ)⁻¹ •
  ∑ i, insertAt (Fvec R x i) * insertAt (Evec R x i)

private lemma fiberL_val (a : Fiber A.N) :
    fiberL R x a = (2:ℝ)⁻¹ • ∑ i, createAt (Evec R x i) (createAt (Fvec R x i) a) := by
  rw [fiberL,LinearMap.smul_apply,LinearMap.sum_apply]
  rfl

private lemma fiberB_val (a : Fiber A.N) :
    fiberB R x a = (2:ℝ)⁻¹ • ∑ i, insertAt (Fvec R x i) (insertAt (Evec R x i) a) := by
  rw [fiberB,LinearMap.smul_apply,LinearMap.sum_apply]
  rfl

private lemma pulling_eps (v : HSpace A.N) (a : AtForm A.N q) :
    pullL (P R x.val) (q+1) (eps v a) = eps (P R x.val v) (pullL (P R x.val) q a) := by
  have h : (metricL v).comp (P R x.val) = metricL (P R x.val v) :=
    ContinuousLinearMap.ext (fun w => P_selfadjoint R x.property v w)
  rw [eps,pull_cr,h]
  rfl

private lemma sample_KForm : sample R x 2 (KForm A) = (2:ℝ)⁻¹ •
    ∑ i, eps (Evec R x i) (eps (Fvec R x i) (oneAt A.N)) := by
  rw [KForm,sample_mark]
  change pullL (P R x.val) 2 (omegaRaw x.val) = _
  rw [omegaRaw,map_smul,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pulling_eps,pulling_eps,P_turn R x.property,field_value]
  rfl

private lemma sample_up (a : Ω A q) :
    sample R x (q+2) (upK A q a) =
      (2:ℝ)⁻¹ • ∑ i, eps (Evec R x i) (eps (Fvec R x i) (sample R x q a)) := by
  change sample R x _ (mulClass (KForm A) a) = _
  rw [sample_mul,sample_KForm,map_smul,map_sum]
  simp only [eps,wedge_double]

private lemma sample_down (a : Ω A (q+2)) :
    sample R x q (lower R q a) = (2:ℝ)⁻¹ •
      ∑ i, ((sample R x (q+2) a).curryLeft (Evec R x i)).curryLeft (Fvec R x i) := by
  obtain ⟨b,hb,rfl⟩ := exists_mark a
  rw [lower_mark,sample_mark,sample_mark]
  apply ContinuousAlternatingMap.ext
  intro w
  change rawLower R b x.val (P R x.val ∘ w) = _
  rw [eval_rawLower,ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [twoSlots_val]
  change b x.val _ = b x.val (P R x.val ∘ Fin.cons (Evec R x i) (Fin.cons (Fvec R x i) w))
  apply congrArg (b x.val)
  funext j
  refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun l => ?_) k) j
  · exact (P_fixed R x.property (tanE R x i)).symm
  · exact (P_fixed R x.property (tanF R x i)).symm
  · rfl

private lemma sample_all (a : Whole A) (q : ℕ) : sampleAll R x a q = sample R x q (a q) := rfl

private lemma sample_raise (a : Whole A) :
    sampleAll R x (raise A a) = fiberL R x (sampleAll R x a) := by
  funext q
  rw [fiberL_val,Pi.smul_apply,Finset.sum_apply]
  match q with
  | 0 =>
    change sample R x 0 0 = _
    simp only [map_zero,create_zero,Finset.sum_const_zero,smul_zero]
  | 1 =>
    change sample R x 1 0 = _
    simp only [map_zero,create_succ,create_zero]
    change 0 = (2:ℝ)⁻¹ • ∑ i, crL (metricL (Evec R x i)) 0 0
    simp only [map_zero,Finset.sum_const_zero,smul_zero]
  | q+2 => exact sample_up R x (a q)

private lemma sample_reduce (a : Whole A) :
    sampleAll R x (reduceK R a) = fiberB R x (sampleAll R x a) := by
  funext q
  rw [fiberB_val,Pi.smul_apply,Finset.sum_apply]
  exact sample_down R x (a (q+2))

end Review06.Polar
end


-- FrameCommutators
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

private lemma two_insert_create (e f v : HSpace n) (a : Fiber n) :
    insertAt f (insertAt e (createAt v a)) =
      createAt v (insertAt f (insertAt e a)) +
        (metric e v • insertAt f a - metric f v • insertAt e a) := by
  rw [insert_create,map_sub,map_smul,insert_create,metric_comm v e,metric_comm v f]
  abel

private lemma two_create_insert (e f v : HSpace n) (a : Fiber n) :
    createAt e (createAt f (insertAt v a)) =
      insertAt v (createAt e (createAt f a)) -
        (metric e v • createAt f a - metric f v • createAt e a) := by
  rw [create_insert,map_sub,map_smul,create_insert]
  abel

private lemma ins_three (e f v : HSpace n) (a : Fiber n) :
    insertAt f (insertAt e (insertAt v a)) = insertAt v (insertAt f (insertAt e a)) := by
  rw [insert_swap e v,map_neg,insert_swap f v,neg_neg]

private lemma cr_three (e f v : HSpace n) (a : Fiber n) :
    createAt e (createAt f (createAt v a)) = createAt v (createAt e (createAt f a)) := by
  rw [create_swap f v,map_neg,create_swap e v,neg_neg]

variable (R : Ret A) (x : ↥A.X)

private lemma trace_spin (D : HSpace A.N →ₗ[ℝ] Module.End ℝ (Fiber A.N))
    (v : HSpace A.N) (a : Fiber A.N) :
    (2:ℝ)⁻¹ • ∑ i, (metric (Evec R x i) v • D (Fvec R x i) a -
      metric (Fvec R x i) v • D (Evec R x i) a) = D (spinP R x v) a := by
  have h₁ := LinearMap.congr_fun (congrArg D (frameEF R x v)) a
  have h₂ := LinearMap.congr_fun (congrArg D (frameFE R x v)) a
  simp only [map_sum,map_smul,map_neg,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.neg_apply] at h₁ h₂
  rw [Finset.sum_sub_distrib,h₁,h₂,sub_neg_eq_add,← two_smul ℝ,inv_smul_smul₀ (by norm_num)]

private lemma B_create (v : HSpace A.N) (a : Fiber A.N) :
    fiberB R x (createAt v a) = createAt v (fiberB R x a) + insertAt (spinP R x v) a := by
  rw [fiberB_val,fiberB_val,map_smul,map_sum]
  simp only [two_insert_create,Finset.sum_add_distrib,smul_add]
  exact congrArg (_ + ·) (trace_spin R x (insertV A.N) v a)

private lemma L_insert (v : HSpace A.N) (a : Fiber A.N) :
    fiberL R x (insertAt v a) = insertAt v (fiberL R x a) - createAt (spinP R x v) a := by
  rw [fiberL_val,fiberL_val,map_smul,map_sum]
  simp only [two_create_insert,Finset.sum_sub_distrib,smul_sub]
  congr 1
  have h := trace_spin R x (createV A.N) v a
  rw [Finset.sum_sub_distrib,smul_sub] at h
  exact h

private lemma B_insert (v : HSpace A.N) (a : Fiber A.N) :
    fiberB R x (insertAt v a) = insertAt v (fiberB R x a) := by
  rw [fiberB_val,fiberB_val,map_smul,map_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => ins_three _ _ v a

private lemma L_create (v : HSpace A.N) (a : Fiber A.N) :
    fiberL R x (createAt v a) = createAt v (fiberL R x a) := by
  rw [fiberL_val,fiberL_val,map_smul,map_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => cr_three _ _ v a

end Review06.Polar
end


-- DegreeOperator
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

private def countAt (n : ℕ) : Module.End ℝ (Fiber n) :=
  ∑ i, createAt (unitVector n i) * insertAt (unitVector n i)

private lemma countAt_val (a : Fiber n) (q : ℕ) : countAt n a q = (q:ℝ) • a q := by
  rw [countAt,LinearMap.sum_apply,Finset.sum_apply]
  cases q with
  | zero =>
    change ∑ _i : Index n, (0 : AtForm n 0) = _
    rw [Finset.sum_const_zero,Nat.cast_zero]
    apply ContinuousAlternatingMap.ext
    intro vs
    change (0:ℂ) = (0:ℝ) • a 0 vs
    rw [Complex.real_smul,Complex.ofReal_zero,zero_mul]
  | succ q => exact cr_expand (a (q+1))

variable (R : Ret A) (x : ↥A.X)

private lemma inserted_flat (a : Whole A) (v : HSpace A.N) :
    insertAt (P R x.val v) (sampleAll R x a) = insertAt v (sampleAll R x a) := by
  funext q
  apply ContinuousAlternatingMap.ext
  intro w
  let b := Review06.Kahler.Mean.rep (a (q+1)) x.val
  change b (P R x.val ∘ Fin.cons (P R x.val v) w) = b (P R x.val ∘ Fin.cons v w)
  apply congrArg b
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  exact P_sq R x.property v

private lemma euler_frame (V : Index A.N → HSpace A.N)
    (hV : ∀ v, ∑ i, metric (V i) v • V i = P R x.val v) (a : Whole A) :
    ∑ i, createAt (V i) (insertAt (V i) (sampleAll R x a)) =
      countAt A.N (sampleAll R x a) := by
  let u := unitVector A.N
  let b := sampleAll R x a
  have h₁ (v : HSpace A.N) : createAt v (insertAt v b) =
      ∑ i, createAt (u i) (metric v (u i) • insertAt v b) := by
    have he := LinearMap.congr_fun (congrArg (createV A.N) (unit_sum v)) (insertAt v b)
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,metric_comm _ v] at he
    simp only [map_smul]
    exact he.symm
  have h₂ (v : HSpace A.N) : ∑ i, metric (V i) v • insertAt (V i) b = insertAt v b := by
    have he := LinearMap.congr_fun (congrArg (insertV A.N) (hV v)) b
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply] at he
    exact he.trans (inserted_flat R x a v)
  change ∑ i, createAt (V i) (insertAt (V i) b) = countAt A.N b
  simp only [h₁]
  simp only [countAt,LinearMap.sum_apply,Module.End.mul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [← map_sum,h₂]

end Review06.Polar
end


-- LefschetzBracket
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

variable (R : Ret A) (x : ↥A.X)

private lemma pair_B (i : Index A.N) (a : Fiber A.N) :
    fiberB R x (createAt (Evec R x i) (createAt (Fvec R x i) a)) =
      createAt (Evec R x i) (createAt (Fvec R x i) (fiberB R x a)) +
        (metric (Fvec R x i) (Fvec R x i) • a -
          (createAt (Evec R x i) (insertAt (Evec R x i) a) +
           createAt (Fvec R x i) (insertAt (Fvec R x i) a))) := by
  have h : insertAt (-Evec R x i) a = - insertAt (Evec R x i) a :=
    LinearMap.congr_fun (map_neg (insertV A.N) (Evec R x i)) a
  rw [B_create,B_create,spinE,spinF,h,map_add,map_neg,insert_create]
  abel

private lemma fiber_br (a : Whole A) :
    fiberB R x (fiberL R x (sampleAll R x a)) =
      fiberL R x (fiberB R x (sampleAll R x a)) +
        ((A.d:ℝ) • sampleAll R x a - countAt A.N (sampleAll R x a)) := by
  rw [fiberL_val,fiberL_val,map_smul,map_sum]
  simp only [pair_B,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_smul,
    traceF R x,euler_frame R x _ (frameE R x),euler_frame R x _ (frameF R x)]
  rw [smul_add,smul_sub,mul_smul,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0),
    ← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

private lemma whole_ext {a b : Whole A}
    (h : ∀ x, sampleAll R x a = sampleAll R x b) : a = b := by
  funext p
  exact sample_ext R fun x => congrFun (h x) p

private def grade (A : Variety) : Module.End ℝ (Whole A) :=
  along (V:=Ω A) (U:=Ω A) (fun q => ((A.d:ℝ) - q) • LinearMap.id)

private lemma grade_val (a : Whole A) (q : ℕ) :
    grade A a q = ((A.d:ℝ) - q) • a q := rfl

private lemma sample_grade (a : Whole A) :
    sampleAll R x (grade A a) = (A.d:ℝ) • sampleAll R x a - countAt A.N (sampleAll R x a) := by
  funext p
  rw [sample_all,grade_val,map_smul,Pi.sub_apply,Pi.smul_apply,countAt_val]
  apply ContinuousAlternatingMap.ext
  intro w
  change ((A.d:ℝ) - p) • (sampleAll R x a p w) =
    (A.d:ℝ) • (sampleAll R x a p w) - (p:ℝ) • (sampleAll R x a p w)
  exact sub_smul _ _ _

private lemma bracket_L (a : Whole A) :
    reduceK R (raise A a) = raise A (reduceK R a) + grade A a := by
  apply whole_ext R
  intro y
  rw [sample_reduce,sample_raise,map_add,sample_raise,sample_reduce,sample_grade,fiber_br]

end Review06.Polar
end


-- FiniteDegrees
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

open Module

private lemma no_high {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (a : E [⋀^Fin p]→L[ℝ] ℂ) (h : finrank ℝ E < p) : a = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  apply a.toAlternatingMap.map_linearDependent v
  intro hv
  exact h.not_ge (by simpa using hv.fintype_card_le_finrank)

private lemma above_top (a : Ω A p) (h : 2*A.d < p) : a = 0 := by
  obtain ⟨b,hb,rfl⟩ := exists_mark a
  apply (mark_zero _).mpr
  intro U g hg y hy v
  have z := no_high (observe g b y) ((chart_fin A.d).trans_lt h)
  exact DFunLike.congr_fun z v

private lemma nil_down (R : Ret A) : IsNilpotent (reduceK R) := by
  have h (i p : ℕ) (a : Whole A) (hi : 2*A.d < p+2*i) : (reduceK R ^ i) a p = 0 := by
    induction i generalizing p with
    | zero => exact above_top (a p) (by omega)
    | succ i ih =>
      rw [pow_succ',Module.End.mul_apply]
      change lower R p ((reduceK R ^ i) a (p+2)) = 0
      rw [ih _ (by omega),map_zero]
  refine ⟨A.d+1,LinearMap.ext (fun a => funext fun p => h _ p a (by omega))⟩

private lemma nil_fiberB (R : Ret A) (x : ↥A.X) : IsNilpotent (fiberB R x) := by
  have h (i p : ℕ) (a : Fiber A.N) (hi : finrank ℝ (HSpace A.N) < p+2*i) :
      (fiberB R x ^ i) a p = 0 := by
    induction i generalizing p with
    | zero => exact no_high (a p) (by omega)
    | succ i ih =>
      rw [pow_succ',Module.End.mul_apply,fiberB_val,Pi.smul_apply,Finset.sum_apply]
      have z (j : Index A.N) : insertAt (Fvec R x j)
          (insertAt (Evec R x j) ((fiberB R x ^ i) a)) p = 0 := by
        change insL (Fvec R x j) p (insL (Evec R x j) (p+1) ((fiberB R x ^ i) a (p+2))) = 0
        rw [ih _ (by omega),map_zero,map_zero]
      rw [Finset.sum_eq_zero (fun i _ => z i)]
      exact (LinearMap.map_zero (LinearMap.lsmul ℝ (AtForm A.N p) (2:ℝ)⁻¹))
  exact ⟨finrank ℝ (HSpace A.N) + 1,LinearMap.ext (fun a => funext fun p => h _ p a (by omega))⟩

end Review06.Polar
end


-- LadderZero
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

section
variable {V : Type} [AddCommGroup V] [Module ℚ V]

private theorem ladder_zero (B L H : Module.End ℚ V) (bn : IsNilpotent B)
    (bl : ∀ a, B (L a) - L (B a) = H a)
    (hb : ∀ a, H (B a) - B (H a) = (2:ℚ) • B a)
    (a : V) (z : L a = 0) (h : H a = 0) : B a = 0 := by
  let u := fun m : ℕ => (B ^ m) a
  have su (m : ℕ) : u (m+1) = B (u m) := by
    unfold u
    rw [pow_succ',Module.End.mul_apply]
  have h₁ (m : ℕ) : H (u m) = (2 * m : ℚ) • u m := by
    induction m with
    | zero =>
      change H a = (2 * ((0:ℕ):ℚ)) • a
      rw [h,Nat.cast_zero,mul_zero,zero_smul]
    | succ m ih =>
      rw [su,sub_eq_iff_eq_add.mp (hb _),ih,map_smul,Nat.cast_succ]
      module
  have lb (v : V) : L (B v) = B (L v) - H v := by rw [← bl,sub_sub_cancel]
  have h₂ (m : ℕ) : L (u (m+1)) = -((m : ℚ)*(m+1:ℚ)) • u m := by
    induction m with
    | zero =>
      rw [su,lb]
      change B (L a) - H a = -(((0:ℕ):ℚ)*(((0:ℕ):ℚ)+1)) • a
      simp [z,h]
    | succ m ih =>
      rw [su (m+1),lb,ih,map_smul,h₁,← su,Nat.cast_succ]
      module
  have back (m : ℕ) (e : u m = 0) : u 1 = 0 := by
    induction m with
    | zero => rw [su,e,map_zero]
    | succ m ih =>
      cases m with
      | zero => exact e
      | succ p =>
        have f := h₂ (p+1)
        rw [e,map_zero] at f
        exact ih ((smul_eq_zero.mp f.symm).resolve_left (neg_ne_zero.mpr (by positivity)))
  obtain ⟨m,hm⟩ := bn
  have f := back m (by unfold u;rw [hm,LinearMap.zero_apply])
  rw [su] at f
  exact f

end

section
variable {V : Type} [AddCommGroup V] [Module ℚ V]

private theorem commutes_lower (B L H T : Module.End ℚ V) (bn : IsNilpotent B)
    (bl : B * L - L * B = H)
    (hb : H * B - B * H = (2:ℚ) • B)
    (tl : L * T = T * L) (th : H * T = T * H) :
    B * T = T * B := by
  let D := fun f : Module.End ℚ V => LinearMap.mulLeft ℚ f - LinearMap.mulRight ℚ f
  have n : IsNilpotent (D B) := by
    have hl : IsNilpotent (LinearMap.mulLeft ℚ B) := by rwa [LinearMap.isNilpotent_mulLeft_iff]
    have hr : IsNilpotent (LinearMap.mulRight ℚ B) := by rwa [LinearMap.isNilpotent_mulRight_iff]
    exact (LinearMap.commute_mulLeft_right B B).isNilpotent_sub hl hr
  have j (f g w : Module.End ℚ V) :
      D f (D g w) - D g (D f w) = D (f * g - g * f) w := by
    change f * (g * w - w * g) - (g * w - w * g) * f -
      (g * (f * w - w * f) - (f * w - w * f) * g) =
      (f * g - g * f) * w - w * (f * g - g * f)
    noncomm_ring
  apply sub_eq_zero.mp
  refine ladder_zero (D B) (D L) (D H) n ?_ ?_ T (sub_eq_zero.mpr tl) (sub_eq_zero.mpr th)
  · intro w
    rw [j,bl]
  · intro w
    rw [j,hb]
    change ((2:ℚ) • B)*w - w*((2:ℚ) • B) = (2:ℚ) • (B*w - w*B)
    rw [smul_mul_assoc,mul_smul_comm,smul_sub]

end

end Review06.Polar
end


-- CircleAction
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

private def rotor (z : ℂ) (x : HSpace n) : HSpace n →L[ℝ] HSpace n :=
  z.re • ContinuousLinearMap.id ℝ _ + z.im • (turn x).restrictScalars ℝ

private lemma rotor_val (z : ℂ) (x v : HSpace n) :
    rotor z x v = z.re • v + z.im • turn x v := rfl

private def orbitForm (z : ℂ) (a : AmbientForm (HSpace n) q) : AmbientForm (HSpace n) q :=
  fun x => pullL (rotor z x) q (a x)

private lemma orbit_sm (z : ℂ) {a : AmbientForm (HSpace n) q} (ha : Smooth a) :
    Smooth (orbitForm z a) := by
  apply from_evaluations
  intro v
  refine eval_smooth (v:=fun x i => rotor z x (v i)) ha ?_
  intro i
  simp only [rotor_val]
  exact contDiff_const.add ((spin_smooth (f:=fun _ => v i) contDiff_const).const_smul z.im)

private lemma complex_split (z : ℂ) (v : HChartSpace d) :
    z • v = z.re • v + z.im • (Complex.I • v) := by
  rw [← Complex.coe_smul,← Complex.coe_smul,smul_smul,← add_smul,Complex.re_add_im]

private lemma observe_orbit (z : ℂ) {X : Set (HSpace n)} {g : HChartSpace d → CVector n}
    {U : Set (HChartSpace d)} (hg : HolLiftInto X U g) {x} (hx : x ∈ U)
    (a : AmbientForm (HSpace n) q) :
    observe g (orbitForm z a) x = act z (observe g a) x := by
  apply ContinuousAlternatingMap.ext
  intro v
  apply congrArg (a (projPt (g x)))
  funext i
  change rotor z _ (fderiv ℝ (fun y => projPt (g y)) x (v i)) =
      fderiv ℝ (fun y => projPt (g y)) x (z • v i)
  rw [rotor_val,lift_turn hg hx,complex_split z (v i),map_add,map_smul _ z.re,map_smul _ z.im]

private def phaseOp (A : Variety) (q : ℕ) (z : ℂ) : Operation A q q where
  op := orbitForm z
  smooth := orbit_sm z
  add := fun _ _ => rfl
  smul := fun _ {_} _ => rfl
  congr := by
    intro a b ha hb h
    apply agree_iff.mpr
    intro U g hg y hy
    rw [observe_orbit z hg hy,observe_orbit z hg hy]
    apply ContinuousAlternatingMap.ext
    intro v
    rw [act_val,act_val,agree_iff.mp h U g hg y hy]

private def phaseR (z : ℂ) : Ω A q →ₗ[ℝ] Ω A q := descend (phaseOp A q z)

private lemma phase_mark (z : ℂ) {a : Form A q} (ha : Smooth a) :
    phaseR z (mark A ha) = mark A (orbit_sm z ha) := actOn_mark (phaseOp A q z) ha

private lemma phase_eval (z : ℂ) (u : Ω A q) (w : TestPoint A q) :
    (phaseR z u).val w = u.val {w with v := fun i => z • w.v i} := by
  obtain ⟨a,ha,rfl⟩ := exists_mark u
  rw [phase_mark]
  exact DFunLike.congr_fun (observe_orbit z w.hg w.hx a) w.v

private lemma phase_one (u : Ω A q) : phaseR 1 u = u := by
  apply Subtype.ext
  funext w
  rw [phase_eval]
  simp

private lemma phase_mul (z y : ℂ) (u : Ω A q) : phaseR z (phaseR y u) = phaseR (y*z) u := by
  apply Subtype.ext
  funext w
  rw [phase_eval,phase_eval,phase_eval]
  simp only [mul_smul]

private lemma phase_I (u : Ω A q) : phaseR Complex.I u = j u := by
  obtain ⟨a,ha,rfl⟩ := exists_mark u
  rw [phase_mark,j_mark,mark_eq]
  apply agree_iff.mpr
  intro U g hg y hy
  rw [observe_J hg hy,observe_orbit _ hg hy]

private lemma phase_j (z : ℂ) (u : Ω A q) : phaseR z (j u) = j (phaseR z u) := by
  rw [← phase_I,← phase_I,phase_mul,phase_mul,mul_comm z]

end Review06.Polar
end


-- TwistedDifferential
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

open ContinuousAlternatingMap

private lemma twist_resolve {x : HChartSpace d} {a : LocalForm d q} {z : ℂ}
    (hz : z ≠ 0) (h : DifferentiableAt ℝ a x) :
    twist z a x = z.re • extDeriv a x + z.im • twist Complex.I a x := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [twist,act_val,extDeriv_apply (act_diff _ h),ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.smul_apply,extDeriv_apply h,
    twist,act_val,extDeriv_apply (act_diff _ h),Finset.smul_sum,Finset.smul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [twisted_test hz,twisted_test Complex.I_ne_zero,complex_split z (v i),
    map_add,map_smul _ z.re,map_smul _ z.im,smul_add,smul_comm _ z.re,smul_comm _ z.im]

private lemma twisted_phase {z : ℂ} (hz : z ≠ 0) (u : Ω A q) :
    phaseR z (e (phaseR z⁻¹ u)) = z.re • e u + z.im • c u := by
  obtain ⟨a,ha,rfl⟩ := exists_mark u
  rw [phase_mark,e_mark,phase_mark,e_mark,c_mark]
  apply Subtype.ext
  funext w
  obtain ⟨U,g,hg,y,hy,v⟩ := w
  have he : observe g (orbitForm z⁻¹ a) =ᶠ[𝓝 y] act z⁻¹ (observe g a) :=
    (eventually_mem_set.mpr (hg.1.mem_nhds hy)).mono fun _ h => observe_orbit z⁻¹ hg h a
  change observe g (orbitForm z (extDeriv (orbitForm z⁻¹ a))) y v =
    z.re • observe g (extDeriv a) y v + z.im • observe g (Dc a) y v
  rw [observe_orbit z hg hy,act_val,observe_d hg hy (orbit_sm _ ha),he.extDeriv_eq,
    observe_d hg hy ha,observe_Dc hg hy ha]
  exact DFunLike.congr_fun (twist_resolve hz
    ((observed_smooth hg hy ha).differentiableAt (by simp))) v

private lemma phase_e {z : ℂ} (hz : z ≠ 0) (u : Ω A q) :
    phaseR z (e u) = z.re • e (phaseR z u) + z.im • c (phaseR z u) := by
  have h := twisted_phase hz (phaseR z u)
  rw [phase_mul,mul_inv_cancel₀ hz,phase_one] at h
  exact h

private lemma phase_c {z : ℂ} (hz : z ≠ 0) (u : Ω A q) :
    phaseR z (c u) = z.re • c (phaseR z u) - z.im • e (phaseR z u) := by
  have kp : phaseR z (k u) = k (phaseR z u) := by rw [k_sign,map_smul,phase_j,k_sign]
  rw [describe,phase_j,phase_e hz,kp,map_add,map_smul _ z.re,map_smul _ z.im,jc,jk,
    smul_neg,sub_eq_add_neg,describe]

private lemma phase_closed {z : ℂ} (hz : z ≠ 0) {u : Ω A q} (du : e u = 0) (cu : c u = 0) :
    e (phaseR z u) = 0 := by
  have h := twisted_phase (inv_ne_zero hz) u
  rw [inv_inv,du,cu,smul_zero,smul_zero,add_zero] at h
  have h' := congrArg (phaseR z) h
  rw [phase_mul,inv_mul_cancel₀ hz,phase_one,_root_.map_zero] at h'
  exact h'

end Review06.Polar
end


-- KahlerRotations
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

private lemma circle_sq {z : ℂ} (hz : ‖z‖ = 1) : z.re*z.re + z.im*z.im = 1 := by
  change Complex.normSq z = 1
  rw [Complex.normSq_eq_norm_sq,hz,one_pow]

private lemma circle_ne {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 := by
  rintro rfl
  simp at hz

private lemma twoslots_diag (a : AtForm n (q+2)) (w : Fin q → HSpace n) (v : HSpace n) :
    twoSlots a w v v = 0 :=
  a.toAlternatingMap.map_eq_zero_of_eq (Fin.cons v (Fin.cons v w))
    (i:=0) (j:=(0:Fin (q+1)).succ) (by simp) (by simp)

private lemma twoslots_skew (a : AtForm n (q+2)) (w : Fin q → HSpace n) (v u : HSpace n) :
    twoSlots a w u v = -twoSlots a w v u := by
  have h := twoslots_diag a w (u+v)
  simp only [map_add,_root_.add_apply,twoslots_diag,zero_add,add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

private lemma rotor_pair {z : ℂ} (hz : ‖z‖ = 1) (a : AtForm n (q+2))
    (w : Fin q → HSpace n) (x v : HSpace n) (hv : turn x (turn x v) = -v) :
    twoSlots a w (rotor z x v) (rotor z x (turn x v)) = twoSlots a w v (turn x v) := by
  rw [rotor_val,rotor_val,hv,map_add (twoSlots a w),_root_.add_apply,map_smul (twoSlots a w),
    _root_.smul_apply,map_smul (twoSlots a w),_root_.smul_apply]
  simp only [map_add,map_smul,map_neg,twoslots_diag,neg_zero,smul_zero,add_zero,zero_add]
  rw [twoslots_skew a w v (turn x v),neg_neg,smul_smul,smul_smul,← add_smul,circle_sq hz,one_smul]

variable (R : Ret A) (x : ↥A.X)

private lemma phase_lower {z : ℂ} (hz : ‖z‖ = 1) (u : Ω A (q+2)) :
    phaseR z (lower R q u) = lower R q (phaseR z u) := by
  obtain ⟨a,ha,rfl⟩ := exists_mark u
  rw [lower_mark,phase_mark,phase_mark,lower_mark,mark_eq]
  intro U g hg y hy w
  let f := fun t => projPt (g t)
  let p := f y
  have hp : p ∈ A.X := (hg.2.2 y hy).2
  let v := fun i => fderiv ℝ f y (w i)
  change rawLower R a p (rotor z p ∘ v) = rawLower R (orbitForm z a) p v
  rw [eval_rawLower,eval_rawLower]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  let b := field R i p
  have h := rotor_pair hz (a p) (rotor z p ∘ v) p b
    (tan_double R hp (field_tangent R hp i))
  refine h.symm.trans ?_
  rw [twoSlots_val,twoSlots_val]
  apply congrArg (a p)
  funext j
  refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun l => ?_) k) j <;> rfl

private lemma j_lower (u : Ω A (q+2)) : j (lower R q u) = lower R q (j u) := by
  rw [← phase_I,← phase_I,phase_lower R Complex.norm_I]

private lemma phase_product (z : ℂ) (a : Ω A p) (b : Ω A q) :
    phaseR z (mulClass a b) = mulClass (phaseR z a) (phaseR z b) := by
  obtain ⟨u,hu,rfl⟩ := exists_mark a
  obtain ⟨v,hv,rfl⟩ := exists_mark b
  rw [mulClass_mark,phase_mark,phase_mark,phase_mark,mulClass_mark,mark_eq]
  intro U g hg y hy w
  exact DFunLike.congr_fun (pull_wed (rotor z (projPt (g y))) (u _) (v _))
    (fun i => fderiv ℝ (fun t => projPt (g t)) y (w i))

private lemma j_omega (A : Variety) : j (KForm A) = KForm A := by
  obtain ⟨S⟩ := has_ret A
  rw [KForm,j_mark,mark_eq]
  intro U g hg y hy w
  let f := fun t => projPt (g t)
  let p := f y
  have hp : p ∈ A.X := (hg.2.2 y hy).2
  let v := fun i => fderiv ℝ f y (w i)
  change omegaRaw p (fun i => turn p (v i)) = omegaRaw p v
  rw [omegaRaw_herm (Xherm S hp),omegaRaw_herm (Xherm S hp),
    tan_double S hp (lift_tan S hg hy (w 0)),metric_skew (Xherm S hp) (v 0) (v 1)]
  simp [metric]
  rfl

private lemma j_up (u : Ω A q) : j (upK A q u) = upK A q (j u) := by
  change j (mulClass (KForm A) u) = mulClass (KForm A) (j u)
  rw [← phase_I,phase_product,phase_I,phase_I,j_omega]

private lemma c_up (u : Ω A q) : c (upK A q u) = upK A (q+1) (c u) := by
  have kL : k (upK A q u) = upK A q (k u) := by
    rw [k_sign,k_sign,j_up,map_smul,pow_add]
    simp
  rw [describe,kL,d_up,j_up,describe]

end Review06.Polar
end


-- WholeDifferentials
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

private def totD (A : Variety) := rise (V:=Ω A) (fun _ => e)
private def totC (A : Variety) := rise (V:=Ω A) (fun _ => c)
private def totJ (A : Variety) := along (V:=Ω A) (U:=Ω A) (fun _ => j)
private def totDelta (R : Ret A) := fall (V:=Ω A) (codiff (lower R))
private def totLap (R : Ret A) := along (V:=Ω A) (U:=Ω A) (fullLap R)

variable (R : Ret A)

private lemma totLap_val (a : Whole A) (q : ℕ) :
    totLap R a q = fullLap R q (a q) := rfl

private lemma tot_d_l (a : Whole A) : totD A (raise A a) = raise A (totD A a) := by
  funext q
  match q with
  | 0 => rfl
  | 1 => exact map_zero (e (A:=A) (q:=0))
  | 2 => exact (map_zero (e (A:=A) (q:=1))).trans (map_zero (upK A 0)).symm
  | q+3 => exact d_up (a q)

private lemma tot_c_l (a : Whole A) : totC A (raise A a) = raise A (totC A a) := by
  funext q
  match q with
  | 0 => rfl
  | 1 => exact map_zero (c (A:=A) (q:=0))
  | 2 => exact (map_zero (c (A:=A) (q:=1))).trans (map_zero (upK A 0)).symm
  | q+3 => exact c_up (a q)

private lemma tot_j_b (a : Whole A) : totJ A (reduceK R a) = reduceK R (totJ A a) :=
  funext fun p => j_lower R (a (p+2))

private lemma tot_j_d (a : Whole A) : totJ A (totD A a) = totC A (totJ A a) := by
  funext p
  cases p with
  | zero => exact map_zero (j (A:=A) (q:=0))
  | succ p => exact (cj (a p)).symm

private lemma tot_j_c (a : Whole A) : totJ A (totC A a) = -totD A (totJ A a) := by
  funext p
  cases p with
  | zero => exact (map_zero (j (A:=A) (q:=0))).trans neg_zero.symm
  | succ p => exact jc (a p)

private lemma tot_d_c (a : Whole A) : totD A (totC A a) = -totC A (totD A a) := by
  funext p
  match p with
  | 0 => exact neg_zero.symm
  | 1 =>
    change e (0 : Ω A 0) = - c (0 : Ω A 0)
    rw [map_zero,map_zero,neg_zero]
  | p+2 => exact ec (a p)

private lemma tot_b_c (a : Whole A) :
    totDelta R a = reduceK R (totC A a) - totC A (reduceK R a) := by
  funext p
  cases p with
  | zero => exact (sub_zero _).symm
  | succ p => rfl

private lemma tot_lap (a : Whole A) :
    totLap R a = totDelta R (totD A a) + totD A (totDelta R a) := by
  funext p
  cases p with
  | zero => exact (add_zero _).symm
  | succ p => rfl

private lemma tot_h_c (a : Whole A) : grade A (totC A a) = totC A (grade A a) - totC A a := by
  funext p
  cases p with
  | zero =>
    change ((A.d:ℝ)-((0:ℕ):ℝ)) • (0 : Ω A 0) = 0 - 0
    rw [smul_zero,sub_zero]
  | succ p =>
    change ((A.d:ℝ)-((p+1:ℕ):ℝ)) • c (a p) = c (grade A a p) - c (a p)
    rw [grade_val,map_smul,Nat.cast_succ,← sub_sub]
    apply Subtype.ext
    funext w
    let y := (c (a p)).val w
    change ((A.d:ℝ)-p-1) • y = ((A.d:ℝ)-p) • y - y
    simp only [Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one]
    ring

private lemma tot_h_b (a : Whole A) :
    grade A (reduceK R a) - reduceK R (grade A a) = (2:ℚ) • reduceK R a := by
  funext p
  change ((A.d:ℝ)-p) • lower R p (a (p+2)) - lower R p (grade A a (p+2)) =
      (2:ℚ) • lower R p (a (p+2))
  rw [grade_val,map_smul,← Rat.cast_smul_eq_qsmul ℝ,Rat.cast_ofNat,
    Nat.cast_add,Nat.cast_ofNat,← sub_sub]
  apply Subtype.ext
  funext w
  let y := (lower R p (a (p+2))).val w
  change ((A.d:ℝ)-p) • y - ((A.d:ℝ)-p-2) • y = (2:ℝ) • y
  simp only [Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_ofNat]
  ring

private lemma tot_h_lap (a : Whole A) :
    grade A (totLap R a) = totLap R (grade A a) := by
  funext p
  rw [grade_val,totLap_val,totLap_val,grade_val,map_smul]

end Review06.Polar
end


-- LaplacianSymmetry
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

variable (R : Ret A)

private lemma tot_delta_l (a : Whole A) :
    totDelta R (raise A a) = raise A (totDelta R a) - totC A a := by
  rw [tot_b_c,tot_b_c,tot_c_l,bracket_L,bracket_L,map_add,tot_c_l,tot_h_c,map_sub]
  abel

private lemma tot_lap_l (a : Whole A) :
    totLap R (raise A a) = raise A (totLap R a) := by
  rw [tot_lap,tot_lap,tot_d_l,tot_delta_l,tot_delta_l,map_sub,tot_d_l,tot_d_c,map_add]
  abel

private lemma tot_j_lap (a : Whole A) :
    totJ A (totLap R a) = totLap R (totJ A a) := by
  simp only [tot_lap,tot_b_c,map_add,map_sub,tot_j_b,tot_j_c,tot_j_d,map_neg,tot_d_c]
  abel

private lemma rat_nil {V : Type} [AddCommGroup V] [Module ℝ V] [Module ℚ V] [IsScalarTower ℚ ℝ V]
    {f : Module.End ℝ V} (h : IsNilpotent f) : IsNilpotent (f.restrictScalars ℚ) := by
  obtain ⟨m,hm⟩ := h
  refine ⟨m,LinearMap.ext (fun a => ?_)⟩
  have e (i : ℕ) : (f.restrictScalars ℚ ^ i) a = (f ^ i) a := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih]
      rfl
  rw [e,hm]
  rfl

private lemma tot_b_lap (a : Whole A) :
    reduceK R (totLap R a) = totLap R (reduceK R a) := by
  have h := commutes_lower ((reduceK R).restrictScalars ℚ) ((raise A).restrictScalars ℚ)
    ((grade A).restrictScalars ℚ) ((totLap R).restrictScalars ℚ) (rat_nil (nil_down R))
    (LinearMap.ext fun v => sub_eq_iff_eq_add'.mpr (bracket_L R v))
    (LinearMap.ext fun v => tot_h_b R v) (LinearMap.ext fun v => (tot_lap_l R v).symm)
    (LinearMap.ext fun v => tot_h_lap R v)
  exact LinearMap.congr_fun h a

private lemma delta_L (u : Ω A q) : fullLap R (q+2) (upK A q u) = upK A q (fullLap R q u) := by
  have h := congrFun (tot_lap_l R (atDegree (V:=Ω A) q u)) (q+2)
  change fullLap R (q+2) (upK A q (atDegree (V:=Ω A) q u q)) =
      upK A q (fullLap R q (atDegree (V:=Ω A) q u q)) at h
  rwa [at_same] at h

private lemma delta_B (u : Ω A (q+2)) : fullLap R q (lower R q u) = lower R q (fullLap R (q+2) u) := by
  have h := congrFun (tot_b_lap R (atDegree (V:=Ω A) (q+2) u)).symm q
  change fullLap R q (lower R q (atDegree (V:=Ω A) (q+2) u (q+2))) =
      lower R q (fullLap R (q+2) (atDegree (V:=Ω A) (q+2) u (q+2))) at h
  rwa [at_same] at h

private lemma delta_J (u : Ω A q) : fullLap R q (j u) = j (fullLap R q u) := by
  have h := congrFun (tot_j_lap R (atDegree (V:=Ω A) q u)).symm q
  change fullLap R q (j (atDegree (V:=Ω A) q u q)) =
      j (fullLap R q (atDegree (V:=Ω A) q u q)) at h
  rwa [at_same] at h

end Review06.Polar
end


-- RotatedHarmonics
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

variable {R : Ret A}

private lemma harm_c (u : Harmonic R q) : c u.val = 0 := by
  have ju : fullLap R q (j u.val) = 0 := by rw [delta_J,harm_lap u,map_zero]
  have h := harm_d (R:=R) (q:=q) ⟨j u.val,ju⟩
  change e (j u.val) = 0 at h
  rw [describe,k_sign,map_smul,h,smul_zero,map_zero]

private lemma lower_lap_harm (u : Harmonic R (q+2)) : fullLap R q (lower R q u.val) = 0 := by
  rw [delta_B,harm_lap u,map_zero]

private lemma raise_lap_harm (u : Harmonic R q) : fullLap R (q+2) (upK A q u.val) = 0 := by
  rw [delta_L,harm_lap u,map_zero]

private lemma phase_harm_d {z : ℂ} (hz : ‖z‖ = 1) (u : Harmonic R q) :
    e (phaseR z u.val) = 0 :=
  phase_closed (circle_ne hz) (harm_d u) (harm_c u)

private lemma phase_harm_c {z : ℂ} (hz : ‖z‖ = 1) (u : Harmonic R q) :
    c (phaseR z u.val) = 0 := by
  have ju : fullLap R q (j u.val) = 0 := by rw [delta_J,harm_lap u,map_zero]
  have h := phase_harm_d hz (R:=R) (q:=q) ⟨j u.val,ju⟩
  change e (phaseR z (j u.val)) = 0 at h
  rw [phase_j] at h
  rw [describe,k_sign,map_smul,h,smul_zero,map_zero]

private lemma phase_harm_delta {z : ℂ} (hz : ‖z‖ = 1) (u : Harmonic R (q+1)) :
    codiff (lower R) q (phaseR z u.val) = 0 := by
  cases q with
  | zero => rw [codiff,LinearMap.comp_apply,phase_harm_c hz u,map_zero]
  | succ q =>
    rw [codiff,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,phase_harm_c hz u,
      map_zero,← phase_lower R hz]
    have h := phase_harm_c hz (R:=R) (q:=q) ⟨_,lower_lap_harm u⟩
    change c (phaseR z (lower R q u.val)) = 0 at h
    rw [h,sub_zero]

private lemma phase_harm {z : ℂ} (hz : ‖z‖ = 1) (u : Harmonic R q) :
    fullLap R q (phaseR z u.val) = 0 := by
  cases q with
  | zero => rw [fullLap,LinearMap.comp_apply,phase_harm_d hz u,map_zero]
  | succ q =>
    rw [fullLap,LinearMap.add_apply,LinearMap.comp_apply,phase_harm_d hz u,map_zero,lap,
      LinearMap.comp_apply,phase_harm_delta hz u,map_zero,zero_add]

private lemma phase_exact_c {u : Ω A q} (h : Ex A q (j u))
    {z : ℂ} (hz : ‖z‖ = 1) : Ex A (q+1) (c (phaseR z u)) := by
  cases q with
  | zero =>
    change j u = 0 at h
    have hu : u = 0 := by rw [← kj u,h,map_zero]
    exact ⟨0,by rw [hu,map_zero,map_zero,map_zero]⟩
  | succ q =>
    obtain ⟨w,hw⟩ := h
    have hu : u = -c (k w) := by rw [ck,hw,kj,neg_neg]
    refine ⟨z.im • -c (phaseR z (k w)),?_⟩
    rw [hu,map_neg,phase_c (circle_ne hz)]
    simp only [map_neg,map_sub,map_smul,cc,smul_zero,zero_sub,neg_neg,ce]

private lemma rotate_exact (R : Ret A) {u : Ω A (q+1)} (h : Ex A (q+1) u)
    (hu : c u = 0) {z : ℂ} (hz : ‖z‖ = 1) : Ex A (q+1) (phaseR z u) := by
  obtain ⟨v,hv,hj⟩ := primitive_of_poisson (poisson_of_pde R (exactPDE_unconditional R)) h hu
  obtain ⟨w,hw⟩ := phase_exact_c hj hz
  refine ⟨z.re • phaseR z v + z.im • w,?_⟩
  rw [map_add,map_smul,map_smul,hw,← hv,phase_e (circle_ne hz)]

end Review06.Polar
end


-- BalancedHarmonic
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

variable {R : Ret A}

private def Balanced (u : Ω A q) : Prop := ∀ z : ℂ, ‖z‖ = 1 → phaseR z u = u

private lemma Balanced.j_fixed {u : Ω A q} (h : Balanced u) : j u = u :=
  (phase_I u).symm.trans (h _ Complex.norm_I)

private lemma Balanced.dc_closed {u : Ω A q} (h : Balanced u) (cl : e u = 0) : c u = 0 := by
  rw [describe,k_sign,h.j_fixed,map_smul,cl,smul_zero,map_zero]

private lemma harmonic_balanced (u : Ω A q) (hu : Balanced u) (cl : e u = 0)
    (v : Harmonic R q) (same : ∀ t, readPeriod t v.val = readPeriod t u) :
    Balanced v.val := by
  intro z hz
  let w : Harmonic R q := ⟨phaseR z v.val,phase_harm hz v⟩
  change w.val = v.val
  apply congrArg Subtype.val
  apply harm_inj
  intro t
  change readPeriod t (phaseR z v.val) = _
  have h : ∀ s, readPeriod s (v.val - u) = 0 := by
    intro s
    rw [map_sub,same,sub_self]
  rw [same]
  cases q with
  | zero =>
    have eq := sub_eq_zero.mp (zero_periods_const _ h)
    rw [eq,hu z hz]
  | succ q =>
    obtain ⟨b,hb⟩ := zero_periods_exact _ (by rw [map_sub,harm_d,cl,sub_zero]) h
    have ex : Ex A (q+1) (v.val-u) := ⟨b,hb.symm⟩
    have cc : c (v.val-u) = 0 := by rw [map_sub,harm_c,hu.dc_closed cl,sub_zero]
    obtain ⟨b',hb'⟩ := rotate_exact R ex cc hz
    have eq := read_der t b'
    rw [hb',map_sub,hu z hz,map_sub,sub_eq_zero] at eq
    exact eq

end Review06.Polar
end


-- HarmonicSpace
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

private def polarL (A : Variety) : Module.End ℝ (Whole A) := normalization⁻¹ • raise A
private def polarB (R : Ret A) : Module.End ℝ (Whole A) := normalization • reduceK R

private lemma polarL_val (a : Whole A) (q : ℕ) : polarL A a (q+2) = upQ A q (a q) :=
  (upQ_scale _).symm

private lemma polarL_zero (a : Whole A) : polarL A a 0 = 0 :=
  LinearMap.map_zero (LinearMap.lsmul ℝ (Ω A 0) normalization⁻¹)

private lemma polarL_one (a : Whole A) : polarL A a 1 = 0 :=
  LinearMap.map_zero (LinearMap.lsmul ℝ (Ω A 1) normalization⁻¹)

variable (R : Ret A)

private lemma polarL_lap (a : Whole A) :
    totLap R (polarL A a) = polarL A (totLap R a) := by
  rw [polarL,LinearMap.smul_apply,map_smul,tot_lap_l,LinearMap.smul_apply]

private lemma polarB_lap (a : Whole A) :
    totLap R (polarB R a) = polarB R (totLap R a) := by
  rw [polarB,LinearMap.smul_apply,map_smul,← tot_b_lap,LinearMap.smul_apply]

private lemma polar_br (a : Whole A) : polarB R (polarL A a) - polarL A (polarB R a) = grade A a := by
  simp only [polarB,polarL,LinearMap.smul_apply,map_smul,smul_inv_smul₀ normalization_ne,
    inv_smul_smul₀ normalization_ne]
  rw [bracket_L,add_sub_cancel_left]

private lemma polar_h (a : Whole A) :
    grade A (polarB R a) - polarB R (grade A a) = (2:ℚ) • polarB R a := by
  rw [polarB,LinearMap.smul_apply,map_smul,LinearMap.smul_apply]
  have h := congrArg (fun v : Whole A => normalization • v) (tot_h_b R a)
  exact (smul_sub normalization (grade A (reduceK R a)) (reduceK R (grade A a))).symm.trans
    (h.trans (smul_comm normalization (2:ℚ) (reduceK R a)))

private def hKernel (R : Ret A) := LinearMap.ker (totLap R)
private abbrev HQ (R : Ret A) := ↥(hKernel R)

private def hComponent (a : HQ R) (q : ℕ) : Harmonic R q :=
  ⟨a.val q,congrFun (show totLap R a.val = 0 from a.property) q⟩

private def hL : Module.End ℝ (HQ R) := (polarL A).restrict (p:=hKernel R) (q:=hKernel R) (by
  intro a ha
  change totLap R a = 0 at ha
  change totLap R (polarL A a) = 0
  rw [polarL_lap,ha,map_zero])

private def hB : Module.End ℝ (HQ R) := (polarB R).restrict (p:=hKernel R) (q:=hKernel R) (by
  intro a ha
  change totLap R a = 0 at ha
  change totLap R (polarB R a) = 0
  rw [polarB_lap,ha,map_zero])

private def hGrade : Module.End ℝ (HQ R) := (grade A).restrict (p:=hKernel R) (q:=hKernel R) (by
  intro a ha
  change totLap R a = 0 at ha
  change totLap R (grade A a) = 0
  rw [← tot_h_lap,ha,map_zero])

private def hQ : Module.End ℚ (HQ R) where
  toFun a := ⟨fun q => (rationalPart R q (hComponent R a q)).val,
    show totLap R _ = 0 from funext fun q => harm_lap (rationalPart R q (hComponent R a q))⟩
  map_add' a b := by
    apply Subtype.ext
    funext q
    exact congrArg Subtype.val (map_add (rationalPart R q) (hComponent R a q) (hComponent R b q))
  map_smul' t a := by
    apply Subtype.ext
    funext q
    exact congrArg Subtype.val (map_smul (rationalPart R q) t (hComponent R a q))

private lemma hQ_apply (a : HQ R) (q : ℕ) :
    (hQ R a).val q = (rationalPart R q (hComponent R a q)).val := rfl

private lemma hQ_grade (a : HQ R) : hGrade R (hQ R a) = hQ R (hGrade R a) := by
  apply Subtype.ext
  funext q
  change grade A (hQ R a).val q = _
  rw [grade_val,hQ_apply,hQ_apply]
  let t : ℚ := (A.d:ℚ) - q
  have he : ((A.d:ℝ) - q) = (t:ℝ) := by simp [t]
  have hv : hComponent R (hGrade R a) q = t • hComponent R a q := by
    apply Subtype.ext
    change grade A a.val q = t • a.val q
    rw [grade_val,he,Rat.cast_smul_eq_qsmul]
  rw [he,Rat.cast_smul_eq_qsmul,hv,map_smul]
  rfl

end Review06.Polar
end


-- NilpotentRaising
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

section
variable {V : ℕ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]

private lemma nil_rising (L : Module.End ℝ (Pack V)) (M : ℕ)
    (high : ∀ p, M < p → ∀ a : V p, a = 0)
    (z : ∀ a, L a 0 = 0) (o : ∀ a, L a 1 = 0)
    (s : ∀ a q, a q = 0 → L a (q+2) = 0) : IsNilpotent L := by
  have h (m q : ℕ) (a : Pack V) (hq : q < 2*m) : (L ^ m) a q = 0 := by
    induction m generalizing q with
    | zero => omega
    | succ m ih =>
      rw [pow_succ',Module.End.mul_apply]
      match q with
      | 0 => exact z _
      | 1 => exact o _
      | q+2 => exact s _ q (ih q (by omega))
  refine ⟨M+1,LinearMap.ext (fun a => funext fun q => ?_)⟩
  by_cases hq : M < q
  · exact high _ hq _
  · exact h _ q a (by omega)

end

private lemma nil_raise (A : Variety) : IsNilpotent (raise A) := by
  apply nil_rising (V:=Ω A) _ (2*A.d) (fun _ h a => above_top a h) (fun _ => rfl) (fun _ => rfl)
  intro a q h
  change upK A q (a q) = 0
  rw [h,map_zero]

private lemma nil_fiberL (R : Ret A) (x : ↥A.X) : IsNilpotent (fiberL R x) := by
  apply nil_rising (V:=AtForm A.N) _ (Module.finrank ℝ (HSpace A.N))
    (fun _ h a => no_high a h)
  · intro a
    rw [fiberL_val,Pi.smul_apply,Finset.sum_apply]
    simp only [create_zero,Finset.sum_const_zero,smul_zero]
  · intro a
    rw [fiberL_val,Pi.smul_apply,Finset.sum_apply]
    change (2:ℝ)⁻¹ • (∑ i, crL (metricL (Evec R x i)) 0 0) = 0
    simp only [map_zero,Finset.sum_const_zero,smul_zero]
  · intro a q h
    rw [fiberL_val,Pi.smul_apply,Finset.sum_apply]
    change (2:ℝ)⁻¹ • (∑ i, crL (metricL (Evec R x i)) (q+1)
      (crL (metricL (Fvec R x i)) q (a q))) = 0
    simp only [h,map_zero,Finset.sum_const_zero,smul_zero]

end Review06.Polar
end


-- RationalLowering
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

variable (R : Ret A)

private lemma hQ_up (a : HQ R) : hL R (hQ R a) = hQ R (hL R a) := by
  apply Subtype.ext
  funext q
  change polarL A (hQ R a).val q = _
  rw [hQ_apply]
  match q with
  | 0 =>
    have hz : hComponent R (hL R a) 0 = 0 := Subtype.ext (polarL_zero a.val)
    rw [polarL_zero,hz,map_zero]
    rfl
  | 1 =>
    have hz : hComponent R (hL R a) 1 = 0 := Subtype.ext (polarL_one a.val)
    rw [polarL_one,hz,map_zero]
    rfl
  | q+2 =>
    change (hComponent R (hL R (hQ R a)) (q+2)).val = _
    apply congrArg Subtype.val
    apply harm_inj
    intro t
    rw [part_apply]
    change readPeriod t (polarL A (hQ R a).val (q+2)) =
      select (q+2) (readPeriod t (polarL A a.val (q+2)))
    rw [polarL_val,hQ_apply,polarL_val]
    exact rational_up (hComponent R a q) t

private lemma nil_sub_space {V : Type} [AddCommGroup V] [Module ℝ V] {S : Submodule ℝ V}
    {f : Module.End ℝ V} {g : Module.End ℝ S} (hf : IsNilpotent f)
    (h : ∀ x : S, (g x).val = f x.val) : IsNilpotent g := by
  have e (m : ℕ) (x : S) : ((g ^ m) x).val = (f ^ m) x.val := by
    induction m with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,h,ih]
  obtain ⟨m,hm⟩ := hf
  refine ⟨m,LinearMap.ext (fun x => Subtype.ext ?_)⟩
  rw [e,hm]
  rfl

private lemma nil_hB : IsNilpotent (hB R) :=
  nil_sub_space (S:=hKernel R) (f:=polarB R) ((nil_down R).smul normalization) (fun _ => rfl)

private lemma nil_hL : IsNilpotent (hL R) :=
  nil_sub_space (S:=hKernel R) (f:=polarL A) ((nil_raise A).smul normalization⁻¹) (fun _ => rfl)

private lemma hQ_down (a : HQ R) : hB R (hQ R a) = hQ R (hB R a) := by
  have h := commutes_lower ((hB R).restrictScalars ℚ) ((hL R).restrictScalars ℚ)
    ((hGrade R).restrictScalars ℚ) (hQ R) (rat_nil (V:=HQ R) (f:=hB R) (nil_hB R))
    (LinearMap.ext fun v => Subtype.ext (polar_br R v.val))
    (LinearMap.ext fun v => Subtype.ext (polar_h R v.val))
    (LinearMap.ext fun v => hQ_up R v) (LinearMap.ext fun v => hQ_grade R v)
  exact LinearMap.congr_fun h a

end Review06.Polar
end


-- ShortExponential
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

open IsNilpotent

section
variable {V : Type} [Ring V] [Algebra ℚ V]

private lemma exp_left {X : V} (h : IsNilpotent X) (Y : V) :
    exp (LinearMap.mulLeft ℚ X) Y = exp X * Y := by
  obtain ⟨k,hk⟩ := h
  have z : LinearMap.mulLeft ℚ X ^ k = 0 := by rw [LinearMap.pow_mulLeft,LinearMap.mulLeft_eq_zero_iff,hk]
  rw [exp_eq_sum z,exp_eq_sum hk,LinearMap.sum_apply,Finset.sum_mul]
  simp only [LinearMap.smul_apply,LinearMap.pow_mulLeft,LinearMap.mulLeft_apply,smul_mul_assoc]

private lemma exp_right {X : V} (h : IsNilpotent X) (Y : V) :
    exp (LinearMap.mulRight ℚ X) Y = Y * exp X := by
  obtain ⟨k,hk⟩ := h
  have z : LinearMap.mulRight ℚ X ^ k = 0 := by rw [LinearMap.pow_mulRight,LinearMap.mulRight_eq_zero_iff,hk]
  rw [exp_eq_sum z,exp_eq_sum hk,LinearMap.sum_apply,Finset.mul_sum]
  simp only [LinearMap.smul_apply,LinearMap.pow_mulRight,LinearMap.mulRight_apply,mul_smul_comm]

private theorem exp_short {X Y Z : V} (hx : IsNilpotent X)
    (hy : X*Y - Y*X = Z) (hz : X*Z = Z*X) :
    exp X * Y = (Y+Z) * exp X := by
  let L := LinearMap.mulLeft ℚ X
  let R := LinearMap.mulRight ℚ X
  let D := L - R
  have nl : IsNilpotent L := (LinearMap.isNilpotent_mulLeft_iff ℚ X).mpr hx
  have nr : IsNilpotent R := (LinearMap.isNilpotent_mulRight_iff ℚ X).mpr hx
  have lr : Commute L R := LinearMap.commute_mulLeft_right X X
  have nd : IsNilpotent D := lr.isNilpotent_sub nl nr
  have rd : Commute R D := lr.symm.sub_right (Commute.refl _)
  have el : exp L = exp R * exp D :=
    (congrArg exp (add_sub_cancel _ _).symm).trans (exp_add_of_commute rd nr nd)
  have dy : D Y = Z := hy
  have dz : (D ^ 2) • Y = 0 := by
    change (D ^ 2) Y = 0
    rw [pow_two,Module.End.mul_apply,dy]
    exact sub_eq_zero.mpr hz
  have ey : exp D Y = Y + Z := by
    change exp D • Y = _
    rw [exp_smul_eq_sum dz nd,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_zero]
    simp only [zero_add,Nat.factorial_zero,Nat.cast_one,inv_one,pow_zero,one_smul,
      Nat.factorial_one,pow_one]
    exact congrArg (Y + ·) dy
  rw [← exp_left hx,← exp_right hx,el,Module.End.mul_apply,ey]

end

section
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module ℝ V] [Module ℝ W] [Module ℚ V] [Module ℚ W]

private lemma exp_move {X : Module.End ℝ V} {Y : Module.End ℝ W} (g : V →ₗ[ℝ] W)
    (nx : IsNilpotent X) (ny : IsNilpotent Y)
    (h : ∀ v, g (X v) = Y (g v)) (v : V) : g (exp X v) = exp Y (g v) :=
  LinearMap.congr_fun (Module.End.commute_exp_left_of_commute (g:=g) nx ny
    (LinearMap.ext (fun a => (h a).symm))).symm v

end
end Review06.Polar
end


-- UnitaryLefschetz
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

variable (R : Ret A) (x : ↥A.X)

private lemma rotor_commute (z : ℂ) (v : HSpace A.N) :
    rotor z x.val (P R x.val v) = P R x.val (rotor z x.val v) := by
  rw [rotor_val,rotor_val,map_add,map_smul _ z.re,map_smul _ z.im,P_turn R x.property]

private lemma sample_phase (z : ℂ) (a : Ω A q) :
    sample R x q (phaseR z a) = pullL (rotor z x.val) q (sample R x q a) := by
  obtain ⟨b,hb,rfl⟩ := exists_mark a
  rw [phase_mark,sample_mark,sample_mark]
  apply ContinuousAlternatingMap.ext
  intro w
  apply congrArg (b x.val)
  exact funext (fun i => rotor_commute R x z (w i))

private lemma rotor_turn (z : ℂ) (v : HSpace n) (u : HSpace n) :
    turn u (rotor z u v) = rotor z u (turn u v) := by
  change (turn u).restrictScalars ℝ (rotor z u v) = _
  rw [rotor_val,rotor_val,map_add,map_smul _ z.re,map_smul _ z.im]
  rfl

private lemma rotor_metric {z : ℂ} (hz : ‖z‖ = 1) {v w : HSpace A.N} (hw : Tan R x.val w) :
    metric (rotor z x.val v) (rotor z x.val w) = metric v w := by
  have h₁ : metric (turn x.val v) w = -metric v (turn x.val w) :=
    metric_skew (Xherm R x.property) v w
  have h₂ : metric (turn x.val v) (turn x.val w) = metric v w := by
    rw [metric_skew (Xherm R x.property),tan_double R x.property hw]
    simp [metric]
  have e : metric (rotor z x.val v) (rotor z x.val w) =
      z.re*(z.re*metric v w + z.im*metric v (turn x.val w)) +
      z.im*(z.re*metric (turn x.val v) w + z.im*metric (turn x.val v) (turn x.val w)) := by
    simp only [metric,rotor_val,map_add,map_smul,inner_add_left,inner_add_right,
      real_inner_smul_left,real_inner_smul_right]
    ring
  rw [e,h₁,h₂]
  linear_combination metric v w * circle_sq hz

private lemma unit_omega (A : Variety) {z : ℂ} (hz : ‖z‖ = 1) :
    phaseR z (KForm A) = KForm A := by
  obtain ⟨S⟩ := has_ret A
  rw [KForm,phase_mark,mark_eq]
  intro U g hg y hy w
  let f := fun t => projPt (g t)
  let p : ↥A.X := ⟨f y,(hg.2.2 y hy).2⟩
  let v := fun i => fderiv ℝ f y (w i)
  change omegaRaw p.val (fun i => rotor z p.val (v i)) = omegaRaw p.val v
  rw [omegaRaw_herm (Xherm S p.property),omegaRaw_herm (Xherm S p.property),rotor_turn]
  exact congrArg Complex.ofReal (rotor_metric S p hz (v:=turn p.val (v 0))
    (w:=v 1) (lift_tan S hg hy (w 1)))

private lemma phase_up {z : ℂ} (hz : ‖z‖ = 1) (a : Ω A q) :
    phaseR z (upK A q a) = upK A q (phaseR z a) := by
  change phaseR z (mulClass (KForm A) a) = mulClass (KForm A) (phaseR z a)
  rw [phase_product,unit_omega _ hz]

private def totPhase (A : Variety) (z : ℂ) := along (V:=Ω A) (U:=Ω A) (fun _ => phaseR z)

private lemma phase_raise {z : ℂ} (hz : ‖z‖ = 1) (a : Whole A) :
    totPhase A z (raise A a) = raise A (totPhase A z a) := by
  funext q
  match q with
  | 0 => exact map_zero (phaseR (A:=A) (q:=0) z)
  | 1 => exact map_zero (phaseR (A:=A) (q:=1) z)
  | q+2 => exact phase_up hz (a q)

private lemma phase_reduce {z : ℂ} (hz : ‖z‖ = 1) (a : Whole A) :
    totPhase A z (reduceK R a) = reduceK R (totPhase A z a) :=
  funext fun q => phase_lower R hz (a (q+2))

end Review06.Polar
end


-- WeylOperator
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

open IsNilpotent
section

variable {V U : Type} [AddCommGroup V] [AddCommGroup U]
  [Module ℝ V] [Module ℚ V] [Module ℝ U] [Module ℚ U]

private def weyl (X Y : Module.End ℝ V) : Module.End ℝ V := exp X * (exp (-Y) * exp X)

private lemma weyl_val (X Y : Module.End ℝ V) (v : V) :
    weyl X Y v = exp X (exp (-Y) (exp X v)) := rfl

private lemma weyl_unit {X Y : Module.End ℝ V} (nx : IsNilpotent X) (ny : IsNilpotent Y) :
    IsUnit (weyl X Y) :=
  nx.isUnit_exp.mul (ny.neg.isUnit_exp.mul nx.isUnit_exp)

private lemma weyl_inj {X Y : Module.End ℝ V} (nx : IsNilpotent X) (ny : IsNilpotent Y) :
    Function.Injective (weyl X Y) := by
  obtain ⟨W,hw⟩ := weyl_unit nx ny
  intro a b h
  have h' := congrArg (fun v => (↑W⁻¹ : Module.End ℝ V) v) h
  change ((↑W⁻¹ : Module.End ℝ V) * weyl X Y) a =
    ((↑W⁻¹ : Module.End ℝ V) * weyl X Y) b at h'
  rw [← hw,Units.inv_mul] at h'
  exact h'

private lemma weyl_move {X Y : Module.End ℝ V} {X' Y' : Module.End ℝ U} (g : V →ₗ[ℝ] U)
    (nx : IsNilpotent X) (ny : IsNilpotent Y) (nx' : IsNilpotent X') (ny' : IsNilpotent Y')
    (hx : ∀ v, g (X v) = X' (g v)) (hy : ∀ v, g (Y v) = Y' (g v)) (a : V) :
    g (weyl X Y a) = weyl X' Y' (g a) := by
  have hn : ∀ v, g ((-Y) v) = (-Y') (g v) := by
    intro v
    rw [LinearMap.neg_apply,map_neg,hy,LinearMap.neg_apply]
  rw [weyl_val,weyl_val,exp_move g nx nx' hx,exp_move g ny.neg ny'.neg hn,
    exp_move g nx nx' hx]

private lemma exp_qlinear (g : Module.End ℚ V) (X : Module.End ℝ V)
    (hx : ∀ v, X (g v) = g (X v)) (a : V) : exp X (g a) = g (exp X a) := by
  have hp (i : ℕ) : (X ^ i) (g a) = g ((X ^ i) a) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih,hx]
  simp only [exp,LinearMap.sum_apply,LinearMap.smul_apply,hp,map_sum,map_smul]

private lemma weyl_qlinear (g : Module.End ℚ V) (X Y : Module.End ℝ V)
    (hx : ∀ v, X (g v) = g (X v)) (hy : ∀ v, Y (g v) = g (Y v)) (a : V) :
    weyl X Y (g a) = g (weyl X Y a) := by
  have hn : ∀ v, (-Y) (g v) = g ((-Y) v) := by
    intro v
    rw [LinearMap.neg_apply,hy,LinearMap.neg_apply,map_neg]
  rw [weyl_val,weyl_val,exp_qlinear g X hx,exp_qlinear g (-Y) hn,exp_qlinear g X hx]

end

variable (R : Ret A)

private def dualAll := weyl (polarL A) (polarB R)
private def dualH : Module.End ℝ (HQ R) := weyl (V:=HQ R) (hL R) (hB R)

private lemma nil_pL (A : Variety) : IsNilpotent (polarL A) := (nil_raise A).smul normalization⁻¹
private lemma nil_pB : IsNilpotent (polarB R) := (nil_down R).smul normalization

private lemma dualH_val (a : HQ R) : (dualH R a).val = dualAll R a.val :=
  weyl_move (V:=HQ R) (U:=Whole A) (hKernel R).subtype (nil_hL R) (nil_hB R) (nil_pL A) (nil_pB R)
    (fun _ => rfl) (fun _ => rfl) a

private lemma dualH_rat (a : HQ R) : dualH R (hQ R a) = hQ R (dualH R a) :=
  by
    unfold dualH
    have h := weyl_qlinear (V:=HQ R) (hQ R) (hL R) (hB R) (hQ_up R) (hQ_down R) a
    exact h

end Review06.Polar
end


-- DualComponents
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

open Review06.Rham Review06.SimplexStokes
variable (R : Ret A)

private def includeH (u : Harmonic R q) : HQ R :=
  ⟨atDegree (V:=Ω A) q u.val,by
    change totLap R (atDegree (V:=Ω A) q u.val) = 0
    funext p
    rw [totLap_val]
    by_cases h : p = q
    · subst p
      rw [at_same,harm_lap u]
      rfl
    · rw [at_other _ h,map_zero]
      rfl⟩

private lemma component_same (u : Harmonic R q) : hComponent R (includeH R u) q = u :=
  Subtype.ext (at_same (V:=Ω A) u.val)

private lemma component_other (u : Harmonic R q) (h : p ≠ q) : hComponent R (includeH R u) p = 0 :=
  Subtype.ext (at_other (V:=Ω A) u.val h)

private lemma includeH_fixed (u : Harmonic R q) (h : rationalPart R q u = u) :
    hQ R (includeH R u) = includeH R u := by
  apply Subtype.ext
  funext p
  rw [hQ_apply]
  change (rationalPart R p (hComponent R (includeH R u) p)).val =
    (hComponent R (includeH R u) p).val
  by_cases eq : p = q
  · subst p
    rw [component_same,h]
  · rw [component_other R u eq,map_zero]

private def dualPart (u : Harmonic R q) (r : ℕ) : Harmonic R r :=
  hComponent R (dualH R (includeH R u)) r

private lemma dualPart_val (u : Harmonic R q) (r : ℕ) :
    (dualPart R u r).val = dualAll R (atDegree (V:=Ω A) q u.val) r :=
  congrFun (dualH_val R (includeH R u)) r

private lemma dualPart_periods (u : Harmonic R q) (ev : (-1:ℚ)^q = 1)
    (h : RatPeriods A.X (ρ (Mean.rep u.val))) (r : ℕ) :
    RatPeriods A.X (ρ (Mean.rep (dualPart R u r).val)) := by
  have hz := includeH_fixed R u (part_fixed ev h)
  have z := dualH_rat R (includeH R u)
  rw [hz] at z
  exact fixed_rat (u:=dualPart R u r) (Subtype.ext (congrFun (congrArg Subtype.val z.symm) r))

private lemma dual_phase {z : ℂ} (hz : ‖z‖ = 1) (a : Whole A) :
    totPhase A z (dualAll R a) = dualAll R (totPhase A z a) := by
  refine weyl_move (totPhase A z) (nil_pL A) (nil_pB R) (nil_pL A) (nil_pB R) ?_ ?_ a
  · intro v
    rw [polarL,LinearMap.smul_apply,map_smul,phase_raise hz,LinearMap.smul_apply]
  · intro v
    rw [polarB,LinearMap.smul_apply,map_smul,phase_reduce R hz,LinearMap.smul_apply]

private lemma dualPart_balanced (u : Harmonic R q) (h : Balanced u.val) (r : ℕ) :
    Balanced (dualPart R u r).val := by
  intro z hz
  let a := atDegree (V:=Ω A) q u.val
  have hf : totPhase A z a = a := by
    funext p
    change phaseR z (atDegree (V:=Ω A) q u.val p) = atDegree (V:=Ω A) q u.val p
    by_cases ep : p = q
    · subst p
      rw [at_same,h z hz]
    · rw [at_other _ ep,map_zero]
  rw [dualPart_val]
  exact congrFun ((dual_phase R hz a).trans (congrArg (dualAll R) hf)) r

end Review06.Polar
end


-- FiberDuality
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

open IsNilpotent
variable (R : Ret A) (x : ↥A.X)

private def pUx : Module.End ℝ (Fiber A.N) := normalization⁻¹ • fiberL R x
private def pBx : Module.End ℝ (Fiber A.N) := normalization • fiberB R x

private def dualFiber := weyl (V:=Fiber A.N) (pUx R x) (pBx R x)

private lemma nil_pUx : IsNilpotent (pUx R x) := (nil_fiberL R x).smul normalization⁻¹
private lemma nil_pBx : IsNilpotent (pBx R x) := (nil_fiberB R x).smul normalization

private lemma dualFiber_inj : Function.Injective (dualFiber R x) :=
  weyl_inj (V:=Fiber A.N) (nil_pUx R x) (nil_pBx R x)

private lemma sample_dual (a : Whole A) :
    sampleAll R x (dualAll R a) = dualFiber R x (sampleAll R x a) := by
  refine weyl_move (V:=Whole A) (U:=Fiber A.N) (sampleAll R x) (nil_pL A) (nil_pB R)
    (nil_pUx R x) (nil_pBx R x) ?_ ?_ a
  · intro v
    rw [polarL,pUx,LinearMap.smul_apply,map_smul,sample_raise,LinearMap.smul_apply]
  · intro v
    rw [polarB,pBx,LinearMap.smul_apply,map_smul,sample_reduce,LinearMap.smul_apply]

private def embed (a : AtForm n q) : Fiber n := atDegree (V:=AtForm n) q a

private lemma embed_same (a : AtForm n q) : embed a q = a := at_same (V:=AtForm n) a

private lemma embed_other (a : AtForm n q) (h : p ≠ q) : embed a p = 0 :=
  at_other (V:=AtForm n) a h

private lemma sample_embed (a : Ω A q) :
    sampleAll R x (atDegree (V:=Ω A) q a) = embed (sample R x q a) := by
  funext p
  rw [sample_all]
  by_cases h : p = q
  · subst p
    rw [at_same,embed_same]
  · rw [at_other _ h,embed_other _ h,map_zero]

private lemma sample_dualPart (u : Harmonic R q) (r : ℕ) :
    sample R x r (dualPart R u r).val =
      dualFiber R x (embed (sample R x q u.val)) r := by
  rw [dualPart_val,← sample_all,sample_dual,sample_embed]

private lemma insert_embed (v : HSpace n) (a : AtForm n (q+1)) :
    insertAt v (embed a) = embed (a.curryLeft v) := by
  funext p
  by_cases h : p = q
  · subst p
    rw [insert_apply,embed_same,embed_same]
  · change insL v p (embed a (p+1)) = _
    rw [embed_other _ (show p+1 ≠ q+1 from by omega),embed_other _ h,map_zero]

private lemma insert_empty (v : HSpace n) (a : AtForm n 0) : insertAt v (embed a) = 0 := by
  funext p
  change insL v p (embed a (p+1)) = 0
  rw [embed_other _ (Nat.succ_ne_zero p),map_zero]

end Review06.Polar
end


-- DualInsertion
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

open IsNilpotent
variable (R : Ret A) (x : ↥A.X)

private lemma pUx_create (v : HSpace A.N) (a : Fiber A.N) :
    pUx R x (createAt v a) = createAt v (pUx R x a) := by
  rw [pUx,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,L_create]

private lemma pBx_insert (v : HSpace A.N) (a : Fiber A.N) :
    (-pBx R x) (insertAt v a) = insertAt v ((-pBx R x) a) := by
  rw [pBx,LinearMap.neg_apply,LinearMap.neg_apply,LinearMap.smul_apply,
    LinearMap.smul_apply,map_neg,map_smul,B_insert]

private lemma expU_create (v : HSpace A.N) (a : Fiber A.N) :
    exp (pUx R x) (createAt v a) = createAt v (exp (pUx R x) a) :=
  (exp_move (V:=Fiber A.N) (W:=Fiber A.N) (createAt v) (nil_pUx R x) (nil_pUx R x)
    (fun b => (pUx_create R x v b).symm) a).symm

private lemma expB_insert (v : HSpace A.N) (a : Fiber A.N) :
    exp (-pBx R x) (insertAt v a) = insertAt v (exp (-pBx R x) a) :=
  by
    have ne := IsNilpotent.neg (R:=Module.End ℝ (Fiber A.N)) (x:=pBx R x) (nil_pBx R x)
    exact (exp_move (V:=Fiber A.N) (W:=Fiber A.N) (X:=-pBx R x) (Y:=-pBx R x)
      (insertAt v) ne ne (fun b => (pBx_insert R x v b).symm) a).symm

private lemma expU_spin (v : HSpace A.N) (a : Fiber A.N) :
    exp (pUx R x) (insertAt (spinP R x v) a) =
      insertAt (spinP R x v) (exp (pUx R x) a) +
      normalization⁻¹ • createAt (P R x.val v) (exp (pUx R x) a) := by
  let I := insertAt (spinP R x v)
  let E := createAt (P R x.val v)
  have h : pUx R x * I - I * pUx R x = normalization⁻¹ • E := by
    apply LinearMap.ext
    intro b
    have s : createAt (-P R x.val v) b = -E b :=
      LinearMap.congr_fun (map_neg (createV A.N) (P R x.val v)) b
    change pUx R x (insertAt (spinP R x v) b) - insertAt (spinP R x v) (pUx R x b) =
      normalization⁻¹ • E b
    rw [pUx,LinearMap.smul_apply,LinearMap.smul_apply,L_insert,spin_square,s,sub_neg_eq_add,
      smul_add,map_smul,add_sub_cancel_left]
  have e : pUx R x * (normalization⁻¹ • E) = (normalization⁻¹ • E) * pUx R x := by
    apply LinearMap.ext
    intro b
    rw [Module.End.mul_apply,Module.End.mul_apply,LinearMap.smul_apply,
      LinearMap.smul_apply,map_smul]
    exact congrArg (normalization⁻¹ • ·) (pUx_create R x _ b)
  have f := exp_short (V:=Module.End ℝ (Fiber A.N)) (X:=pUx R x) (Y:=I)
    (Z:=normalization⁻¹ • E) (nil_pUx R x) h e
  exact LinearMap.congr_fun f a

private lemma expB_create (v : HSpace A.N) (a : Fiber A.N) :
    exp (-pBx R x) (createAt (P R x.val v) a) =
      createAt (P R x.val v) (exp (-pBx R x) a) -
      normalization • insertAt (spinP R x v) (exp (-pBx R x) a) := by
  let I := insertAt (spinP R x v)
  let E := createAt (P R x.val v)
  have h : (-pBx R x) * E - E * (-pBx R x) = -(normalization • I) := by
    apply LinearMap.ext
    intro b
    have s : spinP R x (P R x.val v) = spinP R x v := by rw [spinP,P_sq R x.property];rfl
    change -(pBx R x (createAt (P R x.val v) b)) - createAt (P R x.val v) (-pBx R x b) =
      -(normalization • insertAt (spinP R x v) b)
    rw [pBx,LinearMap.smul_apply,LinearMap.smul_apply,B_create,s,smul_add,map_neg,map_smul]
    abel
  have e : (-pBx R x) * (-(normalization • I)) = (-(normalization • I)) * (-pBx R x) := by
    apply LinearMap.ext
    intro b
    change (-pBx R x) (-(normalization • I b)) = -(normalization • I ((-pBx R x) b))
    rw [map_neg,map_smul]
    exact congrArg (fun w => -(normalization • w)) (pBx_insert R x _ b)
  have ne := IsNilpotent.neg (R:=Module.End ℝ (Fiber A.N)) (x:=pBx R x) (nil_pBx R x)
  have f := exp_short (V:=Module.End ℝ (Fiber A.N)) (X:=-pBx R x) (Y:=E)
    (Z:=-(normalization • I)) ne h e
  exact LinearMap.congr_fun f a

private lemma created_dual (v : HSpace A.N) (a : Fiber A.N) :
    createAt (P R x.val v) (dualFiber R x a) =
      normalization • dualFiber R x (insertAt (spinP R x v) a) := by
  rw [dualFiber,weyl_val,weyl_val,expU_spin,map_add,expB_insert,map_smul,expB_create,
    smul_sub,inv_smul_smul₀ normalization_ne,add_sub_cancel,map_smul,expU_create,
    smul_inv_smul₀ normalization_ne]

end Review06.Polar
end


-- FiberScalars
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

private lemma create_cscale (v : HSpace n) (a : Fiber n) (s : ℂ) :
    createAt v (s • a) = s • createAt v a := by
  funext q
  cases q with
  | zero =>
    apply ContinuousAlternatingMap.ext
    intro w
    change (0:ℂ) = s * 0
    rw [mul_zero]
  | succ q => exact cr_cscale _ _ _

private lemma insert_cscale (v : HSpace n) (a : Fiber n) (s : ℂ) :
    insertAt v (s • a) = s • insertAt v a := rfl

private def cmult (n : ℕ) (s : ℂ) : Module.End ℝ (Fiber n) where
  toFun a := s • a
  map_add' _ _ := smul_add _ _ _
  map_smul' t a := smul_comm s t a

variable (R : Ret A) (x : ↥A.X)

private lemma dualFiber_cscale (s : ℂ) (a : Fiber A.N) :
    dualFiber R x (s • a) = s • dualFiber R x a := by
  symm
  refine weyl_move (V:=Fiber A.N) (U:=Fiber A.N) (cmult A.N s) (nil_pUx R x) (nil_pBx R x)
    (nil_pUx R x) (nil_pBx R x) ?_ ?_ a
  · intro b
    change s • pUx R x b = pUx R x (s • b)
    rw [pUx,LinearMap.smul_apply,LinearMap.smul_apply,fiberL_val,fiberL_val]
    simp only [create_cscale,← Finset.smul_sum]
    rw [smul_comm s normalization⁻¹,smul_comm s (2:ℝ)⁻¹]
  · intro b
    change s • pBx R x b = pBx R x (s • b)
    rw [pBx,LinearMap.smul_apply,LinearMap.smul_apply,fiberB_val,fiberB_val]
    simp only [insert_cscale,← Finset.smul_sum]
    rw [smul_comm s normalization,smul_comm s (2:ℝ)⁻¹]

private lemma embed_scalar (a : AtForm n 0) : embed a = a 0 • embed (oneAt n) := by
  funext p
  cases p with
  | zero =>
    rw [Pi.smul_apply,embed_same,embed_same]
    apply ContinuousAlternatingMap.ext
    intro w
    change a w = a 0 * 1
    rw [mul_one,Subsingleton.elim w 0]
  | succ p =>
    rw [Pi.smul_apply,embed_other _ (Nat.succ_ne_zero p),embed_other _ (Nat.succ_ne_zero p)]
    apply ContinuousAlternatingMap.ext
    intro w
    change (0:ℂ) = a 0 * 0
    rw [mul_zero]

end Review06.Polar
end


-- TangentWedge
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

variable (R : Ret A) (x : ↥A.X)

private def wedgeAt : ∀ p, AtForm A.N p → Module.End ℝ (Fiber A.N)
  | 0, b => cmult A.N (b 0)
  | p+1, b => ((p+1:ℕ):ℝ)⁻¹ •
    ∑ i, createAt (P R x.val (unitVector A.N i)) *
      wedgeAt p (b.curryLeft (unitVector A.N i))

private lemma wedgeAt_zero (b : AtForm A.N 0) (m : Fiber A.N) :
    wedgeAt R x 0 b m = b 0 • m := rfl

private lemma wedgeAt_step (b : AtForm A.N (p+1)) (m : Fiber A.N) :
    wedgeAt R x (p+1) b m = ((p+1:ℕ):ℝ)⁻¹ •
      ∑ i, createAt (P R x.val (unitVector A.N i))
        (wedgeAt R x p (b.curryLeft (unitVector A.N i)) m) := by
  rw [wedgeAt,LinearMap.smul_apply,LinearMap.sum_apply]
  rfl

private lemma wedgeAt_create (v : HSpace A.N) (b : AtForm A.N p) (m : Fiber A.N) :
    createAt v (wedgeAt R x p b m) =
      (-1:ℝ)^p • wedgeAt R x p b (createAt v m) := by
  induction p with
  | zero => rw [wedgeAt_zero,wedgeAt_zero,pow_zero,one_smul,create_cscale]
  | succ p ih =>
    rw [wedgeAt_step,wedgeAt_step,map_smul,map_sum,smul_comm ((-1:ℝ)^(p+1)),Finset.smul_sum,
      Finset.smul_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [create_swap,ih,map_smul,pow_succ,mul_neg,mul_one]
    congr 1
    exact (neg_smul ((-1:ℝ)^p) (createAt _ (wedgeAt R x p _ (createAt v m)))).symm

private lemma wedgeAt_component (b : AtForm A.N p) (m : Fiber A.N) (r : ℕ)
    (hm : pullL (P R x.val) r (m r) = m r) :
    wedgeAt R x p b m (r+p) = pullL (P R x.val) (r+p) (wed (m r) p b) := by
  induction p with
  | zero =>
    rw [wedgeAt_zero,Pi.smul_apply,wed_zero]
    change b 0 • m r = b 0 • pullL (P R x.val) r (m r)
    rw [hm]
  | succ p ih =>
    rw [wedgeAt_step,Pi.smul_apply,Finset.sum_apply]
    apply smul_right_injective (AtForm A.N (r+(p+1))) (by positivity : ((p+1:ℕ):ℝ) ≠ 0)
    dsimp only
    rw [smul_inv_smul₀ (by positivity : ((p+1:ℕ):ℝ) ≠ 0),← map_smul,wed_succ,map_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    let v := unitVector A.N i
    change eps (P R x.val v) (wedgeAt R x p (b.curryLeft v) m (r+p)) =
      pullL (P R x.val) (r+p+1) (eps v (wed (m r) p (b.curryLeft v)))
    rw [ih,pulling_eps]

private lemma sample_wedgeAt (b : Ω A p) (a : Whole A) (r : ℕ) :
    wedgeAt R x p (sample R x p b) (sampleAll R x a) (r+p) =
      sample R x (r+p) (mulClass b (a r)) := by
  rw [wedgeAt_component R x _ _ r (sample_flat R x (a r)),sample_mul,pull_wed,
    sample_flat]
  change wed (pullL (P R x.val) r (sample R x r (a r))) p _ = _
  rw [sample_flat]

end Review06.Polar
end


-- VolumeDual
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

private def oneForm (A : Variety) : Form A 0 := fun _ => oneAt A.N
private lemma one_sm (A : Variety) : Smooth (oneForm A) := contDiff_const
private def oneClass (A : Variety) := mark A (one_sm A)

private lemma one_closed (A : Variety) : e (oneClass A) = 0 := by
  rw [oneClass,e_mark,mark_zero]
  intro U g hg y hy w
  unfold EvalAt oneForm
  rw [extDeriv,fderiv_fun_const,Pi.zero_apply,ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp

private lemma one_balanced (A : Variety) : Balanced (oneClass A) := by
  intro z _
  rw [oneClass,phase_mark,mark_eq]
  intro U g hg y hy w
  rfl

variable (R : Ret A) (x : ↥A.X)

private def oneH : Harmonic R 0 := ⟨oneClass A,by
  change fullLap R 0 (oneClass A) = 0
  rw [fullLap,LinearMap.comp_apply,one_closed,map_zero]⟩

private def yAll : Whole A := dualAll R (atDegree (V:=Ω A) 0 (oneClass A))
private def yTop : Harmonic R (2*A.d) := dualPart R (oneH R) (2*A.d)

private lemma yTop_val : (yTop R).val = yAll R (2*A.d) :=
  dualPart_val R (oneH R) (2*A.d)

private lemma yTop_balanced : Balanced (yTop R).val :=
  dualPart_balanced R (oneH R) (one_balanced A) _

private lemma sample_one : sample R x 0 (oneClass A) = oneAt A.N := by
  rw [oneClass,sample_mark]
  rfl

private lemma sample_y : sampleAll R x (yAll R) = dualFiber R x (embed (oneAt A.N)) := by
  rw [yAll,sample_dual,sample_embed,sample_one]

private lemma sample_y_nonzero : sampleAll R x (yAll R) ≠ 0 := by
  rw [sample_y]
  intro h
  have e := dualFiber_inj R x (h.trans (map_zero (dualFiber R x)).symm)
  have v := congrFun e 0
  rw [embed_same] at v
  have z : (1:ℂ) = 0 := DFunLike.congr_fun v 0
  exact one_ne_zero z

end Review06.Polar
end


-- TopVolume
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

variable (R : Ret A) (x : ↥A.X)

private lemma y_create (v : HSpace A.N) :
    createAt (P R x.val v) (sampleAll R x (yAll R)) = 0 := by
  rw [sample_y,created_dual,insert_empty,map_zero]
  exact map_zero (LinearMap.lsmul ℝ (Fiber A.N) normalization)

private lemma y_count :
    countAt A.N (sampleAll R x (yAll R)) = (2*(A.d:ℝ)) • sampleAll R x (yAll R) := by
  rw [← euler_frame R x _ (frameE R x),← traceE R x]
  refine Eq.trans ?_ (Finset.sum_smul (s:=Finset.univ) (f:=fun i => metric (Evec R x i) (Evec R x i))
    (x:=sampleAll R x (yAll R))).symm
  apply Finset.sum_congr rfl
  intro i _
  have h : createAt (Evec R x i) (sampleAll R x (yAll R)) = 0 := by
    rw [← show P R x.val (unitVector A.N i) = Evec R x i from field_value R i x.val]
    exact y_create R x _
  rw [create_insert,h,map_zero,sub_zero]

private lemma y_component_vanish (h : q ≠ 2*A.d) : sampleAll R x (yAll R) q = 0 := by
  have f := congrFun (y_count R x) q
  rw [countAt_val,Pi.smul_apply] at f
  apply ContinuousAlternatingMap.ext
  intro v
  let w := sampleAll R x (yAll R) q v
  have s : (q:ℝ) • w = (2*(A.d:ℝ)) • w := DFunLike.congr_fun f v
  rw [Complex.real_smul,Complex.real_smul] at s
  by_contra hz
  have hz' : w ≠ 0 := hz
  have eq := Complex.ofReal_injective (mul_right_cancel₀ hz' s)
  exact h (by exact_mod_cast eq)

private lemma volume_nonzero : sample R x (2*A.d) (yTop R).val ≠ 0 := by
  rw [yTop_val]
  intro h
  apply sample_y_nonzero R x
  funext q
  by_cases eq : q = 2*A.d
  · subst q
    exact h
  · exact y_component_vanish R x eq

end Review06.Polar
end


-- PairCoefficient
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

private def wFactor : ℕ → ℝ
  | 0 => 1
  | p+1 => ((p+1:ℕ):ℝ)⁻¹ * ((-1:ℝ)^p * (normalization * wFactor p))

private lemma wFactor_ne (p : ℕ) : wFactor p ≠ 0 := by
  induction p with
  | zero => exact one_ne_zero
  | succ p ih =>
    rw [wFactor]
    exact mul_ne_zero (by positivity) (mul_ne_zero (by simp) (mul_ne_zero normalization_ne ih))

variable (R : Ret A) (x : ↥A.X)

private def doublePair (b a : AtForm A.N p) : ℂ :=
  ∑ w : Fin p → Index A.N, b (fun i => unitVector A.N (w i)) *
    a (fun i => spinP R x (unitVector A.N (w i)))

private lemma double_zero (b a : AtForm A.N 0) : doublePair R x b a = b 0 * a 0 := by
  have h (w : Fin 0 → Index A.N) : b (fun i => unitVector A.N (w i)) *
      a (fun i => spinP R x (unitVector A.N (w i))) = b 0 * a 0 := by
    exact congrArg₂ (· * ·) (congrArg b (Subsingleton.elim _ _)) (congrArg a (Subsingleton.elim _ _))
  simp only [doublePair,h,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    pow_zero,one_smul]

private lemma double_step (b a : AtForm A.N (p+1)) :
    doublePair R x b a = ∑ i, doublePair R x (b.curryLeft (unitVector A.N i))
      (a.curryLeft (spinP R x (unitVector A.N i))) := by
  let u := fun j => spinP R x (unitVector A.N j)
  change (∑ w : Fin (p+1) → Index A.N, b (fun i => unitVector A.N (w i)) *
      a (fun i => u (w i))) = _
  rw [tuple_cons]
  simp only [map_cons]
  rfl

private lemma cSum_fiber {ι : Type} [Fintype ι] (f : ι → ℂ) (v : Fiber n) :
    (∑ i, f i) • v = ∑ i, f i • v :=
  Finset.sum_smul (s:=Finset.univ) (f:=f) (x:=v)

private lemma dual_pair (b a : AtForm A.N p) :
    wedgeAt R x p b (dualFiber R x (embed a)) =
      wFactor p • doublePair R x b a • dualFiber R x (embed (oneAt A.N)) := by
  induction p with
  | zero =>
    rw [wedgeAt_zero,double_zero,embed_scalar a,dualFiber_cscale,smul_smul,wFactor,one_smul]
  | succ p ih =>
    rw [wedgeAt_step,double_step,wFactor,mul_smul,mul_smul,mul_smul]
    rw [cSum_fiber]
    simp only [wedgeAt_create,created_dual,insert_embed,map_smul,ih,Finset.smul_sum]

private lemma sampled_pair (b : Ω A p) (a : Harmonic R p) (r : ℕ) :
    sample R x (r+p) (mulClass b (dualPart R a r).val) =
      wFactor p • doublePair R x (sample R x p b) (sample R x p a.val) •
        sampleAll R x (yAll R) (r+p) := by
  rw [dualPart_val,← sample_wedgeAt,sample_dual,sample_embed,dual_pair,sample_y,
    Pi.smul_apply,Pi.smul_apply]

end Review06.Polar
end


-- MirrorForms
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

open Review06.Rham Review06.SimplexStokes Review06.Kahler.Mean MeasureTheory

private def mirror (u : AmbientForm (HSpace n) p) : AmbientForm (HSpace n) p :=
  fun x => (Complex.conjCLE : ℂ →L[ℝ] ℂ).compContinuousAlternatingMap (u x)

private lemma mirror_eval (u : AmbientForm (HSpace n) p) (x : HSpace n) (w : Fin p → HSpace n) :
    mirror u x w = conj (u x w) := rfl

private lemma mirror_sm {u : AmbientForm (HSpace n) p} (hu : Smooth u) : Smooth (mirror u) := by
  apply from_evaluations
  intro w
  exact Complex.conjCLE.contDiff.comp (eval_smooth (v:=fun _ => w) hu (fun _ => contDiff_const))

private lemma mirror_period (u : AmbientForm (HSpace n) p) (c : Chain p (HSpace n)) :
    ρ (mirror u) c = conj (ρ u c) := by
  simp only [rho_val,period,Finsupp.sum,map_sum,map_mul,map_ratCast,simplexPeriod,
    mirror_eval,integral_conj]

private def barClass (a : Ω A p) : Ω A p := mark A (mirror_sm (rep_ok a))

private lemma bar_read (a : Ω A p) (t : ClosedChain A p) :
    readPeriod t (barClass a) = conj (readPeriod t a) := by
  rw [barClass,read_mark,mirror_period]
  rfl

private lemma bar_closed {a : Ω A p} (h : e a = 0) : e (barClass a) = 0 := by
  rw [barClass,e_mark,mark_zero]
  apply cocycle_closed (A:=A) ⟨_,mirror_sm (rep_ok a)⟩
  intro c hc
  change ρ (mirror (rep a)) (boundary p c) = 0
  rw [mirror_period,closed_cocycle (rep_ok a) (closed_rep h) c hc,map_zero]

private lemma sample_bar (R : Ret A) (x : ↥A.X) (a : Ω A p) (w : Fin p → HSpace A.N) :
    sample R x p (barClass a) w = conj (sample R x p a w) := by
  rw [barClass,sample_mark]
  rfl

private lemma sample_spin (R : Ret A) (x : ↥A.X) {a : Ω A p} (ha : Balanced a)
    (w : Fin p → HSpace A.N) :
    sample R x p a (fun i => spinP R x (w i)) = sample R x p a w := by
  have h : sample R x p (j a) = sample R x p a := by rw [ha.j_fixed]
  obtain ⟨b,hb,rfl⟩ := exists_mark a
  rw [j_mark,sample_mark,sample_mark] at h
  rw [sample_mark]
  refine Eq.trans ?_ (DFunLike.congr_fun h w)
  apply congrArg (b x.val)
  funext i
  change P R x.val (spinP R x (w i)) = turn x.val (P R x.val (w i))
  exact P_fixed R x.property (turn_tangent R x.property (P_tan R x.property _))

end Review06.Polar
end


-- PositiveDualPair
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

open Review06.Kahler.Mean
variable (R : Ret A) (x : ↥A.X)

private def orientationH (q : ℕ) := dualPart R (oneH R) q

private lemma orientation_val (q : ℕ) : (orientationH R q).val = yAll R q :=
  dualPart_val R (oneH R) q

private lemma orientation_ne (ht : q = 2*A.d) :
    sample R x q (orientationH R q).val ≠ 0 := by
  subst q
  exact volume_nonzero R x

private lemma orientation_balanced (q : ℕ) : Balanced (orientationH R q).val :=
  dualPart_balanced R (oneH R) (one_balanced A) _

private lemma anti_pair {u : Ω A p} (h : Balanced u) :
    doublePair R x (sample R x p (barClass u)) (sample R x p u) =
      (rawDot (sample R x p u) (sample R x p u) : ℂ) := by
  rw [doublePair,rawDot,evaluate2,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro w _
  let v := fun i => unitVector A.N (w i)
  rw [sample_bar,sample_spin R x h v,real_inner_self_eq_norm_sq,mul_comm,Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

variable {R}

private lemma anti_wedge (u : Harmonic R p) (h : Balanced u.val) (r : ℕ) :
    sample R x (r+p) ((wFactor p)⁻¹ • mulClass (barClass u.val) (dualPart R u r).val) =
      rawDot (sample R x p u.val) (sample R x p u.val) •
        sample R x (r+p) (orientationH R (r+p)).val := by
  rw [map_smul,sampled_pair,anti_pair R x h,inv_smul_smul₀ (wFactor_ne p),orientation_val]
  exact Complex.coe_smul (rawDot (sample R x p u.val) (sample R x p u.val))
    (sampleAll R x (yAll R) (r+p))

private lemma dot_scaling (a : AtForm n p) (s : ℝ) : rawDot (s • a) a = s * rawDot a a := by
  simp only [rawDot,evaluate2,ContinuousAlternatingMap.smul_apply,real_inner_smul_left,Finset.mul_sum]

private lemma ip_zero_on_cycles (I : Mean R) (u : Ω A q) (cl : e u = 0)
    (h : ∀ t, readPeriod t u = 0) (v : Harmonic R q) : I.ip u v.val = 0 := by
  cases q with
  | zero => rw [zero_periods_const u h,I.ip_zero_left]
  | succ q =>
    obtain ⟨b,hb⟩ := zero_periods_exact u cl h
    rw [hb,I.green,harm_delta,I.ip_symm b,I.ip_zero_left,neg_zero]

private lemma force_zero (I : Mean R) (u v : Ω A q)
    (h : I.ip u v = 0)
    (hn : ∀ y, 0 ≤ rawDot (sample R y q u) (sample R y q v)) :
    rawDot (sample R x q u) (sample R x q v) = 0 := by
  let D := fiber_cont R (rep_ok u) (rep_ok v)
  have hz := (mul_eq_zero.mp h).resolve_left (weight_pos q).ne'
  exact I.strict D (fun y hy => hn ⟨y,hy⟩) hz _ x.property
end Review06.Polar
end

noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
open Review06.Rham Review06.SimplexStokes Review06.Kahler.Mean
variable {n m d q p r : ℕ} {A : Variety} {R : Ret A}

/-- Undo the quarter-turn in the Lefschetz dual. It is unnecessary to
assume the input form fixed under complex rotations for ordinary duality. -/
def untwist (u : Harmonic R p) : Harmonic R p :=
  ⟨phaseR (-Complex.I) u.val, phase_harm (by simp : ‖-Complex.I‖ = 1) u⟩

lemma spin_untwist (x : ↥A.X) (u : Harmonic R p) (w : Fin p → HSpace A.N) :
    sample R x p (untwist u).val (fun i => spinP R x (w i)) = sample R x p u.val w := by
  have h : j (untwist u).val = u.val := by
    rw [← phase_I]
    change phaseR Complex.I (phaseR (-Complex.I) u.val) = _
    rw [phase_mul,neg_mul,Complex.I_mul_I,neg_neg,phase_one]
  refine Eq.trans ?_ (DFunLike.congr_fun (congrArg (sample R x p) h) w)
  generalize (untwist u).val = a
  obtain ⟨b,hb,rfl⟩ := exists_mark a
  rw [j_mark,sample_mark,sample_mark]
  refine congrArg (b x.val) ?_
  funext i
  change P R x.val (spinP R x (w i)) = turn x.val (P R x.val (w i))
  exact P_fixed R x.property (turn_tangent R x.property (P_tan R x.property _))

lemma twisted_pair (x : ↥A.X) (u : Harmonic R p) :
    doublePair R x (sample R x p (barClass u.val)) (sample R x p (untwist u).val) =
      (rawDot (sample R x p u.val) (sample R x p u.val) : ℂ) := by
  rw [doublePair,rawDot,evaluate2,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro w _
  let v := fun i => unitVector A.N (w i)
  rw [sample_bar,spin_untwist x u v,real_inner_self_eq_norm_sq,mul_comm,Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

lemma twisted_wedge (x : ↥A.X) (u : Harmonic R p) (r : ℕ) :
    sample R x (r+p) ((wFactor p)⁻¹ • mulClass (barClass u.val) (dualPart R (untwist u) r).val) =
      rawDot (sample R x p u.val) (sample R x p u.val) •
        sample R x (r+p) (orientationH R (r+p)).val := by
  rw [map_smul,sampled_pair,twisted_pair x u,inv_smul_smul₀ (wFactor_ne p),orientation_val]
  exact Complex.coe_smul (rawDot (sample R x p u.val) (sample R x p u.val))
    (sampleAll R x (yAll R) (r+p))
lemma general_detects (u : Harmonic R p) (nz : u.val ≠ 0)
    (ht : r+p = 2*A.d) :
    ∃ t, readPeriod t (mulClass (barClass u.val) (dualPart R (untwist u) r).val) ≠ 0 := by
  by_contra! hz
  obtain ⟨I⟩ := has_mean R
  let a := (wFactor p)⁻¹ • mulClass (barClass u.val) (dualPart R (untwist u) r).val
  let v := orientationH R (r+p)
  have h0 : I.ip a v.val = 0 := by
    apply ip_zero_on_cycles I a (above_top _ (by omega))
    intro t
    unfold a
    rw [map_smul,hz t,smul_zero]
  have hf (y : ↥A.X) :
      rawDot (sample R y _ a) (sample R y _ v.val) =
        rawDot (sample R y _ u.val) (sample R y _ u.val) *
        rawDot (sample R y _ v.val) (sample R y _ v.val) := by
    unfold a v
    rw [twisted_wedge y u,dot_scaling]
  apply nz
  apply sample_zero R
  intro y
  have f := force_zero y I a v.val h0 (fun t => by
    rw [hf t]
    exact mul_nonneg (dot_nonneg _) (dot_nonneg _))
  rw [hf] at f
  exact dot_pos _ ((mul_eq_zero.mp f).resolve_right (fun he => orientation_ne R y ht (dot_pos _ he)))
end Review06.Polar
end

noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
open Review06.Rham Review06.SimplexStokes Review06.Kahler.Mean
variable {n m d q p r : ℕ} {A : Variety} {R : Ret A}

/-- A closed degree-zero form is constant on a connected variety. -/
lemma constant_on_X {a : Form A 0} (ha : Smooth a) (cl : Closed A a)
    {x y : HSpace A.N} (hx : x ∈ A.X) (hy : y ∈ A.X) : a x = a y := by
  refine A.smooth.2.1.isPreconnected.induction₂ (fun u v => a u = a v) ?_
    (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hx hy
  intro u hu
  obtain ⟨U,V,g,h,hg,op,uv,im,ch,inv,_⟩ := A.smooth.2.2 u hu
  let F := fun z => projPt (g z)
  have back (w) (hw : w ∈ A.X ∩ V) : h w ∈ U ∧ F (h w) = w := by
    rw [← im] at hw
    obtain ⟨z,hz,rfl⟩ := hw
    rw [inv z hz]
    exact ⟨hz,rfl⟩
  obtain ⟨hu',fu⟩ := back u ⟨hu,uv⟩
  obtain ⟨r,pr,sub⟩ := Metric.isOpen_iff.mp hg.1 _ hu'
  have df (z) (hz : z ∈ U) : DifferentiableAt ℝ F z :=
    ((FiniteCycleTemplates.W863HolomorphicCharts.projected hg z hz).contDiffAt
      (hg.1.mem_nhds hz)).differentiableAt (by simp)
  have da := ha.differentiable (by simp)
  have van : (Metric.ball (h u) r).EqOn (fderiv ℝ (a ∘ F)) 0 := by
    intro z hz
    rw [fderiv_comp z (da _) (df _ (sub hz))]
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousAlternatingMap.ext
    intro w
    have e := cl U g hg z (sub hz) (Fin.cons v (0 : Fin 0 → HChartSpace A.d))
    simp only [EvalAt,extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_succ,
      Fin.cons_zero,Fin.val_zero,pow_zero,one_smul,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at e
    change fderiv ℝ a (F z) (fderiv ℝ F z v) w = 0
    convert e using 1
    exact congrArg _ (Subsingleton.elim _ _)
  have eq (x y) (hx : x ∈ Metric.ball (h u) r) (hy : y ∈ Metric.ball (h u) r) := Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball (h u) r).isPreconnected
    (fun z hz => ((da _).comp z (df _ (sub hz))).differentiableWithinAt) van hx hy
  have hv : ∀ᶠ w in 𝓝[A.X ∩ V] u, h w ∈ Metric.ball (h u) r :=
    (ch u ⟨hu,uv⟩).eventually (Metric.ball_mem_nhds _ pr)
  rw [nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (op.mem_nhds uv))] at hv
  filter_upwards [hv,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (op.mem_nhds uv)] with w hw xw vw
  have t := eq _ _ (Metric.mem_ball_self pr) hw
  rwa [Function.comp_apply,Function.comp_apply,fu,(back w ⟨xw,vw⟩).2] at t

lemma degree_zero (x : ↥A.X) (u : Harmonic R 0) (hz : sample R x 0 u.val 0 = 0) :
    u.val = 0 := by
  apply sample_zero R
  intro y
  apply ContinuousAlternatingMap.ext
  intro v
  change rep u.val y.val (fun i => P R y.val (v i)) = 0
  rw [constant_on_X (rep_ok _) (closed_rep (harm_d u)) y.property x.property]
  exact (congrArg (rep u.val x.val) (Subsingleton.elim _ (fun i : Fin 0 => P R x.val 0))).trans hz

def topEval (R : Ret A) (x : ↥A.X) (p : ℕ) : Harmonic R p →ₗ[ℝ] ℂ where
  toFun u := sample R x 0 (dualPart R (untwist u) 0).val 0
  map_add' u v := by
    simp only [dualPart_val,untwist,Submodule.coe_add,map_add,Pi.add_apply,
      ContinuousAlternatingMap.add_apply]
  map_smul' c u := by
    simp only [dualPart_val,untwist,Submodule.coe_smul,map_smul,Pi.smul_apply,
      ContinuousAlternatingMap.smul_apply,RingHom.id_apply]

lemma topEval_inj (R : Ret A) (x : ↥A.X) (ht : p = 2*A.d) :
    Function.Injective (topEval R x p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u h
  have z := degree_zero x (dualPart R (untwist u) 0) h
  apply Subtype.ext
  change u.val = 0
  apply sample_zero R
  intro y
  have e := twisted_wedge y u 0
  rw [map_smul,sample_mul,z,map_zero] at e
  have wz : wed (0 : AtForm A.N 0) p (sample R y p (barClass u.val)) = 0 :=
    LinearMap.congr_fun (map_zero (wedB (n:=A.N) 0 p)) _
  rw [wz] at e
  have e0 := e.symm.trans (smul_zero (A:=AtForm A.N (0+p)) (wFactor p)⁻¹)
  exact dot_pos _ ((smul_eq_zero.mp e0).resolve_right (orientation_ne R y (by omega)))

lemma top_period_inj (t : ClosedChain A p) (ht : p = 2*A.d)
    (B : Probe A.N p) (cl : Cocycle A.X B) (h : B t.val = 1) :
    Function.Injective ((readPeriod t).comp (Harm R p).subtype) := by
  obtain ⟨x,hx⟩ := A.smooth.2.1.1
  have hi := topEval_inj R ⟨x,hx⟩ ht
  let _ : FiniteDimensional ℝ (Harmonic R p) := FiniteDimensional.of_injective (topEval R ⟨x,hx⟩ p) hi
  let L := (readPeriod t).comp (Harm R p).subtype
  have onto : Function.Surjective L := by
    intro c
    obtain ⟨u,hu⟩ := harm_represents R (c • B) (fun a ha => by
      rw [LinearMap.smul_apply,cl a ha,smul_zero])
    refine ⟨u,?_⟩
    change readPeriod t u.val = c
    rw [hu t,LinearMap.smul_apply,h,smul_eq_mul,mul_one]
  have eq := le_antisymm (LinearMap.finrank_le_finrank_of_injective hi)
    (LinearMap.finrank_le_finrank_of_surjective onto)
  change Function.Injective L
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K:=ℝ) (V:=Harmonic R p) (V₂:=ℂ) eq (f:=L)).mpr
  exact onto
end Review06.Polar
end

noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
open Review06.Rham Review06.SimplexStokes Review06.Kahler.Mean
variable {n m d q p r : ℕ} {A : Variety} {R : Ret A}

open FiniteCycleTemplates.W863SupportClasses FiniteCycleTemplates.W863SingularHomology
open FiniteCycleTemplates.W863PrismSupport (sum_on_support)
open Review06.Tagged

variable {X : Set (HSpace n)}

def boundaries (X : Set (HSpace n)) (p : ℕ) :=
  (supportedChains (p+1) X).map (boundary p)

lemma boundary_mem {a : Chain (p+1) (HSpace n)} (h : ChainIn X a) :
    boundary p a ∈ boundaries X p :=
  ⟨a,(mem_supportedChains X _).mpr h,rfl⟩

def singularClosed {V : Type} [AddCommGroup V] [Module ℚ V]
    (X : Set (HSpace n)) (B : Chain p (HSpace n) →ₗ[ℚ] V) : Prop :=
  ∀ a, ChainIn X a → B (boundary p a) = 0

lemma extend_closed (sx : SmoothProj n d X) {B : Probe n p} (h : Cocycle X B) :
    ∃ D : Probe n p, singularClosed X D ∧ ∀ c ∈ smoothChains X p, B c = D c := by
  let Q := boundaries X p
  let S := smoothChains X p
  obtain ⟨l,hl⟩ := factor_probe (Q.mkQ.comp S.subtype) (B.comp S.subtype) (by
    intro u hu
    change Q.mkQ u.val = 0 at hu
    obtain ⟨a,ia,ha⟩ := (Submodule.Quotient.mk_eq_zero Q).mp hu
    have ha' : boundary p a = u.val := ha
    have reg : Review06.Smoothing.regularBoundary a := by
      change IsSmoothChain (boundary p a)
      rw [ha']
      exact u.property.2
    obtain ⟨v,iv,sv,b,_,hb⟩ := Review06.Smoothing.relative_smoothing sx
      ((mem_supportedChains X a).mp ia) reg
    have z := boundary_boundary p b
    rw [hb,map_sub,ha'] at z
    change B u.val = 0
    rw [sub_eq_zero.mp z]
    exact h _ ⟨iv,sv⟩)
  refine ⟨l.comp Q.mkQ,?_,fun c hc => hl ⟨c,hc⟩⟩
  intro c hc
  rw [LinearMap.comp_apply,show Q.mkQ (boundary p c) = 0 from
    (Submodule.Quotient.mk_eq_zero Q).mpr (boundary_mem hc),map_zero]

lemma in_pt {s : Simplex q (HSpace n)} (hs : ∀ x, s x ∈ X) :
    ChainIn X (pt s) := by
  intro b hb
  by_cases h : b = s
  · subst b; exact hs
  · exact (hb (Finsupp.single_eq_of_ne h)).elim

lemma on_chains {V : Type} [AddCommGroup V] [Module ℚ V]
    (L M : Chain q (HSpace n) →ₗ[ℚ] V)
    (h : ∀ s, (∀ x, s x ∈ X) → L (pt s) = M (pt s)) {c} (hc : ChainIn X c) :
    L c = M c := by
  rw [sum_on_support L,sum_on_support M]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [show Finsupp.single s (c s) = c s • pt s by simp [pt],map_smul,map_smul,
    h s (hc s (Finsupp.mem_support_iff.mp hs))]

lemma star_singular {D : Probe n q} {C : Probe n p}
    (hd : singularClosed X D) (hc : singularClosed X C) :
    singularClosed X (starP D C rfl) := by
  intro a ha
  rw [starP_boundary]
  have h₁ : starP (D.comp (boundary q)) C (by omega : q+1+p=q+p+1) a = 0 := by
    apply on_chains _ 0 _ ha
    intro s hs
    rw [starP_pt,LinearMap.comp_apply,hd _ (in_pt (fun x => hs _)),mul_zero]
    rfl
  have h₂ : starP D (C.comp (boundary p)) (by omega : q+(p+1)=q+p+1) a = 0 := by
    apply on_chains _ 0 _ ha
    intro s hs
    rw [starP_pt,LinearMap.comp_apply,hc _ (in_pt (fun x => hs _)),zero_mul]
    rfl
  rw [h₁,h₂,smul_zero,add_zero]

lemma rational_cap (D : Probe n q) (f : QProbe (HSpace n) p) (π : ℂ →ₗ[ℚ] ℚ)
    (c : Chain (q+p) (HSpace n)) :
    π (starP D (inclusion.comp f) rfl c) = f (capQ (π.comp D) rfl c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | single s c =>
    rw [show Finsupp.single s c = c • pt s by simp [pt],map_smul,map_smul,map_smul,map_smul,
      cap_pt,map_smul,starP_pt,LinearMap.comp_apply,incl_rat,← Rat.smul_def,map_smul,
      LinearMap.comp_apply,smul_eq_mul,smul_eq_mul,mul_comm (f _)]
    simp only [smul_eq_mul]

lemma separate {V : Type} [AddCommGroup V] [Module ℚ V] (S : Submodule ℚ V)
    (x : V) (hx : x ∉ S) :
    ∃ f : V →ₗ[ℚ] ℚ, f x = 1 ∧ ∀ y ∈ S, f y = 0 := by
  obtain ⟨f,hf,ht⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  refine ⟨(f x)⁻¹ • f,by simp [hf],?_⟩
  intro y hy
  have z : f y ∈ S.map f := ⟨y,hy,rfl⟩
  rw [ht,Submodule.mem_bot] at z
  simp [z]

lemma tq {f : QProbe (HSpace n) p} (h : singularClosed X f) :
    singularClosed X (inclusion.comp f) := by
  intro c hc
  rw [LinearMap.comp_apply,h c hc,map_zero]

lemma reachable (u : Chain (q+p) (HSpace n)) (x : Chain p (HSpace n))
    (test : ∀ f : QProbe (HSpace n) p, singularClosed X f → f x = 1 →
      ∃ v : QProbe (HSpace n) q, singularClosed X v ∧ f (capQ v rfl u) ≠ 0) :
    ∃ v : QProbe (HSpace n) q, singularClosed X v ∧
      ∀ f : QProbe (HSpace n) p, singularClosed X f → f (capQ v rfl u) = f x := by
  let W : Submodule ℚ (QProbe (HSpace n) q) := (boundaries X q).dualAnnihilator
  have mem (v : QProbe (HSpace n) q) : v ∈ W ↔ singularClosed X v := by
    unfold W
    rw [Submodule.mem_dualAnnihilator]
    constructor
    · intro h a ha; exact h _ (boundary_mem ha)
    · rintro h _ ⟨a,ha,rfl⟩
      exact h a ((mem_supportedChains X a).mp ha)
  let L : QProbe (HSpace n) q →ₗ[ℚ] Chain p (HSpace n) :=
    { toFun := fun v => capQ v rfl u
      map_add' := by
        intro a b
        suffices capQ (p:=p) (a+b) rfl = capQ a rfl + capQ b rfl from LinearMap.congr_fun this u
        apply Finsupp.lhom_ext'
        intro s
        apply LinearMap.ext_ring
        change capQ (a+b) rfl (pt s) = capQ a rfl (pt s) + capQ b rfl (pt s)
        rw [cap_pt,cap_pt,cap_pt,LinearMap.add_apply,add_smul]
      map_smul' := by
        intro r a
        suffices capQ (p:=p) (r • a) rfl = r • capQ a rfl from LinearMap.congr_fun this u
        apply Finsupp.lhom_ext'
        intro s
        apply LinearMap.ext_ring
        change capQ (r • a) rfl (pt s) = r • capQ a rfl (pt s)
        rw [cap_pt,cap_pt,LinearMap.smul_apply,smul_smul,smul_eq_mul] }
  have inside : x ∈ W.map L ⊔ boundaries X p := by
    by_contra outside
    obtain ⟨f,fx,z⟩ := separate _ _ outside
    have closed : singularClosed X f := fun b hb =>
      z _ (Submodule.mem_sup_right (boundary_mem hb))
    obtain ⟨v,hv,nz⟩ := test f closed fx
    exact nz (z _ (Submodule.mem_sup_left (show L v ∈ W.map L from ⟨v,(mem v).mpr hv,rfl⟩)))
  obtain ⟨_,⟨v,hv,rfl⟩,_,⟨a,ha,rfl⟩,rfl⟩ := Submodule.mem_sup.mp inside
  refine ⟨v,(mem v).mp hv,?_⟩
  intro f hf
  rw [map_add,hf a ((mem_supportedChains X a).mp ha),add_zero]
  rfl
end Review06.Polar
end

noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
open Review06.Rham Review06.SimplexStokes Review06.Kahler.Mean
variable {n m d q p r : ℕ} {A : Variety} {R : Ret A}

/-- Evaluate the nonsingular pairing on the prescribed fundamental cycle. -/
lemma smooth_test (t : ClosedChain A (q+p)) (ht : q+p = 2*A.d)
    (ev : (-1:ℚ)^q = 1) (B : Probe A.N (q+p)) (cl : Cocycle A.X B) (h : B t.val = 1)
    (f : QProbe (HSpace A.N) p) (hf : singularClosed A.X f)
    (g : ClosedChain A p) (ng : f g.val ≠ 0) :
    ∃ D : Probe A.N q, singularClosed A.X D ∧ starP D (inclusion.comp f) rfl t.val ≠ 0 := by
  obtain ⟨R⟩ := has_ret A
  let C := inclusion.comp f
  have cc : Cocycle A.X C := fun c hc => tq hf c hc.1
  obtain ⟨a,ha⟩ := harm_represents R C cc
  have nz : a.val ≠ 0 := by
    intro z
    have e := ha g
    rw [z,map_zero] at e
    change 0 = inclusion _ at e
    rw [incl_rat] at e
    exact ng (by exact_mod_cast e.symm)
  let b := dualPart R (untwist a) q
  have db := closed_cocycle (rep_ok _) (closed_rep (harm_d b))
  obtain ⟨D,hd,hD⟩ := extend_closed A.smooth db
  refine ⟨D,hd,?_⟩
  intro vanished
  have e : readPeriod t (mulClass (barClass a.val) b.val) = 0 := by
    rw [period_mul _ _ ev (bar_closed (harm_d a)) (harm_d b)]
    have d : Cocycle A.X D := fun c hc => hd c hc.1
    rw [starP_change _ (closed_cocycle (rep_ok _) (closed_rep (bar_closed (harm_d a)))) _
      D (fun c hc _ => hD c hc) t.sm t.cyc]
    refine (starP_right (C':=C) d ?_ t.sm t.cyc).trans vanished
    intro c hc zc
    let w : ClosedChain A p := ⟨c,hc,zc⟩
    change readPeriod w (barClass a.val) = C w.val
    rw [bar_read,ha]
    simp [C,incl_rat]
  let w := mulClass (barClass a.val) b.val
  obtain ⟨v,hv⟩ := harm_of_closed R w (above_top _ (by omega))
  have vz : v = 0 := by
    apply top_period_inj t ht B cl h
    rw [map_zero]
    change readPeriod t v.val = 0
    rw [hv]
    exact e
  obtain ⟨s,hs⟩ := general_detects a nz ht
  apply hs
  change readPeriod s w = 0
  rw [← hv,vz,Submodule.coe_zero,map_zero]

variable {X : Set (HSpace n)}
lemma cap_test (sx : SmoothProj n d X) (ht : q+p = 2*d) (ev : (-1:ℚ)^q = 1)
    {u : Chain (q+p) (HSpace n)} (iu : ChainIn X u) (zu : IsCycle u)
    (nu : ¬∃ c, ChainIn X c ∧ boundary (q+p) c = u)
    (f : QProbe (HSpace n) p) (hf : singularClosed X f)
    {g : Chain p (HSpace n)} (ig : ChainIn X g) (sg : IsSmoothChain g) (zg : IsCycle g)
    (ng : f g ≠ 0) :
    ∃ v : QProbe (HSpace n) q, singularClosed X v ∧ f (capQ v rfl u) ≠ 0 := by
  obtain ⟨t,it,st,zt,c,ic,hc⟩ := Review06.Smoothing.smooth_cycle sx iu zu
  have nt : t ∉ boundaries X (q+p) := by
    rintro ⟨b,hb,be⟩
    apply nu
    refine ⟨b+c,?_,?_⟩
    · exact PDCycle.Core.chainIn_add
        ((FiniteCycleTemplates.W863SupportClasses.mem_supportedChains X b).mp hb) ic
    · rw [map_add,be,hc]; abel
  obtain ⟨B,hB,cb⟩ := separate _ t nt
  have cl : Cocycle X (inclusion.comp B) := by
    intro a ha
    rw [LinearMap.comp_apply,cb _ (boundary_mem ha.1),map_zero]
  let A : Variety := ⟨n,d,X,sx⟩
  obtain ⟨D,hD,nz⟩ := smooth_test (A:=A) ⟨t,⟨it,st⟩,zt⟩ ht ev (inclusion.comp B) cl
    (show inclusion (B t) = 1 by rw [hB,incl_rat,Rat.cast_one]) f hf ⟨g,⟨ig,sg⟩,zg⟩ ng
  let α := starP D (inclusion.comp f) rfl
  have e : α u = α t := by
    have eq : α (boundary _ c) = 0 := star_singular hD (tq hf) c ic
    rwa [hc,map_sub,sub_eq_zero] at eq
  have ne : α u ≠ 0 := by rw [e]; exact nz
  obtain ⟨π,eq,_⟩ := separate ⊥ (α u) (by simpa using ne)
  refine ⟨π.comp D,fun a h => by rw [LinearMap.comp_apply,hD a h,map_zero],?_⟩
  rw [← rational_cap]
  exact eq.trans_ne one_ne_zero

theorem cap_surjective (sx : SmoothProj n d X) (ht : q+p = 2*d) (ev : (-1:ℚ)^q = 1)
    (u : Chain (q+p) (HSpace n)) (iu : ChainIn X u) (zu : IsCycle u)
    (nu : ¬∃ c, ChainIn X c ∧ boundary (q+p) c = u)
    (x : Chain p (HSpace n))
    (hx : x ∈ Submodule.span ℚ {c : Chain p (HSpace n) | ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}) :
    ∃ v : QProbe (HSpace n) q, singularClosed X v ∧
      ∀ f : QProbe (HSpace n) p, singularClosed X f → f (capQ v rfl u) = f x := by
  apply reachable
  intro f hf fx
  by_contra h
  have van : Submodule.span ℚ {c : Chain p (HSpace n) | ChainIn X c ∧ IsSmoothChain c ∧ IsCycle c}
      ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro g ⟨ig,sg,zg⟩
    exact LinearMap.mem_ker.mpr (by
      by_contra ne
      exact h (cap_test sx ht ev iu zu nu f hf ig sg zg ne))
  exact one_ne_zero (fx.symm.trans (LinearMap.mem_ker.mp (van hx)))

open Review06.Tagged
lemma cap_faces (v : QProbe (HSpace n) q) (f : QProbe (HSpace n) p)
    (u : Chain (q+p) (HSpace n)) :
    (Finsupp.linearCombination ℚ (fun s : Simplex (q+p) (HSpace n) =>
      v (pt (front p q rfl s)) * f (pt (Tagged.back p q rfl s)))) u = f (capQ v rfl u) := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | single s c =>
    rw [Finsupp.linearCombination_single,show Finsupp.single s c = c • pt s by simp [pt],
      map_smul,map_smul,cap_pt,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul]

end Review06.Polar
end

-- CharacterSeparation
noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n m d q p r : ℕ} {A : Variety}

open Complex

private lemma negative_character (a b : ℕ) (h : a ≠ b) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z^a * (star z)^b = -1 := by
  let t := Real.pi / ((a:ℝ)-b)
  refine ⟨Complex.exp (t * I),norm_exp_ofReal_mul_I _,?_⟩
  have ne : (a:ℂ)-b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  have eq : (a:ℂ) * ((t:ℂ) * I) + (b:ℂ) * ((t:ℂ) * -I) = Real.pi * I := by
    unfold t
    rw [ofReal_div,ofReal_sub,ofReal_natCast,ofReal_natCast]
    field_simp
    ring
  change Complex.exp _ ^ a * conj (Complex.exp _) ^ b = _
  rw [← exp_conj,map_mul,conj_ofReal,conj_I,← exp_nat_mul,← exp_nat_mul,← exp_add,eq,exp_pi_mul_I]

private lemma neutral_character (k : ℕ) {z : ℂ} (hz : ‖z‖ = 1) : z^k * (star z)^k = 1 := by
  change z^k * (conj z)^k = _
  rw [← mul_pow,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz,one_pow,ofReal_one,one_pow]

end Review06.Polar
end

/-!
# An anti-invariant alternating top tensor vanishes

Following @William7743's WeightTop argument in R2.H1.R1.H2.R2.H3
for the real factor, but using a complex square root to show the
factor of an arbitrary scalar rotation is nonnegative. No choice
of nonreal character or explicit determinant evaluation is needed.
-/
noncomputable section
namespace ApproxRotation
open Module
variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] {q : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d11f6c932b5c4f74afaa9f8139415bfbba9adb87/proofs/wp-hodge-conjecture.R2.H1.R1.H2.R2.H3.lean#L41508-L41523
lemma factor (f : V →ₗ[ℝ] V) (dim : finrank ℝ V = q)
    (A : V [⋀^Fin q]→ₗ[ℝ] ℝ) (v : Fin q → V) :
    A (f ∘ v) = LinearMap.det f * A v := by
  let e := finBasisOfFinrankEq ℝ V dim
  have h (w : Fin q → V) : A w = A e * e.det w :=
    congrArg (fun g : V [⋀^Fin q]→ₗ[ℝ] ℝ => g w) (A.eq_smul_basis_det e)
  rw [h,h v,e.det_comp,mul_left_comm]

lemma square_neg {f : V →ₗ[ℝ] V} (dim : finrank ℝ V = q)
    (A : V [⋀^Fin q]→ₗ[ℝ] ℝ) (v : Fin q → V)
    (neg : A (f ∘ (f ∘ v)) = -A v) : A v = 0 := by
  rw [factor f dim A,factor f dim A] at neg
  by_contra nz
  have e : (LinearMap.det f)^2 = -1 := mul_right_cancel₀ nz
    (by rw [sq,mul_assoc,neg,neg_one_mul])
  exact (by have := sq_nonneg (LinearMap.det f); linarith)

theorem vanishes {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℝ E] (dim : finrank ℝ E = q)
    (A : E [⋀^Fin q]→ₗ[ℝ] ℂ) (v : Fin q → E) (z : ℂ)
    (neg : A (fun i => z • v i) = -A v) : A v = 0 := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq z (by decide : 0 < 2)
  let f : E →ₗ[ℝ] E := w • LinearMap.id
  have h : A (f ∘ (f ∘ v)) = -A v := by
    have e : f ∘ (f ∘ v) = fun i => z • v i := by
      funext i
      change w • w • v i = z • v i
      rw [← mul_smul,← sq,hw]
    rwa [e]
  have test (l : ℂ →ₗ[ℝ] ℝ) : l (A v) = 0 :=
    square_neg (f := f) dim (l.compAlternatingMap A) v
      ((congrArg l h).trans (map_neg _ _))
  exact Complex.ext (test Complex.reLm) (test Complex.imLm)

end ApproxRotation
end

/-!
Finite Fourier projections of alternating tensors.

Adapted from SmallHodge, proofs/wp-hodge-conjecture.R2.H1.R1.H2.R2.H2.lean
in lefttosolve2/open-math-agents, checkout d11f6c9. Original file
credits @William7743 (#327251) and @scipher888 (#366223) for the
reduction and chain arguments respectively. Only Fourier interpolation
on the scalar circle is used here, with ancillary derivative identities.
-/
namespace ApproxFourier
open Complex
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
theorem affine_curve (x v : E) (t : ℝ) :
    HasDerivAt (fun y : ℝ => x + y • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add x
theorem star_curve {f : ℝ → ℂ} {w : ℂ} (d : HasDerivAt f w 0) :
    HasDerivAt (fun t => star (f t)) (star w) 0 :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt _ d
theorem complex_smul_parts (z : ℂ) (v : E) :
    z • v = z.re • v + z.im • (I • v) := by
  conv_lhs => rw [← Complex.re_add_im z,add_smul,mul_smul,Complex.coe_smul,Complex.coe_smul]
end ApproxFourier
-- WeightCharacters
section
/-!
Separate the finitely many weights by differentiation along the
unit circle. No fixed choice of a primitive root is required.
-/
noncomputable section
namespace ApproxFourier
open Complex
open scoped ComplexConjugate
variable {q : ℕ}

def orbitWeight (i : Fin (q+1)) (z : ℂ) := z ^ i.val * (star z) ^ (q-i.val)

theorem weight_one (i : Fin (q+1)) : orbitWeight i 1 = 1 := by simp [orbitWeight]

theorem weight_mul (i : Fin (q+1)) (z w : ℂ) :
    orbitWeight i (z*w) = orbitWeight i z * orbitWeight i w := by
  simp only [orbitWeight,star_def,map_mul,mul_pow]
  ring

def orbitPhase (t : ℝ) := Complex.exp (t • I)

theorem phase_unit (t : ℝ) : ‖orbitPhase t‖ = 1 := by
  simp [orbitPhase,Complex.norm_exp,Complex.real_smul]

theorem weight_der (i : Fin (q+1)) :
    HasDerivAt (fun t : ℝ => orbitWeight i (orbitPhase t)) ((2 * (i.val:ℂ) - q) * I) 0 := by
  have h : HasDerivAt orbitPhase I 0 := by
    simpa [orbitPhase] using! (affine_curve (0:ℂ) I 0).cexp
  have h₀ : orbitPhase 0 = 1 := by simp [orbitPhase]
  have e : ((i.val:ℂ) * I) + (↑(q-i.val):ℂ) * (-I) = (2 * (i.val:ℂ) - q) * I := by
    rw [Nat.cast_sub (Nat.le_of_lt_succ i.isLt)]
    ring
  rw [← e]
  simpa only [orbitWeight,h₀,one_pow,star_one,star_def,conj_I,map_one,mul_one,one_mul]
    using! (h.fun_pow i.val).mul ((star_curve h).fun_pow (q-i.val))

theorem weight_separate {i j : Fin (q+1)} (ne : i ≠ j) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ orbitWeight i z ≠ orbitWeight j z := by
  by_contra! h
  have e : (fun t => orbitWeight i (orbitPhase t)) = fun t => orbitWeight j (orbitPhase t) :=
    funext fun t => h _ (phase_unit t)
  have d := weight_der i
  rw [e] at d
  have v := mul_right_cancel₀ I_ne_zero (d.unique (weight_der j))
  have w : (i.val:ℂ) = (j.val:ℂ) :=
    mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) (sub_left_inj.mp v)
  exact ne (Fin.ext (Nat.cast_injective (R := ℂ) w))

end ApproxFourier
end
end

-- WeightSamples
section
/-!
Finite interpolation by repeated translations. The index set and
coefficients depend only on the desired weight and total arity.
-/
noncomputable section
namespace ApproxFourier
open Set
variable {q : ℕ}

structure Sampler where
  index : Type
  finite : Fintype index
  point : index → ℂ
  unit : ∀ j, ‖point j‖ = 1
  coeff : index → ℂ

instance (R : Sampler) : Fintype R.index := R.finite

def Sampler.test (S : Sampler) : (ℂ → ℂ) →ₗ[ℂ] ℂ where
  toFun F := ∑ j, S.coeff j * F (S.point j)
  map_add' F G := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' a F := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

def Sampler.step (S : Sampler) {z : ℂ} (hz : ‖z‖ = 1) (x y : ℂ) : Sampler where
  index := S.index ⊕ S.index
  finite := inferInstance
  point := Sum.elim (fun j => z * S.point j) S.point
  unit := by
    rintro (j|j)
    · simp [hz,S.unit]
    · exact S.unit j
  coeff := Sum.elim (fun j => (x-y)⁻¹ * S.coeff j)
    (fun j => (-y * (x-y)⁻¹) * S.coeff j)

theorem Sampler.step_value (S : Sampler) {z : ℂ} (hz : ‖z‖ = 1) (x y : ℂ)
    (i : Fin (q+1)) :
    (S.step hz x y).test (orbitWeight i) = ((orbitWeight i z - y) / (x-y)) * S.test (orbitWeight i) := by
  change ((∑ j : S.index ⊕ S.index, (S.step hz x y).coeff j *
    orbitWeight i ((S.step hz x y).point j))) = _ * ∑ j, S.coeff j * orbitWeight i (S.point j)
  rw [Fintype.sum_sum_type,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Sampler.step,Sum.elim_inl,Sum.elim_inr,weight_mul]
  ring

theorem samples_for (i : Fin (q+1)) (B : Finset (Fin (q+1))) (hi : i ∉ B) :
    ∃ S : Sampler, S.test (orbitWeight i) = 1 ∧ ∀ j ∈ B, S.test (orbitWeight j) = 0 := by
  induction B using Finset.induction_on with
  | empty =>
    let S : Sampler := ⟨Unit,inferInstance,fun _ => 1,fun _ => norm_one,fun _ => 1⟩
    refine ⟨S,?_,by simp⟩
    change ∑ _ : Unit, (1:ℂ) * orbitWeight i 1 = 1
    simp [weight_one]
  | @insert j B _ ih =>
    have ne : i ≠ j := fun e => hi (Finset.mem_insert.mpr (.inl e))
    have hh : i ∉ B := fun h => hi (Finset.mem_insert.mpr (.inr h))
    obtain ⟨S,ok,zero⟩ := ih hh
    obtain ⟨z,hz,sep⟩ := weight_separate ne
    refine ⟨S.step hz (orbitWeight i z) (orbitWeight j z),?_,?_⟩
    · rw [Sampler.step_value,div_self (sub_ne_zero.mpr sep),ok,mul_one]
    · intro l hl
      rw [Sampler.step_value]
      rcases Finset.mem_insert.mp hl with rfl|h
      · rw [sub_self,zero_div,zero_mul]
      · rw [zero l h,mul_zero]

theorem weight_sampler (i : Fin (q+1)) :
    ∃ S : Sampler, ∀ j : Fin (q+1), S.test (orbitWeight j) = if j = i then 1 else 0 := by
  obtain ⟨S,h,z⟩ := samples_for i (Finset.univ.erase i) (Finset.notMem_erase _ _)
  refine ⟨S,fun j => ?_⟩
  split
  · subst j
    exact h
  · exact z j (Finset.mem_erase.mpr ⟨by assumption,Finset.mem_univ _⟩)

end ApproxFourier
end
end

-- OrbitSpan
section
/-!
The scalar orbit of an arbitrary real alternating q-form is in
the span of the q+1 complex characters. This holds before restriction
to the circle and uses no closedness assumption.
-/
noncomputable section
namespace ApproxFourier
open Complex Set ContinuousAlternatingMap
open scoped ComplexConjugate

def orbitSpan (q : ℕ) : Submodule ℂ (ℂ → ℂ) :=
  Submodule.span ℂ (range (orbitWeight (q := q)))

variable {q : ℕ} {F : ℂ → ℂ}

theorem orbit_variable (c : ℂ → ℂ)
    (next : ∀ i : Fin (q+1), ∃ j : Fin (q+1+1), ∀ z, c z * orbitWeight i z = orbitWeight j z)
    (h : F ∈ orbitSpan q) : (fun z => c z * F z) ∈ orbitSpan (q+1) := by
  unfold orbitSpan at h
  induction h using Submodule.span_induction with
  | mem _ hh =>
    obtain ⟨i,rfl⟩ := hh
    obtain ⟨j,hj⟩ := next i
    exact Submodule.subset_span ⟨j, (funext hj).symm⟩
  | zero =>
    simp only [Pi.zero_apply,mul_zero]
    exact (orbitSpan (q+1)).zero_mem
  | add A B _ _ ha hb =>
    simpa only [Pi.add_apply,mul_add,← Pi.add_def] using (orbitSpan (q+1)).add_mem ha hb
  | smul a A _ ha =>
    convert (orbitSpan (q+1)).smul_mem a ha using 1
    funext z
    exact mul_left_comm _ _ _

theorem orbit_parts (h : F ∈ orbitSpan q) :
    (fun z : ℂ => z.re • F z) ∈ orbitSpan (q+1) ∧
    (fun z : ℂ => z.im • F z) ∈ orbitSpan (q+1) := by
  have hu : (fun z => z * F z) ∈ orbitSpan (q+1) := by
    apply orbit_variable (fun z => z) _ h
    intro i
    refine ⟨i.succ,fun z => ?_⟩
    simp only [orbitWeight,Fin.val_succ,Nat.succ_sub_succ_eq_sub,pow_succ]
    ring
  have hv : (fun z => conj z * F z) ∈ orbitSpan (q+1) := by
    apply orbit_variable (fun z => conj z) _ h
    intro i
    refine ⟨i.castSucc,fun z => ?_⟩
    have e : q+1-i.val = q-i.val+1 := by omega
    simp only [orbitWeight,Fin.val_castSucc,e,pow_succ,star_def]
    ring
  have conj_parts (z : ℂ) : conj z = (z.re:ℂ) - (z.im:ℂ) * I := by apply Complex.ext <;> simp
  constructor
  · convert (orbitSpan (q+1)).smul_mem (2⁻¹:ℂ) ((orbitSpan (q+1)).add_mem hu hv) using 1
    funext z
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,Complex.real_smul,conj_parts]
    linear_combination (F z / 2) * (Complex.re_add_im z)
  · convert (orbitSpan (q+1)).smul_mem (-I/2) ((orbitSpan (q+1)).sub_mem hu hv) using 1
    funext z
    simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Complex.real_smul,conj_parts]
    linear_combination -(I * F z / 2) * (Complex.re_add_im z) + (z.im:ℂ) * F z * I_sq

theorem alternating_orbit {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E [⋀^Fin q]→L[ℝ] ℂ) (v : Fin q → E) :
    (fun z : ℂ => A (z • v)) ∈ orbitSpan q := by
  induction q with
  | zero =>
    have hm : orbitWeight (q := 0) 0 ∈ orbitSpan 0 := Submodule.subset_span ⟨0,rfl⟩
    convert (orbitSpan 0).smul_mem (A v) hm using 1
    funext z
    rw [Subsingleton.elim (z • v) v]
    simp [orbitWeight]
  | succ q ih =>
    let w := fun i : Fin q => v i.succ
    have hr := (orbit_parts (ih (A.curryLeft (v 0)) w)).1
    have hi := (orbit_parts (ih (A.curryLeft (I • v 0)) w)).2
    convert (orbitSpan (q+1)).add_mem hr hi using 1
    funext z
    have e : (z • v) = Matrix.vecCons (z • v 0) (z • w) := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [e,← curryLeft_apply_apply,complex_smul_parts z (v 0),map_add,
      map_smul _ z.re,map_smul _ z.im]
    <;> rfl

end ApproxFourier
end
end

-- FiniteFourier
section
/-!
Projection and inversion for orbit functions, obtained algebraically
from finite samples. They apply to every real alternating map at
every point without choosing a basis of the manifold.
-/
noncomputable section
namespace ApproxFourier
variable {q : ℕ}

def selector (i : Fin (q+1)) := Classical.choose (weight_sampler i)

theorem selector_test (i j : Fin (q+1)) :
    (selector i).test (orbitWeight j) = if j = i then 1 else 0 :=
  Classical.choose_spec (weight_sampler i) j

theorem weight_expansion {F : ℂ → ℂ} (h : F ∈ orbitSpan q) (z : ℂ) :
    ∑ i : Fin (q+1), orbitWeight i z * (selector i).test F = F z := by
  unfold orbitSpan at h
  induction h using Submodule.span_induction with
  | mem _ hf =>
    obtain ⟨j,rfl⟩ := hf
    simp [selector_test]
  | zero => simp
  | add A B _ _ hA hB =>
    simp only [map_add,mul_add,Finset.sum_add_distrib,hA,hB,Pi.add_apply]
  | smul a A _ ha =>
    simp only [map_smul,smul_eq_mul,Pi.smul_apply]
    rw [← ha,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem selector_translate {F : ℂ → ℂ} (h : F ∈ orbitSpan q)
    (i : Fin (q+1)) (z : ℂ) :
    (selector i).test (fun w => F (w*z)) = orbitWeight i z * (selector i).test F := by
  unfold orbitSpan at h
  induction h using Submodule.span_induction with
  | mem _ hf =>
    obtain ⟨j,rfl⟩ := hf
    have e : (fun w => orbitWeight j (w*z)) = orbitWeight j z • orbitWeight j := by
      funext w
      rw [weight_mul,mul_comm]
      rfl
    rw [e,map_smul,smul_eq_mul,selector_test]
    split
    · subst j
      rfl
    · simp
  | zero =>
    change (selector i).test 0 = orbitWeight i z * (selector i).test 0
    rw [map_zero,mul_zero]
  | add A B _ _ hA hB =>
    change (selector i).test ((fun w => A (w*z)) + (fun w => B (w*z))) = _
    rw [map_add,hA,hB,map_add,mul_add]
  | smul a A _ ha =>
    change (selector i).test (a • fun w => A (w*z)) = _
    rw [map_smul,ha,map_smul,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem selector_sum {F : ℂ → ℂ} (h : F ∈ orbitSpan q) :
    ∑ i : Fin (q+1), (selector i).test F = F 1 := by
  simpa only [weight_one,one_mul] using weight_expansion h 1

end ApproxFourier
end
end


/-!
# Hodge periods are invariant under rotations of harmonic classes

Work on the quotient by restriction to holomorphic charts. Finite
sampling gives genuine smooth representatives of the character
projections, even without a complex module structure on this quotient.
The differential has to vanish only on unit rotations of the class.
-/

noncomputable section
namespace ApproxInvariant
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open Review06.Rham Review06.SimplexStokes Review06.Kahler.Mean Review06.Polar
open ApproxFourier
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {k q : ℕ} {A : Variety}

def scaleClass (s : ℂ) (u : Ω A q) : Ω A q :=
  mark A (a:=s • rep u) ((contDiff_const (c:=s)).smul (rep_ok u))

lemma scaleClass_eval (s : ℂ) (u : Ω A q) (w : TestPoint A q) :
    (scaleClass s u).val w = s * u.val w := by
  have h : (mark A (rep_ok u)).val w = u.val w := congrArg (fun a : Ω A q => a.val w) (rep_mark u)
  rw [← h]
  rfl

lemma scaleClass_closed (s : ℂ) {u : Ω A q} (hu : e u = 0) : e (scaleClass s u) = 0 := by
  unfold scaleClass
  rw [e_mark,mark_zero]
  intro U g hg y hy v
  have h : extDeriv (s • rep u) (projPt (g y)) = s • extDeriv (rep u) (projPt (g y)) := by
    unfold extDeriv
    rw [fderiv_const_smul ((rep_ok u).differentiable (by simp) _),
      ContinuousAlternatingMap.alternatizeUncurryFin_smul]
  have hh := closed_rep hu U g hg y hy v
  unfold EvalAt at hh ⊢
  rw [h,ContinuousAlternatingMap.smul_apply,hh,smul_zero]

def orbitFn (u : Ω A q) (w : TestPoint A q) (z : ℂ) : ℂ := (phaseR z u).val w

lemma orbitFn_span (u : Ω A q) (w : TestPoint A q) : orbitFn u w ∈ orbitSpan q := by
  obtain ⟨a,ha,rfl⟩ := exists_mark u
  let M := (a (projPt (w.g w.x))).compContinuousLinearMap
    (fderiv ℝ (fun y => projPt (w.g y)) w.x)
  have eq : orbitFn (mark A ha) w = fun z : ℂ => M (z • w.v) := by
    funext z
    unfold orbitFn
    rw [phase_eval]
    rfl
  rw [eq]
  exact alternating_orbit M w.v

def channel (i : Fin (q+1)) (u : Ω A q) : Ω A q :=
  ∑ j, scaleClass ((selector i).coeff j) (phaseR ((selector i).point j) u)

lemma channel_eval (i : Fin (q+1)) (u : Ω A q) (w : TestPoint A q) :
    (channel i u).val w = (selector i).test (orbitFn u w) := by
  unfold channel
  rw [Submodule.coe_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => scaleClass_eval _ _ _

lemma channel_closed (i : Fin (q+1)) {u : Ω A q}
    (h : ∀ z : ℂ, ‖z‖ = 1 → e (phaseR z u) = 0) : e (channel i u) = 0 := by
  unfold channel
  rw [map_sum]
  exact Finset.sum_eq_zero fun j _ => scaleClass_closed _ (h _ ((selector i).unit j))

lemma channel_sum (u : Ω A q) : ∑ i : Fin (q+1), channel i u = u := by
  apply Subtype.ext
  funext w
  rw [Submodule.coe_sum,Finset.sum_apply]
  simp only [channel_eval,selector_sum (orbitFn_span u w),orbitFn,phase_one]

lemma channel_shift (i : Fin (q+1)) (u : Ω A q) (z : ℂ) (w : TestPoint A q) :
    (channel i (phaseR z u)).val w = orbitWeight i z * (channel i u).val w := by
  rw [channel_eval,channel_eval,← selector_translate (orbitFn_span u w)]
  apply congrArg (selector i).test
  funext y
  unfold orbitFn
  rw [phase_mul,mul_comm]

lemma channel_phase (i : Fin (q+1)) (u : Ω A q) (z : ℂ) (w : TestPoint A q) :
    (phaseR z (channel i u)).val w = orbitWeight i z * (channel i u).val w := by
  rw [phase_eval,channel_eval,channel_eval,← selector_translate (orbitFn_span u w)]
  apply congrArg (selector i).test
  funext y
  unfold orbitFn
  rw [phase_eval,phase_eval]
  simp only [mul_smul]

def PureCycle (x : ClosedChain A (2*k)) : Prop :=
  ∀ η, OffDiagonalTest A.X A.d k η → period η x.val = 0

lemma read_channel_zero {x : ClosedChain A (2*k)} (hx : PureCycle x)
    {u : Ω A (2*k)} (h : ∀ z : ℂ, ‖z‖ = 1 → e (phaseR z u) = 0)
    (i : Fin (2*k+1)) (ne : i.val ≠ 2*k - i.val) :
    readPeriod x (channel i u) = 0 := by
  have cl := channel_closed i h
  have rot := channel_phase i u
  obtain ⟨a,ha,eq⟩ := exists_mark (channel i u)
  rw [← eq] at cl rot ⊢
  rw [read_mark,rho_val]
  apply hx
  refine ⟨contDiff_infty.mp ha,i.val,2*k-i.val,by omega,ne,?_⟩
  intro U g hg y hy
  refine ⟨(mark_closed ha).mp cl U g hg y hy,?_⟩
  intro z _ v
  have hh := rot z ⟨U,g,hg,y,hy,v⟩
  rw [phase_eval] at hh
  exact hh

theorem read_invariant {x : ClosedChain A (2*k)} (hx : PureCycle x)
    {u : Ω A (2*k)} (h : ∀ z : ℂ, ‖z‖ = 1 → e (phaseR z u) = 0)
    {z : ℂ} (hz : ‖z‖ = 1) : readPeriod x (phaseR z u) = readPeriod x u := by
  conv_lhs => rw [← channel_sum (phaseR z u),map_sum]
  conv_rhs => rw [← channel_sum u,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val = 2*k-i.val
  · apply congrArg (readPeriod x)
    apply Subtype.ext
    funext w
    rw [channel_shift,orbitWeight,← hi,neutral_character _ hz,one_mul]
  · have hc (y : ℂ) (hy : ‖y‖ = 1) : e (phaseR y (phaseR z u)) = 0 := by
      rw [phase_mul]
      exact h _ (by rw [norm_mul,hz,hy,one_mul])
    rw [read_channel_zero hx hc i hi,read_channel_zero hx h i hi]

theorem harmonic_invariant {x : ClosedChain A (2*k)} (hx : PureCycle x)
    {R : Ret A} (u : Harmonic R (2*k)) {z : ℂ} (hz : ‖z‖ = 1) :
    readPeriod x (phaseR z u.val) = readPeriod x u.val :=
  read_invariant hx (fun _ hy => phase_harm_d hy u) hz

end ApproxInvariant
end


/-!
# A balanced cohomology class caps a smooth top cycle to Hodge type

Use Review06's de Rham product comparison, with a general balanced
class on the left of the Alexander–Whitney product. No harmonicity
or nondegeneracy of the top cycle is necessary. The top-degree
rotation argument works on all holomorphic lifts.
-/
noncomputable section
namespace ApproxBalanced
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open Review06.Rham Review06.SimplexStokes Review06.Kahler.Mean Review06.Polar
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n d k p q : ℕ} {A : Variety}

/-- A scalar complex rotation is the square of a real-linear map.
Its action cannot negate a nonzero alternating top tensor. -/
lemma no_negative_top {u : Ω A p} (dim : p = 2*A.d) (z : ℂ)
    (neg : phaseR z u = -u) : u = 0 := by
  obtain ⟨a,ha,rfl⟩ := exists_mark u
  apply Subtype.ext
  funext w
  have e : (phaseR z (mark A ha)).val w = -(mark A ha).val w :=
    congrArg (fun v : Ω A p => v.val w) neg
  rw [phase_eval] at e
  have size : Module.finrank ℝ (HChartSpace A.d) = p := by
    simp [HChartSpace,Module.finrank_pi_fintype,Complex.finrank_real_complex,dim,mul_comm]
  let M := (a (projPt (w.g w.x))).compContinuousLinearMap
    (fderiv ℝ (fun y => projPt (w.g y)) w.x)
  exact ApproxRotation.vanishes size M.toAlternatingMap w.v z e


def Represents (B : QProbe (HSpace A.N) q) (b : Ω A q) :=
  ∀ t : ClosedChain A q, (B t.val : ℂ) = readPeriod t b

lemma read_cap (B : QProbe (HSpace A.N) q)
    (cB : ∀ u ∈ smoothChains A.X (q+1), B (boundary q u) = 0)
    {b : Ω A q} (cb : e b = 0) (rb : Represents B b)
    {a : Ω A p} (ca : e a = 0) (ev : (-1:ℚ)^q = 1) (t : ClosedChain A (q+p)) :
    readPeriod (A:=A) (q:=p)
      ⟨capQ B (p:=p) rfl t.val,cap_sm B rfl t.sm,cap_cycle B cB t.sm t.cyc⟩ a =
      readPeriod t (mulClass a b) := by
  change ρ (rep a) (capQ B (p:=p) rfl t.val) = _
  rw [cap_value B _ t.sm,period_mul a b ev ca cb]
  refine starP_change _ (closed_cocycle (rep_ok a) (closed_rep ca)) _ _ ?_ t.sm t.cyc
  intro u hu zu
  rw [LinearMap.comp_apply,incl_rat]
  exact rb ⟨u,hu,zu⟩

end ApproxBalanced
end

/-!
# Symmetry of the de Rham pairing with an even form

Transport across arithmetic equalities only after passing to the full
exterior algebra. The creation-operator recursion below adapts
Review06.Polar.wedgeAt and wedgeAt_create in PublicFree, omitting
the tangent projection so that both factors can be interchanged.
-/
noncomputable section
namespace ApproxComm
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open Review06.Rham Review06.SimplexStokes Review06.Kahler.Mean Review06.Polar
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n p q r : ℕ} {A : Variety}

lemma create_embed (v : HSpace n) (a : AtForm n p) :
    createAt v (embed a) = embed (cr (metricL v) a) := by
  funext k
  cases k with
  | zero => rw [create_zero,embed_other _ (Nat.zero_ne_add_one _)]
  | succ k =>
    rw [create_succ]
    by_cases h : k = p
    · subst k
      rw [embed_same,embed_same]
      rfl
    · rw [embed_other _ h,embed_other _ (by omega)]
      exact map_zero (crL (metricL v) k)

lemma scale_embed (a : AtForm n p) (s : ℂ) :
    s • embed a = embed (s • a) := by
  funext k
  rw [Pi.smul_apply]
  by_cases h : k = p
  · subst k
    rw [embed_same,embed_same]
  · rw [embed_other _ h,embed_other _ h]
    apply ContinuousAlternatingMap.ext
    intro w
    change s * 0 = (0:ℂ)
    rw [mul_zero]

def left : ∀ p, AtForm n p → Module.End ℝ (Fiber n)
  | 0, b => cmult n (b 0)
  | p+1, b => ((p+1:ℕ):ℝ)⁻¹ •
    ∑ i, createAt (unitVector n i) * left p (b.curryLeft (unitVector n i))

lemma left_zero (a : AtForm n 0) (m : Fiber n) :
    left 0 a m = a 0 • m := rfl

lemma left_step (b : AtForm n (p+1)) (m : Fiber n) :
    left (p+1) b m = ((p+1:ℕ):ℝ)⁻¹ •
      ∑ i, createAt (unitVector n i) (left p (b.curryLeft (unitVector n i)) m) := by
  rw [left,LinearMap.smul_apply,LinearMap.sum_apply]
  rfl

lemma left_create (v : HSpace n) (b : AtForm n p) (m : Fiber n) :
    createAt v (left p b m) =
      (-1:ℝ)^p • left p b (createAt v m) := by
  induction p with
  | zero => rw [left_zero,left_zero,pow_zero,one_smul,create_cscale]
  | succ p ih =>
    rw [left_step,left_step,map_smul,map_sum,smul_comm ((-1:ℝ)^(p+1)),Finset.smul_sum,
      Finset.smul_sum,Finset.smul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [create_swap,ih,map_smul,pow_succ,mul_neg,mul_one]
    congr 1
    exact (neg_smul ((-1:ℝ)^p) (createAt _ (left p _ (createAt v m)))).symm

lemma left_scale (s : ℂ) (a : AtForm n p) (m : Fiber n) :
    left p a (s • m) = s • left p a m := by
  induction p with
  | zero => rw [left_zero,left_zero,smul_comm _ s]
  | succ p ih =>
    rw [left_step,left_step,smul_comm s,Finset.smul_sum]
    simp only [ih,create_cscale,← Finset.smul_sum]

lemma left_comm (a : AtForm n p) (b : AtForm n q) (m : Fiber n)
    (ev : (-1:ℝ)^q = 1) : left p a (left q b m) = left q b (left p a m) := by
  induction p with
  | zero => rw [left_zero,left_zero,left_scale]
  | succ p ih =>
    rw [left_step,left_step,map_smul,map_sum]
    simp only [ih,left_create _ b,ev,one_smul]

lemma left_embed (a : AtForm n p) (b : AtForm n q) :
    left p a (embed b) = embed (wed b p a) := by
  induction p with
  | zero => rw [left_zero,wed_zero,scale_embed]
  | succ p ih =>
    rw [left_step]
    simp only [ih,create_embed]
    unfold embed
    rw [← map_sum,← wed_succ,map_smul,inv_smul_smul₀ (by positivity : ((p+1:ℕ):ℝ) ≠ 0)] <;> rfl

lemma left_unit (a : AtForm n p) :
    left p a (embed (oneAt n)) = embed a := by
  induction p with
  | zero => rw [left_zero,← embed_scalar]
  | succ p ih =>
    rw [left_step]
    simp only [ih,create_embed]
    unfold embed
    rw [← map_sum,cr_expand,map_smul,inv_smul_smul₀ (by positivity : ((p+1:ℕ):ℝ) ≠ 0)]

lemma wed_comm (a : AtForm n p) (b : AtForm n q) (ev : (-1:ℝ)^q = 1) :
    embed (wed b p a) = embed (wed a q b) := by
  have h := left_comm a b (embed (oneAt n)) ev
  rwa [left_unit,left_unit,left_embed,left_embed] at h

def readAt (t : ClosedChain A r) (d : p=r) (u : Ω A p) : ℂ :=
  readPeriod (d.symm ▸ t : ClosedChain A p) u

lemma same_read (R : Ret A) (t : ClosedChain A r)
    (d : p=r) (e : q=r) (u : Ω A p) (v : Ω A q)
    (same : ∀ x, embed (sample R x p u) = embed (sample R x q v)) :
    readAt t d u = readAt t e v := by
  subst p q
  have h : u = v := by
    apply sample_ext R
    intro x
    have t := congrFun (same x) r
    rwa [embed_same,embed_same] at t
  rw [h]

theorem paired_comm (t : ClosedChain A r) (d : q+p=r) (e : p+q=r)
    (a : Ω A p) (b : Ω A q) (ev : (-1:ℝ)^q = 1) :
    readAt t d (mulClass a b) = readAt t e (mulClass b a) := by
  obtain ⟨R⟩ := has_ret A
  apply same_read R
  intro x
  rw [sample_mul,sample_mul]
  exact wed_comm _ _ ev

end ApproxComm
end
namespace ApproxPure
open OMA.S_wp_hodge_conjecture Review06.Polar
open scoped ContDiff
variable {n : ℕ}
def Diagonal (X : Set (HSpace n)) (d k : ℕ) (B : QProbe (HSpace n) (2*k)) :=
  singularClosed X B ∧ ∃ α : AmbientForm (HSpace n) (2*k), ContDiff ℝ ∞ α ∧
    (∀ (V : Set (HChartSpace d)) g, HolLiftInto X V g → ∀ y ∈ V,
      let f := fun t => projPt (g t)
      let D := fderiv ℝ f y
      (∀ v : Fin (2*k+1) → HChartSpace d, extDeriv α (f y) (fun j => D (v j)) = 0) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin (2*k) → HChartSpace d,
        α (f y) (fun j => D (z • v j)) =
          (z ^ k * (star z) ^ k) * α (f y) (fun j => D (v j))) ∧
    ∀ u, ChainIn X u → IsSmoothChain u → IsCycle u → (B u : ℂ) = period α u
end ApproxPure

/-!
# Diagonality of a rational dual of a Hodge cycle

The only duality hypothesis is surjectivity for rational cuts in the
*opposite* degree. It is the complementary instance of R3's H1, without
a choice of a dual basis. Starting with equality of rational readings on
continuous cycles, we prove that the given cochain has a closed balanced
representative on all smooth cycles.
-/

noncomputable section
namespace ApproxDual
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open Review06.Rham Review06.SimplexStokes Review06.Kahler.Mean Review06.Polar
open FiniteCycleTemplates.W863SupportClasses FiniteCycleTemplates.W863SingularHomology
open ApproxComm ApproxBalanced ApproxFourier ApproxInvariant 
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
variable {n p q r d k : ℕ} {A : Variety}

lemma channel_zero_top {u : Ω A r} (dim : r = 2*A.d) (i : Fin (r+1))
    (ne : i.val ≠ r-i.val) : channel i u = 0 := by
  obtain ⟨z,_,hz⟩ := negative_character i.val (r-i.val) ne
  apply no_negative_top dim z
  apply Subtype.ext
  funext w
  rw [channel_phase,orbitWeight,hz,neg_one_mul]
  rfl

lemma top_balanced (u : Ω A r) (dim : r = 2*A.d) : Balanced u := by
  intro z hz
  conv_lhs => rw [← channel_sum u,map_sum]
  conv_rhs => rw [← channel_sum u]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val = r-i.val
  · apply Subtype.ext
    funext w
    rw [channel_phase,orbitWeight,← hi,neutral_character _ hz,one_mul]
  · rw [channel_zero_top dim i hi,map_zero]

lemma read_eq {x y : ClosedChain A p}
    (same : ∀ L : QProbe (HSpace A.N) p, singularClosed A.X L → L x.val = L y.val)
    {a : Ω A p} (ca : e a = 0) : readPeriod x a = readPeriod y a := by
  let W := (supportedChains (p+1) A.X).map (boundary p)
  have h : x.val-y.val ∈ W := by
    by_contra bad
    obtain ⟨f,hf,hW⟩ := Submodule.exists_le_ker_of_notMem bad
    apply hf
    rw [map_sub,sub_eq_zero]
    exact same f fun b hb => hW (Submodule.mem_map.mpr ⟨b,(mem_supportedChains _ _).mpr hb,rfl⟩)
  obtain ⟨b,hb,eq⟩ := Submodule.mem_map.mp h
  have smooth : Review06.Smoothing.regularBoundary b := by
    change IsSmoothChain (boundary p b)
    rw [eq]
    exact ((smoothChains A.X p).sub_mem x.sm y.sm).2
  obtain ⟨c,hc,sc,b',_,eq'⟩ :=
    Review06.Smoothing.relative_smoothing A.smooth ((mem_supportedChains _ _).mp hb) smooth
  have eqc : boundary p c = x.val-y.val := by
    have hh := congrArg (boundary p) eq'
    rw [boundary_boundary,map_sub,eq,eq_comm,sub_eq_zero] at hh
    exact hh.symm
  have z := closed_cocycle (rep_ok a) (closed_rep ca) c ⟨hc,sc⟩
  rw [eqc,map_sub,sub_eq_zero] at z
  exact z

def Dualizes (t : ClosedChain A r) (x : ClosedChain A p) (d : q+p=r)
    (B : QProbe (HSpace A.N) q) :=
  singularClosed A.X B ∧ ∀ L : QProbe (HSpace A.N) p, singularClosed A.X L →
    L (capQ B d t.val) = L x.val

lemma harmonic_dual (R : Ret A) {t : ClosedChain A r} {x : ClosedChain A p} {d : q+p=r}
    {B : QProbe (HSpace A.N) q} (h : Dualizes t x d B) (ev : (-1:ℚ)^q = 1) :
    ∃ b : Harmonic R q, Represents B b.val ∧
      ∀ a : Ω A p, e a = 0 → readAt t d (mulClass a b.val) = readPeriod x a := by
  subst r
  have cl : ∀ c ∈ smoothChains A.X (q+1), B (boundary q c) = 0 := fun c hc => h.1 _ hc.1
  have cB : Cocycle A.X (inclusion.comp B) := by
    intro c hc
    rw [LinearMap.comp_apply,cl _ hc,map_zero]
  obtain ⟨b,hb⟩ := harm_represents R _ cB
  have rb : Represents B b.val := by
    intro u
    rw [hb,LinearMap.comp_apply,incl_rat]
  refine ⟨b,rb,fun a ca => ?_⟩
  change readPeriod t (mulClass a b.val) = _
  rw [← read_cap B cl (harm_d b) rb ca ev t]
  exact read_eq h.2 ca

def SurjectiveCuts (t : ClosedChain A r) (d : p+q=r) :=
  ∀ y : ClosedChain A q, ∃ C : QProbe (HSpace A.N) p, Dualizes t y d C

lemma hodge_balanced {t : ClosedChain A r} {x : ClosedChain A (2*k)}
    (dim : r = 2*A.d) (d : q+2*k=r) (ev : (-1:ℝ)^q = 1)
    (hx : PureCycle x) (pd : SurjectiveCuts t (p:=2*k) (q:=q) (by omega))
    {R : Ret A} (b : Harmonic R q)
    (dual : ∀ a : Ω A (2*k), e a = 0 → readAt t d (mulClass a b.val) = readPeriod x a) :
    Balanced b.val := by
  intro z hz
  let bz : Harmonic R q := ⟨phaseR z b.val,phase_harm hz b⟩
  suffices h : bz = b from congrArg Subtype.val h
  apply harm_inj
  intro y
  obtain ⟨C,hC⟩ := pd y
  obtain ⟨a,_,other⟩ := harmonic_dual R hC (by rw [pow_mul]; simp)
  have swap (v : Harmonic R q) (w : Harmonic R (2*k)) :=
    paired_comm t d (show 2*k+q=r by omega) w.val v.val ev
  let w := (star z)
  have hw : ‖w‖ = 1 := by simp [w,hz]
  let aw : Harmonic R (2*k) := ⟨phaseR w a.val,phase_harm hw a⟩
  have cancel : phaseR z aw.val = a.val := by
    change phaseR z (phaseR w a.val) = _
    have wz : w*z=1 := by
      have e := neutral_character 1 hz
      simpa only [w,mul_comm,pow_one] using e
    rw [phase_mul,wz,phase_one]
  have pair := top_balanced (mulClass aw.val b.val) (d.trans dim) z hz
  rw [phase_product,cancel] at pair
  change mulClass a.val bz.val = mulClass aw.val b.val at pair
  rw [← other _ (harm_d bz),← other _ (harm_d b),← swap bz a,← swap b a,pair,
    dual _ (harm_d aw),dual _ (harm_d a)]
  exact harmonic_invariant hx a hw

theorem diagonal {t : ClosedChain A r} {x : ClosedChain A (2*k)}
    (dim : r = 2*A.d) {d : 2*q+2*k=r} (hx : PureCycle x)
    (pd : SurjectiveCuts t (p:=2*k) (q:=2*q) (by omega))
    {B : QProbe (HSpace A.N) (2*q)} (h : Dualizes t x d B) :
    ApproxPure.Diagonal A.X A.d q B := by
  obtain ⟨R⟩ := has_ret A
  obtain ⟨b,rb,dual⟩ := harmonic_dual R h (by rw [pow_mul]; simp)
  have bal := hodge_balanced dim d (by rw [pow_mul]; simp) hx pd b dual
  refine ⟨h.1,rep b.val,rep_ok b.val,?_,?_⟩
  · intro U g hg y hy
    refine ⟨closed_rep (harm_d b) U g hg y hy,?_⟩
    intro z hz v
    rw [neutral_character _ hz,one_mul]
    let w : TestPoint A (2*q) := ⟨U,g,hg,y,hy,v⟩
    have rot : (phaseR z (mark A (rep_ok b.val))).val w = (mark A (rep_ok b.val)).val w := by
      rw [rep_mark,bal z hz]
    rw [phase_eval] at rot
    exact rot
  · intro c hc sc zc
    have h := rb ⟨c,⟨hc,sc⟩,zc⟩
    change (B c : ℂ) = ρ (rep b.val) c at h
    rwa [rho_val] at h

end ApproxDual
end

noncomputable section
namespace Review06.Polar
open OMA.S_wp_hodge_conjecture Set Filter
open FreeProjective
open Review06.Hyper Review06.Forms Review06.Kahler
open scoped Classical BigOperators ContDiff Topology RealInnerProductSpace ComplexConjugate
open Review06.Rham Review06.SimplexStokes Review06.Kahler.Mean
open FiniteCycleTemplates.W863SupportClasses
open Review06.Tagged ApproxDual
variable {n d r q p : ℕ} {A : Variety} {X : Set (HSpace n)}

set_option maxHeartbeats 1000000 in
lemma dual_on_smooth (t : ClosedChain A r)
    (nt : ¬∃ c, ChainIn A.X c ∧ boundary r c=t.val)
    (dim : r=2*A.d) (e : q+p=r) (ev : (-1:ℚ)^q=1)
    (x : ClosedChain A p) :
    ∃ v, Dualizes t x e v := by
  cases e
  exact cap_surjective A.smooth dim ev t.val t.sm.1 t.cyc nt x.val
    (Submodule.subset_span ⟨x.sm.1,x.sm.2,x.cyc⟩)

lemma cap_on_boundary {v : QProbe (HSpace n) q} {f : QProbe (HSpace n) p}
    (cv : singularClosed X v) (cf : singularClosed X f)
    {c : Chain (q+p+1) (HSpace n)} (hc : ChainIn X c) :
    f (capQ v rfl (boundary (q+p) c)) = 0 := by
  obtain ⟨π,hπ,_⟩ := separate ⊥ (1:ℂ) (by simp)
  have e : π.comp (inclusion.comp v) = v := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,incl_rat]
    change π (↑(v x) : ℂ) = v x
    rw [← mul_one (↑(v x) : ℂ),← Rat.smul_def,map_smul,hπ,smul_eq_mul,mul_one]
  have eq := rational_cap (inclusion.comp v) f π (boundary (q+p) c)
  rw [e,star_singular (tq cv) (tq cf) c hc,map_zero] at eq
  exact eq.symm

lemma cap_is_face_sum (v : QProbe (HSpace n) q) (e : q+p=r) (u : Chain r (HSpace n)) :
    Finsupp.linearCombination ℚ (fun s : Simplex r (HSpace n) =>
      Finsupp.single (Tagged.back p q e s) (v (pt (front p q e s)))) u =
      capQ v e u := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | single s c =>
    rw [Finsupp.linearCombination_single,show Finsupp.single s c = c • pt s by simp [pt],
      map_smul,cap_pt]
    simp only [pt,Finsupp.smul_single,smul_eq_mul,mul_one]

lemma cap_difference {v : QProbe (HSpace n) q} (cv : singularClosed X v)
    {u t : Chain (q+p) (HSpace n)} {x : Chain p (HSpace n)}
    {c : Chain (q+p+1) (HSpace n)} (hc : ChainIn X c) (eq : boundary (q+p) c=u-t)
    (h : ∀ f : QProbe (HSpace n) p, singularClosed X f → f (capQ v rfl t)=f x) :
    capQ v rfl u - x ∈ Submodule.span ℚ
      {z : Chain p (HSpace n) | ∃ b, ChainIn X b ∧ boundary p b=z} := by
  by_contra bad
  obtain ⟨f,nf,hf⟩ := Submodule.exists_le_ker_of_notMem bad
  have cf : singularClosed X f := fun b hb =>
    LinearMap.mem_ker.mp (hf (Submodule.subset_span ⟨b,hb,rfl⟩))
  have z := cap_on_boundary cv cf hc
  rw [eq,map_sub,map_sub,h f cf] at z
  exact nf (LinearMap.mem_ker.mpr (by rw [map_sub]; exact z))
lemma cap_diff_cast (v : QProbe (HSpace n) q) (e : q+p=r) (cv : singularClosed X v)
    {u t : Chain r (HSpace n)} {x : Chain p (HSpace n)}
    {c : Chain (r+1) (HSpace n)} (hc : ChainIn X c) (eq : boundary r c=u-t)
    (h : ∀ f : QProbe (HSpace n) p, singularClosed X f → f (capQ v e t)=f x) :
    capQ v e u - x ∈ Submodule.span ℚ
      {z : Chain p (HSpace n) | ∃ b, ChainIn X b ∧ boundary p b=z} := by
  cases e
  exact cap_difference cv hc eq h
end Review06.Polar
end

open OMA.S_wp_hodge_conjecture
open FreeProjective Review06.Hyper Review06.Forms Review06.Kahler
open Review06.Rham Review06.SimplexStokes Review06.Kahler.Mean Review06.Polar

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H1_R1.H2 := by
  intro n i j X sx _ _
  dsimp only
  intro u iu zu nu c ic sc zc pure
  obtain ⟨t,it,st,zt,b,ib,hb⟩ := Review06.Smoothing.smooth_cycle sx iu zu
  have nt : ¬∃ z, ChainIn X z ∧ boundary (2*i+2*j) z=t := by
    rintro ⟨z,iz,ez⟩
    apply nu
    refine ⟨z+b,PDCycle.Core.chainIn_add iz ib,?_⟩
    rw [map_add,ez,hb]; abel
  let A : Variety := ⟨n,i+j,X,sx⟩
  let T : ClosedChain A (2*i+2*j) := ⟨t,⟨it,st⟩,zt⟩
  let C : ClosedChain A (2*i) := ⟨c,⟨ic,sc⟩,zc⟩
  have dim : 2*i+2*j=2*A.d := by change 2*i+2*j=2*(i+j); omega
  have flip : 2*j+2*i=2*i+2*j := by omega
  obtain ⟨v,hv⟩ := dual_on_smooth T nt dim flip (by rw [pow_mul]; simp) C
  have surj : ApproxDual.SurjectiveCuts T (p:=2*i) (q:=2*j) rfl :=
    fun y => dual_on_smooth T nt dim rfl (by rw [pow_mul]; simp) y
  obtain ⟨_,η,hη,ty,per⟩ := ApproxDual.diagonal (x:=C) dim pure surj hv
  refine ⟨v,?_,?_,η,contDiff_infty.mp hη,ty,per⟩
  · apply Submodule.span_le.mpr
    rintro z ⟨w,iw,rfl⟩
    exact LinearMap.mem_ker.mpr (hv.1 w iw)
  · suffices h : capQ v flip u - c ∈ Submodule.span ℚ
        {z : Chain (2*i) (HSpace n) | ∃ a, ChainIn X a ∧ boundary (2*i) a=z} by
      rw [← cap_is_face_sum] at h
      exact h
    exact cap_diff_cast v flip hv.1 ib hb hv.2
