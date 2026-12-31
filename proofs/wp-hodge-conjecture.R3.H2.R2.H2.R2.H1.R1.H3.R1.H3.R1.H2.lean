import OMAReductions.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H3_R1_H3_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Injectivity on supported classes for the front-face evaluation pairing

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/96a0baead0dc3d622144b96b33a8b3782d59893a/proofs/wp-hodge-conjecture.R3.H2.R2.H2.R2.H1.R1.H3.R1.H1.lean
Adapt the top cycle, cap injectivity and chain lemmas from #410829.
The final argument identifies the quotient pairing with the unsigned cap
and applies injectivity of the signed cap to arbitrary cycles on X.

-- Credit: @drdedge
The boundary and smoothing comparisons needed below are included locally.

The comparison, Lefschetz and chain lemmas are adapted from @William7743.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/401175
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a97cdc1beae15b09c737cc670f14120008f638f/proofs/wp-hodge-conjecture.R1.H3.R1.H1.R2.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-hodge-conjecture.R1.H3.R1.H1.R2.lean
Statement by @Hennyrick. R1 by @AnilAlapati, R1.H3.R1 by Math Nerd
with blueprint by Claude, R1.H3.R1.H1.R2 by @William7743. Some simplex
integration identities are adapted from the solution of
wp-hodge-conjecture.R1.H3.R2.H2.R1.H4 by @William7743.
Additional credits are included with the component arguments.
-/

section
open OMA.S_wp_hodge_conjecture
open Set
open scoped BigOperators

noncomputable section
namespace CapChain

variable {E G : Type} [TopologicalSpace E] [TopologicalSpace G] {p t j k n d m : ℕ}

theorem atom_decomp (c : Chain j E) :
    ∑ σ ∈ c.support, c σ • (Finsupp.single σ (1 : ℚ)) = c := by
  simpa only [Finsupp.smul_single, smul_eq_mul, mul_one] using
    (show ∑ σ ∈ c.support, Finsupp.single σ (c σ) = c from Finsupp.sum_single c)

theorem on_eq {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L M : Chain j E →ₗ[ℚ] V) (c : Chain j E)
    (h : ∀ σ, c σ ≠ 0 → L (Finsupp.single σ 1) = M (Finsupp.single σ 1)) : L c = M c := by
  rw [← atom_decomp c,map_sum,map_sum]
  exact Finset.sum_congr rfl fun σ hs ↦ by
    rw [map_smul,map_smul,h σ (Finsupp.mem_support_iff.mp hs)]

theorem map_ext {V : Type*} [AddCommGroup V] [Module ℚ V]
    {L M : Chain j E →ₗ[ℚ] V} (h : ∀ σ, L (Finsupp.single σ 1) = M (Finsupp.single σ 1)) : L = M :=
  LinearMap.ext fun c ↦ on_eq _ _ c fun σ _ ↦ h σ

theorem boundary_atom (σ : Simplex (j+1) E) :
    boundary j (Finsupp.single σ 1) = ∑ i : Fin (j+2), ((-1:ℚ)^i.val) • (Finsupp.single (simplexFace σ i) (1 : ℚ)) := by
  simp only [boundary,Finsupp.linearCombination_single,one_smul,
    Finsupp.smul_single, smul_eq_mul, mul_one]

lemma split_faces {M : Type} [AddCommMonoid M] (d : t + p = j)
    (f : Fin (j+2) → M) :
    ∑ i, f i =
      (∑ i : Fin (p+1), f ⟨i.val, by omega⟩) +
      (∑ i : Fin (t+1), f ⟨p+i.val+1, by omega⟩) := by
  let e : Fin (p+1) ⊕ Fin (t+1) → Fin (j+2) :=
    Sum.elim (fun i => ⟨i.val, by omega⟩) (fun i => ⟨p+i.val+1, by omega⟩)
  have he : Function.Bijective e := by
    constructor
    · rintro (i|i) (a|a) h <;>
        simp only [e, Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at h <;>
        (try simp only [Sum.inl.injEq,Sum.inr.injEq,Fin.ext_iff]) <;> omega
    · intro i
      by_cases h : i.val ≤ p
      · exact ⟨.inl ⟨i.val, by omega⟩, rfl⟩
      · refine ⟨.inr ⟨i.val-p-1, by omega⟩, Fin.ext ?_⟩
        simp only [e,Sum.elim_inr]
        omega
  rw [← Equiv.sum_comp (Equiv.ofBijective e he) f, Fintype.sum_sum_type]
  rfl

section Cap

variable {fr : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex p V}
  {bk : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex t V}
  {C₀ : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → (Chain p V →ₗ[ℚ] ℚ) → Chain j V →ₗ[ℚ] Chain t V}

/-- The two blocks of faces and the common face at the cut. -/
lemma cut_faces
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (d : t+p=j) (s : Simplex (j+1) E) :
    (∀ i : Fin (p+1),
      fr p t d (simplexFace s ⟨i.val, by omega⟩) =
        simplexFace (fr (p+1) t (by omega) s) i.castSucc ∧
      bk p t d (simplexFace s ⟨i.val, by omega⟩) = bk (p+1) t (by omega) s) ∧
    (∀ i : Fin (t+1),
      fr p t d (simplexFace s ⟨p+i.val+1, by omega⟩) = fr p (t+1) (by omega) s ∧
      bk p t d (simplexFace s ⟨p+i.val+1, by omega⟩) =
        simplexFace (bk p (t+1) (by omega) s) i.succ) ∧
    simplexFace (fr (p+1) t (by omega) s) (Fin.last (p+1)) = fr p (t+1) (by omega) s ∧
    simplexFace (bk p (t+1) (by omega) s) 0 = bk (p+1) t (by omega) s := by
  refine ⟨fun i => ⟨?_,?_⟩,fun i => ⟨?_,?_⟩,?_,?_⟩
  all_goals
    apply ContinuousMap.ext
    intro x
    simp only [hf,hb,simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      _root_.stdSimplex.map_comp_apply]
    congr 2
    funext a
    apply Fin.ext
    simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
      Fin.val_succ, Fin.val_last, Fin.val_zero, apply_ite Fin.val] <;>
    split_ifs <;> omega

/-- Alexander–Whitney on the exact singular chains of the statement. -/
lemma cap_boundary
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    (d : t+p=j) (α : Chain p E →ₗ[ℚ] ℚ) (c : Chain (j+1) E) :
    C₀ p t d α (boundary j c) =
      C₀ (p+1) t (by omega) (α.comp (boundary p)) c +
        (-1:ℚ)^p • boundary t (C₀ p (t+1) (by omega) α c) := by
  suffices he : (C₀ p t d α).comp (boundary j) =
      C₀ (p+1) t (by omega) (α.comp (boundary p)) +
        (-1:ℚ)^p • (boundary t).comp (C₀ p (t+1) (by omega) α) from
    DFunLike.congr_fun he c
  apply map_ext
  intro s
  obtain ⟨hl,hr,hf',hb'⟩ := cut_faces hf hb d s
  simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,boundary_atom,
    map_sum,map_smul,hc,Finset.sum_smul,Finset.smul_sum]
  rw [split_faces d,Fin.sum_univ_castSucc (n := p+1), Fin.sum_univ_succ (n := t+1)]
  simp only [hf',hb',Fin.val_last,Fin.val_zero,Fin.val_castSucc,Fin.val_succ,
    pow_zero,one_smul,pow_succ, mul_neg_one, neg_smul, smul_eq_mul,← smul_smul]
  rw [add_assoc,neg_add_cancel_left]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [(hl i).1,(hl i).2]
  · apply Finset.sum_congr rfl
    intro i _
    rw [(hr i).1,(hr i).2, pow_add, mul_smul,smul_neg,smul_neg]
    congr 2
    exact smul_comm _ _ _

lemma single_in {A : Set E} (s : Simplex j E) (h : ∀ x, s x ∈ A) :
    ChainIn A (Finsupp.single s 1) := by
  intro r hr
  by_cases he : r = s
  · exact he.symm ▸ h
  · simp [Ne.symm he] at hr

lemma linear_in {A : Set G} (L : Chain j E →ₗ[ℚ] Chain t G) (c : Chain j E)
    (h : ∀ s, c s ≠ 0 → ChainIn A (L (Finsupp.single s 1))) :
    ChainIn A (L c) := by
  rw [← atom_decomp c,map_sum]
  intro r hr x
  by_contra hx
  apply hr
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro s hs
  rw [map_smul,Finsupp.smul_apply]
  have he : (L (Finsupp.single s 1)) r = 0 := by
    by_contra hn
    exact hx (h s (Finsupp.mem_support_iff.mp hs) r hn x)
  rw [he,smul_zero]

lemma cap_in
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))
    (d : t+p=j) (α : Chain p E →ₗ[ℚ] ℚ)
    {A : Set E} {c : Chain j E} (hs : ChainIn A c) :
    ChainIn A (C₀ p t d α c) := by
  apply linear_in
  intro s h r hr
  rw [hc,Finsupp.smul_apply] at hr
  apply single_in (bk p t d s) _ r (right_ne_zero_of_smul hr)
  rw [hb]
  exact fun x => hs s h _

-- Elementary chain facts from @matthewalbert-tech's R2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/reductions/wp-hodge-conjecture.R2.lean#L67-L97 (via LTS Wiki)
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


end Cap
end CapChain
end
end
/-! ## Helpers -/

/-!
The following smooth face and integration identities are adapted
from the reduction wp-hodge-conjecture.R1.H3.R2.H2.R1 by @William7743.
-/
namespace RouteEight.Helpers
open OMA.S_wp_hodge_conjecture
open CapChain (atom_decomp)
open scoped BigOperators
section
variable {j p t n d k : ℕ}

lemma smooth_precompose {s : Simplex j (HSpace n)} (hs : IsSmoothSimplex s)
    (f : Fin (p+1) → Fin (j+1)) :
    IsSmoothSimplex (s.comp ⟨_root_.stdSimplex.map f,_root_.stdSimplex.continuous_map _⟩) := by
  obtain ⟨g,dg,eg⟩ := hs
  let a : Param p → Fin (p+1) → ℝ := fun x => Fin.cons (1 - ∑ i, x i) x
  have da (l : ℕ) : ContDiff ℝ l a := by
    apply contDiff_pi.mpr
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [a,Fin.cons_zero]
      exact contDiff_const.sub (ContDiff.sum fun i _ => contDiff_apply ℝ ℝ i)
    · simp only [a,Fin.cons_succ]
      exact contDiff_apply ℝ ℝ i
  have ea (x : BarySimplex p) : a (fun i => x.val i.succ) = x.val := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [a,Fin.cons_zero]
      have hx := x.property.2
      rw [Fin.sum_univ_succ] at hx
      linarith
    · simp [a]
  let h : (Fin (p+1) → ℝ) →L[ℝ] (Fin (j+1) → ℝ) :=
    (FunOnFinite.linearMap ℝ ℝ f).toContinuousLinearMap
  let r : Param p → Param j := fun x i => h (a x) i.succ
  have dr (l : ℕ) : ContDiff ℝ l r := contDiff_pi.mpr fun i =>
    (contDiff_apply ℝ ℝ i.succ).comp (h.contDiff.comp (da l))
  refine ⟨g ∘ r,fun l => (dg l).comp (dr l),fun x => ?_⟩
  change g (fun i => h (a (fun i => x.val i.succ)) i.succ) =
    s (_root_.stdSimplex.map f x)
  rw [ea]
  exact eg (_root_.stdSimplex.map f x)

lemma smooth_plus {a b : Chain j (HSpace n)} (ha : IsSmoothChain a)
    (hb : IsSmoothChain b) : IsSmoothChain (a+b) := by
  intro s hs
  by_cases h : a s = 0
  · exact hb _ (by simpa only [Finsupp.add_apply,h,zero_add] using hs)
  · exact ha _ h

lemma smooth_times {a : Chain j (HSpace n)} (q : ℚ) (ha : IsSmoothChain a) :
    IsSmoothChain (q • a) := by
  intro s hs
  rw [Finsupp.smul_apply] at hs
  exact ha _ (right_ne_zero_of_smul hs)

lemma period_linear (η : AmbientForm (HSpace n) j) :
    ∃ A : Chain j (HSpace n) →ₗ[ℚ] ℂ,
      (∀ c, A c = period η c) ∧ ∀ s, A (Finsupp.single s 1) = simplexPeriod η s := by
  refine ⟨Finsupp.linearCombination ℚ (simplexPeriod η),?_,?_⟩
  · intro c
    simp only [Finsupp.linearCombination_apply,period,Rat.smul_def]
  · intro s
    rw [Finsupp.linearCombination_single,one_smul]

end

section

variable {j p t n d k : ℕ} {E : Type} [TopologicalSpace E]
variable {fr : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex p V}
  {bk : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → Simplex j V → Simplex t V}
  {C₀ : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
    t+p = j → (Chain p V →ₗ[ℚ] ℚ) → Chain j V →ₗ[ℚ] Chain t V}

variable
    (hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), fr p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V), bk p t d s =
    s.comp ⟨_root_.stdSimplex.map
      (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
      _root_.stdSimplex.continuous_map _⟩)
    (hc : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Chain p V →ₗ[ℚ] ℚ) (s : Simplex j V),
    C₀ p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (fr p t d s) 1)) • Finsupp.single (bk p t d s) (1 : ℚ))

include hb hc in
lemma smooth_cap (δ : t+p=j) (M : Chain p (HSpace n) →ₗ[ℚ] ℚ)
    (c : Chain j (HSpace n)) (sc : IsSmoothChain c) :
    IsSmoothChain (C₀ p t δ M c) := by
  classical
  intro s hs
  by_contra bad
  apply hs
  rw [← atom_decomp c,map_sum,Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro σ hσ
  rw [map_smul,hc,Finsupp.smul_apply,Finsupp.smul_apply]
  have ne : s ≠ bk p t δ σ := by
    intro e
    apply bad
    rw [e,hb]
    exact smooth_precompose (sc σ (Finsupp.mem_support_iff.mp hσ)) _
  rw [Finsupp.single_eq_of_ne ne,smul_zero,smul_zero]

end
end RouteEight.Helpers


/-! ## BertiniAnalysis -/

/- Euclidean projectors, differentiability and the normal equation adapted from @longvvy
https://github.com/lefttosolve2/open-math-agents/pull/363294 -/
namespace BertiniGeometry

open OMA.S_wp_hodge_conjecture
open Filter MeasureTheory Set Topology
open scoped BigOperators RealInnerProductSpace

/-- Smoothness order `C^∞` in `WithTop ℕ∞`. -/
abbrev CInf : WithTop ℕ∞ := (⊤ : ℕ∞)
/-! ### Section 1B: Real Euclidean models for `HSpace n` and `HChartSpace d` -/

abbrev EuclIdx (n : ℕ) := Fin (n + 1) × Fin (n + 1) × Bool

abbrev EuclSpace (n : ℕ) := EuclideanSpace ℝ (EuclIdx n)

noncomputable def toEuclLinearEquiv (n : ℕ) : HSpace n ≃ₗ[ℝ] EuclSpace n where
  toFun x := (WithLp.equiv 2 (EuclIdx n → ℝ)).symm fun idx =>
    match idx with
    | (i, j, false) => (x (i, j)).re
    | (i, j, true) => (x (i, j)).im
  invFun y ij := ⟨y.ofLp (ij.1, ij.2, false), y.ofLp (ij.1, ij.2, true)⟩
  map_add' x₁ x₂ := by
    ext ⟨i, j, b⟩
    cases b <;> simp
  map_smul' c x := by
    ext ⟨i, j, b⟩
    cases b <;> simp
  left_inv x := by
    ext ij
    simp
  right_inv y := by
    ext ⟨i, j, b⟩
    cases b <;> simp

noncomputable def toEucl (n : ℕ) : HSpace n ≃L[ℝ] EuclSpace n :=
  (toEuclLinearEquiv n).toContinuousLinearEquiv

abbrev ChartEucl (d : ℕ) := EuclideanSpace ℝ (Fin d × Bool)

noncomputable def toChartEuclLinearEquiv (d : ℕ) : HChartSpace d ≃ₗ[ℝ] ChartEucl d where
  toFun z := (WithLp.equiv 2 (Fin d × Bool → ℝ)).symm fun idx =>
    match idx with
    | (i, false) => (z i).re
    | (i, true) => (z i).im
  invFun y i := ⟨y.ofLp (i, false), y.ofLp (i, true)⟩
  map_add' z₁ z₂ := by
    ext ⟨i, b⟩
    cases b <;> simp
  map_smul' c z := by
    ext ⟨i, b⟩
    cases b <;> simp
  left_inv z := by
    ext i
    simp
  right_inv y := by
    ext ⟨i, b⟩
    cases b <;> simp

noncomputable def toChartEucl (d : ℕ) : HChartSpace d ≃L[ℝ] ChartEucl d :=
  (toChartEuclLinearEquiv d).toContinuousLinearEquiv

/-! ### Section 1C: Properties of `projPt` and compactness of `ProjAlg` -/

lemma projPt_denom_pos {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    0 < ∑ j : Fin (n + 1), ‖z j‖ ^ 2 := by
  have hex : ∃ j, z j ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (funext h)
  obtain ⟨j₀, hj₀⟩ := hex
  exact Finset.sum_pos' (fun j _ => sq_nonneg ‖z j‖)
    ⟨j₀, Finset.mem_univ j₀, sq_pos_of_pos (norm_pos_iff.mpr hj₀)⟩

lemma projPt_denom_eq_ofReal {n : ℕ} (z : Fin (n + 1) → ℂ) :
    (∑ j : Fin (n + 1), z j * star (z j)) = ((∑ j : Fin (n + 1), ‖z j‖ ^ 2 : ℝ) : ℂ) := by
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

lemma projPt_denom_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := by
  rw [projPt_denom_eq_ofReal]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (projPt_denom_pos hz))

lemma projPt_smul {n : ℕ} {c : ℂ} (hc : c ≠ 0) (z : Fin (n + 1) → ℂ) :
    projPt (c • z) = projPt z := by
  ext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hcs : c * star c ≠ 0 := mul_ne_zero hc (star_ne_zero.mpr hc)
  have hnum : c * z ij.1 * (star c * star (z ij.2)) = (c * star c) * (z ij.1 * star (z ij.2)) := by
    ring
  have hden : (∑ j : Fin (n + 1), c * z j * (star c * star (z j))) =
      (c * star c) * (∑ j : Fin (n + 1), z j * star (z j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hnum, hden, mul_div_mul_left _ _ hcs]

lemma contDiffOn_projPt (n : ℕ) :
    ContDiffOn ℝ CInf (projPt (n := n)) {z : Fin (n + 1) → ℂ | z ≠ 0} := by
  rw [contDiffOn_pi]
  intro ij
  have hproj : ∀ j : Fin (n + 1), ContDiff ℝ CInf (fun z : Fin (n + 1) → ℂ => z j) := fun j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℂ) j).contDiff
  have hnum : ContDiff ℝ CInf (fun z : Fin (n + 1) → ℂ => z ij.1 * star (z ij.2)) :=
    (hproj ij.1).mul (Complex.conjCLE.contDiff.comp (hproj ij.2))
  have hden : ContDiff ℝ CInf (fun z : Fin (n + 1) → ℂ => ∑ j : Fin (n + 1), z j * star (z j)) :=
    ContDiff.sum fun j _ => (hproj j).mul (Complex.conjCLE.contDiff.comp (hproj j))
  have hdiv : (fun z : Fin (n + 1) → ℂ => projPt z ij) =
      fun z => (z ij.1 * star (z ij.2)) * (∑ j : Fin (n + 1), z j * star (z j))⁻¹ := by
    ext z; simp [projPt, div_eq_mul_inv]
  rw [hdiv]
  exact hnum.contDiffOn.mul (hden.contDiffOn.inv fun z hz => projPt_denom_ne_zero hz)

lemma eval_smul {n e : ℕ}
    {f : MvPolynomial (Fin (n + 1)) ℂ} (hf : f.IsHomogeneous e) (c : ℂ) (z : Fin (n + 1) → ℂ) :
    MvPolynomial.eval (c • z) f = c ^ e * MvPolynomial.eval z f := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i : Fin (n + 1), d i = e := by
    have hcoeff : MvPolynomial.coeff d f ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    have hw := hf hcoeff
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hw
  have hprod : (∏ i : Fin (n + 1), (c * z i) ^ d i) = c ^ e * ∏ i : Fin (n + 1), (z i) ^ d i := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  simp only [Pi.smul_apply, smul_eq_mul, hprod]
  ring

lemma isCompact_of_projAlg {n : ℕ} {X : Set (HSpace n)} (hX : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨eqs, hhom, hmem⟩ := hX
  let S : Set (Fin (n + 1) → ℂ) := Metric.sphere 0 1
  let Z0 : Set (Fin (n + 1) → ℂ) := S ∩ ⋂ f ∈ eqs, {w | MvPolynomial.eval w f = 0}
  have hZ0_closed : IsClosed Z0 :=
    Metric.isClosed_sphere.inter (isClosed_biInter fun f _ =>
      isClosed_eq (MvPolynomial.continuous_eval f) continuous_const)
  have hZ0_compact : IsCompact Z0 := (isCompact_sphere (0 : Fin (n + 1) → ℂ) 1).of_isClosed_subset
    hZ0_closed Set.inter_subset_left
  have hZ0_ne : ∀ w ∈ Z0, w ≠ 0 := by
    intro w hw h0
    have h1 : ‖w‖ = 1 := by simpa [S, Z0] using hw.1
    rw [h0, norm_zero] at h1
    norm_num at h1
  have himg : projPt '' Z0 = X := by
    ext x
    rw [hmem x]
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w, hZ0_ne w hw, rfl, fun f hf => ?_⟩
      have hwf := hw.2
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hwf
      exact hwf f hf
    · rintro ⟨z, hz, rfl, heval⟩
      let c : ℂ := ((‖z‖ : ℝ) : ℂ)⁻¹
      have hc : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
      refine ⟨c • z, ⟨?_, ?_⟩, projPt_smul hc z⟩
      · simp only [S, Metric.mem_sphere, dist_zero_right, norm_smul, c, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)
      · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        intro f hf
        obtain ⟨e, he⟩ := hhom f hf
        rw [eval_smul he c z, heval f hf, mul_zero]
  rw [← himg]
  exact hZ0_compact.image_of_continuousOn
    ((contDiffOn_projPt n).continuousOn.mono fun w hw => hZ0_ne w hw)

/-! ### Section 1D: Multivariable holomorphic smoothness (`DifferentiableOn ℂ → ContDiffOn ℝ CInf`) -/

lemma circleIntegral_dslope_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {f : ℂ → F} {R : ℝ} (hR : 1 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) :
    deriv f 0 =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ •
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          (Complex.exp (-(θ * Complex.I)) * Complex.I) •
            (f (Complex.exp (θ * Complex.I)) - f 0) := by
  have hcb : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.ball 0 R :=
    Metric.closedBall_subset_ball hR
  have h0_mem_R : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := by simp [show (0 : ℝ) < R by linarith]
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp
  have hc_dslope : ContinuousOn (dslope f 0) (Metric.closedBall 0 1) := by
    rw [continuousOn_dslope (Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one)]
    exact ⟨hf.continuousOn.mono hcb, hf.differentiableAt (Metric.isOpen_ball.mem_nhds h0_mem_R)⟩
  have hd_dslope : ∀ x ∈ Metric.ball (0 : ℂ) 1 \ {0}, DifferentiableAt ℂ (dslope f 0) x := by
    intro x hx
    exact (differentiableAt_dslope_of_ne hx.2).mpr
      (hf.differentiableAt (Metric.isOpen_ball.mem_nhds (hcb (Metric.ball_subset_closedBall hx.1))))
  have hcif := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (Set.countable_singleton (0 : ℂ)) h0_mem hc_dslope hd_dslope
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hderiv : deriv f 0 = dslope f 0 0 := (dslope_same f 0).symm
  rw [hderiv]
  calc
    dslope f 0 0
      = (2 * Real.pi * Complex.I : ℂ)⁻¹ • ((2 * Real.pi * Complex.I : ℂ) • dslope f 0 0) := by
          rw [inv_smul_smul₀ hpi]
    _ = (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∮ z in C((0 : ℂ), 1), (z - 0)⁻¹ • dslope f 0 z := by
          rw [hcif]
    _ = (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∫ θ in (0 : ℝ)..2 * Real.pi,
            (Complex.exp (-(θ * Complex.I)) * Complex.I) •
              (f (Complex.exp (θ * Complex.I)) - f 0) := by
          congr 1
          simp only [circleIntegral, circleMap, zero_add, Complex.ofReal_one, one_mul, sub_zero,
            deriv_circleMap]
          refine intervalIntegral.integral_congr fun θ _ => ?_
          have hexp : Complex.exp (θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
          rw [dslope_of_ne _ hexp, slope_def_module, sub_zero, smul_smul, smul_smul]
          congr 1
          rw [Complex.exp_neg]
          field_simp [hexp]

lemma differentiableOn_complex_fderiv {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set (Fin d → ℂ)} {g : (Fin d → ℂ) → F}
    (hU : IsOpen U) (hg : DifferentiableOn ℂ g U) :
    DifferentiableOn ℂ (fderiv ℂ g) U := by
  intro x₀ hx₀
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let r : ℝ := ρ / 4
  have hr : 0 < r := by positivity
  have h3r : Metric.closedBall x₀ (3 * r) ⊆ U := by
    intro z hz
    apply hball
    rw [Metric.mem_ball]
    have : dist z x₀ ≤ 3 * r := hz
    linarith [show 3 * r < ρ by dsimp [r]; linarith]
  have hcomp : IsCompact (Metric.closedBall x₀ (3 * r)) := isCompact_closedBall x₀ (3 * r)
  have hg_cont : ContinuousOn g (Metric.closedBall x₀ (3 * r)) := hg.continuousOn.mono h3r
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hg_cont
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  let B : ℝ := max M 0
  have hB : ∀ z ∈ Metric.closedBall x₀ (3 * r), ‖g z‖ ≤ B := fun z hz =>
    (hM z hz).trans (le_max_left M 0)
  have hformula : ∀ y ∈ Metric.closedBall x₀ (2 * r), ∀ v : Fin d → ℂ, ‖v‖ ≤ r / 2 →
      fderiv ℂ g y v =
        (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∫ θ in (0 : ℝ)..2 * Real.pi,
            (Complex.exp (-(θ * Complex.I)) * Complex.I) •
              (g (y + Complex.exp (θ * Complex.I) • v) - g y) := by
    intro y hy v hv
    let φ : ℂ → Fin d → ℂ := fun w => y + w • v
    have hφ_maps : ∀ w ∈ Metric.ball (0 : ℂ) (3 / 2), φ w ∈ U := by
      intro w hw
      apply h3r
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hw' : ‖w‖ < 3 / 2 := by simpa using hw
      have hy' : ‖y - x₀‖ ≤ 2 * r := by simpa [dist_eq_norm] using hy
      calc ‖y + w • v - x₀‖ = ‖(y - x₀) + w • v‖ := by congr 1; abel
        _ ≤ ‖y - x₀‖ + ‖w • v‖ := norm_add_le _ _
        _ = ‖y - x₀‖ + ‖w‖ * ‖v‖ := by rw [norm_smul]
        _ ≤ 2 * r + (3 / 2) * (r / 2) := by gcongr
        _ ≤ 3 * r := by linarith
    have hφ_diff : Differentiable ℂ φ :=
      (differentiable_const y).add (differentiable_id.smul_const v)
    have hcomp_diff : DifferentiableOn ℂ (g ∘ φ) (Metric.ball 0 (3 / 2)) :=
      hg.comp hφ_diff.differentiableOn hφ_maps
    have h0U : y ∈ U := h3r (Metric.closedBall_subset_closedBall (by linarith) hy)
    have hderiv_eq : deriv (g ∘ φ) 0 = fderiv ℂ g y v := by
      have hg_at : HasFDerivAt g (fderiv ℂ g y) (φ 0) := by
        simpa [φ] using (hg.differentiableAt (hU.mem_nhds h0U)).hasFDerivAt
      have hφ_at : HasDerivAt φ v 0 := by
        simpa [φ] using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y
      exact (hg_at.comp_hasDerivAt 0 hφ_at).deriv
    rw [← hderiv_eq]
    simpa [φ] using circleIntegral_dslope_deriv (show (1 : ℝ) < 3 / 2 by norm_num) hcomp_diff
  have hfderiv_bound : ∀ y ∈ Metric.closedBall x₀ (2 * r),
      ‖fderiv ℂ g y‖ ≤ (4 * B) / r := by
    intro y hy
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    by_cases hv0 : v = 0
    · simp [hv0]
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let c : ℝ := (r / 2) / ‖v‖
    have hc : 0 < c := by positivity
    let w : Fin d → ℂ := (c : ℂ) • v
    have hwn : ‖w‖ ≤ r / 2 := by
      simp only [w, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le, c]
      rw [div_mul_cancel₀ _ hvn.ne']
    have hfw := hformula y hy w hwn
    have hnorm_fw : ‖fderiv ℂ g y w‖ ≤ 2 * B := by
      rw [hfw, norm_smul, norm_inv]
      have hpi_norm : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
        rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      rw [hpi_norm]
      have hint_le : ‖∫ θ in (0 : ℝ)..2 * Real.pi,
          (Complex.exp (-(θ * Complex.I)) * Complex.I) •
            (g (y + Complex.exp (θ * Complex.I) • w) - g y)‖ ≤
          (2 * B) * |2 * Real.pi - 0| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ _ => ?_
        rw [norm_smul, norm_mul, Complex.norm_I, mul_one]
        have he1 : ‖Complex.exp (-(θ * Complex.I))‖ = 1 := by
          rw [show -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [he1, one_mul]
        have hy3 : y ∈ Metric.closedBall x₀ (3 * r) :=
          Metric.closedBall_subset_closedBall (by linarith) hy
        have hyw3 : y + Complex.exp (θ * Complex.I) • w ∈ Metric.closedBall x₀ (3 * r) := by
          rw [Metric.mem_closedBall, dist_eq_norm]
          have hy' : ‖y - x₀‖ ≤ 2 * r := by simpa [dist_eq_norm] using hy
          have he2 : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
          calc ‖y + Complex.exp (θ * Complex.I) • w - x₀‖
              = ‖(y - x₀) + Complex.exp (θ * Complex.I) • w‖ := by congr 1; abel
            _ ≤ ‖y - x₀‖ + ‖Complex.exp (θ * Complex.I) • w‖ := norm_add_le _ _
            _ = ‖y - x₀‖ + ‖Complex.exp (θ * Complex.I)‖ * ‖w‖ := by rw [norm_smul]
            _ ≤ 2 * r + 1 * (r / 2) := by rw [he2]; gcongr
            _ ≤ 3 * r := by linarith
        calc ‖g (y + Complex.exp (θ * Complex.I) • w) - g y‖
            ≤ ‖g (y + Complex.exp (θ * Complex.I) • w)‖ + ‖g y‖ := norm_sub_le _ _
          _ ≤ B + B := add_le_add (hB _ hyw3) (hB _ hy3)
          _ = 2 * B := by ring
      have habs : |2 * Real.pi - 0| = 2 * Real.pi := by
        rw [sub_zero, abs_of_pos (by positivity)]
      rw [habs] at hint_le
      calc (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..2 * Real.pi,
            (Complex.exp (-(θ * Complex.I)) * Complex.I) •
              (g (y + Complex.exp (θ * Complex.I) • w) - g y)‖
          ≤ (2 * Real.pi)⁻¹ * (2 * B * (2 * Real.pi)) := by gcongr
        _ = 2 * B := by field_simp [Real.pi_ne_zero]
    have hscale : ‖fderiv ℂ g y w‖ = c * ‖fderiv ℂ g y v‖ := by
      rw [show fderiv ℂ g y w = (c : ℂ) • fderiv ℂ g y v from map_smul _ _ _,
        norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    rw [hscale] at hnorm_fw
    have : ‖fderiv ℂ g y v‖ ≤ (2 * B) / c := (le_div_iff₀' hc).mpr hnorm_fw
    calc ‖fderiv ℂ g y v‖ ≤ (2 * B) / c := this
      _ = 4 * B / r * ‖v‖ := by dsimp [c]; field_simp [hr.ne', hvn.ne']; ring
  have hdiff_v : ∀ v : Fin d → ℂ, ‖v‖ ≤ r / 2 →
      DifferentiableAt ℂ (fun x => fderiv ℂ g x v) x₀ := by
    intro v hv
    let μ : Measure ℝ := volume.restrict (Set.Ioc 0 (2 * Real.pi))
    let K : (Fin d → ℂ) → ℝ → F := fun x θ =>
      (Complex.exp (-(θ * Complex.I)) * Complex.I) •
        (g (x + Complex.exp (θ * Complex.I) • v) - g x)
    let K' : (Fin d → ℂ) → ℝ → ((Fin d → ℂ) →L[ℂ] F) := fun x θ =>
      (Complex.exp (-(θ * Complex.I)) * Complex.I) •
        (fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v) - fderiv ℂ g x)
    have hmem_cb : ∀ x ∈ Metric.ball x₀ r, ∀ θ : ℝ,
        x + Complex.exp (θ * Complex.I) • v ∈ Metric.closedBall x₀ (2 * r) := by
      intro x hx θ
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hx' : ‖x - x₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      have he : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
      calc ‖x + Complex.exp (θ * Complex.I) • v - x₀‖
          = ‖(x - x₀) + Complex.exp (θ * Complex.I) • v‖ := by congr 1; abel
        _ ≤ ‖x - x₀‖ + ‖Complex.exp (θ * Complex.I) • v‖ := norm_add_le _ _
        _ = ‖x - x₀‖ + ‖Complex.exp (θ * Complex.I)‖ * ‖v‖ := by rw [norm_smul]
        _ ≤ r + 1 * (r / 2) := by rw [he]; linarith
        _ ≤ 2 * r := by linarith
    have hK_diff : ∀ θ : ℝ, ∀ x ∈ Metric.ball x₀ r, HasFDerivAt (K · θ) (K' x θ) x := by
      intro θ x hx
      have hx_cb : x ∈ Metric.closedBall x₀ (2 * r) :=
        Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)) hx
      have hx_U : x ∈ U := h3r (Metric.closedBall_subset_closedBall (by linarith) hx_cb)
      have hxv_U : x + Complex.exp (θ * Complex.I) • v ∈ U :=
        h3r (Metric.closedBall_subset_closedBall (by linarith) (hmem_cb x hx θ))
      have hd1 : HasFDerivAt (fun y => g (y + Complex.exp (θ * Complex.I) • v))
          (fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v)) x := by
        have h1 : HasFDerivAt g (fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v))
            (x + Complex.exp (θ * Complex.I) • v) :=
          (hg.differentiableAt (hU.mem_nhds hxv_U)).hasFDerivAt
        have h2 : HasFDerivAt (fun y : Fin d → ℂ => y + Complex.exp (θ * Complex.I) • v)
            (ContinuousLinearMap.id ℂ (Fin d → ℂ)) x :=
          (hasFDerivAt_id (𝕜 := ℂ) x).add_const (Complex.exp (θ * Complex.I) • v)
        simpa [Function.comp_def] using h1.comp x h2
      have hd2 : HasFDerivAt g (fderiv ℂ g x) x :=
        (hg.differentiableAt (hU.mem_nhds hx_U)).hasFDerivAt
      exact (hd1.sub hd2).const_smul (Complex.exp (-(θ * Complex.I)) * Complex.I)
    have hK_cont : ∀ x ∈ Metric.ball x₀ r, Continuous (K x) := by
      intro x hx
      have hc1 : Continuous (fun θ : ℝ => Complex.exp (-(θ * Complex.I)) * Complex.I) := by
        fun_prop
      have hc2 : Continuous (fun θ : ℝ => g (x + Complex.exp (θ * Complex.I) • v)) := by
        refine hg.continuousOn.comp_continuous (by fun_prop) fun θ => ?_
        exact h3r (Metric.closedBall_subset_closedBall (by linarith) (hmem_cb x hx θ))
      exact hc1.smul (hc2.sub continuous_const)
    have hK'_meas : AEStronglyMeasurable (K' x₀) μ := by
      have hpoint : ∀ w : Fin d → ℂ, StronglyMeasurable
          (fun θ : ℝ => fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v) w) := by
        intro w
        obtain ⟨N, hN⟩ := exists_nat_gt (‖w‖ / r)
        let seq' : ℕ → ℝ → F := fun m θ =>
          (((m + N + 1 : ℕ) : ℂ)) •
            (g (x₀ + Complex.exp (θ * Complex.I) • v + ((((m + N + 1 : ℕ) : ℂ))⁻¹) • w) -
             g (x₀ + Complex.exp (θ * Complex.I) • v))
        refine stronglyMeasurable_of_tendsto atTop (f := seq') (fun m => ?_)
          (tendsto_pi_nhds.mpr fun θ => ?_)
        · have hcont_m : Continuous (seq' m) := by
            dsimp [seq']
            refine Continuous.const_smul ?_ _
            refine Continuous.sub ?_ ?_
            · refine hg.continuousOn.comp_continuous (by fun_prop) fun θ => ?_
              apply h3r
              rw [Metric.mem_closedBall, dist_eq_norm]
              have h1 : ‖x₀ + Complex.exp (θ * Complex.I) • v - x₀‖ ≤ 2 * r := by
                simpa [dist_eq_norm] using hmem_cb x₀ (Metric.mem_ball_self hr) θ
              have hstep : ‖((((m + N + 1 : ℕ) : ℂ))⁻¹) • w‖ ≤ r := by
                rw [norm_smul, norm_inv, Complex.norm_natCast]
                have hmN : (0 : ℝ) < ((m + N + 1 : ℕ) : ℝ) := by positivity
                rw [inv_mul_le_iff₀ hmN]
                have hwr : ‖w‖ < (N : ℝ) * r := (div_lt_iff₀ hr).mp hN
                have hNle : (N : ℝ) ≤ ((m + N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N ≤ m + N + 1)
                nlinarith
              calc ‖x₀ + Complex.exp (θ * Complex.I) • v + ((((m + N + 1 : ℕ) : ℂ))⁻¹) • w - x₀‖
                  = ‖(x₀ + Complex.exp (θ * Complex.I) • v - x₀) + ((((m + N + 1 : ℕ) : ℂ))⁻¹) • w‖ := by
                      congr 1; abel
                _ ≤ ‖x₀ + Complex.exp (θ * Complex.I) • v - x₀‖ + ‖((((m + N + 1 : ℕ) : ℂ))⁻¹) • w‖ :=
                      norm_add_le _ _
                _ ≤ 2 * r + r := add_le_add h1 hstep
                _ = 3 * r := by ring
            · refine hg.continuousOn.comp_continuous (by fun_prop) fun θ => ?_
              exact h3r (Metric.closedBall_subset_closedBall (by linarith)
                (hmem_cb x₀ (Metric.mem_ball_self hr) θ))
          exact hcont_m.stronglyMeasurable
        · have hyU : x₀ + Complex.exp (θ * Complex.I) • v ∈ U :=
            h3r (Metric.closedBall_subset_closedBall (by linarith)
              (hmem_cb x₀ (Metric.mem_ball_self hr) θ))
          have hd := (hg.differentiableAt (hU.mem_nhds hyU)).hasFDerivAt
          have hline : HasDerivAt (fun t : ℂ => g (x₀ + Complex.exp (θ * Complex.I) • v + t • w))
              (fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v) w) 0 := by
            have h2 : HasDerivAt (fun t : ℂ => x₀ + Complex.exp (θ * Complex.I) • v + t • w) w 0 := by
              simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add
                (x₀ + Complex.exp (θ * Complex.I) • v)
            have hd' : HasFDerivAt g (fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v))
                ((fun t : ℂ => x₀ + Complex.exp (θ * Complex.I) • v + t • w) 0) := by
              simpa using hd
            exact hd'.comp_hasDerivAt 0 h2
          have ht0 : Tendsto (fun m : ℕ => ((((m + N + 1 : ℕ) : ℂ))⁻¹)) atTop (𝓝[≠] (0 : ℂ)) := by
            rw [tendsto_nhdsWithin_iff]
            constructor
            · have hnat : Tendsto (fun m : ℕ => m + N + 1) atTop atTop := by
                simpa [add_assoc] using tendsto_add_atTop_nat (N + 1)
              have hreal : Tendsto (fun m : ℕ => (((m + N + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
                tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hnat)
              have hcomp : Tendsto (fun m : ℕ => Complex.ofReal (((m + N + 1 : ℕ) : ℝ)⁻¹))
                  atTop (𝓝 (Complex.ofReal 0)) :=
                (Complex.continuous_ofReal.tendsto 0).comp hreal
              simpa [Complex.ofReal_inv] using hcomp
            · exact Eventually.of_forall fun m => by
                simp only [Set.mem_compl_iff, Set.mem_singleton_iff, inv_eq_zero, Nat.cast_eq_zero]
                omega
          have hlim := (hasDerivAt_iff_tendsto_slope.mp hline).comp ht0
          refine hlim.congr fun m => ?_
          simp only [Function.comp_apply, slope_def_module, sub_zero, inv_inv,
            zero_smul, add_zero, seq']
      have hclm_eq : (fun θ : ℝ => fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v)) =
          fun θ : ℝ => ∑ j : Fin d, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).smulRight
            (fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v) (Pi.single j (1 : ℂ))) := by
        ext θ w
        simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.proj_apply]
        have hw_sum : w = ∑ j : Fin d, w j • Pi.single j (1 : ℂ) := by
          ext i; simp [Pi.single_apply]
        conv_lhs => rw [hw_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => map_smul _ _ _
      have hsm1 : StronglyMeasurable (fun θ : ℝ => fderiv ℂ g (x₀ + Complex.exp (θ * Complex.I) • v)) := by
        rw [hclm_eq]
        refine Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ => ?_
        have hcont_sm : Continuous (fun y : F =>
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).smulRight y) :=
          (ContinuousLinearMap.smulRightL ℂ (Fin d → ℂ) F
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j)).continuous
        exact hcont_sm.comp_stronglyMeasurable (hpoint (Pi.single j 1))
      have hsm_coeff : StronglyMeasurable (fun θ : ℝ => Complex.exp (-(θ * Complex.I)) * Complex.I) :=
        (by fun_prop : Continuous fun θ : ℝ => Complex.exp (-(θ * Complex.I)) * Complex.I).stronglyMeasurable
      exact (hsm_coeff.smul (hsm1.sub stronglyMeasurable_const)).aestronglyMeasurable
    have hK'_bound : ∀ᵐ θ ∂μ, ∀ x ∈ Metric.ball x₀ r, ‖K' x θ‖ ≤ 2 * ((4 * B) / r) := by
      refine Eventually.of_forall fun θ x hx => ?_
      dsimp [K']
      rw [norm_smul, norm_mul, Complex.norm_I, mul_one]
      have he1 : ‖Complex.exp (-(θ * Complex.I))‖ = 1 := by
        rw [show -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [he1, one_mul]
      have hx_cb : x ∈ Metric.closedBall x₀ (2 * r) :=
        Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)) hx
      calc ‖fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v) - fderiv ℂ g x‖
          ≤ ‖fderiv ℂ g (x + Complex.exp (θ * Complex.I) • v)‖ + ‖fderiv ℂ g x‖ := norm_sub_le _ _
        _ ≤ (4 * B) / r + (4 * B) / r :=
            add_le_add (hfderiv_bound _ (hmem_cb x hx θ)) (hfderiv_bound _ hx_cb)
        _ = 2 * ((4 * B) / r) := by ring
    have hIoc_fin : μ Set.univ < ⊤ := by
      simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
      exact ENNReal.ofReal_lt_top
    have : IsFiniteMeasure μ := ⟨hIoc_fin⟩
    have hderiv_int : HasFDerivAt (fun x => ∫ θ, K x θ ∂μ) (∫ θ, K' x₀ θ ∂μ) x₀ := by
      refine hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x₀ hr)
        (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ hr) fun x hx =>
          (hK_cont x hx).aestronglyMeasurable)
        ((hK_cont x₀ (Metric.mem_ball_self hr)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        hK'_meas hK'_bound (integrable_const _) (Eventually.of_forall hK_diff)
    have heq_nhds : (fun x => fderiv ℂ g x v) =ᶠ[𝓝 x₀]
        fun x => (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∫ θ, K x θ ∂μ := by
      filter_upwards [Metric.ball_mem_nhds x₀ hr] with x hx
      have hx_cb : x ∈ Metric.closedBall x₀ (2 * r) :=
        Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith)) hx
      rw [hformula x hx_cb v hv, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    exact (hderiv_int.const_smul (2 * Real.pi * Complex.I : ℂ)⁻¹).differentiableAt.congr_of_eventuallyEq
      heq_nhds
  have hdiff_all_v : ∀ v : Fin d → ℂ, DifferentiableAt ℂ (fun x => fderiv ℂ g x v) x₀ := by
    intro v
    by_cases hv0 : v = 0
    · simp [hv0]
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let c : ℝ := (r / 2) / ‖v‖
    have hc : 0 < c := by positivity
    have hwn : ‖(c : ℂ) • v‖ ≤ r / 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc.le]
      dsimp [c]; rw [div_mul_cancel₀ _ hvn.ne']
    have hdv := hdiff_v ((c : ℂ) • v) hwn
    have hfeq : (fun x => fderiv ℂ g x v) = fun x => ((c : ℂ)⁻¹) • fderiv ℂ g x ((c : ℂ) • v) := by
      ext x
      rw [map_smul, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hc.ne')]
    rw [hfeq]
    exact hdv.const_smul _
  have hclm_eq : fderiv ℂ g = fun x =>
      ∑ j : Fin d, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).smulRight
        (fderiv ℂ g x (Pi.single j (1 : ℂ))) := by
    ext x w
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply]
    have hw_sum : w = ∑ j : Fin d, w j • Pi.single j (1 : ℂ) := by
      ext i; simp [Pi.single_apply]
    conv_lhs => rw [hw_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => map_smul _ _ _
  have hdiff_at : DifferentiableAt ℂ (fderiv ℂ g) x₀ := by
    rw [hclm_eq]
    refine DifferentiableAt.fun_sum fun j _ => ?_
    exact (ContinuousLinearMap.smulRightL ℂ (Fin d → ℂ) F
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j)).differentiableAt.comp x₀
      (hdiff_all_v (Pi.single j 1))
  exact hdiff_at.differentiableWithinAt

lemma differentiableOn_complex_contDiffOn_nat {d : ℕ} (r : ℕ) :
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
      {U : Set (Fin d → ℂ)} {g : (Fin d → ℂ) → F},
      IsOpen U → DifferentiableOn ℂ g U → ContDiffOn ℂ r g U := by
  induction r with
  | zero =>
    intro F _ _ _ U g _ hg
    exact contDiffOn_zero.mpr hg.continuousOn
  | succ r ih =>
    intro F _ _ _ U g hU hg
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderivWithin hU.uniqueDiffOn]
    refine ⟨hg, ?_, ?_⟩
    · simp
    · have hf : ContDiffOn ℂ r (fderiv ℂ g) U :=
        ih hU (differentiableOn_complex_fderiv hU hg)
      refine hf.congr fun x hx => ?_
      exact fderivWithin_of_isOpen hU hx


section TubularNeighborhood

variable {T E : Type*}
  [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Gram operator `L† ∘ L` for a linear map between finite-dimensional Euclidean spaces. -/
noncomputable def gramOp (L : T →L[ℝ] E) : T →L[ℝ] T :=
  (ContinuousLinearMap.adjoint L).comp L

lemma gramOp_injective {L : T →L[ℝ] E} (hL : Function.Injective L) :
    Function.Injective (gramOp L) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h0 : ⟪gramOp L v, v⟫ = 0 := by rw [hv, inner_zero_left]
  rw [gramOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq] at h0
  have hLv : L v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  exact hL (by simpa using hLv)

lemma gramOp_exists_equiv {L : T →L[ℝ] E} (hL : Function.Injective L) :
    ∃ e : T ≃L[ℝ] T, (e : T →L[ℝ] T) = gramOp L := by
  have hinj : Function.Injective (gramOp L).toLinearMap := gramOp_injective hL
  have hbij : Function.Bijective (gramOp L).toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : T ≃L[ℝ] T := (LinearEquiv.ofBijective (gramOp L).toLinearMap hbij).toContinuousLinearEquiv
  exact ⟨e, rfl⟩

omit [FiniteDimensional ℝ T] [FiniteDimensional ℝ E] in
lemma inner_sub_nearest_eq_zero {X' : Set E} {U : Set T} {f : T → E} {y : E} {u : T}
    (hU : IsOpen U) (hu : u ∈ U) (hf : DifferentiableAt ℝ f u)
    (hmaps : ∀ t ∈ U, f t ∈ X')
    (hmin : ∀ q ∈ X', ‖y - f u‖ ≤ ‖y - q‖) (v : T) :
    ⟪y - f u, fderiv ℝ f u v⟫ = 0 := by
  let φ : ℝ → ℝ := fun s => ‖y - f (u + s • v)‖ ^ 2
  have hloc : IsLocalMin φ 0 := by
    have hcont : Continuous (fun s : ℝ => u + s • v) := by fun_prop
    have hmem : (fun s : ℝ => u + s • v) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hu)
    filter_upwards [hmem] with s hs
    have hle : ‖y - f u‖ ≤ ‖y - f (u + s • v)‖ := hmin _ (hmaps _ hs)
    dsimp [φ]
    simpa [zero_smul, add_zero] using pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hline : HasDerivAt (fun s : ℝ => y - f (u + s • v)) (-(fderiv ℝ f u v)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => u + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
    have h2 : HasFDerivAt f (fderiv ℝ f u) ((fun s : ℝ => u + s • v) 0) := by
      simpa using hf.hasFDerivAt
    exact (h2.comp_hasDerivAt 0 h1).const_sub y
  have hφ_deriv : HasDerivAt φ (2 * ⟪y - f u, -(fderiv ℝ f u v)⟫) 0 := by
    have hsq := hline.norm_sq
    simpa [φ, zero_smul, add_zero, real_inner_comm] using hsq
  have h0 : 2 * ⟪y - f u, -(fderiv ℝ f u v)⟫ = 0 := by
    rw [← hφ_deriv.deriv]
    exact hloc.deriv_eq_zero
  rw [inner_neg_right] at h0
  linarith

end TubularNeighborhood
end BertiniGeometry

namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric

open OMA.S_wp_hodge_conjecture BertiniGeometry
open scoped ContDiff
variable {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set (Fin d → ℂ)} {f : (Fin d → ℂ) → F}
    {x v : Fin d → ℂ} {r M : ℝ}

def holRayPath (x v : Fin d → ℂ) (z : ℂ) := x + z • v

lemma holRayPath_deriv (x v : Fin d → ℂ) (z : ℂ) :
    HasDerivAt (holRayPath x v) v z := by
  have h := HasDerivAt.const_add x ((hasDerivAt_id z).smul_const v)
  rw [one_smul] at h
  exact h

lemma hol_iterated_diff (op : IsOpen U) (hf : DifferentiableOn ℂ f U) (hx : x ∈ U)
    (n : ℕ) : DifferentiableAt ℂ (iteratedFDeriv ℂ n f) x :=
  ((differentiableOn_complex_contDiffOn_nat (n+1) op hf).contDiffAt
    (op.mem_nhds hx)).differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n)

theorem ray_jet (op : IsOpen U) (hf : DifferentiableOn ℂ f U)
    {z : ℂ} (hz : holRayPath x v z ∈ U) (n : ℕ) :
    iteratedDeriv n (f ∘ holRayPath x v) z =
      iteratedFDeriv ℂ n f (holRayPath x v z) (fun _ => v) := by
  induction n generalizing z with
  | zero => rw [iteratedDeriv_zero,iteratedFDeriv_zero_apply]; rfl
  | succ n ih =>
    have e : iteratedDeriv n (f ∘ holRayPath x v) =ᶠ[𝓝 z]
        fun w => iteratedFDeriv ℂ n f (holRayPath x v w) (fun _ => v) := by
      filter_upwards [(holRayPath_deriv x v z).continuousAt (op.mem_nhds hz)] with w hw
      exact ih hw
    rw [iteratedDeriv_succ,e.deriv_eq,iteratedFDeriv_succ_apply_left]
    let L := ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => Fin d → ℂ) F (fun _ => v)
    have a := (hol_iterated_diff op hf hz n).hasFDerivAt.comp_hasDerivAt z (holRayPath_deriv x v z)
    exact (L.hasFDerivAt.comp_hasDerivAt z a).deriv

end
end RouteEight.TaylorRead

namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric

open OMA.S_wp_hodge_conjecture BertiniGeometry
open scoped ContDiff
variable {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set (Fin d → ℂ)} {f : (Fin d → ℂ) → F}
    {x v : Fin d → ℂ} {r M : ℝ}

omit [CompleteSpace F] in
lemma hol_first (pr : 0 < r) (pm : 0 ≤ M)
    (hf : ∀ y ∈ closedBall x r, DifferentiableAt ℂ f y)
    (bd : ∀ y ∈ closedBall x r, ‖f y‖ ≤ M) : ‖fderiv ℂ f x‖ ≤ M / r := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg pm pr.le)
  intro v hv
  have sub : MapsTo (holRayPath x v) (closedBall 0 r) (closedBall x r) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm_sub,holRayPath,add_sub_cancel_left,norm_smul,hv,mul_one]
    rwa [mem_closedBall,dist_zero_right] at hz
  have hd : DifferentiableOn ℂ (f ∘ holRayPath x v) (closedBall 0 r) :=
    fun z hz => ((hf _ (sub hz)).comp z (holRayPath_deriv x v z).differentiableAt).differentiableWithinAt
  have a := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le pr
    (hd.diffContOnCl_ball Subset.rfl) (fun z hz => bd _ (sub (sphere_subset_closedBall hz)))
  have d := ((hf _ (sub (mem_closedBall_self pr.le))).hasFDerivAt.comp_hasDerivAt 0
    (holRayPath_deriv x v 0)).deriv
  rw [d] at a
  simpa [holRayPath] using a

theorem hol_height (op : IsOpen U) (hf : DifferentiableOn ℂ f U) (pr : 0 < r)
    (pm : 0 ≤ M) (n : ℕ) (sub : closedBall x (n*r) ⊆ U)
    (bd : ∀ y ∈ closedBall x (n*r), ‖f y‖ ≤ M) :
    ‖iteratedFDeriv ℂ n f x‖ ≤ M / r^n := by
  induction n generalizing x with
  | zero =>
    rw [norm_iteratedFDeriv_zero,pow_zero,div_one]
    exact bd x (mem_closedBall_self (by simp))
  | succ n ih =>
    have incl (y : Fin d → ℂ) (hy : y ∈ closedBall x r) :
        closedBall y (n*r) ⊆ closedBall x ((↑(n+1:ℕ):ℝ)*r) := by
      intro z hz
      rw [mem_closedBall] at hy hz ⊢
      push_cast
      linarith [dist_triangle z y x]
    rw [← norm_fderiv_iteratedFDeriv,pow_succ,div_mul_eq_div_div]
    refine hol_first pr (by positivity) ?_ ?_
    · intro y hy
      exact hol_iterated_diff op hf (sub (incl y hy (mem_closedBall_self (by positivity)))) n
    · intro y hy
      exact ih ((incl y hy).trans sub) (fun z hz => bd z (incl y hy hz))

end
end RouteEight.TaylorRead

namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric

open OMA.S_wp_hodge_conjecture BertiniGeometry
open scoped ContDiff
variable {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set (Fin d → ℂ)} {f : (Fin d → ℂ) → F}
    {x v : Fin d → ℂ} {r M : ℝ}

def holCoefficients (f : (Fin d → ℂ) → F) (x : Fin d → ℂ) :
    FormalMultilinearSeries ℂ (Fin d → ℂ) F :=
  fun n => (n.factorial : ℂ)⁻¹ • iteratedFDeriv ℂ n f x

theorem hol_sum (op : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (sub : ball x r ⊆ U) (hv : 2 * ‖v‖ < r) :
    HasSum (fun n => holCoefficients f x n (fun _ => v)) (f (x+v)) := by
  have into : MapsTo (holRayPath x v) (closedBall 0 ((2:ℝ≥0):ℝ)) U := by
    intro z hz
    have bz : ‖z‖ ≤ 2 := by simpa [mem_closedBall] using hz
    refine sub ?_
    rw [mem_ball,dist_eq_norm_sub,holRayPath,add_sub_cancel_left,norm_smul]
    exact (mul_le_mul_of_nonneg_right bz (norm_nonneg _)).trans_lt hv
  have hd : DifferentiableOn ℂ (f ∘ holRayPath x v) (closedBall 0 ((2:ℝ≥0):ℝ)) :=
    hf.comp (fun z _ => (holRayPath_deriv x v z).differentiableAt.differentiableWithinAt) into
  have one : (1:ℂ) ∈ eball 0 ((2:ℝ≥0):ENNReal) := by
    rw [Metric.eball_coe]
    norm_num [mem_ball]
  have zero : holRayPath x v 0 ∈ U := into (mem_closedBall_self (by positivity))
  have h := (hd.hasFPowerSeriesOnBall (by norm_num)).hasSum_iteratedFDeriv one
  have eq (n : ℕ) : (iteratedFDeriv ℂ n (f ∘ holRayPath x v) 0) (fun _ => (1:ℂ)) =
      iteratedFDeriv ℂ n f x (fun _ => v) := by
    rw [← iteratedDeriv_eq_iteratedFDeriv,ray_jet op hf zero]
    simp [holRayPath]
  simp_rw [eq] at h
  simpa only [holCoefficients,smul_apply,Function.comp_apply,
    holRayPath,zero_add,one_smul] using h

end
end RouteEight.TaylorRead

namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric

variable {t R M : ℝ} {n : ℕ}

lemma hol_factor (n : ℕ) : (n:ℝ)^n / (n.factorial:ℝ) ≤ (Real.exp 1)^n := by
  rw [← Real.exp_nat_mul,mul_one]
  exact Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg n) _

lemma hol_estimate (pm : 0 ≤ M) (pr : 0 < R) (pt : 0 ≤ t) (le : t ≤ R / Real.exp 1)
    (n : ℕ) :
    ((n.factorial:ℝ)⁻¹ * (M / (R / n)^n)) * t^n ≤ M := by
  have h : Real.exp 1 * (t / R) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ pr,one_mul,mul_comm]
    exact (le_div_iff₀ (Real.exp_pos _)).mp le
  calc
    _ = M * ((n:ℝ)^n / (n.factorial:ℝ)) * (t / R)^n := by
      rw [div_pow,div_pow]
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
      ring
    _ ≤ M * (Real.exp 1)^n * (t / R)^n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hol_factor n) pm) (by positivity)
    _ = M * (Real.exp 1 * (t / R))^n := by rw [mul_pow,mul_assoc]
    _ ≤ M := mul_le_of_le_one_right pm (pow_le_one₀ (by positivity) h)

end
end RouteEight.TaylorRead

namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric

open OMA.S_wp_hodge_conjecture BertiniGeometry
open scoped ContDiff
variable {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set (Fin d → ℂ)} {f : (Fin d → ℂ) → F}
    {x v : Fin d → ℂ} {r M : ℝ}

lemma hol_radius (op : IsOpen U) (hf : DifferentiableOn ℂ f U) (pr : 0 < r)
    (sub : closedBall x r ⊆ U) (pm : 0 ≤ M)
    (bd : ∀ y ∈ closedBall x r, ‖f y‖ ≤ M)
    {t : ℝ≥0} (le : (t:ℝ) ≤ r / Real.exp 1) :
    (t:ENNReal) ≤ (holCoefficients f x).radius := by
  apply FormalMultilinearSeries.le_radius_of_bound _ M
  intro n
  unfold holCoefficients
  rw [norm_smul,norm_inv,Complex.norm_natCast]
  by_cases hn : n = 0
  · subst n
    simpa [norm_iteratedFDeriv_zero] using bd x (mem_closedBall_self pr.le)
  have pn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have e : (n:ℝ) * (r / n) = r := by field_simp
  have b := hol_height (x:=x) op hf (div_pos pr pn) pm n (by rwa [e]) (by rwa [e])
  refine le_trans ?_ (hol_estimate pm pr t.2 le n)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b (by positivity)) (by positivity)

theorem hol_analytic (op : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    AnalyticOnNhd ℂ f U := by
  intro x hx
  obtain ⟨R,pR,s⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds hx)
  let r := R/2
  have pr : 0 < r := by unfold r; positivity
  have sub : closedBall x r ⊆ U := (closedBall_subset_ball (by unfold r; linarith)).trans s
  obtain ⟨M,b⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn (hf.continuousOn.mono sub)
  have pm := (norm_nonneg _).trans (b x (mem_closedBall_self pr.le))
  let t : ℝ≥0 := ⟨min (r/2) (r / Real.exp 1),by positivity⟩
  have lo : (t:ℝ) ≤ r / Real.exp 1 := min_le_right _ _
  have pt : 0 < t := NNReal.coe_pos.mp (show 0 < min (r/2) (r / Real.exp 1) by positivity)
  refine ⟨holCoefficients f x,t,hol_radius op hf pr sub pm b lo,by exact_mod_cast pt,?_⟩
  intro v hv
  rw [Metric.eball_coe,mem_ball,dist_zero_right] at hv
  exact hol_sum op hf (ball_subset_closedBall.trans sub) (by
    linarith [show (t:ℝ) ≤ r/2 from min_le_left _ _])

end
end RouteEight.TaylorRead

namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric

open OMA.S_wp_hodge_conjecture BertiniGeometry
open scoped ContDiff RealInnerProductSpace
variable {T E : Type}
    [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : T → E} {u : T} {x : E} {U : Set T} {Y V : Set E}

def normalEq (f : T → E) (z : E × T) :=
  (ContinuousLinearMap.adjoint (fderiv ℝ f z.2)) (f z.2 - z.1)

lemma normalEq_base (f : T → E) (u : T) : normalEq f (f u,u) = 0 := by
  simp [normalEq]

lemma normalEq_nearest (op : IsOpen U) (hu : u ∈ U) (hf : DifferentiableAt ℝ f u)
    (maps : ∀ v ∈ U, f v ∈ Y) (hit : ∀ y ∈ Y, ‖x - f u‖ ≤ ‖x - y‖) :
    normalEq f (x,u) = 0 := by
  apply ext_inner_right ℝ
  intro v
  dsimp only [normalEq]
  rw [ContinuousLinearMap.adjoint_inner_left,inner_zero_left,← neg_sub,inner_neg_left,
    inner_sub_nearest_eq_zero op hu hf maps hit v,neg_zero]

lemma adjoint_field (h : AnalyticAt ℝ f u) (x : E) :
    ContDiffAt ℝ ω (fun z : E × T => ContinuousLinearMap.adjoint (fderiv ℝ f z.2)) (x,u) := by
  have a : ContDiff ℝ ω (fun L : T →L[ℝ] E => ContinuousLinearMap.adjoint L) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := T) (F := E)).toContinuousLinearEquiv.contDiff
  exact a.contDiffAt.comp (x,u) ((h.fderiv.contDiffAt).comp (x,u) contDiffAt_snd)

lemma normalEq_analytic (h : AnalyticAt ℝ f u) (x : E) :
    ContDiffAt ℝ ω (normalEq f) (x,u) :=
  (adjoint_field h x).clm_apply ((h.contDiffAt.comp (x,u) contDiffAt_snd).sub contDiffAt_fst)

lemma normalEq_partial (h : AnalyticAt ℝ f u) :
    (fderiv ℝ (normalEq f) (f u,u)).comp (ContinuousLinearMap.inr ℝ E T) =
      gramOp (fderiv ℝ f u) := by
  have adj := (adjoint_field h (f u)).differentiableAt (by simp)
  have fd := h.differentiableAt.hasFDerivAt.comp (f:=@Prod.snd E T) (f u,u) (hasFDerivAt_snd (𝕜:=ℝ))
  have df := adj.hasFDerivAt.clm_apply (fd.sub hasFDerivAt_fst)
  have eq := congrArg (fun L : (E × T) →L[ℝ] T =>
    L.comp (ContinuousLinearMap.inr ℝ E T)) df.fderiv
  refine eq.trans ?_
  apply ContinuousLinearMap.ext
  intro v
  simp [gramOp]

end
end RouteEight.TaylorRead

namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric

open OMA.S_wp_hodge_conjecture BertiniGeometry
open scoped ContDiff
variable {n d : ℕ} {s : Set (HChartSpace d)} {X : Set (HSpace n)}
    {g : HChartSpace d → (Fin (n+1) → ℂ)} {x : HSpace n} {u : HChartSpace d}

theorem projective_analytic {z : Fin (n+1) → ℂ} (hz : z ≠ 0) :
    AnalyticAt ℝ (projPt (n:=n)) z := by
  apply ContDiffAt.analyticAt
  rw [contDiffAt_pi]
  intro i
  have entry (j : Fin (n+1)) : ContDiffAt ℝ ω (fun a : Fin (n+1) → ℂ => a j) z :=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (n+1) => ℂ) j).contDiff.contDiffAt
  have gram (j k : Fin (n+1)) :
      ContDiffAt ℝ ω (fun a : Fin (n+1) → ℂ => a j * star (a k)) z :=
    (entry j).mul (Complex.conjCLE.contDiff.contDiffAt.comp z (entry k))
  have den : ContDiffAt ℝ ω (fun a : Fin (n+1) → ℂ => ∑ j, a j * star (a j)) z :=
    ContDiffAt.sum fun j _ => gram j j
  change ContDiffAt ℝ ω (fun a => a i.1 * star (a i.2) / (∑ j, a j * star (a j))) z
  simp_rw [div_eq_mul_inv]
  exact (gram i.1 i.2).mul (den.inv (projPt_denom_ne_zero hz))

theorem chart_analytic (hg : HolLiftInto X s g) :
    AnalyticOnNhd ℝ (fun v => projPt (g v)) s := by
  intro v hv
  have h : AnalyticAt ℝ g v := (hol_analytic hg.1 hg.2.1 v hv).restrictScalars
  exact (projective_analytic (hg.2.2 v hv).1).comp h

end
end RouteEight.TaylorRead

namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric

open OMA.S_wp_hodge_conjecture BertiniGeometry
open scoped ContDiff
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {e : G ≃L[ℝ] E} {X V : Set G} {x : G} {p : G → G}

def minimizes (e : G ≃L[ℝ] E) (X : Set G) (p : G → G) : Prop :=
  ∀ y, p y ∈ X ∧ ∀ z ∈ X, ‖e y - e (p y)‖ ≤ ‖e y - e z‖

lemma minimizes.exists (e : G ≃L[ℝ] E) (co : IsCompact X) (ne : X.Nonempty) :
    ∃ p, minimizes e X p := by
  have h (y : G) : ∃ w ∈ X, ∀ z ∈ X, ‖e y - e w‖ ≤ ‖e y - e z‖ := by
    have c : ContinuousOn (fun z => ‖e y - e z‖) X := by fun_prop
    obtain ⟨w,hw,b⟩ := co.exists_isMinOn ne c
    exact ⟨w,hw,fun z hz => b hz⟩
  choose p hp hmin using h
  exact ⟨p,fun y => ⟨hp y,hmin y⟩⟩

lemma minimizes.fix (h : minimizes e X p) (hx : x ∈ X) : p x = x := by
  have b := (h x).2 x hx
  rw [sub_self,norm_zero] at b
  exact e.injective (sub_eq_zero.mp (norm_le_zero_iff.mp b)).symm

lemma minimizes.limit (h : minimizes e X p) (hx : x ∈ X) : Tendsto p (𝓝 x) (𝓝 x) := by
  have a : Tendsto (fun y => e (p y)) (𝓝 x) (𝓝 (e x)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε pe
    filter_upwards [e.continuous.continuousAt (ball_mem_nhds (e x) (half_pos pe))] with y hy
    have b : dist (e y) (e (p y)) ≤ dist (e y) (e x) := by
      simpa only [dist_eq_norm_sub] using (h y).2 x hx
    have l : dist (e y) (e x) < ε/2 := hy
    refine lt_of_le_of_lt (dist_triangle (e (p y)) (e y) (e x)) ?_
    rw [dist_comm _ (e y)]
    linarith
  simpa [Function.comp_def] using (e.symm.continuous.continuousAt.tendsto.comp a)

lemma minimizes.inChart (h : minimizes e X p) (hx : x ∈ X) (op : IsOpen V) (hv : x ∈ V) :
    Tendsto p (𝓝 x) (𝓝[X ∩ V] x) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨h.limit hx,?_⟩
  filter_upwards [(h.limit hx).eventually (op.eventually_mem hv)] with y hy
  exact ⟨(h y).1,hy⟩

end
end RouteEight.TaylorRead

namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric

open OMA.S_wp_hodge_conjecture BertiniGeometry
open scoped ContDiff RealInnerProductSpace
variable {T E : Type}
    [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : T → E} {u : T} {x : E} {U : Set T} {Y V : Set E}

theorem normalEq_solve (h : AnalyticAt ℝ f u) (inj : Function.Injective (fderiv ℝ f u)) :
    ∃ φ : E → T, AnalyticAt ℝ φ (f u) ∧ φ (f u) = u ∧
      ∀ᶠ z in 𝓝 (f u,u), normalEq f z = 0 → φ z.1 = z.2 := by
  have inv : ((fderiv ℝ (normalEq f) (f u,u)).comp
      (ContinuousLinearMap.inr ℝ E T)).IsInvertible := by
    rw [normalEq_partial h]
    exact gramOp_exists_equiv inj
  have a := normalEq_analytic h (f u)
  have p : (ω : ℕ∞ω) ≠ 0 := by simp
  refine ⟨a.implicitFunction p inv,(a.contDiffAt_implicitFunction p inv).analyticAt,
    a.implicitFunction_apply_self p inv,?_⟩
  filter_upwards [a.eventually_apply_eq_iff_implicitFunction p inv] with z hz
  rw [normalEq_base] at hz
  exact hz.mp

theorem normalEq_branch (op : IsOpen U) (hu : u ∈ U) (h : AnalyticOnNhd ℝ f U)
    (inj : Function.Injective (fderiv ℝ f u)) {W : Type} [TopologicalSpace W] {x₀ : W}
    {y : W → E} {v : W → T} (ty : Tendsto y (𝓝 x₀) (𝓝 (f u)))
    (tv : Tendsto v (𝓝 x₀) (𝓝 u))
    (minim : ∀ᶠ x in 𝓝 x₀, ∀ w ∈ U, ‖y x - f (v x)‖ ≤ ‖y x - f w‖) :
    ∃ φ : E → T, AnalyticAt ℝ φ (f u) ∧ φ (f u) = u ∧
      ∀ᶠ x in 𝓝 x₀, φ (y x) = v x := by
  obtain ⟨φ,an,eq,use⟩ := normalEq_solve (h u hu) inj
  refine ⟨φ,an,eq,?_⟩
  filter_upwards [(ty.prodMk_nhds tv).eventually use,tv.eventually (op.eventually_mem hu),
      minim] with z hz hv m
  refine hz (normalEq_nearest (Y:=f '' U) op hv (h _ hv).differentiableAt
    (fun _ hw => mem_image_of_mem _ hw) ?_)
  rintro _ ⟨w,hw,rfl⟩
  exact m w hw

end
end RouteEight.TaylorRead

namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric

open OMA.S_wp_hodge_conjecture BertiniGeometry
open scoped ContDiff
variable {T E G F : Type}
    [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → G} {u : F} {x : G} {U : Set F} {X V : Set G}
    {e : G ≃L[ℝ] E} {t : F ≃L[ℝ] T} {p : G → G} {b : G → F}

def transportChart (e : G ≃L[ℝ] E) (t : F ≃L[ℝ] T) (f : F → G) (v : T) := e (f (t.symm v))

theorem transportChart.analytic (e : G ≃L[ℝ] E) (t : F ≃L[ℝ] T)
    (h : AnalyticOnNhd ℝ f U) : AnalyticOnNhd ℝ (transportChart e t f) (t.symm ⁻¹' U) := by
  intro v hv
  exact (e.analyticAt _).comp ((h _ hv).comp (t.symm.analyticAt v))

theorem transportChart.immersion (e : G ≃L[ℝ] E) (t : F ≃L[ℝ] T)
    (h : DifferentiableAt ℝ f u) (inj : Function.Injective (fderiv ℝ f u)) :
    Function.Injective (fderiv ℝ (transportChart e t f) (t u)) := by
  have der : HasFDerivAt f (fderiv ℝ f u) (t.symm (t u)) := by
    rw [t.symm_apply_apply]
    exact h.hasFDerivAt
  have a := (e.hasFDerivAt.comp (t.symm (t u)) der).comp (t u) t.symm.hasFDerivAt
  change Function.Injective (fderiv ℝ ((e ∘ f) ∘ t.symm) (t u))
  rw [a.fderiv]
  exact (e.injective.comp inj).comp t.symm.injective

omit [NormedSpace ℝ F] in
theorem minimizes.chartLimit (h : minimizes e X p) (hx : x ∈ X)
    (op : IsOpen V) (hv : x ∈ V) (im : f '' U = X ∩ V) (inv : ∀ v ∈ U, b (f v) = v)
    (cont : ContinuousOn b (X ∩ V)) :
    Tendsto (fun y => b (p y)) (𝓝 x) (𝓝 (b x)) ∧
    ∀ᶠ y in 𝓝 x, b (p y) ∈ U ∧ f (b (p y)) = p y ∧
       ∀ v ∈ U, ‖e y - e (f (b (p y)))‖ ≤ ‖e y - e (f v)‖ := by
  have a := h.inChart hx op hv
  refine ⟨(cont x ⟨hx,hv⟩).tendsto.comp a,?_⟩
  filter_upwards [a.eventually self_mem_nhdsWithin] with y hy
  obtain ⟨w,hw,eq⟩ := (show p y ∈ f '' U from im.symm ▸ hy)
  have ee := (congrArg b eq).symm.trans (inv w hw)
  rw [ee]
  refine ⟨hw,eq,?_⟩
  intro v hv
  rw [eq]
  exact (h y).2 _ (show f v ∈ X ∩ V by rw [← im]; exact mem_image_of_mem f hv).1

end
end RouteEight.TaylorRead

namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric

open OMA.S_wp_hodge_conjecture BertiniGeometry
open scoped ContDiff
variable {T E G F : Type}
    [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → G} {u : F} {x : G} {U : Set F} {X V : Set G}
    {e : G ≃L[ℝ] E} {t : F ≃L[ℝ] T} {p : G → G} {b : G → F}

theorem minimizes.implicitChart (t : F ≃L[ℝ] T)
    (h : minimizes e X p) (op : IsOpen V) (hu : u ∈ U) (ou : IsOpen U)
    (im : f '' U = X ∩ V) (inv : ∀ v ∈ U, b (f v) = v)
    (cont : ContinuousOn b (X ∩ V)) (af : AnalyticOnNhd ℝ f U)
    (inj : Function.Injective (fderiv ℝ f u)) :
    ∃ ψ : G → F, AnalyticAt ℝ ψ (f u) ∧ ψ (f u) = u ∧
      p =ᶠ[𝓝 (f u)] f ∘ ψ := by
  have hx : f u ∈ X ∩ V := by rw [← im]; exact mem_image_of_mem _ hu
  obtain ⟨lim,close⟩ := h.chartLimit hx.1 op hx.2 im inv cont
  rw [inv u hu] at lim
  let z := transportChart e t f
  have a : z (t u) = e (f u) := by simp [z,transportChart]
  have ty : Tendsto e (𝓝 (f u)) (𝓝 (z (t u))) := by
    rw [a]
    exact e.continuous.continuousAt.tendsto
  have tv : Tendsto (fun y => t (b (p y))) (𝓝 (f u)) (𝓝 (t u)) :=
    t.continuous.continuousAt.tendsto.comp lim
  have htu : t u ∈ t.symm ⁻¹' U := by simpa using hu
  have m : ∀ᶠ y in 𝓝 (f u), ∀ w ∈ t.symm ⁻¹' U,
      ‖e y - z (t (b (p y)))‖ ≤ ‖e y - z w‖ := by
    filter_upwards [close] with y hy
    intro w hw
    simpa only [z,transportChart,t.symm_apply_apply] using hy.2.2 (t.symm w) hw
  obtain ⟨φ,an,eq,loc⟩ := normalEq_branch (ou.preimage t.symm.continuous) htu
    (transportChart.analytic e t af)
    (transportChart.immersion e t (af u hu).differentiableAt inj) ty tv m
  change transportChart e t f (t u) = e (f u) at a
  rw [a] at an eq
  refine ⟨fun y => t.symm (φ (e y)),(t.symm.analyticAt _).comp (an.comp (e.analyticAt _)),?_,?_⟩
  · exact (congrArg t.symm eq).trans (t.symm_apply_apply _)
  filter_upwards [close,loc] with y hy l
  simp only [Function.comp_apply,l,t.symm_apply_apply]
  exact hy.2.1.symm

end
end RouteEight.TaylorRead

namespace RouteEight.TaylorRead
noncomputable section
open scoped Classical Topology NNReal
open Set Filter Metric

open OMA.S_wp_hodge_conjecture BertiniGeometry
open scoped ContDiff
variable {n d : ℕ} {s : Set (HChartSpace d)} {X : Set (HSpace n)}
    {g : HChartSpace d → (Fin (n+1) → ℂ)} {x : HSpace n} {u : HChartSpace d}

variable {p : HSpace n → HSpace n} {m : ℕ} {α : AmbientForm (HSpace n) m}

def localFactor (X : Set (HSpace n)) (d : ℕ) (p : HSpace n → HSpace n) (x : HSpace n) : Prop :=
  ∃ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n+1) → ℂ))
    (ψ : HSpace n → HChartSpace d), HolLiftInto X U g ∧ ψ x ∈ U ∧ AnalyticAt ℝ ψ x ∧
      p =ᶠ[𝓝 x] (fun z => projPt (g z)) ∘ ψ

lemma localFactor.openness (X : Set (HSpace n)) (d : ℕ) (p : HSpace n → HSpace n) :
    IsOpen {x | localFactor X d p x} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro x ⟨U,g,ψ,hg,hx,hψ,eq⟩
  filter_upwards [hψ.eventually_analyticAt,hψ.continuousAt.eventually (hg.1.eventually_mem hx),
    eq.eventuallyEq_nhds] with y ha hy he
  exact ⟨U,g,ψ,hg,hy,ha,he⟩

lemma localFactor.analytic (h : localFactor X d p x) : AnalyticAt ℝ p x := by
  obtain ⟨U,g,ψ,hg,hx,hψ,eq⟩ := h
  exact ((chart_analytic hg _ hx).comp hψ).congr eq.symm

lemma localFactor.maps (h : localFactor X d p x) : p x ∈ X := by
  obtain ⟨U,g,ψ,hg,hx,hψ,eq⟩ := h
  rw [eq.self_of_nhds]
  exact (hg.2.2 _ hx).2

theorem minimizes.localFactor (sm : SmoothProj n d X) (h : minimizes (toEucl n) X p)
    (hx : x ∈ X) : localFactor X d p x := by
  obtain ⟨U,V,g,b,hg,op,xv,im,c,inv,inj⟩ := sm.2.2 x hx
  obtain ⟨u,hu,e⟩ := (show x ∈ (fun z => projPt (g z)) '' U by rw [im]; exact ⟨hx,xv⟩)
  obtain ⟨ψ,a,w,eq⟩ := h.implicitChart (toChartEucl d) op hu hg.1 im inv c
    (chart_analytic hg) (inj u hu)
  change projPt (g u) = x at e
  subst x
  exact ⟨U,g,ψ,hg,w.symm ▸ hu,a,eq⟩

end
end RouteEight.TaylorRead

/-! ## BertiniMorse -/

namespace RouteEight.Nets
noncomputable section
open Set

variable {j : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev Param (d : ℕ) := Fin d → ℝ

def cover (j : ℕ) (Y : Set E) (K : ℕ) : Prop :=
  ∀ b : ℕ, 0 < b → ∃ T : Finset E, T.card ≤ K*b^j ∧
    ∀ x ∈ Y, ∃ y ∈ T, dist x y ≤ (b:ℝ)⁻¹

lemma floor_cell {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (N : ℕ) (hn : 0 < N) :
    ∃ i : Fin (N+1), (i.val:ℝ) / N ∈ Set.Icc (0:ℝ) 1 ∧
        dist x ((i.val:ℝ)/N) ≤ (N:ℝ)⁻¹ := by
  let a := ⌊x*N⌋₊
  have np : 0 < (N:ℝ) := by exact_mod_cast hn
  have up : x*N ≤ (N:ℝ) := mul_le_of_le_one_left np.le hx.2
  have le : a ≤ N := Nat.floor_le_of_le up
  have lo : (a:ℝ) ≤ x*N := Nat.floor_le (mul_nonneg hx.1 np.le)
  have below := (div_le_iff₀ np).mpr lo
  refine ⟨⟨a,Nat.lt_succ_of_le le⟩,⟨div_nonneg (Nat.cast_nonneg _) np.le,
    below.trans hx.2⟩,?_⟩
  change dist x ((a:ℝ)/N) ≤ _
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr below),← one_div,
    sub_le_iff_le_add,← add_div,le_div_iff₀ np]
  rw [add_comm]
  exact (Nat.lt_floor_add_one (x*N)).le

lemma cube_net (j N : ℕ) (hn : 0 < N) :
    ∃ A : Finset (Param j), A.card ≤ (N+1)^j ∧
      ∀ x ∈ Set.Icc (0:Param j) 1, ∃ y ∈ A, y ∈ Set.Icc (0:Param j) 1 ∧
          dist x y ≤ (N:ℝ)⁻¹ := by
  classical
  let F : (Fin j → Fin (N+1)) → Param j :=
    fun i l => ((i l).val:ℝ) / N
  refine ⟨Finset.univ.image F,Finset.card_image_le.trans ?_,?_⟩
  · simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,le_refl]
  · intro x hx
    choose i hi hd using (fun l => floor_cell (x := x l) ⟨hx.1 l,hx.2 l⟩ N hn)
    exact ⟨F i, Finset.mem_image_of_mem F (Finset.mem_univ i),
      ⟨fun l => (hi l).1, fun l => (hi l).2⟩,
      (dist_pi_le_iff (inv_nonneg.mpr (Nat.cast_nonneg _))).mpr hd⟩

lemma smooth_cover (g : Param j → E) (hg : ContDiff ℝ 1 g) :
    ∃ K, cover j (g '' Set.Icc (0:Param j) 1) K := by
  classical
  let D := Icc (0:Param j) 1
  have compact : IsCompact D := isCompact_Icc
  have cv : Convex ℝ D := convex_Icc _ _
  obtain ⟨M,hM⟩ := compact.exists_bound_of_continuousOn
    (hg.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨K,hK⟩ := exists_nat_gt (max 0 M)
  have kp : 0 < (K:ℝ) := (le_max_left _ _).trans_lt hK
  have kn : 0 < K := by exact_mod_cast kp
  have bnd (x) (hx : x ∈ D) : ‖fderiv ℝ g x‖ ≤ (K : ℝ) :=
    (hM x hx).trans ((le_max_right _ _).trans hK.le)
  refine ⟨(K+1)^j,?_⟩
  intro b hb
  obtain ⟨A,hA,hd⟩ := cube_net j (K*b) (Nat.mul_pos kn hb)
  refine ⟨A.image g,?_,?_⟩
  · apply Finset.card_image_le.trans
    apply hA.trans
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by rw [Nat.add_mul,one_mul]; exact Nat.add_le_add_left hb _) _
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,dy,xy⟩ := hd x hx
    refine ⟨g y,Finset.mem_image_of_mem g hy,?_⟩
    have e := cv.norm_image_sub_le_of_norm_fderiv_le
      (fun u _ => (hg.differentiable one_ne_zero) u) bnd dy hx
    rw [← dist_eq_norm,← dist_eq_norm] at e
    refine e.trans ((mul_le_mul_of_nonneg_left xy kp.le).trans ?_)
    rw [Nat.cast_mul,mul_inv,← mul_assoc,mul_inv_cancel₀ kp.ne',one_mul]

end
end RouteEight.Nets
namespace RouteEight.Mask
open Set
variable {E : Type} [NormedAddCommGroup E] {j C : ℕ}
lemma product_cover {F : Type} [NormedAddCommGroup F] {X : Set E} {W : Set F} {D b : ℕ}
    (hx : Nets.cover j X C) (hw : Nets.cover b W D) :
    Nets.cover (j+b) (X ×ˢ W) (C*D) := by
  classical
  intro s pos
  obtain ⟨T,t,xt⟩ := hx s pos
  obtain ⟨A,a,wa⟩ := hw s pos
  refine ⟨T ×ˢ A,?_,?_⟩
  · rw [Finset.card_product,pow_add,mul_mul_mul_comm]
    exact Nat.mul_le_mul t a
  intro x h
  obtain ⟨y,hy,cy⟩ := xt x.1 h.1
  obtain ⟨z,hz,cz⟩ := wa x.2 h.2
  exact ⟨(y,z),Finset.mem_product.mpr ⟨hy,hz⟩,by rw [Prod.dist_eq]; exact max_le cy cz⟩

end RouteEight.Mask

namespace RouteEight.Nets
noncomputable section
open scoped ENNReal NNReal
open MeasureTheory MeasureTheory.Measure Set Metric Filter Topology
variable {E : Type} [NormedAddCommGroup E] {C : Set E} {j K : ℕ}

lemma cancellation (K j : ℕ) {b : ℕ} (hb : 0 < b) :
    (↑(K * b ^ j) : ℝ≥0∞) * (ENNReal.ofReal (2 * (b:ℝ)⁻¹)) ^ j =
      ENNReal.ofReal ((K:ℝ) * 2 ^ j) := by
  have hb' : (b:ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Nat.cast_mul,Nat.cast_pow,mul_assoc,← mul_pow,mul_left_comm,mul_inv_cancel₀ hb',mul_one]

/-- The actual finite net bound in the point-cloud proofs implies finite
Hausdorff measure at the stated dimension, including dimension zero. -/
theorem dimension (h : cover j C K) : dimH C ≤ (j:ℝ≥0∞) := by
  classical
  borelize E
  choose A cnt approx using (fun n : ℕ => h (n+1) (Nat.succ_pos n))
  let r : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (2 * (↑(n+1):ℝ)⁻¹)
  let t : (n : ℕ) → ↥(A n) → Set E := fun n a => closedBall a.val (↑(n+1):ℝ)⁻¹
  have hr : Tendsto r atTop (𝓝 0) := by
    have lim := ENNReal.tendsto_ofReal
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul 2)
    simpa only [r,one_div,Nat.cast_add,Nat.cast_one,mul_zero,ENNReal.ofReal_zero] using lim
  have ht (n : ℕ) (a : ↥(A n)) : ediam (t n a) ≤ r n := by
    apply ediam_le_of_forall_dist_le
    intro x hx y hy
    rw [two_mul]
    exact (dist_triangle_right x y a.val).trans
      (add_le_add (mem_closedBall.mp hx) (mem_closedBall.mp hy))
  have hc (n : ℕ) : C ⊆ ⋃ a, t n a := by
    intro x hx
    obtain ⟨a,ha,close⟩ := approx n x hx
    exact mem_iUnion.mpr ⟨⟨a,ha⟩,mem_closedBall.mpr close⟩
  have bd (n : ℕ) :
      (∑ i, ediam (t n i) ^ (j:ℝ)) ≤ ENNReal.ofReal ((K:ℝ)*2^j) := by
    calc
      _ ≤ ∑ _i : ↥(A n), r n ^ j := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [ENNReal.rpow_natCast]
        exact pow_le_pow_left' (ht n i) _
      _ = (↑(A n).card:ℝ≥0∞) * r n ^ j := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
      _ ≤ (↑(K*(n+1)^j):ℝ≥0∞) * r n ^ j :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cnt n)) bot_le
      _ = _ := cancellation _ _ (Nat.succ_pos _)
  rw [← ENNReal.coe_natCast]
  apply dimH_le_of_hausdorffMeasure_ne_top
  rw [NNReal.coe_natCast]
  have estimate := hausdorffMeasure_le_liminf_sum (j:ℝ) C r hr t
    (Eventually.of_forall ht) (Eventually.of_forall hc)
  have limit := liminf_le_liminf (f:=atTop) (Eventually.of_forall bd)
  rw [liminf_const] at limit
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (estimate.trans limit)

end
end RouteEight.Nets

namespace RouteEight.Nets
noncomputable section
open scoped ENNReal
open Set Module OMA.S_wp_hodge_conjecture
variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {C : Set E} {j K : ℕ}

lemma parameter_cover (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] :
    ∃ D : ℕ → Set F, univ = ⋃ b, D b ∧ ∀ b, ∃ K, cover (finrank ℝ F) (D b) K := by
  let m := finrank ℝ F
  let e : F ≃L[ℝ] Param m := ContinuousLinearEquiv.ofFinrankEq (finrank_fin_fun ℝ).symm
  let f : ℕ → Param m → F := fun b u => e.symm (fun i => 2*(b:ℝ)*u i - b)
  refine ⟨fun b => f b '' Icc 0 1,?_,?_⟩
  · symm
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨b,hb⟩ := exists_nat_gt ‖e y‖
    have bp : (0:ℝ) < b := (norm_nonneg _).trans_lt hb
    let u := fun i => (e y i + (b:ℝ))/(2*b)
    have lowup (i) := abs_lt.mp (show |e y i| < (b:ℝ) by
      simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (e y) i).trans_lt hb)
    refine Set.mem_iUnion.mpr ⟨b,u,⟨?_,?_⟩,?_⟩
    · intro i
      exact div_nonneg (by linarith [(lowup i).1]) (by positivity)
    · intro i
      exact (div_le_iff₀ (by positivity : (0:ℝ) < 2*b)).mpr (by
        change e y i + (b:ℝ) ≤ 1 * _
        linarith [(lowup i).2])
    · have sides : (fun i => 2*(b:ℝ)*u i - b) = e y := by
        funext i
        unfold u
        rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)*b ≠ 0),add_sub_cancel_right]
      unfold f
      rw [sides,e.symm_apply_apply]
  · intro b
    apply smooth_cover
    unfold f
    exact e.symm.contDiff.comp (by apply contDiff_pi.mpr; intro i; fun_prop)

/-- Simultaneous avoidance is available even if the compactum is
not given by smooth parametrizations. -/
theorem family_dimension (h : cover j C K) {f : E × F → G} (sm : ContDiff ℝ 1 f) :
    dimH (f '' (C ×ˢ univ)) ≤ (↑(j+finrank ℝ F):ℝ≥0∞) := by
  apply (sm.contDiffOn.dimH_image_le convex_univ (subset_univ _)).trans
  obtain ⟨D,eq,cov⟩ := parameter_cover F
  rw [eq,Set.prod_iUnion,dimH_iUnion]
  apply iSup_le
  intro b
  obtain ⟨L,hL⟩ := cov b
  exact dimension (RouteEight.Mask.product_cover h hL)

end
end RouteEight.Nets

namespace RouteEight.Nets
noncomputable section
open scoped Classical ENNReal
open Set Module Filter Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {j k a : ℕ} {X : Set E} {Y : Set F}

/-- Covered by countably many pieces with controlled covering numbers.
The constants are allowed to depend on the piece. -/
def Thin (j : ℕ) (X : Set E) :=
  ∃ (I : Type) (_ : Countable I) (U : I → Set E),
    X ⊆ ⋃ i, U i ∧ ∀ i, ∃ K, cover j (U i) K

theorem cover.thin (c : cover j X a) : Thin j X :=
  ⟨Unit,inferInstance,fun _ => X,fun _ hx => mem_iUnion.mpr ⟨(),hx⟩,fun _ => ⟨a,c⟩⟩

theorem Thin.mono (h : Thin j X) {Z : Set E} (sub : Z ⊆ X) : Thin j Z := by
  obtain ⟨I,ci,U,hU,t⟩ := h
  exact ⟨I,ci,U,sub.trans hU,t⟩

theorem Thin.increase (h : Thin j X) (le : j ≤ k) : Thin k X := by
  obtain ⟨I,ci,U,hU,t⟩ := h
  refine ⟨I,ci,U,hU,?_⟩
  intro i
  obtain ⟨K,c⟩ := t i
  refine ⟨K,?_⟩
  intro b hb
  obtain ⟨S,hs,d⟩ := c b hb
  exact ⟨S,hs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb le)),d⟩

theorem thin_union {I : Type} [Countable I] (U : I → Set E) (h : ∀ i, Thin j (U i)) :
    Thin j (⋃ i, U i) := by
  choose A ca V sub cov using h
  let _ : ∀ i, Countable (A i) := ca
  refine ⟨Sigma A,inferInstance,fun u => V u.1 u.2,?_,fun u => cov u.1 u.2⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨a,ha⟩ := mem_iUnion.mp (sub i hi)
  exact mem_iUnion.mpr ⟨⟨i,a⟩,ha⟩

theorem Thin.product (h : Thin j X) (g : Thin k Y) : Thin (j+k) (X ×ˢ Y) := by
  obtain ⟨I,ci,U,hU,t⟩ := h
  obtain ⟨L,cl,V,hV,p⟩ := g
  refine ⟨I × L,inferInstance,fun u => U u.1 ×ˢ V u.2,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hU hx.1)
    obtain ⟨l,hl⟩ := mem_iUnion.mp (hV hx.2)
    exact mem_iUnion.mpr ⟨(i,l),hi,hl⟩
  intro u
  obtain ⟨b,hb⟩ := t u.1
  obtain ⟨c,hc⟩ := p u.2
  exact ⟨b*c,Mask.product_cover hb hc⟩

theorem Thin.dim (h : Thin j X) : dimH X ≤ (j:ℝ≥0∞) := by
  obtain ⟨I,ci,U,hU,t⟩ := h
  apply (dimH_mono hU).trans
  rw [dimH_iUnion]
  apply iSup_le
  intro i
  obtain ⟨K,c⟩ := t i
  exact dimension c

theorem thin_space (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Thin (finrank ℝ E) (univ : Set E) := by
  obtain ⟨U,eq,c⟩ := parameter_cover E
  exact ⟨ℕ,inferInstance,U,eq.le,c⟩

end
end RouteEight.Nets

namespace RouteEight.Nets
noncomputable section
open scoped Classical
open Set Filter Topology
variable {E F U : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {j k a : ℕ} {S : Set U} {X : Set E} {f : U → E} {g : U → F}
    {L : ℝ}

lemma cover.transport (cov : cover j (f '' S) a)
    (l : 0 ≤ L) (t : ∀ x ∈ S, ∀ y ∈ S, dist (g x) (g y) ≤ L * dist (f x) (f y)) :
    ∃ K, cover j (g '' S) K := by
  obtain ⟨M,hM⟩ := exists_nat_gt (2*L)
  have pm : 0 < (M:ℝ) := by linarith
  have pm' : 0 < M := Nat.cast_pos.mp pm
  refine ⟨a * M^j,?_⟩
  intro b pb
  obtain ⟨T,card,near⟩ := cov (M*b) (Nat.mul_pos pm' pb)
  let r := ((M*b:ℕ):ℝ)⁻¹
  let P := fun y x => x ∈ S ∧ dist (f x) y ≤ r
  let h := fun y => if e : ∃ x, P y x then g (Classical.choose e) else 0
  refine ⟨T.image h,Finset.card_image_le.trans (card.trans ?_),?_⟩
  · rw [mul_pow,mul_assoc]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,dy⟩ := near (f x) (mem_image_of_mem _ hx)
  have e : ∃ z, P y z := ⟨x,hx,dy⟩
  obtain ⟨hz,dz⟩ := Classical.choose_spec e
  refine ⟨h y,Finset.mem_image_of_mem _ hy,?_⟩
  rw [show h y = g (Classical.choose e) from dif_pos e]
  apply le_trans (t _ hx _ hz)
  have d := (dist_triangle_right (f x) (f (Classical.choose e)) y).trans (add_le_add dy dz)
  apply le_trans (mul_le_mul_of_nonneg_left d l)
  change L * (r + r) ≤ (b:ℝ)⁻¹
  calc
    _ = (2*L)*r := by ring
    _ ≤ (M:ℝ)*r := mul_le_mul_of_nonneg_right hM.le (by unfold r; positivity)
    _ = _ := by unfold r; rw [Nat.cast_mul,mul_inv]; field_simp

theorem Thin.transport (cov : Thin j (f '' S))
    (l : 0 ≤ L) (t : ∀ x ∈ S, ∀ y ∈ S, dist (g x) (g y) ≤ L * dist (f x) (f y)) :
    Thin j (g '' S) := by
  obtain ⟨I,ci,V,sub,c⟩ := cov
  let D := fun i => S ∩ f ⁻¹' V i
  refine ⟨I,ci,fun i => g '' D i,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (sub (mem_image_of_mem _ hx))
    exact mem_iUnion.mpr ⟨i,x,⟨hx,hi⟩,rfl⟩
  intro i
  obtain ⟨K,hK⟩ := c i
  have sm : cover j (f '' D i) K := by
    intro b pb
    obtain ⟨T,hT,near⟩ := hK b pb
    exact ⟨T,hT,fun _ ⟨x,hx,eq⟩ => eq ▸ near _ hx.2⟩
  exact sm.transport l (fun x hx y hy => t _ hx.1 _ hy.1)

lemma thin_local_image {f : E → F} [SecondCountableTopology E]
    (loc : ∀ x ∈ X, ∃ V ∈ 𝓝 x, Thin j (f '' (X ∩ V))) : Thin j (f '' X) := by
  choose V hV t using fun x : X => loc x x.property
  have sub : X ⊆ ⋃ u : X, interior (V u) := fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr (hV ⟨x,hx⟩)⟩
  obtain ⟨T,ct,cover⟩ := (HereditarilyLindelofSpace.isLindelof X).elim_countable_subcover
    _ (fun _ => isOpen_interior) sub
  let _ := ct.to_subtype
  apply (thin_union (fun u : T => f '' (X ∩ V u.val)) (fun u => t u.val)).mono
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨u,hu,h⟩ := mem_iUnion₂.mp (cover hx)
  exact mem_iUnion.mpr ⟨⟨u,hu⟩,x,⟨hx,interior_subset h⟩,rfl⟩

lemma thin_local [SecondCountableTopology E]
    (loc : ∀ x ∈ X, ∃ V ∈ 𝓝 x, Thin j (X ∩ V)) : Thin j X := by
  simpa only [image_id] using thin_local_image (f:=id) (j:=j) (X:=X) (by simpa only [image_id])

end
end RouteEight.Nets

namespace RouteEight.Nets
noncomputable section
open scoped Classical NNReal
open Set Filter Topology
variable {𝕂 E F : Type} [RCLike 𝕂] [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace 𝕂 E] [NormedSpace 𝕂 F]
    {j k : ℕ} {X : Set E} {Y : Set F} {f : E → F}

omit [RCLike 𝕂] [NormedSpace 𝕂 E] [NormedSpace 𝕂 F] in
lemma Thin.image {L : ℝ≥0} (h : Thin j X) (t : LipschitzOnWith L f X) : Thin j (f '' X) := by
  have hi : Thin j (id '' X) := by simpa using h
  exact hi.transport L.coe_nonneg t.dist_le_mul

theorem Thin.smooth [SecondCountableTopology E] (h : Thin j X)
    (t : ∀ x ∈ X, ContDiffAt 𝕂 1 f x) : Thin j (f '' X) := by
  apply thin_local_image
  intro x hx
  obtain ⟨L,V,hV,l⟩ := (t x hx).exists_lipschitzOnWith
  exact ⟨V,hV,(h.mono inter_subset_left).image (l.mono inter_subset_right)⟩

theorem local_lower [FiniteDimensional 𝕂 E] {g : E → E} {x : E}
    (d : ContDiffAt 𝕂 1 g x) (inj : Function.Injective (fderiv 𝕂 g x)) :
    ∃ V ∈ 𝓝 x, ∃ L : ℝ, 0 ≤ L ∧ ∀ y ∈ V, ∀ z ∈ V, dist y z ≤ L * dist (g y) (g z) := by
  let A : E ≃L[𝕂] E :=
    (LinearEquiv.ofInjectiveEndo (fderiv 𝕂 g x).toLinearMap inj).toContinuousLinearEquiv
  have h : HasStrictFDerivAt g (A : E →L[𝕂] E) x := d.hasStrictFDerivAt one_ne_zero
  rcases subsingleton_or_nontrivial E with sub|nontriv
  · exact ⟨univ,univ_mem,0,le_rfl,fun y _ z _ => by rw [sub.elim y z,dist_self,zero_mul]⟩
  obtain ⟨c,pc,le⟩ := exists_between (inv_pos.mpr A.nnnorm_symm_pos)
  obtain ⟨V,hV,a⟩ := h.approximates_deriv_on_nhds (Or.inr pc)
  let K : ℝ≥0 := (‖(A.symm : E →L[𝕂] E)‖₊⁻¹ - c)⁻¹
  have t : AntilipschitzWith K (V.domRestrict g) := a.antilipschitz (Or.inr le)
  exact ⟨V,hV,K,K.coe_nonneg,fun y hy z hz => t.le_mul_dist ⟨y,hy⟩ ⟨z,hz⟩⟩

theorem Thin.pull [FiniteDimensional 𝕂 E] [SecondCountableTopology E] {g : E → E}
    (h : Thin j (g '' X)) (reg : ∀ x ∈ X,
      ContDiffAt 𝕂 1 g x ∧ Function.Injective (fderiv 𝕂 g x)) : Thin j X := by
  apply thin_local
  intro x hx
  obtain ⟨V,hV,L,p,t⟩ := local_lower (reg x hx).1 (reg x hx).2
  have sub : Thin j (g '' (X ∩ V)) := h.mono (image_mono inter_subset_left)
  refine ⟨V,hV,?_⟩
  simpa only [image_id] using sub.transport (g:=id) p (fun y hy z hz => t y hy.2 z hz.2)

end
end RouteEight.Nets

namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}

open MeasureTheory

theorem regular_values (h : ContDiff ℝ 1 g) (pr : 0 < r) :
    ∃ a ∈ ball (0:E) r, ∀ x, g x = a → Function.Injective (fderiv ℝ g x) := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  let C := {x | (fderiv ℝ g x).det = 0}
  have zero : μ (g '' C) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (f':=fderiv ℝ g) μ
      (fun x _ => (h.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt) (fun _ e => e)
  have ne : ¬ ball (0:E) r ⊆ g '' C := fun sub =>
    (measure_ball_pos μ 0 pr).not_ge ((measure_mono sub).trans_eq zero)
  obtain ⟨a,ha,out⟩ := not_subset.mp ne
  refine ⟨a,ha,?_⟩
  intro x hx
  by_contra bad
  refine out ⟨x,?_,hx⟩
  change (fderiv ℝ g x).toLinearMap.det = 0
  exact LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
    (fun e => bad (LinearMap.ker_eq_bot.mp e))

theorem finite_regular (h : ContDiff ℝ 1 g)
    (reg : ∀ x, g x = a → Function.Injective (fderiv ℝ g x)) (ck : IsCompact K) :
    (K ∩ {x | g x = a}).Finite := by
  refine (ck.inter_right (isClosed_eq h.continuous continuous_const)).finite ?_
  refine isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_
  intro x hx
  obtain ⟨V,hV,L,_,li⟩ := RouteEight.Nets.local_lower h.contDiffAt (reg x hx.2)
  refine ⟨interior V,isOpen_interior,Subset.antisymm ?_ (singleton_subset_iff.mpr
    ⟨mem_interior_iff_mem_nhds.mpr hV,hx⟩)⟩
  rintro y ⟨hy,_,eq⟩
  have w := li y (interior_subset hy) x (mem_of_mem_nhds hV)
  rw [eq,show g x = a from hx.2,dist_self,mul_zero] at w
  exact dist_eq_zero.mp (le_antisymm w dist_nonneg)

end
end RouteEight.Morse

namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}

open InnerProductSpace

def rise (f : E → ℝ) (x : E) : E :=
  (toDual ℝ E).symm (fderiv ℝ f x)

lemma rise_pair (f : E → ℝ) (x v : E) :
    ⟪rise f x,v⟫ = fderiv ℝ f x v :=
  toDual_symm_apply

lemma rise_diff (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (rise f) := by
  let T : (E →L[ℝ] ℝ) →L[ℝ] E := (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have d : ContDiff ℝ ∞ (fderiv ℝ f) := h.fderiv_right (by simp)
  exact T.contDiff.comp d

lemma rise_hessian (h : ContDiff ℝ ∞ f) (x v w : E) :
    ⟪fderiv ℝ (rise f) x v,w⟫ = fderiv ℝ (fderiv ℝ f) x v w := by
  let T : (E →L[ℝ] ℝ) →L[ℝ] E := (toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have d : ContDiff ℝ ∞ (fderiv ℝ f) := h.fderiv_right (by simp)
  change ⟪fderiv ℝ (T ∘ fderiv ℝ f) x v,w⟫ = _
  rw [fderiv_comp x T.differentiableAt (d.differentiable (by simp) x),
    T.fderiv,ContinuousLinearMap.comp_apply]
  exact toDual_symm_apply

lemma rise_symm (h : ContDiff ℝ ∞ f) (x v w : E) :
    ⟪fderiv ℝ (rise f) x v,w⟫ = ⟪v,fderiv ℝ (rise f) x w⟫ := by
  rw [real_inner_comm (fderiv ℝ (rise f) x w) v,rise_hessian h,rise_hessian h]
  exact h.contDiffAt.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top) _ _

lemma rise_support (hc : HasCompactSupport f) : HasCompactSupport (rise f) :=
  (hc.fderiv ℝ).comp_left (toDual ℝ E).symm.map_zero

lemma rise_bound (h : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ b > (0:ℝ), ∀ x, ‖fderiv ℝ (rise f) x‖ ≤ b := by
  have compact : IsCompact (tsupport (rise f)) := rise_support hc
  obtain ⟨B,bB⟩ := compact.exists_bound_of_continuousOn
    ((rise_diff h).continuous_fderiv (by simp)).continuousOn
  refine ⟨max B 1,lt_of_lt_of_le one_pos (le_max_right _ _),?_⟩
  intro x
  by_cases hit : x ∈ tsupport (rise f)
  · exact (bB x hit).trans (le_max_left _ _)
  rw [fderiv_of_notMem_tsupport ℝ hit,norm_zero]
  exact zero_le_one.trans (le_max_right _ _)

end
end RouteEight.Morse

namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}

def height (f : E → ℝ) (a x : E) := f x - ⟪a,x⟫

def step (f : E → ℝ) (a : E) (t : ℝ) (x : E) : E := x + t • (rise f x - a)

def curvature (f : E → ℝ) (b : ℝ) : Prop := 0 < b ∧ ∀ x, ‖fderiv ℝ (rise f) x‖ ≤ b

lemma curvature.lip (h : ContDiff ℝ ∞ f) (hb : curvature f b) (x y : E) :
    ‖rise f y - rise f x‖ ≤ b * ‖y-x‖ :=
  (convex_univ (𝕜:=ℝ) (E:=E)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (rise_diff h).differentiable (by simp) z)
    (fun z _ => hb.2 z) (mem_univ x) (mem_univ y)

lemma curvature.residual (h : ContDiff ℝ ∞ f) (hb : curvature f b) (x y : E) :
    |f y - f x - ⟪rise f x,y-x⟫| ≤ b * ‖y-x‖ ^ 2 := by
  have est (z : E) (hz : z ∈ closedBall x ‖y-x‖) :
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ b * ‖y-x‖ := by
    have eq (v : E) : fderiv ℝ f v = innerSL ℝ (rise f v) := by
      ext w
      exact (rise_pair f v w).symm
    rw [eq z,eq x,← map_sub,innerSL_apply_norm]
    rw [mem_closedBall,dist_eq_norm] at hz
    exact (hb.lip h _ _).trans (mul_le_mul_of_nonneg_left hz hb.1.le)
  rw [rise_pair,← Real.norm_eq_abs,pow_two,← mul_assoc]
  exact (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => h.differentiable (by simp) z) est (mem_closedBall_self (norm_nonneg _))
    (mem_closedBall.mpr (dist_eq_norm _ _).le)

theorem ascent (h : ContDiff ℝ ∞ f) (hb : curvature f b) (nt : 0 ≤ t)
    (st : b*t ≤ 1/2) (a x : E) :
    height f a x + t/2 * ‖rise f x - a‖^2 ≤ height f a (step f a t x) := by
  let y := step f a t x
  have eq : y-x = t • (rise f x - a) := add_sub_cancel_left _ _
  have low := (abs_le.mp (hb.residual h x y)).1
  rw [eq,real_inner_smul_right,norm_smul,Real.norm_of_nonneg nt] at low
  have e : ⟪a,y⟫ - ⟪a,x⟫ = t * ⟪a,rise f x-a⟫ := by
    rw [← inner_sub_right,eq,real_inner_smul_right]
  have taylor : t * (⟪rise f x,rise f x-a⟫ - ⟪a,rise f x-a⟫) =
      t * ‖rise f x-a‖^2 := by rw [← inner_sub_left,real_inner_self_eq_norm_sq]
  change (f x - ⟪a,x⟫) + _ ≤ f y - ⟪a,y⟫
  nlinarith only [low,e,taylor,mul_le_mul_of_nonneg_right st
    (mul_nonneg nt (sq_nonneg ‖rise f x-a‖))]

end
end RouteEight.Morse

namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}

variable {H : E →L[ℝ] E} {P : Submodule ℝ E}

open RouteEight.Nets

def quad (H : E →L[ℝ] E) (v : E) : ℝ := ⟪H v,v⟫

def expanding (d : ℕ) (H : E →L[ℝ] E) : Prop :=
  ∃ P : Submodule ℝ E, d ≤ finrank ℝ P ∧ ∀ v ∈ P, v ≠ 0 → 0 < quad H v

omit [FiniteDimensional ℝ E] in
lemma quad_smul (H : E →L[ℝ] E) (c : ℝ) (v : E) :
    quad H (c • v) = c^2 * quad H v := by
  simp only [quad,map_smul,real_inner_smul_left,real_inner_smul_right,pow_two,mul_assoc]

omit [FiniteDimensional ℝ E] in
lemma quad_cont (H : E →L[ℝ] E) : Continuous (quad H) :=
  H.continuous.inner continuous_id

lemma cone_bound (hp : ∀ v ∈ P, v ≠ 0 → 0 < quad H v) :
    ∃ b > (0:ℝ), ∀ v : E, quad H v ≤ 0 → b * ‖v‖ ≤ ‖Pᗮ.orthogonalProjectionOnto v‖ := by
  let T := Pᗮ.orthogonalProjectionOnto
  let S := sphere (0:E) 1 ∩ {v | quad H v ≤ 0}
  have ck : IsCompact S := (isCompact_sphere _ _).inter_right
    (isClosed_le (quad_cont H) continuous_const)
  have small : ∃ b > (0:ℝ), ∀ v ∈ S, b ≤ ‖T v‖ := by
    by_cases h : S.Nonempty
    · obtain ⟨x,hx,lo⟩ := ck.exists_isMinOn h T.continuous.norm.continuousOn
      refine ⟨‖T x‖,norm_pos_iff.mpr ?_,fun _ hv => lo hv⟩
      intro eq
      have hit : x ∈ P := by
        rw [← P.orthogonal_orthogonal]
        exact Submodule.orthogonalProjectionOnto_eq_zero_iff.mp eq
      have ne : x ≠ 0 := by
        have sx := hx.1
        intro e
        simp [e] at sx
      exact (hp x hit ne).not_ge hx.2
    exact ⟨1,one_pos,fun v hv => (h ⟨v,hv⟩).elim⟩
  obtain ⟨b,pb,sub⟩ := small
  refine ⟨b,pb,?_⟩
  intro v hv
  by_cases ne : v = 0
  · simp [ne]
  have hit : ‖v‖⁻¹ • v ∈ S := by
    refine ⟨?_,?_⟩
    · rw [mem_sphere,dist_zero_right]
      exact norm_smul_inv_norm (𝕜:=ℝ) ne
    change quad H _ ≤ 0
    rw [quad_smul]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hv
  have h := sub _ hit
  rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_eq_div] at h
  exact (le_div_iff₀ (norm_pos_iff.mpr ne)).mp h

theorem expanding.thin (h : expanding d H)
    (bad : ∀ x ∈ K, ∀ y ∈ K, quad H (x-y) ≤ 0) :
    Thin (finrank ℝ E - d) K := by
  obtain ⟨P,rank,hp⟩ := h
  obtain ⟨b,pb,c⟩ := cone_bound hp
  let T := Pᗮ.orthogonalProjectionOnto
  have le : finrank ℝ Pᗮ ≤ finrank ℝ E - d := by
    have e := P.finrank_add_finrank_orthogonal
    omega
  have ti : Thin (finrank ℝ E - d) (T '' K) :=
    ((thin_space Pᗮ).mono (subset_univ _)).increase le
  rw [← image_id (s:=K)]
  apply ti.transport (g:=id) (inv_nonneg.mpr pb.le)
  intro x hx y hy
  simp only [id_eq,dist_eq_norm,← map_sub,inv_mul_eq_div]
  rw [le_div_iff₀ pb,mul_comm]
  exact c _ (bad x hx y hy)

end
end RouteEight.Morse

namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}

open RouteEight.Nets

omit [FiniteDimensional ℝ E] in
lemma height_cont (h : Continuous f) (a : E) : Continuous (height f a) :=
  h.sub (continuous_const.inner continuous_id)

lemma step_cont (h : ContDiff ℝ ∞ f) (a : E) (t : ℝ) : Continuous (step f a t) :=
  continuous_id.add (continuous_const.smul ((rise_diff h).continuous.sub continuous_const))

lemma step_sub (f : E → ℝ) (a : E) (t : ℝ) (x y : E) :
    step f a t x - step f a t y = x-y + t • (rise f x - rise f y) := by
  simp only [step,smul_sub]
  abel

lemma step_fixes (pt : 0 < t) : step f a t x = x ↔ rise f x = a := by
  simp [step,pt.ne',sub_eq_zero]

lemma step_separates (h : ContDiff ℝ ∞ f) (hb : curvature f b)
    (nt : 0 ≤ t) (st : b*t ≤ 1/2) (a x y : E) :
    dist x y ≤ 2 * dist (step f a t x) (step f a t y) := by
  rw [dist_eq_norm,dist_eq_norm,step_sub]
  have tri := norm_sub_le ((x-y) + t • (rise f x-rise f y)) (t • (rise f x-rise f y))
  rw [add_sub_cancel_right,norm_smul,Real.norm_of_nonneg nt] at tri
  nlinarith only [tri,mul_le_mul_of_nonneg_left (hb.lip h y x) nt,
    mul_le_mul_of_nonneg_right st (norm_nonneg (x-y))]

theorem step_thin (h : ContDiff ℝ ∞ f) (hb : curvature f b)
    (nt : 0 ≤ t) (st : b*t ≤ 1/2) (a : E) (thin : Thin j K) :
    Thin j ((step f a t) ⁻¹' K) := by
  let U := step f a t ⁻¹' K
  have e : Thin j (step f a t '' U) := thin.mono (image_preimage_subset _ _)
  simpa only [image_id] using e.transport (g:=id) (by norm_num : (0:ℝ) ≤ 2)
    (fun x _ y _ => step_separates h hb nt st a x y)

theorem step_strict (h : ContDiff ℝ ∞ f) (hb : curvature f b) (pt : 0 < t)
    (st : b*t ≤ 1/2) (ne : step f a t x ≠ x) :
    height f a x < height f a (step f a t x) := by
  have n : rise f x - a ≠ 0 := sub_ne_zero.mpr ((step_fixes pt).not.mp ne)
  have w : 0 < t/2 * ‖rise f x - a‖^2 := by positivity
  exact (lt_add_of_pos_right _ w).trans_le (ascent h hb pt.le st a x)

end
end RouteEight.Morse

namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}

variable {H : E →L[ℝ] E} {P : Submodule ℝ E}

lemma derivative_relative (h : ContDiff ℝ 1 g) (inj : Function.Injective (fderiv ℝ g x)) :
    ∃ V ∈ 𝓝 x, ∀ y ∈ V, ∀ z ∈ V,
      ‖g y - g z - fderiv ℝ g x (y-z)‖ ≤ ‖fderiv ℝ g x (y-z)‖ := by
  let A : E ≃L[ℝ] E :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ g x).toLinearMap inj).toContinuousLinearEquiv
  let B := ‖(A.symm : E →L[ℝ] E)‖ + 1
  have pb : 0 < B := by unfold B; positivity
  let c : ℝ≥0 := ⟨B⁻¹,(inv_pos.mpr pb).le⟩
  have pc : 0 < c := inv_pos.mpr pb
  have strict : HasStrictFDerivAt g (fderiv ℝ g x) x := h.contDiffAt.hasStrictFDerivAt one_ne_zero
  obtain ⟨V,hV,ap⟩ := strict.approximates_deriv_on_nhds (Or.inr pc)
  refine ⟨V,hV,?_⟩
  intro y hy z hz
  apply (ap _ hy _ hz).trans
  change B⁻¹ * ‖y-z‖ ≤ ‖A (y-z)‖
  rw [inv_mul_le_iff₀ pb]
  have le := (A.symm : E →L[ℝ] E).le_opNorm (A (y-z))
  change ‖A.symm (A _)‖ ≤ _ at le
  rw [A.symm_apply_apply] at le
  exact le.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

omit [FiniteDimensional ℝ E] in
lemma quad_add (sym : ∀ v w, ⟪H v,w⟫ = ⟪v,H w⟫) (x y : E) (t : ℝ) :
    quad H (x + t • y) = quad H x + t * (2 * ⟪H x,y⟫ + t * quad H y) := by
  simp only [quad,map_add,map_smul,inner_add_right,inner_add_left,
    real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm x (H y),← sym x y]
  ring

omit [FiniteDimensional ℝ E] in
lemma quad_low (le : ‖H‖ ≤ b) (v : E) : -(b * ‖v‖^2) ≤ quad H v := by
  have est := (abs_real_inner_le_norm (H v) v).trans
    (mul_le_mul_of_nonneg_right ((H.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right le (norm_nonneg v))) (norm_nonneg v))
  rw [pow_two,← mul_assoc]
  exact (abs_le.mp est).1

omit [FiniteDimensional ℝ E] in
lemma quad_increase (sym : ∀ v w, ⟪H v,w⟫ = ⟪v,H w⟫) (le : ‖H‖ ≤ b)
    (nt : 0 ≤ t) (st : b*t ≤ 1/2) (close : ‖y-H x‖ ≤ ‖H x‖) :
    quad H x ≤ quad H (x+t • y) := by
  have zz : ‖y-H x‖^2 ≤ ‖H x‖^2 := pow_le_pow_left₀ (norm_nonneg _) close _
  rw [← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm (H x) y] at zz
  rw [quad_add sym]
  apply le_add_of_nonneg_right
  apply mul_nonneg nt
  nlinarith only [zz,mul_le_mul_of_nonneg_left (quad_low le y) nt,
    mul_le_mul_of_nonneg_right st (sq_nonneg ‖y‖),sq_nonneg ‖y‖]

end
end RouteEight.Morse

namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module

variable {A : Type} [MetricSpace A] {T : A → A} {u : ℕ → A}
    {h : A → ℝ} {K : Set A} {p : A}

lemma gap_closes (ck : IsCompact K) (ch : Continuous h)
    (mem : ∀ n, u n ∈ K) (next : ∀ n, u (n+1) = T (u n))
    (asc : ∀ x ∈ K, T x ≠ x → h x < h (T x)) :
    Tendsto (fun n => h (T (u n)) - h (u n)) atTop (𝓝 0) := by
  have m : Monotone (fun n => h (u n)) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [next]
    by_cases eq : T (u n) = u n
    · rw [eq]
    exact (asc _ (mem n) eq).le
  have le : range (fun n => h (u n)) ⊆ h '' K := by
    rintro _ ⟨n,rfl⟩
    exact ⟨_,mem n,rfl⟩
  have lim := tendsto_atTop_ciSup m ((ck.image ch).bddAbove.mono le)
  have a := (lim.comp (tendsto_add_atTop_nat 1)).sub lim
  simp only [Function.comp_def,next,sub_self] at a
  exact a

lemma eventual_avoid (c : Continuous h) (ck : IsCompact K) (pos : ∀ x ∈ K, 0 < h x)
    (lim : Tendsto (fun n => h (u n)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, u n ∉ K := by
  by_cases ne : K.Nonempty
  · obtain ⟨x,hx,lo⟩ := ck.exists_isMinOn ne c.continuousOn
    filter_upwards [lim.eventually (gt_mem_nhds (pos x hx))] with n low
    exact fun hn => (lo hn).not_gt low
  exact Eventually.of_forall (fun n hu => ne ⟨u n,hu⟩)

theorem trapped_limit (ck : IsCompact K) (ch : Continuous h) (ct : Continuous T)
    (mem : ∀ n, u n ∈ K) (next : ∀ n, u (n+1) = T (u n))
    (asc : ∀ x ∈ K, T x ≠ x → h x < h (T x))
    (ds : IsDiscrete (K ∩ {x | T x = x})) :
    ∃ p ∈ K, T p = p ∧ Tendsto u atTop (𝓝 p) := by
  let g := fun x => h (T x) - h x
  have cg : Continuous g := (ch.comp ct).sub ch
  have lim := gap_closes ck ch mem next asc
  obtain ⟨p,hp,φ,m,s⟩ := ck.tendsto_subseq mem
  have fix : T p = p := by
    have zero : g p = 0 :=
      tendsto_nhds_unique ((cg.tendsto p).comp s) (lim.comp m.tendsto_atTop)
    by_contra ne
    exact (sub_pos.mpr (asc p hp ne)).ne' zero
  obtain ⟨V,op,eq⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp ds p ⟨hp,fix⟩
  have pv : p ∈ V := (show p ∈ V ∩ (K ∩ {x | T x = x}) by rw [eq]; exact mem_singleton _).1
  refine ⟨p,hp,fix,tendsto_iff_forall_eventually_mem.mpr ?_⟩
  intro W hW
  obtain ⟨r,pr,sub⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem (op.mem_nhds pv) hW)
  let U := T ⁻¹' ball p r
  have pu : p ∈ U := by change T p ∈ ball p r; rw [fix]; exact mem_ball_self pr
  have c : IsCompact ((K ∩ closedBall p r) \ U) :=
    (ck.inter_right isClosed_closedBall).diff (isOpen_ball.preimage ct)
  have pos : ∀ x ∈ (K ∩ closedBall p r) \ U, 0 < g x := by
    rintro x ⟨⟨kx,hx⟩,out⟩
    apply sub_pos.mpr (asc x kx ?_)
    intro fx
    have px : x = p := by
      apply mem_singleton_iff.mp
      rw [← eq]
      exact ⟨(sub hx).1,kx,fx⟩
    exact out (px.symm ▸ pu)
  obtain ⟨N,hn⟩ := eventually_atTop.mp (eventual_avoid cg c pos lim)
  obtain ⟨k,hk,hit⟩ := ((m.tendsto_atTop.eventually (eventually_ge_atTop N)).and
    (s.eventually (closedBall_mem_nhds p pr))).exists
  have stay : ∀ n ≥ φ k, u n ∈ closedBall p r := by
    intro n hn'
    induction n, hn' using Nat.le_induction with
    | base => exact hit
    | succ n hstep ih =>
      rw [next]
      apply ball_subset_closedBall
      by_contra out
      exact hn n (hk.trans hstep) ⟨⟨mem n,ih⟩,out⟩
  exact eventually_atTop.mpr ⟨φ k,fun n hn' => (sub (stay n hn')).2⟩

end
end RouteEight.Morse

namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}

variable {H : E →L[ℝ] E} {P : Submodule ℝ E}

open RouteEight.Nets

def converging (T : E → E) (p : E) :=
  {x | Tendsto (fun n : ℕ => T^[n] x) atTop (𝓝 p)}

def confined (T : E → E) (V : Set E) :=
  {x | ∀ n : ℕ, T^[n] x ∈ V}

omit [FiniteDimensional ℝ E] in
lemma confined_quad {T : E → E} {p : E}
    (grow : ∀ x ∈ K, ∀ y ∈ K, quad H (x-y) ≤ quad H (T x-T y))
    (hx : x ∈ converging T p ∩ confined T K)
    (hy : y ∈ converging T p ∩ confined T K) : quad H (x-y) ≤ 0 := by
  have m : Monotone (fun n : ℕ => quad H (T^[n] x - T^[n] y)) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact grow _ (hx.2 n) _ (hy.2 n)
  have sx : Tendsto (fun n : ℕ => T^[n] x) atTop (𝓝 p) := hx.1
  have sy : Tendsto (fun n : ℕ => T^[n] y) atTop (𝓝 p) := hy.1
  have q := m.ge_of_tendsto ((quad_cont H).continuousAt.tendsto.comp (sx.sub sy)) 0
  simpa [quad] using q

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
lemma converging_cover (T : E → E) (hv : K ∈ 𝓝 v) :
    converging T v ⊆ ⋃ n : ℕ, T^[n] ⁻¹' (converging T v ∩ confined T K) := by
  intro x hx
  change Tendsto (fun n : ℕ => T^[n] x) atTop (𝓝 v) at hx
  obtain ⟨N,late⟩ := eventually_atTop.mp (hx.eventually hv)
  apply mem_iUnion.mpr
  refine ⟨N,?_,?_⟩
  · change Tendsto (fun n : ℕ => T^[n] (T^[N] x)) atTop (𝓝 v)
    simpa only [Function.comp_def,Function.iterate_add_apply] using
      hx.comp (tendsto_add_atTop_nat N)
  intro m
  rw [← Function.iterate_add_apply]
  exact late _ (Nat.le_add_left _ _)

lemma slope_quad (h : ContDiff ℝ ∞ f) (hb : curvature f b)
    (nt : 0 ≤ t) (st : b*t ≤ 1/2) (a : E)
    (reg : Function.Injective (fderiv ℝ (rise f) v)) :
    ∃ V ∈ 𝓝 v, ∀ x ∈ V, ∀ y ∈ V,
      quad (fderiv ℝ (rise f) v) (x-y) ≤
        quad (fderiv ℝ (rise f) v) (step f a t x-step f a t y) := by
  have g : ContDiff ℝ 1 (rise f) := (rise_diff h).of_le (by exact WithTop.coe_le_coe.mpr le_top)
  obtain ⟨V,hV,e⟩ := derivative_relative g reg
  refine ⟨V,hV,?_⟩
  intro x hx y hy
  rw [step_sub]
  exact quad_increase (rise_symm h v) (hb.2 v) nt st (e x hx y hy)

theorem thin_converging (h : ContDiff ℝ ∞ f) (hb : curvature f b)
    (nt : 0 ≤ t) (st : b*t ≤ 1/2) (a : E)
    (reg : Function.Injective (fderiv ℝ (rise f) v))
    (ex : expanding d (fderiv ℝ (rise f) v)) :
    Thin (finrank ℝ E - d) (converging (step f a t) v) := by
  let T := step f a t
  obtain ⟨V,hV,grow⟩ := slope_quad h hb nt st a reg
  have loc : Thin (finrank ℝ E - d) (converging T v ∩ confined T V) :=
    ex.thin fun _ hx _ hy => confined_quad grow hx hy
  apply Thin.mono _ (converging_cover T hV)
  apply thin_union
  intro n
  induction n with
  | zero => exact loc
  | succ n ih =>
    rw [Function.iterate_succ,preimage_comp]
    exact step_thin h hb nt st a ih

end
end RouteEight.Morse

namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}

open RouteEight.Nets

theorem trapped_thin (h : ContDiff ℝ ∞ f) (hb : curvature f b)
    (pt : 0 < t) (st : b*t ≤ 1/2) (ck : IsCompact K)
    (fin : (K ∩ {z | rise f z = a}).Finite)
    (reg : ∀ z ∈ K, rise f z = a → Function.Injective (fderiv ℝ (rise f) z))
    (ex : ∀ z ∈ K, rise f z = a → expanding d (fderiv ℝ (rise f) z)) :
    Thin (finrank ℝ E - d) (confined (step f a t) K) := by
  let T := step f a t
  let D := K ∩ {z | rise f z = a}
  have finD : D.Finite := fin
  let _ : Countable D := finD.countable.to_subtype
  have ds : IsDiscrete (K ∩ {z | T z = z}) := by
    have e : {z | T z = z} = {z | rise f z = a} := by
      ext z
      exact step_fixes pt
    rw [e]
    exact fin.isDiscrete
  let B := fun p : D => converging T p.val
  have bad : ∀ p : D, Thin (finrank ℝ E - d) (B p) := fun p =>
    thin_converging h hb pt.le st a (reg p.val p.property.1 p.property.2)
      (ex p.val p.property.1 p.property.2)
  apply (thin_union B bad).mono
  intro x hx
  obtain ⟨p,hp,eq,lim⟩ := trapped_limit (u:=fun n => T^[n] x)
    ck (height_cont h.continuous a) (step_cont h a t) hx
    (fun _ => Function.iterate_succ_apply' _ _ _) (fun _ _ ne => step_strict h hb pt st ne) ds
  exact mem_iUnion.mpr ⟨⟨p,hp,(step_fixes pt).mp eq⟩,lim⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma translate_by {C Z : Set E} {u : E} (bad : u ∉ (fun p : E × E => p.1-p.2) '' (Z ×ˢ C))
    (x : E) (hx : x ∈ C) : x+u ∉ Z :=
  fun hz => bad ⟨(x+u,x),⟨hz,hx⟩,add_sub_cancel_left _ _⟩

theorem avoid_small {C Z : Set E} (hc : Thin j C) (hz : Thin (finrank ℝ E-d) Z)
    (lt : j < d) (dim : d ≤ finrank ℝ E) (pr : 0 < r) :
    ∃ u ∈ ball (0:E) r, ∀ x ∈ C, x+u ∉ Z := by
  let delta := fun p : E × E => p.1-p.2
  have bad : Thin (finrank ℝ E-d+j) (delta '' (Z ×ˢ C)) :=
    (hz.product hc).smooth (𝕂:=ℝ) (f:=delta) (fun _ _ =>
      (contDiff_fst.sub contDiff_snd).contDiffAt)
  have dense := dense_compl_of_dimH_lt_finrank
    (bad.dim.trans_lt (Nat.cast_lt.mpr (show finrank ℝ E-d+j < finrank ℝ E by omega)))
  obtain ⟨u,hu,out⟩ := dense.inter_open_nonempty _ isOpen_ball ⟨0,mem_ball_self pr⟩
  exact ⟨u,hu,translate_by out⟩

end
end RouteEight.Morse

namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}

variable {H : E →L[ℝ] E} {P : Submodule ℝ E}

lemma open_tube {A B : Type} [MetricSpace A] [TopologicalSpace B]
    {W : Set (A × B)} {o : A} {S : Set B}
    (ks : IsCompact S) (op : IsOpen W) (inside : ∀ z ∈ S, (o,z) ∈ W) :
    ∃ δ > (0:ℝ), ∀ y ∈ ball o δ, ∀ z ∈ S, (y,z) ∈ W := by
  have sub : ({o} : Set A) ×ˢ S ⊆ W := by
    rintro ⟨y,z⟩ ⟨hy,hz⟩
    change y = o at hy
    subst y
    exact inside z hz
  obtain ⟨U,V,ou,_,xu,sv,uv⟩ := generalized_tube_lemma isCompact_singleton ks op sub
  obtain ⟨δ,pδ,c⟩ := Metric.mem_nhds_iff.mp (ou.mem_nhds (xu (mem_singleton _)))
  exact ⟨δ,pδ,fun y hy z hz => uv (show (y,z) ∈ U ×ˢ V from ⟨c hy,sv hz⟩)⟩

lemma expanding_open (d : ℕ) : IsOpen {H : E →L[ℝ] E | expanding d H} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro H ⟨P,rank,pos⟩
  let S := sphere (0:E) 1 ∩ (P : Set E)
  have ck : IsCompact S := (isCompact_sphere 0 1).inter_right P.closed_of_finiteDimensional
  let W := {u : (E →L[ℝ] E) × E | 0 < quad u.1 u.2}
  have op : IsOpen W :=
    isOpen_lt continuous_const ((continuous_fst.clm_apply continuous_snd).inner continuous_snd)
  have sub : ∀ z ∈ S, (H,z) ∈ W := by
    rintro z ⟨hz,hP⟩
    exact pos z hP (by rintro rfl; simp at hz)
  obtain ⟨δ,pδ,inc⟩ := open_tube ck op sub
  filter_upwards [ball_mem_nhds H pδ] with A hA
  refine ⟨P,rank,?_⟩
  intro v hv ne
  have hit : ‖v‖⁻¹ • v ∈ S := by
    refine ⟨?_,P.smul_mem _ hv⟩
    rw [mem_sphere,dist_zero_right]
    exact norm_smul_inv_norm (𝕜:=ℝ) ne
  have good : 0 < quad A (‖v‖⁻¹ • v) := inc A hA _ hit
  rw [quad_smul] at good
  exact pos_of_mul_pos_right good (sq_nonneg _)

theorem regular_expansion (h : ContDiff ℝ ∞ f) (ck : IsCompact K)
    (ex : ∀ x ∈ K, rise f x = 0 → expanding d (fderiv ℝ (rise f) x)) :
    ∃ δ > (0:ℝ), ∀ a ∈ ball (0:E) δ, ∀ x ∈ K,
      rise f x = a → expanding d (fderiv ℝ (rise f) x) := by
  let W := {u : E × E | rise f u.2 ≠ u.1} ∪
    {u : E × E | expanding d (fderiv ℝ (rise f) u.2)}
  have op : IsOpen W :=
    (isOpen_ne_fun ((rise_diff h).continuous.comp continuous_snd) continuous_fst).union
      ((expanding_open d).preimage
        (((rise_diff h).continuous_fderiv (by simp)).comp continuous_snd))
  have sub : ∀ x ∈ K, ((0:E),x) ∈ W := fun x hx =>
    or_iff_not_imp_left.mpr fun he => ex x hx (not_not.mp he)
  obtain ⟨δ,pδ,t⟩ := open_tube ck op sub
  exact ⟨δ,pδ,fun a ha x hx eq => (t a ha x hx).resolve_left (not_not.mpr eq)⟩

end
end RouteEight.Morse

namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}

open Real (smoothTransition)

def tilt (f : E → ℝ) (a x : E) : ℝ :=
  f x - smoothTransition (2 * f x) * ⟪a,x⟫

omit [FiniteDimensional ℝ E] in
lemma tilt_smooth (h : ContDiff ℝ ∞ f) (a : E) :
    ContDiff ℝ ∞ (tilt f a) :=
  h.sub ((Real.smoothTransition.contDiff.comp (contDiff_const.mul h)).mul
    (contDiff_const.inner ℝ contDiff_id))

omit [FiniteDimensional ℝ E] in
lemma tilt_zero (a : E) (eq : f x = 0) : tilt f a x = 0 := by
  simp [tilt,eq]

omit [FiniteDimensional ℝ E] in
lemma tilt_compact (hc : HasCompactSupport f) (a : E) : HasCompactSupport (tilt f a) :=
  hc.mono fun _ hn eq => hn (tilt_zero a eq)

omit [FiniteDimensional ℝ E] in
lemma tilt_close (hc : HasCompactSupport f) (pr : 0 < r) :
    ∃ δ > (0:ℝ), ∀ a ∈ ball (0:E) δ, ∀ x, |tilt f a x - f x| < r := by
  obtain ⟨B,bB⟩ := (show IsCompact (tsupport f) from hc).exists_bound_of_continuousOn
    (continuous_id (X:=E)).continuousOn
  let L := max B 1
  have pl : 0 < L := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨r / L,div_pos pr pl,?_⟩
  intro a ha x
  by_cases eq : f x = 0
  · simpa only [tilt_zero a eq,eq,sub_zero,abs_zero] using pr
  have le : ‖x‖ ≤ L := (bB x (subset_tsupport _ eq)).trans (le_max_left _ _)
  rw [mem_ball,dist_zero_right,lt_div_iff₀ pl] at ha
  rw [tilt,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,
    abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans_lt
    (((abs_real_inner_le_norm a x).trans (mul_le_mul_of_nonneg_left le (norm_nonneg a))).trans_lt ha)

lemma tilt_rise (h : ContDiff ℝ ∞ f) (pos : 1/2 < f x) (a : E) :
    rise (tilt f a) =ᶠ[𝓝 x] fun y => rise f y - a := by
  have e : tilt f a =ᶠ[𝓝 x] height f a := by
    filter_upwards [h.continuous.continuousAt.eventually (lt_mem_nhds pos)] with y hy
    have h1 : 1 ≤ 2 * f y := by change 1/2 < f y at hy; linarith
    simp [tilt,height,Real.smoothTransition.one_of_one_le h1]
  filter_upwards [e.eventuallyEq_nhds] with y hy
  have D := ((h.differentiable (by simp) y).hasFDerivAt.sub (innerSL ℝ a).hasFDerivAt).fderiv
  change fderiv ℝ (height f a) y = _ at D
  apply (InnerProductSpace.toDual ℝ E).injective
  ext v
  change ⟪rise (tilt f a) y,v⟫ = ⟪rise f y - a,v⟫
  rw [inner_sub_left,rise_pair,rise_pair,hy.fderiv_eq,D]
  rfl

lemma tilt_deriv (h : ContDiff ℝ ∞ f) (pos : 1/2 < f x) (a : E) :
    fderiv ℝ (rise (tilt f a)) x = fderiv ℝ (rise f) x := by
  rw [(tilt_rise h pos a).fderiv_eq]
  exact (((rise_diff h).differentiable (by simp) x).hasFDerivAt.sub_const a).fderiv

end
end RouteEight.Morse

namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}

variable {X Y U V : Set E} {m u : ℝ}

structure Peak (X Y U : Set E) (d : ℕ) (f : E → ℝ) (m : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  high : 2 < m
  start : ∀ x ∈ X, 2 ≤ f x
  tube : ∀ x, 0 < f x → x ∈ U
  upper : ∀ x, f x ≤ m
  top : ∀ x, f x = m ↔ x ∈ Y
  exp : ∀ x, 0 < f x → f x < m → rise f x = 0 → expanding d (fderiv ℝ (rise f) x)

def band (f : E → ℝ) (r b : ℝ) := {x | r ≤ f x ∧ f x ≤ b}

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
lemma band_compact (c : Continuous f) (k : HasCompactSupport f) (pr : 0 < r) (b : ℝ) :
    IsCompact (band f r b) := by
  have sub : band f r b ⊆ tsupport f := fun _ h =>
    subset_tsupport _ (pr.trans_le h.1).ne'
  exact (show IsCompact (tsupport f) from k).of_isClosed_subset
    ((isClosed_le continuous_const c).inter (isClosed_le c continuous_const)) sub

lemma Peak.level (p : Peak X Y U d f m) (op : IsOpen V) (sub : Y ⊆ V) :
    ∃ u : ℝ, 1 ≤ u ∧ u < m ∧ ∀ x, u < f x → x ∈ V := by
  have pm := p.high
  let S := tsupport f \ V
  have ck : IsCompact S := (show IsCompact (tsupport f) from p.compact).diff op
  by_cases ne : S.Nonempty
  · obtain ⟨z,hz,mx⟩ := ck.exists_isMaxOn ne p.smooth.continuous.continuousOn
    have lt : f z < m := lt_of_le_of_ne (p.upper z) (fun e => hz.2 (sub ((p.top z).mp e)))
    refine ⟨max 1 (f z),le_max_left _ _,max_lt (by linarith) lt,?_⟩
    intro x hx
    by_contra out
    have pos : 0 < f x := zero_lt_one.trans ((le_max_left _ _).trans_lt hx)
    exact (le_max_right _ _ |>.trans_lt hx).not_ge (mx ⟨subset_tsupport _ pos.ne',out⟩)
  refine ⟨1,le_rfl,by linarith,?_⟩
  intro x hx
  by_contra out
  exact ne ⟨x,subset_tsupport _ (zero_lt_one.trans hx).ne',out⟩

lemma Peak.room (p : Peak X Y U d f m) (op : IsOpen V) (sub : Y ⊆ V) :
    ∃ u r : ℝ, 0 < r ∧ r < 1/2 ∧ 1 < u ∧ u+r < m ∧ ∀ x, u-r < f x → x ∈ V := by
  obtain ⟨l,h1,h2,h3⟩ := p.level op sub
  obtain ⟨r,pr,small⟩ := exists_between
    (show (0:ℝ) < min (1/2) ((m-l)/2) from lt_min (by norm_num) (by linarith))
  obtain ⟨s1,s2⟩ := lt_min_iff.mp small
  exact ⟨l+r,r,pr,s1,by linarith,by linarith,fun x hx => h3 x (by linarith)⟩

end
end RouteEight.Morse

namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}

variable {X Y U V : Set E} {m u : ℝ}

structure Corridor (X Y U V : Set E) (d : ℕ) (f : E → ℝ) (u : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  start : ∀ x ∈ X, 1 < f x
  finish : ∀ x ∈ Y, u < f x
  low : ∀ x, 1 < f x → x ∈ U
  high : ∀ x, u < f x → x ∈ V
  finite : (band f 1 u ∩ {z | rise f z = 0}).Finite
  reg : ∀ x ∈ band f 1 u, rise f x = 0 → Function.Injective (fderiv ℝ (rise f) x)
  exp : ∀ x ∈ band f 1 u, rise f x = 0 → expanding d (fderiv ℝ (rise f) x)

theorem Peak.corridor (p : Peak X Y U d f m) (op : IsOpen V) (sub : Y ⊆ V) :
    ∃ F u, Corridor X Y U V d F u := by
  obtain ⟨u,r,pr,hr,_,hu,lev⟩ := p.room op sub
  let K := band f (1/2) (u+r)
  have ck : IsCompact K := band_compact p.smooth.continuous p.compact (by norm_num) _
  have ex (x) (hx : x ∈ K) := p.exp x (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hx.1)
    (hx.2.trans_lt hu)
  obtain ⟨δ,pδ,persist⟩ := regular_expansion p.smooth ck ex
  obtain ⟨s,ps,close⟩ := tilt_close p.compact pr
  have fld : ContDiff ℝ 1 (rise f) :=
    (rise_diff p.smooth).of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨a,ha,reg⟩ := regular_values fld (lt_min pδ ps)
  have small := close a (ball_subset_ball (min_le_right _ _) ha)
  have rise_eq (x) (hx : x ∈ band (tilt f a) 1 u) :
      1/2 < f x ∧ x ∈ K ∧ (rise (tilt f a) x = 0 ↔ rise f x = a) := by
    have pair := abs_lt.mp (small x)
    have gt : 1/2 < f x := by linarith [hx.1]
    refine ⟨gt,⟨gt.le,by linarith [hx.2]⟩,?_⟩
    rw [(tilt_rise p.smooth gt a).self_of_nhds,sub_eq_zero]
  refine ⟨tilt f a,u,tilt_smooth p.smooth a,tilt_compact p.compact a,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    linarith [(abs_lt.mp (small x)).1,p.start x hx]
  · intro x hx
    linarith [(abs_lt.mp (small x)).1,(p.top x).mpr hx]
  · intro x hx
    exact p.tube x (by linarith [(abs_lt.mp (small x)).2])
  · intro x hx
    exact lev x (by linarith [(abs_lt.mp (small x)).2])
  · apply (finite_regular fld reg ck).subset
    rintro x ⟨hx,zero⟩
    exact ⟨(rise_eq x hx).2.1,(rise_eq x hx).2.2.mp zero⟩
  · intro x hx zero
    rw [tilt_deriv p.smooth (rise_eq x hx).1]
    exact reg x ((rise_eq x hx).2.2.mp zero)
  intro x hx zero
  rw [tilt_deriv p.smooth (rise_eq x hx).1]
  exact persist a (ball_subset_ball (min_le_left _ _) ha) x (rise_eq x hx).2.1
    ((rise_eq x hx).2.2.mp zero)

end
end RouteEight.Morse

namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}

variable {X Y U V : Set E} {m u : ℝ}

open scoped unitInterval

lemma step_height (h : ContDiff ℝ ∞ f) (hb : curvature f b) (nt : 0 ≤ t)
    (st : b*t ≤ 1/2) (x : E) : f x ≤ f (step f 0 t x) := by
  have a := (le_add_of_nonneg_right (by positivity : 0 ≤ t/2 * ‖rise f x - 0‖^2)).trans
    (ascent h hb nt st 0 x)
  simpa [height] using a

lemma orbit_mono (h : ContDiff ℝ ∞ f) (hb : curvature f b) (nt : 0 ≤ t)
    (st : b*t ≤ 1/2) (x : E) :
    Monotone (fun n : ℕ => f ((step f 0 t)^[n] x)) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [Function.iterate_succ_apply']
  exact step_height h hb nt st _

lemma uniform_arrival (h : ContDiff ℝ ∞ f) (hb : curvature f b) (nt : 0 ≤ t)
    (st : b*t ≤ 1/2) (ck : IsCompact K) (start : ∀ x ∈ K, 1 < f x)
    (out : ∀ x ∈ K, x ∉ confined (step f 0 t) (band f 1 u)) :
    ∃ n : ℕ, ∀ x ∈ K, u < f ((step f 0 t)^[n] x) := by
  let T := step f 0 t
  let W := fun n : ℕ => {x | u < f (T^[n] x)}
  have op : ∀ n, IsOpen (W n) := fun n => isOpen_lt continuous_const
    (h.continuous.comp ((step_cont h 0 t).iterate n))
  have sub : K ⊆ ⋃ n, W n := by
    intro x hx
    by_contra no
    apply out x hx
    intro n
    refine ⟨(start x hx).le.trans (orbit_mono h hb nt st x (Nat.zero_le n)),?_⟩
    exact le_of_not_gt (fun high => no (mem_iUnion.mpr ⟨n,high⟩))
  obtain ⟨s,ss⟩ := ck.elim_finite_subcover W op sub
  refine ⟨s.sup id,?_⟩
  intro x hx
  obtain ⟨n,hn,good⟩ := mem_iUnion₂.mp (ss hx)
  exact lt_of_lt_of_le good (orbit_mono h hb nt st x (Finset.le_sup (f:=id) hn))

def schedule (f : E → ℝ) (v : E) (t : ℝ) (n : ℕ) (s : I) (x : E) : E :=
  (step f 0 (s.val*t))^[n] (x + s.val • v)

lemma schedule_cont (h : ContDiff ℝ ∞ f) (v : E) (t : ℝ) (n : ℕ) :
    Continuous (fun z : I × E => schedule f v t n z.1 z.2) := by
  have sc : Continuous (fun z : I × E => z.1.val) :=
    continuous_subtype_val.comp continuous_fst
  induction n with
  | zero => exact continuous_snd.add (sc.smul continuous_const)
  | succ n ih =>
    simp only [schedule,Function.iterate_succ_apply']
    exact ih.add ((sc.mul continuous_const).smul
      (((rise_diff h).continuous.comp ih).sub continuous_const))

lemma schedule_low (h : ContDiff ℝ ∞ f) (hb : curvature f b) (nt : 0 ≤ t)
    (st : b*t ≤ 1/2) (v : E) (n : ℕ) (s : I) (x : E) :
    f (x+s.val • v) ≤ f (schedule f v t n s x) := by
  have le := mul_le_of_le_one_left nt s.property.2
  exact orbit_mono h hb (mul_nonneg s.property.1 nt)
    ((mul_le_mul_of_nonneg_left le hb.1.le).trans st) _ (Nat.zero_le n)

end
end RouteEight.Morse

namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}

variable {X Y U V : Set E} {m u : ℝ}

open scoped unitInterval
open RouteEight.Nets

def pushes {F : Type} [NormedAddCommGroup F] (A B U V : Set F) (j : ℕ) : Prop :=
  ∀ C D : Set F, IsCompact C → C ⊆ A → Thin j C → IsCompact D → D ⊆ B →
  ∃ M : I → F → F, Continuous (fun z : I × F => M z.1 z.2) ∧
    (∀ x, M 0 x = x) ∧ (∀ s, MapsTo (M s) C U) ∧
    (∀ s, MapsTo (M s) D V) ∧ MapsTo (M 1) C V

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
lemma translation_gap (h : Continuous f) (ck : IsCompact K) (sub : K ⊆ {x | u < f x}) :
    ∃ r > (0:ℝ), ∀ v ∈ ball (0:E) r, ∀ x ∈ K, u < f (x+v) := by
  let W := {p : E × E | u < f (p.2 + p.1)}
  have op : IsOpen W := isOpen_lt continuous_const (h.comp (continuous_snd.add continuous_fst))
  apply open_tube ck op
  intro x hx
  change u < f (x+0)
  rw [add_zero]
  exact sub hx

omit [FiniteDimensional ℝ E] in
lemma fractional {v : E} (hv : v ∈ ball (0:E) r) (s : I) : s.val • v ∈ ball (0:E) r := by
  rw [mem_ball,dist_zero_right] at hv
  rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg s.property.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) s.property.2).trans_lt hv

theorem Corridor.push (p : Corridor X Y U V d f u) (lt : j < d) (dim : d ≤ finrank ℝ E) :
    pushes {x | 1 < f x} {x | u < f x} U V j := by
  intro C D kc ca thin kd db
  obtain ⟨r,pr,l⟩ := translation_gap p.smooth.continuous kc ca
  obtain ⟨s,ps,w⟩ := translation_gap p.smooth.continuous kd db
  obtain ⟨b,hb⟩ : ∃ b, curvature f b := rise_bound p.smooth p.compact
  have pb := hb.1
  let t := (1/2)/b
  have pt : 0 < t := by unfold t; positivity
  have st : b*t ≤ 1/2 := by unfold t; rw [mul_div_cancel₀ _ pb.ne']
  have bad := trapped_thin p.smooth hb pt st
    (band_compact p.smooth.continuous p.compact one_pos u) p.finite p.reg p.exp
  obtain ⟨v,hv,out⟩ := avoid_small thin bad lt dim (lt_min pr ps)
  have vr := ball_subset_ball (min_le_left _ _) hv
  have vs := ball_subset_ball (min_le_right _ _) hv
  have k : IsCompact ((fun x => x+v) '' C) := kc.image (continuous_id.add continuous_const)
  obtain ⟨n,done⟩ := uniform_arrival p.smooth hb pt.le st k
    (by rintro _ ⟨x,hx,rfl⟩; exact l v vr x hx)
    (u:=u) (by rintro _ ⟨x,hx,rfl⟩; exact out x hx)
  refine ⟨schedule f v t n,schedule_cont p.smooth v t n,?_,?_,?_,?_⟩
  · intro x
    have eq : step f 0 0 = id := by ext y; simp [step]
    simp [schedule,eq]
  · intro i x hx
    exact p.low _ ((l _ (fractional vr i) x hx).trans_le
      (schedule_low p.smooth hb pt.le st v n i x))
  · intro i x hx
    exact p.high _ ((w _ (fractional vs i) x hx).trans_le
      (schedule_low p.smooth hb pt.le st v n i x))
  intro x hx
  apply p.high
  simpa only [schedule,show (1:I).val = 1 by rfl,one_mul,one_smul] using
    done (x+v) (mem_image_of_mem _ hx)

end
end RouteEight.Morse

namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}

variable {X Y U V : Set E} {m u : ℝ}

open RouteEight.Nets
open scoped unitInterval

def squeezes {F : Type} [NormedAddCommGroup F] (X Y : Set F) (j : ℕ) : Prop :=
  ∀ U V : Set F, IsOpen U → IsOpen V → X ⊆ U → Y ⊆ V →
    ∃ A B : Set F, IsOpen A ∧ IsOpen B ∧ X ⊆ A ∧ Y ⊆ B ∧ pushes A B U V j

theorem squeezes_of_peaks (lt : j < d) (dim : d ≤ finrank ℝ E)
    (pk : ∀ U : Set E, IsOpen U → X ⊆ U → ∃ f m, Peak X Y U d f m) :
    squeezes X Y j := by
  intro U V ou ov xu yv
  obtain ⟨f,m,p⟩ := pk U ou xu
  obtain ⟨F,u,c⟩ := p.corridor ov yv
  exact ⟨_,_,isOpen_lt continuous_const c.smooth.continuous,
    isOpen_lt continuous_const c.smooth.continuous,c.start,c.finish,c.push lt dim⟩

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {S Z : Set F}

theorem squeezes.change (e : F ≃L[ℝ] G) (h : squeezes (e '' S) (e '' Z) j) :
    squeezes S Z j := by
  intro U V ou ov su zv
  have es : e '' S ⊆ e.symm ⁻¹' U := by
    rintro _ ⟨x,hx,rfl⟩
    simpa using su hx
  have ez : e '' Z ⊆ e.symm ⁻¹' V := by
    rintro _ ⟨x,hx,rfl⟩
    simpa using zv hx
  obtain ⟨A,B,oa,ob,sa,zb,m⟩ := h _ _
    (ou.preimage e.symm.continuous) (ov.preimage e.symm.continuous) es ez
  refine ⟨e ⁻¹' A,e ⁻¹' B,oa.preimage e.continuous,ob.preimage e.continuous,
    fun _ hx => sa (mem_image_of_mem _ hx),fun _ hx => zb (mem_image_of_mem _ hx),?_⟩
  intro C D ck ca tc dk db
  obtain ⟨M,cm,start,stay,bd,last⟩ := m (e '' C) (e '' D) (ck.image e.continuous)
    (image_subset_iff.mpr ca) (tc.smooth (𝕂:=ℝ) fun _ _ => e.contDiff.contDiffAt)
    (dk.image e.continuous) (image_subset_iff.mpr db)
  refine ⟨fun t x => e.symm (M t (e x)),?_,?_,?_,?_,?_⟩
  · exact e.symm.continuous.comp (cm.comp
      (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
  · intro x
    simp only [start,e.symm_apply_apply]
  · exact fun i _ hx => stay i (mem_image_of_mem e hx)
  · exact fun i _ hx => bd i (mem_image_of_mem e hx)
  exact fun _ hx => last (mem_image_of_mem e hx)

end
end RouteEight.Morse

namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}

variable {X Y U V : Set E} {m u : ℝ}

variable {P : E → E} {G : E → ℝ} {L C : ℝ}

def nearest (X : Set E) (P : E → E) : Prop :=
  ∀ x, P x ∈ X ∧ ∀ y ∈ X, ‖x-P x‖ ≤ ‖x-y‖

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
lemma nearest.fix (h : nearest X P) (hx : x ∈ X) : P x = x :=
  (sub_eq_zero.mp (norm_le_zero_iff.mp ((h x).2 x hx |>.trans_eq
    (by simp)))).symm

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
lemma nearest.gap (h : nearest X P) (x : E) : infDist x X = ‖x-P x‖ := by
  rw [← dist_eq_norm]
  refine le_antisymm (infDist_le_dist_of_mem (h x).1)
    ((le_infDist ⟨_,(h x).1⟩).mpr ?_)
  intro y hy
  rw [dist_eq_norm,dist_eq_norm]
  exact (h x).2 y hy

omit [FiniteDimensional ℝ E] in
lemma ray_unique (u w : E) (first : ‖u‖ ≤ ‖u+w‖)
    (next : ‖(1-t) • u + w‖ ≤ ‖(1-t) • u‖) (pt : 0 < t) (lt : t ≤ 1) :
    w = 0 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) first 2
  have s := pow_le_pow_left₀ (norm_nonneg _) next 2
  rw [norm_add_sq_real] at h
  rw [norm_add_sq_real,real_inner_smul_left] at s
  by_contra ne
  have p := mul_pos pt (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ne))
  nlinarith only [p,s,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr lt)]

omit [FiniteDimensional ℝ E] in
lemma nearest.ray (h : nearest X P) (x : E) (pt : 0 < t) (lt : t ≤ 1) :
    P (x + t • (P x-x)) = P x := by
  let z := x + t • (P x-x)
  let w := P x-P z
  let u := x-P x
  have A : ‖u‖ ≤ ‖u+w‖ := by
    unfold u w
    rw [sub_add_sub_cancel]
    exact (h x).2 (P z) (h z).1
  have eq : (1-t) • u = z-P x := by
    unfold u z
    rw [sub_smul,one_smul,← neg_sub x (P x),smul_neg]
    abel
  have B : ‖(1-t) • u + w‖ ≤ ‖(1-t) • u‖ := by
    rw [eq]
    unfold w
    rw [sub_add_sub_cancel]
    exact (h z).2 (P x) (h x).1
  exact (sub_eq_zero.mp (ray_unique u w A B pt lt)).symm

end
end RouteEight.Morse

namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}

variable {X Y U V : Set E} {m u : ℝ}

variable {P : E → E} {G : E → ℝ} {L C : ℝ}

open Real (smoothTransition)

structure Tubular (X U : Set E) (P : E → E) (r : ℝ) : Prop where
  compact : IsCompact X
  near : nearest X P
  pos : 0 < r
  inside : ∀ x, ‖x-P x‖ < r → x ∈ U
  smooth : ∀ x, ‖x-P x‖ < r → ContDiffAt ℝ ∞ P x

def trim (s : ℝ) := smoothTransition (1+s) * s

lemma trim_smooth : ContDiff ℝ ∞ trim :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)).mul contDiff_id

lemma trim_keep (h : 0 ≤ t) : trim t = t := by
  unfold trim
  rw [Real.smoothTransition.one_of_one_le (by linarith),one_mul]

lemma trim_dead (h : t ≤ -1) : trim t = 0 := by
  unfold trim
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),zero_mul]

lemma trim_positive (h : 0 < trim t) : 0 < t :=
  lt_of_not_ge fun ne =>
    h.not_ge (mul_nonpos_of_nonneg_of_nonpos (Real.smoothTransition.nonneg _) ne)

def raw (P : E → E) (G : E → ℝ) (L C : ℝ) (x : E) :=
  L - G (P x) - C * ‖x-P x‖^2

def peak (P : E → E) (G : E → ℝ) (L C : ℝ) := trim ∘ raw P G L C

structure Ridge (X U : Set E) (P : E → E) (r : ℝ) (G : E → ℝ) (L C : ℝ) : Prop where
  tube : Tubular X U P r
  smooth : ContDiff ℝ ∞ G
  nonneg : ∀ z ∈ X, 0 ≤ G z
  large : 2 < L
  low : ∀ z ∈ X, 2 ≤ L - G z
  pc : 0 < C
  room : L + 1 < C * r^2

omit [FiniteDimensional ℝ E] in
lemma Ridge.zero_near (p : Ridge X U P r G L C) (far : r ≤ ‖x-P x‖) :
    peak P G L C =ᶠ[𝓝 x] (fun _ => 0) := by
  have hi : L+1 < C * infDist x X ^ 2 := by
    rw [p.tube.near.gap]
    exact p.room.trans_le (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ p.tube.pos.le far 2) p.pc.le)
  have cont : Continuous (fun y => C * infDist y X ^ 2) :=
    continuous_const.mul ((continuous_infDist_pt X).pow 2)
  filter_upwards [cont.continuousAt.eventually (lt_mem_nhds hi)] with y hy
  apply trim_dead
  change L+1 < C * infDist y X ^ 2 at hy
  rw [p.tube.near.gap] at hy
  unfold raw
  linarith [p.nonneg (P y) (p.tube.near y).1]

omit [FiniteDimensional ℝ E] in
lemma Ridge.regular (p : Ridge X U P r G L C) : ContDiff ℝ ∞ (peak P G L C) := by
  refine contDiff_iff_contDiffAt.mpr ?_
  intro x
  by_cases near : ‖x-P x‖ < r
  · have dp := p.tube.smooth x near
    have dr : ContDiffAt ℝ ∞ (raw P G L C) x :=
      (contDiffAt_const.sub (p.smooth.contDiffAt.comp x dp)).sub
        (contDiffAt_const.mul ((contDiffAt_id.sub dp).norm_sq ℝ))
    exact trim_smooth.contDiffAt.comp x dr
  exact contDiffAt_const.congr_of_eventuallyEq (p.zero_near (le_of_not_gt near))

lemma Ridge.support (p : Ridge X U P r G L C) : HasCompactSupport (peak P G L C) := by
  have ck : IsCompact (cthickening r X) := p.tube.compact.cthickening
  change IsCompact (closure (Function.support (peak P G L C)))
  apply ck.of_isClosed_subset isClosed_closure
  apply closure_minimal _ ck.isClosed
  intro x hx
  have le : ‖x-P x‖ < r := lt_of_not_ge fun ne => hx (p.zero_near ne).self_of_nhds
  exact mem_cthickening_of_dist_le x (P x) r X (p.tube.near x).1 (by rw [dist_eq_norm]; exact le.le)

end
end RouteEight.Morse

namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}

variable {X Y U V : Set E} {m u : ℝ}

variable {P : E → E} {G : E → ℝ} {L C : ℝ}

omit [FiniteDimensional ℝ E] in
lemma Ridge.along (p : Ridge X U P r G L C) (x : E) (pt : 0 < t) (lt : t ≤ 1) :
    raw P G L C (x+t • (P x-x)) = L-G (P x) - C*((1-t)^2 * ‖x-P x‖^2) := by
  have eq : x + t • (P x-x) - P x = (1-t) • (x-P x) := by
    rw [sub_smul,one_smul,← neg_sub x (P x),smul_neg]
    abel
  unfold raw
  rw [p.tube.near.ray x pt lt,eq,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr lt),mul_pow]

omit [FiniteDimensional ℝ E] in
lemma Ridge.along_deriv (p : Ridge X U P r G L C) (hx : 0 < peak P G L C x) :
    HasDerivWithinAt (fun t : ℝ => peak P G L C (x+t • (P x-x)))
      (2*C*‖x-P x‖^2) (Ioi 0) 0 := by
  let g := fun t : ℝ => L-G (P x) - C*((1-t)^2 * ‖x-P x‖^2)
  have dh : HasDerivAt g (2*C*‖x-P x‖^2) 0 := by
    have D := HasDerivAt.const_sub (L-G (P x))
      (((((hasDerivAt_id' (0:ℝ)).const_sub 1).pow 2).mul_const (‖x-P x‖^2)).const_mul C)
    have e : 2*C*‖x-P x‖^2 =
        -(C*(((2:ℝ)*(1-0)^(2-1:ℕ)*(-1))*‖x-P x‖^2)) := by ring
    rw [e]
    exact D
  have pos : 0 < g 0 := by simpa [g,raw] using (trim_positive hx)
  refine dh.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1),
      (dh.continuousAt.continuousWithinAt (s:=Ioi 0)).eventually (lt_mem_nhds pos)] with t ht hy
    change trim (raw _ _ _ _ _) = g t
    rw [p.along x ht.1 ht.2.le]
    exact trim_keep (le_of_lt hy)
  simp only [zero_smul,add_zero]
  exact (trim_keep (trim_positive hx).le).trans (by simp [g,raw])

theorem Ridge.critical (p : Ridge X U P r G L C) (hx : 0 < peak P G L C x)
    (z : rise (peak P G L C) x = 0) : x ∈ X := by
  let a := fun t : ℝ => x+t • (P x-x)
  have da : HasDerivAt a (P x-x) 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (P x-x)).const_add x)
  have e : a 0 = x := by simp [a]
  have w := ((p.regular.differentiable (by simp) (a 0)).hasFDerivAt.comp_hasDerivAt 0 da)
  have eq := UniqueDiffWithinAt.eq_deriv (Ioi (0:ℝ)) (uniqueDiffWithinAt_Ioi _)
    w.hasDerivWithinAt (p.along_deriv hx)
  rw [e,← rise_pair,z,inner_zero_left] at eq
  by_cases hit : x = P x
  · exact hit.symm ▸ (p.tube.near x).1
  have pc := p.pc
  have ne := sub_ne_zero.mpr hit
  exact False.elim ((show 0 < 2*C*‖x-P x‖^2 by positivity).ne eq)

end
end RouteEight.Morse

namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}

variable {H : E →L[ℝ] E} {P : Submodule ℝ E}

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A B : F →ₗ[ℝ] E}

lemma spare_direction (dim : 2 * finrank ℝ P < finrank ℝ F)
    (pairs : ∀ x : F, x ≠ 0 → 0 < quad H (A x) + quad H (B x)) :
    ∃ y, H y ∈ Pᗮ ∧ 0 < quad H y := by
  let T := P.orthogonalProjectionOnto.toLinearMap.comp H.toLinearMap
  let S := (T.comp A).prod (T.comp B)
  have nz : LinearMap.ker S ≠ ⊥ := by
    intro e
    have le := LinearMap.finrank_le_finrank_of_injective (f:=S) (LinearMap.ker_eq_bot.mp e)
    rw [finrank_prod] at le
    omega
  obtain ⟨x,hx,ne⟩ := (LinearMap.ker S).ne_bot_iff.mp nz
  have eq : (P.orthogonalProjectionOnto (H (A x)),P.orthogonalProjectionOnto (H (B x))) = (0,0) := hx
  by_cases pos : 0 < quad H (A x)
  · exact ⟨A x,Submodule.orthogonalProjectionOnto_eq_zero_iff.mp (congrArg Prod.fst eq),pos⟩
  exact ⟨B x,Submodule.orthogonalProjectionOnto_eq_zero_iff.mp (congrArg Prod.snd eq),
    by linarith [pairs x ne]⟩

omit [FiniteDimensional ℝ E] in
lemma enlarge_positive (sym : ∀ v w, ⟪H v,w⟫ = ⟪v,H w⟫)
    (hp : ∀ v ∈ P, v ≠ 0 → 0 < quad H v)
    (perp : H y ∈ Pᗮ) (pos : 0 < quad H y) :
    ∃ W : Submodule ℝ E, P < W ∧ ∀ v ∈ W, v ≠ 0 → 0 < quad H v := by
  have notin : y ∉ P := by
    intro hy
    exact pos.ne (P.inner_left_of_mem_orthogonal hy perp).symm
  refine ⟨P ⊔ Submodule.span ℝ {y},lt_of_le_not_ge le_sup_left ?_,?_⟩
  · exact fun le => notin (le (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)))
  intro z hz ne
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [quad_add sym,sym v y,P.inner_right_of_mem_orthogonal hv perp]
  by_cases zero : v = 0
  · have tn : t ≠ 0 := by intro e; simp [e,zero] at ne
    have pq := mul_pos (sq_pos_of_ne_zero tn) pos
    have qz : quad H v = 0 := by simp [zero,quad]
    rw [qz]
    nlinarith only [pq]
  nlinarith only [hp v hv zero,mul_nonneg (sq_nonneg t) pos.le]

theorem expanding_of_pairs (sym : ∀ v w, ⟪H v,w⟫ = ⟪v,H w⟫)
    (dim : 2*d ≤ finrank ℝ F)
    (pairs : ∀ x : F, x ≠ 0 → 0 < quad H (A x) + quad H (B x)) : expanding d H := by
  have aux : ∀ n ≤ d, expanding n H := by
    intro n hn
    induction n with
    | zero =>
      refine ⟨⊥,Nat.zero_le _,?_⟩
      intro z hz ne
      exact (ne hz).elim
    | succ n ih =>
      obtain ⟨P,p,hp⟩ := ih (Nat.le_of_succ_le hn)
      by_cases le : n+1 ≤ finrank ℝ P
      · exact ⟨P,le,hp⟩
      obtain ⟨y,hy,pos⟩ := spare_direction (P:=P) (by omega) pairs
      obtain ⟨W,lt,a⟩ := enlarge_positive sym hp hy pos
      exact ⟨W,Nat.succ_le_of_lt (p.trans_lt (Submodule.finrank_lt_finrank_of_lt lt)),a⟩
  exact aux d le_rfl

end
end RouteEight.Morse

namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}

variable {X Y U V : Set E} {m u : ℝ}

variable {P : E → E} {G : E → ℝ} {L C : ℝ}

def tangent_gain (X : Set E) (G : E → ℝ) (d : ℕ) : Prop :=
  ∀ x ∈ X, 0 < G x → ∀ (F : E → ℝ) (L : ℝ),
    ContDiff ℝ ∞ F → (∀ y ∈ X, F y = L-G y) → rise F x = 0 →
    expanding d (fderiv ℝ (rise F) x)

omit [FiniteDimensional ℝ E] in
lemma Ridge.value (p : Ridge X U P r G L C) (x : E) (hx : x ∈ X) :
    peak P G L C x = L-G x := by
  have pos : 0 ≤ L-G x := (by norm_num : (0:ℝ) ≤ 2).trans (p.low x hx)
  simp [peak,raw,p.tube.near.fix hx,trim_keep pos]

omit [FiniteDimensional ℝ E] in
lemma Ridge.ceiling (p : Ridge X U P r G L C) (x : E) :
    peak P G L C x ≤ L := by
  have hi := p.large
  by_cases pos : 0 < peak P G L C x
  · rw [peak,Function.comp_apply,trim_keep (trim_positive pos).le,raw]
    exact (sub_le_self _ (mul_nonneg p.pc.le (sq_nonneg _))).trans
      (sub_le_self _ (p.nonneg _ (p.tube.near x).1))
  linarith

omit [FiniteDimensional ℝ E] in
lemma Ridge.maximum (p : Ridge X U P r G L C) (x : E) :
    peak P G L C x = L ↔ x ∈ X ∧ G x = 0 := by
  constructor
  · intro eq
    have pos : 0 < peak P G L C x := by rw [eq]; linarith [p.large]
    have w := eq
    rw [peak,Function.comp_apply,trim_keep (trim_positive pos).le,raw] at w
    have z := p.nonneg _ (p.tube.near x).1
    have pr := p.pc
    have same : x = P x := by
      by_contra bad
      have ne := sub_ne_zero.mpr bad
      have lt : 0 < C * ‖x-P x‖^2 := by positivity
      linarith
    have hit : x ∈ X := same.symm ▸ (p.tube.near x).1
    rw [p.value x hit] at eq
    exact ⟨hit,by linarith⟩
  rintro ⟨hx,h0⟩
  rw [p.value x hx,h0,sub_zero]

theorem Ridge.toPeak (p : Ridge X U P r G L C) (tg : tangent_gain X G d)
    (eq : ∀ x, x ∈ X ∧ G x = 0 ↔ x ∈ Y) : Peak X Y U d (peak P G L C) L := by
  refine ⟨p.regular,p.support,p.large,?_,?_,p.ceiling,fun x => (p.maximum x).trans (eq x),?_⟩
  · intro x hx
    rw [p.value x hx]
    exact p.low x hx
  · intro x hx
    exact p.tube.inside x (lt_of_not_ge fun far => hx.ne' (p.zero_near far).self_of_nhds)
  intro x hx lt z
  have mem := p.critical hx z
  rw [p.value x mem] at lt
  exact tg x mem (by linarith) _ _ p.regular p.value z

theorem Tubular.make (h : Tubular X U P r)
    (sm : ContDiff ℝ ∞ G) (nn : ∀ x ∈ X, 0 ≤ G x) (tg : tangent_gain X G d)
    (eq : ∀ x, x ∈ X ∧ G x = 0 ↔ x ∈ Y) :
    ∃ F m, Peak X Y U d F m := by
  obtain ⟨B,bd⟩ := h.compact.exists_bound_of_continuousOn sm.continuous.continuousOn
  let M := max B 1
  have pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  let L := M+2
  have hi : 2 < L := by unfold L; linarith
  have pr := h.pos
  let C := (L+2)/r^2
  have pc : 0 < C := div_pos (by linarith) (by positivity)
  have room : L+1 < C*r^2 := by
    unfold C
    rw [div_mul_cancel₀ _ (by positivity)]
    linarith
  have low (z) (hz : z ∈ X) : 2 ≤ L-G z := by
    have le : G z ≤ M := (le_abs_self _).trans ((bd z hz).trans (le_max_left _ _))
    unfold L
    linarith
  have p : Ridge X U P r G L C := ⟨h,sm,nn,hi,low,pc,room⟩
  exact ⟨_,_,p.toPeak tg eq⟩

end
end RouteEight.Morse

namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module

variable {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {x u : A} {f g : A → B} {F : B → C} {q : A → ℝ} {L : ℝ}

def rayD (f : A → B) (u x : A) : B := fderiv ℝ f x u

def rayDD (f : A → B) (u x : A) : B := rayD (rayD f u) u x

lemma rayDD_congr (h : f =ᶠ[𝓝 x] g) (u : A) : rayDD f u x = rayDD g u x := by
  have e : rayD f u =ᶠ[𝓝 x] rayD g u := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    exact DFunLike.congr_fun (hy.fderiv_eq (𝕜:=ℝ)) u
  exact DFunLike.congr_fun (e.fderiv_eq (𝕜:=ℝ)) u

lemma diff_near (h : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
  have a : ContDiffAt ℝ 1 f x := h.of_le (WithTop.coe_le_coe.mpr le_top)
  exact (a.eventually (by simp)).mono fun y hy => hy.differentiableAt one_ne_zero

lemma rayD_diff (h : ContDiffAt ℝ ∞ f x) (u : A) :
    DifferentiableAt ℝ (rayD f u) x := by
  have e : ContDiffAt ℝ ∞ (fderiv ℝ f) x := h.fderiv_right (by simp)
  exact (e.differentiableAt (by simp)).clm_apply (differentiableAt_const u)

lemma critical_comp (h : ContDiffAt ℝ ∞ f x) (hs : ContDiffAt ℝ ∞ F (f x))
    (z : fderiv ℝ F (f x) = 0) (u : A) :
    rayDD (F ∘ f) u x = fderiv ℝ (fderiv ℝ F) (f x) (rayD f u x) (rayD f u x) := by
  have e : rayD (F ∘ f) u =ᶠ[𝓝 x] fun y => (fderiv ℝ F ∘ f) y (rayD f u y) := by
    filter_upwards [diff_near h,h.continuousAt.eventually (diff_near hs)] with y hy fy
    unfold rayD
    rw [fderiv_comp y fy hy]
    rfl
  have dF : DifferentiableAt ℝ (fderiv ℝ F) (f x) :=
    (show ContDiffAt ℝ ∞ (fderiv ℝ F) (f x) from hs.fderiv_right (by simp)).differentiableAt (by simp)
  have df := h.differentiableAt (by simp)
  change fderiv ℝ (rayD (F ∘ f) u) x u = _
  rw [e.fderiv_eq,fderiv_clm_apply (dF.comp x df) (rayD_diff h u),
    fderiv_comp x dF df,add_apply,ContinuousLinearMap.comp_apply,
    Function.comp_apply,z,zero_apply,zero_add]
  rfl

end
end RouteEight.Morse

namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module

variable {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {x u : A} {f g : A → B} {F : B → C} {q : A → ℝ} {L : ℝ}

lemma rayD_recip (h : DifferentiableAt ℝ q x) (nz : L - q x ≠ 0) (u : A) :
    rayD (fun y => (L-q y)⁻¹) u x = ((L-q x)^2)⁻¹ * rayD q u x := by
  let g := fun y => L-q y
  have hg : DifferentiableAt ℝ g x := h.const_sub _
  have hi : DifferentiableAt ℝ (fun t : ℝ => t⁻¹) (g x) := differentiableAt_inv nz
  change fderiv ℝ ((fun t : ℝ => t⁻¹) ∘ g) x u = _
  rw [fderiv_comp x hi hg,fderiv_inv,ContinuousLinearMap.comp_apply]
  unfold g
  rw [fderiv_const_sub,neg_apply,ContinuousLinearMap.toSpanSingleton_apply]
  simp only [smul_eq_mul,rayD]
  ring

lemma critical_recip (h : ContDiffAt ℝ ∞ q x) (nz : L - q x ≠ 0)
    (z : fderiv ℝ q x = 0) (u : A) :
    rayDD (fun y => (L-q y)⁻¹) u x = ((L-q x)^2)⁻¹ * rayDD q u x := by
  let w := fun y => ((L-q y)^2)⁻¹
  have e : rayD (fun y => (L-q y)⁻¹) u =ᶠ[𝓝 x] w * rayD q u := by
    filter_upwards [diff_near h,h.continuousAt.eventually
      ((isOpen_ne_fun (continuous_const.sub continuous_id) continuous_const).mem_nhds nz)] with y hy ne
    exact rayD_recip hy ne u
  have dw : DifferentiableAt ℝ w x := ((h.differentiableAt (by simp) |>.const_sub L).pow 2).inv
    (pow_ne_zero _ nz)
  have eq : rayD q u x = 0 := by rw [rayD,z,zero_apply]
  change fderiv ℝ (rayD _ u) x u = _
  rw [e.fderiv_eq,fderiv_mul dw (rayD_diff h u),eq,zero_smul,add_zero]
  rfl

end
end RouteEight.Morse

namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module

variable {D F : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {w : D → F} {x : D}

lemma real_ray (h : DifferentiableAt ℂ w x) (v : D) :
    rayD w v x = fderiv ℂ w x v := by
  unfold rayD
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

lemma ray_I (h : DifferentiableAt ℂ w x) (v : D) :
    rayD w (Complex.I • v) x = Complex.I • rayD w v x := by
  rw [real_ray h,real_ray h,map_smul]

variable [CompleteSpace F]

lemma ray_hol (h : AnalyticAt ℂ w x) (v : D) :
    DifferentiableAt ℂ (rayD w v) x := by
  have e : rayD w v =ᶠ[𝓝 x] fun y => fderiv ℂ w y v := by
    filter_upwards [h.eventually_analyticAt] with y hy
    exact real_ray hy.differentiableAt v
  have d : ContDiffAt ℂ ∞ (fderiv ℂ w) x :=
    (show ContDiffAt ℂ ∞ w x from h.contDiffAt).fderiv_right (by simp)
  exact ((d.differentiableAt (by simp)).clm_apply (differentiableAt_const v)).congr_of_eventuallyEq e

lemma hol_pair (h : AnalyticAt ℂ w x) (v : D) :
    rayDD w (Complex.I • v) x = -rayDD w v x := by
  have e : rayD w (Complex.I • v) =ᶠ[𝓝 x] Complex.I • rayD w v := by
    filter_upwards [h.eventually_analyticAt] with y hy
    exact ray_I hy.differentiableAt v
  have hv := ray_hol h v
  change fderiv ℝ (rayD w (Complex.I • v)) x (Complex.I • v) = _
  rw [e.fderiv_eq,fderiv_const_smul (hv.restrictScalars ℝ)]
  change Complex.I • rayD (rayD w v) (Complex.I • v) x = _
  rw [ray_I hv,smul_smul,Complex.I_mul_I,neg_one_smul]
  rfl

end
end RouteEight.Morse

namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module

variable {D F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {w : D → F} {x : D}

lemma norm2_first (h : DifferentiableAt ℝ w x) (v : D) :
    rayD (fun y => ‖w y‖^2) v x = 2 * ⟪w x,rayD w v x⟫ := by
  rw [rayD,h.hasFDerivAt.norm_sq.fderiv,two_smul,two_mul,add_apply]
  rfl

lemma norm2_second (h : ContDiffAt ℝ ∞ w x) (v : D) :
    rayDD (fun y => ‖w y‖^2) v x =
      2 * (⟪w x,rayDD w v x⟫ + ‖rayD w v x‖^2) := by
  have e : rayD (fun y => ‖w y‖^2) v =ᶠ[𝓝 x] fun y => 2 * ⟪w y,rayD w v y⟫ :=
    (diff_near h).mono fun y hy => norm2_first hy v
  have D := (h.differentiableAt (by simp)).hasFDerivAt.inner ℝ (rayD_diff h v).hasFDerivAt
  change fderiv ℝ (rayD _ v) x v = _
  rw [e.fderiv_eq,fderiv_const_mul D.differentiableAt 2,D.fderiv,← real_inner_self_eq_norm_sq]
  rfl

end
end RouteEight.Morse

namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}

variable {X Y U V : Set E} {m u : ℝ}

variable {P : E → E} {G : E → ℝ} {L C : ℝ}

variable {D F : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {w : D → F} {b₀ : D} {γ : D → E}

lemma norm_trace (h : AnalyticAt ℂ w b₀) (v : D) :
    rayDD (fun y => ‖w y‖^2) v b₀ + rayDD (fun y => ‖w y‖^2) (Complex.I • v) b₀ =
      4 * ‖rayD w v b₀‖^2 := by
  let _ : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  have d : ContDiffAt ℝ ∞ w b₀ :=
    (show ContDiffAt ℂ ∞ w b₀ from h.contDiffAt).restrict_scalars ℝ
  rw [norm2_second d,norm2_second d,hol_pair h,inner_neg_right,ray_I h.differentiableAt,
    norm_smul,Complex.norm_I,one_mul]
  ring

lemma weighted_ray (h : ContDiff ℝ ∞ f) (hc : ContDiffAt ℝ ∞ γ b₀)
    (cr : rise f (γ b₀) = 0) (nz : L - f (γ b₀) ≠ 0) (v : D) :
    rayDD (fun y => (L-f (γ y))⁻¹) v b₀ = ((L-f (γ b₀))^2)⁻¹ *
      quad (fderiv ℝ (rise f) (γ b₀)) (rayD γ v b₀) := by
  have zero : fderiv ℝ f (γ b₀) = 0 := by
    ext z
    rw [← rise_pair,cr,inner_zero_left,zero_apply]
  have zc : fderiv ℝ (f ∘ γ) b₀ = 0 := by
    rw [fderiv_comp _ (h.differentiable (by simp) _) (hc.differentiableAt (by simp)),zero]
    rfl
  change rayDD (fun y => (L-(f ∘ γ) y)⁻¹) _ _ = _
  rw [critical_recip (h.contDiffAt.comp b₀ hc) nz zc,
    critical_comp hc h.contDiffAt zero,quad,rise_hessian h]
  rfl

end
end RouteEight.Morse

namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {x y z v a : E} {g : E → E} {f : E → ℝ}
  {K : Set E} {r b c t : ℝ} {j d : ℕ}

variable {X Y U V : Set E} {m u : ℝ}

variable {P : E → E} {G : E → ℝ} {L C : ℝ}

variable {D F : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {w : D → F} {b₀ : D} {γ : D → E}

theorem lift_expands (h : ContDiff ℝ ∞ f) (hc : ContDiffAt ℝ ∞ γ b₀)
    (cr : rise f (γ b₀) = 0) (nz : L - f (γ b₀) ≠ 0)
    (hol : AnalyticAt ℂ w b₀) (inj : Function.Injective (fderiv ℂ w b₀))
    (eq : (fun y => (L - f (γ y))⁻¹) =ᶠ[𝓝 b₀] fun y => ‖w y‖^2)
    (dim : 2*d ≤ finrank ℝ D) : expanding d (fderiv ℝ (rise f) (γ b₀)) := by
  let A := (fderiv ℝ γ b₀).toLinearMap
  let J : D →L[ℝ] D := ContinuousLinearMap.lsmul ℝ ℂ Complex.I
  refine expanding_of_pairs (A:=A) (B:=A.comp J.toLinearMap) (rise_symm h _) dim ?_
  intro v hv
  have ne : rayD w v b₀ ≠ 0 := by
    rw [real_ray hol.differentiableAt]
    exact fun z => hv (inj (z.trans (map_zero _).symm))
  have pos : 0 < 4 * ‖rayD w v b₀‖ ^ 2 := by positivity
  have id := norm_trace hol v
  rw [← rayDD_congr eq,← rayDD_congr eq,weighted_ray h hc cr nz,weighted_ray h hc cr nz,
    ← mul_add] at id
  exact pos_of_mul_pos_right (pos.trans_eq id.symm) (inv_nonneg.mpr (sq_nonneg _))

theorem lifted_gain (hc : ContDiffAt ℝ ∞ γ b₀) (mem : ∀ᶠ y in 𝓝 b₀, γ y ∈ X)
    (hol : AnalyticAt ℂ w b₀) (inj : Function.Injective (fderiv ℂ w b₀))
    (eq : (fun y => (G (γ y))⁻¹) =ᶠ[𝓝 b₀] fun y => ‖w y‖^2)
    (dim : 2*d ≤ finrank ℝ D) (pos : 0 < G (γ b₀))
    (h : ContDiff ℝ ∞ f) (cond : ∀ y ∈ X, f y = L-G y) (cr : rise f (γ b₀) = 0) :
    expanding d (fderiv ℝ (rise f) (γ b₀)) := by
  have id (y) (hy : γ y ∈ X) : L - f (γ y) = G (γ y) := by
    rw [cond _ hy,sub_sub_cancel]
  refine lift_expands h hc cr (show L - f (γ b₀) ≠ 0 from
    (id _ mem.self_of_nhds).trans_ne pos.ne') hol inj ?_ dim
  filter_upwards [mem,eq] with y hy ey
  rw [id y hy]
  exact ey

end
end RouteEight.Morse

namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module

open OMA.S_wp_hodge_conjecture BertiniGeometry
open RouteEight.TaylorRead
open MvPolynomial (eval)
variable {n d j m : ℕ} {X Y : Set (HSpace n)}
    {f : MvPolynomial (Fin (n+1)) ℂ} {z : Fin (n+1) → ℂ}
    {U : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n+1) → ℂ)}
    {x : HSpace n} {u : HChartSpace d}

lemma eval_analytic (f : MvPolynomial (Fin (n+1)) ℂ) (z : Fin (n+1) → ℂ) :
    AnalyticAt ℂ (fun v => eval v f) z := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact analyticAt_const
  | add p q a b =>
    simp only [map_add]
    exact a.add b
  | mul_X p i a =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact a.mul ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin (n+1) => ℂ) i).analyticAt z)

def col (x : HSpace n) (i : Fin (n+1)) : Fin (n+1) → ℂ := fun j => x (j,i)

def magnitude (z : Fin (n+1) → ℂ) := ∑ j, ‖z j‖ ^ 2

def denom (m : ℕ) (x : HSpace n) : ℝ :=
  (∑ j, (magnitude (col x j)) ^ m) + ‖1 - ∑ j, x (j,j)‖^2

def numer (f : MvPolynomial (Fin (n+1)) ℂ) (x : HSpace n) : ℝ :=
  ∑ j, ‖eval (col x j) f‖^2

def sectionSq (m : ℕ) (f : MvPolynomial (Fin (n+1)) ℂ) (x : HSpace n) :=
  numer f x / denom m x

lemma magnitude_nn (z : Fin (n+1) → ℂ) : 0 ≤ magnitude z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma denom_pos (m : ℕ) (x : HSpace n) : 0 < denom m x := by
  by_cases h : (∑ j, x (j,j)) = 1
  · have ne : ∃ j, x (j,j) ≠ 0 := by
      by_contra! he
      simp [he] at h
    obtain ⟨j,hj⟩ := ne
    have v : col x j ≠ 0 := fun e => hj (congrFun e j)
    exact add_pos_of_pos_of_nonneg (Finset.sum_pos'
      (fun _ _ => pow_nonneg (magnitude_nn _) _)
      ⟨j,Finset.mem_univ _,pow_pos (projPt_denom_pos v) _⟩) (sq_nonneg _)
  have ne := sub_ne_zero.mpr (Ne.symm h)
  exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ =>
    pow_nonneg (magnitude_nn _) _) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ne))

lemma section_nonneg (m : ℕ) (f : MvPolynomial (Fin (n+1)) ℂ) (x : HSpace n) :
    0 ≤ sectionSq m f x :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (denom_pos m x).le

end
end RouteEight.Morse

namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module

open OMA.S_wp_hodge_conjecture BertiniGeometry
open RouteEight.TaylorRead
open MvPolynomial (eval)
variable {n d j m : ℕ} {X Y : Set (HSpace n)}
    {f : MvPolynomial (Fin (n+1)) ℂ} {z : Fin (n+1) → ℂ}
    {U : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n+1) → ℂ)}
    {x : HSpace n} {u : HChartSpace d}

lemma entry_regular (n : ℕ) (i j : Fin (n+1)) :
    ContDiff ℝ ∞ (fun x : HSpace n => x (i,j)) :=
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin (n+1) × Fin (n+1) => ℂ) (i,j)).contDiff

lemma denom_regular (m n : ℕ) : ContDiff ℝ ∞ (denom (n:=n) m) := by
  refine ContDiff.add (ContDiff.sum fun i _ => ?_)
    ((contDiff_const.sub (ContDiff.sum fun j _ => entry_regular n j j)).norm_sq ℝ)
  exact (ContDiff.sum fun j _ => (entry_regular n j i).norm_sq ℝ).pow m

lemma section_regular (m : ℕ) (f : MvPolynomial (Fin (n+1)) ℂ) :
    ContDiff ℝ ∞ (sectionSq m f) := by
  have d : ContDiff ℝ ∞ (fun z => eval z f) := by
    exact contDiff_iff_contDiffAt.mpr fun z =>
      (show AnalyticAt ℝ (fun z => eval z f) z from (eval_analytic f z).restrictScalars).contDiffAt
  have s : ContDiff ℝ ∞ (numer f) := by
    apply ContDiff.sum
    intro i _
    have c : ContDiff ℝ ∞ (fun x : HSpace n => col x i) := contDiff_pi.mpr fun j => entry_regular n j i
    exact (d.comp c).norm_sq ℝ
  exact s.div (denom_regular m n) (fun x => (denom_pos m x).ne')

lemma magnitude_smul (c : ℂ) (z : Fin (n+1) → ℂ) :
    magnitude (c • z) = ‖c‖^2 * magnitude z := by
  simp [magnitude,Finset.mul_sum,mul_pow]

lemma trace_proj (nz : z ≠ 0) : (∑ j, projPt z (j,j)) = 1 := by
  simp only [projPt,← Finset.sum_div]
  exact div_self (projPt_denom_ne_zero nz)

lemma col_proj (z : Fin (n+1) → ℂ) (j : Fin (n+1)) :
    col (projPt z) j = (star (z j) / (∑ i, z i * star (z i))) • z := by
  funext i
  simp only [col,projPt,Pi.smul_apply,smul_eq_mul]
  ring

end
end RouteEight.Morse

namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module

open OMA.S_wp_hodge_conjecture BertiniGeometry
open RouteEight.TaylorRead
open MvPolynomial (eval)
variable {n d j m : ℕ} {X Y : Set (HSpace n)}
    {f : MvPolynomial (Fin (n+1)) ℂ} {z : Fin (n+1) → ℂ}
    {U : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n+1) → ℂ)}
    {x : HSpace n} {u : HChartSpace d}

lemma section_proj (hom : f.IsHomogeneous m) (nz : z ≠ 0) :
    sectionSq m f (projPt z) = ‖eval z f‖^2 / magnitude z ^ m := by
  have h : 0 < magnitude z := projPt_denom_pos nz
  apply (div_eq_div_iff (denom_pos m _).ne' (pow_ne_zero m h.ne')).mpr
  rw [denom,trace_proj nz,sub_self,norm_zero,zero_pow (by norm_num),add_zero,numer,
    Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [col_proj,eval_smul hom,magnitude_smul,norm_mul,norm_pow,mul_pow,mul_pow,pow_right_comm]
  ring

lemma section_vanishes (hom : f.IsHomogeneous m) (nz : z ≠ 0) :
    sectionSq m f (projPt z) = 0 ↔ eval z f = 0 := by
  have h : 0 < magnitude z := projPt_denom_pos nz
  rw [section_proj hom nz,div_eq_zero_iff]
  simp [pow_ne_zero m h.ne']

abbrev word (n m : ℕ) := Fin m → Fin (n+1)
abbrev coordinates (n m : ℕ) := EuclideanSpace ℂ (word n m)

def liftWord (m : ℕ) (f : MvPolynomial (Fin (n+1)) ℂ) (z : Fin (n+1) → ℂ) :
    coordinates n m :=
  WithLp.toLp 2 (fun a : word n m => (∏ i, z (a i)) / eval z f)

lemma magnitude_power (m : ℕ) (z : Fin (n+1) → ℂ) :
    (∑ a : word n m, ∏ i, ‖z (a i)‖^2) = magnitude z ^ m := by
  have e : (∏ _i : Fin m, ∑ j, ‖z j‖ ^ 2) = ∑ a : word n m, ∏ i, ‖z (a i)‖^2 :=
    Fintype.prod_sum (κ:=fun _ : Fin m => Fin (n+1)) (fun _ j => ‖z j‖^2)
  rw [← e,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rfl

lemma liftWord_norm (hom : f.IsHomogeneous m) (nz : z ≠ 0) :
    (sectionSq m f (projPt z))⁻¹ = ‖liftWord m f z‖^2 := by
  rw [section_proj hom nz,inv_div,EuclideanSpace.norm_sq_eq]
  change magnitude z ^ m / ‖eval z f‖^2 =
    ∑ a : word n m, ‖(∏ i, z (a i)) / eval z f‖^2
  simp only [norm_div,norm_prod,div_pow,← Finset.prod_pow,← Finset.sum_div,magnitude_power]

end
end RouteEight.Morse

namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module

open OMA.S_wp_hodge_conjecture BertiniGeometry
open RouteEight.TaylorRead
open MvPolynomial (eval)
variable {n d j m : ℕ} {X Y : Set (HSpace n)}
    {f : MvPolynomial (Fin (n+1)) ℂ} {z : Fin (n+1) → ℂ}
    {U : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n+1) → ℂ)}
    {x : HSpace n} {u : HChartSpace d}

variable {W : Set (EuclSpace n)}

theorem projective_tube (sm : SmoothProj n d X) (op : IsOpen W)
    (sub : toEucl n '' X ⊆ W) :
    ∃ P r, Tubular (toEucl n '' X) W P r := by
  let e := toEucl n
  have ck := isCompact_of_projAlg sm.1
  obtain ⟨p,h⟩ := minimizes.exists e ck sm.2.1.nonempty
  let P := fun y => e (p (e.symm y))
  have ng : nearest (e '' X) P := by
    intro x
    refine ⟨mem_image_of_mem e (h _).1,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    have t := (h (e.symm x)).2 z hz
    rw [e.apply_symm_apply] at t
    exact t
  let O := {x | localFactor X d p x}
  have oo : IsOpen O := localFactor.openness X d p
  have inc : e '' X ⊆ W ∩ e.symm ⁻¹' O := by
    refine subset_inter sub ?_
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_preimage,e.symm_apply_apply]
    exact h.localFactor sm hx
  obtain ⟨r,pr,good⟩ := (ck.image e.continuous).exists_thickening_subset_open
    (op.inter (oo.preimage e.symm.continuous)) inc
  have map (x : EuclSpace n) (hx : ‖x-P x‖ < r) : x ∈ W ∩ e.symm ⁻¹' O :=
    good (mem_thickening_iff.mpr ⟨P x,(ng x).1,by rwa [dist_eq_norm]⟩)
  refine ⟨P,r,ck.image e.continuous,ng,pr,fun _ hx => (map _ hx).1,?_⟩
  intro x hx
  have atx : localFactor X d p (e.symm x) := (map x hx).2
  exact e.contDiff.contDiffAt.comp x (atx.analytic.contDiffAt.comp x
    e.symm.contDiff.contDiffAt)

lemma projective_dim (sm : SmoothProj n d X) : d ≤ finrank ℝ (EuclSpace n) := by
  obtain ⟨x,hx⟩ := sm.2.1.nonempty
  obtain ⟨U,V,g,_,_,_,xv,im,_,_,inj⟩ := sm.2.2 x hx
  obtain ⟨u,hu,_⟩ := (show x ∈ (fun v => projPt (g v)) '' U by rw [im]; exact ⟨hx,xv⟩)
  let A := (fderiv ℝ (fun t => projPt (g t)) u).toLinearMap
  have le := LinearMap.finrank_le_finrank_of_injective (f:=A) (inj u hu)
  have eq : finrank ℝ (HChartSpace d) = 2*d := by
    simp [HChartSpace,finrank_pi_fintype,mul_comm]
  rw [eq] at le
  exact (show d ≤ 2*d by omega).trans (le.trans_eq (toEucl n).toLinearEquiv.finrank_eq)

end
end RouteEight.Morse

namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module

open OMA.S_wp_hodge_conjecture BertiniGeometry
open RouteEight.TaylorRead
open MvPolynomial (eval)
variable {n d j m : ℕ} {X Y : Set (HSpace n)}
    {f : MvPolynomial (Fin (n+1)) ℂ} {z : Fin (n+1) → ℂ}
    {U : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n+1) → ℂ)}
    {x : HSpace n} {u : HChartSpace d}

lemma prod_analytic (a : word n m) (z : Fin (n+1) → ℂ) (s : Finset (Fin m)) :
    AnalyticAt ℂ (fun v => ∏ i ∈ s, v (a i)) z := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact analyticAt_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin (n+1) => ℂ) (a i)).analyticAt z).mul ih

lemma words_analytic (nz : eval z f ≠ 0) (m : ℕ) :
    AnalyticAt ℂ (liftWord m f) z := by
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : word n m => ℂ)
  let H := fun v : Fin (n+1) → ℂ => fun a : word n m => (∏ i, v (a i)) / eval v f
  have ah : AnalyticAt ℂ H z := by
    apply analyticAt_pi_iff.mpr
    intro a
    change AnalyticAt ℂ (fun v => (∏ i, v (a i)) / eval v f) z
    simp_rw [div_eq_mul_inv]
    exact (prod_analytic a z Finset.univ).mul ((eval_analytic f z).inv nz)
  exact (e.symm.analyticAt _).comp ah

def readCol (p : Fin (n+1)) (w : coordinates n (m+1)) : Fin (n+1) → ℂ :=
  fun i => w (Fin.cons i (fun _ => p))

lemma readCol_diff (p : Fin (n+1)) (w : coordinates n (m+1)) :
    DifferentiableAt ℝ (readCol p) w := by
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : word n (m+1) => ℂ)
  apply DifferentiableAt.restrictScalars ℝ (𝕜':=ℂ)
  apply differentiableAt_pi.mpr
  intro i
  exact (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : word n (m+1) => ℂ)
    (Fin.cons i (fun _ => p))).differentiableAt.comp w e.differentiableAt

lemma readCol_word (p : Fin (n+1)) (z : Fin (n+1) → ℂ) (m : ℕ)
    (f : MvPolynomial (Fin (n+1)) ℂ) :
    readCol p (liftWord (m+1) f z) = ((z p)^m / eval z f) • z := by
  funext i
  change (∏ l : Fin (m+1), z ((Fin.cons i (fun _ => p) : word n (m+1)) l)) / eval z f = _
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Pi.smul_apply,smul_eq_mul]
  ring

end
end RouteEight.Morse

namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module

open OMA.S_wp_hodge_conjecture BertiniGeometry
open RouteEight.TaylorRead
open MvPolynomial (eval)
variable {n d j m : ℕ} {X Y : Set (HSpace n)}
    {f : MvPolynomial (Fin (n+1)) ℂ} {z : Fin (n+1) → ℂ}
    {U : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n+1) → ℂ)}
    {x : HSpace n} {u : HChartSpace d}

def divisor (X : Set (HSpace n)) (f : MvPolynomial (Fin (n+1)) ℂ) :=
  {x ∈ X | ∃ z : Fin (n+1) → ℂ, z ≠ 0 ∧ projPt z = x ∧ eval z f = 0}

lemma divisor_sub (X : Set (HSpace n)) (f : MvPolynomial (Fin (n+1)) ℂ) :
    divisor X f ⊆ X := fun _ h => h.1

lemma divisor_iff (alg : ProjAlg n X) (hom : f.IsHomogeneous m) :
    x ∈ divisor X f ↔ x ∈ X ∧ sectionSq m f x = 0 := by
  constructor
  · rintro ⟨hx,z,nz,rfl,eq⟩
    exact ⟨hx,(section_vanishes hom nz).mpr eq⟩
  rintro ⟨hx,zero⟩
  obtain ⟨E,_,he⟩ := alg
  obtain ⟨z,nz,rfl,_⟩ := (he x).mp hx
  exact ⟨hx,z,nz,rfl,(section_vanishes hom nz).mp zero⟩

lemma divisor_proj (alg : ProjAlg n X) (hom : f.IsHomogeneous m) (nz : z ≠ 0) :
    projPt z ∈ divisor X f ↔ projPt z ∈ X ∧ eval z f = 0 := by
  rw [divisor_iff alg hom,section_vanishes hom nz]

theorem divisor_alg (alg : ProjAlg n X) (hom : f.IsHomogeneous m) :
    ProjAlg n (divisor X f) := by
  obtain ⟨E,he,e⟩ := alg
  refine ⟨insert f E,?_,?_⟩
  · intro q hq
    rcases hq with rfl | hq
    · exact ⟨m,hom⟩
    exact he _ hq
  intro x
  constructor
  · intro hx
    obtain ⟨z,nz,rfl,h⟩ := (e x).mp hx.1
    have zero := ((divisor_proj ⟨E,he,e⟩ hom nz).mp hx).2
    refine ⟨z,nz,rfl,?_⟩
    rintro q (rfl|hq)
    · exact zero
    exact h q hq
  rintro ⟨z,nz,rfl,h⟩
  exact ⟨(e _).mpr ⟨z,nz,rfl,fun q hq => h q (mem_insert_of_mem _ hq)⟩,
    z,nz,rfl,h f (mem_insert _ _)⟩

end
end RouteEight.Morse

namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module

open OMA.S_wp_hodge_conjecture BertiniGeometry
open RouteEight.TaylorRead
open MvPolynomial (eval)
variable {n d j m : ℕ} {X Y : Set (HSpace n)}
    {f : MvPolynomial (Fin (n+1)) ℂ} {z : Fin (n+1) → ℂ}
    {U : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n+1) → ℂ)}
    {x : HSpace n} {u : HChartSpace d}

lemma readCol_ne {p : Fin (n+1)} (nz : eval z f ≠ 0) (live : z p ≠ 0) (m : ℕ) :
    readCol p (liftWord (m+1) f z) ≠ 0 := by
  rw [readCol_word]
  intro e
  have eq := congrFun e p
  rw [Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at eq
  exact (mul_ne_zero (div_ne_zero (pow_ne_zero _ live) nz) live) eq

lemma readCol_proj {p : Fin (n+1)} (nz : eval z f ≠ 0) (live : z p ≠ 0) (m : ℕ) :
    projPt (readCol p (liftWord (m+1) f z)) = projPt z := by
  rw [readCol_word,projPt_smul (div_ne_zero (pow_ne_zero _ live) nz)]

theorem words_injective (hl : HolLiftInto X U g) (hu : u ∈ U)
    (inj : Function.Injective (fderiv ℝ (fun t => projPt (g t)) u))
    (nz : eval (g u) f ≠ 0) (m : ℕ) :
    Function.Injective (fderiv ℂ (liftWord (m+1) f ∘ g) u) := by
  obtain ⟨p,live⟩ : ∃ p, g u p ≠ 0 := by
    by_contra! a
    exact (hl.2.2 u hu).1 (funext a)
  let w := liftWord (m+1) f ∘ g
  let D := fun a : coordinates n (m+1) => projPt (readCol p a)
  have c := (hol_analytic hl.1 hl.2.1 u hu).continuousAt
  have ev : ∀ᶠ t in 𝓝 u, eval (g t) f ≠ 0 :=
    ((eval_analytic f (g u)).continuousAt.comp c).eventually_ne nz
  have pv : ∀ᶠ t in 𝓝 u, g t p ≠ 0 :=
    ((continuous_apply p).continuousAt.comp c).eventually_ne live
  have e : D ∘ w =ᶠ[𝓝 u] (fun t => projPt (g t)) := by
    filter_upwards [ev,pv] with t ht htp
    exact readCol_proj ht htp m
  have dd : DifferentiableAt ℝ D (w u) :=
    (projective_analytic (readCol_ne nz live m)).differentiableAt.comp
      (w u) (readCol_diff p (w u))
  have dw : DifferentiableAt ℂ w u :=
    ((words_analytic nz _).comp (hol_analytic hl.1 hl.2.1 u hu)).differentiableAt
  have de := e.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ dd (dw.restrictScalars ℝ),(dw.hasFDerivAt.restrictScalars ℝ).fderiv] at de
  intro v t eq
  apply inj
  rw [← de]
  exact congrArg (fderiv ℝ D (w u)) eq

end
end RouteEight.Morse

namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module

open OMA.S_wp_hodge_conjecture BertiniGeometry
open RouteEight.TaylorRead
open MvPolynomial (eval)
variable {n d j m : ℕ} {X Y : Set (HSpace n)}
    {f : MvPolynomial (Fin (n+1)) ℂ} {z : Fin (n+1) → ℂ}
    {U : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n+1) → ℂ)}
    {x : HSpace n} {u : HChartSpace d}

def liftedSq (m : ℕ) (f : MvPolynomial (Fin (n+1)) ℂ) :=
  sectionSq m f ∘ (toEucl n).symm

lemma lift_value (m : ℕ) (f : MvPolynomial (Fin (n+1)) ℂ) (x : HSpace n) :
    liftedSq m f (toEucl n x) = sectionSq m f x := by simp [liftedSq]

lemma lift_divisor (alg : ProjAlg n X) (hom : f.IsHomogeneous m) (v : EuclSpace n) :
    v ∈ toEucl n '' X ∧ liftedSq m f v = 0 ↔ v ∈ toEucl n '' divisor X f := by
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,zero⟩
    rw [lift_value] at zero
    exact ⟨x,(divisor_iff alg hom).mpr ⟨hx,zero⟩,rfl⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨mem_image_of_mem _ hx.1,(lift_value _ _ _).trans ((divisor_iff alg hom).mp hx).2⟩

theorem section_gain (sm : SmoothProj n d X) (hom : f.IsHomogeneous (m+1)) :
    tangent_gain (toEucl n '' X) (liftedSq (m+1) f) d := by
  rintro _ ⟨x,hx,rfl⟩ pos F L hF eq cr
  obtain ⟨U,V,g,_,hg,_,xv,im,_,_,inj⟩ := sm.2.2 x hx
  obtain ⟨u,hu,e⟩ := (show x ∈ (fun z => projPt (g z)) '' U by rw [im]; exact ⟨hx,xv⟩)
  change projPt (g u) = x at e
  subst x
  let γ := fun t => toEucl n (projPt (g t))
  let w := liftWord (m+1) f ∘ g
  have mem : ∀ᶠ t in 𝓝 u, γ t ∈ toEucl n '' X :=
    (hg.1.eventually_mem hu).mono fun _ ht => mem_image_of_mem _ (hg.2.2 _ ht).2
  have nz : eval (g u) f ≠ 0 := by
    intro zero
    exact pos.ne' ((lift_value _ _ _).trans ((section_vanishes hom (hg.2.2 u hu).1).mpr zero))
  have analytic : AnalyticAt ℂ w u := (words_analytic nz _).comp (hol_analytic hg.1 hg.2.1 u hu)
  have smooth : ContDiffAt ℝ ∞ γ u :=
    (toEucl n).contDiff.contDiffAt.comp u (chart_analytic hg u hu).contDiffAt
  have id : (fun t => (liftedSq (m+1) f (γ t))⁻¹) =ᶠ[𝓝 u] fun t => ‖w t‖^2 := by
    filter_upwards [hg.1.eventually_mem hu] with t ht
    unfold γ
    rw [lift_value]
    exact liftWord_norm hom (hg.2.2 _ ht).1
  have rank : 2*d ≤ finrank ℝ (HChartSpace d) := by
    simp [HChartSpace,finrank_pi_fintype,mul_comm]
  exact lifted_gain (γ:=γ) (b₀:=u) (w:=w) smooth mem analytic (words_injective hg hu (inj _ hu) nz _) id rank pos hF eq cr

end
end RouteEight.Morse

namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module

open OMA.S_wp_hodge_conjecture BertiniGeometry
open RouteEight.TaylorRead
open MvPolynomial (eval)
variable {n d j m : ℕ} {X Y : Set (HSpace n)}
    {f : MvPolynomial (Fin (n+1)) ℂ} {z : Fin (n+1) → ℂ}
    {U : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n+1) → ℂ)}
    {x : HSpace n} {u : HChartSpace d}

theorem section_squeeze (sm : SmoothProj n d X)
    (hom : f.IsHomogeneous m) (pm : 0 < m) (low : j < d) :
    squeezes X (divisor X f) j := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pm.ne'
  apply squeezes.change (toEucl n)
  apply squeezes_of_peaks low (projective_dim sm)
  intro U op sub
  obtain ⟨P,r,tube⟩ := projective_tube sm op sub
  have regular : ContDiff ℝ ∞ (liftedSq (a+1) f) :=
    (section_regular _ _).comp (toEucl n).symm.contDiff
  exact tube.make regular (fun x _ => section_nonneg _ _ _)
    (section_gain sm hom) (lift_divisor sm.1 hom)

end
end RouteEight.Morse

namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module

open RouteEight.Nets
open scoped unitInterval
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X Y A U V : Set E} {x y : E}

omit [NormedSpace ℝ E] in
lemma thin_pair (h : Thin 1 U) (k : Thin 1 V) : Thin 1 (U ∪ V) := by
  let w : Bool → Set E := fun b => if b then U else V
  have p (b : Bool) : Thin 1 (w b) := by cases b <;> simp [w,h,k]
  apply (thin_union w p).mono
  rintro a (ha|ha)
  · exact mem_iUnion.mpr ⟨true,ha⟩
  · exact mem_iUnion.mpr ⟨false,ha⟩

lemma thin_join (conn : IsPreconnected X) (oa : IsOpen A) (xa : X ⊆ A)
    (hx : x ∈ X) (hy : y ∈ X) :
    ∃ C : Set E, IsCompact C ∧ Thin 1 C ∧ IsPreconnected C ∧ C ⊆ A ∧ x ∈ C ∧ y ∈ C := by
  let P := fun x y => ∃ C : Set E, IsCompact C ∧ Thin 1 C ∧ IsPreconnected C ∧
    C ⊆ A ∧ x ∈ C ∧ y ∈ C
  refine conn.induction₂ P ?_ ?_ ?_ hx hy
  · intro a ha
    obtain ⟨r,pr,sub⟩ := Metric.mem_nhds_iff.mp (oa.mem_nhds (xa ha))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a pr)] with b hb
    let f : ℝ → E := fun t => (1-t) • a + t • b
    have cf : ContDiff ℝ 1 f := by unfold f; fun_prop
    have th : Thin 1 (Icc (0:ℝ) 1) :=
      ((thin_space ℝ).mono (subset_univ _)).increase (by simp)
    refine ⟨f '' Icc 0 1,isCompact_Icc.image cf.continuous,
      th.smooth (𝕂:=ℝ) (fun _ _ => cf.contDiffAt),
      isPreconnected_Icc.image f cf.continuous.continuousOn,?_,
      ⟨0,left_mem_Icc.mpr zero_le_one,by simp [f]⟩,⟨1,right_mem_Icc.mpr zero_le_one,by simp [f]⟩⟩
    rintro _ ⟨t,ht,rfl⟩
    exact sub ((convex_ball a r) (mem_ball_self pr) hb (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t))
  · rintro a b c _ _ _ ⟨S,cs,ts,ps,sa,au,bs⟩ ⟨T,ct,tt,pt,ta,bt,ct'⟩
    exact ⟨S ∪ T,cs.union ct,thin_pair ts tt,ps.union b bs bt pt,union_subset sa ta,
      Or.inl au,Or.inr ct'⟩
  rintro a b _ _ ⟨C,w,p,q,i,ha,hb⟩
  exact ⟨C,w,p,q,i,hb,ha⟩

omit [NormedSpace ℝ E] in
lemma same_side (ou : IsOpen U) (ov : IsOpen V) (dis : Disjoint U V)
    (h : IsPreconnected A) (sub : A ⊆ U ∪ V) (hx : x ∈ A) (hy : y ∈ A) :
    x ∈ U ↔ y ∈ U := by
  rcases isPreconnected_iff_subset_of_disjoint.mp h U V ou ov sub
    (by rw [dis.inter_eq,inter_empty]) with s|s
  · exact iff_of_true (s hx) (s hy)
  exact iff_of_false (fun a => disjoint_left.mp dis a (s hx))
    (fun a => disjoint_left.mp dis a (s hy))

end
end RouteEight.Morse

namespace RouteEight.Morse
noncomputable section
open scoped Classical Topology NNReal RealInnerProductSpace ContDiff
open Set Filter Metric Module

open RouteEight.Nets
open scoped unitInterval
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X Y A U V : Set E} {x y : E}


theorem squeezes.connected (sq : squeezes X Y 1) (cx : IsConnected X) (sub : Y ⊆ X)
    (ck : IsCompact Y) : IsConnected Y := by
  constructor
  · obtain ⟨x,hx⟩ := cx.nonempty
    by_contra e
    have empty := Set.not_nonempty_iff_eq_empty.mp e
    obtain ⟨A,B,oa,_,xa,_,mv⟩ :=
      sq univ ∅ isOpen_univ isOpen_empty (subset_univ _) (by simp [empty])
    obtain ⟨C,ck,h,_,ca,xc,_⟩ := thin_join cx.isPreconnected oa xa hx hx
    obtain ⟨M,_,_,_,_,land⟩ := mv C ∅ ck ca h isCompact_empty (empty_subset _)
    exact land xc
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed ck.isClosed).mpr
  intro S T cs ct cover dis
  obtain ⟨U,V,ou,ov,su,tv,dv⟩ := normal_separation cs ct dis
  by_contra e
  rw [not_or] at e
  obtain ⟨x,hx,out⟩ := not_subset.mp e.1
  obtain ⟨y,hy,out'⟩ := not_subset.mp e.2
  have xv := tv ((cover hx).resolve_left out)
  have yu := su ((cover hy).resolve_right out')
  obtain ⟨A,B,oa,_,xa,yb,mv⟩ := sq univ (U ∪ V) isOpen_univ (ou.union ov)
    (subset_univ _) (cover.trans (union_subset_union su tv))
  obtain ⟨C,cc,tc,pc,ca,xc,yc⟩ := thin_join cx.isPreconnected oa xa (sub hx) (sub hy)
  obtain ⟨M,h,f,_,stay,land⟩ :=
    mv C Y cc ca tc ck yb
  have path (z) (hz : z ∈ Y) : z ∈ U ↔ M 1 z ∈ U := by
    let l : I → E := fun t => M t z
    have c : Continuous l := h.comp (continuous_id.prodMk continuous_const)
    apply same_side ou ov dv (isPreconnected_univ.image l c.continuousOn)
    · rintro _ ⟨t,_,rfl⟩
      exact stay t hz
    · exact ⟨0,mem_univ _,f z⟩
    · exact ⟨1,mem_univ _,rfl⟩
  have c : Continuous (M 1) := h.comp (continuous_const.prodMk continuous_id)
  have e' := same_side ou ov dv (pc.image (M 1) c.continuousOn)
    land.image_subset (mem_image_of_mem _ xc) (mem_image_of_mem _ yc)
  exact disjoint_left.mp dv ((path x hx).mpr (e'.mpr ((path y hy).mp yu))) xv

end
end RouteEight.Morse

/-! ## BertiniTop -/

/-!
# A nonzero top cycle for a smooth projective section
Credit to @William7743 for the fundamental cycle argument
https://github.com/lefttosolve2/open-math-agents/blob/e60c83cdb21abe8325079aff306d774a0a2c48eb/proofs/wp-hodge-conjecture.R2.H1.R2.H2.R1.H1.lean
and to @matthewalbert-tech for the elementary projector and barycenter identities
https://github.com/lefttosolve2/open-math-agents/blob/e60c83cdb21abe8325079aff306d774a0a2c48eb/reductions/wp-hodge-conjecture.R2.lean
The word boundary below uses the direct cone argument in the same source.
The ambient compactness, local orientation and excision arguments are reused.
-/
namespace CycleSources
open OMA.S_wp_hodge_conjecture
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

theorem baryZero_eq (t t' : BarySimplex 0) : t = t' := by
  have : Subsingleton (Fin (0 + 1)) :=
    ⟨fun a b => Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
  exact Subsingleton.elim t t'

end CycleSources

/-!
# Existence of a rational top cycle in the projector model

Credit: @William7743. Original statement by @Hennyrick. Uses R2 by
@matthewalbert-tech and the two potential reductions by @William7743.
This reuses @William7743's singular-chain tools from R2.H1.R2.H3 and
the compact gluing argument from the companion cap surjectivity proof. Earlier sources are identified below. For the
general orientation theorem see Hatcher, Algebraic Topology, section 3.3,
https://pi.math.cornell.edu/~hatcher/AT/AT.pdf .

We first construct a nonzero relative cycle at the origin. Cutting a
putative filling one dimension higher recovers a filling in the previous
dimension. The base obstruction is the augmentation on a pair of
disjoint half spaces.

For a chart, stamp this class at a point after centering its coordinates.
Excision makes a representative in the available domain. A small change
of the center leaves the local class unchanged, using straight prisms
on the boundary. On an overlap, compare the two centered coordinates
after shrinking the representative. Differentiability gives a straight
homotopy to the derivative avoiding the puncture. A complex linear
isomorphism acts trivially because the complex interpolation is singular
at only finitely many parameters and their complement is connected.

The inverse coordinate functions in SmoothProj are only required to
be continuous. To prove complex differentiability of transitions we
normalize a common homogeneous coordinate. The derivative of each
normalized lift is injective by the real rank condition on the projector.
A linear left inverse of this derivative and the pointwise chain rule
give the complex derivative of the transition. Reversing the two charts
proves injectivity. Finally glue the compatible normalized local classes
over the compact set and detect nonvanishing at one point.
-/

section

/-!
The following support, subdivision, and word homotopy arguments
are taken from my proofs of R1.H3.R1.H1.R1.H2 and H3 in the same
branch, with the earlier word construction adapted from @tharunekam.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean (via LTS Wiki)
-- Source: https://github.com/William7743/open-math-agents/blob/013063e58e9bf4e17e662a02f3453ebe5f044e76/proofs/wp-hodge-conjecture.R3.H2.R1.H2.lean
-/

namespace SmallChainsProof

namespace W863SupportClasses

open OMA.S_wp_hodge_conjecture

variable {E : Type*} [TopologicalSpace E]

/-- Rational chains whose nonzero simplices have image in the specified set. -/
noncomputable def supportedChains (j : ℕ) (X : Set E) : Submodule ℚ (Chain j E) :=
  Finsupp.supported ℚ ℚ {s : Simplex j E | ∀ t, s t ∈ X}

theorem mem_supportedChains {j : ℕ} (X : Set E) (c : Chain j E) :
    c ∈ supportedChains j X ↔ ChainIn X c := by
  change ((↑c.support : Set (Simplex j E)) ⊆ {s | ∀ t, s t ∈ X}) ↔ _
  constructor
  · intro h s hs
    exact h (Finsupp.mem_support_iff.mpr hs)
  · intro h s hs
    exact h s (Finsupp.mem_support_iff.mp hs)

end W863SupportClasses

namespace W863SubdivisionMesh

open Set Metric
open scoped BigOperators

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def mean (v : ι → E) (S : Finset ι) : E :=
  (S.card : ℝ)⁻¹ • ∑ i ∈ S, v i

theorem mean_mem_convex (v : ι → E) (S : Finset ι) (hS : S.Nonempty)
    {C : Set E} (hc : Convex ℝ C) (hv : ∀ i ∈ S, v i ∈ C) : mean v S ∈ C := by
  have pos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have total : 0 < ∑ _i ∈ S, (1 : ℝ) := by simpa using pos
  have mem : S.centerMass (fun _ => (1 : ℝ)) v ∈ C :=
    hc.centerMass_mem (fun _ _ => zero_le_one) total hv
  simpa [mean, Finset.centerMass] using mem

theorem card_smul_centered (v : ι → E) (S : Finset ι) (hS : S.Nonempty) (x : E) :
    (S.card : ℝ) • (mean v S - x) = ∑ i ∈ S, (v i - x) := by
  have pos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  rw [smul_sub, mean, smul_smul, mul_inv_cancel₀ pos.ne', one_smul,
    Finset.sum_sub_distrib, Finset.sum_const, Nat.cast_smul_eq_nsmul]

/-- Exact size-dependent diameter bound. The centered sum on S cancels
identically, leaving at most one contribution of size D for each vertex of
T outside S. -/
theorem nested_ratio [DecidableEq ι] (v : ι → E) {S T : Finset ι}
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
theorem nested [DecidableEq ι] (v : ι → E) {S T : Finset ι} (hS : S.Nonempty)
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
theorem hull_diameter (v : ι → E) (S : Finset ι) {D : ℝ}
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

noncomputable def mix {j n : ℕ} (v : Fin (j+1) → BarySimplex n) (u : BarySimplex j) :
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

theorem mix_val_apply {j n : ℕ} (v : Fin (j+1) → BarySimplex n) (u : BarySimplex j)
    (i : Fin (n+1)) : (mix v u).val i = ∑ a, u.val a * (v a).val i := by
  change (∑ a, u.val a • (v a).val) i = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem continuous_mix {j n : ℕ} (v : Fin (j+1) → BarySimplex n) : Continuous (mix v) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  change Continuous (fun u : BarySimplex j => (mix v u).val i)
  simp only [mix_val_apply]
  exact continuous_finsetSum (Finset.univ : Finset (Fin (j+1))) fun a _ =>
    ((continuous_apply a).comp continuous_subtype_val).mul continuous_const

/-- Reindexing the source replaces the vertex list by its precomposition. -/
theorem mix_pre {j l n : ℕ} (v : Fin (l+1) → BarySimplex n)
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

/-- Reindexing target coordinates is a linear operation on the ambient
vectors; it therefore acts separately on every word vertex. -/
theorem mix_post {j n p : ℕ} (f : Fin (n+1) → Fin (p+1)) (v : Fin (j+1) → BarySimplex n)
    (u : BarySimplex j) :
    _root_.stdSimplex.map f (mix v u) = mix (fun i => _root_.stdSimplex.map f (v i)) u := by
  apply Subtype.ext
  change FunOnFinite.linearMap ℝ ℝ f (∑ a, u.val a • (v a).val) =
    ∑ a, u.val a • FunOnFinite.linearMap ℝ ℝ f (v a).val
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => map_smul _ _ _

theorem mix_vertices {j : ℕ} (u : BarySimplex j) :
    mix (fun i => _root_.stdSimplex.vertex (S := ℝ) i) u = u := by
  classical
  apply Subtype.ext
  funext i
  rw [mix_val_apply]
  change (∑ a, u.val a * (Pi.single a 1 : Fin (j+1) → ℝ) i) = u.val i
  simp [Pi.single_apply, mul_ite]

noncomputable def mean {j n : ℕ} (v : Fin (j+1) → BarySimplex n) : BarySimplex n :=
  mix v _root_.stdSimplex.barycenter

theorem map_mean {j n p : ℕ} (f : Fin (n+1) → Fin (p+1)) (v : Fin (j+1) → BarySimplex n) :
    _root_.stdSimplex.map f (mean v) = mean (fun i => _root_.stdSimplex.map f (v i)) :=
  mix_post f v _

variable {E : Type*} [TopologicalSpace E]

noncomputable def evaluate {j n : ℕ} (s : Simplex n E) (v : Fin (j+1) → BarySimplex n) :
    Simplex j E :=
  s.comp ⟨mix v, continuous_mix v⟩

theorem evaluate_face {j n : ℕ} (s : Simplex n E) (v : Fin (j+2) → BarySimplex n)
    (i : Fin (j+2)) :
    simplexFace (evaluate s v) i = evaluate s (v ∘ i.succAbove) :=
  ContinuousMap.ext fun u => congrArg s (mix_pre v i.succAbove u)

theorem evaluate_under_face {j n : ℕ} (s : Simplex (n+1) E) (v : Fin (j+1) → BarySimplex n)
    (i : Fin (n+2)) :
    evaluate (simplexFace s i) v = evaluate s (fun a => _root_.stdSimplex.map i.succAbove (v a)) :=
  ContinuousMap.ext fun u => congrArg s (mix_post i.succAbove v u)

noncomputable def realize {n : ℕ} (s : Simplex n E) (j : ℕ) :
    ((Fin (j+1) → BarySimplex n) →₀ ℚ) →ₗ[ℚ] Chain j E :=
  Finsupp.lmapDomain ℚ ℚ (evaluate s)

theorem realize_single {j n : ℕ} (s : Simplex n E) (v : Fin (j+1) → BarySimplex n) (a : ℚ) :
    realize s j (Finsupp.single v a) = Finsupp.single (evaluate s v) a :=
  Finsupp.mapDomain_single

theorem realize_inside {j n : ℕ} {X : Set E} (s : Simplex n E) (inside : ∀ u, s u ∈ X)
    (c : (Fin (j+1) → BarySimplex n) →₀ ℚ) : ChainIn X (realize s j c) := by
  classical
  intro t ht u
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (f := evaluate s) (s := c) (Finsupp.mem_support_iff.mpr ht))
  exact inside (mix v u)

end W863AffineWords

-- W863SubdivisionCenters
/- Barycenters of indexed faces of a word in the barycentric domain.
Full-word centers are the literal affine-word averages used in realization. -/

namespace W863SubdivisionCenters

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

noncomputable def faceCenter {j p : ℕ} (v : Fin (j+1) → BarySimplex p)
    (S : Finset (Fin (j+1))) (hS : S.Nonempty) : BarySimplex p :=
  ⟨W863SubdivisionMesh.mean (fun i => (v i).val) S,
    W863SubdivisionMesh.mean_mem_convex _ S hS
      (convex_stdSimplex ℝ (Fin (p+1))) fun i _ => (v i).property⟩

/-- This spelling is definitionally the center used by the affine evaluation
map, including when a word repeats some vertices. -/
noncomputable def center {p : ℕ} (j : ℕ) (v : Fin (j+1) → BarySimplex p) : BarySimplex p :=
  W863AffineWords.mean v

theorem center_map {j p q : ℕ} (f : Fin (p+1) → Fin (q+1)) (v : Fin (j+1) → BarySimplex p) :
    _root_.stdSimplex.map f (center j v) = center j (fun i => _root_.stdSimplex.map f (v i)) :=
  W863AffineWords.map_mean f v

theorem center_eq_full {j p : ℕ} (v : Fin (j+1) → BarySimplex p) :
    center j v = faceCenter v Finset.univ Finset.univ_nonempty := by
  apply Subtype.ext
  funext k
  change (W863AffineWords.mix v _root_.stdSimplex.barycenter).val k =
    (W863SubdivisionMesh.mean (fun i => (v i).val) Finset.univ) k
  rw [W863AffineWords.mix_val_apply]
  simp only [_root_.stdSimplex.barycenter_apply, W863SubdivisionMesh.mean, Finset.card_univ,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]

theorem faceCenter_singleton {j p : ℕ} (v : Fin (j+1) → BarySimplex p) (i : Fin (j+1)) :
    faceCenter v {i} (Finset.singleton_nonempty i) = v i := by
  apply Subtype.ext
  change W863SubdivisionMesh.mean (fun a => (v a).val) {i} = (v i).val
  simp [W863SubdivisionMesh.mean]

theorem faceCenter_image {a b p : ℕ} (v : Fin (b+1) → BarySimplex p)
    (f : Fin (a+1) ↪ Fin (b+1)) (S : Finset (Fin (a+1))) (hS : S.Nonempty) :
    faceCenter (fun i => v (f i)) S hS = faceCenter v (S.image f) (hS.image f) := by
  apply Subtype.ext
  change W863SubdivisionMesh.mean (fun i => (v (f i)).val) S =
    W863SubdivisionMesh.mean (fun i => (v i).val) (S.image f)
  simp only [W863SubdivisionMesh.mean, Finset.card_image_of_injective _ f.injective,
    Finset.sum_image (fun _ _ _ _ h => f.injective h)]

theorem nested_distance {j p : ℕ} (v : Fin (j+1) → BarySimplex p)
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
def Flag {j p : ℕ} (v w : Fin (j+1) → BarySimplex p) : Prop :=
  ∃ (F : Fin (j+1) → Finset (Fin (j+1))) (hn : ∀ i, (F i).Nonempty),
    (∀ i k, F i ⊆ F k ∨ F k ⊆ F i) ∧ ∀ i, w i = faceCenter v (F i) (hn i)

theorem zero {p : ℕ} (v : Fin 1 → BarySimplex p) : Flag v v := by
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
theorem cons {j p : ℕ} (v : Fin (j+2) → BarySimplex p) (i : Fin (j+2))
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

theorem mesh {j p : ℕ} {v w : Fin (j+1) → BarySimplex p} (flag : Flag v w)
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
theorem eventually_small (j : ℕ) (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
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

open scoped BigOperators
noncomputable section
abbrev Word (j : ℕ) (V : Type*) := Fin (j + 1) → V
abbrev Words (j : ℕ) (V : Type*) := Word j V →₀ ℚ

def drop {j : ℕ} {V : Type*} (v : Word (j + 1) V) (i : Fin (j + 2)) : Word j V :=
  v ∘ i.succAbove

def prepend {j : ℕ} {V : Type*} (a : V) (v : Word j V) : Word (j + 1) V :=
  Fin.cons a v

theorem drop_zero {j : ℕ} {V : Type*} (a : V) (v : Word j V) :
    drop (prepend a v) 0 = v := by
  funext i
  change Fin.cons (α := fun _ : Fin (j+2) => V) a v ((0 : Fin (j + 2)).succAbove i) = v i
  rw [Fin.succAbove_zero, Fin.cons_succ]

theorem drop_succ {j : ℕ} {V : Type*} (a : V) (v : Word (j + 1) V) (i : Fin (j + 2)) :
    drop (prepend a v) i.succ = prepend a (drop v i) :=
  Fin.cons_comp_succ_succAbove a v i

noncomputable def mapVertices {V W : Type*} (f : V → W) (j : ℕ) :
    Words j V →ₗ[ℚ] Words j W :=
  Finsupp.lmapDomain ℚ ℚ (fun v => f ∘ v)

theorem mapVertices_single {V W : Type*} (f : V → W) {j : ℕ} (v : Word j V) (a : ℚ) :
    mapVertices f j (Finsupp.single v a) = Finsupp.single (f ∘ v) a :=
  Finsupp.mapDomain_single

noncomputable def cone {V : Type*} (a : V) (j : ℕ) : Words j V →ₗ[ℚ] Words (j + 1) V :=
  Finsupp.lmapDomain ℚ ℚ (prepend a)

theorem cone_single {V : Type*} (a : V) {j : ℕ} (v : Word j V) (q : ℚ) :
    cone a j (Finsupp.single v q) = Finsupp.single (prepend a v) q :=
  Finsupp.mapDomain_single

theorem ext_single_one {j : ℕ} {V M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f g : Words j V →ₗ[ℚ] M) (h : ∀ v, f (Finsupp.single v 1) = g (Finsupp.single v 1)) :
    f = g := by
  apply Finsupp.lhom_ext
  intro v a
  have split : Finsupp.single v a = a • Finsupp.single v (1 : ℚ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [split, map_smul, map_smul, h]

noncomputable def boundary {V : Type*} (j : ℕ) : Words (j + 1) V →ₗ[ℚ] Words j V :=
  ∑ i : Fin (j + 2), (-1 : ℤ)^i.val •
    Finsupp.lmapDomain ℚ ℚ (fun v : Word (j+1) V => drop v i)

theorem boundary_single {V : Type*} {j : ℕ} (v : Word (j + 1) V) (a : ℚ) :
    boundary j (Finsupp.single v a) =
      ∑ i : Fin (j + 2), (-1 : ℤ) ^ i.val • Finsupp.single (drop v i) a := by
  rw [boundary,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply]
  exact congrArg (fun c : Words j V => (-1 : ℤ)^i.val • c) Finsupp.mapDomain_single

noncomputable def augmentation {V : Type*} : Words 0 V →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))

theorem augmentation_single {V : Type*} (v : Word 0 V) (a : ℚ) :
    augmentation (Finsupp.single v a) = a := by
  rw [augmentation, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

theorem augmentation_boundary {V : Type*} (c : Words 1 V) :
    augmentation (boundary 0 c) = 0 := by
  have h : augmentation.comp (boundary (V := V) 0) = 0 := by
    apply ext_single_one
    intro v
    change augmentation (boundary 0 (Finsupp.single v 1)) = 0
    rw [boundary_single, Fin.sum_univ_two, map_add, map_zsmul, map_zsmul,
      augmentation_single, augmentation_single]
    norm_num
  exact DFunLike.congr_fun h c

theorem boundary_cone_zero {V : Type*} (a : V) (c : Words 0 V) :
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

theorem boundary_cone {V : Type*} (a : V) (j : ℕ) (c : Words (j + 1) V) :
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

theorem map_cone {V W : Type*} (f : V → W) (a : V) (j : ℕ) (c : Words j V) :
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

theorem map_boundary {V W : Type*} (f : V → W) (j : ℕ) (c : Words (j + 1) V) :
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

theorem boundary_boundary {V : Type*} (j : ℕ) (c : Words (j+2) V) :
    boundary j (boundary (j+1) c) = 0 := by
  induction j with
  | zero =>
    have e : (boundary 0).comp (boundary (V := V) 1) = 0 := by
      apply ext_single_one
      intro v
      let u : Word 1 V := v ∘ Fin.succ
      have h : v = prepend (v 0) u := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      change boundary 0 (boundary 1 (Finsupp.single v 1)) = 0
      rw [h,← cone_single,boundary_cone,map_sub,boundary_cone_zero,augmentation_boundary,
        Finsupp.single_zero,sub_zero,sub_self]
    exact DFunLike.congr_fun e c
  | succ j ih =>
    have e : (boundary (j+1)).comp (boundary (V := V) (j+2)) = 0 := by
      apply ext_single_one
      intro v
      let u : Word (j+2) V := v ∘ Fin.succ
      have h : v = prepend (v 0) u := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      change boundary (j+1) (boundary (j+2) (Finsupp.single v 1)) = 0
      rw [h,← cone_single,boundary_cone,map_sub,boundary_cone,ih,map_zero,sub_zero,sub_self]
    exact DFunLike.congr_fun e c

end
end W863WordSubdivision

-- W863SubdivisionOperator
/- Subdivide a positive-dimensional word by coning its subdivided oriented boundary
at its center. Centers need no symmetry for the boundary identity. Vertex maps
that carry the chosen centers to centers commute with the resulting operator. -/

namespace W863WordSubdivision

open scoped BigOperators

abbrev Centers (V : Type*) := (j : ℕ) → Word j V → V

noncomputable def subdivide {V : Type*} (center : Centers V) :
    (j : ℕ) → Words j V →ₗ[ℚ] Words j V
  | 0 => LinearMap.id
  | j + 1 => Finsupp.linearCombination ℚ (fun v : Word (j + 1) V =>
      cone (center (j + 1) v) j (subdivide center j (boundary j (Finsupp.single v 1))))

theorem subdivide_zero {V : Type*} (center : Centers V) (c : Words 0 V) :
    subdivide center 0 c = c := rfl

theorem subdivide_single_succ {V : Type*} (center : Centers V) {j : ℕ}
    (v : Word (j + 1) V) :
    subdivide center (j + 1) (Finsupp.single v 1) =
      cone (center (j + 1) v) j (subdivide center j (boundary j (Finsupp.single v 1))) := by
  rw [subdivide, Finsupp.linearCombination_single, one_smul]

theorem boundary_subdivide {V : Type*} (center : Centers V) (j : ℕ) (c : Words (j + 1) V) :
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

theorem map_subdivide {V W : Type*} (f : V → W) (centerV : Centers V) (centerW : Centers W)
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
theorem mem_subdivide_single_succ {V : Type*} (center : Centers V) {j : ℕ}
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

theorem surviving_flag {p j : ℕ} (v w : Word j (BarySimplex p))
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

def Diameter {p j : ℕ} (D : ℝ) (w : Word j (BarySimplex p)) : Prop :=
  ∀ a b, dist (w a) (w b) ≤ D

noncomputable def bounded (j p : ℕ) (D : ℝ) : Submodule ℚ (Words j (BarySimplex p)) :=
  Finsupp.supported ℚ ℚ {w | Diameter D w}

theorem mem_bounded {j p : ℕ} (D : ℝ) (c : Words j (BarySimplex p)) :
    c ∈ bounded j p D ↔ ∀ w ∈ c.support, Diameter D w := by
  change ((↑c.support : Set (Word j (BarySimplex p))) ⊆ {w | Diameter D w}) ↔ _
  exact ⟨fun h _ hw => h hw, fun h w hw => h w hw⟩

theorem one_step {j p : ℕ} (D : ℝ) (hD : 0 ≤ D) :
    bounded j p D ≤ (bounded j p (((j : ℝ) / (j+1)) * D)).comap (subdivide center j) := by
  classical
  rw [bounded, Finsupp.supported_eq_span_single ℚ _, Submodule.span_le]
  rintro _ ⟨v, hv, rfl⟩
  change subdivide center j (Finsupp.single v 1) ∈ bounded j p _
  apply (mem_bounded _ _).mpr
  intro w hw
  exact W863SubdivisionFlags.mesh (surviving_flag v w hw) hD hv

theorem iterated {j p : ℕ} (D : ℝ) (hD : 0 ≤ D) (c : Words j (BarySimplex p))
    (hc : c ∈ bounded j p D) (N : ℕ) :
    ((subdivide center j)^[N]) c ∈ bounded j p (((j : ℝ) / (j+1))^N * D) := by
  induction N with
  | zero => simpa using hc
  | succ N ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact one_step _ (mul_nonneg (pow_nonneg (by positivity) _) hD) ih

theorem mix_mem_hull {p j : ℕ} (w : Word j (BarySimplex p)) (u : BarySimplex j) :
    (W863AffineWords.mix w u).val ∈
      convexHull ℝ ((fun i => (w i).val) '' ((Finset.univ : Finset (Fin (j+1))) : Set _)) := by
  change (∑ i, u.val i • (w i).val) ∈ _
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => u.property.1 i) u.property.2
    (fun i _ => subset_convexHull ℝ _ ⟨i, Finset.mem_univ _, rfl⟩)

theorem mix_diameter {p j : ℕ} (w : Word j (BarySimplex p)) {D : ℝ} (hw : Diameter D w)
    (u v : BarySimplex j) : dist (W863AffineWords.mix w u) (W863AffineWords.mix w v) ≤ D :=
  W863SubdivisionMesh.hull_diameter (fun i => (w i).val) Finset.univ
    (fun a _ b _ => hw a b) (mix_mem_hull w u) (mix_mem_hull w v)

/-- The degree j is fixed and there is a single depth after which all outputs,
including the entire affine image of each surviving word, are small. -/
theorem eventually_small {j p : ℕ} (c : Words j (BarySimplex p)) {ε : ℝ} (hε : 0 < ε) :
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

theorem mix_assoc {a b p : ℕ} (v : Word b (BarySimplex p)) (w : Word a (BarySimplex b))
    (u : BarySimplex a) : mix v (mix w u) = mix (mix v ∘ w) u := by
  apply Subtype.ext
  funext i
  simp only [mix_val_apply, Function.comp_apply, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ q, ∑ r, u.val r * (w r).val q * (v q).val i := rfl
    _ = ∑ r, ∑ q, u.val r * (w r).val q * (v q).val i := Finset.sum_comm
    _ = _ := by simp only [mul_assoc]

theorem mix_vertex {j n : ℕ} (v : Word j (BarySimplex n)) (a : Fin (j+1)) :
    mix v (_root_.stdSimplex.vertex (S := ℝ) a) = v a := by
  classical
  apply Subtype.ext
  funext i
  rw [mix_val_apply]
  change (∑ b, (Pi.single a 1 : Fin (j+1) → ℝ) b * (v b).val i) = (v a).val i
  simp [Pi.single_apply, ite_mul]

noncomputable def original (j : ℕ) : Words j (BarySimplex j) :=
  Finsupp.single (fun i => _root_.stdSimplex.vertex (S := ℝ) i) 1

theorem map_original {j n : ℕ} (v : Word j (BarySimplex n)) :
    mapVertices (mix v) j (original j) = Finsupp.single v 1 := by
  unfold original
  rw [mapVertices_single]
  exact congrArg (fun w : Word j (BarySimplex n) => Finsupp.single w (1 : ℚ))
    (funext (mix_vertex v))

variable {E : Type*} [TopologicalSpace E]

theorem realize_original {j : ℕ} (s : Simplex j E) :
    realize s j (original j) = Finsupp.single s 1 := by
  unfold original
  rw [realize_single]
  exact congrArg (fun t : Simplex j E => Finsupp.single t (1 : ℚ))
    (ContinuousMap.ext fun u => congrArg s (mix_vertices u))

theorem realize_under {j n p : ℕ} (s : Simplex p E) (v : Word n (BarySimplex p))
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

theorem realize_boundary {n : ℕ} (s : Simplex n E) (j : ℕ) (c : Words (j+1) (BarySimplex n)) :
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
noncomputable def lift (j l : ℕ) (T : Words l (BarySimplex j)) : Chain j E →ₗ[ℚ] Chain l E :=
  Finsupp.linearCombination ℚ fun s => realize s l T

theorem lift_single (j l : ℕ) (T : Words l (BarySimplex j)) (s : Simplex j E) (q : ℚ) :
    lift j l T (Finsupp.single s q) = q • realize s l T := by
  unfold lift
  rw [Finsupp.linearCombination_single]

theorem lift_realize {j l n : ℕ} (F : (p : ℕ) → Words j (BarySimplex p) →ₗ[ℚ] Words l (BarySimplex p))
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
theorem lift_ranges (j l : ℕ) (T : Words l (BarySimplex j)) (c : Chain j E)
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

noncomputable def homotopy (center : (j : ℕ) → Word j V → V) :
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

theorem boundary_homotopy_zero (center : (j : ℕ) → Word j V → V) (c : Words 0 V) :
    boundary 0 (homotopy center 0 c) = c - subdivide center 0 c := by
  simp only [homotopy, subdivide_zero, LinearMap.zero_apply, map_zero, sub_self]

theorem boundary_homotopy_succ (center : (j : ℕ) → Word j V → V) (j : ℕ) (c : Words (j+1) V) :
    boundary (j+1) (homotopy center (j+1) c) =
      c - subdivide center (j+1) c - homotopy center j (boundary j c) :=
  DFunLike.congr_fun (identityMaps center j) c

theorem map_homotopy (f : V → W) (vCenter : (j : ℕ) → Word j V → V)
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

noncomputable def subdivision (j : ℕ) : Chain j E →ₗ[ℚ] Chain j E :=
  lift j j (subdivide center j (original j))

noncomputable def correction (j : ℕ) : Chain j E →ₗ[ℚ] Chain (j+1) E :=
  lift j (j+1) (W863WordHomotopy.homotopy center j (original j))

private theorem affine_center {a b p : ℕ} (v : Word b (BarySimplex p))
    (w : Word a (BarySimplex b)) : mix v (center a w) = center a (mix v ∘ w) :=
  mix_assoc v w _root_.stdSimplex.barycenter

theorem subdivision_realize {n : ℕ} (s : Simplex n E) (j : ℕ) (c : Words j (BarySimplex n)) :
    subdivision j (realize s j c) = realize s j (subdivide center j c) :=
  lift_realize (fun p => subdivide (center (p := p)) j)
    (fun _ v w => map_subdivide (mix v) _ _ (fun _ u => affine_center v u) j w) s c

theorem correction_realize {n : ℕ} (s : Simplex n E) (j : ℕ) (c : Words j (BarySimplex n)) :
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

theorem boundary_subdivision (j : ℕ) (c : Chain (j+1) E) :
    boundary j (subdivision (j+1) c) = subdivision j (boundary j c) := by
  have h : (boundary j).comp (subdivision (E := E) (j+1)) = (subdivision j).comp (boundary j) := by
    apply ext_chain
    intro s
    change boundary j (subdivision (j+1) (Finsupp.single s 1)) =
      subdivision j (boundary j (Finsupp.single s 1))
    rw [← realize_original s]
    simp only [subdivision_realize, realize_boundary, boundary_subdivide]
  exact DFunLike.congr_fun h c

theorem boundary_correction_zero (c : Chain 0 E) :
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

theorem boundary_correction_succ (j : ℕ) (c : Chain (j+1) E) :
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

theorem boundary_correction_cycle {j : ℕ} (c : Chain j E) (hc : IsCycle c) :
    boundary j (correction j c) = c - subdivision j c := by
  cases j with
  | zero => exact boundary_correction_zero c
  | succ j =>
    change boundary j c = 0 at hc
    rw [boundary_correction_succ, hc, map_zero, sub_zero]

theorem subdivision_ranges {j : ℕ} (c : Chain j E) (t : Simplex j E) (ht : subdivision j c t ≠ 0) :
    ∃ s ∈ c.support, Set.range t ⊆ Set.range s :=
  lift_ranges j j _ c t ht

theorem correction_ranges {j : ℕ} (c : Chain j E) (t : Simplex (j+1) E) (ht : correction j c t ≠ 0) :
    ∃ s ∈ c.support, Set.range t ⊆ Set.range s :=
  lift_ranges j (j+1) _ c t ht

theorem iterate_realize {n : ℕ} (s : Simplex n E) (j N : ℕ) (c : Words j (BarySimplex n)) :
    ((subdivision j)^[N]) (realize s j c) = realize s j (((subdivide center j)^[N]) c) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, subdivision_realize, Function.iterate_succ_apply']

theorem iterate_single {j : ℕ} (s : Simplex j E) (N : ℕ) :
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
theorem iterate_preimage {j : ℕ} (c : Chain j E) (N : ℕ) (t : Simplex j E)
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

noncomputable def small (j : ℕ) (U : I → Set E) : Submodule ℚ (Chain j E) :=
  Finsupp.supported ℚ ℚ {s : Simplex j E | ∃ i, ∀ x, s x ∈ U i}

theorem mem_small {j : ℕ} (U : I → Set E) (c : Chain j E) :
    c ∈ small j U ↔ ∀ s ∈ c.support, ∃ i, ∀ x, s x ∈ U i := by
  change ((↑c.support : Set _) ⊆ {s : Simplex j E | ∃ i, ∀ x, s x ∈ U i}) ↔ _
  exact ⟨fun h _ hs => h hs, fun h s hs => h s hs⟩

theorem eventually_single {j : ℕ} (s : Simplex j E) (U : I → Set E)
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
theorem eventually_subordinate {j : ℕ} (c : Chain j E) (U : I → Set E)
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
theorem eventually_diameter {A : Type*} [PseudoMetricSpace A] {j : ℕ} (c : Chain j A)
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

theorem iterate_inside {j : ℕ} {X : Set E} (N : ℕ) (c : Chain j E) (hx : ChainIn X c) :
    ChainIn X (((subdivision j)^[N]) c) := by
  induction N with
  | zero => exact hx
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    exact inside_of_ranges ih (subdivision_ranges _)

theorem correction_inside {j : ℕ} {X : Set E} (c : Chain j E) (hx : ChainIn X c) :
    ChainIn X (correction j c) := inside_of_ranges hx (correction_ranges c)

private theorem subdivision_cycle {j : ℕ} (c : Chain j E) (hc : IsCycle c) :
    IsCycle (subdivision j c) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j c = 0 at hc
    change boundary j (subdivision (j+1) c) = 0
    rw [boundary_subdivision, hc, map_zero]

theorem iterate_cycle {j : ℕ} (N : ℕ) (c : Chain j E) (hc : IsCycle c) :
    IsCycle (((subdivision j)^[N]) c) := by
  induction N with
  | zero => exact hc
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    exact subdivision_cycle _ ih

/-- Telescoping the individual supported corrections gives the original
cycle minus its iterate, with the registered boundary sign. -/
theorem iterate_filling {j : ℕ} {X : Set E} (N : ℕ) (c : Chain j E)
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

theorem iterate_representative {j : ℕ} {X : Set E} (N : ℕ) (c : Chain j E)
    (hx : ChainIn X c) (hc : IsCycle c) :
    ChainIn X (((subdivision j)^[N]) c) ∧ IsCycle (((subdivision j)^[N]) c) ∧
      ∃ b : Chain (j+1) E, ChainIn X b ∧ boundary j b = c - ((subdivision j)^[N]) c :=
  ⟨iterate_inside N c hx, iterate_cycle N c hc, iterate_filling N c hx hc⟩

end W863RegisteredSubdivision

open OMA.S_wp_hodge_conjecture W863SmallChains W863RegisteredSubdivision
end SmallChainsProof

/-!
The elementary word and cone identities are adapted from @tharunekam
via the author's proof of R3.H2.R1.H2. Here boundary squared is
derived by induction on cones. The prism below uses two copies of
the vertices and applies to local homotopies.
-/

namespace WordPrism
open scoped BigOperators
noncomputable section
abbrev Word (j : ℕ) (V : Type*) := Fin (j + 1) → V
abbrev Words (j : ℕ) (V : Type*) := Word j V →₀ ℚ

def drop {j : ℕ} {V : Type*} (v : Word (j + 1) V) (i : Fin (j + 2)) : Word j V :=
  v ∘ i.succAbove

def prepend {j : ℕ} {V : Type*} (a : V) (v : Word j V) : Word (j + 1) V :=
  Fin.cons a v

theorem drop_zero {j : ℕ} {V : Type*} (a : V) (v : Word j V) :
    drop (prepend a v) 0 = v := by
  funext i
  change Fin.cons (α := fun _ : Fin (j+2) => V) a v ((0 : Fin (j + 2)).succAbove i) = v i
  rw [Fin.succAbove_zero, Fin.cons_succ]

theorem drop_succ {j : ℕ} {V : Type*} (a : V) (v : Word (j + 1) V) (i : Fin (j + 2)) :
    drop (prepend a v) i.succ = prepend a (drop v i) :=
  Fin.cons_comp_succ_succAbove a v i

noncomputable def mapVertices {V W : Type*} (f : V → W) (j : ℕ) :
    Words j V →ₗ[ℚ] Words j W :=
  Finsupp.lmapDomain ℚ ℚ (fun v => f ∘ v)

theorem mapVertices_single {V W : Type*} (f : V → W) {j : ℕ} (v : Word j V) (a : ℚ) :
    mapVertices f j (Finsupp.single v a) = Finsupp.single (f ∘ v) a :=
  Finsupp.mapDomain_single

noncomputable def cone {V : Type*} (a : V) (j : ℕ) : Words j V →ₗ[ℚ] Words (j + 1) V :=
  Finsupp.lmapDomain ℚ ℚ (prepend a)

theorem cone_single {V : Type*} (a : V) {j : ℕ} (v : Word j V) (q : ℚ) :
    cone a j (Finsupp.single v q) = Finsupp.single (prepend a v) q :=
  Finsupp.mapDomain_single

theorem ext_single_one {j : ℕ} {V M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f g : Words j V →ₗ[ℚ] M) (h : ∀ v, f (Finsupp.single v 1) = g (Finsupp.single v 1)) :
    f = g := by
  apply Finsupp.lhom_ext
  intro v a
  have split : Finsupp.single v a = a • Finsupp.single v (1 : ℚ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [split, map_smul, map_smul, h]

noncomputable def boundary {V : Type*} (j : ℕ) : Words (j + 1) V →ₗ[ℚ] Words j V :=
  ∑ i : Fin (j + 2), (-1 : ℤ)^i.val •
    Finsupp.lmapDomain ℚ ℚ (fun v : Word (j+1) V => drop v i)

theorem boundary_single {V : Type*} {j : ℕ} (v : Word (j + 1) V) (a : ℚ) :
    boundary j (Finsupp.single v a) =
      ∑ i : Fin (j + 2), (-1 : ℤ) ^ i.val • Finsupp.single (drop v i) a := by
  rw [boundary,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply]
  exact congrArg (fun c : Words j V => (-1 : ℤ)^i.val • c) Finsupp.mapDomain_single

noncomputable def augmentation {V : Type*} : Words 0 V →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))

theorem augmentation_single {V : Type*} (v : Word 0 V) (a : ℚ) :
    augmentation (Finsupp.single v a) = a := by
  rw [augmentation, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

theorem augmentation_boundary {V : Type*} (c : Words 1 V) :
    augmentation (boundary 0 c) = 0 := by
  have h : augmentation.comp (boundary (V := V) 0) = 0 := by
    apply ext_single_one
    intro v
    change augmentation (boundary 0 (Finsupp.single v 1)) = 0
    rw [boundary_single, Fin.sum_univ_two, map_add, map_zsmul, map_zsmul,
      augmentation_single, augmentation_single]
    norm_num
  exact DFunLike.congr_fun h c

theorem boundary_cone_zero {V : Type*} (a : V) (c : Words 0 V) :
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

theorem boundary_cone {V : Type*} (a : V) (j : ℕ) (c : Words (j + 1) V) :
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

theorem map_cone {V W : Type*} (f : V → W) (a : V) (j : ℕ) (c : Words j V) :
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

theorem map_boundary {V W : Type*} (f : V → W) (j : ℕ) (c : Words (j + 1) V) :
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

theorem boundary_boundary {V : Type*} (j : ℕ) (c : Words (j+2) V) :
    boundary j (boundary (j+1) c) = 0 := by
  induction j with
  | zero =>
    have e : (boundary 0).comp (boundary (V := V) 1) = 0 := by
      apply ext_single_one
      intro v
      let u : Word 1 V := v ∘ Fin.succ
      have h : v = prepend (v 0) u := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      change boundary 0 (boundary 1 (Finsupp.single v 1)) = 0
      rw [h,← cone_single,boundary_cone,map_sub,boundary_cone_zero,augmentation_boundary,
        Finsupp.single_zero,sub_zero,sub_self]
    exact DFunLike.congr_fun e c
  | succ j ih =>
    have e : (boundary (j+1)).comp (boundary (V := V) (j+2)) = 0 := by
      apply ext_single_one
      intro v
      let u : Word (j+2) V := v ∘ Fin.succ
      have h : v = prepend (v 0) u := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      change boundary (j+1) (boundary (j+2) (Finsupp.single v 1)) = 0
      rw [h,← cone_single,boundary_cone,map_sub,boundary_cone,ih,map_zero,sub_zero,sub_self]
    exact DFunLike.congr_fun e c

end
end WordPrism

namespace WordPrism
open scoped BigOperators
noncomputable section
variable {V W : Type*}

def level (r : Fin 2) (v : V) := (v,r)
def both (f : V → W) (v : V × Fin 2) := (f v.1,v.2)

def ends (j : ℕ) : Words j V →ₗ[ℚ] Words j (V × Fin 2) :=
  mapVertices (level 0) j - mapVertices (level 1) j

theorem ends_single {j : ℕ} (v : Word j V) :
    ends j (Finsupp.single v 1) = Finsupp.single (level 0 ∘ v) 1 -
      Finsupp.single (level 1 ∘ v) 1 := by
  rw [ends,LinearMap.sub_apply,mapVertices_single,mapVertices_single]

theorem ends_boundary (j : ℕ) (c : Words (j+1) V) :
    boundary j (ends (j+1) c) = ends j (boundary j c) := by
  rw [ends,ends,LinearMap.sub_apply,LinearMap.sub_apply,map_sub,map_boundary,map_boundary]

def bridge : (j : ℕ) → Words j V →ₗ[ℚ] Words (j+1) (V × Fin 2)
  | 0 => Finsupp.linearCombination ℚ fun v => cone (level 0 (v 0)) 0 (ends 0 (Finsupp.single v 1))
  | j+1 => Finsupp.linearCombination ℚ fun v =>
      cone (level 0 (v 0)) (j+1) (ends (j+1) (Finsupp.single v 1) -
        bridge j (boundary j (Finsupp.single v 1)))

lemma base_unit (v : Word 0 V) : bridge 0 (Finsupp.single v 1) =
    cone (level 0 (v 0)) 0 (ends 0 (Finsupp.single v 1)) := by
  rw [bridge,Finsupp.linearCombination_single,one_smul]

lemma step_unit {j : ℕ} (v : Word (j+1) V) : bridge (j+1) (Finsupp.single v 1) =
    cone (level 0 (v 0)) (j+1) (ends (j+1) (Finsupp.single v 1) -
      bridge j (boundary j (Finsupp.single v 1))) := by
  rw [bridge,Finsupp.linearCombination_single,one_smul]

theorem base_bridge (c : Words 0 V) : boundary 0 (bridge 0 c) = ends 0 c := by
  have h : (boundary 0).comp (bridge (V := V) 0) = ends 0 := by
    apply ext_single_one
    intro v
    rw [LinearMap.comp_apply,base_unit,boundary_cone_zero,ends_single,
      map_sub,augmentation_single,augmentation_single,sub_self,Finsupp.single_zero,sub_zero]
  exact DFunLike.congr_fun h c

theorem step_bridge (j : ℕ) (c : Words (j+1) V) :
    boundary (j+1) (bridge (j+1) c) = ends (j+1) c - bridge j (boundary j c) := by
  suffices eq : (boundary (j+1)).comp (bridge (V := V) (j+1)) =
      ends (j+1) - (bridge j).comp (boundary j) from DFunLike.congr_fun eq c
  apply ext_single_one
  intro v
  have closed : boundary j (ends (j+1) (Finsupp.single v 1) -
      bridge j (boundary j (Finsupp.single v 1))) = 0 := by
    rw [map_sub,ends_boundary]
    cases j with
    | zero => rw [base_bridge,sub_self]
    | succ j => rw [step_bridge j,boundary_boundary,map_zero,sub_zero,sub_self]
  rw [LinearMap.comp_apply,step_unit,boundary_cone,closed,map_zero,sub_zero]
  rfl

theorem bridge_natural (f : V → W) (j : ℕ) (c : Words j V) :
    mapVertices (both f) (j+1) (bridge j c) = bridge j (mapVertices f j c) := by
  have e (j : ℕ) : (mapVertices (both f) (j+1)).comp (bridge j) =
      (bridge j).comp (mapVertices f j) := by
    induction j with
    | zero =>
      apply ext_single_one
      intro v
      simp only [LinearMap.comp_apply,base_unit,map_cone,mapVertices_single,ends_single,map_sub]
      rfl
    | succ j ih =>
      apply ext_single_one
      intro v
      simp only [LinearMap.comp_apply,step_unit,map_cone,mapVertices_single,ends_single,map_sub]
      have prev := DFunLike.congr_fun ih (boundary j (Finsupp.single v 1))
      change mapVertices (both f) (j+1) (bridge j _) = bridge j _ at prev
      rw [prev,map_boundary,mapVertices_single]
      rfl
  exact DFunLike.congr_fun (e j) c

end
end WordPrism

namespace WordPrism
open scoped BigOperators
noncomputable section
open OMA.S_wp_hodge_conjecture hiding boundary

variable {V W E : Type} [TopologicalSpace E]

abbrev edge (j : ℕ) {E : Type} [TopologicalSpace E] :
    Chain (j+1) E →ₗ[ℚ] Chain j E := OMA.S_wp_hodge_conjecture.boundary j

lemma agree {A B : Type} [AddCommGroup B] [Module ℚ B]
    (f g : (A →₀ ℚ) →ₗ[ℚ] B) (c : A →₀ ℚ)
    (h : ∀ a, c a ≠ 0 → f (Finsupp.single a 1) = g (Finsupp.single a 1)) :
    f c = g c := by
  have e : c = ∑ a ∈ c.support, c a • Finsupp.single a (1:ℚ) := by
    simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
    exact (Finsupp.sum_single c).symm
  rw [e,map_sum,map_sum]
  exact Finset.sum_congr rfl fun a ha => by rw [map_smul,map_smul,h a (Finsupp.mem_support_iff.mp ha)]

lemma carry {A B : Type} (f : (A →₀ ℚ) →ₗ[ℚ] (B →₀ ℚ)) (c : A →₀ ℚ) (P : B → Prop)
    (h : ∀ a, c a ≠ 0 → ∀ b, (f (Finsupp.single a 1)) b ≠ 0 → P b) :
    ∀ b, f c b ≠ 0 → P b := by
  let S := Finsupp.supported ℚ ℚ {b | P b}
  have sub : f c ∈ S := by
    have e : c = ∑ a ∈ c.support, c a • Finsupp.single a (1:ℚ) := by
      simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
      exact (Finsupp.sum_single c).symm
    rw [e,map_sum]
    apply S.sum_mem
    intro a ha
    rw [map_smul]
    apply S.smul_mem
    apply (Finsupp.mem_supported ℚ _).mpr
    exact fun b hb => h a (Finsupp.mem_support_iff.mp ha) b (Finsupp.mem_support_iff.mp hb)
  exact fun b hb => (Finsupp.mem_supported ℚ _).mp sub (Finsupp.mem_support_iff.mpr hb)

lemma on_single {B : Type} (P : B → Prop) (b : B) (h : P b) (q : ℚ) :
    ∀ z, (Finsupp.single b q) z ≠ 0 → P z := by
  intro z nz
  by_cases e : b = z
  · exact e ▸ h
  · exact (nz (Finsupp.single_eq_of_ne (Ne.symm e))).elim

theorem edge_unit {j : ℕ} (s : Simplex (j+1) E) :
    edge j (Finsupp.single s 1) =
      ∑ i : Fin (j+2), (-1 : ℤ)^i.val • Finsupp.single (simplexFace s i) (1 : ℚ) := by
  unfold edge OMA.S_wp_hodge_conjecture.boundary
  rw [Finsupp.linearCombination_single, one_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finsupp.smul_single, zsmul_eq_mul]
  simp

def readWords (f : (j : ℕ) → Word j V → Simplex j E) (j : ℕ) :
    Words j V →ₗ[ℚ] Chain j E := Finsupp.lmapDomain ℚ ℚ (f j)

lemma read_unit (f : (j : ℕ) → Word j V → Simplex j E) {j : ℕ} (v : Word j V) :
    readWords f j (Finsupp.single v 1) = Finsupp.single (f j v) 1 :=
  Finsupp.mapDomain_single

lemma read_edge (f : (j : ℕ) → Word j V → Simplex j E)
    (hf : ∀ j (v : Word (j+1) V) i, simplexFace (f (j+1) v) i = f j (drop v i))
    (j : ℕ) (c : Words (j+1) V) :
    edge j (readWords f (j+1) c) = readWords f j (boundary j c) := by
  apply agree ((edge j).comp (readWords f (j+1))) ((readWords f j).comp (boundary j)) c
  intro v _
  rw [LinearMap.comp_apply,LinearMap.comp_apply,read_unit,edge_unit,boundary_single,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,read_unit,hf]

def precompose {n : ℕ} (s : Simplex n E) (j : ℕ)
    (v : Word j (Fin (n+1))) : Simplex j E :=
  s.comp ⟨_root_.stdSimplex.map v, _root_.stdSimplex.continuous_map v⟩

lemma precompose_face {n : ℕ} (s : Simplex n E) (j : ℕ)
    (v : Word (j+1) (Fin (n+1))) (i : Fin (j+2)) :
    simplexFace (precompose s (j+1) v) i = precompose s j (drop v i) := by
  apply ContinuousMap.ext
  intro x
  exact congrArg s (_root_.stdSimplex.map_comp_apply _ _ x)

lemma read_id {n : ℕ} (s : Simplex n E) :
    readWords (precompose s) n (Finsupp.single id 1) = Finsupp.single s 1 := by
  rw [read_unit]
  have e : precompose s n id = s := by
    apply ContinuousMap.ext
    intro x
    exact congrArg s (_root_.stdSimplex.map_id_apply x)
  rw [e]

lemma edge_square (j : ℕ) (c : Chain (j+2) E) : edge j (edge (j+1) c) = 0 := by
  apply agree ((edge j).comp (edge (j+1))) 0 c
  intro s _
  rw [LinearMap.comp_apply,← read_id s,read_edge _ (precompose_face s),
    read_edge _ (precompose_face s),boundary_boundary,map_zero]
  rfl

lemma edge_cycle (j : ℕ) (c : Chain (j+1) E) : IsCycle (edge j c) := by
  cases j with
  | zero => trivial
  | succ j => exact edge_square _ _

end
end WordPrism

namespace WordPrism
open scoped BigOperators
noncomputable section
open OMA.S_wp_hodge_conjecture hiding boundary
variable {E : Type} [TopologicalSpace E] {n j : ℕ}

abbrev Block (n : ℕ) (E : Type) [TopologicalSpace E] :=
  C(BarySimplex n × BarySimplex 1, E)

def blockSimplex (H : Block n E) (j : ℕ) (v : Word j (Fin (n+1) × Fin 2)) : Simplex j E :=
  H.comp ⟨fun u => (_root_.stdSimplex.map (Prod.fst ∘ v) u, _root_.stdSimplex.map (Prod.snd ∘ v) u),
    (_root_.stdSimplex.continuous_map _).prodMk (_root_.stdSimplex.continuous_map _)⟩

def slice (H : Block n E) (r : Fin 2) : Simplex n E :=
  H.comp ⟨fun u => (u,_root_.stdSimplex.vertex r),continuous_id.prodMk continuous_const⟩

lemma map_fixed (r : Fin 2) (x : BarySimplex j) :
    _root_.stdSimplex.map (fun _ => r) x = _root_.stdSimplex.vertex r := by
  apply Subtype.ext
  funext i
  change FunOnFinite.linearMap ℝ ℝ (fun _ : Fin (j+1) => r) x.val i =
    (Pi.single r (1:ℝ) : Fin 2 → ℝ) i
  rw [FunOnFinite.linearMap_apply_apply]
  by_cases e : r = i
  · subst i
    simp [x.property.2]
  · simp [e,Ne.symm e]

lemma block_level (H : Block n E) (r : Fin 2) :
    blockSimplex H n (level r ∘ id) = slice H r := by
  apply ContinuousMap.ext
  intro x
  change H (_root_.stdSimplex.map id x,_root_.stdSimplex.map (fun _ => r) x) =
    H (x,_root_.stdSimplex.vertex r)
  rw [map_fixed,_root_.stdSimplex.map_id_apply]

lemma block_edge (H : Block n E) (j : ℕ) (v : Word (j+1) (Fin (n+1) × Fin 2)) (i : Fin (j+2)) :
    simplexFace (blockSimplex H (j+1) v) i = blockSimplex H j (drop v i) := by
  apply ContinuousMap.ext
  intro x
  simp only [blockSimplex,simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
    _root_.stdSimplex.map_comp_apply]
  rfl

def prism (H : Block n E) : Chain (n+1) E :=
  readWords (blockSimplex H) (n+1) (bridge n (Finsupp.single id 1))

lemma read_ends (H : Block n E) :
    readWords (blockSimplex H) n (ends n (Finsupp.single id 1)) =
      Finsupp.single (slice H 0) 1 - Finsupp.single (slice H 1) 1 := by
  rw [ends_single,map_sub,read_unit,read_unit,block_level,block_level]

lemma prism_inside {X : Set E} {H : Block n E} (h : ∀ x, H x ∈ X) : ChainIn X (prism H) := by
  unfold prism
  refine carry (readWords (blockSimplex H) (n+1)) _ (fun s : Simplex (n+1) E => ∀ x, s x ∈ X) ?_
  intro v _
  rw [read_unit]
  exact on_single (fun s : Simplex (n+1) E => ∀ x, s x ∈ X) _ (fun _ => h _) _

lemma prism_face (H : Block (n+1) E) (G : Block n E) (i : Fin (n+2))
    (e : ∀ x r, H (_root_.stdSimplex.map i.succAbove x,r) = G (x,r)) :
    readWords (blockSimplex H) (n+1)
        (bridge n (Finsupp.single (drop id i) 1)) = prism G := by
  have ed : Finsupp.single (drop id i) (1:ℚ) =
      mapVertices i.succAbove n (Finsupp.single id 1) := by rw [mapVertices_single]; rfl
  rw [ed,← bridge_natural,prism]
  apply agree ((readWords (blockSimplex H) (n+1)).comp (mapVertices (both i.succAbove) (n+1)))
    (readWords (blockSimplex G) (n+1))
  intro v _
  rw [LinearMap.comp_apply,mapVertices_single,read_unit,read_unit]
  have eq : blockSimplex H (n+1) (both i.succAbove ∘ v) = blockSimplex G (n+1) v := by
    apply ContinuousMap.ext
    intro u
    have he := e (_root_.stdSimplex.map (Prod.fst ∘ v) u) (_root_.stdSimplex.map (Prod.snd ∘ v) u)
    rw [_root_.stdSimplex.map_comp_apply] at he
    exact he
  rw [eq]

end
end WordPrism

namespace WordPrism
open scoped BigOperators
noncomputable section
open OMA.S_wp_hodge_conjecture hiding boundary
variable {E : Type} [TopologicalSpace E]

abbrev Motion (E : Type) [TopologicalSpace E] := (n : ℕ) → Simplex n E → Block n E

def sweep (H : Motion E) (n : ℕ) : Chain n E →ₗ[ℚ] Chain (n+1) E :=
  Finsupp.linearCombination ℚ (fun s => prism (H n s))

def push (f : (n : ℕ) → Simplex n E → Simplex n E) (n : ℕ) :
    Chain n E →ₗ[ℚ] Chain n E := Finsupp.lmapDomain ℚ ℚ (f n)

lemma push_one (f : (n : ℕ) → Simplex n E → Simplex n E) {n : ℕ} (s : Simplex n E) :
    push f n (Finsupp.single s 1) = Finsupp.single (f n s) 1 := Finsupp.mapDomain_single

lemma sweep_one (H : Motion E) {n : ℕ} (s : Simplex n E) :
    sweep H n (Finsupp.single s 1) = prism (H n s) := by
  rw [sweep,Finsupp.linearCombination_single,one_smul]

/-- The family only needs face compatibility on the chosen simplices.
The endpoint at time zero is the input. -/
lemma sweep_bound (G : (n : ℕ) → Simplex n E → Prop)
    (H : Motion E) (f : (n : ℕ) → Simplex n E → Simplex n E)
    (start : ∀ n s, G n s → slice (H n s) 0 = s)
    (finish : ∀ n s, G n s → slice (H n s) 1 = f n s)
    (nat : ∀ n s, G (n+1) s → ∀ i x r,
      H (n+1) s (_root_.stdSimplex.map (Fin.succAbove i) x,r) =
        H n (simplexFace s i) (x,r))
    {j : ℕ} (c : Chain j E) (hc : IsCycle c) (good : ∀ s, c s ≠ 0 → G j s) :
    edge j (sweep H j c) = c - push f j c := by
  cases j with
  | zero =>
    refine agree ((edge 0).comp (sweep H 0)) (LinearMap.id - push f 0) c ?_
    intro s hs
    rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,sweep_one,push_one,
      prism,read_edge _ (block_edge _),base_bridge,read_ends,
      start _ _ (good _ hs),finish _ _ (good _ hs)]
  | succ j =>
    have h : edge (j+1) (sweep H (j+1) c) =
        (c - push f (j+1) c) - sweep H j (edge j c) := by
      refine agree ((edge (j+1)).comp (sweep H (j+1)))
        ((LinearMap.id - push f (j+1)) - (sweep H j).comp (edge j)) c ?_
      intro s hs
      rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.sub_apply,
        LinearMap.id_apply,LinearMap.comp_apply,sweep_one,push_one,prism,
        read_edge _ (block_edge _),step_bridge,map_sub,read_ends,start _ _ (good _ hs),
        finish _ _ (good _ hs),boundary_single,map_sum,map_sum,edge_unit,map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [map_zsmul,map_zsmul,map_zsmul,sweep_one]
      exact congrArg (fun z : Chain (j+1) E => (-1:ℤ)^i.val • z)
        (prism_face _ _ i (nat j s (good s hs) i))
    change edge j c = 0 at hc
    rw [h,hc,map_zero,sub_zero]

lemma sweep_inside {X : Set E} (H : Motion E) {j : ℕ} {c : Chain j E}
    (inside : ∀ s, c s ≠ 0 → ∀ x, H j s x ∈ X) : ChainIn X (sweep H j c) := by
  refine carry (sweep H j) c (fun s : Simplex (j+1) E => ∀ x, s x ∈ X) ?_
  intro s hs
  rw [sweep_one]
  exact prism_inside (inside s hs)

lemma moved_cycle {j : ℕ} {a c : Chain j E} {b : Chain (j+1) E}
    (hc : IsCycle c) (h : edge j b = c - a) : IsCycle a := by
  cases j with
  | zero => trivial
  | succ j =>
    have e := edge_square j b
    change edge j c = 0 at hc
    change edge j a = 0
    rw [h,map_sub,hc,zero_sub,neg_eq_zero] at e
    exact e

end
end WordPrism

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E : Type} [TopologicalSpace E] {j : ℕ} {X U V Y : Set E}

def On (X : Set E) {j : ℕ} (c : Chain j E) : Prop := ChainIn X c

namespace On
open SmallChainsProof.W863SupportClasses
variable {c d : Chain j E}

lemma mem (X : Set E) (c : Chain j E) : c ∈ supportedChains j X ↔ On X c :=
  mem_supportedChains X c

lemma mono (h : On X c) (s : X ⊆ Y) : On Y c :=
  fun t ht x => s (h t ht x)

lemma both (h : On X c) (g : On Y c) : On (X ∩ Y) c :=
  fun s hs x => ⟨h s hs x,g s hs x⟩

lemma zero (X : Set E) : On X (0 : Chain j E) :=
  (mem X 0).mp (zero_mem _)

lemma univ (c : Chain j E) : On Set.univ c := fun _ _ _ => trivial

lemma empty (h : On ∅ c) : c = 0 := by
  ext s
  by_contra hn
  exact h s hn (_root_.stdSimplex.vertex 0)

lemma add (h : On X c) (g : On X d) : On X (c+d) :=
  (mem X _).mp (add_mem ((mem X c).mpr h) ((mem X d).mpr g))

lemma sub (h : On X c) (g : On X d) : On X (c-d) :=
  (mem X _).mp (sub_mem ((mem X c).mpr h) ((mem X d).mpr g))

lemma neg (h : On X c) : On X (-c) :=
  (mem X _).mp (neg_mem ((mem X c).mpr h))

lemma scale (h : On X c) (r : ℚ) : On X (r • c) :=
  (mem X _).mp ((supportedChains j X).smul_mem r ((mem X c).mpr h))

lemma sum {I : Type} {S : Finset I} {u : I → Chain j E}
    (h : ∀ i ∈ S, On X (u i)) : On X (∑ i ∈ S, u i) :=
  (mem X _).mp (Submodule.sum_mem _ fun i hi => (mem X _).mpr (h i hi))

lemma atom {s : Simplex j E} (r : ℚ) (h : ∀ x, s x ∈ X) :
    On X (Finsupp.single s r) := by
  classical
  intro t ht
  have : t = s := by
    by_contra ne
    exact ht (Finsupp.single_eq_of_ne ne)
  exact this.symm ▸ h

lemma bd {c : Chain (j+1) E} (h : On X c) : On X (boundary j c) := by
  apply WordPrism.carry (boundary j) c (fun s => ∀ t, s t ∈ X)
  intro s hs
  change On X (boundary j (Finsupp.single s 1))
  rw [boundary,Finsupp.linearCombination_single,one_smul]
  exact sum fun _ _ => atom _ fun x => h s hs _

lemma support {s : Simplex j E} (h : On X c) (hs : s ∈ c.support) (x) :
    s x ∈ X := h s (Finsupp.mem_support_iff.mp hs) x

end On

def carrier (c : Chain j E) : Set E := ⋃ s ∈ c.support, range s

lemma compact_carrier (c : Chain j E) : IsCompact (carrier c) :=
  c.support.isCompact_biUnion fun s _ => isCompact_range s.continuous

lemma on_carrier (c : Chain j E) : On (carrier c) c :=
  fun s hs t => mem_iUnion.mpr ⟨s,mem_iUnion.mpr
    ⟨Finsupp.mem_support_iff.mpr hs,t,rfl⟩⟩

lemma On.carrier_sub {c : Chain j E} (h : On X c) : carrier c ⊆ X := by
  intro x hx
  obtain ⟨s,hx⟩ := mem_iUnion.mp hx
  obtain ⟨hs,t,rfl⟩ := mem_iUnion.mp hx
  exact h.support hs t

lemma misses {x : E} {c : Chain j E} :
    On {x}ᶜ c ↔ x ∉ carrier c := by
  constructor
  · intro h hx
    exact h.carrier_sub hx rfl
  · intro h
    exact (on_carrier c).mono fun y hy he => h ((show y = x from he) ▸ hy)

lemma On.near [T2Space E] {x : E} {c : Chain j E} (h : On {x}ᶜ c) :
    ∀ᶠ y in 𝓝 x, On {y}ᶜ c :=
  ((compact_carrier c).isClosed.isOpen_compl.eventually_mem (misses.mp h)).mono
    fun _ hy => misses.mpr hy

def Cut (U V : Set E) {j : ℕ} (c : Chain j E) : Prop :=
  ∃ u v, On U u ∧ On V v ∧ c = u+v

namespace Cut

lemma of_small {c : Chain j E}
    (h : ∀ s ∈ c.support, (∀ x, s x ∈ U) ∨ (∀ x, s x ∈ V)) : Cut U V c := by
  classical
  let u := c.filter (fun s => ∀ x, s x ∈ U)
  refine ⟨u,c-u,?_,?_,by abel⟩
  · intro s hs
    by_contra hn
    exact hs (by simp only [u,Finsupp.filter_apply,if_neg hn])
  · intro s hs
    by_cases e : ∀ x, s x ∈ U
    · exact False.elim (hs (by simp only [u,Finsupp.sub_apply,Finsupp.filter_apply,if_pos e,sub_self]))
    have a : s ∈ c.support := by
      rw [Finsupp.mem_support_iff]
      simpa only [u,Finsupp.sub_apply,Finsupp.filter_apply,if_neg e,sub_zero] using hs
    exact (h s a).resolve_left e

lemma left {c : Chain j E} (h : On U c) (V : Set E) : Cut U V c :=
  ⟨c,0,h,On.zero V,(add_zero _).symm⟩

lemma zero (U V : Set E) : Cut U V (0 : Chain j E) := left (On.zero U) V

lemma add {c d : Chain j E} (h : Cut U V c) (g : Cut U V d) : Cut U V (c+d) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  obtain ⟨r,s,hr,hs,rfl⟩ := g
  exact ⟨_,_,hu.add hr,hv.add hs,by abel⟩

open SmallChainsProof.W863RegisteredSubdivision SmallChainsProof.W863SmallChains

lemma corrections {c : Chain j E} (h : Cut U V c) : Cut U V (correction j c) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  exact ⟨_,_,correction_inside _ hu,correction_inside _ hv,map_add _ _ _⟩

lemma subdivide {c : Chain j E} (h : Cut U V c) : Cut U V (subdivision j c) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  exact ⟨_,_,iterate_inside 1 u hu,iterate_inside 1 v hv,map_add _ _ _⟩

lemma descend (N : ℕ) (c : Chain (j+1) E) (hc : On X c)
    (b : Cut U V (boundary j c)) (h : Cut U V (((subdivision (j+1))^[N]) c)) :
    ∃ w : Chain (j+2) E, On X w ∧ Cut U V (c - boundary (j+1) w) := by
  induction N generalizing c with
  | zero => exact ⟨0,On.zero X,by rw [map_zero,sub_zero]; exact h⟩
  | succ N ih =>
    rw [Function.iterate_succ_apply] at h
    have d := b.subdivide
    rw [← boundary_subdivision] at d
    obtain ⟨w,hw,cut⟩ := ih _ (show On X (subdivision (j+1) c) from iterate_inside 1 _ hc) d h
    refine ⟨w+correction (j+1) c,hw.add (correction_inside _ hc),?_⟩
    rw [map_add,boundary_correction_succ]
    convert cut.add b.corrections using 1
    abel

lemma split {A B : Set E} {c : Chain (j+1) E}
    (hc : On X c) (op : IsOpen A) (oq : IsOpen B) (cov : On (A ∪ B) c)
    (l : X ∩ A ⊆ U) (r : X ∩ B ⊆ V) (b : Cut U V (boundary j c)) :
    ∃ w : Chain (j+2) E, On X w ∧ Cut U V (c - boundary (j+1) w) := by
  let O : Bool → Set E := fun u => if u then B else A
  have os (u : Bool) : IsOpen (O u) := by cases u <;> simp [O,op,oq]
  have cv (s : Simplex (j+1) E) (hs : s ∈ c.support) (y) : ∃ i, s y ∈ O i := by
    rcases cov.support hs y with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨N,hN⟩ := eventually_subordinate c O os cv
  apply descend N c hc b
  have hy : On X (((subdivision (j+1))^[N]) c) := iterate_inside _ _ hc
  apply of_small
  intro s hs
  obtain ⟨i,hi⟩ := (mem_small O _).mp (hN N le_rfl) s hs
  cases i
  · exact Or.inl fun y => l ⟨hy.support hs y,hi y⟩
  · exact Or.inr fun y => r ⟨hy.support hs y,hi y⟩

end Cut

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {j : ℕ}
    {X U V : Set E} {Y : Set F} {c d : Chain j E}

/-- Bounds in a set. The right hand side is an equality of actual chains. -/
def Fills (X : Set E) {j : ℕ} (c : Chain j E) : Prop :=
  ∃ w : Chain (j+1) E, On X w ∧ boundary j w = c

namespace Fills

lemma mono (h : Fills X c) (g : X ⊆ U) : Fills U c := by
  obtain ⟨w,hw,rfl⟩ := h
  exact ⟨w,hw.mono g,rfl⟩

lemma add (h : Fills X c) (g : Fills X d) : Fills X (c+d) := by
  obtain ⟨w,hw,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := g
  exact ⟨_,hw.add hv,map_add _ _ _⟩

lemma sub (h : Fills X c) (g : Fills X d) : Fills X (c-d) := by
  obtain ⟨w,hw,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := g
  exact ⟨_,hw.sub hv,map_sub _ _ _⟩

lemma zero (X : Set E) : Fills X (0 : Chain j E) := ⟨0,On.zero _,map_zero _⟩

lemma plus (h : Fills X (c-d)) (g : Fills X d) : Fills X c := by
  simpa only [sub_add_cancel] using h.add g

lemma bd {w : Chain (j+1) E} (h : On X w) : Fills X (boundary j w) := ⟨w,h,rfl⟩

end Fills

def wt (j : ℕ) : Chain j E →ₗ[ℚ] ℚ := Finsupp.linearCombination ℚ (fun _ => 1)

lemma wt_one (s : Simplex j E) : wt j (Finsupp.single s 1) = 1 := by
  rw [wt,Finsupp.linearCombination_single,one_smul]

def parity (j : ℕ) := ∑ i : Fin (j+2), (-1 : ℚ)^i.val

lemma parity_zero : parity 0 = 0 := by simp [parity,Fin.sum_univ_two]

lemma parity_succ (j : ℕ) : parity (j+1) = 1-parity j := by
  unfold parity
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,Fin.val_succ,pow_succ,mul_neg_one,Finset.sum_neg_distrib]
  rw [sub_eq_add_neg]

lemma wt_bd (z : Chain (j+1) E) : wt j (boundary j z) = parity j * wt (j+1) z := by
  let L := (wt j (E:=E)).comp (boundary j)
  have h : L z = (parity j • wt (j+1)) z := by
    apply WordPrism.agree
    intro s _
    unfold L
    rw [LinearMap.comp_apply,LinearMap.smul_apply,wt_one,smul_eq_mul,mul_one]
    rw [boundary,Finsupp.linearCombination_single,one_smul,map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [wt,Finsupp.linearCombination_single,smul_eq_mul,mul_one]
  exact h

def Closed {j : ℕ} (z : Chain j E) : Prop := IsCycle z ∧ (j = 0 → wt j z = 0)

namespace Closed

lemma bd (w : Chain (j+1) E) : Closed (boundary j w) := by
  refine ⟨WordPrism.edge_cycle j w,?_⟩
  intro h
  subst j
  rw [wt_bd,parity_zero,zero_mul]

lemma sub (h : Closed c) (g : Closed d) : Closed (c-d) := by
  constructor
  · cases j with
    | zero => trivial
    | succ j =>
      change boundary j (c-d) = 0
      rw [map_sub,show boundary j c = 0 from h.1,show boundary j d = 0 from g.1,sub_zero]
  · intro e
    rw [map_sub,h.2 e,g.2 e,sub_zero]

lemma scale (h : Closed c) (r : ℚ) : Closed (r • c) := by
  constructor
  · cases j with
    | zero => trivial
    | succ j =>
      change boundary j (r • c) = 0
      rw [map_smul,show boundary j c = 0 from h.1,smul_zero]
  · intro e
    rw [map_smul,h.2 e,smul_zero]

lemma pos {c : Chain (j+1) E} (h : boundary j c = 0) : Closed c :=
  ⟨h,fun e => by omega⟩

end Closed

section Transport
variable [Zero F] {f : E → F}

open scoped Classical in
def sendSimplex (f : E → F) (s : Simplex j E) : Simplex j F :=
  if h : Continuous (f ∘ s) then ⟨_,h⟩ else ContinuousMap.const _ 0

def send (f : E → F) (j : ℕ) : Chain j E →ₗ[ℚ] Chain j F :=
  Finsupp.lmapDomain ℚ ℚ (sendSimplex f)

lemma send_one (f : E → F) (s : Simplex j E) : send f j (Finsupp.single s 1) =
    Finsupp.single (sendSimplex f s) 1 := Finsupp.mapDomain_single

lemma send_eval (df : ContinuousOn f X) {s : Simplex j E} (hs : ∀ z, s z ∈ X)
    (y : BarySimplex j) : sendSimplex f s y = f (s y) := by
  rw [sendSimplex,dif_pos (df.comp_continuous s.continuous hs)]
  rfl

lemma On.send_to (h : On X c) (df : ContinuousOn f X) (hf : MapsTo f X Y) :
    On Y (send f j c) := by
  apply WordPrism.carry (send f j) c (fun t => ∀ y, t y ∈ Y)
  intro s hs
  change On Y (send f j (Finsupp.single s 1))
  rw [send_one]
  exact On.atom _ fun y => (send_eval df (h s hs) y).symm ▸ hf (h s hs y)

lemma On.send_carrier (h : On X c) (df : ContinuousOn f X) {W : Set E}
    (w : On W c) (hf : ∀ x ∈ X, x ∈ W → f x ∈ Y) : On Y (send f j c) :=
  (h.both w).send_to (df.mono inter_subset_left) (fun x hx => hf x hx.1 hx.2)

lemma send_bd {c : Chain (j+1) E} (df : ContinuousOn f X) (h : On X c) :
    boundary j (send f (j+1) c) = send f j (boundary j c) := by
  apply WordPrism.agree ((boundary j).comp (send f (j+1))) ((send f j).comp (boundary j)) c
  intro s hs
  rw [LinearMap.comp_apply,LinearMap.comp_apply,send_one,boundary,boundary,
    Finsupp.linearCombination_single,Finsupp.linearCombination_single,one_smul,one_smul,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : simplexFace (sendSimplex f s) i = sendSimplex f (simplexFace s i) := by
    apply ContinuousMap.ext
    intro y
    rw [send_eval df (fun x => h s hs (_root_.stdSimplex.map i.succAbove x))]
    exact send_eval df (h s hs) _
  rw [e]
  exact Finsupp.mapDomain_single.symm

lemma send_back [Zero E] {g : F → E} (df : ContinuousOn f X) (dg : ContinuousOn g Y)
    (hf : MapsTo f X Y) (left : ∀ x ∈ X, g (f x) = x) (h : On X c) :
    send g j (send f j c) = c := by
  apply WordPrism.agree ((send g j).comp (send f j)) LinearMap.id c
  intro s hs
  rw [LinearMap.comp_apply,LinearMap.id_apply,send_one,send_one]
  congr 1
  apply ContinuousMap.ext
  intro y
  have ht (x) : sendSimplex f s x ∈ Y := by
    rw [send_eval df (h s hs)]
    exact hf (h s hs x)
  rw [send_eval dg ht,send_eval df (h s hs),left _ (h s hs y)]

lemma Fills.send_to (h : Fills X c) (df : ContinuousOn f X) (hf : MapsTo f X Y) :
    Fills Y (send f j c) := by
  obtain ⟨b,hb,rfl⟩ := h
  exact ⟨_,hb.send_to df hf,send_bd df hb⟩

lemma send_closed (hc : Closed c) (df : ContinuousOn f X) (h : On X c) :
    Closed (send f j c) := by
  cases j with
  | zero =>
    refine ⟨trivial,fun _ => Eq.trans ?_ (hc.2 rfl)⟩
    apply WordPrism.agree ((wt 0).comp (send f 0)) (wt 0) c
    intro s _
    rw [LinearMap.comp_apply,send_one,wt_one,wt_one]
  | succ j =>
    apply Closed.pos
    rw [send_bd df h,show boundary j c = 0 from hc.1,map_zero]

end Transport

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

section Points
variable {E : Type} [TopologicalSpace E] {X : Set E} {j : ℕ}
    {p : E} {c : Chain j E}

def point (j : ℕ) (p : E) : Chain j E :=
  Finsupp.single (ContinuousMap.const _ p) 1

lemma point_on (hp : p ∈ X) (j : ℕ) : On X (point j p) :=
  On.atom _ fun _ => hp

lemma point_wt (j : ℕ) (p : E) : wt j (point j p) = 1 := wt_one _

lemma point_bd (j : ℕ) (p : E) :
    boundary j (point (j+1) p) = parity j • point j p := by
  rw [point,boundary,Finsupp.linearCombination_single,one_smul,parity,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [point,Finsupp.smul_single,smul_eq_mul,mul_one]
  rfl

lemma Fills.constant [Zero E] (hc : Closed c) (hp : p ∈ X) :
    Fills X (send (fun _ : E => p) j c) := by
  have eq : send (fun _ : E => p) j c = wt j c • point j p := by
    let g : Chain j E →ₗ[ℚ] Chain j E := (wt j).smulRight (point j p)
    apply WordPrism.agree _ g c
    intro s _
    rw [send_one]
    change _ = wt j (Finsupp.single s 1) • point j p
    rw [wt_one,one_smul]
    unfold point
    congr 1
    apply ContinuousMap.ext
    intro y
    exact send_eval (f:=fun _ : E => p) (s:=s) (X:=Set.univ) continuous_const.continuousOn
      (fun _ => trivial) y
  rw [eq]
  cases j with
  | zero =>
    rw [hc.2 rfl,zero_smul]
    exact Fills.zero _
  | succ j =>
    have he := wt_bd c
    rw [show boundary j c = 0 from hc.1,map_zero] at he
    refine ⟨_,(point_on hp (j+2)).scale (wt (j+1) c),?_⟩
    rw [map_smul,point_bd,smul_smul,parity_succ,mul_sub,mul_one,mul_comm _ (parity j),
      ← he,sub_zero]

end Points

section Segment
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ} {X : Set E}
    {c : Chain j E} {f : E → E}

def line (f : E → E) (x : E) (r : ℝ) := x + r • (f x - x)

def move (f : E → E) (hf : Continuous f) : WordPrism.Motion E :=
  fun n s =>
    ⟨fun p => line f (s p.1) (p.2.val 1),by
      have h := s.continuous.comp (continuous_fst (Y:=BarySimplex 1))
      have t : Continuous (fun p : BarySimplex n × BarySimplex 1 => p.2.val 1) :=
        (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)
      exact h.add (t.smul ((hf.comp h).sub h))⟩

lemma line_fill (hf : Continuous f) (hc : IsCycle c)
    (good : ∀ s, c s ≠ 0 → ∀ x, ∀ r ∈ Icc (0:ℝ) 1, line f (s x) r ∈ X) :
    Fills X (c - send f j c) := by
  let H := move f hf
  refine ⟨WordPrism.sweep H j c,WordPrism.sweep_inside H ?_,?_⟩
  · exact fun s hs p => good s hs p.1 _ ⟨p.2.property.1 _,_root_.stdSimplex.le_one _ _⟩
  · refine WordPrism.sweep_bound (fun _ _ => True) H (fun _ => sendSimplex f)
      ?_ ?_ ?_ c hc (fun _ _ => trivial)
    · intro n s _
      apply ContinuousMap.ext
      intro y
      change line f (s y) ((_root_.stdSimplex.vertex (0 : Fin 2) : BarySimplex 1).val 1) = _
      simp [line]
    · intro n s _
      apply ContinuousMap.ext
      intro y
      rw [send_eval (hf.continuousOn (s:=Set.univ)) (fun _ => trivial)]
      change line f (s y) ((_root_.stdSimplex.vertex (1 : Fin 2) : BarySimplex 1).val 1) = _
      simp [line]
    · intros
      rfl

lemma line_inside {U : Set E} (hf : Continuous f) (hc : IsCycle c) (h : On U c)
    (good : ∀ x ∈ U, ∀ r ∈ Icc (0:ℝ) 1, line f x r ∈ X) :
    Fills X (c - send f j c) :=
  line_fill hf hc fun s hs x => good _ (h s hs x)

lemma cone (hc : Closed c) {p : E} (hp : p ∈ X)
    (good : ∀ s, c s ≠ 0 → ∀ x, ∀ r ∈ Icc (0:ℝ) 1,
      line (fun _ => p) (s x) r ∈ X) : Fills X c :=
  (line_fill continuous_const hc.1 good).plus (Fills.constant hc hp)

lemma fill_all (hc : Closed c) : Fills Set.univ c :=
  cone hc (p:=(0:E)) trivial fun _ _ _ _ _ => trivial

lemma fill_convex (cv : Convex ℝ X) (ne : X.Nonempty) (h : On X c)
    (hc : Closed c) : Fills X c := by
  obtain ⟨p,hp⟩ := ne
  apply cone hc hp
  intro s hs x r hr
  rw [line,smul_sub,show s x + (r • p - r • s x) = (1-r) • s x + r • p by
    rw [sub_smul,one_smul]; abel]
  exact cv (h s hs x) hp (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel _ _)

end Segment

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E : Type} [TopologicalSpace E] {j r : ℕ} {U V X : Set E}

def Acyclic (U : Set E) (j : ℕ) : Prop :=
  ∀ z : Chain j E, On U z → Closed z → Fills U z

def RankOne (U : Set E) (j : ℕ) : Prop :=
  ∀ z : Chain j E, On U z → Closed z → ¬ Fills U z →
  ∀ c : Chain j E, On U c → Closed c → ∃ s : ℚ, Fills U (c-s • z)

def Profile (U : Set E) (r : ℕ) : Prop :=
  ∀ j, (j+1 ≠ r → Acyclic U j) ∧ RankOne U j

lemma profile_empty : Profile (∅ : Set E) 0 := by
  have a (j) : Acyclic (∅ : Set E) j := by
    intro z hz _
    rw [hz.empty]
    exact Fills.zero _
  exact fun j => ⟨fun _ => a j,fun z h g nf => (nf (a j z h g)).elim⟩

structure Sides (U V : Set E) (c u v : Chain j E) : Prop where
  left : On U u
  right : On V v
  eqn : Fills (U ∪ V) (c-(u+v))

namespace Sides
variable {c u v z p q : Chain j E}

lemma exist (op : IsOpen U) (oq : IsOpen V) (h : On (U ∪ V) c) (g : Closed c) :
    ∃ u v, Sides U V c u v := by
  cases j with
  | zero =>
    have a : Cut U V c := by
      apply Cut.of_small
      intro s hs
      let t : BarySimplex 0 := _root_.stdSimplex.vertex 0
      rcases h.support hs t with hy|hy
      · exact .inl fun y => by rw [CycleSources.baryZero_eq y t]; exact hy
      · exact .inr fun y => by rw [CycleSources.baryZero_eq y t]; exact hy
    obtain ⟨u,v,hu,hv,rfl⟩ := a
    exact ⟨_,_,hu,hv,by rw [sub_self]; exact Fills.zero _⟩
  | succ j =>
    have b : Cut U V (boundary j c) := by rw [show boundary j c = 0 from g.1]; exact Cut.zero _ _
    obtain ⟨w,hw,u,v,hu,hv,e⟩ :=
      Cut.split h op oq h inter_subset_right inter_subset_right b
    exact ⟨_,_,hu,hv,w,hw,by rw [← e]; abel⟩

lemma diff (a : Sides U V c u v) (b : Sides U V z p q) (s : ℚ) :
    Sides U V (c-s • z) (u-s • p) (v-s • q) := by
  obtain ⟨r,hr,er⟩ := a.eqn
  obtain ⟨w,hw,ew⟩ := b.eqn
  refine ⟨a.left.sub (b.left.scale s),a.right.sub (b.right.scale s),_,hr.sub (hw.scale s),?_⟩
  rw [map_sub,map_smul,er,ew,smul_sub,smul_add]
  abel

lemma close (a : Sides U V c u v) (g : Closed c) : Closed (u+v) := by
  obtain ⟨w,_,e⟩ := a.eqn
  have b := g.sub (Closed.bd w)
  rwa [e,sub_sub_cancel] at b

lemma join (a : Sides U V c u v) {p q : Chain j E}
    (l : Fills U p) (r : Fills V q) (e : p+q = u+v) : Fills (U ∪ V) c := by
  apply a.eqn.plus
  rw [← e]
  exact (l.mono subset_union_left).add (r.mono subset_union_right)

variable (al : ∀ j, Acyclic U j) (ar : ∀ j, Acyclic V j)
include al ar

lemma if_zero {c u v : Chain 0 E} (a : Sides U V c u v) (g : Closed c)
    (zero : wt 0 u = 0) : Fills (U ∪ V) c := by
  have z := (a.close g).2 rfl
  rw [map_add,zero,zero_add] at z
  exact a.join (al _ _ a.left ⟨trivial,fun _ => zero⟩)
    (ar _ _ a.right ⟨trivial,fun _ => z⟩) rfl

lemma at_zero {c u v : Chain 0 E} (a : Sides U V c u v) (g : Closed c)
    (hp : (U ∩ V).Nonempty) : Fills (U ∪ V) c := by
  obtain ⟨x,hx⟩ := hp
  let w := wt 0 u • point 0 x
  have hw : wt 0 w = wt 0 u := by simp [w,point_wt]
  have z := (a.close g).2 rfl
  rw [map_add] at z
  have gl : Closed (u-w) := ⟨trivial,fun _ => by rw [map_sub,hw,sub_self]⟩
  have gr : Closed (w+v) := ⟨trivial,fun _ => by rw [map_add,hw,z]⟩
  exact a.join (al _ _ (a.left.sub ((point_on hx.1 0).scale _)) gl)
    (ar _ _ (((point_on hx.2 0).scale _).add a.right) gr) (by abel)

omit al ar in
lemma balance {c u v : Chain (j+1) E} (a : Sides U V c u v) (g : Closed c) :
    boundary j v = -boundary j u := by
  have h : boundary j (u+v) = 0 := (a.close g).1
  rw [map_add,add_comm] at h
  exact eq_neg_of_add_eq_zero_left h

omit al ar in
lemma cut_on {c u v : Chain (j+1) E} (a : Sides U V c u v) (g : Closed c) :
    On (U ∩ V) (boundary j u) := by
  have h := a.right.bd.neg
  rw [a.balance g,neg_neg] at h
  exact a.left.bd.both h

lemma at_pos {c u v : Chain (j+1) E} (a : Sides U V c u v) (g : Closed c)
    (hf : Fills (U ∩ V) (boundary j u)) : Fills (U ∪ V) c := by
  obtain ⟨w,hw,e⟩ := hf
  have gl : Closed (u-w) := Closed.pos (by rw [map_sub,e,sub_self])
  have gr : Closed (w+v) := Closed.pos (by rw [map_add,e,a.balance g,add_neg_cancel])
  exact a.join (al _ _ (a.left.sub (hw.mono inter_subset_left)) gl)
    (ar _ _ ((hw.mono inter_subset_right).add a.right) gr) (by abel)

end Sides

lemma profile_union (op : IsOpen U) (oq : IsOpen V)
    (al : ∀ j, Acyclic U j) (ar : ∀ j, Acyclic V j)
    (h : Profile (U ∩ V) r) (ne : r ≠ 0 → (U ∩ V).Nonempty) :
    Profile (U ∪ V) (r+1) := by
  intro j
  constructor
  · intro hj c hc gc
    obtain ⟨u,v,a⟩ := Sides.exist op oq hc gc
    cases j with
    | zero => exact a.at_zero al ar gc (ne (by omega))
    | succ j => exact a.at_pos al ar gc ((h j).1 (by omega) _ (a.cut_on gc) (Closed.bd _))
  · intro z hz gz nf c hc gc
    obtain ⟨u,v,a⟩ := Sides.exist op oq hc gc
    obtain ⟨p,q,b⟩ := Sides.exist op oq hz gz
    cases j with
    | zero =>
      have nz : wt 0 p ≠ 0 := fun e => nf (b.if_zero al ar gz e)
      let s := wt 0 u / wt 0 p
      refine ⟨s,(a.diff b s).if_zero al ar (gc.sub (gz.scale s)) ?_⟩
      rw [map_sub,map_smul,smul_eq_mul,show s * wt 0 p = wt 0 u from div_mul_cancel₀ _ nz,sub_self]
    | succ j =>
      have nb : ¬ Fills (U ∩ V) (boundary j p) := fun f => nf (b.at_pos al ar gz f)
      obtain ⟨s,fs⟩ := (h j).2 _ (b.cut_on gz) (Closed.bd _) nb _ (a.cut_on gc) (Closed.bd _)
      refine ⟨s,(a.diff b s).at_pos al ar (gc.sub (gz.scale s)) ?_⟩
      rwa [map_sub,map_smul]

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {ι : Type} [Fintype ι] {a b : ι → ℝ} {I : Finset ι} {i : ι} {S : Set ℝ}

def outside (a b : ι → ℝ) (I : Finset ι) : Set (ι → ℝ) :=
  {x | ∃ i ∈ I, x i < a i ∨ b i < x i}

def slab (i : ι) (S : Set ℝ) : Set (ι → ℝ) := {x | x i ∈ S}

omit [Fintype ι] in
lemma outside_open (a b : ι → ℝ) (I : Finset ι) : IsOpen (outside a b I) := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨i,hi,e⟩
  refine ⟨(fun y : ι → ℝ => y i) ⁻¹' (Iio (a i) ∪ Ioi (b i)),
    fun y hy => ⟨i,hi,hy⟩,?_,e⟩
  exact (isOpen_Iio.union isOpen_Ioi).preimage (continuous_apply i)

omit [Fintype ι] in
lemma slab_open (op : IsOpen S) (i : ι) : IsOpen (slab i S) :=
  op.preimage (continuous_apply i)

omit [Fintype ι] in
lemma slab_convex (cs : Convex ℝ S) (i : ι) : Convex ℝ (slab i S) :=
  fun _ hx _ hy _ _ p q e => cs hx hy p q e

lemma spread_coordinate (hi : i ∉ I) (a b : ι → ℝ) (cs : Convex ℝ S) (ne : S.Nonempty)
    (j : ℕ) : Acyclic (outside a b I ∪ slab i S) j := by
  classical
  intro c hc gc
  obtain ⟨t,ht⟩ := ne
  let f : (ι → ℝ) → (ι → ℝ) := fun x => Function.update x i t
  have df : Continuous f := continuous_id.update i continuous_const
  have h : MapsTo f (outside a b I ∪ slab i S) (slab i S) := by
    intro x _
    change Function.update x i t i ∈ S
    simpa only [Function.update_self] using ht
  have g (x) (hx : x ∈ outside a b I ∪ slab i S) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      line f x r ∈ outside a b I ∪ slab i S := by
    rcases hx with ⟨k,hk,e⟩|hx
    · left
      refine ⟨k,hk,?_⟩
      have hki : k ≠ i := by rintro rfl; exact hi hk
      have eq : line f x r k = x k := by simp [line,f,hki]
      rwa [eq]
    · right
      rw [line,smul_sub,show x + (r • f x - r • x) = (1-r) • x + r • f x by
        rw [sub_smul,one_smul]; abel]
      exact slab_convex cs i hx (h (Or.inr hx)) (sub_nonneg.mpr hr.2)
        hr.1 (sub_add_cancel _ _)
  apply (line_inside df gc.1 hc g).plus
  have nt : (slab i S).Nonempty := ⟨fun _ => t,ht⟩
  exact (fill_convex (slab_convex cs i) nt (hc.send_to df.continuousOn h)
    (send_closed gc df.continuousOn hc)).mono subset_union_right

lemma outside_profile (ab : a ≤ b) (I : Finset ι) :
    Profile (outside a b I) I.card := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [show outside a b ∅ = ∅ by ext; simp [outside],Finset.card_empty]
    exact profile_empty
  | @insert i I hi ih =>
    let D := outside a b I
    let U := D ∪ slab i (Iio (a i))
    let V := D ∪ slab i (Ioi (b i))
    have inter : U ∩ V = D := by
      ext x
      constructor
      · rintro ⟨h|h,g|g⟩
        · exact h
        · exact h
        · exact g
        · exact False.elim ((not_lt.mpr (ab i)) (lt_trans (show b i < x i from g)
            (show x i < a i from h)))
      · exact fun h => ⟨.inl h,.inl h⟩
    have union : outside a b (insert i I) = U ∪ V := by
      ext x
      constructor
      · rintro ⟨k,hk,e⟩
        rcases Finset.mem_insert.mp hk with rfl|h
        · exact e.elim (fun m => .inl (.inr m)) (fun m => .inr (.inr m))
        · exact .inl (.inl ⟨k,h,e⟩)
      · have h : x ∈ D → x ∈ outside a b (insert i I) := by
          rintro ⟨k,hk,e⟩
          exact ⟨k,Finset.mem_insert_of_mem hk,e⟩
        rintro ((g|g)|(g|g))
        · exact h g
        · exact ⟨i,Finset.mem_insert_self _ _,.inl g⟩
        · exact h g
        · exact ⟨i,Finset.mem_insert_self _ _,.inr g⟩
    rw [union,Finset.card_insert_of_notMem hi]
    have op : IsOpen D := outside_open _ _ _
    refine profile_union (op.union (slab_open isOpen_Iio _))
      (op.union (slab_open isOpen_Ioi _))
      (spread_coordinate hi a b (convex_Iio _) Set.nonempty_Iio)
      (spread_coordinate hi a b (convex_Ioi _) Set.nonempty_Ioi) ?_ ?_
    · rwa [inter]
    · rw [inter]
      intro pos
      obtain ⟨k,hk⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero pos)
      exact ⟨fun _ => a k - 1,k,hk,.inl (sub_lt_self _ zero_lt_one)⟩

lemma box_profile (ab : a ≤ b) :
    Profile (Icc a b)ᶜ (Fintype.card ι) := by
  have eq : (Icc a b)ᶜ = outside a b Finset.univ := by
    ext x
    change ¬ (a ≤ x ∧ x ≤ b) ↔ ∃ i ∈ (Finset.univ : Finset ι), x i < a i ∨ b i < x i
    constructor
    · intro h
      by_contra hn
      have e (i) : ¬ x i < a i ∧ ¬ b i < x i := not_or.mp (fun g => hn ⟨i,Finset.mem_univ i,g⟩)
      exact h ⟨fun i => le_of_not_gt (e i).1,fun i => le_of_not_gt (e i).2⟩
    · rintro ⟨i,_,h|h⟩ ⟨l,r⟩
      · exact (not_lt.mpr (l i)) h
      · exact (not_lt.mpr (r i)) h
  rw [eq]
  exact outside_profile ab _

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {j m : ℕ}
    {X Y A B K L O : Set E} {P Q : Set F}

lemma bd_bd (j : ℕ) (c : Chain (j+2) E) : boundary j (boundary (j+1) c) = 0 :=
  WordPrism.edge_square j c

structure Rel (X K : Set E) (c : Chain (j+1) E) : Prop where
  inside : On X c
  bd : On Kᶜ (boundary j c)

def Van (X K : Set E) (c : Chain j E) : Prop :=
  ∃ w, On X w ∧ On Kᶜ (c-boundary j w)

def TrivAt (X K : Set E) (j : ℕ) : Prop :=
  ∀ c : Chain (j+1) E, Rel X K c → Van X K c

def TopOne (X K : Set E) (j : ℕ) : Prop :=
  ∀ z : Chain (j+1) E, Rel X K z → ¬ Van X K z →
  ∀ c : Chain (j+1) E, Rel X K c → ∃ r : ℚ, Van X K (c-r • z)

structure Facts (m : ℕ) (X K : Set E) : Prop where
  off : ∀ j, j+1 ≠ m → TrivAt X K j
  rank : ∀ j, TopOne X K j
  persist : ∀ {j : ℕ} {c : Chain (j+1) E}, Rel X K c → ∀ x ∈ K, Van X {x} c → Van X K c

namespace Rel
variable {c d : Chain (j+1) E}

lemma restrict (h : Rel X K c) (g : L ⊆ K) : Rel X L c :=
  ⟨h.inside,h.bd.mono (compl_subset_compl.mpr g)⟩

lemma sub (h : Rel X K c) (g : Rel X K d) : Rel X K (c-d) :=
  ⟨h.inside.sub g.inside,by rw [map_sub]; exact h.bd.sub g.bd⟩

lemma add (h : Rel X K c) (g : Rel X K d) : Rel X K (c+d) :=
  ⟨h.inside.add g.inside,by rw [map_add]; exact h.bd.add g.bd⟩

lemma scale (h : Rel X K c) (r : ℚ) : Rel X K (r • c) :=
  ⟨h.inside.scale _,by rw [map_smul]; exact h.bd.scale r⟩

lemma cycle (h : On X c) (g : boundary j c = 0) (K : Set E) : Rel X K c :=
  ⟨h,by rw [g]; exact On.zero _⟩

lemma send_to [Zero F] {f : E → F} (h : Rel X K c) (df : ContinuousOn f X)
    (hf : MapsTo f X P) (hp : ∀ x ∈ X, x ∉ K → f x ∉ Q) : Rel P Q (send f (j+1) c) :=
  ⟨h.inside.send_to df hf,by
    rw [send_bd df h.inside]
    exact h.inside.bd.send_carrier df h.bd hp⟩

end Rel

namespace Van
variable {c d : Chain j E}

lemma mono (h : Van X K c) (s : X ⊆ Y) : Van Y K c := by
  obtain ⟨u,hu,e⟩ := h
  exact ⟨u,hu.mono s,e⟩

lemma restrict (h : Van X K c) (s : L ⊆ K) : Van X L c := by
  obtain ⟨u,hu,e⟩ := h
  exact ⟨u,hu,e.mono (compl_subset_compl.mpr s)⟩

lemma off (h : On Kᶜ c) (X : Set E) : Van X K c :=
  ⟨0,On.zero _,by rw [map_zero,sub_zero]; exact h⟩

lemma zero (X K : Set E) : Van X K (0 : Chain j E) := off (On.zero _) X

lemma empty (X : Set E) (c : Chain j E) : Van X ∅ c :=
  off (by rw [compl_empty]; exact On.univ _) _

lemma sub (h : Van X K c) (g : Van X K d) : Van X K (c-d) := by
  obtain ⟨u,hu,h⟩ := h
  obtain ⟨v,hv,g⟩ := g
  refine ⟨_,hu.sub hv,?_⟩
  rw [map_sub]
  convert h.sub g using 1
  abel

lemma add (h : Van X K c) (g : Van X K d) : Van X K (c+d) := by
  obtain ⟨u,hu,h⟩ := h
  obtain ⟨v,hv,g⟩ := g
  refine ⟨_,hu.add hv,?_⟩
  rw [map_add]
  convert h.add g using 1
  abel

lemma scale (h : Van X K c) (r : ℚ) : Van X K (r • c) := by
  obtain ⟨u,hu,h⟩ := h
  exact ⟨_,hu.scale r,by rw [map_smul,← smul_sub]; exact h.scale r⟩

lemma cancel {s : ℚ} (h : Van X K (s • c)) (hs : s ≠ 0) : Van X K c := by
  simpa only [inv_smul_smul₀ hs] using h.scale s⁻¹

lemma plus (h : Van X K (c-d)) (g : Van X K d) : Van X K c := by
  simpa only [sub_add_cancel] using h.add g

lemma bd {u : Chain (j+1) E} (h : On X u) (K : Set E) : Van X K (boundary j u) :=
  ⟨_,h,by rw [sub_self]; exact On.zero _⟩

lemma near [T2Space E] {x : E} (h : Van X {x} c) : ∀ᶠ y in 𝓝 x, Van X {y} c := by
  obtain ⟨u,hu,g⟩ := h
  exact g.near.mono fun _ hy => ⟨u,hu,hy⟩

lemma send_to [Zero F] {f : E → F} (v : Van X K c) (h : On X c)
    (df : ContinuousOn f X) (hf : MapsTo f X P)
    (hp : ∀ x ∈ X, x ∉ K → f x ∉ Q) : Van P Q (send f j c) := by
  obtain ⟨u,hu,g⟩ := v
  refine ⟨_,hu.send_to df hf,?_⟩
  rw [send_bd df hu,← map_sub]
  exact (h.sub hu.bd).send_carrier df g hp

lemma fill_bd {z : Chain (j+1) E} (v : Van X K z) : Fills Kᶜ (boundary j z) := by
  obtain ⟨u,_,h⟩ := v
  exact ⟨_,h,by rw [map_sub,bd_bd,sub_zero]⟩

lemma of_fill_bd {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {K : Set D}
    {z : Chain (j+1) D} (h : Fills Kᶜ (boundary j z)) : Van Set.univ K z := by
  obtain ⟨u,hu,e⟩ := h
  have g : Closed (z-u) := Closed.pos (by rw [map_sub,e,sub_self])
  obtain ⟨w,hw,b⟩ := fill_all g
  exact ⟨w,hw,by rw [b,sub_sub_cancel]; exact hu⟩

lemma excise (o : IsOpen O) (ck : IsClosed K) (s : K ⊆ O)
    (v : Van X K c) (h : On (X ∩ O) c) : Van (X ∩ O) K c := by
  obtain ⟨w,hw,e⟩ := v
  have b : Cut (X ∩ O) (X ∩ Kᶜ) (boundary j w) :=
    ⟨c,boundary j w - c,h,(hw.bd.sub (h.mono inter_subset_left)).both
      (by rw [← neg_sub]; exact e.neg),by abel⟩
  have cov : On (O ∪ Kᶜ) w := by
    intro t _ y
    exact (em (t y ∈ K)).elim (fun m => Or.inl (s m)) Or.inr
  obtain ⟨d,_,u,r,hu,hr,eq⟩ := Cut.split hw o ck.isOpen_compl cov Subset.rfl Subset.rfl b
  have rel := congrArg (boundary j) eq
  rw [map_sub,bd_bd,sub_zero,map_add] at rel
  refine ⟨u,hu,?_⟩
  have e' := e.add (hr.bd.mono inter_subset_right)
  rw [rel] at e'
  convert e' using 1
  abel

end Van

lemma Rel.localize {c : Chain (j+1) E} (h : Rel X K c)
    (o : IsOpen O) (ck : IsClosed K) (s : K ⊆ O) :
    ∃ u, Rel (X ∩ O) K u ∧ Van X K (c-u) := by
  have b : Cut (X ∩ O) (X ∩ Kᶜ) (boundary j c) :=
    ⟨0,_,On.zero _,h.inside.bd.both h.bd,(zero_add _).symm⟩
  have cov : On (O ∪ Kᶜ) c := by
    intro t _ y
    exact (em (t y ∈ K)).elim (fun m => Or.inl (s m)) Or.inr
  obtain ⟨w,hw,u,r,hu,hr,eq⟩ :=
    Cut.split h.inside o ck.isOpen_compl cov Subset.rfl Subset.rfl b
  have rel := congrArg (boundary j) eq
  rw [map_sub,bd_bd,sub_zero,map_add] at rel
  refine ⟨u,⟨hu,?_⟩,w,hw,?_⟩
  · have e' := h.bd.sub (hr.bd.mono inter_subset_right)
    rw [rel,add_sub_cancel_right] at e'
    exact e'
  · rw [sub_right_comm,eq,add_sub_cancel_left]
    exact hr.mono inter_subset_right

lemma Van.union_of_triv {c : Chain (j+1) E} (ck : IsClosed K) (cl : IsClosed L)
    (tr : TrivAt X (K ∩ L) (j+1)) (hc : On X c) (a : Van X K c) (b : Van X L c) :
    Van X (K ∪ L) c := by
  obtain ⟨u,hu,h⟩ := a
  obtain ⟨v,hv,g⟩ := b
  have cut : Cut (X ∩ Kᶜ) (X ∩ Lᶜ) (boundary (j+1) (u-v)) :=
    ⟨_,_,((hc.sub hu.bd).both h).neg,(hc.sub hv.bd).both g,by rw [map_sub]; abel⟩
  have r : Rel X (K ∩ L) (u-v) := by
    refine ⟨hu.sub hv,?_⟩
    rw [map_sub]
    have a := g.mono (compl_subset_compl.mpr (show K ∩ L ⊆ L from inter_subset_right))
    have b := h.mono (compl_subset_compl.mpr (show K ∩ L ⊆ K from inter_subset_left))
    convert a.sub b using 1
    abel
  obtain ⟨w,hw,ew⟩ := tr _ r
  rw [compl_inter] at ew
  have cut' : Cut (X ∩ Kᶜ) (X ∩ Lᶜ)
      (boundary (j+1) (u-v-boundary (j+2) w)) := by
    rw [map_sub,bd_bd,sub_zero]
    exact cut
  obtain ⟨d,_,p,q,hp,hq,eq⟩ :=
    Cut.split (r.inside.sub hw.bd) ck.isOpen_compl cl.isOpen_compl ew Subset.rfl Subset.rfl cut'
  have e := congrArg (boundary (j+1)) eq
  simp only [map_sub,map_add,bd_bd,sub_zero] at e
  have e' : boundary (j+1) (u-p) = boundary (j+1) (v+q) := by
    rw [map_sub,map_add]
    exact sub_eq_iff_eq_add.mpr (by rw [← sub_add_cancel (boundary (j+1) u) (boundary (j+1) v),e]; abel)
  refine ⟨_,hu.sub (hp.mono inter_subset_left),?_⟩
  rw [compl_union]
  apply On.both
  · rw [map_sub]
    convert h.add (hp.bd.mono inter_subset_right) using 1
    abel
  · rw [e',map_add]
    convert g.sub (hq.bd.mono inter_subset_right) using 1
    abel

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

section Coord
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {m : ℕ}

lemma facts_of_profile (h : Profile Kᶜ m)
    (p : ∀ {j : ℕ} {c : Chain (j+1) E}, Rel univ K c → ∀ x ∈ K,
      Van univ {x} c → Van univ K c) : Facts m univ K := by
  refine ⟨?_,?_,p⟩
  · intro j ne c g
    exact Van.of_fill_bd ((h j).1 ne _ g.bd (Closed.bd _))
  · intro j z hz nz c hc
    obtain ⟨r,u⟩ := (h j).2 _ hz.bd (Closed.bd _) (fun f => nz (Van.of_fill_bd f))
      _ hc.bd (Closed.bd _)
    exact ⟨r,Van.of_fill_bd (by rw [map_sub,map_smul]; exact u)⟩

def dil (p : E) (s : ℝ) (x : E) := x + s • (x-p)

lemma dil_cont (p : E) (s : ℝ) : Continuous (dil p s) :=
  continuous_id.add (continuous_const.smul (continuous_id.sub continuous_const))

lemma dil_far {p : E} {D : Set E} (hD : IsCompact D) (hp : p ∉ D) (hK : IsCompact K) :
    ∃ s : ℝ, 0 ≤ s ∧ MapsTo (dil p s) D Kᶜ := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (hD.isClosed.isOpen_compl.mem_nhds hp)
  obtain ⟨R,hR,sR⟩ := hK.isBounded.subset_ball_lt 0 p
  let s := R/r
  have hs : 0 ≤ s := le_of_lt (div_pos hR hr)
  refine ⟨s,hs,?_⟩
  intro x hx hk
  have e : dil p s x - p = (1+s) • (x-p) := by
    rw [dil,add_smul,one_smul]
    abel
  have a : r ≤ dist x p := le_of_not_gt (fun g => (sub (Metric.mem_ball.mpr g)) hx)
  have b := Metric.mem_ball.mp (sR hk)
  rw [dist_eq_norm,e,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ 1+s),
    ← dist_eq_norm] at b
  have f : R ≤ s * dist x p := by
    calc
      R = s * r := (div_mul_cancel₀ R hr.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left a hs
  rw [add_mul,one_mul] at b
  linarith

lemma dil_compl (cv : Convex ℝ K) {p : E} (hp : p ∈ K) {s : ℝ} (hs : 0 ≤ s)
    {x : E} (hx : x ∉ K) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    line (dil p s) x r ∉ K := by
  intro h
  let t := r*s
  have t0 : 0 ≤ t := mul_nonneg hr.1 hs
  have o : 0 < 1+t := by linarith
  have a : (1+t)⁻¹ + t/(1+t) = 1 := by
    rw [← one_div,← add_div,div_self o.ne']
  have k := cv h hp (inv_nonneg.mpr o.le) (div_nonneg t0 o.le) a
  apply hx
  have e : (1+t)⁻¹ • line (dil p s) x r + (t/(1+t)) • p = x := by
    have el : line (dil p s) x r = (1+t) • x - t • p := by
      rw [line,dil,add_sub_cancel_left,smul_smul,add_smul,one_smul,smul_sub]
      unfold t
      abel
    rw [el,smul_sub,inv_smul_smul₀ o.ne',smul_smul,mul_comm (1+t)⁻¹ t,← div_eq_mul_inv,
      sub_add_cancel]
  rwa [e] at k

lemma persist_convex (cv : Convex ℝ K) (hK : IsCompact K)
    {j : ℕ} {c : Chain (j+1) E} (h : Rel univ K c) (p : E) (hp : p ∈ K)
    (v : Van univ {p} c) : Van univ K c := by
  obtain ⟨u,hu,e⟩ := v.fill_bd
  obtain ⟨s,hs,m⟩ := dil_far (compact_carrier u) (misses.mp hu) hK
  have df := dil_cont p s
  apply Van.of_fill_bd
  apply (line_inside df (WordPrism.edge_cycle j c) h.bd (fun _ hx => dil_compl cv hp hs hx)).plus
  rw [← e]
  exact (Fills.bd (on_carrier u)).send_to df.continuousOn m

end Coord

lemma coord_facts {ι : Type} [Fintype ι] {a b : ι → ℝ} (ab : a ≤ b) :
    Facts (Fintype.card ι) univ (Icc a b) :=
  facts_of_profile (box_profile ab) (persist_convex (convex_Icc _ _) isCompact_Icc)

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {X : Set E}

structure Window (X : Set E) (F : Type) [TopologicalSpace F] where
  O : Set E
  op : IsOpen O
  f : E → F
  g : F → E
  df : ContinuousOn f (X ∩ O)
  dg : Continuous g
  hits : ∀ y, g y ∈ X ∩ O
  left : ∀ x ∈ X ∩ O, g (f x) = x
  right : ∀ y, f (g y) = y

namespace Window
variable (w : Window X F) {B : Set F} {j m : ℕ}

def dom := X ∩ w.O

lemma dom_mem (y : F) : w.g y ∈ w.dom := w.hits y

lemma inj : Function.Injective w.g := Function.LeftInverse.injective w.right

lemma image_dom (B : Set F) : w.g '' B ⊆ w.dom := image_subset_iff.mpr fun y _ => w.hits y

lemma image_x (B : Set F) : w.g '' B ⊆ X := (w.image_dom B).trans inter_subset_left

lemma image_o (B : Set F) : w.g '' B ⊆ w.O := (w.image_dom B).trans inter_subset_right

lemma avoid (x : E) (hx : x ∈ w.dom) (h : x ∉ w.g '' B) : w.f x ∉ B :=
  fun m => h ⟨_,m,w.left x hx⟩

lemma avoid_back (y : F) (_ : y ∈ (univ : Set F)) (h : y ∉ B) : w.g y ∉ w.g '' B :=
  by
    rintro ⟨z,hz,e⟩
    exact h (w.inj e ▸ hz)

variable [Zero E] [Zero F]

omit [Zero E] in
lemma transfer_rel {c : Chain (j+1) E} (h : Rel w.dom (w.g '' B) c) :
    Rel univ B (send w.f (j+1) c) :=
  h.send_to w.df (fun _ _ => trivial) w.avoid

lemma transfer_van {c : Chain j E} (h : On w.dom c) :
    Van w.dom (w.g '' B) c ↔ Van univ B (send w.f j c) := by
  constructor
  · intro v
    exact v.send_to h w.df (fun _ _ => trivial) w.avoid
  · intro v
    have k := v.send_to (On.univ _) w.dg.continuousOn
      (show MapsTo w.g univ w.dom from fun y _ => w.hits y) w.avoid_back
    rwa [send_back (Y:=Set.univ) w.df w.dg.continuousOn (fun _ _ => trivial) w.left h] at k

lemma local_facts (h : Facts m univ B) :
    Facts m w.dom (w.g '' B) := by
  constructor
  · intro j hj c hc
    exact (w.transfer_van hc.inside).mpr (h.off _ hj _ (w.transfer_rel hc))
  · intro j z hz nz c hc
    obtain ⟨r,hr⟩ := h.rank _ _ (w.transfer_rel hz)
      (fun e => nz ((w.transfer_van hz.inside).mpr e)) _ (w.transfer_rel hc)
    refine ⟨r,(w.transfer_van (hc.sub (hz.scale r)).inside).mpr ?_⟩
    rwa [map_sub,map_smul]
  · intro j c hc x hx v
    obtain ⟨y,hy,rfl⟩ := hx
    apply (w.transfer_van hc.inside).mpr
    apply h.persist (w.transfer_rel hc) y hy
    apply (w.transfer_van hc.inside).mp
    rwa [Set.image_singleton]

end Window

lemma Facts.globalize [T1Space E] {O K : Set E} (op : IsOpen O) (ck : IsClosed K) (s : K ⊆ O)
    {m : ℕ} (h : Facts m (X ∩ O) K) : Facts m X K := by
  constructor
  · intro j hj c hc
    obtain ⟨d,hd,e⟩ := hc.localize op ck s
    exact e.plus ((h.off _ hj _ hd).mono inter_subset_left)
  · intro j z hz nz c hc
    obtain ⟨d,hd,e⟩ := hc.localize op ck s
    obtain ⟨u,hu,g⟩ := hz.localize op ck s
    obtain ⟨r,hr⟩ := h.rank _ _ hu (fun v => nz (g.plus (v.mono inter_subset_left))) _ hd
    refine ⟨r,Van.plus (d:=d-r • u) ?_ (hr.mono inter_subset_left)⟩
    have k := e.sub (g.scale r)
    rw [smul_sub] at k
    convert k using 1
    abel
  · intro j c hc x hx v
    obtain ⟨d,hd,e⟩ := hc.localize op ck s
    have t := v.sub (e.restrict (singleton_subset_iff.mpr hx))
    rw [sub_sub_cancel] at t
    have u := t.excise op isClosed_singleton (singleton_subset_iff.mpr (s hx)) hd.inside
    exact e.plus ((h.persist hd x hx u).mono inter_subset_left)

lemma Window.facts [T2Space E] [Zero E] [Zero F] (w : Window X F) {B : Set F}
    (hb : IsCompact B) {m : ℕ} (h : Facts m univ B) : Facts m X (w.g '' B) :=
  (w.local_facts h).globalize w.op (hb.image w.dg).isClosed (w.image_o B)

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E : Type} [TopologicalSpace E] {m j : ℕ} {X K L D : Set E}

lemma compact_fold (h : IsCompact K) (P : Set E → Prop) (e : P ∅)
    (step : ∀ x ∈ K, ∃ B ∈ 𝓝[K] x, ∀ T, P T → P (T ∪ B)) :
    ∃ T, K ⊆ T ∧ P T := by
  let p := fun S : Set E => ∃ B, S ⊆ B ∧ ∀ T, P T → P (T ∪ B)
  have a : p K := by
    refine h.induction_on (p:=p) ?_ ?_ ?_ ?_
    · exact ⟨∅,Subset.rfl,fun T ht => by rw [union_empty]; exact ht⟩
    · rintro U V s ⟨B,t,u⟩
      exact ⟨B,s.trans t,u⟩
    · rintro U V ⟨A,s,u⟩ ⟨B,t,v⟩
      exact ⟨A ∪ B,union_subset_union s t,fun T ht => by rw [← union_assoc]; exact v _ (u _ ht)⟩
    · intro x hx
      obtain ⟨B,g,d⟩ := step x hx
      exact ⟨B,g,B,Subset.rfl,d⟩
  obtain ⟨B,s,g⟩ := a
  exact ⟨B,s,by simpa only [empty_union] using g _ e⟩

def High (m : ℕ) (X K : Set E) : Prop := ∀ j, m < j+1 → TrivAt X K j

lemma high_empty : High m X ∅ := fun _ _ _ _ => Van.empty _ _

lemma Facts.high (h : Facts m X K) : High m X K := fun _ hj => h.off _ hj.ne'

lemma High.union (h : High m X K) (g : High m X L) (f : High m X (K ∩ L))
    (ck : IsClosed K) (cl : IsClosed L) : High m X (K ∪ L) := by
  intro j hj c hc
  refine Van.union_of_triv ck cl (f _ (by omega)) hc.inside
    (h j hj c (hc.restrict subset_union_left)) (g j hj c (hc.restrict subset_union_right))

lemma High.extend [T2Space E]
    (h : IsCompact K) (P : Set E → Prop) (emp : P ∅)
    (step : ∀ (D : Set E), IsOpen D → K ⊆ D →
      ∀ x ∈ K, ∃ B ∈ 𝓝[K] x, IsCompact B ∧ B ⊆ D ∧ High m X B ∧
        ∀ T, IsCompact T → P T → High m X (T ∩ B) ∧ P (T ∪ B)) :
    High m X K := by
  intro j hj c hc
  let D := (carrier (boundary j c))ᶜ
  have op : IsOpen D := (compact_carrier _).isClosed.isOpen_compl
  have ks : K ⊆ D := fun x hx hy => hc.bd.carrier_sub hy hx
  let Q := fun T : Set E => IsCompact T ∧ T ⊆ D ∧ High m X T ∧ P T
  have f (x) (hx : x ∈ K) : ∃ B ∈ 𝓝[K] x, ∀ T, Q T → Q (T ∪ B) := by
    obtain ⟨B,n,cB,sB,hB,v⟩ := step D op ks x hx
    refine ⟨B,n,?_⟩
    rintro T ⟨cT,sT,hT,pT⟩
    obtain ⟨i,p⟩ := v T cT pT
    exact ⟨cT.union cB,union_subset sT sB,hT.union hB i cT.isClosed cB.isClosed,p⟩
  obtain ⟨B,s,_,d,v,_⟩ := compact_fold h Q ⟨isCompact_empty,empty_subset _,high_empty,emp⟩ f
  exact (v j hj c ⟨hc.inside,(on_carrier _).mono fun x hx hy => d hy hx⟩).restrict s

variable {ι : Type} [Fintype ι]

open Metric in
lemma coord_basis {y : ι → ℝ} {T : Set (ι → ℝ)} (ht : T ∈ 𝓝 y) :
    ∃ a b, a ≤ b ∧ Icc a b ∈ 𝓝 y ∧ Icc a b ⊆ T := by
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp ht
  let a := fun i => y i - r
  let b := fun i => y i + r
  have eq : closedBall y r = Icc a b := by
    rw [closedBall_pi y hr.le,← pi_univ_Icc]
    simp only [Real.closedBall_eq_Icc,a,b]
  rw [eq] at sub
  exact ⟨a,b,fun i => (sub_le_self (y i) hr.le).trans (le_add_of_nonneg_right hr.le),
    eq ▸ closedBall_mem_nhds y hr,sub⟩

namespace Window
variable (w : Window X (ι → ℝ))

def box (a b : ι → ℝ) := w.g '' Icc a b

omit [Fintype ι] in
lemma box_compact (a b : ι → ℝ) : IsCompact (w.box a b) := isCompact_Icc.image w.dg

omit [Fintype ι] in
lemma box_dom (a b : ι → ℝ) : w.box a b ⊆ w.dom := w.image_dom _

omit [Fintype ι] in
lemma box_inter (a b c d : ι → ℝ) :
    w.box a b ∩ w.box c d = w.box (a ⊔ c) (b ⊓ d) := by
  unfold box
  rw [← image_inter w.inj,Icc_inter_Icc]

lemma basis {x : E} (hx : x ∈ w.dom) (hD : D ∈ 𝓝 x) :
    ∃ a b, a ≤ b ∧ w.box a b ∈ 𝓝[X] x ∧ w.box a b ⊆ D := by
  have h : w.g ⁻¹' D ∈ 𝓝 (w.f x) := (w.dg.tendsto _)
    (show D ∈ 𝓝 (w.g (w.f x)) by rw [w.left x hx]; exact hD)
  obtain ⟨a,b,ab,nb,sub⟩ := coord_basis h
  refine ⟨a,b,ab,?_,image_subset_iff.mpr sub⟩
  rw [nhdsWithin_restrict X hx.2 w.op]
  have df := w.df x hx
  exact mem_of_superset (inter_mem self_mem_nhdsWithin (df.preimage_mem_nhdsWithin nb))
    fun y hy => ⟨w.f y,hy.2,w.left y hy.1⟩

variable [T2Space E] [Zero E]

lemma box_facts {a b : ι → ℝ} (h : a ≤ b) : Facts (Fintype.card ι) X (w.box a b) :=
  w.facts isCompact_Icc (coord_facts h)

lemma box_high (a b : ι → ℝ) : High (Fintype.card ι) X (w.box a b) := by
  by_cases h : a ≤ b
  · exact (w.box_facts h).high
  · rw [box,Icc_eq_empty h,image_empty]; exact high_empty

lemma high (h : IsCompact K) (s : K ⊆ w.dom) : High (Fintype.card ι) X K := by
  let P := fun T : Set E => ∀ a b, High (Fintype.card ι) X (T ∩ w.box a b)
  have emp : P ∅ := fun _ _ => by rw [empty_inter]; exact high_empty
  refine High.extend h P emp ?_
  intro D op kd x hx
  obtain ⟨a,b,ab,nb,sb⟩ := w.basis (s hx) (op.mem_nhds (kd hx))
  refine ⟨_,nhdsWithin_mono x (s.trans inter_subset_left) nb,w.box_compact a b,sb,
    w.box_high a b,?_⟩
  intro T cT pT
  refine ⟨pT a b,?_⟩
  intro c d
  rw [union_inter_distrib_right,w.box_inter]
  refine (pT c d).union (w.box_high _ _) ?_
    (cT.isClosed.inter (w.box_compact _ _).isClosed) (w.box_compact _ _).isClosed
  rw [inter_assoc,w.box_inter]
  exact pT _ _

end Window

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E : Type} [TopologicalSpace E] {X K : Set E} {j m : ℕ}

/-- Only a real topological atlas is used. The charts cover all of affine space
after shrinking and reparametrization. -/
def Atlas (X : Set E) (m : ℕ) :=
  ∀ x ∈ X, ∃ w : Window X (Fin m → ℝ), x ∈ w.dom

variable [T2Space E] [Zero E]

lemma Atlas.box_near (a : Atlas X m) {x : E} (hx : x ∈ X) {D : Set E} (d : D ∈ 𝓝 x) :
    ∃ w : Window X (Fin m → ℝ), ∃ B ∈ 𝓝[X] x, IsCompact B ∧ B ⊆ w.dom ∧
      B ⊆ D ∧ Facts m X B := by
  obtain ⟨w,hw⟩ := a x hx
  obtain ⟨l,u,lu,n,s⟩ := w.basis hw d
  refine ⟨w,_,n,w.box_compact _ _,w.box_dom _ _,s,?_⟩
  simpa only [Fintype.card_fin] using w.box_facts lu

lemma Atlas.high (a : Atlas X m) (h : IsCompact K) (s : K ⊆ X) : High m X K := by
  refine High.extend h (fun _ => True) trivial ?_
  intro D op kd x hx
  obtain ⟨w,B,n,cB,g,sB,f⟩ := a.box_near (s hx) (op.mem_nhds (kd hx))
  refine ⟨B,nhdsWithin_mono x s n,cB,sB,f.high,fun T cT _ => ⟨?_,trivial⟩⟩
  simpa only [Fintype.card_fin] using w.high (cT.inter_right cB.isClosed)
    (inter_subset_right.trans g)

lemma Atlas.point (a : Atlas X m) {x : E} (hx : x ∈ X) : Facts m X {x} := by
  obtain ⟨w,hw⟩ := a x hx
  have u := w.box_facts (le_refl (w.f x))
  simpa only [Fintype.card_fin,Window.box,Icc_self,image_singleton,w.left x hw] using u

lemma Atlas.detect (a : Atlas X (j+1)) (cX : IsCompact X) {z : Chain (j+1) E}
    (hz : On X z) (v : ∀ x ∈ X, Van X {x} z) : Fills X z := by
  let P := fun T : Set E => IsCompact T ∧ T ⊆ X ∧ Van X T z
  have f : ∀ x ∈ X, ∃ B ∈ 𝓝[X] x, ∀ T, P T → P (T ∪ B) := by
    intro x hx
    obtain ⟨u,hu,h⟩ := v x hx
    obtain ⟨w,B,n,cB,sB,s,_⟩ := a.box_near hx
      ((compact_carrier _).isClosed.isOpen_compl.mem_nhds (misses.mp h))
    have b : Van X B z := ⟨u,hu,(on_carrier _).mono fun y hy h' => s h' hy⟩
    have t : B ⊆ X := sB.trans inter_subset_left
    refine ⟨_,n,?_⟩
    rintro T ⟨cT,sT,vT⟩
    refine ⟨cT.union cB,union_subset sT t,Van.union_of_triv cT.isClosed cB.isClosed ?_ hz vT b⟩
    exact a.high (cT.inter_right cB.isClosed) (inter_subset_right.trans t) _ (by omega)
  obtain ⟨T,t,_,_,u,hu,b⟩ := compact_fold cX P
    ⟨isCompact_empty,empty_subset _,Van.empty _ _⟩ f
  refine ⟨u,hu,?_⟩
  have e := (hz.sub hu.bd).both (b.mono (compl_subset_compl.mpr t))
  rw [inter_compl_self] at e
  exact (sub_eq_zero.mp e.empty).symm

lemma Atlas.nonzero (a : Atlas X (j+1)) (cX : IsCompact X) (p : IsPreconnected X)
    {z : Chain (j+1) E} (hz : On X z) (cz : boundary j z = 0) (nz : ¬ Fills X z) :
    ∀ x ∈ X, ¬ Van X {x} z := by
  have l (x) (hx : x ∈ X) : ∀ᶠ y in 𝓝[X] x, Van X {x} z ↔ Van X {y} z := by
    obtain ⟨_,B,n,_,_,_,f⟩ := a.box_near hx univ_mem
    have u := mem_of_mem_nhdsWithin hx n
    have h := Rel.cycle hz cz B
    filter_upwards [n] with y hy
    exact ⟨fun e => (f.persist h x u e).restrict (singleton_subset_iff.mpr hy),
      fun e => (f.persist h y hy e).restrict (singleton_subset_iff.mpr u)⟩
  intro x hx v
  apply nz
  apply a.detect cX hz
  intro y hy
  exact (p.induction₂ (fun u w => Van X {u} z ↔ Van X {w} z) l
    (fun _ _ _ _ _ _ e f => e.trans f) (fun _ _ _ _ e => e.symm) hx hy).mp v

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap
open CycleSources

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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L4501-L4546 (via LTS Wiki)
-- Adapted to local definitions with a direct continuity proof.
open Metric in
lemma projective_compact {n : ℕ} {X : Set (HSpace n)} (h : ProjAlg n X) :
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

open Metric

lemma projective_cont {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
    {z : HChartSpace d → Fin (n+1) → ℂ} (h : HolLiftInto X U z) :
    ContinuousOn (fun v => projPt (z v)) U := by
  change ContinuousOn (projPt ∘ z) U
  apply ContinuousOn.comp _ h.2.1.continuousOn (t:={p | p ≠ 0}) (fun y hy => (h.2.2 y hy).1)
  intro u hu
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' hu)

lemma real_patch {E D F : Type} [TopologicalSpace E]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : F ≃L[ℝ] D) {X V : Set E} {U : Set D} {g : D → E} {h : E → D}
    (ou : IsOpen U) (ov : IsOpen V) (dg : ContinuousOn g U)
    (im : g '' U = X ∩ V) (dh : ContinuousOn h (X ∩ V))
    (left : ∀ y ∈ U, h (g y) = y) (x : E) (hx : x ∈ X ∩ V) :
    ∃ w : Window X F, x ∈ w.dom := by
  have pair (z : E) (hz : z ∈ X ∩ V) : h z ∈ U ∧ g (h z) = z := by
    rw [← im] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    rw [left _ hy]
    exact ⟨hy,rfl⟩
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp ou (h x) (pair x hx).1
  let B := ball (h x) r
  let P : OpenPartialHomeomorph D D := OpenPartialHomeomorph.univBall (h x) r
  have fP : ∀ z : D, z ∈ P.source := by simp [P]
  have tP : P.target = B := OpenPartialHomeomorph.univBall_target _ hr
  have hit (y : D) : P y ∈ B := tP ▸ P.map_source (fP y)
  have cp : Continuous P := OpenPartialHomeomorph.continuous_univBall _ _
  obtain ⟨S,os,es⟩ := continuousOn_iff'.mp dh B isOpen_ball
  let W := X ∩ (V ∩ S)
  have wh (u : E) (hu : u ∈ X ∩ V) : u ∈ S ↔ h u ∈ B := by
    have a := Set.ext_iff.mp es u
    simpa only [mem_inter_iff,mem_preimage,hu,and_true] using a.symm
  have ww : W ⊆ X ∩ V := fun _ hu => ⟨hu.1,hu.2.1⟩
  have hB (u : E) (hu : u ∈ W) : h u ∈ B := (wh u (ww hu)).mp hu.2.2
  let f := fun z => e.symm (P.symm (h z))
  let l := fun v => g (P (e v))
  have cf : ContinuousOn f W :=
    e.symm.continuous.comp_continuousOn
      (P.symm.continuousOn.comp (dh.mono ww) (by
        intro z hz
        change h z ∈ P.target
        rw [tP]
        exact hB z hz))
  have cl : Continuous l := dg.comp_continuous (cp.comp e.continuous) (fun u => sub (hit _))
  have hi (u : F) : l u ∈ W := by
    have i : P (e u) ∈ U := sub (hit _)
    have a : l u ∈ X ∩ V := im ▸ mem_image_of_mem g i
    refine ⟨a.1,a.2,(wh _ a).mpr ?_⟩
    rw [show l u = g (P (e u)) from rfl,left _ i]
    exact hit _
  have le (u : E) (hu : u ∈ W) : l (f u) = u := by
    have t : h u ∈ P.target := tP.symm ▸ hB _ hu
    unfold l f
    rw [e.apply_symm_apply,P.right_inv t,(pair _ (ww hu)).2]
  have ri (u : F) : f (l u) = u := by
    unfold l f
    rw [left _ (sub (hit _)),P.left_inv (fP _),e.symm_apply_apply]
  refine ⟨⟨V ∩ S,ov.inter os,f,l,cf,cl,hi,le,ri⟩,hx.1,hx.2,?_⟩
  exact (wh _ hx).mpr (mem_ball_self hr)

lemma complex_atlas {n k : ℕ} {X : Set (HSpace n)} (h : SmoothProj n (k+1) X) :
    Atlas X (2*k+2) := by
  have dim : Module.finrank ℝ (Fin (2*k+2) → ℝ) =
      Module.finrank ℝ (HChartSpace (k+1)) := by
    rw [Module.finrank_pi,Fintype.card_fin]
    unfold HChartSpace
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex]
    omega
  let e := Classical.choice (FiniteDimensional.nonempty_continuousLinearEquiv_iff_finrank_eq.mpr dim)
  intro x hx
  obtain ⟨U,V,z,f,hz,ov,xv,im,df,l,_⟩ := h.2.2 x hx
  exact real_patch e hz.1 ov (projective_cont hz) im df l x ⟨hx,xv⟩

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E : Type} [TopologicalSpace E] {X U : Set E} {j : ℕ}
    {z : Chain (j+2) E} {x : E}

lemma Van.flip {m : ℕ} {K : Set E} {a b : Chain m E} (v : Van X K (a-b)) :
    Van X K (b-a) := by
  have h := v.scale (-1)
  rwa [neg_one_smul,neg_sub] at h

lemma Van.join {m : ℕ} {K : Set E} {a b c : Chain m E}
    (v : Van X K (a-b)) (w : Van X K (b-c)) : Van X K (a-c) := by
  simpa only [sub_add_sub_cancel] using v.add w

def Filler (X : Set E) (b : Chain (j+1) E) (x : E) (c : Chain (j+2) E) :=
  On X c ∧ On {x}ᶜ (b-boundary (j+1) c)

lemma Filler.sub {b : Chain (j+1) E} {c d : Chain (j+2) E}
    (h : Filler X b x c) (g : Filler X b x d) : Rel X {x} (c-d) := by
  refine ⟨h.1.sub g.1,?_⟩
  rw [map_sub]
  convert g.2.sub h.2 using 1
  abel

def Family (X U : Set E) (b : Chain (j+1) E) (A : E → Chain (j+2) E) : Prop :=
  ∀ x ∈ U, Filler X b x (A x) ∧ ∀ᶠ y in 𝓝[U] x, Van X {y} (A x - A y)

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E I : Type} [TopologicalSpace E] {X K L U V : Set E} {j m : ℕ}

lemma On.off_point {c : Chain j E} (h : On Kᶜ c) {x : E} (hx : x ∈ K) : On {x}ᶜ c :=
  h.mono (compl_subset_compl.mpr (singleton_subset_iff.mpr hx))

lemma On.all_off {c : Chain j E} (h : ∀ x ∈ K, On {x}ᶜ c) : On Kᶜ c := by
  intro s hs t hx
  exact h (s t) hx s hs t rfl

lemma Van.at_point {c : Chain j E} (h : Van X K c) {x : E} (hx : x ∈ K) :
    Van X {x} c := h.restrict (singleton_subset_iff.mpr hx)

/-- Correct two fillers. The new filler agrees with the first one on K and
the prescribed transition is retained on K ∩ L. The supported correction in
Cut.split is taken in the complement of the overlap. -/
lemma merge_fillers (ck : IsClosed K) (cl : IsClosed L) {c : Chain j E}
    {a b : Chain (j+1) E} {q : Chain (j+2) E}
    (hc : On X c) (ha : On X a) (hb : On X b) (hq : On X q)
    (ea : On Kᶜ (c-boundary j a)) (eb : On Lᶜ (c-boundary j b))
    (eq : On (K ∩ L)ᶜ (a-b-boundary (j+1) q)) :
    ∃ (d : Chain (j+1) E) (t : Chain (j+2) E),
      On X d ∧ On X t ∧ On (K ∪ L)ᶜ (c-boundary j d) ∧
      On Kᶜ (d-a) ∧ On Lᶜ (d-b-boundary (j+1) t) ∧ On (K ∩ L)ᶜ (t-q) := by
  let S := X ∩ (K ∩ L)ᶜ
  have cut : Cut (X ∩ Kᶜ) (X ∩ Lᶜ) (boundary j (a-b-boundary (j+1) q)) :=
    ⟨_,_,((hc.sub ha.bd).both ea).neg,(hc.sub hb.bd).both eb,by
      rw [map_sub,map_sub,bd_bd]; abel⟩
  have onS : On S (a-b-boundary (j+1) q) := ((ha.sub hb).sub hq.bd).both eq
  have e := eq
  rw [compl_inter] at e
  obtain ⟨w,hw,p,r,hp,hr,er⟩ :=
    Cut.split (U := X ∩ Kᶜ) (V := X ∩ Lᶜ) onS ck.isOpen_compl cl.isOpen_compl e
      (fun _ h => ⟨h.1.1,h.2⟩) (fun _ h => ⟨h.1.1,h.2⟩) cut
  have u : On Kᶜ (a-p-a) := by
    convert (hp.mono inter_subset_right).neg using 1
    abel
  have v : On Lᶜ (a-p-b-boundary (j+1) (q+w)) := by
    rw [map_add]
    convert hr.mono inter_subset_right using 1
    rw [show a - p - b - (boundary (j+1) q + boundary (j+1) w) =
        (a-b-boundary (j+1) q-boundary (j+1) w)-p by abel,er]
    abel
  refine ⟨a-p,q+w,ha.sub (hp.mono inter_subset_left),hq.add (hw.mono inter_subset_left),
    ?_,u,v,?_⟩
  · rw [compl_union]
    apply On.both
    · have f := ea.sub u.bd
      rw [map_sub] at f
      convert f using 1
      abel
    · have f := eb.sub v.bd
      rw [map_sub,map_sub,bd_bd] at f
      convert f using 1
      abel
  · rw [add_sub_cancel_left]
    exact hw.mono inter_subset_right

variable [T2Space E] [Zero E]

lemma Atlas.local_top (atlas : Atlas X (j+1)) (ck : IsCompact K)
    (sk : K ⊆ X) {z : Chain (j+1) E} (hz : On X z)
    (v : ∀ x ∈ K, Van X {x} z) : Van X K z := by
  let P := fun T : Set E => IsCompact T ∧ T ⊆ X ∧ Van X T z
  have f : ∀ x ∈ K, ∃ B ∈ 𝓝[K] x, ∀ T, P T → P (T ∪ B) := by
    intro x hx
    obtain ⟨u,hu,h⟩ := v x hx
    obtain ⟨w,B,n,cB,sB,s,_⟩ := atlas.box_near (sk hx)
      ((compact_carrier _).isClosed.isOpen_compl.mem_nhds (misses.mp h))
    have b : Van X B z := ⟨u,hu,(on_carrier _).mono fun y hy h' => s h' hy⟩
    have t : B ⊆ X := sB.trans inter_subset_left
    refine ⟨_,nhdsWithin_mono x sk n,?_⟩
    rintro T ⟨cT,sT,vT⟩
    refine ⟨cT.union cB,union_subset sT t,Van.union_of_triv cT.isClosed cB.isClosed ?_ hz vT b⟩
    exact atlas.high (cT.inter_right cB.isClosed) (inter_subset_right.trans t) _ (by omega)
  obtain ⟨T,t,_,_,h⟩ := compact_fold ck P
    ⟨isCompact_empty,empty_subset _,Van.empty _ _⟩ f
  exact h.restrict t

/-- Glue top-dimensional fillers which agree modulo local boundaries on the
overlap. Both resulting local classes, and the actual boundary condition,
are retained. -/
lemma Atlas.merge_top (atlas : Atlas X (j+2)) (ck : IsCompact K) (cl : IsCompact L)
    (sk : K ⊆ X) {c : Chain (j+1) E} {a b : Chain (j+2) E}
    (hc : On X c) (ha : On X a) (hb : On X b)
    (ea : On Kᶜ (c-boundary (j+1) a)) (eb : On Lᶜ (c-boundary (j+1) b))
    (agree : ∀ x ∈ K ∩ L, Van X {x} (a-b)) :
    ∃ d : Chain (j+2) E, On X d ∧ On (K ∪ L)ᶜ (c-boundary (j+1) d) ∧
      Van X K (d-a) ∧ Van X L (d-b) := by
  obtain ⟨q,hq,eq⟩ := atlas.local_top (ck.inter_right cl.isClosed)
    (inter_subset_left.trans sk) (ha.sub hb) agree
  obtain ⟨d,t,hd,ht,ed,u,v,_⟩ := merge_fillers ck.isClosed cl.isClosed hc ha hb hq ea eb eq
  exact ⟨d,hd,ed,Van.off u X,t,ht,v⟩

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E I : Type} [TopologicalSpace E] {X K L U V : Set E} {j m : ℕ}

variable [T2Space E] [Zero E]

/-- Turn a section of local relative fillers into one chain on a compact
subset. The values are compared modulo local top-dimensional boundaries. -/
lemma Family.compact (atlas : Atlas X (j+2))
    {b : Chain (j+1) E} {A : E → Chain (j+2) E}
    (fam : Family X U b A) (hb : On X b) (ck : IsCompact K) (sk : K ⊆ X) (su : K ⊆ U) :
    ∃ q, On X q ∧ On Kᶜ (b-boundary (j+1) q) ∧
      ∀ x ∈ K, Van X {x} (q-A x) := by
  let P := fun T : Set E => IsCompact T ∧ T ⊆ K ∧
    ∃ q, On X q ∧ On Tᶜ (b-boundary (j+1) q) ∧ ∀ x ∈ T, Van X {x} (q-A x)
  have emp : P ∅ := by
    refine ⟨isCompact_empty,empty_subset _,0,On.zero _,?_,fun _ h => h.elim⟩
    rw [compl_empty]
    exact On.univ _
  have step (x : E) (hx : x ∈ K) : ∃ B ∈ 𝓝[K] x, ∀ T, P T → P (T ∪ B) := by
    obtain ⟨⟨ha,ea⟩,near⟩ := fam x (su hx)
    have good : ∀ᶠ y in 𝓝[U] x, On {y}ᶜ (b-boundary (j+1) (A x)) ∧
        Van X {y} (A x-A y) := (ea.near.filter_mono nhdsWithin_le_nhds).and near
    obtain ⟨D,nD,sD⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp good
    obtain ⟨_,B,nB,cB,_,bD,_⟩ := atlas.box_near (sk hx) nD
    have r (y : E) (hy : y ∈ B ∩ K) :
        On {y}ᶜ (b-boundary (j+1) (A x)) ∧ Van X {y} (A x-A y) :=
      sD ⟨bD hy.1,su hy.2⟩
    have c := cB.inter_right ck.isClosed
    refine ⟨B ∩ K,inter_mem (nhdsWithin_mono x sk nB) self_mem_nhdsWithin,?_⟩
    rintro T ⟨cT,sT,q,hq,eq,agree⟩
    obtain ⟨d,hd,ed,l,u⟩ := atlas.merge_top cT c (sT.trans sk) hb hq ha eq
      (On.all_off fun y hy => (r y hy).1)
      (fun y hy => (agree y hy.1).join (r y hy.2).2.flip)
    refine ⟨cT.union c,union_subset sT inter_subset_right,d,hd,ed,?_⟩
    rintro y (hy|hy)
    · exact (l.at_point hy).join (agree y hy)
    · exact (u.at_point hy).join (r y hy).2
  obtain ⟨T,t,_,_,q,hq,eq,h⟩ := compact_fold ck P emp step
  exact ⟨q,hq,eq.mono (compl_subset_compl.mpr t),fun x hx => h x (t hx)⟩

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E : Type} [TopologicalSpace E] {j : ℕ} {U V : Set E}

def Witness (A : Set E) (j : ℕ) : Prop :=
  ∃ c : Chain j E, On A c ∧ Closed c ∧ ¬ Fills A c

/-- A filling of a cycle already split into two parts admits a cut
on the intersection with exactly the prescribed boundary. -/
lemma cut_for_filling (op : IsOpen U) (oq : IsOpen V)
    {a b : Chain j E} (ha : On U a) (hb : On V b)
    (f : Fills (U ∪ V) (a-b)) :
    ∃ u, On (U ∩ V) (a - boundary j u) := by
  obtain ⟨d,hd,eq⟩ := f
  have cut : Cut U V (boundary j d) := ⟨a,-b,ha,hb.neg,by rw [eq,sub_eq_add_neg]⟩
  obtain ⟨w,_,u,v,hu,hv,e⟩ := Cut.split hd op oq hd inter_subset_right inter_subset_right cut
  have g := congrArg (boundary j) e
  rw [map_sub,bd_bd,sub_zero,eq,map_add] at g
  refine ⟨u,(ha.sub hu.bd).both ?_⟩
  rw [show a-boundary j u = b+boundary j v by
    rw [sub_eq_iff_eq_add]
    rw [sub_eq_iff_eq_add.mp g]
    abel]
  exact hb.add hv.bd

lemma witness_zero (op : IsOpen U) (oq : IsOpen V) (dis : U ∩ V = ∅)
    (l : U.Nonempty) (r : V.Nonempty) : Witness (U ∪ V) 0 := by
  obtain ⟨x,hx⟩ := l
  obtain ⟨y,hy⟩ := r
  refine ⟨point 0 x - point 0 y,
    ((point_on hx _).mono subset_union_left).sub ((point_on hy _).mono subset_union_right),
    ⟨trivial,fun _ => by rw [map_sub,point_wt,point_wt,sub_self]⟩,?_⟩
  intro f
  obtain ⟨u,h⟩ := cut_for_filling op oq (point_on hx _) (point_on hy _) f
  rw [dis] at h
  have e := congrArg (wt 0) h.empty
  rw [map_sub,point_wt,wt_bd,parity_zero,zero_mul,sub_zero,map_zero] at e
  exact one_ne_zero e

lemma suspend (op : IsOpen U) (oq : IsOpen V)
    (al : Acyclic U j) (ar : Acyclic V j)
    (w : Witness (U ∩ V) j) : Witness (U ∪ V) (j+1) := by
  obtain ⟨z,hz,c,nf⟩ := w
  obtain ⟨a,ha,ea⟩ := al _ (hz.mono inter_subset_left) c
  obtain ⟨b,hb,eb⟩ := ar _ (hz.mono inter_subset_right) c
  refine ⟨a-b,(ha.mono subset_union_left).sub (hb.mono subset_union_right),
    Closed.pos (by rw [map_sub,ea,eb,sub_self]),?_⟩
  intro f
  obtain ⟨u,h⟩ := cut_for_filling op oq ha hb f
  exact nf ⟨_,h,by rw [map_sub,bd_bd,ea,sub_zero]⟩

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {ι : Type} [Fintype ι] {a b : ι → ℝ}

lemma puncture_box (ab : a ≤ b) (I : Finset ι) (j : ℕ) (size : I.card = j+1) :
    Witness (outside a b I) j := by
  classical
  induction I using Finset.induction_on generalizing j with
  | empty => simp at size
  | @insert i I hi ih =>
    let D := outside a b I
    let U := D ∪ slab i (Iio (a i))
    let V := D ∪ slab i (Ioi (b i))
    have inter : U ∩ V = D := by
      ext x
      constructor
      · rintro ⟨h|h,g|g⟩
        · exact h
        · exact h
        · exact g
        · exact False.elim ((not_lt.mpr (ab i)) (lt_trans (show b i < x i from g)
            (show x i < a i from h)))
      · exact fun h => ⟨.inl h,.inl h⟩
    have union : outside a b (insert i I) = U ∪ V := by
      ext x
      constructor
      · rintro ⟨k,hk,e⟩
        rcases Finset.mem_insert.mp hk with rfl|h
        · exact e.elim (fun m => .inl (.inr m)) (fun m => .inr (.inr m))
        · exact .inl (.inl ⟨k,h,e⟩)
      · have h : x ∈ D → x ∈ outside a b (insert i I) := by
          rintro ⟨k,hk,e⟩
          exact ⟨k,Finset.mem_insert_of_mem hk,e⟩
        rintro ((g|g)|(g|g))
        · exact h g
        · exact ⟨i,Finset.mem_insert_self _ _,.inl g⟩
        · exact h g
        · exact ⟨i,Finset.mem_insert_self _ _,.inr g⟩
    rw [Finset.card_insert_of_notMem hi,Nat.succ.injEq] at size
    rw [union]
    have op : IsOpen U := (outside_open _ _ _).union (slab_open isOpen_Iio _)
    have oq : IsOpen V := (outside_open _ _ _).union (slab_open isOpen_Ioi _)
    cases j with
    | zero =>
      have g : D = ∅ := by simp [D,Finset.card_eq_zero.mp size,outside]
      exact witness_zero op oq (inter.trans g)
        ⟨fun _ => a i - 1,.inr (sub_lt_self (a i) zero_lt_one)⟩
        ⟨fun _ => b i + 1,.inr (lt_add_one (b i))⟩
    | succ j =>
      refine suspend op oq (spread_coordinate hi a b (convex_Iio _) Set.nonempty_Iio _)
        (spread_coordinate hi a b (convex_Ioi _) Set.nonempty_Ioi _) ?_
      rw [inter]
      exact ih _ size

lemma puncture_witness (ab : a ≤ b) (j : ℕ) (e : Fintype.card ι = j+1) :
    Witness (Icc a b)ᶜ j := by
  have eq : (Icc a b)ᶜ = outside a b Finset.univ := by
    ext x
    change ¬ (a ≤ x ∧ x ≤ b) ↔ ∃ i ∈ (Finset.univ : Finset ι), x i < a i ∨ b i < x i
    constructor
    · intro h
      by_contra hn
      have e (i) : ¬ x i < a i ∧ ¬ b i < x i := not_or.mp (fun g => hn ⟨i,Finset.mem_univ i,g⟩)
      exact h ⟨fun i => le_of_not_gt (e i).1,fun i => le_of_not_gt (e i).2⟩
    · rintro ⟨i,_,h|h⟩ ⟨l,r⟩
      · exact (not_lt.mpr (l i)) h
      · exact (not_lt.mpr (r i)) h
  rw [eq]
  exact puncture_box ab _ j (by rwa [Finset.card_univ])

lemma puncture_origin (j : ℕ) :
    ∃ c : Chain (j+1) (Fin (j+1) → ℝ), Rel univ {0} c ∧ ¬ Van univ {0} c := by
  obtain ⟨z,hz,cl,nf⟩ := puncture_witness (le_refl (0 : Fin (j+1) → ℝ)) j
    (Fintype.card_fin _)
  rw [Icc_self] at hz nf
  obtain ⟨c,hc,ec⟩ := fill_all cl
  refine ⟨c,⟨hc,ec.symm ▸ hz⟩,?_⟩
  intro v
  apply nf
  rw [← ec]
  exact v.fill_bd

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

open WordPrism
variable {A E : Type} [TopologicalSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : ℕ} {f g : A → E} {S : Set A} {W : Set E}

def across (H : (n : ℕ) → Simplex n A → Block n E) (n : ℕ) :
    Chain n A →ₗ[ℚ] Chain (n+1) E :=
  Finsupp.linearCombination ℚ (fun s => prism (H n s))

omit [NormedSpace ℝ E] in
lemma across_one (H : (n : ℕ) → Simplex n A → Block n E) {n : ℕ} (s : Simplex n A) :
    across H n (Finsupp.single s 1) = prism (H n s) := by
  rw [across,Finsupp.linearCombination_single,one_smul]

omit [NormedSpace ℝ E] in
lemma across_bound (G : (n : ℕ) → Simplex n A → Prop)
    (H : (n : ℕ) → Simplex n A → Block n E) (f g : A → E)
    (start : ∀ n s, G n s → slice (H n s) 0 = sendSimplex f s)
    (finish : ∀ n s, G n s → slice (H n s) 1 = sendSimplex g s)
    (nat : ∀ n s, G (n+1) s → ∀ i x r,
      H (n+1) s (_root_.stdSimplex.map (Fin.succAbove i) x,r) =
        H n (simplexFace s i) (x,r))
    {j : ℕ} (c : Chain j A) (hc : IsCycle c) (good : ∀ s, c s ≠ 0 → G j s) :
    edge j (across H j c) = send f j c - send g j c := by
  cases j with
  | zero =>
    refine agree ((edge 0).comp (across H 0)) (send f 0 - send g 0) c ?_
    intro s hs
    rw [LinearMap.comp_apply,LinearMap.sub_apply,send_one,across_one,send_one,
      prism,read_edge _ (block_edge _),base_bridge,read_ends,
      start _ _ (good _ hs),finish _ _ (good _ hs)]
  | succ j =>
    have h : edge (j+1) (across H (j+1) c) =
        (send f (j+1) c - send g (j+1) c) - across H j (edge j c) := by
      refine agree ((edge (j+1)).comp (across H (j+1)))
        ((send f (j+1) - send g (j+1)) - (across H j).comp (edge j)) c ?_
      intro s hs
      rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.sub_apply,
        send_one,LinearMap.comp_apply,across_one,send_one,prism,
        read_edge _ (block_edge _),step_bridge,map_sub,read_ends,start _ _ (good _ hs),
        finish _ _ (good _ hs),boundary_single,map_sum,map_sum,edge_unit,map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [map_zsmul,map_zsmul,map_zsmul,across_one]
      exact congrArg (fun z : Chain (j+1) E => (-1:ℤ)^i.val • z)
        (prism_face _ _ i (nat j s (good s hs) i))
    change edge j c = 0 at hc
    rw [h,hc,map_zero,sub_zero]

def straight (f g : A → E) (n : ℕ) (s : Simplex n A) : Block n E :=
  ⟨fun p => sendSimplex f s p.1 +
      p.2.val 1 • (sendSimplex g s p.1-sendSimplex f s p.1),by
    have a := (sendSimplex f s).continuous.comp (continuous_fst (Y:=BarySimplex 1))
    have b := (sendSimplex g s).continuous.comp (continuous_fst (Y:=BarySimplex 1))
    have t : Continuous (fun p : BarySimplex n × BarySimplex 1 => p.2.val 1) :=
      (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)
    exact a.add (t.smul (b.sub a))⟩

lemma straight_eval (df : ContinuousOn f S) (dg : ContinuousOn g S)
    {s : Simplex j A} (h : ∀ y, s y ∈ S) (x : BarySimplex j) (r : BarySimplex 1) :
    straight f g j s (x,r) = f (s x) + r.val 1 • (g (s x)-f (s x)) := by
  change sendSimplex f s x + r.val 1 • (sendSimplex g s x - sendSimplex f s x) = _
  rw [send_eval df h,send_eval dg h]

lemma straight_fill {c : Chain j A} (df : ContinuousOn f S) (dg : ContinuousOn g S)
    (hc : On S c) (cc : IsCycle c)
    (inside : ∀ x ∈ S, ∀ r ∈ Icc (0:ℝ) 1, f x + r • (g x-f x) ∈ W) :
    Fills W (send f j c - send g j c) := by
  refine ⟨across (straight f g) j c,?_,?_⟩
  · refine carry (across (straight f g) j) c (fun s : Simplex (j+1) E => ∀ x, s x ∈ W) ?_
    intro s hs
    rw [across_one]
    apply prism_inside
    rintro ⟨x,r⟩
    rw [straight_eval df dg (hc s hs)]
    exact inside _ (hc s hs x) _ ⟨r.property.1 _,_root_.stdSimplex.le_one _ _⟩
  · refine across_bound (fun _ s => ∀ x, s x ∈ S) (straight f g) f g ?_ ?_ ?_ c cc hc
    · intro n s h
      apply ContinuousMap.ext
      intro x
      simp [slice,straight]
    · intro n s h
      apply ContinuousMap.ext
      intro x
      simp [slice,straight]
    · intro n s h i x r
      rw [straight_eval df dg h,straight_eval df dg
        (s:=simplexFace s i) (fun y => h (_root_.stdSimplex.map i.succAbove y))]
      rfl

lemma straight_van {c : Chain (j+1) A} (df : ContinuousOn f S) (dg : ContinuousOn g S)
    (hc : On S c) {K : Set A} {B : Set E} (bd : On K (boundary j c))
    (inside : ∀ x ∈ S, x ∈ K → ∀ r ∈ Icc (0:ℝ) 1, f x + r • (g x-f x) ∉ B) :
    Van univ B (send f (j+1) c - send g (j+1) c) := by
  apply Van.of_fill_bd
  rw [map_sub,send_bd df hc,send_bd dg hc]
  exact straight_fill (df.mono inter_subset_left) (dg.mono inter_subset_left)
    (hc.bd.both bd) (Closed.bd c).1 (fun x hx => inside x hx.1 hx.2)

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E D F : Type} [TopologicalSpace E] [NormedAddCommGroup D]
    [TopologicalSpace F] {j : ℕ} {X : Set E}

lemma send_eq [Zero F] {f g : E → F} (df : ContinuousOn f X) (dg : ContinuousOn g X)
    (e : EqOn f g X) {c : Chain j E} (hc : On X c) :
    send f j c = send g j c := by
  apply WordPrism.agree _ _ c
  intro s hs
  rw [send_one,send_one]
  congr 1
  apply ContinuousMap.ext
  intro x
  rw [send_eval df (hc s hs),send_eval dg (hc s hs),e (hc s hs x)]

lemma send_then [Zero F] {f : E → D} {g : D → F} (df : ContinuousOn f X)
    (dg : Continuous g) {c : Chain j E} (hc : On X c) :
    send g j (send f j c) = send (g ∘ f) j c := by
  apply WordPrism.agree ((send g j).comp (send f j)) _ c
  intro s hs
  rw [LinearMap.comp_apply,send_one,send_one,send_one]
  congr 1
  apply ContinuousMap.ext
  intro x
  rw [send_eval (dg.continuousOn (s:=univ)) (fun _ => trivial),send_eval df (hc s hs),
    send_eval (dg.comp_continuousOn df) (hc s hs)]
  rfl

lemma send_identity [Zero E] (c : Chain j E) : send id j c = c := by
  apply WordPrism.agree _ LinearMap.id c
  intro s _
  rw [LinearMap.id_apply,send_one]
  congr 1
  apply ContinuousMap.ext
  intro y
  exact send_eval (X:=univ) (f:=id) (s:=s) continuous_id.continuousOn (fun _ => trivial) y

structure Plate (X : Set E) (D : Type) [TopologicalSpace D] where
  V : Set E
  T : Set D
  up : E → D
  down : D → E
  ov : IsOpen V
  ot : IsOpen T
  df : ContinuousOn up (X ∩ V)
  dg : ContinuousOn down T
  ft : MapsTo up (X ∩ V) T
  gt : MapsTo down T (X ∩ V)
  left : ∀ y ∈ X ∩ V, down (up y) = y
  right : ∀ y ∈ T, up (down y) = y

namespace Plate
variable (w : Plate X D) {x : E} {c : Chain j E}

def dom := X ∩ w.V

def coords (x : E) (z : E) := w.up z - w.up x

def source (x : E) := (fun z => z+w.up x) ⁻¹' w.T

def chart (x : E) (z : D) := w.down (z+w.up x)

lemma os (x : E) : IsOpen (w.source x) :=
  w.ot.preimage (continuous_id.add continuous_const)

lemma oin (hx : x ∈ w.dom) : (0:D) ∈ w.source x := by
  change (0:D)+w.up x ∈ w.T
  rw [zero_add]
  exact w.ft hx

lemma lower (x : E) : MapsTo (w.chart x) (w.source x) w.dom :=
  fun _ h => w.gt h

lemma raise (x : E) : MapsTo (w.coords x) w.dom (w.source x) := by
  intro y hy
  change w.up y - w.up x + w.up x ∈ w.T
  rw [sub_add_cancel]
  exact w.ft hy

lemma cu (x : E) : ContinuousOn (w.coords x) w.dom := w.df.sub continuousOn_const

lemma cd (x : E) : ContinuousOn (w.chart x) (w.source x) :=
  w.dg.comp (continuous_id.add continuous_const).continuousOn (fun _ h => h)

lemma cu_cd (x : E) (z : D) (hz : z ∈ w.source x) : w.coords x (w.chart x z) = z := by
  rw [coords,chart,w.right _ hz,add_sub_cancel_right]

lemma cd_cu (x : E) (z : E) (hz : z ∈ w.dom) : w.chart x (w.coords x z) = z := by
  rw [coords,chart,sub_add_cancel,w.left _ hz]

lemma center (x : E) : w.coords x x = 0 := sub_self _

lemma inject (x : E) (hx : x ∈ w.dom) (z : E) (hz : z ∈ w.dom) (ne : z ∉ ({x} : Set E)) :
    w.coords x z ∉ ({0} : Set D) := by
  intro h
  have e : w.coords x z = w.coords x x := (show w.coords x z = 0 from h).trans (w.center _).symm
  apply ne
  change z = x
  calc
    _ = w.chart x (w.coords x z) := (w.cd_cu _ _ hz).symm
    _ = w.chart x (w.coords x x) := by rw [e]
    _ = x := w.cd_cu _ _ hx

lemma away (x : E) (z : D) (hz : z ∈ w.source x) (ne : z ∉ ({0} : Set D)) :
    w.chart x z ∉ ({x} : Set E) := by
  intro e
  exact ne ((w.cu_cd _ _ hz).symm.trans (by rw [show w.chart x z = x from e,w.center]))

variable [Zero E] [T2Space E]

lemma transfer (hx : x ∈ w.dom) (hc : On w.dom c) :
    Van X {x} c ↔ Van univ {0} (send (w.coords x) j c) := by
  constructor
  · intro v
    have e := v.excise w.ov isClosed_singleton (singleton_subset_iff.mpr hx.2) hc
    exact e.send_to hc (w.cu _) (fun _ _ => trivial) (w.inject _ hx)
  · intro v
    have h := hc.send_to (w.cu _) (w.raise x)
    have g := v.excise (w.os _) isClosed_singleton (singleton_subset_iff.mpr (w.oin hx))
      (h.mono (subset_inter (subset_univ _) Subset.rfl))
    rw [univ_inter] at g
    have u := g.send_to h (w.cd _) (w.lower _) (w.away _)
    rw [send_back (w.cu _) (w.cd _) (w.raise _) (w.cd_cu _) hc] at u
    exact u.mono inter_subset_left

end Plate

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [FiniteDimensional ℂ D] {j : ℕ}

def linearArc (L : D →L[ℂ] D) (z : ℂ) (v : D) := v + z • (L v - v)

/-- Singular parameters lie over the finite set of eigenvalues of L - 1. -/
lemma finite_bad (L : D →L[ℂ] D) :
    {z : ℂ | ∃ v : D, v ≠ 0 ∧ linearArc L z v = 0}.Finite := by
  let A : Module.End ℂ D := L.toLinearMap - LinearMap.id
  have inj : Function.Injective (fun z : ℂ => -z⁻¹) := neg_injective.comp inv_injective
  apply (A.finite_hasEigenvalue.preimage inj.injOn).subset
  rintro z ⟨v,nv,e⟩
  have nz : z ≠ 0 := by
    rintro rfl
    exact nv (by simpa [linearArc] using e)
  have ev : z • A v = -v := eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans e)
  refine Module.End.hasEigenvalue_of_hasEigenvector (x:=v)
    ⟨Module.End.mem_eigenspace_iff.mpr ?_,nv⟩
  change A v = -z⁻¹ • v
  rw [← inv_smul_smul₀ nz (A v),ev,smul_neg,neg_smul]

omit [FiniteDimensional ℂ D] in
lemma arc_cont (L : D →L[ℂ] D) (z : ℂ) : Continuous (linearArc L z) :=
  continuous_id.add (continuous_const.smul (L.continuous.sub continuous_id))

omit [FiniteDimensional ℂ D] in
lemma arc_point (L : D →L[ℂ] D) (z w : ℂ) (v : D) (r : ℝ) :
    linearArc L z v + r • (linearArc L w v - linearArc L z v) =
      linearArc L (z + r • (w-z)) v := by
  rw [linearArc,linearArc,linearArc,add_sub_add_left_eq_sub,add_smul,
    smul_assoc,sub_smul,add_assoc]

lemma linear_orientation (L : D →L[ℂ] D) (inj : Function.Injective L)
    {c : Chain (j+1) D} (rel : Rel univ {0} c) :
    Van univ {0} (send L (j+1) c - c) := by
  let B := {z : ℂ | ∃ v : D, v ≠ 0 ∧ linearArc L z v = 0}
  have fin : B.Finite := finite_bad L
  have conn : IsConnected Bᶜ :=
    fin.countable.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
  have first : (0:ℂ) ∈ Bᶜ := by
    rintro ⟨v,nv,hv⟩
    exact nv (by simpa [linearArc] using hv)
  have last : (1:ℂ) ∈ Bᶜ := by
    rintro ⟨v,nv,hv⟩
    apply nv
    apply inj
    rw [map_zero]
    simpa [linearArc] using hv
  let a := fun z => send (linearArc L z) (j+1) c
  have step (z : ℂ) (hz : z ∈ Bᶜ) : ∀ᶠ w in 𝓝[Bᶜ] z, Van univ {0} (a z-a w) := by
    obtain ⟨r,pr,sub⟩ := Metric.isOpen_iff.mp fin.isClosed.isOpen_compl z hz
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z pr)] with w hw
    refine straight_van (arc_cont L z).continuousOn (arc_cont L w).continuousOn
      rel.inside rel.bd ?_
    intro v _ nv t ht
    rw [arc_point]
    have p : z + t • (w-z) ∈ ball z r := by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1]
      apply (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt
      rwa [← dist_eq_norm]
    intro e
    exact sub p ⟨v,nv,e⟩
  have act := conn.isPreconnected.induction₂ (fun z w => Van univ {0} (a z-a w)) step
    (fun _ _ _ _ _ _ h g => h.join g) (fun _ _ _ _ h => h.flip) last first
  have e : linearArc L 1 = L := by funext x; simp [linearArc]
  have f : linearArc L 0 = id := by funext x; simp [linearArc]
  unfold a at act
  rwa [e,f,send_identity] at act

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]

/-- Local comparison of an immersion with its complex differential. -/
lemma punctured_estimate {f : D → D} {L : D →L[ℂ] D} {p : D}
    (df : HasFDerivAt f L p) (inj : Function.Injective L) :
    ∀ᶠ u in 𝓝 p, u ≠ p → ∀ r ∈ Icc (0:ℝ) 1,
      L (u-p) + r • (f u - f p - L (u-p)) ≠ 0 := by
  obtain ⟨A,hA,bound⟩ := L.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr inj)
  have pa : 0 < (A:ℝ) := by exact_mod_cast hA
  have pos : 0 < 1/(2*(A:ℝ)) := by positivity
  filter_upwards [df.isLittleO.def pos] with u hu
  intro ne r hr eq
  change ‖f u - f p - L (u-p)‖ ≤ 1/(2*(A:ℝ))*‖u-p‖ at hu
  have v := bound.le_mul_dist u p
  change dist u p ≤ (A:ℝ) * dist (L u) (L p) at v
  rw [dist_eq_norm,dist_eq_norm,← map_sub] at v
  have g : ‖L (u-p)‖ ≤ 1/(2*(A:ℝ))*‖u-p‖ := by
    rw [eq_neg_of_add_eq_zero_left eq,norm_neg,norm_smul,Real.norm_of_nonneg hr.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans hu
  have h := v.trans (mul_le_mul_of_nonneg_left g pa.le)
  rw [← mul_assoc,show (A:ℝ)*(1/(2*(A:ℝ))) = 1/2 by field_simp] at h
  linarith [norm_pos_iff.mpr (sub_ne_zero.mpr ne)]

variable {E : Type} [TopologicalSpace E] {X : Set E} {x : E} {w v : Plate X D} {j : ℕ}

def CompatibleAt (x : E) (w v : Plate X D) : Prop :=
  ∃ L : D →L[ℂ] D, HasFDerivAt (v.up ∘ w.down) L (w.up x) ∧ Function.Injective L

lemma comparison_in_chart (hx : x ∈ w.dom) (hy : x ∈ v.dom)
    (compat : CompatibleAt x w v) :
    ∃ O, IsOpen O ∧ x ∈ O ∧ X ∩ O ⊆ w.dom ∩ v.dom ∧
      ∀ c : Chain (j+1) E, On (X ∩ O) c → On {x}ᶜ (boundary j c) →
        Van univ {0} (send (w.coords x) (j+1) c - send (v.coords x) (j+1) c) := by
  obtain ⟨L,dL,inj⟩ := compat
  have est := punctured_estimate dL inj
  obtain ⟨A,hA,oA,mem⟩ := _root_.mem_nhds_iff.mp est
  obtain ⟨B,bx,sb⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    ((w.df _ hx).preimage_mem_nhdsWithin (oA.mem_nhds mem))
  obtain ⟨O,sub,op,xo⟩ := _root_.mem_nhds_iff.mp
    (inter_mem bx (inter_mem (w.ov.mem_nhds hx.2) (v.ov.mem_nhds hy.2)))
  have l : X ∩ O ⊆ w.dom := fun _ h => ⟨h.1,(sub h.2).2.1⟩
  have r : X ∩ O ⊆ v.dom := fun _ h => ⟨h.1,(sub h.2).2.2⟩
  refine ⟨O,op,xo,subset_inter l r,?_⟩
  intro c hc bd
  have rel : Rel univ {0} (send (w.coords x) (j+1) c) :=
    (show Rel w.dom {x} c from ⟨hc.mono l,bd⟩).send_to (w.cu x)
      (fun _ _ => trivial) (w.inject x hx)
  have h := linear_orientation L inj rel
  rw [send_then (w.cu x) L.continuous (hc.mono l)] at h
  refine h.flip.join (straight_van (L.continuous.comp_continuousOn ((w.cu x).mono l))
    ((v.cu x).mono r) hc bd ?_)
  intro y hy' ny t ht
  have p : w.up y ∈ A := sb ⟨(sub hy'.2).1,l hy'⟩
  have ne : w.up y ≠ w.up x := fun e => w.inject x hx y (l hy') ny (sub_eq_zero.mpr e)
  have result := hA p ne t ht
  simp only [Function.comp_apply,w.left _ (l hy'),w.left _ hx] at result
  exact result

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E D : Type} [TopologicalSpace E] [NormedAddCommGroup D]
    {X : Set E} {j : ℕ}

structure Stamp (w : Plate X D) (x : E) (q : Chain (j+1) D) (a : Chain (j+1) E) : Prop where
  center : x ∈ w.dom
  inside : On w.dom a
  cycle : Rel X {x} a
  value : Van univ {0} (send (w.coords x) (j+1) a - q)

variable {w : Plate X D} {x : E} {q : Chain (j+1) D} {a b : Chain (j+1) E}

lemma Plate.choose_stamp [Zero E] (hx : x ∈ w.dom) (hq : Rel univ {0} q) :
    ∃ a, Stamp w x q a := by
  obtain ⟨u,hu,e⟩ := hq.localize (w.os x) isClosed_singleton (singleton_subset_iff.mpr (w.oin hx))
  rw [univ_inter] at hu
  have v := hu.send_to (w.cd x) (w.lower x) (w.away x)
  refine ⟨_,hx,v.inside,⟨v.inside.mono inter_subset_left,v.bd⟩,?_⟩
  rw [send_back (w.cd x) (w.cu x) (w.lower x) (w.cu_cd x) hu.inside]
  exact e.flip

lemma Stamp.nonzero [Zero E] [T2Space E] (s : Stamp w x q a) (nq : ¬ Van univ {0} q) :
    ¬ Van X {x} a :=
  fun z => nq (s.value.flip.plus ((w.transfer s.center s.inside).mp z))

lemma Stamp.refine [Zero E] [T2Space E] (s : Stamp w x q a)
    (hb : On w.dom b) (g : Rel X {x} b) (e : Van X {x} (a-b)) :
    Stamp w x q b := by
  have d := (w.transfer s.center (s.inside.sub hb)).mp e
  rw [map_sub] at d
  exact ⟨s.center,hb,g,d.flip.join s.value⟩

lemma Stamp.same [Zero E] [T2Space E] (s : Stamp w x q a) (t : Stamp w x q b) :
    Van X {x} (a-b) := by
  apply (w.transfer s.center (s.inside.sub t.inside)).mpr
  rw [map_sub]
  exact s.value.join t.value.flip

lemma Stamp.near [NormedSpace ℝ D] [T2Space E] (s : Stamp w x q a) :
    ∀ᶠ y in 𝓝[X] x, Stamp w y q a := by
  let K := carrier (boundary j a)
  have sub : K ⊆ w.dom := s.inside.bd.carrier_sub
  have closed : IsClosed (w.up '' K) :=
    ((compact_carrier _).image_of_continuousOn (w.df.mono sub)).isClosed
  have outside : w.up x ∉ w.up '' K := by
    rintro ⟨z,hz,eq⟩
    have e : z = x := by
      calc
        _ = w.down (w.up z) := (w.left _ (sub hz)).symm
        _ = w.down (w.up x) := by rw [eq]
        _ = x := w.left _ s.center
    exact misses.mp s.cycle.bd (e ▸ hz)
  obtain ⟨r,pr,small⟩ := Metric.isOpen_iff.mp closed.isOpen_compl _ outside
  have dom : w.dom ∈ 𝓝[X] x := inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (w.ov.mem_nhds s.center.2))
  have nu : ∀ᶠ y in 𝓝[X] x, w.up y ∈ ball (w.up x) r := by
    have step := (w.df _ s.center).preimage_mem_nhdsWithin (ball_mem_nhds _ pr)
    exact (nhdsWithin_le_of_mem dom) step
  filter_upwards [dom,nu,s.cycle.bd.near.filter_mono nhdsWithin_le_nhds] with y hy dy bd
  refine ⟨hy,s.inside,⟨s.cycle.inside,bd⟩,Van.join ?_ s.value⟩
  refine straight_van (w.cu y) (w.cu x) s.inside (on_carrier _) ?_
  intro z _ hz t ht e
  have eq : (w.up z - w.up y) + t • ((w.up z - w.up x) - (w.up z - w.up y)) = 0 := e
  rw [sub_sub_sub_cancel_left] at eq
  have g : w.up z-w.up x = (1-t) • (w.up y-w.up x) := by
    have e' := eq_neg_of_add_eq_zero_right eq
    rw [sub_smul,one_smul,e']
    abel
  refine small ?_ ⟨z,hz,rfl⟩
  rw [mem_ball,dist_eq_norm,g,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  apply (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ht.1)).trans_lt
  rwa [← dist_eq_norm]

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E D : Type} [TopologicalSpace E] [Zero E] [T2Space E]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    {X : Set E} {j : ℕ} {w v : Plate X D} {x : E} {q : Chain (j+1) D}
    {a b : Chain (j+1) E}

/-- Normalize a single representative inside both charts by excision.
The coordinate transition acts trivially on its local class. -/
lemma Stamp.compare (s : Stamp w x q a) (t : Stamp v x q b) (h : CompatibleAt x w v) :
    Van X {x} (a-b) := by
  obtain ⟨O,op,xo,sub,g⟩ := comparison_in_chart (j:=j) s.center t.center h
  obtain ⟨c,hc,e⟩ := s.cycle.localize op isClosed_singleton (singleton_subset_iff.mpr xo)
  have m := s.refine (hc.inside.mono (sub.trans inter_subset_left))
    ⟨hc.inside.mono inter_subset_left,hc.bd⟩ e
  have n : Stamp v x q c :=
    ⟨t.center,hc.inside.mono (sub.trans inter_subset_right),m.cycle,
      (g c hc.inside hc.bd).flip.join m.value⟩
  exact e.join (n.same t)

theorem glue_orientation (atlas : Atlas X (j+2)) (ck : IsCompact X) (ne : X.Nonempty)
    (S : Set (Plate X D)) (cov : ∀ x ∈ X, ∃ w ∈ S, x ∈ w.dom)
    (compat : ∀ w ∈ S, ∀ v ∈ S, ∀ x ∈ w.dom ∩ v.dom, CompatibleAt x w v)
    (z : Chain (j+2) D) (rel : Rel univ {0} z) (nz : ¬ Van univ {0} z) :
    ∃ c : Chain (j+2) E, On X c ∧ IsCycle c ∧ ¬ Fills X c := by
  classical
  obtain ⟨p,hp⟩ := ne
  have : Nonempty (Plate X D) := ⟨(cov p hp).choose⟩
  choose! W good hW using cov
  choose! A hA using fun x hx => Plate.choose_stamp (hW x hx) rel
  have fam : Family X X (0 : Chain (j+1) E) A := by
    intro x hx
    refine ⟨⟨(hA x hx).cycle.inside,?_⟩,?_⟩
    · rw [zero_sub]
      exact (hA x hx).cycle.bd.neg
    filter_upwards [(hA x hx).near,self_mem_nhdsWithin] with y hy gy
    exact hy.compare (hA y gy) (compat _ (good x hx) _ (good y gy) _ ⟨hy.center,hW y gy⟩)
  obtain ⟨c,hc,bd,eq⟩ := Family.compact atlas fam (On.zero X) ck Subset.rfl Subset.rfl
  rw [zero_sub] at bd
  have e' := bd.neg
  rw [neg_neg] at e'
  have e := hc.bd.both e'
  rw [inter_compl_self] at e
  refine ⟨c,hc,e.empty,?_⟩
  rintro ⟨d,hd,ed⟩
  exact (hA p hp).nonzero nz ((eq p hp).flip.plus ⟨d,hd,by rw [ed,sub_self]; exact On.zero _⟩)

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

open CycleSources

variable {n d : ℕ} {i : Fin (n+1)} {z w : Fin (n+1) → ℂ}

def normalized (i : Fin (n+1)) (v : Fin (n+1) → ℂ) := (v i)⁻¹ • v

lemma normalize_nonzero (hi : z i ≠ 0) : normalized i z ≠ 0 :=
  smul_ne_zero (inv_ne_zero hi) (fun e => hi (congrFun e i))

lemma normalized_proj (hi : z i ≠ 0) : projPt (normalized i z) = projPt z :=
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
    normalized i z j = projPt z (j,i) / projPt z (i,i) := by
  have n := normSum_ne_zero' (show z ≠ 0 from fun e => hi (congrFun e i))
  have h := star_ne_zero.mpr hi
  simp only [normalized,Pi.smul_apply,smul_eq_mul,projPt]
  field_simp

lemma normalized_eq (hi : z i ≠ 0) (e : projPt z = projPt w) :
    normalized i z = normalized i w := by
  funext j
  rw [normalized_val hi, normalized_val (same_coord hi e),e]

lemma proj_diff (nz : z ≠ 0) : DifferentiableAt ℝ projPt z := by
  have coord (i : Fin (n+1)) : DifferentiableAt ℝ (fun y : Fin (n+1) → ℂ => y i) z :=
    differentiableAt_pi.mp (differentiableAt_id (𝕜:=ℝ) (x:=z)) i
  have bar (i : Fin (n+1)) : DifferentiableAt ℝ (fun y : Fin (n+1) → ℂ => star (y i)) z :=
    Complex.conjCLE.differentiableAt.comp z (coord i)
  apply differentiableAt_pi.mpr
  intro ij
  simp only [projPt,div_eq_mul_inv]
  exact ((coord ij.1).mul (bar ij.2)).mul ((DifferentiableAt.fun_sum (𝕜:=ℝ)
    (u:=Finset.univ) (A:=fun i (y : Fin (n+1) → ℂ) => y i * star (y i))
    (fun i _ => (coord i).mul (bar i))).inv (normSum_ne_zero' nz))

variable {g : HChartSpace d → Fin (n+1) → ℂ} {p : HChartSpace d}

lemma norm_diff (dg : DifferentiableAt ℂ g p) (hi : g p i ≠ 0) :
    DifferentiableAt ℂ (normalized i ∘ g) p :=
  ((differentiableAt_pi.mp dg i).inv hi).smul dg

lemma norm_immersion (dg : DifferentiableAt ℂ g p) (hi : g p i ≠ 0)
    (inj : Function.Injective (fderiv ℝ (projPt ∘ g) p)) :
    Function.Injective (fderiv ℂ (normalized i ∘ g) p) := by
  have df := norm_diff dg hi
  have near : projPt ∘ g =ᶠ[𝓝 p] projPt ∘ (normalized i ∘ g) := by
    filter_upwards [(differentiableAt_pi.mp dg i).continuousAt.eventually_ne hi] with y hy
    exact (normalized_proj hy).symm
  have eq := (((proj_diff (normalize_nonzero hi)).hasFDerivAt.comp p
    (df.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq near).fderiv
  rw [eq] at inj
  intro x y h
  exact inj (congrArg (fderiv ℝ projPt (normalized i (g p))) h)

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

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {n d : ℕ} {X : Set (HSpace n)} {w v : Plate X (HChartSpace d)} {x : HSpace n}

/-- The only data beyond the homeomorphism are a holomorphic lift and
the real rank condition from SmoothProj. -/
def Regular (w : Plate X (HChartSpace d)) :=
  ∃ g, HolLiftInto X w.T g ∧ w.down = projPt ∘ g ∧
    ∀ u ∈ w.T, Function.Injective (fderiv ℝ w.down u)

lemma regular_cover (hX : SmoothProj n d X) (x : HSpace n) (hx : x ∈ X) :
    ∃ w : Plate X (HChartSpace d), Regular w ∧ x ∈ w.dom := by
  obtain ⟨T,V,g,h,hg,ov,hv,im,ch,r,inj⟩ := hX.2.2 x hx
  have pair (y : HSpace n) (hy : y ∈ X ∩ V) : h y ∈ T ∧ projPt (g (h y)) = y := by
    rw [← im] at hy
    obtain ⟨u,hu,rfl⟩ := hy
    rw [r _ hu]
    exact ⟨hu,rfl⟩
  let w : Plate X (HChartSpace d) := {
    V := V
    T := T
    up := h
    down := projPt ∘ g
    ov := ov
    ot := hg.1
    df := ch
    dg := projective_cont hg
    ft := fun y hy => (pair y hy).1
    gt := fun y hy => im ▸ mem_image_of_mem _ hy
    left := fun y hy => (pair y hy).2
    right := r }
  exact ⟨w,⟨g,hg,rfl,inj⟩,hx,hv⟩

lemma overlap (hx : x ∈ w.dom) (hy : x ∈ v.dom) :
    ∀ᶠ u in 𝓝 (w.up x), u ∈ w.T ∧ w.down u ∈ v.dom := by
  have z := w.ft hx
  have d := (w.dg _ z).continuousAt (w.ot.mem_nhds z)
  have e : w.down (w.up x) ∈ v.V := by rw [w.left _ hx]; exact hy.2
  filter_upwards [w.ot.mem_nhds z,d.preimage_mem_nhds (v.ov.mem_nhds e)] with y h k
  exact ⟨h,(w.gt h).1,k⟩

lemma diff_transition (a : Regular w) (b : Regular v)
    (hx : x ∈ w.dom) (hy : x ∈ v.dom) : DifferentiableAt ℂ (v.up ∘ w.down) (w.up x) := by
  let p := w.up x
  let f := v.up ∘ w.down
  have hp : p ∈ w.T := w.ft hx
  have eq : w.down p = x := w.left _ hx
  have hq : f p ∈ v.T := v.ft (by rw [eq]; exact hy)
  have cont : ContinuousAt f p := by
    have tend : Tendsto w.down (𝓝 p) (𝓝[v.dom] (w.down p)) :=
      tendsto_nhdsWithin_iff.mpr ⟨((w.dg _ hp).continuousAt (w.ot.mem_nhds hp)).tendsto,
        (overlap hx hy).mono fun _ h => h.2⟩
    exact Tendsto.comp (v.df _ (show w.down p ∈ v.dom from eq.symm ▸ hy)) tend
  obtain ⟨g,hg,eg,_⟩ := a
  obtain ⟨h,hh,eh,inj⟩ := b
  have proj (u) (hu : w.down u ∈ v.dom) : projPt (g u) = projPt (h (f u)) := by
    change (projPt ∘ g) u = (projPt ∘ h) (v.up (w.down u))
    rw [← eg,← eh,v.left _ hu]
  obtain ⟨i,hi⟩ : ∃ i, g p i ≠ 0 := by
    by_contra! he
    exact (hg.2.2 _ hp).1 (funext he)
  have hj := same_coord hi (proj p (by rw [eq]; exact hy))
  have dg := (hg.2.1 p hp).differentiableAt (hg.1.mem_nhds hp)
  have dh := (hh.2.1 _ hq).differentiableAt (hh.1.mem_nhds hq)
  have iv := inj _ hq
  rw [eh] at iv
  refine diff_lift cont (norm_diff dh hj) (norm_diff dg hi) (norm_immersion dh hj iv) ?_
  filter_upwards [overlap hx hy,(differentiableAt_pi.mp dg i).continuousAt.eventually_ne hi]
    with u hu gu
  exact (normalized_eq gu (proj u hu.2)).symm

lemma compatible (a : Regular w) (b : Regular v)
    (hx : x ∈ w.dom) (hy : x ∈ v.dom) : CompatibleAt x w v := by
  have d1 := (diff_transition a b hx hy).hasFDerivAt
  have e := (diff_transition b a hy hx).hasFDerivAt
  have z : (v.up ∘ w.down) (w.up x) = v.up x := congrArg v.up (w.left _ hx)
  have g : HasFDerivAt (w.up ∘ v.down) (fderiv ℂ (w.up ∘ v.down) (v.up x))
      ((v.up ∘ w.down) (w.up x)) := by rw [z]; exact e
  have id_eq : id =ᶠ[𝓝 (w.up x)] (w.up ∘ v.down) ∘ (v.up ∘ w.down) := by
    filter_upwards [overlap hx hy] with u hu
    simp only [Function.comp_apply,v.left _ hu.2,w.right _ hu.1,id]
  have inv := ((g.comp _ d1).congr_of_eventuallyEq id_eq).unique (hasFDerivAt_id _)
  refine ⟨_,d1,?_⟩
  apply Function.LeftInverse.injective (g:=fderiv ℂ (w.up ∘ v.down) (v.up x))
  intro u
  exact congrArg (fun Q : HChartSpace d →L[ℂ] HChartSpace d => Q u) inv

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

lemma complex_origin (k : ℕ) :
    ∃ c : Chain (2*k+2) (HChartSpace (k+1)), Rel univ {0} c ∧ ¬ Van univ {0} c := by
  have dim : Module.finrank ℝ (Fin (2*k+2) → ℝ) =
      Module.finrank ℝ (HChartSpace (k+1)) := by
    rw [Module.finrank_pi,Fintype.card_fin]
    unfold HChartSpace
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex]
    omega
  let e := Classical.choice (FiniteDimensional.nonempty_continuousLinearEquiv_iff_finrank_eq.mpr dim)
  obtain ⟨c,hc,nc⟩ := puncture_origin (2*k+1)
  have ne (z : Fin (2*k+2) → ℝ) (_ : z ∈ univ) (h : z ∉ ({0} : Set (Fin (2*k+2) → ℝ))) :
      e z ∉ ({0} : Set (HChartSpace (k+1))) := by
    intro f
    exact h (e.injective ((show e z = 0 from f).trans (map_zero e).symm))
  have ne' (z : HChartSpace (k+1)) (_ : z ∈ univ)
      (h : z ∉ ({0} : Set (HChartSpace (k+1)))) :
      e.symm z ∉ ({0} : Set (Fin (2*k+2) → ℝ)) := by
    intro f
    exact h (e.symm.injective ((show e.symm z = 0 from f).trans (map_zero e.symm).symm))
  have rel := hc.send_to e.continuous.continuousOn (fun _ _ => mem_univ _) ne
  refine ⟨_,rel,?_⟩
  intro v
  have g := v.send_to rel.inside e.symm.continuous.continuousOn (fun _ _ => mem_univ _) ne'
  rw [send_back e.continuous.continuousOn e.symm.continuous.continuousOn
    (fun _ _ => mem_univ _) (fun _ _ => e.symm_apply_apply _) hc.inside] at g
  exact nc g

theorem fundamental : ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (k+1) X →
    ∃ t : Chain (2*k+2) (HSpace n), ChainIn X t ∧ IsCycle t ∧
      ¬ ∃ b, ChainIn X b ∧ boundary (2*k+2) b = t := by
  intro n k X hX
  obtain ⟨z,hz,nz⟩ := complex_origin k
  exact glue_orientation (complex_atlas hX) (projective_compact hX.1) hX.2.1.nonempty
    {w : Plate X (HChartSpace (k+1)) | Regular w} (regular_cover hX)
    (fun _ hw _ hv _ h => compatible hw hv h.1 h.2) z hz nz

end LocalCap
end

end

/-! ## BertiniSmooth -/

namespace RouteEight.Bertini
noncomputable section
open scoped Classical ContDiff Topology
open Set Filter Module Metric
open OMA.S_wp_hodge_conjecture
open RouteEight.TaylorRead

open BertiniGeometry (toEucl isCompact_of_projAlg)
open Real (smoothTransition)
variable {n d j m : ℕ} {X : Set (HSpace n)}

lemma smooth_tube (sm : SmoothProj n d X) :
    ∃ (R : C(HSpace n,HSpace n)) (δ : ℝ), 0 < δ ∧ ContDiff ℝ ∞ R ∧
      (∀ x ∈ X, R x = x) ∧ ∀ x ∈ X, MapsTo R (ball x δ) X := by
  have c := isCompact_of_projAlg sm.1
  obtain ⟨p,hp⟩ := minimizes.exists (toEucl n) c sm.2.1.nonempty
  let W := {x | localFactor X d p x}
  have ow : IsOpen W := localFactor.openness X d p
  obtain ⟨b,supp,hb,bd⟩ := ow.exists_contDiff_support_eq (n:=⊤)
  have pos (x) (hx : x ∈ X) : 0 < b x := by
    have nz : x ∈ Function.support b := supp.symm ▸ (show x ∈ W from hp.localFactor sm hx)
    exact lt_of_le_of_ne (bd (mem_range_self x)).1 (Ne.symm nz)
  obtain ⟨x,hx,lo⟩ := c.exists_isMinOn sm.2.1.nonempty hb.continuous.continuousOn
  let a := b x / 3
  have pa : 0 < a := div_pos (pos _ hx) (by norm_num)
  let χ := fun y => smoothTransition (b y / a - 1)
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((hb.div_const a).sub contDiff_const)
  let r := fun y => χ y • p y
  have hr : ContDiff ℝ ∞ r := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ W
    · exact hχ.contDiffAt.smul (localFactor.analytic hy).contDiffAt
    have by0 : b y = 0 := by
      by_contra nz
      exact hy (supp ▸ (show y ∈ Function.support b from nz))
    have dead : r =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hb.continuous.continuousAt.eventually
        (gt_mem_nhds (by rwa [by0] : b y < a))] with z hz
      have q : b z / a - 1 ≤ 0 := sub_nonpos.mpr (div_le_one_of_le₀ hz.le pa.le)
      simp [r,χ,Real.smoothTransition.zero_of_nonpos q]
    exact contDiffAt_const.congr_of_eventuallyEq dead
  have above (y) (hy : y ∈ X) : 2*a < b y := by
    have h : b x ≤ b y := lo hy
    unfold a
    linarith [pos x hx]
  have same (y) (hy : 2*a < b y) : r y = p y := by
    have q : 1 ≤ b y / a - 1 := by linarith [(le_div_iff₀ pa).mpr hy.le]
    simp only [r,χ,Real.smoothTransition.one_of_one_le q,one_smul]
  obtain ⟨δ,pδ,sub⟩ := c.exists_thickening_subset_open
    (isOpen_lt (continuous_const (y:=2*a)) hb.continuous) (fun y hy => above y hy)
  refine ⟨⟨r,hr.continuous⟩,δ,pδ,hr,fun y hy => (same y (above y hy)).trans (hp.fix hy),?_⟩
  intro y hy z hz
  change r z ∈ X
  rw [same z (sub (mem_thickening_iff.mpr ⟨y,hy,hz⟩))]
  exact (hp z).1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def affine (z : Fin (j+1) → E) : Simplex j E :=
  ⟨fun a => ∑ i, a.val i • z i,continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const⟩
lemma affine_face (z : Fin (j+2) → E) (i : Fin (j+2)) (a : BarySimplex j) :
    affine z (_root_.stdSimplex.map i.succAbove a) = affine (z ∘ i.succAbove) a := by
  change (∑ l, (Finsupp.mapDomain i.succAbove (Finsupp.equivFunOnFinite.symm a.val)) l • z l) =
    ∑ l, a.val l • z (i.succAbove l)
  rw [Fin.sum_univ_succAbove _ i,Finsupp.mapDomain_of_notMem_range _ _
    (show i ∉ Set.range i.succAbove from by rintro ⟨l,h⟩; exact Fin.succAbove_ne i l h),
    zero_smul,zero_add]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finsupp.mapDomain_apply Fin.succAbove_right_injective]
  rfl

lemma affine_ball (z : Fin (j+1) → E) {x : E} {d : ℝ}
    (small : ∀ i, dist (z i) x < d) (a : BarySimplex j) :
    affine z a ∈ Metric.ball x d := by
  obtain ⟨i,_,maximal⟩ := Finset.exists_max_image Finset.univ
    (fun i => dist (z i) x) Finset.univ_nonempty
  have centre : (∑ l, a.val l • x) = x := by rw [← Finset.sum_smul,a.property.2,one_smul]
  have diff : affine z a - x = ∑ l, a.val l • (z l - x) := by
    simp only [smul_sub,Finset.sum_sub_distrib,centre]
    rfl
  rw [Metric.mem_ball,dist_eq_norm,diff]
  apply lt_of_le_of_lt (norm_sum_le _ _)
  calc
    (∑ l, ‖a.val l • (z l - x)‖) ≤ ∑ l, a.val l * dist (z i) x := by
      refine Finset.sum_le_sum fun l hl => ?_
      rw [norm_smul,Real.norm_of_nonneg (a.property.1 l),← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (maximal l hl) (a.property.1 l)
    _ = dist (z i) x := by rw [← Finset.sum_mul,a.property.2,one_mul]
    _ < d := small i
def vertices (s : Simplex m E) := fun i => s (_root_.stdSimplex.vertex i)
def flat (s : Simplex m E) := affine (vertices s)

lemma flat_face (s : Simplex (m+1) E) (i : Fin (m+2)) :
    simplexFace (flat s) i = flat (simplexFace s i) := by
  have eq : vertices (simplexFace s i) = vertices s ∘ i.succAbove := by
    funext a
    change s (_root_.stdSimplex.map i.succAbove (_root_.stdSimplex.vertex a)) = _
    rw [_root_.stdSimplex.map_vertex]
    rfl
  apply ContinuousMap.ext
  intro p
  change affine (vertices s) (_root_.stdSimplex.map i.succAbove p) = affine (vertices _) p
  rw [affine_face,eq]

def bary (z : Fin (m+1) → E) (t : Param m) : E :=
  (1 - ∑ i, t i) • z 0 + ∑ i, t i • z i.succ

lemma bary_smooth (z : Fin (m+1) → E) (r : ℕ) : ContDiff ℝ r (bary z) := by
  have h (i : Fin m) : ContDiff ℝ r (fun t : Param m => t i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).contDiff
  exact ((contDiff_const.sub (ContDiff.sum fun i _ => h i)).smul contDiff_const).add
    (ContDiff.sum fun i _ => (h i).smul contDiff_const)

lemma bary_apply (z : Fin (m+1) → E) (p : BarySimplex m) :
    bary z (fun i => p.val i.succ) = ∑ i, p.val i • z i := by
  have hx := p.property.2
  rw [Fin.sum_univ_succ] at hx
  rw [Fin.sum_univ_succ]
  simp only [bary,← hx,add_sub_cancel_right]

lemma flat_smooth (s : Simplex m E) : IsSmoothSimplex (flat s) :=
  ⟨bary (vertices s),bary_smooth _,fun p => bary_apply _ p⟩


def cylinder (R : C(E,E)) (m : ℕ) (s : Simplex m E) : WordPrism.Block m E :=
  ⟨fun u => R (u.2.val 0 • s u.1 + u.2.val 1 • flat s u.1),
    R.continuous.comp (((((continuous_apply (0 : Fin 2)).comp
      continuous_subtype_val).comp continuous_snd).smul (s.continuous.comp continuous_fst)).add
        ((((continuous_apply (1 : Fin 2)).comp continuous_subtype_val).comp continuous_snd).smul
          ((flat s).continuous.comp continuous_fst)))⟩

lemma cylinder_face (R : C(E,E)) (s : Simplex (m+1) E) (i : Fin (m+2))
    (x : BarySimplex m) (r : BarySimplex 1) :
    cylinder R (m+1) s (_root_.stdSimplex.map i.succAbove x,r) =
      cylinder R m (simplexFace s i) (x,r) := by
  have v := DFunLike.congr_fun (flat_face s i) x
  change R (r.val 0 • simplexFace s i x + r.val 1 • simplexFace (flat s) i x) = _
  rw [v]
  rfl

end
end RouteEight.Bertini

/-! ## BertiniCycle -/

namespace RouteEight.Bertini
noncomputable section
open scoped Classical ContDiff Topology
open Set Filter Module Metric
open OMA.S_wp_hodge_conjecture
open RouteEight.TaylorRead

open CapChain (chainIn_add)
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
variable {n d j k : ℕ} {X : Set (HSpace n)}
  {c : Chain j (HSpace n)} {δ : ℝ} {R : C(HSpace n,HSpace n)}

lemma cylinder_in (tube : ∀ x ∈ X, MapsTo R (ball x δ) X)
    {s : Simplex j (HSpace n)} (hs : ∀ t, s t ∈ X)
    (fine : ∀ x y, dist (s x) (s y) < δ) (z : BarySimplex j × BarySimplex 1) :
    cylinder R j s z ∈ X := by
  have small : flat s z.1 ∈ ball (s z.1) δ :=
    affine_ball _ (fun i => fine (_root_.stdSimplex.vertex i) z.1) z.1
  have p := fine z.1 z.1
  have one := z.2.property.2
  rw [Fin.sum_univ_two] at one
  exact tube _ (hs z.1) ((convex_ball (s z.1) δ)
    (show s z.1 ∈ ball (s z.1) δ from p) small (z.2.property.1 0) (z.2.property.1 1) one)

def straight (R : C(HSpace n,HSpace n)) (j : ℕ) (s : Simplex j (HSpace n)) :=
  R.comp (flat s)

lemma cylinder_start (fix : ∀ x ∈ X, R x = x)
    (s : Simplex j (HSpace n)) (hs : ∀ t, s t ∈ X) :
    WordPrism.slice (cylinder R j s) 0 = s := by
  apply ContinuousMap.ext
  intro t
  change R ((Pi.single (0:Fin 2) (1:ℝ) : Fin 2 → ℝ) 0 • s t +
    (Pi.single (0:Fin 2) (1:ℝ) : Fin 2 → ℝ) 1 • flat s t) = s t
  simp [fix _ (hs t)]

lemma cylinder_end (R : C(HSpace n,HSpace n)) (s : Simplex j (HSpace n)) :
    WordPrism.slice (cylinder R j s) 1 = straight R j s := by
  apply ContinuousMap.ext
  intro t
  change R ((Pi.single (1:Fin 2) (1:ℝ) : Fin 2 → ℝ) 0 • s t +
    (Pi.single (1:Fin 2) (1:ℝ) : Fin 2 → ℝ) 1 • flat s t) = R (flat s t)
  simp

lemma smooth_replace (sm : SmoothProj n d X) (hc : ChainIn X c) (zc : IsCycle c) :
    ∃ a : Chain j (HSpace n), ChainIn X a ∧ IsSmoothChain a ∧ IsCycle a ∧
      ∃ b, ChainIn X b ∧ boundary j b = c-a := by
  obtain ⟨R,δ,pδ,hr,fix,tube⟩ := smooth_tube sm
  obtain ⟨N,fine⟩ := eventually_diameter c pδ
  let u := (subdivision j)^[N] c
  obtain ⟨hu,zu,b,hb,eb⟩ := iterate_representative N c hc zc
  have inside (s) (hs : u s ≠ 0) :=
    cylinder_in tube (hu s hs) (fine N le_rfl s (Finsupp.mem_support_iff.mpr hs))
  let v := WordPrism.sweep (cylinder R) j u
  let a := WordPrism.push (straight R) j u
  have eq : boundary j v = u-a := WordPrism.sweep_bound
    (fun _ s => ∀ t, s t ∈ X) (cylinder R) (straight R)
    (fun _ s hs => cylinder_start fix s hs) (fun _ s _ => cylinder_end R s)
    (fun _ s _ i x r => cylinder_face R s i x r) u zu hu
  have pv : ChainIn X v := WordPrism.sweep_inside _ inside
  have rep (s) (hs : a s ≠ 0) : ∃ w, u w ≠ 0 ∧ straight R j w = s := by
    obtain ⟨w,hw,eq⟩ := Finset.mem_image.mp
      (Finsupp.mapDomain_support (f:=straight R j) (s:=u) (Finsupp.mem_support_iff.mpr hs))
    exact ⟨w,Finsupp.mem_support_iff.mp hw,eq⟩
  refine ⟨a,?_,?_,WordPrism.moved_cycle zu eq,b+v,chainIn_add hb pv,?_⟩
  · intro s hs t
    obtain ⟨w,hw,rfl⟩ := rep s hs
    rw [← cylinder_end]
    exact inside w hw (t,_root_.stdSimplex.vertex 1)
  · intro s hs
    obtain ⟨w,_,rfl⟩ := rep s hs
    obtain ⟨g,hg,e⟩ := flat_smooth w
    refine ⟨R ∘ g,fun m => (contDiff_infty.mp hr m).comp (hg m),?_⟩
    intro t
    exact congrArg R (e t)
  rw [map_add,eb,eq]
  change c-u+(u-a) = c-a
  abel

theorem smooth_fundamental (sm : SmoothProj n d X) (pos : 0 < d) (deg : j = 2*d) :
    ∃ t : Chain j (HSpace n), ChainIn X t ∧ IsSmoothChain t ∧ IsCycle t ∧
      ¬ ∃ b, ChainIn X b ∧ boundary j b = t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have e : j = 2*k+2 := by omega
  clear deg
  subst j
  obtain ⟨c,hc,zc,no⟩ := LocalCap.fundamental n k X sm
  obtain ⟨a,ha,sa,za,b,hb,eb⟩ := smooth_replace sm hc zc
  refine ⟨a,ha,sa,za,?_⟩
  rintro ⟨w,hw,ew⟩
  exact no ⟨b+w,chainIn_add hb hw,by rw [map_add,eb,ew,sub_add_cancel]⟩

end
end RouteEight.Bertini

/-! ## BertiniCutAll -/

namespace RouteEight.LevelSet
noncomputable section
open scoped Classical
open Set Filter Topology Module
open RouteEight.Nets (Thin thin_space local_lower)
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {x : E} {f : E → F} {S : Set E} {j : ℕ}

omit [FiniteDimensional ℝ E] in
theorem inverse (A : E →L[ℝ] F) (inj : Function.Injective A) :
    ∃ L : F →L[ℝ] E, ∀ v, L (A v) = v := by
  obtain ⟨B,inv⟩ := A.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr inj)
  exact ⟨B.toContinuousLinearMap,fun v => LinearMap.congr_fun inv v⟩

abbrev nullspace (A : E →L[ℝ] F) := A.toLinearMap.ker

omit [FiniteDimensional ℝ F] in
theorem augment (A : E →L[ℝ] F) :
    ∃ P : E →L[ℝ] nullspace A, Function.Injective (A.prod P) := by
  obtain ⟨P,inv⟩ := inverse (nullspace A).subtypeL Subtype.val_injective
  refine ⟨P,(injective_iff_map_eq_zero _).mpr ?_⟩
  intro v eq
  have z : v ∈ nullspace A := congrArg Prod.fst eq
  have pz : P v = 0 := congrArg Prod.snd eq
  have nz : (⟨v,z⟩ : nullspace A) = 0 := (inv ⟨v,z⟩).symm.trans pz
  exact congrArg Subtype.val nz

/-- A pointwise rank bound gives the covering bound around that point.
No constant-rank assumption is used on other points. -/
theorem local_level (diff : ContDiffAt ℝ 1 f x)
    (rank : finrank ℝ (nullspace (fderiv ℝ f x)) ≤ j) :
    ∃ V ∈ 𝓝 x, Thin j (V ∩ {y | f y = 0}) := by
  let A := fderiv ℝ f x
  obtain ⟨P,hP⟩ := augment A
  obtain ⟨L,inv⟩ := inverse (A.prod P) hP
  let g := fun y => L (f y,P y)
  have sm : ContDiffAt ℝ 1 g x := L.contDiff.contDiffAt.comp x
    (diff.prodMk P.contDiff.contDiffAt)
  have der : HasFDerivAt g (L.comp (A.prod P)) x :=
    L.hasFDerivAt.comp x ((diff.differentiableAt one_ne_zero).hasFDerivAt.prodMk P.hasFDerivAt)
  have inj : Function.Injective (fderiv ℝ g x) := by
    rw [der.fderiv]
    intro u v h
    exact (inv u).symm.trans (h.trans (inv v))
  obtain ⟨V,hV,c,pc,bd⟩ := local_lower sm inj
  let H : nullspace A → E := fun y => L (0,y)
  have t : Thin j (H '' univ) := ((thin_space _).increase rank).smooth (𝕂:=ℝ)
    (fun _ _ => L.contDiff.contDiffAt.comp _ (contDiffAt_const.prodMk contDiffAt_id))
  have y : Thin j (g '' (V ∩ {u | f u = 0})) := by
    apply t.mono
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨P u,mem_univ _,by simp [g,H,show f u = 0 from hu.2]⟩
  refine ⟨V,hV,?_⟩
  simpa only [image_id] using y.transport (g:=id) pc (fun u hu v hv => bd u hu.1 v hv.1)

end
end RouteEight.LevelSet


namespace RouteEight.Bertini
noncomputable section
open scoped Classical ContDiff Topology
open Set Filter Module Metric
open OMA.S_wp_hodge_conjecture
open RouteEight.TaylorRead

variable {n d k m : ℕ} {X : Set (HSpace n)}
    {U : Set (HChartSpace d)} {g : HChartSpace d → HChartSpace (n+1)}
    {u : HChartSpace d}

abbrev Row (m : ℕ) := HChartSpace m →L[ℂ] ℂ

lemma row_rank (m : ℕ) : finrank ℝ (Row m) = 2*m := by
  let e : (HChartSpace m →ₗ[ℂ] ℂ) ≃ₗ[ℂ] Row m := LinearMap.toContinuousLinearMap
  rw [← finrank_mul_finrank ℝ ℂ (Row m),Complex.finrank_real_complex,← e.finrank_eq]
  simp [HChartSpace]

lemma radial (z : HChartSpace (n+1)) (nz : z ≠ 0) (a : ℂ) :
    fderiv ℝ projPt z (a • z) = 0 := by
  let s : ℝ → ℂ := fun t => 1 + t • a
  have h : HasDerivAt s a 0 := by
    have h' := ((hasDerivAt_id (0:ℝ)).smul_const a).const_add 1
    rw [one_smul] at h'
    exact h'
  have e : s 0 = 1 := by simp [s]
  have dz : DifferentiableAt ℝ (projPt (n:=n)) (s 0 • z) := by
    rw [e,one_smul]
    exact (projective_analytic nz).differentiableAt
  have same : (fun _ : ℝ => projPt z) =ᶠ[𝓝 0] projPt ∘ (fun t => s t • z) := by
    filter_upwards [h.continuousAt.eventually_ne (e.trans_ne one_ne_zero)] with t ht
    exact (BertiniGeometry.projPt_smul ht z).symm
  have der := (dz.hasFDerivAt.comp_hasDerivAt (0:ℝ) (h.smul_const z)).congr_of_eventuallyEq same
  have t := der.unique (hasDerivAt_const _ _)
  rwa [e,one_smul] at t

def coneMap (g : HChartSpace d → HChartSpace (n+1)) (u : HChartSpace d) :
    ℂ × HChartSpace d →L[ℂ] HChartSpace (n+1) :=
  ((ContinuousLinearMap.id ℂ ℂ).smulRight (g u)).coprod (fderiv ℂ g u)

theorem cone_immersion (dg : DifferentiableAt ℂ g u) (nz : g u ≠ 0)
    (inj : Function.Injective (fderiv ℝ (projPt ∘ g) u)) :
    Function.Injective (coneMap g u) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨a,v⟩ eq
  change a • g u + fderiv ℂ g u v = 0 at eq
  have e := (((projective_analytic nz).differentiableAt.hasFDerivAt).comp u
    (dg.hasFDerivAt.restrictScalars ℝ)).fderiv
  rw [e] at inj
  have zero : v = 0 := by
    apply inj
    rw [map_zero]
    change fderiv ℝ projPt (g u) (fderiv ℂ g u v) = 0
    rw [eq_neg_of_add_eq_zero_right eq,map_neg,radial _ nz,neg_zero]
  subst v
  rw [map_zero,add_zero] at eq
  have az := (smul_eq_zero.mp eq).resolve_right nz
  rw [az]
  rfl

def jet (g : HChartSpace d → HChartSpace (n+1))
    (p : HChartSpace d × Row (n+1)) : ℂ × Row d :=
  (p.2 (g p.1),p.2.comp (fderiv ℂ g p.1))

lemma jet_regular (hg : HolLiftInto X U g) (hu : u ∈ U) (L : Row (n+1)) :
    ContDiffAt ℝ 1 (jet g) (u,L) := by
  have h := hol_analytic hg.1 hg.2.1 u hu
  have dh : ContDiffAt ℂ 1 g u := h.contDiffAt
  have dD : ContDiffAt ℂ 1 (fderiv ℂ g) u := h.fderiv.contDiffAt
  have a : ContDiffAt ℂ 1 (jet g) (u,L) :=
    (contDiffAt_snd.clm_apply (dh.comp (u,L) contDiffAt_fst)).prodMk
      (contDiffAt_snd.clm_comp (dD.comp (u,L) contDiffAt_fst))
  exact a.restrict_scalars ℝ

end
end RouteEight.Bertini


namespace RouteEight.Bertini
noncomputable section
open scoped Classical ContDiff Topology
open Set Filter Module Metric
open OMA.S_wp_hodge_conjecture
open RouteEight.TaylorRead

variable {n d k m : ℕ} {X : Set (HSpace n)}
    {U : Set (HChartSpace d)} {g : HChartSpace d → HChartSpace (n+1)}
    {u : HChartSpace d}

open RouteEight.Nets RouteEight.LevelSet

def vertical (g : HChartSpace d → HChartSpace (n+1)) (u : HChartSpace d) :
    Row (n+1) →L[ℂ] ℂ × Row d :=
  (ContinuousLinearMap.apply ℂ ℂ (g u)).prod
    ((ContinuousLinearMap.compL ℂ (HChartSpace d) (HChartSpace (n+1)) ℂ).flip (fderiv ℂ g u))

lemma jet_vertical (hg : HolLiftInto X U g) (hu : u ∈ U) (L P : Row (n+1)) :
    fderiv ℝ (jet g) (u,L) (0,P) = vertical g u P := by
  let f : Row (n+1) → HChartSpace d × Row (n+1) := fun v => (u,v)
  have df : HasFDerivAt f (ContinuousLinearMap.inr ℝ _ _) L :=
    (hasFDerivAt_const u L).prodMk (hasFDerivAt_id L)
  have d : HasFDerivAt (jet g ∘ f) ((vertical g u).restrictScalars ℝ) L :=
    (vertical g u).hasFDerivAt.restrictScalars ℝ
  have eq := (((jet_regular hg hu L).differentiableAt one_ne_zero).hasFDerivAt.comp L df).unique d
  exact DFunLike.congr_fun eq P

lemma jet_onto (hg : HolLiftInto X U g) (hu : u ∈ U)
    (inj : Function.Injective (fderiv ℝ (projPt ∘ g) u)) (L : Row (n+1)) :
    Function.Surjective (fderiv ℝ (jet g) (u,L)) := by
  have h := cone_immersion (hg.2.1.differentiableAt (hg.1.mem_nhds hu)) (hg.2.2 u hu).1 inj
  obtain ⟨B,e⟩ := (coneMap g u).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  rintro ⟨c,Q⟩
  let R := ((ContinuousLinearMap.id ℂ ℂ).smulRight c).coprod Q
  let P : Row (n+1) := R.comp B.toContinuousLinearMap
  have id (a : ℂ) (v : HChartSpace d) :
      P (a • g u + fderiv ℂ g u v) = a • c + Q v :=
    congrArg R (LinearMap.congr_fun e (a,v))
  refine ⟨(0,P),?_⟩
  rw [jet_vertical hg hu]
  apply Prod.ext
  · change P (g u) = c
    simpa using id 1 0
  apply ContinuousLinearMap.ext
  intro v
  change P (fderiv ℂ g u v) = Q v
  simpa using id 0 v

def criticalPairs (U : Set (HChartSpace d)) (g : HChartSpace d → HChartSpace (n+1)) :=
  {z : HChartSpace d × Row (n+1) | z.1 ∈ U ∧ jet g z = 0}

theorem critical_thin (hg : HolLiftInto X U g)
    (inj : ∀ u ∈ U, Function.Injective (fderiv ℝ (projPt ∘ g) u)) :
    Thin (2*n) (Prod.snd '' criticalPairs U g) := by
  have h : Thin (2*n) (criticalPairs U g) := by
    apply thin_local
    rintro ⟨u,L⟩ ⟨hu,eq⟩
    have D := (fderiv ℝ (jet g) (u,L)).toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (jet_onto hg hu (inj u hu) L),finrank_top,
      finrank_prod,finrank_prod,Complex.finrank_real_complex,row_rank,row_rank] at D
    have e : finrank ℝ (HChartSpace d) = 2*d := by
      simp [HChartSpace,finrank_pi_fintype,mul_comm]
    rw [e] at D
    have le : finrank ℝ (nullspace (fderiv ℝ (jet g) (u,L))) ≤ 2*n := by
      unfold nullspace
      omega
    obtain ⟨V,hV,t⟩ := local_level (jet_regular hg hu L) le
    exact ⟨V,hV,t.mono fun z hz => ⟨hz.2,hz.1.2⟩⟩
  exact h.smooth (𝕂:=ℝ) (fun _ _ => contDiffAt_snd)

end
end RouteEight.Bertini


namespace RouteEight.Bertini
noncomputable section
open scoped Classical ContDiff Topology
open Set Filter Module Metric
open OMA.S_wp_hodge_conjecture
open RouteEight.TaylorRead

variable {n d k m : ℕ} {X : Set (HSpace n)}
    {U : Set (HChartSpace d)} {g : HChartSpace d → HChartSpace (n+1)}
    {u : HChartSpace d}

open RouteEight.Nets
open BertiniGeometry (isCompact_of_projAlg)

def transverse (X : Set (HSpace n)) (d : ℕ) (L : Row (n+1)) : Prop :=
  ∀ x ∈ X, ∃ (U : Set (HChartSpace d)) (V : Set (HSpace n))
      (g : HChartSpace d → HChartSpace (n+1)) (h : HSpace n → HChartSpace d),
    HolLiftInto X U g ∧ IsOpen V ∧ x ∈ V ∧ (projPt ∘ g) '' U = X ∩ V ∧
    ContinuousOn h (X ∩ V) ∧ (∀ u ∈ U, h (projPt (g u)) = u) ∧
    (∀ u ∈ U, Function.Injective (fderiv ℝ (projPt ∘ g) u)) ∧
    (∀ u ∈ U, L (g u) = 0 → L.comp (fderiv ℂ g u) ≠ 0)

theorem good_row (sm : SmoothProj n d X) : ∃ L : Row (n+1), transverse X d L := by
  choose U V g h hol op mem im cont inv inj using fun x : X => sm.2.2 x x.property
  have cov : X ⊆ ⋃ i, V i := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem _⟩
  obtain ⟨T,t⟩ := (isCompact_of_projAlg sm.1).elim_finite_subcover V op cov
  let bad : T → Set (Row (n+1)) := fun i => Prod.snd '' criticalPairs (U i.val) (g i.val)
  have thin : Thin (2*n) (⋃ i, bad i) :=
    thin_union bad (fun i => critical_thin (hol _) (inj _))
  have dense := dense_compl_of_dimH_lt_finrank
    (thin.dim.trans_lt (Nat.cast_lt.mpr (show 2*n < finrank ℝ (Row (n+1)) by
      rw [row_rank]
      omega)))
  obtain ⟨L,off⟩ := dense.nonempty
  refine ⟨L,?_⟩
  intro x hx
  obtain ⟨i,hi,xi⟩ := mem_iUnion₂.mp (t hx)
  refine ⟨U i,V i,g i,h i,hol i,op i,xi,im i,cont i,inv i,inj i,?_⟩
  intro u hu vanish zero
  exact off (mem_iUnion.mpr ⟨⟨i,hi⟩,(u,L),⟨hu,Prod.ext vanish zero⟩,rfl⟩)

def coefficients {r : ℕ} (L : Row r) (i : Fin r) := L (Pi.single i 1)

lemma coefficients_eval {r : ℕ} (L : Row r) (z : HChartSpace r) :
    (∑ i, coefficients L i * z i) = L z := by
  have e : ∑ i, z i • (Pi.single i 1 : HChartSpace r) = z := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ h
      simp [Pi.single_eq_of_ne (Ne.symm h)]
    exact fun h => (h (Finset.mem_univ _)).elim
  calc
    _ = L (∑ i, z i • (Pi.single i 1 : HChartSpace r)) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul,smul_eq_mul,mul_comm]
      rfl
    _ = _ := congrArg L e

end
end RouteEight.Bertini


namespace RouteEight.Bertini
noncomputable section
open scoped Classical ContDiff Topology
open Set Filter Module Metric
open OMA.S_wp_hodge_conjecture
open RouteEight.TaylorRead

variable {d : ℕ} {f : HChartSpace (d+1) → ℂ} {u : HChartSpace (d+1)}
    {U : Set (HChartSpace (d+1))}

lemma complete_coordinate {A : Row (d+1)} (nz : A ≠ 0) :
    ∃ (P : HChartSpace (d+1) →L[ℂ] HChartSpace d)
      (e : HChartSpace (d+1) ≃L[ℂ] ℂ × HChartSpace d),
      (e : HChartSpace (d+1) →L[ℂ] ℂ × HChartSpace d) = A.prod P := by
  let K := A.toLinearMap.ker
  have surj : Function.Surjective A.toLinearMap := by
    obtain ⟨v,hv⟩ := DFunLike.ne_iff.mp nz
    change A v ≠ 0 at hv
    intro z
    refine ⟨(z / A v) • v,?_⟩
    change A _ = _
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hv]
  have dim : finrank ℂ K = finrank ℂ (HChartSpace d) := by
    have h := A.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr surj,finrank_top,finrank_self] at h
    simp only [HChartSpace,finrank_fin_fun] at h ⊢
    unfold K
    omega
  let B : K ≃L[ℂ] HChartSpace d := ContinuousLinearEquiv.ofFinrankEq dim
  obtain ⟨D,hD⟩ := K.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let P := (B : K →L[ℂ] HChartSpace d).comp D.toContinuousLinearMap
  have inj : Function.Injective (A.prod P).toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have z : v ∈ K := congrArg Prod.fst hv
    have p : P v = 0 := congrArg Prod.snd hv
    have eq : D v = ⟨v,z⟩ := LinearMap.congr_fun hD ⟨v,z⟩
    change B (D v) = 0 at p
    rw [eq] at p
    exact congrArg Subtype.val (B.injective (p.trans (map_zero B).symm))
  have same : finrank ℂ (HChartSpace (d+1)) = finrank ℂ (ℂ × HChartSpace d) := by
    rw [finrank_prod,finrank_self]
    simp [HChartSpace,add_comm]
  exact ⟨P,((A.prod P).toLinearMap.linearEquivOfInjective inj same).toContinuousLinearEquiv,rfl⟩

theorem implicit_patch (ou : IsOpen U) (hu : u ∈ U)
    (hf : ContDiffAt ℂ 1 f u) (nz : fderiv ℂ f u ≠ 0) :
    ∃ (P : HChartSpace (d+1) →L[ℂ] HChartSpace d)
      (a : HChartSpace d → HChartSpace (d+1)) (W : Set (HChartSpace (d+1)))
      (T : Set (HChartSpace d)), IsOpen W ∧ W ⊆ U ∧ u ∈ W ∧ IsOpen T ∧
      DifferentiableOn ℂ a T ∧ (∀ v ∈ T, P (a v) = v) ∧
      a '' T = {x ∈ W | f x = 0} := by
  obtain ⟨P,e,id⟩ := complete_coordinate nz
  let F := fun x => (f x,P x)
  have cf : ContDiffAt ℂ 1 F u := hf.prodMk P.contDiff.contDiffAt
  have df : HasFDerivAt F (e : HChartSpace (d+1) →L[ℂ] ℂ × HChartSpace d) u := by
    rw [id]
    exact (hf.differentiableAt one_ne_zero).hasFDerivAt.prodMk P.hasFDerivAt
  let H := cf.toOpenPartialHomeomorph F df one_ne_zero
  have hs : u ∈ H.source := cf.mem_toOpenPartialHomeomorph_source df one_ne_zero
  have ht : F u ∈ H.target := cf.image_mem_toOpenPartialHomeomorph_target df one_ne_zero
  have dh : ContDiffAt ℂ 1 H.symm (F u) := cf.to_localInverse df one_ne_zero
  have back : H.symm (F u) = u := H.left_inv hs
  obtain ⟨B,sub,ob,fb⟩ := _root_.mem_nhds_iff.mp
    (show {y | y ∈ H.target ∧ H.symm y ∈ U ∧ ContDiffAt ℂ 1 H.symm y} ∈ 𝓝 (F u) from
      by
        filter_upwards [H.open_target.mem_nhds ht,
          dh.continuousAt.preimage_mem_nhds (ou.mem_nhds (show H.symm (F u) ∈ U by rwa [back])),
          dh.eventually (by simp)] with y hy hy' dy
        exact ⟨hy,hy',dy⟩)
  let W := (H.source ∩ H ⁻¹' B) ∩ U
  let i : HChartSpace d → ℂ × HChartSpace d := fun v => (0,v)
  let T := i ⁻¹' B
  let a := H.symm ∘ i
  have ow : IsOpen W :=
    (H.continuousOn.isOpen_inter_preimage H.open_source ob).inter ou
  have pair (v) (hv : v ∈ T) : F (a v) = i v := H.right_inv (sub hv).1
  refine ⟨P,a,W,T,ow,inter_subset_right,⟨⟨hs,fb⟩,hu⟩,
    ob.preimage (continuous_const.prodMk continuous_id),?_,fun v hv => congrArg Prod.snd (pair v hv),?_⟩
  · intro v hv
    exact (((sub hv).2.2.differentiableAt one_ne_zero).comp v
      (show DifferentiableAt ℂ i v by unfold i; fun_prop)).differentiableWithinAt
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    have p := pair v hv
    refine ⟨⟨⟨H.map_target (sub hv).1,?_⟩,(sub hv).2.1⟩,congrArg Prod.fst p⟩
    change F (a v) ∈ B
    rw [p]
    exact hv
  rintro ⟨⟨⟨sx,hx⟩,_⟩,ex⟩
  have q : i (P x) = F x := Prod.ext ex.symm rfl
  refine ⟨P x,?_,?_⟩
  · change i (P x) ∈ B
    rw [q]
    exact hx
  change H.symm (i (P x)) = x
  rw [q]
  exact H.left_inv sx

end
end RouteEight.Bertini


namespace RouteEight.Bertini
noncomputable section
open scoped Classical ContDiff Topology
open Set Filter Module Metric
open OMA.S_wp_hodge_conjecture
open RouteEight.TaylorRead

variable {n d k m : ℕ} {X : Set (HSpace n)}
    {U : Set (HChartSpace d)} {g : HChartSpace d → HChartSpace (n+1)}
    {u : HChartSpace d}

open MvPolynomial (eval IsHomogeneous isHomogeneous_C isHomogeneous_X)
open RouteEight.Morse
open BertiniGeometry (isCompact_of_projAlg)

def equation (L : Row (n+1)) : MvPolynomial (Fin (n+1)) ℂ :=
  ∑ i, MvPolynomial.C (coefficients L i) * MvPolynomial.X i

lemma eq_hom (L : Row (n+1)) : (equation L).IsHomogeneous 1 := by
  refine IsHomogeneous.sum _ _ 1 (fun i _ => ?_)
  exact (isHomogeneous_C _ _).mul (isHomogeneous_X ℂ _)

lemma eq_eval (L : Row (n+1)) (z : HChartSpace (n+1)) : eval z (equation L) = L z := by
  simp only [equation,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,coefficients_eval]

def cut (X : Set (HSpace n)) (L : Row (n+1)) := divisor X (equation L)

lemma cut_sub (X : Set (HSpace n)) (L : Row (n+1)) : cut X L ⊆ X := divisor_sub _ _

lemma cut_alg (h : ProjAlg n X) (L : Row (n+1)) : ProjAlg n (cut X L) :=
  divisor_alg h (eq_hom L)

lemma cut_pt (h : ProjAlg n X) (L : Row (n+1)) {z : HChartSpace (n+1)} (nz : z ≠ 0) :
    projPt z ∈ cut X L ↔ projPt z ∈ X ∧ L z = 0 := by
  rw [cut,divisor_proj h (eq_hom L) nz,eq_eval]

lemma cut_eq (X : Set (HSpace n)) (L : Row (n+1)) :
    cut X L = {x ∈ X | ∃ z : HChartSpace (n+1), z ≠ 0 ∧ projPt z = x ∧
      (∑ i, coefficients L i * z i) = 0} := by
  simp only [cut,divisor,eq_eval,coefficients_eval]

theorem cut_connected (sm : SmoothProj n d X) (hi : 1 < d) (L : Row (n+1)) :
    IsConnected (cut X L) :=
  (section_squeeze sm (eq_hom L) one_pos hi).connected sm.2.1
    (cut_sub X L) (isCompact_of_projAlg (cut_alg sm.1 L))

end
end RouteEight.Bertini


namespace RouteEight.Bertini
noncomputable section
open scoped Classical ContDiff Topology
open Set Filter Module Metric
open OMA.S_wp_hodge_conjecture
open RouteEight.TaylorRead

variable {n d k m : ℕ} {X : Set (HSpace n)}
    {U : Set (HChartSpace d)} {g : HChartSpace d → HChartSpace (n+1)}
    {u : HChartSpace d}

lemma slice_rank {T : Set (HChartSpace k)} {a : HChartSpace k → HChartSpace d}
    (P : HChartSpace d →L[ℂ] HChartSpace k) (op : IsOpen T) (da : DifferentiableOn ℂ a T)
    (e : ∀ v ∈ T, P (a v) = v) {v} (hv : v ∈ T) :
    Function.Injective (fderiv ℝ a v) := by
  have d := (da.differentiableAt (op.mem_nhds hv)).restrictScalars ℝ
  have same : id =ᶠ[𝓝 v] P ∘ a :=
    (op.eventually_mem hv).mono fun _ hw => (e _ hw).symm
  have left := ((((P.restrictScalars ℝ).hasFDerivAt).comp v d.hasFDerivAt).congr_of_eventuallyEq
    same).unique (hasFDerivAt_id v)
  have inv (x) : P (fderiv ℝ a v x) = x := DFunLike.congr_fun left x
  exact Function.LeftInverse.injective (g:=P) inv

set_option maxHeartbeats 1200000 in
theorem smooth_cut (sm : SmoothProj n (d+1) X) (pos : 0 < d)
    {L : Row (n+1)} (good : transverse X (d+1) L) :
    SmoothProj n d (cut X L) := by
  refine ⟨cut_alg sm.1 L,cut_connected sm (by omega) L,?_⟩
  intro x hx
  obtain ⟨U,V,g,h,hol,op,xv,im,c,inv,inj,reg⟩ := good x (cut_sub X L hx)
  obtain ⟨u,hu,ex⟩ := (show x ∈ (projPt ∘ g) '' U by rw [im]; exact ⟨hx.1,xv⟩)
  change projPt (g u) = x at ex
  have z : L (g u) = 0 := ((cut_pt sm.1 L (hol.2.2 u hu).1).mp (ex.symm ▸ hx)).2
  have dg := hol_analytic hol.1 hol.2.1 u hu
  have a1 : ContDiffAt ℂ 1 (L ∘ g) u := L.contDiff.contDiffAt.comp u dg.contDiffAt
  have nz : fderiv ℂ (L ∘ g) u ≠ 0 := by
    rw [(L.hasFDerivAt.comp u dg.differentiableAt.hasFDerivAt).fderiv]
    exact reg u hu z
  obtain ⟨P,a,W,T,ow,wu,uw,ot,da,ea,img⟩ := implicit_patch hol.1 hu a1 nz
  obtain ⟨O,oo,vo⟩ := continuousOn_iff'.mp c W ow
  have inc (v) (hv : v ∈ T) : a v ∈ W ∧ L (g (a v)) = 0 := by
    have h := mem_image_of_mem a hv
    rwa [img] at h
  have map (v) (hv : v ∈ T) : a v ∈ U := wu (inc v hv).1
  have hit (v) (hv : v ∈ T) : projPt (g (a v)) ∈ cut X L :=
    (cut_pt sm.1 L (hol.2.2 _ (map v hv)).1).mpr
      ⟨(hol.2.2 _ (map v hv)).2,(inc v hv).2⟩
  have range (v) (hv : v ∈ U) : projPt (g v) ∈ X ∩ V :=
    im ▸ mem_image_of_mem (projPt ∘ g) hv
  have visible (v) (hv : v ∈ W) : projPt (g v) ∈ O := by
    have h' : projPt (g v) ∈ h ⁻¹' W ∩ (X ∩ V) :=
      ⟨show h (projPt (g v)) ∈ W by rw [inv _ (wu hv)]; exact hv,range _ (wu hv)⟩
    rw [vo] at h'
    exact h'.1
  refine ⟨T,V ∩ O,g ∘ a,P ∘ h,
    ⟨ot,hol.2.1.comp da (fun _ hv => map _ hv),
      fun v hv => ⟨(hol.2.2 _ (map v hv)).1,hit v hv⟩⟩,
    op.inter oo,⟨xv,ex ▸ visible u uw⟩,?_,?_,?_,?_⟩
  · ext y
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨hit v hv,(range _ (map v hv)).2,visible _ (inc v hv).1⟩
    rintro ⟨hy,yv,yo⟩
    have hxy : y ∈ X ∩ V := ⟨hy.1,yv⟩
    have hw : h y ∈ W :=
      (show y ∈ h ⁻¹' W ∩ (X ∩ V) by rw [vo]; exact ⟨yo,hxy⟩).1
    have ey : projPt (g (h y)) = y := by
      obtain ⟨w,hw,wye⟩ := (show y ∈ (projPt ∘ g) '' U from im.symm ▸ hxy)
      change projPt (g w) = y at wye
      rw [← wye,inv _ hw]
    have yz := ((cut_pt sm.1 L (hol.2.2 _ (wu hw)).1).mp (ey.symm ▸ hy)).2
    obtain ⟨v,hv,av⟩ := (show h y ∈ a '' T by rw [img]; exact ⟨hw,yz⟩)
    refine ⟨v,hv,?_⟩
    change projPt (g (a v)) = y
    rw [av,ey]
  · exact P.continuous.comp_continuousOn (c.mono fun _ h => ⟨h.1.1,h.2.1⟩)
  · intro v hv
    change P (h (projPt (g (a v)))) = v
    rw [inv _ (map v hv),ea _ hv]
  intro v hv
  change Function.Injective (fderiv ℝ ((projPt ∘ g) ∘ a) v)
  have df : DifferentiableAt ℝ (projPt ∘ g) (a v) :=
    (chart_analytic hol _ (map v hv)).differentiableAt
  rw [fderiv_comp _ df ((da.differentiableAt (ot.mem_nhds hv)).restrictScalars ℝ)]
  exact (inj _ (map v hv)).comp (slice_rank P ot da ea hv)

theorem one_cut (sm : SmoothProj n (d+1) X) (pos : 0 < d) :
    ∃ L : Row (n+1), SmoothProj n d (cut X L) := by
  obtain ⟨L,t⟩ := good_row sm
  exact ⟨L,smooth_cut sm pos t⟩

end
end RouteEight.Bertini

/-! ## StringData -/

namespace RouteEight.Strings
noncomputable section
open scoped Classical BigOperators

variable {d k i r b a : ℕ} {V : Type} [AddCommGroup V] [Module ℚ V]

lemma retraction (A : Submodule ℚ V) :
    ∃ p : V →ₗ[ℚ] A, ∀ x : A, p (x : V)=x := by
  obtain ⟨p,hp⟩ := A.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr A.subtype_injective)
  exact ⟨p,fun x => DFunLike.congr_fun hp x⟩

def ret (A : Submodule ℚ V) : V →ₗ[ℚ] A := Classical.choose (retraction A)

lemma ret_val (A : Submodule ℚ V) {x : V} (hx : x ∈ A) :
    (ret A x : V) = x :=
  congrArg Subtype.val (Classical.choose_spec (retraction A) ⟨x,hx⟩)

end
end RouteEight.Strings

/-! ## IntegralStokes -/

/-!
Stokes and tangency from @William7743's proof of R3.H2.R1.H2.
Charts and simplex coordinates adapted from @tharunekam. Projector identities
adapted from @AnilAlapati and @matthewalbert-tech.
https://github.com/William7743/open-math-agents/blob/013063e58e9bf4e17e662a02f3453ebe5f044e76/proofs/wp-hodge-conjecture.R3.H2.R1.H2.lean
https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean
-/
namespace VerifiedStokes

/- Selected simplex integration lemmas from the official H4 file at blob
   3d8ea40d9e1b26d6e64c9f185e50efd88f1e6405. -/
namespace W863SimplexInterior

open OMA.S_wp_hodge_conjecture
open Filter
open scoped Topology BigOperators

abbrev affine {j : ℕ} (t : BarySimplex j) : Param j := fun i => t.val i.succ

theorem affine_mem {j : ℕ} (t : BarySimplex j) :
    affine t ∈ OMA.S_wp_hodge_conjecture.stdSimplex j := by
  refine ⟨fun i => t.property.1 i.succ, ?_⟩
  have total := t.property.2
  rw [Fin.sum_univ_succ] at total
  change (∑ i : Fin j, t.val i.succ) ≤ 1
  linarith [t.property.1 0]

/-- Restore the omitted zeroth barycentric coordinate as one minus the other
coordinates' sum. This also applies to the zero-dimensional simplex. -/
noncomputable def bary {j : ℕ} (u : Param j)
    (hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex j) : BarySimplex j :=
  ⟨Fin.cons (1 - ∑ i, u i) u, fun i => Fin.cases (sub_nonneg.mpr hu.2)
    (fun i => hu.1 i) i, by
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      exact sub_add_cancel _ _⟩

theorem affine_bary {j : ℕ} (u : Param j) (hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex j) :
    affine (bary u hu) = u := by
  funext i
  change Fin.cons (α := fun _ : Fin (j+1) => ℝ) (1 - ∑ b, u b) u i.succ = u i
  exact Fin.cons_succ (α := fun _ : Fin (j+1) => ℝ) (1 - ∑ b, u b) u i

theorem bary_affine {j : ℕ} (t : BarySimplex j) : bary (affine t) (affine_mem t) = t := by
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun b => ?_) i
  · change 1 - (∑ b : Fin j, t.val b.succ) = t.val 0
    have total := t.property.2
    rw [Fin.sum_univ_succ] at total
    linarith
  · exact congrFun (affine_bary (affine t) (affine_mem t)) b

theorem extensions_eqOn {j : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex j E)
    (g h : Param j → E) (hg : ∀ t, g (affine t) = s t) (hh : ∀ t, h (affine t) = s t) :
    Set.EqOn g h (OMA.S_wp_hodge_conjecture.stdSimplex j) := by
  intro u hu
  simpa only [affine_bary] using (hg (bary u hu)).trans (hh (bary u hu)).symm

theorem extensions_germ {j : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex j E)
    (g h : Param j → E) (hg : ∀ t, g (affine t) = s t) (hh : ∀ t, h (affine t) = s t)
    {u : Param j} (hu : u ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex j)) :
    g =ᶠ[𝓝 u] h :=
  Filter.mem_of_superset (isOpen_interior.mem_nhds hu)
    (fun _ hv => extensions_eqOn s g h hg hh (interior_subset hv))

theorem extension_derivative {j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Simplex j E) (hs : IsSmoothSimplex s) (g : Param j → E)
    (hg : ∀ t, g (affine t) = s t) {u : Param j}
    (hu : u ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex j)) :
    simplexExtension s u = g u ∧ fderiv ℝ (simplexExtension s) u = fderiv ℝ g u := by
  have pick (t : BarySimplex j) : simplexExtension s (affine t) = s t := by
    rw [simplexExtension, dif_pos hs]
    exact hs.choose_spec.2 t
  exact ⟨extensions_eqOn s _ _ pick hg (interior_subset hu),
    (extensions_germ s _ _ pick hg hu).fderiv_eq⟩

end W863SimplexInterior

-- W863SimplexSlice
/- Slice the registered affine simplex along an arbitrary coordinate. This uses
the volume-preserving finite product splitting and ordinary Bochner Fubini;
the equality is in Lebesgue measure, with no factorial or Jacobian factor. -/

namespace W863SimplexSlice

open MeasureTheory Set
open OMA.S_wp_hodge_conjecture (Param)
open scoped BigOperators

noncomputable def height {n : ℕ} (u : Param n) : ℝ := 1 - ∑ j, u j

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

theorem height_nonneg {n : ℕ} {u : Param n} (hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n) : 0 ≤ height u :=
  sub_nonneg.mpr hu.2

theorem insert_mem_iff {n : ℕ} (i : Fin (n + 1)) (t : ℝ) (u : Param n) :
    i.insertNth t u ∈ OMA.S_wp_hodge_conjecture.stdSimplex (n + 1) ↔ u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n ∧ t ∈ Icc 0 (height u) := by
  let w : Param (n+1) := Fin.insertNth (α := fun _ : Fin (n+1) => ℝ) i t u
  change ((∀ r, 0 ≤ w r) ∧ (∑ r, w r) ≤ 1) ↔
    ((∀ j, 0 ≤ u j) ∧ (∑ j, u j) ≤ 1) ∧ 0 ≤ t ∧ t ≤ 1 - ∑ j, u j
  dsimp only [w]
  rw [Fin.forall_iff_succAbove i, Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  constructor
  · rintro ⟨⟨ht, hu⟩, hs⟩
    exact ⟨⟨hu, by linarith⟩, ht, by linarith⟩
  · rintro ⟨⟨hu, _⟩, ht, htop⟩
    exact ⟨⟨ht, hu⟩, by linarith⟩

/-- Every integrable function on the simplex admits the indicated coordinate slice. -/
theorem integral_slice {n : ℕ} (i : Fin (n + 1)) (f : Param (n + 1) → ℂ)
    (hf : IntegrableOn f (OMA.S_wp_hodge_conjecture.stdSimplex (n + 1))) :
    (∫ z in OMA.S_wp_hodge_conjecture.stdSimplex (n + 1), f z) =
      ∫ u in OMA.S_wp_hodge_conjecture.stdSimplex n, ∫ t in Icc 0 (height u), f (i.insertNth t u) := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hp : MeasurePreserving e.symm (volume : Measure (ℝ × Param n)) volume :=
    MeasurePreserving.symm e (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i)
  let g := (OMA.S_wp_hodge_conjecture.stdSimplex (n + 1)).indicator f
  have hg : Integrable g := (integrable_indicator_iff (closed_domain _).measurableSet).mpr hf
  let inner := fun u : Param n => ∫ t in Icc 0 (height u), f (i.insertNth t u)
  have point (u : Param n) (t : ℝ) :
      g (i.insertNth t u) = if u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n then
        (Icc 0 (height u)).indicator (fun r => f (i.insertNth r u)) t else 0 := by
    by_cases hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n <;> by_cases ht : t ∈ Icc 0 (height u) <;>
      simp [g, Set.indicator, insert_mem_iff, hu, ht]
  calc
    _ = ∫ z, g z := (integral_indicator (closed_domain _).measurableSet).symm
    _ = ∫ p : ℝ × Param n, g (e.symm p) := (hp.integral_comp' g).symm
    _ = ∫ u : Param n, ∫ t : ℝ, g (i.insertNth t u) :=
      integral_prod_symm _ (hp.integrable_comp_of_integrable hg)
    _ = ∫ u : Param n, (OMA.S_wp_hodge_conjecture.stdSimplex n).indicator inner u := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro u
      by_cases hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n
      · rw [Set.indicator_of_mem hu]
        calc
          _ = ∫ t : ℝ, (Icc 0 (height u)).indicator (fun r => f (i.insertNth r u)) t :=
            integral_congr_ae (Filter.Eventually.of_forall fun t => by
              simpa only [if_pos hu] using point u t)
          _ = inner u := integral_indicator measurableSet_Icc
      · rw [Set.indicator_of_notMem hu]
        calc
          _ = ∫ _t : ℝ, (0 : ℂ) :=
            integral_congr_ae (Filter.Eventually.of_forall fun t => by
              simpa only [if_neg hu] using point u t)
          _ = 0 := by simp
    _ = _ := integral_indicator (closed_domain _).measurableSet

end W863SimplexSlice

namespace W863BernsteinNatural

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

theorem map_coord {j l : ℕ} (u : Fin (j+1) → Fin (l+1)) (x : BarySimplex j)
    (y : Fin (l+1)) :
    (_root_.stdSimplex.map u x).val y =
      ∑ a : Fin (j+1), if u a = y then x.val a else 0 := by
  classical
  change FunOnFinite.linearMap ℝ ℝ u x.val y = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
end W863BernsteinNatural

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
open OMA.S_wp_hodge_conjecture
namespace SimplexStokes
noncomputable section
variable {n : ℕ}

def basisVec (i : Fin n) : Param n := Pi.single i (1 : ℝ)

def topFrame (i : Fin n) : Param (n+1) :=
  basisVec i.succ - basisVec 0

/-- Column subtraction without choosing a matrix representation of the form. -/
lemma subtract_first {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E [⋀^Fin (n+1)]→L[ℝ] ℂ) (v : Fin (n+1) → E) :
    f (Fin.cons (v 0) (fun i : Fin n => v i.succ - v 0)) = f v := by
  classical
  let w : Finset (Fin n) → Fin (n+1) → E := fun s =>
    Fin.cons (v 0) (fun i : Fin n => if i ∈ s then v i.succ - v 0 else v i.succ)
  have h (s : Finset (Fin n)) : f (w s) = f v := by
    induction s using Finset.induction_on with
    | empty =>
      have eq : w ∅ = v := by
        funext i
        cases i using Fin.cases <;> simp [w]
      rw [eq]
    | @insert i s hi ih =>
      have eq : w (insert i s) = Function.update (w s) i.succ (w s i.succ - w s 0) := by
        funext j
        cases j using Fin.cases with
        | zero => simp [w,Ne.symm (Fin.succ_ne_zero i)]
        | succ j =>
          by_cases h : j = i
          · subst j; simp [w,hi]
          · simp [w,h]
      have zero : f (Function.update (w s) i.succ (w s 0)) = 0 :=
        f.map_eq_zero_of_eq _ (i := i.succ) (j := 0) (by simp [Ne.symm (Fin.succ_ne_zero i)]) (Fin.succ_ne_zero _)
      rw [eq,f.map_update_sub,Function.update_eq_self,zero,sub_zero,ih]
  simpa only [w,Finset.mem_univ,if_true] using h Finset.univ

/-- The slant facet carries the alternating sum of all coordinate minors. -/
lemma slant_orientation (η : Param (n+1) [⋀^Fin n]→L[ℝ] ℂ) :
    η topFrame = ∑ i : Fin (n+1), (-1) ^ i.val • η (i.removeNth basisVec) := by
  let L : Param (n+1) →L[ℝ] ℝ := ∑ i : Fin (n+1), ContinuousLinearMap.proj i
  have hL (i : Fin (n+1)) : L (basisVec i) = 1 := by
    simp [L,basisVec,Pi.single_apply]
  let F := ContinuousAlternatingMap.alternatizeUncurryFin (L.smulRight η)
  have base : F basisVec = ∑ i : Fin (n+1), (-1) ^ i.val • η (i.removeNth basisVec) := by
    simp only [F,ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      ContinuousLinearMap.smulRight_apply,hL,one_smul]
  rw [← base,← subtract_first F basisVec]
  unfold F
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_succ]
  simp [ContinuousLinearMap.smulRight_apply,hL]
  rfl

open W863SimplexSlice

abbrev Domain (n : ℕ) := OMA.S_wp_hodge_conjecture.stdSimplex n

def ins (i : Fin (n+1)) (t : ℝ) (x : Param n) : Param (n+1) :=
  i.insertNth t x

def topChart (i : Fin (n+1)) (x : Param n) : Param (n+1) :=
  ins i (height x) x

lemma swap_insert (i : Fin (n+1)) (a b : ℝ) (x : Param n) :
    ins i.castSucc a (ins i b x) = ins i.succ b (ins i a x) := by
  unfold ins
  apply Fin.insertNth_eq_iff.mpr
  constructor
  · rw [← Fin.succAbove_succ_self i,Fin.insertNth_apply_succAbove,Fin.insertNth_apply_same]
  · apply Fin.insertNth_eq_iff.mpr
    constructor
    · rw [Fin.removeNth_apply,Fin.succAbove_castSucc_self,Fin.insertNth_apply_same]
    · rw [Fin.removeNth_removeNth_eq_swap,Fin.succAbove_castSucc_self,Fin.predAbove_castSucc_self,
        Fin.removeNth_insertNth,Fin.removeNth_insertNth]

lemma height_ins (i : Fin (n+1)) (t : ℝ) (x : Param n) :
    height (ins i t x) = height x - t := by
  unfold height ins
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  ring

lemma adjacent (i : Fin (n+1)) (t : ℝ) (x : Param n) :
    topChart i.castSucc (ins i t x) = topChart i.succ (ins i (height x-t) x) := by
  unfold topChart
  rw [height_ins,swap_insert,height_ins,sub_sub_cancel]

lemma continuous_height : Continuous (height (n := n)) :=
  continuous_const.sub (continuous_finsetSum _ fun i _ => continuous_apply i)

lemma continuous_top (i : Fin (n+1)) : Continuous (topChart i) :=
  Continuous.finInsertNth (A := fun _ => ℝ) i continuous_height continuous_id

lemma continuous_base (i : Fin (n+1)) : Continuous (ins i 0) :=
  Continuous.finInsertNth (A := fun _ => ℝ) i continuous_const continuous_id

lemma integral_chart {f : Param (n+1) → ℂ} (hf : Continuous f)
    (i : Fin (n+1)) :
    (∫ x in Domain n, f (topChart i x)) = ∫ x in Domain n, f (topChart 0 x) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [← ih]
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      have integ (r : Fin (n+2)) :
          IntegrableOn (fun x => f (topChart r x)) (Domain (n+1)) :=
        (hf.comp (continuous_top r)).continuousOn.integrableOn_compact (compact_domain _)
      rw [integral_slice i _ (integ i.succ),integral_slice i _ (integ i.castSucc)]
      apply setIntegral_congr_fun (closed_domain _).measurableSet
      intro x hx
      have h := height_nonneg hx
      change (∫ t in Icc (0:ℝ) (height x), f (topChart i.succ (ins i t x))) =
        ∫ t in Icc (0:ℝ) (height x), f (topChart i.castSucc (ins i t x))
      simp only [adjacent,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h]
      simpa only [sub_self,sub_zero] using
        (intervalIntegral.integral_comp_sub_left (a := 0) (b := height x)
          (fun t => f (topChart i.succ (ins i t x))) (height x)).symm

lemma ins_affine (i : Fin (n+1)) (t : ℝ) (x : Param n) :
    ins i t x = ins i 0 x + t • basisVec i := by
  funext j
  revert j
  rw [Fin.forall_iff_succAbove i]
  constructor
  · simp [ins,basisVec]
  · intro k
    simp [ins,basisVec,i.succAbove_ne k]

lemma ins_deriv (i : Fin (n+1)) (x : Param n) (t : ℝ) :
    HasDerivAt (fun r => ins i r x) (basisVec i) t := by
  have eq : (fun r => ins i r x) = fun r => ins i 0 x + r • basisVec i :=
    funext fun _ => ins_affine i _ x
  rw [eq]
  simpa only [id_eq,one_smul] using
    (((hasDerivAt_id' t).smul_const (basisVec i)).const_add (ins i 0 x))

lemma derivative_slice (i : Fin (n+1)) {f : Param (n+1) → ℂ} (hf : ContDiff ℝ 1 f) :
    (∫ x in Domain (n+1), fderiv ℝ f x (basisVec i)) =
    (∫ x in Domain n, f (topChart i x)) - ∫ x in Domain n, f (ins i 0 x) := by
  have h : Continuous (fun x => fderiv ℝ f x (basisVec i)) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have top : IntegrableOn (fun x => f (topChart i x)) (Domain n) :=
    (hf.continuous.comp (continuous_top i)).continuousOn.integrableOn_compact (compact_domain _)
  have low : IntegrableOn (fun x => f (ins i 0 x)) (Domain n) :=
    (hf.continuous.comp (continuous_base i)).continuousOn.integrableOn_compact (compact_domain _)
  rw [integral_slice i _ (h.continuousOn.integrableOn_compact (compact_domain _)),← integral_sub top low]
  apply setIntegral_congr_fun (closed_domain _).measurableSet
  intro x hx
  have r : Continuous (fun t => ins i t x) := continuous_iff_continuousAt.mpr fun t =>
    (ins_deriv i x t).continuousAt
  change (∫ t in Icc 0 (height x), fderiv ℝ f (ins i t x) (basisVec i)) =
    f (ins i (height x) x) - f (ins i 0 x)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (height_nonneg hx)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun t => f (ins i t x)) (height_nonneg hx)
    (hf.continuous.comp r).continuousOn
    (fun t _ => ((hf.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt t
      (ins_deriv i x t))
    ((h.comp r).intervalIntegrable _ _)

lemma eval_smooth {U E : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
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

lemma top_expansion (η : Param (n+1) [⋀^Fin n]→L[ℝ] ℂ) :
    η topFrame = ∑ i : Fin (n+1), (-1 : ℂ)^i.val * η (i.removeNth basisVec) := by
  simpa only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] using slant_orientation η

lemma d_expansion {η : AmbientForm (Param (n+1)) n} {x : Param (n+1)}
    (h : DifferentiableAt ℝ η x) :
    extDeriv η x basisVec = ∑ i : Fin (n+1), (-1 : ℂ)^i.val *
      fderiv ℝ (fun y => η y (i.removeNth basisVec)) x (basisVec i) := by
  simpa only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] using extDeriv_apply h basisVec

lemma int_linear {m : ℕ} (a : Fin m → ℂ) {f : Fin m → Param n → ℂ}
    (hf : ∀ i, Continuous (f i)) {g : Param n → ℂ} (eq : ∀ x, g x = ∑ i, a i * f i x) :
    (∫ x in Domain n, g x) = ∑ i, a i * ∫ x in Domain n, f i x := by
  have h (i : Fin m) (_ : i ∈ Finset.univ) :
      Integrable (fun x => a i * f i x) (volume.restrict (Domain n)) :=
    (continuous_const.mul (hf i)).continuousOn.integrableOn_compact (compact_domain _)
  rw [funext eq,integral_finsetSum _ h]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

set_option maxHeartbeats 600000 in
/-- Stokes in the registered affine simplex coordinates, including n = 0. -/
theorem stokes_domain {η : AmbientForm (Param (n+1)) n} (d : Differentiable ℝ η)
    (h : ∀ v : Fin n → Param (n+1), ContDiff ℝ 1 fun y => η y v) :
    (∫ x in Domain (n+1), extDeriv η x basisVec) =
      (∫ x in Domain n, η (topChart 0 x) topFrame) -
        ∑ i : Fin (n+1), (-1 : ℂ)^i.val * ∫ x in Domain n, η (ins i 0 x) (i.removeNth basisVec) := by
  let f := fun (i : Fin (n+1)) (x : Param (n+1)) => η x (i.removeNth basisVec)
  let a := fun i : Fin (n+1) => (-1 : ℂ)^i.val
  have hf (i) : ContDiff ℝ 1 (f i) := h _
  have hd (i) : Continuous (fun x => fderiv ℝ (f i) x (basisVec i)) :=
    ((hf i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have ht (i) : Continuous (fun x => f i (topChart 0 x)) :=
    (hf i).continuous.comp (continuous_top _)
  rw [int_linear a hd (fun x => d_expansion (d x)),
      int_linear a ht (fun x => top_expansion (η (topChart 0 x))), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [derivative_slice i (hf i),integral_chart (hf i).continuous i,mul_sub]

open W863SimplexInterior W863BernsteinNatural

lemma face_val (t : BarySimplex n) (i : Fin (n+2)) (l : Fin (n+1)) :
    (_root_.stdSimplex.map i.succAbove t).val (i.succAbove l) = t.val l := by
  rw [map_coord]
  simp only [Fin.succAbove_right_inj,Finset.sum_ite_eq',Finset.mem_univ,if_true]

lemma top_affine (t : BarySimplex n) :
    affine (_root_.stdSimplex.map (0 : Fin (n+2)).succAbove t) =
      topChart 0 (affine t) := by
  funext i
  change (_root_.stdSimplex.map (0 : Fin (n+2)).succAbove t).val
    ((0 : Fin (n+2)).succAbove i) = _
  rw [face_val]
  cases i using Fin.cases with
  | zero =>
    rw [topChart,ins,Fin.insertNth_apply_same]
    have total := t.property.2
    rw [Fin.sum_univ_succ] at total
    exact eq_sub_of_add_eq total
  | succ i =>
    exact (Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 0 (height (affine t))
      (affine t) i).symm

lemma base_affine (t : BarySimplex n) (i : Fin (n+1)) :
    affine (_root_.stdSimplex.map i.succ.succAbove t) =
      ins i 0 (affine t) := by
  symm
  unfold ins
  apply Fin.insertNth_eq_iff.mpr
  constructor
  · change 0 = (_root_.stdSimplex.map i.succ.succAbove t).val i.succ
    rw [map_coord]
    simp [Fin.succAbove_ne]
  · funext l
    change t.val l.succ =
      (_root_.stdSimplex.map i.succ.succAbove t).val (i.succAbove l).succ
    rw [← Fin.succ_succAbove_succ,face_val]

lemma smooth_base (i : Fin (n+1)) : ContDiff ℝ ∞ (ins i 0) := by
  rw [contDiff_pi,Fin.forall_iff_succAbove i]
  simp only [ins,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  exact ⟨contDiff_const,fun j => contDiff_apply ℝ ℝ j⟩

lemma smooth_top : ContDiff ℝ ∞ (topChart (0 : Fin (n+1))) := by
  rw [contDiff_pi,Fin.forall_iff_succAbove 0]
  simp only [topChart,ins,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  exact ⟨contDiff_const.sub (ContDiff.sum fun i _ => contDiff_apply ℝ ℝ i),
    fun j => contDiff_apply ℝ ℝ j⟩

lemma coord {m : ℕ} {g : Param n → Param m} {x : Param n}
    (h : DifferentiableAt ℝ g x) (v : Param n) (i : Fin m) :
    fderiv ℝ g x v i = fderiv ℝ (fun y => g y i) x v := by
  rw [fderiv_apply h]
  rfl

lemma dt (x : Param n) (l : Fin n) :
    fderiv ℝ (topChart 0) x (basisVec l) = topFrame l := by
  have h : DifferentiableAt ℝ (topChart (0 : Fin (n+1))) x :=
    (smooth_top.differentiable (by simp)) x
  funext i
  rw [coord h]
  cases i using Fin.cases with
  | zero =>
    have dh : HasFDerivAt height (0 - ∑ i : Fin n, ContinuousLinearMap.proj i :
        Param n →L[ℝ] ℝ) x := by
      exact (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).sub
        (HasFDerivAt.fun_sum fun i _ => hasFDerivAt_apply i x)
    simp only [topChart,ins,Fin.insertNth_apply_same]
    rw [dh.fderiv]
    simp [topFrame,basisVec,Pi.single_apply]
  | succ i =>
    have eq : (fun y : Param n => topChart 0 y i.succ) = fun y => y i := by
      funext y
      exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 0 (height y) y i
    rw [eq,(hasFDerivAt_apply (𝕜 := ℝ) i x).fderiv]
    simp [topFrame,basisVec,Pi.single_apply]

lemma db (x : Param n) (i : Fin (n+1)) (l : Fin n) :
    fderiv ℝ (ins i 0) x (basisVec l) = i.removeNth basisVec l := by
  have h : DifferentiableAt ℝ (ins i 0) x := ((smooth_base i).differentiable (by simp)) x
  funext j
  rw [coord h]
  revert j
  rw [Fin.forall_iff_succAbove i]
  constructor
  · simp [ins,Fin.removeNth_apply,basisVec]
  · intro j
    simp only [ins,Fin.insertNth_apply_succAbove,Fin.removeNth_apply]
    rw [(hasFDerivAt_apply (𝕜 := ℝ) j x).fderiv]
    simp [basisVec,Pi.single_apply]

lemma convex_domain : Convex ℝ (Domain n) := by
  intro x hx y hy a b ha hb hab
  constructor
  · exact fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
      (mul_le_mul_of_nonneg_left hy.2 hb)).trans (by simpa using hab.le)

lemma inside_ae : ∀ᵐ x ∂volume.restrict (Domain n), x ∈ interior (Domain n) := by
  rw [ae_restrict_iff' (closed_domain _).measurableSet]
  have hf : ∀ᵐ x : Param n, x ∉ frontier (Domain n) := by
    rw [ae_iff]
    simpa using (convex_domain (n := n)).addHaar_frontier volume
  exact hf.mono fun x h hx => by
    by_contra hn
    exact h ⟨subset_closure hx,hn⟩

variable {N : ℕ}
lemma period_formula (η : AmbientForm (HSpace N) n) (s : Simplex n (HSpace N))
    (g : Param n → HSpace N) (hg : ContDiff ℝ ∞ g) (he : ∀ t, g (affine t) = s t) :
    simplexPeriod η s = ∫ x in Domain n, η (g x) (fun i => fderiv ℝ g x (basisVec i)) := by
  have hs : IsSmoothSimplex s := ⟨g,contDiff_infty.mp hg,he⟩
  apply integral_congr_ae
  filter_upwards [inside_ae (n := n)] with x hx
  obtain ⟨e,d⟩ := extension_derivative s hs g he hx
  simp only [e,d,basisVec]

def pull (η : AmbientForm (HSpace N) n) (g : Param (n+1) → HSpace N) :
    AmbientForm (Param (n+1)) n :=
  fun x => (η (g x)).compContinuousLinearMap (fderiv ℝ g x)

theorem pull_smooth {η : AmbientForm (HSpace N) n} (hη : ContDiff ℝ 1 η)
    {g : Param (n+1) → HSpace N} (hg : ContDiff ℝ ∞ g) :
    Differentiable ℝ (pull η g) ∧
      ∀ v : Fin n → Param (n+1), ContDiff ℝ 1 (fun x => pull η g x v) := by
  have h := hη.comp (contDiff_infty.mp hg 1)
  have dh : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by decide)
  constructor
  · exact fun x => (h.differentiable one_ne_zero x).continuousAlternatingMapCompContinuousLinearMap
      (dh.differentiable one_ne_zero x)
  · intro v
    exact eval_smooth (v := fun x i => fderiv ℝ g x (v i)) h fun i =>
      dh.clm_apply contDiff_const

lemma face_period (η : AmbientForm (HSpace N) n) (s : Simplex (n+1) (HSpace N))
    (g : Param (n+1) → HSpace N) (hg : ContDiff ℝ ∞ g)
    (he : ∀ t, g (affine t) = s t)
    (i : Fin (n+2)) (τ : Param n → Param (n+1)) (v : Fin n → Param (n+1))
    (hτ : ContDiff ℝ ∞ τ)
    (hface : ∀ t : BarySimplex n,
      affine (_root_.stdSimplex.map i.succAbove t) = τ (affine t))
    (dτ : ∀ x l, fderiv ℝ τ x (basisVec l) = v l) :
    simplexPeriod η (simplexFace s i) =
      ∫ x in Domain n, pull η g (τ x) v := by
  have hf (t : BarySimplex n) : (g ∘ τ) (affine t) = simplexFace s i t := by
    rw [Function.comp_apply,← hface,he]
    rfl
  rw [period_formula η _ _ (hg.comp hτ) hf]
  apply integral_congr_ae
  filter_upwards with x
  rw [fderiv_comp x (hg.differentiable (by simp) _) (hτ.differentiable (by simp) _)]
  simp only [pull,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_def,ContinuousLinearMap.comp_apply,dτ]

set_option maxHeartbeats 800000 in
/-- Exact orientation of all faces, using the registered arbitrary
extensions on both sides. -/
theorem stokes_simplex {η : AmbientForm (HSpace N) n} (hη : ContDiff ℝ 1 η)
    {s : Simplex (n+1) (HSpace N)} (hs : IsSmoothSimplex s) :
    (∑ i : Fin (n+2), (-1 : ℂ)^i.val * simplexPeriod η (simplexFace s i)) =
      simplexPeriod (extDeriv η) s := by
  obtain ⟨g,hg,he⟩ := hs
  have h : ContDiff ℝ ∞ g := contDiff_infty.mpr hg
  obtain ⟨dif,hp⟩ := pull_smooth hη h
  have st := stokes_domain dif hp
  have e : simplexPeriod (extDeriv η) s =
      ∫ x in Domain (n+1), extDeriv (pull η g) x basisVec := by
    rw [period_formula _ _ _ h he]
    apply integral_congr_ae
    filter_upwards with x
    unfold pull
    rw [extDeriv_pullback (hη.differentiable one_ne_zero (g x))
      (h.contDiffAt (x := x)) (by simp <;> decide)]
    rfl
  rw [e,st,Fin.sum_univ_succ,face_period η s g h he 0 (topChart 0) topFrame
    smooth_top top_affine dt]
  simp only [Fin.val_zero,pow_zero,one_mul,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [face_period η s g h he i.succ (ins i 0) (i.removeNth basisVec) (smooth_base i)
    (fun t => base_affine t i) (fun x => db x i)]
  simp [pow_succ,neg_mul]

def periods (η : AmbientForm (HSpace N) n) :
    Chain n (HSpace N) →ₗ[ℚ] ℂ :=
  Finsupp.linearCombination ℚ (simplexPeriod η)

theorem periods_eq (η : AmbientForm (HSpace N) n) (c : Chain n (HSpace N)) :
    periods η c = period η c := by
  simp only [periods,Finsupp.linearCombination_apply,period,Rat.smul_def]

theorem stokes_chain {η : AmbientForm (HSpace N) n} (hη : ContDiff ℝ 1 η)
    {c : Chain (n+1) (HSpace N)} (hs : IsSmoothChain c) :
    periods η (boundary n c) = periods (extDeriv η) c := by
  classical
  rw [boundary,Finsupp.linearCombination_apply,periods_eq _ c,period]
  unfold Finsupp.sum
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro s h
  dsimp only
  rw [map_smul,map_sum,← stokes_simplex hη (hs _ (Finsupp.mem_support_iff.mp h))]
  simp [periods,Finsupp.linearCombination_single,Rat.smul_def]

end
end SimplexStokes
end VerifiedStokes

/-! ## FockUnit -/

namespace RouteEight.Fock
noncomputable section
open scoped Classical Topology RealInnerProductSpace
open Filter Set
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

abbrev V (I : Type) := EuclideanSpace ℝ I
abbrev A (I : Type) := V (Finset I)

section Coordinates
variable {B : Type} [Fintype B] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def e (i : B) : V B := EuclideanSpace.basisFun B ℝ i

lemma inner_e (v : V B) (i : B) : ⟪v,e i⟫ = v i :=
  by simp [e,EuclideanSpace.inner_single_right]

lemma e_inner (v : V B) (i : B) : ⟪e i,v⟫ = v i :=
  by simp [e,EuclideanSpace.inner_single_left]

lemma e_val [DecidableEq B] (i j : B) : e i j = if j=i then 1 else 0 := by
  simp only [e,EuclideanSpace.basisFun_apply,PiLp.single_apply]

lemma e_sum (x : V B) : ∑ i, x i • e i = x := by
  simpa only [e,EuclideanSpace.basisFun_repr] using
    (EuclideanSpace.basisFun B ℝ).sum_repr x

def make (f : B → E) : V B →L[ℝ] E :=
  ((EuclideanSpace.basisFun B ℝ).toBasis.constr ℝ f).toContinuousLinearMap

lemma make_e (f : B → E) (i : B) : make f (e i) = f i :=
  (EuclideanSpace.basisFun B ℝ).toBasis.constr_basis ℝ f i


omit [Fintype B] in
lemma v_ext {x y : V B} (h : ∀ i, x i=y i) : x=y := by
  exact PiLp.ext h

lemma map_ext {P Q : V B →L[ℝ] E} (h : ∀ i, P (e i)=Q (e i)) : P=Q := by
  apply ContinuousLinearMap.ext
  intro x
  rw [← e_sum x,map_sum,map_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [map_smul,map_smul,h])

lemma map_sum_e (P : V B →L[ℝ] E) (x : V B) : ∑ i, x i • P (e i) = P x := by
  simpa only [map_sum,map_smul] using congrArg P (e_sum x)
end Coordinates

def vacuum (I : Type) [Fintype I] : A I := e (∅ : Finset I)

omit [Fintype I] in
def phase (i : I) (s : Finset I) : ℝ := ∏ j ∈ s, if j < i then (-1:ℝ) else 1

omit [Fintype I] in
lemma phase_insert (i j : I) (s : Finset I) (h : j ∉ s) :
    phase i (insert j s) = (if j < i then (-1:ℝ) else 1) * phase i s :=
  Finset.prod_insert h

omit [Fintype I] in
lemma phase_sq (i : I) (s : Finset I) : phase i s * phase i s = 1 := by
  rw [phase,← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro j _
  split <;> simp

def create (i : I) : A I →L[ℝ] A I :=
  make fun s => if i ∈ s then 0 else phase i s • e (insert i s)

def kill (i : I) : A I →L[ℝ] A I :=
  make fun s => if i ∈ s then phase i (s.erase i) • e (s.erase i) else 0

lemma create_e (i : I) (s : Finset I) :
    create i (e s) = if i ∈ s then 0 else phase i s • e (insert i s) :=
  make_e _ s

lemma kill_e (i : I) (s : Finset I) :
    kill i (e s) = if i ∈ s then phase i (s.erase i) • e (s.erase i) else 0 :=
  make_e _ s

lemma kill_insert {i : I} {s : Finset I} (h : i ∉ s) :
    kill i (e (insert i s)) = phase i s • e s := by
  rw [kill_e,if_pos (Finset.mem_insert_self _ _),Finset.erase_insert h]


lemma create_adj (i : I) : (create i).adjoint = kill i := by
  apply map_ext
  intro s
  apply v_ext
  intro t
  rw [← e_inner,ContinuousLinearMap.adjoint_inner_right,← e_inner (kill i (e s)) t,
    create_e,kill_e]
  by_cases ht : i ∈ t
  · rw [if_pos ht,inner_zero_left]
    by_cases hs : i ∈ s
    · have b : s.erase i ≠ t := fun e => (Finset.notMem_erase _ _) (e.symm ▸ ht)
      rw [if_pos hs,real_inner_smul_right,inner_e,e_val,if_neg b,mul_zero]
    rw [if_neg hs,inner_zero_right]
  rw [if_neg ht,real_inner_smul_left,inner_e,e_val]
  by_cases hs : i ∈ s
  · rw [if_pos hs,real_inner_smul_right,inner_e,e_val]
    by_cases v : s.erase i = t
    · have w : s = insert i t := by rw [← v,Finset.insert_erase hs]
      rw [if_pos w,if_pos v,v]
    have bad : s ≠ insert i t := fun h => v (by rw [h,Finset.erase_insert ht])
    rw [if_neg bad,if_neg v]
    simp
  have bad : s ≠ insert i t := fun h => hs (h.symm ▸ Finset.mem_insert_self _ _)
  rw [if_neg bad,if_neg hs,inner_zero_right,mul_zero]


lemma create_create_e (i j : I) (s : Finset I) :
    create i (create j (e s)) = -create j (create i (e s)) := by
  by_cases h : i=j
  · subst j
    by_cases t : i ∈ s <;> simp [create_e,t]
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s <;> simp [create_e,hi,hj]
  by_cases hj : j ∈ s
  · simp [create_e,hi,hj]
  rw [create_e,if_neg hj,map_smul,create_e,if_neg (by simp [hi,h]),
    create_e,if_neg hi,map_smul,create_e,if_neg (by simp [hj,Ne.symm h]),
    phase_insert _ _ _ hj,phase_insert _ _ _ hi,smul_smul,smul_smul,
    ← neg_smul,Finset.insert_comm i j]
  congr 1
  rcases lt_or_gt_of_ne h with f|f
  · rw [if_neg (not_lt.mpr f.le),if_pos f]
    ring
  rw [if_pos f,if_neg (not_lt.mpr f.le)]
  ring


lemma kill_create_e (i j : I) (s : Finset I) :
    kill i (create j (e s)) + create j (kill i (e s)) = (if i=j then (1:ℝ) else 0) • e s := by
  by_cases h : i=j
  · subst j
    by_cases hs : i ∈ s
    · rw [create_e,if_pos hs,map_zero,zero_add,kill_e,if_pos hs,map_smul,create_e,
        if_neg (Finset.notMem_erase _ _),Finset.insert_erase hs,smul_smul,phase_sq,if_pos rfl]
    rw [kill_e,if_neg hs,map_zero,add_zero,create_e,if_neg hs,map_smul,
      kill_insert hs,smul_smul,phase_sq,if_pos rfl]
  rw [if_neg h,zero_smul]
  by_cases hi : i ∈ s
  · let u := s.erase i
    have t : i ∉ u := Finset.notMem_erase _ _
    have e' : s=insert i u := (Finset.insert_erase hi).symm
    rw [e',kill_insert t,map_smul]
    by_cases hj : j ∈ u
    · rw [create_e,if_pos (Finset.mem_insert_of_mem hj),map_zero,create_e,
        if_pos hj,smul_zero,add_zero]
    rw [create_e,if_neg (by simp [hj,Ne.symm h]),map_smul,Finset.insert_comm j i,
      kill_insert (by simp [t,h] : i ∉ insert j u),create_e,if_neg hj,smul_smul,smul_smul,
      phase_insert _ _ _ t,phase_insert _ _ _ hj,← add_smul]
    have eq : (if i < j then (-1:ℝ) else 1) * phase j u *
        ((if j < i then (-1:ℝ) else 1) * phase i u) + phase i u * phase j u = 0 := by
      rcases lt_or_gt_of_ne h with p|p
      · rw [if_pos p,if_neg (not_lt.mpr p.le)]
        ring
      rw [if_neg (not_lt.mpr p.le),if_pos p]
      ring
    rw [eq,zero_smul]
  by_cases hj : j ∈ s <;> simp [create_e,kill_e,hi,hj,h]

lemma create_create (i j : I) (x : A I) :
    create i (create j x) = -create j (create i x) := by
  rw [← e_sum x,map_sum,map_sum,map_sum,map_sum,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun s _ => by
    rw [map_smul,map_smul,map_smul,map_smul,create_create_e,smul_neg]

lemma kill_create (i j : I) (x : A I) :
    kill i (create j x)+create j (kill i x) = (if i=j then (1:ℝ) else 0) • x := by
  rw [← e_sum x,map_sum,map_sum,map_sum,map_sum,← Finset.sum_add_distrib,Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ => by
    rw [map_smul,map_smul,map_smul,map_smul,← smul_add,kill_create_e,smul_comm]

omit [Fintype I] [LinearOrder I] in
lemma opposite_zero {x : A I} (h : x = -x) : x=0 := by
  apply v_ext
  intro i
  exact self_eq_neg.mp (congrArg (fun v : A I => v i) h)


section VInduction
variable {B : Type} [Fintype B]

lemma linear_induction {P : V B → Prop}
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (scale : ∀ (r:ℝ) x, P x → P (r • x))
    (step : ∀ i, P (e i)) (x : V B) : P x := by
  have h (s : Finset B) : P (∑ i ∈ s, x i • e i) := by
    induction s using Finset.induction_on with
    | empty => rwa [Finset.sum_empty]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact add _ _ (scale _ _ (step i)) ih
  rw [← e_sum x]
  exact h _
end VInduction

def up : V I →L[ℝ] A I →L[ℝ] A I := make create

def down : V I →L[ℝ] A I →L[ℝ] A I := make kill

lemma up_e (i : I) : up (e i) = create i := make_e _ _

lemma down_e (i : I) : down (e i) = kill i := make_e _ _

lemma up_adj (v : V I) : (up v).adjoint = down v := by
  have eq : (ContinuousLinearMap.adjoint.toContinuousLinearMap.comp up) = down (I:=I) := by
    apply map_ext
    intro i
    exact show (up (e i)).adjoint=down (e i) by rw [up_e,down_e,create_adj]
  exact DFunLike.congr_fun eq v

lemma down_adj (v : V I) : (down v).adjoint = up v := by
  rw [← up_adj,ContinuousLinearMap.adjoint_adjoint]

lemma up_pair (v : V I) (x y : A I) : ⟪up v x,y⟫ = ⟪x,down v y⟫ := by
  rw [← up_adj,(up v).adjoint_inner_right]

lemma down_pair (v : V I) (x y : A I) : ⟪down v x,y⟫ = ⟪x,up v y⟫ := by
  rw [← down_adj,(down v).adjoint_inner_right]

lemma up_up (v w : V I) (x : A I) : up v (up w x) = -up w (up v x) := by
  induction v using linear_induction with
  | zero => simp
  | add a b ha hb => simp only [map_add,add_apply,ha,hb,neg_add]
  | scale r a ha => simp only [map_smul,smul_apply,ha,smul_neg]
  | step i =>
    rw [up_e]
    induction w using linear_induction with
    | zero => simp
    | add a b ha hb => simp only [map_add,add_apply,ha,hb,neg_add]
    | scale r a ha => simp only [map_smul,smul_apply,ha,smul_neg]
    | step j => rw [up_e,create_create]


lemma down_up (v w : V I) (x : A I) :
    down v (up w x) + up w (down v x) = ⟪v,w⟫ • x := by
  induction v using linear_induction with
  | zero => simp
  | add a b ha hb =>
    rw [map_add,add_apply,add_apply,map_add,inner_add_left,add_smul,
      add_add_add_comm,ha,hb]
  | scale r a ha =>
    rw [map_smul,smul_apply,smul_apply,map_smul,← smul_add,ha,real_inner_smul_left,mul_smul]
  | step i =>
    rw [down_e]
    induction w using linear_induction with
    | zero => simp
    | add a b ha hb =>
      rw [map_add,add_apply,add_apply,map_add,inner_add_right,add_smul,
        add_add_add_comm,ha,hb]
    | scale r a ha =>
      rw [map_smul,smul_apply,smul_apply,map_smul,← smul_add,ha,real_inner_smul_right,mul_smul]
    | step j => rw [up_e,kill_create,e_inner,e_val]

end
end RouteEight.Fock

/-! ## FockGraph -/

namespace RouteEight.Fock
noncomputable section
open scoped Classical Topology RealInnerProductSpace
open Filter Set
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

omit [LinearOrder I] in
lemma equal_inner {x y : A I} (h : ∀ z, ⟪x,z⟫=⟪y,z⟫) : x=y := by
  apply v_ext
  intro s
  rw [← inner_e,← inner_e,h]

lemma down_down (v w : V I) (x : A I) : down v (down w x) = -down w (down v x) := by
  apply equal_inner
  intro z
  rw [inner_neg_left,down_pair,down_pair,down_pair,down_pair,up_up,inner_neg_right]

lemma down_vac (v : V I) : down v (vacuum I)=0 := by
  induction v using linear_induction with
  | zero => simp
  | add a b ha hb => rw [map_add,add_apply,ha,hb,add_zero]
  | scale r a ha => rw [map_smul,smul_apply,ha,smul_zero]
  | step i => simp [vacuum,down_e,kill_e]

lemma up_vac_pair (v : V I) (x : A I) : ⟪up v x,vacuum I⟫ = 0 := by
  rw [up_pair,down_vac,inner_zero_right]

omit [LinearOrder I] in
lemma vac_norm (I : Type) [Fintype I] : ⟪vacuum I,vacuum I⟫=1 := by
  rw [vacuum,e_inner,e_val,if_pos rfl]

lemma generated {P : A I → Prop}
    (unit : P (vacuum I)) (add : ∀ x y, P x → P y → P (x+y))
    (scale : ∀ (r:ℝ) x, P x → P (r • x))
    (wedge : ∀ v x, P x → P (up v x)) (x : A I) : P x := by
  refine linear_induction ?_ add scale ?_ x
  · simpa only [zero_smul] using scale 0 _ unit
  intro s
  induction s using Finset.induction_on with
  | empty => exact unit
  | @insert i s hi ih =>
    have h := scale (phase i s) _ (wedge (e i) _ ih)
    rwa [up_e,create_e,if_neg hi,smul_smul,phase_sq,one_smul] at h

lemma down_ext {x y : A I} (h : ⟪x,vacuum I⟫=⟪y,vacuum I⟫)
    (k : ∀ v, down v x=down v y) : x=y := by
  apply equal_inner
  intro z
  induction z using generated with
  | unit => exact h
  | add a b ha hb => rw [inner_add_right,inner_add_right,ha,hb]
  | scale r a ha => rw [real_inner_smul_right,real_inner_smul_right,ha]
  | wedge v a _ => rw [← down_pair,← down_pair,k]

inductive Graph (g : V I →L[ℝ] V J) : A I → A J → Prop
  | unit : Graph g (vacuum I) (vacuum J)
  | add {x y a b} : Graph g x a → Graph g y b → Graph g (x+y) (a+b)
  | scale (r : ℝ) {x a} : Graph g x a → Graph g (r • x) (r • a)
  | step (v : V I) {x a} : Graph g x a → Graph g (up v x) (up (g v) a)

namespace Graph
variable {g : V I →L[ℝ] V J} {x : A I} {a : A J}

lemma zero (g : V I →L[ℝ] V J) : Graph g 0 0 := by
  simpa only [zero_smul] using Graph.scale 0 (Graph.unit (g:=g))

lemma sub {y : A I} {b : A J} (p : Graph g x a) (q : Graph g y b) : Graph g (x-y) (a-b) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using p.add (q.scale (-1))

lemma lower (h : Graph g x a) (v : V J) :
    Graph g (down (g.adjoint v) x) (down v a) := by
  induction h with
  | unit => rw [down_vac,down_vac]; exact zero g
  | add _ _ p q => rw [map_add,map_add]; exact p.add q
  | scale r _ p => rw [map_smul,map_smul]; exact p.scale r
  | @step w y b h p =>
    rw [eq_sub_of_add_eq (down_up (g.adjoint v) w y),
        eq_sub_of_add_eq (down_up v (g w) b),g.adjoint_inner_left]
    exact (h.scale ⟪v,g w⟫).sub (p.step w)

lemma vacuum_pair (h : Graph g x a) : ⟪a,vacuum J⟫ = ⟪x,vacuum I⟫ := by
  induction h with
  | unit => rw [vac_norm,vac_norm]
  | add _ _ p q => rw [inner_add_left,inner_add_left,p,q]
  | scale r _ p => rw [real_inner_smul_left,real_inner_smul_left,p]
  | step w _ _ => rw [up_vac_pair,up_vac_pair]

lemma pair (h : Graph g x a) {b : A J} {y : A I} (k : Graph g.adjoint b y) :
    ⟪a,b⟫=⟪x,y⟫ := by
  induction k generalizing x a with
  | unit => exact h.vacuum_pair
  | add _ _ p q => rw [inner_add_right,inner_add_right,p h,q h]
  | scale r _ p => rw [real_inner_smul_right,real_inner_smul_right,p h]
  | step v _ p => rw [← down_pair,← down_pair]; exact p (h.lower v)

lemma total (g : V I →L[ℝ] V J) (x : A I) : ∃ a, Graph g x a := by
  induction x using generated with
  | unit => exact ⟨_,unit⟩
  | add x y h k => exact ⟨_,h.choose_spec.add k.choose_spec⟩
  | scale r x h => exact ⟨_,h.choose_spec.scale r⟩
  | wedge v x h => exact ⟨_,h.choose_spec.step v⟩

lemma unique {b : A J} (h : Graph g x a) (k : Graph g x b) : a=b := by
  apply equal_inner
  intro z
  obtain ⟨w,p⟩ := total g.adjoint z
  rw [h.pair p,k.pair p]

end Graph

end
end RouteEight.Fock

/-! ## FockLift -/

namespace RouteEight.Fock
noncomputable section
open scoped Classical Topology RealInnerProductSpace
open Filter Set
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

def lift (g : V I →L[ℝ] V J) : A I →L[ℝ] A J :=
  make fun s => (Graph.total g (e s)).choose

lemma lift_graph (g : V I →L[ℝ] V J) (x : A I) : Graph g x (lift g x) := by
  induction x using linear_induction with
  | zero => rw [map_zero]; exact Graph.zero g
  | add x y p q => rw [map_add]; exact p.add q
  | scale r x p => rw [map_smul]; exact p.scale r
  | step s => rw [lift,make_e]; exact (Graph.total g _).choose_spec

lemma lift_unit (g : V I →L[ℝ] V J) : lift g (vacuum I) = vacuum J :=
  (lift_graph _ _).unique Graph.unit

lemma lift_up (g : V I →L[ℝ] V J) (v : V I) (x : A I) :
    lift g (up v x) = up (g v) (lift g x) :=
  (lift_graph _ _).unique ((lift_graph _ _).step _)

lemma lift_down (g : V I →L[ℝ] V J) (v : V J) (x : A I) :
    down v (lift g x) = lift g (down (g.adjoint v) x) :=
  ((lift_graph _ _).lower v).unique (lift_graph _ _)

lemma lift_pair (g : V I →L[ℝ] V J) (x : A I) (y : A J) :
    ⟪lift g x,y⟫=⟪x,lift g.adjoint y⟫ :=
  (lift_graph _ _).pair (lift_graph _ _)

lemma lift_adj (g : V I →L[ℝ] V J) : (lift g).adjoint=lift g.adjoint := by
  apply ContinuousLinearMap.ext
  intro y
  apply equal_inner
  intro x
  rw [(lift g).adjoint_inner_left,real_inner_comm,lift_pair,real_inner_comm]

lemma lift_id (x : A I) : lift (ContinuousLinearMap.id ℝ (V I)) x = x := by
  induction x using generated with
  | unit => rw [lift_unit]
  | add a b ha hb => rw [map_add,ha,hb]
  | scale r a ha => rw [map_smul,ha]
  | wedge v a ha => rw [lift_up,ContinuousLinearMap.id_apply,ha]

lemma lift_comp (g : V I →L[ℝ] V J) (h : V J →L[ℝ] V K) (x : A I) :
    lift h (lift g x)=lift (h.comp g) x := by
  induction x using generated with
  | unit => rw [lift_unit,lift_unit,lift_unit]
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | scale r a ha => rw [map_smul,map_smul,map_smul,ha]
  | wedge v a ha => rw [lift_up,lift_up,lift_up,ContinuousLinearMap.comp_apply,ha]

def parity (I : Type) [Fintype I] [LinearOrder I] : A I →L[ℝ] A I :=
  lift (-ContinuousLinearMap.id ℝ (V I))

lemma parity_unit : parity I (vacuum I) = vacuum I := lift_unit _

lemma parity_up (v : V I) (x : A I) : parity I (up v x) = -up v (parity I x) := by
  rw [parity,lift_up,neg_apply,ContinuousLinearMap.id_apply,map_neg,neg_apply]

lemma parity_sq (x : A I) : parity I (parity I x) = x := by
  rw [parity,lift_comp]
  rw [show (-ContinuousLinearMap.id ℝ (V I)).comp (-ContinuousLinearMap.id ℝ (V I)) =
    ContinuousLinearMap.id ℝ (V I) from by ext; simp,lift_id]

end
end RouteEight.Fock

/-! ## FockWedge -/

namespace RouteEight.Fock
noncomputable section
open scoped Classical Topology RealInnerProductSpace
open Filter Set
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

def RightAction (x : A I) (T : A I →L[ℝ] A I) : Prop :=
  T (vacuum I) = x ∧ ∀ v y, T (up v y) = up v (T y)

lemma right_exists (x : A I) : ∃ T, RightAction x T := by
  induction x using generated with
  | unit => exact ⟨ContinuousLinearMap.id ℝ _,rfl,fun _ _ => rfl⟩
  | add x y hx hy =>
    obtain ⟨P,a,b⟩ := hx
    obtain ⟨Q,c,d⟩ := hy
    exact ⟨P+Q,by rw [add_apply,a,c],fun v z => by rw [add_apply,b,d,add_apply,map_add]⟩
  | scale r x h =>
    obtain ⟨P,a,b⟩ := h
    exact ⟨r • P,by rw [smul_apply,a],fun v z => by rw [smul_apply,b,smul_apply,map_smul]⟩
  | wedge v x h =>
    obtain ⟨P,a,b⟩ := h
    refine ⟨(up v).comp (P.comp (parity I)),?_,?_⟩
    · simp only [ContinuousLinearMap.comp_apply,parity_unit,a]
    intro w z
    simp only [ContinuousLinearMap.comp_apply,parity_up,map_neg,b]
    rw [up_up,neg_neg]

def right : A I →L[ℝ] A I →L[ℝ] A I :=
  make (fun s => (right_exists (e s)).choose)

lemma right_action (x : A I) : RightAction x (right x) := by
  induction x using linear_induction with
  | zero => simp [RightAction]
  | add x y h k =>
    rw [map_add]
    exact ⟨by rw [add_apply,h.1,k.1],fun v z => by
      rw [add_apply,h.2,k.2,add_apply,map_add]⟩
  | scale r x h =>
    rw [map_smul]
    exact ⟨by rw [smul_apply,h.1],fun v z => by rw [smul_apply,h.2,smul_apply,map_smul]⟩
  | step s =>
    rw [right,make_e]
    exact (right_exists _).choose_spec

def wedge : A I →L[ℝ] A I →L[ℝ] A I := right.flip

lemma unit_wedge (x : A I) : wedge (vacuum I) x = x := (right_action x).1

lemma up_wedge (v : V I) (x y : A I) : wedge (up v x) y = up v (wedge x y) :=
  (right_action y).2 v x

lemma wedge_unit (x : A I) : wedge x (vacuum I) = x := by
  induction x using generated with
  | unit => rw [unit_wedge]
  | add x y h k => rw [map_add,add_apply,h,k]
  | scale r x h => rw [map_smul,smul_apply,h]
  | wedge v x h => rw [up_wedge,h]

lemma wedge_assoc (x y z : A I) : wedge (wedge x y) z = wedge x (wedge y z) := by
  induction x using generated with
  | unit => rw [unit_wedge,unit_wedge]
  | add x y h k => simp only [map_add,add_apply,h,k]
  | scale r x h => simp only [map_smul,smul_apply,h]
  | wedge v x h => rw [up_wedge,up_wedge,up_wedge,h]

lemma lift_wedge (g : V I →L[ℝ] V J) (x y : A I) :
    lift g (wedge x y) = wedge (lift g x) (lift g y) := by
  induction x using generated with
  | unit => rw [unit_wedge,lift_unit,unit_wedge]
  | add x y h k => simp only [map_add,add_apply,h,k]
  | scale r x h => simp only [map_smul,smul_apply,h]
  | wedge v x h => rw [up_wedge,lift_up,lift_up,up_wedge,h]

lemma parity_wedge (x y : A I) :
    parity I (wedge x y) = wedge (parity I x) (parity I y) := lift_wedge _ _ _

lemma wedge_up (x : A I) (v : V I) (y : A I) :
    wedge x (up v y) = up v (wedge (parity I x) y) := by
  induction x using generated with
  | unit => rw [unit_wedge,parity_unit,unit_wedge]
  | add x y h k => simp only [map_add,add_apply,h,k]
  | scale r x h => simp only [map_smul,smul_apply,h]
  | wedge w x h => rw [up_wedge,h,parity_up,map_neg,neg_apply,up_wedge,map_neg,up_up]

lemma down_wedge (v : V I) (x y : A I) :
    down v (wedge x y) = wedge (down v x) y + wedge (parity I x) (down v y) := by
  induction x using generated with
  | unit => simp only [unit_wedge,down_vac,parity_unit,map_zero,zero_apply,zero_add]
  | add x z h k =>
    simp only [map_add,add_apply,h,k]
    rw [add_add_add_comm]
  | scale r x h => simp only [map_smul,smul_apply,h,smul_add]
  | wedge w x h =>
    rw [up_wedge,eq_sub_of_add_eq (down_up v w _),h,map_add,
      eq_sub_of_add_eq (down_up v w x),map_sub,sub_apply,map_smul,smul_apply,
      up_wedge,parity_up,map_neg,neg_apply,up_wedge,sub_add_eq_sub_sub,← sub_eq_add_neg]

end
end RouteEight.Fock

/-! ## FockDerive -/

namespace RouteEight.Fock
noncomputable section
open scoped Classical Topology RealInnerProductSpace
open Filter Set
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

def act (g : V I →L[ℝ] V I) : A I →L[ℝ] A I :=
  ∑ i, (up (g (e i))).comp (down (e i))

lemma act_apply (g : V I →L[ℝ] V I) (x : A I) :
    act g x=∑ i, up (g (e i)) (down (e i) x) := by
  simp only [act,sum_apply,ContinuousLinearMap.comp_apply]

lemma act_unit (g : V I →L[ℝ] V I) : act g (vacuum I) = 0 := by
  simp only [act_apply,down_vac,map_zero,Finset.sum_const_zero]

lemma act_up (g : V I →L[ℝ] V I) (v : V I) (x : A I) :
    act g (up v x) = up (g v) x + up v (act g x) := by
  have row (i : I) : up (g (e i)) (down (e i) (up v x)) =
      v i • up (g (e i)) x + up v (up (g (e i)) (down (e i) x)) := by
    rw [eq_sub_of_add_eq (down_up _ _ _),e_inner,map_sub,map_smul,
      up_up,sub_neg_eq_add]
  rw [act_apply,act_apply]
  simp only [row,Finset.sum_add_distrib,← map_sum]
  congr 1
  have f := congrArg (fun u => up u x) (map_sum_e g v)
  simpa only [map_sum,sum_apply,map_smul,smul_apply] using f

lemma down_act (g : V I →L[ℝ] V I) (v : V I) (x : A I) :
    down v (act g x) = down (g.adjoint v) x + act g (down v x) := by
  have row (i : I) : down v (up (g (e i)) (down (e i) x)) =
      (g.adjoint v) i • down (e i) x + up (g (e i)) (down (e i) (down v x)) := by
    rw [eq_sub_of_add_eq (down_up _ _ _),← g.adjoint_inner_left,inner_e,
      down_down,map_neg,sub_neg_eq_add]
  rw [act_apply,map_sum,act_apply]
  simp only [row,Finset.sum_add_distrib]
  congr 1
  have f := congrArg (fun u => down u x) (e_sum (g.adjoint v))
  simpa only [map_sum,sum_apply,map_smul,smul_apply] using f

lemma act_pair (g : V I →L[ℝ] V I) (x y : A I) :
    ⟪act g x,y⟫ = ⟪x,act g.adjoint y⟫ := by
  induction x using generated generalizing y with
  | unit =>
    rw [act_unit,inner_zero_left,act_apply,inner_sum]
    exact (Finset.sum_eq_zero fun i _ => by rw [← down_pair,down_vac,inner_zero_left]).symm
  | add a b ha hb => rw [map_add,inner_add_left,inner_add_left,ha,hb]
  | scale r a ha => rw [map_smul,real_inner_smul_left,real_inner_smul_left,ha]
  | wedge v a ha =>
    rw [act_up,inner_add_left,up_pair,up_pair,up_pair,down_act,
      ContinuousLinearMap.adjoint_adjoint,inner_add_right,ha]


lemma act_wedge (g : V I →L[ℝ] V I) (x y : A I) :
    act g (wedge x y) = wedge (act g x) y + wedge x (act g y) := by
  induction x using generated with
  | unit => simp only [unit_wedge,act_unit,map_zero,zero_apply,zero_add]
  | add a b ha hb =>
    simp only [map_add,add_apply,ha,hb]
    rw [add_add_add_comm]
  | scale r a ha => simp only [map_smul,smul_apply,ha,smul_add]
  | wedge v a ha =>
    rw [up_wedge,act_up,ha,map_add,act_up,map_add,add_apply,
        up_wedge,up_wedge,up_wedge,add_assoc]

def number (I : Type) [Fintype I] [LinearOrder I] : A I →L[ℝ] A I :=
  act (ContinuousLinearMap.id ℝ _)

lemma number_up (v : V I) (x : A I) :
    number I (up v x) = up v x + up v (number I x) := act_up _ _ _

lemma number_e (s : Finset I) : number I (e s) = (s.card:ℝ) • e s := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,Nat.cast_zero,zero_smul]
    exact act_unit _
  | @insert i s h ih =>
    have z : e (insert i s)=phase i s • up (e i) (e s) := by
      rw [up_e,create_e,if_neg h,smul_smul,phase_sq,one_smul]
    rw [z,map_smul,number_up,ih,map_smul,Finset.card_insert_of_notMem h,
      Nat.cast_add,Nat.cast_one,add_smul,one_smul,smul_add,smul_comm,add_comm]

end
end RouteEight.Fock

/-! ## FockGrade -/

namespace RouteEight.Fock
noncomputable section
open scoped Classical Topology RealInnerProductSpace
open Filter Set
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

lemma lift_number (f : V I →L[ℝ] V J) (x : A I) :
    number J (lift f x)=lift f (number I x) := by
  induction x using generated with
  | unit => rw [lift_unit,number,act_unit,number,act_unit,map_zero]
  | add a b ha hb => simp only [map_add,ha,hb]
  | scale r a ha => simp only [map_smul,ha]
  | wedge v a ha => rw [lift_up,number_up,ha,number_up,map_add,lift_up,lift_up]

lemma act_lift {f : V I →L[ℝ] V J} {g : V J →L[ℝ] V J} (h : ∀ v, g (f v)=f v) (x : A I) :
    act g (lift f x) = number J (lift f x) := by
  induction x using generated with
  | unit => rw [lift_unit,act_unit,number,act_unit]
  | add a b ha hb => simp only [map_add,ha,hb]
  | scale r a ha => simp only [map_smul,ha]
  | wedge v a ha => rw [lift_up,act_up,ha,h,number_up]

lemma number_coord (x : A I) (s : Finset I) : number I x s=(s.card:ℝ)*x s := by
  rw [← inner_e,number,act_pair,ContinuousLinearMap.adjoint_id,
    ← number,number_e,real_inner_smul_right,inner_e]

def Grade (p : ℕ) (x : A I) : Prop := number I x = (p:ℝ) • x

variable {x y : A I} {p q : ℕ}

lemma Grade.lifted (hx : Grade p x) (f : V I →L[ℝ] V J) :
    Grade p (lift f x) := by
  rw [Grade,lift_number,hx,map_smul]

lemma Grade.add (hx : Grade p x) (hy : Grade p y) : Grade p (x+y) := by
  rw [Grade,map_add,hx,hy,smul_add]

lemma Grade.mul (hx : Grade p x) (r : ℝ) : Grade p (r • x) := by
  rw [Grade,map_smul,hx,smul_comm]

lemma Grade.up (hx : Grade p x) (v : V I) : Grade (p+1) (up v x) := by
  rw [Grade,number_up,hx,map_smul,Nat.cast_add,Nat.cast_one,add_smul,one_smul,add_comm]

lemma Grade.wedge (hx : Grade p x) (hy : Grade q y) : Grade (p+q) (wedge x y) := by
  change act _ _ = _
  rw [act_wedge,← number,hx,hy,map_smul,smul_apply,map_smul,Nat.cast_add,add_smul]

lemma Grade.coord (hx : Grade p x) {s : Finset I} (h : s.card≠p) : x s=0 := by
  have a := congrArg (fun z : A I => z s) hx
  change number I x s = (p:ℝ) * x s at a
  rw [number_coord] at a
  exact (mul_eq_mul_right_iff.mp a).resolve_left (fun e => h (Nat.cast_injective (R:=ℝ) e))


lemma parity_e (s : Finset I) : parity I (e s)=(-1:ℝ)^s.card • e s := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.card_empty,pow_zero,one_smul]; exact parity_unit
  | @insert i s h ih =>
    have z : e (insert i s)=phase i s • up (e i) (e s) := by
      rw [up_e,create_e,if_neg h,smul_smul,phase_sq,one_smul]
    rw [z,map_smul,parity_up,ih,map_smul,Finset.card_insert_of_notMem h,
      pow_succ,mul_neg_one,neg_smul,smul_neg,smul_comm]

lemma Grade.sign (hx : Grade p x) : parity I x=(-1:ℝ)^p • x := by
  rw [← e_sum x,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : s.card=p
  · rw [map_smul,parity_e,h,smul_comm]
  rw [hx.coord h,zero_smul,map_zero,smul_zero]

end
end RouteEight.Fock

/-! ## FockRaise -/

namespace RouteEight.Fock
noncomputable section
open scoped Classical Topology RealInnerProductSpace
open Filter Set
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

def raise (g : V I →L[ℝ] V I) : A I →L[ℝ] A I :=
  (2:ℝ)⁻¹ • (∑ i, (up (e i)).comp (up (g (e i))))

lemma raise_apply (g : V I →L[ℝ] V I) (x : A I) :
    raise g x = (2:ℝ)⁻¹ • (∑ i, up (e i) (up (g (e i)) x)) := by
  simp only [raise,smul_apply,sum_apply,ContinuousLinearMap.comp_apply]

lemma raise_up (g : V I →L[ℝ] V I) (v : V I) (x : A I) :
    raise g (up v x)=up v (raise g x) := by
  rw [raise_apply,raise_apply,map_smul,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [up_up (g (e i)),map_neg,up_up (e i),neg_neg]

lemma raise_wedge (g : V I →L[ℝ] V I) (x y : A I) :
    raise g (wedge x y)= wedge (raise g x) y := by
  rw [raise_apply,raise_apply,map_smul,smul_apply,map_sum,sum_apply]
  simp only [up_wedge]

lemma raise_left (g : V I →L[ℝ] V I) (x : A I) :
    raise g x = wedge (raise g (vacuum I)) x := by
  rw [← raise_wedge,unit_wedge]

lemma vacuum_lower (g : V I →L[ℝ] V I) :
    (raise g).adjoint (vacuum I) = 0 := by
  apply equal_inner
  intro z
  rw [(raise g).adjoint_inner_left,real_inner_comm,raise_apply,real_inner_smul_left,
    sum_inner,inner_zero_left]
  simp only [up_vac_pair,Finset.sum_const_zero,mul_zero]

variable {g : V I →L[ℝ] V I}

lemma down_raise (sk : g.adjoint= -g) (v : V I) (x : A I) :
    down v (raise g x) = up (g v) x + raise g (down v x) := by
  have z (i : I) : down v (up (e i) (up (g (e i)) x)) =
      v i • up (g (e i)) x + (g v) i • up (e i) x + up (e i) (up (g (e i)) (down v x)) := by
    rw [eq_sub_of_add_eq (down_up v (e i) _),eq_sub_of_add_eq (down_up v (g (e i)) x),
      map_sub,map_smul,sub_sub_eq_add_sub,inner_e,← g.adjoint_inner_left,
      inner_e,sk,neg_apply,PiLp.neg_apply,neg_smul,sub_neg_eq_add,
      add_right_comm]
  rw [raise_apply,map_smul,map_sum,raise_apply]
  simp only [z,Finset.sum_add_distrib,smul_add]
  have a : (∑ i, v i • up (g (e i)) x) = up (g v) x := by
    simpa only [map_sum,sum_apply,map_smul,smul_apply] using
      congrArg (fun u => up u x) (map_sum_e g v)
  have b : (∑ i, (g v) i • up (e i) x) = up (g v) x := by
    simpa only [map_sum,sum_apply,map_smul,smul_apply] using
      congrArg (fun u => up u x) (e_sum (g v))
  rw [a,b,← smul_add,← two_smul ℝ,inv_smul_smul₀ (two_ne_zero (α:=ℝ))]

lemma lower_up (sk : g.adjoint = -g) (v : V I) (x : A I) :
    (raise g).adjoint (up v x) = down (g v) x + up v ((raise g).adjoint x) := by
  apply equal_inner
  intro z
  rw [(raise g).adjoint_inner_left,up_pair,down_raise sk,inner_add_right,
    inner_add_left,down_pair,up_pair,(raise g).adjoint_inner_left]

end
end RouteEight.Fock

/-! ## AdjShift -/

namespace RouteEight.Adjacent
noncomputable section
open scoped Classical Topology RealInnerProductSpace
open Filter Set
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A family of pullbacks and the defect of the invariant inner product.
The defect vanishes to order one on the whole Hilbert space, even where
the pullback has no derivative. -/
structure Shift (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  move : ℝ → H →L[ℝ] H
  init : ∀ x, move 0 x = x
  defect : ℝ → H → H
  flat : ∀ x, defect 0 x = 0
  rate : H →L[ℝ] H
  speed : ∀ x, HasDerivAt (fun t => defect t x) (rate x) 0
  balance : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x y,
    ⟪move t x + defect t x,move t y⟫ = ⟪x,y⟫

namespace Shift
variable (F : Shift H) {S : Submodule ℝ H} [S.HasOrthogonalProjection] {x y : H}

def preserves (S : Submodule ℝ H) : Prop :=
  ∀ᶠ t in 𝓝 (0 : ℝ), ∀ z, z ∈ S ↔ ∃ v ∈ S, F.move t v = z

def regular (x : H) : Prop := DifferentiableAt ℝ (fun t => F.move t x) 0

def velocity (x : H) := deriv (fun t => F.move t x) 0

omit [CompleteSpace H] in
theorem velocity_pair (hx : F.regular x) (hy : F.regular y) :
    ⟪F.velocity x,y⟫ = ⟪x,-F.velocity y⟫ - ⟪F.rate x,y⟫ := by
  have d := HasDerivAt.inner ℝ (hx.hasDerivAt.add (F.speed x)) hy.hasDerivAt
  have k := d.unique ((hasDerivAt_const (0:ℝ) ⟪x,y⟫).congr_of_eventuallyEq
    (F.balance.mono fun _ h => h x y))
  simp only [Pi.add_apply,F.init,F.flat,add_zero,inner_add_left] at k
  rw [inner_neg_right,eq_sub_iff_add_eq]
  exact (neg_eq_iff_add_eq_zero.mpr k).symm

omit [CompleteSpace H] in
theorem residual_eq (inv : F.preserves S) (x : H) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      F.move t (x - S.starProjection x) =
        F.move t x - S.starProjection (F.move t x) - S.starProjection (F.defect t (x - S.starProjection x)) := by
  filter_upwards [inv,F.balance] with t ht hm
  have e : S.starProjection (F.move t (x - S.starProjection x) + F.defect t (x - S.starProjection x)) = 0 := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero S.zero_mem
    intro v hv
    obtain ⟨u,hu,rfl⟩ := (ht v).mp hv
    rw [sub_zero,hm]
    exact Submodule.starProjection_inner_eq_zero _ _ hu
  have p : S.starProjection (F.move t (S.starProjection x)) = F.move t (S.starProjection x) :=
    Submodule.starProjection_eq_self_iff.mpr
      ((ht _).mpr ⟨_,S.starProjection_apply_mem x,rfl⟩)
  rw [map_add,map_sub,map_sub,p,sub_add_eq_add_sub,sub_eq_zero] at e
  rw [map_sub,← e,sub_add_eq_sub_sub]

omit [CompleteSpace H] in
theorem residual_speed (inv : F.preserves S) (hx : F.regular x) :
    HasDerivAt (fun t => F.move t (x - S.starProjection x))
      (F.velocity x - S.starProjection (F.velocity x) -
       S.starProjection (F.rate (x - S.starProjection x))) 0 := by
  have p := (S.starProjection.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hx.hasDerivAt
  have q := (S.starProjection.hasFDerivAt).comp_hasDerivAt (0 : ℝ)
    (F.speed (x - S.starProjection x))
  exact ((hx.hasDerivAt.sub p).sub q).congr_of_eventuallyEq (F.residual_eq inv x)

end Shift


variable {I : Type} {F : I → Shift H} {S : Submodule ℝ H} [S.HasOrthogonalProjection]
    {x y : H}

def First (F : I → Shift H) (x : H) : Prop :=
  ∀ i, (F i).regular x

def Second (F : I → Shift H) (x : H) : Prop :=
  First F x ∧ ∀ i, First F ((F i).velocity x)

def Preserves (F : I → Shift H) (A : H →L[ℝ] H) : Prop :=
  ∀ x, First F x → First F (A x)

def Invariant (F : I → Shift H) (S : Submodule ℝ H) := ∀ i, (F i).preserves S

omit [CompleteSpace H] in
lemma First.sub (hx : First F x) (hy : First F y) : First F (x-y) := by
  intro i
  simp only [Shift.regular,map_sub]
  exact (hx i).sub (hy i)

omit [CompleteSpace H] in
lemma First.add (hx : First F x) (hy : First F y) : First F (x+y) := by
  intro i
  simp only [Shift.regular,map_add]
  exact (hx i).add (hy i)

omit [CompleteSpace H] in
lemma Invariant.residual (h : Invariant F S) (hx : First F x) :
    First F (x-S.starProjection x) :=
  fun i => ((F i).residual_speed (h i) (hx i)).differentiableAt

omit [CompleteSpace H] in
lemma Invariant.project (h : Invariant F S) : Preserves F S.starProjection := by
  intro x hx
  simpa only [sub_sub_cancel] using hx.sub (h.residual hx)

omit [CompleteSpace H] in
theorem second_residual (h : Invariant F S) (r : ∀ i, Preserves F (F i).rate)
    (hx : Second F x) : Second F (x-S.starProjection x) := by
  have k := h.residual hx.1
  refine ⟨k,fun i => ?_⟩
  rw [Shift.velocity,((F i).residual_speed (h i) (hx.1 i)).deriv]
  exact (h.residual (hx.2 i)).sub (h.project _ (r i _ k))

end
end RouteEight.Adjacent

/-! ## AdjExact -/

namespace RouteEight.Adjacent
noncomputable section
open scoped Classical Topology RealInnerProductSpace
open Filter Set
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

variable {I W : Type} {F : I → Shift H} {x y : H} {D : H → H} {e d : W → H}

/-- The Hilbert closure of the exact forms, without any closed range theorem. -/
def exactPart (d : W → H) : Submodule ℝ H :=
  (Submodule.span ℝ (range d)).topologicalClosure

omit [CompleteSpace H] in
lemma exact_mem (d : W → H) (w : W) : d w ∈ exactPart d :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self w))

omit [CompleteSpace H] in
lemma exact_minimal (d : W → H) (S : Submodule ℝ H) (s : IsClosed (S : Set H))
    (h : ∀ w, d w ∈ S) : exactPart d ≤ S :=
  Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr (by
    rintro _ ⟨w,rfl⟩
    exact h w)) s

omit [CompleteSpace H] in
lemma exact_orthogonal (h : ∀ w, ⟪d w,y⟫ = 0) (hx : x ∈ exactPart d) :
    ⟪x,y⟫ = 0 := by
  let N := (innerSL ℝ y).ker
  have m : exactPart d ≤ N := by
    apply exact_minimal _ _ (innerSL ℝ y).isClosed_ker
    intro w
    change ⟪y,d w⟫ = 0
    rw [real_inner_comm,h]
  have k : ⟪y,x⟫ = 0 := m hx
  rwa [real_inner_comm] at k

omit [CompleteSpace H] in
lemma exact_lift (A : H →L[ℝ] H) (h : ∀ w, A (d w) ∈ exactPart d)
    (hx : x ∈ exactPart d) : A x ∈ exactPart d := by
  let N := (exactPart d).comap A.toLinearMap
  have s : IsClosed (N : Set H) :=
    (Submodule.isClosed_topologicalClosure _).preimage A.continuous
  exact exact_minimal d N s h hx

lemma exact_project (d : W → H) : (exactPart d).HasOrthogonalProjection := by
  unfold exactPart
  infer_instance


end
end RouteEight.Adjacent

/-! ## AdjReduced -/

namespace RouteEight.Adjacent
noncomputable section
open scoped Classical Topology RealInnerProductSpace
open Filter Set
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

variable {I W : Type} {F : I → Shift H} {x y : H} {D : H → H} {e d : W → H}
    {L : H →L[ℝ] H} {S : Submodule ℝ H}

def weight (L : H →L[ℝ] H) : H →L[ℝ] H :=
  L.adjoint.comp L - L.comp L.adjoint


end
end RouteEight.Adjacent

/-! ## FockWeight -/

namespace RouteEight.Fock
noncomputable section
open scoped Classical Topology RealInnerProductSpace
open Filter Set
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

open RouteEight.Adjacent

variable {p g : V I →L[ℝ] V I}

def mass (g : V I →L[ℝ] V I) : ℝ := (2:ℝ)⁻¹ * ∑ i, ⟪g (e i),g (e i)⟫

lemma lower_vacuum (sk : g.adjoint = -g) (v : V I) :
    (raise g).adjoint (up v (vacuum I)) = 0 := by
  rw [lower_up sk,down_vac,vacuum_lower,map_zero,add_zero]

lemma weight_vacuum (sk : g.adjoint = -g) :
    weight (raise g) (vacuum I) = mass g • vacuum I := by
  rw [weight,sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    vacuum_lower,map_zero,sub_zero,raise_apply,map_smul,map_sum,mass,mul_smul,
    Finset.sum_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [lower_up sk,lower_vacuum sk,map_zero,add_zero,
    eq_sub_of_add_eq (down_up _ _ _),down_vac,map_zero,sub_zero]

lemma weight_up (sk : g.adjoint = -g) (sq : ∀ v, g (g v) = -p v) (v : V I) (x : A I) :
    weight (raise g) (up v x) = up v (weight (raise g) x) - up (p v) x := by
  simp only [weight,sub_apply,ContinuousLinearMap.comp_apply,raise_up,lower_up sk,
    down_raise sk,sq,map_neg,neg_apply,map_add,map_sub]
  abel

lemma weight_formula (sk : g.adjoint = -g) (sq : ∀ v, g (g v) = -p v) (x : A I) :
    weight (raise g) x = mass g • x - act p x := by
  induction x using generated with
  | unit => rw [weight_vacuum sk,act_unit,sub_zero]
  | add a b ha hb =>
    rw [map_add,map_add,ha,hb,smul_add,sub_add_sub_comm]
  | scale r a ha => rw [map_smul,map_smul,ha,smul_sub,smul_comm]
  | wedge v a ha =>
    rw [weight_up sk sq,ha,map_sub,map_smul,act_up,sub_sub,add_comm (up v (act p a))]


end
end RouteEight.Fock

/-! ## AdjMean -/

namespace RouteEight.Adjacent
noncomputable section
open scoped Classical Topology
open Filter Set

section Compact
variable {Z : Type} [TopologicalSpace Z] [CompactSpace Z]

lemma drops (S : Submodule ℝ C(Z,ℝ)) (h : ∀ f ∈ S, ∃ z, f z ≤ 0) :
    ‖S.mkQ (1 : C(Z,ℝ))‖ = 1 := by
  apply le_antisymm
  · apply (Submodule.Quotient.norm_mk_le S _).trans
    exact (ContinuousMap.norm_le _ zero_le_one).mpr fun z => by simp
  by_contra! bad
  obtain ⟨f,hf,lt⟩ := Submodule.Quotient.norm_mk_lt (S.mkQ (1 : C(Z,ℝ))) (sub_pos.mpr bad)
  rw [add_sub_cancel] at lt
  have mem : 1-f ∈ S := by
    apply (Submodule.Quotient.mk_eq_zero S).mp
    change S.mkQ _ = 0
    rw [map_sub,show S.mkQ f=S.mkQ 1 from hf,sub_self]
  obtain ⟨z,hz⟩ := h _ mem
  change 1 - f z ≤ 0 at hz
  exact (not_le.mpr lt) ((sub_nonpos.mp hz).trans ((le_abs_self _).trans (f.norm_coe_le_norm z)))

lemma average (S : Submodule ℝ C(Z,ℝ)) (h : ∀ f ∈ S, ∃ z, f z ≤ 0) :
    ∃ m : C(Z,ℝ) →ₗ[ℝ] ℝ, m 1=1 ∧ (∀ f ∈ S, m f=0) ∧
      ∀ f : C(Z,ℝ), (∀ z, 0 ≤ f z) → 0 ≤ m f := by
  have a := drops S h
  obtain ⟨g,norm,unit⟩ := exists_dual_vector ℝ (S.mkQ (1 : C(Z,ℝ))) (by rw [a]; exact one_ne_zero)
  let m := g.toLinearMap.comp S.mkQ
  have u : m 1 = 1 := unit.trans a
  refine ⟨m,u,?_,?_⟩
  · intro f hf
    change g (S.mkQ f) = 0
    rw [show S.mkQ f=0 from (Submodule.Quotient.mk_eq_zero S).mpr hf,map_zero]
  intro f nonneg
  let b := ‖f‖ • (1 : C(Z,ℝ)) - f
  have bound : ‖b‖ ≤ ‖f‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro z
    change ‖‖f‖ * (1:ℝ) - f z‖ ≤ ‖f‖
    rw [mul_one,Real.norm_eq_abs,abs_of_nonneg
      (sub_nonneg.mpr ((le_abs_self _).trans (f.norm_coe_le_norm z)))]
    exact sub_le_self _ (nonneg z)
  have lm : m b ≤ ‖f‖ := by
    have gg := g.le_opNorm (S.mkQ b)
    rw [norm,one_mul] at gg
    exact (le_abs_self _).trans (gg.trans ((Submodule.Quotient.norm_mk_le S b).trans bound))
  rw [show b=‖f‖ • (1 : C(Z,ℝ))-f from rfl,map_sub,map_smul,u,smul_eq_mul,mul_one] at lm
  linarith
end Compact

structure Mean {E : Type} [TopologicalSpace E] (X : Set E) where
  val : (E → ℝ) →ₗ[ℝ] ℝ
  unit : val 1=1
  positive : ∀ f, ContinuousOn f X → (∀ x ∈ X, 0 ≤ f x) → 0 ≤ val f

variable {E : Type} [TopologicalSpace E] {X : Set E}

def seen (X : Set E) (S : Submodule ℝ (E → ℝ)) : Submodule ℝ C(↥X,ℝ) where
  carrier := {f | ∃ s ∈ S, ∀ x : X, f x=s x}
  zero_mem' := ⟨0,S.zero_mem,fun _ => rfl⟩
  add_mem' := by
    rintro a b ⟨s,hs,hu⟩ ⟨t,ht,hv⟩
    exact ⟨s+t,S.add_mem hs ht,fun z => congrArg₂ (·+·) (hu z) (hv z)⟩
  smul_mem' := by
    rintro r a ⟨s,hs,hu⟩
    exact ⟨r • s,S.smul_mem _ hs,fun z => congrArg (r • ·) (hu z)⟩

theorem has_mean (c : IsCompact X) (S : Submodule ℝ (E → ℝ))
    (h : ∀ f ∈ S, ∃ z ∈ X, f z ≤ 0) :
    ∃ m : Mean X, ∀ f ∈ S, ContinuousOn f X → m.val f=0 := by
  have _ : CompactSpace X := isCompact_iff_compactSpace.mp c
  have p : ∀ f ∈ seen X S, ∃ z, f z ≤ 0 := by
    rintro f ⟨g,hg,e⟩
    obtain ⟨z,hz,v⟩ := h g hg
    exact ⟨⟨z,hz⟩, (e ⟨z,hz⟩).trans_le v⟩
  obtain ⟨m,u,k,a⟩ := average _ p
  let i : C(↥X,ℝ) →ₗ[ℝ] (↥X → ℝ) :=
    { toFun := fun f => f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let r : (E → ℝ) →ₗ[ℝ] (↥X → ℝ) :=
    { toFun := fun f z => f z
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨j,e⟩ := i.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (fun _ _ h => ContinuousMap.ext (congrFun h)))
  have e' (f : C(↥X,ℝ)) : j (i f) = f := DFunLike.congr_fun e f
  let v := m.comp (j.comp r)
  have obs (f : E → ℝ) (hf : ContinuousOn f X) :
      v f = m ⟨_,continuousOn_iff_continuous_domRestrict.mp hf⟩ :=
    congrArg m (e' ⟨_,continuousOn_iff_continuous_domRestrict.mp hf⟩)
  refine ⟨⟨v,?_,?_⟩,?_⟩
  · exact (obs 1 continuousOn_const).trans u
  · intro f hc hp
    rw [obs _ hc]
    exact a _ fun z => hp _ z.2
  intro f hf hc
  exact (obs _ hc).trans (k _ ⟨f,hf,fun _ => rfl⟩)

end
end RouteEight.Adjacent

/-! ## AdjDivergence -/

namespace RouteEight.Adjacent
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter MeasureTheory Metric RouteEight.Fock
variable {I : Type} [Fintype I]

abbrev Der {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (f : E → B) := fderiv ℝ f

def divergence (W : V I → V I) (x : V I) : ℝ := ∑ i, Der W x (e i) i

variable {W : V I → V I} {k : V I → ℝ}

lemma continuous_div (s : ContDiff ℝ ∞ W) : Continuous (divergence W) := by
  apply continuous_finsetSum
  intro i _
  exact (EuclideanSpace.proj (𝕜:=ℝ) i).continuous.comp
    ((s.continuous_fderiv (by simp)).clm_apply continuous_const)

lemma weighted_divergence (s : ContDiff ℝ ∞ W) (f : ContDiff ℝ ∞ k)
    (c : HasCompactSupport k) (orth : ∀ y, Der k y (W y) = 0) :
    (∫ y, k y * divergence W y) = 0 := by
  let w := fun i x => W x i
  have h (i : I) : ContDiff ℝ ∞ (w i) :=
    (EuclideanSpace.proj (𝕜:=ℝ) i).contDiff.comp s
  have g (i : I) (x : V I) : Der (w i) x (e i) = Der W x (e i) i := by
    have a := (EuclideanSpace.proj (𝕜:=ℝ) i).hasFDerivAt.comp x
      (s.differentiable (by simp) x).hasFDerivAt
    exact DFunLike.congr_fun a.fderiv (e i)
  have a (i : I) : Integrable (fun x => Der k x (e i) * w i x) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact ((f.continuous_fderiv (by simp)).clm_apply continuous_const).mul (h i).continuous
    exact HasCompactSupport.mul_right
      ((c.fderiv ℝ).comp_left (g:=fun l : V I →L[ℝ] ℝ => l (e i)) rfl)
  have b (i : I) : Integrable (fun x => k x * Der (w i) x (e i)) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact f.continuous.mul (((h i).continuous_fderiv (by simp)).clm_apply continuous_const)
    exact c.mul_right
  have part (i : I) : (∫ x, k x * Der (w i) x (e i)) = -(∫ x, Der k x (e i) * w i x) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (a i) (b i)
      ((f.continuous.mul (h i).continuous).integrable_of_hasCompactSupport c.mul_right)
      (fun x _ => f.differentiable (by simp) x) (fun x _ => (h i).differentiable (by simp) x)
  have z (x) : (∑ i, Der k x (e i) * w i x) = 0 := by
    rw [← orth x,← map_sum_e (Der k x) (W x)]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp only [divergence,← g,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => b i)]
  simp only [part,Finset.sum_neg_distrib,← integral_finsetSum _ (fun i _ => a i),z,
    integral_zero,neg_zero]


structure Tube (X : Set (V I)) (r : V I → V I) : Prop where
  compact : IsCompact X
  nonempty : X.Nonempty
  smooth : ContDiff ℝ ∞ r
  near : ∀ x ∈ X, ∀ᶠ y in 𝓝 x, r y ∈ X ∧ ∀ z ∈ X, dist y (r y) ≤ dist y z

namespace Tube
variable {X : Set (V I)} {r : V I → V I} {x y : V I} (t : Tube X r)

include t in
lemma fix (hx : x ∈ X) : r x = x := by
  have h := (t.near x hx).self_of_nhds.2 x hx
  rw [dist_self,dist_le_zero] at h
  exact h.symm

include t in
lemma orth (p : ∀ z ∈ X, dist y (r y) ≤ dist y z)
    (near : ∀ᶠ u in 𝓝 x, r u ∈ X) (eq : r x=r y) (v : V I) :
    ⟪y-r y,Der r x v⟫=0 := by
  have low : IsLocalMin (fun z => ‖y-r z‖^2) x := by
    filter_upwards [near] with z hz
    rw [eq,← dist_eq_norm,← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (p _ hz) _
  have a := ((t.smooth.differentiable (by simp) x).hasFDerivAt.const_sub y).norm_sq
  have b := DFunLike.congr_fun (a.fderiv.symm.trans low.fderiv_eq_zero) v
  simp only [smul_apply,ContinuousLinearMap.comp_apply,zero_apply,
    neg_apply,innerSL_apply_apply,inner_neg_right,eq] at b
  change ⟪y-r y,fderiv ℝ r x v⟫=0
  simpa only [two_smul,add_self_eq_zero,neg_eq_zero] using b

include t in
lemma near_normal (x : V I) (hx : x ∈ X) :
    ∀ᶠ y in 𝓝 x, r y ∈ X ∧ (∀ z ∈ X, dist y (r y) ≤ dist y z) ∧
      (∀ v, ⟪y-r y,Der r y v⟫=0) ∧ ∀ v, ⟪y-r y,Der r (r y) v⟫=0 := by
  filter_upwards [eventually_eventually_nhds.mpr (t.near _ hx)] with y hy
  obtain ⟨m,n⟩ := hy.self_of_nhds
  exact ⟨m,n,t.orth n (hy.mono fun _ h => h.1) rfl,
    t.orth n ((t.near _ m).mono fun _ h => h.1) (t.fix m)⟩
end Tube

end
end RouteEight.Adjacent

/-! ## AdjRadial -/

namespace RouteEight.Adjacent
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter MeasureTheory Metric RouteEight.Fock
variable {I : Type} [Fintype I]

namespace Tube
open Real (smoothTransition)
variable {X : Set (V I)} {r W : V I → V I} {x y : V I} {d : ℝ}
    (t : Tube X r)

def cutoff (X : Set (V I)) (d : ℝ) (y : V I) :=
  smoothTransition ((d/2)^2 - (infDist y X)^2)

lemma below (hd : 0 < d) (h : d/2 ≤ infDist y X) : cutoff X d y=0 :=
  Real.smoothTransition.zero_of_nonpos
    (sub_nonpos.mpr (pow_le_pow_left₀ (by linarith) h _))

include t in
lemma stays (d : ℝ) (hy : infDist y X < d) : y ∈ cthickening d X := by
  obtain ⟨u,hu,h⟩ := (infDist_lt_iff t.nonempty).mp hy
  exact mem_cthickening_of_dist_le _ u _ _ hu h.le

include t in
lemma small_support (hd : 0 < d) : HasCompactSupport (cutoff X d) := by
  apply HasCompactSupport.of_support_subset_isCompact (t.compact.cthickening (r:=d))
  intro y hy
  apply t.stays
  by_contra! he
  exact hy (below hd (by linarith))

include t in
lemma radial (hd : 0 < d)
    (near : ∀ y ∈ cthickening d X, r y ∈ X ∧ (∀ z ∈ X, dist y (r y) ≤ dist y z) ∧
      (∀ v, ⟪y-r y,Der r y v⟫=0) ∧ ⟪y-r y,W y⟫=0) (y : V I) :
    ContDiffAt ℝ ∞ (cutoff X d) y ∧ Der (cutoff X d) y (W y) = 0 := by
  by_cases h : infDist y X < d
  · let G := fun a : ℝ => smoothTransition ((d/2)^2-a)
    let f := fun v => ‖v-r v‖^2
    have g : ContDiff ℝ ∞ G := Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
    have p : ContDiff ℝ ∞ f := (contDiff_id.sub t.smooth).norm_sq ℝ
    have e : cutoff X d =ᶠ[𝓝 y] G ∘ f := by
      filter_upwards [(continuous_infDist_pt (s:=X)).continuousAt.eventually
        (gt_mem_nhds h)] with z hz
      obtain ⟨u,v,_⟩ := near z (t.stays _ hz)
      have q : infDist z X=dist z (r z) :=
        le_antisymm (infDist_le_dist_of_mem u) ((le_infDist t.nonempty).mpr (fun a ha => v a ha))
      simp only [cutoff,G,Function.comp_apply,f,q,dist_eq_norm]
    refine ⟨(g.comp p).contDiffAt.congr_of_eventuallyEq e,?_⟩
    obtain ⟨_,_,j,k⟩ := near y (t.stays _ h)
    have df := ((hasFDerivAt_id (𝕜:=ℝ) y).sub
      (t.smooth.differentiable (by simp) y).hasFDerivAt).norm_sq
    have z : Der f y (W y) = 0 := by
      rw [show Der f y = _ from df.fderiv]
      unfold Der at j
      simp only [Pi.sub_apply,id_eq,smul_apply,ContinuousLinearMap.comp_apply,sub_apply,
        ContinuousLinearMap.id_apply,innerSL_apply_apply,inner_sub_right,k,j,sub_zero,smul_zero]
    have u := ((g.differentiable (by simp) (f y)).hasFDerivAt.comp y
      (p.differentiable (by simp) y).hasFDerivAt).congr_of_eventuallyEq e
    rw [show Der (cutoff X d) y = _ from u.fderiv,ContinuousLinearMap.comp_apply,
      show fderiv ℝ f y (W y)=0 from z,map_zero]
  have eq : cutoff X d =ᶠ[𝓝 y] fun _ => 0 := by
    have a : d/2 < infDist y X := by linarith
    filter_upwards [(continuous_infDist_pt (s:=X)).continuousAt.eventually
      (lt_mem_nhds a)] with v hv
    exact below hd hv.le
  exact ⟨contDiffAt_const.congr_of_eventuallyEq eq, by
    rw [show Der (cutoff X d) y=0 from ((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq eq).fderiv]
    rfl⟩
end Tube


namespace Tube
open Real (smoothTransition)
variable {X : Set (V I)} {r W : V I → V I}
    (t : Tube X r)

def normal (X : Set (V I)) (r W : V I → V I) :=
  ∀ x ∈ X, ∀ᶠ y in 𝓝 x, ⟪y-r y,W y⟫=0

include t in
theorem nonpositive (s : ContDiff ℝ ∞ W) (nw : normal X r W) :
    ∃ x ∈ X, divergence W x ≤ 0 := by
  by_contra! h
  let U := {y | r y ∈ X ∧ (∀ z ∈ X, dist y (r y) ≤ dist y z) ∧
      (∀ v, ⟪y-r y,Der r y v⟫=0) ∧ ⟪y-r y,W y⟫=0 ∧ 0 < divergence W y}
  have sub : X ⊆ interior U := by
    intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [t.near_normal x hx,nw x hx,
      (continuous_div s).continuousAt.eventually (lt_mem_nhds (h x hx))] with y hy uy py
    exact ⟨hy.1,hy.2.1,hy.2.2.1,uy,py⟩
  obtain ⟨d,hd,p⟩ := t.compact.exists_cthickening_subset_open isOpen_interior sub
  have q : cthickening d X ⊆ U := p.trans interior_subset
  have a := t.radial (W:=W) hd (fun y hy =>
    ⟨(q hy).1,(q hy).2.1,(q hy).2.2.1,(q hy).2.2.2.1⟩)
  have c := t.small_support hd
  have sm : ContDiff ℝ ∞ (cutoff X d) := contDiff_iff_contDiffAt.mpr fun y => (a y).1
  have z := weighted_divergence s sm c (fun y => (a y).2)
  have positive : 0 < (∫ y, cutoff X d y * divergence W y) := by
    obtain ⟨x,hx⟩ := t.nonempty
    refine integral_pos_of_integrable_nonneg_nonzero (x:=x)
      (sm.continuous.mul (continuous_div s))
      ((sm.continuous.mul (continuous_div s)).integrable_of_hasCompactSupport c.mul_right) ?_ ?_
    · intro y
      by_cases v : infDist y X < d
      · exact mul_nonneg (Real.smoothTransition.nonneg _) ((q (t.stays _ v)).2.2.2.2).le
      change 0 ≤ cutoff X d y * _
      rw [below hd (by linarith),zero_mul]
    apply ne_of_gt
    apply mul_pos _ (h _ hx)
    apply Real.smoothTransition.pos_of_pos
    rw [infDist_zero_of_mem hx,zero_pow (by decide : (2:ℕ)≠0),sub_zero]
    exact pow_pos (half_pos hd) _
  exact positive.ne' z

def divergences (X : Set (V I)) (r : V I → V I) : Submodule ℝ (V I → ℝ) where
  carrier := {f | ∃ W, ContDiff ℝ ∞ W ∧ normal X r W ∧ divergence W=f}
  zero_mem' := by
    refine ⟨fun _ => 0,contDiff_const,fun _ _ => Eventually.of_forall fun _ =>
      inner_zero_right _,?_⟩
    funext x
    simp [divergence,Der]
  add_mem' := by
    rintro f g ⟨A,a,u,rfl⟩ ⟨B,b,v,rfl⟩
    refine ⟨A+B,a.add b,?_,?_⟩
    · intro x hx
      filter_upwards [u x hx,v x hx] with y ay by'
      rw [Pi.add_apply,inner_add_right,ay,by',zero_add]
    funext x
    simp only [divergence,Der,Pi.add_apply,fderiv_add (a.differentiable (by simp) x)
      (b.differentiable (by simp) x),add_apply,PiLp.add_apply,Finset.sum_add_distrib]
  smul_mem' := by
    rintro c f ⟨A,a,u,rfl⟩
    refine ⟨c • A,contDiff_const.smul a,?_,?_⟩
    · intro x hx
      filter_upwards [u x hx] with y ay
      rw [Pi.smul_apply,real_inner_smul_right,ay,mul_zero]
    funext x
    simp only [divergence,Der,Pi.smul_apply,fderiv_const_smul (a.differentiable (by simp) x),
      smul_apply,PiLp.smul_apply,Finset.smul_sum]

include t in
theorem normalized : ∃ m : Mean X, ∀ W, ContDiff ℝ ∞ W → normal X r W →
    m.val (divergence W) = 0 := by
  obtain ⟨m,h⟩ := has_mean t.compact (divergences X r) (by
    rintro _ ⟨W,w,n,rfl⟩
    exact t.nonpositive w n)
  exact ⟨m,fun W s n => h _ ⟨W,s,n,rfl⟩ (continuous_div s).continuousOn⟩
end Tube

end
end RouteEight.Adjacent

/-! ## AdjTube -/

namespace RouteEight.Adjacent
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter MeasureTheory Metric RouteEight.Fock
variable {I : Type} [Fintype I]

namespace Tube
variable {X : Set (V I)} {r : V I → V I} {x : V I}
    (t : Tube X r)

include t in
lemma restricted_der {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f g : V I → B} (h : EqOn f g X)
    (a : DifferentiableAt ℝ f x) (b : DifferentiableAt ℝ g x)
    (hx : x∈X) (v : V I) : Der f x (Der r x v)=Der g x (Der r x v) := by
  have he : f ∘ r =ᶠ[𝓝 x] g ∘ r := by
    filter_upwards [t.near _ hx] with y hy
    exact h hy.1
  have dr := (t.smooth.differentiable (by simp) x).hasFDerivAt
  have ha : HasFDerivAt f (Der f x) (r x) := by rw [t.fix hx]; exact a.hasFDerivAt
  have hb : HasFDerivAt g (Der g x) (r x) := by rw [t.fix hx]; exact b.hasFDerivAt
  have e := ((ha.comp x dr).congr_of_eventuallyEq he.symm).unique (hb.comp x dr)
  exact DFunLike.congr_fun e v

include t in
lemma idem (hx : x∈X) (v : V I) : Der r x (Der r x v)=Der r x v := by
  have d := t.smooth.differentiable (by simp) x
  have p := t.restricted_der (f:=r) (g:=id) (fun _ hy => t.fix hy) d differentiableAt_id hx v
  simpa only [Der,fderiv_id,ContinuousLinearMap.id_apply] using p

include t in
lemma perpendicular (hx : x∈X) (u v : V I) :
    ⟪u-Der r x u,Der r x v⟫=0 := by
  let f := fun y => y-r y
  let g := fun y => Der r y v
  have a : DifferentiableAt ℝ f x := differentiableAt_id.sub (t.smooth.differentiable (by simp) x)
  have b : DifferentiableAt ℝ g x := ((t.smooth.fderiv_right
    (show ∞+1 ≤ ∞ by simp)).differentiable (by simp) x).clm_apply (differentiableAt_const _)
  have he : (fun y => ⟪f y,g y⟫) =ᶠ[𝓝 x] fun _ => 0 :=
    (t.near_normal _ hx).mono (fun _ h => h.2.2.1 v)
  have z := DFunLike.congr_fun (he.fderiv_eq (𝕜:=ℝ)) u
  rw [fderiv_inner_apply ℝ a b,show f x=0 from sub_eq_zero.mpr (t.fix hx).symm,
    inner_zero_left,zero_add,(hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) x).fderiv,zero_apply] at z
  have df := (hasFDerivAt_id (𝕜:=ℝ) x).sub (t.smooth.differentiable (by simp) x).hasFDerivAt
  rw [show fderiv ℝ f x=_ from df.fderiv] at z
  exact z

include t in
lemma project_pair (hx : x∈X) (u v : V I) :
    ⟪Der r x u,Der r x v⟫=⟪u,Der r x v⟫ := by
  have q := t.perpendicular hx u v
  rw [inner_sub_left,sub_eq_zero] at q
  exact q.symm

include t in
lemma symmetric (hx : x∈X) (u v : V I) :
    ⟪Der r x u,v⟫=⟪u,Der r x v⟫ := by
  rw [← t.project_pair hx,real_inner_comm v,real_inner_comm (Der r x v),t.project_pair hx]

include t in
lemma adjoint (hx : x∈X) : (Der r x).adjoint=Der r x := by
  apply ContinuousLinearMap.ext
  intro u
  apply v_ext
  intro i
  rw [← inner_e,← inner_e,(Der r x).adjoint_inner_left,t.symmetric hx]

end Tube


namespace Mean
variable {E : Type} [TopologicalSpace E] {X : Set E} (m : Mean X)
    {f g : E → ℝ}

lemma mono (hf : ContinuousOn f X) (hg : ContinuousOn g X) (p : ∀ x∈X, f x ≤ g x) :
    m.val f ≤ m.val g := by
  have z := m.positive _ (hg.sub hf) (fun x hx => sub_nonneg.mpr (p x hx))
  rwa [map_sub,sub_nonneg] at z

lemma equal (hf : ContinuousOn f X) (hg : ContinuousOn g X) (p : EqOn f g X) :
    m.val f=m.val g :=
  le_antisymm (m.mono hf hg (fun _ h => (p h).le)) (m.mono hg hf (fun _ h => (p h).ge))

lemma constant (c : ℝ) : m.val (fun _ => c) = c := by
  have h : (fun _ : E => c) = c • (1 : E → ℝ) := by funext z; simp
  rw [h,map_smul,m.unit,smul_eq_mul,mul_one]

lemma upper (hf : ContinuousOn f X) {c : ℝ} (h : ∀ x∈X, f x ≤ c) : m.val f ≤ c :=
  (m.mono hf (continuousOn_const (c:=c)) h).trans_eq (m.constant c)

lemma bound (hf : ContinuousOn f X) {c : ℝ} (h : ∀ x∈X, ‖f x‖ ≤ c) : ‖m.val f‖ ≤ c := by
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨(m.constant (-c)).symm.trans_le
    (m.mono continuousOn_const hf (fun _ hx => (abs_le.mp (h _ hx)).1)),
    m.upper hf (fun _ hx => (abs_le.mp (h _ hx)).2)⟩

end Mean

def divAlong (r W : V I → V I) (x : V I) :=
  ∑ i, Der W x (Der r x (e i)) i

structure Volume (X : Set (V I)) (r : V I → V I) extends Mean X where
  stokes : ∀ W, ContDiff ℝ ∞ W → (∀ x∈X, Der r x (W x)=W x) → val (divAlong r W)=0

namespace Tube
variable {X : Set (V I)} {r W : V I → V I} {x : V I}
    (t : Tube X r)

include t in
lemma div_smooth (s : ContDiff ℝ ∞ W) : Continuous (divAlong r W) := by
  apply continuous_finsetSum
  intro i _
  exact (EuclideanSpace.proj (𝕜:=ℝ) i).continuous.comp
    ((s.continuous_fderiv (by simp)).clm_apply
      ((t.smooth.continuous_fderiv (by simp)).clm_apply continuous_const))

include t in
theorem volume : Nonempty (Volume X r) := by
  obtain ⟨m,h⟩ := t.normalized
  refine ⟨m,?_⟩
  intro W s p
  have a : normal X r (W ∘ r) := by
    intro x hx
    filter_upwards [t.near_normal _ hx] with y hy
    have z := hy.2.2.2 (W (r y))
    rwa [p _ hy.1] at z
  rw [m.equal (t.div_smooth s).continuousOn (continuous_div (s.comp t.smooth)).continuousOn
    (show EqOn (divAlong r W) (divergence (W ∘ r)) X from ?_)]
  · exact h _ (s.comp t.smooth) a
  intro x hx
  rw [divergence,Der,fderiv_comp _ (s.differentiable (by simp) _)
    (t.smooth.differentiable (by simp) _),t.fix hx]
  rfl
end Tube

end
end RouteEight.Adjacent

/-! ## FormBasic -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

section Direction
variable {E B C T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  {f : E → B} {g : E → C} {x : E}

abbrev Smooth (f : E → B) := ContDiff ℝ ∞ f

lemma at_point (s : Smooth f) (x) : DifferentiableAt ℝ f x := s.differentiable (by simp) x

lemma der_smooth (s : Smooth f) : Smooth (Der f) :=
  s.fderiv_right (by simp)

lemma der_const (c : T) (x u : E) : Der (fun _ => c) x u=0 := by
  rw [Der,fderiv_fun_const]; rfl

lemma der_comp {h : B → C} (s : Smooth f) (k : Smooth h) (x u : E) :
    Der (fun z => h (f z)) x u = Der h (f x) (Der f x u) :=
  DFunLike.congr_fun (((at_point k (f x)).hasFDerivAt.comp x
    (at_point s x).hasFDerivAt).fderiv) u

lemma der_lin (P : B →L[ℝ] C) (s : Smooth f) (x u : E) :
    Der (fun z => P (f z)) x u = P (Der f x u) :=
  DFunLike.congr_fun ((P.hasFDerivAt.comp x (at_point s x).hasFDerivAt).fderiv) u

lemma der_eval {P : E → B →L[ℝ] T} (a : Smooth P) (s : Smooth f) (x u : E) :
    Der (fun z => P z (f z)) x u = P x (Der f x u) + Der P x u (f x) :=
  DFunLike.congr_fun (((at_point a x).hasFDerivAt.clm_apply
    (at_point s x).hasFDerivAt).fderiv) u

lemma der_bil (P : B →L[ℝ] C →L[ℝ] T) (s : Smooth f) (a : Smooth g) (x u : E) :
    Der (fun z => P (f z) (g z)) x u =
      P (f x) (Der g x u) + P (Der f x u) (g x) := by
  rw [der_eval (P:=fun z => P (f z)) (P.contDiff.comp s) a,der_lin P s]

lemma der_plus {h : E → B} (s : Smooth f) (a : Smooth h) (x u : E) :
    Der (fun z => f z+h z) x u = Der f x u + Der h x u :=
  DFunLike.congr_fun ((at_point s x).hasFDerivAt.add (at_point a x).hasFDerivAt).fderiv u

lemma der_minus {h : E → B} (s : Smooth f) (a : Smooth h) (x u : E) :
    Der (fun z => f z-h z) x u = Der f x u - Der h x u :=
  DFunLike.congr_fun ((at_point s x).hasFDerivAt.sub (at_point a x).hasFDerivAt).fderiv u

lemma der_mul {a : E → ℝ} (h : Smooth a) (s : Smooth f) (x u : E) :
    Der (fun z => a z • f z) x u = a x • Der f x u + Der a x u • f x :=
  der_bil (ContinuousLinearMap.lsmul ℝ ℝ) h s _ _

lemma der_sum {L : Type} [Fintype L] (A : L → E → B) (s : ∀ i, Smooth (A i)) (x u : E) :
    Der (fun z => ∑ i, A i z) x u = ∑ i, Der (A i) x u := by
  rw [Der,fderiv_fun_sum (A:=A) (fun i _ => at_point (s i) x),sum_apply]

lemma der_at {P : E → B →L[ℝ] T} (a : Smooth P) (v : B) (x u : E) :
    Der (fun z => P z v) x u = Der P x u v := by
  rw [der_eval a (contDiff_const (c:=v)),der_const,map_zero,zero_add]

lemma mixed (s : Smooth f) (x u v : E) : Der (Der f) x u v=Der (Der f) x v u :=
  (s.contDiffAt.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)).eq u v

lemma smooth_paired (P : B →L[ℝ] C →L[ℝ] T) (s : Smooth f) (a : Smooth g) :
    Smooth (fun z => P (f z) (g z)) := (P.contDiff.comp s).clm_apply a

end Direction

end
end RouteEight.Forms

/-! ## EvalPost -/

namespace RouteEight.Evaluation
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent RouteEight.Forms
variable {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
  {E F G U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {n j p : ℕ}

abbrev Alt (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (p : ℕ) := E [⋀^Fin p]→L[ℝ] F

def onOutput (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℕ)
    (g : F →L[ℝ] G) : Alt E F p →L[ℝ] Alt E G p :=
  LinearMap.mkContinuous
    ({toFun := fun x => g.compContinuousAlternatingMap x
      map_add' := by
        intro x y
        apply ContinuousAlternatingMap.ext
        intro v
        exact map_add g (x v) (y v)
      map_smul' := by
        intro c x
        apply ContinuousAlternatingMap.ext
        intro v
        exact map_smul g c (x v)} : Alt E F p →ₗ[ℝ] Alt E G p)
    ‖g‖ (fun x => g.norm_compContinuousAlternatingMap_le x)

def post (g : F →L[ℝ] G) (η : E → Alt E F p) (x : E) :=
  onOutput E p g (η x)

def pre (f : U →L[ℝ] E) (η : E → Alt E F p) (x : U) :=
  (η (f x)).compContinuousLinearMap f

lemma post_apply (g : F →L[ℝ] G) (η : E → Alt E F p) (x : E) (v : Fin p → E) :
    post g η x v=g (η x v) := rfl

lemma pre_apply (f : U →L[ℝ] E) (η : E → Alt E F p) (x : U) (v : Fin p → U) :
    pre f η x v=η (f x) (fun i => f (v i)) := rfl

variable {η : E → Alt E F p}
lemma post_sm (g : F →L[ℝ] G) (s : Smooth η) : Smooth (post g η) :=
  (onOutput E p g).contDiff.comp s

lemma pre_sm (f : U →L[ℝ] E) (s : Smooth η) : Smooth (pre f η) := by
  let T : Alt E F p →L[ℝ] Alt U F p := ContinuousAlternatingMap.compContinuousLinearMapCLM f
  exact T.contDiff.comp (s.comp f.contDiff)

lemma pre_d (f : U →L[ℝ] E) (s : Smooth η) :
    extDeriv (pre f η) = pre f (extDeriv η) := by
  funext x
  have a :=
    (extDeriv_pullback (at_point s (f x)) (f.contDiff.contDiffAt (n:=∞) (x:=x))
      (by simp <;> decide))
  simp only [ContinuousLinearMap.fderiv] at a
  exact a

lemma post_d (g : F →L[ℝ] G) (s : Smooth η) :
    extDeriv (post g η) = post g (extDeriv η) := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  rw [post_apply,extDeriv,extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  have h : fderiv ℝ (post g η) x (v i) =
      onOutput E p g (fderiv ℝ η x (v i)) := der_lin _ s _ _
  rw [h]
  rfl

end
end RouteEight.Evaluation

/-! ## FormDeriv -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

section Operator
variable {B E T : Type} [Fintype B] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

lemma smooth_operator {g : E → V B →L[ℝ] T}
    (h : ∀ v, Smooth (fun x => g x v)) : Smooth g := by
  have eq : g = fun x => ∑ i, (EuclideanSpace.proj (𝕜:=ℝ) i).smulRight (g x (e i)) := by
    funext x
    apply ContinuousLinearMap.ext
    intro v
    rw [sum_apply]
    exact (map_sum_e (g x) v).symm
  rw [eq]
  exact ContDiff.sum fun i _ => contDiff_const.smulRight (h (e i))

lemma smooth_lift {f : E → V I →L[ℝ] V J} (s : Smooth f) :
    Smooth (fun x => lift (f x)) := by
  apply smooth_operator
  intro v
  induction v using generated with
  | unit => simp only [lift_unit]; exact contDiff_const
  | add a b ha hb => simp only [map_add]; exact ha.add hb
  | scale r a ha => simp only [map_smul]; exact (contDiff_const (c:=r)).smul ha
  | wedge v a ha =>
    simp only [lift_up]
    exact smooth_paired (up (I:=J)) (f:=fun z => f z v) (g:=fun z => lift (f z) a)
      (s.clm_apply (contDiff_const (c:=v))) ha

omit [LinearOrder I] [LinearOrder J] in
lemma smooth_adj {f : E → V I →L[ℝ] V J} (s : Smooth f) :
    Smooth (fun x => (f x).adjoint) := by
  let R : (V I →L[ℝ] V J) →L[ℝ] V J →L[ℝ] V I :=
    ContinuousLinearMap.adjoint.toContinuousLinearMap
  exact R.contDiff.comp s

lemma smooth_act {f : E → V I →L[ℝ] V I} (s : Smooth f) :
    Smooth (fun x => act (f x)) := by
  apply smooth_operator
  intro v
  simp only [act_apply]
  exact ContDiff.sum fun i _ =>
    smooth_paired (up (I:=I)) (f:=fun z => f z (e i)) (g:=fun _ => down (e i) v)
      (s.clm_apply (contDiff_const (c:=e i))) contDiff_const

lemma smooth_raise {f : E → V I →L[ℝ] V I} (s : Smooth f) :
    Smooth (fun x => raise (f x)) := by
  apply smooth_operator
  intro v
  simp only [raise_apply]
  exact (contDiff_const (c:=(2:ℝ)⁻¹)).smul (ContDiff.sum fun i _ => (up (e i)).contDiff.comp
    (smooth_paired (up (I:=I)) (f:=fun z => f z (e i)) (g:=fun _ => v)
      (s.clm_apply (contDiff_const (c:=e i))) contDiff_const))

end Operator

end
end RouteEight.Forms

/-! ## FormCup -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

abbrev Form (I : Type) := V I → A I
def d (α : Form I) : Form I :=
  fun x => ∑ i, up (e i) (Der α x (e i))

def cup (α β : Form I) : Form I := fun x => wedge (α x) (β x)

def alt (α : Form I) : Form I := fun x => parity I (α x)

def scalar (f : V I → ℝ) : Form I := fun x => f x • vacuum I

variable {α β : Form I}

lemma smooth_d (h : Smooth α) : Smooth (d α) :=
  ContDiff.sum fun i _ => (up (e i)).contDiff.comp ((der_smooth h).clm_apply contDiff_const)

lemma smooth_cup (h : Smooth α) (k : Smooth β) : Smooth (cup α β) := by
  unfold cup
  exact smooth_paired (wedge (I:=I)) (f:=α) (g:=β) h k

lemma d_const (a : A I) : d (fun _ => a) = 0 := by
  funext x
  simp only [d,der_const,map_zero,Finset.sum_const_zero,Pi.zero_apply]

lemma d_add (h : Smooth α) (k : Smooth β) : d (α+β)=d α+d β := by
  funext x
  change d (fun z => α z+β z) x = _
  simp only [d,der_plus h k,map_add,Finset.sum_add_distrib,Pi.add_apply]

lemma d_sub (h : Smooth α) (k : Smooth β) : d (α-β)=d α-d β := by
  funext x
  change d (fun z => α z-β z) x = _
  simp only [d,der_minus h k,map_sub,Finset.sum_sub_distrib,Pi.sub_apply]

lemma d_smul (h : Smooth α) (r : ℝ) : d (fun z => r • α z)=fun z => r • d α z := by
  funext x
  simp only [d,der_mul (contDiff_const (c:=r)) h,der_const,zero_smul,add_zero,map_smul,
    Finset.smul_sum]

lemma d_sum {B : Type} [Fintype B] (a : B → Form I) (s : ∀ i, Smooth (a i)) :
    d (fun z => ∑ i, a i z) = fun z => ∑ i, d (a i) z := by
  funext x
  simp only [d,der_sum a s,map_sum]
  exact Finset.sum_comm

lemma d_cup (h : Smooth α) (k : Smooth β) : d (cup α β) = cup (d α) β + cup (alt α) (d β) := by
  funext x
  unfold cup alt
  simp only [d,der_bil wedge h k,map_add,map_sum,sum_apply,
    Finset.sum_add_distrib,Pi.add_apply,up_wedge,wedge_up,parity_sq]
  rw [add_comm]

lemma d_d (h : Smooth α) : d (d α) = 0 := by
  funext x
  let z := fun i x => up (e i) (Der α x (e i))
  have s (i) : Smooth (z i) := (up (e i)).contDiff.comp
    ((der_smooth h).clm_apply contDiff_const)
  have a (i j : I) : Der (z j) x (e i) = up (e j) (Der (Der α) x (e i) (e j)) := by
    rw [show z j = fun x => up (e j) (Der α x (e j)) from rfl,
      der_lin _ ((der_smooth h).clm_apply contDiff_const),der_at (der_smooth h)]
  change (∑ i, up (e i) (Der (fun y => ∑ j, z j y) x (e i)))=0
  simp only [der_sum z s,map_sum,a]
  apply opposite_zero
  conv_rhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [up_up,mixed h x (e i) (e j)]

end
end RouteEight.Forms

/-! ## FormPull -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

def pull (f : V I → V J) (α : Form J) : Form I :=
  fun x => lift (Der f x).adjoint (α (f x))

variable {f : V I → V J} {α β : Form J}
lemma smooth_pull (h : Smooth f) (s : Smooth α) : Smooth (pull f α) := by
  unfold pull
  exact (smooth_lift (smooth_adj (der_smooth h))).clm_apply (s.comp h)

lemma pull_add (f : V I → V J) (α β : Form J) : pull f (α+β)=pull f α+pull f β := by
  funext x
  simp only [pull,Pi.add_apply,map_add]

lemma pull_mul (f : V I → V J) (g : V J → ℝ) (α : Form J) :
    pull f (fun x => g x • α x) = fun x => g (f x) • pull f α x := by
  funext x
  simp only [pull,map_smul]

lemma pull_cup (f : V I → V J) (α β : Form J) :
    pull f (cup α β)=cup (pull f α) (pull f β) := by
  funext x
  exact lift_wedge _ _ _


lemma pull_comp {g : V J → V K} (h : Smooth f) (k : Smooth g) (α : Form K) :
    pull f (pull g α)=pull (g ∘ f) α := by
  funext x
  simp only [pull,Der,fderiv_comp _ (at_point k _) (at_point h _),
    ContinuousLinearMap.adjoint_comp,lift_comp,Function.comp_apply]

def grad (a : V I → ℝ) (x : V I) : V I := (Der a x).adjoint 1

omit [LinearOrder I] in
lemma grad_val (a : V I → ℝ) (x v : V I) :
    ⟪grad a x,v⟫=Der a x v := by
  rw [grad,(Der a x).adjoint_inner_left]
  simp

omit [LinearOrder I] in
lemma grad_coord (a : V I → ℝ) (x : V I) (i : I) :
    grad a x i = Der a x (e i) := by rw [← inner_e,grad_val]

omit [LinearOrder I] [LinearOrder J] in
lemma grad_chain {g : V J → ℝ} (h : Smooth f) (k : Smooth g) (x : V I) :
    grad (g ∘ f) x = (Der f x).adjoint (grad g (f x)) := by
  apply v_ext
  intro i
  rw [grad_coord,← inner_e,(Der f x).adjoint_inner_left,grad_val]
  exact der_comp h k _ _

lemma d_scalar {g : V I → ℝ} (s : Smooth g) (x : V I) :
    d (scalar g) x = up (grad g x) (vacuum I) := by
  have f := congrArg (fun a => up a (vacuum I)) (e_sum (grad g x))
  simp only [map_sum,map_smul,smul_apply,sum_apply,grad_coord] at f
  unfold scalar
  simp only [d,der_mul s contDiff_const,der_const,smul_zero,zero_add,map_smul]
  exact f

lemma pull_d_scalar (h : Smooth f) {g : V J → ℝ} (s : Smooth g) :
    pull f (d (scalar g))=d (scalar (g ∘ f)) := by
  funext x
  rw [pull,d_scalar s,lift_up,lift_unit,d_scalar (s.comp h),grad_chain h s]

lemma constant_up (v : V J) : d (scalar (innerSL ℝ v : V J →L[ℝ] ℝ)) =
    fun _ => up v (vacuum J) := by
  funext x
  rw [d_scalar (innerSL ℝ v).contDiff]
  have z : grad (innerSL ℝ v : V J →L[ℝ] ℝ) x=v := by
    apply v_ext
    intro i
    rw [grad_coord,Der,(innerSL ℝ v : V J →L[ℝ] ℝ).hasFDerivAt.fderiv,innerSL_apply_apply,inner_e]
  rw [z]

lemma d_pull_const (s : Smooth f) (b : A J) : d (pull f (fun _ => b))=0 := by
  induction b using generated with
  | unit =>
    have h : pull f (fun _ => vacuum J) = fun _ => vacuum I := by
      funext x
      exact lift_unit _
    rw [h,d_const]
  | add a b ha hb =>
    rw [show (fun _ : V J => a+b) = (fun _ => a)+(fun _ => b) from rfl,pull_add,
      d_add (smooth_pull s contDiff_const) (smooth_pull s contDiff_const),ha,hb,add_zero]
  | scale r a ha =>
    rw [show pull f (fun _ => r • a) = fun x => r • pull f (fun _ => a) x from
      pull_mul f (fun _ => r) (fun _ => a),d_smul (smooth_pull s contDiff_const),ha]
    funext x
    exact smul_zero r
  | wedge v a ha =>
    let g := (innerSL ℝ v : V J →L[ℝ] ℝ)
    have p : (fun _ : V J => up v a) = cup (d (scalar g)) (fun _ => a) := by
      funext x
      rw [cup,constant_up,up_wedge,unit_wedge]
    have c : Smooth (scalar (g ∘ f)) := (g.contDiff.comp s).smul contDiff_const
    rw [p,pull_cup,pull_d_scalar s g.contDiff,
      d_cup (smooth_d c) (smooth_pull s contDiff_const),d_d c,ha]
    funext x
    simp only [Pi.add_apply,cup,Pi.zero_apply,map_zero,zero_apply,add_zero]

lemma d_mul {g : V I → ℝ} {a : Form I} (s : Smooth g) (h : Smooth a) (x : V I) :
    d (fun z => g z • a z) x = g x • d a x + up (grad g x) (a x) := by
  have v := congrArg (fun z => up z (a x)) (e_sum (grad g x))
  simp only [map_sum,map_smul,smul_apply,sum_apply,grad_coord] at v
  simp only [d,der_mul s h,map_add,map_smul,Finset.sum_add_distrib,Finset.smul_sum,v]

lemma pull_sum {B : Type} [Fintype B] (f : V I → V J) (a : B → Form J) :
    pull f (fun z => ∑ i, a i z)=fun z => ∑ i, pull f (a i) z := by
  funext z
  simp only [pull,map_sum]

omit [LinearOrder J] in
lemma smooth_coeff (s : Smooth α) (a : Finset J) : Smooth (fun x => α x a) :=
  (EuclideanSpace.proj (𝕜:=ℝ) a).contDiff.comp s

theorem d_pull (h : Smooth f) (s : Smooth α) : d (pull f α)=pull f (d α) := by
  let row := fun (a : Finset J) (x : V J) => α x a • e a
  have a : α = fun x => ∑ i, row i x := funext fun x => (e_sum (α x)).symm
  have b (i) : Smooth (row i) := (smooth_coeff s i).smul contDiff_const
  rw [a,pull_sum,d_sum _ (fun i => smooth_pull h (b i)),d_sum row b,pull_sum]
  funext x
  apply Finset.sum_congr rfl
  intro i _
  let w := fun x => α x i
  let c := fun _ : V J => e i
  have d0 : Smooth c := contDiff_const
  have sw : Smooth w := smooth_coeff s i
  rw [show row i=fun z => w z • c z from rfl,pull_mul]
  change d (fun z => (w ∘ f) z • pull f c z) x = _
  rw [d_mul (sw.comp h)
    (smooth_pull h d0),d_pull_const h,Pi.zero_apply,smul_zero,zero_add]
  change _ = lift (Der f x).adjoint (d (fun z => w z • c z) (f x))
  rw [d_mul sw d0]
  unfold c
  rw [d_const,Pi.zero_apply,smul_zero,zero_add,lift_up,grad_chain h sw]
  rfl

end
end RouteEight.Forms

/-! ## FormGrade -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

variable {p : ℕ} {α : Form I} {x : V I}

def Pure (p : ℕ) (α : Form I) : Prop := ∀ y, Grade p (α y)

lemma grade_der (h : Smooth α) (g : Pure p α) (x v : V I) :
    Grade p (Der α x v) := by
  have eq : (fun y => number I (α y)) = fun y => (p:ℝ) • α y := funext g
  rw [Grade,← der_lin _ h,eq,der_mul contDiff_const h,der_const,zero_smul,add_zero]

lemma pure_der (h : Smooth α) (g : Pure p α) : Pure (p+1) (d α) := by
  intro y
  rw [Grade,d,map_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => (grade_der h g y (e i)).up _

lemma pure_pull {f : V J → V I} (g : Pure p α) : Pure p (pull f α) :=
  fun _ => (g _).lifted _

lemma pure_cup {q : ℕ} {β : Form I} (g : Pure p α) (h : Pure q β) : Pure (p+q) (cup α β) :=
  fun _ => (g _).wedge (h _)

lemma pure_const (f : V I → ℝ) : Pure 0 (scalar f) := by
  intro z
  have v : Grade 0 (vacuum I) := by rw [Grade,number,act_unit,Nat.cast_zero,zero_smul]
  exact v.mul _

lemma pure_sign (g : Pure p α) : alt α=(-1:ℝ)^p • α := funext fun _ => (g _).sign

lemma d_on_germ {β : Form I} (u : α =ᶠ[𝓝 x] β) : d α x=d β x := by
  simp only [d,Der,u.fderiv_eq]

def part (I : Type) [Fintype I] (p : ℕ) : A I →L[ℝ] A I :=
  make (fun s => if s.card=p then e s else 0)

omit [LinearOrder I] in
lemma part_e (p : ℕ) (s : Finset I) : part I p (e s) = if s.card=p then e s else 0 :=
  make_e _ s

lemma part_grade (p : ℕ) (x : A I) : Grade p (part I p x) := by
  induction x using linear_induction with
  | zero => simp [Grade]
  | add x y h k => rw [map_add]; exact h.add k
  | scale r x h => rw [map_smul]; exact h.mul _
  | step s =>
    rw [part_e]
    split
    · next h => rw [Grade,number_e,h]
    simp [Grade]

lemma part_pure {b : A I} (g : Grade p b) : part I p b=b := by
  rw [← e_sum b,map_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : s.card=p
  · rw [map_smul,part_e,if_pos h]
  rw [g.coord h,zero_smul,map_zero]

end
end RouteEight.Forms

/-! ## FockHermitian -/

namespace RouteEight.Fock
noncomputable section
open scoped Classical Topology RealInnerProductSpace
open Filter Set
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

structure Hermitian (p g : V I →L[ℝ] V I) (d : ℕ) : Prop where
  idem : ∀ v, p (p v)=p v
  self : p.adjoint=p
  skew : g.adjoint= -g
  square : ∀ v, g (g v)= -p v
  rank : mass g=d

lemma grade_unit (I : Type) [Fintype I] [LinearOrder I] : Grade 0 (vacuum I) := by
  rw [Grade,number,act_unit,Nat.cast_zero,zero_smul]

namespace Hermitian
variable {p g : V I →L[ℝ] V I} {d : ℕ} (h : Hermitian p g d)

omit [LinearOrder I] in
include h in
lemma projected (v : V I) : g (p v)=g v := by
  have eq : g (g (v-p v))=0 := by rw [h.square,map_sub,h.idem,sub_self,neg_zero]
  have z : g (v-p v)=0 := by
    apply (inner_self_eq_zero (𝕜:=ℝ)).mp
    rw [← g.adjoint_inner_right,h.skew,neg_apply,eq,neg_zero,inner_zero_right]
  rw [map_sub,sub_eq_zero] at z
  exact z.symm

omit [LinearOrder I] in
include h in
lemma projects (v : V I) : p (g v)=g v := by
  have z := h.square (g v)
  rw [h.square v,map_neg,h.projected,neg_inj] at z
  exact z.symm

omit [LinearOrder I] in
include h in
lemma dot (u v : V I) : ⟪g u,g v⟫=⟪u,p v⟫ := by
  rw [← g.adjoint_inner_right,h.skew,neg_apply,h.square,neg_neg]

omit [LinearOrder I] in
include h in
lemma total : (∑ i, ⟪p (e i),p (e i)⟫) = 2*(d:ℝ) := by
  have row (i : I) : ⟪p (e i),p (e i)⟫=⟪g (e i),g (e i)⟫ := by
    rw [← p.adjoint_inner_right,h.self,h.idem,h.dot]
  simp only [row]
  rw [← h.rank,mass,← mul_assoc,mul_inv_cancel₀ (two_ne_zero (α:=ℝ)),one_mul]

include h in
lemma raised_unit : lift p (raise g (vacuum I))=raise g (vacuum I) := by
  apply down_ext
  · rw [lift_pair,h.self,lift_unit]
  intro v
  rw [lift_down,h.self,down_raise h.skew,h.projected,down_vac,map_zero,add_zero,
    lift_up,h.projects,lift_unit,down_raise h.skew,down_vac,map_zero,add_zero]

include h in
lemma raised {x : A I} (tx : lift p x=x) : lift p (raise g x)=raise g x := by
  rw [raise_left,lift_wedge,h.raised_unit,tx]

lemma grade_raise {k : ℕ} {x : A I} (hx : Grade k x) (g : V I →L[ℝ] V I) :
    Grade (k+2) (raise g x) := by
  rw [raise_apply]
  apply Grade.mul
  rw [Grade,map_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => (hx.up (g (e i))).up _

include h in
lemma contraction_energy {x : A I} (tx : lift p x=x) {k : ℕ} (hx : Grade k x) :
    (∑ i, ⟪down (p (e i)) x,down (p (e i)) x⟫) = (k:ℝ) * ⟪x,x⟫ := by
  have a (v : V I) : down (p v) x=down v x := by
    conv_lhs => arg 2; rw [← tx]
    conv_rhs => arg 2; rw [← tx]
    rw [lift_down,lift_down,h.self,h.idem]
  have b := act_lift (f:=p) (g:=p) h.idem x
  rw [tx,hx,act_apply] at b
  conv_rhs => rw [← real_inner_smul_right,← b,inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← down_pair,a]
end Hermitian

end
end RouteEight.Fock

/-! ## FockTop -/

namespace RouteEight.Fock
noncomputable section
open scoped Classical Topology RealInnerProductSpace
open Filter Set
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

def power (g : V I →L[ℝ] V I) : ℕ → A I
  | 0 => vacuum I
  | k+1 => raise g (power g k)

lemma power_grade (g : V I →L[ℝ] V I) (j : ℕ) : Grade (2*j) (power g j) := by
  induction j with
  | zero => rw [Nat.mul_zero,power]; exact grade_unit _
  | succ j ih => rw [Nat.mul_succ,power]; exact Hermitian.grade_raise ih _

namespace Hermitian
variable {p g : V I →L[ℝ] V I} {d : ℕ} (h : Hermitian p g d)

include h in
lemma power_tangent (k : ℕ) : lift p (power g k)=power g k := by
  induction k with
  | zero => exact lift_unit p
  | succ k ih => exact h.raised ih

include h in
lemma eig {k : ℕ} {x : A I} (t : lift p x=x) (gx : Grade k x) :
    RouteEight.Adjacent.weight (raise g) x = ((d:ℝ)-k) • x := by
  have a := act_lift (f:=p) (g:=p) h.idem x
  rw [t,gx] at a
  rw [weight_formula h.skew h.square,h.rank,a,sub_smul]

include h in
lemma lower_power (k : ℕ) :
    (raise g).adjoint (power g (k+1)) =
      (((k:ℝ)+1)*((d:ℝ)-k)) • power g k := by
  induction k with
  | zero =>
    have u := weight_vacuum h.skew
    rw [RouteEight.Adjacent.weight,sub_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,vacuum_lower,map_zero,sub_zero,h.rank] at u
    simpa only [power,Nat.cast_zero,zero_add,sub_zero,one_mul] using u
  | succ k ih =>
    have z := h.eig (h.power_tangent (k+1)) (power_grade g _)
    rw [RouteEight.Adjacent.weight,sub_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,ih,map_smul,sub_eq_iff_eq_add] at z
    change (raise g).adjoint (raise g (power g (k+1))) = _
    rw [z,show raise g (power g k)=power g (k+1) from rfl,← add_smul]
    congr 1
    push_cast
    ring

include h in
lemma power_live {k : ℕ} (hk : k ≤ d) : power g k ≠ 0 := by
  induction k with
  | zero =>
    intro a
    have t := vac_norm I
    rw [power] at a
    rw [a,inner_zero_left] at t
    exact zero_ne_one t
  | succ k ih =>
    intro a
    have t := h.lower_power k
    rw [a,map_zero] at t
    have u : (k:ℝ)<d := Nat.cast_lt.mpr hk
    have pos : 0 < (k:ℝ)+1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
    exact smul_ne_zero (mul_pos pos (sub_pos.mpr u)).ne' (ih (Nat.le_of_succ_le hk)) t.symm

lemma up_norm (v : V I) (x : A I) :
    ⟪up v x,up v x⟫ = ⟪v,v⟫ * ⟪x,x⟫ - ⟪down v x,down v x⟫ := by
  rw [up_pair,eq_sub_of_add_eq (down_up v v x),inner_sub_right,
    real_inner_smul_right,← down_pair]

include h in
lemma up_energy {x : A I} (tx : lift p x=x) {k : ℕ} (hx : Grade k x) :
    (∑ i, ⟪up (p (e i)) x,up (p (e i)) x⟫) = (2*(d:ℝ)-k) * ⟪x,x⟫ := by
  simp only [up_norm,Finset.sum_sub_distrib,← Finset.sum_mul,h.total,h.contraction_energy tx hx,
    sub_mul]

include h in
lemma top_kill {x : A I} (tx : lift p x=x) (hx : Grade (2*d) x) (v : V I) :
    up (p v) x=0 := by
  have a := h.up_energy tx hx
  rw [Nat.cast_mul,Nat.cast_ofNat,sub_self,zero_mul] at a
  have z := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => real_inner_self_nonneg)).mp a
  induction v using linear_induction with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,add_apply,ha,hb,add_zero]
  | scale r a ha => rw [map_smul,map_smul,smul_apply,ha,smul_zero]
  | step i => exact (inner_self_eq_zero (𝕜:=ℝ)).mp (z i (Finset.mem_univ _))

end Hermitian

end
end RouteEight.Fock

/-! ## FockHighest -/

namespace RouteEight.Fock
noncomputable section
open scoped Classical Topology RealInnerProductSpace
open Filter Set
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

lemma down_grade {k : ℕ} {x : A I} (h : Grade (k+1) x) (v : V I) :
    Grade k (down v x) := by
  have a := down_act (ContinuousLinearMap.id ℝ _) v x
  rw [← number,h,map_smul,ContinuousLinearMap.adjoint_id,ContinuousLinearMap.id_apply,
    Nat.cast_add,Nat.cast_one,add_smul,one_smul,add_comm] at a
  exact (add_left_cancel a).symm

lemma grade_zero {x : A I} (h : Grade 0 x) : x=x ∅ • vacuum I := by
  apply v_ext
  intro s
  by_cases t : s=∅
  · simp only [t,vacuum,PiLp.smul_apply,e_val,if_true,smul_eq_mul,mul_one]
  rw [h.coord (mt Finset.card_eq_zero.mp t),vacuum,PiLp.smul_apply,e_val,if_neg t,smul_zero]

inductive Desc (p : V I →L[ℝ] V I) (x : A I) : A I → Prop
  | base : Desc p x x
  | add {a b} : Desc p x a → Desc p x b → Desc p x (a+b)
  | scale (r : ℝ) {y} : Desc p x y → Desc p x (r • y)
  | lower (v : V I) {y} : Desc p x y → Desc p x (down (p v) y)

namespace Desc
variable {p : V I →L[ℝ] V I} {x y z : A I}

lemma upper (hx : ∀ u, up (p u) x=0) (h : Desc p x z) (v : V I) :
    Desc p x (up (p v) z) := by
  induction h with
  | base => rw [hx]; simpa only [zero_smul] using (Desc.base (p:=p) (x:=x)).scale 0
  | add _ _ a b => rw [map_add]; exact a.add b
  | scale r _ a => rw [map_smul]; exact a.scale r
  | @lower u z k a =>
    rw [eq_sub_of_add_eq ((add_comm _ _).trans (down_up (p u) (p v) z))]
    simpa only [neg_one_smul,sub_eq_add_neg] using
      (k.scale ⟪p u,p v⟫).add ((a.lower u).scale (-1))

lemma perp (hxy : ⟪x,y⟫ = 0) (hy : ∀ u, up (p u) y=0) (h : Desc p x z) :
    ⟪z,y⟫=0 := by
  induction h with
  | base => exact hxy
  | add _ _ a b => rw [inner_add_left,a,b,add_zero]
  | scale r _ a => rw [real_inner_smul_left,a,mul_zero]
  | lower u _ _ => rw [down_pair,hy,inner_zero_right]

lemma bottom (a : p.adjoint=p) (b : ∀ u, p (p u)=p u) {k : ℕ} (h : Desc p x z)
    (tz : lift p z=z) (gz : Grade k z) (nz : z ≠ 0) : Desc p x (vacuum I) := by
  induction k generalizing z with
  | zero =>
    have s := grade_zero gz
    have c : z ∅ ≠ 0 := fun v => nz (by rw [s,v,zero_smul])
    have eq := h.scale ((z ∅)⁻¹)
    have t : (z ∅)⁻¹ • z = vacuum I := by
      conv_lhs => arg 2; rw [s]
      rw [inv_smul_smul₀ c]
    rwa [t] at eq
  | succ k ih =>
    have existsV : ∃ v, down (p v) z ≠ 0 := by
      by_contra! no
      apply nz
      apply down_ext
      · rw [inner_zero_left,vacuum,inner_e]
        exact gz.coord (by simp)
      intro v
      conv_lhs => arg 2; rw [← tz]
      rw [lift_down,a,no,map_zero,map_zero]
    obtain ⟨v,hv⟩ := existsV
    have q := lift_down p (p v) z
    rw [a,b,tz] at q
    exact ih (h.lower v) q.symm (down_grade gz _) hv

lemma all_tangent (a : p.adjoint=p) (b : ∀ u, p (p u)=p u)
    {k : ℕ} (tx : lift p x=x) (gx : Grade k x) (nx : x≠0)
    (hx : ∀ u, up (p u) x=0) (ty : lift p y=y) : Desc p x y := by
  have r (y : A I) : Desc p x (lift p y) := by
    induction y using generated with
    | unit => rw [lift_unit]; exact bottom a b base tx gx nx
    | add u v h k => rw [map_add]; exact h.add k
    | scale r u h => rw [map_smul]; exact h.scale r
    | wedge v u h => rw [lift_up]; exact h.upper hx _
  exact ty ▸ r y
end Desc


namespace Hermitian
variable {p g : V I →L[ℝ] V I} {d : ℕ} (h : Hermitian p g d)

include h in
theorem top_span {x y : A I} (tx : lift p x=x) (gx : Grade (2*d) x) (nx : x≠0)
    (ty : lift p y=y) (gy : Grade (2*d) y) :
    y=(⟪x,y⟫/⟪x,x⟫) • x := by
  let r := ⟪x,y⟫/⟪x,x⟫
  have t : lift p (y-r • x) = y-r • x := by rw [map_sub,map_smul,ty,tx]
  have z : ⟪x,y-r • x⟫=0 := by
    rw [inner_sub_right,real_inner_smul_right,
      show r*⟪x,x⟫=⟪x,y⟫ from div_mul_cancel₀ _ (mt inner_self_eq_zero.mp nx),sub_self]
  have a (v) : up (p v) (y-r • x)=0 := by
    rw [map_sub,map_smul,h.top_kill ty gy,h.top_kill tx gx,smul_zero,sub_zero]
  have u := Desc.all_tangent h.self h.idem tx gx nx (h.top_kill tx gx) t
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜:=ℝ)).mp (u.perp z a))

include h in
theorem volume_span {y : A I} (ty : lift p y=y) (gy : Grade (2*d) y) :
    y=(⟪power g d,y⟫/⟪power g d,power g d⟫) • power g d :=
  h.top_span (h.power_tangent _) (power_grade _ _) (h.power_live le_rfl) ty gy
end Hermitian

end
end RouteEight.Fock

/-! ## FockBlade -/

namespace RouteEight.Fock
noncomputable section
open scoped Classical Topology RealInnerProductSpace
open Filter Set
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

variable {n : ℕ}
def blade : (n : ℕ) → (Fin n → V I) → A I
  | 0, _ => vacuum I
  | k+1, v => up (v 0) (blade k (Fin.tail v))

lemma blade_cons (a : V I) (v : Fin n → V I) :
    blade (n+1) (Fin.cons a v)=up a (blade n v) := by
  rw [blade,Fin.cons_zero,Fin.tail_cons]

lemma blade_insert (i : Fin (n+1)) (a : V I) (v : Fin n → V I) :
    blade (n+1) (i.insertNth a v) = (-1:ℝ)^i.val • up a (blade n v) := by
  induction n with
  | zero =>
    have e : i=0 := by omega
    rw [e,Fin.insertNth_zero',blade_cons,Fin.val_zero,pow_zero,one_smul]
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rw [Fin.insertNth_zero',blade_cons,Fin.val_zero,pow_zero,one_smul]
    | succ i =>
      conv_lhs => rw [←Fin.cons_self_tail v,Fin.insertNth_succ_cons,blade_cons,ih]
      rw [map_smul,up_up,Fin.val_succ,pow_succ,mul_neg_one,neg_smul,smul_neg,blade]

lemma blade_hit (v : Fin n → V I) (i : Fin n) : up (v i) (blade n v)=0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have t := blade_insert i (v i) (i.removeNth v)
    rw [Fin.insertNth_self_removeNth] at t
    rw [t,map_smul,show up (v i) (up (v i) (blade n (i.removeNth v)))=0 from
      opposite_zero (up_up _ _ _),smul_zero]

lemma blade_kill (v : Fin n → V I) (i j : Fin n) (h : v i=v j) (ne : i≠j) :
    blade n v=0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have t := blade_insert i (v i) (i.removeNth v)
    rw [Fin.insertNth_self_removeNth] at t
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq ne.symm
    rw [t,h,←Fin.removeNth_apply i v l,blade_hit,smul_zero]

lemma blade_cont : Continuous (blade (I:=I) n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have a : Continuous (fun v : Fin (n+1) → V I => v 0) := continuous_apply _
    have b : Continuous (fun v : Fin (n+1) → V I => Fin.tail v) :=
      continuous_pi fun i => continuous_apply i.succ
    exact ((up (I:=I)).continuous.comp a).clm_apply (ih.comp b)

abbrev finEq (n : ℕ) : DecidableEq (Fin n) := inferInstance

def blades (I : Type) [Fintype I] [LinearOrder I] (n : ℕ) :
    V I [⋀^Fin n]→L[ℝ] A I where
  toFun := blade n
  map_update_add' := by
    intro d v i a b
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      have e : d=finEq (n+1) := Subsingleton.elim _ _
      subst d
      rw [←Fin.insertNth_removeNth i _ v,←Fin.insertNth_removeNth i _ v,←Fin.insertNth_removeNth i _ v,
        blade_insert,blade_insert,blade_insert,map_add,add_apply,smul_add]
  map_update_smul' := by
    intro d v i c a
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      have e : d=finEq (n+1) := Subsingleton.elim _ _
      subst d
      rw [←Fin.insertNth_removeNth i _ v,←Fin.insertNth_removeNth i _ v,
        blade_insert,blade_insert,map_smul,smul_apply,smul_comm]
  map_eq_zero_of_eq' := blade_kill
  cont := blade_cont

end
end RouteEight.Fock

/-! ## FockEval -/

namespace RouteEight.Fock
noncomputable section
open scoped Classical Topology RealInnerProductSpace
open Filter Set
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

variable {n : ℕ}


lemma blade_lift (f : V I →L[ℝ] V J) (v : Fin n → V I) :
    lift f (blade n v)=blade n (fun i => f (v i)) := by
  induction n with
  | zero => rw [blade,blade,lift_unit]
  | succ n ih => rw [blade,blade,lift_up,ih]; rfl

lemma blade_span {x : A I} (g : Grade n x)
    (h : ∀ v : Fin n → V I, ⟪x,blade n v⟫=0) : x=0 := by
  induction n generalizing x with
  | zero =>
    have a := h (fun i => Fin.elim0 i)
    rw [blade,vacuum,inner_e] at a
    rw [grade_zero g,a,zero_smul]
  | succ n ih =>
    apply down_ext
    · rw [vacuum,inner_e,inner_zero_left]
      exact g.coord (by simp)
    intro v
    rw [map_zero]
    apply ih (down_grade g v)
    intro a
    rw [down_pair,←blade_cons,h]

lemma blade_down (w : V I) (v : Fin (n+1) → V I) :
    down w (blade (n+1) v) =
      ∑ i, (-1:ℝ)^i.val • (⟪w,v i⟫ • blade n (i.removeNth v)) := by
  induction n with
  | zero =>
    rw [blade,eq_sub_of_add_eq (down_up w _ _),blade,down_vac,map_zero,
      sub_zero,Fin.sum_univ_one,Fin.val_zero,pow_zero,one_smul,blade]
  | succ n ih =>
    rw [blade,eq_sub_of_add_eq (down_up w _ _),Fin.sum_univ_succ,ih,map_sum,
      Fin.removeNth_zero,Fin.val_zero,pow_zero,one_smul,sub_eq_add_neg,←Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have eq : i.succ.removeNth v=Fin.cons (v 0) (i.removeNth (Fin.tail v)) := by
      funext l
      cases l using Fin.cases with
      | zero => simp [Fin.removeNth]
      | succ l => simp [Fin.removeNth,Fin.tail]
    rw [eq,blade_cons,map_smul,map_smul,Fin.val_succ,pow_succ,mul_neg_one,neg_smul]
    rfl

abbrev AC (I : Type) [Fintype I] (n : ℕ) := V I [⋀^Fin n]→L[ℝ] ℝ

def evalA (I : Type) [Fintype I] [LinearOrder I] (n : ℕ) : A I →L[ℝ] AC I n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => (innerSL ℝ x).compContinuousAlternatingMap (blades I n)
    map_add' := by
      intro x y
      apply ContinuousAlternatingMap.ext
      intro v
      change ⟪x+y,blade n v⟫=⟪x,blade n v⟫+⟪y,blade n v⟫
      rw [inner_add_left]
    map_smul' := by
      intro b x
      apply ContinuousAlternatingMap.ext
      intro v
      change ⟪b • x,blade n v⟫=b * ⟪x,blade n v⟫
      rw [real_inner_smul_left]
  }

lemma evalA_apply (x : A I) (v : Fin n → V I) :
    evalA I n x v=⟪x,blade n v⟫ := rfl

end
end RouteEight.Fock

/-! ## FockAssemble -/

namespace RouteEight.Fock
noncomputable section
open scoped Classical Topology RealInnerProductSpace
open Filter Set
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

variable {n : ℕ}

def assemble (P : V I →L[ℝ] A I) := ∑ i, up (e i) (P (e i))

lemma assemble_grade {P : V I →L[ℝ] A I} (g : ∀ i, Grade n (P (e i))) :
    Grade (n+1) (assemble P) := by
  rw [Grade,assemble,map_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => (g i).up _

lemma assemble_eval (n : ℕ) (P : V I →L[ℝ] A I) :
    evalA I (n+1) (assemble P) =
      ContinuousAlternatingMap.alternatizeUncurryFin ((evalA I n).comp P) := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [evalA_apply,assemble,sum_inner,ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp only [up_pair,blade_down,inner_sum,real_inner_smul_right,e_inner]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.mul_sum,ContinuousLinearMap.comp_apply,evalA_apply]
  have e := congrArg (fun z => ⟪z,blade n (i.removeNth v)⟫) (map_sum_e P (v i))
  simp only [sum_inner,real_inner_smul_left] at e
  rw [e,←Int.cast_smul_eq_zsmul ℝ]
  simp only [Int.cast_pow,Int.cast_neg,Int.cast_one,smul_eq_mul]

lemma evalA_lift (f : V I →L[ℝ] V J) (x : A J) (v : Fin n → V I) :
    evalA I n (lift f.adjoint x) v=evalA J n x (fun i => f (v i)) := by
  rw [evalA_apply,evalA_apply,lift_pair,ContinuousLinearMap.adjoint_adjoint,blade_lift]

lemma evalA_eq_zero {x : A I} (gx : Grade n x) (e : ∀ v, evalA I n x v=0) : x=0 :=
  blade_span gx e

end
end RouteEight.Fock

/-! ## FormEval -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

variable {n : ℕ} {α : Form I}
def viewA (n : ℕ) (α : Form I) (x : V I) := evalA I n (α x)

lemma viewA_sm (n : ℕ) (s : Smooth α) : Smooth (viewA n α) :=
  (evalA I n).contDiff.comp s

lemma viewA_d (n : ℕ) (s : Smooth α) :
    extDeriv (viewA n α)=viewA (n+1) (d α) := by
  funext x
  rw [extDeriv]
  change ContinuousAlternatingMap.alternatizeUncurryFin (Der (viewA n α) x) =
    evalA I (n+1) (assemble (Der α x))
  rw [assemble_eval]
  apply congrArg ContinuousAlternatingMap.alternatizeUncurryFin
  apply ContinuousLinearMap.ext
  intro y
  exact der_lin (evalA I n) s x y


set_option maxHeartbeats 1000000 in
lemma synthesis (η : V I → AC I n) (s : Smooth η) :
    ∃ α : Form I, Smooth α ∧ Pure n α ∧ viewA n α=η := by
  induction n with
  | zero =>
    let c : AC I 0 →L[ℝ] ℝ :=
      (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (V I) ℝ (Fin 0)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    refine ⟨scalar (fun x => c (η x)),(c.contDiff.comp s).smul contDiff_const,pure_const _,?_⟩
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    rw [viewA,evalA_apply,scalar,blade,real_inner_smul_left,vac_norm,mul_one]
    rw [Subsingleton.elim v 0]
    rfl
  | succ n ih =>
    let C : AC I (n+1) →L[ℝ] V I →L[ℝ] AC I n :=
      ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap
    choose a sa ga ea using fun i : I =>
      ih (fun x => C (η x) (e i)) ((C.contDiff.comp s).clm_apply contDiff_const)
    let b := fun x => make (fun i => a i x)
    have eb (x) (i : I) : b x (e i)=a i x := make_e _ i
    have r (x) : (evalA I n).comp (b x)=(η x).curryLeft := by
      apply map_ext
      intro i
      rw [ContinuousLinearMap.comp_apply,eb]
      exact congrFun (ea i) x
    let z : ℝ := (↑(n+1:ℕ):ℝ)⁻¹
    refine ⟨fun x => z • assemble (b x),?_,?_,?_⟩
    · have a' : Smooth (fun x => assemble (b x)) := by
        simp only [assemble,eb]
        exact ContDiff.sum fun i _ => (up (e i)).contDiff.comp (sa i)
      exact (contDiff_const (c:=z)).smul a'
    · intro x
      apply Grade.mul
      apply assemble_grade
      intro i
      rw [eb]
      exact ga _ _
    funext x
    rw [viewA,map_smul,assemble_eval,r,ContinuousAlternatingMap.alternatizeUncurryFin_curryLeft,
      ←Nat.cast_smul_eq_nsmul ℝ]
    exact inv_smul_smul₀ (by positivity : (↑(n+1:ℕ):ℝ) ≠ 0) _

end
end RouteEight.Forms

/-! ## EvalSplit -/

namespace RouteEight.Evaluation
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent RouteEight.Forms
variable {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
  {E F G U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {n j p : ℕ}

variable {η : E → Alt E ℂ p} {α β : Form I}
  (e : E ≃L[ℝ] V I) (l : ℂ →L[ℝ] ℝ)

def Read (e : E ≃L[ℝ] V I) (l : ℂ →L[ℝ] ℝ) (η : E → Alt E ℂ p) (α : Form I) :=
  viewA p α = pre e.symm.toContinuousLinearMap (post l η)

lemma read_iff : Read e l η α ↔ (∀ x (v : Fin p → E),
    evalA I p (α (e x)) (fun i => e (v i))=l (η x v)) := by
  constructor
  · intro h x v
    change viewA p α (e x) (fun i => e (v i))=_
    rw [h,pre_apply,post_apply]
    simp only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply]
  intro h
  apply funext
  intro x
  apply ContinuousAlternatingMap.ext
  intro v
  rw [pre_apply,post_apply,viewA]
  simpa only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.apply_symm_apply] using
    h (e.symm x) (fun i => e.symm (v i))

lemma read_d (s : Smooth η) (a : Smooth α) (h : Read e l η α) :
    Read e l (extDeriv η) (d α) := by
  rw [Read,←viewA_d p a,h,pre_d _ (post_sm l s),post_d l s]

structure Split (e : E ≃L[ℝ] V I) (η : E → Alt E ℂ p) (α β : Form I) : Prop where
  smooth : Smooth η
  fst : Smooth α
  snd : Smooth β
  grade₁ : Pure p α
  grade₂ : Pure p β
  re : Read e Complex.reCLM η α
  im : Read e Complex.imCLM η β

lemma split_exists (s : Smooth η) : ∃ α β, Split e η α β := by
  obtain ⟨α,a,g,c⟩ := synthesis _ (pre_sm e.symm.toContinuousLinearMap (post_sm Complex.reCLM s))
  obtain ⟨β,b,t,d⟩ := synthesis _ (pre_sm e.symm.toContinuousLinearMap (post_sm Complex.imCLM s))
  exact ⟨α,β,s,a,b,g,t,c,d⟩

lemma combine_exists (s : Smooth α) (u : Smooth β) (g : Pure p α) (b : Pure p β) :
    ∃ η : E → Alt E ℂ p, Split e η α β := by
  let m : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  let η := pre e.toContinuousLinearMap
    (post Complex.ofRealCLM (viewA p α) + post m (viewA p β))
  have a : Smooth η := pre_sm _ ((post_sm Complex.ofRealCLM (viewA_sm _ s)).add
    (post_sm m (viewA_sm _ u)))
  have eq (x : E) (v : Fin p → E) :
      η x v=(evalA I p (α (e x)) (fun i => e (v i)):ℂ) +
        (evalA I p (β (e x)) (fun i => e (v i)):ℂ) * Complex.I := by
    rw [mul_comm]
    rfl
  refine ⟨η,a,s,u,g,b,(read_iff _ _).mpr ?_,(read_iff _ _).mpr ?_⟩
  · intro x v
    rw [eq]
    simp
  intro x v
  rw [eq]
  simp

variable {e} (h : Split e η α β)
include h
lemma Split.value (x : E) (v : Fin p → E) :
    η x v=(evalA I p (α (e x)) (fun i => e (v i)):ℂ) +
      (evalA I p (β (e x)) (fun i => e (v i)):ℂ) * Complex.I := by
  rw [(read_iff e _).mp h.re,(read_iff e _).mp h.im]
  exact (Complex.re_add_im _).symm

lemma Split.derivative (x : E) (v : Fin (p+1) → E) :
    extDeriv η x v=(evalA I (p+1) (d α (e x)) (fun i => e (v i)):ℂ) +
      (evalA I (p+1) (d β (e x)) (fun i => e (v i)):ℂ) * Complex.I := by
  rw [(read_iff e _).mp (read_d e _ h.smooth h.fst h.re),
    (read_iff e _).mp (read_d e _ h.smooth h.snd h.im)]
  exact (Complex.re_add_im _).symm

end
end RouteEight.Evaluation

/-! ## ModelProduct -/

namespace RouteEight.Models
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter Metric Module
open OMA.S_wp_hodge_conjecture BertiniGeometry
variable {n d m : ℕ} {X : Set (HSpace n)}
  {z w : HChartSpace (n+1)} {x y a b c : HSpace n}

def twice {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] (u : A →ₗ[ℝ] B →ₗ[ℝ] C) :
    A →L[ℝ] B →L[ℝ] C :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp u)

def product (n : ℕ) : HSpace n →L[ℝ] HSpace n →L[ℝ] HSpace n := by
  apply twice
  refine LinearMap.mk₂ ℝ (fun a b ij => ∑ l, a (ij.1,l) * b (l,ij.2)) ?_ ?_ ?_ ?_
  · intro u v w
    funext ij
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  · intro r u v
    funext ij
    simp only [Pi.smul_apply,smul_mul_assoc,Finset.smul_sum]
  · intro u v w
    funext ij
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  intro r u v
  funext ij
  simp only [Pi.smul_apply,mul_smul_comm,Finset.smul_sum]

lemma product_apply (a b : HSpace n) (ij) : product n a b ij=∑ l, a (ij.1,l)*b (l,ij.2) := rfl

lemma product_smul_left (r : ℂ) (a b : HSpace n) :
    product n (r • a) b=r • product n a b := by
  funext ij
  simp only [product_apply,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

lemma product_smul_right (r : ℂ) (a b : HSpace n) :
    product n a (r • b)=r • product n a b := by
  funext ij
  simp only [product_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm]

lemma product_assoc (a b c : HSpace n) :
    product n (product n a b) c = product n a (product n b c) := by
  funext ij
  simp only [product_apply,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

def dagger (n : ℕ) : HSpace n →L[ℝ] HSpace n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ij => star (x (ij.2,ij.1))
      map_add' := fun _ _ => funext fun _ => star_add _ _
      map_smul' := fun r _ => funext fun _ => Complex.conjCLE.map_smul r _ }

lemma dagger_apply (a : HSpace n) (ij) : dagger n a ij = star (a (ij.2,ij.1)) := rfl

lemma dagger_mul (a b : HSpace n) : dagger n (product n a b)=product n (dagger n b) (dagger n a) := by
  funext ij
  simp only [dagger_apply,product_apply,star_sum,star_mul]

lemma dagger_smul (r : ℂ) (a : HSpace n) : dagger n (r • a)=star r • dagger n a := by
  funext ij
  simp only [dagger_apply,Pi.smul_apply,smul_eq_mul,star_mul,mul_comm]

def spin (n : ℕ) : HSpace n →L[ℝ] HSpace n →L[ℝ] HSpace n :=
  Complex.I • ((product n).flip - product n)

lemma spin_val (x a : HSpace n) : spin n x a = Complex.I • (product n a x - product n x a) := rfl

lemma spin_smul (x a : HSpace n) (r : ℂ) : spin n x (r • a)=r • spin n x a := by
  rw [spin_val,spin_val,product_smul_left,product_smul_right,← smul_sub,smul_comm]

end
end RouteEight.Models

/-! ## FormRestrict -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

variable {r : V I → V I} {X : Set (V I)} {x : V I} {α β : Form I}

def project (r : V I → V I) (α : Form I) : Form I :=
  fun x => lift (Der r x) (α x)

def Tangent (X : Set (V I)) (r : V I → V I) (α : Form I) : Prop :=
  ∀ x∈X, lift (Der r x) (α x) = α x

def diff (r : V I → V I) (α : Form I) : Form I := project r (d α)

def contract (r : V I → V I) (α : Form I) (x : V I) : V I →L[ℝ] A I :=
  (lift (Der r x)).comp ((Der α x).comp (Der r x))

lemma contract_apply (r : V I → V I) (α : Form I) (x v : V I) :
    contract r α x v = lift (Der r x) (Der α x (Der r x v)) := rfl

variable (t : Tube X r)
include t

lemma project_idem (hx : x∈X) (v : A I) :
    lift (Der r x) (lift (Der r x) v)=lift (Der r x) v := by
  rw [lift_comp,show (Der r x).comp (Der r x)=Der r x from
    ContinuousLinearMap.ext (t.idem hx)]

lemma project_pair (hx : x∈X) (v w : A I) :
    ⟪lift (Der r x) v,w⟫=⟪v,lift (Der r x) w⟫ := by
  rw [lift_pair,t.adjoint hx]

omit t in
lemma project_cup (α β : Form I) : project r (cup α β)=cup (project r α) (project r β) := by
  funext y
  exact lift_wedge _ _ _

lemma project_smooth (s : Smooth α) : Smooth (project r α) := by
  unfold project
  exact (smooth_lift (der_smooth t.smooth)).clm_apply s

lemma diff_smooth (s : Smooth α) : Smooth (diff r α) := project_smooth t (smooth_d s)

lemma contract_smooth (s : Smooth α) : Smooth (contract r α) := by
  unfold contract
  exact (smooth_lift (der_smooth t.smooth)).clm_comp
    ((der_smooth s).clm_comp (der_smooth t.smooth))

lemma projected (α : Form I) : Tangent X r (project r α) :=
  fun _ hx => project_idem t hx _

lemma diff_tangent (α : Form I) : Tangent X r (diff r α) := projected t _

lemma project_pull (hx : x∈X) (α : Form I) : project r α x=pull r α x := by
  rw [pull,t.adjoint hx,t.fix hx]; rfl

lemma diff_wellDefined (a : Smooth α) (b : Smooth β) (h : EqOn (project r α) (project r β) X) :
    EqOn (diff r α) (diff r β) X := by
  intro y hy
  have e : pull r α =ᶠ[𝓝 y] pull r β := by
    filter_upwards [eventually_eventually_nhds.mpr (t.near _ hy)] with z near
    have hz := near.self_of_nhds
    have k := h hz.1
    unfold project at k
    have sub : (Der r (r z)).comp (Der r z)=Der r z := by
      have same : r ∘ r =ᶠ[𝓝 z] r := by
        filter_upwards [near] with w hw
        exact t.fix hw.1
      exact (fderiv_comp z (at_point t.smooth _) (at_point t.smooth _)).symm.trans
        (same.fderiv_eq (𝕜:=ℝ))
    have e' := congrArg ContinuousLinearMap.adjoint sub
    rw [ContinuousLinearMap.adjoint_comp,t.adjoint hz.1] at e'
    have u := congrArg (lift (Der r z).adjoint) k
    rwa [lift_comp,lift_comp,e'] at u
  rw [diff,diff,project_pull t hy,project_pull t hy,← d_pull t.smooth a,← d_pull t.smooth b]
  exact d_on_germ e

lemma diff_squared (a : Smooth α) : EqOn (diff r (diff r α)) 0 X := by
  have w := diff_wellDefined t (diff_smooth t a) (smooth_d a)
    (fun _ hx => diff_tangent t α _ hx)
  intro y hy
  rw [w hy,diff,d_d a,project,Pi.zero_apply,map_zero]

end
end RouteEight.Forms

/-! ## FormContract -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

section Contraction
variable {B E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {p : V I →L[ℝ] V I}

omit [LinearOrder I] in
lemma row_move (hp : p.adjoint=p) (T : V I →L[ℝ] B →L[ℝ] E) (A : V I →L[ℝ] B) :
    ∑ i, T (p (e i)) (A (e i)) = ∑ i, T (e i) (A (p (e i))) := by
  have h (i j : I) : p (e i) j=p (e j) i := by
    rw [← inner_e,← e_inner (p (e j)) i,← p.adjoint_inner_right,hp]
  have a (i) : T (p (e i)) (A (e i)) = ∑ j, p (e i) j • T (e j) (A (e i)) := by
    conv_lhs => rw [← e_sum (p (e i))]
    simp only [map_sum,map_smul,smul_apply,sum_apply]
  simp only [a]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  conv_rhs => rw [← map_sum_e A (p (e j)),map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,h]

end Contraction

variable {r : V I → V I} {X : Set (V I)} {x : V I} {α β : Form I}

def codiff (r : V I → V I) (α : Form I) : Form I :=
  fun x => -(∑ i, down (e i) (contract r α x (e i)))

variable (t : Tube X r)
include t

lemma diff_contract (hx : x∈X) (α : Form I) :
    diff r α x=∑ i, up (e i) (contract r α x (e i)) := by
  rw [diff,project,d,map_sum]
  simp only [lift_up]
  exact row_move (t.adjoint hx) up ((lift (Der r x)).comp (Der α x))


lemma contract_tangent (hx : x∈X) (α : Form I) (v : V I) :
    lift (Der r x) (contract r α x v)=contract r α x v := project_idem t hx _

lemma down_tangent (hx : x∈X) (v : V I) (b : A I) (tb : lift (Der r x) b=b) :
    lift (Der r x) (down v b)=down v b := by
  have b' := lift_down (Der r x) v b
  rw [tb] at b'
  conv_rhs => rw [b']
  conv_lhs => arg 2; rw [b']
  rw [project_idem t hx]

lemma codiff_tangent (α : Form I) : Tangent X r (codiff r α) := by
  intro y hy
  rw [codiff,map_neg,map_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => down_tangent t hy _ _ (contract_tangent t hy _ _)

lemma codiff_smooth (s : Smooth α) : Smooth (codiff r α) := by
  unfold codiff
  exact (ContDiff.sum (fun i _ => (down (e i)).contDiff.comp
    ((contract_smooth t s).clm_apply (contDiff_const (c:=e i))))).neg


end
end RouteEight.Forms

/-! ## FormAction -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

abbrev End (I : Type) [Fintype I] := V I →L[ℝ] V I

def spin : End I →L[ℝ] A I →L[ℝ] A I :=
  LinearMap.toContinuousLinearMap
    { toFun := act
      map_add' := by
        intro a b
        apply ContinuousLinearMap.ext
        intro z
        simp only [act_apply,add_apply,map_add,Finset.sum_add_distrib]
      map_smul' := by
        intro r a
        apply ContinuousLinearMap.ext
        intro z
        simp only [act_apply,RingHom.id_apply,smul_apply,map_smul,Finset.smul_sum] }

def climb : End I →L[ℝ] A I →L[ℝ] A I :=
  LinearMap.toContinuousLinearMap
    { toFun := raise
      map_add' := by
        intro a b
        apply ContinuousLinearMap.ext
        intro z
        simp only [raise_apply,add_apply,map_add,Finset.sum_add_distrib,smul_add]
      map_smul' := by
        intro r a
        apply ContinuousLinearMap.ext
        intro z
        simp only [raise_apply,RingHom.id_apply,smul_apply,map_smul,Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [smul_comm] }

lemma lift_climb (p g : End I) (self : p.adjoint=p) (a : A I) :
    lift p (raise g a) = raise (p.comp (g.comp p)) (lift p a) := by
  have u := row_move self up ((up.flip (lift p a)).comp (p.comp g))
  simp only [raise_apply,map_smul,map_sum,lift_up,ContinuousLinearMap.comp_apply]
  exact congrArg ((2:ℝ)⁻¹ • ·) u

lemma no_climb {p g : End I} (self : p.adjoint=p) (h : ∀ v, p (g (p v))=0) (a : A I) :
    lift p (raise g a)=0 := by
  rw [lift_climb p g self,show p.comp (g.comp p)=0 from ContinuousLinearMap.ext h]
  change climb 0 _=_
  rw [map_zero,zero_apply]

lemma no_spin {p g : End I} (h : ∀ v, p (g (p v))=0) (a : A I) :
    lift p (act g (lift p a))=0 := by
  induction a using generated with
  | unit => rw [lift_unit,act_unit,map_zero]
  | add a b ha hb => simp only [map_add,ha,hb,add_zero]
  | scale r a ha => simp only [map_smul,ha,smul_zero]
  | wedge v a ha =>
    rw [lift_up,act_up,map_add,lift_up,lift_up,h,map_zero,zero_apply,ha,map_zero,add_zero]

lemma lift_spin {p g : End I} (h : ∀ v, p (g v)=g (p v)) (a : A I) :
    lift p (act g a)=act g (lift p a) := by
  induction a using generated with
  | unit => rw [act_unit,map_zero,lift_unit,act_unit]
  | add a b ha hb => simp only [map_add,ha,hb]
  | scale r a ha => simp only [map_smul,ha]
  | wedge v a ha =>
    rw [act_up,map_add,lift_up,lift_up,lift_up,act_up,h,ha]

variable {p g : End I} {m : ℕ}

lemma commute_climb (h : Hermitian p g m) (a : A I) :
    lift p (raise g a)=raise g (lift p a) := by
  rw [lift_climb p g h.self]
  have e : p.comp (g.comp p)=g := by
    apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,h.projects,h.projected]
  rw [e]

lemma commute_spin (h : Hermitian p g m) (a : A I) :
    lift p (act g a)=act g (lift p a) :=
  lift_spin (fun v => (h.projects v).trans (h.projected v).symm) _

end
end RouteEight.Forms

/-! ## FormVector -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

def flux (α β : Form I) (x : V I) : V I :=
  ∑ i, ⟪up (e i) (α x),β x⟫ • e i

lemma flux_val (α β : Form I) (x v : V I) :
    ⟪v,flux α β x⟫ = ⟪up v (α x),β x⟫ := by
  rw [flux,inner_sum]
  conv_rhs => rw [← e_sum v,map_sum,sum_apply,sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_right,inner_e,map_smul,smul_apply,real_inner_smul_left,mul_comm]

lemma flux_coord (α β : Form I) (x : V I) (i : I) :
    flux α β x i = ⟪up (e i) (α x),β x⟫ := by rw [← e_inner,flux_val]

lemma flux_smooth {α β : Form I} (a : Smooth α) (b : Smooth β) : Smooth (flux α β) := by
  unfold flux
  exact ContDiff.sum fun i _ =>
    (((up (e i)).contDiff.comp a).inner ℝ b).smul (contDiff_const (c:=e i))

lemma flux_der {α β : Form I} (a : Smooth α) (b : Smooth β) (x v : V I) (i : I) :
    Der (flux α β) x v i =
      ⟪up (e i) (α x),Der β x v⟫+⟪up (e i) (Der α x v),β x⟫ := by
  have e' : (fun z => EuclideanSpace.proj (𝕜:=ℝ) i (flux α β z)) =
      fun z => ⟪up (e i) (α z),β z⟫ := funext fun z => flux_coord α β z i
  have z := der_lin (EuclideanSpace.proj (𝕜:=ℝ) i) (flux_smooth a b) x v
  have u : Smooth (fun z => up (e i) (α z)) := (up (e i)).contDiff.comp a
  rw [e',Der,fderiv_inner_apply ℝ (at_point u x) (at_point b x),
    show fderiv ℝ (fun z => up (e i) (α z)) x v=up (e i) (Der α x v) from der_lin _ a x v] at z
  exact z.symm

end
end RouteEight.Forms

/-! ## FormFlux -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

variable {r : V I → V I} {X : Set (V I)} {x : V I} {α β : Form I}
    (t : Tube X r)
include t

lemma flux_tangent (a : Tangent X r α) (b : Tangent X r β) (hx : x∈X) :
    Der r x (flux α β x)=flux α β x := by
  apply v_ext
  intro i
  rw [← e_inner,← t.symmetric hx,flux_val,flux_coord]
  have s := project_pair t hx (up (e i) (α x)) (β x)
  rwa [lift_up,a _ hx,b _ hx] at s

lemma diff_pair (hx : x∈X) (b : Tangent X r β) (α : Form I) :
    ⟪diff r α x,β x⟫ = ∑ i, ⟪up (e i) (Der α x (Der r x (e i))),β x⟫ := by
  rw [← sum_inner,← row_move (t.adjoint hx) up (Der α x),diff,project,d,map_sum,sum_inner,sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [project_pair t hx,b _ hx]
  have u := project_pair t hx (up (e i) (Der α x (e i))) (β x)
  rw [lift_up,b _ hx] at u
  rw [← u]
  have m := project_pair t hx (up (Der r x (e i)) (Der α x (e i))) (β x)
  rw [lift_up,t.idem hx,b _ hx] at m
  exact m

lemma codiff_pair (hx : x∈X) (a : Tangent X r α) (β : Form I) :
    -⟪α x,codiff r β x⟫ = ∑ i, ⟪up (e i) (α x),Der β x (Der r x (e i))⟫ := by
  let T := (innerSL ℝ (E:=A I)).comp (up.flip (α x))
  have f := row_move (t.adjoint hx) T ((Der β x).comp (Der r x))
  change (∑ i, ⟪up (Der r x (e i)) (α x),Der β x (Der r x (e i))⟫) =
    (∑ i, ⟪up (e i) (α x),Der β x (Der r x (Der r x (e i)))⟫) at f
  simp only [t.idem hx] at f
  rw [codiff,inner_neg_right,neg_neg,inner_sum,← f]
  apply Finset.sum_congr rfl
  intro i _
  rw [← up_pair,contract_apply,← project_pair t hx,lift_up,a _ hx]

lemma divergence_pair (s : Smooth α) (a : Tangent X r α)
    (u : Smooth β) (b : Tangent X r β) (hx : x∈X) :
    divAlong r (flux α β) x = ⟪diff r α x,β x⟫ - ⟪α x,codiff r β x⟫ := by
  simp only [divAlong,flux_der s u,Finset.sum_add_distrib,sub_eq_add_neg,
    diff_pair t hx b,codiff_pair t hx a,add_comm]

def dot (m : Mean X) (α β : Form I) : ℝ := m.val fun x => ⟪α x,β x⟫

lemma formal_adjoint (m : Volume X r) (s : Smooth α) (a : Tangent X r α)
    (u : Smooth β) (b : Tangent X r β) :
    dot m.toMean (diff r α) β = dot m.toMean α (codiff r β) := by
  let v := fun x => ⟪diff r α x,β x⟫
  let w := fun x => ⟪α x,codiff r β x⟫
  have h := m.stokes _ (flux_smooth s u) (fun _ hx => flux_tangent t a b hx)
  have hv : Continuous v := (diff_smooth t s).continuous.inner u.continuous
  have hw : Continuous w := s.continuous.inner (codiff_smooth t u).continuous
  have q := m.toMean.equal (t.div_smooth (flux_smooth s u)).continuousOn
    (hv.sub hw).continuousOn (fun _ hx => divergence_pair t s a u b hx)
  rw [map_sub,h,eq_comm,sub_eq_zero] at q
  exact q

end
end RouteEight.Forms

/-! ## FormKahler -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

structure Kahler (X : Set (V I)) (r : V I → V I) (j : V I → End I) (m : ℕ) : Prop extends Tube X r where
  complex : Smooth j
  metric : ∀ x∈X, Hermitian (Der r x) (j x) m
  parallel : ∀ x∈X, ∀ u v, Der r x (Der j x (Der r x u) (Der r x v)) = 0

def Lef (j : V I → End I) (α : Form I) : Form I := fun x => raise (j x) (α x)
def Low (j : V I → End I) (α : Form I) : Form I := fun x => (raise (j x)).adjoint (α x)
def twist (j : V I → End I) (α : Form I) : Form I := fun x => act (j x) (α x)

variable {X : Set (V I)} {r : V I → V I} {j : V I → End I} {m : ℕ}
    {α β : Form I} {x : V I}

namespace Kahler
variable (k : Kahler X r j m)
include k

lemma lef_smooth (s : Smooth α) : Smooth (Lef j α) := by
  unfold Lef
  exact (smooth_raise k.complex).clm_apply s

lemma twist_smooth (s : Smooth α) : Smooth (twist j α) := by
  unfold twist
  exact (smooth_act k.complex).clm_apply s

lemma low_smooth (s : Smooth α) : Smooth (Low j α) := by
  let T : (A I →L[ℝ] A I) →L[ℝ] A I →L[ℝ] A I :=
    ContinuousLinearMap.adjoint.toContinuousLinearMap
  exact (T.contDiff.comp (smooth_raise k.complex)).clm_apply s

lemma lef_tangent (a : Tangent X r α) : Tangent X r (Lef j α) := by
  intro y hy
  exact (k.metric _ hy).raised (a _ hy)

lemma low_tangent (a : Tangent X r α) : Tangent X r (Low j α) := by
  intro y hy
  apply equal_inner
  intro z
  rw [project_pair k.toTube hy,Low,(raise (j y)).adjoint_inner_left,
    (raise (j y)).adjoint_inner_left,← commute_climb (k.metric _ hy),
    ← project_pair k.toTube hy,a _ hy]

lemma twist_tangent (a : Tangent X r α) : Tangent X r (twist j α) := by
  intro y hy
  rw [twist,commute_spin (k.metric _ hy),a _ hy]

lemma lef_contract (s : Smooth α) (hx : x∈X) (v : V I) :
    contract r (Lef j α) x v = raise (j x) (contract r α x v) := by
  have h := der_bil (climb (I:=I)) k.complex s x (Der r x v)
  change Der (Lef j α) x (Der r x v) = raise (j x) (Der α x (Der r x v)) +
    raise (Der j x (Der r x v)) (α x) at h
  rw [contract_apply,h,map_add,commute_climb (k.metric _ hx),
    no_climb (k.toTube.adjoint hx) (k.parallel _ hx v),add_zero,contract_apply]

lemma twist_contract (s : Smooth α) (a : Tangent X r α) (hx : x∈X) (v : V I) :
    contract r (twist j α) x v = act (j x) (contract r α x v) := by
  have h := der_bil (spin (I:=I)) k.complex s x (Der r x v)
  change Der (twist j α) x (Der r x v) = act (j x) (Der α x (Der r x v)) +
    act (Der j x (Der r x v)) (α x) at h
  have z := no_spin (k.parallel _ hx v) (α x)
  rw [a _ hx] at z
  rw [contract_apply,h,map_add,commute_spin (k.metric _ hx),z,add_zero,contract_apply]

lemma lef_chain (s : Smooth α) :
    EqOn (diff r (Lef j α)) (Lef j (diff r α)) X := by
  intro y hy
  rw [diff_contract k.toTube hy,Lef,diff_contract k.toTube hy,map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [k.lef_contract s hy,raise_up]

lemma identity (s : Smooth α) (a : Tangent X r α) :
    EqOn (codiff r (Lef j α) - Lef j (codiff r α))
      (diff r (twist j α) - twist j (diff r α)) X := by
  intro y hy
  simp only [Pi.sub_apply,codiff,Lef,map_neg,map_sum,k.lef_contract s hy,
    down_raise (k.metric _ hy).skew,diff_contract k.toTube hy,twist,
    k.twist_contract s a hy,act_up,Finset.sum_add_distrib]
  abel
end Kahler

end
end RouteEight.Forms

/-! ## FormRotation -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]
variable {X Y : Set (V I)} {r s : V I → V I} {K0 : V I →L[ℝ] End I} {m n : ℕ}
  {x : V I}

omit [LinearOrder I] [LinearOrder J]

lemma sandwich (T : V J →L[ℝ] V I) (S : V I →L[ℝ] V J)
    (e' : ∀ v, S (T v)=v) :
    (∑ i, ⟪e i,T (S (e i))⟫)=(Fintype.card J:ℝ) := by
  have a (i : I) :
      ⟪e i,T (S (e i))⟫=∑ j, (S (e i)) j * (T (e j)) i := by
    conv_lhs => rw [← map_sum_e T (S (e i))]
    simp only [inner_sum,real_inner_smul_right,e_inner]
  have b (j : J) : ∑ i, (S (e i)) j * (T (e j)) i=1 := by
    have u := congrArg (fun v : V J => ⟪e j,v⟫) ((map_sum_e S (T (e j))).trans (e' (e j)))
    simpa only [inner_sum,real_inner_smul_right,e_inner,e_val,if_true,mul_comm] using u
  simp only [a]
  rw [Finset.sum_comm]
  simp [b]

structure Plane (p : End I) (m : ℕ) : Prop where
  factors : ∃ (T : V (Fin m × Bool) →L[ℝ] V I) (S : V I →L[ℝ] V (Fin m × Bool)),
    (∀ v, S (T v)=v) ∧ (∀ v, p v=T (S v))

lemma Plane.total {p : End I} (h : Plane p m) :
    (∑ i, ⟪e i,p (e i)⟫) = 2*(m:ℝ) := by
  obtain ⟨T,S,a,b⟩ := h.factors
  simp only [b,sandwich T S a,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_ofNat,mul_comm]

lemma Plane.size {p j : End I} (h : Plane p m) (sk : j.adjoint= -j)
    (sq : ∀ v, j (j v) = -p v) : mass j=m := by
  have t (i : I) : ⟪j (e i),j (e i)⟫=⟪e i,p (e i)⟫ := by
    rw [← j.adjoint_inner_right,sk,neg_apply,sq,neg_neg]
  rw [mass]
  simp only [t,h.total,← mul_assoc,inv_mul_cancel₀ (two_ne_zero (α:=ℝ)),one_mul]

def rotated (K : V I →L[ℝ] End I) (r : V I → V I) (x : V I) : End I :=
  (K x).comp (Der r x)

structure Rotation (X : Set (V I)) (r : V I → V I) (K : V I →L[ℝ] End I) (m : ℕ) : Prop
    extends Tube X r where
  skew : ∀ x∈X, (K x).adjoint= -K x
  tangent : ∀ x∈X, ∀ v, Der r x (K x (Der r x v)) = K x (Der r x v)
  square : ∀ x∈X, ∀ v, K x (K x (Der r x v)) = -Der r x v
  normal : ∀ x∈X, ∀ u v, K x (K (Der r x u) (Der r x v))=0
  plane : ∀ x∈X, Plane (Der r x) m

end
end RouteEight.Forms

/-! ## ModelMetric -/

namespace RouteEight.Models
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter Metric Module
open OMA.S_wp_hodge_conjecture BertiniGeometry
variable {n d m : ℕ} {X : Set (HSpace n)}
  {z w : HChartSpace (n+1)} {x y a b c : HSpace n}

open RouteEight.Fock RouteEight.Forms

def tr (n : ℕ) : HSpace n →ₗ[ℂ] ℂ where
  toFun a := ∑ i, a (i,i)
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' r _ := by simp only [Pi.smul_apply,Finset.smul_sum,RingHom.id_apply]

lemma tr_apply (a : HSpace n) : tr n a=∑ i, a (i,i) := rfl

lemma tr_product (a b : HSpace n) : tr n (product n a b)=tr n (product n b a) := by
  simp only [tr_apply,product_apply]
  rw [Finset.sum_comm]
  simp only [mul_comm]

lemma eucl_dot (a b : HSpace n) :
    ⟪toEucl n a,toEucl n b⟫=(tr n (product n a (dagger n b))).re := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type,tr_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type,product_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_bool,dagger_apply]
  change ⟪(a (i,j)).im,(b (i,j)).im⟫+⟪(a (i,j)).re,(b (i,j)).re⟫ =
    (a (i,j)*star (b (i,j))).re
  simp only [Real.inner_apply,Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
  ring

lemma spin_skew (h : dagger n x=x) (a b : HSpace n) :
    ⟪toEucl n (spin n x a),toEucl n b⟫ = -⟪toEucl n a,toEucl n (spin n x b)⟫ := by
  rw [eucl_dot,eucl_dot,← Complex.neg_re]
  congr 1
  rw [spin_val,spin_val,dagger_smul,map_sub,dagger_mul,dagger_mul,h,
    product_smul_left,product_smul_right,map_sub,sub_apply,map_sub,map_smul,map_smul,
    map_sub,map_sub,product_assoc a x,← product_assoc a (dagger n b),
    product_assoc x a,tr_product x,Complex.star_def,Complex.conj_I,neg_smul,neg_neg]

def K (n : ℕ) : V (EuclIdx n) →L[ℝ] End (EuclIdx n) :=
  let e := (toEucl n).toContinuousLinearMap
  let d := (toEucl n).symm.toContinuousLinearMap
  (ContinuousLinearMap.compL ℝ _ _ _ e).comp
    (((ContinuousLinearMap.compL ℝ _ _ _).flip d).comp ((spin n).comp d))

lemma K_eval (x v : HSpace n) :
    K n (toEucl n x) (toEucl n v) = toEucl n (spin n x v) := by
  change toEucl n (spin n ((toEucl n).symm (toEucl n x))
    ((toEucl n).symm (toEucl n v))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply,ContinuousLinearEquiv.symm_apply_apply]

lemma K_skew (h : dagger n x=x) : (K n (toEucl n x)).adjoint= -K n (toEucl n x) := by
  apply ContinuousLinearMap.ext
  intro u
  apply v_ext
  intro i
  rw [← inner_e,← inner_e,ContinuousLinearMap.adjoint_inner_left,neg_apply,inner_neg_left]
  obtain ⟨a,rfl⟩ := (toEucl n).surjective u
  obtain ⟨b,hb⟩ := (toEucl n).surjective (e i)
  rw [← hb,K_eval,K_eval,spin_skew h,neg_neg]

end
end RouteEight.Models

/-! ## ModelTube -/

namespace RouteEight.Models
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter Metric Module
open OMA.S_wp_hodge_conjecture BertiniGeometry
variable {n d m : ℕ} {X : Set (HSpace n)}
  {z w : HChartSpace (n+1)} {x y a b c : HSpace n}
open RouteEight.Fock RouteEight.Forms RouteEight.Adjacent RouteEight.TaylorRead
open Real (smoothTransition)
abbrev E (n : ℕ) := EuclSpace n
def points (X : Set (HSpace n)) := toEucl n '' X

variable {p : HSpace n → HSpace n} {r : E n → E n}

lemma smooth_near (sm : SmoothProj n d X) (hp : minimizes (toEucl n) X p) :
    ∃ r : HSpace n → HSpace n, Smooth r ∧ ∀ x∈X, r =ᶠ[𝓝 x] p := by
  have c := isCompact_of_projAlg sm.1
  let W := {x | localFactor X d p x}
  have ow : IsOpen W := localFactor.openness X d p
  obtain ⟨b,supp,hb,bd⟩ := ow.exists_contDiff_support_eq (n:=⊤)
  have pos (x) (hx : x ∈ X) : 0 < b x := by
    have nz : x ∈ Function.support b := supp.symm ▸ (show x ∈ W from hp.localFactor sm hx)
    exact lt_of_le_of_ne (bd (mem_range_self x)).1 (Ne.symm nz)
  obtain ⟨x,hx,lo⟩ := c.exists_isMinOn sm.2.1.nonempty hb.continuous.continuousOn
  let a := b x / 3
  have pa : 0 < a := div_pos (pos _ hx) (by norm_num)
  let χ := fun y => smoothTransition (b y / a - 1)
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((hb.div_const a).sub contDiff_const)
  let r := fun y => χ y • p y
  have hr : ContDiff ℝ ∞ r := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ W
    · exact hχ.contDiffAt.smul (localFactor.analytic hy).contDiffAt
    have by0 : b y = 0 := by
      by_contra nz
      exact hy (supp ▸ (show y ∈ Function.support b from nz))
    have dead : r =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hb.continuous.continuousAt.eventually
        (gt_mem_nhds (by rwa [by0] : b y < a))] with z hz
      have q : b z / a - 1 ≤ 0 := sub_nonpos.mpr (div_le_one_of_le₀ hz.le pa.le)
      simp [r,χ,Real.smoothTransition.zero_of_nonpos q]
    exact contDiffAt_const.congr_of_eventuallyEq dead
  have above (y) (hy : y ∈ X) : 2*a < b y := by
    have h : b x ≤ b y := lo hy
    unfold a
    linarith [pos x hx]
  have same (y) (hy : 2*a < b y) : r y = p y := by
    have q : 1 ≤ b y / a - 1 := by linarith [(le_div_iff₀ pa).mpr hy.le]
    simp only [r,χ,Real.smoothTransition.one_of_one_le q,one_smul]

  refine ⟨r,hr,fun z hz => ?_⟩
  filter_upwards [hb.continuous.continuousAt.eventually (lt_mem_nhds (above z hz))] with y hy
  exact same y hy

structure MetricTube (X : Set (HSpace n)) (r : E n → E n) (p : HSpace n → HSpace n) : Prop
    extends Tube (points X) r where
  nearest : minimizes (toEucl n) X p
  same : ∀ x∈X, r =ᶠ[𝓝 (toEucl n x)] (toEucl n) ∘ p ∘ (toEucl n).symm

lemma metric_tube (sm : SmoothProj n d X) : ∃ r p, MetricTube X r p := by
  have c := isCompact_of_projAlg sm.1
  obtain ⟨p,hp⟩ := minimizes.exists (toEucl n) c sm.2.1.nonempty
  obtain ⟨q,hq,w⟩ := smooth_near sm hp
  let e := toEucl n
  let r := e ∘ q ∘ e.symm
  have s (x) (hx : x∈X) : r =ᶠ[𝓝 (e x)] e ∘ p ∘ e.symm := by
    have t : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      simpa only [e.symm_apply_apply] using (e.symm.continuous.continuousAt (x:=e x)).tendsto
    filter_upwards [t.eventually (w x hx)] with y hy
    exact congrArg e hy
  refine ⟨r,p,⟨⟨c.image e.continuous,sm.2.1.nonempty.image _,e.contDiff.comp
    (hq.comp e.symm.contDiff),?_⟩,hp,s⟩⟩
  rintro _ ⟨x,hx,rfl⟩
  filter_upwards [s x hx] with y hy
  rw [hy]
  refine ⟨⟨_,(hp _).1,rfl⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have a := (hp (e.symm y)).2 z hz
  change ‖e (e.symm y)-e (p (e.symm y))‖ ≤ ‖e (e.symm y)-e z‖ at a
  rw [e.apply_symm_apply] at a
  rw [dist_eq_norm,dist_eq_norm]
  exact a

end
end RouteEight.Models

/-! ## DualCap -/

namespace RouteEight.Duality
noncomputable section
open scoped Classical Topology
open Set Filter Metric
open OMA.S_wp_hodge_conjecture
open CapChain (on_eq boundary_atom cap_boundary linear_in cap_in)
open RouteEight.Helpers (smooth_plus smooth_precompose)
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open LocalCap

abbrev Cochain (p : ℕ) (E : Type) [TopologicalSpace E] := Chain p E →ₗ[ℚ] ℚ

def cob {E : Type} [TopologicalSpace E] {p : ℕ} (α : Cochain p E) : Cochain (p+1) E :=
  α.comp (boundary p)

def first {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V) : Simplex p V :=
  s.comp ⟨_root_.stdSimplex.map
    (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))), _root_.stdSimplex.continuous_map _⟩

def lastPart {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (s : Simplex j V) : Simplex t V :=
  s.comp ⟨_root_.stdSimplex.map
    (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))), _root_.stdSimplex.continuous_map _⟩

def hit {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Cochain p V) : Chain j V →ₗ[ℚ] Chain t V :=
  Finsupp.linearCombination ℚ fun s =>
    (α (Finsupp.single (first p t d s) 1)) • Finsupp.single (lastPart p t d s) (1 : ℚ)

lemma hit_one {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
    (d : t+p = j) (α : Cochain p V) (s : Simplex j V) :
    hit p t d α (Finsupp.single s 1) =
      (α (Finsupp.single (first p t d s) 1)) • Finsupp.single (lastPart p t d s) (1 : ℚ) := by
  simp only [hit,Finsupp.linearCombination_single,one_smul]

def sign : ℕ → ℚ
  | 0 => 1
  | p+1 => -(-1:ℚ)^p * sign p

variable {E : Type} [MetricSpace E] {X K L D : Set E} {p j s N : ℕ}

lemma sign_ne (p : ℕ) : sign p ≠ 0 := by
  induction p with
  | zero => simp [sign]
  | succ p ih => exact mul_ne_zero (by simp) ih

lemma cob_cob (α : Cochain p E) : cob (cob α) = 0 := by
  apply LinearMap.ext
  intro b
  change α (boundary p (boundary (p+1) b)) = 0
  rw [bd_bd,map_zero]

lemma cob_sub (α β : Cochain p E) : cob (α-β) = cob α - cob β := rfl

def cap (j : ℕ) (e : j+p=N) (α : Cochain p E) (z : Chain N E) :=
  sign p • hit p j e α z

lemma cap_in_set (e : j+p=N) (α : Cochain p E) {z : Chain N E} (hz : On X z) :
    On X (cap j e α z) :=
  On.scale (cap_in (by intros; rfl) hit_one e α hz) _

lemma cap_sub (e : j+p=N) (α β : Cochain p E) (z : Chain N E) :
    cap j e (α-β) z = cap j e α z - cap j e β z := by
  unfold cap
  rw [← smul_sub]
  congr 1
  apply WordPrism.agree (hit p j e (α-β)) (hit p j e α - hit p j e β) z
  intro t _
  rw [LinearMap.sub_apply,hit_one,hit_one,hit_one,LinearMap.sub_apply,sub_smul]


lemma cap_bd (e : j+1+p=N) (α : Cochain p E) (z : Chain N E) (hz : IsCycle z) :
    boundary j (cap (j+1) e α z) = cap j (by omega) (cob α) z := by
  cases N with
  | zero => omega
  | succ N =>
    have d : j+p=N := by omega
    have h := cap_boundary (by intros; rfl) (by intros; rfl) hit_one d α z
    rw [show boundary N z = 0 from hz,map_zero] at h
    have g := congrArg ((-1:ℚ)^p • ·) h
    simp only [smul_zero,smul_add,smul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul] at g
    unfold cap cob
    rw [map_smul,sign,neg_mul,mul_comm,neg_smul,← smul_smul]
    rw [← smul_neg]
    exact congrArg (sign p • ·) (eq_neg_of_add_eq_zero_right g.symm)

lemma cap_move (e : j+p=N) (α : Cochain p E) (w : Chain (N+1) E) :
    cap j e α (boundary N w) = boundary j ((-1:ℚ)^p • cap (j+1) (by omega) α w) +
      (-1:ℚ)^(p+1) • cap j (by omega) (cob α) w := by
  unfold cap cob
  rw [cap_boundary (by intros; rfl) (by intros; rfl) hit_one e,smul_add,add_comm,
    map_smul,map_smul,smul_comm,sign,smul_smul,pow_succ]
  have h : (-1:ℚ)^p * -1 * (-(-1:ℚ)^p * sign p) = sign p := by
    calc
      _ = ((-1:ℚ)^p * (-1:ℚ)^p) * sign p := by ring
      _ = _ := by rw [← mul_pow]; simp
  rw [smul_smul,h]


structure Track (X : Set E) (N : ℕ) where
  T : ℕ → Chain N E
  t : ∀ n, On X (T n)
  z : ∀ n, IsCycle (T n)
  live : ∀ n x, x ∈ X → ¬ Van X {x} (T n)
  small : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ (T n).support, ∀ u v, dist (s u) (s v) < ε
  step : ∀ n, subdivision N (T n) = T (n+1)

namespace Track
variable (m : Track X N)

def W (n : ℕ) := correction N (m.T n)

lemma W_in (n : ℕ) : On X (m.W n) := correction_inside _ (m.t n)

lemma W_bd (n : ℕ) : boundary N (m.W n) = m.T n - m.T (n+1) :=
  (boundary_correction_cycle _ (m.z n)).trans (by rw [m.step])

lemma W_fine {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s ∈ (m.W n).support, ∀ u v, dist (s u) (s v) < ε := by
  filter_upwards [m.small ε pos] with n h
  intro t ht u v
  obtain ⟨s,hs,sub⟩ := correction_ranges (m.T n) t (Finsupp.mem_support_iff.mp ht)
  obtain ⟨x,hx⟩ := sub (mem_range_self u)
  obtain ⟨y,hy⟩ := sub (mem_range_self v)
  rw [← hx,← hy]
  exact h s hs x y

def A (j : ℕ) (e : j+p=N) (α : Cochain p E) (n : ℕ) := cap j e α (m.T n)

def B (j : ℕ) (e : j+p=N+1) (α : Cochain p E) (n : ℕ) :=
  (-1:ℚ)^p • cap j e α (m.W n)

lemma A_in (e : j+p=N) (α : Cochain p E) (n : ℕ) : On X (m.A j e α n) :=
  cap_in_set e α (m.t n)

lemma B_in (e : j+p=N+1) (α : Cochain p E) (n : ℕ) : On X (m.B j e α n) :=
  (cap_in_set e α (m.W_in n)).scale _

lemma A_sub (e : j+p=N) (α β : Cochain p E) (n : ℕ) :
    m.A j e (α-β) n = m.A j e α n - m.A j e β n :=
  cap_sub e α β _


lemma B_sub (e : j+p=N+1) (α β : Cochain p E) (n : ℕ) :
    m.B j e (α-β) n = m.B j e α n - m.B j e β n := by
  rw [B,B,B,cap_sub,smul_sub]

lemma A_bd (e : j+1+p=N) (α : Cochain p E) (n : ℕ) :
    boundary j (m.A (j+1) e α n) = m.A j (by omega) (cob α) n :=
  cap_bd e α _ (m.z n)

lemma A_move (e : j+p=N) (α : Cochain p E) (n : ℕ) :
    m.A j e α n - m.A j e α (n+1) = boundary j (m.B (j+1) (by omega) α n) +
      m.B j (by omega) (cob α) n := by
  have h := cap_move e α (m.W n)
  rw [m.W_bd] at h
  simpa only [A,B,cap,map_sub,smul_sub] using h

end Track

end
end RouteEight.Duality

/-! ## DualGerm -/

namespace RouteEight.Duality
noncomputable section
open scoped Classical Topology
open Set Filter Metric
open OMA.S_wp_hodge_conjecture
open CapChain (on_eq boundary_atom cap_boundary linear_in cap_in)
open RouteEight.Helpers (smooth_plus smooth_precompose)
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open LocalCap

variable {E : Type} [MetricSpace E] {X K L D : Set E} {p j s N : ℕ}

def Silent (X U : Set E) (α : Cochain p E) :=
  ∀ c, On (X ∩ U) c → α c = 0

def silence (X : Set E) (α : Cochain p E) := ⋃ U : Set E, ⋃ (_ : IsOpen U), ⋃ (_ : Silent X U α), U

def Gone (X K : Set E) (α : Cochain p E) := K ⊆ silence X α

variable {α β γ : Cochain p E} {x : E}

lemma open_silence (X : Set E) (α : Cochain p E) : IsOpen (silence X α) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun o => isOpen_iUnion fun _ => o

lemma Silent.near (h : Silent X D α) (o : IsOpen D) : Gone X D α :=
  fun _ hx => mem_iUnion.mpr ⟨D,mem_iUnion.mpr ⟨o,mem_iUnion.mpr ⟨h,hx⟩⟩⟩

lemma Silent.at_pt (h : Silent X D α) (o : IsOpen D) (hx : x ∈ D) : x ∈ silence X α :=
  h.near o hx

lemma silent_nbhd (h : x ∈ silence X α) : ∃ D, IsOpen D ∧ x ∈ D ∧ Silent X D α := by
  obtain ⟨U,h⟩ := mem_iUnion.mp h
  obtain ⟨o,h⟩ := mem_iUnion.mp h
  obtain ⟨e,h⟩ := mem_iUnion.mp h
  exact ⟨U,o,h,e⟩

lemma Gone.restrict (h : Gone X K α) (i : D ⊆ K) : Gone X D α := i.trans h

lemma Gone.union (h : Gone X K α) (g : Gone X L α) : Gone X (K ∪ L) α := union_subset h g

lemma Gone.sub (h : Gone X K α) (g : Gone X K β) : Gone X K (α-β) := by
  intro x hx
  obtain ⟨A,o,u,f⟩ := silent_nbhd (h hx)
  obtain ⟨B,d,v,k⟩ := silent_nbhd (g hx)
  refine Silent.at_pt (D:=A ∩ B) ?_ (o.inter d) ⟨u,v⟩
  intro c hc
  rw [LinearMap.sub_apply,f c (hc.mono (inter_subset_inter_right _ inter_subset_left)),
    k c (hc.mono (inter_subset_inter_right _ inter_subset_right)),sub_zero]

lemma Gone.coboundary (h : Gone X K α) : Gone X K (cob α) := by
  intro x hx
  obtain ⟨A,o,u,f⟩ := silent_nbhd (h hx)
  exact Silent.at_pt (fun _ hc => f _ hc.bd) o u

lemma gone_zero (X K : Set E) (p : ℕ) : Gone X K (0 : Cochain p E) :=
  (Silent.near (fun _ _ => rfl) isOpen_univ).restrict (subset_univ _)

lemma Gone.swap (h : Gone X K (α-β)) : Gone X K (β-α) := by
  simpa only [zero_sub,neg_sub] using (gone_zero X K p).sub h

lemma Gone.join (h : Gone X K (α-β)) (g : Gone X K (β-γ)) : Gone X K (α-γ) := by
  have e := h.sub g.swap
  rwa [show α-β-(γ-β) = α-γ by abel] at e

lemma Gone.patch (ck : IsClosed K) (cl : IsClosed L) (h : Gone X (K ∩ L) (α-β)) :
    ∃ γ, Gone X K (γ-α) ∧ Gone X L (γ-β) := by
  let O := silence X (α-β)
  have d : Disjoint (K ∩ Oᶜ) L := disjoint_left.mpr fun _ hk hl => hk.2 (h ⟨hk.1,hl⟩)
  obtain ⟨A,B,oa,ob,a,b,dis⟩ :=
    normal_separation (ck.inter (open_silence _ _).isClosed_compl) cl d
  let z := (_root_.stdSimplex.vertex 0 : BarySimplex p)
  let γ : Cochain p E := Finsupp.linearCombination ℚ fun t =>
    if t z ∈ A then α (Finsupp.single t 1) else β (Finsupp.single t 1)
  have val (s : Simplex p E) : γ (Finsupp.single s 1) =
      if s z ∈ A then α (Finsupp.single s 1) else β (Finsupp.single s 1) := by
    simp only [γ,Finsupp.linearCombination_single,one_smul]
  refine ⟨γ,?_,?_⟩
  · intro x hx
    by_cases ho : x ∈ O
    · obtain ⟨D,o,xd,e⟩ := silent_nbhd ho
      refine Silent.at_pt ?_ o xd
      intro c hc
      rw [LinearMap.sub_apply,sub_eq_zero]
      apply on_eq
      intro s hs
      have eq := e _ (On.atom 1 (hc _ hs))
      rw [LinearMap.sub_apply,sub_eq_zero] at eq
      rw [val,eq,ite_self]
    refine Silent.at_pt ?_ oa (a ⟨hx,ho⟩)
    intro c hc
    rw [LinearMap.sub_apply,sub_eq_zero]
    apply on_eq
    intro s hs
    rw [val,if_pos (hc _ hs z).2]
  intro x hx
  refine Silent.at_pt ?_ ob (b hx)
  intro c hc
  rw [LinearMap.sub_apply,sub_eq_zero]
  apply on_eq
  intro s hs
  rw [val,if_neg (fun e => disjoint_left.mp dis e (hc _ hs z).2)]


lemma Gone.ball (ck : IsCompact K) (h : Gone X K α) :
    ∃ ε > (0:ℝ), ∀ x ∈ K, Silent X (Metric.ball x ε) α := by
  let I := {D : Set E // IsOpen D ∧ Silent X D α}
  have cov : K ⊆ ⋃ D : I, D.val := by
    intro x hx
    obtain ⟨D,o,m,e⟩ := silent_nbhd (h hx)
    exact mem_iUnion.mpr ⟨⟨D,o,e⟩,m⟩
  obtain ⟨ε,pos,s⟩ := lebesgue_number_lemma_of_metric ck (fun i : I => i.property.1) cov
  refine ⟨ε,pos,?_⟩
  intro x hx c hc
  obtain ⟨D,e⟩ := s x hx
  exact D.property.2 c (hc.mono (inter_subset_inter_right _ e))

lemma Gone.cap_uniform (ck : IsCompact K) (h : Gone X K α) :
    ∃ D, IsOpen D ∧ K ⊆ D ∧ ∃ ε > (0:ℝ), ∀ {N j : ℕ} (e : j+p=N) (z : Chain N E),
      On X z → (∀ s ∈ z.support, ∀ u v, dist (s u) (s v) < ε) → On Dᶜ (cap j e α z) := by
  obtain ⟨r,pos,localize⟩ := h.ball ck
  let ε := r/2
  have pe : 0 < ε := half_pos pos
  refine ⟨thickening ε K,isOpen_thickening,self_subset_thickening pe _,ε,pe,?_⟩
  intro N j e z hz fine
  apply On.scale
  apply linear_in
  intro s hs
  rw [hit_one]
  by_cases u : ∀ t, s t ∉ thickening ε K
  · exact On.scale (On.atom 1 (fun t => u (_root_.stdSimplex.map
      (fun i : Fin (j+1) => (⟨p+i.val, by omega⟩ : Fin (N+1))) t))) _
  push Not at u
  obtain ⟨t,ht⟩ := u
  obtain ⟨x,hx,tx⟩ := mem_thickening_iff.mp ht
  have hit (v) : s v ∈ X ∩ Metric.ball x r := by
    refine ⟨hz s hs v,mem_ball.mpr ?_⟩
    have le := fine s (Finsupp.mem_support_iff.mpr hs) v t
    exact lt_of_le_of_lt (dist_triangle _ (s t) _)
      ((add_lt_add le tx).trans_eq (add_halves r))
  have f : On (X ∩ Metric.ball x r) (Finsupp.single (first p j e s) 1) :=
    On.atom _ (fun _ => hit _)
  rw [localize _ hx _ f,zero_smul]
  exact On.zero _

lemma Gone.A_off (h : Gone X K α) (ck : IsCompact K)
    (m : Track X N) (e : j+p=N) :
    ∀ᶠ n in atTop, On Kᶜ (m.A j e α n) := by
  obtain ⟨D,_,s,ε,hε,f⟩ := h.cap_uniform ck
  filter_upwards [m.small ε hε] with n u
  exact (f e _ (m.t n) u).mono (compl_subset_compl.mpr s)

lemma Gone.B_off_near (h : Gone X K α) (ck : IsCompact K)
    (m : Track X N) (e : j+p=N+1) :
    ∃ D, IsOpen D ∧ K ⊆ D ∧ ∀ᶠ n in atTop, On Dᶜ (m.B j e α n) := by
  obtain ⟨D,o,s,ε,hε,f⟩ := h.cap_uniform ck
  refine ⟨D,o,s,?_⟩
  filter_upwards [m.W_fine hε] with n u
  exact (f e _ (m.W_in n) u).scale _

lemma Gone.B_off (h : Gone X K α) (ck : IsCompact K)
    (m : Track X N) (e : j+p=N+1) :
    ∀ᶠ n in atTop, On Kᶜ (m.B j e α n) := by
  obtain ⟨D,_,s,h⟩ := h.B_off_near ck m e
  exact h.mono fun n hn => hn.mono (compl_subset_compl.mpr s)

end
end RouteEight.Duality

/-! ## DualSmall -/

namespace RouteEight.Duality
noncomputable section
open scoped Classical Topology
open Set Filter Metric
open OMA.S_wp_hodge_conjecture
open CapChain (on_eq boundary_atom cap_boundary linear_in cap_in)
open RouteEight.Helpers (smooth_plus smooth_precompose)
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open LocalCap
lemma factor_on {A B : Type} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    (M : Submodule ℚ A) (F : A →ₗ[ℚ] B) (L : A →ₗ[ℚ] ℚ)
    (h : ∀ x ∈ M, F x = 0 → L x = 0) :
    ∃ H : B →ₗ[ℚ] ℚ, ∀ x ∈ M, L x = H (F x) := by
  let G := M.map (F.prod L)
  have miss : ((0:B),(1:ℚ)) ∉ G := by
    rintro ⟨x,hx,hg⟩
    exact zero_ne_one ((h x hx (congrArg Prod.fst hg)).symm.trans (congrArg Prod.snd hg))
  obtain ⟨g,hg,one⟩ := LinearMap.exists_extend_of_notMem (0 : G →ₗ[ℚ] ℚ) miss (-1)
  refine ⟨g.comp (LinearMap.inl ℚ B ℚ),?_⟩
  intro x hx
  have e : g (F x, L x) = 0 := LinearMap.ext_iff.mp hg ⟨(F x,L x),x,hx,rfl⟩
  have decomp : (F x,L x) = (F x,0) + L x • ((0:B),(1:ℚ)) := by
    ext <;> simp
  rw [decomp,map_add,map_smul,one,smul_eq_mul,mul_neg_one,← sub_eq_add_neg,sub_eq_zero] at e
  exact e.symm


variable {E : Type} [MetricSpace E] {X K L D : Set E} {p j s N : ℕ}

variable {I : Type} {O : I → Set E}

lemma small_from_ranges {a : Chain j E} {b : Chain s E} (h : a ∈ small j O)
    (r : ∀ t, b t ≠ 0 → ∃ z ∈ a.support, range t ⊆ range z) : b ∈ small s O := by
  apply (mem_small O _).mpr
  intro t ht
  obtain ⟨z,hz,sub⟩ := r t (Finsupp.mem_support_iff.mp ht)
  obtain ⟨i,hi⟩ := (mem_small O _).mp h z hz
  refine ⟨i,?_⟩
  intro x
  obtain ⟨y,eq⟩ := sub (mem_range_self x)
  exact eq ▸ hi y

lemma zero_small {α : Cochain p E} (f : ∀ i, Silent X (O i) α)
    {c : Chain p E} (hc : On X c) (h : c ∈ small p O) : α c = 0 := by
  apply on_eq α 0 c
  intro z hz
  obtain ⟨i,g⟩ := (mem_small O _).mp h z (Finsupp.mem_support_iff.mpr hz)
  exact f i _ (On.atom 1 fun y => ⟨hc _ hz y,g y⟩)

lemma small_boundary (α : Cochain p E) (f : ∀ i, Silent X (O i) (cob α))
    (n : ℕ) (b : Chain (p+1) E) (hb : On X b) (h : boundary p b ∈ small p O)
    (sm : (subdivision (p+1))^[n] b ∈ small (p+1) O) : α (boundary p b) = 0 := by
  induction n generalizing b with
  | zero => exact zero_small f hb sm
  | succ n ih =>
    rw [Function.iterate_succ_apply] at sm
    have g := small_from_ranges h (subdivision_ranges _)
    rw [← boundary_subdivision] at g
    have low := ih _ (iterate_inside 1 b hb) g sm
    have z : α (boundary p (correction p (boundary p b))) = 0 :=
      zero_small f (correction_inside _ hb.bd) (small_from_ranges h (correction_ranges _))
    change α (boundary p (subdivision (p+1) b)) = 0 at low
    have e := congrArg (α ∘ boundary p) (boundary_correction_succ p b)
    simp only [Function.comp_apply,bd_bd,map_sub,map_zero,low,z,sub_zero] at e
    exact e.symm

lemma small_fill_zero {α : Cochain p E} (s : K ⊆ X)
    (op : ∀ i, IsOpen (O i)) (cov : K ⊆ ⋃ i, O i)
    (f : ∀ i, Silent X (O i) (cob α)) {a : Chain p E} (ha : a ∈ small p O)
    (fill : Fills K a) : α a = 0 := by
  obtain ⟨b,hb,rfl⟩ := fill
  obtain ⟨n,g⟩ := eventually_subordinate b O op
    (fun _ hs y => mem_iUnion.mp (cov (hb.support hs y)))
  exact small_boundary α f n _ (hb.mono s) ha (g n le_rfl)

def neighborhoods (X : Set E) (α : Cochain p E) :=
  {D : Set E // IsOpen D ∧ Silent X D α}

lemma quiet_cover {β : Cochain p E} (h : Gone X K β) :
    K ⊆ ⋃ U : neighborhoods X β, U.val := by
  intro x hx
  obtain ⟨U,o,v,u⟩ := silent_nbhd (h hx)
  exact mem_iUnion.mpr ⟨⟨U,o,u⟩,v⟩

lemma primitive_of_fill {α : Cochain (p+1) E} (o : IsOpen D) (sub : K ⊆ D) (kx : K ⊆ X)
    (h : Gone X (X ∩ D) (cob α))
    (fill : ∀ a : Chain (p+1) E, On (X ∩ D) a → IsCycle a → Fills (X ∩ D) a) :
    ∃ β, Gone X K (cob β-α) := by
  let O := fun U : neighborhoods X (cob α) => U.val
  let M := small (p+1) O ⊓ SmallChainsProof.W863SupportClasses.supportedChains (p+1) (X ∩ D)
  have z (a) (ha : a ∈ M) (za : boundary p a = 0) : α a = 0 :=
    small_fill_zero (K:=X ∩ D) (O:=O) inter_subset_left (fun U => U.property.1) (quiet_cover h)
      (fun U => U.property.2) ha.1 (fill a ((On.mem _ _).mp ha.2) za)
  obtain ⟨β,e⟩ := factor_on M (boundary p) α z
  refine ⟨β,?_⟩
  intro x hx
  obtain ⟨U,ou,u,g⟩ := silent_nbhd (h ⟨kx hx,sub hx⟩)
  refine Silent.at_pt ?_ (o.inter ou) ⟨sub hx,u⟩
  intro a ha
  rw [LinearMap.sub_apply,sub_eq_zero]
  exact (e a ⟨(mem_small _ _).mpr fun _ hs =>
    ⟨⟨U,ou,g⟩,fun y => (ha.support hs y).2.2⟩,
    (On.mem _ _).mpr (ha.mono fun _ w => ⟨w.1,w.2.1⟩)⟩).symm


variable [Zero E] {q : ℕ} {l r : Fin q → ℝ}

lemma convex_window (w : Window X (Fin q → ℝ)) {U : Set (Fin q → ℝ)}
    (cv : Convex ℝ U) (ne : U.Nonempty) (c : Chain j E)
    (h : On (w.g '' U) c) (z : LocalCap.Closed c) : Fills (w.g '' U) c := by
  have sub := w.image_dom U
  have map : MapsTo w.f (w.g '' U) U := by
    rintro _ ⟨x,hx,rfl⟩
    rwa [w.right]
  have con := w.df.mono sub
  have a := fill_convex cv ne (h.send_to con map) (send_closed z con h)
  have b := a.send_to w.dg.continuousOn (mapsTo_image w.g U)
  rwa [send_back con w.dg.continuousOn map (fun x hx => w.left x (sub hx)) h] at b

lemma window_nbhd (w : Window X (Fin q → ℝ)) (b : l ≤ r)
    {O : Set E} (o : IsOpen O) (s : w.box l r ⊆ O) :
    ∃ D : Set E, IsOpen D ∧ w.box l r ⊆ D ∧ X ∩ D ⊆ O ∧
      ∀ {j : ℕ} (c : Chain j E), On (X ∩ D) c → LocalCap.Closed c → Fills (X ∩ D) c := by
  obtain ⟨δ,pos,h⟩ := (isCompact_Icc (a:=l) (b:=r)).exists_thickening_subset_open
    (o.preimage w.dg) (image_subset_iff.mp s)
  let U := thickening δ (Icc l r)
  obtain ⟨V,v,e⟩ := continuousOn_iff'.mp w.df U isOpen_thickening
  have eq : X ∩ (w.O ∩ V) = w.g '' U := by
    ext x
    constructor
    · rintro ⟨a,ox,vx⟩
      have t : x ∈ w.f ⁻¹' U ∩ (X ∩ w.O) := by rw [e]; exact ⟨vx,a,ox⟩
      exact ⟨_,t.1,w.left x t.2⟩
    rintro ⟨y,hy,rfl⟩
    have t : w.g y ∈ w.f ⁻¹' U ∩ (X ∩ w.O) :=
      ⟨show w.f (w.g y) ∈ U by rwa [w.right],w.hits _⟩
    rw [e] at t
    exact ⟨t.2.1,t.2.2,t.1⟩
  have sub : w.box l r ⊆ w.O ∩ V :=
    (show w.box l r ⊆ X ∩ (w.O ∩ V) by
      rw [eq]
      exact image_mono (self_subset_thickening pos _)).trans inter_subset_right
  refine ⟨w.O ∩ V,w.op.inter v,sub,?_,?_⟩
  · rw [eq]
    exact image_subset_iff.mpr h
  rw [eq]
  intro j
  exact convex_window w ((convex_Icc l r).thickening δ)
    ⟨l,self_subset_thickening pos _ (left_mem_Icc.mpr b)⟩

lemma box_primitive (w : Window X (Fin q → ℝ)) (b : l ≤ r) {α : Cochain (p+1) E}
    (h : Gone X (w.box l r) (cob α)) : ∃ β, Gone X (w.box l r) (cob β-α) := by
  obtain ⟨D,o,u,v,f⟩ := window_nbhd w b (open_silence _ _) h
  exact primitive_of_fill o u (w.image_x _) v (fun a ha za => f a ha (Closed.pos za))


lemma constant_germ (atlas : Atlas X N) {x : E} (hx : x ∈ X)
    {β : Cochain 0 E} (h : x ∈ silence X (cob β)) :
    ∃ t : ℚ, x ∈ silence X (β - t • wt 0) := by
  obtain ⟨U,o,xu,u⟩ := silent_nbhd h
  obtain ⟨w,hw⟩ := atlas x hx
  obtain ⟨a,b,ab,n,s⟩ := w.basis hw (o.mem_nhds xu)
  obtain ⟨D,op,d,k,f⟩ := window_nbhd w ab o s
  have xd := d (mem_of_mem_nhdsWithin hx n)
  refine ⟨β (point 0 x),Silent.at_pt ?_ op xd⟩
  intro c hc
  have z : LocalCap.Closed (c - wt 0 c • point 0 x) :=
    ⟨trivial,fun _ => by rw [map_sub,map_smul,point_wt,smul_eq_mul,mul_one,sub_self]⟩
  obtain ⟨v,hv,ev⟩ := f _ (hc.sub ((point_on (X:=X ∩ D) (p:=x) ⟨hx,xd⟩ 0).scale _)) z
  have g : β (boundary 0 v) = 0 := u _ (hv.mono (fun _ hy => ⟨hy.1,k hy⟩))
  rw [ev,map_sub,map_smul,smul_eq_mul,mul_comm] at g
  exact g

omit [Zero E] in
lemma cob_const (t : ℚ) : cob (t • (wt (E:=E) 0)) = 0 := by
  apply LinearMap.ext
  intro z
  change t • wt 0 (boundary 0 z) = 0
  rw [wt_bd,parity_zero,zero_mul,smul_zero]

omit [Zero E] in
lemma cap_const (t : ℚ) (z : Chain j E) : cap j rfl (t • wt 0) z = t • z := by
  rw [cap,sign,one_smul]
  refine WordPrism.agree (hit 0 j rfl (t • wt 0)) (t • (LinearMap.id : Chain j E →ₗ[ℚ] Chain j E)) z ?_
  intro s _
  rw [hit_one,LinearMap.smul_apply,wt_one,smul_eq_mul,mul_one,
    LinearMap.smul_apply,LinearMap.id_apply]
  have eq : lastPart 0 j rfl s = s := by
    apply ContinuousMap.ext
    intro a
    have e : (fun i : Fin (j+1) => (⟨0+i.val,by omega⟩ : Fin (j+1))) = id := by
      ext
      simp
    change s (_root_.stdSimplex.map _ a) = s a
    rw [e,_root_.stdSimplex.map_id_apply]
  rw [eq]

lemma Track.detect_zero (m : Track X N) (atlas : Atlas X N)
    (sk : K ⊆ X) {β : Cochain 0 E} (h : Gone X K (cob β))
    (g : ∀ᶠ n in atTop, Van X K (m.A N rfl β n)) : Gone X K β := by
  intro x hx
  obtain ⟨t,p⟩ := constant_germ atlas (sk hx) (h hx)
  have q : Gone X {x} (β - t • wt 0) := singleton_subset_iff.mpr p
  obtain ⟨n,hv,ho⟩ := (g.and (q.A_off isCompact_singleton m (j:=N) rfl)).exists
  have u := (hv.at_point hx).sub (Van.off ho X)
  rw [m.A_sub,sub_sub_cancel,Track.A,cap_const] at u
  have z : t = 0 := by
    by_contra e
    exact m.live n x (sk hx) (u.cancel e)
  simpa only [z,zero_smul,sub_zero] using p

end
end RouteEight.Duality

/-! ## FormNear -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

variable {E B C : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {Y : Set E} {f : E → B} {x : E}

omit [NormedSpace ℝ E] in
lemma uniform_at {T : Type} [TopologicalSpace T] {s : T}
    (c : IsCompact Y) {P : T × E → Prop} (h : ∀ y∈Y, ∀ᶠ w in 𝓝 (s,y), P w) :
    ∀ᶠ v in 𝓝 s, ∀ y∈Y, P (v,y) := by
  obtain ⟨u,v,ou,_,hu,hv,sub⟩ := generalized_tube_lemma (isCompact_singleton (x:=s))
    c (isOpen_interior (s:={z | P z})) (by
      rintro ⟨z,y⟩ ⟨hz,hy⟩
      obtain rfl : z=s := hz
      exact mem_interior_iff_mem_nhds.mpr (h y hy))
  filter_upwards [ou.mem_nhds (hu (mem_singleton _))] with t ht
  exact fun y hy => interior_subset (sub (show (t,y) ∈ u ×ˢ v from ⟨ht,hv hy⟩))

omit [NormedSpace ℝ E] [NormedSpace ℝ B] in
lemma local_inj (c : IsCompact Y) (s : Continuous f) (a : InjOn f Y)
    (b : ∀ z∈Y, ∃ U ∈ 𝓝 z, InjOn f U) :
    ∃ W, IsOpen W ∧ Y ⊆ W ∧ InjOn f W := by
  let R : Set (E × E) := {w | f w.1 = f w.2 → w.1=w.2}
  have g : Y ×ˢ Y ⊆ interior R := by
    rintro ⟨z,y⟩ ⟨hz,hy⟩
    apply mem_interior_iff_mem_nhds.mpr
    by_cases e : f z=f y
    · obtain rfl : z=y := a hz hy e
      obtain ⟨U,hU,h⟩ := b _ hz
      exact Filter.mem_of_superset (prod_mem_nhds hU hU) (fun _ k => h k.1 k.2)
    exact Filter.mem_of_superset ((isOpen_ne_fun (s.comp continuous_fst) (s.comp continuous_snd)).mem_nhds
      (show (z,y) ∈ {p : E × E | f p.1 ≠ f p.2} from e)) (fun _ h eq => False.elim (h eq))
  obtain ⟨u,v,ou,ov,hu,hv,sub⟩ := generalized_tube_lemma c c isOpen_interior g
  exact ⟨u∩v,ou.inter ov,subset_inter hu hv,fun z hz y hy =>
    (show (z,y)∈R from interior_subset (sub ⟨hz.1,hy.2⟩))⟩

lemma cut_smooth [FiniteDimensional ℝ E] (c : IsCompact Y) (d : Y.Nonempty)
    (h : ∀ y∈Y, ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ f z) :
    ∃ g, Smooth g ∧ ∀ y∈Y, g =ᶠ[𝓝 y] f := by
  let W := interior {z | ContDiffAt ℝ ∞ f z}
  obtain ⟨b,supp,hb,bd⟩ := (isOpen_interior (s:={z | ContDiffAt ℝ ∞ f z})).exists_contDiff_support_eq (n:=⊤)
  have pos (z) (hz : z ∈ Y) : 0 < b z := by
    have nz : z ∈ Function.support b := supp.symm ▸ (show z ∈ W from mem_interior_iff_mem_nhds.mpr (h z hz))
    exact lt_of_le_of_ne (bd (mem_range_self z)).1 (Ne.symm nz)
  obtain ⟨x,hx,lo⟩ := c.exists_isMinOn d hb.continuous.continuousOn
  let a := b x / 3
  have pa : 0 < a := div_pos (pos _ hx) (by norm_num)
  let χ := fun y => Real.smoothTransition (b y / a - 1)
  have hχ : Smooth χ := Real.smoothTransition.contDiff.comp ((hb.div_const a).sub contDiff_const)
  let g := fun y => χ y • f y
  refine ⟨g,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro y
    by_cases hy : y ∈ W
    · exact hχ.contDiffAt.smul (show ContDiffAt ℝ ∞ f y from interior_subset hy)
    have by0 : b y = 0 := by
      by_contra nz
      exact hy (show y ∈ interior {z | ContDiffAt ℝ ∞ f z} from supp ▸ (show y ∈ Function.support b from nz))
    have dead : g =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hb.continuous.continuousAt.eventually
        (gt_mem_nhds (by rwa [by0] : b y < a))] with z hz
      have q : b z / a - 1 ≤ 0 := sub_nonpos.mpr (div_le_one_of_le₀ hz.le pa.le)
      simp [g,χ,Real.smoothTransition.zero_of_nonpos q]
    exact contDiffAt_const.congr_of_eventuallyEq dead
  intro y hy
  have py : 2*a < b y := by
    have low : b x ≤ b y := lo hy
    unfold a
    linarith [pos x hx]
  filter_upwards [hb.continuous.continuousAt.eventually (lt_mem_nhds py)] with z hz
  have q : 1 ≤ b z / a - 1 := by linarith [(le_div_iff₀ pa).mpr hz.le]
  simp only [g,χ,Real.smoothTransition.one_of_one_le q,one_smul]

end
end RouteEight.Forms

/-! ## GermField -/

namespace RouteEight.Germs
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter Metric RouteEight.Fock RouteEight.Forms
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

/-- Sections have germs on the ambient vector space, not just on a submanifold. -/
structure Field (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  A : Type
  group : AddCommGroup A
  vanished : E → AddSubgroup A
  local_zero : ∀ {x z}, z∈vanished x → ∀ᶠ y in 𝓝 x, z∈vanished y
  clip : ∀ {f : E → ℝ}, Smooth f → A → A
  clip_zero : ∀ {x z f} (s : Smooth f), f =ᶠ[𝓝 x] (0 : E → ℝ) → clip s z ∈ vanished x
  clip_one : ∀ {x z f} (s : Smooth f), f =ᶠ[𝓝 x] (1 : E → ℝ) → clip s z - z ∈ vanished x
  clip_germ : ∀ {x z f} (s : Smooth f), z∈vanished x → clip s z ∈ vanished x

instance fieldGroup (B : Field E) : AddCommGroup B.A := B.group

namespace Field
variable {B C : Field E} {x : E} {K : Set E} {u v w : B.A}

def Near (B : Field E) (x : E) (u v : B.A) := u-v ∈ B.vanished x
def Same (B : Field E) (K : Set E) (u v : B.A) := ∀ x∈K, B.Near x u v

lemma near_refl (u : B.A) : B.Near x u u := by rw [Near,sub_self]; exact AddSubgroup.zero_mem _
lemma near_zero : B.Near x u 0 ↔ u∈B.vanished x := by rw [Near,sub_zero]
lemma Near.flip (h : B.Near x u v) : B.Near x v u := by
  rw [Near,← neg_sub]; exact (B.vanished x).neg_mem h
lemma Near.trans (h : B.Near x u v) (k : B.Near x v w) : B.Near x u w := by
  rw [Near,← sub_add_sub_cancel u v w]
  exact (B.vanished x).add_mem h k

lemma Near.add {p q : B.A} (h : B.Near x u v) (k : B.Near x p q) :
    B.Near x (u+p) (v+q) := by
  rw [Near,add_sub_add_comm]; exact (B.vanished x).add_mem h k

lemma Near.sub {p q : B.A} (h : B.Near x u v) (k : B.Near x p q) :
    B.Near x (u-p) (v-q) := by
  rw [Near,sub_sub_sub_comm]; exact (B.vanished x).sub_mem h k

lemma Near.eventually (h : B.Near x u v) : ∀ᶠ y in 𝓝 x, B.Near y u v :=
  B.local_zero h

lemma Near.openSet (u v : B.A) : IsOpen {y | B.Near y u v} := by
  rw [isOpen_iff_mem_nhds]
  exact fun _ h => Near.eventually h

lemma Same.shrink {T : Set E} (h : B.Same K u v) (a : T⊆K) : B.Same T u v :=
  fun _ hx => h _ (a hx)

lemma Same.flip (h : B.Same K u v) : B.Same K v u := fun _ hx => (h _ hx).flip

def prod (B C : Field E) : Field E where
  A := B.A × C.A
  group := inferInstance
  vanished x := (B.vanished x).prod (C.vanished x)
  local_zero := fun h => (B.local_zero h.1).and (C.local_zero h.2)
  clip s z := (B.clip s z.1,C.clip s z.2)
  clip_zero s h := ⟨B.clip_zero s h,C.clip_zero s h⟩
  clip_one s h := ⟨B.clip_one s h,C.clip_one s h⟩
  clip_germ s h := ⟨B.clip_germ s h.1,C.clip_germ s h.2⟩

def blank (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Field E where
  A := PUnit
  group := inferInstance
  vanished _ := ⊤
  local_zero := fun _ => Eventually.of_forall fun _ => trivial
  clip _ z := z
  clip_zero _ _ := trivial
  clip_one _ _ := trivial
  clip_germ _ _ := trivial

end Field

end
end RouteEight.Germs

/-! ## AlexTuple -/

namespace RouteEight.Germs
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter Metric RouteEight.Fock RouteEight.Forms
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

namespace Alex
variable {p q : ℕ}

abbrev Tuple (E : Type) (p : ℕ) := (Fin (p+1) → E) → ℝ

def leaf (f : E → ℝ) : Tuple E 0 := fun w => f (w 0)

def push (f : E → ℝ) (a : Tuple E p) : Tuple E (p+1) :=
  fun w => f (w 0) * a (fun i => w i.succ)

def atHead (a : Tuple E (p+1)) (x : E) : Tuple E p :=
  fun w => a (Fin.cons x w)

def clip (f : E → ℝ) (a : Tuple E p) : Tuple E p := fun w => f (w 0) * a w

inductive Nice : {p : ℕ} → Tuple E p → Prop
  | leaf {f : E → ℝ} : Smooth f → Nice (Alex.leaf f)
  | push {p : ℕ} {a : Tuple E p} {f : E → ℝ} : Smooth f → Nice a → Nice (Alex.push f a)
  | add {p : ℕ} {a b : Tuple E p} : Nice a → Nice b → Nice (a+b)

variable {a b : Tuple E p} {c : Tuple E q} {f g : E → ℝ} {x : E}

namespace Nice

lemma zero (p : ℕ) : Nice (0 : Tuple E p) := by
  induction p with
  | zero => exact leaf contDiff_const
  | succ p h =>
    have e : (0 : Tuple E (p+1)) = Alex.push (0 : E → ℝ) (0 : Tuple E p) := by
      funext w; exact (zero_mul _).symm
    rw [e]
    exact push contDiff_const h

lemma cut (h : Nice a) (s : Smooth f) : Nice (clip f a) := by
  induction h with
  | leaf l => exact leaf (s.mul l)
  | @push p b g u v _ =>
    have h : clip f (Alex.push g b) = Alex.push (fun x => f x*g x) b :=
      funext fun w => (mul_assoc _ _ _).symm
    rw [h]
    exact push (s.mul u) v
  | @add p u v _ _ h k =>
    rw [show clip f (u+v) = clip f u+clip f v from funext fun _ => mul_add _ _ _]
    exact h.add k

lemma scale (h : Nice a) (r : ℝ) : Nice (r • a) := h.cut (contDiff_const (c:=r))

lemma neg (h : Nice a) : Nice (-a) := by simpa only [neg_one_smul] using h.scale (-1)
lemma sub (h : Nice a) (k : Nice b) : Nice (a-b) := by rw [sub_eq_add_neg]; exact h.add k.neg

lemma head {a : Tuple E (p+1)} (h : Nice a) (x : E) : Nice (atHead a x) := by
  suffices z : ∀ (q : ℕ) (b : Tuple E q), Nice b → (match q,b with
    | 0,_ => True
    | _+1,w => Nice (atHead w x)) from z _ _ h
  intro q b u
  induction u with
  | leaf _ => exact True.intro
  | @push n a f _ ha _ =>
    change Nice (atHead (Alex.push f a) x)
    have z : atHead (Alex.push f a) x = f x • a := by
      funext w
      simp only [atHead,Alex.push,Fin.cons_zero,Fin.cons_succ,Pi.smul_apply,smul_eq_mul]
    rw [z]
    exact ha.scale _
  | @add p u v _ _ h k =>
    cases p with
    | zero => exact True.intro
    | succ p => exact Nice.add (a:=atHead u x) (b:=atHead v x) h k

end Nice
end Alex

end
end RouteEight.Germs

/-! ## AlexDelta -/

namespace RouteEight.Germs
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter Metric RouteEight.Fock RouteEight.Forms
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

namespace Alex
variable {p q : ℕ}

variable {a b : Tuple E p} {c : Tuple E q} {f g : E → ℝ} {x : E}

section
omit [NormedAddCommGroup E] [NormedSpace ℝ E]

def delta (a : Tuple E p) : Tuple E (p+1) :=
  fun w => ∑ i : Fin (p+2), (-1:ℝ)^i.val * a (w ∘ i.succAbove)

lemma delta_add (a b : Tuple E p) : delta (a+b)=delta a+delta b := by
  funext w
  simp only [delta,Pi.add_apply,mul_add,Finset.sum_add_distrib]

lemma delta_sub (a b : Tuple E p) : delta (a-b)=delta a-delta b := by
  funext w
  simp only [delta,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

lemma delta_smul (r : ℝ) (a : Tuple E p) : delta (r • a)=r • delta a := by
  funext w
  simp only [delta,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm r]

lemma head_ext {a b : Tuple E (p+1)} (h : ∀ x, atHead a x=atHead b x) : a=b := by
  funext w
  have u := congrFun (h (w 0)) (Fin.tail w)
  rwa [atHead,atHead,Fin.cons_self_tail] at u

lemma head_push (f : E → ℝ) (a : Tuple E p) (x : E) :
    atHead (push f a) x=f x • a := by
  funext w
  simp only [atHead,push,Fin.cons_zero,Fin.cons_succ,Pi.smul_apply,smul_eq_mul]

lemma cons_skip (w : Fin (p+1) → E) (x : E) (i : Fin (p+1)) :
    (Fin.cons x w : Fin (p+2) → E) ∘ i.succ.succAbove =
      Fin.cons x (w ∘ i.succAbove) := by
  funext j
  cases j using Fin.cases with
  | zero => simp
  | succ j => simp [Fin.succ_succAbove_succ]

lemma head_delta (a : Tuple E (p+1)) (x : E) :
    atHead (delta a) x=a-delta (atHead a x) := by
  funext w
  rw [atHead,delta,Fin.sum_univ_succ]
  have e : (Fin.cons x w : Fin (p+3) → E) ∘ (0 : Fin (p+3)).succAbove=w := by
    funext j; simp
  simp only [e,Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ,mul_neg_one,
    neg_mul,Finset.sum_neg_distrib,cons_skip,Pi.sub_apply,sub_eq_add_neg]
  rfl

lemma delta_leaf (f : E → ℝ) :
    delta (leaf f)=push 1 (leaf f)-push f (leaf 1) := by
  funext w
  simp [delta,Fin.sum_univ_succ,push,leaf,sub_eq_add_neg]

lemma delta_push (f : E → ℝ) (a : Tuple E p) :
    delta (push f a)=push 1 (push f a)-push f (delta a) := by
  apply head_ext
  intro y
  rw [head_delta,head_push,delta_smul]
  change _=atHead (push 1 (push f a)) y-atHead (push f (delta a)) y
  rw [head_push,head_push,Pi.one_apply,one_smul]

end

lemma Nice.delta {a : Tuple E p} (h : Nice a) : Nice (Alex.delta a) := by
  induction h with
  | leaf e =>
    rw [delta_leaf]
    exact (Nice.push contDiff_const (.leaf e)).sub (Nice.push e (.leaf contDiff_const))
  | push e h ih =>
    rw [delta_push]
    exact (Nice.push contDiff_const (.push e h)).sub (Nice.push e ih)
  | add _ _ ih ik => rw [delta_add]; exact ih.add ik

omit [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma as_leaf (a : Tuple E 0) : a=leaf (fun y => a (fun _ => y)) := by
  funext w
  exact congrArg a (funext fun i => congrArg w (by omega : i=0))

lemma delta_const (c : ℝ) : delta (fun _ : Fin 1 → E => c)=0 := by
  funext w
  simp [delta,Fin.sum_univ_succ]

lemma delta_delta (a : Tuple E p) : delta (delta a)=0 := by
  induction p with
  | zero =>
    rw [as_leaf a]
    generalize (fun y : E => a (fun _ => y)) = f
    apply head_ext
    intro y
    rw [head_delta]
    have h : atHead (delta (leaf f)) y=leaf f-(fun _ => f y) := by
      rw [delta_leaf]
      funext w
      simp [atHead,push,leaf,sub_eq_add_neg]
    rw [h,delta_sub,delta_const,sub_zero,sub_self]
    rfl
  | succ p ih =>
    apply head_ext
    intro y
    rw [head_delta,head_delta,delta_sub,ih,sub_zero,sub_self]
    rfl
end Alex

end
end RouteEight.Germs

/-! ## AlexProduct -/

namespace RouteEight.Germs
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter Metric RouteEight.Fock RouteEight.Forms
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

namespace Alex
variable {p q n : ℕ} {a a' : Tuple E p} {b b' : Tuple E q} {x : E} {f : E → ℝ}

omit [NormedAddCommGroup E] [NormedSpace ℝ E]

def front (p q : ℕ) (e : q+p=n) : Fin (p+1) → Fin (n+1) :=
  fun i => ⟨i.val,by omega⟩

def back (p q : ℕ) (e : q+p=n) : Fin (q+1) → Fin (n+1) :=
  fun i => ⟨p+i.val,by omega⟩

def aw (e : q+p=n) (a : Tuple E p) (b : Tuple E q) : Tuple E n :=
  fun w => a (w ∘ front p q e)*b (w ∘ back p q e)

lemma aw_add (e : q+p=n) (a a' : Tuple E p) (b : Tuple E q) :
    aw e (a+a') b=aw e a b + aw e a' b := funext fun _ => add_mul _ _ _

lemma aw_sub (e : q+p=n) (a a' : Tuple E p) (b : Tuple E q) :
    aw e (a-a') b=aw e a b - aw e a' b := funext fun _ => sub_mul _ _ _

lemma aw_leaf (f : E → ℝ) (b : Tuple E q) : aw rfl (leaf f) b = clip f b := by
  funext w
  have h : w ∘ back 0 q rfl=w := funext fun i => congrArg w (Fin.ext (Nat.zero_add _))
  rw [aw,h]
  rfl

lemma aw_push (e : q+p=n) (f : E → ℝ) (a : Tuple E p) (b : Tuple E q) :
    aw (show q+(p+1)=n+1 by omega) (push f a) b=push f (aw e a b) := by
  funext w
  have h : w ∘ back (p+1) q (show q+(p+1)=n+1 by omega) =
      (fun i => w i.succ) ∘ back p q e := by
    funext i
    apply congrArg w
    apply Fin.ext
    change p+1+i.val=p+i.val+1
    omega
  rw [aw,h,push,push,aw,mul_assoc]
  rfl

lemma aw_head (e : q+p=n) (a : Tuple E (p+1)) (b : Tuple E q) (x : E) :
    atHead (aw (show q+(p+1)=n+1 by omega) a b) x=aw e (atHead a x) b := by
  funext w
  have z : q+(p+1)=n+1 := by omega
  have h : (Fin.cons x w : Fin (n+2) → E) ∘ back (p+1) q z =
      w ∘ back p q e := by
    funext i
    rw [Function.comp_apply,show back (p+1) q z i=(back p q e i).succ by
      apply Fin.ext; change p+1+i.val=p+i.val+1; omega,Fin.cons_succ]
    rfl
  have v : (Fin.cons x w : Fin (n+2) → E) ∘ front (p+1) q z =
      Fin.cons x (w ∘ front p q e) := by
    funext i
    cases i using Fin.cases with
    | zero => rw [Function.comp_apply,show front (p+1) q z 0=0 from rfl,Fin.cons_zero,Fin.cons_zero]
    | succ i =>
      rw [Function.comp_apply,show front (p+1) q z i.succ=(front p q e i).succ from rfl,
        Fin.cons_succ,Fin.cons_succ]
      rfl
  rw [atHead,aw,h,v]
  rfl

lemma delta_clip (f : E → ℝ) (b : Tuple E q) :
    delta (clip f b)=push 1 (clip f b)-push f b+clip f (delta b) := by
  funext w
  simp only [delta,clip,push,Pi.add_apply,Pi.sub_apply,Pi.one_apply,one_mul]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ (n:=q+1) (fun i =>
    (-1:ℝ)^i.val*b (w ∘ i.succAbove))]
  simp only [Fin.val_zero,pow_zero,one_mul,Function.comp_apply,Fin.succ_succAbove_zero,
    Fin.succAbove_zero,mul_add,Finset.mul_sum]
  have h : ∀ i : Fin (q+1), (-1:ℝ)^i.succ.val * (f (w 0) * b (w ∘ i.succ.succAbove)) =
      f (w 0) * ((-1:ℝ)^i.succ.val * b (w ∘ i.succ.succAbove)) :=
    fun _ => mul_left_comm _ _ _
  simp only [h]
  change f (w 1)*b (w ∘ Fin.succ) + _ = f (w 1)*b (w ∘ Fin.succ) - _ + _
  simp only [Function.comp_def]
  abel

lemma delta_aw (e : q+p=n) (a : Tuple E p) (b : Tuple E q) :
    delta (aw e a b) = aw (show q+(p+1)=n+1 by omega) (delta a) b +
      (-1:ℝ)^p • aw (show (q+1)+p=n+1 by omega) a (delta b) := by
  induction p generalizing n with
  | zero =>
    obtain rfl : q=n := e
    rw [as_leaf a,aw_leaf,delta_clip,delta_leaf,aw_sub,aw_push rfl,aw_push rfl,
      aw_leaf,aw_leaf,aw_leaf,pow_zero,one_smul]
    have id : clip 1 b=b := funext fun _ => one_mul _
    rw [id]
  | succ p ih =>
    subst n
    apply head_ext
    intro y
    rw [head_delta,aw_head (p:=p) (q:=q) rfl,ih rfl]
    have z : (q+1)+p=q+p+1 := by omega
    change _ = atHead (aw _ (delta a) b) y + (-1:ℝ)^(p+1) • atHead (aw _ a (delta b)) y
    rw [aw_head (p:=p+1) (q:=q) rfl,aw_head z,head_delta,aw_sub,pow_succ,mul_neg_one,neg_smul]
    abel
end Alex

end
end RouteEight.Germs

/-! ## GermCut -/

namespace RouteEight.Germs
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter Metric RouteEight.Fock RouteEight.Forms
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

variable {K L : Set E}

lemma split_smooth [FiniteDimensional ℝ E] (k : IsCompact K) (l : IsCompact L) (e : Disjoint K L) :
    ∃ f : E → ℝ, Smooth f ∧ (∀ x∈K, f =ᶠ[𝓝 x] 0) ∧ (∀ x∈L, f =ᶠ[𝓝 x] 1) := by
  by_cases n : (K∪L).Nonempty
  · obtain ⟨U,V,hU,hV,u,v,d⟩ := normal_separation k.isClosed l.isClosed e
    let f : E → ℝ := fun x => if x∈V then 1 else 0
    have z (x) (hx : x∈U) : f =ᶠ[𝓝 x] 0 :=
      Filter.mem_of_superset (hU.mem_nhds hx) (fun _ hy => if_neg (disjoint_left.mp d hy))
    have w (x) (hx : x∈V) : f =ᶠ[𝓝 x] 1 :=
      Filter.mem_of_superset (hV.mem_nhds hx) (fun _ hy => if_pos hy)
    obtain ⟨g,s,h⟩ := cut_smooth (f:=f) (k.union l) n (by
      rintro x (hx|hx)
      · filter_upwards [hU.mem_nhds (u hx)] with y hy
        exact contDiffAt_const.congr_of_eventuallyEq (z _ hy)
      filter_upwards [hV.mem_nhds (v hx)] with y hy
      exact contDiffAt_const.congr_of_eventuallyEq (w _ hy))
    exact ⟨g,s,fun _ hx => (h _ (Or.inl hx)).trans (z _ (u hx)),
      fun _ hx => (h _ (Or.inr hx)).trans (w _ (v hx))⟩
  exact ⟨0,contDiff_const,fun _ _ => EventuallyEq.rfl,
    fun x hx => (n ⟨x,Or.inr hx⟩).elim⟩

omit [NormedSpace ℝ E] in
theorem cover_compact {P : Set E → Prop} (k : IsCompact K)
    (base : P ∅) (shrink : ∀ {S T}, S⊆T → P T → P S)
    (combine : ∀ {S T : Set E}, IsCompact S → IsCompact T → P S → P T → P (S∪T))
    (loc : ∀ x∈K, ∃ U ∈ 𝓝 x, P U) : P K := by
  suffices p : P (closure K ∩ K) from shrink (subset_inter subset_closure Subset.rfl) p
  refine IsCompact.induction_on k (p:=fun U => P (closure U ∩ K)) ?_ ?_ ?_ ?_
  · simpa using base
  · intro S T h u
    exact shrink (inter_subset_inter (closure_mono h) Subset.rfl) u
  · intro S T a b
    rw [closure_union,union_inter_distrib_right]
    exact combine (k.inter_left isClosed_closure) (k.inter_left isClosed_closure) a b
  intro x hx
  obtain ⟨U,hU,h⟩ := loc x hx
  obtain ⟨δ,pδ,m⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU
  exact ⟨closedBall x δ,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x pδ),
    shrink (by rw [isClosed_closedBall.closure_eq]; exact inter_subset_left.trans m) h⟩

end
end RouteEight.Germs

/-! ## GermPatch -/

namespace RouteEight.Germs
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter Metric RouteEight.Fock RouteEight.Forms
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

open RouteEight.Germs.Field

structure LocalComplex (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  term : ℕ → Field E
  d : ∀ p, (term p).A →+ (term (p+1)).A
  local_d : ∀ {p x u v}, (term p).Near x u v → (term (p+1)).Near x (d p u) (d p v)
  square : ∀ p u, d (p+1) (d p u)=0

namespace LocalComplex
variable (C : LocalComplex E) {p : ℕ} {K L : Set E}

def Cycle (p : ℕ) (K : Set E) (z : (C.term p).A) : Prop :=
  (C.term (p+1)).Same K (C.d p z) 0

def Exact (p : ℕ) (K : Set E) (z : (C.term (p+1)).A) : Prop :=
  ∃ v, (C.term (p+1)).Same K (C.d p v) z

def Acyclic : Prop :=
  (∀ x u, (C.term 1).Near x (C.d 0 u) 0 → (C.term 0).Near x u 0) ∧
  (∀ p x u, (C.term (p+2)).Near x (C.d (p+1) u) 0 →
      ∃ v, (C.term (p+1)).Near x (C.d p v) u)

def Patch (p : ℕ) : Prop :=
  ∀ K, IsCompact K → ∀ z, C.Cycle p K z →
    ∃ v, (C.term p).Same K z v ∧ C.d p v=0 ∧
      ∀ {f : E → ℝ}, Smooth f → ∃ w, C.d p w=0 ∧
        (∀ x, f =ᶠ[𝓝 x] 0 → (C.term p).Near x w 0) ∧
        (∀ x, f =ᶠ[𝓝 x] 1 → (C.term p).Near x w v)

lemma patch_zero (a : C.Acyclic) : C.Patch 0 :=
  fun _ _ z h => ⟨0,fun x hx => a.1 x z (h _ hx),map_zero _,fun _ => ⟨0,map_zero _,
    fun _ _ => near_refl _,fun _ _ => near_refl _⟩⟩

lemma patch_succ
    (a : ∀ K, IsCompact K → ∀ z, C.Cycle (p+1) K z → C.Exact p K z) :
    C.Patch (p+1) := by
  intro K hK z hz
  obtain ⟨v,hv⟩ := a _ hK z hz
  refine ⟨C.d p v,hv.flip,C.square _ _,?_⟩
  intro f hf
  refine ⟨C.d p ((C.term p).clip hf v),C.square _ _,?_,?_⟩
  · intro x hx
    rw [← map_zero (C.d p)]
    exact C.local_d (near_zero.mpr ((C.term p).clip_zero hf hx))
  exact fun x hx => C.local_d ((C.term p).clip_one hf hx)

lemma glue [FiniteDimensional ℝ E] (h : C.Patch p) (k : IsCompact K) (l : IsCompact L)
    {z : (C.term (p+1)).A} (a : C.Exact p K z) (b : C.Exact p L z) :
    C.Exact p (K∪L) z := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  have ab : C.Cycle p (K∩L) (v-u) := by
    intro x hx
    rw [map_sub,near_zero]
    exact (hv _ hx.2).trans (hu _ hx.1).flip
  obtain ⟨q,hq,hq0,s⟩ := h _ (k.inter_right l.isClosed) _ ab
  let U := {x | (C.term p).Near x (v-u) q}
  have o : IsOpen U := Near.openSet _ _
  have e : Disjoint (K \ U) (L \ U) :=
    disjoint_left.mpr fun x hx hy => hx.2 (hq x ⟨hx.1,hy.1⟩)
  obtain ⟨f,hf,fa,fb⟩ := split_smooth (k.diff o) (l.diff o) e
  obtain ⟨w,hw,w0,w1⟩ := s hf
  let T := (C.term p).clip hf (v-u-q)
  refine ⟨u + T + w,?_⟩
  intro x hx
  by_cases g : x∈U
  · have q0 : (C.term p).Near x T 0 := near_zero.mpr ((C.term p).clip_germ hf g)
    have eq : (C.term (p+1)).Near x (C.d p (u+T+w)) (C.d p u) := by
      rw [map_add,hw,add_zero]
      have r := (near_refl u).add q0
      rw [add_zero] at r
      exact C.local_d r
    refine eq.trans ?_
    rcases hx with hx|hx
    · exact hu _ hx
    have s0 : (C.term (p+1)).Near x (C.d p (v-u)) 0 := by
      have q1 := C.local_d (show (C.term p).Near x (v-u) q from g)
      rwa [hq0] at q1
    rw [map_sub,near_zero] at s0
    exact (show (C.term (p+1)).Near x (C.d p v) (C.d p u) from s0).flip.trans (hv _ hx)
  rcases hx with hx|hx
  · have q0 : (C.term p).Near x T 0 := near_zero.mpr ((C.term p).clip_zero hf (fa x ⟨hx,g⟩))
    have r := ((near_refl u).add q0).add (w0 _ (fa x ⟨hx,g⟩))
    rw [add_zero,add_zero] at r
    exact (C.local_d r).trans (hu _ hx)
  have q1 : (C.term p).Near x T (v-u-q) := (C.term p).clip_one hf (fb x ⟨hx,g⟩)
  have r := ((near_refl u).add q1).add (w1 _ (fb x ⟨hx,g⟩))
  rw [show u+(v-u-q)+q=v by abel] at r
  exact (C.local_d r).trans (hv _ hx)


lemma exact_compact [FiniteDimensional ℝ E] (h : C.Patch p) (a : C.Acyclic)
    (k : IsCompact K) (z : (C.term (p+1)).A) (c : C.Cycle (p+1) K z) : C.Exact p K z := by
  refine cover_compact (P:=fun S => C.Exact p S z) k ⟨0,by simp [Field.Same]⟩ ?_ ?_ ?_
  · rintro S T sub ⟨v,hv⟩
    exact ⟨v,hv.shrink sub⟩
  · exact fun u v => C.glue h u v
  intro x hx
  obtain ⟨v,hv⟩ := a.2 p x z (c x hx)
  exact ⟨_,hv.eventually,v,fun _ hy => hy⟩

lemma patch_all [FiniteDimensional ℝ E] (a : C.Acyclic) (p : ℕ) : C.Patch p := by
  induction p with
  | zero => exact C.patch_zero a
  | succ p ih => exact C.patch_succ fun _ => C.exact_compact ih a

theorem solve [FiniteDimensional ℝ E] (a : C.Acyclic) (k : IsCompact K)
    {z : (C.term (p+1)).A} (c : C.Cycle (p+1) K z) : C.Exact p K z :=
  C.exact_compact (C.patch_all a p) a k z c
end LocalComplex

end
end RouteEight.Germs

/-! ## GermCone -/

namespace RouteEight.Germs
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter Metric RouteEight.Fock RouteEight.Forms
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

open RouteEight.Germs.Field

structure Resolution (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    extends LocalComplex E where
  base : ℝ → (term 0).A
  base_zero : base 0=0
  base_closed : ∀ c, d 0 (base c)=0
  base_faithful : ∀ x c, (term 0).Near x (base c) 0 → c=0
  base_local : ∀ x u, (term 1).Near x (d 0 u) 0 → ∃ c, (term 0).Near x u (base c)
  exact_local : ∀ p x u, (term (p+2)).Near x (d (p+1) u) 0 →
      ∃ v, (term (p+1)).Near x (d p v) u

structure Compare (A B : Resolution E) where
  map : ∀ p, (A.term p).A →+ (B.term p).A
  unit : ∀ c, map 0 (A.base c)=B.base c
  local_map : ∀ {p x u v}, (A.term p).Near x u v → (B.term p).Near x (map p u) (map p v)
  chain : ∀ p u, map (p+1) (A.d p u)=B.d p (map p u)

namespace Resolution
variable (B : Resolution E)
def before : ℕ → Field E
  | 0 => blank E
  | n+1 => B.term n

def prior : ∀ p, (B.before p).A →+ (B.term p).A
  | 0 => 0
  | n+1 => B.d n

lemma prior_local {p : ℕ} {x : E} {u v : (B.before p).A} (h : (B.before p).Near x u v) :
    (B.term p).Near x (B.prior p u) (B.prior p v) := by
  cases p with
  | zero => exact near_refl _
  | succ p => exact B.local_d h

lemma prior_square (p) (z : (B.before p).A) : B.d p (B.prior p z)=0 := by
  cases p with
  | zero => exact map_zero _
  | succ p => exact B.square _ _
end Resolution

namespace Compare
variable {A B : Resolution E} (f : Compare A B)

def step (p : ℕ) :
    ((A.term p).A × (B.before p).A) →+
    ((A.term (p+1)).A × (B.term p).A) where
  toFun w := (A.d p w.1, f.map p w.1 - B.prior p w.2)
  map_zero' := by simp
  map_add' := by
    intro u v
    simp only [Prod.fst_add,Prod.snd_add,map_add,add_sub_add_comm]
    rfl

lemma step_near {p : ℕ} {x : E} {u v : (A.term p).A × (B.before p).A}
    (h : ((A.term p).prod (B.before p)).Near x u v) :
    ((A.term (p+1)).prod (B.term p)).Near x (f.step p u) (f.step p v) := by
  have e : (A.term p).Near x u.1 v.1 := h.1
  have z : (B.before p).Near x u.2 v.2 := h.2
  exact ⟨A.local_d e,(f.local_map e).sub (B.prior_local z)⟩

lemma step_square (p) (u : (A.term p).A × (B.before p).A) : f.step (p+1) (f.step p u)=0 := by
  change (A.d (p+1) (A.d p u.1),f.map (p+1) (A.d p u.1) -
    B.d p (f.map p u.1 - B.prior p u.2))=(0,0)
  rw [A.square,f.chain,map_sub,B.prior_square,sub_zero,sub_self]

def cone : LocalComplex E where
  term p := (A.term p).prod (B.before p)
  d := f.step
  local_d := f.step_near
  square := f.step_square

end Compare

end
end RouteEight.Germs

/-! ## GermCompare -/

namespace RouteEight.Germs
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter Metric RouteEight.Fock RouteEight.Forms
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

open RouteEight.Germs.Field
namespace Compare
variable {A B : Resolution E} (f : Compare A B) {p : ℕ} {x : E} {K : Set E}

lemma cone_local {u : (A.term (p+1)).A} {v : (B.term p).A}
    (h : (A.term (p+2)).Near x (A.d (p+1) u) 0)
    (e : (B.term (p+1)).Near x (f.map (p+1) u) (B.d p v)) :
    ∃ a b, (A.term (p+1)).Near x (A.d p a) u ∧
      (B.term p).Near x (f.map p a-B.prior p b) v := by
  obtain ⟨a,ha⟩ := A.exact_local p x u h
  have c : (B.term (p+1)).Near x (B.d p (f.map p a-v)) 0 := by
    rw [map_sub,← f.chain,near_zero]
    exact (f.local_map ha).trans e
  cases p with
  | zero =>
    obtain ⟨z,hz⟩ := B.base_local _ _ c
    refine ⟨a-A.base z,0,?_,?_⟩
    · rwa [map_sub,A.base_closed,sub_zero]
    rw [map_sub,f.unit,map_zero,sub_zero,Near,sub_right_comm]
    exact hz
  | succ p =>
    obtain ⟨b,hb⟩ := B.exact_local p _ _ c
    refine ⟨a,b,ha,?_⟩
    rw [Near,sub_right_comm]
    exact hb.flip

lemma cone_zero {u : (A.term 0).A} (h : (A.term 1).Near x (A.d 0 u) 0)
    (e : (B.term 0).Near x (f.map 0 u) 0) : (A.term 0).Near x u 0 := by
  obtain ⟨z,hz⟩ := A.base_local _ _ h
  have w := (f.local_map hz).flip.trans e
  rw [f.unit] at w
  rwa [B.base_faithful _ _ w,A.base_zero] at hz

theorem acyclic : f.cone.Acyclic := by
  constructor
  · intro y u h
    have h1 : (A.term 1).Near y (A.d 0 u.1) 0 := h.1
    have h2 : (B.term 0).Near y (f.map 0 u.1-0) 0 := h.2
    rw [sub_zero] at h2
    exact ⟨f.cone_zero h1 h2,trivial⟩
  intro n y u h
  have h1 : (A.term (n+2)).Near y (A.d (n+1) u.1) 0 := h.1
  have h2 : (B.term (n+1)).Near y (f.map (n+1) u.1-B.d n u.2) 0 := h.2
  rw [near_zero] at h2
  obtain ⟨a,b,c,d⟩ := f.cone_local (v:=u.2) h1 h2
  exact ⟨(a,b),c,d⟩

variable [FiniteDimensional ℝ E]

theorem compare (k : IsCompact K) {u : (A.term (p+1)).A} {v : (B.term p).A}
    (h : A.Cycle (p+1) K u)
    (e : (B.term (p+1)).Same K (f.map (p+1) u) (B.d p v)) :
    ∃ a b, (A.term (p+1)).Same K (A.d p a) u ∧
      (B.term p).Same K (f.map p a-B.prior p b) v := by
  have t : f.cone.Cycle (p+1) K (u,v) := by
    intro x hx
    have y : (B.term (p+1)).Near x (f.map (p+1) u-B.d p v) 0 :=
      near_zero.mpr (e x hx)
    exact ⟨h x hx,y⟩
  obtain ⟨w,m⟩ := f.cone.solve f.acyclic k t
  exact ⟨w.1,w.2,fun _ hx => (m _ hx).1,fun _ hx => (m _ hx).2⟩

theorem inject (k : IsCompact K) {u : (A.term (p+1)).A}
    (h : A.Cycle (p+1) K u) (e : B.Exact p K (f.map (p+1) u)) : A.Exact p K u := by
  obtain ⟨_,q⟩ := e
  obtain ⟨a,_,s,_⟩ := f.compare k h q.flip
  exact ⟨a,s⟩

theorem lift (k : IsCompact K) {v : (B.term (p+1)).A} (h : B.Cycle (p+1) K v) :
    ∃ a, A.Cycle (p+1) K a ∧ B.Exact p K (f.map (p+1) a-v) := by
  have z : A.Cycle (p+2) K 0 := by
    intro y _
    rw [map_zero]
    exact near_refl _
  obtain ⟨a,b,ha,hb⟩ := f.compare k z (v:=v) (by rw [map_zero]; exact Same.flip h)
  refine ⟨a,ha,b,?_⟩
  intro y hy
  have e := hb y hy
  rw [Near,sub_right_comm] at e
  exact Near.flip e
end Compare

end
end RouteEight.Germs

/-! ## AlexGerm -/

namespace RouteEight.Germs
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter Metric RouteEight.Fock RouteEight.Forms
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

namespace Alex
variable {p q : ℕ}

variable {a b : Tuple E p} {c : Tuple E q} {f g : E → ℝ} {x : E}

def Around (x : E) (a b : Tuple E p) :=
  ∃ U∈𝓝 x, ∀ w, (∀ i, w i∈U) → a w=b w

omit [NormedSpace ℝ E] in
lemma Around.eventually (h : Around x a b) : ∀ᶠ y in 𝓝 x, Around y a b := by
  obtain ⟨U,hU,g⟩ := h
  filter_upwards [eventually_eventually_nhds.mpr (show ∀ᶠ y in 𝓝 x, y ∈ U from hU)] with y hy
  exact ⟨U,hy,g⟩

omit [NormedSpace ℝ E] in
lemma Around.delta (h : Around x a b) : Around x (Alex.delta a) (Alex.delta b) := by
  obtain ⟨U,hU,g⟩ := h
  refine ⟨U,hU,?_⟩
  intro w hw
  exact Finset.sum_congr rfl (fun _ _ => congrArg (_ * ·) (g _ fun _ => hw _))

def space (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℕ) : Submodule ℝ (Tuple E p) where
  carrier := {a | Nice a}
  zero_mem' := Nice.zero p
  add_mem' := Nice.add
  smul_mem' := fun r _ h => Nice.scale h r

def field (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℕ) : Field E where
  A := ↥(space E p)
  group := inferInstance
  vanished x :=
    { carrier := {a | Around x a.val 0}
      zero_mem' := ⟨univ,univ_mem,fun _ _ => rfl⟩
      add_mem' := by
        rintro a b ⟨U,u,h⟩ ⟨V,v,k⟩
        refine ⟨U∩V,inter_mem u v,?_⟩
        intro w hw
        exact (congrArg₂ (·+·) (h w (fun i => (hw i).1)) (k w (fun i => (hw i).2))).trans (add_zero _)
      neg_mem' := by
        rintro a ⟨U,u,h⟩
        exact ⟨U,u,fun w hw => (congrArg Neg.neg (h w hw)).trans neg_zero⟩ }
  local_zero := fun h => Around.eventually h
  clip := fun {f} s a => ⟨clip f a.val,Nice.cut a.2 s⟩
  clip_zero := by
    intro x a f s h
    exact ⟨_,h,fun w hw => (congrArg (· * a.val w) (hw 0)).trans (zero_mul _)⟩
  clip_one := by
    intro x a f s h
    exact ⟨_,h,fun w hw => sub_eq_zero.mpr ((congrArg (· * a.val w) (hw 0)).trans (one_mul _))⟩
  clip_germ := by
    rintro x a f s ⟨U,u,h⟩
    exact ⟨U,u,fun w hw => (congrArg (f (w 0) * ·) (h w hw)).trans (mul_zero _)⟩

lemma near {u v : ↥(space E p)} : (field E p).Near x u v ↔ Around x u.val v.val := by
  change Around x (u.val - v.val) 0 ↔ _
  simp only [Around,Pi.sub_apply,Pi.zero_apply,sub_eq_zero]

def coboundary (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (p) :
    ↥(space E p) →+ ↥(space E (p+1)) where
  toFun a := ⟨delta a.val,Nice.delta a.2⟩
  map_add' := fun a b => Subtype.ext (delta_add _ _)
  map_zero' := Subtype.ext (funext fun _ => by simp [delta])

def resol (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Resolution E where
  term := field E
  d := coboundary E
  local_d := fun h => near.mpr (near.mp h).delta
  square := fun _ a => Subtype.ext (delta_delta _)
  base c := ⟨leaf (fun _ => c),Nice.leaf contDiff_const⟩
  base_zero := rfl
  base_closed c := Subtype.ext (delta_const c)
  base_faithful := by
    intro y c h
    obtain ⟨U,u,h⟩ := near.mp h
    exact h (fun _ => y) (fun _ => mem_of_mem_nhds u)
  base_local := by
    intro y a h
    obtain ⟨U,u,h⟩ := near.mp h
    refine ⟨a.val (fun _ => y),near.mpr ⟨U,u,?_⟩⟩
    intro w hw
    have g := h (Fin.cons y w) (by
      intro i
      cases i using Fin.cases with
      | zero => simpa using mem_of_mem_nhds u
      | succ i => simpa using hw i)
    change delta a.val (Fin.cons y w)=0 at g
    rw [as_leaf a.val,delta_leaf] at g
    simp only [leaf,Pi.sub_apply,push,Fin.cons_zero,Fin.cons_succ,Pi.one_apply,
      mul_one,one_mul,sub_eq_zero] at g
    change a.val w=a.val (fun _ => y)
    exact (congrFun (as_leaf a.val) w).trans g
  exact_local := by
    intro n y a h
    obtain ⟨U,u,h⟩ := near.mp h
    refine ⟨⟨atHead a.val y,Nice.head a.2 y⟩,near.mpr ⟨U,u,?_⟩⟩
    intro w hw
    have g := h (Fin.cons y w) (by
      intro i
      cases i using Fin.cases with
      | zero => simpa using mem_of_mem_nhds u
      | succ i => simpa using hw i)
    change atHead (delta a.val) y w=0 at g
    rw [head_delta,Pi.sub_apply,sub_eq_zero] at g
    exact g.symm
end Alex

end
end RouteEight.Germs

/-! ## FormLiftDer -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : E → V J →L[ℝ] V I} (s : Smooth P)

lemma spread (z : V I) (b : A I) : ∑ i, z i • up (e i) b = up z b := by
  have h := congrArg (fun a => up a b) (e_sum z)
  simpa only [map_sum,map_smul,sum_apply,smul_apply] using h

def along (p b : V J →L[ℝ] V I) : A J →L[ℝ] A I :=
  ∑ i, (up (e i)).comp ((lift p).comp (down (b.adjoint (e i))))

lemma along_apply (p b : V J →L[ℝ] V I) (a : A J) :
    along p b a=∑ i, up (e i) (lift p (down (b.adjoint (e i)) a)) := by
  simp only [along,sum_apply,ContinuousLinearMap.comp_apply]

lemma along_up (p b : V J →L[ℝ] V I) (v : V J) (a : A J) :
    along p b (up v a)=up (p v) (along p b a) + up (b v) (lift p a) := by
  have z (i : I) : up (e i) (lift p (down (b.adjoint (e i)) (up v a))) =
      up (p v) (up (e i) (lift p (down (b.adjoint (e i)) a))) +
      b v i • up (e i) (lift p a) := by
    rw [eq_sub_of_add_eq (down_up _ _ _),map_sub,map_smul,lift_up,map_sub,map_smul,
      up_up (e i) (p v),sub_neg_eq_add,b.adjoint_inner_left,e_inner,add_comm]
  simp only [along_apply,z,Finset.sum_add_distrib,spread,map_sum]

include s in
lemma der_lift (x u : E) :
    Der (fun y => lift (P y)) x u = along (P x) (Der P x u) := by
  apply ContinuousLinearMap.ext
  intro a
  induction a using generated with
  | unit =>
    rw [← der_at (smooth_lift s)]
    simp only [lift_unit,der_const,along_apply,down_vac,map_zero,Finset.sum_const_zero]
  | add a b ha hb => rw [map_add,ha,hb,map_add]
  | scale r a ha => rw [map_smul,ha,map_smul]
  | wedge v a h =>
    rw [← der_at (smooth_lift s),show (fun z => lift (P z) (up v a)) =
      fun z => up (P z v) (lift (P z) a) from funext fun _ => lift_up _ _ _,
      der_bil up (f:=fun z => P z v) (g:=fun z => lift (P z) a)
        (s.clm_apply contDiff_const) ((smooth_lift s).clm_apply contDiff_const),
      der_at (smooth_lift s),der_at s,h,along_up]

omit [LinearOrder I] [LinearOrder J] in
include s in
lemma der_adj (x u : E) :
    Der (fun y => (P y).adjoint) x u = (Der P x u).adjoint := by
  let R : (V J →L[ℝ] V I) →L[ℝ] V I →L[ℝ] V J :=
    ContinuousLinearMap.adjoint.toContinuousLinearMap
  exact der_lin R s _ _

end
end RouteEight.Forms

/-! ## FormInverse -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

variable {E B C : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {Y : Set E} {f : E → B} {x : E}

variable {F : E → E}

def Full (F : E → E) (x : E) : Prop := ∃ p : E ≃L[ℝ] E, HasFDerivAt F (p : E →L[ℝ] E) x

lemma open_full [CompleteSpace E] (s : Smooth F) : IsOpen {w | Full F w} := by
  have hp : {w | Full F w} = Der F ⁻¹' range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E) := by
    ext w
    constructor
    · rintro ⟨p,hp⟩
      exact ⟨p,hp.fderiv.symm⟩
    rintro ⟨p,hp⟩
    refine ⟨p,?_⟩
    rw [hp]
    exact (at_point s w).hasFDerivAt
  rw [hp]
  exact ContinuousLinearEquiv.isOpen.preimage (der_smooth s).continuous

lemma point_inj [CompleteSpace E] (s : Smooth F) (h : Full F x) :
    ∃ U∈𝓝 x, InjOn F U := by
  obtain ⟨p,hp⟩ := h
  let e := s.contDiffAt.toOpenPartialHomeomorph F hp (by simp)
  have hx : x∈e.source := s.contDiffAt.mem_toOpenPartialHomeomorph_source hp (by simp)
  exact ⟨e.source,e.open_source.mem_nhds hx,e.injOn⟩

lemma point_inv [CompleteSpace E] (s : Smooth F) (h : Full F x)
    (o : IsOpen Y) (i : InjOn F Y) (hx : x∈Y) :
    let g := Function.invFunOn F Y
    ContDiffAt ℝ ∞ g (F x) ∧ ∀ᶠ y in 𝓝 (F x), g y∈Y ∧ F (g y)=y := by
  obtain ⟨p,hp⟩ := h
  let e := s.contDiffAt.toOpenPartialHomeomorph F hp (by simp)
  have hs : x∈e.source := s.contDiffAt.mem_toOpenPartialHomeomorph_source hp (by simp)
  have ht : F x∈e.target := s.contDiffAt.image_mem_toOpenPartialHomeomorph_target hp (by simp)
  have he : ContDiffAt ℝ ∞ e.symm (F x) := s.contDiffAt.to_localInverse hp (by simp)
  have hm : ∀ᶠ z in 𝓝 (F x), e.symm z∈Y ∧ F (e.symm z)=z := by
    have hm : e.symm (F x)∈Y := by rw [show e.symm (F x)=x from e.left_inv hs]; exact hx
    filter_upwards [he.continuousAt.eventually (o.mem_nhds hm),e.open_target.mem_nhds ht] with z hz htz
    exact ⟨hz,e.right_inv htz⟩
  have eq : Function.invFunOn F Y =ᶠ[𝓝 (F x)] e.symm := by
    filter_upwards [hm] with z hz
    exact (congrArg (Function.invFunOn F Y) hz.2.symm).trans (i.leftInvOn_invFunOn hz.1)
  exact ⟨he.congr_of_eventuallyEq eq,by
    filter_upwards [eq,hm] with z hz htz
    rwa [hz]⟩

lemma compact_inverse [FiniteDimensional ℝ E] (c : IsCompact Y) (d : Y.Nonempty)
    (s : Smooth F) (a : ∀ y∈Y, F y=y) (b : ∀ y∈Y, Full F y) :
    ∃ G, Smooth G ∧ ∀ y∈Y, ∀ᶠ z in 𝓝 y, G (F z)=z ∧ F (G z)=z := by
  obtain ⟨U,o,sub,i⟩ := local_inj c s.continuous
    (fun x hx y hy e => (a _ hx).symm.trans (e.trans (a _ hy)))
    (fun x hx => point_inj s (b x hx))
  let W := U ∩ {w | Full F w}
  have ow : IsOpen W := o.inter (open_full s)
  have iw : InjOn F W := i.mono inter_subset_left
  have sw : Y ⊆ W := fun x hx => ⟨sub hx,b _ hx⟩
  let g := Function.invFunOn F W
  have ng (x) (hx : x∈Y) : ∀ᶠ z in 𝓝 x, g z∈W ∧ F (g z)=z := by
    have u := (point_inv s (b x hx) ow iw (sw hx)).2
    rwa [a _ hx] at u
  obtain ⟨G,hG,eq⟩ := cut_smooth (f:=g) c d (by
    intro x hx
    filter_upwards [ng _ hx] with z hz
    have u := (point_inv s hz.1.2 ow iw hz.1).1
    rwa [hz.2] at u)
  refine ⟨G,hG,?_⟩
  intro x hx
  have q : G =ᶠ[𝓝 (F x)] g := by rw [a _ hx]; exact eq _ hx
  filter_upwards [eq _ hx,ng _ hx,ow.mem_nhds (sw hx),s.continuous.continuousAt.eventually q]
    with z ez hz wz qz
  exact ⟨qz.trans (iw.leftInvOn_invFunOn wz),(congrArg F ez).trans hz.2⟩

end
end RouteEight.Forms

/-! ## FormParam -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

variable {E B C : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {Y : Set E} {f : E → B} {x : E}

def family (F : B × E → E) : B × E → B × E := fun z => (z.1,F z)

def slice (F : B × E → C) (b : B) : E → C := fun z => F (b,z)

lemma smooth_slice {F : B × E → C} (s : Smooth F) (b : B) : Smooth (slice F b) :=
  s.comp (contDiff_const.prodMk contDiff_id)

lemma slice_der {F : B × E → C} (s : Smooth F) (b : B) (x u : E) :
    Der (slice F b) x u = Der F (b,x) (0,u) := by
  have h := ((at_point s (b,x)).hasFDerivAt.comp x
    ((hasFDerivAt_const (𝕜:=ℝ) b x).prodMk (hasFDerivAt_id x)))
  exact DFunLike.congr_fun h.fderiv u

lemma smooth_jac {F : B × E → C} (s : Smooth F) :
    Smooth (fun z : B × E => Der (slice F z.1) z.2) := by
  have e : (fun z : B × E => Der (slice F z.1) z.2) =
      fun z => (Der F z).comp (ContinuousLinearMap.inr ℝ B E) := by
    funext z
    exact ContinuousLinearMap.ext (slice_der s _ _)
  rw [e]
  exact (der_smooth s).clm_comp contDiff_const

variable {F : B × E → E}

lemma smooth_family (s : Smooth F) : Smooth (family F) := contDiff_fst.prodMk s

lemma full_family (s : Smooth F) (i : ∀ y, F (0,y)=y) (y : E) :
    Full (family F) (0,y) := by
  let D := Der F (0,y)
  let d := D.comp (ContinuousLinearMap.inl ℝ B E)
  let p := (ContinuousLinearEquiv.refl ℝ B).skewProd (ContinuousLinearEquiv.refl ℝ E) d
  have e (v : E) : D (0,v)=v := by
    have g := (slice_der s 0 y v).symm
    rw [show slice F 0=id from funext i,Der,Der,fderiv_id,ContinuousLinearMap.id_apply] at g
    exact g
  have h := (hasFDerivAt_fst (𝕜:=ℝ) (p:=((0,y) : B × E))).prodMk (at_point s (0,y)).hasFDerivAt
  refine ⟨p,?_⟩
  have pe : (p : B × E →L[ℝ] B × E) = (ContinuousLinearMap.fst ℝ B E).prod D := by
    apply ContinuousLinearMap.ext
    rintro ⟨u,v⟩
    change (u,v+D (u,0))=(u,D (u,v))
    conv_lhs => rw [← e v,← map_add,show ((0,v) : B × E)+(u,0)=(u,v) by simp]
  rw [pe]
  exact h

lemma inverse_family [FiniteDimensional ℝ E] [FiniteDimensional ℝ B]
    (c : IsCompact Y) (d : Y.Nonempty) (s : Smooth F) (i : ∀ y, F (0,y)=y) :
    ∃ G : B × E → E, Smooth G ∧ ∀ y∈Y, ∀ᶠ z in 𝓝 ((0,y) : B × E),
      G (z.1,F z)=z.2 ∧ F (z.1,G z)=z.2 := by
  let Z : Set (B × E) := {0} ×ˢ Y
  have h (z : B × E) (hz : z∈Z) : family F z = z := by
    rcases z with ⟨b,y⟩
    obtain rfl : b=0 := hz.1
    exact Prod.ext rfl (i y)
  have u (z : B × E) (hz : z∈Z) : Full (family F) z := by
    rcases z with ⟨b,y⟩
    obtain rfl : b=0 := hz.1
    exact full_family s i y
  obtain ⟨G,hG,k⟩ := compact_inverse (isCompact_singleton.prod c)
    ((singleton_nonempty _).prod d) (smooth_family s) h u
  refine ⟨fun z => (G z).2,hG.snd,?_⟩
  intro y hy
  filter_upwards [k (0,y) ⟨rfl,hy⟩] with z hz
  have e : (z.1,(G z).2)=G z := Prod.ext (congrArg Prod.fst hz.2).symm rfl
  exact ⟨congrArg Prod.snd hz.1,(congrArg F e).trans (congrArg Prod.snd hz.2)⟩

end
end RouteEight.Forms

/-! ## FormUniform -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

variable {E B C : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {Y : Set E} {f : E → B} {x : E}

variable {F : ℝ × E → B} (s : Smooth F)

def speed (F : ℝ × E → B) (b : ℝ) (y : E) : B := Der F (b,y) (1,0)

include s
lemma speed_smooth (b : ℝ) : Smooth (speed F b) :=
  smooth_slice ((der_smooth s).clm_apply (contDiff_const (c:=((1,0) : ℝ × E)))) b

lemma time_der (b : ℝ) (y : E) :
    HasDerivAt (fun u => F (u,y)) (speed F b y) b :=
  (at_point s (b,y)).hasFDerivAt.comp_hasDerivAt b
    ((hasDerivAt_id b).prodMk (hasDerivAt_const b y))

open Metric in
lemma time_uniform (c : IsCompact Y) (b : ℝ) {ε : ℝ} (p : 0<ε) :
    ∀ᶠ a in 𝓝 b, ∀ y∈Y, ‖F (a,y)-F (b,y)-(a-b) • speed F b y‖ ≤ ε * ‖a-b‖ := by
  let Q := fun z : ℝ × E => ‖speed F z.1 z.2 - speed F b z.2‖
  have hq : Continuous Q :=
    (((der_smooth s).continuous.clm_apply (continuous_const (y:=((1,0) : ℝ × E)))).sub
      ((speed_smooth s b).continuous.comp continuous_snd)).norm
  have e : ∀ᶠ a in 𝓝 b, ∀ y∈Y, Q (a,y) < ε := by
    apply uniform_at (P:=fun z => Q z < ε) c
    intro y _
    exact (hq.tendsto (b,y)).eventually (gt_mem_nhds (by simpa [Q] using p : Q (b,y)<ε))
  obtain ⟨δ,pδ,w⟩ := eventually_nhds_iff_ball.mp e
  filter_upwards [ball_mem_nhds b pδ] with a ha
  intro y hy
  let g : ℝ → B := fun t => F (t,y) - (t-b) • speed F b y
  have h (a : ℝ) : HasDerivAt g (speed F a y - speed F b y) a := by
    have u := (time_der s a y).sub (((hasDerivAt_id a).sub_const b).smul_const (speed F b y))
    rw [one_smul] at u
    exact u
  have r := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun a _ => (h a).hasDerivWithinAt) (fun a ha => (w a ha y hy).le)
    (convex_ball b δ) (mem_ball_self pδ) ha
  simpa only [g,sub_self,zero_smul,sub_zero,sub_right_comm (F (a,y))] using r

omit s in
lemma time_apply {T : ℝ → C} {w : C} (Y : Set E)
    (c : IsCompact Y) (b : ℝ) (s : Smooth F)
    (control : ∀ᶠ u in 𝓝 b, ∀ ε>0, (∀ y∈Y,
      ‖F (u,y)-F (b,y)-(u-b) • speed F b y‖ ≤ ε*‖u-b‖) →
      ‖T u-T b-(u-b) • w‖ ≤ ε*‖u-b‖) : HasDerivAt T w b := by
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε p
  filter_upwards [control,time_uniform s c b p] with u h k
  exact h _ p k

end
end RouteEight.Forms

/-! ## FormCartan -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

variable {f W : V I → V J} {α : Form J} (s : Smooth f) (a : Smooth α) (b : Smooth W)

def cov (f : V I → V J) : V I → A J →L[ℝ] A I := fun x => lift (Der f x).adjoint

include s in
lemma cov_smooth : Smooth (cov f) := smooth_lift (smooth_adj (der_smooth s))

include s in
lemma cov_der (x : V I) (v : A J) :
    ∑ i, up (e i) (Der (cov f) x (e i) v)=0 := by
  have z := congrFun (d_pull_const s v) x
  change (∑ i, up (e i) (Der (fun y => cov f y v) x (e i)))=0 at z
  simpa only [der_at (cov_smooth s)] using z

include s in
lemma d_cov {β : V I → A J} (h : Smooth β) (x : V I) :
    d (fun y => cov f y (β y)) x =
      ∑ i, up (e i) (cov f x (Der β x (e i))) := by
  simp only [d,der_eval (cov_smooth s) h,map_add,Finset.sum_add_distrib,cov_der s,add_zero]

omit [LinearOrder J] in
lemma shuffle (p : V I →L[ℝ] V J) (T : V J →L[ℝ] A I) :
    ∑ i, up (e i) (T (p (e i)))=∑ j, up (p.adjoint (e j)) (T (e j)) := by
  have h (i : I) (j : J) : p (e i) j = p.adjoint (e j) i := by
    rw [← e_inner,← inner_e (p.adjoint (e j)) i,p.adjoint_inner_left]
  simp_rw [← map_sum_e T (p (e _)),map_sum,map_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [h,spread]

def insertVelocity (f W : V I → V J) (α : Form J) : Form I :=
  fun x => cov f x (down (W x) (α (f x)))

include s a b in
lemma insert_smooth : Smooth (insertVelocity f W α) :=
  (cov_smooth s).clm_apply (smooth_paired (down (I:=J)) (f:=W) (g:=fun x => α (f x)) b (a.comp s))

lemma contract_d (x : V J) (w : V J) :
    down w (d α x) = Der α x w - ∑ j, up (e j) (down w (Der α x (e j))) := by
  rw [d,map_sum,← map_sum_e (Der α x) w,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [eq_sub_of_add_eq (down_up _ _ _),inner_e]

include s a b in
lemma cartan (x : V I) :
    d (insertVelocity f W α) x + insertVelocity f W (d α) x =
      cov f x (Der α (f x) (W x)) +
      along (Der f x).adjoint (Der W x).adjoint (α (f x)) := by
  let T := (cov f x).comp ((down (W x)).comp (Der α (f x)))
  have e := shuffle (Der f x) T
  simp only [T,ContinuousLinearMap.comp_apply] at e
  have h := smooth_paired (down (I:=J)) (f:=W) (g:=fun x => α (f x)) b (a.comp s)
  unfold insertVelocity
  rw [d_cov s h,contract_d,map_sub,map_sum,along_apply,ContinuousLinearMap.adjoint_adjoint]
  simp only [der_bil (down (I:=J)) (g:=fun z => α (f z)) b (a.comp s),der_comp s a,map_add,Finset.sum_add_distrib]
  rw [e]
  unfold cov
  simp only [lift_up]
  abel

end
end RouteEight.Forms

/-! ## FormTime -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

variable {F : ℝ × V I → V J} {α : Form J} (s : Smooth F) (h : Smooth α)
  (b : ℝ) (y : V I)

def drift (F : ℝ × V I → V J) (z : ℝ × V I) := Der (slice F z.1) z.2

def travel (F : ℝ × V I → V J) (α : Form J) (z : ℝ × V I) :=
  pull (slice F z.1) α z.2

include s
omit [LinearOrder I] [LinearOrder J] in
lemma drift_time : Der (drift F) (b,y) (1,0) = Der (speed F b) y := by
  apply ContinuousLinearMap.ext
  intro v
  unfold drift
  rw [← der_at (smooth_jac s), show (fun z : ℝ × V I => Der (slice F z.1) z.2 v) =
    fun z => Der F z (0,v) from funext fun z => slice_der s _ _ _,der_at (der_smooth s)]
  change _ = Der (slice (fun z => Der F z (1,0)) b) y v
  rw [slice_der ((der_smooth s).clm_apply contDiff_const),der_at (der_smooth s),mixed s]

include h
lemma travel_smooth : Smooth (travel F α) := by
  unfold travel pull
  exact (smooth_lift (smooth_adj (smooth_jac s))).clm_apply (h.comp s)

lemma travel_der :
    speed (travel F α) b y = cov (slice F b) y (Der α (F (b,y)) (speed F b y)) +
      along (drift F (b,y)).adjoint (Der (speed F b) y).adjoint (α (F (b,y))) := by
  change Der (fun z => lift (drift F z).adjoint (α (F z))) (b,y) (1,0) = _
  have a : Smooth (drift F) := smooth_jac s
  rw [der_eval (P:=fun z => lift (drift F z).adjoint) (f:=fun z => α (F z)) (smooth_lift (smooth_adj a)) (h.comp s),der_lift (smooth_adj a),
    der_adj a,drift_time s,der_comp s h]
  rfl

lemma travel_homotopy :
    speed (travel F α) b = d (insertVelocity (slice F b) (speed F b) α) +
      insertVelocity (slice F b) (speed F b) (d α) := by
  funext z
  rw [travel_der s h,Pi.add_apply,cartan (smooth_slice s b) h (speed_smooth s b)]
  rfl

end
end RouteEight.Forms

/-! ## FormIntegral -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

open MeasureTheory Metric

section Param
variable {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {F : ℝ × E → B}

def integrate (F : ℝ × E → B) (x : E) : B := ∫ t in (0:ℝ)..1, F (t,x)
def gradientField (F : ℝ × E → B) (z : ℝ × E) := Der (slice F z.1) z.2

omit [CompleteSpace B] in
lemma differentiate_integral (h : Smooth F) (x : E) :
    HasFDerivAt (integrate F) (integrate (gradientField F) x) x := by
  let S := Icc (0:ℝ) 1 ×ˢ closedBall x 1
  have c : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  have u : Smooth (gradientField F) := smooth_jac h
  have e : S.Nonempty := ⟨(0,x),left_mem_Icc.mpr zero_le_one,mem_closedBall_self zero_le_one⟩
  obtain ⟨z,_,mz⟩ := c.exists_isMaxOn e u.continuous.norm.continuousOn
  have a (y) : Continuous (fun t => F (t,y)) :=
    h.continuous.comp (continuous_id.prodMk continuous_const)
  have b (y) : Continuous (fun t => gradientField F (t,y)) :=
    u.continuous.comp (continuous_id.prodMk continuous_const)
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (𝕜:=ℝ) (μ:=volume) (F:=fun y t => F (t,y)) (F':=fun y t => gradientField F (t,y))
    (a:=0) (b:=1) (bound:=fun _ => ‖gradientField F z‖)
    (closedBall_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun y => (a y).aestronglyMeasurable)
    ((a x).intervalIntegrable _ _) (b x).aestronglyMeasurable
    (Eventually.of_forall ?_) (continuous_const.intervalIntegrable _ _)
    (Eventually.of_forall ?_)
  · intro y hy v hv
    rw [uIoc_of_le zero_le_one] at hy
    exact mz (show (y,v)∈S from ⟨Ioc_subset_Icc_self hy,hv⟩)
  intro y _ v _
  exact (at_point (smooth_slice h y) v).hasFDerivAt

lemma integral_smooth (h : Smooth F) : Smooth (integrate F) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing B with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x => (differentiate_integral h x).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (differentiate_integral h x).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ (integrate F)=integrate (gradientField F) from
      funext fun x => (differentiate_integral h x).fderiv]
    exact ih (smooth_jac h)
end Param

def curl (I : Type) [Fintype I] [LinearOrder I] : (V I →L[ℝ] A I) →L[ℝ] A I :=
  ∑ i, (up (e i)).comp (ContinuousLinearMap.apply ℝ (A I) (e i))

lemma d_curl (α : Form I) (x : V I) : d α x=curl I (Der α x) := by
  simp only [d,curl,sum_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply]

lemma integral_d {F : ℝ × V I → A I} (s : Smooth F) (x : V I) :
    d (integrate F) x= ∫ t in (0:ℝ)..1, d (slice F t) x := by
  have h : Smooth (gradientField F) := smooth_jac s
  have g : Continuous (fun t => gradientField F (t,x)) :=
    h.continuous.comp (continuous_id.prodMk continuous_const)
  rw [d_curl,show Der (integrate F) x=integrate (gradientField F) x from
    (differentiate_integral s x).fderiv,integrate,← (curl I).intervalIntegral_comp_comm
      (g.intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun _ _ => (d_curl _ _).symm

end
end RouteEight.Forms

/-! ## FormVolume -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

def mass2 (m : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => (((k:ℝ)+1)*((m:ℝ)-k))*mass2 m k

def vol (j : V I → End I) (b : ℕ) : Form I := fun x => power (j x) b

lemma mass2_pos (m : ℕ) : ∀ b ≤ m, 0 < mass2 m b := by
  intro b h
  induction b with
  | zero => exact zero_lt_one
  | succ b ih =>
    exact mul_pos (mul_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos)
      (sub_pos.mpr (Nat.cast_lt.mpr h))) (ih (Nat.le_of_succ_le h))

variable {X : Set (V I)} {r : V I → V I} {j : V I → End I} {m : ℕ}
    {x : V I} {α : Form I}

lemma vol_grade (j : V I → End I) (b : ℕ) : Pure (2*b) (vol j b) := fun _ => power_grade _ _

namespace Kahler
variable (k : Kahler X r j m)
include k

lemma vol_smooth (b : ℕ) : Smooth (vol j b) := by
  induction b with
  | zero => exact contDiff_const
  | succ b ih => exact k.lef_smooth ih

lemma vol_tangent (b : ℕ) : Tangent X r (vol j b) :=
  fun _ hx => (k.metric _ hx).power_tangent _

lemma vol_energy (hx : x∈X) (b : ℕ) :
    ⟪vol j b x,vol j b x⟫=mass2 m b := by
  unfold vol
  induction b with
  | zero => exact vac_norm _
  | succ b ih =>
    change ⟪raise (j x) (power (j x) b),power (j x) (b+1)⟫=_
    rw [← (raise (j x)).adjoint_inner_right,(k.metric _ hx).lower_power,real_inner_smul_right,ih,mass2]

lemma vol_flat (hx : x∈X) (b : ℕ) (v : V I) : contract r (vol j b) x v=0 := by
  induction b with
  | zero =>
    change contract r (fun _ => vacuum I) x v=0
    rw [contract_apply,der_const,map_zero]
  | succ b ih =>
    change contract r (Lef j (vol j b)) x v = 0
    rw [k.lef_contract (k.vol_smooth b) hx,ih,map_zero]

lemma vol_coclosed (hx : x∈X) (b : ℕ) : codiff r (vol j b) x=0 := by
  simp only [codiff,k.vol_flat hx,map_zero,Finset.sum_const_zero,neg_zero]

lemma top_closed (hx : x∈X) (s : Smooth α) (a : Pure (2*m) α) : diff r α x=0 := by
  rw [diff,project,d,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [lift_up]
  exact (k.metric _ hx).top_kill (project_idem k.toTube hx _)
    ((grade_der s a _ _).lifted _) _

lemma stokes (μ : Volume X r) (s : Smooth α) :
    dot μ.toMean (d α) (vol j m) = 0 := by
  let β := project r α
  have h := formal_adjoint k.toTube μ (project_smooth k.toTube s) (projected k.toTube α)
    (k.vol_smooth m) (k.vol_tangent m)
  have q := diff_wellDefined k.toTube (project_smooth k.toTube s) s
    (fun _ hx => projected k.toTube α _ hx)
  have a : dot μ.toMean (d α) (vol j m) = dot μ.toMean (diff r β) (vol j m) := by
    apply μ.toMean.equal
    · exact ((smooth_d s).continuous.inner (k.vol_smooth m).continuous).continuousOn
    · exact ((diff_smooth k.toTube (project_smooth k.toTube s)).continuous.inner
        (k.vol_smooth m).continuous).continuousOn
    intro y hy
    change ⟪d α y,vol j m y⟫=⟪diff r (project r α) y,vol j m y⟫
    rw [q hy,diff,project,project_pair k.toTube hy,k.vol_tangent _ _ hy]
  refine a.trans (h.trans ?_)
  rw [dot,← μ.toMean.constant 0]
  apply μ.toMean.equal
  · exact ((project_smooth k.toTube s).continuous.inner
      (codiff_smooth k.toTube (k.vol_smooth m)).continuous).continuousOn
  · exact continuousOn_const
  intro y hy
  simp only [k.vol_coclosed hy,inner_zero_right]

end Kahler

end
end RouteEight.Forms

/-! ## FormTest -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

def tests (X : Set (V I)) (r : V I → V I) : Submodule ℝ (Form I) where
  carrier := {α | Smooth α ∧ Tangent X r α}
  zero_mem' := ⟨contDiff_const,fun _ _ => map_zero _⟩
  add_mem' := by
    rintro α β ⟨a,b⟩ ⟨u,v⟩
    exact ⟨a.add u,fun x hx => by simp only [Pi.add_apply,map_add,b x hx,v x hx]⟩
  smul_mem' := by
    rintro c α ⟨a,b⟩
    exact ⟨contDiff_const.smul a,fun x hx => by simp only [Pi.smul_apply,map_smul,b x hx]⟩

abbrev Test (X : Set (V I)) (r : V I → V I) := ↥(tests X r)

variable {X : Set (V I)} {r : V I → V I} {j : V I → End I} {m : ℕ}
    (t : Tube X r) (k : Kahler X r j m) (u v : Test X r)

lemma test_smooth : Smooth (u : Form I) := u.2.1
lemma test_tangent : Tangent X r (u : Form I) := u.2.2

def dx : Test X r :=
  ⟨diff r u,(diff_smooth t (test_smooth u)),diff_tangent t u⟩

def dxs : Test X r :=
  ⟨codiff r u,codiff_smooth t (test_smooth u),codiff_tangent t u⟩

def dxL : Test X r :=
  ⟨Lef j u,k.lef_smooth (test_smooth u),k.lef_tangent (test_tangent u)⟩

def dxP : Test X r :=
  ⟨Low j u,k.low_smooth (test_smooth u),k.low_tangent (test_tangent u)⟩

def dxJ : Test X r :=
  ⟨twist j u,k.twist_smooth (test_smooth u),k.twist_tangent (test_tangent u)⟩

def gram (μ : Volume X r) (u v : Test X r) : ℝ := dot μ.toMean u v

abbrev formCore (μ : Volume X r) : PreInnerProductSpace.Core ℝ (Test X r) where
  inner := gram μ
  conj_inner_symm := by
    intro a b
    change gram μ b a = gram μ a b
    unfold gram dot
    exact congrArg μ.val (funext fun _ => real_inner_comm _ _)
  re_inner_nonneg := fun a => μ.positive _
    ((test_smooth a).continuous.inner (test_smooth a).continuous).continuousOn
    (fun _ _ => real_inner_self_nonneg)
  add_left := by
    intro a b c
    unfold gram dot
    rw [← map_add]
    exact congrArg μ.val (funext fun _ => inner_add_left _ _ _)
  smul_left := by
    intro a b s
    change gram μ (s • a) b = s • gram μ a b
    unfold gram dot
    rw [← map_smul]
    exact congrArg μ.val (funext fun _ => real_inner_smul_left _ _ _)

end
end RouteEight.Forms

/-! ## AdjRoom -/

namespace RouteEight.Adjacent
noncomputable section
open scoped Classical Topology RealInnerProductSpace
open Filter Set
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

variable {W : Type} [AddCommGroup W] [Module ℝ W]

structure Room (W H : Type) [AddCommGroup W] [Module ℝ W] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (q : W → W → ℝ) where
  embed : W →ₗ[ℝ] H
  dense : DenseRange embed
  pair : ∀ x y, ⟪embed x,embed y⟫=q x y
  extension : ∀ {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (A : W →ₗ[ℝ] B) (C : ℝ), (∀ w, ‖A w‖ ≤ C*‖embed w‖) →
    ∃ T : H →L[ℝ] B, ∀ w, T (embed w)=A w

open UniformSpace
lemma has_room (q : W → W → ℝ) (h : PreInnerProductSpace.Core ℝ W)
    (hq : h.inner=q) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H),
        Nonempty (Room W H q) := by
  let s : SeminormedAddCommGroup W := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜:=ℝ)
  let a : InnerProductSpace ℝ W := InnerProductSpace.ofCore h
  let e : W →L[ℝ] Completion W := Completion.toComplL
  refine ⟨Completion W,inferInstance,inferInstance,inferInstance,⟨e.toLinearMap,
    Completion.denseRange_coe,?_,?_⟩⟩
  · intro x y
    rw [← hq]
    exact Completion.inner_coe (𝕜:=ℝ) x y
  intro B _ _ _ A C k
  have bound (w : W) : ‖A w‖ ≤ C*‖w‖ := by
    change ∀ w : W, ‖A w‖ ≤ C*‖(w : Completion W)‖ at k
    simpa only [Completion.norm_coe] using k w
  let F := A.mkContinuous C bound
  exact ⟨F.extend e,fun w => F.extend_eq (e:=e) Completion.denseRange_coe
    (Completion.isUniformInducing_coe W) w⟩


namespace Room
omit [CompleteSpace H]
variable {q : W → W → ℝ} (a : Room W H q)

lemma separate {x y : H} (h : ∀ u, ⟪x,a.embed u⟫ = ⟪y,a.embed u⟫) : x=y := by
  have h' : ∀ w, ⟪x,w⟫ = ⟪y,w⟫ := by
    intro w
    refine a.dense.induction_on (p:=fun z => ⟪x,z⟫=⟪y,z⟫) w ?_ h
    exact isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜:=ℝ)).mp
  rw [inner_sub_left,h',sub_self]

lemma op_eq {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f g : H →L[ℝ] B} (h : ∀ u, f (a.embed u)=g (a.embed u)) : f=g :=
  DFunLike.coe_injective (a.dense.equalizer f.continuous g.continuous (funext h))

lemma bound {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (f : H →L[ℝ] B) {C : ℝ} (p : 0 ≤ C)
    (h : ∀ u, ‖f (a.embed u)‖ ≤ C*‖a.embed u‖) : ‖f‖ ≤ C :=
  f.opNorm_le_bound p fun x => a.dense.induction_on (p:=fun y => ‖f y‖ ≤ C*‖y‖) x
    (isClosed_le f.continuous.norm (continuous_const.mul continuous_norm)) h
end Room

end
end RouteEight.Adjacent

/-! ## FormRoom -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Set (V I)} {r : V I → V I} {j : V I → End I} {m : ℕ} {μ : Volume X r}
    (a : Room (Test X r) H (gram μ)) (t : Tube X r) (k : Kahler X r j m)
    (u v : Test X r)

lemma form_room (b : Volume X r) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H),
        Nonempty (Room (Test X r) H (gram b)) :=
  has_room _ (formCore b) rfl

lemma section_eq (h : EqOn (u : Form I) (v : Form I) X) : a.embed u=a.embed v := by
  apply a.separate
  intro w
  rw [a.pair,a.pair,gram,gram,dot,dot]
  apply μ.toMean.equal
  · exact ((test_smooth u).continuous.inner (test_smooth w).continuous).continuousOn
  · exact ((test_smooth v).continuous.inner (test_smooth w).continuous).continuousOn
  intro x hx
  exact congrArg (fun z => ⟪z,w.val x⟫) (h hx)

lemma section_sq : ‖a.embed u‖^2=μ.val (fun x => ‖u.val x‖^2) := by
  rw [← real_inner_self_eq_norm_sq,a.pair,gram,dot]
  simp only [real_inner_self_eq_norm_sq]

lemma section_bound {c : ℝ} (hc : 0≤c) (h : ∀ x∈X, ‖u.val x‖ ≤ c) :
    ‖a.embed u‖ ≤ c := by
  apply nonneg_le_nonneg_of_sq_le_sq hc
  rw [← sq,← sq,section_sq]
  exact μ.toMean.upper (((test_smooth u).continuous.norm.pow 2).continuousOn)
    fun x hx => pow_le_pow_left₀ (norm_nonneg _) (h x hx) 2

lemma section_rel {c : ℝ} (hc : 0≤c) (h : ∀ x∈X, ‖u.val x‖ ≤ c * ‖v.val x‖) :
    ‖a.embed u‖ ≤ c*‖a.embed v‖ := by
  apply nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hc (norm_nonneg _))
  rw [← sq,← sq,mul_pow,section_sq,section_sq,← smul_eq_mul,← map_smul]
  refine μ.toMean.mono (((test_smooth u).continuous.norm.pow 2).continuousOn)
    (continuous_const.smul ((test_smooth v).continuous.norm.pow 2)).continuousOn ?_
  intro x hx
  rw [Pi.smul_apply,smul_eq_mul,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h x hx) 2

lemma test_adj : ⟪a.embed (dx t u),a.embed v⟫ = ⟪a.embed u,a.embed (dxs t v)⟫ := by
  rw [a.pair,a.pair]
  exact formal_adjoint t μ (test_smooth u) (test_tangent u) (test_smooth v) (test_tangent v)

lemma test_trans : ⟪a.embed (dxs t u),a.embed v⟫ = ⟪a.embed u,a.embed (dx t v)⟫ := by
  rw [real_inner_comm,← test_adj a t,real_inner_comm]

lemma test_square : a.embed (dx t (dx t u))=0 :=
  (section_eq a _ 0 (diff_squared t (test_smooth u))).trans (map_zero _)

lemma test_cosquare : a.embed (dxs t (dxs t u))=0 := by
  apply a.separate
  intro w
  rw [test_trans,test_trans,test_square,inner_zero_right,inner_zero_left]

lemma test_lef_pair : ⟪a.embed (dxL k u),a.embed v⟫=⟪a.embed u,a.embed (dxP k v)⟫ := by
  rw [a.pair,a.pair,gram,gram,dot,dot]
  exact congrArg μ.val (funext fun x => (raise (j x)).adjoint_inner_right (u.val x) (v.val x) |>.symm)

lemma test_chain : a.embed (dx k.toTube (dxL k u))=a.embed (dxL k (dx k.toTube u)) :=
  section_eq a _ _ (k.lef_chain (test_smooth u))

lemma test_id : a.embed (dxs k.toTube (dxL k u))-a.embed (dxL k (dxs k.toTube u))=
    a.embed (dx k.toTube (dxJ k u))-a.embed (dxJ k (dx k.toTube u)) := by
  rw [← map_sub,← map_sub]
  exact section_eq a _ _ (k.identity (test_smooth u) (test_tangent u))

end
end RouteEight.Forms

/-! ## FormEnergy -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Set (V I)} {r : V I → V I} {j : V I → End I} {m : ℕ} {μ : Volume X r}
    (a : Room (Test X r) H (gram μ)) (t : Tube X r) (k : Kahler X r j m)
    (u v : Test X r)

def dirac : Test X r := dx t u + dxs t u


lemma energy :
    ⟪a.embed (dirac t u),a.embed (dirac t v)⟫ =
    ⟪a.embed (dx t u),a.embed (dx t v)⟫ + ⟪a.embed (dxs t u),a.embed (dxs t v)⟫ := by
  simp only [dirac,map_add,inner_add_left,inner_add_right]
  rw [← test_adj a t (dx t u) v,test_square,inner_zero_left,
    ← test_trans a t (dxs t u) v,test_cosquare,inner_zero_left,zero_add,add_zero]

lemma test_Jdd : a.embed (dxJ k (dx k.toTube (dx k.toTube u)))=0 := by
  rw [← map_zero a.embed]
  apply section_eq
  intro x hx
  change act (j x) (diff r (diff r u) x)=0
  rw [diff_squared k.toTube (test_smooth u) hx,Pi.zero_apply,map_zero]

lemma test_exchange :
    ⟪a.embed (dirac k.toTube (dxL k u)),a.embed (dirac k.toTube v)⟫ =
    ⟪a.embed (dirac k.toTube u),a.embed (dirac k.toTube (dxP k v))⟫ := by
  let t := k.toTube
  have q := congrArg (fun z : H => ⟪z,a.embed (dxs t v)⟫) (test_id a k u)
  have p := congrArg (fun z : H => ⟪z,a.embed v⟫) (test_id a k (dx t u))
  simp only [inner_sub_left] at q p
  rw [← test_adj a _ (dx _ _),test_square,inner_zero_left,
    ← test_adj a _ (dxL _ _),test_chain,test_lef_pair,test_adj a _ (dxs _ _)] at q
  rw [test_Jdd,inner_zero_left,sub_zero,test_trans,
    test_lef_pair a k (dxs _ _),test_trans a _ (dx _ _),test_adj a _ (dxJ _ _)] at p
  rw [energy,energy,test_chain]
  linarith only [p,q]

end
end RouteEight.Forms

/-! ## FormWeight -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Set (V I)} {r : V I → V I} {j : V I → End I} {m : ℕ} {μ : Volume X r}
    (a : Room (Test X r) H (gram μ)) (t : Tube X r) (k : Kahler X r j m)
    (u v : Test X r)

def dxN : Test X r :=
  ⟨fun x => number I (u.val x), (number I).contDiff.comp (test_smooth u),
    fun x hx => by rw [← lift_number,test_tangent u _ hx]⟩

lemma diff_count : dxN (dx t u) = dx t (dxN u) + dx t u := by
  apply Subtype.ext
  funext x
  change number I (lift (Der r x) (d u x)) =
    lift (Der r x) (d (fun z => number I (u.val z)) x) + lift (Der r x) (d u x)
  rw [lift_number,← map_add]
  apply congrArg (lift (Der r x))
  simp only [d,map_sum,number_up,der_lin _ (test_smooth u),Finset.sum_add_distrib]
  exact add_comm _ _


end
end RouteEight.Forms

/-! ## FormCriterion -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Set (V I)} {r : V I → V I} {j : V I → End I} {m : ℕ} {μ : Volume X r}
    (a : Room (Test X r) H (gram μ)) (t : Tube X r) (k : Kahler X r j m)
    (u v : Test X r)

variable [CompleteSpace H] {L : H →L[ℝ] H} {D : H → H} {F : I → Shift H}

def exact_test (z : Test X r) := a.embed (dx t z)


end
end RouteEight.Forms

/-! ## FormMatrix -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Set (V I)} {r : V I → V I} {j : V I → End I} {m : ℕ} {μ : Volume X r}
    (a : Room (Test X r) H (gram μ)) (t : Tube X r) (k : Kahler X r j m)
    (u v : Test X r)

abbrev MatrixField (I : Type) [Fintype I] := V I → (A I →L[ℝ] A I)

include t in
lemma proj_bound {x : V I} (hx : x∈X) (b : A I) : ‖lift (Der r x) b‖ ≤ ‖b‖ := by
  have p := project_pair t hx b (lift (Der r x) b)
  rw [project_idem t hx,real_inner_self_eq_norm_sq] at p
  by_cases z : ‖lift (Der r x) b‖=0
  · exact z.trans_le (norm_nonneg _)
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm z))
  rw [← sq,p]
  exact real_inner_le_norm _ _

variable {P Q : MatrixField I} (s : Smooth P)

def multiply : Test X r →ₗ[ℝ] Test X r where
  toFun z := ⟨project r (fun x => P x (z.val x)),
    project_smooth t (s.clm_apply (test_smooth z)),projected t _⟩
  map_add' := by
    intro z w
    apply Subtype.ext
    funext x
    exact (congrArg (lift (Der r x)) (map_add (P x) (z.val x) (w.val x))).trans (map_add _ _ _)
  map_smul' := by
    intro c z
    apply Subtype.ext
    funext x
    exact (congrArg (lift (Der r x)) (map_smul (P x) c (z.val x))).trans (map_smul _ _ _)

lemma multiply_bound {c : ℝ} (p : 0 ≤ c) (h : ∀ x∈X, ‖P x‖ ≤ c) :
    ‖a.embed (multiply t s u)‖ ≤ c * ‖a.embed u‖ := by
  apply section_rel a _ _ p
  intro x hx
  exact (proj_bound t hx (P x (u.val x))).trans (((P x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (h x hx) (norm_nonneg _)))

variable [CompleteSpace H]

lemma matrix_exists :
    ∃ T : H →L[ℝ] H, ∀ z, T (a.embed z)=a.embed (multiply t s z) := by
  obtain ⟨x,hx,mx⟩ := t.compact.exists_isMaxOn t.nonempty s.continuous.norm.continuousOn
  exact a.extension (a.embed.comp (multiply t s)) ‖P x‖
    fun z => multiply_bound a t z s (norm_nonneg _) (fun _ hy => mx hy)

def matrix : H →L[ℝ] H := (matrix_exists a t s).choose

lemma matrix_test : matrix a t s (a.embed u)=a.embed (multiply t s u) :=
  (matrix_exists a t s).choose_spec _

lemma matrix_bound {c : ℝ} (p : 0 ≤ c) (h : ∀ x∈X, ‖P x‖ ≤ c) : ‖matrix a t s‖ ≤ c :=
  a.bound _ p (fun z => by rw [matrix_test]; exact multiply_bound a t z s p h)

end
end RouteEight.Forms

/-! ## FormSpeed -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Set (V I)} {r : V I → V I} {j : V I → End I} {m : ℕ} {μ : Volume X r}
    (a : Room (Test X r) H (gram μ)) (t : Tube X r) (k : Kahler X r j m)
    (u v : Test X r)


omit [LinearOrder I] in
include t in
lemma mean_deriv {B : ℝ × V I → ℝ} (s : Smooth B) (b : ℝ) :
    HasDerivAt (fun c => μ.val (slice B c)) (μ.val (speed B b)) b := by
  apply time_apply X t.compact b s
  filter_upwards with c
  intro ε _ h
  rw [← map_sub,← map_smul,← map_sub]
  exact μ.toMean.bound ((((smooth_slice s c).sub (smooth_slice s b)).sub
    ((contDiff_const (c:=c-b)).smul (speed_smooth s b))).continuous.continuousOn) h

variable [CompleteSpace H]


end
end RouteEight.Forms

/-! ## FormMass -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

variable {X : Set (V I)} {r : V I → V I} {j : V I → End I} {m : ℕ}
    {F : ℝ × V I → V I} {α : Form I}
    (k : Kahler X r j m) (μ : Volume X r) (s : Smooth F) (a : Smooth α)

omit [LinearOrder I] in
lemma fix_mean {W : ℝ × V I → A I} (t : Tube X r) (h : Smooth W) {β : Form I}
    (b : Smooth β) (u : ℝ) :
    HasDerivAt (fun y => dot μ.toMean (slice W y) β)
      (dot μ.toMean (speed W u) β) u := by
  let g := fun z : ℝ × V I => ⟪W z,β z.2⟫
  have e : Smooth g := h.inner ℝ (b.comp contDiff_snd)
  have v (x) : speed g u x=⟪speed W u x,β x⟫ := by
    have w := (time_der e u x).unique
      (HasDerivAt.inner ℝ (time_der h u x) (hasDerivAt_const u (β x)))
    rwa [inner_zero_right,zero_add] at w
  have q := mean_deriv (μ:=μ) t e u
  rw [show speed g u=(fun x => ⟪speed W u x,β x⟫) from funext v] at q
  exact q

include k in
lemma top_pair_zero {α : Form I} (b : Smooth α)
    (z : EqOn (project r α) 0 X) : dot μ.toMean α (vol j m)=0 := by
  rw [dot,← μ.toMean.constant 0]
  apply μ.toMean.equal
  · exact (b.continuous.inner (k.vol_smooth m).continuous).continuousOn
  · exact continuousOn_const
  intro y hy
  change ⟪α y,vol j m y⟫=0
  rw [← k.vol_tangent m y hy,← project_pair k.toTube hy,
    show lift (Der r y) (α y)=0 from z hy,inner_zero_left]

include k s a in
lemma mass_deriv (u : ℝ) (h : EqOn
    (project r (insertVelocity (slice F u) (speed F u) (d α))) 0 X) :
    HasDerivAt (fun y => dot μ.toMean (pull (slice F y) α) (vol j m)) 0 u := by
  have v := fix_mean μ k.toTube (travel_smooth s a) (k.vol_smooth m) u
  have z := k.stokes μ (insert_smooth (smooth_slice s u) a (speed_smooth s u))
  have q := top_pair_zero k μ (insert_smooth (smooth_slice s u) (smooth_d a) (speed_smooth s u)) h
  have e : dot μ.toMean (speed (travel F α) u) (vol j m)=0 := by
    rw [travel_homotopy s a,dot]
    unfold dot at z q
    simp only [Pi.add_apply,inner_add_left]
    rw [show (fun x => ⟪d (insertVelocity (slice F u) (speed F u) α) x,vol j m x⟫ +
      ⟪insertVelocity (slice F u) (speed F u) (d α) x,vol j m x⟫) =
      (fun x => ⟪d (insertVelocity (slice F u) (speed F u) α) x,vol j m x⟫) +
      fun x => ⟪insertVelocity (slice F u) (speed F u) (d α) x,vol j m x⟫ from rfl,
      map_add,z,q,zero_add]
  rw [e] at v
  exact v

end
end RouteEight.Forms

/-! ## FormMotion -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

variable {X : Set (V I)} {r : V I → V I} {x : V I} (t : Tube X r) (v : V I)

omit [LinearOrder I]


include t
lemma tube_chord (hx : x∈X) :
    ∀ᶠ z : V I × V I in 𝓝 (0,x), z.2 + z.1 ∈ X → r z.2 + z.1 ∈ X → z.2 ∈ X := by
  let C := fun z : V I × V I => z.2 + r z.2 - r (z.2+z.1)
  have s : Smooth C := (contDiff_snd.add (t.smooth.comp contDiff_snd)).sub
    (t.smooth.comp (contDiff_snd.add contDiff_fst))
  obtain ⟨U,hU,inj⟩ := point_inj (smooth_family s) (full_family s (by simp [C]) x)
  have h : Continuous (fun z : V I × V I => (z.1,r z.2)) :=
    continuous_fst.prodMk (t.smooth.continuous.comp continuous_snd)
  have m : U ∈ 𝓝 (0,r x) := by rw [t.fix hx]; exact hU
  filter_upwards [hU,h.continuousAt.eventually m,continuous_snd.continuousAt.eventually
    (t.near _ hx)] with z hz uz rz
  intro a b
  have eq : family C z=family C (z.1,r z.2) := by
    refine Prod.ext rfl ?_
    change z.2 + r z.2 - r (z.2+z.1) = r z.2 + r (r z.2) - r (r z.2+z.1)
    rw [t.fix a,t.fix b,t.fix rz.1]
    abel
  exact (congrArg Prod.snd (inj hz uz eq)).symm ▸ rz.1


structure InverseOn (X : Set (V I)) (f g : V I → V I) : Prop where
  forth : MapsTo f X X
  back : MapsTo g X X
  left : ∀ y∈X, (fun z => g (f z)) =ᶠ[𝓝 y] id
  right : ∀ y∈X, (fun z => f (g z)) =ᶠ[𝓝 y] id

omit t [Fintype I] in
lemma InverseOn.flip {f g : V I → V I} (p : InverseOn X f g) : InverseOn X g f :=
  ⟨p.back,p.forth,p.right,p.left⟩


end
end RouteEight.Forms

/-! ## FormTurn -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

def turn (r : V I → V I) (f : V I → V J) (α : Form J) : Form I :=
  project r (pull f α)

variable {X : Set (V I)} {Y : Set (V J)} {r : V I → V I} {q : V J → V J}
    {x : V I} {f : V I → V J} {g : V J → V K} {α : Form J}
    (t : Tube X r) (u : Tube Y q) (s : Smooth f) (m : MapsTo f X Y)

omit [LinearOrder I] [LinearOrder J] in
include t u s m in
lemma maps_der (hx : x∈X) :
    (Der q (f x)).comp ((Der f x).comp (Der r x)) = (Der f x).comp (Der r x) := by
  apply ContinuousLinearMap.ext
  intro v
  have a := t.restricted_der (f:=fun z => q (f z)) (g:=f) (fun _ h => u.fix (m h))
    (at_point (u.smooth.comp s) _) (at_point s _) hx v
  rw [der_comp s u.smooth] at a
  exact a

include t u s m in
lemma maps_lift (hx : x∈X) (b : A J) :
    lift (Der r x) (lift (Der f x).adjoint (lift (Der q (f x)) b))=
      lift (Der r x) (lift (Der f x).adjoint b) := by
  have a := congrArg ContinuousLinearMap.adjoint (maps_der t u s m hx)
  simp only [ContinuousLinearMap.adjoint_comp,u.adjoint (m hx),t.adjoint hx] at a
  rw [lift_comp,lift_comp,lift_comp,a]

include t u s m in
lemma turn_cut (hx : x∈X) (α : Form J) : turn r f (project q α) x=turn r f α x :=
  maps_lift t u s m hx _

include t u s m in
lemma turn_comp (l : Smooth g) (hx : x∈X) (α : Form K) :
    turn r f (turn q g α) x=turn r (g ∘ f) α x := by
  rw [show turn q g α=project q (pull g α) from rfl,turn_cut t u s m hx]
  unfold turn
  rw [pull_comp s l]

include t u s m in
lemma turn_chain (h : Smooth α) (hx : x∈X) :
    diff r (turn r f α) x=turn r f (diff q α) x := by
  rw [show turn r f α=project r (pull f α) from rfl,diff_wellDefined t (project_smooth t (smooth_pull s h)) (smooth_pull s h)
    (fun _ hy => projected t _ _ hy) hx,show diff q α=project q (d α) from rfl,turn_cut t u s m hx]
  unfold turn diff
  rw [d_pull s h]

lemma turn_on_id {f : V I → V I} (e : f =ᶠ[𝓝 x] id) (α : Form I) :
    turn r f α x=project r α x := by
  unfold turn project pull
  rw [show Der f x=ContinuousLinearMap.id ℝ _ from e.fderiv_eq.trans fderiv_id,
    ContinuousLinearMap.adjoint_id,lift_id,e.self_of_nhds]
  rfl

def turnTest : Test Y q →ₗ[ℝ] Test X r where
  toFun a := ⟨turn r f a,project_smooth t (smooth_pull s (test_smooth a)),projected t _⟩
  map_add' := by
    intro a b
    apply Subtype.ext
    funext y
    change lift (Der r y) (lift (Der f y).adjoint (a.val (f y)+b.val (f y)))=_
    rw [map_add,map_add]
    rfl
  map_smul' := by
    intro c a
    apply Subtype.ext
    funext y
    change lift (Der r y) (lift (Der f y).adjoint (c • a.val (f y)))=_
    rw [map_smul,map_smul]
    rfl

end
end RouteEight.Forms

/-! ## FormInsert -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

variable {X : Set (V I)} {r : V I → V I} {j : V I → End I} {m : ℕ}
    {F : ℝ × V I → V I} {α : Form I} {x : V I} {b : ℝ}
    (t : Tube X r) (k : Kahler X r j m) (s : Smooth F)
    (maps : ∀ᶠ y in 𝓝 b, MapsTo (slice F y) X X)

omit [LinearOrder I] in
include t s maps in
lemma speed_tan (hx : x∈X) : Der r (F (b,x)) (speed F b x)=speed F b x := by
  have d := time_der s b x
  have h := (at_point t.smooth (F (b,x))).hasFDerivAt.comp_hasDerivAt b d
  exact (h.congr_of_eventuallyEq (maps.mono fun y m => (t.fix (m hx)).symm)).unique d

include t s maps in
lemma insert_cut (hx : x∈X) :
    project r (insertVelocity (slice F b) (speed F b) (project r α)) x =
      project r (insertVelocity (slice F b) (speed F b) α) x := by
  let f := slice F b
  have a : MapsTo f X X := maps.self_of_nhds
  have v : Der r (f x) (speed F b x) = speed F b x := speed_tan t s maps hx
  unfold project insertVelocity cov
  rw [lift_down,t.adjoint (a hx),v,maps_lift t t (smooth_slice s b) a hx]

include k s maps in
lemma top_variation (a : Smooth α) (h : Pure (2*m) α) :
    EqOn (project r (insertVelocity (slice F b) (speed F b) (d α))) 0 X := by
  intro x hx
  rw [← insert_cut k.toTube s maps hx]
  have q : project r (d α) (slice F b x)=0 := k.top_closed (maps.self_of_nhds hx) a h
  rw [project,insertVelocity,q,map_zero,map_zero,map_zero,Pi.zero_apply]

end
end RouteEight.Forms

/-! ## FormChange -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

variable {X : Set (V I)} {r : V I → V I} {j : V I → End I} {m : ℕ}
    {F : ℝ × V I → V I} {f g : V I → V I}
    (k : Kahler X r j m) (μ : Volume X r) (s : Smooth F)

def jac (j : V I → End I) (m : ℕ) (f : V I → V I) (x : V I) : ℝ :=
  ⟪pull f (vol j m) x,vol j m x⟫ / mass2 m m

def changeOfVar (μ : Volume X r) (j : V I → End I) (m : ℕ) (f : V I → V I) : Prop :=
  ∀ a : V I → ℝ, Smooth a → μ.val (fun x => jac j m f x * a (f x))=μ.val a

lemma pull_on_id {x : V I} (e : f =ᶠ[𝓝 x] id) (α : Form I) :
    pull f α x=α x := by
  rw [pull,show Der f x=ContinuousLinearMap.id ℝ _ from e.fderiv_eq.trans fderiv_id,
    ContinuousLinearMap.adjoint_id,lift_id,e.self_of_nhds]
  rfl

include k in
lemma jac_zero {x : V I} (hx : x∈X) (e : f =ᶠ[𝓝 x] id) : jac j m f x=1 := by
  rw [jac,pull_on_id e,k.vol_energy hx,div_self (mass2_pos m _ le_rfl).ne']


include k in
lemma change_of_mass
    (h : ∀ α : Form I, Smooth α → Pure (2*m) α →
      dot μ.toMean (pull f α) (vol j m) = dot μ.toMean α (vol j m)) :
    changeOfVar μ j m f := by
  intro a sa
  let α := fun y => a y • vol j m y
  have e := h α (sa.smul (k.vol_smooth m)) (fun _ => (vol_grade j m _).mul _)
  have g : (fun x => ⟪pull f α x,vol j m x⟫) =
      mass2 m m • (fun x => jac j m f x * a (f x)) := by
    funext y
    rw [show α=(fun y => a y • vol j m y) from rfl,pull_mul,real_inner_smul_left,Pi.smul_apply,
      smul_eq_mul,jac,← mul_assoc,mul_div_cancel₀ _ (mass2_pos m _ le_rfl).ne',mul_comm]
  have p : dot μ.toMean α (vol j m) = μ.val (mass2 m m • a) := by
    apply μ.toMean.equal
    · exact ((sa.smul (k.vol_smooth m)).continuous.inner (k.vol_smooth m).continuous).continuousOn
    · exact (continuous_const.smul sa.continuous).continuousOn
    intro x hx
    change ⟪a x • vol j m x,vol j m x⟫=mass2 m m * a x
    rw [real_inner_smul_left,k.vol_energy hx,mul_comm]
  rw [p,dot,g,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at e
  exact mul_left_cancel₀ (mass2_pos m _ le_rfl).ne' e

end
end RouteEight.Forms

/-! ## FormPrimitive -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

open MeasureTheory Metric
variable {p : ℕ} {α β : Form I} {S : Set (V I)} {x y : V I}

lemma grade_down {u : A I} (h : Grade (p+1) u) (v : V I) : Grade p (down v u) := by
  have g := down_act (ContinuousLinearMap.id ℝ _) v u
  rw [← number,h,map_smul,ContinuousLinearMap.adjoint_id,ContinuousLinearMap.id_apply,
    Nat.cast_succ,add_smul,one_smul,add_comm (down v u),add_left_inj] at g
  exact g.symm

lemma lift_dead {u : A I} (h : Grade (p+1) u) : lift (0 : V I →L[ℝ] V I) u=0 := by
  apply down_ext
  · rw [inner_zero_left,← show e (∅ : Finset I)=vacuum I from rfl,inner_e]
    exact (h.lifted _).coord (by simp)
  intro v
  simp only [lift_down,map_zero,zero_apply]

lemma integral_grade {F : ℝ × V I → A I} (h : Smooth F)
    (g : ∀ b, Pure p (slice F b)) : Pure p (integrate F) := by
  intro z
  have q : Continuous (fun t => F (t,z)) :=
    h.continuous.comp (continuous_id.prodMk continuous_const)
  have l : part I p (integrate F z)=integrate F z := by
    rw [integrate,← (part I p).intervalIntegral_comp_comm (q.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun t _ => part_pure (g t z)
  have a := part_grade p (integrate F z)
  rwa [l] at a

def ray (x : V I) (z : ℝ × V I) : V I := x + z.1 • (z.2 - x)

omit [LinearOrder I] in
lemma ray_smooth (x : V I) : Smooth (ray x) :=
  contDiff_const.add (contDiff_fst.smul (contDiff_snd.sub contDiff_const))

omit [LinearOrder I] [Fintype I] in
lemma ray_mem (c : Convex ℝ S) (hx : x∈S) (hy : y∈S) {b : ℝ} (hb : b∈uIcc (0:ℝ) 1) :
    ray x (b,y) ∈ S := by
  rw [uIcc_of_le zero_le_one] at hb
  have w := c hx hy (sub_nonneg.mpr hb.2) hb.1 (sub_add_cancel 1 b)
  rw [sub_smul,one_smul] at w
  rw [ray,smul_sub]
  convert w using 1
  abel

def sweeping (x : V I) (α : Form I) (z : ℝ × V I) :=
  insertVelocity (slice (ray x) z.1) (speed (ray x) z.1) α z.2

lemma sweeping_smooth (x : V I) (a : Smooth α) : Smooth (sweeping x α) := by
  have h := ray_smooth x
  have b : Smooth (fun z : ℝ × V I => speed (ray x) z.1 z.2) :=
    (der_smooth h).clm_apply contDiff_const
  have q := (smooth_lift (smooth_adj (smooth_jac h))).clm_apply
    (((down (I:=I)).contDiff.comp b).clm_apply (a.comp h))
  exact q

lemma sweeping_grade (x : V I) (g : Pure (p+1) α) (b : ℝ) :
    Pure p (slice (sweeping x α) b) := by
  intro z
  exact (grade_down (g _) _).lifted _

lemma ray_stokes (a : Smooth α) (c : Convex ℝ S) (hx : x∈S) (hy : y∈S)
    (h : EqOn (d α) 0 S) :
    d (integrate (sweeping x α)) y=α y - pull (fun _ : V I => x) α y := by
  let F := ray x
  have s := ray_smooth x
  have z : Continuous (fun t => speed (travel F α) t y) :=
    (((der_smooth (travel_smooth s a)).continuous.clm_apply
      (continuous_const (y:=((1,0) : ℝ × V I)))).comp (continuous_id.prodMk continuous_const))
  rw [integral_d (sweeping_smooth x a)]
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => time_der (travel_smooth s a) t y) (z.intervalIntegrable 0 1)
  have e1 : slice (ray x) 1=id := by funext z; simp [slice,ray]
  have e0 : slice (ray x) 0=fun _ => x := by funext z; simp [slice,ray]
  have e' : (∫ t in (0:ℝ)..1, speed (travel (ray x) α) t y)=
      α y - pull (fun _ : V I => x) α y := by
    refine e.trans ?_
    simp only [travel,e1,e0,pull_on_id (EventuallyEq.refl _ _)]
  refine Eq.trans (intervalIntegral.integral_congr ?_) e'
  intro t ht
  change d (slice (sweeping x α) t) y = speed (travel (ray x) α) t y
  have zy : d α (slice (ray x) t y)=0 := h (ray_mem c hx hy ht)
  rw [travel_homotopy s a,Pi.add_apply,insertVelocity,
    zy,map_zero,map_zero,add_zero]
  rfl


lemma primitive (a : Smooth α) (g : Pure (p+1) α)
    (c : Convex ℝ S) (hx : x∈S) (h : EqOn (d α) 0 S) :
    ∃ β : Form I, Smooth β ∧ Pure p β ∧ EqOn (d β) α S := by
  have s := sweeping_smooth x a
  refine ⟨_,integral_smooth s,integral_grade s (sweeping_grade x g),?_⟩
  intro z hz
  rw [ray_stokes a c hx hz h,pull,Der,fderiv_fun_const,Pi.zero_apply,map_zero,lift_dead (g x),sub_zero]

lemma scalar_grade_zero {v : A I} (h : Grade 0 v) : v=v ∅ • vacuum I := by
  apply v_ext
  intro s
  rw [vacuum,PiLp.smul_apply,smul_eq_mul,e_val]
  by_cases p : s=∅
  · simp [p]
  rw [h.coord (by simpa using p),if_neg p,mul_zero]

lemma constant_form (a : Smooth α) (g : Pure 0 α)
    (c : Convex ℝ S) (hx : x∈S) (h : EqOn (d α) 0 S) :
    EqOn α (fun _ => α x) S := by
  have z : integrate (sweeping x α)=0 := by
    funext y
    have q (b : ℝ) : sweeping x α (b,y)=0 := by
      rw [sweeping,insertVelocity,scalar_grade_zero (g _),map_smul,down_vac,smul_zero,map_zero]
    simp only [integrate,q,intervalIntegral.integral_zero,Pi.zero_apply]
  intro y hy
  have e := ray_stokes a c hx hy h
  have q : pull (fun _ : V I => x) α y=α x := by
    rw [pull,scalar_grade_zero (g x),map_smul,lift_unit]
  rw [z,show d (0 : Form I)=0 from d_const _,Pi.zero_apply,q,eq_comm,sub_eq_zero] at e
  exact e

end
end RouteEight.Forms

/-! ## GermForms -/

namespace RouteEight.Germs
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter Metric RouteEight.Fock RouteEight.Forms
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

open RouteEight.Germs.Field
variable {p : ℕ} {x : V I}

def forms (I : Type) [Fintype I] [LinearOrder I] (p : ℕ) : Submodule ℝ (Form I) where
  carrier := {α | Smooth α ∧ Pure p α}
  zero_mem' := ⟨contDiff_const,fun y => by simp only [Grade,Pi.zero_apply,map_zero,smul_zero]⟩
  add_mem' := by
    rintro a b ⟨s,g⟩ ⟨h,k⟩
    exact ⟨s.add h,fun y => (g y).add (k y)⟩
  smul_mem' := by
    rintro r a ⟨s,g⟩
    exact ⟨contDiff_const.smul s,fun y => (g y).mul _⟩

def formField (I : Type) [Fintype I] [LinearOrder I] (p : ℕ) : Field (V I) where
  A := ↥(forms I p)
  group := inferInstance
  vanished x :=
    { carrier := {α | α.val =ᶠ[𝓝 x] 0}
      zero_mem' := EventuallyEq.rfl
      add_mem' := fun a b => (a.and b).mono fun _ h =>
        (congrArg₂ (·+·) h.1 h.2).trans (add_zero _)
      neg_mem' := fun a => a.mono fun _ h => (congrArg Neg.neg h).trans neg_zero }
  local_zero := fun h => eventually_eventually_nhds.mpr h
  clip := fun {f} s a => ⟨fun y => f y • a.val y,s.smul a.2.1,fun y => (a.2.2 y).mul _⟩
  clip_zero := by
    intro x a f _ h
    exact h.mono fun y hy => (congrArg (· • a.val y) hy).trans (zero_smul _ _)
  clip_one := by
    intro x a f _ h
    exact h.mono fun y hy => sub_eq_zero.mpr ((congrArg (· • a.val y) hy).trans (one_smul _ _))
  clip_germ := by
    intro x a f _ h
    exact h.mono fun y hy => (congrArg (f y • ·) hy).trans (smul_zero _)

lemma form_near {α β : ↥(forms I p)} :
    (formField I p).Near x α β ↔ α.val =ᶠ[𝓝 x] β.val := by
  change (∀ᶠ y in 𝓝 x, α.val y-β.val y=0) ↔ ∀ᶠ y in 𝓝 x, α.val y=β.val y
  simp only [sub_eq_zero]

def formD (I : Type) [Fintype I] [LinearOrder I] (p) :
    ↥(forms I p) →+ ↥(forms I (p+1)) where
  toFun a := ⟨d a.val,smooth_d a.2.1,pure_der a.2.1 a.2.2⟩
  map_zero' := Subtype.ext (d_const _)
  map_add' a b := Subtype.ext (d_add a.2.1 b.2.1)

def formConst (I : Type) [Fintype I] [LinearOrder I] (c : ℝ) : ↥(forms I 0) :=
  ⟨scalar (fun _ => c),contDiff_const,pure_const _⟩

def deRham (I : Type) [Fintype I] [LinearOrder I] : Resolution (V I) where
  term := formField I
  d := formD I
  local_d := by
    intro n y a b h
    exact form_near.mpr ((eventually_eventually_nhds.mpr (form_near.mp h)).mono
      (fun _ e => d_on_germ e))
  square := fun _ a => Subtype.ext (d_d a.2.1)
  base := formConst I
  base_zero := Subtype.ext (funext fun _ => zero_smul _ _)
  base_closed := fun _ => Subtype.ext (d_const _)
  base_faithful := by
    intro y c h
    have z : c • vacuum I = 0 := (form_near.mp h).self_of_nhds
    have e := congrArg (fun a => ⟪a,vacuum I⟫) z
    simpa only [real_inner_smul_left,vac_norm,mul_one,inner_zero_left] using e
  base_local := by
    intro y a h
    obtain ⟨δ,pos,w⟩ := eventually_nhds_iff_ball.mp (form_near.mp h)
    have u := constant_form a.2.1 a.2.2 (convex_ball y δ) (mem_ball_self pos)
      (fun _ hz => w _ hz)
    refine ⟨a.val y ∅,form_near.mpr ?_⟩
    filter_upwards [ball_mem_nhds y pos] with z hz
    exact (u hz).trans (scalar_grade_zero (a.2.2 _))
  exact_local := by
    intro n y a h
    obtain ⟨δ,pos,w⟩ := eventually_nhds_iff_ball.mp (form_near.mp h)
    obtain ⟨β,b,g,r⟩ := primitive a.2.1 a.2.2 (convex_ball y δ) (mem_ball_self pos)
      (fun _ hz => w _ hz)
    exact ⟨⟨β,b,g⟩,form_near.mpr (Filter.mem_of_superset (ball_mem_nhds y pos) (fun _ hz => r hz))⟩

end
end RouteEight.Germs

/-! ## AlexSmooth -/

namespace RouteEight.Germs
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter Metric RouteEight.Fock RouteEight.Forms
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

namespace Alex
variable {p q : ℕ}

lemma degree_zero {a : Tuple E 0} (h : Nice a) : Smooth (fun y => a (fun _ => y)) := by
  suffices g : ∀ n (u : Tuple E n), Nice u → n=0 → Smooth (fun y => u (fun _ => y)) from g _ _ h rfl
  intro n u t
  induction t with
  | leaf s => exact fun _ => s
  | push _ _ _ => intro e; omega
  | add _ _ l k => exact fun e => (l e).add (k e)

lemma degree_succ {a : Tuple E (p+1)} (h : Nice a) {T : Tuple E (p+1) → Prop}
    (hp : ∀ {f : E → ℝ} {u : Tuple E p}, Smooth f → Nice u → T (push f u))
    (ha : ∀ {u v}, Nice u → Nice v → T u → T v → T (u+v)) : T a := by
  suffices g : ∀ n (u : Tuple E n), Nice u → ∀ e : n=p+1, T (e ▸ u) from g _ _ h rfl
  intro n u t
  induction t with
  | leaf _ => intro e; omega
  | push f u _ =>
    intro e
    obtain rfl := Nat.succ.inj e
    exact hp f u
  | add l k hl hk =>
    intro e
    subst e
    exact ha l k (hl rfl) (hk rfl)

def theta (I : Type) [Fintype I] [LinearOrder I] : {p : ℕ} → Tuple (V I) p → Form I
  | 0,a => scalar (fun y => a (fun _ => y))
  | _+1,a => fun x => d (theta I (atHead a x)) x

structure Compatible (I : Type) [Fintype I] [LinearOrder I] (p : ℕ) : Prop where
  regular : ∀ {a : Tuple (V I) p}, Nice a → Smooth (theta I a) ∧ Pure p (theta I a)
  add : ∀ {a b : Tuple (V I) p}, Nice a → Nice b → theta I (a+b)=theta I a+theta I b
  mul : ∀ {a : Tuple (V I) p}, Nice a → ∀ c : ℝ, theta I (c • a)=c • theta I a

lemma compatible_zero (I : Type) [Fintype I] [LinearOrder I] : Compatible I 0 := by
  refine ⟨fun h => ⟨(degree_zero h).smul contDiff_const,pure_const _⟩,?_,?_⟩
  · intro a b _ _
    funext x
    simp only [theta,scalar,Pi.add_apply,add_smul]
  intro a _ c
  funext x
  simp only [theta,scalar,Pi.smul_apply,smul_eq_mul,mul_smul]

variable {a b : Tuple (V I) p} {f : V I → ℝ}
lemma Compatible.push (c : Compatible I p) (h : Nice a) (f : V I → ℝ) :
    theta I (push f a)=fun x => f x • d (theta I a) x := by
  funext x
  change d (theta I (atHead (Alex.push f a) x)) x = _
  rw [head_push,c.mul h]
  exact congrFun (d_smul (c.regular h).1 (f x)) x

lemma compatible_succ (c : Compatible I p) : Compatible I (p+1) := by
  have add {u v : Tuple (V I) (p+1)} (h : Nice u) (k : Nice v) :
      theta I (u+v)=theta I u+theta I v := by
    funext x
    have a := h.head x
    have b := k.head x
    change d (theta I (atHead u x+atHead v x)) x = _
    rw [c.add a b,d_add (c.regular a).1 (c.regular b).1]
    rfl
  refine ⟨?_,fun h k => add h k,?_⟩
  · intro u hu
    refine degree_succ hu (T:=fun a => Smooth (theta I a) ∧ Pure (p+1) (theta I a)) ?_ ?_
    · intro g v h k
      rw [c.push k]
      obtain ⟨a,b⟩ := c.regular k
      exact ⟨h.smul (smooth_d a),fun x => (pure_der a b x).mul _⟩
    intro v w h k ih ik
    rw [add h k]
    exact ⟨ih.1.add ik.1,fun x => (ih.2 x).add (ik.2 x)⟩
  intro u h r
  funext x
  change d (theta I (r • atHead u x)) x = _
  rw [c.mul (h.head x)]
  exact congrFun (d_smul (c.regular (h.head x)).1 r) x

lemma compatible (I : Type) [Fintype I] [LinearOrder I] (p) : Compatible I p := by
  induction p with
  | zero => exact compatible_zero I
  | succ p h => exact compatible_succ h
end Alex

end
end RouteEight.Germs

/-! ## AlexTheta -/

namespace RouteEight.Germs
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter Metric RouteEight.Fock RouteEight.Forms
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

namespace Alex
variable {p q : ℕ}

variable {a b : Tuple (V I) p} {f : V I → ℝ} {x : V I}

lemma Nice.regular (u : Nice a) : Smooth (theta I a) := ((compatible I p).regular u).1
lemma Nice.pure (u : Nice a) : Pure p (theta I a) := ((compatible I p).regular u).2

lemma theta_zero : theta I (0 : Tuple (V I) p)=0 := by
  have v := (compatible I p).mul (Nice.zero _) 0
  rwa [zero_smul,zero_smul] at v

lemma theta_sub (h : Nice a) (k : Nice b) :
    theta I (a-b)=theta I a-theta I b := by
  have z : theta I (-b)= -theta I b := by
    simpa only [neg_one_smul] using (compatible I p).mul k (-1)
  rw [sub_eq_add_neg,(compatible I p).add h k.neg,z,sub_eq_add_neg]

lemma theta_leaf (f : V I → ℝ) : theta I (leaf f)=scalar f := rfl

lemma theta_delta (h : Nice a) : theta I (delta a)=d (theta I a) := by
  induction h with
  | @leaf f s =>
    have u : Nice (leaf (1 : V I → ℝ)) := .leaf contDiff_const
    have w := Nice.leaf s
    rw [delta_leaf,theta_sub (.push (f:=1) contDiff_const w) (.push s u),
      (compatible I 0).push w,(compatible I 0).push u,
      show theta I (leaf (1 : V I → ℝ)) = fun _ => (1:ℝ) • vacuum I from rfl,d_const]
    funext y
    simp only [Pi.one_apply,Pi.sub_apply,Pi.zero_apply,one_smul,smul_zero,sub_zero]
  | @push p a f s h ih =>
    rw [delta_push,theta_sub (.push (f:=1) contDiff_const (.push s h)) (.push s h.delta),
      (compatible I _).push (.push s h),(compatible I _).push h.delta,
      ih,d_d h.regular]
    funext y
    simp only [Pi.one_apply,Pi.sub_apply,Pi.zero_apply,one_smul,smul_zero,sub_zero]
  | add h k ih ik =>
    rw [delta_add,(compatible I _).add h.delta k.delta,(compatible I _).add h k,
      ih,ik,d_add h.regular k.regular]

lemma theta_near (h : Around x a b) : theta I a =ᶠ[𝓝 x] theta I b := by
  induction p generalizing x with
  | zero =>
    obtain ⟨U,u,h⟩ := h
    filter_upwards [u] with y hy
    exact congrArg (fun r : ℝ => r • vacuum I) (h (fun _ => y) (fun _ => hy))
  | succ p ih =>
    filter_upwards [h.eventually] with z hz
    obtain ⟨U,u,l⟩ := hz
    have e : Around z (atHead a z) (atHead b z) := by
      refine ⟨U,u,?_⟩
      intro w hw
      apply l
      intro i
      cases i using Fin.cases with
      | zero => simpa using mem_of_mem_nhds u
      | succ i => simpa using hw i
    exact d_on_germ (ih e)

def defineTheta (I : Type) [Fintype I] [LinearOrder I] (p) :
    ↥(space (V I) p) →+ ↥(forms I p) where
  toFun a := ⟨theta I a.val,(compatible I p).regular a.2⟩
  map_zero' := Subtype.ext theta_zero
  map_add' u v := Subtype.ext ((compatible I p).add u.2 v.2)

def formsComparison (I : Type) [Fintype I] [LinearOrder I] :
    Compare (resol (V I)) (deRham I) where
  map := defineTheta I
  unit _ := rfl
  local_map h := form_near.mpr (theta_near (near.mp h))
  chain _ a := Subtype.ext (theta_delta a.2)
end Alex

end
end RouteEight.Germs

/-! ## AlexWedge -/

namespace RouteEight.Germs
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter Metric RouteEight.Fock RouteEight.Forms
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

namespace Alex
variable {p q n : ℕ} {a a' : Tuple E p} {b b' : Tuple E q} {x : E} {f : E → ℝ}

lemma Nice.product (e : q+p=n) (h : Nice a) (k : Nice b) : Nice (aw e a b) := by
  induction h generalizing n with
  | leaf s =>
    subst n
    rw [aw_leaf]
    exact k.cut s
  | push s _ ih =>
    subst n
    rw [aw_push rfl]
    exact .push s (ih rfl)
  | add _ _ ih ik =>
    rw [aw_add]
    exact (ih e).add (ik e)

lemma theta_clip {u : Tuple (V I) p} (h : Nice u) (f : V I → ℝ) :
    theta I (clip f u)=fun y => f y • theta I u y := by
  funext y
  cases p with
  | zero => simp only [theta,scalar,clip,mul_smul]
  | succ p =>
    change d (theta I (atHead (clip f u) y)) y=f y • d (theta I (atHead u y)) y
    have z : atHead (clip f u) y=f y • atHead u y := by
      funext w
      simp only [atHead,clip,Fin.cons_zero,Pi.smul_apply,smul_eq_mul]
    rw [z,(compatible I p).mul (h.head y)]
    exact congrFun (d_smul (h.head y).regular _) y

lemma theta_aw {u : Tuple (V I) p} {v : Tuple (V I) q} {z : V I}
    (e : q+p=n) (h : Nice u) (k : Nice v) (l : Around z (delta v) 0) :
    theta I (aw e u v) =ᶠ[𝓝 z] cup (theta I u) (theta I v) := by
  induction h generalizing n with
  | leaf h =>
    subst n
    rw [aw_leaf,theta_clip k,theta_leaf]
    exact Eventually.of_forall fun y => by
      simp only [cup,scalar,map_smul,smul_apply,unit_wedge]
  | @push p a f s h ih =>
    subst n
    rw [aw_push rfl,(compatible I _).push (Nice.product rfl h k),(compatible I _).push h]
    have g := theta_near l
    rw [theta_delta k,theta_zero] at g
    filter_upwards [eventually_eventually_nhds.mpr (ih rfl),g] with y hy gy
    change f y • d (theta I (aw rfl a v)) y =
      wedge (f y • d (theta I a) y) (theta I v y)
    rw [d_on_germ hy,d_cup h.regular k.regular,Pi.add_apply,cup,cup,gy,Pi.zero_apply,
      map_zero,add_zero,map_smul,smul_apply]
  | add h w ih iw =>
    rw [aw_add,(compatible I _).add (Nice.product e h k) (Nice.product e w k),
      (compatible I _).add h w]
    filter_upwards [ih e,iw e] with y a b
    rw [Pi.add_apply,a,b,cup,cup,cup,Pi.add_apply,map_add,add_apply]

omit [NormedSpace ℝ E] in
lemma Around.aw_left (e : q+p=n) (h : Around x a 0) (b : Tuple E q) :
    Around x (aw e a b) 0 := by
  obtain ⟨U,u,k⟩ := h
  exact ⟨U,u,fun w hw => (congrArg (· * _) (k (w ∘ front _ _ e) (fun _ => hw _))).trans (zero_mul _)⟩

omit [NormedSpace ℝ E] in
lemma Around.aw_right (e : q+p=n) (a : Tuple E p) (h : Around x b 0) :
    Around x (aw e a b) 0 := by
  obtain ⟨U,u,k⟩ := h
  exact ⟨U,u,fun w hw => (congrArg (_ * ·) (k (w ∘ back _ _ e) (fun _ => hw _))).trans (mul_zero _)⟩

omit [NormedSpace ℝ E] in
lemma Around.closed_aw (e : q+p=n) (h : Around x (Alex.delta a) 0) (k : Around x (Alex.delta b) 0) :
    Around x (Alex.delta (aw e a b)) 0 := by
  rw [delta_aw]
  obtain ⟨U,u,l⟩ := h.aw_left (show q+(p+1)=n+1 by omega) b
  obtain ⟨V,v,w⟩ := k.aw_right (show (q+1)+p=n+1 by omega) a
  refine ⟨U∩V,inter_mem u v,?_⟩
  intro z hz
  rw [Pi.add_apply,Pi.smul_apply,l _ (fun i => (hz i).1),w _ (fun i => (hz i).2),
    Pi.zero_apply,smul_zero,add_zero]
end Alex

end
end RouteEight.Germs

/-! ## AlexBridge -/

namespace RouteEight.Germs
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter Metric RouteEight.Fock RouteEight.Forms
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

namespace Alex
variable {p q : ℕ}

variable {K : Set E} {a b : Tuple E p} {u : Tuple (V I) p}
  {X : Set (V I)} {α : Form I}

def Closed (K : Set E) (a : Tuple E p) := ∀ x∈K, Around x (delta a) 0
def Exact (K : Set E) (b : Tuple E (p+1)) :=
  ∃ c : Tuple E p, Nice c ∧ ∀ x∈K, Around x (delta c) b


omit [NormedSpace ℝ E] in
lemma Closed.product {n} (e : q+p=n) {b : Tuple E q} (h : Closed K a) (w : Closed K b) :
    Closed K (aw e a b) := fun _ hx => Around.closed_aw e (h _ hx) (w _ hx)

omit [NormedSpace ℝ E] in
lemma Closed.restrict {D : Set E} (h : Closed K a) (s : D ⊆ K) : Closed D a :=
  fun _ hx => h _ (s hx)

lemma Closed.theta_closed (h : Closed X u) (a : Nice u) : EqOn (d (theta I u)) 0 X := by
  intro x hx
  have e := (theta_near (h x hx)).self_of_nhds
  rwa [theta_delta a,theta_zero] at e

lemma Exact.theta_exact {v : Tuple (V I) (p+1)} (h : Exact X v) :
    ∃ β : Form I, Smooth β ∧ EqOn (d β) (theta I v) X := by
  obtain ⟨c,k,w⟩ := h
  refine ⟨_,k.regular,?_⟩
  intro x hx
  have e := (theta_near (w x hx)).self_of_nhds
  rwa [theta_delta k] at e

lemma represent (k : IsCompact X) (s : Smooth α) (g : Pure (p+1) α)
    (h : ∀ x∈X, d α =ᶠ[𝓝 x] 0) :
    ∃ a : Tuple (V I) (p+1), Nice a ∧ Closed X a ∧
      ∃ β : Form I, Smooth β ∧ EqOn (theta I a - α) (d β) X := by
  let v : ↥(forms I (p+1)) := ⟨α,s,g⟩
  have c : (deRham I).Cycle (p+1) X v := fun _ hx => form_near.mpr (h _ hx)
  obtain ⟨a,ha,⟨b,hb⟩⟩ := (formsComparison I).lift k c
  refine ⟨a.val,a.2,fun _ hx => near.mp (ha _ hx),b.val,b.2.1,?_⟩
  intro x hx
  exact (form_near.mp (hb _ hx)).self_of_nhds.symm
end Alex

end
end RouteEight.Germs

/-! ## SingReal -/

namespace RouteEight.Singular
noncomputable section
open scoped Classical ContDiff Topology
open Set Filter Metric LocalCap
open OMA.S_wp_hodge_conjecture
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open RouteEight.Duality RouteEight.Germs
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p q n : ℕ} {x : E} {X Y U : Set E}

abbrev R (p : ℕ) (E : Type) [TopologicalSpace E] := Chain p E →ₗ[ℚ] ℝ

lemma factorReal {A B : Type} [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
    (M : Submodule ℚ A) (F : A →ₗ[ℚ] B) (L : A →ₗ[ℚ] ℝ)
    (h : ∀ x ∈ M, F x = 0 → L x = 0) :
    ∃ H : B →ₗ[ℚ] ℝ, ∀ x ∈ M, L x = H (F x) := by
  let f := F.comp M.subtype
  have r : LinearMap.range f.rangeRestrict = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    rintro ⟨z,y,rfl⟩
    exact ⟨y,rfl⟩
  obtain ⟨g,eq⟩ := f.rangeRestrict.exists_rightInverse_of_surjective r
  obtain ⟨b,eb⟩ := (L.comp (M.subtype.comp g)).exists_extend
  refine ⟨b,?_⟩
  intro x hx
  let y := f.rangeRestrict ⟨x,hx⟩
  have e : F (g y).val = F x := congrArg Subtype.val (LinearMap.ext_iff.mp eq y)
  have l := h (x-(g y).val) (M.sub_mem hx (g y).property) (by rw [map_sub,e,sub_self])
  rw [map_sub,sub_eq_zero] at l
  exact l.trans (LinearMap.ext_iff.mp eb y).symm

omit [NormedSpace ℝ E]
def atom (s : Simplex p E) : Chain p E := Finsupp.single s 1

def summing (f : Simplex p E → ℝ) : R p E := Finsupp.linearCombination ℚ f

lemma sum_atom (f : Simplex p E → ℝ) (s : Simplex p E) : summing f (atom s)=f s := by
  rw [summing,atom,Finsupp.linearCombination_single,one_smul]

lemma same {a b : R p E} (h : ∀ s, a (atom s)=b (atom s)) : a=b :=
  LinearMap.ext fun c => WordPrism.agree _ _ c fun s _ => h s

lemma sameOn {a b : R p E} (h : ∀ s, (∀ t, s t ∈ X) → a (atom s)=b (atom s))
    (c : Chain p E) (hc : On X c) : a c=b c :=
  WordPrism.agree _ _ c fun s hs => h s (hc s hs)

def step (a : R p E) : R (p+1) E := a.comp (boundary p)
lemma step_apply (a : R p E) (c : Chain (p+1) E) : step a c=a (boundary p c) := rfl
lemma square (a : R p E) : step (step a) = 0 := by
  apply LinearMap.ext
  intro c
  rw [step_apply,step_apply,bd_bd,map_zero,LinearMap.zero_apply]

def Quiet (X : Set E) (a : R p E) := ∀ c, On X c → a c=0
def ClosedOn (X : Set E) (a : R p E) := Quiet X (step a)
def ExactOn (X : Set E) (a : R (p+1) E) := ∃ b : R p E, ∀ c, On X c → a c=step b c
def Vanish (X : Set E) (a : R p E) := ∀ c, On X c → IsCycle c → a c=0

lemma actual {a : R (p+1) E} (h : Vanish X a) : ExactOn X a := by
  obtain ⟨b,k⟩ := factorReal (SmallChainsProof.W863SupportClasses.supportedChains (p+1) X)
    (boundary p) a (fun c hc z => h c ((On.mem _ _).mp hc) z)
  exact ⟨b,fun c hc => k _ ((On.mem _ _).mpr hc)⟩

lemma Quiet.shrink {a : R p E} (h : Quiet X a) (s : Y ⊆ X) : Quiet Y a :=
  fun c hc => h c (hc.mono s)

lemma ClosedOn.shrink {a : R p E} (h : ClosedOn X a) (s : Y ⊆ X) : ClosedOn Y a :=
  Quiet.shrink h s

lemma ClosedOn.fills {a : R p E} (h : ClosedOn X a) {c : Chain p E} (u : Fills X c) : a c=0 := by
  obtain ⟨b,hb,rfl⟩ := u
  exact h b hb


lemma step_atom (a : R p E) (s : Simplex (p+1) E) :
    step a (atom s)=∑ i : Fin (p+2), (-1:ℝ)^i.val * a (atom (simplexFace s i)) := by
  change a (WordPrism.edge p (Finsupp.single s 1))=_
  rw [WordPrism.edge_unit,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
  rfl

lemma Quiet.atomwise {a : R p E} (h : ∀ s, (∀ t, s t ∈ X) → a (atom s)=0) : Quiet X a :=
  sameOn (b:=0) h


end
end RouteEight.Singular

/-! ## PeriodView -/

namespace RouteEight.Periods
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter MeasureTheory Metric
open OMA.S_wp_hodge_conjecture BertiniGeometry LocalCap
open VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior VerifiedStokes.W863SimplexSlice
open RouteEight.Fock RouteEight.Adjacent RouteEight.Forms RouteEight.Evaluation
open RouteEight.Germs RouteEight.Singular RouteEight.Models
variable {n d p q j k : ℕ} {X Y U : Set (HSpace n)}
  {s : Simplex p (HSpace n)} {η ξ : AmbientForm (HSpace n) p}

def integrand (η : AmbientForm (HSpace n) p) (s : Simplex p (HSpace n)) (u : Param p) :=
  η (simplexExtension s u) (fun i => Der (simplexExtension s) u (basisVec i))

lemma extension_sm (s : Simplex p (HSpace n)) : Smooth (simplexExtension s) := by
  by_cases h : IsSmoothSimplex s
  · rw [simplexExtension,dif_pos h]
    exact contDiff_infty.mpr h.choose_spec.1
  rw [simplexExtension,dif_neg h]
  exact contDiff_const

lemma integral_ok (a : Smooth η) (s : Simplex p (HSpace n)) :
    IntegrableOn (integrand η s) (Domain p) := by
  have b := extension_sm s
  have z : Smooth (integrand η s) :=
    eval_smooth (v:=fun x i => Der (simplexExtension s) x (basisVec i)) (a.comp b)
      (fun _ => (der_smooth b).clm_apply contDiff_const)
  exact z.continuous.continuousOn.integrableOn_compact (compact_domain _)

lemma integral_value (η : AmbientForm (HSpace n) p) (s : Simplex p (HSpace n)) :
    simplexPeriod η s=∫ u in Domain p, integrand η s u := rfl

lemma evaluated (l : ℂ →L[ℝ] ℝ) (a : Smooth η) (s : Simplex p (HSpace n)) :
    l (simplexPeriod η s)=∫ u in Domain p, l (integrand η s u) :=
  (l.integral_comp_comm (integral_ok a s)).symm


variable [LinearOrder (EuclIdx n)] {α β γ : Form (EuclIdx n)} {r : E n → E n}

def inflate (p : ℕ) (α : Form (EuclIdx n)) : AmbientForm (HSpace n) p :=
  pre (toEucl n).toContinuousLinearMap (post Complex.ofRealCLM (viewA p α))

lemma inflate_sm (p : ℕ) (a : Smooth α) : Smooth (inflate p α) :=
  pre_sm _ (post_sm _ (viewA_sm _ a))

lemma inflate_d (p : ℕ) (a : Smooth α) : extDeriv (inflate p α)=inflate (p+1) (Forms.d α) := by
  rw [inflate,pre_d _ (post_sm _ (viewA_sm _ a)),post_d _ (viewA_sm _ a),viewA_d _ a,inflate]

lemma inflate_val (p : ℕ) (α : Form (EuclIdx n)) (x : HSpace n) (v : Fin p → HSpace n) :
    inflate p α x v=(evalA _ p (α (toEucl n x)) (fun i => toEucl n (v i)):ℂ) := rfl

def integral (p : ℕ) (α : Form (EuclIdx n)) : R p (HSpace n) :=
  summing fun s => (simplexPeriod (inflate p α) s).re

lemma integral_atom (α : Form (EuclIdx n)) (s : Simplex p (HSpace n)) :
    integral p α (atom s)=(simplexPeriod (inflate p α) s).re := sum_atom _ _

lemma integral_read {l : ℂ →L[ℝ] ℝ} (a : Smooth α) (b : Smooth η)
    (e : Read (toEucl n) l η α) (s : Simplex p (HSpace n)) :
    integral p α (atom s)=l (simplexPeriod η s) := by
  rw [integral_atom,←Complex.reCLM_apply,evaluated _ (inflate_sm _ a),evaluated l b]
  apply integral_congr_ae
  filter_upwards with u
  rw [integrand,inflate_val,Complex.reCLM_apply,Complex.ofReal_re,(read_iff _ _).mp e]
  rfl

end
end RouteEight.Periods

/-! ## SingCup -/

namespace RouteEight.Singular
noncomputable section
open scoped Classical ContDiff Topology
open Set Filter Metric LocalCap
open OMA.S_wp_hodge_conjecture
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open RouteEight.Duality RouteEight.Germs
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p q n : ℕ} {x : E} {X Y U : Set E}

omit [NormedSpace ℝ E]
def mult (e : q+p=n) (a : R p E) (b : R q E) : R n E :=
  summing fun s => a (atom (first p q e s))*b (atom (lastPart p q e s))

lemma mult_atom (e : q+p=n) (a : R p E) (b : R q E) (s : Simplex n E) :
    mult e a b (atom s)=a (atom (first p q e s))*b (atom (lastPart p q e s)) :=
  sum_atom _ s

def word {m : ℕ} (s : Simplex m E) (a : R p E) : Alex.Tuple (Fin (m+1)) p :=
  fun w => a (atom (WordPrism.precompose s p w))

lemma word_step {m : ℕ} (s : Simplex m E) (a : R p E) :
    word s (step a)=Alex.delta (word s a) := by
  funext w
  rw [word,step_atom]
  apply Finset.sum_congr rfl
  intro i _
  rw [WordPrism.precompose_face]
  rfl

lemma word_mult {m : ℕ} (s : Simplex m E) (e : q+p=n) (a : R p E) (b : R q E) :
    word s (mult e a b) = Alex.aw e (word s a) (word s b) := by
  funext w
  have f : first p q e (WordPrism.precompose s n w)=
      WordPrism.precompose s p (w ∘ Alex.front _ _ e) :=
    ContinuousMap.ext fun x => congrArg s (_root_.stdSimplex.map_comp_apply _ _ x)
  have l : lastPart p q e (WordPrism.precompose s n w)=
      WordPrism.precompose s q (w ∘ Alex.back _ _ e) :=
    ContinuousMap.ext fun x => congrArg s (_root_.stdSimplex.map_comp_apply _ _ x)
  rw [word,mult_atom,f,l]
  rfl

lemma word_id (s : Simplex n E) (a : R n E) : word s a id=a (atom s) := by
  have e : WordPrism.precompose s n id=s :=
    ContinuousMap.ext fun x => congrArg s (_root_.stdSimplex.map_id_apply x)
  rw [word,e]

lemma step_mult (e : q+p=n) (a : R p E) (b : R q E) :
    step (mult e a b) = mult (show q+(p+1)=n+1 by omega) (step a) b +
      (-1:ℝ)^p • mult (show (q+1)+p=n+1 by omega) a (step b) := by
  apply same
  intro s
  rw [LinearMap.add_apply,LinearMap.smul_apply,← word_id,← word_id s (mult _ _ b),
    ← word_id s (mult _ a (step b)),word_step,word_mult,word_mult,word_mult,word_step,word_step,
    Alex.delta_aw]
  rfl

def vertexTuple (s : Simplex p E) : Fin (p+1) → E := fun i => s (_root_.stdSimplex.vertex i)
def read (a : Alex.Tuple E p) : R p E := summing fun s => a (vertexTuple s)
lemma read_atom (a : Alex.Tuple E p) (s : Simplex p E) :
    read a (atom s) = a (vertexTuple s) := sum_atom _ _

lemma read_step (a : Alex.Tuple E p) : read (Alex.delta a) = step (read a) := by
  apply same
  intro s
  rw [read_atom,step_atom,Alex.delta]
  apply Finset.sum_congr rfl
  intro i _
  have eq : vertexTuple (simplexFace s i)=vertexTuple s ∘ i.succAbove :=
    funext fun k => congrArg s (_root_.stdSimplex.map_vertex _ k)
  rw [read_atom,eq]

lemma read_mult (e : q+p=n) (a : Alex.Tuple E p) (b : Alex.Tuple E q) :
    read (Alex.aw e a b) = mult e (read a) (read b) := by
  apply same
  intro s
  have f : vertexTuple (first p q e s)=vertexTuple s ∘ Alex.front _ _ e :=
    funext fun i => congrArg s (_root_.stdSimplex.map_vertex _ i)
  have l : vertexTuple (lastPart p q e s)=vertexTuple s ∘ Alex.back _ _ e :=
    funext fun i => congrArg s (_root_.stdSimplex.map_vertex _ i)
  rw [read_atom,mult_atom,read_atom,read_atom,f,l]
  rfl

end
end RouteEight.Singular

/-! ## PeriodFaces -/

namespace RouteEight.Periods
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter MeasureTheory Metric
open OMA.S_wp_hodge_conjecture BertiniGeometry LocalCap
open VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior VerifiedStokes.W863SimplexSlice
open RouteEight.Fock RouteEight.Adjacent RouteEight.Forms RouteEight.Evaluation
open RouteEight.Germs RouteEight.Singular RouteEight.Models
variable {n d p q j k : ℕ} {X Y U : Set (HSpace n)}
  {s : Simplex p (HSpace n)} {η ξ : AmbientForm (HSpace n) p}

lemma face_smooth {s : Simplex (p+1) (HSpace n)} (h : IsSmoothSimplex s) (i : Fin (p+2)) :
    IsSmoothSimplex (simplexFace s i) :=
  RouteEight.Helpers.smooth_precompose h i.succAbove

lemma face_zero (s : Simplex (p+2) (HSpace n)) (i : Fin (p+2)) :
    simplexFace (simplexFace s i.succ) 0=simplexFace (simplexFace s 0) i := by
  apply ContinuousMap.ext
  intro x
  change s (_root_.stdSimplex.map i.succ.succAbove (_root_.stdSimplex.map
    (0 : Fin (p+2)).succAbove x)) =
    s (_root_.stdSimplex.map (0 : Fin (p+3)).succAbove (_root_.stdSimplex.map i.succAbove x))
  rw [_root_.stdSimplex.map_comp_apply,_root_.stdSimplex.map_comp_apply]
  have u : i.succ.succAbove ∘ (0 : Fin (p+2)).succAbove =
      (0 : Fin (p+3)).succAbove ∘ i.succAbove := by
    funext j
    simp only [Function.comp_apply,Fin.succAbove_zero,Fin.succ_succAbove_succ]
  rw [u]

def headPoint (s : Simplex p (HSpace n)) := toEucl n (s (_root_.stdSimplex.vertex 0))

lemma head_face (s : Simplex (p+1) (HSpace n)) (i : Fin (p+1)) :
    headPoint (simplexFace s i.succ)=headPoint s := by
  change toEucl n (s (_root_.stdSimplex.map _ (_root_.stdSimplex.vertex _)))=_
  rw [_root_.stdSimplex.map_vertex,Fin.succ_succAbove_zero]
  rfl

def verts (s : Simplex p (HSpace n)) : Fin (p+1) → E n :=
  (toEucl n) ∘ vertexTuple s

lemma cons_vertex (s : Simplex (p+1) (HSpace n)) :
    Fin.cons (headPoint s) (verts (simplexFace s 0)) = verts s := by
  funext i
  cases i using Fin.cases with
  | zero => rw [Fin.cons_zero]; rfl
  | succ i =>
    rw [Fin.cons_succ]
    change toEucl n (s (_root_.stdSimplex.map (0 : Fin (p+2)).succAbove
      (_root_.stdSimplex.vertex i)))=_
    rw [_root_.stdSimplex.map_vertex,Fin.succAbove_zero]
    rfl

lemma head_zero (s : Simplex 0 (HSpace n)) : (fun _ : Fin (0+1) => headPoint s)=verts s := by
  funext i
  rw [show i=0 by omega]
  rfl

end
end RouteEight.Periods

/-! ## PeriodStokes -/

namespace RouteEight.Periods
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter MeasureTheory Metric
open OMA.S_wp_hodge_conjecture BertiniGeometry LocalCap
open VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior VerifiedStokes.W863SimplexSlice
open RouteEight.Fock RouteEight.Adjacent RouteEight.Forms RouteEight.Evaluation
open RouteEight.Germs RouteEight.Singular RouteEight.Models
variable {n d p q j k : ℕ} {X Y U : Set (HSpace n)}
  {s : Simplex p (HSpace n)} {η ξ : AmbientForm (HSpace n) p}

variable [LinearOrder (EuclIdx n)] {α β γ : Form (EuclIdx n)} {r : E n → E n}

lemma integral_stokes (a : Smooth α) {s : Simplex (p+1) (HSpace n)}
    (hs : IsSmoothSimplex s) :
    integral (p+1) (Forms.d α) (atom s) =
      ∑ i : Fin (p+2), (-1:ℝ)^i.val * integral p α (atom (simplexFace s i)) := by
  rw [integral_atom,←inflate_d p a,
    ←stokes_simplex (contDiff_infty.mp (inflate_sm p a) 1) hs,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_atom,show (-1:ℂ)^i.val=↑((-1:ℝ)^i.val) by push_cast; rfl,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

lemma integral_sub (a : Smooth α) (b : Smooth β) (p : ℕ) :
    integral p (α-β)=integral p α-integral p β := by
  apply same
  intro s
  rw [LinearMap.sub_apply,integral_atom,integral_atom,integral_atom,
    integral_value,integral_value,integral_value,← Complex.sub_re]
  have e : integrand (inflate p (α-β)) s =
      (fun u => integrand (inflate p α) s u - integrand (inflate p β) s u) := by
    funext u
    simp only [integrand,inflate_val,Pi.sub_apply,map_sub,ContinuousAlternatingMap.sub_apply,
      Complex.ofReal_sub]
  rw [e,MeasureTheory.integral_sub (integral_ok (inflate_sm p a) s) (integral_ok (inflate_sm p b) s)]

lemma integral_zero (s : Simplex p (HSpace n)) :
    integral p 0 (atom s) = 0 := by
  rw [integral_atom,integral_value]
  have z : integrand (inflate (n:=n) p 0) s = 0 := by
    funext u
    simp [integrand,inflate_val]
  simp only [z,Pi.zero_apply,MeasureTheory.integral_zero,Complex.zero_re]

lemma integral_constant (α : Form (EuclIdx n)) (s : Simplex 0 (HSpace n))
    (hs : IsSmoothSimplex s) :
    integral 0 α (atom s) = ⟪α (toEucl n (s (_root_.stdSimplex.vertex 0))),vacuum _⟫ := by
  have u : Domain 0=univ := by
    apply eq_univ_of_forall
    intro x
    exact ⟨fun i => Fin.elim0 i,by simp⟩
  let v : BarySimplex 0 := _root_.stdSimplex.vertex 0
  have z : simplexExtension s (affine v)=s v := by
    rw [simplexExtension,dif_pos hs]
    exact hs.choose_spec.2 v
  rw [integral_atom,integral_value,u,Measure.restrict_univ,
    Measure.volume_pi_eq_dirac (affine v),integral_dirac,integrand,inflate_val,
    Complex.ofReal_re,z,evalA_apply,blade]

end
end RouteEight.Periods

/-! ## PeriodHom -/

namespace RouteEight.Periods
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter MeasureTheory Metric
open OMA.S_wp_hodge_conjecture BertiniGeometry LocalCap
open VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior VerifiedStokes.W863SimplexSlice
open RouteEight.Fock RouteEight.Adjacent RouteEight.Forms RouteEight.Evaluation
open RouteEight.Germs RouteEight.Singular RouteEight.Models
variable {n d p q j k : ℕ} {X Y U : Set (HSpace n)}
  {s : Simplex p (HSpace n)} {η ξ : AmbientForm (HSpace n) p}

variable [LinearOrder (EuclIdx n)] {α β γ : Form (EuclIdx n)} {r : E n → E n}

open Alex (Tuple Nice delta atHead theta)
variable {a b : Tuple (E n) p} {a' b' : Tuple (E n) (p+1)}

def testIntegral (a : Tuple (E n) p) (s : Simplex p (HSpace n)) :=
  integral p (theta _ a) (atom s)

def hom : ∀ p : ℕ, Tuple (E n) (p+1) → Simplex p (HSpace n) → ℝ
  | 0, a, s => testIntegral (atHead a (headPoint s)) s
  | p+1, a, s =>
    let b := atHead a (headPoint s)
    testIntegral b s - hom p b (simplexFace s 0)

def remainder : ∀ p : ℕ, Tuple (E n) p → Simplex p (HSpace n) → ℝ
  | 0, _, _ => 0
  | p+1, a, s => ∑ i : Fin (p+2), (-1:ℝ)^i.val * hom p a (simplexFace s i)

lemma testIntegral_sub (h : Nice a) (w : Nice b) (s : Simplex p (HSpace n)) :
    testIntegral (a-b) s=testIntegral a s-testIntegral b s := by
  rw [testIntegral,Alex.theta_sub h w,integral_sub h.regular w.regular,LinearMap.sub_apply]
  rfl

lemma testIntegral_zero (a : Tuple (E n) 0) (s : Simplex 0 (HSpace n)) (h : IsSmoothSimplex s) :
    testIntegral a s=a (verts s) := by
  rw [testIntegral,integral_constant _ _ h]
  change ⟪a (fun _ => headPoint s) • vacuum _,vacuum _⟫=_
  rw [head_zero,real_inner_smul_left,vac_norm,mul_one]

lemma testIntegral_delta (h : Nice a) {s : Simplex (p+1) (HSpace n)} (hs : IsSmoothSimplex s) :
    testIntegral (delta a) s=∑ i : Fin (p+2), (-1:ℝ)^i.val * testIntegral a (simplexFace s i) := by
  rw [testIntegral,Alex.theta_delta h,integral_stokes h.regular hs]
  rfl

lemma hom_sub (ha : Nice a') (hb : Nice b') (s : Simplex p (HSpace n)) :
    hom p (a'-b') s=hom p a' s-hom p b' s := by
  induction p with
  | zero =>
    rw [hom,hom,hom]
    exact testIntegral_sub (ha.head _) (hb.head _) _
  | succ p ih =>
    rw [hom,hom,hom]
    rw [show atHead (a'-b') (headPoint s) =
        atHead a' (headPoint s)-atHead b' (headPoint s) from rfl,
      testIntegral_sub (ha.head _) (hb.head _),ih (ha.head _) (hb.head _),sub_sub_sub_comm]

lemma remainder_face (s : Simplex (p+1) (HSpace n)) (a : Tuple (E n) (p+1)) :
    remainder p (atHead a (headPoint s)) (simplexFace s 0) =
      ∑ i : Fin (p+1), (-1:ℝ)^i.val *
        (testIntegral (atHead a (headPoint s)) (simplexFace s i.succ) -
          hom p a (simplexFace s i.succ)) := by
  cases p with
  | zero => simp only [remainder,hom,head_face,sub_self,mul_zero,Finset.sum_const_zero]
  | succ p =>
    rw [remainder]
    apply Finset.sum_congr rfl
    intro i _
    rw [hom]
    rw [head_face,face_zero,sub_sub_cancel]

end
end RouteEight.Periods

/-! ## PeriodTangent -/

namespace RouteEight.Periods
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter MeasureTheory Metric
open OMA.S_wp_hodge_conjecture BertiniGeometry LocalCap
open VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior VerifiedStokes.W863SimplexSlice
open RouteEight.Fock RouteEight.Adjacent RouteEight.Forms RouteEight.Evaluation
open RouteEight.Germs RouteEight.Singular RouteEight.Models
variable {n d p q j k : ℕ} {X Y U : Set (HSpace n)}
  {s : Simplex p (HSpace n)} {η ξ : AmbientForm (HSpace n) p}

variable [LinearOrder (EuclIdx n)] {α β γ : Form (EuclIdx n)} {r : E n → E n}

omit [LinearOrder (EuclIdx n)] in
lemma extension_on (hs : IsSmoothSimplex s) (h : ∀ t, s t∈X)
    {x : Param p} (hx : x∈Domain p) : simplexExtension s x∈X := by
  have e : simplexExtension s (affine (bary x hx))=s (bary x hx) := by
    rw [simplexExtension,dif_pos hs]
    exact hs.choose_spec.2 _
  rw [affine_bary] at e
  rw [e]
  exact h _

omit [LinearOrder (EuclIdx n)] in
lemma derivative_fixed (R : Tube (points X) r) (hs : IsSmoothSimplex s) (h : ∀ t, s t∈X)
    {x : Param p} (hx : x∈interior (Domain p)) (v : Param p) :
    Der r (toEucl n (simplexExtension s x)) (toEucl n (Der (simplexExtension s) x v)) =
      toEucl n (Der (simplexExtension s) x v) := by
  let f := (toEucl n) ∘ simplexExtension s
  have z : r ∘ f =ᶠ[𝓝 x] f := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    exact R.fix (mem_image_of_mem _ (extension_on hs h (interior_subset hy)))
  have d := (toEucl n).hasFDerivAt.comp x (at_point (extension_sm s) x).hasFDerivAt
  have w := z.fderiv_eq (𝕜:=ℝ)
  have t := DFunLike.congr_fun (((at_point R.smooth _).hasFDerivAt.comp x d).fderiv.symm.trans
    (w.trans d.fderiv)) v
  exact t

lemma integral_project (R : Tube (points X) r) (hs : IsSmoothSimplex s) (h : ∀ t, s t∈X)
    (α : Form (EuclIdx n)) :
    integral p (project r α) (atom s)=integral p α (atom s) := by
  rw [integral_atom,integral_atom,integral_value,integral_value]
  apply congrArg Complex.re
  apply integral_congr_ae
  filter_upwards [inside_ae] with x hx
  have b := R.adjoint (mem_image_of_mem _ (extension_on hs h (interior_subset hx)))
  rw [integrand,integrand,inflate_val,inflate_val,project,←b,evalA_lift]
  simp only [derivative_fixed R hs h hx]

lemma integral_eq (hs : IsSmoothSimplex s) (h : ∀ t, s t∈X)
    (e : EqOn α β (points X)) :
    integral p α (atom s)=integral p β (atom s) := by
  rw [integral_atom,integral_atom,integral_value,integral_value]
  apply congrArg Complex.re
  apply integral_congr_ae
  filter_upwards [inside_ae] with x hx
  rw [integrand,integrand,inflate_val,inflate_val,
    e (mem_image_of_mem _ (extension_on hs h (interior_subset hx)))]

lemma integral_tangent (R : Tube (points X) r) (hs : IsSmoothSimplex s) (h : ∀ t, s t∈X)
    (e : EqOn (project r α) (project r β) (points X)) :
    integral p α (atom s)=integral p β (atom s) := by
  rw [←integral_project R hs h α,←integral_project R hs h β]
  exact integral_eq hs h e

lemma integral_dzero (R : Tube (points X) r) (hs : IsSmoothSimplex s) (h : ∀ t, s t∈X)
    (e : EqOn (diff r α) 0 (points X)) :
    integral p (Forms.d α) (atom s)=0 := by
  rw [←integral_project R hs h (Forms.d α)]
  exact (integral_eq hs h e).trans (integral_zero _)

end
end RouteEight.Periods

/-! ## PeriodBridge -/

namespace RouteEight.Periods
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter MeasureTheory Metric
open OMA.S_wp_hodge_conjecture BertiniGeometry LocalCap
open VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior VerifiedStokes.W863SimplexSlice
open RouteEight.Fock RouteEight.Adjacent RouteEight.Forms RouteEight.Evaluation
open RouteEight.Germs RouteEight.Singular RouteEight.Models
variable {n d p q j k : ℕ} {X Y U : Set (HSpace n)}
  {s : Simplex p (HSpace n)} {η ξ : AmbientForm (HSpace n) p}

variable [LinearOrder (EuclIdx n)] {α β γ : Form (EuclIdx n)} {r : E n → E n}

open Alex (Tuple Nice delta atHead theta)
variable {a b : Tuple (E n) p} {a' b' : Tuple (E n) (p+1)}

lemma hom_stokes (ha : Nice a') {s : Simplex (p+1) (HSpace n)} (hs : IsSmoothSimplex s) :
    hom (p+1) (delta a') s =
      testIntegral a' s - testIntegral (atHead a' (headPoint s)) (simplexFace s 0)
      + (∑ i : Fin (p+1), (-1:ℝ)^i.val *
        testIntegral (atHead a' (headPoint s)) (simplexFace s i.succ))
      - hom p a' (simplexFace s 0) +
      hom p (delta (atHead a' (headPoint s))) (simplexFace s 0) := by
  have t := ha.head (headPoint s)
  rw [hom,Alex.head_delta,testIntegral_sub ha t.delta,hom_sub ha t.delta,
      testIntegral_delta t hs,Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ,mul_neg_one,
    neg_mul,Finset.sum_neg_distrib]
  ring

lemma remainder_split (a : Tuple (E n) (p+1)) (s : Simplex (p+1) (HSpace n)) :
    remainder (p+1) a s = hom p a (simplexFace s 0) -
      (∑ i : Fin (p+1), (-1:ℝ)^i.val *
        testIntegral (atHead a (headPoint s)) (simplexFace s i.succ)) +
      remainder p (atHead a (headPoint s)) (simplexFace s 0) := by
  rw [remainder_face,remainder,Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ,mul_neg_one,
    neg_mul,Finset.sum_neg_distrib,mul_sub,Finset.sum_sub_distrib]
  ring

theorem bridge (ha : Nice a) (hs : IsSmoothSimplex s) :
    testIntegral a s - a (verts s) = hom p (delta a) s + remainder p a s := by
  induction p with
  | zero =>
    rw [testIntegral_zero _ _ hs,sub_self,remainder,add_zero,hom,testIntegral_zero _ _ hs]
    rw [Alex.atHead,Alex.delta,Fin.sum_univ_succ,Fin.sum_univ_one]
    have e : (Fin.cons (headPoint s) (verts s) : Fin 2 → E n) = fun _ => headPoint s := by
      rw [←head_zero]
      funext i
      cases i using Fin.cases <;> simp
    simp [e,Function.comp_def]
  | succ p ih =>
    have a1 := ih (ha.head (headPoint s)) (face_smooth hs 0)
    rw [show atHead a (headPoint s) (verts (simplexFace s 0))=a (verts s) by rw [Alex.atHead,cons_vertex]] at a1
    rw [hom_stokes ha hs,remainder_split]
    linarith only [a1]

lemma hom_near (x : E n) (h : Alex.Around x a' 0) :
    ∃ D ∈ 𝓝 x, ∀ s : Simplex p (HSpace n), IsSmoothSimplex s →
      (∀ t, toEucl n (s t) ∈ D) → hom p a' s=0 := by
  obtain ⟨D,t,w⟩ := h
  refine ⟨interior D,interior_mem_nhds.mpr t,?_⟩
  intro s hs sd
  have q (m) (b : Tuple (E n) (m+1)) (v : Simplex m (HSpace n))
      (z : ∀ l, (∀ i, l i ∈ D) → b l=0)
      (sv : IsSmoothSimplex v) (vd : ∀ t, toEucl n (v t)∈interior D) :
      hom m b v=0 := by
    induction m with
    | zero =>
      rw [hom,testIntegral_zero _ _ sv,Alex.atHead]
      apply z
      intro i
      cases i using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ] <;>
        exact interior_subset (vd _)
    | succ m ih =>
      have hb (l : Fin (m+2) → E n) (hl : ∀ i, l i∈D) :
          atHead b (headPoint v) l=0 := by
        apply z
        intro i
        cases i using Fin.cases with
        | zero => rw [Fin.cons_zero]; exact interior_subset (vd _)
        | succ i => rw [Fin.cons_succ]; exact hl _
      rw [hom,ih _ _ hb (face_smooth sv 0) (fun _ => vd _),sub_zero]
      rw [testIntegral]
      have eq : EqOn (theta _ (atHead b (headPoint v))) 0 (points ((toEucl n) ⁻¹' interior D)) := by
        rintro _ ⟨y,hy,rfl⟩
        have g : Alex.Around (toEucl n y) (atHead b (headPoint v)) 0 :=
          ⟨D,mem_interior_iff_mem_nhds.mp hy,hb⟩
        have k := (Alex.theta_near g).self_of_nhds
        rwa [Alex.theta_zero] at k
      rw [integral_eq sv (X:=(toEucl n) ⁻¹' interior D) vd eq,integral_zero]
  exact q p _ _ w hs sd

end
end RouteEight.Periods

/-! ## SingField -/

namespace RouteEight.Singular
noncomputable section
open scoped Classical ContDiff Topology
open Set Filter Metric LocalCap
open OMA.S_wp_hodge_conjecture
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open RouteEight.Duality RouteEight.Germs
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p q n : ℕ} {x : E} {X Y U : Set E}

variable {a b : R p E}
def Around (x : E) (a b : R p E) := ∃ U ∈ 𝓝 x, ∀ s, (∀ y, s y∈U) → a (atom s)=b (atom s)

omit [NormedSpace ℝ E] in
lemma Around.vanish (h : Around x a 0) : ∃ U ∈ 𝓝 x, Quiet U a :=
  let ⟨U,u,l⟩ := h
  ⟨U,u,Quiet.atomwise l⟩

omit [NormedSpace ℝ E] in
lemma Around.eventually (h : Around x a b) : ∀ᶠ y in 𝓝 x, Around y a b := by
  obtain ⟨U,u,z⟩ := h
  filter_upwards [eventually_eventually_nhds.mpr u] with y hy
  exact ⟨U,hy,z⟩

omit [NormedSpace ℝ E] in
lemma Around.step (h : Around x a b) : Around x (Singular.step a) (Singular.step b) := by
  obtain ⟨U,u,z⟩ := h
  exact ⟨U,u,fun s hs => sameOn z _ (On.atom 1 hs).bd⟩

def firstValue (s : Simplex p E) := s (_root_.stdSimplex.vertex 0)

def clip (f : E → ℝ) (a : R p E) : R p E :=
  summing fun s => f (firstValue s) * a (atom s)

def field (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℕ) : Germs.Field E where
  A := R p E
  group := inferInstance
  vanished x :=
    { carrier := {a | Around x a 0}
      zero_mem' := ⟨univ,univ_mem,fun _ _ => rfl⟩
      add_mem' := by
        rintro a b ⟨U,u,h⟩ ⟨V,v,k⟩
        refine ⟨U∩V,inter_mem u v,?_⟩
        intro w hw
        exact (congrArg₂ (·+·) (h w (fun i => (hw i).1)) (k w (fun i => (hw i).2))).trans (add_zero _)
      neg_mem' := by
        rintro a ⟨U,u,h⟩
        exact ⟨U,u,fun w hw => (congrArg Neg.neg (h w hw)).trans neg_zero⟩ }
  local_zero := fun h => Around.eventually h
  clip := fun {f} _ a => clip f a
  clip_zero := by
    intro x a f s h
    refine ⟨_,h,?_⟩
    intro w hw
    rw [clip,sum_atom,firstValue,hw _,Pi.zero_apply,zero_mul,LinearMap.zero_apply]
  clip_one := by
    intro x a f s h
    refine ⟨_,h,?_⟩
    intro w hw
    rw [LinearMap.sub_apply,clip,sum_atom,firstValue,hw _,Pi.one_apply,one_mul,sub_self,
      LinearMap.zero_apply]
  clip_germ := by
    rintro x a f s ⟨U,u,h⟩
    refine ⟨U,u,?_⟩
    intro w hw
    rw [clip,sum_atom,h w hw,LinearMap.zero_apply,mul_zero]

lemma near : (field E p).Near x a b ↔ Around x a b := by
  change Around x (a-b) 0 ↔ _
  simp only [Around,LinearMap.sub_apply,LinearMap.zero_apply,sub_eq_zero]

def coboundary (E : Type) [NormedAddCommGroup E] (p : ℕ) :
    R p E →+ R (p+1) E where
  toFun := step
  map_add' := fun _ _ => rfl
  map_zero' := rfl

end
end RouteEight.Singular

/-! ## SingGerm -/

namespace RouteEight.Singular
noncomputable section
open scoped Classical ContDiff Topology
open Set Filter Metric LocalCap
open OMA.S_wp_hodge_conjecture
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open RouteEight.Duality RouteEight.Germs
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p q n : ℕ} {x : E} {X Y U : Set E}

omit [NormedSpace ℝ E]

def NearClosed (X : Set E) (a : R p E) := ∀ x ∈ X, Around x (step a) 0
def NearExact (X : Set E) (a : R (p+1) E) := ∃ b : R p E, ∀ x ∈ X, Around x (step b) a

variable {a b c : R p E} {u v w : R (p+1) E}


lemma Around.flip (h : Around x a b) : Around x b a :=
  let ⟨U,u,e⟩ := h
  ⟨U,u,fun _ h => (e _ h).symm⟩

lemma Around.sub {z : R p E} (h : Around x a b) (k : Around x c z) :
    Around x (a-c) (b-z) := by
  obtain ⟨U,t,l⟩ := h
  obtain ⟨V,r,g⟩ := k
  exact ⟨U∩V,inter_mem t r,fun s hs =>
    congrArg₂ (·-·) (l s fun y => (hs y).1) (g s fun y => (hs y).2)⟩


lemma NearExact.zero (X : Set E) (p : ℕ) : NearExact X (0 : R (p+1) E) :=
  ⟨0,fun _ _ => ⟨univ,univ_mem,fun _ _ => rfl⟩⟩

lemma NearExact.of_eq (h : ∀ x∈X, Around x u v) : NearExact X (u-v) := by
  refine ⟨0,?_⟩
  intro x hx
  obtain ⟨U,t,e⟩ := h _ hx
  exact ⟨U,t,fun _ hs => (sub_eq_zero.mpr (e _ hs)).symm⟩

lemma NearExact.sub (h : NearExact X u) (k : NearExact X v) : NearExact X (u-v) :=
  let ⟨a,ha⟩ := h
  let ⟨b,hb⟩ := k
  ⟨a-b,fun _ hx => (ha _ hx).sub (hb _ hx)⟩

lemma NearExact.neg (h : NearExact X u) : NearExact X (-u) := by
  simpa only [zero_sub] using (NearExact.zero X p).sub h

lemma NearExact.add (h : NearExact X u) (k : NearExact X v) : NearExact X (u+v) := by
  simpa only [sub_neg_eq_add] using h.sub k.neg

lemma NearExact.join (h : NearExact X (u-v)) (k : NearExact X (v-w)) : NearExact X (u-w) := by
  simpa only [sub_add_sub_cancel] using h.add k

lemma NearExact.replace (h : NearExact X (u-v)) (k : NearExact X v) : NearExact X u := by
  simpa only [sub_add_cancel] using h.add k

lemma NearExact.shrink (h : NearExact X u) (s : Y ⊆ X) : NearExact Y u :=
  let ⟨a,k⟩ := h
  ⟨a,fun _ hx => k _ (s hx)⟩


end
end RouteEight.Singular

/-! ## SingExtend -/

namespace RouteEight.Singular
noncomputable section
open scoped Classical ContDiff Topology
open Set Filter Metric LocalCap
open OMA.S_wp_hodge_conjecture
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open RouteEight.Duality RouteEight.Germs
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p q n : ℕ} {x : E} {X Y U : Set E}

open SmallChainsProof.W863SupportClasses

lemma separate (r : ℝ) (h : ∀ f : ℝ →ₗ[ℚ] ℚ, f r=0) : r=0 := by
  by_contra e
  have m : r ∉ (⊥ : Submodule ℚ ℝ) := e
  obtain ⟨f,_,u⟩ := LinearMap.exists_extend_of_notMem (0 : (⊥ : Submodule ℚ ℝ) →ₗ[ℚ] ℚ) m 1
  exact zero_ne_one ((h f).symm.trans u)

omit [NormedSpace ℝ E]
variable {a b : R p E}

def window (a : R p E) := {D : Set E // IsOpen D ∧ Quiet D (step a)}
def region (a : R p E) := ⋃ D : window a, D.val

lemma NearClosed.region (h : NearClosed X a) : X ⊆ Singular.region a := by
  intro x hx
  obtain ⟨U,u,z⟩ := (h x hx).vanish
  obtain ⟨D,d,o,l⟩ := _root_.mem_nhds_iff.mp u
  exact mem_iUnion.mpr ⟨⟨D,o,z.shrink d⟩,l⟩

lemma region_open (a : R p E) : IsOpen (region a) := isOpen_iUnion fun D => D.property.1

lemma small_zero (a : R p E) {c : Chain p E} (m : c ∈ small p (fun D : window a => D.val))
    (b : Fills (region a) c) : a c=0 := by
  apply separate
  intro f
  exact small_fill_zero (X:=region a) (α:=f.comp a) (O:=fun D : window a => D.val)
    Subset.rfl (fun D => D.property.1) Subset.rfl
    (fun D c hc => (congrArg f (D.property.2 c (hc.mono inter_subset_right))).trans (map_zero _)) m b

theorem extend (a : R p E) :
    ∃ b, ClosedOn (region a) b ∧ ∀ x ∈ region a, Around x b a := by
  let S := small p (fun D : window a => D.val)
  let B := supportedChains (p+1) (region a)
  let M := S.prod B
  let F := (LinearMap.fst ℚ (Chain p E) (Chain (p+1) E)) +
    (boundary p).comp (LinearMap.snd ℚ _ _)
  let L := a.comp (LinearMap.fst ℚ (Chain p E) (Chain (p+1) E))
  have kernel (x) (hx : x ∈ M) (e : F x = 0) : L x = 0 := by
    change x.1 + boundary p x.2 = 0 at e
    have f : Fills (region a) x.1 :=
      ⟨-x.2,((On.mem _ _).mp hx.2).neg,by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left e).symm⟩
    exact small_zero a hx.1 f
  obtain ⟨b,t⟩ := factorReal M F L kernel
  refine ⟨b,?_,?_⟩
  · intro c hc
    have e := t (0,c) ⟨S.zero_mem,(On.mem _ _).mpr hc⟩
    change a 0 = b (0 + boundary p c) at e
    rw [map_zero,zero_add] at e
    exact e.symm
  intro x hx
  obtain ⟨U,ux⟩ := mem_iUnion.mp hx
  refine ⟨U.val,U.property.1.mem_nhds ux,?_⟩
  intro s hs
  have c : On U.val (atom s) := On.atom 1 hs
  have sc : atom s ∈ S := (mem_small _ _).mpr fun _ ht => ⟨U,c.support ht⟩
  have e := t (atom s,0) ⟨sc,B.zero_mem⟩
  change a (atom s) = b (atom s + boundary p 0) at e
  rw [map_zero,add_zero] at e
  exact e.symm

lemma ClosedOn.near {D : Set E} (h : ClosedOn D a) (o : IsOpen D) (s : X ⊆ D) :
    NearClosed X a :=
  fun _ hx => ⟨D,o.mem_nhds (s hx),fun _ hs => h _ (On.atom 1 hs)⟩

end
end RouteEight.Singular

/-! ## SingRetract -/

namespace RouteEight.Singular
noncomputable section
open scoped Classical ContDiff Topology
open Set Filter Metric LocalCap
open OMA.S_wp_hodge_conjecture
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open RouteEight.Duality RouteEight.Germs
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p q n : ℕ} {x : E} {X Y U : Set E}

structure Regular (X : Set E) : Prop where
  has_map : ∃ f : E → E, Continuous f ∧ (∀ x∈X, f x=x) ∧ (∀ x∈X, ∀ᶠ y in 𝓝 x, f y∈X)

lemma segment {f : E → E} (c : Continuous f) (e : ∀ x∈X, f x=x)
    (o : IsOpen U) (s : X ⊆ U) (x : E) (hx : x ∈ X) :
    ∀ᶠ y in 𝓝 x, ∀ r ∈ Icc (0:ℝ) 1, line f y r ∈ U := by
  obtain ⟨d,v,h⟩ := Metric.mem_nhds_iff.mp (o.mem_nhds (s hx))
  have a : ∀ᶠ y in 𝓝 x, f y∈ball x d :=
    c.continuousAt.preimage_mem_nhds (by rw [e x hx]; exact ball_mem_nhds _ v)
  filter_upwards [a,ball_mem_nhds x v] with y hy z
  intro r hr
  apply h
  rw [line,smul_sub,show y + (r • f y - r • y) = (1-r) • y + r • f y by
    rw [sub_smul,one_smul]; abel]
  exact convex_ball x d z hy (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel _ _)

theorem Regular.contract (t : Regular X) {a : R (p+1) E}
    (h : ClosedOn U a) (o : IsOpen U) (s : X ⊆ U) (w : Vanish X a) : NearExact X a := by
  obtain ⟨f,c,e,g⟩ := t.has_map
  let W := {y | f y∈X ∧ ∀ r ∈ Icc (0:ℝ) 1, line f y r∈U}
  have k : Vanish W a := by
    intro b hb z
    have y : On X (send f (p+1) b) := hb.send_to c.continuousOn (fun _ hx => hx.1)
    have u := h.fills (line_inside c z hb (fun _ hx => hx.2))
    have v := w _ y (send_closed (Closed.pos z) c.continuousOn hb).1
    rwa [map_sub,v,sub_zero] at u
  obtain ⟨b,l⟩ := actual k
  refine ⟨b,fun x hx => ⟨W,?_,fun _ hs => (l _ (On.atom 1 hs)).symm⟩⟩
  exact (g _ hx).and (segment c e o s _ hx)

omit [NormedSpace ℝ E]
lemma ClosedOn.sub {a b : R p E} (h : ClosedOn X a) (k : ClosedOn X b) : ClosedOn X (a-b) :=
  fun _ hx => sub_eq_zero.mpr ((h _ hx).trans (k _ hx).symm)


end
end RouteEight.Singular

/-! ## SingMove -/

namespace RouteEight.Singular
noncomputable section
open scoped Classical ContDiff Topology
open Set Filter Metric LocalCap
open OMA.S_wp_hodge_conjecture
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open RouteEight.Duality RouteEight.Germs
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p q n : ℕ} {x : E} {X Y U : Set E}

omit [NormedSpace ℝ E]
variable {a a' : R p E} {b b' : R q E}


lemma NearExact.left {c : R (p+1) E} (e : q+p=n) (h : NearExact X c) (k : NearClosed X b) :
    NearExact X (mult (show q+(p+1)=n+1 by omega) c b) := by
  obtain ⟨a,w⟩ := h
  refine ⟨mult e a b,?_⟩
  intro x hx
  obtain ⟨U,u,s⟩ := w x hx
  obtain ⟨V,v,t⟩ := k x hx
  refine ⟨U∩V,inter_mem u v,?_⟩
  intro f hf
  rw [step_mult,LinearMap.add_apply,LinearMap.smul_apply,mult_atom,mult_atom,mult_atom,
    s _ (fun _ => (hf _).1),t _ (fun _ => (hf _).2),LinearMap.zero_apply,mul_zero,smul_zero,add_zero]

lemma NearExact.right {c : R (q+1) E} (e : q+p=n) (h : NearClosed X a) (k : NearExact X c) :
    NearExact X (mult (show (q+1)+p=n+1 by omega) a c) := by
  obtain ⟨b,w⟩ := k
  refine ⟨(-1:ℝ)^p • mult e a b,?_⟩
  intro x hx
  obtain ⟨U,u,s⟩ := h x hx
  obtain ⟨V,v,t⟩ := w x hx
  refine ⟨U∩V,inter_mem u v,?_⟩
  intro f hf
  rw [show step ((-1:ℝ)^p • mult e a b)=(-1:ℝ)^p • step (mult e a b) from rfl,
    step_mult,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.smul_apply,mult_atom,
    mult_atom,mult_atom,s _ (fun _ => (hf _).1),t _ (fun _ => (hf _).2),
    LinearMap.zero_apply,zero_mul,zero_add,smul_smul,← mul_pow,neg_mul_neg,one_mul,
    one_pow,one_smul]

lemma mult_sub_left (e : q+p=n) (a a' : R p E) (b : R q E) :
    mult e (a-a') b=mult e a b - mult e a' b := by
  apply same
  intro f
  rw [mult_atom,LinearMap.sub_apply,sub_mul,LinearMap.sub_apply,mult_atom,mult_atom]

lemma mult_sub_right (e : q+p=n) (a : R p E) (b b' : R q E) :
    mult e a (b-b')=mult e a b - mult e a b' := by
  apply same
  intro f
  rw [mult_atom,LinearMap.sub_apply,mul_sub,LinearMap.sub_apply,mult_atom,mult_atom]

lemma NearExact.product {a a' : R (p+1) E} {b b' : R (q+1) E}
    (e : (q+1)+(p+1)=n+1) (h : NearExact X (a-a')) (u : NearClosed X a')
    (k : NearExact X (b-b')) (v : NearClosed X b) :
    NearExact X (mult e a b - mult e a' b') := by
  have x := h.left (show (q+1)+p=n by omega) v
  have y := k.right (show q+(p+1)=n by omega) u
  rw [mult_sub_left] at x
  rw [mult_sub_right] at y
  exact x.join y

end
end RouteEight.Singular

/-! ## SingLive -/

namespace RouteEight.Singular
noncomputable section
open scoped Classical ContDiff Topology
open Set Filter Metric LocalCap
open OMA.S_wp_hodge_conjecture
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open RouteEight.Duality RouteEight.Germs
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p q n : ℕ} {x : E} {X Y U : Set E}

section
omit [NormedSpace ℝ E]
variable {a d : R p E} {b l : R q E}

def Live (X : Set E) (a : R p E) := ∃ U : Set E, IsOpen U ∧ X ⊆ U ∧ ClosedOn U a
def Agrees (X : Set E) (a b : R p E) := ∀ c, On X c → a c=b c

lemma atom_in {f : Simplex p E} (h : ∀ t, f t∈X) : On X (atom f) := On.atom 1 h

lemma ClosedOn.mult (e : q+p=n) (h : ClosedOn X a) (k : ClosedOn X b) :
    ClosedOn X (Singular.mult e a b) := by
  apply Quiet.atomwise
  intro s hs
  rw [step_mult,LinearMap.add_apply,LinearMap.smul_apply,mult_atom,mult_atom,
    h _ (atom_in (fun _ => hs _)),k _ (atom_in (fun _ => hs _)),zero_mul,
    mul_zero,smul_zero,zero_add]


lemma Live.mult (e : q+p=n) (h : Live X a) (k : Live X b) : Live X (Singular.mult e a b) := by
  obtain ⟨U,u,s,r⟩ := h
  obtain ⟨V,v,t,w⟩ := k
  exact ⟨U∩V,u.inter v,subset_inter s t,(r.shrink inter_subset_left).mult e (w.shrink inter_subset_right)⟩

lemma Live.shrink (h : Live X a) (s : Y ⊆ X) : Live Y a :=
  let ⟨U,u,t,k⟩ := h
  ⟨U,u,s.trans t,k⟩

lemma Live.closed (h : Live X a) : ClosedOn X a :=
  let ⟨_,_,t,k⟩ := h
  k.shrink t

lemma Live.near (h : Live X a) : NearClosed X a :=
  let ⟨_,u,t,k⟩ := h
  k.near u t

lemma Agrees.mult (e : q+p=n) (h : Agrees X a d) (k : Agrees X b l) :
    Agrees X (Singular.mult e a b) (Singular.mult e d l) := by
  apply sameOn
  intro f hf
  rw [mult_atom,mult_atom,h _ (atom_in (fun _ => hf _)),k _ (atom_in (fun _ => hf _))]

lemma Agrees.refl (X : Set E) (a : R p E) : Agrees X a a := fun _ _ => rfl


lemma NearClosed.realize {a : R (p+1) E} (h : NearClosed X a) :
    ∃ b : R (p+1) E, Live X b ∧ NearExact X (a-b) := by
  obtain ⟨b,k,u⟩ := extend a
  exact ⟨b,⟨_,region_open _,h.region,k⟩,NearExact.of_eq fun _ hx => (u _ (h.region hx)).flip⟩

end
variable {a : R p E}
lemma Live.exact {a : R (p+1) E} (h : Live X a) (r : Regular X) (z : Vanish X a) :
    NearExact X a :=
  let ⟨_,u,t,k⟩ := h
  r.contract k u t z

omit [NormedSpace ℝ E] in
lemma Regular.prolong (r : Regular X) (h : ClosedOn X a) :
    ∃ b : R p E, Live X b ∧ Agrees X b a := by
  obtain ⟨f,c,e,g⟩ := r.has_map
  refine ⟨a.comp (send f p),⟨interior (f ⁻¹' X),isOpen_interior,
    fun x hx => mem_interior_iff_mem_nhds.mpr (g x hx),?_⟩,?_⟩
  · intro b hb
    rw [step_apply,LinearMap.comp_apply,← send_bd c.continuousOn hb]
    exact h _ (hb.send_to c.continuousOn (fun _ hw => show _ ∈ f ⁻¹' X from interior_subset hw))
  intro b hb
  rw [LinearMap.comp_apply,send_eq c.continuousOn continuous_id.continuousOn
    (show EqOn f id X from fun x hx => e _ hx) hb,send_identity]

end
end RouteEight.Singular

/-! ## JointSurj -/

namespace RouteEight.Bertini
noncomputable section
open scoped Classical ContDiff Topology
open Set Filter Module Metric
open OMA.S_wp_hodge_conjecture
open RouteEight.TaylorRead

open RouteEight.Nets RouteEight.Morse LocalCap
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open scoped unitInterval
variable {n d j k : ℕ} {X Y U V A B : Set (HSpace n)}
  {c : Chain j (HSpace n)} {b : Chain (j+1) (HSpace n)} {δ : ℝ}

def moved (X Y : Set (HSpace n)) {j : ℕ} (c : Chain j (HSpace n)) :=
  ∃ a, On Y a ∧ IsCycle a ∧ Fills X (c-a)


lemma fill_cycle {a : Chain j (HSpace n)} (zc : IsCycle c)
    (f : Fills X (c-a)) : IsCycle a := by
  obtain ⟨b,_,e⟩ := f
  exact WordPrism.moved_cycle zc e


lemma send_fixed {R : HSpace n → HSpace n} (h : Continuous R)
    (fix : ∀ x ∈ X, R x = x) (hc : On X c) : send R j c = c := by
  apply WordPrism.agree (send R j) LinearMap.id c
  intro s hs
  rw [send_one,LinearMap.id_apply]
  congr 1
  apply ContinuousMap.ext
  intro y
  rw [send_eval h.continuousOn (hc s hs),fix _ (hc s hs y)]

lemma thick_tube (sm : SmoothProj n d X) :
    ∃ (R : C(HSpace n,HSpace n)) (δ : ℝ), 0 < δ ∧
      (∀ x ∈ X, R x = x) ∧ MapsTo R (thickening δ X) X := by
  obtain ⟨R,δ,hδ,_,fix,tube⟩ := smooth_tube sm
  refine ⟨R,δ,hδ,fix,?_⟩
  intro x hx
  obtain ⟨y,hy,e⟩ := mem_thickening_iff.mp hx
  exact tube y hy e

theorem tube_move (sm : SmoothProj n d X) (sy : SmoothProj n k Y) (sub : Y ⊆ X) :
    ∃ U V, IsOpen U ∧ IsOpen V ∧ X ⊆ U ∧ Y ⊆ V ∧ ∀ c : Chain j (HSpace n), On X c →
      moved U V c → moved X Y c := by
  obtain ⟨R,δ,pδ,fix,rx⟩ := thick_tube sm
  obtain ⟨P,ε,pε,fy,py⟩ := thick_tube sy
  let V := thickening ε Y ∩ {x | dist x (P x) < δ}
  have op : IsOpen V := isOpen_thickening.inter
    (isOpen_lt (continuous_id.dist P.continuous) continuous_const)
  have yv : Y ⊆ V := by
    intro x hx
    exact ⟨self_subset_thickening pε _ hx,show dist x (P x) < δ by rw [fy x hx,dist_self]; exact pδ⟩
  refine ⟨_,V,isOpen_thickening,op,self_subset_thickening pδ X,yv,?_⟩
  rintro c hc ⟨a,ha,za,e⟩
  have p : MapsTo P V Y := fun _ h => py h.1
  have h := ha.send_to P.continuous.continuousOn p
  have g : Fills (thickening δ X) (a - send P j a) := by
    apply line_inside P.continuous za ha
    intro x hx r hr
    apply mem_thickening_iff.mpr
    refine ⟨P x,sub (p hx),?_⟩
    have eq : line P x r - P x = (1-r) • (x-P x) := by
      unfold line
      module
    have pos : 0 ≤ 1-r := sub_nonneg.mpr hr.2
    rw [dist_eq_norm,eq,norm_smul,Real.norm_of_nonneg pos]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hr.1)).trans_lt
      (by rw [← dist_eq_norm]; exact hx.2)
  have u : Fills (thickening δ X) (c - send P j a) := by
    simpa only [sub_add_sub_cancel] using e.add g
  have v := u.send_to R.continuous.continuousOn rx
  rw [map_sub,send_fixed R.continuous fix hc,send_fixed R.continuous fix (h.mono sub)] at v
  exact ⟨_,h,fill_cycle za g,v⟩


end
end RouteEight.Bertini

/-! ## DualSmooth -/

namespace RouteEight.Duality
noncomputable section
open scoped Classical Topology
open Set Filter Metric
open OMA.S_wp_hodge_conjecture
open CapChain (on_eq boundary_atom cap_boundary linear_in cap_in)
open RouteEight.Helpers (smooth_plus smooth_precompose)
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open LocalCap

open RouteEight.Bertini
open scoped ContDiff
variable {n d p j k : ℕ} {X Y D : Set (HSpace n)} {c : Chain j (HSpace n)}
    {R : C(HSpace n,HSpace n)} {δ : ℝ}

open SmallChainsProof.W863AffineWords SmallChainsProof.W863WordRealization

lemma smooth_evaluate {s : Simplex j (HSpace n)} (hs : IsSmoothSimplex s)
    (v : Fin (p+1) → BarySimplex j) : IsSmoothSimplex (evaluate s v) := by
  obtain ⟨g,hg,e⟩ := hs
  let a := fun i => (v i).val
  let h := fun u : Param p => fun i : Fin j => bary a u i.succ
  have diff (r : ℕ) : ContDiff ℝ r h := contDiff_pi.mpr fun i =>
    (contDiff_apply ℝ ℝ i.succ).comp (bary_smooth _ _)
  refine ⟨g ∘ h,fun r => (hg r).comp (diff r),fun u => ?_⟩
  simp only [Function.comp_apply,h,bary_apply]
  exact e (mix v u)

lemma smooth_lift (hc : IsSmoothChain c) (T : (Fin (p+1) → BarySimplex j) →₀ ℚ) :
    IsSmoothChain (SmallChainsProof.W863WordRealization.lift j p T c) := by
  refine WordPrism.carry _ c IsSmoothSimplex ?_
  intro s hs
  rw [lift_single,one_smul]
  refine WordPrism.carry _ T IsSmoothSimplex ?_
  intro v _
  rw [realize_single]
  exact WordPrism.on_single _ _ (smooth_evaluate (hc _ hs) v) _

lemma smooth_iterate (hc : IsSmoothChain c) (k : ℕ) :
    IsSmoothChain ((subdivision j)^[k] c) := by
  induction k with
  | zero => exact hc
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact smooth_lift ih _

lemma smooth_steps (xc : On X c) (hc : IsSmoothChain c) (zc : IsCycle c) (k : ℕ) :
    ∃ b, On X b ∧ IsSmoothChain b ∧ boundary j b = c - (subdivision j)^[k] c := by
  induction k with
  | zero => exact ⟨0,On.zero _,fun _ h => (h rfl).elim,by simp⟩
  | succ k ih =>
    obtain ⟨b,hb,sb,eb⟩ := ih
    let u := (subdivision j)^[k] c
    refine ⟨b+correction j u,hb.add (correction_inside _ (iterate_inside k c xc)),
      smooth_plus sb (smooth_lift (smooth_iterate hc k) _),?_⟩
    rw [map_add,eb,boundary_correction_cycle _ (iterate_cycle k c zc),
      Function.iterate_succ_apply',sub_add_sub_cancel]


end
end RouteEight.Duality

/-! ## PeriodSmall -/

namespace RouteEight.Periods
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter MeasureTheory Metric
open OMA.S_wp_hodge_conjecture BertiniGeometry LocalCap
open VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior VerifiedStokes.W863SimplexSlice
open RouteEight.Fock RouteEight.Adjacent RouteEight.Forms RouteEight.Evaluation
open RouteEight.Germs RouteEight.Singular RouteEight.Models
variable {n d p q j k : ℕ} {X Y U : Set (HSpace n)}
  {s : Simplex p (HSpace n)} {η ξ : AmbientForm (HSpace n) p}

open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
variable {A B C : R p (HSpace n)} {A' B' C' : R (p+1) (HSpace n)}

def SmoothClosed (X : Set (HSpace n)) (A : R p (HSpace n)) : Prop :=
  ∀ c, On X c → IsSmoothChain c → A (boundary p c)=0

def SmoothVanish (X : Set (HSpace n)) (A : R p (HSpace n)) : Prop :=
  ∀ c, On X c → IsSmoothChain c → IsCycle c → A c=0

lemma SmoothClosed.sub (h : SmoothClosed X A) (k : SmoothClosed X B) :
    SmoothClosed X (A-B) := fun c g s => sub_eq_zero.mpr ((h c g s).trans (k c g s).symm)

lemma smooth_of_closed (h : ClosedOn X A) : SmoothClosed X A := fun c g _ => h c g


lemma SmoothClosed.vanish (h : SmoothClosed X A') (b : R p (HSpace n))
    (v : ∀ x ∈ X, ∃ U ∈ 𝓝 x, ∀ s : Simplex (p+1) (HSpace n), IsSmoothSimplex s →
      (∀ t, s t ∈ U) → A' (atom s)=step b (atom s)) : SmoothVanish X A' := by
  intro c hc sc zc
  let O := fun D : {D : Set (HSpace n) // IsOpen D ∧
    ∀ s : Simplex (p+1) (HSpace n), IsSmoothSimplex s →
      (∀ t, s t ∈ D) → A' (atom s)=step b (atom s)} => D.val
  have cover (x) (hx : x∈X) : ∃ i, x ∈ O i := by
    obtain ⟨U,t,l⟩ := v x hx
    exact ⟨⟨interior U,isOpen_interior,fun s hs su => l s hs fun y => interior_subset (su y)⟩,
      mem_interior_iff_mem_nhds.mpr t⟩
  obtain ⟨m,k⟩ := eventually_subordinate c O (fun D => D.property.1)
    (fun _ hs y => cover _ (hc.support hs y))
  obtain ⟨w,hw,sw,e⟩ := Duality.smooth_steps hc sc zc m
  have t := h w hw sw
  rw [e,map_sub,sub_eq_zero] at t
  rw [t]
  have z : boundary p ((subdivision (p+1))^[m] c)=0 := iterate_cycle m c zc
  apply Eq.trans _ (show step b ((subdivision (p+1))^[m] c)=0 by rw [step_apply,z,map_zero])
  apply WordPrism.agree
  intro f hf
  obtain ⟨D,r⟩ := (mem_small O _).mp (k m le_rfl) _ (Finsupp.mem_support_iff.mpr hf)
  exact D.property.2 _ (Duality.smooth_iterate sc m _ hf) r

variable [LinearOrder (EuclIdx n)] {α β γ : Form (EuclIdx n)} {r : E n → E n}

lemma integral_closed (R : Tube (points X) r) (a : Smooth α) (e : EqOn (diff r α) 0 (points X)) :
    SmoothClosed X (integral p α) := by
  intro c hc sc
  apply WordPrism.agree (step (integral p α)) 0
  intro s hs
  change step (integral p α) (atom s) = 0
  rw [step_atom,←integral_stokes a (sc _ hs),integral_dzero R (sc _ hs) (hc _ hs) e]

lemma integral_derivative (a : Smooth α) {c : Chain (p+1) (HSpace n)}
    (sc : IsSmoothChain c) (zc : IsCycle c) :
    integral (p+1) (Forms.d α) c=0 := by
  apply Eq.trans _ (show step (integral p α) c=0 by rw [step_apply,show boundary p c=0 from zc,map_zero])
  apply WordPrism.agree
  intro s hs
  exact (integral_stokes a (sc _ hs)).trans (step_atom _ _).symm

end
end RouteEight.Periods

/-! ## FormFrame -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

variable {X : Set (V I)} {r : V I → V I} {j : V I → End I} {m : ℕ}
    {F : ℝ × V I → V I} {f g : V I → V I}
    (k : Kahler X r j m) (μ : Volume X r) (s : Smooth F)

variable {G : ℝ × V I → V I} {P : MatrixField I} {x : V I}
    (t : Tube X r) (h : Smooth G)

def frame (r f : V I → V I) (x : V I) : A I →L[ℝ] A I :=
  (lift (Der r x)).comp (cov f x)

def errorField (r : V I → V I) (j : V I → End I) (m : ℕ)
    (f g : V I → V I) (x : V I) : A I →L[ℝ] A I :=
  let T := frame r g (f x)
  jac j m f x • (T.adjoint.comp T) - ContinuousLinearMap.id ℝ _


include t in
lemma frame_turn (a : Smooth f) (b : Smooth g) (p : InverseOn X f g) (hx : x∈X)
    (w : Test X r) : frame r g (f x) (turn r f w x) = w.val (f x) := by
  have le : g (f x)=x := (p.left _ hx).self_of_nhds
  refine Eq.trans (congrArg (frame r g (f x)) (congrArg (turn r f w) le.symm)) ?_
  change turn r g (turn r f w) (f x)=_
  have hy := p.forth hx
  rw [turn_comp t t b p.back a hy,turn_on_id (f:=f ∘ g) (p.right _ hy)]
  exact test_tangent w _ hy

include k in
lemma error_zero (a : f =ᶠ[𝓝 x] id) (b : g =ᶠ[𝓝 x] id) (hx : x∈X)
    (w : A I) (hw : lift (Der r x) w=w) : errorField r j m f g x w=0 := by
  have df : Der g x = ContinuousLinearMap.id ℝ _ := b.fderiv_eq.trans fderiv_id
  have e : frame r g (f x)=lift (Der r x) := by
    rw [a.self_of_nhds,id_eq,frame,cov,df,ContinuousLinearMap.adjoint_id]
    exact ContinuousLinearMap.ext (fun z => congrArg (lift (Der r x)) (lift_id z))
  simp only [errorField,e,jac_zero k hx a,one_smul,sub_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,lift_adj,k.toTube.adjoint hx,hw,sub_self]

end
end RouteEight.Forms

/-! ## AdjBalance -/

namespace RouteEight.Adjacent
noncomputable section
open scoped Classical Topology RealInnerProductSpace
open Filter Set
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H]
variable {W : Type} [AddCommGroup W] [Module ℝ W] {q : W → W → ℝ} (a : Room W H q)

lemma balanced_bound {A : H →L[ℝ] H} {x y : H} (h : ⟪y+A y,y⟫=⟪x,x⟫) (b : ‖A‖ ≤ 1/2) :
    ‖y‖ ≤ 2 * ‖x‖ := by
  rw [inner_add_left,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  have g := real_inner_le_norm (-A y) y
  rw [inner_neg_left,norm_neg] at g
  have p := g.trans (mul_le_mul_of_nonneg_right ((A.le_opNorm y).trans
    (mul_le_mul_of_nonneg_right b (norm_nonneg _))) (norm_nonneg _))
  apply nonneg_le_nonneg_of_sq_le_sq (mul_nonneg zero_le_two (norm_nonneg _))
  nlinarith only [p,h,sq_nonneg ‖x‖]

lemma balanced_extend (A : H →L[ℝ] H) (T : W →ₗ[ℝ] H)
    (b : ‖A‖ ≤ 1/2) (h : ∀ u v, ⟪T u + A (T u),T v⟫=⟪a.embed u,a.embed v⟫)
    [CompleteSpace H] :
    ∃ F : H →L[ℝ] H, ∀ u, F (a.embed u)=T u :=
  a.extension T 2 (fun u => balanced_bound (h u u) b)

lemma balanced_on (A F : H →L[ℝ] H)
    (p : ∀ u v, ⟪F (a.embed u)+A (F (a.embed u)),F (a.embed v)⟫=⟪a.embed u,a.embed v⟫) :
    ∀ x y, ⟪F x+A (F x),F y⟫=⟪x,y⟫ := by
  refine a.dense.induction_on₂ (p:=fun x y => ⟪F x+A (F x),F y⟫=⟪x,y⟫) ?_ p
  exact isClosed_eq (((F.continuous.comp continuous_fst).add
    (A.continuous.comp (F.continuous.comp continuous_fst))).inner
      (F.continuous.comp continuous_snd)) (continuous_fst.inner continuous_snd)


end
end RouteEight.Adjacent

/-! ## FormBalance -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Set (V I)} {r : V I → V I} {j : V I → End I} {m : ℕ} {μ : Volume X r}
    (a : Room (Test X r) H (gram μ)) (t : Tube X r) (k : Kahler X r j m)
    (u v : Test X r)

variable {f g : V I → V I}
    (s : Smooth f) (w : Smooth g) (p : InverseOn X f g)

include k s w p in
lemma error_point {x : V I} (hx : x∈X) :
    let T := fun z : Test X r => turn r f z x
    ⟪T u + lift (Der r x) (errorField r j m f g x (T u)), T v⟫ =
      jac j m f x * ⟪u.val (f x),v.val (f x)⟫ := by
  have tv : lift (Der r x) (turn r f v x)=turn r f v x := project_idem k.toTube hx _
  dsimp only
  rw [inner_add_left,project_pair k.toTube hx,tv]
  simp only [errorField,sub_apply,smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,inner_sub_left,real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left,frame_turn k.toTube s w p hx]
  abel

variable [CompleteSpace H]

include w p in
lemma test_balance (b : Smooth (errorField r j m f g)) (c : changeOfVar μ j m f) :
    let T := fun z : Test X r => a.embed (turnTest k.toTube s z)
    ⟪T u + matrix a k.toTube b (T u), T v⟫ = ⟪a.embed u,a.embed v⟫ := by
  dsimp only
  rw [matrix_test,← map_add,a.pair,a.pair,gram,gram,dot,dot]
  let α := turnTest k.toTube s u + multiply k.toTube b (turnTest k.toTube s u)
  let β := turnTest k.toTube s v
  let z := fun x => ⟪u.val x,v.val x⟫
  have sz : Smooth z := (test_smooth u).inner ℝ (test_smooth v)
  have hj : Smooth (jac j m f) :=
    ((smooth_pull s (k.vol_smooth m)).inner ℝ (k.vol_smooth m)).div_const _
  refine Eq.trans (μ.toMean.equal ?_ ?_ ?_) (c z sz)
  · exact ((test_smooth α).continuous.inner (test_smooth β).continuous).continuousOn
  · exact (hj.continuous.mul (sz.continuous.comp s.continuous)).continuousOn
  intro x hx
  exact error_point k u v s w p hx

lemma matrix_vanish (b : Smooth (errorField r j m f g))
    (i : ∀ x∈X, f =ᶠ[𝓝 x] id) (l : ∀ x∈X, g =ᶠ[𝓝 x] id) :
    matrix a k.toTube b=0 := by
  apply a.op_eq
  intro z
  rw [matrix_test,zero_apply,← map_zero a.embed]
  apply section_eq
  intro x hx
  change lift (Der r x) (errorField r j m f g x (z.val x))=0
  rw [error_zero k (i _ hx) (l _ hx) hx _ (test_tangent z _ hx),map_zero]


end
end RouteEight.Forms

/-! ## FormPhase -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Set (V I)} {r : V I → V I} {j : V I → End I} {m : ℕ} {μ : Volume X r}
    (a : Room (Test X r) H (gram μ)) (t : Tube X r) (k : Kahler X r j m)
    (u v : Test X r)

structure Motion (X : Set (V I)) where
  go : ℝ × V I → V I
  back : ℝ × V I → V I
  smooth : Smooth go
  reverse : Smooth back
  start : ∀ x∈X, slice go 0 =ᶠ[𝓝 x] id
  inverse : ∀ᶠ b in 𝓝 (0:ℝ), InverseOn X (slice go b) (slice back b)


variable {f : V I → V I} (s : Smooth f) (M : Motion X)

def Represents (T : H →L[ℝ] H) : Prop :=
  ∀ w : Test X r, T (a.embed w)=a.embed (turnTest t s w)

def transfer : H →L[ℝ] H := if h : ∃ T, Represents a t s T then h.choose else 0

lemma represents_transfer (h : ∃ T, Represents a t s T) : Represents a t s (transfer a t s) := by
  rw [transfer,dif_pos h]
  exact h.choose_spec


variable [CompleteSpace H]


end
end RouteEight.Forms

/-! ## FormTransport -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Set (V I)} {r : V I → V I} {j : V I → End I} {m : ℕ} {μ : Volume X r}
    (a : Room (Test X r) H (gram μ)) (t : Tube X r) (k : Kahler X r j m)
    (u v : Test X r)

variable [CompleteSpace H] (M : Motion X)

variable {f g : V I → V I} {U V' : H →L[ℝ] H} {b : Smooth f} {c : Smooth g}

omit [CompleteSpace H] in
lemma Represents.maps_exact (s : Represents a t b U) (p : MapsTo f X X)
    {x : H} (hx : x∈exactPart (exact_test a t)) : U x∈exactPart (exact_test a t) := by
  refine exact_lift U ?_ hx
  intro z
  have z' : U (exact_test a t z)=exact_test a t (turnTest t b z) := by
    rw [exact_test,exact_test,s]
    apply section_eq
    exact fun _ hx => (turn_chain t t b p (test_smooth z) hx).symm
  rw [z']
  exact exact_mem _ _

omit [CompleteSpace H] in
lemma Represents.reciprocal (s : Represents a t b U) (w : Represents a t c V')
    (p : InverseOn X f g) : U.comp V'=ContinuousLinearMap.id ℝ H := by
  apply a.op_eq
  intro z
  rw [ContinuousLinearMap.comp_apply,w z,s,ContinuousLinearMap.id_apply]
  apply section_eq
  intro x hx
  exact (turn_comp t t b p.forth c hx z).trans
    ((turn_on_id (f:=g ∘ f) (p.left _ hx) _).trans (test_tangent z _ hx))


end
end RouteEight.Forms

/-! ## FormPair -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

variable {X : Set (V I)} {r : V I → V I} {j : V I → End I} {m : ℕ}
  {α β γ : Form I} (k : Kahler X r j m) (μ : Volume X r)

def trace (μ : Volume X r) (j : V I → End I) (m : ℕ) (α : Form I) :=
  dot μ.toMean α (vol j m)

include k
lemma trace_eq (a : Smooth α) (b : Smooth β) (h : EqOn (project r α) (project r β) X) :
    trace μ j m α = trace μ j m β := by
  apply μ.toMean.equal
  · exact (a.continuous.inner (k.vol_smooth m).continuous).continuousOn
  · exact (b.continuous.inner (k.vol_smooth m).continuous).continuousOn
  intro x hx
  change ⟪α x,vol j m x⟫=⟪β x,vol j m x⟫
  rw [← k.vol_tangent m x hx,← project_pair k.toTube hx,← project_pair k.toTube hx]
  exact congrArg (fun y => ⟪y,vol j m x⟫) (h hx)

lemma trace_cup (a : Smooth α) (b : Smooth β) (c : EqOn (diff r β) 0 X) :
    trace μ j m (cup (diff r α) β)=0 := by
  refine (trace_eq k μ (smooth_cup (diff_smooth k.toTube a) b)
    (smooth_d (smooth_cup a b)) ?_).trans (k.stokes μ (smooth_cup a b))
  intro x hx
  rw [d_cup a b,project_cup]
  change wedge (project r (diff r α) x) (project r β x) =
    lift (Der r x) (wedge (d α x) (β x) + wedge (alt α x) (d β x))
  rw [map_add,lift_wedge,lift_wedge,show lift (Der r x) (d β x)=0 from c hx,
    map_zero,add_zero,show project r (diff r α) x=diff r α x from diff_tangent k.toTube α _ hx]
  rfl

def dualTest (b : Smooth β) : Test X r :=
  let P := fun x => (Fock.right (β x)).adjoint (vol j m x)
  have s : Smooth P := (smooth_adj ((Fock.right (I:=I)).contDiff.comp b)).clm_apply (k.vol_smooth m)
  ⟨project r P,project_smooth k.toTube s,projected k.toTube _⟩

lemma dual_pair (u : Test X r) (b : Smooth β) :
    gram μ u (dualTest k b)=trace μ j m (cup u β) := by
  apply μ.toMean.equal
  · exact ((test_smooth u).continuous.inner (test_smooth _).continuous).continuousOn
  · exact ((smooth_cup (test_smooth u) b).continuous.inner (k.vol_smooth m).continuous).continuousOn
  intro x hx
  change ⟪u.val x,lift (Der r x) ((Fock.right (β x)).adjoint (vol j m x))⟫=_
  rw [← project_pair k.toTube hx,test_tangent u _ hx,
     ContinuousLinearMap.adjoint_inner_right]
  rfl


end
end RouteEight.Forms

/-! ## AlexTrace -/

namespace RouteEight.Germs
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter Metric RouteEight.Fock RouteEight.Forms
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
open RouteEight.Adjacent
namespace Alex
variable {X Y : Set (V I)} {r s : V I → V I} {j l : V I → End I} {m q n : ℕ}
  {α β γ Ω : Form I} (k : Kahler X r j m) (μ : Volume X r)


lemma pull_closed (t : Tube X r) (a : Smooth α) (h : EqOn (diff r α) 0 X) (x : V I) (hx : x∈X) :
    d (pull r α) =ᶠ[𝓝 x] 0 := by
  rw [d_pull t.smooth a]
  filter_upwards [eventually_eventually_nhds.mpr (t.near _ hx)] with z near
  have hz := near.self_of_nhds
  have sub : (Der r (r z)).comp (Der r z)=Der r z := by
    have same : r ∘ r =ᶠ[𝓝 z] r := by
      filter_upwards [near] with w hw
      exact t.fix hw.1
    exact (fderiv_comp z (at_point t.smooth _) (at_point t.smooth _)).symm.trans
      (same.fderiv_eq (𝕜:=ℝ))
  have e' := congrArg ContinuousLinearMap.adjoint sub
  rw [ContinuousLinearMap.adjoint_comp,t.adjoint hz.1] at e'
  have u := congrArg (lift (Der r z).adjoint) (h hz.1)
  rwa [diff,project,lift_comp,e',Pi.zero_apply,map_zero] at u

lemma closed_diff (h : EqOn (d α) 0 X) : EqOn (diff r α) 0 X := by
  intro x hx
  rw [diff,project,h hx,Pi.zero_apply,map_zero]

lemma trace_sub : trace μ j m (α-β) = trace μ j m α - trace μ j m β := by
  unfold trace RouteEight.Forms.dot
  rw [← map_sub]
  congr 1
  funext x
  exact inner_sub_left _ _ _

include k

lemma vol_closed (b : ℕ) : EqOn (diff r (vol j b)) 0 X := by
  intro x hx
  simp only [diff_contract k.toTube hx,k.vol_flat hx,map_zero,Finset.sum_const_zero,Pi.zero_apply]

lemma trace_vol (b : Smooth β) (v : EqOn β (vol j m) X) : trace μ j m β=mass2 m m := by
  refine Eq.trans ?_ (μ.toMean.constant _)
  apply μ.toMean.equal
  · exact (b.continuous.inner (k.vol_smooth m).continuous).continuousOn
  · exact continuousOn_const
  intro x hx
  change ⟪β x,vol j m x⟫=_
  rw [v hx,k.vol_energy hx]

lemma trace_of_exact (a : Smooth α) (b : Smooth β) (u : EqOn α (d β) X) :
    trace μ j m α=0 := by
  refine (trace_eq k μ a (smooth_d b) ?_).trans (k.stokes μ b)
  intro x hx
  exact congrArg (lift (Der r x)) (u hx)

end Alex

end
end RouteEight.Germs

/-! ## AlexCoordinates -/

namespace RouteEight.Germs
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter Metric RouteEight.Fock RouteEight.Forms
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]

namespace Alex
variable {p q : ℕ}

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
  {a b : Tuple F p} {c : Tuple F q} {X Y : Set E}

def reindex (g : E → F) (a : Tuple F p) : Tuple E p :=
  fun w => a (g ∘ w)

lemma Nice.reindex {g : E → F} (h : Nice a) (s : Smooth g) : Nice (Alex.reindex g a) := by
  induction h with
  | leaf l => exact leaf (l.comp s)
  | push l _ k => exact push (l.comp s) k
  | add _ _ h k => exact h.add k

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma Around.reindex {g : E → F} {x : E} (h : Around (g x) a b) (s : Continuous g) :
    Around x (Alex.reindex g a) (Alex.reindex g b) := by
  obtain ⟨U,u,l⟩ := h
  exact ⟨g ⁻¹' U,s.continuousAt.preimage_mem_nhds u,fun _ hw => l _ hw⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma Closed.reindex {g : E → F} {Z : Set F} (h : Closed Z a) (s : Continuous g)
    (t : MapsTo g X Z) : Closed X (Alex.reindex g a) :=
  fun _ hx => (h _ (t hx)).reindex s

lemma Exact.reindex {a : Tuple F (p+1)} {g : E → F} {Z : Set F} (h : Exact Z a)
    (s : Smooth g) (t : MapsTo g X Z) : Exact X (Alex.reindex g a) := by
  obtain ⟨b,l,v⟩ := h
  exact ⟨_,l.reindex s,fun _ hx => (v _ (t hx)).reindex s.continuous⟩

variable (e : E ≃L[ℝ] F)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
lemma reindex_aw (g : E → F) (d : q+p=n) :
    reindex g (aw d a c)=aw d (reindex g a) (reindex g c) := rfl

lemma reindex_cancel : reindex e.symm (reindex e a)=a := by
  funext w
  exact congrArg _ (funext fun i => e.apply_symm_apply (w i))

end Alex

end
end RouteEight.Germs

/-! ## SingResolve -/

namespace RouteEight.Singular
noncomputable section
open scoped Classical ContDiff Topology
open Set Filter Metric LocalCap
open OMA.S_wp_hodge_conjecture
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open RouteEight.Duality RouteEight.Germs
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p q n : ℕ} {x : E} {X Y U : Set E}

omit [NormedSpace ℝ E] in
lemma constant_step (c : ℝ) : step (summing (fun _ : Simplex 0 E => c))=0 := by
  apply same
  intro s
  rw [step_atom,Fin.sum_univ_two]
  simp [sum_atom]

lemma local_const {a : R 0 E} (h : Around x (step a) 0) :
    ∃ c : ℝ, Around x a (summing (fun _ => c)) := by
  obtain ⟨U,u,k⟩ := h.vanish
  obtain ⟨r,v,t⟩ := Metric.mem_nhds_iff.mp u
  refine ⟨a (point 0 x),ball x r,ball_mem_nhds _ v,?_⟩
  intro s hs
  rw [sum_atom]
  have z : Closed (atom s - point 0 x) := by
    refine ⟨trivial,fun _ => ?_⟩
    rw [map_sub,point_wt,atom,wt_one,sub_self]
  have b := fill_convex (convex_ball x r) ⟨x,mem_ball_self v⟩
    ((On.atom 1 hs).sub (point_on (mem_ball_self v) 0)) z
  have eq := ClosedOn.fills (a:=a) (k.shrink t) b
  rwa [map_sub,sub_eq_zero] at eq

lemma local_primitive {a : R (p+1) E} (h : Around x (step a) 0) :
    ∃ b : R p E, Around x (step b) a := by
  obtain ⟨U,u,k⟩ := h.vanish
  obtain ⟨r,v,t⟩ := Metric.mem_nhds_iff.mp u
  have e : Vanish (ball x r) a := by
    intro c hc zc
    exact ClosedOn.fills (k.shrink t) (fill_convex (convex_ball x r)
      ⟨x,mem_ball_self v⟩ hc (Closed.pos zc))
  obtain ⟨b,hb⟩ := actual e
  exact ⟨b,ball x r,ball_mem_nhds _ v,fun s hs => (hb _ (On.atom 1 hs)).symm⟩

def resol (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Resolution E where
  term := field E
  d := coboundary E
  local_d := fun h => near.mpr (near.mp h).step
  square := fun _ a => square a
  base c := summing (fun _ => c)
  base_zero := same fun _ => sum_atom _ _
  base_closed := constant_step
  base_faithful := by
    intro x c h
    obtain ⟨U,u,e⟩ := near.mp h
    have g := e (ContinuousMap.const _ x) (fun _ => mem_of_mem_nhds u)
    rw [sum_atom] at g
    exact g
  base_local := by
    intro y a h
    obtain ⟨c,k⟩ := local_const (near.mp h)
    exact ⟨c,near.mpr k⟩
  exact_local := by
    intro n y a h
    obtain ⟨b,k⟩ := local_primitive (near.mp h)
    exact ⟨b,near.mpr k⟩

end
end RouteEight.Singular

/-! ## SingCompare -/

namespace RouteEight.Singular
noncomputable section
open scoped Classical ContDiff Topology
open Set Filter Metric LocalCap
open OMA.S_wp_hodge_conjecture
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open RouteEight.Duality RouteEight.Germs
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p q n : ℕ} {x : E} {X Y U : Set E}

omit [NormedSpace ℝ E] in
lemma read_add (a b : Alex.Tuple E p) : read (a+b)=read a+read b := by
  apply same
  intro s
  rw [LinearMap.add_apply,read_atom,read_atom,read_atom]
  rfl


omit [NormedSpace ℝ E] in
lemma read_zero : read (0 : Alex.Tuple E p)=0 :=
  same fun _ => read_atom _ _

omit [NormedSpace ℝ E] in
lemma read_near {a b : Alex.Tuple E p} (h : Alex.Around x a b) : Around x (read a) (read b) := by
  obtain ⟨U,u,h⟩ := h
  refine ⟨U,u,?_⟩
  intro s hs
  rw [read_atom,read_atom]
  exact h _ (fun _ => hs _)

def comparison (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Compare (Alex.resol E) (resol E) where
  map _ :=
    { toFun := fun a => read a.val
      map_add' := fun _ _ => read_add _ _
      map_zero' := read_zero }
  unit := fun _ => rfl
  local_map := fun h => near.mpr (read_near (Alex.near.mp h))
  chain := fun _ _ => read_step _

omit [NormedSpace ℝ E] in
lemma read_closed {a : Alex.Tuple E p} (h : Alex.Closed X a) : NearClosed X (read a) := by
  intro x hx
  have g := read_near (h x hx)
  rwa [read_step,read_zero] at g

variable [FiniteDimensional ℝ E]

lemma represent {b : R (p+1) E} (k : IsCompact X) (h : NearClosed X b) :
    ∃ a : Alex.Tuple E (p+1), Alex.Nice a ∧ Alex.Closed X a ∧ NearExact X (read a-b) := by
  have c : (resol E).Cycle (p+1) X b := fun _ hx => near.mpr (h _ hx)
  obtain ⟨a,ha,v,hv⟩ := (comparison E).lift k c
  exact ⟨a.val,a.2,fun _ hx => Alex.near.mp (ha _ hx),v,fun _ hx => near.mp (hv _ hx)⟩

lemma reflect {a : Alex.Tuple E (p+1)} (k : IsCompact X) (u : Alex.Nice a)
    (h : Alex.Closed X a) (e : NearExact X (read a)) : Alex.Exact X a := by
  let z : ↥(Alex.space E (p+1)) := ⟨a,u⟩
  have c : (Alex.resol E).Cycle (p+1) X z := fun _ hx => Alex.near.mpr (h _ hx)
  obtain ⟨b,l⟩ := e
  obtain ⟨t,w⟩ := (comparison E).inject k c ⟨b,fun _ hx => near.mpr (l _ hx)⟩
  exact ⟨t.val,t.2,fun _ hx => Alex.near.mp (w _ hx)⟩

end
end RouteEight.Singular

/-! ## PeriodCompare -/

namespace RouteEight.Periods
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter MeasureTheory Metric
open OMA.S_wp_hodge_conjecture BertiniGeometry LocalCap
open VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior VerifiedStokes.W863SimplexSlice
open RouteEight.Fock RouteEight.Adjacent RouteEight.Forms RouteEight.Evaluation
open RouteEight.Germs RouteEight.Singular RouteEight.Models
variable {n d p q j k : ℕ} {X Y U : Set (HSpace n)}
  {s : Simplex p (HSpace n)} {η ξ : AmbientForm (HSpace n) p}

variable [LinearOrder (EuclIdx n)] {α β γ : Form (EuclIdx n)} {r : E n → E n}

open Alex (Tuple Nice delta atHead theta)
variable {a b : Tuple (E n) p} {a' b' : Tuple (E n) (p+1)}

open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
variable {A B C : R p (HSpace n)} {A' B' C' : R (p+1) (HSpace n)}

def vertexRead (a : Tuple (E n) p) : R p (HSpace n) :=
  Singular.read (Alex.reindex (toEucl n) a)

omit [LinearOrder (EuclIdx n)] in
lemma vertexRead_atom (a : Tuple (E n) p) (s : Simplex p (HSpace n)) :
    vertexRead a (atom s) = a (verts s) := read_atom _ _

omit [LinearOrder (EuclIdx n)] in
lemma vertexRead_near (h : Alex.Closed (points X) a) : NearClosed X (vertexRead a) :=
  read_closed (h.reindex (toEucl n).continuous (fun _ hx => mem_image_of_mem _ hx))

theorem theta_compares (T : Tube (points X) r)
    (ha : Nice a') (ca : Alex.Closed (points X) a')
    (l : Live X A') (e : NearExact X (vertexRead a'-A')) :
    SmoothVanish X (integral (p+1) (theta _ a') - A') := by
  obtain ⟨b,eb⟩ := e
  apply ((integral_closed T ha.regular (Alex.closed_diff (ca.theta_closed ha))).sub
    (smooth_of_closed l.closed)).vanish (summing (hom p a') + b)
  intro x hx
  obtain ⟨U,u,w⟩ := hom_near _ (ca _ (mem_image_of_mem _ hx))
  obtain ⟨V,v,f⟩ := eb _ hx
  refine ⟨((toEucl n) ⁻¹' U) ∩ V,inter_mem ((toEucl n).continuous.continuousAt u) v,?_⟩
  intro s hs t
  have y := bridge ha hs
  rw [w s hs (fun z => (t z).1),zero_add] at y
  have z : step (summing (hom p a')) (atom s)=remainder (p+1) a' s := by
    rw [step_atom,remainder]
    simp only [sum_atom]
  have d := f s (fun z => (t z).2)
  rw [LinearMap.sub_apply,vertexRead_atom] at d
  rw [LinearMap.sub_apply,show step (summing (hom p a') + b) =
    step (summing (hom p a')) + step b from rfl, LinearMap.add_apply,z,d,←y,testIntegral]
  ring

end
end RouteEight.Periods

/-! ## FormTranslation -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

variable {X : Set (V I)} {r : V I → V I} {x : V I} (t : Tube X r)

omit [LinearOrder I]

def shiftTube (r : V I → V I) (z : V I × V I) :=
  z.2 + (r (z.2+z.1) - r z.2)

omit [Fintype I] in
lemma shiftTube_zero (y) : shiftTube r (0,y)=y := by simp [shiftTube]

include t in
lemma shiftTube_smooth : Smooth (shiftTube r) :=
  contDiff_snd.add ((t.smooth.comp (contDiff_snd.add
    contDiff_fst)).sub (t.smooth.comp contDiff_snd))

include t
lemma shiftTube_near (hx : x∈X) :
    ∀ᶠ z in 𝓝 ((0,x) : V I × V I), shiftTube r z ∈ X ↔ z.2∈X := by
  let g := fun z : V I × V I => z.2+z.1
  let a := fun z : V I × V I => r (g z) - r z.2
  have cg : Continuous g := continuous_snd.add continuous_fst
  have ca : Continuous a := (t.smooth.continuous.comp cg).sub
    (t.smooth.continuous.comp continuous_snd)
  have gg : Tendsto g (𝓝 (0,x)) (𝓝 x) := by
    simpa only [show g (0,x)=x by simp [g]] using (cg.tendsto (0,x))
  have ag : Tendsto (fun z => (a z,z.2)) (𝓝 (0,x)) (𝓝 (0,x)) := by
    simpa only [show a (0,x)=0 by simp [a,g]] using ((ca.prodMk continuous_snd).tendsto (0,x))
  filter_upwards [ag.eventually (tube_chord t hx),gg.eventually (t.near _ hx)] with z hz gz
  have h : r z.2+a z∈X := by rw [show r z.2+a z=r (g z) by unfold a; abel]; exact gz.1
  exact ⟨fun e => hz e h, fun e => by change z.2+a z∈X; rwa [t.fix e] at h⟩


lemma shiftTube_inverse :
    ∃ G : V I × V I → V I, Smooth G ∧ ∀ᶠ b in 𝓝 (0:V I),
      InverseOn X (slice (shiftTube r) b) (slice G b) := by
  obtain ⟨G,s,h⟩ := inverse_family t.compact t.nonempty (shiftTube_smooth t) (shiftTube_zero)
  let F := shiftTube r
  let P := fun z : V I × V I =>
    F z∈X ∧ G z∈X ∧ (fun w => G (z.1,F (z.1,w))) =ᶠ[𝓝 z.2] id ∧
    (fun w => F (z.1,G (z.1,w))) =ᶠ[𝓝 z.2] id
  have good (x) (hx : x∈X) : ∀ᶠ z in 𝓝 ((0,x) : V I × V I), z.2∈X → P z := by
    have init : G (0,x)=x := by
      have init := (h x hx).self_of_nhds.1
      rw [shiftTube_zero] at init
      exact init
    have tg : Tendsto (fun z => (z.1,G z)) (𝓝 ((0,x) : V I × V I)) (𝓝 (0,x)) := by
      simpa only [init] using ((continuous_fst.prodMk s.continuous).tendsto (0,x))
    filter_upwards [shiftTube_near t hx,tg.eventually (shiftTube_near t hx),
      eventually_eventually_nhds.mpr (h x hx)] with z d g e
    intro hz
    have w := (((continuous_const (y:=z.1)).prodMk (continuous_id (X:=V I))).tendsto z.2).eventually e
    exact ⟨d.mpr hz,g.mp (e.self_of_nhds.2.symm ▸ hz),w.mono (fun _ hw => hw.1),
      w.mono (fun _ hw => hw.2)⟩
  refine ⟨G,s,?_⟩
  filter_upwards [uniform_at (P:=fun z : V I × V I => z.2∈X → P z) t.compact good] with b hb
  exact ⟨fun y hy => (hb y hy hy).1,fun y hy => (hb y hy hy).2.1,
    fun y hy => (hb y hy hy).2.2.1,fun y hy => (hb y hy hy).2.2.2⟩

lemma shiftTube_point (hx : x ∈ X) (b : V I) : shiftTube r (b,x)=r (x+b) := by
  rw [shiftTube,t.fix hx]
  abel

omit t
structure Translation (X : Set (V I)) where
  go : V I × V I → V I
  back : V I × V I → V I
  smooth : Smooth go
  reverse : Smooth back
  start : ∀ x∈X, slice go 0 =ᶠ[𝓝 x] id
  inverse : ∀ᶠ b in 𝓝 (0:V I), InverseOn X (slice go b) (slice back b)

lemma Translation.end_start (M : Translation X) (x) (hx : x∈X) :
    slice M.back 0 =ᶠ[𝓝 x] id := by
  filter_upwards [M.start x hx,M.inverse.self_of_nhds.left x hx] with z h e
  exact (congrArg (slice M.back 0) h.symm).trans e

def Translation.flip (M : Translation X) : Translation X :=
  ⟨M.back,M.go,M.reverse,M.smooth,M.end_start,M.inverse.mono (fun _ p => p.flip)⟩

def translate : Translation X :=
  ⟨shiftTube r,(shiftTube_inverse t).choose,shiftTube_smooth t,(shiftTube_inverse t).choose_spec.1,
    fun _ _ => Eventually.of_forall shiftTube_zero,(shiftTube_inverse t).choose_spec.2⟩

end
end RouteEight.Forms

/-! ## KernelObserve -/

namespace RouteEight.Kernel
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter MeasureTheory Metric RouteEight.Fock RouteEight.Adjacent RouteEight.Forms
variable {I : Type} [Fintype I]

section
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω]
    {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B]

def biBound (A B D : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup D] [NormedSpace ℝ D]
    (T : A →ₗ[ℝ] B →ₗ[ℝ] D) (h : ∀ x y, ‖T x y‖ ≤ 1 * ‖x‖ * ‖y‖) :
    A →L[ℝ] B →L[ℝ] D := T.mkContinuous₂ 1 h

def slide (Ω E B : Type) [TopologicalSpace Ω] [CompactSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup B] [NormedSpace ℝ B] :
    C(Ω,E →L[ℝ] B) →L[ℝ] (E →L[ℝ] C(Ω,B)) := by
  let T : C(Ω,E →L[ℝ] B) →ₗ[ℝ] E →ₗ[ℝ] C(Ω,B) :=
    LinearMap.mk₂ ℝ (fun (f : C(Ω,E →L[ℝ] B)) (v : E) =>
      (⟨fun x => f x v, f.continuous.clm_apply continuous_const⟩ : C(Ω,B)))
      (fun f g v => rfl) (fun c f v => rfl)
      (fun f v w => ContinuousMap.ext fun x => (f x).map_add _ _)
      (fun c f v => ContinuousMap.ext fun x => (f x).map_smul _ _)
  have h (f : C(Ω,E →L[ℝ] B)) (v : E) : ‖T f v‖ ≤ 1 * ‖f‖ * ‖v‖ := by
    rw [one_mul]
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    exact ((f x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x)
      (norm_nonneg _))
  exact biBound C(Ω,E →L[ℝ] B) E C(Ω,B) T h

lemma slide_apply (f : C(Ω,E →L[ℝ] B)) (v : E) (x : Ω) :
    slide Ω E B f v x = f x v := rfl
end

section
variable {E B W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : E × W → B} {P : Set W} [CompactSpace P]

def observe (P : Set W) (s : Continuous F) (b : E) : C(P,B) :=
  ⟨fun x => F (b,x.1),s.comp (continuous_const.prodMk continuous_subtype_val)⟩

def grad (F : E × W → B) (z : E × W) :=
  (Der F z).comp (ContinuousLinearMap.inl ℝ E W)

lemma grad_sm (s : Smooth F) : Smooth (grad F) :=
  (der_smooth s).clm_comp contDiff_const

lemma grad_at (s : Smooth F) (a : E) (x : W) :
    HasFDerivAt (fun b => F (b,x)) (grad F (a,x)) a :=
  (at_point s (a,x)).hasFDerivAt.comp a
    ((hasFDerivAt_id a).prodMk (hasFDerivAt_const (𝕜:=ℝ) x a))

lemma observe_der (s : Smooth F) (a : E) :
    HasFDerivAt (observe P s.continuous)
      (slide P E B (observe P (grad_sm s).continuous a)) a := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε p
  have h : ∀ᶠ b in 𝓝 a, ∀ x∈P, ‖grad F (b,x)-grad F (a,x)‖ < ε := by
    let g := fun z : E × W => ‖grad F z-grad F (a,z.2)‖
    have t := (grad_sm s).continuous
    have c : Continuous g := (t.sub (t.comp (continuous_const.prodMk continuous_snd))).norm
    apply uniform_at (P:=fun z => g z < ε) (isCompact_iff_compactSpace.mpr inferInstance)
    intro x _
    exact (c.tendsto (a,x)).eventually (gt_mem_nhds (by simpa [g] using p : g (a,x)<ε))
  obtain ⟨δ,d,e⟩ := eventually_nhds_iff_ball.mp h
  filter_upwards [ball_mem_nhds 0 d] with v hv
  refine (ContinuousMap.norm_le _ (by positivity)).mpr ?_
  intro x
  have w : a+v ∈ ball a δ := by simpa [mem_ball] using hv
  have i := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun b _ => (grad_at s b x.1).hasFDerivWithinAt)
    (fun b hb => (e b hb _ x.2).le) (convex_ball a δ) (mem_ball_self d) w
  rw [add_sub_cancel_left] at i
  exact i

lemma observe_sm (s : Smooth F) : Smooth (observe P s.continuous) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing B with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x => (observe_der s x).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (observe_der s x).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ (observe P s.continuous) =
      (slide P E B) ∘ (observe P (grad_sm s).continuous) from
      funext fun x => (observe_der s x).fderiv]
    exact (slide P E B).contDiff.comp (ih (grad_sm s))

end

end
end RouteEight.Kernel

/-! ## KernelCharge -/

namespace RouteEight.Kernel
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter MeasureTheory Metric RouteEight.Fock RouteEight.Adjacent RouteEight.Forms
variable {I : Type} [Fintype I]

section
variable {E W B D : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup D] [NormedSpace ℝ D]

structure Charge (P : Set W) (B D : Type)
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup D] [NormedSpace ℝ D] where
  val : ∀ {u : W → B}, Smooth u → D
  add : ∀ {u v : W → B} (s : Smooth u) (t : Smooth v), val (s.add t) = val s + val t
  mul : ∀ {u : W → B} (s : Smooth u) (a : ℝ),
    val ((contDiff_const (c:=a)).smul s) = a • val s
  bound : ∀ {u : W → B} (s : Smooth u) {c : ℝ}, 0 ≤ c → (∀ x∈P, ‖u x‖ ≤ c) → ‖val s‖ ≤ c

variable {P : Set W} (T : Charge P B D) {F : E × W → B}

def Charge.run (s : Smooth F) (a : E) := T.val (smooth_slice s a)

lemma Charge.eq {f g : W → B} {s : Smooth f} {t : Smooth g} (e : ∀ x, f x=g x) :
    T.val s=T.val t := by
  obtain rfl : f=g := funext e
  rfl

lemma Charge.sub {f g : W → B} (s : Smooth f) (t : Smooth g) :
    T.val (s.sub t) = T.val s - T.val t := by
  rw [T.eq (t:=s.add ((contDiff_const (c:=(-1:ℝ))).smul t))
    (fun x => by simp [sub_eq_add_neg]),T.add s ((contDiff_const (c:=(-1:ℝ))).smul t),
      T.mul t (-1),neg_one_smul,sub_eq_add_neg]

def Charge.extend (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Charge P (E →L[ℝ] B) (E →L[ℝ] D) where
  val := fun {u} s =>
    LinearMap.toContinuousLinearMap (𝕜:=ℝ)
      { toFun := fun v => T.val (s.clm_apply (contDiff_const (c:=v)))
        map_add' := fun v w => (T.eq (t:=(s.clm_apply (contDiff_const (c:=v))).add
            (s.clm_apply (contDiff_const (c:=w)))) (fun x => (u x).map_add _ _)).trans
          (T.add _ _)
        map_smul' := fun c v => (T.eq (t:=(contDiff_const (c:=c)).smul
            (s.clm_apply (contDiff_const (c:=v)))) (fun x => (u x).map_smul _ _)).trans
          (T.mul _ _) }
  add := fun _ _ => ContinuousLinearMap.ext fun _ => T.add _ _
  mul := fun _ _ => ContinuousLinearMap.ext fun _ => T.mul _ _
  bound := by
    intro u s c p h
    refine ContinuousLinearMap.opNorm_le_bound _ p (fun v => ?_)
    exact T.bound (s.clm_apply (contDiff_const (c:=v))) (mul_nonneg p (norm_nonneg _))
      fun x hx => ((u x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (h x hx) (norm_nonneg _))

include T in
lemma Charge.der (k : IsCompact P) (s : Smooth F) (a : E) :
    HasFDerivAt (T.run s) ((T.extend E).run (grad_sm s) a) a := by
  let _ : CompactSpace P := isCompact_iff_compactSpace.mp k
  have h := (observe_der (P:=P) s a)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff] at h ⊢
  intro ε p
  filter_upwards [h p] with v hv
  let u := (smooth_slice s (a+v)).sub (smooth_slice s a)
  let w := (smooth_slice (grad_sm s) a).clm_apply (contDiff_const (c:=v))
  have e := T.bound (u.sub w) (mul_nonneg p.le (norm_nonneg v)) (fun x hx =>
    ((ContinuousMap.norm_coe_le_norm _ (⟨x,hx⟩ : P)).trans hv))
  rw [T.sub u w, T.sub (smooth_slice s (a+v)) (smooth_slice s a)] at e
  exact e

lemma Charge.smooth (k : IsCompact P) (s : Smooth F) : Smooth (T.run s) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing B D with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x => (T.der k s x).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (T.der k s x).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ (T.run s) = (T.extend E).run (grad_sm s) from
      funext fun x => (T.der k s x).fderiv]
    exact ih (T.extend E) (grad_sm s)
end

end
end RouteEight.Kernel

/-! ## FormCharges -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

open RouteEight.Kernel
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Set (V I)} {r : V I → V I} {j : V I → End I} {m : ℕ} {μ : Volume X r}
    (a : Room (Test X r) H (gram μ)) (t : Tube X r) (k : Kahler X r j m)
    (u v : Test X r)


def put {w : Form I} (s : Smooth w) : Test X r :=
  ⟨project r w,project_smooth t s,projected t w⟩

def sectionCharge : Charge X (A I) H where
  val := fun s => a.embed (put t s)
  add := by
    intro f g s z
    rw [← map_add]
    apply congrArg a.embed
    apply Subtype.ext
    funext x
    exact map_add (lift (Der r x)) _ _
  mul := by
    intro f s c
    rw [← map_smul]
    apply congrArg a.embed
    apply Subtype.ext
    funext x
    exact map_smul (lift (Der r x)) _ _
  bound := by
    intro w s c p h
    exact section_bound a _ p fun x hx => (proj_bound t hx _).trans (h _ hx)

variable [CompleteSpace H]

def matrixCharge : Charge X (A I →L[ℝ] A I) (H →L[ℝ] H) where
  val := fun s => matrix a t s
  add := by
    intro f g s z
    apply a.op_eq
    intro w
    rw [add_apply,matrix_test,matrix_test,matrix_test,←map_add]
    apply congrArg a.embed
    apply Subtype.ext
    funext x
    exact map_add (lift (Der r x)) _ _
  mul := by
    intro f s c
    apply a.op_eq
    intro w
    rw [smul_apply,matrix_test,matrix_test,←map_smul]
    apply congrArg a.embed
    apply Subtype.ext
    funext x
    exact map_smul (lift (Der r x)) _ _
  bound := fun s _ h => matrix_bound a t s h

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [CompleteSpace H] in
lemma section_param {F : E × V I → A I} (s : Smooth F) :
    Smooth (fun b => a.embed (put t (smooth_slice s b))) :=
  (sectionCharge a t).smooth t.compact s

lemma matrix_param {F : E × V I → A I →L[ℝ] A I} (s : Smooth F) :
    Smooth (fun b => matrix a t (smooth_slice s b)) :=
  (matrixCharge a t).smooth t.compact s

end
end RouteEight.Forms

/-! ## FormSlide -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

open RouteEight.Kernel
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Set (V I)} {r : V I → V I} {j : V I → End I} {m : ℕ} {μ : Volume X r}
    (a : Room (Test X r) H (gram μ)) (t : Tube X r) (k : Kahler X r j m)
    (u v : Test X r)


open Metric
variable {F G : V I × V I → V I} (s : Smooth F) (z : Smooth G)

include s in
lemma slide_pull {α : Form I} (h : Smooth α) :
    Smooth (fun w : V I × V I => pull (slice F w.1) α w.2) :=
  (smooth_lift (smooth_adj (smooth_jac s))).clm_apply (h.comp s)

include s k in
lemma slide_jac : Smooth (fun w : V I × V I => jac j m (slice F w.1) w.2) :=
  ((slide_pull s (k.vol_smooth m)).inner ℝ
    ((k.vol_smooth m).comp contDiff_snd)).div_const _

include s t in
lemma slide_frame : Smooth (fun w : V I × V I => frame r (slice F w.1) w.2) :=
  ((smooth_lift (der_smooth t.smooth)).comp contDiff_snd).clm_comp
    (smooth_lift (smooth_adj (smooth_jac s)))

include s t z in
lemma slide_back : Smooth (fun w : V I × V I => frame r (slice G w.1) (F w)) :=
  by
  have a := slide_frame t z
  have b := smooth_family s
  have c := a.comp b
  exact c

include s k z in
lemma slide_error :
    Smooth (fun w : V I × V I => errorField r j m (slice F w.1) (slice G w.1) w.2) := by
  have st := slide_back k.toTube s z
  let R : (A I →L[ℝ] A I) →L[ℝ] A I →L[ℝ] A I :=
    ContinuousLinearMap.adjoint.toContinuousLinearMap
  have q := (slide_jac k s).smul ((R.contDiff.comp st).clm_comp st)
  exact q.sub (contDiff_const (c:=ContinuousLinearMap.id ℝ (A I)))

include s in
omit [LinearOrder I] in
lemma radial_slice (b : V I) :
    Smooth (fun w : ℝ × V I => F (w.1 • b,w.2)) :=
  s.comp ((contDiff_fst.smul contDiff_const).prodMk contDiff_snd)

variable (M : Translation X)

include k in
lemma Translation.change (μ : Volume X r) :
    ∀ᶠ b in 𝓝 (0:V I), changeOfVar μ j m (slice M.go b) := by
  have maps := M.inverse.mono fun _ h => h.forth
  obtain ⟨δ,pδ,d⟩ := eventually_nhds_iff_ball.mp (eventually_eventually_nhds.mpr maps)
  filter_upwards [ball_mem_nhds (0:V I) pδ] with b hb
  apply change_of_mass k
  intro α hα pα
  let L := fun w : ℝ × V I => M.go (w.1 • b,w.2)
  have l : Smooth L := radial_slice M.smooth b
  have ins (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : ∀ᶠ c in 𝓝 u, MapsTo (slice L c) X X := by
    have v : u • b ∈ ball (0:V I) δ := by
      rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hu.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans_lt
        (by simpa only [mem_ball,dist_zero_right] using hb)
    exact ((continuous_id.smul continuous_const).tendsto u).eventually (d _ v)
  have w := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (mass_deriv k μ l hα u (top_variation k l (ins u hu) hα pα)).hasDerivWithinAt)
    (C:=0) (fun _ _ => (norm_zero (E:=ℝ)).le) (convex_Icc (0:ℝ) 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rw [zero_mul,norm_le_zero_iff,sub_eq_zero] at w
  have e (u : ℝ) : slice L u=slice M.go (u • b) := rfl
  rw [e,e,one_smul,zero_smul] at w
  refine w.trans (μ.toMean.equal ?_ ?_ ?_)
  · exact ((smooth_pull (smooth_slice M.smooth 0) hα).continuous.inner
      (k.vol_smooth m).continuous).continuousOn
  · exact (hα.continuous.inner (k.vol_smooth m).continuous).continuousOn
  intro x hx
  exact congrArg (fun v => ⟪v,vol j m x⟫) (pull_on_id (M.start _ hx) α)

end
end RouteEight.Forms

/-! ## FormSupport -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

variable {X : Set (V I)} {r : V I → V I} {j : V I → End I} {m : ℕ}
    (k : Kahler X r j m) (μ : Volume X r)
def visible (μ : Volume X r) (x : V I) : Prop :=
  ∀ f : V I → ℝ, Smooth f → (∀ y∈X, 0 ≤ f y) → μ.val f=0 → f x=0

omit [LinearOrder I] in
lemma not_visible (x : V I) (hx : x∈X) (u : ¬visible μ x) :
    ∃ f : V I → ℝ, Smooth f ∧ (∀ y∈X, 0 ≤ f y) ∧ μ.val f=0 ∧ 0<f x := by
  unfold visible at u
  push Not at u
  obtain ⟨f,s,p,e,n⟩ := u
  exact ⟨f,s,p,e,lt_of_le_of_ne (p _ hx) (Ne.symm n)⟩

omit [LinearOrder I] in
lemma visible_closed : IsClosed {x : X | visible μ x.1} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨f,s,p,e,n⟩ := not_visible μ _ x.2 hx
  have c := s.continuous.comp (continuous_subtype_val (p:=fun y => y∈X))
  filter_upwards [(c.tendsto x).eventually (lt_mem_nhds n)] with y hy
  intro h
  exact (ne_of_gt hy) (h f s p e)

omit [LinearOrder I] in
lemma visible_some (t : Tube X r) : {x : X | visible μ x.1}.Nonempty := by
  by_contra no
  have n (x : X) : ¬visible μ x.1 := fun p => no ⟨x,p⟩
  choose f s p e a using fun x : X => not_visible μ _ x.2 (n x)
  let W := fun x : X => {y | 0<f x y}
  have o (x) : IsOpen (W x) := isOpen_lt continuous_const (s x).continuous
  have c : X ⊆ ⋃ x, W x := fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,a _⟩
  obtain ⟨S,d⟩ := t.compact.elim_finite_subcover W o c
  let F := ∑ x∈S, f x
  have h : Continuous F := by
    rw [show F=(fun y => ∑ x∈S, f x y) from funext fun _ => Finset.sum_apply _ _ _]
    exact continuous_finsetSum _ (fun i _ => (s i).continuous)
  have b (y) (hy : y∈X) : 0<F y := by
    obtain ⟨i,hi,m⟩ := mem_iUnion₂.mp (d hy)
    rw [show F y=∑ x∈S, f x y from Finset.sum_apply _ _ _]
    exact Finset.sum_pos' (fun j _ => p j _ hy) ⟨i,hi,m⟩
  obtain ⟨y,hy,mn⟩ := t.compact.exists_isMinOn t.nonempty h.continuousOn
  have g : μ.val F=0 := by rw [show F=∑ x∈S, f x from rfl,map_sum]; simp [e]
  have j := μ.toMean.mono (continuousOn_const (c:=F y)) h.continuousOn (fun _ hz => mn hz)
  rw [μ.toMean.constant,g] at j
  exact (b y hy).not_ge j

include k in
lemma jac_pos (M : Translation X) :
    ∀ᶠ b in 𝓝 (0:V I), ∀ y∈X, 0 < jac j m (slice M.go b) y := by
  apply uniform_at (P:=fun w => 0<jac j m (slice M.go w.1) w.2) k.compact
  intro y hy
  exact ((slide_jac k M.smooth).continuous.tendsto (0,y)).eventually
    (lt_mem_nhds (show 0 < jac j m (slice M.go 0) y from
      (jac_zero k hy (M.start _ hy)).symm ▸ zero_lt_one))

include k in
lemma visible_open : IsOpen {x : X | visible μ x.1} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  let M := translate k.toTube
  have c : Tendsto (fun y : X => y.1-x.1) (𝓝 x) (𝓝 (0:V I)) := by
    have h : Continuous (fun y : X => y.1 - x.1) := continuous_subtype_val.sub continuous_const
    simpa using h.tendsto x
  filter_upwards [c.eventually M.inverse,c.eventually (Translation.change k M μ),
    c.eventually (jac_pos k M)] with y d cv l
  intro f s p e
  let g := slice M.go (y.1-x.1)
  have gs : Smooth g := smooth_slice M.smooth _
  have z : g x=y.1 :=
    (shiftTube_point k.toTube x.2 _).trans (by rw [add_sub_cancel, k.fix y.2])
  have sj : Smooth (jac j m g) :=
    ((smooth_pull gs (k.vol_smooth m)).inner ℝ (k.vol_smooth m)).div_const _
  have h := hx (fun u => jac j m g u * f (g u)) (sj.mul (s.comp gs))
    (fun u hu => mul_nonneg (l u hu).le (p _ (d.forth hu))) ((cv f s).trans e)
  rw [z] at h
  exact (mul_eq_zero.mp h).resolve_left (l x x.2).ne'

include k in
lemma visible_all (a : IsPreconnected X) (x : V I) (hx : x ∈ X) : visible μ x := by
  let _ := isPreconnected_iff_preconnectedSpace.mp a
  have h : IsClopen {x : X | visible μ x.1} := ⟨visible_closed μ, visible_open k μ⟩
  exact (show (⟨x,hx⟩ : X) ∈ {x : X | visible μ x.1} from by
    rw [h.eq_univ (visible_some μ k.toTube)]
    exact mem_univ _)

end
end RouteEight.Forms

/-! ## FormHarm -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

open RouteEight.Kernel
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Set (V I)} {r : V I → V I} {j : V I → End I} {m : ℕ} {μ : Volume X r}
    (a : Room (Test X r) H (gram μ)) (t : Tube X r) (k : Kahler X r j m)
    (u v : Test X r)


include k in
lemma zero_test (pc : IsPreconnected X) (z : a.embed u = 0) :
    EqOn (u : Form I) 0 X := by
  have p := (test_smooth u).inner ℝ (test_smooth u)
  have e : μ.val (fun x => ⟪u.val x,u.val x⟫)=0 := by
    change gram μ u u=0
    rw [←a.pair,z,inner_zero_left]
  intro x hx
  exact (inner_self_eq_zero (𝕜:=ℝ)).mp
    (visible_all k μ pc _ hx _ p (fun _ _ => real_inner_self_nonneg) e)

def Harmonic (_t : Tube X r) (u : Test X r) : Prop :=
  EqOn (diff r u) 0 X ∧ EqOn (codiff r u) 0 X

lemma harm_iff (pc : IsPreconnected X) :
    Harmonic k.toTube u ↔
    a.embed (dx k.toTube u)=0 ∧ a.embed (dxs k.toTube u)=0 := by
  constructor
  · rintro ⟨p,q⟩
    exact ⟨(section_eq a _ 0 p).trans (map_zero _),(section_eq a _ 0 q).trans (map_zero _)⟩
  rintro ⟨p,q⟩
  exact ⟨zero_test a k _ pc p,zero_test a k _ pc q⟩

variable [CompleteSpace H]

lemma projection_harmonic (pc : IsPreconnected X) (closed : EqOn (diff r u) 0 X)
    (e : let S := exactPart (exact_test a k.toTube)
      let _ : S.HasOrthogonalProjection := exact_project _
      a.embed v=a.embed u-S.starProjection (a.embed u)) :
    Harmonic k.toTube v := by
  let S := exactPart (exact_test a k.toTube)
  let _ : S.HasOrthogonalProjection := exact_project _
  change a.embed v=a.embed u-S.starProjection (a.embed u) at e
  rw [harm_iff a k v pc]
  constructor
  · have z : a.embed (dx k.toTube u)=0 := (section_eq a _ 0 closed).trans (map_zero _)
    apply a.separate
    intro w
    rw [test_adj,e,inner_sub_left,←test_adj,z,inner_zero_left,
      exact_orthogonal (d:=exact_test a k.toTube) _ (S.starProjection_apply_mem _),sub_zero]
    intro y
    rw [exact_test,←test_adj,test_square,inner_zero_left]
  apply a.separate
  intro w
  rw [test_trans,e,inner_zero_left]
  exact Submodule.starProjection_inner_eq_zero _ _ (exact_mem (exact_test a k.toTube) w)

lemma projection_trace {β : Form I} (b : Smooth β) (z : EqOn (diff r β) 0 X)
    (e : let S := exactPart (exact_test a k.toTube)
      let _ : S.HasOrthogonalProjection := exact_project _
      a.embed v=a.embed u-S.starProjection (a.embed u)) :
    trace μ j m (cup v β)=trace μ j m (cup u β) := by
  let S := exactPart (exact_test a k.toTube)
  let _ : S.HasOrthogonalProjection := exact_project _
  change a.embed v=a.embed u-S.starProjection (a.embed u) at e
  rw [←dual_pair k μ v b,←dual_pair k μ u b,←a.pair,←a.pair,e,inner_sub_left,
    exact_orthogonal (d:=exact_test a k.toTube) _ (S.starProjection_apply_mem _),sub_zero]
  intro y
  rw [exact_test,a.pair,dual_pair k μ (dx k.toTube y) b]
  exact trace_cup k μ (test_smooth y) b z

end
end RouteEight.Forms

/-! ## FockDuality -/

namespace RouteEight.Fock
noncomputable section
open scoped Classical Topology RealInnerProductSpace
open Filter Set
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

def starL (z : A I) : A I →L[ℝ] A I :=
  (ContinuousLinearMap.adjoint.toContinuousLinearMap.comp
    (wedge (I:=I))).flip z

def starR (z : A I) : A I →L[ℝ] A I :=
  (ContinuousLinearMap.adjoint.toContinuousLinearMap.comp
    (right (I:=I))).flip z

lemma starL_pair (z a b : A I) :
    ⟪starL z a,b⟫=⟪z,wedge a b⟫ :=
  (wedge a).adjoint_inner_left _ _

lemma starR_pair (z a b : A I) :
    ⟪starR z a,b⟫=⟪z,wedge b a⟫ :=
  (right a).adjoint_inner_left _ _

lemma parity_pair (a b : A I) :
    ⟪parity I a,b⟫=⟪a,parity I b⟫ := by
  rw [parity,lift_pair,map_neg,ContinuousLinearMap.adjoint_id]

lemma parity_down (v : V I) (a : A I) :
    down v (parity I a)= -parity I (down v a) := by
  rw [parity,lift_down,map_neg,ContinuousLinearMap.adjoint_id,neg_apply,
    ContinuousLinearMap.id_apply,map_neg,neg_apply,map_neg]

lemma starL_parity {z : A I} (ev : parity I z=z) (a : A I) :
    starL z (parity I a)=parity I (starL z a) := by
  apply equal_inner
  intro b
  rw [parity_pair,starL_pair,starL_pair]
  conv_rhs => lhs; rw [←ev]
  rw [parity_pair,parity_wedge,parity_sq]

lemma starL_up {z : A I} (ev : parity I z=z) (v : V I) (a : A I) :
    starL z (up v a)=down v (parity I (starL z a)) := by
  apply equal_inner
  intro b
  rw [← starL_parity ev,down_pair,starL_pair,starL_pair,wedge_up,parity_sq,up_wedge]

lemma starR_down {z : A I} (ev : parity I z=z) {v : V I} (hv : up v z=0)
    (a : A I) :
    starR z (down v (parity I a))=up v (starR z a) := by
  apply equal_inner
  intro b
  rw [up_pair,starR_pair,starR_pair]
  have p : ⟪z,down v (wedge (parity I b) (parity I a))⟫=0 := by
    rw [←up_pair,hv,inner_zero_left]
  rw [down_wedge,parity_sq,parity_down,map_neg,neg_apply,←parity_wedge,
    inner_add_right,inner_neg_right,← parity_pair,ev] at p
  exact eq_of_sub_eq_zero (by linarith only [p])

lemma starL_tangent {p : V I →L[ℝ] V I} (s : p.adjoint=p)
    {z : A I} (tz : lift p z=z) {a : A I} (ta : lift p a=a) :
    lift p (starL z a)=starL z a := by
  apply equal_inner
  intro b
  rw [lift_pair,s,starL_pair,starL_pair]
  conv_rhs => lhs; rw [←tz]
  rw [lift_pair,s,lift_wedge,ta]


end
end RouteEight.Fock

/-! ## FockDouble -/

namespace RouteEight.Fock
noncomputable section
open scoped Classical Topology RealInnerProductSpace
open Filter Set
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

variable {p g : V I →L[ℝ] V I} {d : ℕ} {z y : A I}

lemma starR_injective (s : p.adjoint=p) (idp : ∀ v, p (p v)=p v)
    {q : ℕ} (tz : lift p z=z) (gz : Grade q z) (nz : z≠0)
    (top : ∀ v, up (p v) z=0) (ty : lift p y=y) (h : starR z y=0) : y=0 := by
  have r (a : A I) (ha : Desc p z a) (w : A I) : ⟪a,wedge w y⟫=0 := by
    induction ha generalizing w with
    | base => rw [←starR_pair,h,inner_zero_left]
    | add _ _ ha hb => rw [inner_add_left,ha,hb,add_zero]
    | scale c _ ha => rw [real_inner_smul_left,ha,mul_zero]
    | lower v _ ha => rw [down_pair,←up_wedge,ha]
  have a := r y (Desc.all_tangent s idp tz gz nz top ty) (vacuum I)
  rwa [unit_wedge,inner_self_eq_zero] at a

lemma starL_unit (z : A I) : starL z (vacuum I)=z := by
  apply equal_inner
  intro b
  rw [starL_pair,unit_wedge]

lemma starR_top (s : p.adjoint=p) (tz : lift p z=z) (top : ∀ v, up (p v) z=0) :
    starR z z=⟪z,z⟫ • vacuum I := by
  apply equal_inner
  intro b
  rw [starR_pair,real_inner_smul_left]
  induction b using generated with
  | unit => rw [unit_wedge,vac_norm,mul_one]
  | add a b ha hb =>
    rw [map_add,add_apply,inner_add_right,ha,hb,inner_add_right,mul_add]
  | scale c b h => rw [map_smul,smul_apply,real_inner_smul_right,h,real_inner_smul_right,mul_left_comm]
  | wedge v a _ =>
    conv_lhs => lhs; rw [←tz]
    rw [lift_pair,s,lift_wedge,lift_up,tz,up_wedge]
    have zero : ∀ w : A I, wedge (lift p w) z = ⟪vacuum I,w⟫ • z := by
      intro w
      induction w using generated with
      | unit => rw [lift_unit,unit_wedge,vac_norm,one_smul]
      | add _ _ e f => rw [map_add,map_add,add_apply,e,f,inner_add_right,add_smul]
      | scale _ _ e => rw [map_smul,map_smul,smul_apply,e,real_inner_smul_right,mul_smul]
      | wedge u _ e => rw [lift_up,up_wedge,e,map_smul,top,smul_zero,
          ←down_pair,down_vac,inner_zero_left,zero_smul]
    rw [zero,map_smul,top,smul_zero,inner_zero_right,
      ←down_pair,down_vac,inner_zero_left,mul_zero]

lemma starRL (s : p.adjoint=p) (tz : lift p z=z) (ev : parity I z=z)
    (top : ∀ v, up (p v) z=0) (ty : lift p y=y) :
    starR z (starL z y)=⟪z,z⟫ • y := by
  have a (b : A I) : starR z (starL z (lift p b))=⟪z,z⟫ • lift p b := by
    induction b using generated with
    | unit => rw [lift_unit,starL_unit,starR_top s tz top]
    | add _ _ e f => rw [map_add,map_add,map_add,e,f,smul_add]
    | scale _ _ e => rw [map_smul,map_smul,map_smul,e,smul_comm]
    | wedge v _ h => rw [lift_up,starL_up ev,starR_down ev (top v),h,map_smul]
  simpa only [ty] using a y

namespace Hermitian
variable (h : Hermitian p g d)
include h

lemma star_dual (ty : lift p y=y) :
    starR (power g d) (starL (power g d) y)=⟪power g d,power g d⟫ • y := by
  apply starRL h.self (h.power_tangent d) _ (h.top_kill (h.power_tangent d) (power_grade _ _)) ty
  rw [(power_grade g d).sign,pow_mul,neg_one_sq,one_pow,one_smul]

lemma star_faithful (ty : lift p y=y) (e : starR (power g d) y=0) : y=0 :=
  starR_injective h.self h.idem (h.power_tangent d) (power_grade _ _) (h.power_live le_rfl)
    (h.top_kill (h.power_tangent d) (power_grade _ _)) ty e

end Hermitian

end
end RouteEight.Fock

/-! ## FormIntegration -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

variable {X : Set (V I)} {r : V I → V I} {j : V I → End I} {m : ℕ}
    (k : Kahler X r j m) (μ : Volume X r) (u v : Test X r) {q : ℕ}

variable {α β : Form I}

lemma trace_add (α β : Form I) :
    trace μ j m (α+β)=trace μ j m α+trace μ j m β := by
  unfold trace dot
  rw [←map_add]
  apply congrArg μ.val
  funext x
  exact inner_add_left _ _ _


include k in
lemma trace_derivation (s : Smooth α) (t : Smooth β) :
    trace μ j m (cup (diff r α) β) + trace μ j m (cup (alt α) (diff r β))=0 := by
  rw [←trace_add]
  have a : Smooth (alt α) := (parity I).contDiff.comp s
  refine (trace_eq k μ ((smooth_cup (diff_smooth k.toTube s) t).add
    (smooth_cup a (diff_smooth k.toTube t))) (smooth_d (smooth_cup s t)) ?_).trans
    (k.stokes μ (smooth_cup s t))
  intro x hx
  rw [d_cup s t]
  simp only [project,Pi.add_apply,map_add,cup,lift_wedge,
    diff_tangent k.toTube α x hx,diff_tangent k.toTube β x hx]
  rfl

lemma dual_value {α : Form I} (s : Smooth α) {x : V I} (hx : x∈X)
    (t : Tangent X r α) :
    (dualTest k s).val x=starR (vol j m x) (α x) := by
  apply equal_inner
  intro b
  rw [starR_pair]
  change ⟪lift (Der r x) ((Fock.right (α x)).adjoint (vol j m x)),b⟫=_
  rw [lift_pair,k.toTube.adjoint hx,ContinuousLinearMap.adjoint_inner_left]
  change ⟪vol j m x,wedge (lift (Der r x) b) (α x)⟫=_
  conv_rhs => lhs; rw [← k.vol_tangent m x hx]
  rw [lift_pair,k.toTube.adjoint hx,lift_wedge,t _ hx]

include k in
lemma weak_closed (pc : IsPreconnected X)
    (h : ∀ α : Form I, Smooth α → trace μ j m (cup (diff r α) u)=0) :
    EqOn (diff r u) 0 X := by
  let v := dx k.toTube u
  let w := dualTest k (test_smooth v)
  have c : Smooth (alt w) := (parity I).contDiff.comp (test_smooth w)
  have b := trace_derivation k μ c (test_smooth u)
  rw [h _ c,zero_add,show alt (alt w)=w.val from funext fun _ => parity_sq _] at b
  obtain ⟨H,N,A,C,⟨a⟩⟩ := form_room μ
  have g : a.embed w=0 := by
    rw [←inner_self_eq_zero (𝕜:=ℝ),a.pair]
    exact (dual_pair k μ w (test_smooth v)).trans b
  intro x hx
  have z : w.val x=0 := zero_test a k w pc g hx
  rw [show w=dualTest k (test_smooth v) from rfl,
    dual_value k (test_smooth v) hx (test_tangent v)] at z
  exact (k.metric _ hx).star_faithful (test_tangent v _ hx) z

end
end RouteEight.Forms

/-! ## FormParallel -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]
variable {X Y : Set (V I)} {r s : V I → V I} {K0 : V I →L[ℝ] End I} {m n : ℕ}
  {x : V I}

omit [LinearOrder I]
lemma tube_flat (t : Tube X r) (hx : x∈X) (u v : V I) :
    Der r x (Der (Der r) x (Der r x u) (Der r x v))=0 := by
  let P := Der r
  let f := fun z => P z v
  have a : Smooth P := der_smooth t.smooth
  have b : Smooth f := a.clm_apply contDiff_const
  have m := t.restricted_der (f:=fun z => P z (f z)) (g:=f)
    (fun _ hz => t.idem hz v) (at_point (a.clm_apply b) _) (at_point b _) hx u
  have e (y) : Der f x y=Der P x y v := by
    have d := der_eval a (contDiff_const (c:=v)) x y
    rwa [der_const,map_zero,zero_add] at d
  rw [der_eval a b,e,show f x=Der r x v from rfl] at m
  have w := congrArg (Der r x) m
  change Der r x (Der r x (Der (Der r) x (Der r x u) v) + Der (Der r) x (Der r x u) (Der r x v)) =
    Der r x (Der (Der r) x (Der r x u) v) at w
  rwa [map_add,t.idem hx,add_eq_left] at w

namespace Rotation
variable (h : Rotation X r K0 m)
include h

lemma commute (hx : x∈X) (v : V I) : Der r x (K0 x v) = K0 x (Der r x v) := by
  have e : ((Der r x).comp (K0 x)).comp (Der r x) = (K0 x).comp (Der r x) :=
    ContinuousLinearMap.ext (h.tangent x hx)
  have w := congrArg ContinuousLinearMap.adjoint e
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp,h.toTube.adjoint hx,h.skew x hx] at w
  have z := DFunLike.congr_fun w v
  simp only [ContinuousLinearMap.comp_apply,neg_apply,map_neg,neg_inj,h.tangent x hx] at z
  exact z.symm

lemma metric (hx : x∈X) : Hermitian (Der r x) (rotated K0 r x) m := by
  have z : (rotated K0 r x).adjoint= -rotated K0 r x := by
    rw [rotated,ContinuousLinearMap.adjoint_comp,h.skew _ hx,h.toTube.adjoint hx]
    apply ContinuousLinearMap.ext
    intro u
    rw [ContinuousLinearMap.comp_apply,neg_apply,map_neg,neg_apply,ContinuousLinearMap.comp_apply,
      h.commute hx]
  have t (v : V I) : rotated K0 r x (rotated K0 r x v)= -Der r x v := by
    change K0 x (Der r x (K0 x (Der r x v)))=_
    rw [h.tangent x hx,h.square _ hx]
  exact ⟨h.toTube.idem hx,h.toTube.adjoint hx,z,t,(h.plane _ hx).size z t⟩

lemma killed (hx : x∈X) {v : V I} (z : K0 x v=0) : Der r x v=0 := by
  have m := h.square _ hx v
  rwa [← h.commute hx v,z,map_zero,map_zero,zero_eq_neg] at m

lemma parallel (hx : x∈X) (u v : V I) :
    Der r x (Der (rotated K0 r) x (Der r x u) (Der r x v))=0 := by
  let C : V I →L[ℝ] End I →L[ℝ] End I :=
    (ContinuousLinearMap.compL ℝ (V I) (V I) (V I)).comp K0
  change Der r x (Der (fun z => C (id z) (Der r z)) x (Der r x u) (Der r x v))=0
  rw [der_bil C contDiff_id (der_smooth h.smooth)]
  have ez : Der (id : V I → V I) x = ContinuousLinearMap.id ℝ (V I) := by rw [Der,fderiv_id]
  rw [ez,ContinuousLinearMap.id_apply]
  change Der r x (K0 x (Der (Der r) x (Der r x u) (Der r x v)) +
    K0 (Der r x u) (Der r x (Der r x v)))=0
  rw [h.toTube.idem hx,map_add,h.commute hx,tube_flat h.toTube hx,map_zero,zero_add]
  exact h.killed hx (h.normal _ hx u v)

theorem kahler : Kahler X r (rotated K0 r) m :=
  ⟨h.toTube,K0.contDiff.clm_comp (der_smooth h.smooth),fun _ hx => h.metric hx,
    fun _ hx => h.parallel hx⟩

lemma nested (v : X ⊆ Y) (g : Rotation Y s K0 n) (hx : x∈X) :
    (Der r x).comp ((rotated K0 s x).comp (Der r x))=rotated K0 r x := by
  have e := h.toTube.restricted_der (f:=s) (g:=id) (fun _ hy => g.toTube.fix (v hy))
    (at_point g.smooth _) differentiableAt_id hx
  simp only [Der,fderiv_id,ContinuousLinearMap.id_apply] at e
  apply ContinuousLinearMap.ext
  intro y
  change Der r x (K0 x (Der s x (Der r x y)))=K0 x (Der r x y)
  rw [show Der s x (Der r x y)=Der r x y from e y,h.tangent _ hx]

end Rotation

end
end RouteEight.Forms

/-! ## FockLadder -/

namespace RouteEight.Fock
noncomputable section
open scoped Classical Topology RealInnerProductSpace
open Filter Set
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

def ladder (g : V I →L[ℝ] V I) (x : A I) : ℕ → A I
  | 0 => x
  | t+1 => raise g (ladder g x t)

lemma ladder_succ (g : V I →L[ℝ] V I) (x : A I) (t : ℕ) :
    ladder g x (t+1)=raise g (ladder g x t) := rfl

lemma ladder_wedge (g : V I →L[ℝ] V I) (x : A I) (t : ℕ) :
    ladder g x t = wedge (power g t) x := by
  induction t with
  | zero => rw [ladder,power,unit_wedge]
  | succ t ih => rw [ladder,power,ih,raise_wedge]

lemma ladder_grade (g : V I →L[ℝ] V I) {x : A I} {q : ℕ}
    (gx : Grade q x) (t : ℕ) : Grade (2*t+q) (ladder g x t) := by
  rw [ladder_wedge]
  exact (power_grade _ _).wedge gx

namespace Hermitian
variable {p g : V I →L[ℝ] V I} {d : ℕ} (h : Hermitian p g d)
    {x : A I} {q : ℕ} (tx : lift p x=x) (gx : Grade q x)

include h tx in
lemma ladder_tangent (t : ℕ) : lift p (ladder g x t)=ladder g x t := by
  rw [ladder_wedge,lift_wedge,h.power_tangent,tx]

include h tx gx in
lemma ladder_lower (t : ℕ) :
    (raise g).adjoint (ladder g x (t+1)) =
    ladder g ((raise g).adjoint x) (t+1) +
      (((t:ℝ)+1)*((d:ℝ)-q-t)) • ladder g x t := by
  have eql (k : ℕ) := h.eig (h.ladder_tangent tx k) (ladder_grade g gx k)
  simp only [RouteEight.Adjacent.weight,sub_apply,ContinuousLinearMap.comp_apply,
    sub_eq_iff_eq_add] at eql
  induction t with
  | zero =>
    rw [ladder_succ g x 0,eql 0,ladder_succ g _ 0,ladder,ladder,Nat.cast_zero,
      zero_add,Nat.mul_zero,Nat.zero_add,one_mul,sub_zero,add_comm]
  | succ t ih =>
    rw [ladder_succ g x (t+1),eql (t+1),ih,map_add,map_smul,
      ←ladder_succ g _ (t+1),←ladder_succ g _ t,add_comm,add_assoc,←add_smul]
    congr 2
    push_cast
    ring

include h tx gx in
lemma ladder_cross (t : ℕ) (a : t+q≤d) :
    0 ≤ ⟪ladder g ((raise g).adjoint x) (t+1),ladder g x t⟫ := by
  induction t with
  | zero =>
    rw [ladder,ladder,ladder,← (raise g).adjoint_inner_right]
    exact real_inner_self_nonneg
  | succ t ih =>
    rw [ladder_succ g _ (t+1),← (raise g).adjoint_inner_right,h.ladder_lower tx gx,
      inner_add_right,real_inner_smul_right]
    refine add_nonneg real_inner_self_nonneg (mul_nonneg (mul_nonneg (by positivity) ?_) (ih (by omega)))
    have b : (t:ℝ)+q≤d := by exact_mod_cast (show t+q≤d by omega)
    linarith

include h tx gx in
theorem ladder_injective (t : ℕ) (a : t+q≤d) (z : ladder g x t=0) : x=0 := by
  induction t with
  | zero => exact z
  | succ t ih =>
    apply ih (by omega)
    have c := h.ladder_cross tx gx t (by omega)
    have e := congrArg (fun b => ⟪b,ladder g x t⟫) (h.ladder_lower tx gx t)
    rw [z,map_zero,inner_zero_left,inner_add_left,real_inner_smul_left] at e
    by_contra n
    have b : (t:ℝ)+q<d := by exact_mod_cast (show t+q<d by omega)
    have pos : 0<(((t:ℝ)+1)*((d:ℝ)-q-t)) * ⟪ladder g x t,ladder g x t⟫ :=
      mul_pos (mul_pos (by positivity) (by linarith)) (real_inner_self_pos.mpr n)
    exact (add_pos_of_nonneg_of_pos c pos).ne e

end Hermitian

end
end RouteEight.Fock

/-! ## FockSpin -/

namespace RouteEight.Fock
noncomputable section
open scoped Classical Topology RealInnerProductSpace
open Filter Set
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

lemma count_act (g : V I →L[ℝ] V I) (x : A I) : number I (act g x) = act g (number I x) := by
  induction x using generated with
  | unit => rw [act_unit,map_zero,number,act_unit,map_zero]
  | add _ _ a b => simp only [map_add,a,b]
  | scale _ _ a => simp only [map_smul,a]
  | wedge v x a =>
    rw [act_up,map_add,number_up,number_up,number_up,a,map_add,act_up,act_up]
    exact add_add_add_comm _ _ _ _

lemma Grade.twisted {q : ℕ} {x : A I} (gx : Grade q x) (g : V I →L[ℝ] V I) :
    Grade q (act g x) := by rw [Grade,count_act,gx,map_smul]

lemma act_raise_unit {g : V I →L[ℝ] V I} (sk : g.adjoint= -g) :
    act g (raise g (vacuum I))=0 := by
  apply down_ext
  · rw [act_pair,act_unit,inner_zero_right,inner_zero_left]
  intro v
  simp only [down_act,sk,neg_apply,down_raise sk,map_neg,down_vac,map_zero,
    add_zero,act_up,act_unit,neg_add_cancel]

lemma act_raise {g : V I →L[ℝ] V I} (sk : g.adjoint= -g) (a : A I) :
    act g (raise g a)=raise g (act g a) := by
  rw [raise_left,act_wedge,act_raise_unit sk,map_zero,zero_apply,zero_add,←raise_left]

lemma act_power {g : V I →L[ℝ] V I} (sk : g.adjoint= -g) (d : ℕ) :
    act g (power g d)=0 := by
  induction d with
  | zero => rw [power,act_unit]
  | succ d ih => rw [power,act_raise sk,ih,map_zero]


lemma between_act {g : V I →L[ℝ] V I} {p : V I →L[ℝ] V J} {k : V J →L[ℝ] V J}
    (h : ∀ v, p (g v)=k (p v)) (a : A I) :
    lift p (act g a)=act k (lift p a) := by
  induction a using generated with
  | unit => rw [act_unit,map_zero,lift_unit,act_unit]
  | add a b ha hb => simp only [map_add,ha,hb]
  | scale r a ha => simp only [map_smul,ha]
  | wedge v a ha =>
    rw [act_up,map_add,lift_up,lift_up,lift_up,act_up,h,ha]

end
end RouteEight.Fock

/-! ## FormSpin -/

namespace RouteEight.Forms
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter RouteEight.Fock RouteEight.Adjacent
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [LinearOrder I] [LinearOrder J] [LinearOrder K]

variable {X : Set (V I)} {r : V I → V I} {j : V I → End I} {m : ℕ}
    (k : Kahler X r j m) (μ : Volume X r) (u v : Test X r) {q : ℕ}

variable {Y : Set (V I)} {s : V I → V I} {K0 : V I →L[ℝ] End I} {n : ℕ}
  (R : Rotation X r K0 m) (S : Rotation Y s K0 n) (ν : Volume Y s)
  {α β : Form I}

include k in
lemma spin_trace (α β : Form I) (sa : Smooth α) (sb : Smooth β) :
    trace μ j m (cup (twist j α) β) = -trace μ j m (cup α (twist j β)) := by
  have a := smooth_cup (k.twist_smooth sa) sb
  have b := smooth_cup sa (k.twist_smooth sb)
  rw [trace,trace,dot,dot,←map_neg]
  apply μ.toMean.equal
  · exact (a.continuous.inner (k.vol_smooth m).continuous).continuousOn
  · exact (b.continuous.inner (k.vol_smooth m).continuous).neg.continuousOn
  intro x hx
  change ⟪wedge (act (j x) (α x)) (β x),power (j x) m⟫=
    -⟪wedge (α x) (act (j x) (β x)),power (j x) m⟫
  apply eq_neg_of_add_eq_zero_left
  rw [←inner_add_left,←act_wedge,act_pair,(k.metric _ hx).skew,
    show act (-j x)= -act (j x) from map_neg (spin (I:=I)) _,neg_apply,
    act_power (k.metric _ hx).skew,neg_zero,inner_zero_right]

omit [LinearOrder I] in
include R S in
lemma projected_restrict (sub : Y ⊆ X) {x : V I} (hx : x∈Y) (v : V I) :
    Der s x (Der r x v)=Der s x v := by
  have e := S.toTube.restricted_der (f:=r) (g:=id) (fun _ hy => R.toTube.fix (sub hy))
    (at_point R.smooth _) differentiableAt_id hx
  have p : (Der r x).comp (Der s x)=Der s x := by
    apply ContinuousLinearMap.ext
    intro y
    simpa only [Der,fderiv_id,ContinuousLinearMap.id_apply,ContinuousLinearMap.comp_apply] using e y
  have a := congrArg ContinuousLinearMap.adjoint p
  rw [ContinuousLinearMap.adjoint_comp,S.toTube.adjoint hx,R.toTube.adjoint (sub hx)] at a
  exact DFunLike.congr_fun a v

include R S in
lemma spin_restrict (sub : Y ⊆ X) :
    EqOn (project s (twist (rotated K0 r) α)) (project s (twist (rotated K0 s) α)) Y := by
  intro x hx
  rw [project,project,twist,twist,commute_spin (S.metric hx)]
  apply between_act
  intro v
  rw [rotated,rotated,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    S.commute hx,projected_restrict R S sub hx,S.toTube.idem hx]

include R S in
lemma restricted_closed (sub : Y ⊆ X) (c : EqOn (diff r α) 0 X) :
    EqOn (diff s α) 0 Y := by
  intro x hx
  have z := congrArg (lift (Der s x)) (c (sub hx))
  rw [diff,project,lift_comp,show (Der s x).comp (Der r x)=Der s x from
    ContinuousLinearMap.ext (projected_restrict R S sub hx),Pi.zero_apply,map_zero] at z
  exact z

include R S in
lemma spin_natural (sub : Y ⊆ X) (sa : Smooth α) (sb : Smooth β) :
    trace ν (rotated K0 s) n (cup (twist (rotated K0 r) α) β) =
      - trace ν (rotated K0 s) n (cup α (twist (rotated K0 r) β)) := by
  have g := S.kahler
  have h := R.kahler
  refine Eq.trans (trace_eq g ν (smooth_cup (h.twist_smooth sa) sb)
    (smooth_cup (g.twist_smooth sa) sb) ?_) ?_
  · rw [project_cup,project_cup]
    intro x hx
    exact congrArg (fun a => wedge a (project s β x)) (spin_restrict R S (α:=α) sub hx)
  rw [spin_trace g ν _ _ sa sb]
  congr 1
  apply trace_eq g ν (smooth_cup sa (g.twist_smooth sb)) (smooth_cup sa (h.twist_smooth sb))
  rw [project_cup,project_cup]
  intro x hx
  exact congrArg (wedge (project s α x)) (spin_restrict R S (α:=β) sub hx).symm

end
end RouteEight.Forms

/-! ## SingObstruction -/

namespace RouteEight.Singular
noncomputable section
open scoped Classical ContDiff Topology
open Set Filter Metric LocalCap
open OMA.S_wp_hodge_conjecture
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open RouteEight.Duality RouteEight.Germs
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {p q n : ℕ} {x : E} {X Y U : Set E}


variable [FiniteDimensional ℝ E]

lemma ExactBridge (r : Regular X) (k : IsCompact X)
    {u : Alex.Tuple E (p+1)} {v : R (p+1) E}
    (h : Alex.Nice u) (g : Alex.Closed X u) (b : Live X v)
    (l : NearExact X (read u-v)) (w : Vanish X v) : Alex.Exact X u :=
  reflect k h g (l.replace (b.exact r w))


end
end RouteEight.Singular

/-! ## PeriodRelation -/

namespace RouteEight.Periods
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter MeasureTheory Metric
open OMA.S_wp_hodge_conjecture BertiniGeometry LocalCap
open VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior VerifiedStokes.W863SimplexSlice
open RouteEight.Fock RouteEight.Adjacent RouteEight.Forms RouteEight.Evaluation
open RouteEight.Germs RouteEight.Singular RouteEight.Models
variable {n d p q j k : ℕ} {X Y U : Set (HSpace n)}
  {s : Simplex p (HSpace n)} {η ξ : AmbientForm (HSpace n) p}

variable [LinearOrder (EuclIdx n)] {α β γ : Form (EuclIdx n)} {r : E n → E n}

open Alex (Tuple Nice delta atHead theta)
variable {a b : Tuple (E n) p} {a' b' : Tuple (E n) (p+1)}

open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
variable {A B C : R p (HSpace n)} {A' B' C' : R (p+1) (HSpace n)}

variable {f : E n → E n} {D : R q (HSpace n)}

structure ClosedF (X : Set (HSpace n)) (r : E n → E n) (p : ℕ) (α : Form (EuclIdx n)) : Prop where
  sm : Smooth α
  pure : Pure p α
  zero : EqOn (diff r α) 0 (points X)

def NearBoundary (X : Set (HSpace n)) : (p : ℕ) → R p (HSpace n) → Prop
  | 0, a => ∀ x∈X, Singular.Around x a 0
  | _+1, a => NearExact X a

def Related (X : Set (HSpace n)) (r : E n → E n) (α : Form (EuclIdx n)) (A : R p (HSpace n)) : Prop :=
  ClosedF X r p α ∧ Live X A ∧ ∃ a : Tuple (E n) p, Nice a ∧ Alex.Closed (points X) a ∧
    NearBoundary X p (vertexRead a-A) ∧ ∃ β : Form (EuclIdx n), Smooth β ∧
      EqOn (project r (theta _ a - α)) (diff r β) (points X)

lemma ClosedF.sub (h : ClosedF X r p α) (g : ClosedF X r p β) :
    ClosedF X r p (α-β) := by
  refine ⟨h.sm.sub g.sm,?_,?_⟩
  · intro x
    rw [Pi.sub_apply,Grade,map_sub,h.pure x,g.pure x,smul_sub]
  intro x hx
  rw [diff,d_sub h.sm g.sm,project,Pi.sub_apply,map_sub]
  exact sub_eq_zero.mpr ((h.zero hx).trans (g.zero hx).symm)

lemma ClosedF.product (e : q+p=j) (h : ClosedF X r p α) (g : ClosedF X r q β) :
    ClosedF X r j (cup α β) := by
  refine ⟨smooth_cup h.sm g.sm,by rw [←e,Nat.add_comm q p]; exact pure_cup h.pure g.pure,?_⟩
  intro x hx
  rw [diff,d_cup h.sm g.sm,project,Pi.add_apply,map_add,cup,cup,lift_wedge,lift_wedge,
    show lift (Der r x) (Forms.d α x)=0 from h.zero hx,
    show lift (Der r x) (Forms.d β x)=0 from g.zero hx,map_zero,zero_apply,map_zero,add_zero,
    Pi.zero_apply]

lemma ClosedF.restrict (R : Rotation (points X) r (K n) d)
    (S : Rotation (points Y) f (K n) j) (s : Y ⊆ X) (h : ClosedF X r p α) :
    ClosedF Y f p α :=
  ⟨h.sm,h.pure,restricted_closed R S (image_mono s) h.zero⟩

lemma Related.value (t : Tube (points X) r) (hp : 0<p)
    (h : Related X r α A) {c : Chain p (HSpace n)}
    (hc : On X c) (sc : IsSmoothChain c) (zc : IsCycle c) : integral p α c = A c := by
  cases p with
  | zero => omega
  | succ p =>
    obtain ⟨g,l,a,u,v,w,b,hb,e⟩ := h
    have z := theta_compares t u v l w c hc sc zc
    have z' : integral (p+1) (theta _ a - α) c=0 := by
      refine Eq.trans ?_ (integral_derivative hb sc zc)
      exact WordPrism.agree _ _ c fun s hs => integral_tangent t (sc _ hs) (hc _ hs) e
    rw [integral_sub u.regular g.sm,LinearMap.sub_apply,sub_eq_zero] at z'
    rw [LinearMap.sub_apply,sub_eq_zero] at z
    exact z'.symm.trans z

end
end RouteEight.Periods

/-! ## PeriodRepresent -/

namespace RouteEight.Periods
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter MeasureTheory Metric
open OMA.S_wp_hodge_conjecture BertiniGeometry LocalCap
open VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior VerifiedStokes.W863SimplexSlice
open RouteEight.Fock RouteEight.Adjacent RouteEight.Forms RouteEight.Evaluation
open RouteEight.Germs RouteEight.Singular RouteEight.Models
variable {n d p q j k : ℕ} {X Y U : Set (HSpace n)}
  {s : Simplex p (HSpace n)} {η ξ : AmbientForm (HSpace n) p}

variable [LinearOrder (EuclIdx n)] {α β γ : Form (EuclIdx n)} {r : E n → E n}

open Alex (Tuple Nice delta atHead theta)
variable {a b : Tuple (E n) p} {a' b' : Tuple (E n) (p+1)}

open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
variable {A B C : R p (HSpace n)} {A' B' C' : R (p+1) (HSpace n)}

variable {f : E n → E n} {D : R q (HSpace n)}

lemma ClosedF.associate (t : Tube (points X) r) (hp : 0<p)
    (h : ClosedF X r p α) : ∃ A : R p (HSpace n), Related X r α A := by
  cases p with
  | zero => omega
  | succ p =>
    obtain ⟨a,u,v,b,w,e⟩ := Alex.represent t.compact (smooth_pull t.smooth h.sm)
      (pure_pull h.pure) (Alex.pull_closed t h.sm h.zero)
    obtain ⟨A,l,y⟩ := (vertexRead_near v).realize
    refine ⟨A,h,l,a,u,v,y,b,w,?_⟩
    intro x hx
    have z := congrArg (lift (Der r x)) (e hx)
    rw [Pi.sub_apply,map_sub,←project_pull t hx,project,project_idem t hx] at z
    rw [project,Pi.sub_apply,map_sub]
    exact z

omit [LinearOrder (EuclIdx n)] in
lemma symm_maps (X : Set (HSpace n)) : MapsTo (toEucl n).symm (points X) X := by
  rintro _ ⟨w,hw,rfl⟩
  rwa [(toEucl n).symm_apply_apply]

omit [LinearOrder (EuclIdx n)] in
lemma symm_tuple (u : Alex.Tuple (HSpace n) p) :
    Alex.reindex (toEucl n) (Alex.reindex (toEucl n).symm u)=u := by
  funext w
  exact congrArg _ (funext fun i => (toEucl n).symm_apply_apply (w i))

lemma of_live (r : E n → E n) (k : IsCompact X) (hp : 0<p) (l : Live X A) :
    ∃ α : Form (EuclIdx n), Related X r α A := by
  cases p with
  | zero => omega
  | succ p =>
    obtain ⟨a,u,v,z⟩ := Singular.represent k l.near
    let b := Alex.reindex (toEucl n).symm a
    have w : Nice b := u.reindex (toEucl n).symm.contDiff
    have e : Alex.Closed (points X) b := v.reindex (toEucl n).symm.continuous (symm_maps X)
    refine ⟨theta _ b,⟨w.regular,w.pure,Alex.closed_diff (e.theta_closed w)⟩,l,b,w,e,?_,
      (fun _ => 0),contDiff_const,?_⟩
    · rwa [vertexRead,show Alex.reindex (toEucl n) b=a from symm_tuple a]
    · rw [sub_self,diff,d_const]
      exact fun _ _ => rfl

lemma Related.restrict (R : Rotation (points X) r (K n) d)
    (S : Rotation (points Y) f (K n) j) (s : Y ⊆ X) (h : Related X r α A) :
    Related Y f α A := by
  obtain ⟨g,l,a,u,v,w,b,hb,e⟩ := h
  refine ⟨g.restrict R S s,l.shrink s,a,u,v.restrict (image_mono s),?_,b,hb,?_⟩
  · cases p with
    | zero => exact fun _ hx => w _ (s hx)
    | succ p => exact NearExact.shrink w s
  intro x hx
  have t := congrArg (lift (Der f x)) (e (image_mono s hx))
  rw [diff,project,project,lift_comp,lift_comp,show (Der f x).comp (Der r x)=Der f x from
    ContinuousLinearMap.ext (projected_restrict R S (image_mono s) hx)] at t
  exact t

end
end RouteEight.Periods

/-! ## PeriodProduct -/

namespace RouteEight.Periods
noncomputable section
open scoped Classical ContDiff Topology RealInnerProductSpace
open Set Filter MeasureTheory Metric
open OMA.S_wp_hodge_conjecture BertiniGeometry LocalCap
open VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior VerifiedStokes.W863SimplexSlice
open RouteEight.Fock RouteEight.Adjacent RouteEight.Forms RouteEight.Evaluation
open RouteEight.Germs RouteEight.Singular RouteEight.Models
variable {n d p q j k : ℕ} {X Y U : Set (HSpace n)}
  {s : Simplex p (HSpace n)} {η ξ : AmbientForm (HSpace n) p}

variable [LinearOrder (EuclIdx n)] {α β γ : Form (EuclIdx n)} {r : E n → E n}

open Alex (Tuple Nice delta atHead theta)
variable {a b : Tuple (E n) p} {a' b' : Tuple (E n) (p+1)}

open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
variable {A B C : R p (HSpace n)} {A' B' C' : R (p+1) (HSpace n)}

variable {f : E n → E n} {D : R q (HSpace n)}

lemma Related.product (hp : 0<p) (hq : 0<q) (ep : Even p)
    (e : q+p=j) (h : Related X r α A) (g : Related X r β D) :
    Related X r (cup α β) (mult e A D) := by
  obtain ⟨x,l,a,u,v,w,b,hb,t⟩ := h
  obtain ⟨y,m,c,hc,gc,wc,z,hz,s⟩ := g
  refine ⟨x.product e y,l.mult e m,Alex.aw e a c,u.product e hc,v.product e gc,?_,
    cup b (theta _ c)+cup α z,(smooth_cup hb hc.regular).add (smooth_cup x.sm hz),?_⟩
  · rw [vertexRead,Alex.reindex_aw,read_mult]
    cases p with
    | zero => omega
    | succ p =>
      cases q with
      | zero => omega
      | succ q =>
        cases j with
        | zero => omega
        | succ j =>
          exact NearExact.product e w l.near wc (vertexRead_near gc)
  intro x0 hx
  have r1 := (t hx).symm
  have r2 := (s hx).symm
  rw [diff,project,project,Pi.sub_apply,map_sub] at r1 r2
  have alt0 : alt α=α := by rw [pure_sign x.pure,ep.neg_one_pow,one_smul]
  have eq := (Alex.theta_aw e u hc (gc _ hx)).self_of_nhds
  rw [diff,project,project,Pi.sub_apply,eq,map_sub,d_add (smooth_cup hb hc.regular)
    (smooth_cup x.sm hz),d_cup hb hc.regular,d_cup x.sm hz,alt0]
  have z1 : lift (Der r x0) (Forms.d α x0)=0 := x.zero hx
  simp only [Pi.add_apply,cup,map_add,lift_wedge,r1,r2,(gc.theta_closed hc) hx,
    Pi.zero_apply,map_zero,z1,zero_apply,add_zero,zero_add,map_sub,sub_apply]
  abel

end
end RouteEight.Periods

/-! ## DualDatum -/

namespace RouteEight.Duality
noncomputable section
open scoped Classical Topology
open Set Filter Metric
open OMA.S_wp_hodge_conjecture
open CapChain (on_eq boundary_atom cap_boundary linear_in cap_in)
open RouteEight.Helpers (smooth_plus smooth_precompose)
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open LocalCap

variable {E : Type} [MetricSpace E] {X K L D : Set E} {p j s N : ℕ}

lemma Track.accumulate (m : Track X N) (e : j+p=N+1) (β : Cochain p E)
    {w : Chain j E} (hw : On X w) (i : ℕ) :
    ∃ b : ℕ → Chain j E, b i = w ∧ (∀ n, On X (b n)) ∧
      ∀ n, b n - b (n+1) = m.B j e β n := by
  let P := fun n => ∑ a ∈ Finset.range n, m.B j e β a
  have h (n) : On X (P n) := On.sum fun _ _ => m.B_in _ _ _
  refine ⟨fun n => w + P i - P n,add_sub_cancel_right _ _,fun n => (hw.add (h i)).sub (h n),?_⟩
  intro n
  have z : P (n+1) = P n + m.B j e β n := Finset.sum_range_succ _ _
  dsimp only
  rw [z]
  abel

lemma carry_off {r : ℕ → Chain j E} {i : ℕ} (hi : On Kᶜ (r i))
    (step : ∀ n ≥ i, On Kᶜ (r n-r (n+1))) : ∀ᶠ n in atTop, On Kᶜ (r n) := by
  apply eventually_atTop.mpr
  refine ⟨i,?_⟩
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => exact hi
  | succ n hn ih => simpa only [sub_sub_cancel] using ih.sub (step n hn)

/-- One cycle in the mapping cone of capping with an orientation, recorded along
the subdivision path.  The five terms use only chains, with no quotient choices. -/
structure Datum (m : Track X N) (K : Set E) (e : j+1+p=N) (α : Cochain (p+1) E)
    (c : ℕ → Chain (j+1) E) : Prop where
  closed : Gone X K (cob α)
  inside : ∀ n, On X (c n)
  walk : ∀ n, c n - c (n+1) = m.B (j+1) (by omega) α n
  rel : ∀ᶠ n in atTop, On Kᶜ (boundary j (c n) - m.A j (by omega) α n)

def Solves (m : Track X N) (K : Set E) (e : j+1+p=N) (α : Cochain (p+1) E)
    (c : ℕ → Chain (j+1) E) (β : Cochain p E) : Prop :=
  Gone X K (cob β - α) ∧ ∀ᶠ n in atTop, Van X K (m.A (j+1) e β n - c n)

def Dual (m : Track X N) (K : Set E) : Prop :=
  ∀ {j p : ℕ} (e : j+1+p=N) (α : Cochain (p+1) E) (c : ℕ → Chain (j+1) E),
    Datum m K e α c → ∃ β, Solves m K e α c β


variable {m : Track X N} {e : j+1+p=N}
    {α : Cochain (p+1) E} {β : Cochain p E} {c : ℕ → Chain (j+1) E}

lemma Datum.restrict (d : Datum m K e α c) (s : L ⊆ K) : Datum m L e α c :=
  ⟨d.closed.restrict s,d.inside,d.walk,d.rel.mono fun _ h => h.mono (compl_subset_compl.mpr s)⟩

lemma Solves.restrict (d : Solves m K e α c β) (s : L ⊆ K) : Solves m L e α c β :=
  ⟨d.1.restrict s,d.2.mono fun _ h => h.restrict s⟩

lemma Datum.thicken (d : Datum m K e α c) (ck : IsCompact K) :
    ∃ D, IsOpen D ∧ K ⊆ D ∧ Datum m D e α c := by
  obtain ⟨V,o,s,h⟩ := d.closed.B_off_near ck m (j:=j) (by omega)
  obtain ⟨i,q⟩ := eventually_atTop.mp (h.and d.rel)
  let r := fun n => boundary j (c n) - m.A j (by omega) α n
  let D := V ∩ (carrier (r i))ᶜ ∩ silence X (cob α)
  have op : IsOpen D := (o.inter (compact_carrier _).isClosed.isOpen_compl).inter (open_silence _ _)
  have sub : K ⊆ D := by
    intro x hx
    exact ⟨⟨s hx,fun u => (q i le_rfl).2.carrier_sub u hx⟩,d.closed hx⟩
  refine ⟨D,op,sub,⟨inter_subset_right,d.inside,d.walk,?_⟩⟩
  have ini : On Dᶜ (r i) := (on_carrier _).mono fun _ hy hd => hd.1.2 hy
  apply carry_off ini
  intro n hn
  have eq : r n - r (n+1) = -m.B j (by omega) (cob α) n := by
    unfold r
    rw [sub_sub_sub_comm,← map_sub,d.walk,m.A_move]
    abel
  rw [eq]
  exact (q n hn).1.neg.mono (compl_subset_compl.mpr fun _ hz => hz.1.1)

lemma Datum.compatible (d : Datum m K e α c) (ck : IsCompact K)
    (h : Solves m K e α c β) :
    ∃ b : ℕ → Chain (j+2) E, (∀ n, On X (b n)) ∧
      (∀ n, b n - b (n+1) = m.B (j+2) (by omega) β n) ∧
      ∀ᶠ n in atTop, On Kᶜ (m.A (j+1) e β n - c n - boundary (j+1) (b n)) := by
  obtain ⟨i,p⟩ := eventually_atTop.mp ((h.1.B_off ck m (j:=j+1) (by omega)).and h.2)
  obtain ⟨a,ha,q⟩ := (p i le_rfl).2
  obtain ⟨b,be,bi,bw⟩ := m.accumulate (by omega) β ha i
  refine ⟨b,bi,bw,?_⟩
  let r := fun n => m.A (j+1) e β n - c n - boundary (j+1) (b n)
  have ri : On Kᶜ (r i) := by unfold r; rwa [be]
  apply carry_off ri
  intro n hn
  have eq : r n - r (n+1) = m.B (j+1) (by omega) (cob β - α) n := by
    unfold r
    rw [sub_sub_sub_comm,← map_sub,bw,sub_sub_sub_comm (m.A _ _ _ n),d.walk,m.A_move,m.B_sub]
    abel
  rw [eq]
  exact (p n hn).1

end
end RouteEight.Duality

/-! ## DualPropagate -/

namespace RouteEight.Duality
noncomputable section
open scoped Classical Topology
open Set Filter Metric
open OMA.S_wp_hodge_conjecture
open CapChain (on_eq boundary_atom cap_boundary linear_in cap_in)
open RouteEight.Helpers (smooth_plus smooth_precompose)
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open LocalCap

variable {E : Type} [MetricSpace E] {X K L D : Set E} {p j s N : ℕ}

variable {m : Track X N} {e : j+1+p=N}
    {α : Cochain (p+1) E} {β : Cochain p E} {c : ℕ → Chain (j+1) E}

lemma Datum.step_solution (d : Datum m K e α c) (h : Gone X K (cob β - α))
    {i : ℕ} (v : Van X K (m.A (j+1) e β i - c i))
    (b : ∀ n ≥ i, On Kᶜ (m.B (j+1) (by omega) (cob β-α) n)) :
    Solves m K e α c β := by
  refine ⟨h,eventually_atTop.mpr ⟨i,?_⟩⟩
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => exact v
  | succ n hn ih =>
    have q := (Van.bd (m.B_in (p:=p) (j:=j+2) (by omega) β n) K).add (Van.off (b n hn) X)
    rw [m.B_sub,← d.walk n,← add_sub_assoc,← m.A_move e] at q
    rw [sub_sub_sub_comm] at q
    exact q.flip.plus ih

lemma Datum.rel_residual (d : Datum m K e α c) (ck : IsCompact K)
    (h : Gone X K (cob β - α)) :
    ∀ᶠ n in atTop, Rel X K (m.A (j+1) e β n - c n) := by
  filter_upwards [d.rel,h.A_off ck m (j:=j) (by omega)] with n a z
  refine ⟨(m.A_in _ _ n).sub (d.inside n),?_⟩
  rw [map_sub,m.A_bd]
  rw [m.A_sub] at z
  convert z.sub a using 1
  abel

lemma dual_empty (m : Track X N) : Dual m ∅ :=
  fun {_ _} _ _ _ _ => ⟨0,empty_subset _,Eventually.of_forall fun _ => Van.empty _ _⟩

lemma dual_shrink (m : Track X N) (ck : IsCompact K)
    (f : ∀ D, IsOpen D → K ⊆ D → ∃ S, K ⊆ S ∧ S ⊆ D ∧ Dual m S) : Dual m K := by
  intro j p e α c d
  obtain ⟨D,o,t,hd⟩ := d.thicken ck
  obtain ⟨S,s,g,pd⟩ := f D o t
  obtain ⟨β,b⟩ := pd e α c (hd.restrict g)
  exact ⟨β,b.restrict s⟩

end
end RouteEight.Duality

/-! ## DualUnion -/

namespace RouteEight.Duality
noncomputable section
open scoped Classical Topology
open Set Filter Metric
open OMA.S_wp_hodge_conjecture
open CapChain (on_eq boundary_atom cap_boundary linear_in cap_in)
open RouteEight.Helpers (smooth_plus smooth_precompose)
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open LocalCap

variable {E : Type} [MetricSpace E] {X K L D : Set E} {p j s N : ℕ}

structure Piece (m : Track X N) (K : Set E) (e : j+1+p=N) (α : Cochain (p+1) E)
    (c : ℕ → Chain (j+1) E) (β : Cochain p E) (b : ℕ → Chain (j+2) E) : Prop where
  near : Gone X K (cob β-α)
  inside : ∀ n, On X (b n)
  rel : ∀ᶠ n in atTop, On Kᶜ (m.A (j+1) e β n - c n - boundary (j+1) (b n))


variable {m : Track X N} {e : j+1+p=N}
    {α : Cochain (p+1) E} {β : Cochain p E} {c : ℕ → Chain (j+1) E}

variable {γ : Cochain p E} {a b : ℕ → Chain (j+2) E}

lemma Datum.piece (d : Datum m K e α c) (ck : IsCompact K) (dual : Dual m K) :
    ∃ β b, Piece m K e α c β b ∧ ∀ n, b n - b (n+1) = m.B (j+2) (by omega) β n := by
  obtain ⟨β,h⟩ := dual _ _ _ d
  obtain ⟨b,hb,w,t⟩ := d.compatible ck h
  exact ⟨β,b,⟨h.1,hb,t⟩,w⟩

lemma Piece.replace (h : Piece m K e α c β a) (ck : IsCompact K) {θ : Cochain p E}
    (g : Gone X K (θ-β)) : Piece m K e α c θ a := by
  have f := g.coboundary
  rw [cob_sub] at f
  refine ⟨f.join h.near,h.inside,?_⟩
  filter_upwards [h.rel,g.A_off ck m (j:=j+1) e] with n r t
  rw [m.A_sub] at t
  convert t.add r using 1
  abel

lemma Piece.patch (ck : IsCompact K) (cl : IsCompact L) (d : Datum m (K ∪ L) e α c)
    (h : Piece m K e α c β a) (g : Piece m L e α c γ b)
    (f : Gone X (K ∩ L) (β-γ))
    (v : ∀ᶠ n in atTop, Van X (K ∩ L) (a n-b n)) : ∃ θ, Solves m (K ∪ L) e α c θ := by
  obtain ⟨θ,u,w⟩ := f.patch ck.isClosed cl.isClosed
  have ho := h.replace ck u
  have go := g.replace cl w
  refine ⟨θ,ho.near.union go.near,?_⟩
  filter_upwards [ho.rel,go.rel,v] with n x y z
  obtain ⟨q,hq,t⟩ := z
  obtain ⟨r,_,hr,_,e',_⟩ := merge_fillers ck.isClosed cl.isClosed
    ((m.A_in _ θ n).sub (d.inside n)) (ho.inside n) (go.inside n) hq x y t
  exact ⟨r,hr,e'⟩

lemma Piece.delta_closed (h : Piece m K e α c β a) (g : Piece m L e α c γ b) :
    Gone X (K ∩ L) (cob (β-γ)) := by
  rw [cob_sub]
  exact (h.near.restrict inter_subset_left).join (g.near.restrict inter_subset_right).swap

lemma Piece.delta_rel (h : Piece m K e α c β a) (g : Piece m L e α c γ b) :
    ∀ᶠ n in atTop, On (K ∩ L)ᶜ (boundary (j+1) (a n - b n) - m.A (j+1) e (β-γ) n) := by
  filter_upwards [h.rel,g.rel] with n u w
  rw [map_sub,m.A_sub]
  convert (w.mono (compl_subset_compl.mpr (inter_subset_right : K ∩ L ⊆ L))).sub
    (u.mono (compl_subset_compl.mpr inter_subset_left)) using 1
  abel


theorem Dual.union [Zero E] (atlas : Atlas X N) (ck : IsCompact K) (cl : IsCompact L)
    (s : K ⊆ X) (dk : Dual m K) (dl : Dual m L) (di : Dual m (K ∩ L)) :
    Dual m (K ∪ L) := by
  intro j p e α c d
  obtain ⟨β,a,h,aw⟩ := (d.restrict subset_union_left).piece ck dk
  obtain ⟨γ,b,g,bw⟩ := (d.restrict subset_union_right).piece cl dl
  have ci := ck.inter_right cl.isClosed
  have si : K ∩ L ⊆ X := inter_subset_left.trans s
  have hi := h.delta_closed g
  have hr := h.delta_rel g
  cases p with
  | zero =>
    change j+1=N at e
    subst N
    have ge : Gone X (K ∩ L) (β-γ) := by
      refine m.detect_zero atlas si hi ?_
      filter_upwards [hr] with n z
      exact (Van.off z X).flip.plus (Van.bd ((h.inside n).sub (g.inside n)) _)
    apply h.patch ck cl d g ge
    filter_upwards [hr,ge.A_off ci m (j:=j+1) rfl] with n z m0
    apply atlas.high ci si (j+1) (by omega)
    refine ⟨(h.inside n).sub (g.inside n),?_⟩
    simpa only [sub_add_cancel] using z.add m0
  | succ p =>
    have q : j+1+1+p=N := by omega
    have w : Datum m (K ∩ L) q (β-γ) (fun n => a n-b n) := by
      refine ⟨hi,fun n => (h.inside n).sub (g.inside n),?_,hr⟩
      intro n
      rw [sub_sub_sub_comm,aw,bw,m.B_sub]
    obtain ⟨δ,gd,v⟩ := di q _ _ w
    have h' : Piece m K e α c (β - cob δ) (fun n => a n - m.A (j+2) q δ n) := by
      refine ⟨?_,fun n => (h.inside n).sub (m.A_in _ _ _),?_⟩
      · rw [cob_sub,cob_cob,sub_zero]
        exact h.near
      filter_upwards [h.rel] with n hn
      rw [m.A_sub,map_sub,m.A_bd]
      convert hn using 1
      abel
    apply h'.patch ck cl d g
    · rw [sub_right_comm]
      exact gd.swap
    filter_upwards [v] with n vn
    rw [sub_right_comm]
    exact vn.flip

end
end RouteEight.Duality

/-! ## DualBox -/

namespace RouteEight.Duality
noncomputable section
open scoped Classical Topology
open Set Filter Metric
open OMA.S_wp_hodge_conjecture
open CapChain (on_eq boundary_atom cap_boundary linear_in cap_in)
open RouteEight.Helpers (smooth_plus smooth_precompose)
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open LocalCap

variable {E : Type} [MetricSpace E] {X K L D : Set E} {p j s N : ℕ}

lemma Track.local_dual (m : Track X N) (ck : IsCompact K) (t : (K ∩ X).Nonempty)
    (f : Facts N X K)
    (prim : ∀ {q : ℕ} {α : Cochain (q+1) E}, Gone X K (cob α) →
      ∃ β, Gone X K (cob β-α)) : Dual m K := by
  intro j p e α c d
  obtain ⟨β,h⟩ := prim d.closed
  cases p with
  | succ p =>
    refine ⟨β,h,?_⟩
    exact (d.rel_residual ck h).mono fun n r => f.off j (by omega) _ r
  | zero =>
    change j+1=N at e
    subst N
    obtain ⟨x,hx,sx⟩ := t
    obtain ⟨i,g⟩ := eventually_atTop.mp
      ((d.rel_residual ck h).and (h.B_off ck m (j:=j+1) (by omega)))
    have rel := Rel.cycle (m.t i) (show boundary j (m.T i) = 0 from m.z i) K
    have nz : ¬ Van X K (m.T i) := fun v => m.live i x sx (v.at_point hx)
    obtain ⟨r,hr⟩ := f.rank j (m.T i) rel nz _ (g i le_rfl).1
    refine ⟨β-r • wt 0, d.step_solution ?_ (i:=i) ?_ ?_⟩
    · rwa [cob_sub,cob_const,sub_zero]
    · rw [m.A_sub]
      have eq : m.A (j+1) rfl (r • wt 0) i = r • m.T i := cap_const r _
      rw [eq,sub_right_comm]
      exact hr
    intro n hn
    rw [cob_sub,cob_const,sub_zero]
    exact (g n hn).2

theorem Track.box [Zero E] (m : Track X N) (w : Window X (Fin N → ℝ))
    (l r : Fin N → ℝ) : Dual m (w.box l r) := by
  by_cases b : l ≤ r
  · have t : w.g l ∈ w.box l r := ⟨l,left_mem_Icc.mpr b,rfl⟩
    refine m.local_dual (w.box_compact _ _) ⟨_,t,(w.hits _).1⟩ ?_ (box_primitive w b)
    simpa only [Fintype.card_fin] using w.box_facts b
  rw [Window.box,Icc_eq_empty b,image_empty]
  exact dual_empty _

end
end RouteEight.Duality

/-! ## DualCompact -/

namespace RouteEight.Duality
noncomputable section
open scoped Classical Topology
open Set Filter Metric
open OMA.S_wp_hodge_conjecture
open CapChain (on_eq boundary_atom cap_boundary linear_in cap_in)
open RouteEight.Helpers (smooth_plus smooth_precompose)
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open LocalCap

variable {E : Type} [MetricSpace E] {X K L D : Set E} {p j s N : ℕ}

variable [Zero E]

lemma Track.grow (m : Track X N) (atlas : Atlas X N) (h : IsCompact K)
    (P : Set E → Prop) (emp : P ∅)
    (step : ∀ D : Set E, IsOpen D → K ⊆ D →
      ∀ x ∈ K, ∃ B ∈ 𝓝[K] x, IsCompact B ∧ B ⊆ D ∧ B ⊆ X ∧ Dual m B ∧
        ∀ T, IsCompact T → T ⊆ X → P T → Dual m (T ∩ B) ∧ P (T ∪ B)) :
    Dual m K := by
  apply dual_shrink m h
  intro D op kd
  let Q := fun T : Set E => IsCompact T ∧ T ⊆ D ∧ T ⊆ X ∧ Dual m T ∧ P T
  have f (x) (hx : x ∈ K) : ∃ B ∈ 𝓝[K] x, ∀ T, Q T → Q (T ∪ B) := by
    obtain ⟨B,n,cB,sB,bx,hB,v⟩ := step D op kd x hx
    refine ⟨B,n,?_⟩
    rintro T ⟨cT,sT,tx,hT,pT⟩
    obtain ⟨i,p⟩ := v T cT tx pT
    exact ⟨cT.union cB,union_subset sT sB,union_subset tx bx,
      Dual.union atlas cT cB tx hT hB i,p⟩
  obtain ⟨B,s,_,d,_,v,_⟩ :=
    compact_fold h Q ⟨isCompact_empty,empty_subset _,empty_subset _,dual_empty _,emp⟩ f
  exact ⟨B,s,d,v⟩

lemma Track.window (m : Track X N) (atlas : Atlas X N) (w : Window X (Fin N → ℝ))
    (h : IsCompact K) (s : K ⊆ w.dom) : Dual m K := by
  let P := fun T : Set E => ∀ a b, Dual m (T ∩ w.box a b)
  have emp : P ∅ := fun _ _ => by rw [empty_inter]; exact dual_empty _
  intro j p e α u v
  refine m.grow atlas h P emp ?_ e α u v
  intro D op kd x hx
  obtain ⟨a,b,_,nb,sb⟩ := w.basis (s hx) (op.mem_nhds (kd hx))
  refine ⟨_,nhdsWithin_mono x (s.trans inter_subset_left) nb,w.box_compact a b,sb,
    w.image_x _,m.box w a b,?_⟩
  intro T cT tx pT
  refine ⟨pT a b,?_⟩
  intro c d
  rw [union_inter_distrib_right,w.box_inter]
  refine Dual.union atlas (cT.inter_right (w.box_compact c d).isClosed) (w.box_compact _ _)
    (inter_subset_left.trans tx) (pT c d) (m.box w _ _) ?_
  rw [inter_assoc,w.box_inter]
  exact pT _ _

theorem Track.dual (m : Track X N) (atlas : Atlas X N) (ck : IsCompact K) (s : K ⊆ X) :
    Dual m K := by
  intro j p e α u v
  refine m.grow atlas ck (fun _ => True) trivial ?_ e α u v
  intro D o kd x hx
  obtain ⟨w,hw⟩ := atlas x (s hx)
  obtain ⟨a,b,_,nb,sb⟩ := w.basis hw (o.mem_nhds (kd hx))
  refine ⟨_,nhdsWithin_mono x s nb,w.box_compact a b,sb,w.image_x _,m.box w a b,?_⟩
  intro T cT _ _
  exact ⟨m.window atlas w (cT.inter_right (w.box_compact a b).isClosed)
    (inter_subset_right.trans (w.box_dom _ _)),trivial⟩

end
end RouteEight.Duality

/-! ## DualClose -/

namespace RouteEight.Duality
noncomputable section
open scoped Classical Topology
open Set Filter Metric
open OMA.S_wp_hodge_conjecture
open CapChain (on_eq boundary_atom cap_boundary linear_in cap_in)
open RouteEight.Helpers (smooth_plus smooth_precompose)
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open LocalCap

variable {E : Type} [MetricSpace E] {X K L D : Set E} {p j s N : ℕ}

def Cocycle (X : Set E) (α : Cochain p E) := ∀ b, On X b → α (boundary p b) = 0

variable {α β : Cochain p E} {z : Chain N E}

lemma Cocycle.zero (X : Set E) (p : ℕ) : Cocycle X (0 : Cochain p E) := fun _ _ => rfl

lemma Cocycle.mono (h : Cocycle X α) (s : K ⊆ X) : Cocycle K α :=
  fun _ hb => h _ (hb.mono s)

lemma Cocycle.sub (h : Cocycle X α) (k : Cocycle X β) : Cocycle X (α-β) :=
  fun b hb => by rw [LinearMap.sub_apply,h _ hb,k _ hb,sub_zero]

lemma Cocycle.silent (h : Cocycle X α) (K : Set E) : Gone X K (cob α) :=
  (Silent.near (fun _ hb => h _ (hb.mono inter_subset_left)) isOpen_univ).restrict (subset_univ _)

lemma Cocycle.bounds (h : Cocycle X α) {c : Chain p E} (f : Fills X c) : α c = 0 := by
  obtain ⟨b,hb,rfl⟩ := f
  exact h b hb

lemma Cocycle.equal (h : Cocycle X α) {c a : Chain p E} (f : Fills X (c-a)) :
    α c = α a := sub_eq_zero.mp ((map_sub _ _ _).symm.trans (h.bounds f))

lemma cap_kill (e : j+p=N) (h : ∀ c, On X c → α c = 0) (t : On X z) :
    cap j e α z = 0 := by
  have a : hit p j e α z = (0 : Chain N E →ₗ[ℚ] Chain j E) z := by
    apply on_eq
    intro s hs
    rw [hit_one,h _ (On.atom _ (fun _ => t s hs _)),zero_smul]
    rfl
  rw [cap,a,LinearMap.zero_apply,smul_zero]

lemma Cocycle.caps (h : Cocycle X α) (e : j+p=N) (hz : Fills X z) :
    Fills X (cap j e α z) := by
  obtain ⟨w,hw,rfl⟩ := hz
  rw [cap_move,cap_kill _ (X:=X) (α:=cob α) h hw,smul_zero,add_zero]
  exact Fills.bd ((cap_in_set _ _ hw).scale _)

lemma Cocycle.caps_sub (h : Cocycle X α) (e : j+p=N) {w : Chain N E} (hz : Fills X (z-w)) :
    Fills X (cap j e α z - cap j e α w) := by
  simpa only [cap,map_sub,smul_sub] using h.caps e hz

lemma Cocycle.cycle (h : Cocycle X α) (e : j+p=N) (t : On X z) (u : IsCycle z) :
    IsCycle (cap j e α z) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j _ = 0
    rw [cap_bd e α z u]
    exact cap_kill _ h t

lemma van_global (h : Van X X z) (a : On X z) : Fills X z := by
  obtain ⟨w,hw,v⟩ := h
  have e := (a.sub hw.bd).both v
  rw [inter_compl_self] at e
  exact ⟨w,hw,(sub_eq_zero.mp e.empty).symm⟩

lemma fill_difference {c u v : Chain p E} (b : Fills X (c-u)) (a : Fills X (u-v)) :
    Fills X (c-v) := by simpa only [sub_add_sub_cancel] using b.add a

lemma fill_reverse {c u : Chain p E} (b : Fills X (c-u)) : Fills X (u-c) := by
  simpa only [zero_sub,neg_sub] using (Fills.zero X).sub b

open SmallChainsProof.W863SupportClasses

lemma extend_near (h : Gone X X (cob α)) : ∃ β, Cocycle X β ∧ Gone X X (β-α) := by
  let O := fun U : neighborhoods X (cob α) => U.val
  let S := small p O
  let B := supportedChains (p+1) X
  let M := S.prod B
  let F := (LinearMap.fst ℚ (Chain p E) (Chain (p+1) E)) +
    (boundary p).comp (LinearMap.snd ℚ _ _)
  let L := α.comp (LinearMap.fst ℚ (Chain p E) (Chain (p+1) E))
  have kernel (x) (hx : x ∈ M) (e : F x = 0) : L x = 0 := by
    change x.1 + boundary p x.2 = 0 at e
    have f : Fills X x.1 :=
      ⟨-x.2,((On.mem _ _).mp hx.2).neg,by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left e).symm⟩
    exact small_fill_zero (O:=O) (K:=X) Subset.rfl (fun U => U.property.1) (quiet_cover h)
      (fun U => U.property.2) hx.1 f
  obtain ⟨β,t⟩ := factor_on M F L kernel
  refine ⟨β,?_,?_⟩
  · intro b hb
    have e := t (0,b) ⟨S.zero_mem,(On.mem _ _).mpr hb⟩
    change α 0 = β (0 + boundary p b) at e
    rw [map_zero,zero_add] at e
    exact e.symm
  intro x hx
  obtain ⟨U,ou,ux,q⟩ := silent_nbhd (h hx)
  refine Silent.at_pt ?_ ou ux
  intro c hc
  have sc : c ∈ S := (mem_small _ _).mpr fun _ hs => ⟨⟨U,ou,q⟩,fun y => (hc.support hs y).2⟩
  have a := t (c,0) ⟨sc,B.zero_mem⟩
  change α c = β (c + boundary p 0) at a
  rw [map_zero,add_zero] at a
  rw [LinearMap.sub_apply,a,sub_self]

end
end RouteEight.Duality

/-! ## DualGlobal -/

namespace RouteEight.Duality
noncomputable section
open scoped Classical Topology
open Set Filter Metric
open OMA.S_wp_hodge_conjecture
open CapChain (on_eq boundary_atom cap_boundary linear_in cap_in)
open RouteEight.Helpers (smooth_plus smooth_precompose)
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open LocalCap

variable {E : Type} [MetricSpace E] {X K L D : Set E} {p j s N : ℕ}

lemma Track.equivalent (m : Track X N) (n : ℕ) : Fills X (m.T 0 - m.T n) := by
  induction n with
  | zero => rw [sub_self]; exact Fills.zero _
  | succ n ih => exact fill_difference ih ⟨_,m.W_in n,m.W_bd n⟩

lemma from_cycle [Zero E] (atlas : Atlas X (N+1)) (cx : IsCompact X) (pc : IsPreconnected X)
    {t : Chain (N+1) E} (h : On X t) (z : IsCycle t) (f : ¬ Fills X t) :
    ∃ m : Track X (N+1), m.T 0 = t := by
  let T := fun n => (subdivision (N+1))^[n] t
  have ht (n) : On X (T n) := iterate_inside n t h
  have zt (n) : IsCycle (T n) := iterate_cycle n t z
  have ft (n) : ¬ Fills X (T n) := fun y =>
    f (Fills.plus (iterate_filling n t h z) y)
  refine ⟨⟨T,ht,zt,?_,?_,?_⟩,rfl⟩
  · exact fun n => atlas.nonzero cx pc (ht n) (zt n) (ft n)
  · exact fun _ pos => eventually_atTop.mpr (eventually_diameter _ pos)
  intro n
  exact (Function.iterate_succ_apply' _ _ _).symm

lemma pointwise_zero {α : Cochain p E} {a : Chain p E}
    (h : Gone X X α) (oa : On X a) :
    ∀ᶠ n in atTop, α ((subdivision p)^[n] a) = 0 := by
  let O := fun U : neighborhoods X α => U.val
  obtain ⟨i,u⟩ := eventually_subordinate a O (fun U => U.property.1)
    (fun _ hs y => mem_iUnion.mp (quiet_cover h (oa.support hs y)))
  exact eventually_atTop.mpr ⟨i,fun n hn =>
    zero_small (O:=O) (fun U => U.property.2) (iterate_inside n a oa) (u n hn)⟩

lemma Track.surject [Zero E] (m : Track X N) (atlas : Atlas X N) (cx : IsCompact X)
    (e : j+1+p=N) {c : Chain (j+1) E} (hc : On X c) (zc : IsCycle c) :
    ∃ α : Cochain p E, Cocycle X α ∧ Fills X (cap (j+1) e α (m.T 0) - c) := by
  have z (i : ℕ) : m.B (j+1) (p:=p+1) (by omega) 0 i = 0 := by
    rw [Track.B,cap_kill _ (X:=X) (fun _ _ => rfl) (m.W_in i),smul_zero]
  have d : Datum m X e 0 (fun _ => c) := by
    refine ⟨(Cocycle.zero _ _).silent _,fun _ => hc,?_,?_⟩
    · intro n
      rw [sub_self,z]
    apply Eventually.of_forall
    intro n
    rw [show boundary j c = 0 from zc,Track.A,
      cap_kill _ (X:=X) (fun _ _ => rfl) (m.t n),sub_zero]
    exact On.zero _
  obtain ⟨β,s,v⟩ := m.dual atlas cx Subset.rfl e _ _ d
  rw [sub_zero] at s
  obtain ⟨α,cl,g⟩ := extend_near s
  obtain ⟨n,vn,w⟩ := (v.and (g.A_off cx m e)).exists
  rw [m.A_sub] at w
  have u := (Van.off w X).join vn
  exact ⟨α,cl,fill_difference (cl.caps_sub e (m.equivalent n))
    (van_global u ((m.A_in e α n).sub hc))⟩

lemma Track.inject_positive [Zero E] (m : Track X N) (atlas : Atlas X N)
    (cx : IsCompact X) (e : j+(p+1)=N)
    {α : Cochain (p+1) E} (h : Cocycle X α)
    (f : Fills X (cap j e α (m.T 0))) {a : Chain (p+1) E} (ha : On X a) (za : IsCycle a) :
    α a = 0 := by
  obtain ⟨w,hw,u⟩ := f
  obtain ⟨c,v,ic,wc⟩ := m.accumulate (by omega) α hw 0
  have r (n : ℕ) : boundary j (c n) = m.A j e α n := by
    induction n with
    | zero => rw [v]; exact u
    | succ n ih =>
      have g := m.A_move e α n
      have t : m.B j (by omega) (cob α) n = 0 := by
        rw [Track.B,cap_kill _ (X:=X) (α:=cob α) h (m.W_in n),smul_zero]
      rw [t,add_zero,← wc n,map_sub,ih] at g
      exact (sub_right_inj.mp g).symm
  have d : Datum m X (show j+1+p=N by omega) α c := by
    refine ⟨h.silent _,ic,wc,Eventually.of_forall fun n => ?_⟩
    rw [r,sub_self]
    exact On.zero _
  obtain ⟨β,u,_⟩ := m.dual atlas cx Subset.rfl _ _ _ d
  obtain ⟨n,hn⟩ := (pointwise_zero u ha).exists
  obtain ⟨_,s,v⟩ := iterate_representative n a ha za
  rw [h.equal v]
  rw [LinearMap.sub_apply,cob,LinearMap.comp_apply,show boundary p _ = 0 from s,map_zero,
    zero_sub,neg_eq_zero] at hn
  exact hn

end
end RouteEight.Duality

/-! ## DualBase -/

namespace RouteEight.Duality
noncomputable section
open scoped Classical Topology
open Set Filter Metric
open OMA.S_wp_hodge_conjecture
open CapChain (on_eq boundary_atom cap_boundary linear_in cap_in)
open RouteEight.Helpers (smooth_plus smooth_precompose)
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open LocalCap

variable {E : Type} [MetricSpace E] {X K L D : Set E} {p j s N : ℕ}

lemma Track.inject_zero [Zero E] (m : Track X N) (atlas : Atlas X N)
    {α : Cochain 0 E} (h : Cocycle X α)
    (f : Fills X (cap N rfl α (m.T 0))) {a : Chain 0 E} (ha : On X a) :
    α a = 0 := by
  have g : Gone X X α := by
    refine m.detect_zero atlas Subset.rfl (h.silent _) (Eventually.of_forall fun n => ?_)
    have v := (fill_reverse (h.caps_sub (j:=N) rfl (m.equivalent n))).plus f
    obtain ⟨w,hw,e⟩ := v
    exact ⟨w,hw,by rw [e,Track.A,sub_self]; exact On.zero _⟩
  obtain ⟨n,q⟩ := (pointwise_zero g ha).exists
  have t := iterate_filling n a ha (show IsCycle a from trivial)
  exact (h.equal t).trans q

lemma Track.inject [Zero E] (m : Track X N) (atlas : Atlas X N) (cx : IsCompact X)
    (e : j+p=N) {α : Cochain p E} (h : Cocycle X α)
    (f : Fills X (cap j e α (m.T 0))) {a : Chain p E} (ha : On X a) (za : IsCycle a) :
    α a = 0 := by
  cases p with
  | zero =>
    change j=N at e
    subst j
    exact m.inject_zero atlas h f ha
  | succ p => exact m.inject_positive atlas cx e h f ha za

lemma track_for {n d : ℕ} {S : Set (HSpace n)} (sm : SmoothProj n d S) (pos : 0 < d)
    {t : Chain N (HSpace n)} (e : N=2*d) (h : On S t) (z : IsCycle t) (f : ¬ Fills S t) :
    Atlas S N ∧ ∃ m : Track S N, m.T 0 = t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [show 2*(k+1)=2*k+2 by omega] at e
  subst N
  have a := complex_atlas sm
  exact ⟨a,from_cycle a (projective_compact sm.1) sm.2.1.isPreconnected h z f⟩

theorem cap_duality {n d : ℕ} {S : Set (HSpace n)} (sm : SmoothProj n d S) (pos : 0 < d)
    {t : Chain N (HSpace n)} (e : N=2*d) (h : On S t) (z : IsCycle t) (f : ¬ Fills S t)
    (q : j+1+p=N) :
    (∀ c, On S c → IsCycle c →
       ∃ α : Cochain p (HSpace n), Cocycle S α ∧ Fills S (cap (j+1) q α t-c)) ∧
    (∀ α : Cochain p (HSpace n), Cocycle S α → Fills S (cap (j+1) q α t) →
      ∀ a, On S a → IsCycle a → α a = 0) := by
  obtain ⟨a,m,rfl⟩ := track_for sm pos e h z f
  exact ⟨fun _ hc zc => m.surject a (projective_compact sm.1) q hc zc,
    fun _ h f _ hb zb => m.inject a (projective_compact sm.1) q h f hb zb⟩

end
end RouteEight.Duality

/-! ## DualSupport -/

namespace RouteEight.Duality
noncomputable section
open scoped Classical Topology
open Set Filter Metric
open OMA.S_wp_hodge_conjecture
open CapChain (on_eq boundary_atom cap_boundary linear_in cap_in)
open RouteEight.Helpers (smooth_plus smooth_precompose)
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open LocalCap

variable {E : Type} [MetricSpace E] {X K L D : Set E} {p j s N : ℕ}

open SmallChainsProof.W863SupportClasses

lemma exact_from_cycles (α : Cochain (p+1) E)
    (h : ∀ a, On X a → IsCycle a → α a = 0) :
    ∃ β : Cochain p E, ∀ a, On X a → α a = cob β a := by
  obtain ⟨β,u⟩ := factor_on (supportedChains (p+1) X) (boundary p) α
    (fun a ha za => h a ((On.mem _ _).mp ha) za)
  exact ⟨β,fun a ha => u a ((On.mem _ _).mpr ha)⟩

lemma cob_closed (α : Cochain p E) (X : Set E) : Cocycle X (cob α) := by
  intro b _
  rw [cob,LinearMap.comp_apply,bd_bd,map_zero]

lemma Track.local_support (m : Track X N) (cx : IsCompact X)
    (e : j+(p+1)=N) (hK : IsClosed K) (hD : IsOpen D) (kd : K ⊆ D)
    {α : Cochain (p+1) E} (cl : Cocycle X α)
    (h : ∀ a, On (X \ K) a → IsCycle a → α a = 0) :
    ∃ a, On (X ∩ D) a ∧ IsCycle a ∧ Fills X (m.A j e α 0 - a) := by
  obtain ⟨β,u⟩ := exact_from_cycles α h
  let γ := α - cob β
  have clg : Cocycle X γ := cl.sub (cob_closed β X)
  have s : Silent X Kᶜ γ := by
    intro a ha
    exact sub_eq_zero.mpr (u a ha)
  have y : X ∩ Dᶜ ⊆ Kᶜ := fun _ h hk => h.2 (kd hk)
  have g := (s.near hK.isOpen_compl).restrict y
  obtain ⟨n,b⟩ := (g.A_off (cx.inter_right hD.isClosed_compl) m e).exists
  have on := m.A_in e γ n
  refine ⟨_,on.both ((on.both b).mono fun _ hx => by
    by_contra h'
    exact hx.2 ⟨hx.1,h'⟩),clg.cycle e (m.t n) (m.z n),
    fill_difference ?_ (clg.caps_sub e (m.equivalent n))⟩
  unfold γ
  rw [Track.A,cap_sub,sub_sub_cancel]
  exact ⟨_,m.A_in (j:=j+1) (by omega) β 0,m.A_bd _ _ _⟩

open RouteEight.Bertini

theorem smooth_support {n d k : ℕ} {S Y : Set (HSpace n)}
    (sm : SmoothProj n d S) (sy : SmoothProj n k Y) (ys : Y ⊆ S)
    (m : Track S N) (e : j+(p+1)=N) {α : Cochain (p+1) (HSpace n)} (cl : Cocycle S α)
    (h : ∀ a, On (S \ Y) a → IsCycle a → α a = 0) :
    moved S Y (m.A j e α 0) := by
  obtain ⟨U,V,_,ov,xu,yv,move⟩ := tube_move (j:=j) sm sy ys
  obtain ⟨a,ha,za,b⟩ := m.local_support (projective_compact sm.1) e
    (projective_compact sy.1).isClosed ov yv cl h
  exact move _ (m.A_in _ _ _) ⟨a,ha.mono inter_subset_right,za,b.mono xu⟩

end
end RouteEight.Duality

/-! ## DualTop -/

namespace RouteEight.Duality
noncomputable section
open scoped Classical Topology
open Set Filter Metric
open OMA.S_wp_hodge_conjecture
open CapChain (on_eq boundary_atom cap_boundary linear_in cap_in)
open RouteEight.Helpers (smooth_plus smooth_precompose)
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision
open LocalCap

variable {E : Type} [MetricSpace E] {X K L D : Set E} {p j s N : ℕ}

open SmallChainsProof.W863SupportClasses
lemma separate {c : Chain j E} (h : ∀ α : Cochain j E, Cocycle X α → α c = 0) :
    Fills X c := by
  let B := (supportedChains (j+1) X).map (boundary j)
  have m : c ∈ B := by
    by_contra hc
    obtain ⟨α,q,u⟩ := Submodule.exists_le_ker_of_notMem hc
    exact q (h α fun b hb => u ⟨b,(On.mem _ _).mpr hb,rfl⟩)
  obtain ⟨b,hb,e⟩ := m
  exact ⟨b,(On.mem _ _).mp hb,e⟩


open RouteEight.Bertini

structure Fundamental {n N : ℕ} (S : Set (HSpace n)) (w : Chain N (HSpace n))
    (d : ℕ) : Prop where
  sm : SmoothProj n d S
  pos : 0 < d
  deg : N = 2*d
  on : On S w
  cyc : IsCycle w
  live : ¬ Fills S w

variable {n d k : ℕ} {S Z : Set (HSpace n)} {w : Chain N (HSpace n)}

lemma has_top (sm : SmoothProj n d S) (pos : 0 < d) (deg : N=2*d) :
    ∃ w : Chain N (HSpace n), Fundamental S w d := by
  obtain ⟨w,h,_,z,f⟩ := smooth_fundamental sm pos deg
  exact ⟨w,sm,pos,deg,h,z,f⟩


lemma Fundamental.dual (hw : Fundamental S w d) (e : j+p=N) (pos : 0 < j)
    {c : Chain j (HSpace n)} (hc : On S c) (zc : IsCycle c) :
    ∃ α : Cochain p (HSpace n), Cocycle S α ∧ Fills S (cap j e α w-c) := by
  cases j with
  | zero => omega
  | succ j => exact (cap_duality hw.sm hw.pos hw.deg hw.on hw.cyc hw.live e).1 c hc zc


end
end RouteEight.Duality

open OMA.S_wp_hodge_conjecture Module RouteEight.Duality LocalCap

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R2_H2_R2_H1_R1_H3_R1_H3_R1.H2 := by
  intro n d X sm E B A S Q pair k l total lt
  have pos : 0 < d := by omega
  have deg : 2*l+2*k=2*d := by omega
  obtain ⟨w,top⟩ := has_top sm pos deg
  refine ⟨w,top.on,top.cyc,?_⟩
  intro f hf
  let α := f.comp (B k).mkQ
  have closed : Cocycle X α := by
    intro b hb
    have mem : boundary (2*k) b ∈ B k := Submodule.subset_span ⟨b,hb,rfl⟩
    unfold α
    rw [LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero (B k)).mpr mem,map_zero]
  have compare (z : Chain (2*l+2*k) E) : pair k l z f =
      (B l).mkQ (hit (2*k) (2*l) rfl α z) := by
    unfold pair
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => rw [map_add,LinearMap.add_apply,hu,hv,map_add,map_add]
    | single s a =>
      rw [show Finsupp.single s a = a • Finsupp.single s (1:ℚ) by simp,
        map_smul,LinearMap.smul_apply,map_smul,map_smul,hit_one,map_smul]
      rw [Finsupp.linearCombination_single,one_smul]
      rfl
  have fills : Fills X (cap (2*l) (p:=2*k) rfl α w) := by
    have zero : (B l).mkQ (cap (2*l) (p:=2*k) rfl α w) = 0 := by
      rw [cap,map_smul,← compare,hf,smul_zero]
    have mem : cap (2*l) (p:=2*k) rfl α w ∈ B l :=
      (Submodule.Quotient.mk_eq_zero (B l)).mp zero
    apply RouteEight.Duality.separate
    intro β hβ
    have kills : B l ≤ LinearMap.ker β := by
      apply Submodule.span_le.mpr
      rintro v ⟨b,hb,rfl⟩
      exact LinearMap.mem_ker.mpr (hβ b hb)
    exact LinearMap.mem_ker.mp (kills mem)
  obtain ⟨atlas,track,eq⟩ := track_for sm pos deg top.on top.cyc top.live
  rw [← eq] at fills
  have vanish : A X k ≤ LinearMap.ker α := by
    apply Submodule.span_le.mpr
    rintro c (⟨b,hb,rfl⟩ | ⟨Y,sub,_,hc,cyc⟩)
    · exact LinearMap.mem_ker.mpr (closed b hb)
    · exact LinearMap.mem_ker.mpr (track.inject atlas (projective_compact sm.1)
        rfl closed fills (fun s hs x => sub (hc s hs x)) cyc)
  rintro x ⟨c,hc,rfl⟩
  exact LinearMap.mem_ker.mp (vanish hc)
