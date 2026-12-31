import OMAReductions.R_wp_hodge_conjecture_R1_H3_R2_H2_R1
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
# Smooth simultaneous linear sections and a fundamental cycle

Choose a smooth connected hyperplane section and a top nonboundary on it.
Independently iterate the section theorem, writing the successive cuts as
a single matrix of linear forms. All intermediate dimensions are positive.

-- Credit: @drdedge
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

open OMA.S_wp_hodge_conjecture
open Set
open scoped BigOperators
namespace SmoothFlag
open RouteEight.Bertini

/-- The cutting rows are defined on the original ambient space, including
when they are selected after cutting to a smaller source. -/
theorem linear_section {n d r : ℕ} {X : Set (HSpace n)}
    (sm : SmoothProj n d X) (hr : r < d) :
    ∃ (Y : Set (HSpace n)) (L : Fin r → Row (n+1)),
      SmoothProj n (d-r) Y ∧ Y ⊆ X ∧
      ∀ z : HChartSpace (n+1), z ≠ 0 →
        (projPt z ∈ Y ↔ projPt z ∈ X ∧ ∀ i, L i z = 0) := by
  induction r with
  | zero =>
    refine ⟨X, Fin.elim0, by simpa using sm, Subset.rfl, ?_⟩
    intro z _
    simp
  | succ r ih =>
    obtain ⟨Y,L,sy,sub,iff⟩ := ih (by omega)
    have s : SmoothProj n (d - (r+1) + 1) Y := by
      rwa [show d - (r+1) + 1 = d-r by omega]
    obtain ⟨l,sl⟩ := one_cut s (by omega)
    refine ⟨cut Y l, Fin.cons l L, sl, (cut_sub Y l).trans sub, ?_⟩
    intro z hz
    rw [cut_pt sy.1 _ hz, iff z hz]
    constructor
    · rintro ⟨⟨hx,hL⟩,hl⟩
      refine ⟨hx, ?_⟩
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using hl
      · simpa only [Fin.cons_succ] using hL j
    · rintro ⟨hx,ha⟩
      exact ⟨⟨hx,fun j => by simpa only [Fin.cons_succ] using ha j.succ⟩,
        by simpa only [Fin.cons_zero] using ha 0⟩
end SmoothFlag

open OMA.S_wp_hodge_conjecture
open Set
open scoped BigOperators

namespace SmoothFlag
open RouteEight.Bertini
theorem coefficient_section {n d r : ℕ} {X : Set (HSpace n)}
    (sm : SmoothProj n d X) (hr : r < d) :
    ∃ A : Fin r → Fin (n+1) → ℂ,
      SmoothProj n (d-r)
        (X \ {x ∈ X | ∃ z, z ≠ 0 ∧ projPt z = x ∧
          (fun i => ∑ j, A i j * z j) ≠ 0}) := by
  obtain ⟨Y,L,sy,sub,cut⟩ := linear_section sm hr
  refine ⟨fun i => coefficients (L i), ?_⟩
  suffices Y = X \ {x ∈ X | ∃ z, z ≠ 0 ∧ projPt z = x ∧
        (fun i => ∑ j, coefficients (L i) j * z j) ≠ 0} by
    rwa [← this]
  ext x
  constructor
  · intro hx
    refine ⟨sub hx, ?_⟩
    rintro ⟨_,z,hz,rfl,h⟩
    apply h
    funext i
    rw [coefficients_eval]
    exact ((cut z hz).mp hx).2 i
  · rintro ⟨hx,h⟩
    obtain ⟨_,_,mem⟩ := sm.1
    obtain ⟨z,hz,rfl,_⟩ := (mem _).mp hx
    refine (cut z hz).mpr ⟨hx, ?_⟩
    intro i
    by_contra bad
    apply h
    refine ⟨hx,z,hz,rfl,fun e => bad ?_⟩
    simpa only [coefficients_eval,Pi.zero_apply] using congrFun e i
end SmoothFlag


open OMA.S_wp_hodge_conjecture RouteEight.Bertini
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R2_H2_R1.H1 := by
  intro n d k hk kd X sm
  let p := 2*(d-1)-2*k
  have eq : 2*k+p = 2*(d-1) := by dsimp [p]; omega
  have s : SmoothProj n (d-1+1) X := by rwa [show d-1+1=d by omega]
  obtain ⟨L,sy⟩ := one_cut s (by omega)
  obtain ⟨t,ht,st,zt,nt⟩ := smooth_fundamental sy (by omega) eq
  by_cases small : 2*k < d
  · exact ⟨p,eq,cut X L,∅,cut_sub X L,Set.empty_subset _,sy,⟨coefficients L,cut_eq X L⟩,
      Or.inl ⟨small,rfl⟩,t,ht,st,zt,nt⟩
  let m := 2*k-d
  obtain ⟨A,sa⟩ := SmoothFlag.coefficient_section sm (r := m+1) (by dsimp [m]; omega)
  rw [show d-(m+1)=p+1 by dsimp [p,m]; omega] at sa
  let U := {x ∈ X | ∃ z, z ≠ 0 ∧ projPt z = x ∧
          (fun i => ∑ j, A i j * z j) ≠ 0}
  exact ⟨p,eq,cut X L,U,cut_sub X L,fun _ h => h.1,sy,⟨coefficients L,cut_eq X L⟩,
    Or.inr ⟨m,by dsimp [m]; omega,⟨A,rfl⟩,sa⟩,t,ht,st,zt,nt⟩
