import OMAReductions.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H1_R1
import Mathlib.Analysis.Complex.Tietze
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.Subpath
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Calculus.Deriv.Mul

-- Step wp-hodge-conjecture.R3.H2.R3.H1.R1.H1.R1.H2
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b32f2561cdf4cd51db71911710c1cb2cf88d956f/proofs/wp-hodge-conjecture.R3.H2.R1.H3.R3.H1.R1.H3.R1.H3.lean
-- Credit: Xavier Butler (with AI research assistance).
-- Reuse the projection and irreducible dimension arguments, with
-- their original attributions. The connected chart argument is below.

-- Projector identities adapted from William7743, PR 405936, Apache-2.0.
noncomputable section
open OMA.S_wp_hodge_conjecture Set Filter
open scoped Classical BigOperators Topology
namespace R03Orbit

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

lemma projPt_eq_iff {n : ℕ} {z w : Fin (n + 1) → ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    projPt z = projPt w ↔ ∃ α : ℂ, α ≠ 0 ∧ ∀ i, z i = α * w i := by
  constructor
  · intro h
    have hex : ∃ j₀ : Fin (n + 1), w j₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hw (funext h0)
    obtain ⟨j₀, hwj⟩ := hex
    have hNz : (∑ j, z j * star (z j)) ≠ 0 := normSum_ne_zero' hz
    have hNw : (∑ j, w j * star (w j)) ≠ 0 := normSum_ne_zero' hw
    have hdiag : z j₀ * star (z j₀) / (∑ j, z j * star (z j)) =
        w j₀ * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (j₀, j₀)
    have hzj : z j₀ ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_div] at hdiag
      exact (div_ne_zero (mul_ne_zero hwj (star_ne_zero.mpr hwj)) hNw) hdiag.symm
    have hsz : star (z j₀) ≠ 0 := star_ne_zero.mpr hzj
    have hsw : star (w j₀) ≠ 0 := star_ne_zero.mpr hwj
    refine ⟨(star (w j₀) * ∑ j, z j * star (z j)) / (star (z j₀) * ∑ j, w j * star (w j)),
      div_ne_zero (mul_ne_zero hsw hNz) (mul_ne_zero hsz hNw), fun i => ?_⟩
    have hij : z i * star (z j₀) / (∑ j, z j * star (z j)) =
        w i * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (i, j₀)
    field_simp [hNz, hNw, hsz] at hij ⊢
    linear_combination hij
  · rintro ⟨α, hα, hzw⟩
    ext ⟨i, j⟩
    simp only [projPt]
    have hαs : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
    have hnum : z i * star (z j) = (α * star α) * (w i * star (w j)) := by
      rw [hzw i, hzw j, star_mul]; ring
    have hden : (∑ k, z k * star (z k)) = (α * star α) * ∑ k, w k * star (w k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hzw k, star_mul]; ring
    rw [hnum, hden, mul_div_mul_left _ _ hαs]

lemma rep_of_mem {n : ℕ} {X : Set (HSpace n)} (alg : ProjAlg n X) {x : HSpace n} (hx : x ∈ X) :
    ∃ w : Fin (n+1) → ℂ, w ≠ 0 ∧ projPt w = x := by
  obtain ⟨_,_,eq⟩ := alg
  obtain ⟨w,nw,ex,_⟩ := (eq x).mp hx
  exact ⟨w,nw,ex⟩

lemma trace_point {n : ℕ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0) : ∑ j, projPt z (j,j) = 1 := by
  unfold projPt
  rw [← Finset.sum_div, div_self (normSum_ne_zero' hz)]

end R03Orbit
end
-- Adapted from Xavier Butler, PR 412161, Apache-2.0.

-- Adapted from Xavier Butler, PR 411709, Apache-2.0.
-- Apache-2.0. Adapted from Xavier Butler, PR 411189, including work by
-- @vavo, wp-hodge-conjecture.R3.H1 and @AnilAlapati, R1, for avoidance.
-- Xavier Butler, PR 409217, for compactness and simplex calculations.
-- @jangsa, wp-hodge-conjecture.R1.H3.R3.H2, for the prism and algebraic retractions.
-- @William7743, PR 326724, for the chain decomposition.
-- @scipher888, PR 366223, for the simplex and cone calculations.
-- PRs 326411 and 325942 for the chain operations.

namespace SupportCertificate
open MvPolynomial
variable {I J : Type} [Fintype I] [Fintype J]
abbrev Pol (I : Type) := MvPolynomial I ℂ
noncomputable def row (L : J × I → ℂ) (j : J) : Pol I :=
  ∑ i, C (L (j,i)) * X i

lemma full_degree (D : Ideal (Pol I))
    (h : ∀ z ∈ zeroLocus ℂ D, z = 0) :
    ∃ d : ℕ, ∀ p ∈ homogeneousSubmodule I ℂ d, p ∈ D := by
  classical
  let A : Ideal (Pol I) := Ideal.span (Set.range X)
  have ha : A ≤ D.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply mem_vanishingIdeal_iff.mpr
    intro z hz
    simp [h z hz]
  obtain ⟨d,hd⟩ := Ideal.exists_pow_le_of_le_radical_of_fg ha (isNoetherian_def.mp inferInstance A)
  refine ⟨d, fun p hp => hd ?_⟩
  rw [← homogeneousSubmodule_one_pow, homogeneousSubmodule_one_eq_span_X] at hp
  have aux (n : ℕ) : (Submodule.span ℂ (Set.range (X : I → Pol I))) ^ n ≤
      (A ^ n).restrictScalars ℂ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      apply Submodule.mul_le.mpr
      intro a ha b hb
      have inc : Submodule.span ℂ (Set.range (X : I → Pol I)) ≤ A.restrictScalars ℂ :=
        Submodule.span_le.mpr (fun _ hx => Ideal.subset_span hx)
      exact Ideal.mul_mem_mul (ih ha) (inc hb)
  exact aux d hp

lemma deform (E : Set (Pol I)) (he : ∀ f ∈ E, ∃ e, f.IsHomogeneous e)
    (d : ℕ) (L₀ : J × I → ℂ) (b : homogeneousSubmodule I ℂ d)
    (hb : b.val ∈ Ideal.span E ⊔ Ideal.span (Set.range (row L₀))) :
    ∃ (a : homogeneousSubmodule I ℂ d) (v : J × I → homogeneousSubmodule I ℂ d),
      a + ∑ t, L₀ t • v t = b ∧
      ∀ L : J × I → ℂ, (a + ∑ t, L t • v t).val ∈
        Ideal.span E ⊔ Ideal.span (Set.range (row L)) := by
  classical
  obtain ⟨u,hu,w,hw,eq⟩ := Submodule.mem_sup.mp hb
  obtain ⟨c,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hw
  let proj : Pol I →ₗ[ℂ] homogeneousSubmodule I ℂ d :=
    (homogeneousComponent d).codRestrict _ (fun p => homogeneousComponent_mem _ _)
  let v := fun t : J × I => proj (c t.1 * X t.2)
  have rep (L : J × I → ℂ) : proj u + ∑ t, L t • v t =
      proj (u + ∑ j, c j * row L j) := by
    rw [map_add, map_sum, Fintype.sum_prod_type]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [row, Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    change L (j,i) • proj (c j * X i) = _
    rw [← map_smul, smul_eq_C_mul]
    congr 1
    ring
  refine ⟨proj u,v,?_,?_⟩
  · rw [rep,eq]
    exact Subtype.ext (homogeneousComponent_eq_self b.property)
  intro L
  rw [rep]
  let : GradedAlgebra (homogeneousSubmodule I ℂ) := MvPolynomial.gradedAlgebra
  have hi : (Ideal.span E ⊔ Ideal.span (Set.range (row L))).IsHomogeneous
      (homogeneousSubmodule I ℂ) := by
    rw [← Ideal.span_union]
    apply Ideal.homogeneous_span
    rintro f (hf|⟨j,rfl⟩)
    · exact he f hf
    · exact ⟨1, IsHomogeneous.sum _ _ _ (fun i _ =>
        (isHomogeneous_C I (L (j,i))).mul (isHomogeneous_X ℂ i))⟩
  apply homogeneousComponent_mem_of_mem hi
  exact Submodule.mem_sup.mpr ⟨u,hu,_,Ideal.mem_span_range_iff_exists_fun.mpr ⟨c,rfl⟩,rfl⟩

lemma certificate (E : Set (Pol I)) (he : ∀ f ∈ E, ∃ e, f.IsHomogeneous e)
    (L₀ : J × I → ℂ) (h : ∀ z ∈ zeroLocus ℂ
      (Ideal.span E ⊔ Ideal.span (Set.range (row L₀))), z = 0) :
    ∃ p : Pol (J × I), p ≠ 0 ∧ ∀ L : J × I → ℂ, eval L p ≠ 0 →
      ∀ z ∈ zeroLocus ℂ (Ideal.span E ⊔ Ideal.span (Set.range (row L))), z = 0 := by
  classical
  obtain ⟨d,hd⟩ := full_degree _ h
  let V := homogeneousSubmodule I ℂ d
  let : Module.Finite ℂ V := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
  let B := Fin (Module.finrank ℂ V)
  let b := Module.finBasis ℂ V
  choose a v hav hm using fun i : B => deform E he d L₀ (b i) (hd _ (b i).property)
  let w := fun (L : J × I → ℂ) (i : B) => a i + ∑ t, L t • v i t
  let M : Matrix B B (Pol (J × I)) := Matrix.of fun i j =>
    C (b.repr (a j) i) + ∑ t, X t * C (b.repr (v j t) i)
  have det (L : J × I → ℂ) : eval L M.det = b.det (w L) := by
    rw [RingHom.map_det, Module.Basis.det_apply]
    congr 1
    ext i j
    simp [Module.Basis.toMatrix_apply, M, w]
  refine ⟨M.det, ?_, ?_⟩
  · have heq : w L₀ = b := funext hav
    intro hh
    have h0 := det L₀
    rw [heq, b.det_self, hh, map_zero] at h0
    exact zero_ne_one h0
  intro L hL z hz
  rw [det] at hL
  have hs := (b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hL)).2
  let ev := (aeval z : Pol I →ₐ[ℂ] ℂ).toLinearMap.comp V.subtype
  have hk : Submodule.span ℂ (Set.range (w L)) ≤ LinearMap.ker ev := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mem_zeroLocus_iff.mp hz _ (hm i L)
  rw [hs] at hk
  funext i
  have hi : (X i : Pol I) ^ d ∈ V := by
    rw [show V = homogeneousSubmodule I ℂ d from rfl, mem_homogeneousSubmodule]
    simpa using (isHomogeneous_X ℂ i).pow d
  have hez : aeval z ((X i : Pol I)^d) = 0 :=
    hk (show (⟨_,hi⟩ : V) ∈ (⊤ : Submodule ℂ V) from trivial)
  simp only [map_pow, aeval_X] at hez
  exact eq_zero_of_pow_eq_zero hez

open OMA.S_wp_hodge_conjecture

lemma sum_mul_star_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := by
  have hex : ∃ i : Fin (n + 1), z i ≠ 0 := by
    by_contra h; push Not at h; exact hz (funext h)
  obtain ⟨i, hi⟩ := hex
  have hre : (∑ j : Fin (n + 1), z j * star (z j)).re = ∑ j : Fin (n + 1), Complex.normSq (z j) := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  have hpos : 0 < ∑ j : Fin (n + 1), Complex.normSq (z j) :=
    Finset.sum_pos' (fun j _ => Complex.normSq_nonneg (z j))
      ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
  intro h0
  rw [h0, Complex.zero_re] at hre
  linarith

lemma transfer {n : ℕ} {z w : Fin (n+1) → ℂ} (hw : w ≠ 0)
    (h : projPt w = projPt z) (l : Fin (n+1) → ℂ) (hz : ∑ i, l i * z i = 0) :
    ∑ i, l i * w i = 0 := by
  obtain ⟨r,hr⟩ : ∃ i, w i ≠ 0 := Function.ne_iff.mp hw
  have e : (∑ i, l i * w i) * star (w r) / (∑ i, w i * star (w i)) =
      (∑ i, l i * z i) * star (z r) / (∑ i, z i * star (z i)) := by
    simp only [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simpa only [projPt, ← mul_div_assoc, ← mul_assoc] using
      congrArg (l i * ·) (congrFun h (i,r))
  rw [hz, zero_mul, zero_div] at e
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp e).resolve_right
    (sum_mul_star_ne_zero hw))).resolve_right (star_ne_zero.mpr hr)

end SupportCertificate

open SupportCertificate OMA.S_wp_hodge_conjecture MvPolynomial in
theorem SupportCertificate.avoid : OMA.R_wp_hodge_conjecture_R3.H1 := by
  classical
  rintro n k Y ⟨⟨E,he,hY⟩,L₀,h₀⟩
  let L' : Fin (k+1) × Fin (n+1) → ℂ := Function.uncurry L₀
  have hc : ∀ z ∈ zeroLocus ℂ (Ideal.span E ⊔ Ideal.span (Set.range (row L'))), z = 0 := by
    intro z hz
    by_contra hn
    rw [← Ideal.span_union] at hz
    have hz' := mem_zeroLocus_iff.mp hz
    have hy : projPt z ∈ Y := (hY _).mpr ⟨z,hn,rfl,fun f hf => by
      rw [← aeval_eq_eval]
      exact hz' f (Ideal.subset_span (Or.inl hf))⟩
    obtain ⟨j,hj⟩ := h₀ z hn hy
    apply hj
    have hh := hz' (row L' j) (Ideal.subset_span (Or.inr (Set.mem_range_self j)))
    simpa [row,L',Function.uncurry] using hh
  obtain ⟨p,hp,good⟩ := certificate E he L' hc
  refine ⟨p,hp,?_⟩
  intro L hL z _ hy
  obtain ⟨w,hw,hwz,hE⟩ := (hY _).mp hy
  by_contra! hbad
  apply hw
  apply good L hL w
  rw [mem_zeroLocus_iff]
  change Ideal.span E ⊔ Ideal.span (Set.range (row L)) ≤ RingHom.ker (aeval w).toRingHom
  apply sup_le
  · apply Ideal.span_le.mpr
    intro f hf
    change aeval w f = 0
    rw [aeval_eq_eval]
    exact hE f hf
  · apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change aeval w (row L j) = 0
    simpa [row] using transfer hw hwz (fun i => L (j,i)) (hbad j)

namespace TeamProjective
open OMA.S_wp_hodge_conjecture Set Metric
open scoped Classical BigOperators
lemma sum_mul_star_eq_ofReal {n : ℕ} (z : Fin (n + 1) → ℂ) :
    (∑ j : Fin (n + 1), z j * star (z j)) = ((∑ j : Fin (n + 1), ‖z j‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma sum_norm_sq_pos_of_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    0 < ∑ j : Fin (n + 1), ‖z j‖ ^ 2 := by
  have hne : ∃ j : Fin (n + 1), z j ≠ 0 := by
    by_contra hall
    apply hz
    ext j
    by_contra hzj
    exact hall ⟨j, hzj⟩
  rcases hne with ⟨j, hzj⟩
  have hjpos : 0 < ‖z j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hzj)
  exact lt_of_lt_of_le hjpos
    (Finset.single_le_sum (fun i _ => sq_nonneg ‖z i‖) (Finset.mem_univ j))

lemma denom_ne_zero_of_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := by
  rw [sum_mul_star_eq_ofReal]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (sum_norm_sq_pos_of_ne_zero hz))

lemma projPt_smul {n : ℕ} {c : ℂ} (hc : c ≠ 0) (z : Fin (n + 1) → ℂ) :
    projPt (c • z) = projPt z := by
  ext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hnum : c * z ij.1 * (star c * star (z ij.2)) = (c * star c) * (z ij.1 * star (z ij.2)) := by
    ring
  have hden : (∑ j : Fin (n + 1), c * z j * (star c * star (z j))) =
      (c * star c) * ∑ j : Fin (n + 1), z j * star (z j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hnum, hden]
  have hcs : c * star c ≠ 0 := mul_ne_zero hc (star_ne_zero.mpr hc)
  exact mul_div_mul_left _ _ hcs

lemma continuousOn_projPt {n : ℕ} :
    ContinuousOn (projPt (n := n)) {z : Fin (n + 1) → ℂ | z ≠ 0} := by
  rw [continuousOn_pi]
  intro ij
  refine ContinuousOn.div ?_ ?_ (fun z hz => denom_ne_zero_of_ne_zero hz)
  · exact ((continuous_apply ij.1).mul (continuous_star.comp (continuous_apply ij.2))).continuousOn
  · exact (continuous_finsetSum _ fun j _ =>
      (continuous_apply j).mul (continuous_star.comp (continuous_apply j))).continuousOn

lemma continuous_mvPoly_eval {r : ℕ} (p : MvPolynomial (Fin r) ℂ) :
    Continuous (fun z : Fin r → ℂ => MvPolynomial.eval z p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.eval_C] using continuous_const
  | add p q hp hq =>
    have hfun : (fun z : Fin r → ℂ => MvPolynomial.eval z (p + q)) =
        fun z => MvPolynomial.eval z p + MvPolynomial.eval z q := by
      ext z; exact map_add (MvPolynomial.eval z) p q
    rw [hfun]
    exact hp.add hq
  | mul_X p i hp =>
    have hfun : (fun z : Fin r → ℂ => MvPolynomial.eval z (p * MvPolynomial.X i)) =
        fun z => MvPolynomial.eval z p * z i := by
      ext z; simp [map_mul]
    rw [hfun]
    exact hp.mul (continuous_apply i)

lemma eval_smul_of_isHomogeneous {r e : ℕ} {p : MvPolynomial (Fin r) ℂ}
    (hp : p.IsHomogeneous e) (c : ℂ) (z : Fin r → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ e * MvPolynomial.eval z p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ j : Fin r, d j = e := by
    have h1 := hp (MvPolynomial.mem_support_iff.mp hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at h1
    simpa using h1
  have hprod : ∏ j : Fin r, (c * z j) ^ d j = c ^ e * ∏ j : Fin r, z j ^ d j := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hprod]
  ring

lemma isCompact_of_projAlg {n : ℕ} {X : Set (HSpace n)} (hX : ProjAlg n X) :
    IsCompact X := by
  rcases hX with ⟨eqs, heqs, hmem⟩
  let K : Set (Fin (n + 1) → ℂ) :=
    Metric.sphere (0 : Fin (n + 1) → ℂ) 1 ∩ ⋂ f ∈ eqs, {z | MvPolynomial.eval z f = 0}
  have hK_closed : IsClosed (⋂ f ∈ eqs, {z : Fin (n + 1) → ℂ | MvPolynomial.eval z f = 0}) :=
    isClosed_biInter fun f _ => isClosed_eq (continuous_mvPoly_eval f) continuous_const
  have hK_compact : IsCompact K := (isCompact_sphere (0 : Fin (n + 1) → ℂ) 1).inter_right hK_closed
  have hK_sub : K ⊆ {z : Fin (n + 1) → ℂ | z ≠ 0} := by
    intro z hz h0
    have h1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere] using hz.1
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  have hX_eq : X = projPt '' K := by
    ext x
    rw [hmem x]
    constructor
    · rintro ⟨z, hz0, rfl, hzero⟩
      have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      let c : ℂ := ((‖z‖ : ℂ)⁻¹)
      have hc : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hnz))
      refine ⟨c • z, ⟨?_, ?_⟩, projPt_smul hc z⟩
      · rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg z), inv_mul_cancel₀ (ne_of_gt hnz)]
      · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        intro f hf
        rcases heqs f hf with ⟨e, hfe⟩
        rw [eval_smul_of_isHomogeneous hfe c z, hzero f hf, mul_zero]
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z, hK_sub hz, rfl, ?_⟩
      intro f hf
      have := hz.2
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at this
      exact this f hf
  rw [hX_eq]
  exact hK_compact.image_of_continuousOn (continuousOn_projPt.mono hK_sub)

end TeamProjective

namespace HodgeFiniteBettiH3Aux

open OMA.S_wp_hodge_conjecture Set Metric Filter Module
open scoped Classical BigOperators Topology

lemma single_eq_smul_one {α : Type*} (x : α) (q : ℚ) :
    Finsupp.single x q = q • Finsupp.single x (1 : ℚ) := by
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

lemma succAbove_val_cases {k : ℕ} (q : Fin (k + 2)) (i : Fin (k + 1)) :
    (q.succAbove i).val = if i.val < q.val then i.val else i.val + 1 := by
  by_cases h : i.castSucc < q
  · have hlt : i.val < q.val := h
    simp only [Fin.succAbove, h, ↓reduceIte, hlt, Fin.val_castSucc]
  · have hge : ¬ i.val < q.val := fun hl => h hl
    simp only [Fin.succAbove, h, ↓reduceIte, hge, Fin.val_succ]

lemma fin_succAbove_comp_le {k : ℕ} {i : Fin (k + 2)} {j : Fin (k + 3)}
    (hij : i.castSucc < j) :
    j.succAbove ∘ i.succAbove = i.castSucc.succAbove ∘ (j.pred (Fin.ne_zero_of_lt hij)).succAbove := by
  funext m
  apply Fin.ext
  simp only [Function.comp_apply, succAbove_val_cases, Fin.val_castSucc, Fin.val_pred]
  have hijv : i.val < j.val := hij
  split_ifs <;> omega

lemma sum_alt_fin_cancel {k : ℕ} {M : Type*} [AddCommGroup M] [Module ℚ M]
    (f : Fin (k + 3) → Fin (k + 2) → M)
    (hswap : ∀ (i : Fin (k + 2)) (j : Fin (k + 3)) (hij : i.castSucc < j),
      f j i = f i.castSucc (j.pred (Fin.ne_zero_of_lt hij))) :
    ∑ j : Fin (k + 3), ∑ i : Fin (k + 2), ((-1 : ℚ) ^ (j.val + i.val)) • f j i = 0 := by
  let S1 : Finset (Fin (k + 3) × Fin (k + 2)) :=
    Finset.univ.filter (fun p => p.2.castSucc < p.1)
  let S2 : Finset (Fin (k + 3) × Fin (k + 2)) :=
    Finset.univ.filter (fun p => ¬ p.2.castSucc < p.1)
  have hdisj : Disjoint S1 S2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : S1 ∪ S2 = Finset.univ := by
    ext p
    simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em _
  have hsplit : ∑ j : Fin (k + 3), ∑ i : Fin (k + 2), ((-1 : ℚ) ^ (j.val + i.val)) • f j i =
      (∑ p ∈ S1, ((-1 : ℚ) ^ (p.1.val + p.2.val)) • f p.1 p.2) +
      (∑ p ∈ S2, ((-1 : ℚ) ^ (p.1.val + p.2.val)) • f p.1 p.2) := by
    rw [← Fintype.sum_prod_type', ← hunion, Finset.sum_union hdisj]
  rw [hsplit]
  have hbij : ∑ p ∈ S1, ((-1 : ℚ) ^ (p.1.val + p.2.val)) • f p.1 p.2 =
      - ∑ p ∈ S2, ((-1 : ℚ) ^ (p.1.val + p.2.val)) • f p.1 p.2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun (p : Fin (k + 3) × Fin (k + 2)) (hp : p ∈ S1) =>
        (p.2.castSucc, p.1.pred (Fin.ne_zero_of_lt (Finset.mem_filter.mp hp).2)))
      ?_ ?_ ?_ ?_
    · intro p hp
      have hlt : p.2.castSucc < p.1 := (Finset.mem_filter.mp hp).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hlt2
      have h1 : (p.1.pred (Fin.ne_zero_of_lt hlt)).val < p.2.val := hlt2
      have h2 : p.2.val < p.1.val := hlt
      have h3 : (p.1.pred (Fin.ne_zero_of_lt hlt)).val = p.1.val - 1 := Fin.val_pred _ _
      omega
    · intro p1 hp1 p2 hp2 heq
      have h1 : p1.2 = p2.2 := Fin.castSucc_injective _ (congr_arg Prod.fst heq)
      have h2 : p1.1 = p2.1 := by
        have hp := congr_arg Prod.snd heq
        have hs := congr_arg Fin.succ hp
        simpa [Fin.succ_pred] using hs
      exact Prod.ext h2 h1
    · intro q hq
      have hle : q.1 ≤ q.2.castSucc := le_of_not_gt (Finset.mem_filter.mp hq).2
      have hq1_lt : q.1.val < k + 2 := by
        have h1 : q.1.val ≤ q.2.val := hle
        omega
      let i : Fin (k + 2) := ⟨q.1.val, hq1_lt⟩
      let j : Fin (k + 3) := q.2.succ
      have hij : i.castSucc < j := by
        change q.1.val < q.2.val + 1
        have h1 : q.1.val ≤ q.2.val := hle
        omega
      refine ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, ?_⟩
      ext
      · rfl
      · simp [j]
    · intro p hp
      have hlt : p.2.castSucc < p.1 := (Finset.mem_filter.mp hp).2
      rw [hswap p.2 p.1 hlt]
      have hval : p.1.val + p.2.val = (p.2.castSucc.val + (p.1.pred (Fin.ne_zero_of_lt hlt)).val) + 1 := by
        have h1 : p.2.val < p.1.val := hlt
        simp only [Fin.val_castSucc, Fin.val_pred]
        omega
      rw [hval, pow_succ, mul_neg_one, neg_smul]
  rw [hbij, neg_add_cancel]

end HodgeFiniteBettiH3Aux

noncomputable section
namespace TeamLoci
open OMA.S_wp_hodge_conjecture TeamProjective MvPolynomial Set Metric
open scoped Classical BigOperators Topology
variable {n p d : ℕ}

abbrev Vec (n : ℕ) := Fin (n+1) → ℂ

lemma sphere_ne {E : Type} [NormedAddCommGroup E] (a : ↥(sphere (0 : E) 1)) :
    a.val ≠ 0 := by
  have ha : ‖a.val‖ = 1 := by simp
  intro h
  rw [h,norm_zero] at ha
  exact zero_ne_one ha

lemma scale_eval {I : Type} {P : MvPolynomial I ℂ} (hp : P.IsHomogeneous d)
    (c : ℂ) (z : I → ℂ) :
    eval (c • z) P = c ^ d * eval z P := by
  classical
  rw [eval_eq, eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

lemma component_zero {I : Type} (P : MvPolynomial I ℂ) (z : I → ℂ)
    (h : ∀ t : ℂ, eval (t • z) P = 0) (i : ℕ) (hi : i ∈ Finset.range (P.totalDegree+1)) :
    eval z (homogeneousComponent i P) = 0 := by
  let q : Polynomial ℂ := ∑ j ∈ Finset.range (P.totalDegree+1),
    Polynomial.C (eval z (homogeneousComponent j P)) * Polynomial.X ^ j
  have hq : q = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_zero]
    unfold q
    rw [Polynomial.eval_finsetSum, ← h t]
    conv_rhs => rw [← sum_homogeneousComponent P]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [scale_eval (show (homogeneousComponent j P).IsHomogeneous j from
      homogeneousComponent_mem j P)]
    rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,mul_comm]
  have hh := congrArg (fun f : Polynomial ℂ => f.coeff i) hq
  simpa [q,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul_X_pow,hi] using hh

def row (l : Vec n) : MvPolynomial (Fin (n+1)) ℂ :=
  ∑ i, C (l i) * X i

lemma row_hom (l : Vec n) : (row l).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _

lemma row_eval (l z : Vec n) : eval z (row l) = ∑ i, l i * z i := by
  simp [row]

end TeamLoci
end

noncomputable section
namespace TeamLoci
open OMA.S_wp_hodge_conjecture TeamProjective MvPolynomial Set Metric Filter
open scoped Classical BigOperators Topology
variable {n p d : ℕ} {T : Set (HSpace n)}

abbrev UnitVec (n : ℕ) := ↥(sphere (0 : Vec n) 1)

lemma continuous_pol_eval {I : Type} (q : MvPolynomial I ℂ) :
    Continuous (fun z : I → ℂ => eval z q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact continuous_const
  | add q w hq hw => simp only [map_add]; exact hq.add hw
  | mul_X q i hq => simp only [map_mul,eval_X]; exact hq.mul (continuous_apply i)

lemma point_cont : Continuous (fun z : UnitVec n => projPt z.val) :=
  (continuousOn_projPt.mono (show sphere (0 : Vec n) 1 ⊆ {z | z ≠ 0} from
    fun _ hz => sphere_ne ⟨_,hz⟩)).domRestrict

end TeamLoci
end

noncomputable section
namespace TeamLoci
open MvPolynomial Metric Set
open scoped Classical BigOperators

namespace Elim
variable {I J : Type}

abbrev P (I : Type) := MvPolynomial I ℂ

def polynomial {V : Type} [AddCommGroup V] [Module ℂ V] (f : (J → ℂ) → V) : Prop :=
  ∀ l : V →ₗ[ℂ] ℂ, ∃ q : P J, ∀ u, eval u q = l (f u)

section
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {f g : (J → ℂ) → V}

lemma polynomial.const (v : V) : polynomial (fun _ : J → ℂ => v) := by
  intro l
  exact ⟨C (l v),fun _ => eval_C _⟩

lemma polynomial.add (h : polynomial f) (k : polynomial g) :
    polynomial (fun u => f u + g u) := by
  intro l
  obtain ⟨p,hp⟩ := h l
  obtain ⟨q,hq⟩ := k l
  exact ⟨p+q,fun u => by rw [map_add,hp,hq,map_add]⟩

lemma polynomial.coord (h : polynomial f) (j : J) : polynomial (fun u => u j • f u) := by
  intro l
  obtain ⟨p,hp⟩ := h l
  exact ⟨X j * p,fun u => by rw [map_mul,eval_X,hp,map_smul,smul_eq_mul]⟩

lemma polynomial.map (h : polynomial f) (l : V →ₗ[ℂ] W) : polynomial (fun u => l (f u)) :=
  fun m => h (m.comp l)

end

def specialize (q : P (J ⊕ I)) (u : J → ℂ) : P I :=
  eval₂ C (Sum.elim (C ∘ u) X) q

lemma specialize_eval (q : P (J ⊕ I)) (u : J → ℂ) (z : I → ℂ) :
    eval z (specialize q u) = eval (Sum.elim u z) q := by
  rw [specialize,eval_eval₂]
  have h : (eval z).comp (C : ℂ →+* P I) = RingHom.id ℂ := by
    ext c
    simp
  rw [h,eval₂_id]
  congr 2
  funext i
  cases i <;> simp

lemma specialize_poly (q : P (J ⊕ I)) : polynomial (specialize q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    change polynomial (fun u => specialize (C a : P (J ⊕ I)) u)
    simp only [specialize,eval₂_C]
    exact polynomial.const _
  | add p q hp hq =>
    change polynomial (fun u => specialize (p + q) u)
    simp only [specialize,eval₂_add]
    exact hp.add hq
  | mul_X p i hp =>
    change polynomial (fun u => specialize (p * X i) u)
    simp only [specialize,eval₂_mul,eval₂_X]
    cases i with
    | inl j =>
      simp only [Sum.elim_inl,Function.comp_apply,mul_comm _ (C _),← smul_eq_C_mul]
      exact hp.coord j
    | inr i =>
      exact hp.map (LinearMap.mulRight ℂ (X i))

variable (E : Set (P (J ⊕ I)))

def terms (u : J → ℂ) : Set (P I) :=
  {w | ∃ q ∈ E, ∃ d, w = homogeneousComponent d (specialize q u)}

def ideal (u : J → ℂ) : Ideal (P I) := Ideal.span (terms E u)

lemma mem_component {u : J → ℂ} {q : P I} (h : q ∈ ideal E u) (d : ℕ) :
    homogeneousComponent d q ∈ ideal E u := by
  let : GradedAlgebra (homogeneousSubmodule I ℂ) := MvPolynomial.gradedAlgebra
  have hi : (ideal E u).IsHomogeneous (homogeneousSubmodule I ℂ) := by
    apply Ideal.homogeneous_span
    rintro _ ⟨_,_,e,rfl⟩
    exact ⟨e,homogeneousComponent_mem _ _⟩
  exact homogeneousComponent_mem_of_mem hi h _

lemma lift_ideal {u : J → ℂ} {w : P I} (h : w ∈ ideal E u) :
    ∃ f : (J → ℂ) → P I, polynomial f ∧ f u = w ∧ ∀ v, f v ∈ ideal E v := by
  change w ∈ Submodule.span (P I) (terms E u) at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q,hq,d,rfl⟩ := hx
    exact ⟨_,(specialize_poly q).map (homogeneousComponent d),rfl,
      fun v => Ideal.subset_span (show homogeneousComponent d (specialize q v) ∈ terms E v
        from ⟨q,hq,d,rfl⟩)⟩
  | zero =>
    exact ⟨_,polynomial.const 0,rfl,fun v => (ideal E v).zero_mem⟩
  | add x y _ _ ih ik =>
    obtain ⟨f,hf,rfl,h⟩ := ih
    obtain ⟨g,hg,rfl,k⟩ := ik
    exact ⟨_,hf.add hg,rfl,fun v => (ideal E v).add_mem (h v) (k v)⟩
  | smul a x _ ih =>
    obtain ⟨f,hf,rfl,h⟩ := ih
    exact ⟨_,hf.map (LinearMap.mulLeft ℂ a),rfl,fun v => (ideal E v).mul_mem_left a (h v)⟩

lemma lift_form {u : J → ℂ} {d : ℕ} (b : homogeneousSubmodule I ℂ d)
    (h : b.val ∈ ideal E u) :
    ∃ w : (J → ℂ) → homogeneousSubmodule I ℂ d,
      polynomial w ∧ w u = b ∧ ∀ v, (w v).val ∈ ideal E v := by
  obtain ⟨f,hf,he,hm⟩ := lift_ideal E h
  let proj : P I →ₗ[ℂ] homogeneousSubmodule I ℂ d :=
    (homogeneousComponent d).codRestrict _ (fun p => homogeneousComponent_mem _ _)
  refine ⟨_,hf.map proj,?_,fun v => mem_component E (hm v) d⟩
  rw [he]
  exact Subtype.ext (homogeneousComponent_eq_self b.property)

lemma vanishes (u : J → ℂ) (z : I → ℂ) :
    z ∈ zeroLocus ℂ (ideal E u) ↔
      ∀ q ∈ E, ∀ t : ℂ, eval (Sum.elim u (t • z)) q = 0 := by
  constructor
  · intro h q hq t
    rw [← specialize_eval,← sum_homogeneousComponent (specialize q u),map_sum]
    apply Finset.sum_eq_zero
    intro i _
    have hmem : homogeneousComponent i (specialize q u) ∈ ideal E u :=
      Ideal.subset_span (show _ ∈ terms E u from ⟨q,hq,i,rfl⟩)
    have he := mem_zeroLocus_iff.mp h _ hmem
    rw [aeval_eq_eval] at he
    rw [scale_eval (show (homogeneousComponent i (specialize q u)).IsHomogeneous i
      from homogeneousComponent_mem _ _),he,mul_zero]
  intro h
  rw [mem_zeroLocus_iff]
  change Ideal.span (terms E u) ≤ RingHom.ker (aeval z).toRingHom
  apply Ideal.span_le.mpr
  rintro _ ⟨q,hq,d,rfl⟩
  change aeval z (homogeneousComponent d (specialize q u)) = 0
  rw [aeval_eq_eval]
  by_cases hd : (specialize q u).totalDegree < d
  · rw [homogeneousComponent_eq_zero _ _ hd,map_zero]
  apply component_zero _ _ _ d (Finset.mem_range.mpr (by omega))
  intro t
  rw [specialize_eval]
  exact h _ hq t

variable [Fintype I]

lemma full_degree (D : Ideal (P I))
    (h : ∀ z ∈ zeroLocus ℂ D, z = 0) :
    ∃ d : ℕ, ∀ p ∈ homogeneousSubmodule I ℂ d, p ∈ D := by
  classical
  let A : Ideal (P I) := Ideal.span (Set.range X)
  have ha : A ≤ D.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply mem_vanishingIdeal_iff.mpr
    intro z hz
    simp [h z hz]
  obtain ⟨d,hd⟩ := Ideal.exists_pow_le_of_le_radical_of_fg ha (isNoetherian_def.mp inferInstance A)
  refine ⟨d, fun p hp => hd ?_⟩
  rw [← homogeneousSubmodule_one_pow, homogeneousSubmodule_one_eq_span_X] at hp
  have aux (n : ℕ) : (Submodule.span ℂ (Set.range (X : I → P I))) ^ n ≤
      (A ^ n).restrictScalars ℂ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      apply Submodule.mul_le.mpr
      intro a ha b hb
      have inc : Submodule.span ℂ (Set.range (X : I → P I)) ≤ A.restrictScalars ℂ :=
        Submodule.span_le.mpr (fun _ hx => Ideal.subset_span hx)
      exact Ideal.mul_mem_mul (ih ha) (inc hb)
  exact aux d hp

lemma certificate (u : J → ℂ) (h : ∀ z ∈ zeroLocus ℂ (ideal E u), z = 0) :
    ∃ p : P J, eval u p ≠ 0 ∧ ∀ v, eval v p ≠ 0 →
      ∀ z ∈ zeroLocus ℂ (ideal E v), z = 0 := by
  obtain ⟨d,hd⟩ := full_degree _ h
  let V := homogeneousSubmodule I ℂ d
  let : Module.Finite ℂ V := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
  let A := Fin (Module.finrank ℂ V)
  let b := Module.finBasis ℂ V
  choose w hp he hm using fun i : A => lift_form E (b i) (hd _ (b i).property)
  choose m hm' using fun i j : A => hp j (b.coord i)
  let M : Matrix A A (P J) := Matrix.of m
  let W := fun (v : J → ℂ) (i : A) => w i v
  have det (v : J → ℂ) : eval v M.det = b.det (W v) := by
    rw [RingHom.map_det, Module.Basis.det_apply]
    congr 1
    ext i j
    exact hm' i j v
  refine ⟨M.det,?_,?_⟩
  · have heq : W u = b := funext he
    rw [det,heq,b.det_self]
    exact one_ne_zero
  intro v hv z hz
  rw [det] at hv
  have hs := (b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hv)).2
  let ev := (aeval z : P I →ₐ[ℂ] ℂ).toLinearMap.comp V.subtype
  have hk : Submodule.span ℂ (Set.range (W v)) ≤ LinearMap.ker ev := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact mem_zeroLocus_iff.mp hz _ (hm i v)
  rw [hs] at hk
  funext i
  have hi : (X i : P I) ^ d ∈ V := by
    rw [show V = homogeneousSubmodule I ℂ d from rfl, mem_homogeneousSubmodule]
    simpa using (isHomogeneous_X ℂ i).pow d
  have hez : aeval z ((X i : P I)^d) = 0 :=
    hk (show (⟨_,hi⟩ : V) ∈ (⊤ : Submodule ℂ V) from trivial)
  simp only [map_pow, aeval_X] at hez
  exact eq_zero_of_pow_eq_zero hez

def hit (u : J → ℂ) : Prop :=
  ∃ a : ↥(sphere (0 : I → ℂ) 1), ∀ q ∈ E, ∀ t : ℂ, eval (Sum.elim u (t • a.val)) q = 0

lemma miss (u : J → ℂ) :
    ¬ hit E u ↔ ∀ z ∈ zeroLocus ℂ (ideal E u), z = 0 := by
  constructor
  · intro h z hz
    by_contra hne
    let c : ℂ := (‖z‖ : ℂ)⁻¹
    have ha : c • z ∈ sphere (0 : I → ℂ) 1 := by
      rw [mem_sphere,dist_zero_right,norm_smul]
      simp [c,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
    apply h
    refine ⟨⟨c • z,ha⟩,?_⟩
    intro q hq t
    change eval (Sum.elim u (t • c • z)) q = 0
    rw [smul_smul]
    exact (vanishes E u z).mp hz q hq _
  rintro h ⟨a,ha⟩
  exact sphere_ne a (h a.val ((vanishes E u a.val).mpr ha))

variable [Fintype J]

lemma finite_equations (S : Set (P J)) :
    ∃ D : Finset (P J), ∀ u : J → ℂ, (∀ p ∈ S, eval u p = 0) ↔ ∀ p ∈ D, eval u p = 0 := by
  have hfg : (Ideal.span S).FG := isNoetherian_def.mp inferInstance _
  obtain ⟨D,hD,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := P J) S).mp hfg
  refine ⟨D,fun u => ⟨fun hs p hp => hs p (hD hp),?_⟩⟩
  intro hd
  have hk : Ideal.span S ≤ RingHom.ker (eval u) := by
    rw [show Ideal.span S = Ideal.span (↑D : Set (P J)) from he]
    exact Ideal.span_le.mpr fun p hp => hd p hp
  exact fun _ hp => hk (Ideal.subset_span hp)

end Elim

end TeamLoci
end

noncomputable section
namespace TeamLoci.Geometry
open Set Metric Filter
open scoped Classical Topology

theorem removable {s : Set ℂ} (hs : s.Countable) {f : ℂ → ℂ}
    (hc : Continuous f) (hd : ∀ z ∉ s, DifferentiableAt ℂ f z) :
    Differentiable ℂ f := by
  intro z
  exact (Complex.hasFPowerSeriesOnBall_of_differentiable_off_countable
    (c := z) (R := 1) hs hc.continuousOn (fun w hw => hd w hw.2) one_pos).analyticAt.differentiableAt

lemma slope_entire {f : ℂ → ℂ} (h : Differentiable ℂ f) :
    Differentiable ℂ (dslope f 0) := by
  apply removable (countable_singleton 0)
  · apply continuous_iff_continuousAt.mpr
    intro w
    by_cases hw : w = 0
    · subst w
      exact continuousAt_dslope_same.mpr (h 0)
    exact ((differentiableAt_dslope_of_ne hw).mpr (h w)).continuousAt
  exact fun w hw => (differentiableAt_dslope_of_ne hw).mpr (h w)

lemma slope_growth {f : ℂ → ℂ} {d : ℕ} {K : ℝ}
    (hb : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖f z‖ ≤ K * ‖z‖ ^ (d+1)) :
    ∀ z : ℂ, 1 ≤ ‖z‖ → ‖dslope f 0 z‖ ≤ (K + ‖f 0‖) * ‖z‖ ^ d := by
  intro z hz
  have hp := zero_lt_one.trans_le hz
  rw [dslope_of_ne f (norm_pos_iff.mp hp),slope_def_field,sub_zero,norm_div,
    div_le_iff₀ hp,mul_assoc,← pow_succ,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hb z hz)
    (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hz)))

theorem polynomial_growth {f : ℂ → ℂ} {d : ℕ} {K : ℝ} (h : Differentiable ℂ f)
    (hb : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖f z‖ ≤ K * ‖z‖ ^ d) :
    ∃ q : Polynomial ℂ, q.natDegree ≤ d ∧ ∀ z, q.eval z = f z := by
  induction d generalizing f K with
  | zero =>
    obtain ⟨L,hL⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      h.continuous.continuousOn
    have hh : Bornology.IsBounded (range f) := by
      apply isBounded_iff_forall_norm_le.mpr
      refine ⟨max K L,?_⟩
      rintro _ ⟨z,rfl⟩
      rcases le_total 1 ‖z‖ with hz | hz
      · exact le_max_of_le_left (by simpa using hb z hz)
      exact le_max_of_le_right (hL z (by simpa [mem_closedBall] using hz))
    refine ⟨Polynomial.C (f 0),by simp,?_⟩
    intro z
    rw [Polynomial.eval_C]
    exact h.apply_eq_apply_of_bounded hh _ _
  | succ d ih =>
    obtain ⟨q,hq,he⟩ := ih (slope_entire h) (slope_growth hb)
    refine ⟨Polynomial.C (f 0) + Polynomial.X * q,?_,?_⟩
    · apply (Polynomial.natDegree_add_le _ _).trans
      apply max_le
      · simp
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_X]
      omega
    intro z
    rw [Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X,he]
    have hh := sub_smul_dslope f 0 z
    rw [sub_zero,smul_eq_mul] at hh
    rw [hh,add_sub_cancel]

variable {I : Type} [DecidableEq I]

omit [DecidableEq I] in
lemma eval_in_var (x : I → ℂ) (i : I) (q : Polynomial ℂ) :
    MvPolynomial.eval x (q.eval₂ MvPolynomial.C (MvPolynomial.X i)) = q.eval (x i) := by
  have he : (MvPolynomial.eval x).comp MvPolynomial.C = RingHom.id ℂ := by
    ext c
    simp
  rw [Polynomial.hom_eval₂,he,MvPolynomial.eval_X,Polynomial.eval₂_id]

lemma interpolate_value {d : ℕ} {g : ℂ → ℂ} (z : ℂ)
    (h : ∃ q : Polynomial ℂ, q.natDegree ≤ d ∧ ∀ z, q.eval z = g z) :
    g z = ∑ j ∈ Finset.range (d+1), g ((Infinite.natEmbedding ℂ) j) *
      (Lagrange.basis (Finset.range (d+1)) (Infinite.natEmbedding ℂ) j).eval z := by
  obtain ⟨q,hq,he⟩ := h
  let S := Finset.range (d+1)
  let a := Infinite.natEmbedding ℂ
  have hd : q.degree < (S.card : WithBot ℕ) := by
    apply Polynomial.degree_le_natDegree.trans_lt
    rw [show S.card = d+1 from Finset.card_range _,Nat.cast_withBot,Nat.cast_withBot,
      WithBot.coe_lt_coe]
    exact Nat.lt_succ_of_le hq
  have hi := Lagrange.eq_interpolate_of_eval_eq (fun j => g (a j)) a.injective.injOn hd
    (fun j _ => he (a j))
  rw [← he z,hi,Lagrange.interpolate_apply,Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul,Polynomial.eval_C]
  rfl

lemma coordinate_interpolation {d : ℕ} {s : Finset I} {f : (I → ℂ) → ℂ}
    (hf : ∀ x y : I → ℂ, (∀ i ∈ s, x i = y i) → f x = f y)
    (h : ∀ i ∈ s, ∀ x : I → ℂ, ∃ q : Polynomial ℂ,
      q.natDegree ≤ d ∧ ∀ z, q.eval z = f (Function.update x i z)) :
    ∃ P : MvPolynomial I ℂ, ∀ x, MvPolynomial.eval x P = f x := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨MvPolynomial.C (f 0),fun x => ?_⟩
    rw [MvPolynomial.eval_C]
    exact hf _ _ (by simp)
  | @insert i s hi ih =>
    let a := Infinite.natEmbedding ℂ
    have hq (j : ℕ) : ∃ P : MvPolynomial I ℂ, ∀ x, MvPolynomial.eval x P =
        f (Function.update x i (a j)) := by
      apply ih
      · intro x y hxy
        apply hf
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · rw [Function.update_self,Function.update_self]
        have hki : k ≠ i := fun hki => hi (hki ▸ hk)
        rw [Function.update_of_ne hki,Function.update_of_ne hki,hxy k hk]
      intro k hk x
      have hki : k ≠ i := fun hki => hi (hki ▸ hk)
      obtain ⟨q,hqd,he⟩ := h k (Finset.mem_insert_of_mem hk) (Function.update x i (a j))
      refine ⟨q,hqd,fun z => ?_⟩
      rw [he,Function.update_comm hki]
    choose P hP using hq
    refine ⟨∑ j ∈ Finset.range (d+1), P j *
      (Lagrange.basis (Finset.range (d+1)) a j).eval₂ MvPolynomial.C (MvPolynomial.X i),?_⟩
    intro x
    simp only [map_sum,map_mul,eval_in_var,hP]
    have hh := interpolate_value (g := fun z => f (Function.update x i z)) (x i)
      (h i (Finset.mem_insert_self _ _) x)
    rw [Function.update_eq_self] at hh
    exact hh.symm

theorem polynomial_on_lines [Fintype I] {d : ℕ} {f : (I → ℂ) → ℂ}
    (h : ∀ i : I, ∀ x : I → ℂ, ∃ s : Set ℂ, s.Countable ∧
      Continuous (fun z => f (Function.update x i z)) ∧
      (∀ z ∉ s, DifferentiableAt ℂ (fun w => f (Function.update x i w)) z) ∧
      ∃ K : ℝ, ∀ z : ℂ, 1 ≤ ‖z‖ → ‖f (Function.update x i z)‖ ≤ K * ‖z‖ ^ d) :
    ∃ P : MvPolynomial I ℂ, ∀ x, MvPolynomial.eval x P = f x := by
  apply coordinate_interpolation (d := d) (s := Finset.univ)
  · intro x y hxy
    exact congrArg f (funext fun i => hxy i (Finset.mem_univ _))
  intro i _ x
  obtain ⟨s,hs,hc,hd,K,hK⟩ := h i x
  exact polynomial_growth (removable hs hc hd) hK

end TeamLoci.Geometry
end

noncomputable section
namespace TeamLoci.Geometry
open Set Metric Filter MvPolynomial
open scoped Classical Topology

variable {I : Type} [Fintype I]

def growth (f : (I → ℂ) → ℝ) : Prop :=
  ∃ d : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ x, f x ≤ C * (max 1 ‖x‖) ^ d

lemma growth.const (r : ℝ) : growth (I := I) (fun _ => r) :=
  ⟨0,max 1 r,le_max_left _ _,fun _ => by simp⟩

lemma growth.mono {f g : (I → ℂ) → ℝ} (hg : growth g) (hf : ∀ x, f x ≤ g x) :
    growth f := by
  obtain ⟨d,C,hC,h⟩ := hg
  exact ⟨d,C,hC,fun x => (hf x).trans (h x)⟩

lemma growth.add {f g : (I → ℂ) → ℝ} (hf : growth f) (hg : growth g) :
    growth (fun x => f x + g x) := by
  obtain ⟨d,C,hC,h⟩ := hf
  obtain ⟨e,D,hD,k⟩ := hg
  refine ⟨max d e,C+D,by linarith,fun x => ?_⟩
  rw [add_mul]
  refine (add_le_add (h x) (k x)).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (le_max_left _ _) (le_max_left _ _)) (zero_le_one.trans hC)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (le_max_left _ _) (le_max_right _ _)) (zero_le_one.trans hD)

lemma growth.mul {f g : (I → ℂ) → ℝ} (hf : growth f) (hg : growth g)
    (hn : ∀ x, 0 ≤ g x) : growth (fun x => f x * g x) := by
  obtain ⟨d,C,hC,h⟩ := hf
  obtain ⟨e,D,hD,k⟩ := hg
  refine ⟨d+e,C*D,one_le_mul_of_one_le_of_one_le hC hD,fun x => ?_⟩
  rw [pow_add,mul_mul_mul_comm]
  exact mul_le_mul (h x) (k x) (hn x) (by positivity)

lemma growth.pow {f : (I → ℂ) → ℝ} (hf : growth f) (hn : ∀ x, 0 ≤ f x) (m : ℕ) :
    growth (fun x => (f x) ^ m) := by
  obtain ⟨d,C,hC,h⟩ := hf
  refine ⟨d*m,C^m,one_le_pow₀ hC,fun x => ?_⟩
  rw [pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (hn x) (h x) _

lemma growth.sum {J : Type} (s : Finset J) {g : J → (I → ℂ) → ℝ}
    (hg : ∀ j, growth (g j)) : growth (fun x => ∑ j ∈ s, g j x) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (growth.const (I := I) 0)
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hg j).add ih

lemma growth.poly (p : MvPolynomial I ℂ) : growth (fun x => ‖eval x p‖) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    exact growth.const _
  | add p q hp hq =>
    simp only [map_add]
    exact (hp.add hq).mono (fun _ => norm_add_le _ _)
  | mul_X p i hp =>
    simp only [map_mul,eval_X,norm_mul]
    have hi : growth (fun x : I → ℂ => ‖x i‖) :=
      ⟨1,1,le_rfl,fun x => by
        rw [one_mul,pow_one]
        exact (norm_le_pi_norm x i).trans (le_max_right _ _)⟩
    exact hp.mul hi (fun _ => norm_nonneg _)

lemma monic_root_bound {m : ℕ} (p : Fin (m+1) → ℂ) {u : ℂ}
    (h : u^(m+1) = ∑ j, p j * u^j.val) : ‖u‖ ≤ 1 + ∑ j, ‖p j‖ := by
  rcases le_total ‖u‖ 1 with h₀|h₀
  · exact h₀.trans (le_add_of_nonneg_right (by positivity))
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  apply (mul_le_mul_iff_left₀ (pow_pos (zero_lt_one.trans_le h₀) m)).mp
  rw [← pow_succ',← norm_pow,h,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₀ (Nat.le_of_lt_succ j.isLt)) (norm_nonneg _)

lemma rootGrowth {m : ℕ} (p : Fin (m+1) → MvPolynomial I ℂ)
    (g : MvPolynomial I ℂ) (S : (I → ℂ) → Finset ℂ) (b : ℕ)
    (hc : ∀ x, (S x).card ≤ b)
    (h : ∀ x, ∀ y ∈ S x, y^(m+1) = ∑ j, eval x (p j) * y^j.val) :
    growth (fun x => ‖∏ y ∈ S x, (eval x g - y)‖) := by
  let R := fun x => ‖eval x g‖ + (1 + ∑ j, ‖eval x (p j)‖)
  have hr : growth R := (growth.poly g).add ((growth.const 1).add
    (growth.sum Finset.univ (g := fun j x => ‖eval x (p j)‖) (fun _ => growth.poly _)))
  have h1 : ∀ x, 1 ≤ R x := fun x => le_add_of_nonneg_of_le (norm_nonneg _)
    (le_add_of_nonneg_right (by positivity))
  apply (hr.pow (fun x => zero_le_one.trans (h1 x)) b).mono
  intro x
  rw [norm_prod]
  apply le_trans _ (pow_le_pow_right₀ (h1 x) (hc x))
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro y hy
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (monic_root_bound _ (h x y hy)))

variable [DecidableEq I]

def line (x : I → ℂ) (i : I) (z : ℂ) := Function.update x i z

omit [Fintype I] in
lemma continuous_line (x : I → ℂ) (i : I) : Continuous (line x i) := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · subst j
    simp only [line,Function.update_self]
    exact continuous_id
  simp only [line,Function.update_of_ne h]
  exact continuous_const

omit [Fintype I] in
lemma line_poly (x : I → ℂ) (i : I) (p : MvPolynomial I ℂ) :
    ∃ q : Polynomial ℂ, ∀ z, q.eval z = eval (line x i z) p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a,by simp⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    exact ⟨a+b,by simp [ha,hb]⟩
  | mul_X p j hp =>
    obtain ⟨a,ha⟩ := hp
    by_cases h : j = i
    · subst j
      exact ⟨a*Polynomial.X,by simp [ha,line]⟩
    exact ⟨a*Polynomial.C (x j),by simp [ha,line,Function.update_of_ne h]⟩

lemma line_growth (x : I → ℂ) (i : I) (z : ℂ) (hz : 1 ≤ ‖z‖) :
    max 1 ‖line x i z‖ ≤ max 1 ‖x‖ * ‖z‖ := by
  have h : 1 ≤ max 1 ‖x‖ := le_max_left _ _
  have hx := one_le_mul_of_one_le_of_one_le h hz
  refine max_le hx ((pi_norm_le_iff_of_nonneg (zero_le_one.trans hx)).mpr ?_)
  intro j
  by_cases e : j = i
  · subst j
    rw [line,Function.update_self]
    exact le_mul_of_one_le_left (norm_nonneg _) h
  rw [line,Function.update_of_ne e]
  exact ((norm_le_pi_norm x j).trans (le_max_right _ _)).trans
    (le_mul_of_one_le_right (zero_le_one.trans h) hz)

end TeamLoci.Geometry
end

noncomputable section
namespace TeamLoci.Geometry
open Set Metric Filter MvPolynomial
open scoped Classical Topology

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] in
lemma line_diff (x : I → ℂ) (i : I) (P : MvPolynomial I ℂ) :
    Differentiable ℂ (fun z => eval (line x i z) P) := by
  obtain ⟨q,hq⟩ := line_poly x i P
  simp_rw [← hq]
  exact q.differentiable

lemma polynomial_by_growth {f : (I → ℂ) → ℂ} (hb : growth (fun x => ‖f x‖))
    (hc : ∀ i x, ∃ s : Set ℂ, s.Countable ∧ Continuous (fun z => f (line x i z)) ∧
      ∀ z ∉ s, DifferentiableAt ℂ (fun w => f (line x i w)) z) :
    ∃ P : MvPolynomial I ℂ, ∀ x, eval x P = f x := by
  obtain ⟨d,C,hC,h⟩ := hb
  apply polynomial_on_lines (d := d)
  intro i x
  obtain ⟨s,hs,he,hd⟩ := hc i x
  refine ⟨s,hs,he,hd,C*(max 1 ‖x‖)^d,fun z hz => ?_⟩
  rw [mul_assoc,← mul_pow]
  exact (h _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (zero_le_one.trans (le_max_left _ _)) (line_growth x i z hz) d) (zero_le_one.trans hC))

lemma weighted_continuousAt {f : (I → ℂ) → ℂ} (hb : growth (fun x => ‖f x‖))
    {x : I → ℂ} {i : I} {z : ℂ} {D : MvPolynomial I ℂ} (hz : eval (line x i z) D = 0) :
    ContinuousAt (fun w => eval (line x i w) D * f (line x i w)) z := by
  obtain ⟨d,C,_,h⟩ := hb
  change Tendsto _ _ (𝓝 (eval (line x i z) D * f (line x i z)))
  rw [hz,zero_mul]
  have h₁ := (line_diff x i D z).continuousAt.tendsto.norm
  have h₂ : Continuous (fun w => C * (max 1 ‖line x i w‖) ^ d) :=
    continuous_const.mul ((continuous_const.max (continuous_line x i).norm).pow _)
  have hh := h₁.mul (h₂.continuousAt (x := z)).tendsto
  rw [hz,norm_zero,zero_mul] at hh
  apply squeeze_zero_norm _ hh
  intro w
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)

theorem weighted_polynomial (D : MvPolynomial I ℂ) {f : (I → ℂ) → ℂ}
    (hb : growth (fun x => ‖f x‖))
    (hd : ∀ i x z, eval (line x i z) D ≠ 0 →
      DifferentiableAt ℂ (fun w => f (line x i w)) z) :
    ∃ Q : MvPolynomial I ℂ, ∀ x, eval x Q = eval x D * f x := by
  apply polynomial_by_growth
  · simp only [norm_mul]
    exact (growth.poly D).mul hb (fun _ => norm_nonneg _)
  intro i x
  obtain ⟨q,hq⟩ := line_poly x i D
  by_cases hq0 : q = 0
  · have hz (z : ℂ) : eval (line x i z) D = 0 := by rw [← hq,hq0,Polynomial.eval_zero]
    simp only [hz,zero_mul]
    exact ⟨∅,countable_empty,continuous_const,fun _ _ => differentiableAt_const _⟩
  refine ⟨{z | q.IsRoot z},(Polynomial.finite_setOfPred_isRoot hq0).countable,?_,?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : eval (line x i z) D = 0
    · exact weighted_continuousAt hb hz
    exact ((line_diff x i D z).mul (hd i x z hz)).continuousAt
  intro z hz
  exact (line_diff x i D z).mul (hd i x z (fun e => hz ((hq z).trans e)))

def Sheets (D : MvPolynomial I ℂ) (S : (I → ℂ) → Finset ℂ) : Prop :=
  ∀ i x z, eval (line x i z) D ≠ 0 →
    ∃ (r : ℕ) (g : Fin r → ℂ → ℂ), (∀ j, DifferentiableAt ℂ (g j) z) ∧
      ∀ᶠ w in 𝓝 z, Function.Injective (fun j => g j w) ∧
        S (line x i w) = Finset.univ.image (fun j => g j w)

omit [Fintype I] in
lemma sheets_diff {D : MvPolynomial I ℂ} {S : (I → ℂ) → Finset ℂ}
    (hs : Sheets D S) (G : MvPolynomial I ℂ)
    (i : I) (x : I → ℂ) (z : ℂ) (hz : eval (line x i z) D ≠ 0) :
    DifferentiableAt ℂ (fun w => ∏ y ∈ S (line x i w), (eval (line x i w) G - y)) z := by
  obtain ⟨r,g,hg,he⟩ := hs i x z hz
  have hd : DifferentiableAt ℂ (fun w => ∏ j : Fin r, (eval (line x i w) G - g j w)) z :=
    DifferentiableAt.fun_finsetProd (fun j _ => (line_diff x i G z).sub (hg j))
  apply hd.congr_of_eventuallyEq
  filter_upwards [he] with w hw
  rw [hw.2,Finset.prod_image hw.1.injOn]

theorem sheet_product {D : MvPolynomial I ℂ} {S : (I → ℂ) → Finset ℂ}
    (hs : Sheets D S) (G : MvPolynomial I ℂ)
    {m : ℕ} (p : Fin (m+1) → MvPolynomial I ℂ) (b : ℕ)
    (hc : ∀ x, (S x).card ≤ b)
    (h : ∀ x, ∀ y ∈ S x, y^(m+1) = ∑ j, eval x (p j) * y^j.val) :
    ∃ Q : MvPolynomial I ℂ, ∀ x, eval x Q = 0 ↔ eval x D = 0 ∨ eval x G ∈ S x := by
  obtain ⟨Q,hQ⟩ := weighted_polynomial D (rootGrowth p G S b hc h) (sheets_diff hs G)
  refine ⟨Q,fun x => ?_⟩
  rw [hQ,mul_eq_zero,Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

theorem generic_extension {D : MvPolynomial I ℂ} {S : (I → ℂ) → Finset ℂ}
    (hs : Sheets D S) (G : MvPolynomial I ℂ)
    {m : ℕ} (p : Fin (m+1) → MvPolynomial I ℂ) (b : ℕ)
    (hc : ∀ x, (S x).card ≤ b)
    (h : ∀ x, ∀ y ∈ S x, y^(m+1) = ∑ j, eval x (p j) * y^j.val)
    (A X : Set (I → ℂ)) (hA : IsClosed A)
    (hZ : ∀ Q : MvPolynomial I ℂ, (∀ x ∈ A, eval x Q = 0) → ∀ x ∈ X, eval x Q = 0)
    (ha : ∀ x, eval x D ≠ 0 → (x ∈ A ↔ eval x G ∈ S x))
    (hd : X ⊆ closure {x | x ∈ X ∧ eval x D ≠ 0}) :
    X ⊆ A := by
  obtain ⟨Q,hQ⟩ := sheet_product hs G p b hc h
  have hzero : ∀ x ∈ A, eval x Q = 0 := by
    intro x hx
    rw [hQ]
    exact or_iff_not_imp_left.mpr fun hD => (ha x hD).mp hx
  apply hd.trans
  apply closure_minimal _ hA
  rintro x ⟨hx,hD⟩
  exact (ha x hD).mpr (((hQ x).mp (hZ Q hzero x hx)).resolve_left hD)

end TeamLoci.Geometry
end

noncomputable section
namespace TeamLoci.Geometry
open Set Filter MvPolynomial
open scoped Classical Topology

variable {m : ℕ}

lemma root_secant (p : Fin (m+1) → ℂ → ℂ) (r : ℂ → ℂ) (z w : ℂ)
    (hw : r w ^ (m+1) = ∑ j, p j w * r w ^ j.val) :
    (w-z) * (∑ j, dslope (p j) z w * r w ^ j.val) =
      r w ^ (m+1) - ∑ j, p j z * r w ^ j.val := by
  rw [hw,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hh := sub_smul_dslope (p j) z w
  rw [smul_eq_mul] at hh
  rw [← mul_assoc,hh,sub_mul]

lemma diff_of_implicit {F r : ℂ → ℂ} {z : ℂ} {a : ℂ → ℂ}
    (hr : ContinuousAt r z) (ha : ContinuousAt a z)
    (hs : deriv F (r z) ≠ 0) (h : ∀ᶠ w in 𝓝 z, (w-z)*a w = F (r w) - F (r z)) :
    DifferentiableAt ℂ r z := by
  let b : ℂ → ℂ := fun w => dslope F (r z) (r w)
  have hb : ContinuousAt b z :=
    (continuousAt_dslope_same.mpr (differentiableAt_of_deriv_ne_zero hs)).comp hr
  have hn : b z ≠ 0 := by simpa only [b,dslope_same] using hs
  have hh : HasDerivAt r (a z / b z) z := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    apply (tendsto_nhdsWithin_of_tendsto_nhds (ha.div hb hn).tendsto).congr'
    filter_upwards [self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds,
      (hb.eventually_ne hn).filter_mono nhdsWithin_le_nhds] with w hw e ne
    rw [Pi.div_apply,slope_def_field,div_eq_div_iff ne
      (sub_ne_zero.mpr (mem_compl_singleton_iff.mp hw))]
    have ht := sub_smul_dslope F (r z) (r w)
    rw [smul_eq_mul] at ht
    rw [mul_comm,e]
    exact ht.symm
  exact hh.differentiableAt

theorem simple_branch (p : Fin (m+1) → ℂ → ℂ) {r : ℂ → ℂ} {z : ℂ}
    (hr : ContinuousAt r z) (hp : ∀ j, DifferentiableAt ℂ (p j) z)
    (h : ∀ᶠ w in 𝓝 z, r w ^ (m+1) = ∑ j, p j w * r w ^ j.val)
    (hs : deriv (fun y => y ^ (m+1) - ∑ j, p j z * y ^ j.val) (r z) ≠ 0) :
    DifferentiableAt ℂ r z := by
  let a : ℂ → ℂ := fun w => ∑ j, dslope (p j) z w * r w ^ j.val
  have ha : ContinuousAt a z := by
    unfold ContinuousAt a
    exact tendsto_finsetSum _ fun j _ =>
      ((continuousAt_dslope_same.mpr (hp j)).tendsto.mul (hr.tendsto.pow j.val))
  apply diff_of_implicit hr ha hs
  filter_upwards [h] with w hw
  rw [h.self_of_nhds,sub_self,sub_zero]
  exact root_secant p r z w hw

variable {I : Type} [DecidableEq I]

def ContinuousSheets (D : MvPolynomial I ℂ) (S : (I → ℂ) → Finset ℂ) : Prop :=
  ∀ i x z, eval (line x i z) D ≠ 0 →
    ∃ (r : ℕ) (g : Fin r → ℂ → ℂ), (∀ j, ContinuousAt (g j) z) ∧
      ∀ᶠ w in 𝓝 z, Function.Injective (fun j => g j w) ∧
        S (line x i w) = Finset.univ.image (fun j => g j w)

theorem holomorphic_sheets {D : MvPolynomial I ℂ} {S : (I → ℂ) → Finset ℂ}
    (hs : ContinuousSheets D S) (p : Fin (m+1) → MvPolynomial I ℂ)
    (h : ∀ x, ∀ y ∈ S x, y^(m+1) = ∑ j, eval x (p j) * y^j.val)
    (hd : ∀ x, eval x D ≠ 0 → ∀ y ∈ S x,
      deriv (fun t => t^(m+1) - ∑ j, eval x (p j) * t^j.val) y ≠ 0) : Sheets D S := by
  intro i x z hz
  obtain ⟨r,g,hg,he⟩ := hs i x z hz
  refine ⟨r,g,?_,he⟩
  intro j
  have hm : ∀ᶠ w in 𝓝 z, g j w ∈ S (line x i w) := by
    filter_upwards [he] with w hw
    rw [hw.2]
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  exact simple_branch (fun k w => eval (line x i w) (p k)) (hg j)
    (fun k => line_diff _ _ _ _) (hm.mono fun _ hw => h _ _ hw)
    (hd _ hz _ hm.self_of_nhds)

end TeamLoci.Geometry
end

noncomputable section
namespace TeamLoci.Geometry
open Set Metric Filter MvPolynomial
open scoped Classical Topology

variable {m : ℕ} {I : Type} [DecidableEq I]

variable {B : Type} [TopologicalSpace B]
lemma closest_branch (R : B → Fin (m+1) → ℂ) (z : B) (a : ℂ)
    (ha : a ∈ range (R z))
    (hc : ContinuousAt (fun w => ∏ j, (a - R w j)) z) :
    ∃ g : B → ℂ, g z = a ∧ ContinuousAt g z ∧ ∀ w, g w ∈ range (R w) := by
  have hmin (w : B) : ∃ j, ∀ k, ‖a-R w j‖ ≤ ‖a-R w k‖ := by
    obtain ⟨j,_,hj⟩ := Finset.univ.exists_min_image (fun j => ‖a-R w j‖) Finset.univ_nonempty
    exact ⟨j,fun k => hj k (Finset.mem_univ _)⟩
  choose t ht using hmin
  let g (w : B) := R w (t w)
  obtain ⟨k,hk⟩ := ha
  have he : g z = a := by
    have hh := ht z k
    rw [hk,sub_self,norm_zero] at hh
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp hh)).symm
  refine ⟨g,he,?_,fun w => ⟨t w,rfl⟩⟩
  rw [ContinuousAt,he]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hlim := hc.tendsto.norm
  have hz : ∏ j, (a - R z j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hk,sub_self])
  rw [hz,norm_zero] at hlim
  filter_upwards [hlim.eventually_lt_const (pow_pos hε (m+1))] with w hw
  rw [dist_comm,dist_eq_norm]
  by_contra! hn
  apply hw.not_ge
  rw [norm_prod]
  have hh := Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin (m+1) => ε)
    (g := fun j => ‖a-R w j‖) (fun _ _ => hε.le) (fun j _ => hn.trans (ht w j))
  simpa using hh

lemma labels (R : B → Fin (m+1) → ℂ) (z : B) (hi : Function.Injective (R z))
    (hc : ∀ a : ℂ, ContinuousAt (fun w => ∏ j, (a - R w j)) z) :
    ∃ g : Fin (m+1) → B → ℂ,
      (∀ j, g j z = R z j) ∧ (∀ j, ContinuousAt (g j) z) ∧
      ∀ᶠ w in 𝓝 z, Function.Injective (fun j => g j w) ∧ range (fun j => g j w) = range (R w) := by
  choose g he hg hm using fun j => closest_branch R z (R z j) (mem_range_self _) (hc _)
  refine ⟨g,he,hg,?_⟩
  have hh : ∀ᶠ w in 𝓝 z, ∀ j k, g j w = g k w → j = k := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases h : j = k
    · exact Eventually.of_forall (fun _ _ => h)
    have hn : g j z - g k z ≠ 0 := by rw [he,he]; exact sub_ne_zero.mpr (hi.ne h)
    filter_upwards [((hg j).sub (hg k)).eventually_ne hn] with w hw
    exact fun e => absurd (sub_eq_zero.mpr e) hw
  filter_upwards [hh] with w hw
  refine ⟨fun {j k} => hw j k,?_⟩
  choose t ht using fun j => hm j w
  have hti : Function.Injective t := by
    intro j k e
    apply hw
    rw [← ht,← ht k,e]
  ext v
  constructor
  · rintro ⟨j,rfl⟩
    exact hm j w
  rintro ⟨j,rfl⟩
  obtain ⟨k,rfl⟩ := Finite.surjective_of_injective hti j
  exact ⟨k,(ht k).symm⟩

lemma sublabels {R : ℂ → Fin (m+1) → ℂ} {z : ℂ}
    (hi : Function.Injective (R z))
    (hc : ∀ a : ℂ, ContinuousAt (fun w => ∏ j, (a - R w j)) z)
    {S : ℂ → Finset ℂ} (hS : ∀ w, ∀ a ∈ S w, a ∈ range (R w))
    (hl : ∀ a ∈ range (R z), ∀ᶠ v : ℂ × ℂ in 𝓝 (z,a),
      v.2 ∈ range (R v.1) → (v.2 ∈ S v.1 ↔ a ∈ S z)) :
    ∃ (r : ℕ) (g : Fin r → ℂ → ℂ), (∀ j, ContinuousAt (g j) z) ∧
      ∀ᶠ w in 𝓝 z, Function.Injective (fun j => g j w) ∧
        S w = Finset.univ.image (fun j => g j w) := by
  obtain ⟨g,he,hg,hm⟩ := labels R z hi hc
  let J := {j : Fin (m+1) // R z j ∈ S z}
  let e := (Fintype.equivFin J).symm
  refine ⟨Fintype.card J,fun j => g (e j).val,fun j => hg _,?_⟩
  have hmem : ∀ᶠ w in 𝓝 z, ∀ j, g j w ∈ S w ↔ R z j ∈ S z := by
    refine eventually_all.mpr fun j => ?_
    have ht := (hg j).tendsto
    rw [he j] at ht
    have hp := tendsto_id.prodMk_nhds ht
    filter_upwards [hp.eventually (hl (R z j) (mem_range_self _)),hm] with w hw hmw
    apply hw
    change g j w ∈ range (R w)
    rw [← hmw.2]
    exact mem_range_self j
  filter_upwards [hm,hmem] with w hw hn
  refine ⟨hw.1.comp (Subtype.val_injective.comp e.injective),?_⟩
  ext a
  rw [Finset.mem_image]
  constructor
  · intro ha
    obtain ⟨j,rfl⟩ := hw.2.symm ▸ hS w a ha
    let k : J := ⟨j,(hn j).mp ha⟩
    exact ⟨e.symm k,Finset.mem_univ _,by rw [e.apply_symm_apply]⟩
  rintro ⟨j,_,rfl⟩
  exact (hn _).mpr (e j).property

lemma deriv_split (r : Fin (m+1) → ℂ) (hi : Function.Injective r) (j : Fin (m+1)) :
    deriv (fun y : ℂ => ∏ k, (y - r k)) (r j) ≠ 0 := by
  let f := fun y : ℂ => ∏ k ∈ Finset.univ.erase j, (y - r k)
  have he : (fun y : ℂ => ∏ k, (y - r k)) = (fun y => (y - r j) * f y) := by
    ext y
    exact (Finset.mul_prod_erase Finset.univ (fun k => y-r k) (Finset.mem_univ j)).symm
  have hf : DifferentiableAt ℂ f (r j) :=
    DifferentiableAt.fun_finsetProd (fun _ _ => differentiableAt_id.sub_const _)
  have hh := ((hasDerivAt_id' (r j)).sub_const (r j)).fun_mul hf.hasDerivAt
  rw [he,hh.deriv]
  simp only [sub_self,zero_mul,add_zero,one_mul]
  exact Finset.prod_ne_zero_iff.mpr fun k hk =>
    sub_ne_zero.mpr (hi.ne (Finset.mem_erase.mp hk).1.symm)

end TeamLoci.Geometry
end

noncomputable section
namespace TeamLoci.Geometry
open Set Metric Filter MvPolynomial
open scoped Classical Topology

variable {m : ℕ} {I : Type}
variable {D : MvPolynomial I ℂ} {P : Fin (m+1) → MvPolynomial I ℂ}
variable {R : (I → ℂ) → Fin (m+1) → ℂ} {S : (I → ℂ) → Finset ℂ}

structure FiniteCover (D : MvPolynomial I ℂ) (P : Fin (m+1) → MvPolynomial I ℂ)
    (R : (I → ℂ) → Fin (m+1) → ℂ) : Prop where
  factor : ∀ x t, t^(m+1) - ∑ j, eval x (P j) * t^j.val = ∏ j, (t-R x j)
  simple : ∀ x, eval x D ≠ 0 → Function.Injective (R x)

structure Selection (D : MvPolynomial I ℂ) (R : (I → ℂ) → Fin (m+1) → ℂ)
    (S : (I → ℂ) → Finset ℂ) : Prop where
  sub : ∀ x, ∀ y ∈ S x, y ∈ range (R x)
  locally : ∀ x, eval x D ≠ 0 → ∀ y ∈ range (R x),
    ∀ᶠ v : (I → ℂ) × ℂ in 𝓝 (x,y),
      v.2 ∈ range (R v.1) → (v.2 ∈ S v.1 ↔ y ∈ S x)

lemma FiniteCover.root (h : FiniteCover D P R) {x : I → ℂ} {y : ℂ}
    (hy : y ∈ range (R x)) : y^(m+1) = ∑ j, eval x (P j) * y^j.val := by
  obtain ⟨k,rfl⟩ := hy
  rw [← sub_eq_zero,h.factor]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)

lemma FiniteCover.regular (h : FiniteCover D P R) {x : I → ℂ} {y : ℂ}
    (hx : eval x D ≠ 0) (hy : y ∈ range (R x)) :
    deriv (fun t => t^(m+1) - ∑ j, eval x (P j) * t^j.val) y ≠ 0 := by
  obtain ⟨k,rfl⟩ := hy
  simp_rw [h.factor]
  exact deriv_split _ (h.simple _ hx) k

lemma Selection.card (h : Selection D R S) (x : I → ℂ) : (S x).card ≤ m+1 := by
  have hs : S x ⊆ Finset.univ.image (R x) := by
    intro y hy
    obtain ⟨j,rfl⟩ := h.sub x y hy
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (by simp))

variable [DecidableEq I]

lemma FiniteCover.labels (h : FiniteCover D P R) (s : Selection D R S) :
    ContinuousSheets D S := by
  intro i x z hz
  refine sublabels (R := fun w => R (line x i w)) (S := fun w => S (line x i w))
    (h.simple _ hz) ?_ (fun _ => s.sub _) ?_
  · intro a
    simp_rw [← h.factor]
    apply continuousAt_const.sub
    exact tendsto_finsetSum _ fun j _ =>
      ((line_diff x i (P j) z).continuousAt.mul continuousAt_const).tendsto
  intro a ha
  have hc : Continuous (fun v : ℂ × ℂ => (line x i v.1,v.2)) :=
    ((continuous_line x i).comp continuous_fst).prodMk continuous_snd
  exact (hc.continuousAt (x := (z,a))).tendsto.eventually (s.locally _ hz a ha)

lemma FiniteCover.sheets (h : FiniteCover D P R) (s : Selection D R S) :
    Sheets D S :=
  holomorphic_sheets (h.labels s) P (fun x y hy => h.root (s.sub x y hy))
    (fun x hx y hy => h.regular hx (s.sub x y hy))

variable [Fintype I]

theorem FiniteCover.separator (h : FiniteCover D P R) (s : Selection D R S)
    (G : MvPolynomial I ℂ) :
    ∃ Q : MvPolynomial I ℂ, ∀ x, eval x Q = 0 ↔ eval x D = 0 ∨ eval x G ∈ S x :=
  sheet_product (h.sheets s) G P (m+1) s.card (fun x y hy => h.root (s.sub x y hy))

theorem FiniteCover.exhaust (h : FiniteCover D P R) (s : Selection D R S)
    (G : MvPolynomial I ℂ) (A X : Set (I → ℂ)) (hA : IsClosed A)
    (hZ : ∀ Q : MvPolynomial I ℂ, (∀ x ∈ A, eval x Q = 0) → ∀ x ∈ X, eval x Q = 0)
    (ha : ∀ x, eval x D ≠ 0 → (x ∈ A ↔ eval x G ∈ S x))
    (hd : X ⊆ closure {x | x ∈ X ∧ eval x D ≠ 0}) :
    X ⊆ A :=
  generic_extension (h.sheets s) G P (m+1) s.card (fun x y hy => h.root (s.sub x y hy))
    A X hA hZ ha hd

end TeamLoci.Geometry
end

noncomputable section
namespace TeamLoci.Geometry
open Set Metric Filter MvPolynomial
open scoped Classical Topology

variable {m : ℕ} {I : Type}
variable {D : MvPolynomial I ℂ} {P : Fin (m+1) → MvPolynomial I ℂ}
variable {R : (I → ℂ) → Fin (m+1) → ℂ} {S : (I → ℂ) → Finset ℂ}

lemma poly_path (x v : I → ℂ) (p : MvPolynomial I ℂ) :
    ∃ q : Polynomial ℂ, ∀ z : ℂ, q.eval z = eval (x + z • (v-x)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a,by simp⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    exact ⟨a+b,by simp [ha,hb]⟩
  | mul_X p i hp =>
    obtain ⟨a,ha⟩ := hp
    exact ⟨a*(Polynomial.C (x i) + Polynomial.X * Polynomial.C (v i - x i)),by simp [ha]⟩

lemma generics_near (x : I → ℂ) (hD : D ≠ 0) :
    ∃ γ : ℂ → (I → ℂ), γ 0 = x ∧ Continuous γ ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), eval (γ z) D ≠ 0 := by
  obtain ⟨v,hv⟩ : ∃ v, eval v D ≠ 0 := by
    by_contra! h
    exact hD (MvPolynomial.funext fun u => by rw [h,map_zero])
  let γ (z : ℂ) := x + z • (v-x)
  refine ⟨γ,by simp [γ],continuous_const.add (continuous_id.smul continuous_const),?_⟩
  obtain ⟨q,hq⟩ := poly_path x v D
  have hn : q ≠ 0 := by
    intro e
    apply hv
    simpa [e,add_comm] using (hq 1).symm
  let B := {z | q.IsRoot z} \ {0}
  have hB : IsClosed B := (Polynomial.finite_setOfPred_isRoot hn).sdiff.isClosed
  have h0 : (0 : ℂ) ∈ Bᶜ := fun h => h.2 rfl
  rw [eventually_nhdsWithin_iff]
  filter_upwards [hB.isOpen_compl.mem_nhds h0] with z hz hne he
  exact hz ⟨(hq z).trans he,hne⟩

lemma FiniteCover.dense [DecidableEq I] (h : FiniteCover D P R) (i : I) (hD : D ≠ 0)
    (hd : ∀ x y, eval (Function.update x i y) D = eval x D)
    (hr : ∀ x y, y ∈ range (R x) → y ∈ range (R (Function.update x i y))) :
    {x | x i ∈ range (R x)} ⊆ closure {x | x i ∈ range (R x) ∧ eval x D ≠ 0} := by
  intro x hx
  obtain ⟨γ,h0,hγ,hg⟩ := generics_near x hD
  have hc : ContinuousAt (fun z => ∏ j, (x i - R (γ z) j)) 0 := by
    simp_rw [← h.factor]
    apply continuousAt_const.sub
    exact tendsto_finsetSum _ fun j _ =>
      (((TeamLoci.continuous_pol_eval (P j)).comp hγ).continuousAt.mul continuousAt_const).tendsto
  obtain ⟨g,ge,gc,gm⟩ := closest_branch (fun z => R (γ z)) 0 (x i) (h0.symm ▸ hx) hc
  have ht := ((hγ.continuousAt (x := 0)).update i gc).tendsto
  rw [h0,ge,Function.update_eq_self] at ht
  apply mem_closure_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := {0}ᶜ) ht)
  filter_upwards [hg] with z hz
  exact ⟨by rw [Function.update_self]; exact hr _ _ (gm z),by rw [hd]; exact hz⟩

theorem FiniteCover.exhaust_hypersurface [Fintype I] [DecidableEq I]
    (h : FiniteCover D P R) (s : Selection D R S) (i : I) (hD : D ≠ 0)
    (hd : ∀ x y, eval (Function.update x i y) D = eval x D)
    (hr : ∀ x y, y ∈ range (R x) → y ∈ range (R (Function.update x i y)))
    (A : Set (I → ℂ)) (hA : IsClosed A)
    (hZ : ∀ Q : MvPolynomial I ℂ, (∀ x ∈ A, eval x Q = 0) →
      ∀ x, x i ∈ range (R x) → eval x Q = 0)
    (ha : ∀ x, eval x D ≠ 0 → (x ∈ A ↔ x i ∈ S x)) :
    {x | x i ∈ range (R x)} ⊆ A :=
  h.exhaust s (X i) A _ hA hZ (fun x hx => by rw [eval_X]; exact ha x hx)
    (h.dense i hD hd hr)

end TeamLoci.Geometry
end

noncomputable section
namespace TeamLoci.Geometry
open Set Metric Filter MvPolynomial
open scoped Classical Topology
variable {m : ℕ} {I : Type} [DecidableEq I]
variable {D : MvPolynomial I ℂ} {P : Fin (m+1) → MvPolynomial I ℂ}
variable {R : (I → ℂ) → Fin (m+1) → ℂ}

lemma FiniteCover.invariant (h : FiniteCover D P R) (i : I)
    (hp : ∀ x y j, eval (Function.update x i y) (P j) = eval x (P j)) :
    ∀ x y, y ∈ range (R x) → y ∈ range (R (Function.update x i y)) := by
  intro x y hy
  have he := h.factor (Function.update x i y) y
  simp_rw [hp,h.root hy,sub_self] at he
  obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp he.symm
  exact ⟨j,(sub_eq_zero.mp hj).symm⟩

theorem FiniteCover.closed_dense [Fintype I] (h : FiniteCover D P R) (i : I) (hD : D ≠ 0)
    (hd : ∀ x y, eval (Function.update x i y) D = eval x D)
    (hp : ∀ x y j, eval (Function.update x i y) (P j) = eval x (P j))
    (A : Set (I → ℂ)) (hA : IsClosed A)
    (hsub : ∀ x ∈ A, x i ∈ range (R x))
    (hZ : ∀ Q : MvPolynomial I ℂ, (∀ x ∈ A, eval x Q = 0) →
      ∀ x, x i ∈ range (R x) → eval x Q = 0)
    (hl : ∀ x ∈ A, eval x D ≠ 0 →
      ∀ᶠ y in 𝓝 x, y i ∈ range (R y) → y ∈ A) :
    A = {x | x i ∈ range (R x)} := by
  let S := fun x => (Finset.univ.image (R x)).filter fun t => Function.update x i t ∈ A
  have he (x : I → ℂ) (a : ℂ) : a ∈ S x ↔ a ∈ range (R x) ∧ Function.update x i a ∈ A := by
    simp [S,mem_range]
  have hr := h.invariant i hp
  have hs : Selection D R S := by
    refine ⟨fun x a ha => ((he x a).mp ha).1,?_⟩
    intro x hx a ha
    have hc : ContinuousAt (fun v : (I → ℂ) × ℂ => Function.update v.1 i v.2) (x,a) :=
      continuousAt_fst.update i continuousAt_snd
    by_cases hax : Function.update x i a ∈ A
    · have ht := hl _ hax (by rw [hd]; exact hx)
      filter_upwards [hc.tendsto.eventually ht] with v hv hm
      refine iff_of_true ((he _ _).mpr ⟨hm,hv ?_⟩) ((he _ _).mpr ⟨ha,hax⟩)
      rw [Function.update_self]
      exact hr _ _ hm
    filter_upwards [hc.tendsto.eventually (hA.isOpen_compl.eventually_mem hax)] with v hv _
    exact iff_of_false (fun h' => hv (((he _ _).mp h').2)) (fun h' => hax (((he _ _).mp h').2))
  refine Subset.antisymm hsub (h.exhaust_hypersurface hs i hD hd hr A hA hZ ?_)
  intro x _
  rw [he,Function.update_eq_self]
  exact ⟨fun hx => ⟨hsub x hx,hx⟩,And.right⟩

end TeamLoci.Geometry
end

noncomputable section
namespace TeamLoci.Geometry
open MvPolynomial Set Metric Filter
open scoped Classical Topology
variable {I J : Type} {V A : Set (J → ℂ)}
variable {π : (J → ℂ) → (I → ℂ)} {q : MvPolynomial J ℂ}
structure Projection (V : Set (J → ℂ)) (π : (J → ℂ) → (I → ℂ)) : Prop where
  closed : IsClosed V
  polynomial : ∀ i, ∃ p : MvPolynomial J ℂ, ∀ z, π z i = eval z p
  roots : ∀ q : MvPolynomial J ℂ, ∃ (m : ℕ) (D : MvPolynomial I ℂ)
    (P : Fin (m+1) → MvPolynomial I ℂ) (R : (I → ℂ) → Fin (m+1) → ℂ),
    D ≠ 0 ∧ FiniteCover D P R ∧
    ∀ b y, y ∈ range (R b) ↔ ∃ z ∈ V, π z = b ∧ eval z q = y

lemma Projection.continuous (h : Projection V π) : Continuous π := by
  apply continuous_pi
  intro i
  obtain ⟨p,hp⟩ := h.polynomial i
  simp_rw [hp]
  exact TeamLoci.continuous_pol_eval p

lemma Projection.pull (h : Projection V π) (q : MvPolynomial I ℂ) :
    ∃ p : MvPolynomial J ℂ, ∀ z, eval z p = eval (π z) q := by
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨C a,by simp⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    exact ⟨a+b,by simp [ha,hb]⟩
  | mul_X p i hp =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := h.polynomial i
    exact ⟨a*b,by simp [ha,hb]⟩

lemma Projection.finite [Finite J] (h : Projection V π) (b : I → ℂ) :
    {z ∈ V | π z = b}.Finite := by
  apply Set.Finite.subset (Set.Finite.pi' (t := fun j => (fun z => z j) '' {z ∈ V | π z = b}) ?_)
  · exact fun z hz j => ⟨z,hz,rfl⟩
  intro j
  obtain ⟨_,_,_,R,_,_,he⟩ := h.roots (X j)
  apply (Set.finite_range (R b)).subset
  rintro _ ⟨z,⟨hz,hf⟩,rfl⟩
  exact (he b _).mpr ⟨z,hz,hf,eval_X _⟩

lemma Projection.bound (h : Projection V π) {B : Set (I → ℂ)} (hc : IsCompact B)
    (hb : B.Nonempty) (j : J) :
    ∃ r : ℝ, ∀ z ∈ V, π z ∈ B → z j ∈ closedBall (0 : ℂ) r := by
  obtain ⟨m,D,P,R,_,hm,he⟩ := h.roots (X j)
  let g := fun b => 1 + ∑ k, ‖eval b (P k)‖
  have hg : Continuous g := continuous_const.add (continuous_finsetSum _ fun k _ =>
    (TeamLoci.continuous_pol_eval (P k)).norm)
  obtain ⟨x,_,hx⟩ := hc.exists_isMaxOn hb hg.continuousOn
  refine ⟨g x,fun z hz hB => ?_⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  have hr : z j ∈ range (R (π z)) := (he _ _).mpr ⟨z,hz,rfl,eval_X _⟩
  exact (monic_root_bound _ (hm.root hr)).trans (hx hB)

lemma Projection.compact (h : Projection V π) (hA : IsClosed A) (ha : A ⊆ V)
    {B : Set (I → ℂ)} (hc : IsCompact B) (hb : B.Nonempty) : IsCompact (A ∩ π ⁻¹' B) := by
  choose r hr using h.bound hc hb
  exact (isCompact_pi_infinite fun j => isCompact_closedBall (0 : ℂ) (r j)).of_isClosed_subset
    (hA.inter (hc.isClosed.preimage h.continuous)) fun z hz j => hr j z (ha hz.1) hz.2

def pairMap (π : (J → ℂ) → (I → ℂ)) (q : MvPolynomial J ℂ) (z : J → ℂ) :=
  (π z,eval z q)

lemma Projection.closed_image [Fintype I] (h : Projection V π) (hA : IsClosed A) (ha : A ⊆ V)
    (q : MvPolynomial J ℂ) : IsClosed (pairMap π q '' A) := by
  apply isClosed_iff_frequently.mpr
  intro x hx
  have hc := h.compact hA ha (isCompact_closedBall x.1 1)
    ⟨x.1,mem_closedBall_self zero_le_one⟩
  have hf : Continuous (pairMap π q) := h.continuous.prodMk (TeamLoci.continuous_pol_eval q)
  have hh := (hc.image hf).isClosed
  have ht := (continuousAt_fst (p := x)).tendsto.eventually (closedBall_mem_nhds x.1 zero_lt_one)
  apply Set.image_mono inter_subset_left
  apply isClosed_iff_frequently.mp hh
  refine (hx.and_eventually ht).mono ?_
  rintro _ ⟨⟨z,hz,rfl⟩,hy⟩
  exact ⟨z,⟨hz,hy⟩,rfl⟩

lemma separate {B : Set (J → ℂ)} (hb : B.Finite) (z : J → ℂ) :
    ∃ q : MvPolynomial J ℂ, ∀ w ∈ B, eval w q = eval z q → w = z := by
  have hd : ∀ w : J → ℂ, w ≠ z → ∃ j, z j ≠ w j := by
    intro w hw
    by_contra! he
    exact hw (funext fun j => (he j).symm)
  let S := (hb.sdiff (t := {z})).toFinset
  have ht (w : J → ℂ) (hw : w ∈ S) : w ≠ z := ((hb.sdiff).mem_toFinset.mp hw).2
  choose j hj using fun w : S => hd w (ht _ w.2)
  let f := fun w : S => (X (j w) - C (w.val (j w)) : MvPolynomial J ℂ)
  refine ⟨∏ w : S, f w,?_⟩
  intro w hw he
  by_contra hn
  let v : S := ⟨w,hb.sdiff.mem_toFinset.mpr ⟨hw,hn⟩⟩
  rw [map_prod,map_prod,Finset.prod_eq_zero (Finset.mem_univ v) (by simp [f,v])] at he
  apply (((Finset.prod_ne_zero_iff (s := Finset.univ) (f := fun u : S => eval z (f u))).mpr ?_)) he.symm
  intro u _
  simpa [f] using sub_ne_zero.mpr (hj u)

end TeamLoci.Geometry
end

noncomputable section
namespace TeamLoci.Geometry
open MvPolynomial Set Metric Filter
open scoped Classical Topology
variable {I J : Type} {V A : Set (J → ℂ)}
variable {π : (J → ℂ) → (I → ℂ)} {q : MvPolynomial J ℂ}
variable {m : ℕ}
variable {D : MvPolynomial I ℂ} {P : Fin (m+1) → MvPolynomial I ℂ}
variable {R : (I → ℂ) → Fin (m+1) → ℂ}

lemma FiniteCover.product_continuous (h : FiniteCover D P R) (b : I → ℂ) (a : ℂ) :
    ContinuousAt (fun w => ∏ j, (a-R w j)) b := by
  simp_rw [← h.factor]
  apply continuousAt_const.sub
  exact tendsto_finsetSum _ fun j _ =>
    ((TeamLoci.continuous_pol_eval (P j)).continuousAt.mul continuousAt_const).tendsto

variable [Fintype I] [Finite J]

lemma Projection.lift_near (h : Projection V π) {z : J → ℂ} (hz : z ∈ V)
    {p : (J → ℂ) → Prop} (hp : ∀ᶠ w in 𝓝 z, w ∈ V → p w) :
    ∀ᶠ b in 𝓝 (π z), ∃ w ∈ V, π w = b ∧ p w := by
  obtain ⟨U,hU,ho,hzU⟩ := mem_nhds_iff.mp hp
  obtain ⟨q,hq⟩ := separate (h.finite (π z)) z
  have hc := h.closed_image (h.closed.sdiff ho) sdiff_subset q
  have hn : pairMap π q z ∈ (pairMap π q '' (V \ U))ᶜ := by
    rintro ⟨w,⟨hw,hwu⟩,he⟩
    have e := hq w ⟨hw,congrArg Prod.fst he⟩ (congrArg Prod.snd he)
    exact hwu (e.symm ▸ hzU)
  obtain ⟨_,_,_,R,_,hf,he⟩ := h.roots q
  obtain ⟨g,hg,hgc,hgr⟩ := closest_branch R (π z) (eval z q)
    ((he _ _).mpr ⟨z,hz,rfl,rfl⟩) (hf.product_continuous _ _)
  have ht : Tendsto (fun b => (b,g b)) (𝓝 (π z)) (𝓝 (pairMap π q z)) := by
    unfold pairMap
    rw [← hg]
    exact (continuousAt_id.prodMk hgc).tendsto
  filter_upwards [ht.eventually (hc.isOpen_compl.eventually_mem hn)] with b hb
  obtain ⟨w,hw,hwπ,hew⟩ := (he _ _).mp (hgr b)
  refine ⟨w,hw,hwπ,hU ?_ hw⟩
  exact of_not_not fun hu => hb ⟨w,⟨hw,hu⟩,Prod.ext hwπ hew⟩

omit [Fintype I] in
lemma FiniteCover.local_root (h : FiniteCover D P R) {b : I → ℂ} {a : ℂ}
    (hb : eval b D ≠ 0) (ha : a ∈ range (R b)) :
    ∃ g : (I → ℂ) → ℂ, ∀ᶠ v : (I → ℂ) × ℂ in 𝓝 (b,a),
      v.2 ∈ range (R v.1) → g v.1 = v.2 := by
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨g,hg,hgc,he⟩ := TeamLoci.Geometry.labels R b (h.simple b hb) (h.product_continuous _)
  refine ⟨g i,?_⟩
  have ht : ∀ᶠ v : (I → ℂ) × ℂ in 𝓝 (b,R b i), ∀ j, g j v.1 = v.2 → j = i := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ _ => hj
    have hn : g j b - R b i ≠ 0 := by rw [hg]; exact sub_ne_zero.mpr ((h.simple b hb).ne hj)
    have hc : ContinuousAt (fun v : (I → ℂ) × ℂ => g j v.1 - v.2) (b,R b i) :=
      ((hgc j).comp continuousAt_fst).sub continuousAt_snd
    filter_upwards [hc.eventually_ne hn] with v hv
    exact fun e => absurd (sub_eq_zero.mpr e) hv
  filter_upwards [ht,continuousAt_fst.tendsto.eventually he] with v hv he' hm
  rw [← he'.2] at hm
  obtain ⟨j,hj⟩ := hm
  exact hv j hj ▸ hj

lemma Projection.value_near (h : Projection V π) (hA : IsClosed A) (ha : A ⊆ V)
    (hf : FiniteCover D P R)
    (he : ∀ b y, y ∈ range (R b) ↔ ∃ z ∈ V, π z = b ∧ eval z q = y)
    (hl : ∀ z ∈ A, eval (π z) D ≠ 0 → ∀ᶠ w in 𝓝 z, w ∈ V → w ∈ A)
    {b : I → ℂ} {a : ℂ} (hb : eval b D ≠ 0) (hy : a ∈ range (R b)) :
    ∀ᶠ v : (I → ℂ) × ℂ in 𝓝 (b,a), v.2 ∈ range (R v.1) →
      (v ∈ pairMap π q '' A ↔ (b,a) ∈ pairMap π q '' A) := by
  by_cases hm : (b,a) ∈ pairMap π q '' A
  · obtain ⟨g,hg⟩ := hf.local_root hb hy
    obtain ⟨z,hz,hez⟩ := hm
    have hc : Continuous (pairMap π q) := h.continuous.prodMk (TeamLoci.continuous_pol_eval q)
    have ht := hc.continuousAt (x := z)
    rw [ContinuousAt,hez] at ht
    have hp : ∀ᶠ w in 𝓝 z, w ∈ V → (w ∈ A ∧ g (π w) = eval w q) := by
      filter_upwards [ht.eventually hg,hl z hz (by rw [show π z = b from congrArg Prod.fst hez]
                                                   exact hb)] with w hw hlw hwv
      exact ⟨hlw hwv,hw ((he _ _).mpr ⟨w,hwv,rfl,rfl⟩)⟩
    have hh := h.lift_near (ha hz) hp
    rw [show π z = b from congrArg Prod.fst hez] at hh
    filter_upwards [hg,continuousAt_fst.tendsto.eventually hh] with v hv hhv hr
    obtain ⟨w,_,hw,hwA,hwg⟩ := hhv
    rw [hw] at hwg
    exact iff_of_true ⟨w,hwA,Prod.ext hw (hwg.symm.trans (hv hr))⟩ ⟨z,hz,hez⟩
  filter_upwards [(h.closed_image hA ha q).isOpen_compl.eventually_mem hm] with v hv _
  exact iff_of_false hv hm

end TeamLoci.Geometry
end

noncomputable section
namespace TeamLoci.Geometry
open MvPolynomial Set Metric Filter
open scoped Classical Topology
variable {I J : Type} {V A : Set (J → ℂ)}
variable {π : (J → ℂ) → (I → ℂ)} {q : MvPolynomial J ℂ}
variable {m : ℕ}

lemma enumerate (r : Multiset ℂ) (hr : r.card = m) :
    ∃ g : Fin m → ℂ, r = Finset.univ.val.map g := by
  obtain ⟨l,rfl⟩ := Quotient.exists_rep r
  change (l : Multiset ℂ).card = m at hr
  rw [Multiset.coe_card] at hr
  subst m
  refine ⟨l.get,?_⟩
  rw [Fin.univ_def]
  change (l : Multiset ℂ) = ((List.finRange l.length).map l.get : List ℂ)
  rw [← List.ofFn_eq_map,List.ofFn_get]

lemma split_monic (p : Polynomial ℂ) (hp : p.Monic) (hd : p.natDegree = m+1) :
    ∃ g : Fin (m+1) → ℂ, (∀ t, p.eval t = ∏ j, (t-g j)) ∧
      ((∀ t, p.eval t = 0 → p.derivative.eval t ≠ 0) → Function.Injective g) := by
  have hs := IsAlgClosed.splits p
  obtain ⟨g,hg⟩ := enumerate p.roots (hs.natDegree_eq_card_roots.symm.trans hd)
  refine ⟨g,fun t => ?_,fun h => ?_⟩
  · rw [hs.eval_eq_prod_roots,hp.leadingCoeff,one_mul,hg,Multiset.map_map]
    rfl
  have hn : p.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro t
    rw [Polynomial.count_roots]
    apply le_of_not_gt
    intro hlt
    obtain ⟨ht,ht'⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hp.ne_zero).mp hlt
    exact h t ht ht'
  rw [hg,Multiset.nodup_map_iff_inj_on Finset.univ.nodup] at hn
  exact fun {i j} => hn i (by simp) j (by simp)

lemma monic_expr (p : Polynomial (MvPolynomial I ℂ)) (hp : p.Monic) (hd : p.natDegree = m+1)
    (x : I → ℂ) (t : ℂ) :
    (p.map (eval x)).eval t = t^(m+1) - ∑ j : Fin (m+1), eval x (-p.coeff j.val) * t^j.val := by
  have h := (hp.map (eval x)).as_sum
  rw [hp.natDegree_map,hd] at h
  have he := congrArg (Polynomial.evalRingHom t) h
  simp only [map_add,map_pow,map_sum,map_mul,Polynomial.coe_evalRingHom,
    Polynomial.eval_X,Polynomial.eval_C,Polynomial.coeff_map] at he
  rw [he,← Fin.sum_univ_eq_sum_range]
  simp [Finset.sum_neg_distrib]

lemma cover_of_monic {D : MvPolynomial I ℂ} (p : Polynomial (MvPolynomial I ℂ))
    (hp : p.Monic) (hd : p.natDegree = m+1)
    (hs : ∀ b y, (p.map (eval b)).eval y = 0 → eval b D ≠ 0 →
      (p.derivative.map (eval b)).eval y ≠ 0) :
    ∃ (P : Fin (m+1) → MvPolynomial I ℂ) (R : (I → ℂ) → Fin (m+1) → ℂ),
      FiniteCover D P R ∧ ∀ b y, y ∈ range (R b) ↔ (p.map (eval b)).eval y = 0 := by
  choose R he hi using fun b => split_monic (p.map (eval b)) (hp.map _)
    ((hp.natDegree_map _).trans hd)
  refine ⟨fun j => -p.coeff j.val,R,⟨?_,?_⟩,?_⟩
  · exact fun b y => (monic_expr p hp hd b y).symm.trans (he b y)
  · intro b hb
    exact hi b fun y hy => by rw [Polynomial.derivative_map]; exact hs b y hy hb
  intro b y
  rw [he,Finset.prod_eq_zero_iff]
  simp [mem_range,eq_comm,sub_eq_zero]

section Algebra
variable {B S : Type} [CommRing B] [CommRing S] [IsDomain B] [IsDomain S]
    [Algebra B S] [Module.IsTorsionFree B S] [Algebra.IsIntegral B S]

omit [Module.IsTorsionFree B S] in
lemma contract_nonzero {u : S} (hu : u ≠ 0) :
    ∃ d : B, d ≠ 0 ∧ u ∣ algebraMap B S d := by
  have hn := Ideal.comap_ne_bot_of_integral_mem hu
    (show u ∈ Ideal.span {u} from Ideal.subset_span (mem_singleton u))
    (Algebra.IsIntegral.isIntegral (R := B) u)
  obtain ⟨d,hd,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  exact ⟨d,hne,Ideal.mem_span_singleton.mp hd⟩

lemma critical [IsIntegrallyClosed B] [IsAddTorsionFree B] (s : S) :
    ∃ d : B, d ≠ 0 ∧ Polynomial.aeval s (minpoly B s).derivative ∣ algebraMap B S d := by
  apply contract_nonzero
  have hs := Algebra.IsIntegral.isIntegral (R := B) s
  intro he
  have hd := minpoly.isIntegrallyClosed_dvd hs he
  exact (Polynomial.derivative_ne_zero.mpr (minpoly.natDegree_pos hs).ne')
    (Polynomial.eq_zero_of_dvd_of_degree_lt hd
      (Polynomial.degree_derivative_lt (minpoly.monic hs).ne_zero))

end Algebra

end TeamLoci.Geometry
end

noncomputable section
namespace TeamLoci.Geometry
open MvPolynomial Set Metric Filter
open scoped Classical Topology
variable {I J : Type} {V A : Set (J → ℂ)}
variable {π : (J → ℂ) → (I → ℂ)} {q : MvPolynomial J ℂ}

lemma has_point [Finite J] {L : Ideal (MvPolynomial J ℂ)} (h : L ≠ ⊤) :
    ∃ z : J → ℂ, ∀ p ∈ L, eval z p = 0 := by
  have hn : (zeroLocus ℂ L).Nonempty := by
    by_contra! h₀
    have he := vanishingIdeal_zeroLocus_eq_radical (K := ℂ) L
    rw [h₀,vanishingIdeal_empty] at he
    exact h (Ideal.radical_eq_top.mp he.symm)
  obtain ⟨z,hz⟩ := hn
  exact ⟨z,fun p hp => by simpa only [aeval_eq_eval] using hz p hp⟩

lemma closed_variety (L : Ideal (MvPolynomial J ℂ)) : IsClosed (zeroLocus ℂ L) := by
  apply isClosed_iff_frequently.mpr
  intro z hz p hp
  rw [aeval_eq_eval]
  apply isClosed_iff_frequently.mp
    (isClosed_eq (TeamLoci.continuous_pol_eval p) (continuous_const (y := (0 : ℂ))))
  exact hz.mono fun w hw => by simpa only [aeval_eq_eval,mem_ofPred_eq] using hw p hp

abbrev BasePol (I : Type) := MvPolynomial I ℂ
abbrev proj (p : I → MvPolynomial J ℂ) (z : J → ℂ) (i : I) := eval z (p i)

variable {S : Type} [CommRing S] [Algebra (BasePol I) S]
variable {g : MvPolynomial J ℂ →+* S} {p : I → MvPolynomial J ℂ}

structure Presentation (g : MvPolynomial J ℂ →+* S) (p : I → MvPolynomial J ℂ) : Prop where
  surj : Function.Surjective g
  const : ∀ c : ℂ, g (C c) = algebraMap (BasePol I) S (C c)
  coord : ∀ i, g (p i) = algebraMap (BasePol I) S (X i)

lemma Presentation.specialize (h : Presentation g p) {z : J → ℂ}
    (hz : z ∈ zeroLocus ℂ (RingHom.ker g)) :
    ∃ e : S →+* ℂ, (∀ r, e (g r) = eval z r) ∧
      (∀ r, e (algebraMap (BasePol I) S r) = eval (proj p z) r) := by
  have hk : RingHom.ker g ≤ RingHom.ker (eval z) := by
    intro r hr
    exact RingHom.mem_ker.mpr (by simpa only [aeval_eq_eval] using hz r hr)
  let e := RingHom.liftOfSurjective g h.surj ⟨eval z,hk⟩
  have he : e.comp g = eval z := RingHom.liftOfSurjective_comp _ _ _
  have he' (r) : e (g r) = eval z r := DFunLike.congr_fun he r
  have hh : e.comp (algebraMap (BasePol I) S) = eval (proj p z) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · rw [RingHom.comp_apply,← h.const,he',eval_C,eval_C]
    · rw [RingHom.comp_apply,← h.coord,he',eval_X]
  exact ⟨e,he',fun r => DFunLike.congr_fun hh r⟩

lemma Presentation.specialize_eval (h : Presentation g p) {z : J → ℂ}
    (hz : z ∈ zeroLocus ℂ (RingHom.ker g)) (q : MvPolynomial J ℂ) :
    ∃ e : S →+* ℂ, (∀ r, e (algebraMap (BasePol I) S r) = eval (proj p z) r) ∧
      ∀ r : Polynomial (BasePol I), e (Polynomial.aeval (g q) r) =
        (r.map (eval (proj p z))).eval (eval z q) := by
  obtain ⟨e,he,hc⟩ := h.specialize hz
  have hh : e.comp (Polynomial.aeval (R := BasePol I) (g q)).toRingHom =
      Polynomial.eval₂RingHom (eval (proj p z)) (eval z q) := by
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
        Polynomial.aeval_C,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,hc]
    simp only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
      Polynomial.aeval_X,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,he]
  refine ⟨e,hc,fun r => ?_⟩
  rw [Polynomial.eval_map]
  exact DFunLike.congr_fun hh r

variable [IsDomain S] [Module.IsTorsionFree (BasePol I) S] [Algebra.IsIntegral (BasePol I) S]

lemma minpoly_value {s : S} {b : I → ℂ} {y : ℂ}
    (hy : ((minpoly (BasePol I) s).map (eval b)).eval y = 0) :
    ∃ L : Ideal S, L ≠ ⊤ ∧ ∀ r : Polynomial (BasePol I),
      (r.map (eval b)).eval y = 0 → Polynomial.aeval s r ∈ L := by
  let f := (Polynomial.aeval (R := BasePol I) s).toRingHom
  let e := Polynomial.eval₂RingHom (eval b) y
  have hi : f.IsIntegral := by
    apply RingHom.IsIntegral.tower_top Polynomial.C
    have he : f.comp Polynomial.C = algebraMap (BasePol I) S :=
      RingHom.ext fun a => Polynomial.aeval_C s a
    rw [he]
    exact fun x => Algebra.IsIntegral.isIntegral x
  have hk : RingHom.ker f ≤ RingHom.ker e := by
    intro r hr
    obtain ⟨u,hu⟩ := minpoly.isIntegrallyClosed_dvd
      (Algebra.IsIntegral.isIntegral (R := BasePol I) s) (show Polynomial.aeval s r = 0 from hr)
    rw [RingHom.mem_ker,hu,map_mul]
    rw [Polynomial.eval_map] at hy
    exact mul_eq_zero_of_left hy _
  refine ⟨Ideal.map f (RingHom.ker e),fun htop => RingHom.ker_ne_top e
    ((Ideal.map_eq_top_iff_of_ker_le f hk hi).mp htop),fun r hr => ?_⟩
  rw [Polynomial.eval_map] at hr
  exact Ideal.mem_map_of_mem f (show r ∈ RingHom.ker e from hr)

lemma Presentation.lift_value [Finite J] (h : Presentation g p) {b : I → ℂ} {y : ℂ}
    (hy : ((minpoly (BasePol I) (g q)).map (eval b)).eval y = 0) :
    ∃ z ∈ zeroLocus ℂ (RingHom.ker g), proj p z = b ∧ eval z q = y := by
  obtain ⟨L,hL,hl⟩ := minpoly_value hy
  obtain ⟨z,hz⟩ := has_point (Ideal.comap_ne_top g hL)
  refine ⟨z,?_,?_,?_⟩
  · intro r hr
    rw [aeval_eq_eval]
    exact hz _ (show g r ∈ L by rw [show g r = 0 from hr]; exact L.zero_mem)
  · funext i
    have hh := hl (Polynomial.C (X i - C (b i))) (by simp)
    rw [Polynomial.aeval_C,map_sub,← h.coord,← h.const,← map_sub] at hh
    simpa [proj,sub_eq_zero] using hz (p i - C (b i)) hh
  have hh := hl (Polynomial.X - Polynomial.C (C y)) (by simp)
  rw [map_sub,Polynomial.aeval_X,Polynomial.aeval_C,← h.const,← map_sub] at hh
  simpa [sub_eq_zero] using hz (q - C y) hh

end TeamLoci.Geometry
end

noncomputable section
namespace TeamLoci.Geometry
open MvPolynomial Set Metric Filter
open scoped Classical Topology
variable {I J : Type} {V A : Set (J → ℂ)}
variable {π : (J → ℂ) → (I → ℂ)} {q : MvPolynomial J ℂ}

section
variable {S : Type} [CommRing S] [Algebra (BasePol I) S]
variable {g : MvPolynomial J ℂ →+* S} {p : I → MvPolynomial J ℂ}
variable [IsDomain S] [Module.IsTorsionFree (BasePol I) S] [Algebra.IsIntegral (BasePol I) S]

lemma Presentation.simple [Finite J] (h : Presentation g p) (q : MvPolynomial J ℂ) :
    ∃ D : MvPolynomial I ℂ, D ≠ 0 ∧ ∀ b y,
      ((minpoly (BasePol I) (g q)).map (eval b)).eval y = 0 → eval b D ≠ 0 →
      ((minpoly (BasePol I) (g q)).derivative.map (eval b)).eval y ≠ 0 := by
  obtain ⟨d,hd,u,hu⟩ := critical (B := BasePol I) (g q)
  refine ⟨d,hd,fun b y hy hb he => ?_⟩
  obtain ⟨z,hz,rfl,rfl⟩ := h.lift_value hy
  obtain ⟨e,hc,he'⟩ := h.specialize_eval hz q
  apply hb
  rw [← hc,hu,map_mul,he',he,zero_mul]

lemma Presentation.projection [Finite J] (h : Presentation g p) :
    Projection (zeroLocus ℂ (RingHom.ker g)) (proj p) := by
  refine ⟨closed_variety _,fun i => ⟨p i,fun _ => rfl⟩,fun q => ?_⟩
  have hi := Algebra.IsIntegral.isIntegral (R := BasePol I) (g q)
  obtain ⟨d,hd,hs⟩ := h.simple q
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (minpoly.natDegree_pos hi).ne'
  obtain ⟨P,R,hf,hr⟩ := cover_of_monic _ (minpoly.monic hi) hm hs
  refine ⟨m,d,P,R,hd,hf,fun b y => (hr b y).trans ⟨fun hy => h.lift_value hy,?_⟩⟩
  rintro ⟨z,hz,rfl,rfl⟩
  obtain ⟨e,_,he⟩ := h.specialize_eval hz q
  rw [← he,minpoly.aeval,map_zero]

omit [Module.IsTorsionFree (BasePol I) S] in
lemma Presentation.exception (h : Presentation g p) (q : MvPolynomial J ℂ)
    (hq : ∃ z ∈ zeroLocus ℂ (RingHom.ker g), eval z q ≠ 0) :
    ∃ D : MvPolynomial I ℂ, D ≠ 0 ∧
      ∀ z ∈ zeroLocus ℂ (RingHom.ker g), eval z q = 0 → eval (proj p z) D = 0 := by
  obtain ⟨z,hz,he⟩ := hq
  have hn : g q ≠ 0 := by
    obtain ⟨e,he',_⟩ := h.specialize hz
    exact fun hq => he (by rw [← he',hq,map_zero])
  obtain ⟨d,hd,u,hu⟩ := contract_nonzero (B := BasePol I) hn
  refine ⟨d,hd,fun w hw hq => ?_⟩
  obtain ⟨e,he',hc⟩ := h.specialize hw
  rw [← hc,hu,map_mul,he',hq,zero_mul]

end

def Exceptional (V : Set (J → ℂ)) (π : (J → ℂ) → (I → ℂ)) : Prop :=
  ∀ q : MvPolynomial J ℂ, (∃ z ∈ V, eval z q ≠ 0) →
    ∃ D : MvPolynomial I ℂ, D ≠ 0 ∧ ∀ z ∈ V, eval z q = 0 → eval (π z) D = 0

lemma normalize_generators [Finite J] {S : Type} [CommRing S] [IsDomain S] [Algebra ℂ S]
    (g : MvPolynomial J ℂ →ₐ[ℂ] S) (hs : Function.Surjective g) (f : BasePol I →ₐ[ℂ] S)
    (hi : Function.Injective f) (hint : f.IsIntegral) :
    ∃ π : (J → ℂ) → I → ℂ, Projection (zeroLocus ℂ (RingHom.ker g.toRingHom)) π ∧
      Exceptional (zeroLocus ℂ (RingHom.ker g.toRingHom)) π := by
  let a : Algebra (BasePol I) S := f.toRingHom.toAlgebra
  let _ : Module (BasePol I) S := a.toModule
  let _ : SMul (BasePol I) S := a.toSMul
  have : Module.IsTorsionFree (BasePol I) S :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hi
  have : Algebra.IsIntegral (BasePol I) S := ⟨hint⟩
  choose p hp using fun i => hs (f (X i))
  have h : Presentation g.toRingHom p := by
    refine ⟨hs,fun c => ?_,hp⟩
    exact (g.commutes c).trans (f.commutes c).symm
  exact ⟨proj p,h.projection,h.exception⟩

theorem normalization [Finite J] (L : Ideal (MvPolynomial J ℂ)) (h : L.IsPrime) :
    ∃ (n : ℕ) (π : (J → ℂ) → Fin n → ℂ),
      Projection (zeroLocus ℂ L) π ∧ Exceptional (zeroLocus ℂ L) π := by
  obtain ⟨n,f,hi,hint⟩ := exists_integral_inj_algHom_of_fg ℂ (MvPolynomial J ℂ ⧸ L)
  refine ⟨n,?_⟩
  have hh := normalize_generators (Ideal.Quotient.mkₐ ℂ L) (Ideal.Quotient.mkₐ_surjective ℂ L)
    f hi hint
  simpa only [AlgHom.toRingHom_eq_coe,Ideal.Quotient.mkₐ_ker] using hh

end TeamLoci.Geometry
end

noncomputable section
namespace TeamLoci.Geometry
open MvPolynomial Set Metric Filter
open scoped Classical Topology
variable {I J : Type} {V A : Set (J → ℂ)}
variable {π : (J → ℂ) → (I → ℂ)} {q : MvPolynomial J ℂ}

variable {m : ℕ} {D : MvPolynomial I ℂ} {P : Fin (m+1) → MvPolynomial I ℂ}
variable {R : (I → ℂ) → Fin (m+1) → ℂ} {S : (I → ℂ) → Finset ℂ}

lemma Projection.separator [Fintype J] (h : Projection V π) (hf : FiniteCover D P R)
    (hs : Selection D R S) (q : MvPolynomial J ℂ) :
    ∃ p : MvPolynomial J ℂ, ∀ z, eval z p = 0 ↔ eval (π z) D = 0 ∨ eval z q ∈ S (π z) := by
  obtain ⟨d,hd⟩ := h.pull D
  choose p hp using fun i => h.pull (P i)
  have hf' : FiniteCover d p (R ∘ π) := by
    refine ⟨fun z t => ?_,fun z hz => hf.simple _ ((hd z) ▸ hz)⟩
    simp_rw [hp]
    exact hf.factor (π z) t
  have hs' : Selection d (R ∘ π) (S ∘ π) := by
    refine ⟨fun z => hs.sub (π z),?_⟩
    intro z hz a ha
    have hg : Continuous (fun v : (J → ℂ) × ℂ => (π v.1,v.2)) :=
      (h.continuous.comp continuous_fst).prodMk continuous_snd
    exact (hg.continuousAt (x := (z,a))).tendsto.eventually
      (hs.locally _ ((hd z) ▸ hz) _ ha)
  obtain ⟨Q,hQ⟩ := hf'.separator hs' q
  exact ⟨Q,fun z => by rw [hQ,hd]; rfl⟩

variable [Fintype I] [Finite J]

lemma Projection.generic_near (h : Projection V π) {z : J → ℂ} (hz : z ∈ V)
    (hd : D ≠ 0) : ∃ᶠ w in 𝓝 z, w ∈ V ∧ eval (π w) D ≠ 0 := by
  intro he
  have hp : ∀ᶠ w in 𝓝 z, w ∈ V → eval (π w) D = 0 := by
    filter_upwards [he] with w hw hwv
    exact of_not_not fun hn => hw ⟨hwv,hn⟩
  obtain ⟨γ,h0,hγ,hg⟩ := generics_near (π z) hd
  have ht := tendsto_nhdsWithin_of_tendsto_nhds (s := {(0 : ℂ)}ᶜ)
    ((hγ.continuousAt (x := 0)).tendsto)
  rw [h0] at ht
  obtain ⟨x,hx,w,_,heq,hw⟩ := (hg.and (ht.eventually (h.lift_near hz hp))).exists
  exact hx (heq ▸ hw)

lemma Projection.select (h : Projection V π) (ha : A ⊆ V) (hc : IsClosed A)
    (hf : FiniteCover D P R)
    (he : ∀ b y, y ∈ range (R b) ↔ ∃ z ∈ V, π z = b ∧ eval z q = y)
    (hl : ∀ z ∈ A, eval (π z) D ≠ 0 → ∀ᶠ w in 𝓝 z, w ∈ V → w ∈ A) :
    ∃ S : (I → ℂ) → Finset ℂ, Selection D R S ∧
      ∀ b y, y ∈ S b ↔ (b,y) ∈ pairMap π q '' A := by
  let S := fun b => (Finset.univ.image (R b)).filter fun y => (b,y) ∈ pairMap π q '' A
  have hh (b) (y) : y ∈ S b ↔ (b,y) ∈ pairMap π q '' A := by
    refine ⟨fun hy => (Finset.mem_filter.mp hy).2,fun hv => Finset.mem_filter.mpr ⟨?_,hv⟩⟩
    obtain ⟨z,hz,hez⟩ := hv
    have hr : y ∈ range (R b) :=
      (he _ _).mpr ⟨z,ha hz,congrArg Prod.fst hez,congrArg Prod.snd hez⟩
    simpa [mem_range] using hr
  refine ⟨S,⟨?_,?_⟩,hh⟩
  · intro b y hy
    simpa [mem_range] using (Finset.mem_filter.mp hy).1
  intro b hb y hy
  filter_upwards [h.value_near hc ha hf he hl hb hy] with v hv hr
  rw [hh,hh]
  exact hv hr

omit [Finite J] in
lemma Projection.pair_dense [Fintype J] (h : Projection V π) (ha : A ⊆ V) (hc : IsClosed A)
    (hz : ∀ p : MvPolynomial J ℂ, (∀ z ∈ A, eval z p = 0) → ∀ z ∈ V, eval z p = 0)
    (hl : ∀ z ∈ A, eval (π z) D ≠ 0 → ∀ᶠ w in 𝓝 z, w ∈ V → w ∈ A)
    (hd : D ≠ 0) (q : MvPolynomial J ℂ) (z : J → ℂ) (hv : z ∈ V) :
    pairMap π q z ∈ pairMap π q '' A := by
  obtain ⟨m,d,P,R,hd',hf,he⟩ := h.roots q
  have hf' : FiniteCover (d*D) P R :=
    ⟨hf.factor,fun b hb => hf.simple _ fun he' => hb (by rw [map_mul,he',zero_mul])⟩
  have hl' : ∀ z ∈ A, eval (π z) (d*D) ≠ 0 → ∀ᶠ w in 𝓝 z, w ∈ V → w ∈ A :=
    fun x hx hn => hl x hx fun he' => hn (by rw [map_mul,he',mul_zero])
  obtain ⟨S,hs,hm⟩ := h.select ha hc hf' he hl'
  obtain ⟨p,hp⟩ := h.separator hf' hs q
  have hpv := hz p fun x hx => (hp x).mpr (Or.inr ((hm _ _).mpr ⟨x,hx,rfl⟩))
  have ht : Continuous (pairMap π q) := h.continuous.prodMk (TeamLoci.continuous_pol_eval q)
  apply (h.closed_image hc ha q).mem_of_frequently_of_tendsto _ (ht.continuousAt (x := z)).tendsto
  refine (h.generic_near hv (mul_ne_zero hd' hd)).mono fun w hw => ?_
  exact (hm _ _).mp (((hp _).mp (hpv w hw.1)).resolve_left hw.2)

omit [Finite J] in
theorem Projection.closed_dense [Fintype J] (h : Projection V π) (he : Exceptional V π)
    (ha : A ⊆ V) (hc : IsClosed A)
    (hz : ∀ p : MvPolynomial J ℂ, (∀ z ∈ A, eval z p = 0) → ∀ z ∈ V, eval z p = 0)
    (q : MvPolynomial J ℂ) (hq : ∃ z ∈ V, eval z q ≠ 0)
    (hl : ∀ z ∈ A, eval z q ≠ 0 → ∀ᶠ w in 𝓝 z, w ∈ V → w ∈ A) : V ⊆ A := by
  obtain ⟨d,hd,he'⟩ := he q hq
  have hl' : ∀ z ∈ A, eval (π z) d ≠ 0 → ∀ᶠ w in 𝓝 z, w ∈ V → w ∈ A :=
    fun z hza hn => hl z hza fun h₀ => hn (he' z (ha hza) h₀)
  intro z hv
  obtain ⟨p,hp⟩ := separate (h.finite (π z)) z
  obtain ⟨w,hw,heq⟩ := h.pair_dense ha hc hz hl' hd p z hv
  exact hp w ⟨ha hw,congrArg Prod.fst heq⟩ (congrArg Prod.snd heq) ▸ hw

omit [Finite J] in
theorem affine_closed_dense [Fintype J] (L : Ideal (MvPolynomial J ℂ)) (h : L.IsPrime)
    (A : Set (J → ℂ)) (ha : A ⊆ zeroLocus ℂ L) (hc : IsClosed A)
    (hz : ∀ p : MvPolynomial J ℂ, (∀ z ∈ A, eval z p = 0) → ∀ z ∈ zeroLocus ℂ L, eval z p = 0)
    (q : MvPolynomial J ℂ) (hq : ∃ z ∈ zeroLocus ℂ L, eval z q ≠ 0)
    (hl : ∀ z ∈ A, eval z q ≠ 0 → ∀ᶠ w in 𝓝 z, w ∈ zeroLocus ℂ L → w ∈ A) :
    zeroLocus ℂ L ⊆ A := by
  obtain ⟨_,_,hp,he⟩ := normalization L h
  exact hp.closed_dense he ha hc hz q hq hl

end TeamLoci.Geometry
end

noncomputable section
namespace TeamLoci.Geometry
open MvPolynomial Set Filter
open scoped Classical Topology

variable {K : Type} [Fintype K] {L : Ideal (MvPolynomial K ℂ)}
  {U W : Set (K → ℂ)} {q : MvPolynomial K ℂ}

def DenseOnVariety (L : Ideal (MvPolynomial K ℂ)) (A : Set (K → ℂ)) : Prop :=
  ∀ p : MvPolynomial K ℂ, (∀ z ∈ A, eval z p = 0) → ∀ z ∈ zeroLocus ℂ L, eval z p = 0

def principalPatch (L : Ideal (MvPolynomial K ℂ)) (q : MvPolynomial K ℂ) :=
  {z ∈ zeroLocus ℂ L | eval z q ≠ 0}

lemma eq_zero_on_variety (h : L.IsPrime) (p : MvPolynomial K ℂ) :
    (∀ z ∈ zeroLocus ℂ L, eval z p = 0) ↔ p ∈ L := by
  have he := @vanishingIdeal_zeroLocus_eq_radical ℂ ℂ _ _ _ K _ _ L
  rw [h.isRadical.radical] at he
  have hm := mem_vanishingIdeal_iff (k := ℂ) (V := zeroLocus ℂ L) (p := p)
  rw [he] at hm
  simpa only [aeval_eq_eval] using hm.symm

omit [Fintype K] in
lemma closed_zeroLocus_complex (L : Ideal (MvPolynomial K ℂ)) :
    IsClosed (zeroLocus ℂ L) := by
  have he : zeroLocus ℂ L = ⋂ p ∈ L, {z | eval z p = 0} := by
    ext z
    simp only [mem_zeroLocus_iff,aeval_eq_eval,mem_iInter,mem_ofPred_eq]
  rw [he]
  exact isClosed_iInter fun p => isClosed_iInter fun _ =>
    isClosed_eq (continuous_pol_eval p) continuous_const

lemma patch_dense (h : L.IsPrime) (hq : ∃ z ∈ zeroLocus ℂ L, eval z q ≠ 0) :
    DenseOnVariety L (principalPatch L q) := by
  intro p hp
  apply (eq_zero_on_variety h p).mpr
  have hmul : p*q ∈ L := by
    apply (eq_zero_on_variety h _).mp
    intro z hz
    rw [map_mul]
    by_cases hqz : eval z q = 0
    · rw [hqz,mul_zero]
    rw [hp z ⟨hz,hqz⟩,zero_mul]
  obtain ⟨z,hz,hne⟩ := hq
  exact (h.mul_mem_iff_mem_or_mem.mp hmul).resolve_right fun e =>
    hne ((eq_zero_on_variety h _).mpr e z hz)

lemma patch_dense_half (h : L.IsPrime) (hq : ∃ z ∈ zeroLocus ℂ L, eval z q ≠ 0)
    (hu : principalPatch L q ⊆ U ∪ W) :
    DenseOnVariety L (zeroLocus ℂ L ∩ U) ∨ DenseOnVariety L (zeroLocus ℂ L ∩ W) := by
  by_cases hl : DenseOnVariety L (zeroLocus ℂ L ∩ U)
  · exact Or.inl hl
  unfold DenseOnVariety at hl
  obtain ⟨p,hp,hne⟩ : ∃ p : MvPolynomial K ℂ,
      (∀ z ∈ zeroLocus ℂ L ∩ U, eval z p = 0) ∧ p ∉ L := by
    simp_rw [eq_zero_on_variety h] at hl
    exact not_forall.mp hl |>.imp fun _ => Classical.not_imp.mp
  right
  intro r hr
  apply (eq_zero_on_variety h r).mpr
  have hm : p*r ∈ L := by
    apply (eq_zero_on_variety h _).mp
    apply patch_dense h hq
    intro z hz
    rw [map_mul]
    rcases hu hz with hu'|hw'
    · rw [hp z ⟨hz.1,hu'⟩,zero_mul]
    rw [hr z ⟨hz.1,hw'⟩,mul_zero]
  exact (h.mul_mem_iff_mem_or_mem.mp hm).resolve_left hne

lemma dense_half_all (h : L.IsPrime)
    (hq : ∃ z ∈ zeroLocus ℂ L, eval z q ≠ 0) (hu : IsClosed U) (hw : IsClosed W)
    (hcov : principalPatch L q ⊆ U ∪ W) (hdj : principalPatch L q ∩ (U ∩ W) = ∅)
    (hz : DenseOnVariety L (zeroLocus ℂ L ∩ U)) : principalPatch L q ⊆ U := by
  have he : zeroLocus ℂ L ⊆ zeroLocus ℂ L ∩ U := by
    refine affine_closed_dense L h _ inter_subset_left ((closed_zeroLocus_complex L).inter hu) hz q hq ?_
    intro z hz' hqz
    have hn : z ∉ W := fun hw' =>
      notMem_empty z (hdj ▸ (show z ∈ principalPatch L q ∩ (U ∩ W) from ⟨⟨hz'.1,hqz⟩,hz'.2,hw'⟩))
    filter_upwards [hw.isOpen_compl.mem_nhds hn,
      (continuous_pol_eval q).continuousAt.eventually_ne hqz] with w hw' hqw
    intro hL
    exact ⟨hL,(hcov (show w ∈ principalPatch L q from ⟨hL,hqw⟩)).resolve_right hw'⟩
  exact fun _ hz' => (he hz'.1).2

lemma principal_connected (h : L.IsPrime)
    (hq : ∃ z ∈ zeroLocus ℂ L, eval z q ≠ 0) :
    IsPreconnected (principalPatch L q) ∧ zeroLocus ℂ L ⊆ closure (principalPatch L q) := by
  constructor
  · rw [isPreconnected_iff_subset_of_disjoint_closed]
    intro U W hu hw hcov hdj
    rcases patch_dense_half h hq hcov with hl|hr
    · exact Or.inl (dense_half_all h hq hu hw hcov hdj hl)
    right
    apply dense_half_all h hq hw hu _ _ hr
    · rwa [union_comm]
    rw [inter_comm W U]
    exact hdj
  refine affine_closed_dense L h _ (closure_minimal (fun _ hz => hz.1) (closed_zeroLocus_complex L))
    isClosed_closure (fun p hp => patch_dense h hq p fun z hz => hp z (subset_closure hz)) q hq ?_
  intro z _ hz
  filter_upwards [(continuous_pol_eval q).continuousAt.eventually_ne hz] with w hw
  exact fun hL => subset_closure ⟨hL,hw⟩

theorem affine_connected :
    ∀ (J I : Type) [Fintype J] [Fintype I] (P D : Ideal (MvPolynomial (J ⊕ I) ℂ)),
      P.IsPrime →
      let A := {z ∈ zeroLocus ℂ P | z ∉ zeroLocus ℂ D ∧ (fun j => z (.inr j)) ≠ 0}
      A.Nonempty → IsPreconnected A ∧ zeroLocus ℂ P ⊆ closure A := by
  intro J I _ _ P D hp A hA
  obtain ⟨z,hz⟩ := hA
  have hD := hz.2.1
  rw [mem_zeroLocus_iff] at hD
  obtain ⟨p,hp'⟩ := not_forall.mp hD
  obtain ⟨hpm,hpz⟩ := Classical.not_imp.mp hp'
  rw [aeval_eq_eval] at hpz
  obtain ⟨i,hi⟩ : ∃ i : I, z (.inr i) ≠ 0 := by
    by_contra! he
    exact hz.2.2 (funext he)
  let q := p * X (.inr i)
  have hq : ∃ w ∈ zeroLocus ℂ P, eval w q ≠ 0 := by
    refine ⟨z,hz.1,?_⟩
    rw [show q = _ from rfl,map_mul,eval_X]
    exact mul_ne_zero hpz hi
  have hs : principalPatch P q ⊆ A := by
    intro w hw
    have hneq := hw.2
    unfold q at hneq
    rw [map_mul,eval_X] at hneq
    refine ⟨hw.1,?_,?_⟩
    · intro hd'
      have he := mem_zeroLocus_iff.mp hd' p hpm
      rw [aeval_eq_eval] at he
      exact left_ne_zero_of_mul hneq he
    intro he
    exact right_ne_zero_of_mul hneq (congrFun he i)
  obtain ⟨hc,hc'⟩ := principal_connected hp hq
  exact ⟨hc.subset_closure hs (fun _ hw => hc' hw.1),hc'.trans (closure_mono hs)⟩

end TeamLoci.Geometry
end

noncomputable section
namespace TeamLoci.Geometry
open MvPolynomial Set Metric Filter
open scoped Classical Topology

lemma preconnected_via_singleton {X Y : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [PreconnectedSpace Y]
    (f : X → Y) (hf : Continuous f) (ho : IsOpenMap f)
    (x : X) (hs : ∀ w, f w = f x → w = x) : PreconnectedSpace X := by
  have hm (U : Set X) (hU : IsClopen U) (hne : U.Nonempty) : x ∈ U := by
    have hm' : IsClopen (f '' U) := ⟨hf.isClosedMap _ hU.1,ho _ hU.2⟩
    have ha : f x ∈ f '' U := (hm'.eq_univ (hne.image f)).symm ▸ mem_univ _
    obtain ⟨w,hw,he⟩ := ha
    exact hs w he ▸ hw
  rw [preconnectedSpace_iff_clopen]
  intro U hU
  by_cases hn : U.Nonempty
  · right
    exact eq_univ_of_forall fun w => of_not_not fun hw =>
      hm _ hU.compl ⟨w,hw⟩ (hm _ hU hn)
  exact Or.inl (not_nonempty_iff_eq_empty.mp hn)

variable {I J : Type} [Fintype I] [Fintype J]
    {V : Set (J → ℂ)} {π : (J → ℂ) → (I → ℂ)}

lemma Projection.slice_open (h : Projection V π) (S : Set (J → ℂ)) (B : Set (I → ℂ))
    (hs : S ⊆ V) (hb : MapsTo π S B)
    (hl : ∀ x ∈ S, ∀ᶠ w in 𝓝 x, w ∈ V → π w ∈ B → w ∈ S) :
    IsOpenMap (fun x : S => (⟨π x.val,hb x.property⟩ : B)) := by
  let f := fun x : S => (⟨π x.val,hb x.property⟩ : B)
  intro U hU
  obtain ⟨W,hW,hWU⟩ := isOpen_induced_iff.mp hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  have hxW : x.val ∈ W := by
    change x ∈ Subtype.val ⁻¹' W
    rw [hWU]
    exact hx
  have hd : ∀ᶠ w in 𝓝 x.val, w ∈ V → w ∈ W ∧ (π w ∈ B → w ∈ S) := by
    filter_upwards [hW.mem_nhds hxW,hl _ x.property] with w hw hd' hv
    exact ⟨hw,hd' hv⟩
  have ht : Tendsto (Subtype.val : B → _) (𝓝 (f x)) (𝓝 (π x.val)) :=
    continuous_subtype_val.continuousAt
  filter_upwards [ht.eventually (h.lift_near (hs x.property) hd)] with b hb'
  obtain ⟨z,_,he,hzW,hzS⟩ := hb'
  let z' : S := ⟨z,hzS (he.symm ▸ b.property)⟩
  exact ⟨z',show z' ∈ U from hWU ▸ (show z' ∈ Subtype.val ⁻¹' W from hzW),Subtype.ext he⟩

lemma Projection.local_connected (h : Projection V π) (u : J → ℂ) (hu : u ∈ V)
    (W : Set (J → ℂ)) (hW : W ∈ 𝓝 u) :
    ∃ S ∈ 𝓝[V] u, S ⊆ V ∩ W ∧ IsCompact S ∧ IsPreconnected S := by
  let D := {z ∈ V | π z = π u} \ {u}
  have hd : IsClosed D := ((h.finite (π u)).sdiff).isClosed
  have hnu : u ∈ Dᶜ := fun e => e.2 rfl
  obtain ⟨r,hr,hm⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem hW (hd.isOpen_compl.mem_nhds hnu))
  have hiso (w : J → ℂ) (hw : w ∈ V) (hw' : w ∈ closedBall u r) (e : π w = π u) :
      w = u := of_not_not fun hne => (hm hw').2 ⟨⟨hw,e⟩,hne⟩
  let K := π '' (V ∩ sphere u r)
  have hK : IsClosed K := (((isCompact_sphere u r).inter_left h.closed).image h.continuous).isClosed
  have huK : π u ∈ Kᶜ := by
    rintro ⟨w,⟨hw,hw'⟩,he⟩
    have heq := mem_sphere.mp hw'
    have e := hiso w hw (mem_closedBall.mpr heq.le) he
    rw [e,dist_self] at heq
    exact hr.ne heq
  obtain ⟨δ,hδ,hδK⟩ := nhds_basis_closedBall.mem_iff.mp (hK.isOpen_compl.mem_nhds huK)
  let B := closedBall (π u) δ
  let S := (V ∩ closedBall u r) ∩ π ⁻¹' B
  have hS : S ∈ 𝓝[V] u :=
    inter_mem (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds u hr)))
      (mem_nhdsWithin_of_mem_nhds (h.continuous.continuousAt (closedBall_mem_nhds _ hδ)))
  have hcomp : IsCompact S :=
    ((isCompact_closedBall u r).inter_left h.closed).inter_right (isClosed_closedBall.preimage h.continuous)
  refine ⟨S,hS,fun _ hw => ⟨hw.1.1,(hm hw.1.2).1⟩,hcomp,?_⟩
  have hl : ∀ x ∈ S, ∀ᶠ w in 𝓝 x, w ∈ V → π w ∈ B → w ∈ S := by
    intro x hx
    have hxr : x ∈ ball u r :=
      mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp hx.1.2)
        (fun e => hδK hx.2 ⟨x,⟨hx.1.1,mem_sphere.mpr e⟩,rfl⟩))
    filter_upwards [isOpen_ball.mem_nhds hxr] with w hw hv hb
    exact ⟨⟨hv,ball_subset_closedBall hw⟩,hb⟩
  let : CompactSpace S := isCompact_iff_compactSpace.mp hcomp
  let : PreconnectedSpace B :=
    isPreconnected_iff_preconnectedSpace.mp (convex_closedBall _ _).isPreconnected
  let f := fun x : S => (⟨π x.val,x.property.2⟩ : B)
  have hfc : Continuous f := (h.continuous.comp continuous_subtype_val).subtype_mk _
  have hfo : IsOpenMap f := h.slice_open S B (fun _ hw => hw.1.1) (fun _ hw => hw.2) hl
  apply isPreconnected_iff_preconnectedSpace.mpr
  refine preconnected_via_singleton f hfc hfo ⟨u,mem_of_mem_nhdsWithin hu hS⟩ ?_
  exact fun w e => Subtype.ext (hiso _ w.property.1.1 w.property.1.2 (congrArg Subtype.val e))

theorem connected_neighborhoods :
    ∀ (A : Type) [Fintype A] (P : Ideal (MvPolynomial A ℂ)), P.IsPrime →
      ∀ u ∈ zeroLocus ℂ P, ∀ W ∈ 𝓝 u, ∃ S ∈ 𝓝[zeroLocus ℂ P] u,
        S ⊆ zeroLocus ℂ P ∩ W ∧ IsCompact S ∧ IsPreconnected S := by
  intro A _ P hp
  obtain ⟨_,_,h,_⟩ := normalization P hp
  exact h.local_connected

end TeamLoci.Geometry
end

noncomputable section
namespace TeamLoci
open TeamProjective OMA.S_wp_hodge_conjecture MvPolynomial Set Metric Filter
open scoped Classical Topology BigOperators
variable {n p d : ℕ} {T : Set (HSpace n)}

lemma same_ray {z w : Vec n} (hz : z ≠ 0) (he : projPt z = projPt w) :
    ∃ c : ℂ, c ≠ 0 ∧ w = c • z := by
  have hw : w ≠ 0 := by
    intro ew
    have ht := R03Orbit.trace_point hz
    rw [he,ew] at ht
    simp [projPt] at ht
  obtain ⟨c,hc,h⟩ := (R03Orbit.projPt_eq_iff hw hz).mp he.symm
  exact ⟨c,hc,funext h⟩
end TeamLoci
end
-- Projective normalization, dimension drop and generic projection

noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set Filter Metric MvPolynomial TeamLoci TeamLoci.Geometry TeamProjective
open scoped Topology Classical
variable {n d p : ℕ} {Y Z : Set (HSpace n)}

abbrev Pol (n : ℕ) := MvPolynomial (Fin (n+1)) ℂ
def reps (Y : Set (HSpace n)) := {z : Vec n | z ≠ 0 ∧ projPt z ∈ Y}
def irr (Y : Set (HSpace n)) := (vanishingIdeal ℂ (reps Y)).IsPrime

lemma reps_smul {z : Vec n} (hz : z ∈ reps Y) {t : ℂ} (ht : t ≠ 0) : t • z ∈ reps Y :=
  ⟨smul_ne_zero ht hz.1,by rw [projPt_smul ht]; exact hz.2⟩

lemma reps_image (hy : ProjAlg n Y) : projPt '' reps Y = Y := by
  obtain ⟨_,_,he⟩ := hy
  exact Subset.antisymm (by rintro _ ⟨z,hz,rfl⟩; exact hz.2) (by
    intro x hx
    obtain ⟨z,hz,rfl,_⟩ := (he x).mp hx
    exact ⟨z,⟨hz,hx⟩,rfl⟩)

lemma reps_vanish {q : Pol n} :
    q ∈ vanishingIdeal ℂ (reps Y) ↔ ∀ z ∈ reps Y, eval z q = 0 := by
  simp only [mem_vanishingIdeal_iff,aeval_eq_eval]

lemma reps_eqns (hy : ProjAlg n Y) :
    ∃ S : Set (Pol n), (∀ q ∈ S, ∃ e, q.IsHomogeneous e) ∧
      ∀ z : Vec n, z ≠ 0 → (projPt z ∈ Y ↔ ∀ q ∈ S, eval z q = 0) := by
  obtain ⟨S,hs,he⟩ := hy
  refine ⟨S,hs,fun z hz => ⟨?_,fun h => (he _).mpr ⟨z,hz,rfl,h⟩⟩⟩
  intro h q hq
  obtain ⟨w,hw,hwe,hh⟩ := (he _).mp h
  obtain ⟨c,_,rfl⟩ := TeamLoci.same_ray hw hwe
  obtain ⟨e,hg⟩ := hs q hq
  rw [scale_eval hg,hh _ hq,mul_zero]

lemma of_reps (hy : ProjAlg n Y) {z : Vec n}
    (hz : z ∈ zeroLocus ℂ (vanishingIdeal ℂ (reps Y))) (hne : z ≠ 0) : z ∈ reps Y := by
  obtain ⟨S,_,he⟩ := reps_eqns hy
  refine ⟨hne,(he z hne).mpr fun q hq => ?_⟩
  rw [← aeval_eq_eval]
  exact hz _ (reps_vanish.mpr fun w hw => (he w hw.1).mp hw.2 q hq)

lemma mem_cone {z : Vec n} (hz : z ∈ reps Y) :
    z ∈ zeroLocus ℂ (vanishingIdeal ℂ (reps Y)) :=
  zeroLocus_vanishingIdeal_le _ hz

lemma reps_ne (h : irr Y) : (reps Y).Nonempty := by
  by_contra! he
  exact h.ne_top (by rw [he,vanishingIdeal_empty])

abbrev RowsAt (n d : ℕ) := Fin (d+1) → Vec n
def linearProj (L : RowsAt n d) (z : Vec n) (i : Fin (d+1)) := eval z (row (L i))
def Avoids (Y : Set (HSpace n)) (L : RowsAt n d) :=
  ∀ z ∈ reps Y, linearProj L z ≠ 0
def Minimal (Y : Set (HSpace n)) (d : ℕ) :=
  ∀ m, m < d → ¬SmallSupport n m Y

lemma linearProj_smul (L : RowsAt n d) (c : ℂ) (z : Vec n) :
    linearProj L (c • z) = c • linearProj L z := by
  funext i
  simp [linearProj,scale_eval (row_hom _)]

lemma linearProj_zero (L : RowsAt n d) : linearProj L 0 = 0 := by
  funext i
  rw [linearProj,row_eval]; simp

lemma small_iff : SmallSupport n d Y ↔ ProjAlg n Y ∧ ∃ L : RowsAt n d, Avoids Y L := by
  refine and_congr_right fun _ => exists_congr fun L => ⟨?_,?_⟩
  · intro h z hz he
    obtain ⟨j,hj⟩ := h z hz.1 hz.2
    exact hj ((row_eval _ _).symm.trans (congrFun he j))
  intro h z hz hv
  by_contra! he
  exact h z ⟨hz,hv⟩ (funext fun j => (row_eval _ _).trans (he j))

lemma minimal_dimension (hy : SmallSupport n p Y) :
    ∃ d ≤ p, Minimal Y d ∧ ∃ L : RowsAt n d, Avoids Y L := by
  have h : ∃ d, SmallSupport n d Y := ⟨p,hy⟩
  exact ⟨Nat.find h,Nat.find_min' h hy,fun _ hm => Nat.find_min h hm,
    (small_iff.mp (Nat.find_spec h)).2⟩

def Missing (L : RowsAt n d) (Y : Set (HSpace n)) (v : Vec d) :=
  ∀ z ∈ reps Y, linearProj L z ≠ v

lemma missing_drop {L : RowsAt n (d+1)} (h : Avoids Y L) (hy : ProjAlg n Y)
    {v : Vec (d+1)} (hv : v ≠ 0) (hm : Missing L Y v) : SmallSupport n d Y := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  let A : RowsAt n d := fun j k => v i * L (i.succAbove j) k - v (i.succAbove j) * L i k
  apply small_iff.mpr
  refine ⟨hy,A,?_⟩
  intro z hz he
  have hh : ∀ j, v i * linearProj L z (i.succAbove j) = v (i.succAbove j) * linearProj L z i := by
    intro j
    have hj := congrFun he j
    simp only [linearProj,A,row_eval,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum,
      Pi.zero_apply] at hj ⊢
    exact sub_eq_zero.mp hj
  have hf (k) : v i * linearProj L z k = v k * linearProj L z i := by
    induction k using Fin.succAboveCases i with
    | x => rfl
    | p j => exact hh j
  have hn : linearProj L z i ≠ 0 := by
    intro h₀
    apply h z hz
    funext k
    exact (mul_eq_zero.mp ((hf k).trans (by rw [h₀,mul_zero]))).resolve_left hi
  apply hm _ (reps_smul hz (div_ne_zero hi hn))
  rw [linearProj_smul]
  funext k
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,div_eq_iff hn]
  exact hf k

lemma missing_empty {L : RowsAt n 0} (h : Avoids Y L)
    {v : Vec 0} (hv : v ≠ 0) (hm : Missing L Y v) : reps Y = ∅ := by
  refine eq_empty_of_forall_notMem fun z hz => ?_
  have hne (w : Vec 0) (hw : w ≠ 0) : w 0 ≠ 0 :=
    fun e => hw (by funext i; rw [show i = 0 by omega]; exact e)
  have hn := hne _ (h _ hz)
  apply hm _ (reps_smul hz (div_ne_zero (hne _ hv) hn))
  rw [linearProj_smul]
  funext k
  rw [show k = 0 by omega,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hn]

lemma minimal_hits {L : RowsAt n d} (h : Avoids Y L) (hy : ProjAlg n Y)
    (hn : (reps Y).Nonempty) (hm : Minimal Y d) (v : Vec d) (hv : v ≠ 0) :
    ∃ z ∈ reps Y, linearProj L z = v := by
  by_contra! he
  cases d with
  | zero => exact hn.ne_empty (missing_empty h hv he)
  | succ d => exact hm d (Nat.lt_succ_self d) (missing_drop h hy hv he)

end Incidence
end

noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set Filter Metric MvPolynomial TeamLoci TeamLoci.Geometry TeamProjective
open scoped Topology Classical
variable {n d p : ℕ} {Y Z : Set (HSpace n)}

variable {L : RowsAt n d}

def graphVec (L : RowsAt n d) (i : Fin (n+1)) (z : Vec n) : Vec (d+1) :=
  Fin.cons (z i) (linearProj L z)

def vertex (d : ℕ) : Vec (d+1) := Fin.cons 1 (0 : Vec d)

lemma graphVec_smul (L : RowsAt n d) (i : Fin (n+1)) (t : ℂ) (z : Vec n) :
    graphVec L i (t • z) = t • graphVec L i z := by
  funext j
  cases j using Fin.cases <;> simp [graphVec,linearProj_smul]

def lineEq (L : RowsAt n d) (i : Fin (n+1)) (j : Fin (d+1)) :
    MvPolynomial (Fin (d+1+1) ⊕ Fin (n+1)) ℂ :=
  X (.inl 0) * rename Sum.inr (row (L j)) - X (.inl j.succ) * X (.inr i)

lemma lineEq_eval (i : Fin (n+1)) (j : Fin (d+1)) (v : Vec (d+1)) (z : Vec n) :
    eval (Sum.elim v z) (lineEq L i j) =
      v 0 * linearProj L z j - v j.succ * z i := by
  simp only [lineEq,map_sub,map_mul,eval_X,eval_rename]
  rfl

lemma missing_vertex (h : Avoids Y L) (hy : ProjAlg n Y) (i : Fin (n+1)) :
    ∃ Q : Pol (d+1), eval (vertex d) Q ≠ 0 ∧ ∀ z ∈ reps Y, eval (graphVec L i z) Q = 0 := by
  obtain ⟨S,hs,he⟩ := reps_eqns hy
  let E := (rename Sum.inr '' S) ∪ range (lineEq L i)
  have hn : ¬ Elim.hit E (vertex d) := by
    rintro ⟨a,ha⟩
    have hy' : a.val ∈ reps Y := by
      refine ⟨sphere_ne a,(he _ (sphere_ne a)).mpr fun q hq => ?_⟩
      have h₀ := ha _ (.inl ⟨q,hq,rfl⟩) 1
      rw [one_smul,eval_rename] at h₀
      exact h₀
    apply h _ hy'
    funext j
    have hh := ha _ (.inr ⟨j,rfl⟩) 1
    simpa only [one_smul,lineEq_eval,vertex,Fin.cons_zero,Fin.cons_succ,one_mul,Pi.zero_apply,
      zero_mul,sub_zero] using hh
  obtain ⟨Q,hQ,hv⟩ := Elim.certificate E _ ((Elim.miss _ _).mp hn)
  refine ⟨Q,hQ,fun z hz => ?_⟩
  by_contra hne
  apply hz.1 (hv _ hne z ((Elim.vanishes _ _ _).mpr ?_))
  rintro q (⟨q,hq,rfl⟩|⟨j,rfl⟩) t
  · obtain ⟨_,hh⟩ := hs q hq
    rw [eval_rename]
    change eval (t • z) q = 0
    rw [scale_eval hh,(he z hz.1).mp hz.2 q hq,mul_zero]
  rw [lineEq_eval,linearProj_smul]
  simp only [graphVec,Fin.cons_zero,Fin.cons_succ,Pi.smul_apply,smul_eq_mul]
  ring

lemma homogeneous_witness (h : Avoids Y L) (hy : ProjAlg n Y) (i : Fin (n+1)) :
    ∃ (e : ℕ) (Q : Pol (d+1)), Q.IsHomogeneous e ∧ eval (vertex d) Q ≠ 0 ∧
      ∀ z ∈ reps Y, eval (graphVec L i z) Q = 0 := by
  obtain ⟨Q,hQ,hv⟩ := missing_vertex h hy i
  let R := Q * X 0
  have hr : eval (vertex d) R ≠ 0 := by
    simpa [R,vertex] using hQ
  obtain ⟨e,he,hne⟩ : ∃ e ∈ Finset.range (R.totalDegree+1),
      eval (vertex d) (homogeneousComponent e R) ≠ 0 := by
    by_contra! hh
    apply hr
    conv_lhs => rw [← sum_homogeneousComponent R]
    rw [map_sum]
    exact Finset.sum_eq_zero hh
  refine ⟨e,homogeneousComponent e R,homogeneousComponent_mem _ _,hne,fun z hz => ?_⟩
  refine component_zero R _ (fun t => ?_) _ he
  by_cases ht : t = 0
  · simp [R,ht]
  rw [← graphVec_smul]
  simp [R,hv _ (reps_smul hz ht)]

lemma leading_top {e : ℕ} {Q : Pol (d+1)} (h : Q.IsHomogeneous e) :
    ((finSuccEquiv ℂ (d+1)) Q).coeff e = C (eval (vertex d) Q) := by
  let p := (finSuccEquiv ℂ (d+1)) Q
  have hh : p.coeff e = C (eval (0 : Vec d) (p.coeff e)) := by
    have hc := h.finSuccEquiv_coeff_isHomogeneous e 0 (add_zero e)
    by_cases hn : p.coeff e = 0
    · simp [hn]
    have ht := totalDegree_eq_zero_iff_eq_C.mp (hc.totalDegree hn)
    change p.coeff e = _ at ht
    rw [ht,eval_C]
  have he : p.map (eval (0 : Vec d)) =
      Polynomial.C (eval (vertex d) Q) * Polynomial.X ^ e := by
    apply Polynomial.funext
    intro t
    rw [show p = _ from rfl,← eval_eq_eval_mv_eval',Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X]
    have ht : (Fin.cons t (0 : Vec d) : Vec (d+1)) = t • vertex d := by
      funext j
      cases j using Fin.cases <;> simp [vertex]
    rw [ht,scale_eval h,mul_comm]
  have hc := congrArg (fun r : Polynomial ℂ => r.coeff e) he
  simp only [Polynomial.coeff_map,Polynomial.coeff_C_mul_X_pow,if_true] at hc
  exact hh.trans (congrArg C hc)

lemma monic_relation (h : Avoids Y L) (hy : ProjAlg n Y) (i : Fin (n+1)) :
    ∃ R : Polynomial (Pol d), R.Monic ∧
      ∀ z ∈ reps Y, (R.map (eval (linearProj L z))).eval (z i) = 0 := by
  obtain ⟨e,Q,hg,hn,he⟩ := homogeneous_witness h hy i
  let r := finSuccEquiv ℂ (d+1) Q
  have hq : Q ≠ 0 := fun e => hn (by rw [e,map_zero])
  refine ⟨Polynomial.C (C (eval (vertex d) Q)⁻¹) * r,?_,?_⟩
  · apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one e
    · refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_C,zero_add,natDegree_finSuccEquiv]
      exact (degreeOf_le_totalDegree _ _).trans (hg.totalDegree hq).le
    rw [Polynomial.coeff_C_mul,leading_top hg,← map_mul,inv_mul_cancel₀ hn,map_one]
  intro z hz
  rw [Polynomial.map_mul,Polynomial.eval_mul,← eval_eq_eval_mv_eval']
  exact mul_eq_zero_of_right _ (he z hz)

end Incidence
end

noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set Filter Metric MvPolynomial TeamLoci TeamLoci.Geometry TeamProjective
open scoped Topology Classical
variable {n d p : ℕ} {Y Z : Set (HSpace n)}
variable {L : RowsAt n d}

abbrev repIdeal (Y : Set (HSpace n)) := vanishingIdeal ℂ (reps Y)
abbrev repQuot (Y : Set (HSpace n)) := Pol n ⧸ repIdeal Y
abbrev repCone (Y : Set (HSpace n)) := zeroLocus ℂ (repIdeal Y)

def coordMap (Y : Set (HSpace n)) (L : RowsAt n d) : Pol d →+* repQuot Y :=
  eval₂Hom ((Ideal.Quotient.mk (repIdeal Y)).comp C) (fun j => Ideal.Quotient.mk _ (row (L j)))

def atPoint {z : Vec n} (hz : z ∈ reps Y) : repQuot Y →+* ℂ :=
  Ideal.Quotient.lift _ (eval z) (fun _ h => reps_vanish.mp h _ hz)

lemma atPoint_mk {z : Vec n} (hz : z ∈ reps Y) (P : Pol n) :
    atPoint hz (Ideal.Quotient.mk (repIdeal Y) P) = eval z P := rfl

lemma rep_zero {b : repQuot Y} (h : ∀ z, ∀ hz : z ∈ reps Y, atPoint hz b = 0) : b = 0 := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective b
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (reps_vanish.mpr h)

lemma atPoint_coord {z : Vec n} (hz : z ∈ reps Y) :
    (atPoint hz).comp (coordMap Y L) = eval (linearProj L z) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply,coordMap,eval₂Hom_C,RingHom.comp_apply,atPoint_mk,eval_C,eval_C]
  intro i
  rw [RingHom.comp_apply,coordMap,eval₂Hom_X',atPoint_mk,eval_X]
  rfl

lemma coord_injective (h : Avoids Y L) (hy : ProjAlg n Y) (hne : (reps Y).Nonempty)
    (hm : Minimal Y d) : Function.Injective (coordMap Y L) := by
  intro p q he
  apply MvPolynomial.funext
  intro x
  apply closure_minimal _ (isClosed_eq (continuous_pol_eval p) (continuous_pol_eval q))
    (dense_compl_singleton (0 : Vec d) x)
  intro y hy'
  obtain ⟨z,hz,rfl⟩ := minimal_hits h hy hne hm y hy'
  change eval _ p = eval _ q
  rw [← atPoint_coord hz,RingHom.comp_apply,RingHom.comp_apply,he]

lemma coord_integral_X (h : Avoids Y L) (hy : ProjAlg n Y) (i : Fin (n+1)) :
    (coordMap Y L).IsIntegralElem (Ideal.Quotient.mk (repIdeal Y) (X i)) := by
  obtain ⟨R,hR,he⟩ := monic_relation h hy i
  refine ⟨R,hR,rep_zero fun z hz => ?_⟩
  let x := Ideal.Quotient.mk (repIdeal Y) (X i)
  have hh : (atPoint hz).comp (Polynomial.eval₂RingHom (coordMap Y L) x) =
      Polynomial.eval₂RingHom (eval (linearProj L z)) (z i) := by
    apply Polynomial.ringHom_ext
    · intro p
      simp only [RingHom.comp_apply,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C]
      exact DFunLike.congr_fun (atPoint_coord hz) p
    simp only [RingHom.comp_apply,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,x,atPoint_mk,eval_X]
  have h₀ := he z hz
  rw [Polynomial.eval_map] at h₀
  exact (DFunLike.congr_fun hh R).trans h₀

lemma coord_integral (h : Avoids Y L) (hy : ProjAlg n Y) : (coordMap Y L).IsIntegral := by
  intro x
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C c =>
    have he : Ideal.Quotient.mk (repIdeal Y) (C c) = coordMap Y L (C c) := by
      rw [coordMap,eval₂Hom_C]; rfl
    rw [he]
    exact RingHom.isIntegralElem_map _
  | add p q hp hq =>
    rw [map_add]
    exact RingHom.IsIntegralElem.add _ hp hq
  | mul_X p i hp =>
    rw [map_mul]
    exact RingHom.IsIntegralElem.mul _ hp (coord_integral_X h hy i)

theorem cone_projection (h : Avoids Y L) (hy : ProjAlg n Y) (hi : irr Y)
    (hm : Minimal Y d) :
    Projection (repCone Y) (linearProj L) ∧ Exceptional (repCone Y) (linearProj L) := by
  have : (repIdeal Y).IsPrime := hi
  let a : Algebra (BasePol (Fin (d + 1))) (MvPolynomial (Fin (n + 1)) ℂ ⧸ repIdeal Y) :=
    (coordMap Y L).toAlgebra
  let _ : Module (BasePol (Fin (d + 1))) (MvPolynomial (Fin (n + 1)) ℂ ⧸ repIdeal Y) := a.toModule
  let _ : SMul (BasePol (Fin (d + 1))) (MvPolynomial (Fin (n + 1)) ℂ ⧸ repIdeal Y) := a.toSMul
  have : Module.IsTorsionFree (BasePol (Fin (d + 1))) (MvPolynomial (Fin (n + 1)) ℂ ⧸ repIdeal Y) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (coord_injective h hy (reps_ne hi) hm)
  have : Algebra.IsIntegral (BasePol (Fin (d + 1))) (MvPolynomial (Fin (n + 1)) ℂ ⧸ repIdeal Y) :=
    ⟨coord_integral h hy⟩
  let g := Ideal.Quotient.mk (repIdeal Y)
  have hp : Presentation g (fun j => row (L j)) := by
    refine ⟨Ideal.Quotient.mk_surjective,fun c => ?_,fun j => ?_⟩
    · change g (C c) = coordMap Y L (C c)
      rw [coordMap,eval₂Hom_C]; rfl
    change g (row (L j)) = coordMap Y L (X j)
    rw [coordMap,eval₂Hom_X']
  have hk : RingHom.ker g = repIdeal Y := Ideal.mk_ker
  unfold repCone
  rw [← hk]
  exact ⟨hp.projection,hp.exception⟩

lemma strict_avoidance (h : Avoids Y L) (hy : ProjAlg n Y) (hi : irr Y) (hm : Minimal Y d)
    (hz : ProjAlg n Z) (hs : Z ⊂ Y) : ∃ v, v ≠ 0 ∧ Missing L Z v := by
  obtain ⟨x,hx,hxz⟩ := exists_of_ssubset hs
  rw [← reps_image hy] at hx
  obtain ⟨z,hz',rfl⟩ := hx
  obtain ⟨S,_,he⟩ := reps_eqns hz
  rw [he _ hz'.1] at hxz
  push Not at hxz
  obtain ⟨q,hq,hne⟩ := hxz
  obtain ⟨D,hD,hd⟩ := (cone_projection h hy hi hm).2 q ⟨z,mem_cone hz',hne⟩
  obtain ⟨v,hv⟩ : ∃ v, eval v ((X 0) * D) ≠ 0 := by
    by_contra! hh
    exact mul_ne_zero (X_ne_zero _) hD (MvPolynomial.funext fun v => by rw [hh,map_zero])
  rw [map_mul,eval_X] at hv
  refine ⟨v,fun e => left_ne_zero_of_mul hv (congrFun e 0),?_⟩
  intro w hw hwv
  have hw' : w ∈ reps Y := ⟨hw.1,hs.1 hw.2⟩
  exact right_ne_zero_of_mul hv (hwv ▸ hd w (mem_cone hw') ((he w hw.1).mp hw.2 q hq))

def Smaller (n d : ℕ) (Z : Set (HSpace n)) : Prop :=
  match d with
  | 0 => Z = ∅
  | k+1 => SmallSupport n k Z

theorem strict_smaller (h : Avoids Y L) (hy : ProjAlg n Y) (hi : irr Y) (hm : Minimal Y d)
    (hz : ProjAlg n Z) (hs : Z ⊂ Y) : Smaller n d Z := by
  obtain ⟨v,hv,he⟩ := strict_avoidance h hy hi hm hz hs
  have ha : Avoids Z L := fun z hx => h z ⟨hx.1,hs.1 hx.2⟩
  cases d with
  | zero =>
    change Z = ∅
    rw [← reps_image hz,missing_empty ha hv he,image_empty]
  | succ d => exact missing_drop ha hz hv he

end Incidence
end
noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set Filter Metric MvPolynomial TeamLoci TeamLoci.Geometry TeamProjective
open scoped Topology Classical
variable {n d p : ℕ} {Y Z : Set (HSpace n)}
def projectiveCut (Y : Set (HSpace n)) (q : Pol n) :=
  {x ∈ Y | ∀ z : Vec n, z ≠ 0 → projPt z = x → ∀ t : ℂ, eval (t • z) q = 0}

lemma projectiveCut_alg (hy : ProjAlg n Y) (q : Pol n) : ProjAlg n (projectiveCut Y q) := by
  obtain ⟨S,hs,he⟩ := reps_eqns hy
  let A := (fun i => homogeneousComponent i q) '' (↑(Finset.range (q.totalDegree+1)) : Set ℕ)
  refine ⟨S ∪ A,?_,?_⟩
  · rintro p (hp|⟨i,_,rfl⟩)
    · exact hs p hp
    exact ⟨i,homogeneousComponent_mem _ _⟩
  intro x
  constructor
  · rintro ⟨hx,hq⟩
    rw [← reps_image hy] at hx
    obtain ⟨z,hz,rfl⟩ := hx
    refine ⟨z,hz.1,rfl,?_⟩
    rintro p (hp|⟨i,hi,rfl⟩)
    · exact (he z hz.1).mp hz.2 p hp
    exact component_zero q z (hq z hz.1 rfl) i hi
  rintro ⟨z,hz,rfl,hq⟩
  refine ⟨(he _ hz).mpr (fun p hp => hq p (.inl hp)),?_⟩
  intro w _ hew t
  obtain ⟨c,_,rfl⟩ := TeamLoci.same_ray hz hew.symm
  rw [smul_smul]
  conv_lhs => rw [← sum_homogeneousComponent q]
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [scale_eval (show (homogeneousComponent i q).IsHomogeneous i from homogeneousComponent_mem _ _),
    hq _ (.inr ⟨i,hi,rfl⟩),mul_zero]

end Incidence
end
noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set Filter MvPolynomial TeamLoci
open scoped Classical Topology
variable {n d : ℕ} {Y Z T : Set (HSpace n)}

lemma empty_alg (n : ℕ) : ProjAlg n ∅ := by
  refine ⟨{1},?_,?_⟩
  · rintro q hq
    rw [mem_singleton_iff] at hq
    subst q
    exact ⟨0,isHomogeneous_one _ _⟩
  intro x
  refine iff_of_false (notMem_empty _) ?_
  rintro ⟨z,_,_,h⟩
  exact one_ne_zero ((map_one (eval z)).symm.trans (h 1 (mem_singleton _)))

lemma union_alg (hy : ProjAlg n Y) (hz : ProjAlg n Z) : ProjAlg n (Y ∪ Z) := by
  obtain ⟨S,hs,he⟩ := reps_eqns hy
  obtain ⟨D,hd,hf⟩ := reps_eqns hz
  refine ⟨{q | ∃ a ∈ S, ∃ b ∈ D, a * b = q},?_,?_⟩
  · rintro _ ⟨a,ha,b,hb,rfl⟩
    obtain ⟨k,hk⟩ := hs a ha
    obtain ⟨l,hl⟩ := hd b hb
    exact ⟨k+l,hk.mul hl⟩
  intro x
  constructor
  · rintro (hx|hx)
    · rw [← reps_image hy] at hx
      obtain ⟨z,hz',rfl⟩ := hx
      refine ⟨z,hz'.1,rfl,?_⟩
      rintro _ ⟨a,ha,b,_,rfl⟩
      rw [map_mul,(he _ hz'.1).mp hz'.2 a ha,zero_mul]
    rw [← reps_image hz] at hx
    obtain ⟨z,hz',rfl⟩ := hx
    refine ⟨z,hz'.1,rfl,?_⟩
    rintro _ ⟨a,_,b,hb,rfl⟩
    rw [map_mul,(hf _ hz'.1).mp hz'.2 b hb,mul_zero]
  rintro ⟨z,hz',rfl,h⟩
  rw [mem_union,he _ hz',hf _ hz']
  by_cases hh : ∀ a ∈ S, eval z a = 0
  · exact .inl hh
  push Not at hh
  obtain ⟨a,ha,ha'⟩ := hh
  right
  intro b hb
  have hm := h (a*b) ⟨a,ha,b,hb,rfl⟩
  rw [map_mul] at hm
  exact (mul_eq_zero.mp hm).resolve_left ha'

lemma inter_alg (hy : ProjAlg n Y) (hz : ProjAlg n Z) : ProjAlg n (Y ∩ Z) := by
  obtain ⟨S,hs,he⟩ := reps_eqns hy
  obtain ⟨D,hd,hf⟩ := reps_eqns hz
  refine ⟨S ∪ D,fun q hq => hq.elim (hs q) (hd q),?_⟩
  intro x
  constructor
  · rintro ⟨h,h'⟩
    rw [← reps_image hy] at h
    obtain ⟨z,hw,rfl⟩ := h
    exact ⟨z,hw.1,rfl,fun q hq => hq.elim ((he _ hw.1).mp hw.2 q) ((hf _ hw.1).mp h' q)⟩
  rintro ⟨z,hw,rfl,h⟩
  exact ⟨(he _ hw).mpr (fun q hq => h q (.inl hq)),(hf _ hw).mpr (fun q hq => h q (.inr hq))⟩

def indexIdeal (Y : Set (HSpace n)) := vanishingIdeal ℂ (reps Y)

lemma index_mono (h : Z ⊆ Y) : indexIdeal Y ≤ indexIdeal Z :=
  fun _ hq => reps_vanish.mpr fun _ hz => reps_vanish.mp hq _ ⟨hz.1,h hz.2⟩

lemma index_reflect (hy : ProjAlg n Y) (hz : ProjAlg n Z)
    (h : indexIdeal Y ≤ indexIdeal Z) : Z ⊆ Y := by
  intro x hx
  rw [← reps_image hz] at hx
  obtain ⟨z,hw,rfl⟩ := hx
  exact (of_reps hy (fun p hp => mem_cone hw p (h hp)) hw.1).2

lemma index_strict (hy : ProjAlg n Y) (hz : ProjAlg n Z) (h : Z ⊂ Y) :
    indexIdeal Y < indexIdeal Z :=
  lt_of_le_not_ge (index_mono h.1) (fun r => h.2 (index_reflect hz hy r))

lemma irr_in_union (hy : ProjAlg n Y) (hi : irr Y) (hz : ProjAlg n Z) (ht : ProjAlg n T)
    (h : Y ⊆ Z ∪ T) : Y ⊆ Z ∨ Y ⊆ T := by
  by_cases e : indexIdeal Z ≤ indexIdeal Y
  · exact Or.inl (index_reflect hz hy e)
  right
  obtain ⟨q,hq,hn⟩ := Set.not_subset.mp (show ¬ (indexIdeal Z : Set (Pol n)) ⊆ indexIdeal Y from e)
  apply index_reflect ht hy
  intro p hp
  apply (hi.mem_or_mem (x := q) ?_).resolve_left hn
  apply reps_vanish.mpr
  intro z hw
  rw [map_mul]
  rcases h hw.2 with r|r
  · rw [reps_vanish.mp hq z ⟨hw.1,r⟩,zero_mul]
  rw [reps_vanish.mp hp z ⟨hw.1,r⟩,mul_zero]

lemma proj_induction (P : Set (HSpace n) → Prop)
    (step : ∀ Y, ProjAlg n Y → (∀ Z, Z ⊂ Y → ProjAlg n Z → P Z) → P Y) :
    ∀ Y, ProjAlg n Y → P Y := by
  intro X
  have hw : WellFounded (fun A B : Set (HSpace n) => indexIdeal B < indexIdeal A) :=
    WellFounded.onFun (f := indexIdeal) wellFounded_gt
  induction X using hw.induction with
  | h X ih =>
    intro hx
    exact step X hx (fun Z hs hz => ih Z (index_strict hx hz hs) hz)
end Incidence
end
noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set Filter MvPolynomial TeamLoci
open scoped Classical Topology
variable {n d : ℕ} {Y Z T : Set (HSpace n)}

lemma eval_line (q : Pol n) (z : Vec n) :
    AnalyticOnNhd ℂ (fun c : ℂ => eval (c • z) q) univ := by
  induction q using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact analyticOnNhd_const
  | add q r hq hr => simp only [map_add]; exact hq.add hr
  | mul_X q i hq =>
    simp only [map_mul,eval_X,Pi.smul_apply,smul_eq_mul]
    exact hq.mul (analyticOnNhd_id.mul analyticOnNhd_const)

lemma projectiveCut_strict {q : Pol n} (hq : q ∉ indexIdeal Y) :
    projectiveCut Y q ⊂ Y := by
  refine ⟨fun _ h => h.1,fun h => hq (reps_vanish.mpr ?_)⟩
  intro z hz
  simpa only [one_smul] using (h hz.2).2 z hz.1 rfl 1

lemma projectiveCut_union {q r : Pol n} (h : q*r ∈ indexIdeal Y) :
    Y = projectiveCut Y q ∪ projectiveCut Y r := by
  refine Subset.antisymm ?_ (union_subset (fun _ a => a.1) (fun _ a => a.1))
  intro x hx
  by_cases hh : x ∈ projectiveCut Y q
  · exact Or.inl hh
  right
  refine ⟨hx,?_⟩
  have hn : ¬∀ z : Vec n, z ≠ 0 → projPt z = x → ∀ t : ℂ, eval (t • z) q = 0 :=
    fun e => hh ⟨hx,e⟩
  push Not at hn
  obtain ⟨z,hz,rfl,t,ht⟩ := hn
  intro w _ hw s
  obtain ⟨a,_,rfl⟩ := same_ray hz hw.symm
  have hc : ∀ᶠ c : ℂ in 𝓝 t, eval (c • z) q ≠ 0 :=
    (continuousOn_univ.mp (eval_line q z).continuousOn).continuousAt.eventually_ne ht
  have he : (fun c : ℂ => eval (c • z) r) = fun _ => 0 := by
    apply (eval_line r z).eq_of_eventuallyEq analyticOnNhd_const (z₀ := t)
    filter_upwards [hc] with c hq
    have hm : eval (c • z) (q*r) = 0 := by
      have hd : ({0}ᶜ : Set ℂ) ⊆ {u | eval (u • z) (q*r) = 0} :=
        fun u hu => reps_vanish.mp h _ (reps_smul ⟨hz,hx⟩ hu)
      exact closure_minimal hd
        (isClosed_eq (continuousOn_univ.mp (eval_line _ _).continuousOn) continuous_const)
        (dense_compl_singleton (0 : ℂ) c)
    rw [map_mul] at hm
    exact (mul_eq_zero.mp hm).resolve_left hq
  rw [smul_smul]
  exact congrFun he _

lemma split_reducible (hy : ProjAlg n Y) (hn : Y.Nonempty) (hi : ¬irr Y) :
    ∃ U V, ProjAlg n U ∧ ProjAlg n V ∧ U ⊂ Y ∧ V ⊂ Y ∧ Y = U ∪ V := by
  by_contra no
  apply hi
  constructor
  · rw [Ideal.ne_top_iff_one]
    obtain ⟨x,hx⟩ := hn
    rw [← reps_image hy] at hx
    obtain ⟨z,hz,rfl⟩ := hx
    intro h
    exact one_ne_zero ((map_one (eval z)).symm.trans (reps_vanish.mp h _ hz))
  intro q r h
  by_contra! hnr
  exact no ⟨_,_,projectiveCut_alg hy q,projectiveCut_alg hy r,
    projectiveCut_strict hnr.1,projectiveCut_strict hnr.2,projectiveCut_union h⟩

end Incidence
end

open OMA.S_wp_hodge_conjecture Set Metric Filter MvPolynomial
open scoped Topology
namespace ProperLocus

-- The radii make the whole complex disk of radius two admissible,
-- including both ends of the line joining x to y.
lemma continueBall {d : Nat} {U : Set (HChartSpace d)}
    {a x y : HChartSpace d} {r : Real} (pos : 0 < r) (sub : ball a r <= U)
    (hx : Membership.mem (ball a (r/8)) x) (hy : Membership.mem (ball a (r/8)) y)
    {f : HChartSpace d -> Complex} (df : DifferentiableOn Complex f U)
    (van : Filter.Eventually (fun u => f u = 0) (nhds x)) : f y = 0 := by
  let l (t : Complex) := x + HSMul.hSMul t (y - x)
  have dl : Differentiable Complex l := by
    have u : Differentiable Complex (fun t : Complex => t) := differentiable_id
    have v : Differentiable Complex (fun _ : Complex => y - x) := differentiable_const _
    exact (differentiable_const x).add (u.smul v)
  have maps : MapsTo l (ball (0:Complex) 2) U := by
    intro t ht
    apply sub
    apply mem_ball.mpr
    have nt : Norm.norm t < 2 := by simpa only [mem_ball, dist_zero_right] using ht
    have nx := mem_ball.mp hx
    have ny := mem_ball.mp hy
    have small : dist y x < r / 4 := by
      have h := dist_triangle_right y x a
      linarith
    have change : dist (l t) x = Norm.norm t * dist y x := by
      unfold l
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, <- dist_eq_norm]
    have h := dist_triangle (l t) x a
    rw [change] at h
    nlinarith [dist_nonneg (x := y) (y := x)]
  have regular := (df.comp dl.differentiableOn maps).analyticOnNhd isOpen_ball
  have z0 : Membership.mem (ball (0:Complex) 2) (0:Complex) := mem_ball_self (by norm_num)
  have z1 : Membership.mem (ball (0:Complex) 2) (1:Complex) := by
    simp only [mem_ball, dist_zero_right, norm_one]
    norm_num
  have tend : Tendsto l (nhds 0) (nhds x) := by
    have h := dl.continuous.continuousAt (x := 0)
    simpa only [ContinuousAt, l, zero_smul, add_zero] using h
  have eq : EqOn (Function.comp f l) (fun _ => 0) (ball (0:Complex) 2) :=
    regular.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball _ _).isPreconnected z0 (tend.eventually van)
  simpa [Function.comp, l] using eq z1

lemma diffEval {n d : Nat} {U : Set (HChartSpace d)}
    {g : HChartSpace d -> Fin (n+1) -> Complex} (dg : DifferentiableOn Complex g U)
    (p : MvPolynomial (Fin (n+1)) Complex) :
    DifferentiableOn Complex (fun u => eval (g u) p) U := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact differentiableOn_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p j hp =>
    simp only [map_mul, eval_X]
    have pmap : Differentiable Complex (fun w : Fin (n+1) -> Complex => w j) :=
      differentiable_apply j
    exact hp.mul (pmap.comp_differentiableOn dg)

end ProperLocus

open OMA.S_wp_hodge_conjecture Set Filter Metric MvPolynomial
open scoped Topology
namespace ProperLocus

-- A relatively open piece of an algebraic locus propagates through
-- the entire connected manifold. Use local equations on nonzero lifts.
lemma propagate {n d : Nat} {X Z : Set (HSpace n)}
    (sx : SmoothProj n d X) (az : ProjAlg n Z)
    (b : HSpace n) (bx : Membership.mem X b)
    (bz : Filter.Eventually (fun y => Membership.mem X y -> Membership.mem Z y) (nhds b)) :
    X <= Z := by
  let W := interior {y | Membership.mem X y -> Membership.mem Z y}
  let A := Inter.inter X W
  have ow : IsOpen W := isOpen_interior
  have inside (x : HSpace n) (hx : Membership.mem X x)
      (hc : Membership.mem (closure A) x) : Membership.mem W x := by
    refine (sx.2.2 x hx).elim fun U data => ?_
    refine data.elim fun V data => ?_
    refine data.elim fun g data => ?_
    refine data.elim fun h chart => ?_
    have mx : Membership.mem (Inter.inter X V) x := And.intro hx chart.2.2.1
    have inv (y) (hy : Membership.mem (Inter.inter X V) y) :
        And (Membership.mem U (h y)) (projPt (g (h y)) = y) := by
      rw [<- chart.2.2.2.1] at hy
      refine Exists.elim hy fun u hu => ?_
      rw [<- hu.2, chart.2.2.2.2.2.1 u hu.1]
      exact And.intro hu.1 rfl
    have xU := inv x mx
    have dom : Membership.mem (nhdsWithin x X) (Inter.inter X V) :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        (chart.2.1.mem_nhds chart.2.2.1))
    have ch : ContinuousWithinAt h X x :=
      (chart.2.2.2.2.1 x mx).mono_of_mem_nhdsWithin dom
    refine (Metric.mem_nhds_iff.mp (chart.1.1.mem_nhds xU.1)).elim fun r hr => ?_
    have small : 0 < r/8 := div_pos hr.1 (by norm_num)
    have near : Filter.Eventually (fun y => Membership.mem X y ->
        And (Membership.mem (Inter.inter X V) y)
          (Membership.mem (ball (h x) (r/8)) (h y))) (nhds x) := by
      apply eventually_nhdsWithin_iff.mp
      exact inter_mem dom (ch.preimage_mem_nhdsWithin (ball_mem_nhds _ small))
    refine ((mem_closure_iff_frequently.mp hc).and_eventually near).exists.elim fun a ha => ?_
    have aball := ha.2 ha.1.1
    have aU := inv a aball.1
    have cg : ContinuousAt g (h a) :=
      chart.1.2.1.continuousOn.continuousAt (chart.1.1.mem_nhds aU.1)
    have cp : ContinuousAt projPt (g (h a)) :=
      TeamProjective.continuousOn_projPt.continuousAt
        (isOpen_ne_fun continuous_id continuous_const |>.mem_nhds (chart.1.2.2 _ aU.1).1)
    have cont : ContinuousAt (fun u => projPt (g u)) (h a) := cp.comp cg
    have maw : Membership.mem W (projPt (g (h a))) := by
      rw [aU.2]
      exact ha.1.2
    have w : Filter.Eventually (fun u => Membership.mem W (projPt (g u))) (nhds (h a)) :=
      cont.preimage_mem_nhds (ow.mem_nhds maw)
    refine (Incidence.reps_eqns az).elim fun S eqs => ?_
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [near] with y hy
    intro hyX
    have yball := hy hyX
    have yU := inv y yball.1
    rw [<- yU.2]
    apply (eqs.2 _ (chart.1.2.2 _ yU.1).1).mpr
    intro q hq
    apply continueBall hr.1 hr.2 aball.2 yball.2 (diffEval chart.1.2.1 q)
    filter_upwards [w, chart.1.1.mem_nhds aU.1] with u hw hu
    have hit := chart.1.2.2 u hu
    have hz : Membership.mem Z (projPt (g u)) := interior_subset hw hit.2
    exact (eqs.2 _ hit.1).mp hz q hq
  have cover : X <= Union.union W (compl (closure A)) := by
    intro x hx
    by_cases hc : Membership.mem (closure A) x
    case pos => exact Or.inl (inside x hx hc)
    case neg => exact Or.inr hc
  have dis : Inter.inter X (Inter.inter W (compl (closure A))) = ({} : Set (HSpace n)) := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact hy.2.2 (subset_closure (show Membership.mem A y from And.intro hy.1 hy.2.1))
  have wb : Membership.mem W b := mem_interior_iff_mem_nhds.mpr bz
  have all := (isPreconnected_iff_subset_of_disjoint.mp sx.2.1.2 W _
    ow isClosed_closure.isOpen_compl cover dis).resolve_right
    (fun h => h bx (subset_closure (show Membership.mem A b from And.intro bx wb)))
  intro x hx
  exact interior_subset (all hx) hx

lemma irreducible {n d : Nat} {X : Set (HSpace n)} (sx : SmoothProj n d X) :
    Incidence.irr X := by
  by_contra hi
  refine (Incidence.split_reducible sx.1 sx.2.1.1 hi).elim fun U data => ?_
  refine data.elim fun V e => ?_
  refine (Set.not_subset.mp e.2.2.1.2).elim fun b hb => ?_
  apply e.2.2.2.1.2
  apply propagate sx e.2.1 b hb.1
  have op := (TeamProjective.isCompact_of_projAlg e.1).isClosed.isOpen_compl
  filter_upwards [op.mem_nhds hb.2] with y hy
  intro hyX
  rw [e.2.2.2.2] at hyX
  exact Or.resolve_left hyX hy

end ProperLocus

open OMA.S_wp_hodge_conjecture

-- Credit: @kimihiro64 (chart continuation and application to H2).
-- If X already admits fewer rows, restrict to Z and pad by zeros.
-- In the minimal case strict projection on the irreducible X is needed.
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R3_H1_R1_H1_R1.H2 := by
  classical
  intro n s X sx Z az sub missing
  have bound := OMA.R_wp_hodge_conjecture_R3_H2_R3.smoothProj_smallSupport sx
  by_cases minimal : Incidence.Minimal X (s+1)
  case pos =>
    refine (Incidence.small_iff.mp bound).2.elim fun L avoids => ?_
    exact Incidence.strict_smaller avoids sx.1 (ProperLocus.irreducible sx)
      minimal az ((Set.ssubset_iff_of_subset sub).mpr missing)
  case neg =>
    apply Classical.byContradiction
    intro no
    apply minimal
    intro m lt sm
    apply no
    refine sm.2.elim fun L works => ?_
    let row (j : Fin (s+1)) :=
      if hj : j.val < m+1 then L (Fin.mk j.val hj) else 0
    refine And.intro az (Exists.intro row ?_)
    intro z nz hz
    refine (works z nz (sub hz)).elim fun i hi => ?_
    let j : Fin (s+1) := Fin.mk i.val (by omega)
    have eq : row j = L i := by
      unfold row
      rw [dif_pos (show j.val < m+1 from i.isLt)]
    refine Exists.intro j ?_
    rw [eq]
    exact hi
