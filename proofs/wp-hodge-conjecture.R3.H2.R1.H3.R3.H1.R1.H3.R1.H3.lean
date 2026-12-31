-- Author: Xavier Butler (with AI research assistance).

import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H1_R1_H3_R1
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

/-
Algebraic support for caps from the orthogonal Grassmannian.

Use the union of pivot charts with fewer than j negative coordinates.
In increasing pivot weight, a new chart meets the previous ones exactly
where the negative coordinates are nonzero. Excision and local homology
give vanishing in degree 2j on the union.

The complement pulls back to a projective algebraic set by applying the
projective graph argument to determinant lines. Vary the rows defining
the charts together with i+1 linear forms. Each forbidden intersection
would put the parameters on a lower-dimensional holomorphic image in
the shear directions. Baire category gives one choice avoiding them all.

Finally the pullback vanishes on cycles off this support. Subdivision,
relative cochains and a neighborhood retraction localize the cap to it.
-/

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

-- Singular chains and local homology

-- Local homology adapted from @drdedge, PR 405043, Apache-2.0.
/-
The subdivision, prism, full projective charts and local homology lemmas
below are adapted from @William7743, including the W863 constructions of
@tharunekam and projector identities by @AnilAlapati and @matthewalbert-tech.
Source lefttosolve2/open-math-agents at main/proofs/wp-hodge-conjecture.R3.H2.R1.H3.R3.H2.lean
Original statement by @Hennyrick.
Earlier reductions by @zxcipo753 and @Falcury. The source also credits @vavo
and includes work adapted from the following earlier proof.
lefttosolve2/open-math-agents at 076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean
-/
namespace VerifiedStokes

namespace PairCompact
open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators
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

-- Source lefttosolve2/open-math-agents at 076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L4501-L4546 (via LTS Wiki)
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
end PairCompact

-- Boundary-square proof adapted from Xavier Butler, PR 408586, Apache-2.0.
namespace HodgeBarycentricSub2

open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators Classical

lemma boundary_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex (k + 1) E) (q : ℚ) :
    boundary k (Finsupp.single s q) =
      q • ∑ i : Fin (k + 2), Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val) := by
  simp [boundary]

lemma succAbove_succ_comp {k : ℕ} {i j : Fin (k + 2)} (hij : i ≤ j) (x : Fin (k + 1)) :
    j.succ.succAbove (i.succAbove x) = i.castSucc.succAbove (j.succAbove x) := by
  ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

lemma simplexFace_simplexFace {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex (k + 2) E) (i j : Fin (k + 2)) (hij : i ≤ j) :
    simplexFace (simplexFace s j.succ) i = simplexFace (simplexFace s i.castSucc) j := by
  ext t
  simp only [simplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  congr 1
  rw [_root_.stdSimplex.map_comp_apply, _root_.stdSimplex.map_comp_apply]
  congr 1
  funext x
  exact succAbove_succ_comp hij x

lemma boundary_boundary_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex (k + 2) E) :
    boundary k (boundary (k + 1) (Finsupp.single s 1)) = 0 := by
  rw [boundary_single, one_smul, map_sum]
  have hterm : ∀ l : Fin (k + 3),
      boundary k (Finsupp.single (simplexFace s l) ((-1 : ℚ) ^ l.val)) =
        ∑ i : Fin (k + 2),
          Finsupp.single (simplexFace (simplexFace s l) i) ((-1 : ℚ) ^ (l.val + i.val)) := by
    intro l
    rw [boundary_single, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, pow_add]
  simp_rw [hterm]
  rw [← Finset.sum_product']
  let S_le : Finset (Fin (k + 3) × Fin (k + 2)) :=
    Finset.univ.filter (fun p => p.1.val ≤ p.2.val)
  let S_gt : Finset (Fin (k + 3) × Fin (k + 2)) :=
    Finset.univ.filter (fun p => p.2.val < p.1.val)
  have hdisj : Disjoint S_le S_gt := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    omega
  have hunion : S_le ∪ S_gt = Finset.univ := by
    ext p
    simp only [S_le, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  rw [Finset.univ_product_univ, ← hunion, Finset.sum_union hdisj]
  -- Bijection S_le → S_gt: (i.castSucc, j) ↦ (j.succ, i)
  have hneg : (∑ p ∈ S_gt,
      Finsupp.single (simplexFace (simplexFace s p.1) p.2) ((-1 : ℚ) ^ (p.1.val + p.2.val))) =
      -(∑ p ∈ S_le,
        Finsupp.single (simplexFace (simplexFace s p.1) p.2) ((-1 : ℚ) ^ (p.1.val + p.2.val))) := by
    rw [← Finset.sum_neg_distrib]
    refine (Finset.sum_bij
      (fun (p : Fin (k + 3) × Fin (k + 2)) (hp : p ∈ S_le) =>
        (p.2.succ, (⟨p.1.val, by
          have h := (Finset.mem_filter.mp hp).2
          omega⟩ : Fin (k + 2))))
      ?_ ?_ ?_ ?_).symm
    · intro p hp
      have h := (Finset.mem_filter.mp hp).2
      simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      exact Prod.ext
        (Fin.ext (congr_arg (fun z : Fin (k + 2) => z.val) (congr_arg Prod.snd heq)))
        (Fin.succ_injective _ (congr_arg Prod.fst heq))
    · intro q hq
      have h := (Finset.mem_filter.mp hq).2
      have hq1_pos : 0 < q.1.val := by omega
      let i0 : Fin (k + 2) := q.2
      let j0 : Fin (k + 2) := ⟨q.1.val - 1, by omega⟩
      refine ⟨(i0.castSucc, j0), ?_, ?_⟩
      · simp only [S_le, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, i0, j0]
        omega
      · ext
        · simp [j0]; omega
        · rfl
    · intro p hp
      have h := (Finset.mem_filter.mp hp).2
      let i0 : Fin (k + 2) := ⟨p.1.val, by omega⟩
      have hp1 : p.1 = i0.castSucc := by ext; rfl
      have hij : i0 ≤ p.2 := h
      have hface : simplexFace (simplexFace s p.2.succ) i0 =
          simplexFace (simplexFace s p.1) p.2 := by
        rw [hp1]
        exact simplexFace_simplexFace s i0 p.2 hij
      rw [hface, ← Finsupp.single_neg]
      congr 1
      have hval : (p.2.succ : ℕ) + i0.val = (p.1.val + p.2.val) + 1 := by
        simp [i0, Fin.val_succ]; omega
      rw [hval, pow_succ]
      ring
  rw [hneg, add_neg_cancel]

lemma boundary_boundary {k : ℕ} {E : Type*} [TopologicalSpace E]
    (w : Chain (k + 2) E) :
    boundary k (boundary (k + 1) w) = 0 := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    have h1 : Finsupp.single s q = q • Finsupp.single s (1 : ℚ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, map_smul, map_smul, boundary_boundary_single, smul_zero]

end HodgeBarycentricSub2

namespace W863SingularHomology
open OMA.S_wp_hodge_conjecture
variable {E : Type} [TopologicalSpace E]
theorem boundary_boundary (n : ℕ) (c : Chain (n + 2) E) :
    boundary n (boundary (n + 1) c) = 0 := HodgeBarycentricSub2.boundary_boundary c
theorem isCycle_boundary (n : ℕ) (c : Chain (n + 1) E) : IsCycle (boundary n c) := by
  cases n with
  | zero => trivial
  | succ n => exact boundary_boundary n c
end W863SingularHomology

namespace W863SupportClasses

open OMA.S_wp_hodge_conjecture

variable {E : Type*} [TopologicalSpace E]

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

noncomputable def cycles (F : Type*) [TopologicalSpace F] :
    (j : ℕ) → Submodule ℚ (Chain j F)
  | 0 => ⊤
  | j + 1 => (boundary j (E := F)).ker

theorem mem_cycles {j : ℕ} (c : Chain j E) : c ∈ cycles E j ↔ IsCycle c := by
  cases j with
  | zero => exact ⟨fun _ => trivial, fun _ => Submodule.mem_top⟩
  | succ j => exact LinearMap.mem_ker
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

variable {E : Type*} [TopologicalSpace E]

noncomputable def evaluate {j n : ℕ} (s : Simplex n E) (v : Fin (j+1) → BarySimplex n) :
    Simplex j E :=
  s.comp ⟨mix v, continuous_mix v⟩

theorem evaluate_face {j n : ℕ} (s : Simplex n E) (v : Fin (j+2) → BarySimplex n)
    (i : Fin (j+2)) :
    simplexFace (evaluate s v) i = evaluate s (v ∘ i.succAbove) :=
  ContinuousMap.ext fun u => congrArg s (mix_pre v i.succAbove u)

noncomputable def realize {n : ℕ} (s : Simplex n E) (j : ℕ) :
    ((Fin (j+1) → BarySimplex n) →₀ ℚ) →ₗ[ℚ] Chain j E :=
  Finsupp.lmapDomain ℚ ℚ (evaluate s)

theorem realize_single {j n : ℕ} (s : Simplex n E) (v : Fin (j+1) → BarySimplex n) (a : ℚ) :
    realize s j (Finsupp.single v a) = Finsupp.single (evaluate s v) a :=
  Finsupp.mapDomain_single
end W863AffineWords

-- W863SubdivisionCenters

namespace W863SubdivisionCenters

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

noncomputable def faceCenter {j p : ℕ} (v : Fin (j+1) → BarySimplex p)
    (S : Finset (Fin (j+1))) (hS : S.Nonempty) : BarySimplex p :=
  ⟨W863SubdivisionMesh.mean (fun i => (v i).val) S,
    W863SubdivisionMesh.mean_mem_convex _ S hS
      (convex_stdSimplex ℝ (Fin (p+1))) fun i _ => (v i).property⟩

noncomputable def center {p : ℕ} (j : ℕ) (v : Fin (j+1) → BarySimplex p) : BarySimplex p :=
  W863AffineWords.mean v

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

namespace W863SubdivisionFlags

open OMA.S_wp_hodge_conjecture W863SubdivisionCenters
open Filter Set
open scoped Topology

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

namespace W863WordSubdivision

open scoped BigOperators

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

noncomputable def boundary {V : Type*} (k : ℕ) : Words (k + 1) V →ₗ[ℚ] Words k V :=
  Finsupp.linearCombination ℚ fun v =>
    ∑ i : Fin (k + 2), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val)

open HodgeFiniteBettiH3Aux in
theorem boundary_boundary {V : Type*} (k : ℕ) (c : Words (k + 2) V) :
    boundary k (boundary (k + 1) c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single v q =>
    rw [single_eq_smul_one, map_smul, map_smul]
    suffices h : boundary k (boundary (k + 1) (Finsupp.single v 1)) = 0 by
      rw [h, smul_zero]
    simp only [boundary, Finsupp.linearCombination_single, one_smul, map_sum]
    have hrew : (∑ j : Fin (k + 3),
          ((-1 : ℚ) ^ j.val) • ∑ i : Fin (k + 2),
            Finsupp.single ((v ∘ j.succAbove) ∘ i.succAbove) ((-1 : ℚ) ^ i.val)) =
        ∑ j : Fin (k + 3), ∑ i : Fin (k + 2),
          ((-1 : ℚ) ^ (j.val + i.val)) • Finsupp.single (v ∘ (j.succAbove ∘ i.succAbove)) (1 : ℚ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [single_eq_smul_one, pow_add, mul_smul, Function.comp_assoc]
    rw [hrew]
    refine sum_alt_fin_cancel (fun j i => Finsupp.single (v ∘ (j.succAbove ∘ i.succAbove)) (1 : ℚ)) ?_
    intro i j hij
    rw [fin_succAbove_comp_le hij]

theorem boundary_single {V : Type*} {j : ℕ} (v : Word (j + 1) V) (a : ℚ) :
    boundary j (Finsupp.single v a) =
      ∑ i : Fin (j + 2), (-1 : ℤ) ^ i.val • Finsupp.single (drop v i) a := by
  rw [boundary,Finsupp.linearCombination_single,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finsupp.smul_single,Finsupp.smul_single,smul_eq_mul,zsmul_eq_mul]
  simp [drop,mul_comm]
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
end W863WordSubdivision

-- W863SubdivisionOperator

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

theorem cone_support {V : Type*} (a : V) {j : ℕ} (c : Words j V) (t : Word (j+1) V)
    (ht : t ∈ (cone a j c).support) : ∃ w ∈ c.support, t = prepend a w := by
  classical
  let f : Word j V ↪ Word (j+1) V := ⟨prepend a, fun v w eq => by
    simpa only [drop_zero] using congrArg (fun s => drop s 0) eq⟩
  change t ∈ (Finsupp.mapDomain f c).support at ht
  rw [Finsupp.support_mapDomain_embedding] at ht
  obtain ⟨w, hw, heq⟩ := Finset.mem_map.mp ht
  exact ⟨w, hw, heq.symm⟩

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

theorem boundary_unit {j : ℕ} (s : Simplex (j+1) E) :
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

noncomputable def residual (center : (j : ℕ) → Word j V → V) (j : ℕ) :
    Words (j+1) V →ₗ[ℚ] Words (j+1) V :=
  (LinearMap.id - subdivide center (j+1)) - (homotopy center j).comp (boundary j)

theorem residual_apply (center : (j : ℕ) → Word j V → V) (j : ℕ) (c : Words (j+1) V) :
    residual center j c = c - subdivide center (j+1) c - homotopy center j (boundary j c) := rfl

theorem homotopy_unit (center : (j : ℕ) → Word j V → V) (j : ℕ) (v : Word (j+1) V) :
    homotopy center (j+1) (Finsupp.single v 1) =
      cone (v 0) (j+1) (residual center j (Finsupp.single v 1)) := by
  rw [residual_apply]
  change Finsupp.linearCombination ℚ _ (Finsupp.single v 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

theorem step (center : (j : ℕ) → Word j V → V) (j : ℕ)
    (closed : ∀ c, boundary j (residual center j c) = 0) :
    (boundary (j+1)).comp (homotopy center (j+1)) = residual center j := by
  apply ext_single_one
  intro v
  rw [LinearMap.comp_apply, homotopy_unit, boundary_cone, closed, map_zero, sub_zero]

theorem identityMaps (center : (j : ℕ) → Word j V → V) (j : ℕ) :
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

namespace W863RegisteredSubdivision

open OMA.S_wp_hodge_conjecture W863AffineWords W863WordRealization W863SubdivisionCenters
open W863WordSubdivision hiding boundary
open scoped BigOperators

variable {E : Type*} [TopologicalSpace E]

noncomputable def subdivision (j : ℕ) : Chain j E →ₗ[ℚ] Chain j E :=
  lift j j (subdivide center j (original j))

noncomputable def correction (j : ℕ) : Chain j E →ₗ[ℚ] Chain (j+1) E :=
  lift j (j+1) (W863WordHomotopy.homotopy center j (original j))

theorem affine_center {a b p : ℕ} (v : Word b (BarySimplex p))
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

theorem ext_chain {j : ℕ} {M : Type*} [AddCommMonoid M] [Module ℚ M]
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

theorem iterate_decomp {j : ℕ} (N : ℕ) (c : Chain j E) :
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

namespace W863RegisteredSubdivision

open OMA.S_wp_hodge_conjecture W863SupportClasses

variable {E : Type*} [TopologicalSpace E]

theorem inside_of_ranges {j l : ℕ} {X : Set E} {c : Chain j E} {a : Chain l E}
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

theorem subdivision_cycle {j : ℕ} (c : Chain j E) (hc : IsCycle c) :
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
end W863RegisteredSubdivision

end VerifiedStokes

namespace Route04
open VerifiedStokes.PairCompact OMA.S_wp_hodge_conjecture
open scoped ContDiff
namespace Moving
abbrev Vec (n : ℕ) := Fin (n+1) → ℂ
end Moving

namespace Segre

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

variable {n d : ℕ} {X : Set (HSpace n)}
lemma hol_differentiable {U : Set (HChartSpace d)} {g : HChartSpace d → Moving.Vec n}
    (h : HolLiftInto X U g) {x : HChartSpace d} (hx : x ∈ U) :
    DifferentiableAt ℝ (fun t => projPt (g t)) x :=
  ((contDiffAt_projPt (h.2.2 x hx).1 1).differentiableAt one_ne_zero).comp x
    ((h.2.1.differentiableAt (h.1.mem_nhds hx)).restrictScalars ℝ)

end Segre
end Route04
open VerifiedStokes.PairCompact
noncomputable section
namespace Route04.Tube
open OMA.S_wp_hodge_conjecture Set Moving Metric
open scoped Classical BigOperators Topology
variable {n d : ℕ} {X : Set (HSpace n)}

lemma continuous_projective (n : ℕ) :
    ContinuousOn (projPt (n:=n)) {z : Vec n | z ≠ 0} := by
  apply continuousOn_pi.mpr
  intro a
  apply ContinuousOn.div
  · fun_prop
  · exact (continuous_finsetSum _ fun j _ =>
      (continuous_apply j).mul (continuous_apply j).star).continuousOn
  exact fun z nz => normSum_ne_zero' nz

lemma compact (alg : ProjAlg n X) : IsCompact X := projective_compact alg
end Route04.Tube
end

noncomputable section
namespace Route04.Flags
open OMA.S_wp_hodge_conjecture Moving
open scoped Classical BigOperators
variable {n m N k : ℕ}

def ambient (n : ℕ) : Set (HSpace n) := {x | ∃ z : Vec n, z ≠ 0 ∧ projPt z = x}

theorem alg_ambient (n : ℕ) : ProjAlg n (ambient n) := by
  refine ⟨∅,by simp,?_⟩
  simp [ambient]

lemma diag_zero {z : Vec n} (nz : z ≠ 0) (j : Fin (n+1)) :
    projPt z (j,j) = 0 ↔ z j = 0 := by
  constructor
  · intro h
    by_contra ne
    exact (div_ne_zero (mul_ne_zero ne (star_ne_zero.mpr ne)) (normSum_ne_zero' nz)) h
  intro eq
  simp [projPt,eq]
end Route04.Flags
end

noncomputable section
namespace Route04.Full
open OMA.S_wp_hodge_conjecture Set Moving Flags
open scoped Classical BigOperators
variable {n : ℕ}

def lift (j : Fin (n+1)) (u : HChartSpace n) : Vec n :=
  j.insertNth (α := fun _ => ℂ) 1 u

def coord (j : Fin (n+1)) (y : HSpace n) : HChartSpace n :=
  fun i => y (j.succAbove i,j) / y (j,j)

def patch (j : Fin (n+1)) := {y : HSpace n | y (j,j) ≠ 0}

lemma lift_ne (j : Fin (n+1)) (u : HChartSpace n) : lift j u ≠ 0 := by
  intro h
  simpa [lift] using congrFun h j

lemma hol (j : Fin (n+1)) : HolLiftInto (ambient n) univ (lift j) := by
  refine ⟨isOpen_univ,?_,fun u _ => ⟨lift_ne _ _,_,lift_ne _ _,rfl⟩⟩
  apply Differentiable.differentiableOn
  apply differentiable_pi.mpr
  rw [Fin.forall_iff_succAbove j]
  constructor
  · simp only [lift,Fin.insertNth_apply_same]
    exact differentiable_const _
  intro t
  simp only [lift,Fin.insertNth_apply_succAbove]
  fun_prop

lemma coord_proj (j : Fin (n+1)) {z : Vec n} (nz : z ≠ 0) (hj : z j ≠ 0) (i : Fin n) :
    coord j (projPt z) i = z (j.succAbove i) / z j := by
  unfold coord projPt
  rw [div_div_div_cancel_right₀ (normSum_ne_zero' nz),
    mul_div_mul_right _ _ (star_ne_zero.mpr hj)]

lemma coord_left (j : Fin (n+1)) (u : HChartSpace n) :
    coord j (projPt (lift j u)) = u := by
  funext i
  have hj : lift j u j ≠ 0 := by simp [lift]
  rw [coord_proj _ (lift_ne j u) hj]
  simp [lift]

lemma chart_image (j : Fin (n+1)) :
    (fun u => projPt (lift j u)) '' univ = ambient n ∩ patch j := by
  ext y
  constructor
  · rintro ⟨u,_,rfl⟩
    refine ⟨⟨_,lift_ne j u,rfl⟩,?_⟩
    exact mt (diag_zero (lift_ne j u) j).mp (by simp [lift])
  rintro ⟨⟨z,nz,rfl⟩,h⟩
  have hj : z j ≠ 0 := mt (diag_zero nz j).mpr h
  refine ⟨coord j (projPt z),mem_univ _,?_⟩
  have eq : lift j (coord j (projPt z)) = (z j)⁻¹ • z := by
    apply funext
    rw [Fin.forall_iff_succAbove j]
    constructor
    · simp [lift,hj]
    intro t
    rw [Pi.smul_apply,smul_eq_mul,lift,Fin.insertNth_apply_succAbove,coord_proj _ nz hj]
    rw [div_eq_mul_inv,mul_comm]
  change projPt (lift j (coord j (projPt z))) = _
  rw [eq,projPt_smul _ (inv_ne_zero hj)]

lemma contains (n : ℕ) : projPt (1 : Vec n) ∈ ambient n :=
  ⟨1,one_ne_zero,rfl⟩

lemma first {x : HSpace n} (hx : x ∈ ambient n) : ∃ j, x ∈ patch j := by
  obtain ⟨z,nz,rfl⟩ := hx
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
  exact ⟨j,mt (diag_zero nz j).mp hj⟩

lemma connected (n : ℕ) : IsConnected (ambient n) := by
  refine ⟨⟨_,contains n⟩,?_⟩
  have all : ambient n = ⋃ j : Fin (n+1), ambient n ∩ patch j := by
    ext y
    exact ⟨fun h => (first h).elim (fun j hj => mem_iUnion.mpr ⟨j,h,hj⟩),
      fun h => (mem_iUnion.mp h).elim (fun _ hj => hj.1)⟩
  rw [all]
  apply isPreconnected_iUnion
  · exact ⟨_,mem_iInter.mpr fun j =>
      ⟨contains n,mt (diag_zero (show (1 : Vec n) ≠ 0 from one_ne_zero) j).mp (by simp)⟩⟩
  intro j
  rw [← chart_image]
  exact (isConnected_univ.image _ (fun u hu =>
    (Segre.hol_differentiable (hol j) hu).continuousAt.continuousWithinAt)).isPreconnected

lemma coord_diff {j : Fin (n+1)} {y : HSpace n} (h : y ∈ patch j) :
    DifferentiableAt ℝ (coord j) y := by
  apply differentiableAt_pi.mpr
  intro i
  simp only [coord,div_eq_mul_inv]
  have d : DifferentiableAt ℝ (fun w : HSpace n => w (j,j)) y := by fun_prop
  exact DifferentiableAt.fun_mul (by fun_prop) (d.inv h)

lemma inject (j : Fin (n+1)) (u : HChartSpace n) :
    Function.Injective (fderiv ℝ (fun v => projPt (lift j v)) u) := by
  let g := fun v => projPt (lift j v)
  have img : g u ∈ patch j :=
    (show g u ∈ ambient n ∩ patch j by rw [← chart_image]; exact ⟨u,mem_univ _,rfl⟩).2
  have eq : coord j ∘ g = id := funext (coord_left j)
  have diff : DifferentiableAt ℝ g u := Segre.hol_differentiable (hol j) (mem_univ u)
  have h := congrArg (fun f => fderiv ℝ f u) eq
  rw [fderiv_comp u (coord_diff img) diff,fderiv_id] at h
  intro v w he
  have same := congrArg (fderiv ℝ (coord j) (g u)) he
  exact (DFunLike.congr_fun h v).symm.trans (same.trans (DFunLike.congr_fun h w))

theorem smooth_ambient (n : ℕ) : SmoothProj n n (ambient n) := by
  refine ⟨alg_ambient n,connected n,?_⟩
  intro x hx
  obtain ⟨j,hj⟩ := first hx
  refine ⟨univ,patch j,lift j,coord j,hol j,?_,hj,chart_image j,?_,
    fun u _ => coord_left j u,fun u _ => inject j u⟩
  · exact isOpen_ne_fun (continuous_apply _) continuous_const
  exact fun y hy => (coord_diff hy.2).continuousAt.continuousWithinAt
end Route04.Full
end

noncomputable section
namespace Route04.Prism
section
open scoped BigOperators
variable {j : ℕ}

def time (i : Fin (j+1)) (a : Fin (j+2)) : Fin 2 := if a.val ≤ i.val then 0 else 1
def cutTime (i : Fin (j+2)) (a : Fin (j+1)) : Fin 2 := if a.val < i.val then 0 else 1
def side (i : Fin (j+1)) (l : Fin j) : Fin (j+2) := i.castSucc.succAbove (i.succAbove l)

lemma succ_val (p : Fin (j+1)) (i : Fin j) :
    (p.succAbove i).val = if i.val < p.val then i.val else i.val+1 := by
  by_cases h : i.val < p.val
  · rw [Fin.succAbove_of_castSucc_lt p i h,if_pos h,Fin.val_castSucc]
  · have nh : ¬ i.castSucc < p := h
    rw [Fin.succAbove,if_neg nh,if_neg h,Fin.val_succ]

lemma pred_val (p : Fin j) (i : Fin (j+1)) :
    (p.predAbove i).val = if p.val < i.val then i.val-1 else i.val := by
  by_cases h : p.val < i.val
  · rw [Fin.predAbove_of_castSucc_lt p i h,if_pos h,Fin.val_pred]
  · have le : i ≤ p.castSucc := le_of_not_gt h
    rw [Fin.predAbove_of_le_castSucc p i le,if_neg h]
    rfl

lemma mid_left (i : Fin (j+1)) : i.predAbove ∘ i.castSucc.succAbove = id :=
  funext (Fin.predAbove_succAbove i)

lemma mid_right (i : Fin (j+1)) : i.predAbove ∘ i.succ.succAbove = id := by
  funext a
  apply Fin.ext
  simp only [Function.comp_apply,id_eq,pred_val,succ_val,Fin.val_succ]
  split_ifs <;> omega

lemma time_left (i : Fin (j+1)) : time i ∘ i.castSucc.succAbove = cutTime i.castSucc := by
  funext a
  simp only [Function.comp_apply,time,cutTime,succ_val,Fin.val_castSucc]
  split_ifs <;> first | rfl | omega

lemma time_right (i : Fin (j+1)) : time i ∘ i.succ.succAbove = cutTime i.succ := by
  funext a
  simp only [Function.comp_apply,time,cutTime,succ_val,Fin.val_succ]
  split_ifs <;> first | rfl | omega

lemma side_val (i : Fin (j+1)) (l : Fin j) :
    (side i l).val = if l.val < i.val then l.val else l.val + 2 := by
  simp only [side,succ_val,Fin.val_castSucc]
  split_ifs <;> omega

lemma side_sign (i : Fin (j+1)) (l : Fin j) :
    i.val + (side i l).val = (i.succAbove l).val + (l.predAbove i).val + 1 := by
  simp only [side_val,succ_val,pred_val]
  split_ifs <;> omega

lemma side_space (i : Fin (j+2)) (l : Fin (j+1)) :
    i.predAbove ∘ (side i l).succAbove =
      (i.succAbove l).succAbove ∘ (l.predAbove i).predAbove := by
  funext a
  apply Fin.ext
  simp only [Function.comp_apply,pred_val,succ_val,side_val]
  split_ifs <;> omega

lemma side_time (i : Fin (j+2)) (l : Fin (j+1)) :
    time i ∘ (side i l).succAbove = time (l.predAbove i) := by
  funext a
  simp only [Function.comp_apply,time,pred_val,succ_val,side_val]
  split_ifs <;> first | rfl | omega

def swapSide (p : Fin (j+1) × Fin j) : Fin (j+1) × Fin j :=
  (p.1.succAbove p.2,p.2.predAbove p.1)

lemma involution : Function.Involutive (swapSide (j := j)) := by
  rintro ⟨i,l⟩
  exact Prod.ext (Fin.succAbove_succAbove_predAbove i l) (Fin.predAbove_predAbove_succAbove i l)

lemma sign_mid (i : Fin (j+1)) : (-1:ℚ)^(i.val+i.val) = 1 := by
  rw [← two_mul,pow_mul,neg_one_sq,one_pow]

lemma sign_next (i : Fin (j+1)) : (-1:ℚ)^(i.val+i.succ.val) = -1 := by
  rw [Fin.val_succ,← add_assoc,pow_succ,sign_mid,one_mul]

lemma signed_side (i : Fin (j+1)) (l : Fin j) :
    (-1:ℚ)^(i.val+(side i l).val) =
      -((-1:ℚ)^((i.succAbove l).val+(l.predAbove i).val)) := by
  rw [side_sign,pow_succ,mul_neg_one]

variable {A : Type} [AddCommGroup A]

theorem sum_middle (P : Fin (j+2) → A) :
    (∑ i : Fin (j+1), (P i.castSucc - P i.succ)) = P 0 - P (Fin.last (j+1)) := by
  have e : P 0 + ∑ i : Fin (j+1), P i.succ =
      (∑ i : Fin (j+1), P i.castSucc) + P (Fin.last (j+1)) :=
    (Fin.sum_univ_succ P).symm.trans (Fin.sum_univ_castSucc P)
  rw [Finset.sum_sub_distrib,sub_eq_sub_iff_add_eq_add]
  simpa only [add_comm] using e.symm

theorem sum_prism (F : Fin (j+1) → Fin (j+2) → A)
    (P : Fin (j+2) → A) (G : Fin (j+1) → Fin j → A)
    (left : ∀ i, F i i.castSucc = P i.castSucc)
    (right : ∀ i, F i i.succ = -P i.succ)
    (sides : ∀ i l, F i (side i l) = - G (i.succAbove l) (l.predAbove i)) :
    (∑ i, ∑ a, F i a) = P 0 - P (Fin.last (j+1)) - ∑ k, ∑ l, G k l := by
  have each (i : Fin (j+1)) :
      (∑ a, F i a) = (P i.castSucc - P i.succ) - ∑ l, G (i.succAbove l) (l.predAbove i) := by
    rw [Fin.sum_univ_succAbove _ i.castSucc,left,
      Fin.sum_univ_succAbove _ i,Fin.succAbove_castSucc_of_le i i le_rfl,right]
    have h (l : Fin j) : F i (i.castSucc.succAbove (i.succAbove l)) =
        - G (i.succAbove l) (l.predAbove i) := sides i l
    simp only [h,Finset.sum_neg_distrib,sub_eq_add_neg,add_assoc]
  have reindex : (∑ i : Fin (j+1), ∑ l : Fin j, G (i.succAbove l) (l.predAbove i)) = ∑ k, ∑ l, G k l := by
    let f := fun p : Fin (j+1) × Fin j => G p.1 p.2
    have h := Equiv.sum_comp (involution (j := j)).toPerm f
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
    exact h
  simp_rw [each]
  rw [Finset.sum_sub_distrib,sum_middle,reindex]
end
section
open OMA.S_wp_hodge_conjecture
section
open scoped Classical BigOperators Topology
variable {E : Type} [TopologicalSpace E] {j q : ℕ}

structure Motion (E : Type) [TopologicalSpace E] where
  domain : Set E
  move : ℝ × E → E
  continuous : ∀ r, ∀ x ∈ domain, ContinuousAt move (r,x)
  start : ∀ x ∈ domain, move (0,x) = x

variable (H : Motion E) (s : Simplex j E) (hs : ∀ u, s u ∈ H.domain)

def target (H : Motion E) (s : Simplex j E) (hs : ∀ u, s u ∈ H.domain) : Simplex j E :=
  ⟨fun v => H.move (1,s v),continuous_iff_continuousAt.mpr fun t =>
    (H.continuous 1 _ (hs t)).comp (f := fun x => ((1:ℝ),s x)) (x := t)
      (continuousAt_const.prodMk s.continuous.continuousAt)⟩

def walk (H : Motion E) (s : Simplex j E) (hs : ∀ u, s u ∈ H.domain)
    (π : Fin (q+1) → Fin (j+1)) (τ : Fin (q+1) → Fin 2) : Simplex q E :=
  ⟨fun t => H.move (((_root_.stdSimplex.map τ t).val 1),s (_root_.stdSimplex.map π t)), by
    have a : Continuous (fun t : BarySimplex q => (_root_.stdSimplex.map τ t).val 1) :=
      (continuous_apply (1 : Fin 2)).comp
        (continuous_subtype_val.comp (_root_.stdSimplex.continuous_map (S := ℝ) τ))
    have b := s.continuous.comp (_root_.stdSimplex.continuous_map (S := ℝ) π)
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (H.continuous _ _ (hs _)).comp
      (f := fun x => ((_root_.stdSimplex.map τ x).val 1,s (_root_.stdSimplex.map π x)))
      (x := t) (a.prodMk b).continuousAt⟩

def piece (H : Motion E) (s : Simplex j E) (hs : ∀ u, s u ∈ H.domain)
    (i : Fin (j+1)) : Simplex (j+1) E :=
  walk H s hs i.predAbove (time i)

def middle (H : Motion E) (s : Simplex j E) (hs : ∀ u, s u ∈ H.domain)
    (i : Fin (j+2)) : Simplex j E := walk H s hs id (cutTime i)

lemma face_piece (i : Fin (j+1)) (a : Fin (j+2)) :
    simplexFace (piece H s hs i) a =
      walk H s hs (i.predAbove ∘ a.succAbove) (time i ∘ a.succAbove) := by
  apply ContinuousMap.ext
  intro x
  simp only [simplexFace,piece,walk,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
    _root_.stdSimplex.map_comp_apply]

lemma face_left (i : Fin (j+1)) :
    simplexFace (piece H s hs i) i.castSucc = middle H s hs i.castSucc := by
  rw [face_piece,mid_left,time_left]
  rfl

lemma face_right (i : Fin (j+1)) :
    simplexFace (piece H s hs i) i.succ = middle H s hs i.succ := by
  rw [face_piece,mid_right,time_right]
  rfl

lemma inside_face {s : Simplex (j+1) E} {D : Set E} (inside : ∀ t, s t ∈ D)
    (i : Fin (j+2)) : ∀ t, simplexFace s i t ∈ D :=
  fun _ => inside _

lemma face_side (s : Simplex (j+1) E) (hs : ∀ u, s u ∈ H.domain)
    (i : Fin (j+2)) (l : Fin (j+1)) :
    simplexFace (piece H s hs i) (side i l) =
      piece H (simplexFace s (i.succAbove l)) (inside_face hs _) (l.predAbove i) := by
  rw [face_piece,side_space,side_time]
  apply ContinuousMap.ext
  intro x
  simp only [simplexFace,piece,walk,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
    _root_.stdSimplex.map_comp_apply]

lemma mass (a : Fin 2) (v : BarySimplex j) :
    (_root_.stdSimplex.map (fun _ : Fin (j+1) => a) v).val 1 = if a = 1 then 1 else 0 := by
  change (FunOnFinite.linearMap ℝ ℝ (fun _ : Fin (j+1) => a) v.val) 1 = _
  rw [FunOnFinite.linearMap_apply_apply]
  by_cases eq : a = 1 <;> simp [eq,v.property.2]

lemma first : middle H s hs 0 = target H s hs := by
  have eq : cutTime (0 : Fin (j+2)) = fun _ => 1 := by funext i; simp [cutTime]
  apply ContinuousMap.ext
  intro t
  simp only [middle,walk,target,ContinuousMap.coe_mk,eq,mass,if_true,_root_.stdSimplex.map_id_apply]

lemma last : middle H s hs (Fin.last (j+1)) = s := by
  have eq : cutTime (Fin.last (j+1)) = fun _ => 0 := by
    funext i
    simp only [cutTime,Fin.val_last,if_pos i.isLt]
  apply ContinuousMap.ext
  intro t
  simp only [middle,walk,ContinuousMap.coe_mk,eq,mass,if_neg (by decide : (0:Fin 2) ≠ 1),
    _root_.stdSimplex.map_id_apply,H.start _ (hs t)]

lemma target_face (s : Simplex (j+1) E) (hs : ∀ u, s u ∈ H.domain) (i : Fin (j+2)) :
    simplexFace (target H s hs) i = target H (simplexFace s i) (inside_face hs i) := rfl
end
section
open scoped BigOperators Classical
variable {E : Type} [TopologicalSpace E] {j : ℕ} (H : Motion E)

def point (s : Simplex j E) : Chain j E := Finsupp.single s 1

def send (H : Motion E) (j : ℕ) : Chain j E →ₗ[ℚ] Chain j E :=
  Finsupp.linearCombination ℚ fun s : Simplex j E =>
    if h : ∀ x, s x ∈ H.domain then point (target H s h) else 0

def prism (H : Motion E) (j : ℕ) : Chain j E →ₗ[ℚ] Chain (j+1) E :=
  Finsupp.linearCombination ℚ fun s : Simplex j E =>
    if h : ∀ x, s x ∈ H.domain then
      ∑ i : Fin (j+1), (-1:ℚ)^i.val • point (piece H s h i)
    else 0

lemma send_point {s : Simplex j E} (hs : ∀ x, s x ∈ H.domain) :
    send H j (point s) = point (target H s hs) := by
  rw [send,point,Finsupp.linearCombination_single,one_smul,dif_pos hs]

lemma prism_point {s : Simplex j E} (hs : ∀ x, s x ∈ H.domain) :
    prism H j (point s) = ∑ i, (-1:ℚ)^i.val • point (piece H s hs i) := by
  rw [prism,point,Finsupp.linearCombination_single,one_smul,dif_pos hs]

lemma boundary_point (s : Simplex (j+1) E) :
    boundary j (point s) = ∑ i, (-1:ℚ)^i.val • point (simplexFace s i) := by
  simp only [point,boundary,Finsupp.linearCombination_single,one_smul,
    Finsupp.smul_single,smul_eq_mul,mul_one]

lemma send_boundary_point (s : Simplex (j+1) E) (hs : ∀ x, s x ∈ H.domain) :
    boundary j (send H (j+1) (point s)) = send H j (boundary j (point s)) := by
  rw [send_point H hs,boundary_point,boundary_point,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,send_point H (inside_face hs i),target_face]

lemma boundary_point_formula (s : Simplex j E) (hs : ∀ x, s x ∈ H.domain)
    (G : Fin (j+1) → Fin j → Chain j E)
    (sides : ∀ i l, (-1:ℚ)^(i.val+(side i l).val) •
       point (simplexFace (piece H s hs i) (side i l)) = - G (i.succAbove l) (l.predAbove i)) :
    boundary j (prism H j (point s)) =
      send H j (point s) - point s - ∑ k, ∑ l, G k l := by
  let F := fun (i : Fin (j+1)) (a : Fin (j+2)) => (-1:ℚ)^(i.val+a.val) •
    point (simplexFace (piece H s hs i) a)
  let P := fun k => point (middle H s hs k)
  have left (i) : F i i.castSucc = P i.castSucc := by
    dsimp only [F,P]
    rw [Fin.val_castSucc,sign_mid,one_smul,face_left]
  have right (i) : F i i.succ = -P i.succ := by
    dsimp only [F,P]
    rw [sign_next,neg_one_smul,face_right]
  have h := sum_prism F P G left right sides
  have hp : P 0 = point (target H s hs) := congrArg point (first H s hs)
  have he : P (Fin.last (j+1)) = point s := congrArg point (last H s hs)
  rw [hp,he] at h
  rw [prism_point H hs,map_sum,send_point H hs]
  simp only [map_smul,boundary_point,Finset.smul_sum,smul_smul,← pow_add]
  exact h

lemma prism_zero_point (s : Simplex 0 E) (hs : ∀ x, s x ∈ H.domain) :
    boundary 0 (prism H 0 (point s)) = send H 0 (point s) - point s := by
  simpa using boundary_point_formula H s hs (fun _ _ => 0)
    (fun _ l => Fin.elim0 l)

lemma prism_succ_point (s : Simplex (j+1) E) (hs : ∀ x, s x ∈ H.domain) :
    boundary (j+1) (prism H (j+1) (point s)) =
      send H (j+1) (point s) - point s - prism H j (boundary j (point s)) := by
  let G := fun (k : Fin (j+2)) (l : Fin (j+1)) =>
    (-1:ℚ)^(k.val+l.val) • point (piece H (simplexFace s k) (inside_face hs k) l)
  have sides (i : Fin (j+2)) (l : Fin (j+1)) :
      (-1:ℚ)^(i.val+(side i l).val) • point (simplexFace (piece H s hs i) (side i l)) =
        - G (i.succAbove l) (l.predAbove i) := by
    dsimp only [G]
    rw [signed_side,neg_smul,face_side]
  rw [boundary_point_formula H s hs G sides,boundary_point,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul,prism_point H (inside_face hs k),Finset.smul_sum]
  exact Finset.sum_congr rfl (fun l _ => by rw [smul_smul,← pow_add])

lemma expand (c : Chain j E) :
    (∑ s ∈ c.support, c s • point s) = c := by
  simp only [point,Finsupp.smul_single,smul_eq_mul,mul_one]
  exact Finsupp.sum_single c

lemma on_chain {W : Type} [AddCommGroup W] [Module ℚ W]
    (P Q : Chain j E →ₗ[ℚ] W) (h : ∀ s : Simplex j E, (∀ x, s x ∈ H.domain) → P (point s) = Q (point s))
    {c : Chain j E} (hc : ChainIn H.domain c) : P c = Q c := by
  rw [← expand c,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [map_smul,map_smul,h s (hc s (Finsupp.mem_support_iff.mp hs))]

lemma send_cycle {c : Chain j E} (hc : ChainIn H.domain c) (zc : IsCycle c) :
    IsCycle (send H j c) := by
  cases j with
  | zero => trivial
  | succ j =>
    have h : boundary j (send H (j+1) c) = send H j (boundary j c) :=
      on_chain H ((boundary j).comp (send H (j+1))) ((send H j).comp (boundary j))
        (send_boundary_point H) hc
    change boundary j c = 0 at zc
    change boundary j _ = 0
    rw [h,zc,map_zero]

lemma boundary_prism {c : Chain j E} (hc : ChainIn H.domain c) (zc : IsCycle c) :
    boundary j (prism H j c) = send H j c - c := by
  cases j with
  | zero =>
    exact on_chain H ((boundary 0).comp (prism H 0)) (send H 0 - LinearMap.id)
      (prism_zero_point H) hc
  | succ j =>
    have h : boundary (j+1) (prism H (j+1) c) = send H (j+1) c - c - prism H j (boundary j c) :=
      on_chain H ((boundary (j+1)).comp (prism H (j+1)))
        (send H (j+1) - LinearMap.id - (prism H j).comp (boundary j)) (prism_succ_point H) hc
    change boundary j c = 0 at zc
    rwa [zc,map_zero,sub_zero] at h
end
section
open scoped Classical BigOperators
variable {E : Type} [TopologicalSpace E] {j : ℕ} {X Y : Set E} (H : Motion E)

def allowed (j : ℕ) (X : Set E) : Submodule ℚ (Chain j E) :=
  Finsupp.supported ℚ ℚ {s : Simplex j E | ∀ x, s x ∈ X}

lemma allowed_iff {c : Chain j E} : c ∈ allowed j X ↔ ChainIn X c := by
  rw [allowed,Finsupp.mem_supported]
  exact ⟨fun h s hs => h (Finsupp.mem_support_iff.mpr hs),
    fun h _ hs => h _ (Finsupp.mem_support_iff.mp hs)⟩

lemma point_allowed {s : Simplex j E} (inside : ∀ x, s x ∈ X) : point s ∈ allowed j X :=
  Finsupp.single_mem_supported ℚ 1 inside

lemma send_inside {c : Chain j E} (hc : ChainIn H.domain c)
    (toY : ∀ x ∈ H.domain, H.move (1,x) ∈ Y) : ChainIn Y (send H j c) := by
  apply allowed_iff.mp
  rw [← expand c,map_sum]
  apply Submodule.sum_mem
  intro s hs
  have h := hc s (Finsupp.mem_support_iff.mp hs)
  rw [map_smul,send_point H h]
  exact Submodule.smul_mem _ _ (point_allowed fun x => toY _ (h x))

lemma prism_inside {c : Chain j E} (hc : ChainIn H.domain c)
    (toX : ∀ r, ∀ x ∈ H.domain, H.move (r,x) ∈ X) : ChainIn X (-prism H j c) := by
  apply allowed_iff.mp
  apply Submodule.neg_mem
  rw [← expand c,map_sum]
  apply Submodule.sum_mem
  intro s hs
  have h := hc s (Finsupp.mem_support_iff.mp hs)
  rw [map_smul,prism_point H h]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (point_allowed fun x => toX _ _ (h _))

theorem move_cycle {c : Chain j E} (hc : ChainIn H.domain c) (zc : IsCycle c)
    (toX : ∀ r, ∀ x ∈ H.domain, H.move (r,x) ∈ X)
    (toY : ∀ x ∈ H.domain, H.move (1,x) ∈ Y) :
    ∃ a : Chain j E, ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (j+1) E, ChainIn X b ∧ boundary j b = c - a :=
  ⟨send H j c,send_inside H hc toY,send_cycle H hc zc,-prism H j c,
    prism_inside H hc toX,by rw [map_neg,boundary_prism H hc zc,neg_sub]⟩
end
end
end Route04.Prism
end

noncomputable section
namespace Route04.Prism
open OMA.S_wp_hodge_conjecture Function Set
open scoped Classical BigOperators Topology
variable {E F G : Type} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
    {X : Set E} {Y : Set F} {j : ℕ}

def act (j : ℕ) (f : C(E,F)) : Chain j E →ₗ[ℚ] Chain j F :=
  Finsupp.lmapDomain ℚ ℚ (fun v : Simplex j E => f.comp v)

lemma act_point (f : C(E,F)) (v : Simplex j E) : act j f (point v) = point (f.comp v) := by
  rw [act,point,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
  rfl

lemma act_eq {W : Type} [AddCommGroup W] [Module ℚ W]
    (P Q : Chain j E →ₗ[ℚ] W) (h : ∀ s : Simplex j E, (∀ x, s x ∈ X) → P (point s) = Q (point s))
    {c : Chain j E} (hc : ChainIn X c) : P c = Q c := by
  rw [← expand c,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [map_smul,map_smul,h s (hc s (Finsupp.mem_support_iff.mp hs))]

lemma act_boundary (f : C(E,F)) (b : Chain (j+1) E) :
    boundary j (act (j+1) f b) = act j f (boundary j b) := by
  refine act_eq ((boundary j).comp (act (j+1) f)) ((act j f).comp (boundary j))
    ?_ (show ChainIn univ b from fun _ _ _ => mem_univ _)
  intro s _
  simp only [LinearMap.comp_apply,act_point,boundary_point,map_sum,map_smul]
  rfl

lemma act_in {f : C(E,F)} (h : MapsTo f X Y) {c : Chain j E} (hc : ChainIn X c) :
    ChainIn Y (act j f c) := by
  apply allowed_iff.mp
  rw [← expand c,map_sum]
  apply Submodule.sum_mem
  intro s hs
  rw [map_smul,act_point]
  exact Submodule.smul_mem _ _ (point_allowed fun x => h (hc s (Finsupp.mem_support_iff.mp hs) x))

lemma act_cycle (f : C(E,F)) {c : Chain j E} (zc : IsCycle c) : IsCycle (act j f c) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j c = 0 at zc
    change boundary j _ = 0
    rw [act_boundary,zc,map_zero]

lemma act_comp (f : C(E,F)) (g : C(F,G)) (a : C(E,G)) (e : ∀ x ∈ X, g (f x) = a x)
    {c : Chain j E} (hc : ChainIn X c) : act j g (act j f c) = act j a c := by
  refine act_eq ((act j g).comp (act j f)) (act j a) ?_ hc
  intro s h
  simp only [LinearMap.comp_apply,act_point]
  exact congrArg point (ContinuousMap.ext fun x => e _ (h x))

theorem graph_prism (f g : C(E,F)) (H : ℝ × E → F)
    (cont : ∀ t, ∀ x ∈ X, ContinuousAt H (t,x))
    (start : ∀ x ∈ X, H (0,x) = f x) (stop : ∀ x ∈ X, H (1,x) = g x)
    (sendY : ∀ t, ∀ x ∈ X, H (t,x) ∈ Y)
    {c : Chain j E} (hc : ChainIn X c) (zc : IsCycle c) :
    ∃ b : Chain (j+1) F, ChainIn Y b ∧ boundary j b = act j f c - act j g c := by
  let h : C(E,E × F) := ⟨fun x => (x,f x),continuous_id.prodMk f.continuous⟩
  let π : C(E × F,F) := ⟨Prod.snd, continuous_snd⟩
  let K : Motion (E × F) := {
    domain := h '' X
    move := fun p => (p.2.1,H (p.1,p.2.1))
    continuous := by
      rintro t _ ⟨x,hx,rfl⟩
      exact continuous_snd.fst.continuousAt.prodMk
        ((cont t _ hx).comp (f:=fun p : ℝ × E × F => (p.1,p.2.1))
          (x:=(t,h x)) (continuous_fst.prodMk continuous_snd.fst).continuousAt)
    start := by
      rintro _ ⟨x,hx,rfl⟩
      exact Prod.ext rfl (start x hx) }
  have into : ChainIn K.domain (act j h c) := act_in (mapsTo_image h X) hc
  have mov (t) (z) (hz : z ∈ K.domain) : K.move (t,z) ∈ π ⁻¹' Y := by
    obtain ⟨x,hx,rfl⟩ := hz
    exact sendY t x hx
  have end_eq : act j π (send K j (act j h c)) = act j g c := by
    refine act_eq ((act j π).comp ((send K j).comp (act j h))) (act j g) ?_ hc
    intro s hs
    have im (x) : (h.comp s) x ∈ K.domain := ⟨_,hs x,rfl⟩
    simp only [LinearMap.comp_apply,act_point,send_point K im]
    exact congrArg point (ContinuousMap.ext fun x => stop _ (hs x))
  refine ⟨act (j+1) π (-prism K j (act j h c)),act_in (mapsTo_preimage π Y)
    (prism_inside K into mov),?_⟩
  rw [act_boundary,map_neg,boundary_prism K into (act_cycle _ zc),neg_sub,map_sub,
    end_eq,act_comp h π f (fun _ _ => rfl) hc]
end Route04.Prism
end

noncomputable section
namespace Route04.Weighted

section
open OMA.S_wp_hodge_conjecture Prism Set
open scoped Classical
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {X : Set E} {Y : Set F} {j n k : ℕ} {a b c : Chain j E}

def Fills (X : Set E) (c : Chain j E) := ∃ b, ChainIn X b ∧ boundary j b = c

lemma Fills.zero (X : Set E) (j : ℕ) : Fills X (0 : Chain j E) :=
  ⟨0,allowed_iff.mp (Submodule.zero_mem _),map_zero _⟩

lemma Fills.add (ha : Fills X a) (hb : Fills X b) : Fills X (a+b) := by
  obtain ⟨u,hu,rfl⟩ := ha
  obtain ⟨v,hv,rfl⟩ := hb
  exact ⟨u+v,allowed_iff.mp (Submodule.add_mem _ (allowed_iff.mpr hu) (allowed_iff.mpr hv)),
    map_add _ _ _⟩

lemma Fills.neg (ha : Fills X a) : Fills X (-a) := by
  obtain ⟨u,hu,rfl⟩ := ha
  exact ⟨-u,allowed_iff.mp (Submodule.neg_mem _ (allowed_iff.mpr hu)),map_neg _ _⟩

lemma Fills.scale (ha : Fills X a) (t : ℚ) : Fills X (t • a) := by
  obtain ⟨u,hu,rfl⟩ := ha
  exact ⟨t • u,allowed_iff.mp (Submodule.smul_mem _ _ (allowed_iff.mpr hu)),map_smul _ _ _⟩

lemma Fills.act {f : C(E,F)} (ha : Fills X a) (map : MapsTo f X Y) :
    Fills Y (Prism.act j f a) := by
  obtain ⟨u,hu,rfl⟩ := ha
  exact ⟨_,act_in map hu,act_boundary f _⟩

lemma Fills.symm (ha : Fills X (a-b)) : Fills X (b-a) := by
  simpa only [neg_sub] using ha.neg

lemma Fills.trans (ha : Fills X (a-b)) (hb : Fills X (b-c)) : Fills X (a-c) := by
  rw [show a-c = (a-b) + (b-c) by abel]
  exact ha.add hb

lemma Fills.of_diff (ha : Fills X (a-b)) (hb : Fills X b) : Fills X a := by
  simpa only [sub_add_cancel] using ha.add hb

end
end Route04.Weighted
end

noncomputable section
namespace Route04.MV
open OMA.S_wp_hodge_conjecture Set Prism Weighted
open VerifiedStokes.W863RegisteredSubdivision VerifiedStokes.W863SmallChains
open VerifiedStokes.W863SingularHomology
open scoped Classical BigOperators
section
variable {E : Type} [TopologicalSpace E] {j : ℕ} {X Y Z U V : Set E}
    {a b : Chain j E}

lemma enlarge (h : ChainIn X a) (sub : X ⊆ Y) : ChainIn Y a :=
  fun s hs t => sub (h s hs t)

lemma overlap (h : ChainIn X a) (g : ChainIn Y a) : ChainIn (X ∩ Y) a :=
  fun s hs t => ⟨h s hs t,g s hs t⟩

lemma plus (h : ChainIn X a) (g : ChainIn X b) : ChainIn X (a+b) :=
  allowed_iff.mp (Submodule.add_mem _ (allowed_iff.mpr h) (allowed_iff.mpr g))

lemma minus (h : ChainIn X a) (g : ChainIn X b) : ChainIn X (a-b) :=
  allowed_iff.mp (Submodule.sub_mem _ (allowed_iff.mpr h) (allowed_iff.mpr g))

lemma negative (h : ChainIn X a) : ChainIn X (-a) :=
  allowed_iff.mp (Submodule.neg_mem _ (allowed_iff.mpr h))

lemma edge {u : Chain (j+1) E} (hu : ChainIn X u) : ChainIn X (boundary j u) := by
  apply allowed_iff.mp
  rw [← expand u,map_sum]
  apply Submodule.sum_mem
  intro s hs
  rw [map_smul,boundary_point]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (point_allowed fun _ => hu s (Finsupp.mem_support_iff.mp hs) _)

lemma split (h : ∀ s ∈ a.support, (∀ t, s t ∈ U) ∨ (∀ t, s t ∈ V)) :
    ∃ c d, ChainIn U c ∧ ChainIn V d ∧ a = c+d := by
  have h' : a ∈ allowed j U ⊔ allowed j V := by
    unfold allowed
    rw [← Finsupp.supported_union, Finsupp.mem_supported]
    exact fun _ hs => h _ hs
  obtain ⟨c,hc,d,hd,e⟩ := Submodule.mem_sup.mp h'
  exact ⟨c,d,allowed_iff.mp hc,allowed_iff.mp hd,e.symm⟩

lemma eventually_split (ha : ChainIn Z a) (hu : IsOpen U) (hv : IsOpen V)
    (cov : Z ⊆ U ∪ V) :
    ∃ m : ℕ, ∀ q ≥ m, ∃ c d, ChainIn (Z ∩ U) c ∧ ChainIn (Z ∩ V) d ∧
      ((subdivision j)^[q]) a = c+d := by
  let O : Bool → Set E := fun b => if b then U else V
  have opened : ∀ i, IsOpen (O i) := by rintro (_|_); exact hv; exact hu
  have cover : ∀ s ∈ a.support, ∀ t, ∃ i, s t ∈ O i := by
    intro s hs t
    rcases cov (ha s (Finsupp.mem_support_iff.mp hs) t) with u|v
    · exact ⟨true,u⟩
    exact ⟨false,v⟩
  obtain ⟨m,h⟩ := eventually_subordinate a O opened cover
  refine ⟨m,fun q mq => split ?_⟩
  intro s hs
  have inz := iterate_inside q a ha s (Finsupp.mem_support_iff.mp hs)
  obtain ⟨i,hi⟩ := (mem_small O _).mp (h q mq) s hs
  cases i with
  | false => exact Or.inr fun t => ⟨inz t,hi t⟩
  | true => exact Or.inl fun t => ⟨inz t,hi t⟩
end
section
variable {E : Type} [TopologicalSpace E] {j : ℕ} {X Z U V : Set E}

lemma sub_boundary (q : ℕ) (c : Chain (j+1) E) :
    boundary j (((subdivision (j+1))^[q]) c) =
      ((subdivision j)^[q]) (boundary j c) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Function.iterate_succ_apply',boundary_subdivision,ih,Function.iterate_succ_apply']
end
end Route04.MV
end

noncomputable section
namespace Route04.PD
open OMA.S_wp_hodge_conjecture Set Function Prism Weighted MV
open VerifiedStokes.W863SingularHomology
open scoped Classical BigOperators Topology
section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}
section

def Border (U : Set E) {j : ℕ} (c : Chain j E) : Prop :=
  match j, c with
  | 0, _ => True
  | j+1, a => ChainIn U (boundary j a)

structure Rel (X U : Set E) (c : Chain j E) : Prop where
  inside : ChainIn X c
  edge : Border U c

def Bounds (X U : Set E) (c : Chain j E) : Prop :=
  ∃ d, ChainIn X d ∧ ChainIn U (c - boundary j d)

def Vanishes (j : ℕ) (X U : Set E) : Prop :=
  ∀ c : Chain j E, Rel X U c → Bounds X U c

def Elementary (m : ℕ) (X U : Set E) : Prop :=
  (∀ j, j ≠ m → Vanishes j X U) ∧
  ∃ a : Chain m E, Rel X U a ∧ ¬ Bounds X U a ∧
    ∀ b : Chain m E, Rel X U b → ∃ r : ℚ, Bounds X U (b - r • a)

lemma scale (r : ℚ) (h : ChainIn X c) : ChainIn X (r • c) :=
  allowed_iff.mp (Submodule.smul_mem _ r (allowed_iff.mpr h))

lemma nil (X : Set E) (j : ℕ) : ChainIn X (0 : Chain j E) :=
  allowed_iff.mp (Submodule.zero_mem _)

lemma every (c : Chain j E) : ChainIn univ c := fun _ _ _ => mem_univ _

lemma inside_empty : ChainIn ∅ c ↔ c = 0 := by
  constructor
  · intro h
    ext s
    change c s = 0
    by_contra ne
    exact h s ne (_root_.stdSimplex.vertex 0)
  · rintro rfl; exact nil _ _

lemma zero_border (h : IsCycle c) : Border U c := by
  cases j with
  | zero => trivial
  | succ j =>
    change ChainIn U (boundary j c)
    change boundary j c = 0 at h
    rw [h]; exact nil _ _

lemma supported (h : ChainIn U c) : Border U c := by
  cases j with
  | zero => trivial
  | succ j => exact MV.edge h

lemma Border.enlarge (h : Border U c) (e : U ⊆ V) : Border V c := by
  cases j with
  | zero => trivial
  | succ j => exact MV.enlarge (show ChainIn U (boundary j c) from h) e

lemma Border.sub (h : Border U a) (g : Border U b) : Border U (a-b) := by
  cases j with
  | zero => trivial
  | succ j =>
    change ChainIn U (boundary j (a-b))
    rw [map_sub]
    exact minus h g

lemma Border.scale (r : ℚ) (h : Border U a) : Border U (r • a) := by
  cases j with
  | zero => trivial
  | succ j =>
    change ChainIn U (boundary j (r • a))
    rw [map_smul]
    exact PD.scale _ h

lemma Rel.enlarge (h : Rel X U c) (e : X ⊆ Y) (f : U ⊆ V) : Rel Y V c :=
  ⟨MV.enlarge h.inside e,h.edge.enlarge f⟩

lemma Rel.sub (h : Rel X U a) (g : Rel X U b) : Rel X U (a-b) :=
  ⟨minus h.inside g.inside,h.edge.sub g.edge⟩

lemma Rel.scale (r : ℚ) (h : Rel X U a) : Rel X U (r • a) :=
  ⟨PD.scale r h.inside,h.edge.scale r⟩

lemma Rel.iff_empty : Rel X ∅ c ↔ ChainIn X c ∧ IsCycle c := by
  constructor
  · intro z
    refine ⟨z.inside,?_⟩
    cases j with
    | zero => trivial
    | succ j => exact inside_empty.mp (show ChainIn ∅ (boundary j c) from z.edge)
  · exact fun h => ⟨h.1,zero_border h.2⟩

lemma Rel.at_univ (h : Border U a) : Rel univ U a := ⟨every _,h⟩
end
section

namespace Bounds

lemma mono (h : Bounds X U c) (e : X ⊆ Y) (f : U ⊆ V) : Bounds Y V c := by
  obtain ⟨d,i,z⟩ := h
  exact ⟨_,enlarge i e,enlarge z f⟩

lemma of_chain (h : ChainIn U c) : Bounds X U c :=
  ⟨0,nil _ _,by simpa using h⟩

lemma of_fills (h : Fills X c) : Bounds X U c := by
  obtain ⟨d,i,rfl⟩ := h
  exact ⟨d,i,by rw [sub_self]; exact nil _ _⟩

lemma iff_empty : Bounds X ∅ c ↔ Fills X c := by
  refine ⟨?_,of_fills⟩
  rintro ⟨d,i,z⟩
  exact ⟨d,i,(sub_eq_zero.mp (inside_empty.mp z)).symm⟩

lemma add (h : Bounds X U a) (g : Bounds X U b) : Bounds X U (a+b) := by
  obtain ⟨d,i,y⟩ := h
  obtain ⟨e,l,z⟩ := g
  refine ⟨_,plus i l,?_⟩
  rw [map_add,show a+b-(boundary j d+boundary j e)=a-boundary j d+(b-boundary j e) by abel]
  exact plus y z

lemma sub (h : Bounds X U a) (g : Bounds X U b) : Bounds X U (a-b) := by
  obtain ⟨d,i,y⟩ := h
  obtain ⟨e,l,z⟩ := g
  refine ⟨_,minus i l,?_⟩
  rw [map_sub,show a-b-(boundary j d-boundary j e)=a-boundary j d-(b-boundary j e) by abel]
  exact minus y z

lemma scale (r : ℚ) (h : Bounds X U c) : Bounds X U (r • c) := by
  obtain ⟨d,i,y⟩ := h
  refine ⟨_,PD.scale r i,?_⟩
  rw [map_smul,← smul_sub]
  exact PD.scale r y

lemma neg (h : Bounds X U c) : Bounds X U (-c) := by simpa using h.scale (-1)

lemma symm (h : Bounds X U (a-b)) : Bounds X U (b-a) := by simpa using h.neg

lemma trans (h : Bounds X U (a-b)) (g : Bounds X U (b-c)) : Bounds X U (a-c) := by
  rw [show a-c=(a-b)+(b-c) by abel]
  exact h.add g

lemma of_diff (h : Bounds X U (a-b)) (g : Bounds X U b) : Bounds X U a := by
  simpa using h.add g

lemma rel (h : Bounds X U c) (sub : U ⊆ X) : Rel X U c := by
  obtain ⟨d,i,y⟩ := h
  have z := (supported y).sub (zero_border (U:=U) (isCycle_boundary j d) |>.scale (-1))
  have t : ChainIn X ((c-boundary j d) + boundary j d) := plus (enlarge y sub) (MV.edge i)
  exact ⟨by simpa using t,by simpa using z⟩

lemma act {f : C(E,F)} {B D : Set F} (h : Bounds X U c)
    (e : MapsTo f X B) (l : MapsTo f U D) : Bounds B D (Prism.act j f c) := by
  obtain ⟨d,i,y⟩ := h
  refine ⟨_,act_in e i,?_⟩
  rw [act_boundary,← map_sub]
  exact act_in l y
end Bounds

lemma Rel.act {f : C(E,F)} {B D : Set F} (h : Rel X U c)
    (e : MapsTo f X B) (l : MapsTo f U D) : Rel B D (Prism.act j f c) := by
  refine ⟨act_in e h.inside,?_⟩
  cases j with
  | zero => trivial
  | succ j =>
    change ChainIn D (boundary j _)
    rw [act_boundary]
    exact act_in l h.edge
end
section

abbrev Core (m : ℕ) (X U : Set E) :=
  ∃ a : Chain m E, Rel X U a ∧ ¬ Bounds X U a ∧
    ∀ b : Chain m E, Rel X U b → ∃ r : ℚ, Bounds X U (b - r • a)

lemma Core.any (t : Core j X U) (z : Rel X U c) (nz : ¬ Bounds X U c)
    (h : Rel X U a) : ∃ r : ℚ, Bounds X U (a-r • c) := by
  obtain ⟨v,_,_,sp⟩ := t
  obtain ⟨r,p⟩ := sp c z
  obtain ⟨s,q⟩ := sp a h
  have nr : r ≠ 0 := by
    rintro rfl
    exact nz (by simpa using p)
  have w := p.symm.scale (s / r)
  rw [smul_sub,smul_smul,div_mul_cancel₀ _ nr] at w
  exact ⟨_,q.trans w⟩

structure Bridge (X U : Set E) (j : ℕ) (Y V : Set F) (k : ℕ) where
  R : Chain j E → Chain k F → Prop
  forward : ∀ a, Rel X U a → ∃ b, Rel Y V b ∧ R a b
  back : ∀ b, Rel Y V b → ∃ a, Rel X U a ∧ R a b
  test : ∀ {a b}, R a b → (Bounds X U a ↔ Bounds Y V b)
  linear : ∀ {a b a' b'}, R a b → R a' b' → ∀ r : ℚ, R (a - r • a') (b - r • b')

namespace Bridge
variable {B D : Set F} (t : Bridge X U j B D k)

def flip : Bridge B D k X U j :=
  ⟨fun b a => t.R a b,t.back,t.forward,fun h => (t.test h).symm,fun h g => t.linear h g⟩

include t
theorem core (h : Core j X U) : Core k B D := by
  obtain ⟨a,ha,ne,s⟩ := h
  obtain ⟨b,hb,e⟩ := t.forward _ ha
  refine ⟨b,hb,ne ∘ (t.test e).mpr,?_⟩
  intro b' z
  obtain ⟨a',z',e'⟩ := t.back _ z
  obtain ⟨r,rh⟩ := s _ z'
  exact ⟨r,(t.test (t.linear e' e r)).mp rh⟩

theorem vanish (h : Vanishes j X U) : Vanishes k B D := by
  intro b z
  obtain ⟨a,ha,e⟩ := t.back _ z
  exact (t.test e).mp (h _ ha)
end Bridge

theorem transport {B D : Set F} (t : ∀ j, Bridge X U j B D j)
    (h : Elementary m X U) : Elementary m B D :=
  ⟨fun j r => (t j).vanish (h.1 j r),(t m).core h.2⟩
end
section
open VerifiedStokes.W863RegisteredSubdivision
section

def Opened (X U : Set E) : Prop := ∃ O, IsOpen O ∧ U = X ∩ O

lemma Opened.sub (h : Opened X U) : U ⊆ X := by
  obtain ⟨O,_,rfl⟩ := h
  exact inter_subset_left

lemma Opened.abs (h : IsOpen U) : Opened univ U := ⟨U,h,(univ_inter _).symm⟩

lemma Opened.diff (h : IsClosed U) (X : Set E) : Opened X (X \ U) :=
  ⟨Uᶜ,h.isOpen_compl,rfl⟩

def track (l j : ℕ) : Chain j E →ₗ[ℚ] Chain (j+1) E :=
  ∑ i ∈ Finset.range l, (correction j).comp (subdivision j ^ i)

lemma track_next (l : ℕ) (c : Chain j E) :
    track (l+1) j c = track l j c + correction j (((subdivision j)^[l]) c) := by
  rw [track,Finset.sum_range_succ,LinearMap.add_apply,LinearMap.comp_apply,Module.End.pow_apply]
  rfl

lemma track_in (l : ℕ) (hc : ChainIn X c) : ChainIn X (track l j c) := by
  induction l with
  | zero => simpa [track] using nil X (j+1)
  | succ l ih =>
    rw [track_next]
    exact plus ih (correction_inside _ (iterate_inside l _ hc))

lemma track_boundary (l : ℕ) (d : Chain (j+1) E) :
    boundary (j+1) (track l (j+1) d) =
      d - ((subdivision (j+1))^[l]) d - track l j (boundary j d) := by
  induction l with
  | zero => simp [track]
  | succ l ih =>
    rw [track_next,map_add,ih,boundary_correction_succ,sub_boundary,track_next,
      Function.iterate_succ_apply']
    abel

lemma subdiv_rel (l : ℕ) (hc : Rel X U c) :
    Bounds X U (c - ((subdivision j)^[l]) c) := by
  refine ⟨_,track_in l hc.inside,?_⟩
  cases j with
  | zero =>
    have h : boundary 0 (track l 0 c) = c - ((subdivision 0)^[l]) c := by
      induction l with
      | zero => simp [track]
      | succ l ih =>
        rw [track_next,map_add,ih,boundary_correction_zero,Function.iterate_succ_apply']
        abel
    rw [h,sub_self]
    exact nil _ _
  | succ j =>
    rw [track_boundary,sub_sub_cancel]
    exact track_in l hc.edge
end
section

lemma cut (hu : Opened X U) (hv : Opened X V) (h : ChainIn (U ∪ V) c) :
    ∃ l : ℕ, ∃ u v, ChainIn U u ∧ ChainIn V v ∧ ((subdivision j)^[l]) c = u + v := by
  obtain ⟨O,p,rfl⟩ := hu
  obtain ⟨P,q,rfl⟩ := hv
  have cover : X ∩ O ∪ X ∩ P ⊆ O ∪ P := union_subset_union inter_subset_right inter_subset_right
  obtain ⟨l,b⟩ := eventually_split h p q cover
  obtain ⟨u,v,iu,iv,e⟩ := b l le_rfl
  have t : X ∩ O ∪ X ∩ P ⊆ X := union_subset inter_subset_left inter_subset_left
  exact ⟨l,u,v,enlarge iu (inter_subset_inter_left _ t),
    enlarge iv (inter_subset_inter_left _ t),e⟩

lemma cut_edge (hu : Opened X U) (hv : Opened X V)
    {d : Chain (j+1) E} (h : ChainIn (U ∪ V) d)
    (ia : ChainIn U a) (ib : ChainIn V b) (e : boundary j d = a - b) :
    ∃ u v, ChainIn U u ∧ ChainIn V v ∧ boundary j d = boundary j u - boundary j v := by
  obtain ⟨l,u,v,iu,iv,r⟩ := cut hu hv h
  refine ⟨_,_,plus iu (track_in l ia),minus (track_in l ib) iv,?_⟩
  have z := boundary_boundary j (track l (j+1) d)
  rw [track_boundary,r,e,map_sub,map_sub,map_sub,map_add,map_sub] at z
  rw [map_add,map_sub]
  linear_combination (norm := abel) z

lemma excise_bounds (hu : Opened X U) (hv : Opened X V) (cov : X ⊆ U ∪ V)
    (ic : ChainIn V c) (h : Bounds X U c) : Bounds V (U ∩ V) c := by
  obtain ⟨d,i,e⟩ := h
  have t : ChainIn (V ∪ U) d := enlarge i (cov.trans (union_comm _ _).subset)
  obtain ⟨v,u,iv,iu,p⟩ := cut_edge hv hu t ic e (by abel)
  refine ⟨v,iv,overlap ?_ (minus ic (MV.edge iv))⟩
  rw [p] at e
  simpa only [show c-(boundary j v-boundary j u)-boundary j u=c-boundary j v by abel]
    using minus e (MV.edge iu)

lemma Rel.small (h : Rel X U c) (i : ChainIn V c) : Rel V (U ∩ V) c := by
  refine ⟨i,?_⟩
  cases j with
  | zero => trivial
  | succ j => exact overlap h.edge (MV.edge i)

lemma excise_rep (hu : Opened X U) (hv : Opened X V) (cov : X ⊆ U ∪ V)
    (h : Rel X U c) :
    ∃ v, Rel V (U ∩ V) v ∧ Bounds X U (c-v) := by
  obtain ⟨l,u,v,iu,iv,e⟩ := cut hu hv (enlarge h.inside cov)
  have z := subdiv_rel l h
  rw [e] at z
  have y : Bounds X U (c-v) := by
    rw [show c-v=c-(u+v)+u by abel]
    exact z.add (Bounds.of_chain iu)
  have s := h.sub (y.rel hu.sub)
  rw [sub_sub_cancel] at s
  exact ⟨v,s.small iv,y⟩
end
end
section
variable {B D : Set F}

lemma act_id (c : Chain j E) : act j (ContinuousMap.id E) c = c := by
  refine act_eq (act j (ContinuousMap.id E)) (LinearMap.id) ?_ (every c)
  intro s _
  rw [act_point,LinearMap.id_apply]
  rfl

lemma act_back (f : C(E,F)) (g : C(F,E)) (e : ∀ x ∈ X, g (f x) = x)
    (i : ChainIn X c) : act j g (act j f c) = c :=
  (act_comp f g (ContinuousMap.id E) e i).trans (act_id c)

def mapBridge (f : C(E,F)) (ix : MapsTo f X B) (iu : MapsTo f U D)
    (left : ∀ a : Chain j E, Rel X U a → Bounds B D (act j f a) → Bounds X U a)
    (right : ∀ b : Chain j F, Rel B D b →
      ∃ a, Rel X U a ∧ Bounds B D (b - act j f a)) :
    Bridge X U j B D j where
  R a b := Rel X U a ∧ Bounds B D (b - act j f a)
  forward a z := ⟨_,z.act ix iu,z,Bounds.of_chain (by rw [sub_self]; exact nil _ _)⟩
  back b h := by
    obtain ⟨a,z,x⟩ := right b h
    exact ⟨a,z,z,x⟩
  test := fun h => ⟨fun w => h.2.of_diff (w.act ix iu),fun w => left _ h.1 (h.2.symm.of_diff w)⟩
  linear := by
    rintro a b a' b' ⟨ha,z⟩ ⟨ha',z'⟩ r
    refine ⟨ha.sub (ha'.scale r),?_⟩
    rw [map_sub,map_smul,show b-r • b'-(act j f a-r • act j f a') =
      b-act j f a-r • (b'-act j f a') by rw [smul_sub]; abel]
    exact z.sub (z'.scale r)

def pairBridge (f : C(E,F)) (g : C(F,E))
    (ix : MapsTo f X B) (iu : MapsTo f U D) (ib : MapsTo g B X) (id' : MapsTo g D U)
    (lf : ∀ c : Chain j E, Rel X U c → Bounds X U (c-act j g (act j f c)))
    (rt : ∀ d : Chain j F, Rel B D d → Bounds B D (d-act j f (act j g d))) :
    Bridge X U j B D j :=
  mapBridge f ix iu (fun c z h => (lf c z).of_diff (h.act ib id'))
    (fun d z => ⟨_,z.act ib id',rt d z⟩)

def equivBridge (f : C(E,F)) (g : C(F,E))
    (ix : MapsTo f X B) (iu : MapsTo f U D) (ib : MapsTo g B X) (id' : MapsTo g D U)
    (lf : ∀ x ∈ X, g (f x) = x) (rt : ∀ y ∈ B, f (g y) = y) (j : ℕ) :
    Bridge X U j B D j :=
  pairBridge f g ix iu ib id' (fun c z => Bounds.of_chain
    (by rw [act_back f g lf z.inside,sub_self]; exact nil _ _)) (fun d z => Bounds.of_chain
    (by rw [act_back g f rt z.inside,sub_self]; exact nil _ _))

def excision (hu : Opened X U) (hv : Opened X V) (cov : X ⊆ U ∪ V) (j : ℕ) :
    Bridge V (U ∩ V) j X U j := by
  refine mapBridge (ContinuousMap.id E) hv.sub inter_subset_left ?_ ?_
  · intro a z hx
    rw [act_id] at hx
    exact excise_bounds hu hv cov z.inside hx
  · intro b h
    obtain ⟨a,z,e⟩ := excise_rep hu hv cov h
    exact ⟨a,z,by rwa [act_id]⟩
end
section

def Nice (m : ℕ) (X K : Set E) :=
  Elementary m X (X \ K) ∧ ∀ x ∈ K, ∀ c : Chain m E,
    Rel X (X \ K) c → Bounds X (X \ {x}) c → Bounds X (X \ K) c

omit [TopologicalSpace E] in
lemma diff_inter (X Y K : Set E) (sub : Y ⊆ X) : (X \ K) ∩ Y = Y \ K :=
  Set.ext fun _ => ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨sub h.1,h.2⟩,h.1⟩⟩

omit [TopologicalSpace E] in
lemma diff_cov (X : Set E) (s : Z ⊆ Y) : X ⊆ X \ Z ∪ Y := by
  intro x hx
  by_cases hz : x ∈ Z
  · exact Or.inr (s hz)
  exact Or.inl ⟨hx,hz⟩

lemma diff_bounds (hy : Opened X Y) (cl : IsClosed Z) (s : Z ⊆ Y)
    (ic : ChainIn Y c) (h : Bounds X (X \ Z) c) : Bounds Y (Y \ Z) c := by
  have t := excise_bounds (Opened.diff cl X) hy (diff_cov X s) ic h
  rwa [diff_inter X Y Z hy.sub] at t

theorem nice_iff [T1Space E] (hy : Opened X Y) (cl : IsClosed Z) (s : Z ⊆ Y) :
    Nice m X Z ↔ Nice m Y Z := by
  have w : ∀ j, Bridge Y (Y \ Z) j X (X \ Z) j := by
    rw [← diff_inter X Y Z hy.sub]
    exact excision (Opened.diff cl X) hy (diff_cov X s)
  constructor
  · rintro ⟨h,u⟩
    refine ⟨transport (fun j => (w j).flip) h,?_⟩
    intro x hx c z b
    apply diff_bounds hy cl s z.inside
    exact u x hx c (z.enlarge hy.sub (sdiff_subset_sdiff_left hy.sub))
      (b.mono hy.sub (sdiff_subset_sdiff_left hy.sub))
  · rintro ⟨h,u⟩
    refine ⟨transport w h,?_⟩
    intro x hx c z b
    obtain ⟨a,i,e⟩ := excise_rep (Opened.diff cl X) hy (diff_cov X s) z
    rw [diff_inter X Y Z hy.sub] at i
    have p := e.symm.mono Subset.rfl (sdiff_subset_sdiff_right (singleton_subset_iff.mpr hx))
    have t := diff_bounds hy isClosed_singleton (singleton_subset_iff.mpr (s hx))
      i.inside (p.of_diff b)
    exact e.of_diff ((u x hx _ i t).mono hy.sub (sdiff_subset_sdiff_left hy.sub))
end
section

lemma prism_in (H : Motion E) (sub : U ⊆ H.domain) (ic : ChainIn U c)
    (into : ∀ t, ∀ x ∈ U, H.move (t,x) ∈ V) : ChainIn V (prism H j c) := by
  apply allowed_iff.mp
  rw [← expand c,map_sum]
  apply Submodule.sum_mem
  intro s hs
  have p := ic s (Finsupp.mem_support_iff.mp hs)
  rw [map_smul,prism_point H (fun t => sub (p t))]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (point_allowed fun t => into _ _ (p _))

lemma move_relative (H : Motion E) (i : U ⊆ X) (d : X ⊆ H.domain) (z : Rel X U c)
    (ix : ∀ t, ∀ x ∈ X, H.move (t,x) ∈ X)
    (iu : ∀ t, ∀ x ∈ U, H.move (t,x) ∈ U) :
    Bounds X U (send H j c-c) := by
  have inc := enlarge z.inside d
  refine ⟨_,prism_in H d z.inside ix,?_⟩
  cases j with
  | zero =>
    rw [boundary_prism H inc trivial,sub_self]
    exact nil _ _
  | succ j =>
    have h : boundary (j+1) (prism H (j+1) c) =
        send H (j+1) c - c - prism H j (boundary j c) :=
      on_chain H ((boundary (j+1)).comp (prism H (j+1)))
        (send H (j+1) - LinearMap.id - (prism H j).comp (boundary j)) (prism_succ_point H) inc
    rw [h,sub_sub_cancel]
    exact prism_in H (i.trans d) z.edge iu

lemma move_map (H : Motion E) {f : C(E,E)}
    (i : U ⊆ X) (d : X ⊆ H.domain) (z : Rel X U c)
    (ix : ∀ t, ∀ x ∈ X, H.move (t,x) ∈ X)
    (iu : ∀ t, ∀ x ∈ U, H.move (t,x) ∈ U)
    (e : ∀ x ∈ X, H.move (1,x) = f x) :
    Bounds X U (c-act j f c) := by
  have cp : send H j c = act j f c := by
    refine act_eq (send H j) (act j f) ?_ z.inside
    intro s hs
    rw [send_point H (fun t => d (hs t)),act_point]
    exact congrArg point (ContinuousMap.ext fun t => e _ (hs t))
  rw [← cp]
  exact (move_relative H i d z ix iu).symm
end
end
section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}

def clip01 (t : ℝ) := max 0 (min t 1)

lemma in01 (t : ℝ) : clip01 t ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩

lemma straight (f : C(E,E)) (i : U ⊆ X) (z : Rel X U c)
    (ix : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ X, (1-t) • x + t • f x ∈ X)
    (iu : ∀ t ∈ Icc (0:ℝ) 1, ∀ x ∈ U, (1-t) • x + t • f x ∈ U) :
    Bounds X U (c-act j f c) := by
  let H : Motion E := {
    domain := X
    move := fun p => (1-clip01 p.1) • p.2 + clip01 p.1 • f p.2
    continuous := by
      intro t x _
      have h : Continuous clip01 := by unfold clip01; fun_prop
      exact (((continuous_const.sub (h.comp continuous_fst)).smul continuous_snd).add
        ((h.comp continuous_fst).smul (f.continuous.comp continuous_snd))).continuousAt
    start := by intro x _; simp [clip01] }
  apply move_map H i Subset.rfl z (fun t => ix _ (in01 t)) (fun t => iu _ (in01 t))
  intro x _
  simp [H,clip01]

def Ray (U : Set E) (x : E) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ U, (1-t) • y + t • x ∈ U

lemma star_kills {x : E} (i : U ⊆ X) (hx : x ∈ U)
    (ix : Ray X x) (iu : Ray U x) (j : ℕ) : Vanishes j X U := by
  intro c z
  apply (straight (ContinuousMap.const E x) i z ix iu).of_diff
  exact Bounds.of_chain (act_in (f:=ContinuousMap.const E x) (fun _ _ => hx) z.inside)

lemma all_star {x : E} (hx : x ∈ U) (iu : Ray U x) (j : ℕ) : Vanishes j univ U :=
  star_kills (subset_univ U) hx (fun _ _ _ _ => mem_univ _) iu j
end
section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}

def foot (c : Chain j E) : Set E := ⋃ s ∈ c.support, range s

lemma foot_compact (c : Chain j E) : IsCompact (foot c) :=
  c.support.finite_toSet.isCompact_biUnion (fun s _ => isCompact_range s.continuous)

lemma foot_in (c : Chain j E) : ChainIn (foot c) c :=
  fun s hs t => mem_iUnion₂.mpr ⟨s,Finsupp.mem_support_iff.mpr hs,t,rfl⟩

lemma foot_subset (h : ChainIn X c) : foot c ⊆ X := by
  intro x hx
  obtain ⟨s,hs,t,rfl⟩ := mem_iUnion₂.mp hx
  exact h _ (Finsupp.mem_support_iff.mp hs) t

def rim {j : ℕ} (c : Chain j E) : Set E :=
  match j,c with
  | 0,_ => ∅
  | j+1,d => foot (boundary j d)

lemma rim_compact (c : Chain j E) : IsCompact (rim c) := by
  cases j with
  | zero => exact isCompact_empty
  | succ j => exact foot_compact _

lemma rim_subset (h : Border X c) : rim c ⊆ X := by
  cases j with
  | zero => exact empty_subset _
  | succ j => exact foot_subset (show ChainIn X (boundary j c) from h)

lemma rim_in (c : Chain j E) : Border (rim c) c := by
  cases j with
  | zero => trivial
  | succ j => exact foot_in (boundary j c)

lemma rim_act {f : C(E,F)} {V : Set F} (h : MapsTo f (rim c) V) :
    Border V (act j f c) :=
  ((Rel.at_univ (rim_in c)).act (mapsTo_univ f _) h).edge
end
section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}
open Metric
variable {x : E} {K : Set E} {r : ℝ}

def stretch (x : E) (r : ℝ) : C(E,E) :=
  ⟨fun y => x + r • (y-x),continuous_const.add
    (continuous_const.smul (continuous_id.sub continuous_const))⟩

lemma outward (h : Convex ℝ K) (hx : x ∈ K) (hr : 1 ≤ r) :
    MapsTo (stretch x r) Kᶜ Kᶜ := by
  intro y hy he
  have pr : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have e : (1-r⁻¹) • x + r⁻¹ • stretch x r y = y := by
    change (1-r⁻¹) • x + r⁻¹ • (x + r • (y-x)) = y
    rw [sub_smul,one_smul,smul_add,inv_smul_smul₀ pr.ne']
    abel
  apply hy
  rw [← e]
  exact h hx he (sub_nonneg.mpr (inv_le_one_of_one_le₀ hr)) (by positivity) (by ring)

lemma outside_homotopy (h : Convex ℝ K) (hx : x ∈ K) (hr : 1 ≤ r)
    (z : Rel univ Kᶜ c) : Bounds univ Kᶜ (c - act j (stretch x r) c) := by
  refine straight _ (subset_univ _) z (fun _ _ _ _ => mem_univ _) ?_
  intro t ht y hy
  have e : (1-t) • y + t • stretch x r y = stretch x (1+t*(r-1)) y := by
    change (1-t) • y + t • (x + r • (y-x)) = x + (1+t*(r-1)) • (y-x)
    rw [add_smul,one_smul,mul_smul,sub_smul r,one_smul,smul_add,smul_sub t,sub_smul,one_smul,smul_sub t y x]
    abel
  rw [e]
  exact outward h hx (le_add_of_nonneg_right (mul_nonneg ht.1 (sub_nonneg.mpr hr))) hy

lemma far (cp : IsCompact K) (hc : IsCompact X) (ex : x ∉ X) :
    ∃ r : ℝ, 1 ≤ r ∧ MapsTo (stretch x r) X Kᶜ := by
  obtain ⟨ε,pe,hε⟩ := Metric.isOpen_iff.mp hc.isClosed.isOpen_compl x (mem_compl ex)
  obtain ⟨M,m⟩ := cp.isBounded.subset_ball x
  let r := max 1 (M/ε)
  have hr : 1 ≤ r := le_max_left _ _
  have p : 0 < r := zero_lt_one.trans_le hr
  refine ⟨r,hr,?_⟩
  intro y hy hz
  have le : ε ≤ ‖y-x‖ := by
    rw [← dist_eq_norm]
    exact not_lt.mp (fun e => hε (mem_ball.mpr e) hy)
  have g := mem_ball.mp (m hz)
  change dist (x+r • (y-x)) x < M at g
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos p] at g
  exact (not_lt_of_ge (((div_le_iff₀ pe).mp (le_max_right 1 (M/ε))).trans
    (mul_le_mul_of_nonneg_left le p.le))) g
end
section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}
section

def Link (X U V : Set E) (d : Chain (j+1) E) (a : Chain j E) : Prop :=
  ∃ u v, ChainIn X u ∧ ChainIn X v ∧
    ChainIn U (a-boundary j u) ∧ ChainIn V (a-boundary j v) ∧ d=u-v

variable {d e : Chain (j+1) E}

lemma Link.upper (h : Link X U V d a) : Rel X (U ∪ V) d := by
  obtain ⟨u,v,i,l,r,t,rfl⟩ := h
  refine ⟨minus i l,?_⟩
  change ChainIn (U ∪ V) (boundary j (u-v))
  rw [map_sub,show boundary j u-boundary j v=(a-boundary j v)-(a-boundary j u) by abel]
  exact minus (enlarge t subset_union_right) (enlarge r subset_union_left)

lemma Link.lower (h : Link X U V d a) (s : U ⊆ X) : Rel X (U ∩ V) a := by
  obtain ⟨u,v,i,l,r,t,rfl⟩ := h
  have z := (Bounds.rel (c:=a) ⟨u,i,r⟩ s)
  refine ⟨z.inside,?_⟩
  cases j with
  | zero => trivial
  | succ j =>
    have b := MV.edge t
    rw [map_sub,boundary_boundary,sub_zero] at b
    exact overlap z.edge b

lemma Link.linear (h : Link X U V d a) (g : Link X U V e b) (r : ℚ) :
    Link X U V (d-r • e) (a-r • b) := by
  obtain ⟨u,v,i,l,y,z,rfl⟩ := h
  obtain ⟨u',v',i',l',y',z',rfl⟩ := g
  refine ⟨_,_,minus i (scale r i'),minus l (scale r l'),?_,?_,by rw [smul_sub]; abel⟩
  · rw [map_sub,map_smul,show a-r • b-(boundary j u-r • boundary j u') =
      a-boundary j u-r • (b-boundary j u') by rw [smul_sub]; abel]
    exact minus y (scale r y')
  · rw [map_sub,map_smul,show a-r • b-(boundary j v-r • boundary j v') =
      a-boundary j v-r • (b-boundary j v') by rw [smul_sub]; abel]
    exact minus z (scale r z')

lemma Link.down (h : Link X U V d a) (hu : Opened X U) (hv : Opened X V)
    (n : Bounds X (U ∪ V) d) : Bounds X (U ∩ V) a := by
  obtain ⟨u,v,i,l,y,z,rfl⟩ := h
  obtain ⟨w,_,q⟩ := n
  have ed : boundary j (u-v-boundary (j+1) w) = (a-boundary j v)-(a-boundary j u) := by
    rw [map_sub,map_sub,boundary_boundary]; abel
  rw [union_comm] at q
  obtain ⟨r,s,ir,is,ef⟩ := cut_edge hv hu q z y ed
  rw [ed] at ef
  refine ⟨_,plus i (enlarge is hu.sub),overlap ?_ ?_⟩
  · rw [map_add,show a-(boundary j u+boundary j s)=a-boundary j u-boundary j s by abel]
    exact minus y (MV.edge is)
  · rw [map_add,show a-(boundary j u+boundary j s)=a-boundary j v-boundary j r by
      linear_combination (norm := abel) -ef]
    exact minus z (MV.edge ir)

lemma local_inject (hu : Opened X U) (hv : Opened X V)
    (van : Vanishes (j+1) X (U ∪ V)) (x : Bounds X U a) (y : Bounds X V a) :
    Bounds X (U ∩ V) a := by
  obtain ⟨u,i,b⟩ := x
  obtain ⟨v,l,c⟩ := y
  have h : Link X U V (u-v) a := ⟨u,v,i,l,b,c,rfl⟩
  exact h.down hu hv (van _ h.upper)
end
section
open VerifiedStokes.W863RegisteredSubdivision
variable {d : Chain (j+1) E}

lemma Link.up (h : Link X U V d a) (hu : Vanishes (j+1) X U) (hv : Vanishes (j+1) X V)
    (n : Bounds X (U ∩ V) a) : Bounds X (U ∪ V) d := by
  obtain ⟨u,v,i,l,y,z,rfl⟩ := h
  obtain ⟨w,o,q⟩ := n
  have h₁ : Rel X U (u-w) := by
    refine ⟨minus i o,?_⟩
    change ChainIn U (boundary j _)
    rw [map_sub,show boundary j u-boundary j w=(a-boundary j w)-(a-boundary j u) by abel]
    exact minus (enlarge q inter_subset_left) y
  have h₂ : Rel X V (v-w) := by
    refine ⟨minus l o,?_⟩
    change ChainIn V (boundary j _)
    rw [map_sub,show boundary j v-boundary j w=(a-boundary j w)-(a-boundary j v) by abel]
    exact minus (enlarge q inter_subset_right) z
  exact ((hu _ h₁).mono Subset.rfl subset_union_left).trans
    ((hv _ h₂).symm.mono Subset.rfl subset_union_right)

lemma make_link (hu : Opened X U) (hv : Opened X V) (z : Rel X (U ∪ V) d) :
    ∃ e a, Link X U V e a ∧ Bounds X (U ∪ V) (d-e) := by
  obtain ⟨l,u,v,i,o,h⟩ := cut hu hv (show ChainIn (U ∪ V) (boundary j d) from z.edge)
  let e := ((subdivision (j+1))^[l]) d
  have m : boundary j e = u+v := (sub_boundary l d).trans h
  have t : Link X U V e v := by
    refine ⟨e,0,iterate_inside l _ z.inside,nil _ _,?_,by simpa using o,(sub_zero _).symm⟩
    rw [m,show v-(u+v) = -u by abel]
    exact negative i
  exact ⟨_,_,t,subdiv_rel l z⟩

lemma Link.from_lower (hu : Vanishes j X U) (hv : Vanishes j X V)
    (z : Rel X (U ∩ V) a) : ∃ d, Link X U V d a := by
  obtain ⟨u,i,y⟩ := hu _ (z.enlarge Subset.rfl inter_subset_left)
  obtain ⟨v,l,t⟩ := hv _ (z.enlarge Subset.rfl inter_subset_right)
  exact ⟨_,u,v,i,l,y,t,rfl⟩

def linkBridge (hu : Opened X U) (hv : Opened X V)
    (vu : ∀ j, Vanishes j X U) (vv : ∀ j, Vanishes j X V) (j : ℕ) :
    Bridge X (U ∩ V) j X (U ∪ V) (j+1) where
  R a d := ∃ e, Link X U V e a ∧ Bounds X (U ∪ V) (d-e)
  forward a z := by
    obtain ⟨d,l⟩ := Link.from_lower (vu _) (vv _) z
    exact ⟨_,l.upper,d,l,Bounds.of_chain (by rw [sub_self]; exact nil _ _)⟩
  back d z := by
    obtain ⟨e,a,l,h⟩ := make_link hu hv z
    exact ⟨_,l.lower hu.sub,e,l,h⟩
  test := by
    rintro a d ⟨e,l,h⟩
    exact ⟨fun n => h.of_diff (l.up (vu _) (vv _) n),fun n => l.down hu hv (h.symm.of_diff n)⟩
  linear := by
    rintro a d a' d' ⟨e,l,h⟩ ⟨e',l',h'⟩ r
    refine ⟨_,l.linear l' r,?_⟩
    rw [show d-r • d'-(e-r • e')=d-e-r • (d'-e') by rw [smul_sub]; abel]
    exact h.sub (h'.scale _)

theorem suspension (hu : Opened X U) (hv : Opened X V)
    (vu : ∀ j, Vanishes j X U) (vv : ∀ j, Vanishes j X V)
    (h : Elementary m X (U ∩ V)) : Elementary (m+1) X (U ∪ V) := by
  refine ⟨?_,(linkBridge hu hv vu vv m).core h.2⟩
  rintro (_|j) ne
  · intro c z
    exact (vu 0 c ⟨z.inside,trivial⟩).mono Subset.rfl subset_union_left
  exact (linkBridge hu hv vu vv j).vanish (h.1 j (fun e => ne (congrArg Nat.succ e)))
end
end
section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}

def half (r : ℝ) : Set (ℝ × E) := {p | 0 < r*p.1 ∨ p.2 ≠ 0}

omit [NormedSpace ℝ E] in
lemma open_half (r : ℝ) : Opened univ (half (E:=E) r) :=
  Opened.abs ((isOpen_lt continuous_const (continuous_const.mul continuous_fst)).union
    (isOpen_ne_fun continuous_snd continuous_const))

lemma vanish_half {r : ℝ} (hr : r ≠ 0) (j : ℕ) : Vanishes j univ (half (E:=E) r) := by
  apply all_star (x:=(r,(0:E))) (Or.inl (mul_self_pos.mpr hr))
  intro t ht p hp
  rcases ht.2.eq_or_lt with ht|lt
  · subst t
    simp only [sub_self,zero_smul,one_smul,zero_add]
    exact Or.inl (mul_self_pos.mpr hr)
  rcases hp with e|e
  · left
    change 0 < r*((1-t)*p.1+t*r)
    rw [show r*((1-t)*p.1+t*r)=(1-t)*(r*p.1)+t*(r*r) by ring]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr lt) e) (mul_nonneg ht.1 (mul_self_nonneg r))
  · right
    change (1-t) • p.2 + t • (0:E) ≠ 0
    rw [smul_zero,add_zero]
    exact smul_ne_zero (sub_pos.mpr lt).ne' e

def punct (x : E) : Set E := {y | y ≠ x}

omit [NormedSpace ℝ E] in
lemma halves : half 1 ∪ half (-1) = punct (0 : ℝ × E) := by
  ext ⟨t,x⟩
  change (0 < 1*t ∨ x ≠ 0) ∨ (0 < -1*t ∨ x ≠ 0) ↔ (t,x) ≠ ((0:ℝ),(0:E))
  simp only [ne_eq,Prod.mk.injEq,one_mul,neg_one_mul,neg_pos]
  by_cases hx : x = 0
  · simp only [hx,not_true_eq_false,or_false,and_true]
    exact ⟨fun h => h.elim (fun t => t.ne') (fun t => t.ne),fun h => (lt_or_gt_of_ne h).symm⟩
  · simp [hx]

omit [NormedSpace ℝ E] in
lemma waist : half 1 ∩ half (-1) = {p : ℝ × E | p.2 ≠ 0} := by
  ext ⟨t,x⟩
  change (0 < 1*t ∨ x ≠ 0) ∧ (0 < -1*t ∨ x ≠ 0) ↔ x ≠ 0
  rw [one_mul,neg_one_mul,neg_pos]
  exact ⟨fun h => (h.1.elim (fun a => h.2.resolve_left (not_lt_of_ge a.le)) id),
    fun h => ⟨Or.inr h,Or.inr h⟩⟩

theorem waist_equiv (h : Elementary m univ (punct (0:E))) :
    Elementary m univ {p : ℝ × E | p.2 ≠ 0} := by
  let f : C(E,ℝ × E) := ⟨fun x => (0,x),continuous_const.prodMk continuous_id⟩
  let g : C(ℝ × E,E) := ⟨Prod.snd,continuous_snd⟩
  refine transport (fun j => ?_) h
  refine pairBridge f g (fun _ _ => mem_univ _) (fun _ h => h)
    (fun _ _ => mem_univ _) (fun _ h => h) ?_ ?_
  · intro c z
    rw [act_back f g (fun _ _ => rfl) z.inside,sub_self]
    exact Bounds.of_chain (nil _ _)
  · intro c z
    rw [act_comp g f (f.comp g) (fun _ _ => rfl) z.inside]
    apply straight _ (subset_univ _) z (fun _ _ _ _ => mem_univ _)
    intro t _ p hp
    change (1-t) • p.2 + t • p.2 ≠ 0
    rwa [← add_smul,sub_add_cancel,one_smul]

theorem punct_next (h : Elementary m univ (punct (0:E))) :
    Elementary (m+1) univ (punct (0 : ℝ × E)) := by
  rw [← halves]
  apply suspension (open_half _) (open_half _) (vanish_half one_ne_zero)
    (vanish_half (neg_ne_zero.mpr one_ne_zero))
  rw [waist]
  exact waist_equiv h
end
section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}

def mass (j : ℕ) : Chain j E →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ fun _ => 1

def mark (j : ℕ) (x : E) := point (j:=j) (ContinuousMap.const _ x)

lemma mass_one (s : Simplex j E) : mass j (point s) = 1 := by
  rw [mass,point,Finsupp.linearCombination_single,one_smul]

lemma mass_mark (j : ℕ) (x : E) : mass j (mark j x) = 1 := mass_one _

lemma mark_in (j : ℕ) {x : E} (h : x ∈ X) : ChainIn X (mark j x) :=
  allowed_iff.mp (point_allowed fun _ => h)

def signs (j : ℕ) : ℚ := ∑ i : Fin (j+1), (-1:ℚ)^i.val

lemma signs_succ (j : ℕ) : signs (j+1) = 1-signs j := by
  rw [signs,signs,Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,Fin.val_succ,pow_succ,mul_neg_one,
    Finset.sum_neg_distrib,sub_eq_add_neg]

lemma mass_boundary (d : Chain (j+1) E) :
    mass j (boundary j d) = signs (j+1) * mass (j+1) d := by
  rw [← expand d,map_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_smul,map_smul,map_smul,boundary_point,map_sum,mass_one]
  simp only [map_smul,mass_one,smul_eq_mul,mul_one,signs]
  exact mul_comm _ _

lemma mark_boundary (j : ℕ) (x : E) :
    boundary j (mark (j+1) x) = signs (j+1) • mark j x := by
  rw [mark,boundary_point,signs,Finset.sum_smul]
  exact Finset.sum_congr rfl fun _ _ => rfl

lemma mass_zero_edge (d : Chain 1 E) : mass 0 (boundary 0 d) = 0 := by
  rw [mass_boundary,signs_succ]
  simp [signs]

lemma const_act (c : Chain j E) (y : F) :
    act j (ContinuousMap.const E y) c = mass j c • mark j y := by
  rw [← expand c,map_sum,map_sum,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_smul,map_smul,act_point,mass_one,smul_eq_mul,mul_one]
  rfl

lemma at_one {x : E} (i : ChainIn {x} c) : c = mass j c • mark j x := by
  rw [← const_act]
  refine Eq.symm (act_eq _ (LinearMap.id) ?_ i)
  intro s hs
  rw [act_point,LinearMap.id_apply]
  exact congrArg point (ContinuousMap.ext fun t => (show s t = x from hs t).symm)

theorem point_fill {x : E} (hx : x ∈ X) (i : ChainIn {x} c) (z : IsCycle c)
    (pos : 0 < j) : Fills X c := by
  cases j with
  | zero => omega
  | succ j =>
    have m := mass_boundary c
    change boundary j c = 0 at z
    rw [z,map_zero] at m
    refine ⟨_,scale (mass _ c) (mark_in (j+2) hx),?_⟩
    rw [map_smul,mark_boundary,smul_smul,signs_succ (j+1),mul_sub,mul_one,
      mul_comm (mass _ c),← m,sub_zero]
    exact (at_one i).symm

theorem singleton (x : E) : Elementary 0 {x} ∅ := by
  constructor
  · intro j ne c hz
    obtain ⟨i,z⟩ := Rel.iff_empty.mp hz
    exact Bounds.iff_empty.mpr (point_fill (mem_singleton x) i z (Nat.pos_of_ne_zero ne))
  refine ⟨mark 0 x,⟨mark_in _ (mem_singleton x),trivial⟩,?_,?_⟩
  · intro h
    obtain ⟨b,_,e⟩ := Bounds.iff_empty.mp h
    have t := mass_zero_edge b
    rw [e,mass_mark] at t
    exact one_ne_zero t
  intro c hc
  exact ⟨_,Bounds.of_chain (inside_empty.mpr (sub_eq_zero.mpr (at_one hc.inside)))⟩
end
section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}
section
open Module

lemma transport_punct (L : E ≃L[ℝ] F) (h : Elementary m univ (punct (0:E))) :
    Elementary m univ (punct (0:F)) := by
  let f : C(E,F) := ⟨L,L.continuous⟩
  let g : C(F,E) := ⟨L.symm,L.symm.continuous⟩
  refine transport (equivBridge f g (fun _ _ => mem_univ _) ?_
    (fun _ _ => mem_univ _) ?_ (fun _ _ => L.symm_apply_apply _)
    (fun _ _ => L.apply_symm_apply _)) h
  · intro x hx
    exact fun hz => hx (L.injective ((show L x = 0 from hz).trans (map_zero L).symm))
  · intro y hy
    exact fun hz => hy (L.symm.injective ((show L.symm y = 0 from hz).trans (map_zero _).symm))

lemma punct_fin (m : ℕ) : Elementary m univ (punct (0 : Fin m → ℝ)) := by
  induction m with
  | zero =>
    rw [show punct (0 : Fin 0 → ℝ) = ∅ from eq_empty_iff_forall_notMem.mpr
      (fun x h => h (Subsingleton.elim x 0))]
    rw [show (univ : Set (Fin 0 → ℝ)) = {0} from Set.ext fun z => ⟨fun _ => Subsingleton.elim z 0,fun _=>mem_univ _⟩]
    exact singleton _
  | succ m ih =>
    exact transport_punct (ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_prod,add_comm])) (punct_next ih)

lemma punct_zero [FiniteDimensional ℝ E] (m : ℕ) (d : finrank ℝ E = m) :
    Elementary m univ (punct (0:E)) :=
  transport_punct (ContinuousLinearEquiv.ofFinrankEq (by simp [d])) (punct_fin m)

theorem local_vector [FiniteDimensional ℝ E] (m : ℕ) (d : finrank ℝ E = m) (x : E) :
    Elementary m univ (punct x) := by
  let f : C(E,E) := ⟨fun z => z+x,continuous_id.add continuous_const⟩
  let g : C(E,E) := ⟨fun z => z-x,continuous_id.sub continuous_const⟩
  refine transport (equivBridge f g (fun _ _ => mem_univ _) ?_
    (fun _ _ => mem_univ _) ?_ (fun _ _ => add_sub_cancel_right _ _)
    (fun _ _ => sub_add_cancel _ _)) (punct_zero m d)
  · intro z hz
    exact fun h => hz (add_right_cancel (show z+x=0+x by rw [zero_add]; exact h))
  · exact fun _ hz h => hz (sub_eq_zero.mp h)
end
section
variable {K : Set E} {x : E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma larger (hx : x ∈ K) : Kᶜ ⊆ punct x :=
  fun _ hy e => hy (e.symm ▸ hx)

theorem compact_bound (cp : IsCompact K) (cv : Convex ℝ K) (hx : x ∈ K)
    (z : Rel univ Kᶜ c) (b : Bounds univ (punct x) c) : Bounds univ Kᶜ c := by
  obtain ⟨d,i,t⟩ := b
  have ex : x ∉ foot (c - boundary j d) := fun h => foot_subset t h rfl
  obtain ⟨r,hr,o⟩ := far cp (foot_compact _) ex
  apply (outside_homotopy cv hx hr z).of_diff
  refine ⟨act _ (stretch x r) d,every _,?_⟩
  rw [act_boundary,← map_sub]
  exact act_in o (foot_in _)

def compact_bridge (cp : IsCompact K) (cv : Convex ℝ K) (hx : x ∈ K) (j : ℕ) :
    Bridge univ Kᶜ j univ (punct x) j := by
  refine mapBridge (ContinuousMap.id E) (subset_univ _) (larger hx) ?_ ?_
  · intro a z b
    rw [act_id] at b
    exact compact_bound cp cv hx z b
  · intro b z
    have ex : x ∉ rim b := fun h => rim_subset z.edge h rfl
    obtain ⟨r,hr,o⟩ := far cp (rim_compact _) ex
    refine ⟨_,Rel.at_univ (rim_act o),?_⟩
    rw [act_id]
    exact outside_homotopy (convex_singleton x) (mem_singleton _) hr z

theorem nice_compact [FiniteDimensional ℝ E] (d : Module.finrank ℝ E = m)
    (cp : IsCompact K) (cv : Convex ℝ K) (ne : K.Nonempty) : Nice m univ K := by
  obtain ⟨y,hy⟩ := ne
  refine ⟨?_,?_⟩
  · rw [← compl_eq_univ_sdiff]
    exact transport (fun j => (compact_bridge cp cv hy j).flip) (local_vector m d y)
  intro x hx c z b
  rw [← compl_eq_univ_sdiff] at z b ⊢
  exact compact_bound cp cv hx z b
end
end
section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}

structure Patch (X : Set E) (Y : Set F) where
  f : C(E,F)
  g : C(F,E)
  forward : MapsTo f X Y
  back : MapsTo g Y X
  left : ∀ x ∈ X, g (f x) = x
  right : ∀ y ∈ Y, f (g y) = y

namespace Patch
variable {B : Set F} (t : Patch X B) {K : Set E}

lemma away (s : K ⊆ X) : MapsTo t.f (X \ K) (B \ t.f '' K) := by
  intro x hx
  refine ⟨t.forward hx.1,?_⟩
  rintro ⟨y,hy,e⟩
  apply hx.2
  rw [← t.left x hx.1,← e,t.left y (s hy)]
  exact hy

lemma undo : MapsTo t.g (B \ t.f '' K) (X \ K) := by
  intro y hy
  exact ⟨t.back hy.1,fun h => hy.2 ⟨_,h,t.right _ hy.1⟩⟩

lemma nice (s : K ⊆ X) (h : Nice m X K) : Nice m B (t.f '' K) := by
  refine ⟨transport (equivBridge t.f t.g t.forward (t.away s) t.back t.undo t.left t.right) h.1,?_⟩
  rintro _ ⟨x,hx,rfl⟩ c z w
  have a := z.act t.back t.undo
  have i : MapsTo t.g (B \ {t.f x}) (X \ {x}) := by
    rw [← image_singleton]
    exact t.undo
  have p := (h.2 x hx _ a (w.act t.back i)).act t.forward (t.away s)
  rwa [act_back _ _ t.right z.inside] at p
end Patch

def Around (X : Set E) (x : E) (K : Set E) : Prop :=
  ∃ O, IsOpen O ∧ x ∈ O ∧ X ∩ O ⊆ K

structure Local (m : ℕ) (X : Set E) : Prop where
  point : ∀ x ∈ X, Elementary m X (X \ {x})
  basis : ∀ x ∈ X, ∀ O, IsOpen O → x ∈ O → ∃ K, K ⊆ X ∩ O ∧
    IsCompact K ∧ Around X x K ∧ Nice m X K
end
section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}
open Metric
variable {D : Set F} {x : E}

omit [NormedSpace ℝ E] in
theorem patch_nice [FiniteDimensional ℝ F] (d : Module.finrank ℝ F = m)
    (t : Patch D U) (od : IsOpen D) (ou : Opened X U)
    {V : Set F} (cp : IsCompact V) (cv : Convex ℝ V) (ne : V.Nonempty) (s : V ⊆ D) :
    Nice m X (t.f '' V) := by
  have a := (nice_iff (Opened.abs od) cp.isClosed s).mp (nice_compact d cp cv ne)
  exact (nice_iff ou (cp.image t.f.continuous).isClosed
    (image_subset_iff.mpr (t.forward.mono_left s))).mpr (t.nice s a)

def HasAtlas (X : Set E) (F : Type) [TopologicalSpace F] : Prop :=
  ∀ x ∈ X, ∃ (D : Set F) (U : Set E), IsOpen D ∧ Opened X U ∧ x ∈ U ∧ Nonempty (Patch D U)

omit [NormedSpace ℝ E] in
theorem atlas_local [FiniteDimensional ℝ F] (d : Module.finrank ℝ F = m)
    (p : HasAtlas X F) : Local m X := by
  have := FiniteDimensional.proper ℝ F
  constructor
  · intro x hx
    obtain ⟨D,U,od,ou,xu,⟨t⟩⟩ := p x hx
    have w := patch_nice d t od ou (isCompact_singleton (x:=t.g x))
      (convex_singleton _) (singleton_nonempty _) (singleton_subset_iff.mpr (t.back xu))
    rw [image_singleton,t.right x xu] at w
    exact w.1
  intro x hx O op xo
  obtain ⟨D,U,od,ou,xu,⟨t⟩⟩ := p x hx
  let y := t.g x
  have a : y ∈ D ∩ t.f ⁻¹' O := ⟨t.back xu,by
    change t.f (t.g x) ∈ O
    rwa [t.right x xu]⟩
  obtain ⟨r,pr,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((od.inter (op.preimage t.f.continuous)).mem_nhds a)
  have sub : closedBall y r ⊆ D := s.trans inter_subset_left
  have cp := isCompact_closedBall y r
  refine ⟨_,?_,cp.image t.f.continuous,?_,
    patch_nice d t od ou cp (convex_closedBall y r) ⟨y,mem_closedBall_self pr.le⟩ sub⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨ou.sub (t.forward (sub hz)),(s hz).2⟩
  obtain ⟨B,hB,e⟩ := ou
  rw [e] at xu
  refine ⟨B ∩ t.g ⁻¹' ball y r,hB.inter (isOpen_ball.preimage t.g.continuous),
    ⟨xu.2,mem_ball_self pr⟩,?_⟩
  intro z hz
  have zu : z ∈ U := e.symm ▸ (show z ∈ X ∩ B from ⟨hz.1,hz.2.1⟩)
  exact ⟨t.g z,ball_subset_closedBall hz.2.2,t.right z zu⟩
end
section
variable {E F : Type} [MetricSpace E] [MetricSpace F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}
open Metric

lemma extend_map [TietzeExtension.{0,0} F] {f : E → F}
    (h : IsClosed X) (c : ContinuousOn f X) : ∃ g : C(E,F), EqOn g f X := by
  let g : C(X,F) := ⟨_,continuousOn_iff_continuous_domRestrict.mp c⟩
  obtain ⟨G,hG⟩ := g.exists_restrict_eq h
  exact ⟨G,fun x hx => DFunLike.congr_fun hG ⟨x,hx⟩⟩

theorem chart [TietzeExtension.{0,0} E] [TietzeExtension.{0,0} F]
    {D : Set F} {x : E} {f : F → E} {g : E → F}
    (cl : IsClosed X) (ox : x ∈ X) (ov : IsOpen V) (xv : x ∈ V)
    (od : IsOpen D) (cf : ContinuousOn f D) (cg : ContinuousOn g (X ∩ V))
    (s : f '' D = X ∩ V) (l : ∀ y ∈ D, g (f y) = y) :
    ∃ (W : Set F) (U : Set E), IsOpen W ∧ Opened X U ∧ x ∈ U ∧ Nonempty (Patch W U) := by
  have back : ∀ y ∈ X ∩ V, g y ∈ D ∧ f (g y) = y := by
    rw [← s]
    rintro _ ⟨u,hu,rfl⟩
    rw [l _ hu]
    exact ⟨hu,rfl⟩
  obtain ⟨d,r⟩ := back x ⟨ox,xv⟩
  obtain ⟨ε,pe,b⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ov.mem_nhds xv)
  let A := X ∩ closedBall x ε
  obtain ⟨G,hG⟩ := extend_map (cl.inter isClosed_closedBall)
    (cg.mono (inter_subset_inter_right X b))
  have cf' : ContinuousAt f (g x) := (cf _ d).continuousAt (od.mem_nhds d)
  have i : ball x ε ∈ 𝓝 (f (g x)) := by rw [r]; exact ball_mem_nhds _ pe
  obtain ⟨δ,pδ,q⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Filter.inter_mem (od.mem_nhds d) (cf'.preimage_mem_nhds i))
  obtain ⟨P,hP⟩ := extend_map isClosed_closedBall (cf.mono (q.trans inter_subset_left))
  let W := ball (g x) δ
  let O := ball x ε ∩ G ⁻¹' W
  have inside : X ∩ O ⊆ A := fun _ h => ⟨h.1,ball_subset_closedBall h.2.1⟩
  have a : A ⊆ X ∩ V := fun _ h => ⟨h.1,b h.2⟩
  have points (u) (hu : u ∈ W) : P u ∈ X ∩ O ∧ G (P u) = u := by
    have t := ball_subset_closedBall hu
    have e : f u ∈ X ∩ V := s ▸ mem_image_of_mem f (q t).1
    have m : f u ∈ ball x ε := (q t).2
    rw [hP t]
    have h := (hG (show f u ∈ X ∩ closedBall x ε from ⟨e.1,ball_subset_closedBall m⟩)).trans
      (l _ (q t).1)
    exact ⟨⟨e.1,m,by change G (f u) ∈ W; rwa [h]⟩,h⟩
  refine ⟨W,X ∩ O,isOpen_ball,⟨O,isOpen_ball.inter (isOpen_ball.preimage G.continuous),rfl⟩,
    ⟨ox,mem_ball_self pe,?_⟩,⟨P,G,fun _ hu => (points _ hu).1,
      fun _ hy => hy.2.2,fun _ hu => (points _ hu).2,?_⟩⟩
  · change G x ∈ W
    rw [hG (show x ∈ A from ⟨ox,mem_closedBall_self pe.le⟩)]
    exact mem_ball_self pδ
  · intro y hy
    rw [hP (ball_subset_closedBall (show G y ∈ W from hy.2.2)),hG (inside hy)]
    exact (back _ (a (inside hy))).2
end
section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}
section
open Module
variable {d : ℕ} {A : Set (HSpace n)}

theorem projective_atlas (h : SmoothProj n d A) : HasAtlas A (HChartSpace d) := by
  let : TietzeExtension.{0,0} ℂ := TietzeExtension.of_homeo Complex.equivRealProdCLM.toHomeomorph
  intro x hx
  obtain ⟨D,V,g,f,hol,o,i,e,c,b,_⟩ := h.2.2 x hx
  exact chart (Tube.compact h.1).isClosed hx o i hol.1
    ((Tube.continuous_projective n).comp hol.2.1.continuousOn (fun _ hu => (hol.2.2 _ hu).1))
    c e b

theorem projective (h : SmoothProj n d A) : Local (2*d) A := by
  apply atlas_local _ (projective_atlas h)
  simp [HChartSpace,finrank_pi_fintype,Complex.finrank_real_complex,mul_comm]
end
end
end Route04.PD
end

-- Atlas

noncomputable section
namespace Incidence
open Set
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]

def ProjectionAtlas (A : Set E) (F : Type) [TopologicalSpace F] : Prop :=
  ∃ π : E → F, ∀ x ∈ A, ∃ (D : Set F) (V : Set E) (f : F → E),
    IsOpen V ∧ x ∈ V ∧ IsOpen D ∧ ContinuousOn f D ∧ ContinuousOn π (A ∩ V) ∧
    f '' D = A ∩ V ∧ ∀ y ∈ D, π (f y) = y

end Incidence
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

section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
  {A : Set E} {π : E → F}

def NearInjective (A : Set E) (π : E → F) (x : E) : Prop :=
  ∃ W ∈ 𝓝 x, InjOn π (A ∩ W)

def NearLift (A : Set E) (π : E → F) (x : E) : Prop :=
  ∀ W ∈ 𝓝 x, ∀ᶠ y in 𝓝 (π x), ∃ w ∈ A ∩ W, π w = y

lemma atlas_of_near (hc : ContinuousOn π A) (ho : ∀ x ∈ A, NearLift A π x)
    (hi : ∀ x ∈ A, NearInjective A π x) : ProjectionAtlas A F := by
  refine ⟨π,fun x hx => ?_⟩
  have : Nonempty E := ⟨x⟩
  obtain ⟨W,hW,hw⟩ := hi x hx
  obtain ⟨U,hu,hoU,hxu⟩ := mem_nhds_iff.mp hW
  have hj := hw.mono (inter_subset_inter_right A hu)
  refine ⟨π '' (A ∩ U),U,Function.invFunOn π (A ∩ U),hoU,hxu,?_,?_,
    hc.mono inter_subset_left,hj.invFunOn_image (Subset.refl _),
    fun _ hy => (Function.invFunOn_pos hy).2⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨w,hw',rfl⟩
    exact ho w hw'.1 U (hoU.mem_nhds hw'.2)
  rintro _ ⟨w,hw',rfl⟩
  apply ContinuousAt.continuousWithinAt
  rw [ContinuousAt,hj.leftInvOn_invFunOn hw']
  apply tendsto_def.mpr
  intro V hV
  filter_upwards [ho w hw'.1 _ (inter_mem (hoU.mem_nhds hw'.2) hV)]
  rintro _ ⟨z,⟨hz,hzu,hzv⟩,rfl⟩
  rw [mem_preimage,hj.leftInvOn_invFunOn ⟨hz,hzu⟩]
  exact hzv

end

section
variable {I J : Type} [Fintype I] [Fintype J]
    {V : Set (J → ℂ)} {π : (J → ℂ) → I → ℂ}

omit [Fintype I] [Fintype J] in
lemma coord_inverse (h : Projection V π) (j : J) :
    ∃ D : MvPolynomial I ℂ, D ≠ 0 ∧
      ∀ z ∈ V, eval (π z) D ≠ 0 → ∃ g : (I → ℂ) → ℂ,
        ∀ᶠ w in 𝓝 z, w ∈ V → g (π w) = w j := by
  obtain ⟨_,D,_,_,hd,hf,he⟩ := h.roots (X j)
  refine ⟨D,hd,fun z hz hD => ?_⟩
  obtain ⟨g,hg⟩ := hf.local_root hD ((he _ _).mpr ⟨z,hz,rfl,eval_X _⟩)
  have hc : Continuous (fun w => (π w,w j)) :=
    h.continuous.prodMk (continuous_apply j)
  refine ⟨g,?_⟩
  filter_upwards [(hc.continuousAt (x := z)).tendsto.eventually hg] with w hw hwv
  exact hw ((he _ _).mpr ⟨w,hwv,rfl,eval_X _⟩)

omit [Fintype I] in
lemma regular_projection (h : Projection V π) :
    ∃ D : MvPolynomial I ℂ, D ≠ 0 ∧
      ∀ z ∈ V, eval (π z) D ≠ 0 → NearInjective V π z := by
  choose D hd he using coord_inverse h
  refine ⟨∏ j, D j,Finset.prod_ne_zero_iff.mpr (fun j _ => hd j),fun z hz hn => ?_⟩
  rw [map_prod,Finset.prod_ne_zero_iff] at hn
  choose g hg using fun j => he j z hz (hn _ (Finset.mem_univ _))
  obtain ⟨W,hW,hw⟩ := (eventually_all.mpr hg).exists_mem
  refine ⟨W,hW,?_⟩
  rintro w ⟨hwv,hww⟩ t ⟨htv,htw⟩ hwt
  funext j
  rw [← hw _ hww j hwv,← hw _ htw j htv,hwt]

end

def weight (l : Vec n) (x : HSpace n) (i : Fin (n+1)) : ℂ :=
  ∑ j, star (l j) * x (i,j)

lemma weight_eq (l z : Vec n) :
    weight l (projPt z) = (star (eval z (row l)) / ∑ j, z j * star (z j)) • z := by
  funext i
  rw [weight,Pi.smul_apply,smul_eq_mul,row_eval,star_sum,Finset.sum_div,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [projPt,star_mul']
  ring

def normalizeAt (l : Vec n) (c : ℂ) (x : HSpace n) : Vec n :=
  (c / eval (weight l x) (row l)) • weight l x

lemma normalizeAt_eq {l z : Vec n} (c : ℂ) (hz : z ≠ 0) (hl : eval z (row l) ≠ 0) :
    normalizeAt l c (projPt z) = (c / eval z (row l)) • z := by
  have hd := denom_ne_zero_of_ne_zero hz
  have hn := star_ne_zero.mpr hl
  rw [normalizeAt,weight_eq,scale_eval (row_hom _),pow_one,smul_smul]
  congr 1
  field_simp

lemma normalizeAt_cont {l z : Vec n} (c : ℂ) (hz : z ≠ 0) (hl : eval z (row l) ≠ 0) :
    ContinuousAt (normalizeAt l c) (projPt z) := by
  have hw : Continuous (weight l) := continuous_pi fun i => continuous_finsetSum _
    fun j _ => continuous_const.mul (continuous_apply (i,j))
  have hc : Continuous (fun x => eval (weight l x) (row l)) :=
    (continuous_pol_eval _).comp hw
  have hn : eval (weight l (projPt z)) (row l) ≠ 0 := by
    rw [weight_eq,scale_eval (row_hom _),pow_one]
    exact mul_ne_zero (div_ne_zero (star_ne_zero.mpr hl) (denom_ne_zero_of_ne_zero hz)) hl
  exact (continuousAt_const.div hc.continuousAt hn).smul hw.continuousAt

variable {L : RowsAt n d}

def ratios (L : RowsAt n d) (x : HSpace n) (j : Fin d) :=
  eval (normalizeAt (L 0) 1 x) (row (L j.succ))

lemma ratios_eq {z : Vec n} (hz : z ≠ 0) (hl : linearProj L z 0 ≠ 0) (j : Fin d) :
    ratios L (projPt z) j = linearProj L z j.succ / linearProj L z 0 := by
  rw [ratios,normalizeAt_eq _ hz hl,scale_eval (row_hom _),pow_one,one_div,inv_mul_eq_div]
  rfl

def slice (c : ℂ) (b : HChartSpace d) : Vec d := Fin.cons c (c • b)

lemma slice_cont (c : ℂ) : Continuous (slice (d := d) c) := by
  apply continuous_pi
  intro j
  cases j using Fin.cases with
  | zero => simpa only [slice,Fin.cons_zero] using (continuous_const (X := HChartSpace d) (y := c))
  | succ j =>
    simp only [slice,Fin.cons_succ,Pi.smul_apply,smul_eq_mul]
    exact continuous_const.mul (continuous_apply _)

lemma slice_eq {z : Vec n} (hz : z ≠ 0) (hl : linearProj L z 0 ≠ 0) (c : ℂ) :
    linearProj L (normalizeAt (L 0) c (projPt z)) = slice c (ratios L (projPt z)) := by
  rw [normalizeAt_eq _ hz hl,linearProj_smul]
  funext j
  cases j using Fin.cases with
  | zero =>
    rw [slice,Fin.cons_zero,Pi.smul_apply,smul_eq_mul]
    exact div_mul_cancel₀ _ hl
  | succ j =>
    rw [slice,Fin.cons_succ,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,ratios_eq hz hl]
    change (c / linearProj L z 0) * _ = _
    ring

end Incidence
end

noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set Filter Metric MvPolynomial TeamLoci TeamLoci.Geometry TeamProjective
open scoped Topology Classical
variable {n d p : ℕ} {Y Z : Set (HSpace n)}

theorem irreducible_open {B : Set (HSpace n)} (hy : ProjAlg n Y) (hi : irr Y)
    (hb : ProjAlg n B) (hs : B ⊂ Y) : IsPreconnected (Y \ B) := by
  obtain ⟨x,hx,hxb⟩ := exists_of_ssubset hs
  rw [← reps_image hy] at hx
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨S,_,he⟩ := reps_eqns hb
  rw [he _ hz.1] at hxb
  push Not at hxb
  obtain ⟨q,hq,hne⟩ := hxb
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hz.1
  let U := principalPatch (vanishingIdeal ℂ (reps Y)) (X j * q)
  have hn : ∃ w ∈ zeroLocus ℂ (vanishingIdeal ℂ (reps Y)), eval w (X j * q) ≠ 0 :=
    ⟨z,mem_cone hz,by rw [map_mul,eval_X]; exact mul_ne_zero hj hne⟩
  obtain ⟨hc,hd⟩ := principal_connected hi hn
  have hu (w) (hw : w ∈ U) : w ≠ 0 ∧ eval w q ≠ 0 := by
    have ht := hw.2
    rw [map_mul,eval_X] at ht
    exact ⟨fun hw' => left_ne_zero_of_mul ht (congrFun hw' j),right_ne_zero_of_mul ht⟩
  apply (hc.image projPt (continuousOn_projPt.mono fun w hw => (hu w hw).1)).subset_closure
  · rintro _ ⟨w,hw,rfl⟩
    have hw' := hu w hw
    exact ⟨(of_reps hy hw.1 hw'.1).2,fun hwb => hw'.2 ((he w hw'.1).mp hwb _ hq)⟩
  rintro x ⟨hx,_⟩
  rw [← reps_image hy] at hx
  obtain ⟨w,hw,rfl⟩ := hx
  have hct := continuousOn_projPt.continuousAt
    ((isOpen_ne_fun continuous_id continuous_const).mem_nhds hw.1)
  exact hct.continuousWithinAt.mem_closure_image (hd (mem_cone hw))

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
open OMA.S_wp_hodge_conjecture Set Filter Metric MvPolynomial TeamLoci TeamLoci.Geometry TeamProjective
open scoped Topology Classical
variable {n d p : ℕ} {Y Z : Set (HSpace n)}

def active (Y : Set (HSpace n)) (L : RowsAt n d) (D : Pol d) :=
  projPt '' {z ∈ reps Y | linearProj L z 0 ≠ 0 ∧ eval (linearProj L z) D ≠ 0}

variable {D : Pol d} {L : RowsAt n d}

lemma active_sub : active Y L D ⊆ Y := by
  rintro _ ⟨_,⟨hz,_⟩,rfl⟩
  exact hz.2

lemma active_alg (hy : ProjAlg n Y) (h : Projection (repCone Y) (linearProj L)) :
    ProjAlg n (Y \ active Y L D) := by
  obtain ⟨q,hq⟩ := h.pull (X 0 * D)
  have he : Y \ active Y L D = projectiveCut Y q := by
    ext x
    refine and_congr_right fun hx => ⟨?_,?_⟩
    · intro hn z hz hz' t
      rw [hq,map_mul,eval_X]
      by_cases ht : t = 0
      · rw [ht,zero_smul,linearProj_zero,Pi.zero_apply,zero_mul]
      by_contra hh
      exact hn ⟨t • z,⟨reps_smul (show z ∈ reps Y from ⟨hz,hz'.symm ▸ hx⟩) ht,
        left_ne_zero_of_mul hh,right_ne_zero_of_mul hh⟩,(projPt_smul ht z).trans hz'⟩
    rintro hh ⟨z,⟨hz,hl,hd⟩,rfl⟩
    have h' := hh _ hz.1 rfl 1
    rw [one_smul,hq,map_mul,eval_X] at h'
    exact mul_ne_zero hl hd h'
  rw [he]
  exact projectiveCut_alg hy q

lemma active_nonempty (h : Avoids Y L) (hy : ProjAlg n Y) (hi : irr Y)
    (hm : Minimal Y d) (hd : D ≠ 0) : (active Y L D).Nonempty := by
  obtain ⟨v,hv⟩ : ∃ v, eval v (X 0 * D) ≠ 0 := by
    by_contra! he
    exact mul_ne_zero (X_ne_zero _) hd (MvPolynomial.funext fun v => by rw [he v,map_zero])
  rw [map_mul,eval_X] at hv
  obtain ⟨z,hz,rfl⟩ := minimal_hits h hy (reps_ne hi) hm v
    (fun e => left_ne_zero_of_mul hv (congrFun e 0))
  exact ⟨_,z,⟨hz,left_ne_zero_of_mul hv,right_ne_zero_of_mul hv⟩,rfl⟩

lemma active_continuous : ContinuousOn (ratios L) (active Y L D) := by
  apply continuousOn_pi.mpr
  rintro j _ ⟨z,⟨hz,hl,_⟩,rfl⟩
  exact ((continuous_pol_eval (row (L j.succ))).continuousAt.comp
    (normalizeAt_cont 1 hz.1 hl)).continuousWithinAt

lemma active_normalized {c : ℂ} (hc : c ≠ 0)
    {x : HSpace n} (hx : x ∈ active Y L D) :
    normalizeAt (L 0) c x ∈ repCone Y ∧
    projPt (normalizeAt (L 0) c x) = x ∧
    linearProj L (normalizeAt (L 0) c x) = slice c (ratios L x) := by
  obtain ⟨z,⟨hz,hl,_⟩,rfl⟩ := hx
  refine ⟨?_,?_,slice_eq hz.1 hl c⟩
  · rw [normalizeAt_eq _ hz.1 hl]
    exact mem_cone (reps_smul hz (div_ne_zero hc hl))
  erw [normalizeAt_eq _ hz.1 hl,projPt_smul (div_ne_zero hc hl)]

lemma active_injective (hr : ∀ z ∈ repCone Y,
    eval (linearProj L z) D ≠ 0 → NearInjective (repCone Y) (linearProj L) z)
    (x : HSpace n) (hx : x ∈ active Y L D) : NearInjective (active Y L D) (ratios L) x := by
  obtain ⟨z,⟨hz,hl,hd⟩,rfl⟩ := hx
  let c := linearProj L z 0
  obtain ⟨W,hW,hw⟩ := hr z (mem_cone hz) hd
  have ht := (normalizeAt_cont c hz.1 hl).tendsto
  have hnorm : normalizeAt (L 0) c (projPt z) = z := by
    erw [normalizeAt_eq c hz.1 hl,div_self hl,one_smul]
  rw [hnorm] at ht
  refine ⟨normalizeAt (L 0) c ⁻¹' W,ht hW,?_⟩
  rintro x ⟨hx,hxw⟩ y ⟨hy,hyw⟩ e
  obtain ⟨hx',hxe,hxe'⟩ := active_normalized hl hx
  obtain ⟨hy',hye,hye'⟩ := active_normalized hl hy
  have he := hw ⟨hx',hxw⟩ ⟨hy',hyw⟩ (hxe'.trans ((congrArg (slice c) e).trans hye'.symm))
  exact hxe.symm.trans ((congrArg projPt he).trans hye)

lemma slice_ratios {c : ℂ} (hc : c ≠ 0) {z : Vec n}
    (hz : z ≠ 0) {b : HChartSpace d} (he : linearProj L z = slice c b) :
    ratios L (projPt z) = b := by
  have hl : linearProj L z 0 = c := by rw [he,slice,Fin.cons_zero]
  funext j
  rw [ratios_eq hz (hl.symm ▸ hc),he,slice,Fin.cons_zero,Fin.cons_succ,Pi.smul_apply,smul_eq_mul,
    mul_div_cancel_left₀ _ hc]

lemma active_lifts (hy : ProjAlg n Y) (h : Projection (repCone Y) (linearProj L))
    (x : HSpace n) (hx : x ∈ active Y L D) : NearLift (active Y L D) (ratios L) x := by
  obtain ⟨z,⟨hz,hl,hd⟩,rfl⟩ := hx
  let c := linearProj L z 0
  intro W hW
  have hn : ∀ᶠ w in 𝓝 z, w ≠ 0 := (isOpen_ne_fun continuous_id continuous_const).mem_nhds hz.1
  have hp : ContinuousAt projPt z := continuousOn_projPt.continuousAt hn
  have hh : ∀ᶠ w in 𝓝 z, w ∈ repCone Y → w ∈ reps Y ∧ projPt w ∈ W := by
    filter_upwards [hn,hp.tendsto hW] with w hw hww hwv
    exact ⟨of_reps hy hwv hw,hww⟩
  have ht := h.lift_near (mem_cone hz) hh
  have hc := ((slice_cont c).continuousAt (x := ratios L (projPt z))).tendsto
  erw [← slice_eq hz.1 hl,normalizeAt_eq c hz.1 hl,div_self hl,one_smul] at hc
  have hd' := (continuous_pol_eval D).continuousAt.eventually_ne hd
  filter_upwards [hc.eventually (ht.and hd')] with b hb
  obtain ⟨⟨w,_,hew,hw,hww⟩,hdb⟩ := hb
  refine ⟨projPt w,⟨⟨w,⟨hw,?_,?_⟩,rfl⟩,hww⟩,slice_ratios hl hw.1 hew⟩
  · rw [hew,slice,Fin.cons_zero]
    exact hl
  rw [hew]
  exact hdb

theorem projective_charts (hy : ProjAlg n Y) (hi : irr Y) (hm : Minimal Y d)
    (hs : SmallSupport n d Y) :
    ∃ B ⊂ Y, ProjAlg n B ∧ Smaller n d B ∧ IsPreconnected (Y \ B) ∧
      ProjectionAtlas (Y \ B) (HChartSpace d) := by
  obtain ⟨L,hL⟩ := (small_iff.mp hs).2
  obtain ⟨hp,_⟩ := cone_projection hL hy hi hm
  obtain ⟨D,hd,hr⟩ := regular_projection hp
  let B := Y \ active Y L D
  have hb : ProjAlg n B := active_alg hy hp
  have hby : B ⊂ Y := by
    obtain ⟨x,hx⟩ := active_nonempty hL hy hi hm hd
    exact ⟨sdiff_subset,fun h => (h (active_sub hx)).2 hx⟩
  refine ⟨B,hby,hb,strict_smaller hL hy hi hm hb hby,irreducible_open hy hi hb hby,?_⟩
  have he : Y \ B = active Y L D := by
    ext x
    exact ⟨fun h => of_not_not fun e => h.2 ⟨h.1,e⟩,fun h => ⟨active_sub h,fun hh => hh.2 h⟩⟩
  rw [he]
  exact atlas_of_near active_continuous (active_lifts hy hp) (active_injective hr)

end Incidence
end

-- Components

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

-- Peel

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

noncomputable section
namespace GC
open Set Filter
open scoped Classical Topology
abbrev N (r : ℕ) := Fin (r+1)
abbrev L (r : ℕ) := N r → ℂ
abbrev E (r : ℕ) := L r →L[ℂ] L r
def D (r : ℕ) :=
  let e := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : N r => ℂ)).symm
  e.arrowCongr e
def Gr (r : ℕ) := {p : E r | p*p=p ∧ star (D r p)=D r p}
variable {r : ℕ}
abbrev Neg (s : Finset (N r)) := {ab : N r × N r // ab.1 ∉ s ∧ ab.2 ∈ s ∧ ab.1 < ab.2}
abbrev Pos (s : Finset (N r)) := {ab : N r × N r // ab.1 ∉ s ∧ ab.2 ∈ s ∧ ab.2 < ab.1}
abbrev Coord (s : Finset (N r)) := (Neg s → ℂ) × (Pos s → ℂ)
abbrev Col (s : Finset (N r)) := ↥s → ℂ
def weight (s : Finset (N r)) : ℕ := ∑ a ∈ s, a.val

def rows (g : E r) (s : Finset (N r)) : L r →L[ℂ] Col s :=
  ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj i.val).comp g

def minor (g : E r) (s : Finset (N r)) (p : E r) :
    LinearMap.range p.toLinearMap →ₗ[ℂ] Col s :=
  (rows g s).toLinearMap.comp (LinearMap.range p.toLinearMap).subtype

def chart (g : E r) (s : Finset (N r)) :=
  {p : E r | p ∈ Gr r ∧ Function.Bijective (minor g s p)}

def basisLift (g : E r) (s : Finset (N r)) (p : E r) : Col s →L[ℂ] L r :=
  if h : Function.Bijective (minor g s p) then
    ((LinearMap.range p.toLinearMap).subtype.comp
      (LinearEquiv.ofBijective (minor g s p) h).symm.toLinearMap).toContinuousLinearMap
  else 0

def entries (s : Finset (N r)) (B : Col s →L[ℂ] L r) : Coord s :=
  (fun a => B (Pi.single ⟨a.val.2,a.property.2.1⟩ 1) a.val.1,
   fun a => B (Pi.single ⟨a.val.2,a.property.2.1⟩ 1) a.val.1)

def coord (g : E r) (s : Finset (N r)) (p : E r) : Coord s :=
  entries s (g.comp (basisLift g s p))

def mat (s : Finset (N r)) (x : Coord s) (a : N r) (b : ↥s) : ℂ :=
  if ha : a ∈ s then (if a = b.val then 1 else 0)
  else if h : a < b.val then x.1 ⟨(a,b.val),ha,b.property,h⟩
  else x.2 ⟨(a,b.val),ha,b.property,lt_of_le_of_ne (not_lt.mp h)
    (fun (e : b.val = a) => ha (e ▸ b.property))⟩

def columns (s : Finset (N r)) (x : Coord s) : Col s →L[ℂ] L r :=
  ContinuousLinearMap.pi fun a => ∑ b : ↥s, mat s x a b • ContinuousLinearMap.proj b

def oblique (g : E r) (s : Finset (N r)) (x : Coord s) : E r :=
  (Ring.inverse g).comp ((columns s x).comp (rows g s))

def adj (p : E r) := (D r).symm (star (D r p))

def ortho (p : E r) : E r := p * Ring.inverse (p + adj p - 1)

def graph (g : E r) (s : Finset (N r)) (x : Coord s) : E r :=
  ortho (oblique g s x)

end GC
end

noncomputable section
namespace GC
open Set Filter Module
open scoped Classical Topology
variable {r : ℕ} {s t : Finset (N r)} {g g' p : E r}

lemma rows_apply (u : L r) (i : ↥s) : rows g s u i = g u i.val := rfl
lemma minor_apply (u : LinearMap.range p.toLinearMap) (i : ↥s) :
    minor g s p u i = g u.val i.val := rfl

lemma rows_basisLift (hp : p ∈ chart g s) (u : Col s) :
    rows g s (basisLift g s p u) = u := by
  rw [basisLift,dif_pos hp.2]
  exact (LinearEquiv.ofBijective (minor g s p) hp.2).apply_symm_apply u

lemma basisLift_mem (hp : p ∈ chart g s) (u : Col s) :
    basisLift g s p u ∈ LinearMap.range p.toLinearMap := by
  rw [basisLift,dif_pos hp.2]
  exact ((LinearEquiv.ofBijective (minor g s p) hp.2).symm u).property

lemma basisLift_rows (hp : p ∈ chart g s) {v : L r} (hv : v ∈ LinearMap.range p.toLinearMap) :
    basisLift g s p (rows g s v) = v :=
  congrArg Subtype.val (hp.2.1
    (a₁ := ⟨_,basisLift_mem hp (rows g s v)⟩) (a₂ := ⟨v,hv⟩) (rows_basisLift hp _))

lemma basisLift_unique (hp : p ∈ chart g s) {v : L r} (hv : v ∈ LinearMap.range p.toLinearMap)
    {u : Col s} (he : rows g s v = u) : basisLift g s p u = v := by
  rw [← he]
  exact basisLift_rows hp hv

lemma basisLift_congr (h : minor g s p = minor g' s p) : basisLift g s p = basisLift g' s p := by
  unfold basisLift
  rw [h]

lemma rank_chart (hp : p ∈ chart g s) :
    finrank ℂ (LinearMap.range p.toLinearMap) = s.card := by
  rw [(LinearEquiv.ofBijective (minor g s p) hp.2).finrank_eq,finrank_pi,Fintype.card_coe]

lemma card_chart (hp : p ∈ chart g s) (hq : p ∈ chart g' t) : s.card = t.card :=
  (rank_chart hp).symm.trans (rank_chart hq)

lemma minor_criterion (h : finrank ℂ (LinearMap.range p.toLinearMap) = s.card) (g : E r) :
    Function.Injective (minor g s p) ↔ Function.Surjective (minor g s p) := by
  apply LinearMap.injective_iff_surjective_of_finrank_eq_finrank
  rw [finrank_pi,Fintype.card_coe,h]

lemma range_fixed (hp : p ∈ Gr r) (u : L r) :
    u ∈ LinearMap.range p.toLinearMap ↔ p u = u := by
  refine ⟨?_,fun e => ⟨u,e⟩⟩
  rintro ⟨v,rfl⟩
  exact DFunLike.congr_fun hp.1 v

lemma inverse_apply (hg : IsUnit g) (v : L r) : Ring.inverse g (g v) = v :=
  DFunLike.congr_fun (Ring.inverse_mul_cancel g hg) v

lemma apply_inverse (hg : IsUnit g) (v : L r) : g (Ring.inverse g v) = v :=
  DFunLike.congr_fun (Ring.mul_inverse_cancel g hg) v

end GC
end

noncomputable section
namespace GC
open Set Filter Module
open scoped Classical Topology
variable {r : ℕ} {s : Finset (N r)} {g p q S : E r}

lemma rank_le_of_unit (hp : p ∈ Gr r) (hu : IsUnit (1+q-p)) :
    finrank ℂ (LinearMap.range p.toLinearMap) ≤ finrank ℂ (LinearMap.range q.toLinearMap) := by
  let A := q.toLinearMap.restrict (p := LinearMap.range p.toLinearMap)
    (q := LinearMap.range q.toLinearMap) fun u _ => ⟨u,rfl⟩
  apply LinearMap.finrank_le_finrank_of_injective (f := A)
  intro u v h
  apply Subtype.ext
  apply (ContinuousLinearMap.isUnit_iff_bijective.mp hu).1
  have e : q u.val = q v.val := congrArg Subtype.val h
  change u.val + q u.val - p u.val = v.val + q v.val - p v.val
  rw [(range_fixed hp _).mp u.property,(range_fixed hp _).mp v.property,
    add_sub_cancel_left,add_sub_cancel_left,e]

lemma rank_near (hp : p ∈ Gr r) :
    ∀ᶠ q in 𝓝 p, q ∈ Gr r →
    finrank ℂ (LinearMap.range q.toLinearMap) = finrank ℂ (LinearMap.range p.toLinearMap) := by
  have h (f : E r → E r) (hf : Continuous f) (he : f p = 1) :
      ∀ᶠ q in 𝓝 p, IsUnit (f q) :=
    hf.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds (show IsUnit (f p) by rw [he]; exact isUnit_one))
  filter_upwards [h (fun q => 1+p-q) (by fun_prop) (add_sub_cancel_right _ _),
    h (fun q => 1+q-p) (by fun_prop) (add_sub_cancel_right _ _)] with q hq hq' he
  exact le_antisymm (rank_le_of_unit he hq) (rank_le_of_unit hp hq')

def stepMat (g : E r) (s : Finset (N r)) (S : E r) (B : Col s →L[ℂ] L r) :=
  (rows g s).comp (S.comp B)

lemma stepMat_eq (hp : p ∈ chart g s) (hS : S*p = p) :
    stepMat g s S (basisLift g s p) = 1 := by
  apply ContinuousLinearMap.ext
  intro u
  change rows g s (S (basisLift g s p u)) = u
  have h : S (basisLift g s p u) = basisLift g s p u := by
    obtain ⟨v,hv⟩ := basisLift_mem hp u
    rw [← hv]
    exact DFunLike.congr_fun hS v
  rw [h,rows_basisLift hp]

lemma chart_of_frame (hp : p ∈ Gr r) (hr : finrank ℂ (LinearMap.range p.toLinearMap) = s.card)
    {B : Col s →L[ℂ] L r} (hu : IsUnit (stepMat g s p B)) : p ∈ chart g s := by
  have h : Function.Surjective (minor g s p) := by
    intro u
    obtain ⟨v,hv⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp hu).2 u
    exact ⟨⟨p (B v),B v,rfl⟩,hv⟩
  exact ⟨hp,(minor_criterion hr g).mpr h,h⟩

lemma chart_nhds (hp : p ∈ chart g s) : chart g s ∈ 𝓝[Gr r] p := by
  have hc : Continuous (fun q => stepMat g s q (basisLift g s p)) := by
    unfold stepMat
    fun_prop
  have he : IsUnit (stepMat g s p (basisLift g s p)) := by
    rw [stepMat_eq hp hp.1.1]
    exact isUnit_one
  have hu : ∀ᶠ q in 𝓝 p, IsUnit (stepMat g s q (basisLift g s p)) :=
    hc.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds he)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hu,
    mem_nhdsWithin_of_mem_nhds (rank_near hp.1)] with q hq h h'
  exact chart_of_frame hq ((h' hq).trans (rank_chart hp)) h

lemma chart_open (g : E r) (s : Finset (N r)) :
    ∃ U : Set (E r), IsOpen U ∧ chart g s = Gr r ∩ U := by
  let U := interior ((Gr r)ᶜ ∪ chart g s)
  refine ⟨U,isOpen_interior,Subset.antisymm ?_ ?_⟩
  · intro x hx
    have hh := chart_nhds hx
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hh
    obtain ⟨V,hV,h⟩ := hh
    refine ⟨hx.1,mem_interior_iff_mem_nhds.mpr (mem_of_superset hV ?_)⟩
    exact fun y hy => or_iff_not_imp_left.mpr fun h' => h ⟨hy,not_not.mp h'⟩
  exact fun y hy => (interior_subset hy.2).resolve_left (not_not.mpr hy.1)

end GC
end

noncomputable section
namespace GC
open Set Filter Module OMA.S_wp_hodge_conjecture
open scoped Classical Topology
variable {r : ℕ} {s : Finset (N r)} {g p q S : E r}

lemma basisLift_via (hp : p ∈ chart g s) (hS : p*S = S)
    {B : Col s →L[ℂ] L r} (hu : IsUnit (stepMat g s S B)) :
    basisLift g s p = (S.comp B).comp (Ring.inverse (stepMat g s S B)) := by
  apply ContinuousLinearMap.ext
  intro u
  apply basisLift_unique hp
  · exact (range_fixed hp.1 _).mpr (DFunLike.congr_fun hS _)
  exact DFunLike.congr_fun (Ring.mul_inverse_cancel _ hu) u

lemma diff_entries (s : Finset (N r)) : Differentiable ℂ (entries s) := by
  intro B
  apply DifferentiableAt.prodMk
  all_goals
    apply differentiableAt_pi.mpr
    intro i
    exact (differentiableAt_pi.mp (differentiableAt_id.clm_apply
      (differentiableAt_const (Pi.single ⟨i.val.2,i.property.2.1⟩ 1 : Col s)))) i.val.1

def alt (g : E r) (s : Finset (N r)) (B : Col s →L[ℂ] L r) (S : E r) :=
  entries s (g.comp ((S.comp B).comp (Ring.inverse (stepMat g s S B))))

lemma diff_alt {B : Col s →L[ℂ] L r} (hu : IsUnit (stepMat g s S B)) :
    DifferentiableAt ℂ (alt g s B) S := by
  have hb : DifferentiableAt ℂ (fun T : E r => T.comp B) S :=
    differentiableAt_id.clm_comp (differentiableAt_const B)
  have hd : DifferentiableAt ℂ (fun T => stepMat g s T B) S :=
    (differentiableAt_const _).clm_comp hb
  exact (diff_entries s _).comp S ((differentiableAt_const g).clm_comp
    (hb.clm_comp (hd.inverse hu)))

lemma coord_via (hp : p ∈ chart g s) (hS : p*S = S)
    {B : Col s →L[ℂ] L r} (hu : IsUnit (stepMat g s S B)) :
    coord g s p = alt g s B S := by
  rw [coord,basisLift_via hp hS hu]
  rfl

lemma stepMat_near (hp : p ∈ chart g s) (hS : S*p = p) :
    ∀ᶠ T in 𝓝 S, IsUnit (stepMat g s T (basisLift g s p)) := by
  have hc : Continuous (fun T => stepMat g s T (basisLift g s p)) := by
    unfold stepMat
    fun_prop
  have he : IsUnit (stepMat g s S (basisLift g s p)) := by
    rw [stepMat_eq hp hS]
    exact isUnit_one
  exact hc.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds he)

lemma continuousOn_coord (g : E r) (s : Finset (N r)) :
    ContinuousOn (coord g s) (chart g s) := by
  intro p hp
  have hu := stepMat_near hp hp.1.1
  apply (diff_alt hu.self_of_nhds).continuousAt.continuousWithinAt.congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hu] with q hq hu'
    exact coord_via hq hq.1.1 hu'
  exact coord_via hp hp.1.1 hu.self_of_nhds

lemma differentiableAt_coord {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {F S : Z → E r} {x : Z} (hp : F x ∈ chart g s) (hf : ContinuousAt F x)
    (hS : DifferentiableAt ℂ S x)
    (h : ∀ᶠ y in 𝓝 x, F y ∈ Gr r ∧ F y*S y = S y ∧ S y*F y = F y) :
    DifferentiableAt ℂ (fun y => coord g s (F y)) x := by
  have hu := stepMat_near hp h.self_of_nhds.2.2
  obtain ⟨U,hU,e⟩ := chart_open g s
  have hU' := hf.preimage_mem_nhds (hU.mem_nhds (show F x ∈ U from (e.subset hp).2))
  apply ((diff_alt hu.self_of_nhds).comp x hS).congr_of_eventuallyEq
  filter_upwards [h,hU',hS.continuousAt.eventually hu] with y hy hy' hu'
  exact coord_via (e.symm.subset ⟨hy.1,hy'⟩) hy.2.1 hu'

end GC
end

noncomputable section
namespace GC
open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology Classical
variable {n r i : ℕ} {s : Finset (N r)} {g p : E r}
abbrev Directions (s : Finset (N r)) (i : ℕ) := (Neg s → ℂ) × (Fin (i+1) → ℂ)
abbrev Tests (n i : ℕ) := Fin (i+1) → L n
abbrev Param (r n i : ℕ) := E r × Tests n i

def shear (g : E r) (s : Finset (N r)) (u : Neg s → ℂ) : E r :=
  g + ∑ a : Neg s, u a • ((ContinuousLinearMap.single ℂ (fun _ : N r => ℂ) a.val.1).comp
    ((ContinuousLinearMap.proj a.val.2).comp g))

lemma shear_continuous (g : E r) (s : Finset (N r)) : Continuous (shear g s) := by
  unfold shear
  fun_prop

lemma shear_val (u : Neg s → ℂ) (v : L r) (k : N r) :
    shear g s u v k = g v k + ∑ a : Neg s, if k = a.val.1 then u a * g v a.val.2 else 0 := by
  rw [shear,add_apply,sum_apply,Pi.add_apply,Finset.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  simp [Pi.single_apply]

lemma shear_minor (u : Neg s → ℂ) :
    minor (shear g s u) s p = minor g s p := by
  apply LinearMap.ext
  intro v
  funext k
  rw [minor_apply,minor_apply,shear_val]
  have ne (a : Neg s) : k.val ≠ a.val.1 := fun e => a.property.1 (e ▸ k.property)
  simp [ne]

lemma shear_chart (u : Neg s → ℂ) : p ∈ chart (shear g s u) s ↔ p ∈ chart g s := by
  simp only [chart, mem_ofPred_eq, shear_minor]

lemma shear_coord (u : Neg s → ℂ) (hp : p ∈ chart g s) :
    (coord (shear g s u) s p).1 = (coord g s p).1 + u := by
  unfold coord
  rw [basisLift_congr (shear_minor u)]
  funext a
  let j : ↥s := ⟨a.val.2,a.property.2.1⟩
  let v := basisLift g s p (Pi.single j 1)
  change shear g s u v a.val.1 = g v a.val.1 + u a
  rw [shear_val]
  congr 1
  have ev (b : Neg s) : g v b.val.2 = if b.val.2 = a.val.2 then 1 else 0 := by
    have H := congrFun (rows_basisLift hp (Pi.single j 1)) ⟨b.val.2,b.property.2.1⟩
    simpa [j, Pi.single_apply, Subtype.ext_iff,rows_apply] using H
  rw [Finset.sum_eq_single a]
  · simp [ev]
  · intro b _ hba
    by_cases e : a.val.1 = b.val.1
    · have ne : b.val.2 ≠ a.val.2 := fun h => hba (Subtype.ext (Prod.ext e.symm h))
      simp [ev,ne]
    simp [e]
  · simp

def readout (W : Tests n i) (z : L n) (l : Fin (i+1)) := ∑ m, W l m * z m

def vary (P : Param r n i) (s : Finset (N r)) (k : N n) (a : Directions s i) :
    Param r n i := (shear P.1 s a.1,fun l m => P.2 l m + if k=m then a.2 l else 0)

lemma vary_zero (P : Param r n i) (s : Finset (N r)) (k : N n) : vary P s k 0 = P := by
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    intro v
    funext k
    change shear P.1 s 0 v k = _
    rw [shear_val]
    simp
  · funext l m
    simp [vary]

lemma vary_continuous (P : Param r n i) (s : Finset (N r)) (k : N n) :
    Continuous (vary P s k) := by
  refine ((shear_continuous _ _).comp continuous_fst).prodMk ?_
  refine continuous_pi fun l => continuous_pi fun m => ?_
  by_cases e : k = m <;> simp only [e,↓reduceIte] <;> fun_prop

lemma read_vary (P : Param r n i) (s : Finset (N r)) (k : N n) (a : Directions s i)
    {z : L n} (hz : z k = 1) : readout (vary P s k a).2 z = readout P.2 z + a.2 := by
  funext l
  simp [readout,vary,add_mul,Finset.sum_add_distrib,ite_mul,hz]

def representative (x : HSpace n) (k : N n) : L n := fun l => x (l,k) / x (k,k)

lemma representative_eq {z : L n} {k : N n} (hk : z k ≠ 0) :
    representative (projPt z) k = (z k)⁻¹ • z := by
  have hz : z ≠ 0 := fun h => hk (by rw [h];rfl)
  have h := R03Orbit.normSum_ne_zero' hz
  have hc := star_ne_zero.mpr hk
  funext t
  simp only [representative,projPt, Pi.smul_apply,smul_eq_mul]
  field_simp

lemma diag_ne {z : L n} {k : N n} (hk : z k ≠ 0) : projPt z (k,k) ≠ 0 :=
  div_ne_zero (mul_ne_zero hk (star_ne_zero.mpr hk))
    (R03Orbit.normSum_ne_zero' (show z ≠ 0 from fun h => hk (by rw [h];rfl)))

lemma of_diag_ne {z : L n} {k : N n} (h : projPt z (k,k) ≠ 0) : z k ≠ 0 := by
  intro e
  simp [projPt,e] at h

def locus (X : Set (HSpace n)) (F : C(HSpace n,E r)) (s : Finset (N r))
    (k : N n) (P : Param r n i) :=
  {x | x ∈ X ∧ x (k,k) ≠ 0 ∧ F x ∈ chart P.1 s}

def values (F : C(HSpace n,E r)) (s : Finset (N r))
    (k : N n) (P : Param r n i) (x : HSpace n) : Directions s i :=
  (-(coord P.1 s (F x)).1, -readout P.2 (representative x k))

end GC
end

noncomputable section
namespace GC
open Set Filter OMA.S_wp_hodge_conjecture
open scoped Classical Topology
variable {r n d : ℕ} {s : Finset (N r)} {g : E r} {X : Set (HSpace n)}
    {F : C(HSpace n,E r)} {U : Set (HChartSpace d)} {f : HChartSpace d → L n}

theorem hol_coord (hF : ∀ x ∈ X, F x ∈ Gr r)
    (h : ∀ U f, HolLiftInto X (d:=d) U f → ∀ a∈U,
      ∃ W, IsOpen W ∧ a∈W ∧ W ⊆ U ∧ ∃ S : HChartSpace d → E r,
      DifferentiableOn ℂ S W ∧ ∀ z∈W,
        let p := F (projPt (f z))
        p * S z=S z ∧ S z * p=p)
    (hh : HolLiftInto X U f) {a : HChartSpace d} (ha : a ∈ U)
    (hp : F (projPt (f a)) ∈ chart g s) :
    DifferentiableAt ℂ (fun b => coord g s (F (projPt (f b)))) a := by
  obtain ⟨W,ho,hw,hs,S,hS,he⟩ := h U f hh a ha
  have hc := (TeamProjective.continuousOn_projPt.comp hh.2.1.continuousOn
    (fun _ hu => (hh.2.2 _ hu).1)).continuousAt (hh.1.mem_nhds ha)
  apply differentiableAt_coord (F := fun b => F (projPt (f b))) hp
    (F.continuous.continuousAt.comp hc) (hS.differentiableAt (ho.mem_nhds hw))
  filter_upwards [ho.mem_nhds hw] with b hb
  exact ⟨hF _ (hh.2.2 _ (hs hb)).2,he b hb⟩

end GC
end

noncomputable section
namespace GC
open OMA.S_wp_hodge_conjecture Set Filter Metric Module
open scoped Classical Topology NNReal ENNReal

lemma hol_lipschitz {E A : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup A] [NormedSpace ℂ A] {x : E} {f : E → A}
    (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) :
    ∃ C : ℝ≥0, ∃ t ∈ 𝓝 x, LipschitzOnWith C f t := by
  have hm := hd.self_of_nhds.continuousAt.preimage_mem_nhds (ball_mem_nhds (f x) zero_lt_one)
  obtain ⟨R,hR,hr⟩ := nhds_basis_ball.mem_iff.mp (inter_mem hd hm)
  refine ⟨⟨2 / (R/2),by positivity⟩,ball x (R/4),ball_mem_nhds _ (by positivity),
    LipschitzOnWith.of_dist_le_mul ?_⟩
  intro y hy z hz
  have hs : ball z (R/2) ⊆ ball x R := ball_subset_ball' (by linarith [mem_ball.mp hz])
  have hz' : dist (f z) (f x) < 1 :=
    mem_ball.mp (hr (ball_subset_ball (by linarith : R/4 ≤ R) hz)).2
  apply Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (R₁ := R/2) (R₂ := 2) (fun w hw => (show DifferentiableAt ℂ f w from
      (hr (hs hw)).1).differentiableWithinAt)
  · intro w hw
    have hw' : dist (f w) (f x) < 1 := mem_ball.mp (hr (hs hw)).2
    exact mem_closedBall.mpr ((dist_triangle_right _ _ (f x)).trans (by linarith))
  exact mem_ball.mpr ((dist_triangle_right _ _ x).trans_lt (by
    linarith [mem_ball.mp hy,mem_ball.mp hz]))

variable {n d : ℕ} {X U : Set (HSpace n)} {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {f : HSpace n → A}

lemma chart_image_dim {V : Set (HChartSpace d)} {W : Set (HSpace n)}
    {g : HChartSpace d → Fin (n+1) → ℂ} (hu : U ⊆ X)
    (he : (fun y => projPt (g y)) '' V = X ∩ W)
    (hd : ∀ a ∈ V, projPt (g a) ∈ U →
      ∀ᶠ z in 𝓝 a, DifferentiableAt ℂ (fun y => f (projPt (g y))) z) :
    dimH (f '' (U ∩ W)) ≤ finrank ℝ (HChartSpace d) := by
  let S := V ∩ (fun y => projPt (g y)) ⁻¹' U
  have hs : f '' (U ∩ W) ⊆ (fun y => f (projPt (g y))) '' S := by
    rintro _ ⟨x,⟨hx,hw⟩,rfl⟩
    obtain ⟨y,hy,rfl⟩ := (show x ∈ (fun y => projPt (g y)) '' V by rw [he]; exact ⟨hu hx,hw⟩)
    exact ⟨y,⟨hy,hx⟩,rfl⟩
  apply (dimH_mono hs).trans
  refine le_trans (dimH_image_le_of_locally_lipschitzOn ?_) ?_
  · intro y hy
    obtain ⟨C,t,ht,hL⟩ := hol_lipschitz (hd y hy.1 hy.2)
    exact ⟨C,t,mem_nhdsWithin_of_mem_nhds ht,hL⟩
  exact (dimH_mono (subset_univ S)).trans_eq (Real.dimH_univ_eq_finrank _)

lemma projective_image_dim (hx : SmoothProj n d X) (hu : U ⊆ X)
    (hd : ∀ (V : Set (HChartSpace d)) (g : HChartSpace d → Fin (n+1) → ℂ),
      HolLiftInto X V g → ∀ a ∈ V, projPt (g a) ∈ U →
        ∀ᶠ z in 𝓝 a, DifferentiableAt ℂ (fun y => f (projPt (g y))) z) :
    dimH (f '' U) ≤ finrank ℝ (HChartSpace d) := by
  have hm (x : X) : ∃ W, IsOpen W ∧ x.val ∈ W ∧
      dimH (f '' (U ∩ W)) ≤ finrank ℝ (HChartSpace d) := by
    obtain ⟨V,W,g,_,hg,ho,hw,he,_⟩ := hx.2.2 _ x.property
    exact ⟨W,ho,hw,chart_image_dim hu he (hd V g hg)⟩
  choose W ho hw hW using hm
  obtain ⟨s,hs⟩ := (TeamProjective.isCompact_of_projAlg hx.1).elim_finite_subcover W ho
    (fun x h => mem_iUnion.mpr ⟨⟨x,h⟩,hw _⟩)
  have sub : f '' U ⊆ ⋃ x ∈ (s : Set X), f '' (U ∩ W x) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp (hs (hu hx))
    exact mem_iUnion₂.mpr ⟨i,hi,x,⟨hx,he⟩,rfl⟩
  apply (dimH_mono sub).trans
  rw [dimH_bUnion s.countable_toSet]
  exact iSup₂_le (fun x _ => hW x)

theorem thin (hx : SmoothProj n d X) [FiniteDimensional ℂ A]
    (hlt : d < finrank ℂ A) (hu : U ⊆ X)
    (hd : ∀ (V : Set (HChartSpace d)) (g : HChartSpace d → Fin (n+1) → ℂ),
      HolLiftInto X V g → ∀ a ∈ V, projPt (g a) ∈ U →
        ∀ᶠ z in 𝓝 a, DifferentiableAt ℂ (fun y => f (projPt (g y))) z) :
    Dense (f '' U)ᶜ := by
  let : NormedSpace ℝ A := NormedSpace.restrictScalars ℝ ℂ A
  let : IsScalarTower ℝ ℂ A := IsScalarTower.restrictScalars ℝ ℂ A
  let : FiniteDimensional ℝ A := FiniteDimensional.trans ℝ ℂ A
  apply dense_compl_of_dimH_lt_finrank
  refine (projective_image_dim hx hu hd).trans_lt (Nat.cast_lt.mpr ?_)
  rw [← finrank_mul_finrank ℝ ℂ A,← finrank_mul_finrank ℝ ℂ (HChartSpace d),
    Complex.finrank_real_complex]
  simpa [HChartSpace,finrank_pi_fintype] using
    Nat.mul_lt_mul_of_pos_left hlt (by decide : 0 < 2)

end GC
end

noncomputable section
namespace GC
open OMA.S_wp_hodge_conjecture Set Filter Module
open scoped Topology Classical

variable {n r i j : ℕ} {s : Finset (N r)} {g p : E r} {k : N n} {X : Set (HSpace n)}
    {F : C(HSpace n,E r)}

def HoloProjector (X : Set (HSpace n)) (F : C(HSpace n,E r)) (d : ℕ) :=
  ∀ U f, HolLiftInto X (d:=d) U f → ∀ a∈U,
    ∃ W, IsOpen W ∧ a∈W ∧ W ⊆ U ∧ ∃ S : HChartSpace d → E r,
    DifferentiableOn ℂ S W ∧ ∀ z∈W,
      let p := F (projPt (f z))
      p * S z=S z ∧ S z * p=p

lemma read_diff {d : ℕ} {f : HChartSpace d → L n} {a : HChartSpace d}
    (hf : DifferentiableAt ℂ f a) (hk : f a k ≠ 0) (W : Tests n i) :
    DifferentiableAt ℂ (fun t => readout W (representative (projPt (f t)) k)) a := by
  have hf' : DifferentiableAt ℂ (fun t => (f t k)⁻¹ • f t) a :=
    (((differentiableAt_pi.mp hf) k).inv hk).smul hf
  have he : DifferentiableAt ℂ (fun t => representative (projPt (f t)) k) a := by
    apply hf'.congr_of_eventuallyEq
    filter_upwards [((differentiableAt_pi.mp hf) k).continuousAt.eventually_ne hk]
      with z hz using representative_eq hz
  apply differentiableAt_pi.mpr
  intro l
  exact DifferentiableAt.fun_sum fun m _ => ((differentiableAt_pi.mp he) m).const_mul _

lemma values_thin (hx : SmoothProj n (i+j) X) (hF : ∀ x ∈ X, F x ∈ Gr r)
    (hol : HoloProjector X F (i+j)) (P : Param r n i) (k : N n) (hs : j ≤ Fintype.card (Neg s)) :
    Dense (values F s k P '' locus X F s k P)ᶜ := by
  have hlt : i + j < finrank ℂ (Directions s i) := by
    change i + j < finrank ℂ ((Neg s → ℂ) × (Fin (i+1) → ℂ))
    rw [finrank_prod,finrank_fintype_fun_eq_card,
      finrank_fintype_fun_eq_card,Fintype.card_fin]
    omega
  refine thin hx hlt (fun _ h => h.1) ?_
  intro V f hh a ha h
  obtain ⟨U,ho,e⟩ := chart_open P.1 s
  have hc := (TeamProjective.continuousOn_projPt.comp hh.2.1.continuousOn
    (fun _ hv => (hh.2.2 _ hv).1)).continuousAt (hh.1.mem_nhds ha)
  have hd := F.continuous.continuousAt.comp hc
  have hu := hd.preimage_mem_nhds (ho.mem_nhds (e.subset h.2.2).2)
  have hk := (continuous_apply (k,k)).continuousAt.comp hc
  filter_upwards [hh.1.mem_nhds ha,hu,hk.eventually_ne h.2.1] with t ht ht' htk
  have hp : F (projPt (f t)) ∈ chart P.1 s :=
    e.symm.subset ⟨hF _ (hh.2.2 t ht).2,ht'⟩
  exact (hol_coord hF hol hh ht hp).fst.neg.prodMk
    (read_diff (hh.2.1.differentiableAt (hh.1.mem_nhds ht)) (of_diag_ne htk) P.2).neg

def bad (X : Set (HSpace n)) (F : C(HSpace n,E r)) (s : Finset (N r)) (k : N n)
    (i : ℕ) : Set (Param r n i) :=
  {P | ∃ z : L n, z k = 1 ∧ projPt z ∈ X ∧ F (projPt z) ∈ chart P.1 s ∧
      (coord P.1 s (F (projPt z))).1 = 0 ∧ readout P.2 z = 0}

lemma avoid_vary {P : Param r n i} {a : Directions s i}
    (ha : a ∉ values F s k P '' locus X F s k P) : vary P s k a ∉ bad X F s k i := by
  rintro ⟨z,hk,hx,hp,hv,hr⟩
  have hk' : z k ≠ 0 := hk ▸ one_ne_zero
  have hc : F (projPt z) ∈ chart P.1 s := (shear_chart a.1).mp hp
  apply ha
  refine ⟨projPt z,⟨hx,diag_ne hk',hc⟩,Prod.ext ?_ ?_⟩
  · change (coord (shear P.1 s a.1) s (F (projPt z))).1 = 0 at hv
    rw [shear_coord _ hc] at hv
    exact (neg_eq_of_add_eq_zero_right hv)
  · change -readout P.2 (representative (projPt z) k) = a.2
    rw [representative_eq hk',hk,inv_one,one_smul]
    rw [read_vary _ _ _ _ hk] at hr
    exact neg_eq_of_add_eq_zero_right hr

lemma bad_dense (hx : SmoothProj n (i+j) X) (hF : ∀ x ∈ X, F x ∈ Gr r)
    (hol : HoloProjector X F (i+j)) (k : N n) (hs : j ≤ Fintype.card (Neg s)) :
    Dense (bad X F s k i)ᶜ := by
  rw [dense_iff_inter_open]
  rintro U ho ⟨P,hP⟩
  have hV := ho.preimage (vary_continuous P s k)
  have hv : (vary P s k ⁻¹' U).Nonempty := ⟨0,by rwa [mem_preimage,vary_zero]⟩
  obtain ⟨a,h1,h2⟩ := dense_iff_inter_open.mp (values_thin hx hF hol P k hs) _ hV hv
  exact ⟨vary P s k a,h1,avoid_vary h2⟩
end GC
end

noncomputable section
namespace GC
open OMA.S_wp_hodge_conjecture Set Filter Module
open scoped Topology Classical
variable {n r i j : ℕ} {s : Finset (N r)} {g p : E r} {k : N n} {X : Set (HSpace n)}
    {F : C(HSpace n,E r)}

abbrev RightBlock (s : Finset (N r)) := Col s →L[ℂ] L r

def checks (g : E r) (s : Finset (N r)) (p : E r) (B : RightBlock s) :=
  (p.comp B - B,
    (rows g s).comp B - (1 : Col s →L[ℂ] Col s),
    B.comp ((rows g s).comp p) - p,
    (entries s (g.comp B)).1)

lemma checks_iff (hp : p ∈ Gr r) :
    (∃ B, checks g s p B = 0) ↔ p ∈ chart g s ∧ (coord g s p).1 = 0 := by
  simp only [checks, Prod.mk_eq_zero, sub_eq_zero]
  constructor
  · rintro ⟨B,h1,h2,h3,h4⟩
    have hb (u : Col s) : B u ∈ LinearMap.range p.toLinearMap :=
      ⟨B u, DFunLike.congr_fun h1 u⟩
    have hr (u : Col s) : rows g s (B u) = u := DFunLike.congr_fun h2 u
    have hm : p ∈ chart g s := by
      refine ⟨hp,?_,fun u => ⟨⟨_,hb u⟩,hr u⟩⟩
      have he (x : LinearMap.range p.toLinearMap) : B (minor g s p x) = x.val := by
        obtain ⟨v,⟨w,rfl⟩⟩ := x
        exact DFunLike.congr_fun h3 w
      intro x y e
      exact Subtype.ext ((he x).symm.trans ((congrArg B e).trans (he y)))
    have he : basisLift g s p = B := ContinuousLinearMap.ext fun u =>
      basisLift_unique hm (hb u) (hr u)
    exact ⟨hm, by rwa [coord,he]⟩
  rintro ⟨hm,hz⟩
  refine ⟨basisLift g s p,?_,?_,?_,hz⟩
  · apply ContinuousLinearMap.ext
    intro u
    exact (range_fixed hp _).mp (basisLift_mem hm u)
  · exact ContinuousLinearMap.ext (rows_basisLift hm)
  exact ContinuousLinearMap.ext fun v => basisLift_rows hm ⟨v,rfl⟩

lemma rows_cont (s : Finset (N r)) : Continuous (fun g : E r => rows g s) := by
  let R := rows (1 : E r) s
  have he (g : E r) : rows g s = R.comp g := by
    apply ContinuousLinearMap.ext
    intro v
    funext a
    rfl
  simp_rw [he]
  fun_prop

lemma checks_cont (s : Finset (N r)) :
    Continuous (fun w : E r × E r × RightBlock s => checks w.1 s w.2.1 w.2.2) := by
  have hc := rows_cont s
  have he := (diff_entries s).continuous
  unfold checks
  fun_prop

abbrev DataSet (n i : ℕ) (s : Finset (N r)) := Param r n i × L n × RightBlock s

def witnesses (X : Set (HSpace n)) (F : C(HSpace n,E r)) (s : Finset (N r))
    (k : N n) (i : ℕ) : Set (DataSet n i s) :=
  {w | (w.2.1 k = 1 ∧ projPt w.2.1 ∈ X) ∧
    (checks w.1.1 s (F (projPt w.2.1)) w.2.2,readout w.1.2 w.2.1) = 0}

lemma bad_image (hF : ∀ x ∈ X, F x ∈ Gr r) :
    bad X F s k i = Prod.fst '' witnesses X F s k i := by
  ext P
  constructor
  · rintro ⟨z,hk,hx,hp,hc,hr⟩
    obtain ⟨B,hB⟩ := (checks_iff (hF _ hx)).mpr ⟨hp,hc⟩
    exact ⟨(P,z,B),⟨⟨hk,hx⟩,Prod.ext hB hr⟩,rfl⟩
  rintro ⟨⟨P,z,B⟩,⟨⟨hk,hx⟩,he⟩,rfl⟩
  have hB : checks P.1 s (F (projPt z)) B = 0 := congrArg Prod.fst he
  obtain ⟨hp,hc⟩ := (checks_iff (hF _ hx)).mp ⟨B,hB⟩
  exact ⟨z,hk,hx,hp,hc,congrArg Prod.snd he⟩

lemma right_domains (k : N n) (i : ℕ) (s : Finset (N r)) :
    IsClosed {w : DataSet n i s | w.2.1 k = 1} ∧
    ContinuousOn (fun w : DataSet n i s => projPt w.2.1) {w | w.2.1 k = 1} := by
  let U := {w : DataSet n i s | w.2.1 k = 1}
  have hu : IsClosed U := isClosed_eq (by fun_prop) continuous_const
  have hp : ContinuousOn (fun w : DataSet n i s => projPt w.2.1) U := by
    refine TeamProjective.continuousOn_projPt.comp (by fun_prop) ?_
    intro w hw
    change w.2.1 k = 1 at hw
    intro e
    change w.2.1 = 0 at e
    rw [e] at hw
    exact zero_ne_one hw
  exact ⟨hu,hp⟩

lemma read_cont (n i : ℕ) (s : Finset (N r)) :
    Continuous (fun w : DataSet n i s => readout w.1.2 w.2.1) := by
  unfold readout
  fun_prop

lemma closed_witnesses (hx : IsClosed X) (F : C(HSpace n,E r)) (s : Finset (N r))
    (k : N n) (i : ℕ) : IsClosed (witnesses X F s k i) := by
  let U := {w : DataSet n i s | w.2.1 k = 1}
  let Z := U ∩ (fun w => projPt w.2.1) ⁻¹' X
  obtain ⟨hu,hp⟩ := right_domains k i s
  have hz : IsClosed Z := hp.preimage_isClosed_of_isClosed hu hx
  have hc : ContinuousOn (fun w => F (projPt w.2.1)) Z :=
    F.continuous.comp_continuousOn (hp.mono inter_subset_left)
  have ht : ContinuousOn (fun w => (w.1.1,F (projPt w.2.1),w.2.2)) Z :=
    continuousOn_fst.fst.prodMk (hc.prodMk continuousOn_snd.snd)
  exact hz.isClosed_eq (((checks_cont s).comp_continuousOn ht).prodMk
    (read_cont n i s).continuousOn) continuousOn_const

lemma sigma_all (A : Type) [MetricSpace A] [ProperSpace A] [Nonempty A] :
    IsSigmaCompact (Set.univ : Set A) := by
  let a := Classical.arbitrary A
  exact ⟨fun m => Metric.closedBall a m,fun m => isCompact_closedBall a m,
    Metric.iUnion_closedBall_nat a⟩

lemma bad_sigma (hx : IsClosed X) (hF : ∀ x ∈ X, F x ∈ Gr r) :
    IsSigmaCompact (bad X F s k i) := by
  rw [bad_image hF]
  let : ProperSpace (DataSet n i s) := FiniteDimensional.proper ℂ _
  exact ((sigma_all _).of_isClosed_subset
    (closed_witnesses hx F s k i) (subset_univ _)).image continuous_fst

lemma thin_meagre {A : Type} [TopologicalSpace A] [T2Space A]
    {U : Set A} (hc : IsSigmaCompact U) (hd : Dense Uᶜ) : IsMeagre U := by
  obtain ⟨K,hK,rfl⟩ := hc
  apply isMeagre_iUnion
  intro m
  apply IsNowhereDense.isMeagre
  rw [IsNowhereDense,(hK m).isClosed.closure_eq,interior_eq_empty_iff_dense_compl]
  exact hd.mono (compl_subset_compl.mpr (subset_iUnion K m))

end GC
end

noncomputable section
namespace GC
open Set Filter Module
open scoped Classical Topology
variable {r : ℕ} {s t : Finset (N r)} {g p : E r}

lemma swap_kernel (hp : p ∈ chart g s) {a : N r} {b : ↥s}
    (hn : g (basisLift g s p (Pi.single b 1)) a ≠ 0)
    {v : LinearMap.range p.toLinearMap}
    (hv : minor g (insert a (s.erase b.val)) p v = 0) : v = 0 := by
  have h (i : N r) (hi : i ∈ insert a (s.erase b.val)) :
      g v.val i = 0 := congrFun hv ⟨i,hi⟩
  have he : rows g s v.val = (g v.val b.val) • Pi.single b 1 := by
    funext i
    rw [rows_apply,Pi.smul_apply,smul_eq_mul]
    by_cases hi : i = b
    · simp [hi]
    rw [Pi.single_eq_of_ne hi,mul_zero]
    exact h i.val (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
      ⟨mt Subtype.ext hi,i.property⟩))
  have H := basisLift_rows hp v.property
  rw [he,map_smul] at H
  have H' := h a (Finset.mem_insert_self _ _)
  rw [← H,map_smul,Pi.smul_apply,smul_eq_mul] at H'
  rw [(mul_eq_zero.mp H').resolve_right hn,zero_smul] at H
  exact Subtype.ext H.symm

lemma chart_swap (hp : p ∈ chart g s) {a : N r} {b : ↥s} (ha : a ∉ s)
    (hn : g (basisLift g s p (Pi.single b 1)) a ≠ 0) :
    p ∈ chart g (insert a (s.erase b.val)) := by
  have hi : Function.Injective (minor g (insert a (s.erase b.val)) p) :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun _ h => swap_kernel hp hn h)
  refine ⟨hp.1,hi,(minor_criterion ?_ g).mp hi⟩
  rw [rank_chart hp,Finset.card_insert_of_notMem (mt Finset.mem_of_mem_erase ha),
    Finset.card_erase_of_mem b.property]
  have := Finset.card_pos.mpr (show s.Nonempty from ⟨b.val,b.property⟩)
  omega

theorem exists_earlier (_hg : IsUnit g) (hp : p ∈ chart g s)
    (hne : (coord g s p).1 ≠ 0) :
    ∃ t, weight t < weight s ∧ p ∈ chart g t := by
  obtain ⟨⟨⟨a,b⟩,ha,hb,hab⟩,hn⟩ := Function.ne_iff.mp hne
  refine ⟨_,?_,chart_swap hp (b := ⟨b,hb⟩) ha hn⟩
  unfold weight
  rw [Finset.sum_insert (mt Finset.mem_of_mem_erase ha),← Finset.add_sum_erase s _ hb]
  exact Nat.add_lt_add_right hab _

end GC
end

noncomputable section
namespace GC
open Set Filter
open scoped Classical Topology
variable {r : ℕ} {s t : Finset (N r)}

def lower (s : Finset (N r)) := ∑ b ∈ s, ∑ a ∈ s, if a < b then 1 else 0

lemma lower_double (s : Finset (N r)) : lower s + lower s + s.card = s.card * s.card := by
  let f (a b : N r) : ℕ := if a < b then 1 else 0
  have he : lower s = ∑ b ∈ s, ∑ a ∈ s, f b a := Finset.sum_comm
  have hd : s.card = ∑ b ∈ s, ∑ a ∈ s, if a = b then 1 else 0 := by simp
  calc
    _ = (∑ b ∈ s, ∑ a ∈ s, f a b) + (∑ b ∈ s, ∑ a ∈ s, f b a) +
        (∑ b ∈ s, ∑ a ∈ s, if a = b then 1 else 0) := by rw [← he,← hd]; rfl
    _ = ∑ _ ∈ s, ∑ _ ∈ s, 1 := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      rcases lt_trichotomy a b with h|h|h
      · simp [f,h,h.ne,not_lt_of_ge h.le]
      · simp [f,h]
      · simp [f,h,h.ne',not_lt_of_ge h.le]
    _ = _ := by simp

lemma neg_count (s : Finset (N r)) :
    Fintype.card (Neg s) = ∑ b ∈ s, ∑ a : N r, if a ∉ s ∧ a < b then 1 else 0 := by
  unfold Neg
  rw [Fintype.card_subtype,Finset.card_filter,Fintype.sum_prod_type,Finset.sum_comm]
  conv_rhs => arg 1; rw [← show (Finset.univ.filter (fun b => b ∈ s)) = s by simp]
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : b ∈ s <;> simp [hb]

lemma neg_count_add (s : Finset (N r)) :
    Fintype.card (Neg s) + lower s = weight s := by
  rw [neg_count,lower,weight,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  have h : ∑ a ∈ s, (if a < b then 1 else 0) =
      ∑ a : N r, if a ∈ s then (if a < b then 1 else 0) else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [h,← Finset.sum_add_distrib]
  have he : ∑ a : N r, (if a < b then 1 else 0) = b.val := by
    rw [← Finset.card_filter,← Fin.card_Iio b]
    congr 1
    ext
    simp
  rw [← he]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a ∈ s <;> simp [ha]

theorem neg_card_le (h : t.card = s.card) :
    Fintype.card (Neg t) ≤ Fintype.card (Neg s) ↔ weight t ≤ weight s := by
  have he := lower_double t
  rw [h] at he
  have hd := lower_double s
  have ht := neg_count_add t
  have hs := neg_count_add s
  omega

end GC
end

noncomputable section
namespace GC
open Set Filter Module
open scoped Classical Topology
variable {r : ℕ} {s : Finset (N r)} {g p : E r}

lemma extend_rows {i : N r} (hs : Function.Surjective (minor g s p))
    (u : LinearMap.range p.toLinearMap) (hu : minor g s p u = 0) (hI : g u.val i ≠ 0) :
    Function.Surjective (minor g (insert i s) p) := by
  intro y
  let j : ↥(insert i s) := ⟨i,Finset.mem_insert_self _ _⟩
  obtain ⟨v,hv⟩ := hs (fun a => y ⟨a.val,Finset.mem_insert_of_mem a.property⟩)
  let c := (y j - g v.val i) / g u.val i
  refine ⟨v + c • u,?_⟩
  ext a
  rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,minor_apply,minor_apply]
  rcases Finset.mem_insert.mp a.property with ha|ha
  · have he : a = j := Subtype.ext ha
    rw [he,show j.val = i from rfl,show c * g u.val i = y j - g v.val i from div_mul_cancel₀ _ hI]
    abel
  have hu' : g u.val a.val = 0 := congrFun hu ⟨a.val,ha⟩
  rw [hu',mul_zero,add_zero]
  exact congrFun hv ⟨a.val,ha⟩

theorem exists_chart (hg : IsUnit g) (hp : p ∈ Gr r) : ∃ s, p ∈ chart g s := by
  let A := Finset.univ.filter fun s : Finset (N r) => Function.Surjective (minor g s p)
  have he : Function.Surjective (minor g ∅ p) := by
    intro u
    refine ⟨0,?_⟩
    ext i
    exact False.elim (Finset.notMem_empty i.val i.property)
  obtain ⟨s,hs,hm⟩ := A.exists_max_image Finset.card ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
  have hu := (Finset.mem_filter.mp hs).2
  refine ⟨s,hp,?_,hu⟩
  apply (LinearMap.ker_eq_bot (f := minor g s p)).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u h
  apply Subtype.ext
  apply (ContinuousLinearMap.isUnit_iff_bijective.mp hg).1
  change g u.val = g 0
  rw [map_zero]
  ext i
  by_cases hi : i ∈ s
  · exact congrFun h ⟨i,hi⟩
  by_contra hI
  have h' := hm (insert i s) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,extend_rows hu u h hI⟩)
  rw [Finset.card_insert_of_notMem hi] at h'
  omega

end GC
end

noncomputable section
namespace GC
open Set Filter Module
open scoped Classical Topology
variable {r : ℕ} {s t : Finset (N r)} {g p : E r}

lemma matching {α : Type} [Fintype α] [DecidableEq α] (M : (α → ℂ) ≃ₗ[ℂ] (α → ℂ)) :
    ∃ σ : Equiv.Perm α, ∀ i : α, M (Pi.single i 1) (σ i) ≠ 0 := by
  let A := LinearMap.toMatrix' M.toLinearMap
  have hinv : LinearMap.toMatrix' M.symm.toLinearMap * A = 1 := by
    rw [show A = _ from rfl,← LinearMap.toMatrix'_comp,← LinearMap.toMatrix'_id]
    apply congrArg (LinearMap.toMatrix' (R := ℂ))
    exact LinearMap.ext M.symm_apply_apply
  have hd := Matrix.det_ne_zero_of_left_inverse hinv
  by_contra! h
  apply hd
  rw [Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  obtain ⟨i,hi⟩ := h σ
  have hz : (∏ j, A (σ j) j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) ((LinearMap.toMatrix'_apply _ _ _).trans hi)
  rw [hz,smul_zero]

lemma chart_match (hp : p ∈ chart g s) (hq : p ∈ chart g t) :
    ∃ e : ↥s ≃ ↥t, ∀ b : ↥s, g (basisLift g s p (Pi.single b 1)) (e b).val ≠ 0 := by
  let e : ↥s ≃ ↥t := Fintype.equivOfCardEq (by simp [card_chart hp hq])
  let A := LinearEquiv.ofBijective (minor g s p) hp.2
  let B := LinearEquiv.ofBijective (minor g t p) hq.2
  obtain ⟨σ,hσ⟩ := matching ((A.symm.trans B).trans (LinearEquiv.funCongrLeft ℂ ℂ e))
  refine ⟨σ.trans e,fun b => ?_⟩
  rw [basisLift,dif_pos hp.2]
  exact hσ b

lemma column_le (hp : p ∈ chart g s) (hz : (coord g s p).1 = 0)
    {b : ↥s} {a : N r} (hn : g (basisLift g s p (Pi.single b 1)) a ≠ 0) :
    b.val ≤ a := by
  by_contra! h
  apply hn
  by_cases ha : a ∈ s
  · have he := congrFun (rows_basisLift hp (Pi.single b 1)) ⟨a,ha⟩
    exact he.trans (Pi.single_eq_of_ne (show (⟨a,ha⟩ : ↥s) ≠ b by
      exact fun e => h.ne (congrArg Subtype.val e)) _)
  exact congrFun hz ⟨(a,b.val),ha,b.property,h⟩

lemma weight_subtype (s : Finset (N r)) : weight s = ∑ i : ↥s, i.val.val :=
  Finset.sum_subtype s (fun _ => Iff.rfl) Fin.val

lemma lower_coord_zero (hp : p ∈ chart g s) (hq : p ∈ chart g t)
    (hz : (coord g s p).1 = 0) (hle : weight t ≤ weight s) : t = s := by
  obtain ⟨e,he⟩ := chart_match hp hq
  have h (b : ↥s) : b.val.val ≤ (e b).val.val := column_le hp hz (he b)
  rw [weight_subtype,weight_subtype,← e.sum_comp (fun i => i.val.val)] at hle
  have heq (b : ↥s) : b.val = (e b).val := by
    apply Fin.ext
    exact (h b).eq_of_not_lt fun hlt => not_lt.mpr hle
      (Finset.sum_lt_sum (fun j _ => h j) ⟨b,Finset.mem_univ _,hlt⟩)
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    have hi' : j.val = i := (heq j).trans (congrArg Subtype.val hj)
    exact hi' ▸ j.property
  intro hi
  have hi' : i = (e ⟨i,hi⟩).val := heq ⟨i,hi⟩
  rw [hi']
  exact (e ⟨i,hi⟩).property

theorem earlier_iff (hg : IsUnit g) (hp : p ∈ chart g s) :
    (∃ t, weight t ≤ weight s ∧ t ≠ s ∧ p ∈ chart g t) ↔ (coord g s p).1 ≠ 0 := by
  constructor
  · rintro ⟨t,hle,hn,hq⟩ hz
    exact hn (lower_coord_zero hp hq hz hle)
  intro h
  obtain ⟨t,hlt,hq⟩ := exists_earlier hg hp h
  exact ⟨t,hlt.le,fun e => hlt.ne (congrArg weight e),hq⟩

end GC
end

-- Adapted from #412161, Apache-2.0.
noncomputable section
namespace CoverGraph
open OMA.S_wp_hodge_conjecture MvPolynomial Set TeamLoci TeamProjective Incidence
open scoped Classical Topology BigOperators
variable {l k N M B : ℕ} {D : Set (HSpace l)} {v : HSpace l → HSpace N}

lemma equations_of_cone {W : Set (HSpace N)}
    (hw : ∀ x ∈ W, ∃ u : Vec N, u ≠ 0 ∧ projPt u = x)
    (hc : ∀ u ∈ zeroLocus ℂ (vanishingIdeal ℂ (reps W)), u ≠ 0 → projPt u ∈ W) :
    ProjAlg N W := by
  let S := {q ∈ vanishingIdeal ℂ (reps W) | ∃ d, q.IsHomogeneous d}
  refine ⟨S,fun _ h => h.2,fun x => ⟨?_,?_⟩⟩
  · intro hx
    obtain ⟨u,hu,rfl⟩ := hw x hx
    exact ⟨u,hu,rfl,fun q hq => reps_vanish.mp hq.1 u ⟨hu,hx⟩⟩
  rintro ⟨u,hu,rfl,he⟩
  apply hc _ _ hu
  intro q hq
  rw [aeval_eq_eval]
  conv_lhs => rw [← sum_homogeneousComponent q]
  rw [map_sum]
  refine Finset.sum_eq_zero fun i hi => he _ ⟨reps_vanish.mpr ?_,i,homogeneousComponent_mem _ _⟩
  intro w hw
  apply component_zero _ _ _ i hi
  intro t
  by_cases ht : t = 0
  · have hct : Continuous (fun a : ℂ => eval (a • w) q) :=
      (MvPolynomial.continuous_eval q).comp (continuous_id.smul continuous_const)
    have hh : IsClosed {a : ℂ | eval (a • w) q = 0} := isClosed_eq hct continuous_const
    have hsub : ({0}ᶜ : Set ℂ) ⊆ {a : ℂ | eval (a • w) q = 0} :=
      fun _ ha => reps_vanish.mp hq _ (reps_smul hw ha)
    exact closure_minimal hsub hh ((dense_compl_singleton (0 : ℂ)) t)
  exact reps_vanish.mp hq _ (reps_smul hw ht)

variable (e : Fin (M+1) ≃ Fin (l+1) × Fin (N+1))

def pairSpace (x : HSpace l) (y : HSpace N) : HSpace M :=
  fun ij => x ((e ij.1).1,(e ij.2).1) * y ((e ij.1).2,(e ij.2).2)

def lastSpace : C(HSpace M,HSpace N) :=
  ⟨fun x b => ∑ i, x (e.symm (i,b.1),e.symm (i,b.2)),by fun_prop⟩

lemma last_pair {z : Vec l} (hz : z ≠ 0) (y : HSpace N) :
    lastSpace e (pairSpace e (projPt z) y) = y := by
  funext i
  simp [lastSpace,pairSpace,← Finset.sum_mul,R03Orbit.trace_point hz]

def pairVec (z : Vec l) (l : Vec N) : Vec M := fun i => z (e i).1 * l (e i).2

lemma pair_proj (z : Vec l) (l : Vec N) : projPt (pairVec e z l) = pairSpace e (projPt z) (projPt l) := by
  have hd : (∑ i, pairVec e z l i * star (pairVec e z l i)) =
      (∑ i, z i * star (z i)) * (∑ j, l j * star (l j)) := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [pairVec,Equiv.apply_symm_apply,star_mul']
    ring
  funext ij
  simp only [projPt,pairSpace,hd,div_mul_div_comm]
  congr 1
  simp only [pairVec,star_mul']
  ring

lemma pair_ne {z : Vec l} {l : Vec N} (hz : z ≠ 0) (hl : l ≠ 0) : pairVec e z l ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hl
  intro h
  have hh := congrFun h (e.symm (i,j))
  rw [pairVec,Equiv.apply_symm_apply] at hh
  exact mul_ne_zero hi hj hh

end CoverGraph
end

noncomputable section
namespace TeamChow
open Set Filter Metric
open scoped Topology Classical
variable {n d m : ℕ}

abbrev E (d : ℕ) := Fin d → ℂ

def Inner {F : Type} [NormedAddCommGroup F] : Set F := closedBall 0 (1/16)
def Outer {F : Type} [NormedAddCommGroup F] : Set F := closedBall 0 1

section
variable {F : Type} [NormedAddCommGroup F] {x : F}

lemma inner_def : x ∈ Inner ↔ ‖x‖ ≤ 1/16 := by simp [Inner]
lemma outer_def : x ∈ Outer ↔ ‖x‖ ≤ 1 := by simp [Outer]

lemma inner_lt (hx : x ∈ Inner) : x ∈ ball 0 1 := by
  rw [mem_ball,dist_zero_right]
  exact (inner_def.mp hx).trans_lt (by norm_num)

lemma inner_outer : (Inner : Set F) ⊆ Outer :=
  fun _ hx => ball_subset_closedBall (inner_lt hx)

end

lemma slope_outer {f : ℂ → ℂ} {a : ℂ} {B : ℝ} (ha : a ∈ Inner)
    (hf : DifferentiableOn ℂ f Outer) (hb : ∀ z ∈ Outer, ‖f z‖ ≤ B) :
    ∀ z ∈ Outer, ‖dslope f a z‖ ≤ 4*B := by
  have hd := (Complex.differentiableOn_dslope (closedBall_mem_nhds_of_mem (inner_lt ha))).mpr hf
  have hc : DiffContOnCl ℂ (dslope f a) Outer :=
    DifferentiableOn.diffContOnCl (by rwa [show closure (Outer : Set ℂ) = Outer from
      isClosed_closedBall.closure_eq])
  intro z hz
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall hc
    (fun t ht => ?_) (subset_closure hz)
  rw [frontier_closedBall _ one_ne_zero,mem_sphere,dist_zero_right] at ht
  have ht' : t ∈ Outer := outer_def.mpr ht.le
  have hq := norm_sub_le (f t) (f a)
  rw [← sub_smul_dslope,norm_smul] at hq
  have hne : 1/2 ≤ ‖t-a‖ := by
    have := norm_sub_norm_le t a
    linarith [inner_def.mp ha]
  linarith [mul_le_mul_of_nonneg_right hne (norm_nonneg (dslope f a t)),hb t ht',
    hb a (inner_outer ha)]

lemma slope_inner {f : ℂ → ℂ} {a z : ℂ} (ha : a ∈ Inner) (hz : z ∈ Inner) :
    ‖f z‖ ≤ ‖f a‖ + 1/8 * ‖dslope f a z‖ := by
  have hh : ‖z-a‖ ≤ 1/8 := by
    linarith [norm_sub_le z a,inner_def.mp ha,inner_def.mp hz]
  have he := norm_add_le (f a) ((z-a) • dslope f a z)
  rw [norm_smul,sub_smul_dslope,add_sub_cancel] at he
  exact he.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right hh (norm_nonneg _)) _)

def Grid (T : Finset ℂ) (d : ℕ) := {u : E d | ∀ i, u i ∈ T}

def Controls (d : ℕ) (T : Finset ℂ) (C : ℝ) : Prop :=
  ∀ f : E d → ℂ, ∀ B : ℝ, 0 ≤ B → DifferentiableOn ℂ f Outer →
    (∀ x ∈ Outer, ‖f x‖ ≤ B) → (∀ x ∈ Grid T d, f x = 0) →
      ∀ x ∈ Inner, ‖f x‖ ≤ C * B

def FiberOK (T : Finset ℂ) (f : E d → ℂ) : Prop :=
  DifferentiableOn ℂ f Outer ∧ ∀ x ∈ Grid T d, f x = 0

lemma slope_ok {T : Finset ℂ} {f : ℂ → E d → ℂ} {a t : ℂ}
    (ha : FiberOK T (f a)) (ht : FiberOK T (f t)) (hne : t ≠ a) :
    FiberOK T (fun x => dslope (fun z => f z x) a t) := by
  simp only [dslope_of_ne _ hne,slope_def_field,div_eq_mul_inv]
  exact ⟨(ht.1.sub ha.1).mul_const _,fun x hx => by simp [ha.2 x hx,ht.2 x hx]⟩

lemma step_arith {B C : ℝ} (m : ℕ) :
    C * B + 1/8 * ((2*C + (1/2)^m) * (4*B)) =
      (2*C + (1/2)^(m+1)) * B := by ring

lemma controls_slice {T : Finset ℂ} {C : ℝ} (hc : 0 ≤ C) (h : Controls d T C)
    (S : Finset ℂ) (hs : (↑S : Set ℂ) ⊆ Inner) (f : ℂ → E d → ℂ)
    (B : ℝ) (hb : 0 ≤ B)
    (hd : ∀ x ∈ Outer, DifferentiableOn ℂ (fun z => f z x) Outer)
    (hf : ∀ z ∈ Outer, ∀ x ∈ Outer, ‖f z x‖ ≤ B)
    (hv : ∀ t ∈ S, FiberOK T (f t)) :
    ∀ z ∈ Inner, ∀ x ∈ Inner, ‖f z x‖ ≤ (2*C+(1/2)^S.card) * B := by
  induction S using Finset.induction generalizing f B with
  | empty =>
    intro z hz x hx
    refine (hf _ (inner_outer hz) _ (inner_outer hx)).trans ?_
    rw [Finset.card_empty,pow_zero,add_mul,one_mul]
    exact le_add_of_nonneg_left (by positivity)
  | insert a S hn ih =>
    have ha := hs (Finset.mem_insert_self a S)
    have hs' : (↑S : Set ℂ) ⊆ Inner := fun _ h' => hs (Finset.mem_insert_of_mem h')
    have ha' := hv a (Finset.mem_insert_self a S)
    let g := fun z x => dslope (fun w => f w x) a z
    have hg : ∀ z ∈ Inner, ∀ x ∈ Inner, ‖g z x‖ ≤ (2*C+(1/2)^S.card) * (4*B) := by
      apply ih hs' g _ (by positivity)
      · exact fun x hx => (Complex.differentiableOn_dslope
          (closedBall_mem_nhds_of_mem (inner_lt ha))).mpr (hd _ hx)
      · exact fun z hz x hx => slope_outer ha (hd _ hx) (fun t ht => hf t ht x hx) z hz
      exact fun t ht => slope_ok ha' (hv t (Finset.mem_insert_of_mem ht))
        (fun he => hn (he ▸ ht))
    intro z hz x hx
    have hu := h _ B hb ha'.1 (hf a (inner_outer ha)) ha'.2 x hx
    rw [Finset.card_insert_of_notMem hn,← step_arith]
    exact (slope_inner (f := fun t => f t x) ha hz).trans
      (add_le_add hu (mul_le_mul_of_nonneg_left (hg z hz x hx) (by norm_num)))

end TeamChow
end

noncomputable section
namespace TeamChow
open Set Filter Metric
open scoped Topology Classical
variable {n d m : ℕ}
lemma cons_outer {u : E d} {a : ℂ} (ha : a ∈ Outer) (hu : u ∈ Outer) :
    (Fin.cons a u : E (d+1)) ∈ Outer := by
  rw [outer_def,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  cases i using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using outer_def.mp ha
  | succ i =>
    rw [Fin.cons_succ]
    exact (norm_le_pi_norm u i).trans (outer_def.mp hu)

lemma cons_grid {u : E d} {a : ℂ} {T : Finset ℂ} (ha : a ∈ T) (hu : u ∈ Grid T d) :
    (Fin.cons a u : E (d+1)) ∈ Grid T (d+1) := by
  intro i
  cases i using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using ha
  | succ i => simpa only [Fin.cons_succ] using hu i

lemma cons_inner {u : E (d+1)} (hu : u ∈ Inner) : u 0 ∈ Inner ∧ Fin.tail u ∈ Inner := by
  rw [inner_def,inner_def,pi_norm_le_iff_of_nonneg (by norm_num)]
  exact ⟨(norm_le_pi_norm u 0).trans (inner_def.mp hu),
    fun i => (norm_le_pi_norm u i.succ).trans (inner_def.mp hu)⟩

lemma cons_diff_left {f : E (d+1) → ℂ} (h : DifferentiableOn ℂ f Outer)
    {u : E d} (hu : u ∈ Outer) :
    DifferentiableOn ℂ (fun z => f (Fin.cons z u)) Outer := by
  have hd : Differentiable ℂ (fun z : ℂ => (Fin.cons z u : E (d+1))) :=
    differentiable_finCons.mpr ⟨differentiable_id,differentiable_const _⟩
  exact h.comp hd.differentiableOn (fun _ hz => cons_outer hz hu)

lemma cons_diff_right {f : E (d+1) → ℂ} (h : DifferentiableOn ℂ f Outer)
    {a : ℂ} (ha : a ∈ Outer) :
    DifferentiableOn ℂ (fun u : E d => f (Fin.cons a u)) Outer := by
  have hd : Differentiable ℂ (fun u : E d => (Fin.cons a u : E (d+1))) :=
    differentiable_finCons.mpr ⟨differentiable_const _,differentiable_id⟩
  exact h.comp hd.differentiableOn (fun _ hu => cons_outer ha hu)

lemma controls_grid (d : ℕ) {T : Finset ℂ} (ht : (↑T : Set ℂ) ⊆ Inner) :
    Controls d T (3^d * (1/2)^T.card) := by
  induction d with
  | zero =>
    intro f B hb _ _ hv x _
    rw [hv x (fun i => Fin.elim0 i),norm_zero]
    positivity
  | succ d ih =>
    intro f B hb hd hf hv x hx
    let g := fun z u => f (Fin.cons z u)
    have hh := controls_slice (by positivity) ih T ht g B hb (fun _ hu => cons_diff_left hd hu)
      (fun _ hz _ hu => hf _ (cons_outer hz hu))
      (fun _ ha => ⟨cons_diff_right hd (inner_outer (ht ha)),fun _ hu => hv _ (cons_grid ha hu)⟩)
    obtain ⟨hz,hu⟩ := cons_inner hx
    have he := hh _ hz _ hu
    simp only [g,Fin.cons_self_tail] at he
    refine he.trans (mul_le_mul_of_nonneg_right ?_ hb)
    have hm : (1/2:ℝ)^T.card ≤ 3^d * (1/2)^T.card :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    rw [pow_succ]
    linarith

lemma nodes (m : ℕ) : ∃ T : Finset ℂ, (↑T : Set ℂ) ⊆ Inner ∧ T.card = m := by
  exact (infinite_of_mem_nhds (0 : ℂ) (closedBall_mem_nhds _ (by norm_num))).exists_subset_card_eq m

end TeamChow
end

noncomputable section
namespace TeamChow
open OMA.S_wp_hodge_conjecture Set Filter Metric MvPolynomial TeamLoci TeamLoci.Geometry TeamProjective Incidence
open scoped Topology Classical
variable {n d m p : ℕ} {X Y Z : Set (HSpace n)}

def Atlas (n d : ℕ) (X : Set (HSpace n)) : Prop := ∀ x ∈ X,
    ∃ (U : Set (HChartSpace d)) (V : Set (HSpace n))
      (g : HChartSpace d → (Fin (n + 1) → ℂ)) (h : HSpace n → HChartSpace d),
      HolLiftInto X U g ∧ IsOpen V ∧ x ∈ V ∧
      (fun u => projPt (g u)) '' U = X ∩ V ∧
      ContinuousOn h (X ∩ V) ∧ (∀ u ∈ U, h (projPt (g u)) = u) ∧
      ∀ u ∈ U, Function.Injective (fderiv ℝ (fun t => projPt (g t)) u)

structure BoundedChart (X : Set (HSpace n)) (g : E d → Vec n) : Prop where
  smooth : DifferentiableOn ℂ g Outer
  mem : ∀ u ∈ Outer, g u ∈ reps X
  lower : ∀ u ∈ Outer, 1/2 ≤ ‖g u‖
  upper : ∀ u ∈ Outer, ‖g u‖ ≤ 2

lemma rescale (a : E d) (D : Set (E d)) (hd : D ∈ 𝓝 a) :
    ∃ φ : E d → E d, Differentiable ℂ φ ∧ MapsTo φ Outer D ∧ φ '' Inner ∈ 𝓝 a := by
  obtain ⟨r,hr,hh⟩ := nhds_basis_closedBall.mem_iff.mp hd
  let c : ℂ := r
  have hc : ‖c‖ = r := by rw [show c = (r : ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hr]
  have hn : c ≠ 0 := norm_pos_iff.mp (by rwa [hc])
  refine ⟨fun u => a + c • u,by fun_prop,fun u hu => hh ?_,?_⟩
  · rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,hc]
    exact mul_le_of_le_one_right hr.le (outer_def.mp hu)
  have ht : ContinuousAt (fun x : E d => c⁻¹ • (x-a)) a := by fun_prop
  have h₀ : Inner ∈ 𝓝 (c⁻¹ • (a-a)) := by
    rw [sub_self,smul_zero]; exact closedBall_mem_nhds _ (by norm_num)
  filter_upwards [ht.preimage_mem_nhds h₀] with u hu
  exact ⟨_,hu,by simp only [smul_inv_smul₀ hn,add_sub_cancel]⟩

lemma chart_at_bounded {U : Set (E d)} {g : E d → Vec n} (hol : HolLiftInto X U g)
    {a : E d} (ha : a ∈ U) :
    ∃ (c : ℂ) (φ : E d → E d), c ≠ 0 ∧
      BoundedChart X (fun u => c • g (φ u)) ∧ φ '' Inner ∈ 𝓝 a := by
  have hn := norm_pos_iff.mpr (hol.2.2 a ha).1
  let c := ((‖g a‖⁻¹ : ℝ) : ℂ)
  have hc : c ≠ 0 := by unfold c; exact_mod_cast (inv_ne_zero hn.ne')
  let f := fun u => c • g u
  have hu := hol.1.mem_nhds ha
  have hf : DifferentiableOn ℂ f U := hol.2.1.const_smul c
  have ht' := (hf.continuousOn.continuousAt hu).norm
  have h₁ : ‖f a‖ = 1 := by
    rw [show f a = _ from rfl,norm_smul,show c = _ from rfl,Complex.norm_real,norm_inv,
      norm_norm,inv_mul_cancel₀ hn.ne']
  have hw : Icc (1/2 : ℝ) 2 ∈ 𝓝 (‖f a‖) := by rw [h₁]; exact Icc_mem_nhds (by norm_num) (by norm_num)
  obtain ⟨φ,hφ,hm,hi⟩ := rescale a _ (inter_mem hu (ht'.preimage_mem_nhds hw))
  refine ⟨c,φ,hc,⟨hf.comp hφ.differentiableOn (fun _ hv => (hm hv).1),?_,
    fun _ hv => (hm hv).2.1,fun _ hv => (hm hv).2.2⟩,hi⟩
  exact fun _ hv => reps_smul (hol.2.2 _ (hm hv).1) hc

lemma chart_at (h : Atlas n d X) (x) (hx : x ∈ X) :
    ∃ g : E d → Vec n, BoundedChart X g ∧ (fun u => projPt (g u)) '' Inner ∈ 𝓝[X] x := by
  obtain ⟨U,V,g,t,hol,ho,hxv,he,ht,hg,_⟩ := h x hx
  have hinv (y : HSpace n) (hy : y ∈ X ∩ V) : t y ∈ U ∧ projPt (g (t y)) = y := by
    obtain ⟨a,ha,e⟩ := he.symm.subset hy
    have te : t y = a := (congrArg t e.symm).trans (hg a ha)
    rw [te]
    exact ⟨ha,e⟩
  obtain ⟨c,φ,hc,hf,hi⟩ := chart_at_bounded hol (hinv x ⟨hx,hxv⟩).1
  refine ⟨_,hf,?_⟩
  have he' := (ht x ⟨hx,hxv⟩).preimage_mem_nhdsWithin hi
  rw [inter_comm X V,nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hxv))] at he'
  filter_upwards [he',self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hxv)]
    with y hy hyx hyv
  obtain ⟨u,hu,e⟩ := hy
  exact ⟨u,hu,(projPt_smul hc _).trans
    ((congrArg (projPt ∘ g) e).trans (hinv y ⟨hyx,hyv⟩).2)⟩

structure PatchCover (X : Set (HSpace n)) {ι : Type} (g : ι → E d → Vec n) : Prop where
  charts : ∀ i, BoundedChart X (g i)
  covers : ∀ x ∈ X, ∃ i, ∃ u ∈ Inner, projPt (g i u) = x

lemma finite_cover (hx : IsCompact X) (h : Atlas n d X) :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → E d → Vec n), PatchCover X g := by
  choose! f hf h' using chart_at h
  obtain ⟨T,hT,ht⟩ := hx.elim_nhdsWithin_subcover _ h'
  refine ⟨T,inferInstance,fun i => f i.val,fun i => hf _ (hT _ i.property),?_⟩
  intro x hxx
  obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp (ht hxx)
  exact ⟨⟨y,hy⟩,hy'⟩

end TeamChow
end


noncomputable section
namespace TeamChow
open OMA.S_wp_hodge_conjecture Set Filter Metric MvPolynomial TeamLoci TeamLoci.Geometry TeamProjective Incidence
open scoped Topology Classical
variable {n d m p : ℕ} {X Y Z : Set (HSpace n)}
variable {ι : Type} {g : ι → E d → Vec n} {k : ℕ}

lemma pol_diff {I : Type} [Fintype I] (P : MvPolynomial I ℂ) :
    Differentiable ℂ (fun u : I → ℂ => eval u P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact differentiable_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,eval_X]; exact hp.mul (differentiable_apply i)

lemma PatchCover.recover (h : PatchCover X g) {z} (hz : z ∈ reps X) :
    ∃ (i : ι) (u : E d) (c : ℂ), u ∈ Inner ∧ z = c • g i u := by
  obtain ⟨i,u,hu,he⟩ := h.covers _ hz.2
  obtain ⟨c,_,hc⟩ := TeamLoci.same_ray ((h.charts i).mem _ (inner_outer hu)).1 he
  exact ⟨i,u,c,hu,hc⟩

lemma PatchCover.maximum [Finite ι] (h : PatchCover X g) (hn : (reps X).Nonempty) (P : Pol n) :
    ∃ z ∈ reps X, ‖z‖ ≤ 2 ∧ ∀ i, ∀ u ∈ Outer, ‖eval (g i u) P‖ ≤ ‖eval z P‖ := by
  let S := ⋃ i, g i '' Outer
  have hc : IsCompact S := isCompact_iUnion fun i =>
    (isCompact_closedBall _ _).image_of_continuousOn (h.charts i).smooth.continuousOn
  obtain ⟨z,hz⟩ := hn
  obtain ⟨i,u,_,hu,_⟩ := h.recover hz
  have hs : S.Nonempty := ⟨_,mem_iUnion.mpr ⟨i,u,inner_outer hu,rfl⟩⟩
  obtain ⟨w,hw,hm⟩ := hc.exists_isMaxOn hs (continuous_pol_eval P).norm.continuousOn
  obtain ⟨j,v,hv,rfl⟩ := mem_iUnion.mp hw
  exact ⟨_,(h.charts j).mem _ hv,(h.charts j).upper _ hv,
    fun i u hu => hm (mem_iUnion.mpr ⟨i,u,hu,rfl⟩)⟩

lemma factor_small (hle : 2*(k+d) < m) :
    (4:ℝ)^k * (3^d * (1/2)^m) < 1 := by
  rw [one_div,inv_pow,← mul_assoc,← div_eq_mul_inv,div_lt_one (by positivity)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show (0:ℝ) ≤ 3 by norm_num) (show (3:ℝ) ≤ 4 by norm_num) d)
    (by positivity)) ?_
  rw [← pow_add,show (4:ℝ) = 2^2 by norm_num,← pow_mul]
  exact pow_lt_pow_right₀ (by norm_num) hle

lemma scale_small {c : ℂ} (hc : ‖c‖ ≤ 4) {B : ℝ} (hb : 0 ≤ B) (hle : 2*(k+d) < m)
    (he : B ≤ ‖c‖^k * ((3^d * (1/2)^m) * B)) : B = 0 := by
  by_contra! hn
  have hp := lt_of_le_of_ne hb (Ne.symm hn)
  have hs := pow_le_pow_left₀ (norm_nonneg _) hc k
  have hi := he.trans (mul_le_mul_of_nonneg_right hs (by positivity))
  rw [← mul_assoc] at hi
  exact (not_lt.mpr hi) (mul_lt_of_lt_one_left hp (factor_small hle))

lemma PatchCover.determine [Finite ι] (h : PatchCover X g) {T : Finset ℂ}
    (ht : (↑T : Set ℂ) ⊆ Inner) {P : Pol n} (hp : P.IsHomogeneous k)
    (hm : 2*(k+d) < T.card)
    (hv : ∀ i, ∀ u ∈ Grid T d, eval (g i u) P = 0) : P ∈ repIdeal X := by
  rw [repIdeal,reps_vanish]
  intro x hx
  obtain ⟨z,hz,hb,hmax⟩ := h.maximum ⟨x,hx⟩ P
  obtain ⟨i,u,c,hu,he⟩ := h.recover hz
  have hc : ‖c‖ ≤ 4 := by
    rw [he,norm_smul] at hb
    linarith [mul_le_mul_of_nonneg_left ((h.charts i).lower _ (inner_outer hu)) (norm_nonneg c)]
  let f := fun w => eval (g i w) P
  have hd : DifferentiableOn ℂ f Outer :=
    (pol_diff P).comp_differentiableOn (h.charts i).smooth
  have hs := controls_grid d ht f _ (norm_nonneg _) hd (hmax i) (hv i) u hu
  have hh : ‖eval z P‖ = 0 := by
    refine scale_small hc (norm_nonneg _) hm ?_
    conv_lhs => rw [he,scale_eval hp,norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  obtain ⟨j,v,t,hv',rfl⟩ := h.recover hx
  rw [scale_eval hp]
  exact mul_eq_zero_of_right _ (norm_le_zero_iff.mp
    ((hmax j v (inner_outer hv')).trans_eq hh))

lemma choose_counts (a d m : ℕ) (hm : d < m) :
    ∃ k N : ℕ, 2*(m*k+d) < N ∧ a * N^d < (k+1)^m := by
  let c := 2*(m+d)+1
  let k := a*c^d
  refine ⟨k,c*(k+1),?_,?_⟩
  · unfold c
    nlinarith
  rw [mul_pow,← mul_assoc]
  refine lt_of_lt_of_le ?_ (pow_le_pow_right₀ (show 1 ≤ k+1 by omega) hm)
  rw [pow_succ',show a*c^d = k from rfl]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self k) (by positivity)

lemma PatchCover.samples [Fintype ι] (h : PatchCover X g) (hm : d < m) :
    ∃ (k : ℕ) (J : Type) (_ : Fintype J) (z : J → Vec n),
      Fintype.card J < (k+1)^m ∧ ∀ P : Pol n,
        P.IsHomogeneous (m*k) → (∀ i, eval (z i) P = 0) → P ∈ repIdeal X := by
  obtain ⟨k,N,hN,hk⟩ := choose_counts (Fintype.card ι) d m hm
  obtain ⟨T,ht,he⟩ := nodes N
  let J := ι × (Fin d → T)
  refine ⟨k,J,inferInstance,fun j => g j.1 (fun i => (j.2 i).val),?_,?_⟩
  · simpa [J,Fintype.card_fun,he] using hk
  intro P hp hv
  exact h.determine ht hp (he.symm ▸ hN) fun i u hu =>
    hv (i,fun j => ⟨u j,hu j⟩)

end TeamChow
end

noncomputable section
namespace TeamChow
open OMA.S_wp_hodge_conjecture Set Filter Metric MvPolynomial TeamLoci TeamLoci.Geometry TeamProjective Incidence
open scoped Topology Classical
variable {n d m p : ℕ} {X Y Z : Set (HSpace n)}
variable {k : ℕ}

abbrev ExpBox (m k : ℕ) := Fin m → Fin (k+1)

def asPower (i : ExpBox m k) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => (i j).val)

lemma power_injective : Function.Injective (asPower (m := m) (k := k)) := by
  intro i j hij
  funext a
  apply Fin.ext
  exact congrFun (Finsupp.equivFunOnFinite.symm.injective hij) a

lemma monomials_indep {a : ExpBox m k → ℂ}
    (h : ∀ v : E m, ∑ i, a i * ∏ j, v j ^ (i j).val = 0) : a = 0 := by
  let P : MvPolynomial (Fin m) ℂ := ∑ i, MvPolynomial.monomial (asPower i) (a i)
  have hp : P = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [map_zero,← h v,show P = _ from rfl,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [eval_monomial,asPower,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Finsupp.equivFunOnFinite_symm_apply_apply]
  funext i
  have hh := congrArg (coeff (asPower i)) hp
  simp only [P,coeff_sum,coeff_monomial,coeff_zero,power_injective.eq_iff,
    Finset.sum_ite_eq',Finset.mem_univ,if_true] at hh
  exact hh

def testTerm (L : RowsAt n m) (i : ExpBox m k) : Pol n :=
  ∏ j, row (L j.succ) ^ (i j).val * row (L 0) ^ (k-(i j).val)

lemma term_hom (L : RowsAt n m) (i : ExpBox m k) :
    (testTerm L i).IsHomogeneous (m*k) := by
  have he : m*k = ∑ _ : Fin m, k := by simp
  rw [he]
  apply IsHomogeneous.prod
  intro j _
  have hq := ((row_hom (L j.succ)).pow (i j).val).mul ((row_hom (L 0)).pow (k-(i j).val))
  rwa [one_mul,one_mul,Nat.add_sub_of_le (Nat.le_of_lt_succ (i j).isLt)] at hq

def testSum (L : RowsAt n m) (a : ExpBox m k → ℂ) : Pol n :=
  ∑ i, C (a i) * testTerm L i

lemma test_hom (L : RowsAt n m) (a : ExpBox m k → ℂ) :
    (testSum L a).IsHomogeneous (m*k) := by
  apply IsHomogeneous.sum
  intro i _
  simpa only [zero_add] using (isHomogeneous_C _ (a i)).mul (term_hom L i)

lemma term_eval {L : RowsAt n m} {z : Vec n} {v : E m}
    (h : linearProj L z = Fin.cons 1 v) (i : ExpBox m k) :
    eval z (testTerm L i) = ∏ j, v j ^ (i j).val := by
  rw [testTerm,map_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [map_mul,map_pow,map_pow]
  change linearProj L z j.succ ^ _ * linearProj L z 0 ^ _ = _
  rw [h,Fin.cons_zero,Fin.cons_succ,one_pow,mul_one]

lemma test_nondegenerate {L : RowsAt n m} (h : Avoids Y L) (hy : ProjAlg n Y) (hi : irr Y)
    (hm : Incidence.Minimal Y m) {a : ExpBox m k → ℂ} (hq : testSum L a ∈ repIdeal Y) : a = 0 := by
  apply monomials_indep
  intro v
  have hn : (Fin.cons 1 v : Vec m) ≠ 0 := by
    intro he
    simpa using congrFun he 0
  obtain ⟨z,hz,he⟩ := minimal_hits h hy (reps_ne hi) hm _ hn
  have hh := reps_vanish.mp hq z hz
  simpa only [testSum,map_sum,map_mul,eval_C,term_eval he] using hh

def sensor {J : Type} (L : RowsAt n m) (k : ℕ) (z : J → Vec n) :
    (ExpBox m k → ℂ) →ₗ[ℂ] (J → ℂ) where
  toFun a j := eval (z j) (testSum L a)
  map_add' a b := by
    funext j
    simp [testSum,add_mul,Finset.sum_add_distrib]
  map_smul' c a := by
    funext j
    simp [testSum,Finset.mul_sum,mul_assoc]

lemma excess_dimension {L : RowsAt n m} (h : Avoids Y L) (hy : ProjAlg n Y)
    (hi : irr Y) (hm : Incidence.Minimal Y m) (hd : d < m) (hx : IsCompact X) (ha : Atlas n d X) :
    ∃ P : Pol n, P ∈ repIdeal X ∧ P ∉ repIdeal Y ∧ ∃ r, P.IsHomogeneous r := by
  obtain ⟨ι,_,g,hg⟩ := finite_cover hx ha
  obtain ⟨k,J,_,z,hk,hz⟩ := hg.samples hd
  have hlt : Module.finrank ℂ (J → ℂ) < Module.finrank ℂ (ExpBox m k → ℂ) := by
    simpa [Module.finrank_pi_fintype,ExpBox,Fintype.card_fun] using hk
  have hn : LinearMap.ker (sensor L k z) ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hlt
  obtain ⟨a,ha',hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  refine ⟨testSum L a,hz _ (test_hom L a) ?_,fun hq =>
    hne (test_nondegenerate h hy hi hm hq),_,test_hom _ _⟩
  exact fun i => congrFun (LinearMap.mem_ker.mp ha') i

end TeamChow
end

noncomputable section
namespace TeamChow
open OMA.S_wp_hodge_conjecture Set Filter Metric MvPolynomial TeamLoci TeamLoci.Geometry TeamProjective Incidence
open scoped Topology Classical
variable {n d m p : ℕ} {X Y Z : Set (HSpace n)}
variable {I J : Type} [Fintype I] [Fintype J]

omit [Fintype J] in
lemma diff_prod {a : ℝ → ℂ} {w : ℂ} (ha : HasDerivAt a w 0)
    (R : J → ℂ) (s : Finset J) :
    DifferentiableAt ℝ (fun t => ∏ j ∈ s, (a t - R j)) 0 := by
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty]; exact differentiableAt_const _
  | insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact (ha.differentiableAt.sub_const _).mul ih

lemma root_motion {a : ℝ → ℂ} {w : ℂ} (ha : HasDerivAt a w 0)
    (R : J → ℂ) (hi : Function.Injective R) (hr : a 0 ∈ range R)
    (hp : HasDerivAt (fun t => ∏ j, (a t - R j)) 0 0) : w = 0 := by
  obtain ⟨i,he⟩ := hr
  let S := Finset.univ.erase i
  let g (t : ℝ) := ∏ j ∈ S, (a t - R j)
  have hn : g 0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr
    (fun e => (Finset.mem_erase.mp hj).1 (hi (e.symm.trans he.symm)))
  have hg : DifferentiableAt ℝ g 0 := diff_prod ha _ _
  have hh := (ha.sub_const (R i)).fun_mul hg.hasDerivAt
  have h0 : HasDerivAt (fun t => (a t - R i) * g t) 0 0 := by
    apply hp.congr_of_eventuallyEq
    exact Eventually.of_forall fun t => Finset.mul_prod_erase _ (fun j => (a t - R j))
      (Finset.mem_univ i)
  have hw := hh.unique h0
  rw [he,sub_self,zero_mul,add_zero] at hw
  exact (mul_eq_zero.mp hw).resolve_right hn

variable {D : MvPolynomial I ℂ} {P : Fin (m+1) → MvPolynomial I ℂ}
  {R : (I → ℂ) → Fin (m+1) → ℂ}
  {a : ℝ → ℂ} {w : ℂ} {b : ℝ → I → ℂ}

lemma static_coeff (hb : HasDerivAt b 0 0) (q : MvPolynomial I ℂ) :
    HasDerivAt (fun t => eval (b t) q) 0 0 := by
  have hh := ((pol_diff q).differentiableAt.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hb
  rwa [map_zero] at hh

lemma root_static (h : FiniteCover D P R) (ha : HasDerivAt a w 0) (hb : HasDerivAt b 0 0)
    (hd : eval (b 0) D ≠ 0) (hr : ∀ᶠ t in 𝓝 0, a t ∈ range (R (b t))) : w = 0 := by
  apply root_motion ha (R (b 0)) (h.simple _ hd) hr.self_of_nhds
  let g := fun i : Fin (m+1) => fun t : ℝ =>
    (eval (b t) (P i) - eval (b 0) (P i)) * (a t)^i.val
  have hg (i) : HasDerivAt (g i) 0 0 := by
    have hh := ((static_coeff hb (P i)).sub_const (eval (b 0) (P i))).fun_mul
      (ha.fun_pow i.val)
    simpa only [g,sub_self,zero_mul,zero_add] using hh
  have hu : HasDerivAt (fun t => ∑ i, g i t) 0 0 := by
    simpa only [Finset.sum_const_zero] using
      HasDerivAt.fun_sum (u := Finset.univ) (A := g) (A' := fun _ => 0)
        (fun i _ => hg i)
  apply hu.congr_of_eventuallyEq
  filter_upwards [hr] with t ht
  rw [← h.factor,h.root ht]
  simp only [g,sub_mul,Finset.sum_sub_distrib]

def Unramified (V : Set (J → ℂ)) (π : (J → ℂ) → I → ℂ) (x : J → ℂ) : Prop :=
  ∀ (a : ℝ → J → ℂ) (w : J → ℂ), a 0 = x → HasDerivAt a w 0 →
    HasDerivAt (π ∘ a) 0 0 → (∀ᶠ t in 𝓝 0, a t ∈ V) → w = 0

lemma projection_unramified {V : Set (J → ℂ)} {π : (J → ℂ) → I → ℂ}
    (h : Projection V π) :
    ∃ q : MvPolynomial I ℂ, q ≠ 0 ∧ ∀ x, eval (π x) q ≠ 0 → Unramified V π x := by
  choose r D P R hd hf he using fun j => h.roots (MvPolynomial.X j)
  refine ⟨∏ j, D j,Finset.prod_ne_zero_iff.mpr (fun j _ => hd j),
    fun x hx f u h0 ha hb hu => ?_⟩
  rw [map_prod,Finset.prod_ne_zero_iff] at hx
  funext j
  have hh : HasDerivAt (fun t => f t j) (u j) 0 :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℂ) j).hasFDerivAt.comp_hasDerivAt 0 ha
  apply root_static (hf j) hh hb
  · rw [Function.comp_apply,h0]
    exact hx j (Finset.mem_univ _)
  filter_upwards [hu] with t ht
  exact (he j _ _).mpr ⟨f t,ht,rfl,eval_X _⟩

end TeamChow
end

noncomputable section
namespace TeamChow
open OMA.S_wp_hodge_conjecture Set Filter Metric MvPolynomial TeamLoci TeamLoci.Geometry TeamProjective Incidence
open scoped Topology Classical
variable {n d m p : ℕ} {X Y Z : Set (HSpace n)}
section
variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  {s : Set U} {x : U} {f : U → V}

omit [CompleteSpace V] in
lemma drift_bound {r c : ℝ} (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball x r))
    (hb : ∀ y ∈ ball x r, ‖f y‖ ≤ c/4 * r) {p q : U}
    (hp : p ∈ ball x (r/4)) (hq : q ∈ ball x (r/4)) :
    ‖f p - f q‖ ≤ c * ‖p-q‖ := by
  have hs : ball q (r/2) ⊆ ball x r := by
    intro y hy
    rw [mem_ball] at hy hq ⊢
    linarith [dist_triangle y q x]
  have hm : MapsTo f (ball q (r/2)) (closedBall (f q) (c * (r/2))) := by
    intro y hy
    rw [mem_closedBall,dist_eq_norm_sub]
    have hq' := hs (mem_ball_self (half_pos hr))
    linarith [norm_sub_le (f y) (f q),hb y (hs hy),hb q hq']
  have hpq : p ∈ ball q (r/2) := by
    rw [mem_ball] at hp hq ⊢
    linarith [dist_triangle_right p q x]
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hf.mono hs) hm hpq
  rwa [dist_eq_norm_sub,dist_eq_norm_sub,mul_div_cancel_right₀ _ (half_pos hr).ne'] at this

omit [CompleteSpace V] in
lemma strict_holomorphic (hf : DifferentiableOn ℂ f s) (hx : s ∈ 𝓝 x) :
    HasStrictFDerivAt f (fderiv ℂ f x) x := by
  let L := fderiv ℂ f x
  let g := fun y => f y - f x - L (y-x)
  have hg : DifferentiableOn ℂ g s :=
    (hf.sub_const _).sub (L.differentiable.comp_differentiableOn
      (differentiable_id.sub_const x).differentiableOn)
  apply HasStrictFDerivAt.of_isLittleO
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have he : ∀ᶠ y in 𝓝 x, ‖g y‖ ≤ c/4 * ‖y-x‖ :=
    (hf.differentiableAt hx).hasFDerivAt.isLittleO.def (by positivity)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hx he)
  have hb (y) (hy : y ∈ ball x r) : ‖g y‖ ≤ c/4 * r := by
    have h := (hs hy).2
    rw [mem_ball,dist_eq_norm_sub] at hy
    exact le_trans h (mul_le_mul_of_nonneg_left hy.le (by positivity))
  have hU : ball x (r/4) ∈ 𝓝 x := ball_mem_nhds _ (by positivity)
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod hU hU] with v hv
  have hh := drift_bound hr (hg.mono (fun _ hy => (hs hy).1)) hb hv.1 hv.2
  have hu : f v.1 - f v.2 - L (v.1 - v.2) = g v.1 - g v.2 := by
    simp only [g,map_sub]; abel
  exact (congrArg norm hu).le.trans hh

variable [CompleteSpace U] [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]

lemma invert_holomorphic (hf : DifferentiableOn ℂ f s) (hx : s ∈ 𝓝 x)
    (hi : Function.Injective (fderiv ℝ f x))
    (hd : Module.finrank ℂ V ≤ Module.finrank ℂ U) :
    Filter.map f (𝓝 x) = 𝓝 (f x) := by
  have hs := strict_holomorphic hf hx
  rw [((hs.restrictScalars ℝ).hasFDerivAt.fderiv)] at hi
  let L := (fderiv ℂ f x).toLinearMap
  have hL : Function.Injective L := hi
  have he := le_antisymm (LinearMap.finrank_le_finrank_of_injective hL) hd
  have hh : Function.Surjective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hL
  exact hs.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hh)

end

end TeamChow
end

noncomputable section
namespace TeamChow
open OMA.S_wp_hodge_conjecture Set Filter Metric MvPolynomial TeamLoci TeamLoci.Geometry TeamProjective Incidence
open scoped Topology Classical
variable {n d m p : ℕ} {X Y Z : Set (HSpace n)}

def liftCone (g : E d → Vec n) (w : ℂ × E d) := w.1 • g w.2

lemma liftCone_smooth {g : E d → Vec n} {U : Set (E d)} (hh : HolLiftInto X U g) :
    DifferentiableOn ℂ (liftCone g) (Prod.snd ⁻¹' U) :=
by
  have hf : DifferentiableOn ℂ (Prod.fst : ℂ × E d → ℂ) (Prod.snd ⁻¹' U) :=
    differentiable_fst.differentiableOn
  have hg : DifferentiableOn ℂ (g ∘ Prod.snd) (Prod.snd ⁻¹' U : Set (ℂ × E d)) :=
    hh.2.1.comp differentiable_snd.differentiableOn (fun _ h => h)
  exact hf.smul hg

lemma proj_liftCone {g : E d → Vec n} {a : E d} {c : ℂ} (hc : c ≠ 0) :
    projPt ∘ liftCone g =ᶠ[𝓝 (c,a)] (fun u => projPt (g u)) ∘ Prod.snd := by
  filter_upwards [(continuousAt_fst (p := (c,a))).eventually_ne hc] with t ht
  change projPt (t.1 • g t.2) = projPt (g t.2)
  exact TeamProjective.projPt_smul (c := t.1) ht (g t.2)

lemma liftCone_ker_snd {g : E d → Vec n} {U : Set (E d)} (hh : HolLiftInto X U g)
    {a : E d} (ha : a ∈ U) {c : ℂ} (hc : c ≠ 0)
    (hi : Function.Injective (fderiv ℝ (fun u => projPt (g u)) a))
    {v : ℂ × E d} (hv : fderiv ℝ (liftCone g) (c,a) v = 0) : v.2 = 0 := by
  have hs : DifferentiableAt ℝ (liftCone g) (c,a) :=
    ((liftCone_smooth hh).differentiableAt
      (continuousAt_snd.preimage_mem_nhds (hh.1.mem_nhds ha))).restrictScalars ℝ
  have hp : DifferentiableAt ℝ projPt (liftCone g (c,a)) :=
    (Route04.Segre.contDiffAt_projPt (smul_ne_zero hc (hh.2.2 a ha).1) 1).differentiableAt one_ne_zero
  have he := proj_liftCone (g := g) (a := a) hc
  have hd := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) v
  rw [fderiv_comp _ hp hs,fderiv_comp _ (Route04.Segre.hol_differentiable hh ha)
    differentiableAt_snd,ContinuousLinearMap.comp_apply,hv,map_zero,
    ContinuousLinearMap.comp_apply,fderiv_snd] at hd
  exact hi (hd.symm.trans (map_zero _).symm)

lemma liftCone_inj {g : E d → Vec n} {U : Set (E d)} (hh : HolLiftInto X U g)
    {a : E d} (ha : a ∈ U) {c : ℂ} (hc : c ≠ 0)
    (hi : Function.Injective (fderiv ℝ (fun u => projPt (g u)) a)) :
    Function.Injective (fderiv ℝ (liftCone g) (c,a)) := by
  have h : DifferentiableAt ℝ g a :=
    (hh.2.1.differentiableAt (hh.1.mem_nhds ha)).restrictScalars ℝ
  have hd₁ : DifferentiableAt ℝ Prod.fst (c,a) := differentiableAt_fst
  have hd₂ : DifferentiableAt ℝ Prod.snd (c,a) := differentiableAt_snd
  have hg : DifferentiableAt ℝ (g ∘ Prod.snd) (c,a) := h.comp _ hd₂
  apply (LinearMap.ker_eq_bot (f := (fderiv ℝ (liftCone g) (c,a)).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  change (fderiv ℝ (liftCone g) (c,a)) v = 0 at hv
  have hu : v.2 = 0 := liftCone_ker_snd hh ha hc hi hv
  change (fderiv ℝ ((Prod.fst : ℂ × E d → ℂ) • (g ∘ Prod.snd)) (c,a)) v = 0 at hv
  rw [fderiv_smul hd₁ hg,fderiv_fst,
    fderiv_comp _ h differentiableAt_snd,fderiv_snd,add_apply,
    smul_apply,ContinuousLinearMap.comp_apply,
    show (ContinuousLinearMap.snd ℝ ℂ (E d)) v = v.2 from rfl,hu,map_zero,smul_zero,zero_add,
    ContinuousLinearMap.smulRight_apply] at hv
  exact Prod.ext ((smul_eq_zero.mp hv).resolve_right (hh.2.2 a ha).1) hu

lemma liftCone_chart (ha : Atlas n d X) {z : Vec n} (hz : z ∈ reps X) :
    ∃ (F : ℂ × E d → Vec n) (w : ℂ × E d) (s : Set (ℂ × E d)),
      F w = z ∧ s ∈ 𝓝 w ∧ DifferentiableOn ℂ F s ∧
      (∀ᶠ u in 𝓝 w, F u ∈ reps X) ∧ Function.Injective (fderiv ℝ F w) := by
  obtain ⟨U,_,g,_,hh,_,hv,he,_,_,hi⟩ := ha _ hz.2
  obtain ⟨u,hu,he⟩ := (show projPt z ∈ (fun u => projPt (g u)) '' U by
    rw [he]; exact ⟨hz.2,hv⟩)
  obtain ⟨c,hc,hz'⟩ := TeamLoci.same_ray (hh.2.2 _ hu).1 he
  have hU : Prod.snd ⁻¹' U ∈ 𝓝 (c,u) := continuousAt_snd.preimage_mem_nhds (hh.1.mem_nhds hu)
  refine ⟨liftCone g,(c,u),Prod.snd ⁻¹' U,hz'.symm,hU,liftCone_smooth hh,?_,
    liftCone_inj hh hu hc (hi u hu)⟩
  filter_upwards [(continuousAt_fst (p := (c,u))).eventually_ne hc,hU] with w hw hw'
  exact reps_smul (hh.2.2 _ hw') hw

lemma proj_diff (L : RowsAt n m) : Differentiable ℂ (linearProj L) :=
  differentiable_pi.mpr fun j => pol_diff (row (L j))

lemma projected_inj {V : Set (Vec n)} {L : RowsAt n m} {F : ℂ × E d → Vec n}
    {w : ℂ × E d} (hd : DifferentiableAt ℝ F w)
    (hu : Unramified V (linearProj L) (F w))
    (hm : ∀ᶠ u in 𝓝 w, F u ∈ V) (hi : Function.Injective (fderiv ℝ F w)) :
    Function.Injective (fderiv ℝ (linearProj L ∘ F) w) := by
  apply (LinearMap.ker_eq_bot (f := (fderiv ℝ (linearProj L ∘ F) w).toLinearMap)).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  change (fderiv ℝ (linearProj L ∘ F) w) v = 0 at hv
  apply hi
  rw [map_zero]
  let f := fun t : ℝ => w + t • v
  have hf : HasDerivAt f v 0 := by
    simpa only [f,id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add w
  have he : f 0 = w := by simp [f]
  refine hu (F ∘ f) _ (congrArg F he) ?_ ?_ ?_
  · apply HasFDerivAt.comp_hasDerivAt _ _ hf
    rw [he]; exact hd.hasFDerivAt
  · rw [← hv,← Function.comp_assoc]
    apply HasFDerivAt.comp_hasDerivAt _ _ hf
    rw [he]
    exact (((proj_diff L).differentiableAt.restrictScalars ℝ).comp w hd).hasFDerivAt
  have ht := hf.continuousAt.tendsto
  rw [he] at ht
  exact ht.eventually hm

lemma projected_open {V : Set (Vec n)} {L : RowsAt n m} {F : ℂ × E d → Vec n}
    {w : ℂ × E d} {s : Set (ℂ × E d)} (hs : s ∈ 𝓝 w) (hd : DifferentiableOn ℂ F s)
    (hu : Unramified V (linearProj L) (F w)) (hm : ∀ᶠ u in 𝓝 w, F u ∈ V)
    (hi : Function.Injective (fderiv ℝ F w)) (hle : m ≤ d) :
    Filter.map (linearProj L ∘ F) (𝓝 w) = 𝓝 (linearProj L (F w)) := by
  refine invert_holomorphic ((proj_diff L).comp_differentiableOn hd) hs
    (projected_inj ((hd.differentiableAt hs).restrictScalars ℝ) hu hm hi) ?_
  simpa [E,Vec,Module.finrank_pi_fintype,Module.finrank_prod,add_comm] using hle

end TeamChow
end

noncomputable section
namespace TeamChow
open OMA.S_wp_hodge_conjecture Set Filter Metric MvPolynomial TeamLoci TeamLoci.Geometry TeamProjective Incidence
open scoped Topology Classical
variable {n d m p : ℕ} {X Y Z : Set (HSpace n)}

variable {B : Set (HSpace n)}

lemma patch_open {L : RowsAt n m} {z : Vec n} (ha : Atlas n d X) (hle : m ≤ d)
    (hs : X \ B ⊆ Y) (hb : ProjAlg n B) (hz : z ∈ reps X) (hzb : projPt z ∉ B)
    (hu : Unramified (repCone Y) (linearProj L) z)
    (hi : NearInjective (repCone Y) (linearProj L) z) :
    ∀ᶠ u in 𝓝 z, u ∈ repCone Y → projPt u ∈ X := by
  obtain ⟨F,w,s,rfl,hs',hd,hx,hfi⟩ := liftCone_chart ha hz
  have hcF := (hd.differentiableAt hs').continuousAt
  have hproj := continuousOn_projPt.continuousAt
    ((isOpen_ne_fun continuous_id continuous_const).mem_nhds hz.1)
  have hn : ∀ᶠ u in 𝓝 w, projPt (F u) ∉ B :=
    (hproj.comp hcF).tendsto.eventually
      ((Route04.Tube.compact hb).isClosed.isOpen_compl.eventually_mem hzb)
  have hcone : ∀ᶠ u in 𝓝 w, F u ∈ repCone Y := by
    filter_upwards [hx,hn] with u h hu
    exact mem_cone ⟨h.1,hs ⟨h.2,hu⟩⟩
  obtain ⟨W,hW,hw⟩ := hi
  have he := projected_open hs' hd hu hcone hfi hle
  have hv : ∀ᶠ v in 𝓝 (linearProj L (F w)), ∃ t, F t ∈ repCone Y ∩ W ∧
      F t ∈ reps X ∧ linearProj L (F t) = v := by
    rw [← he]
    apply eventually_map.mpr
    filter_upwards [hcone,hx,hcF.preimage_mem_nhds hW] with t ht htx htw
    exact ⟨t,⟨ht,htw⟩,htx,rfl⟩
  filter_upwards [hW,((proj_diff L).continuous.continuousAt (x := F w)).tendsto.eventually hv]
    with u hu h
  obtain ⟨t,ht,htx,he'⟩ := h
  intro hy
  rw [← hw ht ⟨hy,hu⟩ he']
  exact htx.2

lemma active_open {L : RowsAt n m} {D R : Pol m} (ha : Atlas n d X) (hle : m ≤ d)
    (hs : X \ B ⊆ Y) (hb : ProjAlg n B)
    (hu : ∀ z, eval (linearProj L z) D ≠ 0 → Unramified (repCone Y) (linearProj L) z)
    (hr : ∀ z ∈ repCone Y, eval (linearProj L z) R ≠ 0 →
      NearInjective (repCone Y) (linearProj L) z)
    {x : HSpace n} (h : x ∈ active Y L (D * R)) (hx : x ∈ X) (hxb : x ∉ B) :
    ∀ᶠ y in 𝓝 x, y ∈ active Y L (D * R) → y ∈ X := by
  obtain ⟨z,⟨hz,hl,hd⟩,rfl⟩ := h
  rw [map_mul] at hd
  have h' := patch_open ha hle hs hb ⟨hz.1,hx⟩ hxb
    (hu z (left_ne_zero_of_mul hd)) (hr z (mem_cone hz) (right_ne_zero_of_mul hd))
  let c := linearProj L z 0
  have ht := (normalizeAt_cont c hz.1 hl).tendsto
  have hnorm : normalizeAt (L 0) c (projPt z) = z := by
    erw [normalizeAt_eq c hz.1 hl,div_self hl,one_smul]
  rw [hnorm] at ht
  filter_upwards [ht.eventually h'] with y hy
  intro hya
  obtain ⟨he,he',_⟩ := active_normalized hl hya
  rw [← he']
  exact hy he

lemma propagate {S : Set (HSpace n)} (h : IsPreconnected S) (hx : IsClosed X)
    (hne : (S ∩ X).Nonempty)
    (ho : ∀ x ∈ S, x ∈ X → ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ X) : S ⊆ X := by
  have hs : S ⊆ X ∪ closure (S \ X) := by
    intro x h
    exact or_iff_not_imp_left.mpr fun hn => subset_closure ⟨h,hn⟩
  have hn : ∀ x ∈ S, x ∈ X → x ∉ closure (S \ X) := by
    intro x hs' hx' hc
    obtain ⟨y,⟨hy,hy'⟩,he⟩ := ((mem_closure_iff_frequently.mp hc).and_eventually
      (ho x hs' hx')).exists
    exact hy' (he hy)
  have hd : S ∩ (X ∩ closure (S \ X)) = ∅ := by
    exact eq_empty_of_forall_notMem fun x h => hn x h.1 h.2.1 h.2.2
  obtain ⟨x,hxs,hxx⟩ := hne
  exact (isPreconnected_iff_subset_of_disjoint_closed.mp h X _ hx isClosed_closure hs hd).resolve_right
    fun hc => hn x hxs hxx (hc hxs)

-- Adapted from PR 411709, Apache-2.0.
lemma dense_complement (hy : ProjAlg n Y) (hi : irr Y) (hz : ProjAlg n Z)
    (hs : ¬ Y ⊆ Z) : Y ⊆ closure (Y \ Z) := by
  obtain ⟨x,hx,hxz⟩ := Set.not_subset.mp hs
  rw [← reps_image hy] at hx
  obtain ⟨z,hw,rfl⟩ := hx
  obtain ⟨S,_,he⟩ := reps_eqns hz
  rw [he _ hw.1] at hxz
  push Not at hxz
  obtain ⟨q,hq,hne⟩ := hxz
  obtain ⟨i,hu⟩ := Function.ne_iff.mp hw.1
  let r := MvPolynomial.X i * q
  have hn : ∃ w ∈ zeroLocus ℂ (vanishingIdeal ℂ (reps Y)), eval w r ≠ 0 :=
    ⟨z,mem_cone hw,by rw [show r = _ from rfl,map_mul,eval_X]; exact mul_ne_zero hu hne⟩
  have hs' : projPt '' principalPatch (vanishingIdeal ℂ (reps Y)) r ⊆ Y \ Z := by
    rintro _ ⟨w,⟨hw',hr⟩,rfl⟩
    unfold r at hr
    rw [map_mul,eval_X] at hr
    have hw0 : w ≠ 0 := fun h => left_ne_zero_of_mul hr (congrFun h i)
    exact ⟨(of_reps hy hw' hw0).2,fun h => right_ne_zero_of_mul hr ((he w hw0).mp h q hq)⟩
  intro x hx
  rw [← reps_image hy] at hx
  obtain ⟨w,hw',rfl⟩ := hx
  have hct := continuousOn_projPt.continuousAt
    ((isOpen_ne_fun continuous_id continuous_const).mem_nhds hw'.1)
  exact closure_mono hs' (hct.continuousWithinAt.mem_closure_image
    ((principal_connected hi hn).2 (mem_cone hw')))


lemma low_dimension {L : RowsAt n m} (h : Avoids Y L) (hy : ProjAlg n Y)
    (hi : irr Y) (hm : Incidence.Minimal Y m) (hle : m ≤ d) (hx : IsCompact X) (ha : Atlas n d X)
    (hb : ProjAlg n B) (hs : X \ B ⊆ Y) (hn : (X \ B).Nonempty) :
    Y ⊆ X ∨ ∃ Z ⊂ Y, ProjAlg n Z ∧ X \ B ⊆ Z := by
  obtain ⟨hp,_⟩ := cone_projection h hy hi hm
  obtain ⟨D,hd,hu⟩ := projection_unramified hp
  obtain ⟨R,hr,hr'⟩ := regular_projection hp
  let U := active Y L (D * R)
  let T := (Y \ U) ∪ (Y ∩ B)
  have hA : ProjAlg n (Y \ U) := active_alg hy hp
  have hT := union_alg hA (inter_alg hy hb)
  have hty : T ⊂ Y := by
    obtain ⟨x,hx'⟩ := active_nonempty h hy hi hm (mul_ne_zero hd hr)
    obtain ⟨y,hy'⟩ := hn
    refine ⟨union_subset sdiff_subset inter_subset_left,fun e => ?_⟩
    rcases irr_in_union hy hi hA (inter_alg hy hb) e with he|he
    · exact (he (active_sub hx')).2 hx'
    exact hy'.2 (he (hs hy')).2
  by_cases hh : X \ B ⊆ T
  · exact Or.inr ⟨T,hty,hT,hh⟩
  left
  obtain ⟨x,hxs,hxt⟩ := Set.not_subset.mp hh
  have hsub : Y \ T ⊆ U :=
    fun _ h' => by_contra fun e => h'.2 (Or.inl ⟨h'.1,e⟩)
  apply (dense_complement hy hi hT hty.2).trans
  apply closure_minimal _ hx.isClosed
  apply propagate (irreducible_open hy hi hT hty) hx.isClosed ⟨x,⟨hs hxs,hxt⟩,hxs.1⟩
  intro y hy' hyx
  have ny : y ∉ B := fun e => hy'.2 (Or.inr ⟨hy'.1,e⟩)
  filter_upwards [active_open ha hle hs hb hu hr' (hsub hy') hyx ny] with z hz
  exact fun hz' => hz (hsub hz')

end TeamChow
end

noncomputable section
namespace TeamChow
open OMA.S_wp_hodge_conjecture Set Filter Metric MvPolynomial TeamLoci TeamLoci.Geometry TeamProjective Incidence
open scoped Topology Classical
variable {n d m p : ℕ} {X Y Z : Set (HSpace n)}

lemma small_total (hy : ProjAlg n Y) : SmallSupport n n Y := by
  refine ⟨hy,fun i j => if i = j then 1 else 0,fun z hz _ => ?_⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  exact ⟨i,by simpa using hi⟩

lemma dichotomy {B : Set (HSpace n)} (hy : ProjAlg n Y)
    (hi : irr Y) (hx : IsCompact X) (ha : Atlas n d X)
    (hb : ProjAlg n B) (hs : X \ B ⊆ Y) (hn : (X \ B).Nonempty) :
    Y ⊆ X ∨ ∃ Z ⊂ Y, ProjAlg n Z ∧ X \ B ⊆ Z := by
  obtain ⟨m,_,hm,L,hL⟩ := minimal_dimension (small_total hy)
  rcases le_or_gt m d with h|h
  · exact low_dimension hL hy hi hm h hx ha hb hs hn
  obtain ⟨P,hxP,hyP,r,hr⟩ := excess_dimension hL hy hi hm h hx ha
  refine Or.inr ⟨_,projectiveCut_strict hyP,projectiveCut_alg hy P,fun x hxs => ?_⟩
  refine ⟨hs hxs,fun z hz e t => ?_⟩
  rw [scale_eval hr,reps_vanish.mp hxP _ ⟨hz,e.symm ▸ hxs.1⟩,mul_zero]

def Envelopes (X Y : Set (HSpace n)) : Prop :=
  ∀ B, ProjAlg n B → X \ B ⊆ Y → ∃ W, ProjAlg n W ∧ X \ B ⊆ W ∧ W ⊆ X

lemma envelope_step (hx : IsCompact X) (ha : Atlas n d X)
    (Y : Set (HSpace n)) (hy : ProjAlg n Y)
    (ih : ∀ Z ⊂ Y, ProjAlg n Z → Envelopes X Z) : Envelopes X Y := by
  intro B hb hs
  rcases eq_empty_or_nonempty (X \ B) with he|hn
  · exact ⟨∅,empty_alg _,he.subset,empty_subset _⟩
  by_cases hi : irr Y
  · rcases dichotomy hy hi hx ha hb hs hn with h|⟨Z,hz,hz',h⟩
    · exact ⟨Y,hy,hs,h⟩
    exact ih Z hz hz' B hb h
  obtain ⟨U,V,hu,hv,su,sv,he⟩ := split_reducible hy (hn.mono hs) hi
  rw [he] at hs
  obtain ⟨A,hA,sa,sax⟩ := ih U su hu _ (union_alg hb hv) (by
    rintro x ⟨hx',hn'⟩
    exact (hs ⟨hx',fun e => hn' (Or.inl e)⟩).resolve_right fun e => hn' (Or.inr e))
  obtain ⟨C,hC,sc,scx⟩ := ih V sv hv _ (union_alg hb hA) (by
    rintro x ⟨hx',hn'⟩
    by_contra e
    exact hn' (Or.inr (sa ⟨hx',fun h => h.elim (fun b => hn' (Or.inl b)) e⟩)))
  refine ⟨_,union_alg hA hC,?_,union_subset sax scx⟩
  rintro x ⟨hxx,hxb⟩
  exact or_iff_not_imp_left.mpr fun e => sc ⟨hxx,fun h => h.elim hxb e⟩

theorem algebraic (hd : IsCompact X) (ha : Atlas n d X) : ProjAlg n X := by
  have hs : X \ ∅ ⊆ Route04.Flags.ambient n := by
    rintro x ⟨hx,_⟩
    obtain ⟨U,_,g,_,hh,_,hv,he,_,_,_⟩ := ha _ hx
    obtain ⟨u,hu,e⟩ := (show x ∈ (fun u => projPt (g u)) '' U by
      rw [he]; exact ⟨hx,hv⟩)
    exact ⟨_,(hh.2.2 u hu).1,e⟩
  obtain ⟨W,hw,h,h'⟩ := proj_induction (Envelopes X) (envelope_step hd ha) _
    (Route04.Flags.alg_ambient n) _ (empty_alg n) hs
  rw [sdiff_empty] at h
  exact (Subset.antisymm h' h) ▸ hw

end TeamChow
end

noncomputable section
namespace CoverGraph
open OMA.S_wp_hodge_conjecture MvPolynomial Set TeamLoci TeamProjective Incidence
open scoped Classical Topology BigOperators
variable {l k N M B : ℕ} {D : Set (HSpace l)} {v : HSpace l → HSpace N}
variable (e : Fin (M+1) ≃ Fin (l+1) × Fin (N+1))

def segreMap (v : HSpace l → HSpace N) (y : HSpace l) : HSpace M :=
  fun a => y ((e a.1).1,(e a.2).1) * v y ((e a.1).2,(e a.2).2)

def forget : C(HSpace M,HSpace l) :=
  ⟨fun x a => ∑ j, x (e.symm (a.1,j),e.symm (a.2,j)),by fun_prop⟩

lemma forget_segre (hv : ∀ y ∈ D, ∃ z, z ≠ 0 ∧ projPt z = v y) (y : HSpace l) (hy : y ∈ D) :
    forget e (segreMap e v y) = y := by
  obtain ⟨z,hz,he⟩ := hv y hy
  funext a
  change (∑ j, segreMap e v y (e.symm (a.1,j),e.symm (a.2,j))) = y a
  simp only [segreMap,e.apply_symm_apply,← he,← Finset.mul_sum,R03Orbit.trace_point hz,mul_one]

end CoverGraph
end

noncomputable section
namespace GC.Alg
open Set Filter Metric
open scoped Topology Classical
variable {r m : ℕ} {s : Finset (N r)} {p q : E r}

abbrev Im (p : E r) := LinearMap.range p.toLinearMap
abbrev Frame (s : Finset (N r)) (p : E r) := Col s ≃ₗ[ℂ] ↥(Im p)
def dim (p : E r) := Module.finrank ℂ ↥(Im p)

def raiseTo (p q : E r) : Im p →ₗ[ℂ] Im q :=
  q.toLinearMap.rangeRestrict.comp (Im p).subtype

lemma inj_on_image {A B : E r} (hA : A * p = p) (h : ‖A - B‖ < 1) :
    Function.Injective (B.toLinearMap.comp (Im p).subtype) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨w,x,rfl⟩ hw
  by_contra e
  have hn : p x ≠ 0 := fun e' => e (Subtype.ext e')
  have hB : B (p x) = 0 := hw
  have ha : A (p x) = p x := DFunLike.congr_fun hA x
  have hle := (A - B).le_opNorm (p x)
  rw [sub_apply,ha,hB,sub_zero] at hle
  have hh := mul_lt_mul_of_pos_right h (norm_pos_iff.mpr hn)
  rw [one_mul] at hh
  exact (not_lt.mpr hle) hh

lemma near_inj (hp : p * p = p) (h : ‖p - q‖ < 1) :
    Function.Injective (raiseTo p q) :=
  fun _ _ he => inj_on_image hp h (congrArg Subtype.val he)

lemma near_dim (hp : p * p = p) (hq : q * q = q) (h : ‖p - q‖ < 1) :
    dim p = dim q := by
  refine le_antisymm (LinearMap.finrank_le_finrank_of_injective (near_inj hp h))
    (LinearMap.finrank_le_finrank_of_injective (near_inj hq ?_))
  rwa [norm_sub_rev]

lemma near_bij (hp : p * p = p) (hq : q * q = q) (h : ‖p - q‖ < 1) :
    Function.Bijective (raiseTo p q) :=
  ⟨near_inj hp h,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (near_dim hp hq h)).mp (near_inj hp h)⟩

section
variable {T : Type} [TopologicalSpace T] {X : Set T} {F : T → E r}

lemma constant_dim (hc : IsPreconnected X) (hf : Continuous F)
    (hp : ∀ x ∈ X, F x * F x = F x) {x y : T} (hx : x ∈ X) (hy : y ∈ X) :
    dim (F x) = dim (F y) := by
  refine hc.constant (f := fun x => dim (F x)) ?_ hx hy
  intro a ha
  refine ContinuousWithinAt.congr_of_eventuallyEq (continuousWithinAt_const (b := dim (F a))) ?_ rfl
  filter_upwards [self_mem_nhdsWithin,
    (hf.continuousWithinAt (x := a)).preimage_mem_nhdsWithin
      (ball_mem_nhds _ zero_lt_one)] with b hb h
  exact near_dim (hp b hb) (hp a ha) (by rwa [mem_preimage,mem_ball,dist_eq_norm_sub] at h)

lemma frames (hc : IsPreconnected X) (hf : Continuous F)
    (hp : ∀ x ∈ X, F x * F x = F x) {x : T} (hx : x ∈ X) (b : Frame s (F x)) :
    ∀ y ∈ X, Nonempty (Frame s (F y)) := by
  intro y hy
  exact ⟨b.trans (LinearEquiv.ofFinrankEq _ _ (constant_dim hc hf hp hx hy))⟩

end

end GC.Alg
end

noncomputable section
namespace GC.Alg
open Set Filter Metric
open scoped Topology Classical
variable {r m : ℕ} {s : Finset (N r)} {p q : E r}

def cols (b : Frame s p) := (Im p).subtype.comp b.toLinearMap

def recover (b : Frame s p) := b.symm.toLinearMap.comp p.toLinearMap.rangeRestrict

abbrev Probe (s : Finset (N r)) := L r →ₗ[ℂ] Col s

def determinantVec (A : N m → Probe s) (b : Col s →ₗ[ℂ] L r) : N m → ℂ :=
  fun i => LinearMap.det ((A i).comp b)

lemma det_iff (u : Col s →ₗ[ℂ] Col s) :
    LinearMap.det u ≠ 0 ↔ Function.Bijective u := by
  rw [← Module.End.isUnit_iff,LinearMap.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]

lemma determinant_recover (b : Frame s p) (c : Frame s q)
    (hp : p * p = p) (hq : q * q = q) (h : ‖q - p‖ < 1) :
    LinearMap.det ((recover b).comp (cols c)) ≠ 0 :=
  (det_iff _).mpr (b.symm.bijective.comp ((near_bij hq hp h).comp c.bijective))

lemma determinant_chart (b : Frame s p) (g : E r) :
    LinearMap.det ((rows g s).toLinearMap.comp (cols b)) ≠ 0 ↔ Function.Bijective (minor g s p) :=
  (det_iff _).trans (Function.Bijective.of_comp_iff (minor g s p) b.bijective)

lemma determinant_rescale (A : N m → Probe s) (b c : Frame s p) :
    ∃ t : ℂ, t ≠ 0 ∧ determinantVec A (cols c) = t • determinantVec A (cols b) := by
  let B := c.trans b.symm
  refine ⟨LinearMap.det B.toLinearMap,(det_iff _).mpr B.bijective,?_⟩
  funext i
  have h : (A i).comp (cols c) = ((A i).comp (cols b)).comp B.toLinearMap := by
    ext x
    simp only [B,cols,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply]
  rw [determinantVec,h,LinearMap.det_comp,Pi.smul_apply,smul_eq_mul,mul_comm]
  rfl

lemma deform_cols (b : Frame s p) (c : Frame s q) (A B : E r)
    (ha : A * p = p) (hh : ‖A - B‖ < 1) (hb : q * B = B) :
    ∃ b' : Frame s q, B.toLinearMap.comp (cols b) = cols b' := by
  let T := (B.toLinearMap.comp (cols b)).codRestrict (Im q)
    (fun x => ⟨B (cols b x), DFunLike.congr_fun hb (cols b x)⟩)
  have hi : Function.Injective T := fun _ _ h' =>
    b.injective (inj_on_image ha hh (congrArg Subtype.val h'))
  have ht : Function.Bijective T := ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank c.finrank_eq).mp hi⟩
  exact ⟨LinearEquiv.ofBijective T ht,rfl⟩

section
variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U] {W : Set U}

lemma diff_prod {ι : Type} (t : Finset ι) (f : ι → U → ℂ)
    (h : ∀ i, DifferentiableOn ℂ (f i) W) :
    DifferentiableOn ℂ (fun y => ∏ i ∈ t, f i y) W := by
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (differentiableOn_const
      (𝕜 := ℂ) (s := W) (c := (1:ℂ)))
  | @insert a t ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a).mul ih

lemma differentiable_det {T : U → Col s →ₗ[ℂ] Col s}
    (h : ∀ v, DifferentiableOn ℂ (fun y => T y v) W) :
    DifferentiableOn ℂ (fun y => LinearMap.det (T y)) W := by
  simp only [← LinearMap.det_toMatrix',Matrix.det_apply',LinearMap.toMatrix'_apply]
  apply DifferentiableOn.fun_sum
  intro σ _
  apply DifferentiableOn.const_mul
  apply diff_prod
  intro i
  exact differentiableOn_pi.mp (h _) _

lemma determinant_smooth (A : N m → Probe s) (b : Frame s p) {S : U → E r}
    (hs : DifferentiableOn ℂ S W) :
    DifferentiableOn ℂ (fun y => determinantVec A ((S y).toLinearMap.comp (cols b))) W := by
  apply differentiableOn_pi.mpr
  intro i
  apply differentiable_det
  intro v
  exact ((A i).toContinuousLinearMap.differentiable.comp_differentiableOn
    (hs.clm_apply (differentiableOn_const (c := cols b v))))

end

end GC.Alg
end

noncomputable section
namespace GC.Alg
open OMA.S_wp_hodge_conjecture Set Filter Metric TeamLoci TeamProjective Incidence CoverGraph
open scoped Topology Classical
variable {n d r m a : ℕ} {X : Set (HSpace n)} {s : Finset (N r)} {p q : E r}

variable {F : HSpace n → E r}

def Covers (F : HSpace n → E r) (X : Set (HSpace n)) (A : N m → Probe s) :=
  ∀ x ∈ X, ∀ b : Frame s (F x), determinantVec A (cols b) ≠ 0

lemma select_probes (hx : IsCompact X) (hf : Continuous F) (hp : ∀ x ∈ X, F x * F x = F x)
    (h : ∀ x ∈ X, Nonempty (Frame s (F x))) (g : E r) :
    ∃ m, ∃ A : N m → Probe s, A 0 = (rows g s).toLinearMap ∧ Covers F X A := by
  obtain ⟨t,ht,hsub⟩ := hx.elim_nhds_subcover (fun x => F ⁻¹' ball (F x) 1)
    (fun x _ => hf.continuousAt.preimage_mem_nhds (ball_mem_nhds _ zero_lt_one))
  let e := Fintype.equivFin ↥t
  let D : ↥t → Probe s := fun i => recover (Classical.choice (h i.val (ht _ i.property)))
  let A : N (Fintype.card ↥t) → Probe s := Fin.cases (rows g s).toLinearMap (D ∘ e.symm)
  refine ⟨_,A,rfl,fun x hx' b hn => ?_⟩
  obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (hsub hx')
  obtain ⟨hyt,hxy⟩ := Set.mem_iUnion.mp hy
  let i : ↥t := ⟨y,hyt⟩
  have he : A (e i).succ = D i := by simp only [A,Fin.cases_succ,Function.comp_apply,
    Equiv.symm_apply_apply]
  have hz := congrFun hn (e i).succ
  rw [determinantVec,he] at hz
  exact determinant_recover _ b (hp y (ht _ hyt)) (hp _ hx') (by
    rwa [mem_preimage,mem_ball,dist_eq_norm_sub] at hxy) hz

def vector (A : N m → Probe s) (p : E r) : Vec m :=
  if h : Nonempty (Frame s p) then determinantVec A (cols (Classical.choice h)) else 0

def line (A : N m → Probe s) (F : HSpace n → E r) (x : HSpace n) : HSpace m :=
  projPt (vector A (F x))

lemma line_eq (A : N m → Probe s) {x : HSpace n} (b : Frame s (F x)) :
    line A F x = projPt (determinantVec A (cols b)) := by
  rw [line,vector,dif_pos (show Nonempty (Frame s (F x)) from ⟨b⟩)]
  obtain ⟨t,ht,e⟩ := determinant_rescale A b (Classical.choice (show Nonempty (Frame s (F x)) from ⟨b⟩))
  rw [e,projPt_smul ht]

lemma line_in_chart {A : N m → Probe s} (hc : Covers F X A) {g : E r}
    (ha : A 0 = (rows g s).toLinearMap) {x : HSpace n} (hx : x ∈ X)
    (hp : F x ∈ Gr r) (b : Frame s (F x)) :
    line A F x (0,0) = 0 ↔ F x ∉ chart g s := by
  rw [line_eq A b,Route04.Flags.diag_zero (hc x hx b)]
  rw [determinantVec,ha]
  exact ⟨fun h e => (determinant_chart b g).mpr e.2 h,
    fun h => by_contra fun e => h ⟨hp,(determinant_chart b g).mp e⟩⟩

def HolImage (d : ℕ) (X : Set (HSpace n)) (F : HSpace n → E r) :=
  ∀ U g, HolLiftInto X (d:=d) U g → ∀ a∈U,
    ∃ W, IsOpen W ∧ a∈W ∧ W ⊆ U ∧ ∃ S : HChartSpace d → E r,
      DifferentiableOn ℂ S W ∧ ∀ z∈W,
        let p := F (projPt (g z))
        p * S z=S z ∧ S z * p=p

def HolLine (d : ℕ) (X : Set (HSpace n)) (v : HSpace n → HSpace m) :=
  ∀ U g, HolLiftInto X (d:=d) U g → ∀ a∈U,
    ∃ W, IsOpen W ∧ a∈W ∧ W ⊆ U ∧ ∃ f : HChartSpace d → Vec m,
      DifferentiableOn ℂ f W ∧ ∀ z∈W, f z ≠ 0 ∧ projPt (f z) = v (projPt (g z))

lemma line_hol {A : N m → Probe s} (hc : Covers F X A)
    (h : ∀ x ∈ X, Nonempty (Frame s (F x))) (hf : HolImage d X F) :
    HolLine d X (line A F) := by
  intro U g hg a ha
  obtain ⟨W,hw,ha',hu,S,hS,he⟩ := hf _ _ hg a ha
  obtain ⟨b⟩ := h _ (hg.2.2 a ha).2
  let V := W ∩ S ⁻¹' ball (S a) 1
  have hV : IsOpen V := hS.continuousOn.isOpen_inter_preimage hw isOpen_ball
  refine ⟨V,hV,⟨ha',mem_ball_self zero_lt_one⟩,fun _ h' => hu h'.1,_,
    (determinant_smooth A b hS).mono inter_subset_left,?_⟩
  intro y hy
  have hx := (hg.2.2 _ (hu hy.1)).2
  obtain ⟨c⟩ := h _ hx
  have hn : ‖S a - S y‖ < 1 := by rw [norm_sub_rev,← dist_eq_norm_sub]; exact hy.2
  obtain ⟨c',e⟩ := deform_cols b c _ _ (he _ ha').2 hn (he _ hy.1).1
  rw [e]
  exact ⟨hc _ hx c',(line_eq A c').symm⟩

end GC.Alg
end

noncomputable section
namespace GC.Alg
open OMA.S_wp_hodge_conjecture Set Filter Metric TeamLoci TeamProjective Incidence CoverGraph
open scoped Topology Classical
variable {n d r m a : ℕ} {X : Set (HSpace n)} {s : Finset (N r)} {p q : E r}

structure LineChart (d : ℕ) (X : Set (HSpace n)) (v : HSpace n → HSpace m)
    (x : HSpace n) where
  U : Set (HChartSpace d)
  V : Set (HSpace n)
  g : HChartSpace d → Vec n
  h : HSpace n → HChartSpace d
  f : HChartSpace d → Vec m
  hol : HolLiftInto X U g
  op : IsOpen V
  mem : x ∈ V
  image : (fun t => projPt (g t)) '' U = X ∩ V
  cont : ContinuousOn h (X ∩ V)
  left : ∀ t ∈ U, h (projPt (g t)) = t
  inj : ∀ t ∈ U, Function.Injective (fderiv ℝ (fun u => projPt (g u)) t)
  smooth : DifferentiableOn ℂ f U
  rep : ∀ t ∈ U, f t ≠ 0 ∧ projPt (f t) = v (projPt (g t))

variable {v : HSpace n → HSpace m} {x : HSpace n}

lemma chart_exists (hs : SmoothProj n d X) (hv : HolLine d X v) (hx : x ∈ X) :
    Nonempty (LineChart d X v x) := by
  obtain ⟨U,V,g,h,hg,hV,hxv,he,hc,hl,hi⟩ := hs.2.2 x hx
  have hh {y} (hy : y ∈ X ∩ V) : h y ∈ U ∧ projPt (g (h y)) = y := by
    rw [← he] at hy
    obtain ⟨t,ht,rfl⟩ := hy
    rw [hl _ ht]
    exact ⟨ht,rfl⟩
  obtain ⟨W,hW,ha,hu,f,hf,hr⟩ := hv _ _ hg _ (hh ⟨hx,hxv⟩).1
  have hm : h ⁻¹' W ∈ 𝓝[X ∩ V] x := (hc x ⟨hx,hxv⟩).preimage_mem_nhdsWithin (hW.mem_nhds ha)
  obtain ⟨O,ho,hxo,hO⟩ := mem_nhdsWithin.mp hm
  let V' := V ∩ O
  let U' := W ∩ (fun t => projPt (g t)) ⁻¹' V'
  have ho' := hV.inter ho
  have hcts : ContinuousOn (fun t => projPt (g t)) W :=
    continuousOn_projPt.comp (hg.2.1.continuousOn.mono hu)
      (fun _ h' => (hg.2.2 _ (hu h')).1)
  have hu' : U' ⊆ U := inter_subset_left.trans hu
  refine ⟨⟨U',V',g,h,f,⟨hcts.isOpen_inter_preimage hW ho',hg.2.1.mono hu',
    fun t ht => hg.2.2 _ (hu' ht)⟩,ho',⟨hxv,hxo⟩,?_,
    hc.mono (fun _ h' => ⟨h'.1,h'.2.1⟩),fun _ ht => hl _ (hu' ht),
    fun _ ht => hi _ (hu' ht),hf.mono inter_subset_left,fun _ ht => hr _ ht.1⟩⟩
  ext y
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨(hg.2.2 _ (hu' ht)).2,ht.2⟩
  rintro ⟨hy,hyv,hyo⟩
  have eq := (hh ⟨hy,hyv⟩).2
  exact ⟨h y,⟨hO ⟨hyo,hy,hyv⟩,show projPt (g (h y)) ∈ V' by rw [eq]; exact ⟨hyv,hyo⟩⟩,eq⟩

lemma line_cont (hs : SmoothProj n d X) (hv : HolLine d X v) : ContinuousOn v X := by
  intro x hx
  obtain ⟨C⟩ := chart_exists hs hv hx
  have he {y} (hy : y ∈ X ∩ C.V) : C.h y ∈ C.U ∧ v y = projPt (C.f (C.h y)) := by
    rw [← C.image] at hy
    obtain ⟨t,ht,rfl⟩ := hy
    rw [C.left t ht]
    exact ⟨ht,(C.rep t ht).2.symm⟩
  have hh : ContinuousOn (projPt ∘ C.f) C.U :=
    continuousOn_projPt.comp C.smooth.continuousOn (fun _ h => (C.rep _ h).1)
  have h' : ContinuousOn v (X ∩ C.V) :=
    (hh.comp C.cont (fun _ h => (he h).1)).congr fun _ h => (he h).2
  exact (continuousWithinAt_inter' (mem_nhdsWithin_of_mem_nhds
    (C.op.mem_nhds C.mem))).mp (h' x ⟨hx,C.mem⟩)

lemma line_range (hs : SmoothProj n d X) (hv : HolLine d X v) :
    ∀ y ∈ X, ∃ u : Vec m, u ≠ 0 ∧ projPt u = v y := by
  intro y hy
  obtain ⟨C⟩ := chart_exists hs hv hy
  obtain ⟨t,ht,e⟩ := C.image.symm.subset (show y ∈ X ∩ C.V from ⟨hy,C.mem⟩)
  exact ⟨_,(C.rep t ht).1,(C.rep t ht).2.trans (congrArg v e)⟩

end GC.Alg
end

noncomputable section
namespace GC.Alg
open OMA.S_wp_hodge_conjecture Set Filter Metric TeamLoci TeamProjective Incidence CoverGraph
open scoped Topology Classical
variable {n d r m a : ℕ} {X : Set (HSpace n)} {s : Finset (N r)} {p q : E r}

variable {v : HSpace n → HSpace m} {x : HSpace n}
variable (e : N a ≃ N n × N m)

namespace LineChart

variable (C : LineChart d X v x)

def joint := fun u => pairVec e (C.g u) (C.f u)

lemma joint_eq (t : HChartSpace d) (ht : t ∈ C.U) :
    projPt (C.joint e t) = segreMap e v (projPt (C.g t)) := by
  rw [joint,pair_proj,(C.rep t ht).2]
  rfl

lemma joint_hol : HolLiftInto (segreMap e v '' X) C.U (C.joint e) := by
  refine ⟨C.hol.1,differentiableOn_pi.mpr fun i => ?_,fun t ht => ?_⟩
  · exact (differentiableOn_pi.mp C.hol.2.1 (e i).1).mul
      (differentiableOn_pi.mp C.smooth (e i).2)
  have hn := C.hol.2.2 _ ht
  exact ⟨pair_ne e hn.1 (C.rep _ ht).1,_,hn.2,(C.joint_eq e _ ht).symm⟩

lemma joint_inj (hr : ∀ y ∈ X, ∃ z, z ≠ 0 ∧ projPt z = v y)
    (u : HChartSpace d) (hu : u ∈ C.U) :
    Function.Injective (fderiv ℝ (fun t => projPt (C.joint e t)) u) := by
  let f := fun t => projPt (C.joint e t)
  have h : (forget e) ∘ f =ᶠ[𝓝 u] fun t => projPt (C.g t) := by
    filter_upwards [C.hol.1.mem_nhds hu] with t ht
    exact (congrArg (forget e) (C.joint_eq e t ht)).trans
      (forget_segre e hr _ (C.hol.2.2 t ht).2)
  have hf : DifferentiableAt ℝ f u := Route04.Segre.hol_differentiable (C.joint_hol e) hu
  have hg : DifferentiableAt ℝ (forget e) (f u) := by
    change DifferentiableAt ℝ
      (fun x : HSpace a => fun i : N n × N n => ∑ j, x (e.symm (i.1,j),e.symm (i.2,j))) (f u)
    fun_prop
  have hi := C.inj u hu
  rw [← h.fderiv_eq,fderiv_comp u hg hf] at hi
  exact fun x y he => hi (congrArg (fderiv ℝ (forget e) (f u)) he)

lemma joint_image (hr : ∀ y ∈ X, ∃ z, z ≠ 0 ∧ projPt z = v y) :
    (fun t => projPt (C.joint e t)) '' C.U =
      (segreMap e v '' X) ∩ (forget e ⁻¹' C.V) := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    have h := C.image.subset (mem_image_of_mem _ ht)
    dsimp only
    rw [C.joint_eq e t ht]
    exact ⟨mem_image_of_mem _ h.1,show forget e (segreMap e v (projPt (C.g t))) ∈ C.V by rw [forget_segre e hr _ h.1]; exact h.2⟩
  rintro ⟨⟨y,hy,rfl⟩,h'⟩
  rw [mem_preimage,forget_segre e hr _ hy] at h'
  obtain ⟨t,ht,he⟩ := C.image.symm.subset (show y ∈ X ∩ C.V from ⟨hy,h'⟩)
  exact ⟨t,ht,(C.joint_eq e t ht).trans (congrArg (segreMap e v) he)⟩

end LineChart

lemma graph_alg (hx : SmoothProj n d X) (hv : HolLine d X v) :
    ProjAlg a (segreMap e v '' X) := by
  have hc : ContinuousOn (segreMap e v) X := by
    apply continuousOn_pi.mpr
    intro i
    exact (continuous_apply _).continuousOn.mul
      ((continuous_apply _).comp_continuousOn (line_cont hx hv))
  apply TeamChow.algebraic (d := d) ((Route04.Tube.compact hx.1).image_of_continuousOn hc)
  have hr := line_range hx hv
  rintro _ ⟨x,hx',rfl⟩
  obtain ⟨C⟩ := chart_exists hx hv hx'
  refine ⟨C.U,forget e ⁻¹' C.V,C.joint e,C.h ∘ forget e,C.joint_hol e,
    C.op.preimage (forget e).continuous,?_,C.joint_image e hr,?_,?_,C.joint_inj e hr⟩
  · rw [mem_preimage,forget_segre e hr _ hx']
    exact C.mem
  · refine C.cont.comp (forget e).continuous.continuousOn ?_
    rintro _ ⟨⟨y,hy,rfl⟩,h⟩
    exact ⟨by rw [forget_segre e hr _ hy]; exact hy,h⟩
  intro u hu
  rw [Function.comp_apply,C.joint_eq e _ hu,forget_segre e hr _ (C.hol.2.2 u hu).2,C.left _ hu]

end GC.Alg
end

noncomputable section
namespace GC.Alg
open OMA.S_wp_hodge_conjecture Set Filter Metric TeamLoci TeamProjective Incidence CoverGraph
open scoped Topology Classical
variable {n d r m a : ℕ} {X : Set (HSpace n)} {s : Finset (N r)} {p q : E r}

open MvPolynomial

variable {v : HSpace n → HSpace m}

abbrev JointPol (n m : ℕ) := MvPolynomial (N n ⊕ N m) ℂ

def hasPoint (T : Set (JointPol n m)) (u : Vec n) :=
  ∃ w : Vec m, w ≠ 0 ∧ w ∈ zeroLocus ℂ (Elim.ideal T u)

lemma elimination {Y : Set (HSpace n)} (hx : ProjAlg n X) (hy : Y ⊆ X)
    (T : Set (JointPol n m))
    (he : ∀ u : Vec n, u ≠ 0 → (projPt u ∈ Y ↔ hasPoint T u)) :
    ProjAlg n Y := by
  apply equations_of_cone
  · intro x h
    obtain ⟨z,hz,rfl⟩ := (reps_image hx).symm.subset (hy h)
    exact ⟨z,hz.1,rfl⟩
  intro u hu hne
  rw [he u hne]
  by_contra no
  have h0 : ∀ z ∈ zeroLocus ℂ (Elim.ideal T u), z = 0 :=
    fun z hz => by_contra fun e => no ⟨z,e,hz⟩
  obtain ⟨q,hq,hw⟩ := Elim.certificate T u h0
  apply hq
  rw [← aeval_eq_eval]
  apply hu q (reps_vanish.mpr ?_)
  intro z hz
  obtain ⟨w,hn,hm⟩ := (he z hz.1).mp hz.2
  exact by_contra fun e => hn (hw _ e w hm)

variable (e : N a ≃ N n × N m)

def pairPoly (q : Pol a) : JointPol n m :=
  bind₁ (fun i => MvPolynomial.X (Sum.inl (e i).1) * MvPolynomial.X (Sum.inr (e i).2)) q

lemma pairPoly_eval (q : Pol a) (u : Vec n) (w : Vec m) :
    eval (Sum.elim u w) (pairPoly e q) = eval (pairVec e u w) q := by
  rw [pairPoly,← aeval_eq_eval,aeval_bind₁,← aeval_eq_eval]
  simp only [map_mul,aeval_X,Sum.elim_inl,Sum.elim_inr]
  rfl

def eqset (S : Set (Pol a)) : Set (JointPol n m) :=
  {MvPolynomial.X (Sum.inr 0)} ∪ pairPoly e '' S

lemma eqset_hit (S : Set (Pol a)) (hS : ∀ q ∈ S, ∃ b, q.IsHomogeneous b)
    (u : Vec n) : hasPoint (eqset e S) u ↔
      ∃ w : Vec m, w ≠ 0 ∧ w 0 = 0 ∧ ∀ q ∈ S, eval (pairVec e u w) q = 0 := by
  constructor
  · rintro ⟨w,hn,h⟩
    have he := (Elim.vanishes _ _ _).mp h
    refine ⟨w,hn,?_,fun q hq => ?_⟩
    · have hw := he _ (Or.inl (Set.mem_singleton _)) 1
      rwa [one_smul,eval_X,Sum.elim_inr] at hw
    have hw := he _ (Or.inr (mem_image_of_mem (pairPoly e) hq)) 1
    rwa [one_smul,pairPoly_eval] at hw
  rintro ⟨w,hn,hw,h⟩
  refine ⟨w,hn,(Elim.vanishes _ _ _).mpr ?_⟩
  rintro p (hp|⟨q,hq,rfl⟩) t
  · rw [Set.mem_singleton_iff] at hp
    rw [hp,eval_X,Sum.elim_inr,Pi.smul_apply,hw,smul_zero]
  have he : pairVec e u (t • w) = t • pairVec e u w := by
    funext i
    simp only [pairVec,Pi.smul_apply,smul_eq_mul]
    ring
  obtain ⟨b,hb⟩ := hS q hq
  rw [pairPoly_eval,he,scale_eval hb,h q hq,mul_zero]

lemma pair_recover (hr : ∀ y ∈ X, ∃ z, z ≠ 0 ∧ projPt z = v y)
    {u : Vec n} {w : Vec m} (hu : u ≠ 0) (hw : w ≠ 0) :
    projPt (pairVec e u w) ∈ segreMap e v '' X ↔ projPt u ∈ X ∧ projPt w = v (projPt u) := by
  rw [pair_proj]
  constructor
  · rintro ⟨y,hy,h⟩
    have h' := congrArg (forget e) h
    rw [forget_segre e hr _ hy] at h'
    have he : y = projPt u := by
      rw [h']
      exact forget_segre e (D := Set.univ) (v := fun _ => projPt w)
        (fun _ _ => ⟨_,hw,rfl⟩) _ (Set.mem_univ _)
    rw [he] at h hy
    have hl : pairSpace e (projPt u) (v (projPt u)) = pairSpace e (projPt u) (projPt w) := h
    have hl' := congrArg (lastSpace e) hl
    rw [last_pair e hu,last_pair e hu] at hl'
    exact ⟨hy,hl'.symm⟩
  rintro ⟨hy,he⟩
  exact ⟨_,hy,congrArg (pairSpace e (projPt u)) he.symm⟩

lemma graph_zero (hx : ProjAlg n X) (hr : ∀ y ∈ X, ∃ z, z ≠ 0 ∧ projPt z = v y)
    (hg : ProjAlg a (segreMap e v '' X)) :
    ProjAlg n {x | x ∈ X ∧ v x (0,0) = 0} := by
  obtain ⟨S,hS,he⟩ := reps_eqns hg
  apply elimination hx (fun _ h => h.1) (eqset e S)
  intro u hu
  rw [eqset_hit e S hS]
  constructor
  · rintro ⟨h,h0⟩
    obtain ⟨w,hw,hw'⟩ := hr _ h
    refine ⟨w,hw,(Route04.Flags.diag_zero hw _).mp ?_,(he _ (pair_ne e hu hw)).mp ?_⟩
    · rwa [hw']
    exact (pair_recover e hr hu hw).mpr ⟨h,hw'⟩
  rintro ⟨w,hw,h0,h⟩
  obtain ⟨hy,hh⟩ := (pair_recover e hr hu hw).mp ((he _ (pair_ne e hu hw)).mpr h)
  exact ⟨hy,by rw [← hh]; exact (Route04.Flags.diag_zero hw _).mpr h0⟩

end GC.Alg
end

noncomputable section
namespace GC.Alg
open OMA.S_wp_hodge_conjecture Set Filter Metric TeamLoci TeamProjective Incidence CoverGraph
open scoped Topology Classical
variable {n d r m a : ℕ} {X : Set (HSpace n)} {s : Finset (N r)} {p q : E r}

lemma graph_zero_alg (hx : SmoothProj n d X) {v : HSpace n → HSpace m} (hv : HolLine d X v) :
    ProjAlg n {x | x ∈ X ∧ v x (0,0) = 0} := by
  have h : 0 < (n + 1) * (m + 1) := by positivity
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  let e : N a ≃ N n × N m := (finCongr ha.symm).trans finProdFinEquiv.symm
  exact graph_zero e hx.1 (line_range hx hv) (graph_alg e hx hv)

lemma complement_chart (hx : SmoothProj n d X) (F : C(HSpace n,E r))
    (hF : MapsTo F X (Gr r)) (hol : HolImage d X F) (g : E r) (s : Finset (N r)) :
    ProjAlg n {x | x ∈ X ∧ F x ∉ chart g s} := by
  by_cases h : ∃ x ∈ X, F x ∈ chart g s
  · obtain ⟨x,hx',h⟩ := h
    have hp (x) (hy : x ∈ X) : F x * F x = F x := (hF hy).1
    have b : Frame s (F x) := (LinearEquiv.ofBijective (minor g s (F x)) h.2).symm
    have hb := frames hx.2.1.2 F.continuous hp hx' b
    obtain ⟨m,A,ha,hc⟩ := select_probes (Route04.Tube.compact hx.1) F.continuous hp hb g
    have he : {x | x ∈ X ∧ F x ∉ chart g s} = {x | x ∈ X ∧ line A F x (0,0) = 0} := by
      ext y
      refine and_congr_right fun hy => ?_
      exact (line_in_chart hc ha hy (hF hy) (Classical.choice (hb y hy))).symm
    rw [he]
    exact graph_zero_alg hx (line_hol hc hb hol)
  have he : {x | x ∈ X ∧ F x ∉ chart g s} = X :=
    Subset.antisymm (fun _ h' => h'.1) fun x hx' => ⟨hx',fun e => h ⟨x,hx',e⟩⟩
  rw [he]
  exact hx.1

lemma chart_intersection (hx : SmoothProj n d X) (F : C(HSpace n,E r))
    (hF : MapsTo F X (Gr r)) (hol : HolImage d X F) (g : E r)
    (t : Finset (Finset (N r))) :
    ProjAlg n {x | x ∈ X ∧ ∀ s ∈ t, F x ∉ chart g s} := by
  induction t using Finset.induction_on with
  | empty => simpa using hx.1
  | @insert s t _ ih =>
    have he : {x | x ∈ X ∧ ∀ u ∈ insert s t, F x ∉ chart g u} =
        {x | x ∈ X ∧ F x ∉ chart g s} ∩ {x | x ∈ X ∧ ∀ u ∈ t, F x ∉ chart g u} := by
      ext x
      simp only [mem_ofPred_eq,mem_inter_iff,Finset.forall_mem_insert]
      exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩
    rw [he]
    exact inter_alg (complement_chart hx F hF hol g s) ih

end GC.Alg

namespace GC
open OMA.S_wp_hodge_conjecture Set
open scoped Classical
variable {n d r : ℕ} {X : Set (HSpace n)}

theorem alg_bad (hx : SmoothProj n d X) (F : C(HSpace n,E r))
    (hF : MapsTo F X (Gr r))
    (hol : ∀ U g, HolLiftInto X (d:=d) U g → ∀ a∈U,
      ∃ W, IsOpen W ∧ a∈W ∧ W ⊆ U ∧ ∃ S : HChartSpace d → E r,
      DifferentiableOn ℂ S W ∧ ∀ z∈W,
        let p := F (projPt (g z))
        p * S z=S z ∧ S z * p=p)
    (g : E r) (_hg : IsUnit g) (j : ℕ) :
    ProjAlg n {x | x ∈ X ∧ ¬∃ s : Finset (N r),
      Fintype.card (Neg s) < j ∧ F x ∈ chart g s} := by
  let t := Finset.univ.filter (fun s : Finset (N r) => Fintype.card (Neg s) < j)
  have he : {x | x ∈ X ∧ ¬∃ s : Finset (N r), Fintype.card (Neg s) < j ∧ F x ∈ chart g s} =
      {x | x ∈ X ∧ ∀ s ∈ t, F x ∉ chart g s} := by
    ext x
    simp [t]
  rw [he]
  exact Alg.chart_intersection hx F hF hol g t

end GC
end

noncomputable section
namespace GC
open OMA.S_wp_hodge_conjecture Set Filter Module
open Route04 Route04.PD Route04.Prism Route04.MV Route04.Weighted
open scoped Topology Classical

lemma slab {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ A]
    {j : ℕ} (h : finrank ℝ A < j) :
    Vanishes j univ {p : A × B | p.1 ≠ 0} := by
  let f : C(A,A × B) := ⟨fun x => (x,0),continuous_id.prodMk continuous_const⟩
  let g : C(A × B,A) := ⟨Prod.fst,continuous_fst⟩
  have ht : Bridge univ (punct (0:A)) j univ {p : A × B | p.1 ≠ 0} j := by
    refine pairBridge f g (fun _ _ => mem_univ _) (fun _ h => h)
      (fun _ _ => mem_univ _) (fun _ h => h) ?_ ?_
    · intro c z
      rw [act_back f g (fun _ _ => rfl) z.inside,sub_self]
      exact Bounds.of_chain (nil _ _)
    · intro c z
      rw [act_comp g f (f.comp g) (fun _ _ => rfl) z.inside]
      apply straight _ (subset_univ _) z (fun _ _ _ _ => mem_univ _)
      intro t _ p hp
      change (1-t) • p.1 + t • p.1 ≠ 0
      rwa [← add_smul,sub_add_cancel,one_smul]
  exact ht.vanish ((punct_zero (E:=A) _ rfl).1 j h.ne')

lemma vanish_chart {A B : Type} [MetricSpace A] [MetricSpace B] [TietzeExtension.{0,0} B]
    {j : ℕ} {W S : Set A} {T : Set B} {f : A → B} {g : B → A}
    (hf : ContinuousOn f W) (hg : Continuous g) (hW : ∀ x, g x ∈ W)
    (hi : ∀ x ∈ W, g (f x) = x) (hs : ∀ x ∈ W, x ∈ S ↔ f x ∈ T)
    (ht : ∀ z, f (g z) = z) (hv : Vanishes j univ T) :
    Vanishes j W (S ∩ W) := by
  intro c hc
  obtain ⟨F,hF⟩ := extend_map (foot_compact c).isClosed (hf.mono (foot_subset hc.inside))
  have hr : Rel (foot c) ((S ∩ W) ∩ foot c) c := hc.small (foot_in c)
  have hl : MapsTo F ((S ∩ W) ∩ foot c) T := by
    intro x hx
    rw [hF hx.2]
    exact (hs x hx.1.2).mp hx.1.1
  let G : C(B,A) := ⟨g,hg⟩
  have hm : MapsTo G T (S ∩ W) := by
    intro z hz
    exact ⟨(hs (g z) (hW z)).mpr (by rwa [ht]),hW z⟩
  have hu : MapsTo G univ W := fun x _ => hW x
  have hb := (hv _ (hr.act (fun _ _ => mem_univ _) hl)).act hu hm
  rw [act_back F G (fun x hx => by rw [hF hx]; exact hi x (foot_subset hc.inside hx))
    (foot_in c)] at hb
  exact hb

section
variable {A : Type} [TopologicalSpace A] {X U V : Set A} {j : ℕ}

lemma absolute (hs : U ⊆ X) (h : Vanishes j X U)
    (hv : Vanishes j U ∅) : Vanishes j X ∅ := by
  intro c hc
  obtain ⟨b,hb,hr⟩ := h c (hc.enlarge (Subset.refl _) (empty_subset _))
  have hcy : Rel X ∅ (boundary j b) :=
    (Bounds.of_fills (X:=X) (U:=∅) ⟨b,hb,rfl⟩).rel (empty_subset _)
  have hv' := hv _ ⟨hr,(hc.sub hcy).edge⟩
  have hd := (hv'.mono hs (Subset.refl _)).add (Bounds.of_fills ⟨b,hb,rfl⟩)
  simpa only [sub_add_cancel] using hd

lemma union_relative (hu : Opened X U) (hv : Opened X V) (h : Vanishes j V (U ∩ V))
    (h' : Vanishes j U ∅) : Vanishes j (U ∪ V) ∅ := by
  have narrow {W B : Set A} (o : Opened X W) (s : B ⊆ X) (i : W ⊆ B) :
      Opened B W := by
    obtain ⟨O,ho,e⟩ := o
    exact ⟨O,ho,Subset.antisymm (subset_inter i (e.subset.trans inter_subset_right))
       ((inter_subset_inter_left O s).trans e.symm.subset)⟩
  have hs := union_subset hu.sub hv.sub
  exact absolute subset_union_left
    ((excision (narrow hu hs subset_union_left) (narrow hv hs subset_union_right)
      (Subset.refl _) j).vanish h) h'

lemma opened_union (hu : Opened X U) (hv : Opened X V) : Opened X (U ∪ V) := by
  obtain ⟨U,hu,rfl⟩ := hu
  obtain ⟨V,hv,rfl⟩ := hv
  exact ⟨_,hu.union hv,(inter_union_distrib_left X U V).symm⟩

end

variable {r : ℕ}
def pieces (g : E r) (T : Finset (Finset (N r))) :=
  {p : E r | ∃ s ∈ T, p ∈ chart g s}

def low (g : E r) (j : ℕ) :=
  {p : E r | ∃ s, Fintype.card (Neg s) < j ∧ p ∈ chart g s}

lemma neg_rank (s : Finset (N r)) :
    finrank ℝ (Neg s → ℂ) = 2 * Fintype.card (Neg s) := by
  rw [← finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex,finrank_fintype_fun_eq_card]

lemma chart_cell {g : E r} (s : Finset (N r)) {j : ℕ}
    (hc : Fintype.card (Neg s) < j) (ho : ContinuousOn (coord g s) (chart g s))
    (hg : Continuous (graph g s)) (hm : ∀ x, graph g s x ∈ chart g s)
    (hi : ∀ x ∈ chart g s, graph g s (coord g s x) = x)
    (ht : ∀ z, coord g s (graph g s z) = z)
    {U : Set (E r)} (hs : ∀ p ∈ chart g s, p ∈ U ↔ (coord g s p).1 ≠ 0) :
    Vanishes (2*j) (chart g s) (U ∩ chart g s) := by
  exact vanish_chart ho hg hm hi (T := {x : Coord s | x.1 ≠ 0}) hs ht
    (slab (by rw [neg_rank]; omega))

end GC
end

noncomputable section
namespace GC
open OMA.S_wp_hodge_conjecture Set
open scoped Classical

variable {n r i j : ℕ} {g p : E r} {X : Set (HSpace n)}
    {F : C(HSpace n,E r)}

lemma good_param (hx : SmoothProj n (i+j) X) (hF : ∀ x ∈ X, F x ∈ Gr r)
    (hol : HoloProjector X F (i+j)) :
    ∃ P : Param r n i, IsUnit P.1 ∧ ∀ s, j ≤ Fintype.card (Neg s) →
      ∀ k : N n, P ∉ bad X F s k i := by
  let S := ⋃ s : Finset (N r), ⋃ (_ : j ≤ Fintype.card (Neg s)), ⋃ k : N n, bad X F s k i
  have hm : IsMeagre S := isMeagre_iUnion fun s => isMeagre_iUnion fun hs =>
    isMeagre_iUnion fun k => thin_meagre
      (bad_sigma (Route04.Tube.compact hx.1).isClosed hF) (bad_dense hx hF hol k hs)
  let O := {P : Param r n i | IsUnit P.1}
  have ho : IsOpen O := Units.isOpen.preimage continuous_fst
  have hn : O.Nonempty := ⟨(1,0),isUnit_one⟩
  have h : ¬O ⊆ S := fun e => not_isMeagre_of_isOpen ho hn (hm.mono e)
  obtain ⟨P,hp,hb⟩ := Set.not_subset.mp h
  refine ⟨P,hp,fun s hs k ht => hb ?_⟩
  exact mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨hs,mem_iUnion.mpr ⟨k,ht⟩⟩⟩

lemma pivot_high (hg : IsUnit g) (hp : p ∈ Gr r) (hl : p ∉ low g j) :
    ∃ s, j ≤ Fintype.card (Neg s) ∧ p ∈ chart g s ∧ (coord g s p).1 = 0 := by
  let T := Finset.univ.filter fun s : Finset (N r) => p ∈ chart g s
  have ht : ∀ s, s ∈ T ↔ p ∈ chart g s := fun s => by simp [T]
  obtain ⟨t,ht'⟩ := exists_chart hg hp
  obtain ⟨s,hs,hm⟩ := T.exists_min_image weight ⟨t,(ht t).mpr ht'⟩
  have hs' := (ht s).mp hs
  refine ⟨s,le_of_not_gt (fun h => hl ⟨s,h,hs'⟩),hs',?_⟩
  by_contra h
  obtain ⟨u,hu,hu'⟩ := exists_earlier hg hs' h
  exact (hm u ((ht u).mpr hu')).not_gt hu

lemma rescale_test (W : Tests n i) {z : L n}
    (hz : ∀ l, (∑ m, W l m * z m) = 0) (a : ℂ) : readout W (a • z) = 0 := by
  funext l
  simp only [readout, Pi.smul_apply, smul_eq_mul, mul_left_comm (W l _) a,
    ← Finset.mul_sum, hz, mul_zero, Pi.zero_apply]

lemma support (hx : SmoothProj n (i+j) X) (hF : ∀ x ∈ X, F x ∈ Gr r)
    (hol : HoloProjector X F (i+j)) :
    ∃ g : E r, IsUnit g ∧ SmallSupport n i {x | x ∈ X ∧ F x ∉ low g j} := by
  obtain ⟨P,hg,hP⟩ := good_param hx hF hol
  refine ⟨P.1,hg,alg_bad hx F (fun _ h => hF _ h) hol P.1 hg j,P.2,?_⟩
  rintro z hz ⟨hx',hl⟩
  obtain ⟨s,hs,hc,ht⟩ := pivot_high hg (hF _ hx') hl
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hz
  change z k ≠ 0 at hk
  by_contra! hn
  apply hP s hs k
  refine ⟨(z k)⁻¹ • z,?_,?_⟩
  · simp [hk]
  rw [TeamProjective.projPt_smul (inv_ne_zero hk)]
  exact ⟨hx',hc,ht,rescale_test _ hn _⟩

end GC
end

noncomputable section
namespace GC
open Set Filter Module
open scoped Classical Topology
variable {r : ℕ} {s : Finset (N r)} {g p : E r}

lemma columns_apply (s : Finset (N r)) (x : Coord s) (v : Col s) (a : N r) :
    columns s x v a = ∑ b : ↥s, mat s x a b * v b := by
  rw [columns,ContinuousLinearMap.pi_apply,sum_apply]
  rfl

lemma columns_single (s : Finset (N r)) (x : Coord s) (a : N r) (b : ↥s) :
    columns s x (Pi.single b 1) a = mat s x a b := by
  rw [columns_apply,Finset.sum_eq_single b]
  · simp
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi,mul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

lemma columns_diag (s : Finset (N r)) (x : Coord s) (v : Col s) (i : ↥s) :
    columns s x v i.val = v i := by
  rw [columns_apply,Finset.sum_eq_single i]
  · simp [mat,i.property]
  · intro j _ hj
    have he : i.val ≠ j.val := fun h => hj (Subtype.ext h.symm)
    simp [mat,i.property,he]
  · exact fun h => (h (Finset.mem_univ _)).elim

lemma entries_columns (s : Finset (N r)) (x : Coord s) :
    entries s (columns s x) = x := by
  apply Prod.ext
  · funext a
    simp only [entries,columns_single,mat,dif_neg a.property.1,dif_pos a.property.2.2]
  funext a
  simp only [entries,columns_single,mat,dif_neg a.property.1,dif_neg (not_lt.mpr a.property.2.2.le)]

lemma mat_coord (hp : p ∈ chart g s) (a : N r) (b : ↥s) :
    mat s (coord g s p) a b = g (basisLift g s p (Pi.single b 1)) a := by
  unfold mat
  split
  next ha =>
    have he := congrFun (rows_basisLift hp (Pi.single b 1)) ⟨a,ha⟩
    refine Eq.trans ?_ he.symm
    by_cases h : a = b.val
    · rw [if_pos h,show (⟨a,ha⟩ : ↥s) = b from Subtype.ext h,Pi.single_eq_same]
    rw [if_neg h,Pi.single_eq_of_ne (mt (congrArg Subtype.val) h)]
  split <;> rfl

lemma columns_coord (hp : p ∈ chart g s) (v : Col s) :
    columns s (coord g s p) v = g (basisLift g s p v) := by
  have h : v = ∑ i : ↥s, v i • (Pi.single i 1 : Col s) := by
    funext i
    simp only [Finset.sum_apply,← Pi.single_smul,smul_eq_mul,mul_one]
    exact (Fintype.sum_pi_single _ _).symm
  rw [h,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,map_smul]
  exact congrArg (v i • ·) (funext fun a => (columns_single _ _ _ _).trans (mat_coord hp a i))

lemma continuous_mat (s : Finset (N r)) (a : N r) (b : ↥s) :
    Continuous (fun x => mat s x a b) := by
  by_cases h : a ∈ s
  · simp only [mat,dif_pos h]
    exact continuous_const
  by_cases h' : a < b.val
  · simp only [mat,dif_neg h,dif_pos h']
    exact (continuous_apply _).comp continuous_fst
  simp only [mat,dif_neg h,dif_neg h']
  exact (continuous_apply _).comp continuous_snd

lemma continuous_columns (s : Finset (N r)) : Continuous (columns s) := by
  let T : (N r → Col s →L[ℂ] ℂ) →ₗ[ℂ] (Col s →L[ℂ] L r) :=
    { toFun := fun f => ContinuousLinearMap.pi f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact T.toContinuousLinearMap.continuous.comp (continuous_pi fun a =>
    continuous_finsetSum _ fun b _ => (continuous_mat s a b).smul continuous_const)

end GC
end

noncomputable section
namespace GC
open Set Filter Module
open scoped Classical Topology
variable {r : ℕ} {p q : E r}

lemma D_mul (p q : E r) : D r (p*q) = D r p * D r q := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [D,ContinuousLinearEquiv.arrowCongr_apply,mul_apply_eq_comp,
    ContinuousLinearEquiv.symm_apply_apply]

lemma D_one (r : ℕ) : D r 1 = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [D,ContinuousLinearEquiv.arrowCongr_apply,one_apply_eq_self,
    ContinuousLinearEquiv.apply_symm_apply]

lemma D_adj (p : E r) : D r (adj p) = star (D r p) := (D r).apply_symm_apply _

lemma adj_mul (p q : E r) : adj (p*q) = adj q * adj p := by
  apply (D r).injective
  rw [D_adj,D_mul,star_mul,D_mul,D_adj,D_adj]

lemma adj_one (r : ℕ) : adj (1 : E r) = 1 := by
  apply (D r).injective
  rw [D_adj,D_one,star_one]

lemma adj_adj (p : E r) : adj (adj p) = p := by
  apply (D r).injective
  rw [D_adj,D_adj,star_star]

lemma adj_gr (hp : p ∈ Gr r) : adj p = p :=
  (D r).symm_apply_eq.mpr hp.2

lemma gr_eq (hp : p ∈ Gr r) (hq : q ∈ Gr r) (e : p*q=q) (e' : q*p=p) :
    p=q := by
  have h := congrArg adj e
  rw [adj_mul,adj_gr hp,adj_gr hq,e'] at h
  exact h

lemma continuous_adj (r : ℕ) : Continuous (adj (r := r)) := by
  unfold adj
  exact (D r).symm.continuous.comp (ContinuousLinearMap.adjoint.continuous.comp (D r).continuous)

lemma adj_vanish {v : L r} (h : p (adj p v) = 0) : adj p v = 0 := by
  let e := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : N r => ℂ)).symm
  have he (a : E r) (u : L r) : D r a (e u) = e (a u) := by
    change e (a (e.symm (e u))) = _
    rw [e.symm_apply_apply]
  have ha : e (adj p v) = ContinuousLinearMap.adjoint (D r p) (e v) := by
    rw [← he,D_adj,ContinuousLinearMap.star_eq_adjoint]
  apply e.injective
  rw [map_zero]
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  calc
    _ = inner ℂ (ContinuousLinearMap.adjoint (D r p) (e v)) (e (adj p v)) := by rw [← ha]
    _ = 0 := by rw [ContinuousLinearMap.adjoint_inner_left,he,h,map_zero,inner_zero_right]

lemma ortho_unit (hp : p*p=p) : IsUnit (p + adj p - 1) := by
  have hinj : Function.Injective (p + adj p - 1).toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change p v + adj p v - v = 0 at hv
    have h : p (adj p v) = 0 := by
      have h' := congrArg p hv
      rw [map_sub,map_add,← mul_apply_eq_comp,hp,add_sub_cancel_left,map_zero] at h'
      exact h'
    have H := adj_vanish h
    rw [H,add_zero,sub_eq_zero] at hv
    have H' : adj p (adj (adj p) v) = 0 := by rw [adj_adj,hv,H]
    simpa only [adj_adj,hv] using adj_vanish H'
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩

end GC
end

-- Orthogonalization formula adapted from Xavier Butler, PR 409740, Apache-2.0.
noncomputable section
namespace GC
open Set Filter Module
open scoped Classical Topology
variable {r : ℕ} {p : E r}

lemma adj_orthoSum (p : E r) : adj (p + adj p - 1) = p + adj p - 1 := by
  apply (D r).injective
  rw [D_adj,map_sub,map_add,D_adj,D_one,
    ContinuousLinearMap.star_eq_adjoint,map_sub,map_add,← ContinuousLinearMap.star_eq_adjoint,
    ← ContinuousLinearMap.star_eq_adjoint,← ContinuousLinearMap.star_eq_adjoint,star_one,star_star,add_comm (D r p)]

theorem ortho_spec (hp : p*p=p) :
    ortho p ∈ Gr r ∧ ortho p * p = p ∧ p * ortho p = ortho p := by
  let A := p + adj p - 1
  have hu : IsUnit A := ortho_unit hp
  have h₁ : ortho p * A = p := by
    rw [ortho,mul_assoc,Ring.inverse_mul_cancel A hu,mul_one]
  have h₂ : A*p = adj p * p := by
    unfold A
    rw [sub_mul,add_mul,hp,one_mul,add_sub_cancel_left]
  have h₃ : adj p*A = adj p*p := by
    unfold A
    rw [mul_sub,mul_add,← adj_mul p p,hp,mul_one,add_sub_cancel_right]
  have h₄ : A * ortho p = adj p := by
    apply hu.mul_left_inj.mp
    rw [mul_assoc,h₁,h₂,h₃]
  have h₅ : adj (ortho p) = ortho p := by
    apply hu.mul_right_inj.mp
    rw [h₄,← show adj A = A from adj_orthoSum p,← adj_mul,h₁]
  have h₆ : ortho p * p = p := by
    apply hu.mul_right_inj.mp
    rw [← mul_assoc,h₄,h₂]
  have h₇ : p * ortho p = ortho p := by rw [ortho,← mul_assoc,hp]
  refine ⟨⟨?_,(D r).symm_apply_eq.mp h₅⟩,h₆,h₇⟩
  exact hu.mul_left_inj.mp (by rw [mul_assoc,h₁,h₆])

lemma continuousAt_ortho (hp : p*p=p) : ContinuousAt ortho p := by
  have h : Continuous (fun q : E r => q + adj q - 1) :=
    (continuous_id.add (continuous_adj _)).sub continuous_const
  have hu := ortho_unit hp
  obtain ⟨u,hu⟩ := hu
  have hd : ContDiffAt ℂ 1 Ring.inverse (p+adj p-1) := by
    rw [← hu]
    exact contDiffAt_ringInverse _ _
  exact continuousAt_id.mul (hd.continuousAt.comp
    (f := fun q : E r => q+adj q-1) h.continuousAt)

end GC
end

noncomputable section
namespace GC
open Set Filter Module
open scoped Classical Topology
variable {r : ℕ} {s : Finset (N r)} {g p : E r}

lemma rows_columns (hg : IsUnit g) (s : Finset (N r)) (x : Coord s) (u : Col s) :
    rows g s (Ring.inverse g (columns s x u)) = u := by
  funext i
  rw [rows_apply,apply_inverse hg,columns_diag]

lemma oblique_apply (g : E r) (s : Finset (N r)) (x : Coord s) (v : L r) :
    oblique g s x v = Ring.inverse g (columns s x (rows g s v)) := rfl

lemma oblique_idem (hg : IsUnit g) (s : Finset (N r)) (x : Coord s) :
    oblique g s x * oblique g s x = oblique g s x := by
  apply ContinuousLinearMap.ext
  intro v
  rw [mul_apply_eq_comp,oblique_apply,oblique_apply,rows_columns hg]

lemma graph_range (hg : IsUnit g) (s : Finset (N r)) (x : Coord s) (v : L r) :
    v ∈ LinearMap.range (graph g s x).toLinearMap ↔
      Ring.inverse g (columns s x (rows g s v)) = v := by
  obtain ⟨hp,h₁,h₂⟩ := ortho_spec (oblique_idem hg s x)
  rw [graph,range_fixed hp]
  change graph g s x v = v ↔ oblique g s x v = v
  constructor
  · intro h
    exact (congrArg (oblique g s x) h.symm).trans ((DFunLike.congr_fun h₂ v).trans h)
  intro h
  exact (congrArg (graph g s x) h.symm).trans ((DFunLike.congr_fun h₁ v).trans h)

theorem graph_mem (hg : IsUnit g) (s : Finset (N r)) (x : Coord s) :
    graph g s x ∈ chart g s := by
  refine ⟨(ortho_spec (oblique_idem hg s x)).1,?_,?_⟩
  · intro u v h
    have he : rows g s u.val = rows g s v.val := h
    have hu := (graph_range hg s x u.val).mp u.property
    have hv := (graph_range hg s x v.val).mp v.property
    rw [he,hv] at hu
    exact Subtype.ext hu.symm
  intro u
  refine ⟨⟨Ring.inverse g (columns s x u),?_⟩,rows_columns hg s x u⟩
  rw [graph_range hg,rows_columns hg]

lemma basisLift_graph (hg : IsUnit g) (s : Finset (N r)) (x : Coord s) :
    g.comp (basisLift g s (graph g s x)) = columns s x := by
  apply ContinuousLinearMap.ext
  intro u
  have hp := graph_mem hg s x
  have h := (graph_range hg s x _).mp (basisLift_mem hp u)
  rw [rows_basisLift hp] at h
  rw [ContinuousLinearMap.comp_apply,← h,apply_inverse hg]

theorem coord_graph (hg : IsUnit g) (s : Finset (N r)) (x : Coord s) :
    coord g s (graph g s x) = x := by
  rw [coord,basisLift_graph hg,entries_columns]

theorem graph_coord (hg : IsUnit g) (hp : p ∈ chart g s) :
    graph g s (coord g s p) = p := by
  let q := graph g s (coord g s p)
  have hq := (graph_mem hg s (coord g s p)).1
  have he (v : L r) : v ∈ LinearMap.range q.toLinearMap ↔ v ∈ LinearMap.range p.toLinearMap := by
    rw [graph_range hg,columns_coord hp,inverse_apply hg]
    refine ⟨fun h => ?_,fun h => basisLift_rows hp h⟩
    exact h ▸ basisLift_mem hp (rows g s v)
  apply gr_eq hq hp.1
  · exact ContinuousLinearMap.ext fun v => (range_fixed hq _).mp ((he _).mpr ⟨v,rfl⟩)
  exact ContinuousLinearMap.ext fun v => (range_fixed hp.1 _).mp ((he _).mp ⟨v,rfl⟩)

theorem continuous_graph (hg : IsUnit g) (s : Finset (N r)) : Continuous (graph g s) := by
  have h : Continuous (oblique g s) := by
    unfold oblique
    have hcol := continuous_columns s
    fun_prop
  exact continuous_iff_continuousAt.mpr fun x =>
    (continuousAt_ortho (oblique_idem hg s x)).comp (f := oblique g s) h.continuousAt

end GC
end

noncomputable section
namespace GC
open OMA.S_wp_hodge_conjecture Set Filter Module
open Route04 Route04.PD Route04.Prism Route04.MV Route04.Weighted
open scoped Topology Classical
variable {r : ℕ} {g : E r} {s : Finset (N r)} {T : Finset (Finset (N r))}

def Downward (T : Finset (Finset (N r))) :=
  ∀ s ∈ T, ∀ t : Finset (N r), t.card = s.card → weight t < weight s → t ∈ T

lemma Downward.erase (h : Downward T) (hm : ∀ t ∈ T, weight t ≤ weight s) :
    Downward (T.erase s) := by
  intro u hu v hv hvu
  have hu' := (Finset.mem_erase.mp hu).2
  have hlt := hvu.trans_le (hm u hu')
  exact Finset.mem_erase.mpr ⟨fun e => hlt.ne (congrArg weight e),h u hu' v hv hvu⟩

lemma pieces_overlap (hg : IsUnit g) (h : Downward T) (hs : s ∈ T)
    (hm : ∀ t ∈ T, weight t ≤ weight s) (p : E r) (hp : p ∈ chart g s) :
    p ∈ pieces g (T.erase s) ↔ (coord g s p).1 ≠ 0 := by
  constructor
  · rintro ⟨t,ht,hq⟩
    obtain ⟨hne,ht'⟩ := Finset.mem_erase.mp ht
    exact (earlier_iff hg hp).mp ⟨t,hm t ht',hne,hq⟩
  intro hn
  obtain ⟨t,hlt,hq⟩ := exists_earlier hg hp hn
  exact ⟨t,Finset.mem_erase.mpr ⟨fun e => hlt.ne (congrArg weight e),
    h s hs t (card_chart hq hp) hlt⟩,hq⟩

lemma pieces_eq (g : E r) (hs : s ∈ T) :
    pieces g T = pieces g (T.erase s) ∪ chart g s := by
  ext p
  constructor
  · rintro ⟨t,ht,hp⟩
    by_cases he : t = s
    · exact Or.inr (he ▸ hp)
    exact Or.inl ⟨t,Finset.mem_erase.mpr ⟨he,ht⟩,hp⟩
  rintro (⟨t,ht,hp⟩|hp)
  · exact ⟨t,(Finset.mem_erase.mp ht).2,hp⟩
  exact ⟨s,hs,hp⟩

lemma pieces_vanish (hg : IsUnit g) {j : ℕ} (T : Finset (Finset (N r)))
    (h : Downward T) (hc : ∀ s ∈ T, Fintype.card (Neg s) < j) :
    Opened (Gr r) (pieces g T) ∧ Vanishes (2*j) (pieces g T) ∅ := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with hT|hT
    · have he : pieces g T = ∅ := by ext; simp [pieces,hT]
      rw [he]
      exact ⟨⟨∅,isOpen_empty,(inter_empty _).symm⟩,fun _ h' => Bounds.of_chain h'.inside⟩
    obtain ⟨s,hs,hm⟩ := T.exists_max_image weight hT
    obtain ⟨ho,hv⟩ := ih (T.erase s) (Finset.erase_ssubset hs) (h.erase hm)
      (fun t ht => hc t (Finset.mem_erase.mp ht).2)
    have hs' : Opened (Gr r) (chart g s) := chart_open g s
    rw [pieces_eq g hs]
    refine ⟨opened_union ho hs',union_relative ho hs' ?_ hv⟩
    exact chart_cell s (hc s hs) (continuousOn_coord g s) (continuous_graph hg s)
      (graph_mem hg s) (fun _ hp => graph_coord hg hp) (coord_graph hg s)
      (pieces_overlap hg h hs hm)

theorem low_open_vanish (hg : IsUnit g) (j : ℕ) :
    Opened (Gr r) (low g j) ∧ Vanishes (2*j) (low g j) ∅ := by
  let T := Finset.univ.filter fun s : Finset (N r) => Fintype.card (Neg s) < j
  have hT (s : Finset (N r)) : s ∈ T ↔ Fintype.card (Neg s) < j := by simp [T]
  have he : low g j = pieces g T := by ext p; simp only [low,pieces,mem_ofPred_eq,hT]
  rw [he]
  refine pieces_vanish hg T ?_ (fun s hs => (hT s).mp hs)
  intro s hs t ht hlt
  exact (hT t).mpr (lt_of_le_of_lt ((neg_card_le ht).mpr hlt.le) ((hT s).mp hs))

theorem low_vanish (hg : IsUnit g) (j : ℕ) : Vanishes (2*j) (low g j) ∅ :=
  (low_open_vanish hg j).2

end GC
end

-- Adapted under Apache-2.0 from Xavier Butler, PRs 409978 and 411709.
-- The polynomial sign elimination and gradient descent retraction are from
-- @jangsa, wp-hodge-conjecture.R1.H3.R3.H2, under Apache-2.0.
namespace HodgePair.RealAlg
open Polynomial Set Filter
open scoped Topology

def Same (a b : ℝ) : Prop := (0 < a ↔ 0 < b) ∧ (a < 0 ↔ b < 0)
def Weak (a b : ℝ) : Prop := (0 < a → 0 ≤ b) ∧ (a < 0 → b ≤ 0)

variable {a b c d : ℝ}

lemma Same.refl (a : ℝ) : Same a a := ⟨Iff.rfl,Iff.rfl⟩
lemma Same.symm (h : Same a b) : Same b a := ⟨h.1.symm,h.2.symm⟩
lemma Same.trans (h : Same a b) (g : Same b c) : Same a c :=
  ⟨h.1.trans g.1,h.2.trans g.2⟩

lemma Same.eq_zero (h : Same a b) : a = 0 ↔ b = 0 := by
  rw [le_antisymm_iff,le_antisymm_iff,← not_lt,← not_lt,← not_lt,← not_lt,
    h.1,h.2]

lemma Same.ne_zero (h : Same a b) : a ≠ 0 ↔ b ≠ 0 := h.eq_zero.not

lemma Same.weak (h : Same a b) : Weak a b := ⟨fun ha => (h.1.mp ha).le,fun ha => (h.2.mp ha).le⟩
lemma Weak.refl (a : ℝ) : Weak a a := (Same.refl a).weak
lemma Weak.change (h : Weak a b) (ha : Same a c) (hb : Same b d) : Weak c d :=
  ⟨fun h₁ => le_of_not_gt (fun hd => (h.1 (ha.1.mpr h₁)).not_gt (hb.2.mpr hd)),
   fun h₁ => le_of_not_gt (fun hd => (h.2 (ha.2.mpr h₁)).not_gt (hb.1.mpr hd))⟩

lemma same_pos (ha : 0 < a) (hb : 0 < b) : Same a b :=
  ⟨iff_of_true ha hb,iff_of_false ha.not_gt hb.not_gt⟩
lemma same_neg (ha : a < 0) (hb : b < 0) : Same a b :=
  ⟨iff_of_false ha.not_gt hb.not_gt,iff_of_true ha hb⟩

lemma same_mul_pos (ha : 0 < a) (hb : 0 < b) : Same (a*c) (b*d) ↔ Same c d := by
  simp only [Same,mul_pos_iff_of_pos_left ha,mul_pos_iff_of_pos_left hb,
    mul_neg_iff,ha,hb,ha.not_gt,hb.not_gt,true_and,false_and,or_false]

lemma same_strict (ha : a ≠ 0) (hb : Weak a b) (hd : Weak a d)
    (hbc : b < c) (hcd : c < d) : Same a c := by
  rcases lt_or_gt_of_ne ha with hn|hp
  · exact same_neg hn (hcd.trans_le (hd.2 hn))
  · exact same_pos hp ((hb.1 hp).trans_lt hbc)

variable {I : Type} {Q : I → ℝ[X]} {t : ℝ}

def Stable (Q : I → ℝ[X]) : Prop :=
  ∀ i, (Q i).derivative ≠ 0 → ∃ j, Q j = (Q i).derivative

def Regular (Q : I → ℝ[X]) (t : ℝ) : Prop :=
  ∀ i, (Q i).eval t = 0 → Q i = 0

def Cell (Q : I → ℝ[X]) (t : ℝ) : Set ℝ :=
  {x | ∀ i, Weak ((Q i).eval t) ((Q i).eval x)}

lemma cell_self (Q : I → ℝ[X]) (t : ℝ) : t ∈ Cell Q t := fun _ => Weak.refl _

lemma cell_closed (Q : I → ℝ[X]) (t : ℝ) : IsClosed (Cell Q t) := by
  simp only [Cell,Weak,ofPred_forall,ofPred_and]
  exact isClosed_iInter fun i => IsClosed.inter
    (isClosed_iInter fun _ => isClosed_le continuous_const (Q i).continuous)
    (isClosed_iInter fun _ => isClosed_le (Q i).continuous continuous_const)

lemma cell_nhds [Finite I] {u : ℝ} (hu : u ∈ Cell Q t) (hr : Regular Q u) :
    Cell Q t ∈ 𝓝 u := by
  change ∀ᶠ x in 𝓝 u, ∀ i, Weak ((Q i).eval t) ((Q i).eval x)
  rw [Filter.eventually_all]
  intro i
  rcases lt_trichotomy ((Q i).eval u) 0 with hn|hz|hp
  · filter_upwards [((Q i).continuous.tendsto u).eventually (gt_mem_nhds hn)] with y hy
    exact (hu i).change (Same.refl _) (same_neg hn hy)
  · rw [hr i hz]
    exact Eventually.of_forall (fun y => by simp [Weak])
  · filter_upwards [((Q i).continuous.tendsto u).eventually (lt_mem_nhds hp)] with y hy
    exact (hu i).change (Same.refl _) (same_pos hp hy)

lemma sign_between (hd : Stable Q) (hr : Regular Q t) (ha : a ∈ Cell Q t)
    (hb : b ∈ Cell Q t) (i : I) (x : ℝ) (hx : x ∈ Ioo a b) :
    Same ((Q i).eval t) ((Q i).eval x) := by
  generalize he : (Q i).natDegree = n
  induction n using Nat.strong_induction_on generalizing i x with
  | h n ih =>
    by_cases hz : (Q i).derivative = 0
    · rw [eq_C_of_derivative_eq_zero hz,eval_C,eval_C]
      exact Same.refl _
    obtain ⟨j,hj⟩ := hd i hz
    have hdeg : (Q j).natDegree < n := by
      rw [hj,← he]
      exact natDegree_derivative_lt (derivative_ne_zero.mp hz)
    have hn : (Q i).eval t ≠ 0 := fun h => hz (by rw [hr i h,map_zero])
    have hn' : (Q j).eval t ≠ 0 := fun h => hz (hj.symm.trans (hr j h))
    have he' (z : ℝ) (hz' : z ∈ interior (Icc a b)) :
        Same ((Q j).eval t) (deriv (fun y => (Q i).eval y) z) := by
      rw [Polynomial.deriv,← hj]
      exact ih (Q j).natDegree hdeg j z (by rwa [interior_Icc] at hz') rfl
    have hab := hx.1.trans hx.2
    have ha' := left_mem_Icc.mpr hab.le
    have hb' := right_mem_Icc.mpr hab.le
    have hx' := Ioo_subset_Icc_self hx
    rcases lt_or_gt_of_ne hn' with hneg|hpos
    · have hm := strictAntiOn_of_deriv_neg (convex_Icc a b) (Q i).continuous.continuousOn
        (fun y hy => (he' y hy).2.mp hneg)
      exact same_strict hn (hb i) (ha i) (hm hx' hb' hx.2) (hm ha' hx' hx.1)
    · have hm := strictMonoOn_of_deriv_pos (convex_Icc a b) (Q i).continuous.continuousOn
        (fun y hy => (he' y hy).1.mp hpos)
      exact same_strict hn (ha i) (hb i) (hm ha' hx' hx.1) (hm hx' hb' hx.2)

end HodgePair.RealAlg

namespace HodgePair.RealAlg
open Polynomial Set Filter
open scoped Topology

abbrev Box := Icc (-1:ℝ) 1
variable {I : Type} {Q R : I → ℝ[X]} {p q : ℝ[X]} {t u a b v : ℝ}

def Fits (Q R : I → ℝ[X]) (t u : ℝ) : Prop :=
  ∀ i, Same ((Q i).eval t) ((R i).eval u)

def Edge (Q : I → ℝ[X]) (t : ℝ) : Prop :=
  t = -1 ∨ t = 1 ∨ ¬ Regular Q t

lemma edge_ext [Finite I] (hd : ∃ i, Q i = p.derivative ∧ Q i ≠ 0)
    (ha : a ∈ Box ∩ Cell Q t)
    (he : IsExtrOn (fun x => p.eval x) (Box ∩ Cell Q t) a) : Edge Q a := by
  by_contra h
  obtain ⟨hl,hr,hreg⟩ : a ≠ -1 ∧ a ≠ 1 ∧ Regular Q a := by
    simpa [Edge,not_or] using h
  have hn : Box ∩ Cell Q t ∈ 𝓝 a := inter_mem
    (Icc_mem_nhds (lt_of_le_of_ne ha.1.1 (Ne.symm hl)) (lt_of_le_of_ne ha.1.2 hr))
    (cell_nhds ha.2 hreg)
  have hz := (he.isLocalExtr hn).deriv_eq_zero
  rw [Polynomial.deriv] at hz
  obtain ⟨i,hi,hi'⟩ := hd
  exact hi' (hreg i (by rw [hi,hz]))

lemma fit_between (hd : Stable R) (hr : Regular R u)
    (h : Fits Q R t u) (ha : a ∈ Box ∩ Cell R u) (hb : b ∈ Box ∩ Cell R u)
    (h₁ : q.eval a < v) (h₂ : v < q.eval b) :
    ∃ w ∈ Box, Fits Q R t w ∧ q.eval w = v := by
  rcases le_total a b with hab|hab
  · obtain ⟨w,hw,he⟩ := intermediate_value_Ioo hab q.continuous.continuousOn
      (show v ∈ Ioo (q.eval a) (q.eval b) from ⟨h₁,h₂⟩)
    exact ⟨w,⟨ha.1.1.trans hw.1.le,hw.2.le.trans hb.1.2⟩,
      fun i => (h i).trans (sign_between hd hr ha.2 hb.2 i w hw),he⟩
  · obtain ⟨w,hw,he⟩ := intermediate_value_Ioo' hab q.continuous.continuousOn
      (show v ∈ Ioo (q.eval a) (q.eval b) from ⟨h₁,h₂⟩)
    exact ⟨w,⟨hb.1.1.trans hw.1.le,hw.2.le.trans ha.1.2⟩,
      fun i => (h i).trans (sign_between hd hr hb.2 ha.2 i w hw),he⟩

theorem add_sign [Finite I] (hd : Stable R) (hp : ∃ i, Q i = p.derivative ∧ Q i ≠ 0)
    (hb : ∀ x ∈ Box, Edge Q x →
      ∃ y ∈ Box, Fits Q R x y ∧ Same (p.eval x) (q.eval y))
    (ht : t ∈ Box) (hu : u ∈ Box) (hr : Regular R u) (h : Fits Q R t u) :
    ∃ w ∈ Box, Fits Q R t w ∧ Same (p.eval t) (q.eval w) := by
  by_cases he : Edge Q t
  · exact hb _ ht he
  let K := Box ∩ Cell Q t
  have hk : IsCompact K := isCompact_Icc.inter_right (cell_closed Q t)
  have hm : t ∈ K := ⟨ht,cell_self _ _⟩
  have hn : u ∈ Box ∩ Cell R u := ⟨hu,cell_self _ _⟩
  have hx : ¬ IsExtrOn (fun x => p.eval x) K t := fun ht' => he (edge_ext hp hm ht')
  have send (x : ℝ) (hx : x ∈ K) (he : Edge Q x) :
      ∃ y ∈ Box ∩ Cell R u, Same (p.eval x) (q.eval y) := by
    obtain ⟨y,hy,hf,hv⟩ := hb _ hx.1 he
    exact ⟨y,⟨hy,fun i => (hx.2 i).change (h i) (hf i)⟩,hv⟩
  obtain ⟨x,hx',hmn⟩ := hk.exists_isMinOn ⟨t,hm⟩ p.continuous.continuousOn
  obtain ⟨y,hy',hmx⟩ := hk.exists_isMaxOn ⟨t,hm⟩ p.continuous.continuousOn
  have hmin : p.eval x < p.eval t := lt_of_not_ge
    (fun hg => hx (Or.inl (fun _ hz => hg.trans (hmn hz))))
  have hmax : p.eval t < p.eval y := lt_of_not_ge
    (fun hg => hx (Or.inr (fun _ hz => (hmx hz).trans hg)))
  obtain ⟨a,ha,sa⟩ := send x hx' (edge_ext hp hx' (Or.inl hmn))
  obtain ⟨b,hb,sb⟩ := send y hy' (edge_ext hp hy' (Or.inr hmx))
  rcases lt_trichotomy (p.eval t) 0 with hneg|hz|hpos
  · by_cases hh : q.eval u < 0
    · exact ⟨u,hu,h,same_neg hneg hh⟩
    have hq := sa.2.mp (hmin.trans hneg)
    obtain ⟨w,hw,hf,hw'⟩ := fit_between hd hr h ha hn
      (show q.eval a < q.eval a / 2 from by linarith) (by linarith)
    exact ⟨w,hw,hf,same_neg hneg (by linarith)⟩
  · obtain ⟨w,hw,hf,hw'⟩ := fit_between hd hr h ha hb (sa.2.mp (hmin.trans_eq hz))
      (sb.1.mp (hz.symm.trans_lt hmax))
    exact ⟨w,hw,hf,by rw [hz,hw']; exact Same.refl _⟩
  · by_cases hh : 0 < q.eval u
    · exact ⟨u,hu,h,same_pos hpos hh⟩
    have hq := sb.1.mp (hpos.trans hmax)
    obtain ⟨w,hw,hf,hw'⟩ := fit_between hd hr h hn hb
      (show q.eval u < q.eval b / 2 from by linarith) (by linarith)
    exact ⟨w,hw,hf,same_pos hpos (by linarith)⟩

end HodgePair.RealAlg

namespace HodgePair.RealAlg
open Polynomial

variable {A : Type} [CommRing A]

def Agree (C₀ : Finset A) (f g : A →+* ℝ) : Prop := ∀ c ∈ C₀, Same (f c) (g c)

def Signs (S : Finset A[X]) (f g : A →+* ℝ) (t u : ℝ) : Prop :=
  ∀ p ∈ S, Same ((p.map f).eval t) ((p.map g).eval u)

variable {C₀ D : Finset A} {S T : Finset A[X]} {f g : A →+* ℝ} {t u : ℝ}

lemma Agree.mono (h : Agree D f g) (hle : C₀ ⊆ D) : Agree C₀ f g :=
  fun c hc => h c (hle hc)
lemma Signs.mono (h : Signs T f g t u) (hle : S ⊆ T) : Signs S f g t u :=
  fun p hp => h p (hle hp)

lemma map_drop (p : A[X]) (h : f p.leadingCoeff = 0) : p.map f = p.eraseLead.map f := by
  have e := congrArg (Polynomial.map f) p.eraseLead_add_C_mul_X_pow
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,h,C_0,zero_mul,add_zero] at e
  exact e.symm

lemma map_active (p : A[X]) (h : f p.leadingCoeff ≠ 0) : p.map f ≠ 0 := by
  intro he
  apply h
  rw [leadingCoeff,← coeff_map,he,coeff_zero]

lemma eval_drop (p : A[X]) (f : A →+* ℝ) (x : ℝ) :
    (p.eraseLead.map f).eval x = (p.map f).eval x - f p.leadingCoeff * x ^ p.natDegree := by
  have e := congrArg (fun a : A[X] => (a.map f).eval x) p.eraseLead_add_C_mul_X_pow
  apply eq_sub_of_add_eq
  simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,
    Polynomial.map_C,eval_add,eval_mul,eval_C,eval_pow,eval_X] using e

lemma remainder (q : A[X]) (hq : 0 < q.natDegree) (p : A[X]) :
    ∃ r : A[X], r.natDegree < q.natDegree ∧ ∀ f : A →+* ℝ, f q.leadingCoeff ≠ 0 →
      ∀ x, (q.map f).eval x = 0 → Same ((p.map f).eval x) ((r.map f).eval x) := by
  generalize he : p.natDegree = n
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hl : p.natDegree < q.natDegree
    · exact ⟨p,hl,fun _ _ _ _ => Same.refl _⟩
    let j := p.natDegree - q.natDegree
    let r := C q.leadingCoeff *
      (C q.leadingCoeff * p.eraseLead - C p.leadingCoeff * (q.eraseLead * X^j))
    have hdeg : r.natDegree < n := by
      apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
      apply lt_of_le_of_lt (natDegree_sub_le _ _)
      rw [max_lt_iff]
      constructor
      · exact (natDegree_C_mul_le _ _).trans_lt
          (p.eraseLead_natDegree_le.trans_lt (by omega))
      · apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
        apply lt_of_le_of_lt natDegree_mul_le
        apply lt_of_le_of_lt (Nat.add_le_add q.eraseLead_natDegree_le (natDegree_X_pow_le _))
        unfold j
        omega
    obtain ⟨s,hs,eh⟩ := ih r.natDegree hdeg r rfl
    refine ⟨s,hs,?_⟩
    intro f hf x hx
    refine Same.trans ?_ (eh f hf x hx)
    have e : (r.map f).eval x = f q.leadingCoeff ^ 2 * (p.map f).eval x := by
      simp only [r,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_C,Polynomial.map_pow,
        Polynomial.map_X,eval_mul,eval_sub,eval_C,eval_pow,eval_X,eval_drop,hx]
      have hj : x^p.natDegree = x^q.natDegree * x^j := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_not_gt hl)]
      rw [hj]
      ring
    rw [e]
    simpa only [one_mul] using (same_mul_pos (c := (p.map f).eval x)
      (d := (p.map f).eval x) zero_lt_one (sq_pos_of_ne_zero hf)).mpr (Same.refl _)

theorem root_data (p q : A[X]) :
    ∃ (D : Finset A) (T : Finset A[X]),
      (∀ r ∈ T, r.natDegree < q.natDegree) ∧
      ∀ f g : A →+* ℝ, Agree D f g →
        (q.map f = 0 ↔ q.map g = 0) ∧
        ∀ t u, q.map f ≠ 0 → (q.map f).eval t = 0 → (q.map g).eval u = 0 →
          Signs T f g t u → Same ((p.map f).eval t) ((p.map g).eval u) := by
  classical
  generalize he : q.natDegree = n
  induction n using Nat.strong_induction_on generalizing q with
  | h n ih =>
    by_cases h0 : q.natDegree = 0
    · refine ⟨{q.coeff 0},∅,by simp,?_⟩
      intro f g hf
      have hv := (hf _ (Finset.mem_singleton_self _)).eq_zero
      rw [eq_C_of_natDegree_eq_zero h0,Polynomial.map_C,Polynomial.map_C]
      constructor
      · simpa only [C_eq_zero] using hv
      · intro t u hn hh
        exact (hn (by simpa only [C_eq_zero,eval_C] using hh)).elim
    have hd : q.eraseLead.natDegree < n := q.eraseLead_natDegree_le.trans_lt (by omega)
    obtain ⟨D,T,hT,hw⟩ := ih q.eraseLead.natDegree hd q.eraseLead rfl
    obtain ⟨r,hr,her⟩ := remainder q (Nat.pos_of_ne_zero h0) p
    refine ⟨insert q.leadingCoeff D,insert r T,?_,?_⟩
    · intro s hs
      rcases Finset.mem_insert.mp hs with rfl | h
      · exact hr.trans_eq he
      exact (hT s h).trans hd
    intro f g h
    have hl := (h _ (Finset.mem_insert_self _ _)).eq_zero
    by_cases hq : f q.leadingCoeff = 0
    · rw [map_drop q hq,map_drop q (hl.mp hq)]
      obtain ⟨ha,hb⟩ := hw f g (h.mono (Finset.subset_insert _ _))
      exact ⟨ha,fun t u hn h₁ h₂ hs => hb t u hn h₁ h₂ (hs.mono (Finset.subset_insert _ _))⟩
    have hq' := hl.not.mp hq
    refine ⟨iff_of_false (map_active q hq) (map_active q hq'),?_⟩
    intro t u _ h₁ h₂ hs
    exact (her f hq t h₁).trans ((hs r (Finset.mem_insert_self _ _)).trans (her g hq' u h₂).symm)

end HodgePair.RealAlg

namespace HodgePair.RealAlg
open Polynomial

variable {A : Type} [CommRing A] {p : A[X]} {S T : Finset A[X]} {d : ℕ}

lemma derivatives (S : Finset A[X]) (hS : ∀ q ∈ S, q.natDegree ≤ d+1) :
    ∃ D : Finset A[X], S ⊆ D ∧ (∀ q ∈ D, q ∈ S ∨ q.natDegree ≤ d) ∧
      ∀ f : A →+* ℝ, Stable (fun i : ↥D => i.1.map f) := by
  classical
  let D := S.biUnion fun q => (Finset.range (d+2)).image fun j => derivative^[j] q
  have hm {q : A[X]} {j : ℕ} (hq : q ∈ S) (hj : j < d+2) : derivative^[j] q ∈ D :=
    Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩⟩
  have de (q : A[X]) (j : ℕ) : (derivative^[j] q).natDegree ≤ q.natDegree - j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (natDegree_derivative_le _).trans (by omega)
  refine ⟨D,fun q hq => hm (j:=0) hq (by omega),?_,?_⟩
  · intro r hr
    obtain ⟨q,hq,h⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    by_cases he : j = 0
    · subst j; exact Or.inl hq
    exact Or.inr ((de _ _).trans (by have := hS q hq; omega))
  · intro f i h
    obtain ⟨r,hr⟩ := i
    obtain ⟨q,hq,hq'⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq'
    simp only [derivative_map,← Function.iterate_succ_apply'] at h
    have hlt : j+1 < d+2 := by
      by_contra hl
      have hz : q.natDegree < j+1 := by have := hS q hq; omega
      exact h (by rw [iterate_derivative_eq_zero hz,Polynomial.map_zero])
    exact ⟨⟨_,hm hq hlt⟩,by simp only [Function.iterate_succ_apply',derivative_map]⟩

lemma endpoints (S : Finset A[X]) :
    ∃ C₀ : Finset A, ∀ f g : A →+* ℝ, Agree C₀ f g →
      Signs S f g (-1) (-1) ∧ Signs S f g 1 1 := by
  classical
  refine ⟨S.image (fun q => q.eval (-1)) ∪ S.image (fun q => q.eval 1),?_⟩
  intro f g h
  constructor
  · intro q hq
    have h' := h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem
      (fun a : A[X] => a.eval (-1)) hq))
    simpa only [map_neg,map_one] using (show Same
      ((q.map f).eval (f (-1))) ((q.map g).eval (g (-1))) by rw [eval_map_apply,eval_map_apply]; exact h')
  · intro q hq
    have h' := h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem
      (fun a : A[X] => a.eval 1) hq))
    simpa only [map_one] using (show Same
      ((q.map f).eval (f 1)) ((q.map g).eval (g 1)) by rw [eval_map_apply,eval_map_apply]; exact h')

lemma roots (p : A[X]) (S : Finset A[X]) (hS : ∀ q ∈ S, q.natDegree ≤ d+1) :
    ∃ (C₀ : Finset A) (T : Finset A[X]), S ⊆ T ∧
      (∀ r ∈ T, r ∈ S ∨ r.natDegree ≤ d) ∧
      ∀ f g : A →+* ℝ, Agree C₀ f g → ∀ t u, Signs T f g t u →
        (Regular (fun i : ↥S => i.1.map f) t → Regular (fun i : ↥S => i.1.map g) u) ∧
        (¬ Regular (fun i : ↥S => i.1.map f) t →
          Same ((p.map f).eval t) ((p.map g).eval u)) := by
  classical
  choose C₀ T ht he using fun q => root_data p q
  refine ⟨S.biUnion C₀,S ∪ S.biUnion T,Finset.subset_union_left,?_,?_⟩
  · intro r hr
    rcases Finset.mem_union.mp hr with h|h
    · exact Or.inl h
    obtain ⟨q,hq,h⟩ := Finset.mem_biUnion.mp h
    exact Or.inr (Nat.lt_succ_iff.mp ((ht q r h).trans_le (hS _ hq)))
  intro f g h t u hs
  have hc (q : A[X]) (hq : q ∈ S) : Agree (C₀ q) f g :=
    h.mono fun c hm => Finset.mem_biUnion.mpr ⟨q,hq,hm⟩
  have hm (q : A[X]) (hq : q ∈ S) : Signs (T q) f g t u :=
    hs.mono fun r hr => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q,hq,hr⟩)
  have hq (i : ↥S) := (hs _ (Finset.mem_union_left _ i.property)).eq_zero
  constructor
  · intro hr i hi
    exact (he i.1 f g (hc _ i.property)).1.mp (hr i ((hq i).mpr hi))
  · intro hr
    unfold Regular at hr
    push Not at hr
    obtain ⟨i,hi,hn⟩ := hr
    exact (he _ f g (hc _ i.property)).2 t u hn hi ((hq i).mp hi) (hm _ i.property)

end HodgePair.RealAlg

namespace HodgePair.RealAlg
open Polynomial
open scoped Classical

variable {A : Type} [CommRing A]

def Controlled (S : Finset A[X]) : Prop :=
  ∃ C₀ : Finset A, ∀ f g : A →+* ℝ, Agree C₀ f g →
    ∀ t ∈ Box, ∃ u ∈ Box, Signs S f g t u

variable {p : A[X]} {S : Finset A[X]} {d : ℕ}

lemma eval_endpoints (S : Finset A[X]) :
    ∃ C₀ : Finset A, ∀ f g : A →+* ℝ, Agree C₀ f g →
      ∀ v : ℝ, (v = -1 ∨ v = 1) → Signs S f g v v := by
  obtain ⟨D,hD⟩ := endpoints S
  refine ⟨D,?_⟩
  rintro f g h v (rfl|rfl)
  · exact (hD f g h).1
  · exact (hD f g h).2

lemma include_top (hp : p.natDegree = d+1) (hs : ∀ q ∈ S, q.natDegree ≤ d+1)
    (prev : ∀ T : Finset A[X], (∀ q ∈ T, q ∈ S ∨ q.natDegree ≤ d) → Controlled T) :
    Controlled (insert p S) := by
  classical
  have hpd : p.derivative.natDegree ≤ d :=
    (natDegree_derivative_le p).trans (by omega)
  obtain ⟨D,hD,hde,hst⟩ := derivatives (d:=d) (insert p.derivative S) (by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|h
    · exact hpd.trans (Nat.le_succ _)
    exact hs q h)
  have hNew : ∀ q ∈ D, q ∈ S ∨ q.natDegree ≤ d := by
    intro q hq
    rcases hde _ hq with h|h
    · rcases Finset.mem_insert.mp h with rfl|h
      · exact Or.inr hpd
      exact Or.inl h
    exact Or.inr h
  obtain ⟨Cr,T,hT,ht,hr⟩ := roots (d:=d) p D (by
    intro q hq
    exact (hNew q hq).elim (hs q) (fun h => h.trans (Nat.le_succ _)))
  obtain ⟨Ct,hCt⟩ := prev T fun q hq => (ht q hq).elim (hNew q) Or.inr
  obtain ⟨Cl,hCl⟩ := prev (insert p.eraseLead S) (by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|h
    · exact Or.inr (p.eraseLead_natDegree_le.trans (by omega))
    exact Or.inl h)
  obtain ⟨Ce,hCe⟩ := eval_endpoints (insert p D)
  refine ⟨insert p.leadingCoeff ((Cr ∪ Ct) ∪ (Cl ∪ Ce)),?_⟩
  intro f g h t hbox
  have h0 := (h _ (Finset.mem_insert_self _ _)).eq_zero
  have h' := h.mono (Finset.subset_insert _ _)
  have hL := h'.mono Finset.subset_union_left
  have hR := h'.mono Finset.subset_union_right
  by_cases hf : f p.leadingCoeff = 0
  · obtain ⟨u,hu,hS⟩ := hCl f g (hR.mono Finset.subset_union_left) t hbox
    refine ⟨u,hu,?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|hh
    · rw [map_drop q hf,map_drop q (h0.mp hf)]
      exact hS _ (Finset.mem_insert_self _ _)
    exact hS q (Finset.mem_insert_of_mem hh)
  let Q := fun i : ↥D => i.1.map f
  let R := fun i : ↥D => i.1.map g
  have hi : ∃ i, Q i = (p.map f).derivative ∧ Q i ≠ 0 := by
    let i : ↥D := ⟨p.derivative,hD (Finset.mem_insert_self _ _)⟩
    have he : Q i = (p.map f).derivative := (derivative_map p f).symm
    exact ⟨i,he,he.symm ▸ (derivative_ne_zero.mpr
      (by rw [natDegree_map_of_leadingCoeff_ne_zero f hf,hp]; omega))⟩
  have hC := hCt f g (hL.mono Finset.subset_union_right)
  have hroot := hr f g (hL.mono Finset.subset_union_left)
  have hfit {x y} (hs : Signs T f g x y) : Fits Q R x y :=
    fun i => hs _ (hT i.property)
  have hb : ∀ x ∈ Box, Edge Q x → ∃ y ∈ Box,
      Fits Q R x y ∧ Same ((p.map f).eval x) ((p.map g).eval y) := by
    intro x hx he
    rcases or_assoc.symm.mp he with hv | hn
    · have hem := hCe f g (hR.mono Finset.subset_union_right) x hv
      exact ⟨x,hx,fun i => hem _ (Finset.mem_insert_of_mem i.property),
        hem _ (Finset.mem_insert_self _ _)⟩
    obtain ⟨y,hy,hm⟩ := hC x hx
    exact ⟨y,hy,hfit hm,(hroot x y hm).2 hn⟩
  have ex : ∃ u ∈ Box, Fits Q R t u ∧ Same ((p.map f).eval t) ((p.map g).eval u) := by
    by_cases he : Regular Q t
    · obtain ⟨u,hu,hm⟩ := hC t hbox
      exact add_sign (hst g) hi hb hbox hu ((hroot t u hm).1 he) (hfit hm)
    exact hb t hbox (Or.inr (Or.inr he))
  obtain ⟨u,hu,hm,hp'⟩ := ex
  refine ⟨u,hu,?_⟩
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl|hh
  · exact hp'
  exact hm ⟨q,hD (Finset.mem_insert_of_mem hh)⟩

lemma projected_degree (d : ℕ) (S : Finset A[X]) (hs : ∀ p ∈ S, p.natDegree ≤ d) :
    Controlled S := by
  classical
  induction d generalizing S with
  | zero =>
    refine ⟨S.image fun p => p.coeff 0,fun f g h t ht => ⟨t,ht,?_⟩⟩
    intro p hp
    have he := h _ (Finset.mem_image_of_mem (fun p : A[X] => p.coeff 0) hp)
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hs p hp)),
      Polynomial.map_C,Polynomial.map_C,eval_C,eval_C]
    exact he
  | succ d ih =>
    suffices block : ∀ H : Finset A[X], ∀ T : Finset A[X],
        (∀ q ∈ T, q.natDegree ≤ d ∨ (q ∈ H ∧ q.natDegree = d+1)) → Controlled T by
      apply block S S
      exact fun p hp => or_iff_not_imp_left.mpr fun hn => ⟨hp,by have := hs p hp; omega⟩
    intro H
    induction H using Finset.induction_on with
    | empty =>
      intro T h
      exact ih T (fun p hp => (h p hp).resolve_right (by simp))
    | @insert p H _ hprev =>
      intro T h
      by_cases hb : p ∈ T ∧ p.natDegree = d+1
      · rw [← Finset.insert_erase hb.1]
        apply include_top hb.2
        · intro q hq
          rcases h q (Finset.mem_of_mem_erase hq) with hd|⟨_,hd⟩
          · omega
          exact hd.le
        intro U hu
        apply hprev
        intro q hq
        rcases hu q hq with hm|hd
        · obtain ⟨hne,ht⟩ := Finset.mem_erase.mp hm
          simpa only [Finset.mem_insert,hne,false_or] using h q ht
        exact Or.inl hd
      apply hprev
      intro q hq
      rcases h q hq with hd|⟨hm,hd⟩
      · exact Or.inl hd
      rcases Finset.mem_insert.mp hm with rfl|hh
      · exact (hb ⟨hq,hd⟩).elim
      exact Or.inr ⟨hh,hd⟩

theorem projection (S : Finset A[X]) : Controlled S :=
  projected_degree (S.sup Polynomial.natDegree) S (fun _ hq => Finset.le_sup hq)

end HodgePair.RealAlg

namespace HodgePair.RealAlg
open Polynomial Set

lemma parametrize (t : ℝ) :
    ∃ x ∈ Box, 0 < 1-x^2 ∧ x/(1-x^2) = t := by
  let f := fun x : ℝ => x - t*(1-x^2)
  have hf : Continuous f := by unfold f; fun_prop
  have h1 : f (-1) < 0 := by norm_num [f]
  have h2 : 0 < f 1 := by norm_num [f]
  obtain ⟨x,hx,hz⟩ := intermediate_value_Ioo (by norm_num : (-1:ℝ) ≤ 1)
    hf.continuousOn (show 0 ∈ Ioo (f (-1)) (f 1) from ⟨h1,h2⟩)
  have hd : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
  exact ⟨x,Ioo_subset_Icc_self hx,hd,(div_eq_iff hd.ne').mpr (sub_eq_zero.mp hz)⟩

variable {A : Type} [CommRing A]

lemma homogenize (p : A[X]) :
    ∃ (n : ℕ) (q : A[X]), ∀ f : A →+* ℝ, ∀ x : ℝ, 0 < 1-x^2 →
      (q.map f).eval x = (1-x^2)^n * (p.map f).eval (x/(1-x^2)) := by
  induction p using Polynomial.induction_on with
  | C a => exact ⟨0,C a,fun _ _ _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨m,u,hu⟩ := hp
    obtain ⟨n,v,hv⟩ := hq
    refine ⟨m+n,(1-X^2)^n * u + (1-X^2)^m * v,?_⟩
    intro f x hx
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_pow,
      Polynomial.map_X,Polynomial.map_one,eval_add,eval_mul,eval_sub,eval_pow,eval_X,eval_one,
      hu _ _ hx,hv _ _ hx,pow_add]
    ring
  | monomial k c h =>
    obtain ⟨n,u,hu⟩ := h
    refine ⟨n+1,u*X,?_⟩
    intro f x hx
    have e (p : A[X]) (y : ℝ) : ((p*X).map f).eval y = (p.map f).eval y * y := by
      rw [Polynomial.map_mul,eval_mul,Polynomial.map_X,eval_X]
    rw [pow_succ (X : A[X]) k,← mul_assoc (C c),e,e,hu f x hx,pow_succ (1-x^2) n]
    field_simp

theorem project_all (S : Finset A[X]) :
    ∃ C₀ : Finset A, ∀ f g : A →+* ℝ, Agree C₀ f g →
      ∀ t : ℝ, ∃ u : ℝ, Signs S f g t u := by
  classical
  choose n q h using (homogenize (A:=A))
  obtain ⟨C₀,hc⟩ := projection (insert (1-X^2) (S.image q))
  refine ⟨C₀,?_⟩
  intro f g ha t
  obtain ⟨x,hx,hp,rfl⟩ := parametrize t
  obtain ⟨y,_,hs⟩ := hc f g ha x hx
  have ht : Same (1-x^2) (1-y^2) := by
    simpa using hs _ (Finset.mem_insert_self _ _)
  have hy := ht.1.mp hp
  refine ⟨y/(1-y^2),?_⟩
  intro p hp'
  have he := hs _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem q hp'))
  rw [h p f x hp,h p g y hy] at he
  exact (same_mul_pos (pow_pos hp _) (pow_pos hy _)).mp he

end HodgePair.RealAlg

namespace HodgePair.RealAlg
open Polynomial
open scoped Classical

abbrev Point (A : Type) [CommRing A] [Algebra ℝ A] := A →ₐ[ℝ] ℝ

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]

def Def (P : Point A → Prop) : Prop :=
  ∃ C₀ : Finset A, ∀ f g : Point A, Agree C₀ f.toRingHom g.toRingHom → (P f ↔ P g)

namespace Def
variable {P Q : Point A → Prop}

lemma congr (h : Def P) (e : ∀ f, P f ↔ Q f) : Def Q := by
  obtain ⟨C₀,h⟩ := h
  exact ⟨C₀,fun f g hs => (e f).symm.trans ((h f g hs).trans (e g))⟩

lemma base (b : Prop) : Def (fun _ : Point A => b) :=
  ⟨∅,fun _ _ _ => Iff.rfl⟩

lemma neg (h : Def P) : Def fun f => ¬ P f := by
  obtain ⟨C₀,h⟩ := h
  exact ⟨C₀,fun f g hs => (h f g hs).not⟩

lemma both (h : Def P) (k : Def Q) : Def fun f => P f ∧ Q f := by
  obtain ⟨C₀,h⟩ := h
  obtain ⟨D,k⟩ := k
  exact ⟨C₀ ∪ D,fun f g hs =>
    and_congr (h f g (hs.mono Finset.subset_union_left)) (k f g (hs.mono Finset.subset_union_right))⟩

lemma either (h : Def P) (k : Def Q) : Def fun f => P f ∨ Q f := by
  obtain ⟨C₀,h⟩ := h
  obtain ⟨D,k⟩ := k
  exact ⟨C₀ ∪ D,fun f g hs =>
    or_congr (h f g (hs.mono Finset.subset_union_left)) (k f g (hs.mono Finset.subset_union_right))⟩

lemma implies (h : Def P) (k : Def Q) : Def fun f => P f → Q f :=
  (h.neg.either k).congr fun _ => or_iff_not_imp_left.trans (by simp)

lemma allFinite {I : Type} [Finite I] {R : Point A → I → Prop}
    (h : ∀ i, Def (fun f => R f i)) : Def fun f => ∀ i, R f i := by
  let _ := Fintype.ofFinite I
  choose C₀ hc using h
  refine ⟨Finset.univ.biUnion C₀,fun f g hs => forall_congr' fun i => hc i f g ?_⟩
  exact hs.mono (fun c hm => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hm⟩)

lemma someFinite {I : Type} [Finite I] {R : Point A → I → Prop}
    (h : ∀ i, Def (fun f => R f i)) : Def fun f => ∃ i, R f i :=
  (allFinite (R := fun f i => ¬ R f i) (fun i => (h i).neg)).neg.congr fun _ => by simp

lemma lt (a b : A) : Def fun f : Point A => f a < f b := by
  refine ⟨{b-a},?_⟩
  intro f g hs
  have hh : Same (f (b-a)) (g (b-a)) := hs _ (Finset.mem_singleton_self _)
  simpa only [map_sub,sub_pos] using hh.1

lemma le (a b : A) : Def fun f : Point A => f a ≤ f b :=
  (lt b a).neg.congr fun _ => not_lt

lemma eq (a b : A) : Def fun f : Point A => f a = f b :=
  ((le a b).both (le b a)).congr fun _ => le_antisymm_iff.symm

lemma precomp (h : Def P) (i : A →ₐ[ℝ] B) :
    Def fun f : Point B => P (f.comp i) := by
  obtain ⟨C₀,h⟩ := h
  refine ⟨C₀.image i,fun f g hs => h (f.comp i) (g.comp i) ?_⟩
  exact fun c hc => hs _ (Finset.mem_image_of_mem i hc)

noncomputable def extend (f : Point A) (x : ℝ) : Point A[X] :=
  eval₂AlgHom f x (fun _ => Commute.all _ _)

lemma extend_apply (f : Point A) (x : ℝ) (p : A[X]) :
    extend f x p = (p.map f.toRingHom).eval x := by
  rw [Polynomial.eval_map]
  rfl

@[simp] lemma extend_X (f : Point A) (x : ℝ) : extend f x X = x := by
  rw [extend_apply,Polynomial.map_X,eval_X]

@[simp] lemma extend_C (f : Point A) (x : ℝ) :
    (extend f x).comp CAlgHom = f := by
  apply AlgHom.ext
  intro a
  change extend f x (C a) = f a
  rw [extend_apply,Polynomial.map_C,eval_C]
  rfl

lemma ex {R : Point A → ℝ → Prop}
    (h : ∀ (B : Type) [CommRing B] [Algebra ℝ B] (i : A →ₐ[ℝ] B) (z : B),
      Def fun f : Point B => R (f.comp i) (f z)) :
    Def fun f => ∃ x, R f x := by
  obtain ⟨S,hs⟩ := h A[X] CAlgHom X
  obtain ⟨C₀,hc⟩ := project_all S
  have hw : ∀ f g : Point A, Agree C₀ f.toRingHom g.toRingHom →
      (∃ x, R f x) → ∃ y, R g y := by
    rintro f g hfg ⟨x,hx⟩
    obtain ⟨y,hy⟩ := hc _ _ hfg x
    have he : Agree S (extend f x).toRingHom (extend g y).toRingHom := by
      intro p hp
      change Same (extend f x p) (extend g y p)
      rw [extend_apply,extend_apply]
      exact hy p hp
    have hi := hs (extend f x) (extend g y) he
    simp only [extend_C,extend_X] at hi
    exact ⟨y,hi.mp hx⟩
  exact ⟨C₀,fun f g hfg => ⟨hw f g hfg,hw g f (fun c hc => (hfg c hc).symm)⟩⟩

lemma all {R : Point A → ℝ → Prop}
    (h : ∀ (B : Type) [CommRing B] [Algebra ℝ B] (i : A →ₐ[ℝ] B) (z : B),
      Def fun f : Point B => R (f.comp i) (f z)) :
    Def fun f => ∀ x, R f x :=
  (ex (R := fun f x => ¬ R f x) (fun _ _ _ i z => (h _ i z).neg)).neg.congr
    fun _ => by simp

end Def
end HodgePair.RealAlg

namespace HodgePair.RealAlg
open scoped Classical
variable {A B I : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]

namespace Def

theorem exAux (s : Finset I) :
    ∀ {A : Type} [CommRing A] [Algebra ℝ A] {R : Point A → (I → ℝ) → Prop},
    (∀ (B : Type) [CommRing B] [Algebra ℝ B] (i : A →ₐ[ℝ] B) (v : I → B),
      Def fun f : Point B => R (f.comp i) (fun j => f (v j))) →
    Def fun f => ∃ x, (∀ j ∉ s, x j = 0) ∧ R f x := by
  induction s using Finset.induction_on with
  | empty =>
    intro A _ _ R h
    refine (h A (AlgHom.id ℝ A) (fun _ => 0)).congr ?_
    intro f
    simp only [map_zero,AlgHom.comp_id,Finset.notMem_empty,not_false_eq_true,forall_const]
    exact ⟨fun hf => ⟨_,fun _ => rfl,hf⟩,fun ⟨x,hx,hf⟩ => (funext hx : x = fun _ => 0) ▸ hf⟩
  | @insert j s hj ih =>
    intro A _ _ R h
    let P (f : Point A) (t : ℝ) := ∃ x : I → ℝ, (∀ i ∉ s, x i = 0) ∧
      R f (Function.update x j t)
    have hp : Def (fun f => ∃ t, P f t) := by
      apply ex
      intro B _ _ i z
      apply ih (R := fun f x => R (f.comp i) (Function.update x j (f z)))
      intro D _ _ l v
      refine (h D (l.comp i) (Function.update v j (l z))).congr ?_
      intro f
      have he : (fun a => f (Function.update v j (l z) a)) =
          Function.update (fun a => f (v a)) j (f (l z)) := by
        funext a
        by_cases ha : a = j
        · subst a; simp
        simp [ha]
      rw [he]
      rfl
    refine hp.congr ?_
    intro f
    constructor
    · rintro ⟨t,x,hx,hr⟩
      refine ⟨_,?_,hr⟩
      intro a ha
      rw [Finset.mem_insert,not_or] at ha
      rw [Function.update_of_ne ha.1,hx a ha.2]
    · rintro ⟨x,hx,hr⟩
      refine ⟨x j,Function.update x j 0,?_,by simpa using hr⟩
      intro a ha
      by_cases h : a = j
      · subst a; simp
      rw [Function.update_of_ne h,hx a (by simp [h,ha])]

theorem exVec [Finite I] {R : Point A → (I → ℝ) → Prop}
    (h : ∀ (B : Type) [CommRing B] [Algebra ℝ B] (i : A →ₐ[ℝ] B) (v : I → B),
      Def fun f : Point B => R (f.comp i) (fun j => f (v j))) :
    Def fun f => ∃ x, R f x := by
  let _ := Fintype.ofFinite I
  exact (exAux (.univ : Finset I) h).congr fun _ => by simp

theorem allVec [Finite I] {R : Point A → (I → ℝ) → Prop}
    (h : ∀ (B : Type) [CommRing B] [Algebra ℝ B] (i : A →ₐ[ℝ] B) (v : I → B),
      Def fun f : Point B => R (f.comp i) (fun j => f (v j))) :
    Def fun f => ∀ x, R f x :=
  (exVec (R := fun f x => ¬ R f x) (fun _ _ _ i z => (h _ i z).neg)).neg.congr
    fun _ => by simp

end Def

def AlgebraicFn (p : (I → ℝ) → ℝ) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℝ A] (a : I → A), ∃ b : A, ∀ f : Point A,
    p (fun i => f (a i)) = f b

namespace AlgebraicFn
variable {p q : (I → ℝ) → ℝ}

lemma const (c : ℝ) : AlgebraicFn (I := I) fun _ => c :=
  fun A _ _ _ => ⟨algebraMap ℝ A c,fun f => (f.commutes c).symm⟩

lemma coord (i : I) : AlgebraicFn (I := I) fun x => x i :=
  fun _ _ _ a => ⟨a i,fun _ => rfl⟩

lemma add (hp : AlgebraicFn p) (hq : AlgebraicFn q) : AlgebraicFn fun x => p x + q x := by
  intro A _ _ a
  obtain ⟨u,hu⟩ := hp A a
  obtain ⟨v,hv⟩ := hq A a
  exact ⟨u+v,fun f => by simp only [hu,hv,map_add]⟩

lemma mul (hp : AlgebraicFn p) (hq : AlgebraicFn q) : AlgebraicFn fun x => p x * q x := by
  intro A _ _ a
  obtain ⟨u,hu⟩ := hp A a
  obtain ⟨v,hv⟩ := hq A a
  exact ⟨u*v,fun f => by simp only [hu,hv,map_mul]⟩

lemma sum {J : Type} [Fintype J] {r : J → (I → ℝ) → ℝ} (h : ∀ j, AlgebraicFn (r j)) :
    AlgebraicFn fun x => ∑ j, r j x := by
  intro A _ _ a
  choose u hu using fun j => h j A a
  exact ⟨∑ j, u j,fun f => by simp only [hu,map_sum]⟩

end AlgebraicFn
end HodgePair.RealAlg

namespace HodgePair.RealAlg
open Polynomial Set Filter
open scoped Topology

def Tame (P : ℝ → Prop) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℝ A] (z : A), Def (fun f : Point A => P (f z))

def Right (P : ℝ → Prop) (a : ℝ) : Prop :=
  ∃ b, a < b ∧ ∀ x, a < x → x < b → P x

def Left (P : ℝ → Prop) (a : ℝ) : Prop :=
  ∃ b, b < a ∧ ∀ x, b < x → x < a → P x

variable {P Q : ℝ → Prop} {a : ℝ}

theorem Right.and (h : Right P a) (k : Right Q a) : Right (fun x => P x ∧ Q x) a := by
  obtain ⟨u,hu,h⟩ := h
  obtain ⟨v,hv,k⟩ := k
  exact ⟨min u v,lt_min hu hv,fun x hx hy => ⟨h _ hx (lt_min_iff.mp hy).1,k _ hx (lt_min_iff.mp hy).2⟩⟩

theorem Right.imp (h : Right P a) (k : ∀ x, P x → Q x) : Right Q a := by
  obtain ⟨u,hu,h⟩ := h
  exact ⟨u,hu,fun x hx hy => k _ (h _ hx hy)⟩

lemma same_connected {s : Set ℝ} (hc : IsPreconnected s)
    (p : ℝ[X]) (h : ∀ x ∈ s, p ≠ 0 → p.eval x ≠ 0)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : Same (p.eval x) (p.eval y) := by
  by_cases he : p = 0
  · subst p; simp only [eval_zero]; exact Same.refl _
  have hn (u v : ℝ) (hu : u ∈ s) (hv : v ∈ s) (h₁ : p.eval u < 0) (h₂ : 0 < p.eval v) :
      False := by
    obtain ⟨z,hz,hz'⟩ := hc.intermediate_value hu hv p.continuous.continuousOn
      (show 0 ∈ Icc (p.eval u) (p.eval v) from ⟨h₁.le,h₂.le⟩)
    exact h _ hz he hz'
  rcases lt_or_gt_of_ne (h _ hx he) with h₁|h₁ <;>
    rcases lt_or_gt_of_ne (h _ hy he) with h₂|h₂
  · exact same_neg h₁ h₂
  · exact (hn _ _ hx hy h₁ h₂).elim
  · exact (hn _ _ hy hx h₂ h₁).elim
  · exact same_pos h₁ h₂

lemma finite_signs (h : Tame P) (a : ℝ) :
    ∃ c d, c < a ∧ a < d ∧
      (∀ x ∈ Ioo c a, ∀ y ∈ Ioo c a, P x ↔ P y) ∧
      ∀ x ∈ Ioo a d, ∀ y ∈ Ioo a d, P x ↔ P y := by
  obtain ⟨C₀,hc⟩ := h ℝ[X] X
  let Good := {x : ℝ | ∀ p ∈ C₀, p ≠ 0 → p.eval x ≠ 0}
  have hg : Good ∈ 𝓝[≠] a := by
    apply nhdsNE_le_cofinite
    change ∀ᶠ x in cofinite, ∀ p ∈ C₀, p ≠ 0 → p.eval x ≠ 0
    rw [eventually_all_finset]
    intro p _
    by_cases h : p = 0
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    have hp : ∀ᶠ x in (cofinite : Filter ℝ), ¬p.IsRoot x :=
      (finite_setOfPred_isRoot h).compl_mem_cofinite
    exact hp.mono fun _ hx _ => hx
  have hconst : ∀ s ⊆ Good, IsPreconnected s → ∀ x ∈ s, ∀ y ∈ s, P x ↔ P y := by
    intro s hs hpre x hx y hy
    have he := hc (aeval x) (aeval y) (by
      intro p hp
      change Same (aeval x p) (aeval y p)
      change Same (p.eval x) (p.eval y)
      exact same_connected hpre p (fun z hz => hs hz p hp) hx hy)
    simpa using he
  have hl : Good ∈ 𝓝[<] a := nhdsWithin_mono a (show Iio a ⊆ {a}ᶜ from fun _ h => h.ne) hg
  have hr : Good ∈ 𝓝[>] a := nhdsWithin_mono a (show Ioi a ⊆ {a}ᶜ from fun _ h => h.ne') hg
  obtain ⟨c,hc,h₁⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hl
  obtain ⟨d,hd,h₂⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hr
  exact ⟨c,d,hc,hd,hconst _ h₁ isPreconnected_Ioo,hconst _ h₂ isPreconnected_Ioo⟩

lemma Tame.right (h : Tame P) (a : ℝ) : Right P a ∨ Right (fun t => ¬ P t) a := by
  obtain ⟨_,d,_,hd,_,he⟩ := finite_signs h a
  obtain ⟨t,h₁,h₂⟩ := exists_between hd
  by_cases ht : P t
  · exact Or.inl ⟨_,hd,fun x hx hy => (he t ⟨h₁,h₂⟩ x ⟨hx,hy⟩).mp ht⟩
  exact Or.inr ⟨_,hd,fun x hx hy => (he t ⟨h₁,h₂⟩ x ⟨hx,hy⟩).not.mp ht⟩

lemma Tame.left (h : Tame P) (a : ℝ) : Left P a ∨ Left (fun t => ¬ P t) a := by
  obtain ⟨c,_,hc,_,he,_⟩ := finite_signs h a
  obtain ⟨t,h₁,h₂⟩ := exists_between hc
  by_cases ht : P t
  · exact Or.inl ⟨_,hc,fun x hx hy => (he t ⟨h₁,h₂⟩ x ⟨hx,hy⟩).mp ht⟩
  exact Or.inr ⟨_,hc,fun x hx hy => (he t ⟨h₁,h₂⟩ x ⟨hx,hy⟩).not.mp ht⟩

end HodgePair.RealAlg

namespace HodgePair.RealAlg
open Set
variable {g : ℝ → ℝ}

lemma Left.imp {a : ℝ} {P Q : ℝ → Prop} (h : Left P a) (k : ∀ x, P x → Q x) : Left Q a := by
  obtain ⟨u,hu,h⟩ := h
  exact ⟨u,hu,fun x hx hy => k _ (h _ hx hy)⟩

def RealGraph (g : ℝ → ℝ) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℝ A] (x y : A),
    Def (fun f : Point A => g (f x) = f y)

lemma RealGraph.le (h : RealGraph g) {A : Type} [CommRing A] [Algebra ℝ A] (x y : A) :
    Def (fun f : Point A => g (f x) ≤ g (f y)) := by
  have h' : Def (fun f : Point A =>
      ∃ u v : ℝ, g (f x) = u ∧ g (f y) = v ∧ u ≤ v) := by
    apply Def.ex
    intro B _ _ i u
    apply Def.ex
    intro D _ _ j v
    exact (h D (j (i x)) (j u)).both ((h D (j (i y)) v).both (Def.le _ _))
  exact h'.congr fun _ => by simp

lemma RealGraph.right (h : RealGraph g) :
    Tame (fun t => Right (fun u => g t ≤ g u) t) := by
  intro A _ _ t
  unfold Right
  apply Def.ex
  intro B _ _ i v
  refine (Def.lt (i t) v).both ?_
  apply Def.all
  intro D _ _ j u
  exact (Def.lt (j (i t)) u).implies ((Def.lt u (j v)).implies (h.le _ _))

lemma RealGraph.left (h : RealGraph g) :
    Tame (fun t => Left (fun u => g u ≤ g t) t) := by
  intro A _ _ t
  unfold Left
  apply Def.ex
  intro B _ _ i v
  refine (Def.lt v (i t)).both ?_
  apply Def.all
  intro D _ _ j u
  exact (Def.lt (j v) u).implies ((Def.lt u (j (i t))).implies (h.le _ _))

lemma RealGraph.otherRight (h : RealGraph g) (t : ℝ)
    (hn : ¬ Right (fun u => g t ≤ g u) t) : Right (fun u => g u < g t) t := by
  have ht : Tame (fun u => g t ≤ g u) := by
    intro A _ _ u
    exact (h.le (algebraMap ℝ A t) u).congr fun f => by rw [f.commutes]; rfl
  exact ((ht.right t).resolve_left hn).imp fun _ hu => lt_of_not_ge hu

lemma RealGraph.otherLeft (h : RealGraph g) (t : ℝ)
    (hn : ¬ Left (fun u => g u ≤ g t) t) : Left (fun u => g t < g u) t := by
  have ht : Tame (fun u => g u ≤ g t) := by
    intro A _ _ u
    exact (h.le u (algebraMap ℝ A t)).congr fun f => by rw [f.commutes]; rfl
  exact ((ht.left t).resolve_left hn).imp fun _ hu => lt_of_not_ge hu

end HodgePair.RealAlg

namespace HodgePair.RealAlg
open Set
variable {a b : ℝ}

lemma order_of_germs (g : ℝ → ℝ) (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, Left (fun x => g x ≤ g t) t ∧ Right (fun x => g t ≤ g x) t) :
    g a ≤ g b := by
  let s := {x ∈ Icc a b | g a ≤ g x}
  have ha : a ∈ s := ⟨⟨le_rfl,hab⟩,le_rfl⟩
  have hb : b ∈ upperBounds s := fun _ hx => hx.1.2
  let r := sSup s
  have hr : r ∈ Icc a b := ⟨le_csSup ⟨_,hb⟩ ha,csSup_le ⟨_,ha⟩ hb⟩
  obtain ⟨⟨l,hl,h₁⟩,⟨u,hu,h₂⟩⟩ := h r hr
  obtain ⟨t,ht,hlt⟩ := exists_lt_of_lt_csSup (s := s) ⟨_,ha⟩ hl
  have htr : t ≤ r := le_csSup ⟨_,hb⟩ ht
  have hgr : g a ≤ g r := ht.2.trans (htr.eq_or_lt.elim (fun he => he ▸ le_rfl) (h₁ _ hlt))
  rcases hr.2.eq_or_lt with he|hlt'
  · exact he ▸ hgr
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min hlt' hu)
  have hxs : x ∈ s := ⟨⟨hr.1.trans hx.le,(lt_min_iff.mp hx').1.le⟩,
    hgr.trans (h₂ x hx (lt_min_iff.mp hx').2)⟩
  exact (hx.not_ge (le_csSup ⟨_,hb⟩ hxs)).elim

lemma overlap {L R : ℝ → ℝ → Prop} (hab : a < b)
    (h : ∀ t ∈ Ioo a b, Left (L t) t ∧ Right (R t) t) :
    ∃ x y, x < y ∧ L y x ∧ R x y := by
  classical
  have aux (t : Ioo a b) : ∃ q : ℚ × ℚ,
      (q.1 : ℝ) < t.val ∧ t.val < (q.2 : ℝ) ∧
      (∀ x, (q.1 : ℝ) < x → x < t.val → L t.val x) ∧
      ∀ x, t.val < x → x < (q.2 : ℝ) → R t.val x := by
    obtain ⟨⟨l,hl,h₁⟩,⟨u,hu,h₂⟩⟩ := h t t.prop
    obtain ⟨p,hp,hp'⟩ := exists_rat_btwn hl
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hu
    exact ⟨(p,q),hp',hq,fun x hx => h₁ x (hp.trans hx),fun x hx hy => h₂ x hx (hy.trans hq')⟩
  choose f hf using aux
  by_contra hn
  have hh (x y : Ioo a b) (he : f x = f y) (hxy : x.val < y.val) : False := by
    have hy := hf y
    rw [← he] at hy
    exact hn ⟨x,y,hxy,hy.2.2.1 _ (hf x).1 hxy,(hf x).2.2.2 _ hxy hy.2.1⟩
  have hi : Function.Injective f := by
    intro x y he
    rcases lt_trichotomy x.val y.val with hxy|hxy|hxy
    · exact (hh x y he hxy).elim
    · exact Subtype.ext hxy
    exact (hh y x he.symm hxy).elim
  exact hab.not_ge (Cardinal.Real.Ioo_countable_iff.mp (Set.countable_coe_iff.mp (hi.countable)))

end HodgePair.RealAlg

namespace HodgePair.RealAlg
open Set

def Ordered (g : ℝ → ℝ) (s : Set ℝ) := MonotoneOn g s ∨ AntitoneOn g s

theorem RealGraph.monotone {g : ℝ → ℝ} (h : RealGraph g) (a : ℝ) :
    ∃ b, a < b ∧ Ordered g (Ioo a b) := by
  rcases h.left.right a with hl|hl <;> rcases h.right.right a with hr|hr
  · obtain ⟨b,hb,hg⟩ := hl.and hr
    refine ⟨b,hb,.inl ?_⟩
    intro x hx y hy hxy
    exact order_of_germs g hxy fun t ht => hg _ (hx.1.trans_le ht.1) (ht.2.trans_lt hy.2)
  · obtain ⟨b,hb,hg⟩ := hl.and hr
    obtain ⟨x,y,_,hy,hx⟩ := overlap (L := fun t u => g u ≤ g t) (R := fun t u => g u < g t)
      hb fun t ht => ⟨(hg t ht.1 ht.2).1,h.otherRight t (hg t ht.1 ht.2).2⟩
    exact (hx.not_ge hy).elim
  · obtain ⟨b,hb,hg⟩ := hl.and hr
    obtain ⟨x,y,_,hy,hx⟩ := overlap (L := fun t u => g t < g u) (R := fun t u => g t ≤ g u)
      hb fun t ht => ⟨h.otherLeft t (hg t ht.1 ht.2).1,(hg t ht.1 ht.2).2⟩
    exact (hy.not_ge hx).elim
  obtain ⟨b,hb,hg⟩ := hl.and hr
  refine ⟨b,hb,.inr ?_⟩
  intro x hx y hy hxy
  refine neg_le_neg_iff.mp (order_of_germs (fun u => -g u) hxy ?_)
  intro t ht
  obtain ⟨h₁,h₂⟩ := hg t (hx.1.trans_le ht.1) (ht.2.trans_lt hy.2)
  exact ⟨(h.otherLeft t h₁).imp fun _ hu => neg_le_neg hu.le,
    (h.otherRight t h₂).imp fun _ hu => neg_le_neg hu.le⟩

lemma Ordered.mono {g : ℝ → ℝ} {s t : Set ℝ} (h : Ordered g s) (hst : t ⊆ s) :
    Ordered g t := h.imp (·.mono hst) (·.mono hst)

lemma restrict_right {I : Type} [Finite I] {P : I → ℝ → Prop} {a b : ℝ} (hab : a < b)
    (h : ∀ i, ∃ c, a < c ∧ P i c)
    (d : ∀ i x y, x ≤ y → P i y → P i x) :
    ∃ c, a < c ∧ c ≤ b ∧ ∀ i, P i c := by
  classical
  let _ := Fintype.ofFinite I
  have aux (s : Finset I) : ∃ c, a < c ∧ c ≤ b ∧ ∀ i ∈ s, P i c := by
    induction s using Finset.induction_on with
    | empty => exact ⟨b,hab,le_rfl,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨x,hx,hx',hp⟩ := ih
      obtain ⟨y,hy,hi⟩ := h i
      refine ⟨min x y,lt_min hx hy,(min_le_left _ _).trans hx',?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact d _ _ _ (min_le_right _ _) hi
      exact d _ _ _ (min_le_left _ _) (hp j hj)
  obtain ⟨c,hc,h₁,h₂⟩ := aux .univ
  exact ⟨c,hc,h₁,fun i => h₂ i (Finset.mem_univ _)⟩

end HodgePair.RealAlg

namespace HodgePair.RealAlg
open Set
open scoped Classical
variable {I : Type} [Finite I]

structure Family (S : ℝ → Set (I → ℝ)) : Prop where
  compact : ∀ t, IsCompact (S t)
  formula : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (t : A) (x : I → A),
    Def fun f : Point A => (fun i => f (x i)) ∈ S (f t)

namespace Family

variable {S : ℝ → Set (I → ℝ)} {p : (I → ℝ) → ℝ}

def best (S : ℝ → Set (I → ℝ)) (p : (I → ℝ) → ℝ) (t : ℝ) :=
  {x ∈ S t | ∀ y ∈ S t, p x ≤ p y}

lemma improve (h : Family S) (hp : AlgebraicFn p) (hc : Continuous p) :
    Family (best S p) := by
  constructor
  · intro t
    have he : best S p t = S t ∩ ⋂ y ∈ S t, {x | p x ≤ p y} := by
      ext x
      simp [best]
    rw [he]
    exact (h.compact t).inter_right (isClosed_biInter fun y _ => isClosed_le hc continuous_const)
  intro A _ _ t x
  refine (h.formula A t x).both ?_
  apply Def.allVec
  intro B _ _ i y
  refine (h.formula B (i t) y).implies ?_
  obtain ⟨u,hu⟩ := hp B (i ∘ x)
  obtain ⟨v,hv⟩ := hp B y
  exact (Def.le u v).congr fun f => by rw [← hu,← hv]; rfl

omit [Finite I] in
lemma achieve (h : Family S) (hc : Continuous p) (t : ℝ) (ht : (S t).Nonempty) :
    (best S p t).Nonempty := by
  obtain ⟨x,hx,hi⟩ := (h.compact t).exists_isMinOn ht hc.continuousOn
  exact ⟨x,hx,fun y hy => hi hy⟩

lemma narrow (h : Family S) (s : Finset I) :
    ∃ T : ℝ → Set (I → ℝ), Family T ∧ (∀ t, T t ⊆ S t) ∧
      (∀ t, (S t).Nonempty → (T t).Nonempty) ∧
      ∀ t, ∀ x ∈ T t, ∀ y ∈ T t, ∀ i ∈ s, x i = y i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨S,h,fun _ => Subset.rfl,fun _ => id,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨T,k,hsub,hn,he⟩ := ih
    refine ⟨best T (fun x => x i),k.improve (.coord i) (continuous_apply i),
      fun t _ hx => hsub t hx.1,fun t ht => k.achieve (continuous_apply i) t (hn t ht),?_⟩
    intro t x hx y hy j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
    exact he t x hx.1 y hy.1 _ hj

lemma unique (h : Family S) :
    ∃ T : ℝ → Set (I → ℝ), Family T ∧ (∀ t, T t ⊆ S t) ∧
      (∀ t, (S t).Nonempty → (T t).Nonempty) ∧ ∀ t, (T t).Subsingleton := by
  let _ := Fintype.ofFinite I
  obtain ⟨T,k,hsub,hn,he⟩ := h.narrow .univ
  exact ⟨T,k,hsub,hn,fun t x hx y hy => funext fun i => he t x hx y hy i (Finset.mem_univ _)⟩

lemma select (h : Family S) :
    ∃ z : ℝ → I → ℝ, (∀ t, (S t).Nonempty → z t ∈ S t) ∧
      ∀ p, AlgebraicFn p → RealGraph (fun t => p (z t)) := by
  obtain ⟨T,k,hsub,hn,he⟩ := h.unique
  let z : ℝ → I → ℝ := fun t => if ht : (T t).Nonempty then ht.choose else 0
  have hz (t) (ht : (T t).Nonempty) : z t ∈ T t := by
    simp only [z,dif_pos ht]
    exact ht.choose_spec
  refine ⟨z,fun t ht => hsub t (hz t (hn t ht)),?_⟩
  intro p hp A _ _ t u
  have hf : Def (fun f : Point A => ∃ x ∈ T (f t), p x = f u) := by
    apply Def.exVec
    intro B _ _ i x
    obtain ⟨v,hv⟩ := hp B x
    exact (k.formula B (i t) x).both ((Def.eq v (i u)).congr fun f => by rw [hv]; rfl)
  have hm : Def (fun f : Point A => (T (f t)).Nonempty) := by
    unfold Set.Nonempty
    apply Def.exVec
    intro B _ _ i x
    exact k.formula B (i t) x
  have h0 : Def (fun f : Point A => p 0 = f u) :=
    (Def.eq (algebraMap ℝ A (p 0)) u).congr fun f => by rw [f.commutes]; rfl
  refine (hf.either (hm.neg.both h0)).congr ?_
  intro f
  constructor
  · rintro (⟨x,hx,hy⟩|⟨hx,hy⟩)
    · change p (z (f t)) = f u
      rw [he _ (hz _ ⟨x,hx⟩) hx]
      exact hy
    simpa only [z,dif_neg hx] using hy
  intro ht
  by_cases hx : (T (f t)).Nonempty
  · exact Or.inl ⟨_,hz _ hx,ht⟩
  exact Or.inr ⟨hx,by simpa only [z,dif_neg hx] using ht⟩

end Family
end HodgePair.RealAlg

namespace HodgePair.RealAlg
open Set
variable {I : Type} [Fintype I]
variable {F G : (I → ℝ) → ℝ}

structure LevelPath (F G : (I → ℝ) → ℝ) (z : ℝ → I → ℝ) (d : ℝ) : Prop where
  pos : 0 < d
  small : d ≤ 1
  level : ∀ t ∈ Ioo 0 d, F (z t) = t
  least : ∀ t ∈ Ioo 0 d, ∀ x, F x = t → G (z t) ≤ G x
  coords : ∀ i, Ordered (fun t => z t i) (Ioo 0 d)
  cost : MonotoneOn (fun t => G (z t)) (Ioo 0 d)

lemma small_values {E : Type} [TopologicalSpace E] {f g : E → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hk : IsCompact {x | f x ≤ 1}) (hn : ∀ x, 0 ≤ f x)
    (hz : ∀ x, f x = 0 → g x = 0) {r : ℝ} (hr : 0 < r) :
    ∃ δ > (0 : ℝ), ∀ x, f x < δ → g x < r := by
  let K := {x | f x ≤ 1} ∩ {x | r ≤ g x}
  have hc : IsCompact K := hk.inter_right (isClosed_le continuous_const hg)
  rcases K.eq_empty_or_nonempty with he|he
  · refine ⟨1,one_pos,fun x hx => lt_of_not_ge fun h => ?_⟩
    have hy : x ∈ K := ⟨hx.le,h⟩
    exact Set.notMem_empty _ (he ▸ hy)
  obtain ⟨x,hx,hi⟩ := hc.exists_isMinOn he hf.continuousOn
  have hpos : 0 < f x := (hn x).lt_of_ne fun h =>
    hr.not_ge ((show r ≤ g x from hx.2).trans_eq (hz x h.symm))
  exact ⟨f x,hpos,fun y hy => lt_of_not_ge fun h => hy.not_ge (hi ⟨hy.le.trans hx.1,h⟩)⟩

omit [Fintype I] in
lemma levelFamily (hf : Continuous F) (af : AlgebraicFn F) (hk : IsCompact {x | F x ≤ 1}) :
    Family (fun t => {x | F x = t ∧ t ≤ 1}) := by
  constructor
  · intro t
    exact hk.of_isClosed_subset ((isClosed_eq hf continuous_const).inter isClosed_const)
      (fun _ hx => le_trans hx.1.le hx.2)
  intro A _ _ t x
  obtain ⟨u,hu⟩ := af A x
  exact ((Def.eq u t).both (Def.le t 1)).congr fun f => by
    simp only [mem_ofPred_eq,hu,map_one]

theorem level_path (hf : Continuous F) (af : AlgebraicFn F)
    (hg : Continuous G) (ag : AlgebraicFn G)
    (hk : IsCompact {x | F x ≤ 1}) (hn : ∀ x, 0 ≤ F x) (hn' : ∀ x, 0 ≤ G x)
    (hz : ∀ x, F x = 0 → G x = 0)
    {x₀ x₁} (h₀ : F x₀ = 0) (h₁ : 0 < F x₁) :
    ∃ z d, LevelPath F G z d := by
  have H := levelFamily hf af hk
  obtain ⟨z,hz',hdef⟩ := (H.improve ag hg).select
  obtain ⟨b,hb,ho⟩ := (hdef G ag).monotone 0
  obtain ⟨d,hd,hd',hc⟩ := restrict_right
    (P := fun i c => Ordered (fun t => z t i) (Ioo 0 c))
    (lt_min (lt_min hb h₁) one_pos)
    (fun i => (hdef _ (.coord i)).monotone 0)
    (fun _ _ _ h hx => hx.mono (Ioo_subset_Ioo_right h))
  obtain ⟨hd₁,hd₂⟩ := le_min_iff.mp hd'
  obtain ⟨hd₃,hd₄⟩ := le_min_iff.mp hd₁
  have hmin (t) (ht : t ∈ Ioo 0 d) :
      F (z t) = t ∧ ∀ y, F y = t → G (z t) ≤ G y := by
    obtain ⟨x,hx⟩ := intermediate_value_univ x₀ x₁ hf (show t ∈ Icc (F x₀) (F x₁) from
      ⟨h₀.trans_le ht.1.le,ht.2.le.trans hd₄⟩)
    have hm := hz' t (H.achieve hg t ⟨x,hx,ht.2.le.trans hd₂⟩)
    exact ⟨hm.1.1,fun y hy => hm.2 y ⟨hy,ht.2.le.trans hd₂⟩⟩
  refine ⟨z,d,hd,hd₂,fun t ht => (hmin t ht).1,fun t ht => (hmin t ht).2,hc,?_⟩
  rcases ho.mono (Ioo_subset_Ioo_right hd₃) with hm|hm
  · exact hm
  intro x hx y _ _
  refine le_trans (le_of_not_gt fun hp => ?_) (hn' (z y))
  obtain ⟨δ,hδ,hs⟩ := small_values hf hg hk hn hz hp
  obtain ⟨t,ht,hu⟩ := exists_between (lt_min hx.1 hδ)
  obtain ⟨htx,htδ⟩ := lt_min_iff.mp hu
  have htt : t ∈ Ioo 0 d := ⟨ht,htx.trans hx.2⟩
  exact (hs (z t) ((hmin t htt).1.trans_lt htδ)).not_ge (hm htt hx htx.le)

end HodgePair.RealAlg

namespace HodgePair.RealAlg
open Set
variable {I : Type} [Fintype I] {z : ℝ → I → ℝ} {d : ℝ}

structure Gauge (S : ℝ → ℝ) (d : ℝ) : Prop where
  zero : S 0 = 0
  mono : MonotoneOn S (Ico 0 d)
  small : ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ t ∈ Ico 0 δ, S t < ε

lemma variation {K : Set (I → ℝ)} (hk : IsCompact K)
    (hz : ∀ t ∈ Ioo 0 d, z t ∈ K)
    (ho : ∀ i, Ordered (fun t => z t i) (Ioo 0 d)) :
    ∃ R : ℝ → ℝ, BddBelow (R '' Ioo 0 d) ∧
      ∀ s ∈ Ioo 0 d, ∀ t ∈ Ioo 0 d, s ≤ t → ‖z t - z s‖ ≤ R t - R s := by
  classical
  have ha (i : I) : ∃ p : (I → ℝ) → ℝ, Continuous p ∧
      ∀ s ∈ Ioo 0 d, ∀ t ∈ Ioo 0 d, s ≤ t → p (z t) - p (z s) = ‖(z t - z s) i‖ := by
    rcases ho i with h|h
    · refine ⟨fun x => x i,continuous_apply i,fun s hs t ht hst => ?_⟩
      rw [Pi.sub_apply,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (h hs ht hst))]
    refine ⟨fun x => -x i,(continuous_apply i).neg,fun s hs t ht hst => ?_⟩
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (h hs ht hst))]
    ring
  choose p hp he using ha
  let f (x) := ∑ i, p i x
  have hf : Continuous f := continuous_finsetSum _ fun i _ => hp i
  refine ⟨fun t => f (z t),(hk.image hf).bddBelow.mono ?_,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact ⟨_,hz t ht,rfl⟩
  intro s hs t ht hst
  unfold f
  rw [← Finset.sum_sub_distrib]
  simp_rw [fun i => he i s hs t ht hst]
  exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr
    fun i => Finset.single_le_sum (f := fun j => ‖(z t - z s) j‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

lemma normalize_variation (hd : 0 < d) {R : ℝ → ℝ} (hb : BddBelow (R '' Ioo 0 d))
    (h : ∀ s ∈ Ioo 0 d, ∀ t ∈ Ioo 0 d, s ≤ t → ‖z t - z s‖ ≤ R t - R s) :
    ∃ S, Gauge S d ∧
      ∀ s ∈ Ioo 0 d, ∀ t ∈ Ioo 0 d, s ≤ t → ‖z t - z s‖ ≤ S t - S s := by
  let L := sInf (R '' Ioo 0 d)
  let S (t : ℝ) := if 0 < t then R t - L else 0
  have hs (t) (ht : t ∈ Ioo 0 d) : S t = R t - L := if_pos ht.1
  have hl (t) (ht : t ∈ Ioo 0 d) : L ≤ R t := csInf_le hb (mem_image_of_mem R ht)
  have hh (s) (h₁ : s ∈ Ioo 0 d) (t) (h₂ : t ∈ Ioo 0 d) (hst : s ≤ t) :
      ‖z t - z s‖ ≤ S t - S s := by
    rw [hs _ h₁,hs _ h₂,sub_sub_sub_cancel_right]
    exact h s h₁ t h₂ hst
  have hm : MonotoneOn S (Ico 0 d) := by
    intro s hs' t ht hst
    rcases hs'.1.eq_or_lt with he|he
    · subst s
      simp only [S,lt_self_iff_false,↓reduceIte]
      split
      · exact sub_nonneg.mpr (hl _ ⟨by assumption,ht.2⟩)
      exact le_rfl
    exact sub_nonneg.mp ((norm_nonneg _).trans
      (hh _ ⟨he,hs'.2⟩ _ ⟨he.trans_le hst,ht.2⟩ hst))
  refine ⟨S,⟨by simp [S],hm,?_⟩,hh⟩
  intro ε hε
  obtain ⟨_,⟨v,hv,rfl⟩,hu⟩ := exists_lt_of_csInf_lt
    ((nonempty_Ioo.mpr hd).image R) (show L < ε + L from lt_add_of_pos_left _ hε)
  refine ⟨v,hv.1,fun t ht => ?_⟩
  have hv' : S v < ε := by rw [hs v hv]; exact sub_lt_iff_lt_add.mpr hu
  exact lt_of_le_of_lt (hm ⟨ht.1,ht.2.trans hv.2⟩ ⟨hv.1.le,hv.2⟩ ht.2.le) hv'

end HodgePair.RealAlg

namespace HodgePair.RealAlg
open Set Filter Asymptotics
open scoped Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : E → ℝ} {z : ℝ → E} {S : ℝ → ℝ} {d u v K : ℝ}

lemma point_bound {x : E} (hf : DifferentiableAt ℝ F x)
    (hK : ‖fderiv ℝ F x‖ ≤ K) {ε : ℝ} (he : 0 < ε) :
    ∃ ρ > (0 : ℝ), ∀ y, ‖y - x‖ < ρ → ‖F y - F x‖ ≤ (K + ε) * ‖y - x‖ := by
  have hl := isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp hf.hasFDerivAt) he
  obtain ⟨ρ,hρ,hb⟩ := Metric.mem_nhds_iff.mp hl
  refine ⟨ρ,hρ,fun y hy => ?_⟩
  have hm : ‖F y - F x - (fderiv ℝ F x) (y-x)‖ ≤ ε * ‖y-x‖ :=
    hb (show y ∈ Metric.ball x ρ by rwa [Metric.mem_ball,dist_eq_norm])
  have ha := ((fderiv ℝ F x).le_opNorm (y-x)).trans
    (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
  rw [add_mul,add_comm (K * _)]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hm ha)

lemma chosen_bound (hf : Differentiable ℝ F)
    (hz : ∀ t ∈ Ioo 0 d, F (z t) = t)
    {t : ℝ} (ht : t ∈ Ioo 0 d) (hK : ‖fderiv ℝ F (z t)‖ ≤ K)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s in 𝓝 t, s ∈ Ioo 0 d ∧ |s - t| ≤ (K + ε) * ‖z s - z t‖ := by
  obtain ⟨ρ,hρ,hb⟩ := point_bound (hf _) hK he
  filter_upwards [Ioo_mem_nhds ht.1 ht.2, Metric.ball_mem_nhds t (mul_pos he hρ)] with s hs hs'
  refine ⟨hs,?_⟩
  rcases lt_or_ge ‖z s - z t‖ ρ with h|h
  · simpa only [hz s hs,hz t ht,Real.norm_eq_abs] using hb (z s) h
  rw [Metric.mem_ball,Real.dist_eq] at hs'
  exact hs'.le.trans (mul_le_mul (le_add_of_nonneg_left ((norm_nonneg _).trans hK))
    h hρ.le (add_nonneg ((norm_nonneg _).trans hK) he.le))

lemma secant (hf : Differentiable ℝ F)
    (hz : ∀ t ∈ Ioo 0 d, F (z t) = t)
    (hs : ∀ s ∈ Ioo 0 d, ∀ t ∈ Ioo 0 d, s ≤ t → ‖z t - z s‖ ≤ S t - S s)
    (hu : u ∈ Ioo 0 d) (hv : v ∈ Ioo 0 d) (huv : u ≤ v)
    (hK : ∀ t ∈ Icc u v, ‖fderiv ℝ F (z t)‖ ≤ K) :
    v - u ≤ K * (S v - S u) := by
  have hc : 0 ≤ K := (norm_nonneg _).trans (hK u ⟨le_rfl,huv⟩)
  have haux (ε : ℝ) (he : 0 < ε) : v - u ≤ (K+ε) * (S v - S u) := by
    let g (t : ℝ) := (K+ε)*S t - t
    have hg : g u ≤ g v := by
      apply order_of_germs _ huv
      intro t ht
      have ht' : t ∈ Ioo 0 d := ⟨hu.1.trans_le ht.1,ht.2.trans_lt hv.2⟩
      have hb := chosen_bound hf hz ht' (hK t ht) he
      obtain ⟨l,hl,h₁⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
        (show {s | s ∈ Ioo 0 d ∧ |s - t| ≤ (K+ε) * ‖z s - z t‖} ∈ 𝓝[<] t from
          nhdsWithin_le_nhds hb)
      obtain ⟨r,hr,h₂⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
        (show {s | s ∈ Ioo 0 d ∧ |s - t| ≤ (K+ε) * ‖z s - z t‖} ∈ 𝓝[>] t from
          nhdsWithin_le_nhds hb)
      refine ⟨⟨l,hl,?_⟩,⟨r,hr,?_⟩⟩
      · intro s hls hst
        obtain ⟨h₀,h₃⟩ := h₁ (show s ∈ Ioo l t from ⟨hls,hst⟩)
        rw [abs_of_neg (sub_neg.mpr hst),norm_sub_rev] at h₃
        have := h₃.trans (mul_le_mul_of_nonneg_left (hs _ h₀ _ ht' hst.le) (add_nonneg hc he.le))
        unfold g
        linarith only [this]
      intro s hts hsr
      obtain ⟨h₀,h₃⟩ := h₂ (show s ∈ Ioo t r from ⟨hts,hsr⟩)
      rw [abs_of_pos (sub_pos.mpr hts)] at h₃
      have := h₃.trans (mul_le_mul_of_nonneg_left (hs _ ht' _ h₀ hts.le) (add_nonneg hc he.le))
      unfold g
      linarith only [this]
    unfold g at hg
    linarith only [hg]
  have hh : Tendsto (fun ε => (K + ε) * (S v - S u)) (𝓝[>] (0 : ℝ)) (𝓝 (K * (S v - S u))) := by
    simpa only [add_zero,id_eq] using (tendsto_const_nhds (x := K) |>.add
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0))).mul
        (tendsto_const_nhds (x := S v - S u))
  exact ge_of_tendsto hh (eventually_mem_nhdsWithin.mono fun ε hε => haux ε hε)

end HodgePair.RealAlg

namespace HodgePair.RealAlg
open Set

variable {E : Type}
variable {F G : E → ℝ} {d C : ℝ} {S : ℝ → ℝ}

structure Slope (F G : E → ℝ) (C : ℝ) (S : ℝ → ℝ) (d : ℝ) : Prop where
  pos : 0 < d
  small : d ≤ 1
  gauge : Gauge S d
  bound : ∀ x, F x < d → ∀ u, 0 ≤ u → u ≤ F x →
    F x - u ≤ C * Real.sqrt (G x) * (S (F x) - S u)

lemma Slope.positive (h : Slope F G C S d) (x : E) (hx : F x ∈ Ioo 0 d) :
    0 < G x := by
  by_contra! hn
  have h' := h.bound _ hx.2 0 le_rfl hx.1.le
  rw [Real.sqrt_eq_zero_of_nonpos hn,mul_zero,zero_mul,sub_zero] at h'
  exact hx.1.not_ge h'

lemma secant_zero {K v u : ℝ} (hs : Gauge S d) (hv : v ∈ Ioo 0 d)
    (hk : 0 ≤ K) (h : ∀ w, 0 < w → w ≤ v → v - w ≤ K * (S v - S w))
    (hu : 0 ≤ u) (huv : u ≤ v) : v - u ≤ K * (S v - S u) := by
  rcases hu.eq_or_lt with rfl|hu
  · apply le_of_forall_pos_le_add
    intro ε hε
    let t := min ε v
    have ht : 0 < t := lt_min hε hv.1
    have htv : t ≤ v := min_le_right _ _
    have hm := hs.mono (show (0:ℝ) ∈ Ico 0 d from ⟨le_rfl,hv.1.trans hv.2⟩)
      (show t ∈ Ico 0 d from ⟨ht.le,htv.trans_lt hv.2⟩) ht.le
    have ha := (h t ht htv).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hm (S v)) hk)
    linarith only [ha,show t ≤ ε from min_le_left _ _]
  exact h _ hu huv

variable {I : Type} [Fintype I]

theorem slope_control {f g : (I → ℝ) → ℝ}
    (hf : Differentiable ℝ f) (af : AlgebraicFn f)
    (hg : Continuous g) (ag : AlgebraicFn g)
    (hk : IsCompact {x | f x ≤ 1}) (hn : ∀ x, 0 ≤ f x) (hn' : ∀ x, 0 ≤ g x)
    (hz : ∀ x, f x = 0 → g x = 0)
    (hC : 0 ≤ C) (hbound : ∀ x, ‖fderiv ℝ f x‖ ≤ C * Real.sqrt (g x))
    {x₀ x₁} (h₀ : f x₀ = 0) (h₁ : 0 < f x₁) :
    ∃ S d, Slope f g C S d := by
  obtain ⟨z,d,h⟩ := level_path hf.continuous af hg ag hk hn hn' hz h₀ h₁
  have hK (t) (ht : t ∈ Ioo 0 d) : z t ∈ {x | f x ≤ 1} :=
    (h.level t ht).trans_le (ht.2.le.trans h.small)
  obtain ⟨R,hb,hR⟩ := variation hk hK h.coords
  obtain ⟨S,hs,hS⟩ := normalize_variation h.pos hb hR
  refine ⟨S,d,h.pos,h.small,hs,?_⟩
  intro x hx u hu hu'
  rcases (hn x).eq_or_lt with he|he
  · have he' := le_antisymm (hu'.trans he.ge) hu
    rw [he',← he,sub_self,sub_self,mul_zero]
  have hv : f x ∈ Ioo 0 d := ⟨he,hx⟩
  refine secant_zero hs hv (mul_nonneg hC (Real.sqrt_nonneg _)) ?_ hu hu'
  intro w hw hw'
  refine secant hf h.level hS ⟨hw,hw'.trans_lt hx⟩ hv hw' ?_
  intro t ht
  have ht' : t ∈ Ioo 0 d := ⟨hw.trans_le ht.1,ht.2.trans_lt hx⟩
  exact (hbound _).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    ((h.cost ht' hv ht.2).trans (h.least _ hv x rfl))) hC)

end HodgePair.RealAlg

namespace HodgePair.RealAlg
variable {I : Type} [Fintype I]

structure PolyFn (p : (I → ℝ) → ℝ) : Prop where
  alg : AlgebraicFn p
  smooth : ContDiff ℝ (1+1) p
  linear : ∀ v, AlgebraicFn fun x => fderiv ℝ p x v

namespace PolyFn
variable {p q : (I → ℝ) → ℝ}

lemma diff (hp : PolyFn p) : Differentiable ℝ p :=
  hp.smooth.differentiable (by decide)

lemma deriv (hp : PolyFn p) : ContDiff ℝ 1 (fderiv ℝ p) :=
  (contDiff_succ_iff_fderiv.mp hp.smooth).2.2

lemma const (c : ℝ) : PolyFn (I := I) fun _ => c := by
  refine ⟨.const c,contDiff_const,fun v => ?_⟩
  simpa using (AlgebraicFn.const (I := I) 0)

lemma coord (i : I) : PolyFn (I := I) fun x => x i := by
  refine ⟨.coord i,contDiff_apply ℝ ℝ i,fun v => ?_⟩
  simp_rw [(hasFDerivAt_apply (𝕜 := ℝ) i (F' := fun _ : I => ℝ) _).fderiv]
  exact .const (v i)

lemma add (hp : PolyFn p) (hq : PolyFn q) : PolyFn fun x => p x + q x := by
  refine ⟨hp.alg.add hq.alg,hp.smooth.add hq.smooth,fun v => ?_⟩
  simp_rw [fderiv_fun_add (hp.diff _) (hq.diff _),add_apply]
  exact (hp.linear v).add (hq.linear v)

lemma mul (hp : PolyFn p) (hq : PolyFn q) : PolyFn fun x => p x * q x := by
  refine ⟨hp.alg.mul hq.alg,hp.smooth.mul hq.smooth,fun v => ?_⟩
  simp_rw [fderiv_fun_mul (hp.diff _) (hq.diff _),add_apply,
    smul_apply,smul_eq_mul]
  exact (hp.alg.mul (hq.linear v)).add (hq.alg.mul (hp.linear v))

lemma neg (hp : PolyFn p) : PolyFn fun x => -p x := by
  simpa only [neg_one_mul] using (const (-1)).mul hp

lemma sub (hp : PolyFn p) (hq : PolyFn q) : PolyFn fun x => p x - q x := by
  simpa only [sub_eq_add_neg] using hp.add hq.neg

lemma pow (hp : PolyFn p) (k : ℕ) : PolyFn fun x => p x ^ k := by
  induction k with
  | zero => simpa using (const (I := I) 1)
  | succ k ih => simpa only [pow_succ] using ih.mul hp

lemma sum {J : Type} {r : J → (I → ℝ) → ℝ} (s : Finset J) (h : ∀ j ∈ s, PolyFn (r j)) :
    PolyFn fun x => ∑ j ∈ s, r j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (I := I) 0)
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self _ _)).add
      (ih fun k hk => h _ (Finset.mem_insert_of_mem hk))

end PolyFn
end HodgePair.RealAlg

noncomputable section
namespace HodgePair.RealAlg
open Set
open scoped Classical
variable {I : Type} [Fintype I] {F : (I → ℝ) → ℝ}

def grad (F : (I → ℝ) → ℝ) (x : I → ℝ) (i : I) :=
  fderiv ℝ F x (Pi.single i 1)

def cost (F : (I → ℝ) → ℝ) (x : I → ℝ) := ∑ i, (grad F x i)^2

lemma cost_nonneg (F : (I → ℝ) → ℝ) (x) : 0 ≤ cost F x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma PolyFn.grad_continuous (h : PolyFn F) : Continuous (grad F) :=
  continuous_pi fun _ => h.deriv.continuous.clm_apply continuous_const

lemma PolyFn.cost_continuous (h : PolyFn F) : Continuous (cost F) :=
  continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp h.grad_continuous).pow 2

lemma PolyFn.cost_alg (h : PolyFn F) : AlgebraicFn (cost F) := by
  unfold cost
  apply AlgebraicFn.sum
  intro i
  simp only [sq,grad]
  exact (h.linear _).mul (h.linear _)

lemma min_grad (hn : ∀ x, 0 ≤ F x) (x) (hx : F x = 0) : grad F x = 0 := by
  have hmin : IsLocalMin F x := Filter.Eventually.of_forall fun y => hx.trans_le (hn y)
  funext i
  simp [grad,hmin.fderiv_eq_zero]

lemma min_cost (hn : ∀ x, 0 ≤ F x) (x) (hx : F x = 0) : cost F x = 0 := by
  simp [cost,min_grad hn x hx]

lemma coord_bound (F : (I → ℝ) → ℝ) (x) (i) :
    ‖grad F x i‖ ≤ Real.sqrt (cost F x) := by
  apply Real.le_sqrt_of_sq_le
  rw [Real.norm_eq_abs,sq_abs]
  exact Finset.single_le_sum (f := fun j => (grad F x j)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

lemma grad_bound (F : (I → ℝ) → ℝ) (x) : ‖grad F x‖ ≤ Real.sqrt (cost F x) :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr (coord_bound F x)

lemma coord_expansion (F : (I → ℝ) → ℝ) (x v) :
    fderiv ℝ F x v = ∑ i, v i * grad F x i := by
  have he : ∑ i, (v i) • (Pi.single i 1 : I → ℝ) = v := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = fderiv ℝ F x (∑ i, v i • (Pi.single i 1 : I → ℝ)) := by rw [he]
    _ = _ := by simp only [map_sum,map_smul,smul_eq_mul,grad]

lemma grad_eval (F : (I → ℝ) → ℝ) (x) :
    fderiv ℝ F x (grad F x) = cost F x := by
  simp only [coord_expansion,cost,sq]

lemma norm_bound (F : (I → ℝ) → ℝ) (x) :
    ‖fderiv ℝ F x‖ ≤ (Fintype.card I : ℝ) * Real.sqrt (cost F x) := by
  refine (fderiv ℝ F x).opNorm_le_bound (by positivity) fun v => ?_
  rw [coord_expansion]
  calc
    _ ≤ ∑ i, ‖v i * grad F x i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : I, ‖v‖ * Real.sqrt (cost F x) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm v i) (coord_bound F x i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

lemma PolyFn.slope (h : PolyFn F) (hk : IsCompact {x | F x ≤ 1}) (hn : ∀ x, 0 ≤ F x)
    {x₀ x₁} (h₀ : F x₀ = 0) (h₁ : 0 < F x₁) :
    ∃ S d, Slope F (cost F) (Fintype.card I : ℝ) S d :=
  slope_control h.diff h.alg h.cost_continuous h.cost_alg hk hn (cost_nonneg F)
    (min_cost hn) (by positivity) (norm_bound F) h₀ h₁

end HodgePair.RealAlg
end

namespace HodgePair.RealAlg
open Set Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

lemma compact_taylor {F : E → ℝ} (hf : Differentiable ℝ F)
    (h₂ : ContDiff ℝ 1 (fderiv ℝ F)) {K : Set E} (hk : IsCompact K) :
    ∃ B > (0:ℝ), ∀ x ∈ K, ∀ y, ‖y-x‖ ≤ 1 →
      F y - F x - fderiv ℝ F x (y-x) ≤ B * ‖y-x‖^2 := by
  let D := fderiv ℝ F
  have hc : Continuous (fderiv ℝ D) := h₂.continuous_fderiv one_ne_zero
  obtain ⟨M,hm⟩ := (hk.cthickening (r := 1)).exists_bound_of_continuousOn
    (f := fderiv ℝ D) hc.continuousOn
  let B := max 1 M
  have hb : 0 < B := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨B,hb,?_⟩
  intro x hx y hy
  have hbound (z) (hz : z ∈ closedBall x 1) : ‖fderiv ℝ D z‖ ≤ B :=
    (hm z (closedBall_subset_cthickening hx 1 hz)).trans (le_max_right _ _)
  have hd (z) (hz : z ∈ closedBall x ‖y-x‖) : ‖D z - D x‖ ≤ B * ‖y-x‖ := by
    have hz' := closedBall_subset_closedBall hy hz
    have hi := (convex_closedBall x 1).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (fun z _ => h₂.differentiable_one z) hbound (mem_closedBall_self zero_le_one) hz'
    rw [mem_closedBall,dist_eq_norm] at hz
    exact hi.trans (mul_le_mul_of_nonneg_left hz hb.le)
  have he := (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le'
    (𝕜 := ℝ) (fun z _ => hf z) hd (mem_closedBall_self (norm_nonneg _))
    (show y ∈ closedBall x ‖y-x‖ by rw [mem_closedBall,dist_eq_norm])
  rw [Real.norm_eq_abs,mul_assoc,← sq] at he
  exact (le_abs_self _).trans he

lemma step_size {A B : ℝ} (hb : 0 < B) :
    ∃ τ > (0:ℝ), τ * A ≤ 1 ∧ B * τ ≤ 1/2 := by
  let M := max 1 A
  have hm : 0 < M := one_pos.trans_le (le_max_left _ _)
  let τ := min (1/M) ((1/2)/B)
  have ht : 0 < τ := lt_min (by positivity) (by positivity)
  refine ⟨τ,ht,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left (show A ≤ M from le_max_right _ _) ht.le).trans
      ((le_div_iff₀ hm).mp (min_le_left _ _))
  rw [mul_comm]
  exact (le_div_iff₀ hb).mp (min_le_right _ _)

end HodgePair.RealAlg

noncomputable section
namespace HodgePair.RealAlg
open Set
variable {I : Type} [Fintype I] {F : (I → ℝ) → ℝ}

def step (F : (I → ℝ) → ℝ) (τ : ℝ) (x : I → ℝ) := x - τ • grad F x

omit [Fintype I] in
lemma step_sub (F : (I → ℝ) → ℝ) (τ : ℝ) (x) : step F τ x - x = -(τ • grad F x) := by
  simp [step]

lemma step_norm (F : (I → ℝ) → ℝ) {τ : ℝ} (ht : 0 < τ) (x) :
    ‖step F τ x - x‖ = τ * ‖grad F x‖ := by
  rw [step_sub,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos ht]

lemma step_dist (F : (I → ℝ) → ℝ) {τ : ℝ} (ht : 0 < τ) (x) :
    dist x (step F τ x) ≤ τ * Real.sqrt (cost F x) := by
  rw [dist_comm,dist_eq_norm,step_norm F ht]
  exact mul_le_mul_of_nonneg_left (grad_bound F x) ht.le

lemma PolyFn.decrease (h : PolyFn F) (hk : IsCompact {x | F x ≤ 1}) :
    ∃ τ > (0:ℝ), ∀ x, F x ≤ 1 → τ/2 * cost F x ≤ F x - F (step F τ x) := by
  obtain ⟨A,hA⟩ := hk.exists_bound_of_continuousOn (f := grad F) h.grad_continuous.continuousOn
  obtain ⟨B,hB,hb⟩ := compact_taylor h.diff h.deriv hk
  obtain ⟨τ,ht,h₁,h₂⟩ := step_size (A := A) hB
  refine ⟨τ,ht,fun x hx => ?_⟩
  have hd : ‖step F τ x - x‖ ≤ 1 := by
    rw [step_norm F ht]
    exact (mul_le_mul_of_nonneg_left (hA x hx) ht.le).trans h₁
  have ha := hb x hx _ hd
  have hlin : fderiv ℝ F x (step F τ x - x) = -(τ * cost F x) := by
    rw [step_sub,map_neg,map_smul,grad_eval,smul_eq_mul]
  rw [hlin,step_norm F ht] at ha
  have hc := cost_nonneg F x
  have hs : ‖grad F x‖^2 ≤ cost F x :=
    (pow_le_pow_left₀ (norm_nonneg _) (grad_bound F x) 2).trans_eq (Real.sq_sqrt hc)
  have hu : B * (τ * ‖grad F x‖)^2 ≤ τ/2 * cost F x := by
    calc
      _ = (B * τ) * τ * ‖grad F x‖^2 := by ring
      _ ≤ (1/2) * τ * cost F x := mul_le_mul (mul_le_mul_of_nonneg_right h₂ ht.le)
        hs (sq_nonneg _) (by positivity)
      _ = _ := by ring
  linarith only [ha,hu]

end HodgePair.RealAlg
end

namespace HodgePair.RealAlg
open Filter Set
open scoped Topology
variable {E : Type} [MetricSpace E]

structure Descent (F : E → ℝ) (T : E → E) (L : E → ℝ) (d : ℝ) : Prop where
  pos : 0 < d
  valid : Continuous F
  step : Continuous T
  nonneg : ∀ x, 0 ≤ F x
  fix : ∀ x, F x = 0 → T x = x
  dec : ∀ x, F x < d → F (T x) ≤ F x
  strict : ∀ x, F x < d → T x = x → F x = 0
  length : ∀ x, F x < d → 0 ≤ L x
  drop : ∀ x, F x < d → dist x (T x) ≤ L x - L (T x)
  tail : ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ x, F x < δ → L x < ε

namespace Descent
variable {F L : E → ℝ} {T : E → E} {d : ℝ} {x : E}

lemma energy (h : Descent F T L d) (hx : F x < d) (n : ℕ) : F (T^[n] x) ≤ F x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (h.dec _ (ih.trans_lt hx)).trans ih

lemma length_bound (h : Descent F T L d) (hx : F x < d) (m n : ℕ) (hmn : m ≤ n) :
    dist (T^[m] x) (T^[n] x) ≤ L (T^[m] x) - L (T^[n] x) := by
  induction n,hmn using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    rw [Function.iterate_succ_apply']
    refine (dist_triangle _ (T^[n] x) _).trans ?_
    have hh := h.drop _ ((h.energy hx n).trans_lt hx)
    linarith only [ih,hh]

lemma cauchy (h : Descent F T L d) (hx : F x < d) : CauchySeq (fun n => T^[n] x) := by
  let a (n : ℕ) := L (T^[n] x)
  have hanti : Antitone a := fun m n hmn =>
    sub_nonneg.mp (dist_nonneg.trans (h.length_bound hx m n hmn))
  have hb : BddBelow (range a) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,rfl⟩
    exact h.length _ ((h.energy hx n).trans_lt hx)
  refine cauchySeq_of_le_tendsto_0' (fun n => a n - ⨅ i, a i) ?_ ?_
  · intro m n hmn
    exact (h.length_bound hx m n hmn).trans (sub_le_sub_left (ciInf_le hb n) _)
  simpa only [sub_self] using (tendsto_atTop_ciInf hanti hb).sub
    (tendsto_const_nhds (x := ⨅ i, a i))

variable {r : E → E}

lemma target (h : Descent F T L d) (hx : F x < d) {u : E}
    (hr : Tendsto (fun n => T^[n] x) atTop (𝓝 u)) : F u = 0 := by
  have he : F u ≤ F x :=
    le_of_tendsto (h.valid.continuousAt.tendsto.comp hr) (Eventually.of_forall (h.energy hx))
  apply h.strict u (he.trans_lt hx)
  refine tendsto_nhds_unique (h.step.continuousAt.tendsto.comp hr) ?_
  have hs := hr.comp (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def,Function.iterate_succ_apply'] using hs

lemma remainder (h : Descent F T L d) (hx : F x < d) {u : E}
    (hr : Tendsto (fun n => T^[n] x) atTop (𝓝 u)) (m : ℕ) :
    dist (T^[m] x) u ≤ L (T^[m] x) := by
  refine le_of_tendsto (tendsto_const_nhds.dist hr) ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (h.length_bound hx m n hn).trans
    (sub_le_self _ (h.length _ ((h.energy hx n).trans_lt hx)))

lemma continuous_limit (h : Descent F T L d)
    (hr : ∀ y, F y < d → Tendsto (fun n => T^[n] y) atTop (𝓝 (r y))) (hx : F x < d) :
    ContinuousAt r x := by
  rw [Metric.continuousAt_iff']
  intro ε hε
  have he : 0 < ε/3 := by linarith
  obtain ⟨δ,hδ,hl⟩ := h.tail (ε/3) he
  have ht := h.valid.continuousAt.tendsto.comp (hr x hx)
  rw [h.target hx (hr x hx)] at ht
  obtain ⟨m,hm⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  have hy := h.step.iterate m
  filter_upwards [h.valid.continuousAt.eventually (gt_mem_nhds hx),
    (h.valid.comp hy).continuousAt.eventually (gt_mem_nhds hm),
    hy.continuousAt.eventually (Metric.ball_mem_nhds (T^[m] x) he)] with y fy fy' dy
  have hy' := (h.remainder fy (hr y fy) m).trans_lt (hl _ fy')
  have hx' := (h.remainder hx (hr x hx) m).trans_lt (hl _ hm)
  rw [dist_comm] at hy'
  exact lt_of_le_of_lt (dist_triangle4 (r y) (T^[m] y) (T^[m] x) (r x))
    (by linarith only [hy',hx',dy])

end Descent
end HodgePair.RealAlg

namespace HodgePair.RealAlg
open Set
variable {I : Type} [Fintype I] {F : (I → ℝ) → ℝ}

lemma PolyFn.descent (h : PolyFn F) (hk : IsCompact {x | F x ≤ 1}) (hn : ∀ x, 0 ≤ F x)
    {x₀ x₁} (h₀ : F x₀ = 0) (h₁ : 0 < F x₁) :
    ∃ T L d, Descent F T L d := by
  obtain ⟨τ,hτ,hstep⟩ := h.decrease hk
  obtain ⟨S,d,hs⟩ := h.slope hk hn h₀ h₁
  let C := (Fintype.card I : ℝ)
  have hc : 0 ≤ C := Nat.cast_nonneg _
  let T := step F τ
  let L := fun x => 2*C*S (F x)
  have hfix (x) (hx : F x = 0) : T x = x := by
    simp [T,step,min_grad hn x hx]
  have hdec (x) (hx : F x < d) : F (T x) ≤ F x := by
    have hm := hstep x (hx.le.trans hs.small)
    exact sub_nonneg.mp ((mul_nonneg (by positivity) (cost_nonneg F x)).trans hm)
  have hl (x) (hx : F x < d) : 0 ≤ S (F x) :=
    hs.gauge.zero.symm.trans_le (hs.gauge.mono ⟨le_rfl,hs.pos⟩ ⟨hn x,hx⟩ (hn x))
  refine ⟨T,L,d,hs.pos,h.smooth.continuous,continuous_id.sub
    ((show Continuous (fun _ : I → ℝ => τ) from continuous_const).smul h.grad_continuous),hn,hfix,hdec,?_,
    fun x hx => mul_nonneg (by positivity) (hl x hx),?_,?_⟩
  · intro x hx he
    rcases (hn x).eq_or_lt with hz|hz
    · exact hz.symm
    have ha : τ/2 * cost F x ≤ F x - F (T x) := hstep _ (hx.le.trans hs.small)
    rw [he,sub_self] at ha
    exact ((mul_pos (show 0 < τ/2 by positivity) (hs.positive x ⟨hz,hx⟩)).not_ge ha).elim
  · intro x hx
    rcases (hn x).eq_or_lt with hz|hz
    · simp [hfix x hz.symm]
    have ha := hstep x (hx.le.trans hs.small)
    have hb := hs.bound x hx (F (T x)) (hn _) (hdec x hx)
    have hp : 0 < Real.sqrt (cost F x) := Real.sqrt_pos.mpr (hs.positive x ⟨hz,hx⟩)
    refine (step_dist F hτ x).trans ?_
    apply le_of_mul_le_mul_right _ hp
    calc
      _ = 2 * (τ/2 * cost F x) := by rw [mul_assoc,← sq,Real.sq_sqrt (cost_nonneg F x)]; ring
      _ ≤ 2 * (C * Real.sqrt (cost F x) * (S (F x) - S (F (T x)))) :=
        mul_le_mul_of_nonneg_left (ha.trans hb) (by norm_num)
      _ = _ := by unfold L; ring
  intro ε hε
  have hcp : 0 < 2*C+1 := by positivity
  obtain ⟨δ,hδ,hm⟩ := hs.gauge.small _ (div_pos hε hcp)
  refine ⟨min d δ,lt_min hs.pos hδ,?_⟩
  intro x hx
  obtain ⟨hx,hx'⟩ := lt_min_iff.mp hx
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (hl x hx)) ((lt_div_iff₀' hcp).mp (hm _ ⟨hn x,hx'⟩))

end HodgePair.RealAlg

namespace HodgePair.RealAlg
open Filter Set
open scoped Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {F L : E → ℝ} {T : E → E} {d : ℝ}

def Retracts {A : Type} [TopologicalSpace A] (X : Set A) : Prop :=
  ∃ (U : Set A) (r : A → A), Continuous r ∧ IsOpen U ∧ X ⊆ U ∧
    (∀ x ∈ X, r x = x) ∧ ∀ x ∈ U, r x ∈ X

lemma Descent.retracts (h : Descent F T L d) : Retracts {x | F x = 0} := by
  classical
  have hlim (x : E) : ∃ u, F x < d → Tendsto (fun n => T^[n] x) atTop (𝓝 u) := by
    by_cases hx : F x < d
    · obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete (h.cauchy hx)
      exact ⟨u,fun _ => hu⟩
    exact ⟨0,fun hp => (hx hp).elim⟩
  choose r hr using hlim
  let w (x) := max 0 (min 1 (2 - 3 * F x / d))
  have hw : Continuous w := continuous_const.max (continuous_const.min
    (continuous_const.sub ((continuous_const.mul h.valid).div_const d)))
  have h₁ (x) (hx : F x < d/3) : w x = 1 := by
    have ht : 3 * F x / d ≤ 1 := (div_le_iff₀ h.pos).mpr (by linarith)
    unfold w
    rw [min_eq_left (by linarith : 1 ≤ 2 - 3 * F x / d),max_eq_right zero_le_one]
  have hc : Continuous (fun x => w x • r x) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : F x < d
    · exact hw.continuousAt.smul (h.continuous_limit hr hx)
    have hh : 2*d/3 < F x := by linarith [h.pos]
    refine (continuousAt_const (y := (0:E))).congr ?_
    filter_upwards [h.valid.continuousAt.eventually (lt_mem_nhds hh)] with y hy
    have ht : 2 ≤ 3 * F y / d := (le_div_iff₀ h.pos).mpr (by linarith)
    have hw₀ : w y = 0 := max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr ht))
    rw [hw₀,zero_smul]
  have hp := h.pos
  refine ⟨{x | F x < d/3},fun x => w x • r x,hc,isOpen_lt h.valid continuous_const,
    fun x hx => (show F x = 0 from hx).trans_lt (by positivity),?_,?_⟩
  · intro x hx
    change F x = 0 at hx
    change w x • r x = x
    rw [h₁ x (by linarith),one_smul]
    have ha := hr x (hx.trans_lt hp)
    simp only [Function.iterate_fixed (h.fix x hx)] at ha
    exact tendsto_nhds_unique ha tendsto_const_nhds
  intro x hx
  change F x < d/3 at hx
  change F (w x • r x) = 0
  rw [h₁ x hx,one_smul]
  exact h.target (by linarith : F x < d) (hr x (by linarith))

variable {I : Type} [Fintype I]

theorem PolyFn.retracts {f : (I → ℝ) → ℝ} (h : PolyFn f)
    (hk : IsCompact {x | f x ≤ 1}) (hn : ∀ x, 0 ≤ f x) : Retracts {x | f x = 0} := by
  by_cases hx : ∃ x, f x = 0
  · obtain ⟨x,hx⟩ := hx
    by_cases hy : ∃ y, 0 < f y
    · obtain ⟨y,hy⟩ := hy
      obtain ⟨T,L,d,hd⟩ := h.descent hk hn hx hy
      exact hd.retracts
    exact ⟨univ,id,continuous_id,isOpen_univ,subset_univ _,fun _ _ => rfl,
      fun z _ => le_antisymm (le_of_not_gt (fun hz => hy ⟨z,hz⟩)) (hn z)⟩
  exact ⟨∅,id,continuous_id,isOpen_empty,fun z hz => (hx ⟨z,hz⟩).elim,
    fun _ _ => rfl,fun _ hy => hy.elim⟩

end HodgePair.RealAlg

noncomputable section
namespace HodgePair.RealAlg
open Set
variable {I J : Type}

def pack (v : I × Bool → ℝ) (i : I) : ℂ := ⟨v (i,true),v (i,false)⟩
def unpack (x : I → ℂ) (a : I × Bool) := if a.2 then (x a.1).re else (x a.1).im

lemma continuous_pack : Continuous (pack (I := I)) := by
  apply continuous_pi
  intro i
  have hc : Continuous (fun v : I × Bool → ℝ => (v (i,true),v (i,false))) :=
    (continuous_apply _).prodMk (continuous_apply _)
  exact Complex.equivRealProdCLM.symm.continuous.comp hc

lemma continuous_unpack : Continuous (unpack (I := I)) := by
  apply continuous_pi
  rintro ⟨i,b⟩
  cases b
  · exact Complex.continuous_im.comp (continuous_apply i)
  exact Complex.continuous_re.comp (continuous_apply i)

@[simp] lemma pack_unpack (x : I → ℂ) : pack (unpack x) = x := by
  funext i
  rfl

lemma Retracts.transfer {X : Set (I → ℂ)} (h : Retracts (pack ⁻¹' X)) : Retracts X := by
  obtain ⟨U,r,hc,ho,hs,h₁,h₂⟩ := h
  have ha (x) (hx : x ∈ X) : unpack x ∈ pack ⁻¹' X := by simpa
  refine ⟨unpack ⁻¹' U,fun x => pack (r (unpack x)),
    continuous_pack.comp (hc.comp continuous_unpack),ho.preimage continuous_unpack,
    fun x hx => hs (ha x hx),fun x hx => ?_,fun x hx => h₂ _ hx⟩
  simp only [h₁ _ (ha x hx),pack_unpack]

variable [Fintype I]

def CPoly (p : (I → ℝ) → ℂ) :=
  (PolyFn fun x => (p x).re) ∧ PolyFn fun x => (p x).im

namespace CPoly

variable {p q : (I → ℝ) → ℂ}

lemma const (c : ℂ) : CPoly (I := I) fun _ => c := ⟨.const _,.const _⟩

lemma packed (i : I) : CPoly (fun v : I × Bool → ℝ => pack v i) :=
  ⟨.coord (i,true),.coord (i,false)⟩

lemma conj (hp : CPoly p) : CPoly fun x => star (p x) := ⟨hp.1,hp.2.neg⟩

lemma add (hp : CPoly p) (hq : CPoly q) : CPoly fun x => p x + q x :=
  ⟨hp.1.add hq.1,hp.2.add hq.2⟩

lemma sub (hp : CPoly p) (hq : CPoly q) : CPoly fun x => p x - q x :=
  ⟨hp.1.sub hq.1,hp.2.sub hq.2⟩

lemma mul (hp : CPoly p) (hq : CPoly q) : CPoly fun x => p x * q x :=
  ⟨(hp.1.mul hq.1).sub (hp.2.mul hq.2),(hp.1.mul hq.2).add (hp.2.mul hq.1)⟩

lemma sq (hp : CPoly p) : PolyFn fun x => Complex.normSq (p x) :=
  (hp.1.mul hp.1).add (hp.2.mul hp.2)

lemma sum {r : J → (I → ℝ) → ℂ} (s : Finset J) (h : ∀ j ∈ s, CPoly (r j)) :
    CPoly fun x => ∑ j ∈ s, r j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (I := I) 0)
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self _ _)).add
      (ih fun k hk => h _ (Finset.mem_insert_of_mem hk))

lemma eval {z : (I → ℝ) → J → ℂ} (h : ∀ j, CPoly (fun x => z x j))
    (p : MvPolynomial J ℂ) : CPoly fun x => MvPolynomial.eval (z x) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval_C]
    exact const _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p j hp =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact hp.mul (h j)

end CPoly
end HodgePair.RealAlg
end

noncomputable section
namespace HodgePair.RealAlg
open Set
variable {I : Type} [Fintype I] {P Q : (I → ℝ) → Prop}

def Penalty (P : (I → ℝ) → Prop) : Prop :=
  ∃ f : (I → ℝ) → ℝ, PolyFn f ∧ (∀ x, 0 ≤ f x) ∧ ∀ x, f x = 0 ↔ P x

lemma CPoly.penalty {p : (I → ℝ) → ℂ} (h : CPoly p) : Penalty (fun x => p x = 0) :=
  ⟨_,h.sq,fun _ => Complex.normSq_nonneg _,fun _ => Complex.normSq_eq_zero⟩

lemma Penalty.both (h : Penalty P) (k : Penalty Q) : Penalty (fun x => P x ∧ Q x) := by
  obtain ⟨f,hf,hn,he⟩ := h
  obtain ⟨g,hg,hm,hh⟩ := k
  exact ⟨_,hf.add hg,fun x => add_nonneg (hn x) (hm x),fun x =>
    (add_eq_zero_iff_of_nonneg (hn x) (hm x)).trans (and_congr (he x) (hh x))⟩

lemma Penalty.all {J : Type} [Fintype J] {R : (I → ℝ) → J → Prop}
    (h : ∀ j, Penalty fun x => R x j) : Penalty (fun x => ∀ j, R x j) := by
  choose f hf hn he using h
  refine ⟨fun x => ∑ j, f j x,PolyFn.sum _ fun j _ => hf j,
    fun x => Finset.sum_nonneg fun j _ => hn j x,fun x => ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j x)]
  simp only [Finset.mem_univ,forall_const,he]

lemma Penalty.finite {J : Type} (s : Finset J) {R : (I → ℝ) → J → Prop}
    (h : ∀ j ∈ s, Penalty fun x => R x j) : Penalty (fun x => ∀ j ∈ s, R x j) := by
  classical
  simpa only [Subtype.forall] using
    (Penalty.all (R := fun x (j : s) => R x j.val) (fun j => h j j.prop))

lemma Penalty.sphere (h : Penalty P) :
    Retracts {x : I → ℝ | (∑ i, x i ^ 2) = 1 ∧ P x} := by
  obtain ⟨f,hf,hn,he⟩ := h
  let r (x : I → ℝ) := (∑ i, x i ^ 2) - 1
  have hr : PolyFn r := (PolyFn.sum (r := fun i (x : I → ℝ) => x i ^ 2)
    Finset.univ (fun i _ => (PolyFn.coord i).pow 2)).sub (.const 1)
  let F (x : I → ℝ) := r x ^ 2 + f x
  have hh : PolyFn F := (hr.pow 2).add hf
  have hc : IsCompact {x | F x ≤ 1} := by
    refine (isCompact_closedBall (0 : I → ℝ) 2).of_isClosed_subset
      (isClosed_le hh.smooth.continuous continuous_const) ?_
    intro x hx
    have h₂ : (∑ i, x i ^ 2) ≤ 2 := by
      change ((∑ i, x i ^ 2) - 1)^2 + f x ≤ 1 at hx
      nlinarith [hn x,sq_nonneg ((∑ i, x i ^ 2)-2)]
    rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    have h₃ := Finset.single_le_sum (f := fun j => x j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> nlinarith
  have ht : {x : I → ℝ | (∑ i, x i ^ 2) = 1 ∧ P x} = {x | F x = 0} := by
    ext x
    simp only [mem_ofPred_eq,F,add_eq_zero_iff_of_nonneg (sq_nonneg _) (hn x),
      sq_eq_zero_iff,r,sub_eq_zero,he]
  rw [ht]
  exact hh.retracts hc (fun x => add_nonneg (sq_nonneg _) (hn x))

end HodgePair.RealAlg
end

noncomputable section
namespace HodgePair.Rel
def HasRetraction {F : Type} [TopologicalSpace F] (X : Set F) : Prop :=
  ∃ (U : Set F) (r : C(F,F)), IsOpen U ∧ X ⊆ U ∧
    (∀ x ∈ X, r x = x) ∧ ∀ x ∈ U, r x ∈ X

end HodgePair.Rel
end
noncomputable section
namespace HodgePair.Rel
open OMA.S_wp_hodge_conjecture
open TeamProjective

open Set
variable {n : ℕ}

abbrev Coord (n : ℕ) := Fin (n+1) × Fin (n+1)
abbrev Forms (n : ℕ) := MvPolynomial (Fin (n+1)) ℂ

def col (x : HSpace n) (j : Fin (n+1)) := fun i => x (i,j)

def energy {I : Type} [Fintype I] (v : I → ℂ) := ∑ i, v i * star (v i)

def residual (x : HSpace n) (j : Fin (n+1)) (a : Coord n) :=
  x a * energy (col x j) - col x j a.1 * star (col x j a.2)

lemma finitely_many (S : Set (Forms n)) :
    ∃ T : Finset (Forms n), ↑T ⊆ S ∧
      ∀ z, (∀ p ∈ T, MvPolynomial.eval z p = 0) → ∀ p ∈ S, MvPolynomial.eval z p = 0 := by
  have hfg : (Ideal.span S).FG := isNoetherian_def.mp inferInstance _
  obtain ⟨T,ht,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := Forms n) S).mp hfg
  refine ⟨T,ht,?_⟩
  intro z hz
  have hh : Ideal.span S ≤ RingHom.ker (MvPolynomial.eval z) := by
    rw [show Ideal.span S = Ideal.span (↑T : Set (Forms n)) from he]
    exact Ideal.span_le.mpr fun p hp => hz p hp
  exact fun _ hp => hh (Ideal.subset_span hp)

lemma energy_proj {z : Fin (n+1) → ℂ} (hz : z ≠ 0) : energy (projPt z) = 1 := by
  let D := ∑ i, z i * star (z i)
  have hd : D ≠ 0 := denom_ne_zero_of_ne_zero hz
  have he (a : Coord n) : projPt z a * star (projPt z a) =
      z a.1 * star (z a.1) * (z a.2 * star (z a.2)) / (D * star D) := by
    change z a.1 * star (z a.2) / D * star (z a.1 * star (z a.2) / D) = _
    rw [star_div₀,star_mul,star_star,div_mul_div_comm]
    ring
  unfold energy
  simp_rw [he]
  rw [← Finset.sum_div,Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum,← Finset.sum_mul]
  have hstar : star D = D := by
    unfold D
    simp only [star_sum,star_mul,star_star]
  change D * D / (D * star D) = _
  rw [hstar,div_self (mul_ne_zero hd hd)]

lemma col_proj (z : Fin (n+1) → ℂ) (j : Fin (n+1)) :
    ∃ c : ℂ, col (projPt z) j = c • z := by
  refine ⟨star (z j) / energy z,?_⟩
  funext i
  simp only [col,projPt,Pi.smul_apply,smul_eq_mul,energy]
  ring

lemma residual_proj {z : Fin (n+1) → ℂ} (_hz : z ≠ 0) (j : Fin (n+1)) (a : Coord n) :
    residual (projPt z) j a = 0 := by
  unfold residual
  by_cases hc : col (projPt z) j = 0
  · simp [hc,energy]
  obtain ⟨c,he⟩ := col_proj z j
  have hne : c ≠ 0 := fun h => hc (by rw [he,h,zero_smul])
  have hp : projPt (col (projPt z) j) = projPt z := he.symm ▸ projPt_smul hne z
  have hq := congrFun hp a
  change col (projPt z) j a.1 * star (col (projPt z) j a.2) / energy (col (projPt z) j)
    = projPt z a at hq
  exact sub_eq_zero.mpr ((div_eq_iff (denom_ne_zero_of_ne_zero hc)).mp hq).symm

theorem column_test {X : Set (HSpace n)} (h : ProjAlg n X) :
    ∃ T : Finset (Forms n), ∀ x, x ∈ X ↔ energy x = 1 ∧
      (∀ j a, residual x j a = 0) ∧
      ∀ j, ∀ p ∈ T, MvPolynomial.eval (col x j) p = 0 := by
  obtain ⟨S,hom,mem⟩ := h
  obtain ⟨T,ht,he⟩ := finitely_many S
  refine ⟨T,fun x => ?_⟩
  rw [mem]
  constructor
  · rintro ⟨z,hz,rfl,hp⟩
    refine ⟨energy_proj hz,residual_proj hz,fun j p hpt => ?_⟩
    obtain ⟨c,hc⟩ := col_proj z j
    obtain ⟨d,hd⟩ := hom p (ht hpt)
    rw [hc,eval_smul_of_isHomogeneous hd,hp p (ht hpt),mul_zero]
  rintro ⟨hs,hr,hp⟩
  have hn : ∃ j, col x j ≠ 0 := by
    by_contra! h₀
    have hx : x = 0 := funext fun a => congrFun (h₀ a.2) a.1
    simp [hx,energy] at hs
  obtain ⟨j,hj⟩ := hn
  refine ⟨col x j,hj,?_,he _ (hp j)⟩
  funext a
  exact (div_eq_iff (denom_ne_zero_of_ne_zero hj)).mpr (sub_eq_zero.mp (hr j a)).symm

end HodgePair.Rel
end

namespace HodgePair.Rel
open OMA.S_wp_hodge_conjecture
open HodgePair.RealAlg
open Set
variable {n : ℕ}

lemma unit_coordinate (v : Coord n × Bool → ℝ) :
    energy (pack v) = 1 ↔ (∑ i, v i ^ 2) = 1 := by
  have he : energy (pack v) = ((∑ i, v i ^ 2 : ℝ) : ℂ) := by
    unfold energy
    rw [Fintype.sum_prod_type (fun i : Coord n × Bool => v i ^ 2),Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool,Complex.star_def,Complex.mul_conj]
    simp only [Complex.normSq_apply,pack,sq]
  rw [he,Complex.ofReal_eq_one]

lemma residual_poly (j : Fin (n+1)) (a : Coord n) :
    CPoly (fun v : Coord n × Bool → ℝ => residual (pack v) j a) := by
  have hc (i : Fin (n+1)) : CPoly (fun v : Coord n × Bool → ℝ => col (pack v) j i) :=
    CPoly.packed (i,j)
  have he : CPoly (fun v : Coord n × Bool → ℝ => energy (col (pack v) j)) :=
    CPoly.sum _ fun i _ => (hc i).mul (hc i).conj
  exact ((CPoly.packed a).mul he).sub ((hc a.1).mul (hc a.2).conj)

theorem projector_retracts {X : Set (HSpace n)} (h : ProjAlg n X) :
    HasRetraction X := by
  obtain ⟨T,ht⟩ := column_test h
  let P (v : Coord n × Bool → ℝ) :=
    (∀ j a, residual (pack v) j a = 0) ∧
      ∀ j, ∀ p ∈ T, MvPolynomial.eval (col (pack v) j) p = 0
  have hp : Penalty P := by
    apply Penalty.both
    · exact Penalty.all (fun j => Penalty.all (fun a => (residual_poly j a).penalty))
    refine Penalty.all (fun j => Penalty.finite T (fun p _ => ?_))
    exact (CPoly.eval (z := fun v : Coord n × Bool → ℝ => col (pack v) j)
      (fun i => CPoly.packed (i,j)) p).penalty
  have he : pack ⁻¹' X = {v | (∑ i, v i ^ 2) = 1 ∧ P v} := by
    ext v
    rw [mem_preimage,ht,unit_coordinate]
    rfl
  have hx : Retracts (pack ⁻¹' X) := by rw [he]; exact hp.sphere
  obtain ⟨U,r,hc,ho,hs,hf,hr⟩ := hx.transfer
  exact ⟨U,⟨r,hc⟩,ho,hs,hf,hr⟩

end HodgePair.Rel

-- Adapted under Apache-2.0 from Xavier Butler, PR 411709.
-- Adapted from @drdedge under Apache-2.0.
-- proofs/wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H2.R1.H2.R1.H1.R1.H3.lean
-- The atom expansion, face splitting and signs below adapt @William7743's
-- Alexander–Whitney calculation with the order of evaluation reversed.
-- Source lefttosolve2/open-math-agents, reduction wp-hodge-conjecture.R1.H3.R1.H1.R2.lean
-- Original Hodge statement by @Hennyrick.

noncomputable section
namespace GrassCaps
open OMA.S_wp_hodge_conjecture Module Set
open scoped Classical BigOperators
variable {E G F : Type} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G] {p t j : ℕ}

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

def fr (g : C(E,G)) (p t : ℕ) {j : ℕ} (d : t+p = j) (s : Simplex j E) : Simplex p G :=
  g.comp (s.comp ⟨_root_.stdSimplex.map
    (fun i : Fin (p+1) => (⟨i.val,by omega⟩ : Fin (j+1))),
    _root_.stdSimplex.continuous_map _⟩)

def bk (f : C(E,F)) (p t : ℕ) {j : ℕ} (d : t+p = j) (s : Simplex j E) : Simplex t F :=
  f.comp (s.comp ⟨_root_.stdSimplex.map
    (fun i : Fin (t+1) => (⟨p+i.val,by omega⟩ : Fin (j+1))),
    _root_.stdSimplex.continuous_map _⟩)

variable (g : C(E,G)) (f : C(E,F))

lemma cut_faces
    (d : t+p=j) (s : Simplex (j+1) E) :
    (∀ i : Fin (p+1),
      fr g p t d (simplexFace s ⟨i.val, by omega⟩) =
        simplexFace (fr g (p+1) t (by omega) s) i.castSucc ∧
      bk f p t d (simplexFace s ⟨i.val, by omega⟩) = bk f (p+1) t (by omega) s) ∧
    (∀ i : Fin (t+1),
      fr g p t d (simplexFace s ⟨p+i.val+1, by omega⟩) = fr g p (t+1) (by omega) s ∧
      bk f p t d (simplexFace s ⟨p+i.val+1, by omega⟩) =
        simplexFace (bk f p (t+1) (by omega) s) i.succ) ∧
    simplexFace (fr g (p+1) t (by omega) s) (Fin.last (p+1)) = fr g p (t+1) (by omega) s ∧
    simplexFace (bk f p (t+1) (by omega) s) 0 = bk f (p+1) t (by omega) s := by
  refine ⟨fun i => ⟨?_,?_⟩,fun i => ⟨?_,?_⟩,?_,?_⟩
  all_goals
    apply ContinuousMap.ext
    intro x
    simp only [fr,bk,simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      _root_.stdSimplex.map_comp_apply]
    congr 3
    funext a
    apply Fin.ext
    simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
      Fin.val_succ, Fin.val_last, Fin.val_zero, apply_ite Fin.val] <;>
    split_ifs <;> omega

def traceFront (p t : ℕ) {j : ℕ} (d : t+p=j) (L : Dual ℚ (Chain t F)) :
    Chain j E →ₗ[ℚ] Chain p G :=
  Finsupp.linearCombination ℚ (fun s =>
    L (Finsupp.single (bk f p t d s) 1) • Finsupp.single (fr g p t d s) (1 : ℚ))

lemma traceAtom (d : t+p=j) (L : Dual ℚ (Chain t F)) (s : Simplex j E) :
    traceFront g f p t d L (Finsupp.single s 1) =
    L (Finsupp.single (bk f p t d s) 1) • Finsupp.single (fr g p t d s) (1 : ℚ) := by
  simp [traceFront]

lemma trace_boundary (d : t+p=j) (L : Dual ℚ (Chain t F)) (c : Chain (j+1) E) :
    traceFront g f p t d L (boundary j c) =
      boundary p (traceFront g f (p+1) t (by omega) L c) +
      (-1:ℚ)^p • traceFront g f p (t+1) (by omega) (L.comp (boundary t)) c := by
  suffices he : (traceFront g f p t d L).comp (boundary j) =
      (boundary p).comp (traceFront g f (p+1) t (by omega) L) +
      (-1:ℚ)^p • traceFront g f p (t+1) (by omega) (L.comp (boundary t)) from
    DFunLike.congr_fun he c
  apply map_ext
  intro s
  obtain ⟨hl,hr,hf',hb'⟩ := cut_faces g f d s
  simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply,boundary_atom,
    map_sum,map_smul,traceAtom,Finset.sum_smul,Finset.smul_sum]
  rw [split_faces d,Fin.sum_univ_castSucc (n := p+1), Fin.sum_univ_succ (n := t+1)]
  simp only [hf',hb',Fin.val_last,Fin.val_zero,Fin.val_castSucc,Fin.val_succ,
    pow_zero,one_smul,pow_succ,mul_neg_one,neg_smul,smul_eq_mul,← smul_smul]
  simp only [smul_neg]
  rw [smul_comm (L (Finsupp.single (bk f (p+1) t (by omega) s) 1)) ((-1:ℚ)^p)]
  rw [add_assoc,neg_add_cancel_left]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by
      rw [(hl i).1,(hl i).2]
      exact smul_comm _ _ _
  · apply Finset.sum_congr rfl
    intro i _
    rw [(hr i).1,(hr i).2,pow_add,mul_smul]

variable {I : Set E} {X : Set F} {P : Set G} {g : C(E,G)} {f : C(E,F)}

lemma trace_in (hg : MapsTo g I P) (d : t+p=j) (L : Dual ℚ (Chain t F))
    {w : Chain j E} (hw : ChainIn I w) :
    ChainIn P (traceFront g f p t d L w) := by
  apply linear_in
  intro s hs
  rw [traceAtom]
  apply OMA.R_wp_hodge_conjecture_R3.scale_in
  apply single_in
  exact fun x => hg (hw s hs _)

lemma trace_cycle (hf : MapsTo f I X) (d : t+p=j) (L : Dual ℚ (Chain t F))
    (hL : ∀ c, ChainIn X c → L (boundary t c) = 0)
    {w : Chain j E} (hw : ChainIn I w) (zw : IsCycle w) :
    IsCycle (traceFront g f p t d L w) := by
  cases p with
  | zero => trivial
  | succ p =>
    cases j with
    | zero => omega
    | succ j =>
      change boundary j w = 0 at zw
      have z : traceFront g f p (t+1) (show t+1+p=j+1 by omega) (L.comp (boundary t)) w = 0 := by
        refine on_eq _ (0 : Chain (j+1) E →ₗ[ℚ] Chain p G) w ?_
        intro s hs
        rw [traceAtom,LinearMap.comp_apply,hL,zero_smul,LinearMap.zero_apply]
        apply single_in
        exact fun x => hf (hw s hs _)
      have eq := trace_boundary g f (show t+p=j by omega) L w
      rw [zw,map_zero,z,smul_zero,add_zero] at eq
      exact eq.symm

def response (g : C(E,G)) (f : C(E,F)) (d : t+p=j) (q : Dual ℚ (Chain p G)) :
    Chain j E →ₗ[ℚ] Chain t F :=
  Finsupp.linearCombination ℚ (fun s =>
    Finsupp.single (bk f p t d s) (q (Finsupp.single (fr g p t d s) 1)))

lemma read (d : t+p=j) (L : Dual ℚ (Chain t F)) (q : Dual ℚ (Chain p G))
    (w : Chain j E) :
    L (response g f d q w) = q (traceFront g f p t d L w) := by
  suffices he : L.comp (response g f d q) = q.comp (traceFront g f p t d L) from
    DFunLike.congr_fun he w
  apply map_ext
  intro s
  rw [LinearMap.comp_apply,LinearMap.comp_apply,traceAtom,map_smul]
  simp only [response,Finsupp.linearCombination_single,one_smul]
  rw [← Finsupp.smul_single_one,map_smul]
  exact mul_comm _ _

lemma response_atom (d : t+p=j) (q : Dual ℚ (Chain p G)) (s : Simplex j E) :
    response g f d q (Finsupp.single s 1) =
      q (Finsupp.single (fr g p t d s) 1) • Finsupp.single (bk f p t d s) (1 : ℚ) := by
  simp [response]

lemma response_in (hf : MapsTo f I X) (d : t+p=j) (q : Dual ℚ (Chain p G))
    {w : Chain j E} (hw : ChainIn I w) :
    ChainIn X (response g f d q w) := by
  apply linear_in
  intro s hs
  rw [response_atom]
  apply OMA.R_wp_hodge_conjecture_R3.scale_in
  apply single_in
  exact fun x => hf (hw s hs _)

lemma response_boundary (hg : MapsTo g I P) (d : t+p=j) (q : Dual ℚ (Chain p G))
    (hq : ∀ c, ChainIn P c → q (boundary p c) = 0) (hp : Even p)
    {w : Chain (j+1) E} (hw : ChainIn I w) :
    boundary t (response g f (show t+1+p=j+1 by omega) q w) =
      response g f d q (boundary j w) := by
  have hL (L : Dual ℚ (Chain t F)) :
      L (boundary t (response g f (show t+1+p=j+1 by omega) q w)) =
      L (response g f d q (boundary j w)) := by
    rw [read,trace_boundary g f d,map_add,hq _ (trace_in hg _ _ hw),zero_add,hp.neg_one_pow,one_smul]
    exact read (g := g) (f := f) _ (L.comp (boundary t)) q _
  ext s
  exact hL (Finsupp.lapply s)

lemma response_cycle (hg : MapsTo g I P) (d : t+p=j) (q : Dual ℚ (Chain p G))
    (hq : ∀ c, ChainIn P c → q (boundary p c) = 0) (hp : Even p)
    {w : Chain j E} (hw : ChainIn I w) (zw : IsCycle w) :
    IsCycle (response g f d q w) := by
  cases t with
  | zero => trivial
  | succ t =>
    cases j with
    | zero => omega
    | succ j =>
      change boundary j w = 0 at zw
      change boundary t _ = 0
      rw [response_boundary hg (show t+p=j by omega) q hq hp hw,zw,map_zero]

end GrassCaps
end

noncomputable section
namespace GrassCaps
open OMA.S_wp_hodge_conjecture Set Module
open Route04.Prism Route04.Weighted Route04.MV Route04.PD
open VerifiedStokes.W863SingularHomology VerifiedStokes.W863RegisteredSubdivision
open VerifiedStokes.W863SupportClasses
open scoped Classical BigOperators

variable {E : Type} [TopologicalSpace E] {p t j : ℕ} {X Y V : Set E}
  {w : Chain j E} {q : Dual ℚ (Chain p E)}

def cap (d : t+p=j) (q : Dual ℚ (Chain p E)) : Chain j E →ₗ[ℚ] Chain t E :=
  response (ContinuousMap.id E) (ContinuousMap.id E) d q

lemma trace_null (d : t+p=j) (L : Dual ℚ (Chain t E))
    (hL : ∀ c, ChainIn V c → L c = 0) (hw : ChainIn V w) :
    traceFront (ContinuousMap.id E) (ContinuousMap.id E) p t d L w = 0 := by
  refine on_eq _ (0 : Chain j E →ₗ[ℚ] Chain p E) w ?_
  intro s hs
  rw [traceAtom,hL,zero_smul,LinearMap.zero_apply]
  exact single_in _ (fun _ => hw s hs _)

lemma cap_split (d : t+p=j) (hw : ChainIn X w) (zw : IsCycle w)
    (hq : ∀ c, ChainIn (X \ Y) c → IsCycle c → q c = 0) {a b : Chain j E}
    (ha : ChainIn V a) (hb : ChainIn (X \ Y) b) (he : w = a+b) :
    Bounds X V (cap d q w) := by
  let B := Submodule.map (boundary t) (allowed (t+1) X)
  have h : cap d q w ∈ B ⊔ allowed t V := by
    by_contra no
    obtain ⟨L,hn,hL⟩ := Submodule.exists_le_ker_of_notMem no
    have kill : ∀ c, ChainIn X c → L (boundary t c) = 0 := fun c hc =>
      hL (Submodule.mem_sup_left (show boundary t c ∈ B from
        Submodule.mem_map.mpr ⟨c,allowed_iff.mpr hc,rfl⟩))
    have vanish : ∀ c, ChainIn V c → L c = 0 :=
      fun c hc => hL (Submodule.mem_sup_right (allowed_iff.mpr hc))
    apply hn
    rw [cap,read]
    refine hq _ ?_ (trace_cycle (f := ContinuousMap.id E) (fun _ h => h) d L kill hw zw)
    rw [he,map_add,trace_null d L vanish ha,zero_add]
    exact trace_in (g := ContinuousMap.id E) (fun _ h => h) d L hb
  obtain ⟨_,hu,c,hc,eq⟩ := Submodule.mem_sup.mp h
  obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hu
  refine ⟨v,allowed_iff.mp hv,?_⟩
  rw [← eq,add_sub_cancel_left]
  exact allowed_iff.mp hc

lemma cap_near (d : t+p=j) (hp : Even p) (hw : ChainIn X w) (zw : IsCycle w)
    (hq : ∀ c, ChainIn X c → q (boundary p c) = 0)
    (ho : ∀ c, ChainIn (X \ Y) c → IsCycle c → q c = 0)
    (hy : IsClosed Y) (hv : IsOpen V) (h : Y ⊆ V) :
    ∃ c, ChainIn (X ∩ V) c ∧ IsCycle c ∧ Fills X (cap d q w - c) := by
  have cov : X ⊆ V ∪ Yᶜ := fun x _ => or_iff_not_imp_left.mpr (fun hn hy => hn (h hy))
  obtain ⟨m,hm⟩ := eventually_split hw hv hy.isOpen_compl cov
  obtain ⟨a,b,ha,hb,he⟩ := hm m le_rfl
  obtain ⟨u,hu,hn⟩ := cap_split d (iterate_inside m w hw) (iterate_cycle m w zw) ho ha hb he
  let y := ((subdivision j)^[m]) w
  have hid : MapsTo (ContinuousMap.id E) X X := fun _ h => h
  have hcy : IsCycle (cap d q y) :=
    response_cycle hid d q hq hp (iterate_inside m w hw) (iterate_cycle m w zw)
  refine ⟨_,hn,(mem_cycles _).mp (Submodule.sub_mem _ ((mem_cycles _).mpr hcy)
    ((mem_cycles _).mpr (isCycle_boundary _ _))),?_⟩
  obtain ⟨v,hv,he⟩ := iterate_filling m w hw zw
  let d' : t+1+p=j+1 := by omega
  refine ⟨cap d' q v + u,plus (response_in hid d' q hv) hu,?_⟩
  rw [map_add,cap,response_boundary hid d q hq hp hv,he,map_sub]
  unfold cap
  abel

end GrassCaps
end

-- The retraction argument is adapted from PR 411709 under Apache-2.0.
noncomputable section
namespace GrassCaps
open OMA.S_wp_hodge_conjecture Module Set Metric
open Route04.Prism Route04.Weighted Route04.MV Route04.PD HodgePair.Rel TeamProjective
open scoped Classical BigOperators Topology
variable {n : ℕ} {X Y : Set (HSpace n)}

lemma cap_zone (hX : ProjAlg n X) (hY : ProjAlg n Y) (hs : Y ⊆ X) :
    ∃ (V : Set (HSpace n)) (r : C(HSpace n,HSpace n)),
      IsOpen V ∧ Y ⊆ V ∧ MapsTo r V Y ∧ (∀ x ∈ Y, r x = x) ∧
      ∀ (i : ℕ) (c : Chain i (HSpace n)), ChainIn (X ∩ V) c → IsCycle c →
        Fills X (c - act i r c) := by
  obtain ⟨U,m,ho,hx,hfix,hm⟩ := projector_retracts hX
  obtain ⟨A,r,hA,ha,hfix',hr⟩ := projector_retracts hY
  obtain ⟨ε,he,hε⟩ := (isCompact_of_projAlg hX).exists_thickening_subset_open ho hx
  let V := A ∩ {x | dist x (r x) < ε}
  have hv : IsOpen V := hA.inter (isOpen_lt (continuous_id.dist r.continuous) continuous_const)
  have hs' : Y ⊆ V := fun x h => ⟨ha h,by simp [hfix' _ h,he]⟩
  have hrv : MapsTo r V Y := fun _ h => hr _ h.1
  refine ⟨V,r,hv,hs',hrv,hfix',?_⟩
  intro i c hc hz
  let H : ℝ × HSpace n → HSpace n :=
    fun w => m ((1-clip01 w.1) • w.2 + clip01 w.1 • r w.2)
  have ch : Continuous H := by unfold H clip01; fun_prop
  have h0 (x) (h : x ∈ X ∩ V) : H (0,x) = x := by simp [H,clip01,hfix _ h.1]
  have h1 (x) (h : x ∈ X ∩ V) : H (1,x) = r x := by simp [H,clip01,hfix _ (hs (hrv h.2))]
  have ht (t : ℝ) (x) (h : x ∈ X ∩ V) : H (t,x) ∈ X := by
    apply hm
    apply hε
    apply mem_thickening_iff.mpr
    refine ⟨r x,hs (hrv h.2),?_⟩
    exact convex_ball (r x) ε (mem_ball.mpr h.2.2) (mem_ball_self he)
      (sub_nonneg.mpr (in01 t).2) (in01 t).1 (sub_add_cancel _ _)
  obtain ⟨d,hd,hd'⟩ := graph_prism (ContinuousMap.id _) r H
    (fun _ _ _ => ch.continuousAt) h0 h1 ht hc hz
  rw [act_id] at hd'
  exact ⟨_,hd,hd'⟩

end GrassCaps
end

noncomputable section
namespace GrassCaps
open OMA.S_wp_hodge_conjecture Set Module Submodule
open Route04.Prism Route04.Weighted Route04.MV TeamProjective
open scoped Classical BigOperators

variable {n i j : ℕ} {X Y : Set (HSpace n)} {u : Chain (2*i+2*j) (HSpace n)}
  {q : Dual ℚ (Chain (2*j) (HSpace n))}

theorem localized_cycle (hX : ProjAlg n X) (hs : Y ⊆ X) (hY : ProjAlg n Y)
    (hu : ChainIn X u) (zu : IsCycle u)
    (cl : ∀ c, ChainIn X c → q (boundary (2*j) c) = 0)
    (hz : ∀ c, ChainIn (X \ Y) c → IsCycle c → q c = 0) :
    ∃ c, ChainIn Y c ∧ IsCycle c ∧ Fills X (cap (t := 2*i) rfl q u - c) := by
  obtain ⟨V,r,ho,hy,hr,_,move⟩ := cap_zone hX hY hs
  obtain ⟨a,ha,za,he⟩ := cap_near (t := 2*i) rfl (even_two_mul j) hu zu cl hz
    (isCompact_of_projAlg hY).isClosed ho hy
  exact ⟨act (2*i) r a,act_in hr (enlarge ha inter_subset_right),act_cycle r za,
    he.trans (move _ a ha za)⟩

theorem localized_cap (hX : ProjAlg n X) (hs : Y ⊆ X) (hY : SmallSupport n i Y)
    (hu : ChainIn X u) (zu : IsCycle u)
    (cl : ∀ c, ChainIn X c → q (boundary (2*j) c) = 0)
    (hz : ∀ c, ChainIn (X \ Y) c → IsCycle c → q c = 0) :
    cap (t := 2*i) rfl q u ∈
      span ℚ {x : Chain (2*i) (HSpace n) | ∃ z, ChainIn X z ∧ boundary (2*i) z=x} ⊔
      span ℚ {x : Chain (2*i) (HSpace n) | ∃ Z ⊆ X, SmallSupport n i Z ∧ ChainIn Z x ∧ IsCycle x} := by
  obtain ⟨c,hc,zc,h⟩ := localized_cycle hX hs hY.1 hu zu cl hz
  exact mem_sup.mpr ⟨_,subset_span h,c,subset_span ⟨Y,hs,hY,hc,zc⟩,sub_add_cancel _ _⟩

theorem localized_pull {E : Type} [TopologicalSpace E] {K : Set E}
    {F : C(HSpace n,E)} {h : Dual ℚ (Chain (2*j) E)}
    (hX : ProjAlg n X) (hs : Y ⊆ X) (hY : SmallSupport n i Y)
    (hu : ChainIn X u) (zu : IsCycle u) (hF : MapsTo F X K)
    (cl : ∀ c, ChainIn K c → h (boundary (2*j) c) = 0)
    (hz : ∀ c, ChainIn (X \ Y) c → IsCycle c → h (act (2*j) F c) = 0) :
    cap (t := 2*i) rfl (h.comp (act (2*j) F)) u ∈
      span ℚ {x : Chain (2*i) (HSpace n) | ∃ z, ChainIn X z ∧ boundary (2*i) z=x} ⊔
      span ℚ {x : Chain (2*i) (HSpace n) | ∃ Z ⊆ X, SmallSupport n i Z ∧ ChainIn Z x ∧ IsCycle x} := by
  refine localized_cap hX hs hY hu zu ?_ hz
  intro c hc
  rw [LinearMap.comp_apply,← act_boundary]
  exact cl _ (act_in hF hc)

end GrassCaps
end

noncomputable section
namespace GC
open OMA.S_wp_hodge_conjecture Set Module Route04 Route04.PD

lemma low_sub {r j : ℕ} {g : E r} : low g j ⊆ Gr r := by
  rintro p ⟨s,_,hs⟩
  exact hs.1

lemma complement {n i j r : ℕ} {X : Set (HSpace n)} (hx : SmoothProj n (i+j) X)
    {F : C(HSpace n,E r)} (hF : ∀ x ∈ X, F x ∈ Gr r)
    (hol : HoloProjector X F (i+j)) {h : Dual ℚ (Chain (2*j) (E r))}
    (cl : ∀ b, ChainIn (Gr r) b → h (boundary (2*j) b) = 0) :
    ∃ Y ⊆ X, SmallSupport n i Y ∧ ∀ c, ChainIn (X \ Y) c → IsCycle c →
      h (Prism.act (2*j) F c) = 0 := by
  obtain ⟨g,hg,hs⟩ := support hx hF hol
  let Y := {x | x ∈ X ∧ F x ∉ low g j}
  have hf : MapsTo F (X \ Y) (low g j) :=
    fun x e => Classical.byContradiction fun hn => e.2 ⟨e.1,hn⟩
  refine ⟨Y,fun _ e => e.1,hs,?_⟩
  intro c hc zc
  have hr : Rel (X \ Y) ∅ c := Rel.iff_empty.mpr ⟨hc,zc⟩
  obtain ⟨b,hb,he⟩ := Bounds.iff_empty.mp
    (low_vanish hg j _ (hr.act (f:=F) hf (fun _ e => e.elim)))
  rw [← he]
  exact cl b (MV.enlarge hb low_sub)

end GC
end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H1_R1_H3_R1.H3 := by
  intro n i j X sx hi hj V C B u hu zu nu a b cap r L E e D F hF hol h cl
  obtain ⟨Y,ss,hY,hz⟩ := GC.complement sx (F:=F) (fun x hx => hF x hx) hol (h:=h) cl
  exact GrassCaps.localized_pull sx.1 ss hY hu zu (fun x hx => hF x hx) cl hz
