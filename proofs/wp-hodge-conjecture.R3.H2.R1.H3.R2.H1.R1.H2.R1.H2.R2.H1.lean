-- Author: Xavier Butler (with AI research assistance).
import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H2_R2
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

-- Author: Xavier Butler (with AI research assistance).
-- Apache-2.0. Adapted for the locus problem from the following merged files.
-- @vavo, wp-hodge-conjecture.R3.H1 and @AnilAlapati, R1, for avoidance.
-- Xavier Butler, PR 409217, for compactness, subdivision and finite Betti numbers.
-- @jangsa, wp-hodge-conjecture.R1.H3.R3.H2, for the prism and algebraic retractions.
-- @William7743, PR 326724, for the chain decomposition.
-- @scipher888, PR 366223, for the simplex and cone calculations.

/-
Analytic loci for supported rational cycles
Step wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H2.R1.H2.R2.H1

The proof uses the stated avoidance criterion for small supports. For
each witness, choose a nonzero homogeneous polynomial on row matrices
vanishing whenever their common kernel meets the witness. Normalize its
coefficients. The fiber defined by all the resulting incidence equations
is still small even at a limit of normalized forms. Intersecting this
fiber with the given section handles singular sections and the zero
covector uniformly.

The retraction and prism arguments give closedness of the incidence
of a supported class. Finite rational Betti numbers give countably many
possible classes. On a dense open part of each irreducible parameter
set, continuous maps close to the identity move fibers into their
neighbors. For the construction, slice homogeneous polynomials along
one direction and use induction on the coefficients of the resultant
for pairwise root differences. Matching the root lists on a connected
component and interpolating the displacements works at multiple roots.

Finite projections and polynomial separation give the required complex
connectivity. The supported classes are constant on each such open part.
Noetherian induction covers the parameter space. Projective elimination
and closedness then give the entire equations in the section parameter.
-/

namespace SupportCertificate
open MvPolynomial
variable {I J : Type} [Fintype I] [Fintype J]
abbrev Pol (I : Type) := MvPolynomial I ℂ
noncomputable def row (L : J × I → ℂ) (j : J) : Pol I :=
  ∑ i, C (L (j,i)) * X i

private lemma full_degree (D : Ideal (Pol I))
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

private lemma deform (E : Set (Pol I)) (he : ∀ f ∈ E, ∃ e, f.IsHomogeneous e)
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

private lemma certificate (E : Set (Pol I)) (he : ∀ f ∈ E, ∃ e, f.IsHomogeneous e)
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

-- Adapted from sum_mul_star_ne_zero in reductions/wp-hodge-conjecture.R1.lean.
private lemma sum_mul_star_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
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
/- The affine simplex and cone calculation adapt @scipher888's
subdivision source, PR 366223, Apache 2.0. -/
namespace OMA.PairHodge
open OMA.S_wp_hodge_conjecture
noncomputable section

def pushChain {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) : Chain k A →ₗ[ℚ] Chain k B :=
  Finsupp.linearCombination ℚ (fun s : Simplex k A => Finsupp.single (f.comp s) (1 : ℚ))

lemma pushChain_single {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (s : Simplex k A) (q : ℚ) :
    pushChain f (Finsupp.single s q) = Finsupp.single (f.comp s) q := by
  simp [pushChain]

lemma boundary_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex (k + 1) E) (q : ℚ) :
    boundary k (Finsupp.single s q) =
      q • ∑ i : Fin (k + 2), Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val) := by
  simp [boundary]

lemma boundary_pushChain {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (c : Chain (k + 1) A) :
    boundary k (pushChain f c) = pushChain f (boundary k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [pushChain_single, boundary_single, boundary_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pushChain_single]
    rfl

lemma chainIn_zero {k : ℕ} {E : Type*} [TopologicalSpace E] (X : Set E) :
    ChainIn X (0 : Chain k E) := by
  intro s hs; exact absurd rfl hs

lemma chainIn_add {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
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

lemma chainIn_smul {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {c : Chain k E} (q : ℚ) (hc : ChainIn X c) :
    ChainIn X (q • c) := by
  intro s hs t
  have : c s ≠ 0 := by
    intro h0; exact hs (by simp [h0])
  exact hc s this t

lemma chainIn_sum {k : ℕ} {E ι : Type*} [TopologicalSpace E] {X : Set E}
    (S : Finset ι) (f : ι → Chain k E) (hf : ∀ i ∈ S, ChainIn X (f i)) :
    ChainIn X (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using chainIn_zero X
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact chainIn_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma chainIn_single {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    (s : Simplex k E) (q : ℚ) (hs : ∀ t, s t ∈ X) :
    ChainIn X (Finsupp.single s q) := by
  intro σ hσ t
  by_cases hEq : σ = s
  · subst hEq; exact hs t
  · exact absurd (Finsupp.single_eq_of_ne hEq) hσ

lemma chainIn_pushChain {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {X : Set A} {Y : Set B} {f : C(A, B)} (hf : ∀ x ∈ X, f x ∈ Y)
    {c : Chain k A} (hc : ChainIn X c) :
    ChainIn Y (pushChain f c) := by
  have hsum : pushChain f c = ∑ s ∈ c.support, Finsupp.single (f.comp s) (c s) := by
    rw [pushChain, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp
  rw [hsum]
  refine chainIn_sum c.support _ fun s hs => ?_
  have hs0 : c s ≠ 0 := Finsupp.mem_support_iff.mp hs
  exact chainIn_single (f.comp s) (c s) fun t => hf (s t) (hc s hs0 t)

lemma chainIn_univ {k : ℕ} {A : Type*} [TopologicalSpace A] (c : Chain k A) :
    ChainIn Set.univ c := fun _ _ _ => trivial

/- ### Affine simplices and affine chains inside `BarySimplex m` -/

def stdVert (m : ℕ) (j : Fin (m + 1)) : BarySimplex m :=
  ⟨fun r => if r = j then (1 : ℝ) else 0, by
    refine ⟨fun r => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp⟩

def affSimplex {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) :
    Simplex k (BarySimplex m) where
  toFun t :=
    ⟨fun r => ∑ i : Fin (k + 1), t.val i * (v i).val r, by
      refine ⟨fun r => Finset.sum_nonneg fun i _ => mul_nonneg (t.property.1 i) ((v i).property.1 r), ?_⟩
      calc (∑ r : Fin (m + 1), ∑ i : Fin (k + 1), t.val i * (v i).val r)
          = ∑ i : Fin (k + 1), ∑ r : Fin (m + 1), t.val i * (v i).val r := Finset.sum_comm
        _ = ∑ i : Fin (k + 1), t.val i * ∑ r : Fin (m + 1), (v i).val r :=
            Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ i : Fin (k + 1), t.val i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [(v i).property.2, mul_one]
        _ = 1 := t.property.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun r => ?_
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    exact ((continuous_apply i).comp continuous_subtype_val).mul continuous_const

lemma affSimplex_apply {k m : ℕ} (v : Fin (k + 1) → BarySimplex m)
    (t : BarySimplex k) (r : Fin (m + 1)) :
    (affSimplex v t).val r = ∑ i : Fin (k + 1), t.val i * (v i).val r := rfl

lemma affSimplex_stdVert_apply {k m : ℕ} (v : Fin (k + 1) → BarySimplex m)
    (a : Fin (k + 1)) : affSimplex v (stdVert k a) = v a := by
  ext r
  change ∑ i : Fin (k + 1), (if i = a then (1 : ℝ) else 0) * (v i).val r = (v a).val r
  simp

lemma affSimplex_stdVert (m : ℕ) :
    affSimplex (stdVert m) = ContinuousMap.id (BarySimplex m) := by
  ext t r
  change ∑ i : Fin (m + 1), t.val i * (if r = i then (1 : ℝ) else 0) = t.val r
  simp

lemma affSimplex_comp {k l m : ℕ}
    (v : Fin (l + 1) → BarySimplex m) (w : Fin (k + 1) → BarySimplex l) :
    (affSimplex v).comp (affSimplex w) = affSimplex (fun i => affSimplex v (w i)) := by
  ext t r
  change (∑ j : Fin (l + 1), (∑ i : Fin (k + 1), t.val i * (w i).val j) * (v j).val r) =
    ∑ i : Fin (k + 1), t.val i * ∑ j : Fin (l + 1), (w i).val j * (v j).val r
  calc (∑ j : Fin (l + 1), (∑ i : Fin (k + 1), t.val i * (w i).val j) * (v j).val r)
      = ∑ j : Fin (l + 1), ∑ i : Fin (k + 1), t.val i * (w i).val j * (v j).val r :=
        Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
    _ = ∑ i : Fin (k + 1), ∑ j : Fin (l + 1), t.val i * ((w i).val j * (v j).val r) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    _ = ∑ i : Fin (k + 1), t.val i * ∑ j : Fin (l + 1), (w i).val j * (v j).val r :=
        Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

lemma stdSimplex_map_eq_affSimplex {k : ℕ} (i : Fin (k + 2)) :
    (⟨_root_.stdSimplex.map i.succAbove, _root_.stdSimplex.continuous_map i.succAbove⟩ :
      Simplex k (BarySimplex (k + 1))) =
    affSimplex (stdVert (k + 1) ∘ i.succAbove) := by
  ext t r
  change (Finsupp.mapDomain i.succAbove (Finsupp.equivFunOnFinite.symm t.val)) r =
    ∑ a : Fin (k + 1), t.val a * if r = i.succAbove a then (1 : ℝ) else 0
  by_cases hr : ∃ a : Fin (k + 1), i.succAbove a = r
  · rcases hr with ⟨a₀, rfl⟩
    rw [Finsupp.mapDomain_apply (Fin.succAbove_right_injective)]
    change t.val a₀ = ∑ a : Fin (k + 1), t.val a * if i.succAbove a₀ = i.succAbove a then (1 : ℝ) else 0
    have hsum : (∑ a : Fin (k + 1), t.val a * if i.succAbove a₀ = i.succAbove a then (1 : ℝ) else 0) =
        ∑ a : Fin (k + 1), if a = a₀ then t.val a else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : a = a₀
      · subst h; simp
      · have hne : i.succAbove a₀ ≠ i.succAbove a := fun heq =>
          h (Fin.succAbove_right_injective heq).symm
        simp [h, hne]
    rw [hsum]; simp
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hr]
    symm
    refine Finset.sum_eq_zero fun a _ => ?_
    have hne : r ≠ i.succAbove a := fun h => hr ⟨a, h.symm⟩
    simp [hne]

lemma simplexFace_affSimplex {k m : ℕ}
    (v : Fin (k + 2) → BarySimplex m) (i : Fin (k + 2)) :
    simplexFace (affSimplex v) i = affSimplex (v ∘ i.succAbove) := by
  unfold simplexFace
  rw [stdSimplex_map_eq_affSimplex, affSimplex_comp]
  congr 1
  funext a
  exact affSimplex_stdVert_apply v (i.succAbove a)

lemma succAbove_comp_swap {k : ℕ} {i : Fin (k + 3)} {r : Fin (k + 2)}
    (hir : i.val ≤ r.val) :
    r.succ.succAbove ∘ (⟨i.val, by omega⟩ : Fin (k + 2)).succAbove =
      i.succAbove ∘ r.succAbove := by
  funext x
  simp only [Function.comp_apply, Fin.succAbove]
  ext
  split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> simp_all [Fin.lt_def, Fin.castSucc] <;> omega

lemma double_face_cancel {k : ℕ} {α : Type*} {M : Type*} [AddCommGroup M] [Module ℚ M]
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

end
end OMA.PairHodge

/-
# Prisms on ordered tuples

The cone and augmentation here generalize the cone calculation in
@scipher888's subdivision proof (Apache 2.0, PR 366223). The two ends of
a prism are distinguished by a Boolean label. The recursive filling of
the two ends and the prisms on the faces uses formal tuples throughout.
-/
noncomputable section
namespace HodgePair.Prism
open OMA.S_wp_hodge_conjecture
open scoped BigOperators

variable {A B : Type*}

abbrev TupleChain (k : ℕ) (A : Type*) := (Fin (k + 1) → A) →₀ ℚ

def bd (k : ℕ) (A : Type*) : TupleChain (k + 1) A →ₗ[ℚ] TupleChain k A :=
  Finsupp.linearCombination ℚ (fun v =>
    ∑ i : Fin (k + 2), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val))

lemma bd_single {k : ℕ} (v : Fin (k + 2) → A) (q : ℚ) :
    bd k A (Finsupp.single v q) =
      q • ∑ i : Fin (k + 2), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val) := by
  simp [bd]

def cone {k : ℕ} (p : A) : TupleChain k A →ₗ[ℚ] TupleChain (k + 1) A :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (Fin.cons p v) (1 : ℚ))

lemma cone_single {k : ℕ} (p : A)
    (v : Fin (k + 1) → A) (q : ℚ) :
    cone p (Finsupp.single v q) = Finsupp.single (Fin.cons p v) q := by
  simp [cone]

def aug : TupleChain 0 A →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))

lemma aug_single (v : Fin 1 → A) (q : ℚ) :
    aug (Finsupp.single v q) = q := by
  simp [aug]

lemma bd_cone_zero (p : A) (c : TupleChain 0 A) :
    bd 0 A (cone p c) = c - aug c • Finsupp.single (fun _ => p) (1 : ℚ) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy, add_smul]
    abel
  | single v q =>
    rw [cone_single, bd_single, aug_single, Fin.sum_univ_two]
    have h0 : Fin.cons p v ∘ (0 : Fin 2).succAbove = v := by
      funext a; fin_cases a; rfl
    have h1 : Fin.cons p v ∘ (1 : Fin 2).succAbove = fun _ => p := by
      funext a; fin_cases a; rfl
    rw [h0, h1]
    simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, smul_add, Finsupp.smul_single,
      sub_eq_add_neg]
    simp

lemma bd_cone_succ {k : ℕ} (p : A) (c : TupleChain (k + 1) A) :
    bd (k + 1) A (cone p c) = c - cone p (bd k A c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | single v q =>
    rw [cone_single, bd_single, bd_single, Fin.sum_univ_succ]
    have h0 : Fin.cons p v ∘ (0 : Fin (k + 3)).succAbove = v := by
      funext a; simp
    have hsucc : ∀ i : Fin (k + 2),
        Fin.cons p v ∘ i.succ.succAbove = Fin.cons p (v ∘ i.succAbove) := by
      intro i
      funext a
      cases a using Fin.cases with
      | zero => simp [Fin.succAbove]
      | succ b =>
        simp only [Function.comp_apply, Fin.cons_succ]
        have hidx : i.succ.succAbove b.succ = (i.succAbove b).succ := by
          ext
          simp only [Fin.succAbove]
          split_ifs with h1 h2 h2 <;> (simp_all [Fin.lt_def, Fin.castSucc]; try omega)
        rw [hidx, Fin.cons_succ]
    rw [h0, Fin.val_zero, pow_zero, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one,
      map_smul, map_sum, sub_eq_add_neg, ← smul_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsucc i, cone_single, Fin.val_succ, pow_succ, mul_neg_one, ← Finsupp.single_neg]

def send {k : ℕ} (f : A → B) :
    TupleChain k A →ₗ[ℚ] TupleChain k B :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (f ∘ v) (1 : ℚ))

lemma send_single {k : ℕ} (f : A → B)
    (v : Fin (k + 1) → A) (q : ℚ) :
    send f (Finsupp.single v q) = Finsupp.single (f ∘ v) q := by
  simp [send]

lemma send_cone {k : ℕ} (f : A → B)
    (p : A) (c : TupleChain k A) :
    send f (cone p c) = cone (f p) (send f c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single w q =>
    rw [cone_single, send_single, send_single, cone_single]
    congr 1
    funext a
    cases a using Fin.cases <;> simp

def cap {k : ℕ} (v : Fin (k+1) → A) (b : Bool) : TupleChain k (A × Bool) :=
  Finsupp.single (fun i => (v i,b)) 1

lemma bd_cap {k : ℕ} (v : Fin (k+2) → A) (b : Bool) :
    bd k (A × Bool) (cap v b) =
      ∑ i : Fin (k+2), ((-1 : ℚ)^i.val) • cap (v ∘ i.succAbove) b := by
  simp [cap, bd_single, Function.comp_def]

def prism : (k : ℕ) → (Fin (k+1) → A) → TupleChain (k+1) (A × Bool)
  | 0, v => cone (v 0,false) (cap v false - cap v true)
  | k+1, v => cone (v 0,false) (cap v false - cap v true -
      ∑ i : Fin (k+2), ((-1 : ℚ)^i.val) • prism k (v ∘ i.succAbove))

lemma send_cap {k : ℕ} (f : A → B) (v : Fin (k+1) → A) (b : Bool) :
    send (Prod.map f id) (cap v b) = cap (f ∘ v) b := by
  rw [cap,send_single]
  rfl

lemma send_prism (f : A → B) :
    ∀ (k : ℕ) (v : Fin (k+1) → A),
      send (Prod.map f id) (prism k v) = prism k (f ∘ v)
  | 0, v => by
    rw [prism,prism,send_cone,map_sub,send_cap,send_cap]
    rfl
  | k+1, v => by
    rw [prism,prism,send_cone,map_sub,map_sub (send _),send_cap,send_cap,map_sum]
    simp_rw [map_smul, send_prism f k]
    rfl

lemma bd_prism_zero (v : Fin 1 → A) :
    bd 0 _ (prism 0 v) = cap v false - cap v true := by
  rw [prism,bd_cone_zero]
  simp [map_sub,cap,aug_single]

lemma bd_prism :
    ∀ (k : ℕ) (v : Fin (k+2) → A), bd (k+1) _ (prism (k+1) v) =
      cap v false - cap v true -
        ∑ i : Fin (k+2), ((-1 : ℚ)^i.val) • prism k (v ∘ i.succAbove)
  | 0, v => by
    rw [prism,bd_cone_succ,map_sub,map_sub (bd _ _),bd_cap,bd_cap,map_sum]
    simp_rw [map_smul,bd_prism_zero,smul_sub]
    rw [Finset.sum_sub_distrib,sub_self,map_zero,sub_zero]
  | k+1,v => by
    rw [prism,bd_cone_succ,map_sub,map_sub (bd _ _),bd_cap,bd_cap,map_sum]
    simp_rw [map_smul,bd_prism k, smul_sub,Function.comp_assoc]
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,
      OMA.PairHodge.double_face_cancel (prism k) v,sub_zero,sub_self,map_zero,sub_zero]

end HodgePair.Prism
end

/- Affine interpolation and the geometric prism. An arbitrary assignment
of new vertices is allowed. No continuity of that assignment is used. -/
noncomputable section
namespace HodgePair.Prism
open OMA.S_wp_hodge_conjecture OMA.PairHodge
open scoped BigOperators

variable {p q n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def blend (v : Fin (q+1) → E) : Simplex q E where
  toFun t := ∑ i, t.val i • v i
  continuous_toFun := by
    exact continuous_finsetSum Finset.univ (fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const)

lemma blend_vertex (v : Fin (q+1) → E) (j : Fin (q+1)) :
    blend v (stdVert q j) = v j := by
  change (∑ i : Fin (q+1), (if i = j then (1:ℝ) else 0) • v i) = v j
  simp

lemma blend_mem {U : Set E} (hU : Convex ℝ U) {v : Fin (q+1) → E}
    (hv : ∀ i, v i ∈ U) (t : BarySimplex q) :
    blend v t ∈ U :=
  hU.sum_mem (fun i _ => t.property.1 i) t.property.2 (fun i _ => hv i)

lemma blend_comp (v : Fin (q+1) → E) (w : Fin (p+1) → BarySimplex q) :
    (blend v).comp (affSimplex w) = blend (fun i => blend v (w i)) := by
  apply ContinuousMap.ext
  intro t
  change (∑ j, (∑ i, t.val i * (w i).val j) • v j) =
    ∑ i, t.val i • ∑ j, (w i).val j • v j
  simp_rw [Finset.sum_smul,Finset.smul_sum,mul_smul]
  exact Finset.sum_comm

lemma blend_face (v : Fin (q+2) → E) (i : Fin (q+2)) :
    simplexFace (blend v) i = blend (v ∘ i.succAbove) := by
  rw [simplexFace, stdSimplex_map_eq_affSimplex,blend_comp]
  simp only [Function.comp_apply,blend_vertex,Function.comp_def]

def vertices (s : Simplex q E) (j : Fin (q+1)) := s (stdVert q j)

omit [NormedSpace ℝ E] in
lemma vertices_face (s : Simplex (q+1) E) (i : Fin (q+2)) :
    vertices (simplexFace s i) = vertices s ∘ i.succAbove := by
  funext j
  rw [vertices,simplexFace,stdSimplex_map_eq_affSimplex,ContinuousMap.comp_apply,
    affSimplex_stdVert_apply]
  rfl

def straight (a : E → E) (s : Simplex q E) := blend (a ∘ vertices s)

lemma straight_face (a : E → E) (s : Simplex (q+1) E) (i : Fin (q+2)) :
    simplexFace (straight a s) i = straight a (simplexFace s i) := by
  rw [straight,straight,blend_face,vertices_face]
  rfl

abbrev Color (q : ℕ) := Fin (q+1) × Bool

def floorMap (v : Fin (p+1) → Color q) :=
  affSimplex (fun i => stdVert q (v i).1)

def height (v : Fin (p+1) → Color q) :=
  blend (fun i => if (v i).2 then (1:ℝ) else 0)

lemma height_bounds (v : Fin (p+1) → Color q) (x : BarySimplex p) :
    height v x ∈ Set.Icc (0:ℝ) 1 := by
  apply blend_mem (convex_Icc (0:ℝ) 1) _ x
  intro i
  split <;> simp

def interpolate (s u : Simplex q E) (v : Fin (p+1) → Color q) :
    Simplex p E where
  toFun x := (1 - height v x) • s (floorMap v x) + height v x • u (floorMap v x)
  continuous_toFun := by
    exact ((continuous_const.sub (height v).continuous).smul
      (s.continuous.comp (floorMap v).continuous)).add
      ((height v).continuous.smul (u.continuous.comp (floorMap v).continuous))

lemma interpolate_mem {U : Set E} (hU : Convex ℝ U) {s u : Simplex q E}
    (hs : ∀ x, s x ∈ U) (hu : ∀ x, u x ∈ U) (v : Fin (p+1) → Color q)
    (x : BarySimplex p) : interpolate s u v x ∈ U := by
  have hh := height_bounds v x
  exact hU (hs _) (hu _) (sub_nonneg.mpr hh.2) hh.1 (sub_add_cancel _ _)

lemma interpolate_face (s u : Simplex q E) (v : Fin (p+2) → Color q)
    (i : Fin (p+2)) :
    simplexFace (interpolate s u v) i = interpolate s u (v ∘ i.succAbove) := by
  have ht : simplexFace (height v) i = height (v ∘ i.succAbove) := blend_face _ _
  have hb : simplexFace (floorMap v) i = floorMap (v ∘ i.succAbove) :=
    simplexFace_affSimplex _ _
  apply ContinuousMap.ext
  intro x
  change (1 - simplexFace (height v) i x) • s (simplexFace (floorMap v) i x) +
      simplexFace (height v) i x • u (simplexFace (floorMap v) i x) = _
  rw [ht,hb]
  rfl

lemma interpolate_send (s u : Simplex (q+1) E) (v : Fin (p+1) → Color q)
    (i : Fin (q+2)) :
    interpolate s u (Prod.map i.succAbove id ∘ v) =
      interpolate (simplexFace s i) (simplexFace u i) v := by
  have hb : (affSimplex (stdVert (q+1) ∘ i.succAbove)).comp (floorMap v) =
      floorMap (Prod.map i.succAbove id ∘ v) := by
    rw [floorMap,affSimplex_comp]
    simp only [affSimplex_stdVert_apply]
    rfl
  apply ContinuousMap.ext
  intro x
  rw [simplexFace,simplexFace,stdSimplex_map_eq_affSimplex]
  change (1 - height v x) • s (floorMap (Prod.map i.succAbove id ∘ v) x) +
    height v x • u (floorMap (Prod.map i.succAbove id ∘ v) x) = _
  rw [← hb]
  rfl

lemma interpolate_end (s u : Simplex q E) (b : Bool) :
    interpolate s u (fun i => (i,b)) = if b then u else s := by
  apply ContinuousMap.ext
  intro x
  have hf : floorMap (fun i : Fin (q+1) => (i,b)) x = x :=
    DFunLike.congr_fun (affSimplex_stdVert q) x
  have hh : height (fun i : Fin (q+1) => (i,b)) x = if b then (1:ℝ) else 0 := by
    change (∑ i, x.val i • (if b then (1:ℝ) else 0)) = _
    rw [← Finset.sum_smul,x.property.2,one_smul]
  change (1 - height (fun i : Fin (q+1) => (i,b)) x) •
    s (floorMap (fun i : Fin (q+1) => (i,b)) x) +
    height (fun i : Fin (q+1) => (i,b)) x • u (floorMap (fun i : Fin (q+1) => (i,b)) x) = _
  rw [hh,hf]
  cases b <;> simp

end HodgePair.Prism
end

/- The geometric interpolation defines a chain homotopy from the identity
to straightening with any assignment of new vertices. -/
noncomputable section
namespace HodgePair.Prism
open OMA.S_wp_hodge_conjecture OMA.PairHodge
open scoped BigOperators

variable {p q n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def lin (a : E → E) (q : ℕ) : Chain q E →ₗ[ℚ] Chain q E :=
  Finsupp.linearCombination ℚ (fun s => Finsupp.single (straight a s) 1)

lemma lin_single (a : E → E) (s : Simplex q E) (x : ℚ) :
    lin a q (Finsupp.single s x) = Finsupp.single (straight a s) x := by
  simp [lin]

lemma boundary_lin (a : E → E) (c : Chain (q+1) E) :
    boundary q (lin a (q+1) c) = lin a q (boundary q c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single s r => simp only [lin_single,boundary_single,map_smul,map_sum,straight_face]

def realize (s u : Simplex q E) (p : ℕ) :
    TupleChain p (Color q) →ₗ[ℚ] Chain p E :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (interpolate s u v) 1)

lemma realize_single (s u : Simplex q E) (v : Fin (p+1) → Color q) (x : ℚ) :
    realize s u p (Finsupp.single v x) = Finsupp.single (interpolate s u v) x := by
  simp [realize]

lemma realize_boundary (s u : Simplex q E) (c : TupleChain (p+1) (Color q)) :
    boundary p (realize s u (p+1) c) = realize s u p (bd p _ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single v r =>
    simp only [realize_single,boundary_single,bd_single,map_smul,map_sum,interpolate_face]

lemma realize_send (s u : Simplex (q+1) E) (c : TupleChain p (Color q)) (i : Fin (q+2)) :
    realize s u p (send (Prod.map i.succAbove id) c) =
      realize (simplexFace s i) (simplexFace u i) p c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single v r =>
    rw [send_single,realize_single,realize_single,interpolate_send]

lemma realize_cap (s u : Simplex q E) (b : Bool) :
    realize s u q (cap id b) = Finsupp.single (if b then u else s) 1 := by
  rw [cap,realize_single]
  exact congrArg (fun y => Finsupp.single y 1) (interpolate_end s u b)

lemma realize_prism_face (s u : Simplex (q+1) E) (i : Fin (q+2)) :
    realize s u (q+1) (prism q (id ∘ i.succAbove)) =
      realize (simplexFace s i) (simplexFace u i) (q+1) (prism q id) := by
  rw [← realize_send]
  exact congrArg (realize s u (q+1)) (send_prism i.succAbove q id).symm

def track (a : E → E) (q : ℕ) : Chain q E →ₗ[ℚ] Chain (q+1) E :=
  Finsupp.linearCombination ℚ (fun s => realize s (straight a s) (q+1) (prism q id))

lemma track_single (a : E → E) (s : Simplex q E) (x : ℚ) :
    track a q (Finsupp.single s x) = x • realize s (straight a s) (q+1) (prism q id) :=
  Finsupp.linearCombination_single _ _ _

lemma boundary_track_zero (a : E → E) (c : Chain 0 E) :
    boundary 0 (track a 0 c) = c - lin a 0 c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]; abel
  | single s r =>
    rw [track_single, map_smul, realize_boundary, bd_prism_zero, map_sub,
      realize_cap,realize_cap,lin_single]
    simp [smul_sub]

lemma boundary_track_succ (a : E → E) (c : Chain (q+1) E) :
    boundary (q+1) (track a (q+1) c) = c - lin a (q+1) c - track a q (boundary q c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]; abel
  | single s r =>
    rw [track_single,map_smul,realize_boundary,bd_prism,map_sub,map_sub,
      realize_cap,realize_cap,map_sum,boundary_single,lin_single,map_smul,map_sum,
      smul_sub,smul_sub]
    simp only [Bool.false_eq_true,↓reduceIte,Finsupp.smul_single,smul_eq_mul,mul_one]
    simp_rw [map_smul,realize_prism_face,straight_face,track_single]

lemma boundary_track (a : E → E) {c : Chain q E} (hz : IsCycle c) :
    boundary q (track a q c) = c - lin a q c := by
  cases q with
  | zero => exact boundary_track_zero a c
  | succ j =>
    change boundary j c = 0 at hz
    rw [boundary_track_succ,hz,map_zero,sub_zero]

lemma lin_cycle (a : E → E) {c : Chain q E} (hz : IsCycle c) :
    IsCycle (lin a q c) := by
  cases q with
  | zero => trivial
  | succ j =>
    change boundary j c = 0 at hz
    change boundary j _ = 0
    rw [boundary_lin,hz,map_zero]

end HodgePair.Prism
end


namespace HodgePair.Rel
open OMA.S_wp_hodge_conjecture
section
variable {E : Type} [TopologicalSpace E] {n j : ℕ}

-- My chain lemmas in #326411 and #325942, reproduced locally.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/326411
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

end
end HodgePair.Rel
/- Comparing singular cycles with their images in a neighborhood. -/
noncomputable section
namespace HodgePair.Rel
open OMA.S_wp_hodge_conjecture OMA.PairHodge

open HodgePair.Prism

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q p : ℕ}

def sweep (a : C(E,E)) (q : ℕ) : Chain q E →ₗ[ℚ] Chain (q+1) E :=
  Finsupp.linearCombination ℚ (fun s => realize s (a.comp s) (q+1) (prism q id))

lemma sweep_single (a : C(E,E)) (s : Simplex q E) (x : ℚ) :
    sweep a q (Finsupp.single s x) = x • realize s (a.comp s) (q+1) (prism q id) :=
  Finsupp.linearCombination_single _ _ _

omit [NormedSpace ℝ E] in
lemma post_face (a : C(E,E)) (s : Simplex (q+1) E) (i : Fin (q+2)) :
    simplexFace (a.comp s) i = a.comp (simplexFace s i) := rfl

lemma boundary_sweep_zero (a : C(E,E)) (c : Chain 0 E) :
    boundary 0 (sweep a 0 c) = c - pushChain a c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]; abel
  | single s r =>
    rw [sweep_single,map_smul,realize_boundary,bd_prism_zero,map_sub,
      realize_cap,realize_cap,pushChain_single]
    simp [smul_sub]

lemma boundary_sweep_succ (a : C(E,E)) (c : Chain (q+1) E) :
    boundary (q+1) (sweep a (q+1) c) =
      c - pushChain a c - sweep a q (boundary q c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]; abel
  | single s r =>
    rw [sweep_single,map_smul,realize_boundary,bd_prism,map_sub,map_sub,
      realize_cap,realize_cap,map_sum,boundary_single,pushChain_single,map_smul,map_sum,
      smul_sub,smul_sub]
    simp only [Bool.false_eq_true,↓reduceIte,Finsupp.smul_single,smul_eq_mul,mul_one]
    simp_rw [map_smul,realize_prism_face,post_face,sweep_single]

lemma boundary_sweep (a : C(E,E)) {c : Chain q E} (hz : IsCycle c) :
    boundary q (sweep a q c) = c - pushChain a c := by
  cases q with
  | zero => exact boundary_sweep_zero a c
  | succ j =>
    change boundary j c = 0 at hz
    rw [boundary_sweep_succ,hz,map_zero,sub_zero]

variable {X Y U V : Set E} {r : ℝ} {a : C(E,E)}

lemma realize_inside {s u : Simplex q E} (c : TupleChain p (Color q))
    (h : ∀ x, ∀ t ∈ Set.Icc (0:ℝ) 1, (1-t) • s x + t • u x ∈ U) :
    ChainIn U (realize s u p c) := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact chainIn_zero _
  | add x y hx hy => rw [map_add]; exact chainIn_add hx hy
  | single v w =>
    rw [realize_single]
    exact chainIn_single _ _ fun t => h (floorMap v t) _ (height_bounds v t)

omit [NormedSpace ℝ E] in
lemma on_atoms {c : Chain q E} (F : Chain q E →ₗ[ℚ] Chain p E)
    (h : ∀ s, c s ≠ 0 → ChainIn U (F (Finsupp.single s 1))) :
    ChainIn U (F c) := by
  rw [← atom_decomp c,map_sum]
  apply chainIn_sum
  intro s hs
  rw [map_smul]
  exact chainIn_smul _ (h _ (Finsupp.mem_support_iff.mp hs))

lemma sweep_inside (h : ∀ x ∈ V, ∀ t ∈ Set.Icc (0:ℝ) 1,
    (1-t) • x + t • a x ∈ U) {c : Chain q E} (hc : ChainIn V c) :
    ChainIn U (sweep a q c) := by
  apply on_atoms
  intro s hs
  rw [sweep_single,one_smul]
  exact realize_inside _ fun x => h _ (hc s hs x)

lemma track_inside (ht : Metric.thickening r X ⊆ U)
    {c : Chain q E} (hc : ChainIn X c) (hf : ∀ s, c s ≠ 0 → ∀ x y, dist (s x) (s y) < r) :
    ChainIn U (track id q c) := by
  apply on_atoms
  intro s hs
  rw [track_single,one_smul]
  let o := stdVert q 0
  have hb := convex_ball (s o) r
  have hm : ∀ x, s x ∈ Metric.ball (s o) r := fun x => hf s hs x o
  have hw : ∀ x, straight id s x ∈ Metric.ball (s o) r :=
    blend_mem hb (fun i => hm (stdVert q i))
  apply realize_inside
  intro x t h
  exact ht (Metric.mem_thickening_iff.mpr ⟨s o,hc s hs o,
    hb (hm x) (hw x) (sub_nonneg.mpr h.2) h.1 (sub_add_cancel _ _)⟩)

omit [NormedSpace ℝ E] in
lemma push_fixed (h : ∀ x ∈ X, a x = x) {c : Chain q E} (hc : ChainIn X c) :
    pushChain a c = c := by
  apply on_eq _ LinearMap.id c
  intro s hs
  rw [pushChain_single,show a.comp s = s from ContinuousMap.ext fun x => h _ (hc s hs x)]
  rfl

omit [NormedSpace ℝ E] in
lemma push_cycle (a : C(E,E)) {c : Chain q E} (hz : IsCycle c) :
    IsCycle (pushChain a c) := by
  cases q with
  | zero => trivial
  | succ j =>
    change boundary j c = 0 at hz
    change boundary j _ = 0
    rw [boundary_pushChain,hz,map_zero]

end HodgePair.Rel
end
noncomputable section
namespace HodgePair.Rel
open OMA.S_wp_hodge_conjecture OMA.PairHodge
open Prism

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {q : ℕ} {X Y U V : Set E}

/-- A global *ambient* map that is a retraction on a neighborhood.
Its values outside that neighborhood need not belong to the set. -/
def HasRetraction {F : Type} [TopologicalSpace F] (X : Set F) : Prop :=
  ∃ (U : Set F) (r : C(F,F)), IsOpen U ∧ X ⊆ U ∧
    (∀ x ∈ X, r x = x) ∧ ∀ x ∈ U, r x ∈ X

end HodgePair.Rel
end
/-
# Sign cells of real univariate polynomials

We use bounded one-variable projection. In a derivative-closed family
every sign cell is convex. At a regular point (no zeros except zero
polynomials), even the open segment between two compatible weak
signs has the original signs.
-/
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

/-
# Saving the signs of a polynomial from boundary data

If one additional polynomial has a nonzero derivative in the lower
family, its extrema on a closed cell are attained at interval endpoints
or roots of active lower polynomials. Those are exactly the values that
can be transferred by evaluation and remainders.
-/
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

/- Polynomial pseudo-remainders control a sign at a root, without
division in the ring of parameters. Each reduction multiplies the
value by a square of a nonzero leading coefficient. -/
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

/-- A finite control set covers every possible loss of degree on
specializing q. All auxiliary polynomials have strictly smaller degree. -/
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

/- Finite controls for closed interval endpoints and specialized roots. -/
namespace HodgePair.RealAlg
open Polynomial

variable {A : Type} [CommRing A] {p : A[X]} {S T : Finset A[X]} {d : ℕ}

/-- Close a finite family under differentiation. Only polynomials of
strictly lower degree than the bound can be added. -/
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

/-
# One real variable of quantifier elimination

A finite family of signs in a bounded variable projects to a test using
only finitely many signs in the coefficient ring. The proof eliminates a
polynomial of maximal degree by examining the extrema on sign cells of
its derivative and the other polynomials. Pseudo-remainders recover the
signs at the endpoints, even after specialization drops the degree.
-/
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

/- Pass from a bounded coordinate to an arbitrary real coordinate. -/
namespace HodgePair.RealAlg
open Polynomial Set

private lemma parametrize (t : ℝ) :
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

/-- Eliminate one unrestricted real variable. The result is a finite list
of signs in the coefficient ring. The list serves for all specializations. -/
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

/-
# Semialgebraic formulas

Parametrize by the real points of a commutative real algebra. A predicate
is definable here if finitely many elements' signs determine its truth.
Closure under quantifying over a real number follows by adjoining an
indeterminate and projecting the signs, with no effective assumptions.
-/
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

/- Real vector quantification and substitution for parameter polynomials. -/
namespace HodgePair.RealAlg
open scoped Classical
variable {A B I : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]

namespace Def

private theorem exAux (s : Finset I) :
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

/- One-dimensional finite sign tests stabilize immediately to either
side of every real point. -/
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

/- Definable functions of one variable and the two local order tests. -/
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

/- Local comparisons in ordered real intervals, without continuity. -/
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

/-- Two points of an open interval must fall in each other's assigned neighborhoods.
Only countably many rational subintervals can be chosen. -/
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

/-
# Simultaneous selection of extrema of compact fibers

Subsequent minimizations are over the minimizing set of the preceding
ones. After doing this for each scalar coordinate there is at most one
point in each fiber. No uniqueness of a minimizer is assumed.
-/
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

/- Select a point on each small positive level, minimizing a given cost.
The coordinates and the value are simultaneously monotone. -/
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

/-- When the cost is zero on the zero set, it gets uniformly small near level zero. -/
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

/- An increasing bound for the variation, normalized to tend to zero. -/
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

/-
# Variation along a choice of points in level sets

The selector z need not be continuous. For nearby levels s and t,
either z(s) is near z(t) and the derivative estimate at z(t) applies,
or the distance of the chosen points is large compared with |s - t|.
This gives a local comparison that extends across the interval.
-/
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

/-
# Uniform slope control near a compact zero set

Inspired by K. Kurdyka, On gradients of functions definable in o-minimal
structures (1998), Theorem 1. This form for discrete descent only needs
one-sided estimates on increments, with no differentiation of a selected
path and no regularity of the zero set.
-/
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

/- Real polynomial expressions together with the calculus facts we need. -/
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

/-
# The coordinate gradient

Use the sup norm on the product, and the Euclidean squared length as
cost. The two estimates comparing them suffice for the iteration.
-/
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

/- A uniform quadratic remainder estimate in a neighborhood of a compact set. -/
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

/- A fixed positive step decreases the polynomial by at least half
the predicted first-order decrease, uniformly on the compact sublevel. -/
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

/-
# Convergence and continuity of a discrete retraction

We allow a discontinuous length bound L. Continuity follows by
performing a fixed finite number of steps and estimating both tails
near a single starting point.
-/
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

/- Extension to a globally continuous ambient map, including the cases
of an empty zero set or an identically vanishing polynomial. -/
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

/- Real coordinates and complex polynomial expressions. -/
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

/- Packaging a finite system of real or complex polynomial equations
as the zero set of a single nonnegative real polynomial. -/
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

/-
# Equations for a projective algebraic set in projector coordinates

Each nonzero column must represent the matrix itself. Clear the column
norm squared in this condition so it is automatic on zero columns.
Impose the homogeneous equations even on zero columns and a single
unit-sphere equation to exclude the zero matrix.
-/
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

/- Application to all projective algebraic pairs. -/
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
namespace HodgeFiniteBettiH3Aux

open OMA.S_wp_hodge_conjecture Set Metric Filter Module
open scoped Classical BigOperators Topology
-- Part 2: Chain functoriality and simplicial helpers

private lemma single_eq_smul_one {α : Type*} (x : α) (q : ℚ) :
    Finsupp.single x q = q • Finsupp.single x (1 : ℚ) := by
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma stdSimplex_map_val {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1)) (t : BarySimplex a)
    (j : Fin (b + 1)) :
    (_root_.stdSimplex.map f t).val j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (a + 1) => f i = j), t.val i := by
  change FunOnFinite.linearMap ℝ ℝ f t.val j = _
  rw [FunOnFinite.linearMap_apply_apply]

private lemma stdSimplex_map_succAbove_self {k : ℕ} (i : Fin (k + 2)) (t : BarySimplex k) :
    (_root_.stdSimplex.map i.succAbove t).val i = 0 := by
  rw [stdSimplex_map_val]
  have hempty : (Finset.univ.filter fun a : Fin (k + 1) => i.succAbove a = i) = ∅ := by
    ext a; simp [Fin.succAbove_ne]
  rw [hempty, Finset.sum_empty]

private lemma stdSimplex_map_succAbove_hit {k : ℕ} (i : Fin (k + 2)) (t : BarySimplex k)
    (a : Fin (k + 1)) :
    (_root_.stdSimplex.map i.succAbove t).val (i.succAbove a) = t.val a := by
  rw [stdSimplex_map_val]
  have hsing : (Finset.univ.filter fun b : Fin (k + 1) => i.succAbove b = i.succAbove a) = {a} := by
    ext b; simp [(Fin.succAbove_right_injective (p := i)).eq_iff]
  rw [hsing, Finset.sum_singleton]

private noncomputable def pushChain {k : ℕ} {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F] (f : C(E, F)) :
    Chain k E →ₗ[ℚ] Chain k F :=
  Finsupp.lmapDomain ℚ ℚ (fun s : Simplex k E => f.comp s)

private lemma pushChain_comp {k : ℕ} {E F G : Type*}
    [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
    (g : C(F, G)) (f : C(E, F)) (a : Chain k E) :
    pushChain g (pushChain f a) = pushChain (g.comp f) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single s q =>
    simp only [pushChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl

private lemma pushChain_id {k : ℕ} {E : Type*} [TopologicalSpace E] (a : Chain k E) :
    pushChain (ContinuousMap.id E) a = a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single s q =>
    simp only [pushChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl

private lemma pushChain_congr_on_chainIn {k : ℕ} {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F] {A : Set E}
    {f g : C(E, F)} (hfg : EqOn f g A) {a : Chain k E} (ha : ChainIn A a) :
    pushChain f a = pushChain g a := by
  have hsub : a ∈ Submodule.span ℚ {c : Chain k E | ∃ s : Simplex k E, (∀ t, s t ∈ A) ∧ c = Finsupp.single s 1} := by
    rw [← Finsupp.sum_single a, Finsupp.sum]
    refine Submodule.sum_mem _ fun s hs => ?_
    rw [single_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, ha s (Finsupp.mem_support_iff.mp hs), rfl⟩)
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hsub
  · rintro _ ⟨s, hs, rfl⟩
    simp only [pushChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    congr 1
    ext t
    exact hfg (hs t)
  · simp
  · intro x y _ _ hx hy; simp [map_add, hx, hy]
  · intro q x _ hx; simp [map_smul, hx]

private lemma boundary_pushChain {j : ℕ} {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F] (f : C(E, F)) (a : Chain (j + 1) E) :
    boundary j (pushChain f a) = pushChain f (boundary j a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single s q =>
    simp only [pushChain, boundary, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      Finsupp.linearCombination_single, map_smul, map_sum]
    congr 1

private lemma chainIn_pushChain {k : ℕ} {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F] (f : C(E, F))
    {A : Set E} {B : Set F} (hf : MapsTo f A B)
    {a : Chain k E} (ha : ChainIn A a) :
    ChainIn B (pushChain f a) := by
  intro s hs t
  have hsub := Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr hs)
  rcases Finset.mem_image.mp hsub with ⟨s0, hs0, rfl⟩
  exact hf (ha s0 (Finsupp.mem_support_iff.mp hs0) t)

private lemma chainIn_zero {k : ℕ} {E : Type*} [TopologicalSpace E] (A : Set E) :
    ChainIn A (0 : Chain k E) := fun _ hs => absurd rfl hs

private lemma chainIn_add {k : ℕ} {E : Type*} [TopologicalSpace E] {A : Set E}
    {a b : Chain k E} (ha : ChainIn A a) (hb : ChainIn A b) :
    ChainIn A (a + b) := by
  intro s hs t
  by_cases hsa : a s = 0
  · have hsb : b s ≠ 0 := by intro h0; apply hs; simp [hsa, h0]
    exact hb s hsb t
  · exact ha s hsa t

private lemma chainIn_neg {k : ℕ} {E : Type*} [TopologicalSpace E] {A : Set E}
    {a : Chain k E} (ha : ChainIn A a) : ChainIn A (-a) := by
  intro s hs t
  exact ha s (fun h0 => hs (by simp [h0])) t

private lemma chainIn_smul {k : ℕ} {E : Type*} [TopologicalSpace E] {A : Set E}
    (q : ℚ) {a : Chain k E} (ha : ChainIn A a) : ChainIn A (q • a) := by
  intro s hs t
  exact ha s (fun h0 => hs (by simp [h0])) t

private lemma chainIn_sum {k : ℕ} {E ι : Type*} [TopologicalSpace E] {A : Set E}
    (I : Finset ι) (g : ι → Chain k E) (hg : ∀ i ∈ I, ChainIn A (g i)) :
    ChainIn A (∑ i ∈ I, g i) := by
  induction I using Finset.induction_on with
  | empty => simpa using chainIn_zero A
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact chainIn_add (hg a (Finset.mem_insert_self a t))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private lemma predAbove_val_cases {k : ℕ} (p : Fin (k + 1)) (m : Fin (k + 2)) :
    (p.predAbove m).val = if m.val ≤ p.val then m.val else m.val - 1 := by
  by_cases h : p.castSucc < m
  · have hgt : ¬ m.val ≤ p.val := by
      have : p.val < m.val := h
      omega
    simp only [Fin.predAbove, h, ↓reduceDIte, hgt, ↓reduceIte, Fin.val_pred]
  · have hle : m.val ≤ p.val := by
      have : ¬ p.val < m.val := h
      omega
    simp only [Fin.predAbove, h, ↓reduceDIte, hle, ↓reduceIte]
    rfl

private lemma succAbove_val_cases {k : ℕ} (q : Fin (k + 2)) (i : Fin (k + 1)) :
    (q.succAbove i).val = if i.val < q.val then i.val else i.val + 1 := by
  by_cases h : i.castSucc < q
  · have hlt : i.val < q.val := h
    simp only [Fin.succAbove, h, ↓reduceIte, hlt, Fin.val_castSucc]
  · have hge : ¬ i.val < q.val := fun hl => h hl
    simp only [Fin.succAbove, h, ↓reduceIte, hge, Fin.val_succ]

private lemma fin_succAbove_comp_le {k : ℕ} {i : Fin (k + 2)} {j : Fin (k + 3)}
    (hij : i.castSucc < j) :
    j.succAbove ∘ i.succAbove = i.castSucc.succAbove ∘ (j.pred (Fin.ne_zero_of_lt hij)).succAbove := by
  funext m
  apply Fin.ext
  simp only [Function.comp_apply, succAbove_val_cases, Fin.val_castSucc, Fin.val_pred]
  have hijv : i.val < j.val := hij
  split_ifs <;> omega

private lemma sum_alt_fin_cancel {k : ℕ} {M : Type*} [AddCommGroup M] [Module ℚ M]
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

-- Part 3: Affine chains, cone operator, barycentric subdivision sd, and chain homotopy T

private abbrev AffChain (k m : ℕ) := (Fin (k + 1) → BarySimplex m) →₀ ℚ

private noncomputable def affBd (k m : ℕ) : AffChain (k + 1) m →ₗ[ℚ] AffChain k m :=
  Finsupp.linearCombination ℚ fun v =>
    ∑ i : Fin (k + 2), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val)

private noncomputable def affCone {k m : ℕ} (b : BarySimplex m) :
    AffChain k m →ₗ[ℚ] AffChain (k + 1) m :=
  Finsupp.lmapDomain ℚ ℚ fun v => Fin.cons b v

private lemma affBd_affBd (k m : ℕ) (c : AffChain (k + 2) m) :
    affBd k m (affBd (k + 1) m c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single v q =>
    rw [single_eq_smul_one, map_smul, map_smul]
    suffices h : affBd k m (affBd (k + 1) m (Finsupp.single v 1)) = 0 by
      rw [h, smul_zero]
    simp only [affBd, Finsupp.linearCombination_single, one_smul, map_sum]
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

private lemma affBd_affCone_zero {m : ℕ} (b : BarySimplex m) (v : Fin 1 → BarySimplex m) :
    affBd 0 m (affCone b (Finsupp.single v 1)) =
      Finsupp.single v 1 - Finsupp.single (fun _ => b) 1 := by
  simp only [affCone, affBd, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    Finsupp.linearCombination_single, one_smul]
  rw [Fin.sum_univ_two]
  have h0 : Fin.cons b v ∘ (0 : Fin 2).succAbove = v := by
    ext i; fin_cases i; rfl
  have h1 : Fin.cons b v ∘ (1 : Fin 2).succAbove = fun _ => b := by
    ext i; fin_cases i; rfl
  rw [h0, h1]
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, sub_eq_add_neg, ← Finsupp.single_neg]

private lemma affBd_affCone_succ {k m : ℕ} (b : BarySimplex m) (c : AffChain (k + 1) m) :
    affBd (k + 1) m (affCone b c) = c - affCone b (affBd k m c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | single v q =>
    rw [single_eq_smul_one, map_smul, map_smul, map_smul, map_smul, ← smul_sub]
    congr 1
    have hcone : affCone b (Finsupp.single v 1) = Finsupp.single (Fin.cons b v) 1 := by
      simp [affCone, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rw [hcone]
    simp only [affBd, Finsupp.linearCombination_single, one_smul, map_sum]
    rw [Fin.sum_univ_succ]
    have h0 : Fin.cons b v ∘ (0 : Fin (k + 3)).succAbove = v := by
      ext i; simp [Fin.succAbove_zero]
    rw [h0, Fin.val_zero, pow_zero, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : Fin.cons b v ∘ i.succ.succAbove = Fin.cons b (v ∘ i.succAbove) := by
      ext j
      refine Fin.cases ?_ ?_ j
      · have h0' : i.succ.succAbove 0 = 0 := by
          apply Fin.ext; rw [succAbove_val_cases]; simp
        simp [h0']
      · intro r
        have hr' : i.succ.succAbove r.succ = (i.succAbove r).succ := by
          apply Fin.ext; simp only [Fin.val_succ, succAbove_val_cases]; split_ifs <;> omega
        simp [hr']
    rw [hi, Fin.val_succ, pow_succ, mul_neg_one, affCone, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, ← Finsupp.single_neg]

private noncomputable def barycenter {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) :
    BarySimplex m :=
  ⟨fun r => ((k + 1 : ℝ)⁻¹) * ∑ i : Fin (k + 1), (v i).val r, by
    refine ⟨?_, ?_⟩
    · intro r
      exact mul_nonneg (inv_nonneg.mpr (by positivity))
        (Finset.sum_nonneg fun i _ => (v i).property.1 r)
    · rw [← Finset.mul_sum, Finset.sum_comm]
      have hsum : ∑ i : Fin (k + 1), ∑ r : Fin (m + 1), (v i).val r = (k + 1 : ℝ) := by
        have h1 : ∀ i : Fin (k + 1), ∑ r : Fin (m + 1), (v i).val r = 1 :=
          fun i => (v i).property.2
        simp [h1]
      rw [hsum, inv_mul_cancel₀ (by positivity)]⟩

private noncomputable def sdAff (m : ℕ) : (k : ℕ) → AffChain k m →ₗ[ℚ] AffChain k m
  | 0 => LinearMap.id
  | k + 1 =>
    Finsupp.linearCombination ℚ fun v =>
      affCone (barycenter v) (sdAff m k (affBd k m (Finsupp.single v 1)))

private lemma sdAff_zero_apply (m : ℕ) (c : AffChain 0 m) : sdAff m 0 c = c := rfl

private lemma sdAff_succ_single (m k : ℕ) (v : Fin (k + 2) → BarySimplex m) :
    sdAff m (k + 1) (Finsupp.single v 1) =
      affCone (barycenter v) (sdAff m k (affBd k m (Finsupp.single v 1))) := by
  simp [sdAff]

private lemma affBd_sdAff (m : ℕ) : ∀ (k : ℕ) (c : AffChain (k + 1) m),
    affBd k m (sdAff m (k + 1) c) = sdAff m k (affBd k m c)
  | 0, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single v q =>
      rw [single_eq_smul_one, map_smul, map_smul, map_smul, map_smul]
      congr 1
      rw [sdAff_succ_single, sdAff_zero_apply]
      have hbd : affBd 0 m (Finsupp.single v 1) =
          Finsupp.single (v ∘ (0 : Fin 2).succAbove) 1 -
          Finsupp.single (v ∘ (1 : Fin 2).succAbove) 1 := by
        simp only [affBd, Finsupp.linearCombination_single, one_smul]
        rw [Fin.sum_univ_two]
        simp [sub_eq_add_neg, ← Finsupp.single_neg]
      rw [hbd, map_sub, map_sub, affBd_affCone_zero, affBd_affCone_zero]
      abel
  | k + 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single v q =>
      rw [single_eq_smul_one, map_smul, map_smul, map_smul, map_smul]
      congr 1
      rw [sdAff_succ_single, affBd_affCone_succ, affBd_sdAff m k, affBd_affBd, map_zero, map_zero, sub_zero]

private noncomputable def TAff (m : ℕ) : (k : ℕ) → AffChain k m →ₗ[ℚ] AffChain (k + 1) m
  | 0 => 0
  | k + 1 =>
    Finsupp.linearCombination ℚ fun v =>
      affCone (barycenter v)
        (sdAff m (k + 1) (Finsupp.single v 1) - Finsupp.single v 1 -
         TAff m k (affBd k m (Finsupp.single v 1)))

private lemma TAff_zero_apply (m : ℕ) (c : AffChain 0 m) : TAff m 0 c = 0 := rfl

private lemma TAff_succ_single (m k : ℕ) (v : Fin (k + 2) → BarySimplex m) :
    TAff m (k + 1) (Finsupp.single v 1) =
      affCone (barycenter v)
        (sdAff m (k + 1) (Finsupp.single v 1) - Finsupp.single v 1 -
         TAff m k (affBd k m (Finsupp.single v 1))) := by
  simp [TAff]

private lemma affBd_TAff_succ (m : ℕ) : ∀ (k : ℕ) (c : AffChain (k + 1) m),
    affBd (k + 1) m (TAff m (k + 1) c) + TAff m k (affBd k m c) =
      sdAff m (k + 1) c - c
  | 0, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add]
      calc (affBd 1 m (TAff m 1 x) + affBd 1 m (TAff m 1 y)) + (TAff m 0 (affBd 0 m x) + TAff m 0 (affBd 0 m y))
          = (affBd 1 m (TAff m 1 x) + TAff m 0 (affBd 0 m x)) +
            (affBd 1 m (TAff m 1 y) + TAff m 0 (affBd 0 m y)) := by abel
        _ = (sdAff m 1 x - x) + (sdAff m 1 y - y) := by rw [hx, hy]
        _ = (sdAff m 1 x + sdAff m 1 y) - (x + y) := by abel
    | single v q =>
      rw [single_eq_smul_one, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add, ← smul_sub]
      congr 1
      rw [TAff_succ_single, TAff_zero_apply, sub_zero, add_zero, affBd_affCone_succ, map_sub,
        affBd_sdAff m 0, sdAff_zero_apply, sub_self, map_zero, sub_zero]
  | k + 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add]
      calc (affBd (k + 2) m (TAff m (k + 2) x) + affBd (k + 2) m (TAff m (k + 2) y)) +
            (TAff m (k + 1) (affBd (k + 1) m x) + TAff m (k + 1) (affBd (k + 1) m y))
          = (affBd (k + 2) m (TAff m (k + 2) x) + TAff m (k + 1) (affBd (k + 1) m x)) +
            (affBd (k + 2) m (TAff m (k + 2) y) + TAff m (k + 1) (affBd (k + 1) m y)) := by abel
        _ = (sdAff m (k + 2) x - x) + (sdAff m (k + 2) y - y) := by rw [hx, hy]
        _ = (sdAff m (k + 2) x + sdAff m (k + 2) y) - (x + y) := by abel
    | single v q =>
      rw [single_eq_smul_one, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add, ← smul_sub]
      congr 1
      rw [TAff_succ_single, affBd_affCone_succ]
      have hvan : affBd (k + 1) m (sdAff m (k + 2) (Finsupp.single v 1) - Finsupp.single v 1 -
          TAff m (k + 1) (affBd (k + 1) m (Finsupp.single v 1))) = 0 := by
        rw [map_sub, map_sub, affBd_sdAff m (k + 1)]
        have hih := affBd_TAff_succ m k (affBd (k + 1) m (Finsupp.single v 1))
        rw [affBd_affBd, map_zero, add_zero] at hih
        rw [hih, sub_self]
      rw [hvan, map_zero, sub_zero]
      abel

-- Diameter contraction of barycentric subdivision on BarySimplex m
private noncomputable def affDiam {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty fun p : Fin (k + 1) × Fin (k + 1) =>
    dist (v p.1) (v p.2)

private lemma dist_le_affDiam {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) (i j : Fin (k + 1)) :
    dist (v i) (v j) ≤ affDiam v :=
  Finset.le_sup' (f := fun p : Fin (k + 1) × Fin (k + 1) => dist (v p.1) (v p.2))
    (Finset.mem_univ (i, j))

private lemma affDiam_nonneg {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) : 0 ≤ affDiam v :=
  le_trans dist_nonneg (dist_le_affDiam v 0 0)

private lemma dist_barycenter_vertex {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) (j : Fin (k + 1)) :
    dist (barycenter v) (v j) ≤ ((k : ℝ) / ((k : ℝ) + 1)) * affDiam v := by
  change dist (barycenter v).val (v j).val ≤ _
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) (affDiam_nonneg v))]
  intro r
  have h1 : (barycenter v).val r - (v j).val r =
      ((k + 1 : ℝ)⁻¹) * ∑ i : Fin (k + 1), ((v i).val r - (v j).val r) := by
    simp only [barycenter, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_sub]
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne' : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne, hne']
    push_cast; ring
  rw [Pi.sub_apply, h1, norm_mul, norm_inv, Real.norm_of_nonneg (by positivity)]
  have hsum_le : ‖∑ i : Fin (k + 1), ((v i).val r - (v j).val r)‖ ≤ (k : ℝ) * affDiam v := by
    calc ‖∑ i : Fin (k + 1), ((v i).val r - (v j).val r)‖
        = ‖∑ i ∈ Finset.univ.erase j, ((v i).val r - (v j).val r)‖ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), sub_self, zero_add]
      _ ≤ ∑ i ∈ Finset.univ.erase j, ‖(v i).val r - (v j).val r‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ Finset.univ.erase j, affDiam v := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hd : dist ((v i).val r) ((v j).val r) ≤ dist (v i).val (v j).val :=
            dist_le_pi_dist (v i).val (v j).val r
          rw [← dist_eq_norm]
          exact hd.trans (dist_le_affDiam v i j)
      _ = (k : ℝ) * affDiam v := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
            Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
  calc ((k : ℝ) + 1)⁻¹ * ‖∑ i : Fin (k + 1), ((v i).val r - (v j).val r)‖
      ≤ ((k : ℝ) + 1)⁻¹ * ((k : ℝ) * affDiam v) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (by positivity))
    _ = ((k : ℝ) / ((k : ℝ) + 1)) * affDiam v := by ring

private lemma dist_convex_comb_le {k m : ℕ} (v : Fin (k + 1) → BarySimplex m)
    (b x : BarySimplex m) {D : ℝ} (hD : 0 ≤ D)
    (hx : ∃ w : Fin (k + 1) → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
      ∀ r, x.val r = ∑ i, w i * (v i).val r)
    (hb : ∀ i, dist b (v i) ≤ D) :
    dist b x ≤ D := by
  rcases hx with ⟨w, hw0, hw1, hxeq⟩
  change dist b.val x.val ≤ D
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hD]
  intro r
  have h1 : b.val r - x.val r = ∑ i : Fin (k + 1), w i * (b.val r - (v i).val r) := by
    rw [hxeq r, Finset.sum_congr rfl (fun i _ => mul_sub (w i) (b.val r) ((v i).val r)),
      Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
  rw [Pi.sub_apply, h1]
  calc ‖∑ i : Fin (k + 1), w i * (b.val r - (v i).val r)‖
      ≤ ∑ i : Fin (k + 1), ‖w i * (b.val r - (v i).val r)‖ := norm_sum_le _ _
    _ = ∑ i : Fin (k + 1), w i * ‖b.val r - (v i).val r‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, Real.norm_of_nonneg (hw0 i)]
    _ ≤ ∑ i : Fin (k + 1), w i * D := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw0 i)
        rw [← dist_eq_norm]
        exact (dist_le_pi_dist b.val (v i).val r).trans (hb i)
    _ = D := by rw [← Finset.sum_mul, hw1, one_mul]

private lemma sdAff_support_props (m : ℕ) : ∀ (k : ℕ) (v : Fin (k + 1) → BarySimplex m)
    (w : Fin (k + 1) → BarySimplex m), w ∈ (sdAff m k (Finsupp.single v 1)).support →
    (∀ j : Fin (k + 1), ∃ lam : Fin (k + 1) → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧
      ∀ r, (w j).val r = ∑ i, lam i * (v i).val r) ∧
    affDiam w ≤ ((k : ℝ) / ((k : ℝ) + 1)) * affDiam v
  | 0, v, w, hw => by
    have hweq : w = v := by
      have h1 : w ∈ (Finsupp.single v (1 : ℚ)).support := by simpa [sdAff] using hw
      exact Finset.mem_singleton.mp (Finsupp.support_single_subset h1)
    subst hweq
    refine ⟨fun j => ⟨fun _ => 1, fun _ => zero_le_one, by simp, fun r => by
      fin_cases j; simp⟩, ?_⟩
    have hd0 : affDiam w = 0 := by
      unfold affDiam
      have hle : (Finset.univ.sup' Finset.univ_nonempty fun p : Fin 1 × Fin 1 => dist (w p.1) (w p.2)) ≤ 0 := by
        rw [Finset.sup'_le_iff]
        intro p _
        have : p.1 = p.2 := Subsingleton.elim p.1 p.2
        rw [this, dist_self]
      exact le_antisymm hle (affDiam_nonneg w)
    simp [hd0]
  | k + 1, v, w, hw => by
    have hw_cone : w ∈ (affCone (barycenter v) (sdAff m k (affBd k m (Finsupp.single v 1)))).support := by
      simpa [sdAff] using hw
    have hsub := Finsupp.mapDomain_support hw_cone
    rcases Finset.mem_image.mp hsub with ⟨w0, hw0_supp, rfl⟩
    have hbd_eq : sdAff m k (affBd k m (Finsupp.single v 1)) =
        ∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) • sdAff m k (Finsupp.single (v ∘ i.succAbove) 1) := by
      simp only [affBd, Finsupp.linearCombination_single, one_smul, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [single_eq_smul_one, map_smul]
    rw [hbd_eq] at hw0_supp
    have hex_i : ∃ i : Fin (k + 2), w0 ∈ (sdAff m k (Finsupp.single (v ∘ i.succAbove) 1)).support := by
      by_contra hall
      have h0 : (∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) • sdAff m k (Finsupp.single (v ∘ i.succAbove) 1)) w0 = 0 := by
        rw [Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hnot : w0 ∉ (sdAff m k (Finsupp.single (v ∘ i.succAbove) 1)).support := fun h => hall ⟨i, h⟩
        rw [Finsupp.smul_apply, Finsupp.notMem_support_iff.mp hnot, smul_zero]
      exact (Finsupp.mem_support_iff.mp hw0_supp) h0
    rcases hex_i with ⟨i0, hi0⟩
    obtain ⟨hcvx0, hdiam0⟩ := sdAff_support_props m k (v ∘ i0.succAbove) w0 hi0
    have hcvx_w0 : ∀ j : Fin (k + 1), ∃ lam : Fin (k + 2) → ℝ, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧
        ∀ r, (w0 j).val r = ∑ i, lam i * (v i).val r := by
      intro j
      rcases hcvx0 j with ⟨lam0, hlam0_nn, hlam0_sum, hlam0_eq⟩
      let lam : Fin (k + 2) → ℝ := Fin.insertNth (α := fun _ => ℝ) i0 (0 : ℝ) lam0
      refine ⟨lam, ?_, ?_, ?_⟩
      · intro i
        by_cases hi : i = i0
        · subst hi; simp [lam]
        · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hi
          simpa [lam] using hlam0_nn a
      · rw [Fin.sum_univ_succAbove _ i0]
        simp [lam, hlam0_sum]
      · intro r
        rw [Fin.sum_univ_succAbove _ i0]
        simpa [lam] using hlam0_eq r
    refine ⟨?_, ?_⟩
    · intro j
      refine Fin.cases ?_ ?_ j
      · refine ⟨fun _ => ((k + 2 : ℝ)⁻¹), fun _ => inv_nonneg.mpr (by positivity), ?_, ?_⟩
        · have hne : (k : ℝ) + 2 ≠ 0 := by positivity
          have hcard : ∑ _i : Fin (k + 2), ((k : ℝ) + 2)⁻¹ = ((k + 2 : ℕ) : ℝ) * ((k : ℝ) + 2)⁻¹ := by
            simp
          rw [hcard]
          push_cast
          exact mul_inv_cancel₀ hne
        · intro r
          simp only [Fin.cons_zero, barycenter]
          rw [← Finset.mul_sum]
          congr 1
          push_cast
          ring
      · intro j'
        exact hcvx_w0 j'
    · have hdiam_eq : affDiam (Fin.cons (barycenter v) w0) =
          Finset.univ.sup' Finset.univ_nonempty (fun p : Fin (k + 2) × Fin (k + 2) =>
            dist (Fin.cons (α := fun _ => BarySimplex m) (barycenter v) w0 p.1)
              (Fin.cons (α := fun _ => BarySimplex m) (barycenter v) w0 p.2)) := rfl
      rw [hdiam_eq, Finset.sup'_le_iff]
      intro p _
      have hface_diam : affDiam (v ∘ i0.succAbove) ≤ affDiam v := by
        unfold affDiam
        rw [Finset.sup'_le_iff]
        intro q _
        exact dist_le_affDiam v (i0.succAbove q.1) (i0.succAbove q.2)
      have hfrac_le : ((k : ℝ) / ((k : ℝ) + 1)) ≤ (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        nlinarith
      have hbary_w0 : ∀ j : Fin (k + 1),
          dist (barycenter v) (w0 j) ≤ (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) * affDiam v := by
        intro j
        refine dist_convex_comb_le v (barycenter v) (w0 j)
          (mul_nonneg (by positivity) (affDiam_nonneg v)) (hcvx_w0 j) fun i => ?_
        exact dist_barycenter_vertex v i
      rcases p with ⟨p1, p2⟩
      refine Fin.cases ?_ ?_ p1
      · refine Fin.cases ?_ ?_ p2
        · simp only [Fin.cons_zero, dist_self]
          exact mul_nonneg (by positivity) (affDiam_nonneg v)
        · intro j2
          simpa only [Fin.cons_zero, Fin.cons_succ] using hbary_w0 j2
      · intro j1
        refine Fin.cases ?_ ?_ p2
        · simp only [Fin.cons_zero, Fin.cons_succ]
          rw [dist_comm]
          exact hbary_w0 j1
        · intro j2
          simp only [Fin.cons_succ]
          calc dist (w0 j1) (w0 j2)
              ≤ affDiam w0 := dist_le_affDiam w0 j1 j2
            _ ≤ ((k : ℝ) / ((k : ℝ) + 1)) * affDiam (v ∘ i0.succAbove) := hdiam0
            _ ≤ (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) * affDiam v :=
                mul_le_mul hfrac_le hface_diam (affDiam_nonneg _) (by positivity)

-- Affine simplices inside BarySimplex m and bridge to singular chains

private noncomputable def affSimp {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) :
    Simplex k (BarySimplex m) :=
  { toFun := fun t =>
      ⟨fun r => ∑ i : Fin (k + 1), t.val i * (v i).val r, by
        refine ⟨fun r => Finset.sum_nonneg fun i _ => mul_nonneg (t.property.1 i) ((v i).property.1 r), ?_⟩
        rw [Finset.sum_comm]
        have h1 : ∀ i : Fin (k + 1), ∑ r : Fin (m + 1), t.val i * (v i).val r = t.val i := fun i => by
          rw [← Finset.mul_sum, (v i).property.2, mul_one]
        simp [h1, t.property.2]⟩
    continuous_toFun := by
      refine Continuous.subtype_mk (continuous_pi fun r => continuous_finsetSum _ fun i _ => ?_) _
      exact ((continuous_apply i).comp continuous_subtype_val).mul continuous_const }

private lemma affSimp_val {k m : ℕ} (v : Fin (k + 1) → BarySimplex m)
    (t : BarySimplex k) (r : Fin (m + 1)) :
    (affSimp v t).val r = ∑ i : Fin (k + 1), t.val i * (v i).val r := rfl

private lemma affSimp_vertex {k : ℕ} :
    affSimp (fun i : Fin (k + 1) => _root_.stdSimplex.vertex (S := ℝ) i) =
      ContinuousMap.id (BarySimplex k) := by
  apply ContinuousMap.ext; intro t
  apply Subtype.ext; funext r
  rw [affSimp_val]
  change ∑ i : Fin (k + 1), t.val i * (Pi.single i (1 : ℝ) : Fin (k + 1) → ℝ) r = t.val r
  rw [Finset.sum_eq_single r]
  · simp
  · intro i _ hir; simp [Pi.single_eq_of_ne (Ne.symm hir)]
  · intro hr; exact absurd (Finset.mem_univ r) hr

private lemma affSimp_comp_vertex {k m : ℕ} (f : Fin (k + 1) → Fin (m + 1)) :
    affSimp (fun i => _root_.stdSimplex.vertex (S := ℝ) (f i)) =
      ⟨_root_.stdSimplex.map f, _root_.stdSimplex.continuous_map f⟩ := by
  apply ContinuousMap.ext; intro t
  apply Subtype.ext; funext j
  rw [affSimp_val]
  dsimp only [ContinuousMap.coe_mk]
  rw [stdSimplex_map_val, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  change t.val i * (Pi.single (f i) (1 : ℝ) : Fin (m + 1) → ℝ) j = if f i = j then t.val i else 0
  by_cases h : f i = j
  · subst h; simp
  · simp [h]

private lemma simplexFace_affSimp {k m : ℕ} (v : Fin (k + 2) → BarySimplex m) (i : Fin (k + 2)) :
    simplexFace (affSimp v) i = affSimp (v ∘ i.succAbove) := by
  apply ContinuousMap.ext; intro t
  apply Subtype.ext; funext r
  simp only [simplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk, affSimp_val]
  rw [Fin.sum_univ_succAbove _ i]
  simp [stdSimplex_map_succAbove_self, stdSimplex_map_succAbove_hit]

private lemma affSimp_dist_le {k m : ℕ} (v : Fin (k + 1) → BarySimplex m)
    (t1 t2 : BarySimplex k) : dist (affSimp v t1) (affSimp v t2) ≤ affDiam v := by
  have h1 : ∀ t : BarySimplex k, ∀ j : Fin (k + 1), dist (v j) (affSimp v t) ≤ affDiam v := fun t j =>
    dist_convex_comb_le v (v j) (affSimp v t) (affDiam_nonneg v)
      ⟨t.val, t.property.1, t.property.2, fun _ => rfl⟩ (fun i => dist_le_affDiam v j i)
  refine dist_convex_comb_le v (affSimp v t1) (affSimp v t2) (affDiam_nonneg v)
    ⟨t2.val, t2.property.1, t2.property.2, fun _ => rfl⟩ (fun j => ?_)
  rw [dist_comm]
  exact h1 t1 j

private noncomputable def toChain {k m : ℕ} : AffChain k m →ₗ[ℚ] Chain k (BarySimplex m) :=
  Finsupp.lmapDomain ℚ ℚ affSimp

private lemma boundary_toChain {k m : ℕ} (c : AffChain (k + 1) m) :
    boundary k (toChain c) = toChain (affBd k m c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single v q =>
    simp only [toChain, boundary, affBd, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      Finsupp.linearCombination_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [simplexFace_affSimp]

-- Singular barycentric subdivision sd and chain homotopy sdHom on any space E
private noncomputable def sd (k : ℕ) {E : Type*} [TopologicalSpace E] :
    Chain k E →ₗ[ℚ] Chain k E :=
  Finsupp.linearCombination ℚ fun s : Simplex k E =>
    pushChain s (toChain (sdAff k k (Finsupp.single (fun i => _root_.stdSimplex.vertex i) 1)))

private noncomputable def sdHom (k : ℕ) {E : Type*} [TopologicalSpace E] :
    Chain k E →ₗ[ℚ] Chain (k + 1) E :=
  Finsupp.linearCombination ℚ fun s : Simplex k E =>
    pushChain s (toChain (TAff k k (Finsupp.single (fun i => _root_.stdSimplex.vertex i) 1)))

private lemma pushChain_affSimp_map {k m r : ℕ} (f : Fin (m + 1) → Fin (r + 1)) (c : AffChain k m) :
    pushChain ⟨_root_.stdSimplex.map f, _root_.stdSimplex.continuous_map f⟩ (toChain c) =
      toChain (Finsupp.lmapDomain ℚ ℚ (fun v => _root_.stdSimplex.map f ∘ v) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single v q =>
    simp only [pushChain, toChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    congr 1
    apply ContinuousMap.ext; intro t
    apply Subtype.ext; funext j
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, stdSimplex_map_val, affSimp_val]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, stdSimplex_map_val]
    rw [Finset.mul_sum]

private lemma barycenter_comp_map {k m r : ℕ} (f : Fin (m + 1) → Fin (r + 1))
    (v : Fin (k + 1) → BarySimplex m) :
    barycenter (_root_.stdSimplex.map f ∘ v) = _root_.stdSimplex.map f (barycenter v) := by
  apply Subtype.ext
  funext j
  change ((k + 1 : ℝ)⁻¹) * ∑ i : Fin (k + 1), (_root_.stdSimplex.map f (v i)).val j =
    (_root_.stdSimplex.map f (barycenter v)).val j
  simp only [stdSimplex_map_val]
  change ((k + 1 : ℝ)⁻¹) * ∑ i : Fin (k + 1), ∑ a ∈ Finset.univ.filter (fun a => f a = j), (v i).val a =
    ∑ a ∈ Finset.univ.filter (fun a => f a = j), ((k + 1 : ℝ)⁻¹) * ∑ i : Fin (k + 1), (v i).val a
  rw [Finset.sum_comm, Finset.mul_sum]

private lemma sdAff_natural {m r : ℕ} (f : Fin (m + 1) → Fin (r + 1)) :
    ∀ (k : ℕ) (c : AffChain k m),
      Finsupp.lmapDomain ℚ ℚ (fun v => _root_.stdSimplex.map f ∘ v) (sdAff m k c) =
        sdAff r k (Finsupp.lmapDomain ℚ ℚ (fun v => _root_.stdSimplex.map f ∘ v) c)
  | 0, c => by simp [sdAff]
  | k + 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single v q =>
      rw [single_eq_smul_one, map_smul, map_smul, map_smul, map_smul]
      congr 1
      rw [sdAff_succ_single]
      have hlmap : Finsupp.lmapDomain ℚ ℚ (fun w : Fin (k + 2) → BarySimplex m => _root_.stdSimplex.map f ∘ w)
          (Finsupp.single v 1) = Finsupp.single (_root_.stdSimplex.map f ∘ v) 1 := by
        simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      rw [hlmap, sdAff_succ_single]
      have hcone_nat : ∀ (b : BarySimplex m) (d : AffChain k m),
          Finsupp.lmapDomain ℚ ℚ (fun w => _root_.stdSimplex.map f ∘ w) (affCone b d) =
            affCone (_root_.stdSimplex.map f b)
              (Finsupp.lmapDomain ℚ ℚ (fun w => _root_.stdSimplex.map f ∘ w) d) := by
        intro b d
        induction d using Finsupp.induction_linear with
        | zero => simp
        | add x y hx hy => simp [map_add, hx, hy]
        | single w q' =>
          simp only [affCone, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
          congr 1
          ext j
          refine Fin.cases rfl (fun _ => rfl) j
      have hbd_nat :
          Finsupp.lmapDomain ℚ ℚ (fun w => _root_.stdSimplex.map f ∘ w)
            (affBd k m (Finsupp.single v 1)) =
          affBd k r (Finsupp.single (_root_.stdSimplex.map f ∘ v) 1) := by
        simp only [affBd, Finsupp.linearCombination_single, one_smul, map_sum,
          Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
        rfl
      rw [hcone_nat, barycenter_comp_map, sdAff_natural f k, hbd_nat]

private lemma TAff_natural {m r : ℕ} (f : Fin (m + 1) → Fin (r + 1)) :
    ∀ (k : ℕ) (c : AffChain k m),
      Finsupp.lmapDomain ℚ ℚ (fun v => _root_.stdSimplex.map f ∘ v) (TAff m k c) =
        TAff r k (Finsupp.lmapDomain ℚ ℚ (fun v => _root_.stdSimplex.map f ∘ v) c)
  | 0, c => by simp [TAff]
  | k + 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single v q =>
      rw [single_eq_smul_one, map_smul, map_smul, map_smul, map_smul]
      congr 1
      rw [TAff_succ_single]
      have hlmap : Finsupp.lmapDomain ℚ ℚ (fun w : Fin (k + 2) → BarySimplex m => _root_.stdSimplex.map f ∘ w)
          (Finsupp.single v 1) = Finsupp.single (_root_.stdSimplex.map f ∘ v) 1 := by
        simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      rw [hlmap, TAff_succ_single]
      have hcone_nat : ∀ (b : BarySimplex m) (d : AffChain (k + 1) m),
          Finsupp.lmapDomain ℚ ℚ (fun w => _root_.stdSimplex.map f ∘ w) (affCone b d) =
            affCone (_root_.stdSimplex.map f b)
              (Finsupp.lmapDomain ℚ ℚ (fun w => _root_.stdSimplex.map f ∘ w) d) := by
        intro b d
        induction d using Finsupp.induction_linear with
        | zero => simp
        | add x y hx hy => simp [map_add, hx, hy]
        | single w q' =>
          simp only [affCone, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
          congr 1
          ext j
          refine Fin.cases rfl (fun _ => rfl) j
      have hbd_nat :
          Finsupp.lmapDomain ℚ ℚ (fun w => _root_.stdSimplex.map f ∘ w)
            (affBd k m (Finsupp.single v 1)) =
          affBd k r (Finsupp.single (_root_.stdSimplex.map f ∘ v) 1) := by
        simp only [affBd, Finsupp.linearCombination_single, one_smul, map_sum,
          Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
        rfl
      rw [hcone_nat, barycenter_comp_map]
      congr 1
      rw [map_sub, map_sub, sdAff_natural f (k + 1), TAff_natural f k, hlmap, hbd_nat]

private lemma sd_single_push {k m : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex m E) (f : Fin (k + 1) → Fin (m + 1)) :
    sd k (Finsupp.single (s.comp ⟨_root_.stdSimplex.map f, _root_.stdSimplex.continuous_map f⟩) 1) =
      pushChain s (toChain (sdAff m k (Finsupp.single (fun i => _root_.stdSimplex.vertex (f i)) 1))) := by
  simp only [sd, Finsupp.linearCombination_single, one_smul]
  rw [← pushChain_comp, pushChain_affSimp_map, sdAff_natural f k]
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  have hcomp : _root_.stdSimplex.map f ∘ (fun i : Fin (k + 1) => _root_.stdSimplex.vertex (S := ℝ) i) =
      fun i => _root_.stdSimplex.vertex (f i) := by
    ext i r; simp [_root_.stdSimplex.map_vertex]
  rw [hcomp]

private lemma sdHom_single_push {k m : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex m E) (f : Fin (k + 1) → Fin (m + 1)) :
    sdHom k (Finsupp.single (s.comp ⟨_root_.stdSimplex.map f, _root_.stdSimplex.continuous_map f⟩) 1) =
      pushChain s (toChain (TAff m k (Finsupp.single (fun i => _root_.stdSimplex.vertex (f i)) 1))) := by
  simp only [sdHom, Finsupp.linearCombination_single, one_smul]
  rw [← pushChain_comp, pushChain_affSimp_map, TAff_natural f k]
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  have hcomp : _root_.stdSimplex.map f ∘ (fun i : Fin (k + 1) => _root_.stdSimplex.vertex (S := ℝ) i) =
      fun i => _root_.stdSimplex.vertex (f i) := by
    ext i r; simp [_root_.stdSimplex.map_vertex]
  rw [hcomp]

private lemma boundary_sd {k : ℕ} {E : Type*} [TopologicalSpace E] (a : Chain (k + 1) E) :
    boundary k (sd (k + 1) a) = sd k (boundary k a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single s q =>
    rw [single_eq_smul_one, map_smul, map_smul, map_smul, map_smul]
    congr 1
    simp only [sd, Finsupp.linearCombination_single, one_smul]
    rw [boundary_pushChain, boundary_toChain, affBd_sdAff]
    simp only [boundary, Finsupp.linearCombination_single, one_smul, map_sum, affBd]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs =>
      rw [single_eq_smul_one, map_smul, map_smul, map_smul]
    conv_rhs =>
      rw [single_eq_smul_one, map_smul]
    congr 1
    rw [one_smul]
    simpa only [Function.comp_def, sd, simplexFace, Finsupp.linearCombination_single, one_smul] using
      (sd_single_push s i.succAbove).symm

private lemma boundary_sdHom_zero {E : Type*} [TopologicalSpace E] (a : Chain 0 E) :
    boundary 0 (sdHom 0 a) = sd 0 a - a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]; abel
  | single s q =>
    rw [single_eq_smul_one, map_smul, map_smul, map_smul, ← smul_sub]
    congr 1
    simp only [sdHom, sd, TAff, sdAff, Finsupp.linearCombination_single, one_smul, LinearMap.zero_apply,
      LinearMap.id_apply, map_zero, toChain, pushChain, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, affSimp_vertex]
    simp

private lemma boundary_sdHom_succ {k : ℕ} {E : Type*} [TopologicalSpace E] (a : Chain (k + 1) E) :
    boundary (k + 1) (sdHom (k + 1) a) + sdHom k (boundary k a) = sd (k + 1) a - a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add]
    calc (boundary (k + 1) (sdHom (k + 1) x) + boundary (k + 1) (sdHom (k + 1) y)) +
          (sdHom k (boundary k x) + sdHom k (boundary k y))
        = (boundary (k + 1) (sdHom (k + 1) x) + sdHom k (boundary k x)) +
          (boundary (k + 1) (sdHom (k + 1) y) + sdHom k (boundary k y)) := by abel
      _ = (sd (k + 1) x - x) + (sd (k + 1) y - y) := by rw [hx, hy]
      _ = (sd (k + 1) x + sd (k + 1) y) - (x + y) := by abel
  | single s q =>
    rw [single_eq_smul_one, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add, ← smul_sub]
    congr 1
    have h1 : boundary (k + 1) (sdHom (k + 1) (Finsupp.single s 1)) =
        pushChain s (toChain (affBd (k + 1) (k + 1) (TAff (k + 1) (k + 1)
          (Finsupp.single (fun i => _root_.stdSimplex.vertex i) 1)))) := by
      simp only [sdHom, Finsupp.linearCombination_single, one_smul]
      rw [boundary_pushChain, boundary_toChain]
    have h2 : sdHom k (boundary k (Finsupp.single s 1)) =
        pushChain s (toChain (TAff (k + 1) k (affBd k (k + 1)
          (Finsupp.single (fun i => _root_.stdSimplex.vertex i) 1)))) := by
      simp only [boundary, Finsupp.linearCombination_single, one_smul, map_sum, affBd]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => rw [single_eq_smul_one, map_smul]
      conv_rhs => rw [single_eq_smul_one, map_smul, map_smul, map_smul]
      congr 1
      exact sdHom_single_push s i.succAbove
    rw [h1, h2, ← map_add, ← map_add, affBd_TAff_succ, map_sub, map_sub]
    have hs_eq : pushChain s (toChain (Finsupp.single (fun i => _root_.stdSimplex.vertex i) (1 : ℚ))) =
        Finsupp.single s 1 := by
      simp only [toChain, pushChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, affSimp_vertex]
      rfl
    have hsd_eq : pushChain s (toChain (sdAff (k + 1) (k + 1)
        (Finsupp.single (fun i => _root_.stdSimplex.vertex i) 1))) =
        sd (k + 1) (Finsupp.single s 1) := by
      simp [sd]
    rw [hs_eq, hsd_eq]

private lemma chainIn_sd {k : ℕ} {E : Type*} [TopologicalSpace E] {A : Set E}
    {a : Chain k E} (ha : ChainIn A a) : ChainIn A (sd k a) := by
  have hsub : a ∈ Submodule.span ℚ {c : Chain k E | ∃ s : Simplex k E, (∀ t, s t ∈ A) ∧ c = Finsupp.single s 1} := by
    rw [← Finsupp.sum_single a, Finsupp.sum]
    refine Submodule.sum_mem _ fun s hs => ?_
    rw [single_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, ha s (Finsupp.mem_support_iff.mp hs), rfl⟩)
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hsub
  · rintro _ ⟨s, hs, rfl⟩
    simp only [sd, Finsupp.linearCombination_single, one_smul]
    exact chainIn_pushChain s (A := Set.univ) (fun t _ => hs t) (fun _ _ _ => Set.mem_univ _)
  · simpa using chainIn_zero A
  · intro x y _ _ hx hy; rw [map_add]; exact chainIn_add hx hy
  · intro q x _ hx; rw [map_smul]; exact chainIn_smul q hx

private lemma chainIn_sdHom {k : ℕ} {E : Type*} [TopologicalSpace E] {A : Set E}
    {a : Chain k E} (ha : ChainIn A a) : ChainIn A (sdHom k a) := by
  have hsub : a ∈ Submodule.span ℚ {c : Chain k E | ∃ s : Simplex k E, (∀ t, s t ∈ A) ∧ c = Finsupp.single s 1} := by
    rw [← Finsupp.sum_single a, Finsupp.sum]
    refine Submodule.sum_mem _ fun s hs => ?_
    rw [single_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, ha s (Finsupp.mem_support_iff.mp hs), rfl⟩)
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hsub
  · rintro _ ⟨s, hs, rfl⟩
    simp only [sdHom, Finsupp.linearCombination_single, one_smul]
    exact chainIn_pushChain s (A := Set.univ) (fun t _ => hs t) (fun _ _ _ => Set.mem_univ _)
  · simpa using chainIn_zero A
  · intro x y _ _ hx hy; rw [map_add]; exact chainIn_add hx hy
  · intro q x _ hx; rw [map_smul]; exact chainIn_smul q hx

private lemma barycenter_comp_affSimp {k m r : ℕ} (v0 : Fin (m + 1) → BarySimplex r)
    (w : Fin (k + 1) → BarySimplex m) :
    barycenter (fun i => affSimp v0 (w i)) = affSimp v0 (barycenter w) := by
  ext j
  change ((k + 1 : ℝ)⁻¹) * ∑ i : Fin (k + 1), ∑ a : Fin (m + 1), (w i).val a * (v0 a).val j =
    ∑ a : Fin (m + 1), (((k + 1 : ℝ)⁻¹) * ∑ i : Fin (k + 1), (w i).val a) * (v0 a).val j
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_mul, mul_assoc]

private lemma sdAff_natural_affSimp {m r : ℕ} (v0 : Fin (m + 1) → BarySimplex r) :
    ∀ (k : ℕ) (c : AffChain k m),
      Finsupp.lmapDomain ℚ ℚ (fun w => affSimp v0 ∘ w) (sdAff m k c) =
        sdAff r k (Finsupp.lmapDomain ℚ ℚ (fun w => affSimp v0 ∘ w) c)
  | 0, c => by simp [sdAff]
  | k + 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single w q =>
      rw [single_eq_smul_one, map_smul, map_smul, map_smul, map_smul]
      congr 1
      rw [sdAff_succ_single]
      have hlmap : Finsupp.lmapDomain ℚ ℚ (fun u : Fin (k + 2) → BarySimplex m => affSimp v0 ∘ u)
          (Finsupp.single w 1) = Finsupp.single (affSimp v0 ∘ w) 1 := by
        simp [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      rw [hlmap, sdAff_succ_single]
      have hcone_nat : ∀ (b : BarySimplex m) (d : AffChain k m),
          Finsupp.lmapDomain ℚ ℚ (fun u => affSimp v0 ∘ u) (affCone b d) =
            affCone (affSimp v0 b)
              (Finsupp.lmapDomain ℚ ℚ (fun u => affSimp v0 ∘ u) d) := by
        intro b d
        induction d using Finsupp.induction_linear with
        | zero => simp
        | add x y hx hy => simp [map_add, hx, hy]
        | single u q' =>
          simp only [affCone, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
          congr 1
          ext j
          refine Fin.cases rfl (fun _ => rfl) j
      have hbd_nat :
          Finsupp.lmapDomain ℚ ℚ (fun u => affSimp v0 ∘ u)
            (affBd k m (Finsupp.single w 1)) =
          affBd k r (Finsupp.single (affSimp v0 ∘ w) 1) := by
        simp only [affBd, Finsupp.linearCombination_single, one_smul, map_sum,
          Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
        rfl
      rw [hcone_nat, ← barycenter_comp_affSimp v0 w, sdAff_natural_affSimp v0 k, hbd_nat]
      rfl

private lemma sd_iter_single_support {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex k E) : ∀ (N : ℕ) (σ : Simplex k E),
      σ ∈ ((sd k)^[N] (Finsupp.single s 1)).support →
      ∃ v : Fin (k + 1) → BarySimplex k,
        σ = s.comp (affSimp v) ∧
        affDiam v ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ N *
          affDiam (fun i : Fin (k + 1) => _root_.stdSimplex.vertex i)
  | 0, σ, hσ => by
    have heq : σ = s := by simpa using hσ
    subst heq
    refine ⟨fun i => _root_.stdSimplex.vertex i, ?_, by simp⟩
    rw [affSimp_vertex]
    rfl
  | N + 1, σ, hσ => by
    rw [Function.iterate_succ_apply'] at hσ
    let prev := (sd k)^[N] (Finsupp.single s 1)
    have hsum_eq : sd k prev = ∑ τ ∈ prev.support, (prev τ) • sd k (Finsupp.single τ 1) := by
      conv_lhs => rw [← Finsupp.sum_single prev, Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [single_eq_smul_one, map_smul]
    rw [hsum_eq] at hσ
    have hex_τ : ∃ τ ∈ prev.support, σ ∈ (sd k (Finsupp.single τ 1)).support := by
      by_contra hall
      have h0 : (∑ τ ∈ prev.support, (prev τ) • sd k (Finsupp.single τ 1)) σ = 0 := by
        rw [Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun τ hτ => ?_
        have hnot : σ ∉ (sd k (Finsupp.single τ 1)).support := fun h => hall ⟨τ, hτ, h⟩
        rw [Finsupp.smul_apply, Finsupp.notMem_support_iff.mp hnot, smul_zero]
      exact (Finsupp.mem_support_iff.mp hσ) h0
    rcases hex_τ with ⟨τ, hτ, hσ_in⟩
    obtain ⟨v0, rfl, hv0_diam⟩ := sd_iter_single_support s N τ hτ
    have hpush_aff : pushChain (affSimp v0) (toChain (sdAff k k (Finsupp.single (fun i => _root_.stdSimplex.vertex i) 1))) =
        toChain (sdAff k k (Finsupp.single v0 1)) := by
      have h1 : ∀ c : AffChain k k,
          pushChain (affSimp v0) (toChain c) =
            toChain (Finsupp.lmapDomain ℚ ℚ (fun w => affSimp v0 ∘ w) c) := by
        intro c
        induction c using Finsupp.induction_linear with
        | zero => simp
        | add x y hx hy => simp [map_add, hx, hy]
        | single w q =>
          simp only [pushChain, toChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
          congr 1
          ext t r
          change ∑ i : Fin (k + 1), (∑ j : Fin (k + 1), t.val j * (w j).val i) * (v0 i).val r =
            ∑ j : Fin (k + 1), t.val j * ∑ i : Fin (k + 1), (w j).val i * (v0 i).val r
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
      rw [h1, sdAff_natural_affSimp v0 k]
      simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      have hv0_comp : affSimp v0 ∘ (fun i : Fin (k + 1) => _root_.stdSimplex.vertex i) = v0 := by
        ext i r
        change ∑ j : Fin (k + 1), (Pi.single i (1 : ℝ) : Fin (k + 1) → ℝ) j * (v0 j).val r = (v0 i).val r
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hv0_comp]
    have hstep : sd k (Finsupp.single (s.comp (affSimp v0)) 1) =
        pushChain s (toChain (sdAff k k (Finsupp.single v0 1))) := by
      simp only [sd, Finsupp.linearCombination_single, one_smul]
      rw [← pushChain_comp, hpush_aff]
    rw [hstep] at hσ_in
    have hsub1 := Finsupp.mapDomain_support hσ_in
    rcases Finset.mem_image.mp hsub1 with ⟨α, hα, rfl⟩
    have hsub2 := Finsupp.mapDomain_support hα
    rcases Finset.mem_image.mp hsub2 with ⟨v1, hv1, rfl⟩
    refine ⟨v1, rfl, ?_⟩
    have hv1_diam := (sdAff_support_props k k v0 v1 hv1).2
    calc affDiam v1 ≤ ((k : ℝ) / ((k : ℝ) + 1)) * affDiam v0 := hv1_diam
      _ ≤ ((k : ℝ) / ((k : ℝ) + 1)) *
            (((k : ℝ) / ((k : ℝ) + 1)) ^ N *
              affDiam (fun i : Fin (k + 1) => _root_.stdSimplex.vertex i)) :=
          mul_le_mul_of_nonneg_left hv0_diam (by positivity)
      _ = ((k : ℝ) / ((k : ℝ) + 1)) ^ (N + 1) *
            affDiam (fun i : Fin (k + 1) => _root_.stdSimplex.vertex i) := by
          rw [pow_succ', mul_assoc]

private lemma isCycle_sd {k : ℕ} {E : Type*} [TopologicalSpace E] {a : Chain k E}
    (ha : IsCycle a) : IsCycle (sd k a) := by
  cases k with
  | zero => trivial
  | succ j =>
    change boundary j (sd (j + 1) a) = 0
    rw [boundary_sd, ha, map_zero]

private lemma sd_iter_homologous {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E} :
    ∀ (N : ℕ) (a : Chain k E), ChainIn X a → IsCycle a →
      ChainIn X ((sd k)^[N] a) ∧ IsCycle ((sd k)^[N] a) ∧
      ∃ b : Chain (k + 1) E, ChainIn X b ∧ boundary k b = (sd k)^[N] a - a
  | 0, a, ha, hcyc => ⟨ha, hcyc, 0, chainIn_zero X, by simp⟩
  | N + 1, a, ha, hcyc => by
    obtain ⟨hX_N, hcyc_N, bN, hbN_X, hbN_eq⟩ := sd_iter_homologous N a ha hcyc
    rw [Function.iterate_succ_apply']
    refine ⟨chainIn_sd hX_N, isCycle_sd hcyc_N, bN + sdHom k ((sd k)^[N] a),
      chainIn_add hbN_X (chainIn_sdHom hX_N), ?_⟩
    rw [map_add, hbN_eq]
    cases k with
    | zero =>
      rw [boundary_sdHom_zero]
      abel
    | succ j =>
      have h1 := boundary_sdHom_succ ((sd (j + 1))^[N] a)
      have hbd0 : boundary j ((sd (j + 1))^[N] a) = 0 := hcyc_N
      rw [hbd0, map_zero, add_zero] at h1
      rw [h1]
      abel

private lemma exists_small_homologous_cycle {n j : ℕ} {X : Set (HSpace n)}
    {r : ℝ} (hr : 0 < r) (a : Chain j (HSpace n)) (ha : ChainIn X a) (hcyc : IsCycle a) :
    ∃ a' : Chain j (HSpace n), ChainIn X a' ∧ IsCycle a' ∧
      (∀ s ∈ a'.support, ∀ t1 t2 : BarySimplex j, dist (s t1) (s t2) < r) ∧
      ∃ b : Chain (j + 1) (HSpace n), ChainIn X b ∧ boundary j b = a' - a := by
  have hcomp : CompactSpace (BarySimplex j) :=
    isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ (Fin (j + 1)))
  let _ : CompactSpace (BarySimplex j) := hcomp
  have hmod : ∀ s : Simplex j (HSpace n), ∃ η : ℝ, 0 < η ∧
      ∀ x y : BarySimplex j, dist x y < η → dist (s x) (s y) < r := by
    intro s
    have huc : UniformContinuous s := CompactSpace.uniformContinuous_of_continuous s.continuous
    rcases Metric.uniformContinuous_iff.mp huc r hr with ⟨η, hη, hbd⟩
    exact ⟨η, hη, fun x y hxy => hbd hxy⟩
  choose ηs hηs_pos hηs_bd using hmod
  obtain ⟨η0, hη0_pos, hη0_le⟩ : ∃ η0 : ℝ, 0 < η0 ∧ ∀ s ∈ a.support, η0 ≤ ηs s := by
    by_cases hempty : a.support.Nonempty
    · obtain ⟨s0, hs0, hmin⟩ := Finset.exists_min_image a.support ηs hempty
      exact ⟨ηs s0, hηs_pos s0, fun s hs => hmin s hs⟩
    · refine ⟨1, zero_lt_one, fun s hs => absurd ⟨s, hs⟩ hempty⟩
  let D0 : ℝ := affDiam (fun i : Fin (j + 1) => _root_.stdSimplex.vertex i)
  have hq_lt : (j : ℝ) / ((j : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hlim : Tendsto (fun N : ℕ => ((j : ℝ) / ((j : ℝ) + 1)) ^ N * D0) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq_lt).mul_const D0
  rcases (Metric.tendsto_atTop.mp hlim) η0 hη0_pos with ⟨N, hN⟩
  have hN_lt : ((j : ℝ) / ((j : ℝ) + 1)) ^ N * D0 < η0 := by
    have h1 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (affDiam_nonneg _))] at h1
    exact h1
  obtain ⟨hX', hcyc', b, hbX, hbeq⟩ := sd_iter_homologous N a ha hcyc
  refine ⟨(sd j)^[N] a, hX', hcyc', ?_, b, hbX, hbeq⟩
  intro σ hσ t1 t2
  have hiter_lin : ∀ m : ℕ, (sd j)^[m] a = ∑ s ∈ a.support, (a s) • (sd j)^[m] (Finsupp.single s 1) := by
    intro m
    induction m with
    | zero =>
      conv_lhs => rw [← Finsupp.sum_single a, Finsupp.sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp [Finsupp.smul_single]
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul, ← Function.iterate_succ_apply' (sd j) m]
  rw [hiter_lin N] at hσ
  have hex_s : ∃ s ∈ a.support, σ ∈ ((sd j)^[N] (Finsupp.single s 1)).support := by
    by_contra hall
    have h0 : (∑ s ∈ a.support, (a s) • (sd j)^[N] (Finsupp.single s 1)) σ = 0 := by
      rw [Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun s hs => ?_
      have hnot : σ ∉ ((sd j)^[N] (Finsupp.single s 1)).support := fun h => hall ⟨s, hs, h⟩
      rw [Finsupp.smul_apply, Finsupp.notMem_support_iff.mp hnot, smul_zero]
    exact (Finsupp.mem_support_iff.mp hσ) h0
  rcases hex_s with ⟨s, hs, hσs⟩
  obtain ⟨v, rfl, hv_diam⟩ := sd_iter_single_support s N σ hσs
  refine hηs_bd s (affSimp v t1) (affSimp v t2) ?_
  have h1 : dist (affSimp v t1) (affSimp v t2) ≤ ((j : ℝ) / ((j : ℝ) + 1)) ^ N * D0 :=
    (affSimp_dist_le v t1 t2).trans hv_diam
  have h2 := hη0_le s hs
  linarith

-- Part 4: Vertex-snapping prism homotopy for r-small cycles

private noncomputable def prismMap (k : ℕ) (p : Fin (k + 1)) :
    C(BarySimplex (k + 1), BarySimplex k × ℝ) :=
  ⟨fun t => (_root_.stdSimplex.map p.predAbove t,
      ∑ m : Fin (k + 2), if p.val < m.val then t.val m else 0), by
    refine (_root_.stdSimplex.continuous_map p.predAbove).prodMk
      (continuous_finsetSum _ fun m _ => ?_)
    by_cases h : p.val < m.val
    · simp only [h, ↓reduceIte]
      exact (continuous_apply m).comp continuous_subtype_val
    · simp only [h, ↓reduceIte]
      exact continuous_const⟩

private noncomputable def snapAffSimp {n M k : ℕ} (pts : Fin M → HSpace n)
    (snap : HSpace n → Fin M) (s : Simplex k (HSpace n)) : Simplex k (HSpace n) :=
  ⟨fun u => ∑ i : Fin (k + 1), u.val i • pts (snap (s (_root_.stdSimplex.vertex i))),
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).smul continuous_const⟩

private noncomputable def snapHomotopy {n M k : ℕ} (pts : Fin M → HSpace n)
    (snap : HSpace n → Fin M) (s : Simplex k (HSpace n)) :
    C(BarySimplex k × ℝ, HSpace n) :=
  ⟨fun q => (1 - q.2) • s q.1 + q.2 • snapAffSimp pts snap s q.1,
    ((continuous_const.sub continuous_snd).smul (s.continuous.comp continuous_fst)).add
      (continuous_snd.smul ((snapAffSimp pts snap s).continuous.comp continuous_fst))⟩

private noncomputable def prismOp {n M : ℕ} (pts : Fin M → HSpace n)
    (snap : HSpace n → Fin M) (k : ℕ) :
    Chain k (HSpace n) →ₗ[ℚ] Chain (k + 1) (HSpace n) :=
  Finsupp.linearCombination ℚ fun s =>
    ∑ p : Fin (k + 1),
      ((-1 : ℚ) ^ p.val) • Finsupp.single ((snapHomotopy pts snap s).comp (prismMap k p)) 1

private noncomputable def snapAffChain {n M : ℕ} (pts : Fin M → HSpace n)
    (snap : HSpace n → Fin M) (k : ℕ) :
    Chain k (HSpace n) →ₗ[ℚ] Chain k (HSpace n) :=
  Finsupp.lmapDomain ℚ ℚ (snapAffSimp pts snap)

private lemma snapHomotopy_face {n M k : ℕ} (pts : Fin M → HSpace n)
    (snap : HSpace n → Fin M) (s : Simplex (k + 1) (HSpace n)) (q : Fin (k + 2))
    (u : BarySimplex k) (τ : ℝ) :
    snapHomotopy pts snap (simplexFace s q) (u, τ) =
      snapHomotopy pts snap s (_root_.stdSimplex.map q.succAbove u, τ) := by
  simp only [snapHomotopy, ContinuousMap.coe_mk, simplexFace, ContinuousMap.comp_apply]
  congr 2
  simp only [snapAffSimp, ContinuousMap.coe_mk]
  rw [Fin.sum_univ_succAbove _ q]
  simp [stdSimplex_map_succAbove_self, stdSimplex_map_succAbove_hit]

private lemma sum_stdSimplex_map {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1)) (t : BarySimplex a)
    (P : Fin (b + 1) → Prop) [DecidablePred P] :
    (∑ m : Fin (b + 1), if P m then (_root_.stdSimplex.map f t).val m else 0) =
      ∑ i : Fin (a + 1), if P (f i) then t.val i else 0 := by
  have h1 : ∀ m : Fin (b + 1),
      (if P m then (_root_.stdSimplex.map f t).val m else 0) =
        ∑ i : Fin (a + 1), if P m ∧ f i = m then t.val i else 0 := by
    intro m
    by_cases hm : P m
    · simp only [hm, true_and, ↓reduceIte, stdSimplex_map_val, Finset.sum_filter]
    · simp [hm]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : P (f i)
  · simp only [hi, ↓reduceIte]
    rw [Finset.sum_eq_single (f i)]
    · simp [hi]
    · intro m _ hne; simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ (f i)) hm
  · simp only [hi, ↓reduceIte]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hfm : f i = m
    · subst hfm; simp [hi]
    · simp [hfm]

private lemma prismMap_face_zero {k : ℕ} (t : BarySimplex k) :
    prismMap k 0 (_root_.stdSimplex.map (0 : Fin (k + 2)).succAbove t) = (t, 1) := by
  apply Prod.ext
  · simp only [prismMap, ContinuousMap.coe_mk, _root_.stdSimplex.map_comp_apply]
    have hid : ((0 : Fin (k + 1)).predAbove ∘ (0 : Fin (k + 2)).succAbove) = id := by
      funext i; apply Fin.ext
      simp only [Function.comp_apply, id_eq, predAbove_val_cases, succAbove_val_cases, Fin.val_zero,
        Nat.not_lt_zero, ↓reduceIte]
      split_ifs <;> omega
    rw [hid, _root_.stdSimplex.map_id_apply]
  · simp only [prismMap, ContinuousMap.coe_mk, sum_stdSimplex_map]
    have hall : ∀ i : Fin (k + 1), (0 : Fin (k + 1)).val < ((0 : Fin (k + 2)).succAbove i).val := by
      intro i; rw [succAbove_val_cases]; simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte]; omega
    simp only [hall, ↓reduceIte, t.property.2]

private lemma prismMap_face_last {k : ℕ} (t : BarySimplex k) :
    prismMap k (Fin.last k) (_root_.stdSimplex.map (Fin.last (k + 1)).succAbove t) = (t, 0) := by
  apply Prod.ext
  · simp only [prismMap, ContinuousMap.coe_mk, _root_.stdSimplex.map_comp_apply]
    have hid : ((Fin.last k).predAbove ∘ (Fin.last (k + 1)).succAbove) = id := by
      funext i; apply Fin.ext
      simp only [Function.comp_apply, id_eq, predAbove_val_cases, succAbove_val_cases, Fin.val_last]
      split_ifs <;> omega
    rw [hid, _root_.stdSimplex.map_id_apply]
  · simp only [prismMap, ContinuousMap.coe_mk, sum_stdSimplex_map]
    refine Finset.sum_eq_zero fun i _ => if_neg ?_
    rw [succAbove_val_cases]
    simp only [Fin.val_last]
    split_ifs <;> omega

private lemma prismMap_face_diag {k : ℕ} (p : Fin k) (t : BarySimplex k) :
    prismMap k p.castSucc (_root_.stdSimplex.map p.succ.castSucc.succAbove t) =
      prismMap k p.succ (_root_.stdSimplex.map p.succ.castSucc.succAbove t) := by
  apply Prod.ext
  · simp only [prismMap, ContinuousMap.coe_mk, _root_.stdSimplex.map_comp_apply]
    congr 1
    funext i; apply Fin.ext
    simp only [Function.comp_apply, predAbove_val_cases, succAbove_val_cases, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  · simp only [prismMap, ContinuousMap.coe_mk, sum_stdSimplex_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hiff : p.castSucc.val < (p.succ.castSucc.succAbove i).val ↔
        p.succ.val < (p.succ.castSucc.succAbove i).val := by
      rw [succAbove_val_cases]
      simp only [Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
    simp only [hiff]

private lemma prismMap_face_lt {k : ℕ} (p : Fin (k + 1)) (q : Fin (k + 2)) (hq : q.val ≤ p.val)
    (t : BarySimplex (k + 1)) :
    prismMap (k + 1) p.succ (_root_.stdSimplex.map q.castSucc.succAbove t) =
      (_root_.stdSimplex.map q.succAbove (prismMap k p t).1, (prismMap k p t).2) := by
  apply Prod.ext
  · simp only [prismMap, ContinuousMap.coe_mk, _root_.stdSimplex.map_comp_apply]
    congr 1
    funext i; apply Fin.ext
    simp only [Function.comp_apply, predAbove_val_cases, succAbove_val_cases, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  · simp only [prismMap, ContinuousMap.coe_mk, sum_stdSimplex_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hiff : p.succ.val < (q.castSucc.succAbove i).val ↔ p.val < i.val := by
      rw [succAbove_val_cases]
      simp only [Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
    simp only [hiff]

private lemma prismMap_face_gt {k : ℕ} (p : Fin (k + 1)) (q : Fin (k + 2)) (hq : p.val < q.val)
    (t : BarySimplex (k + 1)) :
    prismMap (k + 1) p.castSucc (_root_.stdSimplex.map q.succ.succAbove t) =
      (_root_.stdSimplex.map q.succAbove (prismMap k p t).1, (prismMap k p t).2) := by
  apply Prod.ext
  · simp only [prismMap, ContinuousMap.coe_mk, _root_.stdSimplex.map_comp_apply]
    congr 1
    funext i; apply Fin.ext
    simp only [Function.comp_apply, predAbove_val_cases, succAbove_val_cases, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega
  · simp only [prismMap, ContinuousMap.coe_mk, sum_stdSimplex_map]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hiff : p.castSucc.val < (q.succ.succAbove i).val ↔ p.val < i.val := by
      rw [succAbove_val_cases]
      simp only [Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
    simp only [hiff]

private lemma boundary_prismOp_zero {n M : ℕ} (pts : Fin M → HSpace n)
    (snap : HSpace n → Fin M) (a : Chain 0 (HSpace n)) :
    boundary 0 (prismOp pts snap 0 a) = snapAffChain pts snap 0 a - a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]; abel
  | single s q =>
    rw [single_eq_smul_one, map_smul, map_smul, map_smul, ← smul_sub]
    congr 1
    simp only [prismOp, boundary, snapAffChain, Finsupp.linearCombination_single, one_smul,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul, Finsupp.linearCombination_single]
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one]
    have h0 : simplexFace ((snapHomotopy pts snap s).comp (prismMap 0 0)) 0 = snapAffSimp pts snap s := by
      apply ContinuousMap.ext; intro t
      simp only [simplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      rw [prismMap_face_zero t]
      simp [snapHomotopy]
    have h1 : simplexFace ((snapHomotopy pts snap s).comp (prismMap 0 0)) 1 = s := by
      apply ContinuousMap.ext; intro t
      simp only [simplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      have hl : (0 : Fin 1) = Fin.last 0 := rfl
      have h1l : (1 : Fin 2) = Fin.last 1 := rfl
      rw [hl, h1l, prismMap_face_last t]
      simp [snapHomotopy]
    rw [h0, h1, sub_eq_add_neg, ← Finsupp.single_neg]

private lemma boundary_prismOp_succ_single {n M k : ℕ} (pts : Fin M → HSpace n)
    (snap : HSpace n → Fin M) (s : Simplex (k + 1) (HSpace n)) :
    boundary (k + 1) (prismOp pts snap (k + 1) (Finsupp.single s 1)) +
      prismOp pts snap k (boundary k (Finsupp.single s 1)) =
      snapAffChain pts snap (k + 1) (Finsupp.single s 1) - Finsupp.single s 1 := by
  let term : Fin (k + 2) → Fin (k + 3) → Chain (k + 1) (HSpace n) :=
    fun p r => ((-1 : ℚ) ^ (p.val + r.val)) •
      Finsupp.single (simplexFace ((snapHomotopy pts snap s).comp (prismMap (k + 1) p)) r) 1
  have hL : boundary (k + 1) (prismOp pts snap (k + 1) (Finsupp.single s 1)) =
      ∑ p : Fin (k + 2), ∑ r : Fin (k + 3), term p r := by
    simp only [prismOp, boundary, Finsupp.linearCombination_single, one_smul, map_sum, map_smul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [term]
    rw [single_eq_smul_one, pow_add, mul_smul]
  let D : Finset (Fin (k + 2) × Fin (k + 3)) :=
    Finset.univ.filter fun pr => pr.2.val = pr.1.val ∨ pr.2.val = pr.1.val + 1
  let O_lt : Finset (Fin (k + 2) × Fin (k + 3)) :=
    Finset.univ.filter fun pr => pr.2.val < pr.1.val
  let O_gt : Finset (Fin (k + 2) × Fin (k + 3)) :=
    Finset.univ.filter fun pr => pr.1.val + 1 < pr.2.val
  have hdisj1 : Disjoint D O_lt := Finset.disjoint_filter.mpr fun pr _ h1 h2 => by omega
  have hdisj2 : Disjoint (D ∪ O_lt) O_gt := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr fun pr _ h1 h2 => by omega,
           Finset.disjoint_filter.mpr fun pr _ h1 h2 => by omega⟩
  have hunion : (D ∪ O_lt) ∪ O_gt = Finset.univ := by
    ext pr
    simp only [D, O_lt, O_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hsplit : ∑ p : Fin (k + 2), ∑ r : Fin (k + 3), term p r =
      (∑ pr ∈ D, term pr.1 pr.2) +
      ((∑ pr ∈ O_lt, term pr.1 pr.2) + (∑ pr ∈ O_gt, term pr.1 pr.2)) := by
    rw [← Fintype.sum_prod_type', ← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1, add_assoc]
  have hD_sum : ∑ pr ∈ D, term pr.1 pr.2 =
      Finsupp.single (snapAffSimp pts snap s) 1 - Finsupp.single s 1 := by
    let D0 : Finset (Fin (k + 2) × Fin (k + 3)) := Finset.univ.filter fun pr => pr.2.val = pr.1.val
    let D1 : Finset (Fin (k + 2) × Fin (k + 3)) := Finset.univ.filter fun pr => pr.2.val = pr.1.val + 1
    have hD_eq : D = D0 ∪ D1 := by ext pr; simp [D, D0, D1]
    have hD_disj : Disjoint D0 D1 := Finset.disjoint_filter.mpr fun pr _ h1 h2 => by omega
    rw [hD_eq, Finset.sum_union hD_disj]
    have hD0 : ∑ pr ∈ D0, term pr.1 pr.2 = ∑ p : Fin (k + 2), term p p.castSucc := by
      refine Finset.sum_bij (fun pr _ => pr.1) (fun _ _ => Finset.mem_univ _)
        (fun pr1 h1 pr2 h2 heq => by
          have e1 := (Finset.mem_filter.mp h1).2
          have e2 := (Finset.mem_filter.mp h2).2
          exact Prod.ext heq (Fin.ext (by omega)))
        (fun p _ => ⟨(p, p.castSucc), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
        (fun pr h => by
          have e1 := (Finset.mem_filter.mp h).2
          have hpr : pr.2 = pr.1.castSucc := Fin.ext e1
          rw [hpr])
    have hD1 : ∑ pr ∈ D1, term pr.1 pr.2 = ∑ p : Fin (k + 2), term p p.succ := by
      refine Finset.sum_bij (fun pr _ => pr.1) (fun _ _ => Finset.mem_univ _)
        (fun pr1 h1 pr2 h2 heq => by
          have e1 := (Finset.mem_filter.mp h1).2
          have e2 := (Finset.mem_filter.mp h2).2
          exact Prod.ext heq (Fin.ext (by omega)))
        (fun p _ => ⟨(p, p.succ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
        (fun pr h => by
          have e1 := (Finset.mem_filter.mp h).2
          have hpr : pr.2 = pr.1.succ := Fin.ext e1
          rw [hpr])
    rw [hD0, hD1]
    rw [Fin.sum_univ_succ (f := fun p : Fin (k + 2) => term p p.castSucc)]
    rw [Fin.sum_univ_castSucc (f := fun p : Fin (k + 2) => term p p.succ)]
    have hcancel : ∀ p : Fin (k + 1), term p.succ p.succ.castSucc + term p.castSucc p.castSucc.succ = 0 := by
      intro p
      have hface : simplexFace ((snapHomotopy pts snap s).comp (prismMap (k + 1) p.castSucc)) p.castSucc.succ =
          simplexFace ((snapHomotopy pts snap s).comp (prismMap (k + 1) p.succ)) p.succ.castSucc := by
        ext t
        simp only [simplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
        have heq_idx : p.castSucc.succ = p.succ.castSucc := Fin.ext (by simp)
        rw [heq_idx, prismMap_face_diag p t]
      simp only [term, hface, Fin.val_succ, Fin.val_castSucc]
      have hs1 : (-1 : ℚ) ^ (p.val + 1 + (p.val + 1)) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      have hs2 : (-1 : ℚ) ^ (p.val + (p.val + 1)) = -1 := by
        rw [show p.val + (p.val + 1) = 2 * p.val + 1 by omega, pow_succ, pow_mul]; norm_num
      rw [hs1, hs2, one_smul, neg_one_smul, add_neg_cancel]
    have hsum_cancel : (∑ p : Fin (k + 1), term p.succ p.succ.castSucc) +
        (∑ p : Fin (k + 1), term p.castSucc p.castSucc.succ) = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun p _ => hcancel p
    have ht0 : term 0 (0 : Fin (k + 2)).castSucc = Finsupp.single (snapAffSimp pts snap s) 1 := by
      have hface : simplexFace ((snapHomotopy pts snap s).comp (prismMap (k + 1) 0)) (0 : Fin (k + 2)).castSucc =
          snapAffSimp pts snap s := by
        ext t
        simp only [simplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
        have h0c : (0 : Fin (k + 2)).castSucc = (0 : Fin (k + 3)) := rfl
        rw [h0c, prismMap_face_zero t]
        simp [snapHomotopy]
      simp only [term, hface, Fin.val_zero, Fin.val_castSucc, add_zero, pow_zero, one_smul]
    have htlast : term (Fin.last (k + 1)) (Fin.last (k + 1)).succ = -Finsupp.single s 1 := by
      have hface : simplexFace ((snapHomotopy pts snap s).comp (prismMap (k + 1) (Fin.last (k + 1))))
          (Fin.last (k + 1)).succ = s := by
        ext t
        simp only [simplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
        have hfl : (Fin.last (k + 1)).succ = Fin.last (k + 2) := Fin.ext (by simp)
        rw [hfl, prismMap_face_last t]
        simp [snapHomotopy]
      simp only [term, hface, Fin.val_last, Fin.val_succ]
      have hs : (-1 : ℚ) ^ (k + 1 + (k + 1 + 1)) = -1 := by
        rw [show k + 1 + (k + 1 + 1) = 2 * (k + 1) + 1 by omega, pow_succ, pow_mul]; norm_num
      rw [hs, neg_one_smul]
    have hrearr : (term 0 (0 : Fin (k + 2)).castSucc + ∑ p : Fin (k + 1), term p.succ p.succ.castSucc) +
        ((∑ p : Fin (k + 1), term p.castSucc p.castSucc.succ) + term (Fin.last (k + 1)) (Fin.last (k + 1)).succ) =
        term 0 (0 : Fin (k + 2)).castSucc + term (Fin.last (k + 1)) (Fin.last (k + 1)).succ +
        ((∑ p : Fin (k + 1), term p.succ p.succ.castSucc) +
         (∑ p : Fin (k + 1), term p.castSucc p.castSucc.succ)) := by abel
    rw [hrearr, ht0, htlast, hsum_cancel, add_zero, sub_eq_add_neg]
  have hO_sum : (∑ pr ∈ O_lt, term pr.1 pr.2) + (∑ pr ∈ O_gt, term pr.1 pr.2) =
      - prismOp pts snap k (boundary k (Finsupp.single s 1)) := by
    let bterm : Fin (k + 2) → Fin (k + 1) → Chain (k + 1) (HSpace n) :=
      fun q p => ((-1 : ℚ) ^ (q.val + p.val)) •
        Finsupp.single ((snapHomotopy pts snap (simplexFace s q)).comp (prismMap k p)) 1
    have hR : prismOp pts snap k (boundary k (Finsupp.single s 1)) =
        ∑ q : Fin (k + 2), ∑ p : Fin (k + 1), bterm q p := by
      simp only [boundary, prismOp, Finsupp.linearCombination_single, one_smul, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [bterm, pow_add, mul_smul]
    let B_le : Finset (Fin (k + 2) × Fin (k + 1)) :=
      Finset.univ.filter fun qp => qp.1.val ≤ qp.2.val
    let B_gt : Finset (Fin (k + 2) × Fin (k + 1)) :=
      Finset.univ.filter fun qp => qp.2.val < qp.1.val
    have hB_disj : Disjoint B_le B_gt := Finset.disjoint_filter.mpr fun qp _ h1 h2 => by omega
    have hB_union : B_le ∪ B_gt = Finset.univ := by
      ext qp; simp only [B_le, B_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    have hR_split : - prismOp pts snap k (boundary k (Finsupp.single s 1)) =
        (- ∑ qp ∈ B_le, bterm qp.1 qp.2) + (- ∑ qp ∈ B_gt, bterm qp.1 qp.2) := by
      rw [hR, ← Fintype.sum_prod_type', ← hB_union, Finset.sum_union hB_disj, neg_add]
    rw [hR_split]
    congr 1
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun pr h =>
        (⟨pr.2.val, by have := (Finset.mem_filter.mp h).2; omega⟩,
         pr.1.pred (by have := (Finset.mem_filter.mp h).2; intro h0; rw [h0] at this; exact Nat.not_lt_zero _ this)))
        ?_ ?_ ?_ ?_
      · intro pr h
        have hlt := (Finset.mem_filter.mp h).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [Fin.val_pred]
        omega
      · intro pr1 h1 pr2 h2 heq
        have hr : pr1.2 = pr2.2 := Fin.ext (congr_arg (fun x => x.1.val) heq)
        have hp : pr1.1 = pr2.1 := by
          have hpred := congr_arg Prod.snd heq
          have hsucc := congr_arg Fin.succ hpred
          simpa [Fin.succ_pred] using hsucc
        exact Prod.ext hp hr
      · intro qp hqp
        have hle := (Finset.mem_filter.mp hqp).2
        refine ⟨(qp.2.succ, qp.1.castSucc), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩, ?_⟩
        ext <;> simp
      · intro pr h
        have hlt := (Finset.mem_filter.mp h).2
        let q : Fin (k + 2) := ⟨pr.2.val, by omega⟩
        let p : Fin (k + 1) := pr.1.pred (by intro h0; rw [h0] at hlt; exact Nat.not_lt_zero _ hlt)
        have hp_eq : pr.1 = p.succ := (Fin.succ_pred pr.1 _).symm
        have hr_eq : pr.2 = q.castSucc := Fin.ext rfl
        have hqp : q.val ≤ p.val := by simp only [q, p, Fin.val_pred]; omega
        have hface : simplexFace ((snapHomotopy pts snap s).comp (prismMap (k + 1) pr.1)) pr.2 =
            (snapHomotopy pts snap (simplexFace s q)).comp (prismMap k p) := by
          apply ContinuousMap.ext; intro t
          simp only [simplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hp_eq, hr_eq]
          rw [prismMap_face_lt p q hqp t]
          exact (snapHomotopy_face pts snap s q (prismMap k p t).1 (prismMap k p t).2).symm
        have hterm_eq : term pr.1 pr.2 = ((-1 : ℚ) ^ (p.val + 1 + q.val)) •
            Finsupp.single ((snapHomotopy pts snap (simplexFace s q)).comp (prismMap k p)) 1 := by
          dsimp only [term]
          rw [hface, hp_eq, hr_eq]
          simp only [Fin.val_succ, Fin.val_castSucc]
        rw [hterm_eq, show p.val + 1 + q.val = (q.val + p.val) + 1 by omega, pow_succ, mul_neg_one, neg_smul]
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun pr h =>
        (pr.2.pred (by have := (Finset.mem_filter.mp h).2; intro h0; rw [h0] at this; exact Nat.not_lt_zero _ this),
         ⟨pr.1.val, by have := (Finset.mem_filter.mp h).2; omega⟩))
        ?_ ?_ ?_ ?_
      · intro pr h
        have hgt := (Finset.mem_filter.mp h).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [Fin.val_pred]
        omega
      · intro pr1 h1 pr2 h2 heq
        have hp : pr1.1 = pr2.1 := Fin.ext (congr_arg (fun x => x.2.val) heq)
        have hr : pr1.2 = pr2.2 := by
          have hpred := congr_arg Prod.fst heq
          have hsucc := congr_arg Fin.succ hpred
          simpa [Fin.succ_pred] using hsucc
        exact Prod.ext hp hr
      · intro qp hqp
        have hgt := (Finset.mem_filter.mp hqp).2
        refine ⟨(qp.2.castSucc, qp.1.succ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩, ?_⟩
        ext <;> simp
      · intro pr h
        have hgt := (Finset.mem_filter.mp h).2
        let q : Fin (k + 2) := pr.2.pred (by intro h0; rw [h0] at hgt; exact Nat.not_lt_zero _ hgt)
        let p : Fin (k + 1) := ⟨pr.1.val, by omega⟩
        have hp_eq : pr.1 = p.castSucc := Fin.ext rfl
        have hr_eq : pr.2 = q.succ := (Fin.succ_pred pr.2 _).symm
        have hqp : p.val < q.val := by simp only [q, p, Fin.val_pred]; omega
        have hface : simplexFace ((snapHomotopy pts snap s).comp (prismMap (k + 1) pr.1)) pr.2 =
            (snapHomotopy pts snap (simplexFace s q)).comp (prismMap k p) := by
          apply ContinuousMap.ext; intro t
          simp only [simplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk, hp_eq, hr_eq]
          rw [prismMap_face_gt p q hqp t]
          exact (snapHomotopy_face pts snap s q (prismMap k p t).1 (prismMap k p t).2).symm
        have hterm_eq : term pr.1 pr.2 = ((-1 : ℚ) ^ (p.val + (q.val + 1))) •
            Finsupp.single ((snapHomotopy pts snap (simplexFace s q)).comp (prismMap k p)) 1 := by
          dsimp only [term]
          rw [hface, hp_eq, hr_eq]
          simp only [Fin.val_succ, Fin.val_castSucc]
        rw [hterm_eq, show p.val + (q.val + 1) = (q.val + p.val) + 1 by omega, pow_succ, mul_neg_one, neg_smul]
  rw [hL, hsplit, hD_sum, hO_sum]
  simp only [snapAffChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  abel

private lemma boundary_prismOp_succ {n M k : ℕ} (pts : Fin M → HSpace n)
    (snap : HSpace n → Fin M) (a : Chain (k + 1) (HSpace n)) :
    boundary (k + 1) (prismOp pts snap (k + 1) a) + prismOp pts snap k (boundary k a) =
      snapAffChain pts snap (k + 1) a - a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add]
    calc (boundary (k + 1) (prismOp pts snap (k + 1) x) + boundary (k + 1) (prismOp pts snap (k + 1) y)) +
          (prismOp pts snap k (boundary k x) + prismOp pts snap k (boundary k y))
        = (boundary (k + 1) (prismOp pts snap (k + 1) x) + prismOp pts snap k (boundary k x)) +
          (boundary (k + 1) (prismOp pts snap (k + 1) y) + prismOp pts snap k (boundary k y)) := by abel
      _ = (snapAffChain pts snap (k + 1) x - x) + (snapAffChain pts snap (k + 1) y - y) := by rw [hx, hy]
      _ = (snapAffChain pts snap (k + 1) x + snapAffChain pts snap (k + 1) y) - (x + y) := by abel
  | single s q =>
    rw [single_eq_smul_one, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add, ← smul_sub]
    congr 1
    exact boundary_prismOp_succ_single pts snap s

private lemma chainIn_prismOp_of_small {n M k : ℕ} {X O : Set (HSpace n)}
    {r : ℝ} (hball : ∀ x ∈ X, ball x (2 * r) ⊆ O)
    (pts : Fin M → HSpace n) (snap : HSpace n → Fin M)
    (hsnap : ∀ x ∈ X, dist x (pts (snap x)) < r)
    {a : Chain k (HSpace n)} (haX : ChainIn X a)
    (hsmall : ∀ s ∈ a.support, ∀ t1 t2 : BarySimplex k, dist (s t1) (s t2) < r) :
    ChainIn O (prismOp pts snap k a) := by
  have hsum_eq : prismOp pts snap k a =
      ∑ s ∈ a.support, (a s) • prismOp pts snap k (Finsupp.single s 1) := by
    conv_lhs => rw [← Finsupp.sum_single a, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [single_eq_smul_one, map_smul]
  rw [hsum_eq]
  refine chainIn_sum a.support _ fun s hs => chainIn_smul (a s) ?_
  simp only [prismOp, Finsupp.linearCombination_single, one_smul]
  refine chainIn_sum Finset.univ _ fun p _ => chainIn_smul _ ?_
  intro σ hσ t
  have heq : σ = (snapHomotopy pts snap s).comp (prismMap k p) := by
    by_contra hne
    exact hσ (Finsupp.single_eq_of_ne hne)
  rw [heq]
  let v0 : HSpace n := s (_root_.stdSimplex.vertex 0)
  have hv0X : v0 ∈ X := haX s (Finsupp.mem_support_iff.mp hs) (_root_.stdSimplex.vertex 0)
  refine hball v0 hv0X ?_
  let u : BarySimplex k := (prismMap k p t).1
  let τ : ℝ := (prismMap k p t).2
  have hτ0 : 0 ≤ τ := by
    change 0 ≤ ∑ m : Fin (k + 2), if p.val < m.val then t.val m else 0
    refine Finset.sum_nonneg fun m _ => ?_
    by_cases h : p.val < m.val
    · simp only [h, ↓reduceIte]; exact t.property.1 m
    · simp only [h, ↓reduceIte]; exact le_rfl
  have hτ1 : τ ≤ 1 := by
    change (∑ m : Fin (k + 2), if p.val < m.val then t.val m else 0) ≤ 1
    calc (∑ m : Fin (k + 2), if p.val < m.val then t.val m else 0)
        ≤ ∑ m : Fin (k + 2), t.val m := by
          refine Finset.sum_le_sum fun m _ => ?_
          by_cases h : p.val < m.val
          · simp only [h, ↓reduceIte]; exact le_rfl
          · simp only [h, ↓reduceIte]; exact t.property.1 m
      _ = 1 := t.property.2
  have hs_lt : dist (s u) v0 < 2 * r := by
    have h1 := hsmall s hs u (_root_.stdSimplex.vertex 0)
    have hr_pos : 0 < r := lt_of_le_of_lt dist_nonneg h1
    linarith
  have haff_lt : dist (snapAffSimp pts snap s u) v0 < 2 * r := by
    have hdiff : snapAffSimp pts snap s u - v0 =
        ∑ i : Fin (k + 1), u.val i • (pts (snap (s (_root_.stdSimplex.vertex i))) - v0) := by
      simp only [snapAffSimp, ContinuousMap.coe_mk, smul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_smul, u.property.2, one_smul]
    rw [dist_eq_norm, hdiff]
    have hterm : ∀ i : Fin (k + 1),
        ‖pts (snap (s (_root_.stdSimplex.vertex i))) - v0‖ < 2 * r := by
      intro i
      rw [← dist_eq_norm]
      have h1 := hsnap (s (_root_.stdSimplex.vertex i))
        (haX s (Finsupp.mem_support_iff.mp hs) (_root_.stdSimplex.vertex i))
      have h2 := hsmall s hs (_root_.stdSimplex.vertex i) (_root_.stdSimplex.vertex 0)
      have htri := dist_triangle (pts (snap (s (_root_.stdSimplex.vertex i))))
        (s (_root_.stdSimplex.vertex i)) v0
      have hcomm : dist (pts (snap (s (_root_.stdSimplex.vertex i)))) (s (_root_.stdSimplex.vertex i)) =
          dist (s (_root_.stdSimplex.vertex i)) (pts (snap (s (_root_.stdSimplex.vertex i)))) :=
        dist_comm _ _
      linarith
    have hmax_ex : ∃ B0 < 2 * r, ∀ i : Fin (k + 1),
        ‖pts (snap (s (_root_.stdSimplex.vertex i))) - v0‖ ≤ B0 := by
      obtain ⟨i0, _, hmax⟩ := Finset.exists_max_image Finset.univ
        (fun i : Fin (k + 1) => ‖pts (snap (s (_root_.stdSimplex.vertex i))) - v0‖)
        Finset.univ_nonempty
      exact ⟨‖pts (snap (s (_root_.stdSimplex.vertex i0))) - v0‖, hterm i0, fun i => hmax i (Finset.mem_univ i)⟩
    rcases hmax_ex with ⟨B0, hB0_lt, hB0⟩
    calc ‖∑ i : Fin (k + 1), u.val i • (pts (snap (s (_root_.stdSimplex.vertex i))) - v0)‖
        ≤ ∑ i : Fin (k + 1), ‖u.val i • (pts (snap (s (_root_.stdSimplex.vertex i))) - v0)‖ :=
          norm_sum_le _ _
      _ = ∑ i : Fin (k + 1), u.val i * ‖pts (snap (s (_root_.stdSimplex.vertex i))) - v0‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_smul, Real.norm_of_nonneg (u.property.1 i)]
      _ ≤ ∑ i : Fin (k + 1), u.val i * B0 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hB0 i) (u.property.1 i)
      _ = B0 := by rw [← Finset.sum_mul, u.property.2, one_mul]
      _ < 2 * r := hB0_lt
  rw [Metric.mem_ball]
  have hconv := (convex_ball v0 (2 * r)) (Metric.mem_ball.mpr hs_lt) (Metric.mem_ball.mpr haff_lt)
    (sub_nonneg.mpr hτ1) hτ0 (by ring : (1 - τ) + τ = 1)
  exact Metric.mem_ball.mp hconv

-- Part 5: Finite-dimensional rational homology descent to H3


theorem finite_image {n : ℕ} {X O : Set (HSpace n)}
    (hXcomp : IsCompact X) (hXne : X.Nonempty)
    (R : C(HSpace n, HSpace n)) (hRmaps : MapsTo R O X) (hRfix : EqOn R id X)
    (hThick : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ X, ball x (2 * r) ⊆ O) (j : ℕ) :
    let B := Submodule.span ℚ {c : Chain j (HSpace n) | ∃ b, ChainIn X b ∧ boundary j b = c}
    let Z := Submodule.span ℚ {a : Chain j (HSpace n) | ChainIn X a ∧ IsCycle a}
    FiniteDimensional ℚ (Z.map B.mkQ) := by
  rcases hThick with ⟨r, hr, hball⟩
  have hcov : X ⊆ ⋃ x : X, ball x.1 r := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self hr⟩
  obtain ⟨F, hF⟩ := hXcomp.elim_finite_subcover (fun x : X => ball x.1 r) (fun _ => isOpen_ball) hcov
  have hFne : F.Nonempty := by
    rcases hXne with ⟨x, hx⟩
    rcases Set.mem_iUnion₂.mp (hF hx) with ⟨a, ha, _⟩
    exact ⟨a, ha⟩
  let M : ℕ := Fintype.card F
  have hMpos : 0 < M := Fintype.card_pos_iff.mpr hFne.coe_sort
  let eF : Fin M ≃ F := (Fintype.equivFin F).symm
  let pts : Fin M → HSpace n := fun i => (eF i).val.val
  have hnet : ∀ x ∈ X, ∃ i : Fin M, dist x (pts i) < r := by
    intro x hx
    rcases Set.mem_iUnion₂.mp (hF hx) with ⟨a, haF, hxa⟩
    refine ⟨eF.symm ⟨a, haF⟩, ?_⟩
    simpa [pts, Metric.mem_ball] using hxa
  let snap : HSpace n → Fin M := fun x =>
    if hx : x ∈ X then Classical.choose (hnet x hx) else ⟨0, hMpos⟩
  have hsnap : ∀ x ∈ X, dist x (pts (snap x)) < r := fun x hx => by
    simp only [snap, hx, ↓reduceDIte]
    exact Classical.choose_spec (hnet x hx)
  let D : (Fin (j + 1) → Fin M) → Simplex j (HSpace n) := fun σ =>
    R.comp ⟨fun u => ∑ i : Fin (j + 1), u.val i • pts (σ i),
      continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_subtype_val).smul continuous_const⟩
  let W : Submodule ℚ (Chain j (HSpace n)) :=
    Submodule.span ℚ (Set.range fun σ : Fin (j + 1) → Fin M => Finsupp.single (D σ) (1 : ℚ))
  have hW_fin : FiniteDimensional ℚ W :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  let B : Submodule ℚ (Chain j (HSpace n)) :=
    Submodule.span ℚ {c : Chain j (HSpace n) | ∃ b, ChainIn X b ∧ boundary j b = c}
  let Z : Submodule ℚ (Chain j (HSpace n)) :=
    Submodule.span ℚ {a : Chain j (HSpace n) | ChainIn X a ∧ IsCycle a}
  have hZ_le : Z.map B.mkQ ≤ W.map B.mkQ := by
    rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro a ⟨haX, hcyc⟩
    obtain ⟨a', ha'X, hcyc', hsmall, b1, hb1X, hb1eq⟩ := exists_small_homologous_cycle hr a haX hcyc
    let w : Chain j (HSpace n) := pushChain R (snapAffChain pts snap j a')
    have hw_mem : w ∈ W := by
      have hsum_eq : w = ∑ s ∈ a'.support, (a' s) •
          Finsupp.single (D (fun i => snap (s (_root_.stdSimplex.vertex i)))) (1 : ℚ) := by
        simp only [w]
        conv_lhs => rw [← Finsupp.sum_single a', Finsupp.sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [single_eq_smul_one, map_smul, map_smul]
        congr 1
        simp only [pushChain, snapAffChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
        rfl
      rw [hsum_eq]
      exact W.sum_mem fun s _ => W.smul_mem _ (Submodule.subset_span ⟨_, rfl⟩)
    let b2 : Chain (j + 1) (HSpace n) := pushChain R (prismOp pts snap j a')
    have hb2X : ChainIn X b2 :=
      chainIn_pushChain R hRmaps (chainIn_prismOp_of_small hball pts snap hsnap ha'X hsmall)
    have hb2eq : boundary j b2 = w - a' := by
      simp only [b2, w]
      rw [boundary_pushChain]
      have hRfix' : EqOn (⇑R) (⇑(ContinuousMap.id (HSpace n))) X := hRfix
      have hRa' : pushChain R a' = a' := by
        rw [pushChain_congr_on_chainIn hRfix' ha'X, pushChain_id]
      cases j with
      | zero =>
        rw [boundary_prismOp_zero, map_sub, hRa']
      | succ k =>
        have hpr := boundary_prismOp_succ pts snap a'
        have hbd0 : boundary k a' = 0 := hcyc'
        rw [hbd0, map_zero, add_zero] at hpr
        rw [hpr, map_sub, hRa']
    have hdiff_B : a - w ∈ B := by
      have hneg : boundary j (-(b1 + b2)) = a - w := by
        rw [map_neg, map_add, hb1eq, hb2eq]
        abel
      exact Submodule.subset_span ⟨-(b1 + b2), chainIn_neg (chainIn_add hb1X hb2X), hneg⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, Submodule.mem_map]
    refine ⟨w, hw_mem, ?_⟩
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    have : w - a = -(a - w) := by abel
    rw [this]
    exact B.neg_mem hdiff_B
  let H := Z.map B.mkQ
  have hWmap_fin : FiniteDimensional ℚ (W.map B.mkQ) := Module.Finite.map W B.mkQ
  let _ : FiniteDimensional ℚ (W.map B.mkQ) := hWmap_fin
  have hH_fin : FiniteDimensional ℚ H := Submodule.finiteDimensional_of_le hZ_le
  exact hH_fin

end HodgeFiniteBettiH3Aux

noncomputable section
namespace TeamLoci
open OMA.S_wp_hodge_conjecture TeamProjective MvPolynomial Set Metric
open scoped Classical BigOperators Topology
variable {n p d : ℕ}

abbrev Vec (n : ℕ) := Fin (n+1) → ℂ
abbrev Slot (n p : ℕ) := Fin (p+1) × Fin (n+1)
abbrev Rows (n p : ℕ) := Slot n p → ℂ
abbrev Form (n p d : ℕ) := homogeneousSubmodule (Slot n p) ℂ d
abbrev Coordinates (n p d : ℕ) := Fin (Module.finrank ℂ (Form n p d)) → ℂ
abbrev UnitForm (n p d : ℕ) := ↥(sphere (0 : Coordinates n p d) 1)

def basis (n p d : ℕ) :
    Module.Basis (Fin (Module.finrank ℂ (Form n p d))) ℂ (Form n p d) :=
  let : Module.Finite ℂ (Form n p d) := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
  Module.finBasis ℂ (Form n p d)

def pol (a : UnitForm n p d) : MvPolynomial (Slot n p) ℂ :=
  ((basis n p d).equivFun.symm a.val).val

lemma hom (a : UnitForm n p d) : (pol a).IsHomogeneous d :=
  ((basis n p d).equivFun.symm a.val).property

lemma sphere_ne {E : Type} [NormedAddCommGroup E] (a : ↥(sphere (0 : E) 1)) :
    a.val ≠ 0 := by
  have ha : ‖a.val‖ = 1 := by simp
  intro h
  rw [h,norm_zero] at ha
  exact zero_ne_one ha

lemma pol_ne (a : UnitForm n p d) : pol a ≠ 0 := by
  intro h
  apply sphere_ne a
  apply (basis n p d).equivFun.symm.injective
  rw [map_zero]
  exact Subtype.ext h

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

def incident (z : Vec n) (L : Rows n p) : Prop :=
  ∀ j, ∑ i, L (j,i) * z i = 0

lemma incident_smul {z : Vec n} {L : Rows n p} (h : incident z L) (c : ℂ) :
    incident z (c • L) := by
  intro j
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,h j,mul_zero]

lemma has_form {Y : Set (HSpace n)} (hy : SmallSupport n p Y) :
    ∃ d, ∃ a : UnitForm n p d, ∀ z : Vec n, z ≠ 0 → projPt z ∈ Y →
      ∀ L : Rows n p, incident z L → eval L (pol a) = 0 := by
  obtain ⟨P,hP,h⟩ := SupportCertificate.avoid n p Y hy
  obtain ⟨d,hd,hne⟩ : ∃ i ∈ Finset.range (P.totalDegree+1), homogeneousComponent i P ≠ 0 := by
    by_contra! hh
    exact hP ((sum_homogeneousComponent P).symm.trans (Finset.sum_eq_zero hh))
  let b : Form n p d := ⟨homogeneousComponent d P,homogeneousComponent_mem d P⟩
  let v := (basis n p d).equivFun b
  have hv : v ≠ 0 := fun e => hne (congrArg Subtype.val
    ((basis n p d).equivFun.map_eq_zero_iff.mp e))
  let k : ℂ := (‖v‖ : ℂ)⁻¹
  have ha : k • v ∈ sphere (0 : Coordinates n p d) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul]
    simp [k,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  let a : UnitForm n p d := ⟨k • v,ha⟩
  refine ⟨d,a,?_⟩
  intro z hz hyz L hL
  have e : pol a = k • homogeneousComponent d P := by
    change ((basis n p d).equivFun.symm (k • (basis n p d).equivFun b)).val = _
    rw [map_smul,LinearEquiv.symm_apply_apply]
    rfl
  rw [e,smul_eval,component_zero P L _ d hd,mul_zero]
  intro t
  by_contra ht
  obtain ⟨j,hj⟩ := h _ ht z hz hyz
  exact hj (incident_smul hL t j)

def row (l : Vec n) : MvPolynomial (Fin (n+1)) ℂ :=
  ∑ i, C (l i) * X i

lemma row_hom (l : Vec n) : (row l).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _

lemma row_eval (l z : Vec n) : eval z (row l) = ∑ i, l i * z i := by
  simp [row]

def skew (r : Fin (n+1)) (L : Rows n p) (a : Slot n p) : MvPolynomial (Fin (n+1)) ℂ :=
  C (L a) * X r - C (if a.2 = r then 1 else 0) * row (fun i => L (a.1,i))

lemma skew_hom (r : Fin (n+1)) (L : Rows n p) (a : Slot n p) :
    (skew r L a).IsHomogeneous 1 :=
  (isHomogeneous_C_mul_X _ _).sub ((row_hom _).C_mul _)

lemma skew_incident (r : Fin (n+1)) (L : Rows n p) (z : Vec n) :
    incident z (fun a => eval z (skew r L a)) := by
  intro j
  simp only [skew,map_sub,map_mul,eval_C,eval_X,row_eval,sub_mul,Finset.sum_sub_distrib]
  have he : ∀ i, L (j,i) * z r * z i = L (j,i) * z i * z r := fun i => by ring
  simp_rw [he]
  rw [← Finset.sum_mul]
  simp [ite_mul]

lemma skew_at {L : Rows n p} {z : Vec n} (h : incident z L) (r : Fin (n+1)) :
    (fun a => eval z (skew r L a)) = z r • L := by
  funext a
  simp only [skew,map_sub,map_mul,eval_C,eval_X,row_eval,h a.1,mul_zero,sub_zero,Pi.smul_apply,smul_eq_mul]
  exact mul_comm _ _

def test (a : UnitForm n p d) (r : Fin (n+1)) (L : Rows n p) :
    MvPolynomial (Fin (n+1)) ℂ := eval₂ C (skew r L) (pol a)

lemma test_hom (a : UnitForm n p d) (r : Fin (n+1)) (L : Rows n p) :
    (test a r L).IsHomogeneous d := by
  simpa only [test,one_mul] using
    (hom a).eval₂ C (skew r L) (fun c => isHomogeneous_C _ c) (skew_hom r L)

lemma test_eval (a : UnitForm n p d) (r : Fin (n+1)) (L : Rows n p) (z : Vec n) :
    eval z (test a r L) = eval (fun b => eval z (skew r L b)) (pol a) := by
  rw [test,eval_eval₂]
  have hc : (eval z).comp (C : ℂ →+* MvPolynomial (Fin (n+1)) ℂ) = RingHom.id ℂ := by
    ext c
    simp
  rw [hc,eval₂_id]

lemma detects (a : UnitForm n p d) {z : Vec n} (hz : z ≠ 0) :
    (∀ r L, eval z (test a r L) = 0) ↔ ∀ L, incident z L → eval L (pol a) = 0 := by
  constructor
  · intro h L hL
    obtain ⟨r,hr⟩ := Function.ne_iff.mp hz
    have he := h r L
    rw [test_eval,skew_at hL,scale_eval (hom a)] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hr)
  intro h r L
  rw [test_eval]
  exact h _ (skew_incident r L z)

end TeamLoci
end

noncomputable section
namespace TeamLoci
open OMA.S_wp_hodge_conjecture TeamProjective MvPolynomial Set Metric Filter
open scoped Classical BigOperators Topology
variable {n p d : ℕ} {T : Set (HSpace n)}

abbrev UnitVec (n : ℕ) := ↥(sphere (0 : Vec n) 1)
abbrev ParamPair (n p d : ℕ) := Vec n × UnitForm n p d

def sectionSet (l : Vec n) : Set (HSpace n) :=
  {x | ∃ z : Vec n, z ≠ 0 ∧ projPt z = x ∧ ∑ i, l i * z i = 0}

def fits (T : Set (HSpace n)) (u : ParamPair n p d) (z : UnitVec n) : Prop :=
  projPt z.val ∈ T ∧ (∑ i, u.1 i * z.val i = 0) ∧
    ∀ r L, eval z.val (test u.2 r L) = 0

def fiber (T : Set (HSpace n)) (u : ParamPair n p d) : Set (HSpace n) :=
  {x | ∃ z : UnitVec n, fits T u z ∧ projPt z.val = x}

lemma fiber_sub (T : Set (HSpace n)) (u : ParamPair n p d) :
    fiber T u ⊆ T ∩ sectionSet u.1 := by
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨hz.1,z.val,sphere_ne z,rfl,hz.2.1⟩

lemma transfer_incident {z w : Vec n} {L : Rows n p}
    (hw : w ≠ 0) (e : projPt w = projPt z) (h : incident z L) : incident w L :=
  fun j => SupportCertificate.transfer hw e (fun i => L (j,i)) (h j)

lemma in_fiber {u : ParamPair n p d} {z : Vec n}
    (hz : z ≠ 0) (ht : projPt z ∈ T) (hl : ∑ i, u.1 i * z i = 0)
    (ha : ∀ r L, eval z (test u.2 r L) = 0) : projPt z ∈ fiber T u := by
  let c : ℂ := (‖z‖ : ℂ)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
  have hm : c • z ∈ sphere (0 : Vec n) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul]
    simp [c,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have he := projPt_smul hc z
  refine ⟨⟨c • z,hm⟩,⟨he.symm ▸ ht,SupportCertificate.transfer (sphere_ne ⟨_,hm⟩) he _ hl,?_⟩,he⟩
  intro r L
  change eval (c • z) (test u.2 r L) = 0
  rw [scale_eval (test_hom _ _ _),ha,mul_zero]

lemma fiber_alg (ht : ProjAlg n T) (u : ParamPair n p d) : ProjAlg n (fiber T u) := by
  obtain ⟨S,hs,hm⟩ := ht
  refine ⟨S ∪ insert (row u.1) {q | ∃ r L, test u.2 r L = q},?_,?_⟩
  · rintro q (h | h)
    · exact hs q h
    rcases h with e | ⟨r,L,rfl⟩
    · exact e.symm ▸ ⟨1,row_hom u.1⟩
    exact ⟨d,test_hom _ _ _⟩
  intro x
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨w,hw,he,hS⟩ := (hm _).mp hz.1
    refine ⟨w,hw,he,?_⟩
    rintro q (h | h)
    · exact hS q h
    rcases h with e | ⟨r,L,rfl⟩
    · rw [e,row_eval]
      exact SupportCertificate.transfer hw he _ hz.2.1
    have hh := (detects u.2 (sphere_ne z)).mp hz.2.2
    exact (detects u.2 hw).mpr (fun A hA =>
      hh A (transfer_incident (sphere_ne z) he.symm hA)) r L
  rintro ⟨z,hz,rfl,h⟩
  refine in_fiber hz ((hm _).mpr ⟨z,hz,rfl,fun q hq => h q (.inl hq)⟩) ?_ ?_
  · rw [← row_eval]
    exact h _ (.inr (mem_insert _ _))
  exact fun r L => h _ (.inr (mem_insert_of_mem _ ⟨r,L,rfl⟩))

lemma fiber_small (ht : ProjAlg n T) (u : ParamPair n p d) :
    SmallSupport n p (fiber T u) := by
  obtain ⟨L,hL⟩ : ∃ L, eval L (pol u.2) ≠ 0 := by
    by_contra! h
    exact pol_ne u.2 (MvPolynomial.funext fun L => by rw [h,map_zero])
  refine ⟨fiber_alg ht u,fun j i => L (j,i),?_⟩
  rintro z _ ⟨w,hw,he⟩
  by_contra! h
  exact hL ((detects u.2 (sphere_ne w)).mp hw.2.2 L (transfer_incident (sphere_ne w) he h))

lemma fiber_covers {l : Vec n} {Y : Set (HSpace n)}
    (hy : SmallSupport n p Y) (hi : Y ⊆ T ∩ sectionSet l) :
    ∃ d, ∃ a : UnitForm n p d, Y ⊆ fiber T (l,a) := by
  obtain ⟨d,a,ha⟩ := has_form hy
  refine ⟨d,a,?_⟩
  intro x hx
  obtain ⟨ht,z,hz,rfl,hl⟩ := hi hx
  exact in_fiber hz ht hl ((detects a hz).mpr (ha z hz hx))

lemma continuous_pol_eval {I : Type} (q : MvPolynomial I ℂ) :
    Continuous (fun z : I → ℂ => eval z q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact continuous_const
  | add q w hq hw => simp only [map_add]; exact hq.add hw
  | mul_X q i hq => simp only [map_mul,eval_X]; exact hq.mul (continuous_apply i)

lemma pol_eval_cont {A : Type} [TopologicalSpace A] {a : A → UnitForm n p d}
    {z : A → Rows n p} (ha : Continuous a) (hz : Continuous z) :
    Continuous (fun x => eval (z x) (pol (a x))) := by
  simp only [pol,Module.Basis.equivFun_symm_apply,Submodule.coe_sum,
    Submodule.coe_smul,map_sum,smul_eval]
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp (continuous_subtype_val.comp ha)).mul
    ((continuous_pol_eval _).comp hz)

lemma point_cont : Continuous (fun z : UnitVec n => projPt z.val) :=
  (continuousOn_projPt.mono (show sphere (0 : Vec n) 1 ⊆ {z | z ≠ 0} from
    fun _ hz => sphere_ne ⟨_,hz⟩)).domRestrict

lemma fits_closed (ht : ProjAlg n T) :
    IsClosed {v : ParamPair n p d × UnitVec n | fits T v.1 v.2} := by
  unfold fits
  rw [ofPred_and,ofPred_and]
  refine ((isCompact_of_projAlg ht).isClosed.preimage (point_cont.comp continuous_snd)).inter
    ((isClosed_eq ?_ continuous_const).inter ?_)
  · apply continuous_finsetSum
    intro i _
    exact ((continuous_apply i).comp (continuous_fst.comp continuous_fst)).mul
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
  rw [ofPred_forall]
  apply isClosed_iInter
  intro r
  rw [ofPred_forall]
  apply isClosed_iInter
  intro L
  simp only [test_eval]
  apply isClosed_eq _ continuous_const
  apply pol_eval_cont (continuous_snd.comp continuous_fst)
  apply continuous_pi
  intro b
  exact (continuous_mvPoly_eval _).comp (continuous_subtype_val.comp continuous_snd)

lemma fiber_upper (ht : ProjAlg n T) (u : ParamPair n p d)
    {U : Set (HSpace n)} (ho : IsOpen U) (hs : fiber T u ⊆ U) :
    ∀ᶠ v in 𝓝 u, fiber T v ⊆ U := by
  let K := {v : ParamPair n p d × UnitVec n | fits T v.1 v.2 ∧ projPt v.2.val ∉ U}
  have hK : IsClosed K := (fits_closed ht).inter
    (ho.isClosed_compl.preimage (point_cont.comp continuous_snd))
  have hn : u ∈ (Prod.fst '' K)ᶜ := by
    rintro ⟨⟨v,z⟩,⟨hv,hz⟩,rfl⟩
    exact hz (hs ⟨z,hv,rfl⟩)
  have hclosed : IsClosed (Prod.fst '' K) := isClosedMap_fst_of_compactSpace K hK
  filter_upwards [hclosed.isOpen_compl.mem_nhds hn] with v hv
  rintro _ ⟨z,hz,rfl⟩
  by_contra h
  exact hv ⟨(v,z),⟨hz,h⟩,rfl⟩

end TeamLoci
end

noncomputable section
namespace TeamLoci
open OMA.S_wp_hodge_conjecture TeamProjective Set Metric Filter Submodule
open OMA.PairHodge HodgePair.Rel
open scoped Classical BigOperators Topology
variable {n p d : ℕ} {T Y : Set (HSpace n)}

abbrev Chains (n p : ℕ) := Chain (2*p) (HSpace n)
def B (p : ℕ) (T : Set (HSpace n)) := span ℚ
  {c : Chains n p | ∃ b, ChainIn T b ∧ boundary (2*p) b = c}
def G (p : ℕ) (T : Set (HSpace n)) (l : Vec n) := span ℚ
  {c : Chains n p | ∃ Y ⊆ T ∩ sectionSet l, SmallSupport n p Y ∧ ChainIn Y c ∧ IsCycle c}
def Z (p : ℕ) (T : Set (HSpace n)) := span ℚ
  {c : Chains n p | ChainIn T c ∧ IsCycle c}
abbrev Ambient (p : ℕ) (T : Set (HSpace n)) := Chains n p ⧸ B p T
abbrev Classes (p : ℕ) (T : Set (HSpace n)) := (Z p T).map (B p T).mkQ

def carried (x : Ambient p T) (Y : Set (HSpace n)) : Prop :=
  ∃ c : Chains n p, ChainIn Y c ∧ IsCycle c ∧ (B p T).mkQ c = x

lemma carried_mono {x : Ambient p T} {A D : Set (HSpace n)} (h : A ⊆ D)
    (hx : carried x A) : carried x D := by
  obtain ⟨c,hi,hz,he⟩ := hx
  exact ⟨c,fun s hs u => h (hi s hs u),hz,he⟩

lemma finite_classes (hT : ProjAlg n T) (hne : T.Nonempty) (p : ℕ) :
    FiniteDimensional ℚ (Classes p T) := by
  obtain ⟨U,f,ho,hsub,hfix,hf⟩ := projector_retracts hT
  have hk := isCompact_of_projAlg hT
  obtain ⟨ε,hε,hu⟩ := hk.exists_thickening_subset_open ho hsub
  apply HodgeFiniteBettiH3Aux.finite_image hk hne f (fun x hx => hf x hx)
    (fun _ hx => hfix _ hx) _ (2*p)
  refine ⟨ε/2,half_pos hε,?_⟩
  intro x hx y hy
  rw [two_mul,add_halves] at hy
  exact hu (mem_thickening_iff.mpr ⟨x,hx,hy⟩)

lemma countable_classes (hT : ProjAlg n T) (hne : T.Nonempty) (p : ℕ) :
    Countable (Classes p T) := by
  let : FiniteDimensional ℚ (Classes p T) := finite_classes hT hne p
  exact Function.Injective.countable (Module.finBasis ℚ (Classes p T)).equivFun.injective

lemma transfer_near (hT : ProjAlg n T) (hY : ProjAlg n Y) (hyx : Y ⊆ T) (p : ℕ) :
    ∃ V, IsOpen V ∧ Y ⊆ V ∧ ∀ x : Ambient p T, carried x (T ∩ V) → carried x Y := by
  obtain ⟨U,f,ho,hsub,hfix,hf⟩ := projector_retracts hT
  obtain ⟨W,g,hw,hyw,hgy,hg⟩ := projector_retracts hY
  obtain ⟨ε,hε,hu⟩ := (isCompact_of_projAlg hT).exists_thickening_subset_open ho hsub
  let V := W ∩ {x | dist x (g x) < ε}
  have hv : IsOpen V :=
    hw.inter (isOpen_lt (continuous_id.dist g.continuous) continuous_const)
  have hyV : Y ⊆ V := fun y h => ⟨hyw h,by simp [hgy y h,hε]⟩
  have hs : ∀ x ∈ V, ∀ t ∈ Icc (0:ℝ) 1, (1-t) • x + t • g x ∈ U := by
    intro x hx t ht
    have h1 : x ∈ ball (g x) ε := hx.2
    have h2 : g x ∈ ball (g x) ε := mem_ball_self hε
    exact hu (mem_thickening_iff.mpr ⟨g x,hyx (hg _ hx.1),
      convex_ball _ _ h1 h2 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)⟩)
  refine ⟨V,hv,hyV,?_⟩
  rintro _ ⟨c,hc,hz,rfl⟩
  have hcV : ChainIn V c := fun s h t => (hc s h t).2
  have hcT : ChainIn T c := fun s h t => (hc s h t).1
  have hgY : ChainIn Y (pushChain g c) :=
    chainIn_pushChain (fun x (hx : x ∈ V) => hg x hx.1) hcV
  have hgT : ChainIn T (pushChain g c) := fun s h t => hyx (hgY s h t)
  refine ⟨pushChain g c,hgY,push_cycle g hz,?_⟩
  symm
  rw [mkQ_apply,mkQ_apply,Submodule.Quotient.eq]
  refine subset_span ⟨pushChain f (sweep g (2*p) c),chainIn_pushChain hf (sweep_inside hs hcV),?_⟩
  rw [boundary_pushChain,boundary_sweep g hz,map_sub,push_fixed hfix hcT,push_fixed hfix hgT]

def locus (x : Ambient p T) (d : ℕ) : Set (Vec n) :=
  {l | ∃ a : UnitForm n p d, carried x (fiber T (l,a))}

lemma incidence_closed (hT : ProjAlg n T) (x : Ambient p T) (d : ℕ) :
    IsClosed {u : ParamPair n p d | carried x (fiber T u)} := by
  rw [isClosed_iff_frequently]
  intro u hu
  obtain ⟨V,hV,hs,hh⟩ := transfer_near hT (fiber_alg hT u)
    (fun _ h => (fiber_sub T u h).1) p
  obtain ⟨v,hv,hi⟩ := (hu.and_eventually (fiber_upper hT u hV hs)).exists
  exact hh x (carried_mono (fun y hy => ⟨(fiber_sub T v hy).1,hi hy⟩) hv)

lemma locus_closed (hT : ProjAlg n T) (x : Ambient p T) (d : ℕ) :
    IsClosed (locus x d) := by
  have e : locus x d = Prod.fst '' {u : ParamPair n p d | carried x (fiber T u)} := by
    ext l
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨(l,a),ha,rfl⟩
    rintro ⟨⟨l,a⟩,ha,rfl⟩
    exact ⟨a,ha⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ (incidence_closed hT x d)

lemma generators (hT : ProjAlg n T) (p : ℕ) (l : Vec n) :
    (B p T).mkQ '' {c : Chains n p | ∃ Y ⊆ T ∩ sectionSet l,
      SmallSupport n p Y ∧ ChainIn Y c ∧ IsCycle c} =
    {x | x ∈ Classes p T ∧ ∃ d, l ∈ locus x d} := by
  ext x
  constructor
  · rintro ⟨c,⟨Y,hY,hy,hc,hz⟩,rfl⟩
    obtain ⟨d,a,h⟩ := fiber_covers hy hY
    have ht : ChainIn T c := fun s hs t => (hY (hc s hs t)).1
    exact ⟨mem_map_of_mem (subset_span ⟨ht,hz⟩),d,a,
      carried_mono h ⟨c,hc,hz,rfl⟩⟩
  rintro ⟨_,d,a,c,hc,hz,rfl⟩
  exact ⟨c,⟨_,fiber_sub T (l,a),fiber_small hT (l,a),hc,hz⟩,rfl⟩

theorem closed_loci (hT : ProjAlg n T) (hne : T.Nonempty) (p : ℕ) :
    ∃ (a : ℕ → Chains n p) (S : ℕ → Set (Vec n)), (∀ i, IsClosed (S i)) ∧
      ∀ l, (G p T l).map (B p T).mkQ =
        span ℚ {x | ∃ i, l ∈ S i ∧ (B p T).mkQ (a i) = x} := by
  let : Countable (Classes p T) := countable_classes hT hne p
  obtain ⟨e,he⟩ := exists_surjective_nat (Classes p T × ℕ)
  choose a ha using fun i => (B p T).mkQ_surjective (e i).1.val
  refine ⟨a,fun i => locus (e i).1.val (e i).2,fun _ => locus_closed hT _ _,?_⟩
  intro l
  unfold G
  rw [map_span,generators hT]
  congr 1
  ext x
  constructor
  · rintro ⟨hx,d,hd⟩
    obtain ⟨i,hi⟩ := he (⟨x,hx⟩,d)
    refine ⟨i,?_,?_⟩
    · dsimp only
      rw [hi]
      exact hd
    rw [ha,hi]
  rintro ⟨i,hi,rfl⟩
  rw [ha]
  exact ⟨(e i).1.property,_,hi⟩

end TeamLoci
end

noncomputable section
namespace TeamLoci
open OMA.S_wp_hodge_conjecture TeamProjective Set Metric Filter Submodule MvPolynomial
open OMA.PairHodge HodgePair.Rel
open scoped Classical BigOperators Topology
variable {n p d : ℕ} {T : Set (HSpace n)}

lemma singleton_small {z : Vec n} (hz : z ≠ 0) : SmallSupport n 0 {projPt z} := by
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hz
  change z r ≠ 0 at hr
  let eqn (i : Fin (n+1)) : MvPolynomial (Fin (n+1)) ℂ :=
    C (z r) * X i - C (z i) * X r
  constructor
  · refine ⟨Set.range eqn,?_,?_⟩
    · rintro _ ⟨i,rfl⟩
      exact ⟨1,(isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)⟩
    intro x
    constructor
    · rintro (rfl : x = projPt z)
      refine ⟨z,hz,rfl,?_⟩
      rintro _ ⟨i,rfl⟩
      simp [eqn,mul_comm]
    rintro ⟨w,hw,rfl,he⟩
    have e : w = (w r / z r) • z := by
      funext i
      have h := he _ ⟨i,rfl⟩
      simp only [eqn,map_sub,map_mul,eval_C,eval_X,sub_eq_zero] at h
      rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hr]
      rw [mul_comm,h,mul_comm]
    have hn : w r / z r ≠ 0 := fun h => hw (by rw [e,h,zero_smul])
    rw [mem_singleton_iff,e,projPt_smul hn]
  refine ⟨fun _ i => if i = r then 1 else 0,?_⟩
  intro w _ he
  refine ⟨0,?_⟩
  intro h
  have hh := SupportCertificate.transfer hz (show projPt z = projPt w from
    (mem_singleton_iff.mp he).symm) (fun i => if i = r then 1 else 0) h
  exact hr (by simpa [ite_mul] using hh)

def point (x : HSpace n) : Chains n 0 :=
  Finsupp.single (ContinuousMap.const (BarySimplex 0) x) 1

lemma point_in {x : HSpace n} (hx : x ∈ T) : ChainIn T (point x) :=
  chainIn_single _ _ (fun _ => hx)

lemma point_equal (ht : ProjAlg n T) (hc : IsPreconnected T) {x y : HSpace n}
    (hx : x ∈ T) (hy : y ∈ T) :
    (B 0 T).mkQ (point x) = (B 0 T).mkQ (point y) := by
  obtain ⟨U,f,ho,hs,hf,hm⟩ := projector_retracts ht
  refine hc.induction₂ (fun a b => (B 0 T).mkQ (point a) = (B 0 T).mkQ (point b)) ?_
    (fun _ _ _ _ _ _ h k => h.trans k) (fun _ _ _ _ h => h.symm) hx hy
  intro a ha
  obtain ⟨ε,hε,hU⟩ := isOpen_iff.mp ho a (hs ha)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hε),self_mem_nhdsWithin] with b hb hbt
  let g := ContinuousMap.const (HSpace n) b
  have hseg : ∀ u ∈ ({a} : Set (HSpace n)), ∀ t ∈ Icc (0:ℝ) 1,
      (1-t) • u + t • g u ∈ U := by
    rintro u (rfl : u = a) t ht'
    exact hU (convex_ball _ _ (mem_ball_self hε) hb
      (sub_nonneg.mpr ht'.2) ht'.1 (sub_add_cancel _ _))
  have hi : ChainIn U (sweep g 0 (point a)) :=
    sweep_inside hseg (point_in (mem_singleton a))
  rw [mkQ_apply,mkQ_apply,Submodule.Quotient.eq]
  refine subset_span ⟨pushChain f (sweep g 0 (point a)),chainIn_pushChain hm hi,?_⟩
  have hz : IsCycle (point a) := trivial
  have he : pushChain g (point a) = point b := by
    unfold point
    rw [pushChain_single]
    rfl
  rw [boundary_pushChain,boundary_sweep g hz,he,map_sub,push_fixed hf (point_in ha),
    push_fixed hf (point_in hbt)]

lemma point_controls (ht : ProjAlg n T) (hc : IsPreconnected T) {x : HSpace n}
    (hx : x ∈ T) {c : Chains n 0} (hi : ChainIn T c) :
    (B 0 T).mkQ c ∈ span ℚ {(B 0 T).mkQ (point x)} := by
  rw [← atom_decomp c,map_sum]
  apply Submodule.sum_mem
  intro s hs
  let v : BarySimplex 0 := _root_.stdSimplex.vertex 0
  have he : s = ContinuousMap.const _ (s v) := by
    apply ContinuousMap.ext
    intro t
    suffices e : t = v by rw [e]; rfl
    apply Subtype.ext
    funext i
    change Fin 1 at i
    change BarySimplex 0 at t
    rw [Subsingleton.elim i 0]
    have hh (s : ↥(_root_.stdSimplex ℝ (Fin 1))) : s.val 0 = 1 := by
      have h := _root_.stdSimplex.sum_eq_one s
      rw [Fin.sum_univ_one] at h
      exact h
    exact (hh t).trans (hh v).symm
  have hm := hi s (Finsupp.mem_support_iff.mp hs) v
  have he' : Finsupp.single s (1 : ℚ) = point (s v) := congrArg
    (fun q : Simplex 0 (HSpace n) => Finsupp.single q (1 : ℚ)) he
  rw [map_smul,he',point_equal ht hc hm hx]
  exact Submodule.smul_mem _ _ (mem_span_singleton_self _)

lemma zero_generators (ht : ProjAlg n T) (hc : IsPreconnected T) {x : HSpace n}
    (hx : x ∈ T) (l : Vec n) :
    (G 0 T l).map (B 0 T).mkQ = span ℚ {v | (T ∩ sectionSet l).Nonempty ∧
      (B 0 T).mkQ (point x) = v} := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    apply span_le.mpr
    rintro c ⟨Y,hs,_,hi,_⟩
    rw [SetLike.mem_coe,Submodule.mem_comap]
    by_cases hn : (T ∩ sectionSet l).Nonempty
    · refine span_mono (s := {(B 0 T).mkQ (point x)}) ?_ (point_controls ht hc hx (fun s h t => (hs (hi s h t)).1))
      rintro v (rfl : v = _)
      exact ⟨hn,rfl⟩
    have he : c = 0 := by
      ext s
      by_contra h
      exact hn ⟨_,hs (hi s h (_root_.stdSimplex.vertex 0))⟩
    rw [he,map_zero]
    exact zero_mem _
  apply span_le.mpr
  rintro v ⟨⟨y,hy,z,hz,rfl,hl⟩,rfl⟩
  rw [point_equal ht hc hx hy]
  exact mem_map_of_mem (subset_span ⟨{projPt z},singleton_subset_iff.mpr
    ⟨hy,z,hz,rfl,hl⟩,singleton_small hz,point_in (mem_singleton _),trivial⟩)

end TeamLoci
end

-- Projective elimination. The homogeneous ideal and determinant argument adapt
-- @vavo's wp-hodge-conjecture.R3.H1, Apache-2.0, to polynomial families.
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

private lemma full_degree (D : Ideal (P I))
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

lemma analytic_eval (p : P J) : AnalyticOnNhd ℂ (fun u => eval u p) univ := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact analyticOnNhd_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X]
    exact hp.mul ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : J => ℂ) i).analyticOnNhd _)

end Elim

variable {I J : Type} [Fintype I] [Fintype J]

theorem projective_image (E : Set (MvPolynomial (J ⊕ I) ℂ)) :
    ∃ D : Finset (MvPolynomial J ℂ), ∀ u : J → ℂ,
      (∃ a : ↥(sphere (0 : I → ℂ) 1), ∀ q ∈ E, ∀ t : ℂ, eval (Sum.elim u (t • a.val)) q = 0) ↔
        ∀ p ∈ D, eval u p = 0 := by
  let S := {p : MvPolynomial J ℂ | ∀ u, Elim.hit E u → eval u p = 0}
  obtain ⟨D,hD⟩ := Elim.finite_equations S
  refine ⟨D,?_⟩
  intro u
  rw [← hD]
  change Elim.hit E u ↔ _
  refine ⟨fun h p hp => hp u h,?_⟩
  intro hs
  by_contra h
  obtain ⟨p,hp,hm⟩ := Elim.certificate E u ((Elim.miss E u).mp h)
  apply hp
  apply hs
  intro v hv
  by_contra hne
  exact (Elim.miss E v).mpr (hm v hne) hv

theorem projective_image_analytic (E : Set (MvPolynomial (J ⊕ I) ℂ)) :
    ∃ f : ℕ → (J → ℂ) → ℂ, (∀ j, AnalyticOnNhd ℂ (f j) univ) ∧ ∀ u : J → ℂ,
      (∃ a : ↥(sphere (0 : I → ℂ) 1), ∀ q ∈ E, ∀ t : ℂ, eval (Sum.elim u (t • a.val)) q = 0) ↔
        ∀ j, f j u = 0 := by
  obtain ⟨D,hD⟩ := projective_image E
  let F := insert (0 : MvPolynomial J ℂ) D
  let : Nonempty F := ⟨⟨0,Finset.mem_insert_self _ _⟩⟩
  obtain ⟨e,he⟩ := exists_surjective_nat F
  refine ⟨fun j u => eval u (e j).val,fun _ => Elim.analytic_eval _,?_⟩
  intro u
  rw [hD]
  constructor
  · intro h j
    rcases Finset.mem_insert.mp (e j).property with h0 | hm
    · simp only [h0,map_zero]
    exact h _ hm
  intro h p hp
  obtain ⟨j,hj⟩ := he ⟨p,Finset.mem_insert_of_mem hp⟩
  have ht : eval u (e j).val = 0 := h j
  rw [hj] at ht
  exact ht

end TeamLoci
end

noncomputable section
namespace TeamLoci
open OMA.S_wp_hodge_conjecture TeamProjective Set Metric Submodule MvPolynomial
open scoped Classical BigOperators Topology
variable {n p d : ℕ} {T : Set (HSpace n)}

abbrev VPol (n : ℕ) := MvPolynomial (Fin (n+1)) ℂ
abbrev MixPol (n : ℕ) := MvPolynomial (Fin (n+1) ⊕ Fin (n+1)) ℂ
def pairing (n : ℕ) : MixPol n := ∑ i : Fin (n+1), X (Sum.inl i) * X (Sum.inr i)

lemma pairing_eval (l z : Vec n) (t : ℂ) :
    eval (Sum.elim l (t • z)) (pairing n) = t * ∑ i, l i * z i := by
  simp only [pairing,map_sum,map_mul,eval_X,Sum.elim_inl,Sum.elim_inr,Pi.smul_apply,
    smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma meeting (ht : ProjAlg n T) :
    ∃ f : ℕ → Vec n → ℂ, (∀ j, AnalyticOnNhd ℂ (f j) univ) ∧
    ∀ l, (T ∩ sectionSet l).Nonempty ↔ ∀ j, f j l = 0 := by
  obtain ⟨S,hs,hm⟩ := ht
  let D : Set (MixPol n) := insert (pairing n) (rename Sum.inr '' S)
  obtain ⟨f,hf,h⟩ := projective_image_analytic D
  refine ⟨f,hf,?_⟩
  intro l
  rw [← h]
  constructor
  · rintro ⟨x,hx,z,hz,he,hl⟩
    obtain ⟨w,hw,hwe,hS⟩ := (hm x).mp hx
    have hlw := SupportCertificate.transfer hw (hwe.trans he.symm) l hl
    let c : ℂ := (‖w‖ : ℂ)⁻¹
    have hu : c • w ∈ sphere (0 : Vec n) 1 := by
      rw [mem_sphere,dist_zero_right,norm_smul]
      simp [c,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    refine ⟨⟨_,hu⟩,?_⟩
    intro q hq t
    change eval (Sum.elim l (t • c • w)) q = 0
    rw [smul_smul]
    rcases hq with hq | ⟨b,hb,rfl⟩
    · rw [hq,pairing_eval,hlw,mul_zero]
    obtain ⟨k,hk⟩ := hs _ hb
    rw [eval_rename]
    change eval ((t*c) • w) b = 0
    rw [scale_eval hk,hS b hb,mul_zero]
  rintro ⟨a,ha⟩
  have eq (q) (hq : q ∈ D) : eval (Sum.elim l a.val) q = 0 := by
    simpa only [one_smul] using ha q hq 1
  have hz : projPt a.val ∈ T := by
    refine (hm _).mpr ⟨_,sphere_ne a,rfl,?_⟩
    intro q hq
    have hb := eq _ (mem_insert_of_mem _ ⟨q,hq,rfl⟩)
    rw [eval_rename] at hb
    exact hb
  refine ⟨_,hz,a.val,sphere_ne a,rfl,?_⟩
  have hb := ha _ (mem_insert (pairing n) _) 1
  rw [pairing_eval,one_mul] at hb
  exact hb

def HasLoci (p : ℕ) (T : Set (HSpace n)) : Prop :=
  ∃ (a : ℕ → Chains n p) (f : ℕ → ℕ → Vec n → ℂ),
    (∀ i j, AnalyticOnNhd ℂ (f i j) univ) ∧
    ∀ l, (G p T l).map (B p T).mkQ =
      span ℚ {x | ∃ i, (∀ j, f i j l = 0) ∧ (B p T).mkQ (a i) = x}

theorem degree_zero (ht : ProjAlg n T) (hc : IsConnected T) : HasLoci 0 T := by
  obtain ⟨f,hf,he⟩ := meeting ht
  obtain ⟨x,hx⟩ := hc.nonempty
  refine ⟨fun _ => point x,fun _ => f,fun _ => hf,?_⟩
  intro l
  rw [zero_generators ht hc.isPreconnected hx,he]
  simp

lemma full_at_zero (ht : ProjAlg n T) : T ∩ sectionSet 0 = T := by
  apply inter_eq_left.mpr
  rintro x hx
  obtain ⟨_,_,h⟩ := ht
  obtain ⟨z,hz,he,_⟩ := (h x).mp hx
  exact ⟨z,hz,he,by simp⟩

lemma section_antitone_zero (T : Set (HSpace n)) (p : ℕ) (l : Vec n) :
    G p T l ≤ G p T 0 := by
  apply span_mono
  rintro c ⟨Y,hy,h1,h2,h3⟩
  refine ⟨Y,?_,h1,h2,h3⟩
  intro x hx
  obtain ⟨h,z,hz,he,_⟩ := hy hx
  exact ⟨h,z,hz,he,by simp⟩

end TeamLoci
end

-- Apache-2.0. The retraction cutoff and prism computations adapt
-- @jangsa, wp-hodge-conjecture.R1.H3.R3.H2.
noncomputable section
namespace TeamLoci
open OMA.S_wp_hodge_conjecture TeamProjective Set Metric Filter Submodule
open OMA.PairHodge HodgePair.Rel
open scoped Classical Topology
variable {n p d : ℕ} {T Y W : Set (HSpace n)}

lemma extends_on (hy : ProjAlg n Y) (g : HSpace n → HSpace n) (hg : ContinuousOn g Y) :
    ∃ f : C(HSpace n,HSpace n), EqOn f g Y := by
  obtain ⟨V,r,ho,hs,hfix,hr⟩ := projector_retracts hy
  obtain ⟨δ,hδ,ht⟩ := (isCompact_of_projAlg hy).exists_thickening_subset_open ho hs
  by_cases hn : Y.Nonempty
  · let w := fun x => max 0 (1 - 2 * infDist x Y / δ)
    have hw : Continuous w :=
      continuous_const.max (continuous_const.sub
        ((continuous_const.mul (continuous_infDist_pt Y)).div_const δ))
    have hc : Continuous (fun x => w x • g (r x)) := by
      apply continuous_iff_continuousAt.mpr
      intro x
      by_cases hx : infDist x Y < δ
      · have hi := ht ((mem_thickening_iff_infDist_lt hn).mpr hx)
        exact hw.continuousAt.smul ((hg.comp r.continuous.continuousOn
          (show MapsTo r V Y from fun t h => hr t h)).continuousAt (ho.mem_nhds hi))
      have hh : δ/2 < infDist x Y := by linarith
      refine (continuousAt_const (y := (0 : HSpace n))).congr ?_
      filter_upwards [(continuous_infDist_pt Y).continuousAt.eventually
        (lt_mem_nhds hh)] with y hy'
      have ht' : 1 ≤ 2 * infDist y Y / δ := (le_div_iff₀ hδ).mpr (by linarith)
      have he : w y = 0 := max_eq_left (sub_nonpos.mpr ht')
      rw [he,zero_smul]
    refine ⟨⟨_,hc⟩,?_⟩
    intro x hx
    change w x • g (r x) = g x
    simp [w,infDist_zero_of_mem hx,hfix x hx]
  exact ⟨ContinuousMap.id _,fun _ hx => (hn ⟨_,hx⟩).elim⟩

lemma transport_radius (hT : ProjAlg n T) (p : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (A D : Set (HSpace n)), ProjAlg n A → A ⊆ T → D ⊆ T →
      ∀ g : HSpace n → HSpace n, ContinuousOn g A → MapsTo g A D →
      (∀ y ∈ A, dist y (g y) < ε) →
      ∀ x : Ambient p T, carried x A → carried x D := by
  obtain ⟨U,f,ho,hsub,hfix,hf⟩ := projector_retracts hT
  obtain ⟨ε,hε,hu⟩ := (isCompact_of_projAlg hT).exists_thickening_subset_open ho hsub
  refine ⟨ε,hε,?_⟩
  intro A D ha hai hdi k hk hm hnear
  obtain ⟨g,he⟩ := extends_on ha k hk
  have hgd : ∀ y ∈ A, g y ∈ D := fun y hy => (he hy).symm ▸ hm hy
  have hs : ∀ y ∈ A, ∀ t ∈ Icc (0:ℝ) 1, (1-t) • y + t • g y ∈ U := by
    intro y hy t ht
    have h1 : y ∈ ball (g y) ε := by
      rw [mem_ball,he hy]
      exact hnear _ hy
    have h2 : g y ∈ ball (g y) ε := mem_ball_self hε
    exact hu (mem_thickening_iff.mpr ⟨g y,hdi (hgd _ hy),
      convex_ball _ _ h1 h2 (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)⟩)
  rintro _ ⟨c,hc,hz,rfl⟩
  have hcT : ChainIn T c := fun s h t => hai (hc s h t)
  have hgD : ChainIn D (pushChain g c) := chainIn_pushChain hgd hc
  have hgT : ChainIn T (pushChain g c) := fun s h t => hdi (hgD s h t)
  refine ⟨pushChain g c,hgD,push_cycle g hz,?_⟩
  symm
  rw [mkQ_apply,mkQ_apply,Submodule.Quotient.eq]
  refine subset_span ⟨pushChain f (sweep g (2*p) c),chainIn_pushChain hf (sweep_inside hs hc),?_⟩
  rw [boundary_pushChain,boundary_sweep g hz,map_sub,push_fixed hfix hcT,push_fixed hfix hgT]

variable {S : Type} [TopologicalSpace S]

def MovesAt (A : S → Set (HSpace n)) (s : S) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 s, ∃ g : HSpace n → HSpace n,
    ContinuousOn g (A s) ∧ MapsTo g (A s) (A t) ∧ ∀ y ∈ A s, dist y (g y) < ε

lemma moves_of_family {A : S → Set (HSpace n)} {s : S} (hk : IsCompact (A s))
    (g : S → HSpace n → HSpace n)
    (hc : ∀ᶠ t in 𝓝 s, ContinuousOn (g t) (A s) ∧ MapsTo (g t) (A s) (A t))
    (hc' : ∀ y : A s, ContinuousAt (fun w : S × A s => g w.1 w.2.val) (s,y))
    (hfix : ∀ y ∈ A s, g s y = y) : MovesAt A s := by
  intro ε hε
  let P := {w : S × A s | dist w.2.val (g w.1 w.2.val) < ε}
  have hsub : ({s} : Set S) ×ˢ (univ : Set (A s)) ⊆ interior P := by
    rintro ⟨t,y⟩ ⟨ht,_⟩
    obtain rfl : t = s := ht
    rw [mem_interior_iff_mem_nhds]
    have h : ContinuousAt (fun w : S × A t => w.2.val) (t,y) := (continuous_subtype_val.comp
      (continuous_snd : Continuous (@Prod.snd S (A t)))).continuousAt
    exact (h.dist (hc' y)).eventually_lt continuousAt_const
      (show dist y.val (g t y.val) < ε from by rw [hfix _ y.property,dist_self]; exact hε)
  let : CompactSpace (A s) := isCompact_iff_compactSpace.mp hk
  obtain ⟨U,V,hu,_,hs,hv,h⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ isOpen_interior hsub
  filter_upwards [hc,hu.mem_nhds (hs (mem_singleton s))] with t ht ht'
  refine ⟨g t,ht.1,ht.2,?_⟩
  intro y hy
  exact show (t,⟨y,hy⟩) ∈ P from interior_subset (h (show (t,⟨y,hy⟩) ∈ U ×ˢ V from ⟨ht',hv trivial⟩))

lemma carried_open {A : S → Set (HSpace n)} (hT : ProjAlg n T)
    (ha : ∀ s, ProjAlg n (A s)) (hi : ∀ s, A s ⊆ T)
    (hm : ∀ s, MovesAt A s) (x : Ambient p T) : IsOpen {s | carried x (A s)} := by
  obtain ⟨ε,hε,h⟩ := transport_radius hT p
  rw [isOpen_iff_mem_nhds]
  intro s hs
  filter_upwards [hm s ε hε] with t ht
  obtain ⟨g,hg,hd,hy⟩ := ht
  exact h _ _ (ha s) (hi s) (hi t) g hg hd hy x hs

lemma carried_constant [PreconnectedSpace S] (hT : ProjAlg n T)
    {u : S → ParamPair n p d} (hu : Continuous u)
    (hm : ∀ s, MovesAt (fun t => fiber T (u t)) s) (x : Ambient p T) (s t : S)
    (hx : carried x (fiber T (u s))) : carried x (fiber T (u t)) := by
  have hcl : IsClopen {v | carried x (fiber T (u v))} :=
    ⟨(incidence_closed hT x d).preimage hu,
     carried_open hT (fun _ => fiber_alg hT _) (fun v _ h => (fiber_sub T (u v) h).1) hm x⟩
  exact show t ∈ {v | carried x (fiber T (u v))} from
    (hcl.eq_univ ⟨s,hx⟩).symm ▸ mem_univ t

end TeamLoci
end

noncomputable section
namespace TeamLoci
open MvPolynomial Metric Set
open scoped Classical BigOperators Topology
variable {n p d : ℕ}

abbrev ParamAxes (n p d : ℕ) := Fin (n+1) ⊕ Fin (Module.finrank ℂ (Form n p d))

def scaledSet (S : Set (ParamPair n p d)) : Set (ParamAxes n p d → ℂ) :=
  {z | ∃ v ∈ S, ∃ t : ℂ, t ≠ 0 ∧ Sum.elim v.1 (t • v.2.val) = z}

def zHull {I : Type} (A : Set (I → ℂ)) : Set (I → ℂ) :=
  {z | ∀ q : MvPolynomial I ℂ, (∀ w ∈ A, eval w q = 0) → eval z q = 0}

lemma scaled_vanish {S : Set (ParamPair n p d)} {q : MvPolynomial (ParamAxes n p d) ℂ}
    (hq : ∀ w ∈ scaledSet S, eval w q = 0) {v : ParamPair n p d} (hv : v ∈ S) (t : ℂ) :
    eval (Sum.elim v.1 (t • v.2.val)) q = 0 := by
  let f : ℂ → ParamAxes n p d → ℂ := fun s => Sum.elim v.1 (s • v.2.val)
  have hf : Continuous f := by
    apply continuous_pi
    rintro (i|i)
    · exact continuous_const
    exact continuous_id.mul (continuous_const (y := v.2.val i))
  have hm : ({0}ᶜ : Set ℂ) ⊆ {s | eval (f s) q = 0} :=
    fun s hs => hq _ ⟨v,hv,s,hs,rfl⟩
  have hc : IsClosed {s | eval (f s) q = 0} :=
    isClosed_eq ((continuous_pol_eval q).comp hf) continuous_const
  exact closure_minimal hm hc (dense_compl_singleton (0 : ℂ) t)

lemma hull_lift (S : Set (ParamPair n p d)) {u : Vec n}
    (hu : u ∈ zHull (Prod.fst '' S)) :
    ∃ a : UnitForm n p d, Sum.elim u a.val ∈ zHull (scaledSet S) := by
  let E := {q : MvPolynomial (ParamAxes n p d) ℂ | ∀ w ∈ scaledSet S, eval w q = 0}
  obtain ⟨D,hD⟩ := projective_image E
  have hm (v : ParamPair n p d) (hv : v ∈ S) : ∀ q ∈ D, eval v.1 q = 0 := by
    exact (hD v.1).mp ⟨v.2,fun _ hq => scaled_vanish hq hv⟩
  have hzero : ∀ q ∈ D, eval u q = 0 := by
    intro q hq
    apply hu q
    rintro _ ⟨v,hv,rfl⟩
    exact hm v hv q hq
  obtain ⟨a,ha⟩ := (hD u).mpr hzero
  refine ⟨a,fun q hq => ?_⟩
  simpa only [one_smul] using ha q hq 1

lemma scaled_closure_fst (S : Set (ParamPair n p d)) (v : ParamPair n p d)
    (hv : Sum.elim v.1 v.2.val ∈ closure (scaledSet S)) :
    v.1 ∈ closure (Prod.fst '' S) := by
  let π := fun w : ParamAxes n p d → ℂ => fun i : Fin (n+1) => w (Sum.inl i)
  have hπ : Continuous π := continuous_pi fun _ => continuous_apply _
  have hmap : MapsTo π (scaledSet S) (Prod.fst '' S) := by
    rintro _ ⟨x,hx,t,_,rfl⟩
    exact ⟨x,hx,rfl⟩
  exact hmap.closure hπ hv

theorem projective_closure_analytic_of_fst (S : Set (ParamPair n p d))
    (h : ∀ v : ParamPair n p d, Sum.elim v.1 v.2.val ∈ zHull (scaledSet S) →
      v.1 ∈ closure (Prod.fst '' S)) :
    ∃ f : ℕ → Vec n → ℂ, (∀ j, AnalyticOnNhd ℂ (f j) univ) ∧
      ∀ u, u ∈ Prod.fst '' closure S ↔ ∀ j, f j u = 0 := by
  let E := {q : MvPolynomial (ParamAxes n p d) ℂ | ∀ w ∈ scaledSet S, eval w q = 0}
  obtain ⟨f,hf,hD⟩ := projective_image_analytic E
  refine ⟨f,hf,?_⟩
  intro u
  rw [← isClosedMap_fst_of_compactSpace.closure_image_eq_of_continuous continuous_fst S]
  constructor
  · intro hu j
    have hc : IsClosed {x | f j x = 0} :=
      isClosed_eq (continuousOn_univ.mp (hf j).continuousOn) continuous_const
    refine closure_minimal ?_ hc hu
    rintro _ ⟨v,hv,rfl⟩
    exact (hD v.1).mp ⟨v.2,fun _ hq => scaled_vanish hq hv⟩ j
  intro hz
  obtain ⟨a,ha⟩ := (hD u).mpr hz
  apply h (u,a)
  intro q hq
  simpa only [one_smul] using ha q hq 1

theorem projective_closure_analytic (S : Set (ParamPair n p d))
    (h : ∀ v : ParamPair n p d, Sum.elim v.1 v.2.val ∈ zHull (scaledSet S) →
      Sum.elim v.1 v.2.val ∈ closure (scaledSet S)) :
    ∃ f : ℕ → Vec n → ℂ, (∀ j, AnalyticOnNhd ℂ (f j) univ) ∧
      ∀ u, u ∈ Prod.fst '' closure S ↔ ∀ j, f j u = 0 :=
  projective_closure_analytic_of_fst S (fun v hv => scaled_closure_fst S v (h v hv))

end TeamLoci
end

noncomputable section
namespace TeamLoci
open OMA.S_wp_hodge_conjecture Set Submodule
open scoped Classical Topology
variable {n p d : ℕ} {T : Set (HSpace n)}

def MovingStratum (T : Set (HSpace n)) (S : Set (ParamPair n p d)) : Prop :=
  IsPreconnected S ∧
  (∀ v : ParamPair n p d, Sum.elim v.1 v.2.val ∈ zHull (scaledSet S) →
    v.1 ∈ closure (Prod.fst '' S)) ∧
  ∀ s : S, MovesAt (fun t : S => fiber T t.val) s

def MovingCover (T : Set (HSpace n)) (p d : ℕ) : Prop :=
  ∃ S : ℕ → Set (ParamPair n p d), (∀ k, MovingStratum T (S k)) ∧
    ∀ v : ParamPair n p d, ∃ k, v ∈ S k

def MovingCovers : Prop :=
  ∀ (n p : ℕ) (T : Set (HSpace n)), 0 < p → SmoothProj n (2*p+1) T →
    ∀ d, MovingCover T p d

lemma carried_on_closure (hT : ProjAlg n T) {S : Set (ParamPair n p d)}
    (hS : MovingStratum T S) (x : Ambient p T) (hx : ∃ v ∈ S, carried x (fiber T v)) :
    ∀ w ∈ closure S, carried x (fiber T w) := by
  obtain ⟨v,hv,hxv⟩ := hx
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS.1
  apply closure_minimal _ (incidence_closed hT x d)
  intro w hw
  exact carried_constant hT (u := fun t : S => t.val) continuous_subtype_val hS.2.2 x
    ⟨v,hv⟩ ⟨w,hw⟩ hxv

lemma stratum_equations {S : Set (ParamPair n p d)} (hS : MovingStratum T S) (x : Ambient p T) :
    ∃ f : ℕ → Vec n → ℂ, (∀ j, AnalyticOnNhd ℂ (f j) univ) ∧
      ∀ l, ((∃ v ∈ S, carried x (fiber T v)) ∧ l ∈ Prod.fst '' closure S) ↔ ∀ j, f j l = 0 := by
  by_cases h : ∃ v ∈ S, carried x (fiber T v)
  · obtain ⟨f,hf,he⟩ := projective_closure_analytic_of_fst S hS.2.1
    exact ⟨f,hf,fun l => by rw [and_iff_right h,he]⟩
  refine ⟨fun _ _ => 1,fun _ => analyticOnNhd_const,?_⟩
  intro l
  exact iff_of_false (fun hh => h hh.1) (fun hh => one_ne_zero (hh 0))

lemma locus_equations (hT : ProjAlg n T) (hc : MovingCover T p d) (x : Ambient p T) :
    ∃ f : ℕ → ℕ → Vec n → ℂ, (∀ i j, AnalyticOnNhd ℂ (f i j) univ) ∧
      ∀ l, l ∈ locus x d ↔ ∃ i, ∀ j, f i j l = 0 := by
  obtain ⟨S,hs,hcov⟩ := hc
  choose f hf he using fun i => stratum_equations (hs i) x
  refine ⟨f,hf,?_⟩
  intro l
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨i,hi⟩ := hcov (l,a)
    exact ⟨i,(he i l).mp ⟨⟨(l,a),hi,ha⟩,(l,a),subset_closure hi,rfl⟩⟩
  rintro ⟨i,hi⟩
  obtain ⟨hx,⟨l,a⟩,hv,rfl⟩ := (he i l).mpr hi
  exact ⟨a,carried_on_closure hT (hs i) x hx _ hv⟩

lemma hasLoci_of_covers (hT : ProjAlg n T) (hne : T.Nonempty)
    (h : ∀ d, MovingCover T p d) : HasLoci p T := by
  let : Countable (Classes p T) := countable_classes hT hne p
  obtain ⟨e,he⟩ := exists_surjective_nat (Classes p T × ℕ × ℕ)
  choose a ha using fun i => (B p T).mkQ_surjective (e i).1.val
  choose f hf hzero using fun (x : Classes p T) d => locus_equations hT (h d) x.val
  refine ⟨a,fun i => f (e i).1 (e i).2.1 (e i).2.2,fun i j => hf _ _ _ j,?_⟩
  intro l
  unfold G
  rw [map_span,generators hT]
  congr 1
  ext x
  constructor
  · rintro ⟨hx,d,hd⟩
    obtain ⟨k,hk⟩ := (hzero ⟨x,hx⟩ d l).mp hd
    obtain ⟨i,hi⟩ := he (⟨x,hx⟩,d,k)
    refine ⟨i,?_,?_⟩
    · dsimp only
      rw [hi]
      exact hk
    rw [ha,hi]
  rintro ⟨i,hi,rfl⟩
  rw [ha]
  exact ⟨(e i).1.property,(e i).2.1,(hzero _ _ l).mpr ⟨(e i).2.2,hi⟩⟩

theorem h1_of_moving_covers (h : MovingCovers) :
    OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H2_R2.H1 := by
  change ∀ n p T, SmoothProj n (2*p+1) T → HasLoci p T
  intro n p T hT
  rcases p.eq_zero_or_pos with h0 | hp
  · subst p
    exact degree_zero hT.1 hT.2.1
  exact hasLoci_of_covers hT.1 hT.2.1.nonempty (h n p T hp hT)

end TeamLoci
end

noncomputable section
namespace TeamLoci
open OMA.S_wp_hodge_conjecture Set MvPolynomial
open scoped Classical
variable {n p d : ℕ} {T : Set (HSpace n)}

def ConeClosed (S : Set (ParamPair n p d)) : Prop :=
  ∀ v : ParamPair n p d, Sum.elim v.1 v.2.val ∈ zHull (scaledSet S) → v ∈ S

def ConeIrreducible (S : Set (ParamPair n p d)) : Prop :=
  S.Nonempty ∧ ¬ ∃ A B : Set (ParamPair n p d),
    ConeClosed A ∧ ConeClosed B ∧ A ⊂ S ∧ B ⊂ S ∧ S = A ∪ B

def GenericMovement (T : Set (HSpace n)) (p d : ℕ) : Prop :=
  ∀ S : Set (ParamPair n p d), ConeClosed S → ConeIrreducible S →
    ∃ D : Set (ParamPair n p d), ConeClosed D ∧ D ⊂ S ∧ MovingStratum T (S \ D)

lemma scaled_one {S : Set (ParamPair n p d)} {v : ParamPair n p d} (hv : v ∈ S) :
    Sum.elim v.1 v.2.val ∈ scaledSet S := ⟨v,hv,1,one_ne_zero,by rw [one_smul]⟩

lemma scaled_mono {S D : Set (ParamPair n p d)} (h : D ⊆ S) : scaledSet D ⊆ scaledSet S := by
  rintro _ ⟨v,hv,t,ht,rfl⟩
  exact ⟨v,h hv,t,ht,rfl⟩

def coneIdeal (S : Set (ParamPair n p d)) := vanishingIdeal ℂ (scaledSet S)

lemma mem_coneIdeal (S : Set (ParamPair n p d)) (q : MvPolynomial (ParamAxes n p d) ℂ) :
    q ∈ coneIdeal S ↔ ∀ w ∈ scaledSet S, eval w q = 0 := by
  simp only [coneIdeal,mem_vanishingIdeal_iff,aeval_eq_eval]

lemma coneIdeal_strict {S D : Set (ParamPair n p d)} (hd : ConeClosed D)
    (h : D ⊂ S) : coneIdeal S < coneIdeal D := by
  refine lt_of_le_not_ge (vanishingIdeal_anti_mono (scaled_mono h.1)) ?_
  intro hle
  apply h.2
  intro v hv
  apply hd v
  intro q hq
  exact (mem_coneIdeal S q).mp (hle ((mem_coneIdeal D q).mpr hq)) _ (scaled_one hv)

lemma empty_stratum (T : Set (HSpace n)) (p d : ℕ) :
    MovingStratum T (∅ : Set (ParamPair n p d)) := by
  refine ⟨isPreconnected_empty,?_,fun s => s.property.elim⟩
  intro v hv
  have he := hv 1 (by rintro _ ⟨w,hw,_⟩; exact hw.elim)
  rw [map_one] at he
  exact (one_ne_zero he).elim

lemma finite_moving_cover (h : GenericMovement T p d)
    (S : Set (ParamPair n p d)) (hs : ConeClosed S) :
    ∃ R : Set (Set (ParamPair n p d)), R.Finite ∧ S ⊆ ⋃₀ R ∧ ∀ A ∈ R, MovingStratum T A := by
  have hw : WellFounded (fun A B : Set (ParamPair n p d) => coneIdeal B < coneIdeal A) :=
    WellFounded.onFun (f := coneIdeal) wellFounded_gt
  induction S using hw.induction with
  | h S ih =>
    by_cases hn : S.Nonempty
    · by_cases hir : ConeIrreducible S
      · obtain ⟨D,hd,hl,hm⟩ := h S hs hir
        obtain ⟨R,hr,hc,ha⟩ := ih D (coneIdeal_strict hd hl) hd
        refine ⟨insert (S \ D) R,hr.insert _,?_,?_⟩
        · intro v hv
          by_cases hD : v ∈ D
          · obtain ⟨A,hA,hvA⟩ := mem_sUnion.mp (hc hD)
            exact mem_sUnion.mpr ⟨A,mem_insert_of_mem _ hA,hvA⟩
          exact mem_sUnion.mpr ⟨S \ D,mem_insert _ _,hv,hD⟩
        rintro A (e | hA)
        · exact e.symm ▸ hm
        exact ha A hA
      obtain ⟨A,B,hA,hB,ha,hb,he⟩ := not_not.mp (fun h' => hir ⟨hn,h'⟩)
      obtain ⟨U,hu,hcu,hmu⟩ := ih A (coneIdeal_strict hA ha) hA
      obtain ⟨V,hv,hcv,hmv⟩ := ih B (coneIdeal_strict hB hb) hB
      refine ⟨U ∪ V,hu.union hv,?_,?_⟩
      · rw [he,sUnion_union]
        exact union_subset_union hcu hcv
      rintro C (hc | hc)
      · exact hmu _ hc
      exact hmv _ hc
    exact ⟨∅,finite_empty,fun v hv => (hn ⟨v,hv⟩).elim,fun _ hx => hx.elim⟩

theorem moving_cover_of_generic (h : GenericMovement T p d) : MovingCover T p d := by
  obtain ⟨R,hr,hc,hm⟩ := finite_moving_cover h univ (fun v _ => mem_univ v)
  obtain ⟨f,hf⟩ := (hr.countable.insert ∅).exists_eq_range ⟨∅,mem_insert _ _⟩
  refine ⟨f,?_,?_⟩
  · intro i
    have hi : f i ∈ insert ∅ R := hf.symm ▸ mem_range_self i
    rcases hi with he | hR
    · rw [he]
      exact empty_stratum T p d
    exact hm _ hR
  intro v
  obtain ⟨A,hA,hv⟩ := mem_sUnion.mp (hc (mem_univ v))
  have ha : A ∈ range f := hf ▸ mem_insert_of_mem _ hA
  obtain ⟨i,rfl⟩ := ha
  exact ⟨i,hv⟩

end TeamLoci
end

noncomputable section
namespace TeamLoci
open OMA.S_wp_hodge_conjecture Set MvPolynomial Filter
open scoped Classical Topology
variable {n p d : ℕ} {T : Set (HSpace n)}
abbrev ConePol (n p d : ℕ) := MvPolynomial (ParamAxes n p d) ℂ

def coneEval (v : ParamPair n p d) (q : ConePol n p d) (t : ℂ) :=
  eval (Sum.elim v.1 (t • v.2.val)) q

def coneCut (S : Set (ParamPair n p d)) (q : ConePol n p d) :=
  {v ∈ S | ∀ t, coneEval v q t = 0}

lemma coneEval_analytic (v : ParamPair n p d) (q : ConePol n p d) :
    AnalyticOnNhd ℂ (coneEval v q) univ := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    change AnalyticOnNhd ℂ (fun t => coneEval v (C a) t) univ
    simp only [coneEval,eval_C]
    exact analyticOnNhd_const
  | add x y hx hy =>
    change AnalyticOnNhd ℂ (fun t => coneEval v (x+y) t) univ
    simp only [coneEval,map_add]
    exact hx.add hy
  | mul_X x i hx =>
    change AnalyticOnNhd ℂ (fun t => coneEval v (x * X i) t) univ
    simp only [coneEval,map_mul,eval_X]
    apply hx.mul
    cases i with
    | inl j => exact analyticOnNhd_const
    | inr j =>
      change AnalyticOnNhd ℂ (fun t : ℂ => t * v.2.val j) _
      exact analyticOnNhd_id.mul analyticOnNhd_const

lemma coneEval_split (v : ParamPair n p d) {q r : ConePol n p d}
    (h : ∀ t, coneEval v (q*r) t = 0) :
    (∀ t, coneEval v q t = 0) ∨ (∀ t, coneEval v r t = 0) := by
  by_cases he : ∀ t, coneEval v q t = 0
  · exact .inl he
  right
  obtain ⟨t,ht⟩ := not_forall.mp he
  have hc := (continuousOn_univ.mp (coneEval_analytic v q).continuousOn).continuousAt.eventually_ne ht
  have hz : coneEval v r = fun _ => 0 := by
    apply (coneEval_analytic v r).eq_of_eventuallyEq analyticOnNhd_const (z₀ := t)
    filter_upwards [hc] with s hs
    have ha := h s
    rw [coneEval,map_mul] at ha
    exact (mul_eq_zero.mp ha).resolve_left hs
  exact fun s => congrFun hz s

def scalePoly (q : ConePol n p d) (t : ℂ) : ConePol n p d :=
  eval₂ C (Sum.elim (fun i => X (Sum.inl i)) (fun j => C t * X (Sum.inr j))) q

lemma scalePoly_eval (v : ParamPair n p d) (q : ConePol n p d) (s t : ℂ) :
    coneEval v (scalePoly q t) s = coneEval v q (t*s) := by
  unfold coneEval scalePoly
  rw [eval_eval₂]
  have h : (eval (Sum.elim v.1 (s • v.2.val))).comp (C : ℂ →+* ConePol n p d) = RingHom.id ℂ := by
    ext c
    simp
  rw [h,eval₂_id]
  congr 2
  funext i
  cases i <;> simp [mul_assoc]

lemma cut_closed {S : Set (ParamPair n p d)} (hs : ConeClosed S) (q : ConePol n p d) :
    ConeClosed (coneCut S q) := by
  intro v hv
  have hsub : coneCut S q ⊆ S := fun _ h => h.1
  refine ⟨hs v (fun r hr => hv r (fun w hw => hr w (scaled_mono hsub hw))),?_⟩
  intro t
  have he : ∀ z ∈ scaledSet (coneCut S q), eval z (scalePoly q t) = 0 := by
    rintro _ ⟨w,hw,s,_,rfl⟩
    exact (scalePoly_eval w q s t).trans (hw.2 _)
  have h : coneEval v (scalePoly q t) 1 = 0 := by
    rw [coneEval,one_smul]
    exact hv _ he
  rwa [scalePoly_eval,mul_one] at h

lemma cut_proper {S : Set (ParamPair n p d)} {q : ConePol n p d}
    (hq : q ∉ coneIdeal S) : coneCut S q ⊂ S := by
  refine ⟨fun _ h => h.1,?_⟩
  intro hs
  apply hq
  rw [mem_coneIdeal]
  rintro _ ⟨v,hv,t,_,rfl⟩
  exact (hs hv).2 t

theorem cone_prime {S : Set (ParamPair n p d)} (hs : ConeClosed S)
    (hi : ConeIrreducible S) : (coneIdeal S).IsPrime := by
  constructor
  · rw [Ideal.ne_top_iff_one]
    obtain ⟨v,hv⟩ := hi.1
    intro h
    have he := (mem_coneIdeal S 1).mp h _ (scaled_one hv)
    exact one_ne_zero ((map_one _).symm.trans he)
  intro q r h
  by_contra! hn
  apply hi.2
  refine ⟨coneCut S q,coneCut S r,cut_closed hs q,cut_closed hs r,
    cut_proper hn.1,cut_proper hn.2,?_⟩
  apply Subset.antisymm
  · intro v hv
    have he := coneEval_split v (q := q) (r := r)
      (fun _ => scaled_vanish ((mem_coneIdeal S _).mp h) hv _)
    exact he.imp (fun hh => ⟨hv,hh⟩) (fun hh => ⟨hv,hh⟩)
  exact union_subset (cut_proper hn.1).1 (cut_proper hn.2).1

def PrimePatches (T : Set (HSpace n)) (p d : ℕ) : Prop :=
  ∀ S : Set (ParamPair n p d), ConeClosed S → (coneIdeal S).IsPrime →
    ∃ q : ConePol n p d, q ∉ coneIdeal S ∧
      let U := S \ coneCut S q
      IsPreconnected U ∧ S ⊆ closure U ∧
      ∀ s : U, MovesAt (fun t : U => fiber T t.val) s

lemma stratum_of_dense_patch {S U : Set (ParamPair n p d)} (hs : ConeClosed S)
    (hu : U ⊆ S) (hc : IsPreconnected U) (hd : S ⊆ closure U)
    (hm : ∀ s : U, MovesAt (fun t : U => fiber T t.val) s) : MovingStratum T U := by
  refine ⟨hc,?_,hm⟩
  intro v hv
  have hs' := hs v (fun q hq => hv q (fun w hw => hq w (scaled_mono hu hw)))
  exact (show MapsTo Prod.fst U (Prod.fst '' U) from
    fun t ht => ⟨t,ht,rfl⟩).closure continuous_fst (hd hs')

lemma generic_of_prime (h : PrimePatches T p d) : GenericMovement T p d := by
  intro S hs hi
  obtain ⟨q,hq,hc,hd,hm⟩ := h S hs (cone_prime hs hi)
  exact ⟨_,cut_closed hs q,cut_proper hq,stratum_of_dense_patch hs sdiff_subset hc hd hm⟩

theorem h1_of_prime_patches
    (h : ∀ (n p : ℕ) (T : Set (HSpace n)), 0 < p → SmoothProj n (2*p+1) T →
      ∀ d, PrimePatches T p d) :
    OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H2_R2.H1 :=
  h1_of_moving_covers fun n p T hp ht d =>
    moving_cover_of_generic (generic_of_prime (h n p T hp ht d))

end TeamLoci
end

noncomputable section
namespace TeamLoci
open OMA.S_wp_hodge_conjecture Set MvPolynomial Metric
open scoped Classical Topology
variable {n p d : ℕ} {T : Set (HSpace n)}

abbrev AffineParam (n p d : ℕ) :=
  {z : ParamAxes n p d → ℂ // (fun j => z (.inr j)) ≠ 0}

def last (z : AffineParam n p d) : Coordinates n p d := fun j => z.val (.inr j)

def normScalar (z : AffineParam n p d) : ℂ := (‖last z‖ : ℂ)⁻¹

lemma normScalar_ne (z : AffineParam n p d) : normScalar z ≠ 0 :=
  inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.property))

def normal (z : AffineParam n p d) : ParamPair n p d :=
  (fun i => z.val (.inl i),⟨normScalar z • last z,by
    rw [mem_sphere,dist_zero_right,norm_smul]
    have h : last z ≠ 0 := z.property
    simp [normScalar,inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩)

lemma normal_cont : Continuous (normal (n := n) (p := p) (d := d)) := by
  have h : Continuous (last (n := n) (p := p) (d := d)) :=
    continuous_pi fun _ => (continuous_apply _).comp continuous_subtype_val
  have ha : Continuous (normScalar (n := n) (p := p) (d := d)) :=
    (Complex.continuous_ofReal.comp h.norm).inv₀ fun z =>
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.property)
  exact (continuous_pi fun i => (continuous_apply (Sum.inl i)).comp continuous_subtype_val).prodMk
    ((ha.smul h).subtype_mk _)

def includeParam (v : ParamPair n p d) : AffineParam n p d :=
  ⟨Sum.elim v.1 v.2.val,sphere_ne v.2⟩

lemma normal_include (v : ParamPair n p d) : normal (includeParam v) = v := by
  refine Prod.ext rfl ?_
  apply Subtype.ext
  change (‖v.2.val‖ : ℂ)⁻¹ • v.2.val = v.2.val
  have h : ‖v.2.val‖ = 1 := by simp
  simp [h]

lemma scalePoly_affine (z : AffineParam n p d) (q : ConePol n p d) :
    eval z.val (scalePoly q (normScalar z)) =
      eval (Sum.elim (normal z).1 (normal z).2.val) q := by
  rw [scalePoly,eval_eval₂]
  have h : (eval z.val).comp (C : ℂ →+* ConePol n p d) = RingHom.id ℂ := by
    ext c
    simp
  rw [h,eval₂_id]
  congr 2
  funext i
  cases i <;> simp [normal,last]

lemma normal_in {S : Set (ParamPair n p d)} (hs : ConeClosed S)
    (z : AffineParam n p d) :
    normal z ∈ S ↔ z.val ∈ zeroLocus ℂ (coneIdeal S) := by
  rw [mem_zeroLocus_iff]
  constructor
  · intro h q hq
    rw [aeval_eq_eval]
    apply (mem_coneIdeal S q).mp hq
    refine ⟨normal z,h,(normScalar z)⁻¹,inv_ne_zero (normScalar_ne z),?_⟩
    change Sum.elim (fun i => z.val (.inl i)) ((normScalar z)⁻¹ • normScalar z • last z) = _
    rw [inv_smul_smul₀ (normScalar_ne z)]
    funext i
    cases i <;> rfl
  intro h
  apply hs
  intro q hq
  rw [← scalePoly_affine]
  have he : scalePoly q (normScalar z) ∈ coneIdeal S := by
    rw [mem_coneIdeal]
    rintro _ ⟨v,hv,t,_,rfl⟩
    exact (scalePoly_eval v q t _).trans (scaled_vanish hq hv _)
  simpa only [aeval_eq_eval] using h _ he

def AffineConnectivity : Prop :=
  ∀ (J I : Type) [Fintype J] [Fintype I] (P D : Ideal (MvPolynomial (J ⊕ I) ℂ)),
    P.IsPrime →
    let A := {z ∈ zeroLocus ℂ P | z ∉ zeroLocus ℂ D ∧ (fun j => z (.inr j)) ≠ 0}
    A.Nonempty → IsPreconnected A ∧ zeroLocus ℂ P ⊆ closure A

lemma affine_to_projective (h : AffineConnectivity) {S D : Set (ParamPair n p d)}
    (hs : ConeClosed S) (hd : ConeClosed D) (hp : (coneIdeal S).IsPrime) (hne : D ⊂ S) :
    IsPreconnected (S \ D) ∧ S ⊆ closure (S \ D) := by
  let U := normal ⁻¹' (S \ D)
  let A := {z ∈ zeroLocus ℂ (coneIdeal S) |
      z ∉ zeroLocus ℂ (coneIdeal D) ∧ (fun j => z (.inr j)) ≠ 0}
  have he : Subtype.val '' U = A := by
    ext z
    constructor
    · rintro ⟨w,⟨h1,h2⟩,rfl⟩
      exact ⟨(normal_in hs w).mp h1,fun e => h2 ((normal_in hd w).mpr e),w.property⟩
    rintro ⟨h1,h2,h3⟩
    exact ⟨⟨z,h3⟩,⟨(normal_in hs ⟨z,h3⟩).mpr h1,fun e => h2 ((normal_in hd ⟨z,h3⟩).mp e)⟩,rfl⟩
  have hi : normal '' U = S \ D := by
    apply Subset.antisymm (image_preimage_subset _ _)
    intro v hv
    exact ⟨includeParam v,show normal (includeParam v) ∈ S \ D from
      (normal_include v).symm ▸ hv,normal_include v⟩
  have hn : A.Nonempty := by
    obtain ⟨v,hv,he'⟩ := exists_of_ssubset hne
    rw [← he]
    refine ⟨_,includeParam v,?_,rfl⟩
    change normal (includeParam v) ∈ S \ D
    rw [normal_include]
    exact ⟨hv,he'⟩
  obtain ⟨hc,hc'⟩ := h _ _ _ (coneIdeal D) hp hn
  have hu : IsPreconnected U := Topology.IsInducing.subtypeVal.isPreconnected_image.mp (he.symm ▸ hc)
  rw [← hi]
  refine ⟨hu.image _ normal_cont.continuousOn,?_⟩
  intro v hv
  have hm : includeParam v ∈ closure U := by
    rw [closure_subtype,he]
    exact hc' ((normal_in hs (includeParam v)).mp (by rw [normal_include]; exact hv))
  have hh := normal_cont.continuousAt.continuousWithinAt.mem_closure_image hm
  rwa [normal_include] at hh

def PrimeMotion (T : Set (HSpace n)) (p d : ℕ) : Prop :=
  ∀ S : Set (ParamPair n p d), ConeClosed S → (coneIdeal S).IsPrime →
    ∃ q : ConePol n p d, q ∉ coneIdeal S ∧
      ∀ s : ↥(S \ coneCut S q), MovesAt (fun t : ↥(S \ coneCut S q) => fiber T t.val) s

lemma prime_patches_of_motion (hc : AffineConnectivity) (hm : PrimeMotion T p d) :
    PrimePatches T p d := by
  intro S hs hp
  obtain ⟨q,hq,h⟩ := hm S hs hp
  obtain ⟨hc',hd⟩ := affine_to_projective hc hs (cut_closed hs q) hp (cut_proper hq)
  exact ⟨q,hq,hc',hd,h⟩

theorem h1_of_affine (hc : AffineConnectivity)
    (hm : ∀ (n p : ℕ) (T : Set (HSpace n)), 0 < p → SmoothProj n (2*p+1) T →
      ∀ d, PrimeMotion T p d) :
    OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H2_R2.H1 :=
  h1_of_prime_patches fun n p T hp ht d =>
    prime_patches_of_motion hc (hm n p T hp ht d)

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
namespace TeamLoci.Motion
open Set Filter Metric
open scoped Classical BigOperators Topology

variable {I : Type} [Fintype I]
variable {a b : I → ℂ} {δ : ℝ}

def Bound (a b : I → ℂ) (δ : ℝ) : Prop :=
  ∀ i j, ‖(b i - a i) - (b j - a j)‖ ≤ δ * ‖a i - a j‖

def mass (a : I → ℂ) (x : ℂ) : ℝ := ∑ i, ‖x - a i‖⁻¹

def moment (a b : I → ℂ) (x : ℂ) : ℂ := ∑ i, ‖x - a i‖⁻¹ • (b i - a i)

def shift (a b : I → ℂ) (x : ℂ) : ℂ :=
  if h : ∃ i, x = a i then b h.choose - a h.choose
  else (mass a x)⁻¹ • moment a b x

def lift (a b : I → ℂ) (x : ℂ) : ℂ := x + shift a b x

lemma mass_pos [Nonempty I] {x : ℂ} (hx : ¬ ∃ i, x = a i) : 0 < mass a x :=
  Finset.sum_pos (fun i _ => inv_pos.mpr (norm_sub_pos_iff.mpr (fun he => hx ⟨i,he⟩)))
    Finset.univ_nonempty

lemma shift_root (h : Bound a b δ) (j : I) : shift a b (a j) = b j - a j := by
  have hx : ∃ i, a j = a i := ⟨j,rfl⟩
  rw [shift,dif_pos hx]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by
    simpa only [← hx.choose_spec,sub_self,norm_zero,mul_zero] using h hx.choose j))

lemma root (h : Bound a b δ) (j : I) : lift a b (a j) = b j := by
  rw [lift,shift_root h]
  abel

lemma moment_estimate (h : Bound a b δ) (hd : 0 ≤ δ)
    {x : ℂ} (hx : ¬ ∃ i, x = a i) (j : I) :
    ‖moment a b x - mass a x • (b j - a j)‖ ≤
      δ * ((Fintype.card I : ℝ) + mass a x * ‖x - a j‖) := by
  unfold moment mass
  rw [Finset.sum_smul,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hb (i : I) : ‖‖x - a i‖⁻¹ • (b i - a i) - ‖x - a i‖⁻¹ • (b j - a j)‖ ≤
      δ * (1 + ‖x - a i‖⁻¹ * ‖x - a j‖) := by
    have hi := norm_sub_pos_iff.mpr (show x ≠ a i from fun he => hx ⟨i,he⟩)
    have ht : ‖a i - a j‖ ≤ ‖x - a i‖ + ‖x - a j‖ := by
      simpa only [dist_eq_norm,norm_sub_rev (a i) x] using dist_triangle (a i) x (a j)
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hi.le)]
    refine (mul_le_mul_of_nonneg_left ((h i j).trans
      (mul_le_mul_of_nonneg_left ht hd)) (inv_nonneg.mpr hi.le)).trans ?_
    rw [mul_left_comm, mul_add,inv_mul_cancel₀ hi.ne']
  refine (Finset.sum_le_sum (fun i _ => hb i)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
  simp

variable [Nonempty I]

lemma shift_bound (h : Bound a b δ) (hd : 0 ≤ δ) (x : ℂ) (j : I) :
    ‖shift a b x - (b j - a j)‖ ≤ ((Fintype.card I : ℝ) + 1) * δ * ‖x - a j‖ := by
  by_cases hx : ∃ i, x = a i
  · obtain ⟨i,rfl⟩ := hx
    rw [shift_root h]
    exact (h i j).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hd (by simp)) (norm_nonneg _))
  have hm := mass_pos hx
  have hj := norm_sub_pos_iff.mpr (show x ≠ a j from fun he => hx ⟨j,he⟩)
  have h1 : 1 ≤ mass a x * ‖x - a j‖ := by
    have hw : ‖x - a j‖⁻¹ ≤ mass a x := Finset.single_le_sum
      (f := fun i => ‖x - a i‖⁻¹) (fun _ _ => inv_nonneg.mpr (norm_nonneg _)) (Finset.mem_univ j)
    exact (inv_mul_cancel₀ hj.ne').symm.le.trans (mul_le_mul_of_nonneg_right hw hj.le)
  have he : shift a b x - (b j - a j) =
      (mass a x)⁻¹ • (moment a b x - mass a x • (b j - a j)) := by
    rw [shift,dif_neg hx,smul_sub,inv_smul_smul₀ hm.ne']
  rw [he,norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le), inv_mul_le_iff₀ hm]
  refine (moment_estimate h hd hx j).trans ?_
  calc
    _ ≤ δ * ((Fintype.card I : ℝ) * (mass a x * ‖x - a j‖) + mass a x * ‖x - a j‖) :=
      mul_le_mul_of_nonneg_left (add_le_add_left
        (le_mul_of_one_le_right (Nat.cast_nonneg _) h1) _) hd
    _ = _ := by ring

lemma lift_bound (h : Bound a b δ) (hd : 0 ≤ δ) (x : ℂ) (j : I) :
    ‖(lift a b x - b j) - (x - a j)‖ ≤
      ((Fintype.card I : ℝ) + 1) * δ * ‖x - a j‖ := by
  rw [show (lift a b x - b j) - (x - a j) = shift a b x - (b j - a j) from by
    unfold lift; abel]
  exact shift_bound h hd x j

lemma avoids (h : Bound a b δ) (hd : 0 ≤ δ) (hs : ((Fintype.card I : ℝ) + 1) * δ < 1)
    (x : ℂ) (j : I) : lift a b x = b j ↔ x = a j := by
  refine ⟨fun he => ?_,fun e => e.symm ▸ root h j⟩
  by_contra hn
  have ht := lift_bound h hd x j
  rw [he,sub_self,zero_sub,norm_neg] at ht
  exact (mul_lt_of_lt_one_left (norm_sub_pos_iff.mpr hn) hs).not_ge ht

lemma lift_cont {S : Type} [TopologicalSpace S] {r t : S → I → ℂ} {z : S → ℂ}
    (hr : ∀ i, Continuous (fun s => r s i)) (ht : ∀ i, Continuous (fun s => t s i))
    (hz : Continuous z) (hd : 0 ≤ δ) (h : ∀ s, Bound (r s) (t s) δ) :
    Continuous (fun s => lift (r s) (t s) (z s)) := by
  apply hz.add
  apply continuous_iff_continuousAt.mpr
  intro s
  by_cases hx : ∃ i, z s = r s i
  · obtain ⟨i,hi⟩ := hx
    let u := fun y => shift (r y) (t y) (z y)
    let v := fun y => t y i - r y i
    have he : u s = v s := by
      unfold u v
      rw [hi,shift_root (h s)]
    have hb : Tendsto (fun y => ((Fintype.card I : ℝ)+1) * δ * ‖z y - r y i‖)
        (𝓝 s) (𝓝 0) := by
      simpa only [Pi.sub_apply,hi,sub_self,norm_zero,mul_zero] using
        ((hz.sub (hr i)).norm.const_mul (((Fintype.card I : ℝ)+1) * δ)).tendsto s
    have ha : Tendsto (fun y => u y - v y) (𝓝 s) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
          (Eventually.of_forall fun y => shift_bound (h y) hd (z y) i) hb)
    have hv : Tendsto v (𝓝 s) (𝓝 (v s)) := ((ht i).sub (hr i)).tendsto s
    change Tendsto u _ (𝓝 (u s))
    rw [he]
    simpa only [sub_add_cancel,zero_add] using ha.add hv
  have hn (i : I) : ‖z s - r s i‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun e => hx ⟨i,e⟩)
  have hw (i : I) : ContinuousAt (fun y => ‖z y - r y i‖⁻¹) s :=
    ((hz.sub (hr i)).norm.continuousAt).inv₀ (hn i)
  have hm : ContinuousAt (fun y => mass (r y) (z y)) s :=
    tendsto_finsetSum _ fun i _ => hw i
  have hk : ContinuousAt (fun y => moment (r y) (t y) (z y)) s :=
    tendsto_finsetSum _ fun i _ => (hw i).smul ((ht i).sub (hr i)).continuousAt
  apply ((hm.inv₀ (mass_pos hx).ne').smul hk).congr
  have he : ∀ᶠ y in 𝓝 s, ∀ i, z y ≠ r y i :=
    eventually_all.mpr fun i => (hz.continuousAt.ne_iff_eventually_ne (hr i).continuousAt).mp (fun e => hx ⟨i,e⟩)
  filter_upwards [he] with y hy
  rw [shift,dif_neg (show ¬ ∃ i, z y = r y i from fun ⟨i,e⟩ => hy i e)]
  rfl

omit [Nonempty I] in
lemma reindex (h : Bound a b δ) (e : I ≃ I) (x : ℂ) :
    lift (a ∘ e) (b ∘ e) x = lift a b x := by
  by_cases hx : ∃ i, x = a i
  · obtain ⟨i,rfl⟩ := hx
    have hh : Bound (a ∘ e) (b ∘ e) δ := fun j k => h (e j) (e k)
    have eq := root hh (e.symm i)
    rw [root h]
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using eq
  have hn : ¬∃ i, x = (a ∘ e) i := fun ⟨i,hi⟩ => hx ⟨e i,hi⟩
  have hm : mass (a ∘ e) x = mass a x := Equiv.sum_comp e (fun i => ‖x - a i‖⁻¹)
  have ht : moment (a ∘ e) (b ∘ e) x = moment a b x :=
    Equiv.sum_comp e (fun i => ‖x - a i‖⁻¹ • (b i - a i))
  rw [lift,lift,shift,shift,dif_neg hn,dif_neg hx,hm,ht]

omit [Nonempty I] in
lemma equivariant (h : Bound a b δ) (c x : ℂ) :
    lift (c • a) (c • b) (c * x) = c * lift a b x := by
  have hh : Bound (c • a) (c • b) δ := by
    intro i j
    simp only [Pi.smul_apply,← smul_sub,norm_smul]
    rw [mul_left_comm δ]
    exact mul_le_mul_of_nonneg_left (h i j) (norm_nonneg _)
  by_cases hx : ∃ i, x = a i
  · obtain ⟨i,rfl⟩ := hx
    rw [root h]
    exact root hh i
  by_cases hc : c = 0
  · simp [hc,lift,shift,moment]
  have hn : ¬ ∃ i, c * x = (c • a) i := fun ⟨i,hi⟩ => hx ⟨i,mul_left_cancel₀ hc hi⟩
  have hm : mass (c • a) (c*x) = ‖c‖⁻¹ * mass a x := by
    simp only [mass,Pi.smul_apply,smul_eq_mul,← mul_sub,norm_mul,mul_inv,Finset.mul_sum]
  have ht : moment (c • a) (c • b) (c*x) = ‖c‖⁻¹ • c • moment a b x := by
    unfold moment
    rw [Finset.smul_sum,Finset.smul_sum]
    simp only [Pi.smul_apply,smul_eq_mul,← mul_sub,norm_mul,mul_inv]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul,← smul_eq_mul c,smul_comm (‖x - a i‖⁻¹) c]
    rfl
  rw [lift,lift,shift,shift,dif_neg hn,dif_neg hx,hm,ht,mul_inv,inv_inv,
    mul_smul,smul_comm ((mass a x)⁻¹) (‖c‖⁻¹),smul_inv_smul₀ (norm_ne_zero_iff.mpr hc),
    smul_comm ((mass a x)⁻¹) c,smul_eq_mul,mul_add]

end TeamLoci.Motion
end

-- The labels for repeated roots may be chosen arbitrarily.
noncomputable section
namespace TeamLoci
open Polynomial Set
open scoped Classical
variable {ι S : Type}

def rootsPoly [Fintype ι] (r : ι → ℂ) : Polynomial ℂ := ∏ i, (X - C (r i))

lemma root_coeff_aux {P : Polynomial ℂ} {Q : Polynomial ℝ}
    (h : ∀ k, ‖P.coeff k‖ ≤ Q.coeff k) (w : ℂ) (k : ℕ) :
    ‖(P * (X - C w)).coeff k‖ ≤ (Q * (X + C ‖w‖)).coeff k := by
  rw [mul_sub,mul_add,coeff_sub,coeff_add,coeff_mul_C,coeff_mul_C]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · cases k with
    | zero => simp
    | succ i =>
      rw [coeff_mul_X,coeff_mul_X]
      exact h i
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (h k) (norm_nonneg w)

lemma root_coeff_le (r : ι → ℂ) (s : Finset ι) :
    ∀ k, ‖(∏ i ∈ s, (X - C (r i))).coeff k‖ ≤ (∏ i ∈ s, (X + C ‖r i‖)).coeff k := by
  induction s using Finset.induction_on with
  | empty =>
    intro k
    cases k <;> simp [coeff_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,mul_comm,mul_comm (X + C ‖r i‖)]
    exact root_coeff_aux ih _

lemma eval_majorant {P Q : Polynomial ℂ} {H : Polynomial ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hh : ∀ k, ‖P.coeff k‖ ≤ H.coeff k)
    (h : ∀ k, ‖Q.coeff k - P.coeff k‖ ≤ δ * ‖P.coeff k‖)
    {z : ℂ} (hz : Q.eval z = 0) : ‖P.eval z‖ ≤ δ * H.eval ‖z‖ := by
  let m := (Q - P).natDegree + H.natDegree + 1
  have hm : (Q - P).natDegree < m := by unfold m; omega
  have hn : H.natDegree < m := by unfold m; omega
  have he : ‖P.eval z‖ = ‖(Q - P).eval z‖ := by rw [eval_sub,hz,zero_sub,norm_neg]
  rw [he,eval_eq_sum_range' hm,eval_eq_sum_range' hn,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul,norm_pow,coeff_sub,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((h i).trans (mul_le_mul_of_nonneg_left (hh i) hδ)) (by positivity)

variable [Fintype ι]

lemma prod_majorant {r : ι → ℂ} {Q : Polynomial ℂ} {δ : ℝ}
    (hδ : 0 ≤ δ)
    (h : ∀ k, ‖Q.coeff k - (rootsPoly r).coeff k‖ ≤
      δ ^ Fintype.card ι * ‖(rootsPoly r).coeff k‖)
    {z : ℂ} (hz : Q.eval z = 0) :
    ∏ i, ‖z - r i‖ ≤ ∏ i, δ * (‖z‖ + ‖r i‖) := by
  have he := eval_majorant (pow_nonneg hδ _) (root_coeff_le r Finset.univ) h hz
  simp only [eval_prod,eval_sub,eval_X,eval_C,eval_add,norm_prod] at he
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]
  exact he

lemma near_some_root [Nonempty ι] {r : ι → ℂ} {z : ℂ} {δ : ℝ}
    (hδ : 0 < δ)
    (h : ∏ i, ‖z - r i‖ ≤ ∏ i, δ * (‖z‖ + ‖r i‖)) :
    ∃ i, ‖z - r i‖ ≤ δ * (‖z‖ + ‖r i‖) := by
  by_contra! hn
  have hpos : ∀ i, 0 < δ * (‖z‖ + ‖r i‖) := by
    intro i
    have he : 0 ≤ δ * (‖z‖ + ‖r i‖) := by positivity
    exact mul_pos hδ ((he.trans_lt (hn i)).trans_le (norm_sub_le _ _))
  exact h.not_gt (Finset.prod_lt_prod_of_nonempty
    (fun i _ => hpos i) (fun i _ => hn i) Finset.univ_nonempty)

def rootRadius (ε : ℝ) (N : ℕ) : ℝ := ε / (32 * (N + 1))

lemma rootRadius_pos {ε : ℝ} (he : 0 < ε) (N : ℕ) : 0 < rootRadius ε N := by
  unfold rootRadius
  positivity

lemma rootRadius_le {ε : ℝ} (he : ε ≤ 1) (N : ℕ) : rootRadius ε N ≤ 1/2 := by
  unfold rootRadius
  rw [div_le_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) N]

lemma near_root_bound {z w : ℂ} {δ : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1/2)
    (h : ‖z - w‖ ≤ δ * (‖z‖ + ‖w‖)) : ‖z - w‖ ≤ 4 * δ * ‖z‖ := by
  have h1 : ‖w‖ - ‖z‖ ≤ ‖z - w‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le _ _
  have h2 := mul_le_mul_of_nonneg_left h1 hd
  have h3 := mul_le_mul_of_nonneg_right hu (norm_nonneg (z-w))
  linarith

lemma sample_bound {z w : ℂ} {D ε : ℝ} (N : ℕ) (he : 0 < ε)
    (he1 : ε ≤ 1) (hD : ε * ‖w‖ < D) (hz : ‖z-w‖ ≤ D) :
    4 * rootRadius ε N * ‖z‖ ≤ (D / (N + 1)) / 4 := by
  have hD0 : 0 < D := (mul_nonneg he.le (norm_nonneg _)).trans_lt hD
  have h1 : ‖z‖ ≤ D + ‖w‖ :=
    (norm_le_norm_sub_add z w).trans (add_le_add_left hz _)
  have h2 := mul_le_mul_of_nonneg_left h1 he.le
  have h3 := mul_le_mul_of_nonneg_right he1 hD0.le
  unfold rootRadius
  field_simp
  linarith

lemma sample_different {s z w r : ℂ} {δ i j : ℝ} (hd : 0 < δ)
    (hij : i+1 ≤ j) (hi : ‖z - s‖ = i * δ) (hj : ‖w - s‖ = j * δ)
    (hz : ‖z - r‖ ≤ δ/4) (hw : ‖w - r‖ ≤ δ/4) : False := by
  have h := norm_sub_norm_le (w - s) (z - s)
  rw [sub_sub_sub_cancel_right,hj,hi] at h
  have ht : ‖w - z‖ ≤ δ/4 + δ/4 := by
    rw [← sub_sub_sub_cancel_right w z r]
    exact norm_sub_le_of_le hw hz
  linarith [mul_le_mul_of_nonneg_right hij hd.le]

variable [TopologicalSpace S] [PreconnectedSpace S]

lemma sample_exists {z : S → ℂ} (hc : Continuous z) (s t : S) (N : ℕ)
    (i : Fin (N+1)) :
    ∃ u, ‖z u - z s‖ = (i.val : ℝ) * (‖z t - z s‖/(N+1)) ∧
      ‖z u - z s‖ ≤ ‖z t - z s‖ := by
  let D := ‖z t - z s‖
  have hD : 0 ≤ D := norm_nonneg _
  have h : (i.val : ℝ) * (D/(N+1)) ≤ D := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm D]
    have hi : (i.val : ℝ) ≤ N + 1 := by exact_mod_cast (le_of_lt i.isLt)
    exact mul_le_mul_of_nonneg_right hi hD
  obtain ⟨u,hu⟩ := intermediate_value_univ s t
    (show Continuous (fun u => ‖z u - z s‖) from (hc.sub continuous_const).norm)
    (show (i.val : ℝ) * (D/(N+1)) ∈ Icc ‖z s - z s‖ D from
      ⟨by rw [sub_self,norm_zero]; positivity,h⟩)
  exact ⟨u,hu,hu.trans_le h⟩

lemma relative_motion_cover (r : ι → ℂ) (z : S → ℂ) (s t : S)
    {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1)
    (hc : Continuous z)
    (hn : ∀ u, ∃ i, ‖z u - r i‖ ≤ 4 * rootRadius ε (Fintype.card ι) * ‖z u‖) :
    ‖z t - z s‖ ≤ ε * ‖z s‖ := by
  by_contra! hD
  let N := Fintype.card ι
  let δ := ‖z t - z s‖ / (N + 1)
  have hd : 0 < δ := div_pos ((mul_nonneg he.le (norm_nonneg _)).trans_lt hD) (by positivity)
  choose u hu hv using sample_exists hc s t N
  choose f hf using fun i => hn (u i)
  have hnear (i : Fin (N+1)) : ‖z (u i) - r (f i)‖ ≤ δ/4 :=
    (hf i).trans (sample_bound N he he1 hD (hv i))
  obtain ⟨i,j,hij,hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  have hn' (i j : Fin (N+1)) (h : i.val < j.val) (hf' : f i = f j) : False := by
    have h₁ := hnear i
    rw [hf'] at h₁
    have h₂ : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (Nat.succ_le_of_lt h)
    exact sample_different hd h₂ (hu i) (hu j) h₁ (hnear j)
  rcases lt_or_gt_of_ne ((Fin.ne_iff_vne _ _).mp hij) with h|h
  · exact hn' i j h hfij
  exact hn' j i h hfij.symm

theorem relative_root_motion [Nonempty ι] (r : ι → ℂ) (Q : S → Polynomial ℂ)
    (z : S → ℂ) (s t : S) {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1)
    (hc : Continuous z) (hz : ∀ u, (Q u).eval (z u) = 0)
    (hcoeff : ∀ u k, ‖(Q u).coeff k - (rootsPoly r).coeff k‖ ≤
      rootRadius ε (Fintype.card ι) ^ Fintype.card ι * ‖(rootsPoly r).coeff k‖) :
    ‖z t - z s‖ ≤ ε * ‖z s‖ := by
  apply relative_motion_cover r z s t he he1 hc
  intro u
  have hd := rootRadius_pos he (Fintype.card ι)
  obtain ⟨i,hi⟩ := near_some_root hd (prod_majorant hd.le (hcoeff u) (hz u))
  exact ⟨i,near_root_bound hd.le (rootRadius_le he1 _) hi⟩

def diffPoly (r : ι → ℂ) : Polynomial ℂ :=
  rootsPoly (fun p : ι × ι => r p.1 - r p.2)

theorem relative_difference_motion [Nonempty ι] (r : S → ι → ℂ)
    (s t : S) {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1)
    (hc : ∀ i, Continuous (fun u => r u i))
    (hcoeff : ∀ u k, ‖(diffPoly (r u)).coeff k - (diffPoly (r s)).coeff k‖ ≤
      rootRadius ε (Fintype.card (ι × ι)) ^ Fintype.card (ι × ι) *
        ‖(diffPoly (r s)).coeff k‖) :
    ∀ i j, ‖(r t i - r s i) - (r t j - r s j)‖ ≤ ε * ‖r s i - r s j‖ := by
  intro i j
  have hz (u : S) : (diffPoly (r u)).eval (r u i - r u j) = 0 := by
    rw [diffPoly,rootsPoly,eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (i,j))
    simp
  rw [show r t i - r s i - (r t j - r s j) = r t i - r t j - (r s i - r s j) from by abel]
  exact relative_root_motion (fun v : ι × ι => r s v.1 - r s v.2)
    (fun u => diffPoly (r u)) (fun u => r u i - r u j) s t he he1
    ((hc i).sub (hc j)) hz hcoeff

end TeamLoci
end

noncomputable section
namespace TeamLoci.Motion
open Set Filter Metric
open scoped Classical BigOperators Topology

variable {X S G I : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace S] [T2Space S] [PreconnectedSpace S]

-- The component of an ordered list of roots projects onto the whole base.
-- This avoids choosing continuous root labels over the base itself.
theorem component_onto [Finite G] (f : X → S) (h : Continuous f) (hs : Function.Surjective f)
    (act : G → X → X) (hc : ∀ g, Continuous (act g))
    (ho : ∀ x y, f x = f y ↔ ∃ g, act g x = y) (x : X) (s : S) :
    ∃ y ∈ connectedComponent x, f y = s := by
  have hi (U : Set X) (hu : IsClopen U) : IsClopen (f '' U) := by
    have he : f ⁻¹' (f '' U) = ⋃ g, act g ⁻¹' U := by
      ext a
      constructor
      · rintro ⟨b,hb,he⟩
        obtain ⟨g,hg⟩ := (ho a b).mp he.symm
        exact mem_iUnion.mpr ⟨g,show act g a ∈ U from hg.symm ▸ hb⟩
      intro ha
      obtain ⟨g,hg⟩ := mem_iUnion.mp ha
      exact ⟨act g a,hg,((ho _ _).mpr ⟨g,rfl⟩).symm⟩
    rw [← (h.isClosedMap.isQuotientMap h hs).isClopen_preimage,he]
    exact isClopen_iUnion_of_finite fun g => hu.preimage (hc g)
  let K : Set X := f ⁻¹' {s}
  have hk : IsCompact K := (isClosed_singleton.preimage h).isCompact
  suffices hp : (K ∩ connectedComponent x).Nonempty by
    obtain ⟨y,hy,hc'⟩ := hp
    exact ⟨y,hc',hy⟩
  rw [connectedComponent_eq_iInter_isClopen]
  apply hk.inter_iInter_nonempty _ (fun i => i.2.1.1)
  intro F
  let U : Set X := ⋂ i ∈ F, i.val
  have hu : IsClopen U := isClopen_biInter_finset fun i _ => i.2.1
  have hx : x ∈ U := mem_iInter₂.mpr fun i _ => i.2.2
  have hfull := (hi U hu).eq_univ ⟨_,x,hx,rfl⟩
  obtain ⟨y,hy,he⟩ : s ∈ f '' U := hfull.symm ▸ mem_univ s
  exact ⟨y,he,hy⟩

variable [Fintype I] [Nonempty I]

lemma match_at [Finite G] (f : X → S) (h : Continuous f) (hs : Function.Surjective f)
    (act : G → X → X) (hc : ∀ g, Continuous (act g))
    (ho : ∀ x y, f x = f y ↔ ∃ g, act g x = y)
    (r : X → I → ℂ) (hr : ∀ i, Continuous (fun x => r x i))
    (x : X) (s : S) {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1)
    (hcoeff : ∀ y k, ‖(diffPoly (r y)).coeff k - (diffPoly (r x)).coeff k‖ ≤
      rootRadius ε (Fintype.card (I × I)) ^ Fintype.card (I × I) *
        ‖(diffPoly (r x)).coeff k‖) :
    ∃ y, f y = s ∧ Bound (r x) (r y) ε := by
  obtain ⟨y,hy,hfy⟩ := component_onto f h hs act hc ho x s
  let : PreconnectedSpace (connectedComponent x) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_connectedComponent
  exact ⟨y,hfy,relative_difference_motion (fun w : connectedComponent x => r w.val)
    ⟨x,mem_connectedComponent⟩ ⟨y,hy⟩ he he1 (fun i => (hr i).comp continuous_subtype_val)
    (fun w => hcoeff w.val)⟩

end TeamLoci.Motion
end

noncomputable section
namespace TeamLoci.Motion
open Set Filter Metric
open scoped Classical BigOperators Topology
variable {I : Type} [Fintype I] {a b c : I → ℂ} {δ : ℝ}

omit [Fintype I] in
lemma differ_bound (hb : Bound a b δ) (hc : Bound a c δ) (i j : I) :
    ‖(b i - c i) - (b j - c j)‖ ≤ 2*δ*‖a i - a j‖ := by
  rw [show b i - c i - (b j - c j) =
    ((b i - a i) - (b j - a j)) - ((c i - a i) - (c j - a j)) by abel,
    mul_assoc,two_mul]
  exact norm_sub_le_of_le (hb i j) (hc i j)

omit [Fintype I] in
lemma short_edge (hb : Bound a b δ) (hd : δ ≤ 1/2) (i j : I) :
    ‖a i - a j‖ ≤ 2 * ‖b i - b j‖ := by
  have he : ‖a i - a j - (b i - b j)‖ ≤ δ * ‖a i - a j‖ := by
    rw [norm_sub_rev,show b i - b j - (a i - a j) = (b i - a i) - (b j - a j) by abel]
    exact hb i j
  linarith [norm_le_norm_sub_add (a i-a j) (b i-b j),mul_le_mul_of_nonneg_right hd (norm_nonneg (a i-a j))]

lemma chain_est (v : ℕ → ℂ) {K : ℝ} (h : ∀ k, ‖v (k+1) - v k‖ ≤ K) (m : ℕ) :
    ‖v m - v 0‖ ≤ m * K := by
  rw [← Finset.sum_range_sub v m]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => h i)).trans ?_)
  simp

lemma cancel_period (v : ℕ → ℂ) {m : ℕ} (hm : 0 < m) (he : v m = v 0)
    {K : ℝ} (h : ∀ k < m, ‖(v 0 - v 1) - (v k - v (k+1))‖ ≤ K) :
    ‖v 0 - v 1‖ ≤ K := by
  have ha := norm_sum_le (Finset.range m) (fun k => (v 0 - v 1) - (v k - v (k+1)))
  have ht := ha.trans (Finset.sum_le_sum (fun i hi => h i (Finset.mem_range.mp hi)))
  rw [Finset.sum_sub_distrib,Finset.sum_range_sub',he,sub_self,sub_zero,Finset.sum_const,
    Finset.card_range, nsmul_eq_mul,norm_mul,Complex.norm_natCast,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul] at ht
  exact le_of_mul_le_mul_left ht (by exact_mod_cast hm)

lemma unique (hb : Bound a b δ) (hc : Bound a c δ) (hd : 0 ≤ δ) (hs : δ ≤ 1/2)
    (hsmall : (Fintype.card (Equiv.Perm I) : ℝ) * (4 * δ) < 1)
    (e : Equiv.Perm I) (he : ∀ i, c i = b (e i)) : b = c := by
  let m := Fintype.card (Equiv.Perm I)
  let K := ‖b-c‖
  have hk : 0 ≤ K := norm_nonneg _
  have hi (i : I) : ‖(b-c) i‖ ≤ (m : ℝ) * (4*δ) * K := by
    let v := fun k : ℕ => b ((e ^ k) i)
    let w := fun k : ℕ => b ((e ^ k) i) - c ((e ^ k) i)
    have hw (k : ℕ) : w k = v k - v (k+1) := by
      simp only [v,w,pow_succ',Equiv.Perm.mul_apply,he]
    have step (k : ℕ) : ‖w (k+1) - w k‖ ≤ 4*δ*K := by
      let j := (e ^ k) i
      have hle : ‖b j - b (e j)‖ ≤ K := by
        rw [← he]
        exact norm_le_pi_norm (b-c) j
      have h1 : ‖a (e j) - a j‖ ≤ 2*K := by
        rw [norm_sub_rev]
        exact (short_edge hb hs j (e j)).trans (mul_le_mul_of_nonneg_left hle (by norm_num))
      simp only [w,pow_succ',Equiv.Perm.mul_apply]
      refine (differ_bound hb hc (e j) j).trans ?_
      exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2*δ)).trans (by ring_nf; exact le_rfl)
    have hv : v m = v 0 := by
      unfold v m
      rw [pow_card_eq_one,pow_zero]
    change ‖w 0‖ ≤ _
    rw [hw]
    apply cancel_period v (show 0 < m from Fintype.card_pos) hv
    intro k hkm
    rw [← hw,← hw,norm_sub_rev]
    refine (chain_est w step k).trans ?_
    rw [mul_assoc (m : ℝ)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkm.le) (by positivity)
  by_contra h
  have hp : 0 < K := norm_sub_pos_iff.mpr h
  exact (mul_lt_of_lt_one_left hp hsmall).not_ge
    ((pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (m : ℝ) * (4*δ) * K)).mpr hi)

end TeamLoci.Motion
end

noncomputable section
namespace TeamLoci.Motion
open Set Filter Metric
open scoped Classical BigOperators Topology
variable {I : Type} [Fintype I] [Nonempty I] {δ : ℝ}

omit [Fintype I] [Nonempty I] in
lemma bound_closed {Y : Type} [TopologicalSpace Y] {a b : Y → I → ℂ}
    (ha : Continuous a) (hb : Continuous b) (δ : ℝ) :
    IsClosed {y | Bound (a y) (b y) δ} := by
  simp only [Bound,ofPred_forall]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro j
  exact isClosed_le (((((continuous_apply i).comp hb).sub ((continuous_apply i).comp ha)).sub
    (((continuous_apply j).comp hb).sub ((continuous_apply j).comp ha))).norm)
    (continuous_const.mul ((((continuous_apply i).comp ha).sub ((continuous_apply j).comp ha)).norm))

def Tiny (I : Type) [Fintype I] (δ : ℝ) : Prop :=
  0 < δ ∧ δ ≤ 1/2 ∧ (Fintype.card (Equiv.Perm I) : ℝ) * (4*δ) < 1

omit [Nonempty I] in
lemma same_lift {a b c d : I → ℂ} (he : Tiny I δ)
    (h : Bound a b δ) (h' : Bound c d δ)
    (p : ∃ e : Equiv.Perm I, c = a ∘ e)
    (q : ∃ e : Equiv.Perm I, d = b ∘ e) (z : ℂ) :
    lift c d z = lift a b z := by
  obtain ⟨e,rfl⟩ := p
  obtain ⟨g,rfl⟩ := q
  have hh : Bound (a ∘ e) (b ∘ e) δ := fun i j => h (e i) (e j)
  have heq : b ∘ e = b ∘ g := unique hh h' he.1.le he.2.1 he.2.2 (g.trans e.symm)
    (fun i => by simp)
  rw [← heq,reindex h]

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]

lemma continuous_on_compact [CompactSpace Y] (A B : Y → (I → ℂ) → Prop)
    (hA : IsCompact {p : Y × (I → ℂ) | A p.1 p.2})
    (hB : IsCompact {p : Y × (I → ℂ) | B p.1 p.2})
    {z : Y → ℂ} (hz : Continuous z) (hd : 0 ≤ δ)
    (m : ∀ y, ∃ a b, A y a ∧ B y b ∧ Bound a b δ)
    (f : Y → ℂ) (hf : ∀ y a b, A y a → B y b → Bound a b δ → f y = lift a b (z y)) :
    Continuous f := by
  let X := Y × (I → ℂ)
  let U : Set (X × X) := {w | A w.1.1 w.1.2 ∧ B w.2.1 w.2.2}
  let W : Set (X × X) := U ∩ {w | w.1.1 = w.2.1} ∩ {w | Bound w.1.2 w.2.2 δ}
  have hU : IsCompact U := hA.prod hB
  have hW : IsCompact W := (hU.inter_right (isClosed_eq continuous_fst.fst
    continuous_snd.fst)).inter_right (bound_closed continuous_fst.snd continuous_snd.snd _)
  let : CompactSpace W := isCompact_iff_compactSpace.mp hW
  let g : W → Y := fun w => w.val.1.1
  have hg : Continuous g := continuous_subtype_val.fst.fst
  have hs : Function.Surjective g := by
    intro y
    obtain ⟨a,b,ha,hb,h⟩ := m y
    exact ⟨⟨((y,a),(y,b)),⟨⟨ha,hb⟩,rfl⟩,h⟩,rfl⟩
  apply (hg.isClosedMap.isQuotientMap hg hs).continuous_iff.mpr
  have eq : f ∘ g = fun w : W => lift w.val.1.2 w.val.2.2 (z (g w)) := by
    funext w
    exact hf _ _ _ w.property.1.1.1
      (show B w.val.1.1 w.val.2.2 from w.property.1.2.symm ▸ w.property.1.1.2) w.property.2
  rw [eq]
  exact lift_cont (fun i => (continuous_apply i).comp continuous_subtype_val.fst.snd)
    (fun i => (continuous_apply i).comp continuous_subtype_val.snd.snd)
    (hz.comp hg) hd (fun w => w.property.2)

omit [T2Space Y] in
lemma along_compacts [LocallyCompactSpace Y] {f : Y → ℂ}
    (h : ∀ K : Set Y, IsCompact K → Continuous (fun y : K => f y.val)) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro y
  obtain ⟨K,hK,hc⟩ := exists_compact_mem_nhds y
  exact (continuousOn_iff_continuous_domRestrict.mpr (h K hK)).continuousAt hc

end TeamLoci.Motion
end

noncomputable section
namespace TeamLoci
open Polynomial
open scoped Classical
variable {R K ι σ : Type} [CommRing R] [CommRing K] [Fintype ι]

def differenceResultant (P : Polynomial R) (n : ℕ) : Polynomial R :=
  resultant (P.map C) ((P.map C).comp (X + C X)) n n

lemma differenceResultant_map (P : Polynomial R) (n : ℕ) (f : R →+* K) :
    (differenceResultant P n).map f = differenceResultant (P.map f) n := by
  have he : (mapRingHom f).comp (C : R →+* Polynomial R) = C.comp f := by
    apply RingHom.ext
    intro a
    exact Polynomial.map_C f
  unfold differenceResultant
  change mapRingHom f _ = _
  rw [← resultant_map_map,map_comp,map_map,he,map_map,Polynomial.map_add,
    Polynomial.map_X,Polynomial.map_C]
  change _ = resultant _ ((Polynomial.map _ P).comp (X + C X)) _ _
  rw [show mapRingHom f X = X from Polynomial.map_X f]

lemma roots_shift (r : ι → ℂ) :
    ((rootsPoly r).map C).comp (X + C X) =
      ∏ i, (X + C (X - C (r i))) := by
  rw [rootsPoly,Polynomial.map_prod,Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,sub_comp,X_comp,C_comp,
    _root_.map_sub C,add_sub_assoc]

lemma resultant_factor (a : ι → R) (Q : Polynomial R) (n : ℕ)
    (hq : Q.natDegree ≤ n) [Nontrivial R] :
    resultant (∏ i, (X - C (a i))) Q (Fintype.card ι) n = ∏ i, Q.eval (a i) := by
  have hdeg : (∏ i, (X - C (a i))).natDegree = Fintype.card ι := by
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp
  have hne : ∏ i, (X - C (a i)).leadingCoeff ≠ 0 := by
    simp only [(monic_X_sub_C _).leadingCoeff,Finset.prod_const_one]
    exact one_ne_zero
  rw [← hdeg,resultant_prod_left _ _ _ _ hne hq]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [natDegree_X_sub_C,resultant_X_sub_C_left _ _ _ hq]

theorem differenceResultant_roots (r : ι → ℂ) :
    differenceResultant (rootsPoly r) (Fintype.card ι) = diffPoly r := by
  have hdeg : (∏ i, (X + C (X - C (r i)))).natDegree ≤ Fintype.card ι := by
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_add_C _)]
    simp only [natDegree_X_add_C,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,le_refl]
  have hf : (rootsPoly r).map C = ∏ i, (X - C (C (r i))) := by
    rw [rootsPoly,Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  rw [differenceResultant,roots_shift,hf]
  rw [resultant_factor (fun i => C (r i)) _ _ hdeg,diffPoly,rootsPoly,Fintype.prod_prod_type,Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [eval_add,eval_X,eval_C,_root_.map_sub C]
  abel

theorem diffPoly_coeff (P : Polynomial (MvPolynomial σ ℂ)) (r : ι → ℂ)
    (v : σ → ℂ) (he : P.map (MvPolynomial.eval v) = rootsPoly r) (k : ℕ) :
    MvPolynomial.eval v ((differenceResultant P (Fintype.card ι)).coeff k) =
      (diffPoly r).coeff k := by
  rw [← Polynomial.coeff_map,differenceResultant_map,he,differenceResultant_roots]

end TeamLoci
end

noncomputable section
namespace TeamLoci
open Polynomial
open scoped Classical
variable {S σ ι : Type} [TopologicalSpace S] [PreconnectedSpace S]
variable [Fintype ι]

lemma diffPoly_deg (r : ι → ℂ) : (diffPoly r).natDegree = Fintype.card (ι × ι) := by
  rw [diffPoly,rootsPoly,natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one]

def diffTests (P : Polynomial (MvPolynomial σ ℂ)) (n : ℕ) (k : ℕ) :=
  (differenceResultant P n).coeff k

theorem finite_difference_motion [Nonempty ι] (P : Polynomial (MvPolynomial σ ℂ))
    (v : S → σ → ℂ) (r : S → ι → ℂ)
    (hfactor : ∀ u, P.map (MvPolynomial.eval (v u)) = rootsPoly (r u))
    (s t : S) {ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1)
    (hc : ∀ i, Continuous (fun u => r u i))
    (hcoeff : ∀ u k, k ≤ Fintype.card (ι × ι) →
      ‖MvPolynomial.eval (v u) (diffTests P (Fintype.card ι) k) -
        MvPolynomial.eval (v s) (diffTests P (Fintype.card ι) k)‖ ≤
      rootRadius ε (Fintype.card (ι × ι)) ^ Fintype.card (ι × ι) *
        ‖MvPolynomial.eval (v s) (diffTests P (Fintype.card ι) k)‖) :
    ∀ i j, ‖(r t i - r s i) - (r t j - r s j)‖ ≤ ε * ‖r s i - r s j‖ := by
  apply relative_difference_motion r s t he he1 hc
  intro u k
  rcases le_or_gt k (Fintype.card (ι × ι)) with hk|hk
  · rw [← diffPoly_coeff P _ _ (hfactor u),← diffPoly_coeff P _ _ (hfactor s)]
    exact hcoeff u k hk
  have hz (w : S) : (diffPoly (r w)).coeff k = 0 :=
    coeff_eq_zero_of_natDegree_lt (by rwa [diffPoly_deg])
  rw [hz u,hz s,sub_self,norm_zero,mul_zero]

end TeamLoci
end

noncomputable section
namespace TeamLoci
open Polynomial
open scoped Classical

variable {A S ι : Type}

def Labels (d : A → ℕ) (q : S → A → Polynomial ℂ) (s : S)
    (r : (Σ a, Fin (d a)) → ℂ) : Prop :=
  ∀ a, q s a = rootsPoly (fun i : Fin (d a) => r ⟨a,i⟩)

lemma rootsPoly_exists {n : ℕ} {p : Polynomial ℂ} (hm : p.Monic)
    (hd : p.natDegree = n) : ∃ r : Fin n → ℂ, p = rootsPoly r := by
  have hs := IsAlgClosed.splits p
  let e := Fintype.equivFinOfCardEq ((Multiset.card_coe p.roots).trans
    (hs.natDegree_eq_card_roots.symm.trans hd))
  refine ⟨fun i => (e.symm i).1, ?_⟩
  calc
    p = (p.roots.map (fun x => X - C x)).prod := hs.eq_prod_roots_of_monic hm
    _ = ∏ x : p.roots, (X - C x.1) := by
      rw [Finset.prod_eq_multiset_prod]
      exact congrArg Multiset.prod (Multiset.map_univ p.roots (fun x => X - C x)).symm
    _ = _ := (e.symm.prod_comp (fun x => X - C x.1)).symm

lemma rootsPoly_multiset [Fintype ι] (r : ι → ℂ) :
    (rootsPoly r).roots = Finset.univ.val.map r := by
  unfold rootsPoly
  rw [roots_prod _ _ (Finset.prod_ne_zero_iff.mpr (fun i _ => X_sub_C_ne_zero _))]
  simp_rw [roots_X_sub_C]
  exact Multiset.bind_singleton _ _

lemma rootsPoly_perm [Fintype ι] {r w : ι → ℂ} (h : rootsPoly r = rootsPoly w) :
    ∃ e : Equiv.Perm ι, w = r ∘ e := by
  have he := congrArg Polynomial.roots h
  rw [rootsPoly_multiset,rootsPoly_multiset] at he
  have hcard (z : ℂ) : Fintype.card {i // w i = z} = Fintype.card {i // r i = z} := by
    have hh := congrArg (Multiset.count z) he
    rw [Multiset.count_map,Multiset.count_map] at hh
    rw [Fintype.card_subtype,Fintype.card_subtype]
    simp_rw [show ∀ y : ℂ, z = y ↔ y = z from fun _ => eq_comm] at hh
    exact hh.symm
  let e := fun z => Fintype.equivOfCardEq (hcard z)
  refine ⟨(Equiv.sigmaFiberEquiv w).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv r)), ?_⟩
  funext i
  exact (e (w i) ⟨i,rfl⟩).2.symm

variable {d : A → ℕ} {q : S → A → Polynomial ℂ}
  {s : S} {r w : (Σ a, Fin (d a)) → ℂ}

theorem labels_exist (hm : ∀ s a, (q s a).Monic)
    (hd : ∀ s a, (q s a).natDegree = d a) (s : S) :
    ∃ r, Labels d q s r := by
  choose g hg using fun a => rootsPoly_exists (hm s a) (hd s a)
  exact ⟨fun j => g j.1 j.2,hg⟩

theorem Labels.perm (hr : Labels d q s r) (hw : Labels d q s w) :
    ∃ e : Equiv.Perm (Σ a, Fin (d a)), (∀ i, (e i).1 = i.1) ∧ w = r ∘ e := by
  choose e he using fun a => rootsPoly_perm ((hr a).symm.trans (hw a))
  refine ⟨Equiv.sigmaCongrRight e, fun _ => rfl, ?_⟩
  funext i
  exact congrFun (he i.1) i.2

lemma perm_fiber (e : Equiv.Perm (Σ a, Fin (d a))) (he : ∀ i, (e i).1 = i.1)
    (a : A) : ∃ g : Equiv.Perm (Fin (d a)), ∀ i, e ⟨a,i⟩ = ⟨a,g i⟩ := by
  have hex (i : Fin (d a)) : ∃ j : Fin (d a), e ⟨a,i⟩ = ⟨a,j⟩ := by
    have hh : (e ⟨a,i⟩).1 = a := he _
    generalize e ⟨a,i⟩ = x at *
    rcases x with ⟨b,j⟩
    change b = a at hh
    subst b
    exact ⟨j,rfl⟩
  choose g hg using hex
  have hinj : Function.Injective g := by
    intro i j hij
    have h : e ⟨a,i⟩ = e ⟨a,j⟩ := by rw [hg,hg,hij]
    exact Sigma.mk.inj_iff.mp (e.injective h) |>.2 |> eq_of_heq
  exact ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj,rfl⟩),hg⟩

theorem Labels.permute (hr : Labels d q s r) (e : Equiv.Perm (Σ a, Fin (d a)))
    (he : ∀ i, (e i).1 = i.1) : Labels d q s (r ∘ e) := by
  intro a
  obtain ⟨g,hg⟩ := perm_fiber e he a
  rw [hr a,rootsPoly,rootsPoly]
  symm
  apply Fintype.prod_equiv g
  intro i
  simp only [Function.comp_apply,hg]

theorem Labels.prod [Fintype A] (hr : Labels d q s r) :
    (∏ a, q s a) = rootsPoly r := by
  rw [rootsPoly,Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun a _ => hr a

end TeamLoci
end

noncomputable section
namespace TeamLoci
open Polynomial Set
open scoped Classical NNReal

variable {A S ι : Type} [TopologicalSpace S]

lemma rootsPoly_coeff_cont_aux (g : S → ι → ℂ)
    (hc : ∀ i, Continuous (fun s => g s i)) (t : Finset ι) :
    ∀ k, Continuous (fun s => (∏ i ∈ t, (X - C (g s i))).coeff k) := by
  induction t using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.prod_empty]
    exact continuous_const
  | @insert i t hi ih =>
    intro k
    simp only [Finset.prod_insert hi,mul_comm (X - _),mul_sub,coeff_sub,coeff_mul_C]
    cases k with
    | zero =>
      simp only [coeff_mul_X_zero]
      exact continuous_const.sub ((ih 0).mul (hc i))
    | succ k =>
      simp only [coeff_mul_X]
      exact (ih k).sub ((ih _).mul (hc i))

lemma rootsPoly_coeff_cont [Fintype ι] (g : S → ι → ℂ)
    (hc : ∀ i, Continuous (fun s => g s i)) (k : ℕ) :
    Continuous (fun s => (rootsPoly (g s)).coeff k) :=
  rootsPoly_coeff_cont_aux g hc Finset.univ k

variable {q : S → A → Polynomial ℂ}

lemma labels_closed (d : A → ℕ) (hc : ∀ a k, Continuous (fun s => (q s a).coeff k)) :
    IsClosed {p : S × ((Σ a, Fin (d a)) → ℂ) | Labels d q p.1 p.2} := by
  have he : ∀ p v : Polynomial ℂ, p = v ↔ ∀ k, p.coeff k = v.coeff k :=
    fun _ _ => ⟨fun h k => by rw [h], Polynomial.ext⟩
  simp only [Labels,he,ofPred_forall]
  apply isClosed_iInter
  intro a
  apply isClosed_iInter
  intro k
  refine isClosed_eq ((hc a k).comp continuous_fst) ?_
  exact rootsPoly_coeff_cont (fun p : S × ((Σ a, Fin (d a)) → ℂ) =>
    fun i : Fin (d a) => p.2 ⟨a,i⟩) (fun i => (continuous_apply _).comp continuous_snd) k

lemma root_bound_labels {n : ℕ} {p : Polynomial ℂ} (r : Fin n → ℂ)
    (hr : p = rootsPoly r) (B : ℕ → ℝ≥0) (hb : ∀ k, ‖p.coeff k‖₊ ≤ B k) (i : Fin n) :
    ‖r i‖₊ ≤ (Finset.range n).sup B + 1 := by
  have hm : p.Monic := by
    rw [hr,rootsPoly]
    exact monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hd : p.natDegree = n := by
    rw [hr,rootsPoly,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp
  have hz : p.IsRoot (r i) := by
    rw [Polynomial.IsRoot.def,hr,rootsPoly,eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp
  refine (hz.norm_lt_cauchyBound hm.ne_zero).le.trans ?_
  rw [cauchyBound,hm.leadingCoeff,nnnorm_one,div_one,hd]
  exact add_le_add_left (Finset.sup_le fun k hk =>
    (hb k).trans (Finset.le_sup hk)) _

theorem labels_compact [CompactSpace S] (d : A → ℕ)
    (hc : ∀ a k, Continuous (fun s => (q s a).coeff k)) :
    IsCompact {p : S × ((Σ a, Fin (d a)) → ℂ) | Labels d q p.1 p.2} := by
  choose B hB using fun a k => isCompact_univ.bddAbove_image (hc a k).nnnorm.continuousOn
  let R := fun a => (Finset.range (d a)).sup (B a) + 1
  let balls := fun j : (Σ a, Fin (d a)) => Metric.closedBall (0 : ℂ) (R j.1 : ℝ)
  have hball : IsCompact {r : (Σ a, Fin (d a)) → ℂ | ∀ j, r j ∈ balls j} :=
    isCompact_pi_infinite (fun _ => isCompact_closedBall _ _)
  apply (isCompact_univ.prod hball).of_isClosed_subset (labels_closed d hc)
  rintro ⟨s,r⟩ hr
  refine ⟨mem_univ _, ?_⟩
  rintro ⟨a,i⟩
  change r ⟨a,i⟩ ∈ Metric.closedBall 0 (R a : ℝ)
  rw [Metric.mem_closedBall,dist_zero_right]
  exact NNReal.coe_le_coe.mpr (root_bound_labels _ (hr a) (B a)
    (fun k => hB a k ⟨s,mem_univ _,rfl⟩) i)

end TeamLoci
end

noncomputable section
namespace TeamLoci.Motion
open Set Filter Metric Polynomial
open scoped Classical BigOperators Topology
variable {S A : Type} [Fintype A] [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [PreconnectedSpace S] {d : A → ℕ} [Nonempty (Σ a, Fin (d a))]
    {q : S → A → Polynomial ℂ} {δ : ℝ}

abbrev Idx (d : A → ℕ) := Σ a, Fin (d a)

def disc (d : A → ℕ) (q : A → Polynomial ℂ) :=
  differenceResultant (∏ a, q a) (Fintype.card (Idx d))

def tol (d : A → ℕ) (δ : ℝ) :=
  rootRadius δ (Fintype.card (Idx d × Idx d)) ^ Fintype.card (Idx d × Idx d)

omit [CompactSpace S] in
lemma find_matching (hm : ∀ s a, (q s a).Monic) (hd : ∀ s a, (q s a).natDegree = d a)
    (hk : IsCompact {p : S × (Idx d → ℂ) | Labels d q p.1 p.2})
    (hδ : Tiny (Idx d) δ) (s t : S)
    (hdisc : ∀ u k, ‖(disc d (q u)).coeff k - (disc d (q s)).coeff k‖ ≤
      tol d δ * ‖(disc d (q s)).coeff k‖) :
    ∃ a b, Labels d q s a ∧ Labels d q t b ∧ Bound a b δ := by
  let U := {p : S × (Idx d → ℂ) | Labels d q p.1 p.2}
  let : CompactSpace U := isCompact_iff_compactSpace.mp hk
  let G := {e : Equiv.Perm (Idx d) // ∀ i, (e i).1 = i.1}
  let f : U → S := fun x => x.val.1
  let r : U → Idx d → ℂ := fun x => x.val.2
  let act : G → U → U := fun e x => ⟨(f x, r x ∘ e.val),Labels.permute x.property e.val e.property⟩
  have hc (e : G) : Continuous (act e) := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk continuous_subtype_val.fst
    exact continuous_pi fun i => (continuous_apply (e.val i)).comp (show Continuous r from continuous_subtype_val.snd)
  have ho (x y : U) : f x = f y ↔ ∃ g, act g x = y := by
    constructor
    · intro he
      have hy : Labels d q (f x) (r y) := he.symm ▸ (show Labels d q (f y) (r y) from y.property)
      obtain ⟨e,hp,h⟩ := Labels.perm (show Labels d q (f x) (r x) from x.property) hy
      exact ⟨⟨e,hp⟩,Subtype.ext (Prod.ext he h.symm)⟩
    rintro ⟨g,rfl⟩
    rfl
  have hs : Function.Surjective f := by
    intro u
    obtain ⟨a,ha⟩ := labels_exist hm hd u
    exact ⟨⟨(u,a),ha⟩,rfl⟩
  have eq (u : U) : diffPoly (r u) = disc d (q (f u)) := by
    rw [disc,(show Labels d q (f u) (r u) from u.property).prod,differenceResultant_roots]
  obtain ⟨x,rfl⟩ := hs s
  obtain ⟨y,rfl,hy⟩ := match_at f continuous_subtype_val.fst hs act hc ho r
    (fun i => (continuous_apply i).comp continuous_subtype_val.snd) x t hδ.1
    (hδ.2.1.trans (by norm_num)) (fun u k => by rw [eq,eq]; exact hdisc (f u) k)
  exact ⟨r x,r y,x.property,y.property,hy⟩

end TeamLoci.Motion
end

noncomputable section
namespace TeamLoci.Motion
open Set Filter Metric Polynomial
open scoped Classical BigOperators Topology
variable {S A Y : Type} [Fintype A] [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [PreconnectedSpace S] {d : A → ℕ} [Nonempty (Idx d)]
    [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    {q : S → Y → A → Polynomial ℂ} {δ : ℝ}

def Good (d : A → ℕ) (δ : ℝ) (q : S → Y → A → Polynomial ℂ)
    (s t : S) (y : Y) (a b : Idx d → ℂ) : Prop :=
  Labels d (fun u => q u y) s a ∧ Labels d (fun u => q u y) t b ∧ Bound a b δ

lemma interpolate (hm : ∀ s y a, (q s y a).Monic) (hd : ∀ s y a, (q s y a).natDegree = d a)
    (hc : ∀ a k, Continuous (fun w : S × Y => (q w.1 w.2 a).coeff k))
    (hδ : Tiny (Idx d) δ) (s : S)
    (hdisc : ∀ y u k, ‖(disc d (q u y)).coeff k - (disc d (q s y)).coeff k‖ ≤
      tol d δ * ‖(disc d (q s y)).coeff k‖)
    {z : Y → ℂ} (hz : Continuous z) :
    ∃ f : S × Y → ℂ, Continuous f ∧
      (∀ t y, ∃ a b, Good d δ q s t y a b) ∧
      (∀ t y a b, Good d δ q s t y a b → f (t,y) = lift a b (z y)) := by
  have hex (t : S) (y : Y) : ∃ a b, Good d δ q s t y a b := by
    apply find_matching (q := fun u => q u y) (fun u => hm u y) (fun u => hd u y) _ hδ s t (hdisc y)
    exact labels_compact d (fun a k => (hc a k).comp (continuous_id.prodMk continuous_const))
  choose a b hab using (fun t y => hex t y)
  let f := fun w : S × Y => lift (a w.1 w.2) (b w.1 w.2) (z w.2)
  have hspec (t : S) (y : Y) (r w : Idx d → ℂ) (h : Good d δ q s t y r w) :
      f (t,y) = lift r w (z y) := by
    obtain ⟨e,_,he⟩ := h.1.perm (hab t y).1
    obtain ⟨g,_,hg⟩ := h.2.1.perm (hab t y).2.1
    exact same_lift hδ h.2.2 (hab t y).2.2 ⟨e,he⟩ ⟨g,hg⟩ _
  refine ⟨f,along_compacts ?_,hex,hspec⟩
  intro K hK
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let p := fun w : K => q s w.val.2
  let r := fun w : K => q w.val.1 w.val.2
  have hp (i : A) (k : ℕ) : Continuous (fun w : K => (p w i).coeff k) :=
    (hc i k).comp (continuous_const.prodMk continuous_subtype_val.snd)
  have hr (i : A) (k : ℕ) : Continuous (fun w : K => (r w i).coeff k) :=
    (hc i k).comp continuous_subtype_val
  exact continuous_on_compact (Labels d p) (Labels d r) (labels_compact d hp)
    (labels_compact d hr) (hz.comp continuous_subtype_val.snd) hδ.1.le
    (fun w => hex w.val.1 w.val.2) _ (fun w i j hi hj h => hspec _ _ i j ⟨hi,hj,h⟩)

end TeamLoci.Motion
end

noncomputable section
namespace TeamLoci
open Polynomial
open scoped Classical

variable {A S ι σ : Type} {d : A → ℕ} {q : S → A → Polynomial ℂ}
  {r : (Σ a, Fin (d a)) → ℂ} {s t : S} {c : ℂ}

lemma rootsPoly_scale_aux (r : ι → ℂ) (c : ℂ) (u : Finset ι) :
    (∏ i ∈ u, (X - C ((c • r) i))) = (∏ i ∈ u, (X - C (r i))).scaleRoots c := by
  induction u using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.prod_empty,one_scaleRoots]
  | @insert i u hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,ih,mul_scaleRoots_of_noZeroDivisors]
    congr 1
    rw [sub_eq_add_neg,sub_eq_add_neg,← _root_.map_neg C,← _root_.map_neg C,
      X_add_C_scaleRoots,neg_mul,mul_comm (r i) c,Pi.smul_apply,smul_eq_mul]

lemma rootsPoly_scale [Fintype ι] (r : ι → ℂ) (c : ℂ) :
    rootsPoly (c • r) = (rootsPoly r).scaleRoots c :=
  rootsPoly_scale_aux r c Finset.univ

lemma diffPoly_scale [Fintype ι] (r : ι → ℂ) (c : ℂ) (k : ℕ) :
    (diffPoly (c • r)).coeff k =
      c ^ (Fintype.card (ι × ι) - k) * (diffPoly r).coeff k := by
  have hh : diffPoly (c • r) = (diffPoly r).scaleRoots c := by
    rw [diffPoly,diffPoly,← rootsPoly_scale]
    congr 1
    funext p
    simp only [Pi.smul_apply,smul_sub]
  rw [hh,coeff_scaleRoots,diffPoly_deg,mul_comm]

lemma rootsPoly_scale_of_eval {n : ℕ} {f g : Polynomial ℂ} (r : Fin n → ℂ)
    (hr : g = rootsPoly r) (hc : c ≠ 0) (h : ∀ x, f.eval (c*x) = c ^ n * g.eval x) :
    f = rootsPoly (c • r) := by
  have hd : g.natDegree = n := by
    rw [hr,rootsPoly,natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp
  rw [rootsPoly_scale,← hr]
  apply Polynomial.funext
  intro y
  obtain ⟨x,rfl⟩ : ∃ x, c * x = y := ⟨y/c,mul_div_cancel₀ y hc⟩
  rw [scaleRoots_eval_mul,h,hd]

theorem Labels.scale (hr : Labels d q s r) (hc : c ≠ 0)
    (h : ∀ a x, (q t a).eval (c*x) = c ^ d a * (q s a).eval x) :
    Labels d q t (c • r) := by
  intro a
  exact rootsPoly_scale_of_eval _ (hr a) hc (h a)

variable [Fintype A]

lemma disc_scale_of_labels {f g : A → Polynomial ℂ}
    (hr : ∀ a, g a = rootsPoly (fun i : Fin (d a) => r ⟨a,i⟩))
    (hr' : ∀ a, f a = rootsPoly (fun i : Fin (d a) => (c • r) ⟨a,i⟩))
    (k : ℕ) :
    (differenceResultant (∏ a, f a) (Fintype.card (Σ a, Fin (d a)))).coeff k =
      c ^ (Fintype.card ((Σ a, Fin (d a)) × (Σ a, Fin (d a))) - k) *
      (differenceResultant (∏ a, g a) (Fintype.card (Σ a, Fin (d a)))).coeff k := by
  have h₁ : Labels d (fun _ : Unit => g) () r := hr
  have h₂ : Labels d (fun _ : Unit => f) () (c • r) := hr'
  rw [h₁.prod,h₂.prod,differenceResultant_roots,differenceResultant_roots,diffPoly_scale]

theorem disc_scale (d : A → ℕ) (f g : A → Polynomial ℂ) (hm : ∀ a, (g a).Monic)
    (hd : ∀ a, (g a).natDegree = d a) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ a x, (f a).eval (c*x) = c ^ d a * (g a).eval x) (k : ℕ) :
    (differenceResultant (∏ a, f a) (Fintype.card (Σ a, Fin (d a)))).coeff k =
      c ^ (Fintype.card ((Σ a, Fin (d a)) × (Σ a, Fin (d a))) - k) *
      (differenceResultant (∏ a, g a) (Fintype.card (Σ a, Fin (d a)))).coeff k := by
  obtain ⟨r,hr⟩ := labels_exist (q := fun _ : Unit => g) (fun _ => hm) (fun _ => hd) ()
  exact disc_scale_of_labels (d := d) (r := r) (c := c) hr
    (fun a => rootsPoly_scale_of_eval _ (hr a) hc (h a)) k

lemma differenceResultant_C_mul (p : Polynomial ℂ) (c : ℂ) (N : ℕ) :
    differenceResultant (C c * p) N = C (c ^ (2*N)) * differenceResultant p N := by
  rw [differenceResultant,Polynomial.map_mul,Polynomial.map_C,mul_comp,C_comp,
    resultant_C_mul_left,resultant_C_mul_right,differenceResultant,← mul_assoc,
    ← pow_add,← _root_.map_pow,two_mul]

theorem disc_specialize (P : A → Polynomial (MvPolynomial σ ℂ))
    (v : σ → ℂ) (L : A → ℂ) (q : A → Polynomial ℂ)
    (h : ∀ a, (P a).map (MvPolynomial.eval v) = C (L a) * q a) (N k : ℕ) :
    MvPolynomial.eval v ((differenceResultant (∏ a, P a) N).coeff k) =
      (∏ a, L a) ^ (2*N) * (differenceResultant (∏ a, q a) N).coeff k := by
  have hp : (∏ a, P a).map (MvPolynomial.eval v) = C (∏ a, L a) * ∏ a, q a := by
    rw [Polynomial.map_prod,_root_.map_prod C,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ => h a
  rw [← Polynomial.coeff_map,differenceResultant_map,hp,differenceResultant_C_mul,coeff_C_mul]

end TeamLoci
end

noncomputable section
namespace TeamLoci.Motion
open Set Filter
open scoped Classical Topology

lemma prod_rel {I : Type} (s : Finset I) (u v : I → ℂ) {η : ℝ}
    (hη : 0 ≤ η) (h : ∀ i, ‖v i - u i‖ ≤ η * ‖u i‖) :
    ‖∏ i ∈ s, v i - ∏ i ∈ s, u i‖ ≤ ((1+η)^s.card-1) * ‖∏ i ∈ s, u i‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hmem ih =>
    rw [Finset.prod_insert hmem,Finset.prod_insert hmem,Finset.card_insert_of_notMem hmem]
    have hv : ‖v i‖ ≤ (1+η)*‖u i‖ := by
      rw [add_mul,one_mul,add_comm]
      exact (norm_le_norm_sub_add _ _).trans (add_le_add_left (h i) _)
    let V := ∏ j ∈ s, v j
    let U := ∏ j ∈ s, u j
    rw [show v i * V - u i * U = v i * (V-U) + (v i-u i)*U by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_mul]
    refine (add_le_add (mul_le_mul hv ih (norm_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_right (h i) (norm_nonneg _))).trans ?_
    dsimp [U,V]
    rw [pow_succ]
    exact le_of_eq (by ring)

lemma prod_rel_tol (A : Type) [Fintype A] {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ x y : A → ℂ, (∀ i, ‖y i - x i‖ ≤ η * ‖x i‖) →
      ‖∏ i, y i - ∏ i, x i‖ ≤ ε * ‖∏ i, x i‖ := by
  have ht : Tendsto (fun η : ℝ => (1+η)^Fintype.card A - 1) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun η : ℝ => (1+η)^Fintype.card A - 1) := by fun_prop
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using hc.tendsto 0
  obtain ⟨η,hη,hη'⟩ := (eventually_mem_nhdsWithin.and (ht.eventually_le_const he)).exists
  refine ⟨η,hη,fun x y h => ?_⟩
  exact (prod_rel Finset.univ x y (le_of_lt hη) h).trans
    (mul_le_mul_of_nonneg_right hη' (norm_nonneg _))

lemma pow_rel_tol (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ x y : ℂ, ‖y-x‖ ≤ η * ‖x‖ → ‖y^n-x^n‖ ≤ ε * ‖x^n‖ := by
  obtain ⟨η,hη,h⟩ := prod_rel_tol (Fin n) he
  refine ⟨η,hη,fun x y hxy => ?_⟩
  simpa using h (fun _ => x) (fun _ => y) (fun _ => hxy)

lemma pow_prod_rel_tol (A : Type) [Fintype A] (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ x y : A → ℂ, (∀ i, ‖y i - x i‖ ≤ η * ‖x i‖) →
      ‖(∏ i, y i)^n - (∏ i, x i)^n‖ ≤ ε * ‖(∏ i, x i)^n‖ := by
  obtain ⟨ζ,hζ,h₁⟩ := pow_rel_tol n he
  obtain ⟨η,hη,h₂⟩ := prod_rel_tol A hζ
  exact ⟨η,hη,fun x y hxy => h₁ _ _ (h₂ x y hxy)⟩

lemma mul_rel_tol {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ x y a b : ℂ, ‖y-x‖ ≤ η * ‖x‖ → ‖b-a‖ ≤ η * ‖a‖ →
      ‖y*b-x*a‖ ≤ ε * ‖x*a‖ := by
  obtain ⟨η,hη,h⟩ := prod_rel_tol (Fin 2) he
  refine ⟨η,hη,fun x y a b hxy hab => ?_⟩
  have hh := h ![x,a] ![y,b] (by
    intro i
    fin_cases i
    · exact hxy
    · exact hab)
  simpa [Fin.prod_univ_two] using hh

lemma div_rel_tol {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ x y a b : ℂ, a ≠ 0 → b ≠ 0 →
      ‖y-x‖ ≤ η * ‖x‖ → ‖b-a‖ ≤ η * ‖a‖ → ‖y/b-x/a‖ ≤ ε * ‖x/a‖ := by
  let η := min (1/2) (ε/4)
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η,hη,fun x y a b ha hb hxy hab => ?_⟩
  have ha' : ‖a‖ ≤ 2 * ‖b‖ := by
    have hn := norm_sub_norm_le a b
    rw [norm_sub_rev a b] at hn
    have hle : η ≤ 1/2 := min_le_left _ _
    linarith [mul_le_mul_of_nonneg_right hle (norm_nonneg a)]
  have hle : η ≤ ε/4 := min_le_right _ _
  have hε : 2 * η * ‖a‖ ≤ ε * ‖b‖ := by
    linarith [mul_le_mul_of_nonneg_right hle (norm_nonneg a),
      mul_le_mul_of_nonneg_left ha' he.le]
  have hm : ‖x / a‖ * ‖a‖ = ‖x‖ := by rw [← norm_mul,div_mul_cancel₀ x ha]
  have hd : (y / b - x / a) * b = (y-x) - (x/a) * (b-a) := by
    rw [sub_mul,div_mul_cancel₀ y hb,mul_sub,div_mul_cancel₀ x ha]
    abel
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hb)).mp
  rw [← norm_mul,hd]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  refine (add_le_add hxy (mul_le_mul_of_nonneg_left hab (norm_nonneg _))).trans ?_
  rw [← hm]
  linarith [mul_le_mul_of_nonneg_left hε (norm_nonneg (x/a))]

end TeamLoci.Motion
end

noncomputable section
namespace TeamLoci.Motion
open Set Polynomial
open scoped Classical BigOperators Topology

lemma mul_at_zero (p q : Polynomial ℂ) {d m : ℕ} (h : ∀ x : ℂ, x ≠ 0 →
    x ^ d * p.eval x = x ^ m * q.eval x) (hle : d ≤ m) :
    p.eval 0 = (0 : ℂ) ^ (m-d) * q.eval 0 := by
  have hp : p = X ^ (m-d) * q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (infinite_univ.sdiff (finite_singleton (0 : ℂ))).mono
    intro x hx
    have hn : x ≠ 0 := hx.2
    change p.eval x = _
    rw [eval_mul,eval_pow,eval_X]
    apply mul_left_cancel₀ (pow_ne_zero d hn)
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hle,h x hn]
  rw [hp,eval_mul,eval_pow,eval_X]

lemma line_lead (p q : Polynomial ℂ) (d : ℕ) (hn : q.eval 0 ≠ 0)
    (h : ∀ x : ℂ, x ≠ 0 → p.eval x⁻¹ = (x⁻¹)^d * q.eval x) :
    p.natDegree = d ∧ p.leadingCoeff = q.eval 0 := by
  have eq (x : ℂ) (hx : x ≠ 0) :
      x ^ d * p.reverse.eval x = x ^ p.natDegree * q.eval x := by
    let : Invertible x⁻¹ := invertibleOfNonzero (inv_ne_zero hx)
    have he := eval₂_reverse_mul_pow (RingHom.id ℂ) x⁻¹ p
    rw [invOf_eq_inv,inv_inv,eval₂_id,eval₂_id,h x hx,inv_pow,inv_pow,
      ← div_eq_mul_inv,mul_comm _ (q.eval x),← div_eq_mul_inv] at he
    rw [mul_comm,mul_comm _ (q.eval x)]
    exact (div_eq_div_iff (pow_ne_zero _ hx) (pow_ne_zero _ hx)).mp he
  have hp : p ≠ 0 := by
    intro hp
    subst p
    have hq : q = 0 := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply (infinite_univ.sdiff (finite_singleton (0 : ℂ))).mono
      intro x hx
      have hn' : x ≠ 0 := hx.2
      have he := (h x hn').symm
      rw [eval_zero] at he
      exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (inv_ne_zero hn')) |>.trans eval_zero.symm
    exact hn (hq ▸ eval_zero)
  have hl : p.reverse.eval 0 = p.leadingCoeff := by rw [← coeff_zero_eq_eval_zero,coeff_zero_reverse]
  rcases lt_trichotomy p.natDegree d with hl'|he|hg
  · have hh := mul_at_zero _ _ (fun x hx => (eq x hx).symm) hl'.le
    rw [zero_pow (by omega),zero_mul] at hh
    exact (hn hh).elim
  · have hh := mul_at_zero _ _ eq he.ge
    rw [he,Nat.sub_self,pow_zero,one_mul,hl] at hh
    exact ⟨he,hh⟩
  · have hh := mul_at_zero _ _ eq hg.le
    rw [zero_pow (by omega),zero_mul,hl] at hh
    exact (hp (leadingCoeff_eq_zero.mp hh)).elim

abbrev V (n : ℕ) := Fin n → ℂ
abbrev Pol (J : Type) (n : ℕ) := MvPolynomial (J ⊕ Fin n) ℂ
variable {J : Type} {n : ℕ}

def value (P : Pol J n) (u : J → ℂ) (z : V n) := MvPolynomial.eval (Sum.elim u z) P

def linePoly (P : Pol J (n+1)) (v : V (n+1)) : Polynomial (Pol J n) :=
  MvPolynomial.eval₂Hom (C.comp MvPolynomial.C)
    (Sum.elim (fun i => C (MvPolynomial.X (.inl i)))
      (fun i => C (Fin.cons (α := fun _ : Fin (n+1) => Pol J n) (0 : Pol J n) (fun j : Fin n => (MvPolynomial.X (Sum.inr j) : Pol J n)) i) +
        X * C (MvPolynomial.C (v i)))) P

def liftVec (y : V n) : V (n+1) := Fin.cons 0 y

def restrictLine (P : Pol J (n+1)) (v : V (n+1)) (u : J → ℂ) (y : V n) :=
  (linePoly P v).map (MvPolynomial.eval (Sum.elim u y))

lemma line_eval (P : Pol J (n+1)) (v : V (n+1)) (u : J → ℂ) (y : V n) (t : ℂ) :
    (restrictLine P v u y).eval t = value P u (liftVec y + t • v) := by
  let g : Pol J (n+1) →+* Polynomial (Pol J n) := MvPolynomial.eval₂Hom
    (C.comp MvPolynomial.C)
    (Sum.elim (fun i => C (MvPolynomial.X (.inl i)))
      (fun i => C (Fin.cons (α := fun _ : Fin (n+1) => Pol J n) (0 : Pol J n) (fun j : Fin n => (MvPolynomial.X (Sum.inr j) : Pol J n)) i) +
        X * C (MvPolynomial.C (v i))))
  let e := MvPolynomial.eval (Sum.elim u y)
  have eq : (evalRingHom t).comp ((mapRingHom e).comp g) =
      MvPolynomial.eval (Sum.elim u (liftVec y + t • v)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [g,e]
    rintro (i|i)
    · simp [g,e]
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [g,e,liftVec] <;> apply mul_comm
  exact DFunLike.congr_fun eq P

def Hom (P : Pol J n) (u : J → ℂ) (d : ℕ) :=
  ∀ (z : V n) (c : ℂ), c ≠ 0 → value P u (c • z) = c ^ d * value P u z

lemma along (P : Pol J n) (u : J → ℂ) (z v : V n) :
    ∃ q : Polynomial ℂ, ∀ x : ℂ, q.eval x = value P u (z + x • v) := by
  let g : Pol J n →+* Polynomial ℂ :=
    MvPolynomial.eval₂Hom C (Sum.elim (fun j => C (u j)) (fun i => C (z i) + X * C (v i)))
  refine ⟨g P,fun x => ?_⟩
  have eq : (evalRingHom x).comp g = MvPolynomial.eval (Sum.elim u (z + x • v)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [g]
    rintro (j|i) <;> simp [g]
    apply mul_comm
  exact DFunLike.congr_fun eq P

lemma line_degree {P : Pol J (n+1)} {v : V (n+1)} {u : J → ℂ} {d : ℕ}
    (h : Hom P u d) (hv : value P u v ≠ 0) (y : V n) :
    (restrictLine P v u y).natDegree = d ∧
    (restrictLine P v u y).leadingCoeff = value P u v := by
  obtain ⟨q,hq⟩ := along P u v (liftVec y)
  have h0 : q.eval 0 = value P u v := by simp [hq]
  rw [← h0]
  apply line_lead _ _ _ (h0 ▸ hv)
  intro x hx
  rw [line_eval,hq,← h _ _ (inv_ne_zero hx),smul_add,inv_smul_smul₀ hx,add_comm (liftVec y)]

end TeamLoci.Motion
end

noncomputable section
namespace TeamLoci.Motion
open Set Filter
open scoped Classical Topology
variable {J A : Type} {n : ℕ}

def Control (P : A → Pol J n) (U : Set (J → ℂ)) :=
  ∀ u ∈ U, ∀ ε : ℝ, 0 < ε → ∃ W ∈ 𝓝 u,
    ∀ (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S] [PreconnectedSpace S]
    (t : S → J → ℂ), Continuous t → (∀ w, t w ∈ U ∩ W) →
    ∀ s : S, t s = u →
    ∃ g : S × V n → V n, Continuous g ∧
      (∀ z, g (s,z) = z) ∧
      (∀ w z (c : ℂ), c ≠ 0 → g (w,c • z) = c • g (w,z)) ∧
      ∀ w z i, ‖value (P i) (t w) (g (w,z)) - value (P i) u z‖ ≤ ε * ‖value (P i) u z‖

def patch (P : Ideal (MvPolynomial J ℂ)) (q : MvPolynomial J ℂ) :=
  {u ∈ MvPolynomial.zeroLocus ℂ P | MvPolynomial.eval u q ≠ 0}

def GenericControl (J : Type) (n : ℕ) (P : Ideal (MvPolynomial J ℂ)) :=
  ∀ (A : Type) [Fintype A] (F : A → Pol J n) (d : A → ℕ)
    (q : MvPolynomial J ℂ), q ∉ P → (∀ u ∈ patch P q, ∀ i, Hom (F i) u (d i)) →
    ∃ r : MvPolynomial J ℂ, r ∉ P ∧ patch P r ⊆ patch P q ∧ Control F (patch P r)

end TeamLoci.Motion
end

noncomputable section
namespace TeamLoci.Motion
open MvPolynomial Set Filter
open scoped Classical Topology

def StepControl (J : Type) (n : ℕ) :=
  ∀ (A : Type) [Fintype A] (F : A → Pol J (n+1)) (d : A → ℕ)
    [Nonempty (Σ a, Fin (d a))] (P : Ideal (MvPolynomial J ℂ)),
    P.IsPrime → GenericControl J n P →
    ∀ q, q ∉ P → (∀ u ∈ patch P q, ∀ i, Hom (F i) u (d i)) →
    ∀ v : V (n+1), v 0 = 1 → (∀ u ∈ patch P q, ∀ i, value (F i) u v ≠ 0) →
    ∃ r, r ∉ P ∧ patch P r ⊆ patch P q ∧ Control F (patch P r)

variable {J A B : Type} {n : ℕ} {P : Ideal (MvPolynomial J ℂ)}
  {q : MvPolynomial J ℂ} {U W : Set (J → ℂ)} {F : A → Pol J n}

def atDirection (f : Pol J n) (v : V n) : MvPolynomial J ℂ :=
  eval₂Hom C (Sum.elim X (fun i => C (v i))) f

def atParameter (f : Pol J n) (u : J → ℂ) : MvPolynomial (Fin n) ℂ :=
  eval₂Hom C (Sum.elim (fun j => C (u j)) X) f

lemma eval_atDirection (f : Pol J n) (u : J → ℂ) (v : V n) :
    eval u (atDirection f v) = value f u v := by
  have he : (eval u).comp (eval₂Hom C (Sum.elim X (fun i => C (v i)))) =
      eval (Sum.elim u v) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    rintro (j|i) <;> simp
  exact DFunLike.congr_fun he f

lemma eval_atParameter (f : Pol J n) (u : J → ℂ) (v : V n) :
    eval v (atParameter f u) = value f u v := by
  have he : (eval v).comp (eval₂Hom C (Sum.elim (fun j => C (u j)) X)) =
      eval (Sum.elim u v) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    rintro (j|i) <;> simp
  exact DFunLike.congr_fun he f

def Active (F : A → Pol J n) (U : Set (J → ℂ)) (a : A) :=
  ∃ u ∈ U, ∃ z, value (F a) u z ≠ 0

lemma control_active {G : B → Pol J n} (hw : W ⊆ U)
    (e : {i // Active F U i} → B) (he : ∀ i, G (e i) = F i.val)
    (h : Control G W) : Control F W := by
  intro u hu ε hε
  obtain ⟨N,hN,hg⟩ := h u hu ε hε
  refine ⟨N,hN,?_⟩
  intro S _ _ _ _ t ht htw s hsu
  obtain ⟨g,hc,hs,hscale,hm⟩ := hg S t ht htw s hsu
  refine ⟨g,hc,hs,hscale,?_⟩
  intro w z i
  by_cases hi : Active F U i
  · have hh := hm w z (e ⟨i,hi⟩)
    rw [he] at hh
    exact hh
  have hz (v : J → ℂ) (hv : v ∈ U) (y : V n) : value (F i) v y = 0 :=
    by_contra fun hne => hi ⟨v,hv,y,hne⟩
  rw [hz _ (hw (htw w).1),hz _ (hw hu),sub_self,norm_zero,mul_zero]

lemma patch_direction [Fintype A] (hp : P.IsPrime) (hq : q ∉ P)
    (F : A → Pol J n) (v : V n) (h : ∀ a, ∃ u ∈ patch P q, value (F a) u v ≠ 0) :
    ∃ r, r ∉ P ∧ patch P r ⊆ patch P q ∧ ∀ u ∈ patch P r, ∀ a, value (F a) u v ≠ 0 := by
  let L := fun a => atDirection (F a) v
  have hL : (∏ a, L a) ∉ P := by
    intro hm
    obtain ⟨a,_,ha⟩ := (Ideal.IsPrime.prod_mem_iff.mp hm)
    obtain ⟨u,hu,hne⟩ := h a
    apply hne
    rw [← eval_atDirection,← aeval_eq_eval]
    exact mem_zeroLocus_iff.mp hu.1 (L a) ha
  refine ⟨q * ∏ a, L a,hp.mul_notMem hq hL,?_,?_⟩
  · intro u hu
    refine ⟨hu.1,?_⟩
    have hh := hu.2
    rw [map_mul] at hh
    exact left_ne_zero_of_mul hh
  intro u hu a
  have hh := hu.2
  rw [map_mul,map_prod] at hh
  rw [← eval_atDirection]
  exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hh) a (Finset.mem_univ _)

lemma common_direction [Fintype A] (F : A → Pol J (n+1)) (d : A → ℕ)
    (h : ∀ u ∈ U, ∀ i, Hom (F i) u (d i)) (ha : ∀ i, Active F U i) :
    ∃ v : V (n+1), v 0 = 1 ∧ ∀ i, ∃ u ∈ U, value (F i) u v ≠ 0 := by
  choose u hu z hz using ha
  let G := fun i => atParameter (F i) (u i)
  have hg : (∏ i, G i) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ he => hz i ?_
    rw [← eval_atParameter,show atParameter (F i) (u i) = 0 from he,map_zero]
  have hex : ∃ w : V (n+1), eval w (X 0 * ∏ i, G i) ≠ 0 := by
    by_contra! hbad
    apply mul_ne_zero (X_ne_zero 0) hg
    exact MvPolynomial.funext fun w => (hbad w).trans (map_zero _).symm
  obtain ⟨w,hw⟩ := hex
  rw [map_mul,eval_X,map_prod] at hw
  have hw0 := left_ne_zero_of_mul hw
  refine ⟨(w 0)⁻¹ • w,by rw [Pi.smul_apply,smul_eq_mul,inv_mul_cancel₀ hw0],?_⟩
  intro i
  refine ⟨u i,hu i,?_⟩
  rw [h _ (hu i) i _ _ (inv_ne_zero hw0)]
  apply mul_ne_zero (pow_ne_zero _ (inv_ne_zero hw0))
  rw [← eval_atParameter]
  exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hw) i (Finset.mem_univ _)

lemma control_zero [Fintype A] (F : A → Pol J 0)
    (h : ∀ u ∈ U, ∀ a, value (F a) u 0 ≠ 0) : Control F U := by
  intro u hu ε hε
  let N := {v | ∀ a, ‖value (F a) v 0 - value (F a) u 0‖ ≤ ε * ‖value (F a) u 0‖}
  have hN : N ∈ 𝓝 u := by
    apply eventually_all.mpr
    intro a
    have hc : Continuous (fun v => value (F a) v 0) := by
      simp_rw [← eval_atDirection]
      exact continuous_pol_eval _
    have ht : Tendsto (fun v => ‖value (F a) v 0 - value (F a) u 0‖) (𝓝 u) (𝓝 0) := by
      simpa using ((hc.sub (continuous_const (y := value (F a) u 0))).norm.tendsto u)
    exact ht.eventually_le_const (mul_pos hε (norm_pos_iff.mpr (h _ hu a)))
  refine ⟨N,hN,?_⟩
  intro S _ _ _ _ t _ htw s _
  refine ⟨Prod.snd,continuous_snd,fun _ => rfl,fun _ _ _ _ => rfl,?_⟩
  intro w z i
  rw [Subsingleton.elim z 0]
  exact (htw w).2 i

theorem generic_zero (P : Ideal (MvPolynomial J ℂ)) (hp : P.IsPrime) :
    GenericControl J 0 P := by
  intro A _ F _ q hq _
  let B := {i // Active F (patch P q) i}
  let G : B → Pol J 0 := fun i => F i.val
  have hg : ∀ i, ∃ u ∈ patch P q, value (G i) u 0 ≠ 0 := by
    intro i
    obtain ⟨u,hu,z,hz⟩ := i.property
    rw [Subsingleton.elim z 0] at hz
    exact ⟨u,hu,hz⟩
  obtain ⟨r,hr,hs,hh⟩ := patch_direction hp hq G 0 hg
  exact ⟨r,hr,hs,control_active hs id (fun _ => rfl) (control_zero G hh)⟩

theorem generic_succ (P : Ideal (MvPolynomial J ℂ)) (hp : P.IsPrime)
    (ih : GenericControl J n P) (step : StepControl J n) : GenericControl J (n+1) P := by
  intro A _ F d q hq hhom
  let B := {i // Active F (patch P q) i}
  let G : B → Pol J (n+1) := fun i => F i.val
  let D : B → ℕ := fun i => d i.val
  obtain ⟨v,hv,hw⟩ := common_direction (U := patch P q) G D
    (fun u hu i => hhom u hu i.val) (fun i => i.property)
  obtain ⟨r,hr,hs,hh⟩ := patch_direction hp hq G v hw
  let H : Option B → Pol J (n+1) := fun i => i.elim (X (.inr 0)) G
  let E : Option B → ℕ := fun i => i.elim 1 D
  have ha (u : J → ℂ) (hu : u ∈ patch P r) (i : Option B) :
      Hom (H i) u (E i) := by
    cases i with
    | none =>
      intro z c _
      simp [H,E,value]
    | some j => exact hhom _ (hs hu) j.val
  have hb (u : J → ℂ) (hu : u ∈ patch P r) (i : Option B) : value (H i) u v ≠ 0 := by
    cases i with
    | none => simp [H,value,hv]
    | some j => exact hh _ hu j
  let : Nonempty (Σ a, Fin (E a)) := ⟨⟨none,⟨0,Nat.zero_lt_one⟩⟩⟩
  obtain ⟨p,hp',hs',hc⟩ := step (Option B) H E P hp ih r hr ha v hv hb
  have hsub := hs'.trans hs
  exact ⟨p,hp',hsub,control_active hsub some (fun _ => rfl) hc⟩

theorem generic_control (P : Ideal (MvPolynomial J ℂ)) (hp : P.IsPrime)
    (step : ∀ n, StepControl J n) (n : ℕ) : GenericControl J n P := by
  induction n with
  | zero => exact generic_zero P hp
  | succ n ih => exact generic_succ P hp ih (step n)

end TeamLoci.Motion
end

noncomputable section
namespace TeamLoci.Motion
open Set Filter Metric Polynomial
open scoped Classical BigOperators Topology
variable {S A Y : Type} [Fintype A] {d : A → ℕ} {δ : ℝ}

def Rel (ε : ℝ) (x y : ℂ) := ‖y-x‖ ≤ ε * ‖x‖

lemma Rel.mono {x y : ℂ} {ε η : ℝ} (h : Rel ε x y) (he : ε ≤ η) : Rel η x y :=
  le_trans h (mul_le_mul_of_nonneg_right he (norm_nonneg _))

lemma cancel_tol (A : Type) [Fintype A] (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (a b : A → ℂ) (x y : ℂ), (∀ i, a i ≠ 0) → (∀ i, b i ≠ 0) →
      (∀ i, Rel η (a i) (b i)) → Rel η ((∏ i, a i)^n * x) ((∏ i, b i)^n * y) →
      Rel ε x y := by
  obtain ⟨ρ,hρ,hdiv⟩ := div_rel_tol he
  obtain ⟨τ,hτ,hprod⟩ := pow_prod_rel_tol A n hρ
  refine ⟨min ρ τ,lt_min hρ hτ,?_⟩
  intro a b x y ha hb hab h
  have ha' : (∏ i, a i)^n ≠ 0 := pow_ne_zero n (Finset.prod_ne_zero_iff.mpr (fun i _ => ha i))
  have hb' : (∏ i, b i)^n ≠ 0 := pow_ne_zero n (Finset.prod_ne_zero_iff.mpr (fun i _ => hb i))
  have h' := hdiv _ _ _ _ ha' hb' (h.mono (min_le_left _ _))
    (hprod a b (fun i => (hab i).mono (min_le_right _ _)))
  rwa [mul_div_cancel_left₀ _ ha',mul_div_cancel_left₀ _ hb'] at h'

lemma below_scale (c : ℝ) (e : ℝ) (h : 0 < e) : ∀ᶠ δ : ℝ in 𝓝[>] 0, c * δ < e := by
    have hc : Continuous (fun t : ℝ => c * t) := continuous_const.mul continuous_id
    exact (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
      (gt_mem_nhds (by simpa using h : c * (0 : ℝ) < e))

lemma eventually_tiny (I : Type) [Fintype I] : ∀ᶠ δ : ℝ in 𝓝[>] 0, Tiny I δ := by
    filter_upwards [self_mem_nhdsWithin,below_scale 1 (1/2) (by norm_num),
      below_scale ((Fintype.card (Equiv.Perm I) : ℝ)*4) 1 one_pos] with δ hδ h1 h2
    rw [one_mul] at h1
    rw [mul_assoc] at h2
    exact ⟨hδ,h1.le,h2⟩

lemma tiny_exists (d : A → ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, Tiny (Idx d) δ ∧
      ∀ i (x y : Fin (d i) → ℂ), (∀ j, Rel (((Fintype.card (Idx d) : ℝ)+1)*δ) (x j) (y j)) →
        Rel ε (∏ j, x j) (∏ j, y j) := by
  have ha := eventually_tiny (Idx d)
  choose η hη h using fun i => prod_rel_tol (Fin (d i)) he
  have hb := eventually_all.mpr (fun i => below_scale ((Fintype.card (Idx d) : ℝ)+1) (η i) (hη i))
  obtain ⟨δ,hδ,hd⟩ := (ha.and hb).exists
  exact ⟨δ,hδ,fun i x y hxy => h i x y (fun j => (hxy j).mono (hd i).le)⟩

lemma lift_refl {I : Type} [Fintype I] (a : I → ℂ) (z : ℂ) : lift a a z = z := by
  unfold lift shift
  split <;> simp [moment]

lemma scaled_bound {I : Type} {a b : I → ℂ} (h : Bound a b δ) (c : ℂ) :
    Bound (c • a) (c • b) δ := by
  intro i j
  simp only [Pi.smul_apply,← smul_sub,norm_smul]
  rw [mul_left_comm δ]
  exact mul_le_mul_of_nonneg_left (h i j) (norm_nonneg _)

lemma lift_rel [Nonempty (Idx d)] {ε : ℝ} (hδ : Tiny (Idx d) δ)
    (hε : ∀ i (x y : Fin (d i) → ℂ), (∀ j, Rel (((Fintype.card (Idx d) : ℝ)+1)*δ) (x j) (y j)) →
        Rel ε (∏ j, x j) (∏ j, y j))
    {q : S → Y → A → Polynomial ℂ} {s t : S} {y : Y} {a b : Idx d → ℂ}
    (h : Good d δ q s t y a b) (z : ℂ) (i : A) :
    Rel ε ((q s y i).eval z) ((q t y i).eval (lift a b z)) := by
  have hs : q s y i = _ := h.1 i
  have ht : q t y i = _ := h.2.1 i
  rw [hs,ht,rootsPoly,rootsPoly,eval_prod,eval_prod]
  simp only [eval_sub,eval_X,eval_C]
  exact hε i _ _ fun j => lift_bound h.2.2 hδ.1.le z ⟨i,j⟩
end TeamLoci.Motion
end

noncomputable section
namespace TeamLoci.Motion
open Set Filter Metric Polynomial
open scoped Classical BigOperators Topology
variable {A : Type} [Fintype A]

lemma tol_pos (d : A → ℕ) {δ : ℝ} (hd : 0 < δ) : 0 < tol d δ :=
  pow_pos (rootRadius_pos hd _) _

theorem relative_move (d : A → ℕ) [Nonempty (Idx d)] {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (S Y : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S]
      [PreconnectedSpace S] [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] [SMul ℂ Y]
      (s : S) (z : Y → ℂ), Continuous z → (∀ y (c : ℂ), z (c • y) = c * z y) →
      ∀ (q : S → Y → A → Polynomial ℂ), (∀ t y i, (q t y i).Monic) →
      (∀ t y i, (q t y i).natDegree = d i) →
      (∀ i k, Continuous (fun w : S × Y => (q w.1 w.2 i).coeff k)) →
      (∀ t y (c : ℂ), c ≠ 0 → ∀ i x, (q t (c • y) i).eval (c*x) = c ^ d i * (q t y i).eval x) →
      (∀ y u k, Rel η ((disc d (q s y)).coeff k) ((disc d (q u y)).coeff k)) →
      ∃ f : S × Y → ℂ, Continuous f ∧ (∀ y, f (s,y) = z y) ∧
        (∀ t y (c : ℂ), c ≠ 0 → f (t, c • y) = c * f (t,y)) ∧
        ∀ t y i, Rel ε ((q s y i).eval (z y)) ((q t y i).eval (f (t,y))) := by
  obtain ⟨δ,hδ,hε⟩ := tiny_exists d he
  refine ⟨tol d δ,tol_pos d hδ.1,?_⟩
  intro S Y _ _ _ _ _ _ _ _ s z hz hzs q hm hd hc hscale hdisc
  obtain ⟨f,hf,hex,h⟩ := interpolate hm hd hc hδ s hdisc hz
  refine ⟨f,hf,?_,?_,?_⟩
  · intro y
    obtain ⟨a,_,ha,_⟩ := hex s y
    have h0 : Bound a a δ := by
      intro i j
      simp only [sub_self,norm_zero]
      exact mul_nonneg hδ.1.le (norm_nonneg _)
    rw [h s y a a ⟨ha,ha,h0⟩,lift_refl]
  · intro t y c hc'
    obtain ⟨a,b,hab⟩ := hex t y
    have h' : Good d δ q s t (c • y) (c • a) (c • b) := by
      refine ⟨?_,?_,scaled_bound hab.2.2 c⟩
      · exact fun i => rootsPoly_scale_of_eval _ (hab.1 i) hc' (hscale s y c hc' i)
      exact fun i => rootsPoly_scale_of_eval _ (hab.2.1 i) hc' (hscale t y c hc' i)
    rw [h _ _ _ _ h',hzs,equivariant hab.2.2,h _ _ _ _ hab]
  intro t y i
  obtain ⟨a,b,hab⟩ := hex t y
  rw [h _ _ _ _ hab]
  exact lift_rel hδ hε hab _ i
end TeamLoci.Motion
end

noncomputable section
namespace TeamLoci.Motion
open Set Filter Metric Polynomial
open scoped Classical BigOperators Topology
variable {A J : Type} [Fintype A] {n : ℕ}
variable {P : Pol J (n+1)} {u : J → ℂ} {v : V (n+1)}
variable {F : A → Pol J (n+1)} {d : A → ℕ}

def normalize (P : Pol J (n+1)) (v : V (n+1)) (u : J → ℂ) (y : V n) :=
  C (value P u v)⁻¹ * restrictLine P v u y

lemma factor_line (h : value P u v ≠ 0) (y : V n) :
    restrictLine P v u y = C (value P u v) * normalize P v u y := by
  rw [normalize,← mul_assoc,← map_mul,mul_inv_cancel₀ h,map_one,one_mul]

lemma factor_eval (h : value P u v ≠ 0) (y : V n) (x : ℂ) :
    value P u (liftVec y + x • v) = value P u v * (normalize P v u y).eval x := by
  rw [← line_eval,factor_line h,eval_mul,eval_C]

lemma normal_monic {e : ℕ} (h : Hom P u e) (hv : value P u v ≠ 0) (y : V n) :
    (normalize P v u y).Monic := by
  unfold normalize Monic
  rw [leadingCoeff_mul,leadingCoeff_C,(line_degree h hv y).2,inv_mul_cancel₀ hv]

lemma normal_deg {e : ℕ} (h : Hom P u e) (hv : value P u v ≠ 0) (y : V n) :
    (normalize P v u y).natDegree = e := by
  rw [normalize,natDegree_C_mul (inv_ne_zero hv),(line_degree h hv y).1]

lemma liftVec_smul (c : ℂ) (y : V n) : liftVec (c • y) = c • liftVec y := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [liftVec]

lemma normal_scale {e : ℕ} (h : Hom P u e) (y : V n) {c : ℂ} (hc : c ≠ 0) (x : ℂ) :
    (normalize P v u (c • y)).eval (c*x) = c ^ e * (normalize P v u y).eval x := by
  rw [normalize,normalize,eval_mul,eval_mul,eval_C,eval_C,line_eval,line_eval,liftVec_smul,
    mul_smul,← smul_add,h _ _ hc,mul_left_comm]

lemma cont_value {S : Type} [TopologicalSpace S] {p : S → J → ℂ} {y : S → V n}
    (P : Pol J n) (hp : Continuous p) (hy : Continuous y) :
    Continuous (fun w => value P (p w) (y w)) := by
  apply (continuous_pol_eval P).comp
  apply continuous_pi
  rintro (j|i)
  · exact (continuous_apply j).comp hp
  exact (continuous_apply i).comp hy

lemma cont_normal {S : Type} [TopologicalSpace S] {p : S → J → ℂ} {y : S → V n}
    (hp : Continuous p) (hy : Continuous y) (hv : ∀ w, value P (p w) v ≠ 0) (k : ℕ) :
    Continuous (fun w => (normalize P v (p w) (y w)).coeff k) := by
  simp only [normalize,coeff_C_mul,restrictLine,coeff_map]
  exact ((cont_value P hp continuous_const).inv₀ hv).mul (cont_value _ hp hy)

abbrev count (d : A → ℕ) := Fintype.card (Idx d × Idx d)
abbrev tests (d : A → ℕ) := Fin (count d + 1)

def lowerPol (F : A → Pol J (n+1)) (d : A → ℕ) (v : V (n+1)) (k : ℕ) : Pol J n :=
  (differenceResultant (∏ i, linePoly (F i) v) (Fintype.card (Idx d))).coeff k

def lead (F : A → Pol J (n+1)) (v : V (n+1)) (u : J → ℂ) := fun i => value (F i) u v

def family (F : A → Pol J (n+1)) (v : V (n+1)) (u : J → ℂ) (y : V n) :=
  fun i => normalize (F i) v u y

lemma lower_eval (d : A → ℕ) (hv : ∀ i, value (F i) u v ≠ 0) (y : V n) (k : ℕ) :
    value (lowerPol F d v k) u y =
      (∏ i, lead F v u i)^(2*Fintype.card (Idx d)) * (disc d (family F v u y)).coeff k :=
  disc_specialize (fun i => linePoly (F i) v) (Sum.elim u y) (lead F v u) (family F v u y)
    (fun i => factor_line (hv i) y) _ k

lemma lower_hom (h : ∀ i, Hom (F i) u (d i)) (hv : ∀ i, value (F i) u v ≠ 0) (k : ℕ) :
    Hom (lowerPol F d v k) u (count d-k) := by
  intro y c hc
  rw [lower_eval d hv,lower_eval d hv]
  have hs : (disc d (family F v u (c • y))).coeff k =
      c ^ (count d-k) * (disc d (family F v u y)).coeff k :=
    disc_scale d _ _ (fun i => normal_monic (h i) (hv i) y)
      (fun i => normal_deg (h i) (hv i) y) hc (fun i => normal_scale (h i) y hc) k
  rw [hs,mul_left_comm]

lemma disc_trunc (h : ∀ i, Hom (F i) u (d i)) (hv : ∀ i, value (F i) u v ≠ 0)
    (y : V n) {k : ℕ} (hk : count d < k) :
    (disc d (family F v u y)).coeff k = 0 := by
  obtain ⟨r,hr⟩ := labels_exist (q := fun _ : Unit => family F v u y) (d := d)
    (fun _ i => normal_monic (h i) (hv i) y) (fun _ i => normal_deg (h i) (hv i) y) ()
  have eq : ∏ i, family F v u y i = rootsPoly r := hr.prod
  rw [disc,eq,differenceResultant_roots]
  exact coeff_eq_zero_of_natDegree_lt (by rw [diffPoly_deg]; exact hk)

end TeamLoci.Motion
end

noncomputable section
namespace TeamLoci.Motion
open Set Filter Metric Polynomial
open scoped Classical BigOperators Topology
variable {A J S : Type} [Fintype A] {n : ℕ}
variable {F : A → Pol J (n+1)} {d : A → ℕ} {v : V (n+1)}

def down (v z : V (n+1)) : V n := fun i => z i.succ - z 0 * v i.succ

lemma down_cont (v : V (n+1)) : Continuous (down v) :=
  continuous_pi fun i => (continuous_apply i.succ).sub ((continuous_apply 0).mul continuous_const)

lemma down_scale (v z : V (n+1)) (c : ℂ) : down v (c • z) = c • down v z := by
  funext i
  simp only [down,Pi.smul_apply,smul_eq_mul,mul_sub,mul_assoc]

lemma reassemble (hv : v 0 = 1) (z : V (n+1)) : liftVec (down v z) + z 0 • v = z := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [liftVec,down,hv]

lemma liftVec_cont : Continuous (liftVec (n := n)) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [liftVec,Fin.cons_zero] using (continuous_const (X := V n) (y := (0 : ℂ)))
  simpa only [liftVec,Fin.cons_succ] using continuous_apply (A := fun _ : Fin n => ℂ) j

def StepData (A : Type) [Fintype A] (d : A → ℕ) (ε η : ℝ) :=
    ∀ (l m : A → ℂ) (x y : ℂ), (∀ i, l i ≠ 0) → (∀ i, m i ≠ 0) →
      (∀ i, Rel η (l i) (m i)) →
      Rel η ((∏ i, l i)^(2*Fintype.card (Idx d)) * x) ((∏ i, m i)^(2*Fintype.card (Idx d)) * y) →
      Rel ε x y

variable {ε η : ℝ} {u w : J → ℂ}
lemma disc_rel (h : StepData A d ε η)
    (hu : ∀ i, Hom (F i) u (d i)) (hw : ∀ i, Hom (F i) w (d i))
    (hvu : ∀ i, value (F i) u v ≠ 0) (hvw : ∀ i, value (F i) w v ≠ 0)
    (hl : ∀ i, Rel η (value (F i) u v) (value (F i) w v))
    (x y : V n) (hxy : ∀ k : tests d,
      Rel η (value (lowerPol F d v k.val) u x) (value (lowerPol F d v k.val) w y)) (k : ℕ) :
    Rel ε ((disc d (family F v u x)).coeff k) ((disc d (family F v w y)).coeff k) := by
  rcases le_or_gt k (count d) with hk|hk
  · apply h (lead F v u) (lead F v w) _ _ hvu hvw hl
    rw [← lower_eval d hvu,← lower_eval d hvw]
    exact hxy ⟨k,Nat.lt_succ_of_le hk⟩
  rw [disc_trunc hu hvu x hk,disc_trunc hw hvw y hk]
  simp [Rel]

def Output [TopologicalSpace S] (t : S → J → ℂ) (s : S) (F : A → Pol J n) (ε : ℝ) :=
  ∃ g : S × V n → V n, Continuous g ∧
    (∀ z, g (s,z) = z) ∧ (∀ w z (c : ℂ), c ≠ 0 → g (w,c • z) = c • g (w,z)) ∧
    ∀ w z i, Rel ε (value (F i) (t s) z) (value (F i) (t w) (g (w,z)))

lemma upgrade (F : A → Pol J (n+1)) (d : A → ℕ) [Nonempty (Idx d)] (hv : v 0 = 1)
    (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧
    ∀ (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S] [PreconnectedSpace S]
      (t : S → J → ℂ) (s : S), Continuous t →
      (∀ w i, Hom (F i) (t w) (d i)) → (∀ w i, value (F i) (t w) v ≠ 0) →
      (∀ w i, Rel η (value (F i) (t s) v) (value (F i) (t w) v)) →
      Output t s (fun k : tests d => lowerPol F d v k.val) η → Output t s F ε := by
  obtain ⟨α,hα,hmul⟩ := mul_rel_tol he
  obtain ⟨β,hβ,hm⟩ := relative_move d hα
  obtain ⟨γ,hγ,hg⟩ := cancel_tol A (2*Fintype.card (Idx d)) hβ
  refine ⟨min α γ,lt_min hα hγ,?_⟩
  intro S _ _ _ _ t s ht h hv' hl ho
  obtain ⟨g,hgc,hgs,hge,hr⟩ := ho
  let Y := fun w : S × V (n+1) => g (w.1,down v w.2)
  have hY : Continuous Y := hgc.comp (continuous_fst.prodMk ((down_cont v).comp continuous_snd))
  have hy (z : V (n+1)) : Y (s,z) = down v z := hgs _
  have heq (w : S) (z : V (n+1)) (c : ℂ) (hc : c ≠ 0) : Y (w,c • z) = c • Y (w,z) := by
    simp only [Y,down_scale,hge w _ c hc]
  let q := fun (w : S) (z : V (n+1)) => family F v (t w) (Y (w,z))
  have hq (i : A) (k : ℕ) : Continuous (fun w : S × V (n+1) => (q w.1 w.2 i).coeff k) :=
    cont_normal (ht.comp continuous_fst) hY (fun w => hv' w.1 i) k
  have hscale (w : S) (z : V (n+1)) (c : ℂ) (hc : c ≠ 0) (i : A) (x : ℂ) :
      (q w (c • z) i).eval (c*x) = c ^ d i * (q w z i).eval x := by
    dsimp only [q,family]
    rw [heq w z c hc]
    exact normal_scale (h w i) _ hc x
  have hdisc (z : V (n+1)) (w : S) (k : ℕ) :
      Rel β ((disc d (q s z)).coeff k) ((disc d (q w z)).coeff k) := by
    apply disc_rel hg (h s) (h w) (hv' s) (hv' w) (fun i => (hl w i).mono (min_le_right _ _))
    rw [hy]
    exact fun j => (hr w (down v z) j).mono (min_le_right _ _)
  obtain ⟨f,hf,hfs,hfe,hfr⟩ := hm S (V (n+1)) s (fun z => z 0) (continuous_apply 0)
    (fun _ _ => rfl) q (fun w z i => normal_monic (h w i) (hv' w i) (Y (w,z)))
    (fun w z i => normal_deg (h w i) (hv' w i) (Y (w,z))) hq hscale hdisc
  refine ⟨fun w => liftVec (Y w) + f w • v,
    (liftVec_cont.comp hY).add (hf.smul continuous_const),?_,?_,?_⟩
  · intro z
    dsimp only
    rw [hy,hfs,reassemble hv]
  · intro w z c hc
    dsimp only
    rw [heq w z c hc,hfe w z c hc,liftVec_smul,smul_add,mul_smul]
  intro w z i
  have h0 : value (F i) (t s) z = value (F i) (t s) v * (q s z i).eval (z 0) := by
    dsimp only [q,family]
    rw [hy,← factor_eval (hv' s i),reassemble hv]
  dsimp only
  rw [h0,factor_eval (hv' w i)]
  exact hmul _ _ _ _ ((hl w i).mono (min_le_left _ _)) (hfr w z i)
end TeamLoci.Motion
end

noncomputable section
namespace TeamLoci.Motion
open Set Filter
open scoped Classical BigOperators Topology

theorem step_control (J : Type) (n : ℕ) : StepControl J n := by
  intro A _ F d _ P _ ih q hq h v hv hne
  let D := fun k : tests d => lowerPol F d v k.val
  obtain ⟨r,hr,hrq,hc⟩ := ih (tests d) D (fun k => count d - k.val) q hq
    (fun u hu k => lower_hom (h u hu) (hne u hu) k.val)
  refine ⟨r,hr,hrq,?_⟩
  intro u hu ε hε
  obtain ⟨η,hη,up⟩ := upgrade F d hv hε
  obtain ⟨W,hW,hc'⟩ := hc u hu η hη
  let N := {w | ∀ i, Rel η (value (F i) u v) (value (F i) w v)}
  have hN : N ∈ 𝓝 u := by
    apply eventually_all.mpr
    intro i
    have hc0 : Continuous (fun w => value (F i) w v) :=
      cont_value _ continuous_id continuous_const
    have ht : Tendsto (fun w => ‖value (F i) w v - value (F i) u v‖) (𝓝 u) (𝓝 0) := by
      simpa using ((hc0.sub (continuous_const (y := value (F i) u v))).norm.tendsto u)
    exact ht.eventually_le_const (mul_pos hη (norm_pos_iff.mpr (hne u (hrq hu) i)))
  refine ⟨W ∩ N,inter_mem hW hN,?_⟩
  intro S _ _ _ _ t ht htw s hs
  subst u
  exact up S t s ht (fun w => h _ (hrq (htw w).1)) (fun w => hne _ (hrq (htw w).1))
    (fun w => (htw w).2.2) (hc' S t ht (fun w => ⟨(htw w).1,(htw w).2.1⟩) s rfl)

theorem polynomial_control (J : Type) (n : ℕ) (P : Ideal (MvPolynomial J ℂ))
    (hp : P.IsPrime) : GenericControl J n P :=
  generic_control P hp (step_control J) n
end TeamLoci.Motion
end

noncomputable section
namespace TeamLoci
open TeamProjective HodgePair.Rel OMA.S_wp_hodge_conjecture MvPolynomial Set Metric Filter
open scoped Classical Topology BigOperators
variable {n p d : ℕ} {T : Set (HSpace n)}

lemma same_ray {z w : Vec n} (hz : z ≠ 0) (he : projPt z = projPt w) :
    ∃ c : ℂ, c ≠ 0 ∧ w = c • z := by
  obtain ⟨j,hj⟩ : ∃ j, col (projPt z) j ≠ 0 := by
    by_contra! h
    have he0 : projPt z = 0 := funext fun a => congrFun (h a.2) a.1
    have hh := energy_proj hz
    simp [he0,energy] at hh
  obtain ⟨a,ha⟩ := col_proj z j
  obtain ⟨b,hb⟩ := col_proj w j
  have hna : a ≠ 0 := by intro e; exact hj (by rw [ha,e,zero_smul])
  have hnb : b ≠ 0 := by intro e; exact hj (by rw [he,hb,e,zero_smul])
  exact ⟨b⁻¹ * a,mul_ne_zero (inv_ne_zero hnb) hna,by
    rw [mul_smul,← ha,he,hb,inv_smul_smul₀ hnb]⟩

lemma projective_radius (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : UnitVec n, ∀ w : Vec n, dist z.val w < δ →
      w ≠ 0 ∧ dist (projPt z.val) (projPt w) < ε := by
  have h1 : ∀ z ∈ sphere (0 : Vec n) 1, ContinuousAt projPt z := by
    intro z hz
    have ho : IsOpen {z : Vec n | z ≠ 0} := isOpen_ne_fun continuous_id continuous_const
    exact continuousOn_projPt.continuousAt (ho.mem_nhds (sphere_ne ⟨z,hz⟩))
  obtain ⟨δ,hd,h⟩ := mem_uniformity_dist.mp
    ((isCompact_sphere (0 : Vec n) 1).uniformContinuousAt_of_continuousAt
      projPt h1 (dist_mem_uniformity he))
  refine ⟨min δ 1,lt_min hd zero_lt_one,fun z w hw => ⟨?_,h (lt_min_iff.mp hw).1 z.property⟩⟩
  intro e
  have hl := (lt_min_iff.mp hw).2
  simp [e] at hl

lemma descend_motion {g : UnitVec n → Vec n} (hg : Continuous g)
    (hneq : ∀ z, g z ≠ 0)
    (heq : ∀ z w : UnitVec n, ∀ c : ℂ, ‖c‖ = 1 → w.val = c • z.val → g w = c • g z) :
    ∃ h : HSpace n → HSpace n, ContinuousOn h (range (fun z : UnitVec n => projPt z.val)) ∧
      ∀ z : UnitVec n, h (projPt z.val) = projPt (g z) := by
  let f := fun z : UnitVec n => projPt z.val
  let k := fun z => projPt (g z)
  have hf : Continuous f := point_cont
  have hk : Continuous k := continuousOn_projPt.comp_continuous hg hneq
  have hfac : Function.FactorsThrough k f := by
    intro z w he
    obtain ⟨c,hc,e⟩ := same_ray (sphere_ne z) he
    have hn : ‖c‖ = 1 := by
      have h := congrArg norm e
      rw [norm_smul] at h
      simpa using h.symm
    exact ((congrArg projPt (heq z w c hn e)).trans (projPt_smul hc (g z))).symm
  refine ⟨Function.extend f k (fun _ => 0),?_,fun z => hfac.extend_apply _ z⟩
  rw [continuousOn_iff_continuous_domRestrict]
  have hc := hf.rangeFactorization
  apply (hc.isClosedMap.isQuotientMap hc Set.rangeFactorization_surjective).continuous_iff.mpr
  change Continuous (Function.extend f k (fun _ => 0) ∘ f)
  rw [hfac.extend_comp]
  exact hk

lemma project_motion {u v : ParamPair n p d} {g : UnitVec n → Vec n} {ε : ℝ}
    (hg : Continuous g)
    (heq : ∀ z w : UnitVec n, ∀ c : ℂ, ‖c‖ = 1 → w.val = c • z.val → g w = c • g z)
    (hm : ∀ z, g z ≠ 0 ∧ dist (projPt z.val) (projPt (g z)) < ε)
    (hpres : ∀ z : UnitVec n, projPt z.val ∈ fiber T u → projPt (g z) ∈ fiber T v) :
    ∃ h : HSpace n → HSpace n, ContinuousOn h (fiber T u) ∧ MapsTo h (fiber T u) (fiber T v) ∧
      ∀ y ∈ fiber T u, dist y (h y) < ε := by
  obtain ⟨h,hc,he⟩ := descend_motion hg (fun z => (hm z).1) heq
  refine ⟨h,hc.mono ?_,?_,?_⟩
  · rintro _ ⟨z,_,rfl⟩
    exact ⟨z,rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    rw [he]
    exact hpres z ⟨z,hz,rfl⟩
  rintro _ ⟨z,_,rfl⟩
  rw [he]
  exact (hm z).2

end TeamLoci
end

noncomputable section
namespace TeamLoci
open TeamProjective OMA.S_wp_hodge_conjecture MvPolynomial Set Metric Filter
open scoped Classical Topology BigOperators
variable {n p d : ℕ}

abbrev MotionPol (n p d : ℕ) :=
  MvPolynomial (ParamAxes n p d ⊕ Fin (n+1)) ℂ

def liftPair (v : ParamPair n p d) (c : ℂ) : ParamAxes n p d → ℂ :=
  Sum.elim v.1 (c • v.2.val)

def movingRow (n p d : ℕ) : MotionPol n p d :=
  ∑ i : Fin (n+1), X (.inl (.inl i)) * X (.inr i)

lemma movingRow_eq (u : ParamAxes n p d → ℂ) :
    Elim.specialize (movingRow n p d) u = row (fun i => u (.inl i)) := by
  apply MvPolynomial.funext
  intro z
  rw [Elim.specialize_eval]
  simp [movingRow,row]

lemma movingRow_eval (v : ParamPair n p d) (c : ℂ) (z : Vec n) :
    eval (Sum.elim (liftPair v c) z) (movingRow n p d) = ∑ i, v.1 i * z i := by
  rw [← Elim.specialize_eval,movingRow_eq,row_eval]
  rfl

def testBlock (r : Fin (n+1)) (L : Rows n p) (q : Form n p d) :
    MvPolynomial (Fin (n+1)) ℂ := eval₂ C (skew r L) q.val

lemma testBlock_hom (r : Fin (n+1)) (L : Rows n p) (q : Form n p d) :
    (testBlock r L q).IsHomogeneous d := by
  have h : q.val.IsHomogeneous d := q.property
  simpa only [testBlock,one_mul] using
    h.eval₂ C (skew r L) (fun c => isHomogeneous_C _ c) (skew_hom r L)

lemma testBlock_eval (r : Fin (n+1)) (L : Rows n p) (z : Vec n) (q : Form n p d) :
    eval z (testBlock r L q) = eval (fun b => eval z (skew r L b)) q.val := by
  rw [testBlock,eval_eval₂]
  have hc : (eval z).comp (C : ℂ →+* MvPolynomial (Fin (n+1)) ℂ) = RingHom.id ℂ := by
    ext c
    simp
  rw [hc,eval₂_id]

def movingTest (d : ℕ) (r : Fin (n+1)) (L : Rows n p) : MotionPol n p d :=
  ∑ i : Fin (Module.finrank ℂ (Form n p d)),
    X (.inl (.inr i)) * rename Sum.inr (testBlock r L (basis n p d i))

lemma movingTest_eq (r : Fin (n+1)) (L : Rows n p) (u : ParamAxes n p d → ℂ) :
    Elim.specialize (movingTest d r L) u =
      ∑ i, C (u (.inr i)) * testBlock r L (basis n p d i) := by
  apply MvPolynomial.funext
  intro z
  rw [Elim.specialize_eval]
  simp only [movingTest,map_sum,map_mul,eval_X,eval_C,eval_rename,Sum.elim_inl]
  rfl

lemma movingTest_hom (r : Fin (n+1)) (L : Rows n p) (u : ParamAxes n p d → ℂ) :
    (Elim.specialize (movingTest d r L) u).IsHomogeneous d := by
  rw [movingTest_eq]
  exact IsHomogeneous.sum _ _ _ (fun i _ => (testBlock_hom r L (basis n p d i)).C_mul _)

lemma movingTest_eval (r : Fin (n+1)) (L : Rows n p) (v : ParamPair n p d) (c : ℂ) (z : Vec n) :
    eval (Sum.elim (liftPair v c) z) (movingTest d r L) = c * eval z (test v.2 r L) := by
  rw [← Elim.specialize_eval,movingTest_eq,test_eval]
  simp only [pol,Module.Basis.equivFun_symm_apply,Submodule.coe_sum,Submodule.coe_smul,
    map_sum,smul_eval,testBlock_eval,map_mul,eval_C,Finset.mul_sum,liftPair,Sum.elim_inr,
    Pi.smul_apply,smul_eq_mul,mul_assoc]

end TeamLoci
end

noncomputable section
namespace TeamLoci
open TeamProjective OMA.S_wp_hodge_conjecture MvPolynomial Set
open scoped Classical BigOperators
variable {n p d : ℕ} {T : Set (HSpace n)}

def fiberEqns (T : Set (HSpace n)) (p d : ℕ) : Set (MotionPol n p d) :=
  {f | (∃ k, ∀ u, (Elim.specialize f u).IsHomogeneous k) ∧
    ∀ v : ParamPair n p d, ∀ c : ℂ, c ≠ 0 → ∀ z : Vec n, z ≠ 0 →
      projPt z ∈ fiber T v → eval (Sum.elim (liftPair v c) z) f = 0}

lemma movingRow_mem (T : Set (HSpace n)) (p d : ℕ) :
    movingRow n p d ∈ fiberEqns T p d := by
  refine ⟨⟨1,fun u => by rw [movingRow_eq]; exact row_hom _⟩,?_⟩
  rintro v c _ z hz ⟨w,hw,he⟩
  rw [movingRow_eval]
  exact SupportCertificate.transfer hz he.symm _ hw.2.1

lemma movingTest_mem (T : Set (HSpace n)) (d : ℕ) (r : Fin (n+1)) (L : Rows n p) :
    movingTest d r L ∈ fiberEqns T p d := by
  refine ⟨⟨d,movingTest_hom r L⟩,?_⟩
  rintro v c _ z _ ⟨w,hw,he⟩
  obtain ⟨a,_,e⟩ := same_ray (sphere_ne w) he
  rw [movingTest_eval,e,scale_eval (test_hom _ _ _),hw.2.2,mul_zero,mul_zero]

lemma constant_mem (p d : ℕ) {q : MvPolynomial (Fin (n+1)) ℂ} {k : ℕ}
    (hq : q.IsHomogeneous k)
    (hT : ∀ z : Vec n, z ≠ 0 → projPt z ∈ T → eval z q = 0) :
    rename Sum.inr q ∈ fiberEqns T p d := by
  refine ⟨⟨k,?_⟩,?_⟩
  · intro u
    have h : Elim.specialize (rename Sum.inr q) u = q := by
      apply MvPolynomial.funext
      intro z
      rw [Elim.specialize_eval,eval_rename]
      rfl
    rw [h]
    exact hq
  intro v c _ z hz hm
  rw [eval_rename]
  exact hT z hz (fiber_sub _ _ hm).1

lemma fiberEqns_iff (ht : ProjAlg n T) (v : ParamPair n p d)
    {c : ℂ} (hc : c ≠ 0) {z : Vec n} (hz : z ≠ 0) :
    projPt z ∈ fiber T v ↔
      ∀ f ∈ fiberEqns T p d, eval (Sum.elim (liftPair v c) z) f = 0 := by
  refine ⟨fun hm _ hf => hf.2 v c hc z hz hm,fun h => in_fiber hz ?_ ?_ ?_⟩
  · obtain ⟨E,hE,hT⟩ := ht
    refine (hT _).mpr ⟨z,hz,rfl,?_⟩
    intro q hq
    obtain ⟨k,hk⟩ := hE q hq
    have hm : ∀ w : Vec n, w ≠ 0 → projPt w ∈ T → eval w q = 0 := by
      intro w _ hw
      obtain ⟨w',hw',e,he⟩ := (hT _).mp hw
      obtain ⟨a,_,ha⟩ := same_ray hw' e
      rw [ha,scale_eval hk,he q hq,mul_zero]
    have hq' := h _ (constant_mem p d hk hm)
    rw [eval_rename] at hq'
    exact hq'
  · have hh := h _ (movingRow_mem T p d)
    rwa [movingRow_eval] at hh
  intro r L
  have hh := h _ (movingTest_mem T d r L)
  rw [movingTest_eval] at hh
  exact (mul_eq_zero.mp hh).resolve_left hc

theorem finite_fiber_equations (ht : ProjAlg n T) (p d : ℕ) :
    ∃ F : Finset (MotionPol n p d),
      (∀ f ∈ F, ∃ k, ∀ u, (Elim.specialize f u).IsHomogeneous k) ∧
      ∀ v : ParamPair n p d, ∀ c : ℂ, c ≠ 0 → ∀ z : Vec n, z ≠ 0 →
        (projPt z ∈ fiber T v ↔ ∀ f ∈ F, eval (Sum.elim (liftPair v c) z) f = 0) := by
  let E := fiberEqns T p d
  have hfg : (Ideal.span E).FG := isNoetherian_def.mp inferInstance _
  obtain ⟨D,hD,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := MotionPol n p d) E).mp hfg
  refine ⟨D,fun _ hf => (hD hf).1,?_⟩
  intro v c hc z hz
  rw [fiberEqns_iff ht v hc hz]
  refine ⟨fun h f hf => h f (hD hf),?_⟩
  intro hd
  have hk : Ideal.span E ≤ RingHom.ker (eval (Sum.elim (liftPair v c) z)) := by
    rw [show Ideal.span E = Ideal.span (↑D : Set (MotionPol n p d)) from he]
    exact Ideal.span_le.mpr fun f hf => hd f hf
  exact fun _ hf => hk (Ideal.subset_span hf)

end TeamLoci
end

noncomputable section
namespace TeamLoci
open TeamProjective OMA.S_wp_hodge_conjecture MvPolynomial Set Filter
open scoped Classical Topology
variable {n p d : ℕ} {T : Set (HSpace n)}

def AffineMotion : Prop :=
  ∀ (J : Type) [Fintype J] (n : ℕ) (P : Ideal (MvPolynomial J ℂ)), P.IsPrime →
  ∀ F : Finset (MvPolynomial (J ⊕ Fin (n+1)) ℂ),
   (∀ f ∈ F, ∃ k, ∀ u, (Elim.specialize f u).IsHomogeneous k) →
   ∃ q : MvPolynomial J ℂ, q ∉ P ∧ ∀ u ∈ zeroLocus ℂ P, eval u q ≠ 0 →
     ∀ ε : ℝ, 0 < ε → ∀ᶠ v in 𝓝[zeroLocus ℂ P] u,
       ∃ g : UnitVec n → Vec n, Continuous g ∧
         (∀ z w : UnitVec n, ∀ c : ℂ, ‖c‖ = 1 → w.val = c • z.val → g w = c • g z) ∧
         (∀ z, dist z.val (g z) < ε) ∧
         ∀ z, (∀ f ∈ F, eval (Sum.elim u z.val) f = 0) →
           ∀ f ∈ F, eval (Sum.elim v (g z)) f = 0

lemma outside_cut {S : Set (ParamPair n p d)} {q : ConePol n p d} {s : ParamPair n p d}
    (hs : s ∈ S \ coneCut S q) : ∃ c : ℂ, c ≠ 0 ∧ eval (liftPair s c) q ≠ 0 := by
  by_contra! h
  refine hs.2 ⟨hs.1,?_⟩
  have hc : Continuous (coneEval s q) :=
    continuousOn_univ.mp (coneEval_analytic s q).continuousOn
  have hm : ({0}ᶜ : Set ℂ) ⊆ {c | coneEval s q c = 0} := fun c hd => h c hd
  exact fun c => closure_minimal hm (isClosed_eq hc continuous_const)
    (dense_compl_singleton (0 : ℂ) c)

lemma liftPair_cont (c : ℂ) :
    Continuous (fun v : ParamPair n p d => liftPair v c) := by
  apply continuous_pi
  rintro (i|i)
  · exact (continuous_apply i).comp continuous_fst
  exact continuous_const.mul ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))

lemma liftPair_mem {S : Set (ParamPair n p d)} {s : ParamPair n p d} (hs : s ∈ S)
    {c : ℂ} (hc : c ≠ 0) : liftPair s c ∈ zeroLocus ℂ (coneIdeal S) := by
  refine mem_zeroLocus_iff.mpr fun f hf => ?_
  rw [aeval_eq_eval]
  exact (mem_coneIdeal S f).mp hf _ ⟨s,hs,c,hc,rfl⟩

lemma prime_motion_of_affine_motion (h : AffineMotion) (ht : ProjAlg n T) (p d : ℕ) :
    PrimeMotion T p d := by
  intro S _ hp
  obtain ⟨F,hF,hF'⟩ := finite_fiber_equations ht p d
  obtain ⟨q,hq,hu⟩ := h (ParamAxes n p d) n (coneIdeal S) hp F hF
  refine ⟨q,hq,?_⟩
  intro s ε he
  obtain ⟨c,hc,hcq⟩ := outside_cut s.property
  obtain ⟨δ,hd,hr⟩ := projective_radius n he
  let U := S \ coneCut S q
  let k := fun t : U => liftPair t.val c
  have hk : Continuous k := (liftPair_cont c).comp continuous_subtype_val
  have hm (t : U) : k t ∈ zeroLocus ℂ (coneIdeal S) := liftPair_mem t.property.1 hc
  have hh : Tendsto k (𝓝 s) (𝓝[zeroLocus ℂ (coneIdeal S)] (k s)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hk.continuousAt,Eventually.of_forall hm⟩
  filter_upwards [hh.eventually (hu (k s) (hm s) hcq δ hd)] with t ht'
  obtain ⟨g,hg,hge,hdist,hpres⟩ := ht'
  refine project_motion hg hge (fun z => hr z _ (hdist z)) ?_
  intro z hz
  exact (hF' t.val c hc _ (hr z _ (hdist z)).1).mpr
    (hpres z ((hF' s.val c hc _ (sphere_ne z)).mp hz))

theorem h1_of_affine_motion (hc : AffineConnectivity) (hm : AffineMotion) :
    OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H2_R2.H1 :=
  h1_of_affine hc fun _ p _ _ ht d => prime_motion_of_affine_motion hm ht.1 p d

end TeamLoci
end

noncomputable section
namespace TeamLoci
open OMA.S_wp_hodge_conjecture MvPolynomial Set Filter Metric Motion
open scoped Classical Topology
variable {J : Type} {n : ℕ}

def LocalConnectivity : Prop :=
  ∀ (J : Type) [Fintype J] (P : Ideal (MvPolynomial J ℂ)), P.IsPrime →
    ∀ u ∈ zeroLocus ℂ P, ∀ W ∈ 𝓝 u, ∃ S ∈ 𝓝[zeroLocus ℂ P] u,
      S ⊆ zeroLocus ℂ P ∩ W ∧ IsCompact S ∧ IsPreconnected S

def withCoordinates (F : Finset (Pol J n)) : ↥F ⊕ Fin n → Pol J n :=
  Sum.elim Subtype.val (fun i => X (.inr i))

lemma control_coordinates (F : Finset (Pol J n)) {P : Ideal (MvPolynomial J ℂ)}
    (hp : P.IsPrime) (h : GenericControl J n P)
    (hF : ∀ f ∈ F, ∃ k, ∀ u, (Elim.specialize f u).IsHomogeneous k) :
    ∃ r : MvPolynomial J ℂ, r ∉ P ∧ Control (withCoordinates F) (patch P r) := by
  choose d hd using (fun f : F => hF f f.property)
  have he : ∀ u ∈ patch P 1, ∀ i, Hom (withCoordinates F i) u (Sum.elim d (fun _ => 1) i) := by
    rintro u _ (f|i) z c _
    · change eval (Sum.elim u (c • z)) f.val = c ^ d f * eval (Sum.elim u z) f.val
      rw [← Elim.specialize_eval,← Elim.specialize_eval,scale_eval (hd f u)]
    simp [withCoordinates,value]
  obtain ⟨r,hr,_,hc⟩ := h _ _ _ 1 hp.one_notMem he
  exact ⟨r,hr,hc⟩

lemma coordinate_distance {F : Finset (Pol J (n+1))} {u v : J → ℂ}
    {ε : ℝ} (he : 0 < ε) {z : UnitVec n} {w : Vec n}
    (h : ∀ i, ‖value (withCoordinates F i) v w - value (withCoordinates F i) u z.val‖ ≤
      ε / 2 * ‖value (withCoordinates F i) u z.val‖) :
    dist z.val w < ε := by
  rw [dist_comm,dist_pi_lt_iff he]
  intro i
  have hi := h (.inr i)
  simp only [withCoordinates,Sum.elim_inr,value,eval_X] at hi
  have hn : ‖z.val i‖ ≤ 1 := by simpa using norm_le_pi_norm z.val i
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (hi.trans (mul_le_of_le_one_right (half_pos he).le hn)) (half_lt_self he)

lemma control_zero {F : Finset (Pol J n)} {u v : J → ℂ} {ε : ℝ} {z w : V n}
    (h : ∀ i, ‖value (withCoordinates F i) v w - value (withCoordinates F i) u z‖ ≤
      ε * ‖value (withCoordinates F i) u z‖) (hz : ∀ f ∈ F, eval (Sum.elim u z) f = 0) :
    ∀ f ∈ F, eval (Sum.elim v w) f = 0 := by
  intro f hf
  have hi := h (.inl ⟨f,hf⟩)
  simpa [withCoordinates,value,hz f hf] using hi

theorem affine_motion_of_control (hl : LocalConnectivity)
    (hg : ∀ (J : Type) [Fintype J] (n : ℕ) (P : Ideal (MvPolynomial J ℂ)),
      P.IsPrime → GenericControl J n P) : AffineMotion := by
  intro J _ n P hp F hF
  obtain ⟨r,hr,hc⟩ := control_coordinates F hp (hg _ _ _ hp) hF
  refine ⟨r,hr,?_⟩
  intro u hu hr' ε he
  obtain ⟨W,hW,h⟩ := hc u ⟨hu,hr'⟩ _ (half_pos he)
  have hn : {v | eval v r ≠ 0} ∈ 𝓝 u := (continuous_pol_eval r).continuousAt.eventually_ne hr'
  obtain ⟨S,hS,hm,hcomp,hpre⟩ := hl J P hp u hu _ (inter_mem hn hW)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hcomp
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hpre
  have hs (w : S) : w.val ∈ patch P r ∩ W :=
    ⟨⟨(hm w.property).1,(hm w.property).2.1⟩,(hm w.property).2.2⟩
  obtain ⟨g,hg',_,heq,hd⟩ := h S Subtype.val continuous_subtype_val hs
    ⟨u,mem_of_mem_nhdsWithin hu hS⟩ rfl
  filter_upwards [hS] with v hv
  let w : S := ⟨v,hv⟩
  refine ⟨fun z => g (w,z.val),hg'.comp (continuous_const.prodMk continuous_subtype_val),
    ?_,fun z => coordinate_distance he (hd w z.val),fun z => control_zero (hd w z.val)⟩
  intro z z' c hn' hc'
  change g (w,z'.val) = c • g (w,z.val)
  rw [hc',heq w z.val c (norm_ne_zero_iff.mp (hn' ▸ one_ne_zero))]

theorem h1_of_control (hc : AffineConnectivity) (hl : LocalConnectivity)
    (hg : ∀ (J : Type) [Fintype J] (n : ℕ) (P : Ideal (MvPolynomial J ℂ)),
      P.IsPrime → GenericControl J n P) :
    OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H2_R2.H1 :=
  h1_of_affine_motion hc (affine_motion_of_control hl hg)

end TeamLoci
end

theorem OMA.solution :
    OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H2_R2.H1 :=
  TeamLoci.h1_of_control TeamLoci.Geometry.affine_connected
    TeamLoci.Geometry.connected_neighborhoods fun J _ => TeamLoci.Motion.polynomial_control J
