import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1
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

-- Step wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H2.R1.H3.R2.H2.R1.H2
-- The geometry, motion estimates and original credits below are from
-- Xavier Butler, PR 411709 (Apache-2.0).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/411709
-- The relative motion argument begins after project_extend.
-- Author: Xavier Butler (with AI research assistance).

/-
Scalar incidence detection for algebraically independent hyperplanes

The top reading on projective space can be localized at any point.
For each irreducible component of a section, we take an algebraic spread
in the Segre incidence variety. On its regular locus the base coordinates
and a linear projection of the section give local coordinates. The
complement has smaller dimension, so a relative orientation class there
extends to a closed cycle on the whole spread.

Local degrees over a regular projection fiber detect top cycles. Their
rational vectors determine weights for the given cocycle. The weights
are locally constant under motion of the sheets and agree by connectedness.
The ordered cap of the closed cycle has the same nonzero degree at each
sheet. Its vanishing reading forces the common weight to be zero.
-/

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

def HasRetraction {F : Type} [TopologicalSpace F] (X : Set F) : Prop :=
  ∃ (U : Set F) (r : C(F,F)), IsOpen U ∧ X ⊆ U ∧
    (∀ x ∈ X, r x = x) ∧ ∀ x ∈ U, r x ∈ X

end HodgePair.Rel
end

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

end TeamLoci.Motion
end

noncomputable section
namespace TeamLoci.Motion
open MvPolynomial Set Filter
open scoped Classical Topology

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

end TeamLoci
end

noncomputable section
namespace TeamLoci
open OMA.S_wp_hodge_conjecture MvPolynomial Set Filter Metric Motion
open scoped Classical Topology
variable {J : Type} {n : ℕ}

def withCoordinates (F : Finset (Pol J n)) : ↥F ⊕ Fin n → Pol J n :=
  Sum.elim Subtype.val (fun i => X (.inr i))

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

end TeamLoci
end

-- Singular chains and local homology

-- Local homology adapted from @drdedge, PR 405043, Apache-2.0.
/-
# Uniqueness of the rational top reading

Given a cycle on which one reading is nonzero, its germ at any point
is nonzero. Local homology is cyclic, so subtract a multiple of this
cycle to kill the second germ. Global detection then gives the filling.
Here we construct the generator separately using the affine chart.

The subdivision, prism, full projective charts and local homology lemmas
below are adapted from @William7743, including the W863 constructions of
@tharunekam and projector identities by @AnilAlapati and @matthewalbert-tech.
Source https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/wp-hodge-conjecture.R3.H2.R1.H3.R3.H2.lean
Original statement by @Hennyrick.
Earlier reductions by @zxcipo753 and @Falcury. The source also credits @vavo
and includes work adapted from the following earlier proof.
https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean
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
end PairCompact

-- Boundary-square proof adapted from Xavier Butler, PR 408586, Apache-2.0.
namespace HodgeBarycentricSub2

open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators Classical

/- Section 1: Simplicial face identities and `∂ ∘ ∂ = 0` -/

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

/-- The cycle submodule in each degree, including degree zero. -/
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

theorem cone_support {V : Type*} (a : V) {j : ℕ} (c : Words j V) (t : Word (j+1) V)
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
end W863RegisteredSubdivision

end VerifiedStokes

namespace Route04
open VerifiedStokes.PairCompact OMA.S_wp_hodge_conjecture
open scoped ContDiff
namespace Moving
abbrev Vec (n : ℕ) := Fin (n+1) → ℂ
end Moving

namespace Segre
/-- The registered homogeneous-coordinate projector is real smooth at every
nonzero vector. This coordinate formula holds in all ambient dimensions. -/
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
/- H3Skeleton -/
/-
## The projective k-skeleton and k+1 separating linear forms

Inside a Segre power, cut out all entries whose sum of indices exceeds
k. The k+1 forms are the sums along the remaining levels. For a nonzero
pure tensor the first nonvanishing entry of each vector determines a
unique lowest entry of the tensor, so its level sum cannot vanish.
-/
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
/- H3Ambient -/
/- The concrete full projective space satisfies all of SmoothProj. -/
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
/- H3PrismIndices -/
/-
## An elementary signed prism

On the ith simplex duplicate vertex i. Its two middle faces differ by
the time switch at that vertex. Every other face corresponds to one
simplex of one side prism. The side permutation is an involution.
-/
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
/- H3PrismPath -/
/-
## A prism on the actual set of allowed simplices

We require continuity only along the permitted range. This covers a
rational projective contraction with a base locus disjoint from the chain.
-/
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

/-- The endpoint mass computation is also used by @William7743 in the
H2 candidate, W863NaturalCylinder.constant_mass, lines 2133–2137. -/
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
/- H3PrismChain -/
/-
## A supported singular homotopy formula

Simplices outside the domain receive arbitrary zero images. Faces of
each allowed simplex stay in the domain, so the formula on chains in the
domain is unaffected by that choice.
-/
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
/- H3PrismSupport -/
/- The projected cycle and the signed filling stay in their respective supports. -/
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
/- H3GraphPrism -/
/-
## A homotopy with different source and target

Use the graph of the first map in the product. Only values on the
allowed set need agree with the global maps, and the motion only
needs to be continuous at points above that set.
-/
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
/- H3Fill -/
/-
## Literal fillings and their elementary operations
-/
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
/- H3MVSplit -/
/-
## Two-set subdivision preserving an additional carrier

A chain on Z is split into chains on Z ∩ U and Z ∩ V. Only the
simplices of the input chain need to be covered.
-/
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
/- H3MVConnect -/
/-
## The connecting homomorphism with a prescribed representative

If a+b is a cycle and homologous to a cycle on Z, then the boundary
of a has a homologous representative on Z ∩ U ∩ V. The comparison
itself lives in X ∩ U ∩ V. This allows a second connecting step.
-/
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
/- H3PDRel -/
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
/- H3PDBounds -/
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
/- H3PDBridge -/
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
/- H3PDCut -/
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
/- H3PDExcision -/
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
/- H3PDMap -/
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
/- H3PDNice -/
/-- A compact piece will be chosen inside a chart. All degrees and the
restriction of its unique top class to *any* point are recorded. -/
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
/- H3PDMotion -/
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
/- H3PDSlide -/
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
/- H3PDFoot -/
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
/- H3PDDilate -/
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
/- H3PDLink -/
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
/- H3PDSuspend -/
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
/- H3PDLine -/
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
/- H3PDPoint -/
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
/- H3PDVector -/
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
/- H3PDCompact -/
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
/- H3PDEmbed -/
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
/- H3PDAtlas -/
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
/- H3PDChart -/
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
/- H3PDProjective -/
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
section
variable {K : Set E} {f : E → ℝ} {t u : ℝ}
/- H3PDStrip -/
lemma merge (hu : IsClosed U) (hv : IsClosed V)
    (van : Vanishes (j+1) X (X \ (U ∩ V)))
    (y : Bounds X (X \ U) c) (z : Bounds X (X \ V) c) :
    Bounds X (X \ (U ∪ V)) c := by
  rw [show X \ (U ∩ V) = X \ U ∪ X \ V by ext; simp; tauto] at van
  rw [show X \ (U ∪ V) = (X \ U) ∩ (X \ V) by ext; simp; tauto]
  exact local_inject (Opened.diff hu _) (Opened.diff hv _) van y z

def level (K : Set E) (f : E → ℝ) (t : ℝ) := K ∩ f ⁻¹' {t}
def below (K : Set E) (f : E → ℝ) (t : ℝ) := K ∩ f ⁻¹' Iic t

lemma strip [T2Space E] (p : IsCompact K) (q : Continuous f)
    (h : Bounds X (X \ level K f t) c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ A ⊆ K, (∀ x ∈ A, dist (f x) t < ε) → Bounds X (X \ A) c := by
  obtain ⟨b,ib,e⟩ := h
  let d := c-boundary j b
  have v : t ∉ f '' (K ∩ foot d) := by
    rintro ⟨x,⟨hx,i⟩,eq⟩
    exact (foot_subset e i).2 ⟨hx,eq⟩
  obtain ⟨ε,pe,m⟩ := Metric.isOpen_iff.mp
    (((p.inter_right (foot_compact d).isClosed).image q).isClosed.isOpen_compl) t v
  refine ⟨ε,pe,?_⟩
  intro A sub l
  refine ⟨b,ib,?_⟩
  intro s hs u
  exact ⟨(e _ hs u).1,fun r => m (Metric.mem_ball.mpr (l _ r))
    ⟨_,⟨sub r,foot_in d s hs u⟩,rfl⟩⟩

lemma enlarge_level [T2Space E] (p : IsCompact K) (q : Continuous f)
    (van : Vanishes (j+1) X (X \ level K f t))
    (h : Bounds X (X \ below K f t) c)
    (g : Bounds X (X \ (K ∩ f ⁻¹' Icc t u)) c) (le : t ≤ u) :
    Bounds X (X \ below K f u) c := by
  let A := K ∩ f ⁻¹' Icc t u
  have m : below K f t ∩ A = level K f t := by
    ext x
    exact ⟨fun e => ⟨e.1.1,le_antisymm e.1.2 e.2.2.1⟩,fun e =>
      ⟨⟨e.1,(show f x = t from e.2).le⟩,e.1,(show f x = t from e.2).ge,
        (show f x = t from e.2).le.trans le⟩⟩
  have w : below K f t ∪ A = below K f u := by
    ext x
    exact ⟨fun e => e.elim (fun a => ⟨a.1,le_trans a.2 le⟩) (fun a => ⟨a.1,a.2.2⟩),
      fun e => (le_total (f x) t).elim (fun a => Or.inl ⟨e.1,a⟩)
        (fun a => Or.inr ⟨e.1,a,e.2⟩)⟩
  rw [← w]
  apply merge (p.isClosed.inter (isClosed_Iic.preimage q))
    (p.isClosed.inter (isClosed_Icc.preimage q)) _ h g
  change Vanishes (j+1) X (X \ (below K f t ∩ A))
  rwa [m]
end
section
variable [T2Space E] {K : Set E} {f : E → ℝ}
/- H3PDAcross -/
lemma across (p : IsCompact K) (q : Continuous f) (i : ChainIn X c)
    (h : ∀ t, Bounds X (X \ level K f t) c)
    (v : ∀ t, Vanishes (j+1) X (X \ level K f t)) : Bounds X (X \ K) c := by
  let D := {t | Bounds X (X \ below K f t) c}
  have mono : ∀ {u t}, u ≤ t → t ∈ D → u ∈ D := by
    intro u t le b
    have sub : below K f u ⊆ below K f t := fun x hx => ⟨hx.1,le_trans hx.2 le⟩
    exact Bounds.mono b Subset.rfl (sdiff_subset_sdiff_right sub)
  have near (t) : ∃ ε : ℝ, 0 < ε ∧ ∀ u, dist u t < ε → (u ∈ D ↔ t ∈ D) := by
    obtain ⟨ε,pe,w⟩ := strip p q (h t)
    refine ⟨ε,pe,?_⟩
    intro u du
    rw [Real.dist_eq,abs_lt] at du
    rcases le_total u t with e|e
    · refine ⟨fun b => enlarge_level p q (v u) b (w _ inter_subset_left ?_) e,mono e⟩
      intro x hx
      have a : u ≤ f x ∧ f x ≤ t := hx.2
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith
    · refine ⟨mono e,fun b => enlarge_level p q (v t) b (w _ inter_subset_left ?_) e⟩
      intro x hx
      have a : t ≤ f x ∧ f x ≤ u := hx.2
      rw [Real.dist_eq,abs_lt]
      constructor <;> linarith
  have cl : IsClopen D := by
    constructor
    · rw [← isOpen_compl_iff,Metric.isOpen_iff]
      intro t ht
      obtain ⟨ε,pe,n⟩ := near t
      exact ⟨ε,pe,fun u hu => fun h' => ht ((n u hu).mp h')⟩
    · rw [Metric.isOpen_iff]
      intro t ht
      obtain ⟨ε,pe,n⟩ := near t
      exact ⟨ε,pe,fun u hu => (n u hu).mpr ht⟩
  have ne : D.Nonempty := by
    obtain ⟨r,l⟩ := p.bddBelow_image q.continuousOn
    refine ⟨r-1,Bounds.of_chain (enlarge i ?_)⟩
    intro x hx
    refine ⟨hx,?_⟩
    intro b
    have a : r ≤ f x := l (mem_image_of_mem f b.1)
    have z : f x ≤ r-1 := b.2
    linarith
  obtain ⟨r,l⟩ := p.bddAbove_image q.continuousOn
  have b : r ∈ D := (cl.eq_univ ne).symm ▸ mem_univ r
  exact Bounds.mono b Subset.rfl (sdiff_subset_sdiff_right (fun x hx =>
    show x ∈ below K f r from ⟨hx,l (mem_image_of_mem f hx)⟩))
end
section
variable [T2Space E] {K : Set E}
/- H3PDDetect -/
theorem detect_aux {ι : Type} (f : ι → E → ℝ) (cf : ∀ i, Continuous (f i))
    (h : Local m X) (I : Finset ι) (p : IsCompact K) (s : K ⊆ X)
    (sep : ∀ x ∈ K, ∀ y ∈ K, (∀ i ∈ I, f i x = f i y) → x = y)
    (le : m ≤ j) (z : Rel X (X \ K) c) (b : ∀ x ∈ K, Bounds X (X \ {x}) c) :
    Bounds X (X \ K) c := by
  induction I using Finset.induction_on generalizing K j with
  | empty =>
    by_cases t : K.Nonempty
    · obtain ⟨x,hx⟩ := t
      have sub : K ⊆ {x} := fun y hy => sep y hy x hx (by simp)
      exact (b x hx).mono Subset.rfl (sdiff_subset_sdiff_right sub)
    · rw [not_nonempty_iff_eq_empty.mp t,sdiff_empty]
      exact Bounds.of_chain z.inside
  | @insert i S hi ih =>
    have u (t : ℝ) : level K (f i) t ⊆ K := inter_subset_left
    have cp (t : ℝ) : IsCompact (level K (f i) t) :=
      p.inter_right (isClosed_singleton.preimage (cf i))
    have se (t : ℝ) : ∀ x ∈ level K (f i) t, ∀ y ∈ level K (f i) t,
        (∀ l ∈ S, f l x = f l y) → x = y := by
      intro x hx y hy a
      refine sep x hx.1 y hy.1 ?_
      intro l hl
      rcases Finset.mem_insert.mp hl with e|r
      · subst l
        exact (show f i x = t from hx.2).trans (show f i y = t from hy.2).symm
      exact a _ r
    apply across p (cf i) z.inside
    · intro t
      exact ih (cp t) ((u t).trans s) (se t) le
        (z.enlarge Subset.rfl (sdiff_subset_sdiff_right (u t))) (fun x hx => b x hx.1)
    intro t d hz
    refine ih (cp t) ((u t).trans s) (se t) (le.trans (Nat.le_succ j)) hz ?_
    intro x hx
    exact (h.point x (s hx.1)).1 _ (by omega) d
      (hz.enlarge Subset.rfl (sdiff_subset_sdiff_right (singleton_subset_iff.mpr hx)))

theorem detect {ι : Type} [Fintype ι] (f : ι → E → ℝ) (cf : ∀ i, Continuous (f i))
    (inj : ∀ x y, (∀ i, f i x = f i y) → x = y)
    (h : Local m X) (p : IsCompact K) (s : K ⊆ X) (le : m ≤ j) (z : Rel X (X \ K) c)
    (b : ∀ x ∈ K, Bounds X (X \ {x}) c) : Bounds X (X \ K) c :=
  detect_aux f cf h Finset.univ p s (fun x _ y _ a => inj x y fun i => a i (Finset.mem_univ i))
    le z b
end
end
section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {j k m n : ℕ} {X Y Z U V W : Set E} {a b c : Chain j E}
variable [FiniteDimensional ℝ E]
/- H3PDTop -/
theorem Local.global (h : Local m X) (p : IsCompact X) (le : m ≤ j)
    (i : ChainIn X c) (z : IsCycle c) (b : ∀ x ∈ X, Bounds X (X \ {x}) c) : Fills X c := by
  let d := Module.finrank ℝ E
  let L : E ≃L[ℝ] (Fin d → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [d])
  have sep : ∀ x y : E, (∀ i, L x i = L y i) → x = y := fun _ _ e => L.injective (funext e)
  have a := detect (fun i x => L x i) (fun i => (continuous_apply i).comp L.continuous)
    sep h p Subset.rfl le ⟨i,zero_border z⟩ b
  rw [sdiff_self,Bounds.iff_empty] at a
  exact a

theorem Local.above (h : Local m X) (p : IsCompact X) (lt : m < j)
    (i : ChainIn X c) (z : IsCycle c) : Fills X c :=
  h.global p lt.le i z (fun x hx =>
    (h.point x hx).1 j lt.ne' c ⟨i,zero_border z⟩)

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
lemma no_jump (h : Local j X) (i : ChainIn X c) (z : IsCycle c) :
    IsClopen {x : X | Bounds X (X \ {x.val}) c} := by
  have near (x : X) : ∀ᶠ y : X in 𝓝 x,
      Bounds X (X \ {y.val}) c ↔ Bounds X (X \ {x.val}) c := by
    obtain ⟨K,_,_,⟨O,op,xo,w⟩,_,t⟩ := h.basis x x.property univ isOpen_univ (mem_univ _)
    have e (y : X) (hy : y.val ∈ O) :
        Bounds X (X \ {y.val}) c ↔ Bounds X (X \ K) c :=
      ⟨t _ (w ⟨y.property,hy⟩) _ ⟨i,zero_border z⟩,
        fun g => g.mono Subset.rfl (sdiff_subset_sdiff_right
          (singleton_subset_iff.mpr (w ⟨y.property,hy⟩)))⟩
    have v : Continuous (fun y : ↥X => (y.val : E)) := continuous_subtype_val
    filter_upwards [(op.preimage v).mem_nhds (show x ∈ (fun y : ↥X => y.val) ⁻¹' O from xo)] with y hy
    exact (e y hy).trans (e x xo).symm
  refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_),isOpen_iff_mem_nhds.mpr ?_⟩
  · intro x hx
    filter_upwards [near x] with y hy
    exact fun b => hx (hy.mp b)
  · intro x hx
    filter_upwards [near x] with y hy
    exact hy.mpr hx

theorem Local.all_points (h : Local j X) (p : IsCompact X) (con : IsPreconnected X)
    (i : ChainIn X c) (z : IsCycle c) (b : ¬ Fills X c) :
    ∀ x ∈ X, ¬ Bounds X (X \ {x}) c := by
  have : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.mp con
  intro x hx a
  have e := (no_jump h i z).eq_univ ⟨⟨x,hx⟩,a⟩
  apply b
  refine h.global p le_rfl i z ?_
  intro y hy
  exact (show (⟨y,hy⟩ : X) ∈ {x : X | Bounds X (X \ {x.val}) c} from e.symm ▸ mem_univ _)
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

noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set Filter Metric MvPolynomial TeamLoci TeamLoci.Geometry TeamProjective
open scoped Topology Classical
variable {n d p : ℕ} {Y Z : Set (HSpace n)}

variable {I : Type} {k : Subfield ℂ}

lemma expansion {ι : Type} (b : Module.Basis ι k ℂ) (P : MvPolynomial I ℂ) :
    ∃ (s : Finset ι) (q : ι → MvPolynomial I k), (∀ i ∉ s, q i = 0) ∧
      ∀ z : I → ℂ, eval z P = ∑ i ∈ s, aeval z (q i) * b i := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨(b.repr c).support,fun i => C (b.repr c i),?_,fun z => ?_⟩
    · intro i hi
      simp only [Finsupp.notMem_support_iff.mp hi,map_zero]
    rw [eval_C]
    have h := b.linearCombination_repr c
    rw [Finsupp.linearCombination_apply,Finsupp.sum] at h
    simp only [aeval_C]
    exact h.symm
  | add p r hp hr =>
    obtain ⟨s,q,hs,hq⟩ := hp
    obtain ⟨t,w,ht,hw⟩ := hr
    refine ⟨s ∪ t,fun i => q i + w i,?_,fun z => ?_⟩
    · intro i hi
      simp only [Finset.mem_union,not_or] at hi
      simp only [hs i hi.1,ht i hi.2,add_zero]
    simp only [map_add,hq,hw,add_mul,Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_subset Finset.subset_union_left (fun i _ hi => by rw [hs i hi,map_zero,zero_mul])
    exact Finset.sum_subset Finset.subset_union_right (fun i _ hi => by rw [ht i hi,map_zero,zero_mul])
  | mul_X p j hp =>
    obtain ⟨s,q,hs,hq⟩ := hp
    refine ⟨s,fun i => q i * X j,fun i hi => by simp only [hs i hi,zero_mul],fun z => ?_⟩
    rw [map_mul,hq,Finset.sum_mul,eval_X]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,aeval_X,mul_right_comm]

def promote (z : I → k) : I → ℂ := algebraMap k ℂ ∘ z

lemma aeval_promote (z : I → k) (q : MvPolynomial I k) :
    aeval (promote z) q = algebraMap k ℂ (eval z q) := by
  rw [promote,aeval_algebraMap_apply,aeval_eq_eval]

lemma lift_point {J : Ideal (MvPolynomial I k)} {z : I → k} (hz : z ∈ zeroLocus k J) :
    promote z ∈ zeroLocus ℂ J := by
  intro q hq
  rw [promote,aeval_algebraMap_apply,hz _ hq,map_zero]

lemma descend_test (P : MvPolynomial I ℂ) (z : I → ℂ) (h : eval z P ≠ 0)
    (k : Subfield ℂ) :
    ∃ q : MvPolynomial I k, aeval z q ≠ 0 ∧
      ∀ x : I → k, eval (promote x) P = 0 → aeval x q = 0 := by
  let b := Module.Free.chooseBasis k ℂ
  obtain ⟨s,q,_,hQ⟩ := expansion b P
  obtain ⟨i,hi,hn⟩ : ∃ i ∈ s, aeval z (q i) ≠ 0 := by
    by_contra! he
    exact h ((hQ z).trans (Finset.sum_eq_zero fun i hi => by rw [he i hi,zero_mul]))
  refine ⟨q i,hn,fun x hx => ?_⟩
  rw [hQ] at hx
  simp only [aeval_promote] at hx
  rw [aeval_eq_eval]
  exact linearIndependent_iff'.mp b.linearIndependent s (fun i => eval x (q i)) hx i hi

lemma field_vanish {T : Set (I → ℂ)} (q : MvPolynomial I ℂ) :
    q ∈ vanishingIdeal ℂ T ↔ ∀ z ∈ T, eval z q = 0 := by
  simp only [mem_vanishingIdeal_iff,aeval_eq_eval]

lemma geometric_prime [Finite I] [IsAlgClosed k] (J : Ideal (MvPolynomial I k))
    (h : J.IsPrime) : (vanishingIdeal ℂ (zeroLocus ℂ J)).IsPrime := by
  have hh := MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ↥k) J
  constructor
  · have hn : (zeroLocus k J).Nonempty := by
      by_contra! he
      rw [he,vanishingIdeal_empty] at hh
      exact h.ne_top hh.symm
    obtain ⟨z,hz⟩ := hn
    rw [Ideal.ne_top_iff_one]
    intro he
    exact one_ne_zero ((map_one _).symm.trans ((field_vanish _).mp he _ (lift_point hz)))
  intro p q hpq
  by_contra! hn
  obtain ⟨u,hu⟩ := hn
  rw [field_vanish] at u hu hpq
  push Not at u hu
  obtain ⟨x,hx,hpx⟩ := u
  obtain ⟨y,hy,hqy⟩ := hu
  obtain ⟨f,hf,hfp⟩ := descend_test p x hpx k
  obtain ⟨g,hg,hgq⟩ := descend_test q y hqy k
  have hm : f*g ∈ J := by
    rw [← hh,mem_vanishingIdeal_iff]
    intro z hz
    have he := hpq (promote z) (lift_point hz)
    rw [map_mul] at he ⊢
    exact mul_eq_zero.mpr ((mul_eq_zero.mp he).imp (hfp z) (hgq z))
  exact (h.mem_or_mem hm).elim (fun hf' => hf (hx _ hf')) (fun hg' => hg (hy _ hg'))

lemma closure_eq (J : Ideal (MvPolynomial I k)) :
    zeroLocus ℂ (vanishingIdeal ℂ (zeroLocus ℂ J)) = zeroLocus ℂ J := by
  apply Subset.antisymm _ (zeroLocus_vanishingIdeal_le _)
  intro x hx q hq
  have he : map (algebraMap k ℂ) q ∈ vanishingIdeal ℂ (zeroLocus ℂ J) := by
    rw [field_vanish]
    intro y hy
    rw [eval_map]
    exact hy q hq
  have hz := hx _ he
  rw [aeval_eq_eval,eval_map] at hz
  exact hz

end Incidence
end

noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set Filter Metric MvPolynomial TeamLoci TeamLoci.Geometry TeamProjective
open scoped Topology Classical
variable {n d p : ℕ} {Y Z : Set (HSpace n)}

abbrev Both (n : ℕ) := Fin (n+1) ⊕ Fin (n+1)
def anchor (b : Vec n) (Y : Set (HSpace n)) :=
  {x : Both n → ℂ | ∃ (t : ℂ) (z : Vec n), z ∈ reps Y ∧ Sum.elim (t • b) z = x}

abbrev anchorIdeal (k : Subfield ℂ) (b : Vec n) (Y : Set (HSpace n)) :=
  vanishingIdeal k (anchor b Y)

abbrev spread (k : Subfield ℂ) (b : Vec n) (Y : Set (HSpace n)) :=
  zeroLocus ℂ (anchorIdeal k b Y)

variable {k : Subfield ℂ} {b l z : Vec n}

lemma spread_contains (hz : z ∈ reps Y) (t : ℂ) :
    Sum.elim (t • b) z ∈ spread k b Y := zeroLocus_vanishingIdeal_le _ ⟨t,z,hz,rfl⟩

lemma anchor_coeff (P : MvPolynomial (Both n) k) :
    P ∈ anchorIdeal k b Y ↔ ∀ t : ℂ, ∀ z ∈ reps Y, aeval (Sum.elim (t • b) z) P = 0 := by
  rw [anchorIdeal,mem_vanishingIdeal_iff]
  refine ⟨fun h t z hz => h _ ⟨t,z,hz,rfl⟩,?_⟩
  rintro h _ ⟨t,z,hz,rfl⟩
  exact h t z hz

lemma one_parameter {I : Type} (P : MvPolynomial I k) (x y : I → ℂ) :
    ∃ f : Polynomial ℂ, ∀ t : ℂ, f.eval t = aeval (x + t • (y-x)) P := by
  obtain ⟨f,hf⟩ := poly_path x y (map (algebraMap k ℂ) P)
  exact ⟨f,fun t => by rw [hf,eval_map,aeval_def]⟩

lemma left_curve (P : MvPolynomial (Both n) k) (l z : Vec n) :
    ∃ f : Polynomial ℂ, ∀ t : ℂ, f.eval t = aeval (Sum.elim (t • l) z) P := by
  obtain ⟨f,hf⟩ := one_parameter P (Sum.elim 0 z) (Sum.elim l z)
  refine ⟨f,fun t => ?_⟩
  rw [hf]
  congr 2
  funext i
  cases i <;> simp

lemma right_curve (P : MvPolynomial (Both n) k) (l z : Vec n) :
    ∃ f : Polynomial ℂ, ∀ t : ℂ, f.eval t = aeval (Sum.elim l (t • z)) P := by
  obtain ⟨f,hf⟩ := one_parameter P (Sum.elim l 0) (Sum.elim l z)
  refine ⟨f,fun t => ?_⟩
  rw [hf]
  congr 2
  funext i
  cases i <;> simp

lemma same_scalar {P Q : MvPolynomial (Both n) k} {u v : ℂ} {x y : Vec n}
    (hp : aeval (Sum.elim (u • b) x) P ≠ 0) (hq : aeval (Sum.elim (v • b) y) Q ≠ 0) :
    ∃ t : ℂ, aeval (Sum.elim (t • b) x) P ≠ 0 ∧ aeval (Sum.elim (t • b) y) Q ≠ 0 := by
  obtain ⟨f,hf⟩ := left_curve P b x
  obtain ⟨g,hg⟩ := left_curve Q b y
  have hn : f * g ≠ 0 := mul_ne_zero (fun h => hp (by rw [← hf,h,Polynomial.eval_zero]))
    (fun h => hq (by rw [← hg,h,Polynomial.eval_zero]))
  by_contra! he
  apply hn
  apply Polynomial.funext
  intro t
  rw [Polynomial.eval_zero,Polynomial.eval_mul,hf,hg]
  exact mul_eq_zero.mpr (or_iff_not_imp_left.mpr (he t))

lemma anchor_prime (h : irr Y) : (anchorIdeal k b Y).IsPrime := by
  constructor
  · obtain ⟨z,hz⟩ := reps_ne h
    rw [Ideal.ne_top_iff_one,anchor_coeff]
    intro h'
    simpa using h' 1 z hz
  intro p q hpq
  rw [anchor_coeff] at hpq
  rw [anchor_coeff,anchor_coeff]
  by_contra! he
  obtain ⟨⟨u,x,hx,hp⟩,⟨v,y,hy,hq⟩⟩ := he
  obtain ⟨t,ht,ht'⟩ := same_scalar hp hq
  let spec := fun r : MvPolynomial (Both n) k =>
    Elim.specialize (map (algebraMap k ℂ) r) (t • b)
  have hs (r) (z : Vec n) : eval z (spec r) = aeval (Sum.elim (t • b) z) r := by
    rw [show spec r = _ from rfl,Elim.specialize_eval,eval_map,aeval_def]
  have hh : spec p * spec q ∈ vanishingIdeal ℂ (reps Y) := by
    rw [reps_vanish]
    intro z hz
    rw [map_mul,hs,hs,← map_mul]
    exact hpq t z hz
  rcases h.mem_or_mem hh with hh|hh
  · exact ht ((hs _ _).symm.trans (reps_vanish.mp hh x hx))
  exact ht' ((hs _ _).symm.trans (reps_vanish.mp hh y hy))

theorem spread_prime [IsAlgClosed k] (h : irr Y) :
    (vanishingIdeal ℂ (spread k b Y)).IsPrime :=
  geometric_prime _ (anchor_prime h)

lemma dilate_coeff (q : MvPolynomial (Both n) k) (c d : k) :
    ∃ r : MvPolynomial (Both n) k, ∀ l z : Vec n,
      aeval (Sum.elim l z) r = aeval (Sum.elim ((c : ℂ) • l) ((d : ℂ) • z)) q := by
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨C a,by simp⟩
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    exact ⟨u+v,fun l z => by rw [map_add,map_add,hu,hv]⟩
  | mul_X q i hq =>
    obtain ⟨u,hu⟩ := hq
    refine ⟨u * (C (Sum.elim (fun _ => c) (fun _ => d) i) * X i),fun l z => ?_⟩
    cases i <;> simp only [map_mul,hu,aeval_X,aeval_C,Sum.elim_inl,Sum.elim_inr,
      Pi.smul_apply,smul_eq_mul] <;> rfl

lemma spread_smul_k (h : Sum.elim l z ∈ spread k b Y) (c d : k) (hd : d ≠ 0) :
    Sum.elim ((c : ℂ) • l) ((d : ℂ) • z) ∈ spread k b Y := by
  intro q hq
  obtain ⟨r,hr⟩ := dilate_coeff q c d
  rw [← hr]
  apply h
  rw [anchor_coeff]
  intro t w hw
  rw [hr,smul_smul]
  exact (anchor_coeff _).mp hq _ _ (reps_smul hw (by exact_mod_cast hd))

lemma on_ground {f : Polynomial ℂ} (h : ∀ c : k, c ≠ 0 → f.eval (c : ℂ) = 0) : f = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  have hn : (k : Set ℂ).Infinite := Set.infinite_coe_iff.mp inferInstance
  apply (hn.sdiff (finite_singleton 0)).mono
  rintro x ⟨hx,hne⟩
  exact h ⟨x,hx⟩ (fun e => hne (congrArg Subtype.val e))

theorem spread_smul (h : Sum.elim l z ∈ spread k b Y) (c d : ℂ) :
    Sum.elim (c • l) (d • z) ∈ spread k b Y := by
  intro q hq
  obtain ⟨f,hf⟩ := left_curve q l (d • z)
  have hz : f = 0 := by
    apply on_ground (k := k)
    intro t _
    obtain ⟨g,hg⟩ := right_curve q ((t : ℂ) • l) z
    have hg' : g = 0 := on_ground (k := k) fun u hu => by
      rw [hg]
      exact spread_smul_k h t u hu q hq
    rw [hf,← hg,hg',Polynomial.eval_zero]
  rw [← hf,hz,Polynomial.eval_zero]

theorem spread_into_X {T : Set (HSpace n)}
    (hT : ∃ S : Set (MvPolynomial (Fin (n+1)) k), ∀ z : Vec n, z ≠ 0 →
      (projPt z ∈ T ↔ ∀ q ∈ S, aeval z q = 0))
    (hy : Y ⊆ T) (h : Sum.elim l z ∈ spread k b Y) (hz : z ≠ 0) : projPt z ∈ T := by
  obtain ⟨S,he⟩ := hT
  apply (he _ hz).mpr
  intro q hq
  have hh (v w : Vec n) :
      aeval (Sum.elim v w) (rename Sum.inr q) = aeval w q := by
    rw [aeval_rename]
    rfl
  rw [← hh l z]
  apply h
  rw [anchor_coeff]
  intro _ w hw
  rw [hh]
  exact (he _ hw.1).mp (hy hw.2) q hq

theorem spread_incident (hy : ∀ w ∈ reps Y, ∑ i, b i * w i = 0)
    (h : Sum.elim l z ∈ spread k b Y) : ∑ i, l i * z i = 0 := by
  let P : MvPolynomial (Both n) k := ∑ i : Fin (n+1), X (.inl i) * X (.inr i)
  have he (v w : Vec n) : aeval (Sum.elim v w) P = ∑ i, v i * w i := by simp [P]
  rw [← he]
  apply h
  rw [anchor_coeff]
  intro t w hw
  simp only [he,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,hy w hw,mul_zero]

end Incidence
end

noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set Filter Metric MvPolynomial TeamLoci TeamLoci.Geometry TeamProjective
open scoped Topology Classical
variable {n d p : ℕ} {Y Z : Set (HSpace n)}

def paramField (k : Subfield ℂ) (b : Vec n) :=
  IntermediateField.adjoin k (range (fun i : Fin n => b i.succ / b 0))

def Encodes (k : Subfield ℂ) (b : Vec n) (f : Vec n → ℂ) : Prop :=
  ∃ (P Q : MvPolynomial (Both n) k), aeval (Sum.elim b (0 : Vec n)) Q ≠ 0 ∧
    ∀ (t : ℂ) (z : Vec n),
      aeval (Sum.elim (t • b) z) P = aeval (Sum.elim (t • b) (0 : Vec n)) Q * f z

variable {k : Subfield ℂ} {b z : Vec n} {f g : Vec n → ℂ}

lemma eval_empty (P : MvPolynomial (Both n) k) :
    ∃ Q : MvPolynomial (Both n) k,
      ∀ l z : Vec n, aeval (Sum.elim l z) Q = aeval (Sum.elim l (0 : Vec n)) P := by
  obtain ⟨Q,hQ⟩ := dilate_coeff P 1 0
  exact ⟨Q,fun l z => by simpa using hQ l z⟩

lemma Encodes.add (hf : Encodes k b f) (hg : Encodes k b g) :
    Encodes k b (fun z => f z + g z) := by
  obtain ⟨P,Q,hQ,hf⟩ := hf
  obtain ⟨U,V,hV,hg⟩ := hg
  obtain ⟨q,hq⟩ := eval_empty Q
  obtain ⟨v,hv⟩ := eval_empty V
  refine ⟨P*v+U*q,Q*V,by rw [map_mul]; exact mul_ne_zero hQ hV,fun t z => ?_⟩
  simp only [map_add,map_mul,hf,hg,hq,hv]
  ring

lemma Encodes.mul (hf : Encodes k b f) (hg : Encodes k b g) :
    Encodes k b (fun z => f z * g z) := by
  obtain ⟨P,Q,hQ,hf⟩ := hf
  obtain ⟨U,V,hV,hg⟩ := hg
  refine ⟨P*U,Q*V,by rw [map_mul]; exact mul_ne_zero hQ hV,fun t z => ?_⟩
  simp only [map_mul,hf,hg]
  ring

lemma Encodes.const {c : ℂ} (hc : c ∈ k) : Encodes k b (fun _ => c) := by
  exact ⟨C ⟨c,hc⟩,1,by simp,fun _ _ => by simp; rfl⟩

lemma Encodes.inv {c : ℂ} (hf : Encodes k b (fun _ => c)) :
    Encodes k b (fun _ => c⁻¹) := by
  by_cases hc : c = 0
  · rw [hc,inv_zero]
    exact Encodes.const k.zero_mem
  obtain ⟨P,Q,hQ,hf⟩ := hf
  obtain ⟨q,hq⟩ := eval_empty Q
  refine ⟨q,P,?_,fun t z => ?_⟩
  · have hp := hf 1 0
    rw [one_smul] at hp
    rw [hp]
    exact mul_ne_zero hQ hc
  rw [hq,hf,mul_inv_cancel_right₀ hc]

lemma Encodes.param (hb : b 0 ≠ 0) {c : ℂ} (hc : c ∈ paramField k b) :
    Encodes k b (fun _ => c) := by
  induction hc using IntermediateField.adjoin_induction k with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    refine ⟨X (.inl i.succ),X (.inl 0),by simpa using hb,fun t z => ?_⟩
    simp only [aeval_X,Sum.elim_inl,Pi.smul_apply,smul_eq_mul]
    rw [mul_assoc,mul_div_cancel₀ _ hb]
  | algebraMap x => exact Encodes.const x.property
  | add _ _ _ _ hx hy => exact hx.add hy
  | mul _ _ _ _ hx hy => exact hx.mul hy
  | inv _ _ hx => exact hx.inv

lemma Encodes.coord (i : Fin (n+1)) : Encodes k b (fun z => z i) :=
  ⟨X (.inr i),1,by simp,by simp⟩

lemma Encodes.sum {I : Type} (s : Finset I) {f : I → Vec n → ℂ}
    (hf : ∀ i, Encodes k b (f i)) : Encodes k b (fun z => ∑ i ∈ s, f i z) := by
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact Encodes.const k.zero_mem
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (hf i).add ih

lemma Encodes.transfer (hf : Encodes k b f) (hz : Sum.elim b z ∈ spread k b Y)
    (hy : ∀ w ∈ reps Y, f w = 0) : f z = 0 := by
  obtain ⟨P,Q,hQ,he⟩ := hf
  have he' := he 1 z
  rw [one_smul] at he'
  apply (mul_eq_zero.mp (he'.symm.trans (hz _ ?_))).resolve_left hQ
  rw [anchor_coeff]
  intro t w hw
  rw [he,hy _ hw,mul_zero]

variable {L : RowsAt n p}

lemma Encodes.linear (h : ∀ i j, L i j ∈ k) (i : Fin (p+1)) :
    Encodes k b (fun z => linearProj L z i) := by
  simp only [linearProj,row_eval]
  exact Encodes.sum _ fun j => (Encodes.const (h i j)).mul (Encodes.coord j)

lemma Encodes.polynomial (hb : b 0 ≠ 0) (h : ∀ i j, L i j ∈ k)
    (Q : MvPolynomial (Fin (p+1)) (paramField k b)) :
    Encodes k b (fun z => aeval (linearProj L z) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C]
    exact Encodes.param hb c.property
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X q i hq => simp only [map_mul,aeval_X]; exact hq.mul (Encodes.linear h i)

lemma Encodes.univariate (hb : b 0 ≠ 0) (h : ∀ i j, L i j ∈ k)
    (P : Polynomial (MvPolynomial (Fin (p+1)) (paramField k b))) (i : Fin (n+1)) :
    Encodes k b (fun z => (P.map (aeval (linearProj L z)).toRingHom).eval (z i)) := by
  induction P using Polynomial.induction_on with
  | C c =>
    simp only [Polynomial.map_C,Polynomial.eval_C]
    exact Encodes.polynomial hb h c
  | add p q hp hq =>
    simp only [Polynomial.map_add,Polynomial.eval_add]
    exact hp.add hq
  | monomial m a ih =>
    simp only [pow_succ,← mul_assoc,Polynomial.map_mul,Polynomial.eval_mul,Polynomial.map_X,
      Polynomial.eval_X]
    simp only [Polynomial.map_mul,Polynomial.eval_mul] at ih
    exact ih.mul (Encodes.coord i)

end Incidence
end

noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set Filter Metric MvPolynomial TeamLoci TeamLoci.Geometry TeamProjective
open scoped Topology Classical
variable {n d p : ℕ} {Y Z : Set (HSpace n)}
variable {k : Subfield ℂ} {b z : Vec n} {L : RowsAt n p}

lemma coord_integral_small (h : Avoids Y L) (hy : ProjAlg n Y)
    (K : IntermediateField k ℂ) [Algebra.IsAlgebraic K ℂ] (i : Fin (n+1)) :
    ∃ P : Polynomial (MvPolynomial (Fin (p+1)) K), P.Monic ∧
      ∀ w ∈ reps Y, (P.map (aeval (linearProj L w)).toRingHom).eval (w i) = 0 := by
  have : Algebra.IsIntegral K ℂ := Algebra.IsAlgebraic.isIntegral
  let f := MvPolynomial.map (σ := Fin (p+1)) (algebraMap K ℂ)
  let _ : Algebra (MvPolynomial (Fin (p+1)) K) (Pol p) := MvPolynomial.algebraMvPolynomial
  have hf : f.IsIntegral := fun x =>
    Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin (p+1)) K) x
  let x := Ideal.Quotient.mk (repIdeal Y) (X i)
  let g := (coordMap Y L).comp f
  obtain ⟨P,hP,hp⟩ := RingHom.IsIntegral.trans f (coordMap Y L) hf (coord_integral h hy) x
  refine ⟨P,hP,fun w hw => ?_⟩
  have hh : (atPoint hw).comp (Polynomial.eval₂RingHom g x) =
      Polynomial.eval₂RingHom (aeval (linearProj L w)).toRingHom (w i) := by
    apply Polynomial.ringHom_ext
    · intro q
      simp only [RingHom.comp_apply,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C]
      change (atPoint hw).comp (coordMap Y L) (f q) = aeval (linearProj L w) q
      rw [atPoint_coord,eval_map,aeval_def]
    simp only [RingHom.comp_apply,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,x,atPoint_mk,eval_X]
  rw [Polynomial.eval_map]
  exact (DFunLike.congr_fun hh P).symm.trans ((congrArg (atPoint hw) hp).trans (map_zero _))

lemma spread_avoids (h : Avoids Y L) (hy : ProjAlg n Y) (hb : b 0 ≠ 0)
    (hl : ∀ i j, L i j ∈ k) [Algebra.IsAlgebraic (paramField k b) ℂ]
    (hz : Sum.elim b z ∈ spread k b Y) (he : linearProj L z = 0) : z = 0 := by
  funext i
  by_contra hne
  obtain ⟨P,hP,hp⟩ := coord_integral_small h hy (paramField k b) i
  apply (hP.map (aeval (0 : Vec p)).toRingHom).ne_zero
  apply Polynomial.funext
  intro t
  have hw := spread_smul hz 1 (t / z i)
  rw [one_smul] at hw
  have hh := (Encodes.univariate hb hl P i).transfer hw hp
  rw [linearProj_smul,he,smul_zero,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ t hne] at hh
  exact hh.trans Polynomial.eval_zero.symm

def spreadTests (k : Subfield ℂ) (b : Vec n) (Y : Set (HSpace n)) :=
  MvPolynomial.map (algebraMap k ℂ) '' (anchorIdeal k b Y : Set (MvPolynomial (Both n) k))

lemma spreadTests_iff {l : Vec n} :
    Sum.elim l z ∈ spread k b Y ↔
      ∀ q ∈ spreadTests k b Y, eval (Sum.elim l z) q = 0 := by
  constructor
  · rintro h _ ⟨q,hq,rfl⟩
    rw [eval_map]
    exact h q hq
  intro h q hq
  have hh := h _ ⟨q,hq,rfl⟩
  rw [eval_map] at hh
  exact hh

theorem spread_avoidance (h : Avoids Y L) (hy : ProjAlg n Y) (hb : b 0 ≠ 0)
    (hl : ∀ i j, L i j ∈ k) [Algebra.IsAlgebraic (paramField k b) ℂ] :
    ∃ P : Pol n, eval b P ≠ 0 ∧ ∀ l : Vec n, eval l P ≠ 0 → ∀ z : Vec n,
      Sum.elim l z ∈ spread k b Y → linearProj L z = 0 → z = 0 := by
  let E := spreadTests k b Y ∪ range (fun i => rename Sum.inr (row (L i)))
  have hn : ¬ Elim.hit E b := by
    rintro ⟨a,ha⟩
    apply sphere_ne a
    apply spread_avoids h hy hb hl
    · apply spreadTests_iff.mpr
      intro q hq
      simpa using ha q (.inl hq) 1
    funext j
    have hh := ha _ (.inr ⟨j,rfl⟩) 1
    rw [one_smul,eval_rename] at hh
    exact hh
  obtain ⟨Q,hQ,hv⟩ := Elim.certificate E _ ((Elim.miss _ _).mp hn)
  refine ⟨Q,hQ,fun l hh w hw he => hv _ hh w ((Elim.vanishes _ _ _).mpr ?_)⟩
  rintro q (hq|⟨j,rfl⟩) t
  · have ht := spread_smul hw 1 t
    rw [one_smul] at ht
    exact spreadTests_iff.mp ht _ hq
  rw [eval_rename]
  change linearProj L (t • w) j = 0
  rw [linearProj_smul,he,smul_zero,Pi.zero_apply]

abbrev BaseAxes (n p : ℕ) := Fin (n+1) ⊕ Fin (p+1)

def blockProj (L : RowsAt n p) (u : Both n → ℂ) : BaseAxes n p → ℂ :=
  Sum.elim (u ∘ Sum.inl) (linearProj L (u ∘ Sum.inr))

@[simp] lemma blockProj_apply (l z : Vec n) :
    blockProj L (Sum.elim l z) = Sum.elim l (linearProj L z) := rfl

lemma blockProj_cont (L : RowsAt n p) : Continuous (blockProj L) := by
  apply continuous_pi
  rintro (i|j)
  · exact continuous_apply _
  exact (continuous_pol_eval (row (L j))).comp (continuous_pi (fun _ => continuous_apply _))

end Incidence
end

noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set Filter Metric MvPolynomial TeamLoci TeamLoci.Geometry TeamProjective
open scoped Topology Classical
variable {n d p : ℕ} {Y Z : Set (HSpace n)}
variable {k : Subfield ℂ} {b : Vec n} {L : RowsAt n p}

lemma on_param {P : MvPolynomial (Fin (n+1)) k} (hb : b 0 ≠ 0)
    (ha : AlgebraicIndependent k (fun i : Fin n => b i.succ / b 0))
    (h : ∀ t : ℂ, aeval (t • b) P = 0) : P = 0 := by
  refine MvPolynomial.funext_set (fun _ => univ \ {0})
    (fun _ => infinite_univ.sdiff (finite_singleton _)) fun x hx => ?_
  have hx' : x 0 ≠ 0 := (hx 0 (mem_univ _)).2
  let f : Fin (n+1) → MvPolynomial (Fin n) k :=
    Fin.cons (C (x 0)) (fun i => C (x 0) * X i)
  have hq : bind₁ f P = 0 := by
    apply ha.eq_zero_of_aeval_eq_zero
    rw [aeval_bind₁]
    refine Eq.trans ?_ (h ((algebraMap k ℂ (x 0)) / b 0))
    congr 2
    funext j
    cases j using Fin.cases with
    | zero =>
      simp only [f,Fin.cons_zero,aeval_C,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hb]
    | succ j =>
      simp only [f,Fin.cons_succ,map_mul,aeval_C,aeval_X,Pi.smul_apply,smul_eq_mul]
      ring
  have ht := congrArg (aeval (fun i : Fin n => x i.succ / x 0)) hq
  rw [aeval_bind₁,map_zero] at ht
  have he : (fun j => aeval (fun i : Fin n => x i.succ / x 0) (f j)) = x := by
    funext j
    cases j using Fin.cases <;> simp [f,mul_div_cancel₀ _ hx']
  rw [he,aeval_eq_eval] at ht
  rw [ht,map_zero]

lemma on_block {P : MvPolynomial (BaseAxes n p) k} (hb : b 0 ≠ 0)
    (ha : AlgebraicIndependent k (fun i : Fin n => b i.succ / b 0))
    (h : ∀ t : ℂ, ∀ y : Vec p, aeval (Sum.elim (t • b) y) P = 0) : P = 0 := by
  apply MvPolynomial.funext
  intro x
  let f : BaseAxes n p → MvPolynomial (Fin (n+1)) k :=
    Sum.elim X (fun i => C (x (.inr i)))
  have hq : bind₁ f P = 0 := by
    apply on_param hb ha
    intro t
    rw [aeval_bind₁]
    refine Eq.trans ?_ (h t (fun j => algebraMap k ℂ (x (.inr j))))
    congr 2
    funext j
    cases j <;> simp [f]
  have ht := congrArg (aeval (x ∘ Sum.inl)) hq
  rw [aeval_bind₁,map_zero] at ht
  have he : (fun j => aeval (x ∘ Sum.inl) (f j)) = x := by
    funext j
    cases j <;> simp [f]
  rw [he,aeval_eq_eval] at ht
  rw [ht,map_zero]

lemma generic_block {P : MvPolynomial (BaseAxes n p) k} (hb : b 0 ≠ 0)
    (ha : AlgebraicIndependent k (fun i : Fin n => b i.succ / b 0)) (hP : P ≠ 0) :
    ∃ (t : ℂ) (y : Vec p), t ≠ 0 ∧ y 0 ≠ 0 ∧ aeval (Sum.elim (t • b) y) P ≠ 0 := by
  by_contra! he
  apply mul_ne_zero (mul_ne_zero (X_ne_zero (.inl 0)) (X_ne_zero (.inr 0))) hP
  apply on_block hb ha
  intro t y
  simp only [map_mul,aeval_X,Sum.elim_inl,Sum.elim_inr,Pi.smul_apply,smul_eq_mul]
  by_cases ht : t = 0
  · simp [ht]
  by_cases hy : y 0 = 0
  · simp [hy]
  rw [he t y ht hy,mul_zero]

lemma block_dominant (h : Avoids Y L) (hy : ProjAlg n Y) (hi : irr Y)
    (hm : Minimal Y p) (hb : b 0 ≠ 0)
    (ha : AlgebraicIndependent k (fun i : Fin n => b i.succ / b 0))
    (P : MvPolynomial (BaseAxes n p) k)
    (hv : ∀ x ∈ anchor b Y, aeval (blockProj L x) P = 0) : P = 0 := by
  by_contra hP
  obtain ⟨t,y,_,hy',hn⟩ := generic_block hb ha hP
  obtain ⟨z,hz,rfl⟩ := minimal_hits h hy (reps_ne hi) hm y (fun e => hy' (congrFun e 0))
  have he := hv (Sum.elim (t • b) z) ⟨t,z,hz,rfl⟩
  rw [blockProj_apply] at he
  exact hn he

end Incidence
end

noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set Filter Metric MvPolynomial TeamLoci TeamLoci.Geometry TeamProjective
open scoped Topology Classical
variable {n d p : ℕ} {Y Z : Set (HSpace n)}
variable {k : Subfield ℂ} {b : Vec n} {L : RowsAt n p}

abbrev KPol (I : Type) (k : Subfield ℂ) := MvPolynomial I k

def vspec {I : Type} (v : I → ℂ) (s : ℂ) (P : Polynomial (KPol I k)) :=
  Polynomial.eval₂ (aeval v).toRingHom s P

def Clears (k : Subfield ℂ) (b : Vec n) (f : Vec p → ℂ → ℂ) : Prop :=
  ∃ (P : Polynomial (KPol (BaseAxes n p) k)) (d : KPol (Fin (n+1)) k), aeval b d ≠ 0 ∧
    ∀ (t : ℂ) (y : Vec p) (s : ℂ),
      vspec (Sum.elim (t • b) y) s P = aeval (t • b) d * f y s

variable {f g : Vec p → ℂ → ℂ}

lemma Clears.const {c : ℂ} (hb : b 0 ≠ 0) (hc : c ∈ paramField k b) :
    Clears k b (p := p) (fun _ _ => c) := by
  obtain ⟨Q,D,hd,he⟩ := Encodes.param hb hc
  let F : Both n → KPol (Fin (n+1)) k := Sum.elim X (fun _ => 0)
  have hs (l : Vec n) (P : KPol (Both n) k) :
      aeval l (bind₁ F P) = aeval (Sum.elim l (0 : Vec n)) P := by
    rw [aeval_bind₁]
    congr 2
    funext j
    cases j <;> simp [F]
  refine ⟨Polynomial.C (rename Sum.inl (bind₁ F Q)),bind₁ F D,by rwa [hs],fun t y s => ?_⟩
  rw [vspec,Polynomial.eval₂_C]
  change aeval _ _ = _
  rw [aeval_rename,Sum.elim_comp_inl,hs,hs,he]

lemma vspec_const {I : Type} (v : I → ℂ) (s : ℂ) (P : KPol I k) :
    vspec v s (Polynomial.C P) = aeval v P := Polynomial.eval₂_C ..

lemma vspec_add {I : Type} (v : I → ℂ) (s : ℂ) (P Q : Polynomial (KPol I k)) :
    vspec v s (P+Q) = vspec v s P + vspec v s Q := Polynomial.eval₂_add ..

lemma vspec_mul {I : Type} (v : I → ℂ) (s : ℂ) (P Q : Polynomial (KPol I k)) :
    vspec v s (P*Q) = vspec v s P * vspec v s Q := Polynomial.eval₂_mul ..

lemma Clears.add (hf : Clears k b f) (hg : Clears k b g) :
    Clears k b (fun y s => f y s + g y s) := by
  obtain ⟨P,d,hd,hP⟩ := hf
  obtain ⟨Q,e,he,hQ⟩ := hg
  refine ⟨P*Polynomial.C (rename Sum.inl e) + Q*Polynomial.C (rename Sum.inl d),
    d*e,by rw [map_mul]; exact mul_ne_zero hd he,fun t y s => ?_⟩
  simp only [vspec_add,vspec_mul,vspec_const,hP,hQ,aeval_rename,Sum.elim_comp_inl,map_mul]
  ring

lemma Clears.mul (hf : Clears k b f) (hg : Clears k b g) :
    Clears k b (fun y s => f y s * g y s) := by
  obtain ⟨P,d,hd,hP⟩ := hf
  obtain ⟨Q,e,he,hQ⟩ := hg
  refine ⟨P*Q,d*e,by rw [map_mul]; exact mul_ne_zero hd he,fun t y s => ?_⟩
  simp only [vspec_mul,hP,hQ,map_mul]
  ring

lemma Clears.variable (i : Fin (p+1)) :
    Clears k b (fun y _ => y i) := by
  exact ⟨Polynomial.C (X (.inr i)),1,by simp,by simp [vspec_const]⟩

lemma Clears.root : Clears k b (p := p) (fun _ s => s) :=
  ⟨Polynomial.X,1,by simp,by simp [vspec]⟩

lemma Clears.coeff (hb : b 0 ≠ 0) (Q : MvPolynomial (Fin (p+1)) (paramField k b)) :
    Clears k b (fun y _ => aeval y Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp only [aeval_C]; exact Clears.const hb c.property
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,aeval_X]; exact hp.mul (Clears.variable i)

lemma Clears.poly (hb : b 0 ≠ 0) (Q : Polynomial (MvPolynomial (Fin (p+1)) (paramField k b))) :
    Clears k b (fun y s => (Q.map (aeval y).toRingHom).eval s) := by
  induction Q using Polynomial.induction_on with
  | C c => simp only [Polynomial.map_C,Polynomial.eval_C]; exact Clears.coeff hb c
  | add p q hp hq => simp only [Polynomial.map_add,Polynomial.eval_add]; exact hp.add hq
  | monomial m a ih =>
    simp only [pow_succ,← mul_assoc,Polynomial.map_mul,Polynomial.eval_mul,Polynomial.map_X,
      Polynomial.eval_X]
    simp only [Polynomial.map_mul,Polynomial.eval_mul] at ih
    exact ih.mul Clears.root

lemma block_relation (h : Avoids Y L) (hy : ProjAlg n Y) (hb : b 0 ≠ 0)
    [Algebra.IsAlgebraic (paramField k b) ℂ] (i : Both n) :
    ∃ P : Polynomial (KPol (BaseAxes n p) k), P ≠ 0 ∧
      ∀ u ∈ anchor b Y, vspec (blockProj L u) (u i) P = 0 := by
  cases i with
  | inl i =>
    refine ⟨Polynomial.X - Polynomial.C (X (.inl i)),Polynomial.X_sub_C_ne_zero _,fun u hu => ?_⟩
    rw [vspec,Polynomial.eval₂_sub,Polynomial.eval₂_X,Polynomial.eval₂_C]
    change u _ - aeval _ _ = 0
    rw [aeval_X,sub_eq_zero]
    rfl
  | inr i =>
    obtain ⟨Q,hQ,hq⟩ := coord_integral_small h hy (paramField k b) i
    obtain ⟨P,d,hd,he⟩ := Clears.poly hb Q
    refine ⟨P,?_,?_⟩
    · intro hP
      apply (hQ.map (aeval (0 : Vec p)).toRingHom).ne_zero
      apply Polynomial.funext
      intro t
      have hh := he 1 0 t
      rw [one_smul,hP,vspec,Polynomial.eval₂_zero] at hh
      exact ((mul_eq_zero.mp hh.symm).resolve_left hd).trans Polynomial.eval_zero.symm
    rintro _ ⟨t,z,hz,rfl⟩
    simp only [blockProj_apply,Sum.elim_inr,he,hq z hz,mul_zero]

end Incidence
end

noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set Filter Metric MvPolynomial TeamLoci TeamLoci.Geometry TeamProjective
open scoped Topology Classical
variable {n d p : ℕ} {Y Z : Set (HSpace n)}
section
variable {B S : Type} [CommRing B] [CommRing S] [IsDomain B] [IsDomain S]
    [Algebra B S] [Module.IsTorsionFree B S] [IsIntegrallyClosed B] [IsAddTorsionFree B]

omit [IsDomain B] [IsDomain S] [Module.IsTorsionFree B S] [IsIntegrallyClosed B]
    [IsAddTorsionFree B] in
lemma integral_eval {s : S} (hs : IsIntegral B s) (P : Polynomial B) :
    IsIntegral B (Polynomial.aeval s P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aeval_C,
      Polynomial.aeval_X]
    exact (isIntegral_algebraMap).mul (hs.pow m)

lemma scaled_critical {x : S} (hx : IsAlgebraic B x) :
    ∃ (d e : B) (P : Polynomial B), d ≠ 0 ∧ e ≠ 0 ∧ P.Monic ∧
      Polynomial.aeval (d • x) P = 0 ∧
      Polynomial.aeval (d • x) P.derivative ∣ algebraMap B S e := by
  obtain ⟨d,hd,hs⟩ := hx.exists_integral_multiple
  let s := d • x
  let P := minpoly B s
  let q := Polynomial.aeval s P.derivative
  have hq : q ≠ 0 := by
    intro he
    have hv := minpoly.isIntegrallyClosed_dvd hs he
    exact (Polynomial.derivative_ne_zero.mpr (minpoly.natDegree_pos hs).ne')
      (Polynomial.eq_zero_of_dvd_of_degree_lt hv
        (Polynomial.degree_derivative_lt (minpoly.monic hs).ne_zero))
  have hn := Ideal.comap_ne_bot_of_integral_mem hq
    (show q ∈ Ideal.span {q} from Ideal.subset_span (mem_singleton q))
    (integral_eval hs P.derivative)
  obtain ⟨e,he,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  exact ⟨d,e,P,hd,hne,minpoly.monic hs,minpoly.aeval _ _,Ideal.mem_span_singleton.mp he⟩

end

variable {k : Subfield ℂ} {I J : Type} {A : Set (J → ℂ)}
    {π : (J → ℂ) → I → ℂ}

abbrev AQuot (k : Subfield ℂ) (A : Set (J → ℂ)) := KPol J k ⧸ vanishingIdeal k A

def ASpec {x : J → ℂ} (hx : x ∈ zeroLocus ℂ (vanishingIdeal k A)) : AQuot k A →+* ℂ :=
  Ideal.Quotient.lift _ (aeval x).toRingHom fun q hq => hx q hq

lemma ASpec_mk {x : J → ℂ} (hx : x ∈ zeroLocus ℂ (vanishingIdeal k A)) (q : KPol J k) :
    ASpec hx (Ideal.Quotient.mk (vanishingIdeal k A) q) = aeval x q := rfl

structure DenseMap (k : Subfield ℂ) (A : Set (J → ℂ)) (π : (J → ℂ) → I → ℂ) : Prop where
  prime : (vanishingIdeal k A).IsPrime
  polynomial : ∀ i : I, ∃ q : KPol J k, ∀ u : J → ℂ, aeval u q = π u i
  dominant : ∀ q : KPol I k, (∀ x ∈ A, aeval (π x) q = 0) → q = 0

lemma DenseMap.pull (h : DenseMap k A π) (q : KPol I k) :
    ∃ P : KPol J k, ∀ u : J → ℂ, aeval u P = aeval (π u) q := by
  choose p hp using h.polynomial
  refine ⟨bind₁ p q,fun u => ?_⟩
  simp only [aeval_bind₁,hp]

lemma DenseMap.structure_map (h : DenseMap k A π) :
    ∃ f : KPol I k →+* AQuot k A, Function.Injective f ∧
      ∀ x : J → ℂ, ∀ hx : x ∈ zeroLocus ℂ (vanishingIdeal k A),
        (ASpec hx).comp f = (aeval (π x)).toRingHom := by
  choose p hp using h.polynomial
  let f := (Ideal.Quotient.mk (vanishingIdeal k A)).comp (bind₁ p).toRingHom
  have he (x : J → ℂ) (hx : x ∈ zeroLocus ℂ (vanishingIdeal k A)) :
      (ASpec hx).comp f = (aeval (π x)).toRingHom := by
    apply RingHom.ext
    intro q
    change aeval x (bind₁ p q) = aeval (π x) q
    simp only [aeval_bind₁,hp]
  refine ⟨f,?_,he⟩
  intro q r hqr
  apply sub_eq_zero.mp
  apply h.dominant
  intro x hx
  have hw := he x (zeroLocus_vanishingIdeal_le A hx)
  change (aeval (π x)).toRingHom _ = _
  rw [← hw,RingHom.comp_apply,map_sub,hqr,sub_self,map_zero]

lemma DenseMap.relation (h : DenseMap k A π) (j : J)
    (hr : ∃ Q : Polynomial (KPol I k), Q ≠ 0 ∧ ∀ u ∈ A, vspec (π u) (u j) Q = 0) :
    ∃ (d e : KPol I k) (P : Polynomial (KPol I k)), d ≠ 0 ∧ e ≠ 0 ∧ P.Monic ∧
      ∀ x ∈ zeroLocus ℂ (vanishingIdeal k A),
        vspec (π x) (aeval (π x) d * x j) P = 0 ∧
        (aeval (π x) e ≠ 0 → vspec (π x) (aeval (π x) d * x j) P.derivative ≠ 0) := by
  have := h.prime
  obtain ⟨f,hinj,hf⟩ := h.structure_map
  let a : Algebra (KPol I k) (AQuot k A) := f.toAlgebra
  let _ : Module (KPol I k) (AQuot k A) := a.toModule
  let _ : SMul (KPol I k) (AQuot k A) := a.toSMul
  have : Module.IsTorsionFree (KPol I k) (AQuot k A) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  let u := Ideal.Quotient.mk (vanishingIdeal k A) (X j)
  have he (x) (hx : x ∈ zeroLocus ℂ (vanishingIdeal k A)) (v : AQuot k A)
      (P : Polynomial (KPol I k)) :
      ASpec hx (Polynomial.aeval v P) = vspec (π x) (ASpec hx v) P := by
    rw [Polynomial.aeval_def,Polynomial.hom_eval₂]
    change Polynomial.eval₂ ((ASpec hx).comp f) _ _ = _
    rw [hf]; rfl
  have hu (x) (hx : x ∈ zeroLocus ℂ (vanishingIdeal k A)) : ASpec hx u = x j :=
    aeval_X _ _
  have ha : IsAlgebraic (KPol I k) u := by
    obtain ⟨Q,hQ,hq⟩ := hr
    refine ⟨Q,hQ,?_⟩
    obtain ⟨r,hr⟩ := Ideal.Quotient.mk_surjective (Polynomial.aeval u Q)
    rw [← hr,Ideal.Quotient.eq_zero_iff_mem,mem_vanishingIdeal_iff]
    intro x hx
    have hx' := (show x ∈ zeroLocus ℂ (vanishingIdeal k A) from zeroLocus_vanishingIdeal_le A hx)
    rw [← ASpec_mk hx',hr,he,hu,hq _ hx]
  obtain ⟨d,e,P,hd,hne,hP,hp,v,hv⟩ := scaled_critical ha
  refine ⟨d,e,P,hd,hne,hP,fun x hx => ?_⟩
  have hw (r : KPol I k) : ASpec hx (algebraMap (KPol I k) (AQuot k A) r) = aeval (π x) r :=
    DFunLike.congr_fun (hf x hx) _
  have hh : ASpec hx (d • u) = aeval (π x) d * x j := by
    rw [Algebra.smul_def,map_mul,hw,hu]
  rw [← hh,← he,← he,hp,map_zero]
  refine ⟨rfl,fun hxe hy => hxe ?_⟩
  rw [← hw,hv,map_mul,hy,zero_mul]

end Incidence
end

noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set Filter Metric MvPolynomial TeamLoci TeamLoci.Geometry TeamProjective
open scoped Topology Classical
variable {n d p : ℕ} {Y Z : Set (HSpace n)}
variable {k : Subfield ℂ} {I J H : Type} {A : Set (J → ℂ)}
    {π : (J → ℂ) → I → ℂ}

abbrev cloud (k : Subfield ℂ) (A : Set (J → ℂ)) := zeroLocus ℂ (vanishingIdeal k A)

lemma DenseMap.complex_dominant [Finite J] [IsAlgClosed k] (h : DenseMap k A π)
    (P : MvPolynomial I ℂ) (he : ∀ x ∈ cloud k A, eval (π x) P = 0) : P = 0 := by
  by_contra hP
  obtain ⟨y,hy⟩ : ∃ y, eval y P ≠ 0 := by
    by_contra! hv
    exact hP (MvPolynomial.funext fun y => by rw [hv,map_zero])
  obtain ⟨Q,hQ,hq⟩ := descend_test P y hy k
  obtain ⟨R,hr⟩ := h.pull Q
  have := h.prime
  have hm : R ∈ vanishingIdeal k A := by
    rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := ↥k) (vanishingIdeal k A),
      mem_vanishingIdeal_iff]
    intro z hz
    choose p hp using h.polynomial
    let v := fun i => eval z (p i)
    have hv : promote v = π (promote z) := by
      funext i
      rw [← hp,aeval_promote]
      rfl
    have hh := he _ (lift_point hz)
    rw [← hv] at hh
    apply (algebraMap k ℂ).injective
    rw [aeval_eq_eval,← aeval_promote,hr,← hv,aeval_promote,← aeval_eq_eval,hq v hh]
  apply hQ
  rw [h.dominant Q (fun x hx => (hr x).symm.trans (mem_vanishingIdeal_iff.mp hm _ hx)),map_zero]

def PolMap (π : (J → ℂ) → I → ℂ) : Prop :=
  ∀ i : I, ∃ q : MvPolynomial J ℂ, ∀ u : J → ℂ, eval u q = π u i

lemma DenseMap.complex_poly (h : DenseMap k A π) : PolMap π := by
  intro i
  obtain ⟨q,hq⟩ := h.polynomial i
  exact ⟨MvPolynomial.map (algebraMap k ℂ) q,fun u => by rw [eval_map]; exact hq u⟩

lemma PolMap.continuous (h : PolMap π) : Continuous π := by
  apply continuous_pi
  intro i
  obtain ⟨q,hq⟩ := h i
  exact (show Continuous (fun u => π u i) from by simp_rw [← hq]; exact continuous_pol_eval _)

lemma PolMap.pull (h : PolMap π) (P : MvPolynomial I ℂ) :
    ∃ q : MvPolynomial J ℂ, ∀ u : J → ℂ, eval u q = eval (π u) P := by
  choose p hp using h
  refine ⟨bind₁ p P,fun u => ?_⟩
  rw [← aeval_eq_eval,aeval_bind₁]
  simp only [aeval_eq_eval,hp]

lemma PolMap.prime (h : PolMap π) (ha : (vanishingIdeal ℂ A).IsPrime) :
    (vanishingIdeal ℂ (π '' A)).IsPrime := by
  have he (p : MvPolynomial I ℂ) :
      p ∈ vanishingIdeal ℂ (π '' A) ↔ ∀ x ∈ A, eval (π x) p = 0 := by
    simp only [field_vanish,forall_mem_image]
  constructor
  · rw [Ideal.ne_top_iff_one,he]
    intro hh
    exact ha.one_notMem ((field_vanish _).mpr fun x hx => by rw [map_one]; simpa using hh x hx)
  intro p q hpq
  obtain ⟨P,hP⟩ := h.pull p
  obtain ⟨Q,hQ⟩ := h.pull q
  have hm : P * Q ∈ vanishingIdeal ℂ A := by
    rw [field_vanish]
    intro x hx
    rw [map_mul,hP,hQ,← map_mul]
    exact (he _).mp hpq _ hx
  rw [he,he]
  exact (ha.mem_or_mem hm).imp (fun hp x hx => (hP x).symm.trans (field_vanish P |>.mp hp x hx))
    (fun hq x hx => (hQ x).symm.trans (field_vanish Q |>.mp hq x hx))

lemma PolMap.congr_cloud {g : (J → ℂ) → I → ℂ} (h : PolMap π)
    (hg : PolMap g) (he : EqOn π g A) :
    EqOn π g (zeroLocus ℂ (vanishingIdeal ℂ A)) := by
  intro z hz
  funext i
  obtain ⟨P,hP⟩ := h i
  obtain ⟨Q,hQ⟩ := hg i
  have hm : P-Q ∈ vanishingIdeal ℂ A := by
    rw [field_vanish]
    intro x hx
    rw [map_sub,hP,hQ,he hx,sub_self]
  have ht := hz _ hm
  rwa [aeval_eq_eval,map_sub,hP,hQ,sub_eq_zero] at ht

lemma dense_block {b : Vec n} {L : RowsAt n p} (h : Avoids Y L) (hy : ProjAlg n Y)
    (hi : irr Y) (hm : Minimal Y p) (hb : b 0 ≠ 0)
    (ha : AlgebraicIndependent k (fun i : Fin n => b i.succ / b 0))
    (hl : ∀ i j, L i j ∈ k) : DenseMap k (anchor b Y) (blockProj L) := by
  refine ⟨anchor_prime hi,?_,block_dominant h hy hi hm hb ha⟩
  rintro (i|j)
  · exact ⟨X (.inl i),fun u => aeval_X _ _⟩
  refine ⟨∑ i, C (⟨L j i,hl j i⟩ : k) * X (.inr i),fun u => ?_⟩
  simp only [map_sum,map_mul,aeval_X,aeval_C,blockProj,Sum.elim_inr,linearProj,row_eval]
  rfl

end Incidence
end

noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set Filter Metric MvPolynomial TeamLoci TeamLoci.Geometry TeamProjective
open scoped Topology Classical
variable {n d p : ℕ} {Y Z : Set (HSpace n)}
variable {k : Subfield ℂ} {I J : Type} {A : Set (J → ℂ)}
    {π : (J → ℂ) → I → ℂ}

lemma aeval_continuous (P : KPol I k) : Continuous (fun v : I → ℂ => aeval v P) := by
  simp_rw [aeval_def,← eval_map]
  exact continuous_pol_eval _

def HasSecant (P : Polynomial (KPol I k)) : Prop :=
    ∃ F : (I → ℂ) → ℂ → ℂ → ℂ,
      Continuous (fun x : (I → ℂ) × ℂ => vspec x.1 x.2 P) ∧
      Continuous (fun x : (I → ℂ) × ℂ × ℂ => F x.1 x.2.1 x.2.2) ∧
      (∀ v a b, (a-b)*F v a b = vspec v a P - vspec v b P) ∧
      (∀ v a, F v a a = vspec v a P.derivative)

lemma secant_cont {F : (I → ℂ) → ℂ → ℂ → ℂ} {G : (I → ℂ) → ℂ → ℂ}
    (hF : Continuous (fun x : (I → ℂ) × ℂ × ℂ => F x.1 x.2.1 x.2.2))
    (hG : Continuous (fun x : (I → ℂ) × ℂ => G x.1 x.2)) :
    Continuous (fun x : (I → ℂ) × ℂ × ℂ => F x.1 x.2.1 x.2.2 * x.2.2 + G x.1 x.2.1) := by
  have hc : Continuous (fun x : (I → ℂ) × ℂ × ℂ => (x.1,x.2.1)) := by fun_prop
  have hc2 : Continuous (fun x : (I → ℂ) × ℂ × ℂ => x.2.2) := by fun_prop
  have hm := hG.comp hc
  exact (hF.mul hc2).add hm

lemma HasSecant.mul_X {Q : Polynomial (KPol I k)} (h : HasSecant Q) :
    HasSecant (Q * Polynomial.X) := by
  obtain ⟨F,hp,hF,he,hf⟩ := h
  refine ⟨fun v a b => F v a b * b + vspec v a Q,?_,?_,?_,?_⟩
  · simp only [vspec_mul,show ∀ v a, vspec v a (k := k) (I := I) Polynomial.X = a from
      fun _ _ => Polynomial.eval₂_X ..]
    exact hp.mul continuous_snd
  · exact secant_cont (G := fun v a => vspec v a Q) hF hp
  · intro v a b
    rw [mul_add,← mul_assoc,he,vspec_mul,vspec_mul]
    simp only [vspec,Polynomial.eval₂_X]
    ring
  intro v a
  simp only [Polynomial.derivative_mul,vspec_add,vspec_mul,hf]
  simp [vspec]

lemma secant (P : Polynomial (KPol I k)) : HasSecant P := by
  induction P using Polynomial.induction_on with
  | C c =>
    refine ⟨fun _ _ _ => 0,?_,continuous_const,?_,?_⟩
    · simp only [vspec_const]
      exact (aeval_continuous _).comp continuous_fst
    · simp [vspec_const]
    simp [vspec]
  | add p q hp hq =>
    obtain ⟨F,hp,hF,he,hf⟩ := hp
    obtain ⟨G,hq,hG,he',hg⟩ := hq
    refine ⟨fun v a b => F v a b + G v a b,?_,hF.add hG,?_,?_⟩
    · simp only [vspec_add]
      exact hp.add hq
    · intro v a b
      rw [mul_add,he,he',vspec_add,vspec_add]
      ring
    intro v a
    simp only [map_add,vspec_add,hf,hg]
  | monomial m c ih =>
    rw [pow_succ,← mul_assoc]
    exact ih.mul_X

lemma secant_near {P : Polynomial (KPol I k)} {v : I → ℂ} {a : ℂ}
    (h : vspec v a P.derivative ≠ 0) :
    ∀ᶠ x in 𝓝 (v,a,a), vspec x.1 x.2.1 P = 0 → vspec x.1 x.2.2 P = 0 → x.2.1 = x.2.2 := by
  obtain ⟨F,_,hc,he,hf⟩ := secant P
  have hn : F v a a ≠ 0 := by rwa [hf]
  filter_upwards [hc.continuousAt.eventually_ne hn] with x hx hx' hx''
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp (by rw [he,hx',hx'',sub_self])).resolve_right hx

def AlgebraicMap (k : Subfield ℂ) (A : Set (J → ℂ)) (π : (J → ℂ) → I → ℂ) : Prop :=
  ∀ j, ∃ Q : Polynomial (KPol I k), Q ≠ 0 ∧ ∀ u ∈ A, vspec (π u) (u j) Q = 0

lemma DenseMap.inject_coord (h : DenseMap k A π) (ha : AlgebraicMap k A π) (j : J) :
    ∃ D : KPol I k, D ≠ 0 ∧ ∀ x ∈ cloud k A, aeval (π x) D ≠ 0 →
      ∃ U ∈ 𝓝 x, ∀ y ∈ cloud k A ∩ U, ∀ z ∈ cloud k A ∩ U, π y = π z → y j = z j := by
  obtain ⟨d,e,P,hd,he,_,hp⟩ := h.relation j (ha j)
  let g := fun x => aeval (π x) d * x j
  have hc := h.complex_poly.continuous
  have hg : Continuous g := ((aeval_continuous d).comp hc).mul (continuous_apply _)
  refine ⟨d*e,mul_ne_zero hd he,fun x hx hne => ?_⟩
  rw [map_mul] at hne
  have hf : Continuous (fun u : (J → ℂ) × (J → ℂ) => (π u.1,g u.1,g u.2)) :=
    (hc.comp continuous_fst).prodMk ((hg.comp continuous_fst).prodMk (hg.comp continuous_snd))
  have hn := (hp x hx).2 (right_ne_zero_of_mul hne)
  have ht := (hf.continuousAt (x := (x,x))).tendsto.eventually (secant_near hn)
  rw [nhds_prod_eq] at ht
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_prod_iff.mp ht
  refine ⟨(U ∩ V) ∩ {y | aeval (π y) d ≠ 0},inter_mem (inter_mem hU hV) ?_,?_⟩
  · exact ((aeval_continuous d).comp hc).continuousAt.eventually_ne (left_ne_zero_of_mul hne)
  rintro y ⟨hy,⟨hyU,_⟩,hdy⟩ z ⟨hz,⟨_,hzV⟩,_⟩ hyz
  have hyy : vspec (π y) (g y) P = 0 := (hp y hy).1
  have hzz : vspec (π y) (g z) P = 0 := hyz.symm ▸ (hp z hz).1
  have hh : g y = g z := hUV (a := (y,z)) ⟨hyU,hzV⟩ hyy hzz
  simp only [g,← hyz] at hh
  exact mul_left_cancel₀ hdy hh

lemma DenseMap.inject_near [Fintype J] (h : DenseMap k A π) (ha : AlgebraicMap k A π) :
    ∃ D : KPol I k, D ≠ 0 ∧ ∀ x ∈ cloud k A, aeval (π x) D ≠ 0 →
      NearInjective (cloud k A) π x := by
  choose D hd he using h.inject_coord ha
  refine ⟨∏ j, D j,Finset.prod_ne_zero_iff.mpr (fun j _ => hd j),fun x hx hn => ?_⟩
  rw [map_prod,Finset.prod_ne_zero_iff] at hn
  choose U hU hu using fun j => he j x hx (hn _ (Finset.mem_univ _))
  refine ⟨⋂ j, U j,iInter_mem.mpr hU,?_⟩
  rintro y ⟨hy,hyU⟩ z ⟨hz,hzU⟩ heq
  exact funext fun j => hu j y ⟨hy,mem_iInter.mp hyU j⟩ z ⟨hz,mem_iInter.mp hzU j⟩ heq

end Incidence
end

noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set Filter Metric MvPolynomial TeamLoci TeamLoci.Geometry TeamProjective
open scoped Topology Classical
variable {n d p : ℕ} {Y Z : Set (HSpace n)}
variable {I J : Type} {A : Set (I ⊕ J → ℂ)}

def gBase (x : I ⊕ J → ℂ) : I → ℂ := x ∘ Sum.inl
abbrev gIdeal (A : Set (I ⊕ J → ℂ)) := vanishingIdeal ℂ A
abbrev gHull (A : Set (I ⊕ J → ℂ)) := zeroLocus ℂ (gIdeal A)
abbrev gRing (A : Set (I ⊕ J → ℂ)) := MvPolynomial (I ⊕ J) ℂ ⧸ gIdeal A

def gMap (A : Set (I ⊕ J → ℂ)) : BasePol I →+* gRing A :=
  (Ideal.Quotient.mk (gIdeal A)).comp (rename Sum.inl).toRingHom

lemma gMap_apply (p : BasePol I) :
    gMap A p = Ideal.Quotient.mk (gIdeal A) (rename Sum.inl p) := rfl

def gPoint {z : I ⊕ J → ℂ} (hz : z ∈ A) : gRing A →+* ℂ :=
  Ideal.Quotient.lift _ (eval z) fun _ h => (field_vanish _).mp h _ hz

lemma gPoint_apply {z : I ⊕ J → ℂ} (hz : z ∈ A) (P : BasePol (I ⊕ J)) :
    gPoint hz (Ideal.Quotient.mk (gIdeal A) P) = eval z P := rfl

lemma gPoint_coord {z : I ⊕ J → ℂ} (hz : z ∈ A) :
    (gPoint hz).comp (gMap A) = eval (gBase z) := by
  apply RingHom.ext
  intro p
  rw [RingHom.comp_apply,gMap_apply,gPoint_apply,eval_rename]
  rfl

lemma gZero {r : gRing A} (h : ∀ z, ∀ hz : z ∈ A, gPoint hz r = 0) : r = 0 := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective r
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((field_vanish _).mpr h)

def gIntegral (A : Set (I ⊕ J → ℂ)) : Prop :=
  ∀ j : J, ∃ P : Polynomial (BasePol I), P.Monic ∧
    ∀ z ∈ A, (P.map (eval (gBase z))).eval (z (.inr j)) = 0

lemma gIntegral.coord (h : gIntegral A) (i : I ⊕ J) :
    (gMap A).IsIntegralElem (Ideal.Quotient.mk (gIdeal A) (X i)) := by
  cases i with
  | inl i =>
    have hh : gMap A (X i) = Ideal.Quotient.mk _ (X (.inl i)) := by
      rw [gMap_apply,rename_X]
    rw [← hh]
    exact RingHom.isIntegralElem_map _
  | inr j =>
    obtain ⟨P,hP,hp⟩ := h j
    refine ⟨P,hP,gZero fun z hz => ?_⟩
    rw [Polynomial.hom_eval₂,gPoint_coord,gPoint_apply,eval_X]
    have hh := hp z hz
    rw [Polynomial.eval_map] at hh
    exact hh

lemma gIntegral.hom (h : gIntegral A) : (gMap A).IsIntegral := by
  intro x
  obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective x
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hh : gMap A (C c) = Ideal.Quotient.mk _ (C c) := by rw [gMap_apply,rename_C]
    rw [← hh]
    exact RingHom.isIntegralElem_map _
  | add p q hp hq => rw [map_add]; exact RingHom.IsIntegralElem.add _ hp hq
  | mul_X p i hp => rw [map_mul]; exact RingHom.IsIntegralElem.mul _ hp (h.coord i)

lemma gIntegral.projection [Finite I] [Finite J] (h : gIntegral A) (hp : (gIdeal A).IsPrime)
    (hd : ∀ P : BasePol I, (∀ z ∈ A, eval (gBase z) P = 0) → P = 0) :
    Projection (gHull A) gBase := by
  have hf : Function.Injective (gMap A) := by
    intro P Q he
    apply sub_eq_zero.mp
    refine hd _ fun z hz => ?_
    rw [← gPoint_coord hz,RingHom.comp_apply,map_sub,he,sub_self,map_zero]
  let a : Algebra (BasePol I) (MvPolynomial (I ⊕ J) ℂ ⧸ gIdeal A) := (gMap A).toAlgebra
  let _ : Module (BasePol I) (MvPolynomial (I ⊕ J) ℂ ⧸ gIdeal A) := a.toModule
  let _ : SMul (BasePol I) (MvPolynomial (I ⊕ J) ℂ ⧸ gIdeal A) := a.toSMul
  have : Module.IsTorsionFree (BasePol I) (MvPolynomial (I ⊕ J) ℂ ⧸ gIdeal A) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hf
  have : Algebra.IsIntegral (BasePol I) (MvPolynomial (I ⊕ J) ℂ ⧸ gIdeal A) := ⟨h.hom⟩
  let g := Ideal.Quotient.mk (gIdeal A)
  let p : I → BasePol (I ⊕ J) := fun i => X (.inl i)
  have hh : Presentation g p := by
    refine ⟨Ideal.Quotient.mk_surjective,fun c => ?_,fun i => ?_⟩
    · change g (C c) = gMap A (C c)
      rw [gMap_apply,rename_C]
    change g (X (.inl i)) = gMap A (X i)
    rw [gMap_apply,rename_X]
  have hk : RingHom.ker g = gIdeal A := Ideal.mk_ker
  have he : proj p = gBase := by
    funext x i
    rw [proj,show p i = X (.inl i) from rfl,eval_X]; rfl
  unfold gHull
  rw [← hk,← he]
  exact hh.projection

end Incidence
end

noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set Filter Metric MvPolynomial TeamLoci TeamLoci.Geometry TeamProjective
open scoped Topology Classical
variable {n d p : ℕ} {Y Z : Set (HSpace n)}
variable {k : Subfield ℂ} {I J : Type} {A : Set (J → ℂ)}
    {π : (J → ℂ) → I → ℂ}

def gEncode (π : (J → ℂ) → I → ℂ) (d : J → BasePol I) (x : J → ℂ) : I ⊕ J → ℂ :=
  Sum.elim (π x) (fun j => eval (π x) (d j) * x j)

def gDecode (d : J → BasePol I) (t : I ⊕ J → ℂ) (j : J) :=
  t (.inr j) / eval (gBase t) (d j)

def gGood (d : J → BasePol I) (v : I → ℂ) : Prop :=
  ∀ j, eval v (d j) ≠ 0

variable {d : J → BasePol I}

@[simp] lemma gBase_encode (x : J → ℂ) : gBase (gEncode π d x) = π x := rfl

lemma gDecode_encode {x : J → ℂ} (h : gGood d (π x)) :
    gDecode d (gEncode π d x) = x := by
  funext j
  simp only [gDecode,gEncode,Sum.elim_inr]
  exact mul_div_cancel_left₀ _ (h j)

lemma gEncode_pol (h : PolMap π) : PolMap (gEncode π d) := by
  rintro (i|j)
  · exact h i
  obtain ⟨q,hq⟩ := h.pull (d j)
  refine ⟨q * X j,fun u => ?_⟩
  rw [map_mul,hq,eval_X]
  rfl

lemma gDecode_rat (d : J → BasePol I) (P : BasePol J) :
    ∃ R S : BasePol (I ⊕ J), ∀ t, gGood d (gBase t) →
      eval t S ≠ 0 ∧ eval t R = eval t S * eval (gDecode d t) P := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨C c,1,by simp⟩
  | add p q hp hq =>
    obtain ⟨R,S,hS⟩ := hp
    obtain ⟨T,U,hU⟩ := hq
    refine ⟨R*U+T*S,S*U,fun t ht => ?_⟩
    obtain ⟨hs,hr⟩ := hS t ht
    obtain ⟨hu,hv⟩ := hU t ht
    simp only [map_mul,map_add,hr,hv]
    exact ⟨mul_ne_zero hs hu,by ring⟩
  | mul_X p j hp =>
    obtain ⟨R,S,hS⟩ := hp
    refine ⟨R*X (.inr j),S*rename Sum.inl (d j),fun t ht => ?_⟩
    obtain ⟨hs,hr⟩ := hS t ht
    have he : eval t (rename Sum.inl (d j)) = eval (gBase t) (d j) := eval_rename ..
    simp only [map_mul,eval_X,hr,he,gDecode]
    refine ⟨mul_ne_zero hs (ht j),?_⟩
    have := ht j
    field_simp

lemma gDecode_extend [Fintype J] (P : BasePol J) (Q : BasePol (I ⊕ J))
    (he : ∀ x ∈ A, eval x P = eval (gEncode π d x) Q)
    {t} (ht : t ∈ gHull (gEncode π d '' A)) (hg : gGood d (gBase t)) :
    eval (gDecode d t) P = eval t Q := by
  obtain ⟨R,S,hs⟩ := gDecode_rat d P
  let D : BasePol (I ⊕ J) := rename Sum.inl (∏ j, d j)
  have hD (u : I ⊕ J → ℂ) : eval u D ≠ 0 ↔ gGood d (gBase u) := by
    simp only [D,eval_rename,map_prod,Finset.prod_ne_zero_iff,Finset.mem_univ,forall_const]
    rfl
  have hm : D * (R-S*Q) ∈ gIdeal (gEncode π d '' A) := by
    rw [gIdeal,field_vanish]
    rintro _ ⟨x,hx,rfl⟩
    rw [map_mul]
    apply mul_eq_zero.mpr
    apply or_iff_not_imp_left.mpr
    intro hn
    have hh := (hD _).mp hn
    rw [map_sub,map_mul,(hs _ hh).2,gDecode_encode hh,he x hx,sub_self]
  have hv := ht _ hm
  rw [aeval_eq_eval,map_mul,map_sub,map_mul,(hs t hg).2,← mul_sub] at hv
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left
    ((hD t).mpr hg))).resolve_left (hs t hg).1)

lemma gDecode_mem [Fintype J] {t} (ht : t ∈ gHull (gEncode π d '' cloud k A))
    (hg : gGood d (gBase t)) (hp : PolMap π) :
    gDecode d t ∈ cloud k A ∧ π (gDecode d t) = gBase t := by
  refine ⟨?_,?_⟩
  · intro q hq
    have he (x) (hx : x ∈ cloud k A) :
        eval x (MvPolynomial.map (algebraMap k ℂ) q) = eval (gEncode π d x) 0 := by
      rw [map_zero,eval_map]
      exact hx _ hq
    rw [aeval_def,← eval_map,gDecode_extend _ _ he ht hg,map_zero]
  funext i
  obtain ⟨P,hP⟩ := hp i
  have he (x) (_ : x ∈ cloud k A) : eval x P = eval (gEncode π d x) (X (.inl i)) := by
    rw [eval_X,hP]; rfl
  rw [← hP,gDecode_extend _ _ he ht hg,eval_X]; rfl

lemma gEncode_integral (h : DenseMap k A π) (ha : AlgebraicMap k A π) :
    ∃ d : J → KPol I k, (∀ j, d j ≠ 0) ∧
      gIntegral (gEncode π (fun j => MvPolynomial.map (algebraMap k ℂ) (d j)) '' cloud k A) := by
  choose d e P hd _ hm hp using fun j => h.relation j (ha j)
  let f := MvPolynomial.map (σ := I) (algebraMap k ℂ)
  refine ⟨d,hd,fun j => ⟨(P j).map f,(hm j).map f,?_⟩⟩
  rintro _ ⟨x,hx,rfl⟩
  have he : (eval (π x)).comp f = (aeval (π x)).toRingHom := by
    apply RingHom.ext
    intro q
    rw [RingHom.comp_apply,show f q = _ from rfl,eval_map]
    rfl
  rw [gBase_encode,Polynomial.map_map,he,Polynomial.eval_map]
  simp only [gEncode,Sum.elim_inr,eval_map]
  exact (hp j x hx).1

lemma gEncode_dom [Finite J] [IsAlgClosed k] (h : DenseMap k A π)
    (P : BasePol I) (he : ∀ z ∈ gEncode π d '' cloud k A, eval (gBase z) P = 0) : P = 0 := by
  apply h.complex_dominant
  intro x hx
  have hz := he (gEncode π d x) ⟨x,hx,rfl⟩
  rwa [gBase_encode] at hz

lemma gEncode_projection [Finite I] [Finite J] [IsAlgClosed k] (h : DenseMap k A π)
    (ha : AlgebraicMap k A π) :
    ∃ d : J → KPol I k, (∀ j, d j ≠ 0) ∧
      Projection (gHull (gEncode π (fun j => MvPolynomial.map (algebraMap k ℂ) (d j)) ''
        cloud k A)) gBase := by
  obtain ⟨d,hd,hg⟩ := gEncode_integral h ha
  have hp := geometric_prime (vanishingIdeal k A) h.prime
  exact ⟨d,hd,hg.projection ((gEncode_pol h.complex_poly).prime hp) (gEncode_dom h)⟩

end Incidence
end

noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set Filter Metric MvPolynomial TeamLoci TeamLoci.Geometry TeamProjective
open scoped Topology Classical
variable {n d p : ℕ} {Y Z : Set (HSpace n)}
variable {k : Subfield ℂ} {I J : Type} {A : Set (J → ℂ)}
    {π : (J → ℂ) → I → ℂ} {d : J → BasePol I}

lemma gDecode_cont {t : I ⊕ J → ℂ} (h : gGood d (gBase t)) : ContinuousAt (gDecode d) t := by
  have hc : Continuous (gBase (I := I) (J := J)) := continuous_pi fun i => continuous_apply _
  apply continuousAt_pi.mpr
  intro j
  exact (continuous_apply (.inr j)).continuousAt.div
    ((continuous_pol_eval (d j)).comp hc).continuousAt (h j)

lemma gGood_open [Finite J] (d : J → BasePol I) : IsOpen {v | gGood d v} := by
  simp only [gGood,ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_ne_fun (continuous_pol_eval _) continuous_const

lemma gLift [Fintype I] [Fintype J] (hp : PolMap π)
    (h : Projection (gHull (gEncode π d '' cloud k A)) gBase)
    {x} (hx : x ∈ cloud k A) (hd : gGood d (π x)) : NearLift (cloud k A) π x := by
  have ht : gEncode π d x ∈ gHull (gEncode π d '' cloud k A) :=
    zeroLocus_vanishingIdeal_le _ (mem_image_of_mem _ hx)
  intro W hw
  have hu : ∀ᶠ t in 𝓝 (gEncode π d x),
      t ∈ gHull (gEncode π d '' cloud k A) → gDecode d t ∈ W := by
    have hh : gGood d (gBase (gEncode π d x)) := hd
    have hv : W ∈ 𝓝 (gDecode d (gEncode π d x)) := by rwa [gDecode_encode hd]
    filter_upwards [(gDecode_cont hh).preimage_mem_nhds hv] with t hw' _
    exact hw'
  have hl := h.lift_near ht hu
  rw [gBase_encode] at hl
  filter_upwards [hl,(gGood_open d).eventually_mem hd] with v hv hvd
  obtain ⟨t,ht,he,hw'⟩ := hv
  have hh := gDecode_mem ht (show gGood d (gBase t) by rwa [he]) hp
  exact ⟨_,⟨hh.1,hw'⟩,hh.2.trans he⟩

lemma gSurject [Fintype J] (hp : PolMap π)
    (h : Projection (gHull (gEncode π d '' cloud k A)) gBase)
    {v} (hv : gGood d v) : ∃ x ∈ cloud k A, π x = v := by
  obtain ⟨_,_,_,R,_,_,hr⟩ := h.roots 0
  obtain ⟨t,ht,he,_⟩ := (hr v (R v 0)).mp (mem_range_self 0)
  have hh := gDecode_mem ht (show gGood d (gBase t) by rwa [he]) hp
  exact ⟨_,hh.1,hh.2.trans he⟩

lemma gCompact [Fintype J] (hp : PolMap π)
    (h : Projection (gHull (gEncode π d '' cloud k A)) gBase)
    (K : Set (I → ℂ)) (hk : IsCompact K) (hd : ∀ v ∈ K, gGood d v) :
    IsCompact (cloud k A ∩ π ⁻¹' K) := by
  rcases K.eq_empty_or_nonempty with rfl|hn
  · simp
  have hc := h.compact h.closed (Subset.refl _) hk hn
  have he : cloud k A ∩ π ⁻¹' K = gDecode d ''
      (gHull (gEncode π d '' cloud k A) ∩ gBase ⁻¹' K) := by
    apply Subset.antisymm
    · rintro x ⟨hx,hv⟩
      exact ⟨gEncode π d x,⟨zeroLocus_vanishingIdeal_le _ (mem_image_of_mem _ hx),hv⟩,
        gDecode_encode (hd _ hv)⟩
    rintro _ ⟨t,⟨ht,hv⟩,rfl⟩
    obtain ⟨ha,he⟩ := gDecode_mem ht (hd _ hv) hp
    exact ⟨ha,by rw [mem_preimage,he]; exact hv⟩
  rw [he]
  exact hc.image_of_continuousOn fun _ ht => (gDecode_cont (hd _ ht.2)).continuousWithinAt

structure ChartTest (A : Set (J → ℂ)) (π : (J → ℂ) → I → ℂ) (D : BasePol I) : Prop where
  onto : ∀ v, eval v D ≠ 0 → ∃ x ∈ A, π x = v
  regular : ∀ x ∈ A, eval (π x) D ≠ 0 → NearLift A π x ∧ NearInjective A π x
  compact : ∀ K, IsCompact K → (∀ v ∈ K, eval v D ≠ 0) → IsCompact (A ∩ π ⁻¹' K)

lemma DenseMap.charts [Fintype I] [Fintype J] [IsAlgClosed k] (h : DenseMap k A π)
    (ha : AlgebraicMap k A π) :
    ∃ D : KPol I k, D ≠ 0 ∧ ChartTest (cloud k A) π (MvPolynomial.map (algebraMap k ℂ) D) := by
  obtain ⟨d,hd,hg⟩ := gEncode_projection h ha
  obtain ⟨E,hE,he⟩ := h.inject_near ha
  let D := (∏ j, d j) * E
  have hn (v : I → ℂ) (hv : eval v (MvPolynomial.map (algebraMap k ℂ) D) ≠ 0) :
      gGood (fun j => MvPolynomial.map (algebraMap k ℂ) (d j)) v ∧ aeval v E ≠ 0 := by
    rw [eval_map,show D = _ from rfl,← aeval_def,map_mul,map_prod] at hv
    refine ⟨fun j => ?_,right_ne_zero_of_mul hv⟩
    rw [eval_map,← aeval_def]
    exact Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hv) _ (Finset.mem_univ _)
  refine ⟨D,mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun j _ => hd j)) hE,
    fun v hv => gSurject h.complex_poly hg (hn _ hv).1,fun x hx hv => ?_,?_⟩
  · exact ⟨gLift h.complex_poly hg hx (hn _ hv).1,he _ hx (hn _ hv).2⟩
  exact fun K hk hv => gCompact h.complex_poly hg K hk (fun v hv' => (hn v (hv v hv')).1)

lemma ChartTest.mono {D E : BasePol I} (h : ChartTest A π D)
    (he : ∀ v, eval v E ≠ 0 → eval v D ≠ 0) : ChartTest A π E where
  onto v hv := h.onto v (he _ hv)
  regular x hx hv := h.regular x hx (he _ hv)
  compact K hk hv := h.compact K hk (fun v h' => he _ (hv v h'))

end Incidence
end

noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set Filter Metric MvPolynomial TeamLoci TeamLoci.Geometry TeamProjective
open scoped Topology Classical
variable {n d p : ℕ} {Y Z : Set (HSpace n)}
variable {k : Subfield ℂ} {b : Vec n} {L : RowsAt n p}

lemma ratio_clear (R : MvPolynomial (Fin n) ℂ) :
    ∃ P Q : Pol n, ∀ l : Vec n, l 0 ≠ 0 →
      eval l Q ≠ 0 ∧ eval l P = eval l Q * eval (fun i : Fin n => l i.succ / l 0) R := by
  induction R using MvPolynomial.induction_on with
  | C c => exact ⟨C c,1,by simp⟩
  | add u v hu hv =>
    obtain ⟨A,B,hb⟩ := hu
    obtain ⟨P,Q,hq⟩ := hv
    refine ⟨A*Q+P*B,B*Q,fun l hl => ?_⟩
    obtain ⟨hn,he⟩ := hb l hl
    obtain ⟨hm,hf⟩ := hq l hl
    simp only [map_mul,map_add,he,hf]
    exact ⟨mul_ne_zero hn hm,by ring⟩
  | mul_X u j hu =>
    obtain ⟨P,Q,hq⟩ := hu
    refine ⟨P*X j.succ,Q*X 0,fun l hl => ?_⟩
    obtain ⟨hn,he⟩ := hq l hl
    simp only [map_mul,eval_X,he]
    exact ⟨mul_ne_zero hn hl,by field_simp⟩

lemma ratio_and_avoid (h : Avoids Y L) (hy : ProjAlg n Y) (hb : b 0 ≠ 0)
    (hl : ∀ i j, L i j ∈ k) [Algebra.IsAlgebraic (paramField k b) ℂ]
    (R : MvPolynomial (Fin n) ℂ) (hR : eval (fun i : Fin n => b i.succ / b 0) R ≠ 0) :
    ∃ F : Pol n, eval b F ≠ 0 ∧ ∀ l : Vec n, eval l F ≠ 0 →
      l 0 ≠ 0 ∧ eval (fun i : Fin n => l i.succ / l 0) R ≠ 0 ∧
      ∀ z : Vec n, Sum.elim l z ∈ spread k b Y → linearProj L z = 0 → z = 0 := by
  obtain ⟨P,Q,hq⟩ := ratio_clear R
  obtain ⟨U,hu,he⟩ := spread_avoidance h hy hb hl
  refine ⟨X 0 * P * U,?_,fun l hv => ?_⟩
  · rw [map_mul,map_mul,eval_X,(hq b hb).2]
    exact mul_ne_zero (mul_ne_zero hb (mul_ne_zero (hq b hb).1 hR)) hu
  rw [map_mul,map_mul,eval_X] at hv
  have hl' := left_ne_zero_of_mul (left_ne_zero_of_mul hv)
  rw [(hq l hl').2] at hv
  exact ⟨hl',right_ne_zero_of_mul (right_ne_zero_of_mul (left_ne_zero_of_mul hv)),
    he _ (right_ne_zero_of_mul hv)⟩

lemma combine_tests {I : Type} {P Q : MvPolynomial I ℂ} {x y : I → ℂ}
    (hp : eval x P ≠ 0) (hq : eval y Q ≠ 0) :
    ∃ t : ℂ, eval (x + t • (y-x)) (P*Q) ≠ 0 := by
  obtain ⟨u,hu⟩ := poly_path x y P
  obtain ⟨v,hv⟩ := poly_path x y Q
  have hn : u * v ≠ 0 := by
    apply mul_ne_zero
    · intro he
      have hz := hu 0
      simp only [he,Polynomial.eval_zero,zero_smul,add_zero] at hz
      exact hp hz.symm
    intro he
    have hz := hv 1
    simp only [he,Polynomial.eval_zero,one_smul,add_sub_cancel] at hz
    exact hq hz.symm
  by_contra! hh
  apply hn
  apply Polynomial.funext
  intro t
  rw [Polynomial.eval_mul,hu,hv,← map_mul,hh,Polynomial.eval_zero]

lemma final_test (hb : b 0 ≠ 0)
    (ha : AlgebraicIndependent k (fun i : Fin n => b i.succ / b 0))
    (E : KPol (BaseAxes n p) k) (he : E ≠ 0) {F : Pol n} (hF : eval b F ≠ 0) :
    ∃ D : BasePol (BaseAxes n p),
      (∃ (t : ℂ) (y : Vec p), eval (Sum.elim (t • b) y) D ≠ 0) ∧
      (∀ v, eval v D ≠ 0 → eval v (MvPolynomial.map (algebraMap k ℂ) E) ≠ 0) ∧
      ∀ l : Vec n, ∀ y : Vec p, eval (Sum.elim l y) D ≠ 0 → eval l F ≠ 0 ∧ y 0 ≠ 0 := by
  let P : BasePol (BaseAxes n p) := rename Sum.inl F * X (.inr 0)
  let Q := MvPolynomial.map (algebraMap k ℂ) E
  refine ⟨P*Q,?_,fun v h => right_ne_zero_of_mul (by rwa [map_mul] at h),?_⟩
  · obtain ⟨t,y,_,hy,hn⟩ := generic_block hb ha he
    have hp : eval (Sum.elim b y) P ≠ 0 := by
      rw [show P = _ from rfl,map_mul,eval_rename,eval_X]
      exact mul_ne_zero hF hy
    have hq : eval (Sum.elim (t • b) y) Q ≠ 0 := by
      rw [show Q = _ from rfl,eval_map]
      exact hn
    obtain ⟨s,hs⟩ := combine_tests hp hq
    refine ⟨1+s*(t-1),y,?_⟩
    have he' : Sum.elim ((1+s*(t-1)) • b) y =
        Sum.elim b y + s • (Sum.elim (t • b) y - Sum.elim b y) := by
      funext i
      cases i <;> simp
      ring
    rwa [he']
  intro l y hv
  rw [map_mul,show P = _ from rfl,map_mul,eval_rename,eval_X] at hv
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hv),
    right_ne_zero_of_mul (left_ne_zero_of_mul hv)⟩

lemma DenseMap.connected {I J : Type} [Fintype J] [IsAlgClosed k] {A : Set (J → ℂ)}
    {π : (J → ℂ) → I → ℂ} (h : DenseMap k A π) {D : BasePol I}
    (hc : ChartTest (cloud k A) π D) (hv : ∃ v, eval v D ≠ 0) :
    IsPreconnected {u ∈ cloud k A | eval (π u) D ≠ 0} := by
  obtain ⟨v,hv⟩ := hv
  obtain ⟨x,hx,he⟩ := hc.onto v hv
  obtain ⟨Q,hQ⟩ := h.complex_poly.pull D
  have hp := geometric_prime (vanishingIdeal k A) h.prime
  have hq : ∃ u ∈ zeroLocus ℂ (vanishingIdeal ℂ (cloud k A)), eval u Q ≠ 0 :=
    ⟨x,zeroLocus_vanishingIdeal_le _ hx,by rwa [hQ,he]⟩
  have hh := (principal_connected hp hq).1
  unfold principalPatch at hh
  rw [closure_eq] at hh
  simpa only [hQ,cloud] using hh

theorem spread_charts (h : Avoids Y L) (hy : ProjAlg n Y) (hi : irr Y)
    (hm : Minimal Y p) (hb : b 0 ≠ 0)
    (ha : AlgebraicIndependent k (fun i : Fin n => b i.succ / b 0))
    (hl : ∀ i j, L i j ∈ k) [IsAlgClosed k] [Algebra.IsAlgebraic (paramField k b) ℂ]
    (R : MvPolynomial (Fin n) ℂ) (hR : eval (fun i : Fin n => b i.succ / b 0) R ≠ 0) :
    ∃ D : MvPolynomial (BaseAxes n p) ℂ,
      (∃ (t : ℂ) (y : Vec p), eval (Sum.elim (t • b) y) D ≠ 0) ∧
      IsPreconnected {u ∈ spread k b Y | eval (blockProj L u) D ≠ 0} ∧
      (∀ l : Vec n, ∀ y : Vec p, eval (Sum.elim l y) D ≠ 0 →
        l 0 ≠ 0 ∧ y 0 ≠ 0 ∧ eval (fun i : Fin n => l i.succ / l 0) R ≠ 0 ∧
        (∀ z : Vec n, Sum.elim l z ∈ spread k b Y → linearProj L z = 0 → z = 0) ∧
        (∃ u ∈ spread k b Y, blockProj L u = Sum.elim l y)) ∧
      (∀ u ∈ spread k b Y, eval (blockProj L u) D ≠ 0 →
        NearLift (spread k b Y) (blockProj L) u ∧ NearInjective (spread k b Y) (blockProj L) u) ∧
      (∀ K, IsCompact K → (∀ v ∈ K, eval v D ≠ 0) →
        IsCompact (spread k b Y ∩ blockProj L ⁻¹' K)) := by
  have hd := dense_block h hy hi hm hb ha hl
  obtain ⟨E,he,hc⟩ := hd.charts (block_relation h hy hb)
  obtain ⟨F,hF,hf⟩ := ratio_and_avoid h hy hb hl R hR
  obtain ⟨D,hn,hd',hh⟩ := final_test hb ha E he hF
  have hD := hc.mono hd'
  refine ⟨D,hn,hd.connected hD ?_,?_,hD.regular,hD.compact⟩
  · obtain ⟨t,y,ht⟩ := hn
    exact ⟨_,ht⟩
  intro l y hv
  obtain ⟨h₁,h₂⟩ := hh _ _ hv
  obtain ⟨h₃,h₄,h₅⟩ := hf _ h₁
  exact ⟨h₃,h₂,h₄,h₅,hD.onto _ hv⟩

end Incidence
end

-- Orientation

noncomputable section
namespace Incidence
open Set Metric OMA.S_wp_hodge_conjecture Route04 Route04.PD Route04.MV Route04.Prism
open scoped Classical BigOperators Topology

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem orientation (m : ℕ) (d : Module.finrank ℝ F = m) :
    ∃ o : F → Chain m F, (∀ x, ¬Bounds univ (univ \ {x}) (o x)) ∧
    ∀ K : Set F, IsCompact K → ∃ c : Chain m F, Rel univ (univ \ K) c ∧
      ∀ x ∈ K, Bounds univ (univ \ {x}) (c - o x) := by
  obtain ⟨a,za,ne,_⟩ := (local_vector m d (0:F)).2
  have extend (K : Set F) (hk : IsCompact K) (cv : Convex ℝ K) (hz : 0 ∈ K) :
      ∃ c : Chain m F, Rel univ Kᶜ c ∧ Bounds univ (punct 0) (a-c) := by
    obtain ⟨c,zc,_,hc⟩ := (compact_bridge hk cv hz m).back a za
    rw [act_id] at hc
    exact ⟨c,zc,hc⟩
  let B := fun x : F => closedBall (0:F) ‖x‖
  have h0 (x : F) : 0 ∈ B x := mem_closedBall_self (norm_nonneg _)
  have hx (x : F) : x ∈ B x := by simp [B]
  have cp (x : F) : IsCompact (B x) := isCompact_closedBall _ _
  have cv (x : F) : Convex ℝ (B x) := convex_closedBall _ _
  choose o ho he using fun x => extend (B x) (cp x) (cv x) (h0 x)
  refine ⟨o,?_,?_⟩
  · intro x hb
    apply ne
    apply (he x).of_diff
    exact (compact_bound (cp x) (cv x) (hx x) (ho x)
      (hb.mono Subset.rfl (fun _ h => h.2))).mono Subset.rfl (larger (h0 x))
  intro K hK
  obtain ⟨r,hr⟩ := hK.isBounded.subset_closedBall (0:F)
  let D := closedBall (0:F) (max 0 r)
  have sub : K ⊆ D := hr.trans (closedBall_subset_closedBall (le_max_right _ _))
  obtain ⟨c,zc,hc⟩ := extend D (isCompact_closedBall _ _) (convex_closedBall _ _)
    (mem_closedBall_self (le_max_left _ _))
  refine ⟨c,zc.enlarge Subset.rfl (fun _ h => ⟨mem_univ _,fun e => h (sub e)⟩),?_⟩
  intro x h
  have hs : B x ⊆ D := closedBall_subset_closedBall (by
    simpa only [D,mem_closedBall,dist_zero_right] using sub h)
  have hn := compact_bound (cp x) (cv x) (h0 x)
    ((zc.enlarge Subset.rfl (compl_subset_compl.mpr hs)).sub (ho x))
    (hc.symm.trans (he x))
  exact hn.mono Subset.rfl fun _ hz => ⟨mem_univ _,larger (hx x) hz⟩

end Incidence
end

-- Reading

noncomputable section
namespace Incidence
open Set Metric Module OMA.S_wp_hodge_conjecture Route04 Route04.PD Route04.MV Route04.Prism Route04.Flags Route04.Weighted
open scoped Classical BigOperators Topology
variable {E : Type} [TopologicalSpace E] {X U : Set E} {m : ℕ}

def Cocy (X : Set E) (q : Dual ℚ (Chain m E)) :=
  ∀ d, ChainIn X d → q (boundary m d) = 0

def Away (U : Set E) (q : Dual ℚ (Chain m E)) :=
  ∀ c, ChainIn U c → q c = 0

lemma pairing {q : Dual ℚ (Chain m E)} (hq : Cocy X q) (hu : Away U q)
    {c : Chain m E} (hc : Bounds X U c) : q c = 0 := by
  obtain ⟨d,hd,he⟩ := hc
  have h := hu _ he
  rwa [map_sub,hq _ hd,sub_zero] at h

lemma separate {a : Chain m E} (ha : ¬ Bounds X U a) :
    ∃ q : Dual ℚ (Chain m E), Cocy X q ∧ Away U q ∧ q a = 1 := by
  let S : Submodule ℚ (Chain m E) :=
    { carrier := {c | Bounds X U c}
      zero_mem' := Bounds.of_chain (nil _ _)
      add_mem' := fun hx hy => Bounds.add hx hy
      smul_mem' := fun r _ hx => Bounds.scale r hx }
  have hn : a ∉ S := ha
  obtain ⟨q,hq,h⟩ := Submodule.exists_le_ker_of_notMem hn
  refine ⟨(q a)⁻¹ • q,?_,?_,?_⟩
  · intro d hd
    have hz : q (boundary m d) = 0 :=
      h (show boundary m d ∈ S from Bounds.of_fills ⟨d,hd,rfl⟩)
    simp [hz]
  · intro c hc
    have hz : q c = 0 := h (show c ∈ S from Bounds.of_chain hc)
    simp [hz]
  exact inv_mul_cancel₀ hq

abbrev Fundamental (n : ℕ) (a : Chain (2*n) (HSpace n)) :=
  ChainIn (ambient n) a ∧ IsCycle a ∧ ¬ Fills (ambient n) a

lemma localized {n : ℕ} {a : Chain (2*n) (HSpace n)} (ha : Fundamental n a)
    {b : HSpace n} (hb : b ∈ ambient n) :
    ∃ q : Dual ℚ (Chain (2*n) (HSpace n)), Cocy (ambient n) q ∧
      Away (ambient n \ {b}) q ∧ q a = 1 :=
  separate ((PD.projective (Full.smooth_ambient n)).all_points
    (Tube.compact (Full.smooth_ambient n).1) (Full.connected n).2 ha.1 ha.2.1 ha.2.2 _ hb)

lemma common_reading {n : ℕ} {a : Chain (2*n) (HSpace n)} (ha : Fundamental n a)
    {q r : Dual ℚ (Chain (2*n) (HSpace n))} (hq : Cocy (ambient n) q)
    (hr : Cocy (ambient n) r) (e : q a = r a)
    (c : Chain (2*n) (HSpace n)) (hc : ChainIn (ambient n) c) (hz : IsCycle c) :
    q c = r c := by
  let s := Full.smooth_ambient n
  have loc := PD.projective s
  obtain ⟨x,hx⟩ := s.2.1.1
  have hne := loc.all_points (Tube.compact s.1) s.2.1.2 ha.1 ha.2.1 ha.2.2 x hx
  obtain ⟨t,ht⟩ := Core.any (loc.point x hx).2 ⟨ha.1,zero_border ha.2.1⟩ hne
    ⟨hc,zero_border hz⟩
  have rel := (show Rel (ambient n) ∅ c from ⟨hc,zero_border hz⟩).sub
    ((show Rel (ambient n) ∅ a from ⟨ha.1,zero_border ha.2.1⟩).scale t)
  have he : Fills (ambient n) (c - t • a) := by
    by_contra bad
    have h := Rel.iff_empty.mp rel
    exact loc.all_points (Tube.compact s.1) s.2.1.2 h.1 h.2 bad _ hx ht
  obtain ⟨d,hd,hd'⟩ := he
  have h1 := hq d hd
  have h2 := hr d hd
  rw [hd',map_sub,map_smul,sub_eq_zero,e] at h1
  rw [hd',map_sub,map_smul,sub_eq_zero] at h2
  exact h1.trans h2.symm

end Incidence
end

-- Tubes

noncomputable section
namespace Incidence
open Set Metric Module OMA.S_wp_hodge_conjecture Route04 Route04.PD Route04.MV Route04.Weighted
open OMA.PairHodge HodgePair.Rel TeamProjective
open scoped Classical BigOperators Topology
variable {n j : ℕ} {X B K : Set (HSpace n)}

theorem shrink_off (hX : ProjAlg n X) (hB : ProjAlg n B) (hs : B ⊆ X)
    (hK : IsCompact K) (hk : K ⊆ X \ B) :
    ∃ L : Set (HSpace n), IsCompact L ∧ L ⊆ X \ B ∧ K ⊆ L ∧
      ∀ (j : ℕ) (c : Chain j (HSpace n)), ChainIn (X \ L) c → IsCycle c →
        ∃ d, ChainIn B d ∧ IsCycle d ∧ Fills (X \ K) (c - d) := by
  obtain ⟨U,f,ou,hx,fx,mf⟩ := projector_retracts hX
  obtain ⟨V,g,ov,hb,gx,mg⟩ := projector_retracts hB
  have bdis : B ⊆ X \ K := fun _ h => ⟨hs h,fun e => (hk e).2 h⟩
  let D := U \ f ⁻¹' K
  have od : IsOpen D := ou.sdiff (hK.isClosed.preimage f.continuous)
  have bd : B ⊆ D := by
    intro x h
    exact ⟨hx (hs h),fun e => (bdis h).2 (fx x (hs h) ▸ (show f x ∈ K from e))⟩
  have fd : ∀ y ∈ D, f y ∈ X \ K := fun _ h => ⟨mf _ h.1,h.2⟩
  obtain ⟨ε,he,hε⟩ := (isCompact_of_projAlg hB).exists_thickening_subset_open od bd
  let N := (V ∩ {x | dist x (g x) < ε}) \ K
  have on' : IsOpen N :=
    (ov.inter (isOpen_lt (continuous_id.dist g.continuous) continuous_const)).sdiff hK.isClosed
  have bn : B ⊆ N := by
    intro x h
    exact ⟨⟨hb h,show dist x (g x) < ε from by rw [gx _ h,dist_self]; exact he⟩,(bdis h).2⟩
  refine ⟨X \ N,(isCompact_of_projAlg hX).inter_right on'.isClosed_compl,fun _ h => ⟨h.1,fun e => h.2 (bn e)⟩,
    fun _ h => ⟨(hk h).1,fun e => e.2 h⟩,?_⟩
  intro j c ic z
  have sc : ChainIn N c := by
    apply enlarge ic
    intro x h
    by_contra hn
    exact h.2 ⟨h.1,hn⟩
  have gd : ∀ x ∈ N, g x ∈ B := fun _ h => mg _ h.1.1
  have gc := chainIn_pushChain gd sc
  have inside : ∀ x ∈ N, ∀ t ∈ Icc (0:ℝ) 1, (1-t) • x + t • g x ∈ D := by
    intro x h t ht
    exact hε (mem_thickening_iff.mpr ⟨g x,gd x h,
      convex_ball (g x) ε (mem_ball.mpr h.1.2) (mem_ball_self he)
        (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)⟩)
  refine ⟨pushChain g c,gc,push_cycle g z,pushChain f (sweep g j c),
    chainIn_pushChain fd (sweep_inside inside sc),?_⟩
  rw [boundary_pushChain,boundary_sweep g z,map_sub,
    push_fixed fx (enlarge ic sdiff_subset),push_fixed fx (enlarge gc hs)]

def AbsVan {E : Type} [TopologicalSpace E] (X : Set E) (j : ℕ) : Prop :=
  ∀ c : Chain j E, ChainIn X c → IsCycle c → Fills X c

theorem fill_off (hX : ProjAlg n X) (hB : ProjAlg n B) (hs : B ⊆ X)
    (hK : IsCompact K) (hk : K ⊆ X \ B)
    (hv : AbsVan B j) :
    ∃ L : Set (HSpace n), IsCompact L ∧ L ⊆ X \ B ∧ K ⊆ L ∧
      ∀ c : Chain j (HSpace n), ChainIn (X \ L) c → IsCycle c → Fills (X \ K) c := by
  obtain ⟨L,hl,hls,he,h⟩ := shrink_off hX hB hs hK hk
  refine ⟨L,hl,hls,he,?_⟩
  intro c ic z
  obtain ⟨d,id',zd,hd⟩ := h _ _ ic z
  obtain ⟨e,ie,be⟩ := hv d id' zd
  obtain ⟨b,ib,bb⟩ := hd
  exact ⟨b+e,plus ib (enlarge ie (fun _ hx => ⟨hs hx,fun hy => (hk hy).2 hx⟩)),
    by rw [map_add,bb,be,sub_add_cancel]⟩

end Incidence
end

-- Restrict

noncomputable section
namespace Incidence
open Set
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
variable {A O B : Set E}

theorem ProjectionAtlas.restrict (h : ProjectionAtlas A F) (ho : IsOpen O) :
    ProjectionAtlas (A ∩ O) F := by
  obtain ⟨π,hπ⟩ := h
  refine ⟨π,?_⟩
  intro x hx
  obtain ⟨D,V,f,hV,hxV,hD,hf,hπ',he,hl⟩ := hπ x hx.1
  refine ⟨D ∩ f ⁻¹' O,V,f,hV,hxV,?_,hf.mono inter_subset_left,
    hπ'.mono (inter_subset_inter_left _ inter_subset_left),?_,fun y hy => hl y hy.1⟩
  · rw [isOpen_iff_mem_nhds]
    intro y hy
    exact Filter.inter_mem (hD.mem_nhds hy.1)
      (((hf y hy.1).continuousAt (hD.mem_nhds hy.1)).preimage_mem_nhds (ho.mem_nhds hy.2))
  ext z
  rw [image_inter_preimage,he]
  exact ⟨fun r => ⟨⟨r.1.1,r.2⟩,r.1.2⟩,fun r => ⟨⟨r.1.1,r.2⟩,r.1.2⟩⟩

theorem ProjectionAtlas.diff (h : ProjectionAtlas A F) (hb : IsClosed B) :
    ProjectionAtlas (A \ B) F := h.restrict hb.isOpen_compl

end Incidence
end

-- Glue

noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set Route04 Route04.PD Route04.MV Route04.Prism
open VerifiedStokes.W863SingularHomology VerifiedStokes.W863RegisteredSubdivision
open scoped Classical BigOperators Topology
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {j m : ℕ}
  {X A B U V K L : Set E} {a b c : Chain j E}

def Regular (A : Set E) (F : Type) [TopologicalSpace F] : Prop :=
  ∃ π : E → F, ∀ x ∈ A, ∃ (D : Set F) (U : Set E), IsOpen D ∧ Opened A U ∧ x ∈ U ∧
    ∃ t : Patch D U, EqOn t.g π U

def EuclideanOrientation (m : ℕ) (F : Type) [TopologicalSpace F] : Prop :=
   ∃ o : F → Chain m F, (∀ x, ¬Bounds univ (univ \ {x}) (o x)) ∧
     ∀ K : Set F, IsCompact K → ∃ c : Chain m F, Rel univ (univ \ K) c ∧
       ∀ x ∈ K, Bounds univ (univ \ {x}) (c - o x)

lemma split_difference (hu : Opened X U) (hv : Opened X V)
    (za : Rel X U a) (zb : Rel X V b) (h : Bounds X (U ∪ V) (a-b)) :
    ∃ (u v : Chain j E), ChainIn U u ∧ ChainIn V v ∧
      ∃ d, ChainIn X d ∧ a-b = boundary j d + (u-v) := by
  obtain ⟨w,iw,z⟩ := h
  let c := a-b-boundary j w
  have ic : ChainIn X c := minus (minus za.inside zb.inside) (edge iw)
  obtain ⟨l,u,v,iu,iv,e⟩ := cut hu hv z
  have ht := track_in l ic
  cases j with
  | zero =>
    have he : boundary 0 (PD.track l 0 c) = c - ((subdivision 0)^[l]) c := by
      clear ht e
      induction l with
      | zero => simp [PD.track]
      | succ l ih =>
        rw [track_next,map_add,ih,boundary_correction_zero,Function.iterate_succ_apply']
        abel
    refine ⟨u,-v,iu,negative iv,w + PD.track l 0 c,plus iw ht,?_⟩
    rw [map_add,he]
    dsimp only [c]
    rw [e]
    abel
  | succ j =>
    refine ⟨u + PD.track l j (boundary j a), PD.track l j (boundary j b) - v,
      plus iu (track_in l za.edge),minus (track_in l zb.edge) iv,
      w + PD.track l (j+1) c,plus iw ht,?_⟩
    rw [map_add,track_boundary]
    dsimp only [c]
    rw [e,map_sub,map_sub,boundary_boundary,map_zero,sub_zero,map_sub,map_sub]
    abel

lemma glue_open (hu : Opened X U) (hv : Opened X V)
    (za : Rel X U a) (zb : Rel X V b) (h : Bounds X (U ∪ V) (a-b)) :
    ∃ c, Rel X (U ∩ V) c ∧ Bounds X U (c-a) ∧ Bounds X V (c-b) := by
  obtain ⟨u,v,iu,iv,d,id',e⟩ := split_difference hu hv za zb h
  let c := a-u
  have h1 : Bounds X U (c-a) := by
    rw [show c-a = -u by dsimp [c]; abel]
    exact Bounds.of_chain (negative iu)
  have h2 : Bounds X V (c-b) := by
    refine ⟨d,id',?_⟩
    rw [show c-b-boundary j d = -v by dsimp [c]; linear_combination (norm := abel) e]
    exact negative iv
  have hc : Rel X U c := by simpa using za.sub (h1.symm.rel hu.sub)
  have hc' : Rel X V c := by simpa using zb.sub (h2.symm.rel hv.sub)
  refine ⟨c,⟨hc.inside,?_⟩,h1,h2⟩
  cases j with
  | zero => trivial
  | succ j => exact overlap hc.edge hc'.edge

lemma glue_compact [T2Space E] (hk : IsCompact K) (hl : IsCompact L)
    (za : Rel X (X \ K) a) (zb : Rel X (X \ L) b)
    (h : Bounds X (X \ (K ∩ L)) (a-b)) :
    ∃ c, Rel X (X \ (K ∪ L)) c ∧ Bounds X (X \ K) (c-a) ∧ Bounds X (X \ L) (c-b) := by
  rw [show X \ (K ∩ L) = X \ K ∪ X \ L by ext; simp; tauto] at h
  rw [show X \ (K ∪ L) = (X \ K) ∩ (X \ L) by ext; simp; tauto]
  exact glue_open (Opened.diff hk.isClosed _) (Opened.diff hl.isClosed _) za zb h

end Incidence
end

-- Patches

noncomputable section
namespace Incidence
open Set Route04.PD Metric
open scoped Classical Topology
variable {E F : Type} [MetricSpace E] [MetricSpace F] {X A V : Set E}

-- Chart construction adapted from @drdedge, #405043, Apache-2.0.
theorem projecting_chart [TietzeExtension.{0,0} E] [TietzeExtension.{0,0} F]
    {D : Set F} {x : E} {f : F → E} {g : E → F}
    (cl : IsClosed X) (ox : x ∈ X) (ov : IsOpen V) (xv : x ∈ V)
    (od : IsOpen D) (cf : ContinuousOn f D) (cg : ContinuousOn g (X ∩ V))
    (s : f '' D = X ∩ V) (l : ∀ y ∈ D, g (f y) = y) :
    ∃ (W : Set F) (U : Set E), IsOpen W ∧ Opened X U ∧ x ∈ U ∧ U ⊆ V ∧ ∃ t : Patch W U, EqOn t.g g U := by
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
    ⟨ox,mem_ball_self pe,?_⟩,fun _ h => (a (inside h)).2,⟨P,G,fun _ hu => (points _ hu).1,
      fun _ hy => hy.2.2,fun _ hu => (points _ hu).2,?_⟩,fun _ h => hG (inside h)⟩
  · change G x ∈ W
    rw [hG (show x ∈ A from ⟨ox,mem_closedBall_self pe.le⟩)]
    exact mem_ball_self pδ
  · intro y hy
    rw [hP (ball_subset_closedBall (show G y ∈ W from hy.2.2)),hG (inside hy)]
    exact (back _ (a (inside hy))).2

theorem ProjectionAtlas.regular [TietzeExtension.{0,0} E] [TietzeExtension.{0,0} F]
    (h : ProjectionAtlas A F) (hx : IsClosed X) (ha : Opened X A) : Regular A F := by
  obtain ⟨B,hB,rfl⟩ := ha
  obtain ⟨π,hπ⟩ := h
  refine ⟨π,?_⟩
  intro x hxa
  obtain ⟨D,V,f,hV,hxV,hD,hf,hg,he,hl⟩ := hπ x hxa
  rw [inter_assoc] at he hg
  obtain ⟨W,U,ho,hu,hxu,hs,t,ht⟩ := projecting_chart hx hxa.1
    (hB.inter hV) ⟨hxa.2,hxV⟩ hD hf hg he hl
  refine ⟨W,U,ho,?_,hxu,t,ht⟩
  obtain ⟨O,hO,rfl⟩ := hu
  exact ⟨O,hO,Subset.antisymm (fun _ h => ⟨⟨h.1,(hs h).1⟩,h.2⟩)
    (fun _ h => ⟨h.1.1,h.2⟩)⟩

theorem Regular.atlas {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace F] {A : Set E} (h : Regular A F) : HasAtlas A F := by
  obtain ⟨π,hπ⟩ := h
  intro x hx
  obtain ⟨D,U,hD,hU,hxU,t,_⟩ := hπ x hx
  exact ⟨D,U,hD,hU,hxU,⟨t⟩⟩

end Incidence
end

-- Germ

noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set Route04 Route04.PD Route04.MV Route04.Prism
open scoped Classical Topology
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {j m : ℕ}
  {A U V K : Set E} {D : Set F} {x : E}
  {a b c : Chain m E} {π : E → F} {o : F → Chain m F}

lemma restrict_bounds (h : Bounds A (A \ K) c) (hx : x ∈ K) :
    Bounds A (A \ {x}) c :=
  h.mono Subset.rfl (sdiff_subset_sdiff_right (singleton_subset_iff.mpr hx))

lemma localize (hu : Opened A U) (hk : IsClosed K) (hs : K ⊆ U)
    (h : Rel A (A \ K) c) : ∃ v, Rel U (U \ K) v ∧ Bounds A (A \ K) (c-v) := by
  obtain ⟨v,hv,b⟩ := excise_rep (Opened.diff hk A) hu (diff_cov A hs) h
  rw [diff_inter A U K hu.sub] at hv
  exact ⟨v,hv,b⟩

structure ProjectionPatch (π : E → F) (x : E) (A U : Set E) (D : Set F) extends Patch D U where
  od : IsOpen D
  ou : Opened A U
  xu : x ∈ U
  agree : EqOn g π U

namespace ProjectionPatch
variable (t : ProjectionPatch π x A U D)

lemma at_x : t.g x = π x := t.agree t.xu
include t in
lemma center : π x ∈ D := t.at_x ▸ t.back t.xu
lemma forward_center : t.f (π x) = x := by rw [← t.at_x,t.right x t.xu]

lemma away_g : MapsTo t.g (U \ {x}) (D \ {π x}) := by
  intro y hy
  refine ⟨t.back hy.1,fun e => hy.2 ?_⟩
  exact (t.right y hy.1).symm.trans ((congrArg t.f (show t.g y = π x from e)).trans t.forward_center)

lemma away_f : MapsTo t.f (D \ {π x}) (U \ {x}) := by
  intro y hy
  refine ⟨t.forward hy.1,fun e => hy.2 ?_⟩
  exact (t.left y hy.1).symm.trans ((congrArg t.g (show t.f y = x from e)).trans t.at_x)

lemma inject [T1Space F] (hi : ChainIn U c)
    (h : Bounds univ (univ \ {π x}) (act m t.g c)) : Bounds A (A \ {x}) c := by
  have hm := diff_bounds (Opened.abs t.od) isClosed_singleton (singleton_subset_iff.mpr t.center)
    (act_in t.back hi) h
  have hh := hm.act t.forward t.away_f
  rw [act_back t.g t.f t.right hi] at hh
  exact hh.mono t.ou.sub (sdiff_subset_sdiff_left t.ou.sub)

lemma nonzero [T1Space E] (hi : ChainIn U c)
    (h : ¬ Bounds univ (univ \ {π x}) (act m t.g c)) : ¬ Bounds A (A \ {x}) c := by
  intro hz
  have hr := diff_bounds t.ou isClosed_singleton (singleton_subset_iff.mpr t.xu) hi hz
  exact h ((hr.act t.back t.away_g).mono (subset_univ _) (sdiff_subset_sdiff_left (subset_univ _)))

end ProjectionPatch

def OrientedAt (A : Set E) (π : E → F) (o : F → Chain m F) (x : E) (c : Chain m E) : Prop :=
  ∃ (U : Set E) (D : Set F) (t : ProjectionPatch π x A U D) (v : Chain m E),
    Rel U (U \ {x}) v ∧ Bounds A (A \ {x}) (c-v) ∧
      Bounds univ (univ \ {π x}) (act m t.g v - o (π x))

lemma OrientedAt.transfer (h : OrientedAt A π o x c) (h' : Bounds A (A \ {x}) (b-c)) :
    OrientedAt A π o x b := by
  obtain ⟨U,D,t,v,hv,r,e⟩ := h
  exact ⟨U,D,t,v,hv,h'.trans r,e⟩

lemma OrientedAt.nonzero [T1Space E] (h : OrientedAt A π o x c)
    (ho : ¬ Bounds univ (univ \ {π x}) (o (π x))) : ¬ Bounds A (A \ {x}) c := by
  obtain ⟨U,D,t,v,hv,r,e⟩ := h
  intro z
  exact t.nonzero hv.inside (fun h' => ho (e.symm.of_diff h')) (r.symm.of_diff z)

lemma opened_inter (hu : Opened A U) (hv : Opened A V) : Opened U (U ∩ V) := by
  obtain ⟨O,ho,rfl⟩ := hv
  exact ⟨O,ho,Subset.antisymm (fun _ h => ⟨h.1,h.2.2⟩) (fun _ h => ⟨h.1,hu.sub h.1,h.2⟩)⟩

lemma patch_localize [T1Space E] (t : ProjectionPatch π x A U D) (hv : Opened A V)
    (hx : x ∈ V) (hc : Rel U (U \ {x}) c)
    (ho : Bounds univ (univ \ {π x}) (act m t.g c - o (π x))) :
    ∃ w : Chain m E, ChainIn U w ∧ ChainIn V w ∧ Bounds A (A \ {x}) (c-w) ∧
      Bounds univ (univ \ {π x}) (act m t.g w - o (π x)) := by
  obtain ⟨w,hw,e⟩ := localize (opened_inter t.ou hv) isClosed_singleton
    (singleton_subset_iff.mpr ⟨t.xu,hx⟩) hc
  refine ⟨w,enlarge hw.inside inter_subset_left,enlarge hw.inside inter_subset_right,
    e.mono t.ou.sub (sdiff_subset_sdiff_left t.ou.sub),?_⟩
  have h := (e.act t.back t.away_g).mono (subset_univ _) (sdiff_subset_sdiff_left (subset_univ _))
  rw [map_sub] at h
  exact h.symm.trans ho

lemma OrientedAt.unique [T1Space E] [T1Space F] (ha : OrientedAt A π o x a)
    (hb : OrientedAt A π o x b) : Bounds A (A \ {x}) (a-b) := by
  obtain ⟨U,D,t,v,hv,r,e⟩ := ha
  obtain ⟨V,D',t',v',hv',r',e'⟩ := hb
  obtain ⟨w,iw,_,h,hg⟩ := patch_localize t t'.ou t'.xu hv e
  obtain ⟨u,iu,iu',h',hg'⟩ := patch_localize t' t.ou t.xu hv' e'
  refine (r.trans h).trans (Bounds.trans ?_ (r'.trans h').symm)
  apply t.inject (minus iw iu')
  have he : act m t.g u = act m t'.g u := by
    apply act_eq _ _ _ (overlap iu iu')
    intro s hs
    rw [act_point,act_point]
    exact congrArg Route04.Prism.point (ContinuousMap.ext fun z =>
      (t.agree (hs z).2).trans (t'.agree (hs z).1).symm)
  rw [map_sub,he]
  exact hg.trans hg'.symm

end Incidence
end

-- Compact

noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set Route04 Route04.PD Route04.MV Route04.Prism
open scoped Classical Topology
section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {m : ℕ}
  {A U K L : Set E} {D : Set F} {x : E}
  {π : E → F} {o : F → Chain m F}

def Projected (A : Set E) (π : E → F) : Prop :=
  ∀ x ∈ A, ∃ (D : Set F) (U : Set E), IsOpen D ∧ Opened A U ∧ x ∈ U ∧
    ∃ t : Patch D U, EqOn t.g π U

def Orienting (o : F → Chain m F) : Prop :=
  ∀ K : Set F, IsCompact K → ∃ c : Chain m F, Rel univ (univ \ K) c ∧
    ∀ x ∈ K, Bounds univ (univ \ {x}) (c - o x)

def Represents (A : Set E) (π : E → F) (o : F → Chain m F) (K : Set E) : Prop :=
  ∃ c, Rel A (A \ K) c ∧ ∀ x ∈ K, OrientedAt A π o x c

lemma Represents.mono (h : Represents A π o K) (hs : L ⊆ K) :
    Represents A π o L := by
  obtain ⟨c,hc,h⟩ := h
  exact ⟨c,hc.enlarge Subset.rfl (sdiff_subset_sdiff_right hs),fun x hx => h x (hs hx)⟩

lemma patch_represents [T2Space F] (ho : ∀ B : Set F, IsCompact B →
    ∃ c : Chain m F, Rel univ (univ \ B) c ∧ ∀ y ∈ B, Bounds univ (univ \ {y}) (c-o y))
    (t : ProjectionPatch π x A U D) (hk : IsCompact K) (hs : K ⊆ U) :
    Represents A π o K := by
  let B := t.g '' K
  have hb : IsCompact B := hk.image t.g.continuous
  have hbd : B ⊆ D := image_subset_iff.mpr (t.back.mono_left hs)
  obtain ⟨c,hc,h⟩ := ho B hb
  obtain ⟨v,hv,r⟩ := localize (Opened.abs t.od) hb.isClosed hbd hc
  have hf : MapsTo t.f (D \ B) (U \ K) := by
    intro y hy
    exact ⟨t.forward hy.1,fun e => hy.2 ⟨_,e,t.left y hy.1⟩⟩
  have hw := hv.act t.forward hf
  refine ⟨act m t.f v,hw.enlarge t.ou.sub (sdiff_subset_sdiff_left t.ou.sub),?_⟩
  intro y hy
  let t' : ProjectionPatch π y A U D := ⟨t.toPatch,t.od,t.ou,hs hy,t.agree⟩
  refine ⟨U,D,t',_,hw.enlarge Subset.rfl (sdiff_subset_sdiff_right (singleton_subset_iff.mpr hy)),
    Bounds.of_chain (by rw [sub_self]; exact nil _ _),?_⟩
  have he : π y ∈ B := ⟨y,hy,t.agree (hs hy)⟩
  change Bounds _ _ (act m t.g (act m t.f v) - _)
  rw [act_back t.f t.g t.left hv.inside]
  exact (restrict_bounds r he).symm.trans (h _ he)
end

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace F] [T2Space F] {m j : ℕ} {A K L : Set E} {c : Chain j E}
  {π : E → F} {o : F → Chain m F}

lemma detect_compact (h : Local m A) (hk : IsCompact K) (hs : K ⊆ A)
    (hj : m ≤ j) (z : Rel A (A \ K) c) (b : ∀ x ∈ K, Bounds A (A \ {x}) c) :
    Bounds A (A \ K) c := by
  let d := Module.finrank ℝ E
  let f : E ≃L[ℝ] (Fin d → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [d])
  exact detect (fun i x => f x i) (fun i => (continuous_apply i).comp f.continuous)
    (fun _ _ e => f.injective (funext e)) h hk hs hj z b

lemma Represents.union (h : Local m A) (hk : IsCompact K) (hl : IsCompact L)
    (hs : K ⊆ A) (ha : Represents A π o K) (hb : Represents A π o L) :
    Represents A π o (K ∪ L) := by
  obtain ⟨a,za,ia⟩ := ha
  obtain ⟨b,zb,ib⟩ := hb
  have he : Bounds A (A \ (K ∩ L)) (a-b) := by
    refine detect_compact h (hk.inter_right hl.isClosed) (inter_subset_left.trans hs) le_rfl
      ((za.enlarge Subset.rfl (sdiff_subset_sdiff_right inter_subset_left)).sub
        (zb.enlarge Subset.rfl (sdiff_subset_sdiff_right inter_subset_right))) ?_
    exact fun x hx => (ia x hx.1).unique (ib x hx.2)
  obtain ⟨c,hc,x,y⟩ := glue_compact hk hl za zb he
  refine ⟨c,hc,?_⟩
  rintro z (hz|hz)
  · exact (ia z hz).transfer (restrict_bounds x hz)
  exact (ib z hz).transfer (restrict_bounds y hz)

lemma represent_compact (h : Local m A) (hk : IsCompact K) (hs : K ⊆ A)
    (hx : ∀ x ∈ K, ∃ L, L ⊆ A ∧ IsCompact L ∧ Around A x L ∧ Represents A π o L) :
    Represents A π o K := by
  let P := fun S : Set E => ∃ L, S ⊆ L ∧ L ⊆ A ∧ IsCompact L ∧ Represents A π o L
  suffices P K by
    obtain ⟨L,hL,_,_,hr⟩ := this
    exact hr.mono hL
  apply hk.induction_on (p := P)
  · exact ⟨∅,Subset.rfl,empty_subset _,isCompact_empty,
      0,⟨nil _ _,supported (nil _ _)⟩,fun _ e => e.elim⟩
  · rintro S T s ⟨L,hL,ha,hk',hr⟩
    exact ⟨L,s.trans hL,ha,hk',hr⟩
  · rintro S T ⟨L,hL,ha,hl,hr⟩ ⟨M,hM,hb,hm,hr'⟩
    exact ⟨L ∪ M,union_subset_union hL hM,union_subset ha hb,hl.union hm,hr.union h hl hm ha hr'⟩
  intro x hX
  obtain ⟨L,hL,hl,⟨O,ho,hxo,hsub⟩,hr⟩ := hx x hX
  exact ⟨L,mem_nhdsWithin.mpr ⟨O,ho,hxo,fun _ hz => hsub ⟨hs hz.2,hz.1⟩⟩,
    L,Subset.rfl,hL,hl,hr⟩

end

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {m : ℕ} {A K : Set E}

theorem Projected.represents {π : E → F} {o : F → Chain m F} (hπ : Projected A π)
    (d : Module.finrank ℝ F = m) (eo : Orienting o) (hk : IsCompact K) (hs : K ⊆ A) :
    Represents A π o K := by
  have ha := atlas_local d (Regular.atlas (A := A) ⟨π,hπ⟩)
  apply represent_compact ha hk hs
  intro x hx
  obtain ⟨D,U,hd,hu,hxU,t,he⟩ := hπ x (hs hx)
  let t' : ProjectionPatch π x A U D := ⟨t,hd,hu,hxU,he⟩
  obtain ⟨O,ho',hO⟩ := hu
  have hxO : x ∈ O := (show x ∈ A ∩ O from hO ▸ hxU).2
  obtain ⟨L,hl,cl,ar,_⟩ := ha.basis x (hs hx) O ho' hxO
  exact ⟨L,hl.trans inter_subset_left,cl,ar,patch_represents eo t' cl (hO.symm ▸ hl)⟩

theorem Regular.compact (h : Regular A F) (d : Module.finrank ℝ F = m)
    (hk : IsCompact K) (hs : K ⊆ A) :
    ∃ c : Chain m E, Rel A (A \ K) c ∧ ∀ x ∈ K, ¬Bounds A (A \ {x}) c := by
  obtain ⟨o,ho,eo⟩ := orientation m d
  obtain ⟨π,hπ⟩ := h
  have hp := Projected.represents hπ d (o := o) eo hk hs
  obtain ⟨c,zc,hc⟩ := hp
  exact ⟨c,zc,fun x hx => (hc x hx).nonzero (ho _)⟩
end

end Incidence
end

-- Absolute

noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set Route04 Route04.PD Route04.MV Route04.Weighted
open VerifiedStokes.W863SingularHomology
open scoped Classical Topology
section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {m : ℕ}
  {A X U : Set E} {x : E} {c : Chain m E} {π : E → F} {o : F → Chain m F}

lemma opened_trans (ha : Opened X A) (hu : Opened A U) : Opened X U := by
  obtain ⟨O,ho,rfl⟩ := ha
  obtain ⟨V,hv,rfl⟩ := hu
  exact ⟨O ∩ V,ho.inter hv,inter_assoc _ _ _⟩

lemma OrientedAt.enlarge (h : OrientedAt A π o x c) (ha : Opened X A) :
    OrientedAt X π o x c := by
  obtain ⟨U,D,t,v,hv,b,e⟩ := h
  exact ⟨U,D,⟨t.toPatch,t.od,opened_trans ha t.ou,t.xu,t.agree⟩,
    v,hv,b.mono ha.sub (sdiff_subset_sdiff_left ha.sub),e⟩
end

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {n m : ℕ} {X B K : Set (HSpace n)} {π : HSpace n → F} {o : F → Chain m F}

theorem Projected.absolute (h : Projected (X \ B) π) (d : Module.finrank ℝ F = m)
    (eo : Orienting o) (hX : ProjAlg n X) (hB : ProjAlg n B) (hs : B ⊆ X)
    (hv : ∀ j, m = j+1 → AbsVan B j) (hK : IsCompact K) (hk : K ⊆ X \ B) :
    ∃ c : Chain m (HSpace n), ChainIn X c ∧ IsCycle c ∧ ∀ x ∈ K, OrientedAt X π o x c := by
  have ha := Opened.diff (Tube.compact hB).isClosed X
  cases m with
  | zero =>
    obtain ⟨c,zc,ec⟩ := h.represents d eo hK hk
    exact ⟨c,enlarge zc.inside sdiff_subset,trivial,fun x hx => (ec x hx).enlarge ha⟩
  | succ j =>
    obtain ⟨L,hl,hl',hkl,hf⟩ := fill_off hX hB hs hK hk (hv j rfl)
    obtain ⟨c,zc,ec⟩ := h.represents d eo hl hl'
    have he : ChainIn (X \ L) (boundary j c) :=
      enlarge zc.edge (sdiff_subset_sdiff_left sdiff_subset)
    obtain ⟨b,ib,eb⟩ := hf _ he (isCycle_boundary j c)
    refine ⟨c-b,minus (enlarge zc.inside sdiff_subset) (enlarge ib sdiff_subset),?_,?_⟩
    · change boundary j (c-b) = 0
      rw [map_sub,eb,sub_self]
    intro x hx
    apply ((ec x (hkl hx)).enlarge ha).transfer
    rw [show c-b-c = -b by abel]
    exact restrict_bounds (Bounds.of_chain (negative ib)) hx

theorem Regular.absolute (h : Regular (X \ B) F) (d : Module.finrank ℝ F = m)
    (hX : ProjAlg n X) (hB : ProjAlg n B) (hs : B ⊆ X)
    (hv : ∀ j, m = j+1 → AbsVan B j) (hK : IsCompact K) (hk : K ⊆ X \ B) :
    ∃ c : Chain m (HSpace n), ChainIn X c ∧ IsCycle c ∧ ∀ x ∈ K, ¬Bounds X (X \ {x}) c := by
  obtain ⟨o,ho,eo⟩ := orientation m d
  obtain ⟨π,hπ⟩ := h
  obtain ⟨c,ic,zc,hc⟩ := Projected.absolute hπ d (o := o) eo hX hB hs hv hK hk
  exact ⟨c,ic,zc,fun x hx => (hc x hx).nonzero (ho _)⟩
end

end Incidence
end

-- Detect

noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set Route04 Route04.PD Route04.MV Route04.Weighted
open VerifiedStokes.W863SingularHomology
open scoped Classical Topology

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
   {m j : ℕ} {A X K : Set E} {c : Chain j E}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma reduce_at (ha : Opened X A) (hK : IsCompact K) (hk : K ⊆ A)
    (ic : ChainIn X c) (zc : IsCycle c) :
    ∃ v : Chain j E, Rel A (A \ K) v ∧
      ∀ S ⊆ K, IsClosed S → (Bounds X (X \ S) c ↔ Bounds A (A \ S) v) := by
  obtain ⟨v,iv,e⟩ := localize ha hK.isClosed hk (show Rel X (X \ K) c from ⟨ic,zero_border zc⟩)
  refine ⟨v,iv,?_⟩
  intro S hs hS
  have q := e.mono Subset.rfl (sdiff_subset_sdiff_right hs)
  exact ⟨fun r => diff_bounds ha hS (hs.trans hk) iv.inside (q.symm.of_diff r),
    fun r => q.of_diff (r.mono ha.sub (sdiff_subset_sdiff_left ha.sub))⟩

lemma detect_in_open (ha : Opened X A) (h : Local m A) (hK : IsCompact K) (hk : K ⊆ A)
    (hj : m ≤ j) (ic : ChainIn X c) (zc : IsCycle c)
    (b : ∀ x ∈ K, Bounds X (X \ {x}) c) : Bounds X (X \ K) c := by
  obtain ⟨v,iv,e⟩ := reduce_at ha hK hk ic zc
  apply (e _ Subset.rfl hK.isClosed).mpr
  exact detect_compact h hK hk hj iv (fun x hx =>
    (e _ (singleton_subset_iff.mpr hx) isClosed_singleton).mp (b _ hx))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma open_point (ha : Opened X A) (h : Local m A) {x : E} (hx : x ∈ A) :
    Elementary m X (X \ {x}) := by
  let t := excision (Opened.diff (isClosed_singleton (x := x)) X) ha
    (diff_cov X (singleton_subset_iff.mpr hx))
  have te : ∀ j, Bridge A (A \ {x}) j X (X \ {x}) j := by
    rw [← diff_inter X A {x} ha.sub]
    exact t
  exact transport te (h.point x hx)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma propagate (ha : Opened X A) (h : Local j A) (hcon : IsPreconnected A)
    (ic : ChainIn X c) (zc : IsCycle c) {x : E} (hx : x ∈ A)
    (bx : Bounds X (X \ {x}) c) : ∀ y ∈ A, Bounds X (X \ {y}) c := by
  let : PreconnectedSpace A := isPreconnected_iff_preconnectedSpace.mp hcon
  let S := {z : A | Bounds X (X \ {z.val}) c}
  have near (u : A) : ∀ᶠ v : A in 𝓝 u, v ∈ S ↔ u ∈ S := by
    obtain ⟨K,hs,hk,⟨O,ho,hu,hOK⟩,_,t⟩ := h.basis u u.property univ isOpen_univ (mem_univ _)
    obtain ⟨a,ia,e⟩ := reduce_at ha hk (hs.trans inter_subset_left) ic zc
    have eq (z : A) (hz : z.val ∈ O) : z ∈ S ↔ Bounds A (A \ K) a := by
      have hzk := hOK ⟨z.property,hz⟩
      rw [show (z ∈ S) = Bounds X (X \ {z.val}) c from rfl,
        e _ (singleton_subset_iff.mpr hzk) isClosed_singleton]
      exact ⟨t _ hzk _ ia,fun r => restrict_bounds r hzk⟩
    filter_upwards [(ho.preimage continuous_subtype_val).mem_nhds
      (show u ∈ Subtype.val ⁻¹' O from hu)] with v hv
    exact (eq v hv).trans (eq u hu).symm
  have hcl : IsClopen S := by
    refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_),isOpen_iff_mem_nhds.mpr ?_⟩
    · intro u hu
      filter_upwards [near u] with v hv
      exact fun r => hu (hv.mp r)
    intro u hu
    filter_upwards [near u] with v hv
    exact hv.mpr hu
  have he := hcl.eq_univ ⟨⟨x,hx⟩,bx⟩
  intro y hy
  exact show (⟨y,hy⟩ : A) ∈ S from he.symm ▸ mem_univ _
end

section
variable {n m j : ℕ} {X B : Set (HSpace n)} {c : Chain j (HSpace n)}
theorem reduce_to_exceptional (hX : ProjAlg n X) (hB : ProjAlg n B) (hs : B ⊆ X)
    (h : Local m (X \ B)) (hj : m ≤ j)
    (ic : ChainIn X c) (zc : IsCycle c)
    (b : ∀ x ∈ X \ B, Bounds X (X \ {x}) c) :
    ∃ a, ChainIn B a ∧ IsCycle a ∧ Fills X (c-a) := by
  obtain ⟨L,hl,hl',_,r⟩ := shrink_off hX hB hs isCompact_empty (empty_subset _)
  rw [sdiff_empty] at r
  obtain ⟨w,iw,e⟩ := detect_in_open (Opened.diff (Tube.compact hB).isClosed _) h hl hl'
    hj ic zc (fun x hx => b x (hl' hx))
  have hc : IsCycle (c-boundary j w) :=
    (Rel.iff_empty.mp ((Rel.iff_empty.mpr ⟨ic,zc⟩).sub
      (Rel.iff_empty.mpr ⟨edge iw,isCycle_boundary j w⟩))).2
  obtain ⟨a,ia,za,ha⟩ := r _ _ e hc
  exact ⟨a,ia,za,Fills.trans (b := c-boundary j w) ⟨w,iw,by abel⟩ ha⟩

theorem detect_off (hX : ProjAlg n X) (hB : ProjAlg n B) (hs : B ⊆ X)
    (h : Local m (X \ B)) (hj : m ≤ j) (hv : AbsVan B j)
    (ic : ChainIn X c) (zc : IsCycle c)
    (b : ∀ x ∈ X \ B, Bounds X (X \ {x}) c) : Fills X c := by
  obtain ⟨a,ia,za,ha⟩ := reduce_to_exceptional hX hB hs h hj ic zc b
  obtain ⟨u,iu,hu⟩ := hv a ia za
  exact ha.of_diff ⟨u,enlarge iu hs,hu⟩

theorem vanish_off (hX : ProjAlg n X) (hB : ProjAlg n B) (hs : B ⊆ X)
    (h : Local m (X \ B)) (hj : m < j) (hv : AbsVan B j) : AbsVan X j := by
  intro c ic zc
  refine detect_off hX hB hs h hj.le hv ic zc ?_
  intro x hx
  exact (open_point (Opened.diff (Tube.compact hB).isClosed _) h hx).1 j hj.ne' c
    ⟨ic,zero_border zc⟩
end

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

theorem peel_component (hy : ProjAlg n Y) (hn : Y.Nonempty) :
    ∃ U V, ProjAlg n U ∧ irr U ∧ ProjAlg n V ∧ V ⊂ Y ∧ Y = U ∪ V := by
  let P := fun T : Set (HSpace n) => ∀ Z, ProjAlg n Z → Z ⊂ Y → Y = T ∪ Z →
    ∃ U V, ProjAlg n U ∧ irr U ∧ ProjAlg n V ∧ V ⊂ Y ∧ Y = U ∪ V
  refine proj_induction P ?_ Y hy ∅ (empty_alg _) (empty_ssubset.mpr hn) (union_empty _).symm
  intro T ht ih Z hz hs he
  by_cases hi : irr T
  · exact ⟨T,Z,ht,hi,hz,hs,he⟩
  have ht' : T.Nonempty := by
    obtain ⟨x,hx,hxz⟩ := exists_of_ssubset hs
    rw [he] at hx
    exact ⟨x,hx.resolve_right hxz⟩
  obtain ⟨U,V,hu,hv,hu',hv',e⟩ := split_reducible ht ht' hi
  rw [e,union_assoc] at he
  by_cases h : Y ⊆ V ∪ Z
  · exact ih V hv' hv Z hz hs (Subset.antisymm h (he.symm ▸ subset_union_right))
  exact ih U hu' hu _ (union_alg hv hz) ⟨he.symm ▸ subset_union_right,h⟩ he

end Incidence
end

-- Layer

noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set Filter TeamLoci Route04 Route04.PD
open scoped Classical Topology
variable {n d p j : ℕ} {X Y Z B : Set (HSpace n)}

lemma small_mono (hy : SmallSupport n p X) (hz : ProjAlg n Y) (h : Y ⊆ X) :
    SmallSupport n p Y := by
  obtain ⟨L,hL⟩ := (small_iff.mp hy).2
  exact small_iff.mpr ⟨hz,L,fun z hz => hL z ⟨hz.1,h hz.2⟩⟩

lemma reg_local (hx : ProjAlg n X) (hb : ProjAlg n B)
    (h : ProjectionAtlas (X \ B) (HChartSpace d)) :
    Local (2*d) (X \ B) := by
  let : TietzeExtension.{0,0} ℂ := TietzeExtension.of_homeo Complex.equivRealProdCLM.toHomeomorph
  have ht := h.regular (Tube.compact hx).isClosed (Opened.diff (Tube.compact hb).isClosed _)
  apply atlas_local _ ht.atlas
  simp [HChartSpace,Module.finrank_pi_fintype,Complex.finrank_real_complex,mul_comm]

structure Layer (X : Set (HSpace n)) (p : ℕ) where
  Y : Set (HSpace n)
  B : Set (HSpace n)
  d : ℕ
  le : d ≤ p
  hy : ProjAlg n Y
  irrY : irr Y
  minimal : Minimal Y d
  small : SmallSupport n d Y
  hb : ProjAlg n B
  strict : B ⊂ X
  sub : Y ⊆ X
  cover : X ⊆ Y ∪ B
  atlas : Local (2*d) (X \ B)
  conn : IsPreconnected (X \ B)

theorem layer_exists (hx : SmallSupport n p X) (hn : X.Nonempty) : Nonempty (Layer X p) := by
  obtain ⟨Y,Z,hy,hi,hz,hz',e⟩ := peel_component hx.1 hn
  have yx : Y ⊆ X := e.symm ▸ subset_union_left
  obtain ⟨d,hd,hm,L,hL⟩ := minimal_dimension (small_mono hx hy yx)
  have hsy := small_iff.mpr ⟨hy,L,hL⟩
  obtain ⟨B,hb,hb',_,_,ha⟩ := projective_charts hy hi hm hsy
  have hnz : ¬Y ⊆ Z := fun h => hz'.2 (e.symm ▸ union_subset h Subset.rfl)
  have hnb : ¬Y ⊆ B ∪ Z :=
    fun h => (irr_in_union hy hi hb' hz h).elim hb.2 hnz
  have eq : X \ (B ∪ Z) = (Y \ B) \ Z := by
    rw [e]; ext; simp; tauto
  have eq' : X \ (B ∪ Z) = Y \ (Y ∩ (B ∪ Z)) := by
    rw [e]; ext; simp; tauto
  have halg := union_alg hb' hz
  have hpre := irreducible_open hy hi (inter_alg hy halg)
    ⟨inter_subset_left,fun h => hnb (h.trans inter_subset_right)⟩
  have cls := (Tube.compact hz).isClosed
  refine ⟨⟨Y,B ∪ Z,d,hd,hy,hi,hm,hsy,halg,
    ⟨union_subset (hb.1.trans yx) hz'.1,fun h => hnb (yx.trans h)⟩,yx,
    e.subset.trans (union_subset_union Subset.rfl subset_union_right),?_,eq'.symm ▸ hpre⟩⟩
  apply reg_local (d := d) hx.1 halg
  rw [eq]
  exact ha.diff cls

lemma vanish_empty (n j : ℕ) : AbsVan (∅ : Set (HSpace n)) j := by
  intro c ic _
  rw [inside_empty.mp ic]
  exact Route04.Weighted.Fills.zero _ _

theorem high_vanish (h : SmallSupport n p X) (hj : 2*p < j) : AbsVan X j := by
  refine proj_induction (n := n) (fun Y => SmallSupport n p Y → AbsVan Y j) ?_ X h.1 h
  intro Y hy ih hs
  by_cases hn : Y.Nonempty
  · obtain ⟨s⟩ := layer_exists hs hn
    exact vanish_off hy s.hb s.strict.1 s.atlas
      ((Nat.mul_le_mul_left 2 s.le).trans_lt hj)
      (ih _ s.strict s.hb (small_mono hs s.hb s.strict.1))
  rw [not_nonempty_iff_eq_empty.mp hn]
  exact vanish_empty _ _

theorem smaller_vanish (h : Smaller n p X) (hj : 2*p ≤ j+1) : AbsVan X j := by
  cases p with
  | zero =>
    rw [show X = ∅ from h]
    exact vanish_empty _ _
  | succ p => exact high_vanish (p := p) h (by omega)

end Incidence
end

-- DenseDetect

noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set Filter MvPolynomial TeamLoci TeamLoci.Geometry TeamProjective
open Route04 Route04.PD Route04.MV Route04.Weighted
open scoped Classical Topology
variable {n d p j : ℕ} {X Y Z B : Set (HSpace n)}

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

lemma bounds_open {E : Type} [NormedAddCommGroup E] {X : Set E} (c : Chain j E) :
    IsOpen {x | Bounds X (X \ {x}) c} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨d,id',h⟩
  let a := c - boundary j d
  have hx : x ∈ (foot a)ᶜ := fun h' => (foot_subset h h').2 rfl
  filter_upwards [(foot_compact a).isClosed.isOpen_compl.mem_nhds hx] with y hy
  refine ⟨d,id',?_⟩
  intro s hs t
  exact ⟨(h s hs t).1,fun e => hy ((show s t = y from e) ▸ foot_in a s hs t)⟩

def DenseNull (X : Set (HSpace n)) (p : ℕ) (c : Chain (2*p) (HSpace n)) : Prop :=
  ∀ Y ⊆ X, ProjAlg n Y → irr Y → Minimal Y p → ∀ Z, ProjAlg n Z → ¬Y ⊆ Z →
    ∃ x ∈ Y \ Z, Bounds X (X \ {x}) c

lemma dense_null {c : Chain (2*p) (HSpace n)}
    (h : ∀ Y ⊆ X, ProjAlg n Y → irr Y → Minimal Y p →
      ∃ x ∈ Y, Bounds X (X \ {x}) c) : DenseNull X p c := by
  intro Y hs hy hi hm Z hz hn
  obtain ⟨x,hx,hb⟩ := h Y hs hy hi hm
  obtain ⟨y,he,hw⟩ := mem_closure_iff.mp (dense_complement hy hi hz hn hx)
    _ (bounds_open c) hb
  exact ⟨y,hw,he⟩

lemma bounds_restrict {c : Chain j (HSpace n)} {x : HSpace n}
    (hy : ProjAlg n Y) (h : X ⊆ Y ∪ B) (hs : B ⊆ X)
    (ic : ChainIn B c) (zc : IsCycle c) (hx : x ∈ B \ Y)
    (hc : Bounds X (X \ {x}) c) : Bounds B (B \ {x}) c := by
  have ho := (Tube.compact hy).isClosed
  have he : X \ Y = B \ Y :=
    Subset.antisymm (fun _ hz => ⟨(h hz.1).resolve_left hz.2,hz.2⟩)
      (sdiff_subset_sdiff_left hs)
  have hu : Opened X (B \ Y) := he ▸ Opened.diff ho X
  obtain ⟨v,iv,e⟩ := localize (Opened.diff ho B) isClosed_singleton
    (singleton_subset_iff.mpr hx) (show Rel B (B \ {x}) c from ⟨ic,zero_border zc⟩)
  have hf := (e.mono hs (sdiff_subset_sdiff_left hs)).symm.of_diff hc
  have ht := diff_bounds hu isClosed_singleton (singleton_subset_iff.mpr hx) iv.inside hf
  exact e.of_diff (ht.mono sdiff_subset (sdiff_subset_sdiff_left sdiff_subset))

lemma Layer.escape (s : Layer X p) (hy : ProjAlg n Y) (hm : Minimal Y p)
    (hi : irr Y) (hs : Y ⊆ s.B) : ¬Y ⊆ s.Y := by
  intro h
  have hne : ¬s.Y ⊆ s.B := fun h' => s.strict.2 (s.cover.trans (union_subset h' Subset.rfl))
  obtain ⟨L,hL⟩ := (small_iff.mp s.small).2
  have hd := strict_smaller hL s.hy s.irrY s.minimal hy ⟨h,fun e => hne (e.trans hs)⟩
  have hl := s.le
  cases h' : s.d with
  | zero =>
    rw [h'] at hd
    obtain ⟨z,hz⟩ := reps_ne hi
    exact notMem_empty _ (show projPt z ∈ ∅ from (show Y = ∅ from hd) ▸ hz.2)
  | succ k =>
    rw [h'] at hd
    exact hm k (by omega) hd

end Incidence
end

-- DetectFiber

noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set TeamLoci
open Route04 Route04.PD Route04.MV Route04.Weighted
open scoped Classical Topology
variable {n p : ℕ} {X : Set (HSpace n)} {a c : Chain (2*p) (HSpace n)}

lemma Layer.reduce (s : Layer X p) (hX : ProjAlg n X)
    (ic : ChainIn X c) (zc : IsCycle c) (h : DenseNull X p c) :
    ∃ a, ChainIn s.B a ∧ IsCycle a ∧ Fills X (c-a) := by
  refine reduce_to_exceptional hX s.hb s.strict.1 s.atlas (Nat.mul_le_mul_left 2 s.le) ic zc ?_
  have ho := Opened.diff (Tube.compact s.hb).isClosed X
  rcases s.le.eq_or_lt with e|lt
  · have hm : Minimal s.Y p := Eq.mp (congrArg (Minimal s.Y) e) s.minimal
    have hne : ¬s.Y ⊆ s.B := fun h' => s.strict.2 (s.cover.trans (union_subset h' Subset.rfl))
    obtain ⟨x,hx,bx⟩ := h _ s.sub s.hy s.irrY hm s.B s.hb hne
    have hl : Local (2*p) (X \ s.B) := Eq.mp (congrArg (fun r => Local (2*r) (X \ s.B)) e) s.atlas
    exact propagate ho hl s.conn ic zc ⟨s.sub hx.1,hx.2⟩ bx
  intro x hx
  exact (open_point ho s.atlas hx).1 _ (by omega) c ⟨ic,zero_border zc⟩

lemma Layer.preserve (s : Layer X p) (h : DenseNull X p c)
    (ia : ChainIn s.B a) (za : IsCycle a) (e : Fills X (c-a)) : DenseNull s.B p a := by
  intro Y hs hy hi hm Z hz hn
  have hn' : ¬Y ⊆ Z ∪ s.Y := fun r =>
    (irr_in_union hy hi hz s.hy r).elim hn (s.escape hy hm hi hs)
  obtain ⟨x,hx,hc⟩ := h _ (hs.trans s.strict.1) hy hi hm _ (union_alg hz s.hy) hn'
  have hxa : x ∈ s.B \ s.Y := ⟨hs hx.1,fun t => hx.2 (Or.inr t)⟩
  exact ⟨x,⟨hx.1,fun t => hx.2 (Or.inl t)⟩,
    bounds_restrict s.hy s.cover s.strict.1 ia za hxa (Bounds.of_fills e.symm |>.of_diff hc)⟩

theorem detect_dense_null (h : SmallSupport n p X) (ic : ChainIn X c) (zc : IsCycle c)
    (hn : DenseNull X p c) : Fills X c := by
  let P := fun Y : Set (HSpace n) => SmallSupport n p Y → ∀ c : Chain (2*p) (HSpace n),
    ChainIn Y c → IsCycle c → DenseNull Y p c → Fills Y c
  refine proj_induction P ?_ X h.1 h c ic zc hn
  intro Y hy ih hs b ib zb hb
  by_cases ne : Y.Nonempty
  · obtain ⟨s⟩ := layer_exists hs ne
    obtain ⟨a,ia,za,e⟩ := s.reduce hy ib zb hb
    obtain ⟨w,iw,ew⟩ := ih _ s.strict s.hb (small_mono hs s.hb s.strict.1)
      a ia za (s.preserve hb ia za e)
    exact e.of_diff ⟨w,enlarge iw s.strict.1,ew⟩
  have he := not_nonempty_iff_eq_empty.mp ne
  rw [he] at ib ⊢
  exact vanish_empty _ _ _ ib zb

theorem detect_components (h : SmallSupport n p X) (ic : ChainIn X c) (zc : IsCycle c)
    (hz : ∀ Y ⊆ X, ProjAlg n Y → irr Y → Minimal Y p →
      ∃ x ∈ Y, Bounds X (X \ {x}) c) : Fills X c :=
  detect_dense_null h ic zc (dense_null hz)

theorem detect_fiber {L : RowsAt n p} {v : Vec p} (hx : ProjAlg n X) (ha : Avoids X L)
    (hv : v ≠ 0) (ic : ChainIn X c) (zc : IsCycle c)
    (hz : ∀ z ∈ reps X, linearProj L z = v → Bounds X (X \ {projPt z}) c) : Fills X c := by
  refine detect_components (small_iff.mpr ⟨hx,L,ha⟩) ic zc ?_
  intro Y hs hy hi hm
  have hay : Avoids Y L := fun z h => ha z ⟨h.1,hs h.2⟩
  obtain ⟨z,hw,he⟩ := minimal_hits hay hy (reps_ne hi) hm v hv
  exact ⟨projPt z,hw.2,hz z ⟨hw.1,hs hw.2⟩ he⟩

end Incidence
end

-- Decompose

noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set TeamLoci Module
open Route04 Route04.PD Route04.MV Route04.Weighted
open scoped Classical Topology
variable {n p : ℕ} {X Y : Set (HSpace n)} {c : Chain (2*p) (HSpace n)}
  {L : Dual ℚ (Chain (2*p) (HSpace n))}

lemma Layer.generator (s : Layer X p) (e : s.d = p) :
    ∃ x ∈ X \ s.B, ∃ b : Chain (2*p) (HSpace n),
      ChainIn s.Y b ∧ IsCycle b ∧ ¬Bounds X (X \ {x}) b := by
  have hm : Minimal s.Y p := Eq.mp (congrArg (Minimal s.Y) e) s.minimal
  have hs : SmallSupport n p s.Y :=
    Eq.mp (congrArg (fun r => SmallSupport n r s.Y) e) s.small
  obtain ⟨D,hD,hd,hsm,_,ha⟩ := projective_charts s.hy s.irrY hm hs
  have hne : ¬s.Y ⊆ s.B := fun h' => s.strict.2 (s.cover.trans (union_subset h' Subset.rfl))
  have hn : ¬s.Y ⊆ D ∪ s.B := fun h =>
    (irr_in_union s.hy s.irrY hd s.hb h).elim hD.2 hne
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hn
  let : TietzeExtension.{0,0} ℂ := TietzeExtension.of_homeo Complex.equivRealProdCLM.toHomeomorph
  have hr := ha.regular (Tube.compact s.hy).isClosed (Opened.diff (Tube.compact hd).isClosed _)
  have hf : Module.finrank ℝ (HChartSpace p) = 2*p := by
    simp [HChartSpace,Module.finrank_pi_fintype,Complex.finrank_real_complex,mul_comm]
  have hxd : x ∈ s.Y \ D := ⟨hx,fun r => hx' (.inl r)⟩
  have hxb : x ∈ s.Y \ s.B := ⟨hx,fun r => hx' (.inr r)⟩
  obtain ⟨b,ib,zb,hb⟩ := hr.absolute hf s.hy hd hD.1 (fun _ h => smaller_vanish hsm h.le)
    isCompact_singleton (singleton_subset_iff.mpr hxd)
  refine ⟨x,⟨s.sub hx,hxb.2⟩,b,ib,zb,?_⟩
  intro h
  exact hb x (mem_singleton _) (bounds_restrict s.hb
    (s.cover.trans (union_comm _ _).subset) s.sub ib zb hxb h)

lemma Layer.subtract (s : Layer X p) (hx : ProjAlg n X)
    (ic : ChainIn X c) (zc : IsCycle c) :
    ∃ b : Chain (2*p) (HSpace n), ChainIn s.Y b ∧ IsCycle b ∧ (b = 0 ∨ Minimal s.Y p) ∧
      ∃ a, ChainIn s.B a ∧ IsCycle a ∧ Fills X (c-b-a) := by
  have ho := Opened.diff (Tube.compact s.hb).isClosed X
  rcases s.le.eq_or_lt with e|lt
  · obtain ⟨x,hx',b,ib,zb,nb⟩ := s.generator e
    have ha : Local (2*p) (X \ s.B) := Eq.mp (congrArg (fun r => Local (2*r) (X \ s.B)) e) s.atlas
    have hb := enlarge ib s.sub
    obtain ⟨r,hr⟩ := Core.any (open_point ho ha hx').2
      ⟨hb,zero_border zb⟩ nb ⟨ic,zero_border zc⟩
    have iz := Rel.iff_empty.mp ((Rel.iff_empty.mpr ⟨ic,zc⟩).sub
      ((Rel.iff_empty.mpr ⟨hb,zb⟩).scale r))
    exact ⟨r • b,PD.scale _ ib,(Rel.iff_empty.mp ((Rel.iff_empty.mpr ⟨ib,zb⟩).scale r)).2,
      Or.inr (Eq.mp (congrArg (Minimal s.Y) e) s.minimal),
      reduce_to_exceptional hx s.hb s.strict.1 ha le_rfl iz.1 iz.2
        (propagate ho ha s.conn iz.1 iz.2 hx' hr)⟩
  have hzero := Rel.iff_empty.mp (show Rel s.Y ∅ (0 : Chain (2*p) (HSpace n))
    from ⟨nil _ _,supported (nil _ _)⟩)
  refine ⟨0,hzero.1,hzero.2,.inl rfl,?_⟩
  rw [sub_zero]
  exact reduce_to_exceptional hx s.hb s.strict.1 s.atlas (Nat.mul_le_mul_left 2 s.le)
    ic zc fun x hx' => (open_point ho s.atlas hx').1 _ (by omega) c ⟨ic,zero_border zc⟩

def componentCycles (X : Set (HSpace n)) (p : ℕ) : Set (Chain (2*p) (HSpace n)) :=
  {a | ∃ Y ⊆ X, ProjAlg n Y ∧ irr Y ∧ Minimal Y p ∧ ChainIn Y a ∧ IsCycle a}

theorem component_decomposition (h : SmallSupport n p X) (ic : ChainIn X c) (zc : IsCycle c) :
    ∃ b ∈ Submodule.span ℚ (componentCycles X p), Fills X (c-b) := by
  let S := Submodule.span ℚ (componentCycles X p)
  let P := fun Y : Set (HSpace n) => Y ⊆ X → ∀ a : Chain (2*p) (HSpace n),
    ChainIn Y a → IsCycle a → ∃ b ∈ S, Fills X (a-b)
  refine proj_induction P ?_ X h.1 Subset.rfl c ic zc
  intro Y hy ih hs a ia za
  by_cases hn : Y.Nonempty
  · obtain ⟨s⟩ := layer_exists (small_mono h hy hs) hn
    obtain ⟨b,ib,zb,hb,t,it,zt,w,iw,ew⟩ := s.subtract hy ia za
    have hm : b ∈ S := hb.elim (fun e => e.symm ▸ S.zero_mem) fun r =>
      Submodule.subset_span ⟨_,s.sub.trans hs,s.hy,s.irrY,r,ib,zb⟩
    obtain ⟨d,hd,u,iu,eu⟩ := ih _ s.strict s.hb (s.strict.1.trans hs) t it zt
    exact ⟨b+d,S.add_mem hm hd,w+u,plus (enlarge iw hs) iu,
      by rw [map_add,ew,eu]; abel⟩
  rw [not_nonempty_iff_eq_empty.mp hn] at ia
  exact ⟨0,S.zero_mem,by rw [inside_empty.mp ia,sub_zero]; exact Fills.zero _ _⟩

theorem components_vanish (h : SmallSupport n p X) (hl : Cocy X L)
    (hy : ∀ Y ⊆ X, ProjAlg n Y → irr Y → Minimal Y p →
      ∀ c, ChainIn Y c → IsCycle c → L c = 0)
    (ic : ChainIn X c) (zc : IsCycle c) : L c = 0 := by
  obtain ⟨b,hb,w,iw,ew⟩ := component_decomposition h ic zc
  have he : Submodule.span ℚ (componentCycles X p) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro a ⟨Y,hs,halg,hi,hm,ia,za⟩
    exact hy Y hs halg hi hm a ia za
  have e := hl w iw
  rwa [ew,map_sub,show L b = 0 from he hb,sub_zero] at e
end Incidence
end

-- ProjectiveTop

noncomputable section
namespace Incidence
open Set Metric Module OMA.S_wp_hodge_conjecture Route04 Route04.PD Route04.MV Route04.Prism
open Route04.Weighted Route04.Flags Route04.Full
open scoped Classical BigOperators Topology
variable {n : ℕ}

def infinitySet (n : ℕ) := {x ∈ ambient n | x (0,0) = 0}

lemma infinity_alg (n : ℕ) : ProjAlg n (infinitySet n) := by
  refine ⟨{MvPolynomial.X 0},?_,?_⟩
  · intro f hf
    rw [mem_singleton_iff] at hf
    exact ⟨1,hf.symm ▸ MvPolynomial.isHomogeneous_X ℂ (0 : Fin (n+1))⟩
  intro x
  simp only [infinitySet,mem_ofPred_eq,mem_singleton_iff,forall_eq,MvPolynomial.eval_X]
  constructor
  · rintro ⟨⟨z,hz,rfl⟩,h⟩
    exact ⟨z,hz,rfl,(diag_zero hz 0).mp h⟩
  rintro ⟨z,hz,rfl,h⟩
  exact ⟨⟨z,hz,rfl⟩,(diag_zero hz 0).mpr h⟩

lemma infinity_sub (n : ℕ) : infinitySet n ⊆ ambient n := fun _ h => h.1

lemma infinity_open (n : ℕ) :
    ambient n \ infinitySet n = ambient n ∩ patch 0 := by
  ext x
  change (x ∈ ambient n ∧ ¬(x ∈ ambient n ∧ x (0,0) = 0)) ↔
    (x ∈ ambient n ∧ x (0,0) ≠ 0)
  tauto

def dropHead (n : ℕ) : C(HSpace (n+1),HSpace n) :=
  ⟨fun x i => x (i.1.succ,i.2.succ),continuous_pi fun _ => continuous_apply _⟩

def addHead (n : ℕ) : C(HSpace n,HSpace (n+1)) :=
  ⟨fun x i => Fin.cases (0:ℂ) (fun j => Fin.cases (0:ℂ) (fun k => x (j,k)) i.2) i.1,
    by
      apply continuous_pi
      rintro ⟨j,k⟩
      refine Fin.cases ?_ (fun a => ?_) j
      · simp; exact continuous_const
      refine Fin.cases ?_ (fun b => ?_) k
      · simp; exact continuous_const
      simp; exact continuous_apply _⟩

lemma head_zero {z : Fin (n+1+1) → ℂ} (hz : z 0 = 0) :
    addHead n (projPt (Fin.tail z)) = projPt z := by
  funext i
  rcases i with ⟨j,k⟩
  refine Fin.cases ?_ (fun a => ?_) j
  · simp [addHead,projPt,hz]
  refine Fin.cases ?_ (fun b => ?_) k
  · simp [addHead,projPt,hz]
  simp [addHead,projPt,Fin.tail,Fin.sum_univ_succ,hz]

lemma drop_add (x : HSpace n) : dropHead n (addHead n x) = x := by
  funext i
  simp [dropHead,addHead]

lemma lower_map : MapsTo (dropHead n) (infinitySet (n+1)) (ambient n) ∧
    ∀ x ∈ infinitySet (n+1), addHead n (dropHead n x) = x := by
  suffices h : ∀ x ∈ infinitySet (n+1), ∃ y ∈ ambient n, addHead n y = x by
    constructor
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := h x hx
      rwa [drop_add]
    intro x hx
    obtain ⟨y,hy,rfl⟩ := h x hx
    rw [drop_add]
  rintro _ ⟨⟨z,hz,rfl⟩,h⟩
  have h0 := (diag_zero hz _).mp h
  refine ⟨projPt (Fin.tail z),⟨Fin.tail z,?_,rfl⟩,head_zero h0⟩
  intro he
  apply hz
  funext i
  exact Fin.cases h0 (fun j => congrFun he j) i

lemma upper_map : MapsTo (addHead n) (ambient n) (infinitySet (n+1)) := by
  rintro _ ⟨z,hz,rfl⟩
  let w : Fin (n+1+1) → ℂ := Fin.cons 0 z
  have hw : w 0 = 0 := by simp [w]
  have ht : Fin.tail w = z := by funext i; simp [Fin.tail,w]
  have hn : w ≠ 0 := by
    intro he
    apply hz
    rw [← ht,he]
    rfl
  rw [← ht,head_zero hw]
  exact ⟨⟨w,hn,rfl⟩,(diag_zero hn _).mpr hw⟩

lemma inf_vanish (n j : ℕ) (e : 2*n = j+1) : AbsVan (infinitySet n) j := by
  cases n with
  | zero => omega
  | succ n =>
    intro c hc hz
    obtain ⟨b,hb,he⟩ := (PD.projective (smooth_ambient n)).above
      (Tube.compact (alg_ambient n)) (show 2*n < j by omega)
      (act_in lower_map.1 hc) (act_cycle _ hz)
    refine ⟨act _ (addHead n) b,act_in upper_map hb,?_⟩
    rw [act_boundary,he,act_back _ _ lower_map.2 hc]

lemma affine_atlas (n : ℕ) :
    ProjectionAtlas (ambient n \ infinitySet n) (HChartSpace n) := by
  rw [infinity_open]
  refine ⟨coord 0,?_⟩
  intro x hx
  refine ⟨univ,univ,fun y => projPt (lift 0 y),isOpen_univ,mem_univ _,isOpen_univ,?_,?_,?_,?_⟩
  · exact fun y hy => (Segre.hol_differentiable (hol 0) hy).continuousAt.continuousWithinAt
  · exact fun y hy => (coord_diff hy.1.2).continuousAt.continuousWithinAt
  · rw [inter_univ,chart_image]
  exact fun y _ => coord_left _ _

theorem fundamental_exists (n : ℕ) : ∃ a : Chain (2*n) (HSpace n), Fundamental n a := by
  let : TietzeExtension.{0,0} ℂ := TietzeExtension.of_homeo Complex.equivRealProdCLM.toHomeomorph
  have reg := (affine_atlas n).regular (Tube.compact (alg_ambient n)).isClosed
    (Opened.diff (Tube.compact (infinity_alg n)).isClosed _)
  let x : HSpace n := projPt (1 : Moving.Vec n)
  have hx : x ∈ ambient n \ infinitySet n :=
    ⟨contains n,fun h => one_ne_zero ((diag_zero (z := (1 : Moving.Vec n)) one_ne_zero 0).mp h.2)⟩
  have dim : Module.finrank ℝ (HChartSpace n) = 2*n := by
    simp [HChartSpace,Module.finrank_pi_fintype,Nat.mul_comm]
  obtain ⟨a,ha,za,h⟩ := reg.absolute dim (alg_ambient n) (infinity_alg n)
    (infinity_sub n) (inf_vanish n) isCompact_singleton (singleton_subset_iff.mpr hx)
  exact ⟨a,ha,za,fun b => h _ (mem_singleton x) (Bounds.of_fills b)⟩

theorem top_reading (n : ℕ) :
    ∃ q : Dual ℚ (Chain (2*n) (HSpace n)), Cocy (ambient n) q ∧
      (¬∀ c, ChainIn (ambient n) c → IsCycle c → q c = 0) ∧
      ∀ b ∈ ambient n, ∃ r : Dual ℚ (Chain (2*n) (HSpace n)),
        Cocy (ambient n) r ∧ Away (ambient n \ {b}) r ∧
        (∃ a, ChainIn (ambient n) a ∧ IsCycle a ∧ r a = 1) ∧
        ∀ c, ChainIn (ambient n) c → IsCycle c → q c = r c := by
  obtain ⟨a,ha⟩ := fundamental_exists n
  obtain ⟨q,hq,_,hq1⟩ := localized ha (contains n)
  refine ⟨q,hq,fun h => one_ne_zero (hq1.symm.trans (h a ha.1 ha.2.1)),?_⟩
  intro b hb
  obtain ⟨r,hr,ho,hr1⟩ := localized ha hb
  exact ⟨r,hr,ho,⟨a,ha.1,ha.2.1,hr1⟩,common_reading ha hq hr (hq1.trans hr1.symm)⟩

end Incidence
end

-- CapProof

-- Adapted from @drdedge under Apache-2.0.
-- proofs/wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H2.R1.H2.R1.H1.R1.H3.lean
/-
# Changing the top cochain on the incidence correspondence

Test the difference against an arbitrary functional killing boundaries.
Using the rear faces to evaluate that functional leaves a cycle of front
faces on the dual projective space, on which both cochains agree.
No extension of the test to an ambient differential form is needed.

The atom expansion, face splitting and signs below adapt @William7743's
Alexander–Whitney calculation with the order of evaluation reversed.
Source https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-hodge-conjecture.R1.H3.R1.H1.R2.lean
Original Hodge statement by @Hennyrick.
-/

noncomputable section
namespace Incidence.Cap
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

lemma change_reading (hg : MapsTo g I P) (hf : MapsTo f I X)
    (d : t+p=j) (q r : Dual ℚ (Chain p G))
    (agree : ∀ c, ChainIn P c → IsCycle c → q c = r c)
    {w : Chain j E} (hw : ChainIn I w) (zw : IsCycle w) :
    ∃ v, ChainIn X v ∧ boundary t v = response g f d q w - response g f d r w := by
  let B : Submodule ℚ (Chain t F) :=
    { carrier := {c | ∃ v, ChainIn X v ∧ boundary t v = c}
      zero_mem' := ⟨0,OMA.R_wp_hodge_conjecture_R3.zero_in _ _,map_zero _⟩
      add_mem' := by
        rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
        exact ⟨a+b,OMA.R_wp_hodge_conjecture_R3.sum_in ha hb (Subset.refl _) (Subset.refl _),
          map_add _ _ _⟩
      smul_mem' := by
        rintro k _ ⟨a,ha,rfl⟩
        exact ⟨k • a,OMA.R_wp_hodge_conjecture_R3.scale_in ha k,map_smul _ _ _⟩ }
  change response g f d q w - response g f d r w ∈ B
  by_contra no
  obtain ⟨L,hn,hL⟩ := Submodule.exists_le_ker_of_notMem no
  have kill : ∀ v, ChainIn X v → L (boundary t v) = 0 :=
    fun v hv => hL (show boundary t v ∈ B from ⟨v,hv,rfl⟩)
  apply hn
  rw [map_sub,read,read,sub_eq_zero]
  exact agree _ (trace_in hg d L hw) (trace_cycle hf d L kill hw zw)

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

lemma response_zero (hg : MapsTo g I P) (d : t+p=j) (q : Dual ℚ (Chain p G))
    (hq : ∀ c, ChainIn P c → q c = 0)
    {w : Chain j E} (hw : ChainIn I w) :
    response g f d q w = 0 := by
  refine on_eq _ (0 : Chain j E →ₗ[ℚ] Chain t F) w ?_
  intro s hs
  rw [response_atom, hq, zero_smul,LinearMap.zero_apply]
  exact single_in _ (fun x => hg (hw s hs _))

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

end Incidence.Cap
end

noncomputable section
namespace Incidence.Cap
open OMA.S_wp_hodge_conjecture Module Set
open Route04.Prism Route04.Weighted Route04.MV Route04.PD
open VerifiedStokes.W863RegisteredSubdivision VerifiedStokes.W863SingularHomology
open scoped Classical BigOperators Topology
variable {E F B T G : Type} [TopologicalSpace E] [TopologicalSpace F]
    [TopologicalSpace B] [TopologicalSpace T] [TopologicalSpace G]
    {j t p : ℕ} {X U V : Set E} {Y D : Set F} {c a b : Chain j E}

def Split (U V : Set E) {j : ℕ} (c : Chain j E) : Prop :=
  ∃ a b, ChainIn U a ∧ ChainIn V b ∧ c = a + b

def SplitEdge (U V : Set E) {j : ℕ} (c : Chain j E) : Prop :=
  match j, c with
  | 0, _ => True
  | j+1, a => Split U V (boundary j a)

lemma Split.inside (h : Split U V c) : ChainIn (U ∪ V) c := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  exact plus (enlarge ha subset_union_left) (enlarge hb subset_union_right)

lemma Split.left (h : ChainIn U c) : Split U V c :=
  ⟨_,_,h,nil _ _,(add_zero _).symm⟩

lemma Split.sub (ha : Split U V a) (hb : Split U V b) : Split U V (a-b) := by
  obtain ⟨a,b,ha,hb',rfl⟩ := ha
  obtain ⟨c,d,hc,hd,rfl⟩ := hb
  exact ⟨_,_,minus ha hc,minus hb' hd,by abel⟩

lemma Split.add (ha : Split U V a) (hb : Split U V b) : Split U V (a+b) := by
  obtain ⟨a,b,ha,hb',rfl⟩ := ha
  obtain ⟨c,d,hc,hd,rfl⟩ := hb
  exact ⟨_,_,plus ha hc,plus hb' hd,by abel⟩

lemma Split.act (h : Split U V c) {f : C(E,F)}
    (hu : MapsTo f U Y) (hv : MapsTo f V D) : Split Y D (Route04.Prism.act j f c) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  exact ⟨_,_,act_in hu ha,act_in hv hb,map_add _ _ _⟩

lemma SplitEdge.act (h : SplitEdge U V c) {f : C(E,F)}
    (hu : MapsTo f U Y) (hv : MapsTo f V D) : SplitEdge Y D (Route04.Prism.act j f c) := by
  cases j with
  | zero => trivial
  | succ j =>
    change Split Y D (boundary j _)
    rw [act_boundary]
    exact Split.act h hu hv

lemma SplitEdge.border (h : SplitEdge U V c) : Border (U ∪ V) c := by
  cases j with
  | zero => trivial
  | succ j => exact Split.inside h

lemma SplitEdge.minus_edge (h : SplitEdge U V c) (d : Chain (j+1) E) :
    SplitEdge U V (c - boundary j d) := by
  cases j with
  | zero => trivial
  | succ j =>
    change Split U V (boundary j _)
    rw [map_sub,boundary_boundary,sub_zero]
    exact h

lemma SplitEdge.small (h : SplitEdge U V c) (hu : Opened X U) (hv : Opened X V)
    (hc : ChainIn (U ∪ V) c) :
    ∃ d, ChainIn X d ∧ Split U V (c - boundary j d) := by
  obtain ⟨l,a,b,ha,hb,e⟩ := cut hu hv hc
  refine ⟨track l j c,track_in l (enlarge hc (union_subset hu.sub hv.sub)),?_⟩
  have he : Split U V (((subdivision j)^[l]) c) := ⟨_,_,ha,hb,e⟩
  cases j with
  | zero =>
    have h0 : boundary 0 (track l 0 c) = c - ((subdivision 0)^[l]) c := by
      clear e he
      induction l with
      | zero => simp [track]
      | succ l ih =>
        rw [track_next,map_add,ih,boundary_correction_zero,Function.iterate_succ_apply']
        abel
    rw [h0,sub_sub_cancel]
    exact he
  | succ j =>
    rw [track_boundary,show c-(c-((subdivision (j+1))^[l]) c-track l j (boundary j c)) =
      ((subdivision (j+1))^[l]) c+track l j (boundary j c) from by abel]
    apply he.add
    obtain ⟨a,b,ha,hb,e⟩ := (show Split U V (boundary j c) from h)
    exact ⟨_,_,track_in l ha,track_in l hb,by rw [e,map_add]⟩

lemma SplitEdge.fill (h : SplitEdge U V c) (hu : Opened X U) (hv : Opened X V)
    (hb : Bounds X (U ∪ V) c) :
    ∃ d, ChainIn X d ∧ Split U V (c - boundary j d) := by
  obtain ⟨d,hd,hr⟩ := hb
  obtain ⟨e,he,hs⟩ := (h.minus_edge d).small hu hv hr
  exact ⟨_,plus hd he,by rw [map_add,← sub_sub]; exact hs⟩

variable {g : C(E,B)} {f : C(E,F)} {P : Set B} {q : Dual ℚ (Chain p B)}

lemma Split.response_in (h : Split U V c) (hg : MapsTo g U P) (hf : MapsTo f V Y)
    (d : t+p=j) (hq : ∀ c, ChainIn P c → q c = 0) : ChainIn Y (response g f d q c) := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  rw [map_add,response_zero hg d q hq ha,zero_add]
  exact Incidence.Cap.response_in hf d q hb

lemma SplitEdge.response_bounds (h : SplitEdge U V c) (hu : Opened X U) (hv : Opened X V)
    (hb : Bounds X (U ∪ V) c) (hg : MapsTo g X P) (hp : Even p)
    (hq : ∀ c, ChainIn P c → q (boundary p c) = 0)
    {O : Set B} (ho : MapsTo g U O) (hn : ∀ c, ChainIn O c → q c = 0)
    (hf : MapsTo f X Y) (hd : MapsTo f V D) (d : t+p=j) :
    Bounds Y D (response g f d q c) := by
  obtain ⟨e,he,hs⟩ := h.fill hu hv hb
  refine ⟨_,response_in (g := g) hf (show t+1+p=j+1 by omega) q he,?_⟩
  rw [response_boundary hg d q hq hp he,← map_sub]
  exact hs.response_in ho hd d hn

lemma response_act (d : t+p=j) (q : Dual ℚ (Chain p B))
    (a : C(E,T)) (r : C(T,B)) (s : C(T,G)) (h : C(F,G))
    (hr : ∀ x ∈ X, r (a x) = g x) (hs : ∀ x ∈ X, s (a x) = h (f x))
    (hc : ChainIn X c) :
    response r s d q (act j a c) = act t h (response g f d q c) := by
  refine act_eq ((response r s d q).comp (act j a)) ((act t h).comp (response g f d q)) ?_ hc
  intro v hv
  have h₁ : fr r p t d (a.comp v) = fr g p t d v := by
    apply ContinuousMap.ext
    intro x
    exact hr _ (hv _)
  have h₂ : bk s p t d (a.comp v) = h.comp (bk f p t d v) := by
    apply ContinuousMap.ext
    intro x
    exact hs _ (hv _)
  rw [LinearMap.comp_apply,LinearMap.comp_apply,act_point]
  unfold point
  rw [response_atom,response_atom,h₁,h₂,map_smul]
  exact congrArg (fun x => q (Finsupp.single (fr g p t d v) 1) • x) (act_point h _).symm

end Incidence.Cap
end

noncomputable section
namespace Incidence.Cap
open OMA.S_wp_hodge_conjecture Module Set
open Route04.Prism Route04.Weighted Route04.MV Route04.PD
open scoped Classical BigOperators Topology

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F] {t p j : ℕ}
  {P : Set E} {b : E} {q : Dual ℚ (Chain p E)}

abbrev base (E F : Type) [TopologicalSpace E] [TopologicalSpace F] : C(E × F,E) :=
  ⟨Prod.fst,continuous_fst⟩

abbrev fiber (E F : Type) [TopologicalSpace E] [TopologicalSpace F] : C(E × F,F) :=
  ⟨Prod.snd,continuous_snd⟩

def box (P : Set E) (F : Type) := P ×ˢ (univ : Set F)

def side (P : Set E) (b : E) (U : Set F) := box (P \ {b}) F ∪ (P ×ˢ U)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma base_open (P : Set E) (b : E) (F : Type) [TopologicalSpace F] :
    Opened (box P F) (box (P \ {b}) F) := by
  refine ⟨Prod.fst ⁻¹' ({b} : Set E)ᶜ,isClosed_singleton.isOpen_compl.preimage continuous_fst,?_⟩
  ext w
  simp [box]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma fiber_open (P : Set E) (U : Set F) (h : IsOpen U) :
    Opened (box P F) (P ×ˢ U) := by
  refine ⟨Prod.snd ⁻¹' U,h.preimage continuous_snd,?_⟩
  ext w
  simp [box]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
lemma open_half' (r : ℝ) : IsOpen (half (E:=F) r) :=
  (isOpen_lt continuous_const (continuous_const.mul continuous_fst)).union
    (isOpen_ne_fun continuous_snd continuous_const)

-- The ray computation follows Route04.PD.vanish_half from @drdedge.
lemma half_ray (r : ℝ) (hr : r ≠ 0) (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1)
    (x : ℝ × F) (hx : x ∈ half r) : (1-a) • x + a • (r,(0:F)) ∈ half r := by
  rcases ha.2.eq_or_lt with ha'|lt
  · subst a
    rw [sub_self,zero_smul,one_smul,zero_add]
    exact Or.inl (mul_self_pos.mpr hr)
  rcases hx with e|e
  · left
    change 0 < r*((1-a)*x.1+a*r)
    rw [show r*((1-a)*x.1+a*r)=(1-a)*(r*x.1)+a*(r*r) by ring]
    exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr lt) e) (mul_nonneg ha.1 (mul_self_nonneg r))
  · right
    change (1-a) • x.2 + a • (0:F) ≠ 0
    rw [smul_zero,add_zero]
    exact smul_ne_zero (sub_pos.mpr lt).ne' e

lemma side_vanish (P : Set E) (b : E) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : ℝ) (hr : r ≠ 0) (j : ℕ) :
    Vanishes j (box P (ℝ × F)) (side P b (half r)) := by
  intro c hc
  let move : C(E × ℝ × F,E × ℝ × F) :=
    ⟨fun x => (x.1,r,0),continuous_fst.prodMk continuous_const⟩
  have hfst (a : ℝ) (x : E × ℝ × F) : ((1-a) • x + a • move x).1 = x.1 := by
    change (1-a) • x.1 + a • x.1 = x.1
    rw [← add_smul,sub_add_cancel,one_smul]
  have hs : side P b (half (E:=F) r) ⊆ box P (ℝ × F) :=
    union_subset (base_open P b _).sub (fiber_open P _ (open_half' r)).sub
  apply (straight move hs hc (fun a _ x hx => ⟨(hfst a x).symm ▸ hx.1,mem_univ _⟩) ?_).of_diff
  · apply Bounds.of_chain
    refine act_in (f := move) ?_ hc.inside
    intro x hx
    exact Or.inr ⟨hx.1,Or.inl (mul_self_pos.mpr hr)⟩
  intro a ha x hx
  rcases hx with hx|hx
  · left
    exact ⟨(hfst a x).symm ▸ hx.1,mem_univ _⟩
  right
  exact ⟨(hfst a x).symm ▸ hx.1,half_ray r hr a ha x.2 hx.2⟩

lemma fill_side (P : Set E) (b : E) (r : ℝ) (hr : r ≠ 0)
    {a : Chain j (E × ℝ × F)} (ha : ChainIn (box P (ℝ × F)) a)
    (hs : SplitEdge (box (P \ {b}) _) (P ×ˢ half r) a) :
    ∃ u, ChainIn (box P (ℝ × F)) u ∧
      Split (box (P \ {b}) _) (P ×ˢ half r) (a - boundary j u) :=
  hs.fill (base_open P b _) (fiber_open P _ (open_half' r))
    (side_vanish P b F r hr j a ⟨ha,hs.border⟩)

end Incidence.Cap
end

noncomputable section
namespace Incidence.Cap
open OMA.S_wp_hodge_conjecture Module Set
open Route04.Prism Route04.Weighted Route04.MV Route04.PD
open scoped Classical BigOperators Topology

variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G] {t p j : ℕ}
  {P : Set E} {b : E} {q : Dual ℚ (Chain p E)}

def SliceWitness (P : Set E) (b : E) (q : Dual ℚ (Chain p E)) (U : Set F) (d : t+p=j) :=
  ∃ c : Chain j (E × F), ChainIn (box P F) c ∧
    SplitEdge (box (P \ {b}) F) (P ×ˢ U) c ∧
    ¬ Bounds univ U (response (base E F) (fiber E F) d q c)

lemma SliceWitness.push {U : Set F} {D : Set G} {d : t+p=j}
    (h : SliceWitness P b q U d) (f : C(F,G)) (r : C(G,F))
    (hf : MapsTo f U D) (hr : MapsTo r D U) (he : ∀ z, r (f z) = z) :
    SliceWitness P b q D d := by
  obtain ⟨c,hc,hs,hn⟩ := h
  let φ : C(E × F,E × G) := ⟨fun x => (x.1,f x.2),
    continuous_fst.prodMk (f.continuous.comp continuous_snd)⟩
  have hφ : MapsTo φ (box P F) (box P G) := fun _ h => ⟨h.1,mem_univ _⟩
  refine ⟨_,act_in hφ hc,hs.act (fun _ h => ⟨h.1,mem_univ _⟩)
    (fun _ h => ⟨h.1,hf h.2⟩),?_⟩
  rw [response_act (g := base E F) (f := fiber E F) d q φ _ _ f
    (fun _ _ => rfl) (fun _ _ => rfl) hc]
  intro hb
  have hz := hb.act (fun _ _ => mem_univ _) hr
  rw [act_back f r (fun x _ => he x) (every _)] at hz
  exact hn hz

lemma mass_response (d : 0+p=p) (q : Dual ℚ (Chain p E)) (F : Type)
    [NormedAddCommGroup F] (c : Chain p E) :
    let a : C(E,E × F) := ⟨fun x => (x,0),continuous_id.prodMk continuous_const⟩
    Route04.PD.mass 0 (response (base E F) (fiber E F) d q (act p a c)) = q c := by
  intro a
  refine act_eq ((Route04.PD.mass 0).comp ((response (base E F) (fiber E F) d q).comp
    (act p a))) q ?_ (every c)
  intro s _
  have he : fr (base E F) p 0 d (a.comp s) = s := by
    apply ContinuousMap.ext
    intro x
    change s (_root_.stdSimplex.map id x) = s x
    rw [_root_.stdSimplex.map_id_apply]
  rw [LinearMap.comp_apply,LinearMap.comp_apply,act_point]
  unfold point
  rw [response_atom,map_smul,he]
  simp [Route04.PD.mass]

lemma SliceWitness.zero [Subsingleton F] (d : 0+p=p)
    {c : Chain p E} (hc : Rel P (P \ {b}) c) (hq : q c ≠ 0) :
    SliceWitness P b q (punct (0:F)) d := by
  let a : C(E,E × F) := ⟨fun x => (x,0),continuous_id.prodMk continuous_const⟩
  have h : MapsTo a P (box P F) := fun _ h => ⟨h,mem_univ _⟩
  refine ⟨_,act_in h hc.inside,?_,?_⟩
  · cases p with
    | zero => trivial
    | succ p =>
      change Split _ _ (boundary p _)
      rw [act_boundary]
      exact Split.left (act_in (show MapsTo a (P \ {b}) (box (P \ {b}) F) from
        fun _ h => ⟨h,mem_univ _⟩) hc.edge)
  rintro ⟨u,_,hu⟩
  have he : punct (0:F) = ∅ := eq_empty_of_forall_notMem fun x hx =>
    hx (Subsingleton.elim x 0)
  rw [he] at hu
  have eq := sub_eq_zero.mp (inside_empty.mp hu)
  apply hq
  rw [← mass_response d q F c]
  exact (congrArg (Route04.PD.mass 0) eq).trans (mass_zero_edge u)

lemma Split.extend {U V D : Set F} {a : Chain j F} (h : Split U V a)
    (he : V ⊆ D) : Split U D a := by
  obtain ⟨s,t,hs,ht,rfl⟩ := h
  exact ⟨_,_,hs,enlarge ht he,rfl⟩

lemma SplitEdge.extend {U V D : Set F} {a : Chain j F} (h : SplitEdge U V a)
    (he : V ⊆ D) : SplitEdge U D a := by
  cases j with
  | zero => trivial
  | succ j => exact Split.extend h he

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma SliceWitness.step {d : t+p=j}
    (h : SliceWitness P b q (punct (0:F)) d)
    (hq : ∀ c, ChainIn P c → q (boundary p c) = 0)
    (hn : ∀ c, ChainIn (P \ {b}) c → q c = 0) (hp : Even p) :
    SliceWitness P b q (punct (0:ℝ × F)) (show t+1+p=j+1 by omega) := by
  let i : C(F,ℝ × F) := ⟨fun x => (0,x),continuous_const.prodMk continuous_id⟩
  let r : C(ℝ × F,F) := ⟨Prod.snd,continuous_snd⟩
  have hi : MapsTo i (punct (0:F)) (half 1 ∩ half (-1)) :=
    fun _ hx => ⟨Or.inr hx,Or.inr hx⟩
  have hr : MapsTo r (half 1 ∩ half (-1)) (punct (0:F)) := by
    rw [waist]
    exact fun _ h => h
  obtain ⟨a,ha,hs,ha'⟩ := h.push i r hi hr (fun _ => rfl)
  obtain ⟨u,hu,hu'⟩ := fill_side P b 1 one_ne_zero ha
    (hs.extend (prod_mono Subset.rfl inter_subset_left))
  obtain ⟨v,hv,hv'⟩ := fill_side P b (-1) (neg_ne_zero.mpr one_ne_zero) ha
    (hs.extend (prod_mono Subset.rfl inter_subset_right))
  rw [← halves]
  refine ⟨_,minus hu hv,?_,?_⟩
  · change Split _ _ (boundary j (u-v))
    rw [map_sub,show boundary j u-boundary j v =
      (a-boundary j v)-(a-boundary j u) by abel]
    exact (hv'.extend (prod_mono Subset.rfl subset_union_right)).sub
      (hu'.extend (prod_mono Subset.rfl subset_union_left))
  have hbase : MapsTo (base E (ℝ × F)) (box P _) P := fun _ hx => hx.1
  have haway : MapsTo (base E (ℝ × F)) (box (P \ {b}) _) (P \ {b}) := fun _ hx => hx.1
  have hlink : Link univ (half 1) (half (-1))
      (response (base E (ℝ × F)) (fiber E _) (show t+1+p=j+1 by omega) q (u-v))
      (response (base E (ℝ × F)) (fiber E _) d q a) := by
    refine ⟨_,_,every (response (base E (ℝ × F)) (fiber E _)
      (show t+1+p=j+1 by omega) q u),every (response (base E (ℝ × F)) (fiber E _)
      (show t+1+p=j+1 by omega) q v),?_,?_,map_sub _ _ _⟩
    · rw [response_boundary hbase d q hq hp hu,← map_sub]
      exact hu'.response_in haway (fun _ hx => hx.2) d hn
    rw [response_boundary hbase d q hq hp hv,← map_sub]
    exact hv'.response_in haway (fun _ hx => hx.2) d hn
  exact fun hb => ha' (hlink.down (open_half _) (open_half _) hb)

omit [NormedSpace ℝ E] in
lemma SliceWitness.linear {d : t+p=j} [NormedSpace ℝ G] (L : F ≃L[ℝ] G)
    (h : SliceWitness P b q (punct (0:F)) d) : SliceWitness P b q (punct (0:G)) d :=
  h.push ⟨L,L.continuous⟩ ⟨L.symm,L.symm.continuous⟩
    (fun _ hx => (map_ne_zero_iff L L.injective).mpr hx)
    (fun _ hx => (map_ne_zero_iff L.symm L.symm.injective).mpr hx)
    L.symm_apply_apply

lemma witness_real (hq : ∀ c, ChainIn P c → q (boundary p c) = 0)
    (hn : ∀ c, ChainIn (P \ {b}) c → q c = 0) (hp : Even p)
    {c : Chain p E} (hc : Rel P (P \ {b}) c) (hq' : q c ≠ 0)
    (d : t+p=j) : SliceWitness P b q (punct (0:Fin t → ℝ)) d := by
  induction t generalizing j with
  | zero =>
    have hj : j = p := by omega
    subst hj
    exact SliceWitness.zero d hc hq'
  | succ t ih =>
    have hj : j = (t+p)+1 := by omega
    subst hj
    have h := (ih rfl).step hq hn hp
    apply SliceWitness.linear _ h
    exact ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_prod,finrank_pi,
      finrank_pi,Fintype.card_fin,Fintype.card_fin,Module.finrank_self,add_comm])

theorem witness_complex (hq : ∀ c, ChainIn P c → q (boundary p c) = 0)
    (hn : ∀ c, ChainIn (P \ {b}) c → q c = 0) (hp : Even p)
    {c : Chain p E} (hc : Rel P (P \ {b}) c) (hq' : q c ≠ 0)
    (k : ℕ) (d : 2*k+p=j) : SliceWitness P b q (punct (0:Fin k → ℂ)) d := by
  apply SliceWitness.linear _ (witness_real hq hn hp hc hq' d)
  exact ContinuousLinearEquiv.ofFinrankEq (by
    rw [finrank_pi,Fintype.card_fin,finrank_pi_fintype]
    simp [Complex.finrank_real_complex,mul_comm])

end Incidence.Cap
end

noncomputable section
namespace Incidence.Cap
open OMA.S_wp_hodge_conjecture Module Set
open Route04.Prism Route04.Weighted Route04.MV Route04.PD
open VerifiedStokes.W863RegisteredSubdivision
open scoped Classical BigOperators Topology

section
variable {E F B : Type} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace B]
    {j t p : ℕ} {X U V : Set E} {Y D : Set F} {c a b : Chain j E}

lemma SplitEdge.sub (ha : SplitEdge U V a) (hb : SplitEdge U V b) :
    SplitEdge U V (a-b) := by
  cases j with
  | zero => trivial
  | succ j =>
    change Split _ _ (boundary j _)
    rw [map_sub]
    exact Split.sub ha hb

lemma SplitEdge.scale (r : ℚ) (ha : SplitEdge U V a) :
    SplitEdge U V (r • a) := by
  cases j with
  | zero => trivial
  | succ j =>
    change Split _ _ (boundary j _)
    obtain ⟨u,v,hu,hv,e⟩ := (show Split U V (boundary j a) from ha)
    exact ⟨_,_,Route04.PD.scale r hu,Route04.PD.scale r hv,by rw [map_smul,e,smul_add]⟩

lemma SplitEdge.response_rel (hs : SplitEdge U V c) (hc : ChainIn X c)
    {g : C(E,B)} {f : C(E,F)} {P O : Set B} {q : Dual ℚ (Chain p B)}
    (hg : MapsTo g X P) (hp : Even p)
    (hq : ∀ c, ChainIn P c → q (boundary p c) = 0)
    (ho : MapsTo g U O) (hn : ∀ c, ChainIn O c → q c = 0)
    (hf : MapsTo f X Y) (hd : MapsTo f V D) (d : t+p=j) :
    Rel Y D (response g f d q c) := by
  refine ⟨response_in hf d q hc,?_⟩
  cases t with
  | zero => trivial
  | succ t =>
    cases j with
    | zero => omega
    | succ j =>
      change ChainIn D (boundary t _)
      rw [response_boundary hg (show t+p=j by omega) q hq hp hc]
      exact Split.response_in hs ho hd _ hn

lemma split_rep (hu : Opened X U) (hv : Opened X V)
    (hc : Rel X (U ∪ V) c) :
    ∃ a : Chain j E, ChainIn X a ∧ SplitEdge U V a ∧ Bounds X (U ∪ V) (c-a) := by
  cases j with
  | zero => exact ⟨c,hc.inside,trivial,Bounds.of_chain (by rw [sub_self]; exact nil _ _)⟩
  | succ j =>
    obtain ⟨l,u,v,iu,iv,e⟩ := cut hu hv (show ChainIn (U ∪ V) (boundary j c) from hc.edge)
    refine ⟨_,iterate_inside l _ hc.inside,?_,subdiv_rel l hc⟩
    exact ⟨u,v,iu,iv,(sub_boundary l c).trans e⟩

end
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {t p j : ℕ} {P : Set E} {b : E} {q : Dual ℚ (Chain p E)}
  {a : Chain j (E × F)}

omit [NormedAddCommGroup E] in
lemma side_eq (P : Set E) (b : E) (F : Type) [NormedAddCommGroup F] :
    side P b (punct (0:F)) = box P F \ {(b,0)} := by
  ext x
  simp only [side,box,punct,mem_union,mem_prod,mem_sdiff,mem_singleton_iff,
    mem_univ,and_true,mem_ofPred_eq]
  rcases x with ⟨y,z⟩
  simp only [Prod.mk.injEq]
  tauto

lemma side_response (hs : SplitEdge (box (P \ {b}) F) (P ×ˢ punct 0) a)
    (ha : Bounds (box P F) (box P F \ {(b,0)}) a)
    (hq : ∀ c, ChainIn P c → q (boundary p c) = 0)
    (hn : ∀ c, ChainIn (P \ {b}) c → q c = 0) (hp : Even p) (d : t+p=j) :
    Bounds univ (punct (0:F)) (response (base E F) (fiber E F) d q a) := by
  rw [← side_eq] at ha
  exact hs.response_bounds (base_open P b F)
    (fiber_open P _ (isOpen_ne_fun continuous_id continuous_const)) ha
    (fun _ h => h.1) hp hq (fun _ h => h.1) hn (fun _ _ => mem_univ _)
    (fun _ h => h.2) d

lemma side_rel (hs : SplitEdge (box (P \ {b}) F) (P ×ˢ punct 0) a)
    (ha : ChainIn (box P F) a) : Rel (box P F) (box P F \ {(b,0)}) a := by
  rw [← side_eq]
  exact ⟨ha,hs.border⟩

lemma side_detect (hs : SplitEdge (box (P \ {b}) F) (P ×ˢ punct 0) a)
    (ha : ChainIn (box P F) a)
    (hc : Core j (box P F) (box P F \ {(b,0)}))
    (h : ¬Bounds (box P F) (box P F \ {(b,0)}) a)
    (hq : ∀ c, ChainIn P c → q (boundary p c) = 0)
    (hn : ∀ c, ChainIn (P \ {b}) c → q c = 0) (hp : Even p)
    (d : t+p=j) (hw : SliceWitness P b q (punct (0:F)) d) :
    ¬ Bounds univ (punct (0:F)) (response (base E F) (fiber E F) d q a) := by
  intro he
  obtain ⟨c,hc',hsc,hcne⟩ := hw
  obtain ⟨r,hr⟩ := Core.any hc (side_rel hs ha) h (side_rel hsc hc')
  have hb := side_response (hsc.sub (hs.scale r)) hr hq hn hp d
  rw [map_sub,map_smul] at hb
  exact hcne (hb.of_diff (he.scale r))

end Incidence.Cap
end

noncomputable section
namespace Incidence.Cap
open OMA.S_wp_hodge_conjecture Module Set
open Route04.Prism Route04.Weighted Route04.MV Route04.PD
open scoped Classical BigOperators Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {t p j : ℕ} {P : Set E} {b : E} {q : Dual ℚ (Chain p E)}
  {a c : Chain j (E × F)}

def ChartTest (P : Set E) (b : E) (d : t+p=j) (q : Dual ℚ (Chain p E))
    (c : Chain j (E × F)) (y : Chain t F) : Prop :=
  ∀ (S T : Type) [TopologicalSpace S] [TopologicalSpace T]
    (X : Set S) (g : C(S,E)) (f : C(S,T)) (π : C(T,F)) (w : Chain j S),
    ChainIn X w → MapsTo g X P →
    SplitEdge (X ∩ g ⁻¹' {b}ᶜ) (X ∩ (π.comp f) ⁻¹' {0}ᶜ) w →
    Bounds (box P F) (box P F \ {(b,0)}) (act j (g.prodMk (π.comp f)) w - c) →
    Bounds univ (punct (0:F)) (act t π (response g f d q w) - y)

lemma chart_test (hs : SplitEdge (box (P \ {b}) F) (P ×ˢ punct 0) a)
    (he : Bounds (box P F) (box P F \ {(b,0)}) (c-a))
    (hq : ∀ c, ChainIn P c → q (boundary p c) = 0)
    (hn : ∀ c, ChainIn (P \ {b}) c → q c = 0) (hp : Even p) (d : t+p=j) :
    ChartTest P b d q c (response (base E F) (fiber E F) d q a) := by
  intro S T _ _ X g f π w hw hg hsw h
  let u := g.prodMk (π.comp f)
  have hφ : MapsTo u (X ∩ g ⁻¹' {b}ᶜ) (box (P \ {b}) F) :=
    fun _ hz => ⟨⟨hg hz.1,hz.2⟩,mem_univ _⟩
  have hψ : MapsTo u (X ∩ (π.comp f) ⁻¹' {0}ᶜ) (P ×ˢ punct 0) :=
    fun _ hz => ⟨hg hz.1,hz.2⟩
  have ht := side_response ((hsw.act hφ hψ).sub hs) (h.trans he) hq hn hp d
  rw [map_sub,response_act (g := g) (f := f) d q u _ _ π
    (fun _ _ => rfl) (fun _ _ => rfl) hw] at ht
  exact ht

lemma relative_slice_aux
    (hc : Core j (box P F) (box P F \ {(b,0)}))
    (hz : Rel (box P F) (box P F \ {(b,0)}) c)
    (h : ¬Bounds (box P F) (box P F \ {(b,0)}) c)
    (hq : ∀ c, ChainIn P c → q (boundary p c) = 0)
    (hn : ∀ c, ChainIn (P \ {b}) c → q c = 0) (hp : Even p)
    (d : t+p=j) (hw : SliceWitness P b q (punct (0:F)) d) :
    ∃ y : Chain t F, Rel univ (punct 0) y ∧ ¬ Bounds univ (punct 0) y ∧
      ChartTest P b d q c y := by
  rw [← side_eq] at hz
  obtain ⟨a,ha,hs,ha'⟩ := split_rep (base_open P b F)
    (fiber_open P (punct (0:F)) (isOpen_ne_fun continuous_id continuous_const)) hz
  have he : Bounds (box P F) (box P F \ {(b,0)}) (c-a) := by rw [← side_eq]; exact ha'
  refine ⟨_,?_,side_detect hs ha hc (fun h' => h (he.of_diff h')) hq hn hp d hw,
    chart_test hs he hq hn hp d⟩
  exact hs.response_rel ha (fun _ z => z.1) hp hq (fun _ z => z.1) hn
    (fun _ _ => mem_univ _) (fun _ z => z.2) d

theorem relative_slice [NormedSpace ℝ E]
    (hq : ∀ c, ChainIn P c → q (boundary p c) = 0)
    (hn : ∀ c, ChainIn (P \ {b}) c → q c = 0) (hp : Even p)
    {w : Chain p E} (hw : Rel P (P \ {b}) w) (hqw : q w ≠ 0)
    (k : ℕ) (d : 2*k+p=j) {c : Chain j (E × (Fin k → ℂ))}
    (hc : Core j (box P (Fin k → ℂ)) (box P (Fin k → ℂ) \ {(b,0)}))
    (hz : Rel (box P (Fin k → ℂ)) (box P (Fin k → ℂ) \ {(b,0)}) c)
    (h : ¬Bounds (box P (Fin k → ℂ)) (box P (Fin k → ℂ) \ {(b,0)}) c) :
    ∃ y : Chain (2*k) (Fin k → ℂ), Rel univ (punct 0) y ∧ ¬ Bounds univ (punct 0) y ∧
      ChartTest P b d q c y :=
  relative_slice_aux hc hz h hq hn hp d (witness_complex hq hn hp hw hqw k d)

end Incidence.Cap
end

noncomputable section
namespace Incidence.Cap
open OMA.S_wp_hodge_conjecture Module Set
open Route04 Route04.Prism Route04.Weighted Route04.MV Route04.PD Route04.Flags
open scoped Classical BigOperators Topology

variable {E F G S T : Type} [TopologicalSpace S] [TopologicalSpace T]
  {W : Set S} {X : Set T} {x : S} {z : T} {u : C(S,T)} {j : ℕ}
  {w : Chain j S} {o : Chain j T}

def Germ (W : Set S) (x : S) (u : C(S,T)) (X : Set T) (z : T)
    (w : Chain j S) (o : Chain j T) : Prop :=
  ∃ U, Opened W U ∧ x ∈ U ∧ (∀ a ∈ U, u a = z → a = x) ∧
    ∃ v, Rel U (U \ {x}) v ∧ Bounds W (W \ {x}) (w-v) ∧
      Bounds X (X \ {z}) (act j u v-o)

lemma Germ.read [T1Space S] (h : Germ W x u X z w o) (hu : MapsTo u W X) :
    ∃ U, Opened W U ∧ x ∈ U ∧ (∀ a ∈ U, u a = z → a = x) ∧
      ∀ v : Chain j S, ChainIn U v → Bounds W (W \ {x}) (w-v) →
        Bounds X (X \ {z}) (act j u v-o) := by
  obtain ⟨U,ho,hx,hi,a,ha,hwa,he⟩ := h
  refine ⟨U,ho,hx,hi,?_⟩
  intro v hv hwv
  have h₁ := diff_bounds ho isClosed_singleton (singleton_subset_iff.mpr hx)
    (minus hv ha.inside) (hwv.symm.trans hwa)
  have h₂ := h₁.act (hu.mono_left ho.sub) (show MapsTo u (U \ {x}) (X \ {z}) from
    fun y hy => ⟨hu (ho.sub hy.1),fun h => hy.2 (hi _ hy.1 h)⟩)
  rw [map_sub] at h₂
  exact h₂.trans he

variable [NormedAddCommGroup E] [TopologicalSpace F] [NormedAddCommGroup G]

lemma box_atlas {P : Set E} (h : HasAtlas P F) : HasAtlas (box P G) (F × G) := by
  intro x hx
  obtain ⟨D,U,hd,⟨O,ho,rfl⟩,hx',⟨t⟩⟩ := h x.1 hx.1
  refine ⟨box D G,box (P ∩ O) G,hd.prod isOpen_univ,⟨box O G,ho.prod isOpen_univ,?_⟩,
    ⟨hx',mem_univ _⟩,⟨⟨t.f.prodMap (ContinuousMap.id G),t.g.prodMap (ContinuousMap.id G),
      fun _ h => ⟨t.forward h.1,mem_univ _⟩,fun _ h => ⟨t.back h.1,mem_univ _⟩,
      fun _ h => Prod.ext (t.left _ h.1) rfl,fun _ h => Prod.ext (t.right _ h.1) rfl⟩⟩⟩
  ext y
  simp [box]

lemma projective_core {n k j : ℕ} {b : HSpace n} (hb : b ∈ ambient n) (d : 2*k+2*n=j) :
    Core j (box (ambient n) (Fin k → ℂ)) (box (ambient n) (Fin k → ℂ) \ {(b,0)}) := by
  have h := box_atlas (G := Fin k → ℂ) (projective_atlas (Full.smooth_ambient n))
  have hf : finrank ℝ (HChartSpace n × (Fin k → ℂ)) = j := by
    rw [← d,finrank_prod,finrank_pi_fintype,finrank_pi_fintype]
    simp [Complex.finrank_real_complex,mul_comm,add_comm]
  exact ((atlas_local hf h).point _ ⟨hb,mem_univ _⟩).2

end Incidence.Cap
end

noncomputable section
namespace Incidence.Cap
open OMA.S_wp_hodge_conjecture Module Set
open Route04 Route04.Prism Route04.Weighted Route04.MV Route04.PD Route04.Flags
open scoped Classical BigOperators Topology

variable {E F S : Type} [NormedAddCommGroup E] [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {j : ℕ} {P : Set E} {U : Set S}
    {x : S} {b : E} {g : C(S,E)} {w : Chain j S}

lemma graph_homotopy (u v : C(S,F)) (hg : MapsTo g U P)
    (he : ∀ a ∈ U, g a = b → v a = u a)
    (hi : ∀ a ∈ U, g a = b → u a = 0 → a = x)
    (hw : Rel U (U \ {x}) w) :
    Bounds (box P F) (box P F \ {(b,0)})
      (act j (g.prodMk v) w - act j (g.prodMk u) w) := by
  let A := {a : S × F | a.1 ∈ U ∧ (g a.1 = b → a.2 = u a.1)}
  let D := {a ∈ A | a.1 ≠ x}
  let h := (ContinuousMap.id S).prodMk u
  let k := (ContinuousMap.id S).prodMk v
  let r := k.comp (base S F)
  let p := g.prodMap (ContinuousMap.id F)
  have hh : MapsTo h U A := fun _ ha => ⟨ha,fun _ => rfl⟩
  have hD : MapsTo h (U \ {x}) D := fun _ ha => ⟨hh ha.1,ha.2⟩
  have hfst (t : ℝ) (a : S × F) : ((1-t) • a + t • r a).1 = a.1 := by
    change (1-t) • a.1 + t • a.1 = a.1
    rw [← add_smul,sub_add_cancel,one_smul]
  have hA (t : ℝ) (_ht : t ∈ Icc (0:ℝ) 1) (a : S × F) (ha : a ∈ A) :
      (1-t) • a + t • r a ∈ A := by
    refine ⟨(hfst t a).symm ▸ ha.1,?_⟩
    rw [hfst]
    intro hz
    change (1-t) • a.2 + t • v a.1 = u a.1
    rw [ha.2 hz,he _ ha.1 hz,← add_smul,sub_add_cancel,one_smul]
  have hl := straight r (show D ⊆ A from fun _ h => h.1) (hw.act hh hD)
    hA (fun t ht a ha => ⟨hA t ht a ha.1,(hfst t a).symm ▸ ha.2⟩)
  have hp : MapsTo p A (box P F) := fun _ h => ⟨hg h.1,mem_univ _⟩
  have hp' : MapsTo p D (box P F \ {(b,0)}) := by
    intro a ha
    refine ⟨hp ha.1,fun h' => ?_⟩
    have h₁ : g a.1 = b := congrArg Prod.fst (show p a = (b,0) from h')
    have h₂ : a.2 = 0 := congrArg Prod.snd (show p a = (b,0) from h')
    exact ha.2 (hi _ ha.1.1 h₁ ((ha.1.2 h₁).symm.trans h₂))
  rw [act_comp h r k (fun _ _ => rfl) hw.inside] at hl
  have hb := hl.symm.act hp hp'
  rw [map_sub,act_comp k p (g.prodMk v) (fun _ _ => rfl) hw.inside,
    act_comp h p (g.prodMk u) (fun _ _ => rfl) hw.inside] at hb
  exact hb

end Incidence.Cap
end

noncomputable section
namespace Incidence.Cap
open OMA.S_wp_hodge_conjecture Module Set
open Route04 Route04.Prism Route04.Weighted Route04.MV Route04.PD
open scoped Classical BigOperators Topology
variable {E T S : Type} [TopologicalSpace S] [TopologicalSpace E] [TopologicalSpace T]
  {p t j : ℕ} {W U V : Set S} {x : S} {c : Chain j S} {Y : Set T} {y : T}
  {P : Set E} {g : C(S,E)} {f : C(S,T)} {b : E} {q : Dual ℚ (Chain p E)}

def avoid (W : Set S) (g : C(S,E)) (b : E) : Set S := W ∩ g ⁻¹' {b}ᶜ

lemma avoid_open [T1Space E] (W : Set S) (g : C(S,E)) (b : E) :
    Opened W (avoid W g b) :=
  ⟨_,isClosed_singleton.isOpen_compl.preimage g.continuous,rfl⟩

lemma avoid_sub (h : U ⊆ W) (g : C(S,E)) (b : E) : avoid U g b ⊆ avoid W g b :=
  inter_subset_inter_left _ h

lemma avoid_maps (hg : MapsTo g W P) (b : E) : MapsTo g (avoid W g b) (P \ {b}) :=
  fun _ h => ⟨hg h.1,h.2⟩

lemma avoid_union (hg : g x = b) (hf : f x = y)
    (hi : ∀ z ∈ W, g z = b → f z = y → z = x) :
    avoid W g b ∪ avoid W f y = W \ {x} := by
  ext z
  constructor
  · rintro (hz|hz)
    · exact ⟨hz.1,fun h => hz.2 ((show z = x from h).symm ▸ hg)⟩
    exact ⟨hz.1,fun h => hz.2 ((show z = x from h).symm ▸ hf)⟩
  intro hz
  by_cases he : g z = b
  · exact Or.inr ⟨hz.1,fun h => hz.2 (hi _ hz.1 he h)⟩
  exact Or.inl ⟨hz.1,he⟩

lemma SplitEdge.mono {A B C D : Set S} (h : SplitEdge A B c)
    (hu : A ⊆ C) (hv : B ⊆ D) : SplitEdge C D c := by
  cases j with
  | zero => trivial
  | succ j =>
    obtain ⟨u,v,hu',hv',he⟩ := (show Split A B (boundary j c) from h)
    exact ⟨_,_,enlarge hu' hu,enlarge hv' hv,he⟩

lemma SplitEdge.left (h : Border U c) : SplitEdge U V c := by
  cases j with
  | zero => trivial
  | succ j => exact Split.left h

lemma narrow [T1Space S] (hu : Opened W U) (hx : x ∈ U)
    (hc : Rel W (W \ {x}) c) :
    ∃ v, Rel U (U \ {x}) v ∧ Bounds W (W \ {x}) (c-v) := by
  obtain ⟨v,hv,he⟩ := excise_rep (Opened.diff isClosed_singleton W) hu
    (diff_cov W (singleton_subset_iff.mpr hx)) hc
  rw [diff_inter W U {x} hu.sub] at hv
  exact ⟨v,hv,he⟩

variable [T1Space S] [T1Space E] [T1Space T]

lemma split_point (hu : Opened W U) (hx : x ∈ U) (hg : g x = b) (hf : f x = y)
    (hi : ∀ z ∈ W, g z = b → f z = y → z = x)
    (hc : Rel W (W \ {x}) c) :
    ∃ v, Rel U (U \ {x}) v ∧ SplitEdge (avoid U g b) (avoid U f y) v ∧
      Bounds W (W \ {x}) (c-v) := by
  obtain ⟨a,ha,he⟩ := narrow hu hx hc
  have hu' := avoid_union (W := U) hg hf (fun z hz => hi z (hu.sub hz))
  rw [← hu'] at ha
  obtain ⟨v,hv,hvs,hb⟩ := split_rep (avoid_open U g b) (avoid_open U f y) ha
  rw [hu'] at hb
  refine ⟨v,⟨hv,?_⟩,hvs,he.trans (hb.mono hu.sub (sdiff_subset_sdiff_left hu.sub))⟩
  rw [← hu']
  exact hvs.border

lemma cap_cut (hu : Opened W U) (hx : x ∈ U) (hg : g x = b) (hf : f x = y)
    (hi : ∀ z ∈ W, g z = b → f z = y → z = x)
    (hc : Rel W (avoid W g b) c)
    (hG : MapsTo g W P) (hF : MapsTo f W Y)
    (hq : ∀ c, ChainIn P c → q (boundary p c) = 0)
    (hn : ∀ c, ChainIn (P \ {b}) c → q c = 0) (hp : Even p) (d : t+p=j) :
    ∃ v, Rel U (U \ {x}) v ∧ SplitEdge (avoid U g b) (avoid U f y) v ∧
      Bounds W (W \ {x}) (c-v) ∧
      Bounds Y (Y \ {y}) (response g f d q c - response g f d q v) := by
  have he := avoid_union hg hf hi
  have hs : avoid W g b ⊆ W \ {x} := he ▸ subset_union_left
  obtain ⟨v,hv,hs',hb⟩ := split_point hu hx hg hf hi (hc.enlarge Subset.rfl hs)
  refine ⟨v,hv,hs',hb,?_⟩
  have ha := (SplitEdge.left (V := avoid W f y) hc.edge).sub
    (hs'.mono (avoid_sub hu.sub g b) (avoid_sub hu.sub f y))
  rw [← he] at hb
  rw [← map_sub]
  exact ha.response_bounds (avoid_open W g b) (avoid_open W f y) hb hG hp hq
    (avoid_maps hG b) hn hF (avoid_maps hF y) d

end Incidence.Cap
end

noncomputable section
namespace Incidence.Cap
open OMA.S_wp_hodge_conjecture Module Set
open Route04 Route04.Prism Route04.Weighted Route04.MV Route04.PD
open scoped Classical BigOperators Topology

variable {E T S F : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup E] [TopologicalSpace T] [T1Space T]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p t j : ℕ} {W N U : Set S} {x : S} {w u : Chain j S} {Y V : Set T}
  {P : Set E} {g : C(S,E)} {f r : C(S,T)} {b : E} {q : Dual ℚ (Chain p E)}
  {π : C(T,F)} {y : Chain t F} {o : Chain j (E × F)}

omit [NormedSpace ℝ S] [T1Space T] in
lemma sheet_patch (hu : Opened W U) (hx : x ∈ U) (hs : N ⊆ W)
    (hn : x ∈ N) (hr : MapsTo r N Y) (hv : Opened Y V) (hy : r x ∈ V) :
    ∃ D, Opened N D ∧ x ∈ D ∧ D ⊆ U ∧ MapsTo r D V := by
  obtain ⟨A,ha,rfl⟩ := hu
  obtain ⟨B,hb,rfl⟩ := hv
  exact ⟨N ∩ (A ∩ r ⁻¹' B),⟨_,ha.inter (hb.preimage r.continuous),rfl⟩,
    ⟨hn,hx.2,hy.2⟩,fun _ h => ⟨hs h.1,h.2.1⟩,fun _ h => ⟨hr h.1,h.2.2⟩⟩

lemma sheet (hs : N ⊆ W) (hx : x ∈ N) (hg : g x = b) (_hπ : π (f x) = 0)
    (hG : MapsTo g W P) (hF : MapsTo r N Y)
    (he : ∀ a ∈ N, g a = b → r a = f a)
    (hi : ∀ a ∈ W, g a = b → f a = f x → a = x)
    (hv : ∃ V, Opened Y V ∧ f x ∈ V ∧ ∀ a ∈ V, π a = 0 → a = f x)
    (hc : Rel N (avoid N g b) u) (hw : Bounds W (avoid W g b) (w-u))
    (hq : ∀ c, ChainIn P c → q (boundary p c) = 0)
    (hn : ∀ c, ChainIn (P \ {b}) c → q c = 0) (hp : Even p) (d : t+p=j)
    (ht : ChartTest P b d q o y)
    (ho : Germ W x (g.prodMk (π.comp f)) (box P F) (b,0) w o) :
    Germ Y (f x) π univ 0 (response g r d q u) y := by
  obtain ⟨V,hV,hxV,hπV⟩ := hv
  obtain ⟨U,hU,hxU,hiU,hoU⟩ := ho.read (fun _ h => ⟨hG h,mem_univ _⟩)
  have hrx := he x hx hg
  obtain ⟨D,hD,hxD,hDU,hDV⟩ := sheet_patch hU hxU hs hx hF hV (hrx.symm ▸ hxV)
  have hir (a) (ha : a ∈ N) (hb : g a = b) (hz : r a = f x) : a = x :=
    hi a (hs ha) hb ((he a ha hb).symm.trans hz)
  obtain ⟨v,hv,hsv,hbv,hby⟩ := cap_cut hD hxD hg hrx hir hc (hG.mono_left hs) hF hq hn hp d
  have hsk : SplitEdge (avoid D g b) (avoid D (π.comp r) 0) v := by
    refine hsv.mono Subset.rfl fun a ha => ⟨ha.1,fun hz => ?_⟩
    exact ha.2 (hπV _ (hDV ha.1) hz)
  have hgs := hG.mono_left (hD.sub.trans hs)
  have hres := hsv.response_rel hv.inside hgs hp hq (avoid_maps hgs b)
    hn hDV (avoid_maps hDV (f x)) d
  refine ⟨V,hV,hxV,hπV,_,hres,hby,?_⟩
  have hsub : avoid W g b ⊆ W \ {x} := by
    intro z hz
    refine ⟨hz.1,fun e => ?_⟩
    exact hz.2 ((show z = x from e).symm ▸ hg)
  have heq := hoU v (enlarge hv.inside hDU)
    ((hw.mono Subset.rfl hsub).trans (hbv.mono hs (sdiff_subset_sdiff_left hs)))
  have hgraph := graph_homotopy (π.comp f) (π.comp r) hgs
    (fun a ha hb => congrArg π (he _ (hD.sub ha) hb))
    (fun a ha hb hz => hiU _ (hDU ha) (Prod.ext hb hz)) hv
  have read := ht S T D g r π v hv.inside hgs hsk (hgraph.trans heq)
  simpa only [punct,← compl_eq_univ_sdiff,compl_singleton_eq] using read

end Incidence.Cap
end

noncomputable section
namespace Incidence.Cap
open OMA.S_wp_hodge_conjecture Module Set Metric
open Route04 Route04.Prism Route04.Weighted Route04.MV Route04.PD Route04.Flags
open HodgePair.Rel TeamProjective
open scoped Classical BigOperators Topology
variable {n N j t p : ℕ} {S E T : Type} [TopologicalSpace S] [TopologicalSpace E]
  [TopologicalSpace T] {W : Set S} {P : Set E} {D : Set T}
  {g : C(S,E)} {f : C(S,T)} {b : E} {q : Dual ℚ (Chain p E)}
  {X Y : Set (HSpace n)} {w u : Chain j S}

lemma cap_cycle (hg : MapsTo g W P)
    (hq : ∀ c, ChainIn P c → q (boundary p c) = 0)
    (hn : ∀ c, ChainIn (P \ {b}) c → q c = 0) (hp : Even p) (d : t+p=j)
    (hw : Rel W (avoid W g b) w) : IsCycle (response g f d q w) := by
  cases t with
  | zero => trivial
  | succ t =>
    cases j with
    | zero => omega
    | succ j =>
      change boundary t _ = 0
      rw [response_boundary hg (show t+p=j by omega) q hq hp hw.inside]
      exact response_zero (avoid_maps hg b) _ q hn hw.edge

lemma cap_bounds (hg : MapsTo g W P) (hf : MapsTo f W D)
    (hq : ∀ c, ChainIn P c → q (boundary p c) = 0)
    (hn : ∀ c, ChainIn (P \ {b}) c → q c = 0) (hp : Even p) (d : t+p=j)
    (hw : Bounds W (avoid W g b) (w-u)) :
    Fills D (response g f d q w - response g f d q u) := by
  obtain ⟨a,ha,he⟩ := hw
  refine ⟨_,response_in (g := g) hf (show t+1+p=j+1 by omega) q ha,?_⟩
  rw [response_boundary hg d q hq hp ha,← map_sub]
  exact (sub_eq_zero.mp ((map_sub _ _ _).symm.trans
    (response_zero (avoid_maps hg b) d q hn he))).symm

lemma response_post (h : C(T,T)) (d : t+p=j) (q : Dual ℚ (Chain p E))
    (g : C(S,E)) (f : C(S,T)) (u : Chain j S) :
    response g (h.comp f) d q u = act t h (response g f d q u) := by
  have he := response_act (g := g) (f := f) d q (ContinuousMap.id S) g
    (h.comp f) h (fun _ _ => rfl) (fun _ _ => rfl) (every u)
  rwa [act_id] at he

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

end Incidence.Cap
end

noncomputable section
namespace Incidence.Cap
open OMA.S_wp_hodge_conjecture Module Set
open Route04 Route04.Prism Route04.Weighted Route04.MV Route04.PD Route04.Flags
open scoped Classical BigOperators Topology
variable {n N k j t p : ℕ} {S : Type} [TopologicalSpace S]
  {P X Y : Set (HSpace n)} {b : HSpace n}

lemma cap_representative {W : Set S} {g f : C(S,HSpace n)}
    {q : Dual ℚ (Chain p (HSpace n))} {w : Chain j S}
    (hX : ProjAlg n X) (hY : ProjAlg n Y) (hs : Y ⊆ X)
    (hf : MapsTo f W X) (hg : MapsTo g W P)
    (hy : ∀ z ∈ W, g z = b → f z ∈ Y)
    (hq : ∀ c, ChainIn P c → q (boundary p c) = 0)
    (hn : ∀ c, ChainIn (P \ {b}) c → q c = 0) (hp : Even p) (d : t+p=j)
    (hw : ChainIn W w) (zw : IsCycle w) :
    ∃ (U : Set S) (r : C(S,HSpace n)) (v : Chain j S), U ⊆ W ∧
      (∀ z ∈ W, g z = b → z ∈ U) ∧ MapsTo r U Y ∧
      (∀ z ∈ U, g z = b → r z = f z) ∧
      Rel U (avoid U g b) v ∧ Bounds W (avoid W g b) (w-v) ∧
      ChainIn Y (response g r d q v) ∧ IsCycle (response g r d q v) ∧
      Fills X (response g f d q w - response g r d q v) := by
  obtain ⟨V,r,hV,hv,hry,he,hh⟩ := cap_zone hX hY hs
  let U := W ∩ f ⁻¹' V
  have hu : Opened W U := ⟨_,hV.preimage f.continuous,rfl⟩
  have hu' (z) (hz : z ∈ W) (e : g z = b) : z ∈ U := ⟨hz,hv (hy _ hz e)⟩
  have hcov : W ⊆ avoid W g b ∪ U := by
    intro z hz
    by_cases h : g z = b
    · exact Or.inr (hu' _ hz h)
    exact Or.inl ⟨hz,h⟩
  obtain ⟨a,ha,hwa⟩ := excise_rep (avoid_open W g b) hu hcov
    (show Rel W (avoid W g b) w from ⟨hw,zero_border zw⟩)
  have hr : MapsTo (r.comp f) U Y := fun _ h => hry h.2
  have hre : ∀ z ∈ U, g z = b → (r.comp f) z = f z := fun _ h e => he _ (hy _ h.1 e)
  have ha' := ha.enlarge Subset.rfl (show avoid W g b ∩ U ⊆ avoid U g b from
    fun _ h => ⟨h.2,h.1.2⟩)
  refine ⟨U,r.comp f,a,hu.sub,hu',hr,hre,ha',hwa,response_in hr d q ha.inside,
    cap_cycle (hg.mono_left hu.sub) hq hn hp d ha',?_⟩
  apply (cap_bounds hg hf hq hn hp d hwa).trans
  rw [response_post]
  exact hh _ _ (response_in (show MapsTo f U (X ∩ V) from fun _ h => ⟨hf h.1,h.2⟩)
    d q ha.inside) (cap_cycle (hg.mono_left hu.sub) hq hn hp d ha')

theorem cap_spread {I : Type} {W : Set (HSpace N)}
    {g f : C(HSpace N,HSpace n)} {x : I → HSpace N} {π : I → C(HSpace n,Fin k → ℂ)}
    {q : Dual ℚ (Chain (2*n) (HSpace n))} {a : Chain (2*n) (HSpace n)}
    {w : Chain j (HSpace N)} {o : Chain j (HSpace n × (Fin k → ℂ))}
    (d : 2*k+2*n=j) (hX : ProjAlg n X) (hY : ProjAlg n Y) (hs : Y ⊆ X)
    (hf : MapsTo f W X) (hg : MapsTo g W (ambient n)) (hb : b ∈ ambient n)
    (hy : ∀ z ∈ W, g z = b → f z ∈ Y)
    (hi : ∀ i, ∀ z ∈ W, g z = b → f z = f (x i) → z = x i)
    (hbx : ∀ i, g (x i) = b) (hπ : ∀ i, π i (f (x i)) = 0)
    (hv : ∀ i, ∃ V, Opened Y V ∧ f (x i) ∈ V ∧ ∀ y ∈ V, π i y = 0 → y = f (x i))
    (hq : ∀ c, ChainIn (ambient n) c → q (boundary (2*n) c) = 0)
    (hn : ∀ c, ChainIn (ambient n \ {b}) c → q c = 0)
    (ha : Rel (ambient n) (ambient n \ {b}) a) (hqa : q a ≠ 0)
    (hw : ChainIn W w) (zw : IsCycle w)
    (ho : Rel (box (ambient n) (Fin k → ℂ)) (box (ambient n) (Fin k → ℂ) \ {(b,0)}) o)
    (hne : ¬ Bounds (box (ambient n) (Fin k → ℂ)) (box (ambient n) (Fin k → ℂ) \ {(b,0)}) o)
    (hor : ∀ i, Germ W (x i) (g.prodMk ((π i).comp f)) (box (ambient n) (Fin k → ℂ)) (b,0) w o) :
    ∃ (c : Chain (2*k) (HSpace n)) (y : Chain (2*k) (Fin k → ℂ)),
      ChainIn Y c ∧ IsCycle c ∧ Fills X (response g f d q w - c) ∧
      Rel univ (univ \ {0}) y ∧ ¬ Bounds univ (univ \ {0}) y ∧
      ∀ i, Germ Y (f (x i)) (π i) univ 0 c y := by
  have hp : Even (2*n) := even_two_mul n
  obtain ⟨y,hy',hyn,ht⟩ := relative_slice hq hn hp ha hqa k d (projective_core hb d) ho hne
  obtain ⟨U,r,u,hu,hux,hr,he,hsu,hwu,hc,zc,hf'⟩ :=
    cap_representative hX hY hs hf hg hy hq hn hp d hw zw
  have eq : univ \ {(0 : Fin k → ℂ)} = punct 0 := by rw [← compl_eq_univ_sdiff]; rfl
  refine ⟨_,y,hc,zc,hf',eq.symm ▸ hy',eq.symm ▸ hyn,?_⟩
  intro i
  have hx : x i ∈ W := by
    obtain ⟨D,hD,hx,_⟩ := hor i
    exact hD.sub hx
  exact sheet hu (hux _ hx (hbx i)) (hbx i) (hπ i) hg hr he (hi i) (hv i)
    hsu hwu hq hn hp d ht (hor i)

end Incidence.Cap
end

-- The dot product on rational degree vectors represents a functional uniquely on its image

noncomputable section
namespace Incidence
open Module
open scoped Classical BigOperators
section
variable {I : Type} [Fintype I]

theorem sum_sq_zero (v : I → ℚ) (h : ∑ i, v i * v i = 0) : v = 0 := by
  funext i
  have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (v j))).mp h
  exact mul_self_eq_zero.mp (h' i (Finset.mem_univ _))

def dotDual (S : Submodule ℚ (I → ℚ)) : S →ₗ[ℚ] Dual ℚ S where
  toFun v :=
    { toFun := fun w => ∑ i, v.val i * w.val i
      map_add' := by intro w z; simp [mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro a w
        simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,
          RingHom.id_apply,Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _ }
  map_add' := by
    intro v w
    ext z
    simp [add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro a v
    ext w
    simp [mul_assoc,Finset.mul_sum]

theorem dotDual_surjective (S : Submodule ℚ (I → ℚ)) :
    Function.Surjective (dotDual S) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp
  rw [← LinearMap.ker_eq_bot]
  apply le_bot_iff.mp
  intro v hv
  have h : dotDual S v = 0 := LinearMap.mem_ker.mp hv
  exact Subtype.ext (sum_sq_zero v.val (show dotDual S v v = 0 by rw [h]; rfl))

theorem weights_linear {V : Type} [AddCommGroup V] [Module ℚ V]
    (d : V →ₗ[ℚ] (I → ℚ)) (L : Dual ℚ V) (h : ∀ c : V, d c = 0 → L c = 0) :
    ∃ a : V, ∀ b : V, L b = ∑ i, d a i * d b i := by
  let S := LinearMap.range d
  obtain ⟨g,hg⟩ := d.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr d.surjective_rangeRestrict)
  obtain ⟨v,hv⟩ := dotDual_surjective S (L.comp g)
  obtain ⟨a,rfl⟩ := d.surjective_rangeRestrict v
  refine ⟨a,?_⟩
  intro b
  have hr : d (g (d.rangeRestrict b)) = d b :=
    congrArg Subtype.val (DFunLike.congr_fun hg (d.rangeRestrict b))
  have he := h (b - g (d.rangeRestrict b)) (by rw [map_sub,hr,sub_self])
  rw [map_sub,sub_eq_zero] at he
  exact he.trans (DFunLike.congr_fun hv (d.rangeRestrict b)).symm

end
end Incidence
end

-- Degree

noncomputable section
namespace Incidence
open Module OMA.S_wp_hodge_conjecture Set
open Route04 Route04.PD Route04.MV Route04.Weighted Route04.Prism Cap
open scoped Classical Topology
section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] [Zero F]
    {X U : Set E} {x : E} {D : Set F} {π : C(E,F)} {m : ℕ}
    {a c : Chain m E} {o : Chain m F}

def DegreeChart (X : Set E) (x : E) (π : C(E,F)) : Prop :=
  π x = 0 ∧ ∃ (U : Set E) (D : Set F),
    Opened X U ∧ x ∈ U ∧ IsOpen D ∧ ∃ t : Patch D U, EqOn t.g π U

omit [Zero F] in
lemma act_agree {g : C(E,F)} (e : EqOn g π U) (ic : ChainIn U c) :
    act m g c = act m π c := by
  apply act_eq _ _ _ ic
  intro s hs
  rw [act_point,act_point]
  exact congrArg Route04.Prism.point (ContinuousMap.ext fun z => e (hs z))

lemma patch_single (t : ProjectionPatch π x X U D) (h0 : π x = 0) :
    ∀ y ∈ U, π y = 0 → y = x := by
  intro y hy he
  rw [← t.right y hy,t.agree hy,he,← h0]
  exact t.forward_center

lemma patch_inverse (t : ProjectionPatch π x X U D) (h0 : π x = 0)
    (hc : Rel U (U \ {x}) c) :
    Rel D (D \ {0}) (act m π c) := by
  have he := hc.act t.back t.away_g
  rw [h0,act_agree t.agree hc.inside] at he
  exact he

lemma patch_reflect [T1Space F] (t : ProjectionPatch π x X U D) (h0 : π x = 0)
    (ic : ChainIn U c) (h : Bounds univ (univ \ {0}) (act m π c)) : Bounds X (X \ {x}) c := by
  apply t.inject ic
  rw [h0,act_agree t.agree ic]
  exact h

lemma germ_test [T1Space E] (t : ProjectionPatch π x X U D) (h0 : π x = 0)
    (hc : Rel U (U \ {x}) c) (b : Bounds X (X \ {x}) (a-c)) :
    Germ X x π univ 0 a o ↔ Bounds univ (univ \ {0}) (act m π c - o) := by
  refine ⟨?_,fun h => ⟨U,t.ou,t.xu,patch_single t h0,c,hc,b,h⟩⟩
  intro h
  obtain ⟨V,hv,hx,_,hr⟩ := h.read (fun _ _ => mem_univ _)
  obtain ⟨w,hw,e⟩ := localize (opened_inter t.ou hv) isClosed_singleton
    (singleton_subset_iff.mpr ⟨t.xu,hx⟩) hc
  have he := hr w (enlarge hw.inside inter_subset_right)
    (b.trans (e.mono t.ou.sub (sdiff_subset_sdiff_left t.ou.sub)))
  have e' := e.act (show MapsTo π U univ from fun _ _ => mem_univ _)
    (show MapsTo π (U \ {x}) (univ \ {0}) from fun y hy =>
      ⟨mem_univ _,fun h' => hy.2 (patch_single t h0 y hy.1 h')⟩)
  rw [map_sub] at e'
  exact e'.trans he

lemma patch_lift [T1Space F] (t : ProjectionPatch π x X U D) (h0 : π x = 0)
    (ho : Rel univ (univ \ {0}) o) :
    ∃ a : Chain m E, Rel U (U \ {x}) a ∧ Bounds univ (univ \ {0}) (act m π a - o) := by
  have hD : (0 : F) ∈ D := h0 ▸ t.center
  obtain ⟨u,iu,he⟩ := localize (Opened.abs t.od) isClosed_singleton
    (singleton_subset_iff.mpr hD) ho
  have hf := t.away_f
  rw [h0] at hf
  have hi := iu.act t.forward hf
  refine ⟨_,hi,?_⟩
  rw [← act_agree t.agree hi.inside,act_back t.f t.g t.left iu.inside]
  exact he.symm

lemma germ_scalar [T1Space E] [T1Space F] (t : ProjectionPatch π x X U D)
    (h0 : π x = 0) (ha : Rel U (U \ {x}) a)
    (he : Bounds univ (univ \ {0}) (act m π a - o))
    (hc : Rel X (X \ {x}) c) (r : ℚ) :
    Germ X x π univ 0 c (r • o) ↔ Bounds X (X \ {x}) (c - r • a) := by
  have hr := he.scale r
  rw [smul_sub,← map_smul] at hr
  refine ⟨?_,fun e => (germ_test t h0 (ha.scale r) e).mpr hr⟩
  intro h
  obtain ⟨v,iv,b⟩ := localize t.ou isClosed_singleton (singleton_subset_iff.mpr t.xu) hc
  have hh := ((germ_test t h0 iv b).mp h).trans hr.symm
  rw [← map_sub] at hh
  exact b.trans (patch_reflect t h0 (iv.sub (ha.scale r)).inside hh)

end

section
variable {E F : Type} [TopologicalSpace E] [T1Space E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {X : Set E} {x : E} {π : C(E,F)} {m : ℕ}
    {c : Chain m E} {o : Chain m F}

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
lemma germ_zero (h : DegreeChart X x π) (ic : ChainIn X c) (zc : IsCycle c)
    (g : Germ X x π univ 0 c 0) : Bounds X (X \ {x}) c := by
  obtain ⟨h0,U,D,hu,hx,hd,t,he⟩ := h
  let T : ProjectionPatch π x X U D := ⟨t,hd,hu,hx,he⟩
  obtain ⟨v,iv,b⟩ := localize hu isClosed_singleton (singleton_subset_iff.mpr hx)
    (show Rel X (X \ {x}) c from ⟨ic,zero_border zc⟩)
  have hb := (germ_test T h0 iv b).mp g
  rw [sub_zero] at hb
  exact b.of_diff (patch_reflect T h0 iv.inside hb)

theorem degree_functional (h : DegreeChart X x π) (d : finrank ℝ F = m)
    (ho : Rel univ (univ \ {0}) o) (hn : ¬Bounds univ (univ \ {0}) o) :
    ∃ D : Dual ℚ (Chain m E), ∀ c, ChainIn X c → IsCycle c → ∀ a : ℚ,
      Germ X x π univ 0 c (a • o) ↔ D c = a := by
  obtain ⟨h0,U,B,hu,hx,hd,t,he⟩ := h
  let T : ProjectionPatch π x X U B := ⟨t,hd,hu,hx,he⟩
  obtain ⟨v,iv,hv⟩ := patch_lift T h0 ho
  have nz : ¬Bounds X (X \ {x}) v := by
    apply T.nonzero iv.inside
    rw [h0,act_agree he iv.inside]
    exact fun e => hn (hv.symm.of_diff e)
  obtain ⟨D,hc,hw,hD⟩ := separate nz
  refine ⟨D,?_⟩
  intro b ib zb r
  have hb : Rel X (X \ {x}) b := ⟨ib,zero_border zb⟩
  have H (s : ℚ) (e : Bounds X (X \ {x}) (b - s • v)) : D b = s := by
    have hs := pairing hc hw e
    rwa [map_sub,map_smul,hD,smul_eq_mul,mul_one,sub_eq_zero] at hs
  rw [germ_scalar T h0 iv hv hb r]
  refine ⟨H r,?_⟩
  intro e
  obtain ⟨w,iw,bw⟩ := localize hu isClosed_singleton (singleton_subset_iff.mpr hx) hb
  have hc0 : Core m univ (univ \ {(0 : F)}) := by
    rw [← compl_eq_univ_sdiff]
    exact (local_vector m d (0 : F)).2
  have h' := (patch_inverse T h0 iw).enlarge (subset_univ _) (sdiff_subset_sdiff_left (subset_univ _))
  obtain ⟨s,hs⟩ := Core.any hc0 ho hn h'
  have hg := (germ_test T h0 iw bw).mpr hs
  have hm := (germ_scalar T h0 iv hv hb s).mp hg
  rwa [← e,H s hm]

end
end Incidence
end

-- Weights

noncomputable section
namespace Incidence
open Module OMA.S_wp_hodge_conjecture Set TeamLoci
open Route04 Route04.PD Route04.MV Route04.Weighted Route04.Prism Cap
open scoped Classical Topology BigOperators
variable {n p : ℕ} {I J : Type}
abbrev ReadingMap (n p : ℕ) := C(HSpace n,HChartSpace p)
abbrev TopChain (n p : ℕ) := Chain (2*p) (HSpace n)
abbrev DegreeClass (p : ℕ) := Chain (2*p) (HChartSpace p)

def Readings (Y : Set (HSpace n)) (x : I → HSpace n) (π : I → ReadingMap n p)
    (o : DegreeClass p) (c : TopChain n p) (v : I → ℚ) : Prop :=
  ∀ i, Germ Y (x i) (π i) univ 0 c (v i • o)

def Weights [Fintype I] (Y : Set (HSpace n)) (x : I → HSpace n) (π : I → ReadingMap n p)
    (o : DegreeClass p) (L : Dual ℚ (TopChain n p)) (w : I → ℚ) : Prop :=
  (∃ c, ChainIn Y c ∧ IsCycle c ∧ Readings Y x π o c w) ∧
  ∀ c, ChainIn Y c → IsCycle c →
    ∀ v, Readings Y x π o c v → L c = ∑ i, w i * v i

def CarriesReadings (Y : Set (HSpace n)) (x : I → HSpace n) (π : I → ReadingMap n p)
    (Z : Set (HSpace n)) (y : J → HSpace n) (ρ : J → ReadingMap n p)
    (o : DegreeClass p) (L : Dual ℚ (TopChain n p)) (e : I ≃ J) : Prop :=
  ∀ c v, ChainIn Y c → IsCycle c → Readings Y x π o c v →
    ∃ b, ChainIn Z b ∧ IsCycle b ∧ Readings Z y ρ o b (v ∘ e.symm) ∧ L b = L c

variable {X Y Z : Set (HSpace n)} {x : I → HSpace n} {π : I → ReadingMap n p}
  {o : DegreeClass p} {L : Dual ℚ (TopChain n p)}
  {y : J → HSpace n} {ρ : J → ReadingMap n p}

def cycleSpace (Y : Set (HSpace n)) (p : ℕ) : Submodule ℚ (TopChain n p) :=
  { carrier := {c | Rel Y ∅ c}
    zero_mem' := ⟨nil _ _,supported (nil _ _)⟩
    add_mem' := by
      intro a b ha hb
      have hh := (show Rel Y ∅ a from ha).sub ((show Rel Y ∅ b from hb).scale (-1))
      change Rel Y ∅ (a+b)
      simpa using hh
    smul_mem' := fun r _ h => Rel.scale r h }

lemma cycle_mem {c : TopChain n p} : c ∈ cycleSpace Y p ↔ ChainIn Y c ∧ IsCycle c :=
  Rel.iff_empty

lemma readings_linear (h : ∀ i, DegreeChart Y (x i) (π i))
    (ho : Rel univ (univ \ {0}) o) (hn : ¬Bounds univ (univ \ {0}) o) :
    ∃ d : TopChain n p →ₗ[ℚ] (I → ℚ), ∀ c, ChainIn Y c → IsCycle c →
      ∀ v, Readings Y x π o c v ↔ d c = v := by
  have hd : finrank ℝ (HChartSpace p) = 2*p := by
    simp [HChartSpace,finrank_pi_fintype,Complex.finrank_real_complex,mul_comm]
  choose D hD using fun i => degree_functional (h i) hd ho hn
  refine ⟨LinearMap.pi D,fun c ic zc v => ?_⟩
  exact ⟨fun r => funext fun i => (hD i c ic zc _).mp (r i),
    fun r i => (hD i c ic zc _).mpr (congrFun r i)⟩

lemma weights_exist [Fintype I] {H : RowsAt n p} {r : Vec p}
    (hy : ProjAlg n Y) (ha : Avoids Y H) (hr : r ≠ 0)
    (hs : ∀ z ∈ reps Y, linearProj H z = r → ∃ i, x i = projPt z)
    (h : ∀ i, DegreeChart Y (x i) (π i))
    (ho : Rel univ (univ \ {0}) o) (hn : ¬Bounds univ (univ \ {0}) o)
    (hl : Cocy X L) (hyx : Y ⊆ X) : ∃ w, Weights Y x π o L w := by
  obtain ⟨D,hD⟩ := readings_linear h ho hn
  let S := cycleSpace Y p
  have hk : ∀ c : S, D c = 0 → L c = 0 := by
    intro c hd
    obtain ⟨ic,zc⟩ := cycle_mem.mp c.property
    have hm := (hD _ ic zc _).mpr hd
    have ff : Fills Y c.val := by
      apply detect_fiber hy ha hr ic zc
      intro z hz he
      obtain ⟨i,hi⟩ := hs z hz he
      rw [← hi]
      apply germ_zero (h i) ic zc
      simpa only [Pi.zero_apply,zero_smul] using hm i
    obtain ⟨b,ib,eb⟩ := ff
    rw [← eb]
    exact hl b (enlarge ib hyx)
  obtain ⟨a,he⟩ := weights_linear (D.domRestrict S) (L.domRestrict S) hk
  obtain ⟨ia,za⟩ := cycle_mem.mp a.property
  refine ⟨D a,⟨a.val,ia,za,(hD _ ia za _).mpr rfl⟩,?_⟩
  intro b ib zb v hv
  rw [← (hD b ib zb v).mp hv]
  exact he ⟨b,cycle_mem.mpr ⟨ib,zb⟩⟩

lemma Weights.invariant [Fintype I] [Fintype J] {w : I → ℚ} {w' : J → ℚ} {e : I ≃ J}
    (h : Weights Y x π o L w) (h' : Weights Z y ρ o L w')
    (f : CarriesReadings Y x π Z y ρ o L e) (g : CarriesReadings Z y ρ Y x π o L e.symm) :
    ∀ i, w i = w' (e i) := by
  obtain ⟨a,ia,za,ha⟩ := h.1
  obtain ⟨b,ib,zb,hb⟩ := h'.1
  obtain ⟨a',ia',za',ha',ea⟩ := f a _ ia za ha
  obtain ⟨b',ib',zb',hb',eb⟩ := g b _ ib zb hb
  have r1 : ∑ i, w' (e i) * w i = ∑ i, w i * w i := by
    rw [h'.2 a' ia' za' _ ha',h.2 a ia za _ ha,← Equiv.sum_comp e] at ea
    simpa using ea
  have r2 : ∑ i, w i * w' (e i) = ∑ i, w' (e i) * w' (e i) := by
    rw [h.2 b' ib' zb' _ hb',h'.2 b ib zb _ hb,← Equiv.sum_comp e fun j => w' j * w' j] at eb
    exact eb
  have hz : (fun i => w i - w' (e i)) = 0 := by
    apply sum_sq_zero
    simp only [sub_mul,mul_sub,Finset.sum_sub_distrib,r1,r2]
    ring
  exact fun i => sub_eq_zero.mp (congrFun hz i)

end Incidence
end

-- Uniform control of local degrees under transport

noncomputable section
namespace Incidence.Cap
open OMA.S_wp_hodge_conjecture Module Set Metric
open Route04 Route04.Prism Route04.Weighted Route04.MV Route04.PD Route04.Flags
open HodgePair.Rel TeamProjective
open scoped Classical BigOperators Topology

section
variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T] [T1Space S]
  {j : ℕ} {W U : Set S} {x : S} {u : C(S,T)} {Z : Set T} {z : T}
  {w a : Chain j S} {o : Chain j T}

lemma Germ.read_on (h : Germ W x u Z z w o) (hu : MapsTo u W Z)
    (ho : Opened W U) (hx : x ∈ U) (hi : ∀ y ∈ U, u y = z → y = x)
    (ha : ChainIn U a) (hba : Bounds W (W \ {x}) (w-a)) :
    Bounds Z (Z \ {z}) (act j u a-o) := by
  obtain ⟨D,hD,hxD,hDi,v,hv,hbv,he⟩ := h
  have hd : Opened D (D ∩ U) := by
    obtain ⟨A,hA,rfl⟩ := ho
    exact ⟨A,hA,Subset.antisymm (fun _ h => ⟨h.1,h.2.2⟩) (fun _ h => ⟨h.1,hD.sub h.1,h.2⟩)⟩
  obtain ⟨c,hc,hbc⟩ := narrow hd ⟨hxD,hx⟩ hv
  have hread : Bounds Z (Z \ {z}) (act j u c-o) := by
    have h' := hbc.symm.act (hu.mono_left hD.sub) (show MapsTo u (D \ {x}) (Z \ {z}) from
      fun y hy => ⟨hu (hD.sub hy.1),fun hz => hy.2 (hDi _ hy.1 hz)⟩)
    rw [map_sub] at h'
    exact h'.trans he
  have ha' := hba.symm.trans (hbv.trans (hbc.mono hD.sub (sdiff_subset_sdiff_left hD.sub)))
  have hm := diff_bounds ho isClosed_singleton (singleton_subset_iff.mpr hx)
    (minus ha (enlarge hc.inside inter_subset_right)) ha'
  have h' := hm.act (hu.mono_left ho.sub) (show MapsTo u (U \ {x}) (Z \ {z}) from
    fun y hy => ⟨hu (ho.sub hy.1),fun h => hy.2 (hi _ hy.1 h)⟩)
  rw [map_sub] at h'
  exact h'.trans hread

end

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {j : ℕ}
  {X U : Set E} {c : Chain j E}

lemma graph_near (u v : C(E,F)) (h : Rel X U c) (hsub : U ⊆ X)
    {ε : ℝ} (he : 0 < ε) (hfar : ∀ z ∈ U, ε ≤ ‖u z‖)
    (hnear : ∀ z ∈ U, dist (v z) (u z) < ε) :
    Bounds univ (univ \ {(0:F)}) (act j v c - act j u c) := by
  let A := box X F
  let D := {a : E × F | a.1 ∈ U ∧ a.2 ∈ ball (u a.1) ε}
  let i := (ContinuousMap.id E).prodMk u
  let k := (ContinuousMap.id E).prodMk v
  let r := k.comp (base E F)
  let p := fiber E F
  have hD : D ⊆ A := fun _ ha => ⟨hsub ha.1,mem_univ _⟩
  have hi : MapsTo i X A := fun _ ha => ⟨ha,mem_univ _⟩
  have hid : MapsTo i U D := fun _ ha => ⟨ha,mem_ball_self he⟩
  have hfst (t : ℝ) (a : E × F) : ((1-t) • a + t • r a).1 = a.1 := by
    change (1-t) • a.1 + t • a.1 = a.1
    rw [← add_smul,sub_add_cancel,one_smul]
  have hs (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (a : E × F) (ha : a ∈ D) :
      (1-t) • a + t • r a ∈ D := by
    refine ⟨(hfst t a).symm ▸ ha.1,?_⟩
    rw [hfst]
    exact convex_ball _ _ ha.2 (mem_ball.mpr (hnear _ ha.1))
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  have hl := straight r hD (h.act hi hid)
    (fun t _ a ha => ⟨(hfst t a).symm ▸ ha.1,mem_univ _⟩) hs
  have hp : MapsTo p D (univ \ {(0:F)}) := by
    intro a ha
    refine ⟨mem_univ _,fun hz => ?_⟩
    have ht := mem_ball.mp ha.2
    rw [show a.2 = 0 from hz,dist_zero_left] at ht
    exact (hfar a.1 ha.1).not_gt ht
  rw [act_comp i r k (fun _ _ => rfl) h.inside] at hl
  have hb := hl.symm.act (fun _ _ => mem_univ _) hp
  rw [map_sub,act_comp k p v (fun _ _ => rfl) h.inside,
    act_comp i p u (fun _ _ => rfl) h.inside] at hb
  exact hb

end
end Incidence.Cap
end

noncomputable section
namespace Incidence.Cap
open OMA.S_wp_hodge_conjecture Module Set Metric
open Route04 Route04.Prism Route04.Weighted Route04.MV Route04.PD
open scoped Classical BigOperators Topology

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {j : ℕ} {Y Y' : Set E} {x x' x₀ : E} {π : C(E,F)}
  {r r' : F} {ρ ε : ℝ} {k : C(E,E)} {c : Chain j E} {o : Chain j F}

def Site (Y : Set E) (x : E) (π : C(E,F)) (r : F) (x₀ : E) (ρ ε : ℝ) : Prop :=
  x ∈ Y ∧ dist x x₀ < ρ/2 ∧ π x = r ∧
    (∀ y ∈ Y, dist y x₀ < 3*ρ → π y = r → y=x) ∧
    ∀ y ∈ Y, ρ ≤ dist y x₀ → dist y x₀ ≤ 2*ρ → ε ≤ dist (π y) r

lemma Site.patch (h : Site Y x π r x₀ ρ ε) (hρ : 0 < ρ) :
    Opened Y (Y ∩ ball x₀ (3*ρ)) ∧ x ∈ Y ∩ ball x₀ (3*ρ) ∧
      ∀ y ∈ Y ∩ ball x₀ (3*ρ), (π - ContinuousMap.const E r) y = 0 → y = x := by
  refine ⟨⟨_,isOpen_ball,rfl⟩,⟨h.1,mem_ball.mpr (by linarith [h.2.1])⟩,?_⟩
  exact fun y hy he => h.2.2.2.1 y hy.1 (mem_ball.mp hy.2) (sub_eq_zero.mp he)

lemma site_cut (hρ : 0 < ρ) (x₀ : E) (hc : ChainIn Y c) (zc : IsCycle c) :
    ∃ v, Rel (Y ∩ ball x₀ (2*ρ)) ((Y \ closedBall x₀ ρ) ∩ (Y ∩ ball x₀ (2*ρ))) v ∧
      Bounds Y (Y \ closedBall x₀ ρ) (c-v) := by
  apply excise_rep (Opened.diff isClosed_closedBall Y) ⟨_,isOpen_ball,rfl⟩ _ ⟨hc,zero_border zc⟩
  intro y hy
  by_cases he : y ∈ closedBall x₀ ρ
  · exact Or.inr ⟨hy,mem_ball.mpr (by linarith [mem_closedBall.mp he])⟩
  exact Or.inl ⟨hy,he⟩

lemma site_near (hk : MapsTo k Y Y') (h : ∀ y ∈ Y, dist y (k y) < ρ/2) (hρ : 0 < ρ)
    (x₀ : E) :
    MapsTo k (Y ∩ ball x₀ (2*ρ)) (Y' ∩ ball x₀ (3*ρ)) := by
  intro y hy
  have he := h y hy.1
  rw [dist_comm] at he
  exact ⟨hk hy.1,mem_ball.mpr (by linarith [dist_triangle (k y) y x₀,mem_ball.mp hy.2])⟩

lemma site_away (hk : MapsTo k Y Y') (h : ∀ y ∈ Y, dist y (k y) < ρ/2)
    (hx : dist x' x₀ < ρ/2) : MapsTo k (Y \ closedBall x₀ ρ) (Y' \ {x'}) := by
  intro y hy
  refine ⟨hk hy.1,fun he => hy.2 (mem_closedBall.mpr ?_)⟩
  have hn := h y hy.1
  rw [show k y = x' from he] at hn
  linarith [dist_triangle y x' x₀]

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma site_transport (hρ : 0 < ρ) (he : 0 < ε) (hk : MapsTo k Y Y')
    (hd : ∀ y ∈ Y, dist y (k y) < ρ/2)
    (hπ : ∀ y ∈ Y, dist (π (k y) - r') (π y - r) < ε)
    (hs : Site Y x π r x₀ ρ ε) (ht : Site Y' x' π r' x₀ ρ ε)
    (hc : ChainIn Y c) (zc : IsCycle c)
    (h : Germ Y x (π - ContinuousMap.const E r) univ 0 c o) :
    Germ Y' x' (π - ContinuousMap.const E r') univ 0 (act j k c) o := by
  obtain ⟨v,hv,hb⟩ := site_cut hρ x₀ hc zc
  obtain ⟨hU,hx,hi⟩ := hs.patch hρ
  obtain ⟨hU',hx',hi'⟩ := ht.patch hρ
  have h1 := site_near hk hd hρ x₀
  have h2 := site_away hk hd ht.2.1
  have hact := hv.act h1 (show MapsTo k ((Y \ closedBall x₀ ρ) ∩ (Y ∩ ball x₀ (2*ρ)))
      ((Y' ∩ ball x₀ (3*ρ)) \ {x'}) from fun _ h => ⟨h1 h.2,(h2 h.1).2⟩)
  have hb' := hb.act hk h2
  rw [map_sub] at hb'
  refine ⟨_,hU',hx',hi',_,hact,hb',?_⟩
  let u := π - ContinuousMap.const E r
  let u' := π - ContinuousMap.const E r'
  have hsub : Y ∩ ball x₀ (2*ρ) ⊆ Y ∩ ball x₀ (3*ρ) :=
    inter_subset_inter_right _ (ball_subset_ball (by linarith))
  have hbsub : Y \ closedBall x₀ ρ ⊆ Y \ {x} :=
    sdiff_subset_sdiff_right (singleton_subset_iff.mpr (mem_closedBall.mpr (by linarith [hs.2.1])))
  have hread := h.read_on (fun _ _ => mem_univ _) hU hx hi (enlarge hv.inside hsub)
    (hb.mono Subset.rfl hbsub)
  have hfar : ∀ y ∈ (Y \ closedBall x₀ ρ) ∩ (Y ∩ ball x₀ (2*ρ)), ε ≤ ‖u y‖ := by
    intro y hy
    have hy' := not_le.mp (mt mem_closedBall.mpr hy.1.2)
    change ε ≤ ‖π y - r‖
    rw [← dist_eq_norm]
    exact hs.2.2.2.2 y hy.1.1 hy'.le (mem_ball.mp hy.2.2).le
  have hg := graph_near u (u'.comp k) hv inter_subset_right he hfar (fun y h => hπ y h.1.1)
  rw [act_comp k u' (u'.comp k) (fun _ _ => rfl) hv.inside]
  exact hg.trans hread

end Incidence.Cap
end

noncomputable section
namespace Incidence.Cap
open OMA.S_wp_hodge_conjecture Module Set Metric
open Route04 Route04.Prism Route04.Weighted Route04.MV Route04.PD
open HodgePair.Rel TeamProjective
open scoped Classical BigOperators Topology

variable {n : ℕ} {X : Set (HSpace n)}

lemma fills_radius (hX : ProjAlg n X) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Y ⊆ X, ∀ k : C(HSpace n,HSpace n),
      MapsTo k Y X → (∀ y ∈ Y, dist y (k y) < δ) →
      ∀ (j : ℕ) (c : Chain j (HSpace n)), ChainIn Y c → IsCycle c →
        Fills X (c - act j k c) := by
  obtain ⟨U,r,ho,hx,hfix,hr⟩ := projector_retracts hX
  obtain ⟨δ,hd,hδ⟩ := (isCompact_of_projAlg hX).exists_thickening_subset_open ho hx
  refine ⟨δ,hd,?_⟩
  intro Y hy k hk hne j c hc zc
  let H : ℝ × HSpace n → HSpace n :=
    fun w => r ((1-clip01 w.1) • w.2 + clip01 w.1 • k w.2)
  have ch : Continuous H := by unfold H clip01; fun_prop
  have h0 (x) (h : x ∈ Y) : H (0,x) = x := by simp [H,clip01,hfix _ (hy h)]
  have h1 (x) (h : x ∈ Y) : H (1,x) = k x := by simp [H,clip01,hfix _ (hk h)]
  have ht (t : ℝ) (x) (h : x ∈ Y) : H (t,x) ∈ X := by
    apply hr
    apply hδ
    apply mem_thickening_iff.mpr
    refine ⟨k x,hk h,?_⟩
    exact convex_ball (k x) δ (mem_ball.mpr (hne _ h)) (mem_ball_self hd)
      (sub_nonneg.mpr (in01 t).2) (in01 t).1 (sub_add_cancel _ _)
  obtain ⟨d,h,he⟩ := graph_prism (ContinuousMap.id _) k H
    (fun _ _ _ => ch.continuousAt) h0 h1 ht hc zc
  rw [act_id] at he
  exact ⟨_,h,he⟩

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {ρ ε : ℝ}

theorem germ_radius (hX : ProjAlg n X) (π : C(HSpace n,F)) (x₀ : HSpace n)
    (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Y ⊆ X, ∀ Y' ⊆ X, ∀ k : C(HSpace n,HSpace n),
      MapsTo k Y Y' → (∀ y ∈ Y, dist y (k y) < δ) →
      ∀ (x x' : HSpace n) (r r' : F), Site Y x π r x₀ ρ ε → Site Y' x' π r' x₀ ρ ε →
        dist r r' < δ →
      ∀ (j : ℕ) (c : Chain j (HSpace n)), ChainIn Y c → IsCycle c →
        ChainIn Y' (act j k c) ∧ IsCycle (act j k c) ∧ Fills X (c - act j k c) ∧
          ∀ o : Chain j F, Germ Y x (π - ContinuousMap.const _ r) univ 0 c o →
            Germ Y' x' (π - ContinuousMap.const _ r') univ 0 (act j k c) o := by
  obtain ⟨a,ha,hfill⟩ := fills_radius hX
  obtain ⟨b,hb,hb'⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_of_projAlg hX).uniformContinuousOn_of_continuous π.continuous.continuousOn)
    (ε/2) (half_pos hε)
  refine ⟨min (min a b) (min (ρ/2) (ε/2)),by positivity,?_⟩
  intro Y hy Y' hy' k hk hne x x' r r' hs ht hrr j c hc zc
  have ha' (y) (h : y ∈ Y) := lt_min_iff.mp (lt_min_iff.mp (hne y h)).1
  have hρ' (y) (h : y ∈ Y) := (lt_min_iff.mp (lt_min_iff.mp (hne y h)).2).1
  have hπ (y) (h : y ∈ Y) : dist (π (k y)-r') (π y-r) < ε := by
    have h1 := hb' y (hy h) _ (hy' (hk h)) (ha' y h).2
    have h2 := (lt_min_iff.mp (lt_min_iff.mp hrr).2).2
    rw [dist_comm] at h1 h2
    exact (dist_sub_sub_le _ _ _ _).trans_lt (by linarith)
  refine ⟨act_in hk hc,act_cycle k zc,hfill _ hy _ (fun _ h => hy' (hk h))
    (fun y h => (ha' y h).1) j c hc zc,fun _ h => ?_⟩
  exact site_transport hρ hε hk hρ' hπ hs ht hc zc h

theorem germ_radius_zero (hX : ProjAlg n X) (π : C(HSpace n,F)) (x₀ : HSpace n)
    (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Y ⊆ X, ∀ Y' ⊆ X, ∀ k : C(HSpace n,HSpace n),
      MapsTo k Y Y' → (∀ y ∈ Y, dist y (k y) < δ) →
      ∀ x x' : HSpace n, Site Y x π 0 x₀ ρ ε → Site Y' x' π 0 x₀ ρ ε →
      ∀ (j : ℕ) (c : Chain j (HSpace n)), ChainIn Y c → IsCycle c →
        ChainIn Y' (act j k c) ∧ IsCycle (act j k c) ∧ Fills X (c - act j k c) ∧
          ∀ o : Chain j F, Germ Y x π univ 0 c o → Germ Y' x' π univ 0 (act j k c) o := by
  obtain ⟨δ,hδ,hh⟩ := germ_radius hX π x₀ hρ hε
  refine ⟨δ,hδ,fun Y hy Y' hy' k hk hd x x' hs ht => ?_⟩
  simpa only [ContinuousMap.const_zero,sub_zero] using
    hh Y hy Y' hy' k hk hd x x' 0 0 hs ht (by rwa [dist_self])

end Incidence.Cap
end

-- FamilyProof

noncomputable section
namespace Incidence.Cap
open OMA.S_wp_hodge_conjecture Module Set Metric Filter
open Route04 Route04.Prism Route04.Weighted Route04.MV Route04.PD
open scoped Classical BigOperators Topology

section
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] [T1Space E]
  {j : ℕ} {Y : Set E} {x : E} {u v : C(E,F)} {z : F} {c : Chain j E} {o : Chain j F}

lemma Germ.congr_near (h : Germ Y x u univ z c o)
    (he : ∀ᶠ y in 𝓝 x, u y = v y) : Germ Y x v univ z c o := by
  have h' := h
  obtain ⟨U,ho,hx,hi,a,ha,hca,_⟩ := h
  obtain ⟨V,hV,hV',hx'⟩ := mem_nhds_iff.mp he
  have ho' : Opened Y (U ∩ V) := by
    obtain ⟨W,hW,rfl⟩ := ho
    exact ⟨_,hW.inter hV',inter_assoc _ _ _⟩
  have hu : Opened U (U ∩ V) := ⟨_,hV',rfl⟩
  obtain ⟨w,hw,haw⟩ := narrow hu ⟨hx,hx'⟩ ha
  have hcw := hca.trans (haw.mono ho.sub (sdiff_subset_sdiff_left ho.sub))
  refine ⟨_,ho',⟨hx,hx'⟩,fun y hy e => hi _ hy.1 ((hV hy.2 : u y = v y).trans e),w,hw,hcw,?_⟩
  rw [act_agree (g := v) (π := u) (fun y hy => (hV hy.2 : u y = v y).symm) hw.inside]
  exact h'.read_on (fun _ _ => mem_univ _) ho hx hi (enlarge hw.inside inter_subset_left) hcw
end

variable {T E F : Type} [TopologicalSpace T] [NormedAddCommGroup E] [NormedAddCommGroup F]
  {t : T} {Y : T → Set E} {x : T → E} {π : C(E,F)} {ψ : E → F} {r : T → F}

lemma uniform_annulus (hY : IsCompact (Y t))
    (hU : ∀ U, IsOpen U → Y t ⊆ U → ∀ᶠ v in 𝓝 t, Y v ⊆ U)
    (hr : ContinuousAt r t) {x₀ : E} {ρ : ℝ} (hp : 0 < ρ)
    (hi : ∀ y ∈ Y t, dist y x₀ < 3*ρ → π y = r t → y = x₀) :
    ∃ ε > 0, ∀ᶠ v in 𝓝 t, ∀ y ∈ Y v, ρ ≤ dist y x₀ → dist y x₀ ≤ 2*ρ →
      ε ≤ dist (π y) (r v) := by
  let A := closedBall x₀ (2*ρ) ∩ (ball x₀ ρ)ᶜ
  have hA : IsClosed A := isClosed_closedBall.inter isOpen_ball.isClosed_compl
  have hm : r t ∈ (π '' (Y t ∩ A))ᶜ := by
    rintro ⟨y,⟨hy,hu,hl⟩,he⟩
    exact hl ((hi y hy (by linarith [mem_closedBall.mp hu]) he).symm ▸ mem_ball_self hp)
  obtain ⟨d,hd,hb⟩ := nhds_basis_closedBall.mem_iff.mp
    (((hY.inter_right hA).image π.continuous).isClosed.isOpen_compl.mem_nhds hm)
  have hu := hU _ (hA.inter (isClosed_closedBall.preimage π.continuous :
      IsClosed (π ⁻¹' closedBall (r t) d))).isOpen_compl
    (fun y hy hy' => hb hy'.2 ⟨y,⟨hy,hy'.1⟩,rfl⟩)
  refine ⟨d/2,half_pos hd,?_⟩
  filter_upwards [hu, Metric.tendsto_nhds.mp hr (d/2) (half_pos hd)] with v hv hv' y hy hl hu
  by_contra! he
  exact hv hy ⟨⟨mem_closedBall.mpr hu,fun h => hl.not_gt (mem_ball.mp h)⟩,
    mem_closedBall.mpr (by linarith [dist_triangle (π y) (r v) (r t)])⟩

lemma site_family (hY : IsCompact (Y t))
    (hU : ∀ U, IsOpen U → Y t ⊆ U → ∀ᶠ v in 𝓝 t, Y v ⊆ U)
    (hr : ContinuousAt r t) (hx : ContinuousAt x t)
    (hxY : ∀ᶠ v in 𝓝 t, x v ∈ Y v ∧ ψ (x v) = r v)
    (hπ : ∀ᶠ y in 𝓝 (x t), π y = ψ y)
    (hi : ∃ V ∈ 𝓝 (x t), ∀ᶠ v in 𝓝 t, InjOn ψ (Y v ∩ V)) :
    ∃ ρ > 0, ∃ ε > 0, ∀ᶠ v in 𝓝 t, Site (Y v) (x v) π (r v) (x t) ρ ε := by
  obtain ⟨V,hV,hin⟩ := hi
  obtain ⟨a,ha,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hV hπ)
  let ρ := a/3
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hu (y) (hy : dist y (x t) < 3*ρ) : y ∈ V ∧ π y = ψ y :=
    hs (mem_ball.mpr (by unfold ρ at hy; linarith))
  have hloc : ∀ᶠ v in 𝓝 t, x v ∈ Y v ∧ dist (x v) (x t) < ρ/2 ∧ π (x v) = r v ∧
      ∀ y ∈ Y v, dist y (x t) < 3*ρ → π y = r v → y = x v := by
    filter_upwards [hxY,hin,Metric.tendsto_nhds.mp hx (ρ/2) (half_pos hρ)] with v hv hvi hv'
    have hvx := hu (x v) (by linarith)
    refine ⟨hv.1,hv',hvx.2.trans hv.2,fun y hy hd he => ?_⟩
    exact hvi ⟨hy,(hu y hd).1⟩ ⟨hv.1,hvx.1⟩ ((hu y hd).2.symm.trans (he.trans hv.2.symm))
  obtain ⟨ε,he,hg⟩ := uniform_annulus hY hU hr hρ hloc.self_of_nhds.2.2.2
  refine ⟨ρ,hρ,ε,he,?_⟩
  filter_upwards [hloc,hg] with v hv hg'
  exact ⟨hv.1,hv.2.1,hv.2.2.1,hv.2.2.2,hg'⟩

end Incidence.Cap
end

noncomputable section
namespace Incidence.Cap
open OMA.S_wp_hodge_conjecture Module Set Metric Filter
open Route04 Route04.Prism Route04.Weighted Route04.MV Route04.PD
open scoped Classical BigOperators Topology

variable {n p : ℕ} {T I J : Type} [TopologicalSpace T] {δ : ℝ}
  {X A B : Set (HSpace n)} {x y : HSpace n} {u v : ReadingMap n p}

def Transit (δ : ℝ) (A : Set (HSpace n)) (x : HSpace n) (u : ReadingMap n p)
    (B : Set (HSpace n)) (y : HSpace n) (v : ReadingMap n p) : Prop :=
  ∀ k : C(HSpace n,HSpace n), MapsTo k A B → (∀ z ∈ A, dist z (k z) < δ) →
    ∀ c : TopChain n p, ChainIn A c → IsCycle c →
    ∀ o : DegreeClass p, Germ A x u univ 0 c o → Germ B y v univ 0 (act (2*p) k c) o

lemma Transit.congr (h : Transit δ A x u B y v) {u' v' : ReadingMap n p}
    (hu : ∀ᶠ z in 𝓝 x, u z = u' z) (hv : ∀ᶠ z in 𝓝 y, v z = v' z) :
    Transit δ A x u' B y v' := by
  intro k hk hd c hc zc o ho
  exact (h k hk hd c hc zc o (ho.congr_near (hu.mono fun _ he => he.symm))).congr_near hv

lemma carries_of_transit {x : I → HSpace n} {y : J → HSpace n}
    {u : I → ReadingMap n p} {v : J → ReadingMap n p} {e : I ≃ J}
    (ht : ∀ i, Transit δ A (x i) (u i) B (y (e i)) (v (e i)))
    {k : C(HSpace n,HSpace n)} (hk : MapsTo k A B) (hd : ∀ z ∈ A, dist z (k z) < δ)
    (hf : ∀ c : TopChain n p, ChainIn A c → IsCycle c → Fills X (c - act (2*p) k c))
    (o : DegreeClass p) (L : Dual ℚ (TopChain n p))
    (hL : ∀ c, ChainIn X c → L (boundary (2*p) c) = 0) :
    CarriesReadings A x u B y v o L e := by
  intro c w hc zc h
  refine ⟨_,act_in hk hc,act_cycle k zc,?_,?_⟩
  · intro j
    have g := ht (e.symm j) k hk hd c hc zc _ (h _)
    rw [e.apply_symm_apply] at g
    exact g
  obtain ⟨b,hb,he⟩ := hf _ hc zc
  have h0 := hL _ hb
  rw [he,map_sub] at h0
  exact (sub_eq_zero.mp h0).symm

variable {t : T} {Y : T → Set (HSpace n)} {a : T → HSpace n} {π : ReadingMap n p}
  {ψ : HSpace n → HChartSpace p} {r : T → HChartSpace p}

lemma transit_family (hX : ProjAlg n X) (hY : IsCompact (Y t))
    (hsub : ∀ᶠ v in 𝓝 t, Y v ⊆ X)
    (hU : ∀ U, IsOpen U → Y t ⊆ U → ∀ᶠ v in 𝓝 t, Y v ⊆ U)
    (hr : ContinuousAt r t) (hx : ContinuousAt a t)
    (hxY : ∀ᶠ v in 𝓝 t, a v ∈ Y v ∧ ψ (a v) = r v)
    (hπ : ∀ᶠ y in 𝓝 (a t), π y = ψ y)
    (hi : ∃ V ∈ 𝓝 (a t), ∀ᶠ v in 𝓝 t, InjOn ψ (Y v ∩ V)) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᶠ s in 𝓝 t, ∀ u v : ReadingMap n p,
      (∀ᶠ z in 𝓝 (a t), u z = ψ z - r t) → (∀ᶠ z in 𝓝 (a s), v z = ψ z - r s) →
      Transit d (Y t) (a t) u (Y s) (a s) v ∧ Transit d (Y s) (a s) v (Y t) (a t) u := by
  obtain ⟨ρ,hρ,ε,hε,hs⟩ := site_family hY hU hr hx hxY hπ hi
  obtain ⟨b,hb,hb'⟩ := germ_radius hX π (a t) hρ hε
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hb)]
    with d hd
  filter_upwards [hs,hsub,Metric.tendsto_nhds.mp hr b hb,hx.eventually hπ.eventually_nhds]
    with s hss hsy hdr hπ' u v hu hv
  let f := π - ContinuousMap.const _ (r t)
  let g := π - ContinuousMap.const _ (r s)
  have hf : ∀ᶠ z in 𝓝 (a t), f z = u z := by
    filter_upwards [hπ,hu] with z h1 h2
    exact (congrArg (· - r t) h1).trans h2.symm
  have hg : ∀ᶠ z in 𝓝 (a s), g z = v z := by
    filter_upwards [hπ',hv] with z h1 h2
    exact (congrArg (· - r s) h1).trans h2.symm
  constructor
  · apply Transit.congr _ hf hg
    intro k hk hn c hc zc
    exact (hb' _ hsub.self_of_nhds _ hsy k hk (fun _ h => (hn _ h).trans hd) _ _ _ _
      hs.self_of_nhds hss ((dist_comm _ _).trans_lt hdr) _ c hc zc).2.2.2
  · apply Transit.congr _ hg hf
    intro k hk hn c hc zc
    exact (hb' _ hsy _ hsub.self_of_nhds k hk (fun _ h => (hn _ h).trans hd) _ _ _ _
      hss hs.self_of_nhds hdr _ c hc zc).2.2.2

end Incidence.Cap
end

noncomputable section
namespace Incidence.Cap
open OMA.S_wp_hodge_conjecture Module Set Metric Filter
open Route04 Route04.Prism Route04.Weighted Route04.MV Route04.PD
open scoped Classical BigOperators Topology

variable {n p : ℕ} {T I : Type} [TopologicalSpace T] [Finite I]
  {t : T} {X : Set (HSpace n)} {Y : T → Set (HSpace n)}
  {x : T → I → HSpace n} {u : I → ReadingMap n p}
  {ψ : HSpace n → HChartSpace p} {r : T → HChartSpace p}

theorem family_radius (hX : ProjAlg n X) (hY : IsCompact (Y t))
    (hsub : ∀ᶠ v in 𝓝 t, Y v ⊆ X)
    (hU : ∀ U, IsOpen U → Y t ⊆ U → ∀ᶠ v in 𝓝 t, Y v ⊆ U)
    (hr : ContinuousAt r t) (hx : ∀ i, ContinuousAt (fun v => x v i) t)
    (hxY : ∀ i, ∀ᶠ v in 𝓝 t, x v i ∈ Y v ∧ ψ (x v i) = r v)
    (hi : ∀ i, ∃ V ∈ 𝓝 (x t i), ∀ᶠ v in 𝓝 t, InjOn ψ (Y v ∩ V))
    (hu : ∀ i, ∀ᶠ z in 𝓝 (x t i), u i z = ψ z - r t)
    (o : DegreeClass p) (L : Dual ℚ (TopChain n p))
    (hL : ∀ c, ChainIn X c → L (boundary (2*p) c) = 0) :
    ∃ δ > 0, ∀ᶠ s in 𝓝 t, ∀ k k' : C(HSpace n,HSpace n),
      MapsTo k (Y t) (Y s) → (∀ z ∈ Y t, dist z (k z) < δ) →
      MapsTo k' (Y s) (Y t) → (∀ z ∈ Y s, dist z (k' z) < δ) →
      ∀ {J : Type} (e : I ≃ J) (v : J → ReadingMap n p),
      (∀ i, ∀ᶠ z in 𝓝 (x s i), v (e i) z = ψ z - r s) →
      CarriesReadings (Y t) (x t) u (Y s) (x s ∘ e.symm) v o L e ∧
      CarriesReadings (Y s) (x s ∘ e.symm) v (Y t) (x t) u o L e.symm := by
  let π := fun i => u i + ContinuousMap.const _ (r t)
  have hπ (i) : ∀ᶠ z in 𝓝 (x t i), π i z = ψ z := by
    filter_upwards [hu i] with z hz
    exact (congrArg (· + r t) hz).trans (sub_add_cancel _ _)
  obtain ⟨b,hb,hfill⟩ := fills_radius hX
  have he := eventually_all.mpr (fun i => transit_family hX hY hsub hU hr (hx i) (hxY i) (hπ i) (hi i))
  obtain ⟨δ,hh,hd,hb'⟩ := (he.and ((show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hb)))).exists
  refine ⟨δ,hd,?_⟩
  filter_upwards [hsub,eventually_all.mpr hh] with s hs he k k' hk hd hk' hd' J e v hv
  have ht (i : I) := he i (u i) (v (e i)) (hu i) (hv i)
  have hf := hfill _ hsub.self_of_nhds k (hk.mono_right hs)
    (fun z hz => (hd z hz).trans hb') (2*p)
  have hf' := hfill _ hs k' (hk'.mono_right hsub.self_of_nhds)
    (fun z hz => (hd' z hz).trans hb') (2*p)
  refine ⟨carries_of_transit ?_ hk hd hf o L hL,carries_of_transit ?_ hk' hd' hf' o L hL⟩
  · intro i
    rw [Function.comp_apply,e.symm_apply_apply]
    exact (ht i).1
  · intro j
    have h := (ht (e.symm j)).2
    rw [e.apply_symm_apply] at h
    exact h

theorem family_carries (hX : ProjAlg n X) (hY : IsCompact (Y t))
    (hsub : ∀ᶠ v in 𝓝 t, Y v ⊆ X)
    (hU : ∀ U, IsOpen U → Y t ⊆ U → ∀ᶠ v in 𝓝 t, Y v ⊆ U)
    (hr : ContinuousAt r t) (hx : ∀ i, ContinuousAt (fun v => x v i) t)
    (hxY : ∀ i, ∀ᶠ v in 𝓝 t, x v i ∈ Y v ∧ ψ (x v i) = r v)
    (hi : ∀ i, ∃ V ∈ 𝓝 (x t i), ∀ᶠ v in 𝓝 t, InjOn ψ (Y v ∩ V))
    (hu : ∀ i, ∀ᶠ z in 𝓝 (x t i), u i z = ψ z - r t)
    (hk : ∀ δ > 0, ∀ᶠ s in 𝓝 t, ∃ k : C(HSpace n,HSpace n),
      MapsTo k (Y t) (Y s) ∧ ∀ z ∈ Y t, dist z (k z) < δ)
    (hk' : ∀ δ > 0, ∀ᶠ s in 𝓝 t, ∃ k : C(HSpace n,HSpace n),
      MapsTo k (Y s) (Y t) ∧ ∀ z ∈ Y s, dist z (k z) < δ)
    (o : DegreeClass p) (L : Dual ℚ (TopChain n p))
    (hL : ∀ c, ChainIn X c → L (boundary (2*p) c) = 0) :
    ∀ᶠ s in 𝓝 t, ∀ {J : Type} (e : I ≃ J) (v : J → ReadingMap n p),
      (∀ i, ∀ᶠ z in 𝓝 (x s i), v (e i) z = ψ z - r s) →
      CarriesReadings (Y t) (x t) u (Y s) (x s ∘ e.symm) v o L e ∧
      CarriesReadings (Y s) (x s ∘ e.symm) v (Y t) (x t) u o L e.symm := by
  obtain ⟨δ,hd,hs⟩ := family_radius hX hY hsub hU hr hx hxY hi hu o L hL
  filter_upwards [hs,hk δ hd,hk' δ hd] with s h hm hm'
  obtain ⟨k,hk,hkd⟩ := hm
  obtain ⟨k',hk',hkd'⟩ := hm'
  exact h k k' hk hkd hk' hkd'

end Incidence.Cap
end

-- BoxedProof

noncomputable section
namespace Incidence.Cap
open OMA.S_wp_hodge_conjecture Module Set Metric Filter
open Route04 Route04.Prism Route04.Weighted Route04.MV Route04.PD Route04.Flags
open scoped Classical BigOperators Topology

variable {E F G : Type} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
  {j : ℕ} {W : Set E} {A : Set G} {x : E} {d : F} {y : G}
  {w : Chain j E} {c : Chain j F} {o : F → Chain j F}
  {π : E → F} {u : C(E,G)} {e : C(F,G)}

lemma punctured_embedding (hm : MapsTo e univ A) (he : Function.Injective e) (hd : e d = y) :
    MapsTo e (univ \ {d}) (A \ {y}) := by
  intro z hz
  exact ⟨hm hz.1,fun h => hz.2 (he ((show e z = y from h).trans hd.symm))⟩

lemma oriented_lift [T1Space E] (h : OrientedAt W π o x w)
    (hp : π x = d) (hm : MapsTo e univ A) (he : Function.Injective e) (hd : e d = y)
    (hu : ∀ᶠ a in 𝓝 x, a ∈ W → e (π a) = u a)
    (hc : Bounds univ (univ \ {d}) (c - o d)) :
    Germ W x u A y w (act j e c) := by
  obtain ⟨U,D,t,v,hv,hb,hg⟩ := h
  obtain ⟨V,hV,ho,hx⟩ := mem_nhds_iff.mp hu
  have hU : Opened U (U ∩ V) := ⟨_,ho,rfl⟩
  obtain ⟨a,ha,hva⟩ := narrow hU ⟨t.xu,hx⟩ hv
  have hwa := hb.trans (hva.mono t.ou.sub (sdiff_subset_sdiff_left t.ou.sub))
  have hag := (hva.act t.back t.away_g).mono (subset_univ _) (sdiff_subset_sdiff_left (subset_univ _))
  rw [map_sub] at hag
  have h1 := hag.symm.trans hg
  rw [hp] at h1
  have h2 := (h1.trans hc.symm).act hm (punctured_embedding hm he hd)
  have ha' (z) (hz : z ∈ U ∩ V) : e (t.g z) = u z := by
    rw [t.agree hz.1]
    exact hV hz.2 (t.ou.sub hz.1)
  rw [map_sub,act_comp t.g e u ha' ha.inside] at h2
  refine ⟨_,opened_trans t.ou hU,⟨t.xu,hx⟩,?_,a,ha,hwa,h2⟩
  intro z hz hz'
  have ez : t.g z = d := he ((ha' _ hz).trans (hz'.trans hd.symm))
  rw [← t.right z hz.1,ez,← hp,t.forward_center]

end Incidence.Cap
end

noncomputable section
namespace Incidence.Cap
open OMA.S_wp_hodge_conjecture Module Set Metric Filter
open Route04 Route04.Prism Route04.Weighted Route04.MV Route04.PD Route04.Flags
open scoped Classical BigOperators Topology

variable {F G : Type} [MetricSpace F] [MetricSpace G] [TietzeExtension.{0,0} F]
  {j : ℕ} {A : Set G} {d : F} {y : G} {e : C(F,G)} {o : F → Chain j F}

lemma embed_orientation (ho : Orienting o) (hn : ¬ Bounds univ (univ \ {d}) (o d))
    (hm : MapsTo e univ A) (hd : e d = y)
    (p : G → F) (hl : Function.LeftInverse p e)
    (hp : ∀ᶠ z in 𝓝 y, ContinuousAt p z ∧ (z ∈ A → e (p z) = z)) :
    ∃ c, Bounds univ (univ \ {d}) (c - o d) ∧ Rel A (A \ {y}) (act j e c) ∧
      ¬ Bounds A (A \ {y}) (act j e c) := by
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp hp
  obtain ⟨g,hg⟩ := extend_map isClosed_closedBall
    (show ContinuousOn p (closedBall y r) from fun _ h => (hb h).1.continuousWithinAt)
  let U := A ∩ ball y r
  let D := e ⁻¹' ball y r
  have hy : y ∈ U := ⟨hd ▸ hm (mem_univ d),mem_ball_self hr⟩
  have hD : d ∈ D := by change e d ∈ ball y r; rw [hd]; exact hy.2
  have hE : MapsTo e D U := fun _ h => ⟨hm (mem_univ _),h⟩
  have h0 (z) (hz : z ∈ D) : g (e z) = z := (hg (ball_subset_closedBall hz)).trans (hl z)
  have h1 : MapsTo g (U \ {y}) (univ \ {d}) := by
    intro z hz
    refine ⟨mem_univ _,?_⟩
    intro he
    have hz' := (hg (ball_subset_closedBall hz.1.2)).symm.trans (show g z = d from he)
    exact hz.2 (((hb (ball_subset_closedBall hz.1.2)).2 hz.1.1).symm.trans ((congrArg e hz').trans hd))
  obtain ⟨a,ha,he⟩ := ho {d} isCompact_singleton
  have hD' : Opened univ D := Opened.abs (isOpen_ball.preimage e.continuous)
  obtain ⟨c,hc,hac⟩ := narrow hD' hD ha
  have hb' := hac.symm.trans (he d rfl)
  refine ⟨c,hb',hc.act (hE.mono_right inter_subset_left)
    ((punctured_embedding hm hl.injective hd).mono_left (sdiff_subset_sdiff_left (subset_univ _))),?_⟩
  intro hz
  have hu : Opened A U := ⟨_,isOpen_ball,rfl⟩
  have hu' := diff_bounds hu isClosed_singleton (singleton_subset_iff.mpr hy) (act_in hE hc.inside) hz
  have he' := hu'.act (show MapsTo g U univ from fun _ _ => mem_univ _) h1
  rw [act_back e g h0 hc.inside] at he'
  exact hn (hb'.symm.of_diff he')

end Incidence.Cap
end

noncomputable section
namespace Incidence.Cap
open OMA.S_wp_hodge_conjecture Module Set Metric Filter
open Route04 Route04.Prism Route04.Weighted Route04.MV Route04.PD Route04.Flags
open scoped Classical BigOperators Topology
variable {n p : ℕ} {b : HSpace n}

def box_embed (n : ℕ) (r : HChartSpace p) :
    C(HChartSpace n × HChartSpace p,HSpace n × HChartSpace p) :=
  ⟨fun z => (projPt (Full.lift 0 z.1),z.2-r),by
    have h : Continuous (fun t : HChartSpace n => projPt (Full.lift 0 t)) :=
      continuous_iff_continuousAt.mpr (fun t =>
        (Segre.hol_differentiable (Full.hol 0) (mem_univ t)).continuousAt)
    exact (h.comp continuous_fst).prodMk (continuous_snd.sub continuous_const)⟩

def box_coord (n : ℕ) (r : HChartSpace p) (z : HSpace n × HChartSpace p) :
    HChartSpace n × HChartSpace p := (Full.coord 0 z.1,z.2+r)

lemma box_embed_maps (n : ℕ) (r : HChartSpace p) :
    MapsTo (box_embed n r) univ (box (ambient n) (HChartSpace p)) :=
  fun _ _ => ⟨⟨_,Full.lift_ne 0 _,rfl⟩,mem_univ _⟩

lemma coord_after_embed (n : ℕ) (r : HChartSpace p) :
    Function.LeftInverse (box_coord n r) (box_embed n r) :=
  fun z => Prod.ext (Full.coord_left 0 z.1) (sub_add_cancel _ _)

lemma lift_coord (hb : b ∈ ambient n) (hp : b ∈ Full.patch 0) :
    projPt (Full.lift 0 (Full.coord 0 b)) = b := by
  have h : b ∈ ambient n ∩ Full.patch 0 := ⟨hb,hp⟩
  rw [← Full.chart_image] at h
  obtain ⟨u,_,rfl⟩ := h
  rw [Full.coord_left]

lemma box_center (hb : b ∈ ambient n) (hp : b ∈ Full.patch 0) (r : HChartSpace p) :
    box_embed n r (Full.coord 0 b,r) = (b,0) :=
  Prod.ext (lift_coord hb hp) (sub_self _)

lemma zero_patch_open (n : ℕ) : IsOpen (@Full.patch n 0) :=
  isOpen_ne_fun (show Continuous (fun y : HSpace n => y (0,0)) by fun_prop) continuous_const

lemma box_near (hp : b ∈ Full.patch 0) (r : HChartSpace p) :
    ∀ᶠ z in 𝓝 (b,(0 : HChartSpace p)), ContinuousAt (box_coord n r) z ∧
      (z ∈ box (ambient n) (HChartSpace p) → box_embed n r (box_coord n r z) = z) := by
  filter_upwards [((zero_patch_open n).preimage continuous_fst).eventually_mem
    (show (b,(0 : HChartSpace p)) ∈ Prod.fst ⁻¹' Full.patch 0 from hp)] with z hz
  refine ⟨?_,fun h => Prod.ext (lift_coord h.1 hz) (add_sub_cancel_right _ _)⟩
  exact ((Full.coord_diff hz).continuousAt.comp continuous_fst.continuousAt).prodMk_nhds
    (continuous_snd.continuousAt.add continuousAt_const)

end Incidence.Cap
end

noncomputable section
namespace Incidence.Cap
open OMA.S_wp_hodge_conjecture Module Set Metric Filter
open Route04 Route04.Prism Route04.Weighted Route04.MV Route04.PD Route04.Flags
open VerifiedStokes.W863SingularHomology
open scoped Classical BigOperators Topology

variable {n p N j : ℕ} {I : Type} [Finite I] {W B : Set (HSpace N)}
  {g f : C(HSpace N,HSpace n)} {ψ : HSpace n → HChartSpace p}
  {b : HSpace n} {r : HChartSpace p} {x : I → HSpace N}
  {π : I → C(HSpace n,HChartSpace p)}

lemma box_base {l : Fin (n+1) → ℂ} (hl : l 0 ≠ 0) :
    projPt l ∈ ambient n ∧ projPt l ∈ Full.patch 0 := by
  have hn : l ≠ 0 := fun h => hl (congrFun h 0)
  exact ⟨⟨l,hn,rfl⟩,mt (diag_zero hn 0).mp hl⟩

theorem boxed_cycle (d : 2*(p+n) = j) (hW : ProjAlg N W) (hB : ProjAlg N B) (hs : B ⊆ W)
    (hp : Projected (W \ B) (fun z => (Full.coord 0 (g z),ψ (f z))))
    (hv : ∀ i, j = i+1 → AbsVan B i)
    (hg : MapsTo g W (ambient n)) (hb : b ∈ ambient n) (h0 : b ∈ Full.patch 0)
    (hx : ∀ i, x i ∈ W \ B) (hbx : ∀ i, g (x i) = b) (hr : ∀ i, ψ (f (x i)) = r)
    (hπ : ∀ i, ∀ᶠ y in 𝓝 (f (x i)), π i y = ψ y - r) :
    ∃ (w : Chain j (HSpace N)) (o : Chain j (HSpace n × HChartSpace p)),
      ChainIn W w ∧ IsCycle w ∧
      Rel (box (ambient n) (HChartSpace p)) (box (ambient n) (HChartSpace p) \ {(b,0)}) o ∧
      ¬ Bounds (box (ambient n) (HChartSpace p)) (box (ambient n) (HChartSpace p) \ {(b,0)}) o ∧
      ∀ i, Germ W (x i) (g.prodMk ((π i).comp f)) (box (ambient n) (HChartSpace p)) (b,0) w o := by
  have hd : finrank ℝ (HChartSpace n × HChartSpace p) = j := by
    rw [← d,finrank_prod,finrank_pi_fintype,finrank_pi_fintype]
    simp [Complex.finrank_real_complex,add_mul,mul_comm,add_comm]
  obtain ⟨o,ho,eo⟩ := orientation j hd
  obtain ⟨w,hw,zw,hor⟩ := hp.absolute hd (o := o) eo hW hB hs hv
    (finite_range x).isCompact (range_subset_iff.mpr hx)
  let a := (Full.coord 0 b,r)
  obtain ⟨c,hc,zc,hn⟩ := embed_orientation (o := o) eo (ho a) (box_embed_maps n r)
    (box_center hb h0 r) _ (coord_after_embed n r) (box_near h0 r)
  refine ⟨w,_,hw,zw,zc,hn,fun i => ?_⟩
  have hpi : (Full.coord 0 (g (x i)),ψ (f (x i))) = a :=
    Prod.ext (congrArg (Full.coord 0) (hbx i)) (hr i)
  refine oriented_lift (hor _ (mem_range_self i)) hpi (box_embed_maps n r)
    (coord_after_embed n r).injective (box_center hb h0 r) ?_ hc
  have hnear := (zero_patch_open n).eventually_mem
    (show g (x i) ∈ Full.patch 0 from (hbx i).symm ▸ h0)
  filter_upwards [g.continuous.continuousAt.eventually hnear,
    f.continuous.continuousAt.eventually (hπ i)] with z hz hz' h
  exact Prod.ext (lift_coord (hg h) hz) hz'.symm

end Incidence.Cap
end

-- Fields

noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set MvPolynomial TeamLoci TeamLoci.Geometry
open scoped Classical
variable {n p : ℕ}

lemma countable_base (S : Set ℂ) (hs : S.Finite) :
    ∃ K : Subfield ℂ, Countable K ∧ S ⊆ K := by
  let : Countable S := hs.countable.to_subtype
  let : Countable (MvPolynomial S ℚ) :=
    Function.Injective.countable AddMonoidAlgebra.coeff_injective
  let B := IntermediateField.adjoin ℚ S
  refine ⟨B.toSubfield,?_,IntermediateField.subset_adjoin ℚ S⟩
  let f : MvPolynomial S ℚ × MvPolynomial S ℚ → ℂ :=
    fun z => aeval (Subtype.val : S → ℂ) z.1 / aeval (Subtype.val : S → ℂ) z.2
  apply Set.Countable.to_subtype (s := (B.toSubfield : Set ℂ))
  apply (countable_range f).mono
  intro x hx
  obtain ⟨a,b,h⟩ := (IntermediateField.mem_adjoin_iff (F := ℚ) (S := S) x).mp hx
  exact ⟨(a,b),h.symm⟩

lemma field_of_definition {Y : Set (HSpace n)} (hy : ProjAlg n Y) :
    ∃ K : Subfield ℂ, Countable K ∧ ∀ k : Subfield ℂ, K ≤ k →
      ∃ E : Set (MvPolynomial (Fin (n+1)) k), ∀ z : Vec n, z ≠ 0 →
        (projPt z ∈ Y ↔ ∀ q ∈ E, MvPolynomial.aeval z q = 0) := by
  obtain ⟨S,_,hs⟩ := reps_eqns hy
  obtain ⟨D,hd⟩ := Elim.finite_equations S
  obtain ⟨K,hK,hsub⟩ := countable_base (⋃ q ∈ D, (q.coeffs : Set ℂ))
    (D.finite_toSet.biUnion (fun q _ => q.coeffs.finite_toSet))
  refine ⟨K,hK,fun k hk => ⟨(MvPolynomial.map (algebraMap k ℂ)) ⁻¹' (↑D : Set (Pol n)),?_⟩⟩
  intro z hz
  rw [hs z hz,hd z]
  refine ⟨fun h q hq => ?_,fun h q hq => ?_⟩
  · rw [aeval_def,← MvPolynomial.eval_map]
    exact h _ hq
  have hm : q ∈ range (MvPolynomial.map (algebraMap k ℂ)) := by
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro x hx
    exact ⟨⟨x,hk (hsub (mem_biUnion hq hx))⟩,rfl⟩
  obtain ⟨q',rfl⟩ := hm
  rw [MvPolynomial.eval_map]
  exact h q' hq

lemma field_avoids {Y : Set (HSpace n)} (hy : SmallSupport n p Y) (k : Subfield ℂ) :
    ∃ L : RowsAt n p, Avoids Y L ∧ ∀ i j, L i j ∈ k := by
  obtain ⟨P,hP,h⟩ := SupportCertificate.avoid n p Y hy
  have ex : ∃ u : Fin (p+1) × Fin (n+1) → ℂ, (∀ i, u i ∈ k) ∧ eval u P ≠ 0 := by
    by_contra! he
    refine hP (MvPolynomial.funext_set (fun _ => (k : Set ℂ)) (fun _ => ?_) ?_)
    · exact Set.infinite_coe_iff.mp (inferInstanceAs (Infinite k))
    intro x hx
    rw [map_zero]
    exact he x (fun i => hx i (mem_univ i))
  obtain ⟨u,hu,hne⟩ := ex
  refine ⟨fun i j => u (i,j),?_,fun i j => hu (i,j)⟩
  intro z hz he
  obtain ⟨i,hi⟩ := h u hne z hz.1 hz.2
  exact hi ((row_eval _ _).symm.trans (congrFun he i))

lemma base_shift {ι : Type} {k : Subfield ℂ} {v : ι → ℂ}
    (hv : AlgebraicIndependent k v) {a : ℂ} (ha : a ∈ k) (hna : a ≠ 0) :
    AlgebraicIndependent k (fun i => v i / a) := by
  let b : k := ⟨a,ha⟩
  let t := fun i : ι => X i * C b⁻¹
  let s := fun i : ι => X i * C b
  have hb : b ≠ 0 := fun h => hna (congrArg Subtype.val h)
  have inv : (bind₁ s).comp (bind₁ t) = AlgHom.id k (MvPolynomial ι k) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply,AlgHom.id_apply,bind₁_X_right,t,s,map_mul,bind₁_C_right]
    rw [mul_assoc,← map_mul,mul_inv_cancel₀ hb,map_one,mul_one]
  apply algebraicIndependent_iff.mpr
  intro q hq
  have h0 : bind₁ t q = 0 := by
    apply hv.eq_zero_of_aeval_eq_zero
    rw [aeval_bind₁]
    simp only [t,map_mul,aeval_X,aeval_C,map_inv₀]
    simp only [div_eq_mul_inv] at hq
    exact hq
  have := DFunLike.congr_fun inv q
  rw [AlgHom.comp_apply,h0,map_zero] at this
  exact this.symm

lemma alg_mono {k K : Subfield ℂ} (le : k ≤ K) {x : ℂ}
    (h : IsAlgebraic k x) : IsAlgebraic K x :=
  h.ringHom_of_comp_eq (Subfield.inclusion le) (RingHom.id ℂ)
    (Subfield.inclusion le).injective rfl

def normalized (l : Vec n) (i : Fin n) := l i.succ / l 0

theorem base_split {K : Subfield ℂ} {l : Vec n} (hl : AlgebraicIndependent K l) :
    ∃ k : Subfield ℂ, K ≤ k ∧ IsAlgClosed k ∧ AlgebraicIndependent k (normalized l) ∧
      Algebra.IsAlgebraic (IntermediateField.adjoin k (range (normalized l))) ℂ := by
  obtain ⟨T,ht,hT⟩ := exists_isTranscendenceBasis_superset
    (show AlgebraicIndepOn K id (range l) from hl.coe_range)
  let i : Fin n → T := fun j => ⟨l j.succ,ht (mem_range_self _)⟩
  let S : Set T := (range i)ᶜ
  let A := IntermediateField.adjoin K (Subtype.val '' S)
  have ha : AlgebraicIndependent A (l ∘ Fin.succ) := by
    apply IntermediateField.algebraicIndependent_adjoin_iff.mpr
    have h := hT.1.adjoin_of_disjoint (show Disjoint S (range i) from disjoint_compl_left)
    apply h.comp (fun j => (⟨i j,mem_range_self _⟩ : range i))
    intro j m e
    exact Fin.succ_injective n (hl.injective (congrArg (fun a : range i => (a.val : ℂ)) e))
  let B := algebraicClosure A ℂ
  let k := B.toSubfield
  have sub : A.toSubfield ≤ k := fun x hx => B.algebraMap_mem ⟨x,hx⟩
  have hK : K ≤ k := fun x hx => sub (A.algebraMap_mem ⟨x,hx⟩)
  have h0 : l 0 ∈ k := by
    apply sub
    apply IntermediateField.subset_adjoin
    refine ⟨⟨_,ht (mem_range_self 0)⟩,?_,rfl⟩
    rintro ⟨j,e⟩
    exact Fin.succ_ne_zero j (hl.injective (congrArg Subtype.val e))
  have hb : AlgebraicIndependent k (l ∘ Fin.succ) := ha.algebraicClosure
  have closed : IsAlgClosed k := show IsAlgClosed B from IsAlgClosure.isAlgClosed A
  refine ⟨k,hK,closed,base_shift hb h0 (hl.ne_zero 0),?_⟩
  let D := IntermediateField.adjoin k (range (normalized l))
  have kd : k ≤ D.toSubfield := fun x hx => D.algebraMap_mem ⟨x,hx⟩
  have le : (IntermediateField.adjoin K (range (Subtype.val : T → ℂ))).toSubfield ≤
      D.toSubfield := by
    rw [IntermediateField.adjoin_toSubfield]
    apply Subfield.closure_le.mpr
    refine union_subset ?_ ?_
    · rintro _ ⟨x,rfl⟩
      exact kd (hK x.property)
    rintro _ ⟨x,rfl⟩
    by_cases hx : x ∈ range i
    · obtain ⟨j,rfl⟩ := hx
      have hn : normalized l j ∈ D := IntermediateField.subset_adjoin k _ (mem_range_self j)
      have hm := D.mul_mem hn (kd h0)
      rw [normalized,div_mul_cancel₀ _ (hl.ne_zero 0)] at hm
      exact hm
    exact kd (sub (IntermediateField.subset_adjoin K _ ⟨x,hx,rfl⟩))
  exact ⟨fun x => alg_mono le (hT.isAlgebraic_field.isAlgebraic x)⟩

end Incidence
end

-- PairGeometry

noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set TeamLoci TeamLoci.Geometry TeamProjective
open scoped Classical
variable {n N : ℕ} (e : Fin (N+1) ≃ Fin (n+1) × Fin (n+1))

def pairSpace (x y : HSpace n) : HSpace N :=
  fun ij => x ((e ij.1).1,(e ij.2).1) * y ((e ij.1).2,(e ij.2).2)

def firstSpace : C(HSpace N,HSpace n) :=
  ⟨fun x a => ∑ j, x (e.symm (a.1,j),e.symm (a.2,j)),by fun_prop⟩
def lastSpace : C(HSpace N,HSpace n) :=
  ⟨fun x b => ∑ i, x (e.symm (i,b.1),e.symm (i,b.2)),by fun_prop⟩

lemma trace_proj {z : Vec n} (hz : z ≠ 0) : ∑ i, projPt z (i,i) = 1 := by
  simp only [projPt,← Finset.sum_div]
  exact div_self (denom_ne_zero_of_ne_zero hz)

lemma first_pair {l : Vec n} (hl : l ≠ 0) (x : HSpace n) :
    firstSpace e (pairSpace e x (projPt l)) = x := by
  funext i
  simp [firstSpace,pairSpace,← Finset.mul_sum,trace_proj hl]

lemma last_pair {z : Vec n} (hz : z ≠ 0) (y : HSpace n) :
    lastSpace e (pairSpace e (projPt z) y) = y := by
  funext i
  simp [lastSpace,pairSpace,← Finset.sum_mul,trace_proj hz]

lemma pair_cont : Continuous (Function.uncurry (pairSpace e)) := by
  unfold Function.uncurry pairSpace
  fun_prop

def pairVec (z l : Vec n) : Vec N := fun i => z (e i).1 * l (e i).2

lemma pair_proj (z l : Vec n) : projPt (pairVec e z l) = pairSpace e (projPt z) (projPt l) := by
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

lemma pair_ne {z l : Vec n} (hz : z ≠ 0) (hl : l ≠ 0) : pairVec e z l ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hl
  intro h
  have hh := congrFun h (e.symm (i,j))
  rw [pairVec,Equiv.apply_symm_apply] at hh
  exact mul_ne_zero hi hj hh

variable (k : Subfield ℂ) (b : Vec n) (Y : Set (HSpace n))

def total : Set (HSpace N) := {u | ∃ z l : Vec n, z ≠ 0 ∧ l ≠ 0 ∧
  Sum.elim l z ∈ spread k b Y ∧ pairSpace e (projPt z) (projPt l) = u}

lemma total_reps {u : Vec N} :
    u ∈ reps (total e k b Y) ↔ ∃ z l : Vec n, z ≠ 0 ∧ l ≠ 0 ∧
      Sum.elim l z ∈ spread k b Y ∧ pairVec e z l = u := by
  constructor
  · rintro ⟨hu,z,l,hz,hl,h,hp⟩
    rw [← pair_proj] at hp
    obtain ⟨t,ht,rfl⟩ := TeamLoci.same_ray (pair_ne e hz hl) hp
    refine ⟨t • z,l,smul_ne_zero ht hz,hl,by simpa using spread_smul h 1 t,?_⟩
    funext i
    simp only [pairVec,Pi.smul_apply,smul_eq_mul,mul_assoc]
  rintro ⟨z,l,hz,hl,h,rfl⟩
  exact ⟨pair_ne e hz hl,z,l,hz,hl,h,(pair_proj e z l).symm⟩

lemma total_consistent {x : HSpace N} (hx : x ∈ total e k b Y) :
    pairSpace e (firstSpace e x) (lastSpace e x) = x := by
  obtain ⟨z,l,hz,hl,_,rfl⟩ := hx
  rw [first_pair e hl,last_pair e hz]

lemma fiber_pair {x : HSpace N} (hx : x ∈ total e k b Y)
    {l z : Vec n} (he : lastSpace e x = projPt l) (hf : firstSpace e x = projPt z) :
    Sum.elim l z ∈ spread k b Y := by
  obtain ⟨v,w,hv,hw,h,rfl⟩ := hx
  rw [last_pair e hv] at he
  rw [first_pair e hw] at hf
  obtain ⟨s,_,rfl⟩ := TeamLoci.same_ray hw he
  obtain ⟨t,_,rfl⟩ := TeamLoci.same_ray hv hf
  exact spread_smul h s t

open MvPolynomial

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

def crossAt (a : Fin (N+1)) (u : Vec N) : Both n → ℂ :=
  Sum.elim (fun j => u (e.symm ((e a).1,j))) (fun i => u (e.symm (i,(e a).2)))

lemma cross_pair (a : Fin (N+1)) (z l : Vec n) :
    crossAt e a (pairVec e z l) = Sum.elim (z (e a).1 • l) (l (e a).2 • z) := by
  funext i
  cases i <;> simp [crossAt,pairVec,mul_comm]

lemma pair_closed {u : Vec N} (hu : u ∈ zeroLocus ℂ (vanishingIdeal ℂ (reps (total e k b Y))))
    (a : Fin (N+1)) : crossAt e a u ∈ spread k b Y := by
  intro q hq
  let f : Both n → Fin (N+1) := Sum.elim (fun j => e.symm ((e a).1,j)) (fun i => e.symm (i,(e a).2))
  have he (w : Vec N) : aeval w (MvPolynomial.map (algebraMap k ℂ) (rename f q)) =
      aeval (crossAt e a w) q := by
    rw [aeval_eq_eval,eval_map,← aeval_def,aeval_rename]
    have hh : w ∘ f = crossAt e a w := by funext i; cases i <;> rfl
    rw [hh]
  rw [← he]
  apply hu
  rw [mem_vanishingIdeal_iff]
  intro w hw
  obtain ⟨z,l,_,_,h,rfl⟩ := (total_reps e k b Y).mp hw
  rw [he,cross_pair]
  exact spread_smul h _ _ q hq

lemma pair_minor {u : Vec N} (hu : u ∈ zeroLocus ℂ (vanishingIdeal ℂ (reps (total e k b Y))))
    (a i : Fin (N+1)) : u (e.symm ((e i).1,(e a).2)) * u (e.symm ((e a).1,(e i).2)) =
      u a * u i := by
  let q : Pol N := X (e.symm ((e i).1,(e a).2)) * X (e.symm ((e a).1,(e i).2)) - X a * X i
  have hq : q ∈ vanishingIdeal ℂ (reps (total e k b Y)) := by
    rw [reps_vanish]
    intro w hw
    obtain ⟨z,l,_,_,_,rfl⟩ := (total_reps e k b Y).mp hw
    simp only [q,map_sub,map_mul,eval_X,pairVec,Equiv.apply_symm_apply]
    ring
  simpa [q,sub_eq_zero] using hu q hq

theorem total_alg : ProjAlg N (total e k b Y) := by
  apply equations_of_cone
  · rintro _ ⟨z,l,hz,hl,_,rfl⟩
    exact ⟨_,pair_ne e hz hl,pair_proj e z l⟩
  intro u hu hne
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hne
  change u a ≠ 0 at ha
  let l : Vec n := fun j => u (e.symm ((e a).1,j))
  let z : Vec n := fun i => u (e.symm (i,(e a).2))
  have hl : l ≠ 0 := fun h => ha (by simpa [l] using congrFun h (e a).2)
  have hz : z ≠ 0 := fun h => ha (by simpa [z] using congrFun h (e a).1)
  have he : pairVec e z l = u a • u := funext (pair_minor e k b Y hu a)
  refine ⟨z,l,hz,hl,pair_closed e k b Y hu a,?_⟩
  rw [← pair_proj,he,projPt_smul ha]

end Incidence
end

-- Fibers

noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set MvPolynomial TeamLoci TeamLoci.Geometry TeamProjective
open scoped Classical
variable {n N p : ℕ} {k : Subfield ℂ} {b l z : Vec n} {Y : Set (HSpace n)}

def fiber (k : Subfield ℂ) (b : Vec n) (Y : Set (HSpace n)) (l : Vec n) : Set (HSpace n) :=
  {x | ∃ z : Vec n, z ≠ 0 ∧ Sum.elim l z ∈ spread k b Y ∧ projPt z = x}

lemma in_fiber (hz : z ≠ 0) :
    projPt z ∈ fiber k b Y l ↔ Sum.elim l z ∈ spread k b Y := by
  refine ⟨?_,fun h => ⟨z,hz,h,rfl⟩⟩
  rintro ⟨w,hw,h,e⟩
  obtain ⟨s,_,rfl⟩ := TeamLoci.same_ray hw e
  simpa using spread_smul h 1 s

lemma fiber_scale {t : ℂ} (ht : t ≠ 0) :
    fiber k b Y (t • l) = fiber k b Y l := by
  have h (u : Vec n) (a : ℂ) : fiber k b Y u ⊆ fiber k b Y (a • u) := by
    rintro _ ⟨w,hw,h,rfl⟩
    exact ⟨w,hw,by simpa using spread_smul h a 1,rfl⟩
  exact Subset.antisymm (by simpa [inv_smul_smul₀ ht] using h (t • l) t⁻¹) (h l t)

lemma fiber_alg : ProjAlg n (fiber k b Y l) := by
  apply equations_of_cone
  · rintro _ ⟨z,hz,_,rfl⟩
    exact ⟨z,hz,rfl⟩
  intro w hw hne
  apply (in_fiber hne).mpr
  intro q hq
  let Q := Elim.specialize (MvPolynomial.map (algebraMap k ℂ) q) l
  have he (u : Vec n) : aeval u Q = aeval (Sum.elim l u) q := by
    rw [aeval_eq_eval,show Q = _ from rfl,Elim.specialize_eval,eval_map,aeval_def]
  rw [← he]
  apply hw
  rw [mem_vanishingIdeal_iff]
  intro u hu
  rw [he]
  exact (in_fiber hu.1).mp hu.2 _ hq

lemma origin_sub (hy : ProjAlg n Y) : Y ⊆ fiber k b Y b := by
  intro x hx
  rw [← reps_image hy] at hx
  obtain ⟨z,hz,rfl⟩ := hx
  exact (in_fiber hz.1).mpr (by simpa only [one_smul] using spread_contains (k:=k) (b:=b) hz 1)

variable (e : Fin (N+1) ≃ Fin (n+1) × Fin (n+1))

lemma pair_in_total {x : HSpace n} (hx : x ∈ fiber k b Y l) (hl : l ≠ 0) :
    pairSpace e x (projPt l) ∈ total e k b Y := by
  obtain ⟨z,hz,h,rfl⟩ := hx
  exact ⟨z,l,hz,hl,h,rfl⟩

lemma total_fiber {u : HSpace N} (hu : u ∈ total e k b Y) (he : lastSpace e u = projPt l) :
    firstSpace e u ∈ fiber k b Y l := by
  obtain ⟨z,w,hz,hw,h,rfl⟩ := hu
  rw [first_pair e hw]
  rw [last_pair e hz] at he
  obtain ⟨s,_,rfl⟩ := TeamLoci.same_ray hw he
  exact (in_fiber hz).mpr (by simpa using spread_smul h s 1)

end Incidence
end

-- Total

noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set MvPolynomial TeamLoci TeamLoci.Geometry TeamProjective
open Route04 Route04.PD
open scoped Classical
variable {n N p : ℕ} {k : Subfield ℂ} {b l z : Vec n} {Y : Set (HSpace n)}
variable (e : Fin (N+1) ≃ Fin (n+1) × Fin (n+1))

def pairPull (q : Pol N) : MvPolynomial (Both n) ℂ :=
  bind₁ (fun i => X (.inr (e i).1) * X (.inl (e i).2)) q

lemma pairPull_eval (q : Pol N) (l z : Vec n) :
    eval (Sum.elim l z) (pairPull e q) = eval (pairVec e z l) q := by
  rw [pairPull,← aeval_eq_eval,aeval_bind₁]
  simp only [map_mul,aeval_X,Sum.elim_inl,Sum.elim_inr,aeval_eq_eval]
  rfl

lemma pair_pull_vanish {q : Pol N} :
    pairPull e q ∈ vanishingIdeal ℂ (spread k b Y) →
      q ∈ vanishingIdeal ℂ (reps (total e k b Y)) := by
  intro h
  rw [reps_vanish]
  intro w hw
  obtain ⟨z,l,_,_,hs,rfl⟩ := (total_reps e k b Y).mp hw
  rw [← pairPull_eval]
  exact (field_vanish _).mp h _ hs

theorem total_irr [IsAlgClosed k] (hi : irr Y) (hb : b ≠ 0) : irr (total e k b Y) := by
  obtain ⟨z,hz⟩ := reps_ne hi
  obtain ⟨i,hi'⟩ := Function.ne_iff.mp hb
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hz.1
  have h : Sum.elim b z ∈ spread k b Y := by
    simpa only [one_smul] using spread_contains (k:=k) (b:=b) hz 1
  constructor
  · rw [Ideal.ne_top_iff_one]
    intro he
    have ht := (total_reps e k b Y (u:=pairVec e z b)).mpr ⟨z,b,hz.1,hb,h,rfl⟩
    exact one_ne_zero ((map_one _).symm.trans (reps_vanish.mp he _ ht))
  intro q r hqr
  let P := vanishingIdeal ℂ (spread k b Y)
  have hip : P.IsPrime := spread_prime hi
  let A : MvPolynomial (Both n) ℂ := X (.inl i) * X (.inr j)
  have hn : A ∉ P := by
    intro ha
    have he := (field_vanish A).mp ha _ h
    simp only [A,map_mul,eval_X,Sum.elim_inl,Sum.elim_inr] at he
    exact mul_ne_zero hi' hj he
  have ha : A * (pairPull e q * pairPull e r) ∈ P := by
    rw [show P = _ from rfl,field_vanish]
    intro u hu
    let m := u ∘ Sum.inl
    let w := u ∘ Sum.inr
    have eq : u = Sum.elim m w := by funext a; cases a <;> rfl
    rw [eq] at hu ⊢
    rw [map_mul,map_mul _ (pairPull e q),pairPull_eval,pairPull_eval,← map_mul _ q]
    apply mul_eq_zero.mpr
    by_cases he : m = 0
    · left; simp [A,he]
    by_cases hf : w = 0
    · left; simp [A,hf]
    exact .inr (reps_vanish.mp hqr _ ((total_reps e k b Y).mpr ⟨w,m,hf,he,hu,rfl⟩))
  exact (hip.mem_or_mem ((hip.mem_or_mem ha).resolve_left hn)).imp
    (pair_pull_vanish e) (pair_pull_vanish e)

def axesRows (n : ℕ) : RowsAt n n := fun i j => if i = j then 1 else 0

lemma axes_eq (z : Vec n) : linearProj (axesRows n) z = z := by
  funext i
  simp [linearProj,axesRows,row_eval]

lemma size_self (hy : ProjAlg n Y) : SmallSupport n n Y := by
  refine small_iff.mpr ⟨hy,axesRows n,fun z hz => ?_⟩
  rw [axes_eq]
  exact hz.1

theorem size_atlas {B : Set (HSpace n)} {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (d : Module.finrank ℝ F = 2*p) (hy : ProjAlg n Y) (hi : irr Y)
    (hb : ProjAlg n B) (hs : B ⊂ Y) (hr : Regular (Y \ B) F) :
    SmallSupport n p Y ∧ ∀ j, 2*p = j+1 → AbsVan B j := by
  obtain ⟨m,_,hm,L,hL⟩ := minimal_dimension (size_self hy)
  have hsm := small_iff.mpr ⟨hy,L,hL⟩
  obtain ⟨C,sc,hc,_,_,ha⟩ := projective_charts hy hi hm hsm
  have hne : ¬Y ⊆ B ∪ C := fun h => (irr_in_union hy hi hb hc h).elim hs.2 sc.2
  obtain ⟨x,hx,hbc⟩ := Set.not_subset.mp hne
  have e := open_point (Opened.diff (Tube.compact hb).isClosed Y)
    (atlas_local d hr.atlas) (show x ∈ Y \ B from ⟨hx,fun hh => hbc (Or.inl hh)⟩)
  have r := open_point (Opened.diff (Tube.compact hc).isClosed Y)
    (reg_local hy hc ha) (show x ∈ Y \ C from ⟨hx,fun hh => hbc (Or.inr hh)⟩)
  obtain ⟨a,ha,hn,_⟩ := r.2
  have hmp : 2*m = 2*p := by_contra fun he => hn (e.1 _ he a ha)
  obtain rfl : m = p := by omega
  exact ⟨hsm,fun _ h => smaller_vanish (strict_smaller hL hy hi hm hb hs) h.le⟩

end Incidence
end

-- Algebraicity of the exceptional set in the Segre image

noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set Filter MvPolynomial TeamLoci TeamLoci.Geometry TeamProjective
open scoped Classical Topology
variable {n N p : ℕ} {k : Subfield ℂ} {b l z : Vec n} {Y : Set (HSpace n)}
  {L : RowsAt n p}

abbrev Param (n p : ℕ) := BaseAxes n p → ℂ
abbrev TestPol (n p : ℕ) := MvPolynomial (BaseAxes n p) ℂ
variable (e : Fin (N+1) ≃ Fin (n+1) × Fin (n+1))

def good (k : Subfield ℂ) (b : Vec n) (Y : Set (HSpace n)) (L : RowsAt n p)
    (D : TestPol n p) : Set (HSpace N) :=
  {u | ∃ z l : Vec n, z ≠ 0 ∧ l ≠ 0 ∧ Sum.elim l z ∈ spread k b Y ∧
    eval (Sum.elim l (linearProj L z)) D ≠ 0 ∧ pairSpace e (projPt z) (projPt l) = u}

variable {D : TestPol n p}

lemma good_sub : good e k b Y L D ⊆ total e k b Y := by
  rintro _ ⟨z,l,hz,hl,h,_,rfl⟩
  exact ⟨z,l,hz,hl,h,rfl⟩

def testCross (L : RowsAt n p) (i j : Fin (n+1)) (a c : ℂ)
    (u : Vec N) : Param n p :=
  Sum.elim (fun s => a * u (e.symm (i,s)))
    (linearProj L (fun s => c * u (e.symm (s,j))))

lemma testCross_pol (L : RowsAt n p) (i j : Fin (n+1)) (a c : ℂ)
    (D : TestPol n p) : ∃ q : Pol N, ∀ u, eval u q = eval (testCross e L i j a c u) D := by
  let h : BaseAxes n p → Pol N := Sum.elim (fun s => C a * X (e.symm (i,s)))
    (fun t => ∑ s, C (L t s) * (C c * X (e.symm (s,j))))
  refine ⟨bind₁ h D,fun u => ?_⟩
  rw [← aeval_eq_eval,aeval_bind₁,← aeval_eq_eval]
  congr 2
  funext v
  cases v <;> simp [h,testCross,linearProj,row_eval]

lemma testCross_vec (L : RowsAt n p) (i j : Fin (n+1)) (a c : ℂ) (l z : Vec n) :
    testCross e L i j a c (pairVec e z l) =
      Sum.elim ((a*z i) • l) (linearProj L ((c*l j) • z)) := by
  unfold testCross
  congr 1
  · funext s; simp [pairVec,mul_assoc]
  congr 1
  funext s
  simp only [pairVec,Equiv.apply_symm_apply,Pi.smul_apply,smul_eq_mul]; ring

def Wide (D : TestPol n p) : Prop :=
  ∀ (l : Vec n) (v : Vec p), eval (Sum.elim l v) D ≠ 0 → l 0 ≠ 0 ∧ v 0 ≠ 0

theorem bad_alg (hd : Wide D) : ProjAlg N (total e k b Y \ good e k b Y L D) := by
  let B := total e k b Y \ good e k b Y L D
  apply equations_of_cone
  · rintro _ ⟨⟨z,l,hz,hl,_,rfl⟩,_⟩
    exact ⟨_,pair_ne e hz hl,pair_proj e z l⟩
  intro u hu hne
  have hx : u ∈ reps (total e k b Y) :=
    of_reps (total_alg e k b Y) (fun q hq => hu q (reps_vanish.mpr fun w hw =>
      reps_vanish.mp hq w ⟨hw.1,hw.2.1⟩)) hne
  refine ⟨hx.2,?_⟩
  rintro ⟨z,l,hz,hl,h,hd',he⟩
  rw [← pair_proj] at he
  obtain ⟨s,hs,rfl⟩ := TeamLoci.same_ray (pair_ne e hz hl) he
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hl
  let a := (s * z i)⁻¹
  let c := (s * l j)⁻¹
  obtain ⟨q,hq⟩ := testCross_pol e L i j a c D
  have hh : q ∈ vanishingIdeal ℂ (reps B) := by
    apply reps_vanish.mpr
    intro w hw
    obtain ⟨v,m,hv,hm,hw',rfl⟩ := (total_reps e k b Y).mp (show w ∈ reps (total e k b Y) from
      ⟨hw.1,hw.2.1⟩)
    rw [hq,testCross_vec]
    by_contra hn
    obtain ⟨h1,h2⟩ := hd _ _ hn
    have ha : a * v i ≠ 0 := fun he => h1 (by rw [he,zero_smul,Pi.zero_apply])
    have hc : c * m j ≠ 0 := fun he => h2 (by rw [he,zero_smul,linearProj_zero,Pi.zero_apply])
    exact hw.2.2 ⟨_,_,smul_ne_zero hc hv,smul_ne_zero ha hm,spread_smul hw' _ _,hn,
      by rw [projPt_smul hc,projPt_smul ha,pair_proj]⟩
  have heq := hu q hh
  rw [aeval_eq_eval,hq] at heq
  have hs' : s • pairVec e z l = pairVec e (s • z) l := by
    funext t; simp [pairVec,mul_assoc]
  have ha : a * (s • z) i = 1 := inv_mul_cancel₀ (mul_ne_zero hs hi)
  have hc : c * l j * s = 1 := by
    rw [mul_assoc,mul_comm (l j),inv_mul_cancel₀ (mul_ne_zero hs hj)]
  rw [hs',testCross_vec,ha,one_smul,smul_smul,hc,one_smul] at heq
  exact hd' heq
end Incidence
end

-- Charts

noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set Filter MvPolynomial TeamLoci TeamLoci.Geometry TeamProjective
open Route04 Route04.PD Route04.Full
open scoped Classical Topology
variable {n N p : ℕ} {k : Subfield ℂ} {b l z : Vec n} {Y : Set (HSpace n)}
  {L : RowsAt n p} {D : TestPol n p}

section
variable {E F : Type} [MetricSpace E] [MetricSpace F] [TietzeExtension.{0,0} E]
  [TietzeExtension.{0,0} F] {X A : Set E} {π : E → F}

theorem projected_near (hx : IsClosed X) (ha : Opened X A)
    (hc : ContinuousOn π A) (ho : ∀ x ∈ A, NearLift A π x)
    (hi : ∀ x ∈ A, NearInjective A π x) : Projected A π := by
  have ht : ∀ x ∈ A, ∃ (D : Set F) (V : Set E) (f : F → E),
      IsOpen V ∧ x ∈ V ∧ IsOpen D ∧ ContinuousOn f D ∧ ContinuousOn π (A ∩ V) ∧
      f '' D = A ∩ V ∧ ∀ y ∈ D, π (f y) = y := by
    intro x hx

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
  obtain ⟨B,hB,rfl⟩ := ha

  intro x hxa
  obtain ⟨D,V,f,hV,hxV,hD,hf,hg,he,hl⟩ := ht x hxa
  rw [inter_assoc] at he hg
  obtain ⟨W,U,ho,hu,hxu,hs,t,ht⟩ := projecting_chart hx hxa.1
    (hB.inter hV) ⟨hxa.2,hxV⟩ hD hf hg he hl
  refine ⟨W,U,ho,?_,hxu,t,ht⟩
  obtain ⟨O,hO,rfl⟩ := hu
  exact ⟨O,hO,Subset.antisymm (fun _ h => ⟨⟨h.1,(hs h).1⟩,h.2⟩)
    (fun _ h => ⟨h.1.1,h.2⟩)⟩

end

lemma coord_eq_ratio (hl : l 0 ≠ 0) :
    coord 0 (projPt l) = ratios (axesRows n) (projPt l) := by
  have hn : l ≠ 0 := fun h => hl (congrFun h 0)
  funext i
  rw [coord_proj _ hn hl,ratios_eq hn (by rw [axes_eq]; exact hl),axes_eq]
  simp

lemma norm_slice {v : Vec p} (h : v 0 ≠ 0) : slice (v 0) (normalized v) = v := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => simp [slice,normalized,mul_div_cancel₀ _ h]

lemma coord_eq_norm (hl : l 0 ≠ 0) : coord 0 (projPt l) = normalized l := by
  have hn : l ≠ 0 := fun h => hl (congrFun h 0)
  funext i
  rw [coord_proj _ hn hl]
  simp [normalized]

lemma ratios_norm (hz : z ≠ 0) (h : linearProj L z 0 ≠ 0) :
    ratios L (projPt z) = normalized (linearProj L z) := funext (ratios_eq hz h)

lemma ratios_at (hz : z ≠ 0) (h : linearProj L z 0 ≠ 0) :
    ContinuousAt (ratios L) (projPt z) := by
  apply continuousAt_pi.mpr
  intro i
  exact (continuous_pol_eval _).continuousAt.comp (normalizeAt_cont 1 hz h)

lemma normalize_self (hz : z ≠ 0) (h : linearProj L z 0 ≠ 0) :
    normalizeAt (L 0) (linearProj L z 0) (projPt z) = z := by
  erw [normalizeAt_eq _ hz h,div_self h,one_smul]

lemma sum_cont {T : Type} [TopologicalSpace T] {I J : Type}
    {f : T → I → ℂ} {g : T → J → ℂ} {x : T}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun t => Sum.elim (f t) (g t)) x := by
  apply continuousAt_pi.mpr
  rintro (i|j)
  · exact continuousAt_pi.mp hf i
  exact continuousAt_pi.mp hg j

lemma sum_split {I J : Type} (v : I ⊕ J → ℂ) :
    Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by
  funext a; cases a <;> rfl

def RegBlock (k : Subfield ℂ) (b : Vec n) (Y : Set (HSpace n)) (L : RowsAt n p)
    (D : TestPol n p) : Prop :=
  ∀ u ∈ spread k b Y, eval (blockProj L u) D ≠ 0 →
    NearLift (spread k b Y) (blockProj L) u ∧ NearInjective (spread k b Y) (blockProj L) u

variable (e : Fin (N+1) ≃ Fin (n+1) × Fin (n+1))

def joint (L : RowsAt n p) (x : HSpace N) :=
  (coord 0 (lastSpace e x), ratios L (firstSpace e x))

def pairLift (L : RowsAt n p) (s t : ℂ) (x : HSpace N) : Both n → ℂ :=
  Sum.elim (normalizeAt (axesRows n 0) s (lastSpace e x))
    (normalizeAt (L 0) t (firstSpace e x))

def bothSlice (s t : ℂ) (v : HChartSpace n × HChartSpace p) :=
  Sum.elim (slice s v.1) (slice t v.2)

lemma lift_laws (hd : Wide D) {s t : ℂ} (hs : s ≠ 0) (ht : t ≠ 0)
    {x : HSpace N} (hx : x ∈ good e k b Y L D) :
    pairLift e L s t x ∈ spread k b Y ∧
    blockProj L (pairLift e L s t x) = bothSlice s t (joint e L x) ∧
    pairSpace e (projPt (pairLift e L s t x ∘ Sum.inr))
      (projPt (pairLift e L s t x ∘ Sum.inl)) = x := by
  obtain ⟨w,m,hw,hm,h,hv,rfl⟩ := hx
  obtain ⟨h1,h2⟩ := hd _ _ hv
  have h3 : linearProj (axesRows n) m 0 ≠ 0 := by rw [axes_eq]; exact h1
  unfold joint pairLift
  rw [first_pair e hm,last_pair e hw]
  refine ⟨?_,?_,?_⟩
  · rw [normalizeAt_eq _ hm h3,normalizeAt_eq _ hw h2]
    exact spread_smul h _ _
  · have he := slice_eq hm h3 s
    rw [axes_eq] at he
    rw [blockProj_apply,he,slice_eq hw h2,coord_eq_ratio h1]
    rfl
  rw [normalizeAt_eq _ hm h3,normalizeAt_eq _ hw h2]
  exact congrArg₂ (pairSpace e) (projPt_smul (div_ne_zero ht h2) w)
    (projPt_smul (div_ne_zero hs h3) m)
end Incidence
end

-- Joint

noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set Filter MvPolynomial TeamLoci TeamLoci.Geometry TeamProjective
open Route04 Route04.PD Route04.Full
open scoped Classical Topology
variable {n N p : ℕ} {k : Subfield ℂ} {b l z : Vec n} {Y : Set (HSpace n)}
  {L : RowsAt n p} {D : TestPol n p}

lemma fst_ne {m : ℕ} {v : Vec m} (h : v 0 ≠ 0) : v ≠ 0 := fun e => h (congrFun e 0)
lemma head_ne (h : linearProj L z 0 ≠ 0) : z ≠ 0 :=
  fun e => h (by rw [e,linearProj_zero,Pi.zero_apply])

variable (e : Fin (N+1) ≃ Fin (n+1) × Fin (n+1))

def realize (u : Both n → ℂ) :=
  pairSpace e (projPt (u ∘ Sum.inr)) (projPt (u ∘ Sum.inl))

lemma realize_at (hl : l ≠ 0) (hz : z ≠ 0) :
    ContinuousAt (realize e) (Sum.elim l z) := by
  have h {v : Vec n} (hv : v ≠ 0) : ContinuousAt projPt v :=
    continuousOn_projPt.continuousAt ((isOpen_ne_fun continuous_id continuous_const).mem_nhds hv)
  have hl' : Continuous (fun u : Both n → ℂ => u ∘ Sum.inl) :=
    continuous_pi fun _ => continuous_apply _
  have hz' : Continuous (fun u : Both n → ℂ => u ∘ Sum.inr) :=
    continuous_pi fun _ => continuous_apply _
  exact (pair_cont e).continuousAt.comp
    (((h hz).comp (x:=Sum.elim l z) hz'.continuousAt).prodMk
      ((h hl).comp (x:=Sum.elim l z) hl'.continuousAt))

lemma pairLift_center (hl : l 0 ≠ 0) (hz : linearProj L z 0 ≠ 0) :
    pairLift e L (l 0) (linearProj L z 0) (pairSpace e (projPt z) (projPt l)) =
      Sum.elim l z := by
  have h : linearProj (axesRows n) l 0 ≠ 0 := by rw [axes_eq]; exact hl
  have h1 := normalize_self (fst_ne hl) h
  rw [axes_eq] at h1
  rw [pairLift,first_pair e (fst_ne hl),last_pair e (head_ne hz),h1,
    normalize_self (head_ne hz) hz]

lemma joint_injective (hd : Wide D) (hr : RegBlock k b Y L D) (x)
    (hx : x ∈ good e k b Y L D) : NearInjective (good e k b Y L D) (joint e L) x := by
  obtain ⟨z,l,hz,hl,h,hv,rfl⟩ := hx
  obtain ⟨hs,ht⟩ := hd _ _ hv
  obtain ⟨V,hV,hi⟩ := (hr _ h hv).2
  let g := pairLift e L (l 0) (linearProj L z 0)
  have hc : ContinuousAt g (pairSpace e (projPt z) (projPt l)) := by
    have h₁ : linearProj (axesRows n) l 0 ≠ 0 := by rw [axes_eq]; exact hs
    apply sum_cont
    · refine ContinuousAt.comp' (g:=normalizeAt (axesRows n 0) (l 0)) ?_
        (lastSpace e).continuous.continuousAt
      rw [last_pair e hz]
      exact normalizeAt_cont _ hl h₁
    refine ContinuousAt.comp' (g:=normalizeAt (L 0) (linearProj L z 0)) ?_
      (firstSpace e).continuous.continuousAt
    rw [first_pair e hl]
    exact normalizeAt_cont _ hz ht
  refine ⟨g ⁻¹' V,hc.preimage_mem_nhds ?_,?_⟩
  · change V ∈ 𝓝 (pairLift e L _ _ _)
    rwa [pairLift_center e hs ht]
  rintro a ⟨ha,ha'⟩ d ⟨hd',hd''⟩ he
  obtain ⟨ia,ea,ra⟩ := lift_laws e hd hs ht ha
  obtain ⟨id',ed,rd⟩ := lift_laws e hd hs ht hd'
  exact ra.symm.trans ((congrArg (realize e) (hi ⟨ia,ha'⟩ ⟨id',hd''⟩
    (ea.trans ((congrArg (bothSlice _ _) he).trans ed.symm)))).trans rd)
lemma lift_back (hd : Wide D) {u : Both n → ℂ} (hu : u ∈ spread k b Y)
    (hv : eval (blockProj L u) D ≠ 0) :
    realize e u ∈ good e k b Y L D ∧
    joint e L (realize e u) =
      (normalized (blockProj L u ∘ Sum.inl),normalized (blockProj L u ∘ Sum.inr)) := by
  obtain ⟨l,z,rfl⟩ : ∃ l z : Vec n, Sum.elim l z = u := ⟨_,_,sum_split u⟩
  obtain ⟨hs,ht⟩ := hd l (linearProj L z) hv
  have hz := head_ne ht
  have hl := fst_ne hs
  refine ⟨⟨z,l,hz,hl,hu,hv,rfl⟩,?_⟩
  change joint e L (pairSpace e (projPt z) (projPt l)) = _
  rw [joint,first_pair e hl,last_pair e hz,coord_eq_norm hs,ratios_norm hz ht]
  rfl

lemma normalized_slice {s : ℂ} (hs : s ≠ 0) (v : HChartSpace p) :
    normalized (slice s v) = v := by
  funext i
  simp [normalized,slice,mul_div_cancel_left₀ _ hs]

lemma joint_lift (hd : Wide D) (hr : RegBlock k b Y L D) (x)
    (hx : x ∈ good e k b Y L D) : NearLift (good e k b Y L D) (joint e L) x := by
  obtain ⟨z,l,hz,hl,h,hv,rfl⟩ := hx
  obtain ⟨hs,ht⟩ := hd _ _ hv
  intro W hw
  have hc : ContinuousAt (bothSlice (l 0) (linearProj L z 0))
      (joint e L (pairSpace e (projPt z) (projPt l))) :=
    sum_cont ((slice_cont _).continuousAt.comp' continuousAt_fst)
      ((slice_cont _).continuousAt.comp' continuousAt_snd)
  have he := hc.tendsto
  rw [joint,first_pair e hl,last_pair e hz,coord_eq_norm hs,ratios_norm hz ht] at he ⊢
  have h0 : bothSlice (l 0) (linearProj L z 0) (normalized l,normalized (linearProj L z)) =
      blockProj L (Sum.elim l z) := by
    simp only [bothSlice,norm_slice hs,norm_slice ht,blockProj_apply]
  rw [h0] at he
  have hn := (continuous_pol_eval D).continuousAt.eventually_ne
    (show eval (blockProj L (Sum.elim l z)) D ≠ 0 from hv)
  have hm := (hr _ h hv).1 _ ((realize_at e hl hz).preimage_mem_nhds hw)
  filter_upwards [he.eventually (hm.and hn)]
  rintro v ⟨⟨u,⟨hu,huw⟩,heu⟩,hv'⟩
  obtain ⟨hg,hej⟩ := lift_back e hd hu (show eval (blockProj L u) D ≠ 0 by rw [heu]; exact hv')
  refine ⟨_,⟨hg,huw⟩,?_⟩
  rw [hej,heu]
  exact Prod.ext (normalized_slice hs v.1) (normalized_slice ht v.2)
end Incidence
end

-- Section

noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set Filter MvPolynomial TeamLoci TeamLoci.Geometry TeamProjective
open Route04 Route04.PD Route04.Full Route04.Flags
open scoped Classical Topology
variable {n N p : ℕ} {k : Subfield ℂ} {b l z : Vec n} {Y : Set (HSpace n)}
  {L : RowsAt n p} {D : TestPol n p}

variable (e : Fin (N+1) ≃ Fin (n+1) × Fin (n+1))

lemma good_open (hd : Wide D) :
    Opened (total e k b Y) (good e k b Y L D) := by
  have h := Opened.diff (Tube.compact (bad_alg (k:=k) (b:=b) (Y:=Y) (L:=L) e hd)).isClosed
    (total e k b Y)
  rwa [sdiff_sdiff_cancel_left (good_sub e)] at h

lemma joint_cont (hd : Wide D) : ContinuousOn (joint e L) (good e k b Y L D) := by
  rintro _ ⟨z,l,hz,hl,_,hv,rfl⟩
  obtain ⟨hs,ht⟩ := hd _ _ hv
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.prodMk
  · refine ContinuousAt.comp' (g:=coord 0) ?_ (lastSpace e).continuous.continuousAt
    rw [last_pair e hz]
    exact (coord_diff (show projPt l ∈ Route04.Full.patch 0 from
      fun h => hs ((diag_zero hl _).mp h))).continuousAt
  refine ContinuousAt.comp' (g:=ratios L) ?_ (firstSpace e).continuous.continuousAt
  rw [first_pair e hl]
  exact ratios_at hz ht

theorem joint_projected (hd : Wide D) (hr : RegBlock k b Y L D) :
    Projected (good e k b Y L D) (joint e L) := by
  let : TietzeExtension.{0,0} ℂ := TietzeExtension.of_homeo Complex.equivRealProdCLM.toHomeomorph
  exact projected_near (Tube.compact (total_alg e k b Y)).isClosed (good_open e hd)
    (joint_cont e hd) (joint_lift e hd hr) (joint_injective e hd hr)

theorem total_size [IsAlgClosed k] (hi : irr Y) (hb : b ≠ 0) (hd : Wide D)
    (hr : RegBlock k b Y L D) (hne : (good e k b Y L D).Nonempty) :
    SmallSupport N (p+n) (total e k b Y) ∧
    ∀ j, 2*(p+n) = j+1 → AbsVan (total e k b Y \ good e k b Y L D) j := by
  have hg : good e k b Y L D ⊆ total e k b Y := good_sub e
  obtain ⟨x,hx⟩ := hne
  have hf : Module.finrank ℝ (HChartSpace n × HChartSpace p) = 2*(p+n) := by
    simp [HChartSpace,Module.finrank_prod,Module.finrank_pi_fintype]; omega
  refine size_atlas hf (total_alg e k b Y) (total_irr e hi hb) (bad_alg e hd)
    ⟨sdiff_subset,fun h => (h (hg hx)).2 hx⟩ ?_
  rw [sdiff_sdiff_cancel_left hg]
  exact ⟨_,joint_projected e hd hr⟩

lemma coord_recover {m : Vec n} (hl : l 0 ≠ 0) (hm : m 0 ≠ 0)
    (he : coord 0 (projPt l) = coord 0 (projPt m)) : projPt l = projPt m := by
  rw [coord_eq_norm hl,coord_eq_norm hm] at he
  have h (w : Vec n) (hw : w 0 ≠ 0) : projPt w = projPt (slice 1 (normalized w)) := by
    have hh : slice 1 (normalized w) = (w 0)⁻¹ • w := by
      funext i
      cases i using Fin.cases with
      | zero => simp [slice,hw]
      | succ i => simp [slice,normalized,inv_mul_eq_div]
    rw [hh,projPt_smul (inv_ne_zero hw)]
  rw [h l hl,h m hm,he]

lemma read_extend (hz : z ≠ 0) (h : linearProj L z 0 ≠ 0) :
    ∃ π : ReadingMap n p, ∀ᶠ y in 𝓝 (projPt z), π y = ratios L y := by
  let : TietzeExtension.{0,0} ℂ := TietzeExtension.of_homeo Complex.equivRealProdCLM.toHomeomorph
  have hw : Continuous (weight (L 0)) := continuous_pi fun i => continuous_finsetSum _
    fun j _ => continuous_const.mul (continuous_apply (i,j))
  have hc : Continuous (fun x => eval (weight (L 0) x) (row (L 0))) :=
    (continuous_pol_eval _).comp hw
  have hn : eval (weight (L 0) (projPt z)) (row (L 0)) ≠ 0 := by
    rw [weight_eq,scale_eval (row_hom _),pow_one]
    exact mul_ne_zero (div_ne_zero (star_ne_zero.mpr h) (denom_ne_zero_of_ne_zero hz)) h
  obtain ⟨s,hs,hc'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hc.continuousAt.eventually_ne hn)
  have ct : ContinuousOn (ratios L) (Metric.closedBall (projPt z) s) := by
    intro y hy
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro j
    exact (continuous_pol_eval _).continuousAt.comp
      ((continuousAt_const.div hc.continuousAt (hc' hy)).smul hw.continuousAt)
  obtain ⟨π,hπ⟩ := extend_map Metric.isClosed_closedBall ct
  exact ⟨π,Filter.Eventually.mono (Metric.closedBall_mem_nhds _ hs) fun _ hy => hπ hy⟩
end Incidence
end

-- Slice

noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set Filter MvPolynomial TeamLoci TeamLoci.Geometry TeamProjective
open Route04 Route04.PD Route04.Full Route04.Flags
open scoped Classical Topology
variable {n N p : ℕ} {k : Subfield ℂ} {b l z : Vec n} {Y : Set (HSpace n)}
  {L : RowsAt n p} {D : TestPol n p}
variable (e : Fin (N+1) ≃ Fin (n+1) × Fin (n+1))

def embedAt (l : Vec n) (x : HSpace n) := pairSpace e x (projPt l)

lemma embed_cont (l : Vec n) : Continuous (embedAt e l) :=
  (pair_cont e).comp (continuous_id.prodMk continuous_const)

lemma embed_joint (hl : l 0 ≠ 0) {x : HSpace n} (hx : x ∈ fiber k b Y l) (L : RowsAt n p) :
    joint e L (embedAt e l x) = (normalized l,ratios L x) := by
  obtain ⟨z,hz,_,rfl⟩ := hx
  rw [joint,embedAt,first_pair e (fst_ne hl),last_pair e hz,coord_eq_norm hl]

lemma good_invert (hd : Wide D) (hl : l 0 ≠ 0) {a : HSpace N} (ha : a ∈ good e k b Y L D)
    (he : (joint e L a).1 = normalized l) :
    firstSpace e a ∈ fiber k b Y l ∧ embedAt e l (firstSpace e a) = a := by
  have hg : lastSpace e a = projPt l := by
    obtain ⟨z,m,hz,hm,_,hv,rfl⟩ := ha
    change coord 0 (lastSpace e _) = normalized l at he
    rw [last_pair e hz] at he ⊢
    exact coord_recover (hd _ _ hv).1 hl (he.trans (coord_eq_norm hl).symm)
  exact ⟨total_fiber e (good_sub e ha) hg,
    by rw [embedAt,← hg]; exact total_consistent e _ _ _ (good_sub e ha)⟩

lemma embed_open {U : Set (HSpace N)} (hu : Opened (total e k b Y) U) (hl : l ≠ 0) :
    Opened (fiber k b Y l) (fiber k b Y l ∩ (embedAt e l) ⁻¹' U) := by
  obtain ⟨O,ho,rfl⟩ := hu
  exact ⟨_,ho.preimage (embed_cont e l),Subset.antisymm (fun _ h => ⟨h.1,h.2.2⟩)
    fun _ h => ⟨h.1,pair_in_total e h.1 hl,h.2⟩⟩

lemma section_degree {x : HSpace n} (hd : Wide D) (hr : RegBlock k b Y L D)
    (hl : l 0 ≠ 0) (hx : x ∈ fiber k b Y l) (hg : embedAt e l x ∈ good e k b Y L D)
    (u : ReadingMap n p) (hu : ∀ᶠ z in 𝓝 x, u z = ratios L z - ratios L x) :
    DegreeChart (fiber k b Y l) x u := by
  obtain ⟨O,ho,hop,hxo⟩ := mem_nhds_iff.mp hu
  obtain ⟨A,V,ha,hv,hxv,t,ht⟩ := joint_projected e hd hr _ hg
  let j : C(HChartSpace p,HChartSpace n × HChartSpace p) :=
    ⟨fun v => (normalized l,v + ratios L x),by fun_prop⟩
  let f := (firstSpace e).comp (t.f.comp j)
  let U := (fiber k b Y l ∩ (embedAt e l) ⁻¹' V) ∩ O
  let G := j ⁻¹' A ∩ f ⁻¹' O
  have e1 {a} (h : a ∈ fiber k b Y l) (hv' : embedAt e l a ∈ V) (ha' : a ∈ O) :
      t.g (embedAt e l a) = j (u a) := by
    rw [ht hv',embed_joint e hl h]
    change (_,_) = (normalized l,u a + ratios L x)
    rw [show u a = _ from ho ha',sub_add_cancel]
  have back (a) (ha : a ∈ U) : f (u a) = a ∧ u a ∈ G := by
    have h := e1 ha.1.1 ha.1.2 ha.2
    have he : f (u a) = a := by
      change firstSpace e (t.f (j (u a))) = a
      rw [← h,t.right _ ha.1.2,embedAt,first_pair e (fst_ne hl)]
    exact ⟨he,show j (u a) ∈ A by rw [← h]; exact t.back ha.1.2,show f (u a) ∈ O by rw [he]; exact ha.2⟩
  have forth (d) (hh : d ∈ G) : f d ∈ U ∧ u (f d) = d := by
    have hf := t.forward hh.1
    have hs : joint e L (t.f (j d)) = j d := (ht hf).symm.trans (t.left _ hh.1)
    obtain ⟨h1,h2⟩ := good_invert e hd hl (hv.sub hf) (congrArg Prod.fst hs)
    have h3 : embedAt e l (f d) ∈ V := h2.symm ▸ hf
    refine ⟨⟨⟨h1,h3⟩,hh.2⟩,?_⟩
    have he := e1 h1 h3 hh.2
    rw [h2,t.left _ hh.1] at he
    exact add_right_cancel (congrArg Prod.snd he.symm)
  have hop' : Opened (fiber k b Y l) U := by
    obtain ⟨P,hP,he⟩ := embed_open e (opened_trans (good_open e hd) hv) (fst_ne hl)
    exact ⟨P ∩ O,hP.inter hop,by rw [← inter_assoc,← he]⟩
  exact ⟨hu.self_of_nhds.trans (sub_self _),U,G,hop',⟨⟨hx,hxv⟩,hxo⟩,
    (ha.preimage j.continuous).inter (hop.preimage f.continuous),
    ⟨f,u,fun _ hh => (forth _ hh).1,fun _ hh => (back _ hh).2,
      fun _ hh => (forth _ hh).2,fun _ hh => (back _ hh).1⟩,fun _ _ => rfl⟩

end Incidence
end

-- Variation

noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Set Filter MvPolynomial TeamLoci TeamLoci.Geometry TeamProjective
open Route04 Route04.PD Route04.Full Route04.Flags
open scoped Classical Topology
variable {n N p : ℕ} {k : Subfield ℂ} {b l z : Vec n} {Y : Set (HSpace n)}
  {L : RowsAt n p} {D : TestPol n p}
open OMA.PairHodge HodgePair.Rel

def baseAt (t : Param n p) : Vec n := t ∘ Sum.inl
def valueAt (t : Param n p) : Vec p := t ∘ Sum.inr
def aim (t : Param n p) := normalized (valueAt t)
def sectionAt (k : Subfield ℂ) (b : Vec n) (Y : Set (HSpace n)) (t : Param n p) :=
  fiber k b Y (baseAt t)
def sheetPt (u : Both n → ℂ) := projPt (u ∘ Sum.inr)

variable {t : Param n p}

lemma param_split (s : Param n p) : Sum.elim (baseAt s) (valueAt s) = s := sum_split s

lemma wide_at (hd : Wide D) (ht : eval t D ≠ 0) :
    baseAt t 0 ≠ 0 ∧ valueAt t 0 ≠ 0 :=
  hd _ _ (by rw [param_split]; exact ht)

lemma base_cont : Continuous (baseAt (n:=n) (p:=p)) :=
  continuous_pi fun _ => continuous_apply _

lemma aim_cont (hv : valueAt t 0 ≠ 0) : ContinuousAt aim t :=
  continuousAt_pi.mpr fun i =>
    (continuous_apply (Sum.inr i.succ)).continuousAt.div
      (continuous_apply (Sum.inr 0)).continuousAt hv

lemma normal_cont (hl : baseAt t 0 ≠ 0) :
    ContinuousAt (fun v : Param n p => normalized (baseAt v)) t :=
  continuousAt_pi.mpr fun i =>
    (continuous_apply (Sum.inl i.succ)).continuousAt.div
      (continuous_apply (Sum.inl 0)).continuousAt hl

lemma proj_base_cont (hl : baseAt t 0 ≠ 0) :
    ContinuousAt (fun v : Param n p => projPt (baseAt v)) t := by
  exact (continuousOn_projPt.continuousAt ((isOpen_ne_fun continuous_id
    continuous_const).mem_nhds (fst_ne hl))).comp' (f:=baseAt) (x:=t) base_cont.continuousAt

lemma sheet_rep {u : Both n → ℂ} (hu : u ∈ spread k b Y) (he : blockProj L u = t)
    (hv : valueAt t 0 ≠ 0) :
    sheetPt u ∈ sectionAt k b Y t ∧ ratios L (sheetPt u) = aim t ∧
    ContinuousAt sheetPt u := by
  have ha : linearProj L (u ∘ Sum.inr) = valueAt t := by rw [← he]; rfl
  have hh := head_ne (L:=L) (z:=u ∘ Sum.inr) (by rw [ha]; exact hv)
  refine ⟨(in_fiber hh).mpr ?_,?_,?_⟩
  · rw [← he]
    exact (sum_split u).symm ▸ hu
  · rw [sheetPt,ratios_norm hh (by rw [ha]; exact hv),ha]; rfl
  exact (continuousOn_projPt.continuousAt ((isOpen_ne_fun continuous_id
    continuous_const).mem_nhds hh)).comp' (f:=fun a : Both n → ℂ => a ∘ Sum.inr) (x:=u)
      (show Continuous (fun a : Both n → ℂ => a ∘ Sum.inr) from
        continuous_pi fun _ => continuous_apply _).continuousAt

lemma normalize_fiber (hl : l 0 ≠ 0) :
    fiber k b Y (Fin.cons 1 (normalized l)) = fiber k b Y l := by
  have he : (Fin.cons 1 (normalized l) : Vec n) = (l 0)⁻¹ • l := by
    funext i
    cases i using Fin.cases with
    | zero => simp [hl]
    | succ i => simp [normalized,inv_mul_eq_div]
  rw [he,fiber_scale (inv_ne_zero hl)]

lemma reverse_motion {T : Type} [TopologicalSpace T] {s : T} {A : T → Set (HSpace n)}
    (h : ProjAlg n (A s)) (hu : ∀ U, IsOpen U → A s ⊆ U → ∀ᶠ v in 𝓝 s, A v ⊆ U)
    (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ v in 𝓝 s, ∃ g : C(HSpace n,HSpace n), MapsTo g (A v) (A s) ∧
      ∀ y ∈ A v, dist y (g y) < δ := by
  obtain ⟨U,f,ho,hU,hf,hm⟩ := projector_retracts h
  have he := hu (U ∩ {y | dist y (f y) < δ})
    (ho.inter (isOpen_lt (continuous_id.dist f.continuous) continuous_const))
    (fun y hy => ⟨hU hy,by change dist y (f y) < δ; rwa [hf y hy,dist_self]⟩)
  exact he.mono fun _ hv => ⟨f,fun _ hy => hm _ (hv hy).1,fun _ hy => (hv hy).2⟩

variable (e : Fin (N+1) ≃ Fin (n+1) × Fin (n+1))
include e in
lemma upper_sections (hl : baseAt t 0 ≠ 0) (U : Set (HSpace n)) (ho : IsOpen U)
    (hs : sectionAt k b Y t ⊆ U) : ∀ᶠ v in 𝓝 t, sectionAt k b Y v ⊆ U := by
  let M := total e k b Y \ (firstSpace e) ⁻¹' U
  have hm : IsCompact M := (Tube.compact (total_alg e k b Y)).inter_right
    (ho.preimage (firstSpace e).continuous).isClosed_compl
  have hn : projPt (baseAt t) ∉ lastSpace e '' M := by
    rintro ⟨x,hx,he⟩
    exact hx.2 (hs (total_fiber e hx.1 he))
  have hv := (proj_base_cont hl).eventually
    ((hm.image (lastSpace e).continuous).isClosed.isOpen_compl.mem_nhds hn)
  filter_upwards [hv,(continuous_apply (.inl (0 : Fin (n+1)) :
    BaseAxes n p)).continuousAt.eventually_ne (x:=t) hl] with v h h0
  intro x hx
  by_contra hh
  obtain ⟨z,hz,hx',rfl⟩ := hx
  exact h ⟨_,⟨⟨z,baseAt v,hz,fst_ne h0,hx',rfl⟩,by
    rw [mem_preimage,first_pair e (fst_ne (v:=baseAt v) h0)]; exact hh⟩,last_pair e hz _⟩

lemma sheet_good {u : Both n → ℂ} (hd : Wide D) (ht : eval t D ≠ 0)
    (hu : u ∈ spread k b Y) (he : blockProj L u = t) :
    embedAt e (baseAt t) (sheetPt u) ∈ good e k b Y L D := by
  subst t
  exact (lift_back e hd hu ht).1

lemma joint_local (hd : Wide D) (hr : RegBlock k b Y L D)
    {a : HSpace N} (ha : a ∈ good e k b Y L D) :
    NearInjective (total e k b Y) (joint e L) a := by
  obtain ⟨W,hw,hi⟩ := joint_injective e hd hr _ ha
  obtain ⟨O,ho,he⟩ := good_open (k:=k) (Y:=Y) (b:=b) (L:=L) e hd
  have hao : a ∈ O := (show a ∈ total e k b Y ∩ O by rwa [← he]).2
  exact ⟨O ∩ W,inter_mem (ho.mem_nhds hao) hw,by rwa [← inter_assoc,← he]⟩

lemma pair_nhds {x : HSpace n} (hl : baseAt t 0 ≠ 0)
    {W : Set (HSpace N)} (hw : W ∈ 𝓝 (embedAt e (baseAt t) x)) :
    ∃ V ∈ 𝓝 x, ∀ᶠ v in 𝓝 t, ∀ a ∈ V, embedAt e (baseAt v) a ∈ W := by
  have h₁ : ContinuousAt (fun a : Param n p × HSpace n => projPt (baseAt a.1)) (t,x) :=
    (proj_base_cont hl).comp' (f:=Prod.fst) (x:=(t,x)) continuousAt_fst
  have hc := (pair_cont e).continuousAt.comp (continuousAt_snd.prodMk h₁)
  have h := hc.preimage_mem_nhds hw
  rw [nhds_prod_eq] at h
  obtain ⟨A,ha,V,hv,hav⟩ := mem_prod_iff.mp h
  exact ⟨V,hv,Filter.Eventually.mono ha fun v h y hy => @hav (v,y) ⟨h,hy⟩⟩

lemma fiber_local (hd : Wide D) (hr : RegBlock k b Y L D)
    (hl : baseAt t 0 ≠ 0) {x : HSpace n}
    (hg : embedAt e (baseAt t) x ∈ good e k b Y L D) :
    ∃ V ∈ 𝓝 x, ∀ᶠ v in 𝓝 t, InjOn (ratios L) (sectionAt k b Y v ∩ V) := by
  obtain ⟨W,hw,hi⟩ := joint_local e hd hr hg
  obtain ⟨V,hv,ha⟩ := pair_nhds e hl hw
  refine ⟨V,hv,?_⟩
  filter_upwards [ha,(continuous_apply (.inl (0 : Fin (n+1)) :
    BaseAxes n p)).continuousAt.eventually_ne (x:=t) hl] with v h h0
  have hn := fst_ne (v:=baseAt v) h0
  have hm (y) (hy : y ∈ sectionAt k b Y v ∩ V) :
      embedAt e (baseAt v) y ∈ total e k b Y ∩ W := ⟨pair_in_total e hy.1 hn,h y hy.2⟩
  intro y hy w hw he
  have hh := hi (hm y hy) (hm w hw)
    (by rw [embed_joint e (l:=baseAt v) h0 hy.1,embed_joint e (l:=baseAt v) h0 hw.1,he])
  simpa only [embedAt,first_pair e hn] using congrArg (firstSpace e) hh
end Incidence
end

-- The global incidence class has a common nonzero reading over all sheets

noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Module Set Filter
open Route04 Route04.PD Route04.Weighted Route04.Flags
open scoped Classical Topology

variable {n N p j : ℕ} {I : Type} {X Z : Set (HSpace n)} {W : Set (HSpace N)}
  {g f : C(HSpace N,HSpace n)} {u : HSpace n} {x : I → HSpace n}
  {z : I → HSpace N} {π : I → ReadingMap n p}
  {q : Dual ℚ (Chain (2*n) (HSpace n))} {L' : Dual ℚ (TopChain n p)}

lemma chart_isolates {x : HSpace n} {π : ReadingMap n p}
    (h : DegreeChart Z x π) :
    ∃ V, Opened Z V ∧ x ∈ V ∧ ∀ y ∈ V, π y = 0 → y = x := by
  obtain ⟨h0,V,D,hv,hx,hd,t,ht⟩ := h
  exact ⟨V,hv,hx,patch_single ⟨t,hd,hv,hx,ht⟩ h0⟩

lemma cap_unit {w : Chain j (HSpace N)} {o : Chain j (HSpace n × HChartSpace p)}
    (d : 2*p+2*n = j) (hX : ProjAlg n X) (hZ : ProjAlg n Z) (hs : Z ⊆ X)
    (hf : MapsTo f W X) (hg : MapsTo g W (ambient n)) (hu : u ∈ ambient n)
    (hy : ∀ a ∈ W, g a = u → f a ∈ Z)
    (hi : ∀ i, ∀ a ∈ W, g a = u → f a = f (z i) → a = z i)
    (huz : ∀ i, g (z i) = u) (hx : ∀ i, f (z i) = x i)
    (hc : ∀ i, DegreeChart Z (x i) (π i))
    (hq : ∀ b ∈ ambient n, ∃ r : Dual ℚ (Chain (2*n) (HSpace n)),
      Cocy (ambient n) r ∧ Away (ambient n \ {b}) r ∧
      (∃ a, ChainIn (ambient n) a ∧ IsCycle a ∧ r a = 1) ∧
      ∀ c, ChainIn (ambient n) c → IsCycle c → q c = r c)
    (hL : Cocy X L') (hz : L' (Cap.response g f d q w) = 0)
    (hw : ChainIn W w) (zw : IsCycle w)
    (ho : Rel (Cap.box (ambient n) (HChartSpace p)) (Cap.box (ambient n) (HChartSpace p) \ {(u,0)}) o)
    (hne : ¬ Bounds (Cap.box (ambient n) (HChartSpace p)) (Cap.box (ambient n) (HChartSpace p) \ {(u,0)}) o)
    (hor : ∀ i, Cap.Germ W (z i) (g.prodMk ((π i).comp f))
      (Cap.box (ambient n) (HChartSpace p)) (u,0) w o) :
    ∃ c o, ChainIn Z c ∧ IsCycle c ∧ L' c = 0 ∧ Rel univ (univ \ {0}) o ∧
      ¬Bounds univ (univ \ {0}) o ∧ Readings Z x π o c 1 := by
  obtain ⟨r,hr,ha,⟨a,hA,za,he⟩,hqr⟩ := hq u hu
  have hc' (i) : DegreeChart Z (f (z i)) (π i) := by rw [hx]; exact hc i
  obtain ⟨c,y,hc,zc,⟨t,ht,het⟩,hy,hny,hy'⟩ := Cap.cap_spread d hX hZ hs hf hg hu
    hy hi huz (fun i => (hc' i).1) (fun i => chart_isolates (hc' i)) hr ha
    (a := a) ⟨hA,zero_border za⟩ (he.trans_ne one_ne_zero) hw zw ho hne hor
  refine ⟨c,y,hc,zc,?_,hy,hny,?_⟩
  · obtain ⟨b,hb,heb⟩ := Cap.change_reading hg hf d q r hqr hw zw
    have h1 := hL _ hb
    have h2 := hL _ ht
    rw [heb,map_sub] at h1
    rw [het,map_sub] at h2
    exact (sub_eq_zero.mp h2).symm.trans ((sub_eq_zero.mp h1).symm.trans hz)
  intro i
  have hi := hy' i
  rw [hx] at hi
  simpa using hi

end Incidence
end

noncomputable section
namespace Incidence
open OMA.S_wp_hodge_conjecture Module Set Filter MvPolynomial TeamLoci TeamLoci.Geometry TeamProjective
open Route04 Route04.PD Route04.Flags
open scoped Classical Topology

variable {n N p : ℕ} {k : Subfield ℂ} {b l : Vec n} {y : Vec p}
  {X Y : Set (HSpace n)} {L : RowsAt n p} {D : TestPol n p}
  {q : Dual ℚ (Chain (2*n) (HSpace n))} {L' : Dual ℚ (TopChain n p)}
  {I : Type} [Finite I] [Nonempty I] {x : I → HSpace n} {π : I → ReadingMap n p}

variable (e : Fin (N+1) ≃ Fin (n+1) × Fin (n+1))

lemma total_last : MapsTo (lastSpace e) (total e k b Y) (ambient n) := by
  rintro _ ⟨z,w,hz,hw,_,rfl⟩
  rw [last_pair e hz]
  exact ⟨w,hw,rfl⟩

lemma last_embed {a : HSpace n} (ha : a ∈ fiber k b Y l) :
    lastSpace e (embedAt e l a) = projPt l := by
  obtain ⟨z,hz,_,rfl⟩ := ha
  exact last_pair e hz _

lemma total_first_sub (hl : l ≠ 0) (hf : MapsTo (firstSpace e) (total e k b Y) X) :
    fiber k b Y l ⊆ X := by
  intro a ha
  have he := hf (pair_in_total e ha hl)
  rwa [first_pair e hl] at he

theorem unit_cycle [IsAlgClosed k] (hi : irr Y) (hb : b ≠ 0) (hX : ProjAlg n X)
    (ht : eval (Sum.elim l y) D ≠ 0) (hd : Wide D) (hr : RegBlock k b Y L D)
    (hq : ∀ a ∈ ambient n, ∃ r : Dual ℚ (Chain (2*n) (HSpace n)),
      Cocy (ambient n) r ∧ Away (ambient n \ {a}) r ∧
      (∃ v, ChainIn (ambient n) v ∧ IsCycle v ∧ r v = 1) ∧
      ∀ c, ChainIn (ambient n) c → IsCycle c → q c = r c)
    (hL : Cocy X L')
    (hz : SmallSupport N (p+n) (total e k b Y) →
      ∀ w, ChainIn (total e k b Y) w → IsCycle w →
      L' (Cap.response (lastSpace e) (firstSpace e) (show 2*p+2*n = 2*(p+n) by omega) q w) = 0)
    (hf : MapsTo (firstSpace e) (total e k b Y) X)
    (hx : ∀ i, x i ∈ fiber k b Y l)
    (hg : ∀ i, embedAt e l (x i) ∈ good e k b Y L D)
    (hy : ∀ i, ratios L (x i) = normalized y)
    (hπ : ∀ i, ∀ᶠ a in 𝓝 (x i), π i a = ratios L a - normalized y) :
    ∃ c o, ChainIn (fiber k b Y l) c ∧ IsCycle c ∧ L' c = 0 ∧
      Rel univ (univ \ {0}) o ∧ ¬Bounds univ (univ \ {0}) o ∧
      Readings (fiber k b Y l) x π o c 1 := by
  have hl := (hd _ _ ht).1
  have hl' := fst_ne hl
  obtain ⟨hu,h0⟩ := Cap.box_base hl
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨hs,hv⟩ := total_size e hi hb hd hr ⟨_,hg i⟩
  let B := total e k b Y \ good e k b Y L D
  let z := fun i => embedAt e l (x i)
  have he : total e k b Y \ B = good e k b Y L D := sdiff_sdiff_cancel_left (good_sub e)
  have hp : Projected (total e k b Y \ B) (joint e L) := he.symm ▸ joint_projected e hd hr
  have hz' (i) : z i ∈ total e k b Y \ B := by rw [he]; exact hg i
  have h1 (i) : firstSpace e (z i) = x i := first_pair e hl' _
  have h2 (i) : lastSpace e (z i) = projPt l := last_embed e (hx i)
  have h3 (i) : ratios L (firstSpace e (z i)) = normalized y := by rw [h1,hy]
  have h4 (i) : ∀ᶠ a in 𝓝 (firstSpace e (z i)), π i a = ratios L a - normalized y := by
    rw [h1]; exact hπ i
  obtain ⟨w,o,hw,zw,ho,hne,hor⟩ := Cap.boxed_cycle (ψ := ratios L) (f := firstSpace e)
    (g := lastSpace e) rfl (total_alg e k b Y) (bad_alg e hd) sdiff_subset hp hv
    (total_last e) hu h0 hz' h2 h3 h4
  have hdeg (i) : DegreeChart (fiber k b Y l) (x i) (π i) :=
    section_degree e hd hr hl (hx i) (hg i) (π i) (by rw [hy]; exact hπ i)
  refine cap_unit (show 2*p+2*n = 2*(p+n) by omega) hX fiber_alg (total_first_sub e hl' hf)
    hf (total_last e) hu (fun _ h => total_fiber e h) ?_ h2 h1 hdeg hq hL
    (hz hs w hw zw) hw zw ho hne hor
  intro i a ha ha' ha''
  rw [← total_consistent e k b Y ha,ha',ha'',h1]
  rfl

end Incidence
end

-- FieldLine

noncomputable section
namespace Incidence.Rational
open TeamLoci TeamLoci.Motion MvPolynomial Set
open scoped Classical BigOperators
variable {k : Subfield ℂ} {A I J : Type} {n : ℕ}
abbrev liftPol (k : Subfield ℂ) (I : Type) : MvPolynomial I k →+* MvPolynomial I ℂ :=
  MvPolynomial.map (algebraMap k ℂ)
def Defined (k : Subfield ℂ) (f : MvPolynomial I ℂ) : Prop :=
  ∃ g, liftPol k I g = f
lemma defined_X (k : Subfield ℂ) (i : I) : Defined k (X i) := ⟨X i, map_X _ _⟩

def kDirection (f : MvPolynomial (J ⊕ Fin n) k) (v : Fin n → k) : MvPolynomial J k :=
  eval₂Hom C (Sum.elim X (fun i => C (v i))) f

lemma Defined.direction {f : Motion.Pol J n} (h : Defined k f) {v : V n}
    (hv : ∀ i, v i ∈ k) : Defined k (atDirection f v) := by
  obtain ⟨g,rfl⟩ := h
  let w := fun i => (⟨v i,hv i⟩ : k)
  have e : (liftPol k J).comp (eval₂Hom C (Sum.elim X (fun i => C (w i)))) =
      (eval₂Hom C (Sum.elim X (fun i => C (v i)))).comp (liftPol k (J ⊕ Fin n)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [liftPol]
    rintro (j|i) <;> simp [liftPol,w]
    rfl
  exact ⟨kDirection g w,DFunLike.congr_fun e g⟩

section
open Polynomial
abbrev kPol (k : Subfield ℂ) (J : Type) (n : ℕ) := MvPolynomial (J ⊕ Fin n) k

def kLineMap (k : Subfield ℂ) (J : Type) (v : Fin (n+1) → k) :
    kPol k J (n+1) →+* Polynomial (kPol k J n) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (Sum.elim (fun i => Polynomial.C (MvPolynomial.X (.inl i)))
      (fun i => Polynomial.C (Fin.cons (α := fun _ : Fin (n+1) => kPol k J n) (0 : kPol k J n)
        (fun j : Fin n => (MvPolynomial.X (Sum.inr j) : kPol k J n)) i) +
        Polynomial.X * Polynomial.C (MvPolynomial.C (v i))))

def cLineMap (J : Type) (v : V (n+1)) :
    Motion.Pol J (n+1) →+* Polynomial (Motion.Pol J n) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (Sum.elim (fun i => Polynomial.C (MvPolynomial.X (.inl i)))
      (fun i => Polynomial.C (Fin.cons (α := fun _ : Fin (n+1) => Motion.Pol J n) (0 : Motion.Pol J n)
        (fun j : Fin n => (MvPolynomial.X (Sum.inr j) : Motion.Pol J n)) i) +
        Polynomial.X * Polynomial.C (MvPolynomial.C (v i))))

lemma line_map (f : kPol k J (n+1)) (v : V (n+1)) (hv : ∀ i, v i ∈ k) :
    (kLineMap k J (fun i => ⟨v i,hv i⟩) f).map (liftPol k _) =
      linePoly (liftPol k _ f) v := by
  have e : (Polynomial.mapRingHom (liftPol k _)).comp (kLineMap k J (fun i => ⟨v i,hv i⟩)) =
      (cLineMap J v).comp (liftPol k _) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [liftPol,kLineMap,cLineMap]
    rintro (j|i)
    · simp [liftPol,kLineMap,cLineMap]
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [liftPol,kLineMap,cLineMap] <;> rfl
  exact DFunLike.congr_fun e f

lemma defined_lower [Fintype A] {F : A → Motion.Pol J (n+1)} (hf : ∀ a, Defined k (F a))
    (d : A → ℕ) {v : V (n+1)} (hv : ∀ i, v i ∈ k) (m : ℕ) :
    Defined k (lowerPol F d v m) := by
  choose G hG using hf
  let P := ∏ a, kLineMap k J (fun i => ⟨v i,hv i⟩) (G a)
  have e : P.map (liftPol k _) = ∏ a, linePoly (F a) v := by
    change Polynomial.mapRingHom (liftPol k _) (∏ a, _) = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    exact (line_map (G a) v hv).trans (congrArg (fun p => linePoly p v) (hG a))
  refine ⟨(differenceResultant P (Fintype.card (Idx d))).coeff m,?_⟩
  rw [← Polynomial.coeff_map,differenceResultant_map,e]
  rfl
end
end Incidence.Rational
end

-- FieldControl

-- Rational coefficient variant of the Apache-2.0 control proof in TeamLoci.Motion.
noncomputable section
namespace Incidence.Rational
open TeamLoci TeamLoci.Motion MvPolynomial Set Filter
open scoped Classical Topology BigOperators
variable {k : Subfield ℂ} {A I J : Type} {n : ℕ} {U : Set (J → ℂ)}

def patchK (q : MvPolynomial J k) :=
  {u : J → ℂ | aeval u q ≠ 0}

def ControlK (k : Subfield ℂ) (J : Type) (n : ℕ) :=
  ∀ (A : Type) [Fintype A] (F : A → Motion.Pol J n) (d : A → ℕ),
    (∀ a, Defined k (F a)) → ∀ q : MvPolynomial J k, q ≠ 0 →
      (∀ u ∈ patchK q, ∀ i, Hom (F i) u (d i)) →
      ∃ r : MvPolynomial J k, r ≠ 0 ∧ patchK r ⊆ patchK q ∧ Control F (patchK r)

lemma eval_lift (u : J → ℂ) (q : MvPolynomial J k) :
    eval u (liftPol k _ q) = aeval u q := by
  rw [liftPol,eval_map,aeval_def]

lemma patch_directionK [Fintype A] {q : MvPolynomial J k} (hq : q ≠ 0)
    (F : A → Motion.Pol J n) (hF : ∀ a, Defined k (F a)) (v : V n) (hv : ∀ i, v i ∈ k)
    (h : ∀ a, ∃ u ∈ patchK q, value (F a) u v ≠ 0) :
    ∃ r : MvPolynomial J k, r ≠ 0 ∧ patchK r ⊆ patchK q ∧
      ∀ u ∈ patchK r, ∀ a, value (F a) u v ≠ 0 := by
  choose G hG using fun a => (hF a).direction hv
  have he (u : J → ℂ) (a : A) : aeval u (G a) = value (F a) u v := by
    rw [← eval_lift,hG,eval_atDirection]
  have hn : (∏ a, G a) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun a _ ha => ?_
    obtain ⟨u,_,hu⟩ := h a
    apply hu
    rw [← he,ha,map_zero]
  refine ⟨q * ∏ a, G a,mul_ne_zero hq hn,?_,?_⟩
  · intro u hu
    change aeval u (q * ∏ a, G a) ≠ 0 at hu
    rw [map_mul] at hu
    exact left_ne_zero_of_mul hu
  intro u hu a
  change aeval u (q * ∏ a, G a) ≠ 0 at hu
  rw [map_mul,map_prod] at hu
  rw [← he]
  exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hu) a (Finset.mem_univ _)

lemma common_directionK (k : Subfield ℂ) [Fintype A] (F : A → Motion.Pol J (n+1)) (d : A → ℕ)
    (h : ∀ u ∈ U, ∀ i, Hom (F i) u (d i)) (ha : ∀ i, Active F U i) :
    ∃ v : V (n+1), v 0 = 1 ∧ (∀ j, v j ∈ k) ∧ ∀ i, ∃ u ∈ U, value (F i) u v ≠ 0 := by
  choose u hu z hz using ha
  let G := fun i => atParameter (F i) (u i)
  have hg : (∏ i, G i) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ he => hz i ?_
    rw [← eval_atParameter,show atParameter (F i) (u i) = 0 from he,map_zero]
  have hex : ∃ w : V (n+1), (∀ j, w j ∈ k) ∧ eval w (X 0 * ∏ i, G i) ≠ 0 := by
    by_contra! hbad
    apply mul_ne_zero (X_ne_zero 0) hg
    refine MvPolynomial.funext_set (fun _ => (k : Set ℂ)) (fun _ => ?_) ?_
    · exact Set.infinite_coe_iff.mp (inferInstanceAs (Infinite k))
    intro x hx
    rw [map_zero]
    exact hbad x (fun i => hx i (mem_univ i))
  obtain ⟨w,hkw,hw⟩ := hex
  rw [map_mul,eval_X,map_prod] at hw
  have hw0 := left_ne_zero_of_mul hw
  refine ⟨(w 0)⁻¹ • w,by rw [Pi.smul_apply,smul_eq_mul,inv_mul_cancel₀ hw0],
    fun j => k.mul_mem (k.inv_mem (hkw 0)) (hkw j),?_⟩
  intro i
  refine ⟨u i,hu i,?_⟩
  rw [h _ (hu i) i _ _ (inv_ne_zero hw0)]
  apply mul_ne_zero (pow_ne_zero _ (inv_ne_zero hw0))
  rw [← eval_atParameter]
  exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hw) i (Finset.mem_univ _)

lemma stepK [Fintype A] (F : A → Motion.Pol J (n+1)) (d : A → ℕ) [Nonempty (Idx d)]
    (hF : ∀ a, Defined k (F a)) (ih : ControlK k J n) (q : MvPolynomial J k) (hq : q ≠ 0)
    (h : ∀ u ∈ patchK q, ∀ i, Hom (F i) u (d i)) (v : V (n+1))
    (hv : v 0 = 1) (hvk : ∀ i, v i ∈ k) (hne : ∀ u ∈ patchK q, ∀ i, value (F i) u v ≠ 0) :
    ∃ r : MvPolynomial J k, r ≠ 0 ∧ patchK r ⊆ patchK q ∧ Control F (patchK r) := by
  let D := fun k : tests d => lowerPol F d v k.val
  obtain ⟨r,hr,hrq,hc⟩ := ih (tests d) D (fun k => count d - k.val)
    (fun i => defined_lower hF d hvk i.val) q hq
    (fun u hu k => lower_hom (h u hu) (hne u hu) k.val)
  refine ⟨r,hr,hrq,?_⟩
  intro u hu ε hε
  obtain ⟨η,hη,up⟩ := upgrade F d hv hε
  obtain ⟨W,hW,hc'⟩ := hc u hu η hη
  let N := {w | ∀ i, Motion.Rel η (value (F i) u v) (value (F i) w v)}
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

lemma generic_zeroK : ControlK k J 0 := by
  intro A _ F _ hF q hq _
  let B := {i // Active F (patchK q) i}
  let G : B → Motion.Pol J 0 := fun i => F i.val
  have hg : ∀ i, ∃ u ∈ patchK q, value (G i) u 0 ≠ 0 := by
    intro i
    obtain ⟨u,hu,z,hz⟩ := i.property
    rw [Subsingleton.elim z 0] at hz
    exact ⟨u,hu,hz⟩
  obtain ⟨r,hr,hs,hh⟩ := patch_directionK hq G (fun i => hF i.val) 0 (fun _ => k.zero_mem) hg
  exact ⟨r,hr,hs,control_active hs id (fun _ => rfl) (Motion.control_zero G hh)⟩

lemma generic_succK (ih : ControlK k J n) : ControlK k J (n+1) := by
  intro A _ F d hF q hq hhom
  let B := {i // Active F (patchK q) i}
  let G : B → Motion.Pol J (n+1) := fun i => F i.val
  let D : B → ℕ := fun i => d i.val
  obtain ⟨v,hv,hvk,hw⟩ := common_directionK k (U := patchK q) G D
    (fun u hu i => hhom u hu i.val) (fun i => i.property)
  obtain ⟨r,hr,hs,hh⟩ := patch_directionK hq G (fun i => hF i.val) v hvk hw
  let H : Option B → Motion.Pol J (n+1) := fun i => i.elim (X (.inr 0)) G
  let E : Option B → ℕ := fun i => i.elim 1 D
  have ha (u : J → ℂ) (hu : u ∈ patchK r) (i : Option B) :
      Hom (H i) u (E i) := by
    cases i with
    | none =>
      intro z c _
      simp [H,E,value]
    | some j => exact hhom _ (hs hu) j.val
  have hb (u : J → ℂ) (hu : u ∈ patchK r) (i : Option B) : value (H i) u v ≠ 0 := by
    cases i with
    | none => simp [H,value,hv]
    | some j => exact hh _ hu j
  let : Nonempty (Σ a, Fin (E a)) := ⟨⟨none,⟨0,Nat.zero_lt_one⟩⟩⟩
  have hH : ∀ i, Defined k (H i) := by
    rintro (_|i)
    · exact defined_X _ _
    exact hF i.val
  obtain ⟨p,hp',hs',hc⟩ := stepK H E hH ih r hr ha v hv hvk hb
  have hsub := hs'.trans hs
  exact ⟨p,hp',hsub,control_active hsub some (fun _ => rfl) hc⟩

theorem field_control (k : Subfield ℂ) (J : Type) (n : ℕ) : ControlK k J n := by
  induction n with
  | zero => exact generic_zeroK
  | succ _ ih => exact generic_succK ih

end Incidence.Rational
end

-- FieldMotion

noncomputable section
namespace Incidence.Rational
open TeamLoci TeamLoci.Motion MvPolynomial Set Filter Metric OMA.S_wp_hodge_conjecture
open scoped Classical Topology BigOperators
variable {k : Subfield ℂ} {J : Type} {n : ℕ}

lemma field_coordinates (F : Finset (Motion.Pol J n)) (hf : ∀ f ∈ F, Defined k f)
    (hF : ∀ f ∈ F, ∃ d, ∀ u, Hom f u d) :
    ∃ r : MvPolynomial J k, r ≠ 0 ∧ Control (withCoordinates F) (patchK r) := by
  choose d hd using (fun f : F => hF f f.property)
  have he : ∀ u ∈ patchK (1 : MvPolynomial J k), ∀ i,
      Hom (withCoordinates F i) u (Sum.elim d (fun _ => 1) i) := by
    rintro u _ (f|i)
    · exact hd f u
    intro z c _
    simp [withCoordinates,value]
  have hk : ∀ i, Defined k (withCoordinates F i) := by
    rintro (f|i)
    · exact hf f f.property
    exact defined_X _ _
  obtain ⟨r,hr,_,hc⟩ := field_control k J n _ _ _ hk 1 one_ne_zero he
  exact ⟨r,hr,hc⟩

theorem field_motion [Fintype J] (F : Finset (Motion.Pol J (n+1)))
    (hf : ∀ f ∈ F, Defined k f) (hF : ∀ f ∈ F, ∃ d, ∀ u, Hom f u d) :
    ∃ r : MvPolynomial J k, r ≠ 0 ∧ ∀ u : J → ℂ, aeval u r ≠ 0 →
     ∀ ε : ℝ, 0 < ε → ∀ᶠ v in 𝓝 u,
       ∃ g : UnitVec n → Vec n, Continuous g ∧
         (∀ z w : UnitVec n, ∀ c : ℂ, ‖c‖ = 1 → w.val = c • z.val → g w = c • g z) ∧
         (∀ z, dist z.val (g z) < ε) ∧
         ∀ z, (∀ f ∈ F, eval (Sum.elim u z.val) f = 0) →
           ∀ f ∈ F, eval (Sum.elim v (g z)) f = 0 := by
  obtain ⟨r,hr,hc⟩ := field_coordinates F hf hF
  refine ⟨r,hr,?_⟩
  intro u hu ε he
  obtain ⟨W,hW,h⟩ := hc u hu _ (half_pos he)
  have hn : patchK r ∈ 𝓝 u := by
    simp only [patchK,← eval_lift] at *
    exact (continuous_pol_eval (liftPol k _ r)).continuousAt.eventually_ne hu
  obtain ⟨δ,hδ,hm⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hn hW)
  let S := Metric.closedBall u δ
  have hS : S ∈ 𝓝 u := Metric.closedBall_mem_nhds u hδ
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp
    (convex_closedBall u δ).isPreconnected
  obtain ⟨g,hg',_,heq,hd⟩ := h S Subtype.val continuous_subtype_val (fun w => hm w.property)
    ⟨u,mem_of_mem_nhds hS⟩ rfl
  filter_upwards [hS] with v hv
  let w : S := ⟨v,hv⟩
  refine ⟨fun z => g (w,z.val),hg'.comp (continuous_const.prodMk continuous_subtype_val),
    ?_,fun z => coordinate_distance he (hd w z.val),fun z => TeamLoci.control_zero (hd w z.val)⟩
  intro z z' c hn' hc'
  change g (w,z'.val) = c • g (w,z.val)
  rw [hc',heq w z.val c (norm_ne_zero_iff.mp (hn' ▸ one_ne_zero))]

lemma project_extend {g : UnitVec n → Vec n} (hg : Continuous g)
    (hneq : ∀ z, g z ≠ 0)
    (heq : ∀ z w : UnitVec n, ∀ c : ℂ, ‖c‖ = 1 → w.val = c • z.val → g w = c • g z) :
    ∃ h : C(HSpace n,HSpace n), ∀ z : UnitVec n, h (projPt z.val) = projPt (g z) := by
  let : TietzeExtension.{0,0} ℂ := TietzeExtension.of_homeo Complex.equivRealProdCLM.toHomeomorph
  obtain ⟨h,hc,he⟩ := descend_motion hg hneq heq
  obtain ⟨G,hG⟩ := Route04.PD.extend_map (isCompact_range point_cont).isClosed hc
  exact ⟨G,fun z => (hG (show projPt z.val ∈ _ from ⟨z,rfl⟩)).trans (he z)⟩

end Incidence.Rational
end

section

-- Credit: @kimihiro64. The induction follows the rational control
-- argument of Xavier Butler (PR 411709), relative to the algebraic
-- relations of the chosen tuple instead of the whole affine space.
open TeamLoci TeamLoci.Motion MvPolynomial Set Filter Incidence Incidence.Rational
open scoped Classical Topology
noncomputable section
namespace ConjugateSupport

variable {k : Subfield Complex} {A J : Type} {n : Nat} {a : J -> Complex}

abbrev locus (k : Subfield Complex) (a : J -> Complex) := cloud k {a}

def patch (a : J -> Complex) (q : MvPolynomial J k) :=
  Inter.inter (locus k a) (patchK q)

lemma vanishes {q : MvPolynomial J k} (hq : aeval a q = 0) {u}
    (hu : Membership.mem (locus k a) u) : aeval u q = 0 := by
  apply hu q
  rw [mem_vanishingIdeal_iff]
  intro z hz
  rw [show z = a from hz]
  exact hq

lemma anchor (k : Subfield Complex) (a : J -> Complex) :
    Membership.mem (locus k a) a :=
  zeroLocus_vanishingIdeal_le _ (Set.mem_singleton a)

def Relative (k : Subfield Complex) (a : J -> Complex) (n : Nat) :=
  forall (A : Type) [Fintype A] (F : A -> Motion.Pol J n) (d : A -> Nat),
    (forall i, Defined k (F i)) -> forall q : MvPolynomial J k, Not (aeval a q = 0) ->
      (forall u, Membership.mem (patch a q) u -> forall i, Hom (F i) u (d i)) ->
      Exists fun r : MvPolynomial J k => And (Not (aeval a r = 0))
        (And (patch a r <= patch a q) (Control F (patch a r)))

lemma narrow [Fintype A] {q : MvPolynomial J k} (hq : Not (aeval a q = 0))
    (F : A -> Motion.Pol J n) (hF : forall i, Defined k (F i))
    (v : V n) (hv : forall i, Membership.mem k (v i))
    (h : forall i, Exists fun u => And (Membership.mem (patch a q) u)
      (Not (value (F i) u v = 0))) :
    Exists fun r : MvPolynomial J k => And (Not (aeval a r = 0))
      (And (patch a r <= patch a q) (forall u, Membership.mem (patch a r) u ->
        forall i, Not (value (F i) u v = 0))) := by
  choose G hG using fun i => (hF i).direction hv
  have he (u : J -> Complex) (i : A) : aeval u (G i) = value (F i) u v := by
    rw [<- eval_lift, hG, eval_atDirection]
  have each (i) : Not (aeval a (G i) = 0) := by
    intro bad
    refine (h i).elim fun u hu => hu.2 ?_
    rw [<- he]
    exact vanishes bad hu.1.1
  refine Exists.intro (q * Finset.univ.prod G) (And.intro ?_ (And.intro ?_ ?_))
  . rw [map_mul, map_prod]
    exact mul_ne_zero hq (Finset.prod_ne_zero_iff.mpr (fun i _ => each i))
  . intro u hu
    have ne : Not (aeval u (q * Finset.univ.prod G) = 0) := hu.2
    rw [map_mul] at ne
    exact And.intro hu.1 (left_ne_zero_of_mul ne)
  . intro u hu i
    have ne : Not (aeval u (q * Finset.univ.prod G) = 0) := hu.2
    rw [map_mul, map_prod] at ne
    rw [<- he]
    exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ne) _ (Finset.mem_univ _)

lemma liftControl [Fintype A] (F : A -> Motion.Pol J (n+1))
    (d : A -> Nat) [Nonempty (Idx d)] (hF : forall i, Defined k (F i))
    (ih : Relative k a n) (q : MvPolynomial J k) (hq : Not (aeval a q = 0))
    (h : forall u, Membership.mem (patch a q) u -> forall i, Hom (F i) u (d i))
    (v : V (n+1)) (hv : v 0 = 1) (hvk : forall i, Membership.mem k (v i))
    (hne : forall u, Membership.mem (patch a q) u -> forall i,
      Not (value (F i) u v = 0)) :
    Exists fun r : MvPolynomial J k => And (Not (aeval a r = 0))
      (And (patch a r <= patch a q) (Control F (patch a r))) := by
  let D := fun i : tests d => lowerPol F d v i.val
  have next := ih (tests d) D (fun i => count d - i.val)
    (fun i => defined_lower hF d hvk i.val) q hq
    (fun u hu i => lower_hom (h u hu) (hne u hu) i.val)
  refine next.elim fun r hr => Exists.intro r (And.intro hr.1 (And.intro hr.2.1 ?_))
  intro u hu eps pos
  refine (upgrade F d hv pos).elim fun delta hd => ?_
  refine (hr.2.2 u hu delta hd.1).elim fun W hw => ?_
  let N := {w | forall i, Motion.Rel delta (value (F i) u v) (value (F i) w v)}
  have near : Membership.mem (nhds u) N := by
    apply eventually_all.mpr
    intro i
    have hc : Continuous (fun w => value (F i) w v) :=
      cont_value _ continuous_id continuous_const
    have ht : Tendsto (fun w => Norm.norm (value (F i) w v - value (F i) u v))
        (nhds u) (nhds 0) := by
      simpa using ((hc.sub (continuous_const (y := value (F i) u v))).norm.tendsto u)
    exact ht.eventually_le_const (mul_pos hd.1 (norm_pos_iff.mpr (hne u (hr.2.1 hu) i)))
  refine Exists.intro (Inter.inter W N) (And.intro (inter_mem hw.1 near) ?_)
  intro S _ _ _ _ t ht htw s hs
  subst u
  exact hd.2 S t s ht (fun w => h _ (hr.2.1 (htw w).1))
    (fun w => hne _ (hr.2.1 (htw w).1)) (fun w => (htw w).2.2)
    (hw.2 S t ht (fun w => And.intro (htw w).1 (htw w).2.1) s rfl)

lemma start : Relative k a 0 := by
  intro A _ F _ hF q hq _
  let B := {i // Active F (patch a q) i}
  let G : B -> Motion.Pol J 0 := fun i => F i.val
  have hg (i) : Exists fun u => And (Membership.mem (patch a q) u)
      (Not (value (G i) u 0 = 0)) := by
    refine i.property.elim fun u hu => Exists.intro u (And.intro hu.1 ?_)
    refine hu.2.elim fun z hz => ?_
    rw [Subsingleton.elim z 0] at hz
    exact hz
  refine (narrow hq G (fun i => hF i.val) 0 (fun _ => k.zero_mem) hg).elim fun r hr => ?_
  exact Exists.intro r (And.intro hr.1 (And.intro hr.2.1
    (control_active hr.2.1 id (fun _ => rfl) (Motion.control_zero G hr.2.2))))

lemma step (ih : Relative k a n) : Relative k a (n+1) := by
  intro A _ F d hF q hq hom
  let B := {i // Active F (patch a q) i}
  let G : B -> Motion.Pol J (n+1) := fun i => F i.val
  let D : B -> Nat := fun i => d i.val
  refine (common_directionK k (U := patch a q) G D
    (fun u hu i => hom u hu i.val) (fun i => i.property)).elim fun v hv => ?_
  refine (narrow hq G (fun i => hF i.val) v hv.2.1 hv.2.2).elim fun r hr => ?_
  let H : Option B -> Motion.Pol J (n+1) := fun i => i.elim (X (Sum.inr 0)) G
  let E : Option B -> Nat := fun i => i.elim 1 D
  have hh (u) (hu : Membership.mem (patch a r) u) (i : Option B) :
      Hom (H i) u (E i) := by
    cases i with
    | none =>
      intro z c _
      simp [H, E, value]
    | some j => exact hom _ (hr.2.1 hu) j.val
  have hn (u) (hu : Membership.mem (patch a r) u) (i : Option B) :
      Not (value (H i) u v = 0) := by
    cases i with
    | none => simp [H, value, hv.1]
    | some j => exact hr.2.2 _ hu j
  letI : Nonempty (Idx E) :=
    Nonempty.intro (Sigma.mk none (Fin.mk 0 (Nat.zero_lt_one)))
  have defined (i) : Defined k (H i) := by
    cases i with
    | none => exact defined_X _ _
    | some j => exact hF j.val
  refine (liftControl H E defined ih r hr.1 hh v hv.1 hv.2.1 hn).elim fun p hp => ?_
  have sub := Set.Subset.trans hp.2.1 hr.2.1
  exact Exists.intro p (And.intro hp.1 (And.intro sub
    (control_active sub some (fun _ => rfl) hp.2.2)))

theorem relative (k : Subfield Complex) (a : J -> Complex) (n : Nat) : Relative k a n := by
  induction n with
  | zero => exact start
  | succ _ ih => exact step ih

end ConjugateSupport
end
end

section

open TeamLoci Incidence HodgePair.RealAlg MvPolynomial Set Filter
open scoped Topology Classical
noncomputable section
namespace ConjugateSupport

variable {J : Type} [Fintype J]

-- Put a small neighborhood of u on the upper half of a sphere with
-- one spare real coordinate. The algebraic equations do not depend
-- on that coordinate. This also covers singular parameter points.
abbrev Ax (J : Type) := Option (Prod J Bool)

def unpackAt (u v : J -> Complex) : Prod J Bool -> Real := unpack (v-u)
def cost (u v : J -> Complex) := Finset.univ.sum (fun i => (unpackAt u v i)^2)
def embedAt (u v : J -> Complex) : Ax J -> Real :=
  fun i => i.elim (Real.sqrt (1 - cost u v)) (unpackAt u v)
def readAt (u : J -> Complex) (x : Ax J -> Real) :=
  u + pack (fun i => x (some i))

lemma readEmbed (u v : J -> Complex) : readAt u (embedAt u v) = v := by
  change u + pack (unpack (v-u)) = v
  rw [pack_unpack, add_sub_cancel]

lemma readCont (u : J -> Complex) : Continuous (readAt u) := by
  have sub : Continuous (fun x : Ax J -> Real => fun i : Prod J Bool => x (some i)) :=
    continuous_pi (fun i => continuous_apply (some i))
  exact continuous_const.add (continuous_pack.comp sub)

lemma costCont (u : J -> Complex) : Continuous (cost u) := by
  have c : Continuous (unpackAt u) := continuous_unpack.comp (continuous_id.sub continuous_const)
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp c).pow 2

lemma embedCont (u : J -> Complex) : Continuous (embedAt u) := by
  apply continuous_pi
  intro i
  cases i with
  | none => exact (continuous_const.sub (costCont u)).sqrt
  | some j =>
    have c : Continuous (unpackAt u) := continuous_unpack.comp (continuous_id.sub continuous_const)
    exact (continuous_apply j).comp c

lemma embedNorm (u v : J -> Complex) (h : cost u v < 1) :
    Finset.univ.sum (fun i => (embedAt u v i)^2) = 1 := by
  rw [Fintype.sum_option]
  change Real.sqrt (1 - cost u v) ^ 2 + cost u v = 1
  rw [Real.sq_sqrt (sub_nonneg.mpr h.le), sub_add_cancel]

lemma basePenalty (u : J -> Complex) (L : Ideal (MvPolynomial J Complex)) :
    Penalty (fun v : Ax J -> Real => Membership.mem (zeroLocus Complex L) (readAt u v)) := by
  have co (j : J) : CPoly (fun v => readAt u v j) := by
    have c : CPoly (fun v : Ax J -> Real => pack (fun i : Prod J Bool => v (some i)) j) :=
      And.intro (PolyFn.coord (some (j,true))) (PolyFn.coord (some (j,false)))
    exact (CPoly.const (u j)).add c
  refine (Elim.finite_equations (L : Set (MvPolynomial J Complex))).elim fun F hf => ?_
  have eq : (fun v : Ax J -> Real => Membership.mem (zeroLocus Complex L) (readAt u v)) =
      (fun v => forall p, Membership.mem F p -> eval (readAt u v) p = 0) := by
    funext v
    apply propext
    change (forall p, Membership.mem L p -> aeval (readAt u v) p = 0) <-> _
    simp only [aeval_eq_eval]
    exact hf _
  rw [eq]
  exact Penalty.finite F (fun p _ => (CPoly.eval (z := readAt u) co p).penalty)

lemma localProjection (L : Ideal (MvPolynomial J Complex))
    (u : J -> Complex) (hu : Membership.mem (zeroLocus Complex L) u) :
    Exists fun f : (J -> Complex) -> J -> Complex =>
      And (Continuous f) (Filter.Eventually (fun v =>
        And (Membership.mem (zeroLocus Complex L) (f v))
          (Membership.mem (zeroLocus Complex L) v -> f v = v)) (nhds u)) := by
  have small : cost u u < 1 := by simp [cost, unpackAt, unpack]
  refine (basePenalty u L).sphere.elim fun U data => ?_
  refine data.elim fun r hr => ?_
  have mem : Membership.mem U (embedAt u u) :=
    hr.2.2.1 (And.intro (embedNorm _ _ small) (by rw [readEmbed]; exact hu))
  let f := fun v => readAt u (r (embedAt u v))
  have cf : Continuous f := (readCont u).comp (hr.1.comp (embedCont u))
  refine Exists.intro f (And.intro cf ?_)
  have near : Filter.Eventually (fun v => Membership.mem U (embedAt u v)) (nhds u) :=
    (embedCont u).continuousAt.preimage_mem_nhds (hr.2.1.mem_nhds mem)
  filter_upwards [near, (costCont u).continuousAt.eventually_lt_const small] with v hv low
  refine And.intro (hr.2.2.2.2 _ hv).2 ?_
  intro hit
  have fixed : r (embedAt u v) = embedAt u v :=
    hr.2.2.2.1 _ (And.intro (embedNorm _ _ low) (by rw [readEmbed]; exact hit))
  unfold f
  rw [fixed, readEmbed]

end ConjugateSupport
end
end

section

open TeamLoci TeamLoci.Motion MvPolynomial Set Filter Metric Incidence Incidence.Rational
open scoped Classical Topology
noncomputable section
namespace ConjugateSupport

variable {J : Type} {n : Nat} {k : Subfield Complex} {a : J -> Complex}

lemma coordinates (a : J -> Complex) (F : Finset (Motion.Pol J n))
    (hf : forall f, Membership.mem F f -> Defined k f)
    (hF : forall f, Membership.mem F f -> Exists fun d => forall u, Hom f u d) :
    Exists fun r : MvPolynomial J k =>
      And (Not (aeval a r = 0)) (Control (withCoordinates F) (patch a r)) := by
  choose d hd using fun f : F => hF f f.property
  have he : forall u, Membership.mem (patch a (1 : MvPolynomial J k)) u ->
      forall i, Hom (withCoordinates F i) u (Sum.elim d (fun _ => 1) i) := by
    intro u _ i
    cases i with
    | inl f => exact hd f u
    | inr i =>
      intro z c _
      simp [withCoordinates, value]
  have hk (i) : Defined k (withCoordinates F i) := by
    cases i with
    | inl f => exact hf f f.property
    | inr i => exact defined_X _ _
  refine (relative k a n _ _ _ hk 1 (by simp) he).elim fun r hr => ?_
  exact Exists.intro r (And.intro hr.1 hr.2.2)

variable [Fintype J]

-- A small ambient ball is connected. Its continuous projection into
-- the locus suffices as the entire parameter map in Control.
lemma localModel (q : MvPolynomial J k) (u : J -> Complex)
    (hu : Membership.mem (patch a q) u) {W : Set (J -> Complex)}
    (hw : Membership.mem (nhds u) W) :
    Exists fun t : (J -> Complex) -> J -> Complex =>
      And (Continuous t) (And (t u = u) (Filter.Eventually (fun v =>
        And (Membership.mem (Inter.inter (patch a q) W) (t v))
          (Membership.mem (locus k a) v -> t v = v)) (nhds u))) := by
  let L := vanishingIdeal Complex (locus k a)
  have eq : zeroLocus Complex L = locus k a := closure_eq _
  have huL : Membership.mem (zeroLocus Complex L) u := eq.symm.subset hu.1
  refine (localProjection L u huL).elim fun t ht => ?_
  have fix : t u = u := (ht.2.self_of_nhds).2 huL
  have near : Membership.mem (nhds u) (patchK q) := by
    have nz : Not (eval u (liftPol k _ q) = 0) := by
      rw [eval_lift]
      exact hu.2
    filter_upwards [(continuous_pol_eval (liftPol k _ q)).continuousAt.eventually_ne nz]
      with w hw'
    rw [eval_lift] at hw'
    exact hw'
  have tend : Tendsto t (nhds u) (nhds u) := by
    simpa only [fix] using ht.1.tendsto u
  refine Exists.intro t (And.intro ht.1 (And.intro fix ?_))
  filter_upwards [ht.2, tend.eventually (show Filter.Eventually
    (fun z => Membership.mem (Inter.inter (patchK q) W) z) (nhds u) from
      inter_mem near hw)] with v hv hh
  exact And.intro (And.intro (And.intro (eq.subset hv.1) hh.1) hh.2)
    (fun g => hv.2 (eq.symm.subset g))

lemma fieldMove {F : Finset (Motion.Pol J (n+1))} {q : MvPolynomial J k}
    (ctrl : Control (withCoordinates F) (patch a q)) (u : J -> Complex)
    (hu : Membership.mem (patch a q) u) (eps : Real) (pos : 0 < eps) :
    Filter.Eventually (fun v => Membership.mem (locus k a) v ->
      Exists fun g : UnitVec n -> Vec n =>
      And (Continuous g) (And
        (forall z w : UnitVec n, forall c : Complex, Norm.norm c = 1 ->
          w.val = HSMul.hSMul c z.val -> g w = HSMul.hSMul c (g z))
        (And (forall z, dist z.val (g z) < eps)
          (forall z, (forall f, Membership.mem F f -> value f u z.val = 0) ->
            forall f, Membership.mem F f -> value f v (g z) = 0)))) (nhds u) := by
  refine (ctrl u hu _ (half_pos pos)).elim fun W hw => ?_
  refine (localModel q u hu hw.1).elim fun t ht => ?_
  refine (Metric.nhds_basis_closedBall.mem_iff.mp ht.2.2).elim fun r hr => ?_
  let S := closedBall u r
  have ns : Membership.mem (nhds u) S := closedBall_mem_nhds u hr.1
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  letI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp
    (convex_closedBall u r).isPreconnected
  let s : S := Subtype.mk u (mem_of_mem_nhds ns)
  let phi (w : S) := t w.val
  refine (hw.2 S phi (ht.1.comp continuous_subtype_val)
    (fun w => (hr.2 w.property).1) s ht.2.1).elim fun g hg => ?_
  filter_upwards [ns] with v hv
  intro hit
  let w : S := Subtype.mk v hv
  have atV : phi w = v := (hr.2 hv).2 hit
  have bound := hg.2.2.2 w
  rw [atV] at bound
  refine Exists.intro (fun z => g (w,z.val)) (And.intro
    (hg.1.comp (continuous_const.prodMk continuous_subtype_val)) (And.intro ?_
      (And.intro (fun z => coordinate_distance pos (bound z.val))
        (fun z => TeamLoci.control_zero (bound z.val)))))
  intro z z' c hc he
  change g (w,z'.val) = HSMul.hSMul c (g (w,z.val))
  have ne : Not (c = 0) := norm_ne_zero_iff.mp (by rw [hc]; exact one_ne_zero)
  rw [he, hg.2.2.1 w z.val c ne]

end ConjugateSupport
end
end

section

open Set MvPolynomial Incidence Incidence.Rational TeamLoci
open scoped Classical
noncomputable section
namespace ConjugateSupport

lemma closedField (S : Set Complex) (hs : S.Finite) :
    Exists fun k : Subfield Complex => And (Countable k)
      (And (IsAlgClosed k) (forall x, Membership.mem S x -> Membership.mem k x)) := by
  refine (countable_base S hs).elim fun K hK => ?_
  letI : Countable K := hK.1
  let B := algebraicClosure K Complex
  have sub : K <= B.toSubfield := fun x hx => B.algebraMap_mem (Subtype.mk x hx)
  refine Exists.intro B.toSubfield (And.intro ?_
    (And.intro (show IsAlgClosed B from IsAlgClosure.isAlgClosed K)
      (fun _ hx => sub (hK.2 hx))))
  letI : Countable (AddMonoidAlgebra K Nat) :=
    Function.Injective.countable AddMonoidAlgebra.coeff_injective
  letI : Countable (Polynomial K) := Function.Injective.countable
    (f := Polynomial.toFinsupp) (by
      intro x y he
      cases x
      cases y
      congr)
  apply Set.Countable.to_subtype (s := (B.toSubfield : Set Complex))
  apply (Set.countable_iUnion (fun p : Polynomial K =>
    (p.aroots Complex).finite_toSet.countable)).mono
  intro x hx
  refine (mem_algebraicClosure_iff.mp (show Membership.mem B x from hx)).elim fun p hp => ?_
  exact Set.mem_iUnion.mpr (Exists.intro p (Polynomial.mem_aroots.mpr hp))

variable {k : Subfield Complex} {J : Type} {a : J -> Complex}

lemma evalFix (s : RingEquiv Complex Complex)
    (fix : forall z, Membership.mem k z -> s z = z) (a : J -> Complex)
    (q : MvPolynomial J k) :
    aeval (Function.comp s a) q = s (aeval a q) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, aeval_C]
    exact (fix c.val c.property).symm
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f i hf => rw [map_mul, map_mul, map_mul, hf, aeval_X, aeval_X]; rfl

lemma conjugate (s : RingEquiv Complex Complex)
    (fix : forall z, Membership.mem k z -> s z = z)
    {q : MvPolynomial J k} (h : Not (aeval a q = 0)) :
    Membership.mem (patch a q) (Function.comp s a) := by
  constructor
  . intro p hp
    rw [evalFix s fix, mem_vanishingIdeal_iff.mp hp a (Set.mem_singleton _), map_zero]
  . change Not (aeval (Function.comp s a) q = 0)
    rw [evalFix s fix]
    exact (map_ne_zero_iff s s.injective).mpr h

lemma connected [Fintype J] [IsAlgClosed k] {q : MvPolynomial J k}
    (h : Not (aeval a q = 0)) : IsPreconnected (patch a q) := by
  have eq : vanishingIdeal k {a} =
      RingHom.ker (aeval a : AlgHom k (MvPolynomial J k) Complex) := by
    ext p
    rw [mem_vanishingIdeal_iff, RingHom.mem_ker]
    simp
  have hp : (vanishingIdeal k {a}).IsPrime := by
    rw [eq]
    exact RingHom.ker_isPrime _
  have ne : Not (eval a (liftPol k J q) = 0) := by rwa [eval_lift]
  have hh := (Geometry.principal_connected (geometric_prime _ hp)
    (Exists.intro a (And.intro (zeroLocus_vanishingIdeal_le _ (anchor k a)) ne))).1
  unfold Geometry.principalPatch at hh
  rw [closure_eq] at hh
  simp only [eval_lift] at hh
  exact hh

end ConjugateSupport
end
end

section

open OMA.S_wp_hodge_conjecture Set Metric Route04.Prism
open scoped Classical
noncomputable section
namespace ConjugateSupport

variable {n j : Nat} {T A B : Set (HSpace n)}

def boundaries (T : Set (HSpace n)) (j : Nat) :=
  Submodule.span Rat {c : Chain j (HSpace n) |
    Exists fun b => And (ChainIn T b) (boundary j b = c)}

def Carries (T A : Set (HSpace n)) (c : Chain j (HSpace n)) :=
  Exists fun b => And (ChainIn A b) (And (IsCycle b)
    (Membership.mem (boundaries T j) (c - b)))

-- The one radius is chosen on the ambient variety. Neither the cycle
-- nor its particular projective support enters this choice.
lemma uniformMove (ht : ProjAlg n T) :
    Exists fun r : Real => And (0 < r)
    (forall A B : Set (HSpace n), A <= T -> B <= T ->
      forall g : ContinuousMap (HSpace n) (HSpace n), MapsTo g A B ->
      (forall x, Membership.mem A x -> dist x (g x) < r) ->
      forall c : Chain j (HSpace n), Carries T A c -> Carries T B c) := by
  refine (HodgePair.Rel.projector_retracts ht).elim fun U hu => ?_
  refine hu.elim fun f hf => ?_
  refine ((TeamProjective.isCompact_of_projAlg ht).exists_thickening_subset_open
    hf.1 hf.2.1).elim fun r hr => ?_
  refine Exists.intro r (And.intro hr.1 ?_)
  intro A B ha hb g hg near c hc
  refine hc.elim fun b h => ?_
  let t (s : Real) := max 0 (min s 1)
  let H : Motion (HSpace n) := {
    domain := A
    move := fun p => f (HSMul.hSMul (1 - t p.1) p.2 + HSMul.hSMul (t p.1) (g p.2))
    continuous := by
      intro s x _
      have ct : Continuous t := by unfold t; fun_prop
      exact (f.continuous.comp (((continuous_const.sub (ct.comp continuous_fst)).smul
        continuous_snd).add ((ct.comp continuous_fst).smul
          (g.continuous.comp continuous_snd)))).continuousAt
    start := by
      intro x hx
      simpa [t] using hf.2.2.1 x (ha hx) }
  have stay : forall s, forall x, Membership.mem H.domain x ->
      Membership.mem T (H.move (s,x)) := by
    intro s x hx
    apply hf.2.2.2
    apply hr.2
    apply mem_thickening_iff.mpr
    refine Exists.intro x (And.intro (ha hx) ?_)
    have xt : t s <= 1 := max_le zero_le_one (min_le_right _ _)
    have xg : Membership.mem (ball x r) (g x) := by
      rw [mem_ball, dist_comm]
      exact near x hx
    exact convex_ball x r (mem_ball_self hr.1) xg (sub_nonneg.mpr xt)
      (show 0 <= t s from le_max_left _ _) (sub_add_cancel _ _)
  have stop : forall x, Membership.mem H.domain x -> Membership.mem B (H.move (1,x)) := by
    intro x hx
    simpa [H,t,hf.2.2.1 _ (hb (hg hx))] using (show Membership.mem B (g x) from hg hx)
  refine (move_cycle H h.1 h.2.1 stay stop).elim fun y hy => ?_
  refine Exists.intro y (And.intro hy.1 (And.intro hy.2.1 ?_))
  have bymem : Membership.mem (boundaries T j) (b-y) := Submodule.subset_span hy.2.2
  simpa only [sub_add_sub_cancel] using (boundaries T j).add_mem h.2.2 bymem

end ConjugateSupport
end
end

section

open OMA.S_wp_hodge_conjecture TeamLoci TeamLoci.Motion MvPolynomial Set Filter Metric
open Incidence.Rational
open scoped Classical Topology
noncomputable section
namespace ConjugateSupport

variable {n : Nat} {J : Type} {k : Subfield Complex} {a : J -> Complex}

abbrev System (J : Type) (n : Nat) := Finset (Motion.Pol J (n+1))

def Presented (F : System J n) :=
  forall f, Membership.mem F f -> Exists fun d : Nat => forall u,
    Exists fun p : MvPolynomial (Fin (n+1)) Complex =>
      And (p.IsHomogeneous d) (forall z, value f u z = eval z p)

def family (F : System J n) (u : J -> Complex) :=
  {x : HSpace n | Exists fun z : Vec n =>
    And (Not (z = 0)) (And (projPt z = x)
      (forall f, Membership.mem F f -> value f u z = 0))}

variable {F : System J n}

lemma scales (h : Presented F) :
    forall f, Membership.mem F f -> Exists fun d => forall u, Hom f u d := by
  intro f hf
  refine (h f hf).elim fun d hd => Exists.intro d ?_
  intro u z c _
  refine (hd u).elim fun p hp => ?_
  rw [hp.2, hp.2, TeamProjective.eval_smul_of_isHomogeneous hp.1]

lemma algebraic (h : Presented F) (u : J -> Complex) : ProjAlg n (family F u) := by
  choose d hd using fun i : F => h i i.property
  choose p hp using fun i : F => hd i u
  refine Exists.intro (Set.range p) (And.intro ?_ ?_)
  . intro q hq
    refine hq.elim fun i hi => ?_
    rw [<- hi]
    exact Exists.intro _ (hp i).1
  intro x
  apply exists_congr
  intro z
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  . intro hg q hq
    refine hq.elim fun i hi => ?_
    rw [<- hi, <- (hp i).2]
    exact hg _ i.property
  . intro hg f hf
    let i : F := Subtype.mk f hf
    exact ((hp i).2 z).trans (hg _ (Set.mem_range_self i))

lemma normalized (h : Presented F) {u : J -> Complex} {x : HSpace n}
    (hx : Membership.mem (family F u) x) :
    Exists fun z : UnitVec n => And (projPt z.val = x)
      (forall f, Membership.mem F f -> value f u z.val = 0) := by
  refine hx.elim fun z hz => ?_
  let c : Complex := Inv.inv (Complex.ofReal (Norm.norm z))
  have nz := norm_ne_zero_iff.mpr hz.1
  have hc : Not (c = 0) := inv_ne_zero (Complex.ofReal_ne_zero.mpr nz)
  have hm : Membership.mem (sphere (0 : Vec n) 1) (HSMul.hSMul c z) := by
    rw [mem_sphere,dist_zero_right,norm_smul]
    simp [c, nz, hz.1]
  refine Exists.intro (Subtype.mk _ hm)
    (And.intro ((TeamProjective.projPt_smul hc z).trans hz.2.1) ?_)
  intro f hf
  refine (scales h f hf).elim fun d hd => ?_
  exact (hd u z c hc).trans (by rw [hz.2.2 f hf, mul_zero])

lemma contained (h : Presented F) (u : J -> Complex) {O : Set (HSpace n)}
    (ho : IsOpen O) (sub : family F u <= O) :
    Filter.Eventually (fun v => family F v <= O) (nhds u) := by
  let S := Prod (J -> Complex) (UnitVec n)
  let D := {p : S | forall f, Membership.mem F f -> value f p.1 p.2.val = 0}
  have hd : IsClosed D := by
    unfold D
    simp only [Set.setOf_forall]
    refine isClosed_iInter fun f => isClosed_iInter fun _ => ?_
    exact isClosed_eq (cont_value f continuous_fst
      (continuous_subtype_val.comp continuous_snd)) continuous_const
  let W := Union.union (compl D) (Set.preimage (fun p : S => projPt p.2.val) O)
  have hw : IsOpen W := hd.isOpen_compl.union (ho.preimage (point_cont.comp continuous_snd))
  have subW : Set.prod ({u} : Set (J -> Complex)) (Set.univ : Set (UnitVec n)) <= W := by
    intro p hp
    by_cases he : Membership.mem D p
    . have e : p.1 = u := hp.1
      apply Or.inr
      apply sub
      rw [<- e]
      exact Exists.intro p.2.val (And.intro (sphere_ne p.2) (And.intro rfl he))
    . exact Or.inl he
  letI : CompactSpace (UnitVec n) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  refine (generalized_tube_lemma isCompact_singleton isCompact_univ hw subW).elim fun U hu => ?_
  refine hu.elim fun V hv => ?_
  filter_upwards [hv.1.mem_nhds (hv.2.2.1 (Set.mem_singleton u))] with v hU
  intro x hx
  refine (normalized h hx).elim fun z hz => ?_
  have now : Membership.mem W (v,z) := hv.2.2.2.2 (And.intro hU (hv.2.2.2.1 (mem_univ _)))
  rw [<- hz.1]
  exact Or.resolve_left now (fun hn => hn hz.2)

lemma projectMove [Fintype J] (h : Presented F) {q : MvPolynomial J k}
    (ctrl : Control (withCoordinates F) (patch a q)) (u : J -> Complex)
    (hu : Membership.mem (patch a q) u) {eps : Real} (pos : 0 < eps) :
    Filter.Eventually (fun v => Membership.mem (locus k a) v ->
      Exists fun g : ContinuousMap (HSpace n) (HSpace n) =>
        And (MapsTo g (family F u) (family F v))
          (forall x, Membership.mem (family F u) x -> dist x (g x) < eps)) (nhds u) := by
  refine (projective_radius n pos).elim fun delta hd => ?_
  filter_upwards [fieldMove ctrl u hu delta hd.1] with v hv
  intro inD
  refine (hv inD).elim fun g hg => ?_
  have bg := hg.2.2.1
  refine (project_extend hg.1 (fun z => (hd.2 z _ (bg z)).1) hg.2.1).elim fun G hG => ?_
  refine Exists.intro G (And.intro ?_ ?_)
  . intro x hx
    refine (normalized h hx).elim fun z hz => ?_
    rw [<- hz.1,hG]
    exact Exists.intro (g z) (And.intro (hd.2 z _ (bg z)).1
      (And.intro rfl (hg.2.2.2 z hz.2)))
  . intro x hx
    refine (normalized h hx).elim fun z hz => ?_
    rw [<- hz.1,hG]
    exact (hd.2 z _ (bg z)).2

end ConjugateSupport
end
end

section

open OMA.S_wp_hodge_conjecture TeamLoci TeamLoci.Motion MvPolynomial Set Filter
open Incidence.Rational
open scoped Classical Topology
noncomputable section
namespace ConjugateSupport

lemma propagate {X : Type} [TopologicalSpace X] {D : Set X} (hd : IsPreconnected D)
    (P : X -> Prop) (stable : forall u, Membership.mem D u ->
      Filter.Eventually (fun v => Membership.mem D v -> (P u <-> P v)) (nhds u))
    {x y : X} (hx : Membership.mem D x) (hy : Membership.mem D y) (p : P x) : P y := by
  let U := interior {u | Membership.mem D u -> P u}
  let V := interior {u | Membership.mem D u -> Not (P u)}
  have pos (u) (hu : Membership.mem D u) (h : P u) : Membership.mem U u := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [stable u hu] with v hv
    exact fun hh => (hv hh).mp h
  have neg (u) (hu : Membership.mem D u) (h : Not (P u)) : Membership.mem V u := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [stable u hu] with v hv
    exact fun hh e => h ((hv hh).mpr e)
  have cover : D <= Union.union U V := by
    intro z hz
    exact (Classical.em (P z)).imp (pos z hz) (neg z hz)
  by_contra h
  have hit := hd U V isOpen_interior isOpen_interior cover
    (Exists.intro x (And.intro hx (pos x hx p))) (Exists.intro y (And.intro hy (neg y hy h)))
  refine hit.elim fun z hz => ?_
  have a : Membership.mem D z -> P z := interior_subset hz.2.1
  have b : Membership.mem D z -> Not (P z) := interior_subset hz.2.2
  exact b hz.1 (a hz.1)

variable {n j : Nat} {J : Type} [Fintype J] {k : Subfield Complex}
    {F : System J n} {T : Set (HSpace n)} {a : J -> Complex}

-- Forward motion uses polynomial control. Reverse motion just retracts
-- onto the fixed fibre, using compactness of all the unit representatives.
lemma localEquiv (ht : ProjAlg n T) (h : Presented F)
    (sub : forall v, Membership.mem (locus k a) v -> family F v <= T)
    {q : MvPolynomial J k} (ctrl : Control (withCoordinates F) (patch a q))
    (c : Chain j (HSpace n)) (u) (hu : Membership.mem (patch a q) u) :
    Filter.Eventually (fun v => Membership.mem (patch a q) v ->
      (Carries T (family F u) c <-> Carries T (family F v) c)) (nhds u) := by
  refine (uniformMove (j := j) ht).elim fun r hr => ?_
  refine (HodgePair.Rel.projector_retracts (algebraic h u)).elim fun U hn => ?_
  refine hn.elim fun f hf => ?_
  let O := Inter.inter U {x | dist x (f x) < r}
  have op : IsOpen O :=
    hf.1.inter (isOpen_lt (continuous_id.dist f.continuous) continuous_const)
  have inc : family F u <= O := by
    intro x hx
    refine And.intro (hf.2.1 hx) ?_
    change dist x (f x) < r
    rw [hf.2.2.1 x hx, dist_self]
    exact hr.1
  filter_upwards [projectMove h ctrl u hu hr.1, contained h u op inc] with v forward back
  intro hv
  refine (forward hv.1).elim fun g hg => ?_
  exact Iff.intro (hr.2 _ _ (sub _ hu.1) (sub _ hv.1) g hg.1 hg.2 c)
    (hr.2 _ _ (sub _ hv.1) (sub _ hu.1) f (fun _ hx => hf.2.2.2 _ (back hx).1)
      (fun _ hx => (back hx).2) c)

theorem transfer [IsAlgClosed k] (ht : ProjAlg n T) (h : Presented F)
    (defs : forall f, Membership.mem F f -> Defined k f)
    (sub : forall v, Membership.mem (locus k a) v -> family F v <= T)
    (s : RingEquiv Complex Complex)
    (fix : forall z, Membership.mem k z -> s z = z)
    (c : Chain j (HSpace n)) (hc : Carries T (family F a) c) :
    Carries T (family F (Function.comp s a)) c := by
  refine (coordinates a F defs (scales h)).elim fun q hq => ?_
  exact propagate (connected hq.1) (fun u => Carries T (family F u) c)
    (localEquiv ht h sub hq.2 c) (And.intro (anchor k a) hq.1)
    (conjugate s fix hq.1) hc

end ConjugateSupport
end
end

section

open OMA.S_wp_hodge_conjecture TeamLoci TeamLoci.Motion MvPolynomial Set
open Incidence.Rational
open scoped Classical
noncomputable section
namespace ConjugateSupport

variable {n : Nat} {k : Subfield Complex}
abbrev Forms (n : Nat) := MvPolynomial (Fin (n+1)) Complex
abbrev ListOf (n : Nat) := Finset (Forms n)
abbrev Slot (D : ListOf n) := Sigma (fun i : D => i.val.support)

-- Every nonzero monomial coefficient gets its own coordinate.
-- Relations (including coincident coefficients) are imposed on the locus.
def coeffsAt (D : ListOf n) (j : Slot D) : Complex :=
  coeff j.2.val j.1.val

def filled (D : ListOf n) (u : Slot D -> Complex) (i : D) : Forms n :=
  Finset.univ.sum fun j : i.val.support => monomial j.val (u (Sigma.mk i j))

def universal (R : Type) [CommRing R] (D : ListOf n) (i : D) :
    MvPolynomial (Sum (Slot D) (Fin (n+1))) R :=
  Finset.univ.sum fun j : i.val.support =>
    X (Sum.inl (Sigma.mk i j)) * rename Sum.inr (monomial j.val (1 : R))

def systemOf (D : ListOf n) : System (Slot D) n :=
  Finset.univ.image (universal Complex D)

lemma definedSystem (k : Subfield Complex) (D : ListOf n) :
    forall f, Membership.mem (systemOf D) f -> Defined k f := by
  intro f hf
  refine (Finset.mem_image.mp hf).elim fun i hi => ?_
  rw [<- hi.2]
  refine Exists.intro (universal k D i) ?_
  simp only [liftPol, universal, map_sum, map_mul, map_rename, map_X, map_monomial, map_one]

lemma matchesValue (D : ListOf n) (i : D) (u : Slot D -> Complex) (z : Vec n) :
    value (universal Complex D i) u z = eval z (filled D u i) := by
  simp only [value, universal, filled, map_sum, map_mul, eval_X, eval_rename,
    eval_monomial, Sum.elim_inl, one_mul, Function.comp_apply, Sum.elim_inr]

lemma homogeneousSystem (D : ListOf n)
    (hd : forall f, Membership.mem D f -> Exists fun d => IsHomogeneous f d) :
    Presented (systemOf D) := by
  intro f hf
  refine (Finset.mem_image.mp hf).elim fun i hi => ?_
  rw [<- hi.2]
  refine (hd _ i.property).elim fun d h => Exists.intro d ?_
  intro u
  refine Exists.intro (filled D u i) (And.intro ?_ (matchesValue D i u))
  apply IsHomogeneous.sum
  intro j _
  apply isHomogeneous_monomial
  rw [Finsupp.degree_apply]
  exact (h.degree_eq_sum_deg_support j.property).symm

lemma represents (D : ListOf n) (u : Slot D -> Complex) (x : HSpace n) :
    Membership.mem (family (systemOf D) u) x <->
      Exists fun z : Vec n => And (Not (z = 0)) (And (projPt z = x)
        (forall i : D, eval z (filled D u i) = 0)) := by
  apply exists_congr
  intro z
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  . intro h i
    rw [<- matchesValue]
    exact h _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  . intro h f hf
    refine (Finset.mem_image.mp hf).elim fun i hi => ?_
    rw [<- hi.2, matchesValue, h]

lemma atOrigin (D : ListOf n) (i : D) : filled D (coeffsAt D) i = i.val := by
  have he := Finset.sum_finset_coe (fun j => monomial j (coeff j i.val)) i.val.support
  exact he.trans (as_sum i.val).symm

lemma atConjugate (D : ListOf n) (i : D) (s : RingEquiv Complex Complex) :
    filled D (Function.comp s (coeffsAt D)) i = MvPolynomial.map s.toRingHom i.val := by
  calc
    _ = MvPolynomial.map s.toRingHom (filled D (coeffsAt D) i) := by
      simp only [filled, map_sum, map_monomial]
      rfl
    _ = _ := by rw [atOrigin]

lemma atFixed (D : ListOf n) (i : D)
    (hk : forall c, Membership.mem i.val.coeffs c -> Membership.mem k c)
    (u : Slot D -> Complex) (hu : Membership.mem (locus k (coeffsAt D)) u) :
    filled D u i = i.val := by
  refine Eq.trans ?_ (atOrigin D i)
  apply Finset.sum_congr rfl
  intro j _
  let r : Slot D := Sigma.mk i j
  have hr : Membership.mem k (coeffsAt D r) :=
    hk _ (coeff_mem_coeffs _ (mem_support_iff.mp j.property))
  let b : k := Subtype.mk _ hr
  have he : aeval (coeffsAt D) (X r - C b) = 0 := by
    rw [map_sub, aeval_X, aeval_C]
    exact sub_self _
  have hz := vanishes he hu
  rw [map_sub, aeval_X, aeval_C] at hz
  exact congrArg (monomial j.val) (sub_eq_zero.mp hz)

end ConjugateSupport
end
end

section

open OMA.S_wp_hodge_conjecture TeamLoci MvPolynomial Set
open scoped Classical
noncomputable section
namespace ConjugateSupport

variable {n p : Nat} {k : Subfield Complex} {T Z : Set (HSpace n)}
    {D E : ListOf n} {l : Vec n}

def Cuts (D : ListOf n) (Z : Set (HSpace n)) :=
  And (forall f, Membership.mem D f -> Exists fun d => IsHomogeneous f d)
    (forall z : Vec n, Not (z = 0) ->
      (Membership.mem Z (projPt z) <-> forall f, Membership.mem D f -> eval z f = 0))

lemma equations (hz : ProjAlg n Z) : Exists fun D => Cuts D Z := by
  refine (Incidence.reps_eqns hz).elim fun S hs => ?_
  refine (HodgePair.Rel.finitely_many S).elim fun D hd => ?_
  refine Exists.intro D (And.intro (fun q hq => hs.1 q (hd.1 hq)) ?_)
  intro z ne
  exact (hs.2 z ne).trans (Iff.intro (fun h q hq => h q (hd.1 hq)) (hd.2 z))

lemma together (ht : Cuts D T) (hz : Cuts E Z) (sub : Z <= T) :
    Cuts (Union.union D E) Z := by
  constructor
  . intro q hq
    exact (Finset.mem_union.mp hq).elim (ht.1 q) (hz.1 q)
  intro z ne
  constructor
  . intro h q hq
    exact (Finset.mem_union.mp hq).elim ((ht.2 z ne).mp (sub h) q) ((hz.2 z ne).mp h q)
  . intro h
    exact (hz.2 z ne).mpr (fun q hq => h q (Finset.mem_union_right _ hq))

lemma inside (ht : Cuts D T)
    (hk : forall f, Membership.mem D f -> forall x,
      Membership.mem f.coeffs x -> Membership.mem k x)
    (E : ListOf n) (u : Slot (Union.union D E) -> Complex)
    (hu : Membership.mem (locus k (coeffsAt (Union.union D E))) u) :
    family (systemOf (Union.union D E)) u <= T := by
  intro x hx
  refine ((represents _ _ _).mp hx).elim fun z hz => ?_
  rw [<- hz.2.1]
  apply (ht.2 z hz.1).mpr
  intro f hf
  let i : (Union.union D E : ListOf n) := Subtype.mk f (Finset.mem_union_left _ hf)
  have eq := hz.2.2 i
  rw [atFixed _ i (hk _ hf) u hu] at eq
  exact eq

lemma original (hz : ProjAlg n Z) (h : Cuts D Z) :
    family (systemOf D) (coeffsAt D) = Z := by
  ext x
  rw [represents]
  constructor
  . intro hx
    refine hx.elim fun z he => ?_
    rw [<- he.2.1]
    apply (h.2 z he.1).mpr
    intro f hf
    have eq := he.2.2 (Subtype.mk f hf)
    rw [atOrigin] at eq
    exact eq
  . intro hx
    refine hz.elim fun _ hs => ?_
    refine ((hs.2 x).mp hx).elim fun z he => ?_
    refine Exists.intro z (And.intro he.1 (And.intro he.2.1 ?_))
    intro i
    rw [atOrigin]
    exact (h.2 z he.1).mp (he.2.1.symm.subst hx) _ i.property

def hyper (l : Vec n) := {x : HSpace n | Exists fun z : Vec n =>
  And (Not (z = 0)) (And (projPt z = x) (Finset.univ.sum (fun i => l i * z i) = 0))}

lemma onHyper {z : Vec n} (ne : Not (z = 0)) (hz : Membership.mem (hyper l) (projPt z)) :
    Finset.univ.sum (fun i => l i * z i) = 0 := by
  refine hz.elim fun w hw => ?_
  refine (same_ray hw.1 hw.2.1).elim fun c hc => ?_
  rw [hc.2]
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (l _) c, <- Finset.mul_sum,
    hw.2.2, mul_zero]

lemma pullback (h : Cuts D Z) (s : RingEquiv Complex Complex)
    (w : Vec n) (ne : Not (w = 0))
    (hw : Membership.mem (family (systemOf D) (Function.comp s (coeffsAt D))) (projPt w)) :
    Exists fun z : Vec n => And (Not (z = 0))
      (And (Function.comp s z = w) (Membership.mem Z (projPt z))) := by
  let z := Function.comp s.symm w
  have ez : Function.comp s z = w := by
    funext i
    exact s.apply_symm_apply (w i)
  have nz : Not (z = 0) := by
    intro bad
    apply ne
    rw [<- ez,bad]
    funext i
    exact map_zero s
  refine Exists.intro z (And.intro nz (And.intro ez ?_))
  refine ((represents _ _ _).mp hw).elim fun v hv => ?_
  refine (same_ray hv.1 hv.2.1).elim fun c hc => ?_
  apply (h.2 z nz).mpr
  intro f hf
  let i : D := Subtype.mk f hf
  refine (h.1 _ hf).elim fun d hd => ?_
  have ev := hv.2.2 i
  rw [atConjugate] at ev
  apply s.injective
  change s.toRingHom (eval z f) = s.toRingHom 0
  rw [MvPolynomial.map_eval, map_zero]
  change eval (Function.comp s z) (MvPolynomial.map s.toRingHom f) = 0
  rw [ez,hc.2,TeamProjective.eval_smul_of_isHomogeneous (hd.map s.toRingHom)]
  exact (congrArg (fun x => c ^ d * x) ev).trans (mul_zero _)

lemma rowMap (s : RingEquiv Complex Complex) (l z : Vec n) :
    Finset.univ.sum (fun i => Function.comp s l i * Function.comp s z i) =
      s (Finset.univ.sum fun i => l i * z i) := by
  simp only [Function.comp_apply, map_sum, map_mul]

lemma imageSupport (h : Cuts D Z) (small : SmallSupport n p Z) (sub : Z <= hyper l)
    (s : RingEquiv Complex Complex) :
    let Y := family (systemOf D) (Function.comp s (coeffsAt D))
    And (Y <= hyper (Function.comp s l)) (SmallSupport n p Y) := by
  intro Y
  constructor
  . intro x hx
    refine hx.elim fun w hw => ?_
    refine Exists.intro w (And.intro hw.1 (And.intro hw.2.1 ?_))
    have hit : Membership.mem Y (projPt w) := by rw [hw.2.1]; exact hx
    refine (pullback h s w hw.1 hit).elim fun z hz => ?_
    rw [<- hz.2.1, rowMap, onHyper hz.1 (sub hz.2.2), map_zero]
  . refine And.intro (algebraic (homogeneousSystem D h.1) _) ?_
    refine small.2.elim fun L hl => ?_
    refine Exists.intro (fun j => Function.comp s (L j)) ?_
    intro w ne hw
    refine (pullback h s w ne hw).elim fun z hz => ?_
    refine (hl z hz.1 hz.2.2).elim fun j hj => Exists.intro j ?_
    rw [<- hz.2.1, rowMap]
    exact (map_ne_zero_iff s s.injective).mpr hj

end ConjugateSupport
end
end

section

open OMA.S_wp_hodge_conjecture Set ConjugateSupport

-- Fix only the coefficients of the ambient equations. The equations
-- cutting out a particular support are allowed to vary with the generator.
set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1.H2 := by
  intro n p T ht
  refine (equations ht.1).elim fun D hd => ?_
  let S := D.biUnion (fun q => q.coeffs)
  refine (closedField (S : Set Complex) S.finite_toSet).elim fun k hk => ?_
  letI : IsAlgClosed k := hk.2.1
  have base : forall f, Membership.mem D f -> forall x,
      Membership.mem f.coeffs x -> Membership.mem k x := by
    intro f hf x hx
    exact hk.2.2 x (Finset.mem_biUnion.mpr (Exists.intro f (And.intro hf hx)))
  refine Exists.intro k (And.intro hk.1 ?_)
  intro l s fix
  apply Submodule.span_le.mpr
  intro c hc
  refine Exists.elim hc fun Z hz => ?_
  refine (equations hz.2.1.1).elim fun E he => ?_
  let A := Union.union D E
  let a := coeffsAt A
  have ha : Cuts A Z := together hd he (fun _ hx => (hz.1 hx).1)
  have h := homogeneousSystem A ha.1
  have sub := inside hd base E
  have carry : Carries T (family (systemOf A) a) c := by
    rw [original hz.2.1.1 ha]
    exact Exists.intro c (And.intro hz.2.2.1 (And.intro hz.2.2.2
      (by rw [sub_self]; exact (boundaries T _).zero_mem)))
  have mov := transfer ht.1 h (definedSystem k A) sub s fix c carry
  have inD := (conjugate (a := a) s fix (q := 1) (by simp)).1
  have image := imageSupport ha hz.2.1 (l := l) (fun _ hx => (hz.1 hx).2) s
  refine mov.elim fun b hb => ?_
  refine Submodule.mem_sup.mpr (Exists.intro (c-b) (And.intro hb.2.2
    (Exists.intro b (And.intro (Submodule.subset_span ?_) (sub_add_cancel c b)))))
  refine Exists.intro (family (systemOf A) (Function.comp s a))
    (And.intro ?_ (And.intro image.2 (And.intro hb.1 hb.2.1)))
  intro x hx
  exact And.intro (sub _ inD hx) (image.1 hx)
end
