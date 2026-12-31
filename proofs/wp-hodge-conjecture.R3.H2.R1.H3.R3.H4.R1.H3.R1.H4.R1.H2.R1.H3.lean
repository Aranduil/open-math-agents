-- Author: Xavier Butler (with AI research assistance).
import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H4_R1_H3_R1_H4_R1_H2_R1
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

/-
Finite universal covers of smooth projective submanifolds

The proof constructs a compact universal cover using based paths. In
normalized local frames a weighted circle average corrects one complex
direction at a time. A partition of unity and iteration yield holomorphic
sections separating any two distinct points of a fiber. The projective
model is obtained from finitely many of these sections. Polynomial
interpolation on charts gives algebraicity, and coordinate blocks pull
back the projective graph.

Projective and dimension lemmas adapted from Xavier Butler, open-math-agents
PR 411709, and the sources credited there. Licensed under Apache-2.0.
-/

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
namespace CoverGraph
open OMA.S_wp_hodge_conjecture Set TeamLoci
open scoped Topology Classical
variable {k : ℕ} {Y : Set (HSpace k)} {E : Type} [TopologicalSpace E]

def Section (d : ℕ) (q : E → Y) (m : ℕ) (s : E → Vec k → ℂ) : Prop :=
  (∀ a z, z ≠ 0 → projPt z = (q a).val →
    ∀ c : ℂ, c ≠ 0 → s a (c • z) = c ^ m * s a z) ∧
  ∀ (U : Set (HChartSpace d)) (g : HChartSpace d → Vec k) (r : HChartSpace d → E),
    HolLiftInto Y U g → ContinuousOn r U → (∀ t ∈ U, (q (r t)).val = projPt (g t)) →
      DifferentiableOn ℂ (fun t => s (r t) (g t)) U

def Separates (d : ℕ) (q : E → Y) : Prop :=
  ∀ a b : E, q a = q b → a ≠ b →
    ∃ (m : ℕ) (s : E → Vec k → ℂ), Section d q m s ∧
      ∃ z, z ≠ 0 ∧ projPt z = (q a).val ∧ s a z ≠ s b z

end CoverGraph
end

noncomputable section
namespace CoverGraph
open OMA.S_wp_hodge_conjecture Set TeamLoci TeamProjective
open scoped Topology Classical
variable {k d : ℕ} {Y : Set (HSpace k)} {E : Type} [TopologicalSpace E] {q : E → Y}

structure LiftChart (d : ℕ) (q : E → Y) (a : E) where
  U : Set (HChartSpace d)
  V : Set E
  g : HChartSpace d → Vec k
  r : HChartSpace d → E
  h : E → HChartSpace d
  hol : HolLiftInto Y U g
  opened : IsOpen V
  mem : a ∈ V
  cont : ContinuousOn r U
  rep : ∀ t ∈ U, (q (r t)).val = projPt (g t)
  inv : ContinuousOn h V
  maps : MapsTo h V U
  fwd : MapsTo r U V
  back : ∀ b ∈ V, r (h b) = b
  left : ∀ t ∈ U, h (r t) = t
  inj : ∀ u ∈ U, Function.Injective (fderiv ℝ (fun t => projPt (g t)) u)

lemma lifted_chart (hy : SmoothProj k d Y) (hq : IsCoveringMap q) (a : E) :
    Nonempty (LiftChart d q a) := by
  obtain ⟨U,V,g,h,hg,hV,hxV,he,hc,hl,hi⟩ := hy.2.2 _ (q a).property
  obtain ⟨e,ha,eq⟩ := hq.isLocalHomeomorph a
  let f : HChartSpace d → Y := fun u => if h : u ∈ U then ⟨projPt (g u),(hg.2.2 u h).2⟩ else q a
  have hf (t) (ht : t ∈ U) : (f t).val = projPt (g t) := by simp [f,ht]
  have cf : ContinuousOn f U := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply continuous_induced_rng.mpr
    have h1 := continuousOn_projPt.comp hg.2.1.continuousOn (fun _ h => (hg.2.2 _ h).1)
    exact (continuousOn_iff_continuous_domRestrict.mp h1).congr (fun u => (hf _ u.property).symm)
  let U' := U ∩ f ⁻¹' e.target
  let V' := e.source ∩ (fun z => (q z).val) ⁻¹' V
  let r := e.symm ∘ f
  let j := fun b => h (q b).val
  have hw : IsOpen U' := cf.isOpen_inter_preimage hg.1 e.open_target
  have cq : Continuous (fun z => (q z).val) := continuous_subtype_val.comp hq.continuous
  have cr : ContinuousOn r U' := e.continuousOn_symm.comp (cf.mono inter_subset_left)
    fun _ h => h.2
  have hr (t) (ht : t ∈ U') : q (r t) = f t := by
    rw [eq]
    exact e.right_inv ht.2
  have reach (b) (hb : b ∈ V') : j b ∈ U' ∧ r (j b) = b := by
    have hs : (q b).val ∈ Y ∩ V := ⟨(q b).property,hb.2⟩
    rw [← he] at hs
    obtain ⟨u,hu,heu⟩ := hs
    have hj : j b = u := (congrArg h heu.symm).trans (hl u hu)
    have ef : f u = e b := (show f u = q b from Subtype.ext ((hf u hu).trans heu)).trans
      (congrFun eq _)
    rw [hj]
    exact ⟨⟨hu,show f u ∈ e.target by rw [ef]; exact e.map_source hb.1⟩,
      by rw [show r u = e.symm (f u) from rfl,ef,e.left_inv hb.1]⟩
  refine ⟨U',V',g,r,j,⟨hw,hg.2.1.mono inter_subset_left,fun u h => hg.2.2 u h.1⟩,
    e.open_source.inter (hV.preimage cq),⟨ha,hxV⟩,cr,
    fun t ht => (congrArg Subtype.val (hr t ht)).trans (hf t ht.1),
    hc.comp cq.continuousOn (fun b hb => ⟨(q b).property,hb.2⟩),
    fun _ h => (reach _ h).1,?_,fun _ h => (reach _ h).2,?_,fun _ h => hi _ h.1⟩
  · intro t ht
    refine ⟨e.map_target ht.2,?_⟩
    change (q (r t)).val ∈ V
    rw [hr _ ht,hf t ht.1]
    have h : projPt (g t) ∈ Y ∩ V := he ▸ mem_image_of_mem (fun u => projPt (g u)) ht.1
    exact h.2
  intro t ht
  change h (q (r t)).val = t
  rw [hr _ ht,hf t ht.1,hl t ht.1]

end CoverGraph
end

noncomputable section
namespace CoverGraph
open OMA.S_wp_hodge_conjecture Set TeamLoci TeamProjective
open scoped Topology Classical
variable {k d m N : ℕ} {Y : Set (HSpace k)} {E : Type} [TopologicalSpace E] {q : E → Y}

structure Frame (d : ℕ) (q : E → Y) (N : ℕ) where
  deg : ℕ
  vec : E → Vec k → Vec N
  sec : ∀ i, Section d q deg (fun a z => vec a z i)
  nz : ∀ a z, z ≠ 0 → projPt z = (q a).val → vec a z ≠ 0

def project (hy : ProjAlg k Y) (s : Frame d q N) (a : E) :=
  projPt (s.vec a (R03Orbit.rep_of_mem hy (q a).property).choose)

lemma project_eq (hy : ProjAlg k Y) (s : Frame d q N) {a : E} {z : Vec k}
    (hz : z ≠ 0) (he : projPt z = (q a).val) : project hy s a = projPt (s.vec a z) := by
  obtain ⟨c,hc,ec⟩ := same_ray hz
    (he.trans (R03Orbit.rep_of_mem hy (q a).property).choose_spec.2.symm)
  have e : s.vec a (c • z) = c ^ s.deg • s.vec a z :=
    funext fun i => (s.sec i).1 a z hz he c hc
  rw [project,ec,e,projPt_smul (pow_ne_zero _ hc)]

lemma Frame.smooth (s : Frame d q N) {a : E} (C : LiftChart d q a) :
    DifferentiableOn ℂ (fun t => s.vec (C.r t) (C.g t)) C.U :=
  differentiableOn_pi.mpr fun i => (s.sec i).2 C.U C.g C.r C.hol C.cont C.rep

lemma Frame.chart_eq (hy : ProjAlg k Y) (s : Frame d q N) {a : E} (C : LiftChart d q a)
    (t) (ht : t ∈ C.U) : project hy s (C.r t) = projPt (s.vec (C.r t) (C.g t)) :=
  project_eq hy s (C.hol.2.2 t ht).1 (C.rep t ht).symm

lemma project_cont (hy : SmoothProj k d Y) (hq : IsCoveringMap q) (s : Frame d q N) :
    Continuous (project hy.1 s) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  obtain ⟨C⟩ := lifted_chart hy hq a
  have hr : ContinuousOn (project hy.1 s ∘ C.r) C.U :=
    (continuousOn_projPt.comp (s.smooth C).continuousOn (fun t ht =>
      s.nz _ _ (C.hol.2.2 _ ht).1 (C.rep _ ht).symm)).congr
        (fun t ht => s.chart_eq hy.1 C t ht)
  have hv : ContinuousOn (project hy.1 s) C.V :=
    (hr.comp C.inv C.maps).congr (fun b hb => congrArg (project hy.1 s) (C.back b hb).symm)
  exact hv.continuousAt (C.opened.mem_nhds C.mem)

lemma power_sec (d : ℕ) (q : E → Y) (m : ℕ) (i : Fin (k+1)) :
    Section d q m (fun _ z => z i ^ m) := by
  refine ⟨fun _ _ _ _ _ _ => mul_pow _ _ _,?_⟩
  intro U g r h _ _
  exact (differentiableOn_pi.mp h.2.1 i).pow _

lemma Section.raise {s : E → Vec k → ℂ} (hs : Section d q m s)
    {n : ℕ} (hm : m ≤ n) (i : Fin (k+1)) :
    Section d q n (fun a z => s a z * z i ^ (n-m)) := by
  constructor
  · intro a z hz he c hc
    have h : c^m * c^(n-m) = c^n := by rw [← pow_add,Nat.add_sub_of_le hm]
    dsimp only
    rw [hs.1 a z hz he c hc,Pi.smul_apply,smul_eq_mul,mul_pow,← h]
    ring
  intro U g r hg hr he
  exact (hs.2 U g r hg hr he).mul ((differentiableOn_pi.mp hg.2.1 i).pow _)

structure Single (d : ℕ) (q : E → Y) where
  deg : ℕ
  val : E → Vec k → ℂ
  sec : Section d q deg val

def singleFrame (s : Single d q) : Frame d q (k+1) where
  deg := s.deg
  vec a z := Fin.cons (s.val a z) (fun i => z i ^ s.deg)
  sec i := by
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using s.sec
    | succ j => simpa only [Fin.cons_succ] using power_sec d q s.deg j
  nz _ z hz _ := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    intro h
    have h' := congrFun h i.succ
    rw [Fin.cons_succ] at h'
    exact pow_ne_zero _ hi h'

lemma equal_scale {n : ℕ} {z w : Vec n} (hz : z ≠ 0) (he : projPt z = projPt w)
    {i : Fin (n+1)} (hi : z i ≠ 0) (eq : z i = w i) : z = w := by
  obtain ⟨t,_,rfl⟩ := same_ray hz he
  have ht : 1 = t := mul_right_cancel₀ hi ((one_mul _).trans eq)
  rw [← ht,one_smul]

lemma single_separates (hy : ProjAlg k Y) (s : Single d q) {a b : E} {z : Vec k}
    (hab : q a = q b) (hz : z ≠ 0) (he : projPt z = (q a).val)
    (hs : s.val a z ≠ s.val b z) : project hy (singleFrame s) a ≠ project hy (singleFrame s) b := by
  rw [project_eq _ _ hz he,project_eq _ _ hz (he.trans (congrArg Subtype.val hab))]
  intro h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  have eq := equal_scale ((singleFrame s).nz _ z hz he) h (i:=i.succ)
    (by simpa only [singleFrame,Fin.cons_succ] using pow_ne_zero s.deg hi)
    (by simp only [singleFrame,Fin.cons_succ])
  exact hs (by simpa only [singleFrame,Fin.cons_zero] using congrFun eq 0)

end CoverGraph
end

noncomputable section
namespace CoverGraph
open OMA.S_wp_hodge_conjecture Set TeamLoci TeamProjective
open scoped Topology Classical
variable {k d m N : ℕ} {Y : Set (HSpace k)} {E : Type} [TopologicalSpace E] {q : E → Y}

def offDiag (q : E → Y) := {p : E × E | q p.1 = q p.2 ∧ p.1 ≠ p.2}

lemma off_closed (hq : IsCoveringMap q) : IsClosed (offDiag q) := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  rintro ⟨a,b⟩ h
  by_cases he : q a = q b
  · have hab : a = b := by_contra fun hn => h ⟨he,hn⟩
    subst b
    obtain ⟨e,ha,hq'⟩ := hq.isLocalHomeomorph a
    filter_upwards [(e.open_source.prod e.open_source).mem_nhds
      (show (a,a) ∈ e.source ×ˢ e.source from ⟨ha,ha⟩)] with x hx
    exact fun hh => hh.2 (e.injOn hx.1 hx.2 (by rw [← hq']; exact hh.1))
  filter_upwards [(isOpen_ne_fun (hq.continuous.comp continuous_fst)
    (hq.continuous.comp continuous_snd)).mem_nhds
      (show q (a,b).1 ≠ q (a,b).2 from he)] with x hx
  exact fun hh => hx hh.1

lemma choose_finite [CompactSpace E] (hy : SmoothProj k d Y)
    (hq : IsCoveringMap q) (hs : Separates d q) :
    ∃ S : Finset (Single d q), ∀ a b, q a = q b → a ≠ b →
      ∀ z, z ≠ 0 → projPt z = (q a).val → ∃ s ∈ S, s.val a z ≠ s.val b z := by
  let U := fun s : Single d q =>
    {p : E × E | project hy.1 (singleFrame s) p.1 ≠ project hy.1 (singleFrame s) p.2}
  have hu (s) : IsOpen (U s) :=
    isOpen_ne_fun ((project_cont hy hq _).comp continuous_fst)
      ((project_cont hy hq _).comp continuous_snd)
  have hsub : offDiag q ⊆ ⋃ s, U s := by
    intro p h
    obtain ⟨m,s,ht,z,hz,he,ne⟩ := hs _ _ h.1 h.2
    exact mem_iUnion.mpr ⟨⟨m,s,ht⟩,single_separates hy.1 ⟨m,s,ht⟩ h.1 hz he ne⟩
  obtain ⟨S,hS⟩ := (off_closed hq).isCompact.elim_finite_subcover U hu hsub
  refine ⟨S,?_⟩
  intro a b he hn z hz h
  obtain ⟨s,hs,hh⟩ := mem_iUnion₂.mp (hS (show (a,b) ∈ offDiag q from ⟨he,hn⟩))
  refine ⟨s,hs,fun eq => hh ?_⟩
  change project hy.1 (singleFrame s) a = project hy.1 (singleFrame s) b
  rw [project_eq _ _ hz h,project_eq _ _ hz (h.trans (congrArg Subtype.val he))]
  simp only [singleFrame,eq]

variable (S : Finset (Single d q))

abbrev Coord (S : Finset (Single d q)) := Fin (k+1) ⊕ (↥S × Fin (k+1))

lemma coords (S : Finset (Single d q)) : ∃ N, Nonempty (Fin (N+1) ≃ Coord S) := by
  refine ⟨k + Fintype.card (↥S × Fin (k+1)),⟨Fintype.equivOfCardEq ?_⟩⟩
  simp only [Coord,Fintype.card_sum,Fintype.card_fin]
  omega

def commonDegree := S.sup Single.deg

def encode (a : E) (z : Vec k) : Coord S → ℂ :=
  Sum.elim (fun i => z i ^ commonDegree S)
    (fun j => j.1.val.val a z * z j.2 ^ (commonDegree S - j.1.val.deg))

def fullFrame (e : Fin (N+1) ≃ Coord S) : Frame d q N where
  deg := commonDegree S
  vec a z := encode S a z ∘ e
  sec i := by
    simp only [Function.comp_apply]
    cases e i with
    | inl j => exact power_sec d q (commonDegree S) j
    | inr j => exact j.1.val.sec.raise (Finset.le_sup j.1.property) j.2
  nz a z hz _ := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
    intro h
    have hh := congrFun h (e.symm (.inl i))
    rw [Function.comp_apply,Equiv.apply_symm_apply] at hh
    exact pow_ne_zero _ hi hh

lemma frame_exists [CompactSpace E] (hy : SmoothProj k d Y)
    (hq : IsCoveringMap q) (hs : Separates d q) :
    ∃ (N : ℕ) (s : Frame d q N), ∀ a b, q a = q b →
      project hy.1 s a = project hy.1 s b → a = b := by
  obtain ⟨T,hT⟩ := choose_finite hy hq hs
  obtain ⟨N,⟨e⟩⟩ := coords T
  refine ⟨N,fullFrame T e,?_⟩
  intro a b he hp
  by_contra hn
  obtain ⟨z,hz,h⟩ := R03Orbit.rep_of_mem hy.1 (q a).property
  obtain ⟨s,hs,hh⟩ := hT a b he hn z hz h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  rw [project_eq _ _ hz h,project_eq _ _ hz (h.trans (congrArg Subtype.val he))] at hp
  have heq := equal_scale ((fullFrame T e).nz _ z hz h) hp (i:=e.symm (.inl i))
    (by simpa only [fullFrame,Function.comp_apply,Equiv.apply_symm_apply,encode,
      Sum.elim_inl] using pow_ne_zero (commonDegree T) hi)
    (by simp only [fullFrame,Function.comp_apply,Equiv.apply_symm_apply,encode,Sum.elim_inl])
  have w := congrFun heq (e.symm (.inr (⟨s,hs⟩,i)))
  simp only [fullFrame,Function.comp_apply,Equiv.apply_symm_apply,encode,Sum.elim_inr] at w
  exact hh (mul_right_cancel₀ (pow_ne_zero _ hi) w)

end CoverGraph
end

noncomputable section
namespace CoverGraph
open OMA.S_wp_hodge_conjecture Set Filter MvPolynomial TeamLoci Incidence
open Route04 Route04.PD
open scoped Classical Topology BigOperators
variable {n d m : ℕ} {X Y Z B : Set (HSpace n)}

def TopAt (d : ℕ) (X : Set (HSpace n)) : Prop :=
  ∀ x ∈ X, Elementary (2*d) X (X \ {x})

lemma graph_point (hx : ProjAlg n Y) (hb : ProjAlg n B)
    (ha : ProjectionAtlas (Y \ B) (HChartSpace m))
    {x : HSpace n} (hx' : x ∈ Y \ B) : Nice (2*m) Y {x} := by
  let : TietzeExtension.{0,0} ℂ := TietzeExtension.of_homeo Complex.equivRealProdCLM.toHomeomorph
  obtain ⟨π,hπ⟩ := ha
  obtain ⟨D,V,f,hV,hxV,hD,hf,hg,he,hl⟩ := hπ x hx'
  have hq : (Y \ B) ∩ V = Y ∩ (Bᶜ ∩ V) := inter_assoc Y Bᶜ V
  rw [hq] at hg he
  obtain ⟨G,U,hG,hU,hxU,⟨t⟩⟩ := chart (Tube.compact hx).isClosed hx'.1
    ((Tube.compact hb).isClosed.isOpen_compl.inter hV) ⟨hx'.2,hxV⟩ hD hf hg he hl
  have hd : Module.finrank ℝ (HChartSpace m) = 2*m := by
    simp [HChartSpace,Module.finrank_pi_fintype,Complex.finrank_real_complex,mul_comm]
  have h := patch_nice hd t hG hU (isCompact_singleton (x:=t.g x))
    (convex_singleton _) (singleton_nonempty _) (singleton_subset_iff.mpr (t.back hxU))
  rwa [image_singleton,t.right x hxU] at h

lemma point_transfer (hz : ProjAlg n Z) (he : X = Y ∪ Z) {x : HSpace n} (hx : x ∈ Y \ Z)
    (h : Nice m Y {x}) : Nice m X {x} := by
  have hc := (Tube.compact hz).isClosed
  have e : Y \ Z = X \ Z := by rw [he]; ext; simp
  have ht := (nice_iff (Opened.diff hc _) isClosed_singleton (singleton_subset_iff.mpr hx)).mp h
  have hu : {x} ⊆ X \ Z := by rw [← e]; exact singleton_subset_iff.mpr hx
  rw [e] at ht
  exact (nice_iff (Opened.diff hc _) isClosed_singleton hu).mpr ht

lemma small_pair (hy : SmallSupport n d Y) (hz : SmallSupport n d Z) :
    SmallSupport n d (Y ∪ Z) := by
  obtain ⟨p,hp,ha⟩ := SupportCertificate.avoid n d Y hy
  obtain ⟨q,hq,hb⟩ := SupportCertificate.avoid n d Z hz
  obtain ⟨L,hL⟩ : ∃ L, eval L (p*q) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero hp hq (MvPolynomial.funext fun L => (h L).trans (map_zero _).symm)
  rw [map_mul] at hL
  refine ⟨union_alg hy.1 hz.1,fun j i => L (j,i),fun z hw h => ?_⟩
  exact h.elim (ha L (left_ne_zero_of_mul hL) z hw) (hb L (right_ne_zero_of_mul hL) z hw)

lemma small_total (hy : ProjAlg n Y) : SmallSupport n n Y := by
  refine ⟨hy,fun i j => if i = j then 1 else 0,fun z hz _ => ?_⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  exact ⟨i,by simpa using hi⟩

lemma small_component (ht : TopAt d X) (hy : ProjAlg n Y) (hi : irr Y) (hz : ProjAlg n Z)
    (he : X = Y ∪ Z) (hn : ¬ Y ⊆ Z) : SmallSupport n d Y := by
  obtain ⟨m,_,hm,L,hL⟩ := minimal_dimension (small_total hy)
  have hs : SmallSupport n m Y := small_iff.mpr ⟨hy,L,hL⟩
  obtain ⟨B,hb,hb',_,_,ha⟩ := projective_charts hy hi hm hs
  have hnb : ¬ Y ⊆ B ∪ Z := fun e => (irr_in_union hy hi hb' hz e).elim hb.2 hn
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hnb
  have h := point_transfer hz he ⟨hx,fun h => hx' (Or.inr h)⟩
    (graph_point hy hb' ha ⟨hx,fun h => hx' (Or.inl h)⟩)
  have hxX : x ∈ X := by rw [he]; exact Or.inl hx
  obtain ⟨a,za,na,_⟩ := h.1.2
  have e : 2*m = 2*d := by_contra fun ne => na ((ht x hxX).1 _ ne _ za)
  rwa [show d = m by omega]

theorem small_top (hx : ProjAlg n X) (ht : TopAt d X) : SmallSupport n d X := by
  let P := fun Y : Set (HSpace n) => ∀ Z, ProjAlg n Z → X = Y ∪ Z →
    ∃ W, SmallSupport n d W ∧ X = W ∪ Z
  have step : ∀ Y, ProjAlg n Y → (∀ T, T ⊂ Y → ProjAlg n T → P T) → P Y := by
    intro Y hy ih Z hz he
    by_cases hc : Y ⊆ Z
    · refine ⟨∅,⟨empty_alg _,0,fun _ _ h => (notMem_empty _ h).elim⟩,?_⟩
      rw [he,empty_union,union_eq_self_of_subset_left hc]
    by_cases hi : irr Y
    · exact ⟨Y,small_component ht hy hi hz he hc,he⟩
    obtain ⟨U,V,hu,hv,hu',hv',e⟩ := split_reducible hy
      ((Set.nonempty_of_not_subset hc).mono sdiff_subset) hi
    rw [e,union_assoc] at he
    obtain ⟨W,hw,ew⟩ := ih U hu' hu _ (union_alg hv hz) he
    rw [union_left_comm] at ew
    obtain ⟨T,ht',et⟩ := ih V hv' hv _ (union_alg hw.1 hz) ew
    exact ⟨T ∪ W,small_pair ht' hw,by rw [union_assoc]; exact et⟩
  obtain ⟨W,h,e⟩ := proj_induction P step X hx ∅ (empty_alg _) (union_empty _).symm
  rwa [e,union_empty]

end CoverGraph
end

noncomputable section
namespace CoverGraph
open OMA.S_wp_hodge_conjecture Set Filter
open Route04 Route04.PD
open scoped Classical Topology BigOperators
variable {l N M d : ℕ} {D : Set (HSpace l)} {X : Set (HSpace M)}
  {v : HSpace l → HSpace N}

lemma compact_inverse {k : HSpace l → HSpace M} (hc : IsCompact X)
    (f : C(HSpace M,HSpace l)) (hf : ∀ y ∈ D, f (k y) = y) (e : k '' D = X) :
    ContinuousOn k D := by
  let : CompactSpace X := isCompact_iff_compactSpace.mp hc
  have hm : MapsTo f X D := by
    rw [← e]
    rintro _ ⟨y,hy,rfl⟩
    rwa [hf _ hy]
  let p := fun x : X => (⟨f x.val,hm x.property⟩ : D)
  have hp : Continuous p := (f.continuous.comp continuous_subtype_val).subtype_mk _
  have hs : Function.Surjective p := fun y => ⟨⟨k y,e ▸ mem_image_of_mem k y.property⟩,
    Subtype.ext (hf _ y.property)⟩
  rw [continuousOn_iff_continuous_domRestrict]
  apply (hp.isClosedMap.isQuotientMap hp hs).continuous_iff.mpr
  have he : D.domRestrict k ∘ p = Subtype.val := by
    funext x
    change k (f x.val) = x.val
    have hx := e.symm.subset x.property
    obtain ⟨y,hy,ey⟩ := hx
    rw [← ey,hf y hy]
  rw [he]
  exact continuous_subtype_val

lemma compact_chart {k : HSpace l → HSpace M} (hd : SmoothProj l d D) (hx : ProjAlg M X)
    (f : C(HSpace M,HSpace l)) (hf : ∀ y ∈ D, f (k y) = y) (e : k '' D = X) :
    Nonempty (Patch D X) := by
  let : TietzeExtension.{0,0} ℂ := TietzeExtension.of_homeo Complex.equivRealProdCLM.toHomeomorph
  obtain ⟨g,hg⟩ := extend_map (Tube.compact hd.1).isClosed
    (compact_inverse (Tube.compact hx) f hf e)
  rw [← e]
  refine ⟨g,f,fun y hy => ?_,?_,fun y hy => ?_,?_⟩
  · rw [hg hy]
    exact mem_image_of_mem _ hy
  · rintro _ ⟨y,hy,rfl⟩
    rwa [hf _ hy]
  · rw [hg hy,hf y hy]
  rintro _ ⟨y,hy,rfl⟩
  rw [hf _ hy,hg hy]

lemma top_chart (hd : SmoothProj l d D) (t : Patch D X) : TopAt d X := by
  intro x hx
  have s : {t.g x} ⊆ D := singleton_subset_iff.mpr (t.back hx)
  have h := transport
    (equivBridge t.f t.g t.forward (t.away s) t.back t.undo t.left t.right)
    ((projective hd).point _ (t.back hx))
  rwa [image_singleton,t.right x hx] at h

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

theorem small_graph (hd : SmoothProj l d D)
    (hv : ∀ y ∈ D, ∃ z, z ≠ 0 ∧ projPt z = v y) (e : Fin (M+1) ≃ Fin (l+1) × Fin (N+1))
    (hg : ProjAlg M ((fun y : HSpace l => fun a =>
      y ((e a.1).1,(e a.2).1) * v y ((e a.1).2,(e a.2).2)) '' D)) :
    SmallSupport M d ((fun y : HSpace l => fun a =>
      y ((e a.1).1,(e a.2).1) * v y ((e a.1).2,(e a.2).2)) '' D) := by
  obtain ⟨t⟩ := compact_chart hd hg (forget e) (forget_segre e hv) rfl
  exact small_top hg (top_chart hd t)

end CoverGraph
end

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

def linearForm (A : Vec l →ₗ[ℂ] Vec k) (j : Fin (k+1)) : Pol l :=
  ∑ i : Fin (l+1), X i * C (A (Pi.single i 1) j)

lemma linear_eval (A : Vec l →ₗ[ℂ] Vec k) (j : Fin (k+1)) (z : Vec l) :
    aeval z (linearForm A j) = A z j := by
  have e : (∑ i : Fin (l+1), z i • (Pi.single i 1 : Vec l)) = z := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  have he := congrArg (fun y => A y j) e
  simp only [map_sum,Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul] at he
  simpa [linearForm] using he

lemma linear_closed {W : Set (HSpace l)} {Y : Set (HSpace k)} (hy : ProjAlg k Y)
    (A : Vec l →ₗ[ℂ] Vec k) (hf : ∀ z ∈ reps W, A z ≠ 0 → projPt (A z) ∈ Y)
    {u : Vec l} (hu : u ∈ zeroLocus ℂ (vanishingIdeal ℂ (reps W)))
    (hn : A u ≠ 0) : projPt (A u) ∈ Y := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  apply (of_reps hy _ hn).2
  intro q hq
  let P := linearForm A j * bind₁ (linearForm A) q
  have he (z : Vec l) : aeval z P = A z j * aeval (A z) q := by
    simp only [P,map_mul,linear_eval,aeval_bind₁]
  have hP : P ∈ vanishingIdeal ℂ (reps W) := by
    rw [mem_vanishingIdeal_iff]
    intro z hz
    rw [he]
    by_cases h : A z = 0
    · rw [h,Pi.zero_apply,zero_mul]
    rw [mem_vanishingIdeal_iff.mp hq _ ⟨h,hf z hz h⟩,mul_zero]
  exact (mul_eq_zero.mp ((he u).symm.trans (hu P hP))).resolve_left hj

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
namespace CoverGraph
open OMA.S_wp_hodge_conjecture MvPolynomial Set TeamLoci TeamProjective Incidence
open scoped Classical Topology BigOperators
variable {l k N M B : ℕ} {D : Set (HSpace l)} {v : HSpace l → HSpace N}
  (e : Fin (M+1) ≃ Fin (l+1) × Fin (N+1))

lemma graph_reps (hd : ProjAlg l D) (hv : ∀ y ∈ D, ∃ w, w ≠ 0 ∧ projPt w = v y)
    {u : Vec M} (h : u ∈ reps (segreMap e v '' D)) :
    ∃ z ∈ reps D, ∃ w : Vec N, w ≠ 0 ∧ projPt w = v (projPt z) ∧ pairVec e z w = u := by
  obtain ⟨y,hy,he⟩ := h.2
  obtain ⟨z,hz,rfl⟩ := R03Orbit.rep_of_mem hd hy
  obtain ⟨w,hw,hw'⟩ := hv _ hy
  have he' : projPt (pairVec e z w) = projPt u := by rw [pair_proj,hw']; exact he
  obtain ⟨c,hc,rfl⟩ := TeamLoci.same_ray (pair_ne e hz hw) he'
  refine ⟨z,⟨hz,hy⟩,c • w,smul_ne_zero hc hw,by rw [projPt_smul hc,hw'],?_⟩
  funext i
  simp only [pairVec,Pi.smul_apply,smul_eq_mul]
  ring

lemma minor_eq (hd : ProjAlg l D) (hv : ∀ y ∈ D, ∃ w, w ≠ 0 ∧ projPt w = v y)
    {u : Vec M} (hu : u ∈ repCone (segreMap e v '' D)) (a i : Fin (M+1)) :
    u (e.symm ((e i).1,(e a).2)) * u (e.symm ((e a).1,(e i).2)) = u a * u i := by
  let q : Pol M := X (e.symm ((e i).1,(e a).2)) * X (e.symm ((e a).1,(e i).2)) - X a * X i
  have hq : q ∈ vanishingIdeal ℂ (reps (segreMap e v '' D)) := by
    rw [reps_vanish]
    intro t ht
    obtain ⟨z,_,w,_,_,rfl⟩ := graph_reps e hd hv ht
    simp only [q,map_sub,map_mul,eval_X,pairVec,Equiv.apply_symm_apply]
    ring
  simpa [q,sub_eq_zero] using hu q hq

def column (j : Fin (N+1)) : Vec M →ₗ[ℂ] Vec l where
  toFun u := fun i => u (e.symm (i,j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma column_pair (j : Fin (N+1)) (z : Vec l) (w : Vec N) :
    column e j (pairVec e z w) = w j • z := by
  funext i
  simp [column,pairVec,mul_comm]

lemma column_mem (hd : ProjAlg l D) (hv : ∀ y ∈ D, ∃ w, w ≠ 0 ∧ projPt w = v y)
    {u : Vec M} (hu : u ∈ repCone (segreMap e v '' D)) (j : Fin (N+1))
    (hn : column e j u ≠ 0) : projPt (column e j u) ∈ D := by
  refine linear_closed hd _ ?_ hu hn
  intro t ht
  obtain ⟨z,hz,w,_,_,rfl⟩ := graph_reps e hd hv ht
  rw [column_pair]
  intro h
  have hj : w j ≠ 0 := fun e => h (by rw [e,zero_smul])
  rw [projPt_smul hj]
  exact hz.2

lemma factor_point (hd : ProjAlg l D) (hv : ∀ y ∈ D, ∃ w, w ≠ 0 ∧ projPt w = v y)
    {u : Vec M} (hu : u ∈ repCone (segreMap e v '' D)) (hne : u ≠ 0) :
    ∃ z ∈ reps D, ∃ w : Vec N, w ≠ 0 ∧ ∃ c : ℂ, c ≠ 0 ∧ pairVec e z w = c • u := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hne
  change u a ≠ 0 at ha
  let w : Vec N := fun j => u (e.symm ((e a).1,j))
  let z := column e (e a).2 u
  have hw : w ≠ 0 := fun h => ha (by simpa [w] using congrFun h (e a).2)
  have hz : z ≠ 0 := fun h => ha (by simpa [z,column] using congrFun h (e a).1)
  exact ⟨z,⟨hz,column_mem e hd hv hu _ hz⟩,w,hw,u a,ha,funext (minor_eq e hd hv hu a)⟩

variable (b : Fin (B+1) ≃ Fin (k+1) × Fin (N+1))

def tensor (A : Vec l →ₗ[ℂ] Vec k) : Vec M →ₗ[ℂ] Vec B where
  toFun u := fun a => A (column e (b a).2 u) (b a).1
  map_add' x y := by funext a; simp
  map_smul' c x := by funext a; simp

lemma tensor_pair (A : Vec l →ₗ[ℂ] Vec k) (z : Vec l) (w : Vec N) :
    tensor e b A (pairVec e z w) = pairVec b (A z) w := by
  funext a
  simp [tensor,column_pair,pairVec,mul_comm]

end CoverGraph
end

noncomputable section
namespace CoverGraph
open OMA.S_wp_hodge_conjecture MvPolynomial Set TeamLoci TeamProjective Incidence
open scoped Classical Topology BigOperators
variable {l k N M B d : ℕ} {I : Type} {D : Set (HSpace l)} {Y : Set (HSpace k)}
  {v : HSpace k → HSpace N} {p : HSpace l → HSpace k}
  {e : Fin (M+1) ≃ Fin (l+1) × Fin (N+1)} {b : Fin (B+1) ≃ Fin (k+1) × Fin (N+1)}

lemma tensor_mem (hd : ProjAlg l D) (hp : MapsTo p D Y)
    (hv : ∀ y ∈ Y, ∃ w, w ≠ 0 ∧ projPt w = v y)
    (hg : ProjAlg B (segreMap b v '' Y)) (A : Vec l →ₗ[ℂ] Vec k)
    (ha : ∀ z, z ≠ 0 → projPt z ∈ D → A z ≠ 0 → projPt (A z) = p (projPt z))
    {u : Vec M} (hu : u ∈ repCone (segreMap e (v ∘ p) '' D)) (hn : tensor e b A u ≠ 0) :
    projPt (tensor e b A u) ∈ segreMap b v '' Y := by
  refine linear_closed hg _ ?_ hu hn
  intro t ht
  obtain ⟨z,hz,w,_,hw,rfl⟩ := graph_reps e hd (v:=v ∘ p) (fun _ h => hv _ (hp h)) ht
  rw [tensor_pair]
  intro hne
  have hn' : A z ≠ 0 := by
    intro h
    apply hne
    funext i
    simp [pairVec,h]
  rw [pair_proj,ha z hz.1 hz.2 hn',hw]
  exact mem_image_of_mem _ (hp hz.2)

theorem pull_graph (hd : ProjAlg l D) (hp : MapsTo p D Y)
    (hv : ∀ y ∈ Y, ∃ w, w ≠ 0 ∧ projPt w = v y)
    (hg : ProjAlg B (segreMap b v '' Y)) (A : I → Vec l →ₗ[ℂ] Vec k)
    (ha : ∀ z, z ≠ 0 → projPt z ∈ D → ∃ i, A i z ≠ 0)
    (he : ∀ i z, z ≠ 0 → projPt z ∈ D → A i z ≠ 0 → projPt (A i z) = p (projPt z))
    (e : Fin (M+1) ≃ Fin (l+1) × Fin (N+1)) : ProjAlg M (segreMap e (v ∘ p) '' D) := by
  have hval (x) (hx : x ∈ D) : ∃ w, w ≠ 0 ∧ projPt w = (v ∘ p) x := hv _ (hp hx)
  apply equations_of_cone
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,rfl⟩ := R03Orbit.rep_of_mem hd hx
    obtain ⟨w,hw,hw'⟩ := hval _ hx
    exact ⟨_,pair_ne e hz hw,by rw [pair_proj,hw']; rfl⟩
  intro u hu hne
  obtain ⟨z,hz,w,hw,c,hc,ez⟩ := factor_point e hd hval hu hne
  obtain ⟨i,hi⟩ := ha z hz.1 hz.2
  have eq : pairVec b (A i z) w = c • tensor e b (A i) u := by
    rw [← tensor_pair e,ez,map_smul]
  have hn : tensor e b (A i) u ≠ 0 := by
    intro h
    exact pair_ne b hi hw (by rw [eq,h,smul_zero])
  have h := tensor_mem hd hp hv hg (A i) (he i) hu hn
  rw [← projPt_smul hc,← eq,pair_proj] at h
  obtain ⟨y,hy,ey⟩ := h
  have ey' : y = projPt (A i z) := by
    have e1 := congrArg (forget b) ey
    rw [forget_segre b hv y hy] at e1
    have e2 := forget_segre b (D:={projPt (A i z)}) (v:=fun _ => projPt w)
      (fun _ _ => ⟨w,hw,rfl⟩) _ (mem_singleton _)
    exact e1.trans e2
  subst y
  have hw' : v (projPt (A i z)) = projPt w := by
    change pairSpace b _ _ = _ at ey
    have e2 := congrArg (lastSpace b) ey
    rwa [last_pair b hi,last_pair b hi] at e2
  rw [he i z hz.1 hz.2 hi] at hw'
  refine ⟨projPt z,hz.2,?_⟩
  change pairSpace e _ (v (p (projPt z))) = _
  rw [hw',← pair_proj,ez,projPt_smul hc]

lemma index_pair (l N : ℕ) : ∃ M, Nonempty (Fin (M+1) ≃ Fin (l+1) × Fin (N+1)) := by
  refine ⟨l*N+l+N,⟨Fintype.equivOfCardEq ?_⟩⟩
  simp only [Fintype.card_prod,Fintype.card_fin]
  ring

theorem pull_small (hd : SmoothProj l d D) (hp : MapsTo p D Y)
    (hv : ∀ y ∈ Y, ∃ w, w ≠ 0 ∧ projPt w = v y)
    (hg : ∃ (B : ℕ) (b : Fin (B+1) ≃ Fin (k+1) × Fin (N+1)),
      ProjAlg B ((fun y : HSpace k => fun a =>
        y ((b a.1).1,(b a.2).1) * v y ((b a.1).2,(b a.2).2)) '' Y))
    (A : I → Vec l →ₗ[ℂ] Vec k)
    (ha : ∀ z, z ≠ 0 → projPt z ∈ D → ∃ i, A i z ≠ 0)
    (he : ∀ i z, z ≠ 0 → projPt z ∈ D → A i z ≠ 0 → projPt (A i z) = p (projPt z)) :
    ∃ (M : ℕ) (e : Fin (M+1) ≃ Fin (l+1) × Fin (N+1)),
      SmallSupport M d ((fun z : HSpace l => fun a =>
        z ((e a.1).1,(e a.2).1) * v (p z) ((e a.1).2,(e a.2).2)) '' D) := by
  obtain ⟨B,b,hg⟩ := hg
  obtain ⟨M,⟨e⟩⟩ := index_pair l N
  exact ⟨M,e,small_graph hd (v:=v ∘ p) (fun _ h => hv _ (hp h)) e
    (pull_graph hd.1 hp hv (b:=b) hg A ha he e)⟩

end CoverGraph
end

noncomputable section
namespace CoverGraph
open OMA.S_wp_hodge_conjecture Set Filter TeamLoci TeamProjective
open scoped Topology Classical
variable {k d M N : ℕ} {Y : Set (HSpace k)} {E : Type} [TopologicalSpace E] {q : E → Y}
  (e : Fin (M+1) ≃ Fin (k+1) × Fin (N+1)) (hy : SmoothProj k d Y) (s : Frame d q N)

def embed (a : E) := pairSpace e (q a).val (project hy.1 s a)

lemma embed_formula (a : E) {z : Vec k} (hz : z ≠ 0) (he : projPt z = (q a).val) :
    embed e hy s a = projPt (pairVec e z (s.vec a z)) := by
  rw [embed,pair_proj,project_eq _ _ hz he,he]

lemma embed_left (a : E) : forget e (embed e hy s a) = (q a).val := by
  obtain ⟨z,hz,he⟩ := R03Orbit.rep_of_mem hy.1 (q a).property
  rw [embed,project_eq hy.1 s hz he]
  have hh := R03Orbit.trace_point (s.nz a z hz he)
  funext i
  simp [forget,pairSpace,← Finset.mul_sum,hh]

lemma embed_right (a : E) : lastSpace e (embed e hy s a) = project hy.1 s a := by
  obtain ⟨z,hz,he⟩ := R03Orbit.rep_of_mem hy.1 (q a).property
  rw [embed,← he,last_pair e hz]

lemma embed_injective (h : ∀ a b, q a = q b → project hy.1 s a = project hy.1 s b → a = b) :
    Function.Injective (embed e hy s) := by
  intro a b he
  exact h a b (Subtype.ext (by rw [← embed_left e hy s a,← embed_left e hy s b,he]))
    (by rw [← embed_right e hy s a,← embed_right e hy s b,he])

lemma embed_cont (hq : IsCoveringMap q) : Continuous (embed e hy s) := by
  have h1 : Continuous (fun a => (q a).val) := continuous_subtype_val.comp hq.continuous
  have h2 := project_cont hy hq s
  exact continuous_pi fun a =>
    ((continuous_apply _).comp h1).mul ((continuous_apply _).comp h2)

lemma embed_blocks (z : Vec M) (hz : z ≠ 0) (he : projPt z ∈ range (embed e hy s)) :
    (∃ i, column e i z ≠ 0) ∧
    ∀ i, column e i z ≠ 0 → projPt (column e i z) = forget e (projPt z) := by
  obtain ⟨a,ha⟩ := he
  obtain ⟨w,hw,hw'⟩ := R03Orbit.rep_of_mem hy.1 (q a).property
  let t := s.vec a w
  have ht : t ≠ 0 := s.nz _ _ hw hw'
  have heq : projPt (pairVec e w t) = projPt z := (embed_formula e hy s a hw hw').symm.trans ha
  obtain ⟨c,hc,rfl⟩ := same_ray (pair_ne e hw ht) heq
  constructor
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp ht
    exact ⟨i,by rw [map_smul,column_pair]; exact smul_ne_zero hc (smul_ne_zero hi hw)⟩
  intro i
  rw [map_smul,column_pair,← ha,embed_left]
  intro h
  have hi : t i ≠ 0 := fun h' => h (by rw [h',zero_smul,smul_zero])
  rw [projPt_smul hc,projPt_smul hi,hw']

variable {a : E} (C : LiftChart d q a)
def liftedVec (t : HChartSpace d) := pairVec e (C.g t) (s.vec (C.r t) (C.g t))

lemma lifted_eq {t} (ht : t ∈ C.U) : projPt (liftedVec e s C t) = embed e hy s (C.r t) :=
  (embed_formula e hy s _ (C.hol.2.2 _ ht).1 (C.rep _ ht).symm).symm

lemma lifted_hol : HolLiftInto (range (embed e hy s)) C.U (liftedVec e s C) := by
  refine ⟨C.hol.1,differentiableOn_pi.mpr fun i => ?_,fun t ht => ?_⟩
  · exact (differentiableOn_pi.mp C.hol.2.1 (e i).1).mul
      (differentiableOn_pi.mp (s.smooth C) (e i).2)
  have hn := (C.hol.2.2 _ ht).1
  exact ⟨pair_ne e hn (s.nz _ _ hn (C.rep _ ht).symm),C.r t,(lifted_eq e hy s C ht).symm⟩

include hy in
lemma lifted_inj (u) (hu : u ∈ C.U) :
    Function.Injective (fderiv ℝ (fun t => projPt (liftedVec e s C t)) u) := by
  let f := fun t => projPt (liftedVec e s C t)
  have h : (forget e) ∘ f =ᶠ[𝓝 u] fun t => projPt (C.g t) := by
    filter_upwards [C.hol.1.mem_nhds hu] with t ht
    exact (congrArg (forget e) (lifted_eq e hy s C ht)).trans
      ((embed_left e hy s _).trans (C.rep _ ht))
  have hf : DifferentiableAt ℝ f u := Route04.Segre.hol_differentiable (lifted_hol e hy s C) hu
  have hg : DifferentiableAt ℝ (forget e) (f u) := by
    change DifferentiableAt ℝ
      (fun x : HSpace M => fun i : Fin (k+1) × Fin (k+1) => ∑ j, x (e.symm (i.1,j),e.symm (i.2,j))) (f u)
    fun_prop
  have hi := C.inj u hu
  rw [← h.fderiv_eq,fderiv_comp u hg hf] at hi
  exact fun x y he => hi (congrArg (fderiv ℝ (forget e) (f u)) he)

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
namespace CoverGraph
open OMA.S_wp_hodge_conjecture Set Filter TeamLoci TeamProjective
open scoped Topology Classical
variable {k d M N : ℕ} {Y : Set (HSpace k)} {E : Type} [TopologicalSpace E] {q : E → Y}
  (e : Fin (M+1) ≃ Fin (k+1) × Fin (N+1)) (hy : SmoothProj k d Y) (s : Frame d q N)

lemma embed_atlas (hq : IsCoveringMap q) (hi : Topology.IsEmbedding (embed e hy s)) :
    TeamChow.Atlas M d (range (embed e hy s)) := by
  rintro _ ⟨a,rfl⟩
  have : Nonempty E := ⟨a⟩
  let f := embed e hy s
  let j := Function.invFun f
  have hj : ∀ b, j (f b) = b := Function.leftInverse_invFun hi.injective
  obtain ⟨C⟩ := lifted_chart hy hq a
  obtain ⟨V,hV,he⟩ := hi.isInducing.isOpen_iff.mp C.opened
  have hv (b) : f b ∈ V ↔ b ∈ C.V := Set.ext_iff.mp he b
  have hcont : ContinuousOn j (range f ∩ V) := by
    apply hi.continuousOn_iff.mpr
    apply continuousOn_id.congr
    rintro _ ⟨⟨b,rfl⟩,_⟩
    exact congrArg f (hj b)
  have hmem : MapsTo j (range f ∩ V) C.V := by
    rintro _ ⟨⟨b,rfl⟩,hb⟩
    rw [hj]
    exact (hv b).mp hb
  refine ⟨C.U,V,liftedVec e s C,C.h ∘ j,lifted_hol e hy s C,hV,(hv a).mpr C.mem,?_,
    C.inv.comp hcont hmem,?_,lifted_inj e hy s C⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨t,ht,rfl⟩
      simp only [lifted_eq e hy s C ht]
      exact ⟨mem_range_self _,(hv _).mpr (C.fwd ht)⟩
    rintro _ ⟨⟨b,rfl⟩,hb⟩
    have h := (hv b).mp hb
    exact ⟨C.h b,C.maps h,(lifted_eq e hy s C (C.maps h)).trans (congrArg f (C.back b h))⟩
  intro t ht
  change C.h (j (projPt (liftedVec e s C t))) = t
  have hh : projPt (liftedVec e s C t) = f (C.r t) := lifted_eq e hy s C ht
  rw [hh,hj,C.left t ht]

lemma maps_forget : MapsTo (forget e) (range (embed e hy s)) Y := by
  rintro _ ⟨a,rfl⟩
  rw [embed_left]
  exact (q a).property

lemma exact_cover (hq : IsCoveringMap q) (hi : Topology.IsEmbedding (embed e hy s))
    {δ : ℕ} (hf : Nonempty (∀ y, {z // q z = y} ≃ Fin δ)) :
    let p := fun z : range (embed e hy s) => (⟨forget e z.val,maps_forget e hy s z.property⟩ : Y)
    IsCoveringMap p ∧ Nonempty (∀ y, {z // p z = y} ≃ Fin δ) := by
  intro p
  let h := hi.toHomeomorph.symm
  have he : p = q ∘ h := by
    funext z
    obtain ⟨a,rfl⟩ := hi.toHomeomorph.surjective z
    rw [Function.comp_apply,show h (hi.toHomeomorph a) = a from hi.toHomeomorph.symm_apply_apply a]
    exact Subtype.ext (embed_left e hy s a)
  rw [he]
  obtain ⟨b⟩ := hf
  exact ⟨hq.comp_homeomorph h,⟨fun y =>
    (Equiv.subtypeEquiv h.toEquiv (fun _ => Iff.rfl)).trans (b y)⟩⟩

end CoverGraph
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

lemma liftCone_ker_snd {g : E d → Vec n} {U : Set (E d)} (hh : HolLiftInto X U g)
    {a : E d} (ha : a ∈ U) {c : ℂ} (hc : c ≠ 0)
    (hi : Function.Injective (fderiv ℝ (fun u => projPt (g u)) a))
    {v : ℂ × E d} (hv : fderiv ℝ (liftCone g) (c,a) v = 0) : v.2 = 0 := by
  have hs : DifferentiableAt ℝ (liftCone g) (c,a) :=
    ((liftCone_smooth hh).differentiableAt
      (continuousAt_snd.preimage_mem_nhds (hh.1.mem_nhds ha))).restrictScalars ℝ
  have hp : DifferentiableAt ℝ projPt (liftCone g (c,a)) :=
    (Route04.Segre.contDiffAt_projPt (smul_ne_zero hc (hh.2.2 a ha).1) 1).differentiableAt one_ne_zero
  have he : projPt ∘ liftCone g =ᶠ[𝓝 (c,a)] (fun u => projPt (g u)) ∘ Prod.snd := by
    filter_upwards [(continuousAt_fst (p := (c,a))).eventually_ne hc] with t ht
    exact projPt_smul ht _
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
open OMA.S_wp_hodge_conjecture Set TeamLoci
open scoped Topology Classical BigOperators
variable {k d N : ℕ} {Y : Set (HSpace k)} {E : Type} [TopologicalSpace E]
  [CompactSpace E] [SimplyConnectedSpace E]

theorem cover_of_sections
    (hy : SmoothProj k d Y) (q : E → Y) (hq : IsCoveringMap q)
    {δ : ℕ} (hf : Nonempty (∀ y, {z // q z = y} ≃ Fin δ)) (hδ : 0 < δ)
    (hs : Separates d q) {v : HSpace k → HSpace N}
    (hv : ∀ y ∈ Y, ∃ z, z ≠ 0 ∧ projPt z = v y)
    (hg : ∃ (M : ℕ) (e : Fin (M+1) ≃ Fin (k+1) × Fin (N+1)),
      ProjAlg M ((fun y : HSpace k => fun a =>
        y ((e a.1).1,(e a.2).1) * v y ((e a.1).2,(e a.2).2)) '' Y)) :
    ∃ l D, SmoothProj l d D ∧ SimplyConnectedSpace (↥D) ∧
      ∃ (p : HSpace l → HSpace k) (hp : MapsTo p D Y) (δ : ℕ),
      let q : ↥D → ↥Y := fun y => ⟨p y.val,hp y.property⟩
      IsCoveringMap q ∧ Nonempty (∀ y, {z // q z = y} ≃ Fin δ) ∧ 0 < δ ∧
      ∃ (M : ℕ) (e : Fin (M+1) ≃ Fin (l+1) × Fin (N+1)),
        SmallSupport M d ((fun z : HSpace l => fun a =>
          z ((e a.1).1,(e a.2).1) * v (p z) ((e a.1).2,(e a.2).2)) '' D) := by
  obtain ⟨n,s,h⟩ := frame_exists hy hq hs
  obtain ⟨M,⟨e⟩⟩ := index_pair k n
  let f := embed e hy s
  have hc : Continuous f := embed_cont e hy s hq
  have hi := (hc.isClosedEmbedding (embed_injective e hy s h)).isEmbedding
  have ha := embed_atlas e hy s hq hi
  have hd : SmoothProj M d (range f) := ⟨TeamChow.algebraic (isCompact_range hc) ha,isConnected_range hc,ha⟩
  obtain ⟨h1,h2⟩ := exact_cover e hy s hq hi hf
  refine ⟨M,range f,hd,hi.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace,
    forget e,maps_forget e hy s,δ,h1,h2,hδ,?_⟩
  exact pull_small hd (maps_forget e hy s) hv hg (column e)
    (fun z hz h => (embed_blocks e hy s z hz h).1)
    (fun i z hz h => (embed_blocks e hy s z hz h).2 i)

end CoverGraph
end

noncomputable section
namespace CoverPath
open Set Filter Topology
open scoped Classical

variable {X : Type} [TopologicalSpace X] {b : X}

structure Point (b : X) where
  dest : X
  track : Path.Homotopic.Quotient b dest

variable {u v w : Point b} {U V : Set X}

def sheet (U : Set X) (u : Point b) : Set (Point b) :=
  {v | ∃ p : Path u.dest v.dest, (∀ t, p t ∈ U) ∧
    u.track.trans (Path.Homotopic.Quotient.mk p) = v.track}

lemma same_sheet (hu : u.dest ∈ U) : u ∈ sheet U u :=
  ⟨Path.refl _,fun _ => hu,Path.Homotopic.Quotient.trans_refl _⟩

lemma sheet_dest (h : v ∈ sheet U u) : v.dest ∈ U := by
  obtain ⟨p,hp,_⟩ := h
  exact JoinedIn.target_mem ⟨p,hp⟩

lemma sheet_mono (h : U ⊆ V) : sheet U u ⊆ sheet V u := by
  rintro v ⟨p,hp,he⟩
  exact ⟨p,fun t => h (hp t),he⟩

lemma sheet_symm (h : v ∈ sheet U u) : u ∈ sheet U v := by
  obtain ⟨p,hp,he⟩ := h
  refine ⟨p.symm,fun _ => hp _,?_⟩
  rw [← he,Path.Homotopic.Quotient.mk_symm,Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_symm,Path.Homotopic.Quotient.trans_refl]

lemma sheet_trans (h : v ∈ sheet U u) (h' : w ∈ sheet U v) : w ∈ sheet U u := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨q,hq,he'⟩ := h'
  refine ⟨p.trans q,?_,?_⟩
  · intro t
    rw [Path.trans_apply]
    split
    · exact hp _
    · exact hq _
  rw [Path.Homotopic.Quotient.mk_trans,← Path.Homotopic.Quotient.trans_assoc,he,he']

lemma sheet_unique (hU : IsSimplyConnected U) (h : v ∈ sheet U u) (e : u.dest = v.dest) :
    u = v := by
  cases u with | mk x a =>
  cases v with | mk y c =>
  change x = y at e
  subst y
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨H,_⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp hU).2 x p hp
  change a.trans (Path.Homotopic.Quotient.mk p) = c at he
  have he' : Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.refl x :=
    Path.Homotopic.Quotient.eq.mpr ⟨H⟩
  rw [he',Path.Homotopic.Quotient.trans_refl] at he
  rw [he]

lemma sheet_surj (hU : IsPathConnected U) (hu : u.dest ∈ U) :
    SurjOn Point.dest (sheet U u) U := by
  intro y hy
  obtain ⟨p,hp⟩ := hU.joinedIn _ hu _ hy
  exact ⟨⟨y,u.track.trans (Path.Homotopic.Quotient.mk p)⟩,⟨p,hp,rfl⟩,rfl⟩

instance pointTopology (b : X) : TopologicalSpace (Point b) where
  IsOpen S := ∀ u ∈ S, ∃ U : Set X, IsOpen U ∧ u.dest ∈ U ∧ sheet U u ⊆ S
  isOpen_univ := fun _ _ => ⟨univ,isOpen_univ,mem_univ _,subset_univ _⟩
  isOpen_inter := by
    intro S T hS hT u hu
    obtain ⟨U,hU,h1,h2⟩ := hS u hu.1
    obtain ⟨V,hV,h3,h4⟩ := hT u hu.2
    exact ⟨_,hU.inter hV,⟨h1,h3⟩,subset_inter ((sheet_mono inter_subset_left).trans h2)
      ((sheet_mono inter_subset_right).trans h4)⟩
  isOpen_sUnion := by
    intro S hS u hu
    obtain ⟨T,hT,ht⟩ := mem_sUnion.mp hu
    obtain ⟨U,hU,h1,h2⟩ := hS T hT u ht
    exact ⟨U,hU,h1,h2.trans (subset_sUnion_of_mem hT)⟩

lemma sheet_open (hU : IsOpen U) (u : Point b) : IsOpen (sheet U u) :=
  fun _ h => ⟨U,hU,sheet_dest h,fun _ => sheet_trans h⟩

lemma dest_cont (b : X) : Continuous (@Point.dest X _ b) :=
  continuous_def.mpr (fun U hU _ h => ⟨U,hU,h,fun _ => sheet_dest⟩)

def Atlas (X : Type) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∀ U ∈ 𝓝 x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsSimplyConnected V

lemma dest_open (ha : Atlas X) (b : X) : IsOpenMap (@Point.dest X _ b) := by
  intro S hS
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨U,hU,h1,h2⟩ := hS u hu
  obtain ⟨V,hV,h3,h4,h5⟩ := ha _ _ (hU.mem_nhds h1)
  exact mem_of_superset (hV.mem_nhds h3)
    ((sheet_surj h5.isPathConnected h3).trans (image_mono ((sheet_mono h4).trans h2)))

end CoverPath
end

noncomputable section
namespace CoverPath
open Set Filter Topology
open scoped Classical

variable {X : Type} [TopologicalSpace X] {b : X} {d : ℕ}

lemma Atlas.path [ConnectedSpace X] (ha : Atlas X) : PathConnectedSpace X := by
  have : LocallyPathConnectedSpace X := by
    constructor
    intro x
    rw [hasBasis_self]
    intro U hu
    obtain ⟨V,hv,hx,hsub,hc⟩ := ha x U hu
    exact ⟨V,hv.mem_nhds hx,hc.isPathConnected,hsub⟩
  exact PathConnectedSpace.of_locallyPathConnectedSpace

def walkEquiv {x : X} (p : Path.Homotopic.Quotient b x) :
    Path.Homotopic.Quotient b x ≃ Path.Homotopic.Quotient b b where
  toFun u := u.trans p.symm
  invFun v := v.trans p
  left_inv u := by simp
  right_inv v := by simp

lemma enumerate [PathConnectedSpace X] (hf : Finite (FundamentalGroup X b)) :
    ∃ d : ℕ, 0 < d ∧ Nonempty (∀ x : X, Path.Homotopic.Quotient b x ≃ Fin d) := by
  obtain ⟨d,⟨e⟩⟩ := finite_iff_exists_equiv_fin.mp hf
  have hpos := (e 1).isLt
  exact ⟨d,lt_of_le_of_lt (Nat.zero_le _) hpos,
    ⟨fun x => (walkEquiv (.mk (PathConnectedSpace.somePath b x))).trans e⟩⟩

def endpointEquiv (b x : X) :
    Path.Homotopic.Quotient b x ≃ {u : Point b // u.dest = x} := by
  refine Equiv.ofBijective (fun p => ⟨⟨x,p⟩,rfl⟩) ⟨?_,?_⟩
  · intro p q e
    exact (Point.mk.inj (congrArg Subtype.val e)).2.eq
  rintro ⟨⟨y,p⟩,h⟩
  change y = x at h
  subst y
  exact ⟨p,rfl⟩

lemma cover (ha : Atlas X) (hd : 0 < d) (e : ∀ x : X, Path.Homotopic.Quotient b x ≃ Fin d) :
    IsCoveringMap (@Point.dest X _ b) := by
  intro x
  obtain ⟨U,hU,hx,_,hc⟩ := ha x univ univ_mem
  let a : Fin d → Point b := fun i => ⟨x,(e x).symm i⟩
  let S := fun i => sheet U (a i)
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have : Nonempty (X → Point b) := ⟨fun _ => ⟨b,.refl b⟩⟩
  have hs (i) : SurjOn Point.dest (S i) U := sheet_surj hc.isPathConnected hx
  have inj (i) : InjOn Point.dest (S i) := by
    intro u hu v hv he
    exact sheet_unique hc (sheet_trans (sheet_symm hu) hv) he
  have ho (i) {V : Set X} (hv : V ⊆ U) :
      IsOpen V ↔ IsOpen (Point.dest ⁻¹' V ∩ S i) := by
    refine ⟨fun h => (h.preimage (dest_cont b)).inter (sheet_open hU _),fun h => ?_⟩
    have he : Point.dest '' (Point.dest ⁻¹' V ∩ S i) = V := by
      rw [image_preimage_inter]
      exact inter_eq_self_of_subset_left (hv.trans (hs i))
    exact he ▸ dest_open ha b _ h
  have dis : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    apply disjoint_left.mpr
    intro u hui huj
    have he := sheet_unique hc (sheet_trans hui (sheet_symm huj)) rfl
    exact hij ((e x).symm.injective (Point.mk.inj he).2.eq)
  have ex : Point.dest ⁻¹' U ⊆ ⋃ i, S i := by
    intro u hu
    obtain ⟨⟨v,p⟩,hv,he⟩ := sheet_surj hc.isPathConnected (u := u) hu hx
    change v = x at he
    subst v
    apply mem_iUnion.mpr
    refine ⟨e x p,?_⟩
    simp only [S,a,Equiv.symm_apply_apply]
    exact sheet_symm hv
  let t := IsOpen.trivializationDiscrete S U hU ho inj hs dis ex
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage
    (IsEvenlyCovered.of_trivialization (t := t) hx)

end CoverPath
end

noncomputable section
namespace CoverPath
open Set Filter Topology unitInterval
open scoped Classical

variable {X : Type} [TopologicalSpace X] {b x y : X}

def unroll (p : Path x y) (a : Path.Homotopic.Quotient b x) (t : I) : Point b :=
  ⟨p t,(a.cast rfl p.source).trans (.mk (p.subpath 0 t))⟩

lemma shift_dest {x' : X} (e : x' = x) (a : Path.Homotopic.Quotient b x) :
    (⟨x',a.cast rfl e⟩ : Point b) = ⟨x,a⟩ := by
  subst x'
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]

lemma unroll_zero (p : Path x y) (a : Path.Homotopic.Quotient b x) :
    unroll p a 0 = ⟨x,a⟩ := by
  unfold unroll
  rw [Path.subpath_self,Path.Homotopic.Quotient.mk_refl,Path.Homotopic.Quotient.trans_refl]
  exact shift_dest p.source a

lemma shift_both {x' y' : X} (ex : x' = x) (ey : y' = y) (a : Path.Homotopic.Quotient b x)
    (c : Path.Homotopic.Quotient x y) :
    (⟨y',(a.cast rfl ex).trans (c.cast ex ey)⟩ : Point b) = ⟨y,a.trans c⟩ := by
  subst x'
  subst y'
  simp

lemma unroll_one (p : Path x y) (a : Path.Homotopic.Quotient b x) :
    unroll p a 1 = ⟨y,a.trans (.mk p)⟩ := by
  unfold unroll
  rw [Path.subpath_zero_one,Path.Homotopic.Quotient.mk_cast]
  exact shift_both p.source p.target a _

lemma unroll_cont (p : Path x y) (a : Path.Homotopic.Quotient b x) :
    Continuous (unroll p a) := by
  apply continuous_def.mpr
  intro S hS
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  obtain ⟨V,hV,htv,hsub⟩ := hS (unroll p a t) ht
  obtain ⟨s,u,ht',hsu,he⟩ := exists_Icc_mem_subset_of_mem_nhds
    ((hV.preimage p.continuous).mem_nhds (show t ∈ p ⁻¹' V from htv))
  apply mem_of_superset hsu
  intro v hv
  apply hsub
  refine ⟨p.subpath t v,?_,?_⟩
  · intro r
    have h : p.subpath t v r ∈ Set.range (p.subpath t v) := ⟨r,rfl⟩
    rw [Path.range_subpath] at h
    exact (image_subset_iff.mpr ((uIcc_subset_Icc ht' hv).trans he)) h
  change ((a.cast rfl p.source).trans (.mk (p.subpath 0 t))).trans (.mk (p.subpath t v)) =
    (a.cast rfl p.source).trans (.mk (p.subpath 0 v))
  rw [Path.Homotopic.Quotient.trans_assoc,← Path.Homotopic.Quotient.mk_trans]
  exact congrArg _ (Path.Homotopic.Quotient.eq.mpr ⟨Path.Homotopy.subpathTransSubpath p 0 t v⟩)

lemma joined_origin (u : Point b) : Joined (⟨b,.refl b⟩ : Point b) u := by
  obtain ⟨x,a⟩ := u
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  refine ⟨⟨⟨_,unroll_cont p (.refl b)⟩,unroll_zero p _,?_⟩⟩
  exact (unroll_one p _).trans (by simp)

lemma point_paths (b : X) : PathConnectedSpace (Point b) :=
  ⟨⟨⟨b,.refl b⟩⟩,fun u v => (joined_origin u).symm.trans (joined_origin v)⟩

lemma unroll_end (h : IsCoveringMap (@Point.dest X _ b)) {u v : Point b} (p : Path u v) :
    u.track.trans (.mk (p.map (dest_cont b))) = v.track := by
  let c := p.map (dest_cont b)
  have he : unroll c u.track = p := h.eq_of_comp_eq (unroll_cont c _) p.continuous rfl 0
    ((unroll_zero c u.track).trans p.source.symm)
  have hf : (⟨v.dest,u.track.trans (.mk c)⟩ : Point b) = ⟨v.dest,v.track⟩ :=
    (unroll_one c u.track).symm.trans ((congrFun he 1).trans p.target)
  exact (Point.mk.inj hf).2.eq

lemma point_simple (h : IsCoveringMap (@Point.dest X _ b)) : SimplyConnectedSpace (Point b) := by
  refine simply_connected_iff_paths_homotopic'.mpr ⟨point_paths b,?_⟩
  intro u v p q
  have hp := unroll_end h p
  have hq := unroll_end h q
  have he := congrArg (fun a => u.track.symm.trans a) (hp.trans hq.symm)
  simp only [← Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans] at he
  exact Path.Homotopic.Quotient.eq.mp (h.injective_path_homotopic_map u v he)

end CoverPath
end

noncomputable section
namespace CoverPath
open Set Filter Topology
open scoped Classical

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] {q : E → X}

lemma closed_cover (h : IsCoveringMap q) (hf : ∀ y, Finite (q ⁻¹' {y})) :
    IsClosedMap q := by
  intro A hA
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨_,U,hu,ho,_,e,he⟩ := h y
  have : Finite (q ⁻¹' {y}) := hf y
  have hc : IsClosed (Prod.fst '' (e '' (Subtype.val ⁻¹' A))) :=
    isClosedMap_fst_of_compactSpace _ (e.isClosedMap _ (hA.preimage continuous_subtype_val))
  have hu' : (⟨y,hu⟩ : U) ∈ (Prod.fst '' (e '' (Subtype.val ⁻¹' A)))ᶜ := by
    rintro ⟨_,⟨z,hz,rfl⟩,hz'⟩
    exact hy ⟨_,hz,(he z).symm.trans (congrArg Subtype.val hz')⟩
  refine mem_of_superset ((ho.isOpenMap_subtype_val _ hc.isOpen_compl).mem_nhds
    (mem_image_of_mem Subtype.val hu')) ?_
  rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,hb'⟩
  let c : q ⁻¹' U := ⟨b,show q b ∈ U from hb'.symm ▸ a.property⟩
  exact ha ⟨_,⟨c,hb,rfl⟩,Subtype.ext ((he c).trans hb')⟩

lemma compact_cover [CompactSpace X] (h : IsCoveringMap q) (hf : ∀ y, Finite (q ⁻¹' {y})) :
    CompactSpace E := by
  have hp : IsProperMap q := isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨h.continuous,closed_cover h hf,fun y => (Set.finite_coe_iff.mp (hf y)).isCompact⟩
  exact isCompact_univ_iff.mp (hp.isCompact_preimage isCompact_univ)

lemma hausdorff_cover [T2Space X] (h : IsCoveringMap q) : T2Space E := by
  constructor
  intro a b hab
  by_cases he : q a = q b
  · exact h.isSeparatedMap _ _ he hab
  obtain ⟨U,V,hU,hV,ha,hb,hd⟩ := t2_separation he
  exact ⟨_,_,hU.preimage h.continuous,hV.preimage h.continuous,ha,hb,
    disjoint_left.mpr fun _ hz hz' => disjoint_left.mp hd hz hz'⟩

end CoverPath
end

noncomputable section
namespace CoverPath
open OMA.S_wp_hodge_conjecture Set Metric Filter Topology
open scoped Classical

variable {X : Type} [TopologicalSpace X] {k d : ℕ} {Y : Set (HSpace k)}

lemma atlas_of_open (h : ∀ x : X, ∃ U : Set (HChartSpace d), IsOpen U ∧
    ∃ f : U → X, IsOpenEmbedding f ∧ x ∈ range f) : Atlas X := by
  intro x W hw
  obtain ⟨U,ho,f,hf,y,rfl⟩ := h x
  obtain ⟨V,hs,hv,hy⟩ := _root_.mem_nhds_iff.mp (hf.continuous.continuousAt.preimage_mem_nhds hw)
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp
    ((ho.isOpenMap_subtype_val _ hv).mem_nhds (mem_image_of_mem Subtype.val hy))
  let B := ball y.val r
  let A : Set U := Subtype.val ⁻¹' B
  have hB : (Subtype.val '' A) = B := by
    refine Subset.antisymm (image_subset_iff.mpr Subset.rfl) ?_
    intro z hz
    obtain ⟨w,_,rfl⟩ := hr' hz
    exact ⟨w,hz,rfl⟩
  have ha : A ⊆ V := by
    intro z hz
    obtain ⟨a,hv',he⟩ := hr' hz
    exact (Subtype.ext he : a = z) ▸ hv'
  have hsc : IsSimplyConnected A := by
    rw [← IsEmbedding.subtypeVal.isSimplyConnected_image,hB]
    have : ContractibleSpace B := (convex_ball _ _).contractibleSpace ⟨_,mem_ball_self hr⟩
    exact inferInstanceAs (SimplyConnectedSpace B)
  refine ⟨f '' A,hf.isOpenMap _ (isOpen_ball.preimage continuous_subtype_val),
    ⟨y,mem_ball_self hr,rfl⟩,image_subset_iff.mpr (ha.trans hs),?_⟩
  exact hf.isEmbedding.isSimplyConnected_image.mpr hsc

lemma smooth_open (hY : SmoothProj k d Y) (x : Y) :
    ∃ U : Set (HChartSpace d), IsOpen U ∧ ∃ f : U → Y, IsOpenEmbedding f ∧ x ∈ range f := by
  obtain ⟨U,V,g,h,⟨hu,hg,ht⟩,hv,hx,him,hc,he,_⟩ := hY.2.2 x x.property
  let W : Set Y := Subtype.val ⁻¹' V
  let f := fun u => projPt (g u)
  have hf (u) (h : u ∈ U) : f u ∈ Y ∩ V := him ▸ mem_image_of_mem f h
  have hh (w : W) : h w.val.val ∈ U ∧ f (h w.val.val) = w.val.val := by
    have h' : w.val.val ∈ f '' U := him.symm ▸ (show w.val.val ∈ Y ∩ V from ⟨w.val.property,w.property⟩)
    obtain ⟨u,hu',e⟩ := h'
    rw [← e,show h (f u) = _ from he u hu']
    exact ⟨hu',rfl⟩
  have cp : ContinuousOn f U := by
    intro u hU
    have cg := (hg u hU).continuousWithinAt
    apply continuousWithinAt_pi.mpr
    intro ij
    exact (((continuous_apply ij.1).continuousAt.comp_continuousWithinAt cg).mul
      ((continuous_apply ij.2).continuousAt.comp_continuousWithinAt cg).star).div
      ((continuous_finsetSum _ (fun i _ =>
        (continuous_apply i).mul (continuous_apply i).star)).continuousAt.comp_continuousWithinAt cg)
        (R03Orbit.normSum_ne_zero' (ht u hU).1)
  let e : U ≃ₜ W :=
    { toFun u := ⟨⟨f u,(hf u u.property).1⟩,(hf u u.property).2⟩
      invFun w := ⟨h w.val.val,(hh w).1⟩
      left_inv u := Subtype.ext (he u u.property)
      right_inv w := Subtype.ext (Subtype.ext (hh w).2)
      continuous_toFun := (cp.domRestrict.subtype_mk _).subtype_mk _
      continuous_invFun := (hc.comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) (fun w => ⟨w.val.property,w.property⟩)).subtype_mk _ }
  have hw : IsOpen W := hv.preimage continuous_subtype_val
  refine ⟨U,hu,_,hw.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding,?_⟩
  exact ⟨e.symm ⟨x,hx⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩

end CoverPath
end

noncomputable section
namespace CoverPath
open OMA.S_wp_hodge_conjecture Set Topology
open scoped Classical

theorem finite_universal {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [ConnectedSpace X] (ha : Atlas X) (hf : ∀ b, Finite (FundamentalGroup X b)) :
    ∃ D : Type, ∃ (_ : TopologicalSpace D) (q : D → X) (δ : ℕ),
      CompactSpace D ∧ T2Space D ∧ Nonempty D ∧ SimplyConnectedSpace D ∧
      IsCoveringMap q ∧ Nonempty (∀ y, {z // q z = y} ≃ Fin δ) ∧ 0 < δ := by
  have : PathConnectedSpace X := ha.path
  obtain ⟨b⟩ := ‹PathConnectedSpace X›.nonempty
  obtain ⟨d,hd,⟨e⟩⟩ := enumerate (hf b)
  let q := @Point.dest X _ b
  have hq := cover ha hd e
  let v (x : X) : {u // q u = x} ≃ Fin d := (endpointEquiv b x).symm.trans (e x)
  have hfin (x : X) : Finite (q ⁻¹' {x}) := Finite.of_equiv _ (v x).symm
  exact ⟨Point b,pointTopology b,q,d,compact_cover hq hfin,hausdorff_cover hq,
    ⟨⟨b,.refl b⟩⟩,point_simple hq,hq,⟨v⟩,hd⟩

theorem smooth_universal {k d : ℕ} {Y : Set (HSpace k)} (hY : SmoothProj k d Y)
    (hf : ∀ b, Finite (FundamentalGroup (↥Y) b)) :
    ∃ D : Type, ∃ (_ : TopologicalSpace D) (q : D → ↥Y) (δ : ℕ),
      CompactSpace D ∧ T2Space D ∧ Nonempty D ∧ SimplyConnectedSpace D ∧
      IsCoveringMap q ∧ Nonempty (∀ y, {z // q z = y} ≃ Fin δ) ∧ 0 < δ := by
  have : CompactSpace (↥Y) := isCompact_iff_compactSpace.mp (R03Orbit.projective_compact hY.1)
  have : ConnectedSpace (↥Y) := isConnected_iff_connectedSpace.mp hY.2.1
  exact finite_universal (atlas_of_open (smooth_open hY)) hf

end CoverPath
end

noncomputable section
namespace Peak
open OMA.S_wp_hodge_conjecture Set Topology Filter
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] {k d : ℕ}
  {Y : Set (HSpace k)} {E : Type} [TopologicalSpace E]
  {q : E → Y} {r : OpenPartialHomeomorph (HChartSpace d) E}
  {g h : HChartSpace d → Fin (k+1) → ℂ}
  {t : HChartSpace d} {U : Set (HChartSpace d)} {u : HChartSpace d → E}

def hc (x y : ι → ℂ) : ℂ := ∑ i, star (x i) * y i

lemma hc_right (x y : ι → ℂ) (c : ℂ) : hc x (c • y) = c * hc x y := by
  simp only [hc,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma hc_diff (x : ι → ℂ) {g : HChartSpace d → ι → ℂ} (h : DifferentiableAt ℂ g t) :
    DifferentiableAt ℂ (fun z => hc x (g z)) t := by
  apply DifferentiableAt.fun_sum
  intro i _
  exact ((differentiableAt_pi.mp h) i).const_mul _

structure UnitChart (q : E → Y) (r : OpenPartialHomeomorph (HChartSpace d) E)
    (g : HChartSpace d → Fin (k+1) → ℂ) : Prop where
  zero : 0 ∈ r.source
  hol : HolLiftInto Y r.source g
  eq : ∀ t ∈ r.source, (q (r t)).val = projPt (g t)
  norm : ∀ t ∈ r.source, hc (g 0) (g t) = 1
  orth : ∀ i j : Fin d, hc (fderiv ℂ g 0 (Pi.single i 1))
    (fderiv ℂ g 0 (Pi.single j 1)) = if i=j then 1 else 0
  inj : ∀ t ∈ r.source, Function.Injective (fderiv ℂ g t)

lemma identify_scale {a x y : Fin (k+1) → ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (he : projPt x = projPt y) (hn : hc a y = 1) :
    hc a x ≠ 0 ∧ x = hc a x • y := by
  obtain ⟨c,hc',h⟩ := (R03Orbit.projPt_eq_iff hx hy).mp he
  have h' : x = c • y := funext h
  rw [h',hc_right,hn,mul_one]
  exact ⟨hc',rfl⟩

lemma UnitChart.transition (c : UnitChart q r g) (hh : HolLiftInto Y U h)
    (hu : ContinuousOn u U) (he : ∀ z ∈ U, (q (u z)).val = projPt (h z))
    (ht : t ∈ U) (ha : u t ∈ r.target) :
    DifferentiableAt ℂ (fun z => r.symm (u z)) t ∧
    ∃ a : HChartSpace d → ℂ, DifferentiableAt ℂ a t ∧ a t ≠ 0 ∧
      ∀ᶠ z in 𝓝 t, h z = a z • g (r.symm (u z)) := by
  let a := fun z => hc (g 0) (h z)
  have hdh := (hh.2.1 t ht).differentiableAt (hh.1.mem_nhds ht)
  have hda := hc_diff (g 0) hdh
  have hut := (hu t ht).continuousAt (hh.1.mem_nhds ht)
  have hnear : ∀ᶠ z in 𝓝 t, a z ≠ 0 ∧ h z = a z • g (r.symm (u z)) := by
    filter_upwards [hh.1.mem_nhds ht,hut.preimage_mem_nhds (r.open_target.mem_nhds ha)]
      with z hz hv
    have hm := r.map_target hv
    refine identify_scale (hh.2.2 z hz).1 (c.hol.2.2 _ hm).1 ?_ (c.norm _ hm)
    rw [← he z hz,← c.eq _ hm,r.right_inv hv]
  have hne := hnear.self_of_nhds.1
  refine ⟨?_,a,hda,hne,hnear.mono (fun _ h => h.2)⟩
  have hm := r.map_target ha
  have hd := (c.hol.2.1 _ hm).differentiableAt (r.open_source.mem_nhds hm)
  let T := fderiv ℂ g (r.symm (u t))
  obtain ⟨P,hP⟩ := T.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (c.inj _ hm))
  have hleft : Function.LeftInverse P.toContinuousLinearMap T :=
    fun x => DFunLike.congr_fun hP x
  have hd' : DifferentiableAt ℂ (fun z => (a z)⁻¹ • h z) t := (hda.inv hne).smul hdh
  have hcomp : g ∘ (fun z => r.symm (u z)) =ᶠ[𝓝 t] fun z => (a z)⁻¹ • h z := by
    filter_upwards [hnear] with z hz
    rw [Function.comp_apply,hz.2,inv_smul_smul₀ hz.1]
  exact (HasFDerivAt.of_comp_of_leftInverse ((r.continuousAt_symm ha).comp hut)
    hd.hasFDerivAt hd'.hasFDerivAt hcomp hleft).differentiableAt

end Peak
end

noncomputable section
namespace Peak
open OMA.S_wp_hodge_conjecture Set Topology Filter WithLp Module
open scoped Classical BigOperators InnerProductSpace

variable {ι : Type} [Fintype ι] {k d : ℕ}

lemma hc_euclidean (x y : ι → ℂ) :
    hc x y = inner ℂ (toLp 2 x) (toLp 2 y) := by
  rw [EuclideanSpace.inner_toLp_toLp]
  unfold dotProduct hc
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma normalized_ray {x : ι → ℂ} (hx : x ≠ 0) :
    ∃ v : ι → ℂ, hc v x ≠ 0 ∧ (hc v x)⁻¹ • x = v := by
  let c := (‖toLp 2 x‖ : ℂ)⁻¹
  have hp : ‖toLp 2 x‖ ≠ 0 := norm_ne_zero_iff.mpr (mt (toLp_eq_zero 2).mp hx)
  have hq : (‖toLp 2 x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  have hu : hc (c • x) (c • x) = 1 := by
    rw [hc_euclidean,inner_self_eq_norm_sq_to_K,toLp_smul,norm_smul]
    simp [c,Complex.norm_real,inv_mul_cancel₀ hp]
  rw [hc_right] at hu
  exact ⟨_,right_ne_zero_of_mul_eq_one hu,by rw [← inv_eq_of_mul_eq_one_right hu,inv_inv]⟩

lemma frame_change {T : HChartSpace d →L[ℂ] (ι → ℂ)} (ht : Function.Injective T) :
    ∃ B : HChartSpace d ≃L[ℂ] HChartSpace d, ∀ i j : Fin d,
      hc (T (B (Pi.single i 1))) (T (B (Pi.single j 1))) = if i=j then 1 else 0 := by
  let A := ((WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.toLinearMap.comp T.toLinearMap)
  have hi : Function.Injective A := (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.injective.comp ht
  let e := LinearEquiv.ofInjective A hi
  have dim : finrank ℂ (LinearMap.range A) = d := by rw [← e.finrank_eq]; simp [HChartSpace]
  let u := (stdOrthonormalBasis ℂ (LinearMap.range A)).reindex (finCongr dim)
  let P := (Pi.basisFun ℂ (Fin d)).equiv u.toBasis (Equiv.refl _)
  let B := (P.trans e.symm).toContinuousLinearEquiv
  have hB (i : Fin d) : e (B (Pi.single i 1)) = u i := by
    change e (e.symm (P (Pi.single i 1))) = _
    rw [e.apply_symm_apply,← Pi.basisFun_apply]
    exact Basis.equiv_apply _ _ _ _
  refine ⟨B,fun i j => ?_⟩
  rw [hc_euclidean]
  change inner ℂ (e (B (Pi.single i 1))) (e (B (Pi.single j 1))) = _
  rw [hB,hB,u.inner_eq_ite]

end Peak
end

noncomputable section
namespace Peak
open OMA.S_wp_hodge_conjecture Set Topology Filter
open scoped Classical BigOperators

variable {k d : ℕ} {Y : Set (HSpace k)} {E : Type} [TopologicalSpace E]
  {q : E → Y} {r : OpenPartialHomeomorph (HChartSpace d) E}
  {g : HChartSpace d → Fin (k+1) → ℂ}

lemma proj_real_diff {x : Fin (k+1) → ℂ} (hx : x ≠ 0) : DifferentiableAt ℝ projPt x := by
  have hi (i : Fin (k+1)) : DifferentiableAt ℝ (fun z : Fin (k+1) → ℂ => z i) x := by fun_prop
  have hs (i : Fin (k+1)) : DifferentiableAt ℝ (fun z : Fin (k+1) → ℂ => star (z i)) x :=
    Complex.conjCLE.differentiableAt.comp x (hi i)
  apply differentiableAt_pi.mpr
  intro ij
  have h : DifferentiableAt ℝ (fun z : Fin (k+1) → ℂ => ∑ i, z i * star (z i)) x :=
    DifferentiableAt.fun_sum fun i _ => (hi i).fun_mul (hs i)
  simp only [projPt,div_eq_mul_inv]
  exact ((hi ij.1).fun_mul (hs ij.2)).fun_mul (h.inv (R03Orbit.normSum_ne_zero' hx))

structure RawChart (q : E → Y) (r : OpenPartialHomeomorph (HChartSpace d) E)
    (g : HChartSpace d → Fin (k+1) → ℂ) : Prop where
  hol : HolLiftInto Y r.source g
  eq : ∀ t ∈ r.source, (q (r t)).val = projPt (g t)
  imm : ∀ t ∈ r.source, Function.Injective (fderiv ℝ (projPt ∘ g) t)

lemma base_chart (hY : SmoothProj k d Y) (x : ↥Y) :
    ∃ r g, RawChart (d := d) (@id (↥Y)) r g ∧ x ∈ r.target := by
  obtain ⟨U,V,g,h,hg,hv,hx,him,hc,he,hi⟩ := hY.2.2 x x.property
  let R : HChartSpace d → Y := fun u => if hu : u ∈ U then ⟨_,(hg.2.2 u hu).2⟩ else x
  have hr (u) (hu : u ∈ U) : (R u).val = projPt (g u) := by simp [R,hu]
  let W : Set Y := Subtype.val ⁻¹' V
  have hh (w : Y) (hw : w ∈ W) : h w.val ∈ U ∧ projPt (g (h w.val)) = w.val := by
    have hw' : w.val ∈ (fun u => projPt (g u)) '' U :=
      him.symm ▸ (show w.val ∈ Y ∩ V from ⟨w.property,hw⟩)
    obtain ⟨u,hu,e⟩ := hw'
    rw [← e,he u hu]
    exact ⟨hu,rfl⟩
  have cp : ContinuousOn R U := by
    rw [continuousOn_iff_continuous_domRestrict,continuous_induced_rng]
    have hp : ContinuousOn (projPt ∘ g) U := fun t ht =>
      ((proj_real_diff (hg.2.2 _ ht).1).continuousAt.comp_continuousWithinAt
        (hg.2.1 _ ht).continuousWithinAt)
    exact hp.domRestrict.congr (fun u => (hr _ u.property).symm)
  have ct : ContinuousOn (fun w : Y => h w.val) W := hc.comp
    continuous_subtype_val.continuousOn (fun w hw => ⟨w.property,hw⟩)
  let e : OpenPartialHomeomorph (HChartSpace d) Y :=
    { toFun := R
      invFun := fun w => h w.val
      source := U
      target := W
      map_source' := by
        intro u hu
        change (R u).val ∈ V
        rw [hr _ hu]
        exact (show projPt (g u) ∈ Y ∩ V from him ▸ mem_image_of_mem _ hu).2
      map_target' := fun w hw => (hh w hw).1
      left_inv' := fun u hu => by rw [hr _ hu,he _ hu]
      right_inv' := fun w hw => Subtype.ext ((hr _ (hh w hw).1).trans (hh w hw).2)
      continuousOn_toFun := cp
      continuousOn_invFun := ct
      open_source := hg.1
      open_target := hv.preimage continuous_subtype_val }
  exact ⟨e,g,⟨hg,hr,hi⟩,hx⟩

lemma raw_chart (hY : SmoothProj k d Y) (hq : IsCoveringMap q) (a : E) :
    ∃ r g, RawChart (d := d) q r g ∧ a ∈ r.target := by
  obtain ⟨s,g,hs,hx⟩ := base_chart hY (q a)
  obtain ⟨e,ha,h⟩ := hq.isLocalHomeomorph a
  have h' : ∀ t ∈ (s.trans e.symm).source, (q ((s.trans e.symm) t)).val = projPt (g t) := by
    intro t ht
    rw [h]
    change (e (e.symm (s t))).val = _
    rw [e.right_inv (show s t ∈ e.target from ht.2)]
    exact hs.eq _ ht.1
  exact ⟨s.trans e.symm,g,⟨⟨(s.trans e.symm).open_source,hs.hol.2.1.mono inter_subset_left,
    fun t ht => hs.hol.2.2 _ ht.1⟩,h',fun t ht => hs.imm _ ht.1⟩,ha,h ▸ hx⟩

end Peak
end

noncomputable section
namespace Peak
open OMA.S_wp_hodge_conjecture Set Topology Filter
open scoped Classical BigOperators

variable {k d : ℕ} {Y : Set (HSpace k)} {E : Type} [TopologicalSpace E]
  {q : E → Y} {r : OpenPartialHomeomorph (HChartSpace d) E}
  {g : HChartSpace d → Fin (k+1) → ℂ} {x : HChartSpace d}

lemma RawChart.dg (h : RawChart q r g) (hx : x ∈ r.source) :
    DifferentiableAt ℂ g x :=
  (h.hol.2.1 x hx).differentiableAt (r.open_source.mem_nhds hx)

lemma RawChart.inj (h : RawChart q r g) (hx : x ∈ r.source) :
    Function.Injective (fderiv ℂ g x) := by
  have he := ((proj_real_diff (h.hol.2.2 x hx).1).hasFDerivAt.comp x
    ((h.dg hx).hasFDerivAt.restrictScalars ℝ)).fderiv
  intro u v huv
  apply h.imm x hx
  rw [he]
  exact congrArg (fderiv ℝ projPt (g x)) huv

lemma RawChart.normalize (h : RawChart q r g) (hx : x ∈ r.source) :
    ∃ s f, RawChart (d := d) q s f ∧ x ∈ s.source ∧ s x = r x ∧
      ∀ y ∈ s.source, hc (f x) (f y) = 1 := by
  obtain ⟨v,hv,he⟩ := normalized_ray (h.hol.2.2 _ hx).1
  let U := {y | hc v (g y) ≠ 0}
  let s := r.restrOpen (interior U) isOpen_interior
  let f := fun y => (hc v (g y))⁻¹ • g y
  have hs : s.source = r.source ∩ interior U := rfl
  have hxs : x ∈ s.source := ⟨hx,mem_interior_iff_mem_nhds.mpr
    ((hc_diff v (h.dg hx)).continuousAt.eventually_ne hv)⟩
  have hne (y) (hy : y ∈ s.source) : hc v (g y) ≠ 0 := interior_subset hy.2
  have eq : EqOn (projPt ∘ g) (projPt ∘ f) s.source :=
    fun y hy => (R03Orbit.projPt_smul _ (inv_ne_zero (hne y hy))).symm
  have hg (y) (hy : y ∈ s.source) : DifferentiableAt ℂ g y := h.dg hy.1
  have hf (y) (hy : y ∈ s.source) : DifferentiableAt ℂ f y :=
    ((hc_diff v (hg y hy)).inv (hne y hy)).smul (hg y hy)
  have hpt (y) (hy : y ∈ s.source) : (q (s y)).val = projPt (f y) :=
    (h.eq _ hy.1).trans (eq hy)
  refine ⟨s,f,⟨⟨s.open_source,fun y hy => (hf y hy).differentiableWithinAt,?_⟩,hpt,?_⟩,
    hxs,rfl,?_⟩
  · intro y hy
    exact ⟨smul_ne_zero (inv_ne_zero (hne y hy)) (h.hol.2.2 y hy.1).1,
      (hpt y hy) ▸ (q (s y)).property⟩
  · intro y hy
    have he' : projPt ∘ g =ᶠ[𝓝 y] projPt ∘ f := eq.eventuallyEq_of_mem (s.open_source.mem_nhds hy)
    rw [← he'.fderiv_eq]
    exact h.imm y hy.1
  intro y hy
  rw [show f x = v from he,hc_right]
  exact inv_mul_cancel₀ (hne y hy)

end Peak
end

noncomputable section
namespace Peak
open OMA.S_wp_hodge_conjecture Set Topology Filter
open scoped Classical BigOperators

variable {k d : ℕ} {Y : Set (HSpace k)} {E : Type} [TopologicalSpace E]
  {q : E → Y} {r : OpenPartialHomeomorph (HChartSpace d) E}
  {g : HChartSpace d → Fin (k+1) → ℂ} {x : HChartSpace d}

lemma RawChart.center (h : RawChart q r g) (hx : x ∈ r.source)
    (hn : ∀ y ∈ r.source, hc (g x) (g y) = 1) :
    ∃ s f, UnitChart (d := d) q s f ∧ s 0 = r x := by
  obtain ⟨B,hB⟩ := frame_change (h.inj hx)
  let m := B.toHomeomorph.trans (Homeomorph.addRight x)
  have h0 : m 0 = x := (congrArg (· + x) (map_zero B)).trans (zero_add _)
  let s := m.toOpenPartialHomeomorph.trans r
  let f := g ∘ m
  have hm (y) : HasFDerivAt m (B : HChartSpace d →L[ℂ] HChartSpace d) y :=
    (B : HChartSpace d →L[ℂ] HChartSpace d).hasFDerivAt.add_const x
  have hs (y) (hy : y ∈ s.source) : m y ∈ r.source := hy.2
  have h0' : 0 ∈ s.source := ⟨mem_univ _,show m 0 ∈ r.source by rwa [h0]⟩
  have hd (y) (hy : y ∈ s.source) :
      HasFDerivAt f ((fderiv ℂ g (m y)).comp (B : HChartSpace d →L[ℂ] HChartSpace d)) y :=
    (h.dg (hs y hy)).hasFDerivAt.comp y (hm y)
  refine ⟨s,f,⟨h0',⟨s.open_source,fun y hy => (hd y hy).differentiableAt.differentiableWithinAt,
    fun y hy => h.hol.2.2 _ (hs y hy)⟩,fun y hy => h.eq _ (hs y hy),?_,?_,?_⟩,congrArg r h0⟩
  · intro y hy
    rw [show f 0 = g x from congrArg g h0]
    exact hn _ (hs y hy)
  · intro i j
    rw [(hd 0 h0').fderiv,h0]
    exact hB i j
  intro y hy
  rw [(hd y hy).fderiv]
  exact (h.inj (hs y hy)).comp B.injective

theorem unit_chart (hY : SmoothProj k d Y) (hq : IsCoveringMap q) (a : E) :
    ∃ r g, UnitChart (d := d) q r g ∧ r 0 = a := by
  obtain ⟨r,g,hr,ha⟩ := raw_chart hY hq a
  obtain ⟨s,f,hf,hs,he,hn⟩ := hr.normalize (r.map_target ha)
  obtain ⟨t,h,ht,he'⟩ := hf.center hs hn
  exact ⟨t,h,ht,he'.trans (he.trans (r.right_inv ha))⟩

end Peak
end

noncomputable section
namespace Peak
open OMA.S_wp_hodge_conjecture Set Topology Filter WithLp
open scoped Classical BigOperators InnerProductSpace

variable {k : ℕ} {z : Fin (k+1) → ℂ}

def size (z : Fin (k+1) → ℂ) : ℝ := Real.sqrt (hc z z).re

lemma size_eq (z : Fin (k+1) → ℂ) : size z = ‖toLp 2 z‖ := by
  rw [size,hc_euclidean]
  have h : (inner ℂ (toLp 2 z) (toLp 2 z)).re = ‖toLp 2 z‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (toLp 2 z)
  rw [h,Real.sqrt_sq (norm_nonneg _)]

lemma size_pos (hz : z ≠ 0) : 0 < size z := by
  rw [size_eq]
  exact norm_pos_iff.mpr (mt (toLp_eq_zero 2).mp hz)

lemma size_smul (c : ℂ) (z : Fin (k+1) → ℂ) : size (c • z) = ‖c‖ * size z := by
  rw [size_eq,size_eq,toLp_smul,norm_smul]

lemma hc_size (z : Fin (k+1) → ℂ) : hc z z = (size z : ℂ)^2 := by
  rw [hc_euclidean,size_eq,inner_self_eq_norm_sq_to_K]
  rfl

lemma hc_re (z : Fin (k+1) → ℂ) : (hc z z).re = size z ^ 2 := by
  rw [hc_euclidean,size_eq]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (toLp 2 z)

end Peak
end

noncomputable section
namespace Peak
open Set Filter MeasureTheory Complex
open scoped Topology Interval ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def av {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F) :=
  ∫ t : ℝ in (0 : ℝ)..1, f t

lemma continuous_av {F X : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace X] {f : X → ℝ → F} (h : Continuous (Function.uncurry f)) :
    Continuous (fun x => av (f x)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous h continuous_const

lemma av_mul (c : ℂ) (f : ℝ → ℂ) : av (fun t => c * f t) = c * av f :=
  intervalIntegral.integral_const_mul _ _

lemma av_add {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    av (fun t => f t + g t) = av f + av g :=
  intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

lemma av_bound {f : ℝ → ℂ} {C : ℝ} (h : ∀ t ∈ Icc (0 : ℝ) 1, ‖f t‖ ≤ C) :
    ‖av f‖ ≤ C := by
  have h' : ∀ t ∈ Ι (0 : ℝ) 1, ‖f t‖ ≤ C := by
    rw [uIoc_of_le zero_le_one]
    exact fun t ht => h t (Ioc_subset_Icc_self ht)
  simpa [av] using intervalIntegral.norm_integral_le_of_norm_le_const h'

variable [FiniteDimensional ℝ E]
variable {f : E → ℝ → ℂ} {g : E → ℝ → E →L[ℝ] ℂ}

lemma av_diff (hf : Continuous (Function.uncurry f))
    (hg : Continuous (Function.uncurry g))
    (hd : ∀ x t, HasFDerivAt (fun y => f y t) (g x t) x) (x : E) :
    HasFDerivAt (fun y => av (f y)) (av (g x)) x := by
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn hg.continuousOn
  have fc (y : E) : Continuous (f y) :=
    hf.comp (continuous_const.prodMk continuous_id)
  have gc (y : E) : Continuous (g y) :=
    hg.comp (continuous_const.prodMk continuous_id)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le'' (F := f) (F' := g)
    (bound := fun _ => C) (Metric.closedBall_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun y => (fc y).aestronglyMeasurable)
    ((fc x).intervalIntegrable _ _) (gc x).aestronglyMeasurable ?_
    intervalIntegrable_const (Eventually.of_forall fun t y _ => hd y t)
  rw [uIoc_of_le zero_le_one]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht y hy
  exact hC (y,t) ⟨hy,Ioc_subset_Icc_self ht⟩

lemma av_smooth (h : ContDiff ℝ 1 (Function.uncurry f)) :
    ContDiff ℝ 1 (fun y => av (f y)) ∧
    ∀ x v, fderiv ℝ (fun y => av (f y)) x v = av (fun t => fderiv ℝ (fun y => f y t) x v) := by
  let ι := ContinuousLinearMap.inl ℝ E ℝ
  let G (x : E) (t : ℝ) := (fderiv ℝ (Function.uncurry f) (x,t)).comp ι
  have hc : Continuous (Function.uncurry G) := by
    exact (h.continuous_fderiv one_ne_zero).clm_comp continuous_const
  have hd (x : E) (t : ℝ) : HasFDerivAt (fun y => f y t) (G x t) x := by
    have H : HasFDerivAt (fun y : E => (y,t)) ι x := by
      simpa [ι,ContinuousLinearMap.inl] using (hasFDerivAt_id (𝕜 := ℝ) x).prodMk
        (hasFDerivAt_const (𝕜 := ℝ) t x)
    exact ((h.differentiable one_ne_zero (x,t)).hasFDerivAt).comp x H
  have ha := av_diff h.continuous hc hd
  constructor
  · rw [contDiff_one_iff_fderiv]
    exact ⟨fun x => (ha x).differentiableAt,
      (funext fun x => (ha x).fderiv).symm ▸ continuous_av hc⟩
  intro x v
  rw [(ha x).fderiv]
  simp only [(hd _ _).fderiv, av, intervalIntegral.integral_of_le zero_le_one]
  have gc : Continuous (G x) := hc.comp (continuous_const.prodMk continuous_id)
  exact ContinuousLinearMap.integral_apply (gc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) v

end Peak

end

noncomputable section
namespace Peak
open Set Filter MeasureTheory Complex
open scoped Topology Interval ComplexConjugate

def u (θ : ℝ) : ℂ := circleMap 0 1 (2 * Real.pi * θ)

lemma u_norm (θ : ℝ) : ‖u θ‖ = 1 := by simp only [u,circleMap_zero,ofReal_one,one_mul,norm_exp_ofReal_mul_I]

lemma u_diff (θ : ℝ) : HasDerivAt u ((2 * Real.pi) • (I * u θ)) θ := by
  have h := (hasDerivAt_circleMap 0 1 (2 * Real.pi * θ)).scomp θ
    ((hasDerivAt_id' θ).const_mul (2 * Real.pi))
  simpa only [u,Function.comp_def,mul_one, mul_comm I] using! h

lemma u_smooth : ContDiff ℝ 1 u := (contDiff_circleMap 0 1).comp (by fun_prop :
  ContDiff ℝ 1 (fun θ : ℝ => 2 * Real.pi * θ))

lemma u_period : u 1 = u 0 := by simp [u,circleMap_zero,exp_two_pi_mul_I]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
def cr (f : E → ℂ) (x v : E) := fderiv ℝ f x v + I * fderiv ℝ f x (I • v)

lemma cr_cont {f : E → ℂ} (h : ContDiff ℝ 1 f) (v : E) :
    Continuous (fun x => cr f x v) := by
  have hc := h.continuous_fderiv one_ne_zero
  unfold cr
  fun_prop

lemma cr_scale [IsScalarTower ℝ ℂ E] (L : E →L[ℝ] ℂ) (z : ℂ) (v : E) :
    L (z • v) + I * L (I • (z • v)) = conj z * (L v + I * L (I • v)) := by
  have he : z • v = z.re • v + z.im • (I • v) := by
    have eq (r : ℝ) (x : E) : r • x = (r : ℂ) • x := by
      exact (IsScalarTower.algebraMap_smul ℂ r x).symm
    rw [eq z.re,eq z.im, smul_smul, ← add_smul, re_add_im]
  have hi : I • (I • v) = -v := by rw [smul_smul,I_mul_I,neg_one_smul]
  rw [he,smul_add,smul_comm I z.re,smul_comm I z.im,hi,map_add,map_add]
  simp only [map_smul,map_neg,Complex.real_smul]
  rw [show conj z = (z.re : ℂ) - z.im * I by apply Complex.ext <;> simp]
  linear_combination ((z.im : ℂ) * L (I • v)) * Complex.I_sq

lemma cr_av [FiniteDimensional ℝ E] {f : E → ℝ → ℂ}
    (h : ContDiff ℝ 1 (Function.uncurry f)) (x v : E) :
    cr (fun y => av (f y)) x v = av (fun t => cr (fun y => f y t) x v) := by
  have hc (b : E) : Continuous (fun t => fderiv ℝ (fun y => f y t) x b) := by
    have he (t : ℝ) : fderiv ℝ (fun y => f y t) x b =
        fderiv ℝ (Function.uncurry f) (x,t) (b,0) := by
      have H := ((h.differentiable one_ne_zero (x,t)).hasFDerivAt).comp x
        ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) t x))
      exact DFunLike.congr_fun H.fderiv b
    simp_rw [he]
    have h' := h.continuous_fderiv one_ne_zero
    fun_prop
  unfold cr
  rw [(av_smooth h).2,(av_smooth h).2,av_add (hc v) (g := fun t => I * fderiv ℝ (fun y => f y t) x (I • v)) (continuous_const.mul (hc (I • v))),av_mul]

lemma av_ftc {f g : ℝ → ℂ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hc : Continuous g) : av g = f 1 - f 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)

def rays (h : ℂ → ℂ) (t θ : ℝ) := h ((t : ℂ) * u θ)

lemma ray_d {h : ℂ → ℂ} (hh : ContDiff ℝ 1 h) (t θ : ℝ) :
    HasDerivAt (fun x => rays h x θ)
      (fderiv ℝ h (↑t * u θ) (u θ)) t := by
  have e : HasDerivAt (fun x : ℝ => (x : ℂ) * u θ) (u θ) t := by
    simpa only [ofReal_one,one_mul] using (hasDerivAt_id' t).ofReal_comp.mul_const (u θ)
  exact ((hh.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t e

lemma ray_turn {h : ℂ → ℂ} (hh : ContDiff ℝ 1 h) (t : ℝ) :
    (t : ℂ) * av (fun θ => fderiv ℝ h (↑t * u θ) (I * u θ)) = 0 := by
  let g := fun θ => fderiv ℝ h (↑t * u θ) (I * u θ)
  have hd (θ : ℝ) : HasDerivAt (rays h t)
      ((2 * (Real.pi : ℂ)) * ((t : ℂ) * g θ)) θ := by
    have H := ((hh.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt θ
      ((u_diff θ).const_mul (t : ℂ))
    rw [mul_smul_comm, map_smul, ← Complex.real_smul (x := t) (z := I * u θ),map_smul,Complex.real_smul,
      Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat] at H
    exact H
  have hc : Continuous g := by
    have hh' := hh.continuous_fderiv one_ne_zero
    have hu := u_smooth.continuous
    unfold g
    fun_prop
  have H := av_ftc hd (continuous_const.mul (continuous_const.mul hc))
  rw [av_mul,av_mul, rays,rays,u_period,sub_self] at H
  exact (mul_eq_zero.mp H).resolve_left (by exact_mod_cast Real.two_pi_pos.ne')

lemma radial {h : ℂ → ℂ} (hh : ContDiff ℝ 1 h) :
    av (fun t => av (fun θ => conj (u θ) * cr h (↑(t : ℝ) * u θ) 1)) =
    av (fun θ => h (u θ)) - h 0 := by
  have hu := u_smooth.continuous
  have hs : ContDiff ℝ 1 (Function.uncurry (rays h)) := by
    have hu' := u_smooth
    unfold Function.uncurry rays
    exact hh.comp (((ofRealCLM.contDiff).comp contDiff_fst).mul (hu'.comp contDiff_snd))
  let G := fun (t θ : ℝ) => conj (u θ) * cr h (↑t * u θ) 1
  have hc : Continuous (fun t => av (G t)) := by
    apply continuous_av
    exact (continuous_star.comp (hu.comp continuous_snd)).mul
      ((cr_cont hh 1).comp ((continuous_ofReal.comp continuous_fst).mul (hu.comp continuous_snd)))
  have hd (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun x => av (rays h x)) (av (G t)) t := by
    have ha := av_smooth hs
    have H := (ha.1.differentiable one_ne_zero t).hasFDerivAt.hasDerivAt
    rw [ha.2] at H
    have e (θ : ℝ) : G t θ = fderiv ℝ (fun y => rays h y θ) t 1 +
        I * fderiv ℝ h (↑t * u θ) (I * u θ) := by
      have he := cr_scale (fderiv ℝ h (↑t * u θ)) (u θ) 1
      simp only [smul_eq_mul,mul_one] at he
      change G t θ = deriv (fun y => rays h y θ) t + _
      rw [(ray_d hh t θ).deriv]
      unfold G cr
      simpa only [smul_eq_mul,mul_one] using he.symm
    have h' := hh.continuous_fderiv one_ne_zero
    have hc' : Continuous (fun θ => fderiv ℝ (fun y => rays h y θ) t 1) := by
      change Continuous (fun θ => deriv (fun y => rays h y θ) t)
      simp_rw [(ray_d hh t _).deriv]
      fun_prop
    have eq : av (fun θ => fderiv ℝ h (↑t * u θ) (I * u θ)) = 0 :=
      (mul_eq_zero.mp (ray_turn hh t)).resolve_left (ofReal_ne_zero.mpr ht.1.ne')
    rw [funext e, av_add hc' (g := fun θ => I * fderiv ℝ h (↑t * u θ) (I * u θ))
      (by fun_prop),av_mul,eq,mul_zero,add_zero]
    exact H
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (continuous_av hs.continuous).continuousOn hd (hc.intervalIntegrable _ _)
  simpa [rays,av,G] using H
end Peak

end

noncomputable section
namespace Peak
open Set Filter MeasureTheory Complex
open scoped Topology Interval ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
variable {f g : E → ℂ} {x : E}

lemma cr_mul (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    cr (fun y => f y * g y) x v = f x * cr g x v + g x * cr f x v := by
  unfold cr
  erw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

lemma cr_mul_left (hg : DifferentiableAt ℝ g x) (c : ℂ) (v : E) :
    cr (fun y => c * g y) x v = c * cr g x v := by
  unfold cr
  rw [(hg.hasFDerivAt.const_mul c).fderiv]
  simp only [smul_apply,smul_eq_mul]
  ring

lemma cr_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    cr (fun y => f y + g y) x v = cr f x v + cr g x v := by
  unfold cr
  erw [(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  simp only [add_apply]
  ring

def K (a b z : ℂ) := cexp (-(b + a * conj z) * z)

lemma K_smooth (a b : ℂ) : ContDiff ℝ 1 (K a b) := by
  have hc : ContDiff ℝ 1 (fun z : ℂ => conj z) := conjCLE.contDiff
  unfold K
  fun_prop

lemma K_cr (a b z : ℂ) : cr (K a b) z 1 = -2 * a * z * K a b z := by
  have H := ((((hasFDerivAt_const (𝕜 := ℝ) b z).add
    (conjCLE.toContinuousLinearMap.hasFDerivAt.const_mul a)).neg.mul
      (hasFDerivAt_id z)).cexp)
  unfold cr
  rw [show fderiv ℝ (K a b) z = _ from H.fderiv]
  simp only [smul_apply,add_apply,
    neg_apply,zero_apply,ContinuousLinearMap.id_apply,Pi.mul_apply,Pi.neg_apply,Pi.add_apply,
    smul_eq_mul, mul_one,ContinuousLinearEquiv.coe_coe,conjCLE_apply, map_one,conj_I,id_eq,K]
  ring_nf
  simp only [I_sq]
  ring

def J (h : ℂ → ℂ) := av (fun t => av (fun θ => ↑t * h (↑t * u θ)))
def B (h : ℂ → ℂ) := av (fun θ => h (u θ))

def A (a b : ℂ) (h : ℂ → ℂ) :=
  B (fun z => K a b z * h z) + 2 * a * J (fun z => K a b z * h z)

lemma J_mul (c : ℂ) (h : ℂ → ℂ) : J (fun z => c * h z) = c * J h := by
  unfold J
  simp_rw [mul_left_comm _ c,av_mul c]


lemma av2_add {f g : ℝ → ℝ → ℂ}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g)) :
    av (fun t => av (fun θ => f t θ + g t θ)) =
      av (fun t => av (f t)) + av (fun t => av (g t)) := by
  rw [← av_add (continuous_av hf) (continuous_av hg)]
  apply congrArg av
  funext t
  exact av_add (hf.comp (continuous_const.prodMk continuous_id))
    (hg.comp (continuous_const.prodMk continuous_id))

lemma J_add {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    J (fun z => f z + g z) = J f + J g := by
  have hu := u_smooth.continuous
  unfold J
  simp_rw [mul_add]
  apply av2_add <;> unfold Function.uncurry <;> fun_prop

lemma weight_id (a b : ℂ) {h : ℂ → ℂ} (hs : ContDiff ℝ 1 h) :
    A a b h - h 0 = av (fun t => av (fun θ =>
      conj (u θ) * (K a b (↑t * u θ) * cr h (↑t * u θ) 1))) := by
  have hk := K_smooth a b
  have he (t θ : ℝ) : conj (u θ) * cr (fun z => K a b z * h z) (↑t * u θ) 1 =
      conj (u θ) * (K a b (↑t * u θ) * cr h (↑t * u θ) 1) +
        ↑t * ((-2 * a) * (K a b (↑t * u θ) * h (↑t * u θ))) := by
    rw [cr_mul (hk.differentiable one_ne_zero _) (hs.differentiable one_ne_zero _),K_cr]
    have hu : conj (u θ) * u θ = 1 := by rw [conj_mul',u_norm]; norm_num
    linear_combination (-2 * a * ↑t * K a b (↑t * u θ) * h (↑t * u θ)) * hu
  have H := radial (hk.mul hs)
  change av (fun t => av (fun θ => conj (u θ) * cr (fun z => K a b z * h z) (↑t * u θ) 1)) =
    B (fun z => K a b z * h z) - K a b 0 * h 0 at H
  have hu := u_smooth.continuous
  have hc := cr_cont hs 1
  have hK := hk.continuous
  have hh := hs.continuous
  simp_rw [he] at H
  rw [av2_add (by unfold Function.uncurry; fun_prop) (by unfold Function.uncurry; fun_prop),
    show K a b 0 = 1 by simp [K],one_mul] at H
  change _ + J (fun z => (-2 * a) * (K a b z * h z)) = _ at H
  rw [J_mul] at H
  unfold A
  linear_combination -H

lemma weight_moment (a b : ℂ) {h : ℂ → ℂ} (hs : ContDiff ℝ 1 h) :
    A a b (fun z => z * h z) = J (fun z => K a b z * cr h z 1) := by
  have H := weight_id a b (h := fun z => z * h z) (by fun_prop)
  rw [zero_mul,sub_zero] at H
  rw [H]
  unfold J
  apply congrArg av
  funext t
  apply congrArg av
  funext θ
  have hid (z : ℂ) : cr (fun y => y) z 1 = 0 := by
    unfold cr
    simp [I_mul_I]
  rw [cr_mul (f := fun y : ℂ => y) differentiableAt_id (hs.differentiable one_ne_zero _),hid]
  have hu : conj (u θ) * u θ = 1 := by rw [conj_mul',u_norm]; norm_num
  linear_combination (↑t * K a b (↑t * u θ) * cr h (↑t * u θ) 1) * hu

lemma A_add (a b : ℂ) {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    A a b (fun z => f z + g z) = A a b f + A a b g := by
  have hk := (K_smooth a b).continuous
  have hu := u_smooth.continuous
  unfold A B
  simp_rw [mul_add]
  rw [J_add (by fun_prop) (by fun_prop),av_add (by fun_prop) (by fun_prop)]
  ring

lemma A_mul (a b c : ℂ) (f : ℂ → ℂ) : A a b (fun z => c * f z) = c * A a b f := by
  unfold A B
  simp_rw [mul_left_comm (K a b _) c, av_mul, J_mul]
  ring
end Peak

end

noncomputable section
namespace Peak
open Set Filter MeasureTheory Complex
open scoped Topology Interval ComplexConjugate
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]


def shift (f : E → ℂ) (x v : E) (z : ℂ) := f (x + z • v)

lemma shift_smooth [IsScalarTower ℝ ℂ E] {f : E → ℂ} (hf : ContDiff ℝ 1 f) (x v : E) :
    ContDiff ℝ 1 (shift f x v) := by
  unfold shift
  fun_prop

lemma shift_cr [IsScalarTower ℝ ℂ E] {f : E → ℂ} (hf : ContDiff ℝ 1 f) (x v : E) (z : ℂ) :
    cr (shift f x v) z 1 = cr f (x + z • v) v := by
  have hd := (hasFDerivAt_id (𝕜 := ℝ) z).smul_const v
  have H := ((hf.differentiable one_ne_zero _).hasFDerivAt).comp z (hd.const_add x)
  unfold cr
  rw [show fderiv ℝ (shift f x v) z = _ from H.fderiv]
  simp [ContinuousLinearMap.smulRight_apply]

lemma shift_cr' {f : E → ℂ} (hf : ContDiff ℝ 1 f) (x v y : E) (z : ℂ) :
    cr (fun w => shift f w v z) x y = cr f (x + z • v) y := by
  have hd := (hasFDerivAt_id (𝕜 := ℝ) x).add_const (z • v)
  have H := ((hf.differentiable one_ne_zero _).hasFDerivAt).comp x hd
  unfold cr
  rw [show fderiv ℝ (fun w => shift f w v z) x = _ from H.fderiv]
  rfl

lemma K_x (a z : ℂ) {b : E → ℂ} (hb : ContDiff ℝ 1 b) (x y : E) :
    cr (fun t => K a (b t) z) x y = K a (b x) z * (-cr b x y * z) := by
  have H := ((((hb.differentiable one_ne_zero x).hasFDerivAt.add_const
    (a * conj z)).neg.mul_const z).cexp)
  unfold cr K
  erw [H.fderiv]
  simp only [smul_apply,smul_eq_mul,neg_apply,Pi.neg_apply]
  ring

variable [FiniteDimensional ℝ E]
lemma int_B {F : E → ℂ → ℂ} (h : ContDiff ℝ 1 (Function.uncurry F)) :
    ContDiff ℝ 1 (fun x => B (F x)) ∧ ∀ x y,
    cr (fun w => B (F w)) x y = B (fun z => cr (fun w => F w z) x y) := by
  have hs : ContDiff ℝ 1 (Function.uncurry (fun x θ => F x (u θ))) :=
    h.comp (contDiff_fst.prodMk (u_smooth.comp contDiff_snd))
  exact ⟨(av_smooth hs).1,cr_av hs⟩

lemma int_J {F : E → ℂ → ℂ} (h : ContDiff ℝ 1 (Function.uncurry F)) :
    ContDiff ℝ 1 (fun x => J (F x)) ∧ ∀ x y,
    cr (fun w => J (F w)) x y = J (fun z => cr (fun w => F w z) x y) := by
  let G (p : E × ℝ) (θ : ℝ) := ↑p.2 * F p.1 (↑p.2 * u θ)
  have hg : ContDiff ℝ 1 (Function.uncurry G) := by
    have hr : ContDiff ℝ 1 (fun p : (E × ℝ) × ℝ => (p.1.2 : ℂ)) :=
      ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_fst)
    exact hr.mul (h.comp ((contDiff_fst.comp contDiff_fst).prodMk
      (hr.mul (u_smooth.comp contDiff_snd))))
  have ho : ContDiff ℝ 1 (Function.uncurry (fun x t => av (G (x,t)))) := (av_smooth hg).1
  refine ⟨(av_smooth ho).1,fun x y => ?_⟩
  unfold J
  rw [cr_av ho]
  apply congrArg av
  funext t
  have hs : ContDiff ℝ 1 (Function.uncurry (fun x θ => G (x,t) θ)) :=
    hg.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
  rw [cr_av hs]
  apply congrArg av
  funext θ
  exact cr_mul_left (g := fun w => F w (↑t * u θ)) ((h.comp (contDiff_id.prodMk (contDiff_const (c := (t : ℂ) * u θ)))).differentiable
    one_ne_zero x) (t : ℂ) y

variable [IsScalarTower ℝ ℂ E] {b f : E → ℂ}

def step (a : ℂ) (b : E → ℂ) (v : E) (f : E → ℂ) (x : E) :=
  A a (b x) (shift f x v)

omit [FiniteDimensional ℝ E] in
lemma step_data (a : ℂ) (hb : ContDiff ℝ 1 b) (v : E) (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (fun p : E × ℂ => K a (b p.1) p.2 * shift f p.1 v p.2) := by
  have hc : ContDiff ℝ 1 (fun z : ℂ => conj z) := conjCLE.contDiff
  unfold shift K
  fun_prop

lemma step_smooth (a : ℂ) (hb : ContDiff ℝ 1 b) (v : E) (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (step a b v f) := by
  let F := fun x z => K a (b x) z * shift f x v z
  have hd : ContDiff ℝ 1 (Function.uncurry F) := step_data a hb v hf
  exact (int_B hd).1.add (contDiff_const.mul (int_J hd).1)

def cv (f : E → ℂ) (x v y : E) (z : ℂ) := cr f (x + z • v) y

lemma step_cr1 (a : ℂ) (hb : ContDiff ℝ 1 b) (v : E) (hf : ContDiff ℝ 1 f) (x y : E) :
    cr (step a b v f) x y =
      A a (b x) (fun z => cv f x v y z + (-cr b x y) * (z * shift f x v z)) := by
  let F := fun x z => K a (b x) z * shift f x v z
  have hd : ContDiff ℝ 1 (Function.uncurry F) := step_data a hb v hf
  have he (z : ℂ) : cr (fun w => F w z) x y =
      K a (b x) z * (cv f x v y z + (-cr b x y) * (z * shift f x v z)) := by
    have hK : ContDiff ℝ 1 (fun w => K a (b w) z) := by
      unfold K
      fun_prop
    have hs : ContDiff ℝ 1 (fun w => shift f w v z) := by
      unfold shift
      fun_prop
    unfold F cv
    rw [cr_mul (hK.differentiable one_ne_zero _) (hs.differentiable one_ne_zero _),
      K_x a z hb,shift_cr' hf]
    ring
  change cr (fun w => B (F w) + 2 * a * J (F w)) x y = _
  have hB := (int_B hd).1.differentiable one_ne_zero x
  have hJ := (int_J hd).1.differentiable one_ne_zero x
  rw [cr_add hB (g := fun w => 2 * a * J (F w)) (hJ.const_mul _),
    cr_mul_left hJ, (int_B hd).2, (int_J hd).2]
  simp_rw [he]
  rfl

def M (a : ℂ) (b f : E → ℂ) (x v y : E) :=
  J (fun z => K a (b x) z * cv f x v y z)

def bd (a : ℂ) (b f : E → ℂ) (x v y : E) :=
  B (fun z => K a (b x) z * cv f x v y z)

lemma step_cr (a : ℂ) (hb : ContDiff ℝ 1 b) (v : E) (hf : ContDiff ℝ 1 f) (x y : E) :
    cr (step a b v f) x y = bd a b f x v y +
      2 * a * M a b f x v y - cr b x y * M a b f x v v := by
  have hc : Continuous (cv f x v y) := (cr_cont hf y).comp
    (continuous_const.add (continuous_id.smul continuous_const))
  have hs := shift_smooth hf x v
  have hh := hs.continuous
  rw [step_cr1 a hb v hf, A_add _ _ hc (by fun_prop), A_mul, weight_moment _ _ hs]
  simp_rw [shift_cr hf]
  unfold A M bd cv
  ring

omit [FiniteDimensional ℝ E] in
lemma step_err (a : ℂ) (b : E → ℂ) (v : E) (hf : ContDiff ℝ 1 f) (x : E) :
    step a b v f x - f x = av (fun t => av (fun θ =>
      conj (u θ) * (K a (b x) (↑t * u θ) * cv f x v v (↑t * u θ)))) := by
  have H := weight_id a (b x) (shift_smooth hf x v)
  simp_rw [shift_cr hf,show shift f x v 0 = f x by simp [shift] ] at H
  exact H
end Peak

end

noncomputable section
namespace Peak
open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology Classical
variable {k d : ℕ} {Y : Set (HSpace k)} {E : Type} [TopologicalSpace E] {q : E → Y}

abbrev Fn (k : ℕ) (E : Type) := E → (Fin (k+1) → ℂ) → ℂ

def Homogeneous (q : E → Y) (m : ℕ) (s : Fn k E) :=
  ∀ a z, z ≠ 0 → projPt z = (q a).val →
    ∀ c : ℂ, c ≠ 0 → s a (c • z) = c ^ m * s a z

def Close (q : E → Y) (m : ℕ) (s s' : Fn k E) (D : ℝ) :=
  ∀ a z, z ≠ 0 → projPt z = (q a).val → ‖s' a z - s a z‖ ≤ D * size z ^ m

structure Patch (d : ℕ) (q : E → Y) where
  r : OpenPartialHomeomorph (HChartSpace d) E
  g : HChartSpace d → Fin (k+1) → ℂ
  chart : UnitChart q r g
  ρ : ℝ
  pos : 0 < ρ
  ins : closedBall 0 (2*ρ) ⊆ r.source

def Patch.rep (P : Patch d q) (s : Fn k E) := fun x => s (P.r x) (P.g x)

def Patch.covers (P : Patch d q) (a : E) :=
  a ∈ P.r.target ∧ ‖P.r.symm a‖ < P.ρ / 4

def Control (g : HChartSpace d → Fin (k+1) → ℂ) (R : ℝ) (m : ℕ)
    (f : HChartSpace d → ℂ) (D : ℝ) :=
  ∀ x, ‖x‖ ≤ R → ∀ j : Fin d, ‖cr f x (Pi.single j 1)‖ ≤ D * size (g x) ^ m

variable {ι : Type}

def Good (P : ι → Patch d q) (m : ℕ) (s : Fn k E) (D : ℝ) :=
  Homogeneous q m s ∧ ∀ i,
    ContDiffOn ℝ 1 ((P i).rep s) (P i).r.source ∧
      Control (P i).g (P i).ρ m ((P i).rep s) D

def LocalGain (P : Patch d q) (m : ℕ) (η : ℝ) :=
  ∀ (f : HChartSpace d → ℂ) (D : ℝ), 0 ≤ D →
    ContDiffOn ℝ 1 f P.r.source → Control P.g P.ρ m f D →
    ∃ h : HChartSpace d → ℂ, ContDiff ℝ 1 h ∧ Control P.g (P.ρ/2) m h (η*D) ∧
      ∀ x, ‖x‖ ≤ P.ρ/2 → ‖h x - f x‖ ≤ η * D * size (P.g x) ^ m

def Improve (P : ι → Patch d q) (m : ℕ) (η : ℝ) :=
  ∀ (s : Fn k E) (D : ℝ), 0 ≤ D → Good P m s D →
    ∃ s', Good P m s' (D/2) ∧ Close q m s s' (η*D)

end Peak
end

noncomputable section
namespace Peak
open Filter Set Complex MeasureTheory
open scoped Interval Topology

variable {Ω : Set ℂ} {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}

lemma edge_limit (hc : ∀ n, ContinuousOn (f n) Ω)
    (hu : TendstoUniformlyOn f g atTop Ω) {a b : ℝ} {u : ℝ → ℂ}
    (hv : Continuous u) (ht : MapsTo u [[a,b]] Ω) :
    Tendsto (fun n => ∫ t in a..b, f n (u t)) atTop (𝓝 (∫ t in a..b, g (u t))) := by
  have hg := hu.continuousOn (Eventually.of_forall hc).frequently
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h : 0 < |b - a| + 1 := by positivity
  let δ := ε / (|b - a| + 1)
  have hd : 0 < δ := div_pos hε h
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu δ hd] with n hn
  rw [dist_comm, dist_eq_norm, ← intervalIntegral.integral_sub (f := fun x => g (u x))
    (g := fun x => f n (u x))
    (hg.comp hv.continuousOn ht).intervalIntegrable
    ((hc n).comp hv.continuousOn ht).intervalIntegrable]
  refine lt_of_le_of_lt (intervalIntegral.norm_integral_le_of_norm_le_const (C := δ)
    (fun x hx => ?_)) ?_
  · simpa only [dist_eq_norm] using (hn _ (ht (uIoc_subset_uIcc hx))).le
  · exact (mul_lt_mul_of_pos_left (lt_add_one _) hd).trans_eq (div_mul_cancel₀ _ h.ne')

lemma box_mem {z w : ℂ} (hzw : Rectangle z w ⊆ Ω)
    {x y : ℝ} (hx : x ∈ [[z.re,w.re]]) (hy : y ∈ [[z.im,w.im]]) :
    (x : ℂ) + (y : ℂ) * I ∈ Ω :=
  hzw (by simpa only [Rectangle,mem_reProdIm,add_re,add_im,mul_I_re,mul_I_im,
    ofReal_re,ofReal_im,neg_zero,add_zero,zero_add] using And.intro hx hy)

lemma wedge_limit (hc : ∀ n, ContinuousOn (f n) Ω)
    (hu : TendstoUniformlyOn f g atTop Ω) (z w : ℂ) (hzw : Rectangle z w ⊆ Ω) :
    Tendsto (fun n => wedgeIntegral z w (f n)) atTop (𝓝 (wedgeIntegral z w g)) := by
  exact (edge_limit hc hu (a := z.re) (b := w.re) (u := fun x => x + z.im * I)
    (by fun_prop) (fun _ hx => box_mem hzw hx left_mem_uIcc)).add
    ((edge_limit hc hu (a := z.im) (b := w.im) (u := fun y => w.re + y * I)
      (by fun_prop) (fun _ hy => box_mem hzw right_mem_uIcc hy)).const_smul I)

lemma box_bound {z w : ℂ} (hzw : Rectangle z w ⊆ Ω) {h : ℂ → ℂ}
    (ho : IsOpen Ω) (hs : ContDiffOn ℝ 1 h Ω) {δ : ℝ}
    (hd : ∀ x ∈ Ω, ‖cr h x 1‖ ≤ δ) :
    ‖wedgeIntegral z w h + wedgeIntegral w z h‖ ≤
      δ * |w.im - z.im| * |w.re - z.re| := by
  have hc := hs.continuousOn_fderiv_of_isOpen ho le_rfl
  have hi := ((hc.clm_apply (continuousOn_const (c := (1 : ℂ)))).const_smul I).sub
    (hc.clm_apply (continuousOn_const (c := I)))
  rw [wedgeIntegral_add_wedgeIntegral_eq,integral_boundary_rect_of_continuousOn_of_hasFDerivAt_real
    h (fderiv ℝ h) z w (hs.continuousOn.mono hzw) _
    (ContinuousOn.integrableOn_compact (isCompact_uIcc.reProdIm isCompact_uIcc) (hi.mono hzw))]
  · apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    have H := hd _ (box_mem hzw (uIoc_subset_uIcc hx) (uIoc_subset_uIcc hy))
    simp only [cr,smul_eq_mul,mul_one] at H
    rw [smul_eq_mul,show ∀ a b : ℂ, I * a - b = I * (a + I * b) from
      fun a b => by rw [mul_add,← mul_assoc,I_mul_I,neg_one_mul,sub_eq_add_neg],
      norm_mul,norm_I,one_mul]
    exact H
  · exact fun x hx => ((hs.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds
      (hzw ⟨Ioo_subset_Icc_self hx.1,Ioo_subset_Icc_self hx.2⟩))).hasFDerivAt

theorem complex_limit (ho : IsOpen Ω) (hc : ∀ n, ContDiffOn ℝ 1 (f n) Ω)
    (hu : TendstoUniformlyOn f g atTop Ω)
    (hcr : TendstoUniformlyOn (fun n x => cr (f n) x 1) (fun _ => 0) atTop Ω) :
    DifferentiableOn ℂ g Ω := by
  have hcont (n : ℕ) := (hc n).continuousOn
  refine (isConservativeOn_and_continuousOn_iff_isDifferentiableOn ho).mp
    ⟨?_,hu.continuousOn (Eventually.of_forall hcont).frequently⟩
  intro z w hzw
  rw [← add_eq_zero_iff_eq_neg]
  have hwz : Rectangle w z ⊆ Ω := by
    simpa only [Rectangle,uIcc_comm w.re,uIcc_comm w.im] using hzw
  refine tendsto_nhds_unique ((wedge_limit hcont hu z w hzw).add (wedge_limit hcont hu w z hwz)) ?_
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let B := |w.im - z.im| * |w.re - z.re|
  have h : 0 < B + 1 := by unfold B; positivity
  let δ := ε / (B + 1)
  have hd : 0 < δ := div_pos hε h
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hcr δ hd] with n hn
  rw [dist_zero_right]
  have hh := box_bound hzw ho (hc n) (δ := δ) fun x hx => by
    simpa only [dist_zero_left] using (hn x hx).le
  rw [mul_assoc] at hh
  exact lt_of_le_of_lt hh ((mul_lt_mul_of_pos_left (lt_add_one B) hd).trans_eq
    (div_mul_cancel₀ _ h.ne'))

end Peak
end

noncomputable section
namespace Peak
open Filter Set Complex MeasureTheory Metric
open scoped Topology

variable {d : ℕ} {Ω : Set (Fin d → ℂ)} {g : (Fin d → ℂ) → ℂ}
    {x v : Fin d → ℂ}

lemma slide (ho : IsOpen Ω) (hc : ContinuousOn g Ω)
    (hl : ∀ y, DifferentiableOn ℂ (fun z : ℂ => g (y + z • v))
      ((fun z : ℂ => y + z • v) ⁻¹' Ω))
    (hx : x ∈ Ω) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p : (Fin d → ℂ) × ℂ in 𝓝 (x,0),
      ‖g (p.1 + p.2 • v) - g (x + p.2 • v) - (g p.1 - g x)‖ ≤ ε * ‖p.2‖ := by
  have hs : (fun z : ℂ => x + z • v) ⁻¹' Ω ∈ 𝓝 0 :=
    ((by fun_prop : Continuous (fun z : ℂ => x + z • v))).continuousAt.preimage_mem_nhds
      (ho.mem_nhds (by simpa))
  obtain ⟨R,hR,hB⟩ := nhds_basis_closedBall.mem_iff.mp hs
  let h (y : Fin d → ℂ) (z : ℂ) := g (y + z • v) - g (x + z • v)
  let A := {p : (Fin d → ℂ) × ℂ |
      p.1 + p.2 • v ∈ Ω ∧ dist (h p.1 p.2) (h p.1 0) < ε * R}
  have hA : {x} ×ˢ closedBall (0 : ℂ) R ⊆ interior A := by
    rintro ⟨y,z⟩ ⟨rfl : y = x,hz⟩
    have hm : y + z • v ∈ Ω := hB hz
    have hb := hc.continuousAt (ho.mem_nhds hm)
    have h0 := hc.continuousAt (ho.mem_nhds hx)
    have ht : ContinuousAt (fun p : (Fin d → ℂ) × ℂ => p.1 + p.2 • v) (y,z) := by fun_prop
    have hu : ContinuousAt (fun p : (Fin d → ℂ) × ℂ => y + p.2 • v) (y,z) := by fun_prop
    have hw : ContinuousAt (fun p : (Fin d → ℂ) × ℂ => h p.1 0) (y,z) := by
      simpa only [h,zero_smul,add_zero,Function.comp_def,ContinuousAt] using
        ((h0.comp (f := Prod.fst) (continuousAt_fst (p := (y,z)))).sub_const (g y))
    have ht' : ContinuousAt (fun p : (Fin d → ℂ) × ℂ => dist (h p.1 p.2) (h p.1 0)) (y,z) :=
      ((hb.comp (f := fun p : (Fin d → ℂ) × ℂ => p.1+p.2 • v) ht).sub (hb.comp (f := fun p : (Fin d → ℂ) × ℂ => y+p.2 • v) hu)).dist hw
    rw [mem_interior_iff_mem_nhds]
    exact Eventually.and (ht.preimage_mem_nhds (ho.mem_nhds hm) : ∀ᶠ p in 𝓝 (y,z), p.1+p.2 • v ∈ Ω)
      (ht'.eventually (gt_mem_nhds (by simpa [h] using mul_pos he hR)))
  obtain ⟨U,V,hU,_,hxU,hV,hUV⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall _ _) isOpen_interior hA
  filter_upwards [prod_mem_nhds (hU.mem_nhds (hxU (mem_singleton x))) (ball_mem_nhds 0 hR)]
    with p hp
  have hUV' (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) : (p.1,z) ∈ A :=
    interior_subset (hUV ⟨hp.1,hV (ball_subset_closedBall hz)⟩)
  have hd : DifferentiableOn ℂ (h p.1) (ball 0 R) :=
    ((hl p.1).mono (fun _ hz => (hUV' _ hz).1)).sub
      ((hl x).mono (ball_subset_closedBall.trans hB))
  have H := dist_le_div_mul_dist_of_mapsTo_ball hd (R₂ := ε * R)
    (fun _ hz => (hUV' _ hz).2.le) hp.2
  rw [mul_div_cancel_right₀ _ hR.ne',dist_zero_right,dist_eq_norm] at H
  simpa only [h,zero_smul,add_zero] using H

lemma slide_diff (ho : IsOpen Ω) (hc : ContinuousOn g Ω)
    (hl : ∀ y, DifferentiableOn ℂ (fun z : ℂ => g (y + z • v))
      ((fun z : ℂ => y + z • v) ⁻¹' Ω))
    (hx : x ∈ Ω) {a : (Fin d → ℂ) → Fin d → ℂ} (ha : Continuous a) (haz : a x = x)
    (hd : DifferentiableAt ℂ (fun y => g (a y)) x) (i : Fin d) :
    DifferentiableAt ℂ (fun y => g (a y + (y i - x i) • v)) x := by
  let b := fun y : Fin d → ℂ => y i - x i
  have hb : Differentiable ℂ b := by unfold b; fun_prop
  have hbz : b x = 0 := sub_self _
  have hg : DifferentiableAt ℂ (fun z : ℂ => g (x + z • v)) (b x) :=
    (hl x).differentiableAt (((by fun_prop : Continuous (fun z : ℂ => x + z • v))).continuousAt.preimage_mem_nhds
      (ho.mem_nhds (by simpa only [hbz,zero_smul,add_zero])))
  let f := fun y => g (a y + b y • v) - g (x + b y • v) - (g (a y) - g x)
  have h0 : HasFDerivAt f (0 : (Fin d → ℂ) →L[ℂ] ℂ) x := by
    rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
    intro ε he
    have ht : ContinuousAt (fun y => (a y,b y)) x := ha.continuousAt.prodMk hb.continuous.continuousAt
    have h' := slide ho hc hl hx he
    rw [← haz,← hbz] at h'
    filter_upwards [ht.eventually h'] with y hy
    rw [haz] at hy
    have hz : f x = 0 := by simp [f,haz]
    simp only [hz,zero_apply,sub_zero]
    exact hy.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (y - x) i) he.le)
  have hh := (h0.differentiableAt.add (hd.sub_const (g x))).add (hg.comp x (hb x))
  apply hh.congr_of_eventuallyEq
  exact Eventually.of_forall fun y => by simp [f,Function.comp_def,b]

end Peak
end

noncomputable section
namespace Peak
open Filter Set Complex
open scoped Topology
variable {d : ℕ} {Ω : Set (Fin d → ℂ)} {g : (Fin d → ℂ) → ℂ}
    {f : ℕ → (Fin d → ℂ) → ℂ}

theorem separate_diff (ho : IsOpen Ω) (hc : ContinuousOn g Ω)
    (hl : ∀ (i : Fin d) (y : Fin d → ℂ),
      DifferentiableOn ℂ (fun z : ℂ => g (y + z • Pi.single i 1))
        ((fun z : ℂ => y + z • Pi.single i 1) ⁻¹' Ω)) :
    DifferentiableOn ℂ g Ω := by
  intro x hx
  let b (s : Finset (Fin d)) (y : Fin d → ℂ) :=
    x + ∑ i ∈ s, (y i - x i) • (Pi.single i 1 : Fin d → ℂ)
  have H (s : Finset (Fin d)) : DifferentiableAt ℂ (fun y => g (b s y)) x := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [b,Finset.sum_empty,add_zero]
      exact differentiableAt_const _
    | @insert i s hi ih =>
      have h := slide_diff ho hc (hl i) hx (a := b s) (by unfold b; fun_prop)
        (by simp [b]) ih i
      apply h.congr_of_eventuallyEq
      exact Eventually.of_forall fun y => by
        simp only [b,Finset.sum_insert hi,add_assoc,add_comm ((y i - x i) • _)]
  have he : b Finset.univ = id := by
    funext y i
    simp only [b,Pi.add_apply,Finset.sum_apply,← Pi.single_smul,smul_eq_mul,mul_one]
    rw [Fintype.sum_pi_single]
    simp
  exact ((show DifferentiableAt ℂ g x by simpa only [he,id_eq] using H Finset.univ)).differentiableWithinAt

theorem slice_limit (ho : IsOpen Ω) (hc : ∀ n, ContDiffOn ℝ 1 (f n) Ω)
    (hu : TendstoUniformlyOn f g atTop Ω) {v : Fin d → ℂ}
    (hcr : TendstoUniformlyOn (fun n x => cr (f n) x v) (fun _ => 0) atTop Ω)
    (y : Fin d → ℂ) :
    DifferentiableOn ℂ (fun z : ℂ => g (y + z • v)) ((fun z : ℂ => y + z • v) ⁻¹' Ω) := by
  let a := fun z : ℂ => y + z • v
  have ha : ContDiff ℝ 1 a := by unfold a; fun_prop
  refine complex_limit (ho.preimage ha.continuous)
    (fun n => (hc n).comp ha.contDiffOn (mapsTo_preimage _ _)) (hu.comp a) ?_
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hcr.comp a) ε hε] with n hn z hz
  have Hd := ((hc n).differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds (show a z ∈ Ω from hz))
  have hl : HasFDerivAt a ((ContinuousLinearMap.id ℝ ℂ).smulRight v) z :=
    ((hasFDerivAt_id z).smul_const v).const_add y
  have he : cr (f n ∘ a) z 1 = cr (f n) (a z) v := by
    rw [cr,(Hd.hasFDerivAt.comp z hl).fderiv]
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply,one_smul,smul_eq_mul,mul_one,cr]
  rw [he]
  exact hn z hz

theorem uniform_limit (ho : IsOpen Ω) (hc : ∀ n, ContDiffOn ℝ 1 (f n) Ω)
    (hu : TendstoUniformlyOn f g atTop Ω)
    (hcr : ∀ i : Fin d, TendstoUniformlyOn (fun n x => cr (f n) x (Pi.single i 1))
      (fun _ => 0) atTop Ω) :
    DifferentiableOn ℂ g Ω :=
  separate_diff ho (hu.continuousOn (Eventually.of_forall
    fun n => (hc n).continuousOn).frequently) fun i => slice_limit ho hc hu (hcr i)

end Peak
end

noncomputable section
namespace Peak
open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology Classical

variable {k d : ℕ} {Y : Set (HSpace k)} {E : Type} [TopologicalSpace E]
    {q : E → Y} {ι : Type} {P : ι → Patch d q} {m : ℕ} {η D : ℝ}

lemma iterate_step (hd : 0 ≤ D) (imp : Improve P m η) {s : Fn k E} (hs : Good P m s D) :
    ∃ f : ℕ → Fn k E, f 0 = s ∧
      (∀ n : ℕ, Good P m (f n) (D * (1/2)^n)) ∧
      ∀ n : ℕ, Close q m (f n) (f (n+1)) (η * (D * (1/2)^n)) := by
  let W (n : ℕ) := {t : Fn k E // Good P m t (D * (1/2)^n)}
  have H (n : ℕ) (t : W n) :
      ∃ u : W (n+1), Close q m t.val u.val (η * (D * (1/2)^n)) := by
    obtain ⟨u,hu,hc⟩ := imp t.val _ (by positivity) t.property
    refine ⟨⟨u,?_⟩,hc⟩
    rw [pow_succ,← mul_assoc,mul_one_div]
    exact hu
  let F := Nat.rec (motive := W) ⟨s,by simpa using hs⟩ (fun n t => (H n t).choose)
  exact ⟨fun n => (F n).val,rfl,fun n => (F n).property,fun n => (H n (F n)).choose_spec⟩

lemma iterate_limit {f : ℕ → Fn k E}
    (hs : ∀ n : ℕ, Good P m (f n) (D * (1/2)^n))
    (hc : ∀ n : ℕ, Close q m (f n) (f (n+1)) (η * (D * (1/2)^n))) :
    ∃ s : Fn k E, Homogeneous q m s ∧ ∀ n, Close q m (f n) s (2*η*D * (1/2)^n) := by
  let s : Fn k E := fun a z => limUnder atTop (fun n => f n a z)
  have step (a : E) (z : Fin (k+1) → ℂ) (hz : z ≠ 0) (he : projPt z = (q a).val)
      (n : ℕ) : dist (f n a z) (f (n+1) a z) ≤ η * D * size z ^ m * (1/2)^n := by
    rw [dist_comm,dist_eq_norm]
    exact (hc n a z hz he).trans_eq (by ring)
  have hlim (a : E) (z : Fin (k+1) → ℂ) (hz : z ≠ 0) (he : projPt z = (q a).val) :
      Tendsto (fun n => f n a z) atTop (𝓝 (s a z)) :=
    (cauchySeq_of_le_geometric _ _ (by norm_num) (step a z hz he)).tendsto_limUnder
  refine ⟨s,?_,?_⟩
  · intro a z hz he c hc'
    have he' : projPt (c • z) = (q a).val := by rw [TeamProjective.projPt_smul hc',he]
    exact tendsto_nhds_unique_of_eventuallyEq (hlim a _ (smul_ne_zero hc' hz) he')
      ((hlim a _ hz he).const_mul (c ^ m)) (Eventually.of_forall fun n =>
        (hs n).1 a z hz he c hc')
  · intro n a z hz he
    rw [← dist_eq_norm,dist_comm]
    exact (dist_le_of_le_geometric_of_tendsto _ _ (by norm_num)
      (step a z hz he) (hlim a z hz he) n).trans_eq (by ring)

end Peak
end

noncomputable section
namespace Peak
open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology Classical
variable {k d : ℕ} {Y : Set (HSpace k)} {E : Type} [TopologicalSpace E]
    {q : E → Y} {ι : Type} {P : ι → Patch d q} {m : ℕ} {η D : ℝ}

lemma patch_inner (A : Patch d q) : ball 0 A.ρ ⊆ A.r.source :=
  (ball_subset_closedBall.trans (closedBall_subset_closedBall
    (show A.ρ ≤ 2*A.ρ by linarith [A.pos]))).trans A.ins

lemma patch_convergence {f : ℕ → HChartSpace d → ℂ} {g : HChartSpace d → ℂ}
    (A : Patch d q) (hd : 0 ≤ D)
    (hh : ∀ n x, x ∈ ball (0 : HChartSpace d) A.ρ →
      ‖g x - f n x‖ ≤ D * (1/2)^n * size (A.g x) ^ m) :
    TendstoUniformlyOn f g atTop (ball 0 A.ρ) := by
  have hs : Continuous (fun z : Fin (k+1) → ℂ => size z ^ m) := by
    unfold size hc
    fun_prop
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : HChartSpace d) (2*A.ρ)).exists_bound_of_continuousOn
    (hs.comp_continuousOn (A.chart.hol.2.1.continuousOn.mono A.ins))
  have hlim : Tendsto (fun n : ℕ => D * (1/2)^n * B) atTop (𝓝 0) := by
    simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul D).mul_const B)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn x hx
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((hh n x hx).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))) hn
  exact (le_abs_self _).trans (hB x (closedBall_subset_closedBall
    (show A.ρ ≤ 2*A.ρ by linarith [A.pos]) (ball_subset_closedBall hx)))

lemma patch_limit (he : 0 < η) (hd : 0 ≤ D)
    {f : ℕ → Fn k E} {s : Fn k E}
    (hs : ∀ n : ℕ, Good P m (f n) (D * (1/2)^n))
    (hc : ∀ n : ℕ, Close q m (f n) s (2*η*D * (1/2)^n))
    (i : ι) :
    DifferentiableOn ℂ ((P i).rep s) (ball 0 (P i).ρ) := by
  apply uniform_limit (f := fun n => (P i).rep (f n)) isOpen_ball
    (fun n => ((hs n).2 i).1.mono (patch_inner (P i)))
  · apply patch_convergence (P i) (m := m) (D := 2*η*D) (by positivity)
    intro n x hx
    exact hc n _ _ ((P i).chart.hol.2.2 _ (patch_inner _ hx)).1
      ((P i).chart.eq _ (patch_inner _ hx)).symm
  · intro j
    apply patch_convergence (P i) (m := m) hd
    intro n x hx
    rw [zero_sub,norm_neg]
    exact ((hs n).2 i).2 x (by simpa only [mem_closedBall,dist_zero_right] using
      (ball_subset_closedBall hx)) j

lemma patch_section (cov : ∀ a, ∃ i, (P i).covers a) {s : Fn k E}
    (hs : Homogeneous q m s)
    (hl : ∀ i, DifferentiableOn ℂ ((P i).rep s) (ball 0 (P i).ρ)) :
    CoverGraph.Section d q m s := by
  refine ⟨hs,?_⟩
  intro U g r hg hr eq x hx
  obtain ⟨i,hi,hi'⟩ := cov (r x)
  obtain ⟨ht,a,ha,hn,hg'⟩ := (P i).chart.transition hg hr eq hx hi
  have hm : (P i).r.symm (r x) ∈ ball 0 (P i).ρ := by
    rw [mem_ball,dist_zero_right]
    linarith [(P i).pos]
  have hd := (hl i).differentiableAt (isOpen_ball.mem_nhds hm)
  have H := (ha.pow m).mul (hd.comp x ht)
  apply DifferentiableAt.differentiableWithinAt
  apply H.congr_of_eventuallyEq
  have hr' := hr.continuousAt (hg.1.mem_nhds hx)
  filter_upwards [hg',ha.continuousAt.eventually_ne hn,
    hr'.preimage_mem_nhds ((P i).r.open_target.mem_nhds hi)] with y hy hy' hy''
  have hz := (P i).r.map_target hy''
  have ho := hs _ _ ((P i).chart.hol.2.2 _ hz).1 ((P i).chart.eq _ hz).symm (a y) hy'
  simp only [Pi.mul_apply,Pi.pow_apply,Function.comp_apply,Patch.rep,hy,(P i).r.right_inv hy''] at ho ⊢
  exact ho

theorem limit_section (cov : ∀ a, ∃ i, (P i).covers a)
    (he : 0 < η) (hd : 0 ≤ D) (imp : Improve P m η) {s : Fn k E} (hs : Good P m s D) :
    ∃ s', CoverGraph.Section d q m s' ∧ Close q m s s' (2*η*D) := by
  obtain ⟨f,h0,hg,hc⟩ := iterate_step hd imp hs
  obtain ⟨s',hh,h⟩ := iterate_limit hg hc
  refine ⟨s',patch_section cov hh (patch_limit he hd hg h),?_⟩
  simpa only [h0,pow_zero,mul_one] using h 0

end Peak
end

noncomputable section
namespace Peak
open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology Classical
variable {k d : ℕ} {Y : Set (HSpace k)} {E : Type} [TopologicalSpace E] {q : E → Y}

section
variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V] {x : U} {f : U → V}

lemma holo_deriv_continuous (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) :
    ContinuousAt (fderiv ℂ f) x := by
  have hs := TeamChow.strict_holomorphic (s := {y | DifferentiableAt ℂ f y})
    (f := f) (fun _ h => h.differentiableWithinAt) hd
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  obtain ⟨u,hu,v,hv,h⟩ := mem_nhds_prod_iff.mp (hs.isLittleO.def (half_pos hε))
  filter_upwards [hd,hv,eventually_eventually_nhds.mpr hu] with y hy hyv hyu
  rw [dist_eq_norm_sub]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (hy.hasFDerivAt.sub (fderiv ℂ f x).hasFDerivAt).le_of_lip' (half_pos hε).le
  filter_upwards [hyu] with z hz
  have he : f z - f y - fderiv ℂ f x (z-y) = (f - ⇑(fderiv ℂ f x)) z -
      (f - ⇑(fderiv ℂ f x)) y := by
    rw [map_sub,Pi.sub_apply,Pi.sub_apply]
    abel
  rw [← he]
  exact h (show (z,y) ∈ u ×ˢ v from ⟨hz,hyv⟩)

lemma holo_c1 (hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) : ContDiffAt ℂ 1 f x := by
  refine contDiffAt_one_iff.mpr ⟨fderiv ℂ f,{y | ∀ᶠ z in 𝓝 y, DifferentiableAt ℂ f z},
    eventually_eventually_nhds.mpr hd,?_,?_⟩
  · exact fun _ h => (holo_deriv_continuous h).continuousWithinAt
  exact fun _ h => (Filter.Eventually.self_of_nhds h).hasFDerivAt

end

lemma Patch.transition_smooth (P Q : Patch d q) {x : HChartSpace d}
    (hx : x ∈ Q.r.source) (ha : Q.r x ∈ P.r.target) :
    ContDiffAt ℂ 1 (fun y => P.r.symm (Q.r y)) x := by
  apply holo_c1
  filter_upwards [Q.r.open_source.mem_nhds hx,
    (Q.r.continuousAt hx).preimage_mem_nhds (P.r.open_target.mem_nhds ha)] with y hy h
  exact (P.chart.transition Q.chart.hol Q.r.continuousOn Q.chart.eq hy h).1

end Peak
end

noncomputable section
namespace Peak
open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology Classical

variable {k d : ℕ} {Y : Set (HSpace k)} {E : Type} [TopologicalSpace E]
    {q : E → Y} {P Q : Patch d q} {m : ℕ} {F C : ℝ}
    {φ : E → ℂ} {h : HChartSpace d → ℂ} {s : Fn k E}

def part (P : Patch d q) (m : ℕ) (φ : E → ℂ) (h : HChartSpace d → ℂ) : Fn k E :=
  fun a z => φ a * (hc (P.g 0) z ^ m * h (P.r.symm a))

lemma part_homogeneous (P : Patch d q) (m : ℕ) (φ : E → ℂ) (h : HChartSpace d → ℂ) :
    Homogeneous q m (part P m φ h) := by
  intro a z _ _ c _
  rw [part,part,hc_right,mul_pow]
  ring

lemma part_off {x : HChartSpace d} (hx : x ∈ Q.r.source) (ha : Q.r x ∉ tsupport φ)
    (P : Patch d q) (m : ℕ) (h : HChartSpace d → ℂ) :
    (fun y => φ (Q.r y)) =ᶠ[𝓝 x] (fun _ => 0) ∧
    Q.rep (part P m φ h) =ᶠ[𝓝 x] (fun _ => 0) := by
  have H : (fun y => φ (Q.r y)) =ᶠ[𝓝 x] (fun _ => 0) :=
    (Q.r.continuousAt hx).eventually (notMem_tsupport_iff_eventuallyEq.mp ha)
  refine ⟨H,?_⟩
  filter_upwards [H] with y hy
  simp only [Patch.rep,part,hy,zero_mul]

lemma part_smooth (m : ℕ) (hh : ContDiff ℝ 1 h)
    (hp : ContDiffOn ℝ 1 (fun y => φ (Q.r y)) Q.r.source)
    (ht : ∀ a ∈ tsupport φ, a ∈ P.r.target ∧ ‖P.r.symm a‖ ≤ P.ρ/2) :
    ContDiffOn ℝ 1 (Q.rep (part P m φ h)) Q.r.source := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  by_cases ha : Q.r x ∈ tsupport φ
  · have hg : ContDiffAt ℂ 1 (fun y => hc (P.g 0) (Q.g y)) x := by
      apply holo_c1
      filter_upwards [Q.r.open_source.mem_nhds hx] with y hy
      exact hc_diff _ (Q.chart.hol.2.1.differentiableAt (Q.r.open_source.mem_nhds hy))
    have hr := (P.transition_smooth Q hx (ht _ ha).1).restrict_scalars ℝ
    exact (hp.contDiffAt (Q.r.open_source.mem_nhds hx)).mul
      (((hg.restrict_scalars ℝ).pow m).mul (hh.contDiffAt.comp x hr))
  exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (part_off hx ha P m h).2

lemma part_scalar {a : E} (ha : a ∈ P.r.target) {z : Fin (k+1) → ℂ}
    (hz : z ≠ 0) (he : projPt z = (q a).val) :
    hc (P.g 0) z ≠ 0 ∧ z = hc (P.g 0) z • P.g (P.r.symm a) := by
  have h := P.r.map_target ha
  apply identify_scale hz (P.chart.hol.2.2 _ h).1 _ (P.chart.norm _ h)
  rw [← P.chart.eq _ h,P.r.right_inv ha,he]

lemma scaled_error (hs : Homogeneous q m s)
    (he : ∀ x, ‖x‖ ≤ P.ρ/2 → ‖h x - P.rep s x‖ ≤ F * size (P.g x)^m)
    {a : E} (ha : a ∈ P.r.target) (hb : ‖P.r.symm a‖ ≤ P.ρ/2)
    {z : Fin (k+1) → ℂ} (hz : z ≠ 0) (hz' : projPt z = (q a).val) :
    ‖hc (P.g 0) z ^ m * h (P.r.symm a) - s a z‖ ≤ F * size z^m := by
  obtain ⟨hn,hw⟩ := part_scalar ha hz hz'
  have hy := P.r.map_target ha
  have H := he _ hb
  rw [Patch.rep,P.r.right_inv ha] at H
  have hs' : s a z = hc (P.g 0) z ^ m * s a (P.g (P.r.symm a)) :=
    (congrArg (s a) hw).trans
      (hs a _ (P.chart.hol.2.2 _ hy).1 (by rw [← P.chart.eq _ hy,P.r.right_inv ha]) _ hn)
  rw [hs',← mul_sub,norm_mul,norm_pow]
  refine (mul_le_mul_of_nonneg_left H (pow_nonneg (norm_nonneg _) _)).trans_eq ?_
  rw [mul_left_comm,← mul_pow,← size_smul,← hw]

lemma part_close (hs : Homogeneous q m s)
    (ht : ∀ a ∈ tsupport φ, a ∈ P.r.target ∧ ‖P.r.symm a‖ ≤ P.ρ/2)
    (he : ∀ x, ‖x‖ ≤ P.ρ/2 → ‖h x - P.rep s x‖ ≤ F * size (P.g x)^m)
    (hF : 0 ≤ F) (hC : 0 < C) {a : E} {z : Fin (k+1) → ℂ}
    (hz : z ≠ 0) (hz' : projPt z = (q a).val) (hb : a ∈ tsupport φ → ‖φ a‖ ≤ C) :
    ‖part P m φ h a z - φ a * s a z‖ ≤ C * F * size z^m := by
  have hn := size_pos hz
  by_cases ha : a ∈ tsupport φ
  · rw [part,← mul_sub,norm_mul,mul_assoc]
    exact mul_le_mul (hb ha) (scaled_error hs he (ht a ha).1 (ht a ha).2 hz hz')
      (norm_nonneg _) hC.le
  simp only [part,image_eq_zero_of_notMem_tsupport ha,zero_mul,sub_zero,norm_zero]
  positivity

end Peak
end

noncomputable section
namespace Peak
open OMA.S_wp_hodge_conjecture Set Filter Metric Complex
open scoped Topology Classical ComplexConjugate

variable {d : ℕ} {h : HChartSpace d → ℂ} {x : HChartSpace d}

lemma cr_linear_bound (v : HChartSpace d) {B : ℝ}
    (hb : ∀ i, ‖cr h x (Pi.single i 1)‖ ≤ B) :
    ‖cr h x v‖ ≤ (∑ i, ‖v i‖) * B := by
  have hv : v = ∑ i, v i • (Pi.single i 1 : HChartSpace d) := by
    ext i
    simp only [Finset.sum_apply,← Pi.single_smul,smul_eq_mul,mul_one]
    exact (Fintype.sum_pi_single _ _).symm
  have he : cr h x v = ∑ i, conj (v i) * cr h x (Pi.single i 1) := by
    conv_lhs => rw [hv]
    simp only [cr,Finset.smul_sum,map_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => cr_scale _ _ _
  rw [he,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul,norm_conj]
  exact mul_le_mul_of_nonneg_left (hb i) (norm_nonneg _)

lemma cr_holo {u : HChartSpace d → ℂ} (hu : DifferentiableAt ℂ u x)
    (v : HChartSpace d) : cr u x v = 0 := by
  rw [cr,(hu.hasFDerivAt.restrictScalars ℝ).fderiv]
  change fderiv ℂ u x v + I * fderiv ℂ u x (I • v) = 0
  rw [map_smul,smul_eq_mul,← mul_assoc,I_mul_I,neg_one_mul,add_neg_cancel]

lemma cr_pull {r : HChartSpace d → HChartSpace d} (hr : DifferentiableAt ℂ r x)
    (hh : DifferentiableAt ℝ h (r x)) (v : HChartSpace d) :
    cr (fun y => h (r y)) x v = cr h (r x) (fderiv ℂ r x v) := by
  change cr (h ∘ r) x v = _
  rw [cr,(hh.hasFDerivAt.comp x (hr.hasFDerivAt.restrictScalars ℝ)).fderiv]
  change fderiv ℝ h (r x) (fderiv ℂ r x v) +
    I * fderiv ℝ h (r x) (fderiv ℂ r x (I • v)) = _
  rw [map_smul]
  rfl

lemma cr_trivialization {r : HChartSpace d → HChartSpace d} (hr : DifferentiableAt ℂ r x)
    (hh : DifferentiableAt ℝ h (r x)) {u : HChartSpace d → ℂ} (hu : DifferentiableAt ℂ u x)
    {f : HChartSpace d → ℂ} (hf : DifferentiableAt ℝ f x) (v : HChartSpace d) (w : ℂ) :
    cr (fun y => f y * (u y * h (r y))) x v - w * cr f x v =
      f x * (u x * cr h (r x) (fderiv ℂ r x v)) +
      (u x * h (r x) - w) * cr f x v := by
  have hd := hu.restrictScalars ℝ
  have hd' : DifferentiableAt ℝ (fun y => h (r y)) x := hh.comp x (hr.restrictScalars ℝ)
  rw [cr_mul hf (g := fun y => u y * h (r y)) (hd.mul hd'),
    cr_mul hd hd',cr_holo hu,cr_pull hr hh]
  ring

end Peak
end

noncomputable section
namespace Peak
open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology Classical

variable {k d : ℕ} {Y : Set (HSpace k)} {E : Type} [TopologicalSpace E]
    {q : E → Y} {P Q : Patch d q} {m : ℕ} {F C : ℝ}
    {φ : E → ℂ} {h : HChartSpace d → ℂ} {s : Fn k E}

lemma cr_transport_bound (hd : Control P.g (P.ρ/2) m h F) (hF : 0 ≤ F)
    {a : E} (ha : a ∈ P.r.target) (hb : ‖P.r.symm a‖ ≤ P.ρ/2)
    {z : Fin (k+1) → ℂ} (hz : z ≠ 0) (he : projPt z = (q a).val)
    {v : HChartSpace d} (hv : ∑ i, ‖v i‖ ≤ C) :
    ‖hc (P.g 0) z ^ m * cr h (P.r.symm a) v‖ ≤ C * F * size z^m := by
  have hn := size_pos (P.chart.hol.2.2 _ (P.r.map_target ha)).1
  have H := (cr_linear_bound v (hd _ hb)).trans
    (mul_le_mul_of_nonneg_right hv (mul_nonneg hF (pow_nonneg hn.le _)))
  rw [norm_mul,norm_pow]
  refine (mul_le_mul_of_nonneg_left H (pow_nonneg (norm_nonneg _) _)).trans_eq ?_
  rw [← mul_assoc C,mul_left_comm,← mul_pow,← size_smul,← (part_scalar ha hz he).2]

lemma cr_estimate {a b u v w : ℂ} {B : ℝ}
    (ha : ‖a‖ ≤ C) (hb : ‖b‖ ≤ C)
    (hu : ‖u‖ ≤ C * F * B) (hv : ‖v - w‖ ≤ F * B) :
    ‖a * u + (v - w) * b‖ ≤ (C+C*C)*F*B := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul ha hu (norm_nonneg _) ((norm_nonneg _).trans ha))
    (mul_le_mul hv hb (norm_nonneg _) ((norm_nonneg _).trans hv))).trans_eq (by ring)

theorem part_cr (hh : ContDiff ℝ 1 h)
    (hp : ContDiffOn ℝ 1 (fun y => φ (Q.r y)) Q.r.source)
    (ht : ∀ a ∈ tsupport φ, a ∈ P.r.target ∧ ‖P.r.symm a‖ ≤ P.ρ/2)
    (hs : Homogeneous q m s)
    (hd : Control P.g (P.ρ/2) m h F)
    (he : ∀ x, ‖x‖ ≤ P.ρ/2 → ‖h x - P.rep s x‖ ≤ F * size (P.g x)^m)
    (hF : 0 ≤ F) (hC : 0 < C) {x : HChartSpace d} (hx : x ∈ Q.r.source) (t : Fin d)
    (hb : Q.r x ∈ tsupport φ → ‖φ (Q.r x)‖ ≤ C ∧
      ‖cr (fun y => φ (Q.r y)) x (Pi.single t 1)‖ ≤ C ∧
      ∑ l : Fin d, ‖fderiv ℂ (fun y => P.r.symm (Q.r y)) x (Pi.single t 1) l‖ ≤ C) :
    ‖cr (Q.rep (part P m φ h)) x (Pi.single t 1) -
      Q.rep s x * cr (fun y => φ (Q.r y)) x (Pi.single t 1)‖ ≤
        (C+C*C)*F * size (Q.g x)^m := by
  have hz := (Q.chart.hol.2.2 x hx).1
  have hz' := (Q.chart.eq x hx).symm
  by_cases ha : Q.r x ∈ tsupport φ
  · obtain ⟨ha',ha''⟩ := ht _ ha
    have hr := (P.chart.transition Q.chart.hol Q.r.continuousOn Q.chart.eq hx ha').1
    have hg := hc_diff (P.g 0) (Q.chart.hol.2.1.differentiableAt (Q.r.open_source.mem_nhds hx))
    have hpow : DifferentiableAt ℂ (fun y => hc (P.g 0) (Q.g y) ^ m) x := hg.pow m
    have hf := (hp.differentiableOn one_ne_zero).differentiableAt (Q.r.open_source.mem_nhds hx)
    unfold Patch.rep part
    rw [cr_trivialization hr (hh.differentiable one_ne_zero _) hpow hf]
    exact cr_estimate (hb ha).1 (hb ha).2.1
      (cr_transport_bound hd hF ha' ha'' hz hz' (hb ha).2.2)
      (scaled_error hs he ha' ha'' hz hz')
  obtain ⟨h1,h2⟩ := part_off hx ha P m h
  have hn := size_pos hz
  simp [cr,h1.fderiv_eq,h2.fderiv_eq]
  positivity

end Peak
end

noncomputable section
namespace Peak
open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology Classical
variable {k d : ℕ} {Y : Set (HSpace k)} {E : Type} [TopologicalSpace E] {q : E → Y}

namespace Patch

def disk (P : Patch d q) : ContDiffBump (0 : ℂ) :=
  ⟨P.ρ/4,P.ρ/2,by have := P.pos; positivity,by linarith [P.pos]⟩

def weight (P : Patch d q) (a : E) : ℝ :=
  if a ∈ P.r.target then ∏ i, P.disk (P.r.symm a i) else 0

def block (P : Patch d q) := P.r '' closedBall 0 (P.ρ / 2)

lemma block_in (P : Patch d q) : closedBall 0 (P.ρ / 2) ⊆ P.r.source :=
  (closedBall_subset_closedBall (by linarith [P.pos] : P.ρ / 2 ≤ 2*P.ρ)).trans P.ins

lemma block_closed [T2Space E] (P : Patch d q) : IsClosed P.block :=
  ((isCompact_closedBall _ _).image_of_continuousOn
    (P.r.continuousOn.mono P.block_in)).isClosed

lemma block_mem (P : Patch d q) {a : E} (h : a ∈ P.block) :
    a ∈ P.r.target ∧ ‖P.r.symm a‖ ≤ P.ρ/2 := by
  obtain ⟨x,hx,rfl⟩ := h
  have hs := P.block_in hx
  refine ⟨P.r.map_source hs,?_⟩
  rw [P.r.left_inv hs]
  simpa only [mem_closedBall,dist_zero_right] using hx

lemma weight_nonneg (P : Patch d q) (a : E) : 0 ≤ P.weight a := by
  unfold weight
  split
  · exact Finset.prod_nonneg fun _ _ => P.disk.nonneg
  exact le_rfl

lemma weight_one (P : Patch d q) {a : E} (ha : P.covers a) : P.weight a = 1 := by
  rw [weight,if_pos ha.1]
  apply Finset.prod_eq_one
  intro i _
  apply P.disk.one_of_mem_closedBall
  rw [mem_closedBall,dist_zero_right]
  exact (norm_le_pi_norm _ _).trans ha.2.le

lemma weight_block (P : Patch d q) (a : E) (h : P.weight a ≠ 0) : a ∈ P.block := by
  unfold weight at h
  split at h
  next ha =>
    refine ⟨P.r.symm a,?_,P.r.right_inv ha⟩
    rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (half_pos P.pos).le]
    intro i
    by_contra! e
    apply h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    apply P.disk.zero_of_le_dist
    rw [dist_zero_right]
    exact e.le
  exact False.elim (h rfl)

lemma weight_smooth [T2Space E] (P Q : Patch d q) {x : HChartSpace d} (hx : x ∈ Q.r.source) :
    ContDiffAt ℝ 1 (fun y => P.weight (Q.r y)) x := by
  by_cases ha : Q.r x ∈ P.r.target
  · have hd := (P.transition_smooth Q hx ha).restrict_scalars ℝ
    have he : ContDiffAt ℝ 1 (fun y => ∏ i, P.disk (P.r.symm (Q.r y) i)) x := by
      apply contDiffAt_prod
      intro i _
      have hh := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℂ) i).contDiff (n := 1)
      exact (P.disk.contDiffAt (n := 1)).comp x (hh.contDiffAt.comp x hd)
    apply he.congr_of_eventuallyEq
    filter_upwards [(Q.r.continuousAt hx).preimage_mem_nhds (P.r.open_target.mem_nhds ha)] with y hy
    exact if_pos hy
  have hn : Q.r x ∉ P.block := fun he => ha (P.block_mem he).1
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [(Q.r.continuousAt hx).preimage_mem_nhds
    (P.block_closed.isOpen_compl.mem_nhds hn)] with y hy
  exact by_contra fun e => hy (P.weight_block (Q.r y) e)

end Patch

end Peak
end

noncomputable section
namespace Peak
open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology Classical
variable {k d : ℕ} {Y : Set (HSpace k)} {E : Type} [TopologicalSpace E] {q : E → Y}

variable {ι : Type}

theorem partition_le (P : ι → Patch d q) [Fintype ι] (cov : ∀ a, ∃ i, (P i).covers a) [T2Space E] :
    ∃ φ : ι → E → ℂ, (∀ a, ∑ i, φ i a = 1) ∧ (∀ i a, ‖φ i a‖ ≤ 1) ∧
    (∀ i j, ContDiffOn ℝ 1 (fun x => φ i ((P j).r x)) (P j).r.source) ∧
    ∀ i a, a ∈ tsupport (φ i) → a ∈ (P i).r.target ∧ ‖(P i).r.symm a‖ ≤ (P i).ρ/2 := by
  let Z (a : E) := ∑ i, (P i).weight a
  have hz (a) : 0 < Z a := by
    obtain ⟨i,hi⟩ := cov a
    refine Finset.sum_pos' (fun j _ => (P j).weight_nonneg a) ⟨i,Finset.mem_univ _,?_⟩
    rw [(P i).weight_one hi]
    exact zero_lt_one
  refine ⟨fun i a => ((P i).weight a / Z a : ℝ),?_,?_,?_,?_⟩
  · intro a
    rw [← Complex.ofReal_sum,← Finset.sum_div]
    exact (congrArg Complex.ofReal (div_self (hz a).ne')).trans Complex.ofReal_one
  · intro i a
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg
      ((P i).weight_nonneg a) (hz a).le)]
    exact (div_le_one (hz a)).mpr
      (Finset.single_le_sum (f := fun j => (P j).weight a)
        (fun j _ => (P j).weight_nonneg a) (Finset.mem_univ i))
  · intro i j x hx
    have hs : ContDiffAt ℝ 1 (fun y => Z ((P j).r y)) x :=
      ContDiffAt.sum fun l _ => (P l).weight_smooth (P j) hx
    have hd := ((P i).weight_smooth (P j) hx).div hs (hz _).ne'
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x hd).contDiffWithinAt
  intro i a ha
  apply (P i).block_mem
  refine closure_minimal ?_ (P i).block_closed ha
  intro b hb
  apply (P i).weight_block
  intro e
  apply hb
  simp only [e,zero_div,Complex.ofReal_zero]

theorem partition (P : ι → Patch d q) [Fintype ι] (cov : ∀ a, ∃ i, (P i).covers a) [T2Space E] :
    ∃ φ : ι → E → ℂ, (∀ a, ∑ i, φ i a = 1) ∧
    (∀ i j, ContDiffOn ℝ 1 (fun x => φ i ((P j).r x)) (P j).r.source) ∧
    ∀ i a, a ∈ tsupport (φ i) → a ∈ (P i).r.target ∧ ‖(P i).r.symm a‖ ≤ (P i).ρ/2 := by
  obtain ⟨φ,hφ,_,hd,hs⟩ := partition_le P cov
  exact ⟨φ,hφ,hd,hs⟩

end Peak
end

noncomputable section
namespace Peak
open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology Classical
variable {k d : ℕ} {Y : Set (HSpace k)} {E : Type} [TopologicalSpace E] {q : E → Y}

def localSize (P Q : Patch d q) (f : E → ℂ) (t : Fin d) (x : HChartSpace d) :=
  max ‖f (Q.r x)‖ (max ‖cr (fun y => f (Q.r y)) x (Pi.single t 1)‖
    (∑ l : Fin d, ‖fderiv ℂ (fun y => P.r.symm (Q.r y)) x (Pi.single t 1) l‖))

lemma localSize_cont (P Q : Patch d q) {f : E → ℂ}
    (hd : ContDiffOn ℝ 1 (fun x => f (Q.r x)) Q.r.source)
    (t : Fin d) {x : HChartSpace d} (hx : x ∈ Q.r.source) (ha : Q.r x ∈ P.r.target) :
    ContinuousAt (localSize P Q f t) x := by
  have h := hd.contDiffAt (Q.r.open_source.mem_nhds hx)
  have hc := h.continuousAt_fderiv one_ne_zero
  have ht := (P.transition_smooth Q hx ha).continuousAt_fderiv one_ne_zero
  unfold localSize
  refine h.continuousAt.norm.sup (ContinuousAt.sup ?_ ?_)
  · unfold cr
    fun_prop
  have hsum : Continuous (fun z : HChartSpace d => ∑ i, ‖z i‖) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).norm
  exact hsum.continuousAt.comp (ht.clm_apply continuousAt_const)

lemma localSize_bound (P Q : Patch d q) {f : E → ℂ}
    (hd : ContDiffOn ℝ 1 (fun x => f (Q.r x)) Q.r.source)
    (ht : ∀ a, a ∈ tsupport f → a ∈ P.r.target) (t : Fin d) :
    ∃ C : ℝ, ∀ x, ‖x‖ ≤ Q.ρ → Q.r x ∈ tsupport f → localSize P Q f t x ≤ C := by
  have hs : closedBall 0 Q.ρ ⊆ Q.r.source :=
    (closedBall_subset_closedBall (by linarith [Q.pos] : Q.ρ ≤ 2*Q.ρ)).trans Q.ins
  let K := closedBall 0 Q.ρ ∩ Q.r ⁻¹' tsupport f
  have hk : IsCompact K :=
    (isCompact_closedBall _ _).of_isClosed_subset
      ((Q.r.continuousOn.mono hs).preimage_isClosed_of_isClosed isClosed_closedBall
        (isClosed_tsupport f)) inter_subset_left
  have hc : ContinuousOn (localSize P Q f t) K := fun x hx =>
    (localSize_cont P Q hd t (hs hx.1) (ht _ hx.2)).continuousWithinAt
  obtain ⟨C,hC⟩ := hk.bddAbove_image hc
  refine ⟨C,fun x hx hxs => hC ⟨x,⟨?_,hxs⟩,rfl⟩⟩
  simpa only [mem_closedBall,dist_zero_right] using hx

theorem partition_bound {ι : Type} (P : ι → Patch d q) [Fintype ι] (φ : ι → E → ℂ)
    (hd : ∀ i j, ContDiffOn ℝ 1 (fun x => φ i ((P j).r x)) (P j).r.source)
    (hs : ∀ i a, a ∈ tsupport (φ i) → a ∈ (P i).r.target ∧
      ‖(P i).r.symm a‖ ≤ (P i).ρ/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ i j x, ‖x‖ ≤ (P j).ρ → (P j).r x ∈ tsupport (φ i) →
      ∀ t : Fin d, ‖φ i ((P j).r x)‖ ≤ C ∧
        ‖cr (fun y => φ i ((P j).r y)) x (Pi.single t 1)‖ ≤ C ∧
        ∑ l : Fin d, ‖fderiv ℂ (fun y => (P i).r.symm ((P j).r y)) x (Pi.single t 1) l‖ ≤ C := by
  choose c hc using fun z : ι × ι × Fin d => localSize_bound (P z.1) (P z.2.1)
    (hd z.1 z.2.1) (fun a h => (hs _ a h).1) z.2.2
  obtain ⟨B,hB⟩ := (Set.finite_range c).bddAbove
  refine ⟨max 1 B,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro i j x hx hxt t
  have hv := (hc (i,j,t) x hx hxt).trans ((hB (Set.mem_range_self _)).trans (le_max_right 1 B))
  exact ⟨(max_le_iff.mp hv).1,max_le_iff.mp (max_le_iff.mp hv).2⟩

end Peak
end

noncomputable section
namespace Peak
open OMA.S_wp_hodge_conjecture Set Filter Metric Complex
open scoped Topology Classical ComplexConjugate
variable {k d : ℕ} {Y : Set (HSpace k)} {E : Type} [TopologicalSpace E] {q : E → Y}
  {P : Patch d q} {a R : ℝ} {m : ℕ}
abbrev V (d : ℕ) := Fin d → ℂ
def e (i : Fin d) : V d := Pi.single i 1

lemma en (i : Fin d) : ‖e i‖ = 1 := by rw [e, Pi.norm_single, norm_one]

def mode (R : ℝ) (i : Fin d) := R • e i

def drift (m : ℕ) (R : ℝ) (b : V d → ℂ) (x : V d) : ℂ := (m : ℂ) * R * b x

structure Adapt (P : Patch d q) (ε : ℝ) (b : Fin d → V d → ℂ) : Prop where
  smooth : ∀ i, ContDiff ℝ 1 (b i)
  diag : ∀ i x, ‖x‖ ≤ P.ρ → ∀ j, ‖cr (b i) x (e j) - (if j=i then (2:ℂ) else 0)‖ ≤ ε
  growth : ∀ i x, ‖x‖ ≤ P.ρ → ∀ z : ℂ, ‖z‖ ≤ P.ρ →
    size (P.g (x + z • e i)) ≤ size (P.g x) * Real.exp ((b i x * z).re + (3/4)*‖z‖^2)

lemma sn (P : Patch d q) (x : V d) : 0 ≤ size (P.g x) := Real.sqrt_nonneg _

lemma K_norm (a : ℝ) (b z : ℂ) :
    ‖K a b z‖ = Real.exp (-(b*z).re - a*‖z‖^2) := by
  rw [K, norm_exp,neg_mul,add_mul,mul_assoc,conj_mul',neg_re,add_re,
    ← ofReal_pow,← ofReal_mul,ofReal_re]
  congr 1
  ring

variable {b : Fin d → V d → ℂ} {ε : ℝ} {i j : Fin d} {x : V d}

lemma weighted (hP : Adapt P ε b) (ha : (m:ℝ) * R^2 = a)
    (hr : 0 ≤ R) (hrp : R ≤ P.ρ) (hx : ‖x‖ ≤ P.ρ) (i : Fin d) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖K a (drift m R (b i) x) z‖ * size (P.g (x + z • mode R i)) ^ m ≤
      Real.exp (-(a/4)*‖z‖^2) * size (P.g x) ^ m := by
  have he : ‖(R:ℂ)*z‖ = R*‖z‖ := by rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
  have hg := hP.growth i x hx (R*z) (by rw [he]; exact (mul_le_of_le_one_right hr hz).trans hrp)
  have ht : z • mode R i = (↑R*z) • e i := by
    rw [mode,mul_comm,mul_smul,coe_smul]
  rw [he] at hg
  rw [ht,K_norm]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sn P _) hg m)
    (Real.exp_pos _).le).trans_eq ?_
  rw [mul_pow,← Real.exp_nat_mul,mul_comm (size _ ^ m),← mul_assoc,← Real.exp_add]
  congr 2
  have eq : drift m R (b i) x * z = (m:ℂ) * (b i x * (↑R*z)) := by unfold drift; ring
  rw [eq,← ofReal_natCast,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,←ha]
  ring

variable {D r : ℝ} {f : V d → ℂ}
def Dir (P : Patch d q) (m : ℕ) (r : ℝ) (f : V d → ℂ) (j : Fin d) (D : ℝ) :=
  ∀ x, ‖x‖ ≤ r → ‖cr f x (e j)‖ ≤ D * size (P.g x) ^ m

structure Scale (P : Patch d q) (m : ℕ) (a R r : ℝ) : Prop where
  eq : (m:ℝ)*R^2 = a
  hr : 0 ≤ R
  rp : R ≤ P.ρ
  sub : r ≤ P.ρ

lemma Scale.an (h : Scale P m a R r) : 0 ≤ a := h.eq ▸ by positivity

lemma shifted (hs : Scale P m a R r) (hx : ‖x‖ ≤ r-R) (i : Fin d)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖x + z • mode R i‖ ≤ r := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,mode,norm_smul,en,mul_one,Real.norm_eq_abs,abs_of_nonneg hs.hr]
  linarith [mul_le_of_le_one_left hs.hr hz]

def integrand (a : ℝ) (m : ℕ) (R : ℝ) (b f : V d → ℂ)
    (x : V d) (i j : Fin d) (z : ℂ) :=
  K a (drift m R b x) z * cv f x (mode R i) (e j) z

lemma dir_int (hP : Adapt P ε b) (hs : Scale P m a R r) (hx : ‖x‖ ≤ r-R)
    (i : Fin d) (hD : 0 ≤ D) (hf : Dir P m r f j D) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖integrand a m R (b i) f x i j z‖ ≤
      Real.exp (-(a/4)*‖z‖^2) * D * size (P.g x) ^ m := by
  have hp := (hx.trans (sub_le_self _ hs.hr)).trans hs.sub
  rw [integrand, norm_mul,cv]
  refine (mul_le_mul_of_nonneg_left (hf _ (shifted hs hx i hz)) (norm_nonneg _)).trans ?_
  rw [mul_left_comm,mul_comm _ D,mul_assoc]
  exact mul_le_mul_of_nonneg_left (weighted hP hs.eq hs.hr hs.rp hp i hz) hD

lemma dir_int' (hP : Adapt P ε b) (hs : Scale P m a R r) (hx : ‖x‖ ≤ r-R)
    (i : Fin d) (hD : 0 ≤ D) (hf : Dir P m r f j D) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖integrand a m R (b i) f x i j z‖ ≤ D * size (P.g x) ^ m := by
  refine (dir_int hP hs hx i hD hf hz).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left hD (Real.exp_le_one_iff.mpr ?_)) (pow_nonneg (sn P x) _))
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hs.an (by norm_num))) (sq_nonneg _)

lemma bd_norm (hP : Adapt P ε b) (hs : Scale P m a R r) (hx : ‖x‖ ≤ r-R)
    (i : Fin d) (hD : 0 ≤ D) (hf : Dir P m r f j D) :
    ‖bd a (drift m R (b i)) f x (mode R i) (e j)‖ ≤
      Real.exp (-(a/4)) * D * size (P.g x) ^ m := by
  apply av_bound
  intro θ _
  simpa only [integrand,u_norm,one_pow,mul_one] using
    dir_int hP hs hx i hD hf (u_norm θ).le

lemma M_norm (hP : Adapt P ε b) (hs : Scale P m a R r) (hx : ‖x‖ ≤ r-R)
    (i : Fin d) (hD : 0 ≤ D) (hf : Dir P m r f j D) :
    ‖M a (drift m R (b i)) f x (mode R i) (e j)‖ ≤ D * size (P.g x) ^ m := by
  apply av_bound
  intro t ht
  apply av_bound
  intro θ _
  have et : ‖(t:ℂ)‖ = t := by simp [abs_of_nonneg ht.1]
  have hz : ‖(t:ℂ) * u θ‖ ≤ 1 := by rw [norm_mul,et,u_norm,mul_one]; exact ht.2
  rw [norm_mul,et]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (dir_int' hP hs hx i hD hf hz)

lemma mode_cv (f : V d → ℂ) (x v : V d) (i : Fin d) (R : ℝ) (z : ℂ) :
    cv f x v (mode R i) z = (R:ℂ) * cv f x v (e i) z := by
  unfold cv cr mode
  rw [smul_comm I R,map_smul,map_smul,Complex.real_smul,Complex.real_smul]
  ring

def correct (a : ℝ) (m : ℕ) (R : ℝ) (b : Fin d → V d → ℂ) (f : V d → ℂ) (i : Fin d) :=
  step a (drift m R (b i)) (mode R i) f

lemma cor_smooth (hP : Adapt P ε b) (hf : ContDiff ℝ 1 f) (i : Fin d)
    (a : ℝ) (m : ℕ) (R : ℝ) : ContDiff ℝ 1 (correct a m R b f i) :=
  step_smooth _ (contDiff_const.mul (hP.smooth i)) _ hf

lemma cor_err (hP : Adapt P ε b) (hs : Scale P m a R r) (hx : ‖x‖ ≤ r-R)
    (hD : 0 ≤ D) (hf : Dir P m r f i D) (hc : ContDiff ℝ 1 f) :
    ‖correct a m R b f i x - f x‖ ≤ R * D * size (P.g x) ^ m := by
  rw [correct, step_err _ _ _ hc]
  apply av_bound
  intro t ht
  apply av_bound
  intro θ _
  have hz : ‖(t:ℂ) * u θ‖ ≤ 1 := by simp [u_norm,abs_of_nonneg ht.1,ht.2]
  rw [mode_cv, norm_mul, RCLike.norm_conj,u_norm,one_mul,mul_left_comm _ (R:ℂ),
    norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg hs.hr,mul_assoc]
  exact mul_le_mul_of_nonneg_left (dir_int' hP hs hx i hD hf hz) hs.hr

lemma cor_cr (hP : Adapt P ε b) (hs : Scale P m a R r) (hc : ContDiff ℝ 1 f)
    (x : V d) (i j : Fin d) :
    cr (correct a m R b f i) x (e j) =
      bd a (drift m R (b i)) f x (mode R i) (e j) +
      2 * a * M a (drift m R (b i)) f x (mode R i) (e j) -
      a * cr (b i) x (e j) * M a (drift m R (b i)) f x (mode R i) (e i) := by
  have h : ContDiff ℝ 1 (drift m R (b i)) := contDiff_const.mul (hP.smooth _)
  have eq : M a (drift m R (b i)) f x (mode R i) (mode R i) =
      (R : ℂ) * M a (drift m R (b i)) f x (mode R i) (e i) := by
    unfold M
    simp_rw [mode_cv, mul_left_comm (K _ _ _) (R:ℂ), J_mul]
  rw [correct,step_cr _ h _ hc,eq]
  have he : cr (drift m R (b i)) x (e j) =
      (m:ℂ)*R * cr (b i) x (e j) := cr_mul_left ((hP.smooth i).differentiable one_ne_zero x) _ _
  rw [he]
  have ha : (m:ℂ)*R^2 = a := by exact_mod_cast hs.eq
  linear_combination -(cr (b i) x (e j) * M a (drift m R (b i)) f x (mode R i) (e i)) * ha

def beta (a : ℝ) := Real.exp (-(a/4))
def rate (a : ℝ) := 2*a + 2
lemma bp (a : ℝ) : 0 < beta a := Real.exp_pos _
lemma bu {a : ℝ} (ha : 0 ≤ a) : beta a ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

lemma cor_diag (hP : Adapt P ε b) (hs : Scale P m a R r) (he : a * ε ≤ beta a)
    (hc : ContDiff ℝ 1 f) (hD : 0 ≤ D) (hf : Dir P m r f i D) :
    Dir P m (r-R) (correct a m R b f i) i (2*beta a*D) := by
  intro x hx
  have hl := hP.diag i x ((hx.trans (sub_le_self _ hs.hr)).trans hs.sub) i
  rw [if_pos rfl] at hl
  let U := M a (drift m R (b i)) f x (mode R i) (e i)
  let T := bd a (drift m R (b i)) f x (mode R i) (e i)
  have h1 : ‖T‖ ≤ beta a * D * size (P.g x) ^ m := bd_norm hP hs hx i hD hf
  have h2 : ‖U‖ ≤ D * size (P.g x) ^ m := M_norm hP hs hx i hD hf
  have h3 : ‖(a:ℂ) * (cr (b i) x (e i) - 2)‖ ≤ beta a := by
    rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg hs.an]
    exact (mul_le_mul_of_nonneg_left hl hs.an).trans he
  rw [cor_cr hP hs hc]
  change ‖T + 2 * ↑a * U - ↑a * cr (b i) x (e i) * U‖ ≤ _
  rw [show T + 2 * ↑a * U - ↑a * cr (b i) x (e i) * U =
    T - ↑a * (cr (b i) x (e i) - 2) * U by ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  exact (add_le_add h1 (mul_le_mul h3 h2 (norm_nonneg _) (bp _).le)).trans_eq (by ring)

lemma cor_off (hP : Adapt P ε b) (hs : Scale P m a R r) (he : a * ε ≤ beta a)
    (hc : ContDiff ℝ 1 f) (hD : 0 ≤ D) (hf : Dir P m r f i D)
    {F : ℝ} (hne : j ≠ i) (hF : 0 ≤ F) (hg : Dir P m r f j F) :
    Dir P m (r-R) (correct a m R b f i) j ((2*a+1)*F + beta a*D) := by
  intro x hx
  have hl := hP.diag i x ((hx.trans (sub_le_self _ hs.hr)).trans hs.sub) j
  rw [if_neg hne,sub_zero] at hl
  have h3 : ‖(a:ℂ) * cr (b i) x (e j)‖ ≤ beta a := by
    rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg hs.an]
    exact (mul_le_mul_of_nonneg_left hl hs.an).trans he
  have h1 := (bd_norm hP hs hx i hF hg).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hF (bu hs.an)) (pow_nonneg (sn P _) _))
  have h2 := M_norm hP hs hx i hF hg
  rw [cor_cr hP hs hc]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul (2 * (a:ℂ)),norm_mul (2:ℂ),norm_ofNat,norm_real,Real.norm_eq_abs,
    abs_of_nonneg hs.an,norm_mul]
  exact (add_le_add (add_le_add h1 (mul_le_mul_of_nonneg_left h2
    (mul_nonneg (by norm_num) hs.an))) (mul_le_mul h3 (M_norm hP hs hx i hD hf)
      (norm_nonneg _) (bp _).le)).trans_eq (by ring)

lemma Dir.mono {D' : ℝ} (hf : Dir P m r f i D) (hl : D ≤ D') : Dir P m r f i D' :=
  fun y hy => (hf y hy).trans (mul_le_mul_of_nonneg_right hl (pow_nonneg (sn P _) _))

lemma rate_ge (ha : 0 ≤ a) : 2 ≤ rate a := by unfold rate; linarith

end Peak
end

noncomputable section
namespace Peak
open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology Classical
variable {k d : ℕ} {Y : Set (HSpace k)} {E : Type} [TopologicalSpace E] {q : E → Y}
  {P : Patch d q} {a R : ℝ} {m : ℕ} {b : Fin d → V d → ℂ} {ε D r : ℝ} {f : V d → ℂ}

lemma Scale.bound (hs : Scale P m a R r) (n : ℕ) :
    Scale P m a R (r - n * R) := {hs with
      sub := (sub_le_self _ (mul_nonneg (Nat.cast_nonneg n) hs.hr)).trans hs.sub }

lemma rate_pos (ha : 0 ≤ a) : 0 < rate a := lt_of_lt_of_le (by norm_num) (rate_ge ha)

lemma swept (hP : Adapt P ε b) (hs : Scale P m a R r) (he : a * ε ≤ beta a)
    (hc : ContDiff ℝ 1 f) (hD : 0 ≤ D) (hf : Control P.g r m f D) (s : Finset (Fin d)) :
    ∃ h : V d → ℂ, ContDiff ℝ 1 h ∧
      (∀ i, Dir P m (r-s.card*R) h i (rate a ^ s.card * D)) ∧
      (∀ i ∈ s, Dir P m (r-s.card*R) h i (2*beta a*(rate a ^ s.card * D))) ∧
      ∀ x, ‖x‖ ≤ r-s.card*R → ‖h x - f x‖ ≤ R * (rate a ^ s.card * D) * size (P.g x) ^ m := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, sub_zero, pow_zero, one_mul]
    refine ⟨f,hc,fun i x hx => hf _ hx i,fun i hi => False.elim (by simp at hi),?_⟩
    intro x _
    rw [sub_self,norm_zero]
    exact mul_nonneg (mul_nonneg hs.hr hD) (pow_nonneg (sn P x) _)
  | @insert i s hi ih =>
    obtain ⟨g,hg,full,done,err⟩ := ih
    let T := rate a ^ s.card * D
    have ht : 0 ≤ T := mul_nonneg (pow_nonneg (rate_pos hs.an).le _) hD
    have h2 := rate_ge hs.an
    have hn := hs.bound s.card
    have hdiag := cor_diag hP hn he hg ht (full i)
    have hp := bp a
    have hu := bu hs.an
    have hl : 2*T ≤ rate a*T := mul_le_mul_of_nonneg_right h2 ht
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,add_mul,one_mul,
      ← sub_sub,pow_succ',mul_assoc]
    refine ⟨correct a m R b g i,cor_smooth hP hg _ _ _ _,?_,?_,?_⟩

    · intro j
      by_cases hji : j = i
      · subst j
        exact hdiag.mono (mul_le_mul_of_nonneg_right (by linarith) ht)
      exact (cor_off hP hn he hg ht (full i) hji ht (full j)).mono
        (by change (2*a+1)*T + beta a*T ≤ rate a*T
            unfold rate
            linarith [mul_le_of_le_one_left ht hu])
    · intro j hj
      rcases Finset.mem_insert.mp hj with hji|hj
      · subst j
        exact hdiag.mono (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      have hji : j ≠ i := by rintro rfl; contradiction
      have hq : 0 ≤ 2 * beta a * T := by positivity
      exact (cor_off hP hn he hg ht (full i) hji hq (done j hj)).mono
        (by change (2*a+1)*(2*beta a*T) + beta a*T ≤ 2*beta a*(rate a*T)
            unfold rate
            linarith [mul_nonneg hp.le ht])
    · intro x hx
      have e1 := cor_err hP hn hx ht (full i) hg
      have e2 := err x (hx.trans (sub_le_self _ hs.hr))
      apply (norm_sub_le_norm_sub_add_norm_sub _ (g x) _).trans
      refine (add_le_add e1 e2).trans ?_
      rw [← add_mul,← mul_add]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hs.hr)
        (pow_nonneg (sn P x) _)

lemma repeat_gain (hP : Adapt P ε b) (hs : Scale P m a R r) (he : a * ε ≤ beta a)
    (hsmall : 2*beta a * rate a ^ d ≤ 1/2)
    (hc : ContDiff ℝ 1 f) (hD : 0 ≤ D) (hf : Control P.g r m f D) (n : ℕ) :
    ∃ h : V d → ℂ, ContDiff ℝ 1 h ∧
      Control P.g (r - ↑(n*d) * R) m h ((1/2:ℝ)^n * D) ∧
      ∀ x, ‖x‖ ≤ r - ↑(n*d) * R →
        ‖h x - f x‖ ≤ n * R * rate a ^ d * D * size (P.g x) ^ m := by
  induction n with
  | zero => exact ⟨f,hc,by simpa,by simp⟩
  | succ n ih =>
    obtain ⟨g,hg,hg',herr⟩ := ih
    have hp : 0 ≤ (1/2:ℝ)^n * D := by positivity
    have hl : (1/2:ℝ)^n * D ≤ D :=
      mul_le_of_le_one_left hD (pow_le_one₀ (by norm_num) (by norm_num))
    obtain ⟨h,hh,_,done,err⟩ := swept hP (hs.bound (n*d)) he hg hp hg' Finset.univ
    simp only [Finset.card_univ,Fintype.card_fin] at done err
    rw [Nat.succ_mul,Nat.cast_add,add_mul,← sub_sub]
    refine ⟨h,hh,?_,?_⟩
    · intro x hx i
      refine ((done i (Finset.mem_univ i)).mono ?_) x hx
      rw [← mul_assoc, pow_succ',mul_assoc (1/2:ℝ)]
      exact mul_le_mul_of_nonneg_right hsmall hp
    · intro x hx
      have hR := hs.hr
      have e2 := herr x (hx.trans (sub_le_self _ (by positivity)))
      have hb := rate_pos hs.an
      apply (norm_sub_le_norm_sub_add_norm_sub _ (g x) _).trans
      refine (add_le_add (err x hx) e2).trans ?_
      rw [← add_mul,Nat.cast_succ]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (sn P _) _)
      have H := mul_le_mul_of_nonneg_left hl (show 0 ≤ R * rate a ^ d by positivity)
      linarith

lemma choose_a (d : ℕ) : ∃ a, 0 < a ∧ 2 * beta a * rate a ^ d ≤ 1/2 := by
  obtain ⟨x,hx,h⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).eventually_lt_const
      (show (0:ℝ) < 1 / (4 * 10^d) by positivity))).exists
  refine ⟨4*x,by linarith,?_⟩
  have hr : rate (4*x) ≤ 10*x := by unfold rate; linarith
  have hb : beta (4*x) = Real.exp (-x) := by unfold beta; congr 2; ring
  rw [hb]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (rate_pos (show 0 ≤ 4*x by linarith)).le hr d) (by positivity : 0 ≤ 2 * Real.exp (-x))).trans
  rw [mul_pow]
  linarith [(lt_div_iff₀ (by positivity : (0:ℝ)<4*10^d)).mp h]

lemma radii (P : Patch d q) (ha : 0 < a) (n : ℕ) {η : ℝ} (he : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∃ R, Scale P m a R P.ρ ∧
      P.ρ/2 ≤ P.ρ - ↑(n*d) * R ∧ n * R * rate a ^ d ≤ η := by
  let R (m : ℕ) := Real.sqrt (a / (m:ℝ))
  have hR : Tendsto R atTop (𝓝 0) := by
    simpa [R] using (tendsto_const_nhds (x := a) |>.div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))).sqrt
  have h1 : Tendsto (fun m => ↑(n*d) * R m) atTop (𝓝 0) := by
    simpa using hR.const_mul ((n*d : ℕ) : ℝ)
  have h2 : Tendsto (fun m => n * R m * rate a ^ d) atTop (𝓝 0) := by
    simpa using (hR.const_mul (n:ℝ)).mul_const (rate a ^ d)
  filter_upwards [eventually_gt_atTop 0,hR.eventually_lt_const P.pos,
    h1.eventually_lt_const (half_pos P.pos),h2.eventually_lt_const he] with m hm hR' hu hv
  refine ⟨R m,⟨?_,Real.sqrt_nonneg _,hR'.le,le_rfl⟩,by linarith,hv.le⟩
  unfold R
  rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ (by positivity)]
end Peak
end

noncomputable section
namespace Peak
open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology Classical
variable {k d : ℕ} {Y : Set (HSpace k)} {E : Type} [TopologicalSpace E] {q : E → Y}
  {P : Patch d q} {a : ℝ} {b : Fin d → V d → ℂ} {ε : ℝ}

lemma cutoff (P : Patch d q) {f : V d → ℂ} (hc : ContDiffOn ℝ 1 f P.r.source) :
    ∃ F, ContDiff ℝ 1 F ∧ ∀ x, ‖x‖ ≤ P.ρ → F =ᶠ[𝓝 x] f := by
  let c : ContDiffBump (0:ℂ) := ⟨3*P.ρ/2,2*P.ρ,by linarith [P.pos],by linarith [P.pos]⟩
  let w (x : V d) := ∏ i, c (x i)
  have hw : ContDiff ℝ 1 w := by
    apply contDiff_prod
    intro i _
    exact (c.contDiff (n := 1)).comp (contDiff_apply ℝ ℂ i)
  have he (x : V d) (hx : 2*P.ρ < ‖x‖) : w x = 0 := by
    have hn : ¬ ‖x‖ ≤ 2*P.ρ := not_le.mpr hx
    rw [pi_norm_le_iff_of_nonneg (by linarith [P.pos])] at hn
    obtain ⟨i,hi⟩ := not_forall.mp hn
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact c.zero_of_le_dist (by rw [dist_zero_right]; exact (not_le.mp hi).le)
  refine ⟨fun x => w x • f x, contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro x
    by_cases h : x ∈ closedBall 0 (2*P.ρ)
    · exact hw.contDiffAt.smul (hc.contDiffAt (P.r.open_source.mem_nhds (P.ins h)))
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds h] with y hy
    have hy' : 2*P.ρ < ‖y‖ := by simpa [mem_closedBall] using hy
    rw [he y hy',zero_smul]
  intro x hx
  have h : ‖x‖ < 3*P.ρ/2 := by linarith [P.pos]
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h)] with y hy
  have hw' : w y = 1 := by
    apply Finset.prod_eq_one
    intro i _
    apply c.one_of_mem_closedBall
    rw [mem_closedBall,dist_zero_right]
    exact (norm_le_pi_norm _ _).trans (le_of_lt hy)
  rw [hw',one_smul]

lemma local_gain (hP : Adapt P ε b) (ha : 0 < a) (he : a * ε ≤ beta a)
    (hsmall : 2*beta a * rate a ^ d ≤ 1/2) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m in atTop, LocalGain P m η := by
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).eventually_lt_const hη).exists
  filter_upwards [radii P ha n hη] with m hm
  obtain ⟨R,hs,hsub,hR⟩ := hm
  intro f D hD hc hf
  obtain ⟨F,hF,hagree⟩ := cutoff P hc
  have hf' : Control P.g P.ρ m F D := by
    intro x hx i
    unfold cr
    rw [(hagree x hx).fderiv_eq]
    exact hf x hx i
  obtain ⟨g,hg,small,close⟩ := repeat_gain hP hs he hsmall hF hD hf' n
  refine ⟨g,hg,?_,?_⟩
  · intro x hx j
    exact (small _ (hx.trans hsub) j).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn.le hD)
        (pow_nonneg (sn P _) _))
  intro x hx
  rw [← (hagree x (hx.trans (half_le_self P.pos.le))).self_of_nhds]
  exact (close _ (hx.trans hsub)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hR hD)
      (pow_nonneg (sn P _) _))

end Peak
end

noncomputable section
namespace Peak
open OMA.S_wp_hodge_conjecture Set Topology Filter Metric
open scoped Classical BigOperators

variable {d m : ℕ} {x : HChartSpace d} {f : HChartSpace d → ℂ}

lemma extend_near (hf : ContDiffAt ℝ m f x) :
    ∃ G, ContDiff ℝ m G ∧ G =ᶠ[𝓝 x] f := by
  let e : HChartSpace d ≃L[ℝ] EuclideanSpace ℂ (Fin d) :=
    (WithLp.linearEquiv 2 ℝ (HChartSpace d)).symm.toContinuousLinearEquiv
  have hs := hf.eventually (by simp)
  have hs' : ∀ᶠ y in 𝓝 (e x), ContDiffAt ℝ m f (e.symm y) := by
    have ht : ContinuousAt e.symm (e x) := e.symm.continuous.continuousAt
    exact ht.eventually (by rw [e.symm_apply_apply]; exact hs)
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp hs'
  let c : ContDiffBump (e x) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let G := fun y => c (e y) • f y
  refine ⟨G,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro y
    by_cases h : e y ∈ closedBall (e x) r
    · have hy : ContDiffAt ℝ m f (e.symm (e y)) := hb h
      rw [e.symm_apply_apply] at hy
      have hce : ContDiff ℝ m (fun z => c (e z)) :=
        (c.contDiff (n := (m : ℕ∞))).comp e.contDiff
      exact hce.contDiffAt.smul hy
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_closedBall.isOpen_compl.preimage e.continuous).mem_nhds h] with z hz
    exact (congrArg (· • f z) (c.zero_of_le_dist (not_le.mp (mt mem_closedBall.mpr hz)).le)).trans
      (zero_smul ℝ _)
  filter_upwards [e.continuous.continuousAt.eventually c.eventuallyEq_one] with z hz
  exact (congrArg (· • f z) (show c (e z) = 1 from hz)).trans (one_smul ℝ _)

end Peak
end

noncomputable section
namespace Peak
open OMA.S_wp_hodge_conjecture Set Topology Filter Metric Complex
open scoped Classical BigOperators

variable {d : ℕ} {x : HChartSpace d} {f G : HChartSpace d → ℂ} {R : ℝ}

def cInt (R : ℝ) (G : HChartSpace d → ℂ) (v x : HChartSpace d) (t : ℝ) :=
  let z := circleMap 0 R (2 * Real.pi * t)
  (z * I) * ((1 / z^2) * G (x + z • v))

def dInt (R : ℝ) (G : HChartSpace d → ℂ) (v x : HChartSpace d) :=
  (2 * (Real.pi : ℂ) * I)⁻¹ * ((2 * Real.pi : ℝ) • av (cInt R G v x))

lemma cInt_smooth {m : ℕ} (hR : 0 < R) (hG : ContDiff ℝ m G) (v : HChartSpace d) :
    ContDiff ℝ m (Function.uncurry (cInt R G v)) := by
  have hc : ContDiff ℝ m (fun t : HChartSpace d × ℝ => circleMap 0 R (2 * Real.pi * t.2)) :=
    (contDiff_circleMap _ _).comp (by fun_prop : ContDiff ℝ m
      (fun t : HChartSpace d × ℝ => 2 * Real.pi * t.2))
  have hn (t : HChartSpace d × ℝ) : circleMap 0 R (2 * Real.pi * t.2) ≠ 0 :=
    circleMap_ne_center hR.ne'
  unfold Function.uncurry cInt
  dsimp only
  simp only [one_div]
  apply ContDiff.mul (hc.mul contDiff_const)
  apply ContDiff.mul ((hc.pow 2).inv fun t => pow_ne_zero _ (hn t))
  exact hG.comp (contDiff_fst.add (hc.smul contDiff_const))

lemma dInt_eq (v : HChartSpace d) (hR : 0 < R)
    (hd : ∀ z ∈ closedBall (0:ℂ) R, DifferentiableAt ℂ G (x + z • v)) :
    dInt R G v x = fderiv ℂ G x v := by
  let c := fun z : ℂ => x + z • v
  have h0 : c 0 = x := by simp [c]
  have h1 : HasDerivAt c v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (𝕜 := ℂ) 0).smul_const v).const_add x)
  have h2 : DifferentiableOn ℂ (G ∘ c) (closedBall 0 R) :=
    fun z hz => ((hd z hz).comp z (by unfold c; fun_prop)).differentiableWithinAt
  have h3 := h2.deriv_eq_smul_circleIntegral hR
  have hG : DifferentiableAt ℂ G (c 0) := hd _ (mem_closedBall_self hR.le)
  rw [(hG.hasFDerivAt.comp_hasDerivAt _ h1).deriv,h0] at h3
  let F := fun θ => deriv (circleMap 0 R) θ •
    ((1 / (circleMap 0 R θ - 0)^2) • (G ∘ c) (circleMap 0 R θ))
  have hF : av (cInt R G v x) = (2 * Real.pi : ℝ)⁻¹ • ((2 * (Real.pi : ℂ) * I) • fderiv ℂ G x v) := by
    rw [← h3,circleIntegral]
    have he : cInt R G v x = fun t => F (2 * Real.pi * t) := by
      funext t
      simp only [F,cInt,deriv_circleMap,smul_eq_mul,sub_zero,c,Function.comp_apply]
    rw [he,av,intervalIntegral.integral_comp_mul_left F Real.two_pi_pos.ne',mul_zero,mul_one]
  have hp : 2 * (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast Real.two_pi_pos.ne') I_ne_zero
  rw [dInt,hF,smul_inv_smul₀ Real.two_pi_pos.ne',smul_eq_mul,inv_mul_cancel_left₀ hp]

end Peak
end

noncomputable section
namespace Peak
open OMA.S_wp_hodge_conjecture Set Topology Filter Metric Complex
open scoped Classical BigOperators

variable {d m : ℕ} {x : HChartSpace d} {f : HChartSpace d → ℂ}

lemma dInt_near (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y)
    (hc : ContDiffAt ℝ m f x) (v : HChartSpace d) :
    ∃ R > 0, ∃ G, ContDiff ℝ m G ∧ (fun y => fderiv ℂ f y v) =ᶠ[𝓝 x] dInt R G v := by
  obtain ⟨G,hG,he⟩ := extend_near hc
  have hd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ G y := by
    filter_upwards [h,he.eventuallyEq_nhds] with y hy he'
    exact hy.congr_of_eventuallyEq he'
  have ht : Continuous (fun w : HChartSpace d × ℂ => w.1 + w.2 • v) := by fun_prop
  have h' : ∀ᶠ w : HChartSpace d × ℂ in 𝓝 (x,0), DifferentiableAt ℂ G (w.1 + w.2 • v) :=
    ht.continuousAt.eventually (by simpa)
  obtain ⟨R,hR,hb⟩ := nhds_basis_closedBall.mem_iff.mp h'
  refine ⟨R,hR,G,hG,?_⟩
  filter_upwards [closedBall_mem_nhds x hR,he.eventuallyEq_nhds] with y hy he'
  rw [← he'.fderiv_eq]
  exact (dInt_eq v hR (fun z hz => hb (mem_closedBall.mpr
    (show dist (y,z) (x,(0:ℂ)) ≤ R from max_le (mem_closedBall.mp hy) (mem_closedBall.mp hz))))).symm

lemma hol_ct (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) :
    ContDiffAt ℝ 1 f x := by
  obtain ⟨U,hu,ho,hx⟩ := _root_.mem_nhds_iff.mp h
  apply contDiffAt_one_iff.mpr
  refine ⟨fun y => (fderiv ℂ f y).restrictScalars ℝ,U,ho.mem_nhds hx,?_,
    fun y hy => (show DifferentiableAt ℂ f y from hu hy).hasFDerivAt.restrictScalars ℝ⟩
  intro y hy
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_clm_apply.mpr
  intro v
  have hc : ContDiffAt ℝ (0 : ℕ) f y :=
    contDiffAt_zero.mpr ⟨U,ho.mem_nhds hy,fun z hz =>
      (show DifferentiableAt ℂ f z from hu hz).continuousAt.continuousWithinAt⟩
  obtain ⟨R,hR,G,hG,he⟩ := dInt_near (mem_of_superset (ho.mem_nhds hy) hu) hc v
  have ha := continuous_av (f := cInt R G v) (cInt_smooth hR hG v).continuous
  have ht : Continuous (dInt R G v) :=
    by unfold dInt; fun_prop
  exact ht.continuousAt.congr he.symm

lemma hol_dg (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y) (v : HChartSpace d) :
    ContDiffAt ℝ 1 (fun y => fderiv ℂ f y v) x := by
  obtain ⟨R,hR,G,hG,he⟩ := dInt_near (m := 1) h (hol_ct h) v
  have ha := (av_smooth (f := cInt R G v) (cInt_smooth hR hG v)).1
  have ht : ContDiff ℝ 1 (dInt R G v) := by unfold dInt; fun_prop
  exact ht.contDiffAt.congr_of_eventuallyEq he

lemma hol_vec {ι : Type} [Fintype ι] {g : HChartSpace d → ι → ℂ}
    (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ g y) (v : HChartSpace d) :
    ContDiffAt ℝ 1 g x ∧ ContDiffAt ℝ 1 (fun y => fderiv ℂ g y v) x := by
  have hi (i : ι) : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ (fun w => g w i) y :=
    h.mono fun _ hy => differentiableAt_pi.mp hy _
  refine ⟨contDiffAt_pi.mpr (fun i => hol_ct (hi i)),contDiffAt_pi.mpr ?_⟩
  intro i
  apply (hol_dg (hi i) v).congr_of_eventuallyEq
  filter_upwards [h] with y hy
  rw [fderiv_pi (differentiableAt_pi.mp hy)]
  rfl

end Peak
end

noncomputable section
namespace Peak
open OMA.S_wp_hodge_conjecture Set Topology Filter Metric Complex
open scoped Classical BigOperators ComplexConjugate

variable {d : ℕ} {ι : Type} [Fintype ι] {g h : HChartSpace d → ι → ℂ} {x : HChartSpace d}

lemma hc_smooth (hg : ContDiffAt ℝ 1 g x) (hh : ContDiffAt ℝ 1 h x) :
    ContDiffAt ℝ 1 (fun z => hc (g z) (h z)) x := by
  unfold hc
  apply ContDiffAt.sum
  intro i _
  have hs : ContDiffAt ℝ 1 (fun z => star (g z i)) x :=
    (conjCLE.contDiff.contDiffAt).comp x (contDiffAt_pi.mp hg i)
  exact hs.mul (contDiffAt_pi.mp hh i)

lemma hc_der (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) (v : HChartSpace d) :
    fderiv ℝ (fun z => hc (g z) (h z)) x v =
    hc (fderiv ℝ g x v) (h x) + hc (g x) (fderiv ℝ h x v) := by
  let P (i : ι) : (ι → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj i
  have hg' (i) := conjCLE.toContinuousLinearMap.hasFDerivAt.comp x
    ((P i).hasFDerivAt.comp x hg.hasFDerivAt)
  have hh' (i) := (P i).hasFDerivAt.comp x hh.hasFDerivAt
  let A := fun i z => star (g z i) * h z i
  have hA (i) (_ : i ∈ Finset.univ) : DifferentiableAt ℝ (A i) x :=
    ((hg' i).mul (hh' i)).differentiableAt
  rw [show (fun z => hc (g z) (h z)) = (fun z => ∑ i, A i z) from rfl,
    fderiv_fun_sum hA,sum_apply]
  unfold hc
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have he := DFunLike.congr_fun ((hg' i).mul (hh' i)).fderiv v
  exact he.trans (show star (g x i) * fderiv ℝ h x v i + h x i * star (fderiv ℝ g x v i) = _
    by rw [add_comm,mul_comm (h x i)])

lemma hc_zero_left (x : ι → ℂ) : hc 0 x = 0 := by simp [hc]

lemma hc_star (x y : ι → ℂ) : hc x y = conj (hc y x) := by
  simp only [hc,map_sum,map_mul,star_def,starRingEnd_self_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma hc_diff_holo (hg : DifferentiableAt ℂ g x) (v : HChartSpace d) :
    fderiv ℝ (fun z => hc (g z) (g z)) x v =
      conj (hc (g x) (fderiv ℂ g x v)) + hc (g x) (fderiv ℂ g x v) := by
  rw [hc_der (hg.restrictScalars ℝ) (hg.restrictScalars ℝ),
    (hg.hasFDerivAt.restrictScalars ℝ).fderiv,hc_star _ (g x)]
  rfl

end Peak
end

noncomputable section
namespace Peak
open OMA.S_wp_hodge_conjecture Set Topology Filter Metric Complex
open scoped Classical BigOperators ComplexConjugate

variable {d k : ℕ} {Y : Set (HSpace k)} {E : Type} [TopologicalSpace E]
  {q : E → Y} {r : OpenPartialHomeomorph (HChartSpace d) E}
  {g : HChartSpace d → Fin (k+1) → ℂ} {x : HChartSpace d}

lemma UnitChart.holo (h : UnitChart q r g) (hx : x ∈ r.source) :
    DifferentiableAt ℂ g x :=
  (h.hol.2.1 x hx).differentiableAt (r.open_source.mem_nhds hx)

lemma UnitChart.holo_near (h : UnitChart q r g) (hx : x ∈ r.source) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ g y :=
  (r.open_source.eventually_mem hx).mono (fun _ hy => h.holo hy)

lemma UnitChart.normal_der (h : UnitChart q r g) (hx : x ∈ r.source) (v : HChartSpace d) :
    hc (g 0) (fderiv ℂ g x v) = 0 := by
  let A : (Fin (k+1) → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := hc (g 0)
      map_add' := fun u v => by simp [hc,mul_add,Finset.sum_add_distrib]
      map_smul' := fun c y => hc_right _ _ c }
  have he : A.toContinuousLinearMap ∘ g =ᶠ[𝓝 x] (fun _ => (1:ℂ)) :=
    (r.open_source.eventually_mem hx).mono fun y hy => h.norm y hy
  have hd := he.fderiv_eq (𝕜 := ℂ)
  rw [(A.toContinuousLinearMap.hasFDerivAt.comp x (h.holo hx).hasFDerivAt).fderiv,
    (hasFDerivAt_const (𝕜 := ℂ) (1:ℂ) x).fderiv] at hd
  exact DFunLike.congr_fun hd v

def field (g : HChartSpace d → Fin (k+1) → ℂ) (i : Fin d) (x : HChartSpace d) :=
  hc (g x - g 0) (fderiv ℂ g x (Pi.single i 1)) * (hc (g x) (g x))⁻¹

lemma UnitChart.field_eq (h : UnitChart q r g) (hx : x ∈ r.source) (i : Fin d) :
    field g i x = hc (g x) (fderiv ℂ g x (Pi.single i 1)) / hc (g x) (g x) := by
  have hs (a b c : Fin (k+1) → ℂ) : hc (a-b) c = hc a c - hc b c := by
    simp only [hc,Pi.sub_apply,star_sub,sub_mul,Finset.sum_sub_distrib]
  rw [field,hs,h.normal_der hx,sub_zero,div_eq_mul_inv]

lemma UnitChart.field_smooth (h : UnitChart q r g) (i : Fin d) :
    ContDiffAt ℝ 1 (field g i) 0 := by
  obtain ⟨hg,hd⟩ := hol_vec (h.holo_near h.zero) (Pi.single i 1)
  exact (hc_smooth (hg.sub contDiffAt_const) hd).mul
    ((hc_smooth hg hg).inv ((h.norm _ h.zero).trans_ne one_ne_zero))

lemma UnitChart.field_der (h : UnitChart q r g) (i : Fin d) (v : HChartSpace d) :
    fderiv ℝ (field g i) 0 v = hc (fderiv ℂ g 0 v) (fderiv ℂ g 0 (Pi.single i 1)) := by
  obtain ⟨hg,hd⟩ := hol_vec (h.holo_near h.zero) (Pi.single i 1)
  have h1 := (hc_smooth (hg.sub (contDiffAt_const (c := g 0))) hd).differentiableAt one_ne_zero
  have h2 := (hc_smooth hg hg).differentiableAt one_ne_zero
  have h3 := h2.inv ((h.norm _ h.zero).trans_ne one_ne_zero)
  unfold field
  erw [fderiv_fun_mul h1 h3]
  simp only [add_apply,smul_apply,smul_eq_mul,
    Pi.inv_apply,sub_self,hc_zero_left,zero_mul,zero_add,h.norm _ h.zero,inv_one,one_mul]
  rw [hc_der ((hg.sub (contDiffAt_const (c := g 0))).differentiableAt one_ne_zero) (hd.differentiableAt one_ne_zero)]
  simp only [sub_self,hc_zero_left,add_zero]
  rw [fderiv_sub_const,(h.holo h.zero).hasFDerivAt.restrictScalars ℝ |>.fderiv]
  rfl

end Peak
end

noncomputable section
namespace Peak
open OMA.S_wp_hodge_conjecture Set Topology Filter Metric Complex
open scoped Classical BigOperators ComplexConjugate

variable {d k : ℕ} {Y : Set (HSpace k)} {E : Type} [TopologicalSpace E]
  {q : E → Y} {r : OpenPartialHomeomorph (HChartSpace d) E}
  {g : HChartSpace d → Fin (k+1) → ℂ} {ε : ℝ}

lemma UnitChart.field_at (h : UnitChart q r g) (i : Fin d) (v : HChartSpace d) :
    fderiv ℝ (field g i) 0 v = conj (v i) := by
  rw [h.field_der,hc_star]
  let a := fderiv ℂ g 0 (Pi.single i 1)
  let A : (Fin (k+1) → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := hc a
      map_add' := fun u v => by simp [hc,mul_add,Finset.sum_add_distrib]
      map_smul' := fun c y => hc_right _ _ c }
  apply congrArg conj
  change A (fderiv ℂ g 0 v) = _
  have hv : v = ∑ j, v j • Pi.single j (1 : ℂ) := by
    ext l
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [hv,map_sum,map_sum]
  simp only [map_smul,smul_eq_mul]
  have he (j) : A (fderiv ℂ g 0 (Pi.single j 1)) = if i=j then 1 else 0 := h.orth i j
  simp [he]

lemma UnitChart.field_small (h : UnitChart q r g) (i : Fin d) (hε : 0 < ε) :
    ∃ b : HChartSpace d → ℂ, ContDiff ℝ 1 b ∧
      ∀ᶠ x in 𝓝 (0 : HChartSpace d), b x = field g i x ∧
        ‖fderiv ℝ b x‖ ≤ 3/2 ∧
        ∀ j : Fin d, ‖cr b x (Pi.single j 1) - (if j=i then (2:ℂ) else 0)‖ ≤ ε := by
  obtain ⟨b,hb,he⟩ := extend_near (m := 1) (h.field_smooth i)
  have hd (v : HChartSpace d) : fderiv ℝ b 0 v = conj (v i) := by
    rw [he.fderiv_eq,h.field_at]
  have hb' : ‖fderiv ℝ b 0‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [hd,norm_conj,one_mul]
    exact norm_le_pi_norm v i
  have hc (j : Fin d) : cr b 0 (Pi.single j 1) = (if j=i then (2:ℂ) else 0) := by
    rw [cr,hd,hd,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    by_cases he' : i = j
    · subst j
      simp [show I * -I = 1 by rw [mul_neg,I_mul_I,neg_neg]]
      norm_num
    simp [he',Ne.symm he']
  have hd' := (hb.continuous_fderiv one_ne_zero).norm.continuousAt.eventually
    (gt_mem_nhds (show ‖fderiv ℝ b 0‖ < 3/2 by linarith))
  refine ⟨b,hb,?_⟩
  have hj (j : Fin d) : ∀ᶠ x in 𝓝 (0 : HChartSpace d),
      ‖cr b x (Pi.single j 1) - (if j=i then (2:ℂ) else 0)‖ ≤ ε := by
    rw [← hc]
    exact (Metric.tendsto_nhds.mp (cr_cont hb (Pi.single j 1)).continuousAt ε hε).mono
      (fun _ hx => (dist_eq_norm ..).symm.trans_le hx.le)
  filter_upwards [he,hd',eventually_all.mpr hj] with x h1 h2 h3
  exact ⟨h1,le_of_lt h2,h3⟩

end Peak
end

noncomputable section
namespace Peak
open OMA.S_wp_hodge_conjecture Set Topology Filter Metric Complex
open scoped Classical BigOperators ComplexConjugate

variable {d k : ℕ} {Y : Set (HSpace k)} {E : Type} [TopologicalSpace E]
  {q : E → Y} {r : OpenPartialHomeomorph (HChartSpace d) E}
  {g : HChartSpace d → Fin (k+1) → ℂ} {x : HChartSpace d}

lemma ray_square {y : ℝ → HChartSpace d} {v : HChartSpace d} {t : ℝ}
    (hy : HasDerivAt y v t) (h : DifferentiableAt ℂ g (y t)) :
    HasDerivAt (fun s => size (g (y s)) ^ 2)
      (2 * (hc (g (y t)) (fderiv ℂ g (y t) v)).re) t := by
  have hr := h.restrictScalars ℝ
  have hf : DifferentiableAt ℝ (fun z => hc (g z) (g z)) (y t) := by
    unfold hc
    apply DifferentiableAt.fun_sum
    intro i _
    have hv := differentiableAt_pi.mp hr i
    exact ((conjCLE.differentiableAt.comp _ hv).mul hv)
  have ha := reCLM.hasFDerivAt.comp_hasDerivAt t (hf.hasFDerivAt.comp_hasDerivAt t hy)
  simp only [Function.comp_def,reCLM_apply,hc_re,hc_diff_holo h,add_re,conj_re,← two_mul] at ha
  exact ha

lemma slope_id (a z : ℂ) (s : ℝ) :
    (2 * (z * a).re / s) / 2 = (a / (s : ℂ) * z).re := by
  rw [div_mul_eq_mul_div,mul_comm a,Complex.div_ofReal_re]
  ring

lemma ray_log {y : ℝ → HChartSpace d} {i : Fin d} {z : ℂ} {t : ℝ}
    (h : UnitChart q r g) (hy : HasDerivAt y (z • Pi.single i 1) t)
    (ht : y t ∈ r.source) :
    HasDerivAt (fun s => Real.log (size (g (y s)) ^ 2) / 2)
      ((field g i (y t) * z).re) t := by
  have hp : 0 < size (g (y t)) := size_pos (h.hol.2.2 _ ht).1
  have he := ((ray_square hy (h.holo ht)).log (pow_ne_zero 2 hp.ne')).div_const 2
  rw [h.field_eq ht,hc_size,← Complex.ofReal_pow,← slope_id]
  rw [map_smul,hc_right] at he
  exact he

end Peak
end

noncomputable section
namespace Peak
open OMA.S_wp_hodge_conjecture Set Topology Filter Metric Complex
open scoped Classical BigOperators ComplexConjugate

lemma endpoint_bound {F f : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt F (f t) t)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, f t ≤ a + (3/2) * t * b) :
    F 1 ≤ F 0 + (a + (3/4)*b) := by
  let G := fun t => F t - (t * a + (3/4) * t^2 * b)
  have hg (t) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt G (f t - (a + 3/2 * t * b)) t := by
    have h := (hd t ht).sub (((hasDerivAt_id' t).mul_const a).add
      ((((hasDerivAt_id' t).pow 2).const_mul (3/4)).mul_const b))
    convert h using 1 <;> first | rfl | ring
  have ha : AntitoneOn G (Icc (0:ℝ) 1) := antitoneOn_of_hasDerivWithinAt_nonpos
    (convex_Icc 0 1) (fun t ht => (hg _ ht).continuousAt.continuousWithinAt)
    (fun t ht => (hg _ (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => sub_nonpos.mpr (hb _ (interior_subset ht)))
  have he := ha (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa [G,sub_le_iff_le_add] using he

lemma size_log_exp {u v c : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : Real.log (u^2) / 2 ≤ Real.log (v^2) / 2 + c) : u ≤ v * Real.exp c := by
  have h' : Real.log u ≤ Real.log v + c := by
    rw [Real.log_pow,Real.log_pow] at h
    norm_num at h
    linarith
  simpa only [Real.exp_add,Real.exp_log hu,Real.exp_log hv] using Real.exp_le_exp.mpr h'

variable {d : ℕ} {ρ : ℝ} {i : Fin d} {x : HChartSpace d} {z : ℂ}

lemma move_ray (hx : x ∈ closedBall 0 ρ) (hz : ‖z‖ ≤ ρ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    x + t • (z • Pi.single i 1) ∈ closedBall (0 : HChartSpace d) (2 * ρ) ∧
    ‖(x + t • (z • Pi.single i 1)) - x‖ ≤ t * ‖z‖ := by
  have h1 : ‖t • (z • (Pi.single i 1 : HChartSpace d))‖ = t * ‖z‖ := by
    rw [norm_smul,Real.norm_of_nonneg ht.1,norm_smul,Pi.norm_single,norm_one,mul_one]
  have h2 := mul_le_of_le_one_left (norm_nonneg z) ht.2
  refine ⟨mem_closedBall_zero_iff.mpr ?_,by rw [add_sub_cancel_left,h1]⟩
  exact (norm_add_le _ _).trans (by rw [h1]; linarith [mem_closedBall_zero_iff.mp hx])

lemma slope_bound {b : HChartSpace d → ℂ} (hb : ContDiff ℝ 1 b)
    (hd : ∀ y ∈ closedBall (0 : HChartSpace d) (2*ρ), ‖fderiv ℝ b y‖ ≤ 3/2)
    (hx : x ∈ closedBall 0 ρ) (hz : ‖z‖ ≤ ρ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (b (x + t • (z • Pi.single i 1)) * z).re ≤ (b x * z).re + 3/2 * t * ‖z‖^2 := by
  obtain ⟨hy,he⟩ := move_ray (i := i) hx hz ht
  have ht' : x ∈ closedBall (0 : HChartSpace d) (2*ρ) :=
    closedBall_subset_closedBall (by linarith [norm_nonneg z]) hx
  have h1 := (convex_closedBall (0 : HChartSpace d) (2*ρ)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hb.differentiable one_ne_zero y) hd ht' hy
  rw [add_comm (b x * z).re,← sub_le_iff_le_add,← Complex.sub_re,← sub_mul]
  exact (Complex.re_le_norm _).trans (by
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left he (by norm_num)))
      (norm_nonneg z)).trans ?_
    exact le_of_eq (by ring))

end Peak
end

noncomputable section
namespace Peak
open OMA.S_wp_hodge_conjecture Set Topology Filter Metric Complex
open scoped Classical BigOperators

variable {d k : ℕ} {Y : Set (HSpace k)} {E : Type} [TopologicalSpace E]
  {q : E → Y} {r : OpenPartialHomeomorph (HChartSpace d) E}
  {g : HChartSpace d → Fin (k+1) → ℂ} {x : HChartSpace d}
  {z : ℂ} {ρ ε : ℝ} {i : Fin d} {b : HChartSpace d → ℂ}

lemma UnitChart.size_growth (h : UnitChart q r g) (hb : ContDiff ℝ 1 b)
    (hr : closedBall 0 (2*ρ) ⊆ r.source)
    (hd : ∀ y ∈ closedBall (0 : HChartSpace d) (2*ρ), ‖fderiv ℝ b y‖ ≤ 3/2)
    (he : ∀ y ∈ closedBall (0 : HChartSpace d) (2*ρ), b y = field g i y)
    (hx : x ∈ closedBall 0 ρ) (hz : ‖z‖ ≤ ρ) :
    size (g (x + z • Pi.single i 1)) ≤
      size (g x) * Real.exp ((b x * z).re + (3/4)*‖z‖^2) := by
  let y := fun t : ℝ => x + t • (z • Pi.single i (1:ℂ))
  have hy (t) (ht : t ∈ Icc (0:ℝ) 1) : y t ∈ closedBall 0 (2*ρ) := (move_ray hx hz ht).1
  let F := fun t => Real.log (size (g (y t)) ^ 2) / 2
  let f := fun t => (b (y t) * z).re
  have hh (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt F (f t) t := by
    have hd' : HasDerivAt y (z • Pi.single i (1:ℂ)) t := by
      simpa only [one_smul] using (((hasDerivAt_id' t).smul_const
        (z • (Pi.single i 1 : HChartSpace d))).const_add x)
    unfold f
    rw [he _ (hy t ht)]
    exact ray_log h hd' (hr (hy t ht))
  have h1 := endpoint_bound hh (fun t ht => slope_bound (i := i) hb hd hx hz ht)
  have h2 (t) (ht : t ∈ Icc (0:ℝ) 1) := size_pos (h.hol.2.2 _ (hr (hy t ht))).1
  have h3 := size_log_exp (h2 _ (right_mem_Icc.mpr zero_le_one))
    (h2 _ (left_mem_Icc.mpr zero_le_one)) h1
  simpa only [y,one_smul,zero_smul,add_zero] using h3

theorem UnitChart.metric (h : UnitChart q r g) (hε : 0 < ε) :
    ∃ ρ > 0, closedBall 0 (2*ρ) ⊆ r.source ∧
      ∀ i : Fin d, ∃ b : HChartSpace d → ℂ, ContDiff ℝ 1 b ∧
      (∀ x ∈ closedBall 0 ρ, ∀ j : Fin d,
        ‖cr b x (Pi.single j 1) - (if j=i then (2:ℂ) else 0)‖ ≤ ε) ∧
      (∀ x ∈ closedBall 0 ρ, ∀ z : ℂ, ‖z‖ ≤ ρ →
        size (g (x + z • Pi.single i 1)) ≤
          size (g x) * Real.exp ((b x * z).re + (3/4)*‖z‖^2)) := by
  choose b hb he using fun i => h.field_small i hε
  obtain ⟨R,hR,hs⟩ := nhds_basis_closedBall.mem_iff.mp
    ((r.open_source.eventually_mem h.zero).and (eventually_all.mpr he))
  have hr : closedBall 0 (2*(R/2)) ⊆ r.source := by
    rw [mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
    exact fun _ h => (hs h).1
  refine ⟨R/2,half_pos hR,hr,fun i => ⟨b i,hb i,?_,?_⟩⟩
  · intro x hx
    exact (hs (closedBall_subset_closedBall (half_le_self hR.le) hx)).2 i |>.2.2
  intro x hx z hz
  apply h.size_growth (hb i) hr _ _ hx hz
  · rw [mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
    exact fun _ h => ((hs h).2 i).2.1
  rw [mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)]
  exact fun _ h => ((hs h).2 i).1

end Peak
end

noncomputable section
namespace Peak
open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology Classical
variable {k d : ℕ} {Y : Set (HSpace k)} {E : Type} [TopologicalSpace E] {q : E → Y}

def Ready (P : Patch d q) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop, LocalGain P m η

lemma one_patch (hy : SmoothProj k d Y) (hq : IsCoveringMap q) (y : E) :
    ∃ P : Patch d q, P.covers y ∧ Ready P := by
  obtain ⟨a,ha,hsmall⟩ := choose_a d
  let ε := beta a / a
  have hε : 0 < ε := div_pos (bp _) ha
  obtain ⟨r,g,hr,hy⟩ := unit_chart hy hq y
  obtain ⟨ρ,hρ,ins,h⟩ := hr.metric hε
  choose b hb hd hg using h
  let P : Patch d q := ⟨r,g,hr,ρ,hρ,ins⟩
  have hB : Adapt P ε b := by
    refine ⟨hb,fun i x hx => hd i _ ?_,fun i x hx => hg i _ ?_⟩ <;>
      rw [mem_closedBall,dist_zero_right] <;> exact hx
  refine ⟨P,?_,fun η hη => local_gain hB ha ?_ hsmall hη⟩
  · rw [← hy]
    exact ⟨r.map_source hr.zero,by
      change ‖r.symm (r 0)‖ < ρ / 4
      rw [r.left_inv hr.zero,norm_zero]
      positivity⟩
  · exact (mul_div_cancel₀ _ ha.ne').le

lemma patches [CompactSpace E] (hy : SmoothProj k d Y) (hq : IsCoveringMap q) :
    ∃ (s : Finset E) (P : ↥s → Patch d q), (∀ a, ∃ i, (P i).covers a) ∧ ∀ i, Ready (P i) := by
  choose p h₁ h₂ using one_patch hy hq
  let U (a : E) := {z | (p a).covers z}
  have ho (a : E) : IsOpen (U a) := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro x hx
    obtain ⟨ht,hn⟩ := (show (p a).covers x from hx)
    exact inter_mem ((p a).r.open_target.mem_nhds ht)
      (((p a).r.symm.continuousAt ht).norm (gt_mem_nhds hn))
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x,h₁ x⟩)
  refine ⟨s,fun i => p i.val,fun a => ?_,fun i => h₂ i.val⟩
  obtain ⟨i,hi,ha⟩ := mem_iUnion₂.mp (hs (mem_univ a))
  exact ⟨⟨i,hi⟩,ha⟩

end Peak
end

noncomputable section
namespace Peak
open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology Classical
variable {k d : ℕ} {Y : Set (HSpace k)} {E : Type} [TopologicalSpace E] {q : E → Y}
  {ι : Type} [Fintype ι] {P : ι → Patch d q} {m : ℕ}

lemma cr_sum {x : V d} {f : ι → V d → ℂ} (hf : ∀ i, DifferentiableAt ℝ (f i) x)
    (v : V d) : cr (fun y => ∑ i, f i y) x v = ∑ i, cr (f i) x v := by
  unfold cr
  rw [fderiv_fun_sum (fun i _ => hf i)]
  simp only [sum_apply,Finset.mul_sum,Finset.sum_add_distrib]

lemma cancel {x : V d} {φ : ι → V d → ℂ} (hp : ∀ y, ∑ i, φ i y = 1)
    (hd : ∀ i, DifferentiableAt ℝ (φ i) x) (v : V d) : ∑ i, cr (φ i) x v = 0 := by
  rw [← cr_sum hd,funext hp]
  simp [cr]

def combine (P : ι → Patch d q) (m : ℕ) (φ : ι → E → ℂ) (h : ι → V d → ℂ) : Fn k E :=
  fun a z => ∑ i, part (P i) m (φ i) (h i) a z

lemma combine_homogeneous (P : ι → Patch d q) (m : ℕ) (φ : ι → E → ℂ)
    (h : ι → V d → ℂ) : Homogeneous q m (combine P m φ h) := by
  intro a z hz he c hc
  rw [combine,combine,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => part_homogeneous _ _ _ _ a z hz he c hc)

lemma sum_norm (f : ι → ℂ) {B : ℝ} (h : ∀ i, ‖f i‖ ≤ B) :
    ‖∑ i, f i‖ ≤ Fintype.card ι * B := by
  refine (norm_sum_le _ _).trans ?_
  simpa only [Finset.card_univ,nsmul_eq_mul] using Finset.sum_le_card_nsmul
    Finset.univ (fun i => ‖f i‖) B (fun i _ => h i)

variable {φ : ι → E → ℂ} {s : Fn k E} {h : ι → V d → ℂ} {F C : ℝ}

lemma combine_close
    (hp : ∀ a, ∑ i, φ i a = 1) (hl : ∀ i a, ‖φ i a‖ ≤ 1)
    (ht : ∀ i a, a ∈ tsupport (φ i) → a ∈ (P i).r.target ∧ ‖(P i).r.symm a‖ ≤ (P i).ρ/2)
    (hs : Homogeneous q m s) (hF : 0 ≤ F)
    (he : ∀ i x, ‖x‖ ≤ (P i).ρ/2 → ‖h i x - (P i).rep s x‖ ≤ F * size ((P i).g x)^m) :
    Close q m s (combine P m φ h) (Fintype.card ι * F) := by
  intro a z hz hz'
  have ho := sum_norm (fun i => part (P i) m (φ i) (h i) a z - φ i a * s a z)
    (fun i => part_close hs (ht i) (he i) hF zero_lt_one hz hz' (fun _ => hl i a))
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,hp,one_mul,one_mul,← mul_assoc] at ho
  exact ho

def Bounded (P : ι → Patch d q) (φ : ι → E → ℂ) (C : ℝ) :=
  ∀ i j x, ‖x‖ ≤ (P j).ρ → (P j).r x ∈ tsupport (φ i) →
    ∀ t : Fin d, ‖φ i ((P j).r x)‖ ≤ C ∧
      ‖cr (fun y => φ i ((P j).r y)) x (Pi.single t 1)‖ ≤ C ∧
      ∑ l : Fin d, ‖fderiv ℂ (fun y => (P i).r.symm ((P j).r y)) x (Pi.single t 1) l‖ ≤ C

lemma combine_good
    (hp : ∀ a, ∑ i, φ i a = 1)
    (hd : ∀ i j, ContDiffOn ℝ 1 (fun x => φ i ((P j).r x)) (P j).r.source)
    (ht : ∀ i a, a ∈ tsupport (φ i) → a ∈ (P i).r.target ∧ ‖(P i).r.symm a‖ ≤ (P i).ρ/2)
    (hs : Homogeneous q m s) (hF : 0 ≤ F) (hC : 0 < C) (hb : Bounded P φ C)
    (hh : ∀ i, ContDiff ℝ 1 (h i))
    (hg : ∀ i, Control (P i).g ((P i).ρ/2) m (h i) F)
    (he : ∀ i x, ‖x‖ ≤ (P i).ρ/2 → ‖h i x - (P i).rep s x‖ ≤ F * size ((P i).g x)^m) :
    Good P m (combine P m φ h) (Fintype.card ι * ((C+C*C)*F)) := by
  refine ⟨combine_homogeneous _ _ _ _,fun j => ?_⟩
  let f := fun i => (P j).rep (part (P i) m (φ i) (h i))
  have hf (i) : ContDiffOn ℝ 1 (f i) (P j).r.source :=
    part_smooth m (hh i) (hd i j) (ht i)
  refine ⟨ContDiffOn.sum (f := f) (s := Finset.univ) (fun i _ => hf i),?_⟩
  intro x hx t
  have hin : x ∈ (P j).r.source := by
    apply (P j).ins
    rw [mem_closedBall,dist_zero_right]
    linarith [(P j).pos]
  have hn := (P j).r.open_source.mem_nhds hin
  let w := fun i y => φ i ((P j).r y)
  let v : V d := Pi.single t 1
  have hw (i) : DifferentiableAt ℝ (w i) x :=
    ((hd i j).contDiffAt hn).differentiableAt one_ne_zero
  have hf' (i) := ((hf i).contDiffAt hn).differentiableAt one_ne_zero
  have hu := sum_norm (fun i => cr (f i) x v - (P j).rep s x * cr (w i) x v)
    (fun i => part_cr (hh i) (hd i j) (ht i) hs (hg i) (he i) hF hC hin t
      (fun ha => hb i j x hx ha t))
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,cancel (fun y => hp ((P j).r y)) hw,
    mul_zero,sub_zero,← cr_sum hf',← mul_assoc] at hu
  exact hu

lemma tolerance {η : ℝ} (hη : 0 < η) (hC : 0 < C) (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ (N:ℝ)*δ ≤ η ∧ (N:ℝ)*(C+C*C)*δ ≤ 1/2 := by
  let A := (N:ℝ)*(C+C*C)
  have ha : 0 ≤ A := by unfold A; positivity
  let δ := min (η/(N+1)) ((1/2)/(A+1))
  have hd : 0 < δ := by unfold δ; positivity
  have hu : δ ≤ η/(N+1) := min_le_left _ _
  have hv : δ ≤ (1/2)/(A+1) := min_le_right _ _
  refine ⟨δ,hd,?_,?_⟩
  · linarith [(le_div_iff₀ (by positivity : 0 < (N:ℝ)+1)).mp hu]
  change A*δ ≤ 1/2
  linarith [(le_div_iff₀ (by positivity : 0 < A+1)).mp hv]

lemma improve [T2Space E] (cov : ∀ a, ∃ i, (P i).covers a) (ready : ∀ i, Ready (P i))
    {η : ℝ} (hη : 0 < η) : ∀ᶠ m in atTop, Improve P m η := by
  obtain ⟨φ,hp,hl,hd,ht⟩ := partition_le P cov
  obtain ⟨C,hC,hb⟩ := partition_bound P φ hd ht
  obtain ⟨δ,hδ,hu,hv⟩ := tolerance hη hC (Fintype.card ι)
  have hg : ∀ᶠ m in atTop, ∀ i, LocalGain (P i) m δ :=
    eventually_all.mpr fun i => ready i δ hδ
  filter_upwards [hg] with m hm
  intro s D hD hs
  choose h hh he hc using fun i => hm i _ D hD (hs.2 i).1 (hs.2 i).2
  have hF := mul_nonneg hδ.le hD
  have H := combine_good hp hd ht hs.1 hF hC hb hh he hc
  refine ⟨combine P m φ h,⟨H.1,fun j => ⟨(H.2 j).1,?_⟩⟩,?_⟩
  · intro x hx i
    apply ((H.2 j).2 _ hx i).trans
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (sn _ _) _)
    linarith [mul_le_mul_of_nonneg_right hv hD]
  intro a z hz ho
  apply (combine_close hp hl ht hs.1 hF hc a z hz ho).trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (size_pos hz).le _)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hu hD

end Peak
end

noncomputable section
namespace Peak
open OMA.S_wp_hodge_conjecture Set Topology Filter Metric Complex
open scoped Classical BigOperators

variable {d k : ℕ} {Y : Set (HSpace k)} {E : Type} [TopologicalSpace E]
  {q : E → Y} {x : HChartSpace d} {U : Set (HChartSpace d)} {a b : E}

lemma local_bump (hU : U ∈ 𝓝 x) :
    ∃ K : Set (HChartSpace d), IsCompact K ∧ K ⊆ U ∧
      ∃ f : HChartSpace d → ℂ, ContDiff ℝ 1 f ∧ f x = 1 ∧ ∀ y ∉ K, f y = 0 := by
  let e : HChartSpace d ≃L[ℝ] EuclideanSpace ℂ (Fin d) :=
    (WithLp.linearEquiv 2 ℝ (HChartSpace d)).symm.toContinuousLinearEquiv
  have hN : e.symm ⁻¹' U ∈ 𝓝 (e x) :=
    e.symm.continuous.continuousAt.preimage_mem_nhds (by rwa [e.symm_apply_apply])
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp hN
  let c : ContDiffBump (e x) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨e.symm '' closedBall (e x) r,(isCompact_closedBall _ _).image e.symm.continuous,
    image_subset_iff.mpr hb,fun w => (c (e w) : ℂ),?_,?_,?_⟩
  · exact ofRealCLM.contDiff.comp ((c.contDiff (n := (1 : ℕ∞))).comp e.contDiff)
  · simp only [show c (e x) = 1 from c.eventuallyEq_one.self_of_nhds, ofReal_one]
  intro y hy
  have he : e y ∉ closedBall (e x) r := fun h => hy ⟨e y,h,e.symm_apply_apply y⟩
  simp only [c.zero_of_le_dist (not_le.mp (mt mem_closedBall.mpr he)).le, ofReal_zero]

lemma smooth_overlap (P Q : Patch d q) (hx : x ∈ P.r.source) (ha : P.r x ∈ Q.r.target) :
    ContDiffAt ℝ 1 (fun t => Q.r.symm (P.r t)) x := by
  have ht : ∀ᶠ t in 𝓝 x, DifferentiableAt ℂ (fun w => Q.r.symm (P.r w)) t := by
    filter_upwards [P.r.open_source.mem_nhds hx,
      (P.r.continuousAt hx).preimage_mem_nhds (Q.r.open_target.mem_nhds ha)] with t ht ha'
    exact (Q.chart.transition P.chart.hol P.r.continuousOn P.chart.eq ht ha').1
  exact (hol_vec ht 0).1

theorem Patch.bump [T2Space E] (Q : Patch d q) (ha : a ∈ Q.r.target) (hne : a ≠ b) :
    ∃ φ : E → ℂ, φ a = 1 ∧ φ b = 0 ∧ ∀ P : Patch d q, ∀ x ∈ P.r.source,
      ContDiffAt ℝ 1 (fun y => φ (P.r y)) x := by
  let U := Q.r.source ∩ Q.r ⁻¹' ({b}ᶜ : Set E)
  have hU : U ∈ 𝓝 (Q.r.symm a) := by
    apply (Q.r.continuousOn.isOpen_inter_preimage Q.r.open_source
      isClosed_singleton.isOpen_compl).mem_nhds
    exact ⟨Q.r.map_target ha,by simpa [Q.r.right_inv ha] using hne⟩
  obtain ⟨K,hK,hKU,f,hf,h1,h0⟩ := local_bump hU
  let φ := fun y => if y ∈ Q.r.target then f (Q.r.symm y) else 0
  have hk : K ⊆ Q.r.source := fun _ h => (hKU h).1
  have hc : IsClosed (Q.r '' K) :=
    (hK.image_of_continuousOn (Q.r.continuousOn.mono hk)).isClosed
  have hz (y) (hy : y ∉ Q.r '' K) : φ y = 0 := by
    unfold φ
    split
    · rename_i ht
      exact h0 _ (fun h => hy ⟨_,h,Q.r.right_inv ht⟩)
    rfl
  refine ⟨φ,by simp [φ,ha,h1],hz b ?_,?_⟩
  · rintro ⟨y,hy,hb⟩
    exact (hKU hy).2 hb
  intro P x hx
  by_cases ht : P.r x ∈ Q.r.target
  · apply (hf.contDiffAt.comp x (smooth_overlap P Q hx ht)).congr_of_eventuallyEq
    filter_upwards [(P.r.continuousAt hx).preimage_mem_nhds (Q.r.open_target.mem_nhds ht)]
      with w hw
    exact if_pos hw
  have hv : P.r x ∉ Q.r '' K := fun ⟨w,hw,he⟩ => ht (he ▸ Q.r.map_source (hk hw))
  apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
  filter_upwards [(P.r.continuousAt hx).preimage_mem_nhds (hc.isOpen_compl.mem_nhds hv)]
    with w hw
  exact hz _ hw

end Peak
end

noncomputable section
namespace Peak
open OMA.S_wp_hodge_conjecture Set Topology Filter Metric Complex WithLp
open scoped Classical BigOperators InnerProductSpace

variable {d k : ℕ} {Y : Set (HSpace k)} {E : Type} [TopologicalSpace E]
  {q : E → Y} {a : E} {x : HChartSpace d} {f : HChartSpace d → ℂ}

lemma Patch.unit_at (Q : Patch d q) (ha : a ∈ Q.r.target) :
    ∃ z, z ≠ 0 ∧ projPt z = (q a).val ∧ size z = 1 := by
  let w := Q.g (Q.r.symm a)
  have h : w ≠ 0 := (Q.chart.hol.2.2 _ (Q.r.map_target ha)).1
  have hp := size_pos h
  have hne : (size w : ℂ)⁻¹ ≠ 0 := inv_ne_zero (ofReal_ne_zero.mpr hp.ne')
  refine ⟨(size w : ℂ)⁻¹ • w,smul_ne_zero hne h,?_,?_⟩
  · rw [R03Orbit.projPt_smul _ hne]
    simpa only [Q.r.right_inv ha] using (Q.chart.eq _ (Q.r.map_target ha)).symm
  rw [size_smul,norm_inv,norm_real,Real.norm_of_nonneg hp.le,inv_mul_cancel₀ hp.ne']

lemma hc_unit {z : Fin (k+1) → ℂ} (hz : size z = 1) (w : Fin (k+1) → ℂ) :
    ‖hc z w‖ ≤ size w := by
  rw [hc_euclidean]
  exact (norm_inner_le_norm _ _).trans (by rw [← size_eq,hz,one_mul,size_eq])

lemma hol_cr (h : DifferentiableAt ℂ f x) (v : HChartSpace d) : cr f x v = 0 := by
  rw [cr,(h.hasFDerivAt.restrictScalars ℝ).fderiv]
  change fderiv ℂ f x v + I * fderiv ℂ f x (I • v) = 0
  simp only [map_smul,smul_eq_mul,
    ← mul_assoc,I_mul_I,neg_one_mul,add_neg_cancel]

lemma Patch.in_ball (Q : Patch d q) (hx : ‖x‖ ≤ Q.ρ) : x ∈ Q.r.source := by
  apply Q.ins
  rw [mem_closedBall,dist_zero_right]
  linarith [Q.pos]

lemma Patch.bound (Q : Patch d q) (hf : ∀ x ∈ Q.r.source, ContDiffAt ℝ 1 f x) (v : HChartSpace d) :
    ∀ᶠ D : ℝ in atTop, ∀ x, ‖x‖ ≤ Q.ρ → ‖cr f x v‖ ≤ D := by
  have h : ContinuousOn (fun x => cr f x v) (closedBall 0 Q.ρ) := by
    intro x hx
    rw [mem_closedBall,dist_zero_right] at hx
    have ht := (hf _ (Q.in_ball hx)).continuousAt_fderiv one_ne_zero
    apply ContinuousAt.continuousWithinAt
    unfold cr
    fun_prop
  obtain ⟨C,hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn h
  filter_upwards [eventually_ge_atTop C] with D hD
  intro x hx
  exact (hC _ (mem_closedBall.mpr (by rwa [dist_zero_right]))).trans hD

end Peak
end

noncomputable section
namespace Peak
open OMA.S_wp_hodge_conjecture Set Topology Filter Metric Complex
open scoped Classical BigOperators

variable {d k : ℕ} {Y : Set (HSpace k)} {E : Type} [TopologicalSpace E]
  {q : E → Y} {x : HChartSpace d} {ι : Type} {z : Fin (k+1) → ℂ} {D : ℝ}

lemma Patch.good_bump (P : Patch d q) (φ : E → ℂ) (hz : size z = 1) (hD : 0 < D)
    (hf : ∀ x ∈ P.r.source, ContDiffAt ℝ 1 (fun y => φ (P.r y)) x)
    (hc' : ∀ i : Fin d, ∀ x, ‖x‖ ≤ P.ρ → ‖cr (fun y => φ (P.r y)) x (Pi.single i 1)‖ ≤ D)
    (m : ℕ) :
    let s : Fn k E := fun a w => φ a * hc z w ^ m
    ContDiffOn ℝ 1 (P.rep s) P.r.source ∧ Control P.g P.ρ m (P.rep s) D := by
  let f := fun y => φ (P.r y)
  let g := fun y => hc z (P.g y) ^ m
  have hg (x) (hx : x ∈ P.r.source) : DifferentiableAt ℂ g x :=
    (hc_diff z (P.chart.holo hx)).pow m
  constructor
  · intro x hx
    have hg' : ContDiffAt ℝ 1 g x :=
      hol_ct ((P.r.open_source.eventually_mem hx).mono hg)
    exact ((hf x hx).mul hg').contDiffWithinAt
  intro x hx j
  have h := P.in_ball hx
  change ‖cr (fun y => f y * g y) x (Pi.single j 1)‖ ≤ _
  rw [cr_mul ((hf _ h).differentiableAt one_ne_zero) ((hg _ h).restrictScalars ℝ),
    hol_cr (hg _ h),mul_zero,zero_add,norm_mul,mul_comm]
  unfold g
  rw [norm_pow]
  exact mul_le_mul (hc' j x hx) (pow_le_pow_left₀ (norm_nonneg _) (hc_unit hz _) m)
    (pow_nonneg (norm_nonneg _) _) hD.le

theorem initial [T2Space E] [Fintype ι] (P : ι → Patch d q) (cov : ∀ a, ∃ i, (P i).covers a)
    {a b : E} (_heq : q a = q b) (hne : a ≠ b) :
    ∃ z, z ≠ 0 ∧ projPt z = (q a).val ∧ size z = 1 ∧
      ∃ D : ℝ, 0 < D ∧ ∀ m : ℕ, ∃ s, Good P m s D ∧ s a z = 1 ∧ s b z = 0 := by
  obtain ⟨i,ha⟩ := cov a
  obtain ⟨z,hz,he,hs⟩ := (P i).unit_at ha.1
  obtain ⟨φ,h1,h0,hf⟩ := (P i).bump ha.1 hne
  obtain ⟨D,hD,hc'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (eventually_all.mpr fun i => eventually_all.mpr fun j : Fin d =>
      (P i).bound (hf _) (Pi.single j 1))).exists
  refine ⟨z,hz,he,hs,D,hD,fun m => ⟨fun a w => φ a * hc z w ^ m,
    ⟨?_,fun i => (P i).good_bump φ hs hD (hf _) (hc' i) m⟩,?_,?_⟩⟩
  · intro a w hw he c hne
    simp only [hc_right,mul_pow,mul_left_comm (φ a)]
  · simp only [h1,hc_size,hs,ofReal_one,one_pow,one_mul]
  simp only [h0,zero_mul]

end Peak
end

namespace Peak
open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology Classical

theorem separating {k d : ℕ} {Y : Set (HSpace k)} {E : Type} [TopologicalSpace E]
    [T2Space E] [CompactSpace E] (hy : SmoothProj k d Y) {q : E → Y}
    (hq : IsCoveringMap q) : CoverGraph.Separates d q := by
  obtain ⟨T,P,cov,ready⟩ := patches hy hq
  intro a b he hne
  obtain ⟨z,hz,ha,hn,D,hD,H⟩ := initial P cov he hne
  let η := 1/(8*D)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨m,hm⟩ := (improve cov ready hη).exists
  obtain ⟨s,hs,h1,h0⟩ := H m
  obtain ⟨s',hs',h⟩ := limit_section cov hη hD.le hm hs
  refine ⟨m,s',hs',z,hz,ha,?_⟩
  intro eq
  have h₁ := h a z hz ha
  have h₂ := h b z hz (he ▸ ha)
  rw [hn,one_pow,mul_one,h1,eq, norm_sub_rev] at h₁
  rw [hn,one_pow,mul_one,h0] at h₂
  have hu := (norm_sub_le_norm_sub_add_norm_sub (1 : ℂ) (s' b z) 0).trans (add_le_add h₁ h₂)
  have hw : 2*η*D = 1/4 := by unfold η; field_simp; ring
  rw [sub_zero,norm_one,hw] at hu
  norm_num at hu
end Peak

theorem OMA.solution :
    OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H4_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro k N d Y hy hf v hv hg
  obtain ⟨E,top,q,δ,hc,ht,_,hs,hq,hn,hδ⟩ := CoverPath.smooth_universal hy hf
  exact CoverGraph.cover_of_sections hy q hq hn hδ (Peak.separating hy hq) hv hg
