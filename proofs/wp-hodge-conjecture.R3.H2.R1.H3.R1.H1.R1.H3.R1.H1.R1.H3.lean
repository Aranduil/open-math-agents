import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Author: Xavier Butler (with AI research assistance).
-- Proof of wp-hodge-conjecture.R3.H2.R1.H3.R1.H1.R1.H3.R1.H1.R1.H3:
-- Finite-dimensionality of rational singular homology (finite Betti numbers)
-- for every smooth complex projective variety, proved via tubular neighborhood
-- retraction, barycentric subdivision, and affine vertex-snapping prism homotopy.

namespace HodgeFiniteBettiH3Aux

open OMA.S_wp_hodge_conjecture Set Metric Filter Module
open scoped Classical BigOperators Topology

-- Section 1: Real Frobenius inner product and metric on HSpace n

private def frobInner {n : ℕ} (A B : HSpace n) : ℝ :=
  ∑ p : Fin (n + 1) × Fin (n + 1), ((A p).re * (B p).re + (A p).im * (B p).im)

private def frobSq {n : ℕ} (A : HSpace n) : ℝ := frobInner A A

private def frobDistSq {n : ℕ} (A B : HSpace n) : ℝ := frobSq (A - B)

private noncomputable def frobNorm {n : ℕ} (A : HSpace n) : ℝ := Real.sqrt (frobSq A)

private lemma frobInner_comm {n : ℕ} (A B : HSpace n) : frobInner A B = frobInner B A := by
  unfold frobInner
  refine Finset.sum_congr rfl fun p _ => by ring

private lemma frobInner_add_left {n : ℕ} (A B C : HSpace n) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  unfold frobInner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => by
    simp only [Pi.add_apply, Complex.add_re, Complex.add_im]
    ring

private lemma frobInner_smul_left {n : ℕ} (t : ℝ) (A B : HSpace n) :
    frobInner (t • A) B = t * frobInner A B := by
  unfold frobInner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => by
    simp only [Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring

private lemma frobSq_eq_sum_norm_sq {n : ℕ} (A : HSpace n) :
    frobSq A = ∑ p : Fin (n + 1) × Fin (n + 1), ‖A p‖ ^ 2 := by
  unfold frobSq frobInner
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]

private lemma frobSq_nonneg {n : ℕ} (A : HSpace n) : 0 ≤ frobSq A := by
  rw [frobSq_eq_sum_norm_sq]
  exact Finset.sum_nonneg fun p _ => sq_nonneg ‖A p‖

private lemma frobSq_eq_zero_iff {n : ℕ} (A : HSpace n) : frobSq A = 0 ↔ A = 0 := by
  rw [frobSq_eq_sum_norm_sq]
  constructor
  · intro h
    ext p
    have hp : ‖A p‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => sq_nonneg ‖A q‖)).mp h p (Finset.mem_univ p)
    have h0 : ‖A p‖ = 0 := sq_eq_zero_iff.mp hp
    exact norm_eq_zero.mp h0
  · rintro rfl
    simp

private lemma frobDistSq_self {n : ℕ} (A : HSpace n) : frobDistSq A A = 0 := by
  simp [frobDistSq, frobSq_eq_sum_norm_sq]

private lemma frobDistSq_comm {n : ℕ} (A B : HSpace n) : frobDistSq A B = frobDistSq B A := by
  simp only [frobDistSq, frobSq_eq_sum_norm_sq, Pi.sub_apply]
  refine Finset.sum_congr rfl fun p _ => by rw [norm_sub_rev]

private lemma frobNorm_lt_of_distSq_lt {n : ℕ} {A B : HSpace n} {r : ℝ} (hr : 0 < r)
    (h : frobDistSq A B < r ^ 2) : frobNorm (A - B) < r := by
  unfold frobNorm
  exact (Real.sqrt_lt' hr).mpr h

private lemma norm_sq_le_frobSq {n : ℕ} (A : HSpace n) : ‖A‖ ^ 2 ≤ frobSq A := by
  rw [frobSq_eq_sum_norm_sq]
  have hle : ‖A‖ ≤ Real.sqrt (∑ p : Fin (n + 1) × Fin (n + 1), ‖A p‖ ^ 2) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro p
    have h1 : ‖A p‖ ^ 2 ≤ ∑ q : Fin (n + 1) × Fin (n + 1), ‖A q‖ ^ 2 :=
      Finset.single_le_sum (fun q _ => sq_nonneg ‖A q‖) (Finset.mem_univ p)
    exact (Real.sqrt_sq (norm_nonneg (A p))) ▸ Real.sqrt_le_sqrt h1
  calc ‖A‖ ^ 2 ≤ (Real.sqrt (∑ p, ‖A p‖ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg A) hle 2
    _ = ∑ p, ‖A p‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun q _ => sq_nonneg _)

private lemma frobSq_le_norm_sq {n : ℕ} (A : HSpace n) :
    frobSq A ≤ (((n + 1) * (n + 1) : ℕ) : ℝ) * ‖A‖ ^ 2 := by
  rw [frobSq_eq_sum_norm_sq]
  calc ∑ p : Fin (n + 1) × Fin (n + 1), ‖A p‖ ^ 2
      ≤ ∑ _p : Fin (n + 1) × Fin (n + 1), ‖A‖ ^ 2 := by
        refine Finset.sum_le_sum fun p _ => ?_
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm A p) 2
    _ = (((n + 1) * (n + 1) : ℕ) : ℝ) * ‖A‖ ^ 2 := by
        simp [Fintype.card_prod]

private lemma frobNorm_le_mul_norm {n : ℕ} (A : HSpace n) :
    frobNorm A ≤ ((n + 1 : ℕ) : ℝ) * ‖A‖ := by
  unfold frobNorm
  have h1 := frobSq_le_norm_sq A
  have h2 : (((n + 1) * (n + 1) : ℕ) : ℝ) * ‖A‖ ^ 2 = (((n + 1 : ℕ) : ℝ) * ‖A‖) ^ 2 := by
    push_cast; ring
  rw [h2] at h1
  exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))

private lemma norm_le_frobNorm {n : ℕ} (A : HSpace n) : ‖A‖ ≤ frobNorm A := by
  unfold frobNorm
  exact (Real.sqrt_sq (norm_nonneg A)) ▸ Real.sqrt_le_sqrt (norm_sq_le_frobSq A)

private lemma abs_frobInner_le {n : ℕ} (A B : HSpace n) :
    |frobInner A B| ≤ frobNorm A * frobNorm B := by
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * frobSq A + 2 * t * frobInner A B + frobSq B := by
    intro t
    have h0 := frobSq_nonneg (t • A + B)
    have hexp : frobSq (t • A + B) = t ^ 2 * frobSq A + 2 * t * frobInner A B + frobSq B := by
      unfold frobSq
      rw [frobInner_add_left, frobInner_comm (t • A) _, frobInner_comm B _,
        frobInner_add_left, frobInner_add_left, frobInner_smul_left,
        frobInner_comm A (t • A), frobInner_smul_left, frobInner_comm B (t • A),
        frobInner_smul_left]
      ring
    linarith
  have hsq : (frobInner A B) ^ 2 ≤ frobSq A * frobSq B := by
    by_cases hA : frobSq A = 0
    · have hA0 : A = 0 := (frobSq_eq_zero_iff A).mp hA
      subst hA0
      simp [frobInner, frobSq]
    · have hApos : 0 < frobSq A := lt_of_le_of_ne (frobSq_nonneg A) (Ne.symm hA)
      have hmin := hquad (-frobInner A B / frobSq A)
      have hcalc : (-frobInner A B / frobSq A) ^ 2 * frobSq A +
          2 * (-frobInner A B / frobSq A) * frobInner A B + frobSq B =
          (frobSq A * frobSq B - (frobInner A B) ^ 2) / frobSq A := by
        field_simp [ne_of_gt hApos]
        ring
      rw [hcalc] at hmin
      have hnum : 0 ≤ frobSq A * frobSq B - (frobInner A B) ^ 2 := by
        have := mul_nonneg hmin (le_of_lt hApos)
        rwa [div_mul_cancel₀ _ (ne_of_gt hApos)] at this
      linarith
  have hrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (frobSq_nonneg A)] at hrt
  exact hrt

private lemma frobNorm_add_le {n : ℕ} (A B : HSpace n) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have hexp : frobSq (A + B) = frobSq A + 2 * frobInner A B + frobSq B := by
    unfold frobSq
    rw [frobInner_add_left, frobInner_comm A (A + B), frobInner_comm B (A + B),
      frobInner_add_left, frobInner_add_left, frobInner_comm B A]
    ring
  have hcs := le_trans (le_abs_self _) (abs_frobInner_le A B)
  have hle : frobSq (A + B) ≤ (frobNorm A + frobNorm B) ^ 2 := by
    have hA : frobSq A = frobNorm A ^ 2 := (Real.sq_sqrt (frobSq_nonneg A)).symm
    have hB : frobSq B = frobNorm B ^ 2 := (Real.sq_sqrt (frobSq_nonneg B)).symm
    nlinarith
  exact (Real.sqrt_le_sqrt hle).trans_eq
    (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

private lemma frobNorm_sub_le {n : ℕ} (A B C : HSpace n) :
    frobNorm (A - C) ≤ frobNorm (A - B) + frobNorm (B - C) := by
  have h : A - C = (A - B) + (B - C) := by abel
  rw [h]
  exact frobNorm_add_le _ _

private lemma continuous_frobDistSq {n : ℕ} :
    Continuous (fun p : HSpace n × HSpace n => frobDistSq p.1 p.2) := by
  have heq : (fun p : HSpace n × HSpace n => frobDistSq p.1 p.2) =
      fun p => ∑ q : Fin (n + 1) × Fin (n + 1), ‖p.1 q - p.2 q‖ ^ 2 := by
    ext p
    simp [frobDistSq, frobSq_eq_sum_norm_sq]
  rw [heq]
  exact continuous_finsetSum _ fun q _ =>
    (((continuous_apply q).comp continuous_fst).sub
      ((continuous_apply q).comp continuous_snd)).norm.pow 2

-- Section 2: Compactness of ProjAlg n X

private lemma sum_mul_star_eq_ofReal {n : ℕ} (z : Fin (n + 1) → ℂ) :
    (∑ j : Fin (n + 1), z j * star (z j)) = ((∑ j : Fin (n + 1), ‖z j‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma sum_norm_sq_pos_of_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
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

private lemma denom_ne_zero_of_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j : Fin (n + 1), z j * star (z j)) ≠ 0 := by
  rw [sum_mul_star_eq_ofReal]
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt (sum_norm_sq_pos_of_ne_zero hz))

private lemma norm_denom_ge_norm_sq {n : ℕ} (z : Fin (n + 1) → ℂ) :
    ‖z‖ ^ 2 ≤ ‖∑ j : Fin (n + 1), z j * star (z j)‖ := by
  rw [sum_mul_star_eq_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg ‖z j‖)]
  have hle : ‖z‖ ≤ Real.sqrt (∑ j : Fin (n + 1), ‖z j‖ ^ 2) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro j
    have h1 : ‖z j‖ ^ 2 ≤ ∑ i : Fin (n + 1), ‖z i‖ ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg ‖z i‖) (Finset.mem_univ j)
    exact (Real.sqrt_sq (norm_nonneg (z j))) ▸ Real.sqrt_le_sqrt h1
  calc ‖z‖ ^ 2 ≤ (Real.sqrt (∑ j, ‖z j‖ ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hle 2
    _ = ∑ j, ‖z j‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)

private lemma projPt_smul {n : ℕ} {c : ℂ} (hc : c ≠ 0) (z : Fin (n + 1) → ℂ) :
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

private lemma continuousOn_projPt {n : ℕ} :
    ContinuousOn (projPt (n := n)) {z : Fin (n + 1) → ℂ | z ≠ 0} := by
  rw [continuousOn_pi]
  intro ij
  refine ContinuousOn.div ?_ ?_ (fun z hz => denom_ne_zero_of_ne_zero hz)
  · exact ((continuous_apply ij.1).mul (continuous_star.comp (continuous_apply ij.2))).continuousOn
  · exact (continuous_finsetSum _ fun j _ =>
      (continuous_apply j).mul (continuous_star.comp (continuous_apply j))).continuousOn

private lemma continuous_mvPoly_eval {r : ℕ} (p : MvPolynomial (Fin r) ℂ) :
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

private lemma eval_smul_of_isHomogeneous {r e : ℕ} {p : MvPolynomial (Fin r) ℂ}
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

private lemma isCompact_of_projAlg {n : ℕ} {X : Set (HSpace n)} (hX : ProjAlg n X) :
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

-- Section 3: 1D Complex Cauchy derivative bounds and smooth projPt

private lemma cauchy_norm_iteratedDeriv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : ℂ → E} {R B : ℝ} (hR : 0 < R) (k : ℕ)
    (hd : DifferentiableOn ℂ f (closedBall (0 : ℂ) R))
    (hb : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ B) :
    ‖iteratedDeriv k f 0‖ ≤ (k.factorial : ℝ) * B / R ^ k := by
  have hcif := hd.circleIntegral_one_div_sub_center_pow_smul hR k
  have hbound : ∀ z ∈ sphere (0 : ℂ) R, ‖(1 / (z - 0) ^ (k + 1)) • f z‖ ≤ B / R ^ (k + 1) := by
    intro z hz
    have hzn : ‖z‖ = R := by simpa [Metric.mem_sphere] using hz
    rw [sub_zero, norm_smul, one_div, norm_inv, norm_pow, hzn, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hb z hz) (pow_nonneg (le_of_lt hR) _)
  have hint : ‖∮ z in C((0 : ℂ), R), (1 / (z - 0) ^ (k + 1)) • f z‖ ≤
      2 * Real.pi * R * (B / R ^ (k + 1)) :=
    circleIntegral.norm_integral_le_of_norm_le_const (le_of_lt hR) hbound
  rw [hcif, norm_smul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg (le_of_lt Real.pi_pos), Complex.norm_I, mul_one,
    Complex.norm_natCast] at hint
  have hpi : 0 < 2 * Real.pi := by positivity
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hRpow : R * (B / R ^ (k + 1)) = B / R ^ k := by
    rw [pow_succ']
    field_simp [ne_of_gt hR]
  have h2 : 2 * Real.pi / (k.factorial : ℝ) * ‖iteratedDeriv k f 0‖ ≤
      2 * Real.pi * (B / R ^ k) := by
    calc 2 * Real.pi / (k.factorial : ℝ) * ‖iteratedDeriv k f 0‖
        ≤ 2 * Real.pi * R * (B / R ^ (k + 1)) := hint
      _ = 2 * Real.pi * (B / R ^ k) := by rw [mul_assoc, hRpow]
  have h3 : ‖iteratedDeriv k f 0‖ / (k.factorial : ℝ) ≤ B / R ^ k := by
    have hmul : 2 * Real.pi * (‖iteratedDeriv k f 0‖ / (k.factorial : ℝ)) ≤
        2 * Real.pi * (B / R ^ k) := by
      linarith [show 2 * Real.pi * (‖iteratedDeriv k f 0‖ / (k.factorial : ℝ)) =
        2 * Real.pi / (k.factorial : ℝ) * ‖iteratedDeriv k f 0‖ by ring]
    exact le_of_mul_le_mul_left hmul hpi
  calc ‖iteratedDeriv k f 0‖
      = (k.factorial : ℝ) * (‖iteratedDeriv k f 0‖ / (k.factorial : ℝ)) := by
        field_simp [ne_of_gt hfac]
    _ ≤ (k.factorial : ℝ) * (B / R ^ k) := mul_le_mul_of_nonneg_left h3 (le_of_lt hfac)
    _ = (k.factorial : ℝ) * B / R ^ k := by ring

private lemma cauchy_norm_deriv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : ℂ → E} {R B : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ f (closedBall (0 : ℂ) R))
    (hb : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ B) :
    ‖deriv f 0‖ ≤ B / R := by
  simpa using cauchy_norm_iteratedDeriv_le hR 1 hd hb

private lemma cauchy_norm_deriv2_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : ℂ → E} {R B : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ f (closedBall (0 : ℂ) R))
    (hb : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ B) :
    ‖iteratedDeriv 2 f 0‖ ≤ 2 * B / R ^ 2 := by
  simpa [Nat.factorial] using cauchy_norm_iteratedDeriv_le hR 2 hd hb

private lemma contDiffAt_projPt {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ (2 : ℕ) (projPt (n := n)) z := by
  rw [contDiffAt_pi]
  intro ij
  have hproj : ∀ j : Fin (n + 1), ContDiffAt ℝ (2 : ℕ) (fun w : Fin (n + 1) → ℂ => w j) z :=
    fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℂ) j).contDiff.contDiffAt
  have hstar : ∀ j : Fin (n + 1), ContDiffAt ℝ (2 : ℕ) (fun w : Fin (n + 1) → ℂ => star (w j)) z :=
    fun j => Complex.conjCLE.contDiff.contDiffAt.comp z (hproj j)
  have hnum : ContDiffAt ℝ (2 : ℕ) (fun w : Fin (n + 1) → ℂ => w ij.1 * star (w ij.2)) z :=
    (hproj ij.1).mul (hstar ij.2)
  have hden : ContDiffAt ℝ (2 : ℕ) (fun w : Fin (n + 1) → ℂ => ∑ j : Fin (n + 1), w j * star (w j)) z :=
    ContDiffAt.sum fun j _ => (hproj j).mul (hstar j)
  have hinv : ContDiffAt ℝ (2 : ℕ)
      (fun w : Fin (n + 1) → ℂ => (∑ j : Fin (n + 1), w j * star (w j))⁻¹) z :=
    hden.inv (denom_ne_zero_of_ne_zero hz)
  simpa [projPt, div_eq_mul_inv] using hnum.mul hinv

private lemma hasDerivAt_line_C {n d : ℕ} {g : HChartSpace d → Fin (n + 1) → ℂ}
    {w v : HChartSpace d} (hg : DifferentiableAt ℂ g w) :
    HasDerivAt (fun z : ℂ => g (w + z • v)) (fderiv ℂ g w v) 0 := by
  have h1 : HasDerivAt (fun z : ℂ => w + z • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add w
  have h2 : HasFDerivAt g (fderiv ℂ g w) (w + (0 : ℂ) • v) := by
    simpa using hg.hasFDerivAt
  exact h2.comp_hasDerivAt (0 : ℂ) h1

private lemma hol_deriv_bound {n d : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} (hU : IsOpen U) (hg : DifferentiableOn ℂ g U)
    {u0 : HChartSpace d} {ρ B : ℝ} (hρ : 0 < ρ)
    (hball : closedBall u0 (4 * ρ) ⊆ U)
    (hbound : ∀ w ∈ closedBall u0 (4 * ρ), ‖g w‖ ≤ B) :
    ∀ w ∈ closedBall u0 (3 * ρ), ∀ v : HChartSpace d,
      ‖fderiv ℂ g w v‖ ≤ (B / ρ) * ‖v‖ := by
  have hg_diff : ∀ w ∈ closedBall u0 (4 * ρ), DifferentiableAt ℂ g w :=
    fun w hw => hg.differentiableAt (hU.mem_nhds (hball hw))
  intro w hw v
  by_cases hv : v = 0
  · simp [hv]
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let r0 : ℝ := ρ / ‖v‖
    have hr0 : 0 < r0 := div_pos hρ hnv
    let f : ℂ → (Fin (n + 1) → ℂ) := fun z => g (w + z • v)
    have hmem_cb : ∀ z ∈ closedBall (0 : ℂ) r0, w + z • v ∈ closedBall u0 (4 * ρ) := by
      intro z hz
      have hzle : ‖z‖ ≤ r0 := by simpa [Metric.mem_closedBall] using hz
      have hzv : ‖z • v‖ ≤ ρ := by
        rw [norm_smul]
        calc ‖z‖ * ‖v‖ ≤ r0 * ‖v‖ := mul_le_mul_of_nonneg_right hzle (norm_nonneg v)
          _ = ρ := div_mul_cancel₀ ρ (ne_of_gt hnv)
      have hwle : ‖w - u0‖ ≤ 3 * ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
      rw [Metric.mem_closedBall, dist_eq_norm]
      calc ‖w + z • v - u0‖ = ‖(w - u0) + z • v‖ := by abel_nf
        _ ≤ ‖w - u0‖ + ‖z • v‖ := norm_add_le _ _
        _ ≤ 3 * ρ + ρ := add_le_add hwle hzv
        _ = 4 * ρ := by ring
    have hf_diff : DifferentiableOn ℂ f (closedBall (0 : ℂ) r0) := fun z hz =>
      ((hg_diff _ (hmem_cb z hz)).comp z
        ((differentiableAt_const w).add (differentiableAt_id.smul_const v))).differentiableWithinAt
    have hf_bd : ∀ z ∈ sphere (0 : ℂ) r0, ‖f z‖ ≤ B :=
      fun z hz => hbound _ (hmem_cb z (sphere_subset_closedBall hz))
    have hhd : HasDerivAt f (fderiv ℂ g w v) 0 :=
      hasDerivAt_line_C (hg_diff w (closedBall_subset_closedBall (by linarith) hw))
    have hder := cauchy_norm_deriv_le hr0 hf_diff hf_bd
    rw [hhd.deriv] at hder
    calc ‖fderiv ℂ g w v‖ ≤ B / r0 := hder
      _ = (B / ρ) * ‖v‖ := by simp only [r0]; field_simp [ne_of_gt hρ, ne_of_gt hnv]

private lemma hol_fderiv_lipschitz {n d : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} (hU : IsOpen U) (hg : DifferentiableOn ℂ g U)
    {u0 : HChartSpace d} {ρ B : ℝ} (hρ : 0 < ρ)
    (hball : closedBall u0 (4 * ρ) ⊆ U)
    (hbound : ∀ w ∈ closedBall u0 (4 * ρ), ‖g w‖ ≤ B) :
    ∀ u ∈ closedBall u0 ρ, ∀ v : HChartSpace d,
      ‖fderiv ℝ g u v - fderiv ℝ g u0 v‖ ≤ (B / (2 * ρ ^ 2)) * ‖u - u0‖ * ‖v‖ := by
  have hg_diff : ∀ w ∈ closedBall u0 (4 * ρ), DifferentiableAt ℂ g w :=
    fun w hw => hg.differentiableAt (hU.mem_nhds (hball hw))
  have hline := hol_deriv_bound hU hg hρ hball hbound
  have hfderiv_eq : ∀ w ∈ closedBall u0 (4 * ρ), ∀ v : HChartSpace d,
      fderiv ℝ g w v = fderiv ℂ g w v := by
    intro w hw v
    rw [((hg_diff w hw).hasFDerivAt.restrictScalars ℝ).fderiv]
    rfl
  intro u hu v
  by_cases hv : v = 0
  · simp [hv]
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let r1 : ℝ := 2 * ρ / ‖v‖
    have hr1 : 0 < r1 := div_pos (by linarith) hnv
    let k : ℂ → (Fin (n + 1) → ℂ) := fun z => g (u + z • v) - g (u0 + z • v)
    have hu_le : ‖u - u0‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    have hmem_seg : ∀ z ∈ closedBall (0 : ℂ) r1, ∀ s ∈ Icc (0 : ℝ) 1,
        u0 + z • v + (s : ℂ) • (u - u0) ∈ closedBall u0 (3 * ρ) := by
      intro z hz s hs
      have hzle : ‖z‖ ≤ r1 := by simpa [Metric.mem_closedBall] using hz
      have hzv : ‖z • v‖ ≤ 2 * ρ := by
        rw [norm_smul]
        calc ‖z‖ * ‖v‖ ≤ r1 * ‖v‖ := mul_le_mul_of_nonneg_right hzle (norm_nonneg v)
          _ = 2 * ρ := div_mul_cancel₀ (2 * ρ) (ne_of_gt hnv)
      have hsle : ‖(s : ℂ) • (u - u0)‖ ≤ ρ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1]
        calc s * ‖u - u0‖ ≤ 1 * ρ := mul_le_mul hs.2 hu_le (norm_nonneg _) zero_le_one
          _ = ρ := one_mul ρ
      rw [Metric.mem_closedBall, dist_eq_norm]
      calc ‖u0 + z • v + (s : ℂ) • (u - u0) - u0‖
          = ‖z • v + (s : ℂ) • (u - u0)‖ := by abel_nf
        _ ≤ ‖z • v‖ + ‖(s : ℂ) • (u - u0)‖ := norm_add_le _ _
        _ ≤ 2 * ρ + ρ := add_le_add hzv hsle
        _ = 3 * ρ := by ring
    have hk_diff : DifferentiableOn ℂ k (closedBall (0 : ℂ) r1) := by
      intro z hz
      have h1mem : u + z • v ∈ closedBall u0 (4 * ρ) := by
        have hseg1 := hmem_seg z hz 1 ⟨zero_le_one, le_rfl⟩
        have heq : u0 + z • v + ((1 : ℝ) : ℂ) • (u - u0) = u + z • v := by simp; abel
        rw [heq] at hseg1
        exact closedBall_subset_closedBall (by linarith) hseg1
      have h0mem : u0 + z • v ∈ closedBall u0 (4 * ρ) := by
        have hseg0 := hmem_seg z hz 0 ⟨le_rfl, zero_le_one⟩
        have heq : u0 + z • v + ((0 : ℝ) : ℂ) • (u - u0) = u0 + z • v := by simp
        rw [heq] at hseg0
        exact closedBall_subset_closedBall (by linarith) hseg0
      have hd1 : DifferentiableAt ℂ (fun z : ℂ => g (u + z • v)) z :=
        (hg_diff _ h1mem).comp z ((differentiableAt_const u).add (differentiableAt_id.smul_const v))
      have hd0 : DifferentiableAt ℂ (fun z : ℂ => g (u0 + z • v)) z :=
        (hg_diff _ h0mem).comp z ((differentiableAt_const u0).add (differentiableAt_id.smul_const v))
      exact (hd1.sub hd0).differentiableWithinAt
    have hk_bd : ∀ z ∈ sphere (0 : ℂ) r1, ‖k z‖ ≤ (B / ρ) * ‖u - u0‖ := by
      intro z hz
      have hzcb : z ∈ closedBall (0 : ℂ) r1 := sphere_subset_closedBall hz
      let seg : ℝ → (Fin (n + 1) → ℂ) := fun s => g (u0 + z • v + (s : ℂ) • (u - u0))
      have hseg_d : ∀ s ∈ Icc (0 : ℝ) 1,
          HasDerivAt seg (fderiv ℂ g (u0 + z • v + (s : ℂ) • (u - u0)) (u - u0)) s := by
        intro s hs
        have hmem4 := closedBall_subset_closedBall (by linarith : 3 * ρ ≤ 4 * ρ) (hmem_seg z hzcb s hs)
        have hlin : HasDerivAt (fun t : ℝ => u0 + z • v + (t : ℂ) • (u - u0)) (u - u0) s := by
          have hsm : HasDerivAt (fun t : ℝ => (t : ℂ) • (u - u0)) ((1 : ℂ) • (u - u0)) s :=
            Complex.ofRealCLM.hasDerivAt.smul_const (u - u0)
          simpa using hsm.const_add (u0 + z • v)
        exact ((hg_diff _ hmem4).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hlin
      have hseg_norm : ∀ s ∈ Icc (0 : ℝ) 1, ‖deriv seg s‖ ≤ (B / ρ) * ‖u - u0‖ := by
        intro s hs
        rw [(hseg_d s hs).deriv]
        exact hline _ (hmem_seg z hzcb s hs) (u - u0)
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun s hs => (hseg_d s hs).differentiableAt)
        (fun s hs => hseg_norm s hs) (convex_Icc 0 1)
        (by simp : (0 : ℝ) ∈ Icc 0 1) (by simp : (1 : ℝ) ∈ Icc 0 1)
      have hseg1 : seg 1 = g (u + z • v) := by simp [seg]; abel_nf
      have hseg0 : seg 0 = g (u0 + z • v) := by simp [seg]
      rw [hseg1, hseg0] at hmvt
      simpa [k] using hmvt
    have hk_der0 : HasDerivAt k (fderiv ℂ g u v - fderiv ℂ g u0 v) 0 :=
      (hasDerivAt_line_C (hg_diff u (closedBall_subset_closedBall (by linarith) hu))).sub
        (hasDerivAt_line_C (hg_diff u0 (mem_closedBall_self (by linarith))))
    have hres := cauchy_norm_deriv_le hr1 hk_diff hk_bd
    rw [hk_der0.deriv] at hres
    rw [hfderiv_eq u (closedBall_subset_closedBall (by linarith) hu) v,
      hfderiv_eq u0 (mem_closedBall_self (by linarith)) v]
    calc ‖fderiv ℂ g u v - fderiv ℂ g u0 v‖
        ≤ (B / ρ) * ‖u - u0‖ / r1 := hres
      _ = (B / (2 * ρ ^ 2)) * ‖u - u0‖ * ‖v‖ := by
          simp only [r1]; field_simp [ne_of_gt hρ, ne_of_gt hnv]

private lemma hol_seg_c2_bound {n d : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} (hU : IsOpen U) (hg : DifferentiableOn ℂ g U)
    {u0 : HChartSpace d} {ρ B : ℝ} (hρ : 0 < ρ)
    (hball : closedBall u0 (4 * ρ) ⊆ U)
    (hbound : ∀ w ∈ closedBall u0 (4 * ρ), ‖g w‖ ≤ B)
    {u : HChartSpace d} (hu : u ∈ closedBall u0 ρ)
    {v : HChartSpace d} (hv_le : ‖v‖ ≤ ρ) :
    (∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (2 : ℕ) (fun s : ℝ => g (u + (s : ℂ) • v)) t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => g (u + (s : ℂ) • v)) (fderiv ℝ g (u + (t : ℂ) • v) v) t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      ‖deriv (deriv (fun s : ℝ => g (u + (s : ℂ) • v))) t‖ ≤ (2 * B / ρ ^ 2) * ‖v‖ ^ 2) := by
  have hg_diff : ∀ w ∈ closedBall u0 (4 * ρ), DifferentiableAt ℂ g w :=
    fun w hw => hg.differentiableAt (hU.mem_nhds (hball hw))
  have hu_le : ‖u - u0‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
  let F : ℂ → (Fin (n + 1) → ℂ) := fun z => g (u + z • v)
  have hF_open : DifferentiableOn ℂ F (ball (0 : ℂ) 3) := by
    intro z hz
    have hzn : ‖z‖ < 3 := by simpa [Metric.mem_ball] using hz
    have hmem : u + z • v ∈ closedBall u0 (4 * ρ) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hzv : ‖z • v‖ ≤ 3 * ρ := by
        rw [norm_smul]
        exact mul_le_mul (le_of_lt hzn) hv_le (norm_nonneg v) (by positivity)
      calc ‖u + z • v - u0‖ = ‖(u - u0) + z • v‖ := by abel_nf
        _ ≤ ‖u - u0‖ + ‖z • v‖ := norm_add_le _ _
        _ ≤ ρ + 3 * ρ := add_le_add hu_le hzv
        _ = 4 * ρ := by ring
    exact ((hg_diff _ hmem).comp z
      ((differentiableAt_const u).add (differentiableAt_id.smul_const v))).differentiableWithinAt
  have hF_c2 : ContDiffOn ℂ (2 : ℕ) F (ball (0 : ℂ) 3) := hF_open.contDiffOn isOpen_ball
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have hmem : (t : ℂ) ∈ ball (0 : ℂ) 3 := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht.1]
      linarith [ht.2]
    have h1 : ContDiffAt ℝ (2 : ℕ) F (t : ℂ) :=
      (hF_c2.contDiffAt (isOpen_ball.mem_nhds hmem)).restrict_scalars ℝ
    exact h1.comp t Complex.ofRealCLM.contDiff.contDiffAt
  · intro t ht
    have hmem4 : u + (t : ℂ) • v ∈ closedBall u0 (4 * ρ) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have htv : ‖(t : ℂ) • v‖ ≤ ρ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        calc t * ‖v‖ ≤ 1 * ρ := mul_le_mul ht.2 hv_le (norm_nonneg v) zero_le_one
          _ = ρ := one_mul ρ
      calc ‖u + (t : ℂ) • v - u0‖ = ‖(u - u0) + (t : ℂ) • v‖ := by abel_nf
        _ ≤ ‖u - u0‖ + ‖(t : ℂ) • v‖ := norm_add_le _ _
        _ ≤ ρ + ρ := add_le_add hu_le htv
        _ ≤ 4 * ρ := by linarith
    have hlin : HasDerivAt (fun s : ℝ => u + (s : ℂ) • v) v t := by
      simpa using (Complex.ofRealCLM.hasDerivAt.smul_const v).const_add u
    exact ((hg_diff _ hmem4).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hlin
  · intro t ht
    by_cases hv0 : v = 0
    · have hconst : (fun s : ℝ => g (u + (s : ℂ) • v)) = fun _ => g u := by
        ext s; simp [hv0]
      rw [hconst]
      simp [hv0]
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let ut := u + (t : ℂ) • v
      have hut_le : ‖ut - u0‖ ≤ 2 * ρ := by
        have htv : ‖(t : ℂ) • v‖ ≤ ρ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
          calc t * ‖v‖ ≤ 1 * ρ := mul_le_mul ht.2 hv_le (norm_nonneg v) zero_le_one
            _ = ρ := one_mul ρ
        calc ‖ut - u0‖ = ‖(u - u0) + (t : ℂ) • v‖ := by simp only [ut]; abel_nf
          _ ≤ ‖u - u0‖ + ‖(t : ℂ) • v‖ := norm_add_le _ _
          _ ≤ ρ + ρ := add_le_add hu_le htv
          _ = 2 * ρ := by ring
      let r2 : ℝ := ρ / ‖v‖
      have hr2 : 0 < r2 := div_pos hρ hnv
      let Ft : ℂ → (Fin (n + 1) → ℂ) := fun z => g (ut + z • v)
      have hFt_mem : ∀ z ∈ closedBall (0 : ℂ) r2, ut + z • v ∈ closedBall u0 (4 * ρ) := by
        intro z hz
        have hzle : ‖z‖ ≤ r2 := by simpa [Metric.mem_closedBall] using hz
        have hzv : ‖z • v‖ ≤ ρ := by
          rw [norm_smul]
          calc ‖z‖ * ‖v‖ ≤ r2 * ‖v‖ := mul_le_mul_of_nonneg_right hzle (norm_nonneg v)
            _ = ρ := div_mul_cancel₀ ρ (ne_of_gt hnv)
        rw [Metric.mem_closedBall, dist_eq_norm]
        calc ‖ut + z • v - u0‖ = ‖(ut - u0) + z • v‖ := by abel_nf
          _ ≤ ‖ut - u0‖ + ‖z • v‖ := norm_add_le _ _
          _ ≤ 2 * ρ + ρ := add_le_add hut_le hzv
          _ ≤ 4 * ρ := by linarith
      have hFt_diff : DifferentiableOn ℂ Ft (closedBall (0 : ℂ) r2) := fun z hz =>
        ((hg_diff _ (hFt_mem z hz)).comp z
          ((differentiableAt_const ut).add (differentiableAt_id.smul_const v))).differentiableWithinAt
      have hFt_bd : ∀ z ∈ sphere (0 : ℂ) r2, ‖Ft z‖ ≤ B :=
        fun z hz => hbound _ (hFt_mem z (sphere_subset_closedBall hz))
      have hFt_an : AnalyticOnNhd ℂ Ft (ball (0 : ℂ) r2) :=
        (hFt_diff.mono ball_subset_closedBall).analyticOnNhd isOpen_ball
      have hshift : (fun s : ℝ => g (u + (s : ℂ) • v)) = fun s : ℝ => Ft ((s - t : ℝ) : ℂ) := by
        ext s
        simp only [Ft, ut, Complex.ofReal_sub, sub_smul]
        congr 1
        abel
      have hderiv1 : ∀ᶠ s in 𝓝 t,
          deriv (fun r : ℝ => g (u + (r : ℂ) • v)) s = deriv Ft ((s - t : ℝ) : ℂ) := by
        have hopen : IsOpen {s : ℝ | |s - t| < r2} :=
          isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
        filter_upwards [hopen.mem_nhds (by simpa using hr2)] with s hs
        have hball_s : ((s - t : ℝ) : ℂ) ∈ ball (0 : ℂ) r2 := by
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
          exact hs
        have hdFt : HasFDerivAt Ft
            (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv Ft ((s - t : ℝ) : ℂ)))
            ((s - t : ℝ) : ℂ) :=
          ((hFt_an _ hball_s).differentiableAt.hasDerivAt).hasFDerivAt
        have hdReal : HasDerivAt (fun r : ℝ => ((r - t : ℝ) : ℂ)) (1 : ℂ) s := by
          have hsub : HasDerivAt (fun r : ℝ => r - t) (1 : ℝ) s := (hasDerivAt_id s).sub_const t
          have hcomp := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hsub
          simpa [Function.comp_def] using hcomp
        have hcomp := (hdFt.restrictScalars ℝ).comp_hasDerivAt s hdReal
        rw [hshift]
        simpa [Function.comp_def] using hcomp.deriv
      have hdFt' : HasFDerivAt (deriv Ft)
          (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv (deriv Ft) 0)) 0 :=
        ((hFt_an.deriv 0 (Metric.mem_ball_self hr2)).differentiableAt.hasDerivAt).hasFDerivAt
      have hdReal0 : HasDerivAt (fun r : ℝ => ((r - t : ℝ) : ℂ)) (1 : ℂ) t := by
        have hsub : HasDerivAt (fun r : ℝ => r - t) (1 : ℝ) t := (hasDerivAt_id t).sub_const t
        have hcomp := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hsub
        simpa [Function.comp_def] using hcomp
      have hcomp2 : HasDerivAt (fun s : ℝ => deriv Ft ((s - t : ℝ) : ℂ))
          (deriv (deriv Ft) 0) t := by
        have hdFt'0 := hdFt'.restrictScalars ℝ
        rw [show (0 : ℂ) = ((t - t : ℝ) : ℂ) by simp] at hdFt'0
        have h := hdFt'0.comp_hasDerivAt t hdReal0
        simpa [Function.comp_def] using h
      have hder2_eq : deriv (deriv (fun s : ℝ => g (u + (s : ℂ) • v))) t = iteratedDeriv 2 Ft 0 := by
        rw [Filter.EventuallyEq.deriv_eq hderiv1, hcomp2.deriv, iteratedDeriv_succ, iteratedDeriv_one]
      rw [hder2_eq]
      have hbd2 := cauchy_norm_deriv2_le hr2 hFt_diff hFt_bd
      calc ‖iteratedDeriv 2 Ft 0‖ ≤ 2 * B / r2 ^ 2 := hbd2
        _ = (2 * B / ρ ^ 2) * ‖v‖ ^ 2 := by
            simp only [r2]; field_simp [ne_of_gt hρ, ne_of_gt hnv]

-- Section 4: 1D C^2 derivatives for projPt and frobDistSq

private lemma hasDerivAt_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} {f' : ι → E} {t : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun r => ∑ i ∈ s, f i r) (∑ i ∈ s, f' i) t := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const t (0 : E)
  | @insert a u hau ih =>
    have hfun : (fun r => ∑ i ∈ insert a u, f i r) =
        fun r => f a r + ∑ i ∈ u, f i r := by
      ext r
      exact Finset.sum_insert hau
    rw [hfun, Finset.sum_insert hau]
    exact (hf a (Finset.mem_insert_self a u)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma contDiffAt_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {t : ℝ} (hf : ContDiffAt ℝ (2 : ℕ) f t) :
    DifferentiableAt ℝ (deriv f) t := by
  have h1 : ContDiffAt ℝ (1 : ℕ) (fun s => fderiv ℝ f s 1) t :=
    (hf.fderiv_right (m := (1 : ℕ)) (by norm_num)).clm_apply contDiffAt_const
  exact h1.differentiableAt (by norm_num)

private lemma deriv_mul_c2 {f h : ℝ → ℂ} {t : ℝ}
    (hf : ContDiffAt ℝ (2 : ℕ) f t) (hh : ContDiffAt ℝ (2 : ℕ) h t) :
    deriv (fun s => f s * h s) t = deriv f t * h t + f t * deriv h t ∧
    deriv (deriv (fun s => f s * h s)) t =
      deriv (deriv f) t * h t + 2 * deriv f t * deriv h t + f t * deriv (deriv h) t := by
  have h1 : ∀ᶠ s in 𝓝 t,
      deriv (fun r => f r * h r) s = deriv f s * h s + f s * deriv h s := by
    filter_upwards [hf.eventually (by norm_num), hh.eventually (by norm_num)] with s hfs hhs
    exact ((hfs.differentiableAt (by norm_num)).hasDerivAt.mul
      (hhs.differentiableAt (by norm_num)).hasDerivAt).deriv
  refine ⟨h1.self_of_nhds, ?_⟩
  rw [Filter.EventuallyEq.deriv_eq h1]
  have hdf' := (contDiffAt_deriv hf).hasDerivAt
  have hdh' := (contDiffAt_deriv hh).hasDerivAt
  have hdf := (hf.differentiableAt (by norm_num)).hasDerivAt
  have hdh := (hh.differentiableAt (by norm_num)).hasDerivAt
  have htot : HasDerivAt (fun s => deriv f s * h s + f s * deriv h s)
      ((deriv (deriv f) t * h t + deriv f t * deriv h t) +
       (deriv f t * deriv h t + f t * deriv (deriv h) t)) t :=
    (hdf'.mul hdh).add (hdf.mul hdh')
  rw [htot.deriv]
  ring

private lemma deriv_div_c2 {N D : ℝ → ℂ} {t : ℝ}
    (hN : ContDiffAt ℝ (2 : ℕ) N t) (hD : ContDiffAt ℝ (2 : ℕ) D t) (hD0 : D t ≠ 0) :
    deriv (fun s => N s / D s) t = (deriv N t * D t - N t * deriv D t) / D t ^ 2 ∧
    deriv (deriv (fun s => N s / D s)) t =
      ((deriv (deriv N) t * D t - N t * deriv (deriv D) t) * D t -
        2 * (deriv N t * D t - N t * deriv D t) * deriv D t) / D t ^ 3 := by
  have hDne : ∀ᶠ s in 𝓝 t, D s ≠ 0 := hD.continuousAt.eventually_ne hD0
  have h1 : ∀ᶠ s in 𝓝 t,
      deriv (fun r => N r / D r) s = (deriv N s * D s - N s * deriv D s) / D s ^ 2 := by
    filter_upwards [hN.eventually (by norm_num), hD.eventually (by norm_num), hDne] with s hNs hDs hD0s
    exact ((hNs.differentiableAt (by norm_num)).hasDerivAt.div
      (hDs.differentiableAt (by norm_num)).hasDerivAt hD0s).deriv
  refine ⟨h1.self_of_nhds, ?_⟩
  rw [Filter.EventuallyEq.deriv_eq h1]
  have hdN' := (contDiffAt_deriv hN).hasDerivAt
  have hdD' := (contDiffAt_deriv hD).hasDerivAt
  have hdN := (hN.differentiableAt (by norm_num)).hasDerivAt
  have hdD := (hD.differentiableAt (by norm_num)).hasDerivAt
  have hnum : HasDerivAt (fun s => deriv N s * D s - N s * deriv D s)
      (deriv (deriv N) t * D t - N t * deriv (deriv D) t) t := by
    have h : HasDerivAt (fun s => deriv N s * D s - N s * deriv D s)
        ((deriv (deriv N) t * D t + deriv N t * deriv D t) -
         (deriv N t * deriv D t + N t * deriv (deriv D) t)) t :=
      (hdN'.mul hdD).sub (hdN.mul hdD')
    have heq : (deriv (deriv N) t * D t + deriv N t * deriv D t) -
        (deriv N t * deriv D t + N t * deriv (deriv D) t) =
        deriv (deriv N) t * D t - N t * deriv (deriv D) t := by ring
    rwa [heq] at h
  have hden : HasDerivAt (fun s => D s ^ 2) (2 * D t * deriv D t) t := by
    have h : HasDerivAt (fun s => D s ^ 2) (((2 : ℕ) : ℂ) * D t ^ (2 - 1) * deriv D t) t :=
      hdD.pow 2
    have heq : ((2 : ℕ) : ℂ) * D t ^ (2 - 1) * deriv D t = 2 * D t * deriv D t := by
      norm_num
    rwa [heq] at h
  have htot : HasDerivAt (fun s => (deriv N s * D s - N s * deriv D s) / D s ^ 2)
      (((deriv (deriv N) t * D t - N t * deriv (deriv D) t) * D t ^ 2 -
        (deriv N t * D t - N t * deriv D t) * (2 * D t * deriv D t)) / (D t ^ 2) ^ 2) t :=
    hnum.div hden (pow_ne_zero 2 hD0)
  rw [htot.deriv]
  field_simp [hD0]

private lemma deriv_star_c2 {f : ℝ → ℂ} {t : ℝ} (hf : ContDiffAt ℝ (2 : ℕ) f t) :
    deriv (fun s => star (f s)) t = star (deriv f t) ∧
    deriv (deriv (fun s => star (f s))) t = star (deriv (deriv f) t) := by
  have h1 : ∀ᶠ s in 𝓝 t, deriv (fun r => star (f r)) s = star (deriv f s) := by
    filter_upwards [hf.eventually (by norm_num)] with s hfs
    have h := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s (hfs.differentiableAt (by norm_num)).hasDerivAt
    simpa [Function.comp_def] using h.deriv
  refine ⟨h1.self_of_nhds, ?_⟩
  rw [Filter.EventuallyEq.deriv_eq h1]
  have h := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (contDiffAt_deriv hf).hasDerivAt
  simpa [Function.comp_def] using h.deriv

private lemma deriv_apply_c2 {ι : Type*} [Fintype ι] {f : ℝ → ι → ℂ} {t : ℝ}
    (hf : ContDiffAt ℝ (2 : ℕ) f t) (i : ι) :
    ContDiffAt ℝ (2 : ℕ) (fun s => f s i) t ∧
    deriv (fun s => f s i) t = deriv f t i ∧
    deriv (deriv (fun s => f s i)) t = deriv (deriv f) t i := by
  let proj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) i
  have hcd : ContDiffAt ℝ (2 : ℕ) (fun s => f s i) t := proj.contDiff.contDiffAt.comp t hf
  have h1 : ∀ᶠ s in 𝓝 t, deriv (fun r => f r i) s = deriv f s i := by
    filter_upwards [hf.eventually (by norm_num)] with s hfs
    have h := proj.hasFDerivAt.comp_hasDerivAt s (hfs.differentiableAt (by norm_num)).hasDerivAt
    simpa [Function.comp_def, proj] using h.deriv
  refine ⟨hcd, h1.self_of_nhds, ?_⟩
  rw [Filter.EventuallyEq.deriv_eq h1]
  have h := proj.hasFDerivAt.comp_hasDerivAt t (contDiffAt_deriv hf).hasDerivAt
  simpa [Function.comp_def, proj] using h.deriv

private lemma deriv_frobDistSq_c2 {n : ℕ} {α : ℝ → HSpace n} {y : HSpace n} {t : ℝ}
    (hα : ContDiffAt ℝ (2 : ℕ) α t) :
    HasDerivAt (fun s => frobDistSq (α s) y) (2 * frobInner (α t - y) (deriv α t)) t ∧
    HasDerivAt (deriv (fun s => frobDistSq (α s) y))
      (2 * frobSq (deriv α t) + 2 * frobInner (α t - y) (deriv (deriv α) t)) t := by
  have hterm : ∀ s : ℝ, ContDiffAt ℝ (2 : ℕ) α s →
      HasDerivAt (fun r => frobDistSq (α r) y) (2 * frobInner (α s - y) (deriv α s)) s := by
    intro s hαs
    have hfun : (fun r => frobDistSq (α r) y) =
        fun r => ∑ p : Fin (n + 1) × Fin (n + 1),
          (((α r p).re - (y p).re) ^ 2 + ((α r p).im - (y p).im) ^ 2) := by
      ext r
      simp only [frobDistSq, frobSq, frobInner, Pi.sub_apply, Complex.sub_re, Complex.sub_im]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hfun]
    have hsum : HasDerivAt
        (fun r => ∑ p : Fin (n + 1) × Fin (n + 1),
          (((α r p).re - (y p).re) ^ 2 + ((α r p).im - (y p).im) ^ 2))
        (∑ p : Fin (n + 1) × Fin (n + 1),
          (2 * ((α s p).re - (y p).re) * (deriv α s p).re +
           2 * ((α s p).im - (y p).im) * (deriv α s p).im)) s := by
      refine hasDerivAt_finset_sum Finset.univ fun p _ => ?_
      have hp := deriv_apply_c2 hαs p
      have hdp := (hp.1.differentiableAt (by norm_num)).hasDerivAt
      rw [hp.2.1] at hdp
      have hre : HasDerivAt (fun r => (α r p).re - (y p).re) (deriv α s p).re s := by
        simpa [Function.comp_def] using (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hdp).sub_const (y p).re
      have him : HasDerivAt (fun r => (α r p).im - (y p).im) (deriv α s p).im s := by
        simpa [Function.comp_def] using (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hdp).sub_const (y p).im
      have hre2 : HasDerivAt (fun r => ((α r p).re - (y p).re) ^ 2)
          (2 * ((α s p).re - (y p).re) * (deriv α s p).re) s := by
        have h : HasDerivAt (fun r => ((α r p).re - (y p).re) ^ 2)
            (((2 : ℕ) : ℝ) * ((α s p).re - (y p).re) ^ (2 - 1) * (deriv α s p).re) s := hre.pow 2
        have heq : ((2 : ℕ) : ℝ) * ((α s p).re - (y p).re) ^ (2 - 1) * (deriv α s p).re =
            2 * ((α s p).re - (y p).re) * (deriv α s p).re := by norm_num
        rwa [heq] at h
      have him2 : HasDerivAt (fun r => ((α r p).im - (y p).im) ^ 2)
          (2 * ((α s p).im - (y p).im) * (deriv α s p).im) s := by
        have h : HasDerivAt (fun r => ((α r p).im - (y p).im) ^ 2)
            (((2 : ℕ) : ℝ) * ((α s p).im - (y p).im) ^ (2 - 1) * (deriv α s p).im) s := him.pow 2
        have heq : ((2 : ℕ) : ℝ) * ((α s p).im - (y p).im) ^ (2 - 1) * (deriv α s p).im =
            2 * ((α s p).im - (y p).im) * (deriv α s p).im := by norm_num
        rwa [heq] at h
      exact hre2.add him2
    convert hsum using 1
    unfold frobInner
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by
      simp only [Pi.sub_apply, Complex.sub_re, Complex.sub_im]
      ring
  have hd1 := hterm t hα
  have hev : ∀ᶠ s in 𝓝 t,
      deriv (fun r => frobDistSq (α r) y) s = 2 * frobInner (α s - y) (deriv α s) := by
    filter_upwards [hα.eventually (by norm_num)] with s hαs
    exact (hterm s hαs).deriv
  refine ⟨hd1, ?_⟩
  refine (Filter.EventuallyEq.hasDerivAt_iff hev).mpr ?_
  have hfun2 : (fun s => 2 * frobInner (α s - y) (deriv α s)) =
      fun s => ∑ p : Fin (n + 1) × Fin (n + 1),
        (2 * (((α s p).re - (y p).re) * (deriv α s p).re +
              ((α s p).im - (y p).im) * (deriv α s p).im)) := by
    ext s
    unfold frobInner
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by
      simp only [Pi.sub_apply, Complex.sub_re, Complex.sub_im]
  rw [hfun2]
  have hsum2 : HasDerivAt
      (fun s => ∑ p : Fin (n + 1) × Fin (n + 1),
        (2 * (((α s p).re - (y p).re) * (deriv α s p).re +
              ((α s p).im - (y p).im) * (deriv α s p).im)))
      (∑ p : Fin (n + 1) × Fin (n + 1),
        (2 * ((deriv α t p).re ^ 2 + (deriv α t p).im ^ 2) +
         2 * (((α t p).re - (y p).re) * (deriv (deriv α) t p).re +
              ((α t p).im - (y p).im) * (deriv (deriv α) t p).im))) t := by
    refine hasDerivAt_finset_sum Finset.univ fun p _ => ?_
    have hp := deriv_apply_c2 hα p
    have hdp := (hp.1.differentiableAt (by norm_num)).hasDerivAt
    rw [hp.2.1] at hdp
    have hdp' : HasDerivAt (fun s => deriv α s p) (deriv (deriv α) t p) t := by
      have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) × Fin (n + 1) => ℂ) p).hasFDerivAt.comp_hasDerivAt t
        (contDiffAt_deriv hα).hasDerivAt
      simpa [Function.comp_def] using h
    have hre : HasDerivAt (fun r => (α r p).re - (y p).re) (deriv α t p).re t := by
      simpa [Function.comp_def] using (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hdp).sub_const (y p).re
    have him : HasDerivAt (fun r => (α r p).im - (y p).im) (deriv α t p).im t := by
      simpa [Function.comp_def] using (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hdp).sub_const (y p).im
    have hre' : HasDerivAt (fun r => (deriv α r p).re) (deriv (deriv α) t p).re t := by
      simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hdp'
    have him' : HasDerivAt (fun r => (deriv α r p).im) (deriv (deriv α) t p).im t := by
      simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hdp'
    have hcomb : HasDerivAt
        (fun s => 2 * (((α s p).re - (y p).re) * (deriv α s p).re +
              ((α s p).im - (y p).im) * (deriv α s p).im))
        (2 * (((deriv α t p).re * (deriv α t p).re + ((α t p).re - (y p).re) * (deriv (deriv α) t p).re) +
              ((deriv α t p).im * (deriv α t p).im + ((α t p).im - (y p).im) * (deriv (deriv α) t p).im))) t :=
      ((hre.mul hre').add (him.mul him')).const_mul 2
    have heq : 2 * (((deriv α t p).re * (deriv α t p).re + ((α t p).re - (y p).re) * (deriv (deriv α) t p).re) +
              ((deriv α t p).im * (deriv α t p).im + ((α t p).im - (y p).im) * (deriv (deriv α) t p).im)) =
        2 * ((deriv α t p).re ^ 2 + (deriv α t p).im ^ 2) +
         2 * (((α t p).re - (y p).re) * (deriv (deriv α) t p).re +
              ((α t p).im - (y p).im) * (deriv (deriv α) t p).im) := by ring
    rwa [heq] at hcomb
  have hsum_eq :
      (∑ p : Fin (n + 1) × Fin (n + 1),
        (2 * ((deriv α t p).re ^ 2 + (deriv α t p).im ^ 2) +
         2 * (((α t p).re - (y p).re) * (deriv (deriv α) t p).re +
              ((α t p).im - (y p).im) * (deriv (deriv α) t p).im))) =
      2 * frobSq (deriv α t) + 2 * frobInner (α t - y) (deriv (deriv α) t) := by
    unfold frobSq frobInner
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by
      simp only [Pi.sub_apply, Complex.sub_re, Complex.sub_im]
      ring
  rwa [hsum_eq] at hsum2

private lemma projPt_comp_deriv2_bound {n : ℕ} {γ : ℝ → Fin (n + 1) → ℂ} {t m0 B C1 C2 s : ℝ}
    (hγ : ContDiffAt ℝ (2 : ℕ) γ t) (hm0 : 0 < m0) (hB : 0 ≤ B) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hs : 0 ≤ s)
    (hm_bd : m0 ≤ ‖γ t‖) (hB_bd : ‖γ t‖ ≤ B)
    (h1_bd : ‖deriv γ t‖ ≤ C1 * s) (h2_bd : ‖deriv (deriv γ) t‖ ≤ C2 * s ^ 2) :
    ContDiffAt ℝ (2 : ℕ) (fun r => projPt (γ r)) t ∧
    ‖deriv (deriv (fun r => projPt (γ r))) t‖ ≤
      (((2 * B * C2 + 2 * C1 ^ 2) * (((n + 1 : ℕ) : ℝ) * B ^ 2) +
        B ^ 2 * (((n + 1 : ℕ) : ℝ) * (2 * B * C2 + 2 * C1 ^ 2))) * (((n + 1 : ℕ) : ℝ) * B ^ 2) +
       2 * ((2 * B * C1) * (((n + 1 : ℕ) : ℝ) * B ^ 2) +
            B ^ 2 * (((n + 1 : ℕ) : ℝ) * (2 * B * C1))) *
            (((n + 1 : ℕ) : ℝ) * (2 * B * C1))) / m0 ^ 6 * s ^ 2 := by
  have hγ_ne : γ t ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hm_bd
    linarith
  have hcd : ContDiffAt ℝ (2 : ℕ) (fun r => projPt (γ r)) t :=
    (contDiffAt_projPt hγ_ne).comp t hγ
  refine ⟨hcd, ?_⟩
  have hpair_bd : ∀ a b : Fin (n + 1),
      let P := fun r => γ r a * star (γ r b)
      ContDiffAt ℝ (2 : ℕ) P t ∧
      ‖P t‖ ≤ B ^ 2 ∧
      ‖deriv P t‖ ≤ 2 * B * C1 * s ∧
      ‖deriv (deriv P) t‖ ≤ (2 * B * C2 + 2 * C1 ^ 2) * s ^ 2 := by
    intro a b
    have ha := deriv_apply_c2 hγ a
    have hb := deriv_apply_c2 hγ b
    have hsb_cd : ContDiffAt ℝ (2 : ℕ) (fun r => star (γ r b)) t :=
      Complex.conjCLE.contDiff.contDiffAt.comp t hb.1
    have hsb := deriv_star_c2 hb.1
    have hmul := deriv_mul_c2 ha.1 hsb_cd
    have hga : ‖γ t a‖ ≤ B := (norm_le_pi_norm (γ t) a).trans hB_bd
    have hgb : ‖γ t b‖ ≤ B := (norm_le_pi_norm (γ t) b).trans hB_bd
    have hga1 : ‖deriv (fun r => γ r a) t‖ ≤ C1 * s := by
      rw [ha.2.1]; exact (norm_le_pi_norm (deriv γ t) a).trans h1_bd
    have hgb1 : ‖deriv (fun r => star (γ r b)) t‖ ≤ C1 * s := by
      rw [hsb.1, norm_star, hb.2.1]; exact (norm_le_pi_norm (deriv γ t) b).trans h1_bd
    have hga2 : ‖deriv (deriv (fun r => γ r a)) t‖ ≤ C2 * s ^ 2 := by
      rw [ha.2.2]; exact (norm_le_pi_norm (deriv (deriv γ) t) a).trans h2_bd
    have hgb2 : ‖deriv (deriv (fun r => star (γ r b))) t‖ ≤ C2 * s ^ 2 := by
      rw [hsb.2, norm_star, hb.2.2]; exact (norm_le_pi_norm (deriv (deriv γ) t) b).trans h2_bd
    refine ⟨ha.1.mul hsb_cd, ?_, ?_, ?_⟩
    · rw [norm_mul, norm_star, sq]; exact mul_le_mul hga hgb (norm_nonneg _) hB
    · rw [hmul.1]
      calc ‖deriv (fun r => γ r a) t * star (γ t b) + γ t a * deriv (fun r => star (γ r b)) t‖
          ≤ ‖deriv (fun r => γ r a) t * star (γ t b)‖ + ‖γ t a * deriv (fun r => star (γ r b)) t‖ :=
            norm_add_le _ _
        _ = ‖deriv (fun r => γ r a) t‖ * ‖γ t b‖ + ‖γ t a‖ * ‖deriv (fun r => star (γ r b)) t‖ := by
            rw [norm_mul, norm_star, norm_mul]
        _ ≤ (C1 * s) * B + B * (C1 * s) :=
            add_le_add (mul_le_mul hga1 hgb (norm_nonneg _) (by positivity))
              (mul_le_mul hga hgb1 (norm_nonneg _) hB)
        _ = 2 * B * C1 * s := by ring
    · rw [hmul.2]
      have hT1 : ‖deriv (deriv (fun r => γ r a)) t * star (γ t b)‖ ≤ (C2 * s ^ 2) * B := by
        rw [norm_mul, norm_star]; exact mul_le_mul hga2 hgb (norm_nonneg _) (by positivity)
      have hT2 : ‖2 * deriv (fun r => γ r a) t * deriv (fun r => star (γ r b)) t‖ ≤ 2 * (C1 * s) * (C1 * s) := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hga1 zero_le_two) hgb1 (norm_nonneg _) (by positivity)
      have hT3 : ‖γ t a * deriv (deriv (fun r => star (γ r b))) t‖ ≤ B * (C2 * s ^ 2) := by
        rw [norm_mul]; exact mul_le_mul hga hgb2 (norm_nonneg _) hB
      calc ‖deriv (deriv (fun r => γ r a)) t * star (γ t b) +
            2 * deriv (fun r => γ r a) t * deriv (fun r => star (γ r b)) t +
            γ t a * deriv (deriv (fun r => star (γ r b))) t‖
          ≤ ‖deriv (deriv (fun r => γ r a)) t * star (γ t b) +
              2 * deriv (fun r => γ r a) t * deriv (fun r => star (γ r b)) t‖ +
            ‖γ t a * deriv (deriv (fun r => star (γ r b))) t‖ := norm_add_le _ _
        _ ≤ ‖deriv (deriv (fun r => γ r a)) t * star (γ t b)‖ +
            ‖2 * deriv (fun r => γ r a) t * deriv (fun r => star (γ r b)) t‖ +
            ‖γ t a * deriv (deriv (fun r => star (γ r b))) t‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ (C2 * s ^ 2) * B + 2 * (C1 * s) * (C1 * s) + B * (C2 * s ^ 2) := by linarith
        _ = (2 * B * C2 + 2 * C1 ^ 2) * s ^ 2 := by ring
  let D : ℝ → ℂ := fun r => ∑ j : Fin (n + 1), γ r j * star (γ r j)
  have hD_cd : ContDiffAt ℝ (2 : ℕ) D t := ContDiffAt.sum fun j _ => (hpair_bd j j).1
  have hD_ne : D t ≠ 0 := denom_ne_zero_of_ne_zero hγ_ne
  have hD_lo : m0 ^ 2 ≤ ‖D t‖ :=
    (pow_le_pow_left₀ (le_of_lt hm0) hm_bd 2).trans (norm_denom_ge_norm_sq (γ t))
  have hD_hi : ‖D t‖ ≤ ((n + 1 : ℕ) : ℝ) * B ^ 2 := by
    calc ‖∑ j : Fin (n + 1), γ t j * star (γ t j)‖
        ≤ ∑ j : Fin (n + 1), ‖γ t j * star (γ t j)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin (n + 1), B ^ 2 := Finset.sum_le_sum fun j _ => (hpair_bd j j).2.1
      _ = ((n + 1 : ℕ) : ℝ) * B ^ 2 := by simp
  have hD1_eq : ∀ᶠ r in 𝓝 t, deriv D r = ∑ j : Fin (n + 1), deriv (fun u => γ u j * star (γ u j)) r := by
    have hall : ∀ᶠ r in 𝓝 t, ∀ j : Fin (n + 1),
        ContDiffAt ℝ (2 : ℕ) (fun u => γ u j * star (γ u j)) r :=
      eventually_all.mpr fun j => (hpair_bd j j).1.eventually (by norm_num)
    filter_upwards [hall] with r hr
    exact (hasDerivAt_finset_sum Finset.univ fun j _ =>
      ((hr j).differentiableAt (by norm_num)).hasDerivAt).deriv
  have hD1_bd : ‖deriv D t‖ ≤ ((n + 1 : ℕ) : ℝ) * (2 * B * C1) * s := by
    rw [hD1_eq.self_of_nhds]
    calc ‖∑ j : Fin (n + 1), deriv (fun u => γ u j * star (γ u j)) t‖
        ≤ ∑ j : Fin (n + 1), ‖deriv (fun u => γ u j * star (γ u j)) t‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin (n + 1), (2 * B * C1 * s) := Finset.sum_le_sum fun j _ => (hpair_bd j j).2.2.1
      _ = ((n + 1 : ℕ) : ℝ) * (2 * B * C1) * s := by simp [mul_assoc]
  have hD2_bd : ‖deriv (deriv D) t‖ ≤ ((n + 1 : ℕ) : ℝ) * (2 * B * C2 + 2 * C1 ^ 2) * s ^ 2 := by
    rw [Filter.EventuallyEq.deriv_eq hD1_eq]
    have hsum := hasDerivAt_finset_sum Finset.univ fun j _ =>
      (contDiffAt_deriv (hpair_bd j j).1).hasDerivAt
    rw [hsum.deriv]
    calc ‖∑ j : Fin (n + 1), deriv (deriv (fun u => γ u j * star (γ u j))) t‖
        ≤ ∑ j : Fin (n + 1), ‖deriv (deriv (fun u => γ u j * star (γ u j))) t‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin (n + 1), ((2 * B * C2 + 2 * C1 ^ 2) * s ^ 2) :=
          Finset.sum_le_sum fun j _ => (hpair_bd j j).2.2.2
      _ = ((n + 1 : ℕ) : ℝ) * (2 * B * C2 + 2 * C1 ^ 2) * s ^ 2 := by simp [mul_assoc]
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro ij
  have hij := deriv_apply_c2 hcd ij
  rw [← hij.2.2]
  have hN := hpair_bd ij.1 ij.2
  have hdiv := deriv_div_c2 hN.1 hD_cd hD_ne
  change ‖deriv (deriv (fun r => (γ r ij.1 * star (γ r ij.2)) / D r)) t‖ ≤ _
  rw [hdiv.2, norm_div, norm_pow]
  have hA : ‖deriv (deriv (fun r => γ r ij.1 * star (γ r ij.2))) t * D t -
      (γ t ij.1 * star (γ t ij.2)) * deriv (deriv D) t‖ ≤
      ((2 * B * C2 + 2 * C1 ^ 2) * (((n + 1 : ℕ) : ℝ) * B ^ 2) +
       B ^ 2 * (((n + 1 : ℕ) : ℝ) * (2 * B * C2 + 2 * C1 ^ 2))) * s ^ 2 := by
    calc _ ≤ ‖deriv (deriv (fun r => γ r ij.1 * star (γ r ij.2))) t * D t‖ +
             ‖(γ t ij.1 * star (γ t ij.2)) * deriv (deriv D) t‖ := norm_sub_le _ _
      _ = ‖deriv (deriv (fun r => γ r ij.1 * star (γ r ij.2))) t‖ * ‖D t‖ +
          ‖γ t ij.1 * star (γ t ij.2)‖ * ‖deriv (deriv D) t‖ := by rw [norm_mul, norm_mul]
      _ ≤ ((2 * B * C2 + 2 * C1 ^ 2) * s ^ 2) * (((n + 1 : ℕ) : ℝ) * B ^ 2) +
          B ^ 2 * (((n + 1 : ℕ) : ℝ) * (2 * B * C2 + 2 * C1 ^ 2) * s ^ 2) :=
          add_le_add (mul_le_mul hN.2.2.2 hD_hi (norm_nonneg _) (by positivity))
            (mul_le_mul hN.2.1 hD2_bd (norm_nonneg _) (by positivity))
      _ = _ := by ring
  have hE : ‖deriv (fun r => γ r ij.1 * star (γ r ij.2)) t * D t -
      (γ t ij.1 * star (γ t ij.2)) * deriv D t‖ ≤
      ((2 * B * C1) * (((n + 1 : ℕ) : ℝ) * B ^ 2) +
       B ^ 2 * (((n + 1 : ℕ) : ℝ) * (2 * B * C1))) * s := by
    calc _ ≤ ‖deriv (fun r => γ r ij.1 * star (γ r ij.2)) t * D t‖ +
             ‖(γ t ij.1 * star (γ t ij.2)) * deriv D t‖ := norm_sub_le _ _
      _ = ‖deriv (fun r => γ r ij.1 * star (γ r ij.2)) t‖ * ‖D t‖ +
          ‖γ t ij.1 * star (γ t ij.2)‖ * ‖deriv D t‖ := by rw [norm_mul, norm_mul]
      _ ≤ (2 * B * C1 * s) * (((n + 1 : ℕ) : ℝ) * B ^ 2) +
          B ^ 2 * (((n + 1 : ℕ) : ℝ) * (2 * B * C1) * s) :=
          add_le_add (mul_le_mul hN.2.2.1 hD_hi (norm_nonneg _) (by positivity))
            (mul_le_mul hN.2.1 hD1_bd (norm_nonneg _) (by positivity))
      _ = _ := by ring
  have hnum_le : ‖(deriv (deriv (fun r => γ r ij.1 * star (γ r ij.2))) t * D t -
      (γ t ij.1 * star (γ t ij.2)) * deriv (deriv D) t) * D t -
      2 * (deriv (fun r => γ r ij.1 * star (γ r ij.2)) t * D t -
      (γ t ij.1 * star (γ t ij.2)) * deriv D t) * deriv D t‖ ≤
      (((2 * B * C2 + 2 * C1 ^ 2) * (((n + 1 : ℕ) : ℝ) * B ^ 2) +
        B ^ 2 * (((n + 1 : ℕ) : ℝ) * (2 * B * C2 + 2 * C1 ^ 2))) * (((n + 1 : ℕ) : ℝ) * B ^ 2) +
       2 * ((2 * B * C1) * (((n + 1 : ℕ) : ℝ) * B ^ 2) +
            B ^ 2 * (((n + 1 : ℕ) : ℝ) * (2 * B * C1))) *
            (((n + 1 : ℕ) : ℝ) * (2 * B * C1))) * s ^ 2 := by
    have hP1 : ‖(deriv (deriv (fun r => γ r ij.1 * star (γ r ij.2))) t * D t -
        (γ t ij.1 * star (γ t ij.2)) * deriv (deriv D) t) * D t‖ ≤
        (((2 * B * C2 + 2 * C1 ^ 2) * (((n + 1 : ℕ) : ℝ) * B ^ 2) +
          B ^ 2 * (((n + 1 : ℕ) : ℝ) * (2 * B * C2 + 2 * C1 ^ 2))) * s ^ 2) *
          (((n + 1 : ℕ) : ℝ) * B ^ 2) := by
      rw [norm_mul]
      exact mul_le_mul hA hD_hi (norm_nonneg _) (by positivity)
    have hP2 : ‖2 * (deriv (fun r => γ r ij.1 * star (γ r ij.2)) t * D t -
        (γ t ij.1 * star (γ t ij.2)) * deriv D t) * deriv D t‖ ≤
        2 * (((2 * B * C1) * (((n + 1 : ℕ) : ℝ) * B ^ 2) +
              B ^ 2 * (((n + 1 : ℕ) : ℝ) * (2 * B * C1))) * s) *
            (((n + 1 : ℕ) : ℝ) * (2 * B * C1) * s) := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hE zero_le_two) hD1_bd (norm_nonneg _) (by positivity)
    calc _ ≤ _ + _ := norm_sub_le _ _
      _ ≤ _ + _ := add_le_add hP1 hP2
      _ = _ := by ring
  have hD3 : m0 ^ 6 ≤ ‖D t‖ ^ 3 := by
    have h := pow_le_pow_left₀ (by positivity) hD_lo 3
    linarith [show (m0 ^ 2) ^ 3 = m0 ^ 6 by ring]
  calc _ ≤ (((2 * B * C2 + 2 * C1 ^ 2) * (((n + 1 : ℕ) : ℝ) * B ^ 2) +
        B ^ 2 * (((n + 1 : ℕ) : ℝ) * (2 * B * C2 + 2 * C1 ^ 2))) * (((n + 1 : ℕ) : ℝ) * B ^ 2) +
       2 * ((2 * B * C1) * (((n + 1 : ℕ) : ℝ) * B ^ 2) +
            B ^ 2 * (((n + 1 : ℕ) : ℝ) * (2 * B * C1))) *
            (((n + 1 : ℕ) : ℝ) * (2 * B * C1))) * s ^ 2 / m0 ^ 6 :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hD3
    _ = _ := by ring

-- Section 5: Local uniqueness of Frobenius-nearest point on SmoothProj

private lemma injective_clm_lower_bound {n d : ℕ} (hd : 0 < d)
    (L0 : HChartSpace d →L[ℝ] HSpace n) (hL0 : Function.Injective L0) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ v : HChartSpace d, c0 * ‖v‖ ≤ ‖L0 v‖ := by
  have hsph_ne : (Metric.sphere (0 : HChartSpace d) 1).Nonempty := by
    let e0 : HChartSpace d := Pi.single ⟨0, hd⟩ (1 : ℂ)
    refine ⟨e0, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    have hle : ‖e0‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      by_cases hj : j = ⟨0, hd⟩
      · subst hj; simp [e0]
      · simp [e0, Pi.single_eq_of_ne hj]
    have hge : 1 ≤ ‖e0‖ := by
      have h1 := norm_le_pi_norm e0 ⟨0, hd⟩
      simpa [e0] using h1
    linarith
  obtain ⟨vMin, hvMin_sph, hvMin⟩ := (isCompact_sphere (0 : HChartSpace d) 1).exists_isMinOn
    hsph_ne L0.continuous.norm.continuousOn
  let c0 : ℝ := ‖L0 vMin‖
  have hc0 : 0 < c0 := by
    have hv_ne : vMin ≠ 0 := by
      intro h0
      have h1 : ‖vMin‖ = 1 := by simpa [Metric.mem_sphere] using hvMin_sph
      rw [h0, norm_zero] at h1
      exact zero_ne_one h1
    have hLv_ne : L0 vMin ≠ 0 := fun h0 => hv_ne (hL0 (h0.trans (map_zero L0).symm))
    exact norm_pos_iff.mpr hLv_ne
  refine ⟨c0, hc0, fun v => ?_⟩
  by_cases hv : v = 0
  · simp [hv]
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hsph : (‖v‖⁻¹ • v) ∈ Metric.sphere (0 : HChartSpace d) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv,
        Real.norm_of_nonneg (norm_nonneg v), inv_mul_cancel₀ (ne_of_gt hnv)]
    have hle : c0 ≤ ‖L0 (‖v‖⁻¹ • v)‖ := hvMin hsph
    rw [map_smul, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg v)] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hnv)
    have hsimp : ‖v‖⁻¹ * ‖L0 v‖ * ‖v‖ = ‖L0 v‖ := by field_simp [ne_of_gt hnv]
    linarith

private lemma continuousAt_fderiv_projPt_comp {n d : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → Fin (n + 1) → ℂ} (hU : IsOpen U) (hg : DifferentiableOn ℂ g U)
    (hg_ne : ∀ u ∈ U, g u ≠ 0) {u0 : HChartSpace d} {ρ B : ℝ} (hρ : 0 < ρ)
    (hball : closedBall u0 (4 * ρ) ⊆ U)
    (hbound : ∀ w ∈ closedBall u0 (4 * ρ), ‖g w‖ ≤ B) :
    ContinuousAt (fderiv ℝ (fun u => projPt (g u))) u0 := by
  have hB_nn : 0 ≤ B := le_trans (norm_nonneg (g u0)) (hbound u0 (mem_closedBall_self (by positivity)))
  have hu0U : u0 ∈ U := hball (mem_closedBall_self (by positivity))
  have hcont_g : ContinuousAt (fderiv ℝ g) u0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let K : ℝ := B / (2 * ρ ^ 2) + 1
    have hK : 0 < K := by positivity
    refine ⟨min ρ (ε / K), lt_min hρ (div_pos hε hK), ?_⟩
    intro u hu
    have hu_cb : u ∈ closedBall u0 ρ := by
      rw [Metric.mem_closedBall]
      exact le_of_lt (lt_of_lt_of_le hu (min_le_left _ _))
    have hlip := hol_fderiv_lipschitz hU hg hρ hball hbound u hu_cb
    rw [dist_eq_norm]
    have hop : ‖fderiv ℝ g u - fderiv ℝ g u0‖ ≤ (B / (2 * ρ ^ 2)) * ‖u - u0‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      simpa using hlip v
    have hu_lt : ‖u - u0‖ < ε / K := by
      rw [← dist_eq_norm]
      exact lt_of_lt_of_le hu (min_le_right _ _)
    calc ‖fderiv ℝ g u - fderiv ℝ g u0‖
        ≤ (B / (2 * ρ ^ 2)) * ‖u - u0‖ := hop
      _ ≤ K * ‖u - u0‖ := mul_le_mul_of_nonneg_right (by dsimp only [K]; linarith) (norm_nonneg _)
      _ < K * (ε / K) := mul_lt_mul_of_pos_left hu_lt hK
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hK)
  have hcont_proj : ContinuousAt (fun u => fderiv ℝ (projPt (n := n)) (g u)) u0 := by
    have hp : ContinuousAt (fderiv ℝ (projPt (n := n))) (g u0) :=
      (contDiffAt_projPt (hg_ne u0 hu0U)).continuousAt_fderiv (by norm_num)
    have hg0 : ContinuousAt g u0 := (hg.differentiableAt (hU.mem_nhds hu0U)).continuousAt
    exact hp.comp hg0
  have hcomp_cont : ContinuousAt
      (fun u => (fderiv ℝ (projPt (n := n)) (g u)).comp (fderiv ℝ g u)) u0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let A0 := fderiv ℝ (projPt (n := n)) (g u0)
    let B0 := fderiv ℝ g u0
    let M1 : ℝ := ‖A0‖ + 1
    let M2 : ℝ := ‖B0‖ + 1
    have hM1 : 0 < M1 := by positivity
    have hM2 : 0 < M2 := by positivity
    rcases Metric.continuousAt_iff.mp hcont_proj (ε / (2 * M2)) (by positivity) with ⟨d1, hd1, hA⟩
    rcases Metric.continuousAt_iff.mp hcont_g (min 1 (ε / (2 * M1))) (lt_min zero_lt_one (by positivity)) with
      ⟨d2, hd2, hB'⟩
    refine ⟨min d1 d2, lt_min hd1 hd2, fun u hu => ?_⟩
    have hAu : ‖fderiv ℝ (projPt (n := n)) (g u) - A0‖ < ε / (2 * M2) := by
      simpa [dist_eq_norm, A0] using hA (lt_of_lt_of_le hu (min_le_left _ _))
    have hBu_min : ‖fderiv ℝ g u - B0‖ < min 1 (ε / (2 * M1)) := by
      simpa [dist_eq_norm, B0] using hB' (lt_of_lt_of_le hu (min_le_right _ _))
    have hBu1 : ‖fderiv ℝ g u‖ ≤ M2 := by
      have h1 : ‖fderiv ℝ g u - B0‖ < 1 := lt_of_lt_of_le hBu_min (min_le_left _ _)
      have h2 : ‖fderiv ℝ g u‖ - ‖B0‖ ≤ ‖fderiv ℝ g u - B0‖ := norm_sub_norm_le _ _
      dsimp only [M2]; linarith
    have hBu2 : ‖fderiv ℝ g u - B0‖ < ε / (2 * M1) := lt_of_lt_of_le hBu_min (min_le_right _ _)
    rw [dist_eq_norm]
    have hsplit : (fderiv ℝ (projPt (n := n)) (g u)).comp (fderiv ℝ g u) - A0.comp B0 =
        (fderiv ℝ (projPt (n := n)) (g u) - A0).comp (fderiv ℝ g u) +
        A0.comp (fderiv ℝ g u - B0) := by
      ext v; simp [ContinuousLinearMap.comp_apply]
    rw [hsplit]
    have hT1 : ‖(fderiv ℝ (projPt (n := n)) (g u) - A0).comp (fderiv ℝ g u)‖ < ε / 2 := by
      have h1 := ContinuousLinearMap.opNorm_comp_le (fderiv ℝ (projPt (n := n)) (g u) - A0) (fderiv ℝ g u)
      have h2 : ‖fderiv ℝ (projPt (n := n)) (g u) - A0‖ * ‖fderiv ℝ g u‖ ≤
          ‖fderiv ℝ (projPt (n := n)) (g u) - A0‖ * M2 :=
        mul_le_mul_of_nonneg_left hBu1 (norm_nonneg _)
      have h3 : ‖fderiv ℝ (projPt (n := n)) (g u) - A0‖ * M2 < (ε / (2 * M2)) * M2 :=
        mul_lt_mul_of_pos_right hAu hM2
      have h4 : (ε / (2 * M2)) * M2 = ε / 2 := by field_simp [ne_of_gt hM2]
      linarith
    have hT2 : ‖A0.comp (fderiv ℝ g u - B0)‖ < ε / 2 := by
      have h1 := ContinuousLinearMap.opNorm_comp_le A0 (fderiv ℝ g u - B0)
      have h2 : ‖A0‖ * ‖fderiv ℝ g u - B0‖ ≤ M1 * ‖fderiv ℝ g u - B0‖ :=
        mul_le_mul_of_nonneg_right (by dsimp only [M1]; linarith) (norm_nonneg _)
      have h3 : M1 * ‖fderiv ℝ g u - B0‖ < M1 * (ε / (2 * M1)) :=
        mul_lt_mul_of_pos_left hBu2 hM1
      have h4 : M1 * (ε / (2 * M1)) = ε / 2 := by field_simp [ne_of_gt hM1]
      linarith
    calc _ ≤ ‖(fderiv ℝ (projPt (n := n)) (g u) - A0).comp (fderiv ℝ g u)‖ +
             ‖A0.comp (fderiv ℝ g u - B0)‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hT1 hT2
      _ = ε := by ring
  refine hcomp_cont.congr ?_
  filter_upwards [hU.mem_nhds hu0U] with u hu
  have hdg : DifferentiableAt ℝ g u := (hg.differentiableAt (hU.mem_nhds hu)).restrictScalars ℝ
  have hdp : DifferentiableAt ℝ (projPt (n := n)) (g u) :=
    (contDiffAt_projPt (hg_ne u hu)).differentiableAt (by norm_num)
  exact (fderiv_comp u hdp hdg).symm

private lemma local_strict_convex_contradiction {n d : ℕ} {X : Set (HSpace n)}
    {U : Set (HChartSpace d)} {g : HChartSpace d → Fin (n + 1) → ℂ}
    (hUopen : IsOpen U) (hgDiff : DifferentiableOn ℂ g U)
    (hgProp : ∀ u ∈ U, g u ≠ 0 ∧ projPt (g u) ∈ X)
    {u0 : HChartSpace d} {ρ B m0 c0 Mφ η0 ρ2 : ℝ}
    (hρ : 0 < ρ) (hB : 0 ≤ B) (hm0 : 0 < m0) (hc0 : 0 < c0)
    (hη0 : 0 < η0) (hρ2_le : ρ2 ≤ ρ / 2)
    (hball4 : closedBall u0 (4 * ρ) ⊆ U)
    (hB_bd : ∀ w ∈ closedBall u0 (4 * ρ), ‖g w‖ ≤ B)
    (hm0_bd : ∀ w ∈ closedBall u0 (4 * ρ), m0 ≤ ‖g w‖)
    (hMφ_eq : Mφ =
      (((2 * B * (2 * B / ρ ^ 2) + 2 * (B / ρ) ^ 2) * (((n + 1 : ℕ) : ℝ) * B ^ 2) +
        B ^ 2 * (((n + 1 : ℕ) : ℝ) * (2 * B * (2 * B / ρ ^ 2) + 2 * (B / ρ) ^ 2))) *
          (((n + 1 : ℕ) : ℝ) * B ^ 2) +
       2 * ((2 * B * (B / ρ)) * (((n + 1 : ℕ) : ℝ) * B ^ 2) +
            B ^ 2 * (((n + 1 : ℕ) : ℝ) * (2 * B * (B / ρ)))) *
            (((n + 1 : ℕ) : ℝ) * (2 * B * (B / ρ)))) / m0 ^ 6)
    (hηM : η0 * (((n + 1 : ℕ) : ℝ) * Mφ) < (c0 / 2) ^ 2 / 2)
    (hlo_fd : ∀ u ∈ ball u0 ρ2, ∀ v : HChartSpace d, (c0 / 2) * ‖v‖ ≤ ‖fderiv ℝ (fun w => projPt (g w)) u v‖)
    {y : HSpace n}
    (hclose_y : ∀ u ∈ ball u0 ρ2, frobNorm (projPt (g u) - y) ≤ η0)
    {u1 u2 : HChartSpace d} (hu1 : u1 ∈ ball u0 ρ2) (hu2 : u2 ∈ ball u0 ρ2)
    (hmin1 : ∀ x ∈ X, frobDistSq (projPt (g u1)) y ≤ frobDistSq x y)
    (hmin2 : ∀ x ∈ X, frobDistSq (projPt (g u2)) y ≤ frobDistSq x y) :
    u1 = u2 := by
  by_contra hu12
  let v : HChartSpace d := u2 - u1
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hu12)
  have hnv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hu1_cb : u1 ∈ closedBall u0 ρ := by
    rw [Metric.mem_closedBall]
    have h1 : dist u1 u0 < ρ2 := by simpa [Metric.mem_ball] using hu1
    linarith
  have hv_le : ‖v‖ ≤ ρ := by
    have h1 : dist u1 u0 < ρ2 := by simpa [Metric.mem_ball] using hu1
    have h2 : dist u2 u0 < ρ2 := by simpa [Metric.mem_ball] using hu2
    have htri : dist u2 u1 ≤ dist u2 u0 + dist u0 u1 := dist_triangle u2 u0 u1
    rw [dist_comm u0 u1, dist_eq_norm] at htri
    linarith
  have hseg := hol_seg_c2_bound hUopen hgDiff hρ hball4 hB_bd hu1_cb hv_le
  have hseg_ball : ∀ t ∈ Icc (0 : ℝ) 1, u1 + (t : ℂ) • v ∈ ball u0 ρ2 := by
    intro t ht
    have h1 : ‖u1 - u0‖ < ρ2 := by simpa [Metric.mem_ball, dist_eq_norm] using hu1
    have h2 : ‖u2 - u0‖ < ρ2 := by simpa [Metric.mem_ball, dist_eq_norm] using hu2
    have heq : u1 + (t : ℂ) • v - u0 = (1 - t) • (u1 - u0) + t • (u2 - u0) := by
      ext j
      simp only [v, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul,
        Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [Metric.mem_ball, dist_eq_norm, heq]
    calc ‖(1 - t) • (u1 - u0) + t • (u2 - u0)‖
        ≤ ‖(1 - t) • (u1 - u0)‖ + ‖t • (u2 - u0)‖ := norm_add_le _ _
      _ = (1 - t) * ‖u1 - u0‖ + t * ‖u2 - u0‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
            Real.norm_of_nonneg ht.1]
      _ < (1 - t) * ρ2 + t * ρ2 := by
          by_cases ht0 : t = 0
          · subst ht0; linarith
          · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
            have hA : (1 - t) * ‖u1 - u0‖ ≤ (1 - t) * ρ2 :=
              mul_le_mul_of_nonneg_left (le_of_lt h1) (by linarith [ht.2])
            have hB' : t * ‖u2 - u0‖ < t * ρ2 := mul_lt_mul_of_pos_left h2 htpos
            linarith
      _ = ρ2 := by ring
  let α : ℝ → HSpace n := fun s => projPt (g (u1 + (s : ℂ) • v))
  let ψ : ℝ → ℝ := fun s => frobDistSq (α s) y
  have hα_c2 : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (2 : ℕ) α t := by
    intro t ht
    have hu_t : u1 + (t : ℂ) • v ∈ U := hball4 (by
      rw [Metric.mem_closedBall]
      have : dist (u1 + (t : ℂ) • v) u0 < ρ2 := by simpa [Metric.mem_ball] using hseg_ball t ht
      linarith)
    exact (contDiffAt_projPt (hgProp _ hu_t).1).comp t (hseg.1 t ht)
  have hψ_d2 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (deriv ψ) (2 * frobSq (deriv α t) + 2 * frobInner (α t - y) (deriv (deriv α) t)) t :=
    fun t ht => (deriv_frobDistSq_c2 (hα_c2 t ht)).2
  have hloc_min : ∀ t0 : ℝ, t0 = 0 ∨ t0 = 1 → deriv ψ t0 = 0 := by
    intro t0 ht0
    have hmem_t0 : u1 + (t0 : ℂ) • v ∈ ball u0 ρ2 := by
      rcases ht0 with rfl | rfl
      · simpa using hu1
      · have heq : u1 + ((1 : ℝ) : ℂ) • v = u2 := by simp [v]
        rwa [heq]
    have hcont_line : Continuous (fun s : ℝ => u1 + (s : ℂ) • v) :=
      continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
    have hnhds : ∀ᶠ (s : ℝ) in 𝓝 t0, u1 + (s : ℂ) • v ∈ ball u0 ρ2 :=
      hcont_line.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hmem_t0)
    have hmin_at : IsLocalMin ψ t0 := by
      filter_upwards [hnhds] with s hs
      have hsU : u1 + (s : ℂ) • v ∈ U := hball4 (by
        rw [Metric.mem_closedBall]
        have : dist (u1 + (s : ℂ) • v) u0 < ρ2 := by simpa [Metric.mem_ball] using hs
        linarith)
      have hmemX : α s ∈ X := (hgProp _ hsU).2
      rcases ht0 with rfl | rfl
      · have hα0 : α 0 = projPt (g u1) := by simp [α]
        simpa [ψ, hα0] using hmin1 (α s) hmemX
      · have hα1 : α 1 = projPt (g u2) := by simp [α, v]
        simpa [ψ, hα1] using hmin2 (α s) hmemX
    exact hmin_at.deriv_eq_zero
  have hdψ0 : deriv ψ 0 = 0 := hloc_min 0 (Or.inl rfl)
  have hdψ1 : deriv ψ 1 = 0 := hloc_min 1 (Or.inr rfl)
  have hdψ_cont : ContinuousOn (deriv ψ) (Icc (0 : ℝ) 1) :=
    fun t ht => (hψ_d2 t ht).continuousAt.continuousWithinAt
  have hdψ_diff : DifferentiableOn ℝ (deriv ψ) (Ioo (0 : ℝ) 1) :=
    fun t ht => (hψ_d2 t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).differentiableAt.differentiableWithinAt
  obtain ⟨t, ht_oo, ht_zero⟩ := exists_deriv_eq_slope (deriv ψ) zero_lt_one hdψ_cont hdψ_diff
  have ht_cc : t ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt ht_oo.1, le_of_lt ht_oo.2⟩
  rw [hdψ1, hdψ0, sub_self, zero_div, (hψ_d2 t ht_cc).deriv] at ht_zero
  let ut := u1 + (t : ℂ) • v
  have hut_b : ut ∈ ball u0 ρ2 := hseg_ball t ht_cc
  have hut_cb3 : ut ∈ closedBall u0 (3 * ρ) := by
    rw [Metric.mem_closedBall]
    have : dist ut u0 < ρ2 := by simpa [Metric.mem_ball] using hut_b
    linarith
  have hut_cb4 : ut ∈ closedBall u0 (4 * ρ) := closedBall_subset_closedBall (by linarith) hut_cb3
  have hderiv_α_eq : deriv α t = fderiv ℝ (fun w => projPt (g w)) ut v := by
    have hdg : DifferentiableAt ℝ g ut :=
      (hgDiff.differentiableAt (hUopen.mem_nhds (hball4 hut_cb4))).restrictScalars ℝ
    have hdp : DifferentiableAt ℝ (projPt (n := n)) (g ut) :=
      (contDiffAt_projPt (hgProp ut (hball4 hut_cb4)).1).differentiableAt (by norm_num)
    have hlin : HasDerivAt (fun s : ℝ => u1 + (s : ℂ) • v) v t := by
      simpa using (Complex.ofRealCLM.hasDerivAt.smul_const v).const_add u1
    exact ((hdp.comp ut hdg).hasFDerivAt.comp_hasDerivAt t hlin).deriv
  have hsq_lo : (c0 / 2) ^ 2 * ‖v‖ ^ 2 ≤ frobSq (deriv α t) := by
    have hlo := hlo_fd ut hut_b v
    rw [← hderiv_α_eq] at hlo
    calc (c0 / 2) ^ 2 * ‖v‖ ^ 2 = ((c0 / 2) * ‖v‖) ^ 2 := by ring
      _ ≤ ‖deriv α t‖ ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
      _ ≤ frobSq (deriv α t) := norm_sq_le_frobSq _
  have hγ_d1_bd : ‖deriv (fun s : ℝ => g (u1 + (s : ℂ) • v)) t‖ ≤ (B / ρ) * ‖v‖ := by
    rw [(hseg.2.1 t ht_cc).deriv]
    have hfd_eq : fderiv ℝ g ut v = fderiv ℂ g ut v := by
      rw [((hgDiff.differentiableAt (hUopen.mem_nhds (hball4 hut_cb4))).hasFDerivAt.restrictScalars ℝ).fderiv]
      rfl
    rw [hfd_eq]
    exact hol_deriv_bound hUopen hgDiff hρ hball4 hB_bd ut hut_cb3 v
  have hα2_bd : ‖deriv (deriv α) t‖ ≤ Mφ * ‖v‖ ^ 2 := by
    rw [hMφ_eq]
    exact (projPt_comp_deriv2_bound (hseg.1 t ht_cc) hm0 hB (by positivity) (by positivity)
      (norm_nonneg v) (hm0_bd ut hut_cb4) (hB_bd ut hut_cb4) hγ_d1_bd (hseg.2.2 t ht_cc)).2
  have hinner_bd : |frobInner (α t - y) (deriv (deriv α) t)| ≤
      η0 * (((n + 1 : ℕ) : ℝ) * Mφ) * ‖v‖ ^ 2 := by
    have hcs := abs_frobInner_le (α t - y) (deriv (deriv α) t)
    have hfn2 : frobNorm (deriv (deriv α) t) ≤ ((n + 1 : ℕ) : ℝ) * (Mφ * ‖v‖ ^ 2) :=
      (frobNorm_le_mul_norm _).trans (mul_le_mul_of_nonneg_left hα2_bd (Nat.cast_nonneg _))
    calc |frobInner (α t - y) (deriv (deriv α) t)|
        ≤ frobNorm (α t - y) * frobNorm (deriv (deriv α) t) := hcs
      _ ≤ η0 * (((n + 1 : ℕ) : ℝ) * (Mφ * ‖v‖ ^ 2)) :=
          mul_le_mul (hclose_y ut hut_b) hfn2 (Real.sqrt_nonneg _) (le_of_lt hη0)
      _ = η0 * (((n + 1 : ℕ) : ℝ) * Mφ) * ‖v‖ ^ 2 := by ring
  have hneg : -frobInner (α t - y) (deriv (deriv α) t) ≤ η0 * (((n + 1 : ℕ) : ℝ) * Mφ) * ‖v‖ ^ 2 :=
    (neg_le_abs _).trans hinner_bd
  have hnv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hnv_pos
  have hdiff : η0 * (((n + 1 : ℕ) : ℝ) * Mφ) * ‖v‖ ^ 2 < ((c0 / 2) ^ 2 / 2) * ‖v‖ ^ 2 :=
    mul_lt_mul_of_pos_right hηM hnv2
  have hpos_term : 0 < (c0 / 2) ^ 2 * ‖v‖ ^ 2 := mul_pos (by positivity) hnv2
  linarith

private lemma exists_unique_nearest_ball {n d : ℕ} {X : Set (HSpace n)}
    (hX : SmoothProj n d X) (x0 : HSpace n) (hx0 : x0 ∈ X) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ y : HSpace n, frobDistSq y x0 < δ ^ 2 →
      ∀ x1 ∈ X, ∀ x2 ∈ X,
        (∀ x ∈ X, frobDistSq x1 y ≤ frobDistSq x y) →
        (∀ x ∈ X, frobDistSq x2 y ≤ frobDistSq x y) →
        x1 = x2 := by
  rcases hX.2.2 x0 hx0 with ⟨U, V, g, h, hHol, hVopen, hx0V, hImg, hContH, hLeftInv, hInj⟩
  rcases hHol with ⟨hUopen, hgDiff, hgProp⟩
  have hx0_in : x0 ∈ (fun u => projPt (g u)) '' U := hImg.symm ▸ ⟨hx0, hx0V⟩
  rcases hx0_in with ⟨u0, hu0U, hφu0⟩
  let φ : HChartSpace d → HSpace n := fun u => projPt (g u)
  by_cases hd0 : d = 0
  · subst hd0
    rcases Metric.mem_nhds_iff.mp (hVopen.mem_nhds hx0V) with ⟨r, hr, hrV⟩
    refine ⟨r / 2, by positivity, ?_⟩
    intro y hy x1 hx1 x2 hx2 hmin1 hmin2
    have h_in_V : ∀ x ∈ X, (∀ z ∈ X, frobDistSq x y ≤ frobDistSq z y) → x ∈ V := by
      intro x hx hmin
      have h1 : frobDistSq x y ≤ frobDistSq x0 y := hmin x0 hx0
      have hy' : frobDistSq x0 y < (r / 2) ^ 2 := by rwa [frobDistSq_comm] at hy
      have hfn1 : frobNorm (x - y) < r / 2 :=
        frobNorm_lt_of_distSq_lt (by positivity) (lt_of_le_of_lt h1 hy')
      have hfn2 : frobNorm (y - x0) < r / 2 := frobNorm_lt_of_distSq_lt (by positivity) hy
      have hfn3 : frobNorm (x - x0) < r := by
        have := frobNorm_sub_le x y x0
        linarith
      refine hrV ?_
      rw [Metric.mem_ball, dist_eq_norm]
      exact (norm_le_frobNorm (x - x0)).trans_lt hfn3
    rcases (hImg.symm ▸ ⟨hx1, h_in_V x1 hx1 hmin1⟩ : x1 ∈ φ '' U) with ⟨u1, _, rfl⟩
    rcases (hImg.symm ▸ ⟨hx2, h_in_V x2 hx2 hmin2⟩ : x2 ∈ φ '' U) with ⟨u2, _, rfl⟩
    rw [Subsingleton.elim u1 u2]
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
    rcases Metric.mem_nhds_iff.mp (hUopen.mem_nhds hu0U) with ⟨rU, hrU, hrU_sub⟩
    let ρ : ℝ := rU / 8
    have hρ : 0 < ρ := by positivity
    have hball4 : closedBall u0 (4 * ρ) ⊆ U := by
      intro u hu
      refine hrU_sub ?_
      rw [Metric.mem_ball]
      have hle : dist u u0 ≤ 4 * ρ := by simpa [Metric.mem_closedBall] using hu
      dsimp only [ρ] at hle
      linarith
    have hg_cont : ContinuousOn g (closedBall u0 (4 * ρ)) := (hgDiff.mono hball4).continuousOn
    obtain ⟨wMax, _, hwMax⟩ := (isCompact_closedBall u0 (4 * ρ)).exists_isMaxOn
      ⟨u0, mem_closedBall_self (by positivity)⟩ hg_cont.norm
    obtain ⟨wMin, hwMin_mem, hwMin⟩ := (isCompact_closedBall u0 (4 * ρ)).exists_isMinOn
      ⟨u0, mem_closedBall_self (by positivity)⟩ hg_cont.norm
    let B : ℝ := max 1 ‖g wMax‖
    have hB : 0 ≤ B := le_trans zero_le_one (le_max_left _ _)
    have hB_bd : ∀ w ∈ closedBall u0 (4 * ρ), ‖g w‖ ≤ B :=
      fun w hw => (hwMax hw).trans (le_max_right _ _)
    let m0 : ℝ := ‖g wMin‖
    have hm0 : 0 < m0 := norm_pos_iff.mpr (hgProp wMin (hball4 hwMin_mem)).1
    have hm0_bd : ∀ w ∈ closedBall u0 (4 * ρ), m0 ≤ ‖g w‖ := fun w hw => hwMin hw
    obtain ⟨c0, hc0, hL0_lo⟩ := injective_clm_lower_bound hd_pos (fderiv ℝ φ u0) (hInj u0 hu0U)
    have hcont_fd := continuousAt_fderiv_projPt_comp hUopen hgDiff (fun u hu => (hgProp u hu).1)
      hρ hball4 hB_bd
    rcases Metric.continuousAt_iff.mp hcont_fd (c0 / 2) (by positivity) with ⟨r1, hr1, hr1_bd⟩
    let C1 : ℝ := B / ρ
    let C2 : ℝ := 2 * B / ρ ^ 2
    let Mφ : ℝ :=
      (((2 * B * C2 + 2 * C1 ^ 2) * (((n + 1 : ℕ) : ℝ) * B ^ 2) +
        B ^ 2 * (((n + 1 : ℕ) : ℝ) * (2 * B * C2 + 2 * C1 ^ 2))) * (((n + 1 : ℕ) : ℝ) * B ^ 2) +
       2 * ((2 * B * C1) * (((n + 1 : ℕ) : ℝ) * B ^ 2) +
            B ^ 2 * (((n + 1 : ℕ) : ℝ) * (2 * B * C1))) *
            (((n + 1 : ℕ) : ℝ) * (2 * B * C1))) / m0 ^ 6
    have hMφ_nn : 0 ≤ Mφ := by positivity
    let η0 : ℝ := (c0 / 2) ^ 2 / (2 * (((n + 1 : ℕ) : ℝ) * Mφ + 1))
    have hη0 : 0 < η0 := by positivity
    have hηM : η0 * (((n + 1 : ℕ) : ℝ) * Mφ) < (c0 / 2) ^ 2 / 2 := by
      have hden : 0 < 2 * (((n + 1 : ℕ) : ℝ) * Mφ + 1) := by positivity
      have h1 : η0 * (((n + 1 : ℕ) : ℝ) * Mφ) =
          (c0 / 2) ^ 2 * (((n + 1 : ℕ) : ℝ) * Mφ) / (2 * (((n + 1 : ℕ) : ℝ) * Mφ + 1)) := by
        simp only [η0]; ring
      rw [h1, div_lt_iff₀ hden]
      have hc2 : 0 < (c0 / 2) ^ 2 := by positivity
      nlinarith
    have hφ_cont : ContinuousAt φ u0 :=
      (continuousOn_projPt.continuousAt (isOpen_ne.mem_nhds (hgProp u0 hu0U).1)).comp
        (hgDiff.differentiableAt (hUopen.mem_nhds hu0U)).continuousAt
    rcases Metric.continuousAt_iff.mp hφ_cont (η0 / (2 * ((n + 1 : ℕ) : ℝ))) (by positivity) with
      ⟨r2, hr2, hr2_bd⟩
    let ρ2 : ℝ := min (ρ / 2) (min (r1 / 2) (r2 / 2))
    have hρ2 : 0 < ρ2 := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have hh_x0 : h x0 = u0 := by rw [← hφu0]; exact hLeftInv u0 hu0U
    rcases Metric.continuousWithinAt_iff.mp (hContH x0 ⟨hx0, hx0V⟩) ρ2 hρ2 with ⟨rH, hrH, hrH_bd⟩
    rcases Metric.mem_nhds_iff.mp (hVopen.mem_nhds hx0V) with ⟨rV, hrV, hrV_sub⟩
    let δ : ℝ := min (η0 / 2) (min (rH / 2) (rV / 2))
    have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    refine ⟨δ, hδ, ?_⟩
    intro y hy x1 hx1 x2 hx2 hmin1 hmin2
    have hin_ball : ∀ x ∈ X, (∀ z ∈ X, frobDistSq x y ≤ frobDistSq z y) →
        ∃ u ∈ ball u0 ρ2, projPt (g u) = x := by
      intro x hx hmin
      have h1 : frobDistSq x y ≤ frobDistSq x0 y := hmin x0 hx0
      have hy' : frobDistSq x0 y < δ ^ 2 := by rwa [frobDistSq_comm] at hy
      have hfn1 : frobNorm (x - y) < δ := frobNorm_lt_of_distSq_lt hδ (lt_of_le_of_lt h1 hy')
      have hfn2 : frobNorm (y - x0) < δ := frobNorm_lt_of_distSq_lt hδ hy
      have hfn3 : frobNorm (x - x0) < 2 * δ := by
        have := frobNorm_sub_le x y x0
        linarith
      have hdist_lt : dist x x0 < 2 * δ := by
        rw [dist_eq_norm]
        exact (norm_le_frobNorm (x - x0)).trans_lt hfn3
      have hxV : x ∈ V := hrV_sub (by
        rw [Metric.mem_ball]
        have : δ ≤ rV / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
        linarith)
      rcases (hImg.symm ▸ ⟨hx, hxV⟩ : x ∈ φ '' U) with ⟨u, huU, hφu⟩
      refine ⟨u, ?_, hφu⟩
      have hhu : h x = u := by rw [← hφu]; exact hLeftInv u huU
      rw [Metric.mem_ball, ← hhu, ← hh_x0]
      refine hrH_bd ⟨hx, hxV⟩ ?_
      have : δ ≤ rH / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    rcases hin_ball x1 hx1 hmin1 with ⟨u1, hu1, rfl⟩
    rcases hin_ball x2 hx2 hmin2 with ⟨u2, hu2, rfl⟩
    have hlo_fd : ∀ u ∈ ball u0 ρ2, ∀ v : HChartSpace d,
        (c0 / 2) * ‖v‖ ≤ ‖fderiv ℝ (fun w => projPt (g w)) u v‖ := by
      intro u hu v
      have hu_r1 : dist u u0 < r1 := by
        have h1 : dist u u0 < ρ2 := by simpa [Metric.mem_ball] using hu
        have h2 : ρ2 ≤ r1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
        linarith
      have hfd_close : ‖fderiv ℝ φ u - fderiv ℝ φ u0‖ < c0 / 2 := by
        simpa [dist_eq_norm] using hr1_bd hu_r1
      have hsub : ‖fderiv ℝ φ u v - fderiv ℝ φ u0 v‖ ≤ (c0 / 2) * ‖v‖ := by
        have h1 : ‖(fderiv ℝ φ u - fderiv ℝ φ u0) v‖ ≤ ‖fderiv ℝ φ u - fderiv ℝ φ u0‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ v
        exact h1.trans (mul_le_mul_of_nonneg_right (le_of_lt hfd_close) (norm_nonneg v))
      have htri : ‖fderiv ℝ φ u0 v‖ - ‖fderiv ℝ φ u v‖ ≤ ‖fderiv ℝ φ u v - fderiv ℝ φ u0 v‖ := by
        rw [norm_sub_rev]
        exact norm_sub_norm_le _ _
      linarith [hL0_lo v]
    have hclose_y : ∀ u ∈ ball u0 ρ2, frobNorm (projPt (g u) - y) ≤ η0 := by
      intro u hu
      have hu_r2 : dist u u0 < r2 := by
        have h1 : dist u u0 < ρ2 := by simpa [Metric.mem_ball] using hu
        have h2 : ρ2 ≤ r2 / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
        linarith
      have hφ_close : ‖projPt (g u) - x0‖ < η0 / (2 * ((n + 1 : ℕ) : ℝ)) := by
        simpa [φ, hφu0, dist_eq_norm] using hr2_bd hu_r2
      have hfn1 : frobNorm (projPt (g u) - x0) ≤ η0 / 2 := by
        have h1 := frobNorm_le_mul_norm (projPt (g u) - x0)
        have h2 : ((n + 1 : ℕ) : ℝ) * ‖projPt (g u) - x0‖ ≤
            ((n + 1 : ℕ) : ℝ) * (η0 / (2 * ((n + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left (le_of_lt hφ_close) (Nat.cast_nonneg _)
        have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
        have h3 : ((n + 1 : ℕ) : ℝ) * (η0 / (2 * ((n + 1 : ℕ) : ℝ))) = η0 / 2 := by
          field_simp [ne_of_gt hn1]
        linarith
      have hfn2 : frobNorm (x0 - y) < η0 / 2 := by
        have hy' : frobDistSq x0 y < δ ^ 2 := by rwa [frobDistSq_comm] at hy
        have hlt : frobNorm (x0 - y) < δ := frobNorm_lt_of_distSq_lt hδ hy'
        have hδle : δ ≤ η0 / 2 := min_le_left _ _
        linarith
      have htri := frobNorm_sub_le (projPt (g u)) x0 y
      linarith
    have hu12 := local_strict_convex_contradiction hUopen hgDiff hgProp hρ hB hm0 hc0 hη0
      (min_le_left _ _) hball4 hB_bd hm0_bd rfl hηM hlo_fd hclose_y hu1 hu2 hmin1 hmin2
    rw [hu12]

-- Section 6: Global open neighborhood, continuous nearest-point retraction, cutoff extension

private lemma tendsto_frobDistSq {n : ℕ} {a b : ℕ → HSpace n} {A B : HSpace n}
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B)) :
    Tendsto (fun k => frobDistSq (a k) (b k)) atTop (𝓝 (frobDistSq A B)) := by
  have heq : (fun k => frobDistSq (a k) (b k)) =
      fun k => ∑ p : Fin (n + 1) × Fin (n + 1), ‖a k p - b k p‖ ^ 2 := by
    ext k
    simp [frobDistSq, frobSq_eq_sum_norm_sq]
  rw [heq, frobDistSq, frobSq_eq_sum_norm_sq]
  refine tendsto_finsetSum _ fun p _ => ?_
  exact (((tendsto_pi_nhds.mp ha p).sub (tendsto_pi_nhds.mp hb p)).norm).pow 2

private lemma continuousOn_nearest {n : ℕ} {X O0 : Set (HSpace n)}
    (hXcomp : IsCompact X) (r : HSpace n → HSpace n)
    (hr_mem : ∀ y, r y ∈ X)
    (hr_min : ∀ y, ∀ x ∈ X, frobDistSq (r y) y ≤ frobDistSq x y)
    (hO0_uniq : ∀ y ∈ O0, ∀ x1 ∈ X, ∀ x2 ∈ X,
      (∀ x ∈ X, frobDistSq x1 y ≤ frobDistSq x y) →
      (∀ x ∈ X, frobDistSq x2 y ≤ frobDistSq x y) →
      x1 = x2) :
    ContinuousOn r O0 := by
  intro y hy
  refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  by_contra hfail
  have hseq : ∀ k : ℕ, ∃ yk : HSpace n,
      dist yk y < 1 / ((k : ℝ) + 1) ∧ ε ≤ dist (r yk) (r y) := by
    intro k
    by_contra hno
    apply hfail
    refine ⟨1 / ((k : ℝ) + 1), by positivity, ?_⟩
    intro yk hyk
    by_contra hge
    exact hno ⟨yk, hyk, le_of_not_gt hge⟩
  choose yseq hyseq_dist hyseq_far using hseq
  obtain ⟨xstar, hxstar_mem, φ, hφ_mono, hφ_lim⟩ :=
    hXcomp.tendsto_subseq (fun k => hr_mem (yseq k))
  have hyseq_lim : Tendsto (fun k => yseq (φ k)) atTop (𝓝 y) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hη
    refine ⟨K, fun k hk => ?_⟩
    have h1 : dist (yseq (φ k)) y < 1 / ((φ k : ℝ) + 1) := hyseq_dist (φ k)
    have h2 : (K : ℝ) + 1 ≤ (φ k : ℝ) + 1 := by
      have : K ≤ φ k := le_trans hk (hφ_mono.id_le k)
      exact_mod_cast Nat.add_le_add_right this 1
    have h3 : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) h2
    linarith
  have hxstar_min : ∀ x ∈ X, frobDistSq xstar y ≤ frobDistSq x y := by
    intro x hx
    have hlimL := tendsto_frobDistSq hφ_lim hyseq_lim
    have hlimR := tendsto_frobDistSq (tendsto_const_nhds (x := x)) hyseq_lim
    exact le_of_tendsto_of_tendsto hlimL hlimR
      (Eventually.of_forall fun k => hr_min (yseq (φ k)) x hx)
  have hxeq : xstar = r y := hO0_uniq y hy xstar hxstar_mem (r y) (hr_mem y) hxstar_min (hr_min y)
  rw [hxeq] at hφ_lim
  have hdist_lim : Tendsto (fun k => dist (r (yseq (φ k))) (r y)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hφ_lim
  have hge : ε ≤ 0 := ge_of_tendsto hdist_lim (Eventually.of_forall fun k => hyseq_far (φ k))
  linarith

private lemma exists_thickening_in_open {n : ℕ} {X O0 : Set (HSpace n)}
    (hXcomp : IsCompact X) (hXne : X.Nonempty) (hO0_open : IsOpen O0) (hX_sub : X ⊆ O0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y : HSpace n, Metric.infDist y X ≤ 2 * ε → y ∈ O0 := by
  have hrad : ∀ x : X, ∃ r0 : ℝ, 0 < r0 ∧ ball x.1 (4 * r0) ⊆ O0 := by
    intro x
    rcases Metric.mem_nhds_iff.mp (hO0_open.mem_nhds (hX_sub x.2)) with ⟨s, hs, hs_sub⟩
    refine ⟨s / 4, by positivity, ?_⟩
    simpa [show 4 * (s / 4) = s by ring] using hs_sub
  choose rad hrad_pos hrad_sub using hrad
  let cover : X → Set (HSpace n) := fun x => ball x.1 (rad x)
  have hcov : X ⊆ ⋃ x : X, cover x := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hrad_pos ⟨x, hx⟩)⟩
  obtain ⟨F, hF⟩ := hXcomp.elim_finite_subcover cover (fun _ => isOpen_ball) hcov
  have hFne : F.Nonempty := by
    rcases hXne with ⟨x, hx⟩
    rcases Set.mem_iUnion₂.mp (hF hx) with ⟨a, ha, _⟩
    exact ⟨a, ha⟩
  obtain ⟨aMin, _, haMin⟩ := Finset.exists_min_image F rad hFne
  refine ⟨rad aMin, hrad_pos aMin, ?_⟩
  intro y hy
  have hlt : Metric.infDist y X < 3 * rad aMin := by
    have := hrad_pos aMin
    linarith
  obtain ⟨x, hxX, hxy⟩ := (Metric.infDist_lt_iff hXne).mp hlt
  rcases Set.mem_iUnion₂.mp (hF hxX) with ⟨a, haF, hxa⟩
  have hrad_ge : rad aMin ≤ rad a := haMin a haF
  refine hrad_sub a ?_
  rw [Metric.mem_ball]
  have htri : dist y a.1 ≤ dist y x + dist x a.1 := dist_triangle y x a.1
  have hxa' : dist x a.1 < rad a := by simpa [cover, Metric.mem_ball] using hxa
  linarith

private lemma h2_proof :
    OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro n d X hX
  have hXcomp : IsCompact X := isCompact_of_projAlg hX.1
  have hXne : X.Nonempty := hX.2.1.nonempty
  let O0 : Set (HSpace n) :=
    ⋃ x0 ∈ X, ⋃ (δ : ℝ) (_ : 0 < δ ∧
      ∀ y : HSpace n, frobDistSq y x0 < δ ^ 2 →
      ∀ x1 ∈ X, ∀ x2 ∈ X,
        (∀ x ∈ X, frobDistSq x1 y ≤ frobDistSq x y) →
        (∀ x ∈ X, frobDistSq x2 y ≤ frobDistSq x y) →
        x1 = x2),
      {y : HSpace n | frobDistSq y x0 < δ ^ 2}
  have hO0_open : IsOpen O0 :=
    isOpen_biUnion fun _ _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
      isOpen_lt (continuous_frobDistSq.comp (continuous_id.prodMk continuous_const)) continuous_const
  have hX_sub_O0 : X ⊆ O0 := by
    intro x0 hx0
    rcases exists_unique_nearest_ball hX x0 hx0 with ⟨δ, hδ, huniq⟩
    refine Set.mem_biUnion hx0 (Set.mem_iUnion.mpr ⟨δ, Set.mem_iUnion.mpr ⟨⟨hδ, huniq⟩, ?_⟩⟩)
    rw [Set.mem_ofPred_eq, frobDistSq_self]
    exact sq_pos_of_pos hδ
  have hO0_uniq : ∀ y ∈ O0, ∀ x1 ∈ X, ∀ x2 ∈ X,
      (∀ x ∈ X, frobDistSq x1 y ≤ frobDistSq x y) →
      (∀ x ∈ X, frobDistSq x2 y ≤ frobDistSq x y) →
      x1 = x2 := by
    intro y hy
    rcases Set.mem_iUnion₂.mp hy with ⟨x0, _, hy1⟩
    rcases Set.mem_iUnion₂.mp hy1 with ⟨δ, ⟨_, huniq⟩, hy2⟩
    exact huniq y hy2
  have hex_min : ∀ y : HSpace n, ∃ x0 ∈ X, ∀ x ∈ X, frobDistSq x0 y ≤ frobDistSq x y := by
    intro y
    have hcont : ContinuousOn (fun x => frobDistSq x y) X :=
      (continuous_frobDistSq.comp (continuous_id.prodMk continuous_const)).continuousOn
    obtain ⟨x0, hx0, hmin⟩ := hXcomp.exists_isMinOn hXne hcont
    exact ⟨x0, hx0, fun x hx => hmin hx⟩
  let r : HSpace n → HSpace n := fun y => Classical.choose (hex_min y)
  have hr_mem : ∀ y, r y ∈ X := fun y => (Classical.choose_spec (hex_min y)).1
  have hr_min : ∀ y, ∀ x ∈ X, frobDistSq (r y) y ≤ frobDistSq x y :=
    fun y => (Classical.choose_spec (hex_min y)).2
  have hr_fix : ∀ x ∈ X, r x = x := by
    intro x hx
    have h0 : frobDistSq (r x) x ≤ frobDistSq x x := hr_min x x hx
    rw [frobDistSq_self] at h0
    exact sub_eq_zero.mp ((frobSq_eq_zero_iff _).mp (le_antisymm h0 (frobSq_nonneg _)))
  have hr_cont : ContinuousOn r O0 := continuousOn_nearest hXcomp r hr_mem hr_min hO0_uniq
  obtain ⟨ε, hε, hthick⟩ := exists_thickening_in_open hXcomp hXne hO0_open hX_sub_O0
  let O : Set (HSpace n) := {y : HSpace n | Metric.infDist y X < ε}
  have hO_open : IsOpen O := isOpen_lt (Metric.continuous_infDist_pt X) continuous_const
  have hX_sub_O : X ⊆ O := fun x hx => by
    rw [Set.mem_ofPred_eq, Metric.infDist_zero_of_mem hx]
    exact hε
  have hO_sub_O0 : O ⊆ O0 := fun y hy => hthick y (by
    have : Metric.infDist y X < ε := hy
    linarith)
  let χ : HSpace n → ℝ := fun y => max 0 (min 1 (2 - Metric.infDist y X / ε))
  have hχ_cont : Continuous χ :=
    continuous_const.max (continuous_const.min
      (continuous_const.sub ((Metric.continuous_infDist_pt X).div_const ε)))
  have hχ_one : ∀ y ∈ O, χ y = 1 := by
    intro y hy
    have hdiv : Metric.infDist y X / ε < 1 := (div_lt_one hε).mpr hy
    have hge : 1 ≤ 2 - Metric.infDist y X / ε := by linarith
    simp only [χ, min_eq_left hge, max_eq_right zero_le_one]
  have hχ_zero : ∀ y : HSpace n, 2 * ε ≤ Metric.infDist y X → χ y = 0 := by
    intro y hy
    have hdiv : 2 ≤ Metric.infDist y X / ε := (le_div_iff₀ hε).mpr hy
    have hle0 : 2 - Metric.infDist y X / ε ≤ 0 := by linarith
    have hmin : min 1 (2 - Metric.infDist y X / ε) = 2 - Metric.infDist y X / ε :=
      min_eq_right (by linarith)
    simp only [χ, hmin, max_eq_left hle0]
  let Rfun : HSpace n → HSpace n := fun y => if y ∈ O0 then χ y • r y else 0
  have hR_cont : Continuous Rfun := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : Metric.infDist y X ≤ 2 * ε
    · have hyO0 : y ∈ O0 := hthick y hy
      have h1 : ContinuousAt (fun z => χ z • r z) y :=
        hχ_cont.continuousAt.smul (hr_cont.continuousAt (hO0_open.mem_nhds hyO0))
      refine h1.congr ?_
      filter_upwards [hO0_open.mem_nhds hyO0] with z hz
      simp [Rfun, hz]
    · have hygt : 2 * ε < Metric.infDist y X := lt_of_not_ge hy
      have hopen2 : IsOpen {z : HSpace n | 2 * ε < Metric.infDist z X} :=
        isOpen_lt continuous_const (Metric.continuous_infDist_pt X)
      refine (continuousAt_const (y := (0 : HSpace n))).congr ?_
      filter_upwards [hopen2.mem_nhds hygt] with z hz
      have hχ0 : χ z = 0 := hχ_zero z (le_of_lt hz)
      by_cases hzO0 : z ∈ O0 <;> simp [Rfun, hzO0, hχ0]
  let R : C(HSpace n, HSpace n) := ⟨Rfun, hR_cont⟩
  have hR_eq_r : ∀ y ∈ O, R y = r y := fun y hy => by
    simp [R, Rfun, hO_sub_O0 hy, hχ_one y hy]
  have hR_maps : MapsTo R O X := fun y hy => by
    rw [hR_eq_r y hy]
    exact hr_mem y
  have hR_fix : EqOn R id X := fun x hx => by
    rw [hR_eq_r x (hX_sub_O hx)]
    exact hr_fix x hx
  obtain ⟨M, hM⟩ := hXcomp.isBounded.subset_closedBall (0 : HSpace n)
  have hO_sub_cb : O ⊆ closedBall (0 : HSpace n) (M + ε) := by
    intro y hy
    obtain ⟨x, hxX, hxy⟩ := (Metric.infDist_lt_iff hXne).mp hy
    have hxM : dist x 0 ≤ M := by simpa [Metric.mem_closedBall] using hM hxX
    rw [Metric.mem_closedBall]
    have htri := dist_triangle y x 0
    linarith
  have hR_uc : UniformContinuousOn R O :=
    ((isCompact_closedBall (0 : HSpace n) (M + ε)).uniformContinuousOn_of_continuous
      R.continuous.continuousOn).mono hO_sub_cb
  exact ⟨O, R, hO_open, hX_sub_O, hR_maps, hR_fix, hR_uc⟩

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

private lemma finite_betti_from_retract {n : ℕ} {X O : Set (HSpace n)}
    (hXcomp : IsCompact X) (hXne : X.Nonempty)
    (R : C(HSpace n, HSpace n)) (hRmaps : MapsTo R O X) (hRfix : EqOn R id X)
    (hThick : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ X, ball x (2 * r) ⊆ O) (j : ℕ) :
    ∃ (N : ℕ) (p : Chain j (HSpace n) →ₗ[ℚ] (Fin N → ℚ)),
      ∀ f : Dual ℚ (Chain j (HSpace n)), (∀ b, ChainIn X b → f (boundary j b) = 0) →
      ∃ v : Dual ℚ (Fin N → ℚ), ∀ a, ChainIn X a → IsCycle a → f a = v (p a) := by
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
  let _ : FiniteDimensional ℚ H := hH_fin
  let N : ℕ := Module.finrank ℚ H
  let e : H ≃ₗ[ℚ] (Fin N → ℚ) := (Module.finBasis ℚ H).equivFun
  obtain ⟨P, hP⟩ := LinearMap.exists_extend e.toLinearMap
  let p : Chain j (HSpace n) →ₗ[ℚ] (Fin N → ℚ) := P.comp B.mkQ
  refine ⟨N, p, ?_⟩
  intro f hf
  have hB_ker : B ≤ LinearMap.ker f := by
    rw [Submodule.span_le]
    rintro _ ⟨b, hbX, rfl⟩
    exact hf b hbX
  let fbar : (Chain j (HSpace n) ⧸ B) →ₗ[ℚ] ℚ := B.liftQ f hB_ker
  let v : Dual ℚ (Fin N → ℚ) := (fbar.comp H.subtype).comp e.symm.toLinearMap
  refine ⟨v, fun a haX hcyc => ?_⟩
  have haH : B.mkQ a ∈ H := Submodule.mem_map_of_mem (Submodule.subset_span ⟨haX, hcyc⟩)
  have hp_eq : p a = e ⟨B.mkQ a, haH⟩ := by
    change P (B.mkQ a) = e ⟨B.mkQ a, haH⟩
    have h1 := LinearMap.congr_fun hP ⟨B.mkQ a, haH⟩
    simpa using h1
  change f a = fbar (e.symm (p a))
  rw [hp_eq, e.symm_apply_apply]
  rfl

private theorem h3_proof :
    OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro n d X hX
  dsimp only
  intro j
  obtain ⟨O, R, hOopen, hXsub, hRmaps, hRfix, _⟩ := h2_proof n d X hX
  have hXcomp : IsCompact X := isCompact_of_projAlg hX.1
  have hXne : X.Nonempty := hX.2.1.nonempty
  obtain ⟨ε, hε, hthick⟩ := exists_thickening_in_open hXcomp hXne hOopen hXsub
  have hThick : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ X, ball x (2 * r) ⊆ O := by
    refine ⟨ε, hε, fun x hx y hy => hthick y ?_⟩
    exact (Metric.infDist_le_dist_of_mem hx).trans (le_of_lt (Metric.mem_ball.mp hy))
  exact finite_betti_from_retract hXcomp hXne R hRmaps hRfix hThick j

end HodgeFiniteBettiH3Aux

open HodgeFiniteBettiH3Aux in
theorem OMA.solution :
    OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 :=
  h3_proof
