-- Reduction R1 for NavierStokes.navier_stokes_existence_and_smoothness_R3.R1.H1.R1.H2
-- (Full 7-parameter Euclidean + Parabolic Symmetry Normalization to Canonical Unit-Axis Data).
--
-- Proves unconditionally that every nonzero smooth rapidly decaying divergence-free initial
-- datum u0 on R^3 can be reduced via:
--   1. Spatial translation (x -> x + a) to place a nonzero velocity vector at the origin;
--   2. Explicit O(3) Householder orthogonal reflection Q : R^3 ~=li R^3 aligning u1(0) onto
--      the positive first coordinate axis ||u1(0)|| * e0;
--   3. Exact parabolic Navier-Stokes scaling lambda = ||u1(0)|| > 0, transforming
--      (v(x, t), p(x, t)) <-> (lambda * v(lambda * x, lambda^2 * t), lambda^2 * p(lambda * x, lambda^2 * t)),
--      preserving unit viscosity nu = 1, global smooth finite-energy solutions, and finite-time
--      blowup with discrete H^m Sobolev bounds;
-- to the canonical unit-axis origin velocity u0 0 = EuclideanSpace.single 0 1.
-- Splits the normalized canonical problem cleanly into:
--   H1: small initial L^2 norm (eLpNorm u0 2 volume <= 1),
--   H2: large initial L^2 norm (1 < eLpNorm u0 2 volume).
--
-- Author: Xavier Butler (with AI research assistance).

import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H1_R1
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H1_R1_H2_R1

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian RealInnerProductSpace ENNReal

section SymmetryHelpers

private noncomputable def e0 : ℝ³ := EuclideanSpace.single 0 1

private lemma norm_e0 : ‖e0‖ = 1 := by
  simp [e0]

private noncomputable def householderMap (z : ℝ³) : ℝ³ →ₗ[ℝ] ℝ³ where
  toFun x := x - (2 * ⟪x, z⟫_ℝ / ‖z‖ ^ 2) • z
  map_add' x y := by
    rw [inner_add_left]
    have h : 2 * (⟪x, z⟫_ℝ + ⟪y, z⟫_ℝ) / ‖z‖ ^ 2 =
        2 * ⟪x, z⟫_ℝ / ‖z‖ ^ 2 + 2 * ⟪y, z⟫_ℝ / ‖z‖ ^ 2 := by ring
    rw [h, add_smul]
    abel
  map_smul' c x := by
    rw [inner_smul_left]
    simp only [conj_trivial, RingHom.id_apply, smul_sub, smul_smul]
    congr 2; ring

private lemma householderMap_involutive {z : ℝ³} (hz : z ≠ 0) :
    Function.Involutive (householderMap z) := by
  intro x
  have hz2 : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  simp only [householderMap, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left, inner_smul_left,
    conj_trivial, real_inner_self_eq_norm_sq]
  have hcoef : 2 * (⟪x, z⟫_ℝ - 2 * ⟪x, z⟫_ℝ / ‖z‖ ^ 2 * ‖z‖ ^ 2) / ‖z‖ ^ 2 =
      -(2 * ⟪x, z⟫_ℝ / ‖z‖ ^ 2) := by
    field_simp [hz2]; ring
  rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]

private lemma householderMap_norm {z : ℝ³} (hz : z ≠ 0) (x : ℝ³) :
    ‖householderMap z x‖ = ‖x‖ := by
  have hz2 : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hsq : ‖householderMap z x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [householderMap, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq,
      real_inner_comm z x]
    field_simp [hz2]; ring
  nlinarith [norm_nonneg (householderMap z x), norm_nonneg x]

private lemma exists_householder_align (w : ℝ³) :
    ∃ Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³, (∀ x, Q (Q x) = x) ∧ Q w = ‖w‖ • e0 := by
  by_cases hwe : w = ‖w‖ • e0
  · exact ⟨LinearIsometryEquiv.refl ℝ ℝ³, fun _ => rfl, hwe⟩
  · let z : ℝ³ := w - ‖w‖ • e0
    have hz : z ≠ 0 := sub_ne_zero.mpr hwe
    have hz2 : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
    let Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
      { toLinearEquiv := LinearEquiv.ofInvolutive (householderMap z) (householderMap_involutive hz)
        norm_map' := householderMap_norm hz }
    refine ⟨Q, fun x => householderMap_involutive hz x, ?_⟩
    change w - (2 * ⟪w, z⟫_ℝ / ‖z‖ ^ 2) • z = ‖w‖ • e0
    have hnorm_z : ‖z‖ ^ 2 = 2 * ⟪w, z⟫_ℝ := by
      have h1 : ‖z‖ ^ 2 = ‖w‖ ^ 2 - 2 * ‖w‖ * ⟪w, e0⟫_ℝ + ‖w‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [z, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          conj_trivial, real_inner_self_eq_norm_sq, norm_e0, real_inner_comm e0 w]
        ring
      have h2 : 2 * ⟪w, z⟫_ℝ = 2 * ‖w‖ ^ 2 - 2 * ‖w‖ * ⟪w, e0⟫_ℝ := by
        simp only [z, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
        ring
      linarith
    rw [hnorm_z, div_self (by rwa [← hnorm_z]), one_smul]
    dsimp only [z]; abel

private lemma fderiv_conj_iso (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (hQ : ∀ x, Q (Q x) = x)
    {u : ℝ³ → ℝ³} (hu : Differentiable ℝ u) (x : ℝ³) :
    fderiv ℝ (fun y => Q (u (Q y))) x =
      Q.toContinuousLinearMap.comp ((fderiv ℝ u (Q x)).comp Q.toContinuousLinearMap) := by
  have h1 : HasFDerivAt (fun y => Q y) Q.toContinuousLinearMap x := Q.toContinuousLinearMap.hasFDerivAt
  have h2 : HasFDerivAt u (fderiv ℝ u (Q x)) (Q x) := (hu (Q x)).hasFDerivAt
  have h3 : HasFDerivAt (fun y => Q y) Q.toContinuousLinearMap (u (Q x)) := Q.toContinuousLinearMap.hasFDerivAt
  have hcomp := h3.comp x (h2.comp x h1)
  have _ := hQ
  exact hcomp.fderiv

private lemma fderiv_comp_add_r3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℝ³ → E) (a x : ℝ³) :
    fderiv ℝ (fun y => u (y + a)) x = fderiv ℝ u (x + a) :=
  fderiv_comp_add_right a

private lemma divergence_conj_iso (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (hQ : ∀ x, Q (Q x) = x)
    {u : ℝ³ → ℝ³} (hu : Differentiable ℝ u) (x : ℝ³) :
    ∇⬝ (fun y => Q (u (Q y))) x = ∇⬝ u (Q x) := by
  unfold divergence
  rw [fderiv_conj_iso Q hQ hu x]
  have hsymm : Q.symm = Q := by
    apply LinearIsometryEquiv.ext; intro y
    exact Q.symm_apply_eq.mpr (hQ y).symm
  have heq : (Q.toContinuousLinearMap.comp ((fderiv ℝ u (Q x)).comp Q.toContinuousLinearMap)).toLinearMap =
      Q.toLinearEquiv.conj (fderiv ℝ u (Q x)).toLinearMap := by
    apply LinearMap.ext; intro y
    change Q ((fderiv ℝ u (Q x)) (Q y)) = Q ((fderiv ℝ u (Q x)) (Q.symm y))
    rw [hsymm]
  rw [heq]
  exact LinearMap.trace_conj' (fderiv ℝ u (Q x)).toLinearMap Q.toLinearEquiv

private lemma Q_clm_apply (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (x : ℝ³) :
    Q.toContinuousLinearMap x = Q x := rfl

private lemma gradient_comp_iso (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (hQ : ∀ x, Q (Q x) = x)
    {p : ℝ³ → ℝ} (hp : Differentiable ℝ p) (x : ℝ³) :
    gradient (fun y => p (Q y)) x = Q (gradient p (Q x)) := by
  apply ext_inner_right ℝ
  intro y
  have hfd : fderiv ℝ (fun z => p (Q z)) x = (fderiv ℝ p (Q x)).comp Q.toContinuousLinearMap :=
    ((hp (Q x)).hasFDerivAt.comp x Q.toContinuousLinearMap.hasFDerivAt).fderiv
  have h1 : ⟪gradient (fun z => p (Q z)) x, y⟫_ℝ = (fderiv ℝ (fun z => p (Q z)) x) y := by
    simp [gradient, InnerProductSpace.toDual_symm_apply]
  have h2 : ⟪gradient p (Q x), Q y⟫_ℝ = (fderiv ℝ p (Q x)) (Q y) := by
    simp [gradient, InnerProductSpace.toDual_symm_apply]
  have h3 : ⟪Q (gradient p (Q x)), y⟫_ℝ = ⟪gradient p (Q x), Q y⟫_ℝ := by
    calc ⟪Q (gradient p (Q x)), y⟫_ℝ
        = ⟪Q (Q (gradient p (Q x))), Q y⟫_ℝ := (Q.inner_map_map _ _).symm
      _ = ⟪gradient p (Q x), Q y⟫_ℝ := by rw [hQ]
  rw [h1, hfd, ContinuousLinearMap.comp_apply, Q_clm_apply, ← h2, h3]

private lemma laplacian_conj_iso (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (hQ : ∀ x, Q (Q x) = x)
    {u : ℝ³ → ℝ³} (hu : ContDiff ℝ ∞ u) (x : ℝ³) :
    Δ (fun y => Q (u (Q y))) x = Q (Δ u (Q x)) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let bQ := b.map Q
  have h1 := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    (fun y => Q (u (Q y))) b) x
  have h2 := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u bQ) (Q x)
  rw [h1, h2, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have huQ : ContDiff ℝ ∞ (fun y => u (Q y)) := hu.comp Q.toContinuousLinearMap.contDiff
  have h2le : ((2 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hleft := Q.toContinuousLinearMap.iteratedFDeriv_comp_left (f := fun y => u (Q y))
    (huQ.contDiffAt.of_le h2le) (x := x) (i := 2) (by rfl)
  have hright := Q.toContinuousLinearMap.iteratedFDeriv_comp_right (f := u)
    (hu.of_le h2le) x (i := 2) (by rfl)
  have _ := hQ
  have hcomp : (fun y => Q (u (Q y))) = Q.toContinuousLinearMap ∘ (fun y => u (Q y)) := rfl
  rw [hcomp, hleft]
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, Q_clm_apply]
  have hcomp2 : (fun y => u (Q y)) = u ∘ Q.toContinuousLinearMap := rfl
  rw [hcomp2, hright]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  congr 1
  ext j
  fin_cases j <;> rfl

private lemma norm_iteratedFDeriv_conj_iso (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    {u : ℝ³ → ℝ³} (hu : ContDiff ℝ ∞ u) (m : ℕ) (x : ℝ³) :
    ‖iteratedFDeriv ℝ m (fun y => Q (u (Q y))) x‖ = ‖iteratedFDeriv ℝ m u (Q x)‖ := by
  have huQ : ContDiff ℝ ∞ (fun y => u (Q y)) := hu.comp Q.toContinuousLinearMap.contDiff
  have hcomp1 : (fun y => Q (u (Q y))) = Q ∘ (fun y => u (Q y)) := rfl
  have hcomp2 : (fun y => u (Q y)) = u ∘ Q := rfl
  rw [hcomp1, Q.norm_iteratedFDeriv_comp_left (f := fun y => u (Q y)) x (i := m),
    hcomp2, Q.norm_iteratedFDeriv_comp_right (f := u) x (i := m)]

private lemma initialVelocityConditionDecay_conj_iso (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (hQ : ∀ x, Q (Q x) = x)
    {u₀ : ℝ³ → ℝ³} (hu₀ : InitialVelocityConditionDecay u₀) :
    InitialVelocityConditionDecay (fun x => Q (u₀ (Q x))) where
  div_free := fun x => by
    rw [divergence_conj_iso Q hQ (hu₀.smooth.differentiable (by simp)) x]
    exact hu₀.div_free (Q x)
  smooth := Q.toContinuousLinearMap.contDiff.comp (hu₀.smooth.comp Q.toContinuousLinearMap.contDiff)
  decay := fun m K => by
    obtain ⟨C, hC⟩ := hu₀.decay m K
    refine ⟨C, fun x => ?_⟩
    rw [norm_iteratedFDeriv_conj_iso Q hu₀.smooth m x, ← Q.norm_map x]
    exact hC (Q x)

private lemma initialVelocityConditionDecay_comp_add {u₀ : ℝ³ → ℝ³}
    (hu₀ : InitialVelocityConditionDecay u₀) (a : ℝ³) :
    InitialVelocityConditionDecay (fun x => u₀ (x + a)) where
  div_free := fun x => by
    unfold divergence; rw [fderiv_comp_add_right]; exact hu₀.div_free (x + a)
  smooth := hu₀.smooth.comp (contDiff_id.add contDiff_const)
  decay := fun m K => by
    obtain ⟨C, hC⟩ := hu₀.decay m K
    let C' : ℝ := max C 0 * (1 + ‖a‖) ^ |K|
    refine ⟨C', fun x => ?_⟩
    rw [iteratedFDeriv_comp_add_right]
    have h1 : ‖iteratedFDeriv ℝ m u₀ (x + a)‖ ≤ max C 0 / (1 + ‖x + a‖) ^ K := by
      have hpos : (0 : ℝ) < (1 + ‖x + a‖) ^ K := Real.rpow_pos_of_pos (by positivity) K
      exact le_trans (hC (x + a)) (div_le_div_of_nonneg_right (le_max_left C 0) hpos.le)
    have htri1 : 1 + ‖x‖ ≤ (1 + ‖a‖) * (1 + ‖x + a‖) := by
      have hnorm : ‖x‖ ≤ ‖x + a‖ + ‖a‖ := by
        simpa [add_sub_cancel_right] using norm_sub_le (x + a) a
      nlinarith [norm_nonneg a, norm_nonneg (x + a)]
    have htri2 : 1 + ‖x + a‖ ≤ (1 + ‖a‖) * (1 + ‖x‖) := by
      have hnorm : ‖x + a‖ ≤ ‖x‖ + ‖a‖ := norm_add_le x a
      nlinarith [norm_nonneg a, norm_nonneg x]
    have hratio : 1 / (1 + ‖x + a‖) ^ K ≤ (1 + ‖a‖) ^ |K| / (1 + ‖x‖) ^ K := by
      have hp1 : (0 : ℝ) < 1 + ‖x‖ := by positivity
      have hp2 : (0 : ℝ) < 1 + ‖x + a‖ := by positivity
      have hpa : (0 : ℝ) < 1 + ‖a‖ := by positivity
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hp2 K) (Real.rpow_pos_of_pos hp1 K), one_mul]
      by_cases hK : 0 ≤ K
      · rw [abs_of_nonneg hK]
        calc (1 + ‖x‖) ^ K ≤ ((1 + ‖a‖) * (1 + ‖x + a‖)) ^ K :=
              Real.rpow_le_rpow hp1.le htri1 hK
          _ = (1 + ‖a‖) ^ K * (1 + ‖x + a‖) ^ K := Real.mul_rpow hpa.le hp2.le
      · push Not at hK
        rw [abs_of_neg hK]
        have h1' : (1 + ‖x + a‖) ^ (-K) ≤ ((1 + ‖a‖) * (1 + ‖x‖)) ^ (-K) :=
          Real.rpow_le_rpow hp2.le htri2 (by linarith)
        rw [Real.mul_rpow hpa.le hp1.le] at h1'
        have hmul := mul_le_mul_of_nonneg_left h1'
          (mul_pos (Real.rpow_pos_of_pos hp1 K) (Real.rpow_pos_of_pos hp2 K)).le
        have hid1 : (1 + ‖x + a‖) ^ K * (1 + ‖x + a‖) ^ (-K) = 1 := by
          rw [← Real.rpow_add hp2, add_neg_cancel, Real.rpow_zero]
        have hid2 : (1 + ‖x‖) ^ K * (1 + ‖x‖) ^ (-K) = 1 := by
          rw [← Real.rpow_add hp1, add_neg_cancel, Real.rpow_zero]
        calc (1 + ‖x‖) ^ K
            = ((1 + ‖x‖) ^ K * (1 + ‖x + a‖) ^ K) * (1 + ‖x + a‖) ^ (-K) := by
              rw [mul_assoc, hid1, mul_one]
          _ ≤ ((1 + ‖x‖) ^ K * (1 + ‖x + a‖) ^ K) * ((1 + ‖a‖) ^ (-K) * (1 + ‖x‖) ^ (-K)) := hmul
          _ = (1 + ‖a‖) ^ (-K) * (1 + ‖x + a‖) ^ K * ((1 + ‖x‖) ^ K * (1 + ‖x‖) ^ (-K)) := by ring
          _ = (1 + ‖a‖) ^ (-K) * (1 + ‖x + a‖) ^ K := by rw [hid2, mul_one]
    calc ‖iteratedFDeriv ℝ m u₀ (x + a)‖
        ≤ max C 0 / (1 + ‖x + a‖) ^ K := h1
      _ = max C 0 * (1 / (1 + ‖x + a‖) ^ K) := by ring
      _ ≤ max C 0 * ((1 + ‖a‖) ^ |K| / (1 + ‖x‖) ^ K) :=
          mul_le_mul_of_nonneg_left hratio (le_max_right C 0)
      _ = C' / (1 + ‖x‖) ^ K := by dsimp only [C']; ring

private lemma initialVelocityConditionDecay_rescale_pos {u₀ : ℝ³ → ℝ³}
    (hu₀ : InitialVelocityConditionDecay u₀) {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    InitialVelocityConditionDecay (fun x : ℝ³ => γ • u₀ (α • x)) := by
  have hsm_mul : ContDiff ℝ ∞ (fun x : ℝ³ => α • x) := contDiff_id.const_smul α
  have hcd_comp : ContDiff ℝ ∞ (fun x : ℝ³ => u₀ (α • x)) := hu₀.smooth.comp hsm_mul
  have hsm : ContDiff ℝ ∞ (fun x : ℝ³ => γ • u₀ (α • x)) := hcd_comp.const_smul γ
  refine ⟨⟨?_, hsm⟩, ?_⟩
  · intro x
    have hd : DifferentiableAt ℝ (fun y : ℝ³ => u₀ (α • y)) x :=
      hcd_comp.differentiable (by simp) x
    rw [divergence_smul γ hd, divergence, fderiv_comp_smul α]
    have htr : ((α • fderiv ℝ u₀ (α • x)).trace ℝ ℝ³) =
        α * (fderiv ℝ u₀ (α • x)).trace ℝ ℝ³ := by
      change (LinearMap.trace ℝ ℝ³) (α • (fderiv ℝ u₀ (α • x)).toLinearMap) = _
      rw [map_smul, smul_eq_mul]
    rw [htr, show (fderiv ℝ u₀ (α • x)).trace ℝ ℝ³ = 0 from hu₀.div_free (α • x), mul_zero, mul_zero]
  · intro m K
    let K' : ℝ := max K 0
    have hK'0 : 0 ≤ K' := le_max_right K 0
    have hKK' : K ≤ K' := le_max_left K 0
    let c : ℝ := min α 1
    have hc : 0 < c := lt_min hα zero_lt_one
    obtain ⟨C₀, hC₀⟩ := hu₀.decay m K'
    refine ⟨max C₀ 0 * γ * α ^ m * c ^ (-K'), fun x => ?_⟩
    have h1 : iteratedFDeriv ℝ m (fun y : ℝ³ => γ • u₀ (α • y)) x =
        γ • (α ^ m • iteratedFDeriv ℝ m u₀ (α • x)) := by
      rw [iteratedFDeriv_const_smul_apply' (hcd_comp.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
      exact congrArg (γ • ·) (congrFun (iteratedFDeriv_comp_const_smul (i := m) (f := u₀) α
        (hu₀.smooth.of_le (WithTop.coe_le_coe.mpr le_top))) x)
    rw [h1, norm_smul, norm_smul, Real.norm_of_nonneg (le_of_lt hγ),
      Real.norm_of_nonneg (pow_nonneg (le_of_lt hα) m)]
    have h1x_pos : 0 < 1 + ‖x‖ := by positivity
    have h1x_ge1 : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
    have h1ax_pos : 0 < 1 + ‖α • x‖ := by positivity
    have hax_ge : c * (1 + ‖x‖) ≤ 1 + ‖α • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt hα)]
      have hc1 : c ≤ 1 := min_le_right α 1
      have hca : c ≤ α := min_le_left α 1
      nlinarith [norm_nonneg x]
    have hpow_le : c ^ K' * (1 + ‖x‖) ^ K' ≤ (1 + ‖α • x‖) ^ K' := by
      rw [← Real.mul_rpow (le_of_lt hc) (le_of_lt h1x_pos)]
      exact Real.rpow_le_rpow (by positivity) hax_ge hK'0
    have hpow_K : (1 + ‖x‖) ^ K ≤ (1 + ‖x‖) ^ K' :=
      Real.rpow_le_rpow_of_exponent_le h1x_ge1 hKK'
    have hpow_comb : c ^ K' * (1 + ‖x‖) ^ K ≤ (1 + ‖α • x‖) ^ K' :=
      (mul_le_mul_of_nonneg_left hpow_K (Real.rpow_nonneg (le_of_lt hc) K')).trans hpow_le
    have hinv_le : 1 / (1 + ‖α • x‖) ^ K' ≤ c ^ (-K') / (1 + ‖x‖) ^ K := by
      have heq : c ^ (-K') / (1 + ‖x‖) ^ K = 1 / (c ^ K' * (1 + ‖x‖) ^ K) := by
        rw [Real.rpow_neg (le_of_lt hc)]; ring
      rw [heq]
      exact one_div_le_one_div_of_le (by positivity) hpow_comb
    have hdec' : ‖iteratedFDeriv ℝ m u₀ (α • x)‖ ≤ max C₀ 0 * (c ^ (-K') / (1 + ‖x‖) ^ K) := by
      calc ‖iteratedFDeriv ℝ m u₀ (α • x)‖
          ≤ C₀ / (1 + ‖α • x‖) ^ K' := hC₀ (α • x)
        _ ≤ max C₀ 0 / (1 + ‖α • x‖) ^ K' :=
            div_le_div_of_nonneg_right (le_max_left C₀ 0) (Real.rpow_nonneg (le_of_lt h1ax_pos) K')
        _ = max C₀ 0 * (1 / (1 + ‖α • x‖) ^ K') := by ring
        _ ≤ max C₀ 0 * (c ^ (-K') / (1 + ‖x‖) ^ K) :=
            mul_le_mul_of_nonneg_left hinv_le (le_max_right C₀ 0)
    calc γ * (α ^ m * ‖iteratedFDeriv ℝ m u₀ (α • x)‖)
        = (γ * α ^ m) * ‖iteratedFDeriv ℝ m u₀ (α • x)‖ := by ring
      _ ≤ (γ * α ^ m) * (max C₀ 0 * (c ^ (-K') / (1 + ‖x‖) ^ K)) :=
          mul_le_mul_of_nonneg_left hdec' (by positivity)
      _ = max C₀ 0 * γ * α ^ m * c ^ (-K') / (1 + ‖x‖) ^ K := by ring

private lemma laplacian_rescale {f : ℝ³ → ℝ³} (hf : ContDiff ℝ ∞ f) (α γ : ℝ) (x : ℝ³) :
    Δ (fun y : ℝ³ => γ • f (α • y)) x = (γ * α ^ 2) • Δ f (α • x) := by
  have h1 := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis
    (fun y : ℝ³ => γ • f (α • y))) x
  have h2 := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis f) (α • x)
  rw [h1, h2, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hcd_comp : ContDiff ℝ ∞ (fun y : ℝ³ => f (α • y)) :=
    hf.comp (contDiff_id.const_smul α)
  rw [iteratedFDeriv_const_smul_apply' (hcd_comp.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
  have hcomp := congrFun (iteratedFDeriv_comp_const_smul (i := 2) (f := f) α
    (hf.of_le (WithTop.coe_le_coe.mpr le_top))) x
  rw [hcomp]
  simp only [smul_apply, smul_smul]

private lemma gradient_rescale {f : ℝ³ → ℝ} (hf : ContDiff ℝ ∞ f) (α c : ℝ) (x : ℝ³) :
    gradient (fun y : ℝ³ => c * f (α • y)) x = (c * α) • gradient f (α • x) := by
  have hcd_comp : ContDiff ℝ ∞ (fun y : ℝ³ => f (α • y)) :=
    hf.comp (contDiff_id.const_smul α)
  have hd_comp : DifferentiableAt ℝ (fun y : ℝ³ => f (α • y)) x :=
    hcd_comp.differentiable (by simp) x
  simp only [gradient, ← smul_eq_mul]
  rw [fderiv_fun_const_smul hd_comp c, fderiv_comp_smul α, smul_smul, map_smul]
  simp only [smul_eq_mul]

private lemma hasDerivWithinAt_const_mul_id (β : ℝ) (S : Set ℝ) (t : ℝ) :
    HasDerivWithinAt (fun s : ℝ => β * s) β S t := by
  have h := ((ContinuousLinearMap.toSpanSingleton ℝ β).hasFDerivAt (x := t)).hasFDerivWithinAt (s := S)
  have hfun : (⇑(ContinuousLinearMap.toSpanSingleton ℝ β)) = fun s : ℝ => β * s :=
    funext fun s => by simp [smul_eq_mul, mul_comm]
  rw [hfun] at h
  exact h

private lemma derivWithin_time_rescale_Ici {f : ℝ → ℝ³} (hf : ContDiffOn ℝ ∞ f (Ici 0))
    {β γ t : ℝ} (ht : 0 ≤ t) (hβ : 0 < β) :
    derivWithin (fun s : ℝ => γ • f (β * s)) (Ici 0) t =
      (γ * β) • derivWithin f (Ici 0) (β * t) := by
  have hβt : 0 ≤ β * t := mul_nonneg (le_of_lt hβ) ht
  have hd_f : HasDerivWithinAt f (derivWithin f (Ici 0) (β * t)) (Ici 0) (β * t) :=
    (hf.differentiableOn (by simp) (β * t) hβt).hasDerivWithinAt
  have hd_mul : HasDerivWithinAt (fun s : ℝ => β * s) β (Ici 0) t :=
    hasDerivWithinAt_const_mul_id β (Ici 0) t
  have hmaps : MapsTo (fun s : ℝ => β * s) (Ici 0) (Ici 0) :=
    fun s hs => mul_nonneg (le_of_lt hβ) hs
  have hcomp : HasDerivWithinAt (fun s : ℝ => γ • f (β * s))
      (β • (γ • derivWithin f (Ici 0) (β * t))) (Ici 0) t := by
    have hsm : HasFDerivAt (fun v : ℝ³ => γ • v) (γ • ContinuousLinearMap.id ℝ ℝ³) (f (β * t)) :=
      (γ • ContinuousLinearMap.id ℝ ℝ³).hasFDerivAt
    simpa [Function.comp_def] using hsm.comp_hasDerivWithinAt t (hd_f.scomp t hd_mul hmaps)
  rw [hcomp.derivWithin (uniqueDiffOn_Ici 0 t ht), smul_smul, mul_comm]

private lemma derivWithin_time_rescale_Ico {T : ℝ} {f : ℝ → ℝ³} (hf : ContDiffOn ℝ ∞ f (Ico 0 T))
    {β γ t : ℝ} (ht0 : 0 ≤ t) (htT : β * t < T) (hβ : 0 < β) :
    derivWithin (fun s : ℝ => γ • f (β * s)) (Ici 0) t =
      (γ * β) • derivWithin f (Ici 0) (β * t) := by
  have hβt_Ico : β * t ∈ Ico 0 T := ⟨mul_nonneg (le_of_lt hβ) ht0, htT⟩
  have ht_Ico : t ∈ Ico 0 (T / β) := ⟨ht0, (lt_div_iff₀ hβ).mpr (by linarith)⟩
  have hIco_eq : Ico (0 : ℝ) T = Ici 0 ∩ Iio T := rfl
  have hIco_eq2 : Ico (0 : ℝ) (T / β) = Ici 0 ∩ Iio (T / β) := rfl
  have hdw_f : derivWithin f (Ico 0 T) (β * t) = derivWithin f (Ici 0) (β * t) := by
    rw [hIco_eq]
    exact derivWithin_inter (isOpen_Iio.mem_nhds htT)
  have hdw_g : derivWithin (fun s : ℝ => γ • f (β * s)) (Ico 0 (T / β)) t =
      derivWithin (fun s : ℝ => γ • f (β * s)) (Ici 0) t := by
    rw [hIco_eq2]
    exact derivWithin_inter (isOpen_Iio.mem_nhds ht_Ico.2)
  have hd_f : HasDerivWithinAt f (derivWithin f (Ico 0 T) (β * t)) (Ico 0 T) (β * t) :=
    (hf.differentiableOn (by simp) (β * t) hβt_Ico).hasDerivWithinAt
  have hd_mul : HasDerivWithinAt (fun s : ℝ => β * s) β (Ico 0 (T / β)) t :=
    hasDerivWithinAt_const_mul_id β (Ico 0 (T / β)) t
  have hmaps : MapsTo (fun s : ℝ => β * s) (Ico 0 (T / β)) (Ico 0 T) :=
    fun s hs => ⟨mul_nonneg (le_of_lt hβ) hs.1, by
      have h1 := (lt_div_iff₀ hβ).mp hs.2; linarith⟩
  have hcomp : HasDerivWithinAt (fun s : ℝ => γ • f (β * s))
      (β • (γ • derivWithin f (Ico 0 T) (β * t))) (Ico 0 (T / β)) t := by
    have hsm : HasFDerivAt (fun v : ℝ³ => γ • v) (γ • ContinuousLinearMap.id ℝ ℝ³) (f (β * t)) :=
      (γ • ContinuousLinearMap.id ℝ ℝ³).hasFDerivAt
    simpa [Function.comp_def] using hsm.comp_hasDerivWithinAt t (hd_f.scomp t hd_mul hmaps)
  rw [← hdw_g, ← hdw_f, hcomp.derivWithin (uniqueDiffOn_Ico 0 (T / β) t ht_Ico), smul_smul, mul_comm]

private lemma lintegral_comp_smul_R3 {α : ℝ} (hα : 0 < α) (g : ℝ³ → ℝ≥0∞) :
    (∫⁻ x : ℝ³, g (α • x)) = ENNReal.ofReal (α⁻¹ ^ 3) * ∫⁻ y : ℝ³, g y := by
  let e : ℝ³ ≃ᵐ ℝ³ := (Homeomorph.smul (isUnit_iff_ne_zero.mpr (ne_of_gt hα)).unit).toMeasurableEquiv
  have he_fn : (e : ℝ³ → ℝ³) = fun x => α • x := rfl
  have hfin : Module.finrank ℝ ℝ³ = 3 := finrank_euclideanSpace_fin
  have hmap : Measure.map e volume = ENNReal.ofReal (α⁻¹ ^ 3) • volume := by
    rw [he_fn, Measure.map_addHaar_smul (volume : Measure ℝ³) (ne_of_gt hα), hfin,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hα) 3)), inv_pow]
  have h1 : (∫⁻ x : ℝ³, g (e x)) = ∫⁻ y : ℝ³, g y ∂Measure.map e volume :=
    (lintegral_map_equiv g e).symm
  change (∫⁻ x : ℝ³, g (e x)) = _
  rw [h1, hmap, lintegral_smul_measure, smul_eq_mul]

private lemma integral_comp_smul_R3 {α : ℝ} (hα : 0 < α) (g : ℝ³ → ℝ) :
    (∫ x : ℝ³, g (α • x)) = α⁻¹ ^ 3 * ∫ y : ℝ³, g y := by
  let e : ℝ³ ≃ᵐ ℝ³ := (Homeomorph.smul (isUnit_iff_ne_zero.mpr (ne_of_gt hα)).unit).toMeasurableEquiv
  have he_fn : (e : ℝ³ → ℝ³) = fun x => α • x := rfl
  have hfin : Module.finrank ℝ ℝ³ = 3 := finrank_euclideanSpace_fin
  have hmap : Measure.map e volume = ENNReal.ofReal (α⁻¹ ^ 3) • volume := by
    rw [he_fn, Measure.map_addHaar_smul (volume : Measure ℝ³) (ne_of_gt hα), hfin,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hα) 3)), inv_pow]
  change (∫ x : ℝ³, g (e x)) = _
  rw [← integral_map_equiv e g, hmap, integral_smul_measure,
    ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr (le_of_lt hα)) 3), smul_eq_mul]

private lemma eLpNorm_comp_smul_R3 {E : Type*} [NormedAddCommGroup E]
    {α : ℝ} (hα : 0 < α) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpT : p ≠ ⊤) (f : ℝ³ → E) :
    eLpNorm (fun x : ℝ³ => f (α • x)) p volume =
      ENNReal.ofReal ((α⁻¹ ^ 3) ^ (1 / p.toReal)) * eLpNorm f p volume := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpT, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpT]
  rw [lintegral_comp_smul_R3 hα (fun y => ‖f y‖ₑ ^ p.toReal),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.ofReal_rpow_of_pos (pow_pos (inv_pos.mpr hα) 3)]

private lemma contDiff_iteratedFDeriv_infty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ³ → E} (hf : ContDiff ℝ ∞ f) (k : ℕ) : ContDiff ℝ ∞ (iteratedFDeriv ℝ k f) :=
  hf.iteratedFDeriv_right (i := k) (m := ∞) (by
    change ((⊤ : ℕ∞) : WithTop ℕ∞) + ((k : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    rw [← WithTop.coe_add, WithTop.coe_le_coe]
    exact le_top)

private lemma conv_symm (a : ℝ³) (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (hQ : ∀ x, Q (Q x) = x) (lam : ℝ)
    {u : ℝ³ → ℝ³} (hu : ContDiff ℝ ∞ u) (x : ℝ³) :
    fderiv ℝ (fun z => lam • Q (u (lam • Q (z - a)))) x (lam • Q (u (lam • Q (x - a)))) =
      (lam ^ 3) • Q (fderiv ℝ u (lam • Q (x - a)) (u (lam • Q (x - a)))) := by
  let g : ℝ³ → ℝ³ := fun w => lam • u (lam • w)
  have hg : ContDiff ℝ ∞ g := (hu.comp (contDiff_id.const_smul lam)).const_smul lam
  have hfun : (fun z => lam • Q (u (lam • Q (z - a)))) = fun z => (fun w => Q (g (Q w))) (z + (-a)) := by
    funext z; simp only [g, sub_eq_add_neg, map_smul]
  rw [hfun, fderiv_comp_add_r3 (fun w => Q (g (Q w))) (-a) x,
    fderiv_conj_iso Q hQ (hg.differentiable (by simp)) (x + (-a))]
  simp only [ContinuousLinearMap.comp_apply, Q_clm_apply, ← sub_eq_add_neg, map_smul, hQ]
  have hfd_g : fderiv ℝ g (Q (x - a)) = (lam ^ 2) • fderiv ℝ u (lam • Q (x - a)) := by
    have hcomp_diff : DifferentiableAt ℝ (fun w => u (lam • w)) (Q (x - a)) :=
      (hu.comp (contDiff_id.const_smul lam)).differentiable (by simp) _
    change fderiv ℝ (fun w => lam • u (lam • w)) (Q (x - a)) = _
    rw [fderiv_fun_const_smul hcomp_diff lam, fderiv_comp_smul lam, smul_smul, sq]
  rw [hfd_g, smul_apply, map_smul, smul_smul]
  congr 1; ring

private lemma laplacian_symm (a : ℝ³) (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (hQ : ∀ x, Q (Q x) = x) (lam : ℝ)
    {u : ℝ³ → ℝ³} (hu : ContDiff ℝ ∞ u) (x : ℝ³) :
    Δ (fun z => lam • Q (u (lam • Q (z - a)))) x = (lam ^ 3) • Q (Δ u (lam • Q (x - a))) := by
  let g : ℝ³ → ℝ³ := fun w => lam • u (lam • w)
  have hg : ContDiff ℝ ∞ g := (hu.comp (contDiff_id.const_smul lam)).const_smul lam
  have hfun : (fun z => lam • Q (u (lam • Q (z - a)))) = fun z => (fun w => Q (g (Q w))) (z + (-a)) := by
    funext z; simp only [g, sub_eq_add_neg, map_smul]
  have hlap_add : Δ (fun z => lam • Q (u (lam • Q (z - a)))) x = Δ (fun w => Q (g (Q w))) (x + (-a)) := by
    rw [hfun]
    simp only [Laplacian.laplacian, tensorIteratedFDerivTwo, bilinearIteratedFDerivTwo]
    have hf1 : fderiv ℝ (fun z => (fun w => Q (g (Q w))) (z + (-a))) =
        fun z => fderiv ℝ (fun w => Q (g (Q w))) (z + (-a)) :=
      funext fun z => fderiv_comp_add_r3 (fun w => Q (g (Q w))) (-a) z
    rw [hf1, fderiv_comp_add_r3 (fun w => fderiv ℝ (fun w' => Q (g (Q w'))) w) (-a) x]
  rw [hlap_add, laplacian_conj_iso Q hQ hg (x + (-a)),
    laplacian_rescale hu lam lam (Q (x + (-a))), map_smul]
  simp only [← sub_eq_add_neg, show lam * lam ^ 2 = lam ^ 3 by ring]

private lemma gradient_symm (a : ℝ³) (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (hQ : ∀ x, Q (Q x) = x) (lam : ℝ)
    {p : ℝ³ → ℝ} (hp : ContDiff ℝ ∞ p) (x : ℝ³) :
    gradient (fun z => lam ^ 2 * p (lam • Q (z - a))) x = (lam ^ 3) • Q (gradient p (lam • Q (x - a))) := by
  let g : ℝ³ → ℝ := fun w => lam ^ 2 * p (lam • w)
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul (hp.comp (contDiff_id.const_smul lam))
  have hfun : (fun z => lam ^ 2 * p (lam • Q (z - a))) = fun z => (fun w => g (Q w)) (z + (-a)) := by
    funext z; simp only [g, sub_eq_add_neg]
  have hg_add : gradient (fun z => lam ^ 2 * p (lam • Q (z - a))) x =
      gradient (fun w => g (Q w)) (x + (-a)) := by
    rw [hfun]; unfold gradient
    rw [fderiv_comp_add_r3 (fun w => g (Q w)) (-a) x]
  rw [hg_add, gradient_comp_iso Q hQ (hg.differentiable (by simp)) (x + (-a)),
    gradient_rescale hp lam (lam ^ 2) (Q (x + (-a))), map_smul]
  simp only [← sub_eq_add_neg, show lam ^ 2 * lam = lam ^ 3 by ring]

private lemma divergence_symm (a : ℝ³) (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (hQ : ∀ x, Q (Q x) = x) (lam : ℝ)
    {u : ℝ³ → ℝ³} (hu : ContDiff ℝ ∞ u) (x : ℝ³) :
    ∇⬝ (fun z => lam • Q (u (lam • Q (z - a)))) x = lam ^ 2 * ∇⬝ u (lam • Q (x - a)) := by
  let g : ℝ³ → ℝ³ := fun w => lam • u (lam • w)
  have hg : ContDiff ℝ ∞ g := (hu.comp (contDiff_id.const_smul lam)).const_smul lam
  have hfun : (fun z => lam • Q (u (lam • Q (z - a)))) = fun z => (fun w => Q (g (Q w))) (z + (-a)) := by
    funext z; simp only [g, sub_eq_add_neg, map_smul]
  rw [hfun]; unfold divergence
  rw [fderiv_comp_add_r3 (fun w => Q (g (Q w))) (-a) x]
  change ∇⬝ (fun w => Q (g (Q w))) (x + (-a)) = _
  rw [divergence_conj_iso Q hQ (hg.differentiable (by simp)) (x + (-a))]
  have hcomp_diff : DifferentiableAt ℝ (fun w => u (lam • w)) (Q (x + (-a))) :=
    (hu.comp (contDiff_id.const_smul lam)).differentiable (by simp) _
  change ∇⬝ (fun w => lam • u (lam • w)) (Q (x + (-a))) = _
  rw [divergence_smul lam hcomp_diff, divergence, fderiv_comp_smul lam]
  have htr : ((lam • fderiv ℝ u (lam • Q (x + (-a)))).trace ℝ ℝ³) =
      lam * (fderiv ℝ u (lam • Q (x + (-a)))).trace ℝ ℝ³ := by
    change (LinearMap.trace ℝ ℝ³) (lam • (fderiv ℝ u (lam • Q (x + (-a)))).toLinearMap) = _
    rw [map_smul, smul_eq_mul]
  rw [htr, ← sub_eq_add_neg]; ring

private lemma iteratedFDeriv_comp_add_r3 (m : ℕ) (u : ℝ³ → ℝ³) (a x : ℝ³) :
    iteratedFDeriv ℝ m (fun y => u (y + a)) x = iteratedFDeriv ℝ m u (x + a) :=
  iteratedFDeriv_comp_add_right m a x

private lemma eLpNorm_comp_add_right {E : Type*} [NormedAddCommGroup E]
    (f : ℝ³ → E) (a : ℝ³) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤) :
    eLpNorm (fun x : ℝ³ => f (x + a)) p volume = eLpNorm f p volume := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt]
  congr 1
  exact (measurePreserving_add_right volume a).lintegral_comp_emb
    (MeasurableEquiv.addRight a).measurableEmbedding (fun x : ℝ³ => ‖f x‖ₑ ^ p.toReal)

private lemma eLpNorm_comp_iso {E : Type*} [NormedAddCommGroup E]
    (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (f : ℝ³ → E) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤) :
    eLpNorm (fun x : ℝ³ => f (Q x)) p volume = eLpNorm f p volume := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt]
  congr 1
  exact Q.measurePreserving.lintegral_comp_emb
    Q.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun x : ℝ³ => ‖f x‖ₑ ^ p.toReal)

private lemma norm_iteratedFDeriv_symm (a : ℝ³) (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    {lam : ℝ} (hlam : 0 < lam) {u : ℝ³ → ℝ³} (hu : ContDiff ℝ ∞ u) (m : ℕ) (x : ℝ³) :
    ‖iteratedFDeriv ℝ m (fun z => lam • Q (u (lam • Q (z - a)))) x‖ =
      lam ^ (m + 1) * ‖iteratedFDeriv ℝ m u (lam • Q (x + (-a)))‖ := by
  let h : ℝ³ → ℝ³ := fun w => u (lam • w)
  have hh : ContDiff ℝ ∞ h := hu.comp (contDiff_id.const_smul lam)
  let g : ℝ³ → ℝ³ := fun w => lam • h w
  have hg : ContDiff ℝ ∞ g := hh.const_smul lam
  have hfun : (fun z => lam • Q (u (lam • Q (z - a)))) = fun z => (fun w => Q (g (Q w))) (z + (-a)) := by
    funext z; simp only [g, h, sub_eq_add_neg, map_smul]
  rw [hfun, iteratedFDeriv_comp_add_r3 m (fun w => Q (g (Q w))) (-a) x,
    norm_iteratedFDeriv_conj_iso Q hg m (x + (-a))]
  change ‖iteratedFDeriv ℝ m (fun w => lam • h w) (Q (x + (-a)))‖ = _
  rw [iteratedFDeriv_const_smul_apply' (hh.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
  have hcomp := congrFun (iteratedFDeriv_comp_const_smul (i := m) (f := u) lam
    (hu.of_le (WithTop.coe_le_coe.mpr le_top))) (Q (x + (-a)))
  change ‖lam • iteratedFDeriv ℝ m (fun w => u (lam • w)) (Q (x + (-a)))‖ = _
  rw [hcomp, norm_smul, norm_smul, Real.norm_of_nonneg (le_of_lt hlam),
    Real.norm_of_nonneg (pow_nonneg (le_of_lt hlam) m), pow_succ]
  ring

private lemma eLpNorm_fun_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (f : ℝ³ → E) (p : ℝ≥0∞) :
    eLpNorm (fun x : ℝ³ => c • f x) p volume = ‖c‖ₑ * eLpNorm f p volume :=
  eLpNorm_const_smul c f p volume

private lemma eLpNorm_iteratedFDeriv_symm (a : ℝ³) (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    {lam : ℝ} (hlam : 0 < lam) {u : ℝ³ → ℝ³} (hu : ContDiff ℝ ∞ u) (m : ℕ) :
    eLpNorm (iteratedFDeriv ℝ m (fun z => lam • Q (u (lam • Q (z - a))))) 2 volume =
      ENNReal.ofReal (lam ^ (m + 1) * (lam⁻¹ ^ 3) ^ ((1 : ℝ) / 2)) *
        eLpNorm (iteratedFDeriv ℝ m u) 2 volume := by
  have hp0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hpt : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h1 : eLpNorm (iteratedFDeriv ℝ m (fun z => lam • Q (u (lam • Q (z - a))))) 2 volume =
      eLpNorm (fun x => lam ^ (m + 1) • ‖iteratedFDeriv ℝ m u (lam • Q (x + (-a)))‖) 2 volume := by
    rw [← eLpNorm_norm (f := iteratedFDeriv ℝ m (fun z => lam • Q (u (lam • Q (z - a)))))]
    congr 1; funext x
    simpa [smul_eq_mul] using norm_iteratedFDeriv_symm a Q hlam hu m x
  have h2 : eLpNorm (fun x => lam ^ (m + 1) • ‖iteratedFDeriv ℝ m u (lam • Q (x + (-a)))‖) 2 volume =
      ENNReal.ofReal (lam ^ (m + 1)) * eLpNorm (fun x => ‖iteratedFDeriv ℝ m u (lam • Q (x + (-a)))‖) 2 volume := by
    rw [eLpNorm_fun_const_smul, ← ofReal_norm, Real.norm_of_nonneg (pow_nonneg (le_of_lt hlam) _)]
  have h3 : eLpNorm (fun x => ‖iteratedFDeriv ℝ m u (lam • Q (x + (-a)))‖) 2 volume =
      eLpNorm (fun z => ‖iteratedFDeriv ℝ m u (lam • Q z)‖) 2 volume :=
    eLpNorm_comp_add_right (fun z => ‖iteratedFDeriv ℝ m u (lam • Q z)‖) (-a) hp0 hpt
  have h4 : eLpNorm (fun z => ‖iteratedFDeriv ℝ m u (lam • Q z)‖) 2 volume =
      eLpNorm (fun w => ‖iteratedFDeriv ℝ m u (lam • w)‖) 2 volume :=
    eLpNorm_comp_iso Q (fun w => ‖iteratedFDeriv ℝ m u (lam • w)‖) hp0 hpt
  have h5 : eLpNorm (fun w => ‖iteratedFDeriv ℝ m u (lam • w)‖) 2 volume =
      ENNReal.ofReal ((lam⁻¹ ^ 3) ^ ((1 : ℝ) / 2)) * eLpNorm (iteratedFDeriv ℝ m u) 2 volume := by
    have hs := eLpNorm_comp_smul_R3 hlam (p := 2) hp0 hpt (fun w => ‖iteratedFDeriv ℝ m u w‖)
    have h2r : ((2 : ℝ≥0∞).toReal) = (2 : ℝ) := by norm_num
    rw [h2r] at hs
    rw [hs, eLpNorm_norm]
  rw [h1, h2, h3, h4, h5, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hlam) _)]

private lemma eLpNorm_two_symm (a : ℝ³) (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    {lam : ℝ} (hlam : 0 < lam) (u : ℝ³ → ℝ³) :
    eLpNorm (fun z => lam • Q (u (lam • Q (z - a)))) 2 volume =
      ENNReal.ofReal (lam * (lam⁻¹ ^ 3) ^ ((1 : ℝ) / 2)) * eLpNorm u 2 volume := by
  have hp0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hpt : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h1 : eLpNorm (fun z => lam • Q (u (lam • Q (z - a)))) 2 volume =
      eLpNorm (fun z => lam • Q (u (lam • Q (z + (-a))))) 2 volume := by
    have hfun : (fun z => lam • Q (u (lam • Q (z - a)))) =
        fun z => lam • Q (u (lam • Q (z + (-a)))) := by
      funext z; simp [sub_eq_add_neg]
    rw [hfun]
  have h2 : eLpNorm (fun z => lam • Q (u (lam • Q (z + (-a))))) 2 volume =
      eLpNorm (fun w => lam • Q (u (lam • Q w))) 2 volume :=
    eLpNorm_comp_add_right (fun w => lam • Q (u (lam • Q w))) (-a) hp0 hpt
  have h3 : eLpNorm (fun w => lam • Q (u (lam • Q w))) 2 volume =
      eLpNorm (fun w => lam • Q (u (lam • w))) 2 volume :=
    eLpNorm_comp_iso Q (fun w => lam • Q (u (lam • w))) hp0 hpt
  have h4 : eLpNorm (fun w => lam • Q (u (lam • w))) 2 volume =
      ENNReal.ofReal lam * eLpNorm (fun w => u (lam • w)) 2 volume := by
    rw [eLpNorm_fun_const_smul, ← ofReal_norm, Real.norm_of_nonneg (le_of_lt hlam)]
    congr 1
    rw [← eLpNorm_norm (f := fun w => Q (u (lam • w))), ← eLpNorm_norm (f := fun w => u (lam • w))]
    congr 1; funext w; exact Q.norm_map _
  have h5 : eLpNorm (fun w => u (lam • w)) 2 volume =
      ENNReal.ofReal ((lam⁻¹ ^ 3) ^ ((1 : ℝ) / 2)) * eLpNorm u 2 volume := by
    have hs := eLpNorm_comp_smul_R3 hlam (p := 2) hp0 hpt u
    have h2r : ((2 : ℝ≥0∞).toReal) = (2 : ℝ) := by norm_num
    rwa [h2r] at hs
  rw [h1, h2, h3, h4, h5, ← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt hlam)]

private lemma transform_global_solution (a : ℝ³) (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (hQ : ∀ x, Q (Q x) = x)
    {lam : ℝ} (hlam : 0 < lam) {u₀ : ℝ³ → ℝ³}
    {v₃ : ℝ³ → ℝ → ℝ³} {p₃ : ℝ³ → ℝ → ℝ}
    (hsol : NavierStokesExistenceAndSmoothnessRn 1
      (fun x => lam⁻¹ • Q (u₀ (Q (lam⁻¹ • x) + a))) 0 v₃ p₃) :
    ∃ v p, NavierStokesExistenceAndSmoothnessRn 1 u₀ 0 v p := by
  let v : ℝ³ → ℝ → ℝ³ := fun x t => lam • Q (v₃ (lam • Q (x - a)) (lam ^ 2 * t))
  let p : ℝ³ → ℝ → ℝ := fun x t => lam ^ 2 * p₃ (lam • Q (x - a)) (lam ^ 2 * t)
  refine ⟨v, p, ?_⟩
  have hv₃_sm : ContDiffOn ℝ ∞ (↿v₃) (univ ×ˢ Ici 0) := hsol.velocity_smooth
  have hp₃_sm : ContDiffOn ℝ ∞ (↿p₃) (univ ×ˢ Ici 0) := hsol.pressure_smooth
  have hmap_xt : ContDiff ℝ ∞ (fun q : ℝ³ × ℝ => (lam • Q (q.1 - a), lam ^ 2 * q.2)) :=
    ((Q.toContinuousLinearMap.contDiff.comp (contDiff_fst.sub contDiff_const)).const_smul lam).prodMk
      (contDiff_const.mul contDiff_snd)
  have hv_sm : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ici 0) :=
    (Q.toContinuousLinearMap.contDiff.comp_contDiffOn
      (hv₃_sm.comp hmap_xt.contDiffOn (fun q hq => ⟨trivial, mul_nonneg (sq_nonneg lam) hq.2⟩))).const_smul lam
  have hp_sm : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ici 0) :=
    contDiffOn_const.mul (hp₃_sm.comp hmap_xt.contDiffOn (fun q hq => ⟨trivial, mul_nonneg (sq_nonneg lam) hq.2⟩))
  have hv₃_slice : ∀ t ≥ 0, ContDiff ℝ ∞ (v₃ · t) := fun t ht =>
    hv₃_sm.comp_contDiff (contDiff_id.prodMk contDiff_const) (fun _ => ⟨trivial, ht⟩)
  have hp₃_slice : ∀ t ≥ 0, ContDiff ℝ ∞ (p₃ · t) := fun t ht =>
    hp₃_sm.comp_contDiff (contDiff_id.prodMk contDiff_const) (fun _ => ⟨trivial, ht⟩)
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
  refine ⟨⟨?_, ?_, ?_, hv_sm, hp_sm⟩, ?_, ?_⟩
  · intro x t ht
    have ht' : 0 ≤ lam ^ 2 * t := mul_nonneg (sq_nonneg lam) ht
    have hslice_v : ContDiff ℝ ∞ (v₃ · (lam ^ 2 * t)) := hv₃_slice _ ht'
    have hslice_p : ContDiff ℝ ∞ (p₃ · (lam ^ 2 * t)) := hp₃_slice _ ht'
    let y : ℝ³ := lam • Q (x - a)
    have hdt : derivWithin (v x ·) (Ici 0) t =
        (lam ^ 3) • Q (derivWithin (v₃ y ·) (Ici 0) (lam ^ 2 * t)) := by
      have hcd_t : ContDiffOn ℝ ∞ (fun s => Q (v₃ y s)) (Ici 0) :=
        Q.toContinuousLinearMap.contDiff.comp_contDiffOn
          (hv₃_sm.comp (contDiffOn_const.prodMk contDiffOn_id) (fun s hs => ⟨trivial, hs⟩))
      have h1 := derivWithin_time_rescale_Ici hcd_t ht hlam2 (γ := lam)
      have hQ_dw : derivWithin (fun s => Q (v₃ y s)) (Ici 0) (lam ^ 2 * t) =
          Q (derivWithin (v₃ y ·) (Ici 0) (lam ^ 2 * t)) := by
        have hv_t : ContDiffOn ℝ ∞ (v₃ y ·) (Ici 0) :=
          hv₃_sm.comp (contDiffOn_const.prodMk contDiffOn_id) (fun s hs => ⟨trivial, hs⟩)
        have hd := (hv_t.differentiableOn (by simp) (lam ^ 2 * t) ht').hasDerivWithinAt
        exact (Q.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt _ hd).derivWithin
          (uniqueDiffOn_Ici 0 (lam ^ 2 * t) ht')
      rw [hQ_dw] at h1
      simpa [v, y, pow_succ, mul_comm, mul_left_comm] using h1
    have hpde3 := hsol.navier_stokes y (lam ^ 2 * t) ht'
    simp only [one_smul, Pi.zero_apply, add_zero] at hpde3 ⊢
    rw [hdt, conv_symm a Q hQ lam hslice_v x, laplacian_symm a Q hQ lam hslice_v x,
      gradient_symm a Q hQ lam hslice_p x, ← smul_add, ← map_add, hpde3, map_sub, smul_sub]
  · intro x t ht
    have ht' : 0 ≤ lam ^ 2 * t := mul_nonneg (sq_nonneg lam) ht
    rw [divergence_symm a Q hQ lam (hv₃_slice _ ht') x, hsol.div_free _ _ ht', mul_zero]
  · intro x
    simp only [v, mul_zero, hsol.initial_condition, smul_smul, mul_inv_cancel₀ (ne_of_gt hlam),
      inv_mul_cancel₀ (ne_of_gt hlam), one_smul, map_smul, hQ, sub_add_cancel]
  · intro t ht
    have ht' : 0 ≤ lam ^ 2 * t := mul_nonneg (sq_nonneg lam) ht
    have hslice_v : ContDiff ℝ ∞ (v₃ · (lam ^ 2 * t)) := hv₃_slice _ ht'
    have hmem3 : MemLp (v₃ · (lam ^ 2 * t)) 2 volume := by
      have h := hsol.integrable (lam ^ 2 * t) ht'
      exact ⟨hslice_v.continuous.aestronglyMeasurable, by simpa [eLpNorm_norm] using h.2⟩
    have hcont : Continuous (fun x => ‖v x t‖) :=
      (hv_sm.comp_contDiff (contDiff_id.prodMk contDiff_const) (fun _ => ⟨trivial, ht⟩)).continuous.norm
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_norm]
    dsimp only [v]
    rw [eLpNorm_two_symm a Q hlam (fun x => v₃ x (lam ^ 2 * t))]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmem3.2
  · obtain ⟨E, hE⟩ := hsol.globally_bounded_energy
    refine ⟨lam⁻¹ * max E 0 + 1, fun t ht => ?_⟩
    have ht' : 0 ≤ lam ^ 2 * t := mul_nonneg (sq_nonneg lam) ht
    have hnorm_pt : (fun x : ℝ³ => ‖v x t‖ ^ 2) =
        fun x => lam ^ 2 * (fun w => ‖v₃ (lam • w) (lam ^ 2 * t)‖ ^ 2) (Q (x + (-a))) := by
      funext x
      simp only [v, norm_smul, Real.norm_of_nonneg (le_of_lt hlam), Q.norm_map, mul_pow, sub_eq_add_neg]
    rw [hnorm_pt, integral_const_mul]
    have h1 : (∫ x : ℝ³, (fun w => ‖v₃ (lam • w) (lam ^ 2 * t)‖ ^ 2) (Q (x + (-a)))) =
        ∫ w : ℝ³, ‖v₃ (lam • w) (lam ^ 2 * t)‖ ^ 2 := by
      change (∫ x : ℝ³, (fun z => (fun w => ‖v₃ (lam • w) (lam ^ 2 * t)‖ ^ 2) (Q z))
        (MeasurableEquiv.addRight (-a) x)) = _
      rw [(measurePreserving_add_right volume (-a)).integral_comp' (f := MeasurableEquiv.addRight (-a))
        (fun z => (fun w => ‖v₃ (lam • w) (lam ^ 2 * t)‖ ^ 2) (Q z))]
      exact Q.measurePreserving.integral_comp' (f := Q.toMeasurableEquiv)
        (fun w => ‖v₃ (lam • w) (lam ^ 2 * t)‖ ^ 2)
    rw [h1, integral_comp_smul_R3 hlam (fun y : ℝ³ => ‖v₃ y (lam ^ 2 * t)‖ ^ 2)]
    have halg : lam ^ 2 * (lam⁻¹ ^ 3 * ∫ y : ℝ³, ‖v₃ y (lam ^ 2 * t)‖ ^ 2) =
        lam⁻¹ * ∫ y : ℝ³, ‖v₃ y (lam ^ 2 * t)‖ ^ 2 := by
      field_simp [ne_of_gt hlam]
    rw [halg]
    have hbd : ∫ y : ℝ³, ‖v₃ y (lam ^ 2 * t)‖ ^ 2 < max E 0 :=
      lt_of_lt_of_le (hE (lam ^ 2 * t) ht') (le_max_left E 0)
    have hmul : lam⁻¹ * ∫ y : ℝ³, ‖v₃ y (lam ^ 2 * t)‖ ^ 2 < lam⁻¹ * max E 0 :=
      mul_lt_mul_of_pos_left hbd (inv_pos.mpr hlam)
    linarith

private lemma transform_blowup_solution (a : ℝ³) (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (hQ : ∀ x, Q (Q x) = x)
    {lam : ℝ} (hlam : 0 < lam) {u₀ : ℝ³ → ℝ³} {T₃ : ℝ} (hT₃ : 0 < T₃)
    {v₃ : ℝ³ → ℝ → ℝ³} {p₃ : ℝ³ → ℝ → ℝ}
    (hsol : ((∀ x, ∀ t ∈ Ico 0 T₃, derivWithin (v₃ x ·) (Ici 0) t + fderiv ℝ (v₃ · t) x (v₃ x t) =
        Δ (v₃ · t) x - gradient (p₃ · t) x) ∧
      (∀ x, ∀ t ∈ Ico 0 T₃, ∇⬝ (v₃ · t) x = 0) ∧
      (∀ x, v₃ x 0 = lam⁻¹ • Q (u₀ (Q (lam⁻¹ • x) + a))) ∧
      ContDiffOn ℝ ∞ (↿v₃) (univ ×ˢ Ico 0 T₃) ∧ ContDiffOn ℝ ∞ (↿p₃) (univ ×ˢ Ico 0 T₃) ∧
      ∀ m k : ℕ, ∃ C : ℕ, ∀ t ∈ Icc 0 (T₃ * ((k : ℝ) + 1) / ((k : ℝ) + 2)),
        eLpNorm (iteratedFDeriv ℝ m (v₃ · t)) 2 volume ≤ (C : ℝ≥0∞)) ∧
      ∀ k : ℕ, ∃ x, ∃ t ∈ Ico 0 T₃, (k : ℝ) < ‖v₃ x t‖) :
    ∃ T > (0 : ℝ), ∃ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        ∀ m k : ℕ, ∃ C : ℕ, ∀ t ∈ Icc 0 (T * ((k : ℝ) + 1) / ((k : ℝ) + 2)),
          eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ (C : ℝ≥0∞)) ∧
      ∀ k : ℕ, ∃ x, ∃ t ∈ Ico 0 T, (k : ℝ) < ‖v x t‖ := by
  rcases hsol with ⟨⟨hpde₃, hdiv₃, hinit₃, hv₃_sm, hp₃_sm, hHm₃⟩, hblow₃⟩
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
  let T : ℝ := T₃ / lam ^ 2
  have hT : 0 < T := div_pos hT₃ hlam2
  let v : ℝ³ → ℝ → ℝ³ := fun x t => lam • Q (v₃ (lam • Q (x - a)) (lam ^ 2 * t))
  let p : ℝ³ → ℝ → ℝ := fun x t => lam ^ 2 * p₃ (lam • Q (x - a)) (lam ^ 2 * t)
  refine ⟨T, hT, v, p, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x t ht
    have ht' : lam ^ 2 * t ∈ Ico 0 T₃ :=
      ⟨mul_nonneg (sq_nonneg lam) ht.1, by have h1 := (lt_div_iff₀ hlam2).mp ht.2; linarith⟩
    have hslice_v : ContDiff ℝ ∞ (v₃ · (lam ^ 2 * t)) :=
      hv₃_sm.comp_contDiff (contDiff_id.prodMk contDiff_const) (fun _ => ⟨trivial, ht'⟩)
    have hslice_p : ContDiff ℝ ∞ (p₃ · (lam ^ 2 * t)) :=
      hp₃_sm.comp_contDiff (contDiff_id.prodMk contDiff_const) (fun _ => ⟨trivial, ht'⟩)
    let y : ℝ³ := lam • Q (x - a)
    have hdt : derivWithin (v x ·) (Ici 0) t =
        (lam ^ 3) • Q (derivWithin (v₃ y ·) (Ici 0) (lam ^ 2 * t)) := by
      have hcd_t : ContDiffOn ℝ ∞ (fun s => Q (v₃ y s)) (Ico 0 T₃) :=
        Q.toContinuousLinearMap.contDiff.comp_contDiffOn
          (hv₃_sm.comp (contDiffOn_const.prodMk contDiffOn_id) (fun s hs => ⟨trivial, hs⟩))
      have h1 := derivWithin_time_rescale_Ico hcd_t ht.1 ht'.2 hlam2 (γ := lam)
      have hQ_dw : derivWithin (fun s => Q (v₃ y s)) (Ici 0) (lam ^ 2 * t) =
          Q (derivWithin (v₃ y ·) (Ici 0) (lam ^ 2 * t)) := by
        have hv_t : ContDiffOn ℝ ∞ (v₃ y ·) (Ico 0 T₃) :=
          hv₃_sm.comp (contDiffOn_const.prodMk contDiffOn_id) (fun s hs => ⟨trivial, hs⟩)
        have hdw1 : derivWithin (v₃ y ·) (Ico 0 T₃) (lam ^ 2 * t) =
            derivWithin (v₃ y ·) (Ici 0) (lam ^ 2 * t) :=
          derivWithin_inter (isOpen_Iio.mem_nhds ht'.2)
        have hdw2 : derivWithin (fun s => Q (v₃ y s)) (Ico 0 T₃) (lam ^ 2 * t) =
            derivWithin (fun s => Q (v₃ y s)) (Ici 0) (lam ^ 2 * t) :=
          derivWithin_inter (isOpen_Iio.mem_nhds ht'.2)
        have hd := (hv_t.differentiableOn (by simp) (lam ^ 2 * t) ht').hasDerivWithinAt
        rw [← hdw2, ← hdw1]
        exact (Q.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt _ hd).derivWithin
          (uniqueDiffOn_Ico 0 T₃ (lam ^ 2 * t) ht')
      rw [hQ_dw] at h1
      simpa [v, y, pow_succ, mul_comm, mul_left_comm] using h1
    rw [hdt, conv_symm a Q hQ lam hslice_v x, laplacian_symm a Q hQ lam hslice_v x,
      gradient_symm a Q hQ lam hslice_p x, ← smul_add, ← map_add, hpde₃ y (lam ^ 2 * t) ht', map_sub, smul_sub]
  · intro x t ht
    have ht' : lam ^ 2 * t ∈ Ico 0 T₃ :=
      ⟨mul_nonneg (sq_nonneg lam) ht.1, by have h1 := (lt_div_iff₀ hlam2).mp ht.2; linarith⟩
    have hslice_v : ContDiff ℝ ∞ (v₃ · (lam ^ 2 * t)) :=
      hv₃_sm.comp_contDiff (contDiff_id.prodMk contDiff_const) (fun _ => ⟨trivial, ht'⟩)
    rw [divergence_symm a Q hQ lam hslice_v x, hdiv₃ _ _ ht', mul_zero]
  · intro x
    simp only [v, mul_zero, hinit₃, smul_smul, mul_inv_cancel₀ (ne_of_gt hlam),
      inv_mul_cancel₀ (ne_of_gt hlam), one_smul, map_smul, hQ, sub_add_cancel]
  · have hmap_xt : ContDiff ℝ ∞ (fun q : ℝ³ × ℝ => (lam • Q (q.1 - a), lam ^ 2 * q.2)) :=
      ((Q.toContinuousLinearMap.contDiff.comp (contDiff_fst.sub contDiff_const)).const_smul lam).prodMk
        (contDiff_const.mul contDiff_snd)
    have hcomp : ContDiffOn ℝ ∞ (fun q : ℝ³ × ℝ => v₃ (lam • Q (q.1 - a)) (lam ^ 2 * q.2))
        (univ ×ˢ Ico 0 T) :=
      hv₃_sm.comp hmap_xt.contDiffOn (fun q hq =>
        ⟨trivial, mul_nonneg (sq_nonneg lam) hq.2.1,
          by have h1 := (lt_div_iff₀ hlam2).mp hq.2.2; linarith⟩)
    exact (Q.toContinuousLinearMap.contDiff.comp_contDiffOn hcomp).const_smul lam
  · have hmap_xt : ContDiff ℝ ∞ (fun q : ℝ³ × ℝ => (lam • Q (q.1 - a), lam ^ 2 * q.2)) :=
      ((Q.toContinuousLinearMap.contDiff.comp (contDiff_fst.sub contDiff_const)).const_smul lam).prodMk
        (contDiff_const.mul contDiff_snd)
    have hcomp : ContDiffOn ℝ ∞ (fun q : ℝ³ × ℝ => p₃ (lam • Q (q.1 - a)) (lam ^ 2 * q.2))
        (univ ×ˢ Ico 0 T) :=
      hp₃_sm.comp hmap_xt.contDiffOn (fun q hq =>
        ⟨trivial, mul_nonneg (sq_nonneg lam) hq.2.1,
          by have h1 := (lt_div_iff₀ hlam2).mp hq.2.2; linarith⟩)
    exact contDiffOn_const.mul hcomp
  · intro m k
    obtain ⟨C₃, hC₃⟩ := hHm₃ m k
    let fac : ℝ := lam ^ (m + 1) * (lam⁻¹ ^ 3) ^ ((1 : ℝ) / 2)
    refine ⟨⌈fac⌉₊ * C₃, fun t ht => ?_⟩
    have ht_Icc : lam ^ 2 * t ∈ Icc 0 (T₃ * ((k : ℝ) + 1) / ((k : ℝ) + 2)) := by
      refine ⟨mul_nonneg (sq_nonneg lam) ht.1, ?_⟩
      have h1 := mul_le_mul_of_nonneg_left ht.2 (sq_nonneg lam)
      have h2 : lam ^ 2 * (T * ((k : ℝ) + 1) / ((k : ℝ) + 2)) =
          T₃ * ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
        dsimp only [T]; field_simp [ne_of_gt hlam2]
      linarith
    have ht_Ico : lam ^ 2 * t ∈ Ico 0 T₃ := by
      refine ⟨ht_Icc.1, ?_⟩
      have hratio : ((k : ℝ) + 1) / ((k : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      have h3 : T₃ * ((k : ℝ) + 1) / ((k : ℝ) + 2) < T₃ := by
        have heq : T₃ * ((k : ℝ) + 1) / ((k : ℝ) + 2) = T₃ * (((k : ℝ) + 1) / ((k : ℝ) + 2)) := by ring
        rw [heq]; nlinarith
      exact lt_of_le_of_lt ht_Icc.2 h3
    have hslice_v : ContDiff ℝ ∞ (v₃ · (lam ^ 2 * t)) :=
      hv₃_sm.comp_contDiff (contDiff_id.prodMk contDiff_const) (fun _ => ⟨trivial, ht_Ico⟩)
    rw [eLpNorm_iteratedFDeriv_symm a Q hlam hslice_v m]
    have hfac_le : ENNReal.ofReal fac ≤ (⌈fac⌉₊ : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (Nat.le_ceil fac)
    calc ENNReal.ofReal fac * eLpNorm (iteratedFDeriv ℝ m (v₃ · (lam ^ 2 * t))) 2 volume
        ≤ (⌈fac⌉₊ : ℝ≥0∞) * (C₃ : ℝ≥0∞) := mul_le_mul' hfac_le (hC₃ (lam ^ 2 * t) ht_Icc)
      _ = ((⌈fac⌉₊ * C₃ : ℕ) : ℝ≥0∞) := by rw [Nat.cast_mul]
  · intro k
    obtain ⟨x₃, t₃, ht₃, hlt⟩ := hblow₃ ⌈(k : ℝ) / lam⌉₊
    refine ⟨Q (lam⁻¹ • x₃) + a, t₃ / lam ^ 2,
      ⟨div_nonneg ht₃.1 (sq_nonneg lam), div_lt_div_of_pos_right ht₃.2 hlam2⟩, ?_⟩
    have hx_eq : lam • Q (Q (lam⁻¹ • x₃) + a - a) = x₃ := by
      rw [add_sub_cancel_right, hQ, smul_smul, mul_inv_cancel₀ (ne_of_gt hlam), one_smul]
    have ht_eq : lam ^ 2 * (t₃ / lam ^ 2) = t₃ := mul_div_cancel₀ t₃ (ne_of_gt hlam2)
    have hnv : ‖v (Q (lam⁻¹ • x₃) + a) (t₃ / lam ^ 2)‖ = lam * ‖v₃ x₃ t₃‖ := by
      simp only [v, hx_eq, ht_eq, norm_smul, Real.norm_of_nonneg (le_of_lt hlam), Q.norm_map]
    rw [hnv]
    have hk_le : (k : ℝ) / lam ≤ (⌈(k : ℝ) / lam⌉₊ : ℝ) := Nat.le_ceil _
    have hmul : (k : ℝ) ≤ lam * (⌈(k : ℝ) / lam⌉₊ : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hk_le (le_of_lt hlam)
      rwa [mul_div_cancel₀ _ (ne_of_gt hlam)] at h1
    exact lt_of_le_of_lt hmul (mul_lt_mul_of_pos_left hlt hlam)

end SymmetryHelpers

def H1 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →
    u₀ 0 = EuclideanSpace.single 0 1 → eLpNorm u₀ 2 volume ≤ 1 →
    (∃ v p, NavierStokesExistenceAndSmoothnessRn 1 u₀ 0 v p) ∨
    ∃ T > (0 : ℝ), ∃ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        ∀ m k : ℕ, ∃ C : ℕ, ∀ t ∈ Icc 0 (T * ((k : ℝ) + 1) / ((k : ℝ) + 2)),
          eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ (C : ℝ≥0∞)) ∧
      ∀ k : ℕ, ∃ x, ∃ t ∈ Ico 0 T, (k : ℝ) < ‖v x t‖

def H2 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →
    u₀ 0 = EuclideanSpace.single 0 1 → 1 < eLpNorm u₀ 2 volume →
    (∃ v p, NavierStokesExistenceAndSmoothnessRn 1 u₀ 0 v p) ∨
    ∃ T > (0 : ℝ), ∃ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        ∀ m k : ℕ, ∃ C : ℕ, ∀ t ∈ Icc 0 (T * ((k : ℝ) + 1) / ((k : ℝ) + 2)),
          eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ (C : ℝ≥0∞)) ∧
      ∀ k : ℕ, ∃ x, ∃ t ∈ Ico 0 T, (k : ℝ) < ‖v x t‖

theorem main : H1 → H2 → OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H1_R1.H2 := by
  intro h1 h2 u₀ hu₀ hne
  obtain ⟨a, ha⟩ := hne
  obtain ⟨Q, hQ, hQ_align⟩ := exists_householder_align (u₀ a)
  let lam : ℝ := ‖u₀ a‖
  have hlam : 0 < lam := norm_pos_iff.mpr ha
  let u₁ : ℝ³ → ℝ³ := fun x => u₀ (x + a)
  let u₂ : ℝ³ → ℝ³ := fun x => Q (u₁ (Q x))
  let u₃ : ℝ³ → ℝ³ := fun x => lam⁻¹ • u₂ (lam⁻¹ • x)
  have hu₁ : InitialVelocityConditionDecay u₁ := initialVelocityConditionDecay_comp_add hu₀ a
  have hu₂ : InitialVelocityConditionDecay u₂ := initialVelocityConditionDecay_conj_iso Q hQ hu₁
  have hu₃ : InitialVelocityConditionDecay u₃ :=
    initialVelocityConditionDecay_rescale_pos hu₂ (inv_pos.mpr hlam) (inv_pos.mpr hlam)
  have hu₃_0 : u₃ 0 = EuclideanSpace.single 0 1 := by
    change lam⁻¹ • Q (u₀ (Q (lam⁻¹ • 0) + a)) = e0
    rw [smul_zero, map_zero, zero_add, hQ_align, smul_smul, inv_mul_cancel₀ (ne_of_gt hlam), one_smul]
  have hres : (∃ v₃ p₃, NavierStokesExistenceAndSmoothnessRn 1 u₃ 0 v₃ p₃) ∨
      ∃ T₃ > (0 : ℝ), ∃ (v₃ : ℝ³ → ℝ → ℝ³) (p₃ : ℝ³ → ℝ → ℝ),
        ((∀ x, ∀ t ∈ Ico 0 T₃, derivWithin (v₃ x ·) (Ici 0) t + fderiv ℝ (v₃ · t) x (v₃ x t) =
            Δ (v₃ · t) x - gradient (p₃ · t) x) ∧
          (∀ x, ∀ t ∈ Ico 0 T₃, ∇⬝ (v₃ · t) x = 0) ∧ (∀ x, v₃ x 0 = u₃ x) ∧
          ContDiffOn ℝ ∞ (↿v₃) (univ ×ˢ Ico 0 T₃) ∧ ContDiffOn ℝ ∞ (↿p₃) (univ ×ˢ Ico 0 T₃) ∧
          ∀ m k : ℕ, ∃ C : ℕ, ∀ t ∈ Icc 0 (T₃ * ((k : ℝ) + 1) / ((k : ℝ) + 2)),
            eLpNorm (iteratedFDeriv ℝ m (v₃ · t)) 2 volume ≤ (C : ℝ≥0∞)) ∧
        ∀ k : ℕ, ∃ x, ∃ t ∈ Ico 0 T₃, (k : ℝ) < ‖v₃ x t‖ := by
    by_cases hle : eLpNorm u₃ 2 volume ≤ 1
    · exact h1 u₃ hu₃ hu₃_0 hle
    · exact h2 u₃ hu₃ hu₃_0 (lt_of_not_ge hle)
  rcases hres with ⟨v₃, p₃, hglob⟩ | ⟨T₃, hT₃, v₃, p₃, hblow⟩
  · exact Or.inl (transform_global_solution a Q hQ hlam hglob)
  · exact Or.inr (transform_blowup_solution a Q hQ hlam hT₃ hblow)

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H1_R1_H2_R1
