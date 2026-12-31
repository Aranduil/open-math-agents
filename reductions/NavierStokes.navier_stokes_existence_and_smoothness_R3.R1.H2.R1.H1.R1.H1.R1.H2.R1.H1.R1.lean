-- Reduction of NavierStokes.navier_stokes_existence_and_smoothness_R3.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1:
-- (1) Exact parabolic scaling lambda = sqrt(T) normalizing the blowup horizon to T = 1 while
--     preserving the critical L^3(R^3) norm exactly and keeping ||u_0(0)|| <= 1;
-- (2) O(3) Householder reflection aligning u_0(0) with the positive e_0 axis;
-- (3) Unconditional L^infty closure on the initial half [0, 1/2] via Sobolev embedding H^3(R^3) -> L^infty(R^3);
-- (4) Split of the remaining late-time [1/2, 1) L^3-bounded core by C <= 1/2 vs 1/2 < C <= 1.
--
-- Author: Xavier Butler (with AI research assistance).

import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

open NavierStokes Set Filter Topology MeasureTheory InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian RealInnerProductSpace ENNReal

section HouseholderSymmetry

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

private lemma exists_involutive_iso_align (w : ℝ³) :
    ∃ Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³, (∀ x, Q (Q x) = x) ∧
      Q w = ‖w‖ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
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

private lemma Q_clm_apply (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (x : ℝ³) : Q.toContinuousLinearMap x = Q x := rfl

private lemma fderiv_conj_iso (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) {u : ℝ³ → ℝ³} (hu : Differentiable ℝ u)
    (x : ℝ³) :
    fderiv ℝ (fun y => Q (u (Q y))) x =
      Q.toContinuousLinearMap.comp ((fderiv ℝ u (Q x)).comp Q.toContinuousLinearMap) := by
  have h1 : HasFDerivAt (fun y => Q y) Q.toContinuousLinearMap x := Q.toContinuousLinearMap.hasFDerivAt
  have h2 : HasFDerivAt u (fderiv ℝ u (Q x)) (Q x) := (hu (Q x)).hasFDerivAt
  have h3 : HasFDerivAt (fun y => Q y) Q.toContinuousLinearMap (u (Q x)) := Q.toContinuousLinearMap.hasFDerivAt
  exact (h3.comp x (h2.comp x h1)).fderiv

private lemma divergence_conj_iso (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (hQ : ∀ x, Q (Q x) = x)
    {u : ℝ³ → ℝ³} (hu : Differentiable ℝ u) (x : ℝ³) :
    ∇⬝ (fun y => Q (u (Q y))) x = ∇⬝ u (Q x) := by
  unfold divergence
  rw [fderiv_conj_iso Q hu x]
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

private lemma gradient_rescale {f : ℝ³ → ℝ} (hf : ContDiff ℝ ∞ f) (α c : ℝ) (x : ℝ³) :
    gradient (fun y : ℝ³ => c * f (α • y)) x = (c * α) • gradient f (α • x) := by
  have hcd_comp : ContDiff ℝ ∞ (fun y : ℝ³ => f (α • y)) :=
    hf.comp (contDiff_id.const_smul α)
  have hd_comp : DifferentiableAt ℝ (fun y : ℝ³ => f (α • y)) x :=
    hcd_comp.differentiable (by simp) x
  simp only [gradient, ← smul_eq_mul]
  rw [fderiv_fun_const_smul hd_comp c, fderiv_comp_smul α, smul_smul, map_smul]
  simp only [smul_eq_mul]

private lemma laplacian_conj_iso (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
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

private lemma norm_iteratedFDeriv_conj_iso (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    {u : ℝ³ → ℝ³} (hu : ContDiff ℝ ∞ u) (m : ℕ) (x : ℝ³) :
    ‖iteratedFDeriv ℝ m (fun y => Q (u (Q y))) x‖ = ‖iteratedFDeriv ℝ m u (Q x)‖ := by
  have _ := hu
  have hcomp1 : (fun y => Q (u (Q y))) = Q ∘ (fun y => u (Q y)) := rfl
  have hcomp2 : (fun y => u (Q y)) = u ∘ Q := rfl
  rw [hcomp1, Q.norm_iteratedFDeriv_comp_left (f := fun y => u (Q y)) x (i := m),
    hcomp2, Q.norm_iteratedFDeriv_comp_right (f := u) x (i := m)]

private lemma contDiff_iteratedFDeriv_infty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ³ → E} (hf : ContDiff ℝ ∞ f) (k : ℕ) : ContDiff ℝ ∞ (iteratedFDeriv ℝ k f) :=
  hf.iteratedFDeriv_right (i := k) (m := ∞) (by
    change ((⊤ : ℕ∞) : WithTop ℕ∞) + ((k : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    rw [← WithTop.coe_add, WithTop.coe_le_coe]
    exact le_top)

private lemma norm_iteratedFDeriv_symm0 (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    {lam : ℝ} (hlam : 0 < lam) {u : ℝ³ → ℝ³} (hu : ContDiff ℝ ∞ u) (m : ℕ) (x : ℝ³) :
    ‖iteratedFDeriv ℝ m (fun z => lam • Q (u (lam • Q z))) x‖ =
      lam ^ (m + 1) * ‖iteratedFDeriv ℝ m u (lam • Q x)‖ := by
  let h : ℝ³ → ℝ³ := fun w => u (lam • w)
  have hh : ContDiff ℝ ∞ h := hu.comp (contDiff_id.const_smul lam)
  let g : ℝ³ → ℝ³ := fun w => lam • h w
  have hg : ContDiff ℝ ∞ g := hh.const_smul lam
  have hfun : (fun z => lam • Q (u (lam • Q z))) = fun z => Q (g (Q z)) := by
    funext z; simp only [g, h, map_smul]
  rw [hfun, norm_iteratedFDeriv_conj_iso Q hg m x]
  change ‖iteratedFDeriv ℝ m (fun w => lam • h w) (Q x)‖ = _
  rw [iteratedFDeriv_const_smul_apply' (hh.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
  have hcomp := congrFun (iteratedFDeriv_comp_const_smul (i := m) (f := u) lam
    (hu.of_le (WithTop.coe_le_coe.mpr le_top))) (Q x)
  change ‖lam • iteratedFDeriv ℝ m (fun w => u (lam • w)) (Q x)‖ = _
  rw [hcomp, norm_smul, norm_smul, Real.norm_of_nonneg (le_of_lt hlam),
    Real.norm_of_nonneg (pow_nonneg (le_of_lt hlam) m), pow_succ]
  ring

private lemma fderiv_symm0 (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (hQ : ∀ x, Q (Q x) = x) (lam : ℝ)
    {u : ℝ³ → ℝ³} (hu : ContDiff ℝ ∞ u) (x w : ℝ³) :
    fderiv ℝ (fun z => lam • Q (u (lam • Q z))) x (lam • Q w) =
      lam ^ 3 • Q (fderiv ℝ u (lam • Q x) w) := by
  let g : ℝ³ → ℝ³ := fun y => lam • u (lam • y)
  have hg : ContDiff ℝ ∞ g := (hu.comp (contDiff_id.const_smul lam)).const_smul lam
  have hfun : (fun z => lam • Q (u (lam • Q z))) = fun z => Q (g (Q z)) := by
    funext z; simp only [g, map_smul]
  rw [hfun, fderiv_conj_iso Q (hg.differentiable (by simp)) x]
  simp only [ContinuousLinearMap.comp_apply, Q_clm_apply, map_smul, hQ]
  have hfd_g : fderiv ℝ g (Q x) = (lam ^ 2) • fderiv ℝ u (lam • Q x) := by
    have hcomp_diff : DifferentiableAt ℝ (fun y => u (lam • y)) (Q x) :=
      (hu.comp (contDiff_id.const_smul lam)).differentiable (by simp) _
    change fderiv ℝ (fun y => lam • u (lam • y)) (Q x) = _
    rw [fderiv_fun_const_smul hcomp_diff lam, fderiv_comp_smul lam, smul_smul, sq]
  rw [hfd_g, smul_apply, map_smul, smul_smul]
  congr 1
  ring

private lemma laplacian_symm0 (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (lam : ℝ)
    {u : ℝ³ → ℝ³} (hu : ContDiff ℝ ∞ u) (x : ℝ³) :
    Δ (fun z => lam • Q (u (lam • Q z))) x = lam ^ 3 • Q (Δ u (lam • Q x)) := by
  let g : ℝ³ → ℝ³ := fun y => lam • u (lam • y)
  have hg : ContDiff ℝ ∞ g := (hu.comp (contDiff_id.const_smul lam)).const_smul lam
  have hfun : (fun z => lam • Q (u (lam • Q z))) = fun z => Q (g (Q z)) := by
    funext z; simp only [g, map_smul]
  rw [hfun, laplacian_conj_iso Q hg x, laplacian_rescale hu lam lam (Q x), map_smul]
  simp only [show lam * lam ^ 2 = lam ^ 3 by ring]

private lemma gradient_symm0 (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (hQ : ∀ x, Q (Q x) = x) (lam : ℝ)
    {p : ℝ³ → ℝ} (hp : ContDiff ℝ ∞ p) (x : ℝ³) :
    gradient (fun z => lam ^ 2 * p (lam • Q z)) x = lam ^ 3 • Q (gradient p (lam • Q x)) := by
  let g : ℝ³ → ℝ := fun y => lam ^ 2 * p (lam • y)
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul (hp.comp (contDiff_id.const_smul lam))
  have hfun : (fun z => lam ^ 2 * p (lam • Q z)) = fun z => g (Q z) := rfl
  rw [hfun, gradient_comp_iso Q hQ (hg.differentiable (by simp)) x,
    gradient_rescale hp lam (lam ^ 2) (Q x), map_smul]
  simp only [show lam ^ 2 * lam = lam ^ 3 by ring]

private lemma divergence_symm0 (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (hQ : ∀ x, Q (Q x) = x) (lam : ℝ)
    {u : ℝ³ → ℝ³} (hu : ContDiff ℝ ∞ u) (x : ℝ³) :
    ∇⬝ (fun z => lam • Q (u (lam • Q z))) x = lam ^ 2 * ∇⬝ u (lam • Q x) := by
  let g : ℝ³ → ℝ³ := fun y => lam • u (lam • y)
  have hg : ContDiff ℝ ∞ g := (hu.comp (contDiff_id.const_smul lam)).const_smul lam
  have hfun : (fun z => lam • Q (u (lam • Q z))) = fun z => Q (g (Q z)) := by
    funext z; simp only [g, map_smul]
  rw [hfun, divergence_conj_iso Q hQ (hg.differentiable (by simp)) x]
  have hcomp_diff : DifferentiableAt ℝ (fun y => u (lam • y)) (Q x) :=
    (hu.comp (contDiff_id.const_smul lam)).differentiable (by simp) _
  change ∇⬝ (fun y => lam • u (lam • y)) (Q x) = _
  rw [divergence_smul lam hcomp_diff, divergence, fderiv_comp_smul lam]
  have htr : ((lam • fderiv ℝ u (lam • Q x)).trace ℝ ℝ³) =
      lam * (fderiv ℝ u (lam • Q x)).trace ℝ ℝ³ := by
    change (LinearMap.trace ℝ ℝ³) (lam • (fderiv ℝ u (lam • Q x)).toLinearMap) = _
    rw [map_smul, smul_eq_mul]
  rw [htr]
  unfold divergence
  ring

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

private lemma initialVelocityConditionDecay_symm0 (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (hQ : ∀ x, Q (Q x) = x)
    {lam : ℝ} (hlam : 0 < lam) {u₀ : ℝ³ → ℝ³} (hu₀ : InitialVelocityConditionDecay u₀) :
    InitialVelocityConditionDecay (fun x => lam • Q (u₀ (lam • Q x))) := by
  have h1 := initialVelocityConditionDecay_rescale_pos hu₀ hlam hlam
  have h2 := initialVelocityConditionDecay_conj_iso Q hQ h1
  have hfun : (fun x => lam • Q (u₀ (lam • Q x))) = fun x => Q (lam • u₀ (lam • Q x)) := by
    funext x; rw [map_smul]
  rwa [hfun]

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

private lemma eLpNorm_comp_smul_R3 {E : Type*} [NormedAddCommGroup E]
    {α : ℝ} (hα : 0 < α) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤) (f : ℝ³ → E) :
    eLpNorm (fun x : ℝ³ => f (α • x)) p volume =
      ENNReal.ofReal ((α⁻¹ ^ 3) ^ (1 / p.toReal)) * eLpNorm f p volume := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt]
  rw [lintegral_comp_smul_R3 hα (fun x => ‖f x‖ₑ ^ p.toReal),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  rw [← ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (inv_nonneg.mpr (le_of_lt hα)) 3) (by positivity)]

private lemma eLpNorm_comp_iso {E : Type*} [NormedAddCommGroup E]
    (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (f : ℝ³ → E) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤) :
    eLpNorm (fun x : ℝ³ => f (Q x)) p volume = eLpNorm f p volume := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt]
  congr 1
  exact Q.measurePreserving.lintegral_comp_emb
    Q.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun x : ℝ³ => ‖f x‖ₑ ^ p.toReal)

private lemma eLpNorm_fun_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (f : ℝ³ → E) (p : ℝ≥0∞) :
    eLpNorm (fun x : ℝ³ => c • f x) p volume = ‖c‖ₑ * eLpNorm f p volume :=
  eLpNorm_const_smul c f p volume

private lemma eLpNorm_iteratedFDeriv_symm0 (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    {lam : ℝ} (hlam : 0 < lam) {u : ℝ³ → ℝ³} (hu : ContDiff ℝ ∞ u) (m : ℕ) :
    eLpNorm (iteratedFDeriv ℝ m (fun z => lam • Q (u (lam • Q z)))) 2 volume =
      ENNReal.ofReal (lam ^ (m + 1) * (lam⁻¹ ^ 3) ^ ((1 : ℝ) / 2)) *
        eLpNorm (iteratedFDeriv ℝ m u) 2 volume := by
  have hp0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hpt : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h1 : eLpNorm (iteratedFDeriv ℝ m (fun z => lam • Q (u (lam • Q z)))) 2 volume =
      eLpNorm (fun x => lam ^ (m + 1) • ‖iteratedFDeriv ℝ m u (lam • Q x)‖) 2 volume := by
    rw [← eLpNorm_norm (f := iteratedFDeriv ℝ m (fun z => lam • Q (u (lam • Q z))))]
    congr 1; funext x
    simpa [smul_eq_mul] using norm_iteratedFDeriv_symm0 Q hlam hu m x
  have h2 : eLpNorm (fun x => lam ^ (m + 1) • ‖iteratedFDeriv ℝ m u (lam • Q x)‖) 2 volume =
      ENNReal.ofReal (lam ^ (m + 1)) * eLpNorm (fun x => ‖iteratedFDeriv ℝ m u (lam • Q x)‖) 2 volume := by
    rw [eLpNorm_fun_const_smul, ← ofReal_norm, Real.norm_of_nonneg (pow_nonneg (le_of_lt hlam) _)]
  have h3 : eLpNorm (fun x => ‖iteratedFDeriv ℝ m u (lam • Q x)‖) 2 volume =
      eLpNorm (fun w => ‖iteratedFDeriv ℝ m u (lam • w)‖) 2 volume :=
    eLpNorm_comp_iso Q (fun w => ‖iteratedFDeriv ℝ m u (lam • w)‖) hp0 hpt
  have h4 : eLpNorm (fun w => ‖iteratedFDeriv ℝ m u (lam • w)‖) 2 volume =
      ENNReal.ofReal ((lam⁻¹ ^ 3) ^ ((1 : ℝ) / 2)) * eLpNorm (iteratedFDeriv ℝ m u) 2 volume := by
    have hs := eLpNorm_comp_smul_R3 hlam (p := 2) hp0 hpt (fun w => ‖iteratedFDeriv ℝ m u w‖)
    have h2r : ((2 : ℝ≥0∞).toReal) = (2 : ℝ) := by norm_num
    rw [h2r] at hs
    rw [hs, eLpNorm_norm]
  rw [h1, h2, h3, h4, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hlam) _)]

private lemma eLpNorm_three_symm0 (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    {lam : ℝ} (hlam : 0 < lam) (u : ℝ³ → ℝ³) :
    eLpNorm (fun z => lam • Q (u (lam • Q z))) 3 volume = eLpNorm u 3 volume := by
  have hp0 : (3 : ℝ≥0∞) ≠ 0 := by norm_num
  have hpt : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h1 : eLpNorm (fun z => lam • Q (u (lam • Q z))) 3 volume =
      eLpNorm (fun w => lam • Q (u (lam • w))) 3 volume :=
    eLpNorm_comp_iso Q (fun w => lam • Q (u (lam • w))) hp0 hpt
  have h2 : eLpNorm (fun w => lam • Q (u (lam • w))) 3 volume =
      ENNReal.ofReal lam * eLpNorm (fun w => u (lam • w)) 3 volume := by
    rw [eLpNorm_fun_const_smul, ← ofReal_norm, Real.norm_of_nonneg (le_of_lt hlam)]
    congr 1
    rw [← eLpNorm_norm (f := fun w => Q (u (lam • w))), ← eLpNorm_norm (f := fun w => u (lam • w))]
    congr 1; funext w; exact Q.norm_map _
  have h3 : eLpNorm (fun w => u (lam • w)) 3 volume =
      ENNReal.ofReal ((lam⁻¹ ^ 3) ^ ((1 : ℝ) / 3)) * eLpNorm u 3 volume := by
    have hs := eLpNorm_comp_smul_R3 hlam (p := 3) hp0 hpt u
    have h3r : ((3 : ℝ≥0∞).toReal) = (3 : ℝ) := by norm_num
    rwa [h3r] at hs
  have hinv_pos : 0 ≤ lam⁻¹ := inv_nonneg.mpr (le_of_lt hlam)
  have hcancel : lam * (lam⁻¹ ^ 3) ^ ((1 : ℝ) / 3) = 1 := by
    rw [← Real.rpow_natCast lam⁻¹ 3, ← Real.rpow_mul hinv_pos]
    norm_num
    exact mul_inv_cancel₀ (ne_of_gt hlam)
  rw [h1, h2, h3, ← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt hlam), hcancel, ENNReal.ofReal_one,
    one_mul]

private lemma hasDerivWithinAt_const_mul_id (β : ℝ) (s : Set ℝ) (t : ℝ) :
    HasDerivWithinAt (fun τ : ℝ => β * τ) β s t := by
  have h := ((ContinuousLinearMap.toSpanSingleton ℝ β).hasFDerivAt (x := t)).hasFDerivWithinAt (s := s)
  have hfun : (⇑(ContinuousLinearMap.toSpanSingleton ℝ β)) = fun τ : ℝ => β * τ :=
    funext fun τ => by simp [smul_eq_mul, mul_comm]
  rw [hfun] at h
  exact h

private lemma derivWithin_time_rescale_Ico (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    {lam T : ℝ} (hlam : 0 < lam) (hT : lam ^ 2 = T)
    {f : ℝ → ℝ³} (hf : ContDiffOn ℝ ∞ f (Ico 0 T)) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    derivWithin (fun τ : ℝ => lam • Q (f (lam ^ 2 * τ))) (Ici 0) t =
      lam ^ 3 • Q (derivWithin f (Ici 0) (lam ^ 2 * t)) := by
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
  have ht_ge : 0 ≤ t := ht.1
  have ht' : lam ^ 2 * t ∈ Ico 0 T := by
    refine ⟨mul_nonneg (le_of_lt hlam2) ht.1, ?_⟩
    rw [← hT]
    exact (mul_lt_mul_iff_right₀ hlam2).mpr ht.2 |>.trans_eq (mul_one _)
  have hmem_nhds : Ico 0 T ∈ 𝓝[Ici (0 : ℝ)] (lam ^ 2 * t) := by
    have hIio : Iio T ∈ 𝓝 (lam ^ 2 * t) := isOpen_Iio.mem_nhds ht'.2
    have h1 : Iio T ∈ 𝓝[Ici (0 : ℝ)] (lam ^ 2 * t) := nhdsWithin_le_nhds hIio
    have h2 : Ici (0 : ℝ) ∈ 𝓝[Ici (0 : ℝ)] (lam ^ 2 * t) := self_mem_nhdsWithin
    have heq : Ici (0 : ℝ) ∩ Iio T = Ico 0 T := rfl
    rw [← heq]
    exact inter_mem h2 h1
  have hf_diff_Ico : DifferentiableWithinAt ℝ f (Ico 0 T) (lam ^ 2 * t) :=
    (hf (lam ^ 2 * t) ht').differentiableWithinAt (by simp)
  have hf_diff : DifferentiableWithinAt ℝ f (Ici 0) (lam ^ 2 * t) :=
    hf_diff_Ico.mono_of_mem_nhdsWithin hmem_nhds
  have hd_f : HasDerivWithinAt f (derivWithin f (Ici 0) (lam ^ 2 * t)) (Ici 0) (lam ^ 2 * t) :=
    hf_diff.hasDerivWithinAt
  have hd_mul : HasDerivWithinAt (fun τ : ℝ => lam ^ 2 * τ) (lam ^ 2) (Ici 0) t :=
    hasDerivWithinAt_const_mul_id (lam ^ 2) (Ici 0) t
  have hmaps : MapsTo (fun τ : ℝ => lam ^ 2 * τ) (Ici 0) (Ici 0) :=
    fun τ hτ => mul_nonneg (le_of_lt hlam2) hτ
  let L : ℝ³ →L[ℝ] ℝ³ := lam • Q.toContinuousLinearMap
  have hcomp : HasDerivWithinAt (fun τ : ℝ => L (f (lam ^ 2 * τ)))
      (L (lam ^ 2 • derivWithin f (Ici 0) (lam ^ 2 * t))) (Ici 0) t :=
    L.hasFDerivAt.comp_hasDerivWithinAt t (hd_f.scomp t hd_mul hmaps)
  have huniq : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) t := uniqueDiffOn_Ici 0 t ht_ge
  have hres := hcomp.derivWithin huniq
  simpa only [L, smul_apply, Q_clm_apply, map_smul, smul_smul,
    show lam ^ 2 * lam = lam ^ 3 by ring] using hres

end HouseholderSymmetry

section SobolevH3

private def toR3 (a b c : ℝ) : ℝ³ := WithLp.toLp 2 ![a, b, c]

private def toR3Prod (q : ℝ × ℝ × ℝ) : ℝ³ := toR3 q.1 q.2.1 q.2.2

private def fromR3Prod (x : ℝ³) : ℝ × ℝ × ℝ := (x 0, x 1, x 2)

private lemma toR3Prod_fromR3Prod (x : ℝ³) : toR3Prod (fromR3Prod x) = x := by
  ext i
  fin_cases i <;> rfl

private lemma fromR3Prod_toR3Prod (q : ℝ × ℝ × ℝ) : fromR3Prod (toR3Prod q) = q := by
  rcases q with ⟨a, b, c⟩
  rfl

private lemma continuous_toR3Prod : Continuous toR3Prod := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact continuous_snd.comp continuous_snd

private lemma continuous_toR3 {X : Type*} [TopologicalSpace X] {f g h : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun x : X => toR3 (f x) (g x) (h x)) :=
  continuous_toR3Prod.comp (hf.prodMk (hg.prodMk hh))

private def equivR3 : (ℝ × ℝ × ℝ) ≃ᵐ ℝ³ :=
  { toFun := toR3Prod
    invFun := fromR3Prod
    left_inv := fromR3Prod_toR3Prod
    right_inv := toR3Prod_fromR3Prod
    measurable_toFun := continuous_toR3Prod.measurable
    measurable_invFun := by
      have h0 : Continuous fun x : ℝ³ => x 0 := (EuclideanSpace.proj (0 : Fin 3)).continuous
      have h1 : Continuous fun x : ℝ³ => x 1 := (EuclideanSpace.proj (1 : Fin 3)).continuous
      have h2 : Continuous fun x : ℝ³ => x 2 := (EuclideanSpace.proj (2 : Fin 3)).continuous
      exact (h0.prodMk (h1.prodMk h2)).measurable }

private lemma measurePreserving_equivR3 :
    MeasurePreserving equivR3 (volume.prod (volume.prod volume)) volume := by
  let e1 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
  let e2 : (Fin 2 → ℝ) ≃ᵐ ℝ × (Fin 1 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
  let e3 : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  have mp1 : MeasurePreserving e1 volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have mp2 : MeasurePreserving e2 volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
  have mp3 : MeasurePreserving e3 volume volume :=
    volume_preserving_funUnique (Fin 1) ℝ
  have mp23 : MeasurePreserving (e2.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e3))
      volume (volume.prod volume) :=
    (MeasurePreserving.id volume |>.prod mp3).comp mp2
  have mp123 : MeasurePreserving
      (e1.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (e2.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e3))))
      volume (volume.prod (volume.prod volume)) :=
    (MeasurePreserving.id volume |>.prod mp23).comp mp1
  have mp_all := (PiLp.volume_preserving_toLp (Fin 3)).comp mp123.symm
  have heq : (equivR3 : ℝ × ℝ × ℝ → ℝ³) =
      (@WithLp.toLp 2 (Fin 3 → ℝ)) ∘
        (e1.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
          (e2.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e3)))).symm := by
    funext ⟨a, b, c⟩
    ext i
    fin_cases i <;> rfl
  rwa [← heq] at mp_all

private lemma integral_eq_triple {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ³ → E) (hf : Integrable f volume) :
    (∫ x : ℝ³, f x) = ∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ, f (toR3 a b c) := by
  have h1 : (∫ x : ℝ³, f x) = ∫ q : ℝ × ℝ × ℝ, f (toR3Prod q) ∂(volume.prod (volume.prod volume)) :=
    (measurePreserving_equivR3.integral_comp equivR3.measurableEmbedding f).symm
  have hf' : Integrable (fun q : ℝ × ℝ × ℝ => f (toR3Prod q)) (volume.prod (volume.prod volume)) :=
    (measurePreserving_equivR3.integrable_comp_emb equivR3.measurableEmbedding).mpr hf
  rw [h1, integral_prod _ hf']
  apply integral_congr_ae
  filter_upwards [hf'.prod_right_ae] with a ha
  exact integral_prod _ ha

private def cube3 (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ) : Set ℝ³ :=
  {x : ℝ³ | x 0 ∈ Icc a₀ b₀ ∧ x 1 ∈ Icc a₁ b₁ ∧ x 2 ∈ Icc a₂ b₂}

private lemma measurableSet_cube3 (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ) :
    MeasurableSet (cube3 a₀ b₀ a₁ b₁ a₂ b₂) := by
  have h0 : MeasurableSet {x : ℝ³ | x 0 ∈ Icc a₀ b₀} :=
    measurableSet_Icc.preimage (EuclideanSpace.proj (0 : Fin 3)).continuous.measurable
  have h1 : MeasurableSet {x : ℝ³ | x 1 ∈ Icc a₁ b₁} :=
    measurableSet_Icc.preimage (EuclideanSpace.proj (1 : Fin 3)).continuous.measurable
  have h2 : MeasurableSet {x : ℝ³ | x 2 ∈ Icc a₂ b₂} :=
    measurableSet_Icc.preimage (EuclideanSpace.proj (2 : Fin 3)).continuous.measurable
  exact h0.inter (h1.inter h2)

private lemma isCompact_cube3 (a₀ b₀ a₁ b₁ a₂ b₂ : ℝ) :
    IsCompact (cube3 a₀ b₀ a₁ b₁ a₂ b₂) := by
  have himg : cube3 a₀ b₀ a₁ b₁ a₂ b₂ = toR3Prod '' (Icc a₀ b₀ ×ˢ (Icc a₁ b₁ ×ˢ Icc a₂ b₂)) := by
    ext x
    constructor
    · intro hx
      exact ⟨fromR3Prod x, ⟨hx.1, hx.2.1, hx.2.2⟩, toR3Prod_fromR3Prod x⟩
    · rintro ⟨⟨u, v, w⟩, ⟨hu, hv, hw⟩, rfl⟩
      exact ⟨hu, hv, hw⟩
  rw [himg]
  exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image continuous_toR3Prod

private lemma integral_cube3_eq_triple {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a₀ b₀ a₁ b₁ a₂ b₂ : ℝ} (h0 : a₀ ≤ b₀) (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂)
    (f : ℝ³ → E) (hf : ContinuousOn f (cube3 a₀ b₀ a₁ b₁ a₂ b₂)) :
    (∫ x in cube3 a₀ b₀ a₁ b₁ a₂ b₂, f x) =
      ∫ a in a₀..b₀, ∫ b in a₁..b₁, ∫ c in a₂..b₂, f (toR3 a b c) := by
  have hint : Integrable ((cube3 a₀ b₀ a₁ b₁ a₂ b₂).indicator f) volume :=
    (integrable_indicator_iff (measurableSet_cube3 a₀ b₀ a₁ b₁ a₂ b₂)).mpr
      (hf.integrableOn_compact (isCompact_cube3 a₀ b₀ a₁ b₁ a₂ b₂))
  rw [← integral_indicator (measurableSet_cube3 a₀ b₀ a₁ b₁ a₂ b₂),
    integral_eq_triple _ hint]
  have hrew : ∀ a b c : ℝ,
      (cube3 a₀ b₀ a₁ b₁ a₂ b₂).indicator f (toR3 a b c) =
        (Icc a₀ b₀).indicator (fun a' => (Icc a₁ b₁).indicator (fun b' =>
          (Icc a₂ b₂).indicator (fun c' => f (toR3 a' b' c')) c) b) a := by
    intro a b c
    by_cases ha : a ∈ Icc a₀ b₀
    · by_cases hb : b ∈ Icc a₁ b₁
      · by_cases hc : c ∈ Icc a₂ b₂
        · have hmem : toR3 a b c ∈ cube3 a₀ b₀ a₁ b₁ a₂ b₂ := ⟨ha, hb, hc⟩
          simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem ha,
            Set.indicator_of_mem hb, Set.indicator_of_mem hc]
        · have hmem : toR3 a b c ∉ cube3 a₀ b₀ a₁ b₁ a₂ b₂ := fun h => hc h.2.2
          simp only [Set.indicator_of_notMem hmem, Set.indicator_of_mem ha,
            Set.indicator_of_mem hb, Set.indicator_of_notMem hc]
      · have hmem : toR3 a b c ∉ cube3 a₀ b₀ a₁ b₁ a₂ b₂ := fun h => hb h.2.1
        simp only [Set.indicator_of_notMem hmem, Set.indicator_of_mem ha, Set.indicator_of_notMem hb]
    · have hmem : toR3 a b c ∉ cube3 a₀ b₀ a₁ b₁ a₂ b₂ := fun h => ha h.1
      simp only [Set.indicator_of_notMem hmem, Set.indicator_of_notMem ha]
  simp_rw [hrew]
  have h1' : (fun a : ℝ => ∫ b : ℝ, ∫ c : ℝ,
      (Icc a₀ b₀).indicator (fun a' => (Icc a₁ b₁).indicator (fun b' =>
        (Icc a₂ b₂).indicator (fun c' => f (toR3 a' b' c')) c) b) a) =
      (Icc a₀ b₀).indicator (fun a => ∫ b in a₁..b₁, ∫ c in a₂..b₂, f (toR3 a b c)) := by
    funext a
    by_cases ha : a ∈ Icc a₀ b₀
    · simp only [Set.indicator_of_mem ha]
      have h2' : (fun b : ℝ => ∫ c : ℝ,
          (Icc a₁ b₁).indicator (fun b' =>
            (Icc a₂ b₂).indicator (fun c' => f (toR3 a b' c')) c) b) =
          (Icc a₁ b₁).indicator (fun b => ∫ c in a₂..b₂, f (toR3 a b c)) := by
        funext b
        by_cases hb : b ∈ Icc a₁ b₁
        · simp only [Set.indicator_of_mem hb, integral_indicator measurableSet_Icc,
            integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h2]
        · simp [Set.indicator_of_notMem hb]
      rw [h2', integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le h1]
    · simp [Set.indicator_of_notMem ha]
  rw [h1', integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h0]

private noncomputable def stdBasisR3 : OrthonormalBasis (Fin 3) ℝ ℝ³ :=
  EuclideanSpace.basisFun (Fin 3) ℝ

private noncomputable def eVec (i : Fin 3) : ℝ³ := stdBasisR3 i

private lemma eVec_eq_single (i : Fin 3) : eVec i = EuclideanSpace.single i 1 := by
  simp [eVec, stdBasisR3]

private lemma norm_eVec (i : Fin 3) : ‖eVec i‖ = 1 :=
  stdBasisR3.orthonormal.1 i

private noncomputable def partialDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 3) (f : ℝ³ → E) (x : ℝ³) : E :=
  fderiv ℝ f x (eVec i)

private lemma norm_partialDeriv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin 3) (f : ℝ³ → E) (x : ℝ³) :
    ‖partialDeriv i f x‖ ≤ ‖fderiv ℝ f x‖ := by
  have h := (fderiv ℝ f x).le_opNorm (eVec i)
  rwa [norm_eVec, mul_one] at h

private lemma norm_fderiv_eq_iteratedFDeriv_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ³ → E) (x : ℝ³) :
    ‖fderiv ℝ f x‖ = ‖iteratedFDeriv ℝ 1 f x‖ :=
  (norm_iteratedFDeriv_one (f := f) (x := x)).symm

private lemma contDiff_fderiv_infty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ³ → E} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fderiv ℝ f) :=
  hf.fderiv_right (m := ∞) (by simp)

private lemma norm_partialDeriv2_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i j : Fin 3) {f : ℝ³ → E} (hf : ContDiff ℝ ∞ f) (x : ℝ³) :
    ‖partialDeriv i (partialDeriv j f) x‖ ≤ ‖iteratedFDeriv ℝ 2 f x‖ := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (contDiff_fderiv_infty hf).differentiable (by simp) x
  have hclm : partialDeriv i (partialDeriv j f) x =
      iteratedFDeriv ℝ 2 f x ![eVec i, eVec j] := by
    rw [iteratedFDeriv_two_apply]
    unfold partialDeriv
    have h1 := fderiv_clm_apply hdiff (differentiableAt_const (eVec j))
    rw [h1]
    simp
  rw [hclm]
  have h := (iteratedFDeriv ℝ 2 f x).le_opNorm ![eVec i, eVec j]
  have hprod : (∏ k : Fin 2, ‖(![eVec i, eVec j] : Fin 2 → ℝ³) k‖) = 1 := by
    rw [Fin.prod_univ_two]
    simp [norm_eVec]
  rwa [hprod, mul_one] at h

private lemma norm_partialDeriv3_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i j k : Fin 3) {f : ℝ³ → E} (hf : ContDiff ℝ ∞ f) (x : ℝ³) :
    ‖partialDeriv i (partialDeriv j (partialDeriv k f)) x‖ ≤ ‖iteratedFDeriv ℝ 3 f x‖ := by
  have heq_jk : partialDeriv j (partialDeriv k f) =
      fun y : ℝ³ => iteratedFDeriv ℝ 2 f y ![eVec j, eVec k] := by
    funext y
    rw [iteratedFDeriv_two_apply]
    unfold partialDeriv
    have hdiff : DifferentiableAt ℝ (fderiv ℝ f) y :=
      (contDiff_fderiv_infty hf).differentiable (by simp) y
    have hclm := fderiv_clm_apply hdiff (differentiableAt_const (eVec k))
    rw [hclm]
    simp
  have h3_eq : partialDeriv i (partialDeriv j (partialDeriv k f)) x =
      iteratedFDeriv ℝ 3 f x ![eVec i, eVec j, eVec k] := by
    rw [heq_jk]
    unfold partialDeriv
    have hcd2 : ContDiff ℝ ∞ (iteratedFDeriv ℝ 2 f) := contDiff_iteratedFDeriv_infty hf 2
    have hdiff2 : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 f) x := hcd2.differentiable (by simp) x
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℝ³) E ![eVec j, eVec k]
    have hcomp : fderiv ℝ (fun y : ℝ³ => ev (iteratedFDeriv ℝ 2 f y)) x (eVec i) =
        ev (fderiv ℝ (iteratedFDeriv ℝ 2 f) x (eVec i)) := by
      have hfd := ev.hasFDerivAt.comp x hdiff2.hasFDerivAt
      change fderiv ℝ (⇑ev ∘ iteratedFDeriv ℝ 2 f) x (eVec i) = _
      rw [hfd.fderiv]
      rfl
    change fderiv ℝ (fun y : ℝ³ => ev (iteratedFDeriv ℝ 2 f y)) x (eVec i) = _
    rw [hcomp, iteratedFDeriv_succ_apply_left]
    rfl
  rw [h3_eq]
  have h := (iteratedFDeriv ℝ 3 f x).le_opNorm ![eVec i, eVec j, eVec k]
  have hprod : (∏ m : Fin 3, ‖(![eVec i, eVec j, eVec k] : Fin 3 → ℝ³) m‖) = 1 := by
    rw [Fin.prod_univ_three]
    simp [norm_eVec]
  rwa [hprod, mul_one] at h

private lemma hasDerivAt_toR3_0 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ³ → E} (hf : Differentiable ℝ f) (a b c : ℝ) :
    HasDerivAt (fun t : ℝ => f (toR3 t b c)) (partialDeriv 0 f (toR3 a b c)) a := by
  have hline : HasDerivAt (fun t : ℝ => toR3 t b c) (eVec 0) a := by
    have heq : (fun t : ℝ => toR3 t b c) = fun t : ℝ => toR3 0 b c + t • eVec 0 := by
      funext t; ext i; fin_cases i <;> simp [toR3, eVec_eq_single]
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => t • eVec 0) (eVec 0) a :=
      (ContinuousLinearMap.toSpanSingleton ℝ (eVec 0)).hasFDerivAt (x := a)
    exact h1.const_add (toR3 0 b c)
  exact (hf (toR3 a b c)).hasFDerivAt.comp_hasDerivAt a hline

private lemma hasDerivAt_toR3_1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ³ → E} (hf : Differentiable ℝ f) (a b c : ℝ) :
    HasDerivAt (fun t : ℝ => f (toR3 a t c)) (partialDeriv 1 f (toR3 a b c)) b := by
  have hline : HasDerivAt (fun t : ℝ => toR3 a t c) (eVec 1) b := by
    have heq : (fun t : ℝ => toR3 a t c) = fun t : ℝ => toR3 a 0 c + t • eVec 1 := by
      funext t; ext i; fin_cases i <;> simp [toR3, eVec_eq_single]
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => t • eVec 1) (eVec 1) b :=
      (ContinuousLinearMap.toSpanSingleton ℝ (eVec 1)).hasFDerivAt (x := b)
    exact h1.const_add (toR3 a 0 c)
  exact (hf (toR3 a b c)).hasFDerivAt.comp_hasDerivAt b hline

private lemma hasDerivAt_toR3_2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ³ → E} (hf : Differentiable ℝ f) (a b c : ℝ) :
    HasDerivAt (fun t : ℝ => f (toR3 a b t)) (partialDeriv 2 f (toR3 a b c)) c := by
  have hline : HasDerivAt (fun t : ℝ => toR3 a b t) (eVec 2) c := by
    have heq : (fun t : ℝ => toR3 a b t) = fun t : ℝ => toR3 a b 0 + t • eVec 2 := by
      funext t; ext i; fin_cases i <;> simp [toR3, eVec_eq_single]
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ => t • eVec 2) (eVec 2) c :=
      (ContinuousLinearMap.toSpanSingleton ℝ (eVec 2)).hasFDerivAt (x := c)
    exact h1.const_add (toR3 a b 0)
  exact (hf (toR3 a b c)).hasFDerivAt.comp_hasDerivAt c hline

private lemma continuous_parametric_int {X : Type*} [TopologicalSpace X]
    {f : X → ℝ → ℝ} (hf : Continuous (fun p : X × ℝ => f p.1 p.2)) (a b : ℝ) :
    Continuous (fun x : X => ∫ t in a..b, f x t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := f) hf a b

private lemma integral_fun_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, (f x + g x) ∂μ) = (∫ x, f x ∂μ) + ∫ x, g x ∂μ :=
  integral_add hf hg

private lemma integral_fun_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, (f x - g x) ∂μ) = (∫ x, f x ∂μ) - ∫ x, g x ∂μ :=
  integral_sub hf hg

private lemma integral_sq_eq_eLpNorm_sq {E : Type*} [NormedAddCommGroup E]
    {f : ℝ³ → E} (hf : Continuous f) {C : ℝ} (hC : 0 ≤ C)
    (hbound : eLpNorm f 2 volume ≤ ENNReal.ofReal C) :
    Integrable (fun x : ℝ³ => ‖f x‖ ^ 2) volume ∧ (∫ x : ℝ³, ‖f x‖ ^ 2) ≤ C ^ 2 := by
  have hmem : MemLp f 2 volume :=
    ⟨hf.aestronglyMeasurable, lt_of_le_of_lt hbound ENNReal.ofReal_lt_top⟩
  have hint : Integrable (fun x : ℝ³ => ‖f x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hmem
  refine ⟨hint, ?_⟩
  have hlin : (∫⁻ x : ℝ³, ENNReal.ofReal (‖f x‖ ^ 2)) ≤ ENNReal.ofReal (C ^ 2) := by
    have h2 : eLpNorm f 2 volume = (∫⁻ x : ℝ³, ‖f x‖ₑ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
      simp
    have hpow : (eLpNorm f 2 volume) ^ (2 : ℝ) ≤ (ENNReal.ofReal C) ^ (2 : ℝ) :=
      ENNReal.rpow_le_rpow hbound (by norm_num : (0 : ℝ) ≤ 2)
    rw [h2, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),
      ENNReal.rpow_one, ENNReal.rpow_two, ← ENNReal.ofReal_pow hC 2] at hpow
    have heq : (fun x : ℝ³ => ‖f x‖ₑ ^ (2 : ℝ)) = fun x : ℝ³ => ENNReal.ofReal (‖f x‖ ^ 2) := by
      funext x
      rw [← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
    rw [heq] at hpow
    exact hpow
  have hlin_eq : ENNReal.ofReal (∫ x : ℝ³, ‖f x‖ ^ 2) = ∫⁻ x : ℝ³, ENNReal.ofReal (‖f x‖ ^ 2) :=
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ => sq_nonneg _)
  rw [← hlin_eq] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg C)).mp hlin

private lemma norm_le_interval_add_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {g : ℝ → E} (hg : Differentiable ℝ g) (hd : Continuous (deriv g)) (a : ℝ) :
    ‖g a‖ ≤ (∫ t in a..(a + 1), ‖g t‖) + ∫ t in a..(a + 1), ‖deriv g t‖ := by
  have ha1 : a ≤ a + 1 := by linarith
  have hpt : ∀ t ∈ Icc a (a + 1), ‖g a‖ ≤ ‖g t‖ + ∫ s in a..(a + 1), ‖deriv g s‖ := by
    intro t ht
    have hftc : (∫ s in a..t, deriv g s) = g t - g a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => (hg s).hasDerivAt)
        (hd.intervalIntegrable a t)
    have hsub : g a = g t - ∫ s in a..t, deriv g s := by
      rw [hftc]; abel
    have h1 : ‖g a‖ ≤ ‖g t‖ + ‖∫ s in a..t, deriv g s‖ := by
      rw [hsub]; exact norm_sub_le _ _
    have h2 : ‖∫ s in a..t, deriv g s‖ ≤ ∫ s in a..t, ‖deriv g s‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht.1
    have h3 : (∫ s in a..t, ‖deriv g s‖) ≤ ∫ s in a..(a + 1), ‖deriv g s‖ := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ha1]
      exact setIntegral_mono_set
        (hd.norm.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
        (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.of_forall (Ioc_subset_Ioc_right ht.2))
    linarith
  have hint_g : IntervalIntegrable (fun t => ‖g t‖) volume a (a + 1) :=
    hg.continuous.norm.intervalIntegrable a (a + 1)
  have hint_c : IntervalIntegrable (fun _ : ℝ => ∫ s in a..(a + 1), ‖deriv g s‖) volume a (a + 1) :=
    intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on ha1 intervalIntegrable_const
    (hint_g.add hint_c) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add hint_g hint_c,
    intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hlen : a + 1 - a = 1 := by ring
  rw [hlen, one_mul, one_mul] at hmono
  exact hmono

private lemma unit_cube_L1_le_L2 {E : Type*} [NormedAddCommGroup E]
    {f : ℝ³ → E} (hf : Continuous f) {C : ℝ} (hC : 0 ≤ C)
    (hbd : eLpNorm f 2 volume ≤ ENNReal.ofReal C) (a b c : ℝ) :
    (∫ z in cube3 a (a + 1) b (b + 1) c (c + 1), ‖f z‖) ≤ C := by
  obtain ⟨hint_sq, hsq_le⟩ := integral_sq_eq_eLpNorm_sq hf hC hbd
  let Q := cube3 a (a + 1) b (b + 1) c (c + 1)
  have hvol1 : (∫ _ in Q, (1 : ℝ)) = 1 := by
    rw [integral_cube3_eq_triple (by linarith) (by linarith) (by linarith) _ continuousOn_const]
    simp
  let A := ∫ z in Q, ‖f z‖
  have hQ_cp : IsCompact Q := isCompact_cube3 a (a + 1) b (b + 1) c (c + 1)
  have hI1 : IntegrableOn (fun z => ‖f z‖) Q volume := hf.norm.continuousOn.integrableOn_compact hQ_cp
  have hI2 : IntegrableOn (fun z => ‖f z‖ ^ 2) Q volume := (hf.norm.pow 2).continuousOn.integrableOn_compact hQ_cp
  have hIc : IntegrableOn (fun _ : ℝ³ => A ^ 2) Q volume := continuousOn_const.integrableOn_compact hQ_cp
  have hI2A : IntegrableOn (fun z => 2 * A * ‖f z‖) Q volume := hI1.const_mul (2 * A)
  have hI2sub : IntegrableOn (fun z => ‖f z‖ ^ 2 - 2 * A * ‖f z‖) Q volume := hI2.sub hI2A
  have hnonneg : 0 ≤ ∫ z in Q, (‖f z‖ - A) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hexp : (fun z : ℝ³ => (‖f z‖ - A) ^ 2) = fun z => (‖f z‖ ^ 2 - 2 * A * ‖f z‖) + A ^ 2 := by
    funext z; ring
  have hconst_int : (∫ _ in Q, A ^ 2) = A ^ 2 := by
    rw [show (∫ _ in Q, A ^ 2) = A ^ 2 * (∫ _ in Q, (1 : ℝ)) by rw [← integral_const_mul]; simp,
      hvol1, mul_one]
  rw [hexp, integral_fun_add hI2sub hIc, integral_fun_sub hI2 hI2A,
    integral_const_mul, hconst_int] at hnonneg
  have hA2_le_Q : A ^ 2 ≤ ∫ z in Q, ‖f z‖ ^ 2 := by dsimp only [A] at hnonneg ⊢; linarith
  have hQ_le_all : (∫ z in Q, ‖f z‖ ^ 2) ≤ ∫ z : ℝ³, ‖f z‖ ^ 2 :=
    setIntegral_le_integral hint_sq (Eventually.of_forall fun _ => sq_nonneg _)
  have hA2_le : A ^ 2 ≤ C ^ 2 := hA2_le_Q.trans (hQ_le_all.trans hsq_le)
  have hA_nonneg : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  nlinarith [sq_nonneg (A - C)]

private lemma sobolev_step_yz {f : ℝ³ → ℝ³} (hf : ContDiff ℝ ∞ f) (t0 b c : ℝ) :
    ‖f (toR3 t0 b c)‖ ≤ ∫ t1 in b..(b + 1), ∫ t2 in c..(c + 1),
      ((‖f (toR3 t0 t1 t2)‖ + ‖partialDeriv 2 f (toR3 t0 t1 t2)‖) +
        (‖partialDeriv 1 f (toR3 t0 t1 t2)‖ + ‖partialDeriv 2 (partialDeriv 1 f) (toR3 t0 t1 t2)‖)) := by
  have hcd_p : ∀ (i : Fin 3) {g : ℝ³ → ℝ³}, ContDiff ℝ ∞ g → ContDiff ℝ ∞ (partialDeriv i g) :=
    fun i g hg => (contDiff_fderiv_infty hg).clm_apply contDiff_const
  have hf1 := hcd_p 1 hf
  have hf2 := hcd_p 2 hf
  have hf21 := hcd_p 2 hf1
  have hstep1 : ‖f (toR3 t0 b c)‖ ≤ (∫ t1 in b..(b + 1), ‖f (toR3 t0 t1 c)‖) +
      ∫ t1 in b..(b + 1), ‖partialDeriv 1 f (toR3 t0 t1 c)‖ := by
    have hdiff : Differentiable ℝ f := hf.differentiable (by simp)
    have hg : Differentiable ℝ (fun t => f (toR3 t0 t c)) := fun t => (hasDerivAt_toR3_1 hdiff t0 t c).differentiableAt
    have hd : deriv (fun t => f (toR3 t0 t c)) = fun t => partialDeriv 1 f (toR3 t0 t c) :=
      funext fun t => (hasDerivAt_toR3_1 hdiff t0 t c).deriv
    have hcd : Continuous (deriv (fun t => f (toR3 t0 t c))) := by
      rw [hd]; exact hf1.continuous.comp (continuous_toR3 continuous_const continuous_id continuous_const)
    simpa [hd] using norm_le_interval_add_deriv hg hcd b
  have hinner : ∀ (g : ℝ³ → ℝ³), ContDiff ℝ ∞ g →
      (∫ t1 in b..(b + 1), ‖g (toR3 t0 t1 c)‖) ≤
        ∫ t1 in b..(b + 1), ∫ t2 in c..(c + 1),
          (‖g (toR3 t0 t1 t2)‖ + ‖partialDeriv 2 g (toR3 t0 t1 t2)‖) := by
    intro g hg
    have hg2 := hcd_p 2 hg
    have hmap2 : Continuous (fun p : ℝ × ℝ => toR3 t0 p.1 p.2) :=
      continuous_toR3 continuous_const continuous_fst continuous_snd
    have hcont : Continuous (fun t1 => ∫ t2 in c..(c + 1), (‖g (toR3 t0 t1 t2)‖ + ‖partialDeriv 2 g (toR3 t0 t1 t2)‖)) :=
      continuous_parametric_int ((hg.continuous.norm.comp hmap2).add (hg2.continuous.norm.comp hmap2)) c (c + 1)
    apply intervalIntegral.integral_mono_on (by linarith)
      (hg.continuous.norm.comp (continuous_toR3 continuous_const continuous_id continuous_const) |>.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)
    intro t1 _
    have hdiff : Differentiable ℝ g := hg.differentiable (by simp)
    have hgt : Differentiable ℝ (fun t => g (toR3 t0 t1 t)) := fun t => (hasDerivAt_toR3_2 hdiff t0 t1 t).differentiableAt
    have hd : deriv (fun t => g (toR3 t0 t1 t)) = fun t => partialDeriv 2 g (toR3 t0 t1 t) :=
      funext fun t => (hasDerivAt_toR3_2 hdiff t0 t1 t).deriv
    have hcd : Continuous (deriv (fun t => g (toR3 t0 t1 t))) := by
      rw [hd]; exact hg2.continuous.comp (continuous_toR3 continuous_const continuous_const continuous_id)
    have s2 := norm_le_interval_add_deriv hgt hcd c
    rw [hd] at s2
    have hI1 : IntervalIntegrable (fun t2 => ‖g (toR3 t0 t1 t2)‖) volume c (c + 1) :=
      (hg.continuous.norm.comp (continuous_toR3 continuous_const continuous_const continuous_id)).intervalIntegrable _ _
    have hI2 : IntervalIntegrable (fun t2 => ‖partialDeriv 2 g (toR3 t0 t1 t2)‖) volume c (c + 1) :=
      (hg2.continuous.norm.comp (continuous_toR3 continuous_const continuous_const continuous_id)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add hI1 hI2] at s2
    exact s2
  have hmap2 : Continuous (fun p : ℝ × ℝ => toR3 t0 p.1 p.2) :=
    continuous_toR3 continuous_const continuous_fst continuous_snd
  have hcA : Continuous (fun t1 => ∫ t2 in c..(c + 1), (‖f (toR3 t0 t1 t2)‖ + ‖partialDeriv 2 f (toR3 t0 t1 t2)‖)) :=
    continuous_parametric_int ((hf.continuous.norm.comp hmap2).add (hf2.continuous.norm.comp hmap2)) c (c + 1)
  have hcB : Continuous (fun t1 => ∫ t2 in c..(c + 1),
      (‖partialDeriv 1 f (toR3 t0 t1 t2)‖ + ‖partialDeriv 2 (partialDeriv 1 f) (toR3 t0 t1 t2)‖)) :=
    continuous_parametric_int ((hf1.continuous.norm.comp hmap2).add (hf21.continuous.norm.comp hmap2)) c (c + 1)
  have hcomb : (∫ t1 in b..(b + 1), ∫ t2 in c..(c + 1), (‖f (toR3 t0 t1 t2)‖ + ‖partialDeriv 2 f (toR3 t0 t1 t2)‖)) +
      (∫ t1 in b..(b + 1), ∫ t2 in c..(c + 1),
        (‖partialDeriv 1 f (toR3 t0 t1 t2)‖ + ‖partialDeriv 2 (partialDeriv 1 f) (toR3 t0 t1 t2)‖)) =
      ∫ t1 in b..(b + 1), ∫ t2 in c..(c + 1),
        ((‖f (toR3 t0 t1 t2)‖ + ‖partialDeriv 2 f (toR3 t0 t1 t2)‖) +
          (‖partialDeriv 1 f (toR3 t0 t1 t2)‖ + ‖partialDeriv 2 (partialDeriv 1 f) (toR3 t0 t1 t2)‖)) := by
    rw [← intervalIntegral.integral_add (hcA.intervalIntegrable _ _) (hcB.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro t1 _
    have hmap1 : Continuous (fun t2 => toR3 t0 t1 t2) :=
      continuous_toR3 continuous_const continuous_const continuous_id
    have hJ1 : IntervalIntegrable (fun t2 => ‖f (toR3 t0 t1 t2)‖ + ‖partialDeriv 2 f (toR3 t0 t1 t2)‖) volume c (c + 1) :=
      ((hf.continuous.norm.comp hmap1).add (hf2.continuous.norm.comp hmap1)).intervalIntegrable _ _
    have hJ2 : IntervalIntegrable (fun t2 => ‖partialDeriv 1 f (toR3 t0 t1 t2)‖ + ‖partialDeriv 2 (partialDeriv 1 f) (toR3 t0 t1 t2)‖) volume c (c + 1) :=
      ((hf1.continuous.norm.comp hmap1).add (hf21.continuous.norm.comp hmap1)).intervalIntegrable _ _
    dsimp only
    rw [← intervalIntegral.integral_add hJ1 hJ2]
  have hA := hinner f hf
  have hB := hinner (partialDeriv 1 f) hf1
  linarith

private lemma sobolev_pointwise {u : ℝ³ → ℝ³} (hu : ContDiff ℝ ∞ u) (z : ℝ³) :
    ((‖u z‖ + ‖partialDeriv 2 u z‖) +
      (‖partialDeriv 1 u z‖ + ‖partialDeriv 2 (partialDeriv 1 u) z‖)) +
    ((‖partialDeriv 0 u z‖ + ‖partialDeriv 2 (partialDeriv 0 u) z‖) +
      (‖partialDeriv 1 (partialDeriv 0 u) z‖ + ‖partialDeriv 2 (partialDeriv 1 (partialDeriv 0 u)) z‖)) ≤
    (((‖iteratedFDeriv ℝ 0 u z‖ + 3 * ‖iteratedFDeriv ℝ 1 u z‖) +
      3 * ‖iteratedFDeriv ℝ 2 u z‖) + ‖iteratedFDeriv ℝ 3 u z‖) := by
  have hm0 : ‖u z‖ = ‖iteratedFDeriv ℝ 0 u z‖ := (norm_iteratedFDeriv_zero (f := u) (x := z)).symm
  have hp0 : ‖partialDeriv 0 u z‖ ≤ ‖iteratedFDeriv ℝ 1 u z‖ := by
    rw [← norm_fderiv_eq_iteratedFDeriv_one]; exact norm_partialDeriv_le 0 u z
  have hp1 : ‖partialDeriv 1 u z‖ ≤ ‖iteratedFDeriv ℝ 1 u z‖ := by
    rw [← norm_fderiv_eq_iteratedFDeriv_one]; exact norm_partialDeriv_le 1 u z
  have hp2 : ‖partialDeriv 2 u z‖ ≤ ‖iteratedFDeriv ℝ 1 u z‖ := by
    rw [← norm_fderiv_eq_iteratedFDeriv_one]; exact norm_partialDeriv_le 2 u z
  have hp21 : ‖partialDeriv 2 (partialDeriv 1 u) z‖ ≤ ‖iteratedFDeriv ℝ 2 u z‖ :=
    norm_partialDeriv2_le 2 1 hu z
  have hp20 : ‖partialDeriv 2 (partialDeriv 0 u) z‖ ≤ ‖iteratedFDeriv ℝ 2 u z‖ :=
    norm_partialDeriv2_le 2 0 hu z
  have hp10 : ‖partialDeriv 1 (partialDeriv 0 u) z‖ ≤ ‖iteratedFDeriv ℝ 2 u z‖ :=
    norm_partialDeriv2_le 1 0 hu z
  have hp210 : ‖partialDeriv 2 (partialDeriv 1 (partialDeriv 0 u)) z‖ ≤ ‖iteratedFDeriv ℝ 3 u z‖ :=
    norm_partialDeriv3_le 2 1 0 hu z
  linarith

private lemma double_int_add_le {A B C : ℝ → ℝ → ℝ} {b c : ℝ} (hb : b ≤ b + 1) (hc : c ≤ c + 1)
    (hA : Continuous (fun p : ℝ × ℝ => A p.1 p.2))
    (hB : Continuous (fun p : ℝ × ℝ => B p.1 p.2))
    (hC : Continuous (fun p : ℝ × ℝ => C p.1 p.2))
    (hle : ∀ t1 t2 : ℝ, A t1 t2 + B t1 t2 ≤ C t1 t2) :
    (∫ t1 in b..(b + 1), ∫ t2 in c..(c + 1), A t1 t2) +
    (∫ t1 in b..(b + 1), ∫ t2 in c..(c + 1), B t1 t2) ≤
    ∫ t1 in b..(b + 1), ∫ t2 in c..(c + 1), C t1 t2 := by
  have hIA : Continuous (fun t1 => ∫ t2 in c..(c + 1), A t1 t2) := continuous_parametric_int hA c (c + 1)
  have hIB : Continuous (fun t1 => ∫ t2 in c..(c + 1), B t1 t2) := continuous_parametric_int hB c (c + 1)
  have hIC : Continuous (fun t1 => ∫ t2 in c..(c + 1), C t1 t2) := continuous_parametric_int hC c (c + 1)
  rw [← intervalIntegral.integral_add (hIA.intervalIntegrable b (b + 1)) (hIB.intervalIntegrable b (b + 1))]
  apply intervalIntegral.integral_mono_on hb ((hIA.add hIB).intervalIntegrable b (b + 1))
    (hIC.intervalIntegrable b (b + 1))
  intro t1 _
  have hK1 : Continuous (fun t2 => A t1 t2) := hA.comp (continuous_const.prodMk continuous_id)
  have hK2 : Continuous (fun t2 => B t1 t2) := hB.comp (continuous_const.prodMk continuous_id)
  have hKC : Continuous (fun t2 => C t1 t2) := hC.comp (continuous_const.prodMk continuous_id)
  simp only [Pi.add_apply]
  rw [← intervalIntegral.integral_add (hK1.intervalIntegrable c (c + 1)) (hK2.intervalIntegrable c (c + 1))]
  exact intervalIntegral.integral_mono_on hc
    ((hK1.add hK2).intervalIntegrable c (c + 1))
    (hKC.intervalIntegrable c (c + 1)) (fun t2 _ => hle t1 t2)

private lemma sobolev_step_t0 {u : ℝ³ → ℝ³} (hu : ContDiff ℝ ∞ u) (t0 b c : ℝ) :
    ‖u (toR3 t0 b c)‖ + ‖partialDeriv 0 u (toR3 t0 b c)‖ ≤
      ∫ t1 in b..(b + 1), ∫ t2 in c..(c + 1),
        (((‖iteratedFDeriv ℝ 0 u (toR3 t0 t1 t2)‖ + 3 * ‖iteratedFDeriv ℝ 1 u (toR3 t0 t1 t2)‖) +
          3 * ‖iteratedFDeriv ℝ 2 u (toR3 t0 t1 t2)‖) + ‖iteratedFDeriv ℝ 3 u (toR3 t0 t1 t2)‖) := by
  have hu0 : ContDiff ℝ ∞ (partialDeriv 0 u) := (contDiff_fderiv_infty hu).clm_apply contDiff_const
  have hmap2 : Continuous (fun p : ℝ × ℝ => toR3 t0 p.1 p.2) :=
    continuous_toR3 continuous_const continuous_fst continuous_snd
  have hc1 : ContDiff ℝ ∞ (partialDeriv 1 u) := (contDiff_fderiv_infty hu).clm_apply contDiff_const
  have hc2 : ContDiff ℝ ∞ (partialDeriv 2 u) := (contDiff_fderiv_infty hu).clm_apply contDiff_const
  have hc21 : ContDiff ℝ ∞ (partialDeriv 2 (partialDeriv 1 u)) := (contDiff_fderiv_infty hc1).clm_apply contDiff_const
  have hc10 : ContDiff ℝ ∞ (partialDeriv 1 (partialDeriv 0 u)) := (contDiff_fderiv_infty hu0).clm_apply contDiff_const
  have hc20 : ContDiff ℝ ∞ (partialDeriv 2 (partialDeriv 0 u)) := (contDiff_fderiv_infty hu0).clm_apply contDiff_const
  have hc210 : ContDiff ℝ ∞ (partialDeriv 2 (partialDeriv 1 (partialDeriv 0 u))) := (contDiff_fderiv_infty hc10).clm_apply contDiff_const
  have hFA : Continuous (fun p : ℝ × ℝ =>
      (‖u (toR3 t0 p.1 p.2)‖ + ‖partialDeriv 2 u (toR3 t0 p.1 p.2)‖) +
        (‖partialDeriv 1 u (toR3 t0 p.1 p.2)‖ + ‖partialDeriv 2 (partialDeriv 1 u) (toR3 t0 p.1 p.2)‖)) :=
    ((hu.continuous.norm.comp hmap2).add (hc2.continuous.norm.comp hmap2)).add
      ((hc1.continuous.norm.comp hmap2).add (hc21.continuous.norm.comp hmap2))
  have hFB : Continuous (fun p : ℝ × ℝ =>
      (‖partialDeriv 0 u (toR3 t0 p.1 p.2)‖ + ‖partialDeriv 2 (partialDeriv 0 u) (toR3 t0 p.1 p.2)‖) +
        (‖partialDeriv 1 (partialDeriv 0 u) (toR3 t0 p.1 p.2)‖ +
          ‖partialDeriv 2 (partialDeriv 1 (partialDeriv 0 u)) (toR3 t0 p.1 p.2)‖)) :=
    ((hu0.continuous.norm.comp hmap2).add (hc20.continuous.norm.comp hmap2)).add
      ((hc10.continuous.norm.comp hmap2).add (hc210.continuous.norm.comp hmap2))
  have hG_cont : Continuous (fun z : ℝ³ =>
      ((‖iteratedFDeriv ℝ 0 u z‖ + 3 * ‖iteratedFDeriv ℝ 1 u z‖) +
        3 * ‖iteratedFDeriv ℝ 2 u z‖) + ‖iteratedFDeriv ℝ 3 u z‖) :=
    (((contDiff_iteratedFDeriv_infty hu 0).continuous.norm.add
      (continuous_const.mul (contDiff_iteratedFDeriv_infty hu 1).continuous.norm)).add
      (continuous_const.mul (contDiff_iteratedFDeriv_infty hu 2).continuous.norm)).add
      (contDiff_iteratedFDeriv_infty hu 3).continuous.norm
  exact (add_le_add (sobolev_step_yz hu t0 b c) (sobolev_step_yz hu0 t0 b c)).trans
    (double_int_add_le (by linarith) (by linarith) hFA hFB (hG_cont.comp hmap2)
      (fun t1 t2 => sobolev_pointwise hu (toR3 t0 t1 t2)))

private lemma norm_le_sobolev_H3 {u : ℝ³ → ℝ³} (hu : ContDiff ℝ ∞ u)
    {C0 C1 C2 C3 : ℝ} (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3)
    (h0 : eLpNorm (iteratedFDeriv ℝ 0 u) 2 volume ≤ ENNReal.ofReal C0)
    (h1 : eLpNorm (iteratedFDeriv ℝ 1 u) 2 volume ≤ ENNReal.ofReal C1)
    (h2 : eLpNorm (iteratedFDeriv ℝ 2 u) 2 volume ≤ ENNReal.ofReal C2)
    (h3 : eLpNorm (iteratedFDeriv ℝ 3 u) 2 volume ≤ ENNReal.ofReal C3) (x : ℝ³) :
    ‖u x‖ ≤ C0 + 3 * C1 + 3 * C2 + C3 := by
  let a := x 0
  let b := x 1
  let c := x 2
  have hx_eq : x = toR3 a b c := (toR3Prod_fromR3Prod x).symm
  have hu0 : ContDiff ℝ ∞ (partialDeriv 0 u) := (contDiff_fderiv_infty hu).clm_apply contDiff_const
  let G (z : ℝ³) : ℝ :=
    ((‖iteratedFDeriv ℝ 0 u z‖ + 3 * ‖iteratedFDeriv ℝ 1 u z‖) +
      3 * ‖iteratedFDeriv ℝ 2 u z‖) + ‖iteratedFDeriv ℝ 3 u z‖
  have hG_cont : Continuous G :=
    (((contDiff_iteratedFDeriv_infty hu 0).continuous.norm.add
      (continuous_const.mul (contDiff_iteratedFDeriv_infty hu 1).continuous.norm)).add
      (continuous_const.mul (contDiff_iteratedFDeriv_infty hu 2).continuous.norm)).add
      (contDiff_iteratedFDeriv_infty hu 3).continuous.norm
  have hstep0 : ‖u (toR3 a b c)‖ ≤ (∫ t0 in a..(a + 1), ‖u (toR3 t0 b c)‖) +
      ∫ t0 in a..(a + 1), ‖partialDeriv 0 u (toR3 t0 b c)‖ := by
    have hdiff : Differentiable ℝ u := hu.differentiable (by simp)
    have hg : Differentiable ℝ (fun t => u (toR3 t b c)) := fun t => (hasDerivAt_toR3_0 hdiff t b c).differentiableAt
    have hd : deriv (fun t => u (toR3 t b c)) = fun t => partialDeriv 0 u (toR3 t b c) :=
      funext fun t => (hasDerivAt_toR3_0 hdiff t b c).deriv
    have hcd : Continuous (deriv (fun t => u (toR3 t b c))) := by
      rw [hd]; exact hu0.continuous.comp (continuous_toR3 continuous_id continuous_const continuous_const)
    simpa [hd] using norm_le_interval_add_deriv hg hcd a
  have hu_le_cube : ‖u x‖ ≤ ∫ z in cube3 a (a + 1) b (b + 1) c (c + 1), G z := by
    rw [hx_eq, integral_cube3_eq_triple (by linarith) (by linarith) (by linarith) G hG_cont.continuousOn]
    have hmap3 : Continuous (fun q : (ℝ × ℝ) × ℝ => toR3 q.1.1 q.1.2 q.2) :=
      continuous_toR3 (continuous_fst.comp continuous_fst) (continuous_snd.comp continuous_fst) continuous_snd
    have hIG : Continuous (fun t0 => ∫ t1 in b..(b + 1), ∫ t2 in c..(c + 1), G (toR3 t0 t1 t2)) :=
      continuous_parametric_int (continuous_parametric_int (hG_cont.comp hmap3) c (c + 1)) b (b + 1)
    have hcu : Continuous (fun t0 => ‖u (toR3 t0 b c)‖) :=
      hu.continuous.norm.comp (continuous_toR3 continuous_id continuous_const continuous_const)
    have hcu0 : Continuous (fun t0 => ‖partialDeriv 0 u (toR3 t0 b c)‖) :=
      hu0.continuous.norm.comp (continuous_toR3 continuous_id continuous_const continuous_const)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (by linarith : a ≤ a + 1)
      ((hcu.add hcu0).intervalIntegrable a (a + 1)) (hIG.intervalIntegrable a (a + 1))
      (fun t0 _ => sobolev_step_t0 hu t0 b c)
    simp only [Pi.add_apply] at hmono
    rw [intervalIntegral.integral_add (hcu.intervalIntegrable (μ := volume) a (a + 1))
      (hcu0.intervalIntegrable (μ := volume) a (a + 1))] at hmono
    linarith
  let Q := cube3 a (a + 1) b (b + 1) c (c + 1)
  have hQ_cp : IsCompact Q := isCompact_cube3 a (a + 1) b (b + 1) c (c + 1)
  have hi0 : IntegrableOn (fun z => ‖iteratedFDeriv ℝ 0 u z‖) Q volume :=
    (contDiff_iteratedFDeriv_infty hu 0).continuous.norm.continuousOn.integrableOn_compact hQ_cp
  have hi1 : IntegrableOn (fun z => 3 * ‖iteratedFDeriv ℝ 1 u z‖) Q volume :=
    ((contDiff_iteratedFDeriv_infty hu 1).continuous.norm.continuousOn.integrableOn_compact hQ_cp).const_mul 3
  have hi2 : IntegrableOn (fun z => 3 * ‖iteratedFDeriv ℝ 2 u z‖) Q volume :=
    ((contDiff_iteratedFDeriv_infty hu 2).continuous.norm.continuousOn.integrableOn_compact hQ_cp).const_mul 3
  have hi3 : IntegrableOn (fun z => ‖iteratedFDeriv ℝ 3 u z‖) Q volume :=
    (contDiff_iteratedFDeriv_infty hu 3).continuous.norm.continuousOn.integrableOn_compact hQ_cp
  have hi01 : IntegrableOn (fun z => ‖iteratedFDeriv ℝ 0 u z‖ + 3 * ‖iteratedFDeriv ℝ 1 u z‖) Q volume :=
    hi0.add hi1
  have hi012 : IntegrableOn (fun z => (‖iteratedFDeriv ℝ 0 u z‖ + 3 * ‖iteratedFDeriv ℝ 1 u z‖) +
      3 * ‖iteratedFDeriv ℝ 2 u z‖) Q volume := hi01.add hi2
  have hG_split : (∫ z in Q, G z) =
      (∫ z in Q, ‖iteratedFDeriv ℝ 0 u z‖) + 3 * (∫ z in Q, ‖iteratedFDeriv ℝ 1 u z‖) +
      3 * (∫ z in Q, ‖iteratedFDeriv ℝ 2 u z‖) + (∫ z in Q, ‖iteratedFDeriv ℝ 3 u z‖) := by
    dsimp only [G]
    rw [integral_fun_add hi012 hi3,
      integral_fun_add hi01 hi2, integral_fun_add hi0 hi1,
      integral_const_mul, integral_const_mul]
  have hb0 := unit_cube_L1_le_L2 (contDiff_iteratedFDeriv_infty hu 0).continuous hC0 h0 a b c
  have hb1 := unit_cube_L1_le_L2 (contDiff_iteratedFDeriv_infty hu 1).continuous hC1 h1 a b c
  have hb2 := unit_cube_L1_le_L2 (contDiff_iteratedFDeriv_infty hu 2).continuous hC2 h2 a b c
  have hb3 := unit_cube_L1_le_L2 (contDiff_iteratedFDeriv_infty hu 3).continuous hC3 h3 a b c
  linarith

end SobolevH3

section ReductionCore

private lemma early_half_bounded {v : ℝ³ → ℝ → ℝ³}
    (hv_sm : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico (0 : ℝ) 1))
    (hv_Hm : ∀ m : ℕ, ∀ T' < (1 : ℝ), ∃ C : ℝ, ∀ t ∈ Icc 0 T',
      eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) :
    ∃ M : ℝ, ∀ x : ℝ³, ∀ t ∈ Icc (0 : ℝ) ((1 : ℝ) / 2), ‖v x t‖ ≤ M := by
  have hhalf : ((1 : ℝ) / 2) < 1 := by norm_num
  obtain ⟨C0, hC0⟩ := hv_Hm 0 ((1 : ℝ) / 2) hhalf
  obtain ⟨C1, hC1⟩ := hv_Hm 1 ((1 : ℝ) / 2) hhalf
  obtain ⟨C2, hC2⟩ := hv_Hm 2 ((1 : ℝ) / 2) hhalf
  obtain ⟨C3, hC3⟩ := hv_Hm 3 ((1 : ℝ) / 2) hhalf
  let K0 := max C0 0
  let K1 := max C1 0
  let K2 := max C2 0
  let K3 := max C3 0
  refine ⟨K0 + 3 * K1 + 3 * K2 + K3, fun x t ht => ?_⟩
  have ht1 : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_lt ht.2 hhalf⟩
  have hv_t : ContDiff ℝ ∞ (fun y : ℝ³ => v y t) := by
    have hcomp : ContDiffOn ℝ ∞ ((↿v) ∘ fun y : ℝ³ => (y, t)) univ :=
      hv_sm.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun y _ => ⟨trivial, ht1⟩)
    exact contDiffOn_univ.mp hcomp
  have hb0 : eLpNorm (iteratedFDeriv ℝ 0 (v · t)) 2 volume ≤ ENNReal.ofReal K0 :=
    (hC0 t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hb1 : eLpNorm (iteratedFDeriv ℝ 1 (v · t)) 2 volume ≤ ENNReal.ofReal K1 :=
    (hC1 t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hb2 : eLpNorm (iteratedFDeriv ℝ 2 (v · t)) 2 volume ≤ ENNReal.ofReal K2 :=
    (hC2 t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hb3 : eLpNorm (iteratedFDeriv ℝ 3 (v · t)) 2 volume ≤ ENNReal.ofReal K3 :=
    (hC3 t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  exact norm_le_sobolev_H3 hv_t (le_max_right _ _) (le_max_right _ _)
    (le_max_right _ _) (le_max_right _ _) hb0 hb1 hb2 hb3 x

private lemma rescaled_solution_props (Q : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (hQ : ∀ x, Q (Q x) = x)
    {T : ℝ} (hT : 0 < T) {u₀ : ℝ³ → ℝ³} {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
    (hpde : ∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      Δ (v · t) x - gradient (p · t) x)
    (hdiv : ∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0)
    (hinit : ∀ x, v x 0 = u₀ x)
    (hv_sm : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hp_sm : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T))
    (hv_Hm : ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',
      eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) :
    let lam := Real.sqrt T
    let u₁ : ℝ³ → ℝ³ := fun x => lam • Q (u₀ (lam • Q x))
    let v₁ : ℝ³ → ℝ → ℝ³ := fun x s => lam • Q (v (lam • Q x) (lam ^ 2 * s))
    let p₁ : ℝ³ → ℝ → ℝ := fun x s => lam ^ 2 * p (lam • Q x) (lam ^ 2 * s)
    (∀ x, ∀ s ∈ Ico (0 : ℝ) 1, derivWithin (v₁ x ·) (Ici 0) s + fderiv ℝ (v₁ · s) x (v₁ x s) =
        Δ (v₁ · s) x - gradient (p₁ · s) x) ∧
      (∀ x, ∀ s ∈ Ico (0 : ℝ) 1, ∇⬝ (v₁ · s) x = 0) ∧
      (∀ x, v₁ x 0 = u₁ x) ∧
      ContDiffOn ℝ ∞ (↿v₁) (univ ×ˢ Ico (0 : ℝ) 1) ∧
      ContDiffOn ℝ ∞ (↿p₁) (univ ×ˢ Ico (0 : ℝ) 1) ∧
      ∀ m : ℕ, ∀ T' < (1 : ℝ), ∃ C : ℝ, ∀ s ∈ Icc 0 T',
        eLpNorm (iteratedFDeriv ℝ m (v₁ · s)) 2 volume ≤ ENNReal.ofReal C := by
  intro lam u₁ v₁ p₁
  have hlam : 0 < lam := Real.sqrt_pos.mpr hT
  have hlam2 : lam ^ 2 = T := Real.sq_sqrt (le_of_lt hT)
  have hmap_xs : ContDiff ℝ ∞ (fun q : ℝ³ × ℝ => (lam • Q q.1, lam ^ 2 * q.2)) :=
    ((Q.toContinuousLinearMap.contDiff.comp contDiff_fst).const_smul lam).prodMk
      (contDiff_const.mul contDiff_snd)
  have hmaps : MapsTo (fun q : ℝ³ × ℝ => (lam • Q q.1, lam ^ 2 * q.2))
      (univ ×ˢ Ico (0 : ℝ) 1) (univ ×ˢ Ico 0 T) := by
    rintro ⟨x, s⟩ ⟨_, hs0, hs1⟩
    refine ⟨trivial, mul_nonneg (sq_nonneg lam) hs0, ?_⟩
    rw [hlam2]
    exact (mul_lt_mul_iff_right₀ hT).mpr hs1 |>.trans_eq (mul_one T)
  have hv₁_sm : ContDiffOn ℝ ∞ (↿v₁) (univ ×ˢ Ico (0 : ℝ) 1) :=
    ((Q.toContinuousLinearMap.contDiff.comp_contDiffOn
      (hv_sm.comp hmap_xs.contDiffOn hmaps)).const_smul lam)
  have hp₁_sm : ContDiffOn ℝ ∞ (↿p₁) (univ ×ˢ Ico (0 : ℝ) 1) :=
    contDiffOn_const.mul (hp_sm.comp hmap_xs.contDiffOn hmaps)
  have hv_slice : ∀ t ∈ Ico 0 T, ContDiff ℝ ∞ (fun x : ℝ³ => v x t) := by
    intro t ht
    exact contDiffOn_univ.mp
      (hv_sm.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun x _ => ⟨trivial, ht⟩))
  have hp_slice : ∀ t ∈ Ico 0 T, ContDiff ℝ ∞ (fun x : ℝ³ => p x t) := by
    intro t ht
    exact contDiffOn_univ.mp
      (hp_sm.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun x _ => ⟨trivial, ht⟩))
  refine ⟨?_, ?_, ?_, hv₁_sm, hp₁_sm, ?_⟩
  · intro x s hs
    have hsT : lam ^ 2 * s ∈ Ico 0 T := by
      refine ⟨mul_nonneg (sq_nonneg lam) hs.1, ?_⟩
      rw [hlam2]
      exact (mul_lt_mul_iff_right₀ hT).mpr hs.2 |>.trans_eq (mul_one T)
    have hft_sm : ContDiffOn ℝ ∞ (fun τ : ℝ => v (lam • Q x) τ) (Ico 0 T) :=
      hv_sm.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun τ hτ => ⟨trivial, hτ⟩)
    have hdt : derivWithin (v₁ x ·) (Ici 0) s =
        lam ^ 3 • Q (derivWithin (v (lam • Q x) ·) (Ici 0) (lam ^ 2 * s)) :=
      derivWithin_time_rescale_Ico Q hlam hlam2 hft_sm hs
    have hfd : fderiv ℝ (v₁ · s) x (v₁ x s) =
        lam ^ 3 • Q (fderiv ℝ (v · (lam ^ 2 * s)) (lam • Q x) (v (lam • Q x) (lam ^ 2 * s))) :=
      fderiv_symm0 Q hQ lam (hv_slice _ hsT) x (v (lam • Q x) (lam ^ 2 * s))
    have hlap : Δ (v₁ · s) x = lam ^ 3 • Q (Δ (v · (lam ^ 2 * s)) (lam • Q x)) :=
      laplacian_symm0 Q lam (hv_slice _ hsT) x
    have hgrad : gradient (p₁ · s) x = lam ^ 3 • Q (gradient (p · (lam ^ 2 * s)) (lam • Q x)) :=
      gradient_symm0 Q hQ lam (hp_slice _ hsT) x
    rw [hdt, hfd, hlap, hgrad, ← smul_add, ← smul_sub, ← map_add, ← map_sub]
    congr 2
    exact hpde (lam • Q x) (lam ^ 2 * s) hsT
  · intro x s hs
    have hsT : lam ^ 2 * s ∈ Ico 0 T := by
      refine ⟨mul_nonneg (sq_nonneg lam) hs.1, ?_⟩
      rw [hlam2]
      exact (mul_lt_mul_iff_right₀ hT).mpr hs.2 |>.trans_eq (mul_one T)
    change ∇⬝ (fun z => lam • Q (v (lam • Q z) (lam ^ 2 * s))) x = 0
    rw [divergence_symm0 Q hQ lam (hv_slice _ hsT) x, hdiv _ _ hsT, mul_zero]
  · intro x
    simp only [v₁, u₁, mul_zero, hinit]
  · intro m T' hT'
    have hT'' : T * T' < T := by
      nlinarith
    obtain ⟨C, hC⟩ := hv_Hm m (T * T') hT''
    let K : ℝ := lam ^ (m + 1) * (lam⁻¹ ^ 3) ^ ((1 : ℝ) / 2)
    have hK_nonneg : 0 ≤ K := by positivity
    refine ⟨K * max C 0, fun s hs => ?_⟩
    have hsT' : lam ^ 2 * s ∈ Icc 0 (T * T') := by
      rw [hlam2]
      exact ⟨mul_nonneg (le_of_lt hT) hs.1, mul_le_mul_of_nonneg_left hs.2 (le_of_lt hT)⟩
    have hsT : lam ^ 2 * s ∈ Ico 0 T := ⟨hsT'.1, lt_of_le_of_lt hsT'.2 hT''⟩
    change eLpNorm (iteratedFDeriv ℝ m (fun z => lam • Q (v (lam • Q z) (lam ^ 2 * s)))) 2 volume ≤ _
    rw [eLpNorm_iteratedFDeriv_symm0 Q hlam (hv_slice _ hsT) m,
      ENNReal.ofReal_mul hK_nonneg]
    exact mul_le_mul_right ((hC _ hsT').trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) _

end ReductionCore

def H1 : Prop :=
  ∀ (u₀ : ℝ³ → ℝ³), ‖u₀ 0‖ ≤ 1 → InitialVelocityConditionDecay u₀ → u₀ 0 ≠ 0 →
    u₀ 0 = ‖u₀ 0‖ • EuclideanSpace.single 0 1 →
    ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico (0 : ℝ) 1, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico (0 : ℝ) 1, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico (0 : ℝ) 1) ∧
        ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico (0 : ℝ) 1) ∧
        ∀ m : ℕ, ∀ T' < (1 : ℝ), ∃ C : ℝ, ∀ t ∈ Icc 0 T',
          eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) →
      (∃ C : ℝ, 0 < C ∧ C ≤ (1 : ℝ) / 2 ∧
        ∀ t ∈ Ico (0 : ℝ) 1, eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal C) →
      ∃ M : ℝ, ∀ x, ∀ t ∈ Ico ((1 : ℝ) / 2) 1, ‖v x t‖ ≤ M

def H2 : Prop :=
  ∀ (u₀ : ℝ³ → ℝ³), ‖u₀ 0‖ ≤ 1 → InitialVelocityConditionDecay u₀ → u₀ 0 ≠ 0 →
    u₀ 0 = ‖u₀ 0‖ • EuclideanSpace.single 0 1 →
    ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico (0 : ℝ) 1, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico (0 : ℝ) 1, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico (0 : ℝ) 1) ∧
        ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico (0 : ℝ) 1) ∧
        ∀ m : ℕ, ∀ T' < (1 : ℝ), ∃ C : ℝ, ∀ t ∈ Icc 0 T',
          eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) →
      (∃ C : ℝ, (1 : ℝ) / 2 < C ∧ C ≤ 1 ∧
        ∀ t ∈ Ico (0 : ℝ) 1, eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal C) →
      ∃ M : ℝ, ∀ x, ∀ t ∈ Ico ((1 : ℝ) / 2) 1, ‖v x t‖ ≤ M

theorem main : H1 → H2 →
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 u₀ hu₀_le hu₀_dec hu₀_ne T hT hT_le v p hsol hL3
  rcases hsol with ⟨hpde, hdiv, hinit, hv_sm, hp_sm, hv_Hm⟩
  rcases hL3 with ⟨C, hC_pos, hC_le, hC_bd⟩
  obtain ⟨Q, hQ, hQv⟩ := exists_involutive_iso_align (u₀ 0)
  let lam : ℝ := Real.sqrt T
  have hlam : 0 < lam := Real.sqrt_pos.mpr hT
  have hlam_le : lam ≤ 1 := by
    have : Real.sqrt T ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hT_le
    simpa [lam] using this
  have hlam2 : lam ^ 2 = T := Real.sq_sqrt (le_of_lt hT)
  let u₁ : ℝ³ → ℝ³ := fun x => lam • Q (u₀ (lam • Q x))
  let v₁ : ℝ³ → ℝ → ℝ³ := fun x s => lam • Q (v (lam • Q x) (lam ^ 2 * s))
  let p₁ : ℝ³ → ℝ → ℝ := fun x s => lam ^ 2 * p (lam • Q x) (lam ^ 2 * s)
  have hu₁_zero : u₁ 0 = lam • (‖u₀ 0‖ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
    simp only [u₁, map_zero, smul_zero, hQv]
  have hu₁_norm : ‖u₁ 0‖ = lam * ‖u₀ 0‖ := by
    rw [hu₁_zero, norm_smul, norm_smul, Real.norm_of_nonneg (le_of_lt hlam),
      Real.norm_of_nonneg (norm_nonneg _)]
    simp
  have hu₁_le : ‖u₁ 0‖ ≤ 1 := by
    rw [hu₁_norm]
    nlinarith [norm_nonneg (u₀ 0)]
  have hu₁_ne : u₁ 0 ≠ 0 := by
    intro h0
    have hnorm0 : ‖u₁ 0‖ = 0 := by rw [h0, norm_zero]
    rw [hu₁_norm] at hnorm0
    rcases mul_eq_zero.mp hnorm0 with hlam0 | hu0
    · linarith
    · exact hu₀_ne (norm_eq_zero.mp hu0)
  have hu₁_align : u₁ 0 = ‖u₁ 0‖ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
    rw [hu₁_norm, hu₁_zero, smul_smul]
  have hu₁_dec : InitialVelocityConditionDecay u₁ :=
    initialVelocityConditionDecay_symm0 Q hQ hlam hu₀_dec
  have hsol₁ := rescaled_solution_props Q hQ hT hpde hdiv hinit hv_sm hp_sm hv_Hm
  have hL3₁ : ∀ s ∈ Ico (0 : ℝ) 1, eLpNorm (v₁ · s) 3 volume ≤ ENNReal.ofReal C := by
    intro s hs
    have hsT : lam ^ 2 * s ∈ Ico 0 T := by
      refine ⟨mul_nonneg (sq_nonneg lam) hs.1, ?_⟩
      rw [hlam2]
      exact (mul_lt_mul_iff_right₀ hT).mpr hs.2 |>.trans_eq (mul_one T)
    change eLpNorm (fun z => lam • Q (v (lam • Q z) (lam ^ 2 * s))) 3 volume ≤ ENNReal.ofReal C
    rw [eLpNorm_three_symm0 Q hlam (v · (lam ^ 2 * s))]
    exact hC_bd (lam ^ 2 * s) hsT
  obtain ⟨M_early, hM_early⟩ := early_half_bounded hsol₁.2.2.2.1 hsol₁.2.2.2.2.2
  have hM_late_ex : ∃ M : ℝ, ∀ x, ∀ s ∈ Ico ((1 : ℝ) / 2) 1, ‖v₁ x s‖ ≤ M := by
    by_cases hC_half : C ≤ (1 : ℝ) / 2
    · exact h1 u₁ hu₁_le hu₁_dec hu₁_ne hu₁_align v₁ p₁ hsol₁ ⟨C, hC_pos, hC_half, hL3₁⟩
    · exact h2 u₁ hu₁_le hu₁_dec hu₁_ne hu₁_align v₁ p₁ hsol₁ ⟨C, lt_of_not_ge hC_half, hC_le, hL3₁⟩
  obtain ⟨M_late, hM_late⟩ := hM_late_ex
  refine ⟨lam⁻¹ * max M_early M_late, fun x t ht => ?_⟩
  let s : ℝ := t / T
  let z : ℝ³ := lam⁻¹ • Q x
  have hs0 : 0 ≤ s := div_nonneg ht.1 (le_of_lt hT)
  have hs1 : s < 1 := (div_lt_one hT).mpr ht.2
  have hqz : lam • Q z = x := by
    simp only [z, map_smul, hQ, smul_smul, mul_inv_cancel₀ (ne_of_gt hlam), one_smul]
  have hts : lam ^ 2 * s = t := by
    rw [hlam2]
    exact mul_div_cancel₀ t (ne_of_gt hT)
  have hv₁_norm : ‖v₁ z s‖ = lam * ‖v x t‖ := by
    simp only [v₁, hqz, hts, norm_smul, Real.norm_of_nonneg (le_of_lt hlam), Q.norm_map]
  have hbd : ‖v₁ z s‖ ≤ max M_early M_late := by
    by_cases hsh : s ≤ (1 : ℝ) / 2
    · exact (hM_early z s ⟨hs0, hsh⟩).trans (le_max_left _ _)
    · exact (hM_late z s ⟨le_of_lt (lt_of_not_ge hsh), hs1⟩).trans (le_max_right _ _)
  rw [hv₁_norm] at hbd
  calc ‖v x t‖ = lam⁻¹ * (lam * ‖v x t‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hlam), one_mul]
    _ ≤ lam⁻¹ * max M_early M_late :=
        mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr (le_of_lt hlam))

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
