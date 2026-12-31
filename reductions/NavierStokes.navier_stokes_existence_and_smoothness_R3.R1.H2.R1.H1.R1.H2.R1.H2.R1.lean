import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H1_R1_H2_R1

/-
# Parabolic Scaling Horizon Normalization (`T = 1`) and `O(3)` Axis Alignment for `NavierStokes.navier_stokes_existence_and_smoothness_R3.R1.H2.R1.H1.R1.H2.R1.H2`

Reduces `OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H1_R1_H2_R1.H2`
(`u₀ 0 ≠ 0`, `1 < T`, `0 < C ≤ 1`) unconditionally via two exact Navier-Stokes symmetries:
1. **Parabolic scaling to unit horizon (`T = 1`):** setting `r := Real.sqrt T > 0` (`r^2 = T`),
   `v₁ x t := r • v (r • x) (r^2 * t)`, `p₁ x t := r^2 * p (r • x) (r^2 * t)`,
   `u₁ x := r • u₀ (r • x)` preserves `InitialVelocityConditionDecay`, `u₁ 0 ≠ 0`, the PDE,
   incompressibility, smoothness, `H^m` bounds, and the exact critical `L³` norm bound `C`.
2. **`O(3)` Householder reflection axis alignment:** constructs an explicit linear isometry
   equivalence `L : ℝ³ ≃ₗᵢ[ℝ] ℝ³` mapping `u₁ 0` onto the positive `e₀`-axis
   (`0 < u₂ 0 0 ∧ u₂ 0 1 = 0 ∧ u₂ 0 2 = 0`), preserving all Navier-Stokes hypotheses and the
   exact `L³` bound `C`.

Splits the normalized unit-horizon axis-aligned problem into `H1` (`0 < C ≤ 1 / 2`) and `H2`
(`1 / 2 < C ∧ C ≤ 1`).

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H1_R1_H2_R1_H2_R1

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian ENNReal RealInnerProductSpace Topology Pointwise

/- #### Part 1: Parabolic Scaling Helpers -/

private lemma fderiv_scale_vec {u : ℝ³ → ℝ³} (hu : Differentiable ℝ u) (r : ℝ) (x : ℝ³) :
    fderiv ℝ (fun y : ℝ³ => r • u (r • y)) x = (r ^ 2) • fderiv ℝ u (r • x) := by
  let S : ℝ³ →L[ℝ] ℝ³ := r • ContinuousLinearMap.id ℝ ℝ³
  have h1 : HasFDerivAt (fun y : ℝ³ => u (r • y)) ((fderiv ℝ u (r • x)).comp S) x :=
    (hu (r • x)).hasFDerivAt.comp x S.hasFDerivAt
  have h2 : HasFDerivAt (fun y : ℝ³ => r • u (r • y)) (r • ((fderiv ℝ u (r • x)).comp S)) x :=
    h1.const_smul r
  rw [h2.fderiv]
  ext h
  simp only [S, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    map_smul, smul_smul, sq]

private lemma divergence_scale {u : ℝ³ → ℝ³} (hu : Differentiable ℝ u) (r : ℝ) (x : ℝ³) :
    ∇⬝ (fun y : ℝ³ => r • u (r • y)) x = r ^ 2 * ∇⬝ u (r • x) := by
  unfold divergence
  rw [fderiv_scale_vec hu r x]
  change (LinearMap.trace ℝ ℝ³) ((r ^ 2) • (fderiv ℝ u (r • x) : ℝ³ →ₗ[ℝ] ℝ³)) = _
  rw [map_smul, smul_eq_mul]

private lemma gradient_scale {p : ℝ³ → ℝ} (hp : Differentiable ℝ p) (r : ℝ) (x : ℝ³) :
    gradient (fun y : ℝ³ => r ^ 2 * p (r • y)) x = (r ^ 3) • gradient p (r • x) := by
  let S : ℝ³ →L[ℝ] ℝ³ := r • ContinuousLinearMap.id ℝ ℝ³
  have h1 : HasFDerivAt (fun y : ℝ³ => p (r • y)) ((fderiv ℝ p (r • x)).comp S) x :=
    (hp (r • x)).hasFDerivAt.comp x S.hasFDerivAt
  have h2 : HasFDerivAt (fun y : ℝ³ => r ^ 2 * p (r • y))
      ((r ^ 2) • ((fderiv ℝ p (r • x)).comp S)) x :=
    h1.const_smul (r ^ 2)
  have hfd : fderiv ℝ (fun y : ℝ³ => r ^ 2 * p (r • y)) x = (r ^ 3) • fderiv ℝ p (r • x) := by
    rw [h2.fderiv]
    ext h
    simp only [S, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      map_smul, smul_eq_mul]
    ring
  unfold gradient
  rw [hfd, map_smul]

private lemma laplacian_scale {u : ℝ³ → ℝ³} (hu : ContDiff ℝ ∞ u) (r : ℝ) (x : ℝ³) :
    Δ (fun y : ℝ³ => r • u (r • y)) x = (r ^ 3) • Δ u (r • x) := by
  have hudiff : Differentiable ℝ u := (contDiff_infty.mp hu 1).differentiable (by norm_num)
  have hfdiff : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).differentiable (by norm_num)
  have hfd_fun : fderiv ℝ (fun y : ℝ³ => r • u (r • y)) =
      fun y : ℝ³ => (r ^ 2) • fderiv ℝ u (r • y) := by
    funext y; exact fderiv_scale_vec hudiff r y
  have hfd2 : fderiv ℝ (fderiv ℝ (fun y : ℝ³ => r • u (r • y))) x =
      (r ^ 3) • fderiv ℝ (fderiv ℝ u) (r • x) := by
    rw [hfd_fun]
    let S : ℝ³ →L[ℝ] ℝ³ := r • ContinuousLinearMap.id ℝ ℝ³
    have h1 : HasFDerivAt (fun y : ℝ³ => fderiv ℝ u (r • y))
        ((fderiv ℝ (fderiv ℝ u) (r • x)).comp S) x :=
      (hfdiff (r • x)).hasFDerivAt.comp x S.hasFDerivAt
    have h2 : HasFDerivAt (fun y : ℝ³ => (r ^ 2) • fderiv ℝ u (r • y))
        ((r ^ 2) • ((fderiv ℝ (fderiv ℝ u) (r • x)).comp S)) x :=
      h1.const_smul (r ^ 2)
    rw [h2.fderiv]
    ext h₁ h₂
    simp only [S, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_smul]
    rw [show r ^ 2 * r = r ^ 3 by ring]
  simp only [Laplacian.laplacian, tensorIteratedFDerivTwo, bilinearIteratedFDerivTwo,
    InnerProductSpace.canonicalCovariantTensor, map_sum, TensorProduct.lift.tmul,
    ContinuousLinearMap.toLinearMap₁₂_apply]
  rw [hfd2, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rfl

private lemma derivWithin_scale_time {g : ℝ → ℝ³} {T t r : ℝ} (hr : 0 < r)
    (ht : t ∈ Ico 0 1) (hr2 : r ^ 2 = T)
    (hg : ContDiffOn ℝ ∞ g (Ico 0 T)) :
    derivWithin (fun s : ℝ => r • g (r ^ 2 * s)) (Ici 0) t =
      (r ^ 3) • derivWithin g (Ici 0) (r ^ 2 * t) := by
  have hts : r ^ 2 * t ∈ Ico 0 T :=
    ⟨mul_nonneg (sq_nonneg r) ht.1, by rw [← hr2]; nlinarith [ht.2, sq_pos_of_pos hr]⟩
  have hdiff_at : DifferentiableWithinAt ℝ g (Ici 0) (r ^ 2 * t) := by
    have h1 : DifferentiableWithinAt ℝ g (Ico 0 T) (r ^ 2 * t) :=
      (hg (r ^ 2 * t) hts).differentiableWithinAt (by simp)
    have hnhds : Ico 0 T ∈ 𝓝[Ici 0] (r ^ 2 * t) :=
      Filter.mem_of_superset
        (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hts.2)))
        fun s hs => ⟨hs.1, hs.2⟩
    exact h1.mono_of_mem_nhdsWithin hnhds
  have hcomp_deriv : HasDerivWithinAt (fun s : ℝ => g (r ^ 2 * s))
      ((r ^ 2) • derivWithin g (Ici 0) (r ^ 2 * t)) (Ici 0) t := by
    have hlin : HasDerivWithinAt (fun s : ℝ => r ^ 2 * s) (r ^ 2) (Ici 0) t := by
      have h0 := (ContinuousLinearMap.mul ℝ ℝ (r ^ 2)).hasFDerivAt.comp_hasDerivWithinAt t
        (hasDerivWithinAt_id t (Ici 0))
      rw [ContinuousLinearMap.mul_apply', mul_one] at h0
      exact h0
    have hmap : MapsTo (fun s : ℝ => r ^ 2 * s) (Ici 0) (Ici 0) :=
      fun s hs => mul_nonneg (sq_nonneg r) hs
    exact (hdiff_at.hasDerivWithinAt).scomp t hlin hmap
  have hfull : HasDerivWithinAt (fun s : ℝ => r • g (r ^ 2 * s))
      (r • ((r ^ 2) • derivWithin g (Ici 0) (r ^ 2 * t))) (Ici 0) t :=
    (r • ContinuousLinearMap.id ℝ ℝ³).hasFDerivAt.comp_hasDerivWithinAt t hcomp_deriv
  rw [hfull.derivWithin (uniqueDiffOn_Ici 0 t ht.1), smul_smul, show r * r ^ 2 = r ^ 3 by ring]

private lemma norm_iteratedFDeriv_scale_le {u : ℝ³ → ℝ³} (hu : ContDiff ℝ ∞ u) {r : ℝ} (hr : 0 < r)
    (m : ℕ) (x : ℝ³) :
    ‖iteratedFDeriv ℝ m (fun y : ℝ³ => r • u (r • y)) x‖ ≤
      r ^ (m + 1) * ‖iteratedFDeriv ℝ m u (r • x)‖ := by
  let g_left : ℝ³ →L[ℝ] ℝ³ := r • ContinuousLinearMap.id ℝ ℝ³
  let g_right : ℝ³ →L[ℝ] ℝ³ := r • ContinuousLinearMap.id ℝ ℝ³
  have hcomp_fun : (fun y : ℝ³ => r • u (r • y)) = g_left ∘ (u ∘ g_right) := rfl
  have hleft := g_left.iteratedFDeriv_comp_left (x := x) (f := u ∘ g_right)
    ((hu.comp g_right.contDiff).contDiffAt) (i := m) (WithTop.coe_le_coe.mpr le_top)
  have hright := g_right.iteratedFDeriv_comp_right (f := u) hu x (i := m) (WithTop.coe_le_coe.mpr le_top)
  rw [hcomp_fun, hleft, hright]
  have h1 := g_left.norm_compContinuousMultilinearMap_le
    ((iteratedFDeriv ℝ m u (g_right x)).compContinuousLinearMap fun _ => g_right)
  have h2 := (iteratedFDeriv ℝ m u (g_right x)).norm_compContinuousLinearMap_le (fun _ => g_right)
  have hng : ‖g_left‖ ≤ r := ContinuousLinearMap.opNorm_le_bound _ hr.le fun y => by
    change ‖r • y‖ ≤ r * ‖y‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have hprod : ∏ _ : Fin m, ‖g_right‖ ≤ r ^ m := by
    calc ∏ _ : Fin m, ‖g_right‖ ≤ ∏ _ : Fin m, r :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => hng)
      _ = r ^ m := by simp
  have hstep : ‖g_left‖ * (‖iteratedFDeriv ℝ m u (g_right x)‖ * ∏ _ : Fin m, ‖g_right‖) ≤
      r ^ (m + 1) * ‖iteratedFDeriv ℝ m u (r • x)‖ := by
    have hmul1 : ‖iteratedFDeriv ℝ m u (g_right x)‖ * ∏ _ : Fin m, ‖g_right‖ ≤
        ‖iteratedFDeriv ℝ m u (r • x)‖ * r ^ m :=
      mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    have hmul2 : ‖g_left‖ * (‖iteratedFDeriv ℝ m u (g_right x)‖ * ∏ _ : Fin m, ‖g_right‖) ≤
        r * (‖iteratedFDeriv ℝ m u (r • x)‖ * r ^ m) :=
      mul_le_mul hng hmul1 (by positivity) hr.le
    calc ‖g_left‖ * (‖iteratedFDeriv ℝ m u (g_right x)‖ * ∏ _ : Fin m, ‖g_right‖)
        ≤ r * (‖iteratedFDeriv ℝ m u (r • x)‖ * r ^ m) := hmul2
      _ = r ^ (m + 1) * ‖iteratedFDeriv ℝ m u (r • x)‖ := by ring
  exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) hstep)

private lemma initialVelocityConditionDecay_scale {u₀ : ℝ³ → ℝ³}
    (hu₀ : InitialVelocityConditionDecay u₀) {r : ℝ} (hr : 0 < r) :
    InitialVelocityConditionDecay (fun x : ℝ³ => r • u₀ (r • x)) where
  div_free := fun x => by
    have hd : Differentiable ℝ u₀ := (contDiff_infty.mp hu₀.smooth 1).differentiable (by norm_num)
    rw [divergence_scale hd r x, hu₀.div_free (r • x), mul_zero]
  smooth :=
    ((r • ContinuousLinearMap.id ℝ ℝ³).contDiff).comp
      (hu₀.smooth.comp (r • ContinuousLinearMap.id ℝ ℝ³).contDiff)
  decay := fun m K => by
    obtain ⟨C, hC⟩ := hu₀.decay m K
    let s : ℝ := max r r⁻¹
    have hs_ge1 : 1 ≤ s := by
      by_cases h1 : 1 ≤ r
      · exact le_trans h1 (le_max_left _ _)
      · push Not at h1
        exact le_trans (one_le_inv₀ hr |>.mpr h1.le) (le_max_right _ _)
    have hs_pos : 0 < s := lt_of_lt_of_le one_pos hs_ge1
    let C' : ℝ := r ^ (m + 1) * max C 0 * s ^ |K|
    refine ⟨C', fun x => ?_⟩
    have hnorm := norm_iteratedFDeriv_scale_le hu₀.smooth hr m x
    have h1 : ‖iteratedFDeriv ℝ m u₀ (r • x)‖ ≤ max C 0 / (1 + ‖r • x‖) ^ K :=
      le_trans (hC (r • x)) (div_le_div_of_nonneg_right (le_max_left C 0)
        (Real.rpow_pos_of_pos (by positivity) K).le)
    have hrx : ‖r • x‖ = r * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have htri1 : 1 + ‖x‖ ≤ s * (1 + ‖r • x‖) := by
      rw [hrx]
      have hsr : 1 ≤ s * r := by
        have := le_max_right r r⁻¹
        calc (1 : ℝ) = r⁻¹ * r := (inv_mul_cancel₀ hr.ne').symm
          _ ≤ s * r := mul_le_mul_of_nonneg_right this hr.le
      nlinarith [norm_nonneg x]
    have htri2 : 1 + ‖r • x‖ ≤ s * (1 + ‖x‖) := by
      rw [hrx]
      have hsr : r ≤ s := le_max_left r r⁻¹
      nlinarith [norm_nonneg x]
    have hratio : 1 / (1 + ‖r • x‖) ^ K ≤ s ^ |K| / (1 + ‖x‖) ^ K := by
      have hp1 : (0 : ℝ) < 1 + ‖x‖ := by positivity
      have hp2 : (0 : ℝ) < 1 + ‖r • x‖ := by positivity
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hp2 K) (Real.rpow_pos_of_pos hp1 K), one_mul]
      by_cases hK : 0 ≤ K
      · rw [abs_of_nonneg hK]
        calc (1 + ‖x‖) ^ K ≤ (s * (1 + ‖r • x‖)) ^ K := Real.rpow_le_rpow hp1.le htri1 hK
          _ = s ^ K * (1 + ‖r • x‖) ^ K := Real.mul_rpow hs_pos.le hp2.le
      · push Not at hK
        rw [abs_of_neg hK]
        have h2 : (1 + ‖r • x‖) ^ (-K) ≤ s ^ (-K) * (1 + ‖x‖) ^ (-K) := by
          rw [← Real.mul_rpow hs_pos.le hp1.le]
          exact Real.rpow_le_rpow hp2.le htri2 (by linarith)
        have hposK1 : 0 < (1 + ‖x‖) ^ K := Real.rpow_pos_of_pos hp1 K
        have hposK2 : 0 < (1 + ‖r • x‖) ^ K := Real.rpow_pos_of_pos hp2 K
        have hid1 : (1 + ‖r • x‖) ^ K * (1 + ‖r • x‖) ^ (-K) = 1 := by
          rw [← Real.rpow_add hp2, add_neg_cancel, Real.rpow_zero]
        have hid2 : (1 + ‖x‖) ^ K * (1 + ‖x‖) ^ (-K) = 1 := by
          rw [← Real.rpow_add hp1, add_neg_cancel, Real.rpow_zero]
        have hmul := mul_le_mul_of_nonneg_left h2 (mul_pos hposK1 hposK2).le
        calc (1 + ‖x‖) ^ K
            = (1 + ‖x‖) ^ K * ((1 + ‖r • x‖) ^ K * (1 + ‖r • x‖) ^ (-K)) := by rw [hid1, mul_one]
          _ = ((1 + ‖x‖) ^ K * (1 + ‖r • x‖) ^ K) * (1 + ‖r • x‖) ^ (-K) := by ring
          _ ≤ ((1 + ‖x‖) ^ K * (1 + ‖r • x‖) ^ K) * (s ^ (-K) * (1 + ‖x‖) ^ (-K)) := hmul
          _ = s ^ (-K) * (1 + ‖r • x‖) ^ K * ((1 + ‖x‖) ^ K * (1 + ‖x‖) ^ (-K)) := by ring
          _ = s ^ (-K) * (1 + ‖r • x‖) ^ K := by rw [hid2, mul_one]
    calc ‖iteratedFDeriv ℝ m (fun y : ℝ³ => r • u₀ (r • y)) x‖
        ≤ r ^ (m + 1) * ‖iteratedFDeriv ℝ m u₀ (r • x)‖ := hnorm
      _ ≤ r ^ (m + 1) * (max C 0 / (1 + ‖r • x‖) ^ K) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = r ^ (m + 1) * max C 0 * (1 / (1 + ‖r • x‖) ^ K) := by ring
      _ ≤ r ^ (m + 1) * max C 0 * (s ^ |K| / (1 + ‖x‖) ^ K) :=
          mul_le_mul_of_nonneg_left hratio (mul_nonneg (by positivity) (le_max_right C 0))
      _ = C' / (1 + ‖x‖) ^ K := by dsimp only [C']; ring

private lemma map_smul_volume_r3 {r : ℝ} (hr : 0 < r) :
    Measure.map (fun x : ℝ³ => r • x) (volume : Measure ℝ³) =
      ENNReal.ofReal (r⁻¹ ^ 3) • (volume : Measure ℝ³) := by
  have hmeas : Measurable (fun x : ℝ³ => r • x) :=
    (r • ContinuousLinearMap.id ℝ ℝ³).continuous.measurable
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.smul_apply, smul_eq_mul]
  have hpre : (fun x : ℝ³ => r • x) ⁻¹' s = r⁻¹ • s := by
    ext x
    simp only [mem_preimage, mem_smul_set]
    constructor
    · intro hx; exact ⟨r • x, hx, by rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]⟩
    · rintro ⟨y, hy, rfl⟩; rwa [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  rw [hpre, Measure.addHaar_smul volume r⁻¹ s, finrank_euclideanSpace_fin,
    abs_of_pos (pow_pos (inv_pos.mpr hr) 3)]

private lemma eLpNorm_comp_smul_r3 {E : Type*} [NormedAddCommGroup E]
    {g : ℝ³ → E} (hg : AEStronglyMeasurable g volume) {r : ℝ} (hr : 0 < r) (q : ℝ≥0∞) :
    eLpNorm (fun x : ℝ³ => g (r • x)) q volume =
      (ENNReal.ofReal (r⁻¹ ^ 3)) ^ (1 / q).toReal * eLpNorm g q volume := by
  have hmap := map_smul_volume_r3 hr
  have hg_smul : AEStronglyMeasurable g (ENNReal.ofReal (r⁻¹ ^ 3) • (volume : Measure ℝ³)) :=
    hg.mono_ac (Measure.absolutelyContinuous_of_le_smul le_rfl)
  have hmeas : Measurable (fun x : ℝ³ => r • x) :=
    (r • ContinuousLinearMap.id ℝ ℝ³).continuous.measurable
  have h1 := eLpNorm_map_measure (μ := (volume : Measure ℝ³)) (f := fun x : ℝ³ => r • x)
    (g := g) (p := q) (hmap ▸ hg_smul) hmeas.aemeasurable
  rw [hmap] at h1
  have hne : ENNReal.ofReal (r⁻¹ ^ 3) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (pow_pos (inv_pos.mpr hr) 3)).ne'
  rw [eLpNorm_smul_measure_of_ne_zero hne] at h1
  exact h1.symm

private lemma eLpNorm_scale_three {g : ℝ³ → ℝ³} (hg : Continuous g) {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun x : ℝ³ => r • g (r • x)) 3 volume = eLpNorm g 3 volume := by
  have h1 : (fun x : ℝ³ => r • g (r • x)) = r • (fun x : ℝ³ => g (r • x)) := rfl
  rw [h1, eLpNorm_const_smul, eLpNorm_comp_smul_r3 hg.aestronglyMeasurable hr 3]
  have hpow : (1 / (3 : ℝ≥0∞)).toReal = (1 / 3 : ℝ) := by
    rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  rw [hpow, ENNReal.ofReal_rpow_of_pos (pow_pos (inv_pos.mpr hr) 3)]
  have hsimp : (r⁻¹ ^ 3) ^ (1 / 3 : ℝ) = r⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_pos.mpr hr).le]
    norm_num
  rw [hsimp, ← mul_assoc, Real.enorm_eq_ofReal hr.le, ← ENNReal.ofReal_mul hr.le,
    mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one, one_mul]

/- #### Part 2: `O(3)` Householder Reflection Axis Alignment Helpers -/

private noncomputable def householderFun (w x : ℝ³) : ℝ³ :=
  x - (2 * ⟪w, x⟫ / ‖w‖ ^ 2) • w

private lemma householder_add (w x y : ℝ³) :
    householderFun w (x + y) = householderFun w x + householderFun w y := by
  unfold householderFun
  rw [inner_add_right]
  have hsc : 2 * (⟪w, x⟫ + ⟪w, y⟫) / ‖w‖ ^ 2 =
      2 * ⟪w, x⟫ / ‖w‖ ^ 2 + 2 * ⟪w, y⟫ / ‖w‖ ^ 2 := by ring
  rw [hsc, add_smul]
  abel

private lemma householder_smul (w : ℝ³) (t : ℝ) (x : ℝ³) :
    householderFun w (t • x) = t • householderFun w x := by
  unfold householderFun
  rw [inner_smul_right]
  have hsc : 2 * (t * ⟪w, x⟫) / ‖w‖ ^ 2 = t * (2 * ⟪w, x⟫ / ‖w‖ ^ 2) := by ring
  rw [hsc, mul_smul, smul_sub]

private lemma householder_involutive {w : ℝ³} (hw : w ≠ 0) (x : ℝ³) :
    householderFun w (householderFun w x) = x := by
  have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hinn : ⟪w, householderFun w x⟫ = -⟪w, x⟫ := by
    unfold householderFun
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hw2]
    ring
  unfold householderFun
  rw [show ⟪w, x - (2 * ⟪w, x⟫ / ‖w‖ ^ 2) • w⟫ = -⟪w, x⟫ from hinn]
  have hneg : 2 * -⟪w, x⟫ / ‖w‖ ^ 2 = -(2 * ⟪w, x⟫ / ‖w‖ ^ 2) := by ring
  rw [hneg, neg_smul, sub_neg_eq_add, sub_add_cancel]

private lemma householder_norm {w : ℝ³} (hw : w ≠ 0) (x : ℝ³) :
    ‖householderFun w x‖ = ‖x‖ := by
  have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hsq : ‖householderFun w x‖ ^ 2 = ‖x‖ ^ 2 := by
    unfold householderFun
    rw [norm_sub_sq_real, inner_smul_right, real_inner_comm x w, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    field_simp [hw2]
    ring
  nlinarith [norm_nonneg (householderFun w x), norm_nonneg x]

private noncomputable def householderIsometry {w : ℝ³} (hw : w ≠ 0) : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
  let R : ℝ³ →ₗ[ℝ] ℝ³ :=
    { toFun := householderFun w
      map_add' := householder_add w
      map_smul' := fun t x => by simpa using householder_smul w t x }
  LinearIsometryEquiv.mk (LinearEquiv.ofInvolutive R (householder_involutive hw))
    (householder_norm hw)

private noncomputable def axisAlignIsometry (a : ℝ³) (_ha : a ≠ 0) : ℝ³ ≃ₗᵢ[ℝ] ℝ³ := by
  classical
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  exact if h : a = ‖a‖ • e0 then
    LinearIsometryEquiv.refl ℝ ℝ³
  else
    householderIsometry (sub_ne_zero.mpr h)

private lemma axisAlignIsometry_apply (a : ℝ³) (ha : a ≠ 0) :
    axisAlignIsometry a ha a = ‖a‖ • (EuclideanSpace.single 0 (1 : ℝ) : ℝ³) := by
  classical
  dsimp only [axisAlignIsometry]
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  split_ifs with h
  · exact h
  · change householderFun (a - ‖a‖ • e0) a = ‖a‖ • e0
    unfold householderFun
    have hw : a - ‖a‖ • e0 ≠ 0 := sub_ne_zero.mpr h
    have hw2 : ‖a - ‖a‖ • e0‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    have he0_norm : ‖e0‖ = 1 := by
      dsimp only [e0]; rw [EuclideanSpace.single, PiLp.norm_single, norm_one]
    have hnorm_eq : ‖a - ‖a‖ • e0‖ ^ 2 = 2 * ⟪a - ‖a‖ • e0, a⟫ := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg a), he0_norm,
        mul_one, inner_sub_left, real_inner_self_eq_norm_sq, inner_smul_left,
        RCLike.conj_to_real, real_inner_comm a e0, inner_smul_right]
      ring
    rw [← hnorm_eq, div_self hw2, one_smul, sub_sub_cancel]

private lemma axisAlignIsometry_coords (a : ℝ³) (ha : a ≠ 0) :
    0 < (axisAlignIsometry a ha a) 0 ∧ (axisAlignIsometry a ha a) 1 = 0 ∧
      (axisAlignIsometry a ha a) 2 = 0 := by
  rw [axisAlignIsometry_apply a ha]
  have he : ∀ i : Fin 3, ((‖a‖ • (EuclideanSpace.single 0 (1 : ℝ) : ℝ³)) : ℝ³) i =
      if i = 0 then ‖a‖ else 0 := fun i => by
    change ‖a‖ * (EuclideanSpace.single 0 (1 : ℝ) : ℝ³).ofLp i = _
    rw [EuclideanSpace.single, PiLp.single_apply]
    split_ifs <;> simp
  refine ⟨?_, ?_, ?_⟩
  · rw [he 0]; simpa using norm_pos_iff.mpr ha
  · rw [he 1]; simp
  · rw [he 2]; simp

private lemma fderiv_conj_isometry (L : ℝ³ ≃ₗᵢ[ℝ] ℝ³) {u : ℝ³ → ℝ³} (hu : Differentiable ℝ u) (x : ℝ³) :
    fderiv ℝ (fun y : ℝ³ => L (u (L.symm y))) x =
      L.toContinuousLinearMap.comp ((fderiv ℝ u (L.symm x)).comp L.symm.toContinuousLinearMap) := by
  have h1 : HasFDerivAt (fun y : ℝ³ => u (L.symm y))
      ((fderiv ℝ u (L.symm x)).comp L.symm.toContinuousLinearMap) x :=
    (hu (L.symm x)).hasFDerivAt.comp x L.symm.toContinuousLinearMap.hasFDerivAt
  have h2 : HasFDerivAt (fun y : ℝ³ => L (u (L.symm y)))
      (L.toContinuousLinearMap.comp ((fderiv ℝ u (L.symm x)).comp L.symm.toContinuousLinearMap)) x :=
    L.toContinuousLinearMap.hasFDerivAt.comp x h1
  exact h2.fderiv

private lemma divergence_conj_isometry (L : ℝ³ ≃ₗᵢ[ℝ] ℝ³) {u : ℝ³ → ℝ³}
    (hu : Differentiable ℝ u) (x : ℝ³) :
    ∇⬝ (fun y : ℝ³ => L (u (L.symm y))) x = ∇⬝ u (L.symm x) := by
  unfold divergence
  rw [fderiv_conj_isometry L hu x]
  have hconj : ((L.toContinuousLinearMap.comp ((fderiv ℝ u (L.symm x)).comp
      L.symm.toContinuousLinearMap)) : ℝ³ →ₗ[ℝ] ℝ³) =
      L.toLinearEquiv.conj (fderiv ℝ u (L.symm x) : ℝ³ →ₗ[ℝ] ℝ³) := by
    ext v; rfl
  rw [hconj, LinearMap.trace_conj']

private lemma gradient_comp_isometry (L : ℝ³ ≃ₗᵢ[ℝ] ℝ³) {p : ℝ³ → ℝ}
    (hp : Differentiable ℝ p) (x : ℝ³) :
    gradient (fun y : ℝ³ => p (L.symm y)) x = L (gradient p (L.symm x)) := by
  apply ext_inner_right ℝ
  intro h
  have h1 : fderiv ℝ (fun y : ℝ³ => p (L.symm y)) x =
      (fderiv ℝ p (L.symm x)).comp L.symm.toContinuousLinearMap :=
    ((hp (L.symm x)).hasFDerivAt.comp x L.symm.toContinuousLinearMap.hasFDerivAt).fderiv
  have hlhs : ⟪gradient (fun y : ℝ³ => p (L.symm y)) x, h⟫ =
      fderiv ℝ (fun y : ℝ³ => p (L.symm y)) x h := by
    unfold gradient
    exact InnerProductSpace.toDual_symm_apply
  have hrhs : ⟪gradient p (L.symm x), L.symm h⟫ = fderiv ℝ p (L.symm x) (L.symm h) := by
    unfold gradient
    exact InnerProductSpace.toDual_symm_apply
  rw [hlhs, h1, ContinuousLinearMap.comp_apply]
  change fderiv ℝ p (L.symm x) (L.symm h) = ⟪L (gradient p (L.symm x)), h⟫
  rw [← hrhs, ← L.inner_map_map (gradient p (L.symm x)) (L.symm h), L.apply_symm_apply]

private lemma laplacian_conj_isometry (L : ℝ³ ≃ₗᵢ[ℝ] ℝ³) {u : ℝ³ → ℝ³}
    (hu : ContDiff ℝ ∞ u) (x : ℝ³) :
    Δ (fun y : ℝ³ => L (u (L.symm y))) x = L (Δ u (L.symm x)) := by
  have hudiff : Differentiable ℝ u := (contDiff_infty.mp hu 1).differentiable (by norm_num)
  have hfdiff : Differentiable ℝ (fderiv ℝ u) :=
    (hu.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).differentiable (by norm_num)
  let Cconj : (ℝ³ →L[ℝ] ℝ³) →L[ℝ] (ℝ³ →L[ℝ] ℝ³) :=
    (ContinuousLinearMap.compL ℝ ℝ³ ℝ³ ℝ³ L.toContinuousLinearMap).comp
      ((ContinuousLinearMap.compL ℝ ℝ³ ℝ³ ℝ³).flip L.symm.toContinuousLinearMap)
  have hfd_fun : fderiv ℝ (fun y : ℝ³ => L (u (L.symm y))) =
      fun y : ℝ³ => Cconj (fderiv ℝ u (L.symm y)) := by
    funext y
    exact fderiv_conj_isometry L hudiff y
  have hfd2 : fderiv ℝ (fderiv ℝ (fun y : ℝ³ => L (u (L.symm y)))) x =
      Cconj.comp ((fderiv ℝ (fderiv ℝ u) (L.symm x)).comp L.symm.toContinuousLinearMap) := by
    rw [hfd_fun]
    have h1 : HasFDerivAt (fun y : ℝ³ => fderiv ℝ u (L.symm y))
        ((fderiv ℝ (fderiv ℝ u) (L.symm x)).comp L.symm.toContinuousLinearMap) x :=
      (hfdiff (L.symm x)).hasFDerivAt.comp x L.symm.toContinuousLinearMap.hasFDerivAt
    exact (Cconj.hasFDerivAt.comp x h1).fderiv
  simp only [Laplacian.laplacian, tensorIteratedFDerivTwo, bilinearIteratedFDerivTwo,
    InnerProductSpace.canonicalCovariantTensor, map_sum, TensorProduct.lift.tmul,
    ContinuousLinearMap.toLinearMap₁₂_apply]
  rw [hfd2]
  set e := stdOrthonormalBasis ℝ ℝ³
  set B := fderiv ℝ (fderiv ℝ u) (L.symm x)
  have hterm : ∀ i, (Cconj.comp (B.comp L.symm.toContinuousLinearMap)) (e i) (e i) =
      L (B (L.symm (e i)) (L.symm (e i))) := fun _ => rfl
  have hsum_eq : ∑ i, (Cconj.comp (B.comp L.symm.toContinuousLinearMap)) (e i) (e i) =
      L (∑ i, B (L.symm (e i)) (L.symm (e i))) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => hterm i
  change ∑ i, (Cconj.comp (B.comp L.symm.toContinuousLinearMap)) (e i) (e i) =
      ∑ i, L (B (e i) (e i))
  rw [hsum_eq, ← map_sum]
  congr 1
  have hexp : ∀ i, B (L.symm (e i)) (L.symm (e i)) =
      ∑ j, ∑ k, (⟪e j, L.symm (e i)⟫ * ⟪e k, L.symm (e i)⟫) • B (e j) (e k) := fun i => by
    have hrep : L.symm (e i) = ∑ j, ⟪e j, L.symm (e i)⟫ • e j := by
      simpa [e.repr_apply_apply] using (e.sum_repr' (L.symm (e i))).symm
    conv_lhs => rw [hrep]
    simp only [map_sum, map_smul, sum_apply, smul_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  have hinner : ∀ k, ∑ i, (⟪e j, L.symm (e i)⟫ * ⟪e k, L.symm (e i)⟫) • B (e j) (e k) =
      (if j = k then (1 : ℝ) else 0) • B (e j) (e k) := fun k => by
    rw [← Finset.sum_smul]
    congr 1
    have htr : ∀ i, ⟪e j, L.symm (e i)⟫ * ⟪e k, L.symm (e i)⟫ =
        ⟪L (e j), e i⟫ * ⟪e i, L (e k)⟫ := fun i => by
      have h1 : ⟪e j, L.symm (e i)⟫ = ⟪L (e j), e i⟫ := by
        rw [← L.inner_map_map (e j) (L.symm (e i)), L.apply_symm_apply]
      have h2 : ⟪e k, L.symm (e i)⟫ = ⟪e i, L (e k)⟫ := by
        rw [← L.inner_map_map (e k) (L.symm (e i)), L.apply_symm_apply, real_inner_comm]
      rw [h1, h2]
    simp_rw [htr]
    rw [e.sum_inner_mul_inner (L (e j)) (L (e k)), L.inner_map_map]
    by_cases hjk : j = k
    · subst hjk; rw [if_pos rfl, real_inner_self_eq_norm_sq, e.orthonormal.1 j, one_pow]
    · rw [if_neg hjk, e.orthonormal.2 hjk]
  simp_rw [hinner]
  simp

private lemma norm_iteratedFDeriv_conj_isometry_le (L : ℝ³ ≃ₗᵢ[ℝ] ℝ³) {u : ℝ³ → ℝ³}
    (hu : ContDiff ℝ ∞ u) (m : ℕ) (x : ℝ³) :
    ‖iteratedFDeriv ℝ m (fun y : ℝ³ => L (u (L.symm y))) x‖ ≤
      ‖iteratedFDeriv ℝ m u (L.symm x)‖ := by
  have hcomp_fun : (fun y : ℝ³ => L (u (L.symm y))) =
      L.toContinuousLinearMap ∘ (u ∘ L.symm.toContinuousLinearMap) := rfl
  have hleft := L.toContinuousLinearMap.iteratedFDeriv_comp_left (x := x)
    (f := u ∘ L.symm.toContinuousLinearMap)
    ((hu.comp L.symm.toContinuousLinearMap.contDiff).contDiffAt) (i := m) (WithTop.coe_le_coe.mpr le_top)
  have hright := L.symm.toContinuousLinearMap.iteratedFDeriv_comp_right (f := u) hu x (i := m)
    (WithTop.coe_le_coe.mpr le_top)
  rw [hcomp_fun, hleft, hright]
  have h1 := L.toContinuousLinearMap.norm_compContinuousMultilinearMap_le
    ((iteratedFDeriv ℝ m u (L.symm x)).compContinuousLinearMap fun _ => L.symm.toContinuousLinearMap)
  have h2 := (iteratedFDeriv ℝ m u (L.symm x)).norm_compContinuousLinearMap_le
    (fun _ => L.symm.toContinuousLinearMap)
  have hnL : ‖L.toContinuousLinearMap‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    change ‖L y‖ ≤ 1 * ‖y‖; rw [L.norm_map, one_mul]
  have hnLi : ‖L.symm.toContinuousLinearMap‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by
    change ‖L.symm y‖ ≤ 1 * ‖y‖; rw [L.symm.norm_map, one_mul]
  have hprod : ∏ _ : Fin m, ‖L.symm.toContinuousLinearMap‖ ≤ 1 := by
    calc ∏ _ : Fin m, ‖L.symm.toContinuousLinearMap‖ ≤ ∏ _ : Fin m, (1 : ℝ) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun _ _ => hnLi)
      _ = 1 := by simp
  calc ‖L.toContinuousLinearMap.compContinuousMultilinearMap
        ((iteratedFDeriv ℝ m u (L.symm x)).compContinuousLinearMap fun _ => L.symm.toContinuousLinearMap)‖
      ≤ ‖L.toContinuousLinearMap‖ *
          (‖iteratedFDeriv ℝ m u (L.symm x)‖ * ∏ _ : Fin m, ‖L.symm.toContinuousLinearMap‖) :=
        le_trans h1 (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    _ ≤ 1 * (‖iteratedFDeriv ℝ m u (L.symm x)‖ * 1) :=
        mul_le_mul hnL (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)) (by positivity) zero_le_one
    _ = ‖iteratedFDeriv ℝ m u (L.symm x)‖ := by ring

private lemma initialVelocityConditionDecay_conj_isometry (L : ℝ³ ≃ₗᵢ[ℝ] ℝ³) {u₀ : ℝ³ → ℝ³}
    (hu₀ : InitialVelocityConditionDecay u₀) :
    InitialVelocityConditionDecay (fun x : ℝ³ => L (u₀ (L.symm x))) where
  div_free := fun x => by
    have hd : Differentiable ℝ u₀ := (contDiff_infty.mp hu₀.smooth 1).differentiable (by norm_num)
    rw [divergence_conj_isometry L hd x, hu₀.div_free (L.symm x)]
  smooth := L.toContinuousLinearMap.contDiff.comp (hu₀.smooth.comp L.symm.toContinuousLinearMap.contDiff)
  decay := fun m K => by
    obtain ⟨C, hC⟩ := hu₀.decay m K
    refine ⟨C, fun x => ?_⟩
    calc ‖iteratedFDeriv ℝ m (fun y : ℝ³ => L (u₀ (L.symm y))) x‖
        ≤ ‖iteratedFDeriv ℝ m u₀ (L.symm x)‖ := norm_iteratedFDeriv_conj_isometry_le L hu₀.smooth m x
      _ ≤ C / (1 + ‖L.symm x‖) ^ K := hC (L.symm x)
      _ = C / (1 + ‖x‖) ^ K := by rw [L.symm.norm_map]

/- #### Part 3: Combined Unit-Horizon Axis-Aligned Normalization -/

private lemma normalize_unit_horizon_axis_aligned
    {u₀ : ℝ³ → ℝ³} (hu₀ : InitialVelocityConditionDecay u₀) (hu₀_0 : u₀ 0 ≠ 0)
    {T : ℝ} (hT : 0 < T) {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
    (hsol : (∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
        Δ (v · t) x - gradient (p · t) x) ∧
      (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
      ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
      ∀ m : ℕ, ∀ T' < T, ∃ C' : ℝ, ∀ t ∈ Icc 0 T',
        eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C')
    {C : ℝ} (hL3 : ∀ t ∈ Ico 0 T, eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal C) :
    let r : ℝ := Real.sqrt T
    let L : ℝ³ ≃ₗᵢ[ℝ] ℝ³ := axisAlignIsometry (r • u₀ 0) (smul_ne_zero (Real.sqrt_pos.mpr hT).ne' hu₀_0)
    let u₂ : ℝ³ → ℝ³ := fun x => L (r • u₀ (r • L.symm x))
    let v₂ : ℝ³ → ℝ → ℝ³ := fun x t => L (r • v (r • L.symm x) (r ^ 2 * t))
    let p₂ : ℝ³ → ℝ → ℝ := fun x t => r ^ 2 * p (r • L.symm x) (r ^ 2 * t)
    InitialVelocityConditionDecay u₂ ∧ (0 < u₂ 0 0 ∧ u₂ 0 1 = 0 ∧ u₂ 0 2 = 0) ∧
      ((∀ x, ∀ t ∈ Ico 0 1, derivWithin (v₂ x ·) (Ici 0) t + fderiv ℝ (v₂ · t) x (v₂ x t) =
          Δ (v₂ · t) x - gradient (p₂ · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 1, ∇⬝ (v₂ · t) x = 0) ∧ (∀ x, v₂ x 0 = u₂ x) ∧
        ContDiffOn ℝ ∞ (↿v₂) (univ ×ˢ Ico 0 1) ∧ ContDiffOn ℝ ∞ (↿p₂) (univ ×ˢ Ico 0 1) ∧
        ∀ m : ℕ, ∀ T' < (1 : ℝ), ∃ C' : ℝ, ∀ t ∈ Icc 0 T',
          eLpNorm (iteratedFDeriv ℝ m (v₂ · t)) 2 volume ≤ ENNReal.ofReal C') ∧
      (∀ t ∈ Ico 0 1, eLpNorm (v₂ · t) 3 volume ≤ ENNReal.ofReal C) ∧
      (∀ M : ℝ, (∀ x, ∀ t ∈ Ico 0 1, ‖v₂ x t‖ ≤ M) →
        ∃ M₀ : ℝ, ∀ x, ∀ t ∈ Ico 0 T, ‖v x t‖ ≤ M₀) := by
  intro r L u₂ v₂ p₂
  have hr : 0 < r := Real.sqrt_pos.mpr hT
  have hr2 : r ^ 2 = T := Real.sq_sqrt hT.le
  let Sr : ℝ³ →L[ℝ] ℝ³ := r • ContinuousLinearMap.id ℝ ℝ³
  let u₁ : ℝ³ → ℝ³ := fun x => r • u₀ (r • x)
  let v₁ : ℝ³ → ℝ → ℝ³ := fun x t => r • v (r • x) (r ^ 2 * t)
  let p₁ : ℝ³ → ℝ → ℝ := fun x t => r ^ 2 * p (r • x) (r ^ 2 * t)
  have hu₁ : InitialVelocityConditionDecay u₁ := initialVelocityConditionDecay_scale hu₀ hr
  have hu₂ : InitialVelocityConditionDecay u₂ := initialVelocityConditionDecay_conj_isometry L hu₁
  have hu₂_ax : 0 < u₂ 0 0 ∧ u₂ 0 1 = 0 ∧ u₂ 0 2 = 0 := by
    have heq : u₂ 0 = L (r • u₀ 0) := by dsimp only [u₂]; rw [map_zero, smul_zero]
    rw [heq]
    exact axisAlignIsometry_coords (r • u₀ 0) (smul_ne_zero hr.ne' hu₀_0)
  have hv_slice : ∀ t ∈ Ico 0 T, ContDiff ℝ ∞ (fun y : ℝ³ => v y t) := fun t ht =>
    contDiffOn_univ.mp (hsol.2.2.2.1.comp ((contDiff_id.prodMk contDiff_const).contDiffOn (s := univ))
      fun y _ => ⟨trivial, ht⟩)
  have hp_slice : ∀ t ∈ Ico 0 T, ContDiff ℝ ∞ (fun y : ℝ³ => p y t) := fun t ht =>
    contDiffOn_univ.mp (hsol.2.2.2.2.1.comp ((contDiff_id.prodMk contDiff_const).contDiffOn (s := univ))
      fun y _ => ⟨trivial, ht⟩)
  have hv1_slice : ∀ t ∈ Ico 0 1, ContDiff ℝ ∞ (fun y : ℝ³ => v₁ y t) := fun t ht => by
    have hts : r ^ 2 * t ∈ Ico 0 T := ⟨mul_nonneg (sq_nonneg r) ht.1, by rw [← hr2]; nlinarith [ht.2, sq_pos_of_pos hr]⟩
    exact Sr.contDiff.comp ((hv_slice _ hts).comp Sr.contDiff)
  have hp1_slice : ∀ t ∈ Ico 0 1, ContDiff ℝ ∞ (fun y : ℝ³ => p₁ y t) := fun t ht => by
    have hts : r ^ 2 * t ∈ Ico 0 T := ⟨mul_nonneg (sq_nonneg r) ht.1, by rw [← hr2]; nlinarith [ht.2, sq_pos_of_pos hr]⟩
    exact contDiff_const.mul ((hp_slice _ hts).comp Sr.contDiff)
  refine ⟨hu₂, hu₂_ax, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- PDE on `univ ×ˢ Ico 0 1`:
    intro x t ht
    have hts : r ^ 2 * t ∈ Ico 0 T := ⟨mul_nonneg (sq_nonneg r) ht.1, by rw [← hr2]; nlinarith [ht.2, sq_pos_of_pos hr]⟩
    have hv_t_diff : Differentiable ℝ (fun y : ℝ³ => v y (r ^ 2 * t)) :=
      (contDiff_infty.mp (hv_slice _ hts) 1).differentiable (by norm_num)
    have hp_t_diff : Differentiable ℝ (fun y : ℝ³ => p y (r ^ 2 * t)) :=
      (contDiff_infty.mp (hp_slice _ hts) 1).differentiable (by norm_num)
    have hv1_t_diff : Differentiable ℝ (fun y : ℝ³ => v₁ y t) :=
      (contDiff_infty.mp (hv1_slice t ht) 1).differentiable (by norm_num)
    have hp1_t_diff : Differentiable ℝ (fun y : ℝ³ => p₁ y t) :=
      (contDiff_infty.mp (hp1_slice t ht) 1).differentiable (by norm_num)
    have htime_g : ContDiffOn ℝ ∞ (fun s : ℝ => v (r • L.symm x) s) (Ico 0 T) :=
      hsol.2.2.2.1.comp ((contDiff_const.prodMk contDiff_id).contDiffOn (s := Ico 0 T))
        fun s hs => ⟨trivial, hs⟩
    have hdt : derivWithin (fun s : ℝ => v₂ x s) (Ici 0) t =
        L ((r ^ 3) • derivWithin (fun s : ℝ => v (r • L.symm x) s) (Ici 0) (r ^ 2 * t)) := by
      have hdiff1 : DifferentiableWithinAt ℝ (fun s : ℝ => v₁ (L.symm x) s) (Ici 0) t := by
        have hcomp : ContDiffOn ℝ ∞ (fun s : ℝ => v₁ (L.symm x) s) (Ico 0 1) :=
          Sr.contDiff.comp_contDiffOn
            (htime_g.comp (contDiff_const.mul contDiff_id).contDiffOn fun s hs =>
              ⟨mul_nonneg (sq_nonneg r) hs.1, by rw [← hr2]; nlinarith [hs.2, sq_pos_of_pos hr]⟩)
        have h1 : DifferentiableWithinAt ℝ (fun s : ℝ => v₁ (L.symm x) s) (Ico 0 1) t :=
          (hcomp t ht).differentiableWithinAt (by simp)
        have hnhds : Ico 0 1 ∈ 𝓝[Ici 0] t :=
          Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds ht.2)))
            fun s hs => ⟨hs.1, hs.2⟩
        exact h1.mono_of_mem_nhdsWithin hnhds
      have hlin := L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hdiff1.hasDerivWithinAt
      have hder := hlin.derivWithin (uniqueDiffOn_Ici 0 t ht.1)
      change derivWithin (L.toContinuousLinearMap ∘ fun s : ℝ => v₁ (L.symm x) s) (Ici 0) t = _
      rw [hder]
      change L (derivWithin (fun s : ℝ => r • v (r • L.symm x) (r ^ 2 * s)) (Ici 0) t) = _
      rw [derivWithin_scale_time hr ht hr2 htime_g]
    have hadv : fderiv ℝ (fun y : ℝ³ => v₂ y t) x (v₂ x t) =
        L ((r ^ 3) • fderiv ℝ (fun y : ℝ³ => v y (r ^ 2 * t)) (r • L.symm x) (v (r • L.symm x) (r ^ 2 * t))) := by
      change fderiv ℝ (fun y : ℝ³ => L (v₁ (L.symm y) t)) x (L (v₁ (L.symm x) t)) = _
      rw [fderiv_conj_isometry L hv1_t_diff x]
      change L (fderiv ℝ (fun y : ℝ³ => v₁ y t) (L.symm x) (L.symm (L (v₁ (L.symm x) t)))) = _
      rw [L.symm_apply_apply]
      dsimp only [v₁]
      congr 1
      rw [fderiv_scale_vec hv_t_diff r (L.symm x), smul_apply, map_smul, smul_smul,
        show r ^ 2 * r = r ^ 3 by ring]
    have hlap : Δ (fun y : ℝ³ => v₂ y t) x =
        L ((r ^ 3) • Δ (fun y : ℝ³ => v y (r ^ 2 * t)) (r • L.symm x)) := by
      change Δ (fun y : ℝ³ => L (v₁ (L.symm y) t)) x = _
      rw [laplacian_conj_isometry L (hv1_slice t ht) x]
      dsimp only [v₁]
      rw [laplacian_scale (hv_slice _ hts) r (L.symm x)]
    have hgrad : gradient (fun y : ℝ³ => p₂ y t) x =
        L ((r ^ 3) • gradient (fun y : ℝ³ => p y (r ^ 2 * t)) (r • L.symm x)) := by
      change gradient (fun y : ℝ³ => p₁ (L.symm y) t) x = _
      rw [gradient_comp_isometry L hp1_t_diff x]
      dsimp only [p₁]
      rw [gradient_scale hp_t_diff r (L.symm x)]
    rw [hdt, hadv, hlap, hgrad, ← map_add, ← map_sub, ← smul_add, ← smul_sub,
      hsol.1 (r • L.symm x) (r ^ 2 * t) hts]
  · -- Incompressibility:
    intro x t ht
    have hts : r ^ 2 * t ∈ Ico 0 T := ⟨mul_nonneg (sq_nonneg r) ht.1, by rw [← hr2]; nlinarith [ht.2, sq_pos_of_pos hr]⟩
    have hv_t_diff : Differentiable ℝ (fun y : ℝ³ => v y (r ^ 2 * t)) :=
      (contDiff_infty.mp (hv_slice _ hts) 1).differentiable (by norm_num)
    have hv1_t_diff : Differentiable ℝ (fun y : ℝ³ => v₁ y t) :=
      (contDiff_infty.mp (hv1_slice t ht) 1).differentiable (by norm_num)
    change ∇⬝ (fun y : ℝ³ => L (v₁ (L.symm y) t)) x = 0
    rw [divergence_conj_isometry L hv1_t_diff x]
    dsimp only [v₁]
    rw [divergence_scale hv_t_diff r (L.symm x), hsol.2.1 (r • L.symm x) (r ^ 2 * t) hts, mul_zero]
  · -- Initial condition:
    intro x; dsimp only [v₂, u₂]; rw [mul_zero, hsol.2.2.1]
  · -- Smoothness of `v₂`:
    have hmap : ContDiffOn ℝ ∞ (fun q : ℝ³ × ℝ => (r • L.symm q.1, r ^ 2 * q.2)) (univ ×ˢ Ico 0 1) :=
      ((Sr.contDiff.comp (L.symm.toContinuousLinearMap.contDiff.comp contDiff_fst)).prodMk
        (contDiff_const.mul contDiff_snd)).contDiffOn
    have hcomp : ContDiffOn ℝ ∞ (fun q : ℝ³ × ℝ => v (r • L.symm q.1) (r ^ 2 * q.2)) (univ ×ˢ Ico 0 1) :=
      hsol.2.2.2.1.comp hmap fun q hq =>
        ⟨trivial, mul_nonneg (sq_nonneg r) hq.2.1, by rw [← hr2]; nlinarith [hq.2.2, sq_pos_of_pos hr]⟩
    exact L.toContinuousLinearMap.contDiff.comp_contDiffOn (Sr.contDiff.comp_contDiffOn hcomp)
  · -- Smoothness of `p₂`:
    have hmap : ContDiffOn ℝ ∞ (fun q : ℝ³ × ℝ => (r • L.symm q.1, r ^ 2 * q.2)) (univ ×ˢ Ico 0 1) :=
      ((Sr.contDiff.comp (L.symm.toContinuousLinearMap.contDiff.comp contDiff_fst)).prodMk
        (contDiff_const.mul contDiff_snd)).contDiffOn
    have hcomp : ContDiffOn ℝ ∞ (fun q : ℝ³ × ℝ => p (r • L.symm q.1) (r ^ 2 * q.2)) (univ ×ˢ Ico 0 1) :=
      hsol.2.2.2.2.1.comp hmap fun q hq =>
        ⟨trivial, mul_nonneg (sq_nonneg r) hq.2.1, by rw [← hr2]; nlinarith [hq.2.2, sq_pos_of_pos hr]⟩
    exact contDiffOn_const.mul hcomp
  · -- `H^m` bounds on `Icc 0 T'` for `T' < 1`:
    intro m T' hT'
    have hT's : r ^ 2 * T' < T := by rw [← hr2]; nlinarith [sq_pos_of_pos hr]
    obtain ⟨C', hC'⟩ := hsol.2.2.2.2.2 m (r ^ 2 * T') hT's
    let factor : ℝ := r ^ (m + 1) * (r⁻¹ ^ 3) ^ (1 / 2 : ℝ)
    refine ⟨factor * max C' 0, fun t ht => ?_⟩
    have ht1 : t ∈ Ico 0 1 := ⟨ht.1, lt_of_le_of_lt ht.2 hT'⟩
    have hts_Icc : r ^ 2 * t ∈ Icc 0 (r ^ 2 * T') :=
      ⟨mul_nonneg (sq_nonneg r) ht.1, mul_le_mul_of_nonneg_left ht.2 (sq_nonneg r)⟩
    have hts_Ico : r ^ 2 * t ∈ Ico 0 T :=
      ⟨hts_Icc.1, lt_of_le_of_lt hts_Icc.2 hT's⟩
    have hstep1 : eLpNorm (iteratedFDeriv ℝ m (fun y : ℝ³ => v₂ y t)) 2 volume ≤
        eLpNorm (fun y : ℝ³ => iteratedFDeriv ℝ m (fun z : ℝ³ => v₁ z t) (L.symm y)) 2 volume :=
      eLpNorm_mono_enorm fun y => by
        rw [enorm_le_iff_norm_le]
        exact norm_iteratedFDeriv_conj_isometry_le L (hv1_slice t ht1) m y
    have hmeas1 : AEStronglyMeasurable (iteratedFDeriv ℝ m (fun z : ℝ³ => v₁ z t)) volume :=
      ((contDiff_infty.mp (hv1_slice t ht1) m).continuous_iteratedFDeriv le_rfl).aestronglyMeasurable
    have hstep2 : eLpNorm (fun y : ℝ³ => iteratedFDeriv ℝ m (fun z : ℝ³ => v₁ z t) (L.symm y)) 2 volume =
        eLpNorm (iteratedFDeriv ℝ m (fun z : ℝ³ => v₁ z t)) 2 volume :=
      eLpNorm_comp_measurePreserving hmeas1 L.symm.measurePreserving
    have hstep3 : eLpNorm (iteratedFDeriv ℝ m (fun z : ℝ³ => v₁ z t)) 2 volume ≤
        eLpNorm (fun z : ℝ³ => r ^ (m + 1) • iteratedFDeriv ℝ m (fun w : ℝ³ => v w (r ^ 2 * t)) (r • z)) 2 volume :=
      eLpNorm_mono_enorm fun z => by
        rw [enorm_le_iff_norm_le, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hr (m + 1))]
        exact norm_iteratedFDeriv_scale_le (hv_slice _ hts_Ico) hr m z
    have hmeas0 : AEStronglyMeasurable (iteratedFDeriv ℝ m (fun w : ℝ³ => v w (r ^ 2 * t))) volume :=
      ((contDiff_infty.mp (hv_slice _ hts_Ico) m).continuous_iteratedFDeriv le_rfl).aestronglyMeasurable
    have hstep4 : eLpNorm (fun z : ℝ³ => r ^ (m + 1) • iteratedFDeriv ℝ m (fun w : ℝ³ => v w (r ^ 2 * t)) (r • z)) 2 volume =
        ENNReal.ofReal factor * eLpNorm (iteratedFDeriv ℝ m (fun w : ℝ³ => v w (r ^ 2 * t))) 2 volume := by
      change eLpNorm (r ^ (m + 1) • fun z : ℝ³ => iteratedFDeriv ℝ m (fun w : ℝ³ => v w (r ^ 2 * t)) (r • z)) 2 volume = _
      rw [eLpNorm_const_smul, eLpNorm_comp_smul_r3 hmeas0 hr 2]
      have hpow : (1 / (2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by
        rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
      rw [hpow, ENNReal.ofReal_rpow_of_pos (pow_pos (inv_pos.mpr hr) 3), ← mul_assoc,
        Real.enorm_eq_ofReal (pow_pos hr (m + 1)).le, ← ENNReal.ofReal_mul (pow_pos hr (m + 1)).le]
    have hC'_le : eLpNorm (iteratedFDeriv ℝ m (fun w : ℝ³ => v w (r ^ 2 * t))) 2 volume ≤
        ENNReal.ofReal (max C' 0) :=
      le_trans (hC' (r ^ 2 * t) hts_Icc) (ENNReal.ofReal_le_ofReal (le_max_left C' 0))
    calc eLpNorm (iteratedFDeriv ℝ m (fun y : ℝ³ => v₂ y t)) 2 volume
        ≤ ENNReal.ofReal factor * eLpNorm (iteratedFDeriv ℝ m (fun w : ℝ³ => v w (r ^ 2 * t))) 2 volume :=
          le_trans hstep1 (by rw [hstep2]; exact le_trans hstep3 (le_of_eq hstep4))
      _ ≤ ENNReal.ofReal factor * ENNReal.ofReal (max C' 0) :=
          mul_le_mul_right hC'_le _
      _ = ENNReal.ofReal (factor * max C' 0) :=
          (ENNReal.ofReal_mul (by positivity)).symm
  · -- Exact critical `L³` norm bound `C`:
    intro t ht
    have hts : r ^ 2 * t ∈ Ico 0 T := ⟨mul_nonneg (sq_nonneg r) ht.1, by rw [← hr2]; nlinarith [ht.2, sq_pos_of_pos hr]⟩
    have hcont1 : Continuous (fun y : ℝ³ => v₁ y t) := (hv1_slice t ht).continuous
    have hcont0 : Continuous (fun y : ℝ³ => v y (r ^ 2 * t)) := (hv_slice _ hts).continuous
    have h1 : eLpNorm (fun y : ℝ³ => v₂ y t) 3 volume =
        eLpNorm ((fun y : ℝ³ => v₁ y t) ∘ L.symm) 3 volume := by
      refine le_antisymm (eLpNorm_mono_enorm fun y => ?_) (eLpNorm_mono_enorm fun y => ?_)
      · rw [enorm_le_iff_norm_le]; change ‖L (v₁ (L.symm y) t)‖ ≤ _; rw [L.norm_map]; exact le_rfl
      · rw [enorm_le_iff_norm_le]; change _ ≤ ‖L (v₁ (L.symm y) t)‖; rw [L.norm_map]; exact le_rfl
    rw [h1, eLpNorm_comp_measurePreserving hcont1.aestronglyMeasurable L.symm.measurePreserving]
    dsimp only [v₁]
    rw [eLpNorm_scale_three hcont0 hr]
    exact hL3 (r ^ 2 * t) hts
  · -- Conclusion pullback:
    intro M hM
    refine ⟨M / r, fun x t ht => ?_⟩
    have ht' : t / T ∈ Ico 0 1 := ⟨div_nonneg ht.1 hT.le, (div_lt_one hT).mpr ht.2⟩
    have hbound := hM (L (r⁻¹ • x)) (t / T) ht'
    dsimp only [v₂] at hbound
    rw [L.norm_map, L.symm_apply_apply, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, hr2,
      mul_div_cancel₀ t hT.ne', norm_smul, Real.norm_eq_abs, abs_of_pos hr] at hbound
    exact (le_div_iff₀ hr).mpr (by linarith)

/-- Unit-horizon (`T = 1`) axis-aligned (`0 < u₀ 0 0 ∧ u₀ 0 1 = 0 ∧ u₀ 0 2 = 0`) regularity
criterion for very small critical `L³` bound (`0 < C ≤ 1 / 2`). -/
def H1 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →
    0 < u₀ 0 0 ∧ u₀ 0 1 = 0 ∧ u₀ 0 2 = 0 →
    ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 1, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 1, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 1) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 1) ∧
        ∀ m : ℕ, ∀ T' < (1 : ℝ), ∃ C : ℝ, ∀ t ∈ Icc 0 T',
          eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) →
      (∃ C : ℝ, 0 < C ∧ C ≤ 1 / 2 ∧ ∀ t ∈ Ico 0 1, eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal C) →
      ∃ M : ℝ, ∀ x, ∀ t ∈ Ico 0 1, ‖v x t‖ ≤ M

/-- Unit-horizon (`T = 1`) axis-aligned (`0 < u₀ 0 0 ∧ u₀ 0 1 = 0 ∧ u₀ 0 2 = 0`) regularity
criterion for intermediate small critical `L³` bound (`1 / 2 < C ≤ 1`). -/
def H2 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →
    0 < u₀ 0 0 ∧ u₀ 0 1 = 0 ∧ u₀ 0 2 = 0 →
    ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 1, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 1, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 1) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 1) ∧
        ∀ m : ℕ, ∀ T' < (1 : ℝ), ∃ C : ℝ, ∀ t ∈ Icc 0 T',
          eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) →
      (∃ C : ℝ, 1 / 2 < C ∧ C ≤ 1 ∧ ∀ t ∈ Ico 0 1, eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal C) →
      ∃ M : ℝ, ∀ x, ∀ t ∈ Ico 0 1, ‖v x t‖ ≤ M

/-- Main reduction theorem: unit-horizon axis-aligned regularity for `0 < C ≤ 1 / 2` (`H1`) and
`1 / 2 < C ≤ 1` (`H2`) implies the full `1 < T`, `0 < C ≤ 1` regularity criterion. -/
theorem main : H1 → H2 →
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h₁ h₂ u₀ hu₀ hu₀_0 T hT _ v p hsol ⟨C, hC0, hC1, hL3⟩
  obtain ⟨hu₂, hu₂_ax, hsol₂, hL3₂, hpull⟩ :=
    normalize_unit_horizon_axis_aligned hu₀ hu₀_0 hT hsol hL3
  by_cases hChalf : C ≤ 1 / 2
  · obtain ⟨M, hM⟩ := h₁ _ hu₂ hu₂_ax _ _ hsol₂ ⟨C, hC0, hChalf, hL3₂⟩
    exact hpull M hM
  · push Not at hChalf
    obtain ⟨M, hM⟩ := h₂ _ hu₂ hu₂_ax _ _ hsol₂ ⟨C, hChalf, hC1, hL3₂⟩
    exact hpull M hM

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H1_R1_H2_R1_H2_R1
