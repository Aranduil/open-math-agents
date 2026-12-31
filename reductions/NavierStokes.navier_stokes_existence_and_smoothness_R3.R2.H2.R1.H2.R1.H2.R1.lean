-- Reduction R1 for Millennium Navier-Stokes Existence & Smoothness in R^3
-- (NavierStokes.navier_stokes_existence_and_smoothness_R3.R2.H2.R1.H2.R1.H2.R1).
--
-- Proves unconditionally:
--   1. Zero-energy closure (M = 0): if the L^2 energy bound vanishes, continuity forces
--      v(y, s) = 0 everywhere on [0, T], so the occupation measure vanishes identically.
--   2. Exact parabolic viscosity normalization (any nu > 0 reduced to unit viscosity nu = 1):
--      with k = max 1 (ceil (1 / nu)), alpha = 1 / k, beta = alpha^2 / nu <= 1,
--      gamma = alpha / nu, and phi(N') = k * (N' + 1) - 1, rescaling
--        v_tilde(x, t) = gamma • v(alpha • x, beta * t),
--        p_tilde(x, t) = gamma^2 • p(alpha • x, beta * t),
--        u0_tilde(x) = gamma • u0(alpha • x)
--      preserves smoothness, Schwartz decay, incompressibility, exact ball-averaged
--      convection at radius 1 / (N' + 1), finite L^2 energy bound M' = gamma^2 * k^3 * M,
--      and transforms the mollified Navier-Stokes PDE to unit viscosity nu = 1, while
--      pulling back the quantitative occupation bound cleanly across nu <= 1 and nu > 1.
-- Splits the normalized unit-viscosity problem (nu = 1, 0 < M < top) into two energy regimes:
--   H1: Small-energy regime (0 < M <= 1),
--   H2: Large-energy regime (1 < M < top).
--
-- Author: Xavier Butler (with AI research assistance).

import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R2_H2_R1_H2_R1

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R2_H2_R1_H2_R1_H2_R1

open NavierStokes OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R2
open Set Filter Topology MeasureTheory Metric InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian RealInnerProductSpace ENNReal Pointwise

section Helpers

private lemma finrank_R3 : Module.finrank ℝ ℝ³ = 3 :=
  finrank_euclideanSpace_fin

private lemma contDiff_space {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ³ → ℝ → F} (hf : ContDiff ℝ ∞ (↿f)) (t : ℝ) :
    ContDiff ℝ ∞ (f · t) :=
  hf.comp (contDiff_id.prodMk contDiff_const)

private lemma contDiff_time {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ³ → ℝ → F} (hf : ContDiff ℝ ∞ (↿f)) (x : ℝ³) :
    ContDiff ℝ ∞ (f x ·) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

private lemma zero_of_lintegral_sq_eq_zero {f : ℝ³ → ℝ³} (hcont : Continuous f)
    (hint : (∫⁻ x : ℝ³, ENNReal.ofReal (‖f x‖ ^ 2)) = 0) : ∀ x : ℝ³, f x = 0 := by
  have hmeas : Measurable (fun x : ℝ³ => ENNReal.ofReal (‖f x‖ ^ 2)) :=
    (hcont.norm.pow 2).measurable.ennreal_ofReal
  have hae : (fun x : ℝ³ => ENNReal.ofReal (‖f x‖ ^ 2)) =ᵐ[volume] 0 :=
    (lintegral_eq_zero_iff hmeas).mp hint
  intro x
  by_contra hne
  have hpos : 0 < ‖f x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hopen : IsOpen {y : ℝ³ | 0 < ‖f y‖ ^ 2} :=
    isOpen_lt continuous_const (hcont.norm.pow 2)
  have hmem : x ∈ {y : ℝ³ | 0 < ‖f y‖ ^ 2} := hpos
  have hvol_pos : 0 < volume {y : ℝ³ | 0 < ‖f y‖ ^ 2} :=
    hopen.measure_pos volume ⟨x, hmem⟩
  have hsub : {y : ℝ³ | 0 < ‖f y‖ ^ 2} ⊆ {y : ℝ³ | ENNReal.ofReal (‖f y‖ ^ 2) ≠ 0} := by
    intro y hy
    exact (ENNReal.ofReal_pos.mpr hy).ne'
  have hzero : volume {y : ℝ³ | ENNReal.ofReal (‖f y‖ ^ 2) ≠ 0} = 0 :=
    ae_iff.mp hae
  have hle : volume {y : ℝ³ | 0 < ‖f y‖ ^ 2} ≤ 0 := hzero ▸ measure_mono hsub
  exact not_lt_of_ge hle hvol_pos

private lemma zero_energy_case (ν : ℝ) (u₀ : ℝ³ → ℝ³) :
    ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧
    ∀ T : ℝ, 0 < T → ∀ ε L : ℝ, 0 < ε → 0 < L →
    ∃ U : ℝ, L ≤ U ∧ ∀ᶠ (N : ℕ) in l,
    ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      (ContDiff ℝ ∞ (↿v) ∧ ContDiff ℝ ∞ (↿p) ∧
       (∀ x, v x 0 = u₀ x) ∧ (∀ t ∈ Icc 0 (N : ℝ), p 0 t = 0) ∧
       (∀ t ∈ Icc 0 (N : ℝ), (∫⁻ x, ENNReal.ofReal (‖v x t‖ ^ 2)) ≤ 0) ∧
       (∀ x, ∀ t ∈ Icc 0 (N : ℝ), ∇⬝ (v · t) x = 0) ∧
       (∀ x, ∀ t ∈ Icc 0 (N : ℝ),
         derivWithin (v x ·) (Ici 0) t +
           fderiv ℝ (v · t) x (⨍ y in ball x (1 / ((N : ℝ) + 1)), v y t) =
             ν • Δ (v · t) x - gradient (p · t) x)) →
    ∃ R ∈ Icc L U, ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ (x c : ℝ³), ‖c‖ = R →
      ENNReal.ofReal (R ^ 5) *
        (∫⁻ s in Icc 0 T, volume (ball x (δ ^ 2 / (16 * R)) ∩
          {y | ‖v y s - c‖ < δ * R})) < ENNReal.ofReal (ε * δ ^ 10) := by
  refine ⟨atTop, inferInstance, le_rfl, fun T hT ε L hε hL => ?_⟩
  refine ⟨L, le_rfl, ?_⟩
  filter_upwards [eventually_ge_atTop ⌈T⌉₊] with N hN v p hvp
  obtain ⟨hv_sm, _, _, _, hv_en, _, _⟩ := hvp
  have hTN : T ≤ (N : ℝ) := (Nat.le_ceil T).trans (by exact_mod_cast hN)
  refine ⟨L, ⟨le_rfl, le_rfl⟩, (1 : ℝ) / 2, ⟨by norm_num, by norm_num⟩, fun x c hc => ?_⟩
  have hv_zero : ∀ s ∈ Icc 0 T, ∀ y : ℝ³, v y s = 0 := by
    intro s hs
    have hsN : s ∈ Icc 0 (N : ℝ) := ⟨hs.1, hs.2.trans hTN⟩
    have hint0 : (∫⁻ y : ℝ³, ENNReal.ofReal (‖v y s‖ ^ 2)) = 0 :=
      le_antisymm (hv_en s hsN) bot_le
    exact zero_of_lintegral_sq_eq_zero (contDiff_space hv_sm s).continuous hint0
  have hint_empty : (∫⁻ s in Icc 0 T, volume (ball x (((1 : ℝ) / 2) ^ 2 / (16 * L)) ∩
      {y | ‖v y s - c‖ < ((1 : ℝ) / 2) * L})) = 0 := by
    have hcongr : ∀ s ∈ Icc 0 T,
        volume (ball x (((1 : ℝ) / 2) ^ 2 / (16 * L)) ∩
          {y | ‖v y s - c‖ < ((1 : ℝ) / 2) * L}) = 0 := by
      intro s hs
      have hempty : ball x (((1 : ℝ) / 2) ^ 2 / (16 * L)) ∩
          {y | ‖v y s - c‖ < ((1 : ℝ) / 2) * L} = ∅ := by
        ext y
        simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
        intro _
        rw [hv_zero s hs y, zero_sub, norm_neg, hc]
        linarith
      rw [hempty, measure_empty]
    calc (∫⁻ s in Icc 0 T, volume (ball x (((1 : ℝ) / 2) ^ 2 / (16 * L)) ∩
            {y | ‖v y s - c‖ < ((1 : ℝ) / 2) * L}))
        = ∫⁻ _ in Icc 0 T, (0 : ℝ≥0∞) := setLIntegral_congr_fun measurableSet_Icc hcongr
      _ = 0 := by simp
  rw [hint_empty, mul_zero]
  exact ENNReal.ofReal_pos.mpr (by positivity)

private lemma initialVelocityConditionDecay_rescale {u₀ : ℝ³ → ℝ³}
    (hu₀ : InitialVelocityConditionDecay u₀) {α γ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hγ : 0 < γ) :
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
    rw [htr]
    have hdiv0 : (fderiv ℝ u₀ (α • x)).trace ℝ ℝ³ = 0 := hu₀.div_free (α • x)
    rw [hdiv0, mul_zero, mul_zero]
  · intro m K
    let K' : ℝ := max K 0
    have hK'0 : 0 ≤ K' := le_max_right K 0
    have hKK' : K ≤ K' := le_max_left K 0
    obtain ⟨C₀, hC₀⟩ := hu₀.decay m K'
    refine ⟨max C₀ 0 * γ * α ^ m * α ^ (-K'), fun x => ?_⟩
    have h1 : iteratedFDeriv ℝ m (fun y : ℝ³ => γ • u₀ (α • y)) x =
        γ • (α ^ m • iteratedFDeriv ℝ m u₀ (α • x)) := by
      rw [iteratedFDeriv_const_smul_apply' (hcd_comp.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
      have hcomp := congrFun (iteratedFDeriv_comp_const_smul (i := m) (f := u₀) α
        (hu₀.smooth.of_le (WithTop.coe_le_coe.mpr le_top))) x
      rw [hcomp]
    rw [h1, norm_smul, norm_smul, Real.norm_of_nonneg (le_of_lt hγ),
      Real.norm_of_nonneg (pow_nonneg (le_of_lt hα) m)]
    have hdec := hC₀ (α • x)
    have hC0_le : C₀ ≤ max C₀ 0 := le_max_left C₀ 0
    have h1x_pos : 0 < 1 + ‖x‖ := by positivity
    have h1x_ge1 : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
    have h1ax_pos : 0 < 1 + ‖α • x‖ := by positivity
    have hax_ge : α * (1 + ‖x‖) ≤ 1 + ‖α • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt hα)]
      nlinarith
    have hpow_le : α ^ K' * (1 + ‖x‖) ^ K' ≤ (1 + ‖α • x‖) ^ K' := by
      rw [← Real.mul_rpow (le_of_lt hα) (le_of_lt h1x_pos)]
      exact Real.rpow_le_rpow (by positivity) hax_ge hK'0
    have hpow_K : (1 + ‖x‖) ^ K ≤ (1 + ‖x‖) ^ K' :=
      Real.rpow_le_rpow_of_exponent_le h1x_ge1 hKK'
    have hpow_comb : α ^ K' * (1 + ‖x‖) ^ K ≤ (1 + ‖α • x‖) ^ K' :=
      (mul_le_mul_of_nonneg_left hpow_K (Real.rpow_nonneg (le_of_lt hα) K')).trans hpow_le
    have hinv_le : 1 / (1 + ‖α • x‖) ^ K' ≤ α ^ (-K') / (1 + ‖x‖) ^ K := by
      have heq : α ^ (-K') / (1 + ‖x‖) ^ K = 1 / (α ^ K' * (1 + ‖x‖) ^ K) := by
        rw [Real.rpow_neg (le_of_lt hα)]
        ring
      rw [heq]
      exact one_div_le_one_div_of_le (by positivity) hpow_comb
    have hdec' : ‖iteratedFDeriv ℝ m u₀ (α • x)‖ ≤ max C₀ 0 * (α ^ (-K') / (1 + ‖x‖) ^ K) := by
      calc ‖iteratedFDeriv ℝ m u₀ (α • x)‖
          ≤ C₀ / (1 + ‖α • x‖) ^ K' := hdec
        _ ≤ max C₀ 0 / (1 + ‖α • x‖) ^ K' :=
            div_le_div_of_nonneg_right hC0_le (Real.rpow_nonneg (le_of_lt h1ax_pos) K')
        _ = max C₀ 0 * (1 / (1 + ‖α • x‖) ^ K') := by ring
        _ ≤ max C₀ 0 * (α ^ (-K') / (1 + ‖x‖) ^ K) :=
            mul_le_mul_of_nonneg_left hinv_le (le_max_right C₀ 0)
    have hmul_nonneg : 0 ≤ γ * α ^ m := by positivity
    calc γ * (α ^ m * ‖iteratedFDeriv ℝ m u₀ (α • x)‖)
        = (γ * α ^ m) * ‖iteratedFDeriv ℝ m u₀ (α • x)‖ := by ring
      _ ≤ (γ * α ^ m) * (max C₀ 0 * (α ^ (-K') / (1 + ‖x‖) ^ K)) :=
          mul_le_mul_of_nonneg_left hdec' hmul_nonneg
      _ = max C₀ 0 * γ * α ^ m * α ^ (-K') / (1 + ‖x‖) ^ K := by ring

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

private lemma derivWithin_time_rescale {f : ℝ → ℝ³} (hf : ContDiff ℝ ∞ f)
    {β γ t : ℝ} (ht : 0 ≤ t) (hβ : 0 < β) :
    derivWithin (fun s : ℝ => γ • f (β * s)) (Ici 0) t =
      (γ * β) • derivWithin f (Ici 0) (β * t) := by
  have hu1 : UniqueDiffWithinAt ℝ (Ici 0) t := uniqueDiffOn_Ici 0 t ht
  have hu2 : UniqueDiffWithinAt ℝ (Ici 0) (β * t) :=
    uniqueDiffOn_Ici 0 (β * t) (mul_nonneg (le_of_lt hβ) ht)
  have hcomp : ContDiff ℝ ∞ (fun s : ℝ => f (β * s)) :=
    hf.comp (contDiff_const.mul contDiff_id)
  have hd_all : DifferentiableAt ℝ (fun s : ℝ => γ • f (β * s)) t :=
    (hcomp.const_smul γ).differentiable (by simp) t
  have hd_f : DifferentiableAt ℝ f (β * t) := hf.differentiable (by simp) (β * t)
  rw [hd_all.derivWithin hu1, hd_f.derivWithin hu2]
  change fderiv ℝ (fun s : ℝ => γ • f (β * s)) t 1 = (γ * β) • fderiv ℝ f (β * t) 1
  rw [fderiv_fun_const_smul (hcomp.differentiable (by simp) t) γ]
  have hfd : fderiv ℝ (fun s : ℝ => f (β * s)) t = β • fderiv ℝ f (β * t) :=
    fderiv_comp_smul (f := f) β
  rw [hfd, smul_apply, smul_apply, smul_smul]

private lemma smul_ball_eq {α r : ℝ} (hα : 0 < α) (x : ℝ³) :
    α • ball x r = ball (α • x) (α * r) := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_ball, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (le_of_lt hα)]
    exact mul_lt_mul_of_pos_left (mem_ball.mp hy) hα
  · intro hz
    refine ⟨α⁻¹ • z, ?_, by dsimp; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hα), one_smul]⟩
    rw [mem_ball, dist_eq_norm]
    have hz' : ‖z - α • x‖ < α * r := by simpa [mem_ball, dist_eq_norm] using hz
    have hrew : α⁻¹ • z - x = α⁻¹ • (z - α • x) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ (ne_of_gt hα), one_smul]
    rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hα))]
    calc α⁻¹ * ‖z - α • x‖ < α⁻¹ * (α * r) := mul_lt_mul_of_pos_left hz' (inv_pos.mpr hα)
      _ = r := by rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hα), one_mul]

private lemma setAverage_ball_rescale (f : ℝ³ → ℝ³) {α γ r : ℝ} (hα : 0 < α) (x : ℝ³) :
    (⨍ y in ball x r, γ • f (α • y)) = γ • ⨍ y in ball (α • x) (α * r), f y := by
  rw [setAverage_eq, setAverage_eq, integral_smul]
  have hind : (fun y : ℝ³ => (ball x r).indicator (fun z => f (α • z)) y) =
      fun y : ℝ³ => (ball (α • x) (α * r)).indicator f (α • y) := by
    ext y
    by_cases hy : y ∈ ball x r
    · have hy' : α • y ∈ ball (α • x) (α * r) := by
        rw [← smul_ball_eq hα x]
        exact ⟨y, hy, rfl⟩
      simp [hy, hy']
    · have hy' : α • y ∉ ball (α • x) (α * r) := by
        rw [← smul_ball_eq hα x]
        rintro ⟨z, hz, hzy⟩
        exact hy ((smul_right_injective ℝ³ (ne_of_gt hα) hzy) ▸ hz)
      simp [hy, hy']
  have hint_eq : (∫ y in ball x r, f (α • y)) =
      (α ^ 3)⁻¹ • ∫ y in ball (α • x) (α * r), f y := by
    let e : ℝ³ ≃ᵐ ℝ³ := (Homeomorph.smul (isUnit_iff_ne_zero.mpr (ne_of_gt hα)).unit).toMeasurableEquiv
    have he_fn : (e : ℝ³ → ℝ³) = fun y => α • y := rfl
    have hmap : Measure.map e volume = ENNReal.ofReal ((α ^ 3)⁻¹) • volume := by
      rw [he_fn, Measure.map_addHaar_smul (volume : Measure ℝ³) (ne_of_gt hα), finrank_R3,
        abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hα) 3))]
    rw [← integral_indicator measurableSet_ball, hind]
    change (∫ y : ℝ³, (ball (α • x) (α * r)).indicator f (e y)) = _
    rw [← integral_map_equiv e ((ball (α • x) (α * r)).indicator f), hmap,
      integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg (le_of_lt hα) 3)),
      integral_indicator measurableSet_ball]
  have hvol_eq : volume.real (ball (α • x) (α * r)) = α ^ 3 * volume.real (ball x r) := by
    rw [← smul_ball_eq hα x, measureReal_def, Measure.addHaar_smul_of_nonneg volume (le_of_lt hα),
      finrank_R3, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hα) 3),
      measureReal_def]
  rw [hint_eq, hvol_eq, mul_inv, smul_smul, smul_smul, smul_smul]
  congr 1
  ring

private lemma lintegral_comp_smul_R3 (g : ℝ³ → ℝ≥0∞) {α : ℝ} (hα : 0 < α) :
    (∫⁻ x : ℝ³, g (α • x)) = ENNReal.ofReal ((α ^ 3)⁻¹) * ∫⁻ y : ℝ³, g y := by
  let e : ℝ³ ≃ᵐ ℝ³ := (Homeomorph.smul (isUnit_iff_ne_zero.mpr (ne_of_gt hα)).unit).toMeasurableEquiv
  have he_fn : (e : ℝ³ → ℝ³) = fun x => α • x := rfl
  have hmap : Measure.map e volume = ENNReal.ofReal ((α ^ 3)⁻¹) • volume := by
    rw [he_fn, Measure.map_addHaar_smul (volume : Measure ℝ³) (ne_of_gt hα), finrank_R3,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hα) 3))]
  have h1 : (∫⁻ x : ℝ³, g (e x)) = ∫⁻ y : ℝ³, g y ∂Measure.map e volume :=
    (lintegral_map_equiv g e).symm
  change (∫⁻ x : ℝ³, g (e x)) = _
  rw [h1, hmap, lintegral_smul_measure, smul_eq_mul]

private lemma lintegral_Icc_comp_div (g : ℝ → ℝ≥0∞) {T β : ℝ} (hβ : 0 < β) :
    (∫⁻ s in Icc 0 T, g (s / β)) = ENNReal.ofReal β * ∫⁻ u in Icc 0 (T / β), g u := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.smul (isUnit_iff_ne_zero.mpr (ne_of_gt hβ)).unit).toMeasurableEquiv
  have he_fn : (e : ℝ → ℝ) = fun x => β • x := rfl
  have hmap : Measure.map e volume = ENNReal.ofReal β⁻¹ • volume := by
    rw [he_fn, Measure.map_addHaar_smul (volume : Measure ℝ) (ne_of_gt hβ),
      Module.finrank_self, pow_one, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hβ))]
  have hind : ∀ u : ℝ, (Icc 0 T).indicator (fun s : ℝ => g (s / β)) (β * u) =
      (Icc 0 (T / β)).indicator g u := by
    intro u
    by_cases hu : u ∈ Icc 0 (T / β)
    · have hu' : β * u ∈ Icc 0 T := by
        refine ⟨mul_nonneg (le_of_lt hβ) hu.1, ?_⟩
        calc β * u ≤ β * (T / β) := mul_le_mul_of_nonneg_left hu.2 (le_of_lt hβ)
          _ = T := mul_div_cancel₀ T (ne_of_gt hβ)
      simp [hu, hu', mul_div_cancel_left₀ u (ne_of_gt hβ)]
    · have hu' : β * u ∉ Icc 0 T := by
        intro hmem
        apply hu
        refine ⟨nonneg_of_mul_nonneg_right hmem.1 hβ, ?_⟩
        rw [le_div_iff₀ hβ, mul_comm]
        exact hmem.2
      simp [hu, hu']
  have hcomp : (∫⁻ u : ℝ, (Icc 0 T).indicator (fun s : ℝ => g (s / β)) (β * u)) =
      ENNReal.ofReal β⁻¹ * ∫⁻ s : ℝ, (Icc 0 T).indicator (fun s : ℝ => g (s / β)) s := by
    have h1 : (∫⁻ u : ℝ, (Icc 0 T).indicator (fun s : ℝ => g (s / β)) (e u)) =
        ∫⁻ s : ℝ, (Icc 0 T).indicator (fun s : ℝ => g (s / β)) s ∂Measure.map e volume :=
      (lintegral_map_equiv ((Icc 0 T).indicator (fun s : ℝ => g (s / β))) e).symm
    change (∫⁻ u : ℝ, (Icc 0 T).indicator (fun s : ℝ => g (s / β)) (e u)) = _
    rw [h1, hmap, lintegral_smul_measure, smul_eq_mul]
  simp_rw [hind] at hcomp
  rw [lintegral_indicator measurableSet_Icc, lintegral_indicator measurableSet_Icc] at hcomp
  rw [hcomp, ← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt hβ),
    mul_inv_cancel₀ (ne_of_gt hβ), ENNReal.ofReal_one, one_mul]

private lemma unit_viscosity_reduction
    (hunit : ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →
      ∀ M : ℝ≥0∞, 0 < M → M < ⊤ →
      ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧
      ∀ T : ℝ, 0 < T → ∀ ε L : ℝ, 0 < ε → 0 < L →
      ∃ U : ℝ, L ≤ U ∧ ∀ᶠ (N : ℕ) in l,
      ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
        (ContDiff ℝ ∞ (↿v) ∧ ContDiff ℝ ∞ (↿p) ∧
         (∀ x, v x 0 = u₀ x) ∧ (∀ t ∈ Icc 0 (N : ℝ), p 0 t = 0) ∧
         (∀ t ∈ Icc 0 (N : ℝ), (∫⁻ x, ENNReal.ofReal (‖v x t‖ ^ 2)) ≤ M) ∧
         (∀ x, ∀ t ∈ Icc 0 (N : ℝ), ∇⬝ (v · t) x = 0) ∧
         (∀ x, ∀ t ∈ Icc 0 (N : ℝ),
           derivWithin (v x ·) (Ici 0) t +
             fderiv ℝ (v · t) x (⨍ y in ball x (1 / ((N : ℝ) + 1)), v y t) =
               Δ (v · t) x - gradient (p · t) x)) →
      ∃ R ∈ Icc L U, ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ (x c : ℝ³), ‖c‖ = R →
        ENNReal.ofReal (R ^ 5) *
          (∫⁻ s in Icc 0 T, volume (ball x (δ ^ 2 / (16 * R)) ∩
            {y | ‖v y s - c‖ < δ * R})) < ENNReal.ofReal (ε * δ ^ 10)) :
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R2_H2_R1_H2_R1.H2 := by
  intro ν hν _ u₀ hu₀ M hMtop
  rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0∞) ≤ M) with hM0 | hMpos
  · rw [← hM0]
    exact zero_energy_case ν u₀
  let k : ℕ := max 1 ⌈1 / ν⌉₊
  have hk1 : 1 ≤ k := le_max_left 1 _
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk1)
  have hk_ge_inv : 1 / ν ≤ (k : ℝ) := (Nat.le_ceil (1 / ν)).trans (by exact_mod_cast le_max_right 1 ⌈1 / ν⌉₊)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  let α : ℝ := 1 / (k : ℝ)
  let β : ℝ := α ^ 2 / ν
  let γ : ℝ := α / ν
  have hα_pos : 0 < α := by positivity
  have hα_le1 : α ≤ 1 := by
    change 1 / (k : ℝ) ≤ 1
    rw [div_le_one hk_pos]
    exact hk_ge1
  have hβ_pos : 0 < β := by positivity
  have hγ_pos : 0 < γ := by positivity
  have hβ_le1 : β ≤ 1 := by
    change (1 / (k : ℝ)) ^ 2 / ν ≤ 1
    rw [div_le_one hν]
    have h1 : 1 ≤ (k : ℝ) * ν := by
      rw [div_le_iff₀ hν] at hk_ge_inv
      linarith
    have h2 : 1 ≤ ν * (k : ℝ) ^ 2 := by nlinarith
    rw [one_div, inv_pow, inv_le_iff_one_le_mul₀ (pow_pos hk_pos 2)]
    exact h2
  let φ : ℕ → ℕ := fun N' => k * (N' + 1) - 1
  have hφ_succ : ∀ N' : ℕ, φ N' + 1 = k * (N' + 1) := by
    intro N'
    have hpos : 1 ≤ k * (N' + 1) := Nat.mul_le_mul hk1 (Nat.succ_pos N')
    exact Nat.sub_add_cancel hpos
  have hφ_ge : ∀ N' : ℕ, N' ≤ φ N' := by
    intro N'
    have h1 : N' + 1 ≤ k * (N' + 1) := Nat.le_mul_of_pos_left (N' + 1) hk1
    dsimp only [φ]
    omega
  let u₀' : ℝ³ → ℝ³ := fun x => γ • u₀ (α • x)
  have hu₀' : InitialVelocityConditionDecay u₀' :=
    initialVelocityConditionDecay_rescale hu₀ hα_pos hα_le1 hγ_pos
  let M' : ℝ≥0∞ := ENNReal.ofReal (γ ^ 2 * (k : ℝ) ^ 3) * M
  have hscale_pos : 0 < γ ^ 2 * (k : ℝ) ^ 3 := by positivity
  have hM'_pos : 0 < M' :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hscale_pos).ne' hMpos.ne'
  have hM'_top : M' < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hMtop
  obtain ⟨l₁, hl₁_ne, hl₁_top, hl₁_spec⟩ := hunit u₀' hu₀' M' hM'_pos hM'_top
  refine ⟨Filter.map φ l₁, hl₁_ne.map φ, ?_, ?_⟩
  · have hmono : Tendsto φ atTop atTop :=
      tendsto_atTop_mono hφ_ge tendsto_id
    exact (Filter.map_mono hl₁_top).trans hmono
  · intro T hT ε L hε hL
    let T' : ℝ := T / β
    let L' : ℝ := γ * L
    let ε' : ℝ := if ν ≤ 1 then ε * ν else ε / ν ^ 4
    have hT' : 0 < T' := div_pos hT hβ_pos
    have hL' : 0 < L' := mul_pos hγ_pos hL
    have hε' : 0 < ε' := by
      dsimp only [ε']
      split_ifs <;> positivity
    obtain ⟨U', hLU', hEv⟩ := hl₁_spec T' hT' ε' L' hε' hL'
    refine ⟨U' / γ, (le_div_iff₀ hγ_pos).mpr (by simpa [L', mul_comm] using hLU'), ?_⟩
    rw [Filter.eventually_map]
    filter_upwards [hEv] with N' hN' v p hvp
    obtain ⟨hv_sm, hp_sm, hv_init, hp_zero, hv_en, hv_div, hv_pde⟩ := hvp
    let v' : ℝ³ → ℝ → ℝ³ := fun x t => γ • v (α • x) (β * t)
    let p' : ℝ³ → ℝ → ℝ := fun x t => γ ^ 2 * p (α • x) (β * t)
    have hβ_mem : ∀ t ∈ Icc 0 (N' : ℝ), β * t ∈ Icc 0 ((φ N' : ℕ) : ℝ) := by
      intro t ht
      refine ⟨mul_nonneg (le_of_lt hβ_pos) ht.1, ?_⟩
      have hφ_real : (N' : ℝ) ≤ ((φ N' : ℕ) : ℝ) := by exact_mod_cast hφ_ge N'
      calc β * t ≤ 1 * (N' : ℝ) := mul_le_mul hβ_le1 ht.2 ht.1 (by norm_num)
        _ = (N' : ℝ) := one_mul _
        _ ≤ ((φ N' : ℕ) : ℝ) := hφ_real
    have hvp' :
        ContDiff ℝ ∞ (↿v') ∧ ContDiff ℝ ∞ (↿p') ∧
        (∀ x, v' x 0 = u₀' x) ∧ (∀ t ∈ Icc 0 (N' : ℝ), p' 0 t = 0) ∧
        (∀ t ∈ Icc 0 (N' : ℝ), (∫⁻ x, ENNReal.ofReal (‖v' x t‖ ^ 2)) ≤ M') ∧
        (∀ x, ∀ t ∈ Icc 0 (N' : ℝ), ∇⬝ (v' · t) x = 0) ∧
        (∀ x, ∀ t ∈ Icc 0 (N' : ℝ),
          derivWithin (v' x ·) (Ici 0) t +
            fderiv ℝ (v' · t) x (⨍ y in ball x (1 / ((N' : ℝ) + 1)), v' y t) =
              Δ (v' · t) x - gradient (p' · t) x) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have hlin : ContDiff ℝ ∞ (fun q : ℝ³ × ℝ => (α • q.1, β * q.2)) :=
          (contDiff_fst.const_smul α).prodMk (contDiff_const.mul contDiff_snd)
        exact (hv_sm.comp hlin).const_smul γ
      · have hlin : ContDiff ℝ ∞ (fun q : ℝ³ × ℝ => (α • q.1, β * q.2)) :=
          (contDiff_fst.const_smul α).prodMk (contDiff_const.mul contDiff_snd)
        exact contDiff_const.mul (hp_sm.comp hlin)
      · intro x
        simp only [v', u₀', mul_zero, hv_init]
      · intro t ht
        simp only [p', smul_zero, hp_zero (β * t) (hβ_mem t ht), mul_zero]
      · intro t ht
        have heq : (fun x : ℝ³ => ENNReal.ofReal (‖v' x t‖ ^ 2)) =
            fun x : ℝ³ => ENNReal.ofReal (γ ^ 2) * ENNReal.ofReal (‖v (α • x) (β * t)‖ ^ 2) := by
          ext x
          simp only [v', norm_smul, Real.norm_of_nonneg (le_of_lt hγ_pos), mul_pow]
          rw [ENNReal.ofReal_mul (sq_nonneg γ)]
        rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_comp_smul_R3 (fun y : ℝ³ => ENNReal.ofReal (‖v y (β * t)‖ ^ 2)) hα_pos,
          ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg γ)]
        have hαk : (α ^ 3)⁻¹ = (k : ℝ) ^ 3 := by
          simp only [α, one_div, inv_pow, inv_inv]
        rw [hαk]
        exact mul_le_mul' le_rfl (hv_en (β * t) (hβ_mem t ht))
      · intro x t ht
        have hvt_sm : ContDiff ℝ ∞ (v · (β * t)) := contDiff_space hv_sm (β * t)
        have hd : DifferentiableAt ℝ (fun y : ℝ³ => v (α • y) (β * t)) x :=
          (hvt_sm.comp (contDiff_id.const_smul α)).differentiable (by simp) x
        have hfd : fderiv ℝ (fun y : ℝ³ => v (α • y) (β * t)) x =
            α • fderiv ℝ (v · (β * t)) (α • x) :=
          fderiv_comp_smul (f := fun z : ℝ³ => v z (β * t)) α
        rw [divergence_smul γ hd, divergence, hfd]
        have htr : ((α • fderiv ℝ (v · (β * t)) (α • x)).trace ℝ ℝ³) =
            α * (fderiv ℝ (v · (β * t)) (α • x)).trace ℝ ℝ³ := by
          change (LinearMap.trace ℝ ℝ³) (α • (fderiv ℝ (v · (β * t)) (α • x)).toLinearMap) = _
          rw [map_smul, smul_eq_mul]
        rw [htr]
        have hdiv0 : (fderiv ℝ (v · (β * t)) (α • x)).trace ℝ ℝ³ = 0 :=
          hv_div (α • x) (β * t) (hβ_mem t ht)
        rw [hdiv0, mul_zero, mul_zero]
      · intro x t ht
        have hvt_sm : ContDiff ℝ ∞ (v · (β * t)) := contDiff_space hv_sm (β * t)
        have hpt_sm : ContDiff ℝ ∞ (p · (β * t)) := contDiff_space hp_sm (β * t)
        have hvx_sm : ContDiff ℝ ∞ (v (α • x) ·) := contDiff_time hv_sm (α • x)
        have hdt : derivWithin (v' x ·) (Ici 0) t =
            (γ * β) • derivWithin (v (α • x) ·) (Ici 0) (β * t) :=
          derivWithin_time_rescale hvx_sm ht.1 hβ_pos
        have hrad : α * (1 / ((N' : ℝ) + 1)) = 1 / (((φ N' : ℕ) : ℝ) + 1) := by
          have hcast : ((φ N' : ℕ) : ℝ) + 1 = (k : ℝ) * ((N' : ℝ) + 1) := by
            exact_mod_cast hφ_succ N'
          rw [hcast]
          dsimp only [α]
          field_simp [ne_of_gt hk_pos]
        have havg : (⨍ y in ball x (1 / ((N' : ℝ) + 1)), v' y t) =
            γ • ⨍ y in ball (α • x) (1 / (((φ N' : ℕ) : ℝ) + 1)), v y (β * t) := by
          rw [← hrad]
          exact setAverage_ball_rescale (v · (β * t)) hα_pos x
        have hconv : fderiv ℝ (v' · t) x (⨍ y in ball x (1 / ((N' : ℝ) + 1)), v' y t) =
            (γ * β) • fderiv ℝ (v · (β * t)) (α • x)
              (⨍ y in ball (α • x) (1 / (((φ N' : ℕ) : ℝ) + 1)), v y (β * t)) := by
          have hd_comp : DifferentiableAt ℝ (fun y : ℝ³ => v (α • y) (β * t)) x :=
            (hvt_sm.comp (contDiff_id.const_smul α)).differentiable (by simp) x
          have hfd : fderiv ℝ (fun y : ℝ³ => v (α • y) (β * t)) x =
              α • fderiv ℝ (v · (β * t)) (α • x) :=
            fderiv_comp_smul (f := fun z : ℝ³ => v z (β * t)) α
          rw [havg]
          change (fderiv ℝ (fun y : ℝ³ => γ • v (α • y) (β * t)) x) _ = _
          rw [fderiv_fun_const_smul hd_comp γ, hfd]
          simp only [smul_apply, map_smul, smul_smul]
          congr 1
          dsimp only [β, γ]
          field_simp [ne_of_gt hν]
        have hlap : Δ (v' · t) x = (γ * β) • (ν • Δ (v · (β * t)) (α • x)) := by
          rw [laplacian_rescale hvt_sm α γ x, smul_smul]
          congr 1
          dsimp only [β, γ]
          field_simp [ne_of_gt hν]
        have hgrad : gradient (p' · t) x = (γ * β) • gradient (p · (β * t)) (α • x) := by
          rw [gradient_rescale hpt_sm α (γ ^ 2) x]
          congr 1
          dsimp only [β, γ]
          field_simp [ne_of_gt hν]
        rw [hdt, hconv, hlap, hgrad, ← smul_add, ← smul_sub,
          hv_pde (α • x) (β * t) (hβ_mem t ht)]
    obtain ⟨R', hR'_mem, δ', hδ'_mem, hocc'⟩ := hN' v' p' hvp'
    let R : ℝ := R' / γ
    have hR_mem : R ∈ Icc L (U' / γ) := by
      refine ⟨(le_div_iff₀ hγ_pos).mpr (by simpa [L', mul_comm] using hR'_mem.1),
        div_le_div_of_nonneg_right hR'_mem.2 (le_of_lt hγ_pos)⟩
    have hR'_pos : 0 < R' := lt_of_lt_of_le hL' hR'_mem.1
    have hR_pos : 0 < R := div_pos hR'_pos hγ_pos
    let δ : ℝ := if ν ≤ 1 then Real.sqrt ν * δ' else δ'
    have hδ_mem : δ ∈ Ioc (0 : ℝ) 1 := by
      dsimp only [δ]
      split_ifs with hν1
      · refine ⟨mul_pos (Real.sqrt_pos.mpr hν) hδ'_mem.1, ?_⟩
        have hsq1 : Real.sqrt ν ≤ 1 := by
          simpa using Real.sqrt_le_sqrt hν1
        exact mul_le_one₀ hsq1 (le_of_lt hδ'_mem.1) hδ'_mem.2
      · exact hδ'_mem
    refine ⟨R, hR_mem, δ, hδ_mem, fun x c hc => ?_⟩
    let x' : ℝ³ := (k : ℝ) • x
    let c' : ℝ³ := γ • c
    have hx'_eq : α • x' = x := by
      dsimp only [x', α]
      rw [smul_smul, one_div, inv_mul_cancel₀ (ne_of_gt hk_pos), one_smul]
    have hc'_norm : ‖c'‖ = R' := by
      dsimp only [c', R]
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt hγ_pos), hc]
      exact mul_div_cancel₀ R' (ne_of_gt hγ_pos)
    have hrad_le : δ ^ 2 / (16 * α * R) ≤ δ' ^ 2 / (16 * R') := by
      have hαR : α * R = ν * R' := by
        dsimp only [R, γ]
        field_simp [ne_of_gt hα_pos, ne_of_gt hν]
      rw [mul_assoc, hαR]
      dsimp only [δ]
      split_ifs with hν1
      · rw [mul_pow, Real.sq_sqrt (le_of_lt hν)]
        have heq : ν * δ' ^ 2 / (16 * (ν * R')) = δ' ^ 2 / (16 * R') := by
          field_simp [ne_of_gt hν, ne_of_gt hR'_pos]
        exact le_of_eq heq
      · have hν1' : 1 < ν := lt_of_not_ge hν1
        apply div_le_div_of_nonneg_left (sq_nonneg δ') (by positivity)
        nlinarith
    have hδ_le_δ' : δ ≤ δ' := by
      dsimp only [δ]
      split_ifs with hν1
      · have hsq1 : Real.sqrt ν ≤ 1 := by
          simpa using Real.sqrt_le_sqrt hν1
        nlinarith [hδ'_mem.1]
      · exact le_rfl
    have hspace_le : ∀ s : ℝ,
        volume (ball x (δ ^ 2 / (16 * R)) ∩ {y | ‖v y s - c‖ < δ * R}) ≤
          ENNReal.ofReal (α ^ 3) *
            volume (ball x' (δ' ^ 2 / (16 * R')) ∩ {y' | ‖v' y' (s / β) - c'‖ < δ' * R'}) := by
      intro s
      have hsub : ball x (δ ^ 2 / (16 * R)) ∩ {y | ‖v y s - c‖ < δ * R} ⊆
          α • (ball x' (δ' ^ 2 / (16 * R')) ∩ {y' | ‖v' y' (s / β) - c'‖ < δ' * R'}) := by
        intro y hy
        refine ⟨(k : ℝ) • y, ⟨?_, ?_⟩, ?_⟩
        · have hy_ball : dist y x < δ ^ 2 / (16 * R) := hy.1
          have hdist : dist ((k : ℝ) • y) x' = (k : ℝ) * dist y x := by
            dsimp only [x']
            rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
              Real.norm_of_nonneg (le_of_lt hk_pos)]
          rw [mem_ball, hdist]
          have hlt : (k : ℝ) * dist y x < δ ^ 2 / (16 * α * R) := by
            have heq : (k : ℝ) * (δ ^ 2 / (16 * R)) = δ ^ 2 / (16 * α * R) := by
              dsimp only [α]
              field_simp [ne_of_gt hk_pos, ne_of_gt hR_pos]
            rw [← heq]
            exact mul_lt_mul_of_pos_left hy_ball hk_pos
          exact lt_of_lt_of_le hlt hrad_le
        · have hy_vel : ‖v y s - c‖ < δ * R := hy.2
          have hay : α • ((k : ℝ) • y) = y := by
            dsimp only [α]
            rw [smul_smul, one_div, inv_mul_cancel₀ (ne_of_gt hk_pos), one_smul]
          have hβs : β * (s / β) = s := mul_div_cancel₀ s (ne_of_gt hβ_pos)
          change ‖γ • v (α • ((k : ℝ) • y)) (β * (s / β)) - γ • c‖ < δ' * R'
          rw [hay, hβs, ← smul_sub, norm_smul, Real.norm_of_nonneg (le_of_lt hγ_pos)]
          have hlt : γ * ‖v y s - c‖ < δ * R' := by
            have heq : γ * (δ * R) = δ * R' := by
              dsimp only [R]
              field_simp [ne_of_gt hγ_pos]
            rw [← heq]
            exact mul_lt_mul_of_pos_left hy_vel hγ_pos
          exact lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right hδ_le_δ' (le_of_lt hR'_pos))
        · dsimp only [α]
          rw [smul_smul, one_div, inv_mul_cancel₀ (ne_of_gt hk_pos), one_smul]
      calc volume (ball x (δ ^ 2 / (16 * R)) ∩ {y | ‖v y s - c‖ < δ * R})
          ≤ volume (α • (ball x' (δ' ^ 2 / (16 * R')) ∩
              {y' | ‖v' y' (s / β) - c'‖ < δ' * R'})) := measure_mono hsub
        _ = ENNReal.ofReal (α ^ 3) *
              volume (ball x' (δ' ^ 2 / (16 * R')) ∩
                {y' | ‖v' y' (s / β) - c'‖ < δ' * R'}) := by
            rw [Measure.addHaar_smul_of_nonneg volume (le_of_lt hα_pos), finrank_R3]
    have hint_le :
        (∫⁻ s in Icc 0 T, volume (ball x (δ ^ 2 / (16 * R)) ∩ {y | ‖v y s - c‖ < δ * R})) ≤
          ENNReal.ofReal (α ^ 3 * β) *
            (∫⁻ u in Icc 0 T', volume (ball x' (δ' ^ 2 / (16 * R')) ∩
              {y' | ‖v' y' u - c'‖ < δ' * R'})) := by
      calc (∫⁻ s in Icc 0 T, volume (ball x (δ ^ 2 / (16 * R)) ∩ {y | ‖v y s - c‖ < δ * R}))
          ≤ ∫⁻ s in Icc 0 T, ENNReal.ofReal (α ^ 3) *
              volume (ball x' (δ' ^ 2 / (16 * R')) ∩ {y' | ‖v' y' (s / β) - c'‖ < δ' * R'}) :=
            lintegral_mono hspace_le
        _ = ENNReal.ofReal (α ^ 3) *
              ∫⁻ s in Icc 0 T, volume (ball x' (δ' ^ 2 / (16 * R')) ∩
                {y' | ‖v' y' (s / β) - c'‖ < δ' * R'}) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal (α ^ 3) *
              (ENNReal.ofReal β * ∫⁻ u in Icc 0 T', volume (ball x' (δ' ^ 2 / (16 * R')) ∩
                {y' | ‖v' y' u - c'‖ < δ' * R'})) := by
            rw [lintegral_Icc_comp_div
              (fun u : ℝ => volume (ball x' (δ' ^ 2 / (16 * R')) ∩ {y' | ‖v' y' u - c'‖ < δ' * R'}))
              hβ_pos]
        _ = ENNReal.ofReal (α ^ 3 * β) *
              ∫⁻ u in Icc 0 T', volume (ball x' (δ' ^ 2 / (16 * R')) ∩
                {y' | ‖v' y' u - c'‖ < δ' * R'}) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hα_pos) 3)]
    have hcoeff : R ^ 5 * (α ^ 3 * β) = ν ^ 4 * R' ^ 5 := by
      dsimp only [R, β, γ]
      field_simp [ne_of_gt hα_pos, ne_of_gt hν]
    have hocc_pt := hocc' x' c' hc'_norm
    have hν4_ne0 : ENNReal.ofReal (ν ^ 4) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hν 4)).ne'
    have hν4_netop : ENNReal.ofReal (ν ^ 4) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hrhs_eq : ENNReal.ofReal (ν ^ 4) * ENNReal.ofReal (ε' * δ' ^ 10) =
        ENNReal.ofReal (ε * δ ^ 10) := by
      rw [← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hν) 4)]
      congr 1
      dsimp only [ε', δ]
      split_ifs with hν1
      · rw [mul_pow]
        have hsq10 : Real.sqrt ν ^ 10 = ν ^ 5 := by
          have h2 : (Real.sqrt ν ^ 2) ^ 5 = ν ^ 5 := by rw [Real.sq_sqrt (le_of_lt hν)]
          simpa [← pow_mul] using h2
        rw [hsq10]
        ring
      · field_simp [ne_of_gt hν]
    calc ENNReal.ofReal (R ^ 5) *
            (∫⁻ s in Icc 0 T, volume (ball x (δ ^ 2 / (16 * R)) ∩ {y | ‖v y s - c‖ < δ * R}))
        ≤ ENNReal.ofReal (R ^ 5) * (ENNReal.ofReal (α ^ 3 * β) *
            (∫⁻ u in Icc 0 T', volume (ball x' (δ' ^ 2 / (16 * R')) ∩
              {y' | ‖v' y' u - c'‖ < δ' * R'}))) :=
          mul_le_mul' le_rfl hint_le
      _ = ENNReal.ofReal (ν ^ 4) * (ENNReal.ofReal (R' ^ 5) *
            (∫⁻ u in Icc 0 T', volume (ball x' (δ' ^ 2 / (16 * R')) ∩
              {y' | ‖v' y' u - c'‖ < δ' * R'}))) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hR_pos) 5), hcoeff,
            ENNReal.ofReal_mul (pow_nonneg (le_of_lt hν) 4), mul_assoc]
      _ < ENNReal.ofReal (ν ^ 4) * ENNReal.ofReal (ε' * δ' ^ 10) := by
          rw [mul_comm (ENNReal.ofReal (ν ^ 4)), mul_comm (ENNReal.ofReal (ν ^ 4))]
          exact ENNReal.mul_lt_mul_left hν4_ne0 hν4_netop hocc_pt
      _ = ENNReal.ofReal (ε * δ ^ 10) := hrhs_eq

end Helpers

/-- Unit-viscosity (`nu = 1`) quantitative occupation bound for mollified Navier-Stokes
solutions in the small-energy regime (`0 < M <= 1`). -/
def H1 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →
    ∀ M : ℝ≥0∞, 0 < M → M ≤ 1 →
    ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧
    ∀ T : ℝ, 0 < T → ∀ ε L : ℝ, 0 < ε → 0 < L →
    ∃ U : ℝ, L ≤ U ∧ ∀ᶠ (N : ℕ) in l,
    ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      (ContDiff ℝ ∞ (↿v) ∧ ContDiff ℝ ∞ (↿p) ∧
       (∀ x, v x 0 = u₀ x) ∧ (∀ t ∈ Icc 0 (N : ℝ), p 0 t = 0) ∧
       (∀ t ∈ Icc 0 (N : ℝ), (∫⁻ x, ENNReal.ofReal (‖v x t‖ ^ 2)) ≤ M) ∧
       (∀ x, ∀ t ∈ Icc 0 (N : ℝ), ∇⬝ (v · t) x = 0) ∧
       (∀ x, ∀ t ∈ Icc 0 (N : ℝ),
         derivWithin (v x ·) (Ici 0) t +
           fderiv ℝ (v · t) x (⨍ y in ball x (1 / ((N : ℝ) + 1)), v y t) =
             Δ (v · t) x - gradient (p · t) x)) →
    ∃ R ∈ Icc L U, ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ (x c : ℝ³), ‖c‖ = R →
      ENNReal.ofReal (R ^ 5) *
        (∫⁻ s in Icc 0 T, volume (ball x (δ ^ 2 / (16 * R)) ∩
          {y | ‖v y s - c‖ < δ * R})) < ENNReal.ofReal (ε * δ ^ 10)

/-- Unit-viscosity (`nu = 1`) quantitative occupation bound for mollified Navier-Stokes
solutions in the large-energy regime (`1 < M < top`). -/
def H2 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →
    ∀ M : ℝ≥0∞, 1 < M → M < ⊤ →
    ∃ l : Filter ℕ, l.NeBot ∧ l ≤ atTop ∧
    ∀ T : ℝ, 0 < T → ∀ ε L : ℝ, 0 < ε → 0 < L →
    ∃ U : ℝ, L ≤ U ∧ ∀ᶠ (N : ℕ) in l,
    ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      (ContDiff ℝ ∞ (↿v) ∧ ContDiff ℝ ∞ (↿p) ∧
       (∀ x, v x 0 = u₀ x) ∧ (∀ t ∈ Icc 0 (N : ℝ), p 0 t = 0) ∧
       (∀ t ∈ Icc 0 (N : ℝ), (∫⁻ x, ENNReal.ofReal (‖v x t‖ ^ 2)) ≤ M) ∧
       (∀ x, ∀ t ∈ Icc 0 (N : ℝ), ∇⬝ (v · t) x = 0) ∧
       (∀ x, ∀ t ∈ Icc 0 (N : ℝ),
         derivWithin (v x ·) (Ici 0) t +
           fderiv ℝ (v · t) x (⨍ y in ball x (1 / ((N : ℝ) + 1)), v y t) =
             Δ (v · t) x - gradient (p · t) x)) →
    ∃ R ∈ Icc L U, ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ (x c : ℝ³), ‖c‖ = R →
      ENNReal.ofReal (R ^ 5) *
        (∫⁻ s in Icc 0 T, volume (ball x (δ ^ 2 / (16 * R)) ∩
          {y | ‖v y s - c‖ < δ * R})) < ENNReal.ofReal (ε * δ ^ 10)

theorem main :
    H1 → H2 → OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2
  apply unit_viscosity_reduction
  intro u₀ hu₀ M hMpos hMtop
  rcases le_or_gt M 1 with hle | hgt
  · exact h1 u₀ hu₀ M hMpos hle
  · exact h2 u₀ hu₀ M hgt hMtop

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R2_H2_R1_H2_R1_H2_R1
