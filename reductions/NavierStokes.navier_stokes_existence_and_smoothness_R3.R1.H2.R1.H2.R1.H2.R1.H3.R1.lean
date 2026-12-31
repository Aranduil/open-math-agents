import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H2_R1_H2_R1

/-
Reduction of NavierStokes.navier_stokes_existence_and_smoothness_R3.R1.H2.R1.H2.R1.H2.R1.H3:
1. Exact O(3) Householder-reflection axis alignment: constructs an explicit LinearIsometryEquiv
   L : ℝ³ ≃ₗᵢ[ℝ] ℝ³ aligning u₀ 0 onto the positive e₀-axis (0 < (û₀ 0) 0, (û₀ 0) 1 = 0,
   (û₀ 0) 2 = 0), preserving InitialVelocityConditionDecay, PDE, H^m, large initial L² norm
   (1 < eLpNorm u₀ 2 volume), and target L³ norm identically for any horizon T > 0.
2. Exact parabolic horizon normalization on the moderate-horizon regime 1 < T ≤ 2: rescaling
   by α = √(T / 2) ∈ (0, 1] maps [0, 2) onto [0, T), preserves InitialVelocityConditionDecay,
   PDE, H^m, and critical L³ norm, and strictly preserves 1 < eLpNorm ũ₀ 2 = α^(-1/2) * eLpNorm u₀ 2,
   collapsing the entire interval 1 < T ≤ 2 to the single fixed horizon T = 2 (H1).
3. Isolates the remaining axis-aligned large-horizon regime 2 < T in H2.

Author: Xavier Butler (with AI research assistance).
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H2_R1_H2_R1_H3_R1

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff EuclideanGeometry
open scoped Laplacian RealInnerProductSpace ENNReal Topology

private lemma finrank_R3 : Module.finrank ℝ ℝ³ = 3 :=
  finrank_euclideanSpace_fin

private lemma contDiffOn_space {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ³ → ℝ → F} {T : ℝ} (hf : ContDiffOn ℝ ∞ (↿f) (univ ×ˢ Ico 0 T))
    {t : ℝ} (ht : t ∈ Ico 0 T) : ContDiff ℝ ∞ (f · t) := by
  rw [← contDiffOn_univ]
  exact hf.comp (contDiffOn_id.prodMk contDiffOn_const) (fun x _ => ⟨mem_univ x, ht⟩)

private lemma eLpNorm_comp_smul_R3 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ³ → F} {α : ℝ} (hα : 0 < α) (c : ℝ) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpTop : p ≠ ⊤) :
    eLpNorm (fun x : ℝ³ => c • f (α • x)) p volume =
      ENNReal.ofReal (|c| * α ^ (-(3 : ℝ) / p.toReal)) * eLpNorm f p volume := by
  have h1 : (fun x : ℝ³ => c • f (α • x)) = c • (fun x : ℝ³ => f (α • x)) := rfl
  rw [h1, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs]
  let e : ℝ³ ≃ᵐ ℝ³ :=
    (Homeomorph.smul (isUnit_iff_ne_zero.mpr (ne_of_gt hα)).unit).toMeasurableEquiv
  have he_fn : (e : ℝ³ → ℝ³) = fun x => α • x := rfl
  have hmap : Measure.map e volume = ENNReal.ofReal ((α ^ 3)⁻¹) • volume := by
    rw [he_fn, Measure.map_addHaar_smul (volume : Measure ℝ³) (ne_of_gt hα), finrank_R3,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hα) 3))]
  have hcomp : eLpNorm (fun x : ℝ³ => f (α • x)) p volume =
      ENNReal.ofReal (α ^ (-(3 : ℝ) / p.toReal)) * eLpNorm f p volume := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpTop,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpTop]
    have hlin : (∫⁻ x : ℝ³, ‖f (α • x)‖ₑ ^ p.toReal) =
        ENNReal.ofReal ((α ^ 3)⁻¹) * ∫⁻ y : ℝ³, ‖f y‖ₑ ^ p.toReal := by
      have h : (∫⁻ y : ℝ³, ‖f y‖ₑ ^ p.toReal ∂Measure.map e volume) =
          ∫⁻ x : ℝ³, ‖f (e x)‖ₑ ^ p.toReal :=
        lintegral_map_equiv (μ := volume) (fun y : ℝ³ => ‖f y‖ₑ ^ p.toReal) e
      change (∫⁻ x : ℝ³, ‖f (e x)‖ₑ ^ p.toReal) = _
      rw [← h, hmap, lintegral_smul_measure, smul_eq_mul]
    rw [hlin, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    congr 1
    rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (pow_nonneg hα.le 3)) (by positivity)]
    congr 1
    rw [← Real.rpow_natCast α 3, ← Real.rpow_neg hα.le, ← Real.rpow_mul hα.le]
    congr 1
    ring
  rw [hcomp, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg c)]

private lemma eLpNorm_comp_isometry {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ³ → F} (L : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (p : ℝ≥0∞) (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun x : ℝ³ => f (L.symm x)) p volume = eLpNorm f p volume :=
  eLpNorm_comp_measurePreserving hf L.symm.measurePreserving

private lemma eLpNorm_conj_isometry (L : ℝ³ ≃ₗᵢ[ℝ] ℝ³) {f : ℝ³ → ℝ³} (p : ℝ≥0∞)
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun x : ℝ³ => L (f (L.symm x))) p volume = eLpNorm f p volume := by
  have h1 : eLpNorm (fun x : ℝ³ => L (f (L.symm x))) p volume =
      eLpNorm (fun x : ℝ³ => f (L.symm x)) p volume :=
    eLpNorm_congr_norm_ae (Filter.Eventually.of_forall (fun x => L.norm_map (f (L.symm x))))
  rw [h1]
  exact eLpNorm_comp_isometry L p hf

private lemma initialVelocityConditionDecay_scale_le1 {u₀ : ℝ³ → ℝ³}
    (hu₀ : InitialVelocityConditionDecay u₀) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    InitialVelocityConditionDecay (fun x : ℝ³ => α • u₀ (α • x)) := by
  have hsm_mul : ContDiff ℝ ∞ (fun x : ℝ³ => α • x) := contDiff_id.const_smul α
  have hcd_comp : ContDiff ℝ ∞ (fun x : ℝ³ => u₀ (α • x)) := hu₀.smooth.comp hsm_mul
  have hsm : ContDiff ℝ ∞ (fun x : ℝ³ => α • u₀ (α • x)) := hcd_comp.const_smul α
  refine ⟨⟨?_, hsm⟩, ?_⟩
  · intro x
    have hd : DifferentiableAt ℝ (fun y : ℝ³ => u₀ (α • y)) x :=
      hcd_comp.differentiable (by simp) x
    rw [divergence_smul α hd, divergence, fderiv_comp_smul (f := u₀) α]
    have htr : ((α • fderiv ℝ u₀ (α • x)).trace ℝ ℝ³) =
        α * (fderiv ℝ u₀ (α • x)).trace ℝ ℝ³ := by
      change (LinearMap.trace ℝ ℝ³) (α • (fderiv ℝ u₀ (α • x)).toLinearMap) = _
      rw [map_smul, smul_eq_mul]
    rw [htr, show (fderiv ℝ u₀ (α • x)).trace ℝ ℝ³ = 0 from hu₀.div_free (α • x),
      mul_zero, mul_zero]
  · intro m K
    let K' : ℝ := max K 0
    have hK'0 : 0 ≤ K' := le_max_right K 0
    have hKK' : K ≤ K' := le_max_left K 0
    obtain ⟨C₀, hC₀⟩ := hu₀.decay m K'
    refine ⟨max C₀ 0 * α ^ (m + 1) * α ^ (-K'), fun x => ?_⟩
    have h1 : iteratedFDeriv ℝ m (fun y : ℝ³ => α • u₀ (α • y)) x =
        α • (α ^ m • iteratedFDeriv ℝ m u₀ (α • x)) := by
      rw [iteratedFDeriv_const_smul_apply'
        (hcd_comp.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
      have hcomp := congrFun (iteratedFDeriv_comp_const_smul (i := m) (f := u₀) α
        (hu₀.smooth.of_le (WithTop.coe_le_coe.mpr le_top))) x
      rw [hcomp]
    rw [h1, norm_smul, norm_smul, Real.norm_of_nonneg hα0.le,
      Real.norm_of_nonneg (pow_nonneg hα0.le m)]
    have h1x_pos : 0 < 1 + ‖x‖ := by positivity
    have h1x_ge1 : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
    have h1ax_pos : 0 < 1 + ‖α • x‖ := by positivity
    have hax_ge : α * (1 + ‖x‖) ≤ 1 + ‖α • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hα0.le]
      nlinarith
    have hpow_le : α ^ K' * (1 + ‖x‖) ^ K' ≤ (1 + ‖α • x‖) ^ K' := by
      rw [← Real.mul_rpow hα0.le h1x_pos.le]
      exact Real.rpow_le_rpow (by positivity) hax_ge hK'0
    have hpow_K : (1 + ‖x‖) ^ K ≤ (1 + ‖x‖) ^ K' :=
      Real.rpow_le_rpow_of_exponent_le h1x_ge1 hKK'
    have hpow_comb : α ^ K' * (1 + ‖x‖) ^ K ≤ (1 + ‖α • x‖) ^ K' :=
      (mul_le_mul_of_nonneg_left hpow_K (Real.rpow_nonneg hα0.le K')).trans hpow_le
    have hinv_le : 1 / (1 + ‖α • x‖) ^ K' ≤ α ^ (-K') / (1 + ‖x‖) ^ K := by
      have heq : α ^ (-K') / (1 + ‖x‖) ^ K = 1 / (α ^ K' * (1 + ‖x‖) ^ K) := by
        rw [Real.rpow_neg hα0.le]
        ring
      rw [heq]
      exact one_div_le_one_div_of_le (by positivity) hpow_comb
    have hdec : ‖iteratedFDeriv ℝ m u₀ (α • x)‖ ≤ max C₀ 0 * (α ^ (-K') / (1 + ‖x‖) ^ K) := by
      calc ‖iteratedFDeriv ℝ m u₀ (α • x)‖
          ≤ C₀ / (1 + ‖α • x‖) ^ K' := hC₀ (α • x)
        _ ≤ max C₀ 0 / (1 + ‖α • x‖) ^ K' :=
            div_le_div_of_nonneg_right (le_max_left C₀ 0) (by positivity)
        _ = max C₀ 0 * (1 / (1 + ‖α • x‖) ^ K') := by ring
        _ ≤ max C₀ 0 * (α ^ (-K') / (1 + ‖x‖) ^ K) :=
            mul_le_mul_of_nonneg_left hinv_le (le_max_right C₀ 0)
    calc α * (α ^ m * ‖iteratedFDeriv ℝ m u₀ (α • x)‖)
        = α ^ (m + 1) * ‖iteratedFDeriv ℝ m u₀ (α • x)‖ := by ring
      _ ≤ α ^ (m + 1) * (max C₀ 0 * (α ^ (-K') / (1 + ‖x‖) ^ K)) :=
          mul_le_mul_of_nonneg_left hdec (pow_nonneg hα0.le (m + 1))
      _ = max C₀ 0 * α ^ (m + 1) * α ^ (-K') / (1 + ‖x‖) ^ K := by ring

private lemma laplacian_rescale {f : ℝ³ → ℝ³} (hf : ContDiff ℝ ∞ f) (α : ℝ) (x : ℝ³) :
    Δ (fun y : ℝ³ => α • f (α • y)) x = α ^ 3 • Δ f (α • x) := by
  have h1 := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis
    (fun y : ℝ³ => α • f (α • y))) x
  have h2 := congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis f) (α • x)
  rw [h1, h2, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hcd_comp : ContDiff ℝ ∞ (fun y : ℝ³ => f (α • y)) := hf.comp (contDiff_id.const_smul α)
  rw [iteratedFDeriv_const_smul_apply' (hcd_comp.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
  have hcomp := congrFun (iteratedFDeriv_comp_const_smul (i := 2) (f := f) α
    (hf.of_le (WithTop.coe_le_coe.mpr le_top))) x
  rw [hcomp]
  simp only [smul_apply, smul_smul]
  congr 1
  ring

private lemma gradient_rescale {f : ℝ³ → ℝ} (hf : ContDiff ℝ ∞ f) (α : ℝ) (x : ℝ³) :
    gradient (fun y : ℝ³ => α ^ 2 * f (α • y)) x = α ^ 3 • gradient f (α • x) := by
  have hcd_comp : ContDiff ℝ ∞ (fun y : ℝ³ => f (α • y)) := hf.comp (contDiff_id.const_smul α)
  have hd_comp : DifferentiableAt ℝ (fun y : ℝ³ => f (α • y)) x :=
    hcd_comp.differentiable (by simp) x
  simp only [gradient, ← smul_eq_mul]
  rw [fderiv_fun_const_smul hd_comp (α ^ 2), fderiv_comp_smul (f := f) α, smul_smul, map_smul]
  have hpow : α ^ 2 * α = α ^ 3 := by ring
  rw [hpow]

private lemma derivWithin_time_rescale_Ico2 {f : ℝ → ℝ³} {T α t : ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ico 0 T)) (hα : 0 < α) (ht : t ∈ Ico (0 : ℝ) 2) (hT : α ^ 2 * 2 = T) :
    derivWithin (fun s : ℝ => α • f (α ^ 2 * s)) (Ici 0) t =
      α ^ 3 • derivWithin f (Ici 0) (α ^ 2 * t) := by
  have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
  have hts : α ^ 2 * t ∈ Ico 0 T := ⟨mul_nonneg hα2.le ht.1, by nlinarith [ht.2, hT]⟩
  have hnhdsT : Ico 0 T ∈ 𝓝[Ici 0] (α ^ 2 * t) :=
    inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hts.2)
  have hd_f : DifferentiableWithinAt ℝ f (Ici 0) (α ^ 2 * t) :=
    (hf.differentiableOn (by simp) (α ^ 2 * t) hts).mono_of_mem_nhdsWithin hnhdsT
  have hd_mul : HasDerivWithinAt (fun s : ℝ => α ^ 2 * s) (α ^ 2) (Ici 0) t := by
    have h := ((α ^ 2 • ContinuousLinearMap.id ℝ ℝ).hasFDerivAt (x := t)).hasDerivAt.hasDerivWithinAt
      (s := Ici 0)
    have hfn : (⇑(α ^ 2 • ContinuousLinearMap.id ℝ ℝ)) = fun s : ℝ => α ^ 2 * s :=
      funext (fun _ => rfl)
    rw [hfn] at h
    simpa only [mul_one] using h
  have hmaps : MapsTo (fun s : ℝ => α ^ 2 * s) (Ici 0) (Ici 0) :=
    fun s hs => mul_nonneg hα2.le hs
  have hd_comp : HasDerivWithinAt (fun s : ℝ => f (α ^ 2 * s))
      (α ^ 2 • derivWithin f (Ici 0) (α ^ 2 * t)) (Ici 0) t := by
    have hcomp := HasDerivWithinAt.scomp t (hd_f.hasDerivWithinAt) hd_mul hmaps
    simpa only [Function.comp_def, smul_eq_mul] using hcomp
  have hd_all : HasDerivWithinAt (fun s : ℝ => α • f (α ^ 2 * s))
      (α • (α ^ 2 • derivWithin f (Ici 0) (α ^ 2 * t))) (Ici 0) t := by
    have h := ((α • ContinuousLinearMap.id ℝ ℝ³).hasFDerivAt
      (x := f (α ^ 2 * t))).comp_hasDerivWithinAt t hd_comp
    simpa only [Function.comp_def, smul_apply, ContinuousLinearMap.id_apply] using h
  rw [hd_all.derivWithin (uniqueDiffOn_Ici 0 t ht.1), smul_smul]
  congr 1
  ring

private noncomputable def householderEquiv (u : ℝ³) (hu : ‖u‖ = 1) : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
  let φ : ℝ³ →ₗ[ℝ] ℝ³ :=
    { toFun := fun y => y - (2 * ⟪u, y⟫) • u
      map_add' := fun x y => by
        rw [inner_add_right, mul_add, add_smul]
        abel
      map_smul' := fun c y => by
        simp only [RingHom.id_apply, inner_smul_right, smul_sub, smul_smul]
        ring_nf }
  have hinv : ∀ y : ℝ³, φ (φ y) = y := by
    intro y
    change (y - (2 * ⟪u, y⟫) • u) - (2 * ⟪u, y - (2 * ⟪u, y⟫) • u⟫) • u = y
    have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    rw [inner_sub_right, inner_smul_right, huu, mul_one]
    have hsc : (2 * (⟪u, y⟫ - 2 * ⟪u, y⟫)) = -(2 * ⟪u, y⟫) := by ring
    rw [hsc, neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hnorm : ∀ y : ℝ³, ‖φ y‖ = ‖y‖ := by
    intro y
    have hsq : ‖φ y‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      change ⟪y - (2 * ⟪u, y⟫) • u, y - (2 * ⟪u, y⟫) • u⟫ = ⟪y, y⟫
      have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, huu, real_inner_comm y u]
      simp only [conj_trivial]
      ring
    nlinarith [norm_nonneg (φ y), norm_nonneg y]
  { toLinearEquiv := LinearEquiv.ofLinearMap φ φ (LinearMap.ext hinv) (LinearMap.ext hinv)
    norm_map' := hnorm }

private lemma exists_align_isometry (a : ℝ³) (ha : a ≠ 0) :
    ∃ L : ℝ³ ≃ₗᵢ[ℝ] ℝ³, 0 < (L a) 0 ∧ (L a) 1 = 0 ∧ (L a) 2 = 0 := by
  let e0 : ℝ³ := PiLp.single 2 (0 : Fin 3) (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by
    dsimp [e0]
    rw [PiLp.norm_single, norm_one]
  have he0_0 : e0.ofLp 0 = 1 := by
    change Pi.single (M := fun _ : Fin 3 => ℝ) (0 : Fin 3) (1 : ℝ) 0 = 1
    exact Pi.single_eq_same (M := fun _ : Fin 3 => ℝ) (0 : Fin 3) (1 : ℝ)
  have he0_1 : e0.ofLp 1 = 0 := by
    change Pi.single (M := fun _ : Fin 3 => ℝ) (0 : Fin 3) (1 : ℝ) 1 = 0
    exact Pi.single_eq_of_ne (M := fun _ : Fin 3 => ℝ) (by decide) (1 : ℝ)
  have he0_2 : e0.ofLp 2 = 0 := by
    change Pi.single (M := fun _ : Fin 3 => ℝ) (0 : Fin 3) (1 : ℝ) 2 = 0
    exact Pi.single_eq_of_ne (M := fun _ : Fin 3 => ℝ) (by decide) (1 : ℝ)
  by_cases hEq : a = ‖a‖ • e0
  · refine ⟨LinearIsometryEquiv.refl ℝ ℝ³, ?_, ?_, ?_⟩
    · change 0 < a.ofLp 0
      rw [hEq]
      change 0 < ‖a‖ * e0.ofLp 0
      rw [he0_0, mul_one]
      exact norm_pos_iff.mpr ha
    · change a.ofLp 1 = 0
      rw [hEq]
      change ‖a‖ * e0.ofLp 1 = 0
      rw [he0_1, mul_zero]
    · change a.ofLp 2 = 0
      rw [hEq]
      change ‖a‖ * e0.ofLp 2 = 0
      rw [he0_2, mul_zero]
  · let w : ℝ³ := a - ‖a‖ • e0
    have hw : w ≠ 0 := sub_ne_zero.mpr hEq
    let u : ℝ³ := (‖w‖⁻¹) • w
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
    have hLa : householderEquiv u hu a = ‖a‖ • e0 := by
      change a - (2 * ⟪u, a⟫) • u = ‖a‖ • e0
      have hwa : 2 * ⟪w, a⟫ = ‖w‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        change 2 * ⟪a - ‖a‖ • e0, a⟫ = ⟪a - ‖a‖ • e0, a - ‖a‖ • e0⟫
        rw [inner_sub_left, inner_sub_left, inner_sub_right, inner_sub_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he0_norm,
          real_inner_comm a e0]
        simp only [conj_trivial]
        ring
      have hstep : (2 * ⟪u, a⟫) • u = w := by
        dsimp [u]
        rw [inner_smul_left, conj_trivial, smul_smul]
        have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
        have hscalar : 2 * (‖w‖⁻¹ * ⟪w, a⟫) * ‖w‖⁻¹ = 1 := by
          have h1 : 2 * ⟪w, a⟫ = ‖w‖ * ‖w‖ := by rw [hwa, sq]
          field_simp [hnw]
          linarith
        rw [hscalar, one_smul]
      rw [hstep]
      dsimp [w]
      abel
    refine ⟨householderEquiv u hu, ?_, ?_, ?_⟩
    · rw [hLa]
      change 0 < ‖a‖ * e0.ofLp 0
      rw [he0_0, mul_one]
      exact norm_pos_iff.mpr ha
    · rw [hLa]
      change ‖a‖ * e0.ofLp 1 = 0
      rw [he0_1, mul_zero]
    · rw [hLa]
      change ‖a‖ * e0.ofLp 2 = 0
      rw [he0_2, mul_zero]

private lemma fderiv_comp_isometry_right {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℝ³ ≃ₗᵢ[ℝ] ℝ³) {f : ℝ³ → F} {x : ℝ³} (hf : DifferentiableAt ℝ f (L.symm x)) :
    fderiv ℝ (fun y : ℝ³ => f (L.symm y)) x =
      (fderiv ℝ f (L.symm x)).comp L.symm.toContinuousLinearMap :=
  (hf.hasFDerivAt.comp x L.symm.toContinuousLinearMap.hasFDerivAt).fderiv

private lemma fderiv_conj_isometry (L : ℝ³ ≃ₗᵢ[ℝ] ℝ³) {f : ℝ³ → ℝ³} {x : ℝ³}
    (hf : DifferentiableAt ℝ f (L.symm x)) :
    fderiv ℝ (fun y : ℝ³ => L (f (L.symm y))) x =
      L.toContinuousLinearMap.comp
        ((fderiv ℝ f (L.symm x)).comp L.symm.toContinuousLinearMap) := by
  have h1 : (fun y : ℝ³ => L (f (L.symm y))) =
      L.toContinuousLinearEquiv ∘ (fun y => f (L.symm y)) := rfl
  rw [h1, ContinuousLinearEquiv.comp_fderiv]
  congr 1
  exact fderiv_comp_isometry_right L hf

private lemma divergence_conj_isometry (L : ℝ³ ≃ₗᵢ[ℝ] ℝ³) {f : ℝ³ → ℝ³} {x : ℝ³}
    (hf : DifferentiableAt ℝ f (L.symm x)) :
    ∇⬝ (fun y : ℝ³ => L (f (L.symm y))) x = ∇⬝ f (L.symm x) := by
  rw [divergence, divergence, fderiv_conj_isometry L hf]
  change LinearMap.trace ℝ ℝ³
    ((L.toLinearEquiv : ℝ³ →ₗ[ℝ] ℝ³).comp
      ((fderiv ℝ f (L.symm x)).toLinearMap.comp (L.symm.toLinearEquiv : ℝ³ →ₗ[ℝ] ℝ³))) =
    LinearMap.trace ℝ ℝ³ (fderiv ℝ f (L.symm x)).toLinearMap
  exact LinearMap.trace_conj' (fderiv ℝ f (L.symm x)).toLinearMap L.toLinearEquiv

private lemma gradient_conj_isometry (L : ℝ³ ≃ₗᵢ[ℝ] ℝ³) {f : ℝ³ → ℝ} {x : ℝ³}
    (hf : DifferentiableAt ℝ f (L.symm x)) :
    gradient (fun y : ℝ³ => f (L.symm y)) x = L (gradient f (L.symm x)) := by
  apply ext_inner_right ℝ
  intro v
  rw [gradient, toDual_symm_apply, fderiv_comp_isometry_right L hf,
    ContinuousLinearMap.comp_apply]
  have hsymm : ⟪L (gradient f (L.symm x)), v⟫ = ⟪gradient f (L.symm x), L.symm v⟫ := by
    have h := L.inner_map_map (gradient f (L.symm x)) (L.symm v)
    simpa only [LinearIsometryEquiv.apply_symm_apply] using h
  rw [hsymm, gradient, toDual_symm_apply]
  rfl

private lemma laplacian_conj_isometry (L : ℝ³ ≃ₗᵢ[ℝ] ℝ³) {f : ℝ³ → ℝ³} (hf : ContDiff ℝ ∞ f)
    (x : ℝ³) :
    Δ (fun y : ℝ³ => L (f (L.symm y))) x = L (Δ f (L.symm x)) := by
  have hleft := congrFun (InnerProductSpace.laplacian_CLE_comp_left
    (l := L.toContinuousLinearEquiv) (f := fun y => f (L.symm y))) x
  change Δ (L.toContinuousLinearEquiv ∘ fun y => f (L.symm y)) x = L (Δ f (L.symm x))
  rw [hleft]
  change L (Δ (fun y => f (L.symm y)) x) = L (Δ f (L.symm x))
  congr 1
  let b := stdOrthonormalBasis ℝ ℝ³
  let b' := b.map L.symm
  have h1 := congrFun
    (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (fun y => f (L.symm y)) b) x
  have h2 := congrFun
    (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b') (L.symm x)
  rw [h1, h2]
  apply Finset.sum_congr rfl
  intro i _
  have hcomp := L.symm.toContinuousLinearMap.iteratedFDeriv_comp_right
    (f := f) (i := 2) (hf.of_le (WithTop.coe_le_coe.mpr le_top)) x le_rfl
  change iteratedFDeriv ℝ 2 (f ∘ L.symm.toContinuousLinearMap) x ![b i, b i] = _
  rw [hcomp]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, b', OrthonormalBasis.map_apply]
  congr 1
  ext j
  fin_cases j <;> rfl

private lemma norm_iteratedFDeriv_conj_isometry (L : ℝ³ ≃ₗᵢ[ℝ] ℝ³) {f : ℝ³ → ℝ³}
    (hf : ContDiff ℝ ∞ f) (m : ℕ) (x : ℝ³) :
    ‖iteratedFDeriv ℝ m (fun y : ℝ³ => L (f (L.symm y))) x‖ =
      ‖iteratedFDeriv ℝ m f (L.symm x)‖ := by
  have hcd : ContDiff ℝ ∞ (fun y : ℝ³ => f (L.symm y)) :=
    hf.comp L.symm.toContinuousLinearEquiv.contDiff
  have h1 : iteratedFDeriv ℝ m (fun y : ℝ³ => L (f (L.symm y))) x =
      L.toContinuousLinearMap.compContinuousMultilinearMap
        (iteratedFDeriv ℝ m (fun y => f (L.symm y)) x) :=
    L.toContinuousLinearMap.iteratedFDeriv_comp_left
      (hcd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) le_rfl
  have h2 : iteratedFDeriv ℝ m (fun y : ℝ³ => f (L.symm y)) x =
      (iteratedFDeriv ℝ m f (L.symm x)).compContinuousLinearMap
        (fun _ => L.symm.toContinuousLinearMap) :=
    L.symm.toContinuousLinearMap.iteratedFDeriv_comp_right
      (f := f) (i := m) (hf.of_le (WithTop.coe_le_coe.mpr le_top)) x le_rfl
  rw [h1, h2]
  apply le_antisymm
  · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) (fun v => ?_)
    simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    change ‖L ((iteratedFDeriv ℝ m f (L.symm x)) (fun j => L.symm (v j)))‖ ≤ _
    rw [L.norm_map]
    calc ‖(iteratedFDeriv ℝ m f (L.symm x)) (fun j => L.symm (v j))‖
        ≤ ‖iteratedFDeriv ℝ m f (L.symm x)‖ * ∏ j, ‖L.symm (v j)‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ m f (L.symm x)‖ * ∏ j, ‖v j‖ := by
          simp only [LinearIsometryEquiv.norm_map]
  · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) (fun v => ?_)
    have hL := ContinuousMultilinearMap.le_opNorm
      (L.toContinuousLinearMap.compContinuousMultilinearMap
        ((iteratedFDeriv ℝ m f (L.symm x)).compContinuousLinearMap
          (fun _ => L.symm.toContinuousLinearMap)))
      (fun j => L (v j))
    simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply] at hL
    have heq : (fun j => L.symm.toContinuousLinearMap (L (v j))) = v := by
      funext j
      exact L.symm_apply_apply (v j)
    rw [heq] at hL
    change ‖L ((iteratedFDeriv ℝ m f (L.symm x)) v)‖ ≤ _ at hL
    rw [L.norm_map] at hL
    simpa only [LinearIsometryEquiv.norm_map] using hL

private lemma initialVelocityConditionDecay_conj_isometry (L : ℝ³ ≃ₗᵢ[ℝ] ℝ³) {u₀ : ℝ³ → ℝ³}
    (hu₀ : InitialVelocityConditionDecay u₀) :
    InitialVelocityConditionDecay (fun x : ℝ³ => L (u₀ (L.symm x))) := by
  have hsm : ContDiff ℝ ∞ (fun x : ℝ³ => L (u₀ (L.symm x))) :=
    L.toContinuousLinearEquiv.contDiff.comp (hu₀.smooth.comp L.symm.toContinuousLinearEquiv.contDiff)
  refine ⟨⟨fun x => ?_, hsm⟩, fun m K => ?_⟩
  · rw [divergence_conj_isometry L (hu₀.smooth.differentiable (by simp) (L.symm x)), hu₀.div_free]
  · obtain ⟨C, hC⟩ := hu₀.decay m K
    refine ⟨C, fun x => ?_⟩
    rw [norm_iteratedFDeriv_conj_isometry L hu₀.smooth m x]
    simpa only [LinearIsometryEquiv.norm_map] using hC (L.symm x)

private lemma parabolic_scale_to_two {u₀ : ℝ³ → ℝ³} (hu₀ : InitialVelocityConditionDecay u₀)
    (hu₀_ne : u₀ 0 ≠ 0) (hu₀_L2 : 1 < eLpNorm u₀ 2 volume)
    {T : ℝ} (hT : 0 < T) (hT2 : T ≤ 2) {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
    (hpde : ∀ x, ∀ t ∈ Ico 0 T,
      derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
        Δ (v · t) x - gradient (p · t) x)
    (hdiv : ∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0)
    (hinit : ∀ x, v x 0 = u₀ x)
    (hv_sm : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hp_sm : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T))
    (hHm : ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',
      eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) :
    let α := Real.sqrt (T / 2)
    let u1 : ℝ³ → ℝ³ := fun x => α • u₀ (α • x)
    let v1 : ℝ³ → ℝ → ℝ³ := fun x t => α • v (α • x) (α ^ 2 * t)
    let p1 : ℝ³ → ℝ → ℝ := fun x t => α ^ 2 * p (α • x) (α ^ 2 * t)
    InitialVelocityConditionDecay u1 ∧ u1 0 ≠ 0 ∧ 1 < eLpNorm u1 2 volume ∧
    ((∀ x, ∀ t ∈ Ico (0 : ℝ) 2,
        derivWithin (v1 x ·) (Ici 0) t + fderiv ℝ (v1 · t) x (v1 x t) =
          Δ (v1 · t) x - gradient (p1 · t) x) ∧
      (∀ x, ∀ t ∈ Ico (0 : ℝ) 2, ∇⬝ (v1 · t) x = 0) ∧ (∀ x, v1 x 0 = u1 x) ∧
      ContDiffOn ℝ ∞ (↿v1) (univ ×ˢ Ico (0 : ℝ) 2) ∧
      ContDiffOn ℝ ∞ (↿p1) (univ ×ˢ Ico (0 : ℝ) 2) ∧
      ∀ m : ℕ, ∀ T' < (2 : ℝ), ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) T',
        eLpNorm (iteratedFDeriv ℝ m (v1 · t)) 2 volume ≤ ENNReal.ofReal C) ∧
    (∀ t ∈ Ico 0 T, eLpNorm (v · t) 3 volume = eLpNorm (v1 · (2 * t / T)) 3 volume) := by
  intro α u1 v1 p1
  have hT2_pos : 0 < T / 2 := by linarith
  have hα0 : 0 < α := Real.sqrt_pos.mpr hT2_pos
  have hα1 : α ≤ 1 := by
    dsimp [α]
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hα2 : α ^ 2 * 2 = T := by
    dsimp [α]
    rw [Real.sq_sqrt hT2_pos.le]
    ring
  have hu1_dec : InitialVelocityConditionDecay u1 :=
    initialVelocityConditionDecay_scale_le1 hu₀ hα0 hα1
  have hu1_ne : u1 0 ≠ 0 := by
    dsimp [u1]
    rw [smul_zero]
    exact smul_ne_zero hα0.ne' hu₀_ne
  have hu1_L2 : 1 < eLpNorm u1 2 volume := by
    have heq := eLpNorm_comp_smul_R3 (f := u₀) hα0 α (p := 2) (by norm_num) (by norm_num)
    change 1 < eLpNorm (fun x => α • u₀ (α • x)) 2 volume
    rw [heq, abs_of_pos hα0]
    have hcoeff : 1 ≤ α * α ^ (-(3 : ℝ) / (2 : ℝ≥0∞).toReal) := by
      have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      rw [h2]
      calc (1 : ℝ)
          ≤ α ^ (-(1 : ℝ) / 2) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hα0 hα1 (by norm_num)
        _ = α ^ ((1 : ℝ) + -(3 : ℝ) / 2) := by congr 1; ring
        _ = α ^ (1 : ℝ) * α ^ (-(3 : ℝ) / 2) := Real.rpow_add hα0 _ _
        _ = α * α ^ (-(3 : ℝ) / 2) := by rw [Real.rpow_one]
    have h1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (α * α ^ (-(3 : ℝ) / (2 : ℝ≥0∞).toReal)) := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hcoeff
    calc (1 : ℝ≥0∞)
        = 1 * 1 := (one_mul 1).symm
      _ < 1 * eLpNorm u₀ 2 volume := by rw [one_mul, one_mul]; exact hu₀_L2
      _ ≤ ENNReal.ofReal (α * α ^ (-(3 : ℝ) / (2 : ℝ≥0∞).toReal)) * eLpNorm u₀ 2 volume :=
          mul_le_mul_left h1le _
  have hmap : ContDiffOn ℝ ∞ (fun z : ℝ³ × ℝ => (α • z.1, α ^ 2 * z.2))
      (univ ×ˢ Ico (0 : ℝ) 2) :=
    (contDiffOn_fst.const_smul α).prodMk (contDiffOn_const.mul contDiffOn_snd)
  have hmaps : MapsTo (fun z : ℝ³ × ℝ => (α • z.1, α ^ 2 * z.2))
      (univ ×ˢ Ico (0 : ℝ) 2) (univ ×ˢ Ico 0 T) := fun z hz =>
    ⟨mem_univ _, mul_nonneg (sq_nonneg α) hz.2.1, by nlinarith [hz.2.2, hα2, sq_pos_of_pos hα0]⟩
  have hv1_sm : ContDiffOn ℝ ∞ (↿v1) (univ ×ˢ Ico (0 : ℝ) 2) := (hv_sm.comp hmap hmaps).const_smul α
  have hp1_sm : ContDiffOn ℝ ∞ (↿p1) (univ ×ˢ Ico (0 : ℝ) 2) := contDiffOn_const.mul (hp_sm.comp hmap hmaps)
  refine ⟨hu1_dec, hu1_ne, hu1_L2, ⟨?_, ?_, ?_, hv1_sm, hp1_sm, ?_⟩, ?_⟩
  · intro x t ht
    have htT : α ^ 2 * t ∈ Ico 0 T :=
      ⟨mul_nonneg (sq_nonneg α) ht.1, by nlinarith [ht.2, hα2, sq_pos_of_pos hα0]⟩
    have hv_t : ContDiff ℝ ∞ (v · (α ^ 2 * t)) := contDiffOn_space hv_sm htT
    have hp_t : ContDiff ℝ ∞ (p · (α ^ 2 * t)) := contDiffOn_space hp_sm htT
    have hv_x : ContDiffOn ℝ ∞ (v (α • x) ·) (Ico 0 T) :=
      hv_sm.comp (contDiffOn_const.prodMk contDiffOn_id) (fun s hs => ⟨mem_univ _, hs⟩)
    have hdt : derivWithin (v1 x ·) (Ici 0) t =
        α ^ 3 • derivWithin (v (α • x) ·) (Ici 0) (α ^ 2 * t) :=
      derivWithin_time_rescale_Ico2 hv_x hα0 ht hα2
    have hconv : fderiv ℝ (v1 · t) x (v1 x t) =
        α ^ 3 • fderiv ℝ (v · (α ^ 2 * t)) (α • x) (v (α • x) (α ^ 2 * t)) := by
      have hcd : ContDiff ℝ ∞ (fun y : ℝ³ => v (α • y) (α ^ 2 * t)) :=
        hv_t.comp (contDiff_id.const_smul α)
      have hd : DifferentiableAt ℝ (fun y : ℝ³ => v (α • y) (α ^ 2 * t)) x :=
        hcd.differentiable (by simp) x
      change fderiv ℝ (fun y : ℝ³ => α • v (α • y) (α ^ 2 * t)) x (α • v (α • x) (α ^ 2 * t)) = _
      rw [fderiv_fun_const_smul hd α,
        fderiv_comp_smul (f := fun y : ℝ³ => v y (α ^ 2 * t)) α]
      simp only [smul_apply, map_smul, smul_smul]
      congr 1
      ring
    have hlap : Δ (v1 · t) x = α ^ 3 • Δ (v · (α ^ 2 * t)) (α • x) :=
      laplacian_rescale hv_t α x
    have hgrad : gradient (p1 · t) x = α ^ 3 • gradient (p · (α ^ 2 * t)) (α • x) :=
      gradient_rescale hp_t α x
    rw [hdt, hconv, hlap, hgrad, ← smul_add, ← smul_sub, hpde (α • x) (α ^ 2 * t) htT]
  · intro x t ht
    have htT : α ^ 2 * t ∈ Ico 0 T :=
      ⟨mul_nonneg (sq_nonneg α) ht.1, by nlinarith [ht.2, hα2, sq_pos_of_pos hα0]⟩
    have hv_t : ContDiff ℝ ∞ (v · (α ^ 2 * t)) := contDiffOn_space hv_sm htT
    have hcd : ContDiff ℝ ∞ (fun y : ℝ³ => v (α • y) (α ^ 2 * t)) :=
      hv_t.comp (contDiff_id.const_smul α)
    have hd : DifferentiableAt ℝ (fun y : ℝ³ => v (α • y) (α ^ 2 * t)) x :=
      hcd.differentiable (by simp) x
    change ∇⬝ (fun y : ℝ³ => α • v (α • y) (α ^ 2 * t)) x = 0
    rw [divergence_smul α hd, divergence,
      fderiv_comp_smul (f := fun y : ℝ³ => v y (α ^ 2 * t)) α]
    have htr : ((α • fderiv ℝ (fun y : ℝ³ => v y (α ^ 2 * t)) (α • x)).trace ℝ ℝ³) =
        α * (fderiv ℝ (fun y : ℝ³ => v y (α ^ 2 * t)) (α • x)).trace ℝ ℝ³ := by
      change (LinearMap.trace ℝ ℝ³)
        (α • (fderiv ℝ (fun y : ℝ³ => v y (α ^ 2 * t)) (α • x)).toLinearMap) = _
      rw [map_smul, smul_eq_mul]
    rw [htr, show (fderiv ℝ (fun y : ℝ³ => v y (α ^ 2 * t)) (α • x)).trace ℝ ℝ³ = 0 from
      hdiv (α • x) (α ^ 2 * t) htT, mul_zero, mul_zero]
  · intro x
    dsimp [v1, u1]
    rw [mul_zero, hinit]
  · intro m T' hT'2
    obtain ⟨C0, hC0⟩ := hHm m (α ^ 2 * T') (by nlinarith [hα2, hT'2, sq_pos_of_pos hα0])
    refine ⟨max C0 0 * (α ^ (m + 1) * α ^ (-(3 : ℝ) / 2)), fun t ht => ?_⟩
    have htT : α ^ 2 * t ∈ Ico 0 T := by
      refine ⟨mul_nonneg (sq_nonneg α) ht.1, ?_⟩
      have : t < 2 := lt_of_le_of_lt ht.2 hT'2
      nlinarith [hα2, sq_pos_of_pos hα0]
    have hv_t : ContDiff ℝ ∞ (fun y : ℝ³ => v y (α ^ 2 * t)) := contDiffOn_space hv_sm htT
    have hcd : ContDiff ℝ ∞ (fun y : ℝ³ => v (α • y) (α ^ 2 * t)) :=
      hv_t.comp (contDiff_id.const_smul α)
    have hfun : iteratedFDeriv ℝ m (v1 · t) =
        fun x : ℝ³ => (α ^ (m + 1)) • iteratedFDeriv ℝ m (fun y : ℝ³ => v y (α ^ 2 * t)) (α • x) := by
      funext x
      change iteratedFDeriv ℝ m (fun y : ℝ³ => α • v (α • y) (α ^ 2 * t)) x = _
      rw [iteratedFDeriv_const_smul_apply' (hcd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
      have hcomp := congrFun (iteratedFDeriv_comp_const_smul (i := m)
        (f := fun y : ℝ³ => v y (α ^ 2 * t)) α
        (hv_t.of_le (WithTop.coe_le_coe.mpr le_top))) x
      rw [hcomp, smul_smul]
      congr 1
      ring
    rw [hfun, eLpNorm_comp_smul_R3 hα0 (α ^ (m + 1)) (by norm_num) (by norm_num),
      abs_of_pos (pow_pos hα0 (m + 1)), show (2 : ℝ≥0∞).toReal = 2 by norm_num]
    have ht_icc : α ^ 2 * t ∈ Icc 0 (α ^ 2 * T') :=
      ⟨mul_nonneg (sq_nonneg α) ht.1, mul_le_mul_of_nonneg_left ht.2 (sq_nonneg α)⟩
    calc ENNReal.ofReal (α ^ (m + 1) * α ^ (-(3 : ℝ) / 2)) *
            eLpNorm (iteratedFDeriv ℝ m (fun y : ℝ³ => v y (α ^ 2 * t))) 2 volume
        ≤ ENNReal.ofReal (α ^ (m + 1) * α ^ (-(3 : ℝ) / 2)) * ENNReal.ofReal (max C0 0) :=
          mul_le_mul_right ((hC0 (α ^ 2 * t) ht_icc).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) _
      _ = ENNReal.ofReal (max C0 0 * (α ^ (m + 1) * α ^ (-(3 : ℝ) / 2))) := by
          rw [mul_comm, ← ENNReal.ofReal_mul (le_max_right C0 0)]
  · intro t ht
    have hfun : (v1 · (2 * t / T)) = fun x => α • v (α • x) t := by
      funext x
      dsimp [v1]
      have harg : α ^ 2 * (2 * t / T) = t := by
        have hTne : T ≠ 0 := hT.ne'
        calc α ^ 2 * (2 * t / T) = (α ^ 2 * 2) * t / T := by ring
          _ = T * t / T := by rw [hα2]
          _ = t := mul_div_cancel_left₀ t hTne
      rw [harg]
    rw [hfun, eLpNorm_comp_smul_R3 (f := fun x => v x t) hα0 α (p := 3) (by norm_num) (by norm_num),
      abs_of_pos hα0, show (3 : ℝ≥0∞).toReal = 3 by norm_num]
    have h1 : α * α ^ (-(3 : ℝ) / 3) = 1 := by
      rw [show -(3 : ℝ) / 3 = -1 by norm_num, Real.rpow_neg_one, mul_inv_cancel₀ hα0.ne']
    rw [h1, ENNReal.ofReal_one, one_mul]

private lemma isometry_conjugate_pde (L : ℝ³ ≃ₗᵢ[ℝ] ℝ³) {T : ℝ}
    {v1 : ℝ³ → ℝ → ℝ³} {p1 : ℝ³ → ℝ → ℝ}
    (hpde : ∀ x, ∀ t ∈ Ico 0 T,
      derivWithin (v1 x ·) (Ici 0) t + fderiv ℝ (v1 · t) x (v1 x t) =
        Δ (v1 · t) x - gradient (p1 · t) x)
    (hv1_sm : ContDiffOn ℝ ∞ (↿v1) (univ ×ˢ Ico 0 T))
    (hp1_sm : ContDiffOn ℝ ∞ (↿p1) (univ ×ˢ Ico 0 T)) :
    ∀ x, ∀ t ∈ Ico 0 T,
      derivWithin (fun s => L (v1 (L.symm x) s)) (Ici 0) t +
        fderiv ℝ (fun y => L (v1 (L.symm y) t)) x (L (v1 (L.symm x) t)) =
      Δ (fun y => L (v1 (L.symm y) t)) x - gradient (fun y => p1 (L.symm y) t) x := by
  intro x t ht
  have hv1_t : ContDiff ℝ ∞ (v1 · t) := contDiffOn_space hv1_sm ht
  have hp1_t : ContDiff ℝ ∞ (p1 · t) := contDiffOn_space hp1_sm ht
  have hnhds : Ico 0 T ∈ 𝓝[Ici 0] t := inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds ht.2)
  have hv1_x : ContDiffOn ℝ ∞ (v1 (L.symm x) ·) (Ico 0 T) :=
    hv1_sm.comp (contDiffOn_const.prodMk contDiffOn_id) (fun s hs => ⟨mem_univ _, hs⟩)
  have hd_v1 : DifferentiableWithinAt ℝ (v1 (L.symm x) ·) (Ici 0) t :=
    (hv1_x.differentiableOn (by simp) t ht).mono_of_mem_nhdsWithin hnhds
  have hdt : derivWithin (fun s => L (v1 (L.symm x) s)) (Ici 0) t =
      L (derivWithin (v1 (L.symm x) ·) (Ici 0) t) :=
    (L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hd_v1.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Ici 0 t ht.1)
  have hconv : fderiv ℝ (fun y => L (v1 (L.symm y) t)) x (L (v1 (L.symm x) t)) =
      L (fderiv ℝ (v1 · t) (L.symm x) (v1 (L.symm x) t)) := by
    rw [fderiv_conj_isometry L (hv1_t.differentiable (by simp) (L.symm x))]
    simp
  have hlap : Δ (fun y => L (v1 (L.symm y) t)) x = L (Δ (v1 · t) (L.symm x)) :=
    laplacian_conj_isometry L hv1_t x
  have hgrad : gradient (fun y => p1 (L.symm y) t) x = L (gradient (p1 · t) (L.symm x)) :=
    gradient_conj_isometry L (hp1_t.differentiable (by simp) (L.symm x))
  rw [hdt, hconv, hlap, hgrad, ← map_add, ← map_sub, hpde (L.symm x) t ht]

private lemma isometry_conjugate_Hm (L : ℝ³ ≃ₗᵢ[ℝ] ℝ³) {T : ℝ}
    {v1 : ℝ³ → ℝ → ℝ³}
    (hv1_sm : ContDiffOn ℝ ∞ (↿v1) (univ ×ˢ Ico 0 T))
    (hHm : ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',
      eLpNorm (iteratedFDeriv ℝ m (v1 · t)) 2 volume ≤ ENNReal.ofReal C) :
    ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',
      eLpNorm (iteratedFDeriv ℝ m (fun x => L (v1 (L.symm x) t))) 2 volume ≤ ENNReal.ofReal C := by
  intro m T' hT'
  obtain ⟨C0, hC0⟩ := hHm m T' hT'
  refine ⟨C0, fun t ht => ?_⟩
  have htT : t ∈ Ico 0 T := ⟨ht.1, lt_of_le_of_lt ht.2 hT'⟩
  have hv1_t : ContDiff ℝ ∞ (v1 · t) := contDiffOn_space hv1_sm htT
  have h1 : eLpNorm (iteratedFDeriv ℝ m (fun x => L (v1 (L.symm x) t))) 2 volume =
      eLpNorm (fun x => iteratedFDeriv ℝ m (v1 · t) (L.symm x)) 2 volume :=
    eLpNorm_congr_norm_ae (Filter.Eventually.of_forall
      (fun x => norm_iteratedFDeriv_conj_isometry L hv1_t m x))
  rw [h1, eLpNorm_comp_isometry L 2
    (hv1_t.continuous_iteratedFDeriv (m := m) (WithTop.coe_le_coe.mpr le_top)).aestronglyMeasurable]
  exact hC0 t ht

private lemma isometry_conjugate_smooth (L : ℝ³ ≃ₗᵢ[ℝ] ℝ³) {T : ℝ}
    {v1 : ℝ³ → ℝ → ℝ³} {p1 : ℝ³ → ℝ → ℝ}
    (hv1_sm : ContDiffOn ℝ ∞ (↿v1) (univ ×ˢ Ico 0 T))
    (hp1_sm : ContDiffOn ℝ ∞ (↿p1) (univ ×ˢ Ico 0 T)) :
    ContDiffOn ℝ ∞ (↿fun x t => L (v1 (L.symm x) t)) (univ ×ˢ Ico 0 T) ∧
    ContDiffOn ℝ ∞ (↿fun x t => p1 (L.symm x) t) (univ ×ˢ Ico 0 T) := by
  have hmap : ContDiffOn ℝ ∞ (fun z : ℝ³ × ℝ => (L.symm z.1, z.2)) (univ ×ˢ Ico 0 T) :=
    (L.symm.toContinuousLinearMap.contDiff.contDiffOn.comp contDiffOn_fst (mapsTo_univ _ _)).prodMk
      contDiffOn_snd
  have hmaps : MapsTo (fun z : ℝ³ × ℝ => (L.symm z.1, z.2))
      (univ ×ˢ Ico 0 T) (univ ×ˢ Ico 0 T) := fun z hz => ⟨mem_univ _, hz.2⟩
  exact ⟨L.toContinuousLinearMap.contDiff.contDiffOn.comp (hv1_sm.comp hmap hmaps) (mapsTo_univ _ _),
    hp1_sm.comp hmap hmaps⟩

private lemma isometry_conjugate_horizon (L : ℝ³ ≃ₗᵢ[ℝ] ℝ³) {T : ℝ}
    {u1 : ℝ³ → ℝ³} (hu1 : InitialVelocityConditionDecay u1)
    {v1 : ℝ³ → ℝ → ℝ³} {p1 : ℝ³ → ℝ → ℝ}
    (hpde : ∀ x, ∀ t ∈ Ico 0 T,
      derivWithin (v1 x ·) (Ici 0) t + fderiv ℝ (v1 · t) x (v1 x t) =
        Δ (v1 · t) x - gradient (p1 · t) x)
    (hdiv : ∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v1 · t) x = 0)
    (hinit : ∀ x, v1 x 0 = u1 x)
    (hv1_sm : ContDiffOn ℝ ∞ (↿v1) (univ ×ˢ Ico 0 T))
    (hp1_sm : ContDiffOn ℝ ∞ (↿p1) (univ ×ˢ Ico 0 T))
    (hHm : ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',
      eLpNorm (iteratedFDeriv ℝ m (v1 · t)) 2 volume ≤ ENNReal.ofReal C) :
    InitialVelocityConditionDecay (fun x => L (u1 (L.symm x))) ∧
    eLpNorm (fun x => L (u1 (L.symm x))) 2 volume = eLpNorm u1 2 volume ∧
    ((∀ x, ∀ t ∈ Ico 0 T,
        derivWithin (fun s => L (v1 (L.symm x) s)) (Ici 0) t +
          fderiv ℝ (fun y => L (v1 (L.symm y) t)) x (L (v1 (L.symm x) t)) =
            Δ (fun y => L (v1 (L.symm y) t)) x - gradient (fun y => p1 (L.symm y) t) x) ∧
      (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (fun y => L (v1 (L.symm y) t)) x = 0) ∧
      (∀ x, L (v1 (L.symm x) 0) = L (u1 (L.symm x))) ∧
      ContDiffOn ℝ ∞ (↿fun x t => L (v1 (L.symm x) t)) (univ ×ˢ Ico 0 T) ∧
      ContDiffOn ℝ ∞ (↿fun x t => p1 (L.symm x) t) (univ ×ˢ Ico 0 T) ∧
      ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',
        eLpNorm (iteratedFDeriv ℝ m (fun x => L (v1 (L.symm x) t))) 2 volume ≤ ENNReal.ofReal C) ∧
    (∀ t ∈ Ico 0 T,
      eLpNorm (fun x => L (v1 (L.symm x) t)) 3 volume = eLpNorm (v1 · t) 3 volume) := by
  obtain ⟨hv2_sm, hp2_sm⟩ := isometry_conjugate_smooth L hv1_sm hp1_sm
  refine ⟨initialVelocityConditionDecay_conj_isometry L hu1,
    eLpNorm_conj_isometry L 2 hu1.smooth.continuous.aestronglyMeasurable,
    ⟨isometry_conjugate_pde L hpde hv1_sm hp1_sm, ?_, fun x => by rw [hinit],
      hv2_sm, hp2_sm, isometry_conjugate_Hm L hv1_sm hHm⟩, ?_⟩
  · intro x t ht
    have hv1_t : ContDiff ℝ ∞ (v1 · t) := contDiffOn_space hv1_sm ht
    rw [divergence_conj_isometry L (hv1_t.differentiable (by simp) (L.symm x)), hdiv (L.symm x) t ht]
  · intro t ht
    have hv1_t : ContDiff ℝ ∞ (v1 · t) := contDiffOn_space hv1_sm ht
    exact eLpNorm_conj_isometry L (f := fun x => v1 x t) 3 hv1_t.continuous.aestronglyMeasurable

def H1 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →
    0 < (u₀ 0) 0 → (u₀ 0) 1 = 0 → (u₀ 0) 2 = 0 →
    1 < eLpNorm u₀ 2 volume →
    ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico (0 : ℝ) 2,
          derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
            Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico (0 : ℝ) 2, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico (0 : ℝ) 2) ∧
        ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico (0 : ℝ) 2) ∧
        ∀ m : ℕ, ∀ T' < (2 : ℝ), ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) T',
          eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) →
      ∃ C : ℝ, ∀ t ∈ Ico (0 : ℝ) 2, eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal C

def H2 : Prop :=
  ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →
    0 < (u₀ 0) 0 → (u₀ 0) 1 = 0 → (u₀ 0) 2 = 0 →
    1 < eLpNorm u₀ 2 volume →
    ∀ T : ℝ, 2 < T → ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T,
          derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
            Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧
        ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        ∀ m : ℕ, ∀ T' < T, ∃ C : ℝ, ∀ t ∈ Icc 0 T',
          eLpNorm (iteratedFDeriv ℝ m (v · t)) 2 volume ≤ ENNReal.ofReal C) →
      ∃ C : ℝ, ∀ t ∈ Ico 0 T, eLpNorm (v · t) 3 volume ≤ ENNReal.ofReal C

theorem main : H1 → H2 →
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 u₀ hu₀ hu₀_ne hu₀_L2 T hT _ v p ⟨hpde, hdiv, hinit, hv_sm, hp_sm, hHm⟩
  rcases le_or_gt T 2 with hT2 | hT2
  · obtain ⟨hu1_dec, hu1_ne, hu1_L2, ⟨hv1_pde, hv1_div, hv1_init, hv1_sm, hp1_sm, hv1_Hm⟩, hL3_1⟩ :=
      parabolic_scale_to_two hu₀ hu₀_ne hu₀_L2 hT hT2 hpde hdiv hinit hv_sm hp_sm hHm
    obtain ⟨L, hL0, hL1, hL2⟩ :=
      exists_align_isometry (Real.sqrt (T / 2) • u₀ (Real.sqrt (T / 2) • 0)) hu1_ne
    obtain ⟨hu2_dec, hu2_L2, hsys2, hL3_2⟩ :=
      isometry_conjugate_horizon L hu1_dec hv1_pde hv1_div hv1_init hv1_sm hp1_sm hv1_Hm
    have hu2_0 : 0 < (L (Real.sqrt (T / 2) • u₀ (Real.sqrt (T / 2) • L.symm 0))) 0 := by simpa using hL0
    have hu2_1 : (L (Real.sqrt (T / 2) • u₀ (Real.sqrt (T / 2) • L.symm 0))) 1 = 0 := by simpa using hL1
    have hu2_2 : (L (Real.sqrt (T / 2) • u₀ (Real.sqrt (T / 2) • L.symm 0))) 2 = 0 := by simpa using hL2
    obtain ⟨C, hC⟩ := h1 _ hu2_dec hu2_0 hu2_1 hu2_2 (hu2_L2 ▸ hu1_L2) _ _ hsys2
    refine ⟨C, fun t ht => ?_⟩
    have ht2 : 2 * t / T ∈ Ico (0 : ℝ) 2 := by
      refine ⟨div_nonneg (mul_nonneg (by norm_num) ht.1) hT.le, ?_⟩
      rw [div_lt_iff₀ hT]
      nlinarith [ht.2]
    rw [hL3_1 t ht, ← hL3_2 (2 * t / T) ht2]
    exact hC (2 * t / T) ht2
  · obtain ⟨L, hL0, hL1, hL2⟩ := exists_align_isometry (u₀ 0) hu₀_ne
    obtain ⟨hu2_dec, hu2_L2, hsys2, hL3_2⟩ :=
      isometry_conjugate_horizon L hu₀ hpde hdiv hinit hv_sm hp_sm hHm
    have hu2_0 : 0 < (L (u₀ (L.symm 0))) 0 := by simpa using hL0
    have hu2_1 : (L (u₀ (L.symm 0))) 1 = 0 := by simpa using hL1
    have hu2_2 : (L (u₀ (L.symm 0))) 2 = 0 := by simpa using hL2
    obtain ⟨C, hC⟩ := h2 _ hu2_dec hu2_0 hu2_1 hu2_2 (hu2_L2 ▸ hu₀_L2) T hT2 _ _ hsys2
    refine ⟨C, fun t ht => ?_⟩
    rw [← hL3_2 t ht]
    exact hC t ht

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R1_H2_R1_H2_R1_H2_R1_H3_R1
