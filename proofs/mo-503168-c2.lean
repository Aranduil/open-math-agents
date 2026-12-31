import OMAStatements.S_mo_503168_c2

open OMA.S_mo_503168_c2 MeasureTheory Metric

namespace OMA_mo_503168_c2_Proof

/-! ### Section 0: Basic Euclidean space, projection, and volume utilities -/

private lemma unit_ne_zero {n : ℕ} (u : sphere (0 : Euc (n + 1)) 1) :
    (u : Euc (n + 1)) ≠ 0 := by
  intro h
  have h1 : ‖(u : Euc (n + 1))‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  rw [h, norm_zero] at h1
  norm_num at h1

private lemma norm_unit {n : ℕ} (u : sphere (0 : Euc (n + 1)) 1) :
    ‖(u : Euc (n + 1))‖ = 1 :=
  mem_sphere_zero_iff_norm.mp u.2

private lemma unitBallVol_pos {n : ℕ} : 0 < unitBallVol n := by
  unfold unitBallVol
  refine ENNReal.toReal_pos ?_ measure_ball_lt_top.ne
  exact (isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩).ne'

private lemma unitSphereArea_pos {n : ℕ} : 0 < unitSphereArea n := by
  unfold unitSphereArea
  rw [Measure.toSphere_apply_univ]
  have hdim : Module.finrank ℝ (Euc (n + 1)) = n + 1 := by simp [Euc]
  rw [hdim]
  refine ENNReal.toReal_pos ?_ ?_
  · exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
      (isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩).ne'
  · exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_ball_lt_top.ne

private lemma projMap_self {n : ℕ} (u : sphere (0 : Euc (n + 1)) 1) :
    projMap u (u : Euc (n + 1)) = 0 := by
  unfold projMap
  simp [Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero]

private lemma norm_sq_projMap_add_inner_sq {n : ℕ} (u : sphere (0 : Euc (n + 1)) 1)
    (x : Euc (n + 1)) :
    ‖projMap u x‖ ^ 2 + (inner ℝ (u : Euc (n + 1)) x) ^ 2 = ‖x‖ ^ 2 := by
  set K : Submodule ℝ (Euc (n + 1)) := Submodule.span ℝ {(u : Euc (n + 1))}
  have hnorm_proj : ‖projMap u x‖ = ‖Kᗮ.starProjection x‖ := by
    have hex : Nonempty (Kᗮ ≃ₗᵢ[ℝ] Euc n) := by
      have hu := unit_ne_zero u
      have hfin : Module.finrank ℝ Kᗮ = n := by
        have hadd := Submodule.finrank_add_finrank_orthogonal K
        have hspan : Module.finrank ℝ K = 1 := finrank_span_singleton hu
        have htot : Module.finrank ℝ (Euc (n + 1)) = n + 1 := by simp [Euc]
        omega
      exact ⟨(stdOrthonormalBasis ℝ Kᗮ).repr.trans
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hfin))⟩
    let e : Kᗮ ≃ₗᵢ[ℝ] Euc n := Classical.choice hex
    have hval : projMap u x = e (Kᗮ.orthogonalProjectionOnto x) := rfl
    rw [hval, e.norm_map]
    rfl
  have hdecomp :
      (K.starProjection x : Euc (n + 1)) + (Kᗮ.starProjection x : Euc (n + 1)) = x :=
    Submodule.starProjection_add_starProjection_orthogonal x
  have horth :
      inner ℝ (K.starProjection x : Euc (n + 1)) (Kᗮ.starProjection x : Euc (n + 1)) = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.starProjection_apply_mem K x) (Submodule.starProjection_apply_mem Kᗮ x)
  have hpyth : ‖x‖ ^ 2 = ‖K.starProjection x‖ ^ 2 + ‖Kᗮ.starProjection x‖ ^ 2 := by
    conv_lhs => rw [← hdecomp]
    simp only [sq]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  have hK : ‖K.starProjection x‖ = |inner ℝ (u : Euc (n + 1)) x| := by
    simp [K, Submodule.starProjection_singleton, norm_unit u, norm_smul]
  rw [hnorm_proj, hpyth, hK, sq_abs, add_comm]

private lemma norm_projMap_le {n : ℕ} (u : sphere (0 : Euc (n + 1)) 1) (x : Euc (n + 1)) :
    ‖projMap u x‖ ≤ ‖x‖ := by
  have h := norm_sq_projMap_add_inner_sq u x
  have hle : ‖projMap u x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    nlinarith [sq_nonneg (inner ℝ (u : Euc (n + 1)) x)]
  nlinarith [norm_nonneg (projMap u x), norm_nonneg x]

private lemma projMap_surjective {n : ℕ} (u : sphere (0 : Euc (n + 1)) 1) :
    Function.Surjective (projMap u) := by
  intro y
  unfold projMap
  have hex : Nonempty ((Submodule.span ℝ {(u : Euc (n + 1))})ᗮ ≃ₗᵢ[ℝ] Euc n) := by
    have hu := unit_ne_zero u
    have hfin : Module.finrank ℝ (Submodule.span ℝ {(u : Euc (n + 1))})ᗮ = n := by
      have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {(u : Euc (n + 1))})
      have hspan : Module.finrank ℝ (Submodule.span ℝ {(u : Euc (n + 1))}) = 1 :=
        finrank_span_singleton hu
      have htot : Module.finrank ℝ (Euc (n + 1)) = n + 1 := by simp [Euc]
      omega
    exact ⟨(stdOrthonormalBasis ℝ (Submodule.span ℝ {(u : Euc (n + 1))})ᗮ).repr.trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hfin))⟩
  let e : (Submodule.span ℝ {(u : Euc (n + 1))})ᗮ ≃ₗᵢ[ℝ] Euc n := Classical.choice hex
  refine ⟨(e.symm y : Euc (n + 1)), ?_⟩
  simp only [ContinuousLinearMap.comp_apply]
  change e ((Submodule.span ℝ {(u : Euc (n + 1))})ᗮ.orthogonalProjectionOnto
    (e.symm y : Euc (n + 1))) = y
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (e.symm y)]
  exact e.apply_symm_apply y

private lemma projMap_exists_orthogonal_lift {n : ℕ} (u : sphere (0 : Euc (n + 1)) 1)
    (y : Euc n) :
    ∃ z : Euc (n + 1), projMap u z = y ∧ inner ℝ (u : Euc (n + 1)) z = 0 ∧ ‖z‖ = ‖y‖ := by
  obtain ⟨x, hx⟩ := projMap_surjective u y
  let z : Euc (n + 1) := x - inner ℝ (u : Euc (n + 1)) x • (u : Euc (n + 1))
  have hproj : projMap u z = y := by
    simp [z, map_sub, map_smul, projMap_self, hx]
  have hinner : inner ℝ (u : Euc (n + 1)) z = 0 := by
    simp [z, inner_sub_right, inner_smul_right, norm_unit u]
  have hnorm : ‖z‖ = ‖y‖ := by
    have hsq := norm_sq_projMap_add_inner_sq u z
    rw [hproj, hinner] at hsq
    nlinarith [norm_nonneg z, norm_nonneg y]
  exact ⟨z, hproj, hinner, hnorm⟩

private lemma isOpen_projMap_image {n : ℕ} (u : sphere (0 : Euc (n + 1)) 1)
    {U : Set (Euc (n + 1))} (hU : IsOpen U) :
    IsOpen (projMap u '' U) := by
  rw [Metric.isOpen_iff]
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
  refine ⟨r, hr, ?_⟩
  intro y' hy'
  obtain ⟨z, hz_proj, _, hz_norm⟩ := projMap_exists_orthogonal_lift u (y' - projMap u x)
  have hmem : x + z ∈ U := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hz_norm, ← dist_eq_norm]
    exact hy'
  exact ⟨x + z, hmem, by rw [map_add, hz_proj, add_sub_cancel]⟩

/-- Measure-preserving splitting `Euc (n + 1) ≃ᵐ Euc n × ℝ` separating the first `n` coordinates
from the last coordinate `Fin.last n`. -/
private noncomputable def splitEquiv (n : ℕ) : Euc (n + 1) ≃ᵐ Euc n × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans <|
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).trans <|
      (MeasurableEquiv.prodComm).trans <|
        MeasurableEquiv.prodCongr (MeasurableEquiv.toLp 2 (Fin n → ℝ)) (MeasurableEquiv.refl ℝ)

private lemma splitEquiv_apply_fst {n : ℕ} (x : Euc (n + 1)) (i : Fin n) :
    (splitEquiv n x).1 i = x i.castSucc := by
  simp [splitEquiv, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodCongr,
    MeasurableEquiv.prodComm, Fin.init]

private lemma splitEquiv_apply_snd {n : ℕ} (x : Euc (n + 1)) :
    (splitEquiv n x).2 = x (Fin.last n) := by
  simp [splitEquiv, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodCongr,
    MeasurableEquiv.prodComm]

private lemma splitEquiv_norm_sq {n : ℕ} (x : Euc (n + 1)) :
    ‖x‖ ^ 2 = ‖(splitEquiv n x).1‖ ^ 2 + ((splitEquiv n x).2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [splitEquiv_apply_fst, splitEquiv_apply_snd, Real.norm_eq_abs, sq_abs]

private lemma measurePreserving_splitEquiv (n : ℕ) :
    MeasurePreserving (splitEquiv n) volume volume := by
  unfold splitEquiv
  refine (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1))).trans ?_
  refine (MeasureTheory.volume_preserving_piFinSuccAbove
    (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).trans ?_
  refine (Measure.measurePreserving_swap).trans ?_
  exact MeasurePreserving.prod
    (PiLp.volume_preserving_toLp (Fin n))
    (MeasurePreserving.id volume)

/-! ### Section 1: Fundamental Spherical Integral -/

private noncomputable def sphereEquiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (T : E ≃ₗᵢ[ℝ] E) : sphere (0 : E) 1 ≃ᵐ sphere (0 : E) 1 where
  toFun u := ⟨T u.1, by simp [T.norm_map, mem_sphere_zero_iff_norm.mp u.2]⟩
  invFun u := ⟨T.symm u.1, by simp [T.symm.norm_map, mem_sphere_zero_iff_norm.mp u.2]⟩
  left_inv u := Subtype.ext (T.symm_apply_apply u.1)
  right_inv u := Subtype.ext (T.apply_symm_apply u.1)
  measurable_toFun :=
    (T.continuous.comp continuous_subtype_val).measurable.subtype_mk
  measurable_invFun :=
    (T.symm.continuous.comp continuous_subtype_val).measurable.subtype_mk

private lemma measurePreserving_sphereEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (T : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (sphereEquiv T) volume.toSphere volume.toSphere := by
  refine ⟨(sphereEquiv T).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (sphereEquiv T).measurable hs,
    Measure.toSphere_apply' volume hs,
    Measure.toSphere_apply' volume ((sphereEquiv T).measurable hs),
    ← Set.image2_smul, ← Set.image2_smul]
  have hset :
      Set.image2 (· • ·) (Set.Ioo (0 : ℝ) 1) (Subtype.val '' ((sphereEquiv T) ⁻¹' s)) =
        T ⁻¹' (Set.image2 (· • ·) (Set.Ioo (0 : ℝ) 1) (Subtype.val '' s)) := by
    ext x
    simp only [Set.mem_image2, Set.mem_image, Set.mem_preimage, sphereEquiv,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨r, hr, T u.1, ⟨⟨T u.1, by
        simp [T.norm_map, mem_sphere_zero_iff_norm.mp u.2]⟩, hu, rfl⟩,
        (T.map_smul r u.1).symm⟩
    · rintro ⟨r, hr, _, ⟨w, hw, rfl⟩, hTx⟩
      refine ⟨r, hr, T.symm w.1, ⟨⟨T.symm w.1, by
        simp [T.symm.norm_map, mem_sphere_zero_iff_norm.mp w.2]⟩,
        ?_, rfl⟩, ?_⟩
      · convert hw using 1
        exact Subtype.ext (T.apply_symm_apply w.1)
      · apply T.injective
        rw [T.map_smul, T.apply_symm_apply, hTx]
  rw [hset]
  congr 1
  have hmp : Measure.map T.toMeasurableEquiv volume = volume := T.measurePreserving.map_eq
  calc
    volume (T ⁻¹' Set.image2 (· • ·) (Set.Ioo (0 : ℝ) 1) (Subtype.val '' s))
      = Measure.map T.toMeasurableEquiv volume
          (Set.image2 (· • ·) (Set.Ioo (0 : ℝ) 1) (Subtype.val '' s)) := by
        rw [T.toMeasurableEquiv.measurableEmbedding.map_apply]
        rfl
    _ = volume (Set.image2 (· • ·) (Set.Ioo (0 : ℝ) 1) (Subtype.val '' s)) := by
        rw [hmp]

private lemma exists_isometry_map_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {e w : E} (he : ‖e‖ = 1) (hw : ‖w‖ = 1) :
    ∃ T : E ≃ₗᵢ[ℝ] E, T e = w := by
  by_cases hwe : w = e
  · exact ⟨LinearIsometryEquiv.refl ℝ E, hwe.symm⟩
  · let d : E := w - e
    have hd : d ≠ 0 := sub_ne_zero.mpr hwe
    have hd_norm : ‖d‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hd)
    refine ⟨(Submodule.span ℝ {d})ᗮ.reflection, ?_⟩
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    have hinner : 2 * inner ℝ d e = -(‖d‖ ^ 2) := by
      have h1 : ‖w - e‖ ^ 2 = ‖w‖ ^ 2 - 2 * inner ℝ w e + ‖e‖ ^ 2 := norm_sub_sq_real w e
      have h2 : inner ℝ (w - e) e = inner ℝ w e - ‖e‖ ^ 2 := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq]
      dsimp only [d]
      rw [h1, h2, he, hw]
      ring
    have hcoef : (2 : ℝ) * (inner ℝ d e / ‖d‖ ^ 2) = -1 := by
      field_simp [hd_norm]
      linarith
    have h2 : (2 : ℕ) • ((inner ℝ d e / ‖d‖ ^ 2) • d) = (-1 : ℝ) • d := by
      rw [← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul, Nat.cast_ofNat, hcoef]
    rw [h2, neg_one_smul]
    dsimp only [d]
    abel

private lemma lintegral_ball_last_coord_polar {n : ℕ} :
    ∫⁻ x in ball (0 : Euc (n + 1)) 1, ENNReal.ofReal |x (Fin.last n)| ∂volume =
      ENNReal.ofReal (1 / ((n : ℝ) + 2)) *
        ∫⁻ u : sphere (0 : Euc (n + 1)) 1,
          ENNReal.ofReal |u.1 (Fin.last n)| ∂volume.toSphere := by
  have hset :
      ∫⁻ x in ball (0 : Euc (n + 1)) 1, ENNReal.ofReal |x (Fin.last n)| ∂volume =
        ∫⁻ x : ({(0 : Euc (n + 1))}ᶜ : Set (Euc (n + 1))),
          (ball (0 : Euc (n + 1)) 1).indicator
            (fun y : Euc (n + 1) => ENNReal.ofReal |y (Fin.last n)|) x.1
            ∂(volume.comap Subtype.val) := by
    rw [← lintegral_indicator measurableSet_ball,
      lintegral_subtype_comap (measurableSet_singleton 0).compl,
      restrict_compl_singleton (μ := (volume : Measure (Euc (n + 1)))) 0]
  rw [hset]
  let h := homeomorphUnitSphereProd (Euc (n + 1))
  have hmp : MeasurePreserving h (volume.comap Subtype.val)
      (volume.toSphere.prod (Measure.volumeIoiPow n)) := by
    have hdim : Module.finrank ℝ (Euc (n + 1)) - 1 = n := by simp [Euc]
    simpa [hdim] using Measure.measurePreserving_homeomorphUnitSphereProd
      (μ := (volume : Measure (Euc (n + 1))))
  let g : sphere (0 : Euc (n + 1)) 1 × Set.Ioi (0 : ℝ) → ENNReal := fun p =>
    (Set.Iio (⟨1, Set.mem_Ioi.mpr zero_lt_one⟩ : Set.Ioi (0 : ℝ))).indicator
      (fun r => ENNReal.ofReal r.1) p.2 * ENNReal.ofReal |p.1.1 (Fin.last n)|
  have hcomp :
      ∀ x : ({(0 : Euc (n + 1))}ᶜ : Set (Euc (n + 1))),
        (ball (0 : Euc (n + 1)) 1).indicator
          (fun y : Euc (n + 1) => ENNReal.ofReal |y (Fin.last n)|) x.1 = g (h x) := by
    intro x
    have hxnorm : 0 < ‖x.1‖ := norm_pos_iff.mpr x.2
    have hval : ((h x).2 : ℝ) = ‖x.1‖ := by simp [h]
    have huval : ((h x).1 : Euc (n + 1)) = ‖x.1‖⁻¹ • x.1 := by simp [h]
    by_cases hlt : ‖x.1‖ < 1
    · have hmem : (h x).2 ∈ Set.Iio (⟨1, Set.mem_Ioi.mpr zero_lt_one⟩ : Set.Ioi (0 : ℝ)) := by
        show ((h x).2 : ℝ) < 1
        rwa [hval]
      simp only [Set.indicator_of_mem (mem_ball_zero_iff.mpr hlt), g, Set.indicator_of_mem hmem,
        hval, huval, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hxnorm]
      rw [← ENNReal.ofReal_mul hxnorm.le, ← mul_assoc, mul_inv_cancel₀ hxnorm.ne', one_mul]
    · have hnot : (h x).2 ∉ Set.Iio (⟨1, Set.mem_Ioi.mpr zero_lt_one⟩ : Set.Ioi (0 : ℝ)) := by
        show ¬ (((h x).2 : ℝ) < 1)
        rwa [hval]
      have hnot_ball : x.1 ∉ ball (0 : Euc (n + 1)) 1 := by
        simpa [mem_ball_zero_iff] using hlt
      simp [Set.indicator_of_notMem hnot_ball, g, Set.indicator_of_notMem hnot]
  simp_rw [hcomp]
  rw [hmp.lintegral_comp_emb h.measurableEmbedding g]
  have hmeas : Measurable g := by
    refine Measurable.mul ?_ ?_
    · exact (measurable_subtype_coe.ennreal_ofReal.indicator measurableSet_Iio).comp measurable_snd
    · have hc : Continuous (fun u : sphere (0 : Euc (n + 1)) 1 => |u.1 (Fin.last n)|) :=
        ((EuclideanSpace.proj (Fin.last n)).continuous.comp continuous_subtype_val).abs
      exact (hc.measurable.ennreal_ofReal).comp measurable_fst
  rw [lintegral_prod _ hmeas.aemeasurable]
  have hsplit :
      ∫⁻ u : sphere (0 : Euc (n + 1)) 1,
        (∫⁻ r : Set.Ioi (0 : ℝ), g (u, r) ∂Measure.volumeIoiPow n) ∂volume.toSphere =
      (∫⁻ r : Set.Ioi (0 : ℝ),
        (Set.Iio (⟨1, Set.mem_Ioi.mpr zero_lt_one⟩ : Set.Ioi (0 : ℝ))).indicator
          (fun r => ENNReal.ofReal r.1) r ∂Measure.volumeIoiPow n) *
      (∫⁻ u : sphere (0 : Euc (n + 1)) 1,
        ENNReal.ofReal |u.1 (Fin.last n)| ∂volume.toSphere) := by
    simp_rw [g, lintegral_mul_const _ (measurable_subtype_coe.ennreal_ofReal.indicator measurableSet_Iio)]
    rw [lintegral_const_mul]
    have hc : Continuous (fun u : sphere (0 : Euc (n + 1)) 1 => |u.1 (Fin.last n)|) :=
      ((EuclideanSpace.proj (Fin.last n)).continuous.comp continuous_subtype_val).abs
    exact hc.measurable.ennreal_ofReal
  rw [hsplit]
  congr 1
  rw [lintegral_indicator measurableSet_Iio, Measure.volumeIoiPow,
    setLIntegral_withDensity_eq_setLIntegral_mul _
      (measurable_subtype_coe.pow_const n).ennreal_ofReal
      measurable_subtype_coe.ennreal_ofReal measurableSet_Iio]
  have hprod :
      (fun r : Set.Ioi (0 : ℝ) =>
        ((fun x : Set.Ioi (0 : ℝ) => ENNReal.ofReal (x.1 ^ n)) *
          fun x : Set.Ioi (0 : ℝ) => ENNReal.ofReal x.1) r) =
        fun r : Set.Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ (n + 1)) := by
    ext r
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (pow_nonneg r.2.out.le n), pow_succ]
  rw [hprod, setLIntegral_subtype measurableSet_Ioi _ (fun a : ℝ => ENNReal.ofReal (a ^ (n + 1))),
    Set.image_subtype_val_Ioi_Iio, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal ((continuous_pow (n + 1)).intervalIntegrable 0 1).1,
    ← intervalIntegral.integral_of_le zero_le_one]
  · simp only [integral_pow, zero_pow (Nat.succ_ne_zero (n + 1)), sub_zero, one_pow]
    push_cast
    ring_nf
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact pow_nonneg hy.1.le (n + 1)

private lemma integral_t_mul_one_sub_sq_rpow (n : ℕ) :
    ∫ t in (0 : ℝ)..1, t * (1 - t ^ 2) ^ ((n : ℝ) / 2) = 1 / ((n : ℝ) + 2) := by
  let p : ℝ := (n : ℝ) / 2 + 1
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have h2p : 2 * p = (n : ℝ) + 2 := by dsimp [p]; ring
  let F : ℝ → ℝ := fun t => -((1 - t ^ 2) ^ p) / ((n : ℝ) + 2)
  have hF_cont : ContinuousOn F (Set.Icc 0 1) := by
    have h1 : Continuous (fun t : ℝ => 1 - t ^ 2) := by fun_prop
    have h2 : Continuous (fun t : ℝ => (1 - t ^ 2) ^ p) :=
      h1.rpow_const (fun _ => Or.inr (by linarith))
    exact ((h2.neg).div_const ((n : ℝ) + 2)).continuousOn
  have hF_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt F (t * (1 - t ^ 2) ^ ((n : ℝ) / 2)) t := by
    intro t ht
    have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hinner : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * t)) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub hsq
    have hrpow : HasDerivAt (fun x : ℝ => (1 - x ^ 2) ^ p)
        (p * (1 - t ^ 2) ^ (p - 1) * -(2 * t)) t :=
      HasDerivAt.comp t (Real.hasDerivAt_rpow_const (p := p) (Or.inl hpos.ne')) hinner
    have hF' : HasDerivAt F (-(p * (1 - t ^ 2) ^ (p - 1) * -(2 * t)) / ((n : ℝ) + 2)) t :=
      (hrpow.fun_neg).div_const ((n : ℝ) + 2)
    have hval :
        -(p * (1 - t ^ 2) ^ (p - 1) * -(2 * t)) / ((n : ℝ) + 2) =
          t * (1 - t ^ 2) ^ ((n : ℝ) / 2) := by
      have hpm1 : p - 1 = (n : ℝ) / 2 := by dsimp [p]; ring
      rw [hpm1]
      have hne : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hne]
      dsimp [p]
      ring
    rwa [hval] at hF'
  have hint : IntervalIntegrable (fun t : ℝ => t * (1 - t ^ 2) ^ ((n : ℝ) / 2)) volume 0 1 := by
    have hcont : ContinuousOn (fun t : ℝ => t * (1 - t ^ 2) ^ ((n : ℝ) / 2)) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      have h1 : Continuous (fun t : ℝ => 1 - t ^ 2) := by fun_prop
      have h2 : Continuous (fun t : ℝ => (1 - t ^ 2) ^ ((n : ℝ) / 2)) :=
        h1.rpow_const (fun _ => Or.inr (by positivity))
      exact (continuous_id.mul h2).continuousOn
    exact hcont.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont hF_deriv hint]
  simp only [F, one_pow, sub_self, Real.zero_rpow hp_pos.ne', neg_zero, zero_div,
    zero_pow two_ne_zero, sub_zero, Real.one_rpow, zero_sub, neg_div, neg_neg]

private lemma nontrivial_euc {n : ℕ} (hn : 1 ≤ n) : Nontrivial (Euc n) := by
  refine ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, ?_⟩⟩
  intro h
  have h1 : ‖EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)‖ = 1 := by simp
  rw [h, norm_zero] at h1
  norm_num at h1

private lemma lintegral_ball_last_coord_fubini {n : ℕ} (hn : 1 ≤ n) :
    ∫⁻ x in ball (0 : Euc (n + 1)) 1, ENNReal.ofReal |x (Fin.last n)| ∂volume =
      ENNReal.ofReal (1 / ((n : ℝ) + 2)) * (2 * volume (ball (0 : Euc n) 1)) := by
  have : Nontrivial (Euc n) := nontrivial_euc hn
  let e := splitEquiv n
  have hmp : MeasurePreserving e volume volume := measurePreserving_splitEquiv n
  rw [← lintegral_indicator measurableSet_ball]
  let g : Euc n × ℝ → ENNReal := fun p =>
    if ‖p.1‖ ^ 2 + p.2 ^ 2 < 1 then ENNReal.ofReal |p.2| else 0
  have hcomp :
      ∀ x : Euc (n + 1),
        (ball (0 : Euc (n + 1)) 1).indicator
          (fun y : Euc (n + 1) => ENNReal.ofReal |y (Fin.last n)|) x = g (e x) := by
    intro x
    have hnsq : ‖x‖ < 1 ↔ ‖(e x).1‖ ^ 2 + (e x).2 ^ 2 < 1 := by
      rw [← splitEquiv_norm_sq x]
      constructor
      · intro h; nlinarith [norm_nonneg x]
      · intro h; nlinarith [norm_nonneg x]
    by_cases hlt : ‖x‖ < 1
    · rw [Set.indicator_of_mem (mem_ball_zero_iff.mpr hlt)]
      simp only [g, if_pos (hnsq.mp hlt), e, splitEquiv_apply_snd]
    · rw [Set.indicator_of_notMem (by simpa [mem_ball_zero_iff] using hlt)]
      simp only [g, if_neg (mt hnsq.mpr hlt)]
  simp_rw [hcomp]
  rw [hmp.lintegral_comp_emb e.measurableEmbedding g]
  have hmeas_g : Measurable g := by
    have hset : MeasurableSet { p : Euc n × ℝ | ‖p.1‖ ^ 2 + p.2 ^ 2 < 1 } :=
      isOpen_lt (by fun_prop) continuous_const |>.measurableSet
    have hcond : Measurable (fun p : Euc n × ℝ => ENNReal.ofReal |p.2|) := by fun_prop
    exact Measurable.ite hset hcond measurable_const
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ hmeas_g.aemeasurable]
  have hinner :
      ∀ t : ℝ,
        ∫⁻ x' : Euc n, g (x', t) ∂volume =
          (Set.Ioo (-1 : ℝ) 1).indicator
            (fun s : ℝ =>
              ENNReal.ofReal (|s| * (1 - s ^ 2) ^ ((n : ℝ) / 2)) *
                volume (ball (0 : Euc n) 1)) t := by
    intro t
    by_cases ht : t ∈ Set.Ioo (-1 : ℝ) 1
    · have h1mt : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hslice :
          (fun x' : Euc n => g (x', t)) =
            (ball (0 : Euc n) (Real.sqrt (1 - t ^ 2))).indicator
              (fun _ => ENNReal.ofReal |t|) := by
        ext x'
        have hmem : x' ∈ ball (0 : Euc n) (Real.sqrt (1 - t ^ 2)) ↔ ‖x'‖ ^ 2 + t ^ 2 < 1 := by
          rw [mem_ball_zero_iff]
          constructor
          · intro h
            have hsq : ‖x'‖ ^ 2 < (Real.sqrt (1 - t ^ 2)) ^ 2 :=
              pow_lt_pow_left₀ h (norm_nonneg x') two_ne_zero
            rw [Real.sq_sqrt h1mt.le] at hsq
            linarith
          · intro h
            have hsq : ‖x'‖ ^ 2 < 1 - t ^ 2 := by linarith
            calc
              ‖x'‖ = Real.sqrt (‖x'‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x')).symm
              _ < Real.sqrt (1 - t ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
        by_cases hx' : ‖x'‖ ^ 2 + t ^ 2 < 1
        · simp [g, hx', Set.indicator_of_mem (hmem.mpr hx')]
        · simp [g, hx', Set.indicator_of_notMem (mt hmem.mp hx')]
      rw [hslice, lintegral_indicator measurableSet_ball, setLIntegral_const,
        Set.indicator_of_mem ht, Measure.addHaar_ball volume 0 (Real.sqrt_nonneg _)]
      have hdim : Module.finrank ℝ (Euc n) = n := by simp [Euc]
      rw [hdim, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg t)]
      congr 2
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h1mt.le]
      ring_nf
    · have hge : 1 ≤ t ^ 2 := by
        rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at ht
        rcases ht with h | h <;> nlinarith
      have hzero : ∀ x' : Euc n, g (x', t) = 0 := by
        intro x'
        have hnot : ¬ (‖x'‖ ^ 2 + t ^ 2 < 1) := by nlinarith [sq_nonneg ‖x'‖]
        simp [g, hnot]
      simp [hzero, Set.indicator_of_notMem ht]
  simp_rw [hinner]
  rw [lintegral_indicator measurableSet_Ioo,
    lintegral_mul_const _ (by fun_prop : Measurable fun s : ℝ =>
      ENNReal.ofReal (|s| * (1 - s ^ 2) ^ ((n : ℝ) / 2)))]
  have hint_symm :
      ∫⁻ s in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal (|s| * (1 - s ^ 2) ^ ((n : ℝ) / 2)) =
        ENNReal.ofReal (2 / ((n : ℝ) + 2)) := by
    have hcont : ContinuousOn (fun s : ℝ => |s| * (1 - s ^ 2) ^ ((n : ℝ) / 2)) (Set.uIcc (-1) 1) := by
      have h1 : Continuous (fun s : ℝ => 1 - s ^ 2) := by fun_prop
      have h2 : Continuous (fun s : ℝ => (1 - s ^ 2) ^ ((n : ℝ) / 2)) :=
        h1.rpow_const (fun _ => Or.inr (by positivity))
      exact (continuous_abs.mul h2).continuousOn
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal hcont.intervalIntegrable.1,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    · have hsplit :
          ∫ s in (-1 : ℝ)..1, |s| * (1 - s ^ 2) ^ ((n : ℝ) / 2) =
            (∫ s in (-1 : ℝ)..0, |s| * (1 - s ^ 2) ^ ((n : ℝ) / 2)) +
              (∫ s in (0 : ℝ)..1, |s| * (1 - s ^ 2) ^ ((n : ℝ) / 2)) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hcont.mono (by
            rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
            intro x hx
            exact ⟨hx.1, hx.2.trans zero_le_one⟩)).intervalIntegrable
          (hcont.mono (by
            rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
            intro x hx
            exact ⟨le_trans (by norm_num) hx.1, hx.2⟩)).intervalIntegrable).symm
      have hleft :
          ∫ s in (-1 : ℝ)..0, |s| * (1 - s ^ 2) ^ ((n : ℝ) / 2) =
            ∫ s in (0 : ℝ)..1, s * (1 - s ^ 2) ^ ((n : ℝ) / 2) := by
        have hcomp_neg := intervalIntegral.integral_comp_neg
          (f := fun s : ℝ => |s| * (1 - s ^ 2) ^ ((n : ℝ) / 2)) (a := 0) (b := 1)
        simp only [neg_zero, abs_neg, neg_sq] at hcomp_neg
        rw [← hcomp_neg]
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le zero_le_one] at hs
        rw [abs_of_nonneg hs.1]
      have hright :
          ∫ s in (0 : ℝ)..1, |s| * (1 - s ^ 2) ^ ((n : ℝ) / 2) =
            ∫ s in (0 : ℝ)..1, s * (1 - s ^ 2) ^ ((n : ℝ) / 2) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le zero_le_one] at hs
        rw [abs_of_nonneg hs.1]
      rw [hsplit, hleft, hright, integral_t_mul_one_sub_sq_rpow n]
      congr 1
      ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have h1ms : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      exact mul_nonneg (abs_nonneg s) (Real.rpow_nonneg h1ms _)
  rw [hint_symm]
  have h2 : ENNReal.ofReal (2 / ((n : ℝ) + 2)) =
      ENNReal.ofReal (1 / ((n : ℝ) + 2)) * 2 := by
    rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [h2, mul_assoc]

private lemma lintegral_sphere_abs_last {n : ℕ} (hn : 1 ≤ n) :
    ∫⁻ u : sphere (0 : Euc (n + 1)) 1,
      ENNReal.ofReal |u.1 (Fin.last n)| ∂volume.toSphere =
      2 * volume (ball (0 : Euc n) 1) := by
  have heq := (lintegral_ball_last_coord_polar (n := n)).symm.trans
    (lintegral_ball_last_coord_fubini hn)
  have hc0 : ENNReal.ofReal (1 / ((n : ℝ) + 2)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hc_top : ENNReal.ofReal (1 / ((n : ℝ) + 2)) ≠ ⊤ := ENNReal.ofReal_ne_top
  exact (ENNReal.mul_right_inj hc0 hc_top).mp heq

private lemma lintegral_sphere_abs_inner {n : ℕ} (hn : 1 ≤ n) (v : Euc (n + 1)) :
    ∫⁻ u : sphere (0 : Euc (n + 1)) 1,
      ENNReal.ofReal |inner ℝ u.1 v| ∂volume.toSphere =
      2 * volume (ball (0 : Euc n) 1) * ENNReal.ofReal ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let w : Euc (n + 1) := ‖v‖⁻¹ • v
    have hw : ‖w‖ = 1 := by simp [w, norm_smul, hnv.ne']
    let e : Euc (n + 1) := EuclideanSpace.single (Fin.last n) 1
    have he : ‖e‖ = 1 := by simp [e]
    obtain ⟨T, hT⟩ := exists_isometry_map_unit he hw
    have hmp := measurePreserving_sphereEquiv T.symm
    have hrew :
        ∀ u : sphere (0 : Euc (n + 1)) 1,
          ENNReal.ofReal |inner ℝ u.1 v| =
            ENNReal.ofReal ‖v‖ * ENNReal.ofReal |((sphereEquiv T.symm u).1) (Fin.last n)| := by
      intro u
      have hv_eq : v = ‖v‖ • T e := by
        rw [hT]
        simp [w, smul_smul, hnv.ne']
      have hinner : inner ℝ u.1 v = ‖v‖ * (T.symm u.1) (Fin.last n) := by
        conv_lhs => rw [hv_eq]
        rw [inner_smul_right]
        congr 1
        have hmap := T.symm.inner_map_map u.1 (T e)
        rw [T.symm_apply_apply] at hmap
        rw [← hmap]
        simp [e, EuclideanSpace.inner_single_right]
      rw [hinner, abs_mul, abs_of_pos hnv, ENNReal.ofReal_mul hnv.le]
      rfl
    simp_rw [hrew]
    rw [lintegral_const_mul]
    · rw [hmp.lintegral_comp_emb (sphereEquiv T.symm).measurableEmbedding
        (fun u : sphere (0 : Euc (n + 1)) 1 => ENNReal.ofReal |u.1 (Fin.last n)|),
        lintegral_sphere_abs_last hn, mul_comm]
    · have hc : Continuous (fun u : sphere (0 : Euc (n + 1)) 1 =>
          |((sphereEquiv T.symm u).1) (Fin.last n)|) :=
        ((EuclideanSpace.proj (Fin.last n)).continuous.comp
          (T.symm.continuous.comp continuous_subtype_val)).abs
      exact hc.measurable.ennreal_ofReal

/-! ### Section 2: Cofactor Normal, Cauchy-Binet, and Pointwise Projected Jacobian -/

/-- `(n + 1) x (n + 1)` matrix with column `0` equal to `u` and column `k.succ` equal to `L e_k`. -/
private noncomputable def augMat {n : ℕ} (u : Euc (n + 1)) (L : Euc n →L[ℝ] Euc (n + 1)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j =>
    Fin.cases (u i) (fun k => L (EuclideanSpace.single k 1) i) j

/-- Algebraic cofactor normal vector of `L : Euc n →L[ℝ] Euc (n + 1)`:
satisfies `inner ℝ u (crossNormal L) = (augMat u L).det` for every `u`. -/
private noncomputable def crossNormal {n : ℕ} (L : Euc n →L[ℝ] Euc (n + 1)) : Euc (n + 1) :=
  WithLp.toLp 2 fun j : Fin (n + 1) =>
    (-1 : ℝ) ^ (j : ℕ) *
      (Matrix.of fun (i : Fin n) (k : Fin n) =>
        L (EuclideanSpace.single k 1) (j.succAbove i)).det

private lemma inner_crossNormal {n : ℕ} (u : Euc (n + 1)) (L : Euc n →L[ℝ] Euc (n + 1)) :
    inner ℝ u (crossNormal L) = (augMat u L).det := by
  rw [Matrix.det_succ_column_zero (augMat u L), EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, augMat, crossNormal, Matrix.of_apply,
    Fin.cases_zero, WithLp.ofLp_toLp]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsub :
      (Matrix.of fun i j' =>
          Fin.cases (u i) (fun k => L (EuclideanSpace.single k 1) i) j').submatrix
        j.succAbove Fin.succ =
      Matrix.of fun (i : Fin n) (k : Fin n) =>
        L (EuclideanSpace.single k 1) (j.succAbove i) := by
    ext i k
    simp [Matrix.submatrix]
  rw [hsub]
  ring

private lemma continuous_crossNormal {n : ℕ} :
    Continuous (crossNormal (n := n)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp ?_
  refine continuous_pi fun j => ?_
  refine continuous_const.mul ?_
  refine Continuous.matrix_det ?_
  refine continuous_pi fun i => continuous_pi fun k => ?_
  have h1 : Continuous (fun L : Euc n →L[ℝ] Euc (n + 1) => L (EuclideanSpace.single k 1)) :=
    (ContinuousLinearMap.apply ℝ (Euc (n + 1)) (EuclideanSpace.single k 1)).continuous
  exact (EuclideanSpace.proj (j.succAbove i)).continuous.comp h1

private lemma inner_apply_crossNormal {n : ℕ} (L : Euc n →L[ℝ] Euc (n + 1)) (v : Euc n) :
    inner ℝ (L v) (crossNormal L) = 0 := by
  have hbasis : ∀ k : Fin n, inner ℝ (L (EuclideanSpace.single k 1)) (crossNormal L) = 0 := by
    intro k
    rw [inner_crossNormal]
    refine Matrix.det_zero_of_column_eq (Fin.succ_ne_zero k).symm ?_
    intro i
    simp [augMat]
  have hv : v = ∑ k : Fin n, v k • EuclideanSpace.single k (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  conv_lhs => rw [hv, map_sum, sum_inner]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [map_smul, inner_smul_left, hbasis k, mul_zero]

private lemma augMat_transpose_mul_augMat_of_orth {n : ℕ} (ν : Euc (n + 1))
    (L : Euc n →L[ℝ] Euc (n + 1))
    (hν : ∀ k : Fin n, inner ℝ (L (EuclideanSpace.single k 1)) ν = 0) :
    ((augMat ν L).det) ^ 2 = ‖ν‖ ^ 2 * (gramMatrix L).det := by
  have hdet_sq : ((augMat ν L).det) ^ 2 = ((augMat ν L).transpose * augMat ν L).det := by
    rw [Matrix.det_mul, Matrix.det_transpose, sq]
  rw [hdet_sq, Matrix.det_succ_column_zero]
  have hcol0 :
      ∀ i : Fin (n + 1),
        ((augMat ν L).transpose * augMat ν L) i 0 =
          Fin.cases (‖ν‖ ^ 2) (fun _ => 0) i := by
    intro i
    refine Fin.cases ?_ ?_ i
    · rw [Fin.cases_zero, EuclideanSpace.norm_sq_eq]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, augMat, Matrix.of_apply, Fin.cases_zero,
        Real.norm_eq_abs, sq_abs]
      simp only [sq]
    · intro k
      simp only [Matrix.mul_apply, Matrix.transpose_apply, augMat, Matrix.of_apply,
        Fin.cases_succ, Fin.cases_zero]
      have hk := hν k
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hk
      simp only [dotProduct, star_trivial] at hk
      simpa [mul_comm] using hk
  rw [Fin.sum_univ_succ]
  have htail :
      ∑ i : Fin n,
        (-1 : ℝ) ^ (i.succ : ℕ) *
          ((augMat ν L).transpose * augMat ν L) i.succ 0 *
          (((augMat ν L).transpose * augMat ν L).submatrix i.succ.succAbove Fin.succ).det = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hcol0 i.succ]
    simp
  rw [htail, add_zero, hcol0 0]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.cases_zero]
  congr 2
  ext i k
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, augMat,
    Matrix.of_apply, Fin.succAbove_zero, Fin.cases_succ, gramMatrix]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, mul_comm]

private lemma exists_unit_orthogonal_range {n : ℕ} (L : Euc n →L[ℝ] Euc (n + 1)) :
    ∃ ν : Euc (n + 1), ‖ν‖ = 1 ∧ ∀ v : Euc n, inner ℝ (L v) ν = 0 := by
  let R : Submodule ℝ (Euc (n + 1)) := LinearMap.range L.toLinearMap
  have hfinR : Module.finrank ℝ R ≤ n := by
    have h1 : Module.finrank ℝ R ≤ Module.finrank ℝ (Euc n) :=
      LinearMap.finrank_range_le L.toLinearMap
    have h2 : Module.finrank ℝ (Euc n) = n := by simp [Euc]
    omega
  have hfin_orth : 1 ≤ Module.finrank ℝ Rᗮ := by
    have hadd := Submodule.finrank_add_finrank_orthogonal R
    have htot : Module.finrank ℝ (Euc (n + 1)) = n + 1 := by simp [Euc]
    omega
  have hne : Rᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hfin_orth
    omega
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
  refine ⟨‖w‖⁻¹ • w, by simp [norm_smul, hnw], fun v => ?_⟩
  rw [inner_smul_right]
  have h0 : inner ℝ (L v) w = 0 :=
    Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self L.toLinearMap v) hw_mem
  rw [h0, mul_zero]

private lemma norm_crossNormal {n : ℕ} (L : Euc n →L[ℝ] Euc (n + 1)) :
    ‖crossNormal L‖ = areaJac L := by
  have hgram_eq : ‖crossNormal L‖ ^ 2 = (gramMatrix L).det := by
    by_cases h0 : crossNormal L = 0
    · obtain ⟨ν, hν_norm, hν_orth⟩ := exists_unit_orthogonal_range L
      have hsq := augMat_transpose_mul_augMat_of_orth ν L (fun k => hν_orth _)
      rw [← inner_crossNormal, h0, inner_zero_right, zero_pow two_ne_zero, hν_norm, one_pow,
        one_mul] at hsq
      simp [h0, hsq.symm]
    · have hsq := augMat_transpose_mul_augMat_of_orth (crossNormal L) L
        (fun k => inner_apply_crossNormal L _)
      rw [← inner_crossNormal, real_inner_self_eq_norm_sq] at hsq
      have hpos : ‖crossNormal L‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h0)
      exact mul_left_cancel₀ hpos (by simpa [sq] using hsq)
  unfold areaJac
  rw [← hgram_eq, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

private lemma abs_det_projMap_comp {n : ℕ} (u : sphere (0 : Euc (n + 1)) 1)
    (L : Euc n →L[ℝ] Euc (n + 1)) :
    |((projMap u).comp L).det| = |inner ℝ (u : Euc (n + 1)) (crossNormal L)| := by
  let Qlin : Euc (n + 1) →ₗ[ℝ] Euc (n + 1) :=
    { toFun := fun x =>
        WithLp.toLp 2 (Fin.cases (inner ℝ (u : Euc (n + 1)) x) (fun i => projMap u x i))
      map_add' := fun x y => by
        ext j
        refine Fin.cases ?_ ?_ j
        · simp [inner_add_right]
        · intro i; simp
      map_smul' := fun c x => by
        ext j
        refine Fin.cases ?_ ?_ j
        · simp [inner_smul_right]
        · intro i; simp }
  let Q : Euc (n + 1) →ₗᵢ[ℝ] Euc (n + 1) :=
    { toLinearMap := Qlin
      norm_map' := fun x => by
        have hsq : ‖Qlin x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
          have hrest :
              ∑ i : Fin n, ‖Qlin x i.succ‖ ^ 2 = ‖projMap u x‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [Qlin]
          rw [hrest]
          have h0 : ‖Qlin x 0‖ ^ 2 = (inner ℝ (u : Euc (n + 1)) x) ^ 2 := by
            simp [Qlin, Real.norm_eq_abs, sq_abs]
          rw [h0, add_comm]
          exact norm_sq_projMap_add_inner_sq u x
        nlinarith [norm_nonneg (Qlin x), norm_nonneg x] }
  let Qmat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i j => Q (EuclideanSpace.single j 1) i
  have hQ_orth : Qmat.transpose * Qmat = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Qmat, Matrix.of_apply, Matrix.one_apply]
    have hinner : inner ℝ (Q (EuclideanSpace.single a 1)) (Q (EuclideanSpace.single b 1)) =
        inner ℝ (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single b (1 : ℝ)) :=
      Q.inner_map_map _ _
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_single_left] at hinner
    simp only [dotProduct, star_trivial, PiLp.single_apply] at hinner
    simpa [mul_comm, eq_comm] using hinner
  have hQ_det : |Qmat.det| = 1 := by
    have hsq : Qmat.det ^ 2 = 1 := by
      calc
        Qmat.det ^ 2 = Qmat.transpose.det * Qmat.det := by rw [Matrix.det_transpose, sq]
        _ = (Qmat.transpose * Qmat).det := (Matrix.det_mul _ _).symm
        _ = 1 := by rw [hQ_orth, Matrix.det_one]
    have habs : |Qmat.det| ^ 2 = 1 := by simpa [sq_abs] using hsq
    nlinarith [abs_nonneg Qmat.det]
  have hQ_mulVec : ∀ (v : Euc (n + 1)) (i : Fin (n + 1)),
      ∑ m : Fin (n + 1), Qmat i m * v m = Q v i := by
    intro v i
    have hv : v = ∑ m : Fin (n + 1), v m • EuclideanSpace.single m (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul, PiLp.smul_apply, smul_eq_mul, Qmat,
      Matrix.of_apply]
    refine Finset.sum_congr rfl fun m _ => mul_comm _ _
  have hprod_col0 : ∀ i : Fin (n + 1),
      (Qmat * augMat (u : Euc (n + 1)) L) i 0 = Fin.cases (1 : ℝ) (fun _ => 0) i := by
    intro i
    simp only [Matrix.mul_apply, augMat, Matrix.of_apply, Fin.cases_zero]
    rw [hQ_mulVec (u : Euc (n + 1)) i]
    refine Fin.cases ?_ ?_ i
    · change inner ℝ (u : Euc (n + 1)) (u : Euc (n + 1)) = 1
      rw [real_inner_self_eq_norm_sq, norm_unit u, one_pow]
    · intro r
      change projMap u (u : Euc (n + 1)) r = 0
      rw [projMap_self]
      rfl
  have hprod_sub :
      (Qmat * augMat (u : Euc (n + 1)) L).submatrix Fin.succ Fin.succ =
        LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin n) ℝ).toBasis ((projMap u).comp L).toLinearMap := by
    ext r k
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, augMat, Matrix.of_apply, Fin.cases_succ,
      LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]
    rw [hQ_mulVec (L (EuclideanSpace.single k 1)) r.succ]
    rfl
  have hdet_prod : (Qmat * augMat (u : Euc (n + 1)) L).det = ((projMap u).comp L).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have htail :
        ∑ i : Fin n,
          (-1 : ℝ) ^ (i.succ : ℕ) *
            (Qmat * augMat (u : Euc (n + 1)) L) i.succ 0 *
            ((Qmat * augMat (u : Euc (n + 1)) L).submatrix i.succ.succAbove Fin.succ).det = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hprod_col0 i.succ]
      simp
    rw [htail, add_zero, hprod_col0 0]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.cases_zero, Fin.succAbove_zero]
    rw [hprod_sub, LinearMap.det_toMatrix]
  rw [inner_crossNormal, ← hdet_prod, Matrix.det_mul, abs_mul, hQ_det, one_mul]

/-! ### Section 3: Area / Multiplicity Formula and Parts 1, 2, 3 -/

private lemma exists_countable_injOn_decomp {n : ℕ} (u : sphere (0 : Euc (n + 1)) 1)
    (P : C1Patch n) :
    ∃ (D : ℕ → Set (Euc n)),
      (∀ m, MeasurableSet (D m)) ∧
      Pairwise (Function.onFun Disjoint D) ∧
      (∀ m, D m ⊆ P.dom) ∧
      (∀ m, Set.InjOn (fun x => projMap u (P.map x)) (D m)) ∧
      (∀ m, MeasurableSet ((fun x => projMap u (P.map x)) '' D m)) ∧
      volume ((fun x => projMap u (P.map x)) '' (P.dom \ ⋃ m, D m)) = 0 ∧
      (∑' m, volume ((fun x => projMap u (P.map x)) '' D m)) ≤
        ∫⁻ x in P.dom,
          ENNReal.ofReal |inner ℝ (u : Euc (n + 1)) (crossNormal (fderiv ℝ P.map x))| ∂volume := by
  let f : Euc n → Euc n := fun x => projMap u (P.map x)
  have hf_cd : ContDiffOn ℝ 1 f P.dom := (projMap u).contDiff.comp_contDiffOn P.contDiffOn
  have hf_deriv : ∀ x ∈ P.dom,
      HasFDerivAt f ((projMap u).comp (fderiv ℝ P.map x)) x := by
    intro x hx
    have hP_diff : DifferentiableAt ℝ P.map x :=
      (P.contDiffOn.contDiffAt (P.dom_open.mem_nhds hx)).differentiableAt one_ne_zero
    exact (projMap u).hasFDerivAt.comp x hP_diff.hasFDerivAt
  have hf_fderiv : ∀ x ∈ P.dom,
      fderiv ℝ f x = (projMap u).comp (fderiv ℝ P.map x) := fun x hx =>
    (hf_deriv x hx).fderiv
  let Reg : Set (Euc n) := { x ∈ P.dom | (fderiv ℝ f x).det ≠ 0 }
  let Crit : Set (Euc n) := P.dom \ Reg
  have hCrit_null : volume (f '' Crit) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := fderiv ℝ f) ?_ ?_
    · intro x hx
      have hxd : x ∈ P.dom := hx.1
      rw [hf_fderiv x hxd]
      exact (hf_deriv x hxd).hasFDerivWithinAt
    · intro x hx
      have hnot : ¬ (x ∈ P.dom ∧ (fderiv ℝ f x).det ≠ 0) := hx.2
      by_contra hne
      exact hnot ⟨hx.1, hne⟩
  have hloc : ∀ x : Reg, ∃ W : Set (Euc n),
      IsOpen W ∧ x.1 ∈ W ∧ W ⊆ P.dom ∧ Set.InjOn f W := by
    intro x
    have hxdom : x.1 ∈ P.dom := x.2.1
    have hdet : (fderiv ℝ f x.1).det ≠ 0 := x.2.2
    have hcdAt : ContDiffAt ℝ 1 f x.1 := hf_cd.contDiffAt (P.dom_open.mem_nhds hxdom)
    have hunit : IsUnit (fderiv ℝ f x.1).toLinearMap :=
      (LinearMap.isUnit_iff_isUnit_det (fderiv ℝ f x.1).toLinearMap).mpr
        (isUnit_iff_ne_zero.mpr hdet)
    let uL := hunit.unit
    let Le : Euc n ≃ₗ[ℝ] Euc n :=
      LinearEquiv.ofLinearMap uL.val uL.inv uL.val_inv uL.inv_val
    let L : Euc n ≃L[ℝ] Euc n := Le.toContinuousLinearEquiv
    have hL_coe : (L : Euc n →L[ℝ] Euc n) = fderiv ℝ f x.1 := by
      ext v
      rfl
    have hf' : HasFDerivAt f (L : Euc n →L[ℝ] Euc n) x.1 := by
      rw [hL_coe, hf_fderiv x.1 hxdom]
      exact hf_deriv x.1 hxdom
    let φ := hcdAt.toOpenPartialHomeomorph f hf' one_ne_zero
    refine ⟨φ.source ∩ P.dom, φ.open_source.inter P.dom_open,
      ⟨hcdAt.mem_toOpenPartialHomeomorph_source hf' one_ne_zero, hxdom⟩,
      Set.inter_subset_right, ?_⟩
    intro a ha b hb hab
    have hcoe : (φ : Euc n → Euc n) = f := hcdAt.toOpenPartialHomeomorph_coe hf' one_ne_zero
    exact φ.injOn ha.1 hb.1 (by simpa [hcoe] using hab)
  choose W hW_open hW_mem hW_sub hW_inj using hloc
  obtain ⟨S, hS_count, hS_union⟩ := TopologicalSpace.isOpen_iUnion_countable W hW_open
  have hseq : ∃ B : ℕ → Set (Euc n),
      (∀ m, IsOpen (B m)) ∧
      (∀ m, B m ⊆ P.dom) ∧
      (∀ m, Set.InjOn f (B m)) ∧
      Reg ⊆ ⋃ m, B m := by
    by_cases hSne : S.Nonempty
    · obtain ⟨g, hg⟩ := hS_count.exists_eq_range hSne
      refine ⟨fun m => W (g m), fun m => hW_open (g m), fun m => hW_sub (g m),
        fun m => hW_inj (g m), ?_⟩
      intro x hx
      have hmemU : x ∈ ⋃ y : Reg, W y := Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hW_mem ⟨x, hx⟩⟩
      rw [← hS_union, hg] at hmemU
      rcases Set.mem_iUnion₂.mp hmemU with ⟨y, hy, hxy⟩
      rcases hy with ⟨m, rfl⟩
      exact Set.mem_iUnion.mpr ⟨m, hxy⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hSne
      refine ⟨fun _ => ∅, fun _ => isOpen_empty, fun _ => Set.empty_subset _,
        fun _ => Set.injOn_empty f, ?_⟩
      intro x hx
      have hmemU : x ∈ ⋃ y : Reg, W y := Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hW_mem ⟨x, hx⟩⟩
      rw [← hS_union, hSne] at hmemU
      simp at hmemU
  obtain ⟨B, hB_open, hB_sub, hB_inj, hReg_sub⟩ := hseq
  let D : ℕ → Set (Euc n) := disjointed B
  have hD_meas : ∀ m, MeasurableSet (D m) :=
    MeasurableSet.disjointed fun m => (hB_open m).measurableSet
  have hD_disj : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed B
  have hD_sub : ∀ m, D m ⊆ P.dom := fun m => (disjointed_subset B m).trans (hB_sub m)
  have hD_inj : ∀ m, Set.InjOn f (D m) := fun m => (hB_inj m).mono (disjointed_subset B m)
  have hD_fderiv : ∀ m, ∀ x ∈ D m, HasFDerivWithinAt f (fderiv ℝ f x) (D m) x := fun m x hx => by
    have hxd := hD_sub m hx
    rw [hf_fderiv x hxd]
    exact (hf_deriv x hxd).hasFDerivWithinAt
  have hD_img_meas : ∀ m, MeasurableSet (f '' D m) := fun m =>
    measurable_image_of_fderivWithin (hD_meas m) (hD_fderiv m) (hD_inj m)
  have hdiff_null : volume (f '' (P.dom \ ⋃ m, D m)) = 0 := by
    have hsub : P.dom \ ⋃ m, D m ⊆ Crit := by
      intro x hx
      refine ⟨hx.1, fun hxReg => hx.2 ?_⟩
      rw [iUnion_disjointed]
      exact hReg_sub hxReg
    exact measure_mono_null (Set.image_mono hsub) hCrit_null
  have hvol_eq : ∀ m,
      volume (f '' D m) =
        ∫⁻ x in D m,
          ENNReal.ofReal |inner ℝ (u : Euc (n + 1)) (crossNormal (fderiv ℝ P.map x))| ∂volume := by
    intro m
    have hchg := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      (hD_meas m) (hD_fderiv m) (hD_inj m) (fun _ => (1 : ENNReal))
    simp only [setLIntegral_one, mul_one] at hchg
    rw [hchg]
    refine setLIntegral_congr_fun (hD_meas m) fun x hx => ?_
    rw [hf_fderiv x (hD_sub m hx), abs_det_projMap_comp]
  have hsum_le :
      (∑' m, volume (f '' D m)) ≤
        ∫⁻ x in P.dom,
          ENNReal.ofReal |inner ℝ (u : Euc (n + 1)) (crossNormal (fderiv ℝ P.map x))| ∂volume := by
    simp_rw [hvol_eq]
    rw [← lintegral_iUnion hD_meas hD_disj]
    exact lintegral_mono_set (Set.iUnion_subset hD_sub)
  exact ⟨D, hD_meas, hD_disj, hD_sub, hD_inj, hD_img_meas, hdiff_null, hsum_le⟩

private lemma projMeasure_le_tsum_of_multiplicity {n : ℕ} (u : sphere (0 : Euc (n + 1)) 1)
    (P : ℕ → C1Patch n) (A : Set (Euc (n + 1))) (hA_meas : MeasurableSet (projMap u '' A))
    (c : ENNReal)
    (hmult :
      ∃ Z : Set (Euc (n + 1)),
        volume (projMap u '' Z) = 0 ∧
        ∀ (D : ℕ → ℕ → Set (Euc n)),
          (∀ k m, D k m ⊆ (P k).dom) →
          (∀ k m, Set.InjOn (fun x => projMap u ((P k).map x)) (D k m)) →
          (∀ k, volume ((fun x => projMap u ((P k).map x)) '' ((P k).dom \ ⋃ m, D k m)) = 0) →
          ∀ y ∈ projMap u '' A \
            (projMap u '' Z ∪ ⋃ k, (fun x => projMap u ((P k).map x)) '' ((P k).dom \ ⋃ m, D k m)),
            c ≤ ∑' k, ∑' m, ((fun x => projMap u ((P k).map x)) '' D k m).indicator
              (fun _ => (1 : ENNReal)) y) :
    c * projMeasure u A ≤
      ∑' k, ∫⁻ x in (P k).dom,
        ENNReal.ofReal |inner ℝ (u : Euc (n + 1)) (crossNormal (fderiv ℝ (P k).map x))| ∂volume := by
  choose D hD_meas _ hD_sub hD_inj hD_img_meas hD_diff_null hD_sum_le using
    fun k => exists_countable_injOn_decomp u (P k)
  obtain ⟨Z, hZ_null, hmult_pt⟩ := hmult
  let Bad : Set (Euc n) :=
    projMap u '' Z ∪ ⋃ k, (fun x => projMap u ((P k).map x)) '' ((P k).dom \ ⋃ m, D k m)
  have hBad_null : volume Bad = 0 := by
    refine measure_union_null hZ_null ?_
    exact measure_iUnion_null hD_diff_null
  let N : Euc n → ENNReal := fun y =>
    ∑' k, ∑' m, ((fun x => projMap u ((P k).map x)) '' D k m).indicator (fun _ => (1 : ENNReal)) y
  have hN_int :
      ∫⁻ y, N y ∂volume =
        ∑' k, ∑' m, volume ((fun x => projMap u ((P k).map x)) '' D k m) := by
    have hinner_meas : ∀ k, Measurable (fun y =>
        ∑' m, ((fun x => projMap u ((P k).map x)) '' D k m).indicator (fun _ => (1 : ENNReal)) y) :=
      fun k => Measurable.tsum fun m => measurable_const.indicator (hD_img_meas k m)
    rw [lintegral_tsum (fun k => (hinner_meas k).aemeasurable)]
    refine tsum_congr fun k => ?_
    rw [lintegral_tsum (fun m => (measurable_const.indicator (hD_img_meas k m)).aemeasurable)]
    refine tsum_congr fun m => ?_
    rw [lintegral_indicator (hD_img_meas k m), setLIntegral_one]
  have hc_le : c * projMeasure u A ≤ ∫⁻ y, N y ∂volume := by
    unfold projMeasure
    rw [← setLIntegral_const]
    have hnotBad_ae : ∀ᵐ y ∂volume, y ∉ Bad := by
      rw [ae_iff]
      simpa using hBad_null
    have hle_ae :
        ∀ᵐ y ∂(volume.restrict (projMap u '' A)), c ≤ N y := by
      filter_upwards [ae_restrict_mem hA_meas, ae_restrict_of_ae hnotBad_ae] with y hyA hyNB
      exact hmult_pt D hD_sub hD_inj hD_diff_null y ⟨hyA, hyNB⟩
    exact (lintegral_mono_ae hle_ae).trans (setLIntegral_le_lintegral _ _)
  calc
    c * projMeasure u A ≤ ∫⁻ y, N y ∂volume := hc_le
    _ = ∑' k, ∑' m, volume ((fun x => projMap u ((P k).map x)) '' D k m) := hN_int
    _ ≤ ∑' k, ∫⁻ x in (P k).dom,
          ENNReal.ofReal |inner ℝ (u : Euc (n + 1)) (crossNormal (fderiv ℝ (P k).map x))| ∂volume :=
      ENNReal.tsum_le_tsum hD_sum_le

private lemma lintegral_tsum_crossNormal {n : ℕ} (hn : 1 ≤ n) (P : ℕ → C1Patch n) :
    ∫⁻ u : sphere (0 : Euc (n + 1)) 1,
      (∑' k, ∫⁻ x in (P k).dom,
        ENNReal.ofReal |inner ℝ (u : Euc (n + 1)) (crossNormal (fderiv ℝ (P k).map x))| ∂volume)
      ∂volume.toSphere =
      2 * volume (ball (0 : Euc n) 1) * ∑' k, patchArea (P k) := by
  have hmeas_g : ∀ k,
      Measurable (fun p : sphere (0 : Euc (n + 1)) 1 × Euc n =>
        ENNReal.ofReal |inner ℝ (p.1 : Euc (n + 1)) (crossNormal (fderiv ℝ (P k).map p.2))|) := by
    intro k
    have h1 : Measurable (fun p : sphere (0 : Euc (n + 1)) 1 × Euc n => (p.1 : Euc (n + 1))) :=
      (continuous_subtype_val.comp continuous_fst).measurable
    have h2 : Measurable (fun p : sphere (0 : Euc (n + 1)) 1 × Euc n =>
        crossNormal (fderiv ℝ (P k).map p.2)) :=
      continuous_crossNormal.measurable.comp ((measurable_fderiv ℝ (P k).map).comp measurable_snd)
    exact ((h1.inner h2).abs).ennreal_ofReal
  have hmeas_u : ∀ k,
      Measurable (fun u : sphere (0 : Euc (n + 1)) 1 =>
        ∫⁻ x in (P k).dom,
          ENNReal.ofReal |inner ℝ (u : Euc (n + 1)) (crossNormal (fderiv ℝ (P k).map x))| ∂volume) :=
    fun k => (hmeas_g k).lintegral_prod_right'
  rw [lintegral_tsum (fun k => (hmeas_u k).aemeasurable)]
  have hswap : ∀ k,
      ∫⁻ u : sphere (0 : Euc (n + 1)) 1,
        (∫⁻ x in (P k).dom,
          ENNReal.ofReal |inner ℝ (u : Euc (n + 1)) (crossNormal (fderiv ℝ (P k).map x))| ∂volume)
        ∂volume.toSphere =
      2 * volume (ball (0 : Euc n) 1) * patchArea (P k) := by
    intro k
    rw [lintegral_lintegral_swap (hmeas_g k).aemeasurable]
    simp_rw [lintegral_sphere_abs_inner hn, norm_crossNormal]
    rw [lintegral_const_mul]
    · rfl
    · have hc : Continuous (fun L : Euc n →L[ℝ] Euc (n + 1) => areaJac L) := by
        have heq : (fun L : Euc n →L[ℝ] Euc (n + 1) => areaJac L) =
            fun L => ‖crossNormal L‖ := funext fun L => (norm_crossNormal L).symm
        rw [heq]
        exact continuous_crossNormal.norm
      exact (hc.measurable.comp (measurable_fderiv ℝ (P k).map)).ennreal_ofReal
  simp_rw [hswap]
  rw [ENNReal.tsum_mul_left]

private lemma cauchyInt_le_of_mul_lintegral_le {n : ℕ} {A : Set (Euc (n + 1))} {P : ℕ → C1Patch n}
    {c : ℝ} (hc : 0 < c) (hfin : (∑' k, patchArea (P k)) ≠ ⊤)
    (hle : ENNReal.ofReal c * ∫⁻ u : sphere (0 : Euc (n + 1)) 1, projMeasure u A ∂volume.toSphere ≤
      2 * volume (ball (0 : Euc n) 1) * ∑' k, patchArea (P k)) :
    cauchyInt A ≤ (2 / c) * coverArea P := by
  have hball_ne_top : volume (ball (0 : Euc n) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hrhs_ne_top : 2 * volume (ball (0 : Euc n) 1) * ∑' k, patchArea (P k) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hball_ne_top) hfin
  have hreal := ENNReal.toReal_mono hrhs_ne_top hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hc.le, show (2 : ENNReal).toReal = 2 by norm_num] at hreal
  unfold cauchyInt coverArea unitBallVol
  have hvol_pos : 0 < (volume (ball (0 : Euc n) 1)).toReal := unitBallVol_pos
  rw [div_le_iff₀ hvol_pos]
  have hmul :
      (∫⁻ u : sphere (0 : Euc (n + 1)) 1, projMeasure u A ∂volume.toSphere).toReal ≤
        (2 / c) * (∑' k, patchArea (P k)).toReal * (volume (ball (0 : Euc n) 1)).toReal := by
    have hcne : c ≠ 0 := hc.ne'
    have h1 :
        c * (∫⁻ u : sphere (0 : Euc (n + 1)) 1, projMeasure u A ∂volume.toSphere).toReal ≤
          c * ((2 / c) * (∑' k, patchArea (P k)).toReal * (volume (ball (0 : Euc n) 1)).toReal) := by
      have hring :
          c * ((2 / c) * (∑' k, patchArea (P k)).toReal * (volume (ball (0 : Euc n) 1)).toReal) =
            2 * (volume (ball (0 : Euc n) 1)).toReal * (∑' k, patchArea (P k)).toReal := by
        field_simp [hcne]
      linarith
    exact le_of_mul_le_mul_left h1 hc
  exact hmul

/-- Part 1: Universal `C = 2` bound for compact sets `E`. -/
private lemma part1_compact_bound {n : ℕ} (hn : 1 ≤ n)
    (E : Set (Euc (n + 1))) (P : ℕ → C1Patch n)
    (hE : IsCompact E) (hcov : IsBoundaryCover (frontier E) P)
    (hfin : (∑' k, patchArea (P k)) ≠ ⊤) :
    cauchyInt E ≤ 2 * coverArea P := by
  obtain ⟨_, Z, hZ_null, hZ_sub⟩ := hcov
  have hpt : ∀ u : sphere (0 : Euc (n + 1)) 1,
      1 * projMeasure u E ≤
        ∑' k, ∫⁻ x in (P k).dom,
          ENNReal.ofReal |inner ℝ (u : Euc (n + 1)) (crossNormal (fderiv ℝ (P k).map x))| ∂volume := by
    intro u
    refine projMeasure_le_tsum_of_multiplicity u P E
      (hE.image (projMap u).continuous).isClosed.measurableSet 1 ⟨Z, hZ_null u, ?_⟩
    intro D _ _ _ y hy
    rcases hy.1 with ⟨x, hxE, rfl⟩
    have hy_not_bad := hy.2
    let T : Set ℝ := { t : ℝ | x + t • (u : Euc (n + 1)) ∈ E }
    have hT_nonempty : T.Nonempty := ⟨0, by simpa [T] using hxE⟩
    have hT_closed : IsClosed T := by
      have hcont : Continuous (fun t : ℝ => x + t • (u : Euc (n + 1))) := by fun_prop
      exact hE.isClosed.preimage hcont
    obtain ⟨R, hR⟩ := hE.isBounded.subset_closedBall 0
    have hT_bdd : BddAbove T := by
      refine ⟨R + ‖x‖, fun t ht => ?_⟩
      have hmem : ‖x + t • (u : Euc (n + 1))‖ ≤ R := by
        simpa [mem_closedBall_zero_iff] using hR ht
      have htri : |t| ≤ ‖x + t • (u : Euc (n + 1))‖ + ‖x‖ := by
        calc
          |t| = ‖t • (u : Euc (n + 1))‖ := by
            rw [norm_smul, Real.norm_eq_abs, norm_unit u, mul_one]
          _ = ‖(x + t • (u : Euc (n + 1))) - x‖ := by congr 1; abel
          _ ≤ ‖x + t • (u : Euc (n + 1))‖ + ‖x‖ := norm_sub_le _ _
      linarith [le_abs_self t]
    let t0 : ℝ := sSup T
    have ht0_mem : t0 ∈ T := hT_closed.csSup_mem hT_nonempty hT_bdd
    let p : Euc (n + 1) := x + t0 • (u : Euc (n + 1))
    have hp_mem : p ∈ E := ht0_mem
    have hp_not_int : p ∉ interior E := by
      intro hp_int
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp_int
      have hstep : t0 + r / 2 ∈ T := by
        have hball_mem : x + (t0 + r / 2) • (u : Euc (n + 1)) ∈ ball p r := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hdiff : x + (t0 + r / 2) • (u : Euc (n + 1)) - p = (r / 2) • (u : Euc (n + 1)) := by
            dsimp [p]
            rw [add_smul]
            abel
          rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr), norm_unit u, mul_one]
          linarith
        show x + (t0 + r / 2) • (u : Euc (n + 1)) ∈ E
        exact interior_subset (hball hball_mem)
      have hle : t0 + r / 2 ≤ t0 := le_csSup hT_bdd hstep
      linarith
    have hp_front : p ∈ frontier E := ⟨subset_closure hp_mem, hp_not_int⟩
    have hp_proj : projMap u p = projMap u x := by
      simp [p, map_add, map_smul, projMap_self]
    have hp_cov := hZ_sub hp_front
    rcases hp_cov with hp_patch | hp_Z
    · rcases Set.mem_iUnion.mp hp_patch with ⟨k, a, ha_dom, ha_eq⟩
      have hfa : projMap u ((P k).map a) = projMap u x := by rw [ha_eq, hp_proj]
      have ha_in_union : a ∈ ⋃ m, D k m := by
        by_contra hnot
        apply hy_not_bad
        refine Or.inr (Set.mem_iUnion.mpr ⟨k, a, ⟨ha_dom, hnot⟩, hfa⟩)
      rcases Set.mem_iUnion.mp ha_in_union with ⟨m, ham⟩
      have hmem_img : projMap u x ∈ (fun z => projMap u ((P k).map z)) '' D k m :=
        ⟨a, ham, hfa⟩
      calc
        (1 : ENNReal) = ((fun z => projMap u ((P k).map z)) '' D k m).indicator
            (fun _ => (1 : ENNReal)) (projMap u x) := by
          rw [Set.indicator_of_mem hmem_img]
        _ ≤ ∑' m', ((fun z => projMap u ((P k).map z)) '' D k m').indicator
            (fun _ => (1 : ENNReal)) (projMap u x) := ENNReal.le_tsum m
        _ ≤ ∑' k', ∑' m', ((fun z => projMap u ((P k').map z)) '' D k' m').indicator
            (fun _ => (1 : ENNReal)) (projMap u x) := ENNReal.le_tsum k
    · exfalso
      apply hy_not_bad
      exact Or.inl ⟨p, hp_Z, hp_proj⟩
  have hint :
      ENNReal.ofReal 1 * ∫⁻ u : sphere (0 : Euc (n + 1)) 1, projMeasure u E ∂volume.toSphere ≤
        2 * volume (ball (0 : Euc n) 1) * ∑' k, patchArea (P k) := by
    rw [ENNReal.ofReal_one, one_mul, ← lintegral_tsum_crossNormal hn P]
    refine lintegral_mono fun u => ?_
    simpa [one_mul] using hpt u
  have hres := cauchyInt_le_of_mul_lintegral_le (c := 1) zero_lt_one hfin hint
  simpa using hres

/-- Part 2: Sharp `C = 1` bound for bounded open sets `U`. -/
private lemma part2_open_bound {n : ℕ} (hn : 1 ≤ n)
    (U : Set (Euc (n + 1))) (P : ℕ → C1Patch n)
    (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    (hcov : IsBoundaryCover (frontier U) P)
    (hfin : (∑' k, patchArea (P k)) ≠ ⊤) :
    cauchyInt U ≤ coverArea P := by
  obtain ⟨_, Z, hZ_null, hZ_sub⟩ := hcov
  have hpt : ∀ u : sphere (0 : Euc (n + 1)) 1,
      2 * projMeasure u U ≤
        ∑' k, ∫⁻ x in (P k).dom,
          ENNReal.ofReal |inner ℝ (u : Euc (n + 1)) (crossNormal (fderiv ℝ (P k).map x))| ∂volume := by
    intro u
    refine projMeasure_le_tsum_of_multiplicity u P U
      (isOpen_projMap_image u hU_open).measurableSet 2 ⟨Z, hZ_null u, ?_⟩
    intro D _ hD_inj _ y hy
    rcases hy.1 with ⟨x, hxU, rfl⟩
    have hy_not_bad := hy.2
    let T : Set ℝ := { t : ℝ | x + t • (u : Euc (n + 1)) ∈ U }
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open x hxU
    have hpos_mem : δ / 2 ∈ T := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hδ), norm_unit u, mul_one]
      linarith
    have hneg_mem : -(δ / 2) ∈ T := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_neg, abs_of_pos (half_pos hδ), norm_unit u, mul_one]
      linarith
    have hT_ne : T.Nonempty := ⟨δ / 2, hpos_mem⟩
    obtain ⟨R, hR⟩ := hU_bdd.subset_closedBall 0
    have hT_bddAbove : BddAbove T := by
      refine ⟨R + ‖x‖, fun t ht => ?_⟩
      have hmem : ‖x + t • (u : Euc (n + 1))‖ ≤ R := by
        simpa [mem_closedBall_zero_iff] using hR ht
      have htri : |t| ≤ ‖x + t • (u : Euc (n + 1))‖ + ‖x‖ := by
        calc
          |t| = ‖t • (u : Euc (n + 1))‖ := by
            rw [norm_smul, Real.norm_eq_abs, norm_unit u, mul_one]
          _ = ‖(x + t • (u : Euc (n + 1))) - x‖ := by congr 1; abel
          _ ≤ ‖x + t • (u : Euc (n + 1))‖ + ‖x‖ := norm_sub_le _ _
      linarith [le_abs_self t]
    have hT_bddBelow : BddBelow T := by
      refine ⟨-(R + ‖x‖), fun t ht => ?_⟩
      have hmem : ‖x + t • (u : Euc (n + 1))‖ ≤ R := by
        simpa [mem_closedBall_zero_iff] using hR ht
      have htri : |t| ≤ ‖x + t • (u : Euc (n + 1))‖ + ‖x‖ := by
        calc
          |t| = ‖t • (u : Euc (n + 1))‖ := by
            rw [norm_smul, Real.norm_eq_abs, norm_unit u, mul_one]
          _ = ‖(x + t • (u : Euc (n + 1))) - x‖ := by congr 1; abel
          _ ≤ ‖x + t • (u : Euc (n + 1))‖ + ‖x‖ := norm_sub_le _ _
      linarith [neg_le_abs t]
    let tp : ℝ := sSup T
    let tm : ℝ := sInf T
    have htm_lt_tp : tm < tp := by
      have h1 : tm ≤ -(δ / 2) := csInf_le hT_bddBelow hneg_mem
      have h2 : δ / 2 ≤ tp := le_csSup hT_bddAbove hpos_mem
      linarith
    let pp : Euc (n + 1) := x + tp • (u : Euc (n + 1))
    let pm : Euc (n + 1) := x + tm • (u : Euc (n + 1))
    have hpp_ne_pm : pp ≠ pm := by
      intro heq
      have hsub : (tp - tm) • (u : Euc (n + 1)) = 0 := by
        rw [sub_smul]
        have h1 : tp • (u : Euc (n + 1)) = tm • (u : Euc (n + 1)) := add_left_cancel heq
        rw [h1, sub_self]
      rcases smul_eq_zero.mp hsub with h0 | hu0
      · linarith
      · exact unit_ne_zero u hu0
    have hpp_front : pp ∈ frontier U := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨t, htT, hlt⟩ := exists_lt_of_lt_csSup hT_ne (by linarith : tp - ε < tp)
        have hle : t ≤ tp := le_csSup hT_bddAbove htT
        refine ⟨x + t • (u : Euc (n + 1)), htT, ?_⟩
        rw [dist_eq_norm]
        have hdiff : pp - (x + t • (u : Euc (n + 1))) = (tp - t) • (u : Euc (n + 1)) := by
          dsimp [pp]
          rw [sub_smul]
          abel
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), norm_unit u, mul_one]
        linarith
      · rw [hU_open.interior_eq]
        intro hppU
        obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hU_open pp hppU
        have hstep : tp + r / 2 ∈ T := by
          apply hb
          rw [Metric.mem_ball, dist_eq_norm]
          have hdiff : x + (tp + r / 2) • (u : Euc (n + 1)) - pp = (r / 2) • (u : Euc (n + 1)) := by
            dsimp [pp]
            rw [add_smul]
            abel
          rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr), norm_unit u, mul_one]
          linarith
        linarith [le_csSup hT_bddAbove hstep]
    have hpm_front : pm ∈ frontier U := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨t, htT, hlt⟩ := exists_lt_of_csInf_lt hT_ne (by linarith : tm < tm + ε)
        have hle : tm ≤ t := csInf_le hT_bddBelow htT
        refine ⟨x + t • (u : Euc (n + 1)), htT, ?_⟩
        rw [dist_eq_norm]
        have hdiff : pm - (x + t • (u : Euc (n + 1))) = (tm - t) • (u : Euc (n + 1)) := by
          dsimp [pm]
          rw [sub_smul]
          abel
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith), norm_unit u, mul_one]
        linarith
      · rw [hU_open.interior_eq]
        intro hpmU
        obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hU_open pm hpmU
        have hstep : tm - r / 2 ∈ T := by
          apply hb
          rw [Metric.mem_ball, dist_eq_norm]
          have hdiff : x + (tm - r / 2) • (u : Euc (n + 1)) - pm = -(r / 2) • (u : Euc (n + 1)) := by
            dsimp [pm]
            rw [sub_smul, neg_smul]
            abel
          rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr), norm_unit u,
            mul_one]
          linarith
        linarith [csInf_le hT_bddBelow hstep]
    have hpp_proj : projMap u pp = projMap u x := by
      simp [pp, map_add, map_smul, projMap_self]
    have hpm_proj : projMap u pm = projMap u x := by
      simp [pm, map_add, map_smul, projMap_self]
    have hlocate : ∀ p ∈ frontier U, projMap u p = projMap u x →
        ∃ k m, ∃ a ∈ D k m, (P k).map a = p := by
      intro p hp_fr hp_pr
      rcases hZ_sub hp_fr with hp_patch | hp_Z
      · rcases Set.mem_iUnion.mp hp_patch with ⟨k, a, ha_dom, ha_eq⟩
        have hfa : projMap u ((P k).map a) = projMap u x := by rw [ha_eq, hp_pr]
        have ha_in_u : a ∈ ⋃ m, D k m := by
          by_contra hnot
          exact hy_not_bad (Or.inr (Set.mem_iUnion.mpr ⟨k, a, ⟨ha_dom, hnot⟩, hfa⟩))
        rcases Set.mem_iUnion.mp ha_in_u with ⟨m, ham⟩
        exact ⟨k, m, a, ham, ha_eq⟩
      · exact (hy_not_bad (Or.inl ⟨p, hp_Z, hp_pr⟩)).elim
    obtain ⟨k1, m1, a1, ha1_mem, ha1_eq⟩ := hlocate pp hpp_front hpp_proj
    obtain ⟨k2, m2, a2, ha2_mem, ha2_eq⟩ := hlocate pm hpm_front hpm_proj
    have hmem1 : projMap u x ∈ (fun z => projMap u ((P k1).map z)) '' D k1 m1 :=
      ⟨a1, ha1_mem, by dsimp only; rw [ha1_eq, hpp_proj]⟩
    have hmem2 : projMap u x ∈ (fun z => projMap u ((P k2).map z)) '' D k2 m2 :=
      ⟨a2, ha2_mem, by dsimp only; rw [ha2_eq, hpm_proj]⟩
    by_cases hk : k1 = k2
    · subst hk
      have hm : m1 ≠ m2 := by
        intro hmeq
        subst hmeq
        have ha_eq : a1 = a2 :=
          hD_inj k1 m1 ha1_mem ha2_mem (by dsimp only; rw [ha1_eq, ha2_eq, hpp_proj, hpm_proj])
        exact hpp_ne_pm (by rw [← ha1_eq, ← ha2_eq, ha_eq])
      have hinner :
          (2 : ENNReal) ≤ ∑' m, ((fun z => projMap u ((P k1).map z)) '' D k1 m).indicator
            (fun _ => (1 : ENNReal)) (projMap u x) := by
        calc
          (2 : ENNReal) = 1 + 1 := by norm_num
          _ = ((fun z => projMap u ((P k1).map z)) '' D k1 m1).indicator (fun _ => (1 : ENNReal)) (projMap u x) +
              ((fun z => projMap u ((P k1).map z)) '' D k1 m2).indicator (fun _ => (1 : ENNReal)) (projMap u x) := by
            rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2]
          _ = ∑ m ∈ ({m1, m2} : Finset ℕ),
                ((fun z => projMap u ((P k1).map z)) '' D k1 m).indicator (fun _ => (1 : ENNReal)) (projMap u x) := by
            rw [Finset.sum_pair hm]
          _ ≤ ∑' m, ((fun z => projMap u ((P k1).map z)) '' D k1 m).indicator
                (fun _ => (1 : ENNReal)) (projMap u x) := ENNReal.sum_le_tsum _
      exact hinner.trans (ENNReal.le_tsum k1)
    · have h1 :
          (1 : ENNReal) ≤ ∑' m, ((fun z => projMap u ((P k1).map z)) '' D k1 m).indicator
            (fun _ => (1 : ENNReal)) (projMap u x) := by
        calc
          (1 : ENNReal) = ((fun z => projMap u ((P k1).map z)) '' D k1 m1).indicator
              (fun _ => (1 : ENNReal)) (projMap u x) := by rw [Set.indicator_of_mem hmem1]
          _ ≤ _ := ENNReal.le_tsum m1
      have h2 :
          (1 : ENNReal) ≤ ∑' m, ((fun z => projMap u ((P k2).map z)) '' D k2 m).indicator
            (fun _ => (1 : ENNReal)) (projMap u x) := by
        calc
          (1 : ENNReal) = ((fun z => projMap u ((P k2).map z)) '' D k2 m2).indicator
              (fun _ => (1 : ENNReal)) (projMap u x) := by rw [Set.indicator_of_mem hmem2]
          _ ≤ _ := ENNReal.le_tsum m2
      calc
        (2 : ENNReal) = 1 + 1 := by norm_num
        _ ≤ (∑' m, ((fun z => projMap u ((P k1).map z)) '' D k1 m).indicator (fun _ => (1 : ENNReal)) (projMap u x)) +
            (∑' m, ((fun z => projMap u ((P k2).map z)) '' D k2 m).indicator (fun _ => (1 : ENNReal)) (projMap u x)) :=
          add_le_add h1 h2
        _ = ∑ k ∈ ({k1, k2} : Finset ℕ),
              ∑' m, ((fun z => projMap u ((P k).map z)) '' D k m).indicator (fun _ => (1 : ENNReal)) (projMap u x) := by
          rw [Finset.sum_pair hk]
        _ ≤ _ := ENNReal.sum_le_tsum _
  have hint :
      ENNReal.ofReal 2 * ∫⁻ u : sphere (0 : Euc (n + 1)) 1, projMeasure u U ∂volume.toSphere ≤
        2 * volume (ball (0 : Euc n) 1) * ∑' k, patchArea (P k) := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num, ← lintegral_const_mul' 2 _ (by norm_num),
      ← lintegral_tsum_crossNormal hn P]
    exact lintegral_mono hpt
  have hres := cauchyInt_le_of_mul_lintegral_le (c := 2) zero_lt_two hfin hint
  simpa using hres

/-- Part 3: Sharp `C = 1` bound for projection-regular compact sets `E`. -/
private lemma part3_regular_compact_bound {n : ℕ} (hn : 1 ≤ n)
    (E : Set (Euc (n + 1))) (P : ℕ → C1Patch n)
    (hE : IsCompact E)
    (hreg : ∀ u : sphere (0 : Euc (n + 1)) 1, projMeasure u E = projMeasure u (interior E))
    (hcov : IsBoundaryCover (frontier E) P)
    (hfin : (∑' k, patchArea (P k)) ≠ ⊤) :
    cauchyInt E ≤ coverArea P := by
  have hcov_int : IsBoundaryCover (frontier (interior E)) P := by
    refine ⟨hcov.1, ?_⟩
    obtain ⟨Z, hZ_null, hZ_sub⟩ := hcov.2
    refine ⟨Z, hZ_null, ?_⟩
    have hfr : frontier (interior E) ⊆ frontier E := by
      intro x hx
      refine ⟨closure_mono interior_subset hx.1, ?_⟩
      simpa [interior_interior] using hx.2
    exact hfr.trans hZ_sub
  have hcauchy_eq : cauchyInt E = cauchyInt (interior E) := by
    unfold cauchyInt
    congr 2
    refine lintegral_congr fun u => hreg u
  rw [hcauchy_eq]
  exact part2_open_bound hn (interior E) P isOpen_interior
    (hE.isBounded.subset interior_subset) hcov_int hfin

/-! ### Section 4: Embedding, Hemisphere Patch Toolkit, and Closed Unit Ball (Part 4) -/

/-- Isometric embedding `Euc n →ₗᵢ[ℝ] Euc (n + 1)` placing `0` in the last coordinate. -/
private noncomputable def embed {n : ℕ} : Euc n →ₗᵢ[ℝ] Euc (n + 1) where
  toLinearMap :=
    { toFun := fun x' => WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i : Fin n => x' i) (0 : ℝ))
      map_add' := fun x y => by
        ext j
        refine Fin.lastCases ?_ ?_ j
        · simp
        · intro i; simp
      map_smul' := fun c x => by
        ext j
        refine Fin.lastCases ?_ ?_ j
        · simp
        · intro i; simp }
  norm_map' := fun x => by
    change ‖WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i : Fin n => x i) (0 : ℝ))‖ = ‖x‖
    have hsq :
        ‖WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i : Fin n => x i) (0 : ℝ))‖ ^ 2 =
          ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      simp
    nlinarith [norm_nonneg (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (fun i : Fin n => x i) (0 : ℝ))),
      norm_nonneg x]

private lemma embed_apply_castSucc {n : ℕ} (x' : Euc n) (i : Fin n) :
    embed x' i.castSucc = x' i := by
  simp [embed]

private lemma embed_apply_last {n : ℕ} (x' : Euc n) :
    embed x' (Fin.last n) = 0 := by
  simp [embed]

private lemma embed_single {n : ℕ} (k : Fin n) :
    embed (EuclideanSpace.single k 1) = EuclideanSpace.single k.castSucc (1 : ℝ) := by
  ext j
  refine Fin.lastCases ?_ ?_ j
  · simp [embed_apply_last, (Fin.castSucc_lt_last k).ne']
  · intro i
    rw [embed_apply_castSucc]
    simp [PiLp.single_apply, Fin.castSucc_inj]

private lemma inner_embed_eLast {n : ℕ} (x' : Euc n) :
    inner ℝ (embed x') (EuclideanSpace.single (Fin.last n) (1 : ℝ)) = 0 := by
  rw [EuclideanSpace.inner_single_right]
  simp [embed_apply_last]

private lemma crossNormal_embed {n : ℕ} :
    crossNormal (embed (n := n)).toContinuousLinearMap =
      (-1 : ℝ) ^ n • EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
  ext j
  refine Fin.lastCases ?_ ?_ j
  · simp only [crossNormal, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, ↓reduceIte, mul_one, Fin.val_last]
    have hmat :
        (Matrix.of fun (i : Fin n) (k : Fin n) =>
          (embed.toContinuousLinearMap (EuclideanSpace.single k 1)) ((Fin.last n).succAbove i)) =
        (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i k
      simp only [Matrix.of_apply, LinearIsometry.coe_toContinuousLinearMap, Fin.succAbove_last,
        embed_apply_castSucc, PiLp.single_apply, Matrix.one_apply]
    rw [hmat, Matrix.det_one, mul_one]
  · intro i
    have horth := inner_apply_crossNormal (embed (n := n)).toContinuousLinearMap
      (EuclideanSpace.single i 1)
    simp only [LinearIsometry.coe_toContinuousLinearMap, embed_single,
      EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul] at horth
    rw [horth]
    simp [(Fin.castSucc_lt_last i).ne]

private lemma areaJac_embed {n : ℕ} :
    areaJac (embed (n := n)).toContinuousLinearMap = 1 := by
  rw [← norm_crossNormal, crossNormal_embed, norm_smul, Real.norm_eq_abs, abs_pow,
    abs_neg, abs_one, one_pow, one_mul]
  simp

private def emptyPatch (n : ℕ) : C1Patch n where
  dom := ∅
  dom_open := isOpen_empty
  map := fun _ => 0
  contDiffOn := contDiffOn_empty
  injOn := Set.injOn_empty _

private lemma patchArea_emptyPatch (n : ℕ) : patchArea (emptyPatch n) = 0 := by
  simp [patchArea, emptyPatch]

private lemma volume_sphere_zero {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    volume (sphere (0 : Euc n) r) = 0 := by
  have : Nontrivial (Euc n) := nontrivial_euc hn
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hemp : sphere (0 : Euc n) r = ∅ := by
      ext x
      simp only [mem_sphere_zero_iff_norm, Set.mem_empty_iff_false, iff_false]
      linarith [norm_nonneg x]
    rw [hemp, measure_empty]
  · simp [sphere_zero]
  · rw [← closedBall_sdiff_ball,
      measure_sdiff ball_subset_closedBall measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
      Measure.addHaar_closedBall_eq_addHaar_ball, tsub_self]

private lemma projMap_image_sphere_null {n : ℕ} (hn : 1 ≤ n)
    (u : sphere (0 : Euc (n + 1)) 1) (c : Euc (n + 1)) (r : ℝ) :
    volume (projMap u '' ((fun x' : Euc n => c + embed x') '' sphere (0 : Euc n) r)) = 0 := by
  let T : Euc n →ₗ[ℝ] Euc n := ((projMap u).comp embed.toContinuousLinearMap).toLinearMap
  have himg :
      projMap u '' ((fun x' : Euc n => c + embed x') '' sphere (0 : Euc n) r) =
        (fun y : Euc n => (-projMap u c) + y) ⁻¹' (T '' sphere (0 : Euc n) r) := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage, T, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
    constructor
    · rintro ⟨_, ⟨x', hx', rfl⟩, rfl⟩
      refine ⟨x', hx', ?_⟩
      rw [map_add]
      abel
    · rintro ⟨x', hx', heq⟩
      refine ⟨c + embed x', ⟨x', hx', rfl⟩, ?_⟩
      rw [map_add]
      have h1 : projMap u (embed x') = -projMap u c + y := heq
      rw [h1]
      abel
  rw [himg, measure_preimage_add, Measure.addHaar_image_linearMap, volume_sphere_zero hn r,
    mul_zero]

/-- Parametrization of an open upper (`sgn = 1`) or lower (`sgn = -1`) hemisphere of
`sphere c r` over `ball (0 : Euc n) 1`. -/
private noncomputable def hemiMap {n : ℕ} (c : Euc (n + 1)) (r sgn : ℝ) (x' : Euc n) :
    Euc (n + 1) :=
  c + r • (embed x' + (sgn * Real.sqrt (1 - ‖x'‖ ^ 2)) • EuclideanSpace.single (Fin.last n) 1)

private noncomputable def hemiDeriv {n : ℕ} (r sgn : ℝ) (x' : Euc n) :
    Euc n →L[ℝ] Euc (n + 1) :=
  r • (embed.toContinuousLinearMap -
    (sgn / Real.sqrt (1 - ‖x'‖ ^ 2)) •
      ContinuousLinearMap.smulRight (innerSL ℝ x') (EuclideanSpace.single (Fin.last n) 1))

private lemma hasFDerivAt_norm_sq_euc {n : ℕ} (x' : Euc n) :
    HasFDerivAt (fun y : Euc n => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x') x' := by
  have heq : (fun y : Euc n => ‖y‖ ^ 2) = fun y : Euc n => inner ℝ y y :=
    funext fun y => (real_inner_self_eq_norm_sq y).symm
  rw [heq]
  have h1 : HasFDerivAt (fun t : Euc n => inner ℝ t t)
      ((fderivInnerCLM ℝ (x', x')).comp
        ((ContinuousLinearMap.id ℝ (Euc n)).prod (ContinuousLinearMap.id ℝ (Euc n)))) x' :=
    (hasFDerivAt_id x').inner ℝ (hasFDerivAt_id x')
  have hL :
      (fderivInnerCLM ℝ (x', x')).comp
        ((ContinuousLinearMap.id ℝ (Euc n)).prod (ContinuousLinearMap.id ℝ (Euc n))) =
      (2 : ℝ) • innerSL ℝ x' := by
    ext v
    simp [real_inner_comm, two_mul]
  rwa [hL] at h1

private lemma hemiMap_hasFDerivAt {n : ℕ} (c : Euc (n + 1)) (r sgn : ℝ)
    {x' : Euc n} (hx' : x' ∈ ball (0 : Euc n) 1) :
    HasFDerivAt (hemiMap c r sgn) (hemiDeriv r sgn x') x' := by
  have hpos : 0 < 1 - ‖x'‖ ^ 2 := by
    have hlt : ‖x'‖ < 1 := mem_ball_zero_iff.mp hx'
    nlinarith [norm_nonneg x']
  have hsq_pos : 0 < Real.sqrt (1 - ‖x'‖ ^ 2) := Real.sqrt_pos.mpr hpos
  have h1 : HasFDerivAt (fun y : Euc n => 1 - ‖y‖ ^ 2) (-((2 : ℝ) • innerSL ℝ x')) x' := by
    have hsub := (hasFDerivAt_const (1 : ℝ) x').fun_sub (hasFDerivAt_norm_sq_euc x')
    simpa [zero_sub] using hsub
  have h2 : HasFDerivAt (fun y : Euc n => Real.sqrt (1 - ‖y‖ ^ 2))
      ((1 / (2 * Real.sqrt (1 - ‖x'‖ ^ 2))) • (-((2 : ℝ) • innerSL ℝ x'))) x' := by
    have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (1 - ‖x'‖ ^ 2))) (1 - ‖x'‖ ^ 2) := by
      simpa [div_eq_mul_inv] using Real.hasDerivAt_sqrt hpos.ne'
    exact hsqrt.comp_hasFDerivAt x' h1
  have h2' : HasFDerivAt (fun y : Euc n => sgn * Real.sqrt (1 - ‖y‖ ^ 2))
      (-(sgn / Real.sqrt (1 - ‖x'‖ ^ 2)) • innerSL ℝ x') x' := by
    have hsc := h2.const_mul sgn
    have hL2 :
        sgn • ((1 / (2 * Real.sqrt (1 - ‖x'‖ ^ 2))) • (-((2 : ℝ) • innerSL ℝ x'))) =
          -(sgn / Real.sqrt (1 - ‖x'‖ ^ 2)) • innerSL ℝ x' := by
      ext v
      simp only [FunLike.coe_smul, FunLike.coe_neg, Pi.smul_apply,
        Pi.neg_apply, innerSL_apply_apply, smul_eq_mul]
      field_simp [hsq_pos.ne']
    rwa [hL2] at hsc
  have h3 : HasFDerivAt
      (fun y : Euc n =>
        (sgn * Real.sqrt (1 - ‖y‖ ^ 2)) • EuclideanSpace.single (Fin.last n) (1 : ℝ))
      ((-(sgn / Real.sqrt (1 - ‖x'‖ ^ 2)) • innerSL ℝ x').smulRight
        (EuclideanSpace.single (Fin.last n) 1)) x' :=
    h2'.smul_const (EuclideanSpace.single (Fin.last n) 1)
  have h4 := ((embed.toContinuousLinearMap.hasFDerivAt.fun_add h3).const_smul r).const_add c
  have hL4 :
      r • (embed.toContinuousLinearMap +
        (-(sgn / Real.sqrt (1 - ‖x'‖ ^ 2)) • innerSL ℝ x').smulRight
          (EuclideanSpace.single (Fin.last n) 1)) =
      hemiDeriv r sgn x' := by
    ext v
    simp [hemiDeriv, neg_smul, sub_eq_add_neg]
  rw [hL4] at h4
  exact h4

private lemma hemiMap_contDiffOn {n : ℕ} (c : Euc (n + 1)) (r sgn : ℝ) :
    ContDiffOn ℝ 1 (hemiMap c r sgn) (ball (0 : Euc n) 1) := by
  intro x' hx'
  have hpos : 0 < 1 - ‖x'‖ ^ 2 := by
    have hlt : ‖x'‖ < 1 := mem_ball_zero_iff.mp hx'
    nlinarith [norm_nonneg x']
  have hsqrt : ContDiffAt ℝ 1 (fun y : Euc n => Real.sqrt (1 - ‖y‖ ^ 2)) x' :=
    (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt hpos.ne'
  have hsmul : ContDiffAt ℝ 1
      (fun y : Euc n =>
        (sgn * Real.sqrt (1 - ‖y‖ ^ 2)) • EuclideanSpace.single (Fin.last n) (1 : ℝ)) x' :=
    (contDiffAt_const.mul hsqrt).smul contDiffAt_const
  have hsum : ContDiffAt ℝ 1
      (fun y : Euc n =>
        embed y + (sgn * Real.sqrt (1 - ‖y‖ ^ 2)) • EuclideanSpace.single (Fin.last n) (1 : ℝ)) x' :=
    embed.toContinuousLinearMap.contDiff.contDiffAt.add hsmul
  have htot : ContDiffAt ℝ 1 (hemiMap c r sgn) x' :=
    contDiffAt_const.add (hsum.const_smul r)
  exact htot.contDiffWithinAt

private lemma hemiMap_injOn {n : ℕ} (c : Euc (n + 1)) {r : ℝ} (hr : 0 < r) (sgn : ℝ) :
    Set.InjOn (hemiMap c r sgn) (ball (0 : Euc n) 1) := by
  intro x' _ y' _ hxy
  ext i
  have hcoord := congrArg (fun z : Euc (n + 1) => z i.castSucc) hxy
  simp only [hemiMap, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, embed_apply_castSucc,
    PiLp.single_apply, (Fin.castSucc_lt_last i).ne, ↓reduceIte, mul_zero, add_zero] at hcoord
  have hmul : r * x' i = r * y' i := add_left_cancel hcoord
  exact mul_left_cancel₀ hr.ne' hmul

private noncomputable def hemiPatch {n : ℕ} (c : Euc (n + 1)) (r : ℝ) (hr : 0 < r) (sgn : ℝ) :
    C1Patch n where
  dom := ball (0 : Euc n) 1
  dom_open := isOpen_ball
  map := hemiMap c r sgn
  contDiffOn := hemiMap_contDiffOn c r sgn
  injOn := hemiMap_injOn c hr sgn

private lemma hemiMap_mem_sphere {n : ℕ} (c : Euc (n + 1)) {r : ℝ} (hr : 0 < r)
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) {x' : Euc n} (hx' : x' ∈ ball (0 : Euc n) 1) :
    hemiMap c r sgn x' ∈ sphere c r := by
  rw [mem_sphere_iff_norm]
  have hdiff : hemiMap c r sgn x' - c =
      r • (embed x' + (sgn * Real.sqrt (1 - ‖x'‖ ^ 2)) • EuclideanSpace.single (Fin.last n) 1) := by
    simp [hemiMap]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have hpos : 0 < 1 - ‖x'‖ ^ 2 := by
    have hlt : ‖x'‖ < 1 := mem_ball_zero_iff.mp hx'
    nlinarith [norm_nonneg x']
  have horth : inner ℝ (embed x')
      ((sgn * Real.sqrt (1 - ‖x'‖ ^ 2)) • EuclideanSpace.single (Fin.last n) (1 : ℝ)) = 0 := by
    rw [inner_smul_right, inner_embed_eLast, mul_zero]
  have hsq :
      ‖embed x' + (sgn * Real.sqrt (1 - ‖x'‖ ^ 2)) • EuclideanSpace.single (Fin.last n) (1 : ℝ)‖ ^ 2 = 1 := by
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_real horth, ← sq, ← sq, embed.norm_map,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, Real.sq_sqrt hpos.le]
    have hsgnsq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hsingle : ‖EuclideanSpace.single (Fin.last n) (1 : ℝ)‖ = 1 := by simp
    rw [hsgnsq, hsingle]
    ring
  have hnorm1 :
      ‖embed x' + (sgn * Real.sqrt (1 - ‖x'‖ ^ 2)) • EuclideanSpace.single (Fin.last n) (1 : ℝ)‖ = 1 := by
    nlinarith [norm_nonneg (embed x' +
      (sgn * Real.sqrt (1 - ‖x'‖ ^ 2)) • EuclideanSpace.single (Fin.last n) (1 : ℝ))]
  rw [hnorm1, mul_one]

private lemma hemiMap_last_coord {n : ℕ} (c : Euc (n + 1)) (r sgn : ℝ) (x' : Euc n) :
    hemiMap c r sgn x' (Fin.last n) = c (Fin.last n) + r * (sgn * Real.sqrt (1 - ‖x'‖ ^ 2)) := by
  simp [hemiMap, embed_apply_last]

private lemma disjoint_hemiPatch_upper_lower {n : ℕ} (c : Euc (n + 1)) {r : ℝ} (hr : 0 < r) :
    Disjoint ((hemiPatch c r hr 1).map '' (hemiPatch c r hr 1).dom)
      ((hemiPatch c r hr (-1)).map '' (hemiPatch c r hr (-1)).dom) := by
  rw [Set.disjoint_left]
  rintro p ⟨x', hx', rfl⟩ ⟨y', hy', hy_eq⟩
  have hpos1 : 0 < Real.sqrt (1 - ‖x'‖ ^ 2) :=
    Real.sqrt_pos.mpr (by have := mem_ball_zero_iff.mp hx'; nlinarith [norm_nonneg x'])
  have hpos2 : 0 < Real.sqrt (1 - ‖y'‖ ^ 2) :=
    Real.sqrt_pos.mpr (by have := mem_ball_zero_iff.mp hy'; nlinarith [norm_nonneg y'])
  have hlast := congrArg (fun z : Euc (n + 1) => z (Fin.last n)) hy_eq
  dsimp [hemiPatch] at hlast
  rw [hemiMap_last_coord, hemiMap_last_coord] at hlast
  nlinarith

private lemma sphere_subset_hemi_union_equator {n : ℕ} (c : Euc (n + 1)) {r : ℝ} (hr : 0 < r) :
    sphere c r ⊆
      ((hemiPatch c r hr 1).map '' (hemiPatch c r hr 1).dom) ∪
      ((hemiPatch c r hr (-1)).map '' (hemiPatch c r hr (-1)).dom) ∪
      ((fun x' : Euc n => c + embed x') '' sphere (0 : Euc n) r) := by
  intro p hp
  have hp_norm : ‖p - c‖ = r := mem_sphere_iff_norm.mp hp
  let d : Euc (n + 1) := p - c
  let x' : Euc n := (splitEquiv n d).1
  let t : ℝ := d (Fin.last n)
  have hnsq : ‖x'‖ ^ 2 + t ^ 2 = r ^ 2 := by
    have h1 := splitEquiv_norm_sq d
    rw [splitEquiv_apply_snd] at h1
    dsimp [d] at h1
    rw [hp_norm] at h1
    exact h1.symm
  have hp_decomp : p = c + embed x' + t • EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp [embed_apply_last, t, d]
    · intro i
      simp [embed_apply_castSucc, (Fin.castSucc_lt_last i).ne, x',
        splitEquiv_apply_fst, d]
  rcases lt_trichotomy t 0 with ht | ht | ht
  · refine Or.inl (Or.inr ⟨r⁻¹ • x', ?_, ?_⟩)
    · dsimp [hemiPatch]
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
      have hlt : ‖x'‖ < r := by
        have hsq : ‖x'‖ ^ 2 < r ^ 2 := by nlinarith
        nlinarith [norm_nonneg x']
      rw [inv_mul_lt_iff₀ hr, mul_one]
      exact hlt
    · dsimp [hemiPatch, hemiMap]
      have hsqrt : Real.sqrt (1 - ‖r⁻¹ • x'‖ ^ 2) = -t / r := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, mul_pow, inv_pow]
        have hval : 1 - (r ^ 2)⁻¹ * ‖x'‖ ^ 2 = (-t / r) ^ 2 := by
          field_simp [hr.ne']
          linarith [hnsq]
        rw [hval, Real.sqrt_sq (div_nonneg (by linarith) hr.le)]
      rw [hsqrt, hp_decomp, map_smul, smul_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul,
        smul_smul]
      have hcoef : r * (-1 * (-t / r)) = t := by field_simp [hr.ne']
      rw [hcoef, add_assoc]
  · refine Or.inr ⟨x', ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm]
      rw [ht] at hnsq
      nlinarith [norm_nonneg x']
    · rw [hp_decomp, ht, zero_smul, add_zero]
  · refine Or.inl (Or.inl ⟨r⁻¹ • x', ?_, ?_⟩)
    · dsimp [hemiPatch]
      rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
      have hlt : ‖x'‖ < r := by
        have hsq : ‖x'‖ ^ 2 < r ^ 2 := by nlinarith
        nlinarith [norm_nonneg x']
      rw [inv_mul_lt_iff₀ hr, mul_one]
      exact hlt
    · dsimp [hemiPatch, hemiMap]
      have hsqrt : Real.sqrt (1 - ‖r⁻¹ • x'‖ ^ 2) = t / r := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, mul_pow, inv_pow]
        have hval : 1 - (r ^ 2)⁻¹ * ‖x'‖ ^ 2 = (t / r) ^ 2 := by
          field_simp [hr.ne']
          linarith [hnsq]
        rw [hval, Real.sqrt_sq (by positivity)]
      rw [hsqrt, hp_decomp, map_smul, smul_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul,
        smul_smul]
      have hcoef : r * (1 * (t / r)) = t := by field_simp [hr.ne']
      rw [hcoef, add_assoc]

private lemma areaJac_hemiDeriv {n : ℕ} {r sgn : ℝ} (hr : 0 < r)
    (hsgn : sgn = 1 ∨ sgn = -1) {x' : Euc n} (hx' : x' ∈ ball (0 : Euc n) 1) :
    areaJac (hemiDeriv r sgn x') = r ^ n / Real.sqrt (1 - ‖x'‖ ^ 2) := by
  have hpos : 0 < 1 - ‖x'‖ ^ 2 := by
    have hlt : ‖x'‖ < 1 := mem_ball_zero_iff.mp hx'
    nlinarith [norm_nonneg x']
  let s : ℝ := Real.sqrt (1 - ‖x'‖ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
  have hs_sq : s ^ 2 = 1 - ‖x'‖ ^ 2 := Real.sq_sqrt hpos.le
  have hsgnsq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  let ν : Euc (n + 1) := embed x' + (sgn * s) • EuclideanSpace.single (Fin.last n) 1
  have hν_norm : ‖ν‖ = 1 := by
    have horth : inner ℝ (embed x') ((sgn * s) • EuclideanSpace.single (Fin.last n) (1 : ℝ)) = 0 := by
      rw [inner_smul_right, inner_embed_eLast, mul_zero]
    have hsq : ‖ν‖ ^ 2 = 1 := by
      dsimp [ν]
      rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_real horth, ← sq, ← sq, embed.norm_map,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, hsgnsq, hs_sq]
      have hsingle : ‖EuclideanSpace.single (Fin.last n) (1 : ℝ)‖ = 1 := by simp
      rw [hsingle]
      ring
    nlinarith [norm_nonneg ν]
  have hν_orth : ∀ k : Fin n,
      inner ℝ (hemiDeriv r sgn x' (EuclideanSpace.single k 1)) ν = 0 := by
    intro k
    dsimp [hemiDeriv, ν]
    simp only [FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply,
      Pi.sub_apply, LinearIsometry.coe_toContinuousLinearMap, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply]
    have horth_e : inner ℝ (EuclideanSpace.single (Fin.last n) (1 : ℝ)) (embed x') = 0 := by
      rw [real_inner_comm]
      exact inner_embed_eLast x'
    have h1 : inner ℝ (embed (EuclideanSpace.single k (1 : ℝ)))
        (embed x' + (sgn * s) • EuclideanSpace.single (Fin.last n) (1 : ℝ)) = x' k := by
      rw [inner_add_right, embed.inner_map_map, inner_smul_right, inner_embed_eLast, mul_zero,
        add_zero, EuclideanSpace.inner_single_left]
      simp
    have h2 : inner ℝ ((sgn / s) • (inner ℝ x' (EuclideanSpace.single k (1 : ℝ)) •
          EuclideanSpace.single (Fin.last n) (1 : ℝ)))
        (embed x' + (sgn * s) • EuclideanSpace.single (Fin.last n) (1 : ℝ)) = x' k := by
      rw [inner_smul_left, inner_smul_left, inner_add_right, horth_e, zero_add,
        inner_smul_right, EuclideanSpace.inner_single_left, PiLp.single_apply,
        EuclideanSpace.inner_single_right]
      simp only [↓reduceIte, RCLike.conj_to_real, mul_one, one_mul]
      have : (sgn / s) * (x' k * (sgn * s)) = sgn ^ 2 * x' k := by
        field_simp [hs_pos.ne']
      rw [this, hsgnsq, one_mul]
    rw [inner_smul_left, inner_sub_left]
    change (starRingEnd ℝ) r * (inner ℝ (embed (EuclideanSpace.single k (1 : ℝ)))
      (embed x' + (sgn * s) • EuclideanSpace.single (Fin.last n) (1 : ℝ)) -
      inner ℝ ((sgn / s) • (inner ℝ x' (EuclideanSpace.single k (1 : ℝ)) •
        EuclideanSpace.single (Fin.last n) (1 : ℝ)))
      (embed x' + (sgn * s) • EuclideanSpace.single (Fin.last n) (1 : ℝ))) = 0
    rw [h1, h2, sub_self, mul_zero]
  have hgram := augMat_transpose_mul_augMat_of_orth ν (hemiDeriv r sgn x') hν_orth
  rw [hν_norm, one_pow, one_mul] at hgram
  have harea : areaJac (hemiDeriv r sgn x') = |(augMat ν (hemiDeriv r sgn x')).det| := by
    unfold areaJac
    rw [← hgram, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rw [harea]
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i j =>
      (if i = j then 1 else 0) + (if j = 0 then Fin.cases 0 (fun k => -(x' k) / r) i else 0)
  have hU_lower : U.BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hlt : i < j := hij
    have hne : i ≠ j := ne_of_lt hlt
    have hj0 : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hlt)
    simp [U, hne, hj0]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U hU_lower]
    refine Finset.prod_eq_one fun i _ => ?_
    refine Fin.cases ?_ ?_ i
    · simp [U]
    · intro k
      simp [U, Fin.succ_ne_zero k]
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := augMat ν (hemiDeriv r sgn x') * U
  have hM_det_eq : M.det = (augMat ν (hemiDeriv r sgn x')).det := by
    dsimp [M]
    rw [Matrix.det_mul, hU_det, mul_one]
  have hhemi_cast : ∀ (k i : Fin n),
      hemiDeriv r sgn x' (EuclideanSpace.single k 1) i.castSucc =
        if i = k then r else 0 := by
    intro k i
    simp [hemiDeriv, embed_apply_castSucc, PiLp.single_apply, (Fin.castSucc_lt_last i).ne]
  have hhemi_last : ∀ k : Fin n,
      hemiDeriv r sgn x' (EuclideanSpace.single k 1) (Fin.last n) =
        -(r * sgn * x' k / s) := by
    intro k
    simp only [hemiDeriv, FunLike.coe_smul, FunLike.coe_sub,
      Pi.smul_apply, Pi.sub_apply, LinearIsometry.coe_toContinuousLinearMap,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, embed_apply_last, PiLp.single_apply, ↓reduceIte, mul_one, zero_sub,
      EuclideanSpace.inner_single_right, RCLike.conj_to_real]
    dsimp [s]
    ring
  have hM_col0 : ∀ i : Fin (n + 1),
      M i 0 = Fin.lastCases (sgn / s) (fun _ => 0) i := by
    intro i
    dsimp [M]
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    have h0 : augMat ν (hemiDeriv r sgn x') i 0 * U 0 0 = ν i := by
      simp [augMat, U]
    rw [h0]
    have hrest :
        ∑ k : Fin n, augMat ν (hemiDeriv r sgn x') i k.succ * U k.succ 0 =
          ∑ k : Fin n, hemiDeriv r sgn x' (EuclideanSpace.single k 1) i * (-(x' k) / r) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [augMat, U, Fin.succ_ne_zero k]
    rw [hrest]
    refine Fin.lastCases ?_ ?_ i
    · rw [Fin.lastCases_last]
      have hν_last : ν (Fin.last n) = sgn * s := by
        simp [ν, embed_apply_last]
      rw [hν_last]
      simp_rw [hhemi_last]
      have hsum_sq :
          ∑ k : Fin n, -(r * sgn * x' k / s) * (-(x' k) / r) = (sgn / s) * ‖x'‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Real.norm_eq_abs, sq_abs]
        field_simp [hr.ne', hs_pos.ne']
      rw [hsum_sq]
      field_simp [hs_pos.ne']
      rw [hs_sq]
      ring
    · intro j
      rw [Fin.lastCases_castSucc]
      have hν_j : ν j.castSucc = x' j := by
        simp [ν, embed_apply_castSucc, (Fin.castSucc_lt_last j).ne]
      rw [hν_j]
      simp_rw [hhemi_cast]
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte]
        field_simp [hr.ne']
        ring
      · intro k _ hkj
        simp [Ne.symm hkj]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hM_sub :
      M.submatrix (Fin.last n).succAbove Fin.succ = Matrix.diagonal (fun _ : Fin n => r) := by
    ext i k
    simp only [Matrix.submatrix_apply, Fin.succAbove_last, M, Matrix.mul_apply,
      Matrix.diagonal_apply]
    rw [Finset.sum_eq_single k.succ]
    · have hUkk : U k.succ k.succ = 1 := by simp [U, Fin.succ_ne_zero k]
      rw [hUkk, mul_one]
      simpa [augMat] using hhemi_cast k i
    · intro j _ hjk
      have hUjk : U j k.succ = 0 := by simp [U, hjk, Fin.succ_ne_zero k]
      rw [hUjk, mul_zero]
    · intro hk; exact (hk (Finset.mem_univ k.succ)).elim
  have hM_det : M.det = (-1 : ℝ) ^ n * (sgn / s) * r ^ n := by
    rw [Matrix.det_succ_column_zero M, Fin.sum_univ_castSucc]
    have hfront :
        ∑ i : Fin n,
          (-1 : ℝ) ^ (i.castSucc : ℕ) * M i.castSucc 0 *
            (M.submatrix i.castSucc.succAbove Fin.succ).det = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hM_col0 i.castSucc, Fin.lastCases_castSucc]
      simp
    rw [hfront, zero_add, hM_col0 (Fin.last n), Fin.lastCases_last, hM_sub,
      Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fin.val_last]
  rw [← hM_det_eq, hM_det, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_div, hsgn_abs, abs_of_pos hs_pos, abs_pow, abs_of_pos hr]
  ring

private lemma lintegral_ball_radial {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ENNReal} (hf : Measurable f) :
    ∫⁻ x' in ball (0 : Euc n) 1, f ‖x'‖ ∂volume =
      (n : ENNReal) * volume (ball (0 : Euc n) 1) *
        ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (n - 1)) * f r ∂volume := by
  have : Nontrivial (Euc n) := nontrivial_euc hn
  have hset :
      ∫⁻ x' in ball (0 : Euc n) 1, f ‖x'‖ ∂volume =
        ∫⁻ x' : ({(0 : Euc n)}ᶜ : Set (Euc n)),
          (ball (0 : Euc n) 1).indicator (fun y : Euc n => f ‖y‖) x'.1
            ∂(volume.comap Subtype.val) := by
    rw [← lintegral_indicator measurableSet_ball,
      lintegral_subtype_comap (measurableSet_singleton 0).compl,
      restrict_compl_singleton (μ := (volume : Measure (Euc n))) 0]
  rw [hset]
  let h := homeomorphUnitSphereProd (Euc n)
  have hmp : MeasurePreserving h (volume.comap Subtype.val)
      (volume.toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
    have hdim : Module.finrank ℝ (Euc n) = n := by simp [Euc]
    simpa [hdim] using Measure.measurePreserving_homeomorphUnitSphereProd
      (μ := (volume : Measure (Euc n)))
  let g : sphere (0 : Euc n) 1 × Set.Ioi (0 : ℝ) → ENNReal := fun p =>
    (Set.Iio (⟨1, Set.mem_Ioi.mpr zero_lt_one⟩ : Set.Ioi (0 : ℝ))).indicator
      (fun r => f r.1) p.2
  have hcomp :
      ∀ x' : ({(0 : Euc n)}ᶜ : Set (Euc n)),
        (ball (0 : Euc n) 1).indicator (fun y : Euc n => f ‖y‖) x'.1 = g (h x') := by
    intro x'
    have hval : ((h x').2 : ℝ) = ‖x'.1‖ := by simp [h]
    by_cases hlt : ‖x'.1‖ < 1
    · have hmem : (h x').2 ∈ Set.Iio (⟨1, Set.mem_Ioi.mpr zero_lt_one⟩ : Set.Ioi (0 : ℝ)) := by
        show ((h x').2 : ℝ) < 1
        rwa [hval]
      simp [Set.indicator_of_mem (mem_ball_zero_iff.mpr hlt), g, Set.indicator_of_mem hmem, hval]
    · have hnot : (h x').2 ∉ Set.Iio (⟨1, Set.mem_Ioi.mpr zero_lt_one⟩ : Set.Ioi (0 : ℝ)) := by
        show ¬ (((h x').2 : ℝ) < 1)
        rwa [hval]
      have hnot_b : x'.1 ∉ ball (0 : Euc n) 1 := by simpa [mem_ball_zero_iff] using hlt
      simp [Set.indicator_of_notMem hnot_b, g, Set.indicator_of_notMem hnot]
  simp_rw [hcomp]
  rw [hmp.lintegral_comp_emb h.measurableEmbedding g]
  have hmeas_g : Measurable g :=
    ((hf.comp measurable_subtype_coe).indicator measurableSet_Iio).comp measurable_snd
  rw [lintegral_prod _ hmeas_g.aemeasurable]
  simp only [g, lintegral_const, Measure.toSphere_apply_univ]
  have hdim : Module.finrank ℝ (Euc n) = n := by simp [Euc]
  rw [hdim, mul_comm]
  congr 1
  rw [lintegral_indicator measurableSet_Iio, Measure.volumeIoiPow]
  change ∫⁻ a in Set.Iio (⟨1, Set.mem_Ioi.mpr zero_lt_one⟩ : Set.Ioi (0 : ℝ)),
      (f ∘ Subtype.val) a ∂((Measure.comap Subtype.val volume).withDensity
        fun r : Set.Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ (n - 1))) = _
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _
      (measurable_subtype_coe.pow_const (n - 1)).ennreal_ofReal
      (hf.comp measurable_subtype_coe) measurableSet_Iio]
  have hsub := setLIntegral_subtype (μ := volume) (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi
    (t := Set.Iio (⟨1, Set.mem_Ioi.mpr zero_lt_one⟩ : Set.Ioi (0 : ℝ)))
    (fun r : ℝ => ENNReal.ofReal (r ^ (n - 1)) * f r)
  simpa [Set.image_subtype_val_Ioi_Iio] using hsub

private lemma volume_ball_succ_eq_radial {n : ℕ} (hn : 1 ≤ n) :
    volume (ball (0 : Euc (n + 1)) 1) =
      2 * (n : ENNReal) * volume (ball (0 : Euc n) 1) *
        ∫⁻ r in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (r ^ (n - 1) * Real.sqrt (1 - r ^ 2)) ∂volume := by
  let e := splitEquiv n
  have hmp : MeasurePreserving e volume volume := measurePreserving_splitEquiv n
  have hvol :
      volume (ball (0 : Euc (n + 1)) 1) =
        ∫⁻ x' in ball (0 : Euc n) 1,
          ENNReal.ofReal (2 * Real.sqrt (1 - ‖x'‖ ^ 2)) ∂volume := by
    rw [← setLIntegral_one, ← lintegral_indicator measurableSet_ball]
    let g : Euc n × ℝ → ENNReal := fun p => if ‖p.1‖ ^ 2 + p.2 ^ 2 < 1 then 1 else 0
    have hcomp : ∀ x : Euc (n + 1),
        (ball (0 : Euc (n + 1)) 1).indicator (fun _ => (1 : ENNReal)) x = g (e x) := by
      intro x
      have hnsq : ‖x‖ < 1 ↔ ‖(e x).1‖ ^ 2 + (e x).2 ^ 2 < 1 := by
        rw [← splitEquiv_norm_sq x]
        constructor <;> (intro h; nlinarith [norm_nonneg x])
      by_cases hlt : ‖x‖ < 1
      · simp [Set.indicator_of_mem (mem_ball_zero_iff.mpr hlt), g, hnsq.mp hlt]
      · have hnot_b : x ∉ ball (0 : Euc (n + 1)) 1 := by simpa [mem_ball_zero_iff] using hlt
        simp [Set.indicator_of_notMem hnot_b, g, mt hnsq.mpr hlt]
    simp_rw [hcomp]
    rw [hmp.lintegral_comp_emb e.measurableEmbedding g]
    have hmeas_g : Measurable g :=
      Measurable.ite (isOpen_lt (by fun_prop) continuous_const).measurableSet
        measurable_const measurable_const
    rw [Measure.volume_eq_prod, lintegral_prod _ hmeas_g.aemeasurable]
    have hslice : ∀ x' : Euc n,
        ∫⁻ t : ℝ, g (x', t) ∂volume =
          (ball (0 : Euc n) 1).indicator
            (fun y : Euc n => ENNReal.ofReal (2 * Real.sqrt (1 - ‖y‖ ^ 2))) x' := by
      intro x'
      by_cases hx' : ‖x'‖ < 1
      · have hpos : 0 < 1 - ‖x'‖ ^ 2 := by nlinarith [norm_nonneg x']
        have hind :
            (fun t : ℝ => g (x', t)) =
              (Set.Ioo (-Real.sqrt (1 - ‖x'‖ ^ 2)) (Real.sqrt (1 - ‖x'‖ ^ 2))).indicator
                (fun _ => (1 : ENNReal)) := by
          ext t
          have hmem : t ∈ Set.Ioo (-Real.sqrt (1 - ‖x'‖ ^ 2)) (Real.sqrt (1 - ‖x'‖ ^ 2)) ↔
              ‖x'‖ ^ 2 + t ^ 2 < 1 := by
            rw [Set.mem_Ioo]
            constructor
            · rintro ⟨h1, h2⟩
              have htsq : t ^ 2 < (Real.sqrt (1 - ‖x'‖ ^ 2)) ^ 2 := by
                have habs : |t| < Real.sqrt (1 - ‖x'‖ ^ 2) := abs_lt.mpr ⟨h1, h2⟩
                simpa [sq_abs] using pow_lt_pow_left₀ habs (abs_nonneg t) two_ne_zero
              rw [Real.sq_sqrt hpos.le] at htsq
              linarith
            · intro hlt
              have htsq : t ^ 2 < 1 - ‖x'‖ ^ 2 := by linarith
              have habs : |t| < Real.sqrt (1 - ‖x'‖ ^ 2) := by
                calc
                  |t| = Real.sqrt (t ^ 2) := (Real.sqrt_sq_eq_abs t).symm
                  _ < Real.sqrt (1 - ‖x'‖ ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg t) htsq
              exact abs_lt.mp habs
          by_cases ht : ‖x'‖ ^ 2 + t ^ 2 < 1
          · simp [g, ht, Set.indicator_of_mem (hmem.mpr ht)]
          · simp [g, ht, Set.indicator_of_notMem (mt hmem.mp ht)]
        rw [hind, lintegral_indicator measurableSet_Ioo, setLIntegral_one, Real.volume_Ioo,
          Set.indicator_of_mem (mem_ball_zero_iff.mpr hx')]
        congr 1
        ring
      · have hnot : ∀ t : ℝ, ¬ (‖x'‖ ^ 2 + t ^ 2 < 1) := by
          intro t
          nlinarith [norm_nonneg x', sq_nonneg t]
        have hnot_b : x' ∉ ball (0 : Euc n) 1 := by simpa [mem_ball_zero_iff] using hx'
        simp [g, hnot, Set.indicator_of_notMem hnot_b]
    simp_rw [hslice]
    rw [lintegral_indicator measurableSet_ball]
  rw [hvol]
  have hrad := lintegral_ball_radial hn
    (f := fun r : ℝ => ENNReal.ofReal (2 * Real.sqrt (1 - r ^ 2))) (by fun_prop)
  rw [hrad]
  have hfactor :
      ∫⁻ r in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal (2 * Real.sqrt (1 - r ^ 2)) ∂volume =
      2 * ∫⁻ r in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (r ^ (n - 1) * Real.sqrt (1 - r ^ 2)) ∂volume := by
    rw [← lintegral_const_mul 2 (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg hr.1.le _),
      show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [hfactor]
  ring

private lemma lintegral_radial_inv_sqrt_eq_succ_mul_sqrt {n : ℕ} (hn : 1 ≤ n) :
    ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (n - 1) / Real.sqrt (1 - r ^ 2)) ∂volume =
      ((n : ENNReal) + 1) *
        ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ (n - 1) * Real.sqrt (1 - r ^ 2)) ∂volume := by
  let b : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
  have hb_pos : ∀ k, 0 < b k := by
    intro k
    dsimp [b]
    have h1 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h1
    linarith
  have hb_lt : ∀ k, b k < 1 := by
    intro k
    dsimp [b]
    have : 0 < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  have hb_mono : Monotone b := by
    intro i j hij
    dsimp [b]
    have h1 : (i : ℝ) + 2 ≤ (j : ℝ) + 2 := by gcongr
    have h2 : 1 / ((j : ℝ) + 2) ≤ 1 / ((i : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) h1
    linarith
  have hb_tendsto : Filter.Tendsto b Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
      refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp
        (Filter.tendsto_add_atTop_nat 1)).congr fun k => ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring_nf
    simpa [b] using tendsto_const_nhds.sub hinv
  have hUnion : (⋃ k : ℕ, Set.Ioo (0 : ℝ) (b k)) = Set.Ioo (0 : ℝ) 1 := by
    ext r
    simp only [Set.mem_iUnion, Set.mem_Ioo]
    constructor
    · rintro ⟨k, hr0, hrb⟩
      exact ⟨hr0, hrb.trans (hb_lt k)⟩
    · rintro ⟨hr0, hr1⟩
      have hev : ∀ᶠ k in Filter.atTop, r < b k :=
        hb_tendsto.eventually (Ioi_mem_nhds hr1)
      obtain ⟨k, hk⟩ := hev.exists
      exact ⟨k, hr0, hk⟩
  have hstep : ∀ k : ℕ,
      (∫⁻ r in Set.Ioo (0 : ℝ) (b k),
        ENNReal.ofReal (r ^ (n - 1) / Real.sqrt (1 - r ^ 2)) ∂volume) +
      ENNReal.ofReal ((b k) ^ n * Real.sqrt (1 - (b k) ^ 2)) =
      ((n : ENNReal) + 1) *
        ∫⁻ r in Set.Ioo (0 : ℝ) (b k),
          ENNReal.ofReal (r ^ (n - 1) * Real.sqrt (1 - r ^ 2)) ∂volume := by
    intro k
    let bk := b k
    have hbk0 : 0 ≤ bk := (hb_pos k).le
    have hbk1 : bk < 1 := hb_lt k
    have hpos_on : ∀ r ∈ Set.Icc (0 : ℝ) bk, 0 < 1 - r ^ 2 := fun r hr => by
      nlinarith [hr.1, hr.2, hbk1]
    let F : ℝ → ℝ := fun r => r ^ n * Real.sqrt (1 - r ^ 2)
    let f1 : ℝ → ℝ := fun r => r ^ (n - 1) * Real.sqrt (1 - r ^ 2)
    let f2 : ℝ → ℝ := fun r => r ^ (n - 1) / Real.sqrt (1 - r ^ 2)
    have hF_cont : ContinuousOn F (Set.Icc 0 bk) := by
      have : Continuous F := by fun_prop
      exact this.continuousOn
    have hf1_int : IntervalIntegrable f1 volume 0 bk :=
      (by fun_prop : Continuous f1).intervalIntegrable 0 bk
    have hf2_cont : ContinuousOn f2 (Set.Icc 0 bk) := by
      refine ContinuousOn.div (continuous_pow (n - 1)).continuousOn ?_ ?_
      · exact (by fun_prop : Continuous fun r : ℝ => Real.sqrt (1 - r ^ 2)).continuousOn
      · intro r hr
        exact (Real.sqrt_pos.mpr (hpos_on r hr)).ne'
    have hf2_int : IntervalIntegrable f2 volume 0 bk := by
      rw [← Set.uIcc_of_le hbk0] at hf2_cont
      exact hf2_cont.intervalIntegrable
    have hF_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) bk,
        HasDerivAt F (((n : ℝ) + 1) * f1 r - f2 r) r := by
      intro r hr
      have hpos : 0 < 1 - r ^ 2 := hpos_on r ⟨hr.1.le, hr.2.le⟩
      have hsq_pos : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr hpos
      have h1 : HasDerivAt (fun x : ℝ => x ^ n) ((n : ℝ) * r ^ (n - 1)) r := hasDerivAt_pow n r
      have h2 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * r)) r := by
        simpa using (hasDerivAt_const r (1 : ℝ)).fun_sub (by simpa using hasDerivAt_pow 2 r)
      have h3 : HasDerivAt (fun x : ℝ => Real.sqrt (1 - x ^ 2))
          ((1 / (2 * Real.sqrt (1 - r ^ 2))) * -(2 * r)) r := by
        have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (1 - r ^ 2))) (1 - r ^ 2) := by
          simpa [div_eq_mul_inv] using Real.hasDerivAt_sqrt hpos.ne'
        exact HasDerivAt.comp r hsqrt h2
      have hmul := h1.mul h3
      have hval :
          (n : ℝ) * r ^ (n - 1) * Real.sqrt (1 - r ^ 2) +
            r ^ n * (1 / (2 * Real.sqrt (1 - r ^ 2)) * -(2 * r)) =
          ((n : ℝ) + 1) * f1 r - f2 r := by
        dsimp [f1, f2]
        have hrn : r ^ n = r ^ (n - 1) * r := by
          conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
        have hsq : Real.sqrt (1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt hpos.le
        field_simp [hsq_pos.ne']
        rw [hrn, hsq]
        ring
      rwa [hval] at hmul
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hbk0 hF_cont hF_deriv
      ((hf1_int.const_mul ((n : ℝ) + 1)).sub hf2_int)
    rw [intervalIntegral.integral_sub (hf1_int.const_mul _) hf2_int,
      intervalIntegral.integral_const_mul] at hftc
    have hF0 : F 0 = 0 := by
      dsimp [F]
      rw [zero_pow (by omega : n ≠ 0), zero_mul]
    rw [hF0, sub_zero] at hftc
    have hreal : (∫ r in (0 : ℝ)..bk, f2 r) + F bk = ((n : ℝ) + 1) * ∫ r in (0 : ℝ)..bk, f1 r := by
      linarith
    have hI2 :
        ∫⁻ r in Set.Ioo (0 : ℝ) bk, ENNReal.ofReal (f2 r) ∂volume =
          ENNReal.ofReal (∫ r in (0 : ℝ)..bk, f2 r) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal hf2_int.1,
        ← intervalIntegral.integral_of_le hbk0]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact div_nonneg (pow_nonneg hr.1.le _) (Real.sqrt_nonneg _)
    have hI1 :
        ∫⁻ r in Set.Ioo (0 : ℝ) bk, ENNReal.ofReal (f1 r) ∂volume =
          ENNReal.ofReal (∫ r in (0 : ℝ)..bk, f1 r) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal hf1_int.1,
        ← intervalIntegral.integral_of_le hbk0]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact mul_nonneg (pow_nonneg hr.1.le _) (Real.sqrt_nonneg _)
    have hI2_nonneg : 0 ≤ ∫ r in (0 : ℝ)..bk, f2 r := by
      refine intervalIntegral.integral_nonneg hbk0 fun r hr => ?_
      exact div_nonneg (pow_nonneg hr.1 _) (Real.sqrt_nonneg _)
    have hFbk_nonneg : 0 ≤ F bk := mul_nonneg (pow_nonneg hbk0 n) (Real.sqrt_nonneg _)
    change (∫⁻ r in Set.Ioo (0 : ℝ) bk, ENNReal.ofReal (f2 r) ∂volume) + ENNReal.ofReal (F bk) =
      ((n : ENNReal) + 1) * ∫⁻ r in Set.Ioo (0 : ℝ) bk, ENNReal.ofReal (f1 r) ∂volume
    rw [hI2, hI1, ← ENNReal.ofReal_add hI2_nonneg hFbk_nonneg, hreal,
      ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one]
  have hmono_Ioo : Monotone (fun k : ℕ => Set.Ioo (0 : ℝ) (b k)) :=
    fun i j hij => Set.Ioo_subset_Ioo_right (hb_mono hij)
  have hlim_int : ∀ (φ : ℝ → ENNReal), Measurable φ →
      Filter.Tendsto (fun k : ℕ => ∫⁻ r in Set.Ioo (0 : ℝ) (b k), φ r ∂volume)
        Filter.atTop (nhds (∫⁻ r in Set.Ioo (0 : ℝ) 1, φ r ∂volume)) := by
    intro φ hφ
    have hseq :
        (fun k : ℕ => ∫⁻ r in Set.Ioo (0 : ℝ) (b k), φ r ∂volume) =
          fun k : ℕ => ∫⁻ r, (Set.Ioo (0 : ℝ) (b k)).indicator φ r ∂volume :=
      funext fun k => (lintegral_indicator measurableSet_Ioo φ).symm
    rw [hseq, ← lintegral_indicator measurableSet_Ioo φ]
    have hmono_fn : Monotone (fun k : ℕ => (Set.Ioo (0 : ℝ) (b k)).indicator φ) := by
      intro i j hij r
      dsimp only
      by_cases hr : r ∈ Set.Ioo (0 : ℝ) (b i)
      · rw [Set.indicator_of_mem hr, Set.indicator_of_mem (hmono_Ioo hij hr)]
      · rw [Set.indicator_of_notMem hr]
        exact bot_le
    have hsup_pt : ∀ r : ℝ,
        (⨆ k : ℕ, (Set.Ioo (0 : ℝ) (b k)).indicator φ r) = (Set.Ioo (0 : ℝ) 1).indicator φ r := by
      intro r
      by_cases hr : r ∈ Set.Ioo (0 : ℝ) 1
      · rw [Set.indicator_of_mem hr]
        rw [← hUnion] at hr
        rcases Set.mem_iUnion.mp hr with ⟨k0, hk0⟩
        refine le_antisymm ?_ ?_
        · refine iSup_le fun k => ?_
          by_cases hk : r ∈ Set.Ioo (0 : ℝ) (b k)
          · rw [Set.indicator_of_mem hk]
          · rw [Set.indicator_of_notMem hk]; exact bot_le
        · calc
            φ r = (Set.Ioo (0 : ℝ) (b k0)).indicator φ r := (Set.indicator_of_mem hk0 φ).symm
            _ ≤ ⨆ k, (Set.Ioo (0 : ℝ) (b k)).indicator φ r :=
              le_iSup (fun k => (Set.Ioo (0 : ℝ) (b k)).indicator φ r) k0
      · rw [Set.indicator_of_notMem hr]
        refine le_antisymm ?_ bot_le
        refine iSup_le fun k => ?_
        have hnotk : r ∉ Set.Ioo (0 : ℝ) (b k) := fun hk =>
          hr (hUnion ▸ Set.mem_iUnion.mpr ⟨k, hk⟩)
        rw [Set.indicator_of_notMem hnotk]
    have htend :
        Filter.Tendsto (fun k : ℕ => ∫⁻ r, (Set.Ioo (0 : ℝ) (b k)).indicator φ r ∂volume)
          Filter.atTop (nhds (⨆ k : ℕ, ∫⁻ r, (Set.Ioo (0 : ℝ) (b k)).indicator φ r ∂volume)) :=
      tendsto_atTop_iSup fun i j hij => lintegral_mono (hmono_fn hij)
    rw [← lintegral_iSup (fun k => hφ.indicator measurableSet_Ioo) hmono_fn] at htend
    simpa only [hsup_pt] using htend
  have hF_lim :
      Filter.Tendsto (fun k : ℕ => ENNReal.ofReal ((b k) ^ n * Real.sqrt (1 - (b k) ^ 2)))
        Filter.atTop (nhds 0) := by
    have hreal : Filter.Tendsto (fun k : ℕ => (b k) ^ n * Real.sqrt (1 - (b k) ^ 2))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun k : ℕ => (b k) ^ n) Filter.atTop (nhds (1 ^ n)) :=
        hb_tendsto.pow n
      have h2 : Filter.Tendsto (fun k : ℕ => Real.sqrt (1 - (b k) ^ 2)) Filter.atTop
          (nhds (Real.sqrt (1 - 1 ^ 2))) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp (tendsto_const_nhds.sub (hb_tendsto.pow 2))
      simpa using h1.mul h2
    simpa using ENNReal.tendsto_ofReal hreal
  have hLHS :
      Filter.Tendsto
        (fun k : ℕ =>
          (∫⁻ r in Set.Ioo (0 : ℝ) (b k),
            ENNReal.ofReal (r ^ (n - 1) / Real.sqrt (1 - r ^ 2)) ∂volume) +
          ENNReal.ofReal ((b k) ^ n * Real.sqrt (1 - (b k) ^ 2)))
        Filter.atTop
        (nhds ((∫⁻ r in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (r ^ (n - 1) / Real.sqrt (1 - r ^ 2)) ∂volume) + 0)) :=
    (hlim_int _ (by fun_prop)).add hF_lim
  have hRHS :
      Filter.Tendsto
        (fun k : ℕ =>
          ((n : ENNReal) + 1) *
            ∫⁻ r in Set.Ioo (0 : ℝ) (b k),
              ENNReal.ofReal (r ^ (n - 1) * Real.sqrt (1 - r ^ 2)) ∂volume)
        Filter.atTop
        (nhds (((n : ENNReal) + 1) *
          ∫⁻ r in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal (r ^ (n - 1) * Real.sqrt (1 - r ^ 2)) ∂volume)) :=
    ENNReal.Tendsto.const_mul (hlim_int _ (by fun_prop)) (Or.inr (by simp))
  have hcongr :
      Filter.Tendsto
        (fun k : ℕ =>
          ((n : ENNReal) + 1) *
            ∫⁻ r in Set.Ioo (0 : ℝ) (b k),
              ENNReal.ofReal (r ^ (n - 1) * Real.sqrt (1 - r ^ 2)) ∂volume)
        Filter.atTop
        (nhds (∫⁻ r in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (r ^ (n - 1) / Real.sqrt (1 - r ^ 2)) ∂volume)) := by
    simpa [hstep, add_zero] using hLHS
  exact tendsto_nhds_unique hcongr hRHS

private lemma lintegral_inv_sqrt_one_sub_norm_sq {n : ℕ} (hn : 1 ≤ n) :
    2 * ∫⁻ x' in ball (0 : Euc n) 1,
          ENNReal.ofReal (1 / Real.sqrt (1 - ‖x'‖ ^ 2)) ∂volume =
      volume.toSphere (Set.univ : Set (sphere (0 : Euc (n + 1)) 1)) := by
  have hrad := lintegral_ball_radial hn
    (f := fun r : ℝ => ENNReal.ofReal (1 / Real.sqrt (1 - r ^ 2))) (by fun_prop)
  rw [hrad]
  have hcomb :
      ∫⁻ r in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal (1 / Real.sqrt (1 - r ^ 2)) ∂volume =
      ∫⁻ r in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (r ^ (n - 1) / Real.sqrt (1 - r ^ 2)) ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg hr.1.le _), mul_one_div]
  rw [hcomb, lintegral_radial_inv_sqrt_eq_succ_mul_sqrt hn]
  have hvol := volume_ball_succ_eq_radial hn
  rw [Measure.toSphere_apply_univ]
  have hdim : Module.finrank ℝ (Euc (n + 1)) = n + 1 := by simp [Euc]
  rw [hdim, Nat.cast_add, Nat.cast_one, hvol]
  ring

private lemma patchArea_hemiPatch_add {n : ℕ} (hn : 1 ≤ n) (c : Euc (n + 1))
    {r : ℝ} (hr : 0 < r) :
    patchArea (hemiPatch c r hr 1) + patchArea (hemiPatch c r hr (-1)) =
      ENNReal.ofReal (r ^ n) * volume.toSphere (Set.univ : Set (sphere (0 : Euc (n + 1)) 1)) := by
  have hsingle : ∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
      patchArea (hemiPatch c r hr sgn) =
        ENNReal.ofReal (r ^ n) *
          ∫⁻ x' in ball (0 : Euc n) 1,
            ENNReal.ofReal (1 / Real.sqrt (1 - ‖x'‖ ^ 2)) ∂volume := by
    intro sgn hsgn
    unfold patchArea
    dsimp [hemiPatch]
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_ball fun x' hx' => ?_
    rw [(hemiMap_hasFDerivAt c r sgn hx').fderiv, areaJac_hemiDeriv hr hsgn hx',
      ← ENNReal.ofReal_mul (pow_nonneg hr.le n), mul_one_div]
  rw [hsingle 1 (Or.inl rfl), hsingle (-1) (Or.inr rfl), ← two_mul,
    ← mul_left_comm, lintegral_inv_sqrt_one_sub_norm_sq hn]

/-- Part 4: Closed unit ball exact equality `cauchyInt = unitSphereArea = coverArea`. -/
private lemma part4_closedBall {n : ℕ} (hn : 1 ≤ n) :
    cauchyInt (closedBall (0 : Euc (n + 1)) 1) = unitSphereArea n ∧
      ∃ P : ℕ → C1Patch n,
        IsBoundaryCover (frontier (closedBall (0 : Euc (n + 1)) 1)) P ∧
        (∑' k, patchArea (P k)) ≠ ⊤ ∧
        coverArea P = unitSphereArea n := by
  have : Nontrivial (Euc n) := nontrivial_euc hn
  have hproj_eq : ∀ u : sphere (0 : Euc (n + 1)) 1,
      projMap u '' closedBall (0 : Euc (n + 1)) 1 = closedBall (0 : Euc n) 1 := by
    intro u
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_closedBall_zero_iff] at hx ⊢
      exact (norm_projMap_le u x).trans hx
    · intro hy
      obtain ⟨z, hz_proj, _, hz_norm⟩ := projMap_exists_orthogonal_lift u y
      refine ⟨z, ?_, hz_proj⟩
      rw [mem_closedBall_zero_iff, hz_norm]
      exact mem_closedBall_zero_iff.mp hy
  have hpm : ∀ u : sphere (0 : Euc (n + 1)) 1,
      projMeasure u (closedBall (0 : Euc (n + 1)) 1) = volume (ball (0 : Euc n) 1) := by
    intro u
    unfold projMeasure
    rw [hproj_eq u, Measure.addHaar_closedBall_eq_addHaar_ball]
  have hcauchy : cauchyInt (closedBall (0 : Euc (n + 1)) 1) = unitSphereArea n := by
    have hvol_ne : (volume (ball (0 : Euc n) 1)).toReal ≠ 0 := unitBallVol_pos.ne'
    unfold cauchyInt unitSphereArea unitBallVol
    simp_rw [hpm]
    rw [lintegral_const, ENNReal.toReal_mul, mul_div_cancel_left₀ _ hvol_ne]
  refine ⟨hcauchy, ?_⟩
  let P : ℕ → C1Patch n
    | 0 => hemiPatch 0 1 zero_lt_one 1
    | 1 => hemiPatch 0 1 zero_lt_one (-1)
    | _ + 2 => emptyPatch n
  have hdisj : Pairwise (fun i j => Disjoint ((P i).map '' (P i).dom) ((P j).map '' (P j).dom)) := by
    intro i j hij
    match i, j with
    | 0, 1 => exact disjoint_hemiPatch_upper_lower 0 zero_lt_one
    | 1, 0 => exact (disjoint_hemiPatch_upper_lower 0 zero_lt_one).symm
    | _, _ + 2 => simp [P, emptyPatch]
    | _ + 2, _ => simp [P, emptyPatch]
    | 0, 0 => exact (hij rfl).elim
    | 1, 1 => exact (hij rfl).elim
  have hcov : IsBoundaryCover (frontier (closedBall (0 : Euc (n + 1)) 1)) P := by
    refine ⟨hdisj, (fun x' : Euc n => (0 : Euc (n + 1)) + embed x') '' sphere (0 : Euc n) 1,
      fun u => projMap_image_sphere_null hn u 0 1, ?_⟩
    have hfr : frontier (closedBall (0 : Euc (n + 1)) 1) ⊆ sphere (0 : Euc (n + 1)) 1 := by
      intro x hx
      have h1 : x ∈ closedBall (0 : Euc (n + 1)) 1 := by
        simpa [isClosed_closedBall.closure_eq] using hx.1
      have h2 : x ∉ ball (0 : Euc (n + 1)) 1 := fun hb =>
        hx.2 (interior_maximal ball_subset_closedBall isOpen_ball hb)
      rw [← closedBall_sdiff_ball]
      exact ⟨h1, h2⟩
    refine hfr.trans ((sphere_subset_hemi_union_equator 0 zero_lt_one).trans ?_)
    intro p hp
    rcases hp with (h0 | h1) | hZ
    · exact Or.inl (Set.mem_iUnion.mpr ⟨0, h0⟩)
    · exact Or.inl (Set.mem_iUnion.mpr ⟨1, h1⟩)
    · exact Or.inr hZ
  have hsum : (∑' k, patchArea (P k)) =
      volume.toSphere (Set.univ : Set (sphere (0 : Euc (n + 1)) 1)) := by
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
    · rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
      simpa [P] using patchArea_hemiPatch_add hn 0 zero_lt_one
    · intro k hk
      match k with
      | 0 => simp at hk
      | 1 => simp at hk
      | m + 2 => exact patchArea_emptyPatch n
  refine ⟨P, hcov, by rw [hsum]; exact measure_ne_top _ _, ?_⟩
  unfold coverArea unitSphereArea
  rw [hsum]

/-! ### Section 5: Non-Convex Spherical Shell (Part 5) -/

private lemma part5_sphericalShell {n : ℕ} (hn : 1 ≤ n) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    ¬ Convex ℝ (sphericalShell n r) ∧
      (∀ u : sphere (0 : Euc (n + 1)) 1,
        projMeasure u (sphericalShell n r) = projMeasure u (interior (sphericalShell n r))) ∧
      cauchyInt (sphericalShell n r) = unitSphereArea n ∧
      ∃ P : ℕ → C1Patch n,
        IsBoundaryCover (frontier (sphericalShell n r)) P ∧
        (∑' k, patchArea (P k)) ≠ ⊤ ∧
        coverArea P = (1 + r ^ n) * unitSphereArea n := by
  have : Nontrivial (Euc n) := nontrivial_euc hn
  have hnot_conv : ¬ Convex ℝ (sphericalShell n r) := by
    intro hconv
    let e0 : Euc (n + 1) := EuclideanSpace.single 0 1
    have he0 : ‖e0‖ = 1 := by simp [e0]
    have hmem1 : e0 ∈ sphericalShell n r := ⟨hr1.le.trans_eq he0.symm, he0.le⟩
    have hmem2 : -e0 ∈ sphericalShell n r := by
      simp [sphericalShell, norm_neg, he0, hr1.le]
    have hmid := hconv hmem1 hmem2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have hzero : (1 / 2 : ℝ) • e0 + (1 / 2 : ℝ) • (-e0) = 0 := by
      rw [smul_neg, add_neg_cancel]
    rw [hzero] at hmid
    have hge : r ≤ 0 := by simpa [sphericalShell] using hmid.1
    linarith
  let A : Set (Euc (n + 1)) := { x : Euc (n + 1) | r < ‖x‖ ∧ ‖x‖ < 1 }
  have hA_open : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hA_sub : A ⊆ sphericalShell n r := fun x hx => ⟨hx.1.le, hx.2.le⟩
  have hA_int : A ⊆ interior (sphericalShell n r) := interior_maximal hA_sub hA_open
  have hproj_ball_sub : ∀ u : sphere (0 : Euc (n + 1)) 1,
      ball (0 : Euc n) 1 ⊆ projMap u '' interior (sphericalShell n r) := by
    intro u y hy
    have hyn : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
    obtain ⟨z, hz_proj, hz_orth, hz_norm⟩ := projMap_exists_orthogonal_lift u y
    let m : ℝ := max (r ^ 2 - ‖y‖ ^ 2) 0
    have hm_nonneg : 0 ≤ m := le_max_right _ _
    have hm_lt : m < 1 - ‖y‖ ^ 2 := by
      refine max_lt ?_ (by nlinarith [norm_nonneg y])
      nlinarith
    let t2 : ℝ := (m + (1 - ‖y‖ ^ 2)) / 2
    have ht2_pos : 0 < t2 := by dsimp [t2]; linarith
    let t : ℝ := Real.sqrt t2
    let x : Euc (n + 1) := z + t • (u : Euc (n + 1))
    have hx_proj : projMap u x = y := by
      simp [x, map_add, map_smul, hz_proj, projMap_self]
    have hx_norm_sq : ‖x‖ ^ 2 = ‖y‖ ^ 2 + t2 := by
      have horth : inner ℝ z (t • (u : Euc (n + 1))) = 0 := by
        rw [inner_smul_right, real_inner_comm, hz_orth, mul_zero]
      dsimp [x]
      rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_real horth, ← sq, ← sq, hz_norm,
        norm_smul, Real.norm_eq_abs, norm_unit u, mul_one, sq_abs, Real.sq_sqrt ht2_pos.le]
    have hx_A : x ∈ A := by
      refine ⟨?_, ?_⟩
      · have hgt : r ^ 2 < ‖x‖ ^ 2 := by
          rw [hx_norm_sq]
          have hm1 : r ^ 2 - ‖y‖ ^ 2 ≤ m := le_max_left _ _
          dsimp [t2]
          linarith
        nlinarith [norm_nonneg x]
      · have hlt : ‖x‖ ^ 2 < 1 := by
          rw [hx_norm_sq]
          dsimp [t2]
          linarith
        nlinarith [norm_nonneg x]
    exact ⟨x, hA_int hx_A, hx_proj⟩
  have hproj_sub_cb : ∀ u : sphere (0 : Euc (n + 1)) 1,
      projMap u '' sphericalShell n r ⊆ closedBall (0 : Euc n) 1 := by
    intro u
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedBall_zero_iff]
    exact (norm_projMap_le u x).trans hx.2
  have hpm_both : ∀ u : sphere (0 : Euc (n + 1)) 1,
      projMeasure u (interior (sphericalShell n r)) = volume (ball (0 : Euc n) 1) ∧
      projMeasure u (sphericalShell n r) = volume (ball (0 : Euc n) 1) := by
    intro u
    have h1 : volume (ball (0 : Euc n) 1) ≤ projMeasure u (interior (sphericalShell n r)) :=
      measure_mono (hproj_ball_sub u)
    have h2 : projMeasure u (interior (sphericalShell n r)) ≤ projMeasure u (sphericalShell n r) :=
      measure_mono (Set.image_mono interior_subset)
    have h3 : projMeasure u (sphericalShell n r) ≤ volume (ball (0 : Euc n) 1) := by
      rw [← Measure.addHaar_closedBall_eq_addHaar_ball]
      exact measure_mono (hproj_sub_cb u)
    exact ⟨le_antisymm (h2.trans h3) h1, le_antisymm h3 (h1.trans h2)⟩
  have hreg : ∀ u : sphere (0 : Euc (n + 1)) 1,
      projMeasure u (sphericalShell n r) = projMeasure u (interior (sphericalShell n r)) :=
    fun u => (hpm_both u).2.trans (hpm_both u).1.symm
  have hcauchy : cauchyInt (sphericalShell n r) = unitSphereArea n := by
    have hvol_ne : (volume (ball (0 : Euc n) 1)).toReal ≠ 0 := unitBallVol_pos.ne'
    unfold cauchyInt unitSphereArea unitBallVol
    simp_rw [fun u => (hpm_both u).2]
    rw [lintegral_const, ENNReal.toReal_mul, mul_div_cancel_left₀ _ hvol_ne]
  let P : ℕ → C1Patch n
    | 0 => hemiPatch 0 1 zero_lt_one 1
    | 1 => hemiPatch 0 1 zero_lt_one (-1)
    | 2 => hemiPatch 0 r hr0 1
    | 3 => hemiPatch 0 r hr0 (-1)
    | _ + 4 => emptyPatch n
  have hdisj_rad : ∀ (s1 s2 : ℝ), s1 = 1 ∨ s1 = -1 → s2 = 1 ∨ s2 = -1 →
      Disjoint ((hemiPatch (n := n) 0 1 zero_lt_one s1).map '' (hemiPatch 0 1 zero_lt_one s1).dom)
        ((hemiPatch (n := n) 0 r hr0 s2).map '' (hemiPatch 0 r hr0 s2).dom) := by
    intro s1 s2 hs1 hs2
    rw [Set.disjoint_left]
    rintro p ⟨x', hx', rfl⟩ ⟨y', hy', hy_eq⟩
    have h1 : ‖hemiMap (0 : Euc (n + 1)) 1 s1 x'‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (hemiMap_mem_sphere 0 zero_lt_one hs1 hx')
    have h2 : ‖hemiMap (0 : Euc (n + 1)) r s2 y'‖ = r :=
      mem_sphere_zero_iff_norm.mp (hemiMap_mem_sphere 0 hr0 hs2 hy')
    dsimp [hemiPatch] at hy_eq
    rw [hy_eq] at h2
    linarith
  have hdisj : Pairwise (fun i j => Disjoint ((P i).map '' (P i).dom) ((P j).map '' (P j).dom)) := by
    intro i j hij
    match i, j with
    | 0, 1 => exact disjoint_hemiPatch_upper_lower 0 zero_lt_one
    | 1, 0 => exact (disjoint_hemiPatch_upper_lower 0 zero_lt_one).symm
    | 2, 3 => exact disjoint_hemiPatch_upper_lower 0 hr0
    | 3, 2 => exact (disjoint_hemiPatch_upper_lower 0 hr0).symm
    | 0, 2 => exact hdisj_rad 1 1 (Or.inl rfl) (Or.inl rfl)
    | 2, 0 => exact (hdisj_rad 1 1 (Or.inl rfl) (Or.inl rfl)).symm
    | 0, 3 => exact hdisj_rad 1 (-1) (Or.inl rfl) (Or.inr rfl)
    | 3, 0 => exact (hdisj_rad 1 (-1) (Or.inl rfl) (Or.inr rfl)).symm
    | 1, 2 => exact hdisj_rad (-1) 1 (Or.inr rfl) (Or.inl rfl)
    | 2, 1 => exact (hdisj_rad (-1) 1 (Or.inr rfl) (Or.inl rfl)).symm
    | 1, 3 => exact hdisj_rad (-1) (-1) (Or.inr rfl) (Or.inr rfl)
    | 3, 1 => exact (hdisj_rad (-1) (-1) (Or.inr rfl) (Or.inr rfl)).symm
    | _, _ + 4 => simp [P, emptyPatch]
    | _ + 4, _ => simp [P, emptyPatch]
    | 0, 0 => exact (hij rfl).elim
    | 1, 1 => exact (hij rfl).elim
    | 2, 2 => exact (hij rfl).elim
    | 3, 3 => exact (hij rfl).elim
  have hcov : IsBoundaryCover (frontier (sphericalShell n r)) P := by
    let Z1 : Set (Euc (n + 1)) := (fun x' : Euc n => (0 : Euc (n + 1)) + embed x') '' sphere (0 : Euc n) 1
    let Z2 : Set (Euc (n + 1)) := (fun x' : Euc n => (0 : Euc (n + 1)) + embed x') '' sphere (0 : Euc n) r
    refine ⟨hdisj, Z1 ∪ Z2, fun u => by
      rw [Set.image_union]
      exact measure_union_null (projMap_image_sphere_null hn u 0 1)
        (projMap_image_sphere_null hn u 0 r), ?_⟩
    have hclosed : IsClosed (sphericalShell n r) :=
      (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    have hfr : frontier (sphericalShell n r) ⊆ sphere (0 : Euc (n + 1)) 1 ∪ sphere (0 : Euc (n + 1)) r := by
      intro x hx
      have hx_mem : x ∈ sphericalShell n r := by simpa [hclosed.closure_eq] using hx.1
      have hx_notA : x ∉ A := fun hA => hx.2 (hA_int hA)
      by_cases h1 : ‖x‖ = 1
      · exact Or.inl (mem_sphere_zero_iff_norm.mpr h1)
      · refine Or.inr (mem_sphere_zero_iff_norm.mpr ?_)
        have hlt1 : ‖x‖ < 1 := lt_of_le_of_ne hx_mem.2 h1
        have hle_r : ‖x‖ ≤ r := by
          by_contra hgt
          exact hx_notA ⟨lt_of_not_ge hgt, hlt1⟩
        exact le_antisymm hle_r hx_mem.1
    intro p hp
    rcases hfr hp with hp1 | hpr
    · rcases sphere_subset_hemi_union_equator 0 zero_lt_one hp1 with (h0 | h1) | hZ
      · exact Or.inl (Set.mem_iUnion.mpr ⟨0, h0⟩)
      · exact Or.inl (Set.mem_iUnion.mpr ⟨1, h1⟩)
      · exact Or.inr (Or.inl hZ)
    · rcases sphere_subset_hemi_union_equator 0 hr0 hpr with (h2 | h3) | hZ
      · exact Or.inl (Set.mem_iUnion.mpr ⟨2, h2⟩)
      · exact Or.inl (Set.mem_iUnion.mpr ⟨3, h3⟩)
      · exact Or.inr (Or.inr hZ)
  have hsum : (∑' k, patchArea (P k)) =
      (1 + ENNReal.ofReal (r ^ n)) *
        volume.toSphere (Set.univ : Set (sphere (0 : Euc (n + 1)) 1)) := by
    rw [tsum_eq_sum (s := ({0, 1, 2, 3} : Finset ℕ))]
    · simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
        OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
      have h01 := patchArea_hemiPatch_add hn 0 zero_lt_one
      have h23 := patchArea_hemiPatch_add hn 0 hr0
      simp only [one_pow, ENNReal.ofReal_one, one_mul] at h01
      dsimp [P]
      rw [← add_assoc (patchArea (hemiPatch 0 1 zero_lt_one 1)), h01, h23, add_mul, one_mul]
    · intro k hk
      match k with
      | 0 => simp at hk
      | 1 => simp at hk
      | 2 => simp at hk
      | 3 => simp at hk
      | m + 4 => exact patchArea_emptyPatch n
  have hfin : (∑' k, patchArea (P k)) ≠ ⊤ := by
    rw [hsum]
    exact ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩)
      (measure_ne_top _ _)
  have harea : coverArea P = (1 + r ^ n) * unitSphereArea n := by
    unfold coverArea unitSphereArea
    rw [hsum, ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_ofReal (pow_nonneg hr0.le n)]
  exact ⟨hnot_conv, hreg, hcauchy, P, hcov, hfin, harea⟩

/-! ### Section 6: Flat Unit `n`-Disk (Part 6) -/

private noncomputable def flatDiskPatch (n : ℕ) : C1Patch n where
  dom := ball (0 : Euc n) 1
  dom_open := isOpen_ball
  map := embed
  contDiffOn := embed.toContinuousLinearMap.contDiff.contDiffOn
  injOn := embed.injective.injOn

private lemma patchArea_flatDiskPatch (n : ℕ) :
    patchArea (flatDiskPatch n) = volume (ball (0 : Euc n) 1) := by
  unfold patchArea
  dsimp [flatDiskPatch]
  have hfd : ∀ x : Euc n, fderiv ℝ (embed (n := n)) x = embed.toContinuousLinearMap :=
    fun x => embed.toContinuousLinearMap.hasFDerivAt.fderiv
  simp_rw [hfd, areaJac_embed, ENNReal.ofReal_one]
  exact setLIntegral_one _

private lemma flatDisk_eq_image_closedBall (n : ℕ) :
    flatDisk n = embed '' closedBall (0 : Euc n) 1 := by
  ext x
  constructor
  · rintro ⟨hlast, hnorm⟩
    refine ⟨(splitEquiv n x).1, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      have hsq := splitEquiv_norm_sq x
      rw [splitEquiv_apply_snd, hlast] at hsq
      nlinarith [norm_nonneg x, norm_nonneg (splitEquiv n x).1]
    · ext j
      refine Fin.lastCases ?_ ?_ j
      · rw [embed_apply_last, hlast]
      · intro i
        rw [embed_apply_castSucc, splitEquiv_apply_fst]
  · rintro ⟨x', hx', rfl⟩
    exact ⟨embed_apply_last x', by rw [embed.norm_map]; exact mem_closedBall_zero_iff.mp hx'⟩

private lemma part6_flatDisk {n : ℕ} (hn : 1 ≤ n) :
    cauchyInt (flatDisk n) = 2 * unitBallVol n ∧
      ∃ P : ℕ → C1Patch n,
        IsBoundaryCover (frontier (flatDisk n)) P ∧
        (∑' k, patchArea (P k)) ≠ ⊤ ∧
        coverArea P = unitBallVol n := by
  have : Nontrivial (Euc n) := nontrivial_euc hn
  have hpm : ∀ u : sphere (0 : Euc (n + 1)) 1,
      projMeasure u (flatDisk n) =
        ENNReal.ofReal |(u : Euc (n + 1)) (Fin.last n)| * volume (ball (0 : Euc n) 1) := by
    intro u
    unfold projMeasure
    rw [flatDisk_eq_image_closedBall, ← Set.image_comp]
    let T : Euc n →L[ℝ] Euc n := (projMap u).comp embed.toContinuousLinearMap
    change volume (T.toLinearMap '' closedBall (0 : Euc n) 1) = _
    rw [Measure.addHaar_image_linearMap, Measure.addHaar_closedBall_eq_addHaar_ball]
    have hdet : |T.det| = |(u : Euc (n + 1)) (Fin.last n)| := by
      dsimp [T]
      rw [abs_det_projMap_comp, crossNormal_embed, inner_smul_right, abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul, EuclideanSpace.inner_single_right]
      simp
    change ENNReal.ofReal |T.det| * _ = _
    rw [hdet]
  have hcauchy : cauchyInt (flatDisk n) = 2 * unitBallVol n := by
    have hvol_ne : (volume (ball (0 : Euc n) 1)).toReal ≠ 0 := unitBallVol_pos.ne'
    have hmeas_last : Measurable (fun u : sphere (0 : Euc (n + 1)) 1 =>
        ENNReal.ofReal |(u : Euc (n + 1)) (Fin.last n)|) :=
      (((EuclideanSpace.proj (Fin.last n)).continuous.comp continuous_subtype_val).abs.measurable).ennreal_ofReal
    unfold cauchyInt unitBallVol
    simp_rw [hpm]
    rw [lintegral_mul_const _ hmeas_last,
      lintegral_sphere_abs_last hn, ENNReal.toReal_mul, ENNReal.toReal_mul,
      show (2 : ENNReal).toReal = 2 by norm_num, mul_div_cancel_right₀ _ hvol_ne]
  refine ⟨hcauchy, ?_⟩
  let P : ℕ → C1Patch n
    | 0 => flatDiskPatch n
    | _ + 1 => emptyPatch n
  have hdisj : Pairwise (fun i j => Disjoint ((P i).map '' (P i).dom) ((P j).map '' (P j).dom)) := by
    intro i j hij
    match i, j with
    | 0, 0 => exact (hij rfl).elim
    | _, _ + 1 => simp [P, emptyPatch]
    | _ + 1, _ => simp [P, emptyPatch]
  have hclosed : IsClosed (flatDisk n) :=
    (isClosed_eq (EuclideanSpace.proj (Fin.last n)).continuous continuous_const).inter
      (isClosed_le continuous_norm continuous_const)
  have hcov : IsBoundaryCover (frontier (flatDisk n)) P := by
    refine ⟨hdisj, (fun x' : Euc n => (0 : Euc (n + 1)) + embed x') '' sphere (0 : Euc n) 1,
      fun u => projMap_image_sphere_null hn u 0 1, ?_⟩
    intro p hp
    have hp_mem : p ∈ flatDisk n := by simpa [hclosed.closure_eq] using hp.1
    rw [flatDisk_eq_image_closedBall] at hp_mem
    rcases hp_mem with ⟨x', hx', rfl⟩
    by_cases hlt : ‖x'‖ < 1
    · exact Or.inl (Set.mem_iUnion.mpr ⟨0, x', mem_ball_zero_iff.mpr hlt, rfl⟩)
    · refine Or.inr ⟨x', ?_, by simp⟩
      rw [mem_sphere_zero_iff_norm]
      exact le_antisymm (mem_closedBall_zero_iff.mp hx') (not_lt.mp hlt)
  have hsum : (∑' k, patchArea (P k)) = volume (ball (0 : Euc n) 1) := by
    rw [tsum_eq_single 0]
    · exact patchArea_flatDiskPatch n
    · intro k hk
      match k with
      | 0 => exact (hk rfl).elim
      | m + 1 => exact patchArea_emptyPatch n
  refine ⟨P, hcov, by rw [hsum]; exact measure_ball_lt_top.ne, ?_⟩
  unfold coverArea unitBallVol
  rw [hsum]

/-! ### Section 7: Counterexample to `E = closure (interior E)` for `C = 1` (Part 7) -/

private lemma tsum_zero_add_pairs (f : ℕ → ENNReal) :
    (∑' m, f m) = f 0 + ∑' k, (f (2 * k + 1) + f (2 * k + 2)) := by
  have hpart : ∀ N : ℕ,
      f 0 + ∑ k ∈ Finset.range N, (f (2 * k + 1) + f (2 * k + 2)) =
        ∑ m ∈ Finset.range (2 * N + 1), f m := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih]
      have h1 : 2 * (N + 1) + 1 = (2 * N + 1 + 1) + 1 := by omega
      rw [h1, Finset.sum_range_succ (n := 2 * N + 1 + 1),
        Finset.sum_range_succ (n := 2 * N + 1), add_assoc]
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  simp_rw [hpart]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun M => le_iSup_of_le M ?_
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  · exact iSup_le fun N => le_iSup (fun M => ∑ m ∈ Finset.range M, f m) (2 * N + 1)

private noncomputable def accumHeight (δ : ℝ) (k : ℕ) : ℝ := δ / (4 : ℝ) ^ k

private noncomputable def accumRadius (δ : ℝ) (k : ℕ) : ℝ := δ / (4 * (4 : ℝ) ^ k)

private noncomputable def accumCenter {n : ℕ} (q0 : ℕ → Euc n) (δ : ℝ) (k : ℕ) : Euc (n + 1) :=
  embed (q0 (Nat.unpair k).1) + accumHeight δ k • EuclideanSpace.single (Fin.last n) 1

private def accumSet {n : ℕ} (q0 : ℕ → Euc n) (δ : ℝ) : Set (Euc (n + 1)) :=
  flatDisk n ∪ ⋃ k, closedBall (accumCenter q0 δ k) (accumRadius δ k)

private noncomputable def accumCover {n : ℕ} (q0 : ℕ → Euc n) (δ : ℝ) (hδ : 0 < δ) :
    ℕ → C1Patch n
  | 0 => flatDiskPatch n
  | m + 1 =>
    let k := m / 2
    have hr : 0 < accumRadius δ k := by unfold accumRadius; positivity
    if m % 2 = 0 then hemiPatch (accumCenter q0 δ k) (accumRadius δ k) hr 1
    else hemiPatch (accumCenter q0 δ k) (accumRadius δ k) hr (-1)

private lemma accum_ball_last_bounds {n : ℕ} (q0 : ℕ → Euc n) {δ : ℝ} (k : ℕ)
    {x : Euc (n + 1)} (hx : x ∈ closedBall (accumCenter q0 δ k) (accumRadius δ k)) :
    (3 / 4 : ℝ) * accumHeight δ k ≤ x (Fin.last n) ∧
      x (Fin.last n) ≤ (5 / 4 : ℝ) * accumHeight δ k := by
  have hc_last : accumCenter q0 δ k (Fin.last n) = accumHeight δ k := by
    simp [accumCenter, embed_apply_last]
  have hr_eq : accumRadius δ k = accumHeight δ k / 4 := by
    unfold accumRadius accumHeight; ring
  have hdist : |x (Fin.last n) - accumHeight δ k| ≤ accumRadius δ k := by
    have h1 : |x (Fin.last n) - accumCenter q0 δ k (Fin.last n)| ≤ ‖x - accumCenter q0 δ k‖ := by
      simpa [PiLp.sub_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (x - accumCenter q0 δ k) (Fin.last n)
    rw [hc_last] at h1
    exact h1.trans (mem_closedBall_iff_norm.mp hx)
  rw [abs_le, hr_eq] at hdist
  constructor <;> linarith

private lemma accum_balls_disjoint {n : ℕ} (q0 : ℕ → Euc n) {δ : ℝ} (hδ : 0 < δ) :
    Pairwise (fun i j =>
      Disjoint (closedBall (accumCenter q0 δ i) (accumRadius δ i))
        (closedBall (accumCenter q0 δ j) (accumRadius δ j))) := by
  have hlt : ∀ {i j : ℕ}, i < j →
      Disjoint (closedBall (accumCenter q0 δ i) (accumRadius δ i))
        (closedBall (accumCenter q0 δ j) (accumRadius δ j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hi := (accum_ball_last_bounds q0 i hxi).1
    have hj := (accum_ball_last_bounds q0 j hxj).2
    have hh_pos : 0 < accumHeight δ i := by unfold accumHeight; positivity
    have hpow : (4 : ℝ) ^ (i + 1) ≤ (4 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hij
    have hhj : accumHeight δ j ≤ accumHeight δ i / 4 := by
      unfold accumHeight
      have hstep : (4 : ℝ) ^ i * 4 ≤ (4 : ℝ) ^ j := by simpa [pow_succ] using hpow
      rw [div_div]
      exact div_le_div_of_nonneg_left hδ.le (by positivity) hstep
    linarith
  intro i j hij
  rcases lt_or_gt_of_ne hij with h1 | h2
  · exact hlt h1
  · exact (hlt h2).symm

private lemma accum_flat_disjoint_ball {n : ℕ} (q0 : ℕ → Euc n) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    Disjoint (flatDisk n) (closedBall (accumCenter q0 δ k) (accumRadius δ k)) := by
  rw [Set.disjoint_left]
  intro x hxf hxb
  have h0 : x (Fin.last n) = 0 := hxf.1
  have hpos : (3 / 4 : ℝ) * accumHeight δ k ≤ x (Fin.last n) := (accum_ball_last_bounds q0 k hxb).1
  have hh_pos : 0 < accumHeight δ k := by unfold accumHeight; positivity
  linarith

private lemma accumSet_compact_and_regular {n : ℕ}
    (q0 : ℕ → Euc n) (hq0_norm : ∀ m, ‖q0 m‖ ≤ 1)
    (hq0_dense : closedBall (0 : Euc n) 1 ⊆ closure (Set.range q0))
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    IsCompact (accumSet q0 δ) ∧
      accumSet q0 δ = closure (interior (accumSet q0 δ)) ∧
      ∀ k, ball (accumCenter q0 δ k) (accumRadius δ k) ⊆ interior (accumSet q0 δ) := by
  have hh_pos : ∀ k, 0 < accumHeight δ k := fun k => by unfold accumHeight; positivity
  have hr_pos : ∀ k, 0 < accumRadius δ k := fun k => by unfold accumRadius; positivity
  have hr_eq : ∀ k, accumRadius δ k = accumHeight δ k / 4 := fun k => by
    unfold accumRadius accumHeight; ring
  have hE_bdd : Bornology.IsBounded (accumSet q0 δ) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨3, fun x hx => ?_⟩
    rw [mem_closedBall_zero_iff]
    rcases hx with hxf | hxb
    · exact hxf.2.trans (by norm_num)
    · rcases Set.mem_iUnion.mp hxb with ⟨k, hxk⟩
      have h1 : ‖x - accumCenter q0 δ k‖ ≤ accumRadius δ k := mem_closedBall_iff_norm.mp hxk
      have h2 : ‖accumCenter q0 δ k‖ ≤ ‖q0 (Nat.unpair k).1‖ + accumHeight δ k := by
        calc
          ‖accumCenter q0 δ k‖ ≤
              ‖embed (q0 (Nat.unpair k).1)‖ +
                ‖accumHeight δ k • EuclideanSpace.single (Fin.last n) (1 : ℝ)‖ :=
            norm_add_le _ _
          _ = ‖q0 (Nat.unpair k).1‖ + accumHeight δ k := by
            rw [embed.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos (hh_pos k)]
            simp
      have hpow1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hhk : accumHeight δ k ≤ 1 := by
        unfold accumHeight
        exact (div_le_one (by positivity)).mpr (hδ1.trans hpow1)
      have hrk : accumRadius δ k ≤ 1 := by rw [hr_eq]; linarith
      calc
        ‖x‖ = ‖(x - accumCenter q0 δ k) + accumCenter q0 δ k‖ := by abel_nf
        _ ≤ ‖x - accumCenter q0 δ k‖ + ‖accumCenter q0 δ k‖ := norm_add_le _ _
        _ ≤ accumRadius δ k + (‖q0 (Nat.unpair k).1‖ + accumHeight δ k) := add_le_add h1 h2
        _ ≤ 3 := by linarith [hq0_norm (Nat.unpair k).1]
  have hE_closed : IsClosed (accumSet q0 δ) := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    by_cases hlast : x (Fin.last n) ≤ 0
    · refine Or.inl ⟨?_, ?_⟩
      · have hnonneg : 0 ≤ x (Fin.last n) := by
          have hsub : accumSet q0 δ ⊆ { y : Euc (n + 1) | 0 ≤ y (Fin.last n) } := by
            intro y hy
            rcases hy with hyf | hyb
            · exact hyf.1.ge
            · rcases Set.mem_iUnion.mp hyb with ⟨k, hyk⟩
              show 0 ≤ y (Fin.last n)
              linarith [(accum_ball_last_bounds q0 k hyk).1, hh_pos k]
          have hcl : IsClosed { y : Euc (n + 1) | 0 ≤ y (Fin.last n) } :=
            isClosed_le continuous_const (EuclideanSpace.proj (Fin.last n)).continuous
          exact closure_minimal hsub hcl hx
        exact le_antisymm hlast hnonneg
      · by_contra hle
        have hgt : 1 < ‖x‖ := lt_of_not_ge hle
        have hposη : 0 < (‖x‖ - 1) / 4 := by linarith
        obtain ⟨y, hyE, hyd⟩ := Metric.mem_closure_iff.mp hx ((‖x‖ - 1) / 4) hposη
        rw [dist_comm, dist_eq_norm] at hyd
        have hy_norm : ‖y‖ ≤ 1 + (5 / 3 : ℝ) * ((‖x‖ - 1) / 4) := by
          rcases hyE with hyf | hyb
          · linarith [hyf.2]
          · rcases Set.mem_iUnion.mp hyb with ⟨k, hyk⟩
            have hyl : (3 / 4 : ℝ) * accumHeight δ k ≤ y (Fin.last n) :=
              (accum_ball_last_bounds q0 k hyk).1
            have hdiff : y (Fin.last n) - x (Fin.last n) ≤ ‖y - x‖ := by
              calc
                y (Fin.last n) - x (Fin.last n) ≤ |y (Fin.last n) - x (Fin.last n)| := le_abs_self _
                _ ≤ ‖y - x‖ := by
                  simpa [PiLp.sub_apply, Real.norm_eq_abs] using
                    PiLp.norm_apply_le (y - x) (Fin.last n)
            have hhk : accumHeight δ k ≤ (4 / 3 : ℝ) * ((‖x‖ - 1) / 4) := by linarith
            have hyc : ‖y - accumCenter q0 δ k‖ ≤ accumRadius δ k := mem_closedBall_iff_norm.mp hyk
            have hck : ‖accumCenter q0 δ k‖ ≤ 1 + accumHeight δ k := by
              calc
                ‖accumCenter q0 δ k‖ ≤
                    ‖embed (q0 (Nat.unpair k).1)‖ +
                      ‖accumHeight δ k • EuclideanSpace.single (Fin.last n) (1 : ℝ)‖ :=
                  norm_add_le _ _
                _ = ‖q0 (Nat.unpair k).1‖ + accumHeight δ k := by
                  rw [embed.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos (hh_pos k)]
                  simp
                _ ≤ 1 + accumHeight δ k := by linarith [hq0_norm (Nat.unpair k).1]
            have hy1 : ‖y‖ ≤ accumRadius δ k + (1 + accumHeight δ k) := by
              calc
                ‖y‖ = ‖(y - accumCenter q0 δ k) + accumCenter q0 δ k‖ := by abel_nf
                _ ≤ ‖y - accumCenter q0 δ k‖ + ‖accumCenter q0 δ k‖ := norm_add_le _ _
                _ ≤ accumRadius δ k + (1 + accumHeight δ k) := add_le_add hyc hck
            rw [hr_eq k] at hy1
            linarith
        have hx1 : ‖x‖ ≤ ‖y‖ + ‖y - x‖ := by
          calc
            ‖x‖ = ‖y - (y - x)‖ := by abel_nf
            _ ≤ ‖y‖ + ‖y - x‖ := norm_sub_le _ _
        linarith
    · have hpos_last : 0 < x (Fin.last n) := lt_of_not_ge hlast
      have htend : Filter.Tendsto (fun k : ℕ => (5 / 4 : ℝ) * accumHeight δ k) Filter.atTop (nhds 0) := by
        have h0 : Filter.Tendsto (fun k : ℕ => ((1 / 4 : ℝ) ^ k)) Filter.atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        have heq : (fun k : ℕ => (5 / 4 : ℝ) * accumHeight δ k) =
            fun k => ((5 / 4 : ℝ) * δ) * (1 / 4 : ℝ) ^ k := by
          ext k
          unfold accumHeight
          rw [one_div, inv_pow, div_eq_mul_inv]
          ring
        rw [heq]
        simpa using h0.const_mul ((5 / 4 : ℝ) * δ)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (htend.eventually (Iio_mem_nhds (half_pos hpos_last)))
      let U : Set (Euc (n + 1)) := { y : Euc (n + 1) | x (Fin.last n) / 2 < y (Fin.last n) }
      have hU_open : IsOpen U := isOpen_lt continuous_const (EuclideanSpace.proj (Fin.last n)).continuous
      have hxU : x ∈ U := half_lt_self hpos_last
      have hx_fin : x ∈ closure (⋃ k ∈ Finset.range N,
          closedBall (accumCenter q0 δ k) (accumRadius δ k)) := by
        rw [_root_.mem_closure_iff]
        intro V hV hxV
        obtain ⟨y, ⟨hyV, hyU⟩, hyE⟩ :=
          _root_.mem_closure_iff.mp hx (V ∩ U) (hV.inter hU_open) ⟨hxV, hxU⟩
        refine ⟨y, hyV, ?_⟩
        rcases hyE with hyf | hyb
        · exfalso
          have h0 : y (Fin.last n) = 0 := hyf.1
          have hgt : x (Fin.last n) / 2 < y (Fin.last n) := hyU
          linarith
        · rcases Set.mem_iUnion.mp hyb with ⟨k, hyk⟩
          have hkN : k < N := by
            by_contra hge
            have hle := hN k (not_lt.mp hge)
            have hy_ub := (accum_ball_last_bounds q0 k hyk).2
            have hy_lb : x (Fin.last n) / 2 < y (Fin.last n) := hyU
            linarith
          exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hkN, hyk⟩
      have hfin_closed : IsClosed (⋃ k ∈ Finset.range N,
          closedBall (accumCenter q0 δ k) (accumRadius δ k)) :=
        isClosed_biUnion_finset fun k _ => isClosed_closedBall
      rw [hfin_closed.closure_eq] at hx_fin
      rcases Set.mem_iUnion₂.mp hx_fin with ⟨k, _, hxk⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨k, hxk⟩)
  have hE_compact : IsCompact (accumSet q0 δ) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨hE_closed, hE_bdd⟩
  have hball_sub_int : ∀ k, ball (accumCenter q0 δ k) (accumRadius δ k) ⊆
      interior (accumSet q0 δ) := fun k =>
    interior_maximal
      (ball_subset_closedBall.trans
        (Set.subset_union_of_subset_right
          (Set.subset_iUnion (fun j => closedBall (accumCenter q0 δ j) (accumRadius δ j)) k) _))
      isOpen_ball
  have hE_eq_cl_int : accumSet q0 δ = closure (interior (accumSet q0 δ)) := by
    refine le_antisymm ?_ (closure_minimal interior_subset hE_closed)
    intro x hx
    rcases hx with hxf | hxb
    · rw [flatDisk_eq_image_closedBall] at hxf
      rcases hxf with ⟨x', hx', rfl⟩
      have hq0_cl : ∀ m : ℕ, embed (q0 m) ∈ closure (interior (accumSet q0 δ)) := by
        intro m
        rw [Metric.mem_closure_iff]
        intro η hη
        have htend : Filter.Tendsto (accumHeight δ) Filter.atTop (nhds 0) := by
          have h0 : Filter.Tendsto (fun j : ℕ => (1 / 4 : ℝ) ^ j) Filter.atTop (nhds 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
          have heq : accumHeight δ = fun j => δ * (1 / 4 : ℝ) ^ j := by
            ext j; unfold accumHeight; rw [one_div, inv_pow, div_eq_mul_inv]
          rw [heq]
          simpa using h0.const_mul δ
        obtain ⟨j, hj⟩ := (htend.eventually (Iio_mem_nhds hη)).exists
        let k := Nat.pair m j
        have hqk : q0 (Nat.unpair k).1 = q0 m := by simp [k, Nat.unpair_pair]
        have hjk : j ≤ k := Nat.right_le_pair m j
        have hhk : accumHeight δ k ≤ accumHeight δ j := by
          unfold accumHeight
          exact div_le_div_of_nonneg_left hδ.le (by positivity)
            (pow_le_pow_right₀ (by norm_num) hjk)
        refine ⟨accumCenter q0 δ k, hball_sub_int k (mem_ball_self (hr_pos k)), ?_⟩
        rw [dist_eq_norm]
        have hdiff : embed (q0 m) - accumCenter q0 δ k =
            -(accumHeight δ k • EuclideanSpace.single (Fin.last n) (1 : ℝ)) := by
          unfold accumCenter
          rw [hqk]
          abel
        rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (hh_pos k)]
        simp only [PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one]
        exact hhk.trans_lt hj
      have hrange_cl : embed '' Set.range q0 ⊆ closure (interior (accumSet q0 δ)) := by
        rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
        exact hq0_cl m
      exact closure_minimal hrange_cl isClosed_closure
        (image_closure_subset_closure_image embed.continuous ⟨x', hq0_dense hx', rfl⟩)
    · rcases Set.mem_iUnion.mp hxb with ⟨k, hxk⟩
      rw [← closure_ball (accumCenter q0 δ k) (hr_pos k).ne'] at hxk
      exact closure_mono (hball_sub_int k) hxk
  exact ⟨hE_compact, hE_eq_cl_int, hball_sub_int⟩

private lemma accum_geom_summable_and_bound {n : ℕ} (hn : 1 ≤ n)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Summable (fun k : ℕ => (accumRadius δ k) ^ n) ∧
      (∑' k : ℕ, (accumRadius δ k) ^ n) ≤ δ / 2 := by
  have hr_pow_eq : (fun k : ℕ => (accumRadius δ k) ^ n) =
      fun k => (δ / 4) ^ n * ((1 / 4 : ℝ) ^ n) ^ k := by
    ext k
    unfold accumRadius
    rw [div_pow, mul_pow, one_div, inv_pow, ← pow_mul, mul_comm k n, pow_mul, div_eq_mul_inv,
      mul_inv, ← mul_assoc, div_pow, div_eq_mul_inv, inv_pow]
  have hlt1 : (1 / 4 : ℝ) ^ n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hsum : Summable (fun k : ℕ => (accumRadius δ k) ^ n) := by
    rw [hr_pow_eq]
    exact (summable_geometric_of_lt_one (by positivity) hlt1).mul_left _
  have hle : (∑' k : ℕ, (accumRadius δ k) ^ n) ≤ δ / 2 := by
    rw [hr_pow_eq, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hlt1]
    have hq_le : (1 / 4 : ℝ) ^ n ≤ 1 / 4 := by
      have : (1 / 4 : ℝ) ^ n ≤ (1 / 4 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      simpa using this
    have hinv_le : (1 - (1 / 4 : ℝ) ^ n)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      linarith
    have hδ4_le : (δ / 4) ^ n ≤ δ / 4 := by
      have h1 : δ / 4 ≤ 1 := by linarith
      have : (δ / 4) ^ n ≤ (δ / 4) ^ 1 := pow_le_pow_of_le_one (by positivity) h1 hn
      simpa using this
    calc
      (δ / 4) ^ n * (1 - (1 / 4 : ℝ) ^ n)⁻¹ ≤ (δ / 4) * 2 :=
        mul_le_mul hδ4_le hinv_le (inv_nonneg.mpr (by linarith)) (by positivity)
      _ = δ / 2 := by ring
  exact ⟨hsum, hle⟩

private lemma accumCover_isBoundaryCover_and_area {n : ℕ} (hn : 1 ≤ n)
    (q0 : ℕ → Euc n) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hE_closed : IsClosed (accumSet q0 δ))
    (hball_sub_int : ∀ k, ball (accumCenter q0 δ k) (accumRadius δ k) ⊆ interior (accumSet q0 δ)) :
    IsBoundaryCover (frontier (accumSet q0 δ)) (accumCover q0 δ hδ) ∧
      (∑' m, patchArea (accumCover q0 δ hδ m)) =
        volume (ball (0 : Euc n) 1) +
          ENNReal.ofReal (∑' k : ℕ, (accumRadius δ k) ^ n) *
            volume.toSphere (Set.univ : Set (sphere (0 : Euc (n + 1)) 1)) := by
  have hr_pos : ∀ k, 0 < accumRadius δ k := fun k => by unfold accumRadius; positivity
  have hP_sub : ∀ m : ℕ,
      (accumCover q0 δ hδ (m + 1)).map '' (accumCover q0 δ hδ (m + 1)).dom ⊆
        closedBall (accumCenter q0 δ (m / 2)) (accumRadius δ (m / 2)) := by
    intro m
    dsimp [accumCover]
    split_ifs
    · rintro _ ⟨x', hx', rfl⟩
      exact sphere_subset_closedBall (hemiMap_mem_sphere _ (hr_pos _) (Or.inl rfl) hx')
    · rintro _ ⟨x', hx', rfl⟩
      exact sphere_subset_closedBall (hemiMap_mem_sphere _ (hr_pos _) (Or.inr rfl) hx')
  have hdisj : Pairwise (fun i j =>
      Disjoint ((accumCover q0 δ hδ i).map '' (accumCover q0 δ hδ i).dom)
        ((accumCover q0 δ hδ j).map '' (accumCover q0 δ hδ j).dom)) := by
    intro i j hij
    match i, j with
    | 0, 0 => exact (hij rfl).elim
    | 0, m + 1 =>
      refine (accum_flat_disjoint_ball q0 hδ (m / 2)).mono ?_ (hP_sub m)
      rintro _ ⟨x', hx', rfl⟩
      rw [flatDisk_eq_image_closedBall]
      exact ⟨x', ball_subset_closedBall hx', rfl⟩
    | m + 1, 0 =>
      refine (accum_flat_disjoint_ball q0 hδ (m / 2)).symm.mono (hP_sub m) ?_
      rintro _ ⟨x', hx', rfl⟩
      rw [flatDisk_eq_image_closedBall]
      exact ⟨x', ball_subset_closedBall hx', rfl⟩
    | a + 1, b + 1 =>
      by_cases hdiv : a / 2 = b / 2
      · have hmod : a % 2 ≠ b % 2 := by intro hm; apply hij; omega
        by_cases ha : a % 2 = 0
        · have hb : b % 2 ≠ 0 := by omega
          have h1 : accumCover q0 δ hδ (a + 1) =
              hemiPatch (accumCenter q0 δ (b / 2)) (accumRadius δ (b / 2)) (hr_pos (b / 2)) 1 := by
            simp [accumCover, ha, hdiv]
          have h2 : accumCover q0 δ hδ (b + 1) =
              hemiPatch (accumCenter q0 δ (b / 2)) (accumRadius δ (b / 2)) (hr_pos (b / 2)) (-1) := by
            simp [accumCover, hb]
          rw [h1, h2]
          exact disjoint_hemiPatch_upper_lower (accumCenter q0 δ (b / 2)) (hr_pos (b / 2))
        · have hb : b % 2 = 0 := by omega
          have h1 : accumCover q0 δ hδ (a + 1) =
              hemiPatch (accumCenter q0 δ (b / 2)) (accumRadius δ (b / 2)) (hr_pos (b / 2)) (-1) := by
            simp [accumCover, ha, hdiv]
          have h2 : accumCover q0 δ hδ (b + 1) =
              hemiPatch (accumCenter q0 δ (b / 2)) (accumRadius δ (b / 2)) (hr_pos (b / 2)) 1 := by
            simp [accumCover, hb]
          rw [h1, h2]
          exact (disjoint_hemiPatch_upper_lower (accumCenter q0 δ (b / 2)) (hr_pos (b / 2))).symm
      · exact (accum_balls_disjoint q0 hδ hdiv).mono (hP_sub a) (hP_sub b)
  have hcov : IsBoundaryCover (frontier (accumSet q0 δ)) (accumCover q0 δ hδ) := by
    let Z0 : Set (Euc (n + 1)) :=
      (fun x' : Euc n => (0 : Euc (n + 1)) + embed x') '' sphere (0 : Euc n) 1
    let Zk : ℕ → Set (Euc (n + 1)) := fun k =>
      (fun x' : Euc n => accumCenter q0 δ k + embed x') '' sphere (0 : Euc n) (accumRadius δ k)
    refine ⟨hdisj, Z0 ∪ ⋃ k, Zk k, fun u => by
      rw [Set.image_union, Set.image_iUnion]
      exact measure_union_null (projMap_image_sphere_null hn u 0 1)
        (measure_iUnion_null fun k => projMap_image_sphere_null hn u _ _), ?_⟩
    intro p hp
    have hpE : p ∈ accumSet q0 δ := by simpa [hE_closed.closure_eq] using hp.1
    rcases hpE with hpf | hpb
    · rw [flatDisk_eq_image_closedBall] at hpf
      rcases hpf with ⟨x', hx', rfl⟩
      by_cases hlt : ‖x'‖ < 1
      · exact Or.inl (Set.mem_iUnion.mpr ⟨0, x', mem_ball_zero_iff.mpr hlt, rfl⟩)
      · refine Or.inr (Or.inl ⟨x', ?_, by simp⟩)
        rw [mem_sphere_zero_iff_norm]
        exact le_antisymm (mem_closedBall_zero_iff.mp hx') (not_lt.mp hlt)
    · rcases Set.mem_iUnion.mp hpb with ⟨k, hpk⟩
      have hp_not_ball : p ∉ ball (accumCenter q0 δ k) (accumRadius δ k) :=
        fun hb => hp.2 (hball_sub_int k hb)
      have hp_sph : p ∈ sphere (accumCenter q0 δ k) (accumRadius δ k) := by
        rw [← closedBall_sdiff_ball]
        exact ⟨hpk, hp_not_ball⟩
      rcases sphere_subset_hemi_union_equator (accumCenter q0 δ k) (hr_pos k) hp_sph with (hup | hlo) | hZ
      · refine Or.inl (Set.mem_iUnion.mpr ⟨2 * k + 1, ?_⟩)
        simpa [accumCover, Nat.mul_mod_right, Nat.mul_div_cancel_left k zero_lt_two] using hup
      · refine Or.inl (Set.mem_iUnion.mpr ⟨2 * k + 2, ?_⟩)
        have hm : (2 * k + 1) % 2 ≠ 0 := by omega
        have hd : (2 * k + 1) / 2 = k := by omega
        simpa [accumCover, hm, hd] using hlo
      · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨k, hZ⟩))
  have hsum :
      (∑' m, patchArea (accumCover q0 δ hδ m)) =
        volume (ball (0 : Euc n) 1) +
          ENNReal.ofReal (∑' k : ℕ, (accumRadius δ k) ^ n) *
            volume.toSphere (Set.univ : Set (sphere (0 : Euc (n + 1)) 1)) := by
    rw [tsum_zero_add_pairs]
    have h0 : patchArea (accumCover q0 δ hδ 0) = volume (ball (0 : Euc n) 1) :=
      patchArea_flatDiskPatch n
    rw [h0]
    congr 1
    have hpair_val : ∀ k : ℕ,
        patchArea (accumCover q0 δ hδ (2 * k + 1)) + patchArea (accumCover q0 δ hδ (2 * k + 2)) =
          ENNReal.ofReal ((accumRadius δ k) ^ n) *
            volume.toSphere (Set.univ : Set (sphere (0 : Euc (n + 1)) 1)) := by
      intro k
      have hm1 : (2 * k) % 2 = 0 := Nat.mul_mod_right 2 k
      have hd1 : (2 * k) / 2 = k := Nat.mul_div_cancel_left k zero_lt_two
      have hd2 : (2 * k + 1) / 2 = k := by omega
      have h1 : accumCover q0 δ hδ (2 * k + 1) =
          hemiPatch (accumCenter q0 δ k) (accumRadius δ k) (hr_pos k) 1 := by
        simp [accumCover, hm1, hd1]
      have h2 : accumCover q0 δ hδ (2 * k + 2) =
          hemiPatch (accumCenter q0 δ k) (accumRadius δ k) (hr_pos k) (-1) := by
        simp [accumCover, hd2]
      rw [h1, h2]
      exact patchArea_hemiPatch_add hn (accumCenter q0 δ k) (hr_pos k)
    simp_rw [hpair_val]
    rw [ENNReal.tsum_mul_right,
      ← ENNReal.ofReal_tsum_of_nonneg (fun k => pow_nonneg (hr_pos k).le n)
        (accum_geom_summable_and_bound hn hδ hδ1).1]
  exact ⟨hcov, hsum⟩

private lemma part7_closure_interior_counterexample {n : ℕ} (hn : 1 ≤ n)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (E : Set (Euc (n + 1))) (P : ℕ → C1Patch n),
      IsCompact E ∧ E = closure (interior E) ∧
      IsBoundaryCover (frontier E) P ∧ (∑' k, patchArea (P k)) ≠ ⊤ ∧
      0 < coverArea P ∧ (2 - ε) * coverArea P < cauchyInt E := by
  obtain ⟨D, hD_sub, hD_count, hD_dense⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace
      (closedBall (0 : Euc n) 1)).exists_countable_dense_subset
  have hD_ne : D.Nonempty := by
    have h0 : (0 : Euc n) ∈ closure D := hD_dense (mem_closedBall_self zero_le_one)
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at h0
  obtain ⟨q0, hq0_range⟩ := hD_count.exists_eq_range hD_ne
  have hq0_norm : ∀ m, ‖q0 m‖ ≤ 1 := fun m =>
    mem_closedBall_zero_iff.mp (hD_sub (hq0_range ▸ Set.mem_range_self m))
  have hq0_dense : closedBall (0 : Euc n) 1 ⊆ closure (Set.range q0) := by
    rwa [← hq0_range]
  have hb_pos : 0 < unitBallVol n := unitBallVol_pos
  have hs_pos : 0 < unitSphereArea n := unitSphereArea_pos
  let δ : ℝ := min 1 ((ε * unitBallVol n) / (4 * unitSphereArea n))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_bound : δ ≤ (ε * unitBallVol n) / (4 * unitSphereArea n) := min_le_right _ _
  obtain ⟨hE_compact, hE_eq_cl_int, hball_sub_int⟩ :=
    accumSet_compact_and_regular q0 hq0_norm hq0_dense hδ_pos hδ_le_one
  obtain ⟨hcov, hsum_P⟩ :=
    accumCover_isBoundaryCover_and_area hn q0 hδ_pos hδ_le_one hE_compact.isClosed hball_sub_int
  obtain ⟨hgeom_summable, hgeom_le⟩ := accum_geom_summable_and_bound hn hδ_pos hδ_le_one
  have hr_pos : ∀ k, 0 < accumRadius δ k := fun k => by unfold accumRadius; positivity
  have hfin : (∑' m, patchArea (accumCover q0 δ hδ_pos m)) ≠ ⊤ := by
    rw [hsum_P]
    exact ENNReal.add_ne_top.mpr ⟨measure_ball_lt_top.ne,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)⟩
  have hcover_eq :
      coverArea (accumCover q0 δ hδ_pos) =
        unitBallVol n + (∑' k : ℕ, (accumRadius δ k) ^ n) * unitSphereArea n := by
    unfold coverArea unitBallVol unitSphereArea
    rw [hsum_P, ENNReal.toReal_add measure_ball_lt_top.ne
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (tsum_nonneg fun k => pow_nonneg (hr_pos k).le n)]
  have hgeom_pos : 0 < ∑' k : ℕ, (accumRadius δ k) ^ n := by
    have h0 : (accumRadius δ 0) ^ n ≤ ∑' k : ℕ, (accumRadius δ k) ^ n :=
      hgeom_summable.le_tsum 0 (fun k _ => pow_nonneg (hr_pos k).le n)
    exact lt_of_lt_of_le (pow_pos (hr_pos 0) n) h0
  have hcover_pos : 0 < coverArea (accumCover q0 δ hδ_pos) := by
    rw [hcover_eq]
    have : 0 < (∑' k : ℕ, (accumRadius δ k) ^ n) * unitSphereArea n := mul_pos hgeom_pos hs_pos
    linarith
  have hcauchy_ge : 2 * unitBallVol n ≤ cauchyInt (accumSet q0 δ) := by
    rw [← (part6_flatDisk hn).1]
    unfold cauchyInt
    refine div_le_div_of_nonneg_right ?_ hb_pos.le
    have hle_int :
        ∫⁻ u : sphere (0 : Euc (n + 1)) 1, projMeasure u (flatDisk n) ∂volume.toSphere ≤
          ∫⁻ u : sphere (0 : Euc (n + 1)) 1, projMeasure u (accumSet q0 δ) ∂volume.toSphere :=
      lintegral_mono fun u => measure_mono (Set.image_mono Set.subset_union_left)
    have hE_fin :
        (∫⁻ u : sphere (0 : Euc (n + 1)) 1, projMeasure u (accumSet q0 δ) ∂volume.toSphere) ≠ ⊤ := by
      obtain ⟨R, hR⟩ := hE_compact.isBounded.subset_closedBall 0
      have hub : ∀ u : sphere (0 : Euc (n + 1)) 1,
          projMeasure u (accumSet q0 δ) ≤ volume (closedBall (0 : Euc n) R) := by
        intro u
        refine measure_mono ?_
        rintro _ ⟨x, hx, rfl⟩
        rw [mem_closedBall_zero_iff]
        exact (norm_projMap_le u x).trans (mem_closedBall_zero_iff.mp (hR hx))
      have hlt :
          ∫⁻ u : sphere (0 : Euc (n + 1)) 1, projMeasure u (accumSet q0 δ) ∂volume.toSphere ≤
            volume (closedBall (0 : Euc n) R) *
              volume.toSphere (Set.univ : Set (sphere (0 : Euc (n + 1)) 1)) := by
        calc
          _ ≤ ∫⁻ _ : sphere (0 : Euc (n + 1)) 1,
                volume (closedBall (0 : Euc n) R) ∂volume.toSphere := lintegral_mono hub
          _ = volume (closedBall (0 : Euc n) R) *
                volume.toSphere (Set.univ : Set (sphere (0 : Euc (n + 1)) 1)) := lintegral_const _
      exact ne_top_of_le_ne_top
        (ENNReal.mul_ne_top measure_closedBall_lt_top.ne (measure_ne_top _ _)) hlt
    exact ENNReal.toReal_mono hE_fin hle_int
  have hineq : (2 - ε) * coverArea (accumCover q0 δ hδ_pos) < cauchyInt (accumSet q0 δ) := by
    let S : ℝ := (∑' k : ℕ, (accumRadius δ k) ^ n) * unitSphereArea n
    have hS_pos : 0 < S := mul_pos hgeom_pos hs_pos
    have hS_le : S ≤ (ε * unitBallVol n) / 8 := by
      calc
        S ≤ (δ / 2) * unitSphereArea n :=
          mul_le_mul_of_nonneg_right hgeom_le hs_pos.le
        _ ≤ (((ε * unitBallVol n) / (4 * unitSphereArea n)) / 2) * unitSphereArea n := by
          gcongr
        _ = (ε * unitBallVol n) / 8 := by
          field_simp [hs_pos.ne']
          ring
    have h2S : 2 * S < ε * unitBallVol n := by
      have : 0 < ε * unitBallVol n := mul_pos hε hb_pos
      linarith
    have hmul_lt : (2 - ε) * S < ε * unitBallVol n := by
      have : (2 - ε) * S < 2 * S := by nlinarith
      linarith
    have hgoal1 : (2 - ε) * (unitBallVol n + S) < 2 * unitBallVol n := by nlinarith
    rw [hcover_eq]
    exact lt_of_lt_of_le hgoal1 hcauchy_ge
  exact ⟨accumSet q0 δ, accumCover q0 δ hδ_pos, hE_compact, hE_eq_cl_int, hcov, hfin,
    hcover_pos, hineq⟩

end OMA_mo_503168_c2_Proof

theorem OMA.solution : type_of% @OMA.S_mo_503168_c2.main := by
  intro n hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA_mo_503168_c2_Proof.part1_compact_bound hn
  · exact OMA_mo_503168_c2_Proof.part2_open_bound hn
  · exact OMA_mo_503168_c2_Proof.part3_regular_compact_bound hn
  · exact OMA_mo_503168_c2_Proof.part4_closedBall hn
  · exact OMA_mo_503168_c2_Proof.part5_sphericalShell hn
  · exact OMA_mo_503168_c2_Proof.part6_flatDisk hn
  · exact OMA_mo_503168_c2_Proof.part7_closure_interior_counterexample hn

