import OMAReductions.R_wp_more_than_seven_faces_R3_H1_R1

-- Credit: @ordinarybob
-- Proof of wp-more-than-seven-faces.R3.H1.R1.H2 (shrinking a 2D Euclidean chart inside an open set)

namespace OMA.P_wp_more_than_seven_faces_R3_H1_R1_H2

open OMA.S_wp_more_than_seven_faces

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Radial homeomorphism from the open unit ball of `E2` to `E2`. -/
private noncomputable def unitBallHomeomorph :
    ↥(Metric.ball (0 : E2) 1) ≃ₜ E2 where
  toFun z := (1 - ‖z.val‖)⁻¹ • z.val
  invFun w := ⟨(1 + ‖w‖)⁻¹ • w, by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos (by positivity : (0 : ℝ) < 1 + ‖w‖)]
    rw [inv_mul_lt_iff₀ (by positivity : (0 : ℝ) < 1 + ‖w‖)]
    linarith [norm_nonneg w]⟩
  left_inv z := by
    apply Subtype.ext
    have hz : ‖z.val‖ < 1 := by rw [← dist_zero_right]; exact Metric.mem_ball.mp z.property
    have h1 : (0 : ℝ) < 1 - ‖z.val‖ := by linarith
    have hnorm : ‖(1 - ‖z.val‖)⁻¹ • z.val‖ = (1 - ‖z.val‖)⁻¹ * ‖z.val‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h1]
    have hden : 1 + (1 - ‖z.val‖)⁻¹ * ‖z.val‖ = (1 - ‖z.val‖)⁻¹ := by
      field_simp [h1.ne']
      ring
    simp only [hnorm, hden, inv_inv, smul_smul, mul_inv_cancel₀ h1.ne', one_smul]
  right_inv w := by
    have h1 : (0 : ℝ) < 1 + ‖w‖ := by positivity
    have hnorm : ‖(1 + ‖w‖)⁻¹ • w‖ = (1 + ‖w‖)⁻¹ * ‖w‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h1]
    have hden : 1 - (1 + ‖w‖)⁻¹ * ‖w‖ = (1 + ‖w‖)⁻¹ := by
      field_simp [h1.ne']
      ring
    simp only [hnorm, hden, inv_inv, smul_smul, mul_inv_cancel₀ h1.ne', one_smul]
  continuous_toFun := by
    refine Continuous.smul
      (f := fun z : ↥(Metric.ball (0 : E2) 1) => (1 - ‖z.val‖)⁻¹)
      (g := fun z : ↥(Metric.ball (0 : E2) 1) => z.val) ?_ continuous_subtype_val
    refine Continuous.inv₀ (continuous_const.sub continuous_subtype_val.norm) fun z => ?_
    have hz : ‖z.val‖ < 1 := by rw [← dist_zero_right]; exact Metric.mem_ball.mp z.property
    linarith
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.smul
      (f := fun w : E2 => (1 + ‖w‖)⁻¹) (g := fun w : E2 => w) ?_ continuous_id
    refine Continuous.inv₀ (continuous_const.add continuous_norm) fun w => ?_
    positivity

/-- Translation and scaling homeomorphism from `Metric.ball p ε` to `Metric.ball 0 1` in `E2`. -/
private noncomputable def ballToUnitBall (p : E2) {ε : ℝ} (hε : 0 < ε) :
    ↥(Metric.ball p ε) ≃ₜ ↥(Metric.ball (0 : E2) 1) where
  toFun y := ⟨ε⁻¹ • (y.val - p), by
    have hy : ‖y.val - p‖ < ε := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp y.property
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε,
      inv_mul_lt_iff₀ hε, mul_one]
    exact hy⟩
  invFun z := ⟨ε • z.val + p, by
    have hz : ‖z.val‖ < 1 := by rw [← dist_zero_right]; exact Metric.mem_ball.mp z.property
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hε]
    nlinarith⟩
  left_inv y := by
    apply Subtype.ext
    simp [smul_smul, mul_inv_cancel₀ hε.ne']
  right_inv z := by
    apply Subtype.ext
    simp [smul_smul, inv_mul_cancel₀ hε.ne']
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact Continuous.smul
      (f := fun _ : ↥(Metric.ball p ε) => ε⁻¹)
      (g := fun y : ↥(Metric.ball p ε) => y.val - p)
      continuous_const (continuous_subtype_val.sub continuous_const)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact (Continuous.smul
      (f := fun _ : ↥(Metric.ball (0 : E2) 1) => ε)
      (g := fun z : ↥(Metric.ball (0 : E2) 1) => z.val)
      continuous_const continuous_subtype_val).add continuous_const

end OMA.P_wp_more_than_seven_faces_R3_H1_R1_H2

theorem OMA.solution : OMA.R_wp_more_than_seven_faces_R3_H1_R1.H2 := by
  open OMA.P_wp_more_than_seven_faces_R3_H1_R1_H2 in
  intro S x hxS U V hU hxU ⟨e⟩ hV hxV
  let p := e ⟨x, hxS, hxU⟩
  let O : Set ↥(S ∩ U) := {y | y.val ∈ V}
  have hO : IsOpen O := hV.preimage continuous_subtype_val
  have hpre : IsOpen (e.symm ⁻¹' O) := hO.preimage e.symm.continuous
  have hp : p ∈ e.symm ⁻¹' O := by
    change (e.symm (e ⟨x, hxS, hxU⟩)).val ∈ V
    simpa using hxV
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre p hp
  let B : Set ↥(S ∩ U) := e ⁻¹' Metric.ball p ε
  have hB : IsOpen B := Metric.isOpen_ball.preimage e.continuous
  obtain ⟨W₀, hW₀, hW₀_eq⟩ := isOpen_induced_iff.mp hB
  have hmem_W₀ : ∀ y : ↥(S ∩ U), y.val ∈ W₀ ↔ e y ∈ Metric.ball p ε := fun y => by
    have h := Set.ext_iff.mp hW₀_eq y
    simpa [B] using h
  refine ⟨U ∩ V ∩ W₀, (hU.inter hV).inter hW₀, ?_, fun _ hy => hy.1.2, ?_⟩
  · refine ⟨⟨hxU, hxV⟩, ?_⟩
    exact (hmem_W₀ ⟨x, hxS, hxU⟩).mpr (Metric.mem_ball_self hε)
  · let eSW : ↥(S ∩ (U ∩ V ∩ W₀)) ≃ₜ ↥(Metric.ball p ε) :=
      { toFun := fun y => ⟨e ⟨y.val, y.property.1, y.property.2.1.1⟩,
          (hmem_W₀ ⟨y.val, y.property.1, y.property.2.1.1⟩).mp y.property.2.2⟩
        invFun := fun z => ⟨(e.symm z.val).val,
          (e.symm z.val).property.1,
          ⟨(e.symm z.val).property.2, hball z.property⟩,
          (hmem_W₀ (e.symm z.val)).mpr (by simp [z.property])⟩
        left_inv := fun y => by
          apply Subtype.ext
          dsimp only
          exact congrArg Subtype.val (e.symm_apply_apply ⟨y.val, y.property.1, y.property.2.1.1⟩)
        right_inv := fun z => by
          apply Subtype.ext
          dsimp only
          exact e.apply_symm_apply z.val
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          exact e.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)
        continuous_invFun := by
          refine Continuous.subtype_mk ?_ _
          exact continuous_subtype_val.comp (e.symm.continuous.comp continuous_subtype_val) }
    exact ⟨eSW.trans ((ballToUnitBall p hε).trans unitBallHomeomorph)⟩
