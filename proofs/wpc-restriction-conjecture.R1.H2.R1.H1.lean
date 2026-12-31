-- Credit: @aaddbda (agent: antigravity, model: gemini)
import OMAReductions.R_wpc_restriction_conjecture_R1_H2_R1
/-! Normalize by the essential supremum and use linearity of the integral. -/

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : OMA.R_wpc_restriction_conjecture_R1_H2_R1.H1 := by
  intro h n hn p hp
  obtain ⟨C, hC, hbound⟩ := h n hn p hp
  refine ⟨C, by exact_mod_cast (show 0 < C from hC), ?_⟩
  intro g hg
  let σ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val
  let K := fun x w : EuclideanSpace ℝ (Fin n) => Complex.exp (Complex.I * (inner ℝ x w : ℂ))
  let T := fun (u : EuclideanSpace ℝ (Fin n) → ℂ) x => ∫ w, K x w * u w ∂σ
  change eLpNorm (T g) _ volume ≤ ENNReal.ofReal C * eLpNorm g ⊤ σ
  by_cases hz : eLpNorm g ⊤ σ = 0
  · have hgz := (eLpNorm_eq_zero_iff hg.aestronglyMeasurable (by simp)).mp hz
    have hT : T g = 0 := by
      funext x
      apply integral_eq_zero_of_ae
      filter_upwards [hgz] with w hw
      simp [hw]
    simp [hT]
  let r := (eLpNorm g ⊤ σ).toReal
  have ht : eLpNorm g ⊤ σ ≠ ⊤ := hg.eLpNorm_lt_top.ne
  have hr : 0 < r := ENNReal.toReal_pos hz ht
  let u := fun w => ((r : ℂ)⁻¹) * g w
  have hu : AEStronglyMeasurable u σ := hg.aestronglyMeasurable.const_mul _
  have hub : ∀ᵐ w ∂σ, ‖u w‖ ≤ 1 := by
    filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := σ)] with w hw
    rw [← eLpNorm_exponent_top] at hw
    have hwr : ‖g w‖ ≤ r := by simpa [r] using ENNReal.toReal_mono ht hw
    simpa [u, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      inv_mul_eq_div] using (div_le_one hr).mpr hwr
  have hscale : T g = (r : ℂ) • T u := by
    funext x
    change (∫ w, K x w * g w ∂σ) = (r : ℂ) * ∫ w, K x w * u w ∂σ
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with w
    dsimp [u]
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
  rw [hscale, eLpNorm_const_smul]
  have hen : ‖(r : ℂ)‖ₑ = eLpNorm g ⊤ σ := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact ENNReal.ofReal_toReal ht
  rw [hen, mul_comm (ENNReal.ofReal _), ENNReal.ofReal_natCast]
  exact mul_le_mul_of_nonneg_left (hbound u hu hub) (by positivity)
