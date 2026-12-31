import OMAStatements.S_mo_491146
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

open OMA.S_mo_491146
open MeasureTheory Set Real
open scoped ENNReal

namespace OMA.P_mo_491146

noncomputable def radInv (r : ℝ) := exp (-(r ^ 2) / 2)
noncomputable def angInv (t : ℝ) := (t + π) / (2 * π)

lemma circle_pos : 0 < 2 * π := by positivity

lemma radius_cancel {r : ℝ} (hr : 0 ≤ r) :
    sqrt (-2 * log (radInv r)) = r := by
  rw [radInv, log_exp, show -2 * (-(r ^ 2) / 2) = r ^ 2 by ring, sqrt_sq hr]

lemma radius_image : radInv '' Ioi (0 : ℝ) = Ioo 0 1 := by
  ext u
  constructor
  · rintro ⟨r, hr, rfl⟩
    have h : 0 < r ^ 2 := sq_pos_of_ne_zero (ne_of_gt hr)
    exact ⟨exp_pos _, exp_lt_one_iff.mpr (by linarith)⟩
  · intro hu
    have h : 0 < -2 * log u := by nlinarith [log_neg hu.1 hu.2]
    refine ⟨sqrt (-2 * log u), sqrt_pos.2 h, ?_⟩
    rw [radInv, sq_sqrt h.le, show -(-2 * log u) / 2 = log u by ring, exp_log hu.1]

lemma radius_sub (g : ℝ → ℝ≥0∞) :
    (∫⁻ u in Ioo (0 : ℝ) 1, g u) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r * radInv r) * g (radInv r) := by
  have hd (r : ℝ) : HasDerivAt radInv (-(r * radInv r)) r := by
    have hp := ((hasDerivAt_pow 2 r).neg.div_const (2 : ℝ)).exp
    change HasDerivAt (fun x : ℝ => exp (-(x ^ 2) / 2)) _ r at hp
    unfold radInv
    convert hp using 1 <;> norm_num <;> ring
  have hi : InjOn radInv (Ioi 0) := by
    refine StrictAntiOn.injOn (fun x hx y hy hxy => ?_)
    have hs := (sq_lt_sq₀ (le_of_lt hx) (le_of_lt hy)).2 hxy
    exact exp_lt_exp.mpr (by linarith)
  rw [← radius_image, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun r _ => (hd r).hasDerivWithinAt) hi g]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  rw [abs_neg, abs_of_nonneg (mul_nonneg (le_of_lt hr) (show 0 ≤ radInv r from (exp_pos _).le))]

lemma angle_image : angInv '' Ioo (-π) π = Ioo 0 1 := by
  ext v
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨(div_pos_iff_of_pos_right circle_pos).2 (by linarith [ht.1]),
      (div_lt_iff₀ circle_pos).2 (by linarith [ht.2])⟩
  · intro hv
    refine ⟨2 * π * v - π, ⟨?_, ?_⟩, ?_⟩
    · linarith [mul_pos circle_pos hv.1]
    · linarith [mul_lt_mul_of_pos_left hv.2 circle_pos]
    · unfold angInv
      field_simp [pi_ne_zero]
      <;> ring

lemma angle_sub (g : ℝ → ℝ≥0∞) :
    (∫⁻ v in Ioo (0 : ℝ) 1, g v) =
      ∫⁻ t in Ioo (-π) π, ENNReal.ofReal (2 * π)⁻¹ * g (angInv t) := by
  have hd (t : ℝ) : HasDerivAt angInv (2 * π)⁻¹ t := by
    change HasDerivAt (fun x : ℝ => (x + π) / (2 * π)) (2 * π)⁻¹ t
    simpa [angInv, one_div] using ((hasDerivAt_id' t).add_const π).div_const (2 * π)
  have hi : InjOn angInv (Ioo (-π) π) := by
    intro a _ b _ h
    have hh := congrArg (fun x : ℝ => x * (2 * π)) h
    simp only [angInv, div_mul_cancel₀ _ circle_pos.ne'] at hh
    linarith
  rw [← angle_image, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun t _ => (hd t).hasDerivWithinAt) hi g, abs_of_pos (inv_pos.mpr circle_pos)]

lemma box_measurable : Measurable boxMuller := by
  unfold boxMuller
  fun_prop

lemma box_at {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    boxMuller (radInv r, angInv t) = -polarCoord.symm (r, t) := by
  have ha : 2 * π * angInv t = t + π := by
    rw [angInv, mul_div_cancel₀ _ circle_pos.ne']
  simp only [boxMuller, radius_cancel hr, ha, cos_add_pi, sin_add_pi, polarCoord_symm_apply]
  simp

lemma joint : (uniform01.prod uniform01).map boxMuller = stdGaussian2D := by
  apply Measure.ext_of_lintegral
  intro f hf
  letI : SFinite uniform01 := by unfold uniform01; infer_instance
  let d : ℝ × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal ((2 * π)⁻¹ * exp (-(p.1 ^ 2 + p.2 ^ 2) / 2))
  have hd : Measurable d := by dsimp [d]; fun_prop
  have hneg (p : ℝ × ℝ) : d (-p) = d p := by simp [d]
  rw [lintegral_map hf box_measurable,
    lintegral_prod (fun a => f (boxMuller a)) (hf.comp box_measurable).aemeasurable]
  change (∫⁻ u in Ioo (0 : ℝ) 1, ∫⁻ v in Ioo (0 : ℝ) 1, f (boxMuller (u, v))) =
    ∫⁻ p, f p ∂(volume.withDensity d)
  rw [lintegral_withDensity_eq_lintegral_mul _ hd hf, radius_sub,
    ← (Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))).lintegral_comp (hd.mul hf),
    ← lintegral_comp_polarCoord_symm]
  change _ = ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
    ENNReal.ofReal p.1 * (d (-polarCoord.symm p) * f (-polarCoord.symm p))
      ∂((volume : Measure ℝ).prod volume)
  rw [setLIntegral_prod (fun p : ℝ × ℝ =>
    ENNReal.ofReal p.1 * (d (-polarCoord.symm p) * f (-polarCoord.symm p))) (by fun_prop)]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  rw [angle_sub, ← lintegral_const_mul _ (by unfold angInv boxMuller; fun_prop)]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t _
  dsimp only
  have hs : (r * cos t) ^ 2 + (r * sin t) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * cos_sq_add_sin_sq t
  rw [box_at (le_of_lt hr), hneg]
  simp only [d, polarCoord_symm_apply, hs]
  rw [ENNReal.ofReal_mul (show 0 ≤ r from le_of_lt hr),
    ENNReal.ofReal_mul (inv_nonneg.mpr circle_pos.le)]
  unfold radInv
  ac_rfl

lemma gaussian_prod : stdGaussian1D.prod stdGaussian1D = stdGaussian2D := by
  let g : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal ((sqrt (2 * π))⁻¹ * exp (-(x ^ 2) / 2))
  have hg : Measurable g := by dsimp [g]; fun_prop
  change (volume.withDensity g).prod (volume.withDensity g) = _
  rw [prod_withDensity hg hg]
  apply withDensity_congr_ae
  filter_upwards with p
  change g p.1 * g p.2 = _
  unfold g
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [show -(p.1 ^ 2 + p.2 ^ 2) / 2 = -(p.1 ^ 2) / 2 + -(p.2 ^ 2) / 2 by ring, exp_add]
  have hs : (sqrt (2 * π))⁻¹ * (sqrt (2 * π))⁻¹ = (2 * π)⁻¹ := by
    rw [← mul_inv, ← pow_two, sq_sqrt circle_pos.le]
  linear_combination exp (-(p.1 ^ 2) / 2) * exp (-(p.2 ^ 2) / 2) * hs

lemma gaussian_mass : stdGaussian1D univ = 1 := by
  rw [stdGaussian1D, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  simpa [ProbabilityTheory.gaussianPDF, ProbabilityTheory.gaussianPDFReal] using
    ProbabilityTheory.lintegral_gaussianPDF_eq_one 0 (v := 1) one_ne_zero

end OMA.P_mo_491146

open OMA.P_mo_491146

theorem OMA.solution : type_of% @OMA.S_mo_491146.main := by
  refine ⟨joint, ?_⟩
  change (uniform01.prod uniform01).map (Prod.snd ∘ boxMuller) = stdGaussian1D
  letI : IsProbabilityMeasure stdGaussian1D := ⟨gaussian_mass⟩
  rw [← Measure.map_map measurable_snd box_measurable, joint, ← gaussian_prod,
    Measure.map_snd_prod, gaussian_mass, one_smul]
