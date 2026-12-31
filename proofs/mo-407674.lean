import OMAStatements.S_mo_407674
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_407674.main := by
  intro n Ω σ _ x hpos
  set F := frontier Ω with hF
  have hfin : σ F < ⊤ := by
    have := (inferInstance : IsFiniteMeasure (σ.restrict F))
    have h2 := this.measure_univ_lt_top
    rwa [Measure.restrict_apply_univ] at h2
  have hb : ∀ z ∈ F, ‖(1 : ℝ) / dist x z ^ (n - 1)‖ ≤ 1 / Metric.infDist x F ^ (n - 1) := by
    intro z hz
    have h1 : Metric.infDist x F ≤ dist x z := Metric.infDist_le_dist_of_mem hz
    rw [Real.norm_of_nonneg (by positivity)]
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_left₀ hpos.le h1 _
  have := norm_setIntegral_le_of_norm_le_const hfin hb
  calc _ ≤ ‖∫ z in F, (1 : ℝ) / dist x z ^ (n - 1) ∂σ‖ := le_abs_self _
    _ ≤ _ := this.trans (by rw [Measure.real]; apply le_of_eq; ring)
