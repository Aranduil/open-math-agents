import OMAReductions.R_mse_4173323_R1

open OMA.S_mse_4173323

theorem OMA.solution : OMA.R_mse_4173323_R1.H1 := by
  intro a b hb hba
  unfold ellipsePerimeter
  have ha : 0 < a := hb.trans hba
  apply mul_pos (by linarith)
  have hba_pos : 0 < b / a := div_pos hb ha
  have hba_lt : b / a < 1 := (div_lt_one ha).mpr hba
  have hc_pos : 0 < (b / a) ^ 2 := by positivity
  have hlb : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      b / a ≤ Real.sqrt (1 - (1 - (b / a) ^ 2) * (Real.sin θ) ^ 2) := by
    intro θ _
    have hs : (Real.sin θ) ^ 2 ≤ 1 := Real.sin_sq_le_one θ
    have hcoeff : 0 ≤ 1 - (b / a) ^ 2 := by nlinarith
    have hinner : (b / a) ^ 2 ≤ 1 - (1 - (b / a) ^ 2) * (Real.sin θ) ^ 2 := by nlinarith
    have := Real.sqrt_le_sqrt hinner
    rwa [Real.sqrt_sq hba_pos.le] at this
  have hcont : Continuous fun θ : ℝ =>
      Real.sqrt (1 - (1 - (b / a) ^ 2) * (Real.sin θ) ^ 2) := by
    fun_prop
  have hle : ∫ θ in (0 : ℝ)..(Real.pi / 2), (b / a) ≤
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.sqrt (1 - (1 - (b / a) ^ 2) * (Real.sin θ) ^ 2) := by
    refine intervalIntegral.integral_mono_on (by positivity)
      intervalIntegrable_const (hcont.intervalIntegrable _ _) hlb
  have hval : ∫ θ in (0 : ℝ)..(Real.pi / 2), (b / a) = (Real.pi / 2) * (b / a) := by
    simp [intervalIntegral.integral_const]; ring
  have hpos_val : 0 < (Real.pi / 2) * (b / a) := by positivity
  linarith
