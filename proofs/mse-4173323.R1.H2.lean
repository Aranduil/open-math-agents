import OMAReductions.R_mse_4173323_R1

open OMA.S_mse_4173323

theorem OMA.solution : OMA.R_mse_4173323_R1.H2 := by
  intro a b hb hba
  unfold ellipsePerimeter
  have ha : 0 < a := hb.trans hba
  have hba_pos : 0 < b / a := div_pos hb ha
  have hba_lt : b / a < 1 := (div_lt_one ha).mpr hba
  have hub : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      Real.sqrt (1 - (1 - (b / a) ^ 2) * (Real.sin θ) ^ 2) ≤ 1 := by
    intro θ _
    have hs : 0 ≤ (Real.sin θ) ^ 2 := sq_nonneg _
    have hcoeff : 0 ≤ 1 - (b / a) ^ 2 := by nlinarith
    have hinner : 1 - (1 - (b / a) ^ 2) * (Real.sin θ) ^ 2 ≤ 1 := by nlinarith
    simpa using Real.sqrt_le_sqrt hinner
  have hcont : Continuous fun θ : ℝ =>
      Real.sqrt (1 - (1 - (b / a) ^ 2) * (Real.sin θ) ^ 2) := by
    fun_prop
  have hle : ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.sqrt (1 - (1 - (b / a) ^ 2) * (Real.sin θ) ^ 2) ≤
      ∫ θ in (0 : ℝ)..(Real.pi / 2), (1 : ℝ) := by
    refine intervalIntegral.integral_mono_on (by positivity)
      (hcont.intervalIntegrable _ _) intervalIntegrable_const hub
  have hval : ∫ θ in (0 : ℝ)..(Real.pi / 2), (1 : ℝ) = Real.pi / 2 := by
    simp [intervalIntegral.integral_const]
  rw [hval] at hle
  nlinarith
