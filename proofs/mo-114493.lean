import OMAStatements.S_mo_114493

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_114493.main) := by
  intro h
  have hz : ∀ z ∈ Metric.ball (0 : Fin 2 → ℂ) 1, ‖z 0‖ < 1 := fun z hz => (norm_le_pi_norm z 0).trans_lt (mem_ball_zero_iff.1 hz)
  obtain ⟨g, hg, hs⟩ := h 2 le_rfl 1 (fun _ z => 1 - z 0)
    (fun _ => ⟨by fun_prop, 2, fun z h => (norm_sub_le _ _).trans (by simp; linarith [hz z h])⟩)
    fun z h => ⟨0, sub_ne_zero.2 fun e => by simpa [← e] using hz z h⟩
  obtain ⟨-, M, hM⟩ := hg 0
  obtain ⟨c, c0, hc⟩ := exists_pos_mul_lt one_pos (|M| + 1)
  have m : (fun _ => ((1 - c : ℝ) : ℂ)) ∈ Metric.ball (0 : Fin 2 → ℂ) 1 := by
    rw [mem_ball_zero_iff, pi_norm_const, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> nlinarith [abs_nonneg M]
  have h1 := hM _ m
  have h2 := congrArg norm (hs _ m)
  simp [abs_of_pos c0] at h1 h2
  nlinarith [mul_le_mul_of_nonneg_left h1 c0.le, mul_le_mul_of_nonneg_left (le_abs_self M) c0.le]
