import OMAReductions.R_Erdos810_erdos_810_R2

open Filter

theorem OMA.solution : OMA.R_Erdos810_erdos_810_R2.H1 := by
  rintro ⟨m, hm⟩
  refine ⟨1 / ((m : ℝ) + 1), by positivity, ?_⟩
  filter_upwards [hm] with n ⟨G, color, hcard, hcol⟩
  refine ⟨G, color, ?_, hcol⟩
  have hcast : (n : ℝ) ^ 2 ≤ ((m : ℝ) + 1) * (G.edgeSet.ncard : ℝ) := by
    exact_mod_cast hcard
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  linarith
