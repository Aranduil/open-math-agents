import OMAReductions.R_mse_1726236_c2_R1

open OMA.S_mse_1726236_c2

private lemma factor_ge_one {p : ℕ} (hp : p.Prime) : 1 ≤ (1 - 1 / (p : ℝ))⁻¹ := by
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpos : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hle1 : 1 - 1 / (p : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (p : ℝ) := by positivity
    linarith
  exact one_le_inv_iff₀.mpr ⟨hpos, hle1⟩

theorem OMA.solution : OMA.R_mse_1726236_c2_R1.H1 := by
  intro x
  unfold mertensProduct
  exact Finset.one_le_prod fun p hp => factor_ge_one (Finset.mem_filter.mp hp).2
