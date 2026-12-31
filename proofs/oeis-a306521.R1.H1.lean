import OMAReductions.R_oeis_a306521_R1

open Filter

theorem OMA.solution : OMA.R_oeis_a306521_R1.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun n hn => ?_⟩
  have h2 : ((k : ℝ) + 1) * |4 * ((OMA.S_oeis_a306521.e n : ℝ) : ℝ) - 1 * (n : ℝ)| < 4 * (n : ℝ) := by
    exact_mod_cast hN n hn
  show dist (((OMA.S_oeis_a306521.e n : ℝ) : ℝ) / (n : ℝ)) _ < ε
  generalize ((OMA.S_oeis_a306521.e n : ℝ) : ℝ) = c at h2 ⊢
  generalize (n : ℝ) = d at h2 ⊢
  have hd : 0 < d := by nlinarith [abs_nonneg (4 * c - 1 * d)]
  rw [Real.dist_eq, show c / d - 1 / 4 = (4 * c - 1 * d) / (4 * d) by field_simp, abs_div,
    abs_of_pos (by linarith : (0 : ℝ) < 4 * d), div_lt_iff₀ (by linarith)]
  rw [div_lt_iff₀ (by positivity)] at hk
  nlinarith [mul_pos hd (sub_pos.2 hk), (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
