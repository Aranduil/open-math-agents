import OMAReductions.R_oeis_a369967_R1

open Filter Asymptotics

theorem OMA.solution : OMA.R_oeis_a369967_R1.H1 := by
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun N hn => ?_⟩
  have h2 : ((k : ℝ) + 1) * |5 * (((∑ n ∈ Finset.range N, OMA.S_oeis_a369967.a n : ℕ) : ℝ) : ℝ) - 1 * ((N : ℝ) : ℝ)| < 5 * ((N : ℝ) : ℝ) := by
    exact_mod_cast hN N hn
  show dist ((((∑ n ∈ Finset.range N, OMA.S_oeis_a369967.a n : ℕ) : ℝ) : ℝ) / ((N : ℝ) : ℝ)) _ < ε
  generalize (((∑ n ∈ Finset.range N, OMA.S_oeis_a369967.a n : ℕ) : ℝ) : ℝ) = c at h2 ⊢
  generalize ((N : ℝ) : ℝ) = d at h2 ⊢
  have hd : 0 < d := by nlinarith [abs_nonneg (5 * c - 1 * d)]
  rw [Real.dist_eq, show c / d - 1 / 5 = (5 * c - 1 * d) / (5 * d) by field_simp, abs_div,
    abs_of_pos (by linarith : (0 : ℝ) < 5 * d), div_lt_iff₀ (by linarith)]
  rw [div_lt_iff₀ (by positivity)] at hk
  nlinarith [mul_pos hd (sub_pos.2 hk), (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
