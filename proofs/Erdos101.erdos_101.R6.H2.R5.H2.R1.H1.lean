import OMAReductions.R_Erdos101_erdos_101_R6_H2_R5_H2_R1

open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R5_H2_R1.H1 := by
  intro c M I w hc hM hI hw hsum
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have h := hsum.trans (Finset.sum_le_sum fun i hi =>
    (?_ : (w i : ℝ) ≤ c / 2 * M + if c / 2 * M ≤ w i then (M : ℝ) else 0))
  · rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul] at h
    exact le_of_mul_le_mul_right (by
      linarith [mul_le_mul_of_nonneg_right hI (by positivity : 0 ≤ c / 2 * M)]) hMpos
  · have : (w i : ℝ) ≤ M := by exact_mod_cast hw i hi
    split_ifs <;> nlinarith
