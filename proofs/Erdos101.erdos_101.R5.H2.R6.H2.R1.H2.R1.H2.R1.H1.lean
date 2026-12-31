import OMAReductions.R_Erdos101_erdos_101_R5_H2_R6_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R6_H2_R1_H2_R1_H2_R1.H1 := by
  intro c M I w hc hM hI hw hsum
  classical
  have e := Finset.sum_filter_add_sum_filter_not I (fun i => c / 2 * (M : ℝ) ≤ w i)
    fun i => (w i : ℝ)
  have u := Finset.sum_le_card_nsmul (I.filter fun i => c / 2 * (M : ℝ) ≤ w i)
    (fun i => (w i : ℝ)) M fun i hi => Nat.cast_le.2 (hw i (Finset.mem_of_mem_filter i hi))
  have l := Finset.sum_le_card_nsmul (I.filter fun i => ¬ c / 2 * (M : ℝ) ≤ w i)
    (fun i => (w i : ℝ)) _ fun i hi => (not_le.1 (Finset.mem_filter.1 hi).2).le
  have k : ((I.filter fun i => ¬ c / 2 * (M : ℝ) ≤ w i).card : ℝ) ≤ M ^ 2 :=
    (Nat.cast_le.2 (Finset.card_filter_le _ _)).trans hI
  rw [nsmul_eq_mul] at u l
  exact le_of_mul_le_mul_right (by
    nlinarith [mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ c / 2 * (M : ℝ))])
    (Nat.cast_pos.2 hM)
