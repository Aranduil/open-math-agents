import OMAReductions.R_Erdos101_erdos_101_R14_H2_R1_H2_R1_H2_R1

-- Shorter proof of the same statement (the earlier body was a copy of the proof named in the Source line).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b87f826fcf41e5c5c866ec0e496c01ebfed17fda/proofs/Erdos101.erdos_101.R23.H2.R1.H2.R1.H1.lean (via LTS Wiki)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R14_H2_R1_H2_R1_H2_R1.H1 := by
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
