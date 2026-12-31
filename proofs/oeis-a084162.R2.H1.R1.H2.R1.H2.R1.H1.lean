import OMAReductions.R_oeis_a084162_R2_H1_R1_H2_R1_H2_R1

private lemma witness_600_1200 (p r : ℕ) (hr : r.Prime) (hm : r % 4 = 1)
    (h1 : r < p) (h2 : p < r + 72) (hsq : (72 : ℝ) < 2 * Real.log p ^ 2) :
    ∃ q : ℕ, q.Prime ∧ (q = 2 ∨ q % 4 = 1) ∧ q < p ∧ (p : ℝ) - q < 2 * Real.log p ^ 2 := by
  refine ⟨r, hr, Or.inr hm, h1, ?_⟩
  have hcast : (p : ℝ) < (r : ℝ) + 72 := by exact_mod_cast h2
  linarith

theorem OMA.solution : OMA.R_oeis_a084162_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hhi _ _
  have hlog : (6 : ℝ) < Real.log p := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have hexp : Real.exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h6 : Real.exp (6 : ℝ) = Real.exp 1 ^ 6 := by
      simpa using (Real.exp_nat_mul (1 : ℝ) 6)
    rw [h6]
    have hpow : Real.exp 1 ^ 6 < (2.72 : ℝ) ^ 6 :=
      pow_lt_pow_left₀ hexp (Real.exp_nonneg 1) (by norm_num)
    have hpR : (600 : ℝ) < p := by exact_mod_cast hlo
    linarith [show (2.72 : ℝ) ^ 6 < 450 by norm_num]
  have hsq : (72 : ℝ) < 2 * Real.log p ^ 2 := by nlinarith
  by_cases h1 : p ≤ 661
  · exact witness_600_1200 p 593 (by norm_num) (by norm_num) (by omega) (by omega) hsq
  · by_cases h2 : p ≤ 709
    · exact witness_600_1200 p 661 (by norm_num) (by norm_num) (by omega) (by omega) hsq
    · by_cases h3 : p ≤ 773
      · exact witness_600_1200 p 709 (by norm_num) (by norm_num) (by omega) (by omega) hsq
      · by_cases h4 : p ≤ 829
        · exact witness_600_1200 p 773 (by norm_num) (by norm_num) (by omega) (by omega) hsq
        · by_cases h5 : p ≤ 881
          · exact witness_600_1200 p 829 (by norm_num) (by norm_num) (by omega) (by omega) hsq
          · by_cases h6 : p ≤ 941
            · exact witness_600_1200 p 881 (by norm_num) (by norm_num) (by omega) (by omega) hsq
            · by_cases h7 : p ≤ 1009
              · exact witness_600_1200 p 941 (by norm_num) (by norm_num) (by omega) (by omega) hsq
              · by_cases h8 : p ≤ 1069
                · exact witness_600_1200 p 1009 (by norm_num) (by norm_num) (by omega) (by omega) hsq
                · by_cases h9 : p ≤ 1129
                  · exact witness_600_1200 p 1069 (by norm_num) (by norm_num) (by omega) (by omega) hsq
                  · exact witness_600_1200 p 1129 (by norm_num) (by norm_num) (by omega) (by omega) hsq
