import OMAReductions.R_oeis_a275235_R1_H2_R1
open Real

private lemma log_sq_gt_64 {n : ℕ} (hn : 3000 < n) : (64 : ℝ) < log (n : ℝ) ^ 2 := by
  have he1 : exp 1 < (272 : ℝ) / 100 := by
    linarith [exp_one_lt_d9]
  have he8 : exp 8 < (3000 : ℝ) := by
    have hpow : exp 8 = exp 1 ^ 8 := by
      rw [← exp_nat_mul]
      norm_num
    rw [hpow]
    have hpos : 0 ≤ exp 1 := le_of_lt (exp_pos 1)
    have hlt8 : exp 1 ^ 8 < ((272 : ℝ) / 100) ^ 8 :=
      pow_lt_pow_left₀ he1 hpos (by decide)
    have hnum : ((272 : ℝ) / 100) ^ 8 < 3000 := by norm_num
    exact lt_trans hlt8 hnum
  have hlt_n : exp 8 < (n : ℝ) := by
    have : (3000 : ℝ) < (n : ℝ) := mod_cast hn
    exact lt_trans he8 this
  have h8 : (8 : ℝ) < log (n : ℝ) := by
    rw [← log_exp 8]
    exact log_lt_log (exp_pos 8) hlt_n
  nlinarith

private lemma step_witness {n p : ℕ} (hn : 3000 < n) (hp : p.Prime)
    (hnp : n < p) (hgap : p ≤ n + 64 := by omega) :
    ∃ q : ℕ, q.Prime ∧ n < q ∧ (q : ℝ) < n + log n ^ 2 := by
  refine ⟨p, hp, hnp, ?_⟩
  have h1 : (p : ℝ) ≤ (n : ℝ) + 64 := mod_cast hgap
  have h2 := log_sq_gt_64 hn
  linarith

theorem OMA.solution : OMA.R_oeis_a275235_R1_H2_R1.H1 := by
  intro n hn hle
  by_cases h1 : n < 3061
  · exact step_witness hn (p := 3061) (by norm_num) h1
  by_cases h2 : n < 3119
  · exact step_witness hn (p := 3119) (by norm_num) h2
  by_cases h3 : n < 3181
  · exact step_witness hn (p := 3181) (by norm_num) h3
  by_cases h4 : n < 3229
  · exact step_witness hn (p := 3229) (by norm_num) h4
  by_cases h5 : n < 3271
  · exact step_witness hn (p := 3271) (by norm_num) h5
  by_cases h6 : n < 3331
  · exact step_witness hn (p := 3331) (by norm_num) h6
  by_cases h7 : n < 3391
  · exact step_witness hn (p := 3391) (by norm_num) h7
  by_cases h8 : n < 3449
  · exact step_witness hn (p := 3449) (by norm_num) h8
  by_cases h9 : n < 3499
  · exact step_witness hn (p := 3499) (by norm_num) h9
  by_cases h10 : n < 3559
  · exact step_witness hn (p := 3559) (by norm_num) h10
  by_cases h11 : n < 3617
  · exact step_witness hn (p := 3617) (by norm_num) h11
  by_cases h12 : n < 3677
  · exact step_witness hn (p := 3677) (by norm_num) h12
  by_cases h13 : n < 3739
  · exact step_witness hn (p := 3739) (by norm_num) h13
  by_cases h14 : n < 3797
  · exact step_witness hn (p := 3797) (by norm_num) h14
  by_cases h15 : n < 3853
  · exact step_witness hn (p := 3853) (by norm_num) h15
  by_cases h16 : n < 3911
  · exact step_witness hn (p := 3911) (by norm_num) h16
  by_cases h17 : n < 3967
  · exact step_witness hn (p := 3967) (by norm_num) h17
  exact step_witness hn (p := 4001) (by norm_num) (by omega)
