import OMAReductions.R_oeis_a241605_c2_R1

/- The lower bound excludes the negative branch. The strict upper bound
   explains why the exponent 0.7 in the OEIS comment lies above the threshold.
   This step does not address the nonnegative branch H2.

   For a previous upper bound on the same constant in the original problem,
   see the following reference. The argument here uses the fifth power of φ.
   Source: https://github.com/lefttosolve2/open-math-agents/blob/6f1ef6d260398f7d9c58deab14404e5ff7c55943/reductions/oeis-a241605.R1.lean#L59-L89 (via LTS Wiki) -/
namespace A241605Threshold

open Real

theorem bounds : 1 / 2 < logb 2 goldenRatio ∧ logb 2 goldenRatio < 7 / 10 := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have hself : logb 2 2 = 1 := div_self (log_pos hb).ne'
  constructor
  · have hs : (2 : ℝ) < goldenRatio ^ 2 := by
      rw [goldenRatio_sq]
      linarith only [one_lt_goldenRatio]
    have hlog := logb_lt_logb hb (by norm_num) hs
    rw [logb_pow, hself] at hlog
    norm_num at hlog
    linarith only [hlog]
  have hφ : goldenRatio < 5 / 3 := by
    by_contra! h
    nlinarith only [goldenRatio_sq,
      mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ goldenRatio + 2 / 3 by
        linarith only [one_lt_goldenRatio])]
  have h5 : goldenRatio ^ 5 = 5 * goldenRatio + 3 := by
    linear_combination
      (goldenRatio ^ 3 + goldenRatio ^ 2 + 2 * goldenRatio + 3) * goldenRatio_sq
  have h10 : goldenRatio ^ 10 < (2 : ℝ) ^ 7 := by
    rw [show (10 : ℕ) = 5 * 2 by rfl, pow_mul, h5]
    nlinarith only [goldenRatio_sq, hφ]
  have hlog := logb_lt_logb hb (pow_pos goldenRatio_pos 10) h10
  rw [logb_pow, logb_pow, hself] at hlog
  norm_num at hlog
  linarith only [hlog]

theorem positive : 0 < logb 2 goldenRatio :=
  lt_trans (by norm_num : (0 : ℝ) < 1 / 2) bounds.1

end A241605Threshold

theorem OMA.solution : OMA.R_oeis_a241605_c2_R1.H1 := by
  intro c hc hthreshold
  exact False.elim ((not_lt_of_ge hc.le) (A241605Threshold.positive.trans hthreshold))
