import OMAReductions.R_Transcendental_rlog_rlog_two_transcendental_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Transcendental_rlog_rlog_two_transcendental_R1_H2_R1.H2 := by
  intro q hq heq
  have hq_real : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq
  have h1 : (1 : ℝ) < Real.exp (q : ℝ) := Real.one_lt_exp_iff.mpr hq_real
  have h2 : Real.exp (1 : ℝ) < Real.exp (Real.exp (q : ℝ)) := Real.exp_lt_exp.mpr h1
  have h3 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  linarith
