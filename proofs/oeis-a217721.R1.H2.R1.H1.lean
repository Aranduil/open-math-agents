import OMAReductions.R_oeis_a217721_R1_H2_R1
import Mathlib

set_option maxRecDepth 200000 in
theorem OMA.solution :
    OMA.R_oeis_a217721_R1_H2_R1.H1 := by
  intro n hgt hle
  have hlog : (11 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    have hpow : (2 : ℝ) ^ (11 : ℝ) = (2048 : ℝ) := by
      rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [hpow]
    exact_mod_cast (show 2048 ≤ n by omega)
  have hlog_sq : (121 : ℝ) ≤ Real.logb 2 (n : ℝ) ^ 2 := by nlinarith
  have hsub : (n : ℝ) ^ 2 - Real.logb 2 (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 - 121 := by linarith
  interval_cases n
  · exact ⟨9005989, by norm_num, le_trans hsub (by norm_num), by norm_num⟩
  · exact ⟨9012001, by norm_num, le_trans hsub (by norm_num), by norm_num⟩
  · exact ⟨9017977, by norm_num, le_trans hsub (by norm_num), by norm_num⟩
  · exact ⟨9024013, by norm_num, le_trans hsub (by norm_num), by norm_num⟩
  · exact ⟨9030019, by norm_num, le_trans hsub (by norm_num), by norm_num⟩
  · exact ⟨9036007, by norm_num, le_trans hsub (by norm_num), by norm_num⟩
  · exact ⟨9042037, by norm_num, le_trans hsub (by norm_num), by norm_num⟩
  · exact ⟨9048049, by norm_num, le_trans hsub (by norm_num), by norm_num⟩
  · exact ⟨9054053, by norm_num, le_trans hsub (by norm_num), by norm_num⟩
  · exact ⟨9060089, by norm_num, le_trans hsub (by norm_num), by norm_num⟩
  · exact ⟨9066091, by norm_num, le_trans hsub (by norm_num), by norm_num⟩
  · exact ⟨9072127, by norm_num, le_trans hsub (by norm_num), by norm_num⟩
  · exact ⟨9078161, by norm_num, le_trans hsub (by norm_num), by norm_num⟩
  · exact ⟨9084161, by norm_num, le_trans hsub (by norm_num), by norm_num⟩
  · exact ⟨9090217, by norm_num, le_trans hsub (by norm_num), by norm_num⟩
  · exact ⟨9096253, by norm_num, le_trans hsub (by norm_num), by norm_num⟩
  · exact ⟨9102277, by norm_num, le_trans hsub (by norm_num), by norm_num⟩
  · exact ⟨9108293, by norm_num, le_trans hsub (by norm_num), by norm_num⟩
  · exact ⟨9114353, by norm_num, le_trans hsub (by norm_num), by norm_num⟩
  · exact ⟨9120367, by norm_num, le_trans hsub (by norm_num), by norm_num⟩
