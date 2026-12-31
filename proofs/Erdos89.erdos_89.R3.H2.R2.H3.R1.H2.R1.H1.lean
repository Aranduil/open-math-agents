import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H2_R1
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-
Proof of `Erdos89.erdos_89.R3.H2.R2.H3.R1.H2.R1.H1`:
Degree bound `d ≤ (t / 2) ^ 3` from the calibration scale `t ≥ 10 ^ 22` and
quadratic embedding count `m ≤ 2 * (100 * q) ^ 2` with `0 ≤ q ≤ 2000000 * t`
and `d ≤ 16 * m`.

Author: Xavier Butler (with AI research assistance).
-/

theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H2_R1.H1 := by
  intro t q d m ht hq0 hq hm hd
  have ht0 : (0 : ℝ) ≤ t := by positivity
  have hq2 : q ^ 2 ≤ (2000000 * t) ^ 2 := by nlinarith
  have hd_le : d ≤ 1280000000000000000 * t ^ 2 := by nlinarith
  have ht2 : (0 : ℝ) ≤ t ^ 2 := sq_nonneg t
  have hcube : 1280000000000000000 * t ^ 2 ≤ (t / 2) ^ 3 := by
    have h1 : (10 : ℝ) ^ 22 * t ^ 2 ≤ t * t ^ 2 := mul_le_mul_of_nonneg_right ht ht2
    nlinarith
  exact hd_le.trans hcube
