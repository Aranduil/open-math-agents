import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H3_R1
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-
Proof of `Erdos89.erdos_89.R3.H2.R2.H3.R1.H3.R1.H3`:
Asymptotic doubly-exponential comparison
`32 * exp (exp ((b / 2) * t)) ^ 4 ≤ exp (exp (b * t))`
eventually as `t → ∞` for any `b > 0`.

Author: Xavier Butler (with AI research assistance).
-/

theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H3_R1.H3 := by
  intro b hb
  filter_upwards [Filter.eventually_ge_atTop (2 * Real.log 10 / b)] with t ht
  have hbt : Real.log 10 ≤ (b / 2) * t := by
    have h1 := (div_le_iff₀ hb).mp ht
    linarith
  set u : ℝ := Real.exp ((b / 2) * t)
  have hu : 10 ≤ u := by
    have h1 : Real.exp (Real.log 10) ≤ u := Real.exp_le_exp.mpr hbt
    rwa [Real.exp_log (by norm_num)] at h1
  have hu2 : Real.exp (b * t) = u ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hlog32 : Real.log 32 ≤ 32 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have h32 : (32 : ℝ) = Real.exp (Real.log 32) := (Real.exp_log (by norm_num)).symm
  have hpow4 : Real.exp u ^ 4 = Real.exp (4 * u) := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h32, hpow4, ← Real.exp_add, hu2]
  exact Real.exp_le_exp.mpr (by nlinarith)
