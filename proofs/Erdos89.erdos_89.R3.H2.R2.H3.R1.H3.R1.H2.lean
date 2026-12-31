import OMAReductions.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H3_R1
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-
Proof of `Erdos89.erdos_89.R3.H2.R2.H3.R1.H3.R1.H2`:
Asymptotic exponential decay bound `400 * exp (-d * t) ≤ exp (-(d / 2) * t)`
eventually as `t → ∞` for any `d > 0`.

Author: Xavier Butler (with AI research assistance).
-/

theorem OMA.solution : OMA.R_Erdos89_erdos_89_R3_H2_R2_H3_R1_H3_R1.H2 := by
  intro d hd
  filter_upwards [Filter.eventually_ge_atTop (2 * Real.log 400 / d)] with t ht
  have hmul : 2 * Real.log 400 ≤ d * t := by
    have h1 := (div_le_iff₀ hd).mp ht
    linarith
  have h400 : (400 : ℝ) = Real.exp (Real.log 400) := (Real.exp_log (by norm_num)).symm
  rw [h400, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)
