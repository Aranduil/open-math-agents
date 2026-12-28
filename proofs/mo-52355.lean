import OMAStatements.S_mo_52355
import Mathlib

open OMA.S_mo_52355

theorem OMA.solution : type_of% @OMA.S_mo_52355.main := by
  intro q h0 h1 h2
  have : q ^ 2 - 1 ≠ 0 := by
    rw [show q ^ 2 - 1 = (q - 1) * (q + 1) by ring]
    exact mul_ne_zero (sub_ne_zero.2 h1) fun h => h2 (by linarith)
  have h4 : 1 - q ^ 2 + q ^ 4 ≠ 0 := by nlinarith [sq_nonneg (q ^ 2 - 1)]
  have : q ^ 12 - 1 ≠ 0 := by
    rw [show q ^ 12 - 1 = (q ^ 2 - 1) * ((q ^ 4 + q ^ 2 + 1) * (q ^ 2 + 1) * (1 - q ^ 2 + q ^ 4)) by ring]
    exact mul_ne_zero ‹_› (mul_ne_zero (by positivity) h4)
  simp only [qint]
  field_simp
  ring
