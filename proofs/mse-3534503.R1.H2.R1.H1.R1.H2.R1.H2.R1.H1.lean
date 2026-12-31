import OMAReductions.R_mse_3534503_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @charlesbreeze
-- Credit: @walterreade (parent reduction)
-- Source: https://math.stackexchange.com/questions/3534503
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ae323ee1fdedfa778fa59ac69e7334a1f3bebb4e/reductions/mse-3534503.R1.H2.R1.H1.R1.H2.R1.H2.R1.lean
-- Source: https://lefttosolve.com/r/169097#reductions/mse-3534503.R1.H2.R1.H1.R1.H2.R1.H2.R1.lean

open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_mse_3534503_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro k m _ hk _ _ _ _ _ _ h3169 _ _ _ _
  have hdvd : 3169 ∣ 2 * k + 1 := Nat.dvd_of_mem_primeFactors h3169
  have hle : 3169 ≤ 2 * k + 1 := Nat.le_of_dvd (by omega) hdvd
  omega
