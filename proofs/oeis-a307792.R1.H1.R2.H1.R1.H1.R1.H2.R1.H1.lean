import OMAReductions.R_oeis_a307792_R1_H1_R2_H1_R1_H1_R1_H2_R1

-- Step oeis-a307792.R1.H1.R2.H1.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a307792.R1.H1.R2.H1.R1.H1.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fe175fcde611291c149f6ba252630943a0fcae67/reductions/oeis-a307792.R1.H1.R2.H1.R1.H1.R1.H2.R1.lean

theorem OMA.solution : OMA.R_oeis_a307792_R1_H1_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro a _ hu hl
  exact False.elim ((by decide : ¬ (10 ^ 98 : ℕ) ≤ 600) (Nat.le_trans hl hu))
