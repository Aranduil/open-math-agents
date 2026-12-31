import OMAReductions.R_oeis_a016069_R1_H1_R1_H4_R1_H4_R1_H2_R1

-- Step oeis-a016069.R1.H1.R1.H4.R1.H4.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a016069.R1.H1.R1.H4.R1.H4.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a016069.R1.H1.R1.H4.R1.H4.R1.H2.R1.lean

theorem OMA.solution : OMA.R_oeis_a016069_R1_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro k _ hu hl
  exact False.elim ((by decide : ¬ (10 ^ 7 : ℕ) ≤ 600) (Nat.le_trans hl hu))
