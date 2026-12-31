import OMAReductions.R_oeis_a006577_R2_H1_R1_H2_R1_H2_R1

-- Step oeis-a006577.R2.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a006577.R2.H1.R1.H2.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a006577.R2.H1.R1.H2.R1.H2.R1.lean

theorem OMA.solution : OMA.R_oeis_a006577_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro n _ hu hl
  exact False.elim ((by decide : ¬ (2 ^ 18 : ℕ) ≤ 600) (Nat.le_trans hl hu))
