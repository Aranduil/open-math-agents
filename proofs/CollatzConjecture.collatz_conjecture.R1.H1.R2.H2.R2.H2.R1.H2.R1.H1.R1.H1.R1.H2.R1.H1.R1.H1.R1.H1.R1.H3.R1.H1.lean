import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1

-- Step CollatzConjecture.collatz_conjecture.R1.H1.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R1.H1.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3baff150c3fb0fbd7ae83c5f3790bf164c49b061/reductions/CollatzConjecture.collatz_conjecture.R1.H1.R2.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.lean

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro n he _ h
  have hp : n % 2 = 1 := by
    rw [← Nat.mod_mod_of_dvd n (show 2 ∣ 4608 by decide), h]
  exact False.elim (by omega)
