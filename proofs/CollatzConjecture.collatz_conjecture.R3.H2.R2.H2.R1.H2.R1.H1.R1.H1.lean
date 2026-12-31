import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R2_H2_R1_H2_R1_H1_R1

-- Step CollatzConjecture.collatz_conjecture.R3.H2.R2.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R3.H2.R2.H2.R1.H2.R1.H1.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5c1dda870045f8bd68edd26e7ea6ae480c3421ed/reductions/CollatzConjecture.collatz_conjecture.R3.H2.R2.H2.R1.H2.R1.H1.R1.lean

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro u he _ h
  have bad : False := by
    rcases h with h | h | h <;> omega
  exact bad.elim
