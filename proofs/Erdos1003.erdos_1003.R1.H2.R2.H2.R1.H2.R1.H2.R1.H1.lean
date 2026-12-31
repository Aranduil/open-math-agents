import OMAReductions.R_Erdos1003_erdos_1003_R1_H2_R2_H2_R1_H2_R1_H2_R1

-- Credit: @charlesbreeze
-- Credit: @adavidzh (parent reduction)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/407498

-- This branch of the existing reduction requires both parity conditions.
theorem OMA.solution : OMA.R_Erdos1003_erdos_1003_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro _ heven hodd
  exact (hodd heven).elim
