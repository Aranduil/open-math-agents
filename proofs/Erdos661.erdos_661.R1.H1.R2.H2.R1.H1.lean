import OMAReductions.R_Erdos661_erdos_661_R1_H1_R2_H2_R1

-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/683ed91c4f33a81bd019515218375ed109e73ad0/reductions/Erdos661.erdos_661.R1.H1.R2.H2.R1.lean

theorem OMA.solution : OMA.R_Erdos661_erdos_661_R1_H1_R2_H2_R1.H1 := by
  intro ε hn hp
  exact (lt_asymm hn hp).elim
