import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Step Erdos30.erdos_30.R2.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos30.erdos_30.R2.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e06c818a3b947eb2e38373ea683f58a7f029c8e0/reductions/Erdos30.erdos_30.R2.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.lean

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro x hn hp
  exact (lt_asymm hn hp).elim
