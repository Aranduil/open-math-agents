import OMAReductions.R_Erdos30_erdos_30_R3_H2_R1_H2_R1_H1_R1_H2_R1

-- Step Erdos30.erdos_30.R3.H2.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos30.erdos_30.R3.H2.R1.H2.R1.H1.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52b4881d62468fd740e6cacc290e74e0b798e8ea/reductions/Erdos30.erdos_30.R3.H2.R1.H2.R1.H1.R1.H2.R1.lean

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R3_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro x hn hp
  exact (lt_asymm hn hp).elim
