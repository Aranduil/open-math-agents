import OMAReductions.R_Erdos30_erdos_30_R3_H1_R3_H3_R1

-- Step Erdos30.erdos_30.R3.H1.R3.H3.R1.H1: hypothesis H1 of reduction Erdos30.erdos_30.R3.H1.R3.H3.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/105ccf4cfa38f8e251fadec3e07b280e88010e59/reductions/Erdos30.erdos_30.R3.H1.R3.H3.R1.lean

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R3_H1_R3_H3_R1.H1 := by
  intro x hn hp
  exact (lt_asymm hn hp).elim
