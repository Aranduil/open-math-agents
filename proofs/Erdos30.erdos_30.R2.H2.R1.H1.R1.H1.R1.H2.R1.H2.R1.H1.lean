import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Step Erdos30.erdos_30.R2.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos30.erdos_30.R2.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bb1d6679f5bde0eeb41b7cb0bc9c9b23de5ec1af/reductions/Erdos30.erdos_30.R2.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.lean

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro x hn hp
  exact (lt_asymm hn hp).elim
