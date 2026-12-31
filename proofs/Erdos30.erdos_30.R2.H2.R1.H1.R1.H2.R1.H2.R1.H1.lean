import OMAReductions.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1_H2_R1

-- Step Erdos30.erdos_30.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos30.erdos_30.R2.H2.R1.H1.R1.H2.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cc96b4579b8f1be33bdfeb289748fcd1574a86ff/reductions/Erdos30.erdos_30.R2.H2.R1.H1.R1.H2.R1.H2.R1.lean

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro x hn hp
  have hx : 0 < x := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hp
  exact (lt_asymm hn hx).elim
