import OMAReductions.R_Erdos120_erdos_120_R2_H2_R1_H2_R1_H2_R1

-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/790596b7dff5a6aedb84c2efe1e5e8acc0ac77a6/reductions/Erdos120.erdos_120.R2.H2.R1.H2.R1.H2.R1.lean

theorem OMA.solution : OMA.R_Erdos120_erdos_120_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro b bad dec
  exact (bad dec.injective).elim
