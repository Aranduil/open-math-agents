import OMAReductions.R_Erdos28_erdos_28_R1_H1_R3_H1_R1_H3_R1_H3_R1

-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/790596b7dff5a6aedb84c2efe1e5e8acc0ac77a6/reductions/Erdos28.erdos_28.R1.H1.R3.H1.R1.H3.R1.H3.R1.lean

theorem OMA.solution : OMA.R_Erdos28_erdos_28_R1_H1_R3_H1_R1_H3_R1_H3_R1.H2 := by
  intro A empty _ bound
  have low := (Finset.mem_Icc.mp bound).1
  exact (empty (Finset.card_pos.mp (by omega))).elim
