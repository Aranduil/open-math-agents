import OMAReductions.R_Erdos28_erdos_28_R1_H1_R3_H1_R1_H1_R1_H2_R1

-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2b8a97295af0e1099a2c6766362edda744dd1ec5/reductions/Erdos28.erdos_28.R1.H1.R3.H1.R1.H1.R1.H2.R1.lean

theorem OMA.solution : OMA.R_Erdos28_erdos_28_R1_H1_R3_H1_R1_H1_R1_H2_R1.H2 := by
  intro A empty _ size
  exact (empty (Finset.card_pos.mp (by omega))).elim
